#!/usr/bin/env python3
"""Exact integer replay of the finite half-integral frame obstruction.
No numerical optimisation, solver, or external dependencies.
Each propagation step applies one of the listed valid linear constraints;
the proof tree branches over every remaining integer value.
"""
import json, math, pathlib

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def canonical(v):
    assert len(v)==3 and all(type(x) is int for x in v)
    assert math.gcd(*v)==1
    assert any(v)
    return tuple(v if next(x for x in v if x)>0 else [-x for x in v])

def verify_case(case):
    rays=[canonical(v) for v in case["rays"]]
    assert rays==[tuple(v) for v in case["rays"]]
    assert len(set(rays))==len(rays)
    assert all(max(map(abs,v))<=5 for v in rays)
    n=len(rays)
    constraints=[]
    for item in case["constraints"]:
        eq,v=item["eq"],item["v"]
        assert type(eq) is bool
        assert len(v)==(3 if eq else 2) and len(set(v))==len(v)
        assert all(type(i) is int and 0<=i<n for i in v)
        assert all(dot(rays[i],rays[j])==0 for k,i in enumerate(v) for j in v[k+1:])
        constraints.append((eq,v))
    pins=case["pins"]
    assert case["name"] in {"basis_weight_two","basis_two_ones"}
    wanted=([((1,0,0),2)] if case["name"]=="basis_weight_two"
            else [((1,0,0),1),((0,1,0),1)])
    assert [(rays[i],w) for i,w in pins]==wanted
    L=[0]*n; U=[2]*n
    for i,w in pins:
        L[i]=U[i]=w
    nodes=steps_count=0
    def replay(node,L,U):
        nonlocal nodes,steps_count
        nodes+=1
        assert all(l<=u for l,u in zip(L,U))
        for k,ci in enumerate(node["steps"]):
            assert type(ci) is int and 0<=ci<len(constraints)
            steps_count+=1
            eq,v=constraints[ci]
            # Simultaneous bound tightening from old L,U.
            # If the row sum is <=2, w_j <= 2 - sum(other lower bounds).
            # If the row sum is =2, w_j >= 2 - sum(other upper bounds).
            sL=sum(L[j] for j in v); sU=sum(U[j] for j in v)
            updates=[
                (j,max(L[j],2-sU+U[j]) if eq else L[j],
                   min(U[j],2-sL+L[j]))
                for j in v]
            assert any((L[j],U[j])!=(lo,hi) for j,lo,hi in updates)
            for j,lo,hi in updates:
                L[j],U[j]=lo,hi
            if any(lo>hi for lo,hi in zip(L,U)):
                assert k+1==len(node["steps"])
                assert node.get("contradiction") is True
                assert set(node)=={"steps","contradiction"}
                return
        assert set(node)=={"steps","branch","children"}
        j=node["branch"]
        assert type(j) is int and 0<=j<n and L[j]<U[j]
        assert [child["value"] for child in node["children"]]==list(range(L[j],U[j]+1))
        for child in node["children"]:
            assert set(child)=={"value","proof"}
            value=child["value"]
            nextL,nextU=L[:],U[:]
            nextL[j]=nextU[j]=value
            replay(child["proof"],nextL,nextU)
    replay(case["certificate"],L,U)
    stats={"rays":n,"constraints":len(constraints),"nodes":nodes,"steps":steps_count}
    assert stats==case["stats"]
    print(case["name"], "PASS", stats)
    return rays,constraints

def main():
    data=json.loads(pathlib.Path(__file__).with_name("half-frame-certificate.json").read_text())
    assert data["format"]=="one-pr-half-frame-v1" and data["weight"]==2
    assert [c["name"] for c in data["cases"]]==["basis_weight_two","basis_two_ones"]
    all_rays=set(); all_constraints=set()
    for case in data["cases"]:
        rays,rows=verify_case(case)
        for shift in range(3):
            perm=lambda v: canonical([v[shift],v[(shift+1)%3],v[(shift+2)%3]])
            all_rays.update(perm(v) for v in rays)
            for eq,row in rows:
                all_constraints.add((eq,tuple(sorted(perm(rays[j]) for j in row))))
    assert len(all_rays)==169
    assert sum(eq for eq,_ in all_constraints)==106
    assert sum(not eq for eq,_ in all_constraints)==108
    print("PASS: 169 rational projective rays, 106 orthogonal triples, 108 orthogonal pairs")
    print("No half-integral frame assignment of total weight 2 on any basis pattern.")
if __name__=="__main__":
    main()
