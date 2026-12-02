module

public import WordCertificate

@[expose] public section

-- These options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
namespace Pancake
open scoped BigOperators
open Finset
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def allowed5Counts (n A B C D:ℕ):Prop :=
  ¬(A=1 ∧ B=0 ∧ C=0 ∧ D=1) ∧
  ¬(A=0 ∧ B=1 ∧ C=1 ∧ D=0) ∧
  ¬(n≤3 ∧ (A=1 ∧ B=1 ∧ C=0 ∧ D=0)) ∧
  ¬(n≤3 ∧ (A=0 ∧ B=0 ∧ C=1 ∧ D=1)) ∧
  ¬(n≤4 ∧ (A=1 ∧ B=2 ∧ C=0 ∧ D=0)) ∧
  ¬(n≤4 ∧ (A=0 ∧ B=0 ∧ C=2 ∧ D=1)) ∧
  ¬(n≤6 ∧ (A=0 ∧ B=2 ∧ C=1 ∧ D=0)) ∧
  ¬(n≤6 ∧ (A=0 ∧ B=1 ∧ C=2 ∧ D=0)) ∧
  ¬(n≤8 ∧ (A=0 ∧ B=2 ∧ C=2 ∧ D=0))

def fiveFiniteAllowed {n:ℕ} (r:Fin n→ZMod 5):Prop :=
  allowed5Counts n (chargeCount5 r 1) (chargeCount5 r 2) (chargeCount5 r 3) (chargeCount5 r 4)

structure ReducedCertBundle where
  Small2C11 : WordCert 2 69098600 [1,1]
  Small3C11 : WordCert 3 95500000 [0,1,1]
  Small4C12 : WordCert 4 80880800 [0,0,1,2]
  Small5C12 : WordCert 5 95500000 [0,0,0,1,2]
  Small2C13 : WordCert 2 95500000 [1,3]
  Small2C22 : WordCert 2 69098600 [2,2]
  Small3C22 : WordCert 3 95500000 [0,2,2]
  Small2C24 : WordCert 2 95500000 [2,4]
  Small2C33 : WordCert 2 69098600 [3,3]
  Small3C33 : WordCert 3 95500000 [0,3,3]
  Small4C34 : WordCert 4 80880800 [0,0,3,4]
  Small5C34 : WordCert 5 95500000 [0,0,0,3,4]
  Small2C44 : WordCert 2 69098600 [4,4]
  Small3C44 : WordCert 3 95500000 [0,4,4]
  Small3C111 : WordCert 3 95500000 [1,1,1]
  Small3C112 : WordCert 3 95500000 [1,1,2]
  Small3C113 : WordCert 3 95500000 [1,1,3]
  Small3C114 : WordCert 3 95500000 [1,1,4]
  Small5C122 : WordCert 5 84338000 [0,0,1,2,2]
  Small6C122 : WordCert 6 95500000 [0,0,0,1,2,2]
  Small3C123 : WordCert 3 95500000 [1,2,3]
  Small3C124 : WordCert 3 76020000 [1,2,4]
  Small4C124 : WordCert 4 95500000 [0,1,2,4]
  Small3C133 : WordCert 3 95500000 [1,3,3]
  Small3C134 : WordCert 3 76020000 [1,3,4]
  Small4C134 : WordCert 4 95500000 [0,1,3,4]
  Small3C144 : WordCert 3 95500000 [1,4,4]
  Small3C222 : WordCert 3 95500000 [2,2,2]
  Small7C223 : WordCert 7 88745500 [0,0,0,0,2,2,3]
  Small8C223 : WordCert 8 95500000 [0,0,0,0,0,2,2,3]
  Small3C224 : WordCert 3 95500000 [2,2,4]
  Small7C233 : WordCert 7 88745500 [0,0,0,0,2,3,3]
  Small8C233 : WordCert 8 95500000 [0,0,0,0,0,2,3,3]
  Small3C234 : WordCert 3 95500000 [2,3,4]
  Small3C244 : WordCert 3 95500000 [2,4,4]
  Small3C333 : WordCert 3 95500000 [3,3,3]
  Small5C334 : WordCert 5 84338000 [0,0,3,3,4]
  Small6C334 : WordCert 6 95500000 [0,0,0,3,3,4]
  Small3C344 : WordCert 3 95500000 [3,4,4]
  Small3C444 : WordCert 3 95500000 [4,4,4]
  Small4C1111 : WordCert 4 95500000 [1,1,1,1]
  Small4C1112 : WordCert 4 95500000 [1,1,1,2]
  Small4C1113 : WordCert 4 95500000 [1,1,1,3]
  Small4C1114 : WordCert 4 95500000 [1,1,1,4]
  Small4C1122 : WordCert 4 95500000 [1,1,2,2]
  Small4C1123 : WordCert 4 95500000 [1,1,2,3]
  Small4C1124 : WordCert 4 95500000 [1,1,2,4]
  Small4C1133 : WordCert 4 95500000 [1,1,3,3]
  Small4C1134 : WordCert 4 95500000 [1,1,3,4]
  Small4C1144 : WordCert 4 95500000 [1,1,4,4]
  Small4C1222 : WordCert 4 95500000 [1,2,2,2]
  Small4C1223 : WordCert 4 95500000 [1,2,2,3]
  Small4C1224 : WordCert 4 95500000 [1,2,2,4]
  Small4C1233 : WordCert 4 95500000 [1,2,3,3]
  Small4C1234 : WordCert 4 95500000 [1,2,3,4]
  Small4C1244 : WordCert 4 95500000 [1,2,4,4]
  Small4C1333 : WordCert 4 95500000 [1,3,3,3]
  Small4C1334 : WordCert 4 95500000 [1,3,3,4]
  Small4C1344 : WordCert 4 95500000 [1,3,4,4]
  Small4C1444 : WordCert 4 95500000 [1,4,4,4]
  Small4C2222 : WordCert 4 95500000 [2,2,2,2]
  Small4C2223 : WordCert 4 95500000 [2,2,2,3]
  Small4C2224 : WordCert 4 95500000 [2,2,2,4]
  Small9C2233 : WordCert 9 91338500 [0,0,0,0,0,2,2,3,3]
  Small10C2233 : WordCert 10 95500000 [0,0,0,0,0,0,2,2,3,3]
  Small4C2234 : WordCert 4 95500000 [2,2,3,4]
  Small4C2244 : WordCert 4 95500000 [2,2,4,4]
  Small4C2333 : WordCert 4 95500000 [2,3,3,3]
  Small4C2334 : WordCert 4 95500000 [2,3,3,4]
  Small4C2344 : WordCert 4 95500000 [2,3,4,4]
  Small4C2444 : WordCert 4 95500000 [2,4,4,4]
  Small4C3333 : WordCert 4 95500000 [3,3,3,3]
  Small4C3334 : WordCert 4 95500000 [3,3,3,4]
  Small4C3344 : WordCert 4 95500000 [3,3,4,4]
  Small4C3444 : WordCert 4 95500000 [3,4,4,4]
  Small4C4444 : WordCert 4 95500000 [4,4,4,4]

theorem betaUpperN_le_955 {n:ℕ}(hn:2≤n)(hN:n≤16):betaUpperN n≤95500000:=by
  interval_cases n <;> decide

theorem betaUpperN_le_93 {n:ℕ}(hn:2≤n)(hN:n≤9):betaUpperN n≤93000000:=by
  interval_cases n <;> decide

theorem finite_dispatch (cert:ReducedCertBundle) (n A B C D:ℕ)
    (hn:2≤n) (hN:n≤16) (hq1:2≤A+B+C+D) (hq2:A+B+C+D≤4)
    (hqN:A+B+C+D≤n) (allowed:allowed5Counts n A B C D):
    ∃ m t, A+B+C+D≤m ∧ m≤n ∧ t≤m*100000000 ∧ betaUpperN n≤t ∧
      Nonempty (WordCert m t (List.replicate (m-(A+B+C+D)) 0++patternList A B C D)):=by
  have hAhi:A≤4:=by omega
  interval_cases A
  · have hBhi:B≤4:=by omega
    interval_cases B
    · have hChi:C≤4:=by omega
      interval_cases C
      · have hDhi:D≤4:=by omega
        have hDlo:2≤D:=by omega
        interval_cases D
        · have hmin : 2≤n := by
            unfold allowed5Counts at allowed
            omega
          by_cases hsmall2:n=2
          · subst n
            refine ⟨2,69098600,by decide,by decide,by decide,by decide,?_⟩
            exact ⟨by simpa [patternList] using cert.Small2C44⟩
          have hbig:3≤n := by omega
          refine ⟨3,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small3C44⟩
        · have hmin : 3≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:3≤n := by omega
          refine ⟨3,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small3C444⟩
        · have hmin : 4≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:4≤n := by omega
          refine ⟨4,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small4C4444⟩
      · have hDhi:D≤3:=by omega
        have hDlo:1≤D:=by omega
        interval_cases D
        · have hmin : 4≤n := by
            unfold allowed5Counts at allowed
            omega
          by_cases hsmall4:n=4
          · subst n
            refine ⟨4,80880800,by decide,by decide,by decide,by decide,?_⟩
            exact ⟨by simpa [patternList] using cert.Small4C34⟩
          have hbig:5≤n := by omega
          refine ⟨5,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small5C34⟩
        · have hmin : 3≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:3≤n := by omega
          refine ⟨3,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small3C344⟩
        · have hmin : 4≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:4≤n := by omega
          refine ⟨4,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small4C3444⟩
      · have hDhi:D≤2:=by omega
        interval_cases D
        · have hmin : 2≤n := by
            unfold allowed5Counts at allowed
            omega
          by_cases hsmall2:n=2
          · subst n
            refine ⟨2,69098600,by decide,by decide,by decide,by decide,?_⟩
            exact ⟨by simpa [patternList] using cert.Small2C33⟩
          have hbig:3≤n := by omega
          refine ⟨3,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small3C33⟩
        · have hmin : 5≤n := by
            unfold allowed5Counts at allowed
            omega
          by_cases hsmall5:n=5
          · subst n
            refine ⟨5,84338000,by decide,by decide,by decide,by decide,?_⟩
            exact ⟨by simpa [patternList] using cert.Small5C334⟩
          have hbig:6≤n := by omega
          refine ⟨6,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small6C334⟩
        · have hmin : 4≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:4≤n := by omega
          refine ⟨4,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small4C3344⟩
      · have hDhi:D≤1:=by omega
        interval_cases D
        · have hmin : 3≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:3≤n := by omega
          refine ⟨3,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small3C333⟩
        · have hmin : 4≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:4≤n := by omega
          refine ⟨4,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small4C3334⟩
      · have hDhi:D≤0:=by omega
        interval_cases D
        · have hmin : 4≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:4≤n := by omega
          refine ⟨4,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small4C3333⟩
    · have hChi:C≤3:=by omega
      interval_cases C
      · have hDhi:D≤3:=by omega
        have hDlo:1≤D:=by omega
        interval_cases D
        · have hmin : 2≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:2≤n := by omega
          refine ⟨2,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small2C24⟩
        · have hmin : 3≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:3≤n := by omega
          refine ⟨3,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small3C244⟩
        · have hmin : 4≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:4≤n := by omega
          refine ⟨4,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small4C2444⟩
      · have hDhi:D≤2:=by omega
        interval_cases D
        · exfalso
          simp [allowed5Counts] at allowed
        · have hmin : 3≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:3≤n := by omega
          refine ⟨3,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small3C234⟩
        · have hmin : 4≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:4≤n := by omega
          refine ⟨4,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small4C2344⟩
      · have hDhi:D≤1:=by omega
        interval_cases D
        · have hmin : 7≤n := by
            unfold allowed5Counts at allowed
            omega
          by_cases hsmall7:n=7
          · subst n
            refine ⟨7,88745500,by decide,by decide,by decide,by decide,?_⟩
            exact ⟨by simpa [patternList] using cert.Small7C233⟩
          have hbig:8≤n := by omega
          refine ⟨8,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small8C233⟩
        · have hmin : 4≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:4≤n := by omega
          refine ⟨4,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small4C2334⟩
      · have hDhi:D≤0:=by omega
        interval_cases D
        · have hmin : 4≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:4≤n := by omega
          refine ⟨4,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small4C2333⟩
    · have hChi:C≤2:=by omega
      interval_cases C
      · have hDhi:D≤2:=by omega
        interval_cases D
        · have hmin : 2≤n := by
            unfold allowed5Counts at allowed
            omega
          by_cases hsmall2:n=2
          · subst n
            refine ⟨2,69098600,by decide,by decide,by decide,by decide,?_⟩
            exact ⟨by simpa [patternList] using cert.Small2C22⟩
          have hbig:3≤n := by omega
          refine ⟨3,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small3C22⟩
        · have hmin : 3≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:3≤n := by omega
          refine ⟨3,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small3C224⟩
        · have hmin : 4≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:4≤n := by omega
          refine ⟨4,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small4C2244⟩
      · have hDhi:D≤1:=by omega
        interval_cases D
        · have hmin : 7≤n := by
            unfold allowed5Counts at allowed
            omega
          by_cases hsmall7:n=7
          · subst n
            refine ⟨7,88745500,by decide,by decide,by decide,by decide,?_⟩
            exact ⟨by simpa [patternList] using cert.Small7C223⟩
          have hbig:8≤n := by omega
          refine ⟨8,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small8C223⟩
        · have hmin : 4≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:4≤n := by omega
          refine ⟨4,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small4C2234⟩
      · have hDhi:D≤0:=by omega
        interval_cases D
        · have hmin : 9≤n := by
            unfold allowed5Counts at allowed
            omega
          by_cases hsmall9:n=9
          · subst n
            refine ⟨9,91338500,by decide,by decide,by decide,by decide,?_⟩
            exact ⟨by simpa [patternList] using cert.Small9C2233⟩
          have hbig:10≤n := by omega
          refine ⟨10,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small10C2233⟩
    · have hChi:C≤1:=by omega
      interval_cases C
      · have hDhi:D≤1:=by omega
        interval_cases D
        · have hmin : 3≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:3≤n := by omega
          refine ⟨3,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small3C222⟩
        · have hmin : 4≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:4≤n := by omega
          refine ⟨4,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small4C2224⟩
      · have hDhi:D≤0:=by omega
        interval_cases D
        · have hmin : 4≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:4≤n := by omega
          refine ⟨4,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small4C2223⟩
    · have hChi:C≤0:=by omega
      interval_cases C
      · have hDhi:D≤0:=by omega
        interval_cases D
        · have hmin : 4≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:4≤n := by omega
          refine ⟨4,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small4C2222⟩
  · have hBhi:B≤3:=by omega
    interval_cases B
    · have hChi:C≤3:=by omega
      interval_cases C
      · have hDhi:D≤3:=by omega
        have hDlo:1≤D:=by omega
        interval_cases D
        · exfalso
          simp [allowed5Counts] at allowed
        · have hmin : 3≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:3≤n := by omega
          refine ⟨3,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small3C144⟩
        · have hmin : 4≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:4≤n := by omega
          refine ⟨4,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small4C1444⟩
      · have hDhi:D≤2:=by omega
        interval_cases D
        · have hmin : 2≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:2≤n := by omega
          refine ⟨2,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small2C13⟩
        · have hmin : 3≤n := by
            unfold allowed5Counts at allowed
            omega
          by_cases hsmall3:n=3
          · subst n
            refine ⟨3,76020000,by decide,by decide,by decide,by decide,?_⟩
            exact ⟨by simpa [patternList] using cert.Small3C134⟩
          have hbig:4≤n := by omega
          refine ⟨4,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small4C134⟩
        · have hmin : 4≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:4≤n := by omega
          refine ⟨4,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small4C1344⟩
      · have hDhi:D≤1:=by omega
        interval_cases D
        · have hmin : 3≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:3≤n := by omega
          refine ⟨3,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small3C133⟩
        · have hmin : 4≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:4≤n := by omega
          refine ⟨4,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small4C1334⟩
      · have hDhi:D≤0:=by omega
        interval_cases D
        · have hmin : 4≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:4≤n := by omega
          refine ⟨4,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small4C1333⟩
    · have hChi:C≤2:=by omega
      interval_cases C
      · have hDhi:D≤2:=by omega
        interval_cases D
        · have hmin : 4≤n := by
            unfold allowed5Counts at allowed
            omega
          by_cases hsmall4:n=4
          · subst n
            refine ⟨4,80880800,by decide,by decide,by decide,by decide,?_⟩
            exact ⟨by simpa [patternList] using cert.Small4C12⟩
          have hbig:5≤n := by omega
          refine ⟨5,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small5C12⟩
        · have hmin : 3≤n := by
            unfold allowed5Counts at allowed
            omega
          by_cases hsmall3:n=3
          · subst n
            refine ⟨3,76020000,by decide,by decide,by decide,by decide,?_⟩
            exact ⟨by simpa [patternList] using cert.Small3C124⟩
          have hbig:4≤n := by omega
          refine ⟨4,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small4C124⟩
        · have hmin : 4≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:4≤n := by omega
          refine ⟨4,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small4C1244⟩
      · have hDhi:D≤1:=by omega
        interval_cases D
        · have hmin : 3≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:3≤n := by omega
          refine ⟨3,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small3C123⟩
        · have hmin : 4≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:4≤n := by omega
          refine ⟨4,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small4C1234⟩
      · have hDhi:D≤0:=by omega
        interval_cases D
        · have hmin : 4≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:4≤n := by omega
          refine ⟨4,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small4C1233⟩
    · have hChi:C≤1:=by omega
      interval_cases C
      · have hDhi:D≤1:=by omega
        interval_cases D
        · have hmin : 5≤n := by
            unfold allowed5Counts at allowed
            omega
          by_cases hsmall5:n=5
          · subst n
            refine ⟨5,84338000,by decide,by decide,by decide,by decide,?_⟩
            exact ⟨by simpa [patternList] using cert.Small5C122⟩
          have hbig:6≤n := by omega
          refine ⟨6,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small6C122⟩
        · have hmin : 4≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:4≤n := by omega
          refine ⟨4,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small4C1224⟩
      · have hDhi:D≤0:=by omega
        interval_cases D
        · have hmin : 4≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:4≤n := by omega
          refine ⟨4,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small4C1223⟩
    · have hChi:C≤0:=by omega
      interval_cases C
      · have hDhi:D≤0:=by omega
        interval_cases D
        · have hmin : 4≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:4≤n := by omega
          refine ⟨4,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small4C1222⟩
  · have hBhi:B≤2:=by omega
    interval_cases B
    · have hChi:C≤2:=by omega
      interval_cases C
      · have hDhi:D≤2:=by omega
        interval_cases D
        · have hmin : 2≤n := by
            unfold allowed5Counts at allowed
            omega
          by_cases hsmall2:n=2
          · subst n
            refine ⟨2,69098600,by decide,by decide,by decide,by decide,?_⟩
            exact ⟨by simpa [patternList] using cert.Small2C11⟩
          have hbig:3≤n := by omega
          refine ⟨3,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small3C11⟩
        · have hmin : 3≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:3≤n := by omega
          refine ⟨3,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small3C114⟩
        · have hmin : 4≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:4≤n := by omega
          refine ⟨4,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small4C1144⟩
      · have hDhi:D≤1:=by omega
        interval_cases D
        · have hmin : 3≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:3≤n := by omega
          refine ⟨3,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small3C113⟩
        · have hmin : 4≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:4≤n := by omega
          refine ⟨4,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small4C1134⟩
      · have hDhi:D≤0:=by omega
        interval_cases D
        · have hmin : 4≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:4≤n := by omega
          refine ⟨4,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small4C1133⟩
    · have hChi:C≤1:=by omega
      interval_cases C
      · have hDhi:D≤1:=by omega
        interval_cases D
        · have hmin : 3≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:3≤n := by omega
          refine ⟨3,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small3C112⟩
        · have hmin : 4≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:4≤n := by omega
          refine ⟨4,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small4C1124⟩
      · have hDhi:D≤0:=by omega
        interval_cases D
        · have hmin : 4≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:4≤n := by omega
          refine ⟨4,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small4C1123⟩
    · have hChi:C≤0:=by omega
      interval_cases C
      · have hDhi:D≤0:=by omega
        interval_cases D
        · have hmin : 4≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:4≤n := by omega
          refine ⟨4,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small4C1122⟩
  · have hBhi:B≤1:=by omega
    interval_cases B
    · have hChi:C≤1:=by omega
      interval_cases C
      · have hDhi:D≤1:=by omega
        interval_cases D
        · have hmin : 3≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:3≤n := by omega
          refine ⟨3,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small3C111⟩
        · have hmin : 4≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:4≤n := by omega
          refine ⟨4,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small4C1114⟩
      · have hDhi:D≤0:=by omega
        interval_cases D
        · have hmin : 4≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:4≤n := by omega
          refine ⟨4,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small4C1113⟩
    · have hChi:C≤0:=by omega
      interval_cases C
      · have hDhi:D≤0:=by omega
        interval_cases D
        · have hmin : 4≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:4≤n := by omega
          refine ⟨4,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small4C1112⟩
  · have hBhi:B≤0:=by omega
    interval_cases B
    · have hChi:C≤0:=by omega
      interval_cases C
      · have hDhi:D≤0:=by omega
        interval_cases D
        · have hmin : 4≤n := by
            unfold allowed5Counts at allowed
            omega
          have hbig:4≤n := by omega
          refine ⟨4,95500000,by decide,hbig,by decide,?_,?_⟩
          · exact betaUpperN_le_955 hn hN
          · exact ⟨by simpa [patternList] using cert.Small4C1111⟩

theorem five_small_abs_from_bundle {n:ℕ}(cert:ReducedCertBundle) (r:Fin n→ZMod 5)
    (hn:2≤n)(hN:n≤16)(hq1:2≤nzCount5 r)(hq2:nzCount5 r≤4)
    (allowed:fiveFiniteAllowed r) (u:Perm n→ℝ):
    beta5 n*absPosNorm u≤absPosEnergy r u:=by
  have hqN:nzCount5 r≤n :=by unfold nzCount5;simpa using card_filter_le (s:=univ) (fun i:Fin n=>r i≠0)
  rw[count5_partition] at hq1 hq2 hqN
  obtain ⟨m,t,hqm,hm,ht,hT,⟨wc⟩⟩:=finite_dispatch cert n (chargeCount5 r 1) (chargeCount5 r 2)
    (chargeCount5 r 3) (chargeCount5 r 4) hn hN hq1 hq2 hqN allowed
  have hq:nzCount5 r≤m:=by rw[count5_partition];exact hqm
  have hh:=fixed_thin_bound r m t hq hm ht wc.val (by
    intro w hw hp
    apply wc.correct w hw
    simpa [fivePattern,count5_partition] using hp) u
  have hb:=beta5_upper_table n hn (by omega)
  have hcast:(betaUpperN n:ℝ)≤(t:ℝ):=by exact_mod_cast hT
  have hlt:beta5 n≤(t:ℝ)/100000000:=by linarith
  have hnorm:0≤absPosNorm u:=sum_nonneg (fun _ _=>sq_nonneg _)
  exact le_trans (mul_le_mul_of_nonneg_right hlt hnorm) hh

#print axioms five_small_abs_from_bundle
end
end Pancake
