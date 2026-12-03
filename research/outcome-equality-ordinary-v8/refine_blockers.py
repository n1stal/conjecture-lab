#!/usr/bin/env python3
"""Constant array lookup for exact smaller signed and diagonal blocker
determinant checks. Keeps already-checked symmetric modules byte-identical."""
import re
from pathlib import Path
L=Path(__file__).resolve().parent/'lean'
for p in sorted(L.glob('OrdExCol[AH][0-7].lean')):
    s=p.read_text()
    s=re.sub(r'  words:=!\[([\s\S]*?)\]\n  rows:=!',r'  words:=fun i=>(#[\1] : Array PairWord).getD i.val ⟨⟨⟨0,0,0,0⟩,⟨0,0,0,0⟩⟩,⟨⟨0,0,0,0⟩,⟨0,0,0,0⟩⟩,(0,0),(0,0)⟩\n  rows:=!',s)
    s=re.sub(r'  rows:=!\[(.*?)\]\n',r'  rows:=fun i=>(#[\1] : Array TernaryRank.Packed).getD i.val (0,0)\n',s)
    s=re.sub(r'  inv:=!\[(.*?)\]\n',r'  inv:=fun i=>(#[\1] : Array TernaryRank.Packed).getD i.val (0,0)\n',s)
    p.write_text(s)
