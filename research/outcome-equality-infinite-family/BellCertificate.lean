module
public import BellTreeRunner
public import SmellsCore
@[expose] public section
namespace BellOrdinary
set_option maxHeartbeats 0
set_option maxRecDepth 10000
def bothTest (s : Nat) : Bool := unitTest s && (HLSmells.loss (asgA s) (asgB s) == 1)
def bothBlock (s t : Nat) : Bool := (List.range t).all fun j => bothTest (s+j)
theorem b0 : bothBlock 0 16 = true := by decide +kernel
theorem b1 : bothBlock 16 16 = true := by decide +kernel
theorem b2 : bothBlock 32 16 = true := by decide +kernel
theorem b3 : bothBlock 48 16 = true := by decide +kernel
theorem b4 : bothBlock 64 16 = true := by decide +kernel
theorem b5 : bothBlock 80 16 = true := by decide +kernel
theorem b6 : bothBlock 96 16 = true := by decide +kernel
theorem b7 : bothBlock 112 16 = true := by decide +kernel
theorem b8 : bothBlock 128 16 = true := by decide +kernel
theorem b9 : bothBlock 144 16 = true := by decide +kernel
theorem b10 : bothBlock 160 16 = true := by decide +kernel
theorem b11 : bothBlock 176 16 = true := by decide +kernel
theorem b12 : bothBlock 192 16 = true := by decide +kernel
theorem b13 : bothBlock 208 16 = true := by decide +kernel
theorem b14 : bothBlock 224 16 = true := by decide +kernel
theorem b15 : bothBlock 240 16 = true := by decide +kernel
theorem b16 : bothBlock 256 16 = true := by decide +kernel
theorem b17 : bothBlock 272 16 = true := by decide +kernel
theorem b18 : bothBlock 288 16 = true := by decide +kernel
theorem b19 : bothBlock 304 16 = true := by decide +kernel
theorem b20 : bothBlock 320 16 = true := by decide +kernel
theorem b21 : bothBlock 336 16 = true := by decide +kernel
theorem b22 : bothBlock 352 16 = true := by decide +kernel
theorem b23 : bothBlock 368 16 = true := by decide +kernel
theorem b24 : bothBlock 384 16 = true := by decide +kernel
theorem b25 : bothBlock 400 16 = true := by decide +kernel
theorem b26 : bothBlock 416 16 = true := by decide +kernel
theorem b27 : bothBlock 432 16 = true := by decide +kernel
theorem b28 : bothBlock 448 16 = true := by decide +kernel
theorem b29 : bothBlock 464 16 = true := by decide +kernel
theorem b30 : bothBlock 480 16 = true := by decide +kernel
theorem b31 : bothBlock 496 16 = true := by decide +kernel
theorem b32 : bothBlock 512 16 = true := by decide +kernel
theorem b33 : bothBlock 528 16 = true := by decide +kernel
theorem b34 : bothBlock 544 16 = true := by decide +kernel
theorem b35 : bothBlock 560 16 = true := by decide +kernel
theorem b36 : bothBlock 576 16 = true := by decide +kernel
theorem b37 : bothBlock 592 16 = true := by decide +kernel
theorem b38 : bothBlock 608 16 = true := by decide +kernel
theorem b39 : bothBlock 624 16 = true := by decide +kernel
theorem b40 : bothBlock 640 16 = true := by decide +kernel
theorem b41 : bothBlock 656 16 = true := by decide +kernel
theorem b42 : bothBlock 672 16 = true := by decide +kernel
theorem b43 : bothBlock 688 16 = true := by decide +kernel
theorem b44 : bothBlock 704 16 = true := by decide +kernel
theorem b45 : bothBlock 720 16 = true := by decide +kernel
theorem b46 : bothBlock 736 16 = true := by decide +kernel
theorem b47 : bothBlock 752 16 = true := by decide +kernel
theorem b48 : bothBlock 768 16 = true := by decide +kernel
theorem b49 : bothBlock 784 16 = true := by decide +kernel
theorem b50 : bothBlock 800 16 = true := by decide +kernel
theorem b51 : bothBlock 816 16 = true := by decide +kernel
theorem b52 : bothBlock 832 16 = true := by decide +kernel
theorem b53 : bothBlock 848 16 = true := by decide +kernel
theorem b54 : bothBlock 864 16 = true := by decide +kernel
theorem b55 : bothBlock 880 16 = true := by decide +kernel
theorem b56 : bothBlock 896 16 = true := by decide +kernel
theorem b57 : bothBlock 912 16 = true := by decide +kernel
theorem b58 : bothBlock 928 16 = true := by decide +kernel
theorem b59 : bothBlock 944 16 = true := by decide +kernel
private theorem block_use {m n s : Nat} (hb:bothBlock m n = true) (lo:m≤s) (hi:s<m+n) : bothTest s = true := by
  have hh := (List.all_eq_true.mp hb) (s-m) (List.mem_range.mpr (by omega))
  simpa [Nat.add_sub_of_le lo] using hh
theorem certificate (i : W) : bothTest i.val = true := by
  have htop := i.isLt
  by_cases h0 : i.val < 16
  · exact block_use b0 (by omega) h0
  by_cases h1 : i.val < 32
  · exact block_use b1 (by omega) h1
  by_cases h2 : i.val < 48
  · exact block_use b2 (by omega) h2
  by_cases h3 : i.val < 64
  · exact block_use b3 (by omega) h3
  by_cases h4 : i.val < 80
  · exact block_use b4 (by omega) h4
  by_cases h5 : i.val < 96
  · exact block_use b5 (by omega) h5
  by_cases h6 : i.val < 112
  · exact block_use b6 (by omega) h6
  by_cases h7 : i.val < 128
  · exact block_use b7 (by omega) h7
  by_cases h8 : i.val < 144
  · exact block_use b8 (by omega) h8
  by_cases h9 : i.val < 160
  · exact block_use b9 (by omega) h9
  by_cases h10 : i.val < 176
  · exact block_use b10 (by omega) h10
  by_cases h11 : i.val < 192
  · exact block_use b11 (by omega) h11
  by_cases h12 : i.val < 208
  · exact block_use b12 (by omega) h12
  by_cases h13 : i.val < 224
  · exact block_use b13 (by omega) h13
  by_cases h14 : i.val < 240
  · exact block_use b14 (by omega) h14
  by_cases h15 : i.val < 256
  · exact block_use b15 (by omega) h15
  by_cases h16 : i.val < 272
  · exact block_use b16 (by omega) h16
  by_cases h17 : i.val < 288
  · exact block_use b17 (by omega) h17
  by_cases h18 : i.val < 304
  · exact block_use b18 (by omega) h18
  by_cases h19 : i.val < 320
  · exact block_use b19 (by omega) h19
  by_cases h20 : i.val < 336
  · exact block_use b20 (by omega) h20
  by_cases h21 : i.val < 352
  · exact block_use b21 (by omega) h21
  by_cases h22 : i.val < 368
  · exact block_use b22 (by omega) h22
  by_cases h23 : i.val < 384
  · exact block_use b23 (by omega) h23
  by_cases h24 : i.val < 400
  · exact block_use b24 (by omega) h24
  by_cases h25 : i.val < 416
  · exact block_use b25 (by omega) h25
  by_cases h26 : i.val < 432
  · exact block_use b26 (by omega) h26
  by_cases h27 : i.val < 448
  · exact block_use b27 (by omega) h27
  by_cases h28 : i.val < 464
  · exact block_use b28 (by omega) h28
  by_cases h29 : i.val < 480
  · exact block_use b29 (by omega) h29
  by_cases h30 : i.val < 496
  · exact block_use b30 (by omega) h30
  by_cases h31 : i.val < 512
  · exact block_use b31 (by omega) h31
  by_cases h32 : i.val < 528
  · exact block_use b32 (by omega) h32
  by_cases h33 : i.val < 544
  · exact block_use b33 (by omega) h33
  by_cases h34 : i.val < 560
  · exact block_use b34 (by omega) h34
  by_cases h35 : i.val < 576
  · exact block_use b35 (by omega) h35
  by_cases h36 : i.val < 592
  · exact block_use b36 (by omega) h36
  by_cases h37 : i.val < 608
  · exact block_use b37 (by omega) h37
  by_cases h38 : i.val < 624
  · exact block_use b38 (by omega) h38
  by_cases h39 : i.val < 640
  · exact block_use b39 (by omega) h39
  by_cases h40 : i.val < 656
  · exact block_use b40 (by omega) h40
  by_cases h41 : i.val < 672
  · exact block_use b41 (by omega) h41
  by_cases h42 : i.val < 688
  · exact block_use b42 (by omega) h42
  by_cases h43 : i.val < 704
  · exact block_use b43 (by omega) h43
  by_cases h44 : i.val < 720
  · exact block_use b44 (by omega) h44
  by_cases h45 : i.val < 736
  · exact block_use b45 (by omega) h45
  by_cases h46 : i.val < 752
  · exact block_use b46 (by omega) h46
  by_cases h47 : i.val < 768
  · exact block_use b47 (by omega) h47
  by_cases h48 : i.val < 784
  · exact block_use b48 (by omega) h48
  by_cases h49 : i.val < 800
  · exact block_use b49 (by omega) h49
  by_cases h50 : i.val < 816
  · exact block_use b50 (by omega) h50
  by_cases h51 : i.val < 832
  · exact block_use b51 (by omega) h51
  by_cases h52 : i.val < 848
  · exact block_use b52 (by omega) h52
  by_cases h53 : i.val < 864
  · exact block_use b53 (by omega) h53
  by_cases h54 : i.val < 880
  · exact block_use b54 (by omega) h54
  by_cases h55 : i.val < 896
  · exact block_use b55 (by omega) h55
  by_cases h56 : i.val < 912
  · exact block_use b56 (by omega) h56
  by_cases h57 : i.val < 928
  · exact block_use b57 (by omega) h57
  by_cases h58 : i.val < 944
  · exact block_use b58 (by omega) h58
  exact block_use b59 (by omega) htop

theorem both_ok (i : W) : stage i.val = 2^i.val ∧ HLSmells.loss (asgA i.val) (asgB i.val) = 1 := by
  simpa only [bothTest, unitTest, Bool.and_eq_true, beq_iff_eq] using certificate i
theorem unitOK (i : W) : stage i.val = 2^i.val := (both_ok i).1
theorem lossOK (i : W) : HLSmells.loss (asgA i.val) (asgB i.val) = 1 := (both_ok i).2
end BellOrdinary

