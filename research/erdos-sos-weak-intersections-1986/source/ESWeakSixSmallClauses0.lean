module
public import ESWeakSixSmallBase
@[expose] public section
namespace ErdosSos1986
open Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

theorem smCol0 {G:Finset (Finset (Fin 6))} (h0:smEdge0∉G) (h1:smEdge1∉G) (h2:smEdge2∉G) (h5:smEdge5∉G) (h6:smEdge6∉G) (h9:smEdge9∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,2,2,2,1,0] {smEdge0,smEdge1,smEdge2,smEdge5,smEdge6,smEdge9}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smCol1 {G:Finset (Finset (Fin 6))} (h0:smEdge0∉G) (h1:smEdge1∉G) (h3:smEdge3∉G) (h5:smEdge5∉G) (h7:smEdge7∉G) (h10:smEdge10∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,2,2,1,2,0] {smEdge0,smEdge1,smEdge3,smEdge5,smEdge7,smEdge10}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smCol2 {G:Finset (Finset (Fin 6))} (h0:smEdge0∉G) (h1:smEdge1∉G) (h5:smEdge5∉G) (h12:smEdge12∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,2,2,1,1,0] {smEdge0,smEdge1,smEdge5,smEdge12}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol3 {G:Finset (Finset (Fin 6))} (h0:smEdge0∉G) (h1:smEdge1∉G) (h4:smEdge4∉G) (h5:smEdge5∉G) (h8:smEdge8∉G) (h11:smEdge11∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,2,2,1,0,2] {smEdge0,smEdge1,smEdge4,smEdge5,smEdge8,smEdge11}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smCol4 {G:Finset (Finset (Fin 6))} (h0:smEdge0∉G) (h1:smEdge1∉G) (h5:smEdge5∉G) (h13:smEdge13∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,2,2,1,0,1] {smEdge0,smEdge1,smEdge5,smEdge13}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol5 {G:Finset (Finset (Fin 6))} (h0:smEdge0∉G) (h1:smEdge1∉G) (h5:smEdge5∉G) (h14:smEdge14∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,2,2,1,0,0] {smEdge0,smEdge1,smEdge5,smEdge14}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol6 {G:Finset (Finset (Fin 6))} (h0:smEdge0∉G) (h2:smEdge2∉G) (h3:smEdge3∉G) (h6:smEdge6∉G) (h7:smEdge7∉G) (h12:smEdge12∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,2,1,2,2,0] {smEdge0,smEdge2,smEdge3,smEdge6,smEdge7,smEdge12}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smCol7 {G:Finset (Finset (Fin 6))} (h0:smEdge0∉G) (h2:smEdge2∉G) (h6:smEdge6∉G) (h10:smEdge10∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,2,1,2,1,0] {smEdge0,smEdge2,smEdge6,smEdge10}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol8 {G:Finset (Finset (Fin 6))} (h0:smEdge0∉G) (h2:smEdge2∉G) (h4:smEdge4∉G) (h6:smEdge6∉G) (h8:smEdge8∉G) (h13:smEdge13∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,2,1,2,0,2] {smEdge0,smEdge2,smEdge4,smEdge6,smEdge8,smEdge13}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smCol9 {G:Finset (Finset (Fin 6))} (h0:smEdge0∉G) (h2:smEdge2∉G) (h6:smEdge6∉G) (h11:smEdge11∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,2,1,2,0,1] {smEdge0,smEdge2,smEdge6,smEdge11}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol10 {G:Finset (Finset (Fin 6))} (h0:smEdge0∉G) (h2:smEdge2∉G) (h6:smEdge6∉G) (h14:smEdge14∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,2,1,2,0,0] {smEdge0,smEdge2,smEdge6,smEdge14}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol11 {G:Finset (Finset (Fin 6))} (h0:smEdge0∉G) (h3:smEdge3∉G) (h7:smEdge7∉G) (h9:smEdge9∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,2,1,1,2,0] {smEdge0,smEdge3,smEdge7,smEdge9}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol12 {G:Finset (Finset (Fin 6))} (h0:smEdge0∉G) (h9:smEdge9∉G) (h10:smEdge10∉G) (h12:smEdge12∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,2,1,1,1,0] {smEdge0,smEdge9,smEdge10,smEdge12}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol13 {G:Finset (Finset (Fin 6))} (h0:smEdge0∉G) (h4:smEdge4∉G) (h8:smEdge8∉G) (h9:smEdge9∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,2,1,1,0,2] {smEdge0,smEdge4,smEdge8,smEdge9}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol14 {G:Finset (Finset (Fin 6))} (h0:smEdge0∉G) (h9:smEdge9∉G) (h11:smEdge11∉G) (h13:smEdge13∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,2,1,1,0,1] {smEdge0,smEdge9,smEdge11,smEdge13}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol15 {G:Finset (Finset (Fin 6))} (h0:smEdge0∉G) (h9:smEdge9∉G) (h14:smEdge14∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,2,1,1,0,0] {smEdge0,smEdge9,smEdge14}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl <;> assumption

theorem smCol16 {G:Finset (Finset (Fin 6))} (h0:smEdge0∉G) (h3:smEdge3∉G) (h4:smEdge4∉G) (h7:smEdge7∉G) (h8:smEdge8∉G) (h14:smEdge14∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,2,1,0,2,2] {smEdge0,smEdge3,smEdge4,smEdge7,smEdge8,smEdge14}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smCol17 {G:Finset (Finset (Fin 6))} (h0:smEdge0∉G) (h3:smEdge3∉G) (h7:smEdge7∉G) (h11:smEdge11∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,2,1,0,2,1] {smEdge0,smEdge3,smEdge7,smEdge11}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol18 {G:Finset (Finset (Fin 6))} (h0:smEdge0∉G) (h3:smEdge3∉G) (h7:smEdge7∉G) (h13:smEdge13∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,2,1,0,2,0] {smEdge0,smEdge3,smEdge7,smEdge13}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol19 {G:Finset (Finset (Fin 6))} (h0:smEdge0∉G) (h4:smEdge4∉G) (h8:smEdge8∉G) (h10:smEdge10∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,2,1,0,1,2] {smEdge0,smEdge4,smEdge8,smEdge10}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol20 {G:Finset (Finset (Fin 6))} (h0:smEdge0∉G) (h10:smEdge10∉G) (h11:smEdge11∉G) (h14:smEdge14∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,2,1,0,1,1] {smEdge0,smEdge10,smEdge11,smEdge14}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol21 {G:Finset (Finset (Fin 6))} (h0:smEdge0∉G) (h10:smEdge10∉G) (h13:smEdge13∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,2,1,0,1,0] {smEdge0,smEdge10,smEdge13}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl <;> assumption

theorem smCol22 {G:Finset (Finset (Fin 6))} (h0:smEdge0∉G) (h4:smEdge4∉G) (h8:smEdge8∉G) (h12:smEdge12∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,2,1,0,0,2] {smEdge0,smEdge4,smEdge8,smEdge12}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol23 {G:Finset (Finset (Fin 6))} (h0:smEdge0∉G) (h11:smEdge11∉G) (h12:smEdge12∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,2,1,0,0,1] {smEdge0,smEdge11,smEdge12}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl <;> assumption

theorem smCol24 {G:Finset (Finset (Fin 6))} (h0:smEdge0∉G) (h12:smEdge12∉G) (h13:smEdge13∉G) (h14:smEdge14∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,2,1,0,0,0] {smEdge0,smEdge12,smEdge13,smEdge14}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol25 {G:Finset (Finset (Fin 6))} (h1:smEdge1∉G) (h2:smEdge2∉G) (h3:smEdge3∉G) (h9:smEdge9∉G) (h10:smEdge10∉G) (h12:smEdge12∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,2,2,2,0] {smEdge1,smEdge2,smEdge3,smEdge9,smEdge10,smEdge12}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smCol26 {G:Finset (Finset (Fin 6))} (h1:smEdge1∉G) (h2:smEdge2∉G) (h7:smEdge7∉G) (h9:smEdge9∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,2,2,1,0] {smEdge1,smEdge2,smEdge7,smEdge9}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol27 {G:Finset (Finset (Fin 6))} (h1:smEdge1∉G) (h2:smEdge2∉G) (h4:smEdge4∉G) (h9:smEdge9∉G) (h11:smEdge11∉G) (h13:smEdge13∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,2,2,0,2] {smEdge1,smEdge2,smEdge4,smEdge9,smEdge11,smEdge13}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smCol28 {G:Finset (Finset (Fin 6))} (h1:smEdge1∉G) (h2:smEdge2∉G) (h8:smEdge8∉G) (h9:smEdge9∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,2,2,0,1] {smEdge1,smEdge2,smEdge8,smEdge9}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol29 {G:Finset (Finset (Fin 6))} (h1:smEdge1∉G) (h2:smEdge2∉G) (h9:smEdge9∉G) (h14:smEdge14∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,2,2,0,0] {smEdge1,smEdge2,smEdge9,smEdge14}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol30 {G:Finset (Finset (Fin 6))} (h1:smEdge1∉G) (h3:smEdge3∉G) (h6:smEdge6∉G) (h10:smEdge10∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,2,1,2,0] {smEdge1,smEdge3,smEdge6,smEdge10}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol31 {G:Finset (Finset (Fin 6))} (h1:smEdge1∉G) (h6:smEdge6∉G) (h7:smEdge7∉G) (h12:smEdge12∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,2,1,1,0] {smEdge1,smEdge6,smEdge7,smEdge12}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol32 {G:Finset (Finset (Fin 6))} (h1:smEdge1∉G) (h4:smEdge4∉G) (h6:smEdge6∉G) (h11:smEdge11∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,2,1,0,2] {smEdge1,smEdge4,smEdge6,smEdge11}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol33 {G:Finset (Finset (Fin 6))} (h1:smEdge1∉G) (h6:smEdge6∉G) (h8:smEdge8∉G) (h13:smEdge13∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,2,1,0,1] {smEdge1,smEdge6,smEdge8,smEdge13}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol34 {G:Finset (Finset (Fin 6))} (h1:smEdge1∉G) (h6:smEdge6∉G) (h14:smEdge14∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,2,1,0,0] {smEdge1,smEdge6,smEdge14}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl <;> assumption

theorem smCol35 {G:Finset (Finset (Fin 6))} (h1:smEdge1∉G) (h3:smEdge3∉G) (h4:smEdge4∉G) (h10:smEdge10∉G) (h11:smEdge11∉G) (h14:smEdge14∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,2,0,2,2] {smEdge1,smEdge3,smEdge4,smEdge10,smEdge11,smEdge14}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smCol36 {G:Finset (Finset (Fin 6))} (h1:smEdge1∉G) (h3:smEdge3∉G) (h8:smEdge8∉G) (h10:smEdge10∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,2,0,2,1] {smEdge1,smEdge3,smEdge8,smEdge10}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol37 {G:Finset (Finset (Fin 6))} (h1:smEdge1∉G) (h3:smEdge3∉G) (h10:smEdge10∉G) (h13:smEdge13∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,2,0,2,0] {smEdge1,smEdge3,smEdge10,smEdge13}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol38 {G:Finset (Finset (Fin 6))} (h1:smEdge1∉G) (h4:smEdge4∉G) (h7:smEdge7∉G) (h11:smEdge11∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,2,0,1,2] {smEdge1,smEdge4,smEdge7,smEdge11}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol39 {G:Finset (Finset (Fin 6))} (h1:smEdge1∉G) (h7:smEdge7∉G) (h8:smEdge8∉G) (h14:smEdge14∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,2,0,1,1] {smEdge1,smEdge7,smEdge8,smEdge14}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol40 {G:Finset (Finset (Fin 6))} (h1:smEdge1∉G) (h7:smEdge7∉G) (h13:smEdge13∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,2,0,1,0] {smEdge1,smEdge7,smEdge13}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl <;> assumption

theorem smCol41 {G:Finset (Finset (Fin 6))} (h1:smEdge1∉G) (h4:smEdge4∉G) (h11:smEdge11∉G) (h12:smEdge12∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,2,0,0,2] {smEdge1,smEdge4,smEdge11,smEdge12}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol42 {G:Finset (Finset (Fin 6))} (h1:smEdge1∉G) (h8:smEdge8∉G) (h12:smEdge12∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,2,0,0,1] {smEdge1,smEdge8,smEdge12}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl <;> assumption

theorem smCol43 {G:Finset (Finset (Fin 6))} (h1:smEdge1∉G) (h12:smEdge12∉G) (h13:smEdge13∉G) (h14:smEdge14∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,2,0,0,0] {smEdge1,smEdge12,smEdge13,smEdge14}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol44 {G:Finset (Finset (Fin 6))} (h2:smEdge2∉G) (h3:smEdge3∉G) (h5:smEdge5∉G) (h12:smEdge12∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,1,2,2,0] {smEdge2,smEdge3,smEdge5,smEdge12}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

end ErdosSos1986
