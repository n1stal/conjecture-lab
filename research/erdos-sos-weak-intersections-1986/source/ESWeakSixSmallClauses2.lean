module
public import ESWeakSixSmallClauses1
@[expose] public section
namespace ErdosSos1986
open Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

theorem smObs90 {G:Finset (Finset (Fin 6))} (hk:GraphK4Free G) (h0:smEdge0∈G) (h1:smEdge1∈G) (h2:smEdge2∈G) (h5:smEdge5∈G) (h6:smEdge6∈G) (h9:smEdge9∈G) : GraphColorable 3 G := by
  apply six_cert_k4 hk {0,1,2,3} {smEdge0,smEdge1,smEdge2,smEdge5,smEdge6,smEdge9} (by decide) (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs91 {G:Finset (Finset (Fin 6))} (hk:GraphK4Free G) (h0:smEdge0∈G) (h1:smEdge1∈G) (h3:smEdge3∈G) (h5:smEdge5∈G) (h7:smEdge7∈G) (h10:smEdge10∈G) : GraphColorable 3 G := by
  apply six_cert_k4 hk {0,1,2,4} {smEdge0,smEdge1,smEdge3,smEdge5,smEdge7,smEdge10} (by decide) (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs92 {G:Finset (Finset (Fin 6))} (hk:GraphK4Free G) (h0:smEdge0∈G) (h1:smEdge1∈G) (h4:smEdge4∈G) (h5:smEdge5∈G) (h8:smEdge8∈G) (h11:smEdge11∈G) : GraphColorable 3 G := by
  apply six_cert_k4 hk {0,1,2,5} {smEdge0,smEdge1,smEdge4,smEdge5,smEdge8,smEdge11} (by decide) (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs93 {G:Finset (Finset (Fin 6))} (hk:GraphK4Free G) (h0:smEdge0∈G) (h2:smEdge2∈G) (h3:smEdge3∈G) (h6:smEdge6∈G) (h7:smEdge7∈G) (h12:smEdge12∈G) : GraphColorable 3 G := by
  apply six_cert_k4 hk {0,1,3,4} {smEdge0,smEdge2,smEdge3,smEdge6,smEdge7,smEdge12} (by decide) (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs94 {G:Finset (Finset (Fin 6))} (hk:GraphK4Free G) (h0:smEdge0∈G) (h2:smEdge2∈G) (h4:smEdge4∈G) (h6:smEdge6∈G) (h8:smEdge8∈G) (h13:smEdge13∈G) : GraphColorable 3 G := by
  apply six_cert_k4 hk {0,1,3,5} {smEdge0,smEdge2,smEdge4,smEdge6,smEdge8,smEdge13} (by decide) (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs95 {G:Finset (Finset (Fin 6))} (hk:GraphK4Free G) (h0:smEdge0∈G) (h3:smEdge3∈G) (h4:smEdge4∈G) (h7:smEdge7∈G) (h8:smEdge8∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_k4 hk {0,1,4,5} {smEdge0,smEdge3,smEdge4,smEdge7,smEdge8,smEdge14} (by decide) (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs96 {G:Finset (Finset (Fin 6))} (hk:GraphK4Free G) (h1:smEdge1∈G) (h2:smEdge2∈G) (h3:smEdge3∈G) (h9:smEdge9∈G) (h10:smEdge10∈G) (h12:smEdge12∈G) : GraphColorable 3 G := by
  apply six_cert_k4 hk {0,2,3,4} {smEdge1,smEdge2,smEdge3,smEdge9,smEdge10,smEdge12} (by decide) (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs97 {G:Finset (Finset (Fin 6))} (hk:GraphK4Free G) (h1:smEdge1∈G) (h2:smEdge2∈G) (h4:smEdge4∈G) (h9:smEdge9∈G) (h11:smEdge11∈G) (h13:smEdge13∈G) : GraphColorable 3 G := by
  apply six_cert_k4 hk {0,2,3,5} {smEdge1,smEdge2,smEdge4,smEdge9,smEdge11,smEdge13} (by decide) (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs98 {G:Finset (Finset (Fin 6))} (hk:GraphK4Free G) (h1:smEdge1∈G) (h3:smEdge3∈G) (h4:smEdge4∈G) (h10:smEdge10∈G) (h11:smEdge11∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_k4 hk {0,2,4,5} {smEdge1,smEdge3,smEdge4,smEdge10,smEdge11,smEdge14} (by decide) (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs99 {G:Finset (Finset (Fin 6))} (hk:GraphK4Free G) (h2:smEdge2∈G) (h3:smEdge3∈G) (h4:smEdge4∈G) (h12:smEdge12∈G) (h13:smEdge13∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_k4 hk {0,3,4,5} {smEdge2,smEdge3,smEdge4,smEdge12,smEdge13,smEdge14} (by decide) (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs100 {G:Finset (Finset (Fin 6))} (hk:GraphK4Free G) (h5:smEdge5∈G) (h6:smEdge6∈G) (h7:smEdge7∈G) (h9:smEdge9∈G) (h10:smEdge10∈G) (h12:smEdge12∈G) : GraphColorable 3 G := by
  apply six_cert_k4 hk {1,2,3,4} {smEdge5,smEdge6,smEdge7,smEdge9,smEdge10,smEdge12} (by decide) (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs101 {G:Finset (Finset (Fin 6))} (hk:GraphK4Free G) (h5:smEdge5∈G) (h6:smEdge6∈G) (h8:smEdge8∈G) (h9:smEdge9∈G) (h11:smEdge11∈G) (h13:smEdge13∈G) : GraphColorable 3 G := by
  apply six_cert_k4 hk {1,2,3,5} {smEdge5,smEdge6,smEdge8,smEdge9,smEdge11,smEdge13} (by decide) (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs102 {G:Finset (Finset (Fin 6))} (hk:GraphK4Free G) (h5:smEdge5∈G) (h7:smEdge7∈G) (h8:smEdge8∈G) (h10:smEdge10∈G) (h11:smEdge11∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_k4 hk {1,2,4,5} {smEdge5,smEdge7,smEdge8,smEdge10,smEdge11,smEdge14} (by decide) (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs103 {G:Finset (Finset (Fin 6))} (hk:GraphK4Free G) (h6:smEdge6∈G) (h7:smEdge7∈G) (h8:smEdge8∈G) (h12:smEdge12∈G) (h13:smEdge13∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_k4 hk {1,3,4,5} {smEdge6,smEdge7,smEdge8,smEdge12,smEdge13,smEdge14} (by decide) (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs104 {G:Finset (Finset (Fin 6))} (hk:GraphK4Free G) (h9:smEdge9∈G) (h10:smEdge10∈G) (h11:smEdge11∈G) (h12:smEdge12∈G) (h13:smEdge13∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_k4 hk {2,3,4,5} {smEdge9,smEdge10,smEdge11,smEdge12,smEdge13,smEdge14} (by decide) (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs105 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h1:smEdge1∈G) (h2:smEdge2∈G) (h3:smEdge3∈G) (h4:smEdge4∈G) (h7:smEdge7∈G) (h8:smEdge8∈G) (h9:smEdge9∈G) (h11:smEdge11∈G) (h12:smEdge12∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge1,smEdge2,smEdge3,smEdge4,smEdge7,smEdge8,smEdge9,smEdge11,smEdge12} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs106 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h3:smEdge3∈G) (h4:smEdge4∈G) (h5:smEdge5∈G) (h6:smEdge6∈G) (h7:smEdge7∈G) (h8:smEdge8∈G) (h9:smEdge9∈G) (h11:smEdge11∈G) (h12:smEdge12∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge3,smEdge4,smEdge5,smEdge6,smEdge7,smEdge8,smEdge9,smEdge11,smEdge12} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs107 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h1:smEdge1∈G) (h2:smEdge2∈G) (h3:smEdge3∈G) (h4:smEdge4∈G) (h6:smEdge6∈G) (h8:smEdge8∈G) (h10:smEdge10∈G) (h11:smEdge11∈G) (h12:smEdge12∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge1,smEdge2,smEdge3,smEdge4,smEdge6,smEdge8,smEdge10,smEdge11,smEdge12} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs108 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h2:smEdge2∈G) (h4:smEdge4∈G) (h5:smEdge5∈G) (h6:smEdge6∈G) (h7:smEdge7∈G) (h8:smEdge8∈G) (h10:smEdge10∈G) (h11:smEdge11∈G) (h12:smEdge12∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge2,smEdge4,smEdge5,smEdge6,smEdge7,smEdge8,smEdge10,smEdge11,smEdge12} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs109 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h1:smEdge1∈G) (h3:smEdge3∈G) (h4:smEdge4∈G) (h5:smEdge5∈G) (h6:smEdge6∈G) (h8:smEdge8∈G) (h9:smEdge9∈G) (h10:smEdge10∈G) (h11:smEdge11∈G) (h12:smEdge12∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge1,smEdge3,smEdge4,smEdge5,smEdge6,smEdge8,smEdge9,smEdge10,smEdge11,smEdge12} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs110 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h1:smEdge1∈G) (h2:smEdge2∈G) (h4:smEdge4∈G) (h5:smEdge5∈G) (h7:smEdge7∈G) (h8:smEdge8∈G) (h9:smEdge9∈G) (h10:smEdge10∈G) (h11:smEdge11∈G) (h12:smEdge12∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge1,smEdge2,smEdge4,smEdge5,smEdge7,smEdge8,smEdge9,smEdge10,smEdge11,smEdge12} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs111 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h1:smEdge1∈G) (h2:smEdge2∈G) (h3:smEdge3∈G) (h4:smEdge4∈G) (h7:smEdge7∈G) (h8:smEdge8∈G) (h9:smEdge9∈G) (h10:smEdge10∈G) (h13:smEdge13∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge1,smEdge2,smEdge3,smEdge4,smEdge7,smEdge8,smEdge9,smEdge10,smEdge13} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs112 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h3:smEdge3∈G) (h4:smEdge4∈G) (h5:smEdge5∈G) (h6:smEdge6∈G) (h7:smEdge7∈G) (h8:smEdge8∈G) (h9:smEdge9∈G) (h10:smEdge10∈G) (h13:smEdge13∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge3,smEdge4,smEdge5,smEdge6,smEdge7,smEdge8,smEdge9,smEdge10,smEdge13} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs113 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h1:smEdge1∈G) (h2:smEdge2∈G) (h3:smEdge3∈G) (h4:smEdge4∈G) (h6:smEdge6∈G) (h7:smEdge7∈G) (h10:smEdge10∈G) (h11:smEdge11∈G) (h13:smEdge13∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge1,smEdge2,smEdge3,smEdge4,smEdge6,smEdge7,smEdge10,smEdge11,smEdge13} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs114 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h2:smEdge2∈G) (h3:smEdge3∈G) (h5:smEdge5∈G) (h6:smEdge6∈G) (h7:smEdge7∈G) (h8:smEdge8∈G) (h10:smEdge10∈G) (h11:smEdge11∈G) (h13:smEdge13∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge2,smEdge3,smEdge5,smEdge6,smEdge7,smEdge8,smEdge10,smEdge11,smEdge13} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs115 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h1:smEdge1∈G) (h3:smEdge3∈G) (h4:smEdge4∈G) (h5:smEdge5∈G) (h6:smEdge6∈G) (h7:smEdge7∈G) (h9:smEdge9∈G) (h10:smEdge10∈G) (h11:smEdge11∈G) (h13:smEdge13∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge1,smEdge3,smEdge4,smEdge5,smEdge6,smEdge7,smEdge9,smEdge10,smEdge11,smEdge13} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs116 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h1:smEdge1∈G) (h2:smEdge2∈G) (h3:smEdge3∈G) (h5:smEdge5∈G) (h7:smEdge7∈G) (h8:smEdge8∈G) (h9:smEdge9∈G) (h10:smEdge10∈G) (h11:smEdge11∈G) (h13:smEdge13∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge1,smEdge2,smEdge3,smEdge5,smEdge7,smEdge8,smEdge9,smEdge10,smEdge11,smEdge13} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs117 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h1:smEdge1∈G) (h2:smEdge2∈G) (h3:smEdge3∈G) (h4:smEdge4∈G) (h5:smEdge5∈G) (h8:smEdge8∈G) (h10:smEdge10∈G) (h12:smEdge12∈G) (h13:smEdge13∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge1,smEdge2,smEdge3,smEdge4,smEdge5,smEdge8,smEdge10,smEdge12,smEdge13} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs118 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h1:smEdge1∈G) (h4:smEdge4∈G) (h5:smEdge5∈G) (h6:smEdge6∈G) (h7:smEdge7∈G) (h8:smEdge8∈G) (h10:smEdge10∈G) (h12:smEdge12∈G) (h13:smEdge13∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge1,smEdge4,smEdge5,smEdge6,smEdge7,smEdge8,smEdge10,smEdge12,smEdge13} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs119 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h2:smEdge2∈G) (h3:smEdge3∈G) (h4:smEdge4∈G) (h5:smEdge5∈G) (h6:smEdge6∈G) (h8:smEdge8∈G) (h9:smEdge9∈G) (h10:smEdge10∈G) (h12:smEdge12∈G) (h13:smEdge13∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge2,smEdge3,smEdge4,smEdge5,smEdge6,smEdge8,smEdge9,smEdge10,smEdge12,smEdge13} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs120 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h1:smEdge1∈G) (h2:smEdge2∈G) (h4:smEdge4∈G) (h6:smEdge6∈G) (h7:smEdge7∈G) (h8:smEdge8∈G) (h9:smEdge9∈G) (h10:smEdge10∈G) (h12:smEdge12∈G) (h13:smEdge13∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge1,smEdge2,smEdge4,smEdge6,smEdge7,smEdge8,smEdge9,smEdge10,smEdge12,smEdge13} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs121 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h1:smEdge1∈G) (h2:smEdge2∈G) (h3:smEdge3∈G) (h4:smEdge4∈G) (h5:smEdge5∈G) (h7:smEdge7∈G) (h11:smEdge11∈G) (h12:smEdge12∈G) (h13:smEdge13∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge1,smEdge2,smEdge3,smEdge4,smEdge5,smEdge7,smEdge11,smEdge12,smEdge13} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs122 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h1:smEdge1∈G) (h3:smEdge3∈G) (h5:smEdge5∈G) (h6:smEdge6∈G) (h7:smEdge7∈G) (h8:smEdge8∈G) (h11:smEdge11∈G) (h12:smEdge12∈G) (h13:smEdge13∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge1,smEdge3,smEdge5,smEdge6,smEdge7,smEdge8,smEdge11,smEdge12,smEdge13} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs123 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h2:smEdge2∈G) (h3:smEdge3∈G) (h4:smEdge4∈G) (h5:smEdge5∈G) (h6:smEdge6∈G) (h7:smEdge7∈G) (h9:smEdge9∈G) (h11:smEdge11∈G) (h12:smEdge12∈G) (h13:smEdge13∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge2,smEdge3,smEdge4,smEdge5,smEdge6,smEdge7,smEdge9,smEdge11,smEdge12,smEdge13} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs124 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h1:smEdge1∈G) (h2:smEdge2∈G) (h3:smEdge3∈G) (h6:smEdge6∈G) (h7:smEdge7∈G) (h8:smEdge8∈G) (h9:smEdge9∈G) (h11:smEdge11∈G) (h12:smEdge12∈G) (h13:smEdge13∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge1,smEdge2,smEdge3,smEdge6,smEdge7,smEdge8,smEdge9,smEdge11,smEdge12,smEdge13} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs125 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h1:smEdge1∈G) (h4:smEdge4∈G) (h5:smEdge5∈G) (h7:smEdge7∈G) (h9:smEdge9∈G) (h10:smEdge10∈G) (h11:smEdge11∈G) (h12:smEdge12∈G) (h13:smEdge13∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge1,smEdge4,smEdge5,smEdge7,smEdge9,smEdge10,smEdge11,smEdge12,smEdge13} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs126 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h2:smEdge2∈G) (h4:smEdge4∈G) (h6:smEdge6∈G) (h7:smEdge7∈G) (h9:smEdge9∈G) (h10:smEdge10∈G) (h11:smEdge11∈G) (h12:smEdge12∈G) (h13:smEdge13∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge2,smEdge4,smEdge6,smEdge7,smEdge9,smEdge10,smEdge11,smEdge12,smEdge13} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs127 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h1:smEdge1∈G) (h3:smEdge3∈G) (h5:smEdge5∈G) (h8:smEdge8∈G) (h9:smEdge9∈G) (h10:smEdge10∈G) (h11:smEdge11∈G) (h12:smEdge12∈G) (h13:smEdge13∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge1,smEdge3,smEdge5,smEdge8,smEdge9,smEdge10,smEdge11,smEdge12,smEdge13} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs128 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h2:smEdge2∈G) (h3:smEdge3∈G) (h6:smEdge6∈G) (h8:smEdge8∈G) (h9:smEdge9∈G) (h10:smEdge10∈G) (h11:smEdge11∈G) (h12:smEdge12∈G) (h13:smEdge13∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge2,smEdge3,smEdge6,smEdge8,smEdge9,smEdge10,smEdge11,smEdge12,smEdge13} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs129 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h1:smEdge1∈G) (h2:smEdge2∈G) (h3:smEdge3∈G) (h4:smEdge4∈G) (h6:smEdge6∈G) (h8:smEdge8∈G) (h9:smEdge9∈G) (h10:smEdge10∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge1,smEdge2,smEdge3,smEdge4,smEdge6,smEdge8,smEdge9,smEdge10,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs130 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h2:smEdge2∈G) (h4:smEdge4∈G) (h5:smEdge5∈G) (h6:smEdge6∈G) (h7:smEdge7∈G) (h8:smEdge8∈G) (h9:smEdge9∈G) (h10:smEdge10∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge2,smEdge4,smEdge5,smEdge6,smEdge7,smEdge8,smEdge9,smEdge10,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs131 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h1:smEdge1∈G) (h2:smEdge2∈G) (h3:smEdge3∈G) (h4:smEdge4∈G) (h6:smEdge6∈G) (h7:smEdge7∈G) (h9:smEdge9∈G) (h11:smEdge11∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge1,smEdge2,smEdge3,smEdge4,smEdge6,smEdge7,smEdge9,smEdge11,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs132 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h2:smEdge2∈G) (h3:smEdge3∈G) (h5:smEdge5∈G) (h6:smEdge6∈G) (h7:smEdge7∈G) (h8:smEdge8∈G) (h9:smEdge9∈G) (h11:smEdge11∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge2,smEdge3,smEdge5,smEdge6,smEdge7,smEdge8,smEdge9,smEdge11,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs133 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h1:smEdge1∈G) (h2:smEdge2∈G) (h4:smEdge4∈G) (h5:smEdge5∈G) (h6:smEdge6∈G) (h7:smEdge7∈G) (h9:smEdge9∈G) (h10:smEdge10∈G) (h11:smEdge11∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge1,smEdge2,smEdge4,smEdge5,smEdge6,smEdge7,smEdge9,smEdge10,smEdge11,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs134 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h1:smEdge1∈G) (h2:smEdge2∈G) (h3:smEdge3∈G) (h5:smEdge5∈G) (h6:smEdge6∈G) (h8:smEdge8∈G) (h9:smEdge9∈G) (h10:smEdge10∈G) (h11:smEdge11∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge1,smEdge2,smEdge3,smEdge5,smEdge6,smEdge8,smEdge9,smEdge10,smEdge11,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

end ErdosSos1986
