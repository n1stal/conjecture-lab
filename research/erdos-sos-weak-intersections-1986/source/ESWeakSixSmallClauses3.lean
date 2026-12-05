module
public import ESWeakSixSmallClauses2
@[expose] public section
namespace ErdosSos1986
open Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

theorem smObs135 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h1:smEdge1∈G) (h2:smEdge2∈G) (h3:smEdge3∈G) (h4:smEdge4∈G) (h5:smEdge5∈G) (h8:smEdge8∈G) (h9:smEdge9∈G) (h12:smEdge12∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge1,smEdge2,smEdge3,smEdge4,smEdge5,smEdge8,smEdge9,smEdge12,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs136 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h1:smEdge1∈G) (h4:smEdge4∈G) (h5:smEdge5∈G) (h6:smEdge6∈G) (h7:smEdge7∈G) (h8:smEdge8∈G) (h9:smEdge9∈G) (h12:smEdge12∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge1,smEdge4,smEdge5,smEdge6,smEdge7,smEdge8,smEdge9,smEdge12,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs137 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h2:smEdge2∈G) (h3:smEdge3∈G) (h4:smEdge4∈G) (h5:smEdge5∈G) (h7:smEdge7∈G) (h8:smEdge8∈G) (h9:smEdge9∈G) (h10:smEdge10∈G) (h12:smEdge12∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge2,smEdge3,smEdge4,smEdge5,smEdge7,smEdge8,smEdge9,smEdge10,smEdge12,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs138 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h1:smEdge1∈G) (h3:smEdge3∈G) (h4:smEdge4∈G) (h6:smEdge6∈G) (h7:smEdge7∈G) (h8:smEdge8∈G) (h9:smEdge9∈G) (h10:smEdge10∈G) (h12:smEdge12∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge1,smEdge3,smEdge4,smEdge6,smEdge7,smEdge8,smEdge9,smEdge10,smEdge12,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs139 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h1:smEdge1∈G) (h2:smEdge2∈G) (h3:smEdge3∈G) (h4:smEdge4∈G) (h5:smEdge5∈G) (h6:smEdge6∈G) (h11:smEdge11∈G) (h12:smEdge12∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge1,smEdge2,smEdge3,smEdge4,smEdge5,smEdge6,smEdge11,smEdge12,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs140 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h1:smEdge1∈G) (h2:smEdge2∈G) (h5:smEdge5∈G) (h6:smEdge6∈G) (h7:smEdge7∈G) (h8:smEdge8∈G) (h11:smEdge11∈G) (h12:smEdge12∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge1,smEdge2,smEdge5,smEdge6,smEdge7,smEdge8,smEdge11,smEdge12,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs141 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h2:smEdge2∈G) (h3:smEdge3∈G) (h4:smEdge4∈G) (h5:smEdge5∈G) (h6:smEdge6∈G) (h7:smEdge7∈G) (h10:smEdge10∈G) (h11:smEdge11∈G) (h12:smEdge12∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge2,smEdge3,smEdge4,smEdge5,smEdge6,smEdge7,smEdge10,smEdge11,smEdge12,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs142 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h1:smEdge1∈G) (h2:smEdge2∈G) (h3:smEdge3∈G) (h6:smEdge6∈G) (h7:smEdge7∈G) (h8:smEdge8∈G) (h10:smEdge10∈G) (h11:smEdge11∈G) (h12:smEdge12∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge1,smEdge2,smEdge3,smEdge6,smEdge7,smEdge8,smEdge10,smEdge11,smEdge12,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs143 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h1:smEdge1∈G) (h4:smEdge4∈G) (h5:smEdge5∈G) (h6:smEdge6∈G) (h9:smEdge9∈G) (h10:smEdge10∈G) (h11:smEdge11∈G) (h12:smEdge12∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge1,smEdge4,smEdge5,smEdge6,smEdge9,smEdge10,smEdge11,smEdge12,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs144 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h3:smEdge3∈G) (h4:smEdge4∈G) (h6:smEdge6∈G) (h7:smEdge7∈G) (h9:smEdge9∈G) (h10:smEdge10∈G) (h11:smEdge11∈G) (h12:smEdge12∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge3,smEdge4,smEdge6,smEdge7,smEdge9,smEdge10,smEdge11,smEdge12,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs145 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h1:smEdge1∈G) (h2:smEdge2∈G) (h5:smEdge5∈G) (h8:smEdge8∈G) (h9:smEdge9∈G) (h10:smEdge10∈G) (h11:smEdge11∈G) (h12:smEdge12∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge1,smEdge2,smEdge5,smEdge8,smEdge9,smEdge10,smEdge11,smEdge12,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs146 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h2:smEdge2∈G) (h3:smEdge3∈G) (h7:smEdge7∈G) (h8:smEdge8∈G) (h9:smEdge9∈G) (h10:smEdge10∈G) (h11:smEdge11∈G) (h12:smEdge12∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge2,smEdge3,smEdge7,smEdge8,smEdge9,smEdge10,smEdge11,smEdge12,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs147 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h1:smEdge1∈G) (h2:smEdge2∈G) (h3:smEdge3∈G) (h4:smEdge4∈G) (h5:smEdge5∈G) (h7:smEdge7∈G) (h9:smEdge9∈G) (h13:smEdge13∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge1,smEdge2,smEdge3,smEdge4,smEdge5,smEdge7,smEdge9,smEdge13,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs148 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h1:smEdge1∈G) (h3:smEdge3∈G) (h5:smEdge5∈G) (h6:smEdge6∈G) (h7:smEdge7∈G) (h8:smEdge8∈G) (h9:smEdge9∈G) (h13:smEdge13∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge1,smEdge3,smEdge5,smEdge6,smEdge7,smEdge8,smEdge9,smEdge13,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs149 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h1:smEdge1∈G) (h2:smEdge2∈G) (h3:smEdge3∈G) (h4:smEdge4∈G) (h5:smEdge5∈G) (h6:smEdge6∈G) (h10:smEdge10∈G) (h13:smEdge13∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge1,smEdge2,smEdge3,smEdge4,smEdge5,smEdge6,smEdge10,smEdge13,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs150 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h1:smEdge1∈G) (h2:smEdge2∈G) (h5:smEdge5∈G) (h6:smEdge6∈G) (h7:smEdge7∈G) (h8:smEdge8∈G) (h10:smEdge10∈G) (h13:smEdge13∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge1,smEdge2,smEdge5,smEdge6,smEdge7,smEdge8,smEdge10,smEdge13,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs151 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h2:smEdge2∈G) (h3:smEdge3∈G) (h4:smEdge4∈G) (h5:smEdge5∈G) (h7:smEdge7∈G) (h8:smEdge8∈G) (h9:smEdge9∈G) (h11:smEdge11∈G) (h13:smEdge13∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge2,smEdge3,smEdge4,smEdge5,smEdge7,smEdge8,smEdge9,smEdge11,smEdge13,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs152 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h1:smEdge1∈G) (h3:smEdge3∈G) (h4:smEdge4∈G) (h6:smEdge6∈G) (h7:smEdge7∈G) (h8:smEdge8∈G) (h9:smEdge9∈G) (h11:smEdge11∈G) (h13:smEdge13∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge1,smEdge3,smEdge4,smEdge6,smEdge7,smEdge8,smEdge9,smEdge11,smEdge13,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs153 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h2:smEdge2∈G) (h3:smEdge3∈G) (h4:smEdge4∈G) (h5:smEdge5∈G) (h6:smEdge6∈G) (h8:smEdge8∈G) (h10:smEdge10∈G) (h11:smEdge11∈G) (h13:smEdge13∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge2,smEdge3,smEdge4,smEdge5,smEdge6,smEdge8,smEdge10,smEdge11,smEdge13,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs154 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h1:smEdge1∈G) (h2:smEdge2∈G) (h4:smEdge4∈G) (h6:smEdge6∈G) (h7:smEdge7∈G) (h8:smEdge8∈G) (h10:smEdge10∈G) (h11:smEdge11∈G) (h13:smEdge13∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge1,smEdge2,smEdge4,smEdge6,smEdge7,smEdge8,smEdge10,smEdge11,smEdge13,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs155 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h1:smEdge1∈G) (h3:smEdge3∈G) (h5:smEdge5∈G) (h6:smEdge6∈G) (h9:smEdge9∈G) (h10:smEdge10∈G) (h11:smEdge11∈G) (h13:smEdge13∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge1,smEdge3,smEdge5,smEdge6,smEdge9,smEdge10,smEdge11,smEdge13,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs156 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h1:smEdge1∈G) (h2:smEdge2∈G) (h5:smEdge5∈G) (h7:smEdge7∈G) (h9:smEdge9∈G) (h10:smEdge10∈G) (h11:smEdge11∈G) (h13:smEdge13∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge1,smEdge2,smEdge5,smEdge7,smEdge9,smEdge10,smEdge11,smEdge13,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs157 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h3:smEdge3∈G) (h4:smEdge4∈G) (h6:smEdge6∈G) (h8:smEdge8∈G) (h9:smEdge9∈G) (h10:smEdge10∈G) (h11:smEdge11∈G) (h13:smEdge13∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge3,smEdge4,smEdge6,smEdge8,smEdge9,smEdge10,smEdge11,smEdge13,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs158 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h2:smEdge2∈G) (h4:smEdge4∈G) (h7:smEdge7∈G) (h8:smEdge8∈G) (h9:smEdge9∈G) (h10:smEdge10∈G) (h11:smEdge11∈G) (h13:smEdge13∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge2,smEdge4,smEdge7,smEdge8,smEdge9,smEdge10,smEdge11,smEdge13,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs159 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h1:smEdge1∈G) (h2:smEdge2∈G) (h4:smEdge4∈G) (h5:smEdge5∈G) (h6:smEdge6∈G) (h7:smEdge7∈G) (h9:smEdge9∈G) (h12:smEdge12∈G) (h13:smEdge13∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge1,smEdge2,smEdge4,smEdge5,smEdge6,smEdge7,smEdge9,smEdge12,smEdge13,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs160 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h1:smEdge1∈G) (h2:smEdge2∈G) (h3:smEdge3∈G) (h5:smEdge5∈G) (h6:smEdge6∈G) (h8:smEdge8∈G) (h9:smEdge9∈G) (h12:smEdge12∈G) (h13:smEdge13∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge1,smEdge2,smEdge3,smEdge5,smEdge6,smEdge8,smEdge9,smEdge12,smEdge13,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs161 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h1:smEdge1∈G) (h3:smEdge3∈G) (h4:smEdge4∈G) (h5:smEdge5∈G) (h6:smEdge6∈G) (h7:smEdge7∈G) (h10:smEdge10∈G) (h12:smEdge12∈G) (h13:smEdge13∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge1,smEdge3,smEdge4,smEdge5,smEdge6,smEdge7,smEdge10,smEdge12,smEdge13,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs162 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h1:smEdge1∈G) (h2:smEdge2∈G) (h3:smEdge3∈G) (h5:smEdge5∈G) (h7:smEdge7∈G) (h8:smEdge8∈G) (h10:smEdge10∈G) (h12:smEdge12∈G) (h13:smEdge13∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge1,smEdge2,smEdge3,smEdge5,smEdge7,smEdge8,smEdge10,smEdge12,smEdge13,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs163 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h2:smEdge2∈G) (h4:smEdge4∈G) (h5:smEdge5∈G) (h6:smEdge6∈G) (h9:smEdge9∈G) (h10:smEdge10∈G) (h12:smEdge12∈G) (h13:smEdge13∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge2,smEdge4,smEdge5,smEdge6,smEdge9,smEdge10,smEdge12,smEdge13,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs164 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h3:smEdge3∈G) (h4:smEdge4∈G) (h5:smEdge5∈G) (h7:smEdge7∈G) (h9:smEdge9∈G) (h10:smEdge10∈G) (h12:smEdge12∈G) (h13:smEdge13∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge3,smEdge4,smEdge5,smEdge7,smEdge9,smEdge10,smEdge12,smEdge13,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs165 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h1:smEdge1∈G) (h2:smEdge2∈G) (h6:smEdge6∈G) (h8:smEdge8∈G) (h9:smEdge9∈G) (h10:smEdge10∈G) (h12:smEdge12∈G) (h13:smEdge13∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge1,smEdge2,smEdge6,smEdge8,smEdge9,smEdge10,smEdge12,smEdge13,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs166 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h1:smEdge1∈G) (h3:smEdge3∈G) (h7:smEdge7∈G) (h8:smEdge8∈G) (h9:smEdge9∈G) (h10:smEdge10∈G) (h12:smEdge12∈G) (h13:smEdge13∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge1,smEdge3,smEdge7,smEdge8,smEdge9,smEdge10,smEdge12,smEdge13,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs167 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h1:smEdge1∈G) (h3:smEdge3∈G) (h4:smEdge4∈G) (h5:smEdge5∈G) (h6:smEdge6∈G) (h8:smEdge8∈G) (h11:smEdge11∈G) (h12:smEdge12∈G) (h13:smEdge13∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge1,smEdge3,smEdge4,smEdge5,smEdge6,smEdge8,smEdge11,smEdge12,smEdge13,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs168 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h1:smEdge1∈G) (h2:smEdge2∈G) (h4:smEdge4∈G) (h5:smEdge5∈G) (h7:smEdge7∈G) (h8:smEdge8∈G) (h11:smEdge11∈G) (h12:smEdge12∈G) (h13:smEdge13∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge1,smEdge2,smEdge4,smEdge5,smEdge7,smEdge8,smEdge11,smEdge12,smEdge13,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs169 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h2:smEdge2∈G) (h3:smEdge3∈G) (h5:smEdge5∈G) (h6:smEdge6∈G) (h9:smEdge9∈G) (h11:smEdge11∈G) (h12:smEdge12∈G) (h13:smEdge13∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge2,smEdge3,smEdge5,smEdge6,smEdge9,smEdge11,smEdge12,smEdge13,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs170 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h1:smEdge1∈G) (h2:smEdge2∈G) (h6:smEdge6∈G) (h7:smEdge7∈G) (h9:smEdge9∈G) (h11:smEdge11∈G) (h12:smEdge12∈G) (h13:smEdge13∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge1,smEdge2,smEdge6,smEdge7,smEdge9,smEdge11,smEdge12,smEdge13,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs171 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h3:smEdge3∈G) (h4:smEdge4∈G) (h5:smEdge5∈G) (h8:smEdge8∈G) (h9:smEdge9∈G) (h11:smEdge11∈G) (h12:smEdge12∈G) (h13:smEdge13∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge3,smEdge4,smEdge5,smEdge8,smEdge9,smEdge11,smEdge12,smEdge13,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs172 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h1:smEdge1∈G) (h4:smEdge4∈G) (h7:smEdge7∈G) (h8:smEdge8∈G) (h9:smEdge9∈G) (h11:smEdge11∈G) (h12:smEdge12∈G) (h13:smEdge13∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge1,smEdge4,smEdge7,smEdge8,smEdge9,smEdge11,smEdge12,smEdge13,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs173 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h2:smEdge2∈G) (h3:smEdge3∈G) (h5:smEdge5∈G) (h7:smEdge7∈G) (h10:smEdge10∈G) (h11:smEdge11∈G) (h12:smEdge12∈G) (h13:smEdge13∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge2,smEdge3,smEdge5,smEdge7,smEdge10,smEdge11,smEdge12,smEdge13,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs174 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h1:smEdge1∈G) (h3:smEdge3∈G) (h6:smEdge6∈G) (h7:smEdge7∈G) (h10:smEdge10∈G) (h11:smEdge11∈G) (h12:smEdge12∈G) (h13:smEdge13∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge1,smEdge3,smEdge6,smEdge7,smEdge10,smEdge11,smEdge12,smEdge13,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs175 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h2:smEdge2∈G) (h4:smEdge4∈G) (h5:smEdge5∈G) (h8:smEdge8∈G) (h10:smEdge10∈G) (h11:smEdge11∈G) (h12:smEdge12∈G) (h13:smEdge13∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge2,smEdge4,smEdge5,smEdge8,smEdge10,smEdge11,smEdge12,smEdge13,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smObs176 {G:Finset (Finset (Fin 6))} (he:G.card≤9) (h0:smEdge0∈G) (h1:smEdge1∈G) (h4:smEdge4∈G) (h6:smEdge6∈G) (h8:smEdge8∈G) (h10:smEdge10∈G) (h11:smEdge11∈G) (h12:smEdge12∈G) (h13:smEdge13∈G) (h14:smEdge14∈G) : GraphColorable 3 G := by
  apply six_cert_ten he {smEdge0,smEdge1,smEdge4,smEdge6,smEdge8,smEdge10,smEdge11,smEdge12,smEdge13,smEdge14} (by decide)
  intro E hE
  simp only [mem_insert,mem_singleton] at hE
  rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

end ErdosSos1986
