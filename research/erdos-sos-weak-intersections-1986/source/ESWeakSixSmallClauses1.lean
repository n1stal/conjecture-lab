module
public import ESWeakSixSmallClauses0
@[expose] public section
namespace ErdosSos1986
open Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

theorem smCol45 {G:Finset (Finset (Fin 6))} (h2:smEdge2∉G) (h5:smEdge5∉G) (h7:smEdge7∉G) (h10:smEdge10∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,1,2,1,0] {smEdge2,smEdge5,smEdge7,smEdge10}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol46 {G:Finset (Finset (Fin 6))} (h2:smEdge2∉G) (h4:smEdge4∉G) (h5:smEdge5∉G) (h13:smEdge13∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,1,2,0,2] {smEdge2,smEdge4,smEdge5,smEdge13}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol47 {G:Finset (Finset (Fin 6))} (h2:smEdge2∉G) (h5:smEdge5∉G) (h8:smEdge8∉G) (h11:smEdge11∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,1,2,0,1] {smEdge2,smEdge5,smEdge8,smEdge11}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol48 {G:Finset (Finset (Fin 6))} (h2:smEdge2∉G) (h5:smEdge5∉G) (h14:smEdge14∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,1,2,0,0] {smEdge2,smEdge5,smEdge14}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl <;> assumption

theorem smCol49 {G:Finset (Finset (Fin 6))} (h3:smEdge3∉G) (h5:smEdge5∉G) (h6:smEdge6∉G) (h9:smEdge9∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,1,1,2,0] {smEdge3,smEdge5,smEdge6,smEdge9}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol50 {G:Finset (Finset (Fin 6))} (h5:smEdge5∉G) (h6:smEdge6∉G) (h7:smEdge7∉G) (h9:smEdge9∉G) (h10:smEdge10∉G) (h12:smEdge12∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,1,1,1,0] {smEdge5,smEdge6,smEdge7,smEdge9,smEdge10,smEdge12}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smCol51 {G:Finset (Finset (Fin 6))} (h4:smEdge4∉G) (h5:smEdge5∉G) (h6:smEdge6∉G) (h9:smEdge9∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,1,1,0,2] {smEdge4,smEdge5,smEdge6,smEdge9}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol52 {G:Finset (Finset (Fin 6))} (h5:smEdge5∉G) (h6:smEdge6∉G) (h8:smEdge8∉G) (h9:smEdge9∉G) (h11:smEdge11∉G) (h13:smEdge13∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,1,1,0,1] {smEdge5,smEdge6,smEdge8,smEdge9,smEdge11,smEdge13}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smCol53 {G:Finset (Finset (Fin 6))} (h5:smEdge5∉G) (h6:smEdge6∉G) (h9:smEdge9∉G) (h14:smEdge14∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,1,1,0,0] {smEdge5,smEdge6,smEdge9,smEdge14}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol54 {G:Finset (Finset (Fin 6))} (h3:smEdge3∉G) (h4:smEdge4∉G) (h5:smEdge5∉G) (h14:smEdge14∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,1,0,2,2] {smEdge3,smEdge4,smEdge5,smEdge14}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol55 {G:Finset (Finset (Fin 6))} (h3:smEdge3∉G) (h5:smEdge5∉G) (h8:smEdge8∉G) (h11:smEdge11∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,1,0,2,1] {smEdge3,smEdge5,smEdge8,smEdge11}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol56 {G:Finset (Finset (Fin 6))} (h3:smEdge3∉G) (h5:smEdge5∉G) (h13:smEdge13∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,1,0,2,0] {smEdge3,smEdge5,smEdge13}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl <;> assumption

theorem smCol57 {G:Finset (Finset (Fin 6))} (h4:smEdge4∉G) (h5:smEdge5∉G) (h7:smEdge7∉G) (h10:smEdge10∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,1,0,1,2] {smEdge4,smEdge5,smEdge7,smEdge10}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol58 {G:Finset (Finset (Fin 6))} (h5:smEdge5∉G) (h7:smEdge7∉G) (h8:smEdge8∉G) (h10:smEdge10∉G) (h11:smEdge11∉G) (h14:smEdge14∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,1,0,1,1] {smEdge5,smEdge7,smEdge8,smEdge10,smEdge11,smEdge14}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smCol59 {G:Finset (Finset (Fin 6))} (h5:smEdge5∉G) (h7:smEdge7∉G) (h10:smEdge10∉G) (h13:smEdge13∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,1,0,1,0] {smEdge5,smEdge7,smEdge10,smEdge13}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol60 {G:Finset (Finset (Fin 6))} (h4:smEdge4∉G) (h5:smEdge5∉G) (h12:smEdge12∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,1,0,0,2] {smEdge4,smEdge5,smEdge12}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl <;> assumption

theorem smCol61 {G:Finset (Finset (Fin 6))} (h5:smEdge5∉G) (h8:smEdge8∉G) (h11:smEdge11∉G) (h12:smEdge12∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,1,0,0,1] {smEdge5,smEdge8,smEdge11,smEdge12}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol62 {G:Finset (Finset (Fin 6))} (h5:smEdge5∉G) (h12:smEdge12∉G) (h13:smEdge13∉G) (h14:smEdge14∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,1,0,0,0] {smEdge5,smEdge12,smEdge13,smEdge14}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol63 {G:Finset (Finset (Fin 6))} (h2:smEdge2∉G) (h3:smEdge3∉G) (h4:smEdge4∉G) (h12:smEdge12∉G) (h13:smEdge13∉G) (h14:smEdge14∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,0,2,2,2] {smEdge2,smEdge3,smEdge4,smEdge12,smEdge13,smEdge14}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smCol64 {G:Finset (Finset (Fin 6))} (h2:smEdge2∉G) (h3:smEdge3∉G) (h8:smEdge8∉G) (h12:smEdge12∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,0,2,2,1] {smEdge2,smEdge3,smEdge8,smEdge12}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol65 {G:Finset (Finset (Fin 6))} (h2:smEdge2∉G) (h3:smEdge3∉G) (h11:smEdge11∉G) (h12:smEdge12∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,0,2,2,0] {smEdge2,smEdge3,smEdge11,smEdge12}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol66 {G:Finset (Finset (Fin 6))} (h2:smEdge2∉G) (h4:smEdge4∉G) (h7:smEdge7∉G) (h13:smEdge13∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,0,2,1,2] {smEdge2,smEdge4,smEdge7,smEdge13}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol67 {G:Finset (Finset (Fin 6))} (h2:smEdge2∉G) (h7:smEdge7∉G) (h8:smEdge8∉G) (h14:smEdge14∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,0,2,1,1] {smEdge2,smEdge7,smEdge8,smEdge14}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol68 {G:Finset (Finset (Fin 6))} (h2:smEdge2∉G) (h7:smEdge7∉G) (h11:smEdge11∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,0,2,1,0] {smEdge2,smEdge7,smEdge11}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl <;> assumption

theorem smCol69 {G:Finset (Finset (Fin 6))} (h2:smEdge2∉G) (h4:smEdge4∉G) (h10:smEdge10∉G) (h13:smEdge13∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,0,2,0,2] {smEdge2,smEdge4,smEdge10,smEdge13}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol70 {G:Finset (Finset (Fin 6))} (h2:smEdge2∉G) (h8:smEdge8∉G) (h10:smEdge10∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,0,2,0,1] {smEdge2,smEdge8,smEdge10}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl <;> assumption

theorem smCol71 {G:Finset (Finset (Fin 6))} (h2:smEdge2∉G) (h10:smEdge10∉G) (h11:smEdge11∉G) (h14:smEdge14∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,0,2,0,0] {smEdge2,smEdge10,smEdge11,smEdge14}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol72 {G:Finset (Finset (Fin 6))} (h3:smEdge3∉G) (h4:smEdge4∉G) (h6:smEdge6∉G) (h14:smEdge14∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,0,1,2,2] {smEdge3,smEdge4,smEdge6,smEdge14}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol73 {G:Finset (Finset (Fin 6))} (h3:smEdge3∉G) (h6:smEdge6∉G) (h8:smEdge8∉G) (h13:smEdge13∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,0,1,2,1] {smEdge3,smEdge6,smEdge8,smEdge13}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol74 {G:Finset (Finset (Fin 6))} (h3:smEdge3∉G) (h6:smEdge6∉G) (h11:smEdge11∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,0,1,2,0] {smEdge3,smEdge6,smEdge11}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl <;> assumption

theorem smCol75 {G:Finset (Finset (Fin 6))} (h4:smEdge4∉G) (h6:smEdge6∉G) (h7:smEdge7∉G) (h12:smEdge12∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,0,1,1,2] {smEdge4,smEdge6,smEdge7,smEdge12}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol76 {G:Finset (Finset (Fin 6))} (h6:smEdge6∉G) (h7:smEdge7∉G) (h8:smEdge8∉G) (h12:smEdge12∉G) (h13:smEdge13∉G) (h14:smEdge14∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,0,1,1,1] {smEdge6,smEdge7,smEdge8,smEdge12,smEdge13,smEdge14}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem smCol77 {G:Finset (Finset (Fin 6))} (h6:smEdge6∉G) (h7:smEdge7∉G) (h11:smEdge11∉G) (h12:smEdge12∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,0,1,1,0] {smEdge6,smEdge7,smEdge11,smEdge12}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol78 {G:Finset (Finset (Fin 6))} (h4:smEdge4∉G) (h6:smEdge6∉G) (h10:smEdge10∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,0,1,0,2] {smEdge4,smEdge6,smEdge10}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl <;> assumption

theorem smCol79 {G:Finset (Finset (Fin 6))} (h6:smEdge6∉G) (h8:smEdge8∉G) (h10:smEdge10∉G) (h13:smEdge13∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,0,1,0,1] {smEdge6,smEdge8,smEdge10,smEdge13}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol80 {G:Finset (Finset (Fin 6))} (h6:smEdge6∉G) (h10:smEdge10∉G) (h11:smEdge11∉G) (h14:smEdge14∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,0,1,0,0] {smEdge6,smEdge10,smEdge11,smEdge14}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol81 {G:Finset (Finset (Fin 6))} (h3:smEdge3∉G) (h4:smEdge4∉G) (h9:smEdge9∉G) (h14:smEdge14∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,0,0,2,2] {smEdge3,smEdge4,smEdge9,smEdge14}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol82 {G:Finset (Finset (Fin 6))} (h3:smEdge3∉G) (h8:smEdge8∉G) (h9:smEdge9∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,0,0,2,1] {smEdge3,smEdge8,smEdge9}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl <;> assumption

theorem smCol83 {G:Finset (Finset (Fin 6))} (h3:smEdge3∉G) (h9:smEdge9∉G) (h11:smEdge11∉G) (h13:smEdge13∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,0,0,2,0] {smEdge3,smEdge9,smEdge11,smEdge13}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol84 {G:Finset (Finset (Fin 6))} (h4:smEdge4∉G) (h7:smEdge7∉G) (h9:smEdge9∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,0,0,1,2] {smEdge4,smEdge7,smEdge9}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl <;> assumption

theorem smCol85 {G:Finset (Finset (Fin 6))} (h7:smEdge7∉G) (h8:smEdge8∉G) (h9:smEdge9∉G) (h14:smEdge14∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,0,0,1,1] {smEdge7,smEdge8,smEdge9,smEdge14}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol86 {G:Finset (Finset (Fin 6))} (h7:smEdge7∉G) (h9:smEdge9∉G) (h11:smEdge11∉G) (h13:smEdge13∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,0,0,1,0] {smEdge7,smEdge9,smEdge11,smEdge13}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol87 {G:Finset (Finset (Fin 6))} (h4:smEdge4∉G) (h9:smEdge9∉G) (h10:smEdge10∉G) (h12:smEdge12∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,0,0,0,2] {smEdge4,smEdge9,smEdge10,smEdge12}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol88 {G:Finset (Finset (Fin 6))} (h8:smEdge8∉G) (h9:smEdge9∉G) (h10:smEdge10∉G) (h12:smEdge12∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,0,0,0,1] {smEdge8,smEdge9,smEdge10,smEdge12}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl <;> assumption

theorem smCol89 {G:Finset (Finset (Fin 6))} (h9:smEdge9∉G) (h10:smEdge10∉G) (h11:smEdge11∉G) (h12:smEdge12∉G) (h13:smEdge13∉G) (h14:smEdge14∉G) : GraphColorable 3 G := by
  apply six_cert_color ![2,1,0,0,0,0] {smEdge9,smEdge10,smEdge11,smEdge12,smEdge13,smEdge14}
  · decide
  ·
    intro E hE
    simp only [mem_insert,mem_singleton] at hE
    rcases hE with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

end ErdosSos1986
