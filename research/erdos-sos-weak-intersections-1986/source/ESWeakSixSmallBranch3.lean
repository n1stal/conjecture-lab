module
public import ESWeakSixSmallBranch2
@[expose] public section
namespace ErdosSos1986
open Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem smPiece3 {G:Finset (Finset (Fin 6))} (hk:GraphK4Free G) (he:G.card≤9) (h12:smEdge12∉G) (h0:smEdge0∉G) : GraphColorable 3 G := by
  classical
  by_cases h11:smEdge11∈G
  · by_cases h9:smEdge9∈G
    · by_cases h13:smEdge13∈G
      · by_cases h4:smEdge4∈G
        · by_cases h1:smEdge1∈G
          · by_cases h2:smEdge2∈G
            · exact smObs97 hk h1 h2 h4 h9 h11 h13
            · by_cases h3:smEdge3∈G
              · by_cases h10:smEdge10∈G
                · by_cases h14:smEdge14∈G
                  · exact smObs98 hk h1 h3 h4 h10 h11 h14
                  · by_cases h5:smEdge5∈G
                    · by_cases h6:smEdge6∈G
                      · by_cases h7:smEdge7∈G
                        · exact smObs115 he h1 h3 h4 h5 h6 h7 h9 h10 h11 h13
                        · by_cases h8:smEdge8∈G
                          · exact smObs101 hk h5 h6 h8 h9 h11 h13
                          · exact smCol67 h2 h7 h8 h14
                      · exact smCol10 h0 h2 h6 h14
                    · exact smCol48 h2 h5 h14
                · by_cases h6:smEdge6∈G
                  · by_cases h8:smEdge8∈G
                    · by_cases h5:smEdge5∈G
                      · exact smObs101 hk h5 h6 h8 h9 h11 h13
                      · by_cases h7:smEdge7∈G
                        · by_cases h14:smEdge14∈G
                          · exact smObs152 he h1 h3 h4 h6 h7 h8 h9 h11 h13 h14
                          · exact smCol48 h2 h5 h14
                        · exact smCol45 h2 h5 h7 h10
                    · exact smCol70 h2 h8 h10
                  · exact smCol7 h0 h2 h6 h10
              · by_cases h5:smEdge5∈G
                · by_cases h8:smEdge8∈G
                  · by_cases h6:smEdge6∈G
                    · exact smObs101 hk h5 h6 h8 h9 h11 h13
                    · by_cases h7:smEdge7∈G
                      · by_cases h10:smEdge10∈G
                        · by_cases h14:smEdge14∈G
                          · exact smObs102 hk h5 h7 h8 h10 h11 h14
                          · exact smCol10 h0 h2 h6 h14
                        · exact smCol7 h0 h2 h6 h10
                      · exact smCol6 h0 h2 h3 h6 h7 h12
                  · exact smCol64 h2 h3 h8 h12
                · exact smCol44 h2 h3 h5 h12
          · by_cases h5:smEdge5∈G
            · by_cases h8:smEdge8∈G
              · by_cases h6:smEdge6∈G
                · exact smObs101 hk h5 h6 h8 h9 h11 h13
                · by_cases h14:smEdge14∈G
                  · by_cases h7:smEdge7∈G
                    · by_cases h10:smEdge10∈G
                      · exact smObs102 hk h5 h7 h8 h10 h11 h14
                      · by_cases h2:smEdge2∈G
                        · by_cases h3:smEdge3∈G
                          · exact smObs151 he h2 h3 h4 h5 h7 h8 h9 h11 h13 h14
                          · exact smCol30 h1 h3 h6 h10
                        · exact smCol7 h0 h2 h6 h10
                    · exact smCol31 h1 h6 h7 h12
                  · exact smCol34 h1 h6 h14
              · exact smCol42 h1 h8 h12
            · exact smCol2 h0 h1 h5 h12
        · by_cases h8:smEdge8∈G
          · by_cases h5:smEdge5∈G
            · by_cases h6:smEdge6∈G
              · exact smObs101 hk h5 h6 h8 h9 h11 h13
              · by_cases h7:smEdge7∈G
                · by_cases h10:smEdge10∈G
                  · by_cases h14:smEdge14∈G
                    · exact smObs102 hk h5 h7 h8 h10 h11 h14
                    · by_cases h1:smEdge1∈G
                      · by_cases h2:smEdge2∈G
                        · by_cases h3:smEdge3∈G
                          · exact smObs116 he h1 h2 h3 h5 h7 h8 h9 h10 h11 h13
                          · exact smCol72 h3 h4 h6 h14
                        · exact smCol10 h0 h2 h6 h14
                      · exact smCol34 h1 h6 h14
                  · exact smCol78 h4 h6 h10
                · exact smCol75 h4 h6 h7 h12
            · exact smCol60 h4 h5 h12
          · exact smCol22 h0 h4 h8 h12
      · by_cases h14:smEdge14∈G
        · by_cases h10:smEdge10∈G
          · by_cases h1:smEdge1∈G
            · by_cases h3:smEdge3∈G
              · by_cases h4:smEdge4∈G
                · exact smObs98 hk h1 h3 h4 h10 h11 h14
                · by_cases h5:smEdge5∈G
                  · by_cases h8:smEdge8∈G
                    · by_cases h7:smEdge7∈G
                      · exact smObs102 hk h5 h7 h8 h10 h11 h14
                      · by_cases h2:smEdge2∈G
                        · by_cases h6:smEdge6∈G
                          · exact smObs134 he h1 h2 h3 h5 h6 h8 h9 h10 h11 h14
                          · exact smCol75 h4 h6 h7 h12
                        · exact smCol66 h2 h4 h7 h13
                    · exact smCol22 h0 h4 h8 h12
                  · exact smCol60 h4 h5 h12
              · by_cases h5:smEdge5∈G
                · by_cases h7:smEdge7∈G
                  · by_cases h8:smEdge8∈G
                    · exact smObs102 hk h5 h7 h8 h10 h11 h14
                    · by_cases h2:smEdge2∈G
                      · by_cases h4:smEdge4∈G
                        · by_cases h6:smEdge6∈G
                          · exact smObs133 he h1 h2 h4 h5 h6 h7 h9 h10 h11 h14
                          · exact smCol73 h3 h6 h8 h13
                        · exact smCol22 h0 h4 h8 h12
                      · exact smCol64 h2 h3 h8 h12
                  · exact smCol18 h0 h3 h7 h13
                · exact smCol56 h3 h5 h13
            · by_cases h5:smEdge5∈G
              · by_cases h7:smEdge7∈G
                · by_cases h8:smEdge8∈G
                  · exact smObs102 hk h5 h7 h8 h10 h11 h14
                  · exact smCol42 h1 h8 h12
                · exact smCol40 h1 h7 h13
              · exact smCol2 h0 h1 h5 h12
          · exact smCol21 h0 h10 h13
        · exact smCol24 h0 h12 h13 h14
    · by_cases h10:smEdge10∈G
      · by_cases h14:smEdge14∈G
        · by_cases h4:smEdge4∈G
          · by_cases h1:smEdge1∈G
            · by_cases h3:smEdge3∈G
              · exact smObs98 hk h1 h3 h4 h10 h11 h14
              · by_cases h7:smEdge7∈G
                · by_cases h8:smEdge8∈G
                  · by_cases h5:smEdge5∈G
                    · exact smObs102 hk h5 h7 h8 h10 h11 h14
                    · by_cases h2:smEdge2∈G
                      · by_cases h6:smEdge6∈G
                        · by_cases h13:smEdge13∈G
                          · exact smObs154 he h1 h2 h4 h6 h7 h8 h10 h11 h13 h14
                          · exact smCol56 h3 h5 h13
                        · exact smCol49 h3 h5 h6 h9
                      · exact smCol44 h2 h3 h5 h12
                  · exact smCol82 h3 h8 h9
                · exact smCol11 h0 h3 h7 h9
            · by_cases h8:smEdge8∈G
              · by_cases h5:smEdge5∈G
                · by_cases h7:smEdge7∈G
                  · exact smObs102 hk h5 h7 h8 h10 h11 h14
                  · by_cases h3:smEdge3∈G
                    · by_cases h2:smEdge2∈G
                      · by_cases h6:smEdge6∈G
                        · by_cases h13:smEdge13∈G
                          · exact smObs153 he h2 h3 h4 h5 h6 h8 h10 h11 h13 h14
                          · exact smCol40 h1 h7 h13
                        · exact smCol31 h1 h6 h7 h12
                      · exact smCol26 h1 h2 h7 h9
                    · exact smCol11 h0 h3 h7 h9
                · exact smCol2 h0 h1 h5 h12
              · exact smCol42 h1 h8 h12
          · by_cases h8:smEdge8∈G
            · by_cases h5:smEdge5∈G
              · by_cases h7:smEdge7∈G
                · exact smObs102 hk h5 h7 h8 h10 h11 h14
                · exact smCol84 h4 h7 h9
              · exact smCol60 h4 h5 h12
            · exact smCol13 h0 h4 h8 h9
        · exact smCol15 h0 h9 h14
      · exact smCol12 h0 h9 h10 h12
  · exact smCol23 h0 h11 h12

end ErdosSos1986
