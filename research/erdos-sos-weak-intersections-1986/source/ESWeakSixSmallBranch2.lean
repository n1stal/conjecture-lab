module
public import ESWeakSixSmallBranch1
@[expose] public section
namespace ErdosSos1986
open Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem smPiece2 {G:Finset (Finset (Fin 6))} (hk:GraphK4Free G) (he:G.card≤9) (h12:smEdge12∉G) (h0:smEdge0∈G) : GraphColorable 3 G := by
  classical
  by_cases h1:smEdge1∈G
  · by_cases h5:smEdge5∈G
    · by_cases h4:smEdge4∈G
      · by_cases h8:smEdge8∈G
        · by_cases h11:smEdge11∈G
          · exact smObs92 hk h0 h1 h4 h5 h8 h11
          · by_cases h2:smEdge2∈G
            · by_cases h6:smEdge6∈G
              · by_cases h9:smEdge9∈G
                · exact smObs90 hk h0 h1 h2 h5 h6 h9
                · by_cases h13:smEdge13∈G
                  · exact smObs94 hk h0 h2 h4 h6 h8 h13
                  · by_cases h3:smEdge3∈G
                    · by_cases h7:smEdge7∈G
                      · by_cases h10:smEdge10∈G
                        · exact smObs91 hk h0 h1 h3 h5 h7 h10
                        · by_cases h14:smEdge14∈G
                          · exact smObs95 hk h0 h3 h4 h7 h8 h14
                          · exact smCol89 h9 h10 h11 h12 h13 h14
                      · exact smCol86 h7 h9 h11 h13
                    · exact smCol83 h3 h9 h11 h13
              · by_cases h3:smEdge3∈G
                · by_cases h7:smEdge7∈G
                  · by_cases h10:smEdge10∈G
                    · exact smObs91 hk h0 h1 h3 h5 h7 h10
                    · by_cases h14:smEdge14∈G
                      · exact smObs95 hk h0 h3 h4 h7 h8 h14
                      · exact smCol80 h6 h10 h11 h14
                  · exact smCol77 h6 h7 h11 h12
                · exact smCol74 h3 h6 h11
            · by_cases h3:smEdge3∈G
              · by_cases h7:smEdge7∈G
                · by_cases h10:smEdge10∈G
                  · exact smObs91 hk h0 h1 h3 h5 h7 h10
                  · by_cases h14:smEdge14∈G
                    · exact smObs95 hk h0 h3 h4 h7 h8 h14
                    · exact smCol71 h2 h10 h11 h14
                · exact smCol68 h2 h7 h11
              · exact smCol65 h2 h3 h11 h12
        · by_cases h2:smEdge2∈G
          · by_cases h9:smEdge9∈G
            · by_cases h6:smEdge6∈G
              · exact smObs90 hk h0 h1 h2 h5 h6 h9
              · by_cases h11:smEdge11∈G
                · by_cases h13:smEdge13∈G
                  · exact smObs97 hk h1 h2 h4 h9 h11 h13
                  · by_cases h3:smEdge3∈G
                    · by_cases h10:smEdge10∈G
                      · by_cases h7:smEdge7∈G
                        · exact smObs91 hk h0 h1 h3 h5 h7 h10
                        · by_cases h14:smEdge14∈G
                          · exact smObs98 hk h1 h3 h4 h10 h11 h14
                          · exact smCol76 h6 h7 h8 h12 h13 h14
                      · exact smCol79 h6 h8 h10 h13
                    · exact smCol73 h3 h6 h8 h13
                · by_cases h3:smEdge3∈G
                  · by_cases h7:smEdge7∈G
                    · by_cases h10:smEdge10∈G
                      · exact smObs91 hk h0 h1 h3 h5 h7 h10
                      · by_cases h13:smEdge13∈G
                        · by_cases h14:smEdge14∈G
                          · exact smObs147 he h0 h1 h2 h3 h4 h5 h7 h9 h13 h14
                          · exact smCol80 h6 h10 h11 h14
                        · exact smCol79 h6 h8 h10 h13
                    · exact smCol77 h6 h7 h11 h12
                  · exact smCol74 h3 h6 h11
            · by_cases h3:smEdge3∈G
              · by_cases h10:smEdge10∈G
                · by_cases h7:smEdge7∈G
                  · exact smObs91 hk h0 h1 h3 h5 h7 h10
                  · by_cases h14:smEdge14∈G
                    · by_cases h11:smEdge11∈G
                      · exact smObs98 hk h1 h3 h4 h10 h11 h14
                      · by_cases h6:smEdge6∈G
                        · by_cases h13:smEdge13∈G
                          · exact smObs149 he h0 h1 h2 h3 h4 h5 h6 h10 h13 h14
                          · exact smCol86 h7 h9 h11 h13
                        · exact smCol77 h6 h7 h11 h12
                    · exact smCol85 h7 h8 h9 h14
                · exact smCol88 h8 h9 h10 h12
              · exact smCol82 h3 h8 h9
          · by_cases h3:smEdge3∈G
            · by_cases h10:smEdge10∈G
              · by_cases h7:smEdge7∈G
                · exact smObs91 hk h0 h1 h3 h5 h7 h10
                · by_cases h11:smEdge11∈G
                  · by_cases h14:smEdge14∈G
                    · exact smObs98 hk h1 h3 h4 h10 h11 h14
                    · exact smCol67 h2 h7 h8 h14
                  · exact smCol68 h2 h7 h11
              · exact smCol70 h2 h8 h10
            · exact smCol64 h2 h3 h8 h12
      · by_cases h6:smEdge6∈G
        · by_cases h9:smEdge9∈G
          · by_cases h2:smEdge2∈G
            · exact smObs90 hk h0 h1 h2 h5 h6 h9
            · by_cases h3:smEdge3∈G
              · by_cases h7:smEdge7∈G
                · by_cases h10:smEdge10∈G
                  · exact smObs91 hk h0 h1 h3 h5 h7 h10
                  · by_cases h8:smEdge8∈G
                    · by_cases h13:smEdge13∈G
                      · by_cases h11:smEdge11∈G
                        · exact smObs101 hk h5 h6 h8 h9 h11 h13
                        · by_cases h14:smEdge14∈G
                          · exact smObs148 he h0 h1 h3 h5 h6 h7 h8 h9 h13 h14
                          · exact smCol71 h2 h10 h11 h14
                      · exact smCol69 h2 h4 h10 h13
                    · exact smCol70 h2 h8 h10
                · by_cases h13:smEdge13∈G
                  · by_cases h11:smEdge11∈G
                    · by_cases h8:smEdge8∈G
                      · exact smObs101 hk h5 h6 h8 h9 h11 h13
                      · by_cases h10:smEdge10∈G
                        · by_cases h14:smEdge14∈G
                          · exact smObs155 he h0 h1 h3 h5 h6 h9 h10 h11 h13 h14
                          · exact smCol67 h2 h7 h8 h14
                        · exact smCol70 h2 h8 h10
                    · exact smCol68 h2 h7 h11
                  · exact smCol66 h2 h4 h7 h13
              · by_cases h11:smEdge11∈G
                · by_cases h8:smEdge8∈G
                  · by_cases h13:smEdge13∈G
                    · exact smObs101 hk h5 h6 h8 h9 h11 h13
                    · by_cases h7:smEdge7∈G
                      · by_cases h10:smEdge10∈G
                        · by_cases h14:smEdge14∈G
                          · exact smObs102 hk h5 h7 h8 h10 h11 h14
                          · exact smCol63 h2 h3 h4 h12 h13 h14
                        · exact smCol69 h2 h4 h10 h13
                      · exact smCol66 h2 h4 h7 h13
                  · exact smCol64 h2 h3 h8 h12
                · exact smCol65 h2 h3 h11 h12
          · by_cases h10:smEdge10∈G
            · by_cases h7:smEdge7∈G
              · by_cases h3:smEdge3∈G
                · exact smObs91 hk h0 h1 h3 h5 h7 h10
                · by_cases h8:smEdge8∈G
                  · by_cases h14:smEdge14∈G
                    · by_cases h11:smEdge11∈G
                      · exact smObs102 hk h5 h7 h8 h10 h11 h14
                      · by_cases h2:smEdge2∈G
                        · by_cases h13:smEdge13∈G
                          · exact smObs150 he h0 h1 h2 h5 h6 h7 h8 h10 h13 h14
                          · exact smCol83 h3 h9 h11 h13
                        · exact smCol65 h2 h3 h11 h12
                    · exact smCol81 h3 h4 h9 h14
                  · exact smCol82 h3 h8 h9
              · exact smCol84 h4 h7 h9
            · exact smCol87 h4 h9 h10 h12
        · by_cases h7:smEdge7∈G
          · by_cases h10:smEdge10∈G
            · by_cases h3:smEdge3∈G
              · exact smObs91 hk h0 h1 h3 h5 h7 h10
              · by_cases h11:smEdge11∈G
                · by_cases h14:smEdge14∈G
                  · by_cases h8:smEdge8∈G
                    · exact smObs102 hk h5 h7 h8 h10 h11 h14
                    · by_cases h2:smEdge2∈G
                      · by_cases h9:smEdge9∈G
                        · by_cases h13:smEdge13∈G
                          · exact smObs156 he h0 h1 h2 h5 h7 h9 h10 h11 h13 h14
                          · exact smCol73 h3 h6 h8 h13
                        · exact smCol82 h3 h8 h9
                      · exact smCol64 h2 h3 h8 h12
                  · exact smCol72 h3 h4 h6 h14
                · exact smCol74 h3 h6 h11
            · exact smCol78 h4 h6 h10
          · exact smCol75 h4 h6 h7 h12
    · by_cases h4:smEdge4∈G
      · by_cases h2:smEdge2∈G
        · by_cases h13:smEdge13∈G
          · by_cases h8:smEdge8∈G
            · by_cases h6:smEdge6∈G
              · exact smObs94 hk h0 h2 h4 h6 h8 h13
              · by_cases h9:smEdge9∈G
                · by_cases h11:smEdge11∈G
                  · exact smObs97 hk h1 h2 h4 h9 h11 h13
                  · by_cases h3:smEdge3∈G
                    · by_cases h7:smEdge7∈G
                      · by_cases h10:smEdge10∈G
                        · exact smObs111 he h0 h1 h2 h3 h4 h7 h8 h9 h10 h13
                        · by_cases h14:smEdge14∈G
                          · exact smObs95 hk h0 h3 h4 h7 h8 h14
                          · exact smCol80 h6 h10 h11 h14
                      · exact smCol77 h6 h7 h11 h12
                    · exact smCol74 h3 h6 h11
                · by_cases h3:smEdge3∈G
                  · by_cases h14:smEdge14∈G
                    · by_cases h7:smEdge7∈G
                      · exact smObs95 hk h0 h3 h4 h7 h8 h14
                      · by_cases h10:smEdge10∈G
                        · by_cases h11:smEdge11∈G
                          · exact smObs98 hk h1 h3 h4 h10 h11 h14
                          · exact smCol77 h6 h7 h11 h12
                        · exact smCol50 h5 h6 h7 h9 h10 h12
                    · exact smCol53 h5 h6 h9 h14
                  · exact smCol49 h3 h5 h6 h9
            · by_cases h11:smEdge11∈G
              · by_cases h9:smEdge9∈G
                · exact smObs97 hk h1 h2 h4 h9 h11 h13
                · by_cases h3:smEdge3∈G
                  · by_cases h10:smEdge10∈G
                    · by_cases h14:smEdge14∈G
                      · exact smObs98 hk h1 h3 h4 h10 h11 h14
                      · by_cases h6:smEdge6∈G
                        · by_cases h7:smEdge7∈G
                          · exact smObs113 he h0 h1 h2 h3 h4 h6 h7 h10 h11 h13
                          · exact smCol85 h7 h8 h9 h14
                        · exact smCol53 h5 h6 h9 h14
                    · exact smCol88 h8 h9 h10 h12
                  · exact smCol82 h3 h8 h9
              · exact smCol61 h5 h8 h11 h12
          · by_cases h3:smEdge3∈G
            · by_cases h14:smEdge14∈G
              · by_cases h7:smEdge7∈G
                · by_cases h8:smEdge8∈G
                  · exact smObs95 hk h0 h3 h4 h7 h8 h14
                  · by_cases h11:smEdge11∈G
                    · by_cases h10:smEdge10∈G
                      · exact smObs98 hk h1 h3 h4 h10 h11 h14
                      · by_cases h6:smEdge6∈G
                        · by_cases h9:smEdge9∈G
                          · exact smObs131 he h0 h1 h2 h3 h4 h6 h7 h9 h11 h14
                          · exact smCol88 h8 h9 h10 h12
                        · exact smCol79 h6 h8 h10 h13
                    · exact smCol61 h5 h8 h11 h12
                · by_cases h10:smEdge10∈G
                  · by_cases h11:smEdge11∈G
                    · exact smObs98 hk h1 h3 h4 h10 h11 h14
                    · by_cases h6:smEdge6∈G
                      · by_cases h8:smEdge8∈G
                        · by_cases h9:smEdge9∈G
                          · exact smObs129 he h0 h1 h2 h3 h4 h6 h8 h9 h10 h14
                          · exact smCol86 h7 h9 h11 h13
                        · exact smCol61 h5 h8 h11 h12
                      · exact smCol77 h6 h7 h11 h12
                  · exact smCol59 h5 h7 h10 h13
              · exact smCol62 h5 h12 h13 h14
            · exact smCol56 h3 h5 h13
        · by_cases h3:smEdge3∈G
          · by_cases h14:smEdge14∈G
            · by_cases h8:smEdge8∈G
              · by_cases h7:smEdge7∈G
                · exact smObs95 hk h0 h3 h4 h7 h8 h14
                · by_cases h11:smEdge11∈G
                  · by_cases h10:smEdge10∈G
                    · exact smObs98 hk h1 h3 h4 h10 h11 h14
                    · exact smCol45 h2 h5 h7 h10
                  · exact smCol68 h2 h7 h11
              · by_cases h11:smEdge11∈G
                · by_cases h10:smEdge10∈G
                  · exact smObs98 hk h1 h3 h4 h10 h11 h14
                  · exact smCol70 h2 h8 h10
                · exact smCol47 h2 h5 h8 h11
            · exact smCol48 h2 h5 h14
          · exact smCol44 h2 h3 h5 h12
      · exact smCol60 h4 h5 h12
  · by_cases h8:smEdge8∈G
    · by_cases h4:smEdge4∈G
      · by_cases h6:smEdge6∈G
        · by_cases h13:smEdge13∈G
          · by_cases h2:smEdge2∈G
            · exact smObs94 hk h0 h2 h4 h6 h8 h13
            · by_cases h3:smEdge3∈G
              · by_cases h7:smEdge7∈G
                · by_cases h14:smEdge14∈G
                  · exact smObs95 hk h0 h3 h4 h7 h8 h14
                  · by_cases h5:smEdge5∈G
                    · by_cases h9:smEdge9∈G
                      · by_cases h10:smEdge10∈G
                        · exact smObs112 he h0 h3 h4 h5 h6 h7 h8 h9 h10 h13
                        · by_cases h11:smEdge11∈G
                          · exact smObs101 hk h5 h6 h8 h9 h11 h13
                          · exact smCol71 h2 h10 h11 h14
                      · exact smCol29 h1 h2 h9 h14
                    · exact smCol48 h2 h5 h14
                · by_cases h9:smEdge9∈G
                  · by_cases h11:smEdge11∈G
                    · by_cases h5:smEdge5∈G
                      · exact smObs101 hk h5 h6 h8 h9 h11 h13
                      · by_cases h10:smEdge10∈G
                        · by_cases h14:smEdge14∈G
                          · exact smObs157 he h0 h3 h4 h6 h8 h9 h10 h11 h13 h14
                          · exact smCol48 h2 h5 h14
                        · exact smCol45 h2 h5 h7 h10
                    · exact smCol68 h2 h7 h11
                  · exact smCol26 h1 h2 h7 h9
              · by_cases h11:smEdge11∈G
                · by_cases h5:smEdge5∈G
                  · by_cases h9:smEdge9∈G
                    · exact smObs101 hk h5 h6 h8 h9 h11 h13
                    · by_cases h7:smEdge7∈G
                      · by_cases h10:smEdge10∈G
                        · by_cases h14:smEdge14∈G
                          · exact smObs102 hk h5 h7 h8 h10 h11 h14
                          · exact smCol29 h1 h2 h9 h14
                        · exact smCol25 h1 h2 h3 h9 h10 h12
                      · exact smCol26 h1 h2 h7 h9
                  · exact smCol44 h2 h3 h5 h12
                · exact smCol65 h2 h3 h11 h12
          · by_cases h14:smEdge14∈G
            · by_cases h7:smEdge7∈G
              · by_cases h3:smEdge3∈G
                · exact smObs95 hk h0 h3 h4 h7 h8 h14
                · by_cases h5:smEdge5∈G
                  · by_cases h10:smEdge10∈G
                    · by_cases h11:smEdge11∈G
                      · exact smObs102 hk h5 h7 h8 h10 h11 h14
                      · by_cases h2:smEdge2∈G
                        · by_cases h9:smEdge9∈G
                          · exact smObs130 he h0 h2 h4 h5 h6 h7 h8 h9 h10 h14
                          · exact smCol83 h3 h9 h11 h13
                        · exact smCol65 h2 h3 h11 h12
                    · exact smCol37 h1 h3 h10 h13
                  · exact smCol56 h3 h5 h13
              · exact smCol40 h1 h7 h13
            · exact smCol43 h1 h12 h13 h14
        · by_cases h7:smEdge7∈G
          · by_cases h14:smEdge14∈G
            · by_cases h3:smEdge3∈G
              · exact smObs95 hk h0 h3 h4 h7 h8 h14
              · by_cases h11:smEdge11∈G
                · by_cases h10:smEdge10∈G
                  · by_cases h5:smEdge5∈G
                    · exact smObs102 hk h5 h7 h8 h10 h11 h14
                    · by_cases h2:smEdge2∈G
                      · by_cases h9:smEdge9∈G
                        · by_cases h13:smEdge13∈G
                          · exact smObs158 he h0 h2 h4 h7 h8 h9 h10 h11 h13 h14
                          · exact smCol56 h3 h5 h13
                        · exact smCol49 h3 h5 h6 h9
                      · exact smCol44 h2 h3 h5 h12
                  · exact smCol30 h1 h3 h6 h10
                · exact smCol74 h3 h6 h11
            · exact smCol34 h1 h6 h14
          · exact smCol31 h1 h6 h7 h12
      · by_cases h11:smEdge11∈G
        · by_cases h5:smEdge5∈G
          · by_cases h6:smEdge6∈G
            · by_cases h9:smEdge9∈G
              · by_cases h13:smEdge13∈G
                · exact smObs101 hk h5 h6 h8 h9 h11 h13
                · by_cases h7:smEdge7∈G
                  · by_cases h14:smEdge14∈G
                    · by_cases h10:smEdge10∈G
                      · exact smObs102 hk h5 h7 h8 h10 h11 h14
                      · by_cases h2:smEdge2∈G
                        · by_cases h3:smEdge3∈G
                          · exact smObs132 he h0 h2 h3 h5 h6 h7 h8 h9 h11 h14
                          · exact smCol37 h1 h3 h10 h13
                        · exact smCol69 h2 h4 h10 h13
                    · exact smCol43 h1 h12 h13 h14
                  · exact smCol40 h1 h7 h13
              · by_cases h7:smEdge7∈G
                · by_cases h10:smEdge10∈G
                  · by_cases h14:smEdge14∈G
                    · exact smObs102 hk h5 h7 h8 h10 h11 h14
                    · by_cases h2:smEdge2∈G
                      · by_cases h3:smEdge3∈G
                        · by_cases h13:smEdge13∈G
                          · exact smObs114 he h0 h2 h3 h5 h6 h7 h8 h10 h11 h13
                          · exact smCol43 h1 h12 h13 h14
                        · exact smCol81 h3 h4 h9 h14
                      · exact smCol29 h1 h2 h9 h14
                  · exact smCol87 h4 h9 h10 h12
                · exact smCol84 h4 h7 h9
            · by_cases h7:smEdge7∈G
              · by_cases h10:smEdge10∈G
                · by_cases h14:smEdge14∈G
                  · exact smObs102 hk h5 h7 h8 h10 h11 h14
                  · exact smCol34 h1 h6 h14
                · exact smCol78 h4 h6 h10
              · exact smCol31 h1 h6 h7 h12
          · exact smCol60 h4 h5 h12
        · exact smCol41 h1 h4 h11 h12
    · exact smCol42 h1 h8 h12

end ErdosSos1986
