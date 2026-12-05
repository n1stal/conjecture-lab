module
public import ESWeakSixSmallClauses3
@[expose] public section
namespace ErdosSos1986
open Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem smPiece0 {G:Finset (Finset (Fin 6))} (hk:GraphK4Free G) (he:G.card≤9) (h12:smEdge12∈G) (h2:smEdge2∈G) : GraphColorable 3 G := by
  classical
  by_cases h3:smEdge3∈G
  · by_cases h4:smEdge4∈G
    · by_cases h13:smEdge13∈G
      · by_cases h14:smEdge14∈G
        · exact smObs99 hk h2 h3 h4 h12 h13 h14
        · by_cases h0:smEdge0∈G
          · by_cases h6:smEdge6∈G
            · by_cases h7:smEdge7∈G
              · exact smObs93 hk h0 h2 h3 h6 h7 h12
              · by_cases h8:smEdge8∈G
                · exact smObs94 hk h0 h2 h4 h6 h8 h13
                · by_cases h1:smEdge1∈G
                  · by_cases h9:smEdge9∈G
                    · by_cases h5:smEdge5∈G
                      · exact smObs90 hk h0 h1 h2 h5 h6 h9
                      · by_cases h10:smEdge10∈G
                        · exact smObs96 hk h1 h2 h3 h9 h10 h12
                        · by_cases h11:smEdge11∈G
                          · exact smObs97 hk h1 h2 h4 h9 h11 h13
                          · exact smCol58 h5 h7 h8 h10 h11 h14
                    · exact smCol85 h7 h8 h9 h14
                  · exact smCol39 h1 h7 h8 h14
            · by_cases h1:smEdge1∈G
              · by_cases h9:smEdge9∈G
                · by_cases h11:smEdge11∈G
                  · exact smObs97 hk h1 h2 h4 h9 h11 h13
                  · by_cases h10:smEdge10∈G
                    · exact smObs96 hk h1 h2 h3 h9 h10 h12
                    · exact smCol80 h6 h10 h11 h14
                · by_cases h5:smEdge5∈G
                  · by_cases h7:smEdge7∈G
                    · by_cases h10:smEdge10∈G
                      · exact smObs91 hk h0 h1 h3 h5 h7 h10
                      · by_cases h11:smEdge11∈G
                        · exact smObs121 he h0 h1 h2 h3 h4 h5 h7 h11 h12 h13
                        · exact smCol80 h6 h10 h11 h14
                    · by_cases h8:smEdge8∈G
                      · by_cases h10:smEdge10∈G
                        · exact smObs117 he h0 h1 h2 h3 h4 h5 h8 h10 h12 h13
                        · by_cases h11:smEdge11∈G
                          · exact smObs92 hk h0 h1 h4 h5 h8 h11
                          · exact smCol80 h6 h10 h11 h14
                      · exact smCol85 h7 h8 h9 h14
                  · exact smCol53 h5 h6 h9 h14
              · exact smCol34 h1 h6 h14
          · by_cases h9:smEdge9∈G
            · by_cases h1:smEdge1∈G
              · by_cases h10:smEdge10∈G
                · exact smObs96 hk h1 h2 h3 h9 h10 h12
                · by_cases h11:smEdge11∈G
                  · exact smObs97 hk h1 h2 h4 h9 h11 h13
                  · exact smCol20 h0 h10 h11 h14
              · by_cases h6:smEdge6∈G
                · by_cases h5:smEdge5∈G
                  · by_cases h7:smEdge7∈G
                    · by_cases h10:smEdge10∈G
                      · exact smObs100 hk h5 h6 h7 h9 h10 h12
                      · by_cases h11:smEdge11∈G
                        · exact smObs123 he h2 h3 h4 h5 h6 h7 h9 h11 h12 h13
                        · exact smCol20 h0 h10 h11 h14
                    · by_cases h8:smEdge8∈G
                      · by_cases h10:smEdge10∈G
                        · exact smObs119 he h2 h3 h4 h5 h6 h8 h9 h10 h12 h13
                        · by_cases h11:smEdge11∈G
                          · exact smObs101 hk h5 h6 h8 h9 h11 h13
                          · exact smCol20 h0 h10 h11 h14
                      · exact smCol39 h1 h7 h8 h14
                  · exact smCol5 h0 h1 h5 h14
                · exact smCol34 h1 h6 h14
            · exact smCol15 h0 h9 h14
      · by_cases h0:smEdge0∈G
        · by_cases h7:smEdge7∈G
          · by_cases h6:smEdge6∈G
            · exact smObs93 hk h0 h2 h3 h6 h7 h12
            · by_cases h8:smEdge8∈G
              · by_cases h14:smEdge14∈G
                · exact smObs95 hk h0 h3 h4 h7 h8 h14
                · by_cases h1:smEdge1∈G
                  · by_cases h5:smEdge5∈G
                    · by_cases h10:smEdge10∈G
                      · exact smObs91 hk h0 h1 h3 h5 h7 h10
                      · by_cases h11:smEdge11∈G
                        · exact smObs92 hk h0 h1 h4 h5 h8 h11
                        · exact smCol80 h6 h10 h11 h14
                    · by_cases h9:smEdge9∈G
                      · by_cases h10:smEdge10∈G
                        · exact smObs96 hk h1 h2 h3 h9 h10 h12
                        · by_cases h11:smEdge11∈G
                          · exact smObs105 he h0 h1 h2 h3 h4 h7 h8 h9 h11 h12
                          · exact smCol80 h6 h10 h11 h14
                      · exact smCol53 h5 h6 h9 h14
                  · exact smCol34 h1 h6 h14
              · by_cases h1:smEdge1∈G
                · by_cases h10:smEdge10∈G
                  · by_cases h5:smEdge5∈G
                    · exact smObs91 hk h0 h1 h3 h5 h7 h10
                    · by_cases h9:smEdge9∈G
                      · exact smObs96 hk h1 h2 h3 h9 h10 h12
                      · by_cases h11:smEdge11∈G
                        · by_cases h14:smEdge14∈G
                          · exact smObs98 hk h1 h3 h4 h10 h11 h14
                          · exact smCol53 h5 h6 h9 h14
                        · exact smCol52 h5 h6 h8 h9 h11 h13
                  · exact smCol79 h6 h8 h10 h13
                · exact smCol33 h1 h6 h8 h13
          · by_cases h1:smEdge1∈G
            · by_cases h10:smEdge10∈G
              · by_cases h9:smEdge9∈G
                · exact smObs96 hk h1 h2 h3 h9 h10 h12
                · by_cases h11:smEdge11∈G
                  · by_cases h14:smEdge14∈G
                    · exact smObs98 hk h1 h3 h4 h10 h11 h14
                    · by_cases h8:smEdge8∈G
                      · by_cases h5:smEdge5∈G
                        · exact smObs92 hk h0 h1 h4 h5 h8 h11
                        · by_cases h6:smEdge6∈G
                          · exact smObs107 he h0 h1 h2 h3 h4 h6 h8 h10 h11 h12
                          · exact smCol53 h5 h6 h9 h14
                      · exact smCol85 h7 h8 h9 h14
                  · exact smCol86 h7 h9 h11 h13
              · by_cases h5:smEdge5∈G
                · by_cases h6:smEdge6∈G
                  · by_cases h9:smEdge9∈G
                    · exact smObs90 hk h0 h1 h2 h5 h6 h9
                    · by_cases h11:smEdge11∈G
                      · by_cases h8:smEdge8∈G
                        · exact smObs92 hk h0 h1 h4 h5 h8 h11
                        · by_cases h14:smEdge14∈G
                          · exact smObs139 he h0 h1 h2 h3 h4 h5 h6 h11 h12 h14
                          · exact smCol85 h7 h8 h9 h14
                      · exact smCol86 h7 h9 h11 h13
                  · by_cases h8:smEdge8∈G
                    · by_cases h11:smEdge11∈G
                      · exact smObs92 hk h0 h1 h4 h5 h8 h11
                      · by_cases h9:smEdge9∈G
                        · by_cases h14:smEdge14∈G
                          · exact smObs135 he h0 h1 h2 h3 h4 h5 h8 h9 h12 h14
                          · exact smCol80 h6 h10 h11 h14
                        · exact smCol86 h7 h9 h11 h13
                    · exact smCol79 h6 h8 h10 h13
                · exact smCol59 h5 h7 h10 h13
            · exact smCol40 h1 h7 h13
        · by_cases h10:smEdge10∈G
          · by_cases h1:smEdge1∈G
            · by_cases h9:smEdge9∈G
              · exact smObs96 hk h1 h2 h3 h9 h10 h12
              · by_cases h11:smEdge11∈G
                · by_cases h14:smEdge14∈G
                  · exact smObs98 hk h1 h3 h4 h10 h11 h14
                  · exact smCol15 h0 h9 h14
                · exact smCol14 h0 h9 h11 h13
            · by_cases h5:smEdge5∈G
              · by_cases h7:smEdge7∈G
                · by_cases h6:smEdge6∈G
                  · by_cases h9:smEdge9∈G
                    · exact smObs100 hk h5 h6 h7 h9 h10 h12
                    · by_cases h11:smEdge11∈G
                      · by_cases h14:smEdge14∈G
                        · exact smObs141 he h2 h3 h4 h5 h6 h7 h10 h11 h12 h14
                        · exact smCol15 h0 h9 h14
                      · exact smCol14 h0 h9 h11 h13
                  · by_cases h14:smEdge14∈G
                    · by_cases h8:smEdge8∈G
                      · by_cases h9:smEdge9∈G
                        · exact smObs137 he h2 h3 h4 h5 h7 h8 h9 h10 h12 h14
                        · by_cases h11:smEdge11∈G
                          · exact smObs102 hk h5 h7 h8 h10 h11 h14
                          · exact smCol14 h0 h9 h11 h13
                      · exact smCol33 h1 h6 h8 h13
                    · exact smCol34 h1 h6 h14
                · exact smCol40 h1 h7 h13
              · exact smCol4 h0 h1 h5 h13
          · exact smCol21 h0 h10 h13
    · by_cases h6:smEdge6∈G
      · by_cases h7:smEdge7∈G
        · by_cases h0:smEdge0∈G
          · exact smObs93 hk h0 h2 h3 h6 h7 h12
          · by_cases h9:smEdge9∈G
            · by_cases h10:smEdge10∈G
              · by_cases h1:smEdge1∈G
                · exact smObs96 hk h1 h2 h3 h9 h10 h12
                · by_cases h5:smEdge5∈G
                  · exact smObs100 hk h5 h6 h7 h9 h10 h12
                  · by_cases h13:smEdge13∈G
                    · by_cases h14:smEdge14∈G
                      · by_cases h8:smEdge8∈G
                        · exact smObs103 hk h6 h7 h8 h12 h13 h14
                        · by_cases h11:smEdge11∈G
                          · exact smObs104 hk h9 h10 h11 h12 h13 h14
                          · exact smCol3 h0 h1 h4 h5 h8 h11
                      · exact smCol5 h0 h1 h5 h14
                    · exact smCol4 h0 h1 h5 h13
              · by_cases h13:smEdge13∈G
                · by_cases h8:smEdge8∈G
                  · by_cases h14:smEdge14∈G
                    · exact smObs103 hk h6 h7 h8 h12 h13 h14
                    · by_cases h11:smEdge11∈G
                      · by_cases h1:smEdge1∈G
                        · exact smObs124 he h1 h2 h3 h6 h7 h8 h9 h11 h12 h13
                        · by_cases h5:smEdge5∈G
                          · exact smObs101 hk h5 h6 h8 h9 h11 h13
                          · exact smCol5 h0 h1 h5 h14
                      · exact smCol20 h0 h10 h11 h14
                  · exact smCol19 h0 h4 h8 h10
                · exact smCol21 h0 h10 h13
            · by_cases h8:smEdge8∈G
              · by_cases h14:smEdge14∈G
                · by_cases h13:smEdge13∈G
                  · exact smObs103 hk h6 h7 h8 h12 h13 h14
                  · by_cases h10:smEdge10∈G
                    · by_cases h11:smEdge11∈G
                      · by_cases h1:smEdge1∈G
                        · exact smObs142 he h1 h2 h3 h6 h7 h8 h10 h11 h12 h14
                        · by_cases h5:smEdge5∈G
                          · exact smObs102 hk h5 h7 h8 h10 h11 h14
                          · exact smCol4 h0 h1 h5 h13
                      · exact smCol14 h0 h9 h11 h13
                    · exact smCol21 h0 h10 h13
                · exact smCol15 h0 h9 h14
              · exact smCol13 h0 h4 h8 h9
        · by_cases h9:smEdge9∈G
          · by_cases h1:smEdge1∈G
            · by_cases h10:smEdge10∈G
              · exact smObs96 hk h1 h2 h3 h9 h10 h12
              · by_cases h5:smEdge5∈G
                · by_cases h0:smEdge0∈G
                  · exact smObs90 hk h0 h1 h2 h5 h6 h9
                  · by_cases h8:smEdge8∈G
                    · by_cases h13:smEdge13∈G
                      · by_cases h11:smEdge11∈G
                        · exact smObs101 hk h5 h6 h8 h9 h11 h13
                        · by_cases h14:smEdge14∈G
                          · exact smObs160 he h1 h2 h3 h5 h6 h8 h9 h12 h13 h14
                          · exact smCol20 h0 h10 h11 h14
                      · exact smCol21 h0 h10 h13
                    · exact smCol19 h0 h4 h8 h10
                · exact smCol57 h4 h5 h7 h10
            · by_cases h13:smEdge13∈G
              · by_cases h11:smEdge11∈G
                · by_cases h5:smEdge5∈G
                  · by_cases h8:smEdge8∈G
                    · exact smObs101 hk h5 h6 h8 h9 h11 h13
                    · by_cases h14:smEdge14∈G
                      · by_cases h0:smEdge0∈G
                        · exact smObs169 he h0 h2 h3 h5 h6 h9 h11 h12 h13 h14
                        · by_cases h10:smEdge10∈G
                          · exact smObs104 hk h9 h10 h11 h12 h13 h14
                          · exact smCol19 h0 h4 h8 h10
                      · exact smCol39 h1 h7 h8 h14
                  · by_cases h10:smEdge10∈G
                    · by_cases h14:smEdge14∈G
                      · exact smObs104 hk h9 h10 h11 h12 h13 h14
                      · by_cases h0:smEdge0∈G
                        · by_cases h8:smEdge8∈G
                          · exact smObs128 he h0 h2 h3 h6 h8 h9 h10 h11 h12 h13
                          · exact smCol39 h1 h7 h8 h14
                        · exact smCol5 h0 h1 h5 h14
                    · exact smCol57 h4 h5 h7 h10
                · exact smCol38 h1 h4 h7 h11
              · exact smCol40 h1 h7 h13
          · exact smCol84 h4 h7 h9
      · by_cases h10:smEdge10∈G
        · by_cases h1:smEdge1∈G
          · by_cases h9:smEdge9∈G
            · exact smObs96 hk h1 h2 h3 h9 h10 h12
            · by_cases h5:smEdge5∈G
              · by_cases h7:smEdge7∈G
                · by_cases h0:smEdge0∈G
                  · exact smObs91 hk h0 h1 h3 h5 h7 h10
                  · by_cases h8:smEdge8∈G
                    · by_cases h14:smEdge14∈G
                      · by_cases h11:smEdge11∈G
                        · exact smObs102 hk h5 h7 h8 h10 h11 h14
                        · by_cases h13:smEdge13∈G
                          · exact smObs162 he h1 h2 h3 h5 h7 h8 h10 h12 h13 h14
                          · exact smCol14 h0 h9 h11 h13
                      · exact smCol15 h0 h9 h14
                    · exact smCol13 h0 h4 h8 h9
                · exact smCol84 h4 h7 h9
              · exact smCol51 h4 h5 h6 h9
          · by_cases h11:smEdge11∈G
            · by_cases h14:smEdge14∈G
              · by_cases h9:smEdge9∈G
                · by_cases h13:smEdge13∈G
                  · exact smObs104 hk h9 h10 h11 h12 h13 h14
                  · by_cases h7:smEdge7∈G
                    · by_cases h8:smEdge8∈G
                      · by_cases h0:smEdge0∈G
                        · exact smObs146 he h0 h2 h3 h7 h8 h9 h10 h11 h12 h14
                        · by_cases h5:smEdge5∈G
                          · exact smObs102 hk h5 h7 h8 h10 h11 h14
                          · exact smCol4 h0 h1 h5 h13
                      · exact smCol33 h1 h6 h8 h13
                    · exact smCol40 h1 h7 h13
                · by_cases h7:smEdge7∈G
                  · by_cases h5:smEdge5∈G
                    · by_cases h8:smEdge8∈G
                      · exact smObs102 hk h5 h7 h8 h10 h11 h14
                      · by_cases h0:smEdge0∈G
                        · by_cases h13:smEdge13∈G
                          · exact smObs173 he h0 h2 h3 h5 h7 h10 h11 h12 h13 h14
                          · exact smCol33 h1 h6 h8 h13
                        · exact smCol13 h0 h4 h8 h9
                    · exact smCol51 h4 h5 h6 h9
                  · exact smCol84 h4 h7 h9
              · exact smCol34 h1 h6 h14
            · exact smCol32 h1 h4 h6 h11
        · exact smCol78 h4 h6 h10
  · by_cases h6:smEdge6∈G
    · by_cases h9:smEdge9∈G
      · by_cases h13:smEdge13∈G
        · by_cases h5:smEdge5∈G
          · by_cases h8:smEdge8∈G
            · by_cases h11:smEdge11∈G
              · exact smObs101 hk h5 h6 h8 h9 h11 h13
              · by_cases h0:smEdge0∈G
                · by_cases h1:smEdge1∈G
                  · exact smObs90 hk h0 h1 h2 h5 h6 h9
                  · by_cases h4:smEdge4∈G
                    · exact smObs94 hk h0 h2 h4 h6 h8 h13
                    · by_cases h7:smEdge7∈G
                      · by_cases h10:smEdge10∈G
                        · exact smObs100 hk h5 h6 h7 h9 h10 h12
                        · by_cases h14:smEdge14∈G
                          · exact smObs103 hk h6 h7 h8 h12 h13 h14
                          · exact smCol35 h1 h3 h4 h10 h11 h14
                      · exact smCol38 h1 h4 h7 h11
                · by_cases h7:smEdge7∈G
                  · by_cases h10:smEdge10∈G
                    · exact smObs100 hk h5 h6 h7 h9 h10 h12
                    · by_cases h14:smEdge14∈G
                      · exact smObs103 hk h6 h7 h8 h12 h13 h14
                      · exact smCol20 h0 h10 h11 h14
                  · exact smCol17 h0 h3 h7 h11
            · by_cases h1:smEdge1∈G
              · by_cases h0:smEdge0∈G
                · exact smObs90 hk h0 h1 h2 h5 h6 h9
                · by_cases h4:smEdge4∈G
                  · by_cases h11:smEdge11∈G
                    · exact smObs97 hk h1 h2 h4 h9 h11 h13
                    · by_cases h7:smEdge7∈G
                      · by_cases h10:smEdge10∈G
                        · exact smObs100 hk h5 h6 h7 h9 h10 h12
                        · by_cases h14:smEdge14∈G
                          · exact smObs159 he h1 h2 h4 h5 h6 h7 h9 h12 h13 h14
                          · exact smCol20 h0 h10 h11 h14
                      · exact smCol17 h0 h3 h7 h11
                  · by_cases h10:smEdge10∈G
                    · by_cases h7:smEdge7∈G
                      · exact smObs100 hk h5 h6 h7 h9 h10 h12
                      · by_cases h11:smEdge11∈G
                        · by_cases h14:smEdge14∈G
                          · exact smObs104 hk h9 h10 h11 h12 h13 h14
                          · exact smCol16 h0 h3 h4 h7 h8 h14
                        · exact smCol17 h0 h3 h7 h11
                    · exact smCol19 h0 h4 h8 h10
              · by_cases h10:smEdge10∈G
                · by_cases h7:smEdge7∈G
                  · exact smObs100 hk h5 h6 h7 h9 h10 h12
                  · by_cases h14:smEdge14∈G
                    · by_cases h11:smEdge11∈G
                      · exact smObs104 hk h9 h10 h11 h12 h13 h14
                      · by_cases h0:smEdge0∈G
                        · by_cases h4:smEdge4∈G
                          · exact smObs163 he h0 h2 h4 h5 h6 h9 h10 h12 h13 h14
                          · exact smCol38 h1 h4 h7 h11
                        · exact smCol17 h0 h3 h7 h11
                    · exact smCol39 h1 h7 h8 h14
                · exact smCol36 h1 h3 h8 h10
          · by_cases h4:smEdge4∈G
            · by_cases h8:smEdge8∈G
              · by_cases h0:smEdge0∈G
                · exact smObs94 hk h0 h2 h4 h6 h8 h13
                · by_cases h1:smEdge1∈G
                  · by_cases h11:smEdge11∈G
                    · exact smObs97 hk h1 h2 h4 h9 h11 h13
                    · by_cases h7:smEdge7∈G
                      · by_cases h10:smEdge10∈G
                        · exact smObs120 he h1 h2 h4 h6 h7 h8 h9 h10 h12 h13
                        · by_cases h14:smEdge14∈G
                          · exact smObs103 hk h6 h7 h8 h12 h13 h14
                          · exact smCol20 h0 h10 h11 h14
                      · exact smCol17 h0 h3 h7 h11
                  · by_cases h14:smEdge14∈G
                    · by_cases h7:smEdge7∈G
                      · exact smObs103 hk h6 h7 h8 h12 h13 h14
                      · by_cases h10:smEdge10∈G
                        · by_cases h11:smEdge11∈G
                          · exact smObs104 hk h9 h10 h11 h12 h13 h14
                          · exact smCol17 h0 h3 h7 h11
                        · exact smCol1 h0 h1 h3 h5 h7 h10
                    · exact smCol5 h0 h1 h5 h14
              · by_cases h11:smEdge11∈G
                · by_cases h1:smEdge1∈G
                  · exact smObs97 hk h1 h2 h4 h9 h11 h13
                  · by_cases h10:smEdge10∈G
                    · by_cases h14:smEdge14∈G
                      · exact smObs104 hk h9 h10 h11 h12 h13 h14
                      · by_cases h0:smEdge0∈G
                        · by_cases h7:smEdge7∈G
                          · exact smObs126 he h0 h2 h4 h6 h7 h9 h10 h11 h12 h13
                          · exact smCol39 h1 h7 h8 h14
                        · exact smCol5 h0 h1 h5 h14
                    · exact smCol36 h1 h3 h8 h10
                · exact smCol55 h3 h5 h8 h11
            · by_cases h14:smEdge14∈G
              · by_cases h7:smEdge7∈G
                · by_cases h8:smEdge8∈G
                  · exact smObs103 hk h6 h7 h8 h12 h13 h14
                  · by_cases h11:smEdge11∈G
                    · by_cases h10:smEdge10∈G
                      · exact smObs104 hk h9 h10 h11 h12 h13 h14
                      · by_cases h0:smEdge0∈G
                        · by_cases h1:smEdge1∈G
                          · exact smObs170 he h0 h1 h2 h6 h7 h9 h11 h12 h13 h14
                          · exact smCol36 h1 h3 h8 h10
                        · exact smCol19 h0 h4 h8 h10
                    · exact smCol55 h3 h5 h8 h11
                · by_cases h10:smEdge10∈G
                  · by_cases h11:smEdge11∈G
                    · exact smObs104 hk h9 h10 h11 h12 h13 h14
                    · by_cases h0:smEdge0∈G
                      · by_cases h1:smEdge1∈G
                        · by_cases h8:smEdge8∈G
                          · exact smObs165 he h0 h1 h2 h6 h8 h9 h10 h12 h13 h14
                          · exact smCol55 h3 h5 h8 h11
                        · exact smCol38 h1 h4 h7 h11
                      · exact smCol17 h0 h3 h7 h11
                  · exact smCol57 h4 h5 h7 h10
              · exact smCol54 h3 h4 h5 h14
        · by_cases h5:smEdge5∈G
          · by_cases h0:smEdge0∈G
            · by_cases h1:smEdge1∈G
              · exact smObs90 hk h0 h1 h2 h5 h6 h9
              · by_cases h10:smEdge10∈G
                · by_cases h7:smEdge7∈G
                  · exact smObs100 hk h5 h6 h7 h9 h10 h12
                  · exact smCol40 h1 h7 h13
                · exact smCol37 h1 h3 h10 h13
            · by_cases h7:smEdge7∈G
              · by_cases h10:smEdge10∈G
                · exact smObs100 hk h5 h6 h7 h9 h10 h12
                · exact smCol21 h0 h10 h13
              · exact smCol18 h0 h3 h7 h13
          · exact smCol56 h3 h5 h13
      · by_cases h8:smEdge8∈G
        · by_cases h13:smEdge13∈G
          · by_cases h7:smEdge7∈G
            · by_cases h14:smEdge14∈G
              · exact smObs103 hk h6 h7 h8 h12 h13 h14
              · by_cases h4:smEdge4∈G
                · by_cases h0:smEdge0∈G
                  · exact smObs94 hk h0 h2 h4 h6 h8 h13
                  · exact smCol15 h0 h9 h14
                · exact smCol81 h3 h4 h9 h14
            · by_cases h0:smEdge0∈G
              · by_cases h4:smEdge4∈G
                · exact smObs94 hk h0 h2 h4 h6 h8 h13
                · exact smCol84 h4 h7 h9
              · exact smCol11 h0 h3 h7 h9
          · by_cases h11:smEdge11∈G
            · by_cases h5:smEdge5∈G
              · by_cases h0:smEdge0∈G
                · by_cases h1:smEdge1∈G
                  · by_cases h4:smEdge4∈G
                    · exact smObs92 hk h0 h1 h4 h5 h8 h11
                    · by_cases h7:smEdge7∈G
                      · by_cases h14:smEdge14∈G
                        · exact smObs140 he h0 h1 h2 h5 h6 h7 h8 h11 h12 h14
                        · exact smCol81 h3 h4 h9 h14
                      · exact smCol84 h4 h7 h9
                  · by_cases h7:smEdge7∈G
                    · by_cases h10:smEdge10∈G
                      · by_cases h4:smEdge4∈G
                        · exact smObs108 he h0 h2 h4 h5 h6 h7 h8 h10 h11 h12
                        · by_cases h14:smEdge14∈G
                          · exact smObs102 hk h5 h7 h8 h10 h11 h14
                          · exact smCol81 h3 h4 h9 h14
                      · exact smCol37 h1 h3 h10 h13
                    · exact smCol40 h1 h7 h13
                · by_cases h7:smEdge7∈G
                  · by_cases h10:smEdge10∈G
                    · by_cases h14:smEdge14∈G
                      · exact smObs102 hk h5 h7 h8 h10 h11 h14
                      · exact smCol15 h0 h9 h14
                    · exact smCol21 h0 h10 h13
                  · exact smCol11 h0 h3 h7 h9
              · exact smCol56 h3 h5 h13
            · exact smCol83 h3 h9 h11 h13
        · exact smCol82 h3 h8 h9
    · by_cases h11:smEdge11∈G
      · by_cases h9:smEdge9∈G
        · by_cases h13:smEdge13∈G
          · by_cases h1:smEdge1∈G
            · by_cases h4:smEdge4∈G
              · exact smObs97 hk h1 h2 h4 h9 h11 h13
              · by_cases h14:smEdge14∈G
                · by_cases h10:smEdge10∈G
                  · exact smObs104 hk h9 h10 h11 h12 h13 h14
                  · exact smCol78 h4 h6 h10
                · exact smCol72 h3 h4 h6 h14
            · by_cases h10:smEdge10∈G
              · by_cases h14:smEdge14∈G
                · exact smObs104 hk h9 h10 h11 h12 h13 h14
                · exact smCol34 h1 h6 h14
              · exact smCol30 h1 h3 h6 h10
          · by_cases h8:smEdge8∈G
            · by_cases h5:smEdge5∈G
              · by_cases h1:smEdge1∈G
                · by_cases h0:smEdge0∈G
                  · by_cases h4:smEdge4∈G
                    · exact smObs92 hk h0 h1 h4 h5 h8 h11
                    · by_cases h10:smEdge10∈G
                      · by_cases h14:smEdge14∈G
                        · exact smObs145 he h0 h1 h2 h5 h8 h9 h10 h11 h12 h14
                        · exact smCol72 h3 h4 h6 h14
                      · exact smCol78 h4 h6 h10
                  · by_cases h10:smEdge10∈G
                    · by_cases h7:smEdge7∈G
                      · by_cases h4:smEdge4∈G
                        · exact smObs110 he h1 h2 h4 h5 h7 h8 h9 h10 h11 h12
                        · by_cases h14:smEdge14∈G
                          · exact smObs102 hk h5 h7 h8 h10 h11 h14
                          · exact smCol72 h3 h4 h6 h14
                      · exact smCol18 h0 h3 h7 h13
                    · exact smCol21 h0 h10 h13
                · by_cases h10:smEdge10∈G
                  · by_cases h7:smEdge7∈G
                    · by_cases h14:smEdge14∈G
                      · exact smObs102 hk h5 h7 h8 h10 h11 h14
                      · exact smCol34 h1 h6 h14
                    · exact smCol40 h1 h7 h13
                  · exact smCol30 h1 h3 h6 h10
              · exact smCol56 h3 h5 h13
            · exact smCol73 h3 h6 h8 h13
        · by_cases h5:smEdge5∈G
          · by_cases h8:smEdge8∈G
            · by_cases h4:smEdge4∈G
              · by_cases h0:smEdge0∈G
                · by_cases h1:smEdge1∈G
                  · exact smObs92 hk h0 h1 h4 h5 h8 h11
                  · by_cases h10:smEdge10∈G
                    · by_cases h14:smEdge14∈G
                      · by_cases h7:smEdge7∈G
                        · exact smObs102 hk h5 h7 h8 h10 h11 h14
                        · by_cases h13:smEdge13∈G
                          · exact smObs175 he h0 h2 h4 h5 h8 h10 h11 h12 h13 h14
                          · exact smCol40 h1 h7 h13
                      · exact smCol34 h1 h6 h14
                    · exact smCol30 h1 h3 h6 h10
                · by_cases h7:smEdge7∈G
                  · by_cases h14:smEdge14∈G
                    · by_cases h10:smEdge10∈G
                      · exact smObs102 hk h5 h7 h8 h10 h11 h14
                      · by_cases h1:smEdge1∈G
                        · by_cases h13:smEdge13∈G
                          · exact smObs168 he h1 h2 h4 h5 h7 h8 h11 h12 h13 h14
                          · exact smCol21 h0 h10 h13
                        · exact smCol30 h1 h3 h6 h10
                    · exact smCol15 h0 h9 h14
                  · exact smCol11 h0 h3 h7 h9
              · by_cases h14:smEdge14∈G
                · by_cases h7:smEdge7∈G
                  · by_cases h10:smEdge10∈G
                    · exact smObs102 hk h5 h7 h8 h10 h11 h14
                    · exact smCol78 h4 h6 h10
                  · exact smCol84 h4 h7 h9
                · exact smCol72 h3 h4 h6 h14
            · exact smCol82 h3 h8 h9
          · exact smCol49 h3 h5 h6 h9
      · exact smCol74 h3 h6 h11

end ErdosSos1986
