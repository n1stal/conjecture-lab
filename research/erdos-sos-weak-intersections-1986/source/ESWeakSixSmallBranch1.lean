module
public import ESWeakSixSmallBranch0
@[expose] public section
namespace ErdosSos1986
open Finset
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem smPiece1 {G:Finset (Finset (Fin 6))} (hk:GraphK4Free G) (he:G.card≤9) (h12:smEdge12∈G) (h2:smEdge2∉G) : GraphColorable 3 G := by
  classical
  by_cases h7:smEdge7∈G
  · by_cases h10:smEdge10∈G
    · by_cases h5:smEdge5∈G
      · by_cases h9:smEdge9∈G
        · by_cases h6:smEdge6∈G
          · exact smObs100 hk h5 h6 h7 h9 h10 h12
          · by_cases h11:smEdge11∈G
            · by_cases h14:smEdge14∈G
              · by_cases h8:smEdge8∈G
                · exact smObs102 hk h5 h7 h8 h10 h11 h14
                · by_cases h13:smEdge13∈G
                  · exact smObs104 hk h9 h10 h11 h12 h13 h14
                  · by_cases h1:smEdge1∈G
                    · by_cases h3:smEdge3∈G
                      · by_cases h0:smEdge0∈G
                        · exact smObs91 hk h0 h1 h3 h5 h7 h10
                        · by_cases h4:smEdge4∈G
                          · exact smObs98 hk h1 h3 h4 h10 h11 h14
                          · exact smCol8 h0 h2 h4 h6 h8 h13
                      · exact smCol73 h3 h6 h8 h13
                    · exact smCol33 h1 h6 h8 h13
              · by_cases h1:smEdge1∈G
                · by_cases h0:smEdge0∈G
                  · by_cases h3:smEdge3∈G
                    · exact smObs91 hk h0 h1 h3 h5 h7 h10
                    · by_cases h4:smEdge4∈G
                      · by_cases h8:smEdge8∈G
                        · exact smObs92 hk h0 h1 h4 h5 h8 h11
                        · by_cases h13:smEdge13∈G
                          · exact smObs125 he h0 h1 h4 h5 h7 h9 h10 h11 h12 h13
                          · exact smCol73 h3 h6 h8 h13
                      · exact smCol72 h3 h4 h6 h14
                  · exact smCol10 h0 h2 h6 h14
                · exact smCol34 h1 h6 h14
            · by_cases h0:smEdge0∈G
              · by_cases h3:smEdge3∈G
                · by_cases h1:smEdge1∈G
                  · exact smObs91 hk h0 h1 h3 h5 h7 h10
                  · by_cases h4:smEdge4∈G
                    · by_cases h14:smEdge14∈G
                      · by_cases h8:smEdge8∈G
                        · exact smObs95 hk h0 h3 h4 h7 h8 h14
                        · by_cases h13:smEdge13∈G
                          · exact smObs164 he h0 h3 h4 h5 h7 h9 h10 h12 h13 h14
                          · exact smCol33 h1 h6 h8 h13
                      · exact smCol34 h1 h6 h14
                    · exact smCol32 h1 h4 h6 h11
                · exact smCol74 h3 h6 h11
              · exact smCol9 h0 h2 h6 h11
        · by_cases h14:smEdge14∈G
          · by_cases h8:smEdge8∈G
            · by_cases h11:smEdge11∈G
              · exact smObs102 hk h5 h7 h8 h10 h11 h14
              · by_cases h6:smEdge6∈G
                · by_cases h13:smEdge13∈G
                  · exact smObs103 hk h6 h7 h8 h12 h13 h14
                  · by_cases h0:smEdge0∈G
                    · by_cases h3:smEdge3∈G
                      · by_cases h1:smEdge1∈G
                        · exact smObs91 hk h0 h1 h3 h5 h7 h10
                        · by_cases h4:smEdge4∈G
                          · exact smObs95 hk h0 h3 h4 h7 h8 h14
                          · exact smCol27 h1 h2 h4 h9 h11 h13
                      · exact smCol83 h3 h9 h11 h13
                    · exact smCol14 h0 h9 h11 h13
                · by_cases h0:smEdge0∈G
                  · by_cases h3:smEdge3∈G
                    · by_cases h1:smEdge1∈G
                      · exact smObs91 hk h0 h1 h3 h5 h7 h10
                      · by_cases h4:smEdge4∈G
                        · exact smObs95 hk h0 h3 h4 h7 h8 h14
                        · exact smCol32 h1 h4 h6 h11
                    · exact smCol74 h3 h6 h11
                  · exact smCol9 h0 h2 h6 h11
            · by_cases h3:smEdge3∈G
              · by_cases h1:smEdge1∈G
                · by_cases h0:smEdge0∈G
                  · exact smObs91 hk h0 h1 h3 h5 h7 h10
                  · by_cases h4:smEdge4∈G
                    · by_cases h11:smEdge11∈G
                      · exact smObs98 hk h1 h3 h4 h10 h11 h14
                      · by_cases h6:smEdge6∈G
                        · by_cases h13:smEdge13∈G
                          · exact smObs161 he h1 h3 h4 h5 h6 h7 h10 h12 h13 h14
                          · exact smCol14 h0 h9 h11 h13
                        · exact smCol9 h0 h2 h6 h11
                    · exact smCol13 h0 h4 h8 h9
                · exact smCol28 h1 h2 h8 h9
              · exact smCol82 h3 h8 h9
          · by_cases h1:smEdge1∈G
            · by_cases h0:smEdge0∈G
              · by_cases h3:smEdge3∈G
                · exact smObs91 hk h0 h1 h3 h5 h7 h10
                · by_cases h4:smEdge4∈G
                  · by_cases h8:smEdge8∈G
                    · by_cases h11:smEdge11∈G
                      · exact smObs92 hk h0 h1 h4 h5 h8 h11
                      · by_cases h6:smEdge6∈G
                        · by_cases h13:smEdge13∈G
                          · exact smObs118 he h0 h1 h4 h5 h6 h7 h8 h10 h12 h13
                          · exact smCol83 h3 h9 h11 h13
                        · exact smCol74 h3 h6 h11
                    · exact smCol82 h3 h8 h9
                  · exact smCol81 h3 h4 h9 h14
              · exact smCol15 h0 h9 h14
            · exact smCol29 h1 h2 h9 h14
      · by_cases h14:smEdge14∈G
        · by_cases h13:smEdge13∈G
          · by_cases h8:smEdge8∈G
            · by_cases h6:smEdge6∈G
              · exact smObs103 hk h6 h7 h8 h12 h13 h14
              · by_cases h9:smEdge9∈G
                · by_cases h11:smEdge11∈G
                  · exact smObs104 hk h9 h10 h11 h12 h13 h14
                  · by_cases h0:smEdge0∈G
                    · by_cases h3:smEdge3∈G
                      · by_cases h1:smEdge1∈G
                        · exact smObs166 he h0 h1 h3 h7 h8 h9 h10 h12 h13 h14
                        · by_cases h4:smEdge4∈G
                          · exact smObs95 hk h0 h3 h4 h7 h8 h14
                          · exact smCol32 h1 h4 h6 h11
                      · exact smCol74 h3 h6 h11
                    · exact smCol9 h0 h2 h6 h11
                · by_cases h3:smEdge3∈G
                  · by_cases h4:smEdge4∈G
                    · by_cases h0:smEdge0∈G
                      · exact smObs95 hk h0 h3 h4 h7 h8 h14
                      · by_cases h1:smEdge1∈G
                        · by_cases h11:smEdge11∈G
                          · exact smObs98 hk h1 h3 h4 h10 h11 h14
                          · exact smCol9 h0 h2 h6 h11
                        · exact smCol0 h0 h1 h2 h5 h6 h9
                    · exact smCol51 h4 h5 h6 h9
                  · exact smCol49 h3 h5 h6 h9
            · by_cases h11:smEdge11∈G
              · by_cases h9:smEdge9∈G
                · exact smObs104 hk h9 h10 h11 h12 h13 h14
                · by_cases h3:smEdge3∈G
                  · by_cases h1:smEdge1∈G
                    · by_cases h4:smEdge4∈G
                      · exact smObs98 hk h1 h3 h4 h10 h11 h14
                      · by_cases h0:smEdge0∈G
                        · by_cases h6:smEdge6∈G
                          · exact smObs174 he h0 h1 h3 h6 h7 h10 h11 h12 h13 h14
                          · exact smCol51 h4 h5 h6 h9
                        · exact smCol13 h0 h4 h8 h9
                    · exact smCol28 h1 h2 h8 h9
                  · exact smCol82 h3 h8 h9
              · exact smCol47 h2 h5 h8 h11
          · by_cases h3:smEdge3∈G
            · by_cases h4:smEdge4∈G
              · by_cases h0:smEdge0∈G
                · by_cases h8:smEdge8∈G
                  · exact smObs95 hk h0 h3 h4 h7 h8 h14
                  · by_cases h11:smEdge11∈G
                    · by_cases h1:smEdge1∈G
                      · exact smObs98 hk h1 h3 h4 h10 h11 h14
                      · by_cases h6:smEdge6∈G
                        · by_cases h9:smEdge9∈G
                          · exact smObs144 he h0 h3 h4 h6 h7 h9 h10 h11 h12 h14
                          · exact smCol28 h1 h2 h8 h9
                        · exact smCol33 h1 h6 h8 h13
                    · exact smCol47 h2 h5 h8 h11
                · by_cases h1:smEdge1∈G
                  · by_cases h11:smEdge11∈G
                    · exact smObs98 hk h1 h3 h4 h10 h11 h14
                    · by_cases h6:smEdge6∈G
                      · by_cases h8:smEdge8∈G
                        · by_cases h9:smEdge9∈G
                          · exact smObs138 he h1 h3 h4 h6 h7 h8 h9 h10 h12 h14
                          · exact smCol14 h0 h9 h11 h13
                        · exact smCol47 h2 h5 h8 h11
                      · exact smCol9 h0 h2 h6 h11
                  · exact smCol4 h0 h1 h5 h13
              · exact smCol46 h2 h4 h5 h13
            · exact smCol56 h3 h5 h13
        · exact smCol48 h2 h5 h14
    · by_cases h8:smEdge8∈G
      · by_cases h14:smEdge14∈G
        · by_cases h6:smEdge6∈G
          · by_cases h13:smEdge13∈G
            · exact smObs103 hk h6 h7 h8 h12 h13 h14
            · by_cases h4:smEdge4∈G
              · by_cases h0:smEdge0∈G
                · by_cases h3:smEdge3∈G
                  · exact smObs95 hk h0 h3 h4 h7 h8 h14
                  · by_cases h1:smEdge1∈G
                    · by_cases h5:smEdge5∈G
                      · by_cases h9:smEdge9∈G
                        · exact smObs136 he h0 h1 h4 h5 h6 h7 h8 h9 h12 h14
                        · by_cases h11:smEdge11∈G
                          · exact smObs92 hk h0 h1 h4 h5 h8 h11
                          · exact smCol83 h3 h9 h11 h13
                      · exact smCol56 h3 h5 h13
                    · exact smCol37 h1 h3 h10 h13
                · exact smCol21 h0 h10 h13
              · exact smCol69 h2 h4 h10 h13
          · by_cases h0:smEdge0∈G
            · by_cases h4:smEdge4∈G
              · by_cases h3:smEdge3∈G
                · exact smObs95 hk h0 h3 h4 h7 h8 h14
                · by_cases h1:smEdge1∈G
                  · by_cases h11:smEdge11∈G
                    · by_cases h5:smEdge5∈G
                      · exact smObs92 hk h0 h1 h4 h5 h8 h11
                      · by_cases h9:smEdge9∈G
                        · by_cases h13:smEdge13∈G
                          · exact smObs172 he h0 h1 h4 h7 h8 h9 h11 h12 h13 h14
                          · exact smCol56 h3 h5 h13
                        · exact smCol49 h3 h5 h6 h9
                    · exact smCol74 h3 h6 h11
                  · exact smCol30 h1 h3 h6 h10
              · exact smCol78 h4 h6 h10
            · exact smCol7 h0 h2 h6 h10
        · by_cases h6:smEdge6∈G
          · by_cases h11:smEdge11∈G
            · by_cases h5:smEdge5∈G
              · by_cases h9:smEdge9∈G
                · by_cases h13:smEdge13∈G
                  · exact smObs101 hk h5 h6 h8 h9 h11 h13
                  · by_cases h0:smEdge0∈G
                    · by_cases h4:smEdge4∈G
                      · by_cases h1:smEdge1∈G
                        · exact smObs92 hk h0 h1 h4 h5 h8 h11
                        · by_cases h3:smEdge3∈G
                          · exact smObs106 he h0 h3 h4 h5 h6 h7 h8 h9 h11 h12
                          · exact smCol37 h1 h3 h10 h13
                      · exact smCol69 h2 h4 h10 h13
                    · exact smCol21 h0 h10 h13
                · by_cases h0:smEdge0∈G
                  · by_cases h1:smEdge1∈G
                    · by_cases h4:smEdge4∈G
                      · exact smObs92 hk h0 h1 h4 h5 h8 h11
                      · by_cases h3:smEdge3∈G
                        · by_cases h13:smEdge13∈G
                          · exact smObs122 he h0 h1 h3 h5 h6 h7 h8 h11 h12 h13
                          · exact smCol69 h2 h4 h10 h13
                        · exact smCol81 h3 h4 h9 h14
                    · exact smCol29 h1 h2 h9 h14
                  · exact smCol15 h0 h9 h14
              · exact smCol48 h2 h5 h14
            · exact smCol71 h2 h10 h11 h14
          · by_cases h0:smEdge0∈G
            · by_cases h11:smEdge11∈G
              · by_cases h4:smEdge4∈G
                · by_cases h1:smEdge1∈G
                  · by_cases h5:smEdge5∈G
                    · exact smObs92 hk h0 h1 h4 h5 h8 h11
                    · exact smCol48 h2 h5 h14
                  · exact smCol34 h1 h6 h14
                · exact smCol78 h4 h6 h10
              · exact smCol71 h2 h10 h11 h14
            · exact smCol7 h0 h2 h6 h10
      · exact smCol70 h2 h8 h10
  · by_cases h11:smEdge11∈G
    · by_cases h9:smEdge9∈G
      · by_cases h13:smEdge13∈G
        · by_cases h10:smEdge10∈G
          · by_cases h14:smEdge14∈G
            · exact smObs104 hk h9 h10 h11 h12 h13 h14
            · by_cases h8:smEdge8∈G
              · by_cases h5:smEdge5∈G
                · by_cases h6:smEdge6∈G
                  · exact smObs101 hk h5 h6 h8 h9 h11 h13
                  · by_cases h0:smEdge0∈G
                    · by_cases h1:smEdge1∈G
                      · by_cases h3:smEdge3∈G
                        · exact smObs127 he h0 h1 h3 h5 h8 h9 h10 h11 h12 h13
                        · by_cases h4:smEdge4∈G
                          · exact smObs92 hk h0 h1 h4 h5 h8 h11
                          · exact smCol72 h3 h4 h6 h14
                      · exact smCol34 h1 h6 h14
                    · exact smCol10 h0 h2 h6 h14
                · exact smCol48 h2 h5 h14
              · exact smCol67 h2 h7 h8 h14
          · by_cases h5:smEdge5∈G
            · by_cases h8:smEdge8∈G
              · by_cases h6:smEdge6∈G
                · exact smObs101 hk h5 h6 h8 h9 h11 h13
                · by_cases h0:smEdge0∈G
                  · by_cases h4:smEdge4∈G
                    · by_cases h1:smEdge1∈G
                      · exact smObs92 hk h0 h1 h4 h5 h8 h11
                      · by_cases h3:smEdge3∈G
                        · by_cases h14:smEdge14∈G
                          · exact smObs171 he h0 h3 h4 h5 h8 h9 h11 h12 h13 h14
                          · exact smCol34 h1 h6 h14
                        · exact smCol30 h1 h3 h6 h10
                    · exact smCol78 h4 h6 h10
                  · exact smCol7 h0 h2 h6 h10
              · exact smCol70 h2 h8 h10
            · exact smCol45 h2 h5 h7 h10
        · by_cases h10:smEdge10∈G
          · by_cases h4:smEdge4∈G
            · by_cases h1:smEdge1∈G
              · by_cases h3:smEdge3∈G
                · by_cases h14:smEdge14∈G
                  · exact smObs98 hk h1 h3 h4 h10 h11 h14
                  · by_cases h5:smEdge5∈G
                    · by_cases h8:smEdge8∈G
                      · by_cases h0:smEdge0∈G
                        · exact smObs92 hk h0 h1 h4 h5 h8 h11
                        · by_cases h6:smEdge6∈G
                          · exact smObs109 he h1 h3 h4 h5 h6 h8 h9 h10 h11 h12
                          · exact smCol10 h0 h2 h6 h14
                      · exact smCol67 h2 h7 h8 h14
                    · exact smCol48 h2 h5 h14
                · by_cases h5:smEdge5∈G
                  · by_cases h0:smEdge0∈G
                    · by_cases h8:smEdge8∈G
                      · exact smObs92 hk h0 h1 h4 h5 h8 h11
                      · by_cases h6:smEdge6∈G
                        · by_cases h14:smEdge14∈G
                          · exact smObs143 he h0 h1 h4 h5 h6 h9 h10 h11 h12 h14
                          · exact smCol67 h2 h7 h8 h14
                        · exact smCol73 h3 h6 h8 h13
                    · exact smCol18 h0 h3 h7 h13
                  · exact smCol56 h3 h5 h13
              · exact smCol40 h1 h7 h13
            · exact smCol66 h2 h4 h7 h13
          · by_cases h5:smEdge5∈G
            · by_cases h4:smEdge4∈G
              · by_cases h8:smEdge8∈G
                · by_cases h0:smEdge0∈G
                  · by_cases h1:smEdge1∈G
                    · exact smObs92 hk h0 h1 h4 h5 h8 h11
                    · exact smCol40 h1 h7 h13
                  · exact smCol21 h0 h10 h13
                · exact smCol70 h2 h8 h10
              · exact smCol66 h2 h4 h7 h13
            · exact smCol45 h2 h5 h7 h10
      · by_cases h1:smEdge1∈G
        · by_cases h4:smEdge4∈G
          · by_cases h14:smEdge14∈G
            · by_cases h3:smEdge3∈G
              · by_cases h10:smEdge10∈G
                · exact smObs98 hk h1 h3 h4 h10 h11 h14
                · by_cases h5:smEdge5∈G
                  · by_cases h8:smEdge8∈G
                    · by_cases h0:smEdge0∈G
                      · exact smObs92 hk h0 h1 h4 h5 h8 h11
                      · by_cases h6:smEdge6∈G
                        · by_cases h13:smEdge13∈G
                          · exact smObs167 he h1 h3 h4 h5 h6 h8 h11 h12 h13 h14
                          · exact smCol21 h0 h10 h13
                        · exact smCol7 h0 h2 h6 h10
                    · exact smCol70 h2 h8 h10
                  · exact smCol45 h2 h5 h7 h10
              · by_cases h0:smEdge0∈G
                · by_cases h8:smEdge8∈G
                  · by_cases h5:smEdge5∈G
                    · exact smObs92 hk h0 h1 h4 h5 h8 h11
                    · by_cases h10:smEdge10∈G
                      · by_cases h6:smEdge6∈G
                        · by_cases h13:smEdge13∈G
                          · exact smObs176 he h0 h1 h4 h6 h8 h10 h11 h12 h13 h14
                          · exact smCol56 h3 h5 h13
                        · exact smCol49 h3 h5 h6 h9
                      · exact smCol45 h2 h5 h7 h10
                  · exact smCol82 h3 h8 h9
                · exact smCol11 h0 h3 h7 h9
            · by_cases h8:smEdge8∈G
              · by_cases h0:smEdge0∈G
                · by_cases h5:smEdge5∈G
                  · exact smObs92 hk h0 h1 h4 h5 h8 h11
                  · exact smCol48 h2 h5 h14
                · exact smCol15 h0 h9 h14
              · exact smCol67 h2 h7 h8 h14
          · exact smCol84 h4 h7 h9
        · exact smCol26 h1 h2 h7 h9
    · exact smCol68 h2 h7 h11

end ErdosSos1986
