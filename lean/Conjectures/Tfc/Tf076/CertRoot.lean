import Conjectures.Tfc.Tf076.CertChecker
import Conjectures.Tfc.Tf076.CertPart01
import Conjectures.Tfc.Tf076.CertPart02
import Conjectures.Tfc.Tf076.CertPart03
import Conjectures.Tfc.Tf076.CertPart04
import Conjectures.Tfc.Tf076.CertPart05
import Conjectures.Tfc.Tf076.CertPart06
import Conjectures.Tfc.Tf076.CertPart07
import Conjectures.Tfc.Tf076.CertPart08
import Conjectures.Tfc.Tf076.CertPart09
import Conjectures.Tfc.Tf076.CertPart10
import Conjectures.Tfc.Tf076.CertPart11

namespace Tf076CertRoot
open Tf076CertChecker

private theorem split_ok (b bl br : Box) (ax : Nat) (l r : KDTree)
    (hbl : (splitBox b ax).1 = bl) (hbr : (splitBox b ax).2 = br)
    (hl : checkTree bl l = true) (hr : checkTree br r = true) :
    checkTree b (KDTree.split ax l r) = true := by
  show (checkTree (splitBox b ax).1 l && checkTree (splitBox b ax).2 r) = true
  rw [hbl, hbr, hl, hr]
  rfl

set_option maxRecDepth 20000 in
def rootTree : KDTree := (KDTree.split 1 Tf076CertPart01.tree0 (KDTree.split 2 Tf076CertPart01.tree1 (KDTree.split 1 Tf076CertPart02.tree2 (KDTree.split 2 (KDTree.split 0 Tf076CertPart02.tree3 (KDTree.split 1 (KDTree.split 2 Tf076CertPart02.tree4 (KDTree.split 0 (KDTree.split 1 (KDTree.split 2 Tf076CertPart02.tree5 (KDTree.split 0 Tf076CertPart02.tree6 (KDTree.split 1 Tf076CertPart03.tree7 (KDTree.split 2 Tf076CertPart04.tree8 (KDTree.split 0 (KDTree.split 1 (KDTree.split 2 (KDTree.split 0 Tf076CertPart04.tree9 (KDTree.split 1 (KDTree.split 2 (KDTree.split 0 Tf076CertPart04.tree10 (KDTree.split 1 Tf076CertPart04.tree11 Tf076CertPart05.tree12)) Tf076CertPart05.tree13) Tf076CertPart05.tree14)) Tf076CertPart05.tree15) Tf076CertPart05.tree16) (KDTree.split 1 (KDTree.split 2 (KDTree.split 0 (KDTree.split 1 (KDTree.split 2 (KDTree.split 0 (KDTree.split 1 (KDTree.split 2 Tf076CertPart06.tree17 (KDTree.split 0 (KDTree.split 1 Tf076CertPart06.tree18 Tf076CertPart07.tree19) Tf076CertPart07.tree20)) (KDTree.split 2 Tf076CertPart07.tree21 (KDTree.split 0 (KDTree.split 1 (KDTree.split 2 (KDTree.split 0 (KDTree.split 1 (KDTree.split 2 Tf076CertPart08.tree22 (KDTree.split 0 (KDTree.split 1 (KDTree.split 2 (KDTree.split 0 Tf076CertPart09.tree23 Tf076CertPart09.tree24) Tf076CertPart10.tree25) Tf076CertPart10.tree26) Tf076CertPart10.tree27)) Tf076CertPart10.tree28) Tf076CertPart10.tree29) Tf076CertPart11.tree30) Tf076CertPart11.tree31) Tf076CertPart11.tree32))) Tf076CertPart11.tree33) Tf076CertPart11.tree34) Tf076CertPart11.tree35) Tf076CertPart11.tree36) Tf076CertPart11.tree37) Tf076CertPart11.tree38)))))) Tf076CertPart11.tree39) Tf076CertPart11.tree40)) Tf076CertPart11.tree41)) Tf076CertPart11.tree42))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem cert_root_ok : checkTree rootBox rootTree = true := by
  unfold rootTree
  refine split_ok _ ⟨1, 27, 6, -50, 0, 7, -20, 20, 6⟩ ⟨1, 27, 6, 0, 50, 7, -20, 20, 6⟩ _ _ _ rfl rfl ?_ ?_
  ·
    exact Tf076CertPart01.ok0
  ·
    refine split_ok _ ⟨1, 27, 6, 0, 50, 7, -40, 0, 7⟩ ⟨1, 27, 6, 0, 50, 7, 0, 40, 7⟩ _ _ _ rfl rfl ?_ ?_
    ·
      exact Tf076CertPart01.ok1
    ·
      refine split_ok _ ⟨1, 27, 6, 0, 50, 8, 0, 40, 7⟩ ⟨1, 27, 6, 50, 100, 8, 0, 40, 7⟩ _ _ _ rfl rfl ?_ ?_
      ·
        exact Tf076CertPart02.ok2
      ·
        refine split_ok _ ⟨1, 27, 6, 50, 100, 8, 0, 40, 8⟩ ⟨1, 27, 6, 50, 100, 8, 40, 80, 8⟩ _ _ _ rfl rfl ?_ ?_
        ·
          refine split_ok _ ⟨2, 28, 7, 50, 100, 8, 0, 40, 8⟩ ⟨28, 54, 7, 50, 100, 8, 0, 40, 8⟩ _ _ _ rfl rfl ?_ ?_
          ·
            exact Tf076CertPart02.ok3
          ·
            refine split_ok _ ⟨28, 54, 7, 100, 150, 9, 0, 40, 8⟩ ⟨28, 54, 7, 150, 200, 9, 0, 40, 8⟩ _ _ _ rfl rfl ?_ ?_
            ·
              refine split_ok _ ⟨28, 54, 7, 100, 150, 9, 0, 40, 9⟩ ⟨28, 54, 7, 100, 150, 9, 40, 80, 9⟩ _ _ _ rfl rfl ?_ ?_
              ·
                exact Tf076CertPart02.ok4
              ·
                refine split_ok _ ⟨56, 82, 8, 100, 150, 9, 40, 80, 9⟩ ⟨82, 108, 8, 100, 150, 9, 40, 80, 9⟩ _ _ _ rfl rfl ?_ ?_
                ·
                  refine split_ok _ ⟨56, 82, 8, 200, 250, 10, 40, 80, 9⟩ ⟨56, 82, 8, 250, 300, 10, 40, 80, 9⟩ _ _ _ rfl rfl ?_ ?_
                  ·
                    refine split_ok _ ⟨56, 82, 8, 200, 250, 10, 80, 120, 10⟩ ⟨56, 82, 8, 200, 250, 10, 120, 160, 10⟩ _ _ _ rfl rfl ?_ ?_
                    ·
                      exact Tf076CertPart02.ok5
                    ·
                      refine split_ok _ ⟨112, 138, 9, 200, 250, 10, 120, 160, 10⟩ ⟨138, 164, 9, 200, 250, 10, 120, 160, 10⟩ _ _ _ rfl rfl ?_ ?_
                      ·
                        exact Tf076CertPart02.ok6
                      ·
                        refine split_ok _ ⟨138, 164, 9, 400, 450, 11, 120, 160, 10⟩ ⟨138, 164, 9, 450, 500, 11, 120, 160, 10⟩ _ _ _ rfl rfl ?_ ?_
                        ·
                          exact Tf076CertPart03.ok7
                        ·
                          refine split_ok _ ⟨138, 164, 9, 450, 500, 11, 240, 280, 11⟩ ⟨138, 164, 9, 450, 500, 11, 280, 320, 11⟩ _ _ _ rfl rfl ?_ ?_
                          ·
                            exact Tf076CertPart04.ok8
                          ·
                            refine split_ok _ ⟨276, 302, 10, 450, 500, 11, 280, 320, 11⟩ ⟨302, 328, 10, 450, 500, 11, 280, 320, 11⟩ _ _ _ rfl rfl ?_ ?_
                            ·
                              refine split_ok _ ⟨276, 302, 10, 900, 950, 12, 280, 320, 11⟩ ⟨276, 302, 10, 950, 1000, 12, 280, 320, 11⟩ _ _ _ rfl rfl ?_ ?_
                              ·
                                refine split_ok _ ⟨276, 302, 10, 900, 950, 12, 560, 600, 12⟩ ⟨276, 302, 10, 900, 950, 12, 600, 640, 12⟩ _ _ _ rfl rfl ?_ ?_
                                ·
                                  refine split_ok _ ⟨552, 578, 11, 900, 950, 12, 560, 600, 12⟩ ⟨578, 604, 11, 900, 950, 12, 560, 600, 12⟩ _ _ _ rfl rfl ?_ ?_
                                  ·
                                    exact Tf076CertPart04.ok9
                                  ·
                                    refine split_ok _ ⟨578, 604, 11, 1800, 1850, 13, 560, 600, 12⟩ ⟨578, 604, 11, 1850, 1900, 13, 560, 600, 12⟩ _ _ _ rfl rfl ?_ ?_
                                    ·
                                      refine split_ok _ ⟨578, 604, 11, 1800, 1850, 13, 1120, 1160, 13⟩ ⟨578, 604, 11, 1800, 1850, 13, 1160, 1200, 13⟩ _ _ _ rfl rfl ?_ ?_
                                      ·
                                        refine split_ok _ ⟨1156, 1182, 12, 1800, 1850, 13, 1120, 1160, 13⟩ ⟨1182, 1208, 12, 1800, 1850, 13, 1120, 1160, 13⟩ _ _ _ rfl rfl ?_ ?_
                                        ·
                                          exact Tf076CertPart04.ok10
                                        ·
                                          refine split_ok _ ⟨1182, 1208, 12, 3600, 3650, 14, 1120, 1160, 13⟩ ⟨1182, 1208, 12, 3650, 3700, 14, 1120, 1160, 13⟩ _ _ _ rfl rfl ?_ ?_
                                          ·
                                            exact Tf076CertPart04.ok11
                                          ·
                                            exact Tf076CertPart05.ok12
                                      ·
                                        exact Tf076CertPart05.ok13
                                    ·
                                      exact Tf076CertPart05.ok14
                                ·
                                  exact Tf076CertPart05.ok15
                              ·
                                exact Tf076CertPart05.ok16
                            ·
                              refine split_ok _ ⟨302, 328, 10, 900, 950, 12, 280, 320, 11⟩ ⟨302, 328, 10, 950, 1000, 12, 280, 320, 11⟩ _ _ _ rfl rfl ?_ ?_
                              ·
                                refine split_ok _ ⟨302, 328, 10, 900, 950, 12, 560, 600, 12⟩ ⟨302, 328, 10, 900, 950, 12, 600, 640, 12⟩ _ _ _ rfl rfl ?_ ?_
                                ·
                                  refine split_ok _ ⟨604, 630, 11, 900, 950, 12, 560, 600, 12⟩ ⟨630, 656, 11, 900, 950, 12, 560, 600, 12⟩ _ _ _ rfl rfl ?_ ?_
                                  ·
                                    refine split_ok _ ⟨604, 630, 11, 1800, 1850, 13, 560, 600, 12⟩ ⟨604, 630, 11, 1850, 1900, 13, 560, 600, 12⟩ _ _ _ rfl rfl ?_ ?_
                                    ·
                                      refine split_ok _ ⟨604, 630, 11, 1800, 1850, 13, 1120, 1160, 13⟩ ⟨604, 630, 11, 1800, 1850, 13, 1160, 1200, 13⟩ _ _ _ rfl rfl ?_ ?_
                                      ·
                                        refine split_ok _ ⟨1208, 1234, 12, 1800, 1850, 13, 1120, 1160, 13⟩ ⟨1234, 1260, 12, 1800, 1850, 13, 1120, 1160, 13⟩ _ _ _ rfl rfl ?_ ?_
                                        ·
                                          refine split_ok _ ⟨1208, 1234, 12, 3600, 3650, 14, 1120, 1160, 13⟩ ⟨1208, 1234, 12, 3650, 3700, 14, 1120, 1160, 13⟩ _ _ _ rfl rfl ?_ ?_
                                          ·
                                            refine split_ok _ ⟨1208, 1234, 12, 3600, 3650, 14, 2240, 2280, 14⟩ ⟨1208, 1234, 12, 3600, 3650, 14, 2280, 2320, 14⟩ _ _ _ rfl rfl ?_ ?_
                                            ·
                                              exact Tf076CertPart06.ok17
                                            ·
                                              refine split_ok _ ⟨2416, 2442, 13, 3600, 3650, 14, 2280, 2320, 14⟩ ⟨2442, 2468, 13, 3600, 3650, 14, 2280, 2320, 14⟩ _ _ _ rfl rfl ?_ ?_
                                              ·
                                                refine split_ok _ ⟨2416, 2442, 13, 7200, 7250, 15, 2280, 2320, 14⟩ ⟨2416, 2442, 13, 7250, 7300, 15, 2280, 2320, 14⟩ _ _ _ rfl rfl ?_ ?_
                                                ·
                                                  exact Tf076CertPart06.ok18
                                                ·
                                                  exact Tf076CertPart07.ok19
                                              ·
                                                exact Tf076CertPart07.ok20
                                          ·
                                            refine split_ok _ ⟨1208, 1234, 12, 3650, 3700, 14, 2240, 2280, 14⟩ ⟨1208, 1234, 12, 3650, 3700, 14, 2280, 2320, 14⟩ _ _ _ rfl rfl ?_ ?_
                                            ·
                                              exact Tf076CertPart07.ok21
                                            ·
                                              refine split_ok _ ⟨2416, 2442, 13, 3650, 3700, 14, 2280, 2320, 14⟩ ⟨2442, 2468, 13, 3650, 3700, 14, 2280, 2320, 14⟩ _ _ _ rfl rfl ?_ ?_
                                              ·
                                                refine split_ok _ ⟨2416, 2442, 13, 7300, 7350, 15, 2280, 2320, 14⟩ ⟨2416, 2442, 13, 7350, 7400, 15, 2280, 2320, 14⟩ _ _ _ rfl rfl ?_ ?_
                                                ·
                                                  refine split_ok _ ⟨2416, 2442, 13, 7300, 7350, 15, 4560, 4600, 15⟩ ⟨2416, 2442, 13, 7300, 7350, 15, 4600, 4640, 15⟩ _ _ _ rfl rfl ?_ ?_
                                                  ·
                                                    refine split_ok _ ⟨4832, 4858, 14, 7300, 7350, 15, 4560, 4600, 15⟩ ⟨4858, 4884, 14, 7300, 7350, 15, 4560, 4600, 15⟩ _ _ _ rfl rfl ?_ ?_
                                                    ·
                                                      refine split_ok _ ⟨4832, 4858, 14, 14600, 14650, 16, 4560, 4600, 15⟩ ⟨4832, 4858, 14, 14650, 14700, 16, 4560, 4600, 15⟩ _ _ _ rfl rfl ?_ ?_
                                                      ·
                                                        refine split_ok _ ⟨4832, 4858, 14, 14600, 14650, 16, 9120, 9160, 16⟩ ⟨4832, 4858, 14, 14600, 14650, 16, 9160, 9200, 16⟩ _ _ _ rfl rfl ?_ ?_
                                                        ·
                                                          exact Tf076CertPart08.ok22
                                                        ·
                                                          refine split_ok _ ⟨9664, 9690, 15, 14600, 14650, 16, 9160, 9200, 16⟩ ⟨9690, 9716, 15, 14600, 14650, 16, 9160, 9200, 16⟩ _ _ _ rfl rfl ?_ ?_
                                                          ·
                                                            refine split_ok _ ⟨9664, 9690, 15, 29200, 29250, 17, 9160, 9200, 16⟩ ⟨9664, 9690, 15, 29250, 29300, 17, 9160, 9200, 16⟩ _ _ _ rfl rfl ?_ ?_
                                                            ·
                                                              refine split_ok _ ⟨9664, 9690, 15, 29200, 29250, 17, 18320, 18360, 17⟩ ⟨9664, 9690, 15, 29200, 29250, 17, 18360, 18400, 17⟩ _ _ _ rfl rfl ?_ ?_
                                                              ·
                                                                refine split_ok _ ⟨19328, 19354, 16, 29200, 29250, 17, 18320, 18360, 17⟩ ⟨19354, 19380, 16, 29200, 29250, 17, 18320, 18360, 17⟩ _ _ _ rfl rfl ?_ ?_
                                                                ·
                                                                  exact Tf076CertPart09.ok23
                                                                ·
                                                                  exact Tf076CertPart09.ok24
                                                              ·
                                                                exact Tf076CertPart10.ok25
                                                            ·
                                                              exact Tf076CertPart10.ok26
                                                          ·
                                                            exact Tf076CertPart10.ok27
                                                      ·
                                                        exact Tf076CertPart10.ok28
                                                    ·
                                                      exact Tf076CertPart10.ok29
                                                  ·
                                                    exact Tf076CertPart11.ok30
                                                ·
                                                  exact Tf076CertPart11.ok31
                                              ·
                                                exact Tf076CertPart11.ok32
                                        ·
                                          exact Tf076CertPart11.ok33
                                      ·
                                        exact Tf076CertPart11.ok34
                                    ·
                                      exact Tf076CertPart11.ok35
                                  ·
                                    exact Tf076CertPart11.ok36
                                ·
                                  exact Tf076CertPart11.ok37
                              ·
                                exact Tf076CertPart11.ok38
                  ·
                    exact Tf076CertPart11.ok39
                ·
                  exact Tf076CertPart11.ok40
            ·
              exact Tf076CertPart11.ok41
        ·
          exact Tf076CertPart11.ok42

end Tf076CertRoot
