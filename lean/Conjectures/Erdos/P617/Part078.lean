import Mathlib
import Conjectures.Erdos.P617.Part077
/- Ported and split for v 4.36 from H0W4RD-dev/erdos-617-proof
609ef9b72d6d8bcdb7fa8d2207f61ee0ffe61cdf, Apache-2.0. See P617 for license. -/
namespace Bounty
namespace Packet617
namespace Cutset.Sage
open Bits
open scoped Classical
noncomputable section
namespace Setting
def tree11 : Tree 5 :=
  (.fork 4 0xc350
    (.fork 3 0x9eb10
      (.fork 4 0x61a8
        (.fork 0 0xc350
          (.fork 0 0x61a8
            (.fork 3 0x5b8d8
              (.fork 4 0x30d4
                (.fork 3 0x39fbc
                  (.fork 4 0x186a (.leaf 0) (.fork 0 0x30d4 (.fork 0 0x186a (.leaf 0) (.leaf 0)) (.leaf 0)))
                  (.leaf 0))
                (.fork 3 0x39fbc
                  (.fork 2 0x13fb
                    (.fork 4 0x493e
                      (.fork 0 0x30d4
                        (.fork 1 0x3a98
                          (.fork 3 0x2932e
                            (.fork 2 0x127b
                              (.fork 4 0x3d09
                                (.fork 0 0x186a (.fork 0 0xc35 (.leaf 0) (.leaf 0)) (.leaf 0))
                                (.fork 0 0x186a (.leaf 1) (.leaf 1)))
                              (.fork 4 0x3d09
                                (.fork 0 0x186a (.fork 0 0xc35 (.leaf 0) (.leaf 0)) (.leaf 0))
                                (.fork 0 0x186a
                                  (.fork 1 0x1d4c (.leaf 1) (.fork 3 0x20ce7 (.leaf 1) (.leaf 0)))
                                  (.fork 1 0x1d4c (.leaf 1) (.leaf 0)))))
                            (.fork 0 0x186a (.fork 0 0xc35 (.leaf 0) (.leaf 0)) (.leaf 0)))
                          (.fork 0 0x186a (.leaf 0) (.leaf 0)))
                        (.leaf 0))
                      (.fork 0 0x30d4
                        (.fork 1 0x3a98
                          (.fork 3 0x2932e
                            (.fork 0 0x186a (.leaf 1) (.leaf 1))
                            (.fork 2 0x127b
                              (.fork 4 0x5573
                                (.fork 0 0x186a (.fork 1 0x1d4c (.leaf 1) (.leaf 0)) (.fork 1 0x1d4c (.leaf 1) (.leaf 0)))
                                (.fork 0 0x186a (.leaf 1) (.leaf 1)))
                              (.fork 4 0x5573
                                (.fork 0 0x186a
                                  (.fork 3 0x31975 (.leaf 1) (.leaf 0))
                                  (.fork 3 0x31975 (.leaf 1) (.leaf 0)))
                                (.fork 0 0x186a (.leaf 1) (.leaf 1)))))
                          (.fork 3 0x2932e
                            (.fork 2 0x127b
                              (.fork 0 0x186a (.leaf 1) (.leaf 1))
                              (.fork 4 0x5573
                                (.fork 0 0x186a
                                  (.fork 1 0x57e4 (.leaf 1) (.leaf 0))
                                  (.fork 1 0x57e4 (.leaf 1) (.leaf 0)))
                                (.fork 0 0x186a (.leaf 1) (.leaf 1))))
                            (.fork 0 0x186a
                              (.leaf 0)
                              (.fork 2 0x127b
                                (.fork 4 0x5573 (.leaf 0) (.fork 1 0x57e4 (.leaf 1) (.leaf 0)))
                                (.leaf 0)))))
                        (.fork 4 0x5573
                          (.leaf 0)
                          (.fork 1 0x3a98 (.leaf 1) (.fork 3 0x2932e (.leaf 1) (.leaf 0))))))
                    (.fork 4 0x493e
                      (.fork 0 0x30d4
                        (.fork 0 0x186a
                          (.fork 1 0x3a98
                            (.fork 3 0x2932e
                              (.fork 1 0x1d4c
                                (.fork 0 0xc35
                                  (.leaf 0)
                                  (.fork 2 0x157b
                                    (.fork 4 0x3d09 (.leaf 0) (.fork 3 0x20ce7 (.leaf 1) (.leaf 0)))
                                    (.leaf 0)))
                                (.leaf 0))
                              (.leaf 0))
                            (.leaf 0))
                          (.leaf 0))
                        (.leaf 0))
                      (.fork 0 0x30d4
                        (.fork 1 0x3a98
                          (.fork 3 0x2932e
                            (.fork 2 0x157b
                              (.fork 0 0x186a (.leaf 1) (.leaf 1))
                              (.fork 4 0x5573
                                (.fork 0 0x186a
                                  (.fork 1 0x1d4c (.leaf 1) (.fork 3 0x20ce7 (.leaf 1) (.leaf 0)))
                                  (.fork 1 0x1d4c (.leaf 1) (.fork 3 0x20ce7 (.leaf 1) (.leaf 0))))
                                (.fork 0 0x186a (.leaf 1) (.leaf 1))))
                            (.fork 2 0x157b
                              (.fork 4 0x5573
                                (.fork 0 0x186a (.leaf 0) (.leaf 0))
                                (.fork 0 0x186a
                                  (.fork 1 0x1d4c (.leaf 1) (.leaf 0))
                                  (.fork 1 0x1d4c (.leaf 1) (.fork 3 0x31975 (.leaf 1) (.leaf 0)))))
                              (.fork 4 0x5573
                                (.fork 0 0x186a (.leaf 0) (.leaf 0))
                                (.fork 0 0x186a (.fork 1 0x1d4c (.leaf 1) (.leaf 0)) (.fork 1 0x1d4c (.leaf 1) (.leaf 0))))))
                          (.fork 3 0x2932e
                            (.fork 2 0x157b
                              (.fork 4 0x5573 (.fork 0 0x186a (.leaf 0) (.leaf 0)) (.fork 0 0x186a (.leaf 1) (.leaf 1)))
                              (.fork 4 0x5573
                                (.fork 0 0x186a (.leaf 0) (.leaf 0))
                                (.fork 0 0x186a
                                  (.fork 1 0x57e4 (.leaf 1) (.leaf 0))
                                  (.fork 3 0x20ce7 (.leaf 1) (.leaf 0)))))
                            (.fork 0 0x186a (.leaf 0) (.leaf 0))))
                        (.fork 3 0x2932e
                          (.fork 4 0x5573 (.leaf 0) (.fork 1 0x3a98 (.leaf 1) (.fork 2 0x157b (.leaf 1) (.leaf 0))))
                          (.leaf 0)))))
                  (.fork 0 0x30d4
                    (.fork 2 0x13fb
                      (.fork 4 0x493e
                        (.fork 0 0x186a (.leaf 0) (.leaf 0))
                        (.fork 1 0x3a98
                          (.fork 3 0x4ac4a
                            (.fork 2 0x127b
                              (.fork 4 0x5573
                                (.fork 0 0x186a (.leaf 0) (.leaf 0))
                                (.fork 0 0x186a (.fork 1 0x1d4c (.leaf 1) (.leaf 0)) (.fork 1 0x1d4c (.leaf 1) (.leaf 0))))
                              (.fork 0 0x186a (.leaf 0) (.leaf 0)))
                            (.fork 0 0x186a (.leaf 0) (.leaf 0)))
                          (.fork 0 0x186a (.leaf 0) (.leaf 0))))
                      (.fork 0 0x186a (.leaf 0) (.leaf 0)))
                    (.leaf 0))))
              (.fork 0 0x30d4 (.leaf 0) (.leaf 0)))
            (.leaf 0))
          (.leaf 0))
        (.fork 0 0xc350
          (.fork 3 0x5b8d8
            (.fork 4 0x927c
              (.fork 0 0x61a8
                (.fork 3 0x39fbc
                  (.fork 2 0x13fb
                    (.fork 0 0x30d4 (.fork 0 0x186a (.leaf 1) (.leaf 1)) (.leaf 1))
                    (.fork 4 0x7a12
                      (.fork 0 0x30d4
                        (.fork 1 0x3a98
                          (.fork 0 0x186a (.leaf 1) (.leaf 1))
                          (.fork 4 0x6ddd
                            (.fork 3 0x2932e
                              (.fork 0 0x186a (.leaf 1) (.leaf 1))
                              (.fork 0 0x186a (.leaf 0) (.fork 3 0x31975 (.leaf 1) (.leaf 0))))
                            (.leaf 1)))
                        (.fork 1 0x3a98
                          (.leaf 1)
                          (.fork 3 0x2932e (.leaf 1) (.fork 4 0x6ddd (.leaf 0) (.leaf 1)))))
                      (.fork 0 0x30d4 (.leaf 1) (.leaf 1))))
                  (.fork 2 0x13fb
                    (.fork 4 0x7a12
                      (.fork 0 0x30d4
                        (.fork 1 0x3a98
                          (.fork 3 0x4ac4a
                            (.fork 0 0x186a (.leaf 1) (.leaf 1))
                            (.fork 0 0x186a
                              (.leaf 0)
                              (.fork 1 0x1d4c (.fork 2 0x127b (.leaf 1) (.fork 4 0x6ddd (.leaf 0) (.leaf 1))) (.leaf 0))))
                          (.fork 3 0x4ac4a (.fork 2 0x127b (.fork 1 0x57e4 (.leaf 1) (.leaf 0)) (.leaf 0)) (.leaf 0)))
                        (.fork 1 0x3a98
                          (.fork 3 0x4ac4a (.leaf 1) (.fork 2 0x127b (.fork 4 0x6ddd (.leaf 0) (.leaf 1)) (.leaf 0)))
                          (.fork 3 0x4ac4a (.fork 2 0x127b (.fork 4 0x6ddd (.leaf 0) (.leaf 1)) (.leaf 0)) (.leaf 0))))
                      (.fork 0 0x30d4
                        (.fork 1 0x3a98 (.leaf 1) (.fork 3 0x4ac4a (.leaf 1) (.leaf 0)))
                        (.fork 1 0x3a98
                          (.leaf 1)
                          (.fork 3 0x4ac4a (.leaf 1) (.fork 2 0x127b (.leaf 1) (.leaf 0))))))
                    (.fork 4 0x7a12
                      (.fork 0 0x30d4
                        (.fork 1 0x3a98
                          (.fork 3 0x4ac4a
                            (.fork 2 0x157b
                              (.fork 4 0x6ddd (.fork 0 0x186a (.leaf 0) (.fork 1 0x1d4c (.leaf 1) (.leaf 0))) (.leaf 1))
                              (.fork 0 0x186a (.leaf 0) (.fork 4 0x6ddd (.leaf 0) (.fork 1 0x1d4c (.leaf 1) (.leaf 0)))))
                            (.leaf 0))
                          (.leaf 0))
                        (.fork 1 0x3a98
                          (.fork 3 0x4ac4a (.fork 4 0x6ddd (.leaf 0) (.fork 1 0x1d4c (.leaf 1) (.leaf 0))) (.leaf 0))
                          (.leaf 0)))
                      (.fork 0 0x30d4
                        (.fork 1 0x3a98
                          (.fork 3 0x4ac4a (.leaf 1) (.fork 2 0x157b (.leaf 1) (.leaf 0)))
                          (.fork 3 0x4ac4a (.fork 2 0x157b (.leaf 1) (.leaf 0)) (.leaf 0)))
                        (.fork 1 0x3a98
                          (.fork 3 0x4ac4a (.leaf 1) (.fork 4 0x8647 (.leaf 0) (.leaf 1)))
                          (.fork 3 0x4ac4a (.fork 4 0x8647 (.leaf 0) (.leaf 1)) (.leaf 0)))))))
                (.fork 4 0x7a12
                  (.leaf 0)
                  (.fork 3 0x39fbc
                    (.leaf 1)
                    (.fork 0 0x927c
                      (.fork 1 0x3a98 (.fork 3 0x4ac4a (.leaf 1) (.leaf 0)) (.leaf 0))
                      (.leaf 0)))))
              (.fork 0 0x61a8
                (.fork 4 0xaae6
                  (.fork 3 0x39fbc
                    (.fork 0 0x30d4 (.leaf 1) (.leaf 1))
                    (.fork 2 0x13fb
                      (.fork 0 0x30d4 (.leaf 1) (.leaf 1))
                      (.fork 0 0x30d4
                        (.fork 1 0x3a98 (.leaf 1) (.fork 3 0x4ac4a (.leaf 1) (.leaf 0)))
                        (.fork 1 0x3a98
                          (.leaf 1)
                          (.fork 3 0x4ac4a (.leaf 1) (.fork 2 0x157b (.leaf 1) (.leaf 0)))))))
                  (.leaf 1))
                (.fork 3 0x39fbc
                  (.leaf 1)
                  (.fork 2 0x13fb
                    (.leaf 1)
                    (.fork 4 0xaae6
                      (.fork 0 0x927c
                        (.fork 1 0x3a98 (.leaf 1) (.fork 3 0x4ac4a (.leaf 1) (.leaf 0)))
                        (.leaf 0))
                      (.leaf 1))))))
            (.fork 4 0x927c
              (.fork 0 0x61a8
                (.fork 3 0x7d1f4
                  (.fork 2 0x13fb
                    (.fork 4 0x7a12
                      (.fork 0 0x30d4 (.leaf 0) (.leaf 0))
                      (.fork 0 0x30d4
                        (.fork 1 0x3a98
                          (.fork 3 0x6c566 (.fork 2 0x127b (.leaf 1) (.leaf 0)) (.leaf 0))
                          (.leaf 0))
                        (.fork 1 0x3a98
                          (.fork 3 0x6c566 (.fork 4 0x8647 (.leaf 0) (.leaf 1)) (.leaf 0))
                          (.leaf 0))))
                    (.fork 0 0x30d4 (.leaf 0) (.leaf 0)))
                  (.fork 0 0x30d4 (.leaf 0) (.leaf 0)))
                (.leaf 0))
              (.fork 0 0x61a8
                (.fork 3 0x7d1f4
                  (.fork 2 0x13fb
                    (.fork 4 0xaae6
                      (.fork 0 0x30d4
                        (.fork 1 0x3a98 (.leaf 1) (.leaf 0))
                        (.fork 1 0x3a98 (.leaf 1) (.fork 3 0x6c566 (.leaf 1) (.leaf 0))))
                      (.leaf 1))
                    (.fork 0 0x30d4
                      (.leaf 0)
                      (.fork 1 0x3a98 (.fork 3 0x6c566 (.leaf 1) (.leaf 0)) (.leaf 0))))
                  (.fork 2 0x13fb
                    (.fork 0 0x30d4
                      (.leaf 0)
                      (.fork 4 0xaae6
                        (.leaf 0)
                        (.fork 1 0x3a98 (.fork 3 0x8de82 (.leaf 1) (.leaf 0)) (.leaf 0))))
                    (.leaf 0)))
                (.fork 3 0x7d1f4
                  (.fork 2 0x13fb
                    (.fork 4 0xaae6 (.fork 1 0x3a98 (.leaf 1) (.leaf 0)) (.leaf 1))
                    (.fork 4 0xaae6 (.leaf 0) (.fork 1 0x3a98 (.leaf 1) (.leaf 0))))
                  (.fork 2 0x13fb
                    (.fork 4 0xaae6
                      (.leaf 0)
                      (.fork 0 0x927c
                        (.fork 1 0x3a98 (.fork 3 0x8de82 (.leaf 1) (.leaf 0)) (.leaf 0))
                        (.leaf 0)))
                    (.leaf 0))))))
          (.fork 3 0x5b8d8
            (.fork 4 0x927c (.leaf 0) (.fork 4 0xaae6 (.leaf 0) (.leaf 1)))
            (.leaf 0))))
      (.fork 0 0xc350 (.fork 0 0x61a8 (.leaf 0) (.leaf 0)) (.leaf 0)))
    (.fork 3 0x9eb10
      (.fork 4 0x124f8
        (.fork 0 0xc350
          (.fork 4 0xf424
            (.fork 3 0x5b8d8
              (.fork 0 0x61a8 (.leaf 1) (.leaf 1))
              (.fork 0 0x61a8
                (.fork 3 0x7d1f4 (.leaf 1) (.fork 2 0x13fb (.fork 1 0x3a98 (.leaf 1) (.leaf 0)) (.leaf 0)))
                (.fork 3 0x7d1f4
                  (.leaf 1)
                  (.fork 2 0x13fb
                    (.fork 4 0xdbba (.fork 1 0x3a98 (.leaf 1) (.leaf 0)) (.leaf 1))
                    (.fork 1 0x3a98 (.fork 3 0x8de82 (.leaf 1) (.leaf 0)) (.leaf 0))))))
            (.leaf 1))
          (.fork 3 0x5b8d8
            (.fork 3 0x39fbc (.leaf 1) (.leaf 1))
            (.fork 3 0x7d1f4
              (.leaf 1)
              (.fork 4 0xf424
                (.fork 0 0x124f8
                  (.fork 2 0x13fb
                    (.fork 4 0xdbba (.fork 1 0x3a98 (.leaf 1) (.leaf 0)) (.leaf 1))
                    (.fork 4 0xdbba (.leaf 0) (.fork 1 0x3a98 (.leaf 1) (.leaf 0))))
                  (.fork 2 0x13fb (.fork 4 0xdbba (.leaf 0) (.leaf 1)) (.leaf 0)))
                (.leaf 1)))))
        (.fork 0 0xc350
          (.leaf 1)
          (.fork 4 0x155cc
            (.fork 0 0x124f8
              (.leaf 1)
              (.fork 3 0x5b8d8
                (.fork 3 0x39fbc (.leaf 1) (.fork 4 0x13d62 (.leaf 1) (.leaf 1)))
                (.fork 4 0x13d62
                  (.fork 0 0x155cc
                    (.leaf 1)
                    (.fork 3 0x7d1f4
                      (.fork 4 0x1312d (.leaf 1) (.leaf 1))
                      (.fork 1 0x3a98 (.fork 4 0x1312d (.fork 2 0x13fb (.leaf 1) (.leaf 1)) (.leaf 1)) (.leaf 1))))
                  (.leaf 1))))
            (.leaf 1))))
      (.fork 4 0x124f8
        (.fork 0 0xc350
          (.fork 3 0xe1d48
            (.fork 0 0x61a8
              (.leaf 0)
              (.fork 4 0xf424
                (.fork 3 0xc042c
                  (.fork 2 0x13fb
                    (.fork 4 0xdbba (.leaf 0) (.fork 1 0x3a98 (.leaf 1) (.leaf 0)))
                    (.leaf 0))
                  (.leaf 0))
                (.fork 3 0xc042c
                  (.fork 2 0x13fb (.leaf 1) (.fork 1 0x3a98 (.leaf 1) (.leaf 0)))
                  (.fork 2 0x13fb (.fork 1 0x3a98 (.leaf 1) (.leaf 0)) (.leaf 0)))))
            (.leaf 0))
          (.fork 3 0xe1d48
            (.fork 4 0xf424
              (.fork 0 0x124f8
                (.fork 3 0xc042c
                  (.fork 2 0x13fb
                    (.fork 4 0xdbba (.leaf 0) (.fork 1 0x3a98 (.leaf 1) (.leaf 0)))
                    (.leaf 0))
                  (.leaf 0))
                (.leaf 0))
              (.fork 0 0x124f8
                (.fork 3 0xc042c
                  (.fork 2 0x13fb
                    (.leaf 1)
                    (.fork 1 0x3a98
                      (.leaf 1)
                      (.fork 4 0x10c8e (.leaf 0) (.fork 3 0xaf79e (.leaf 1) (.leaf 0)))))
                  (.fork 2 0x13fb
                    (.fork 1 0x3a98
                      (.leaf 1)
                      (.fork 4 0x10c8e (.leaf 0) (.fork 3 0xd10ba (.leaf 1) (.leaf 0))))
                    (.leaf 0)))
                (.fork 3 0xc042c
                  (.fork 2 0x13fb
                    (.leaf 1)
                    (.fork 1 0x3a98
                      (.leaf 1)
                      (.fork 4 0x10c8e
                        (.leaf 0)
                        (.fork 3 0xaf79e (.leaf 1) (.fork 2 0x157b (.leaf 1) (.leaf 0))))))
                  (.fork 2 0x13fb
                    (.fork 1 0x3a98
                      (.leaf 1)
                      (.fork 4 0x10c8e (.leaf 0) (.fork 4 0x118c3 (.leaf 0) (.leaf 1))))
                    (.fork 4 0x10c8e
                      (.leaf 0)
                      (.fork 1 0x3a98 (.fork 3 0xd10ba (.leaf 1) (.leaf 0)) (.leaf 0)))))))
            (.fork 4 0xf424
              (.leaf 0)
              (.fork 3 0x103664
                (.fork 2 0x13fb
                  (.fork 4 0x10c8e (.leaf 0) (.fork 1 0x3a98 (.leaf 1) (.leaf 0)))
                  (.leaf 0))
                (.leaf 0)))))
        (.fork 0 0xc350
          (.fork 3 0xe1d48
            (.fork 4 0x155cc
              (.fork 0 0x61a8
                (.leaf 0)
                (.fork 3 0xc042c (.leaf 1) (.fork 2 0x13fb (.leaf 1) (.leaf 0))))
              (.leaf 1))
            (.leaf 0))
          (.fork 3 0xe1d48
            (.fork 4 0x155cc
              (.fork 4 0x13d62
                (.fork 0 0x124f8
                  (.fork 3 0xc042c (.leaf 1) (.fork 2 0x13fb (.leaf 1) (.fork 1 0x3a98 (.leaf 1) (.leaf 0))))
                  (.fork 3 0xc042c
                    (.fork 4 0x1312d (.leaf 1) (.leaf 1))
                    (.fork 2 0x13fb
                      (.leaf 1)
                      (.fork 1 0x3a98 (.leaf 1) (.fork 3 0xd10ba (.leaf 1) (.leaf 0))))))
                (.leaf 1))
              (.leaf 1))
            (.fork 4 0x155cc
              (.fork 0 0x124f8
                (.fork 3 0x103664 (.fork 2 0x13fb (.fork 1 0x3a98 (.leaf 1) (.leaf 0)) (.leaf 0)) (.leaf 0))
                (.fork 3 0x103664
                  (.fork 2 0x13fb
                    (.fork 4 0x13d62
                      (.fork 1 0x3a98 (.leaf 1) (.fork 3 0xf29d6 (.leaf 1) (.leaf 0)))
                      (.leaf 1))
                    (.fork 4 0x13d62 (.leaf 0) (.fork 1 0x3a98 (.leaf 1) (.leaf 0))))
                  (.fork 2 0x13fb
                    (.fork 1 0x3a98 (.fork 3 0x1142f2 (.leaf 1) (.leaf 0)) (.leaf 0))
                    (.leaf 0))))
              (.fork 2 0x13fb (.leaf 1) (.leaf 0))))))))

lemma checked11 : tree11.run check1 ![(0,0x186a0),(0,0x7530),(0x10fb,0x16fb),(0x186a0,0x124f80),(0,0x186a0)] = true := by decide +kernel

def tree12 : Tree 5 :=
  (Bits.readTree 2 0x20249f0a000100c3505)

lemma checked12 : tree12.run (fun B _ => berry10 B) ![(0,0x186a0),(0,0x7530),(0x10fb,0x16fb),(0x124f80,0x124f80),(0,0x186a0)] = true := by decide +kernel

theorem good1 : Good field1 := by
  refine ⟨by norm_num [field1],by norm_num [field1],by norm_num [field1],by norm_num [field1],
    by norm_num [field1],by norm_num [field1],?_⟩
  intro d h E s x ld ud nh uh ns us nx ux
  obtain ⟨t,⟨nt,ut⟩,ht⟩ := affine_unit (u:=0) (v:=1-s) (y:=x) ⟨nx,ux⟩
  rw [show x=t*(1-s) by linarith only [ht]]
  norm_num [field1] at ld ud nh uh
  constructor
  · intro e ue
    rcases e with rfl|e
    · have ok : Inside 0x186a0 ![(0,0x186a0),(0,0x7530),(0x10fb,0x16fb),(0,0),(0,0x186a0)] ![t,h,d,0,s] := by
        intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
      simpa using Tree.good (P:=fun u => yes field1 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
        sound1 _ ok checked10
    have ok : Inside 0x186a0 ![(0,0x186a0),(0,0x7530),(0x10fb,0x16fb),(0x186a0,0x124f80),(0,0x186a0)] ![t,h,d,E,s] := by
      intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us,e,ue]
    simpa using Tree.good (P:=fun u => yes field1 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
      sound1 _ ok checked11
  have ok : Inside 0x186a0 ![(0,0x186a0),(0,0x7530),(0x10fb,0x16fb),(0x124f80,0x124f80),(0,0x186a0)] ![t,h,d,12,s] := by
    intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
  simpa using Tree.good (P:=fun u => 0 ≤ poly field1 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
    (f:=fun B _ => berry10 B) (fun u B _ h => berry10_ok u B h) _ ok checked12


def berry20 (B : Block 5) : Bool :=
  let b := 167
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 15 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 15
  let a4 := a3.minus a1
  let a5 := a4.times a4
  let a6 := IntWord.const 79
  let a7 := a6.times a1
  let a8 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a9 := a7.times a8
  let a10 := IntWord.const 47
  let a11 := a10.times a1
  let a12 := IntWord.aff b 75 (B 1).1 (B 1).2
  let a13 := a11.times a12
  let a14 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a15 := a13.times a14
  let a16 := a9.times (IntWord.const 0xc350)
  let a17 := a16.bump b 75
  let a18 := a17.bump b 5
  let a19 := a15.bump b 1
  let a20 := a18.plus a19
  let a21 := a7.times a1
  let a22 := IntWord.const 17
  let a23 := a22.times (IntWord.const 0x2710)
  let a24 := a23.bump b 75
  let a25 := a24.plus a12
  let a26 := a21.times a25
  let a27 := a26.times a14
  let a28 := a20.times (IntWord.const 0x30d40)
  let a29 := a28.bump b 15
  let a30 := a27.bump b 1
  let a31 := a29.plus a30
  let a32 := IntWord.const 21
  let a33 := a2.bump b 1
  let a34 := a33.minus a8
  let a35 := a32.times a34
  let a36 := IntWord.aff b 150 (B 0).1 (B 0).2
  let a37 := a36.times a34
  let a38 := a35.times a37
  let a39 := a38.times a37
  let a40 := a31.times (IntWord.const 0x7d0)
  let a41 := a40.bump b 150
  let a42 := a41.bump b 150
  let a43 := a42.bump b 1
  let a44 := a43.bump b 1
  let a45 := a39.bump b 75
  let a46 := a45.bump b 15
  let a47 := a46.bump b 15
  let a48 := a47.bump b 5
  let a49 := a44.plus a48
  let a50 := IntWord.const 0x2871
  let a51 := a50.times (IntWord.const 500)
  let a52 := a51.bump b 15
  let a53 := a7.plus a52
  let a54 := IntWord.const 0x5ab
  let a55 := IntWord.const 1
  let a56 := a55.times (IntWord.const 0xc350)
  let a57 := a56.bump b 1
  let a58 := a8.minus a57
  let a59 := a54.times a58
  let a60 := a53.times (IntWord.const 10)
  let a61 := a60.bump b 1
  let a62 := a59.bump b 15
  let a63 := a61.plus a62
  let a64 := IntWord.const 763
  let a65 := a58.times a58
  let a66 := a65.times a58
  let a67 := a64.times a66
  let a68 := a63.times (IntWord.const 0x1dcd6500)
  let a69 := a68.bump b 1
  let a70 := a69.bump b 1
  let a71 := a67.bump b 15
  let a72 := a70.plus a71
  let a73 := a37.times a72
  let a74 := a49.times (IntWord.const 25)
  let a75 := a74.bump b 1
  let a76 := a73.bump b 150
  let a77 := a76.bump b 75
  let a78 := a77.bump b 15
  let a79 := a78.bump b 5
  let a80 := a75.minus a79
  let a81 := a5.times a80
  let a82 := IntWord.const 17
  let a83 := a82.times a4
  let a84 := a83.times a1
  let a85 := a84.times a1
  let a86 := a14.times a14
  let a87 := a14.times (IntWord.const 0x186a0)
  let a88 := a87.bump b 5
  let a89 := a86.minus a88
  let a90 := a85.times a89
  let a91 := a81.bump b 5
  let a92 := a90.times (IntWord.const 0x5d21dba00)
  let a93 := a92.bump b 150
  let a94 := a93.bump b 150
  let a95 := a94.bump b 75
  let a96 := a95.bump b 15
  let a97 := a96.bump b 1
  let a98 := a97.bump b 1
  let a99 := a98.bump b 1
  let a100 := a99.bump b 1
  let a101 := a91.plus a100
  let a102 := a1.times a14
  let a103 := a4.times (IntWord.const 0x186a0)
  let a104 := a103.bump b 5
  let a105 := a104.minus a102
  let a106 := a105.times a105
  let a107 := a37.times a106
  let a108 := a107.times (IntWord.const 0x4c4b40)
  let a109 := a108.bump b 150
  let a110 := a109.bump b 75
  let a111 := a110.bump b 15
  let a112 := a111.bump b 15
  let a113 := a112.bump b 1
  let a114 := a113.bump b 1
  let a115 := a114.bump b 1
  let a116 := a101.minus a115
  IntWord.pass b 450 a116

lemma berry20_ok : Proves 5 0x186a0 berry20 (fun u => 0 ≤ (1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+10.5*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.51765+1.451*(u 4-0.5)+15.26*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![150,75,15,5,1]
  let b := 167
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := p4.mul p4
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p7 := p6.mul p1
  have p8 := hr 4
  have p9 := p7.mul p8
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p11 := p10.mul p1
  have p12 := hr 1
  have p13 := p11.mul p12
  have p14 := hr 3
  have p15 := p13.mul p14
  have p16 := p9.scale 0xc350
  have p17 := p16.lift 1
  have p18 := p17.lift 3
  have p19 := p15.lift 4
  have p20 := p18.add p19 (by decide +kernel)
  have p21 := p7.mul p1
  have p22 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p23 := p22.scale 0x2710
  have p24 := p23.lift 1
  have p25 := p24.add p12 (by decide +kernel)
  have p26 := p21.mul p25
  have p27 := p26.mul p14
  have p28 := p20.scale 0x30d40
  have p29 := p28.lift 2
  have p30 := p27.lift 4
  have p31 := p29.add p30 (by decide +kernel)
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) 21 2 10.5 (by norm_num)
  have p33 := p2.lift 4
  have p34 := p33.sub p8 (by decide +kernel)
  have p35 := p32.mul p34
  have p36 := hr 0
  have p37 := p36.mul p34
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p31.scale 0x7d0
  have p41 := p40.lift 0
  have p42 := p41.lift 0
  have p43 := p42.lift 4
  have p44 := p43.lift 4
  have p45 := p39.lift 1
  have p46 := p45.lift 2
  have p47 := p46.lift 2
  have p48 := p47.lift 3
  have p49 := p44.add p48 (by decide +kernel)
  have p50 := QR.atom (x:=t) (s:=s) (b:=b) 0x2871 0x4e20 0.51765 (by norm_num)
  have p51 := p50.scale 500
  have p52 := p51.lift 2
  have p53 := p7.add p52 (by decide +kernel)
  have p54 := QR.atom (x:=t) (s:=s) (b:=b) 0x5ab 1000 1.451 (by norm_num)
  have p55 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p56 := p55.scale 0xc350
  have p57 := p56.lift 4
  have p58 := p8.sub p57 (by decide +kernel)
  have p59 := p54.mul p58
  have p60 := p53.scale 10
  have p61 := p60.lift 4
  have p62 := p59.lift 2
  have p63 := p61.add p62 (by decide +kernel)
  have p64 := QR.atom (x:=t) (s:=s) (b:=b) 763 50 15.26 (by norm_num)
  have p65 := p58.mul p58
  have p66 := p65.mul p58
  have p67 := p64.mul p66
  have p68 := p63.scale 0x1dcd6500
  have p69 := p68.lift 4
  have p70 := p69.lift 4
  have p71 := p67.lift 2
  have p72 := p70.add p71 (by decide +kernel)
  have p73 := p37.mul p72
  have p74 := p49.scale 25
  have p75 := p74.lift 4
  have p76 := p73.lift 0
  have p77 := p76.lift 1
  have p78 := p77.lift 2
  have p79 := p78.lift 3
  have p80 := p75.sub p79 (by decide +kernel)
  have p81 := p5.mul p80
  have p82 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p83 := p82.mul p4
  have p84 := p83.mul p1
  have p85 := p84.mul p1
  have p86 := p14.mul p14
  have p87 := p14.scale 0x186a0
  have p88 := p87.lift 3
  have p89 := p86.sub p88 (by decide +kernel)
  have p90 := p85.mul p89
  have p91 := p81.lift 3
  have p92 := p90.scale 0x5d21dba00
  have p93 := p92.lift 0
  have p94 := p93.lift 0
  have p95 := p94.lift 1
  have p96 := p95.lift 2
  have p97 := p96.lift 4
  have p98 := p97.lift 4
  have p99 := p98.lift 4
  have p100 := p99.lift 4
  have p101 := p91.add p100 (by decide +kernel)
  have p102 := p1.mul p14
  have p103 := p4.scale 0x186a0
  have p104 := p103.lift 3
  have p105 := p104.sub p102 (by decide +kernel)
  have p106 := p105.mul p105
  have p107 := p37.mul p106
  have p108 := p107.scale 0x4c4b40
  have p109 := p108.lift 0
  have p110 := p109.lift 1
  have p111 := p110.lift 2
  have p112 := p111.lift 2
  have p113 := p112.lift 4
  have p114 := p113.lift 4
  have p115 := p114.lift 4
  have p116 := p101.sub p115 (by decide +kernel)
  refine p116.yes (m:=450) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=150) rfl ?_
  refine Grid.next (n:=75) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def berry21 (B : Block 5) : Bool :=
  let b := 89
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 4 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 4
  let a4 := a3.minus a1
  let a5 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a6 := IntWord.aff b 2 (B 3).1 (B 3).2
  let a7 := a2.bump b 2
  let a8 := a7.plus a6
  let a9 := a1.times a8
  let a10 := a5.times (IntWord.const 0x186a0)
  let a11 := a10.bump b 4
  let a12 := a11.bump b 2
  let a13 := a9.bump b 1
  let a14 := a12.minus a13
  let a15 := a4.times a14
  let a16 := IntWord.aff b 12 (B 1).1 (B 1).2
  let a17 := a1.times a16
  let a18 := a15.bump b 12
  let a19 := a17.times (IntWord.const 0x186a0)
  let a20 := a19.bump b 4
  let a21 := a20.bump b 2
  let a22 := a21.bump b 1
  let a23 := a18.minus a22
  let a24 := IntWord.const 2
  let a25 := a24.times a1
  let a26 := a3.minus a25
  let a27 := a1.times a26
  let a28 := a27.times a16
  let a29 := a28.times a8
  let a30 := a23.times (IntWord.const 0x186a0)
  let a31 := a29.bump b 1
  let a32 := a30.minus a31
  IntWord.pass b 24 a32

lemma berry21_ok : Proves 5 0x186a0 berry21 (fun u => 0 ≤ (1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![24,12,4,2,1]
  let b := 89
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := hr 4
  have p6 := hr 3
  have p7 := p2.lift 3
  have p8 := p7.add p6 (by decide +kernel)
  have p9 := p1.mul p8
  have p10 := p5.scale 0x186a0
  have p11 := p10.lift 2
  have p12 := p11.lift 3
  have p13 := p9.lift 4
  have p14 := p12.sub p13 (by decide +kernel)
  have p15 := p4.mul p14
  have p16 := hr 1
  have p17 := p1.mul p16
  have p18 := p15.lift 1
  have p19 := p17.scale 0x186a0
  have p20 := p19.lift 2
  have p21 := p20.lift 3
  have p22 := p21.lift 4
  have p23 := p18.sub p22 (by decide +kernel)
  have p24 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p25 := p24.mul p1
  have p26 := p3.sub p25 (by decide +kernel)
  have p27 := p1.mul p26
  have p28 := p27.mul p16
  have p29 := p28.mul p8
  have p30 := p23.scale 0x186a0
  have p31 := p29.lift 4
  have p32 := p30.sub p31 (by decide +kernel)
  refine p32.yes (m:=24) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=24) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def berry22 (B : Block 5) : Bool :=
  let b := 237
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.aff b 20 (B 2).1 (B 2).2
  let a3 := a1.times a2
  let a4 := a0.times (IntWord.const 0x186a0)
  let a5 := a4.bump b 20
  let a6 := a5.minus a3
  let a7 := a5.minus a2
  let a8 := a6.times a7
  let a9 := IntWord.const 67
  let a10 := IntWord.const 39
  let a11 := IntWord.aff b 140 (B 1).1 (B 1).2
  let a12 := a10.times a11
  let a13 := a9.times (IntWord.const 0x7d00)
  let a14 := a13.bump b 140
  let a15 := a14.minus a12
  let a16 := a2.times a15
  let a17 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a18 := a16.times a17
  let a19 := a8.times (IntWord.const 0x3d0900)
  let a20 := a19.bump b 140
  let a21 := a20.bump b 5
  let a22 := a18.bump b 20
  let a23 := a21.plus a22
  let a24 := a7.times a7
  let a25 := IntWord.const 79
  let a26 := a25.times a2
  let a27 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a28 := a26.times a27
  let a29 := IntWord.const 47
  let a30 := a29.times a2
  let a31 := a30.times a11
  let a32 := a31.times a17
  let a33 := a28.times (IntWord.const 0xc350)
  let a34 := a33.bump b 140
  let a35 := a34.bump b 5
  let a36 := a32.bump b 1
  let a37 := a35.plus a36
  let a38 := a26.times a2
  let a39 := IntWord.const 17
  let a40 := a39.times (IntWord.const 0x2710)
  let a41 := a40.bump b 140
  let a42 := a41.plus a11
  let a43 := a38.times a42
  let a44 := a43.times a17
  let a45 := a37.times (IntWord.const 0x30d40)
  let a46 := a45.bump b 20
  let a47 := a44.bump b 1
  let a48 := a46.plus a47
  let a49 := IntWord.const 21
  let a50 := a4.bump b 1
  let a51 := a50.minus a27
  let a52 := a49.times a51
  let a53 := IntWord.aff b 420 (B 0).1 (B 0).2
  let a54 := a53.times a51
  let a55 := a52.times a54
  let a56 := a55.times a54
  let a57 := a48.times (IntWord.const 0x7d0)
  let a58 := a57.bump b 420
  let a59 := a58.bump b 420
  let a60 := a59.bump b 1
  let a61 := a60.bump b 1
  let a62 := a56.bump b 140
  let a63 := a62.bump b 20
  let a64 := a63.bump b 20
  let a65 := a64.bump b 5
  let a66 := a61.plus a65
  let a67 := IntWord.const 0x2871
  let a68 := a67.times (IntWord.const 500)
  let a69 := a68.bump b 20
  let a70 := a26.plus a69
  let a71 := IntWord.const 0x5ab
  let a72 := IntWord.const 1
  let a73 := a72.times (IntWord.const 0xc350)
  let a74 := a73.bump b 1
  let a75 := a27.minus a74
  let a76 := a71.times a75
  let a77 := a70.times (IntWord.const 10)
  let a78 := a77.bump b 1
  let a79 := a76.bump b 20
  let a80 := a78.plus a79
  let a81 := IntWord.const 763
  let a82 := a75.times a75
  let a83 := a82.times a75
  let a84 := a81.times a83
  let a85 := a80.times (IntWord.const 0x1dcd6500)
  let a86 := a85.bump b 1
  let a87 := a86.bump b 1
  let a88 := a84.bump b 20
  let a89 := a87.plus a88
  let a90 := a54.times a89
  let a91 := a66.times (IntWord.const 25)
  let a92 := a91.bump b 1
  let a93 := a90.bump b 420
  let a94 := a93.bump b 140
  let a95 := a94.bump b 20
  let a96 := a95.bump b 5
  let a97 := a92.minus a96
  let a98 := a24.times a97
  let a99 := IntWord.const 17
  let a100 := a99.times a7
  let a101 := a100.times a2
  let a102 := a101.times a2
  let a103 := a17.times a17
  let a104 := a17.times (IntWord.const 0x186a0)
  let a105 := a104.bump b 5
  let a106 := a103.minus a105
  let a107 := a102.times a106
  let a108 := a98.bump b 5
  let a109 := a107.times (IntWord.const 0x5d21dba00)
  let a110 := a109.bump b 420
  let a111 := a110.bump b 420
  let a112 := a111.bump b 140
  let a113 := a112.bump b 20
  let a114 := a113.bump b 1
  let a115 := a114.bump b 1
  let a116 := a115.bump b 1
  let a117 := a116.bump b 1
  let a118 := a108.plus a117
  let a119 := a2.times a17
  let a120 := a7.times (IntWord.const 0x186a0)
  let a121 := a120.bump b 5
  let a122 := a121.minus a119
  let a123 := a122.times a122
  let a124 := a54.times a123
  let a125 := a124.times (IntWord.const 0x4c4b40)
  let a126 := a125.bump b 420
  let a127 := a126.bump b 140
  let a128 := a127.bump b 20
  let a129 := a128.bump b 20
  let a130 := a129.bump b 1
  let a131 := a130.bump b 1
  let a132 := a131.bump b 1
  let a133 := a118.minus a132
  let a134 := a23.times a133
  let a135 := a10.times a6
  let a136 := a4.bump b 5
  let a137 := a136.plus a17
  let a138 := a2.times a137
  let a139 := a27.times (IntWord.const 0x186a0)
  let a140 := a139.bump b 20
  let a141 := a140.bump b 5
  let a142 := a138.bump b 1
  let a143 := a141.minus a142
  let a144 := a7.times a143
  let a145 := a2.times a11
  let a146 := a144.bump b 140
  let a147 := a145.times (IntWord.const 0x186a0)
  let a148 := a147.bump b 20
  let a149 := a148.bump b 5
  let a150 := a149.bump b 1
  let a151 := a146.minus a150
  let a152 := a2.times a6
  let a153 := a152.times a11
  let a154 := a153.times a137
  let a155 := a151.times (IntWord.const 0x186a0)
  let a156 := a154.bump b 1
  let a157 := a155.minus a156
  let a158 := a135.times a157
  let a159 := a158.times a157
  let a160 := a159.times (IntWord.const 0x4c4b40)
  let a161 := a160.bump b 420
  let a162 := a161.bump b 420
  let a163 := a162.bump b 20
  let a164 := a163.bump b 5
  let a165 := a164.bump b 1
  let a166 := a165.bump b 1
  let a167 := a134.plus a166
  IntWord.pass b 0x4ec a167

lemma berry22_ok : Proves 5 0x186a0 berry22 (fun u => 0 ≤ ((1-2*u 2)*(1-u 2)+u 2*(0.536-0.975*u 1)*u 3)*((1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+10.5*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.51765+1.451*(u 4-0.5)+15.26*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3)))+0.975*(1-2*u 2)*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![420,140,20,5,1]
  let b := 237
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := hr 2
  have p3 := p1.mul p2
  have p4 := p0.scale 0x186a0
  have p5 := p4.lift 2
  have p6 := p5.sub p3 (by decide +kernel)
  have p7 := p5.sub p2 (by decide +kernel)
  have p8 := p6.mul p7
  have p9 := QR.atom (x:=t) (s:=s) (b:=b) 67 125 0.536 (by norm_num)
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 39 40 0.975 (by norm_num)
  have p11 := hr 1
  have p12 := p10.mul p11
  have p13 := p9.scale 0x7d00
  have p14 := p13.lift 1
  have p15 := p14.sub p12 (by decide +kernel)
  have p16 := p2.mul p15
  have p17 := hr 3
  have p18 := p16.mul p17
  have p19 := p8.scale 0x3d0900
  have p20 := p19.lift 1
  have p21 := p20.lift 3
  have p22 := p18.lift 2
  have p23 := p21.add p22 (by decide +kernel)
  have p24 := p7.mul p7
  have p25 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p26 := p25.mul p2
  have p27 := hr 4
  have p28 := p26.mul p27
  have p29 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p30 := p29.mul p2
  have p31 := p30.mul p11
  have p32 := p31.mul p17
  have p33 := p28.scale 0xc350
  have p34 := p33.lift 1
  have p35 := p34.lift 3
  have p36 := p32.lift 4
  have p37 := p35.add p36 (by decide +kernel)
  have p38 := p26.mul p2
  have p39 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p40 := p39.scale 0x2710
  have p41 := p40.lift 1
  have p42 := p41.add p11 (by decide +kernel)
  have p43 := p38.mul p42
  have p44 := p43.mul p17
  have p45 := p37.scale 0x30d40
  have p46 := p45.lift 2
  have p47 := p44.lift 4
  have p48 := p46.add p47 (by decide +kernel)
  have p49 := QR.atom (x:=t) (s:=s) (b:=b) 21 2 10.5 (by norm_num)
  have p50 := p4.lift 4
  have p51 := p50.sub p27 (by decide +kernel)
  have p52 := p49.mul p51
  have p53 := hr 0
  have p54 := p53.mul p51
  have p55 := p52.mul p54
  have p56 := p55.mul p54
  have p57 := p48.scale 0x7d0
  have p58 := p57.lift 0
  have p59 := p58.lift 0
  have p60 := p59.lift 4
  have p61 := p60.lift 4
  have p62 := p56.lift 1
  have p63 := p62.lift 2
  have p64 := p63.lift 2
  have p65 := p64.lift 3
  have p66 := p61.add p65 (by decide +kernel)
  have p67 := QR.atom (x:=t) (s:=s) (b:=b) 0x2871 0x4e20 0.51765 (by norm_num)
  have p68 := p67.scale 500
  have p69 := p68.lift 2
  have p70 := p26.add p69 (by decide +kernel)
  have p71 := QR.atom (x:=t) (s:=s) (b:=b) 0x5ab 1000 1.451 (by norm_num)
  have p72 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p73 := p72.scale 0xc350
  have p74 := p73.lift 4
  have p75 := p27.sub p74 (by decide +kernel)
  have p76 := p71.mul p75
  have p77 := p70.scale 10
  have p78 := p77.lift 4
  have p79 := p76.lift 2
  have p80 := p78.add p79 (by decide +kernel)
  have p81 := QR.atom (x:=t) (s:=s) (b:=b) 763 50 15.26 (by norm_num)
  have p82 := p75.mul p75
  have p83 := p82.mul p75
  have p84 := p81.mul p83
  have p85 := p80.scale 0x1dcd6500
  have p86 := p85.lift 4
  have p87 := p86.lift 4
  have p88 := p84.lift 2
  have p89 := p87.add p88 (by decide +kernel)
  have p90 := p54.mul p89
  have p91 := p66.scale 25
  have p92 := p91.lift 4
  have p93 := p90.lift 0
  have p94 := p93.lift 1
  have p95 := p94.lift 2
  have p96 := p95.lift 3
  have p97 := p92.sub p96 (by decide +kernel)
  have p98 := p24.mul p97
  have p99 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p100 := p99.mul p7
  have p101 := p100.mul p2
  have p102 := p101.mul p2
  have p103 := p17.mul p17
  have p104 := p17.scale 0x186a0
  have p105 := p104.lift 3
  have p106 := p103.sub p105 (by decide +kernel)
  have p107 := p102.mul p106
  have p108 := p98.lift 3
  have p109 := p107.scale 0x5d21dba00
  have p110 := p109.lift 0
  have p111 := p110.lift 0
  have p112 := p111.lift 1
  have p113 := p112.lift 2
  have p114 := p113.lift 4
  have p115 := p114.lift 4
  have p116 := p115.lift 4
  have p117 := p116.lift 4
  have p118 := p108.add p117 (by decide +kernel)
  have p119 := p2.mul p17
  have p120 := p7.scale 0x186a0
  have p121 := p120.lift 3
  have p122 := p121.sub p119 (by decide +kernel)
  have p123 := p122.mul p122
  have p124 := p54.mul p123
  have p125 := p124.scale 0x4c4b40
  have p126 := p125.lift 0
  have p127 := p126.lift 1
  have p128 := p127.lift 2
  have p129 := p128.lift 2
  have p130 := p129.lift 4
  have p131 := p130.lift 4
  have p132 := p131.lift 4
  have p133 := p118.sub p132 (by decide +kernel)
  have p134 := p23.mul p133
  have p135 := p10.mul p6
  have p136 := p4.lift 3
  have p137 := p136.add p17 (by decide +kernel)
  have p138 := p2.mul p137
  have p139 := p27.scale 0x186a0
  have p140 := p139.lift 2
  have p141 := p140.lift 3
  have p142 := p138.lift 4
  have p143 := p141.sub p142 (by decide +kernel)
  have p144 := p7.mul p143
  have p145 := p2.mul p11
  have p146 := p144.lift 1
  have p147 := p145.scale 0x186a0
  have p148 := p147.lift 2
  have p149 := p148.lift 3
  have p150 := p149.lift 4
  have p151 := p146.sub p150 (by decide +kernel)
  have p152 := p2.mul p6
  have p153 := p152.mul p11
  have p154 := p153.mul p137
  have p155 := p151.scale 0x186a0
  have p156 := p154.lift 4
  have p157 := p155.sub p156 (by decide +kernel)
  have p158 := p135.mul p157
  have p159 := p158.mul p157
  have p160 := p159.scale 0x4c4b40
  have p161 := p160.lift 0
  have p162 := p161.lift 0
  have p163 := p162.lift 2
  have p164 := p163.lift 3
  have p165 := p164.lift 4
  have p166 := p165.lift 4
  have p167 := p134.add p166 (by decide +kernel)
  refine p167.yes (m:=0x4ec) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=420) rfl ?_
  refine Grid.next (n:=140) rfl ?_
  refine Grid.next (n:=20) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def check2 (B : Block 5) (n : ℕ) :=
  if n=0 then berry20 B else berry21 B && berry22 B

lemma sound2 (u : Fin 5 → ℝ) (B : Block 5) (n : ℕ) (h : Inside 0x186a0 B u)
    (ok : check2 B n = true) : yes field2 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)) := by
  unfold check2 at ok
  split at ok
  · exact Or.inl (berry20_ok u B h ok)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  exact Or.inr ⟨berry21_ok u B h a,berry22_ok u B h b⟩

def tree20 : Tree 5 :=
  (Bits.readTree 14 0x108420000a00c3502006c0186a0200ce0249f0b08420000a0061a8308420000a00493e308000280124f8801b0009849c00014028de8a0000a0030d4201f400f424a02560061a8202b80124f8a037c00c350203de0186a0308420000a003d083000050014103006700249f180002800c350c2100005000c351003600186a1006700557358420000a00186a2006c0030d4200ce0146f4508000280124f8c000140061a86108000280061a8801b000c3508033802ab9ac20000a0030d42006c0146f4402b80026127084000140030d46100005000c35100360013093009800186a100c900493e5046c0030d4180061a8c0030d440074004c24c01980061a84000200493ea017e0061a82000100186a501180030d4505e10061a81060d00c350106390061a85088500c3505)

lemma checked20 : tree20.run check2 ![(0,0x186a0),(0x7530,0xd1c4),(0x10fb,0x1518),(0,0),(0,0x186a0)] = true := by decide +kernel

def tree21 : Tree 5 :=
  (Bits.readTree 15 0x80aae62c20000a00261270000500a37a28000286885d2003100098498047009eb12c20000a0146f45000050af79e48000280098498049809eb1280620602162420000a15ef3c90000500130930062013d62500930c042c400bf0124f8102c60155cc502f70e1d48400008061a80c00014028de8800c42bde79000020249f0300005001309300008086472807406021620000403d09140504387521000020186a0203340249f0b08420000a0fa3e88006c027ac4b0840001412b129000d804f58960000a073f78801300b71b09000050124f81015c0155cc5800028061a80c20000a11bd0490000500130930062010c8e58000283e8fa240000201b774a00640fa3e8800bc01e848b08000281cfde2001b02dc6c2420000a0026126006202191ca00010061a818000283e8fa2420000a0026126006201b774a00c40fa3e8900000806ddd2801903e8fa2002f0030d40808c007a122c20000a00c3502006c0b71b0804cc0186a0208840249f0a0c5813d620900c35018000281cfde2000040249f14017816e361200c3503080002825625200188055732c000140e7ef1210000504ac4a4800028256252001880186a0c20000a0061a82006c073f78801e00155cca024200c350300000803d092801901cfde2400c35061000050030d41800028149972420000a0030d42006c05265c90800c350c20000a0030d42006c05265c800fe00dbbaa01600026126027c0061a82033600f424a03fa073f788048c00c350205a00124f8a09b80b71b080a4a0186a0300000802ab9a80190051bd1002f014997200450009849800040124f9400020030d420220073f78802780061a8200010030d45019505b8d8401c10061a8101ed00c350102190061a85082009eb104086900c3505)

lemma checked21 : tree21.run check2 ![(0,0x186a0),(0x7530,0xd1c4),(0x10fb,0x1518),(0x186a0,0x124f80),(0,0x186a0)] = true := by decide +kernel

def tree22 : Tree 5 :=
  (Bits.readTree 1 0x100c3505)

lemma checked22 : tree22.run (fun B _ => berry20 B) ![(0,0x186a0),(0x7530,0xd1c4),(0x10fb,0x1518),(0x124f80,0x124f80),(0,0x186a0)] = true := by decide +kernel

theorem good2 : Good field2 := by
  refine ⟨by norm_num [field2],by norm_num [field2],by norm_num [field2],by norm_num [field2],
    by norm_num [field2],by norm_num [field2],?_⟩
  intro d h E s x ld ud nh uh ns us nx ux
  obtain ⟨t,⟨nt,ut⟩,ht⟩ := affine_unit (u:=0) (v:=1-s) (y:=x) ⟨nx,ux⟩
  rw [show x=t*(1-s) by linarith only [ht]]
  norm_num [field2] at ld ud nh uh
  constructor
  · intro e ue
    rcases e with rfl|e
    · have ok : Inside 0x186a0 ![(0,0x186a0),(0x7530,0xd1c4),(0x10fb,0x1518),(0,0),(0,0x186a0)] ![t,h,d,0,s] := by
        intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
      simpa using Tree.good (P:=fun u => yes field2 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
        sound2 _ ok checked20
    have ok : Inside 0x186a0 ![(0,0x186a0),(0x7530,0xd1c4),(0x10fb,0x1518),(0x186a0,0x124f80),(0,0x186a0)] ![t,h,d,E,s] := by
      intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us,e,ue]
    simpa using Tree.good (P:=fun u => yes field2 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
      sound2 _ ok checked21
  have ok : Inside 0x186a0 ![(0,0x186a0),(0x7530,0xd1c4),(0x10fb,0x1518),(0x124f80,0x124f80),(0,0x186a0)] ![t,h,d,12,s] := by
    intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
  simpa using Tree.good (P:=fun u => 0 ≤ poly field2 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
    (f:=fun B _ => berry20 B) (fun u B _ h => berry20_ok u B h) _ ok checked22


def berry30 (B : Block 5) : Bool :=
  let b := 164
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 15 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 15
  let a4 := a3.minus a1
  let a5 := a4.times a4
  let a6 := IntWord.const 79
  let a7 := a6.times a1
  let a8 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a9 := a7.times a8
  let a10 := IntWord.const 47
  let a11 := a10.times a1
  let a12 := IntWord.aff b 75 (B 1).1 (B 1).2
  let a13 := a11.times a12
  let a14 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a15 := a13.times a14
  let a16 := a9.times (IntWord.const 0xc350)
  let a17 := a16.bump b 75
  let a18 := a17.bump b 5
  let a19 := a15.bump b 1
  let a20 := a18.plus a19
  let a21 := a7.times a1
  let a22 := IntWord.const 17
  let a23 := a22.times (IntWord.const 0x2710)
  let a24 := a23.bump b 75
  let a25 := a24.plus a12
  let a26 := a21.times a25
  let a27 := a26.times a14
  let a28 := a20.times (IntWord.const 0x30d40)
  let a29 := a28.bump b 15
  let a30 := a27.bump b 1
  let a31 := a29.plus a30
  let a32 := IntWord.const 21
  let a33 := a2.bump b 1
  let a34 := a33.minus a8
  let a35 := a32.times a34
  let a36 := IntWord.aff b 150 (B 0).1 (B 0).2
  let a37 := a36.times a34
  let a38 := a35.times a37
  let a39 := a38.times a37
  let a40 := a31.times (IntWord.const 0x7d0)
  let a41 := a40.bump b 150
  let a42 := a41.bump b 150
  let a43 := a42.bump b 1
  let a44 := a43.bump b 1
  let a45 := a39.bump b 75
  let a46 := a45.bump b 15
  let a47 := a46.bump b 15
  let a48 := a47.bump b 5
  let a49 := a44.plus a48
  let a50 := IntWord.const 63
  let a51 := a50.times (IntWord.const 0x13880)
  let a52 := a51.bump b 15
  let a53 := a7.plus a52
  let a54 := IntWord.const 0x62d
  let a55 := IntWord.const 1
  let a56 := a55.times (IntWord.const 0xc350)
  let a57 := a56.bump b 1
  let a58 := a8.minus a57
  let a59 := a54.times a58
  let a60 := a53.times (IntWord.const 10)
  let a61 := a60.bump b 1
  let a62 := a59.bump b 15
  let a63 := a61.plus a62
  let a64 := IntWord.const 141
  let a65 := a58.times a58
  let a66 := a65.times a58
  let a67 := a64.times a66
  let a68 := a63.times (IntWord.const 0x5f5e100)
  let a69 := a68.bump b 1
  let a70 := a69.bump b 1
  let a71 := a67.bump b 15
  let a72 := a70.plus a71
  let a73 := a37.times a72
  let a74 := a49.times (IntWord.const 5)
  let a75 := a74.bump b 1
  let a76 := a73.bump b 150
  let a77 := a76.bump b 75
  let a78 := a77.bump b 15
  let a79 := a78.bump b 5
  let a80 := a75.minus a79
  let a81 := a5.times a80
  let a82 := IntWord.const 17
  let a83 := a82.times a4
  let a84 := a83.times a1
  let a85 := a84.times a1
  let a86 := a14.times a14
  let a87 := a14.times (IntWord.const 0x186a0)
  let a88 := a87.bump b 5
  let a89 := a86.minus a88
  let a90 := a85.times a89
  let a91 := a81.bump b 5
  let a92 := a90.times (IntWord.const 0x12a05f200)
  let a93 := a92.bump b 150
  let a94 := a93.bump b 150
  let a95 := a94.bump b 75
  let a96 := a95.bump b 15
  let a97 := a96.bump b 1
  let a98 := a97.bump b 1
  let a99 := a98.bump b 1
  let a100 := a99.bump b 1
  let a101 := a91.plus a100
  let a102 := a1.times a14
  let a103 := a4.times (IntWord.const 0x186a0)
  let a104 := a103.bump b 5
  let a105 := a104.minus a102
  let a106 := a105.times a105
  let a107 := a37.times a106
  let a108 := a107.times (IntWord.const 0xf4240)
  let a109 := a108.bump b 150
  let a110 := a109.bump b 75
  let a111 := a110.bump b 15
  let a112 := a111.bump b 15
  let a113 := a112.bump b 1
  let a114 := a113.bump b 1
  let a115 := a114.bump b 1
  let a116 := a101.minus a115
  IntWord.pass b 450 a116

lemma berry30_ok : Proves 5 0x186a0 berry30 (fun u => 0 ≤ (1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+10.5*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.504+1.581*(u 4-0.5)+14.1*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![150,75,15,5,1]
  let b := 164
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := p4.mul p4
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p7 := p6.mul p1
  have p8 := hr 4
  have p9 := p7.mul p8
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p11 := p10.mul p1
  have p12 := hr 1
  have p13 := p11.mul p12
  have p14 := hr 3
  have p15 := p13.mul p14
  have p16 := p9.scale 0xc350
  have p17 := p16.lift 1
  have p18 := p17.lift 3
  have p19 := p15.lift 4
  have p20 := p18.add p19 (by decide +kernel)
  have p21 := p7.mul p1
  have p22 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p23 := p22.scale 0x2710
  have p24 := p23.lift 1
  have p25 := p24.add p12 (by decide +kernel)
  have p26 := p21.mul p25
  have p27 := p26.mul p14
  have p28 := p20.scale 0x30d40
  have p29 := p28.lift 2
  have p30 := p27.lift 4
  have p31 := p29.add p30 (by decide +kernel)
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) 21 2 10.5 (by norm_num)
  have p33 := p2.lift 4
  have p34 := p33.sub p8 (by decide +kernel)
  have p35 := p32.mul p34
  have p36 := hr 0
  have p37 := p36.mul p34
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p31.scale 0x7d0
  have p41 := p40.lift 0
  have p42 := p41.lift 0
  have p43 := p42.lift 4
  have p44 := p43.lift 4
  have p45 := p39.lift 1
  have p46 := p45.lift 2
  have p47 := p46.lift 2
  have p48 := p47.lift 3
  have p49 := p44.add p48 (by decide +kernel)
  have p50 := QR.atom (x:=t) (s:=s) (b:=b) 63 125 0.504 (by norm_num)
  have p51 := p50.scale 0x13880
  have p52 := p51.lift 2
  have p53 := p7.add p52 (by decide +kernel)
  have p54 := QR.atom (x:=t) (s:=s) (b:=b) 0x62d 1000 1.581 (by norm_num)
  have p55 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p56 := p55.scale 0xc350
  have p57 := p56.lift 4
  have p58 := p8.sub p57 (by decide +kernel)
  have p59 := p54.mul p58
  have p60 := p53.scale 10
  have p61 := p60.lift 4
  have p62 := p59.lift 2
  have p63 := p61.add p62 (by decide +kernel)
  have p64 := QR.atom (x:=t) (s:=s) (b:=b) 141 10 14.1 (by norm_num)
  have p65 := p58.mul p58
  have p66 := p65.mul p58
  have p67 := p64.mul p66
  have p68 := p63.scale 0x5f5e100
  have p69 := p68.lift 4
  have p70 := p69.lift 4
  have p71 := p67.lift 2
  have p72 := p70.add p71 (by decide +kernel)
  have p73 := p37.mul p72
  have p74 := p49.scale 5
  have p75 := p74.lift 4
  have p76 := p73.lift 0
  have p77 := p76.lift 1
  have p78 := p77.lift 2
  have p79 := p78.lift 3
  have p80 := p75.sub p79 (by decide +kernel)
  have p81 := p5.mul p80
  have p82 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p83 := p82.mul p4
  have p84 := p83.mul p1
  have p85 := p84.mul p1
  have p86 := p14.mul p14
  have p87 := p14.scale 0x186a0
  have p88 := p87.lift 3
  have p89 := p86.sub p88 (by decide +kernel)
  have p90 := p85.mul p89
  have p91 := p81.lift 3
  have p92 := p90.scale 0x12a05f200
  have p93 := p92.lift 0
  have p94 := p93.lift 0
  have p95 := p94.lift 1
  have p96 := p95.lift 2
  have p97 := p96.lift 4
  have p98 := p97.lift 4
  have p99 := p98.lift 4
  have p100 := p99.lift 4
  have p101 := p91.add p100 (by decide +kernel)
  have p102 := p1.mul p14
  have p103 := p4.scale 0x186a0
  have p104 := p103.lift 3
  have p105 := p104.sub p102 (by decide +kernel)
  have p106 := p105.mul p105
  have p107 := p37.mul p106
  have p108 := p107.scale 0xf4240
  have p109 := p108.lift 0
  have p110 := p109.lift 1
  have p111 := p110.lift 2
  have p112 := p111.lift 2
  have p113 := p112.lift 4
  have p114 := p113.lift 4
  have p115 := p114.lift 4
  have p116 := p101.sub p115 (by decide +kernel)
  refine p116.yes (m:=450) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=150) rfl ?_
  refine Grid.next (n:=75) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def berry31 (B : Block 5) : Bool :=
  let b := 89
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 4 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 4
  let a4 := a3.minus a1
  let a5 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a6 := IntWord.aff b 2 (B 3).1 (B 3).2
  let a7 := a2.bump b 2
  let a8 := a7.plus a6
  let a9 := a1.times a8
  let a10 := a5.times (IntWord.const 0x186a0)
  let a11 := a10.bump b 4
  let a12 := a11.bump b 2
  let a13 := a9.bump b 1
  let a14 := a12.minus a13
  let a15 := a4.times a14
  let a16 := IntWord.aff b 12 (B 1).1 (B 1).2
  let a17 := a1.times a16
  let a18 := a15.bump b 12
  let a19 := a17.times (IntWord.const 0x186a0)
  let a20 := a19.bump b 4
  let a21 := a20.bump b 2
  let a22 := a21.bump b 1
  let a23 := a18.minus a22
  let a24 := IntWord.const 2
  let a25 := a24.times a1
  let a26 := a3.minus a25
  let a27 := a1.times a26
  let a28 := a27.times a16
  let a29 := a28.times a8
  let a30 := a23.times (IntWord.const 0x186a0)
  let a31 := a29.bump b 1
  let a32 := a30.minus a31
  IntWord.pass b 24 a32

lemma berry31_ok : Proves 5 0x186a0 berry31 (fun u => 0 ≤ (1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![24,12,4,2,1]
  let b := 89
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := hr 4
  have p6 := hr 3
  have p7 := p2.lift 3
  have p8 := p7.add p6 (by decide +kernel)
  have p9 := p1.mul p8
  have p10 := p5.scale 0x186a0
  have p11 := p10.lift 2
  have p12 := p11.lift 3
  have p13 := p9.lift 4
  have p14 := p12.sub p13 (by decide +kernel)
  have p15 := p4.mul p14
  have p16 := hr 1
  have p17 := p1.mul p16
  have p18 := p15.lift 1
  have p19 := p17.scale 0x186a0
  have p20 := p19.lift 2
  have p21 := p20.lift 3
  have p22 := p21.lift 4
  have p23 := p18.sub p22 (by decide +kernel)
  have p24 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p25 := p24.mul p1
  have p26 := p3.sub p25 (by decide +kernel)
  have p27 := p1.mul p26
  have p28 := p27.mul p16
  have p29 := p28.mul p8
  have p30 := p23.scale 0x186a0
  have p31 := p29.lift 4
  have p32 := p30.sub p31 (by decide +kernel)
  refine p32.yes (m:=24) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=24) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def berry32 (B : Block 5) : Bool :=
  let b := 238
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.aff b 20 (B 2).1 (B 2).2
  let a3 := a1.times a2
  let a4 := a0.times (IntWord.const 0x186a0)
  let a5 := a4.bump b 20
  let a6 := a5.minus a3
  let a7 := a5.minus a2
  let a8 := a6.times a7
  let a9 := IntWord.const 67
  let a10 := IntWord.const 497
  let a11 := IntWord.aff b 140 (B 1).1 (B 1).2
  let a12 := a10.times a11
  let a13 := a9.times (IntWord.const 0x61a80)
  let a14 := a13.bump b 140
  let a15 := a14.minus a12
  let a16 := a2.times a15
  let a17 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a18 := a16.times a17
  let a19 := a8.times (IntWord.const 0x2faf080)
  let a20 := a19.bump b 140
  let a21 := a20.bump b 5
  let a22 := a18.bump b 20
  let a23 := a21.plus a22
  let a24 := a7.times a7
  let a25 := IntWord.const 79
  let a26 := a25.times a2
  let a27 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a28 := a26.times a27
  let a29 := IntWord.const 47
  let a30 := a29.times a2
  let a31 := a30.times a11
  let a32 := a31.times a17
  let a33 := a28.times (IntWord.const 0xc350)
  let a34 := a33.bump b 140
  let a35 := a34.bump b 5
  let a36 := a32.bump b 1
  let a37 := a35.plus a36
  let a38 := a26.times a2
  let a39 := IntWord.const 17
  let a40 := a39.times (IntWord.const 0x2710)
  let a41 := a40.bump b 140
  let a42 := a41.plus a11
  let a43 := a38.times a42
  let a44 := a43.times a17
  let a45 := a37.times (IntWord.const 0x30d40)
  let a46 := a45.bump b 20
  let a47 := a44.bump b 1
  let a48 := a46.plus a47
  let a49 := IntWord.const 21
  let a50 := a4.bump b 1
  let a51 := a50.minus a27
  let a52 := a49.times a51
  let a53 := IntWord.aff b 420 (B 0).1 (B 0).2
  let a54 := a53.times a51
  let a55 := a52.times a54
  let a56 := a55.times a54
  let a57 := a48.times (IntWord.const 0x7d0)
  let a58 := a57.bump b 420
  let a59 := a58.bump b 420
  let a60 := a59.bump b 1
  let a61 := a60.bump b 1
  let a62 := a56.bump b 140
  let a63 := a62.bump b 20
  let a64 := a63.bump b 20
  let a65 := a64.bump b 5
  let a66 := a61.plus a65
  let a67 := IntWord.const 63
  let a68 := a67.times (IntWord.const 0x13880)
  let a69 := a68.bump b 20
  let a70 := a26.plus a69
  let a71 := IntWord.const 0x62d
  let a72 := IntWord.const 1
  let a73 := a72.times (IntWord.const 0xc350)
  let a74 := a73.bump b 1
  let a75 := a27.minus a74
  let a76 := a71.times a75
  let a77 := a70.times (IntWord.const 10)
  let a78 := a77.bump b 1
  let a79 := a76.bump b 20
  let a80 := a78.plus a79
  let a81 := IntWord.const 141
  let a82 := a75.times a75
  let a83 := a82.times a75
  let a84 := a81.times a83
  let a85 := a80.times (IntWord.const 0x5f5e100)
  let a86 := a85.bump b 1
  let a87 := a86.bump b 1
  let a88 := a84.bump b 20
  let a89 := a87.plus a88
  let a90 := a54.times a89
  let a91 := a66.times (IntWord.const 5)
  let a92 := a91.bump b 1
  let a93 := a90.bump b 420
  let a94 := a93.bump b 140
  let a95 := a94.bump b 20
  let a96 := a95.bump b 5
  let a97 := a92.minus a96
  let a98 := a24.times a97
  let a99 := IntWord.const 17
  let a100 := a99.times a7
  let a101 := a100.times a2
  let a102 := a101.times a2
  let a103 := a17.times a17
  let a104 := a17.times (IntWord.const 0x186a0)
  let a105 := a104.bump b 5
  let a106 := a103.minus a105
  let a107 := a102.times a106
  let a108 := a98.bump b 5
  let a109 := a107.times (IntWord.const 0x12a05f200)
  let a110 := a109.bump b 420
  let a111 := a110.bump b 420
  let a112 := a111.bump b 140
  let a113 := a112.bump b 20
  let a114 := a113.bump b 1
  let a115 := a114.bump b 1
  let a116 := a115.bump b 1
  let a117 := a116.bump b 1
  let a118 := a108.plus a117
  let a119 := a2.times a17
  let a120 := a7.times (IntWord.const 0x186a0)
  let a121 := a120.bump b 5
  let a122 := a121.minus a119
  let a123 := a122.times a122
  let a124 := a54.times a123
  let a125 := a124.times (IntWord.const 0xf4240)
  let a126 := a125.bump b 420
  let a127 := a126.bump b 140
  let a128 := a127.bump b 20
  let a129 := a128.bump b 20
  let a130 := a129.bump b 1
  let a131 := a130.bump b 1
  let a132 := a131.bump b 1
  let a133 := a118.minus a132
  let a134 := a23.times a133
  let a135 := a10.times a6
  let a136 := a4.bump b 5
  let a137 := a136.plus a17
  let a138 := a2.times a137
  let a139 := a27.times (IntWord.const 0x186a0)
  let a140 := a139.bump b 20
  let a141 := a140.bump b 5
  let a142 := a138.bump b 1
  let a143 := a141.minus a142
  let a144 := a7.times a143
  let a145 := a2.times a11
  let a146 := a144.bump b 140
  let a147 := a145.times (IntWord.const 0x186a0)
  let a148 := a147.bump b 20
  let a149 := a148.bump b 5
  let a150 := a149.bump b 1
  let a151 := a146.minus a150
  let a152 := a2.times a6
  let a153 := a152.times a11
  let a154 := a153.times a137
  let a155 := a151.times (IntWord.const 0x186a0)
  let a156 := a154.bump b 1
  let a157 := a155.minus a156
  let a158 := a135.times a157
  let a159 := a158.times a157
  let a160 := a159.times (IntWord.const 0xf4240)
  let a161 := a160.bump b 420
  let a162 := a161.bump b 420
  let a163 := a162.bump b 20
  let a164 := a163.bump b 5
  let a165 := a164.bump b 1
  let a166 := a165.bump b 1
  let a167 := a134.plus a166
  IntWord.pass b 0x4ec a167

lemma berry32_ok : Proves 5 0x186a0 berry32 (fun u => 0 ≤ ((1-2*u 2)*(1-u 2)+u 2*(0.536-0.994*u 1)*u 3)*((1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+10.5*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.504+1.581*(u 4-0.5)+14.1*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3)))+0.994*(1-2*u 2)*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![420,140,20,5,1]
  let b := 238
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := hr 2
  have p3 := p1.mul p2
  have p4 := p0.scale 0x186a0
  have p5 := p4.lift 2
  have p6 := p5.sub p3 (by decide +kernel)
  have p7 := p5.sub p2 (by decide +kernel)
  have p8 := p6.mul p7
  have p9 := QR.atom (x:=t) (s:=s) (b:=b) 67 125 0.536 (by norm_num)
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 497 500 0.994 (by norm_num)
  have p11 := hr 1
  have p12 := p10.mul p11
  have p13 := p9.scale 0x61a80
  have p14 := p13.lift 1
  have p15 := p14.sub p12 (by decide +kernel)
  have p16 := p2.mul p15
  have p17 := hr 3
  have p18 := p16.mul p17
  have p19 := p8.scale 0x2faf080
  have p20 := p19.lift 1
  have p21 := p20.lift 3
  have p22 := p18.lift 2
  have p23 := p21.add p22 (by decide +kernel)
  have p24 := p7.mul p7
  have p25 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p26 := p25.mul p2
  have p27 := hr 4
  have p28 := p26.mul p27
  have p29 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p30 := p29.mul p2
  have p31 := p30.mul p11
  have p32 := p31.mul p17
  have p33 := p28.scale 0xc350
  have p34 := p33.lift 1
  have p35 := p34.lift 3
  have p36 := p32.lift 4
  have p37 := p35.add p36 (by decide +kernel)
  have p38 := p26.mul p2
  have p39 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p40 := p39.scale 0x2710
  have p41 := p40.lift 1
  have p42 := p41.add p11 (by decide +kernel)
  have p43 := p38.mul p42
  have p44 := p43.mul p17
  have p45 := p37.scale 0x30d40
  have p46 := p45.lift 2
  have p47 := p44.lift 4
  have p48 := p46.add p47 (by decide +kernel)
  have p49 := QR.atom (x:=t) (s:=s) (b:=b) 21 2 10.5 (by norm_num)
  have p50 := p4.lift 4
  have p51 := p50.sub p27 (by decide +kernel)
  have p52 := p49.mul p51
  have p53 := hr 0
  have p54 := p53.mul p51
  have p55 := p52.mul p54
  have p56 := p55.mul p54
  have p57 := p48.scale 0x7d0
  have p58 := p57.lift 0
  have p59 := p58.lift 0
  have p60 := p59.lift 4
  have p61 := p60.lift 4
  have p62 := p56.lift 1
  have p63 := p62.lift 2
  have p64 := p63.lift 2
  have p65 := p64.lift 3
  have p66 := p61.add p65 (by decide +kernel)
  have p67 := QR.atom (x:=t) (s:=s) (b:=b) 63 125 0.504 (by norm_num)
  have p68 := p67.scale 0x13880
  have p69 := p68.lift 2
  have p70 := p26.add p69 (by decide +kernel)
  have p71 := QR.atom (x:=t) (s:=s) (b:=b) 0x62d 1000 1.581 (by norm_num)
  have p72 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p73 := p72.scale 0xc350
  have p74 := p73.lift 4
  have p75 := p27.sub p74 (by decide +kernel)
  have p76 := p71.mul p75
  have p77 := p70.scale 10
  have p78 := p77.lift 4
  have p79 := p76.lift 2
  have p80 := p78.add p79 (by decide +kernel)
  have p81 := QR.atom (x:=t) (s:=s) (b:=b) 141 10 14.1 (by norm_num)
  have p82 := p75.mul p75
  have p83 := p82.mul p75
  have p84 := p81.mul p83
  have p85 := p80.scale 0x5f5e100
  have p86 := p85.lift 4
  have p87 := p86.lift 4
  have p88 := p84.lift 2
  have p89 := p87.add p88 (by decide +kernel)
  have p90 := p54.mul p89
  have p91 := p66.scale 5
  have p92 := p91.lift 4
  have p93 := p90.lift 0
  have p94 := p93.lift 1
  have p95 := p94.lift 2
  have p96 := p95.lift 3
  have p97 := p92.sub p96 (by decide +kernel)
  have p98 := p24.mul p97
  have p99 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p100 := p99.mul p7
  have p101 := p100.mul p2
  have p102 := p101.mul p2
  have p103 := p17.mul p17
  have p104 := p17.scale 0x186a0
  have p105 := p104.lift 3
  have p106 := p103.sub p105 (by decide +kernel)
  have p107 := p102.mul p106
  have p108 := p98.lift 3
  have p109 := p107.scale 0x12a05f200
  have p110 := p109.lift 0
  have p111 := p110.lift 0
  have p112 := p111.lift 1
  have p113 := p112.lift 2
  have p114 := p113.lift 4
  have p115 := p114.lift 4
  have p116 := p115.lift 4
  have p117 := p116.lift 4
  have p118 := p108.add p117 (by decide +kernel)
  have p119 := p2.mul p17
  have p120 := p7.scale 0x186a0
  have p121 := p120.lift 3
  have p122 := p121.sub p119 (by decide +kernel)
  have p123 := p122.mul p122
  have p124 := p54.mul p123
  have p125 := p124.scale 0xf4240
  have p126 := p125.lift 0
  have p127 := p126.lift 1
  have p128 := p127.lift 2
  have p129 := p128.lift 2
  have p130 := p129.lift 4
  have p131 := p130.lift 4
  have p132 := p131.lift 4
  have p133 := p118.sub p132 (by decide +kernel)
  have p134 := p23.mul p133
  have p135 := p10.mul p6
  have p136 := p4.lift 3
  have p137 := p136.add p17 (by decide +kernel)
  have p138 := p2.mul p137
  have p139 := p27.scale 0x186a0
  have p140 := p139.lift 2
  have p141 := p140.lift 3
  have p142 := p138.lift 4
  have p143 := p141.sub p142 (by decide +kernel)
  have p144 := p7.mul p143
  have p145 := p2.mul p11
  have p146 := p144.lift 1
  have p147 := p145.scale 0x186a0
  have p148 := p147.lift 2
  have p149 := p148.lift 3
  have p150 := p149.lift 4
  have p151 := p146.sub p150 (by decide +kernel)
  have p152 := p2.mul p6
  have p153 := p152.mul p11
  have p154 := p153.mul p137
  have p155 := p151.scale 0x186a0
  have p156 := p154.lift 4
  have p157 := p155.sub p156 (by decide +kernel)
  have p158 := p135.mul p157
  have p159 := p158.mul p157
  have p160 := p159.scale 0xf4240
  have p161 := p160.lift 0
  have p162 := p161.lift 0
  have p163 := p162.lift 2
  have p164 := p163.lift 3
  have p165 := p164.lift 4
  have p166 := p165.lift 4
  have p167 := p134.add p166 (by decide +kernel)
  refine p167.yes (m:=0x4ec) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=420) rfl ?_
  refine Grid.next (n:=140) rfl ?_
  refine Grid.next (n:=20) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def check3 (B : Block 5) (n : ℕ) :=
  if n=0 then berry30 B else berry31 B && berry32 B

lemma sound3 (u : Fin 5 → ℝ) (B : Block 5) (n : ℕ) (h : Inside 0x186a0 B u)
    (ok : check3 B n = true) : yes field3 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)) := by
  unfold check3 at ok
  split at ok
  · exact Or.inl (berry30_ok u B h ok)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  exact Or.inr ⟨berry31_ok u B h a,berry32_ok u B h b⟩

def tree30 : Tree 5 :=
  (Bits.readTree 12 0x21084000140186a0400d8030d404019c0493e1610840001400c350610840001400927c60000a0030d4200ce00f424a01300061a8201920124f8a025600c350202b80186a0308420000a003d082006c00493e30000500186a18420000a00186a2006c0030d4200ce00aae6b084000140030d4400d80061a84019c028de8a108000280061a8801b000c350803380249f2812880186a0c0030d4400740061a84000200493ea00ec0061a82000100186a500cf0030d45037d0061a8103a900c350103d50061a85058e00c3505)

lemma checked30 : tree30.run check3 ![(0,0x186a0),(0x7530,0xd1c4),(0x1518,0x16fb),(0,0),(0,0x186a0)] = true := by decide +kernel

def tree31 : Tree 5 :=
  (Bits.readTree 13 0x8400014028de8800c42bde7900174055731402383010b1000020249f0201ce1c3a908000100c3501000080927c2c2100005013d6258420000a095894900005039fbc40067013d625009805b8d848000280927c0809580aae62c00014030d4060000a0146f450000508de82400008086472c000141f47d10000201e848b08000281cfde2001b02dc6c24000141f47d10000201e848a00010061a8184000140186a0400d816e361003b4030d40409a00493e14108427ac41200c35030000504ac4a400008055732c000140e7ef120000a0958948000100aae65000080186a0c20000a0061a82006c073f78801da00c35030030d41800028051bd14000140a4cb920000a05265c800620061a830000500a37a2003102932e480002810673a400014028de8801880a4cb90023800c3504045c01e849408080e7ef10092c0186a0409dc0249f14112c16e36120030d42003a0061a820092073f78800ea00c350200010030d4500ce05b8d8400fa0061a8505ba09eb10405e600c3501061200c3505)

lemma checked31 : tree31.run check3 ![(0,0x186a0),(0x7530,0xd1c4),(0x1518,0x16fb),(0x186a0,0x124f80),(0,0x186a0)] = true := by decide +kernel

def tree32 : Tree 5 :=
  (Bits.readTree 1 0x100c3505)

lemma checked32 : tree32.run (fun B _ => berry30 B) ![(0,0x186a0),(0x7530,0xd1c4),(0x1518,0x16fb),(0x124f80,0x124f80),(0,0x186a0)] = true := by decide +kernel

theorem good3 : Good field3 := by
  refine ⟨by norm_num [field3],by norm_num [field3],by norm_num [field3],by norm_num [field3],
    by norm_num [field3],by norm_num [field3],?_⟩
  intro d h E s x ld ud nh uh ns us nx ux
  obtain ⟨t,⟨nt,ut⟩,ht⟩ := affine_unit (u:=0) (v:=1-s) (y:=x) ⟨nx,ux⟩
  rw [show x=t*(1-s) by linarith only [ht]]
  norm_num [field3] at ld ud nh uh
  constructor
  · intro e ue
    rcases e with rfl|e
    · have ok : Inside 0x186a0 ![(0,0x186a0),(0x7530,0xd1c4),(0x1518,0x16fb),(0,0),(0,0x186a0)] ![t,h,d,0,s] := by
        intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
      simpa using Tree.good (P:=fun u => yes field3 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
        sound3 _ ok checked30
    have ok : Inside 0x186a0 ![(0,0x186a0),(0x7530,0xd1c4),(0x1518,0x16fb),(0x186a0,0x124f80),(0,0x186a0)] ![t,h,d,E,s] := by
      intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us,e,ue]
    simpa using Tree.good (P:=fun u => yes field3 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
      sound3 _ ok checked31
  have ok : Inside 0x186a0 ![(0,0x186a0),(0x7530,0xd1c4),(0x1518,0x16fb),(0x124f80,0x124f80),(0,0x186a0)] ![t,h,d,12,s] := by
    intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
  simpa using Tree.good (P:=fun u => 0 ≤ poly field3 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
    (f:=fun B _ => berry30 B) (fun u B _ h => berry30_ok u B h) _ ok checked32


def berry40 (B : Block 5) : Bool :=
  let b := 168
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 15 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 15
  let a4 := a3.minus a1
  let a5 := a4.times a4
  let a6 := IntWord.const 79
  let a7 := a6.times a1
  let a8 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a9 := a7.times a8
  let a10 := IntWord.const 47
  let a11 := a10.times a1
  let a12 := IntWord.aff b 75 (B 1).1 (B 1).2
  let a13 := a11.times a12
  let a14 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a15 := a13.times a14
  let a16 := a9.times (IntWord.const 0xc350)
  let a17 := a16.bump b 75
  let a18 := a17.bump b 5
  let a19 := a15.bump b 1
  let a20 := a18.plus a19
  let a21 := a7.times a1
  let a22 := IntWord.const 17
  let a23 := a22.times (IntWord.const 0x2710)
  let a24 := a23.bump b 75
  let a25 := a24.plus a12
  let a26 := a21.times a25
  let a27 := a26.times a14
  let a28 := a20.times (IntWord.const 0x30d40)
  let a29 := a28.bump b 15
  let a30 := a27.bump b 1
  let a31 := a29.plus a30
  let a32 := IntWord.const 19
  let a33 := a2.bump b 1
  let a34 := a33.minus a8
  let a35 := a32.times a34
  let a36 := IntWord.aff b 150 (B 0).1 (B 0).2
  let a37 := a36.times a34
  let a38 := a35.times a37
  let a39 := a38.times a37
  let a40 := a31.times (IntWord.const 0x7d0)
  let a41 := a40.bump b 150
  let a42 := a41.bump b 150
  let a43 := a42.bump b 1
  let a44 := a43.bump b 1
  let a45 := a39.bump b 75
  let a46 := a45.bump b 15
  let a47 := a46.bump b 15
  let a48 := a47.bump b 5
  let a49 := a44.plus a48
  let a50 := IntWord.const 0x3ef
  let a51 := a50.times (IntWord.const 0x1388)
  let a52 := a51.bump b 15
  let a53 := a7.plus a52
  let a54 := IntWord.const 681
  let a55 := IntWord.const 1
  let a56 := a55.times (IntWord.const 0xc350)
  let a57 := a56.bump b 1
  let a58 := a8.minus a57
  let a59 := a54.times a58
  let a60 := a53.times (IntWord.const 5)
  let a61 := a60.bump b 1
  let a62 := a59.bump b 15
  let a63 := a61.plus a62
  let a64 := IntWord.const 0x61f
  let a65 := a58.times a58
  let a66 := a65.times a58
  let a67 := a64.times a66
  let a68 := a63.times (IntWord.const 0x77359400)
  let a69 := a68.bump b 1
  let a70 := a69.bump b 1
  let a71 := a67.bump b 15
  let a72 := a70.plus a71
  let a73 := a37.times a72
  let a74 := a49.times (IntWord.const 50)
  let a75 := a74.bump b 1
  let a76 := a73.bump b 150
  let a77 := a76.bump b 75
  let a78 := a77.bump b 15
  let a79 := a78.bump b 5
  let a80 := a75.minus a79
  let a81 := a5.times a80
  let a82 := IntWord.const 17
  let a83 := a82.times a4
  let a84 := a83.times a1
  let a85 := a84.times a1
  let a86 := a14.times a14
  let a87 := a14.times (IntWord.const 0x186a0)
  let a88 := a87.bump b 5
  let a89 := a86.minus a88
  let a90 := a85.times a89
  let a91 := a81.bump b 5
  let a92 := a90.times (IntWord.const 0xba43b7400)
  let a93 := a92.bump b 150
  let a94 := a93.bump b 150
  let a95 := a94.bump b 75
  let a96 := a95.bump b 15
  let a97 := a96.bump b 1
  let a98 := a97.bump b 1
  let a99 := a98.bump b 1
  let a100 := a99.bump b 1
  let a101 := a91.plus a100
  let a102 := a1.times a14
  let a103 := a4.times (IntWord.const 0x186a0)
  let a104 := a103.bump b 5
  let a105 := a104.minus a102
  let a106 := a105.times a105
  let a107 := a37.times a106
  let a108 := a107.times (IntWord.const 0x989680)
  let a109 := a108.bump b 150
  let a110 := a109.bump b 75
  let a111 := a110.bump b 15
  let a112 := a111.bump b 15
  let a113 := a112.bump b 1
  let a114 := a113.bump b 1
  let a115 := a114.bump b 1
  let a116 := a101.minus a115
  IntWord.pass b 450 a116

lemma berry40_ok : Proves 5 0x186a0 berry40 (fun u => 0 ≤ (1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+9.5*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.5035+1.362*(u 4-0.5)+15.67*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![150,75,15,5,1]
  let b := 168
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := p4.mul p4
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p7 := p6.mul p1
  have p8 := hr 4
  have p9 := p7.mul p8
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p11 := p10.mul p1
  have p12 := hr 1
  have p13 := p11.mul p12
  have p14 := hr 3
  have p15 := p13.mul p14
  have p16 := p9.scale 0xc350
  have p17 := p16.lift 1
  have p18 := p17.lift 3
  have p19 := p15.lift 4
  have p20 := p18.add p19 (by decide +kernel)
  have p21 := p7.mul p1
  have p22 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p23 := p22.scale 0x2710
  have p24 := p23.lift 1
  have p25 := p24.add p12 (by decide +kernel)
  have p26 := p21.mul p25
  have p27 := p26.mul p14
  have p28 := p20.scale 0x30d40
  have p29 := p28.lift 2
  have p30 := p27.lift 4
  have p31 := p29.add p30 (by decide +kernel)
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) 19 2 9.5 (by norm_num)
  have p33 := p2.lift 4
  have p34 := p33.sub p8 (by decide +kernel)
  have p35 := p32.mul p34
  have p36 := hr 0
  have p37 := p36.mul p34
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p31.scale 0x7d0
  have p41 := p40.lift 0
  have p42 := p41.lift 0
  have p43 := p42.lift 4
  have p44 := p43.lift 4
  have p45 := p39.lift 1
  have p46 := p45.lift 2
  have p47 := p46.lift 2
  have p48 := p47.lift 3
  have p49 := p44.add p48 (by decide +kernel)
  have p50 := QR.atom (x:=t) (s:=s) (b:=b) 0x3ef 0x7d0 0.5035 (by norm_num)
  have p51 := p50.scale 0x1388
  have p52 := p51.lift 2
  have p53 := p7.add p52 (by decide +kernel)
  have p54 := QR.atom (x:=t) (s:=s) (b:=b) 681 500 1.362 (by norm_num)
  have p55 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p56 := p55.scale 0xc350
  have p57 := p56.lift 4
  have p58 := p8.sub p57 (by decide +kernel)
  have p59 := p54.mul p58
  have p60 := p53.scale 5
  have p61 := p60.lift 4
  have p62 := p59.lift 2
  have p63 := p61.add p62 (by decide +kernel)
  have p64 := QR.atom (x:=t) (s:=s) (b:=b) 0x61f 100 15.67 (by norm_num)
  have p65 := p58.mul p58
  have p66 := p65.mul p58
  have p67 := p64.mul p66
  have p68 := p63.scale 0x77359400
  have p69 := p68.lift 4
  have p70 := p69.lift 4
  have p71 := p67.lift 2
  have p72 := p70.add p71 (by decide +kernel)
  have p73 := p37.mul p72
  have p74 := p49.scale 50
  have p75 := p74.lift 4
  have p76 := p73.lift 0
  have p77 := p76.lift 1
  have p78 := p77.lift 2
  have p79 := p78.lift 3
  have p80 := p75.sub p79 (by decide +kernel)
  have p81 := p5.mul p80
  have p82 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p83 := p82.mul p4
  have p84 := p83.mul p1
  have p85 := p84.mul p1
  have p86 := p14.mul p14
  have p87 := p14.scale 0x186a0
  have p88 := p87.lift 3
  have p89 := p86.sub p88 (by decide +kernel)
  have p90 := p85.mul p89
  have p91 := p81.lift 3
  have p92 := p90.scale 0xba43b7400
  have p93 := p92.lift 0
  have p94 := p93.lift 0
  have p95 := p94.lift 1
  have p96 := p95.lift 2
  have p97 := p96.lift 4
  have p98 := p97.lift 4
  have p99 := p98.lift 4
  have p100 := p99.lift 4
  have p101 := p91.add p100 (by decide +kernel)
  have p102 := p1.mul p14
  have p103 := p4.scale 0x186a0
  have p104 := p103.lift 3
  have p105 := p104.sub p102 (by decide +kernel)
  have p106 := p105.mul p105
  have p107 := p37.mul p106
  have p108 := p107.scale 0x989680
  have p109 := p108.lift 0
  have p110 := p109.lift 1
  have p111 := p110.lift 2
  have p112 := p111.lift 2
  have p113 := p112.lift 4
  have p114 := p113.lift 4
  have p115 := p114.lift 4
  have p116 := p101.sub p115 (by decide +kernel)
  refine p116.yes (m:=450) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=150) rfl ?_
  refine Grid.next (n:=75) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def berry41 (B : Block 5) : Bool :=
  let b := 89
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 4 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 4
  let a4 := a3.minus a1
  let a5 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a6 := IntWord.aff b 2 (B 3).1 (B 3).2
  let a7 := a2.bump b 2
  let a8 := a7.plus a6
  let a9 := a1.times a8
  let a10 := a5.times (IntWord.const 0x186a0)
  let a11 := a10.bump b 4
  let a12 := a11.bump b 2
  let a13 := a9.bump b 1
  let a14 := a12.minus a13
  let a15 := a4.times a14
  let a16 := IntWord.aff b 12 (B 1).1 (B 1).2
  let a17 := a1.times a16
  let a18 := a15.bump b 12
  let a19 := a17.times (IntWord.const 0x186a0)
  let a20 := a19.bump b 4
  let a21 := a20.bump b 2
  let a22 := a21.bump b 1
  let a23 := a18.minus a22
  let a24 := IntWord.const 2
  let a25 := a24.times a1
  let a26 := a3.minus a25
  let a27 := a1.times a26
  let a28 := a27.times a16
  let a29 := a28.times a8
  let a30 := a23.times (IntWord.const 0x186a0)
  let a31 := a29.bump b 1
  let a32 := a30.minus a31
  IntWord.pass b 24 a32

lemma berry41_ok : Proves 5 0x186a0 berry41 (fun u => 0 ≤ (1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![24,12,4,2,1]
  let b := 89
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := hr 4
  have p6 := hr 3
  have p7 := p2.lift 3
  have p8 := p7.add p6 (by decide +kernel)
  have p9 := p1.mul p8
  have p10 := p5.scale 0x186a0
  have p11 := p10.lift 2
  have p12 := p11.lift 3
  have p13 := p9.lift 4
  have p14 := p12.sub p13 (by decide +kernel)
  have p15 := p4.mul p14
  have p16 := hr 1
  have p17 := p1.mul p16
  have p18 := p15.lift 1
  have p19 := p17.scale 0x186a0
  have p20 := p19.lift 2
  have p21 := p20.lift 3
  have p22 := p21.lift 4
  have p23 := p18.sub p22 (by decide +kernel)
  have p24 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p25 := p24.mul p1
  have p26 := p3.sub p25 (by decide +kernel)
  have p27 := p1.mul p26
  have p28 := p27.mul p16
  have p29 := p28.mul p8
  have p30 := p23.scale 0x186a0
  have p31 := p29.lift 4
  have p32 := p30.sub p31 (by decide +kernel)
  refine p32.yes (m:=24) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=24) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def berry42 (B : Block 5) : Bool :=
  let b := 242
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.aff b 20 (B 2).1 (B 2).2
  let a3 := a1.times a2
  let a4 := a0.times (IntWord.const 0x186a0)
  let a5 := a4.bump b 20
  let a6 := a5.minus a3
  let a7 := a5.minus a2
  let a8 := a6.times a7
  let a9 := IntWord.const 51
  let a10 := IntWord.const 497
  let a11 := IntWord.aff b 140 (B 1).1 (B 1).2
  let a12 := a10.times a11
  let a13 := a9.times (IntWord.const 0x7a120)
  let a14 := a13.bump b 140
  let a15 := a14.minus a12
  let a16 := a2.times a15
  let a17 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a18 := a16.times a17
  let a19 := a8.times (IntWord.const 0x2faf080)
  let a20 := a19.bump b 140
  let a21 := a20.bump b 5
  let a22 := a18.bump b 20
  let a23 := a21.plus a22
  let a24 := a7.times a7
  let a25 := IntWord.const 79
  let a26 := a25.times a2
  let a27 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a28 := a26.times a27
  let a29 := IntWord.const 47
  let a30 := a29.times a2
  let a31 := a30.times a11
  let a32 := a31.times a17
  let a33 := a28.times (IntWord.const 0xc350)
  let a34 := a33.bump b 140
  let a35 := a34.bump b 5
  let a36 := a32.bump b 1
  let a37 := a35.plus a36
  let a38 := a26.times a2
  let a39 := IntWord.const 17
  let a40 := a39.times (IntWord.const 0x2710)
  let a41 := a40.bump b 140
  let a42 := a41.plus a11
  let a43 := a38.times a42
  let a44 := a43.times a17
  let a45 := a37.times (IntWord.const 0x30d40)
  let a46 := a45.bump b 20
  let a47 := a44.bump b 1
  let a48 := a46.plus a47
  let a49 := IntWord.const 19
  let a50 := a4.bump b 1
  let a51 := a50.minus a27
  let a52 := a49.times a51
  let a53 := IntWord.aff b 420 (B 0).1 (B 0).2
  let a54 := a53.times a51
  let a55 := a52.times a54
  let a56 := a55.times a54
  let a57 := a48.times (IntWord.const 0x7d0)
  let a58 := a57.bump b 420
  let a59 := a58.bump b 420
  let a60 := a59.bump b 1
  let a61 := a60.bump b 1
  let a62 := a56.bump b 140
  let a63 := a62.bump b 20
  let a64 := a63.bump b 20
  let a65 := a64.bump b 5
  let a66 := a61.plus a65
  let a67 := IntWord.const 0x3ef
  let a68 := a67.times (IntWord.const 0x1388)
  let a69 := a68.bump b 20
  let a70 := a26.plus a69
  let a71 := IntWord.const 681
  let a72 := IntWord.const 1
  let a73 := a72.times (IntWord.const 0xc350)
  let a74 := a73.bump b 1
  let a75 := a27.minus a74
  let a76 := a71.times a75
  let a77 := a70.times (IntWord.const 5)
  let a78 := a77.bump b 1
  let a79 := a76.bump b 20
  let a80 := a78.plus a79
  let a81 := IntWord.const 0x61f
  let a82 := a75.times a75
  let a83 := a82.times a75
  let a84 := a81.times a83
  let a85 := a80.times (IntWord.const 0x77359400)
  let a86 := a85.bump b 1
  let a87 := a86.bump b 1
  let a88 := a84.bump b 20
  let a89 := a87.plus a88
  let a90 := a54.times a89
  let a91 := a66.times (IntWord.const 50)
  let a92 := a91.bump b 1
  let a93 := a90.bump b 420
  let a94 := a93.bump b 140
  let a95 := a94.bump b 20
  let a96 := a95.bump b 5
  let a97 := a92.minus a96
  let a98 := a24.times a97
  let a99 := IntWord.const 17
  let a100 := a99.times a7
  let a101 := a100.times a2
  let a102 := a101.times a2
  let a103 := a17.times a17
  let a104 := a17.times (IntWord.const 0x186a0)
  let a105 := a104.bump b 5
  let a106 := a103.minus a105
  let a107 := a102.times a106
  let a108 := a98.bump b 5
  let a109 := a107.times (IntWord.const 0xba43b7400)
  let a110 := a109.bump b 420
  let a111 := a110.bump b 420
  let a112 := a111.bump b 140
  let a113 := a112.bump b 20
  let a114 := a113.bump b 1
  let a115 := a114.bump b 1
  let a116 := a115.bump b 1
  let a117 := a116.bump b 1
  let a118 := a108.plus a117
  let a119 := a2.times a17
  let a120 := a7.times (IntWord.const 0x186a0)
  let a121 := a120.bump b 5
  let a122 := a121.minus a119
  let a123 := a122.times a122
  let a124 := a54.times a123
  let a125 := a124.times (IntWord.const 0x989680)
  let a126 := a125.bump b 420
  let a127 := a126.bump b 140
  let a128 := a127.bump b 20
  let a129 := a128.bump b 20
  let a130 := a129.bump b 1
  let a131 := a130.bump b 1
  let a132 := a131.bump b 1
  let a133 := a118.minus a132
  let a134 := a23.times a133
  let a135 := a10.times a6
  let a136 := a4.bump b 5
  let a137 := a136.plus a17
  let a138 := a2.times a137
  let a139 := a27.times (IntWord.const 0x186a0)
  let a140 := a139.bump b 20
  let a141 := a140.bump b 5
  let a142 := a138.bump b 1
  let a143 := a141.minus a142
  let a144 := a7.times a143
  let a145 := a2.times a11
  let a146 := a144.bump b 140
  let a147 := a145.times (IntWord.const 0x186a0)
  let a148 := a147.bump b 20
  let a149 := a148.bump b 5
  let a150 := a149.bump b 1
  let a151 := a146.minus a150
  let a152 := a2.times a6
  let a153 := a152.times a11
  let a154 := a153.times a137
  let a155 := a151.times (IntWord.const 0x186a0)
  let a156 := a154.bump b 1
  let a157 := a155.minus a156
  let a158 := a135.times a157
  let a159 := a158.times a157
  let a160 := a159.times (IntWord.const 0x989680)
  let a161 := a160.bump b 420
  let a162 := a161.bump b 420
  let a163 := a162.bump b 20
  let a164 := a163.bump b 5
  let a165 := a164.bump b 1
  let a166 := a165.bump b 1
  let a167 := a134.plus a166
  IntWord.pass b 0x4ec a167

lemma berry42_ok : Proves 5 0x186a0 berry42 (fun u => 0 ≤ ((1-2*u 2)*(1-u 2)+u 2*(0.51-0.994*u 1)*u 3)*((1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+9.5*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.5035+1.362*(u 4-0.5)+15.67*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3)))+0.994*(1-2*u 2)*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![420,140,20,5,1]
  let b := 242
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := hr 2
  have p3 := p1.mul p2
  have p4 := p0.scale 0x186a0
  have p5 := p4.lift 2
  have p6 := p5.sub p3 (by decide +kernel)
  have p7 := p5.sub p2 (by decide +kernel)
  have p8 := p6.mul p7
  have p9 := QR.atom (x:=t) (s:=s) (b:=b) 51 100 0.51 (by norm_num)
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 497 500 0.994 (by norm_num)
  have p11 := hr 1
  have p12 := p10.mul p11
  have p13 := p9.scale 0x7a120
  have p14 := p13.lift 1
  have p15 := p14.sub p12 (by decide +kernel)
  have p16 := p2.mul p15
  have p17 := hr 3
  have p18 := p16.mul p17
  have p19 := p8.scale 0x2faf080
  have p20 := p19.lift 1
  have p21 := p20.lift 3
  have p22 := p18.lift 2
  have p23 := p21.add p22 (by decide +kernel)
  have p24 := p7.mul p7
  have p25 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p26 := p25.mul p2
  have p27 := hr 4
  have p28 := p26.mul p27
  have p29 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p30 := p29.mul p2
  have p31 := p30.mul p11
  have p32 := p31.mul p17
  have p33 := p28.scale 0xc350
  have p34 := p33.lift 1
  have p35 := p34.lift 3
  have p36 := p32.lift 4
  have p37 := p35.add p36 (by decide +kernel)
  have p38 := p26.mul p2
  have p39 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p40 := p39.scale 0x2710
  have p41 := p40.lift 1
  have p42 := p41.add p11 (by decide +kernel)
  have p43 := p38.mul p42
  have p44 := p43.mul p17
  have p45 := p37.scale 0x30d40
  have p46 := p45.lift 2
  have p47 := p44.lift 4
  have p48 := p46.add p47 (by decide +kernel)
  have p49 := QR.atom (x:=t) (s:=s) (b:=b) 19 2 9.5 (by norm_num)
  have p50 := p4.lift 4
  have p51 := p50.sub p27 (by decide +kernel)
  have p52 := p49.mul p51
  have p53 := hr 0
  have p54 := p53.mul p51
  have p55 := p52.mul p54
  have p56 := p55.mul p54
  have p57 := p48.scale 0x7d0
  have p58 := p57.lift 0
  have p59 := p58.lift 0
  have p60 := p59.lift 4
  have p61 := p60.lift 4
  have p62 := p56.lift 1
  have p63 := p62.lift 2
  have p64 := p63.lift 2
  have p65 := p64.lift 3
  have p66 := p61.add p65 (by decide +kernel)
  have p67 := QR.atom (x:=t) (s:=s) (b:=b) 0x3ef 0x7d0 0.5035 (by norm_num)
  have p68 := p67.scale 0x1388
  have p69 := p68.lift 2
  have p70 := p26.add p69 (by decide +kernel)
  have p71 := QR.atom (x:=t) (s:=s) (b:=b) 681 500 1.362 (by norm_num)
  have p72 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p73 := p72.scale 0xc350
  have p74 := p73.lift 4
  have p75 := p27.sub p74 (by decide +kernel)
  have p76 := p71.mul p75
  have p77 := p70.scale 5
  have p78 := p77.lift 4
  have p79 := p76.lift 2
  have p80 := p78.add p79 (by decide +kernel)
  have p81 := QR.atom (x:=t) (s:=s) (b:=b) 0x61f 100 15.67 (by norm_num)
  have p82 := p75.mul p75
  have p83 := p82.mul p75
  have p84 := p81.mul p83
  have p85 := p80.scale 0x77359400
  have p86 := p85.lift 4
  have p87 := p86.lift 4
  have p88 := p84.lift 2
  have p89 := p87.add p88 (by decide +kernel)
  have p90 := p54.mul p89
  have p91 := p66.scale 50
  have p92 := p91.lift 4
  have p93 := p90.lift 0
  have p94 := p93.lift 1
  have p95 := p94.lift 2
  have p96 := p95.lift 3
  have p97 := p92.sub p96 (by decide +kernel)
  have p98 := p24.mul p97
  have p99 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p100 := p99.mul p7
  have p101 := p100.mul p2
  have p102 := p101.mul p2
  have p103 := p17.mul p17
  have p104 := p17.scale 0x186a0
  have p105 := p104.lift 3
  have p106 := p103.sub p105 (by decide +kernel)
  have p107 := p102.mul p106
  have p108 := p98.lift 3
  have p109 := p107.scale 0xba43b7400
  have p110 := p109.lift 0
  have p111 := p110.lift 0
  have p112 := p111.lift 1
  have p113 := p112.lift 2
  have p114 := p113.lift 4
  have p115 := p114.lift 4
  have p116 := p115.lift 4
  have p117 := p116.lift 4
  have p118 := p108.add p117 (by decide +kernel)
  have p119 := p2.mul p17
  have p120 := p7.scale 0x186a0
  have p121 := p120.lift 3
  have p122 := p121.sub p119 (by decide +kernel)
  have p123 := p122.mul p122
  have p124 := p54.mul p123
  have p125 := p124.scale 0x989680
  have p126 := p125.lift 0
  have p127 := p126.lift 1
  have p128 := p127.lift 2
  have p129 := p128.lift 2
  have p130 := p129.lift 4
  have p131 := p130.lift 4
  have p132 := p131.lift 4
  have p133 := p118.sub p132 (by decide +kernel)
  have p134 := p23.mul p133
  have p135 := p10.mul p6
  have p136 := p4.lift 3
  have p137 := p136.add p17 (by decide +kernel)
  have p138 := p2.mul p137
  have p139 := p27.scale 0x186a0
  have p140 := p139.lift 2
  have p141 := p140.lift 3
  have p142 := p138.lift 4
  have p143 := p141.sub p142 (by decide +kernel)
  have p144 := p7.mul p143
  have p145 := p2.mul p11
  have p146 := p144.lift 1
  have p147 := p145.scale 0x186a0
  have p148 := p147.lift 2
  have p149 := p148.lift 3
  have p150 := p149.lift 4
  have p151 := p146.sub p150 (by decide +kernel)
  have p152 := p2.mul p6
  have p153 := p152.mul p11
  have p154 := p153.mul p137
  have p155 := p151.scale 0x186a0
  have p156 := p154.lift 4
  have p157 := p155.sub p156 (by decide +kernel)
  have p158 := p135.mul p157
  have p159 := p158.mul p157
  have p160 := p159.scale 0x989680
  have p161 := p160.lift 0
  have p162 := p161.lift 0
  have p163 := p162.lift 2
  have p164 := p163.lift 3
  have p165 := p164.lift 4
  have p166 := p165.lift 4
  have p167 := p134.add p166 (by decide +kernel)
  refine p167.yes (m:=0x4ec) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=420) rfl ?_
  refine Grid.next (n:=140) rfl ?_
  refine Grid.next (n:=20) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def check4 (B : Block 5) (n : ℕ) :=
  if n=0 then berry40 B else berry41 B && berry42 B

lemma sound4 (u : Fin 5 → ℝ) (B : Block 5) (n : ℕ) (h : Inside 0x186a0 B u)
    (ok : check4 B n = true) : yes field4 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)) := by
  unfold check4 at ok
  split at ok
  · exact Or.inl (berry40_ok u B h ok)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  exact Or.inr ⟨berry41_ok u B h a,berry42_ok u B h b⟩

def tree40 : Tree 5 :=
  (Bits.readTree 13 0x21084000140186a0400d8030d404019c0493e1610840001400c35061000050030d418420000a00dbbab0000500249f180002800c350804c00186a08064803d092809580493e280c68030d4080df0061a80c21080002800f420801b00124f8c000140061a861080002800f420801b00124f8c00014013d6160000a011558508000280061a8801b000c3508095802ab9ac2100005000c351003600186a1006700493e502820030d4180000400aae5400c80061a84000200493ea01160061a82000100186a500e40030d4503c30061a8103ef00c3501041b0061a85063600c3505)

lemma checked40 : tree40.run check4 ![(0,0x186a0),(0x7530,0xa028),(0x1518,0x16fb),(0,0),(0,0x186a0)] = true := by decide +kernel

def tree41 : Tree 5 :=
  (Bits.readTree 12 0x8000286021620018870ea4200004030d40400020249f0b0840001404f589610840001412b129000d804c4b560000a02ab9820130027ac4b00005039fbc400fa05b8d848000280927c080c680aae62c00014030d40600001010c8e58000283e8fa240000201b774a00640fa3e8800bc0249f02011401e848b08000281cfde2001b02dc6c2420000100dbba5003200f4245006307d1f4400008030d40c20000a00c3502006c0b71b08023c0186a02058a0249f0a09c013d620900c35018000281cfde2000040249f14017816e361200c3503000008055732c000140e7ef1210030d41840001400c350400d80e7ef1001fc02ab99402c00186a0600001007a1250032039fbc480186a0c20000a0061a830000502932e484000140061a8400d80a4cb90018800c350402fc01e849404840e7ef1005a80186a0407d00249f140d7c16e36100ea0030d4060030d42003a073f78800920061a8200ea00c350200010030d4500ce05b8d8400fa00c350101260061a8505b009eb10405f900c3505)

lemma checked41 : tree41.run check4 ![(0,0x186a0),(0x7530,0xa028),(0x1518,0x16fb),(0x186a0,0x124f80),(0,0x186a0)] = true := by decide +kernel

def tree42 : Tree 5 :=
  (Bits.readTree 1 0x100c3505)

lemma checked42 : tree42.run (fun B _ => berry40 B) ![(0,0x186a0),(0x7530,0xa028),(0x1518,0x16fb),(0x124f80,0x124f80),(0,0x186a0)] = true := by decide +kernel

theorem good4 : Good field4 := by
  refine ⟨by norm_num [field4],by norm_num [field4],by norm_num [field4],by norm_num [field4],
    by norm_num [field4],by norm_num [field4],?_⟩
  intro d h E s x ld ud nh uh ns us nx ux
  obtain ⟨t,⟨nt,ut⟩,ht⟩ := affine_unit (u:=0) (v:=1-s) (y:=x) ⟨nx,ux⟩
  rw [show x=t*(1-s) by linarith only [ht]]
  norm_num [field4] at ld ud nh uh
  constructor
  · intro e ue
    rcases e with rfl|e
    · have ok : Inside 0x186a0 ![(0,0x186a0),(0x7530,0xa028),(0x1518,0x16fb),(0,0),(0,0x186a0)] ![t,h,d,0,s] := by
        intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
      simpa using Tree.good (P:=fun u => yes field4 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
        sound4 _ ok checked40
    have ok : Inside 0x186a0 ![(0,0x186a0),(0x7530,0xa028),(0x1518,0x16fb),(0x186a0,0x124f80),(0,0x186a0)] ![t,h,d,E,s] := by
      intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us,e,ue]
    simpa using Tree.good (P:=fun u => yes field4 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
      sound4 _ ok checked41
  have ok : Inside 0x186a0 ![(0,0x186a0),(0x7530,0xa028),(0x1518,0x16fb),(0x124f80,0x124f80),(0,0x186a0)] ![t,h,d,12,s] := by
    intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
  simpa using Tree.good (P:=fun u => 0 ≤ poly field4 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
    (f:=fun B _ => berry40 B) (fun u B _ h => berry40_ok u B h) _ ok checked42


def berry50 (B : Block 5) : Bool :=
  let b := 168
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 15 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 15
  let a4 := a3.minus a1
  let a5 := a4.times a4
  let a6 := IntWord.const 79
  let a7 := a6.times a1
  let a8 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a9 := a7.times a8
  let a10 := IntWord.const 47
  let a11 := a10.times a1
  let a12 := IntWord.aff b 75 (B 1).1 (B 1).2
  let a13 := a11.times a12
  let a14 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a15 := a13.times a14
  let a16 := a9.times (IntWord.const 0xc350)
  let a17 := a16.bump b 75
  let a18 := a17.bump b 5
  let a19 := a15.bump b 1
  let a20 := a18.plus a19
  let a21 := a7.times a1
  let a22 := IntWord.const 17
  let a23 := a22.times (IntWord.const 0x2710)
  let a24 := a23.bump b 75
  let a25 := a24.plus a12
  let a26 := a21.times a25
  let a27 := a26.times a14
  let a28 := a20.times (IntWord.const 0x30d40)
  let a29 := a28.bump b 15
  let a30 := a27.bump b 1
  let a31 := a29.plus a30
  let a32 := IntWord.const 19
  let a33 := a2.bump b 1
  let a34 := a33.minus a8
  let a35 := a32.times a34
  let a36 := IntWord.aff b 150 (B 0).1 (B 0).2
  let a37 := a36.times a34
  let a38 := a35.times a37
  let a39 := a38.times a37
  let a40 := a31.times (IntWord.const 0x7d0)
  let a41 := a40.bump b 150
  let a42 := a41.bump b 150
  let a43 := a42.bump b 1
  let a44 := a43.bump b 1
  let a45 := a39.bump b 75
  let a46 := a45.bump b 15
  let a47 := a46.bump b 15
  let a48 := a47.bump b 5
  let a49 := a44.plus a48
  let a50 := IntWord.const 0x26ab
  let a51 := a50.times (IntWord.const 500)
  let a52 := a51.bump b 15
  let a53 := a7.plus a52
  let a54 := IntWord.const 363
  let a55 := IntWord.const 1
  let a56 := a55.times (IntWord.const 0xc350)
  let a57 := a56.bump b 1
  let a58 := a8.minus a57
  let a59 := a54.times a58
  let a60 := a53.times (IntWord.const 5)
  let a61 := a60.bump b 1
  let a62 := a59.times (IntWord.const 2)
  let a63 := a62.bump b 15
  let a64 := a61.plus a63
  let a65 := IntWord.const 0x5ed
  let a66 := a58.times a58
  let a67 := a66.times a58
  let a68 := a65.times a67
  let a69 := a64.times (IntWord.const 0x77359400)
  let a70 := a69.bump b 1
  let a71 := a70.bump b 1
  let a72 := a68.bump b 15
  let a73 := a71.plus a72
  let a74 := a37.times a73
  let a75 := a49.times (IntWord.const 50)
  let a76 := a75.bump b 1
  let a77 := a74.bump b 150
  let a78 := a77.bump b 75
  let a79 := a78.bump b 15
  let a80 := a79.bump b 5
  let a81 := a76.minus a80
  let a82 := a5.times a81
  let a83 := IntWord.const 17
  let a84 := a83.times a4
  let a85 := a84.times a1
  let a86 := a85.times a1
  let a87 := a14.times a14
  let a88 := a14.times (IntWord.const 0x186a0)
  let a89 := a88.bump b 5
  let a90 := a87.minus a89
  let a91 := a86.times a90
  let a92 := a82.bump b 5
  let a93 := a91.times (IntWord.const 0xba43b7400)
  let a94 := a93.bump b 150
  let a95 := a94.bump b 150
  let a96 := a95.bump b 75
  let a97 := a96.bump b 15
  let a98 := a97.bump b 1
  let a99 := a98.bump b 1
  let a100 := a99.bump b 1
  let a101 := a100.bump b 1
  let a102 := a92.plus a101
  let a103 := a1.times a14
  let a104 := a4.times (IntWord.const 0x186a0)
  let a105 := a104.bump b 5
  let a106 := a105.minus a103
  let a107 := a106.times a106
  let a108 := a37.times a107
  let a109 := a108.times (IntWord.const 0x989680)
  let a110 := a109.bump b 150
  let a111 := a110.bump b 75
  let a112 := a111.bump b 15
  let a113 := a112.bump b 15
  let a114 := a113.bump b 1
  let a115 := a114.bump b 1
  let a116 := a115.bump b 1
  let a117 := a102.minus a116
  IntWord.pass b 450 a117

lemma berry50_ok : Proves 5 0x186a0 berry50 (fun u => 0 ≤ (1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+9.5*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.49495+1.452*(u 4-0.5)+15.17*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![150,75,15,5,1]
  let b := 168
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := p4.mul p4
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p7 := p6.mul p1
  have p8 := hr 4
  have p9 := p7.mul p8
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p11 := p10.mul p1
  have p12 := hr 1
  have p13 := p11.mul p12
  have p14 := hr 3
  have p15 := p13.mul p14
  have p16 := p9.scale 0xc350
  have p17 := p16.lift 1
  have p18 := p17.lift 3
  have p19 := p15.lift 4
  have p20 := p18.add p19 (by decide +kernel)
  have p21 := p7.mul p1
  have p22 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p23 := p22.scale 0x2710
  have p24 := p23.lift 1
  have p25 := p24.add p12 (by decide +kernel)
  have p26 := p21.mul p25
  have p27 := p26.mul p14
  have p28 := p20.scale 0x30d40
  have p29 := p28.lift 2
  have p30 := p27.lift 4
  have p31 := p29.add p30 (by decide +kernel)
  have p32 := QR.atom (x:=t) (s:=s) (b:=b) 19 2 9.5 (by norm_num)
  have p33 := p2.lift 4
  have p34 := p33.sub p8 (by decide +kernel)
  have p35 := p32.mul p34
  have p36 := hr 0
  have p37 := p36.mul p34
  have p38 := p35.mul p37
  have p39 := p38.mul p37
  have p40 := p31.scale 0x7d0
  have p41 := p40.lift 0
  have p42 := p41.lift 0
  have p43 := p42.lift 4
  have p44 := p43.lift 4
  have p45 := p39.lift 1
  have p46 := p45.lift 2
  have p47 := p46.lift 2
  have p48 := p47.lift 3
  have p49 := p44.add p48 (by decide +kernel)
  have p50 := QR.atom (x:=t) (s:=s) (b:=b) 0x26ab 0x4e20 0.49495 (by norm_num)
  have p51 := p50.scale 500
  have p52 := p51.lift 2
  have p53 := p7.add p52 (by decide +kernel)
  have p54 := QR.atom (x:=t) (s:=s) (b:=b) 363 250 1.452 (by norm_num)
  have p55 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p56 := p55.scale 0xc350
  have p57 := p56.lift 4
  have p58 := p8.sub p57 (by decide +kernel)
  have p59 := p54.mul p58
  have p60 := p53.scale 5
  have p61 := p60.lift 4
  have p62 := p59.scale 2
  have p63 := p62.lift 2
  have p64 := p61.add p63 (by decide +kernel)
  have p65 := QR.atom (x:=t) (s:=s) (b:=b) 0x5ed 100 15.17 (by norm_num)
  have p66 := p58.mul p58
  have p67 := p66.mul p58
  have p68 := p65.mul p67
  have p69 := p64.scale 0x77359400
  have p70 := p69.lift 4
  have p71 := p70.lift 4
  have p72 := p68.lift 2
  have p73 := p71.add p72 (by decide +kernel)
  have p74 := p37.mul p73
  have p75 := p49.scale 50
  have p76 := p75.lift 4
  have p77 := p74.lift 0
  have p78 := p77.lift 1
  have p79 := p78.lift 2
  have p80 := p79.lift 3
  have p81 := p76.sub p80 (by decide +kernel)
  have p82 := p5.mul p81
  have p83 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p84 := p83.mul p4
  have p85 := p84.mul p1
  have p86 := p85.mul p1
  have p87 := p14.mul p14
  have p88 := p14.scale 0x186a0
  have p89 := p88.lift 3
  have p90 := p87.sub p89 (by decide +kernel)
  have p91 := p86.mul p90
  have p92 := p82.lift 3
  have p93 := p91.scale 0xba43b7400
  have p94 := p93.lift 0
  have p95 := p94.lift 0
  have p96 := p95.lift 1
  have p97 := p96.lift 2
  have p98 := p97.lift 4
  have p99 := p98.lift 4
  have p100 := p99.lift 4
  have p101 := p100.lift 4
  have p102 := p92.add p101 (by decide +kernel)
  have p103 := p1.mul p14
  have p104 := p4.scale 0x186a0
  have p105 := p104.lift 3
  have p106 := p105.sub p103 (by decide +kernel)
  have p107 := p106.mul p106
  have p108 := p37.mul p107
  have p109 := p108.scale 0x989680
  have p110 := p109.lift 0
  have p111 := p110.lift 1
  have p112 := p111.lift 2
  have p113 := p112.lift 2
  have p114 := p113.lift 4
  have p115 := p114.lift 4
  have p116 := p115.lift 4
  have p117 := p102.sub p116 (by decide +kernel)
  refine p117.yes (m:=450) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=150) rfl ?_
  refine Grid.next (n:=75) rfl ?_
  refine Grid.next (n:=15) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def berry51 (B : Block 5) : Bool :=
  let b := 89
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 4 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 4
  let a4 := a3.minus a1
  let a5 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a6 := IntWord.aff b 2 (B 3).1 (B 3).2
  let a7 := a2.bump b 2
  let a8 := a7.plus a6
  let a9 := a1.times a8
  let a10 := a5.times (IntWord.const 0x186a0)
  let a11 := a10.bump b 4
  let a12 := a11.bump b 2
  let a13 := a9.bump b 1
  let a14 := a12.minus a13
  let a15 := a4.times a14
  let a16 := IntWord.aff b 12 (B 1).1 (B 1).2
  let a17 := a1.times a16
  let a18 := a15.bump b 12
  let a19 := a17.times (IntWord.const 0x186a0)
  let a20 := a19.bump b 4
  let a21 := a20.bump b 2
  let a22 := a21.bump b 1
  let a23 := a18.minus a22
  let a24 := IntWord.const 2
  let a25 := a24.times a1
  let a26 := a3.minus a25
  let a27 := a1.times a26
  let a28 := a27.times a16
  let a29 := a28.times a8
  let a30 := a23.times (IntWord.const 0x186a0)
  let a31 := a29.bump b 1
  let a32 := a30.minus a31
  IntWord.pass b 24 a32

lemma berry51_ok : Proves 5 0x186a0 berry51 (fun u => 0 ≤ (1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3)) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![24,12,4,2,1]
  let b := 89
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 2
  have p2 := p0.scale 0x186a0
  have p3 := p2.lift 2
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := hr 4
  have p6 := hr 3
  have p7 := p2.lift 3
  have p8 := p7.add p6 (by decide +kernel)
  have p9 := p1.mul p8
  have p10 := p5.scale 0x186a0
  have p11 := p10.lift 2
  have p12 := p11.lift 3
  have p13 := p9.lift 4
  have p14 := p12.sub p13 (by decide +kernel)
  have p15 := p4.mul p14
  have p16 := hr 1
  have p17 := p1.mul p16
  have p18 := p15.lift 1
  have p19 := p17.scale 0x186a0
  have p20 := p19.lift 2
  have p21 := p20.lift 3
  have p22 := p21.lift 4
  have p23 := p18.sub p22 (by decide +kernel)
  have p24 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p25 := p24.mul p1
  have p26 := p3.sub p25 (by decide +kernel)
  have p27 := p1.mul p26
  have p28 := p27.mul p16
  have p29 := p28.mul p8
  have p30 := p23.scale 0x186a0
  have p31 := p29.lift 4
  have p32 := p30.sub p31 (by decide +kernel)
  refine p32.yes (m:=24) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=24) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def berry52 (B : Block 5) : Bool :=
  let b := 239
  let a0 := IntWord.const 1
  let a1 := IntWord.const 2
  let a2 := IntWord.aff b 20 (B 2).1 (B 2).2
  let a3 := a1.times a2
  let a4 := a0.times (IntWord.const 0x186a0)
  let a5 := a4.bump b 20
  let a6 := a5.minus a3
  let a7 := a5.minus a2
  let a8 := a6.times a7
  let a9 := IntWord.const 51
  let a10 := IntWord.const 101
  let a11 := IntWord.aff b 140 (B 1).1 (B 1).2
  let a12 := a10.times a11
  let a13 := a9.times (IntWord.const 0x186a0)
  let a14 := a13.bump b 140
  let a15 := a14.minus a12
  let a16 := a2.times a15
  let a17 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a18 := a16.times a17
  let a19 := a8.times (IntWord.const 0x989680)
  let a20 := a19.bump b 140
  let a21 := a20.bump b 5
  let a22 := a18.bump b 20
  let a23 := a21.plus a22
  let a24 := a7.times a7
  let a25 := IntWord.const 79
  let a26 := a25.times a2
  let a27 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a28 := a26.times a27
  let a29 := IntWord.const 47
  let a30 := a29.times a2
  let a31 := a30.times a11
  let a32 := a31.times a17
  let a33 := a28.times (IntWord.const 0xc350)
  let a34 := a33.bump b 140
  let a35 := a34.bump b 5
  let a36 := a32.bump b 1
  let a37 := a35.plus a36
  let a38 := a26.times a2
  let a39 := IntWord.const 17
  let a40 := a39.times (IntWord.const 0x2710)
  let a41 := a40.bump b 140
  let a42 := a41.plus a11
  let a43 := a38.times a42
  let a44 := a43.times a17
  let a45 := a37.times (IntWord.const 0x30d40)
  let a46 := a45.bump b 20
  let a47 := a44.bump b 1
  let a48 := a46.plus a47
  let a49 := IntWord.const 19
  let a50 := a4.bump b 1
  let a51 := a50.minus a27
  let a52 := a49.times a51
  let a53 := IntWord.aff b 420 (B 0).1 (B 0).2
  let a54 := a53.times a51
  let a55 := a52.times a54
  let a56 := a55.times a54
  let a57 := a48.times (IntWord.const 0x7d0)
  let a58 := a57.bump b 420
  let a59 := a58.bump b 420
  let a60 := a59.bump b 1
  let a61 := a60.bump b 1
  let a62 := a56.bump b 140
  let a63 := a62.bump b 20
  let a64 := a63.bump b 20
  let a65 := a64.bump b 5
  let a66 := a61.plus a65
  let a67 := IntWord.const 0x26ab
  let a68 := a67.times (IntWord.const 500)
  let a69 := a68.bump b 20
  let a70 := a26.plus a69
  let a71 := IntWord.const 363
  let a72 := IntWord.const 1
  let a73 := a72.times (IntWord.const 0xc350)
  let a74 := a73.bump b 1
  let a75 := a27.minus a74
  let a76 := a71.times a75
  let a77 := a70.times (IntWord.const 5)
  let a78 := a77.bump b 1
  let a79 := a76.times (IntWord.const 2)
  let a80 := a79.bump b 20
  let a81 := a78.plus a80
  let a82 := IntWord.const 0x5ed
  let a83 := a75.times a75
  let a84 := a83.times a75
  let a85 := a82.times a84
  let a86 := a81.times (IntWord.const 0x77359400)
  let a87 := a86.bump b 1
  let a88 := a87.bump b 1
  let a89 := a85.bump b 20
  let a90 := a88.plus a89
  let a91 := a54.times a90
  let a92 := a66.times (IntWord.const 50)
  let a93 := a92.bump b 1
  let a94 := a91.bump b 420
  let a95 := a94.bump b 140
  let a96 := a95.bump b 20
  let a97 := a96.bump b 5
  let a98 := a93.minus a97
  let a99 := a24.times a98
  let a100 := IntWord.const 17
  let a101 := a100.times a7
  let a102 := a101.times a2
  let a103 := a102.times a2
  let a104 := a17.times a17
  let a105 := a17.times (IntWord.const 0x186a0)
  let a106 := a105.bump b 5
  let a107 := a104.minus a106
  let a108 := a103.times a107
  let a109 := a99.bump b 5
  let a110 := a108.times (IntWord.const 0xba43b7400)
  let a111 := a110.bump b 420
  let a112 := a111.bump b 420
  let a113 := a112.bump b 140
  let a114 := a113.bump b 20
  let a115 := a114.bump b 1
  let a116 := a115.bump b 1
  let a117 := a116.bump b 1
  let a118 := a117.bump b 1
  let a119 := a109.plus a118
  let a120 := a2.times a17
  let a121 := a7.times (IntWord.const 0x186a0)
  let a122 := a121.bump b 5
  let a123 := a122.minus a120
  let a124 := a123.times a123
  let a125 := a54.times a124
  let a126 := a125.times (IntWord.const 0x989680)
  let a127 := a126.bump b 420
  let a128 := a127.bump b 140
  let a129 := a128.bump b 20
  let a130 := a129.bump b 20
  let a131 := a130.bump b 1
  let a132 := a131.bump b 1
  let a133 := a132.bump b 1
  let a134 := a119.minus a133
  let a135 := a23.times a134
  let a136 := a10.times a6
  let a137 := a4.bump b 5
  let a138 := a137.plus a17
  let a139 := a2.times a138
  let a140 := a27.times (IntWord.const 0x186a0)
  let a141 := a140.bump b 20
  let a142 := a141.bump b 5
  let a143 := a139.bump b 1
  let a144 := a142.minus a143
  let a145 := a7.times a144
  let a146 := a2.times a11
  let a147 := a145.bump b 140
  let a148 := a146.times (IntWord.const 0x186a0)
  let a149 := a148.bump b 20
  let a150 := a149.bump b 5
  let a151 := a150.bump b 1
  let a152 := a147.minus a151
  let a153 := a2.times a6
  let a154 := a153.times a11
  let a155 := a154.times a138
  let a156 := a152.times (IntWord.const 0x186a0)
  let a157 := a155.bump b 1
  let a158 := a156.minus a157
  let a159 := a136.times a158
  let a160 := a159.times a158
  let a161 := a160.times (IntWord.const 0x989680)
  let a162 := a161.bump b 420
  let a163 := a162.bump b 420
  let a164 := a163.bump b 20
  let a165 := a164.bump b 5
  let a166 := a165.bump b 1
  let a167 := a166.bump b 1
  let a168 := a135.plus a167
  IntWord.pass b 0x4ec a168

lemma berry52_ok : Proves 5 0x186a0 berry52 (fun u => 0 ≤ ((1-2*u 2)*(1-u 2)+u 2*(0.51-1.01*u 1)*u 3)*((1-u 2)*(1-u 2)*(0.79*u 2*u 4+0.94*u 2*u 1*u 3+0.79*u 2*u 2*(1.7+u 1)*u 3+9.5*(1-u 4)*(u 0*(1-u 4))*(u 0*(1-u 4))-u 0*(1-u 4)*(0.79*u 2+0.49495+1.452*(u 4-0.5)+15.17*((u 4-0.5)*(u 4-0.5)*(u 4-0.5))))+0.85*(1-u 2)*u 2*u 2*(u 3*u 3-u 3)-u 0*(1-u 4)*((1-u 2-u 2*u 3)*(1-u 2-u 2*u 3)))+1.01*(1-2*u 2)*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))*((1-u 2)*(u 4-u 2*(1+u 3))-u 2*u 1-u 2*(1-2*u 2)*u 1*(1+u 3))) := by
  intro u B hx hc
  let s : Fin 5 → ℕ := ![420,140,20,5,1]
  let b := 239
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p2 := hr 2
  have p3 := p1.mul p2
  have p4 := p0.scale 0x186a0
  have p5 := p4.lift 2
  have p6 := p5.sub p3 (by decide +kernel)
  have p7 := p5.sub p2 (by decide +kernel)
  have p8 := p6.mul p7
  have p9 := QR.atom (x:=t) (s:=s) (b:=b) 51 100 0.51 (by norm_num)
  have p10 := QR.atom (x:=t) (s:=s) (b:=b) 101 100 1.01 (by norm_num)
  have p11 := hr 1
  have p12 := p10.mul p11
  have p13 := p9.scale 0x186a0
  have p14 := p13.lift 1
  have p15 := p14.sub p12 (by decide +kernel)
  have p16 := p2.mul p15
  have p17 := hr 3
  have p18 := p16.mul p17
  have p19 := p8.scale 0x989680
  have p20 := p19.lift 1
  have p21 := p20.lift 3
  have p22 := p18.lift 2
  have p23 := p21.add p22 (by decide +kernel)
  have p24 := p7.mul p7
  have p25 := QR.atom (x:=t) (s:=s) (b:=b) 79 100 0.79 (by norm_num)
  have p26 := p25.mul p2
  have p27 := hr 4
  have p28 := p26.mul p27
  have p29 := QR.atom (x:=t) (s:=s) (b:=b) 47 50 0.94 (by norm_num)
  have p30 := p29.mul p2
  have p31 := p30.mul p11
  have p32 := p31.mul p17
  have p33 := p28.scale 0xc350
  have p34 := p33.lift 1
  have p35 := p34.lift 3
  have p36 := p32.lift 4
  have p37 := p35.add p36 (by decide +kernel)
  have p38 := p26.mul p2
  have p39 := QR.atom (x:=t) (s:=s) (b:=b) 17 10 1.7 (by norm_num)
  have p40 := p39.scale 0x2710
  have p41 := p40.lift 1
  have p42 := p41.add p11 (by decide +kernel)
  have p43 := p38.mul p42
  have p44 := p43.mul p17
  have p45 := p37.scale 0x30d40
  have p46 := p45.lift 2
  have p47 := p44.lift 4
  have p48 := p46.add p47 (by decide +kernel)
  have p49 := QR.atom (x:=t) (s:=s) (b:=b) 19 2 9.5 (by norm_num)
  have p50 := p4.lift 4
  have p51 := p50.sub p27 (by decide +kernel)
  have p52 := p49.mul p51
  have p53 := hr 0
  have p54 := p53.mul p51
  have p55 := p52.mul p54
  have p56 := p55.mul p54
  have p57 := p48.scale 0x7d0
  have p58 := p57.lift 0
  have p59 := p58.lift 0
  have p60 := p59.lift 4
  have p61 := p60.lift 4
  have p62 := p56.lift 1
  have p63 := p62.lift 2
  have p64 := p63.lift 2
  have p65 := p64.lift 3
  have p66 := p61.add p65 (by decide +kernel)
  have p67 := QR.atom (x:=t) (s:=s) (b:=b) 0x26ab 0x4e20 0.49495 (by norm_num)
  have p68 := p67.scale 500
  have p69 := p68.lift 2
  have p70 := p26.add p69 (by decide +kernel)
  have p71 := QR.atom (x:=t) (s:=s) (b:=b) 363 250 1.452 (by norm_num)
  have p72 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p73 := p72.scale 0xc350
  have p74 := p73.lift 4
  have p75 := p27.sub p74 (by decide +kernel)
  have p76 := p71.mul p75
  have p77 := p70.scale 5
  have p78 := p77.lift 4
  have p79 := p76.scale 2
  have p80 := p79.lift 2
  have p81 := p78.add p80 (by decide +kernel)
  have p82 := QR.atom (x:=t) (s:=s) (b:=b) 0x5ed 100 15.17 (by norm_num)
  have p83 := p75.mul p75
  have p84 := p83.mul p75
  have p85 := p82.mul p84
  have p86 := p81.scale 0x77359400
  have p87 := p86.lift 4
  have p88 := p87.lift 4
  have p89 := p85.lift 2
  have p90 := p88.add p89 (by decide +kernel)
  have p91 := p54.mul p90
  have p92 := p66.scale 50
  have p93 := p92.lift 4
  have p94 := p91.lift 0
  have p95 := p94.lift 1
  have p96 := p95.lift 2
  have p97 := p96.lift 3
  have p98 := p93.sub p97 (by decide +kernel)
  have p99 := p24.mul p98
  have p100 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p101 := p100.mul p7
  have p102 := p101.mul p2
  have p103 := p102.mul p2
  have p104 := p17.mul p17
  have p105 := p17.scale 0x186a0
  have p106 := p105.lift 3
  have p107 := p104.sub p106 (by decide +kernel)
  have p108 := p103.mul p107
  have p109 := p99.lift 3
  have p110 := p108.scale 0xba43b7400
  have p111 := p110.lift 0
  have p112 := p111.lift 0
  have p113 := p112.lift 1
  have p114 := p113.lift 2
  have p115 := p114.lift 4
  have p116 := p115.lift 4
  have p117 := p116.lift 4
  have p118 := p117.lift 4
  have p119 := p109.add p118 (by decide +kernel)
  have p120 := p2.mul p17
  have p121 := p7.scale 0x186a0
  have p122 := p121.lift 3
  have p123 := p122.sub p120 (by decide +kernel)
  have p124 := p123.mul p123
  have p125 := p54.mul p124
  have p126 := p125.scale 0x989680
  have p127 := p126.lift 0
  have p128 := p127.lift 1
  have p129 := p128.lift 2
  have p130 := p129.lift 2
  have p131 := p130.lift 4
  have p132 := p131.lift 4
  have p133 := p132.lift 4
  have p134 := p119.sub p133 (by decide +kernel)
  have p135 := p23.mul p134
  have p136 := p10.mul p6
  have p137 := p4.lift 3
  have p138 := p137.add p17 (by decide +kernel)
  have p139 := p2.mul p138
  have p140 := p27.scale 0x186a0
  have p141 := p140.lift 2
  have p142 := p141.lift 3
  have p143 := p139.lift 4
  have p144 := p142.sub p143 (by decide +kernel)
  have p145 := p7.mul p144
  have p146 := p2.mul p11
  have p147 := p145.lift 1
  have p148 := p146.scale 0x186a0
  have p149 := p148.lift 2
  have p150 := p149.lift 3
  have p151 := p150.lift 4
  have p152 := p147.sub p151 (by decide +kernel)
  have p153 := p2.mul p6
  have p154 := p153.mul p11
  have p155 := p154.mul p138
  have p156 := p152.scale 0x186a0
  have p157 := p155.lift 4
  have p158 := p156.sub p157 (by decide +kernel)
  have p159 := p136.mul p158
  have p160 := p159.mul p158
  have p161 := p160.scale 0x989680
  have p162 := p161.lift 0
  have p163 := p162.lift 0
  have p164 := p163.lift 2
  have p165 := p164.lift 3
  have p166 := p165.lift 4
  have p167 := p166.lift 4
  have p168 := p135.add p167 (by decide +kernel)
  refine p168.yes (m:=0x4ec) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=420) rfl ?_
  refine Grid.next (n:=140) rfl ?_
  refine Grid.next (n:=20) rfl ?_
  refine Grid.next (n:=5) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _

def check5 (B : Block 5) (n : ℕ) :=
  if n=0 then berry50 B else berry51 B && berry52 B

lemma sound5 (u : Fin 5 → ℝ) (B : Block 5) (n : ℕ) (h : Inside 0x186a0 B u)
    (ok : check5 B n = true) : yes field5 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)) := by
  unfold check5 at ok
  split at ok
  · exact Or.inl (berry50_ok u B h ok)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  exact Or.inr ⟨berry51_ok u B h a,berry52_ok u B h b⟩

def tree50 : Tree 5 :=
  (Bits.readTree 11 0x4210800028030d40801b0061a80803380927c2c2108000280186a0c20000a0061a830840001400927c61080002800f420801b00124f880338036eeac000140061a8403e800c350404ac01e849406340249f1407bc0186a040880030d406108400014007a10400d800927c60000a0030d4308000280124f8c20000a00186a2006c0030d42013000aae6b084000140030d4400d80061a84019c0124f9407bc00c35060030d42003a0061a82000100186a500760030d4502c20061a8102ee00c3501031a0061a85059700c3505)

lemma checked50 : tree50.run check5 ![(0,0x186a0),(0xa028,0xb5a4),(0x1518,0x16fb),(0,0),(0,0x186a0)] = true := by decide +kernel

def tree51 : Tree 5 :=
  (Bits.readTree 12 0x80aae62800040493e161080002809eb12c210800028256252001b009896ac000140557304026004f58960000a073f78801f40b71b09000050124f81018d0155cc5800028061a80c0000202191cb0000507d1f440000807a122c20000a073f788006c0b71b090000507d1f440000807a122c20000a00c3502006c0b71b0801800186a0203bc0249f0a07f213d620900005039fbc4000080493e2802f02dc6c240186a060000100aae658000281cfde2420000a0061a82006c073f78800c400c35030000502932e40000803d092802f01cfde24000140a4cb920000a05265c800620061a83000008036eea8019014997240001408339d000c40a4cb90017400c3504039c01e849406840e7ef1007340186a040a0c0249f140e8016e36100fa4030d4060030d42003a0061a820092073f78800ea00c350200010030d4500ce05b8d8400fa00c350101260061a8505f109eb104061d00c3505)

lemma checked51 : tree51.run check5 ![(0,0x186a0),(0xa028,0xb5a4),(0x1518,0x16fb),(0x186a0,0x124f80),(0,0x186a0)] = true := by decide +kernel

def tree52 : Tree 5 :=
  (Bits.readTree 1 0x100c3505)

lemma checked52 : tree52.run (fun B _ => berry50 B) ![(0,0x186a0),(0xa028,0xb5a4),(0x1518,0x16fb),(0x124f80,0x124f80),(0,0x186a0)] = true := by decide +kernel

theorem good5 : Good field5 := by
  refine ⟨by norm_num [field5],by norm_num [field5],by norm_num [field5],by norm_num [field5],
    by norm_num [field5],by norm_num [field5],?_⟩
  intro d h E s x ld ud nh uh ns us nx ux
  obtain ⟨t,⟨nt,ut⟩,ht⟩ := affine_unit (u:=0) (v:=1-s) (y:=x) ⟨nx,ux⟩
  rw [show x=t*(1-s) by linarith only [ht]]
  norm_num [field5] at ld ud nh uh
  constructor
  · intro e ue
    rcases e with rfl|e
    · have ok : Inside 0x186a0 ![(0,0x186a0),(0xa028,0xb5a4),(0x1518,0x16fb),(0,0),(0,0x186a0)] ![t,h,d,0,s] := by
        intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
      simpa using Tree.good (P:=fun u => yes field5 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
        sound5 _ ok checked50
    have ok : Inside 0x186a0 ![(0,0x186a0),(0xa028,0xb5a4),(0x1518,0x16fb),(0x186a0,0x124f80),(0,0x186a0)] ![t,h,d,E,s] := by
      intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us,e,ue]
    simpa using Tree.good (P:=fun u => yes field5 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
      sound5 _ ok checked51
  have ok : Inside 0x186a0 ![(0,0x186a0),(0xa028,0xb5a4),(0x1518,0x16fb),(0x124f80,0x124f80),(0,0x186a0)] ![t,h,d,12,s] := by
    intro i;fin_cases i <;> norm_num <;> constructor <;> linarith only [nt,ut,ld,ud,nh,uh,ns,us]
  simpa using Tree.good (P:=fun u => 0 ≤ poly field5 (u 2) (u 1) (u 3) (u 4) (u 0*(1-u 4)))
    (f:=fun B _ => berry50 B) (fun u B _ h => berry50_ok u B h) _ ok checked52


def berry60 (B : Block 5) : Bool :=
  let b := 167
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 15 (B 2).1 (B 2).2
  let a2 := a0.times (IntWord.const 0x186a0)
  let a3 := a2.bump b 15
  let a4 := a3.minus a1
  let a5 := a4.times a4
  let a6 := IntWord.const 79
  let a7 := a6.times a1
  let a8 := IntWord.aff b 1 (B 4).1 (B 4).2
  let a9 := a7.times a8
  let a10 := IntWord.const 47
  let a11 := a10.times a1
  let a12 := IntWord.aff b 75 (B 1).1 (B 1).2
  let a13 := a11.times a12
  let a14 := IntWord.aff b 5 (B 3).1 (B 3).2
  let a15 := a13.times a14
  let a16 := a9.times (IntWord.const 0xc350)
  let a17 := a16.bump b 75
  let a18 := a17.bump b 5
  let a19 := a15.bump b 1
  let a20 := a18.plus a19
  let a21 := a7.times a1
  let a22 := IntWord.const 17
  let a23 := a22.times (IntWord.const 0x2710)
  let a24 := a23.bump b 75
  let a25 := a24.plus a12
  let a26 := a21.times a25
  let a27 := a26.times a14
  let a28 := a20.times (IntWord.const 0x30d40)
  let a29 := a28.bump b 15
  let a30 := a27.bump b 1
  let a31 := a29.plus a30
  let a32 := IntWord.const 19
  let a33 := a2.bump b 1
  let a34 := a33.minus a8
  let a35 := a32.times a34
  let a36 := IntWord.aff b 150 (B 0).1 (B 0).2
  let a37 := a36.times a34
  let a38 := a35.times a37
  let a39 := a38.times a37
  let a40 := a31.times (IntWord.const 0x7d0)
  let a41 := a40.bump b 150
  let a42 := a41.bump b 150
  let a43 := a42.bump b 1
  let a44 := a43.bump b 1
  let a45 := a39.bump b 75
  let a46 := a45.bump b 15
  let a47 := a46.bump b 15
  let a48 := a47.bump b 5
  let a49 := a44.plus a48
  let a50 := IntWord.const 0x4cab
  let a51 := a50.times (IntWord.const 250)
  let a52 := a51.bump b 15
  let a53 := a7.plus a52
  let a54 := IntWord.const 379
  let a55 := IntWord.const 1
  let a56 := a55.times (IntWord.const 0xc350)
  let a57 := a56.bump b 1
  let a58 := a8.minus a57
  let a59 := a54.times a58
  let a60 := a53.times (IntWord.const 5)
  let a61 := a60.bump b 1
  let a62 := a59.times (IntWord.const 2)
  let a63 := a62.bump b 15
  let a64 := a61.plus a63
  let a65 := IntWord.const 369
  let a66 := a58.times a58
  let a67 := a66.times a58
  let a68 := a65.times a67
  let a69 := a64.times (IntWord.const 0x1dcd6500)
  let a70 := a69.bump b 1
  let a71 := a70.bump b 1
  let a72 := a68.bump b 15
  let a73 := a71.plus a72
  let a74 := a37.times a73
  let a75 := a49.times (IntWord.const 25)
  let a76 := a75.bump b 1
  let a77 := a74.times (IntWord.const 2)
  let a78 := a77.bump b 150
  let a79 := a78.bump b 75
  let a80 := a79.bump b 15
  let a81 := a80.bump b 5
  let a82 := a76.minus a81
  let a83 := a5.times a82
  let a84 := IntWord.const 17
  let a85 := a84.times a4
  let a86 := a85.times a1
  let a87 := a86.times a1
  let a88 := a14.times a14
  let a89 := a14.times (IntWord.const 0x186a0)
  let a90 := a89.bump b 5
  let a91 := a88.minus a90
  let a92 := a87.times a91
  let a93 := a83.bump b 5
  let a94 := a92.times (IntWord.const 0x5d21dba00)
  let a95 := a94.bump b 150
  let a96 := a95.bump b 150
  let a97 := a96.bump b 75
  let a98 := a97.bump b 15
  let a99 := a98.bump b 1
  let a100 := a99.bump b 1
  let a101 := a100.bump b 1
  let a102 := a101.bump b 1
  let a103 := a93.plus a102
  let a104 := a1.times a14
  let a105 := a4.times (IntWord.const 0x186a0)
  let a106 := a105.bump b 5
  let a107 := a106.minus a104
  let a108 := a107.times a107
  let a109 := a37.times a108
  let a110 := a109.times (IntWord.const 0x4c4b40)
  let a111 := a110.bump b 150
  let a112 := a111.bump b 75
  let a113 := a112.bump b 15
  let a114 := a113.bump b 15
  let a115 := a114.bump b 1
  let a116 := a115.bump b 1
  let a117 := a116.bump b 1
  let a118 := a103.minus a117
  IntWord.pass b 450 a118

end Setting
end
end Cutset.Sage
end Packet617
end Bounty
