import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K18
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K17
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K03
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K00
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K14
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd55x0
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd55x1
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K13
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.S1x19
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.S1x20
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.S1x21
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K04
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K11
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K05
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K07
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K08
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MEngine
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MEngineB
section
noncomputable section
namespace CutSound.Inst55G
def D55 : PDesc.PDesc := ⟨41900, 1400020, 157594, 710711, 435374, 0, 2, 472782, 2604915, 5, 29, 9, 27, 9, 27, 81, 25,
  1090, 939034, 781441, 623848, 466256, 308662, 151070, 939033, 781439, 623845, 466252, 308657, 151064, 270, 290⟩
theorem N55 : PDesc.NumOK D55 where
  R0 := by decide
  n2 := by decide
  lmn := by decide
  p02 := by decide
  rt2 := by decide
  a01 := by decide
  hlo := by decide
  hhi := by decide
  hs0 := by decide
  wG2 := by decide
  w2 := by decide
  bG2 := by decide
  fsG1 := by decide +kernel
  fsG0 := by decide +kernel
  ft0 := by decide
  hTW := by decide
  hT5 := by decide +kernel
  o3 := by decide
  o4 := by decide
  o5 := by decide
  o6 := by decide
  o7 := by decide
  o75 := by decide
  hlb := by decide
  hlbG := by decide
  hlb2 := by decide
  hlbG2 := by decide
theorem X55 : PDesc.PCtx 55 D55 Pilot.Check95.p55 where
  pq := rfl
  pR := rfl
  pM := rfl
  pa0 := rfl
  pn := rfl
  pn1 := rfl
  phs := rfl
  pm := by decide +kernel
  pbs := by decide +kernel
theorem TF55 : CompG.TabFacts 55 D55.hs CMap55.t LinQG55.kd where
  res := CMap55.res
  mul := CMap55.mul
  kds := LinQG55.kds
  chk := LinQG55.chk
  orth := PagesL1b.orth_ofK Pilot.LinTTestB.orth55
  dvd := LinQG55.dvd
theorem TC55 : PWordG.TabCtx 55 CMap55.t CMap55.pm CMap55.ck Pilot.Q55.cfg where
  res := CMap55.res
  tabk := CMap55.tab
  cfgk := CMap55.cfgok
  dvd := LinQG55.dvd
  odd := by decide
theorem W55 : CompG.WordCtx 55 D55 CMap55.t LinQG55.kd CMap55.pm CMap55.ck Pilot.Q55.cfg
    (fun x : Pilot.SegBox Pilot.Q55.sg => x.1) (fun x => x.2.2.2.1) (fun x => x.2.2.2.2.val) 125700 1000000001 20
    S1G55.segs (Pilot.WordsP.hsOf Pilot.Q55.rs) (Pilot.S55.l18 ++ Pilot.S55.l19) where
  TF := TF55
  TC := TC55
  WC := Glue55.WC55
  C := Glue55.FC55
  hR3 := by decide
  hcap := by decide +kernel
  N := N55
theorem JF55 : CompG.JFacts D55 Pilot.Check95.p55 CMap55.t LinQG55.kd where
  hJ := by decide +kernel
  J0 := by decide +kernel
  k0 := by decide +kernel
  lb0 := by decide +kernel
  w0 := by decide +kernel
  b0 := by decide +kernel
  pos0 := rfl
  lbj := by decide +kernel
  wj := by decide +kernel
  bj := by decide +kernel
theorem htc55 : CompG.tabC Pilot.Check95.p55 = CMap55.t := by
  have h : Pilot.Check95.p55.slot = Pilot.Check95.p55.t.sl := by
    decide +kernel
  exact CompG.tabC_self h
theorem hslot55 : ∀ x < Pilot.Check95.p55.t.nc, Pilot.Check95.p55.slot.getD x 0 < Pilot.Check95.p55.hs := by
  decide +kernel
theorem hJ8 : Pilot.Check95.p55.t.J = 8 := by
  decide +kernel
theorem len55 (o : List Pilot.Check95.WR) : (Pilot.Check95.p55.outs o).length = Pilot.Check95.p55.t.J := by
  have h1 : (Pilot.Check95.p55.outs o).length = 8 := rfl
  rw [h1, hJ8]
def g78 : Pilot.CheckP.CXSg := ⟨false, false, true, true, true, false, false, false, true, true, false, true, true,
  true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
def g56 : Pilot.CheckP.CXSg := ⟨true, true, true, true, true, false, true, false, true, true, true, true, true, false,
  true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
theorem outs0 (o : List Pilot.Check95.WR) : (Pilot.Check95.p55.outs o).getD 0 [] =
    (o.getD 1 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstU D55.hs D55.wG D55.m2 D55.m3 D55.m4 D55.m5 D55.m6 D55.m7
      (fun cu => Pilot.CheckP.bodyGT D55.hs D55.wG D55.bG D55.TW D55.wG D55.t2 D55.t3 D55.t4 D55.t5 D55.t6 D55.t7 cu
        (o.getD 1 ⟨0, 0, 0, 0, 0⟩) (o.getD 0 ⟨0, 0, 0, 0, 0⟩) (fun _ F => F)) := rfl
theorem outs1 (o : List Pilot.Check95.WR) : (Pilot.Check95.p55.outs o).getD 1 [] =
    (o.getD 7 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.NodesPK.evenL (Pilot.ChainH.cstS D55.hs D55.w D55.m2 D55.m3 D55.m4 D55.m5
      D55.m6 D55.m7 (fun cs => Pilot.CheckP.bodyCX false 0 D55.hs D55.w cs g78 (o.getD 7 ⟨0, 0, 0, 0, 0⟩) (o.getD 8
      ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.bias2 cs F))) := rfl
theorem outs2 (o : List Pilot.Check95.WR) : (Pilot.Check95.p55.outs o).getD (1 + 1) [] =
    (o.getD 8 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.NodesPK.oddL (Pilot.ChainH.cstS D55.hs D55.w D55.m2 D55.m3 D55.m4 D55.m5
      D55.m6 D55.m7 (fun cs => Pilot.CheckP.bodyCX false 0 D55.hs D55.w cs g78 (o.getD 7 ⟨0, 0, 0, 0, 0⟩) (o.getD 8
      ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.bias2 cs F))) := rfl
theorem outs3 (o : List Pilot.Check95.WR) : (Pilot.Check95.p55.outs o).getD 3 [] =
    (o.getD 4 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstS D55.hs D55.w D55.m2 D55.m3 D55.m4 D55.m5 D55.m6 D55.m7
      (fun cs => Pilot.CheckP.bodyR 0 D55.hs D55.w cs false (o.getD 4 ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.fixR
      cs true true F)) := rfl
theorem outs4 (o : List Pilot.Check95.WR) : (Pilot.Check95.p55.outs o).getD 4 [] =
    (o.getD 5 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.NodesPK.evenL (Pilot.ChainH.cstS D55.hs D55.w D55.m2 D55.m3 D55.m4 D55.m5
      D55.m6 D55.m7 (fun cs => Pilot.CheckP.bodyCX false 0 D55.hs D55.w cs g56 (o.getD 5 ⟨0, 0, 0, 0, 0⟩) (o.getD 6
      ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.bias2 cs F))) := rfl
theorem outs5 (o : List Pilot.Check95.WR) : (Pilot.Check95.p55.outs o).getD (4 + 1) [] =
    (o.getD 6 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.NodesPK.oddL (Pilot.ChainH.cstS D55.hs D55.w D55.m2 D55.m3 D55.m4 D55.m5
      D55.m6 D55.m7 (fun cs => Pilot.CheckP.bodyCX false 0 D55.hs D55.w cs g56 (o.getD 5 ⟨0, 0, 0, 0, 0⟩) (o.getD 6
      ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.bias2 cs F))) := rfl
theorem outs6 (o : List Pilot.Check95.WR) : (Pilot.Check95.p55.outs o).getD 6 [] =
    (o.getD 2 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstS D55.hs D55.w D55.m2 D55.m3 D55.m4 D55.m5 D55.m6 D55.m7
      (fun cs => Pilot.CheckP.bodyR 0 D55.hs D55.w cs true (o.getD 2 ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.fixR cs
      false true F)) := rfl
theorem outs7 (o : List Pilot.Check95.WR) : (Pilot.Check95.p55.outs o).getD 7 [] =
    (o.getD 3 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstS D55.hs D55.w D55.m2 D55.m3 D55.m4 D55.m5 D55.m6 D55.m7
      (fun cs => Pilot.CheckP.bodyR 0 D55.hs D55.w cs false (o.getD 3 ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.fixR
      cs false false F)) := rfl
theorem eG : (Pilot.Q55.o55.getD 1 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D55.hs D55.wG D55.fsG D55.n D55.lm D55.p0 D55.rt 0 0 true [Pilot.Fw55.f0.val],
     Pilot.WordsP.wordB D55.hs D55.wG D55.fsG D55.n D55.lm D55.p0 D55.rt 1 0 true [Pilot.Fw55.f0.val],
     Pilot.WordsP.wordB D55.hs D55.wG D55.fsG D55.n D55.lm D55.p0 D55.rt 2 0 true [Pilot.Fw55.f0.val],
     Pilot.WordsP.wordB D55.hs D55.wG D55.fsG D55.n D55.lm D55.p0 D55.rt 3 0 true [Pilot.Fw55.f0.val],
     Pilot.WordsP.wordB D55.hs D55.wG D55.fsG D55.n D55.lm D55.p0 D55.rt 4 0 true [Pilot.Fw55.f0.val]⟩ := rfl
theorem eT : (Pilot.Q55.o55.getD 0 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.Words9.kind D55.ft D55.n D55.lm 0 Pilot.Fw55.fT.val,
     Pilot.Words9.kind D55.ft D55.n D55.lm 1 Pilot.Fw55.fT.val,
     Pilot.Words9.kind D55.ft D55.n D55.lm 2 Pilot.Fw55.fT.val,
     Pilot.Words9.kind D55.ft D55.n D55.lm 3 Pilot.Fw55.fT.val,
     Pilot.Words9.kind D55.ft D55.n D55.lm 4 Pilot.Fw55.fT.val⟩ := rfl
theorem e7 : (Pilot.Q55.o55.getD 7 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D55.hs D55.w D55.fs D55.n D55.lm D55.p0 D55.rt 0 1 g78.P0r [Pilot.Fw55.f6.val],
     Pilot.WordsP.wordB D55.hs D55.w D55.fs D55.n D55.lm D55.p0 D55.rt 1 1 g78.Wr [Pilot.Fw55.f6.val],
     Pilot.WordsP.wordB D55.hs D55.w D55.fs D55.n D55.lm D55.p0 D55.rt 2 1 g78.Rr [Pilot.Fw55.f6.val],
     Pilot.WordsP.wordB D55.hs D55.w D55.fs D55.n D55.lm D55.p0 D55.rt 3 1 g78.Ar [Pilot.Fw55.f6.val],
     Pilot.WordsP.wordB D55.hs D55.w D55.fs D55.n D55.lm D55.p0 D55.rt 4 1 g78.Mr [Pilot.Fw55.f6.val]⟩ := rfl
theorem e8 : (Pilot.Q55.o55.getD 8 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D55.hs D55.w D55.fs D55.n D55.lm D55.p0 D55.rt 0 1 g78.P0i [Pilot.Fw55.f7.val],
     Pilot.WordsP.wordB D55.hs D55.w D55.fs D55.n D55.lm D55.p0 D55.rt 1 1 g78.Wi [Pilot.Fw55.f7.val],
     Pilot.WordsP.wordB D55.hs D55.w D55.fs D55.n D55.lm D55.p0 D55.rt 2 1 g78.Ri [Pilot.Fw55.f7.val],
     Pilot.WordsP.wordB D55.hs D55.w D55.fs D55.n D55.lm D55.p0 D55.rt 3 1 g78.Ai [Pilot.Fw55.f7.val],
     Pilot.WordsP.wordB D55.hs D55.w D55.fs D55.n D55.lm D55.p0 D55.rt 4 1 g78.Mi [Pilot.Fw55.f7.val]⟩ := rfl
theorem e4 : (Pilot.Q55.o55.getD 4 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D55.hs D55.w D55.fs D55.n D55.lm D55.p0 D55.rt 0 1 true [Pilot.Fw55.f3.val],
     Pilot.WordsP.wordB D55.hs D55.w D55.fs D55.n D55.lm D55.p0 D55.rt 1 1 true [Pilot.Fw55.f3.val],
     Pilot.WordsP.wordB D55.hs D55.w D55.fs D55.n D55.lm D55.p0 D55.rt 2 1 false [Pilot.Fw55.f3.val],
     Pilot.WordsP.wordB D55.hs D55.w D55.fs D55.n D55.lm D55.p0 D55.rt 3 1 true [Pilot.Fw55.f3.val],
     Pilot.WordsP.wordB D55.hs D55.w D55.fs D55.n D55.lm D55.p0 D55.rt 4 1 true [Pilot.Fw55.f3.val]⟩ := rfl
theorem e5 : (Pilot.Q55.o55.getD 5 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D55.hs D55.w D55.fs D55.n D55.lm D55.p0 D55.rt 0 1 g56.P0r [Pilot.Fw55.f4.val],
     Pilot.WordsP.wordB D55.hs D55.w D55.fs D55.n D55.lm D55.p0 D55.rt 1 1 g56.Wr [Pilot.Fw55.f4.val],
     Pilot.WordsP.wordB D55.hs D55.w D55.fs D55.n D55.lm D55.p0 D55.rt 2 1 g56.Rr [Pilot.Fw55.f4.val],
     Pilot.WordsP.wordB D55.hs D55.w D55.fs D55.n D55.lm D55.p0 D55.rt 3 1 g56.Ar [Pilot.Fw55.f4.val],
     Pilot.WordsP.wordB D55.hs D55.w D55.fs D55.n D55.lm D55.p0 D55.rt 4 1 g56.Mr [Pilot.Fw55.f4.val]⟩ := rfl
theorem e6 : (Pilot.Q55.o55.getD 6 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D55.hs D55.w D55.fs D55.n D55.lm D55.p0 D55.rt 0 1 g56.P0i [Pilot.Fw55.f5.val],
     Pilot.WordsP.wordB D55.hs D55.w D55.fs D55.n D55.lm D55.p0 D55.rt 1 1 g56.Wi [Pilot.Fw55.f5.val],
     Pilot.WordsP.wordB D55.hs D55.w D55.fs D55.n D55.lm D55.p0 D55.rt 2 1 g56.Ri [Pilot.Fw55.f5.val],
     Pilot.WordsP.wordB D55.hs D55.w D55.fs D55.n D55.lm D55.p0 D55.rt 3 1 g56.Ai [Pilot.Fw55.f5.val],
     Pilot.WordsP.wordB D55.hs D55.w D55.fs D55.n D55.lm D55.p0 D55.rt 4 1 g56.Mi [Pilot.Fw55.f5.val]⟩ := rfl
theorem e2 : (Pilot.Q55.o55.getD 2 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D55.hs D55.w D55.fs D55.n D55.lm D55.p0 D55.rt 0 1 true [Pilot.Fw55.f1.val],
     Pilot.WordsP.wordB D55.hs D55.w D55.fs D55.n D55.lm D55.p0 D55.rt 1 1 false [Pilot.Fw55.f1.val],
     Pilot.WordsP.wordB D55.hs D55.w D55.fs D55.n D55.lm D55.p0 D55.rt 2 1 false [Pilot.Fw55.f1.val],
     Pilot.WordsP.wordB D55.hs D55.w D55.fs D55.n D55.lm D55.p0 D55.rt 3 1 true [Pilot.Fw55.f1.val],
     Pilot.WordsP.wordB D55.hs D55.w D55.fs D55.n D55.lm D55.p0 D55.rt 4 1 false [Pilot.Fw55.f1.val]⟩ := rfl
theorem e3 : (Pilot.Q55.o55.getD 3 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D55.hs D55.w D55.fs D55.n D55.lm D55.p0 D55.rt 0 1 false [Pilot.Fw55.f2.val],
     Pilot.WordsP.wordB D55.hs D55.w D55.fs D55.n D55.lm D55.p0 D55.rt 1 1 false [Pilot.Fw55.f2.val],
     Pilot.WordsP.wordB D55.hs D55.w D55.fs D55.n D55.lm D55.p0 D55.rt 2 1 true [Pilot.Fw55.f2.val],
     Pilot.WordsP.wordB D55.hs D55.w D55.fs D55.n D55.lm D55.p0 D55.rt 3 1 false [Pilot.Fw55.f2.val],
     Pilot.WordsP.wordB D55.hs D55.w D55.fs D55.n D55.lm D55.p0 D55.rt 4 1 false [Pilot.Fw55.f2.val]⟩ := rfl
structure Box55 : Prop where
  hG : Pilot.ChainH.cstU 5 29 939034 781441 623848 466256 308662 151070 (fun cu =>
    Pilot.CheckP.bodyGT 5 29 25 81 29 939033 781439 623845 466252 308657 151064 cu
      (Pilot.Q55.o55.getD 1 ⟨0, 0, 0, 0, 0⟩) (Pilot.Q55.o55.getD 0 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true
  ok78 : ChainCXS.okOf23 false 0 5 27 g78 (Pilot.Q55.o55.getD 7 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q55.o55.getD 8 ⟨0, 0, 0, 0, 0⟩) = true
  okA78 : ChainCXS.okOfA false 0 5 27 g78 (Pilot.Q55.o55.getD 7 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q55.o55.getD 8 ⟨0, 0, 0, 0, 0⟩) = true
  pos4 : (Pilot.Q55.o55.getD 4 ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true
  ok56 : ChainCXS.okOf23 false 0 5 27 g56 (Pilot.Q55.o55.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q55.o55.getD 6 ⟨0, 0, 0, 0, 0⟩) = true
  okA56 : ChainCXS.okOfA false 0 5 27 g56 (Pilot.Q55.o55.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q55.o55.getD 6 ⟨0, 0, 0, 0, 0⟩) = true
  pos2 : (Pilot.Q55.o55.getD 2 ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true
  pos3 : (Pilot.Q55.o55.getD 3 ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true
theorem lit55 : S1I.TLit 81 29 ⟨939033, 781439, 623845, 466252, 308657, 151064⟩ :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by
   norm_num⟩
theorem link55 : ChainLink.LinkLen ⟨939034, 781441, 623848, 466256, 308662, 151070⟩ ⟨939033, 781439, 623845, 466252,
    308657, 151064⟩ :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by
   norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem hG (B : Box55) : Pilot.ChainH.cstU D55.hs D55.wG D55.m2 D55.m3 D55.m4 D55.m5 D55.m6 D55.m7 (fun cu =>
    Pilot.CheckP.bodyGT D55.hs D55.wG D55.bG D55.TW D55.wG D55.t2 D55.t3 D55.t4 D55.t5 D55.t6 D55.t7 cu
      (Pilot.Q55.o55.getD 1 ⟨0, 0, 0, 0, 0⟩) (Pilot.Q55.o55.getD 0 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true :=
  B.hG
def cs0 : Pilot.ChainH.CS := Pilot.ChainH.cstS 0 0 0 0 0 0 0 0 (fun cs => cs)
theorem k78 (B : Box55) : ChainCXS.okOf23 false 0 D55.hs D55.w g78 (Pilot.Q55.o55.getD 7 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q55.o55.getD 8 ⟨0, 0, 0, 0, 0⟩) = true :=
  B.ok78
theorem kA78 (B : Box55) : ChainCXS.okOfA false 0 D55.hs D55.w g78 (Pilot.Q55.o55.getD 7 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q55.o55.getD 8 ⟨0, 0, 0, 0, 0⟩) = true :=
  B.okA78
theorem b78 (B : Box55) : Pilot.ChainH.cstS D55.hs D55.w D55.m2 D55.m3 D55.m4 D55.m5 D55.m6 D55.m7 (fun cs =>
    Pilot.CheckP.bodyCX23 false 0 D55.hs D55.w cs g78 (Pilot.Q55.o55.getD 7 ⟨0, 0, 0, 0, 0⟩)
      (Pilot.Q55.o55.getD 8 ⟨0, 0, 0, 0, 0⟩) (fun ok _ _ _ _ => ok)) = true :=
  (BoxG.box23_ok D55.hs D55.w D55.m2 D55.m3 D55.m4 D55.m5 D55.m6 D55.m7 g78
    (Pilot.Q55.o55.getD 7 ⟨0, 0, 0, 0, 0⟩) (Pilot.Q55.o55.getD 8 ⟨0, 0, 0, 0, 0⟩)).trans (k78 B)
theorem bA78 (B : Box55) : Pilot.CheckP.bodyCX47 false 0 D55.hs D55.w cs0 g78 (Pilot.Q55.o55.getD 7 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q55.o55.getD 8 ⟨0, 0, 0, 0, 0⟩) 0 0 (fun ok _ => ok) = true :=
  (BoxG.okA_eq D55.hs D55.w cs0 g78 (Pilot.Q55.o55.getD 7 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q55.o55.getD 8 ⟨0, 0, 0, 0, 0⟩) 0 0).trans (kA78 B)
theorem x4 (B : Box55) : Pilot.ChainH.cstS D55.hs D55.w D55.m2 D55.m3 D55.m4 D55.m5 D55.m6 D55.m7 (fun cs =>
    Pilot.CheckP.bodyR 0 D55.hs D55.w cs false (Pilot.Q55.o55.getD 4 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true :=
  (BoxG.boxR_ok D55.hs D55.w D55.m2 D55.m3 D55.m4 D55.m5 D55.m6 D55.m7 false
    (Pilot.Q55.o55.getD 4 ⟨0, 0, 0, 0, 0⟩)).trans B.pos4
theorem k56 (B : Box55) : ChainCXS.okOf23 false 0 D55.hs D55.w g56 (Pilot.Q55.o55.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q55.o55.getD 6 ⟨0, 0, 0, 0, 0⟩) = true :=
  B.ok56
theorem kA56 (B : Box55) : ChainCXS.okOfA false 0 D55.hs D55.w g56 (Pilot.Q55.o55.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q55.o55.getD 6 ⟨0, 0, 0, 0, 0⟩) = true :=
  B.okA56
theorem b56 (B : Box55) : Pilot.ChainH.cstS D55.hs D55.w D55.m2 D55.m3 D55.m4 D55.m5 D55.m6 D55.m7 (fun cs =>
    Pilot.CheckP.bodyCX23 false 0 D55.hs D55.w cs g56 (Pilot.Q55.o55.getD 5 ⟨0, 0, 0, 0, 0⟩)
      (Pilot.Q55.o55.getD 6 ⟨0, 0, 0, 0, 0⟩) (fun ok _ _ _ _ => ok)) = true :=
  (BoxG.box23_ok D55.hs D55.w D55.m2 D55.m3 D55.m4 D55.m5 D55.m6 D55.m7 g56
    (Pilot.Q55.o55.getD 5 ⟨0, 0, 0, 0, 0⟩) (Pilot.Q55.o55.getD 6 ⟨0, 0, 0, 0, 0⟩)).trans (k56 B)
theorem bA56 (B : Box55) : Pilot.CheckP.bodyCX47 false 0 D55.hs D55.w cs0 g56 (Pilot.Q55.o55.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q55.o55.getD 6 ⟨0, 0, 0, 0, 0⟩) 0 0 (fun ok _ => ok) = true :=
  (BoxG.okA_eq D55.hs D55.w cs0 g56 (Pilot.Q55.o55.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q55.o55.getD 6 ⟨0, 0, 0, 0, 0⟩) 0 0).trans (kA56 B)
theorem x2 (B : Box55) : Pilot.ChainH.cstS D55.hs D55.w D55.m2 D55.m3 D55.m4 D55.m5 D55.m6 D55.m7 (fun cs =>
    Pilot.CheckP.bodyR 0 D55.hs D55.w cs true (Pilot.Q55.o55.getD 2 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true :=
  (BoxG.boxR_ok D55.hs D55.w D55.m2 D55.m3 D55.m4 D55.m5 D55.m6 D55.m7 true
    (Pilot.Q55.o55.getD 2 ⟨0, 0, 0, 0, 0⟩)).trans B.pos2
theorem x3 (B : Box55) : Pilot.ChainH.cstS D55.hs D55.w D55.m2 D55.m3 D55.m4 D55.m5 D55.m6 D55.m7 (fun cs =>
    Pilot.CheckP.bodyR 0 D55.hs D55.w cs false (Pilot.Q55.o55.getD 3 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true :=
  (BoxG.boxR_ok D55.hs D55.w D55.m2 D55.m3 D55.m4 D55.m5 D55.m6 D55.m7 false
    (Pilot.Q55.o55.getD 3 ⟨0, 0, 0, 0, 0⟩)).trans B.pos3
set_option maxHeartbeats 1000000 in
theorem g55 (B : Box55) : CompG.CompOK Pilot.Check95.p55 Pilot.Q55.o55 (CompG.dT 55 D55 CMap55.t LinQG55.kd W55.TF)
    0 ∧
    CompG.GInfo 55 D55 CMap55.t LinQG55.kd W55.TF :=
  CompG.g_ok (o := Pilot.Q55.o55) (us := Pilot.Q55.us) (i0 := 0) (pre0 := 0) (F0 := Pilot.Fw55.f0.val)
    (FT := Pilot.Fw55.fT.val) W55 X55 JF55 Glue55.T55 Glue55.perm55 (outs0 Pilot.Q55.o55) eG eT rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw55.f0.property
    (by decide +kernel) Pilot.Fw55.fT.property lit55 link55 (hG B)
set_option maxHeartbeats 1000000 in
theorem p12 (B : Box55) : CompG.CompOK Pilot.Check95.p55 Pilot.Q55.o55 (CompG.dT 55 D55 CMap55.t LinQG55.kd W55.TF)
    1 ∧
    CompG.CompOK Pilot.Check95.p55 Pilot.Q55.o55 (CompG.dT 55 D55 CMap55.t LinQG55.kd W55.TF) (1 + 1) :=
  CompG.pair_ok (o := Pilot.Q55.o55) (j := 1) (e := 7) (e' := 8) (i := 6) (i' := 7) (pre := 820)
    (pre' := 955) (F := Pilot.Fw55.f6.val) (F' := Pilot.Fw55.f7.val) (g := g78) W55 X55 JF55 (g55 B).2
    (outs1 Pilot.Q55.o55) (outs2 Pilot.Q55.o55) e7 e8 (by decide +kernel) (by norm_num) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw55.f6.property
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw55.f7.property (b78 B) (bA78 B)
    rfl rfl
set_option maxHeartbeats 1000000 in
theorem r3 (B : Box55) : CompG.CompOK Pilot.Check95.p55 Pilot.Q55.o55 (CompG.dT 55 D55 CMap55.t LinQG55.kd W55.TF)
    3 :=
  CompG.real_ok (o := Pilot.Q55.o55) (j := 3) (e := 4) (i := 3) (pre := 415) (F := Pilot.Fw55.f3.val)
    (s0 := true) (sw := true) (sr := false) (sa := true) (sm := true) W55 X55 JF55 (g55 B).2
    (outs3 Pilot.Q55.o55) e4 rfl (by decide +kernel) (by norm_num) (by decide +kernel) rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel) Pilot.Fw55.f3.property (x4 B) rfl
set_option maxHeartbeats 1000000 in
theorem p45 (B : Box55) : CompG.CompOK Pilot.Check95.p55 Pilot.Q55.o55 (CompG.dT 55 D55 CMap55.t LinQG55.kd W55.TF)
    4 ∧
    CompG.CompOK Pilot.Check95.p55 Pilot.Q55.o55 (CompG.dT 55 D55 CMap55.t LinQG55.kd W55.TF) (4 + 1) :=
  CompG.pair_ok (o := Pilot.Q55.o55) (j := 4) (e := 5) (e' := 6) (i := 4) (i' := 5) (pre := 550)
    (pre' := 685) (F := Pilot.Fw55.f4.val) (F' := Pilot.Fw55.f5.val) (g := g56) W55 X55 JF55 (g55 B).2
    (outs4 Pilot.Q55.o55) (outs5 Pilot.Q55.o55) e5 e6 (by decide +kernel) (by norm_num) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw55.f4.property
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw55.f5.property (b56 B) (bA56 B)
    rfl rfl
set_option maxHeartbeats 1000000 in
theorem r6 (B : Box55) : CompG.CompOK Pilot.Check95.p55 Pilot.Q55.o55 (CompG.dT 55 D55 CMap55.t LinQG55.kd W55.TF)
    6 :=
  EisG.real_okN (o := Pilot.Q55.o55) (j := 6) (e := 2) (s0 := true) (sw := false) (sr := false) (sa := true) (sm := false)
    (negPW := true) W55 X55 JF55 (g55 B).2 (outs6 Pilot.Q55.o55)
    (EisG.crep_of W55 (j := 6) (i := 1) (pre := 145) (F := Pilot.Fw55.f1.val) e2 (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw55.f1.property)
    rfl (by decide +kernel) (by norm_num) (by decide +kernel) (x2 B) rfl
set_option maxHeartbeats 1000000 in
theorem r7 (B : Box55) : CompG.CompOK Pilot.Check95.p55 Pilot.Q55.o55 (CompG.dT 55 D55 CMap55.t LinQG55.kd W55.TF)
    7 :=
  CompG.real_ok (o := Pilot.Q55.o55) (j := 7) (e := 3) (i := 2) (pre := 280) (F := Pilot.Fw55.f2.val)
    (s0 := false) (sw := false) (sr := true) (sa := false) (sm := false) W55 X55 JF55 (g55 B).2
    (outs7 Pilot.Q55.o55) e3 rfl (by decide +kernel) (by norm_num) (by decide +kernel) rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel) Pilot.Fw55.f2.property (x3 B) rfl
theorem lowCert55_of (hN : BridgeP.NodeSoundP Pilot.Check95.p55 Pilot.Q55.o55 305) (B : Box55) : LowCert 55 := by
  refine CompG.lowCert_of X55 N55 W55.TF htc55 W55.WC (by decide) LongQ55.longCert hN hslot55
    (len55 Pilot.Q55.o55) ?_
  intro j hj
  rw [hJ8] at hj
  interval_cases j
  · exact (g55 B).1
  · exact (p12 B).1
  · exact (p12 B).2
  · exact (r3 B)
  · exact (p45 B).1
  · exact (p45 B).2
  · exact (r6 B)
  · exact (r7 B)
theorem lowCert55 {Kc KA : ℕ} (C : NdG.NdCtx 55 Pilot.Check95.p55 Pilot.LinT.t55 Pilot.Nd55.pP ThrQ55.P Kc KA)
    (hrec : ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      BridgeP.LanesOKP Pilot.Check95.p55 (Pilot.Check95.p55.outs Pilot.Q55.o55) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < Pilot.LinT.t55.J,
        NdG.RecP Pilot.Check95.p55 Pilot.Q55.o55 Pilot.Nd55.pP Pilot.Nd55.XsP k j)
    (B : Box55) : LowCert 55 :=
  lowCert55_of (Inst55R1.nodeSound55_r C hrec) B
end CutSound.Inst55G
end
end
section
noncomputable section
namespace CutSound.SplitGX
theorem extW1_lt {lb hs w nW c E F : ℕ} (h3w : 3 * w ≤ 128) (hF : F < 2^(lb * (c + nW)))
    (hE : (lb * nW + 256 * hs) * 1 ≤ E) : Pilot.CheckP.extW lb hs w nW [c] [F] < 2^E := by
  have hb : ∀ j, j < [c].length → j < [F].length → [F].getD j 0 >>> (lb * [c].getD j 0) < 2^(lb * nW) := by
    intro j hj _
    have hj1 : j < 1 := hj
    obtain rfl : j = 0 := by omega
    show F >>> (lb * c) < 2^(lb * nW)
    exact SplitG.shr_lt hF rfl
  have hmin : min [c].length [F].length = 1 := rfl
  have h1 := SplitG.extW_lt (hs := hs) h3w hb
  rw [hmin] at h1
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hE)
theorem fldAt_recB2_2 {E K X a c : ℕ} (hX : X < 2^E) (ha : a < 2^K) (hc : c < 2^K) :
    Pilot.CheckP.fldAt E K (Pilot.CheckP.recB2 E K true X [a, c]) = a ∧
      Pilot.CheckP.fldAt (E + K) K (Pilot.CheckP.recB2 E K true X [a, c]) = c := by
  have e : Pilot.CheckP.recB2 E K true X [a, c] = X + ((a + (c <<< K)) <<< E) := by
    unfold Pilot.CheckP.recB2 Pilot.CheckP.withChk
    rw [cond_true, PagesU1.catW_cons, SplitG.catW_one]
  rw [e]
  constructor
  · unfold Pilot.CheckP.fldAt Pilot.lowMask
    rw [PagesU1.shr_add_shl hX, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  · unfold Pilot.CheckP.fldAt Pilot.lowMask
    rw [Nat.shiftRight_add, PagesU1.shr_add_shl hX, PagesU1.shr_add_shl ha, Nat.one_shiftLeft,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hc]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem bodyR2_cps {α : Type} (tau h w : ℕ) (cs : Pilot.ChainH.CS) (negPW : Bool) (x : Pilot.Check95.WR)
    (k : Bool → ℕ → α) :
    Pilot.ChainS.bodyR2 tau h w cs negPW x k =
      k ([x.P0, x.W, x.R1].all (fun u => Nat.ble 1 u)) (Pilot.ChainS.bodyR2 tau h w cs negPW x (fun _ a => a)) := by
  simp only [Pilot.ChainS.bodyR2, Pilot.ChainS.chainR2, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem bodyR3_cps {α : Type} (tau h w m3t : ℕ) (cs : Pilot.ChainH.CS) (sAm : Bool) (x : Pilot.Check95.WR) (y : ℕ)
    (k : Bool → ℕ → α) :
    Pilot.ChainS.bodyR3 tau h w m3t cs sAm x y k =
      k (Nat.ble 1 x.Am) (Pilot.ChainS.bodyR3 tau h w m3t cs sAm x y (fun _ a => a)) := by
  simp only [Pilot.ChainS.bodyR3, Pilot.ChainS.chainR3x, ChainUW.natStrict_eq]
  rcases Bool.eq_false_or_eq_true (m3t == 0) with hm | hm <;>
    simp only [hm, cond_true, cond_false, Pilot.ChainS.chainR3, Pilot.ChainS.chainR3t, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem bodyR45_cps {α : Type} (tau h w : ℕ) (cs : Pilot.ChainH.CS) (sA : Bool) (x : Pilot.Check95.WR) (y : ℕ)
    (k : Bool → ℕ → ℕ → ℕ → ℕ → α) :
    Pilot.ChainS.bodyR45 tau h w cs sA x y k =
      k (Nat.ble 1 x.A) (Pilot.ChainS.bodyR45 tau h w cs sA x y (fun _ a _ _ _ => a))
        (Pilot.ChainS.bodyR45 tau h w cs sA x y (fun _ _ a _ _ => a))
        (Pilot.ChainS.bodyR45 tau h w cs sA x y (fun _ _ _ a _ => a))
        (Pilot.ChainS.bodyR45 tau h w cs sA x y (fun _ _ _ _ a => a)) := by
  simp only [Pilot.ChainS.bodyR45, Pilot.ChainS.chainV24, Pilot.ChainS.chainR45, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem bodyR5_cps {α : Type} (tau h w : ℕ) (cs : Pilot.ChainH.CS) (sA : Bool) (x : Pilot.Check95.WR) (y : ℕ)
    (k : Bool → ℕ → ℕ → ℕ → α) :
    Pilot.ChainS.bodyR5 tau h w cs sA x y k =
      k (Nat.ble 1 x.A) (Pilot.ChainS.bodyR5 tau h w cs sA x y (fun _ a _ _ => a))
        (Pilot.ChainS.bodyR5 tau h w cs sA x y (fun _ _ a _ => a))
        (Pilot.ChainS.bodyR5 tau h w cs sA x y (fun _ _ _ a => a)) := by
  simp only [Pilot.ChainS.bodyR5, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem okR2 {v N E K tau h w m2 m3 m4 m5 m6 m7 : ℕ} {negPW : Bool} {x : Pilot.Check95.WR} {X : ℕ → ℕ}
    (hv : v = Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyR2 tau h w cs negPW x
      (fun ok f2 => Pilot.CheckP.recB2 E K (ok && Pilot.ChainS.fitW K [f2]) (X f2) [f2])))
    (hT : Pilot.CheckP.ckTop N v = true) (hN : N = E + K) :
    [x.P0, x.W, x.R1].all (fun u => Nat.ble 1 u) = true := by
  have e1 := hv.trans (SplitG.cstL2_cps h w m2 m3 m4 m5 m6 m7 _)
  have e2 := e1.trans (bodyR2_cps tau h w _ negPW x _)
  have hok := SplitG.ok_of_recB2 hT e2 (by rw [hN, List.length_singleton, Nat.one_mul])
  exact (ChainCXS.band_split hok).1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem okR3 {v N E tau h w m3t m2 m3 m4 m5 m6 m7 y : ℕ} {sAm : Bool} {x : Pilot.Check95.WR} {X : ℕ → ℕ}
    (hv : v = Pilot.ChainS.cstL3r h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyR3 tau h w m3t cs sAm x y
      (fun ok f3 => Pilot.CheckP.withChk E ok (X f3))))
    (hT : Pilot.CheckP.ckTop N v = true) (hN : N = E) : Nat.ble 1 x.Am = true := by
  rw [hN] at hT
  have e1 := hv.trans (SplitG.cstL3r_cps h w m2 m3 m4 m5 m6 m7 _)
  have e2 := e1.trans (bodyR3_cps tau h w m3t _ sAm x y _)
  exact SplitG.ok_of_ckTop hT e2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem okR45 {v N E K tau h w m2 m3 m4 m5 m6 m7 y : ℕ} {sA : Bool} {x : Pilot.Check95.WR} {X : ℕ → ℕ → ℕ}
    (hv : v = Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyR45 tau h w cs sA x y
      (fun ok f4 f5 v4l f5h => Pilot.CheckP.recB2 E K (ok && Pilot.ChainS.fitW K [v4l, f5h]) (X f4 f5) [v4l, f5h])))
    (hT : Pilot.CheckP.ckTop N v = true) (hN : N = E + 2 * K) : Nat.ble 1 x.A = true := by
  have e1 := hv.trans (SplitG.cstL45_cps h w m2 m3 m4 m5 m6 m7 _)
  have e2 := e1.trans (bodyR45_cps tau h w _ sA x y _)
  have hok := SplitG.ok_of_recB2 hT e2 (hN.trans rfl)
  exact (ChainCXS.band_split hok).1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem okR5 {v N E K tau h w m2 m3 m4 m5 m6 m7 y : ℕ} {sA : Bool} {x : Pilot.Check95.WR} {X : ℕ → ℕ}
    (hv : v = Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyR5 tau h w cs sA x y
      (fun ok f5 v4l f5h => Pilot.CheckP.recB2 E K (ok && Pilot.ChainS.fitW K [v4l, f5h]) (X f5) [v4l, f5h])))
    (hT : Pilot.CheckP.ckTop N v = true) (hN : N = E + 2 * K) : Nat.ble 1 x.A = true := by
  have e1 := hv.trans (SplitG.cstL45_cps h w m2 m3 m4 m5 m6 m7 _)
  have e2 := e1.trans (bodyR5_cps tau h w _ sA x y _)
  have hok := SplitG.ok_of_recB2 hT e2 (hN.trans rfl)
  exact (ChainCXS.band_split hok).1
set_option maxHeartbeats 4000000 in
theorem rPos4 {x : Pilot.Check95.WR} (h2 : [x.P0, x.W, x.R1].all (fun u => Nat.ble 1 u) = true)
    (h3 : Nat.ble 1 x.Am = true) (h45 : Nat.ble 1 x.A = true) : x.toList.all (fun u => Nat.ble 1 u) = true := by
  simp only [Pilot.Check95.WR.toList, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h2 ⊢
  tauto
section C
variable {eis : Bool} {tau : ℕ} {t0 t1 : ℤ}
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyPF01_cps {α : Type} (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ) (cs : Pilot.ChainH.CS)
    (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (k : Bool → ℕ → ℕ → α) :
    Pilot.ChainS.bodyPF01 eis tau h w cs g re im k =
      k (Pilot.ChainS.bodyPF01 eis tau h w cs g re im (fun ok _ _ => ok))
        (Pilot.ChainS.bodyPF01 eis tau h w cs g re im (fun _ a _ => a))
        (Pilot.ChainS.bodyPF01 eis tau h w cs g re im (fun _ _ a => a)) := by
  simp only [Pilot.ChainS.bodyPF01, Pilot.ChainS.formsW, Pilot.ChainS.prodC1, ChainUW.natStrict_eq,
    ChainCXS.yforms_yv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyPF01_ok (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg)
    (re im : Pilot.Check95.WR) :
    Pilot.ChainS.bodyPF01 eis tau h w cs g re im (fun ok _ _ => ok) =
      (Nat.ble 1 re.P0 && Nat.ble 1 im.P0 &&
        (Nat.ble 1 re.W && Nat.ble 1 im.W && (ChainCXS.yW eis tau h w g re im).2.2.2)) := by
  simp only [Pilot.ChainS.bodyPF01, Pilot.ChainS.formsW, Pilot.ChainS.prodC1, ChainUW.natStrict_eq,
    ChainCXS.yforms_yv ht, ChainCXS.yW]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyPF2_cps {α : Type} (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ) (cs : Pilot.ChainH.CS)
    (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (k : Bool → ℕ → α) :
    Pilot.ChainS.bodyPF2 eis tau h w cs g re im k =
      k (Pilot.ChainS.bodyPF2 eis tau h w cs g re im (fun ok _ => ok))
        (Pilot.ChainS.bodyPF2 eis tau h w cs g re im (fun _ a => a)) := by
  simp only [Pilot.ChainS.bodyPF2, Pilot.ChainS.formsW, Pilot.ChainS.prodC1, ChainUW.natStrict_eq,
    ChainCXS.yforms_yv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyPF2_ok (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg)
    (re im : Pilot.Check95.WR) :
    Pilot.ChainS.bodyPF2 eis tau h w cs g re im (fun ok _ => ok) =
      (Nat.ble 1 (Pilot.CheckP.xform eis g.P0r g.P0i g.P0x re.P0 im.P0) &&
        (Nat.ble 1 re.W && Nat.ble 1 im.W && (ChainCXS.yW eis tau h w g re im).2.2.2)) := by
  simp only [Pilot.ChainS.bodyPF2, Pilot.ChainS.formsW, Pilot.ChainS.prodC1, ChainUW.natStrict_eq,
    ChainCXS.yforms_yv ht, ChainCXS.yW]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyPG01_cps {α : Type} (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ) (cs : Pilot.ChainH.CS)
    (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (k : Bool → ℕ → ℕ → α) :
    Pilot.ChainS.bodyPG01 eis tau h w cs g re im k =
      k (Pilot.ChainS.bodyPG01 eis tau h w cs g re im (fun ok _ _ => ok))
        (Pilot.ChainS.bodyPG01 eis tau h w cs g re im (fun _ a _ => a))
        (Pilot.ChainS.bodyPG01 eis tau h w cs g re im (fun _ _ a => a)) := by
  simp only [Pilot.ChainS.bodyPG01, Pilot.ChainS.formsR, Pilot.ChainS.prodC1, ChainUW.natStrict_eq,
    ChainCXS.yforms_yv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyPG01_ok (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg)
    (re im : Pilot.Check95.WR) :
    Pilot.ChainS.bodyPG01 eis tau h w cs g re im (fun ok _ _ => ok) =
      (Nat.ble 1 re.R1 && Nat.ble 1 im.R1 &&
        (Nat.ble 1 re.R1 && Nat.ble 1 im.R1 && (ChainCXS.yR eis tau h w g re im).2.2.2)) := by
  simp only [Pilot.ChainS.bodyPG01, Pilot.ChainS.formsR, Pilot.ChainS.prodC1, ChainUW.natStrict_eq,
    ChainCXS.yforms_yv ht, ChainCXS.yR]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyPG2_cps {α : Type} (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ) (cs : Pilot.ChainH.CS)
    (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (k : Bool → ℕ → α) :
    Pilot.ChainS.bodyPG2 eis tau h w cs g re im k =
      k (Pilot.ChainS.bodyPG2 eis tau h w cs g re im (fun ok _ => ok))
        (Pilot.ChainS.bodyPG2 eis tau h w cs g re im (fun _ a => a)) := by
  simp only [Pilot.ChainS.bodyPG2, Pilot.ChainS.formsR, Pilot.ChainS.prodC1, ChainUW.natStrict_eq,
    ChainCXS.yforms_yv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyPG2_ok (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg)
    (re im : Pilot.Check95.WR) :
    Pilot.ChainS.bodyPG2 eis tau h w cs g re im (fun ok _ => ok) =
      (Nat.ble 1 (Pilot.CheckP.xform eis g.Rr g.Ri g.Rx re.R1 im.R1) &&
        (Nat.ble 1 re.R1 && Nat.ble 1 im.R1 && (ChainCXS.yR eis tau h w g re im).2.2.2)) := by
  simp only [Pilot.ChainS.bodyPG2, Pilot.ChainS.formsR, Pilot.ChainS.prodC1, ChainUW.natStrict_eq,
    ChainCXS.yforms_yv ht, ChainCXS.yR]
theorem combVr_cps {α : Type} (cs : Pilot.ChainH.CS) (g : Pilot.ChainPX.XSg) (f1 f2 g1 g2 : ℕ) (k : ℕ → α) :
    Pilot.ChainS.combVr cs g f1 f2 g1 g2 k = k (Pilot.ChainS.combVr cs g f1 f2 g1 g2 (fun a => a)) := by
  simp only [Pilot.ChainS.combVr, ChainUW.natStrict_eq]
theorem combViE_cps {α : Type} (cs : Pilot.ChainH.CS) (g : Pilot.ChainPX.XSg) (f1 f3 g1 g3 : ℕ) (k : ℕ → α) :
    Pilot.ChainS.combViE cs g f1 f3 g1 g3 k = k (Pilot.ChainS.combViE cs g f1 f3 g1 g3 (fun a => a)) := by
  simp only [Pilot.ChainS.combViE, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyC2r_cps {α : Type} (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ) (cs : Pilot.ChainH.CS)
    (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (k : Bool → ℕ → α) :
    Pilot.ChainS.bodyC2r eis tau h w cs g re im k =
      k (Pilot.ChainS.bodyC2r eis tau h w cs g re im (fun ok _ => ok))
        (Pilot.ChainS.bodyC2r eis tau h w cs g re im (fun _ a => a)) := by
  simp only [Pilot.ChainS.bodyC2r, Pilot.ChainS.opsC2, Pilot.ChainS.chainC2r, ChainUW.natStrict_eq,
    ChainCXS.yforms_yv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyC2r_ok (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg)
    (re im : Pilot.Check95.WR) :
    Pilot.ChainS.bodyC2r eis tau h w cs g re im (fun ok _ => ok) =
      ([re.P0, im.P0, re.W, im.W, re.R1, im.R1, Pilot.CheckP.xform eis g.P0r g.P0i g.P0x re.P0 im.P0,
        Pilot.CheckP.xform eis g.Rr g.Ri g.Rx re.R1 im.R1].all (fun u => Nat.ble 1 u) &&
        (ChainCXS.yW eis tau h w g re im).2.2.2 && (ChainCXS.yR eis tau h w g re im).2.2.2) := by
  simp only [Pilot.ChainS.bodyC2r, Pilot.ChainS.opsC2, Pilot.ChainS.chainC2r, ChainUW.natStrict_eq,
    ChainCXS.yforms_yv ht, ChainCXS.yW, ChainCXS.yR]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyC2i_cps {α : Type} (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ) (cs : Pilot.ChainH.CS)
    (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (k : Bool → ℕ → α) :
    Pilot.ChainS.bodyC2i eis tau h w cs g re im k =
      k (Pilot.ChainS.bodyC2i eis tau h w cs g re im (fun ok _ => ok))
        (Pilot.ChainS.bodyC2i eis tau h w cs g re im (fun _ a => a)) := by
  simp only [Pilot.ChainS.bodyC2i, Pilot.ChainS.opsC2, Pilot.ChainS.chainC2i, ChainUW.natStrict_eq,
    ChainCXS.yforms_yv ht]
  cases eis <;> simp only [cond_true, cond_false, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyC2i_ok (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg)
    (re im : Pilot.Check95.WR) :
    Pilot.ChainS.bodyC2i eis tau h w cs g re im (fun ok _ => ok) =
      ([re.P0, im.P0, re.W, im.W, re.R1, im.R1, Pilot.CheckP.xform eis g.P0r g.P0i g.P0x re.P0 im.P0,
        Pilot.CheckP.xform eis g.Rr g.Ri g.Rx re.R1 im.R1].all (fun u => Nat.ble 1 u) &&
        (ChainCXS.yW eis tau h w g re im).2.2.2 && (ChainCXS.yR eis tau h w g re im).2.2.2) := by
  simp only [Pilot.ChainS.bodyC2i, Pilot.ChainS.opsC2, Pilot.ChainS.chainC2i, ChainUW.natStrict_eq,
    ChainCXS.yforms_yv ht, ChainCXS.yW, ChainCXS.yR]
  cases eis <;> simp only [cond_true, cond_false, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyC3c_cps {α : Type} (co : Bool) (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ) (cs : Pilot.ChainH.CS)
    (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (V I : ℕ) (k : Bool → ℕ → α) :
    Pilot.ChainS.bodyC3c co eis tau h w cs g re im V I k =
      k (Pilot.ChainS.bodyC3c co eis tau h w cs g re im V I (fun ok _ => ok))
        (Pilot.ChainS.bodyC3c co eis tau h w cs g re im V I (fun _ a => a)) := by
  simp only [Pilot.ChainS.bodyC3c, ChainUW.natStrict_eq, ChainCXS.yforms_yv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyC3c_ok (co : Bool) (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ) (cs : Pilot.ChainH.CS)
    (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (V I : ℕ) :
    Pilot.ChainS.bodyC3c co eis tau h w cs g re im V I (fun ok _ => ok) =
      (Nat.ble 1 re.Am && Nat.ble 1 im.Am && (ChainCXS.yM eis tau h w g re im).2.2.2) := by
  simp only [Pilot.ChainS.bodyC3c, ChainUW.natStrict_eq, ChainCXS.yforms_yv ht, ChainCXS.yM]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyC5c_cps {α : Type} (co : Bool) (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ) (cs : Pilot.ChainH.CS)
    (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (V I : ℕ) (k : Bool → ℕ → α) :
    Pilot.ChainS.bodyC5c co eis tau h w cs g re im V I k =
      k (Pilot.ChainS.bodyC5c co eis tau h w cs g re im V I (fun ok _ => ok))
        (Pilot.ChainS.bodyC5c co eis tau h w cs g re im V I (fun _ a => a)) := by
  simp only [Pilot.ChainS.bodyC5c, ChainUW.natStrict_eq, ChainCXS.yforms_yv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyC5c_ok (co : Bool) (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ) (cs : Pilot.ChainH.CS)
    (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (V I : ℕ) :
    Pilot.ChainS.bodyC5c co eis tau h w cs g re im V I (fun ok _ => ok) =
      (Nat.ble 1 re.A && Nat.ble 1 im.A && (ChainCXS.yA eis tau h w g re im).2.2.2) := by
  simp only [Pilot.ChainS.bodyC5c, ChainUW.natStrict_eq, ChainCXS.yforms_yv ht, ChainCXS.yA]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyC3m_cps {α : Type} (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ) (g : Pilot.CheckP.CXSg)
    (re im : Pilot.Check95.WR) (k : Bool → ℕ → ℕ → ℕ → α) :
    Pilot.ChainS.bodyC3m eis tau h w g re im k =
      k (Pilot.ChainS.bodyC3m eis tau h w g re im (fun ok _ _ _ => ok))
        (Pilot.ChainS.bodyC3m eis tau h w g re im (fun _ a _ _ => a))
        (Pilot.ChainS.bodyC3m eis tau h w g re im (fun _ _ a _ => a))
        (Pilot.ChainS.bodyC3m eis tau h w g re im (fun _ _ _ a => a)) := by
  simp only [Pilot.ChainS.bodyC3m, ChainUW.natStrict_eq, ChainCXS.yforms_yv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyC3m_ok (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ) (g : Pilot.CheckP.CXSg)
    (re im : Pilot.Check95.WR) :
    Pilot.ChainS.bodyC3m eis tau h w g re im (fun ok _ _ _ => ok) =
      (Nat.ble 1 re.Am && Nat.ble 1 im.Am && (ChainCXS.yM eis tau h w g re im).2.2.2) := by
  simp only [Pilot.ChainS.bodyC3m, ChainUW.natStrict_eq, ChainCXS.yforms_yv ht, ChainCXS.yM]
end C
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem okPF01 {v N E K X0 h w m2 m3 m4 m5 m6 m7 : ℕ} {eis : Bool} {tau : ℕ} {t0 t1 : ℤ}
    (ht : ChainPXS.TwOK eis tau t0 t1) {g : Pilot.CheckP.CXSg} {re im : Pilot.Check95.WR}
    (hv : v = Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyPF01 eis tau h w cs g re im
      (fun ok a1 a2 => Pilot.CheckP.recB2 E K (ok && Pilot.ChainS.fitW K [a1, a2]) X0 [a1, a2])))
    (hT : Pilot.CheckP.ckTop N v = true) (hN : N = E + 2 * K) :
    (Nat.ble 1 re.P0 && Nat.ble 1 im.P0 &&
      (Nat.ble 1 re.W && Nat.ble 1 im.W && (ChainCXS.yW eis tau h w g re im).2.2.2)) = true := by
  have e1 := hv.trans (SplitG.cstL2_cps h w m2 m3 m4 m5 m6 m7 _)
  have e2 := e1.trans (bodyPF01_cps ht h w _ g re im _)
  have hok := SplitG.ok_of_recB2 hT e2 (hN.trans rfl)
  exact (bodyPF01_ok ht h w _ g re im).symm.trans (ChainCXS.band_split hok).1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem okPF2 {v N E K X0 h w m2 m3 m4 m5 m6 m7 : ℕ} {eis : Bool} {tau : ℕ} {t0 t1 : ℤ}
    (ht : ChainPXS.TwOK eis tau t0 t1) {g : Pilot.CheckP.CXSg} {re im : Pilot.Check95.WR}
    (hv : v = Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyPF2 eis tau h w cs g re im
      (fun ok a3 => Pilot.CheckP.recB2 E K (ok && Pilot.ChainS.fitW K [a3]) X0 [a3])))
    (hT : Pilot.CheckP.ckTop N v = true) (hN : N = E + K) :
    (Nat.ble 1 (Pilot.CheckP.xform eis g.P0r g.P0i g.P0x re.P0 im.P0) &&
      (Nat.ble 1 re.W && Nat.ble 1 im.W && (ChainCXS.yW eis tau h w g re im).2.2.2)) = true := by
  have e1 := hv.trans (SplitG.cstL2_cps h w m2 m3 m4 m5 m6 m7 _)
  have e2 := e1.trans (bodyPF2_cps ht h w _ g re im _)
  have hok := SplitG.ok_of_recB2 hT e2 (by rw [hN, List.length_singleton, Nat.one_mul])
  exact (bodyPF2_ok ht h w _ g re im).symm.trans (ChainCXS.band_split hok).1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem okPG01Vr {v N E K X0 h w m2 m3 m4 m5 m6 m7 F1 F2 : ℕ} {eis : Bool} {tau : ℕ} {t0 t1 : ℤ}
    (ht : ChainPXS.TwOK eis tau t0 t1) {g : Pilot.CheckP.CXSg} {g' : Pilot.ChainPX.XSg} {re im : Pilot.Check95.WR}
    (hv : v = Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyPG01 eis tau h w cs g re im
      (fun ok a1 a2 => Pilot.ChainS.combVr cs g' F1 F2 a1 a2
        (fun vr2 => Pilot.CheckP.recB2 E K (ok && Pilot.ChainS.fitW K [vr2, a1]) X0 [vr2, a1]))))
    (hT : Pilot.CheckP.ckTop N v = true) (hN : N = E + 2 * K) :
    (Nat.ble 1 re.R1 && Nat.ble 1 im.R1 &&
      (Nat.ble 1 re.R1 && Nat.ble 1 im.R1 && (ChainCXS.yR eis tau h w g re im).2.2.2)) = true := by
  have e1 := hv.trans (SplitG.cstL2_cps h w m2 m3 m4 m5 m6 m7 _)
  have e2 := e1.trans (bodyPG01_cps ht h w _ g re im _)
  have e3 := e2.trans (combVr_cps _ g' F1 F2 _ _ _)
  have hok := SplitG.ok_of_recB2 hT e3 (hN.trans rfl)
  exact (bodyPG01_ok ht h w _ g re im).symm.trans (ChainCXS.band_split hok).1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem okPG2Vi {v N E K X0 h w m2 m3 m4 m5 m6 m7 F1 F3 G1 : ℕ} {eis : Bool} {tau : ℕ} {t0 t1 : ℤ}
    (ht : ChainPXS.TwOK eis tau t0 t1) {g : Pilot.CheckP.CXSg} {g' : Pilot.ChainPX.XSg} {re im : Pilot.Check95.WR}
    (hv : v = Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyPG2 eis tau h w cs g re im
      (fun ok a3 => Pilot.ChainS.combViE cs g' F1 F3 G1 a3
        (fun vi2 => Pilot.CheckP.recB2 E K (ok && Pilot.ChainS.fitW K [vi2]) X0 [vi2]))))
    (hT : Pilot.CheckP.ckTop N v = true) (hN : N = E + K) :
    (Nat.ble 1 (Pilot.CheckP.xform eis g.Rr g.Ri g.Rx re.R1 im.R1) &&
      (Nat.ble 1 re.R1 && Nat.ble 1 im.R1 && (ChainCXS.yR eis tau h w g re im).2.2.2)) = true := by
  have e1 := hv.trans (SplitG.cstL2_cps h w m2 m3 m4 m5 m6 m7 _)
  have e2 := e1.trans (bodyPG2_cps ht h w _ g re im _)
  have e3 := e2.trans (combViE_cps _ g' F1 F3 G1 _ _)
  have hok := SplitG.ok_of_recB2 hT e3 (by rw [hN, List.length_singleton, Nat.one_mul])
  exact (bodyPG2_ok ht h w _ g re im).symm.trans (ChainCXS.band_split hok).1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem okPG01s {v N E K X0 h w m2 m3 m4 m5 m6 m7 : ℕ} {eis : Bool} {tau : ℕ} {t0 t1 : ℤ}
    (ht : ChainPXS.TwOK eis tau t0 t1) {g : Pilot.CheckP.CXSg} {re im : Pilot.Check95.WR}
    (hv : v = Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyPG01 eis tau h w cs g re im
      (fun ok a1 a2 => Pilot.CheckP.recB2 E K (ok && Pilot.ChainS.fitW K [a1, a2]) X0 [a1, a2])))
    (hT : Pilot.CheckP.ckTop N v = true) (hN : N = E + 2 * K) :
    (Nat.ble 1 re.R1 && Nat.ble 1 im.R1 &&
      (Nat.ble 1 re.R1 && Nat.ble 1 im.R1 && (ChainCXS.yR eis tau h w g re im).2.2.2)) = true := by
  have e1 := hv.trans (SplitG.cstL2_cps h w m2 m3 m4 m5 m6 m7 _)
  have e2 := e1.trans (bodyPG01_cps ht h w _ g re im _)
  have hok := SplitG.ok_of_recB2 hT e2 (hN.trans rfl)
  exact (bodyPG01_ok ht h w _ g re im).symm.trans (ChainCXS.band_split hok).1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem okPG2s {v N E K X0 h w m2 m3 m4 m5 m6 m7 : ℕ} {eis : Bool} {tau : ℕ} {t0 t1 : ℤ}
    (ht : ChainPXS.TwOK eis tau t0 t1) {g : Pilot.CheckP.CXSg} {re im : Pilot.Check95.WR}
    (hv : v = Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyPG2 eis tau h w cs g re im
      (fun ok a3 => Pilot.CheckP.recB2 E K (ok && Pilot.ChainS.fitW K [a3]) X0 [a3])))
    (hT : Pilot.CheckP.ckTop N v = true) (hN : N = E + K) :
    (Nat.ble 1 (Pilot.CheckP.xform eis g.Rr g.Ri g.Rx re.R1 im.R1) &&
      (Nat.ble 1 re.R1 && Nat.ble 1 im.R1 && (ChainCXS.yR eis tau h w g re im).2.2.2)) = true := by
  have e1 := hv.trans (SplitG.cstL2_cps h w m2 m3 m4 m5 m6 m7 _)
  have e2 := e1.trans (bodyPG2_cps ht h w _ g re im _)
  have hok := SplitG.ok_of_recB2 hT e2 (by rw [hN, List.length_singleton, Nat.one_mul])
  exact (bodyPG2_ok ht h w _ g re im).symm.trans (ChainCXS.band_split hok).1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem okC2r {v N E K X0 h w m2 m3 m4 m5 m6 m7 : ℕ} {eis : Bool} {tau : ℕ} {t0 t1 : ℤ}
    (ht : ChainPXS.TwOK eis tau t0 t1) {g : Pilot.CheckP.CXSg} {re im : Pilot.Check95.WR}
    (hv : v = Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyC2r eis tau h w cs g re im
      (fun ok a => Pilot.CheckP.recB2 E K (ok && Pilot.ChainS.fitW K [a]) X0 [a])))
    (hT : Pilot.CheckP.ckTop N v = true) (hN : N = E + K) :
    ([re.P0, im.P0, re.W, im.W, re.R1, im.R1, Pilot.CheckP.xform eis g.P0r g.P0i g.P0x re.P0 im.P0,
      Pilot.CheckP.xform eis g.Rr g.Ri g.Rx re.R1 im.R1].all (fun u => Nat.ble 1 u) &&
      (ChainCXS.yW eis tau h w g re im).2.2.2 && (ChainCXS.yR eis tau h w g re im).2.2.2) = true := by
  have e1 := hv.trans (SplitG.cstL2_cps h w m2 m3 m4 m5 m6 m7 _)
  have e2 := e1.trans (bodyC2r_cps ht h w _ g re im _)
  have hok := SplitG.ok_of_recB2 hT e2 (by rw [hN, List.length_singleton, Nat.one_mul])
  exact (bodyC2r_ok ht h w _ g re im).symm.trans (ChainCXS.band_split hok).1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem okC2i {v N E K X0 h w m2 m3 m4 m5 m6 m7 : ℕ} {eis : Bool} {tau : ℕ} {t0 t1 : ℤ}
    (ht : ChainPXS.TwOK eis tau t0 t1) {g : Pilot.CheckP.CXSg} {re im : Pilot.Check95.WR}
    (hv : v = Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyC2i eis tau h w cs g re im
      (fun ok a => Pilot.CheckP.recB2 E K (ok && Pilot.ChainS.fitW K [a]) X0 [a])))
    (hT : Pilot.CheckP.ckTop N v = true) (hN : N = E + K) :
    ([re.P0, im.P0, re.W, im.W, re.R1, im.R1, Pilot.CheckP.xform eis g.P0r g.P0i g.P0x re.P0 im.P0,
      Pilot.CheckP.xform eis g.Rr g.Ri g.Rx re.R1 im.R1].all (fun u => Nat.ble 1 u) &&
      (ChainCXS.yW eis tau h w g re im).2.2.2 && (ChainCXS.yR eis tau h w g re im).2.2.2) = true := by
  have e1 := hv.trans (SplitG.cstL2_cps h w m2 m3 m4 m5 m6 m7 _)
  have e2 := e1.trans (bodyC2i_cps ht h w _ g re im _)
  have hok := SplitG.ok_of_recB2 hT e2 (by rw [hN, List.length_singleton, Nat.one_mul])
  exact (bodyC2i_ok ht h w _ g re im).symm.trans (ChainCXS.band_split hok).1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem okC3c {v N E h w m2 m3 m4 m5 m6 m7 V I : ℕ} {co eis : Bool} {tau : ℕ} {t0 t1 : ℤ}
    (ht : ChainPXS.TwOK eis tau t0 t1) {g : Pilot.CheckP.CXSg} {re im : Pilot.Check95.WR} {X : ℕ → ℕ}
    (hv : v = Pilot.ChainS.cstL3c h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyC3c co eis tau h w cs g re im V I
      (fun ok a => Pilot.CheckP.withChk E ok (X a))))
    (hT : Pilot.CheckP.ckTop N v = true) (hN : N = E) :
    (Nat.ble 1 re.Am && Nat.ble 1 im.Am && (ChainCXS.yM eis tau h w g re im).2.2.2) = true := by
  rw [hN] at hT
  have e1 := hv.trans (SplitG.cstL3c_cps h w m2 m3 m4 m5 m6 m7 _)
  have e2 := e1.trans (bodyC3c_cps co ht h w _ g re im V I _)
  exact (bodyC3c_ok co ht h w _ g re im V I).symm.trans (SplitG.ok_of_ckTop hT e2)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem okC5c {v N E K h w m2 m3 m4 m5 m6 m7 V I : ℕ} {co eis : Bool} {tau : ℕ} {t0 t1 : ℤ}
    (ht : ChainPXS.TwOK eis tau t0 t1) {g : Pilot.CheckP.CXSg} {re im : Pilot.Check95.WR} {X : ℕ → ℕ}
    (hv : v = Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyC5c co eis tau h w cs g re im V I
      (fun ok a => Pilot.natStrict (a &&& cs.mh7) (fun ah =>
        Pilot.CheckP.recB2 E K (ok && Pilot.ChainS.fitW K [ah]) (X a) [ah]))))
    (hT : Pilot.CheckP.ckTop N v = true) (hN : N = E + K) :
    (Nat.ble 1 re.A && Nat.ble 1 im.A && (ChainCXS.yA eis tau h w g re im).2.2.2) = true := by
  have e1 := hv.trans (SplitG.cstL45_cps h w m2 m3 m4 m5 m6 m7 _)
  have e2 := e1.trans (bodyC5c_cps co ht h w _ g re im V I _)
  simp only [ChainUW.natStrict_eq] at e2
  have hok := SplitG.ok_of_recB2 hT e2 (by rw [hN, List.length_singleton, Nat.one_mul])
  exact (bodyC5c_ok co ht h w _ g re im V I).symm.trans (ChainCXS.band_split hok).1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem okC3m {v N E K X0 h w : ℕ} {eis : Bool} {tau : ℕ} {t0 t1 : ℤ}
    (ht : ChainPXS.TwOK eis tau t0 t1) {g : Pilot.CheckP.CXSg} {re im : Pilot.Check95.WR}
    (hv : v = Pilot.ChainS.bodyC3m eis tau h w g re im
      (fun ok Mr Mi _ => Pilot.CheckP.recB2 E K (ok && Pilot.ChainS.fitW K [Mr, Mi]) X0 [Mr, Mi]))
    (hT : Pilot.CheckP.ckTop N v = true) (hN : N = E + 2 * K) :
    (Nat.ble 1 re.Am && Nat.ble 1 im.Am && (ChainCXS.yM eis tau h w g re im).2.2.2) = true := by
  have e2 := hv.trans (bodyC3m_cps ht h w g re im _)
  have hok := SplitG.ok_of_recB2 hT e2 (hN.trans rfl)
  exact (bodyC3m_ok ht h w g re im).symm.trans (ChainCXS.band_split hok).1
set_option maxHeartbeats 4000000 in
theorem okOf23_of2 {eis : Bool} {tau h w : ℕ} {g : Pilot.CheckP.CXSg} {re im : Pilot.Check95.WR}
    (hPF01 : (Nat.ble 1 re.P0 && Nat.ble 1 im.P0 &&
      (Nat.ble 1 re.W && Nat.ble 1 im.W && (ChainCXS.yW eis tau h w g re im).2.2.2)) = true)
    (hPF2 : (Nat.ble 1 (Pilot.CheckP.xform eis g.P0r g.P0i g.P0x re.P0 im.P0) &&
      (Nat.ble 1 re.W && Nat.ble 1 im.W && (ChainCXS.yW eis tau h w g re im).2.2.2)) = true)
    (hPG01 : (Nat.ble 1 re.R1 && Nat.ble 1 im.R1 &&
      (Nat.ble 1 re.R1 && Nat.ble 1 im.R1 && (ChainCXS.yR eis tau h w g re im).2.2.2)) = true)
    (hPG2 : (Nat.ble 1 (Pilot.CheckP.xform eis g.Rr g.Ri g.Rx re.R1 im.R1) &&
      (Nat.ble 1 re.R1 && Nat.ble 1 im.R1 && (ChainCXS.yR eis tau h w g re im).2.2.2)) = true)
    (hM : (Nat.ble 1 re.Am && Nat.ble 1 im.Am && (ChainCXS.yM eis tau h w g re im).2.2.2) = true) :
    ChainCXS.okOf23 eis tau h w g re im = true := by
  unfold ChainCXS.okOf23
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hPF01 hPF2 hPG01 hPG2 hM ⊢
  tauto
set_option maxHeartbeats 4000000 in
theorem okOf23_of3 {eis : Bool} {tau h w : ℕ} {g : Pilot.CheckP.CXSg} {re im : Pilot.Check95.WR}
    (hC2 : ([re.P0, im.P0, re.W, im.W, re.R1, im.R1, Pilot.CheckP.xform eis g.P0r g.P0i g.P0x re.P0 im.P0,
      Pilot.CheckP.xform eis g.Rr g.Ri g.Rx re.R1 im.R1].all (fun u => Nat.ble 1 u) &&
      (ChainCXS.yW eis tau h w g re im).2.2.2 && (ChainCXS.yR eis tau h w g re im).2.2.2) = true)
    (hM : (Nat.ble 1 re.Am && Nat.ble 1 im.Am && (ChainCXS.yM eis tau h w g re im).2.2.2) = true) :
    ChainCXS.okOf23 eis tau h w g re im = true := by
  unfold ChainCXS.okOf23
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hC2 hM ⊢
  tauto
def g2Ok (h w b : ℕ) (cu : Pilot.ChainH.CU) (G : Pilot.Check95.WR) : Bool :=
  Pilot.ChainS.bodyG2 h w b cu G (fun ok _ => ok)
def g2F (h w b : ℕ) (cu : Pilot.ChainH.CU) (G : Pilot.Check95.WR) : ℕ :=
  Pilot.ChainS.bodyG2 h w b cu G (fun _ a => a)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem bodyG2_cps {α : Type} (h w b : ℕ) (cu : Pilot.ChainH.CU) (G : Pilot.Check95.WR) (k : Bool → ℕ → α) :
    Pilot.ChainS.bodyG2 h w b cu G k = k (g2Ok h w b cu G) (g2F h w b cu G) := by
  simp only [g2Ok, g2F, Pilot.ChainS.bodyG2, Pilot.ChainS.chainG2, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem g2F_le (h w b : ℕ) (cu : Pilot.ChainH.CU) (G : Pilot.Check95.WR) : g2F h w b cu G ≤ cu.mh2 := by
  simp only [g2F, Pilot.ChainS.bodyG2, Pilot.ChainS.chainG2, ChainUW.natStrict_eq]
  exact Nat.and_le_right
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem bodyG3_cps {α : Type} (h w b : ℕ) (cu : Pilot.ChainH.CU) (G : Pilot.Check95.WR) (y : ℕ)
    (k : Bool → ℕ → α) :
    Pilot.ChainS.bodyG3 h w b 0 cu G y k =
      k (Pilot.ChainS.bodyG3 h w b 0 cu G y (fun ok _ => ok)) (Pilot.ChainS.bodyG3 h w b 0 cu G y (fun _ a => a)) := by
  simp only [Pilot.ChainS.bodyG3, SplitG.chainG3x_zero, Pilot.ChainS.chainG3, ChainUW.natStrict_eq]
def g45 (h w b : ℕ) (cu : Pilot.ChainH.CU) (G : Pilot.Check95.WR) (y i : ℕ) : ℕ :=
  Pilot.ChainS.bodyG45 h w b cu G y (fun _ f4 f5 f4h f5h => [f4, f5, f4h, f5h].getD i 0)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem bodyG45_cps {α : Type} (h w b : ℕ) (cu : Pilot.ChainH.CU) (G : Pilot.Check95.WR) (y : ℕ)
    (k : Bool → ℕ → ℕ → ℕ → ℕ → α) :
    Pilot.ChainS.bodyG45 h w b cu G y k =
      k (Pilot.ChainS.bodyG45 h w b cu G y (fun ok _ _ _ _ => ok)) (g45 h w b cu G y 0) (g45 h w b cu G y 1)
        (g45 h w b cu G y 2) (g45 h w b cu G y 3) := by
  simp only [g45, Pilot.ChainS.bodyG45, Pilot.ChainS.chainG45, ChainUW.natStrict_eq, List.getD_cons_zero,
    List.getD_cons_succ]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem g45_le4 (h w b : ℕ) (cu : Pilot.ChainH.CU) (G : Pilot.Check95.WR) (y : ℕ) : g45 h w b cu G y 0 ≤ cu.mh4 := by
  simp only [g45, Pilot.ChainS.bodyG45, Pilot.ChainS.chainG45, ChainUW.natStrict_eq, List.getD_cons_zero]
  exact Nat.and_le_right
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem g45_le5 (h w b : ℕ) (cu : Pilot.ChainH.CU) (G : Pilot.Check95.WR) (y : ℕ) : g45 h w b cu G y 1 ≤ cu.mh5 := by
  simp only [g45, Pilot.ChainS.bodyG45, Pilot.ChainS.chainG45, ChainUW.natStrict_eq, List.getD_cons_zero,
    List.getD_cons_succ]
  exact Nat.and_le_right
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem bodyG67_cps {α : Type} (h w b : ℕ) (cu : Pilot.ChainH.CU) (y a c : ℕ) (k : Bool → ℕ → ℕ → α) :
    Pilot.ChainS.bodyG67 h w b cu y a c k =
      k (Pilot.ChainS.bodyG67 h w b cu y a c (fun ok _ _ => ok)) (Pilot.ChainS.bodyG67 h w b cu y a c (fun _ u _ => u))
        (Pilot.ChainS.bodyG67 h w b cu y a c (fun _ _ u => u)) := by
  simp only [Pilot.ChainS.bodyG67, Pilot.ChainS.chainG67, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem gt_of_split4 (h w b TW B t2 t3 t4 t5 t6 t7 : ℕ) (cu : Pilot.ChainH.CU) (G T : Pilot.Check95.WR)
    (h2 : g2Ok h w b cu G = true)
    (h3 : Pilot.ChainS.bodyG3 h w b 0 cu G (g2F h w b cu G) (fun ok _ => ok) = true)
    (h45 : Pilot.ChainS.bodyG45 h w b cu G (g2F h w b cu G) (fun ok _ _ _ _ => ok) = true)
    (h67 : Pilot.ChainS.bodyG67 h w b cu (g2F h w b cu G) (g45 h w b cu G (g2F h w b cu G) 2)
      (g45 h w b cu G (g2F h w b cu G) 3) (fun ok _ _ => ok) = true)
    (hT : Pilot.ChainS.okT TW B t2 t3 t4 t5 t6 t7 T = true) :
    Pilot.CheckP.bodyGT h w b TW B t2 t3 t4 t5 t6 t7 cu G T (fun ok _ => ok) = true := by
  rw [SplitG.bodyGT_ok, SplitG.bodyGT_out]
  unfold Pilot.ChainS.okT at hT
  simp only [g2Ok, g2F, g45, Pilot.ChainS.bodyG2, Pilot.ChainS.bodyG3, Pilot.ChainS.bodyG45, Pilot.ChainS.bodyG67,
    Pilot.ChainS.chainG2, SplitG.chainG3x_zero, Pilot.ChainS.chainG3, Pilot.ChainS.chainG45, Pilot.ChainS.chainG67,
    Pilot.ChainS.okG, Pilot.ChainH.chainG, ChainUW.natStrict_eq, List.getD_cons_zero, List.getD_cons_succ,
    List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Pilot.Check95.WR.toList] at h2 h3 h45 h67 ⊢
  tauto
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem gCore4 {xa xb xc xd Na Nb Nc Nd E K E3 E4 K4 E5 E6 h w b TW B t2 t3 t4 t5 t6 t7 lb hs ww nW c2 c4 c5 : ℕ}
    {X3 : ℕ → ℕ} {X6 : ℕ → ℕ → ℕ} {cu : Pilot.ChainH.CU} {G T : Pilot.Check95.WR}
    (hxa : xa = Pilot.ChainS.bodyG2 h w b cu G (fun ok f2 => Pilot.CheckP.recB2 E K
      (ok && Pilot.ChainS.fitW K [f2]) (Pilot.CheckP.extW lb hs ww nW [c2] [f2]) [f2]))
    (hxb : xb = Pilot.ChainS.bodyG3 h w b 0 cu G (Pilot.CheckP.fldAt E K xa)
      (fun ok f3 => Pilot.CheckP.withChk E3 ok (X3 f3)))
    (hxc : xc = Pilot.ChainS.bodyG45 h w b cu G (Pilot.CheckP.fldAt E K xa) (fun ok f4 f5 f4h f5h =>
      Pilot.CheckP.recB2 E4 K4 (ok && Pilot.ChainS.fitW K4 [f4h, f5h])
        (Pilot.CheckP.extW lb hs ww nW [c4, c5] [f4, f5]) [f4h, f5h]))
    (hxd : xd = Pilot.ChainS.bodyG67 h w b cu (Pilot.CheckP.fldAt E K xa) (Pilot.CheckP.fldAt E4 K4 xc)
      (Pilot.CheckP.fldAt E5 K4 xc) (fun ok f6 f7 => Pilot.CheckP.withChk E6 ok (X6 f6 f7)))
    (ka : Pilot.CheckP.ckTop Na xa = true) (kb : Pilot.CheckP.ckTop Nb xb = true)
    (kc : Pilot.CheckP.ckTop Nc xc = true) (kd : Pilot.CheckP.ckTop Nd xd = true)
    (kT : Pilot.ChainS.okT TW B t2 t3 t4 t5 t6 t7 T = true)
    (h3w : 3 * ww ≤ 128) (hE : (lb * nW + 256 * hs) * 1 ≤ E) (hE4 : (lb * nW + 256 * hs) * 2 ≤ E4)
    (hNa : Na = E + K) (hNb : Nb = E3) (hNc : Nc = E4 + 2 * K4) (hNd : Nd = E6) (hE5 : E5 = E4 + K4)
    (hm2 : cu.mh2 < 2^(lb * (c2 + nW))) (hm4 : cu.mh4 < 2^(lb * (c4 + nW)))
    (hm5 : cu.mh5 < 2^(lb * (c5 + nW))) :
    Pilot.CheckP.bodyGT h w b TW B t2 t3 t4 t5 t6 t7 cu G T (fun ok _ => ok) = true := by
  rw [hNa] at ka
  rw [hNb] at kb
  rw [hNc] at kc
  rw [hNd] at kd
  have hxa1 : xa = Pilot.CheckP.recB2 E K (g2Ok h w b cu G && Pilot.ChainS.fitW K [g2F h w b cu G])
      (Pilot.CheckP.extW lb hs ww nW [c2] [g2F h w b cu G]) [g2F h w b cu G] :=
    hxa.trans (bodyG2_cps h w b cu G _)
  have hok2 : (g2Ok h w b cu G && Pilot.ChainS.fitW K [g2F h w b cu G]) = true :=
    SplitG.ok_of_recB2 ka hxa1 (by rw [List.length_singleton, Nat.one_mul])
  obtain ⟨hO2, hfit2⟩ := ChainCXS.band_split hok2
  have hY : g2F h w b cu G < 2^K := SplitG.fitW_lt hfit2 _ (List.mem_singleton_self _)
  have hX : Pilot.CheckP.extW lb hs ww nW [c2] [g2F h w b cu G] < 2^E :=
    extW1_lt h3w (lt_of_le_of_lt (g2F_le h w b cu G) hm2) hE
  have hxa2 : xa = Pilot.CheckP.recB2 E K true (Pilot.CheckP.extW lb hs ww nW [c2] [g2F h w b cu G])
      [g2F h w b cu G] := by
    rw [hxa1, hok2]
  have hr2 : Pilot.CheckP.fldAt E K xa = g2F h w b cu G := by
    rw [hxa2]
    exact SplitG.fldAt_recB2 hX hY
  have hxb1 : xb = Pilot.CheckP.withChk E3 (Pilot.ChainS.bodyG3 h w b 0 cu G (g2F h w b cu G) (fun ok _ => ok))
      (X3 (Pilot.ChainS.bodyG3 h w b 0 cu G (g2F h w b cu G) (fun _ a => a))) := by
    rw [hxb, hr2]
    exact bodyG3_cps h w b cu G (g2F h w b cu G) _
  have hO3 := SplitG.ok_of_ckTop kb hxb1
  have hxc1 : xc = Pilot.CheckP.recB2 E4 K4
      (Pilot.ChainS.bodyG45 h w b cu G (g2F h w b cu G) (fun ok _ _ _ _ => ok) &&
        Pilot.ChainS.fitW K4 [g45 h w b cu G (g2F h w b cu G) 2, g45 h w b cu G (g2F h w b cu G) 3])
      (Pilot.CheckP.extW lb hs ww nW [c4, c5] [g45 h w b cu G (g2F h w b cu G) 0, g45 h w b cu G (g2F h w b cu G) 1])
      [g45 h w b cu G (g2F h w b cu G) 2, g45 h w b cu G (g2F h w b cu G) 3] := by
    rw [hxc, hr2]
    exact bodyG45_cps h w b cu G (g2F h w b cu G) _
  have hok45 := SplitG.ok_of_recB2 kc hxc1 (rfl : E4 + 2 * K4 = E4 + [g45 h w b cu G (g2F h w b cu G) 2,
    g45 h w b cu G (g2F h w b cu G) 3].length * K4)
  obtain ⟨hO45, hfit45⟩ := ChainCXS.band_split hok45
  have hw4 := SplitG.fitW_lt hfit45 (g45 h w b cu G (g2F h w b cu G) 2) (by simp)
  have hw5 := SplitG.fitW_lt hfit45 (g45 h w b cu G (g2F h w b cu G) 3) (by simp)
  have hX4 : Pilot.CheckP.extW lb hs ww nW [c4, c5]
      [g45 h w b cu G (g2F h w b cu G) 0, g45 h w b cu G (g2F h w b cu G) 1] < 2^E4 :=
    SplitG.extW2_lt h3w (lt_of_le_of_lt (g45_le4 h w b cu G _) hm4) (lt_of_le_of_lt (g45_le5 h w b cu G _) hm5) hE4
  have hxc2 : xc = Pilot.CheckP.recB2 E4 K4 true
      (Pilot.CheckP.extW lb hs ww nW [c4, c5] [g45 h w b cu G (g2F h w b cu G) 0, g45 h w b cu G (g2F h w b cu G) 1])
      [g45 h w b cu G (g2F h w b cu G) 2, g45 h w b cu G (g2F h w b cu G) 3] := by
    rw [hxc1, hok45]
  obtain ⟨hr4, hr5⟩ := fldAt_recB2_2 hX4 hw4 hw5
  rw [← hxc2] at hr4 hr5
  rw [← hE5] at hr5
  have hxd1 : xd = Pilot.CheckP.withChk E6 (Pilot.ChainS.bodyG67 h w b cu (g2F h w b cu G)
      (g45 h w b cu G (g2F h w b cu G) 2) (g45 h w b cu G (g2F h w b cu G) 3) (fun ok _ _ => ok))
      (X6 (Pilot.ChainS.bodyG67 h w b cu (g2F h w b cu G) (g45 h w b cu G (g2F h w b cu G) 2)
        (g45 h w b cu G (g2F h w b cu G) 3) (fun _ u _ => u))
        (Pilot.ChainS.bodyG67 h w b cu (g2F h w b cu G) (g45 h w b cu G (g2F h w b cu G) 2)
          (g45 h w b cu G (g2F h w b cu G) 3) (fun _ _ u => u))) := by
    rw [hxd, hr2, hr4, hr5]
    exact bodyG67_cps h w b cu _ _ _ _
  have hO67 := SplitG.ok_of_ckTop kd hxd1
  exact gt_of_split4 h w b TW B t2 t3 t4 t5 t6 t7 cu G T hO2 hO3 hO45 hO67 kT
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem gSplit4 {xa xb xc xd Na Nb Nc Nd E K E3 E4 K4 E5 E6 h w b TW B t2 t3 t4 t5 t6 t7 m2 m3 m4 m5 m6 m7
    lb hs ww nW c2 c4 c5 : ℕ} {X3 : ℕ → ℕ} {X6 : ℕ → ℕ → ℕ} {G T : Pilot.Check95.WR}
    (hxa : xa = Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => Pilot.ChainS.bodyG2 h w b cu G
      (fun ok f2 => Pilot.CheckP.recB2 E K (ok && Pilot.ChainS.fitW K [f2])
        (Pilot.CheckP.extW lb hs ww nW [c2] [f2]) [f2])))
    (hxb : xb = Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => Pilot.ChainS.bodyG3 h w b 0 cu G
      (Pilot.CheckP.fldAt E K xa) (fun ok f3 => Pilot.CheckP.withChk E3 ok (X3 f3))))
    (hxc : xc = Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => Pilot.ChainS.bodyG45 h w b cu G
      (Pilot.CheckP.fldAt E K xa) (fun ok f4 f5 f4h f5h => Pilot.CheckP.recB2 E4 K4
        (ok && Pilot.ChainS.fitW K4 [f4h, f5h]) (Pilot.CheckP.extW lb hs ww nW [c4, c5] [f4, f5]) [f4h, f5h])))
    (hxd : xd = Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => Pilot.ChainS.bodyG67 h w b cu
      (Pilot.CheckP.fldAt E K xa) (Pilot.CheckP.fldAt E4 K4 xc) (Pilot.CheckP.fldAt E5 K4 xc)
      (fun ok f6 f7 => Pilot.CheckP.withChk E6 ok (X6 f6 f7))))
    (ka : Pilot.CheckP.ckTop Na xa = true) (kb : Pilot.CheckP.ckTop Nb xb = true)
    (kc : Pilot.CheckP.ckTop Nc xc = true) (kd : Pilot.CheckP.ckTop Nd xd = true)
    (kT : Pilot.ChainS.okT TW B t2 t3 t4 t5 t6 t7 T = true)
    (hlb : 2 ≤ 2 * h * w) (h3 : m3 ≤ m2) (h4 : m4 ≤ m2) (h5 : m5 ≤ m2) (h6 : m6 ≤ m2) (h7 : m7 ≤ m2)
    (hL : lb = 2 * h * w) (h3w : 3 * ww ≤ 128) (hm2 : m2 = c2 + nW) (hm4 : m4 = c4 + nW) (hm5 : m5 = c5 + nW)
    (hE : (lb * nW + 256 * hs) * 1 ≤ E) (hE4 : (lb * nW + 256 * hs) * 2 ≤ E4)
    (hNa : Na = E + K) (hNb : Nb = E3) (hNc : Nc = E4 + 2 * K4) (hNd : Nd = E6) (hE5 : E5 = E4 + K4) :
    Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu =>
      Pilot.CheckP.bodyGT h w b TW B t2 t3 t4 t5 t6 t7 cu G T (fun ok _ => ok)) = true := by
  have hm2' : (SplitG.cuW h w m2 m3 m4 m5 m6 m7).mh2 < 2^(lb * (c2 + nW)) := by
    rw [hL, ← hm2]
    exact SplitG.mhW_lt h w m2
  have hm4' : (SplitG.cuW h w m2 m3 m4 m5 m6 m7).mh4 < 2^(lb * (c4 + nW)) := by
    rw [hL, ← hm4]
    exact SplitG.mhW_lt h w m4
  have hm5' : (SplitG.cuW h w m2 m3 m4 m5 m6 m7).mh5 < 2^(lb * (c5 + nW)) := by
    rw [hL, ← hm5]
    exact SplitG.mhW_lt h w m5
  have hxa' : xa = Pilot.ChainS.bodyG2 h w b (SplitG.cuW h w m2 m3 m4 m5 m6 m7) G
      (fun ok f2 => Pilot.CheckP.recB2 E K (ok && Pilot.ChainS.fitW K [f2])
        (Pilot.CheckP.extW lb hs ww nW [c2] [f2]) [f2]) :=
    hxa.trans (SplitG.cstU_pk h w m2 m3 m4 m5 m6 m7 hlb _ h3 h4 h5 h6 h7)
  have hxb' : xb = Pilot.ChainS.bodyG3 h w b 0 (SplitG.cuW h w m2 m3 m4 m5 m6 m7) G (Pilot.CheckP.fldAt E K xa)
      (fun ok f3 => Pilot.CheckP.withChk E3 ok (X3 f3)) :=
    hxb.trans (SplitG.cstU_pk h w m2 m3 m4 m5 m6 m7 hlb _ h3 h4 h5 h6 h7)
  have hxc' : xc = Pilot.ChainS.bodyG45 h w b (SplitG.cuW h w m2 m3 m4 m5 m6 m7) G (Pilot.CheckP.fldAt E K xa)
      (fun ok f4 f5 f4h f5h => Pilot.CheckP.recB2 E4 K4 (ok && Pilot.ChainS.fitW K4 [f4h, f5h])
        (Pilot.CheckP.extW lb hs ww nW [c4, c5] [f4, f5]) [f4h, f5h]) :=
    hxc.trans (SplitG.cstU_pk h w m2 m3 m4 m5 m6 m7 hlb _ h3 h4 h5 h6 h7)
  have hxd' : xd = Pilot.ChainS.bodyG67 h w b (SplitG.cuW h w m2 m3 m4 m5 m6 m7) (Pilot.CheckP.fldAt E K xa)
      (Pilot.CheckP.fldAt E4 K4 xc) (Pilot.CheckP.fldAt E5 K4 xc)
      (fun ok f6 f7 => Pilot.CheckP.withChk E6 ok (X6 f6 f7)) :=
    hxd.trans (SplitG.cstU_pk h w m2 m3 m4 m5 m6 m7 hlb _ h3 h4 h5 h6 h7)
  rw [SplitG.cstU_pk h w m2 m3 m4 m5 m6 m7 hlb _ h3 h4 h5 h6 h7]
  exact gCore4 hxa' hxb' hxc' hxd' ka kb kc kd kT h3w hE hE4 hNa hNb hNc hNd hE5 hm2' hm4' hm5'
end CutSound.SplitGX
end
end
section
noncomputable section
namespace CutSound.SplitB55
def g78 : Pilot.CheckP.CXSg := ⟨false, false, true, true, true, false, false, false, true, true, false, true, true,
  true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
def g56 : Pilot.CheckP.CXSg := ⟨true, true, true, true, true, false, true, false, true, true, true, true, true, false,
  true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
theorem wr_eq (i : ℕ) : Pilot.Q55.wr i = Pilot.Q55.o55.getD i ⟨0, 0, 0, 0, 0⟩ := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem hG55 : Pilot.ChainH.cstU 5 29 939034 781441 623848 466256 308662 151070 (fun cu =>
      Pilot.CheckP.bodyGT 5 29 25 81 29 939033 781439 623845 466252 308657 151064 cu
        (Pilot.Q55.o55.getD 1 ⟨0, 0, 0, 0, 0⟩) (Pilot.Q55.o55.getD 0 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true := by
  have hk := SplitG.gSplit Pilot.Nd55.xGa.property Pilot.Nd55.xGb.property Pilot.Nd55.kGa Pilot.Nd55.kGb
    Pilot.Nd55.kTk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [wr_eq 1, wr_eq 0] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem pos2 : (Pilot.Q55.o55.getD 2 ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true := by
  have h2 := SplitGX.okR2 Pilot.Nd55.xR1L2.property Pilot.Nd55.kR1L2 (by norm_num)
  have h3 := SplitGX.okR3 Pilot.Nd55.xR1L3.property Pilot.Nd55.kR1L3 (by norm_num)
  have h45 := SplitGX.okR45 Pilot.Nd55.xR1L45.property Pilot.Nd55.kR1L45 (by norm_num)
  have hk := SplitGX.rPos4 h2 h3 h45
  rw [wr_eq 2] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem pos3 : (Pilot.Q55.o55.getD 3 ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true := by
  have h2 := SplitGX.okR2 Pilot.Nd55.xR2L2.property Pilot.Nd55.kR2L2 (by norm_num)
  have h3 := SplitGX.okR3 Pilot.Nd55.xR2L3.property Pilot.Nd55.kR2L3 (by norm_num)
  have h45 := SplitGX.okR45 Pilot.Nd55.xR2L45.property Pilot.Nd55.kR2L45 (by norm_num)
  have hk := SplitGX.rPos4 h2 h3 h45
  rw [wr_eq 3] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem pos4 : (Pilot.Q55.o55.getD 4 ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true := by
  have h2 := SplitGX.okR2 Pilot.Nd55.xR3L2.property Pilot.Nd55.kR3L2 (by norm_num)
  have h3 := SplitGX.okR3 Pilot.Nd55.xR3L3.property Pilot.Nd55.kR3L3 (by norm_num)
  have h45 := SplitGX.okR45 Pilot.Nd55.xR3L45.property Pilot.Nd55.kR3L45 (by norm_num)
  have hk := SplitGX.rPos4 h2 h3 h45
  rw [wr_eq 4] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem ok78 : ChainCXS.okOf23 false 0 5 27 g78 (Pilot.Q55.o55.getD 7 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q55.o55.getD 8 ⟨0, 0, 0, 0, 0⟩) = true := by
  have hPF := SplitG.okPF ChainCXS.tw00 Pilot.Nd55.xC5PF012.property Pilot.Nd55.kC5PF012 (by norm_num)
  have hPG := SplitG.okPGV ChainCXS.tw00 Pilot.Nd55.xC5PG012V.property Pilot.Nd55.kC5PG012V (by norm_num)
  have hM := SplitGX.okC3c ChainCXS.tw00 Pilot.Nd55.xC5L3r.property Pilot.Nd55.kC5L3r (by norm_num)
  have hk := SplitG.okOf23_of hPF hPG hM
  rw [wr_eq 7, wr_eq 8] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem okA78 : ChainCXS.okOfA false 0 5 27 g78 (Pilot.Q55.o55.getD 7 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q55.o55.getD 8 ⟨0, 0, 0, 0, 0⟩) = true := by
  have hA := SplitGX.okC5c ChainCXS.tw00 Pilot.Nd55.xC5L5r.property Pilot.Nd55.kC5L5r (by norm_num)
  have hk := SplitG.okA_of hA
  rw [wr_eq 7, wr_eq 8] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem ok56 : ChainCXS.okOf23 false 0 5 27 g56 (Pilot.Q55.o55.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q55.o55.getD 6 ⟨0, 0, 0, 0, 0⟩) = true := by
  have hPF := SplitG.okPF ChainCXS.tw00 Pilot.Nd55.xC4PF012.property Pilot.Nd55.kC4PF012 (by norm_num)
  have hPG := SplitG.okPGV ChainCXS.tw00 Pilot.Nd55.xC4PG012V.property Pilot.Nd55.kC4PG012V (by norm_num)
  have hM := SplitGX.okC3c ChainCXS.tw00 Pilot.Nd55.xC4L3r.property Pilot.Nd55.kC4L3r (by norm_num)
  have hk := SplitG.okOf23_of hPF hPG hM
  rw [wr_eq 5, wr_eq 6] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem okA56 : ChainCXS.okOfA false 0 5 27 g56 (Pilot.Q55.o55.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q55.o55.getD 6 ⟨0, 0, 0, 0, 0⟩) = true := by
  have hA := SplitGX.okC5c ChainCXS.tw00 Pilot.Nd55.xC4L5r.property Pilot.Nd55.kC4L5r (by norm_num)
  have hk := SplitG.okA_of hA
  rw [wr_eq 5, wr_eq 6] at hk
  exact hk
end CutSound.SplitB55
end
end
section
noncomputable section
namespace CutSound.SplitRecA
theorem twG1 : ChainPXS.TwOK false 1 (-1) 0 := by
  unfold ChainPXS.TwOK
  exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem r_out4 (tau h w : ℕ) (cs : Pilot.ChainH.CS) (neg sAm sA : Bool) (x : Pilot.Check95.WR) :
    Pilot.CheckP.bodyR tau h w cs neg x (fun _ F => Pilot.CheckP.fixR cs sAm sA F) =
      [Pilot.ChainS.bodyR2 tau h w cs neg x (fun _ a => a),
       Pilot.ChainS.bodyR3 tau h w 0 cs sAm x (Pilot.ChainS.bodyR2 tau h w cs neg x (fun _ a => a)) (fun _ a => a),
       Pilot.ChainS.bodyR45 tau h w cs sA x (Pilot.ChainS.bodyR2 tau h w cs neg x (fun _ a => a))
         (fun _ a _ _ _ => a),
       Pilot.ChainS.bodyR45 tau h w cs sA x (Pilot.ChainS.bodyR2 tau h w cs neg x (fun _ a => a))
         (fun _ _ a _ _ => a),
       Pilot.ChainS.bodyR67 tau h w cs sA (Pilot.ChainS.bodyR2 tau h w cs neg x (fun _ a => a))
         (Pilot.ChainS.bodyR45 tau h w cs sA x (Pilot.ChainS.bodyR2 tau h w cs neg x (fun _ a => a))
           (fun _ _ _ a _ => a))
         (Pilot.ChainS.bodyR45 tau h w cs sA x (Pilot.ChainS.bodyR2 tau h w cs neg x (fun _ a => a))
           (fun _ _ _ _ a => a)) (fun u _ => u),
       Pilot.ChainS.bodyR67 tau h w cs sA (Pilot.ChainS.bodyR2 tau h w cs neg x (fun _ a => a))
         (Pilot.ChainS.bodyR45 tau h w cs sA x (Pilot.ChainS.bodyR2 tau h w cs neg x (fun _ a => a))
           (fun _ _ _ a _ => a))
         (Pilot.ChainS.bodyR45 tau h w cs sA x (Pilot.ChainS.bodyR2 tau h w cs neg x (fun _ a => a))
           (fun _ _ _ _ a => a)) (fun _ u => u)] := by
  simp only [Pilot.CheckP.bodyR, Pilot.ChainPX.chainRc, Pilot.CheckP.fixR, Pilot.ChainS.bodyR2,
    Pilot.ChainS.bodyR3, Pilot.ChainS.bodyR45, Pilot.ChainS.bodyR67, Pilot.ChainS.chainR2, SplitG.chainR3x_zero,
    Pilot.ChainS.chainR3, Pilot.ChainS.chainV24, Pilot.ChainS.chainR45, Pilot.ChainS.chainR67,
    Pilot.ChainS.flipR, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyR2_L2 {α : Type} (tau h w m2 m3 m4 m5 m6 m7 : ℕ) (neg : Bool) (x : Pilot.Check95.WR)
    (k : Bool → ℕ → α) :
    Pilot.ChainS.bodyR2 tau h w (Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) neg x k =
      Pilot.ChainS.bodyR2 tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) neg x k := by
  simp only [Pilot.ChainS.bodyR2, Pilot.ChainS.chainR2, Pilot.ChainS.cstL2, Pilot.ChainH.cstS,
    ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyR3_L3r {α : Type} (tau h w m2 m3 m4 m5 m6 m7 : ℕ) (sAm : Bool) (x : Pilot.Check95.WR) (y : ℕ)
    (k : Bool → ℕ → α) :
    Pilot.ChainS.bodyR3 tau h w 0 (Pilot.ChainS.cstL3r h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) sAm x y k =
      Pilot.ChainS.bodyR3 tau h w 0 (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) sAm x y k := by
  simp only [Pilot.ChainS.bodyR3, SplitG.chainR3x_zero, Pilot.ChainS.chainR3, Pilot.ChainS.cstL3r,
    Pilot.ChainH.cstS, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyR45_L45 {α : Type} (tau h w m2 m3 m4 m5 m6 m7 : ℕ) (sA : Bool) (x : Pilot.Check95.WR) (y : ℕ)
    (k : Bool → ℕ → ℕ → ℕ → ℕ → α) :
    Pilot.ChainS.bodyR45 tau h w (Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) sA x y k =
      Pilot.ChainS.bodyR45 tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) sA x y k := by
  simp only [Pilot.ChainS.bodyR45, Pilot.ChainS.chainV24, Pilot.ChainS.chainR45, Pilot.ChainS.cstL45,
    Pilot.ChainH.cstS, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyR67_L67 {α : Type} (tau h w m2 m3 m4 m5 m6 m7 : ℕ) (sA : Bool) (y a c : ℕ) (k : ℕ → ℕ → α) :
    Pilot.ChainS.bodyR67 tau h w (Pilot.ChainS.cstL67 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) sA y a c k =
      Pilot.ChainS.bodyR67 tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) sA y a c k := by
  simp only [Pilot.ChainS.bodyR67, Pilot.ChainS.chainV24, Pilot.ChainS.chainR67, Pilot.ChainS.cstL67,
    Pilot.ChainH.cstS, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem bodyR67_cps {α : Type} (tau h w : ℕ) (cs : Pilot.ChainH.CS) (sA : Bool) (y a c : ℕ) (k : ℕ → ℕ → α) :
    Pilot.ChainS.bodyR67 tau h w cs sA y a c k =
      k (Pilot.ChainS.bodyR67 tau h w cs sA y a c (fun u _ => u))
        (Pilot.ChainS.bodyR67 tau h w cs sA y a c (fun _ u => u)) := by
  simp only [Pilot.ChainS.bodyR67, Pilot.ChainS.chainV24, Pilot.ChainS.chainR67, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem recR4 {v2 v3 v45 v67 N2 N3 N45 N67 E2 K2 E3 E45 K45 b1 E67 tau h w m2 m3 m4 m5 m6 m7 lb hs ww nW : ℕ}
    {C2 C3 C45 C67 CS6 : List ℕ} {neg sAm sA : Bool} {x : Pilot.Check95.WR}
    (hL2 : v2 = Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyR2 tau h w cs neg x
      (fun ok f2 => Pilot.CheckP.recB2 E2 K2 (ok && Pilot.ChainS.fitW K2 [f2])
        (Pilot.CheckP.extW lb hs ww nW C2 [f2]) [f2])))
    (hL3 : v3 = Pilot.ChainS.cstL3r h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyR3 tau h w 0 cs sAm x
      (Pilot.CheckP.fldAt E2 K2 v2)
      (fun ok f3 => Pilot.CheckP.withChk E3 ok (Pilot.CheckP.extW lb hs ww nW C3 [f3]))))
    (hL45 : v45 = Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyR45 tau h w cs sA x
      (Pilot.CheckP.fldAt E2 K2 v2) (fun ok f4 f5 v4l f5h => Pilot.CheckP.recB2 E45 K45
        (ok && Pilot.ChainS.fitW K45 [v4l, f5h]) (Pilot.CheckP.extW lb hs ww nW C45 [f4, f5]) [v4l, f5h])))
    (hL67 : v67 = Pilot.ChainS.cstL67 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyR67 tau h w cs sA
      (Pilot.CheckP.fldAt E2 K2 v2) (Pilot.CheckP.fldAt E45 K45 v45) (Pilot.CheckP.fldAt b1 K45 v45)
      (fun f6 f7 => Pilot.CheckP.withChk E67 true (Pilot.CheckP.extW lb hs ww nW C67 [f6, f7]))))
    (k2 : Pilot.CheckP.ckTop N2 v2 = true) (k3 : Pilot.CheckP.ckTop N3 v3 = true)
    (k45 : Pilot.CheckP.ckTop N45 v45 = true) (k67 : Pilot.CheckP.ckTop N67 v67 = true)
    (n2 : N2 = E2 + K2) (n3 : N3 = E3) (n45 : N45 = E45 + 2 * K45) (n67 : N67 = E67) (e1 : b1 = E45 + 1 * K45)
    (h3w : 3 * ww ≤ 128) (hE2 : (lb * nW + 256 * hs) * 1 ≤ E2) (hE3 : (lb * nW + 256 * hs) * 1 ≤ E3)
    (hE45 : (lb * nW + 256 * hs) * 2 ≤ E45) (hE67 : (lb * nW + 256 * hs) * 2 ≤ E67)
    (hC2 : C2 = [CS6.getD 0 0]) (hC3 : C3 = [CS6.getD 1 0]) (hC45 : C45 = [CS6.getD 2 0, CS6.getD 3 0])
    (hC67 : C67 = [CS6.getD 4 0, CS6.getD 5 0])
    (htop : ∀ i < 6, (SplitRec.obR tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD i 0 <
      2^(lb * (CS6.getD i 0 + nW))) :
    (∃ C, C2.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 (Pilot.CheckP.fldAt 0 E2 v2) =
      NdRecG.recC lb hs ww nW C (C2.getD 0 0) ((SplitRec.obR tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD 0 0)) ∧
    (∃ C, C3.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 v3 =
      NdRecG.recC lb hs ww nW C (C3.getD 0 0) ((SplitRec.obR tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD 1 0)) ∧
    (∃ C, C45.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 (Pilot.CheckP.fldAt 0 E45 v45) =
      NdRecG.recC lb hs ww nW C (C45.getD 0 0) ((SplitRec.obR tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD 2 0)) ∧
    (∃ C, C45.getD 1 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 1 (Pilot.CheckP.fldAt 0 E45 v45) =
      NdRecG.recC lb hs ww nW C (C45.getD 1 0) ((SplitRec.obR tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD 3 0)) ∧
    (∃ C, C67.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 v67 =
      NdRecG.recC lb hs ww nW C (C67.getD 0 0) ((SplitRec.obR tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD 4 0)) ∧
    (∃ C, C67.getD 1 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 1 v67 =
      NdRecG.recC lb hs ww nW C (C67.getD 1 0) ((SplitRec.obR tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD 5 0)) := by
  subst hC2 hC3 hC45 hC67
  have hOB : SplitRec.obR tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x = _ :=
    (NdRecG.cstS_cps h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.CheckP.bodyR tau h w cs neg x
      (fun _ F => Pilot.CheckP.fixR cs sAm sA F))).trans (r_out4 tau h w _ neg sAm sA x)
  have e2 := ((hL2.trans (SplitG.cstL2_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyR2_L2 tau h w m2 m3 m4 m5 m6 m7 neg x _)).trans (SplitGX.bodyR2_cps tau h w _ neg x _)
  obtain ⟨rb2, f2⟩ := SplitRec.fieldsB (fun i => (SplitRec.obR tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD i 0)
    e2 k2 (by rw [n2, List.length_singleton, Nat.one_mul]) hE2 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exact htop 0 (by norm_num))
  have rY := rb2 0 (by norm_num : 0 < 1)
  rw [Nat.zero_mul, Nat.add_zero, SplitRec.gd0] at rY
  rw [rY] at hL3 hL45 hL67
  have e3 := ((hL3.trans (SplitG.cstL3r_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyR3_L3r tau h w m2 m3 m4 m5 m6 m7 sAm x _ _)).trans (SplitGX.bodyR3_cps tau h w 0 _ sAm x _ _)
  have f3 := NdRecG.fieldsC (fun i => (SplitRec.obR tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD (i + 1) 0) e3
    (by rw [← n3]; exact k3) hE3 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exact htop 1 (by norm_num))
  have e45 := ((hL45.trans (SplitG.cstL45_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyR45_L45 tau h w m2 m3 m4 m5 m6 m7 sA x _ _)).trans (SplitGX.bodyR45_cps tau h w _ sA x _ _)
  obtain ⟨rb45, f45⟩ := SplitRec.fieldsB
    (fun i => (SplitRec.obR tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD (i + 2) 0) e45 k45 (n45.trans rfl) hE45
    h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exacts [htop 2 (by norm_num), htop 3 (by norm_num)])
  have r40 := rb45 0 (by norm_num : 0 < 2)
  have r41 := rb45 1 (by norm_num : 1 < 2)
  rw [Nat.zero_mul, Nat.add_zero, SplitRec.gd0] at r40
  rw [← e1, SplitRec.gd1] at r41
  rw [r40, r41] at hL67
  have e67 := ((hL67.trans (SplitG.cstL67_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyR67_L67 tau h w m2 m3 m4 m5 m6 m7 sA _ _ _ _)).trans (bodyR67_cps tau h w _ sA _ _ _ _)
  have f67 := NdRecG.fieldsC (fun i => (SplitRec.obR tau h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD (i + 4) 0) e67
    (by rw [← n67]; exact k67) hE67 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exacts [htop 4 (by norm_num), htop 5 (by norm_num)])
  exact ⟨f2 0 (by norm_num), f3 0 (by norm_num), f45 0 (by norm_num), f45 1 (by norm_num), f67 0 (by norm_num),
    f67 1 (by norm_num)⟩
section C
variable {eis : Bool} {tau : ℕ} {t0 t1 : ℤ}
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem c3c_re (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg)
    (re im : Pilot.Check95.WR) (V I : ℕ) :
    Pilot.ChainS.bodyC3c false eis tau h w cs g re im V I (fun _ a => a) =
      Pilot.ChainS.bodyC3 eis tau h w cs g re im V I (fun _ a _ => a) := by
  simp only [Pilot.ChainS.bodyC3c, Pilot.ChainS.bodyC3, Pilot.ChainS.chainC3, Pilot.ChainPX.karaX,
    Pilot.ChainS.karaXr, ChainUW.natStrict_eq, ChainCXS.yforms_yv ht, cond_false]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem c3c_im (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg)
    (re im : Pilot.Check95.WR) (V I : ℕ) :
    Pilot.ChainS.bodyC3c true eis tau h w cs g re im V I (fun _ a => a) =
      Pilot.ChainS.bodyC3 eis tau h w cs g re im V I (fun _ _ a => a) := by
  cases eis <;> simp only [Pilot.ChainS.bodyC3c, Pilot.ChainS.bodyC3, Pilot.ChainS.chainC3, Pilot.ChainPX.karaX,
    Pilot.ChainS.karaXi, ChainUW.natStrict_eq, ChainCXS.yforms_yv ht, cond_true, cond_false]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem c4c_re (ht : ChainPXS.TwOK eis tau t0 t1) (h : ℕ) (cs : Pilot.ChainH.CS) (w V I : ℕ) :
    Pilot.ChainS.chainC4c false eis tau h cs w V I (fun v => v) =
      Pilot.ChainS.chainC4 eis tau h cs w V I (fun a _ _ _ => a) := by
  simp only [Pilot.ChainS.chainC4c, Pilot.ChainS.chainC4, Pilot.ChainPX.karaX, Pilot.ChainS.karaXr,
    ChainUW.natStrict_eq, SplitRec.premul_pv ht, cond_false]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem c4c_im (ht : ChainPXS.TwOK eis tau t0 t1) (h : ℕ) (cs : Pilot.ChainH.CS) (w V I : ℕ) :
    Pilot.ChainS.chainC4c true eis tau h cs w V I (fun v => v) =
      Pilot.ChainS.chainC4 eis tau h cs w V I (fun _ b _ _ => b) := by
  cases eis <;> simp only [Pilot.ChainS.chainC4c, Pilot.ChainS.chainC4, Pilot.ChainPX.karaX, Pilot.ChainS.karaXi,
    ChainUW.natStrict_eq, SplitRec.premul_pv ht, cond_true, cond_false]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem c5c_re (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg)
    (re im : Pilot.Check95.WR) (A B : ℕ) :
    Pilot.ChainS.bodyC5c false eis tau h w cs g re im A B (fun _ a => a) =
      Pilot.ChainS.bodyC5 eis tau h w cs g re im (A + cs.k24) (B + cs.k24) (fun _ a _ => a) := by
  simp only [Pilot.ChainS.bodyC5c, Pilot.ChainS.bodyC5, Pilot.ChainS.chainC5, Pilot.ChainPX.karaX,
    Pilot.ChainS.karaXr, ChainUW.natStrict_eq, ChainCXS.yforms_yv ht, cond_false]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem c5c_im (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg)
    (re im : Pilot.Check95.WR) (A B : ℕ) :
    Pilot.ChainS.bodyC5c true eis tau h w cs g re im A B (fun _ a => a) =
      Pilot.ChainS.bodyC5 eis tau h w cs g re im (A + cs.k24) (B + cs.k24) (fun _ _ a => a) := by
  cases eis <;> simp only [Pilot.ChainS.bodyC5c, Pilot.ChainS.bodyC5, Pilot.ChainS.chainC5, Pilot.ChainPX.karaX,
    Pilot.ChainS.karaXi, ChainUW.natStrict_eq, ChainCXS.yforms_yv ht, cond_true, cond_false]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem w4r_eq (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ) (cs : Pilot.ChainH.CS) (V I : ℕ) :
    SplitRec.w4r eis tau h w cs V I = Pilot.ChainS.chainC4 eis tau h cs w V I (fun a _ _ _ => a) + cs.k24 := by
  simp only [SplitRec.w4r, Pilot.ChainS.chainC4, Pilot.ChainPX.karaX, ChainUW.natStrict_eq,
    SplitRec.premul_pv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem w4i_eq (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ) (cs : Pilot.ChainH.CS) (V I : ℕ) :
    SplitRec.w4i eis tau h w cs V I = Pilot.ChainS.chainC4 eis tau h cs w V I (fun _ b _ _ => b) + cs.k24 := by
  simp only [SplitRec.w4i, Pilot.ChainS.chainC4, Pilot.ChainPX.karaX, ChainUW.natStrict_eq,
    SplitRec.premul_pv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem c67_split (ht : ChainPXS.TwOK eis tau t0 t1) (h : ℕ) (cs : Pilot.ChainH.CS) (w V I A B X Y : ℕ) :
    Pilot.ChainS.chainC67 eis tau h cs w V I (A + cs.k24) (B + cs.k24) (X &&& cs.mh7) (Y &&& cs.mh7) (fun F => F) =
      [Pilot.ChainS.chainC6 eis tau h cs w V I A B (fun a _ => a),
       Pilot.ChainS.chainC6 eis tau h cs w V I A B (fun _ b => b),
       Pilot.ChainS.chainC7 eis tau h cs w V I (X &&& cs.mh7) (Y &&& cs.mh7) (fun a _ => a),
       Pilot.ChainS.chainC7 eis tau h cs w V I (X &&& cs.mh7) (Y &&& cs.mh7) (fun _ b => b)] := by
  simp only [Pilot.ChainS.chainC67, Pilot.ChainS.chainC6, Pilot.ChainS.chainC7, Pilot.ChainPX.karaX,
    ChainUW.natStrict_eq, SplitRec.premul_pv ht, Nat.and_assoc, Nat.and_self]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem cx_outX (ht : ChainPXS.TwOK eis tau t0 t1) (h w : ℕ) (cs : Pilot.ChainH.CS) (g : Pilot.CheckP.CXSg)
    (re im : Pilot.Check95.WR) :
    Pilot.CheckP.bodyCX eis tau h w cs g re im (fun _ F => Pilot.CheckP.bias2 cs F) =
      [(SplitRec.vR eis tau h w cs g re im + cs.ms2) &&& cs.mh2,
       (SplitRec.vI eis tau h w cs g re im + cs.ms2) &&& cs.mh2,
       Pilot.ChainS.bodyC3c false eis tau h w cs g re im (SplitRec.vR eis tau h w cs g re im)
         (SplitRec.vI eis tau h w cs g re im) (fun _ a => a),
       Pilot.ChainS.bodyC3c true eis tau h w cs g re im (SplitRec.vR eis tau h w cs g re im)
         (SplitRec.vI eis tau h w cs g re im) (fun _ a => a),
       Pilot.ChainS.chainC4c false eis tau h cs w (SplitRec.vR eis tau h w cs g re im)
         (SplitRec.vI eis tau h w cs g re im) (fun v => v),
       Pilot.ChainS.chainC4c true eis tau h cs w (SplitRec.vR eis tau h w cs g re im)
         (SplitRec.vI eis tau h w cs g re im) (fun v => v),
       Pilot.ChainS.bodyC5c false eis tau h w cs g re im
         (Pilot.ChainS.chainC4c false eis tau h cs w (SplitRec.vR eis tau h w cs g re im)
           (SplitRec.vI eis tau h w cs g re im) (fun v => v))
         (Pilot.ChainS.chainC4c true eis tau h cs w (SplitRec.vR eis tau h w cs g re im)
           (SplitRec.vI eis tau h w cs g re im) (fun v => v)) (fun _ a => a),
       Pilot.ChainS.bodyC5c true eis tau h w cs g re im
         (Pilot.ChainS.chainC4c false eis tau h cs w (SplitRec.vR eis tau h w cs g re im)
           (SplitRec.vI eis tau h w cs g re im) (fun v => v))
         (Pilot.ChainS.chainC4c true eis tau h cs w (SplitRec.vR eis tau h w cs g re im)
           (SplitRec.vI eis tau h w cs g re im) (fun v => v)) (fun _ a => a),
       Pilot.ChainS.chainC6 eis tau h cs w (SplitRec.vR eis tau h w cs g re im) (SplitRec.vI eis tau h w cs g re im)
         (Pilot.ChainS.chainC4c false eis tau h cs w (SplitRec.vR eis tau h w cs g re im)
           (SplitRec.vI eis tau h w cs g re im) (fun v => v))
         (Pilot.ChainS.chainC4c true eis tau h cs w (SplitRec.vR eis tau h w cs g re im)
           (SplitRec.vI eis tau h w cs g re im) (fun v => v)) (fun a _ => a),
       Pilot.ChainS.chainC6 eis tau h cs w (SplitRec.vR eis tau h w cs g re im) (SplitRec.vI eis tau h w cs g re im)
         (Pilot.ChainS.chainC4c false eis tau h cs w (SplitRec.vR eis tau h w cs g re im)
           (SplitRec.vI eis tau h w cs g re im) (fun v => v))
         (Pilot.ChainS.chainC4c true eis tau h cs w (SplitRec.vR eis tau h w cs g re im)
           (SplitRec.vI eis tau h w cs g re im) (fun v => v)) (fun _ b => b),
       Pilot.ChainS.chainC7 eis tau h cs w (SplitRec.vR eis tau h w cs g re im) (SplitRec.vI eis tau h w cs g re im)
         (Pilot.ChainS.bodyC5c false eis tau h w cs g re im
           (Pilot.ChainS.chainC4c false eis tau h cs w (SplitRec.vR eis tau h w cs g re im)
             (SplitRec.vI eis tau h w cs g re im) (fun v => v))
           (Pilot.ChainS.chainC4c true eis tau h cs w (SplitRec.vR eis tau h w cs g re im)
             (SplitRec.vI eis tau h w cs g re im) (fun v => v)) (fun _ a => a) &&& cs.mh7)
         (Pilot.ChainS.bodyC5c true eis tau h w cs g re im
           (Pilot.ChainS.chainC4c false eis tau h cs w (SplitRec.vR eis tau h w cs g re im)
             (SplitRec.vI eis tau h w cs g re im) (fun v => v))
           (Pilot.ChainS.chainC4c true eis tau h cs w (SplitRec.vR eis tau h w cs g re im)
             (SplitRec.vI eis tau h w cs g re im) (fun v => v)) (fun _ a => a) &&& cs.mh7) (fun a _ => a),
       Pilot.ChainS.chainC7 eis tau h cs w (SplitRec.vR eis tau h w cs g re im) (SplitRec.vI eis tau h w cs g re im)
         (Pilot.ChainS.bodyC5c false eis tau h w cs g re im
           (Pilot.ChainS.chainC4c false eis tau h cs w (SplitRec.vR eis tau h w cs g re im)
             (SplitRec.vI eis tau h w cs g re im) (fun v => v))
           (Pilot.ChainS.chainC4c true eis tau h cs w (SplitRec.vR eis tau h w cs g re im)
             (SplitRec.vI eis tau h w cs g re im) (fun v => v)) (fun _ a => a) &&& cs.mh7)
         (Pilot.ChainS.bodyC5c true eis tau h w cs g re im
           (Pilot.ChainS.chainC4c false eis tau h cs w (SplitRec.vR eis tau h w cs g re im)
             (SplitRec.vI eis tau h w cs g re im) (fun v => v))
           (Pilot.ChainS.chainC4c true eis tau h cs w (SplitRec.vR eis tau h w cs g re im)
             (SplitRec.vI eis tau h w cs g re im) (fun v => v)) (fun _ a => a) &&& cs.mh7) (fun _ b => b)] := by
  rw [SplitRec.cx_out ht h w cs g re im]
  simp only [SplitRec.r5, SplitRec.i5, w4r_eq ht, w4i_eq ht, c67_split ht, c3c_re ht, c3c_im ht, c4c_re ht,
    c4c_im ht, c5c_re ht, c5c_im ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem chainC4c_cps {α : Type} (co : Bool) (ht : ChainPXS.TwOK eis tau t0 t1) (h : ℕ) (cs : Pilot.ChainH.CS)
    (w V I : ℕ) (k : ℕ → α) :
    Pilot.ChainS.chainC4c co eis tau h cs w V I k = k (Pilot.ChainS.chainC4c co eis tau h cs w V I (fun v => v)) := by
  simp only [Pilot.ChainS.chainC4c, ChainUW.natStrict_eq, SplitRec.premul_pv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem chainC6_cps {α : Type} (ht : ChainPXS.TwOK eis tau t0 t1) (h : ℕ) (cs : Pilot.ChainH.CS) (w V I A B : ℕ)
    (k : ℕ → ℕ → α) :
    Pilot.ChainS.chainC6 eis tau h cs w V I A B k =
      k (Pilot.ChainS.chainC6 eis tau h cs w V I A B (fun a _ => a))
        (Pilot.ChainS.chainC6 eis tau h cs w V I A B (fun _ b => b)) := by
  simp only [Pilot.ChainS.chainC6, Pilot.ChainPX.karaX, ChainUW.natStrict_eq, SplitRec.premul_pv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem chainC7_cps {α : Type} (ht : ChainPXS.TwOK eis tau t0 t1) (h : ℕ) (cs : Pilot.ChainH.CS) (w V I X Y : ℕ)
    (k : ℕ → ℕ → α) :
    Pilot.ChainS.chainC7 eis tau h cs w V I X Y k =
      k (Pilot.ChainS.chainC7 eis tau h cs w V I X Y (fun a _ => a))
        (Pilot.ChainS.chainC7 eis tau h cs w V I X Y (fun _ b => b)) := by
  simp only [Pilot.ChainS.chainC7, Pilot.ChainPX.karaX, ChainUW.natStrict_eq, SplitRec.premul_pv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyC3c_L3c {α : Type} (co : Bool) (ht : ChainPXS.TwOK eis tau t0 t1) (h w m2 m3 m4 m5 m6 m7 : ℕ)
    (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (V I : ℕ) (k : Bool → ℕ → α) :
    Pilot.ChainS.bodyC3c co eis tau h w (Pilot.ChainS.cstL3c h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im V I k =
      Pilot.ChainS.bodyC3c co eis tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im V I k := by
  simp only [Pilot.ChainS.bodyC3c, Pilot.ChainS.cstL3c, Pilot.ChainH.cstS, ChainUW.natStrict_eq,
    ChainCXS.yforms_yv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem chainC4c_L45 {α : Type} (co : Bool) (ht : ChainPXS.TwOK eis tau t0 t1) (h w m2 m3 m4 m5 m6 m7 : ℕ)
    (V I : ℕ) (k : ℕ → α) :
    Pilot.ChainS.chainC4c co eis tau h (Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) w V I k =
      Pilot.ChainS.chainC4c co eis tau h (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) w V I k := by
  simp only [Pilot.ChainS.chainC4c, Pilot.ChainS.cstL45, Pilot.ChainH.cstS, ChainUW.natStrict_eq,
    SplitRec.premul_pv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyC5c_L45 {α : Type} (co : Bool) (ht : ChainPXS.TwOK eis tau t0 t1) (h w m2 m3 m4 m5 m6 m7 : ℕ)
    (g : Pilot.CheckP.CXSg) (re im : Pilot.Check95.WR) (A B : ℕ) (k : Bool → ℕ → α) :
    Pilot.ChainS.bodyC5c co eis tau h w (Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im A B k =
      Pilot.ChainS.bodyC5c co eis tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im A B k := by
  simp only [Pilot.ChainS.bodyC5c, Pilot.ChainS.cstL45, Pilot.ChainH.cstS, ChainUW.natStrict_eq,
    ChainCXS.yforms_yv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem chainC6_L47 {α : Type} (ht : ChainPXS.TwOK eis tau t0 t1) (h w m2 m3 m4 m5 m6 m7 : ℕ) (V I A B : ℕ)
    (k : ℕ → ℕ → α) :
    Pilot.ChainS.chainC6 eis tau h (Pilot.ChainS.cstL47 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) w V I A B k =
      Pilot.ChainS.chainC6 eis tau h (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) w V I A B k := by
  simp only [Pilot.ChainS.chainC6, Pilot.ChainS.cstL47, Pilot.ChainH.cstS, ChainUW.natStrict_eq,
    SplitRec.premul_pv ht]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem chainC7_L47 {α : Type} (ht : ChainPXS.TwOK eis tau t0 t1) (h w m2 m3 m4 m5 m6 m7 : ℕ) (V I X Y : ℕ)
    (k : ℕ → ℕ → α) :
    Pilot.ChainS.chainC7 eis tau h (Pilot.ChainS.cstL47 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) w V I X Y k =
      Pilot.ChainS.chainC7 eis tau h (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) w V I X Y k := by
  simp only [Pilot.ChainS.chainC7, Pilot.ChainS.cstL47, Pilot.ChainH.cstS, ChainUW.natStrict_eq,
    SplitRec.premul_pv ht]
end C
set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
theorem recCXc {vPF vPG v2 v3r v3i v4r v4i v5r v5i v67 NPF NPG N2 N3r N3i N4r N4i N5r N5i N67 E0 KF XF aF0 aF1
    aF2 E1 KV XV aV0 aV1 E2x E3 E4 K4 E5 K5 E67 h w m2 m3 m4 m5 m6 m7 lb hs ww nW tau : ℕ}
    {C2 C3 C4 C5 C67 CS6 : List ℕ} {eis : Bool} {t0 t1 : ℤ} (ht : ChainPXS.TwOK eis tau t0 t1)
    {g : Pilot.CheckP.CXSg} {re im : Pilot.Check95.WR}
    (hPF : vPF = Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyPF eis tau h w cs g re im
      (fun ok a1 a2 a3 => Pilot.CheckP.recB2 E0 KF (ok && Pilot.ChainS.fitW KF [a1, a2, a3]) XF [a1, a2, a3])))
    (hPG : vPG = Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyPG eis tau h w cs g re im
      (fun ok a1 a2 a3 => Pilot.ChainS.combV eis cs (Pilot.CheckP.xsgOf eis tau g)
        (Pilot.CheckP.fldAt aF0 KF vPF) (Pilot.CheckP.fldAt aF1 KF vPF) (Pilot.CheckP.fldAt aF2 KF vPF) a1 a2 a3
        (fun vr2 vi2 => Pilot.CheckP.recB2 E1 KV (ok && Pilot.ChainS.fitW KV [vr2, vi2]) XV [vr2, vi2]))))
    (h2 : v2 = Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.CheckP.withChk E2x true
      (Pilot.CheckP.extW lb hs ww nW C2 (Pilot.CheckP.bias2 cs [Pilot.CheckP.fldAt aV0 KV vPG,
        Pilot.CheckP.fldAt aV1 KV vPG]))))
    (h3r : v3r = Pilot.ChainS.cstL3c h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyC3c false eis tau h w cs g
      re im (Pilot.CheckP.fldAt aV0 KV vPG) (Pilot.CheckP.fldAt aV1 KV vPG)
      (fun ok v => Pilot.CheckP.withChk E3 ok (Pilot.CheckP.extW lb hs ww nW C3 [v]))))
    (h3i : v3i = Pilot.ChainS.cstL3c h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyC3c true eis tau h w cs g
      re im (Pilot.CheckP.fldAt aV0 KV vPG) (Pilot.CheckP.fldAt aV1 KV vPG)
      (fun ok v => Pilot.CheckP.withChk E3 ok (Pilot.CheckP.extW lb hs ww nW C3 [v]))))
    (h4r : v4r = Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.chainC4c false eis tau h cs w
      (Pilot.CheckP.fldAt aV0 KV vPG) (Pilot.CheckP.fldAt aV1 KV vPG)
      (fun v => Pilot.CheckP.recB2 E4 K4 (true && Pilot.ChainS.fitW K4 [v]) (Pilot.CheckP.extW lb hs ww nW C4 [v])
        [v])))
    (h4i : v4i = Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.chainC4c true eis tau h cs w
      (Pilot.CheckP.fldAt aV0 KV vPG) (Pilot.CheckP.fldAt aV1 KV vPG)
      (fun v => Pilot.CheckP.recB2 E4 K4 (true && Pilot.ChainS.fitW K4 [v]) (Pilot.CheckP.extW lb hs ww nW C4 [v])
        [v])))
    (h5r : v5r = Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyC5c false eis tau h w cs g
      re im (Pilot.CheckP.fldAt E4 K4 v4r) (Pilot.CheckP.fldAt E4 K4 v4i)
      (fun ok v => Pilot.natStrict (v &&& cs.mh7) (fun vh =>
        Pilot.CheckP.recB2 E5 K5 (ok && Pilot.ChainS.fitW K5 [vh]) (Pilot.CheckP.extW lb hs ww nW C5 [v]) [vh]))))
    (h5i : v5i = Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyC5c true eis tau h w cs g
      re im (Pilot.CheckP.fldAt E4 K4 v4r) (Pilot.CheckP.fldAt E4 K4 v4i)
      (fun ok v => Pilot.natStrict (v &&& cs.mh7) (fun vh =>
        Pilot.CheckP.recB2 E5 K5 (ok && Pilot.ChainS.fitW K5 [vh]) (Pilot.CheckP.extW lb hs ww nW C5 [v]) [vh]))))
    (h67 : v67 = Pilot.ChainS.cstL47 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.chainC6 eis tau h cs w
      (Pilot.CheckP.fldAt aV0 KV vPG) (Pilot.CheckP.fldAt aV1 KV vPG) (Pilot.CheckP.fldAt E4 K4 v4r)
      (Pilot.CheckP.fldAt E4 K4 v4i) (fun re6 im6 => Pilot.ChainS.chainC7 eis tau h cs w
        (Pilot.CheckP.fldAt aV0 KV vPG) (Pilot.CheckP.fldAt aV1 KV vPG) (Pilot.CheckP.fldAt E5 K5 v5r)
        (Pilot.CheckP.fldAt E5 K5 v5i)
        (fun re7 im7 => Pilot.CheckP.withChk E67 true (Pilot.CheckP.extW lb hs ww nW C67 [re6, im6, re7, im7])))))
    (kPF : Pilot.CheckP.ckTop NPF vPF = true) (kPG : Pilot.CheckP.ckTop NPG vPG = true)
    (k2 : Pilot.CheckP.ckTop N2 v2 = true) (k3r : Pilot.CheckP.ckTop N3r v3r = true)
    (k3i : Pilot.CheckP.ckTop N3i v3i = true) (k4r : Pilot.CheckP.ckTop N4r v4r = true)
    (k4i : Pilot.CheckP.ckTop N4i v4i = true) (k5r : Pilot.CheckP.ckTop N5r v5r = true)
    (k5i : Pilot.CheckP.ckTop N5i v5i = true) (k67 : Pilot.CheckP.ckTop N67 v67 = true)
    (nPF : NPF = E0 + 3 * KF) (xF : XF < 2^E0) (eF0 : aF0 = E0 + 0 * KF) (eF1 : aF1 = E0 + 1 * KF)
    (eF2 : aF2 = E0 + 2 * KF) (nPG : NPG = E1 + 2 * KV) (xV : XV < 2^E1) (eV0 : aV0 = E1 + 0 * KV)
    (eV1 : aV1 = E1 + 1 * KV) (n2 : N2 = E2x) (n3r : N3r = E3) (n3i : N3i = E3) (n4r : N4r = E4 + K4)
    (n4i : N4i = E4 + K4) (n5r : N5r = E5 + K5) (n5i : N5i = E5 + K5) (n67 : N67 = E67) (h3w : 3 * ww ≤ 128)
    (hE2 : (lb * nW + 256 * hs) * 2 ≤ E2x) (hE3 : (lb * nW + 256 * hs) * 1 ≤ E3)
    (hE4 : (lb * nW + 256 * hs) * 1 ≤ E4) (hE5 : (lb * nW + 256 * hs) * 1 ≤ E5)
    (hE67 : (lb * nW + 256 * hs) * 4 ≤ E67)
    (hC2 : C2 = [CS6.getD 0 0, CS6.getD 0 0]) (hC3 : C3 = [CS6.getD 1 0]) (hC4 : C4 = [CS6.getD 2 0])
    (hC5 : C5 = [CS6.getD 3 0]) (hC67 : C67 = [CS6.getD 4 0, CS6.getD 4 0, CS6.getD 5 0, CS6.getD 5 0])
    (htop : ∀ i < 6, (SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD (2 * i) 0 <
      2^(lb * (CS6.getD i 0 + nW)) ∧
      (SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD (2 * i + 1) 0 < 2^(lb * (CS6.getD i 0 + nW))) :
    (∃ C, C2.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 v2 =
      NdRecG.recC lb hs ww nW C (C2.getD 0 0) ((SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 0 0)) ∧
    (∃ C, C2.getD 1 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 1 v2 =
      NdRecG.recC lb hs ww nW C (C2.getD 1 0) ((SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 1 0)) ∧
    (∃ C, C3.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 v3r =
      NdRecG.recC lb hs ww nW C (C3.getD 0 0) ((SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 2 0)) ∧
    (∃ C, C3.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 v3i =
      NdRecG.recC lb hs ww nW C (C3.getD 0 0) ((SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 3 0)) ∧
    (∃ C, C4.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 (Pilot.CheckP.fldAt 0 E4 v4r) =
      NdRecG.recC lb hs ww nW C (C4.getD 0 0) ((SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 4 0)) ∧
    (∃ C, C4.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 (Pilot.CheckP.fldAt 0 E4 v4i) =
      NdRecG.recC lb hs ww nW C (C4.getD 0 0) ((SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 5 0)) ∧
    (∃ C, C5.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 (Pilot.CheckP.fldAt 0 E5 v5r) =
      NdRecG.recC lb hs ww nW C (C5.getD 0 0) ((SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 6 0)) ∧
    (∃ C, C5.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 (Pilot.CheckP.fldAt 0 E5 v5i) =
      NdRecG.recC lb hs ww nW C (C5.getD 0 0) ((SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 7 0)) ∧
    (∃ C, C67.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 v67 =
      NdRecG.recC lb hs ww nW C (C67.getD 0 0) ((SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 8 0)) ∧
    (∃ C, C67.getD 1 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 1 v67 =
      NdRecG.recC lb hs ww nW C (C67.getD 1 0) ((SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 9 0)) ∧
    (∃ C, C67.getD 2 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 2 v67 =
      NdRecG.recC lb hs ww nW C (C67.getD 2 0) ((SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 10 0)) ∧
    (∃ C, C67.getD 3 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 3 v67 =
      NdRecG.recC lb hs ww nW C (C67.getD 3 0) ((SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD 11 0)) := by
  subst hC2 hC3 hC4 hC5 hC67
  have hOB : SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im = _ :=
    (NdRecG.cstS_cps h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.CheckP.bodyCX eis tau h w cs g re im
      (fun _ F => Pilot.CheckP.bias2 cs F))).trans (cx_outX ht h w _ g re im)
  have eF := ((hPF.trans (SplitG.cstL2_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (SplitRec.bodyPF_L2 ht h w m2 m3 m4 m5 m6 m7 g re im _)).trans (SplitG.bodyPF_cps ht h w _ g re im _)
  have okF := SplitG.ok_of_recB2 kPF eF (nPF.trans rfl)
  obtain ⟨-, -, rbF, -⟩ := NdRecG.recB2_dec eF kPF (nPF.trans rfl) xF
    (SplitG.fitW_lt (ChainCXS.band_split okF).2)
  have rF0 := rbF 0 (by norm_num : 0 < 3)
  have rF1 := rbF 1 (by norm_num : 1 < 3)
  have rF2 := rbF 2 (by norm_num : 2 < 3)
  rw [← eF0, SplitRec.gd0] at rF0
  rw [← eF1, SplitRec.gd1] at rF1
  rw [← eF2, SplitRec.gd2] at rF2
  rw [rF0, rF1, rF2] at hPG
  have eG := ((((hPG.trans (SplitG.cstL2_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (SplitRec.bodyPG_L2 ht h w m2 m3 m4 m5 m6 m7 g re im _)).trans (SplitG.bodyPG_cps ht h w _ g re im _)).trans
    (SplitRec.combV_L2 eis h w m2 m3 m4 m5 m6 m7 _ _ _ _ _ _ _ _)).trans (SplitG.combV_cps eis _ _ _ _ _ _ _ _ _)
  have okG := SplitG.ok_of_recB2 kPG eG (nPG.trans rfl)
  obtain ⟨-, -, rbG, -⟩ := NdRecG.recB2_dec eG kPG (nPG.trans rfl) xV
    (SplitG.fitW_lt (ChainCXS.band_split okG).2)
  have rV0 := rbG 0 (by norm_num : 0 < 2)
  have rV1 := rbG 1 (by norm_num : 1 < 2)
  rw [← eV0, SplitRec.gd0] at rV0
  rw [← eV1, SplitRec.gd1] at rV1
  have rV0' : Pilot.CheckP.fldAt aV0 KV vPG =
      SplitRec.vR eis tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im := rV0
  have rV1' : Pilot.CheckP.fldAt aV1 KV vPG =
      SplitRec.vI eis tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) g re im := rV1
  rw [rV0', rV1'] at h2 h3r h3i h4r h4i h67
  have e2 := h2.trans (SplitG.cstL2_cps h w m2 m3 m4 m5 m6 m7 _)
  rw [SplitRec.bias2_two, SplitRec.L2_ms2, SplitRec.L2_mh2] at e2
  have f2 := NdRecG.fieldsC (fun i => (SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD i 0) e2
    (by rw [← n2]; exact k2) hE2 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exacts [(htop 0 (by norm_num)).1, (htop 0 (by norm_num)).2])
  have e3r := ((h3r.trans (SplitG.cstL3c_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyC3c_L3c false ht h w m2 m3 m4 m5 m6 m7 g re im _ _ _)).trans
    (SplitGX.bodyC3c_cps false ht h w _ g re im _ _ _)
  have f3r := NdRecG.fieldsC (fun i => (SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD (i + 2) 0) e3r
    (by rw [← n3r]; exact k3r) hE3 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exact (htop 1 (by norm_num)).1)
  have e3i := ((h3i.trans (SplitG.cstL3c_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyC3c_L3c true ht h w m2 m3 m4 m5 m6 m7 g re im _ _ _)).trans
    (SplitGX.bodyC3c_cps true ht h w _ g re im _ _ _)
  have f3i := NdRecG.fieldsC (fun i => (SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD (i + 3) 0) e3i
    (by rw [← n3i]; exact k3i) hE3 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exact (htop 1 (by norm_num)).2)
  have e4r := ((h4r.trans (SplitG.cstL45_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (chainC4c_L45 false ht h w m2 m3 m4 m5 m6 m7 _ _ _)).trans (chainC4c_cps false ht h _ w _ _ _)
  obtain ⟨rb4r, f4r⟩ := SplitRec.fieldsB
    (fun i => (SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD (i + 4) 0) e4r k4r
    (by rw [n4r, List.length_singleton, Nat.one_mul]) hE4 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exact (htop 2 (by norm_num)).1)
  have e4i := ((h4i.trans (SplitG.cstL45_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (chainC4c_L45 true ht h w m2 m3 m4 m5 m6 m7 _ _ _)).trans (chainC4c_cps true ht h _ w _ _ _)
  obtain ⟨rb4i, f4i⟩ := SplitRec.fieldsB
    (fun i => (SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD (i + 5) 0) e4i k4i
    (by rw [n4i, List.length_singleton, Nat.one_mul]) hE4 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exact (htop 2 (by norm_num)).2)
  have r4r := rb4r 0 (by norm_num : 0 < 1)
  have r4i := rb4i 0 (by norm_num : 0 < 1)
  rw [Nat.zero_mul, Nat.add_zero, SplitRec.gd0] at r4r r4i
  rw [r4r, r4i] at h5r h5i h67
  have e5r := ((h5r.trans (SplitG.cstL45_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyC5c_L45 false ht h w m2 m3 m4 m5 m6 m7 g re im _ _ _)).trans
    (SplitGX.bodyC5c_cps false ht h w _ g re im _ _ _)
  simp only [ChainUW.natStrict_eq, SplitRec.L45_mh7] at e5r
  obtain ⟨rb5r, f5r⟩ := SplitRec.fieldsB
    (fun i => (SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD (i + 6) 0) e5r k5r
    (by rw [n5r, List.length_singleton, Nat.one_mul]) hE5 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exact (htop 3 (by norm_num)).1)
  have e5i := ((h5i.trans (SplitG.cstL45_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyC5c_L45 true ht h w m2 m3 m4 m5 m6 m7 g re im _ _ _)).trans
    (SplitGX.bodyC5c_cps true ht h w _ g re im _ _ _)
  simp only [ChainUW.natStrict_eq, SplitRec.L45_mh7] at e5i
  obtain ⟨rb5i, f5i⟩ := SplitRec.fieldsB
    (fun i => (SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD (i + 7) 0) e5i k5i
    (by rw [n5i, List.length_singleton, Nat.one_mul]) hE5 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exact (htop 3 (by norm_num)).2)
  have r5r := rb5r 0 (by norm_num : 0 < 1)
  have r5i := rb5i 0 (by norm_num : 0 < 1)
  rw [Nat.zero_mul, Nat.add_zero, SplitRec.gd0] at r5r r5i
  rw [r5r, r5i] at h67
  have e67 := ((((h67.trans (SplitG.cstL47_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (chainC6_L47 ht h w m2 m3 m4 m5 m6 m7 _ _ _ _ _)).trans (chainC6_cps ht h _ w _ _ _ _ _)).trans
    (chainC7_L47 ht h w m2 m3 m4 m5 m6 m7 _ _ _ _ _)).trans (chainC7_cps ht h _ w _ _ _ _ _)
  have f67 := NdRecG.fieldsC (fun i => (SplitRec.obC eis tau h w m2 m3 m4 m5 m6 m7 g re im).getD (i + 8) 0) e67
    (by rw [← n67]; exact k67) hE67 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exacts [(htop 4 (by norm_num)).1, (htop 4 (by norm_num)).2, (htop 5 (by norm_num)).1,
        (htop 5 (by norm_num)).2])
  exact ⟨f2 0 (by norm_num), f2 1 (by norm_num), f3r 0 (by norm_num), f3i 0 (by norm_num), f4r 0 (by norm_num),
    f4i 0 (by norm_num), f5r 0 (by norm_num), f5i 0 (by norm_num), f67 0 (by norm_num), f67 1 (by norm_num),
    f67 2 (by norm_num), f67 3 (by norm_num)⟩
end CutSound.SplitRecA
end
end
section
noncomputable section
namespace CutSound.S1G57
open CutSound.S1Gen CutSound.SegQ CutSound.SegPSem
def segs : List (Pilot.SegBox Pilot.Q57.sg) := Pilot.S57.s19 ++ Pilot.S57.s20 ++ Pilot.S57.s21
theorem ok : segs.all (fun x => Pilot.Q57.okS x.1 x.2.2.2.2.val) = true := by
  unfold segs
  exact all_append _ _ _ (all_append _ _ _ Pilot.S57.ok19 Pilot.S57.ok20) Pilot.S57.ok21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def hl : Pilot.WordsP.hsOf Pilot.Q57.rs = segs.map (fun x => x.1) := by decide +kernel
theorem lval : Pilot.S57.l19 ++ Pilot.S57.l20 ++ Pilot.S57.l21 = segs.map (fun x => x.2.2.2.2.val) := by
  unfold Pilot.S57.l19 Pilot.S57.l20 Pilot.S57.l21 segs
  simp only [List.map_append]
theorem flags : ∀ x ∈ segs, Pilot.Q57.okS x.1 (@sgOf Pilot.Q57.sg x) = true :=
  segbox_flags (sg := Pilot.Q57.sg) (okS := Pilot.Q57.okS) segs ok
theorem cover : Edge.Covers 138900 1 (Edge.unit Pilot.Q57.seed) := by
  have lo := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 138900 by norm_num) 12
  have hi := Real.exp_bound' (n:=12) (show (0 : ℝ) ≤ 1 / 138900 by norm_num)
    (show (1 : ℝ) / 138900 ≤ 1 by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at lo hi
  change (Pilot.Q57.seed : ℝ) ≤ (Edge.scale : ℝ) * Real.exp (1 / 138900) ∧
    (Edge.scale : ℝ) * Real.exp (1 / 138900) ≤ ((Pilot.Q57.seed + 1 : ℕ) : ℝ)
  norm_num only [Pilot.Q57.seed, Edge.scale_val, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  constructor <;> linarith only [lo, hi]
theorem hodd : 57 / 2 * 2 + 1 = 57 := by norm_num
theorem hq3 : 3 ≤ 57 := by norm_num
theorem hcap : 1000000001 < 2^32 := by norm_num
set_option maxRecDepth 65536 in
def hqL : (Hist.phasePrimes 57).length ≤ 11 := by decide +kernel
theorem hrange : ∀ h ∈ [14, 13, 12, 9, 8, 7, 6, 5, 3], 3 ≤ h ∧ h ≤ 17 := by decide
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def mhi : ∀ h ∈ [14, 13, 12, 9, 8, 7, 6, 5, 3], (HEdge.mhi Pilot.Q57.seed h).1 ≤ 2^161 ∧ (HEdge.mhi Pilot.Q57.seed h).2 ≤ 2^161 := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def hel : segs.all (fun x => decide (x.2.2.2.1 < 2^40) && decide (x.1 ∈ [14, 13, 12, 9, 8, 7, 6, 5, 3])) = true := by
  decide +kernel
theorem elem {x : Pilot.SegBox Pilot.Q57.sg} (hx : x ∈ segs) :
    x.2.2.2.1 < 2^40 ∧ (HEdge.mhi Pilot.Q57.seed x.1).1 ≤ 2^161 ∧ (HEdge.mhi Pilot.Q57.seed x.1).2 ≤ 2^161 ∧
      3 ≤ x.1 ∧ x.1 ≤ 17 := by
  have h1 := List.all_eq_true.mp hel x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1, (mhi x.1 h1.2).1, (mhi x.1 h1.2).2, (hrange x.1 h1.2).1, (hrange x.1 h1.2).2⟩
set_option maxRecDepth 65536 in
def cfgOk : cfgOkQ 57 Pilot.Q57.cfg = true := by decide +kernel
set_option maxRecDepth 65536 in
def tOk : tOkQ 57 27 Pilot.Q57.us = true := by decide +kernel
set_option maxRecDepth 65536 in
def srt : CutSound.SegQB.cfgSorted Pilot.Q57.cfg = true := by decide +kernel
set_option maxRecDepth 65536 in
def t16 : Pilot.Q57.us.length * 127 < 2^16 := by decide +kernel
theorem okP {x : Pilot.SegBox Pilot.Q57.sg} (hx : x ∈ segs) :
    Pilot.SegP.okSegP 27 984 x.1 (Pilot.SegP.segRecP 57 Pilot.Q57.seed 1000000001 174143 27 Pilot.Q57.us Pilot.Q57.cfg x.1 x.2.1 x.2.2.1 x.2.2.2.1) = true := by
  have h := flags x hx
  unfold Pilot.Q57.okS sgOf Pilot.Q57.sg at h
  obtain ⟨hj, hb1, hb2, h3, h17⟩ := elem hx
  rw [CutSound.SegQB.segRecB_eq cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap cfgOk srt tOk t16] at h
  exact h
theorem part {x : Pilot.SegBox Pilot.Q57.sg} (hx : x ∈ segs) {pfx sfx : Pilot.SegP.Cfg} {hs w fs mode bia : ℕ}
    {es : List (ℕ × ℕ × Bool)} (hsplit : Pilot.Q57.cfg = pfx ++ (hs, w, fs, mode, bia, es) :: sfx) :
    (x.2.2.2.2.val >>> (Pilot.SegP.nl x.1 * cfgWQ pfx)) &&& Pilot.lowMask (Pilot.SegP.nl x.1 * (hs * w)) =
      partW x.1 hs w fs bia (Nat.mod (x.2.2.2.1 - 3 * 174143) 3) (bcnt 57 138900 1000000001 x.1 x.2.2.2.1) es := by
  obtain ⟨hj, hb1, hb2, h3, h17⟩ := elem hx
  rw [val_eq x]
  unfold sgOf Pilot.Q57.sg
  rw [CutSound.SegQB.segRecB_eq cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap cfgOk srt tOk t16]
  exact SegPBatch.batchP_part cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap cfgOk tOk (okP hx) hsplit
theorem tslice {x : Pilot.SegBox Pilot.Q57.sg} (hx : x ∈ segs) :
    (x.2.2.2.2.val >>> (Pilot.SegP.nl x.1 * cfgWQ Pilot.Q57.cfg)) &&& Pilot.lowMask ((1 <<< x.1) * 27) =
      tslW x.1 27 Pilot.Q57.us (bcnt 57 138900 1000000001 x.1 x.2.2.2.1) := by
  obtain ⟨hj, hb1, hb2, h3, h17⟩ := elem hx
  rw [val_eq x]
  unfold sgOf Pilot.Q57.sg
  rw [CutSound.SegQB.segRecB_eq cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap cfgOk srt tOk t16]
  exact SegPBatch.batchP_T cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap cfgOk tOk (okP hx)
end CutSound.S1G57
end
end
section
noncomputable section
namespace CutSound.MulGenT
open ClassQ
theorem ruleTP_trans {e : ℕ} {w1 w2 w3 w4 : Prop} [Decidable w1] [Decidable w2] [Decidable w3] [Decidable w4]
    {t0 t1 x1 x2 p1 p2 q1 q2 g1 g2 s1 s2 r1 r2 : ℤ}
    (hc : (if w1 then 1 else 0) + (if w2 then 1 else 0) = (if w3 then 1 else 0) + (if w4 then (1 : ℕ) else 0))
    (h1 : LaneQT.RuleTP e w1 t0 t1 x1 x2 p1 p2 q1 q2) (h2 : LaneQT.RuleTP e w2 t0 t1 q1 q2 g1 g2 s1 s2)
    (h3 : LaneQT.RuleTP e w3 t0 t1 p1 p2 g1 g2 r1 r2) : LaneQT.RuleTP e w4 t0 t1 x1 x2 r1 r2 s1 s2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases he : e = 0
    · right
      obtain rfl := h2.1.resolve_left (fun hne => hne he)
      obtain rfl := h1.1.resolve_left (fun hne => hne he)
      obtain rfl := h3.1.resolve_left (fun hne => hne he)
      ring
    · exact Or.inl he
  · by_cases he : e = 5
    · right
      obtain rfl := h2.2.1.resolve_left (fun hne => hne he)
      obtain rfl := h1.2.1.resolve_left (fun hne => hne he)
      obtain rfl := h3.2.1.resolve_left (fun hne => hne he)
      split_ifs at hc ⊢ <;> first | omega | ring
    · exact Or.inl he
  · by_cases he : e = 1
    · right
      obtain ⟨rfl, rfl⟩ := h2.2.2.1.resolve_left (fun hne => hne he)
      obtain ⟨rfl, rfl⟩ := h1.2.2.1.resolve_left (fun hne => hne he)
      obtain ⟨rfl, rfl⟩ := h3.2.2.1.resolve_left (fun hne => hne he)
      split_ifs at hc ⊢ <;> first | omega | (constructor <;> ring)
    · exact Or.inl he
  · by_cases he : e = 3
    · right
      obtain ⟨rfl, rfl⟩ := h2.2.2.2.resolve_left (fun hne => hne he)
      obtain ⟨rfl, rfl⟩ := h1.2.2.2.resolve_left (fun hne => hne he)
      obtain ⟨rfl, rfl⟩ := h3.2.2.2.resolve_left (fun hne => hne he)
      split_ifs at hc ⊢ <;> first | omega | (constructor <;> ring)
    · exact Or.inl he
theorem mod_two {a h : ℕ} (ha : a < h + h) : Nat.mod a h = if h ≤ a then a - h else a := by
  by_cases hh : h ≤ a
  · rw [if_pos hh]
    have e1 : Nat.mod a h = Nat.mod (a - h) h := Nat.mod_eq_sub_mod hh
    have e2 : Nat.mod (a - h) h = a - h := Nat.mod_eq_of_lt (show a - h < h by omega)
    rw [e1, e2]
  · rw [if_neg hh]
    exact (Nat.mod_eq_of_lt (show a < h by omega) : Nat.mod a h = a)
theorem carry_cocycle {a b c h u v : ℕ} (ha : a < h) (hb : b < h) (hc : c < h) (hu : u = Nat.mod (a + b) h)
    (hv : v = Nat.mod (b + c) h) :
    (if h ≤ a + b then 1 else 0) + (if h ≤ u + c then 1 else 0) =
      (if h ≤ b + c then 1 else 0) + (if h ≤ a + v then (1 : ℕ) else 0) := by
  rw [mod_two (show a + b < h + h by omega)] at hu
  rw [mod_two (show b + c < h + h by omega)] at hv
  split_ifs at hu hv ⊢ <;> omega
def genBT (t : Pilot.NodesL.Tab) (q h : ℕ) (kd : List ℕ) (tr ti : List ℤ) (gs pa pg dp : List ℕ) : Bool :=
  Pilot.NodesL.allBelow t.nc (fun a => decide (t.slA a < h) && Pilot.NodesL.allBelow gs.length (fun i =>
    decide (gs.getD i 0 < t.nc ∧ t.slA (mulIx t q a (gs.getD i 0)) = Nat.mod (t.slA a + t.slA (gs.getD i 0)) h) &&
    Pilot.NodesL.allBelow t.J (fun j => decide (LaneQT.RuleTP (kd.getD j 0) (h ≤ t.slA a + t.slA (gs.getD i 0))
      (tr.getD j 1) (ti.getD j 0) (t.chA j a) (t.chA (j + 1) a) (t.chA j (gs.getD i 0))
      (t.chA (j + 1) (gs.getD i 0)) (t.chA j (mulIx t q a (gs.getD i 0)))
      (t.chA (j + 1) (mulIx t q a (gs.getD i 0))))))) &&
  Pilot.NodesL.allBelow t.nc (fun b => decide ((pg.getD b 0 < gs.length ∧ gs.getD (pg.getD b 0) 0 = b) ∨
    (pa.getD b 0 < t.nc ∧ pg.getD b 0 < gs.length ∧ mulIx t q (pa.getD b 0) (gs.getD (pg.getD b 0) 0) = b ∧
      dp.getD (pa.getD b 0) 0 < dp.getD b 0)))
theorem genBT_spec {t : Pilot.NodesL.Tab} {q h : ℕ} {kd : List ℕ} {tr ti : List ℤ} {gs pa pg dp : List ℕ}
    (hG : genBT t q h kd tr ti gs pa pg dp = true) :
    (∀ a < t.nc, t.slA a < h ∧ ∀ i < gs.length,
      (gs.getD i 0 < t.nc ∧ t.slA (mulIx t q a (gs.getD i 0)) = Nat.mod (t.slA a + t.slA (gs.getD i 0)) h) ∧
      ∀ j < t.J, LaneQT.RuleTP (kd.getD j 0) (h ≤ t.slA a + t.slA (gs.getD i 0)) (tr.getD j 1) (ti.getD j 0)
        (t.chA j a) (t.chA (j + 1) a) (t.chA j (gs.getD i 0)) (t.chA (j + 1) (gs.getD i 0))
        (t.chA j (mulIx t q a (gs.getD i 0))) (t.chA (j + 1) (mulIx t q a (gs.getD i 0)))) ∧
    ∀ b < t.nc, (pg.getD b 0 < gs.length ∧ gs.getD (pg.getD b 0) 0 = b) ∨
      (pa.getD b 0 < t.nc ∧ pg.getD b 0 < gs.length ∧ mulIx t q (pa.getD b 0) (gs.getD (pg.getD b 0) 0) = b ∧
        dp.getD (pa.getD b 0) 0 < dp.getD b 0) := by
  unfold genBT at hG
  simp only [Bool.and_eq_true, allBelow_iff, decide_eq_true_eq] at hG
  exact hG
section Units
variable {q : ℕ} [NeZero q]
def PRT (t : Pilot.NodesL.Tab) (h : ℕ) (kd : List ℕ) (tr ti : List ℤ) (y : (ZMod q)ˣ) : Prop :=
  ∀ x : (ZMod q)ˣ, slq t (x * y) = Nat.mod (slq t x + slq t y) h ∧ ∀ j < t.J, LaneQT.RuleTP (kd.getD j 0)
    (h ≤ slq t x + slq t y) (tr.getD j 1) (ti.getD j 0) (chq t j x) (chq t (j + 1) x) (chq t j y)
    (chq t (j + 1) y) (chq t j (x * y)) (chq t (j + 1) (x * y))
theorem slq_lt {t : Pilot.NodesL.Tab} {h : ℕ} {kd : List ℕ} {tr ti : List ℤ} {gs pa pg dp : List ℕ}
    (hR : resB t q = true) (hG : genBT t q h kd tr ti gs pa pg dp = true) (x : (ZMod q)ˣ) : slq t x < h :=
  ((genBT_spec hG).1 (ixq t x) (ix_spec hR x).1).1
theorem pr_genT {t : Pilot.NodesL.Tab} {h : ℕ} {kd : List ℕ} {tr ti : List ℤ} {gs pa pg dp : List ℕ}
    (hR : resB t q = true) (hG : genBT t q h kd tr ti gs pa pg dp = true) {i : ℕ} (hi : i < gs.length) :
    PRT t h kd tr ti (kq q (t.res.getD (gs.getD i 0) 0)) := by
  intro x
  obtain ⟨_, hA⟩ := (genBT_spec hG).1 (ixq t x) (ix_spec hR x).1
  obtain ⟨⟨hg, hs⟩, hr⟩ := hA i hi
  have hgi : ixq t (kq q (t.res.getD (gs.getD i 0) 0)) = gs.getD i 0 := ix_res hR hg
  have hm : ixq t (x * kq q (t.res.getD (gs.getD i 0) 0)) = mulIx t q (ixq t x) (gs.getD i 0) := by
    rw [ix_mul hR, hgi]
  refine ⟨?_, fun j hj => ?_⟩
  · unfold slq
    rw [hm, hgi]
    exact hs
  · show LaneQT.RuleTP (kd.getD j 0)
      (h ≤ t.slA (ixq t x) + t.slA (ixq t (kq q (t.res.getD (gs.getD i 0) 0)))) (tr.getD j 1) (ti.getD j 0)
      (t.chA j (ixq t x)) (t.chA (j + 1) (ixq t x)) (t.chA j (ixq t (kq q (t.res.getD (gs.getD i 0) 0))))
      (t.chA (j + 1) (ixq t (kq q (t.res.getD (gs.getD i 0) 0))))
      (t.chA j (ixq t (x * kq q (t.res.getD (gs.getD i 0) 0))))
      (t.chA (j + 1) (ixq t (x * kq q (t.res.getD (gs.getD i 0) 0))))
    rw [hm, hgi]
    exact hr j hj
theorem pr_compT {t : Pilot.NodesL.Tab} {h : ℕ} {kd : List ℕ} {tr ti : List ℤ} {y g : (ZMod q)ˣ}
    (hlt : ∀ x : (ZMod q)ˣ, slq t x < h) (Py : PRT t h kd tr ti y) (Pg : PRT t h kd tr ti g) :
    PRT t h kd tr ti (y * g) := by
  intro x
  rw [← mul_assoc]
  obtain ⟨s1, r1⟩ := Py x
  obtain ⟨s2, r2⟩ := Pg (x * y)
  obtain ⟨s3, r3⟩ := Pg y
  refine ⟨?_, fun j hj =>
    ruleTP_trans (carry_cocycle (hlt x) (hlt y) (hlt g) s1 s3) (r1 j hj) (r2 j hj) (r3 j hj)⟩
  rw [s2, s1, s3]
  exact MulGen.mod_assoc3 (slq t x) (slq t y) (slq t g) h
theorem pr_allT {t : Pilot.NodesL.Tab} {h : ℕ} {kd : List ℕ} {tr ti : List ℤ} {gs pa pg dp : List ℕ}
    (hR : resB t q = true) (hG : genBT t q h kd tr ti gs pa pg dp = true) :
    ∀ n, ∀ y : (ZMod q)ˣ, dp.getD (ixq t y) 0 < n → PRT t h kd tr ti y := by
  have hlt := slq_lt hR hG
  intro n
  induction n with
  | zero =>
    intro y hy
    exact absurd hy (Nat.not_lt_zero _)
  | succ n ih =>
    intro y hy
    have hb := (ix_spec hR y).1
    rcases (genBT_spec hG).2 (ixq t y) hb with ⟨hi, he⟩ | ⟨hp, hi, hm, hd⟩
    · have hgn : gs.getD (pg.getD (ixq t y) 0) 0 < t.nc := by
        rw [he]
        exact hb
      have e : y = kq q (t.res.getD (gs.getD (pg.getD (ixq t y) 0) 0) 0) := by
        apply MulGen.ix_inj hR
        rw [ix_res hR hgn]
        exact he.symm
      rw [e]
      exact pr_genT hR hG hi
    · have hgn : gs.getD (pg.getD (ixq t y) 0) 0 < t.nc :=
        (((genBT_spec hG).1 (ixq t y) hb).2 (pg.getD (ixq t y) 0) hi).1.1
      have e : y = kq q (t.res.getD (pa.getD (ixq t y) 0) 0) *
          kq q (t.res.getD (gs.getD (pg.getD (ixq t y) 0) 0) 0) := by
        apply MulGen.ix_inj hR
        rw [ix_mul hR, ix_res hR hp, ix_res hR hgn]
        exact hm.symm
      have hy' : dp.getD (ixq t (kq q (t.res.getD (pa.getD (ixq t y) 0) 0))) 0 < n := by
        rw [ix_res hR hp]
        omega
      rw [e]
      exact pr_compT hlt (ih _ hy') (pr_genT hR hG hi)
theorem mulBT_of_gen {t : Pilot.NodesL.Tab} {h : ℕ} {kd : List ℕ} {tr ti : List ℤ} {gs pa pg dp : List ℕ}
    (hR : resB t q = true) (hG : genBT t q h kd tr ti gs pa pg dp = true) : LaneQT.mulBT t q h kd tr ti = true := by
  have hP : ∀ y : (ZMod q)ˣ, PRT t h kd tr ti y := fun y => pr_allT hR hG _ y (Nat.lt_succ_self _)
  unfold LaneQT.mulBT
  simp only [Bool.and_eq_true, allBelow_iff, decide_eq_true_eq]
  intro a ha
  refine ⟨((genBT_spec hG).1 a ha).1, fun b hb => ?_⟩
  have ea := ix_res hR ha
  have eb := ix_res hR hb
  obtain ⟨hs, hr⟩ := hP (kq q (t.res.getD b 0)) (kq q (t.res.getD a 0))
  have em : ixq t (kq q (t.res.getD a 0) * kq q (t.res.getD b 0)) = mulIx t q a b := by
    rw [ix_mul hR, ea, eb]
  refine ⟨?_, fun j hj => ?_⟩
  · have e := hs
    unfold slq at e
    rw [em, ea, eb] at e
    exact e
  · have e : LaneQT.RuleTP (kd.getD j 0)
        (h ≤ t.slA (ixq t (kq q (t.res.getD a 0))) + t.slA (ixq t (kq q (t.res.getD b 0)))) (tr.getD j 1)
        (ti.getD j 0) (t.chA j (ixq t (kq q (t.res.getD a 0)))) (t.chA (j + 1) (ixq t (kq q (t.res.getD a 0))))
        (t.chA j (ixq t (kq q (t.res.getD b 0)))) (t.chA (j + 1) (ixq t (kq q (t.res.getD b 0))))
        (t.chA j (ixq t (kq q (t.res.getD a 0) * kq q (t.res.getD b 0))))
        (t.chA (j + 1) (ixq t (kq q (t.res.getD a 0) * kq q (t.res.getD b 0)))) := hr j hj
    rw [em, ea, eb] at e
    exact e
end Units
end CutSound.MulGenT
end
end
section
namespace CutSound.LinQGT57
def kd : List ℕ := [0, 0, 3, 2, 3, 2]
def tr : List ℤ := [1, 1, -1, 1, -1, 1]
def ti : List ℤ := [0, 0, -1, 0, -1, 0]
def gs : List ℕ := [1, 3]
def pa : List ℕ := [14, 0, 1, 0, 20, 2, 1, 15, 9, 4, 5, 30, 2, 31, 10, 3, 17, 9, 24, 18, 10, 25, 4, 33, 5, 19, 12, 26, 20, 34, 27, 6, 35, 13, 7, 17]
def pg : List ℕ := [1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0]
def dp : List ℕ := [5, 0, 1, 0, 5, 2, 1, 2, 7, 6, 3, 6, 2, 3, 4, 1, 8, 7, 4, 5, 4, 7, 6, 5, 3, 6, 3, 4, 5, 4, 5, 2, 9, 4, 3, 8]
def dvd : 57 ∣ LogShort.wheel := LogShort.modulus_dvd_wheel (by decide)
def res : ClassQ.resB Pilot.LinT.t57 57 = true := by decide +kernel
def gen : MulGenT.genBT Pilot.LinT.t57 57 6 kd tr ti gs pa pg dp = true := by decide +kernel
def mul : LaneQT.mulBT Pilot.LinT.t57 57 6 kd tr ti = true := MulGenT.mulBT_of_gen res gen
def kds : ∀ j < Pilot.LinT.t57.J, kd.getD j 0 = 0 ∨ kd.getD j 0 = 1 ∨ kd.getD j 0 = 3 ∨ kd.getD j 0 = 5 ∨
    (kd.getD j 0 = 2 ∧ 1 ≤ j ∧ (kd.getD (j - 1) 0 = 1 ∨ kd.getD (j - 1) 0 = 3)) := by decide +kernel
def chk : DomQ.chB Pilot.LinT.t57 kd = true := by decide +kernel
end CutSound.LinQGT57
end
