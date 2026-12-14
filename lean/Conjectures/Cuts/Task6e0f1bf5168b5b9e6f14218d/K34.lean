import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K17
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K00
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K20
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K33
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K03
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K32
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd87x2
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MNodes
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K15
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K26
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K16
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K19
section
namespace CutSound.LongQ15
open Density Rank Period
def ps : List ℕ := [2, 7, 11, 13, 17, 23]
set_option maxHeartbeats 0 in
theorem profile : Bounds 782782 253440 3911534 4164974 :=
  test_sound (ps:=ps) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
def fbase := (step 2 23 1 (step 2 17 1 (step 2 13 1 (step 2 11 1 (step 2 7 1 (rank0 2))))))
theorem rbase : RankCorrect 2 782782 fbase := by
  have a0 := initial (q:=2) (by decide)
  have a1 := extend (p:=7) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p:=11) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p:=13) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p:=17) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p:=23) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  exact a5
set_option maxHeartbeats 0 in
theorem bound : ErrorBound 15 LogShort.wheel (rho 15) ((6058144 : ℝ) / 35581) := by
  have t := base_of_bounds (q:=15) (by decide) (by decide) (by decide) profile
    (origins (e:=62474610) (z:=104371) (by decide) rbase (by decide +kernel))
  have t1 := lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p:=37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p:=41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho,denominator,numerator,show Nat.totient 15 = 8 by decide] at z ⊢
  exact z
def rankq := (step 15 41 11 (step 15 37 13 (step 15 31 1 (step 15 29 14 (step 15 23 2 (step 15 19 4 (step 15 17 8 (step 15 13 7 (step 15 11 11 (step 15 7 13 (step 15 2 8 (rank0 15))))))))))))
theorem correct : RankCorrect 15 304250263527210 rankq := by
  have h0 := initial (q:=15) (by decide)
  have h1 := extend (p:=2) (z:=8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p:=7) (z:=13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p:=11) (z:=11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p:=13) (z:=7) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p:=17) (z:=8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p:=19) (z:=4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p:=23) (z:=2) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p:=29) (z:=14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p:=31) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p:=37) (z:=13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p:=41) (z:=11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11
set_option maxHeartbeats 0 in
theorem endpoint : SharpLong.AtEndpoint 15 LogShort.wheel (rho 15) 1000000000 (endpointError 15 16551884186708640) :=
  endpoint_of_rank correct (by decide) (by decide) (by decide) (by decide +kernel)
theorem longCert : LongCert 15 234 := by
  refine ⟨(6058144 : ℝ) / 35581, endpointError 15 16551884186708640, by norm_num, ?_, ?_, bound, endpoint⟩
  · unfold endpointError; positivity
  · norm_num [endpointError, denominator, show Nat.totient 15 = 8 by decide]
end CutSound.LongQ15
namespace CutSound.LongQ85
open Density Rank Period
def ps : List ℕ := [2, 3, 7, 11, 13, 19, 29]
set_option maxHeartbeats 0 in
theorem profile : Bounds 3309306 725760 24531528 25257288 :=
  test_sound (ps:=ps) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
def fbase := (step 2 29 1 (step 2 19 1 (step 2 13 1 (step 2 11 1 (step 2 7 1 (step 2 3 1 (rank0 2)))))))
theorem rbase : RankCorrect 2 3309306 fbase := by
  have a0 := initial (q:=2) (by decide)
  have a1 := extend (p:=3) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p:=7) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p:=11) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p:=13) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p:=19) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extend (p:=29) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
set_option maxHeartbeats 0 in
theorem bound : ErrorBound 85 LogShort.wheel (rho 85) ((229126784 : ℝ) / 1339481) := by
  have t := base_of_bounds (q:=85) (by decide) (by decide) (by decide) profile
    (origins (e:=3007289040) (z:=3270373) (by decide) rbase (by decide +kernel))
  have t1 := lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p:=37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p:=41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have final := wheel_transfer t4 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho,denominator,numerator,show Nat.totient 85 = 64 by decide] at z ⊢
  exact z
def rankq := (step 85 41 56 (step 85 37 23 (step 85 31 11 (step 85 29 44 (step 85 23 37 (step 85 19 9 (step 85 13 72 (step 85 11 31 (step 85 7 73 (step 85 3 57 (step 85 2 43 (rank0 85))))))))))))
theorem correct : RankCorrect 85 304250263527210 rankq := by
  have h0 := initial (q:=85) (by decide)
  have h1 := extend (p:=2) (z:=43) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p:=3) (z:=57) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p:=7) (z:=73) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p:=11) (z:=31) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p:=13) (z:=72) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p:=19) (z:=9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p:=23) (z:=37) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p:=29) (z:=44) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p:=31) (z:=11) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p:=37) (z:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p:=41) (z:=56) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11
set_option maxHeartbeats 0 in
theorem endpoint : SharpLong.AtEndpoint 85 LogShort.wheel (rho 85) 1000000000 (endpointError 85 401124217285102080) :=
  endpoint_of_rank correct (by decide) (by decide) (by decide) (by decide +kernel)
theorem longCert : LongCert 85 249 := by
  refine ⟨(229126784 : ℝ) / 1339481, endpointError 85 401124217285102080, by norm_num, ?_, ?_, bound, endpoint⟩
  · unfold endpointError; positivity
  · norm_num [endpointError, denominator, show Nat.totient 85 = 64 by decide]
end CutSound.LongQ85
namespace CutSound.LongQ91
open Density Rank Period
def ps : List ℕ := [2, 3, 5, 11, 17, 19, 23]
set_option maxHeartbeats 0 in
theorem profile : Bounds 2451570 506880 16165710 16672590 :=
  test_sound (ps:=ps) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
def fbase := (step 2 23 1 (step 2 19 1 (step 2 17 1 (step 2 11 1 (step 2 5 1 (step 2 3 1 (rank0 2)))))))
theorem rbase : RankCorrect 2 2451570 fbase := by
  have a0 := initial (q:=2) (by decide)
  have a1 := extend (p:=3) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p:=5) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p:=11) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p:=17) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p:=19) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extend (p:=23) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
set_option maxHeartbeats 0 in
theorem bound : ErrorBound 91 LogShort.wheel (rho 91) ((100068160 : ℝ) / 676039) := by
  have t := base_of_bounds (q:=91) (by decide) (by decide) (by decide) profile
    (origins (e:=2063905800) (z:=80821) (by decide) rbase (by decide +kernel))
  have t1 := lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p:=37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p:=41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have final := wheel_transfer t4 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho,denominator,numerator,show Nat.totient 91 = 72 by decide] at z ⊢
  exact z
def rankq := (step 91 41 20 (step 91 37 32 (step 91 31 47 (step 91 29 22 (step 91 23 4 (step 91 19 24 (step 91 17 75 (step 91 11 58 (step 91 5 73 (step 91 3 61 (step 91 2 46 (rank0 91))))))))))))
theorem correct : RankCorrect 91 304250263527210 rankq := by
  have h0 := initial (q:=91) (by decide)
  have h1 := extend (p:=2) (z:=46) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p:=3) (z:=61) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p:=5) (z:=73) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p:=11) (z:=58) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p:=17) (z:=75) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p:=19) (z:=24) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p:=23) (z:=4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p:=29) (z:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p:=31) (z:=47) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p:=37) (z:=32) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p:=41) (z:=20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11
set_option maxHeartbeats 0 in
theorem endpoint : SharpLong.AtEndpoint 91 LogShort.wheel (rho 91) 1000000000 (endpointError 91 419134493184256080) :=
  endpoint_of_rank correct (by decide) (by decide) (by decide) (by decide +kernel)
theorem longCert : LongCert 91 217 := by
  refine ⟨(100068160 : ℝ) / 676039, endpointError 91 419134493184256080, by norm_num, ?_, ?_, bound, endpoint⟩
  · unfold endpointError; positivity
  · norm_num [endpointError, denominator, show Nat.totient 91 = 72 by decide]
end CutSound.LongQ91
end
section
noncomputable section
namespace CutSound.Inst85G
def D85 : PDesc.PDesc := ⟨25300, 1400028, 95158, 429141, 262887, 1, 1, 285475, 1572896, 8, 29, 9, 27, 9, 27, 81, 25,
  1744, 567008, 471851, 376694, 281538, 186380, 91224, 567007, 471849, 376691, 281534, 186375, 91218, 432, 464⟩
theorem N85 : PDesc.NumOK D85 where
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
theorem X85 : PDesc.PCtx 85 D85 Pilot.Check95.p85 where
  pq := rfl
  pR := rfl
  pM := rfl
  pa0 := rfl
  pn := rfl
  pn1 := rfl
  phs := rfl
  pm := by decide +kernel
  pbs := by decide +kernel
theorem TF85 : CompT.TabFactsT 85 D85.hs CMap85.t LinQGT85.kd LinQGT85.tr LinQGT85.ti where
  res := CMap85.res
  mul := CMap85.mul
  kds := LinQGT85.kds
  chk := LinQGT85.chk
  orth := PagesL1b.orth_ofK Pilot.LinTTestD.orth85
  dvd := LinQGT85.dvd
theorem TC85 : PWordG.TabCtx 85 CMap85.t CMap85.pm CMap85.ck Pilot.Q85.cfg where
  res := CMap85.res
  tabk := CMap85.tab
  cfgk := CMap85.cfgok
  dvd := LinQGT85.dvd
  odd := by decide
theorem W85 : CompT.WordCtxT 85 D85 CMap85.t LinQGT85.kd LinQGT85.tr LinQGT85.ti CMap85.pm CMap85.ck Pilot.Q85.cfg
    (fun x : Pilot.SegBox Pilot.Q85.sg => x.1) (fun x => x.2.2.2.1) (fun x => x.2.2.2.2.val) 75900 1000000001 20
    S1G85.segs (Pilot.WordsP.hsOf Pilot.Q85.rs) (Pilot.S85.l27 ++ Pilot.S85.l28) where
  TF := TF85
  TC := TC85
  WC := Glue85.WC85
  C := Glue85.FC85
  hR3 := by decide
  hcap := by decide +kernel
  N := N85
theorem JF85 : CompG.JFacts D85 Pilot.Check95.p85 CMap85.t LinQGT85.kd where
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
theorem htc85 : CompG.tabC Pilot.Check95.p85 = CMap85.t := by
  have h : Pilot.Check95.p85.slot = Pilot.Check95.p85.t.sl := by
    decide +kernel
  exact CompG.tabC_self h
theorem hslot85 : ∀ x < Pilot.Check95.p85.t.nc, Pilot.Check95.p85.slot.getD x 0 < Pilot.Check95.p85.hs := by
  decide +kernel
theorem hJ8 : Pilot.Check95.p85.t.J = 8 := by
  decide +kernel
theorem len85 (o : List Pilot.Check95.WR) : (Pilot.Check95.p85.outs o).length = Pilot.Check95.p85.t.J := by
  have h1 : (Pilot.Check95.p85.outs o).length = 8 := rfl
  rw [h1, hJ8]
def g78 : Pilot.CheckP.CXSg := ⟨false, true, true, false, true, false, true, false, true, false, true, false, false,
  true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
def g56 : Pilot.CheckP.CXSg := ⟨false, false, false, true, true, false, true, false, false, true, false, true, true,
  false, true, true, false, true, false, false, true, true, true, true, true, true, true, true, true, true, true,
  true⟩
theorem outs0 (o : List Pilot.Check95.WR) : (Pilot.Check95.p85.outs o).getD 0 [] =
    (o.getD 1 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstU D85.hs D85.wG D85.m2 D85.m3 D85.m4 D85.m5 D85.m6 D85.m7
      (fun cu => Pilot.CheckP.bodyGT D85.hs D85.wG D85.bG D85.TW D85.wG D85.t2 D85.t3 D85.t4 D85.t5 D85.t6 D85.t7 cu
        (o.getD 1 ⟨0, 0, 0, 0, 0⟩) (o.getD 0 ⟨0, 0, 0, 0, 0⟩) (fun _ F => F)) := rfl
theorem outs1 (o : List Pilot.Check95.WR) : (Pilot.Check95.p85.outs o).getD 1 [] =
    (o.getD 7 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.NodesPK.evenL (Pilot.ChainH.cstS D85.hs D85.w D85.m2 D85.m3 D85.m4 D85.m5
      D85.m6 D85.m7 (fun cs => Pilot.CheckP.bodyCX false 1 D85.hs D85.w cs g78 (o.getD 7 ⟨0, 0, 0, 0, 0⟩) (o.getD 8
      ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.bias2 cs F))) := rfl
theorem outs2 (o : List Pilot.Check95.WR) : (Pilot.Check95.p85.outs o).getD (1 + 1) [] =
    (o.getD 8 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.NodesPK.oddL (Pilot.ChainH.cstS D85.hs D85.w D85.m2 D85.m3 D85.m4 D85.m5
      D85.m6 D85.m7 (fun cs => Pilot.CheckP.bodyCX false 1 D85.hs D85.w cs g78 (o.getD 7 ⟨0, 0, 0, 0, 0⟩) (o.getD 8
      ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.bias2 cs F))) := rfl
theorem outs3 (o : List Pilot.Check95.WR) : (Pilot.Check95.p85.outs o).getD 3 [] =
    (o.getD 4 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstS D85.hs D85.w D85.m2 D85.m3 D85.m4 D85.m5 D85.m6 D85.m7
      (fun cs => Pilot.CheckP.bodyR 1 D85.hs D85.w cs true (o.getD 4 ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.fixR cs
      true true F)) := rfl
theorem outs4 (o : List Pilot.Check95.WR) : (Pilot.Check95.p85.outs o).getD 4 [] =
    (o.getD 5 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.NodesPK.evenL (Pilot.ChainH.cstS D85.hs D85.w D85.m2 D85.m3 D85.m4 D85.m5
      D85.m6 D85.m7 (fun cs => Pilot.CheckP.bodyCX false 0 D85.hs D85.w cs g56 (o.getD 5 ⟨0, 0, 0, 0, 0⟩) (o.getD 6
      ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.bias2 cs F))) := rfl
theorem outs5 (o : List Pilot.Check95.WR) : (Pilot.Check95.p85.outs o).getD (4 + 1) [] =
    (o.getD 6 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.NodesPK.oddL (Pilot.ChainH.cstS D85.hs D85.w D85.m2 D85.m3 D85.m4 D85.m5
      D85.m6 D85.m7 (fun cs => Pilot.CheckP.bodyCX false 0 D85.hs D85.w cs g56 (o.getD 5 ⟨0, 0, 0, 0, 0⟩) (o.getD 6
      ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.bias2 cs F))) := rfl
theorem outs6 (o : List Pilot.Check95.WR) : (Pilot.Check95.p85.outs o).getD 6 [] =
    (o.getD 2 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstS D85.hs D85.w D85.m2 D85.m3 D85.m4 D85.m5 D85.m6 D85.m7
      (fun cs => Pilot.CheckP.bodyR 1 D85.hs D85.w cs true (o.getD 2 ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.fixR cs
      false false F)) := rfl
theorem outs7 (o : List Pilot.Check95.WR) : (Pilot.Check95.p85.outs o).getD 7 [] =
    (o.getD 3 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstS D85.hs D85.w D85.m2 D85.m3 D85.m4 D85.m5 D85.m6 D85.m7
      (fun cs => Pilot.CheckP.bodyR 0 D85.hs D85.w cs true (o.getD 3 ⟨0, 0, 0, 0, 0⟩) (fun _ F => Pilot.CheckP.fixR cs
      true true F)) := rfl
theorem eG : (Pilot.Q85.o85.getD 1 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D85.hs D85.wG D85.fsG D85.n D85.lm D85.p0 D85.rt 0 0 true [Pilot.Fw85.f0.val],
     Pilot.WordsP.wordB D85.hs D85.wG D85.fsG D85.n D85.lm D85.p0 D85.rt 1 0 true [Pilot.Fw85.f0.val],
     Pilot.WordsP.wordB D85.hs D85.wG D85.fsG D85.n D85.lm D85.p0 D85.rt 2 0 true [Pilot.Fw85.f0.val],
     Pilot.WordsP.wordB D85.hs D85.wG D85.fsG D85.n D85.lm D85.p0 D85.rt 3 0 true [Pilot.Fw85.f0.val],
     Pilot.WordsP.wordB D85.hs D85.wG D85.fsG D85.n D85.lm D85.p0 D85.rt 4 0 true [Pilot.Fw85.f0.val]⟩ := rfl
theorem eT : (Pilot.Q85.o85.getD 0 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.Words9.kind D85.ft D85.n D85.lm 0 Pilot.Fw85.fT.val,
     Pilot.Words9.kind D85.ft D85.n D85.lm 1 Pilot.Fw85.fT.val,
     Pilot.Words9.kind D85.ft D85.n D85.lm 2 Pilot.Fw85.fT.val,
     Pilot.Words9.kind D85.ft D85.n D85.lm 3 Pilot.Fw85.fT.val,
     Pilot.Words9.kind D85.ft D85.n D85.lm 4 Pilot.Fw85.fT.val⟩ := rfl
theorem e7 : (Pilot.Q85.o85.getD 7 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D85.hs D85.w D85.fs D85.n D85.lm D85.p0 D85.rt 0 1 g78.P0r [Pilot.Fw85.f6.val],
     Pilot.WordsP.wordB D85.hs D85.w D85.fs D85.n D85.lm D85.p0 D85.rt 1 1 g78.Wr [Pilot.Fw85.f6.val],
     Pilot.WordsP.wordB D85.hs D85.w D85.fs D85.n D85.lm D85.p0 D85.rt 2 1 g78.Rr [Pilot.Fw85.f6.val],
     Pilot.WordsP.wordB D85.hs D85.w D85.fs D85.n D85.lm D85.p0 D85.rt 3 1 g78.Ar [Pilot.Fw85.f6.val],
     Pilot.WordsP.wordB D85.hs D85.w D85.fs D85.n D85.lm D85.p0 D85.rt 4 1 g78.Mr [Pilot.Fw85.f6.val]⟩ := rfl
theorem e8 : (Pilot.Q85.o85.getD 8 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D85.hs D85.w D85.fs D85.n D85.lm D85.p0 D85.rt 0 1 g78.P0i [Pilot.Fw85.f7.val],
     Pilot.WordsP.wordB D85.hs D85.w D85.fs D85.n D85.lm D85.p0 D85.rt 1 1 g78.Wi [Pilot.Fw85.f7.val],
     Pilot.WordsP.wordB D85.hs D85.w D85.fs D85.n D85.lm D85.p0 D85.rt 2 1 g78.Ri [Pilot.Fw85.f7.val],
     Pilot.WordsP.wordB D85.hs D85.w D85.fs D85.n D85.lm D85.p0 D85.rt 3 1 g78.Ai [Pilot.Fw85.f7.val],
     Pilot.WordsP.wordB D85.hs D85.w D85.fs D85.n D85.lm D85.p0 D85.rt 4 1 g78.Mi [Pilot.Fw85.f7.val]⟩ := rfl
theorem e4 : (Pilot.Q85.o85.getD 4 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D85.hs D85.w D85.fs D85.n D85.lm D85.p0 D85.rt 0 1 false [Pilot.Fw85.f3.val],
     Pilot.WordsP.wordB D85.hs D85.w D85.fs D85.n D85.lm D85.p0 D85.rt 1 1 true [Pilot.Fw85.f3.val],
     Pilot.WordsP.wordB D85.hs D85.w D85.fs D85.n D85.lm D85.p0 D85.rt 2 1 true [Pilot.Fw85.f3.val],
     Pilot.WordsP.wordB D85.hs D85.w D85.fs D85.n D85.lm D85.p0 D85.rt 3 1 true [Pilot.Fw85.f3.val],
     Pilot.WordsP.wordB D85.hs D85.w D85.fs D85.n D85.lm D85.p0 D85.rt 4 1 true [Pilot.Fw85.f3.val]⟩ := rfl
theorem e5 : (Pilot.Q85.o85.getD 5 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D85.hs D85.w D85.fs D85.n D85.lm D85.p0 D85.rt 0 1 g56.P0r [Pilot.Fw85.f4.val],
     Pilot.WordsP.wordB D85.hs D85.w D85.fs D85.n D85.lm D85.p0 D85.rt 1 1 g56.Wr [Pilot.Fw85.f4.val],
     Pilot.WordsP.wordB D85.hs D85.w D85.fs D85.n D85.lm D85.p0 D85.rt 2 1 g56.Rr [Pilot.Fw85.f4.val],
     Pilot.WordsP.wordB D85.hs D85.w D85.fs D85.n D85.lm D85.p0 D85.rt 3 1 g56.Ar [Pilot.Fw85.f4.val],
     Pilot.WordsP.wordB D85.hs D85.w D85.fs D85.n D85.lm D85.p0 D85.rt 4 1 g56.Mr [Pilot.Fw85.f4.val]⟩ := rfl
theorem e6 : (Pilot.Q85.o85.getD 6 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D85.hs D85.w D85.fs D85.n D85.lm D85.p0 D85.rt 0 1 g56.P0i [Pilot.Fw85.f5.val],
     Pilot.WordsP.wordB D85.hs D85.w D85.fs D85.n D85.lm D85.p0 D85.rt 1 1 g56.Wi [Pilot.Fw85.f5.val],
     Pilot.WordsP.wordB D85.hs D85.w D85.fs D85.n D85.lm D85.p0 D85.rt 2 1 g56.Ri [Pilot.Fw85.f5.val],
     Pilot.WordsP.wordB D85.hs D85.w D85.fs D85.n D85.lm D85.p0 D85.rt 3 1 g56.Ai [Pilot.Fw85.f5.val],
     Pilot.WordsP.wordB D85.hs D85.w D85.fs D85.n D85.lm D85.p0 D85.rt 4 1 g56.Mi [Pilot.Fw85.f5.val]⟩ := rfl
theorem e2 : (Pilot.Q85.o85.getD 2 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D85.hs D85.w D85.fs D85.n D85.lm D85.p0 D85.rt 0 1 true [Pilot.Fw85.f1.val],
     Pilot.WordsP.wordB D85.hs D85.w D85.fs D85.n D85.lm D85.p0 D85.rt 1 1 false [Pilot.Fw85.f1.val],
     Pilot.WordsP.wordB D85.hs D85.w D85.fs D85.n D85.lm D85.p0 D85.rt 2 1 false [Pilot.Fw85.f1.val],
     Pilot.WordsP.wordB D85.hs D85.w D85.fs D85.n D85.lm D85.p0 D85.rt 3 1 false [Pilot.Fw85.f1.val],
     Pilot.WordsP.wordB D85.hs D85.w D85.fs D85.n D85.lm D85.p0 D85.rt 4 1 false [Pilot.Fw85.f1.val]⟩ := rfl
theorem e3 : (Pilot.Q85.o85.getD 3 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D85.hs D85.w D85.fs D85.n D85.lm D85.p0 D85.rt 0 1 true [Pilot.Fw85.f2.val],
     Pilot.WordsP.wordB D85.hs D85.w D85.fs D85.n D85.lm D85.p0 D85.rt 1 1 false [Pilot.Fw85.f2.val],
     Pilot.WordsP.wordB D85.hs D85.w D85.fs D85.n D85.lm D85.p0 D85.rt 2 1 false [Pilot.Fw85.f2.val],
     Pilot.WordsP.wordB D85.hs D85.w D85.fs D85.n D85.lm D85.p0 D85.rt 3 1 true [Pilot.Fw85.f2.val],
     Pilot.WordsP.wordB D85.hs D85.w D85.fs D85.n D85.lm D85.p0 D85.rt 4 1 true [Pilot.Fw85.f2.val]⟩ := rfl
structure Box85 : Prop where
  hG : Pilot.ChainH.cstU 8 29 567008 471851 376694 281538 186380 91224 (fun cu =>
    Pilot.CheckP.bodyGT 8 29 25 81 29 567007 471849 376691 281534 186375 91218 cu
      (Pilot.Q85.o85.getD 1 ⟨0, 0, 0, 0, 0⟩) (Pilot.Q85.o85.getD 0 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true
  ok78 : ChainCXS.okOf23 false 1 8 27 g78 (Pilot.Q85.o85.getD 7 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q85.o85.getD 8 ⟨0, 0, 0, 0, 0⟩) = true
  okA78 : ChainCXS.okOfA false 1 8 27 g78 (Pilot.Q85.o85.getD 7 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q85.o85.getD 8 ⟨0, 0, 0, 0, 0⟩) = true
  pos4 : (Pilot.Q85.o85.getD 4 ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true
  ok56 : ChainCXS.okOf23 false 0 8 27 g56 (Pilot.Q85.o85.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q85.o85.getD 6 ⟨0, 0, 0, 0, 0⟩) = true
  okA56 : ChainCXS.okOfA false 0 8 27 g56 (Pilot.Q85.o85.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q85.o85.getD 6 ⟨0, 0, 0, 0, 0⟩) = true
  pos2 : (Pilot.Q85.o85.getD 2 ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true
  pos3 : (Pilot.Q85.o85.getD 3 ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true
theorem lit85 : S1I.TLit 81 29 ⟨567007, 471849, 376691, 281534, 186375, 91218⟩ :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by
   norm_num⟩
theorem link85 : ChainLink.LinkLen ⟨567008, 471851, 376694, 281538, 186380, 91224⟩ ⟨567007, 471849, 376691, 281534,
    186375, 91218⟩ :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by
   norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem hG (B : Box85) : Pilot.ChainH.cstU D85.hs D85.wG D85.m2 D85.m3 D85.m4 D85.m5 D85.m6 D85.m7 (fun cu =>
    Pilot.CheckP.bodyGT D85.hs D85.wG D85.bG D85.TW D85.wG D85.t2 D85.t3 D85.t4 D85.t5 D85.t6 D85.t7 cu
      (Pilot.Q85.o85.getD 1 ⟨0, 0, 0, 0, 0⟩) (Pilot.Q85.o85.getD 0 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true :=
  B.hG
theorem k78 (B : Box85) : ChainCXS.okOf23 false 1 D85.hs D85.w g78 (Pilot.Q85.o85.getD 7 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q85.o85.getD 8 ⟨0, 0, 0, 0, 0⟩) = true :=
  B.ok78
theorem kA78 (B : Box85) : ChainCXS.okOfA false 1 D85.hs D85.w g78 (Pilot.Q85.o85.getD 7 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q85.o85.getD 8 ⟨0, 0, 0, 0, 0⟩) = true :=
  B.okA78
theorem x4 (B : Box85) : Pilot.ChainH.cstS D85.hs D85.w D85.m2 D85.m3 D85.m4 D85.m5 D85.m6 D85.m7 (fun cs =>
    Pilot.CheckP.bodyR 1 D85.hs D85.w cs true (Pilot.Q85.o85.getD 4 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true :=
  (TwG.boxR_okT 1 D85.hs D85.w D85.m2 D85.m3 D85.m4 D85.m5 D85.m6 D85.m7 true
    (Pilot.Q85.o85.getD 4 ⟨0, 0, 0, 0, 0⟩)).trans B.pos4
theorem k56 (B : Box85) : ChainCXS.okOf23 false 0 D85.hs D85.w g56 (Pilot.Q85.o85.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q85.o85.getD 6 ⟨0, 0, 0, 0, 0⟩) = true :=
  B.ok56
theorem kA56 (B : Box85) : ChainCXS.okOfA false 0 D85.hs D85.w g56 (Pilot.Q85.o85.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q85.o85.getD 6 ⟨0, 0, 0, 0, 0⟩) = true :=
  B.okA56
theorem x2 (B : Box85) : Pilot.ChainH.cstS D85.hs D85.w D85.m2 D85.m3 D85.m4 D85.m5 D85.m6 D85.m7 (fun cs =>
    Pilot.CheckP.bodyR 1 D85.hs D85.w cs true (Pilot.Q85.o85.getD 2 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true :=
  (TwG.boxR_okT 1 D85.hs D85.w D85.m2 D85.m3 D85.m4 D85.m5 D85.m6 D85.m7 true
    (Pilot.Q85.o85.getD 2 ⟨0, 0, 0, 0, 0⟩)).trans B.pos2
theorem x3 (B : Box85) : Pilot.ChainH.cstS D85.hs D85.w D85.m2 D85.m3 D85.m4 D85.m5 D85.m6 D85.m7 (fun cs =>
    Pilot.CheckP.bodyR 0 D85.hs D85.w cs true (Pilot.Q85.o85.getD 3 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true :=
  (TwG.boxR_okT 0 D85.hs D85.w D85.m2 D85.m3 D85.m4 D85.m5 D85.m6 D85.m7 true
    (Pilot.Q85.o85.getD 3 ⟨0, 0, 0, 0, 0⟩)).trans B.pos3
set_option maxHeartbeats 1000000 in
theorem g85 (B : Box85) : CompG.CompOK Pilot.Check95.p85 Pilot.Q85.o85 (CompT.dTT 85 D85 CMap85.t LinQGT85.kd
    LinQGT85.tr LinQGT85.ti W85.TF) 0 ∧
    CompT.GInfoT 85 D85 CMap85.t LinQGT85.kd LinQGT85.tr LinQGT85.ti W85.TF :=
  CompT.g_okT (o := Pilot.Q85.o85) (us := Pilot.Q85.us) (i0 := 0) (pre0 := 0) (F0 := Pilot.Fw85.f0.val)
    (FT := Pilot.Fw85.fT.val) W85 X85 JF85 Glue85.T85 Glue85.perm85 (outs0 Pilot.Q85.o85) eG eT rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw85.f0.property
    (by decide +kernel) Pilot.Fw85.fT.property lit85 link85 (hG B)
set_option maxHeartbeats 1000000 in
theorem p12 (B : Box85) : CompG.CompOK Pilot.Check95.p85 Pilot.Q85.o85 (CompT.dTT 85 D85 CMap85.t LinQGT85.kd
    LinQGT85.tr LinQGT85.ti W85.TF) 1 ∧
    CompG.CompOK Pilot.Check95.p85 Pilot.Q85.o85 (CompT.dTT 85 D85 CMap85.t LinQGT85.kd LinQGT85.tr LinQGT85.ti W85.TF) (1 + 1) :=
  TwG.pairT_ok (o := Pilot.Q85.o85) (j := 1) (e := 7) (e' := 8) (g := g78) W85 X85 JF85 (g85 B).2 TwG.tw_g1
    (outs1 Pilot.Q85.o85) (outs2 Pilot.Q85.o85)
    (CompT.crep_ofT W85 (j := 1) (i := 6) (pre := 1312) (F := Pilot.Fw85.f6.val) e7 (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw85.f6.property)
    (CompT.crep_ofT W85 (j := 1 + 1) (i := 7) (pre := 1528) (F := Pilot.Fw85.f7.val) e8 (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw85.f7.property)
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (k78 B) (kA78 B) rfl rfl
set_option maxHeartbeats 1000000 in
theorem r3 (B : Box85) : CompG.CompOK Pilot.Check95.p85 Pilot.Q85.o85 (CompT.dTT 85 D85 CMap85.t LinQGT85.kd
    LinQGT85.tr LinQGT85.ti W85.TF) 3 :=
  TwG.real5T_ok (o := Pilot.Q85.o85) (j := 3) (e := 4) (s0 := false) (sw := true) (sr := true) (sa := true) (sm := true)
    (negPW := true) W85 X85 JF85 (g85 B).2 (outs3 Pilot.Q85.o85)
    (CompT.crep_ofT W85 (j := 3) (i := 3) (pre := 664) (F := Pilot.Fw85.f3.val) e4 (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw85.f3.property)
    rfl (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel) (x4 B) rfl
set_option maxHeartbeats 1000000 in
theorem p45 (B : Box85) : CompG.CompOK Pilot.Check95.p85 Pilot.Q85.o85 (CompT.dTT 85 D85 CMap85.t LinQGT85.kd
    LinQGT85.tr LinQGT85.ti W85.TF) 4 ∧
    CompG.CompOK Pilot.Check95.p85 Pilot.Q85.o85 (CompT.dTT 85 D85 CMap85.t LinQGT85.kd LinQGT85.tr LinQGT85.ti W85.TF) (4 + 1) :=
  TwG.pairT_ok (o := Pilot.Q85.o85) (j := 4) (e := 5) (e' := 6) (g := g56) W85 X85 JF85 (g85 B).2 ChainCXS.tw00
    (outs4 Pilot.Q85.o85) (outs5 Pilot.Q85.o85)
    (CompT.crep_ofT W85 (j := 4) (i := 4) (pre := 880) (F := Pilot.Fw85.f4.val) e5 (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw85.f4.property)
    (CompT.crep_ofT W85 (j := 4 + 1) (i := 5) (pre := 1096) (F := Pilot.Fw85.f5.val) e6 (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw85.f5.property)
    (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (k56 B) (kA56 B) rfl rfl
set_option maxHeartbeats 1000000 in
theorem r6 (B : Box85) : CompG.CompOK Pilot.Check95.p85 Pilot.Q85.o85 (CompT.dTT 85 D85 CMap85.t LinQGT85.kd
    LinQGT85.tr LinQGT85.ti W85.TF) 6 :=
  TwG.real5T_ok (o := Pilot.Q85.o85) (j := 6) (e := 2) (s0 := true) (sw := false) (sr := false) (sa := false) (sm := false)
    (negPW := true) W85 X85 JF85 (g85 B).2 (outs6 Pilot.Q85.o85)
    (CompT.crep_ofT W85 (j := 6) (i := 1) (pre := 232) (F := Pilot.Fw85.f1.val) e2 (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw85.f1.property)
    rfl (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel) (x2 B) rfl
set_option maxHeartbeats 1000000 in
theorem r7 (B : Box85) : CompG.CompOK Pilot.Check95.p85 Pilot.Q85.o85 (CompT.dTT 85 D85 CMap85.t LinQGT85.kd
    LinQGT85.tr LinQGT85.ti W85.TF) 7 :=
  TwG.real0T_ok (o := Pilot.Q85.o85) (j := 7) (e := 3) (s0 := true) (sw := false) (sr := false) (sa := true) (sm := true)
    (negPW := true) W85 X85 JF85 (g85 B).2 (outs7 Pilot.Q85.o85)
    (CompT.crep_ofT W85 (j := 7) (i := 2) (pre := 448) (F := Pilot.Fw85.f2.val) e3 (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw85.f2.property)
    rfl (by decide +kernel) (by norm_num) (by decide +kernel) (x3 B) rfl
theorem lowCert85_of (hN : BridgeP.NodeSoundP Pilot.Check95.p85 Pilot.Q85.o85 249) (B : Box85) : LowCert 85 := by
  refine CompT.lowCert_ofT X85 N85 W85.TF htc85 W85.WC (by decide) LongQ85.longCert hN hslot85
    (len85 Pilot.Q85.o85) ?_
  intro j hj
  rw [hJ8] at hj
  interval_cases j
  · exact (g85 B).1
  · exact (p12 B).1
  · exact (p12 B).2
  · exact (r3 B)
  · exact (p45 B).1
  · exact (p45 B).2
  · exact (r6 B)
  · exact (r7 B)
theorem lowCert85 {Kc KA : ℕ} (C : NdG.NdCtx 85 Pilot.Check95.p85 Pilot.LinT.t85 Pilot.Nd85.pP ThrQ85.P Kc KA)
    (hrec : ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      BridgeP.LanesOKP Pilot.Check95.p85 (Pilot.Check95.p85.outs Pilot.Q85.o85) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < Pilot.LinT.t85.J,
        NdG.RecP Pilot.Check95.p85 Pilot.Q85.o85 Pilot.Nd85.pP Pilot.Nd85.XsP k j)
    (B : Box85) : LowCert 85 :=
  lowCert85_of (Inst85R1.nodeSound85_r C hrec) B
end CutSound.Inst85G
end
end
section
namespace CutSound.LowQ85F
theorem lowCert_of {Kc KA : ℕ} (C : NdG.NdCtx 85 Pilot.Check95.p85 Pilot.LinT.t85 Pilot.Nd85.pP ThrQ85.P Kc KA) : LowCert 85 :=
  Inst85G.lowCert85 C (SplitRec85.hrec85 C)
    ⟨SplitB85.hG85, SplitB85.ok78, SplitB85.okA78, SplitB85.pos4, SplitB85.ok56, SplitB85.okA56, SplitB85.pos2,
     SplitB85.pos3⟩
theorem lowCert : LowCert 85 := lowCert_of Inst85N.C85
end CutSound.LowQ85F
end
section
namespace Pilot.Nd87
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGra : {v : Nat // v = Pilot.NodesPK.reGs 406 378 7 29 66782 17 2 (fldAt 0 54230568 xGa.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGrb : {v : Nat // v = Pilot.NodesPK.reGs 406 378 7 29 66782 17 4 xGb.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L2v : {v : Nat // v = fldAt 0 25245388 xR1L2.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L45v : {v : Nat // v = fldAt 0 50490776 xR1L45.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR2L2v : {v : Nat // v = fldAt 0 25245388 xR2L2.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR2L45v : {v : Nat // v = fldAt 0 50490776 xR2L45.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR3L2v : {v : Nat // v = fldAt 0 25245388 xR3L2.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR3L45v : {v : Nat // v = fldAt 0 50490776 xR3L45.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L4rv : {v : Nat // v = fldAt 0 25245388 xC4L4r.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L4iv : {v : Nat // v = fldAt 0 25245388 xC4L4i.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L5rv : {v : Nat // v = fldAt 0 25245388 xC4L5r.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L5iv : {v : Nat // v = fldAt 0 25245388 xC4L5i.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L4rv : {v : Nat // v = fldAt 0 25245388 xC5L4r.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L4iv : {v : Nat // v = fldAt 0 25245388 xC5L4i.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L5rv : {v : Nat // v = fldAt 0 25245388 xC5L5r.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L5iv : {v : Nat // v = fldAt 0 25245388 xC5L5i.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def x1a : {v : Nat // v = Pilot.NodesU.catW 1792
      [Pilot.NodesPK.rec1 406 7 29 491901 0 true (Pilot.Q87.wr 1).A,
       Pilot.NodesPK.rec1 378 7 27 491901 1 true (Pilot.Q87.wr 7).A]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def x1b : {v : Nat // v = Pilot.NodesU.catW 1792
      [Pilot.NodesPK.rec1 378 7 27 491901 1 false (Pilot.Q87.wr 8).A,
       Pilot.NodesPK.rec1 378 7 27 491901 1 true (Pilot.Q87.wr 3).A]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def x1c : {v : Nat // v = Pilot.NodesU.catW 1792
      [Pilot.NodesPK.rec1 378 7 27 491901 1 true (Pilot.Q87.wr 5).A,
       Pilot.NodesPK.rec1 378 7 27 491901 1 false (Pilot.Q87.wr 6).A]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def x1d : {v : Nat // v = Pilot.NodesU.catW 1792
      [Pilot.NodesPK.rec1 378 7 27 491901 1 false (Pilot.Q87.wr 2).A,
       Pilot.NodesPK.rec1 378 7 27 491901 1 true (Pilot.Q87.wr 4).A]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
noncomputable def XsP : List Nat := [xGra.val, xGrb.val, xR1L2v.val, xR1L3.val, xR1L45v.val, xR1L67.val, xR2L2v.val, xR2L3.val, xR2L45v.val, xR2L67.val, xR3L2v.val, xR3L3.val, xR3L45v.val, xR3L67.val, xC4L2x.val, xC4L3r.val, xC4L3i.val, xC4L4rv.val, xC4L4iv.val, xC4L5rv.val, xC4L5iv.val, xC4L67.val, xC5L2x.val, xC5L3r.val, xC5L3i.val, xC5L4rv.val, xC5L4iv.val, xC5L5rv.val, xC5L5iv.val, xC5L67.val]
noncomputable def R1P : List Nat := [x1a.val, x1b.val, x1c.val, x1d.val]
def pP : Pilot.NodesPK.PlanP :=
  { L := 378, S := 96, hs := 7, h := 14, nW := 66782, E1 := 25245388, beta := 67108864, n1 := 491901,
    a0 := 109074, Wb0 := 801295,
    bs := [218147, 327220, 436293, 545365, 654439, 763511],
    cs := [583148, 474075, 365002, 255930, 146856, 37784],
    lay := [(0, 29), (189, 27), (189, 27), (189, 27), (189, 27), (189, 27), (189, 27), (189, 27)],
    src := [[(0, 0), (22, 0), (22, 1), (6, 0), (14, 0), (14, 1), (2, 0), (10, 0)], [(0, 1), (23, 0), (24, 0), (7, 0), (15, 0), (16, 0), (3, 0), (11, 0)], [(1, 0), (25, 0), (26, 0), (8, 0), (17, 0), (18, 0), (4, 0), (12, 0)], [(1, 1), (27, 0), (28, 0), (8, 1), (19, 0), (20, 0), (4, 1), (12, 1)], [(1, 2), (29, 0), (29, 1), (9, 0), (21, 0), (21, 1), (5, 0), (13, 0)], [(1, 3), (29, 2), (29, 3), (9, 1), (21, 2), (21, 3), (5, 1), (13, 1)]],
    src1 := [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1)] }
end Pilot.Nd87
end
section
namespace Pilot.Nd87
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_0_0 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 0 16379 16384 0 [0, 11, 18]
    (fldAt 0 1572384 (Pilot.Th87.tlWf 0)) (fldAt 0 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_0_26 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 0 16379 16384 0 [26, 29, 37]
    (fldAt 0 1572384 (Pilot.Th87.tlWf 0)) (fldAt 0 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_0_44 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 0 16379 16384 0 [44, 55]
    (fldAt 0 1572384 (Pilot.Th87.tlWf 0)) (fldAt 0 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_1_4 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 0 16379 16384 1 [4, 14, 17]
    (fldAt 0 1572384 (Pilot.Th87.tlWf 0)) (fldAt 0 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_1_20 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 0 16379 16384 1 [20, 35, 38]
    (fldAt 0 1572384 (Pilot.Th87.tlWf 0)) (fldAt 0 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_1_41 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 0 16379 16384 1 [41, 51]
    (fldAt 0 1572384 (Pilot.Th87.tlWf 0)) (fldAt 0 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_2_5 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 0 16379 16384 2 [5, 13, 23]
    (fldAt 0 1572384 (Pilot.Th87.tlWf 0)) (fldAt 0 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_2_24 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 0 16379 16384 2 [24, 31, 32]
    (fldAt 0 1572384 (Pilot.Th87.tlWf 0)) (fldAt 0 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_2_42 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 0 16379 16384 2 [42, 50]
    (fldAt 0 1572384 (Pilot.Th87.tlWf 0)) (fldAt 0 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_3_1 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 0 16379 16384 3 [1, 3, 19]
    (fldAt 0 1572384 (Pilot.Th87.tlWf 0)) (fldAt 0 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_3_21 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 0 16379 16384 3 [21, 34, 36]
    (fldAt 0 1572384 (Pilot.Th87.tlWf 0)) (fldAt 0 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_3_52 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 0 16379 16384 3 [52, 54]
    (fldAt 0 1572384 (Pilot.Th87.tlWf 0)) (fldAt 0 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_4_9 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 0 16379 16384 4 [9, 15, 22]
    (fldAt 0 1572384 (Pilot.Th87.tlWf 0)) (fldAt 0 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_4_27 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 0 16379 16384 4 [27, 28, 33]
    (fldAt 0 1572384 (Pilot.Th87.tlWf 0)) (fldAt 0 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_4_40 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 0 16379 16384 4 [40, 46]
    (fldAt 0 1572384 (Pilot.Th87.tlWf 0)) (fldAt 0 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_5_7 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 0 16379 16384 5 [7, 8, 10]
    (fldAt 0 1572384 (Pilot.Th87.tlWf 0)) (fldAt 0 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_5_25 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 0 16379 16384 5 [25, 30, 45]
    (fldAt 0 1572384 (Pilot.Th87.tlWf 0)) (fldAt 0 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_5_47 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 0 16379 16384 5 [47, 48]
    (fldAt 0 1572384 (Pilot.Th87.tlWf 0)) (fldAt 0 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_6_2 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 0 16379 16384 6 [2, 6, 12]
    (fldAt 0 1572384 (Pilot.Th87.tlWf 0)) (fldAt 0 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_6_16 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 0 16379 16384 6 [16, 39, 43]
    (fldAt 0 1572384 (Pilot.Th87.tlWf 0)) (fldAt 0 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_0_6_49 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 0 16379 16384 6 [49, 53]
    (fldAt 0 1572384 (Pilot.Th87.tlWf 0)) (fldAt 0 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_0_0 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 16379 16379 16384 0 [0, 11, 18]
    (fldAt 1572384 1572384 (Pilot.Th87.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_0_26 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 16379 16379 16384 0 [26, 29, 37]
    (fldAt 1572384 1572384 (Pilot.Th87.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_0_44 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 16379 16379 16384 0 [44, 55]
    (fldAt 1572384 1572384 (Pilot.Th87.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_1_4 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 16379 16379 16384 1 [4, 14, 17]
    (fldAt 1572384 1572384 (Pilot.Th87.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_1_20 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 16379 16379 16384 1 [20, 35, 38]
    (fldAt 1572384 1572384 (Pilot.Th87.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_1_41 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 16379 16379 16384 1 [41, 51]
    (fldAt 1572384 1572384 (Pilot.Th87.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_2_5 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 16379 16379 16384 2 [5, 13, 23]
    (fldAt 1572384 1572384 (Pilot.Th87.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_2_24 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 16379 16379 16384 2 [24, 31, 32]
    (fldAt 1572384 1572384 (Pilot.Th87.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_2_42 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 16379 16379 16384 2 [42, 50]
    (fldAt 1572384 1572384 (Pilot.Th87.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_3_1 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 16379 16379 16384 3 [1, 3, 19]
    (fldAt 1572384 1572384 (Pilot.Th87.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_3_21 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 16379 16379 16384 3 [21, 34, 36]
    (fldAt 1572384 1572384 (Pilot.Th87.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_3_52 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 16379 16379 16384 3 [52, 54]
    (fldAt 1572384 1572384 (Pilot.Th87.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_4_9 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 16379 16379 16384 4 [9, 15, 22]
    (fldAt 1572384 1572384 (Pilot.Th87.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_4_27 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 16379 16379 16384 4 [27, 28, 33]
    (fldAt 1572384 1572384 (Pilot.Th87.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_4_40 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 16379 16379 16384 4 [40, 46]
    (fldAt 1572384 1572384 (Pilot.Th87.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_5_7 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 16379 16379 16384 5 [7, 8, 10]
    (fldAt 1572384 1572384 (Pilot.Th87.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_5_25 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 16379 16379 16384 5 [25, 30, 45]
    (fldAt 1572384 1572384 (Pilot.Th87.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_5_47 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 16379 16379 16384 5 [47, 48]
    (fldAt 1572384 1572384 (Pilot.Th87.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_6_2 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 16379 16379 16384 6 [2, 6, 12]
    (fldAt 1572384 1572384 (Pilot.Th87.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_6_16 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 16379 16379 16384 6 [16, 39, 43]
    (fldAt 1572384 1572384 (Pilot.Th87.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_1_6_49 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 16379 16379 16384 6 [49, 53]
    (fldAt 1572384 1572384 (Pilot.Th87.tlWf 0)) (fldAt 1572384 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_0_0 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 32758 16379 16384 0 [0, 11, 18]
    (fldAt 3144768 1572384 (Pilot.Th87.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_0_26 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 32758 16379 16384 0 [26, 29, 37]
    (fldAt 3144768 1572384 (Pilot.Th87.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_0_44 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 32758 16379 16384 0 [44, 55]
    (fldAt 3144768 1572384 (Pilot.Th87.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_1_4 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 32758 16379 16384 1 [4, 14, 17]
    (fldAt 3144768 1572384 (Pilot.Th87.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_1_20 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 32758 16379 16384 1 [20, 35, 38]
    (fldAt 3144768 1572384 (Pilot.Th87.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_1_41 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 32758 16379 16384 1 [41, 51]
    (fldAt 3144768 1572384 (Pilot.Th87.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_2_5 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 32758 16379 16384 2 [5, 13, 23]
    (fldAt 3144768 1572384 (Pilot.Th87.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_2_24 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 32758 16379 16384 2 [24, 31, 32]
    (fldAt 3144768 1572384 (Pilot.Th87.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_2_42 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 32758 16379 16384 2 [42, 50]
    (fldAt 3144768 1572384 (Pilot.Th87.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_3_1 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 32758 16379 16384 3 [1, 3, 19]
    (fldAt 3144768 1572384 (Pilot.Th87.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_3_21 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 32758 16379 16384 3 [21, 34, 36]
    (fldAt 3144768 1572384 (Pilot.Th87.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_3_52 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 32758 16379 16384 3 [52, 54]
    (fldAt 3144768 1572384 (Pilot.Th87.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_4_9 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 32758 16379 16384 4 [9, 15, 22]
    (fldAt 3144768 1572384 (Pilot.Th87.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_4_27 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 32758 16379 16384 4 [27, 28, 33]
    (fldAt 3144768 1572384 (Pilot.Th87.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_4_40 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 32758 16379 16384 4 [40, 46]
    (fldAt 3144768 1572384 (Pilot.Th87.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_5_7 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 32758 16379 16384 5 [7, 8, 10]
    (fldAt 3144768 1572384 (Pilot.Th87.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_5_25 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 32758 16379 16384 5 [25, 30, 45]
    (fldAt 3144768 1572384 (Pilot.Th87.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_5_47 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 32758 16379 16384 5 [47, 48]
    (fldAt 3144768 1572384 (Pilot.Th87.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_6_2 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 32758 16379 16384 6 [2, 6, 12]
    (fldAt 3144768 1572384 (Pilot.Th87.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_6_16 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 32758 16379 16384 6 [16, 39, 43]
    (fldAt 3144768 1572384 (Pilot.Th87.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_2_6_49 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 32758 16379 16384 6 [49, 53]
    (fldAt 3144768 1572384 (Pilot.Th87.tlWf 0)) (fldAt 3144768 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_0_0 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 49137 16379 16384 0 [0, 11, 18]
    (fldAt 4717152 1572384 (Pilot.Th87.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_0_26 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 49137 16379 16384 0 [26, 29, 37]
    (fldAt 4717152 1572384 (Pilot.Th87.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_0_44 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 49137 16379 16384 0 [44, 55]
    (fldAt 4717152 1572384 (Pilot.Th87.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_1_4 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 49137 16379 16384 1 [4, 14, 17]
    (fldAt 4717152 1572384 (Pilot.Th87.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_1_20 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 49137 16379 16384 1 [20, 35, 38]
    (fldAt 4717152 1572384 (Pilot.Th87.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_1_41 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 49137 16379 16384 1 [41, 51]
    (fldAt 4717152 1572384 (Pilot.Th87.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_2_5 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 49137 16379 16384 2 [5, 13, 23]
    (fldAt 4717152 1572384 (Pilot.Th87.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_2_24 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 49137 16379 16384 2 [24, 31, 32]
    (fldAt 4717152 1572384 (Pilot.Th87.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_2_42 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 49137 16379 16384 2 [42, 50]
    (fldAt 4717152 1572384 (Pilot.Th87.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_3_1 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 49137 16379 16384 3 [1, 3, 19]
    (fldAt 4717152 1572384 (Pilot.Th87.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_3_21 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 49137 16379 16384 3 [21, 34, 36]
    (fldAt 4717152 1572384 (Pilot.Th87.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_3_52 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 49137 16379 16384 3 [52, 54]
    (fldAt 4717152 1572384 (Pilot.Th87.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_4_9 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 49137 16379 16384 4 [9, 15, 22]
    (fldAt 4717152 1572384 (Pilot.Th87.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_4_27 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 49137 16379 16384 4 [27, 28, 33]
    (fldAt 4717152 1572384 (Pilot.Th87.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_4_40 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 49137 16379 16384 4 [40, 46]
    (fldAt 4717152 1572384 (Pilot.Th87.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_5_7 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 49137 16379 16384 5 [7, 8, 10]
    (fldAt 4717152 1572384 (Pilot.Th87.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_5_25 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 49137 16379 16384 5 [25, 30, 45]
    (fldAt 4717152 1572384 (Pilot.Th87.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_5_47 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 49137 16379 16384 5 [47, 48]
    (fldAt 4717152 1572384 (Pilot.Th87.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_6_2 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 49137 16379 16384 6 [2, 6, 12]
    (fldAt 4717152 1572384 (Pilot.Th87.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_6_16 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 49137 16379 16384 6 [16, 39, 43]
    (fldAt 4717152 1572384 (Pilot.Th87.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_3_6_49 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 49137 16379 16384 6 [49, 53]
    (fldAt 4717152 1572384 (Pilot.Th87.tlWf 0)) (fldAt 4717152 1572384 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_0_0 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65516 15 1266 0 [0, 11, 18]
    (fldAt 6289536 1440 (Pilot.Th87.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_0_26 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65516 15 1266 0 [26, 29, 37]
    (fldAt 6289536 1440 (Pilot.Th87.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_0_44 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65516 15 1266 0 [44, 55]
    (fldAt 6289536 1440 (Pilot.Th87.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_1_4 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65516 15 1266 1 [4, 14, 17]
    (fldAt 6289536 1440 (Pilot.Th87.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_1_20 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65516 15 1266 1 [20, 35, 38]
    (fldAt 6289536 1440 (Pilot.Th87.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_1_41 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65516 15 1266 1 [41, 51]
    (fldAt 6289536 1440 (Pilot.Th87.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_2_5 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65516 15 1266 2 [5, 13, 23]
    (fldAt 6289536 1440 (Pilot.Th87.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_2_24 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65516 15 1266 2 [24, 31, 32]
    (fldAt 6289536 1440 (Pilot.Th87.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_2_42 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65516 15 1266 2 [42, 50]
    (fldAt 6289536 1440 (Pilot.Th87.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_3_1 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65516 15 1266 3 [1, 3, 19]
    (fldAt 6289536 1440 (Pilot.Th87.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_3_21 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65516 15 1266 3 [21, 34, 36]
    (fldAt 6289536 1440 (Pilot.Th87.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_3_52 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65516 15 1266 3 [52, 54]
    (fldAt 6289536 1440 (Pilot.Th87.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_4_9 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65516 15 1266 4 [9, 15, 22]
    (fldAt 6289536 1440 (Pilot.Th87.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_4_27 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65516 15 1266 4 [27, 28, 33]
    (fldAt 6289536 1440 (Pilot.Th87.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_4_40 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65516 15 1266 4 [40, 46]
    (fldAt 6289536 1440 (Pilot.Th87.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_5_7 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65516 15 1266 5 [7, 8, 10]
    (fldAt 6289536 1440 (Pilot.Th87.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_5_25 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65516 15 1266 5 [25, 30, 45]
    (fldAt 6289536 1440 (Pilot.Th87.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_5_47 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65516 15 1266 5 [47, 48]
    (fldAt 6289536 1440 (Pilot.Th87.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_6_2 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65516 15 1266 6 [2, 6, 12]
    (fldAt 6289536 1440 (Pilot.Th87.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_6_16 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65516 15 1266 6 [16, 39, 43]
    (fldAt 6289536 1440 (Pilot.Th87.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk0_4_6_49 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65516 15 1266 6 [49, 53]
    (fldAt 6289536 1440 (Pilot.Th87.tlWf 0)) (fldAt 6289536 1440 (Pilot.Th87.thWf 0)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_0_0 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65531 1246 1251 0 [0, 11, 18]
    (fldAt 6171360 119616 (Pilot.Th87.tlWf 1)) (fldAt 6171360 119616 (Pilot.Th87.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_0_26 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65531 1246 1251 0 [26, 29, 37]
    (fldAt 6171360 119616 (Pilot.Th87.tlWf 1)) (fldAt 6171360 119616 (Pilot.Th87.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_0_44 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65531 1246 1251 0 [44, 55]
    (fldAt 6171360 119616 (Pilot.Th87.tlWf 1)) (fldAt 6171360 119616 (Pilot.Th87.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_1_4 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65531 1246 1251 1 [4, 14, 17]
    (fldAt 6171360 119616 (Pilot.Th87.tlWf 1)) (fldAt 6171360 119616 (Pilot.Th87.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_1_20 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65531 1246 1251 1 [20, 35, 38]
    (fldAt 6171360 119616 (Pilot.Th87.tlWf 1)) (fldAt 6171360 119616 (Pilot.Th87.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_1_41 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65531 1246 1251 1 [41, 51]
    (fldAt 6171360 119616 (Pilot.Th87.tlWf 1)) (fldAt 6171360 119616 (Pilot.Th87.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_2_5 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65531 1246 1251 2 [5, 13, 23]
    (fldAt 6171360 119616 (Pilot.Th87.tlWf 1)) (fldAt 6171360 119616 (Pilot.Th87.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_2_24 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65531 1246 1251 2 [24, 31, 32]
    (fldAt 6171360 119616 (Pilot.Th87.tlWf 1)) (fldAt 6171360 119616 (Pilot.Th87.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_2_42 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65531 1246 1251 2 [42, 50]
    (fldAt 6171360 119616 (Pilot.Th87.tlWf 1)) (fldAt 6171360 119616 (Pilot.Th87.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_3_1 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65531 1246 1251 3 [1, 3, 19]
    (fldAt 6171360 119616 (Pilot.Th87.tlWf 1)) (fldAt 6171360 119616 (Pilot.Th87.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_3_21 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65531 1246 1251 3 [21, 34, 36]
    (fldAt 6171360 119616 (Pilot.Th87.tlWf 1)) (fldAt 6171360 119616 (Pilot.Th87.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_3_52 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65531 1246 1251 3 [52, 54]
    (fldAt 6171360 119616 (Pilot.Th87.tlWf 1)) (fldAt 6171360 119616 (Pilot.Th87.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_4_9 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65531 1246 1251 4 [9, 15, 22]
    (fldAt 6171360 119616 (Pilot.Th87.tlWf 1)) (fldAt 6171360 119616 (Pilot.Th87.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_4_27 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65531 1246 1251 4 [27, 28, 33]
    (fldAt 6171360 119616 (Pilot.Th87.tlWf 1)) (fldAt 6171360 119616 (Pilot.Th87.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_4_40 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65531 1246 1251 4 [40, 46]
    (fldAt 6171360 119616 (Pilot.Th87.tlWf 1)) (fldAt 6171360 119616 (Pilot.Th87.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_5_7 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65531 1246 1251 5 [7, 8, 10]
    (fldAt 6171360 119616 (Pilot.Th87.tlWf 1)) (fldAt 6171360 119616 (Pilot.Th87.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_5_25 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65531 1246 1251 5 [25, 30, 45]
    (fldAt 6171360 119616 (Pilot.Th87.tlWf 1)) (fldAt 6171360 119616 (Pilot.Th87.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_5_47 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65531 1246 1251 5 [47, 48]
    (fldAt 6171360 119616 (Pilot.Th87.tlWf 1)) (fldAt 6171360 119616 (Pilot.Th87.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_6_2 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65531 1246 1251 6 [2, 6, 12]
    (fldAt 6171360 119616 (Pilot.Th87.tlWf 1)) (fldAt 6171360 119616 (Pilot.Th87.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_6_16 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65531 1246 1251 6 [16, 39, 43]
    (fldAt 6171360 119616 (Pilot.Th87.tlWf 1)) (fldAt 6171360 119616 (Pilot.Th87.thWf 1)) = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def chk1_0_6_49 : Pilot.NodesPK.chkWordP pP Pilot.LinT.t87 XsP R1P 65531 1246 1251 6 [49, 53]
    (fldAt 6171360 119616 (Pilot.Th87.tlWf 1)) (fldAt 6171360 119616 (Pilot.Th87.thWf 1)) = true := by
  decide +kernel
end Pilot.Nd87
end
section
noncomputable section
namespace CutSound.Inst87N
def ws87 : List NdG.ChkW :=
  [⟨0, 0, 16379, 16384, 0, [0, 11, 18]⟩, ⟨0, 0, 16379, 16384, 0, [26, 29, 37]⟩, ⟨0, 0, 16379, 16384, 0, [44, 55]⟩,
   ⟨0, 0, 16379, 16384, 1, [4, 14, 17]⟩, ⟨0, 0, 16379, 16384, 1, [20, 35, 38]⟩, ⟨0, 0, 16379, 16384, 1, [41, 51]⟩,
   ⟨0, 0, 16379, 16384, 2, [5, 13, 23]⟩, ⟨0, 0, 16379, 16384, 2, [24, 31, 32]⟩, ⟨0, 0, 16379, 16384, 2, [42, 50]⟩,
   ⟨0, 0, 16379, 16384, 3, [1, 3, 19]⟩, ⟨0, 0, 16379, 16384, 3, [21, 34, 36]⟩, ⟨0, 0, 16379, 16384, 3, [52, 54]⟩,
   ⟨0, 0, 16379, 16384, 4, [9, 15, 22]⟩, ⟨0, 0, 16379, 16384, 4, [27, 28, 33]⟩, ⟨0, 0, 16379, 16384, 4, [40, 46]⟩,
   ⟨0, 0, 16379, 16384, 5, [7, 8, 10]⟩, ⟨0, 0, 16379, 16384, 5, [25, 30, 45]⟩, ⟨0, 0, 16379, 16384, 5, [47, 48]⟩,
   ⟨0, 0, 16379, 16384, 6, [2, 6, 12]⟩, ⟨0, 0, 16379, 16384, 6, [16, 39, 43]⟩, ⟨0, 0, 16379, 16384, 6, [49, 53]⟩,
   ⟨0, 16379, 16379, 16384, 0, [0, 11, 18]⟩, ⟨0, 16379, 16379, 16384, 0, [26, 29, 37]⟩,
   ⟨0, 16379, 16379, 16384, 0, [44, 55]⟩, ⟨0, 16379, 16379, 16384, 1, [4, 14, 17]⟩,
   ⟨0, 16379, 16379, 16384, 1, [20, 35, 38]⟩, ⟨0, 16379, 16379, 16384, 1, [41, 51]⟩,
   ⟨0, 16379, 16379, 16384, 2, [5, 13, 23]⟩, ⟨0, 16379, 16379, 16384, 2, [24, 31, 32]⟩,
   ⟨0, 16379, 16379, 16384, 2, [42, 50]⟩, ⟨0, 16379, 16379, 16384, 3, [1, 3, 19]⟩,
   ⟨0, 16379, 16379, 16384, 3, [21, 34, 36]⟩, ⟨0, 16379, 16379, 16384, 3, [52, 54]⟩,
   ⟨0, 16379, 16379, 16384, 4, [9, 15, 22]⟩, ⟨0, 16379, 16379, 16384, 4, [27, 28, 33]⟩,
   ⟨0, 16379, 16379, 16384, 4, [40, 46]⟩, ⟨0, 16379, 16379, 16384, 5, [7, 8, 10]⟩,
   ⟨0, 16379, 16379, 16384, 5, [25, 30, 45]⟩, ⟨0, 16379, 16379, 16384, 5, [47, 48]⟩,
   ⟨0, 16379, 16379, 16384, 6, [2, 6, 12]⟩, ⟨0, 16379, 16379, 16384, 6, [16, 39, 43]⟩,
   ⟨0, 16379, 16379, 16384, 6, [49, 53]⟩, ⟨0, 32758, 16379, 16384, 0, [0, 11, 18]⟩,
   ⟨0, 32758, 16379, 16384, 0, [26, 29, 37]⟩, ⟨0, 32758, 16379, 16384, 0, [44, 55]⟩,
   ⟨0, 32758, 16379, 16384, 1, [4, 14, 17]⟩, ⟨0, 32758, 16379, 16384, 1, [20, 35, 38]⟩,
   ⟨0, 32758, 16379, 16384, 1, [41, 51]⟩, ⟨0, 32758, 16379, 16384, 2, [5, 13, 23]⟩,
   ⟨0, 32758, 16379, 16384, 2, [24, 31, 32]⟩, ⟨0, 32758, 16379, 16384, 2, [42, 50]⟩,
   ⟨0, 32758, 16379, 16384, 3, [1, 3, 19]⟩, ⟨0, 32758, 16379, 16384, 3, [21, 34, 36]⟩,
   ⟨0, 32758, 16379, 16384, 3, [52, 54]⟩, ⟨0, 32758, 16379, 16384, 4, [9, 15, 22]⟩,
   ⟨0, 32758, 16379, 16384, 4, [27, 28, 33]⟩, ⟨0, 32758, 16379, 16384, 4, [40, 46]⟩,
   ⟨0, 32758, 16379, 16384, 5, [7, 8, 10]⟩, ⟨0, 32758, 16379, 16384, 5, [25, 30, 45]⟩,
   ⟨0, 32758, 16379, 16384, 5, [47, 48]⟩, ⟨0, 32758, 16379, 16384, 6, [2, 6, 12]⟩,
   ⟨0, 32758, 16379, 16384, 6, [16, 39, 43]⟩, ⟨0, 32758, 16379, 16384, 6, [49, 53]⟩,
   ⟨0, 49137, 16379, 16384, 0, [0, 11, 18]⟩, ⟨0, 49137, 16379, 16384, 0, [26, 29, 37]⟩,
   ⟨0, 49137, 16379, 16384, 0, [44, 55]⟩, ⟨0, 49137, 16379, 16384, 1, [4, 14, 17]⟩,
   ⟨0, 49137, 16379, 16384, 1, [20, 35, 38]⟩, ⟨0, 49137, 16379, 16384, 1, [41, 51]⟩,
   ⟨0, 49137, 16379, 16384, 2, [5, 13, 23]⟩, ⟨0, 49137, 16379, 16384, 2, [24, 31, 32]⟩,
   ⟨0, 49137, 16379, 16384, 2, [42, 50]⟩, ⟨0, 49137, 16379, 16384, 3, [1, 3, 19]⟩,
   ⟨0, 49137, 16379, 16384, 3, [21, 34, 36]⟩, ⟨0, 49137, 16379, 16384, 3, [52, 54]⟩,
   ⟨0, 49137, 16379, 16384, 4, [9, 15, 22]⟩, ⟨0, 49137, 16379, 16384, 4, [27, 28, 33]⟩,
   ⟨0, 49137, 16379, 16384, 4, [40, 46]⟩, ⟨0, 49137, 16379, 16384, 5, [7, 8, 10]⟩,
   ⟨0, 49137, 16379, 16384, 5, [25, 30, 45]⟩, ⟨0, 49137, 16379, 16384, 5, [47, 48]⟩,
   ⟨0, 49137, 16379, 16384, 6, [2, 6, 12]⟩, ⟨0, 49137, 16379, 16384, 6, [16, 39, 43]⟩,
   ⟨0, 49137, 16379, 16384, 6, [49, 53]⟩, ⟨0, 65516, 15, 1266, 0, [0, 11, 18]⟩,
   ⟨0, 65516, 15, 1266, 0, [26, 29, 37]⟩, ⟨0, 65516, 15, 1266, 0, [44, 55]⟩, ⟨0, 65516, 15, 1266, 1, [4, 14, 17]⟩,
   ⟨0, 65516, 15, 1266, 1, [20, 35, 38]⟩, ⟨0, 65516, 15, 1266, 1, [41, 51]⟩, ⟨0, 65516, 15, 1266, 2, [5, 13, 23]⟩,
   ⟨0, 65516, 15, 1266, 2, [24, 31, 32]⟩, ⟨0, 65516, 15, 1266, 2, [42, 50]⟩, ⟨0, 65516, 15, 1266, 3, [1, 3, 19]⟩,
   ⟨0, 65516, 15, 1266, 3, [21, 34, 36]⟩, ⟨0, 65516, 15, 1266, 3, [52, 54]⟩, ⟨0, 65516, 15, 1266, 4, [9, 15, 22]⟩,
   ⟨0, 65516, 15, 1266, 4, [27, 28, 33]⟩, ⟨0, 65516, 15, 1266, 4, [40, 46]⟩, ⟨0, 65516, 15, 1266, 5, [7, 8, 10]⟩,
   ⟨0, 65516, 15, 1266, 5, [25, 30, 45]⟩, ⟨0, 65516, 15, 1266, 5, [47, 48]⟩, ⟨0, 65516, 15, 1266, 6, [2, 6, 12]⟩,
   ⟨0, 65516, 15, 1266, 6, [16, 39, 43]⟩, ⟨0, 65516, 15, 1266, 6, [49, 53]⟩, ⟨1, 65531, 1246, 1251, 0, [0, 11, 18]⟩,
   ⟨1, 65531, 1246, 1251, 0, [26, 29, 37]⟩, ⟨1, 65531, 1246, 1251, 0, [44, 55]⟩,
   ⟨1, 65531, 1246, 1251, 1, [4, 14, 17]⟩, ⟨1, 65531, 1246, 1251, 1, [20, 35, 38]⟩,
   ⟨1, 65531, 1246, 1251, 1, [41, 51]⟩, ⟨1, 65531, 1246, 1251, 2, [5, 13, 23]⟩,
   ⟨1, 65531, 1246, 1251, 2, [24, 31, 32]⟩, ⟨1, 65531, 1246, 1251, 2, [42, 50]⟩,
   ⟨1, 65531, 1246, 1251, 3, [1, 3, 19]⟩, ⟨1, 65531, 1246, 1251, 3, [21, 34, 36]⟩,
   ⟨1, 65531, 1246, 1251, 3, [52, 54]⟩, ⟨1, 65531, 1246, 1251, 4, [9, 15, 22]⟩,
   ⟨1, 65531, 1246, 1251, 4, [27, 28, 33]⟩, ⟨1, 65531, 1246, 1251, 4, [40, 46]⟩,
   ⟨1, 65531, 1246, 1251, 5, [7, 8, 10]⟩, ⟨1, 65531, 1246, 1251, 5, [25, 30, 45]⟩,
   ⟨1, 65531, 1246, 1251, 5, [47, 48]⟩, ⟨1, 65531, 1246, 1251, 6, [2, 6, 12]⟩,
   ⟨1, 65531, 1246, 1251, 6, [16, 39, 43]⟩, ⟨1, 65531, 1246, 1251, 6, [49, 53]⟩]
theorem chks87 : ∀ w ∈ ws87, NdG.ChkTrue Pilot.Nd87.pP Pilot.LinT.t87 Pilot.Nd87.XsP Pilot.Nd87.R1P
    ThrQ87.P Pilot.Th87.tlWf Pilot.Th87.thWf w := by
  simp only [ws87, List.forall_mem_cons]
  exact ⟨NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_0_0_0,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_0_0_26,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_0_0_44,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_0_1_4,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_0_1_20,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_0_1_41,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_0_2_5,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_0_2_24,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_0_2_42,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_0_3_1,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_0_3_21,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_0_3_52,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_0_4_9,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_0_4_27,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_0_4_40,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_0_5_7,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_0_5_25,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_0_5_47,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_0_6_2,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_0_6_16,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_0_6_49,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_1_0_0,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_1_0_26,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_1_0_44,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_1_1_4,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_1_1_20,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_1_1_41,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_1_2_5,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_1_2_24,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_1_2_42,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_1_3_1,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_1_3_21,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_1_3_52,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_1_4_9,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_1_4_27,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_1_4_40,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_1_5_7,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_1_5_25,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_1_5_47,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_1_6_2,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_1_6_16,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_1_6_49,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_2_0_0,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_2_0_26,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_2_0_44,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_2_1_4,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_2_1_20,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_2_1_41,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_2_2_5,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_2_2_24,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_2_2_42,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_2_3_1,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_2_3_21,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_2_3_52,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_2_4_9,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_2_4_27,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_2_4_40,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_2_5_7,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_2_5_25,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_2_5_47,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_2_6_2,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_2_6_16,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_2_6_49,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_3_0_0,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_3_0_26,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_3_0_44,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_3_1_4,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_3_1_20,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_3_1_41,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_3_2_5,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_3_2_24,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_3_2_42,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_3_3_1,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_3_3_21,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_3_3_52,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_3_4_9,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_3_4_27,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_3_4_40,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_3_5_7,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_3_5_25,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_3_5_47,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_3_6_2,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_3_6_16,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_3_6_49,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_4_0_0,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_4_0_26,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_4_0_44,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_4_1_4,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_4_1_20,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_4_1_41,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_4_2_5,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_4_2_24,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_4_2_42,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_4_3_1,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_4_3_21,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_4_3_52,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_4_4_9,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_4_4_27,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_4_4_40,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_4_5_7,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_4_5_25,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_4_5_47,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_4_6_2,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_4_6_16,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk0_4_6_49,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk1_0_0_0,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk1_0_0_26,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk1_0_0_44,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk1_0_1_4,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk1_0_1_20,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk1_0_1_41,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk1_0_2_5,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk1_0_2_24,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk1_0_2_42,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk1_0_3_1,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk1_0_3_21,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk1_0_3_52,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk1_0_4_9,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk1_0_4_27,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk1_0_4_40,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk1_0_5_7,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk1_0_5_25,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk1_0_5_47,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk1_0_6_2,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk1_0_6_16,
    NdG.chk_of (by decide) (by decide) Pilot.Nd87.chk1_0_6_49,
    fun _ h => by simp at h⟩
theorem slots87 : ∀ w ∈ ws87, w.b < Pilot.Check95.p87.hs ∧ ∀ c < w.xs.length,
    w.xs.getD c 0 < Pilot.LinT.t87.nc ∧ Pilot.Check95.p87.slot.getD (w.xs.getD c 0) 0 = w.b := by
  decide +kernel
def S87 (g : ℕ) : ℕ := [5, 1].getD g 0
def coverB : Bool :=
  (List.range Pilot.LinT.t87.nc).all fun x => (List.range ThrQ87.P.G).all fun g =>
    (List.range (S87 g)).all fun s => ws87.any fun w => w.xs.any (fun y => y == x) && w.g == g &&
      w.gb == ThrQ87.P.st * g + 16379 * s &&
      w.nn == min 16379 (min (ThrQ87.P.st * (g + 1)) (ThrQ87.P.N + 1) - (ThrQ87.P.st * g + 16379 * s))
theorem coverB_eq : coverB = true := by
  decide +kernel
theorem cover87 : ∀ x < Pilot.LinT.t87.nc, ∀ g < ThrQ87.P.G, ∀ s < S87 g, ∃ w ∈ ws87, x ∈ w.xs ∧
    w.g = g ∧ w.gb = ThrQ87.P.st * g + 16379 * s ∧
    w.nn = min 16379 (min (ThrQ87.P.st * (g + 1)) (ThrQ87.P.N + 1) - (ThrQ87.P.st * g + 16379 * s)) := by
  intro x hx g hg s hs
  have h0 := coverB_eq
  unfold coverB at h0
  have h1 := List.all_eq_true.mp h0 x (List.mem_range.mpr hx)
  have h2 := List.all_eq_true.mp h1 g (List.mem_range.mpr hg)
  have h3 := List.all_eq_true.mp h2 s (List.mem_range.mpr hs)
  obtain ⟨w, hw, hc⟩ := List.any_eq_true.mp h3
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨h4, h5⟩, h6⟩, h7⟩ := hc
  obtain ⟨y, hy, hyx⟩ := List.any_eq_true.mp h4
  have e : y = x := beq_iff_eq.mp hyx
  rw [e] at hy
  exact ⟨w, hw, hy, beq_iff_eq.mp h5, beq_iff_eq.mp h6, beq_iff_eq.mp h7⟩
theorem hS87 : ∀ g < ThrQ87.P.G, min (ThrQ87.P.st * (g + 1)) (ThrQ87.P.N + 1) ≤
    ThrQ87.P.st * g + 16379 * S87 g := by
  decide +kernel
theorem C87 : NdG.NdCtx 87 Pilot.Check95.p87 Pilot.LinT.t87 Pilot.Nd87.pP ThrQ87.P 3 2 where
  pq := rfl
  ht := rfl
  hN := by decide +kernel
  J0 := by decide +kernel
  hKc := by norm_num
  hhs := by decide +kernel
  pS := rfl
  pL := by decide +kernel
  ph3 := by decide +kernel
  ph16 := by decide +kernel
  pa0 := rfl
  pn1 := rfl
  pbs := rfl
  hbc := by decide +kernel
  hcs19 := by decide +kernel
  hlenK := by
    intro k h2 h7
    interval_cases k <;> rfl
  hW1 := by decide +kernel
  hWtop := by decide +kernel
  hn19 := by decide +kernel
  hoff := by decide +kernel
  hw := by decide +kernel
  hlbw := by decide +kernel
  hbi0 := by decide +kernel
  hbi1 := by decide +kernel
  hbw := by decide +kernel
  ress := by decide +kernel
  fib0 := by decide +kernel
  fibj := by decide +kernel
  kab := by decide +kernel
  hKN := by decide +kernel
  hst := by decide +kernel
  hG := by decide +kernel
  hNG := by decide +kernel
  hJ0 := by decide +kernel
  hPR := rfl
theorem nodeSound87_of {Kc KA : ℕ}
    (C : NdG.NdCtx 87 Pilot.Check95.p87 Pilot.LinT.t87 Pilot.Nd87.pP ThrQ87.P Kc KA)
    (hrec : ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      BridgeP.LanesOKP Pilot.Check95.p87 (Pilot.Check95.p87.outs Pilot.Q87.o87) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < Pilot.LinT.t87.J,
        NdG.RecP Pilot.Check95.p87 Pilot.Q87.o87 Pilot.Nd87.pP Pilot.Nd87.XsP k j)
    (hrec1 : ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      BridgeP.LanesOKP Pilot.Check95.p87 (Pilot.Check95.p87.outs Pilot.Q87.o87) d →
      ∀ j < Pilot.LinT.t87.J,
        NdG.REC1 Pilot.Check95.p87 Pilot.Q87.o87 Pilot.LinT.t87 Pilot.Nd87.pP Pilot.Nd87.R1P j) :
    BridgeP.NodeSoundP Pilot.Check95.p87 Pilot.Q87.o87 242 :=
  NdG.nodeSound_of C
    (⟨hrec, hrec1, chks87, slots87, cover87, hS87, by norm_num⟩ :
      NdG.NdFacts Pilot.Check95.p87 Pilot.Q87.o87 Pilot.LinT.t87 Pilot.Nd87.pP Pilot.Nd87.XsP Pilot.Nd87.R1P
        ThrQ87.P Pilot.Th87.tlWf Pilot.Th87.thWf ws87 16379 S87)
    ThrQ87.o1 ThrQ87.o2
end CutSound.Inst87N
end
end
section
noncomputable section
namespace CutSound.Inst87R1
theorem oA0 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p87.outs o).getD 0 []).getD 0 0 = (o.getD 1 Pilot.Q87.wz).A := rfl
theorem oA1 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p87.outs o).getD 1 []).getD 0 0 = (o.getD 7 Pilot.Q87.wz).A := rfl
theorem oA2 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p87.outs o).getD 2 []).getD 0 0 = (o.getD 8 Pilot.Q87.wz).A := rfl
theorem oA3 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p87.outs o).getD 3 []).getD 0 0 = (o.getD 3 Pilot.Q87.wz).A := rfl
theorem oA4 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p87.outs o).getD 4 []).getD 0 0 = (o.getD 5 Pilot.Q87.wz).A := rfl
theorem oA5 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p87.outs o).getD 5 []).getD 0 0 = (o.getD 6 Pilot.Q87.wz).A := rfl
theorem oA6 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p87.outs o).getD 6 []).getD 0 0 = (o.getD 2 Pilot.Q87.wz).A := rfl
theorem oA7 (o : List Pilot.Check95.WR) :
    ((Pilot.Check95.p87.outs o).getD 7 []).getD 0 0 = (o.getD 4 Pilot.Q87.wz).A := rfl
theorem wrA (e : ℕ) : (Pilot.Q87.o87.getD e Pilot.Q87.wz).A = (Pilot.Q87.wr e).A := rfl
theorem hJ : Pilot.LinT.t87.J = 8 := by
  decide +kernel
theorem jlt {j : ℕ} (h : j < 8) : j < Pilot.LinT.t87.J := lt_of_lt_of_eq h hJ.symm
theorem box0 : Pilot.Nd87.R1P.getD 0 0 = Pilot.NodesU.catW (256 * Pilot.Check95.p87.hs)
    [NdRec1G.RB Pilot.Check95.p87 Pilot.Q87.o87 Pilot.LinT.t87 0,
     NdRec1G.RB Pilot.Check95.p87 Pilot.Q87.o87 Pilot.LinT.t87 1] :=
  NdRec1G.box_of (p := Pilot.Check95.p87) (o := Pilot.Q87.o87) (t := Pilot.LinT.t87) (R1s := Pilot.Nd87.R1P)
    (i := 0) (j1 := 0) (j2 := 1) Pilot.Nd87.x1a.property rfl rfl rfl rfl
    rfl rfl (by decide +kernel) rfl ((oA0 Pilot.Q87.o87).trans (wrA 1))
    rfl rfl (by decide +kernel) rfl ((oA1 Pilot.Q87.o87).trans (wrA 7))
theorem box1 : Pilot.Nd87.R1P.getD 1 0 = Pilot.NodesU.catW (256 * Pilot.Check95.p87.hs)
    [NdRec1G.RB Pilot.Check95.p87 Pilot.Q87.o87 Pilot.LinT.t87 2,
     NdRec1G.RB Pilot.Check95.p87 Pilot.Q87.o87 Pilot.LinT.t87 3] :=
  NdRec1G.box_of (p := Pilot.Check95.p87) (o := Pilot.Q87.o87) (t := Pilot.LinT.t87) (R1s := Pilot.Nd87.R1P)
    (i := 1) (j1 := 2) (j2 := 3) Pilot.Nd87.x1b.property rfl rfl rfl rfl
    rfl rfl (by decide +kernel) rfl ((oA2 Pilot.Q87.o87).trans (wrA 8))
    rfl rfl (by decide +kernel) rfl ((oA3 Pilot.Q87.o87).trans (wrA 3))
theorem box2 : Pilot.Nd87.R1P.getD 2 0 = Pilot.NodesU.catW (256 * Pilot.Check95.p87.hs)
    [NdRec1G.RB Pilot.Check95.p87 Pilot.Q87.o87 Pilot.LinT.t87 4,
     NdRec1G.RB Pilot.Check95.p87 Pilot.Q87.o87 Pilot.LinT.t87 5] :=
  NdRec1G.box_of (p := Pilot.Check95.p87) (o := Pilot.Q87.o87) (t := Pilot.LinT.t87) (R1s := Pilot.Nd87.R1P)
    (i := 2) (j1 := 4) (j2 := 5) Pilot.Nd87.x1c.property rfl rfl rfl rfl
    rfl rfl (by decide +kernel) rfl ((oA4 Pilot.Q87.o87).trans (wrA 5))
    rfl rfl (by decide +kernel) rfl ((oA5 Pilot.Q87.o87).trans (wrA 6))
theorem box3 : Pilot.Nd87.R1P.getD 3 0 = Pilot.NodesU.catW (256 * Pilot.Check95.p87.hs)
    [NdRec1G.RB Pilot.Check95.p87 Pilot.Q87.o87 Pilot.LinT.t87 6,
     NdRec1G.RB Pilot.Check95.p87 Pilot.Q87.o87 Pilot.LinT.t87 7] :=
  NdRec1G.box_of (p := Pilot.Check95.p87) (o := Pilot.Q87.o87) (t := Pilot.LinT.t87) (R1s := Pilot.Nd87.R1P)
    (i := 3) (j1 := 6) (j2 := 7) Pilot.Nd87.x1d.property rfl rfl rfl rfl
    rfl rfl (by decide +kernel) rfl ((oA6 Pilot.Q87.o87).trans (wrA 2))
    rfl rfl (by decide +kernel) rfl ((oA7 Pilot.Q87.o87).trans (wrA 4))
theorem hrec1_87 {Kc KA : ℕ} (C : NdG.NdCtx 87 Pilot.Check95.p87 Pilot.LinT.t87 Pilot.Nd87.pP ThrQ87.P Kc KA) :
    ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
    BridgeP.LanesOKP Pilot.Check95.p87 (Pilot.Check95.p87.outs Pilot.Q87.o87) d →
    ∀ j < Pilot.LinT.t87.J,
      NdG.REC1 Pilot.Check95.p87 Pilot.Q87.o87 Pilot.LinT.t87 Pilot.Nd87.pP Pilot.Nd87.R1P j := by
  intro d hl j hj
  have b0 := NdRec1G.rec1_pair C hl (R1s := Pilot.Nd87.R1P) (i := 0) (j1 := 0) (j2 := 1)
    (jlt (by decide)) (jlt (by decide)) rfl rfl rfl box0
  have b1 := NdRec1G.rec1_pair C hl (R1s := Pilot.Nd87.R1P) (i := 1) (j1 := 2) (j2 := 3)
    (jlt (by decide)) (jlt (by decide)) rfl rfl rfl box1
  have b2 := NdRec1G.rec1_pair C hl (R1s := Pilot.Nd87.R1P) (i := 2) (j1 := 4) (j2 := 5)
    (jlt (by decide)) (jlt (by decide)) rfl rfl rfl box2
  have b3 := NdRec1G.rec1_pair C hl (R1s := Pilot.Nd87.R1P) (i := 3) (j1 := 6) (j2 := 7)
    (jlt (by decide)) (jlt (by decide)) rfl rfl rfl box3
  rw [hJ] at hj
  interval_cases j
  · exact b0.1
  · exact b0.2
  · exact b1.1
  · exact b1.2
  · exact b2.1
  · exact b2.2
  · exact b3.1
  · exact b3.2
theorem nodeSound87_r {Kc KA : ℕ} (C : NdG.NdCtx 87 Pilot.Check95.p87 Pilot.LinT.t87 Pilot.Nd87.pP ThrQ87.P Kc KA)
    (hrec : ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      BridgeP.LanesOKP Pilot.Check95.p87 (Pilot.Check95.p87.outs Pilot.Q87.o87) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < Pilot.LinT.t87.J,
        NdG.RecP Pilot.Check95.p87 Pilot.Q87.o87 Pilot.Nd87.pP Pilot.Nd87.XsP k j) :
    BridgeP.NodeSoundP Pilot.Check95.p87 Pilot.Q87.o87 242 :=
  Inst87N.nodeSound87_of C hrec (hrec1_87 C)
end CutSound.Inst87R1
end
end
section
noncomputable section
namespace CutSound.SplitRec87
theorem tJ : Pilot.Check95.p87.t.J = 8 := by decide
theorem enW : Pilot.Nd87.pP.nW = 66782 := rfl
theorem ehs : Pilot.Check95.p87.hs = 7 := rfl
theorem ob0 : (Pilot.Check95.p87.outs Pilot.Q87.o87).getD 0 [] = (Pilot.Q87.wr 1).A ::
    SplitRec.obG 7 29 25 81 29 649929 540855 431781 322708 213633 104560 649930 540857 431784 322712 213638 104566
      (Pilot.Q87.wr 1) (Pilot.Q87.wr 0) := rfl
theorem ob1 : (Pilot.Check95.p87.outs Pilot.Q87.o87).getD 1 [] = (Pilot.Q87.wr 7).A ::
    Pilot.NodesPK.evenL (SplitRec.obC false 0 7 27 649930 540857 431784 322712 213638 104566
      ⟨true, true, false, true, false, false, true, false, false, true, true, false, false, false, false, true, false,
        true, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q87.wr 7) (Pilot.Q87.wr 8)) := rfl
theorem ob2 : (Pilot.Check95.p87.outs Pilot.Q87.o87).getD 2 [] = (Pilot.Q87.wr 8).A ::
    Pilot.NodesPK.oddL (SplitRec.obC false 0 7 27 649930 540857 431784 322712 213638 104566
      ⟨true, true, false, true, false, false, true, false, false, true, true, false, false, false, false, true, false,
        true, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q87.wr 7) (Pilot.Q87.wr 8)) := rfl
theorem ob3 : (Pilot.Check95.p87.outs Pilot.Q87.o87).getD 3 [] = (Pilot.Q87.wr 3).A ::
    SplitRec.obR 0 7 27 649930 540857 431784 322712 213638 104566 false true true (Pilot.Q87.wr 3) := rfl
theorem ob4 : (Pilot.Check95.p87.outs Pilot.Q87.o87).getD 4 [] = (Pilot.Q87.wr 5).A ::
    Pilot.NodesPK.evenL (SplitRec.obC false 0 7 27 649930 540857 431784 322712 213638 104566
      ⟨true, false, false, true, false, true, true, false, false, true, true, false, true, false, false, false, false,
        true, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q87.wr 5) (Pilot.Q87.wr 6)) := rfl
theorem ob5 : (Pilot.Check95.p87.outs Pilot.Q87.o87).getD 5 [] = (Pilot.Q87.wr 6).A ::
    Pilot.NodesPK.oddL (SplitRec.obC false 0 7 27 649930 540857 431784 322712 213638 104566
      ⟨true, false, false, true, false, true, true, false, false, true, true, false, true, false, false, false, false,
        true, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q87.wr 5) (Pilot.Q87.wr 6)) := rfl
theorem ob6 : (Pilot.Check95.p87.outs Pilot.Q87.o87).getD 6 [] = (Pilot.Q87.wr 2).A ::
    SplitRec.obR 0 7 27 649930 540857 431784 322712 213638 104566 false false false (Pilot.Q87.wr 2) := rfl
theorem ob7 : (Pilot.Check95.p87.outs Pilot.Q87.o87).getD 7 [] = (Pilot.Q87.wr 4).A ::
    SplitRec.obR 0 7 27 649930 540857 431784 322712 213638 104566 false true true (Pilot.Q87.wr 4) := rfl
theorem gx (i : ℕ) : Pilot.Nd87.XsP.getD i 0 = [Pilot.Nd87.xGra.val, Pilot.Nd87.xGrb.val, Pilot.Nd87.xR1L2v.val,
    Pilot.Nd87.xR1L3.val, Pilot.Nd87.xR1L45v.val, Pilot.Nd87.xR1L67.val, Pilot.Nd87.xR2L2v.val, Pilot.Nd87.xR2L3.val,
    Pilot.Nd87.xR2L45v.val, Pilot.Nd87.xR2L67.val, Pilot.Nd87.xR3L2v.val, Pilot.Nd87.xR3L3.val,
    Pilot.Nd87.xR3L45v.val, Pilot.Nd87.xR3L67.val, Pilot.Nd87.xC4L2x.val, Pilot.Nd87.xC4L3r.val,
    Pilot.Nd87.xC4L3i.val, Pilot.Nd87.xC4L4rv.val, Pilot.Nd87.xC4L4iv.val, Pilot.Nd87.xC4L5rv.val,
    Pilot.Nd87.xC4L5iv.val, Pilot.Nd87.xC4L67.val, Pilot.Nd87.xC5L2x.val, Pilot.Nd87.xC5L3r.val,
    Pilot.Nd87.xC5L3i.val, Pilot.Nd87.xC5L4rv.val, Pilot.Nd87.xC5L4iv.val, Pilot.Nd87.xC5L5rv.val,
    Pilot.Nd87.xC5L5iv.val, Pilot.Nd87.xC5L67.val].getD i 0 := rfl
theorem hK (k j a b : ℕ) {v : ℕ} (hs : (Pilot.Nd87.pP.src.getD (k - 2) []).getD j (0, 0) = (a, b))
    (hx : Pilot.Nd87.XsP.getD a 0 = v) :
    Pilot.NodesPK.recK Pilot.Nd87.pP Pilot.Nd87.XsP k j = Pilot.NodesU.fld (378 * 66782 + 256 * 7) b v := by
  unfold Pilot.NodesPK.recK
  rw [hs]
  show Pilot.NodesU.fld Pilot.Nd87.pP.E1 b (Pilot.Nd87.XsP.getD a 0) = _
  rw [hx, show Pilot.Nd87.pP.E1 = 378 * 66782 + 256 * 7 from rfl]
theorem top87 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 87 Pilot.Check95.p87 Pilot.LinT.t87 Pilot.Nd87.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p87 (Pilot.Check95.p87.outs Pilot.Q87.o87) d) {j L : ℕ} (hj : j < 8)
    (hL : Pilot.Check95.p87.lb.getD j 0 = L) (i : ℕ) (hi : i < 6) :
    NdG.Xo Pilot.Check95.p87 Pilot.Q87.o87 j (i + 2) < 2 ^ (L * (Pilot.Nd87.pP.cs.getD i 0 + 66782)) := by
  have hj' : j < Pilot.LinT.t87.J := by
    rw [← C.ht, tJ]
    exact hj
  have h := NdG.topK C hl hj' (i + 2) (by omega) (by omega)
  rw [hL, enW, Nat.add_sub_cancel] at h
  exact h
theorem rp {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 87 Pilot.Check95.p87 Pilot.LinT.t87 Pilot.Nd87.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p87 (Pilot.Check95.p87.outs Pilot.Q87.o87) d) {k j i v c X : ℕ}
    (hj1 : 1 ≤ j) (hj8 : j < 8) (hk2 : 2 ≤ k) (hk7 : k ≤ 7)
    (hf : ∃ Cc, c ≤ Cc ∧ Pilot.NodesU.fld (378 * 66782 + 256 * 7) i v = NdRecG.recC 378 7 27 66782 Cc c X)
    (hc : c = Pilot.Nd87.pP.cs.getD (k - 2) 0) (hX : X = NdG.Xo Pilot.Check95.p87 Pilot.Q87.o87 j k)
    (hrec : Pilot.NodesPK.recK Pilot.Nd87.pP Pilot.Nd87.XsP k j = Pilot.NodesU.fld (378 * 66782 + 256 * 7) i v) :
    NdG.RecP Pilot.Check95.p87 Pilot.Q87.o87 Pilot.Nd87.pP Pilot.Nd87.XsP k j := by
  have hj' : j < Pilot.LinT.t87.J := by
    rw [← C.ht, tJ]
    exact hj8
  have hlb : Pilot.Check95.p87.lb.getD j 0 = 378 := by
    interval_cases j <;> rfl
  have hw : Pilot.Check95.p87.w.getD j 0 = 27 := by
    interval_cases j <;> rfl
  have hlay : Pilot.Nd87.pP.lay.getD j (0, 0) = (Pilot.Check95.p87.hs * 27, 27) := by
    rw [ehs]
    interval_cases j <;> rfl
  refine NdG.recP_of C hl (L := 378) (w := 27) (CS := List.replicate (i + 1) c)
    (jt := List.replicate (i + 1) j) (kt := List.replicate (i + 1) k) (i := i) (v := v) hj' hk2 hk7 hlb hw hlay
    rfl ?_ (SplitRec.getD_rep j i) (SplitRec.getD_rep k i) (by rw [SplitRec.getD_rep]; exact hc) ?_
  · rw [SplitRec.getD_rep, SplitRec.getD_rep, SplitRec.getD_rep, enW, ehs, ← hX]
    exact hf
  · rw [enW, ehs]
    exact hrec
theorem rpG {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 87 Pilot.Check95.p87 Pilot.LinT.t87 Pilot.Nd87.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p87 (Pilot.Check95.p87.outs Pilot.Q87.o87) d) {k i v c X : ℕ}
    (hk2 : 2 ≤ k) (hk7 : k ≤ 7)
    (hf : ∃ Cc, c ≤ Cc ∧ Pilot.NodesU.fld (406 * 66782 + 256 * 7) i v = NdRecG.recC 406 7 29 66782 Cc c X)
    (hc : c = Pilot.Nd87.pP.cs.getD (k - 2) 0) (hX : X = NdG.Xo Pilot.Check95.p87 Pilot.Q87.o87 0 k)
    (hrec : Pilot.NodesPK.recK Pilot.Nd87.pP Pilot.Nd87.XsP k 0 =
      Pilot.NodesPK.reG 406 378 7 29 66782 17 (Pilot.NodesU.fld (406 * 66782 + 256 * 7) i v)) :
    NdG.RecP Pilot.Check95.p87 Pilot.Q87.o87 Pilot.Nd87.pP Pilot.Nd87.XsP k 0 := by
  refine NdG.recP_G C hl (L1 := 406) (L2 := 378) (wG := 29) (dd := 17) (CS := List.replicate (i + 1) c)
    (jt := List.replicate (i + 1) 0) (kt := List.replicate (i + 1) k) (i := i) (v := v) hk2 hk7 rfl rfl rfl rfl
    (by rw [ehs]; norm_num) (by norm_num) (by rw [enW]; norm_num) ?_ (SplitRec.getD_rep 0 i)
    (SplitRec.getD_rep k i) (by rw [SplitRec.getD_rep]; exact hc) ?_
  · rw [SplitRec.getD_rep, SplitRec.getD_rep, SplitRec.getD_rep, enW, ehs, ← hX]
    exact hf
  · rw [enW, ehs]
    exact hrec
theorem regLt {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 87 Pilot.Check95.p87 Pilot.LinT.t87 Pilot.Nd87.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p87 (Pilot.Check95.p87.outs Pilot.Q87.o87) d) {i Cc X : ℕ} (hi : i < 6)
    (hcC : Pilot.Nd87.pP.cs.getD i 0 ≤ Cc) (hX : X = NdG.Xo Pilot.Check95.p87 Pilot.Q87.o87 0 (i + 2)) :
    Pilot.NodesPK.reG 406 378 7 29 66782 17 (NdRecG.recC 406 7 29 66782 Cc (Pilot.Nd87.pP.cs.getD i 0) X) <
      2 ^ (378 * 66782 + 256 * 7) := by
  have h := NdG.reG_lt C hl (k := i + 2) (Cc := Cc) (L1 := 406) (L2 := 378) (wG := 29) (dd := 17) (by omega)
    (by omega) rfl rfl (by rw [ehs]; norm_num) (by norm_num) (by rw [enW]; norm_num)
    (by rw [Nat.add_sub_cancel]; exact hcC)
  rw [enW, ehs, Nat.add_sub_cancel, ← hX] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem rec0 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 87 Pilot.Check95.p87 Pilot.LinT.t87 Pilot.Nd87.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p87 (Pilot.Check95.p87.outs Pilot.Q87.o87) d) :
    ∀ k, 2 ≤ k → k ≤ 7 → NdG.RecP Pilot.Check95.p87 Pilot.Q87.o87 Pilot.Nd87.pP Pilot.Nd87.XsP k 0 := by
  have htop : ∀ i < 6, (SplitRec.obG 7 29 25 81 29 649929 540855 431781 322708 213633 104560 649930 540857 431784
      322712 213638 104566 (Pilot.Q87.wr 1) (Pilot.Q87.wr 0)).getD i 0 <
      2 ^ (406 * (Pilot.Nd87.pP.cs.getD i 0 + 66782)) := fun i hi => by
    have h := top87 C hl (j := 0) (L := 406) (by norm_num) rfl i hi
    rw [SplitRec.xo_cons ob0] at h
    exact h
  obtain ⟨g2, g3, g4, g5, g6, g7⟩ := SplitRec.recG (CS6 := Pilot.Nd87.pP.cs) Pilot.Nd87.xGa.property
    Pilot.Nd87.xGb.property Pilot.Nd87.kGa Pilot.Nd87.kGb (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) rfl rfl htop
  have hlA : ∀ j < 2, Pilot.NodesPK.reG 406 378 7 29 66782 17
      (Pilot.NodesU.fld (406 * 66782 + 256 * 7) j (Pilot.CheckP.fldAt 0 54230568 Pilot.Nd87.xGa.val)) <
      2 ^ (378 * 66782 + 256 * 7) := by
    intro j hj
    interval_cases j
    · obtain ⟨Cc, hC, he⟩ := g2
      rw [he]
      exact regLt C hl (i := 0) (by norm_num) hC (SplitRec.xo_cons ob0 0).symm
    · obtain ⟨Cc, hC, he⟩ := g3
      rw [he]
      exact regLt C hl (i := 1) (by norm_num) hC (SplitRec.xo_cons ob0 1).symm
  have hlB : ∀ j < 4, Pilot.NodesPK.reG 406 378 7 29 66782 17
      (Pilot.NodesU.fld (406 * 66782 + 256 * 7) j Pilot.Nd87.xGb.val) < 2 ^ (378 * 66782 + 256 * 7) := by
    intro j hj
    interval_cases j
    · obtain ⟨Cc, hC, he⟩ := g4
      rw [he]
      exact regLt C hl (i := 2) (by norm_num) hC (SplitRec.xo_cons ob0 2).symm
    · obtain ⟨Cc, hC, he⟩ := g5
      rw [he]
      exact regLt C hl (i := 3) (by norm_num) hC (SplitRec.xo_cons ob0 3).symm
    · obtain ⟨Cc, hC, he⟩ := g6
      rw [he]
      exact regLt C hl (i := 4) (by norm_num) hC (SplitRec.xo_cons ob0 4).symm
    · obtain ⟨Cc, hC, he⟩ := g7
      rw [he]
      exact regLt C hl (i := 5) (by norm_num) hC (SplitRec.xo_cons ob0 5).symm
  intro k hk2 hk7
  interval_cases k
  · refine rpG C hl (by norm_num) (by norm_num) g2 rfl (SplitRec.xo_cons ob0 0).symm ?_
    rw [hK 2 0 0 0 rfl ((gx 0).trans Pilot.Nd87.xGra.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hlA
  · refine rpG C hl (by norm_num) (by norm_num) g3 rfl (SplitRec.xo_cons ob0 1).symm ?_
    rw [hK 3 0 0 1 rfl ((gx 0).trans Pilot.Nd87.xGra.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hlA
  · refine rpG C hl (by norm_num) (by norm_num) g4 rfl (SplitRec.xo_cons ob0 2).symm ?_
    rw [hK 4 0 1 0 rfl ((gx 1).trans Pilot.Nd87.xGrb.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hlB
  · refine rpG C hl (by norm_num) (by norm_num) g5 rfl (SplitRec.xo_cons ob0 3).symm ?_
    rw [hK 5 0 1 1 rfl ((gx 1).trans Pilot.Nd87.xGrb.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hlB
  · refine rpG C hl (by norm_num) (by norm_num) g6 rfl (SplitRec.xo_cons ob0 4).symm ?_
    rw [hK 6 0 1 2 rfl ((gx 1).trans Pilot.Nd87.xGrb.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hlB
  · refine rpG C hl (by norm_num) (by norm_num) g7 rfl (SplitRec.xo_cons ob0 5).symm ?_
    rw [hK 7 0 1 3 rfl ((gx 1).trans Pilot.Nd87.xGrb.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hlB
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem rec6 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 87 Pilot.Check95.p87 Pilot.LinT.t87 Pilot.Nd87.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p87 (Pilot.Check95.p87.outs Pilot.Q87.o87) d) :
    ∀ k, 2 ≤ k → k ≤ 7 → NdG.RecP Pilot.Check95.p87 Pilot.Q87.o87 Pilot.Nd87.pP Pilot.Nd87.XsP k 6 := by
  have htop : ∀ i < 6, (SplitRec.obR 0 7 27 649930 540857 431784 322712 213638 104566 false false false
      (Pilot.Q87.wr 2)).getD i 0 < 2 ^ (378 * (Pilot.Nd87.pP.cs.getD i 0 + 66782)) := fun i hi => by
    have h := top87 C hl (j := 6) (L := 378) (by norm_num) rfl i hi
    rw [SplitRec.xo_cons ob6] at h
    exact h
  obtain ⟨r2, r3, r4, r5, r6, r7⟩ := SplitRecA.recR4 (CS6 := Pilot.Nd87.pP.cs) Pilot.Nd87.xR1L2.property
    Pilot.Nd87.xR1L3.property Pilot.Nd87.xR1L45.property Pilot.Nd87.xR1L67.property Pilot.Nd87.kR1L2
    Pilot.Nd87.kR1L3 Pilot.Nd87.kR1L45 Pilot.Nd87.kR1L67 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl htop
  intro k hk2 hk7
  interval_cases k
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r2 rfl (SplitRec.xo_cons ob6 0).symm
      (hK 2 6 2 0 rfl ((gx 2).trans Pilot.Nd87.xR1L2v.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r3 rfl (SplitRec.xo_cons ob6 1).symm
      (hK 3 6 3 0 rfl (gx 3))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r4 rfl (SplitRec.xo_cons ob6 2).symm
      (hK 4 6 4 0 rfl ((gx 4).trans Pilot.Nd87.xR1L45v.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r5 rfl (SplitRec.xo_cons ob6 3).symm
      (hK 5 6 4 1 rfl ((gx 4).trans Pilot.Nd87.xR1L45v.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r6 rfl (SplitRec.xo_cons ob6 4).symm
      (hK 6 6 5 0 rfl (gx 5))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r7 rfl (SplitRec.xo_cons ob6 5).symm
      (hK 7 6 5 1 rfl (gx 5))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem rec3 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 87 Pilot.Check95.p87 Pilot.LinT.t87 Pilot.Nd87.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p87 (Pilot.Check95.p87.outs Pilot.Q87.o87) d) :
    ∀ k, 2 ≤ k → k ≤ 7 → NdG.RecP Pilot.Check95.p87 Pilot.Q87.o87 Pilot.Nd87.pP Pilot.Nd87.XsP k 3 := by
  have htop : ∀ i < 6, (SplitRec.obR 0 7 27 649930 540857 431784 322712 213638 104566 false true true
      (Pilot.Q87.wr 3)).getD i 0 < 2 ^ (378 * (Pilot.Nd87.pP.cs.getD i 0 + 66782)) := fun i hi => by
    have h := top87 C hl (j := 3) (L := 378) (by norm_num) rfl i hi
    rw [SplitRec.xo_cons ob3] at h
    exact h
  obtain ⟨r2, r3, r4, r5, r6, r7⟩ := SplitRecA.recR4 (CS6 := Pilot.Nd87.pP.cs) Pilot.Nd87.xR2L2.property
    Pilot.Nd87.xR2L3.property Pilot.Nd87.xR2L45.property Pilot.Nd87.xR2L67.property Pilot.Nd87.kR2L2
    Pilot.Nd87.kR2L3 Pilot.Nd87.kR2L45 Pilot.Nd87.kR2L67 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl htop
  intro k hk2 hk7
  interval_cases k
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r2 rfl (SplitRec.xo_cons ob3 0).symm
      (hK 2 3 6 0 rfl ((gx 6).trans Pilot.Nd87.xR2L2v.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r3 rfl (SplitRec.xo_cons ob3 1).symm
      (hK 3 3 7 0 rfl (gx 7))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r4 rfl (SplitRec.xo_cons ob3 2).symm
      (hK 4 3 8 0 rfl ((gx 8).trans Pilot.Nd87.xR2L45v.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r5 rfl (SplitRec.xo_cons ob3 3).symm
      (hK 5 3 8 1 rfl ((gx 8).trans Pilot.Nd87.xR2L45v.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r6 rfl (SplitRec.xo_cons ob3 4).symm
      (hK 6 3 9 0 rfl (gx 9))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r7 rfl (SplitRec.xo_cons ob3 5).symm
      (hK 7 3 9 1 rfl (gx 9))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem rec7 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 87 Pilot.Check95.p87 Pilot.LinT.t87 Pilot.Nd87.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p87 (Pilot.Check95.p87.outs Pilot.Q87.o87) d) :
    ∀ k, 2 ≤ k → k ≤ 7 → NdG.RecP Pilot.Check95.p87 Pilot.Q87.o87 Pilot.Nd87.pP Pilot.Nd87.XsP k 7 := by
  have htop : ∀ i < 6, (SplitRec.obR 0 7 27 649930 540857 431784 322712 213638 104566 false true true
      (Pilot.Q87.wr 4)).getD i 0 < 2 ^ (378 * (Pilot.Nd87.pP.cs.getD i 0 + 66782)) := fun i hi => by
    have h := top87 C hl (j := 7) (L := 378) (by norm_num) rfl i hi
    rw [SplitRec.xo_cons ob7] at h
    exact h
  obtain ⟨r2, r3, r4, r5, r6, r7⟩ := SplitRecA.recR4 (CS6 := Pilot.Nd87.pP.cs) Pilot.Nd87.xR3L2.property
    Pilot.Nd87.xR3L3.property Pilot.Nd87.xR3L45.property Pilot.Nd87.xR3L67.property Pilot.Nd87.kR3L2
    Pilot.Nd87.kR3L3 Pilot.Nd87.kR3L45 Pilot.Nd87.kR3L67 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl rfl rfl rfl htop
  intro k hk2 hk7
  interval_cases k
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r2 rfl (SplitRec.xo_cons ob7 0).symm
      (hK 2 7 10 0 rfl ((gx 10).trans Pilot.Nd87.xR3L2v.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r3 rfl (SplitRec.xo_cons ob7 1).symm
      (hK 3 7 11 0 rfl (gx 11))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r4 rfl (SplitRec.xo_cons ob7 2).symm
      (hK 4 7 12 0 rfl ((gx 12).trans Pilot.Nd87.xR3L45v.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r5 rfl (SplitRec.xo_cons ob7 3).symm
      (hK 5 7 12 1 rfl ((gx 12).trans Pilot.Nd87.xR3L45v.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r6 rfl (SplitRec.xo_cons ob7 4).symm
      (hK 6 7 13 0 rfl (gx 13))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r7 rfl (SplitRec.xo_cons ob7 5).symm
      (hK 7 7 13 1 rfl (gx 13))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem rec12 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 87 Pilot.Check95.p87 Pilot.LinT.t87 Pilot.Nd87.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p87 (Pilot.Check95.p87.outs Pilot.Q87.o87) d) :
    ∀ k, 2 ≤ k → k ≤ 7 → NdG.RecP Pilot.Check95.p87 Pilot.Q87.o87 Pilot.Nd87.pP Pilot.Nd87.XsP k 1 ∧
      NdG.RecP Pilot.Check95.p87 Pilot.Q87.o87 Pilot.Nd87.pP Pilot.Nd87.XsP k 2 := by
  have htop := SplitRec.top_pair
    (OB := SplitRec.obC false 0 7 27 649930 540857 431784 322712 213638 104566
      ⟨true, true, false, true, false, false, true, false, false, true, true, false, false, false, false, true, false,
        true, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q87.wr 7) (Pilot.Q87.wr 8))
    (B := fun i => 2 ^ (378 * (Pilot.Nd87.pP.cs.getD i 0 + 66782)))
    (fun i hi => by
      have h := top87 C hl (j := 1) (L := 378) (by norm_num) rfl i hi
      rw [SplitRec.xo_cons ob1] at h
      exact h)
    (fun i hi => by
      have h := top87 C hl (j := 2) (L := 378) (by norm_num) rfl i hi
      rw [SplitRec.xo_cons ob2] at h
      exact h)
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := SplitRecA.recCXc ChainCXS.tw00
    (CS6 := Pilot.Nd87.pP.cs) Pilot.Nd87.xC5PF012.property Pilot.Nd87.xC5PG012V.property
    Pilot.Nd87.xC5L2x.property Pilot.Nd87.xC5L3r.property Pilot.Nd87.xC5L3i.property Pilot.Nd87.xC5L4r.property
    Pilot.Nd87.xC5L4i.property Pilot.Nd87.xC5L5r.property Pilot.Nd87.xC5L5i.property Pilot.Nd87.xC5L67.property
    Pilot.Nd87.kC5PF012 Pilot.Nd87.kC5PG012V Pilot.Nd87.kC5L2x Pilot.Nd87.kC5L3r Pilot.Nd87.kC5L3i
    Pilot.Nd87.kC5L4r Pilot.Nd87.kC5L4i Pilot.Nd87.kC5L5r Pilot.Nd87.kC5L5i Pilot.Nd87.kC5L67
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) rfl rfl rfl rfl rfl htop
  intro k hk2 hk7
  interval_cases k
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c0 rfl (SplitRec.xo_even ob1 0)
      (hK 2 1 22 0 rfl (gx 22)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c1 rfl (SplitRec.xo_odd ob2 0)
      (hK 2 2 22 1 rfl (gx 22))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c2 rfl (SplitRec.xo_even ob1 1)
      (hK 3 1 23 0 rfl (gx 23)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c3 rfl (SplitRec.xo_odd ob2 1)
      (hK 3 2 24 0 rfl (gx 24))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c4 rfl (SplitRec.xo_even ob1 2)
      (hK 4 1 25 0 rfl ((gx 25).trans Pilot.Nd87.xC5L4rv.property)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c5 rfl (SplitRec.xo_odd ob2 2)
      (hK 4 2 26 0 rfl ((gx 26).trans Pilot.Nd87.xC5L4iv.property))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c6 rfl (SplitRec.xo_even ob1 3)
      (hK 5 1 27 0 rfl ((gx 27).trans Pilot.Nd87.xC5L5rv.property)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c7 rfl (SplitRec.xo_odd ob2 3)
      (hK 5 2 28 0 rfl ((gx 28).trans Pilot.Nd87.xC5L5iv.property))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c8 rfl (SplitRec.xo_even ob1 4)
      (hK 6 1 29 0 rfl (gx 29)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c9 rfl (SplitRec.xo_odd ob2 4)
      (hK 6 2 29 1 rfl (gx 29))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c10 rfl (SplitRec.xo_even ob1 5)
      (hK 7 1 29 2 rfl (gx 29)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c11 rfl (SplitRec.xo_odd ob2 5)
      (hK 7 2 29 3 rfl (gx 29))⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem rec45 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 87 Pilot.Check95.p87 Pilot.LinT.t87 Pilot.Nd87.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p87 (Pilot.Check95.p87.outs Pilot.Q87.o87) d) :
    ∀ k, 2 ≤ k → k ≤ 7 → NdG.RecP Pilot.Check95.p87 Pilot.Q87.o87 Pilot.Nd87.pP Pilot.Nd87.XsP k 4 ∧
      NdG.RecP Pilot.Check95.p87 Pilot.Q87.o87 Pilot.Nd87.pP Pilot.Nd87.XsP k 5 := by
  have htop := SplitRec.top_pair
    (OB := SplitRec.obC false 0 7 27 649930 540857 431784 322712 213638 104566
      ⟨true, false, false, true, false, true, true, false, false, true, true, false, true, false, false, false, false,
        true, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q87.wr 5) (Pilot.Q87.wr 6))
    (B := fun i => 2 ^ (378 * (Pilot.Nd87.pP.cs.getD i 0 + 66782)))
    (fun i hi => by
      have h := top87 C hl (j := 4) (L := 378) (by norm_num) rfl i hi
      rw [SplitRec.xo_cons ob4] at h
      exact h)
    (fun i hi => by
      have h := top87 C hl (j := 5) (L := 378) (by norm_num) rfl i hi
      rw [SplitRec.xo_cons ob5] at h
      exact h)
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := SplitRecA.recCXc ChainCXS.tw00
    (CS6 := Pilot.Nd87.pP.cs) Pilot.Nd87.xC4PF012.property Pilot.Nd87.xC4PG012V.property
    Pilot.Nd87.xC4L2x.property Pilot.Nd87.xC4L3r.property Pilot.Nd87.xC4L3i.property Pilot.Nd87.xC4L4r.property
    Pilot.Nd87.xC4L4i.property Pilot.Nd87.xC4L5r.property Pilot.Nd87.xC4L5i.property Pilot.Nd87.xC4L67.property
    Pilot.Nd87.kC4PF012 Pilot.Nd87.kC4PG012V Pilot.Nd87.kC4L2x Pilot.Nd87.kC4L3r Pilot.Nd87.kC4L3i
    Pilot.Nd87.kC4L4r Pilot.Nd87.kC4L4i Pilot.Nd87.kC4L5r Pilot.Nd87.kC4L5i Pilot.Nd87.kC4L67
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) rfl rfl rfl rfl rfl htop
  intro k hk2 hk7
  interval_cases k
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c0 rfl (SplitRec.xo_even ob4 0)
      (hK 2 4 14 0 rfl (gx 14)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c1 rfl (SplitRec.xo_odd ob5 0)
      (hK 2 5 14 1 rfl (gx 14))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c2 rfl (SplitRec.xo_even ob4 1)
      (hK 3 4 15 0 rfl (gx 15)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c3 rfl (SplitRec.xo_odd ob5 1)
      (hK 3 5 16 0 rfl (gx 16))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c4 rfl (SplitRec.xo_even ob4 2)
      (hK 4 4 17 0 rfl ((gx 17).trans Pilot.Nd87.xC4L4rv.property)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c5 rfl (SplitRec.xo_odd ob5 2)
      (hK 4 5 18 0 rfl ((gx 18).trans Pilot.Nd87.xC4L4iv.property))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c6 rfl (SplitRec.xo_even ob4 3)
      (hK 5 4 19 0 rfl ((gx 19).trans Pilot.Nd87.xC4L5rv.property)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c7 rfl (SplitRec.xo_odd ob5 3)
      (hK 5 5 20 0 rfl ((gx 20).trans Pilot.Nd87.xC4L5iv.property))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c8 rfl (SplitRec.xo_even ob4 4)
      (hK 6 4 21 0 rfl (gx 21)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c9 rfl (SplitRec.xo_odd ob5 4)
      (hK 6 5 21 1 rfl (gx 21))⟩
  · exact ⟨rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c10 rfl (SplitRec.xo_even ob4 5)
      (hK 7 4 21 2 rfl (gx 21)),
      rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c11 rfl (SplitRec.xo_odd ob5 5)
      (hK 7 5 21 3 rfl (gx 21))⟩
theorem hrec87 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 87 Pilot.Check95.p87 Pilot.LinT.t87 Pilot.Nd87.pP P Kc KA) :
    ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      BridgeP.LanesOKP Pilot.Check95.p87 (Pilot.Check95.p87.outs Pilot.Q87.o87) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < Pilot.LinT.t87.J,
        NdG.RecP Pilot.Check95.p87 Pilot.Q87.o87 Pilot.Nd87.pP Pilot.Nd87.XsP k j := by
  intro d hl k hk2 hk7 j hj
  have hj8 : j < 8 := by
    rw [← C.ht, tJ] at hj
    exact hj
  interval_cases j
  · exact rec0 C hl k hk2 hk7
  · exact (rec12 C hl k hk2 hk7).1
  · exact (rec12 C hl k hk2 hk7).2
  · exact rec3 C hl k hk2 hk7
  · exact (rec45 C hl k hk2 hk7).1
  · exact (rec45 C hl k hk2 hk7).2
  · exact rec6 C hl k hk2 hk7
  · exact rec7 C hl k hk2 hk7
end CutSound.SplitRec87
end
end
