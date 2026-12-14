import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K17
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K00
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K26
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K27
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K03
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K19
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd69x0
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd69x1
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd69x2
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K23
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MNodes
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.S1x24
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.S1x25
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K04
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K11
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K05
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K08
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K15
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MParams
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K12
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd75x0
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd75x1
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.Nd77x0
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.MChainS
section
namespace CutSound.LongQ39
open Density Rank Period
def ps : List ℕ := [2, 5, 7, 11, 19, 31]
set_option maxHeartbeats 0 in
theorem profile : Bounds 453530 129600 2084120 2213720 :=
  test_sound (ps:=ps) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
def fbase := (step 2 31 1 (step 2 19 1 (step 2 11 1 (step 2 7 1 (step 2 5 1 (rank0 2))))))
theorem rbase : RankCorrect 2 453530 fbase := by
  have a0 := initial (q:=2) (by decide)
  have a1 := extend (p:=5) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p:=7) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p:=11) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p:=19) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p:=31) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  exact a5
set_option maxHeartbeats 0 in
theorem bound : ErrorBound 39 LogShort.wheel (rho 39) ((103701120 : ℝ) / 589589) := by
  have t := base_of_bounds (q:=39) (by decide) (by decide) (by decide) profile
    (origins (e:=97219800) (z:=11629) (by decide) rbase (by decide +kernel))
  have t1 := lift (p:=17) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p:=37) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p:=41) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho,denominator,numerator,show Nat.totient 39 = 24 by decide] at z ⊢
  exact z
def rankq := (step 39 41 20 (step 39 37 19 (step 39 31 34 (step 39 29 35 (step 39 23 17 (step 39 19 37 (step 39 17 23 (step 39 11 32 (step 39 7 28 (step 39 5 8 (step 39 2 20 (rank0 39))))))))))))
theorem correct : RankCorrect 39 304250263527210 rankq := by
  have h0 := initial (q:=39) (by decide)
  have h1 := extend (p:=2) (z:=20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p:=5) (z:=8) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p:=7) (z:=28) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p:=11) (z:=32) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p:=17) (z:=23) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p:=19) (z:=37) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p:=23) (z:=17) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p:=29) (z:=35) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p:=31) (z:=34) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p:=37) (z:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p:=41) (z:=20) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11
set_option maxHeartbeats 0 in
theorem endpoint : SharpLong.AtEndpoint 39 LogShort.wheel (rho 39) 1000000000 (endpointError 39 92005949541456720) :=
  endpoint_of_rank correct (by decide) (by decide) (by decide) (by decide +kernel)
theorem longCert : LongCert 39 248 := by
  refine ⟨(103701120 : ℝ) / 589589, endpointError 39 92005949541456720, by norm_num, ?_, ?_, bound, endpoint⟩
  · unfold endpointError; positivity
  · norm_num [endpointError, denominator, show Nat.totient 39 = 24 by decide]
end CutSound.LongQ39
namespace CutSound.LongQ49
open Density Rank Period
def ps : List ℕ := [2, 3, 5, 11, 13, 17, 41]
set_option maxHeartbeats 0 in
theorem profile : Bounds 2990130 614400 21268710 21883110 :=
  test_sound (ps:=ps) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
def fbase := (step 2 41 1 (step 2 17 1 (step 2 13 1 (step 2 11 1 (step 2 5 1 (step 2 3 1 (rank0 2)))))))
theorem rbase : RankCorrect 2 2990130 fbase := by
  have a0 := initial (q:=2) (by decide)
  have a1 := extend (p:=3) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p:=5) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p:=11) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p:=13) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p:=17) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extend (p:=41) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
set_option maxHeartbeats 0 in
theorem bound : ErrorBound 49 LogShort.wheel (rho 49) ((1402104448 : ℝ) / 4883879) := by
  have t := base_of_bounds (q:=49) (by decide) (by decide) (by decide) profile
    (origins (e:=1314472920) (z:=976369) (by decide) rbase (by decide +kernel))
  have t1 := lift (p:=19) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p:=23) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have t5 := lift (p:=37) (by decide) (by decide) (by decide) (by decide +kernel) t4
  have final := wheel_transfer t5 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho,denominator,numerator,show Nat.totient 49 = 42 by decide] at z ⊢
  exact z
def rankq := (step 49 41 6 (step 49 37 4 (step 49 31 19 (step 49 29 22 (step 49 23 32 (step 49 19 31 (step 49 17 26 (step 49 13 34 (step 49 11 9 (step 49 5 10 (step 49 3 33 (step 49 2 25 (rank0 49)))))))))))))
theorem correct : RankCorrect 49 2129751844690470 rankq := by
  have h0 := initial (q:=49) (by decide)
  have h1 := extend (p:=2) (z:=25) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p:=3) (z:=33) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p:=5) (z:=10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p:=11) (z:=9) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p:=13) (z:=34) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p:=17) (z:=26) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p:=19) (z:=31) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p:=23) (z:=32) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p:=29) (z:=22) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p:=31) (z:=19) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p:=37) (z:=4) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  have h12 := extend (p:=41) (z:=6) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h11
  exact h12
set_option maxHeartbeats 0 in
theorem endpoint : SharpLong.AtEndpoint 49 LogShort.wheel (rho 49) 1000000000 (endpointError 49 227456827162113780) :=
  endpoint_of_rank correct (by decide) (by decide) (by decide) (by decide +kernel)
theorem longCert : LongCert 49 401 := by
  refine ⟨(1402104448 : ℝ) / 4883879, endpointError 49 227456827162113780, by norm_num, ?_, ?_, bound, endpoint⟩
  · unfold endpointError; positivity
  · norm_num [endpointError, denominator, show Nat.totient 49 = 42 by decide]
end CutSound.LongQ49
namespace CutSound.LongQ69
open Density Rank Period
def ps : List ℕ := [2, 5, 7, 11, 13, 17, 19]
set_option maxHeartbeats 0 in
theorem profile : Bounds 3233230 829440 23848670 24678110 :=
  test_sound (ps:=ps) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel)
def fbase := (step 2 19 1 (step 2 17 1 (step 2 13 1 (step 2 11 1 (step 2 7 1 (step 2 5 1 (rank0 2)))))))
theorem rbase : RankCorrect 2 3233230 fbase := by
  have a0 := initial (q:=2) (by decide)
  have a1 := extend (p:=5) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a0
  have a2 := extend (p:=7) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a1
  have a3 := extend (p:=11) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a2
  have a4 := extend (p:=13) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a3
  have a5 := extend (p:=17) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a4
  have a6 := extend (p:=19) (z:=1) (by decide) (by decide) (by decide) (by decide) (by decide) a5
  exact a6
set_option maxHeartbeats 0 in
theorem bound : ErrorBound 69 LogShort.wheel (rho 69) ((1244410368 : ℝ) / 7436429) := by
  have t := base_of_bounds (q:=69) (by decide) (by decide) (by decide) profile
    (origins (e:=2333269440) (z:=1499469) (by decide) rbase (by decide +kernel))
  have t1 := lift (p:=29) (by decide) (by decide) (by decide) (by decide +kernel) t
  have t2 := lift (p:=31) (by decide) (by decide) (by decide) (by decide +kernel) t1
  have t3 := lift (p:=37) (by decide) (by decide) (by decide) (by decide +kernel) t2
  have t4 := lift (p:=41) (by decide) (by decide) (by decide) (by decide +kernel) t3
  have final := wheel_transfer t4 (by decide) (by decide)
  intro a ha hc x hx
  have z := final a ha hc x hx
  norm_num [rho,denominator,numerator,show Nat.totient 69 = 44 by decide] at z ⊢
  exact z
def rankq := (step 69 41 32 (step 69 37 28 (step 69 31 49 (step 69 29 50 (step 69 19 40 (step 69 17 65 (step 69 13 16 (step 69 11 44 (step 69 7 10 (step 69 5 14 (step 69 2 35 (rank0 69))))))))))))
theorem correct : RankCorrect 69 304250263527210 rankq := by
  have h0 := initial (q:=69) (by decide)
  have h1 := extend (p:=2) (z:=35) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h0
  have h2 := extend (p:=5) (z:=14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h1
  have h3 := extend (p:=7) (z:=10) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h2
  have h4 := extend (p:=11) (z:=44) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h3
  have h5 := extend (p:=13) (z:=16) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h4
  have h6 := extend (p:=17) (z:=65) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h5
  have h7 := extend (p:=19) (z:=40) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h6
  have h8 := extend (p:=29) (z:=50) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h7
  have h9 := extend (p:=31) (z:=49) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h8
  have h10 := extend (p:=37) (z:=28) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h9
  have h11 := extend (p:=41) (z:=32) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) h10
  exact h11
set_option maxHeartbeats 0 in
theorem endpoint : SharpLong.AtEndpoint 69 LogShort.wheel (rho 69) 1000000000 (endpointError 69 168432276037835040) :=
  endpoint_of_rank correct (by decide) (by decide) (by decide) (by decide +kernel)
theorem longCert : LongCert 69 236 := by
  refine ⟨(1244410368 : ℝ) / 7436429, endpointError 69 168432276037835040, by norm_num, ?_, ?_, bound, endpoint⟩
  · unfold endpointError; positivity
  · norm_num [endpointError, denominator, show Nat.totient 69 = 44 by decide]
end CutSound.LongQ69
end
section
noncomputable section
namespace CutSound.Inst69G
def D69 : PDesc.PDesc := ⟨36800, 1399989, 138412, 624205, 382380, 0, 0, 415236, 2287849, 11, 29, 9, 26, 8, 27, 81, 24,
  1177, 824736, 686325, 547914, 409504, 271092, 132682, 824735, 686323, 547911, 409500, 271087, 132676, 572, 638⟩
theorem N69 : PDesc.NumOK D69 where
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
theorem X69 : PDesc.PCtx 69 D69 Pilot.Check95.p69 where
  pq := rfl
  pR := rfl
  pM := rfl
  pa0 := rfl
  pn := rfl
  pn1 := rfl
  phs := rfl
  pm := by decide +kernel
  pbs := by decide +kernel
theorem TF69 : CompG.TabFacts 69 D69.hs CMap69.t LinQG69.kd where
  res := CMap69.res
  mul := CMap69.mul
  kds := LinQG69.kds
  chk := LinQG69.chk
  orth := PagesL1b.orth_ofK Pilot.LinTTestC.orth69
  dvd := LinQG69.dvd
theorem TC69 : PWordG.TabCtx 69 CMap69.t CMap69.pm CMap69.ck Pilot.Q69.cfg where
  res := CMap69.res
  tabk := CMap69.tab
  cfgk := CMap69.cfgok
  dvd := LinQG69.dvd
  odd := by decide
theorem W69 : CompG.WordCtx 69 D69 CMap69.t LinQG69.kd CMap69.pm CMap69.ck Pilot.Q69.cfg
    (fun x : Pilot.SegBox Pilot.Q69.sg => x.1) (fun x => x.2.2.2.1) (fun x => x.2.2.2.2.val) 110400 1000000001 20
    S1G69.segs (Pilot.WordsP.hsOf Pilot.Q69.rs) (Pilot.S69.l22 ++ Pilot.S69.l23 ++ Pilot.S69.l24) where
  TF := TF69
  TC := TC69
  WC := Glue69.WC69
  C := Glue69.FC69
  hR3 := by decide
  hcap := by decide +kernel
  N := N69
theorem JF69 : CompG.JFacts D69 Pilot.Check95.p69 CMap69.t LinQG69.kd where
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
theorem htc69 : CompG.tabC Pilot.Check95.p69 = CMap69.t := by
  have h : Pilot.Check95.p69.slot = Pilot.Check95.p69.t.sl := by
    decide +kernel
  exact CompG.tabC_self h
theorem hslot69 : ∀ x < Pilot.Check95.p69.t.nc, Pilot.Check95.p69.slot.getD x 0 < Pilot.Check95.p69.hs := by
  decide +kernel
theorem hJ4 : Pilot.Check95.p69.t.J = 4 := by
  decide +kernel
theorem len69 (o : List Pilot.Check95.WR) : (Pilot.Check95.p69.outs o).length = Pilot.Check95.p69.t.J := by
  have h1 : (Pilot.Check95.p69.outs o).length = 4 := rfl
  rw [h1, hJ4]
theorem outs0 (o : List Pilot.Check95.WR) : (Pilot.Check95.p69.outs o).getD 0 [] =
    (o.getD 1 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstU D69.hs D69.wG D69.m2 D69.m3 D69.m4 D69.m5 D69.m6 D69.m7
      (fun cu => Pilot.CheckP.bodyGTs D69.hs D69.wG D69.bG D69.m3 312000 D69.TW D69.wG D69.t2 D69.t3 D69.t4 D69.t5
        D69.t6 D69.t7 cu (o.getD 1 ⟨0, 0, 0, 0, 0⟩) (o.getD 0 ⟨0, 0, 0, 0, 0⟩) (fun _ F => F)) := rfl
theorem outs1 (o : List Pilot.Check95.WR) : (Pilot.Check95.p69.outs o).getD 1 [] =
    (o.getD 4 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstS D69.hs D69.w D69.m2 D69.m3 D69.m4 D69.m5 D69.m6 D69.m7
      (fun cs => Pilot.CheckP.bodyRt D69.hs D69.w D69.m3 cs true (o.getD 4 ⟨0, 0, 0, 0, 0⟩) (fun _ F =>
      Pilot.CheckP.fixR cs false false F)) := rfl
theorem outs2 (o : List Pilot.Check95.WR) : (Pilot.Check95.p69.outs o).getD 2 [] =
    (o.getD 2 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstS D69.hs D69.w D69.m2 D69.m3 D69.m4 D69.m5 D69.m6 D69.m7
      (fun cs => Pilot.CheckP.bodyRt D69.hs D69.w D69.m3 cs true (o.getD 2 ⟨0, 0, 0, 0, 0⟩) (fun _ F =>
      Pilot.CheckP.fixR cs false true F)) := rfl
theorem outs3 (o : List Pilot.Check95.WR) : (Pilot.Check95.p69.outs o).getD 3 [] =
    (o.getD 3 ⟨0, 0, 0, 0, 0⟩).A :: Pilot.ChainH.cstS D69.hs D69.w D69.m2 D69.m3 D69.m4 D69.m5 D69.m6 D69.m7
      (fun cs => Pilot.CheckP.bodyRt D69.hs D69.w D69.m3 cs false (o.getD 3 ⟨0, 0, 0, 0, 0⟩) (fun _ F =>
      Pilot.CheckP.fixR cs false false F)) := rfl
theorem eG : (Pilot.Q69.o69.getD 1 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D69.hs D69.wG D69.fsG D69.n D69.lm D69.p0 D69.rt 0 0 true [Pilot.Fw69.f0.val],
     Pilot.WordsP.wordB D69.hs D69.wG D69.fsG D69.n D69.lm D69.p0 D69.rt 1 0 true [Pilot.Fw69.f0.val],
     Pilot.WordsP.wordB D69.hs D69.wG D69.fsG D69.n D69.lm D69.p0 D69.rt 2 0 true [Pilot.Fw69.f0.val],
     Pilot.WordsP.wordB D69.hs D69.wG D69.fsG D69.n D69.lm D69.p0 D69.rt 3 0 true [Pilot.Fw69.f0.val],
     Pilot.WordsP.wordB D69.hs D69.wG D69.fsG D69.n D69.lm D69.p0 D69.rt 4 0 true [Pilot.Fw69.f0.val]⟩ := rfl
theorem eT : (Pilot.Q69.o69.getD 0 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.Words9.kind D69.ft D69.n D69.lm 0 Pilot.Fw69.fT.val,
     Pilot.Words9.kind D69.ft D69.n D69.lm 1 Pilot.Fw69.fT.val,
     Pilot.Words9.kind D69.ft D69.n D69.lm 2 Pilot.Fw69.fT.val,
     Pilot.Words9.kind D69.ft D69.n D69.lm 3 Pilot.Fw69.fT.val,
     Pilot.Words9.kind D69.ft D69.n D69.lm 4 Pilot.Fw69.fT.val⟩ := rfl
theorem e4 : (Pilot.Q69.o69.getD 4 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D69.hs D69.w D69.fs D69.n D69.lm D69.p0 D69.rt 0 1 false [Pilot.Fw69.f3.val],
     Pilot.WordsP.wordB D69.hs D69.w D69.fs D69.n D69.lm D69.p0 D69.rt 1 1 true [Pilot.Fw69.f3.val],
     Pilot.WordsP.wordB D69.hs D69.w D69.fs D69.n D69.lm D69.p0 D69.rt 2 1 true [Pilot.Fw69.f3.val],
     Pilot.WordsP.wordB D69.hs D69.w D69.fs D69.n D69.lm D69.p0 D69.rt 3 1 false [Pilot.Fw69.f3.val],
     Pilot.WordsP.wordB D69.hs D69.w D69.fs D69.n D69.lm D69.p0 D69.rt 4 1 false [Pilot.Fw69.f3.val]⟩ := rfl
theorem e2 : (Pilot.Q69.o69.getD 2 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D69.hs D69.w D69.fs D69.n D69.lm D69.p0 D69.rt 0 1 true [Pilot.Fw69.f1.val],
     Pilot.WordsP.wordB D69.hs D69.w D69.fs D69.n D69.lm D69.p0 D69.rt 1 1 false [Pilot.Fw69.f1.val],
     Pilot.WordsP.wordB D69.hs D69.w D69.fs D69.n D69.lm D69.p0 D69.rt 2 1 false [Pilot.Fw69.f1.val],
     Pilot.WordsP.wordB D69.hs D69.w D69.fs D69.n D69.lm D69.p0 D69.rt 3 1 true [Pilot.Fw69.f1.val],
     Pilot.WordsP.wordB D69.hs D69.w D69.fs D69.n D69.lm D69.p0 D69.rt 4 1 false [Pilot.Fw69.f1.val]⟩ := rfl
theorem e3 : (Pilot.Q69.o69.getD 3 ⟨0, 0, 0, 0, 0⟩) =
    ⟨Pilot.WordsP.wordB D69.hs D69.w D69.fs D69.n D69.lm D69.p0 D69.rt 0 1 false [Pilot.Fw69.f2.val],
     Pilot.WordsP.wordB D69.hs D69.w D69.fs D69.n D69.lm D69.p0 D69.rt 1 1 false [Pilot.Fw69.f2.val],
     Pilot.WordsP.wordB D69.hs D69.w D69.fs D69.n D69.lm D69.p0 D69.rt 2 1 false [Pilot.Fw69.f2.val],
     Pilot.WordsP.wordB D69.hs D69.w D69.fs D69.n D69.lm D69.p0 D69.rt 3 1 false [Pilot.Fw69.f2.val],
     Pilot.WordsP.wordB D69.hs D69.w D69.fs D69.n D69.lm D69.p0 D69.rt 4 1 false [Pilot.Fw69.f2.val]⟩ := rfl
structure Box69 : Prop where
  hG : Pilot.ChainH.cstU 11 29 824736 686325 547914 409504 271092 132682 (fun cu =>
    Pilot.CheckP.bodyGTs 11 29 24 686325 312000 81 29 824735 686323 547911 409500 271087 132676 cu
      (Pilot.Q69.o69.getD 1 ⟨0, 0, 0, 0, 0⟩) (Pilot.Q69.o69.getD 0 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true
  pos4 : (Pilot.Q69.o69.getD 4 ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true
  pos2 : (Pilot.Q69.o69.getD 2 ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true
  pos3 : (Pilot.Q69.o69.getD 3 ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true
theorem lit69 : S1I.TLit 81 29 ⟨824735, 686323, 547911, 409500, 271087, 132676⟩ :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by
   norm_num⟩
theorem link69 : ChainLink.LinkLen ⟨824736, 686325, 547914, 409504, 271092, 132682⟩ ⟨824735, 686323, 547911, 409500,
    271087, 132676⟩ :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by
   norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem hG (B : Box69) : Pilot.ChainH.cstU D69.hs D69.wG D69.m2 D69.m3 D69.m4 D69.m5 D69.m6 D69.m7 (fun cu =>
    Pilot.CheckP.bodyGTs D69.hs D69.wG D69.bG D69.m3 312000 D69.TW D69.wG D69.t2 D69.t3 D69.t4 D69.t5 D69.t6 D69.t7 cu
      (Pilot.Q69.o69.getD 1 ⟨0, 0, 0, 0, 0⟩) (Pilot.Q69.o69.getD 0 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true :=
  B.hG
def cs0 : Pilot.ChainH.CS := Pilot.ChainH.cstS 0 0 0 0 0 0 0 0 (fun cs => cs)
theorem x4 (B : Box69) : Pilot.ChainH.cstS D69.hs D69.w D69.m2 D69.m3 D69.m4 D69.m5 D69.m6 D69.m7 (fun cs =>
    Pilot.CheckP.bodyRt D69.hs D69.w D69.m3 cs true (Pilot.Q69.o69.getD 4 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true :=
  (RtGsG.rt_ok D69.hs D69.w D69.m2 D69.m3 D69.m4 D69.m5 D69.m6 D69.m7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) true
    (Pilot.Q69.o69.getD 4 ⟨0, 0, 0, 0, 0⟩)).trans ((BoxG.boxR_ok D69.hs D69.w D69.m2 D69.m3 D69.m4 D69.m5 D69.m6 D69.m7 true
    (Pilot.Q69.o69.getD 4 ⟨0, 0, 0, 0, 0⟩)).trans B.pos4)
theorem x2 (B : Box69) : Pilot.ChainH.cstS D69.hs D69.w D69.m2 D69.m3 D69.m4 D69.m5 D69.m6 D69.m7 (fun cs =>
    Pilot.CheckP.bodyRt D69.hs D69.w D69.m3 cs true (Pilot.Q69.o69.getD 2 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true :=
  (RtGsG.rt_ok D69.hs D69.w D69.m2 D69.m3 D69.m4 D69.m5 D69.m6 D69.m7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) true
    (Pilot.Q69.o69.getD 2 ⟨0, 0, 0, 0, 0⟩)).trans ((BoxG.boxR_ok D69.hs D69.w D69.m2 D69.m3 D69.m4 D69.m5 D69.m6 D69.m7 true
    (Pilot.Q69.o69.getD 2 ⟨0, 0, 0, 0, 0⟩)).trans B.pos2)
theorem x3 (B : Box69) : Pilot.ChainH.cstS D69.hs D69.w D69.m2 D69.m3 D69.m4 D69.m5 D69.m6 D69.m7 (fun cs =>
    Pilot.CheckP.bodyRt D69.hs D69.w D69.m3 cs false (Pilot.Q69.o69.getD 3 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true :=
  (RtGsG.rt_ok D69.hs D69.w D69.m2 D69.m3 D69.m4 D69.m5 D69.m6 D69.m7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) false
    (Pilot.Q69.o69.getD 3 ⟨0, 0, 0, 0, 0⟩)).trans ((BoxG.boxR_ok D69.hs D69.w D69.m2 D69.m3 D69.m4 D69.m5 D69.m6 D69.m7 false
    (Pilot.Q69.o69.getD 3 ⟨0, 0, 0, 0, 0⟩)).trans B.pos3)
set_option maxHeartbeats 1000000 in
theorem g69 (B : Box69) : CompG.CompOK Pilot.Check95.p69 Pilot.Q69.o69 (CompG.dT 69 D69 CMap69.t LinQG69.kd W69.TF)
    0 ∧
    CompG.GInfo 69 D69 CMap69.t LinQG69.kd W69.TF :=
  RtGsG.g_okS (o := Pilot.Q69.o69) (us := Pilot.Q69.us) (i0 := 0) (pre0 := 0) (F0 := Pilot.Fw69.f0.val) (s := 312000)
    (FT := Pilot.Fw69.fT.val) W69 X69 JF69 Glue69.T69 Glue69.perm69 (by decide +kernel) (outs0 Pilot.Q69.o69) eG eT rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw69.f0.property
    (by decide +kernel) Pilot.Fw69.fT.property lit69 link69 (hG B)
set_option maxHeartbeats 1000000 in
theorem r1 (B : Box69) : CompG.CompOK Pilot.Check95.p69 Pilot.Q69.o69 (CompG.dT 69 D69 CMap69.t LinQG69.kd W69.TF)
    1 :=
  RtGsG.real_okT (o := Pilot.Q69.o69) (j := 1) (e := 4) (s0 := false) (sw := true) (sr := true) (sa := false) (sm := false)
    (negPW := true) W69 X69 JF69 (g69 B).2 (outs1 Pilot.Q69.o69)
    (EisG.crep_of W69 (j := 1) (i := 3) (pre := 891) (F := Pilot.Fw69.f3.val) e4 (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw69.f3.property)
    rfl (by decide +kernel) (by norm_num) (by decide +kernel) (x4 B) rfl
set_option maxHeartbeats 1000000 in
theorem r2 (B : Box69) : CompG.CompOK Pilot.Check95.p69 Pilot.Q69.o69 (CompG.dT 69 D69 CMap69.t LinQG69.kd W69.TF)
    2 :=
  RtGsG.real_okT (o := Pilot.Q69.o69) (j := 2) (e := 2) (s0 := true) (sw := false) (sr := false) (sa := true) (sm := false)
    (negPW := true) W69 X69 JF69 (g69 B).2 (outs2 Pilot.Q69.o69)
    (EisG.crep_of W69 (j := 2) (i := 1) (pre := 319) (F := Pilot.Fw69.f1.val) e2 (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw69.f1.property)
    rfl (by decide +kernel) (by norm_num) (by decide +kernel) (x2 B) rfl
set_option maxHeartbeats 1000000 in
theorem r3 (B : Box69) : CompG.CompOK Pilot.Check95.p69 Pilot.Q69.o69 (CompG.dT 69 D69 CMap69.t LinQG69.kd W69.TF)
    3 :=
  RtGsG.real_okT (o := Pilot.Q69.o69) (j := 3) (e := 3) (s0 := false) (sw := false) (sr := false) (sa := false) (sm := false)
    (negPW := false) W69 X69 JF69 (g69 B).2 (outs3 Pilot.Q69.o69)
    (EisG.crep_of W69 (j := 3) (i := 2) (pre := 605) (F := Pilot.Fw69.f2.val) e3 (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) Pilot.Fw69.f2.property)
    rfl (by decide +kernel) (by norm_num) (by decide +kernel) (x3 B) rfl
theorem lowCert69_of (hN : BridgeP.NodeSoundP Pilot.Check95.p69 Pilot.Q69.o69 236) (B : Box69) : LowCert 69 := by
  refine CompG.lowCert_of X69 N69 W69.TF htc69 W69.WC (by decide) LongQ69.longCert hN hslot69
    (len69 Pilot.Q69.o69) ?_
  intro j hj
  rw [hJ4] at hj
  interval_cases j
  · exact (g69 B).1
  · exact (r1 B)
  · exact (r2 B)
  · exact (r3 B)
theorem lowCert69 {Kc KA : ℕ} (C : NdG.NdCtx 69 Pilot.Check95.p69 Pilot.LinT.t69 Pilot.Nd69.pP ThrQ69.P Kc KA)
    (hrec : ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      BridgeP.LanesOKP Pilot.Check95.p69 (Pilot.Check95.p69.outs Pilot.Q69.o69) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < Pilot.LinT.t69.J,
        NdG.RecP Pilot.Check95.p69 Pilot.Q69.o69 Pilot.Nd69.pP Pilot.Nd69.XsP k j)
    (B : Box69) : LowCert 69 :=
  lowCert69_of (Inst69R1.nodeSound69_r C hrec) B
end CutSound.Inst69G
end
end
section
noncomputable section
namespace CutSound.SplitRecCB
theorem te0 : ChainPXS.TwOK true 0 1 0 := by
  unfold ChainPXS.TwOK
  exact Or.inl ⟨rfl, rfl, rfl⟩
theorem foldC0 (h w : ℕ) : Pilot.CheckP.foldC 0 h w = Pilot.ChainH.cm h w := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem okRt_eq (h w m3 : ℕ) (cs : Pilot.ChainH.CS) (neg : Bool) (x : Pilot.Check95.WR) :
    Pilot.CheckP.bodyRt h w m3 cs neg x (fun ok _ => ok) = x.toList.all (fun v => Nat.ble 1 v) := by
  simp only [Pilot.CheckP.bodyRt, Pilot.ChainPX.chainRt, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem cstS_const {α : Type} (h w m2 m3 m4 m5 m6 m7 : ℕ) (a : α) :
    Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun _ => a) = a := by
  simp only [Pilot.ChainH.cstS, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem boxRt_ok (h w m2 m3 m4 m5 m6 m7 : ℕ) (neg : Bool) (x : Pilot.Check95.WR) :
    Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.CheckP.bodyRt h w m3 cs neg x (fun ok _ => ok)) =
      x.toList.all (fun v => Nat.ble 1 v) := by
  have e : (fun cs => Pilot.CheckP.bodyRt h w m3 cs neg x (fun ok _ => ok)) =
      (fun _ => x.toList.all (fun v => Nat.ble 1 v)) := funext (fun cs => okRt_eq h w m3 cs neg x)
  exact (congrArg (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7) e).trans (cstS_const h w m2 m3 m4 m5 m6 m7 _)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem g4_le (h w b : ℕ) (cu : Pilot.ChainH.CU) (y : ℕ) : Pilot.ChainS.bodyG4 h w b cu y (fun _ a => a) ≤ cu.mh4 := by
  simp only [Pilot.ChainS.bodyG4, Pilot.ChainS.chainG4, ChainUW.natStrict_eq]
  exact Nat.and_le_right
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem g5_le (h w b : ℕ) (cu : Pilot.ChainH.CU) (G : Pilot.Check95.WR) (y : ℕ) :
    Pilot.ChainS.bodyG5 h w b cu G y (fun _ a _ _ => a) ≤ cu.mh5 := by
  simp only [Pilot.ChainS.bodyG5, Pilot.ChainS.chainG5, ChainUW.natStrict_eq]
  exact Nat.and_le_right
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem bodyG3s_cps {α : Type} {s : ℕ} (hs : (s == 0) = false) (h w b : ℕ) (cu : Pilot.ChainH.CU)
    (G : Pilot.Check95.WR) (y : ℕ) (k : Bool → ℕ → α) :
    Pilot.ChainS.bodyG3 h w b s cu G y k =
      k (Pilot.ChainS.bodyG3 h w b s cu G y (fun ok _ => ok)) (Pilot.ChainS.bodyG3 h w b s cu G y (fun _ a => a)) := by
  simp only [Pilot.ChainS.bodyG3, Pilot.ChainS.chainG3x, hs, cond_false, Pilot.ChainS.chainG3s,
    ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem bodyG4_cps {α : Type} (h w b : ℕ) (cu : Pilot.ChainH.CU) (y : ℕ) (k : Bool → ℕ → α) :
    Pilot.ChainS.bodyG4 h w b cu y k =
      k (Pilot.ChainS.bodyG4 h w b cu y (fun ok _ => ok)) (Pilot.ChainS.bodyG4 h w b cu y (fun _ a => a)) := by
  simp only [Pilot.ChainS.bodyG4, Pilot.ChainS.chainG4, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem bodyG5_cps {α : Type} (h w b : ℕ) (cu : Pilot.ChainH.CU) (G : Pilot.Check95.WR) (y : ℕ)
    (k : Bool → ℕ → ℕ → ℕ → α) :
    Pilot.ChainS.bodyG5 h w b cu G y k =
      k (Pilot.ChainS.bodyG5 h w b cu G y (fun ok _ _ _ => ok)) (Pilot.ChainS.bodyG5 h w b cu G y (fun _ a _ _ => a))
        (Pilot.ChainS.bodyG5 h w b cu G y (fun _ _ a _ => a)) (Pilot.ChainS.bodyG5 h w b cu G y (fun _ _ _ a => a)) := by
  simp only [Pilot.ChainS.bodyG5, Pilot.ChainS.chainG5, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyGTs_ok (h w b m3 s TW B t2 t3 t4 t5 t6 t7 : ℕ) (cu : Pilot.ChainH.CU) (G T : Pilot.Check95.WR) :
    Pilot.CheckP.bodyGTs h w b m3 s TW B t2 t3 t4 t5 t6 t7 cu G T (fun ok _ => ok) =
      ((Pilot.ChainH.chainT TW B t2 t3 t4 t5 t6 t7 T.P0 T.W T.R1 T.A T.Am (fun _ D => D.all (fun d => d == 0)) &&
        (Pilot.CheckP.bodyGTs h w b m3 s TW B t2 t3 t4 t5 t6 t7 cu G T (fun _ F => F)).all
          (fun f => (f &&& Pilot.ChainH.chkWord cu h w b) == 0)) && G.toList.all (fun v => Nat.ble 1 v)) := by
  simp only [Pilot.CheckP.bodyGTs, Pilot.ChainPX.chainGs, Pilot.ChainH.chainT, ChainUW.natStrict_eq]
  try rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyGTs_out (h w b m3 s TW B t2 t3 t4 t5 t6 t7 : ℕ) (cu : Pilot.ChainH.CU) (G T : Pilot.Check95.WR) :
    Pilot.CheckP.bodyGTs h w b m3 s TW B t2 t3 t4 t5 t6 t7 cu G T (fun _ F => F) =
      Pilot.ChainPX.chainGs h cu w m3 s G.P0 (G.W * Pilot.ChainH.cm h w) G.R1
        (G.R1 * (Pilot.ChainH.cm h w <<< (2 * h * w))) (G.A * (Pilot.ChainH.cm h w <<< (2 * h * w)))
        (G.Am * Pilot.ChainH.cm h w) (fun F => F) := by
  simp only [Pilot.CheckP.bodyGTs, Pilot.ChainPX.chainGs, Pilot.ChainH.chainT, ChainUW.natStrict_eq]
  try rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem gt_of_splitF (h w b m3 s TW B t2 t3 t4 t5 t6 t7 : ℕ) (cu : Pilot.ChainH.CU) (G T : Pilot.Check95.WR)
    (hs : (s == 0) = false)
    (h2 : SplitGX.g2Ok h w b cu G = true)
    (h3 : Pilot.ChainS.bodyG3 h w b s cu G (SplitGX.g2F h w b cu G) (fun ok _ => ok) = true)
    (h4 : Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun ok _ => ok) = true)
    (h5 : Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
      (fun ok _ _ _ => ok) = true)
    (h67 : Pilot.ChainS.bodyG67 h w b cu (SplitGX.g2F h w b cu G)
      (Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
        (fun _ _ a _ => a))
      (Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
        (fun _ _ _ a => a)) (fun ok _ _ => ok) = true)
    (hT : Pilot.ChainS.okT TW B t2 t3 t4 t5 t6 t7 T = true) :
    Pilot.CheckP.bodyGTs h w b m3 s TW B t2 t3 t4 t5 t6 t7 cu G T (fun ok _ => ok) = true := by
  rw [bodyGTs_ok, bodyGTs_out]
  unfold Pilot.ChainS.okT at hT
  simp only [SplitGX.g2Ok, SplitGX.g2F, Pilot.ChainS.bodyG2, Pilot.ChainS.bodyG3, Pilot.ChainS.bodyG4,
    Pilot.ChainS.bodyG5, Pilot.ChainS.bodyG67, Pilot.ChainS.chainG2, Pilot.ChainS.chainG3x, hs, cond_false,
    Pilot.ChainS.chainG3s, Pilot.ChainS.chainG4, Pilot.ChainS.chainG5, Pilot.ChainS.chainG67,
    Pilot.ChainPX.chainGs, Pilot.ChainS.okG, ChainUW.natStrict_eq, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, Pilot.Check95.WR.toList] at h2 h3 h4 h5 h67 ⊢
  tauto
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem gCoreF {xa xb xc xd xe Na Nb Nc Nd Ne E2 K2 X0 E3 E4 K4 E5 K5 E55 E6 h w b m3 s TW B t2 t3 t4 t5 t6 t7
    lb hs ww nW c4 c5 : ℕ} {X3 : ℕ → ℕ} {X6 : ℕ → ℕ → ℕ} {cu : Pilot.ChainH.CU} {G T : Pilot.Check95.WR}
    (hxa : xa = Pilot.ChainS.bodyG2 h w b cu G (fun ok f2 => Pilot.CheckP.recB2 E2 K2
      (ok && Pilot.ChainS.fitW K2 [f2]) X0 [f2]))
    (hxb : xb = Pilot.ChainS.bodyG3 h w b s cu G (Pilot.CheckP.fldAt E2 K2 xa)
      (fun ok f3 => Pilot.CheckP.withChk E3 ok (X3 f3)))
    (hxc : xc = Pilot.ChainS.bodyG4 h w b cu (Pilot.CheckP.fldAt E2 K2 xa) (fun ok f4 =>
      Pilot.CheckP.recB2 E4 K4 (ok && Pilot.ChainS.fitW K4 [f4]) (Pilot.CheckP.extW lb hs ww nW [c4] [f4]) [f4]))
    (hxd : xd = Pilot.ChainS.bodyG5 h w b cu G (Pilot.CheckP.fldAt E4 K4 xc) (fun ok f5 f4h f5h =>
      Pilot.CheckP.recB2 E5 K5 (ok && Pilot.ChainS.fitW K5 [f4h, f5h]) (Pilot.CheckP.extW lb hs ww nW [c5] [f5])
        [f4h, f5h]))
    (hxe : xe = Pilot.ChainS.bodyG67 h w b cu (Pilot.CheckP.fldAt E2 K2 xa) (Pilot.CheckP.fldAt E5 K5 xd)
      (Pilot.CheckP.fldAt E55 K5 xd) (fun ok f6 f7 => Pilot.CheckP.withChk E6 ok (X6 f6 f7)))
    (ka : Pilot.CheckP.ckTop Na xa = true) (kb : Pilot.CheckP.ckTop Nb xb = true)
    (kc : Pilot.CheckP.ckTop Nc xc = true) (kd : Pilot.CheckP.ckTop Nd xd = true)
    (ke : Pilot.CheckP.ckTop Ne xe = true)
    (kT : Pilot.ChainS.okT TW B t2 t3 t4 t5 t6 t7 T = true)
    (hs0 : (s == 0) = false) (h3w : 3 * ww ≤ 128) (hX0 : X0 < 2^E2)
    (hE4 : (lb * nW + 256 * hs) * 1 ≤ E4) (hE5 : (lb * nW + 256 * hs) * 1 ≤ E5)
    (hNa : Na = E2 + K2) (hNb : Nb = E3) (hNc : Nc = E4 + K4) (hNd : Nd = E5 + 2 * K5) (hNe : Ne = E6)
    (hE55 : E55 = E5 + K5)
    (hm4 : cu.mh4 < 2^(lb * (c4 + nW))) (hm5 : cu.mh5 < 2^(lb * (c5 + nW))) :
    Pilot.CheckP.bodyGTs h w b m3 s TW B t2 t3 t4 t5 t6 t7 cu G T (fun ok _ => ok) = true := by
  rw [hNb] at kb
  rw [hNe] at ke
  have hxa1 : xa = Pilot.CheckP.recB2 E2 K2 (SplitGX.g2Ok h w b cu G && Pilot.ChainS.fitW K2 [SplitGX.g2F h w b cu G])
      X0 [SplitGX.g2F h w b cu G] :=
    hxa.trans (SplitGX.bodyG2_cps h w b cu G _)
  have hok2 : (SplitGX.g2Ok h w b cu G && Pilot.ChainS.fitW K2 [SplitGX.g2F h w b cu G]) = true :=
    SplitG.ok_of_recB2 ka hxa1 (by rw [hNa, List.length_singleton, Nat.one_mul])
  obtain ⟨hO2, hfit2⟩ := ChainCXS.band_split hok2
  have hY2 : SplitGX.g2F h w b cu G < 2^K2 := SplitG.fitW_lt hfit2 _ (List.mem_singleton_self _)
  have hr2 : Pilot.CheckP.fldAt E2 K2 xa = SplitGX.g2F h w b cu G := by
    rw [hxa1, hok2]
    exact SplitG.fldAt_recB2 hX0 hY2
  have hxb1 : xb = Pilot.CheckP.withChk E3 (Pilot.ChainS.bodyG3 h w b s cu G (SplitGX.g2F h w b cu G)
      (fun ok _ => ok)) (X3 (Pilot.ChainS.bodyG3 h w b s cu G (SplitGX.g2F h w b cu G) (fun _ a => a))) := by
    rw [hxb, hr2]
    exact bodyG3s_cps hs0 h w b cu G (SplitGX.g2F h w b cu G) _
  have hO3 := SplitG.ok_of_ckTop kb hxb1
  have hxc1 : xc = Pilot.CheckP.recB2 E4 K4
      (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun ok _ => ok) &&
        Pilot.ChainS.fitW K4 [Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a)])
      (Pilot.CheckP.extW lb hs ww nW [c4] [Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a)])
      [Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a)] := by
    rw [hxc, hr2]
    exact bodyG4_cps h w b cu (SplitGX.g2F h w b cu G) _
  have hok4 := SplitG.ok_of_recB2 kc hxc1 (by rw [hNc, List.length_singleton, Nat.one_mul])
  obtain ⟨hO4, hfit4⟩ := ChainCXS.band_split hok4
  have hY4 : Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a) < 2^K4 :=
    SplitG.fitW_lt hfit4 _ (List.mem_singleton_self _)
  have hX4 : Pilot.CheckP.extW lb hs ww nW [c4]
      [Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a)] < 2^E4 :=
    SplitGX.extW1_lt h3w (lt_of_le_of_lt (g4_le h w b cu _) hm4) hE4
  have hr4 : Pilot.CheckP.fldAt E4 K4 xc = Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a) := by
    rw [hxc1, hok4]
    exact SplitG.fldAt_recB2 hX4 hY4
  have hxd1 : xd = Pilot.CheckP.recB2 E5 K5
      (Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
        (fun ok _ _ _ => ok) &&
        Pilot.ChainS.fitW K5
          [Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
            (fun _ _ a _ => a),
           Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
            (fun _ _ _ a => a)])
      (Pilot.CheckP.extW lb hs ww nW [c5]
        [Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
          (fun _ a _ _ => a)])
      [Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
        (fun _ _ a _ => a),
       Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
        (fun _ _ _ a => a)] := by
    rw [hxd, hr4]
    exact bodyG5_cps h w b cu G _ _
  have hok5 := SplitG.ok_of_recB2 kd hxd1 (hNd.trans rfl)
  obtain ⟨hO5, hfit5⟩ := ChainCXS.band_split hok5
  have hw4 := SplitG.fitW_lt hfit5
    (Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
      (fun _ _ a _ => a)) (by simp)
  have hw5 := SplitG.fitW_lt hfit5
    (Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
      (fun _ _ _ a => a)) (by simp)
  have hX5 : Pilot.CheckP.extW lb hs ww nW [c5]
      [Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
        (fun _ a _ _ => a)] < 2^E5 :=
    SplitGX.extW1_lt h3w (lt_of_le_of_lt (g5_le h w b cu G _) hm5) hE5
  have hxd2 : xd = Pilot.CheckP.recB2 E5 K5 true
      (Pilot.CheckP.extW lb hs ww nW [c5]
        [Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
          (fun _ a _ _ => a)])
      [Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
        (fun _ _ a _ => a),
       Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
        (fun _ _ _ a => a)] := by
    rw [hxd1, hok5]
  obtain ⟨hr45, hr55⟩ := SplitGX.fldAt_recB2_2 hX5 hw4 hw5
  rw [← hxd2] at hr45 hr55
  rw [← hE55] at hr55
  have hxe1 : xe = Pilot.CheckP.withChk E6 (Pilot.ChainS.bodyG67 h w b cu (SplitGX.g2F h w b cu G)
      (Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
        (fun _ _ a _ => a))
      (Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
        (fun _ _ _ a => a)) (fun ok _ _ => ok))
      (X6 (Pilot.ChainS.bodyG67 h w b cu (SplitGX.g2F h w b cu G)
        (Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
          (fun _ _ a _ => a))
        (Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
          (fun _ _ _ a => a)) (fun _ u _ => u))
        (Pilot.ChainS.bodyG67 h w b cu (SplitGX.g2F h w b cu G)
          (Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
            (fun _ _ a _ => a))
          (Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
            (fun _ _ _ a => a)) (fun _ _ u => u))) := by
    rw [hxe, hr2, hr45, hr55]
    exact SplitGX.bodyG67_cps h w b cu _ _ _ _
  have hO67 := SplitG.ok_of_ckTop ke hxe1
  exact gt_of_splitF h w b m3 s TW B t2 t3 t4 t5 t6 t7 cu G T hs0 hO2 hO3 hO4 hO5 hO67 kT
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem gSplitF {xa xb xc xd xe Na Nb Nc Nd Ne E2 K2 X0 E3 E4 K4 E5 K5 E55 E6 h w b s TW B t2 t3 t4 t5 t6 t7
    m2 m3 m4 m5 m6 m7 lb hs ww nW c4 c5 : ℕ} {X3 : ℕ → ℕ} {X6 : ℕ → ℕ → ℕ} {G T : Pilot.Check95.WR}
    (hxa : xa = Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => Pilot.ChainS.bodyG2 h w b cu G
      (fun ok f2 => Pilot.CheckP.recB2 E2 K2 (ok && Pilot.ChainS.fitW K2 [f2]) X0 [f2])))
    (hxb : xb = Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => Pilot.ChainS.bodyG3 h w b s cu G
      (Pilot.CheckP.fldAt E2 K2 xa) (fun ok f3 => Pilot.CheckP.withChk E3 ok (X3 f3))))
    (hxc : xc = Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => Pilot.ChainS.bodyG4 h w b cu
      (Pilot.CheckP.fldAt E2 K2 xa) (fun ok f4 => Pilot.CheckP.recB2 E4 K4 (ok && Pilot.ChainS.fitW K4 [f4])
        (Pilot.CheckP.extW lb hs ww nW [c4] [f4]) [f4])))
    (hxd : xd = Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => Pilot.ChainS.bodyG5 h w b cu G
      (Pilot.CheckP.fldAt E4 K4 xc) (fun ok f5 f4h f5h => Pilot.CheckP.recB2 E5 K5
        (ok && Pilot.ChainS.fitW K5 [f4h, f5h]) (Pilot.CheckP.extW lb hs ww nW [c5] [f5]) [f4h, f5h])))
    (hxe : xe = Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => Pilot.ChainS.bodyG67 h w b cu
      (Pilot.CheckP.fldAt E2 K2 xa) (Pilot.CheckP.fldAt E5 K5 xd) (Pilot.CheckP.fldAt E55 K5 xd)
      (fun ok f6 f7 => Pilot.CheckP.withChk E6 ok (X6 f6 f7))))
    (ka : Pilot.CheckP.ckTop Na xa = true) (kb : Pilot.CheckP.ckTop Nb xb = true)
    (kc : Pilot.CheckP.ckTop Nc xc = true) (kd : Pilot.CheckP.ckTop Nd xd = true)
    (ke : Pilot.CheckP.ckTop Ne xe = true)
    (kT : Pilot.ChainS.okT TW B t2 t3 t4 t5 t6 t7 T = true)
    (hlb : 2 ≤ 2 * h * w) (h3 : m3 ≤ m2) (h4 : m4 ≤ m2) (h5 : m5 ≤ m2) (h6 : m6 ≤ m2) (h7 : m7 ≤ m2)
    (hL : lb = 2 * h * w) (h3w : 3 * ww ≤ 128) (hm4 : m4 = c4 + nW) (hm5 : m5 = c5 + nW)
    (hs0 : (s == 0) = false) (hX0 : X0 < 2^E2)
    (hE4 : (lb * nW + 256 * hs) * 1 ≤ E4) (hE5 : (lb * nW + 256 * hs) * 1 ≤ E5)
    (hNa : Na = E2 + K2) (hNb : Nb = E3) (hNc : Nc = E4 + K4) (hNd : Nd = E5 + 2 * K5) (hNe : Ne = E6)
    (hE55 : E55 = E5 + K5) :
    Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu =>
      Pilot.CheckP.bodyGTs h w b m3 s TW B t2 t3 t4 t5 t6 t7 cu G T (fun ok _ => ok)) = true := by
  have hm4' : (SplitG.cuW h w m2 m3 m4 m5 m6 m7).mh4 < 2^(lb * (c4 + nW)) := by
    rw [hL, ← hm4]
    exact SplitG.mhW_lt h w m4
  have hm5' : (SplitG.cuW h w m2 m3 m4 m5 m6 m7).mh5 < 2^(lb * (c5 + nW)) := by
    rw [hL, ← hm5]
    exact SplitG.mhW_lt h w m5
  have hxa' : xa = Pilot.ChainS.bodyG2 h w b (SplitG.cuW h w m2 m3 m4 m5 m6 m7) G
      (fun ok f2 => Pilot.CheckP.recB2 E2 K2 (ok && Pilot.ChainS.fitW K2 [f2]) X0 [f2]) :=
    hxa.trans (SplitG.cstU_pk h w m2 m3 m4 m5 m6 m7 hlb _ h3 h4 h5 h6 h7)
  have hxb' : xb = Pilot.ChainS.bodyG3 h w b s (SplitG.cuW h w m2 m3 m4 m5 m6 m7) G (Pilot.CheckP.fldAt E2 K2 xa)
      (fun ok f3 => Pilot.CheckP.withChk E3 ok (X3 f3)) :=
    hxb.trans (SplitG.cstU_pk h w m2 m3 m4 m5 m6 m7 hlb _ h3 h4 h5 h6 h7)
  have hxc' : xc = Pilot.ChainS.bodyG4 h w b (SplitG.cuW h w m2 m3 m4 m5 m6 m7) (Pilot.CheckP.fldAt E2 K2 xa)
      (fun ok f4 => Pilot.CheckP.recB2 E4 K4 (ok && Pilot.ChainS.fitW K4 [f4])
        (Pilot.CheckP.extW lb hs ww nW [c4] [f4]) [f4]) :=
    hxc.trans (SplitG.cstU_pk h w m2 m3 m4 m5 m6 m7 hlb _ h3 h4 h5 h6 h7)
  have hxd' : xd = Pilot.ChainS.bodyG5 h w b (SplitG.cuW h w m2 m3 m4 m5 m6 m7) G (Pilot.CheckP.fldAt E4 K4 xc)
      (fun ok f5 f4h f5h => Pilot.CheckP.recB2 E5 K5 (ok && Pilot.ChainS.fitW K5 [f4h, f5h])
        (Pilot.CheckP.extW lb hs ww nW [c5] [f5]) [f4h, f5h]) :=
    hxd.trans (SplitG.cstU_pk h w m2 m3 m4 m5 m6 m7 hlb _ h3 h4 h5 h6 h7)
  have hxe' : xe = Pilot.ChainS.bodyG67 h w b (SplitG.cuW h w m2 m3 m4 m5 m6 m7) (Pilot.CheckP.fldAt E2 K2 xa)
      (Pilot.CheckP.fldAt E5 K5 xd) (Pilot.CheckP.fldAt E55 K5 xd)
      (fun ok f6 f7 => Pilot.CheckP.withChk E6 ok (X6 f6 f7)) :=
    hxe.trans (SplitG.cstU_pk h w m2 m3 m4 m5 m6 m7 hlb _ h3 h4 h5 h6 h7)
  rw [SplitG.cstU_pk h w m2 m3 m4 m5 m6 m7 hlb _ h3 h4 h5 h6 h7]
  exact gCoreF hxa' hxb' hxc' hxd' hxe' ka kb kc kd ke kT hs0 h3w hX0 hE4 hE5 hNa hNb hNc hNd hNe hE55 hm4' hm5'
end CutSound.SplitRecCB
end
end
section
noncomputable section
namespace CutSound.SplitB69
theorem wr_eq (i : ℕ) : Pilot.Q69.wr i = Pilot.Q69.o69.getD i ⟨0, 0, 0, 0, 0⟩ := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem hG69 : Pilot.ChainH.cstU 11 29 824736 686325 547914 409504 271092 132682 (fun cu =>
      Pilot.CheckP.bodyGTs 11 29 24 686325 312000 81 29 824735 686323 547911 409500 271087 132676 cu
        (Pilot.Q69.o69.getD 1 ⟨0, 0, 0, 0, 0⟩) (Pilot.Q69.o69.getD 0 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true := by
  have hk := SplitRecCB.gSplitF Pilot.Nd69.xGL2.property Pilot.Nd69.xGL3.property Pilot.Nd69.xGL4.property
    Pilot.Nd69.xGL5.property Pilot.Nd69.xGL67.property Pilot.Nd69.kGL2 Pilot.Nd69.kGL3 Pilot.Nd69.kGL4
    Pilot.Nd69.kGL5 Pilot.Nd69.kGL67 Pilot.Nd69.kTk (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  rw [wr_eq 1, wr_eq 0] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem pos2 : (Pilot.Q69.o69.getD 2 ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true := by
  have h2 := SplitGX.okR2 Pilot.Nd69.xR1L2.property Pilot.Nd69.kR1L2 (by norm_num)
  have h3 := SplitGX.okR3 Pilot.Nd69.xR1L3.property Pilot.Nd69.kR1L3 (by norm_num)
  have h5 := SplitGX.okR5 Pilot.Nd69.xR1L5.property Pilot.Nd69.kR1L5 (by norm_num)
  have hk := SplitGX.rPos4 h2 h3 h5
  rw [wr_eq 2] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem pos3 : (Pilot.Q69.o69.getD 3 ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true := by
  have h2 := SplitGX.okR2 Pilot.Nd69.xR2L2.property Pilot.Nd69.kR2L2 (by norm_num)
  have h3 := SplitGX.okR3 Pilot.Nd69.xR2L3.property Pilot.Nd69.kR2L3 (by norm_num)
  have h5 := SplitGX.okR5 Pilot.Nd69.xR2L5.property Pilot.Nd69.kR2L5 (by norm_num)
  have hk := SplitGX.rPos4 h2 h3 h5
  rw [wr_eq 3] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem pos4 : (Pilot.Q69.o69.getD 4 ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true := by
  have h2 := SplitGX.okR2 Pilot.Nd69.xR3L2.property Pilot.Nd69.kR3L2 (by norm_num)
  have h3 := SplitGX.okR3 Pilot.Nd69.xR3L3.property Pilot.Nd69.kR3L3 (by norm_num)
  have h5 := SplitGX.okR5 Pilot.Nd69.xR3L5.property Pilot.Nd69.kR3L5 (by norm_num)
  have hk := SplitGX.rPos4 h2 h3 h5
  rw [wr_eq 4] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem xt2 : Pilot.ChainH.cstS 11 26 824736 686325 547914 409504 271092 132682 (fun cs =>
    Pilot.CheckP.bodyRt 11 26 686325 cs true (Pilot.Q69.o69.getD 2 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true :=
  (SplitRecCB.boxRt_ok 11 26 824736 686325 547914 409504 271092 132682 true
    (Pilot.Q69.o69.getD 2 ⟨0, 0, 0, 0, 0⟩)).trans pos2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem xt3 : Pilot.ChainH.cstS 11 26 824736 686325 547914 409504 271092 132682 (fun cs =>
    Pilot.CheckP.bodyRt 11 26 686325 cs false (Pilot.Q69.o69.getD 3 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true :=
  (SplitRecCB.boxRt_ok 11 26 824736 686325 547914 409504 271092 132682 false
    (Pilot.Q69.o69.getD 3 ⟨0, 0, 0, 0, 0⟩)).trans pos3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem xt4 : Pilot.ChainH.cstS 11 26 824736 686325 547914 409504 271092 132682 (fun cs =>
    Pilot.CheckP.bodyRt 11 26 686325 cs true (Pilot.Q69.o69.getD 4 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true :=
  (SplitRecCB.boxRt_ok 11 26 824736 686325 547914 409504 271092 132682 true
    (Pilot.Q69.o69.getD 4 ⟨0, 0, 0, 0, 0⟩)).trans pos4
end CutSound.SplitB69
end
end
section
noncomputable section
namespace CutSound.SplitRecC2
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
theorem bodyR3_L3r {α : Type} {m3t : ℕ} (hm : (m3t == 0) = false) (tau h w m2 m3 m4 m5 m6 m7 : ℕ) (sAm : Bool)
    (x : Pilot.Check95.WR) (y : ℕ) (k : Bool → ℕ → α) :
    Pilot.ChainS.bodyR3 tau h w m3t (Pilot.ChainS.cstL3r h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) sAm x y k =
      Pilot.ChainS.bodyR3 tau h w m3t (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) sAm x y k := by
  simp only [Pilot.ChainS.bodyR3, Pilot.ChainS.chainR3x, hm, cond_false, Pilot.ChainS.chainR3t,
    Pilot.ChainS.cstL3r, Pilot.ChainH.cstS, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyR4_L45 {α : Type} (tau h w m2 m3 m4 m5 m6 m7 : ℕ) (y : ℕ) (k : ℕ → α) :
    Pilot.ChainS.bodyR4 tau h w (Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) y k =
      Pilot.ChainS.bodyR4 tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) y k := by
  simp only [Pilot.ChainS.bodyR4, Pilot.ChainS.chainV24, Pilot.ChainS.chainR4, Pilot.ChainS.cstL45,
    Pilot.ChainH.cstS, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyR5_L45 {α : Type} (tau h w m2 m3 m4 m5 m6 m7 : ℕ) (sA : Bool) (x : Pilot.Check95.WR) (y : ℕ)
    (k : Bool → ℕ → ℕ → ℕ → α) :
    Pilot.ChainS.bodyR5 tau h w (Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) sA x y k =
      Pilot.ChainS.bodyR5 tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) sA x y k := by
  simp only [Pilot.ChainS.bodyR5, Pilot.ChainS.cstL45, Pilot.ChainH.cstS, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem bodyR67_L67 {α : Type} (tau h w m2 m3 m4 m5 m6 m7 : ℕ) (sA : Bool) (y a c : ℕ) (k : ℕ → ℕ → α) :
    Pilot.ChainS.bodyR67 tau h w (Pilot.ChainS.cstL67 h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) sA y a c k =
      Pilot.ChainS.bodyR67 tau h w (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) sA y a c k := by
  simp only [Pilot.ChainS.bodyR67, Pilot.ChainS.chainV24, Pilot.ChainS.chainR67, Pilot.ChainS.cstL67,
    Pilot.ChainH.cstS, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem bodyR4_cps {α : Type} (tau h w : ℕ) (cs : Pilot.ChainH.CS) (y : ℕ) (k : ℕ → α) :
    Pilot.ChainS.bodyR4 tau h w cs y k = k (Pilot.ChainS.bodyR4 tau h w cs y (fun a => a)) := by
  simp only [Pilot.ChainS.bodyR4, Pilot.ChainS.chainV24, Pilot.ChainS.chainR4, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem bodyR67_cps {α : Type} (tau h w : ℕ) (cs : Pilot.ChainH.CS) (sA : Bool) (y a c : ℕ) (k : ℕ → ℕ → α) :
    Pilot.ChainS.bodyR67 tau h w cs sA y a c k =
      k (Pilot.ChainS.bodyR67 tau h w cs sA y a c (fun u _ => u)) (Pilot.ChainS.bodyR67 tau h w cs sA y a c (fun _ u => u)) := by
  simp only [Pilot.ChainS.bodyR67, Pilot.ChainS.chainV24, Pilot.ChainS.chainR67, ChainUW.natStrict_eq]
def obRt (h w m2 m3 m4 m5 m6 m7 : ℕ) (neg sAm sA : Bool) (x : Pilot.Check95.WR) : List ℕ :=
  Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs =>
    Pilot.CheckP.bodyRt h w m3 cs neg x (fun _ F => Pilot.CheckP.fixR cs sAm sA F))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem rt_out {m3 : ℕ} (hm : (m3 == 0) = false) (h w : ℕ) (cs : Pilot.ChainH.CS) (neg sAm sA : Bool)
    (x : Pilot.Check95.WR) :
    Pilot.CheckP.bodyRt h w m3 cs neg x (fun _ F => Pilot.CheckP.fixR cs sAm sA F) =
      [Pilot.ChainS.bodyR2 0 h w cs neg x (fun _ a => a),
       Pilot.ChainS.bodyR3 0 h w m3 cs sAm x (Pilot.ChainS.bodyR2 0 h w cs neg x (fun _ a => a)) (fun _ a => a),
       Pilot.ChainS.bodyR4 0 h w cs (Pilot.ChainS.bodyR2 0 h w cs neg x (fun _ a => a)) (fun a => a),
       Pilot.ChainS.bodyR5 0 h w cs sA x
         (Pilot.ChainS.bodyR4 0 h w cs (Pilot.ChainS.bodyR2 0 h w cs neg x (fun _ a => a)) (fun a => a))
         (fun _ a _ _ => a),
       Pilot.ChainS.bodyR67 0 h w cs sA (Pilot.ChainS.bodyR2 0 h w cs neg x (fun _ a => a))
         (Pilot.ChainS.bodyR5 0 h w cs sA x
           (Pilot.ChainS.bodyR4 0 h w cs (Pilot.ChainS.bodyR2 0 h w cs neg x (fun _ a => a)) (fun a => a))
           (fun _ _ a _ => a))
         (Pilot.ChainS.bodyR5 0 h w cs sA x
           (Pilot.ChainS.bodyR4 0 h w cs (Pilot.ChainS.bodyR2 0 h w cs neg x (fun _ a => a)) (fun a => a))
           (fun _ _ _ a => a)) (fun u _ => u),
       Pilot.ChainS.bodyR67 0 h w cs sA (Pilot.ChainS.bodyR2 0 h w cs neg x (fun _ a => a))
         (Pilot.ChainS.bodyR5 0 h w cs sA x
           (Pilot.ChainS.bodyR4 0 h w cs (Pilot.ChainS.bodyR2 0 h w cs neg x (fun _ a => a)) (fun a => a))
           (fun _ _ a _ => a))
         (Pilot.ChainS.bodyR5 0 h w cs sA x
           (Pilot.ChainS.bodyR4 0 h w cs (Pilot.ChainS.bodyR2 0 h w cs neg x (fun _ a => a)) (fun a => a))
           (fun _ _ _ a => a)) (fun _ u => u)] := by
  simp only [Pilot.CheckP.bodyRt, Pilot.ChainPX.chainRt, Pilot.CheckP.fixR, Pilot.ChainS.bodyR2,
    Pilot.ChainS.chainR2, Pilot.ChainS.bodyR3, Pilot.ChainS.chainR3x, hm, cond_false, Pilot.ChainS.chainR3t,
    Pilot.ChainS.bodyR4, Pilot.ChainS.chainV24, Pilot.ChainS.chainR4, Pilot.ChainS.bodyR5, Pilot.ChainS.bodyR67,
    Pilot.ChainS.chainR67, Pilot.ChainS.flipR, SplitRecCB.foldC0, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem recRF {v2 vx v3 v4 v5 v67 N2 Nx N3 N4 N5 N67 E2 K2 X0 Ex E3 E4 K4 E5 K5 E55 E67
    h w m2 m3 m4 m5 m6 m7 lb hs ww nW : ℕ} {Cx C3 C4 C5 C67 CS6 : List ℕ} {neg sAm sA : Bool}
    {x : Pilot.Check95.WR}
    (h2 : v2 = Pilot.ChainS.cstL2 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyR2 0 h w cs neg x
      (fun ok f2 => Pilot.CheckP.recB2 E2 K2 (ok && Pilot.ChainS.fitW K2 [f2]) X0 [f2])))
    (hx : vx = Pilot.CheckP.withChk Ex true (Pilot.CheckP.extW lb hs ww nW Cx [Pilot.CheckP.fldAt E2 K2 v2]))
    (h3 : v3 = Pilot.ChainS.cstL3r h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyR3 0 h w m3 cs sAm x
      (Pilot.CheckP.fldAt E2 K2 v2) (fun ok f3 => Pilot.CheckP.withChk E3 ok (Pilot.CheckP.extW lb hs ww nW C3 [f3]))))
    (h4 : v4 = Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyR4 0 h w cs
      (Pilot.CheckP.fldAt E2 K2 v2) (fun f4 => Pilot.CheckP.recB2 E4 K4 (true && Pilot.ChainS.fitW K4 [f4])
        (Pilot.CheckP.extW lb hs ww nW C4 [f4]) [f4])))
    (h5 : v5 = Pilot.ChainS.cstL45 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyR5 0 h w cs sA x
      (Pilot.CheckP.fldAt E4 K4 v4) (fun ok f5 v4l f5h => Pilot.CheckP.recB2 E5 K5
        (ok && Pilot.ChainS.fitW K5 [v4l, f5h]) (Pilot.CheckP.extW lb hs ww nW C5 [f5]) [v4l, f5h])))
    (h67 : v67 = Pilot.ChainS.cstL67 h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.ChainS.bodyR67 0 h w cs sA
      (Pilot.CheckP.fldAt E2 K2 v2) (Pilot.CheckP.fldAt E5 K5 v5) (Pilot.CheckP.fldAt E55 K5 v5)
      (fun f6 f7 => Pilot.CheckP.withChk E67 true (Pilot.CheckP.extW lb hs ww nW C67 [f6, f7]))))
    (k2 : Pilot.CheckP.ckTop N2 v2 = true) (kx : Pilot.CheckP.ckTop Nx vx = true)
    (k3 : Pilot.CheckP.ckTop N3 v3 = true) (k4 : Pilot.CheckP.ckTop N4 v4 = true)
    (k5 : Pilot.CheckP.ckTop N5 v5 = true) (k67 : Pilot.CheckP.ckTop N67 v67 = true)
    (hm : (m3 == 0) = false) (n2 : N2 = E2 + K2) (x0 : X0 < 2^E2) (nx : Nx = Ex) (n3 : N3 = E3)
    (n4 : N4 = E4 + K4) (n5 : N5 = E5 + 2 * K5) (e55 : E55 = E5 + K5) (n67 : N67 = E67) (h3w : 3 * ww ≤ 128)
    (hEx : (lb * nW + 256 * hs) * 1 ≤ Ex) (hE3 : (lb * nW + 256 * hs) * 1 ≤ E3)
    (hE4 : (lb * nW + 256 * hs) * 1 ≤ E4) (hE5 : (lb * nW + 256 * hs) * 1 ≤ E5)
    (hE67 : (lb * nW + 256 * hs) * 2 ≤ E67)
    (hCx : Cx = [CS6.getD 0 0]) (hC3 : C3 = [CS6.getD 1 0]) (hC4 : C4 = [CS6.getD 2 0]) (hC5 : C5 = [CS6.getD 3 0])
    (hC67 : C67 = [CS6.getD 4 0, CS6.getD 5 0])
    (htop : ∀ i < 6, (obRt h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD i 0 < 2^(lb * (CS6.getD i 0 + nW))) :
    (∃ C, Cx.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 vx =
      NdRecG.recC lb hs ww nW C (Cx.getD 0 0) ((obRt h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD 0 0)) ∧
    (∃ C, C3.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 v3 =
      NdRecG.recC lb hs ww nW C (C3.getD 0 0) ((obRt h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD 1 0)) ∧
    (∃ C, C4.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 (Pilot.CheckP.fldAt 0 E4 v4) =
      NdRecG.recC lb hs ww nW C (C4.getD 0 0) ((obRt h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD 2 0)) ∧
    (∃ C, C5.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 (Pilot.CheckP.fldAt 0 E5 v5) =
      NdRecG.recC lb hs ww nW C (C5.getD 0 0) ((obRt h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD 3 0)) ∧
    (∃ C, C67.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 v67 =
      NdRecG.recC lb hs ww nW C (C67.getD 0 0) ((obRt h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD 4 0)) ∧
    (∃ C, C67.getD 1 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 1 v67 =
      NdRecG.recC lb hs ww nW C (C67.getD 1 0) ((obRt h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD 5 0)) := by
  subst hCx hC3 hC4 hC5 hC67
  have hOB : obRt h w m2 m3 m4 m5 m6 m7 neg sAm sA x = _ :=
    (NdRecG.cstS_cps h w m2 m3 m4 m5 m6 m7 (fun cs => Pilot.CheckP.bodyRt h w m3 cs neg x
      (fun _ F => Pilot.CheckP.fixR cs sAm sA F))).trans (rt_out hm h w _ neg sAm sA x)
  have e2 := ((h2.trans (SplitG.cstL2_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyR2_L2 0 h w m2 m3 m4 m5 m6 m7 neg x _)).trans (SplitGX.bodyR2_cps 0 h w _ neg x _)
  have ok2 := SplitG.ok_of_recB2 k2 e2 (by rw [n2, List.length_singleton, Nat.one_mul])
  have hY2 := SplitG.fitW_lt (ChainCXS.band_split ok2).2 _ (List.mem_singleton_self _)
  have r2 : Pilot.CheckP.fldAt E2 K2 v2 = Pilot.ChainS.bodyR2 0 h w
      (Pilot.ChainH.cstS h w m2 m3 m4 m5 m6 m7 (fun cs => cs)) neg x (fun _ a => a) := by
    rw [e2, ok2]
    exact SplitG.fldAt_recB2 x0 hY2
  rw [r2] at hx h3 h4 h67
  have fx := NdRecG.fieldsC (fun i => (obRt h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD i 0) hx
    (by rw [← nx]; exact kx) hEx h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exact htop 0 (by norm_num))
  have e3 := ((h3.trans (SplitG.cstL3r_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyR3_L3r hm 0 h w m2 m3 m4 m5 m6 m7 sAm x _ _)).trans (SplitGX.bodyR3_cps 0 h w m3 _ sAm x _ _)
  have f3 := NdRecG.fieldsC (fun i => (obRt h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD (i + 1) 0) e3
    (by rw [← n3]; exact k3) hE3 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exact htop 1 (by norm_num))
  have e4 := ((h4.trans (SplitG.cstL45_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyR4_L45 0 h w m2 m3 m4 m5 m6 m7 _ _)).trans (bodyR4_cps 0 h w _ _ _)
  obtain ⟨rb4, f4⟩ := SplitRec.fieldsB (fun i => (obRt h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD (i + 2) 0) e4 k4
    (by rw [n4, List.length_singleton, Nat.one_mul]) hE4 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exact htop 2 (by norm_num))
  have r4 := rb4 0 (by norm_num : 0 < 1)
  rw [Nat.zero_mul, Nat.add_zero, SplitRec.gd0] at r4
  rw [r4] at h5
  have e5 := ((h5.trans (SplitG.cstL45_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyR5_L45 0 h w m2 m3 m4 m5 m6 m7 sA x _ _)).trans (SplitGX.bodyR5_cps 0 h w _ sA x _ _)
  obtain ⟨rb5, f5⟩ := SplitRec.fieldsB (fun i => (obRt h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD (i + 3) 0) e5 k5
    (n5.trans rfl) hE5 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exact htop 3 (by norm_num))
  have r50 := rb5 0 (by norm_num : 0 < 2)
  have r51 := rb5 1 (by norm_num : 1 < 2)
  rw [Nat.zero_mul, Nat.add_zero, SplitRec.gd0] at r50
  rw [Nat.one_mul, ← e55, SplitRec.gd1] at r51
  rw [r50, r51] at h67
  have e67 := ((h67.trans (SplitG.cstL67_cps h w m2 m3 m4 m5 m6 m7 _)).trans
    (bodyR67_L67 0 h w m2 m3 m4 m5 m6 m7 sA _ _ _ _)).trans (bodyR67_cps 0 h w _ sA _ _ _ _)
  have f67 := NdRecG.fieldsC (fun i => (obRt h w m2 m3 m4 m5 m6 m7 neg sAm sA x).getD (i + 4) 0) e67
    (by rw [← n67]; exact k67) hE67 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exacts [htop 4 (by norm_num), htop 5 (by norm_num)])
  exact ⟨fx 0 (by norm_num), f3 0 (by norm_num), f4 0 (by norm_num), f5 0 (by norm_num), f67 0 (by norm_num),
    f67 1 (by norm_num)⟩
def obGs (h w b m3 s TW B t2 t3 t4 t5 t6 t7 m2 m4 m5 m6 m7 : ℕ) (G T : Pilot.Check95.WR) : List ℕ :=
  Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu =>
    Pilot.CheckP.bodyGTs h w b m3 s TW B t2 t3 t4 t5 t6 t7 cu G T (fun _ F => F))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem gs_out {s : ℕ} (hs : (s == 0) = false) (h w b m3 TW B t2 t3 t4 t5 t6 t7 : ℕ) (cu : Pilot.ChainH.CU)
    (G T : Pilot.Check95.WR) :
    Pilot.CheckP.bodyGTs h w b m3 s TW B t2 t3 t4 t5 t6 t7 cu G T (fun _ F => F) =
      [SplitGX.g2F h w b cu G,
       Pilot.ChainS.bodyG3 h w b s cu G (SplitGX.g2F h w b cu G) (fun _ a => a),
       Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a),
       Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
         (fun _ a _ _ => a),
       Pilot.ChainS.bodyG67 h w b cu (SplitGX.g2F h w b cu G)
         (Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
           (fun _ _ a _ => a))
         (Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
           (fun _ _ _ a => a)) (fun _ u _ => u),
       Pilot.ChainS.bodyG67 h w b cu (SplitGX.g2F h w b cu G)
         (Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
           (fun _ _ a _ => a))
         (Pilot.ChainS.bodyG5 h w b cu G (Pilot.ChainS.bodyG4 h w b cu (SplitGX.g2F h w b cu G) (fun _ a => a))
           (fun _ _ _ a => a)) (fun _ _ u => u)] := by
  rw [SplitRecCB.bodyGTs_out]
  simp only [SplitGX.g2F, Pilot.ChainS.bodyG2, Pilot.ChainS.chainG2, Pilot.ChainS.bodyG3, Pilot.ChainS.chainG3x, hs,
    cond_false, Pilot.ChainS.chainG3s, Pilot.ChainS.bodyG4, Pilot.ChainS.chainG4, Pilot.ChainS.bodyG5,
    Pilot.ChainS.chainG5, Pilot.ChainS.bodyG67, Pilot.ChainS.chainG67, Pilot.ChainPX.chainGs, ChainUW.natStrict_eq]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem recGF {xa xx xb xc xd xe Na Nx Nb Nc Nd Ne E2 K2 X0 Ex E3 E4 K4 E5 K5 E55 E6 h w b s TW B t2 t3 t4 t5 t6 t7
    m2 m3 m4 m5 m6 m7 lb hs ww nW : ℕ} {Cx C3 C4 C5 C67 CS6 : List ℕ} {G T : Pilot.Check95.WR}
    (hxa : xa = Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => Pilot.ChainS.bodyG2 h w b cu G
      (fun ok f2 => Pilot.CheckP.recB2 E2 K2 (ok && Pilot.ChainS.fitW K2 [f2]) X0 [f2])))
    (hxx : xx = Pilot.CheckP.withChk Ex true (Pilot.CheckP.extW lb hs ww nW Cx [Pilot.CheckP.fldAt E2 K2 xa]))
    (hxb : xb = Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => Pilot.ChainS.bodyG3 h w b s cu G
      (Pilot.CheckP.fldAt E2 K2 xa) (fun ok f3 => Pilot.CheckP.withChk E3 ok (Pilot.CheckP.extW lb hs ww nW C3 [f3]))))
    (hxc : xc = Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => Pilot.ChainS.bodyG4 h w b cu
      (Pilot.CheckP.fldAt E2 K2 xa) (fun ok f4 => Pilot.CheckP.recB2 E4 K4 (ok && Pilot.ChainS.fitW K4 [f4])
        (Pilot.CheckP.extW lb hs ww nW C4 [f4]) [f4])))
    (hxd : xd = Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => Pilot.ChainS.bodyG5 h w b cu G
      (Pilot.CheckP.fldAt E4 K4 xc) (fun ok f5 f4h f5h => Pilot.CheckP.recB2 E5 K5
        (ok && Pilot.ChainS.fitW K5 [f4h, f5h]) (Pilot.CheckP.extW lb hs ww nW C5 [f5]) [f4h, f5h])))
    (hxe : xe = Pilot.ChainH.cstU h w m2 m3 m4 m5 m6 m7 (fun cu => Pilot.ChainS.bodyG67 h w b cu
      (Pilot.CheckP.fldAt E2 K2 xa) (Pilot.CheckP.fldAt E5 K5 xd) (Pilot.CheckP.fldAt E55 K5 xd)
      (fun ok f6 f7 => Pilot.CheckP.withChk E6 ok (Pilot.CheckP.extW lb hs ww nW C67 [f6, f7]))))
    (ka : Pilot.CheckP.ckTop Na xa = true) (kx : Pilot.CheckP.ckTop Nx xx = true)
    (kb : Pilot.CheckP.ckTop Nb xb = true) (kc : Pilot.CheckP.ckTop Nc xc = true)
    (kd : Pilot.CheckP.ckTop Nd xd = true) (ke : Pilot.CheckP.ckTop Ne xe = true)
    (hlb : 2 ≤ 2 * h * w) (h3 : m3 ≤ m2) (h4 : m4 ≤ m2) (h5 : m5 ≤ m2) (h6 : m6 ≤ m2) (h7 : m7 ≤ m2)
    (hs0 : (s == 0) = false) (hNa : Na = E2 + K2) (hX0 : X0 < 2^E2) (hNx : Nx = Ex) (hNb : Nb = E3)
    (hNc : Nc = E4 + K4) (hNd : Nd = E5 + 2 * K5) (hE55 : E55 = E5 + K5) (hNe : Ne = E6) (h3w : 3 * ww ≤ 128)
    (hEx : (lb * nW + 256 * hs) * 1 ≤ Ex) (hE3 : (lb * nW + 256 * hs) * 1 ≤ E3)
    (hE4 : (lb * nW + 256 * hs) * 1 ≤ E4) (hE5 : (lb * nW + 256 * hs) * 1 ≤ E5)
    (hE6 : (lb * nW + 256 * hs) * 2 ≤ E6)
    (hCx : Cx = [CS6.getD 0 0]) (hC3 : C3 = [CS6.getD 1 0]) (hC4 : C4 = [CS6.getD 2 0]) (hC5 : C5 = [CS6.getD 3 0])
    (hC67 : C67 = [CS6.getD 4 0, CS6.getD 5 0])
    (htop : ∀ i < 6, (obGs h w b m3 s TW B t2 t3 t4 t5 t6 t7 m2 m4 m5 m6 m7 G T).getD i 0 <
      2^(lb * (CS6.getD i 0 + nW))) :
    (∃ C, Cx.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 xx =
      NdRecG.recC lb hs ww nW C (Cx.getD 0 0) ((obGs h w b m3 s TW B t2 t3 t4 t5 t6 t7 m2 m4 m5 m6 m7 G T).getD 0 0)) ∧
    (∃ C, C3.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 xb =
      NdRecG.recC lb hs ww nW C (C3.getD 0 0) ((obGs h w b m3 s TW B t2 t3 t4 t5 t6 t7 m2 m4 m5 m6 m7 G T).getD 1 0)) ∧
    (∃ C, C4.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 (Pilot.CheckP.fldAt 0 E4 xc) =
      NdRecG.recC lb hs ww nW C (C4.getD 0 0) ((obGs h w b m3 s TW B t2 t3 t4 t5 t6 t7 m2 m4 m5 m6 m7 G T).getD 2 0)) ∧
    (∃ C, C5.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 (Pilot.CheckP.fldAt 0 E5 xd) =
      NdRecG.recC lb hs ww nW C (C5.getD 0 0) ((obGs h w b m3 s TW B t2 t3 t4 t5 t6 t7 m2 m4 m5 m6 m7 G T).getD 3 0)) ∧
    (∃ C, C67.getD 0 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 0 xe =
      NdRecG.recC lb hs ww nW C (C67.getD 0 0) ((obGs h w b m3 s TW B t2 t3 t4 t5 t6 t7 m2 m4 m5 m6 m7 G T).getD 4 0)) ∧
    (∃ C, C67.getD 1 0 ≤ C ∧ Pilot.NodesU.fld (lb * nW + 256 * hs) 1 xe =
      NdRecG.recC lb hs ww nW C (C67.getD 1 0) ((obGs h w b m3 s TW B t2 t3 t4 t5 t6 t7 m2 m4 m5 m6 m7 G T).getD 5 0)) := by
  subst hCx hC3 hC4 hC5 hC67
  have hOB : obGs h w b m3 s TW B t2 t3 t4 t5 t6 t7 m2 m4 m5 m6 m7 G T = _ :=
    (SplitG.cstU_pk h w m2 m3 m4 m5 m6 m7 hlb (fun cu => Pilot.CheckP.bodyGTs h w b m3 s TW B t2 t3 t4 t5 t6 t7 cu
      G T (fun _ F => F)) h3 h4 h5 h6 h7).trans (gs_out hs0 h w b m3 TW B t2 t3 t4 t5 t6 t7 _ G T)
  have ea := (hxa.trans (SplitG.cstU_pk h w m2 m3 m4 m5 m6 m7 hlb _ h3 h4 h5 h6 h7)).trans
    (SplitGX.bodyG2_cps h w b _ G _)
  have ok2 := SplitG.ok_of_recB2 ka ea (by rw [hNa, List.length_singleton, Nat.one_mul])
  have hY2 := SplitG.fitW_lt (ChainCXS.band_split ok2).2 _ (List.mem_singleton_self _)
  have r2 : Pilot.CheckP.fldAt E2 K2 xa = SplitGX.g2F h w b (SplitG.cuW h w m2 m3 m4 m5 m6 m7) G := by
    rw [ea, ok2]
    exact SplitG.fldAt_recB2 hX0 hY2
  rw [r2] at hxx hxb hxc hxe
  have fx := NdRecG.fieldsC (fun i => (obGs h w b m3 s TW B t2 t3 t4 t5 t6 t7 m2 m4 m5 m6 m7 G T).getD i 0) hxx
    (by rw [← hNx]; exact kx) hEx h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exact htop 0 (by norm_num))
  have eb := (hxb.trans (SplitG.cstU_pk h w m2 m3 m4 m5 m6 m7 hlb _ h3 h4 h5 h6 h7)).trans
    (SplitRecCB.bodyG3s_cps hs0 h w b _ G _ _)
  have f3 := NdRecG.fieldsC (fun i => (obGs h w b m3 s TW B t2 t3 t4 t5 t6 t7 m2 m4 m5 m6 m7 G T).getD (i + 1) 0) eb
    (by rw [← hNb]; exact kb) hE3 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exact htop 1 (by norm_num))
  have ec := (hxc.trans (SplitG.cstU_pk h w m2 m3 m4 m5 m6 m7 hlb _ h3 h4 h5 h6 h7)).trans
    (SplitRecCB.bodyG4_cps h w b _ _ _)
  obtain ⟨rb4, f4⟩ := SplitRec.fieldsB
    (fun i => (obGs h w b m3 s TW B t2 t3 t4 t5 t6 t7 m2 m4 m5 m6 m7 G T).getD (i + 2) 0) ec kc
    (by rw [hNc, List.length_singleton, Nat.one_mul]) hE4 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exact htop 2 (by norm_num))
  have r4 := rb4 0 (by norm_num : 0 < 1)
  rw [Nat.zero_mul, Nat.add_zero, SplitRec.gd0] at r4
  rw [r4] at hxd
  have ed := (hxd.trans (SplitG.cstU_pk h w m2 m3 m4 m5 m6 m7 hlb _ h3 h4 h5 h6 h7)).trans
    (SplitRecCB.bodyG5_cps h w b _ G _ _)
  obtain ⟨rb5, f5⟩ := SplitRec.fieldsB
    (fun i => (obGs h w b m3 s TW B t2 t3 t4 t5 t6 t7 m2 m4 m5 m6 m7 G T).getD (i + 3) 0) ed kd
    (hNd.trans rfl) hE5 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exact htop 3 (by norm_num))
  have r50 := rb5 0 (by norm_num : 0 < 2)
  have r51 := rb5 1 (by norm_num : 1 < 2)
  rw [Nat.zero_mul, Nat.add_zero, SplitRec.gd0] at r50
  rw [Nat.one_mul, ← hE55, SplitRec.gd1] at r51
  rw [r50, r51] at hxe
  have ee := (hxe.trans (SplitG.cstU_pk h w m2 m3 m4 m5 m6 m7 hlb _ h3 h4 h5 h6 h7)).trans
    (SplitGX.bodyG67_cps h w b _ _ _ _ _)
  have f67 := NdRecG.fieldsC (fun i => (obGs h w b m3 s TW B t2 t3 t4 t5 t6 t7 m2 m4 m5 m6 m7 G T).getD (i + 4) 0) ee
    (by rw [← hNe]; exact ke) hE6 h3w rfl rfl
    (fun i hi => by
      rw [hOB]
      interval_cases i <;> rfl)
    (fun i hi => by
      interval_cases i
      exacts [htop 4 (by norm_num), htop 5 (by norm_num)])
  exact ⟨fx 0 (by norm_num), f3 0 (by norm_num), f4 0 (by norm_num), f5 0 (by norm_num), f67 0 (by norm_num),
    f67 1 (by norm_num)⟩
end CutSound.SplitRecC2
end
end
section
noncomputable section
namespace CutSound.SplitRec69
theorem tJ : Pilot.Check95.p69.t.J = 4 := by decide
theorem enW : Pilot.Nd69.pP.nW = 84742 := rfl
theorem ehs : Pilot.Check95.p69.hs = 11 := rfl
theorem ob0 : (Pilot.Check95.p69.outs Pilot.Q69.o69).getD 0 [] = (Pilot.Q69.wr 1).A ::
    SplitRecC2.obGs 11 29 24 686325 312000 81 29 824735 686323 547911 409500 271087 132676 824736 547914 409504
      271092 132682 (Pilot.Q69.wr 1) (Pilot.Q69.wr 0) := rfl
theorem ob1 : (Pilot.Check95.p69.outs Pilot.Q69.o69).getD 1 [] = (Pilot.Q69.wr 4).A ::
    SplitRecC2.obRt 11 26 824736 686325 547914 409504 271092 132682 true false false (Pilot.Q69.wr 4) := rfl
theorem ob2 : (Pilot.Check95.p69.outs Pilot.Q69.o69).getD 2 [] = (Pilot.Q69.wr 2).A ::
    SplitRecC2.obRt 11 26 824736 686325 547914 409504 271092 132682 true false true (Pilot.Q69.wr 2) := rfl
theorem ob3 : (Pilot.Check95.p69.outs Pilot.Q69.o69).getD 3 [] = (Pilot.Q69.wr 3).A ::
    SplitRecC2.obRt 11 26 824736 686325 547914 409504 271092 132682 false false false (Pilot.Q69.wr 3) := rfl
theorem gx (i : ℕ) : Pilot.Nd69.XsP.getD i 0 = [Pilot.Nd69.xGrL2x.val, Pilot.Nd69.xGrL3.val, Pilot.Nd69.xGrL4.val,
    Pilot.Nd69.xGrL5.val, Pilot.Nd69.xGrL67.val, Pilot.Nd69.xR1L2x.val, Pilot.Nd69.xR1L3.val, Pilot.Nd69.xR1L4v.val,
    Pilot.Nd69.xR1L5v.val, Pilot.Nd69.xR1L67.val, Pilot.Nd69.xR2L2x.val, Pilot.Nd69.xR2L3.val, Pilot.Nd69.xR2L4v.val,
    Pilot.Nd69.xR2L5v.val, Pilot.Nd69.xR2L67.val, Pilot.Nd69.xR3L2x.val, Pilot.Nd69.xR3L3.val, Pilot.Nd69.xR3L4v.val,
    Pilot.Nd69.xR3L5v.val, Pilot.Nd69.xR3L67.val].getD i 0 := rfl
theorem hK (k j a b : ℕ) {v : ℕ} (hs : (Pilot.Nd69.pP.src.getD (k - 2) []).getD j (0, 0) = (a, b))
    (hx : Pilot.Nd69.XsP.getD a 0 = v) :
    Pilot.NodesPK.recK Pilot.Nd69.pP Pilot.Nd69.XsP k j = Pilot.NodesU.fld (572 * 84742 + 256 * 11) b v := by
  unfold Pilot.NodesPK.recK
  rw [hs]
  show Pilot.NodesU.fld Pilot.Nd69.pP.E1 b (Pilot.Nd69.XsP.getD a 0) = _
  rw [hx, show Pilot.Nd69.pP.E1 = 572 * 84742 + 256 * 11 from rfl]
theorem top69 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 69 Pilot.Check95.p69 Pilot.LinT.t69 Pilot.Nd69.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p69 (Pilot.Check95.p69.outs Pilot.Q69.o69) d) {j L : ℕ} (hj : j < 4)
    (hL : Pilot.Check95.p69.lb.getD j 0 = L) (i : ℕ) (hi : i < 6) :
    NdG.Xo Pilot.Check95.p69 Pilot.Q69.o69 j (i + 2) < 2 ^ (L * (Pilot.Nd69.pP.cs.getD i 0 + 84742)) := by
  have hj' : j < Pilot.LinT.t69.J := by
    rw [← C.ht, tJ]
    exact hj
  have h := NdG.topK C hl hj' (i + 2) (by omega) (by omega)
  rw [hL, enW, Nat.add_sub_cancel] at h
  exact h
theorem rp {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 69 Pilot.Check95.p69 Pilot.LinT.t69 Pilot.Nd69.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p69 (Pilot.Check95.p69.outs Pilot.Q69.o69) d) {k j i v c X : ℕ}
    (hj1 : 1 ≤ j) (hj4 : j < 4) (hk2 : 2 ≤ k) (hk7 : k ≤ 7)
    (hf : ∃ Cc, c ≤ Cc ∧ Pilot.NodesU.fld (572 * 84742 + 256 * 11) i v = NdRecG.recC 572 11 26 84742 Cc c X)
    (hc : c = Pilot.Nd69.pP.cs.getD (k - 2) 0) (hX : X = NdG.Xo Pilot.Check95.p69 Pilot.Q69.o69 j k)
    (hrec : Pilot.NodesPK.recK Pilot.Nd69.pP Pilot.Nd69.XsP k j = Pilot.NodesU.fld (572 * 84742 + 256 * 11) i v) :
    NdG.RecP Pilot.Check95.p69 Pilot.Q69.o69 Pilot.Nd69.pP Pilot.Nd69.XsP k j := by
  have hj' : j < Pilot.LinT.t69.J := by
    rw [← C.ht, tJ]
    exact hj4
  have hlb : Pilot.Check95.p69.lb.getD j 0 = 572 := by
    interval_cases j <;> rfl
  have hw : Pilot.Check95.p69.w.getD j 0 = 26 := by
    interval_cases j <;> rfl
  have hlay : Pilot.Nd69.pP.lay.getD j (0, 0) = (Pilot.Check95.p69.hs * 26, 26) := by
    rw [ehs]
    interval_cases j <;> rfl
  refine NdG.recP_of C hl (L := 572) (w := 26) (CS := List.replicate (i + 1) c)
    (jt := List.replicate (i + 1) j) (kt := List.replicate (i + 1) k) (i := i) (v := v) hj' hk2 hk7 hlb hw hlay
    rfl ?_ (SplitRec.getD_rep j i) (SplitRec.getD_rep k i) (by rw [SplitRec.getD_rep]; exact hc) ?_
  · rw [SplitRec.getD_rep, SplitRec.getD_rep, SplitRec.getD_rep, enW, ehs, ← hX]
    exact hf
  · rw [enW, ehs]
    exact hrec
theorem rpG {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 69 Pilot.Check95.p69 Pilot.LinT.t69 Pilot.Nd69.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p69 (Pilot.Check95.p69.outs Pilot.Q69.o69) d) {k i v c X : ℕ}
    (hk2 : 2 ≤ k) (hk7 : k ≤ 7)
    (hf : ∃ Cc, c ≤ Cc ∧ Pilot.NodesU.fld (638 * 84742 + 256 * 11) i v = NdRecG.recC 638 11 29 84742 Cc c X)
    (hc : c = Pilot.Nd69.pP.cs.getD (k - 2) 0) (hX : X = NdG.Xo Pilot.Check95.p69 Pilot.Q69.o69 0 k)
    (hrec : Pilot.NodesPK.recK Pilot.Nd69.pP Pilot.Nd69.XsP k 0 =
      Pilot.NodesPK.reG 638 572 11 29 84742 17 (Pilot.NodesU.fld (638 * 84742 + 256 * 11) i v)) :
    NdG.RecP Pilot.Check95.p69 Pilot.Q69.o69 Pilot.Nd69.pP Pilot.Nd69.XsP k 0 := by
  refine NdG.recP_G C hl (L1 := 638) (L2 := 572) (wG := 29) (dd := 17) (CS := List.replicate (i + 1) c)
    (jt := List.replicate (i + 1) 0) (kt := List.replicate (i + 1) k) (i := i) (v := v) hk2 hk7 rfl rfl rfl rfl
    (by rw [ehs]; norm_num) (by norm_num) (by rw [enW]; norm_num) ?_ (SplitRec.getD_rep 0 i)
    (SplitRec.getD_rep k i) (by rw [SplitRec.getD_rep]; exact hc) ?_
  · rw [SplitRec.getD_rep, SplitRec.getD_rep, SplitRec.getD_rep, enW, ehs, ← hX]
    exact hf
  · rw [enW, ehs]
    exact hrec
theorem regLt {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 69 Pilot.Check95.p69 Pilot.LinT.t69 Pilot.Nd69.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p69 (Pilot.Check95.p69.outs Pilot.Q69.o69) d) {i Cc X : ℕ} (hi : i < 6)
    (hcC : Pilot.Nd69.pP.cs.getD i 0 ≤ Cc) (hX : X = NdG.Xo Pilot.Check95.p69 Pilot.Q69.o69 0 (i + 2)) :
    Pilot.NodesPK.reG 638 572 11 29 84742 17 (NdRecG.recC 638 11 29 84742 Cc (Pilot.Nd69.pP.cs.getD i 0) X) <
      2 ^ (572 * 84742 + 256 * 11) := by
  have h := NdG.reG_lt C hl (k := i + 2) (Cc := Cc) (L1 := 638) (L2 := 572) (wG := 29) (dd := 17) (by omega)
    (by omega) rfl rfl (by rw [ehs]; norm_num) (by norm_num) (by rw [enW]; norm_num)
    (by rw [Nat.add_sub_cancel]; exact hcC)
  rw [enW, ehs, Nat.add_sub_cancel, ← hX] at h
  exact h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem rec0 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 69 Pilot.Check95.p69 Pilot.LinT.t69 Pilot.Nd69.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p69 (Pilot.Check95.p69.outs Pilot.Q69.o69) d) :
    ∀ k, 2 ≤ k → k ≤ 7 → NdG.RecP Pilot.Check95.p69 Pilot.Q69.o69 Pilot.Nd69.pP Pilot.Nd69.XsP k 0 := by
  have htop : ∀ i < 6, (SplitRecC2.obGs 11 29 24 686325 312000 81 29 824735 686323 547911 409500 271087 132676
      824736 547914 409504 271092 132682 (Pilot.Q69.wr 1) (Pilot.Q69.wr 0)).getD i 0 <
      2 ^ (638 * (Pilot.Nd69.pP.cs.getD i 0 + 84742)) := fun i hi => by
    have h := top69 C hl (j := 0) (L := 638) (by norm_num) rfl i hi
    rw [SplitRec.xo_cons ob0] at h
    exact h
  obtain ⟨g2, g3, g4, g5, g6, g7⟩ := SplitRecC2.recGF (CS6 := Pilot.Nd69.pP.cs) Pilot.Nd69.xGL2.property
    Pilot.Nd69.xGL2x.property Pilot.Nd69.xGL3.property Pilot.Nd69.xGL4.property Pilot.Nd69.xGL5.property
    Pilot.Nd69.xGL67.property Pilot.Nd69.kGL2 Pilot.Nd69.kGL2x Pilot.Nd69.kGL3 Pilot.Nd69.kGL4 Pilot.Nd69.kGL5
    Pilot.Nd69.kGL67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rfl rfl rfl rfl rfl htop
  have hl0 : ∀ j < 1, Pilot.NodesPK.reG 638 572 11 29 84742 17
      (Pilot.NodesU.fld (638 * 84742 + 256 * 11) j Pilot.Nd69.xGL2x.val) < 2 ^ (572 * 84742 + 256 * 11) := by
    intro j hj
    interval_cases j
    obtain ⟨Cc, hC, he⟩ := g2
    rw [he]
    exact regLt C hl (i := 0) (by norm_num) hC (SplitRec.xo_cons ob0 0).symm
  have hl1 : ∀ j < 1, Pilot.NodesPK.reG 638 572 11 29 84742 17
      (Pilot.NodesU.fld (638 * 84742 + 256 * 11) j Pilot.Nd69.xGL3.val) < 2 ^ (572 * 84742 + 256 * 11) := by
    intro j hj
    interval_cases j
    obtain ⟨Cc, hC, he⟩ := g3
    rw [he]
    exact regLt C hl (i := 1) (by norm_num) hC (SplitRec.xo_cons ob0 1).symm
  have hl2 : ∀ j < 1, Pilot.NodesPK.reG 638 572 11 29 84742 17
      (Pilot.NodesU.fld (638 * 84742 + 256 * 11) j (Pilot.CheckP.fldAt 0 54068212 Pilot.Nd69.xGL4.val)) <
      2 ^ (572 * 84742 + 256 * 11) := by
    intro j hj
    interval_cases j
    obtain ⟨Cc, hC, he⟩ := g4
    rw [he]
    exact regLt C hl (i := 2) (by norm_num) hC (SplitRec.xo_cons ob0 2).symm
  have hl3 : ∀ j < 1, Pilot.NodesPK.reG 638 572 11 29 84742 17
      (Pilot.NodesU.fld (638 * 84742 + 256 * 11) j (Pilot.CheckP.fldAt 0 54068212 Pilot.Nd69.xGL5.val)) <
      2 ^ (572 * 84742 + 256 * 11) := by
    intro j hj
    interval_cases j
    obtain ⟨Cc, hC, he⟩ := g5
    rw [he]
    exact regLt C hl (i := 3) (by norm_num) hC (SplitRec.xo_cons ob0 3).symm
  have hl45 : ∀ j < 2, Pilot.NodesPK.reG 638 572 11 29 84742 17
      (Pilot.NodesU.fld (638 * 84742 + 256 * 11) j Pilot.Nd69.xGL67.val) < 2 ^ (572 * 84742 + 256 * 11) := by
    intro j hj
    interval_cases j
    · obtain ⟨Cc, hC, he⟩ := g6
      rw [he]
      exact regLt C hl (i := 4) (by norm_num) hC (SplitRec.xo_cons ob0 4).symm
    · obtain ⟨Cc, hC, he⟩ := g7
      rw [he]
      exact regLt C hl (i := 5) (by norm_num) hC (SplitRec.xo_cons ob0 5).symm
  intro k hk2 hk7
  interval_cases k
  · refine rpG C hl (by norm_num) (by norm_num) g2 rfl (SplitRec.xo_cons ob0 0).symm ?_
    rw [hK 2 0 0 0 rfl ((gx 0).trans Pilot.Nd69.xGrL2x.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hl0
  · refine rpG C hl (by norm_num) (by norm_num) g3 rfl (SplitRec.xo_cons ob0 1).symm ?_
    rw [hK 3 0 1 0 rfl ((gx 1).trans Pilot.Nd69.xGrL3.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hl1
  · refine rpG C hl (by norm_num) (by norm_num) g4 rfl (SplitRec.xo_cons ob0 2).symm ?_
    rw [hK 4 0 2 0 rfl ((gx 2).trans Pilot.Nd69.xGrL4.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hl2
  · refine rpG C hl (by norm_num) (by norm_num) g5 rfl (SplitRec.xo_cons ob0 3).symm ?_
    rw [hK 5 0 3 0 rfl ((gx 3).trans Pilot.Nd69.xGrL5.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hl3
  · refine rpG C hl (by norm_num) (by norm_num) g6 rfl (SplitRec.xo_cons ob0 4).symm ?_
    rw [hK 6 0 4 0 rfl ((gx 4).trans Pilot.Nd69.xGrL67.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hl45
  · refine rpG C hl (by norm_num) (by norm_num) g7 rfl (SplitRec.xo_cons ob0 5).symm ?_
    rw [hK 7 0 4 1 rfl ((gx 4).trans Pilot.Nd69.xGrL67.property)]
    exact PagesPKRec.fld_reGs (by norm_num) hl45
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem rec1 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 69 Pilot.Check95.p69 Pilot.LinT.t69 Pilot.Nd69.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p69 (Pilot.Check95.p69.outs Pilot.Q69.o69) d) :
    ∀ k, 2 ≤ k → k ≤ 7 → NdG.RecP Pilot.Check95.p69 Pilot.Q69.o69 Pilot.Nd69.pP Pilot.Nd69.XsP k 1 := by
  have htop : ∀ i < 6, (SplitRecC2.obRt 11 26 824736 686325 547914 409504 271092 132682 true false false
      (Pilot.Q69.wr 4)).getD i 0 < 2 ^ (572 * (Pilot.Nd69.pP.cs.getD i 0 + 84742)) := fun i hi => by
    have h := top69 C hl (j := 1) (L := 572) (by norm_num) rfl i hi
    rw [SplitRec.xo_cons ob1] at h
    exact h
  obtain ⟨r2, r3, r4, r5, r6, r7⟩ := SplitRecC2.recRF (CS6 := Pilot.Nd69.pP.cs) Pilot.Nd69.xR3L2.property
    Pilot.Nd69.xR3L2x.property Pilot.Nd69.xR3L3.property Pilot.Nd69.xR3L4.property Pilot.Nd69.xR3L5.property
    Pilot.Nd69.xR3L67.property Pilot.Nd69.kR3L2 Pilot.Nd69.kR3L2x Pilot.Nd69.kR3L3 Pilot.Nd69.kR3L4
    Pilot.Nd69.kR3L5 Pilot.Nd69.kR3L67 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) rfl rfl rfl rfl rfl htop
  intro k hk2 hk7
  interval_cases k
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r2 rfl (SplitRec.xo_cons ob1 0).symm
      (hK 2 1 15 0 rfl (gx 15))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r3 rfl (SplitRec.xo_cons ob1 1).symm
      (hK 3 1 16 0 rfl (gx 16))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r4 rfl (SplitRec.xo_cons ob1 2).symm
      (hK 4 1 17 0 rfl ((gx 17).trans Pilot.Nd69.xR3L4v.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r5 rfl (SplitRec.xo_cons ob1 3).symm
      (hK 5 1 18 0 rfl ((gx 18).trans Pilot.Nd69.xR3L5v.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r6 rfl (SplitRec.xo_cons ob1 4).symm
      (hK 6 1 19 0 rfl (gx 19))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r7 rfl (SplitRec.xo_cons ob1 5).symm
      (hK 7 1 19 1 rfl (gx 19))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem rec2 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 69 Pilot.Check95.p69 Pilot.LinT.t69 Pilot.Nd69.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p69 (Pilot.Check95.p69.outs Pilot.Q69.o69) d) :
    ∀ k, 2 ≤ k → k ≤ 7 → NdG.RecP Pilot.Check95.p69 Pilot.Q69.o69 Pilot.Nd69.pP Pilot.Nd69.XsP k 2 := by
  have htop : ∀ i < 6, (SplitRecC2.obRt 11 26 824736 686325 547914 409504 271092 132682 true false true
      (Pilot.Q69.wr 2)).getD i 0 < 2 ^ (572 * (Pilot.Nd69.pP.cs.getD i 0 + 84742)) := fun i hi => by
    have h := top69 C hl (j := 2) (L := 572) (by norm_num) rfl i hi
    rw [SplitRec.xo_cons ob2] at h
    exact h
  obtain ⟨r2, r3, r4, r5, r6, r7⟩ := SplitRecC2.recRF (CS6 := Pilot.Nd69.pP.cs) Pilot.Nd69.xR1L2.property
    Pilot.Nd69.xR1L2x.property Pilot.Nd69.xR1L3.property Pilot.Nd69.xR1L4.property Pilot.Nd69.xR1L5.property
    Pilot.Nd69.xR1L67.property Pilot.Nd69.kR1L2 Pilot.Nd69.kR1L2x Pilot.Nd69.kR1L3 Pilot.Nd69.kR1L4
    Pilot.Nd69.kR1L5 Pilot.Nd69.kR1L67 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) rfl rfl rfl rfl rfl htop
  intro k hk2 hk7
  interval_cases k
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r2 rfl (SplitRec.xo_cons ob2 0).symm
      (hK 2 2 5 0 rfl (gx 5))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r3 rfl (SplitRec.xo_cons ob2 1).symm
      (hK 3 2 6 0 rfl (gx 6))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r4 rfl (SplitRec.xo_cons ob2 2).symm
      (hK 4 2 7 0 rfl ((gx 7).trans Pilot.Nd69.xR1L4v.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r5 rfl (SplitRec.xo_cons ob2 3).symm
      (hK 5 2 8 0 rfl ((gx 8).trans Pilot.Nd69.xR1L5v.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r6 rfl (SplitRec.xo_cons ob2 4).symm
      (hK 6 2 9 0 rfl (gx 9))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r7 rfl (SplitRec.xo_cons ob2 5).symm
      (hK 7 2 9 1 rfl (gx 9))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem rec3 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 69 Pilot.Check95.p69 Pilot.LinT.t69 Pilot.Nd69.pP P Kc KA) {d : ℕ → ℕ → ℕ → ℕ → ℤ}
    (hl : BridgeP.LanesOKP Pilot.Check95.p69 (Pilot.Check95.p69.outs Pilot.Q69.o69) d) :
    ∀ k, 2 ≤ k → k ≤ 7 → NdG.RecP Pilot.Check95.p69 Pilot.Q69.o69 Pilot.Nd69.pP Pilot.Nd69.XsP k 3 := by
  have htop : ∀ i < 6, (SplitRecC2.obRt 11 26 824736 686325 547914 409504 271092 132682 false false false
      (Pilot.Q69.wr 3)).getD i 0 < 2 ^ (572 * (Pilot.Nd69.pP.cs.getD i 0 + 84742)) := fun i hi => by
    have h := top69 C hl (j := 3) (L := 572) (by norm_num) rfl i hi
    rw [SplitRec.xo_cons ob3] at h
    exact h
  obtain ⟨r2, r3, r4, r5, r6, r7⟩ := SplitRecC2.recRF (CS6 := Pilot.Nd69.pP.cs) Pilot.Nd69.xR2L2.property
    Pilot.Nd69.xR2L2x.property Pilot.Nd69.xR2L3.property Pilot.Nd69.xR2L4.property Pilot.Nd69.xR2L5.property
    Pilot.Nd69.xR2L67.property Pilot.Nd69.kR2L2 Pilot.Nd69.kR2L2x Pilot.Nd69.kR2L3 Pilot.Nd69.kR2L4
    Pilot.Nd69.kR2L5 Pilot.Nd69.kR2L67 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) rfl rfl rfl rfl rfl htop
  intro k hk2 hk7
  interval_cases k
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r2 rfl (SplitRec.xo_cons ob3 0).symm
      (hK 2 3 10 0 rfl (gx 10))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r3 rfl (SplitRec.xo_cons ob3 1).symm
      (hK 3 3 11 0 rfl (gx 11))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r4 rfl (SplitRec.xo_cons ob3 2).symm
      (hK 4 3 12 0 rfl ((gx 12).trans Pilot.Nd69.xR2L4v.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r5 rfl (SplitRec.xo_cons ob3 3).symm
      (hK 5 3 13 0 rfl ((gx 13).trans Pilot.Nd69.xR2L5v.property))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r6 rfl (SplitRec.xo_cons ob3 4).symm
      (hK 6 3 14 0 rfl (gx 14))
  · exact rp C hl (by norm_num) (by norm_num) (by norm_num) (by norm_num) r7 rfl (SplitRec.xo_cons ob3 5).symm
      (hK 7 3 14 1 rfl (gx 14))
theorem hrec69 {P : PagesQ9.Plan} {Kc KA : ℕ}
    (C : NdG.NdCtx 69 Pilot.Check95.p69 Pilot.LinT.t69 Pilot.Nd69.pP P Kc KA) :
    ∀ d : ℕ → ℕ → ℕ → ℕ → ℤ,
      BridgeP.LanesOKP Pilot.Check95.p69 (Pilot.Check95.p69.outs Pilot.Q69.o69) d →
      ∀ k, 2 ≤ k → k ≤ 7 → ∀ j < Pilot.LinT.t69.J,
        NdG.RecP Pilot.Check95.p69 Pilot.Q69.o69 Pilot.Nd69.pP Pilot.Nd69.XsP k j := by
  intro d hl k hk2 hk7 j hj
  have hj4 : j < 4 := by
    rw [← C.ht, tJ] at hj
    exact hj
  interval_cases j
  · exact rec0 C hl k hk2 hk7
  · exact rec1 C hl k hk2 hk7
  · exact rec2 C hl k hk2 hk7
  · exact rec3 C hl k hk2 hk7
end CutSound.SplitRec69
end
end
section
namespace CutSound.LowQ69F
theorem lowCert_of {Kc KA : ℕ} (C : NdG.NdCtx 69 Pilot.Check95.p69 Pilot.LinT.t69 Pilot.Nd69.pP ThrQ69.P Kc KA) : LowCert 69 :=
  Inst69G.lowCert69 C (SplitRec69.hrec69 C)
    ⟨SplitB69.hG69, SplitB69.pos4, SplitB69.pos2, SplitB69.pos3⟩
theorem lowCert : LowCert 69 := lowCert_of Inst69N.C69
end CutSound.LowQ69F
end
section
namespace Pilot.Nd75
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGra : {v : Nat // v = Pilot.NodesPK.reGs 290 270 5 29 96946 17 2 (fldAt 0 56231240 xGa.val)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xGrb : {v : Nat // v = Pilot.NodesPK.reGs 290 270 5 29 96946 17 4 xGb.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L2v : {v : Nat // v = fldAt 0 26176700 xR1L2.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR1L45v : {v : Nat // v = fldAt 0 52353400 xR1L45.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR2L2v : {v : Nat // v = fldAt 0 26176700 xR2L2.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR2L45v : {v : Nat // v = fldAt 0 52353400 xR2L45.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR3L2v : {v : Nat // v = fldAt 0 26176700 xR3L2.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xR3L45v : {v : Nat // v = fldAt 0 52353400 xR3L45.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L4rv : {v : Nat // v = fldAt 0 26176700 xC4L4r.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L4iv : {v : Nat // v = fldAt 0 26176700 xC4L4i.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L5rv : {v : Nat // v = fldAt 0 26176700 xC4L5r.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC4L5iv : {v : Nat // v = fldAt 0 26176700 xC4L5i.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L4rv : {v : Nat // v = fldAt 0 26176700 xC5L4r.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L4iv : {v : Nat // v = fldAt 0 26176700 xC5L4i.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L5rv : {v : Nat // v = fldAt 0 26176700 xC5L5r.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L5iv : {v : Nat // v = fldAt 0 26176700 xC5L5i.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def x1a : {v : Nat // v = Pilot.NodesU.catW 1280
      [Pilot.NodesPK.rec1 290 5 29 714104 0 true (Pilot.Q75.wr 1).A,
       Pilot.NodesPK.rec1 270 5 27 714104 1 true (Pilot.Q75.wr 5).A]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def x1b : {v : Nat // v = Pilot.NodesU.catW 1280
      [Pilot.NodesPK.rec1 270 5 27 714104 1 true (Pilot.Q75.wr 6).A,
       Pilot.NodesPK.rec1 270 5 27 714104 1 true (Pilot.Q75.wr 4).A]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def x1c : {v : Nat // v = Pilot.NodesU.catW 1280
      [Pilot.NodesPK.rec1 270 5 27 714104 1 false (Pilot.Q75.wr 7).A,
       Pilot.NodesPK.rec1 270 5 27 714104 1 false (Pilot.Q75.wr 8).A]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def x1d : {v : Nat // v = Pilot.NodesU.catW 1280
      [Pilot.NodesPK.rec1 270 5 27 714104 1 false (Pilot.Q75.wr 2).A,
       Pilot.NodesPK.rec1 270 5 27 714104 1 false (Pilot.Q75.wr 3).A]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
noncomputable def XsP : List Nat := [xGra.val, xGrb.val, xR1L2v.val, xR1L3.val, xR1L45v.val, xR1L67.val, xR2L2v.val, xR2L3.val, xR2L45v.val, xR2L67.val, xR3L2v.val, xR3L3.val, xR3L45v.val, xR3L67.val, xC4L2x.val, xC4L3r.val, xC4L3i.val, xC4L4rv.val, xC4L4iv.val, xC4L5rv.val, xC4L5iv.val, xC4L67.val, xC5L2x.val, xC5L3r.val, xC5L3i.val, xC5L4rv.val, xC5L4iv.val, xC5L5rv.val, xC5L5iv.val, xC5L67.val]
noncomputable def R1P : List Nat := [x1a.val, x1b.val, x1c.val, x1d.val]
def pP : Pilot.NodesPK.PlanP :=
  { L := 270, S := 96, hs := 5, h := 14, nW := 96946, E1 := 26176700, beta := 67108864, n1 := 714104,
    a0 := 158346, Wb0 := 1163261,
    bs := [316691, 475036, 633381, 791725, 950071, 1108415],
    cs := [846570, 688225, 529880, 371536, 213190, 54846],
    lay := [(0, 29), (135, 27), (135, 27), (135, 27), (135, 27), (135, 27), (135, 27), (135, 27)],
    src := [[(0, 0), (14, 0), (14, 1), (10, 0), (22, 0), (22, 1), (2, 0), (6, 0)], [(0, 1), (15, 0), (16, 0), (11, 0), (23, 0), (24, 0), (3, 0), (7, 0)], [(1, 0), (17, 0), (18, 0), (12, 0), (25, 0), (26, 0), (4, 0), (8, 0)], [(1, 1), (19, 0), (20, 0), (12, 1), (27, 0), (28, 0), (4, 1), (8, 1)], [(1, 2), (21, 0), (21, 1), (13, 0), (29, 0), (29, 1), (5, 0), (9, 0)], [(1, 3), (21, 2), (21, 3), (13, 1), (29, 2), (29, 3), (5, 1), (9, 1)]],
    src1 := [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1)] }
end Pilot.Nd75
end
section
noncomputable section
namespace CutSound.S1G75
open CutSound.S1Gen CutSound.SegQ CutSound.SegPSem
def segs : List (Pilot.SegBox Pilot.Q75.sg) := Pilot.S75.s24 ++ Pilot.S75.s25
theorem ok : segs.all (fun x => Pilot.Q75.okS x.1 x.2.2.2.2.val) = true := by
  unfold segs
  exact all_append _ _ _ Pilot.S75.ok24 Pilot.S75.ok25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def hl : Pilot.WordsP.hsOf Pilot.Q75.rs = segs.map (fun x => x.1) := by decide +kernel
theorem lval : Pilot.S75.l24 ++ Pilot.S75.l25 = segs.map (fun x => x.2.2.2.2.val) := by
  unfold Pilot.S75.l24 Pilot.S75.l25 segs
  simp only [List.map_append]
theorem flags : ∀ x ∈ segs, Pilot.Q75.okS x.1 (@sgOf Pilot.Q75.sg x) = true :=
  segbox_flags (sg := Pilot.Q75.sg) (okS := Pilot.Q75.okS) segs ok
theorem cover : Edge.Covers 126300 1 (Edge.unit Pilot.Q75.seed) := by
  have lo := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 126300 by norm_num) 12
  have hi := Real.exp_bound' (n:=12) (show (0 : ℝ) ≤ 1 / 126300 by norm_num)
    (show (1 : ℝ) / 126300 ≤ 1 by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at lo hi
  change (Pilot.Q75.seed : ℝ) ≤ (Edge.scale : ℝ) * Real.exp (1 / 126300) ∧
    (Edge.scale : ℝ) * Real.exp (1 / 126300) ≤ ((Pilot.Q75.seed + 1 : ℕ) : ℝ)
  norm_num only [Pilot.Q75.seed, Edge.scale_val, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  constructor <;> linarith only [lo, hi]
theorem hodd : 75 / 2 * 2 + 1 = 75 := by norm_num
theorem hq3 : 3 ≤ 75 := by norm_num
theorem hcap : 1000000001 < 2^32 := by norm_num
set_option maxRecDepth 65536 in
def hqL : (Hist.phasePrimes 75).length ≤ 11 := by decide +kernel
theorem hrange : ∀ h ∈ [14, 13, 12, 7, 6, 4, 3], 3 ≤ h ∧ h ≤ 17 := by decide
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def mhi : ∀ h ∈ [14, 13, 12, 7, 6, 4, 3], (HEdge.mhi Pilot.Q75.seed h).1 ≤ 2^161 ∧ (HEdge.mhi Pilot.Q75.seed h).2 ≤ 2^161 := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def hel : segs.all (fun x => decide (x.2.2.2.1 < 2^40) && decide (x.1 ∈ [14, 13, 12, 7, 6, 4, 3])) = true := by
  decide +kernel
theorem elem {x : Pilot.SegBox Pilot.Q75.sg} (hx : x ∈ segs) :
    x.2.2.2.1 < 2^40 ∧ (HEdge.mhi Pilot.Q75.seed x.1).1 ≤ 2^161 ∧ (HEdge.mhi Pilot.Q75.seed x.1).2 ≤ 2^161 ∧
      3 ≤ x.1 ∧ x.1 ≤ 17 := by
  have h1 := List.all_eq_true.mp hel x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1, (mhi x.1 h1.2).1, (mhi x.1 h1.2).2, (hrange x.1 h1.2).1, (hrange x.1 h1.2).2⟩
set_option maxRecDepth 65536 in
def cfgOk : cfgOkQ 75 Pilot.Q75.cfg = true := by decide +kernel
set_option maxRecDepth 65536 in
def tOk : tOkQ 75 27 Pilot.Q75.us = true := by decide +kernel
set_option maxRecDepth 65536 in
def srt : CutSound.SegQB.cfgSorted Pilot.Q75.cfg = true := by decide +kernel
set_option maxRecDepth 65536 in
def t16 : Pilot.Q75.us.length * 127 < 2^16 := by decide +kernel
theorem okP {x : Pilot.SegBox Pilot.Q75.sg} (hx : x ∈ segs) :
    Pilot.SegP.okSegP 27 1090 x.1 (Pilot.SegP.segRecP 75 Pilot.Q75.seed 1000000001 158346 27 Pilot.Q75.us Pilot.Q75.cfg x.1 x.2.1 x.2.2.1 x.2.2.2.1) = true := by
  have h := flags x hx
  unfold Pilot.Q75.okS sgOf Pilot.Q75.sg at h
  obtain ⟨hj, hb1, hb2, h3, h17⟩ := elem hx
  rw [CutSound.SegQB.segRecB_eq cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap cfgOk srt tOk t16] at h
  exact h
theorem part {x : Pilot.SegBox Pilot.Q75.sg} (hx : x ∈ segs) {pfx sfx : Pilot.SegP.Cfg} {hs w fs mode bia : ℕ}
    {es : List (ℕ × ℕ × Bool)} (hsplit : Pilot.Q75.cfg = pfx ++ (hs, w, fs, mode, bia, es) :: sfx) :
    (x.2.2.2.2.val >>> (Pilot.SegP.nl x.1 * cfgWQ pfx)) &&& Pilot.lowMask (Pilot.SegP.nl x.1 * (hs * w)) =
      partW x.1 hs w fs bia (Nat.mod (x.2.2.2.1 - 3 * 158346) 3) (bcnt 75 126300 1000000001 x.1 x.2.2.2.1) es := by
  obtain ⟨hj, hb1, hb2, h3, h17⟩ := elem hx
  rw [val_eq x]
  unfold sgOf Pilot.Q75.sg
  rw [CutSound.SegQB.segRecB_eq cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap cfgOk srt tOk t16]
  exact SegPBatch.batchP_part cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap cfgOk tOk (okP hx) hsplit
theorem tslice {x : Pilot.SegBox Pilot.Q75.sg} (hx : x ∈ segs) :
    (x.2.2.2.2.val >>> (Pilot.SegP.nl x.1 * cfgWQ Pilot.Q75.cfg)) &&& Pilot.lowMask ((1 <<< x.1) * 27) =
      tslW x.1 27 Pilot.Q75.us (bcnt 75 126300 1000000001 x.1 x.2.2.2.1) := by
  obtain ⟨hj, hb1, hb2, h3, h17⟩ := elem hx
  rw [val_eq x]
  unfold sgOf Pilot.Q75.sg
  rw [CutSound.SegQB.segRecB_eq cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap cfgOk srt tOk t16]
  exact SegPBatch.batchP_T cover hj ⟨hb1, hb2⟩ h3 h17 hodd hq3 hqL hcap cfgOk tOk (okP hx)
end CutSound.S1G75
end
end
section
namespace CutSound.CMap75
abbrev t : Pilot.NodesL.Tab := Pilot.LinT.t75
def res : ClassQ.resB t 75 = true := LinQG75.res
def mul : ClassQ.mulB t 75 5 LinQG75.kd = true := LinQG75.mul
def pm : List (List ℕ) := [[0], [4], [5], [3], [6], [7], [1], [2]]
def wf : List (List ℕ) := [[], [0], [1], [2], [3], [4], [5], [6], [7]]
def wix : List ℕ := [1, 5, 6, 4, 7, 8, 2, 3]
def jx : List ℕ := [8, 0, 6, 7, 3, 1, 2, 4, 5]
def ck : List (List (ℕ × ℕ × ℤ)) :=
  [[(0, 0, 1), (38, 4, 1), (39, 3, 1), (3, 0, 1), (41, 2, 1), (5, 4, 1), (6, 1, 1), (44, 4, 1), (45, 1, 1), (8, 2, 1), (9, 2, 1), (48, 3, 1), (11, 4, 1), (50, 0, 1), (51, 3, 1), (14, 3, 1), (15, 2, 1), (53, 0, 1), (54, 1, 1), (18, 1, 1), (56, 1, 1), (20, 1, 1), (21, 0, 1), (59, 2, 1), (60, 3, 1), (23, 3, 1), (24, 0, 1), (63, 4, 1), (26, 3, 1), (65, 2, 1), (66, 2, 1), (29, 1, 1), (30, 4, 1), (68, 1, 1), (69, 4, 1), (33, 2, 1), (71, 0, 1), (35, 3, 1), (36, 4, 1), (74, 0, 1)],
   [(0, 0, 1), (38, 4, 0), (39, 3, -1), (3, 0, 0), (41, 2, 0), (5, 4, 1), (6, 1, 0), (44, 4, -1), (45, 1, 1), (8, 2, 0), (9, 2, -1), (48, 3, 0), (11, 4, 0), (50, 0, 1), (51, 3, 0), (14, 3, -1), (15, 2, 1), (53, 0, 0), (54, 1, -1), (18, 1, 0), (56, 1, 0), (20, 1, 1), (21, 0, 0), (59, 2, -1), (60, 3, 1), (23, 3, 0), (24, 0, -1), (63, 4, 0), (26, 3, 0), (65, 2, 1), (66, 2, 0), (29, 1, -1), (30, 4, 1), (68, 1, 0), (69, 4, -1), (33, 2, 0), (71, 0, 0), (35, 3, 1), (36, 4, 0), (74, 0, -1)],
   [(0, 0, 0), (38, 4, 1), (39, 3, 0), (3, 0, 1), (41, 2, -1), (5, 4, 0), (6, 1, -1), (44, 4, 0), (45, 1, 0), (8, 2, 1), (9, 2, 0), (48, 3, 1), (11, 4, -1), (50, 0, 0), (51, 3, -1), (14, 3, 0), (15, 2, 0), (53, 0, 1), (54, 1, 0), (18, 1, 1), (56, 1, -1), (20, 1, 0), (21, 0, -1), (59, 2, 0), (60, 3, 0), (23, 3, 1), (24, 0, 0), (63, 4, 1), (26, 3, -1), (65, 2, 0), (66, 2, -1), (29, 1, 0), (30, 4, 0), (68, 1, 1), (69, 4, 0), (33, 2, 1), (71, 0, -1), (35, 3, 0), (36, 4, -1), (74, 0, 0)],
   [(0, 0, 1), (38, 4, 1), (39, 3, 1), (3, 0, -1), (41, 2, 1), (5, 4, -1), (6, 1, -1), (44, 4, -1), (45, 1, 1), (8, 2, 1), (9, 2, 1), (48, 3, -1), (11, 4, 1), (50, 0, -1), (51, 3, -1), (14, 3, -1), (15, 2, 1), (53, 0, 1), (54, 1, 1), (18, 1, -1), (56, 1, 1), (20, 1, -1), (21, 0, -1), (59, 2, -1), (60, 3, 1), (23, 3, 1), (24, 0, 1), (63, 4, -1), (26, 3, 1), (65, 2, -1), (66, 2, -1), (29, 1, -1), (30, 4, 1), (68, 1, 1), (69, 4, 1), (33, 2, -1), (71, 0, 1), (35, 3, -1), (36, 4, -1), (74, 0, -1)],
   [(0, 0, 1), (38, 4, 0), (39, 3, -1), (3, 0, 0), (41, 2, 0), (5, 4, -1), (6, 1, 0), (44, 4, 1), (45, 1, 1), (8, 2, 0), (9, 2, -1), (48, 3, 0), (11, 4, 0), (50, 0, -1), (51, 3, 0), (14, 3, 1), (15, 2, 1), (53, 0, 0), (54, 1, -1), (18, 1, 0), (56, 1, 0), (20, 1, -1), (21, 0, 0), (59, 2, 1), (60, 3, 1), (23, 3, 0), (24, 0, -1), (63, 4, 0), (26, 3, 0), (65, 2, -1), (66, 2, 0), (29, 1, 1), (30, 4, 1), (68, 1, 0), (69, 4, -1), (33, 2, 0), (71, 0, 0), (35, 3, -1), (36, 4, 0), (74, 0, 1)],
   [(0, 0, 0), (38, 4, -1), (39, 3, 0), (3, 0, 1), (41, 2, 1), (5, 4, 0), (6, 1, -1), (44, 4, 0), (45, 1, 0), (8, 2, -1), (9, 2, 0), (48, 3, 1), (11, 4, 1), (50, 0, 0), (51, 3, -1), (14, 3, 0), (15, 2, 0), (53, 0, -1), (54, 1, 0), (18, 1, 1), (56, 1, 1), (20, 1, 0), (21, 0, -1), (59, 2, 0), (60, 3, 0), (23, 3, -1), (24, 0, 0), (63, 4, 1), (26, 3, 1), (65, 2, 0), (66, 2, -1), (29, 1, 0), (30, 4, 0), (68, 1, -1), (69, 4, 0), (33, 2, 1), (71, 0, 1), (35, 3, 0), (36, 4, -1), (74, 0, 0)],
   [(0, 0, 1), (38, 4, -1), (39, 3, 1), (3, 0, -1), (41, 2, -1), (5, 4, 1), (6, 1, -1), (44, 4, 1), (45, 1, 1), (8, 2, -1), (9, 2, 1), (48, 3, -1), (11, 4, -1), (50, 0, 1), (51, 3, -1), (14, 3, 1), (15, 2, 1), (53, 0, -1), (54, 1, 1), (18, 1, -1), (56, 1, -1), (20, 1, 1), (21, 0, -1), (59, 2, 1), (60, 3, 1), (23, 3, -1), (24, 0, 1), (63, 4, -1), (26, 3, -1), (65, 2, 1), (66, 2, -1), (29, 1, 1), (30, 4, 1), (68, 1, -1), (69, 4, 1), (33, 2, -1), (71, 0, -1), (35, 3, 1), (36, 4, -1), (74, 0, 1)],
   [(0, 0, 1), (38, 4, -1), (39, 3, 1), (3, 0, 1), (41, 2, -1), (5, 4, -1), (6, 1, 1), (44, 4, -1), (45, 1, 1), (8, 2, -1), (9, 2, 1), (48, 3, 1), (11, 4, -1), (50, 0, -1), (51, 3, 1), (14, 3, -1), (15, 2, 1), (53, 0, -1), (54, 1, 1), (18, 1, 1), (56, 1, -1), (20, 1, -1), (21, 0, 1), (59, 2, -1), (60, 3, 1), (23, 3, -1), (24, 0, 1), (63, 4, 1), (26, 3, -1), (65, 2, -1), (66, 2, 1), (29, 1, -1), (30, 4, 1), (68, 1, -1), (69, 4, 1), (33, 2, 1), (71, 0, -1), (35, 3, -1), (36, 4, 1), (74, 0, -1)]]
theorem hJ : t.J = 8 := by decide +kernel
def tab : S1DigQ.tabB t 75 ck = true := by decide +kernel
def cfgok : S1DigQ.cfgB t pm ck Pilot.Q75.cfg = true := by decide +kernel
theorem wf_wix : ∀ j < 8, wf.getD (wix.getD j 0) [] = pm.getD j [] := by decide +kernel
theorem jx_wix : ∀ j < 8, jx.getD (wix.getD j 0) 0 = j := by decide +kernel
theorem wix_jx : ∀ i < 9, 1 ≤ i → wix.getD (jx.getD i 0) 0 = i := by decide +kernel
theorem dig {j : ℕ} (hj : j < 8) {R B : ℕ} (hR0 : 0 < R) (hB : 1 ≤ B) {hb j0 rho p r i : ℕ}
    (hp : rho ≤ p) (hp2 : p - rho < 2^hb - 1) (hr : r < 3) (hfb : j0 + (p - rho) = 3 * i + r)
    (hi : 1 ≤ 3 * i + r) (b : ℕ) :
    S1DigQ.sgnP Pilot.Q75.cfg hb (SegQ.bcnt 75 (3 * R) (B + 1) hb j0) rho b p (pm.getD j []) =
      LinkG.prjc (ClassQ.slotQ t 75 5 LinQG75.kd res mul)
        (ClassQ.chq t j) (PairTree.Pa (ClassQ.kq 75) R B r) i b :=
  S1DigQ.dig_prjc (ClassQ.slotQ t 75 5 LinQG75.kd res mul)
    (fun _ => rfl) res tab cfgok (by rw [hJ]; exact hj) LinQG75.dvd (by decide) hR0 hB hp hp2 hr hfb hi b
end CutSound.CMap75
end
section
noncomputable section
namespace CutSound.Glue75
open CutSound.Word CutSound.SegQ CutSound.PWordSeg
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def contig75 : contig (fun x : Pilot.SegBox Pilot.Q75.sg => x.1) (fun x => x.2.2.2.1) 475039 S1G75.segs = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def end75 : endJ (fun x : Pilot.SegBox Pilot.Q75.sg => x.1) 475039 S1G75.segs = 2617349 := by
  decide +kernel
set_option maxRecDepth 65536 in
def len75 : S1G75.segs.length ≤ 2 ^ 20 := by
  decide +kernel
theorem lo75w : Edge.edgeOk Pilot.Q75.seed 475039 43 = true := by
  decide +kernel
theorem hi75w : Edge.edgeOk Pilot.Q75.seed 2617349 1000004156 = true := by
  decide +kernel
theorem mx75w : Edge.edgeOk Pilot.Q75.seed 1787396 1400007 = true := by
  decide +kernel
theorem e_lo : Edge.ideal (3 * 42100) 475039 ≤ 43 := by
  rw [show (3:ℕ) * 42100 = 126300 by norm_num]
  exact le_of_eq (Edge.edgeOk_sound S1G75.cover (by norm_num) lo75w).symm
theorem e_hi : Node.cap + 1 ≤ Edge.ideal (3 * 42100) 2617349 := by
  rw [show (3:ℕ) * 42100 = 126300 by norm_num, ← Edge.edgeOk_sound S1G75.cover (by norm_num) hi75w]
  decide
theorem e_mx : 1400007 = Edge.ideal (3 * 42100) (3 * (158346 + 437452) + 2) := by
  rw [show (3:ℕ) * 42100 = 126300 by norm_num, show 3 * (158346 + 437452) + 2 = 1787396 by norm_num]
  exact Edge.edgeOk_sound S1G75.cover (by norm_num) mx75w
theorem WC75 : PWordG.WinCtx 42100 1400007 Node.cap 158346 714104 437452 1 1 475039 2617349 where
  R0 := by decide
  B1 := by decide +kernel
  n2 := by decide
  lmn := by decide
  p02 := by decide
  rt2 := by decide
  a01 := by decide
  hlo := by decide
  hhi := by decide
  elo := e_lo
  ehi := e_hi
  emx := e_mx
theorem perm75 : ((List.range CMap75.t.nc).map
    (fun x => S1DigQ.rowI 75 (CMap75.t.res.getD x 0))).Perm Pilot.Q75.us := by
  decide +kernel
theorem FC75 : PWordG.FineCtx (fun x : Pilot.SegBox Pilot.Q75.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 75 126300 1000000001 158346 475039 2617349 714104 20 Pilot.Q75.cfg S1G75.segs
    (Pilot.WordsP.hsOf Pilot.Q75.rs) (Pilot.S75.l24 ++ Pilot.S75.l25) where
  cfgOk := List.all_eq_true.mp S1G75.cfgOk
  h2 := fun x hx => by
    obtain ⟨-, -, -, h3, -⟩ := S1G75.elem hx
    show 2 ≤ x.1
    omega
  c64 := fun x hx => by
    obtain ⟨hj, hb1, hb2, h3, h17⟩ := S1G75.elem hx
    exact PWordSeg.bcnt64 S1G75.cover hj ⟨hb1, hb2⟩ h3 h17 S1G75.hodd S1G75.hq3 S1G75.hqL S1G75.hcap
      (S1G75.okP hx)
  part := fun x hx _ _ _ _ _ _ _ _ hsp => S1G75.part hx hsp
  hc := contig75
  hend := end75
  len := len75
  ha := by decide
  hS := by decide
  ehl := S1G75.hl
  els := S1G75.lval
theorem T75 : PWordG.FineT (fun x : Pilot.SegBox Pilot.Q75.sg => x.1) (fun x => x.2.2.2.1)
    (fun x => x.2.2.2.2.val) 75 126300 1000000001 27 Pilot.Q75.cfg Pilot.Q75.us S1G75.segs where
  tsl := fun x hx => S1G75.tslice hx
  tOk := S1G75.tOk
end CutSound.Glue75
end
end
section
noncomputable section
namespace CutSound.SplitB75
def g56 : Pilot.CheckP.CXSg := ⟨true, false, false, true, false, true, true, true, false, true, true, true, false,
  false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
def g78 : Pilot.CheckP.CXSg := ⟨false, true, false, false, false, false, false, false, false, false, true, false,
  false, true, false, true, false, true, false, false, true, true, true, true, true, true, true, true, true, true, true,
  true⟩
theorem wr_eq (i : ℕ) : Pilot.Q75.wr i = Pilot.Q75.o75.getD i ⟨0, 0, 0, 0, 0⟩ := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem hG75 : Pilot.ChainH.cstU 5 29 943516 785171 626826 468482 310136 151792 (fun cu =>
      Pilot.CheckP.bodyGT 5 29 25 81 29 943515 785169 626823 468478 310131 151786 cu
        (Pilot.Q75.o75.getD 1 ⟨0, 0, 0, 0, 0⟩) (Pilot.Q75.o75.getD 0 ⟨0, 0, 0, 0, 0⟩) (fun ok _ => ok)) = true := by
  have hk := SplitG.gSplit Pilot.Nd75.xGa.property Pilot.Nd75.xGb.property Pilot.Nd75.kGa Pilot.Nd75.kGb
    Pilot.Nd75.kTk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [wr_eq 1, wr_eq 0] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem pos2 : (Pilot.Q75.o75.getD 2 ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true := by
  have h2 := SplitGX.okR2 Pilot.Nd75.xR1L2.property Pilot.Nd75.kR1L2 (by norm_num)
  have h3 := SplitGX.okR3 Pilot.Nd75.xR1L3.property Pilot.Nd75.kR1L3 (by norm_num)
  have h45 := SplitGX.okR45 Pilot.Nd75.xR1L45.property Pilot.Nd75.kR1L45 (by norm_num)
  have hk := SplitGX.rPos4 h2 h3 h45
  rw [wr_eq 2] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem pos3 : (Pilot.Q75.o75.getD 3 ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true := by
  have h2 := SplitGX.okR2 Pilot.Nd75.xR2L2.property Pilot.Nd75.kR2L2 (by norm_num)
  have h3 := SplitGX.okR3 Pilot.Nd75.xR2L3.property Pilot.Nd75.kR2L3 (by norm_num)
  have h45 := SplitGX.okR45 Pilot.Nd75.xR2L45.property Pilot.Nd75.kR2L45 (by norm_num)
  have hk := SplitGX.rPos4 h2 h3 h45
  rw [wr_eq 3] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem pos4 : (Pilot.Q75.o75.getD 4 ⟨0, 0, 0, 0, 0⟩).toList.all (fun v => Nat.ble 1 v) = true := by
  have h2 := SplitGX.okR2 Pilot.Nd75.xR3L2.property Pilot.Nd75.kR3L2 (by norm_num)
  have h3 := SplitGX.okR3 Pilot.Nd75.xR3L3.property Pilot.Nd75.kR3L3 (by norm_num)
  have h45 := SplitGX.okR45 Pilot.Nd75.xR3L45.property Pilot.Nd75.kR3L45 (by norm_num)
  have hk := SplitGX.rPos4 h2 h3 h45
  rw [wr_eq 4] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem ok56 : ChainCXS.okOf23 false 0 5 27 g56 (Pilot.Q75.o75.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q75.o75.getD 6 ⟨0, 0, 0, 0, 0⟩) = true := by
  have hPF := SplitG.okPF ChainCXS.tw00 Pilot.Nd75.xC4PF012.property Pilot.Nd75.kC4PF012 (by norm_num)
  have hPG := SplitG.okPGV ChainCXS.tw00 Pilot.Nd75.xC4PG012V.property Pilot.Nd75.kC4PG012V (by norm_num)
  have hM := SplitGX.okC3c ChainCXS.tw00 Pilot.Nd75.xC4L3r.property Pilot.Nd75.kC4L3r (by norm_num)
  have hk := SplitG.okOf23_of hPF hPG hM
  rw [wr_eq 5, wr_eq 6] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem okA56 : ChainCXS.okOfA false 0 5 27 g56 (Pilot.Q75.o75.getD 5 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q75.o75.getD 6 ⟨0, 0, 0, 0, 0⟩) = true := by
  have hA := SplitGX.okC5c ChainCXS.tw00 Pilot.Nd75.xC4L5r.property Pilot.Nd75.kC4L5r (by norm_num)
  have hk := SplitG.okA_of hA
  rw [wr_eq 5, wr_eq 6] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem ok78 : ChainCXS.okOf23 false 0 5 27 g78 (Pilot.Q75.o75.getD 7 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q75.o75.getD 8 ⟨0, 0, 0, 0, 0⟩) = true := by
  have hPF := SplitG.okPF ChainCXS.tw00 Pilot.Nd75.xC5PF012.property Pilot.Nd75.kC5PF012 (by norm_num)
  have hPG := SplitG.okPGV ChainCXS.tw00 Pilot.Nd75.xC5PG012V.property Pilot.Nd75.kC5PG012V (by norm_num)
  have hM := SplitGX.okC3c ChainCXS.tw00 Pilot.Nd75.xC5L3r.property Pilot.Nd75.kC5L3r (by norm_num)
  have hk := SplitG.okOf23_of hPF hPG hM
  rw [wr_eq 7, wr_eq 8] at hk
  exact hk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem okA78 : ChainCXS.okOfA false 0 5 27 g78 (Pilot.Q75.o75.getD 7 ⟨0, 0, 0, 0, 0⟩)
    (Pilot.Q75.o75.getD 8 ⟨0, 0, 0, 0, 0⟩) = true := by
  have hA := SplitGX.okC5c ChainCXS.tw00 Pilot.Nd75.xC5L5r.property Pilot.Nd75.kC5L5r (by norm_num)
  have hk := SplitG.okA_of hA
  rw [wr_eq 7, wr_eq 8] at hk
  exact hk
end CutSound.SplitB75
end
end
section
namespace Pilot.Nd77
open Pilot Pilot.ChainH Pilot.ChainU Pilot.ChainB Pilot.ChainPX Pilot.Check95 Pilot.NodesU Pilot.NodesP Pilot.CheckP Pilot.ChainS
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L3 : {v : Nat // v = cstL3 5 28 596143 496097 396051 296006 195959 95914 fun cs =>
    bodyC3 true 0 5 28 cs ⟨false, true, true, true, true, true, true, true, true, true, false, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q77.wr 7) (Pilot.Q77.wr 8)
      (fldAt 0 166920043 xC5C2r.val) (fldAt 0 166920043 xC5C2i.val) fun ok re3 im3 =>
    withChk 34305360 ok (extW 280 5 28 61255 [434842, 434842] [re3, im3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC5L3 : ckTop 34305360 xC5L3.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L4 : {v : Nat // v = cstL45 5 28 596143 496097 396051 296006 195959 95914 fun cs =>
    chainC4 true 0 5 cs 28 (fldAt 0 166920043 xC5C2r.val) (fldAt 0 166920043 xC5C2i.val) fun re4 im4 wr4 wi4 =>
    recB2 34305360 110894283 (true && fitW 110894283 [wr4, wi4]) (extW 280 5 28 61255 [334796, 334796] [re4, im4]) [wr4, wi4]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC5L4 : ckTop 256093926 xC5L4.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L5 : {v : Nat // v = cstL45 5 28 596143 496097 396051 296006 195959 95914 fun cs =>
    bodyC5 true 0 5 28 cs ⟨false, true, true, true, true, true, true, true, true, true, false, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q77.wr 7) (Pilot.Q77.wr 8)
      (fldAt 34305360 110894283 xC5L4.val) (fldAt 145199643 110894283 xC5L4.val) fun ok re5 im5 =>
    natStrict (re5 &&& cs.mh7) fun r5h =>
    natStrict (im5 &&& cs.mh7) fun i5h =>
    recB2 34305360 26855920 (ok && fitW 26855920 [r5h, i5h]) (extW 280 5 28 61255 [234751, 234751] [re5, im5]) [r5h, i5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC5L5 : ckTop 88017200 xC5L5.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC5L67 : {v : Nat // v = cstL67 5 28 596143 496097 396051 296006 195959 95914 fun cs =>
    chainC67 true 0 5 cs 28 (fldAt 0 166920043 xC5C2r.val) (fldAt 0 166920043 xC5C2i.val)
      (fldAt 34305360 110894283 xC5L4.val) (fldAt 145199643 110894283 xC5L4.val) (fldAt 34305360 26855920 xC5L5.val) (fldAt 61161280 26855920 xC5L5.val) fun F =>
    withChk 68610720 true (extW 280 5 28 61255 [134704, 134704, 34659, 34659] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC5L67 : ckTop 68610720 xC5L67.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC6C2r : {v : Nat // v = cstL2 5 28 596143 496097 396051 296006 195959 95914 fun cs =>
    bodyC2r true 0 5 28 cs ⟨true, true, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q77.wr 9) (Pilot.Q77.wr 10) fun ok v =>
    recB2 0 166920043 (ok && fitW 166920043 [v]) 0 [v]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC6C2r : ckTop 166920043 xC6C2r.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC6C2i : {v : Nat // v = cstL2 5 28 596143 496097 396051 296006 195959 95914 fun cs =>
    bodyC2i true 0 5 28 cs ⟨true, true, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q77.wr 9) (Pilot.Q77.wr 10) fun ok v =>
    recB2 0 166920043 (ok && fitW 166920043 [v]) 0 [v]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC6C2i : ckTop 166920043 xC6C2i.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC6L2x : {v : Nat // v = cstL2 5 28 596143 496097 396051 296006 195959 95914 fun cs =>
    withChk 34305360 true (extW 280 5 28 61255 [534888, 534888] (bias2 cs [(fldAt 0 166920043 xC6C2r.val), (fldAt 0 166920043 xC6C2i.val)]))} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC6L2x : ckTop 34305360 xC6L2x.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC6L3 : {v : Nat // v = cstL3 5 28 596143 496097 396051 296006 195959 95914 fun cs =>
    bodyC3 true 0 5 28 cs ⟨true, true, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q77.wr 9) (Pilot.Q77.wr 10)
      (fldAt 0 166920043 xC6C2r.val) (fldAt 0 166920043 xC6C2i.val) fun ok re3 im3 =>
    withChk 34305360 ok (extW 280 5 28 61255 [434842, 434842] [re3, im3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC6L3 : ckTop 34305360 xC6L3.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC6L4 : {v : Nat // v = cstL45 5 28 596143 496097 396051 296006 195959 95914 fun cs =>
    chainC4 true 0 5 cs 28 (fldAt 0 166920043 xC6C2r.val) (fldAt 0 166920043 xC6C2i.val) fun re4 im4 wr4 wi4 =>
    recB2 34305360 110894283 (true && fitW 110894283 [wr4, wi4]) (extW 280 5 28 61255 [334796, 334796] [re4, im4]) [wr4, wi4]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC6L4 : ckTop 256093926 xC6L4.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC6L5 : {v : Nat // v = cstL45 5 28 596143 496097 396051 296006 195959 95914 fun cs =>
    bodyC5 true 0 5 28 cs ⟨true, true, false, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q77.wr 9) (Pilot.Q77.wr 10)
      (fldAt 34305360 110894283 xC6L4.val) (fldAt 145199643 110894283 xC6L4.val) fun ok re5 im5 =>
    natStrict (re5 &&& cs.mh7) fun r5h =>
    natStrict (im5 &&& cs.mh7) fun i5h =>
    recB2 34305360 26855920 (ok && fitW 26855920 [r5h, i5h]) (extW 280 5 28 61255 [234751, 234751] [re5, im5]) [r5h, i5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC6L5 : ckTop 88017200 xC6L5.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC6L67 : {v : Nat // v = cstL67 5 28 596143 496097 396051 296006 195959 95914 fun cs =>
    chainC67 true 0 5 cs 28 (fldAt 0 166920043 xC6C2r.val) (fldAt 0 166920043 xC6C2i.val)
      (fldAt 34305360 110894283 xC6L4.val) (fldAt 145199643 110894283 xC6L4.val) (fldAt 34305360 26855920 xC6L5.val) (fldAt 61161280 26855920 xC6L5.val) fun F =>
    withChk 68610720 true (extW 280 5 28 61255 [134704, 134704, 34659, 34659] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC6L67 : ckTop 68610720 xC6L67.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC7C2r : {v : Nat // v = cstL2 5 28 596143 496097 396051 296006 195959 95914 fun cs =>
    bodyC2r true 0 5 28 cs ⟨true, false, false, false, false, false, true, false, false, false, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q77.wr 11) (Pilot.Q77.wr 12) fun ok v =>
    recB2 0 166920043 (ok && fitW 166920043 [v]) 0 [v]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC7C2r : ckTop 166920043 xC7C2r.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC7C2i : {v : Nat // v = cstL2 5 28 596143 496097 396051 296006 195959 95914 fun cs =>
    bodyC2i true 0 5 28 cs ⟨true, false, false, false, false, false, true, false, false, false, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q77.wr 11) (Pilot.Q77.wr 12) fun ok v =>
    recB2 0 166920043 (ok && fitW 166920043 [v]) 0 [v]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC7C2i : ckTop 166920043 xC7C2i.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC7L2x : {v : Nat // v = cstL2 5 28 596143 496097 396051 296006 195959 95914 fun cs =>
    withChk 34305360 true (extW 280 5 28 61255 [534888, 534888] (bias2 cs [(fldAt 0 166920043 xC7C2r.val), (fldAt 0 166920043 xC7C2i.val)]))} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC7L2x : ckTop 34305360 xC7L2x.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC7L3 : {v : Nat // v = cstL3 5 28 596143 496097 396051 296006 195959 95914 fun cs =>
    bodyC3 true 0 5 28 cs ⟨true, false, false, false, false, false, true, false, false, false, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q77.wr 11) (Pilot.Q77.wr 12)
      (fldAt 0 166920043 xC7C2r.val) (fldAt 0 166920043 xC7C2i.val) fun ok re3 im3 =>
    withChk 34305360 ok (extW 280 5 28 61255 [434842, 434842] [re3, im3])} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC7L3 : ckTop 34305360 xC7L3.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC7L4 : {v : Nat // v = cstL45 5 28 596143 496097 396051 296006 195959 95914 fun cs =>
    chainC4 true 0 5 cs 28 (fldAt 0 166920043 xC7C2r.val) (fldAt 0 166920043 xC7C2i.val) fun re4 im4 wr4 wi4 =>
    recB2 34305360 110894283 (true && fitW 110894283 [wr4, wi4]) (extW 280 5 28 61255 [334796, 334796] [re4, im4]) [wr4, wi4]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC7L4 : ckTop 256093926 xC7L4.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC7L5 : {v : Nat // v = cstL45 5 28 596143 496097 396051 296006 195959 95914 fun cs =>
    bodyC5 true 0 5 28 cs ⟨true, false, false, false, false, false, true, false, false, false, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true⟩
      (Pilot.Q77.wr 11) (Pilot.Q77.wr 12)
      (fldAt 34305360 110894283 xC7L4.val) (fldAt 145199643 110894283 xC7L4.val) fun ok re5 im5 =>
    natStrict (re5 &&& cs.mh7) fun r5h =>
    natStrict (im5 &&& cs.mh7) fun i5h =>
    recB2 34305360 26855920 (ok && fitW 26855920 [r5h, i5h]) (extW 280 5 28 61255 [234751, 234751] [re5, im5]) [r5h, i5h]} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC7L5 : ckTop 88017200 xC7L5.val = true := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def xC7L67 : {v : Nat // v = cstL67 5 28 596143 496097 396051 296006 195959 95914 fun cs =>
    chainC67 true 0 5 cs 28 (fldAt 0 166920043 xC7C2r.val) (fldAt 0 166920043 xC7C2i.val)
      (fldAt 34305360 110894283 xC7L4.val) (fldAt 145199643 110894283 xC7L4.val) (fldAt 34305360 26855920 xC7L5.val) (fldAt 61161280 26855920 xC7L5.val) fun F =>
    withChk 68610720 true (extW 280 5 28 61255 [134704, 134704, 34659, 34659] F)} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf
set_option maxRecDepth 8192 in
def kC7L67 : ckTop 68610720 xC7L67.val = true := by
  decide +kernel
end Pilot.Nd77
end
