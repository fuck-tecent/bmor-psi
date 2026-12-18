import Conjectures.Goldbach.AlreadFourTerm.Abc.GaussianLimits2
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M06566 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
theorem depSurj {p : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra (midCl p) A] {T : WCP.ProjH (WCP.elimInrDep dep) →₀ A} {D : ℕ}
    (h : WCP.SmBd p (midCl p) T) (hCutEqMin : ∀ I (β : WCP.inrE dep), p ^ (D + β.1.2 + 1) ≤ WCP.domDeg p I β → T I = 0) {N : ℝ}
    (hN : N ≤ p) : Nonempty (WittDualLift p T D N) := by
  obtain ⟨π, e, hd, hl⟩ := WCP.liftE5 p dep (midCl p)
  obtain ⟨ϱ, ν, hν⟩ := hl A D T h hCutEqMin
  obtain ⟨μ, hμ⟩ := RestrictRight.existsMvPoly_2 (K := midCl p) ν fun β β' => RestrictRight.commute9 h (hν.intMem β) (hν.intMem β')
  obtain ⟨b, hb⟩ := RestrictRight.smEqMap (π N) {a | WCP.finsuppWt p 1 a < N} (hd.surj N hN)
    ((hd.ker N hN).trans (congrArg (MvPolynomial.restrictSupport _) (Set.ext fun a => (not_lt (b := N)).symm)))
  exact ⟨⟨π, e, ϱ, μ, hd, (funext hμ).symm ▸ hν, b, hb⟩⟩
theorem distLeAdd.evRange {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : FMS.{0} (midCl p)} {κ : ℝ}
    {X : MatZeroLocus p Ω j κ} {P : BindD} {D : ℕ} (m : distLeAdd X P D) (h : P.R + P.Δ + 3 ≤ p) (I : WCP.ProjH (elimInrDep j)) (β : B)
    (hI : p ^ (D + j β + 1) ≤ WCP.domDeg p I β) : m.a.T I = 0 := by
  refine RestrictRight.fEqZero5 m.a.G fun d => ?_
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have zero : m.a.G.π (d + WCP.domDeg p I) = 0 := by
    by_contra hNeA
    have top := m.top _ hNeA β
    have low : (p : ℝ) ^ (D + j β + 1) ≤ ((d + WCP.domDeg p I) β : ℕ) := by exact_mod_cast hI.trans (Nat.le_add_left _ _)
    rw [comapA, div_le_iff₀ (by positivity)] at top
    rw [pow_succ'] at low
    have := le_of_mul_le_mul_right (low.trans top) (by positivity)
    linarith
  rw [m.a.hMulEqAdd_2, zero, zero_mul]
namespace SrCan
variable (S : SrCan dep)
abbrev comapA (d : WCP.inrE dep → ℕ) (β : WCP.inrE dep) : ℝ := WittGeo.comapA S.p (fIff dep) S.ddA d β
private theorem cardDepLe : S.P.ε ≤ 1 / 100 := by
  have h : (0 : ℝ) ≤ Fintype.card (WCP.inrE dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  linarith [S.ok.cardDepLe]
private theorem valuePos_163 : 0 < S.P.Δ := pos_of_mul_pos_left (by linarith [S.ok.facBd]) S.ok.ε_pos.le
private theorem castPosOutLt : (0 : ℝ) < S.p := Nat.cast_pos.2 S.hp.out.pos
theorem valPos7 : 0 < S.P.N := pos_of_mul_pos_left (by linarith [S.ok.variableChangeEq, S.valuePos_163]) S.ok.ε_pos.le
theorem factorialBoundValuePosLe : 8 ≤ S.P.Δ := by nlinarith [S.ok.facBd, S.cardDepLe, S.valuePos_163]
theorem cutValuePosLe : S.P.N ≤ S.p := by linarith [S.ok.hMulBound_2, S.cut, S.valuePos_163, S.valPos7]
theorem valuePos_41 : 0 < S.elimInrDep_6 := Finset.prod_pos fun _ _ => pow_pos S.castPosOutLt _
theorem diffEventuallySubsetLe : S.X.smMat5 S.P ≤ S.X.psIdl S.P := by
  refine S.X.C.cellBd (S.P.msSetSr.diff S.P.msSetSr2) S.P.msSetSr3
    (LE.le.eventuallySubset fun ω ⟨hM, hg⟩ => ⟨hM, ?_⟩)
  by_contra hO
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hO
  refine hg ⟨fun β => ⟨(hM β).1, hO.1 β⟩, fun β => ⟨(hM β).2, ?_⟩⟩
  have := Finset.single_le_sum (f := fun β => (ω β).2) (fun β _ => (hM β).2) (Finset.mem_univ β)
  linarith [hO.2, S.ok.hMulBound_2, S.valPos7]
theorem interSubsetLeftEventuallyLELe : S.X.psIdl S.P ≤ S.X.M S.P :=
  S.X.C.cellBd S.P.msSetSr3 S.P.msSetSr Set.inter_subset_left.eventuallySubset
private theorem depEq_61 : S.P.sr28 \ S.P.sr50 = S.P.subringAux_55 (coeffCond (WCP.inrE dep) S.P.N) := by
  ext ω
  simp only [BindD.sr50, BindD.sr28, BindD.subringAux_55, BindD.sr49, coeffCond, CoeffEvalH, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union,
    Set.mem_ofPred_eq, Pi.zero_apply, zero_mul, Finset.sum_const_zero, le_refl, and_true]
  constructor
  · rintro ⟨hM, hO⟩
    have hO' := fun h => hO ⟨hM, h⟩
    exact ⟨fun β => ⟨(hM β).1, not_le.1 fun h => hO' (.inl ⟨β, h⟩)⟩, fun β => (hM β).2, not_le.1 fun h => hO' (.inr h)⟩
  · rintro ⟨hvAux, hx, hN⟩
    refine ⟨fun β => ⟨(hvAux β).1, hx β⟩, ?_⟩
    rintro ⟨-, ⟨β, h⟩ | h⟩
    · exact (hvAux β).2.not_ge h
    · exact hN.not_ge h
theorem analyticAtEqDep : S.X.analyticAtA S.P = (exCastSubmat (fIff dep) S.κ).real (S.P.subringAux_55 (coeffCond (WCP.inrE dep) S.P.N)) := by
  rw [← S.depEq_61, measureReal_sdiff (s₂ := S.P.sr50) Set.inter_subset_left S.P.msSetSr3, MatZeroLocus.analyticAtA, RLat.rel,
    inf_eq_right.2 S.interSubsetLeftEventuallyLELe, MatZeroLocus.M, MatZeroLocus.psIdl, S.X.C.hCellEqReal _ S.P.msSetSr,
    S.X.C.hCellEqReal _ S.P.msSetSr3, S.X.law]
theorem analyticAtLeCard : |S.X.analyticAtA S.P - S.P.r * volume.real (coeffCond (WCP.inrE dep) S.P.N)| ≤
    10 * Fintype.card (WCP.inrE dep) * S.P.ε * (S.P.r * volume.real (coeffCond (WCP.inrE dep) S.P.N)) := by
  rw [S.analyticAtEqDep]
  refine S.ok.hMulBound_9 _ (measurableSetAux_3 _ _ _) fun x hx β => ⟨(singleLeSumMemUnivMem _ _ _ x hx β).1, ?_⟩
  linarith [(singleLeSumMemUnivMem _ _ _ x hx β).2, S.valPos7]
private theorem volumeLeAnalyticAt_3 : S.P.r * volume.real (coeffCond (WCP.inrE dep) S.P.N) ≤ 2 * S.X.analyticAtA S.P := by
  have h := (abs_le.1 S.analyticAtLeCard).1
  have hvAux := (mul_pos S.ok.r_pos (volumePos (B := WCP.inrE dep) S.valPos7)).le
  have hε : 10 * Fintype.card (WCP.inrE dep) * S.P.ε ≤ 1 / 2 := by linarith [S.ok.cardDepLe, S.ok.ε_pos]
  linarith [mul_le_mul_of_nonneg_right hε hvAux]
theorem analyticAtPos : 0 < S.X.analyticAtA S.P := by
  linarith [S.volumeLeAnalyticAt_3, mul_pos S.ok.r_pos (volumePos (B := WCP.inrE dep) S.valPos7)]
theorem cardLeAnalyticAt_2 : S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep) ≤ 2 * S.X.analyticAtA S.P := by
  refine (mul_le_mul_of_nonneg_left (le_trans ?_ (cardLeVolume S.valPos7)) S.ok.r_pos.le).trans S.volumeLeAnalyticAt_3
  rcases Nat.eq_zero_or_pos (Fintype.card (WCP.inrE dep)) with h | h
  · rw [h, pow_zero, pow_zero]
  · refine pow_le_pow_left₀ S.valuePos_163.le ?_ _
    have hε : S.P.ε * Fintype.card (WCP.inrE dep) ≤ 1 := by nlinarith [S.ok.cardDepLe, S.ok.ε_pos, Nat.cast_pos (α := ℝ).2 h]
    rw [le_div_iff₀ (Nat.cast_pos.2 h), S.ok.variableChangeEq]
    nlinarith [S.valPos7]
theorem toCMemIntegralBound {t d : WCP.inrE dep → ℕ} : d ∈ S.intBd t ↔
    ∀ β, t β / (S.p : ℝ) ^ β.1.2 ≤ S.comapA d β ∧ S.comapA d β < (t β + 1) / (S.p : ℝ) ^ β.1.2 := by
  refine forall_congr' fun β => ?_
  have hD : (0 : ℝ) < S.p ^ S.ddA := pow_pos S.castPosOutLt _
  have hj : (0 : ℝ) < S.p ^ β.1.2 := pow_pos S.castPosOutLt _
  have e : S.comapA d β = d β / S.p ^ S.ddA / S.p ^ β.1.2 := by rw [div_div, ← pow_add]; rfl
  rw [e, div_le_div_iff_of_pos_right hj, div_lt_div_iff_of_pos_right hj, le_div_iff₀ hD, div_lt_iff₀ hD]
  norm_cast
  rw [← Nat.le_div_iff_mul_le (pow_pos S.hp.out.pos _), ← Nat.div_lt_iff_lt_mul (pow_pos S.hp.out.pos _)]
  omega
theorem integralBoundIff_8 {t d : WCP.inrE dep → ℕ} (s : WCP.inrE dep → ℕ) : d + S.p ^ S.ddA • s ∈ S.intBd (t + s) ↔ d ∈ S.intBd t := by
  refine forall_congr' fun β => ?_
  rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.add_mul_div_left _ _ (pow_pos S.hp.out.pos _),
    Nat.add_right_cancel_iff]
private theorem tEq_25 {t t' d : WCP.inrE dep → ℕ} (h : d ∈ S.intBd t) (h' : d ∈ S.intBd t') : t = t' :=
  funext fun β => (h β).symm.trans (h' β)
theorem cardLeLift : S.m.a.G.midFldGt {d | S.P.N + Fintype.card (WCP.inrE dep) * (S.P.Δ + 2) ≤ ∑ β, S.comapA d β} ≤
    S.m.lift (S.X.psIdl S.P) := by
  refine S.m.a.G.coordLeZero fun d hd => (S.m.liftBound_2 d).trans (S.m.mono ?_)
  have measGt : MeasurableSet {ω : srA (WCP.inrE dep) | ∀ β, |S.P.y ω β - S.comapA d β| ≤ 2} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun β => measurableSet_le
      ((((measurable_pi_apply β).comp S.P.msSr).sub_const _).abs) measurable_const
  refine S.X.C.cellBd (S.P.msSetSr2.inter measGt) S.P.msSetSr3 (LE.le.eventuallySubset ?_)
  rintro ω ⟨⟨hvAux, hx⟩, hy⟩
  refine ⟨fun β => ⟨(hvAux β).1, (hx β).1⟩, .inr ?_⟩
  have one : ∀ β, S.comapA d β ≤ (ω β).2 + (S.P.Δ + 2) := fun β => by
    have h₁ : S.P.A ≤ (ω β).1 + (ω β).2 := (hvAux β).1
    have h₂ : -2 ≤ S.P.A + S.P.Δ - (ω β).1 - S.comapA d β := (abs_le.1 (hy β)).1
    linarith
  have all := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at all
  exact le_of_add_le_add_right (le_trans hd all)
theorem liftLeCard_2 : S.m.lift (S.X.psIdl S.P) ≤ S.m.a.G.midFldGt {d | S.P.N - 2 * Fintype.card (WCP.inrE dep) ≤ ∑ β, S.comapA d β} := by
  refine (S.m.liftLeComap _ S.P.msSetSr3).trans (S.m.a.G.sSubLe ?_)
  rintro d ⟨ω, ⟨⟨-, hO⟩, hvAux, -⟩, hy⟩ -
  have hN : S.P.N ≤ ∑ β, (ω β).2 := hO.resolve_left fun ⟨β, h⟩ => (hvAux β).2.not_ge h
  have one : ∀ β, (ω β).2 ≤ S.comapA d β + 2 := fun β => by
    have h₁ : (ω β).1 + (ω β).2 < S.P.A + S.P.Δ := (hvAux β).2
    have h₂ : S.P.A + S.P.Δ - (ω β).1 - S.comapA d β ≤ 2 := (abs_le.1 (hy β)).2
    linarith
  have all := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at all
  change S.P.N - 2 * Fintype.card (WCP.inrE dep) ≤ ∑ β, S.comapA d β
  linarith only [hN, all]
variable {S}
theorem MatAlg.mul {s s' : WCP.inrE dep → ℕ} {f g} (h : S.MatAlg s f) (h' : S.MatAlg s' g) : S.MatAlg (s + s') (f * g) :=
  fun d => by rw [mul_assoc, h', ← mul_assoc, h, mul_assoc, add_assoc, ← smul_add, add_comm s' s]
theorem MatAlg.oneLeVal {s : WCP.inrE dep → ℕ} {f} (h : S.MatAlg s f) (t : WCP.inrE dep → ℕ) :
    (S.oneLeVal t).sub3 f ≤ S.oneLeVal (t + s) :=
  RestrictRight.hneSuppLe _ h fun _ hd => (S.integralBoundIff_8 s).2 hd
theorem submodSpanInduction_10 {s : WCP.ProjH dep} {f} (h : f ∈ WCP.sm196 S.p (midCl S.p) S.ddA S.m.a.T s) : S.MatAlg s f := by
  intro d
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    rw [← show WCP.domDeg S.p I = S.p ^ S.ddA • (s : WCP.inrE dep → ℕ) from funext hI]
    exact S.m.a.hMulEqAdd_2 I d
  | zero => rw [zero_mul, mul_zero]
  | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
  | smul c x _ hx => rw [smul_mul_assoc, mul_smul_comm, hx]
private theorem matrixAux_225 : S.MatAlg 0 1 := fun d => by rw [smul_zero, add_zero, one_mul, mul_one]
private theorem MatAlg.pow {s : WCP.inrE dep → ℕ} {f} (h : S.MatAlg s f) (n : ℕ) : S.MatAlg (n • s) (f ^ n) := by
  induction n with
  | zero => rw [zero_smul, pow_zero]; exact matrixAux_225
  | succ n ih => rw [succ_nsmul, pow_succ]; exact ih.mul h
private theorem MatAlg.integralBoundEqZero {s a : WCP.inrE dep → ℕ} {f} (h : S.MatAlg s f) (hNeA : s ≠ a) (t : WCP.inrE dep → ℕ) :
    S.m.a.G.degMinpoly (S.intBd (t + a)) * f * S.m.a.G.degMinpoly (S.intBd t) = 0 :=
  RestrictRight.mulEqZero13 _ h fun _ hd hd' =>
    hNeA (add_left_cancel (S.tEq_25 ((S.integralBoundIff_8 s).2 hd) hd'))
variable (S)
theorem mvPolyMonom_2 (a : WCP.ProjH dep) : S.MatAlg a (S.h.μ (MvPolynomial.monomial a 1)) := by
  induction a using Finsupp.induction with
  | zero => exact (map_one S.h.μ).symm ▸ matrixAux_225
  | single_add β n a _ _ ih =>
    rw [add_comm, MvPolynomial.monomial_add_single, map_mul, map_pow, Finsupp.coe_add, ← Finsupp.smul_single_one,
      Finsupp.coe_smul]
    exact ih.mul ((submodSpanInduction_10 (S.h.lift.intMem β)).pow n)
theorem depSubmod_2 {Q : (WCP.inrE dep → ℕ) → Prop} {f} (h : f ∈ WCP.iteratedPreimage S.p (midCl S.p) (dep := WCP.elimInrDep dep) S.m.a.T Q)
    (H : Set (WCP.inrE dep → ℕ)) :
    (S.m.a.G.midFldGt H).sub3 f ≤ S.m.a.G.midFldGt {d | ∃ d' ∈ H, ∃ w, Q w ∧ d = d' + w} := by
  refine (Submodule.span_le (p := RestrictRight.submSubalgEnd _ _)).2 ?_ h
  rintro _ ⟨I, hI, rfl⟩
  exact RestrictRight.hneSuppLe _ (S.m.a.hMulEqAdd_2 I) fun d hd => ⟨d, hd, _, hI, rfl⟩
private theorem lead (a : WCP.ProjH dep) {U : Submodule (midCl S.p) S.m.N.toSMS.saEnd}
    (hU : ∀ s : WCP.ProjH dep, (∀ ω, WCP.finsuppWt S.p ω s = WCP.finsuppWt S.p ω a) → WCP.affHt S.p a < WCP.affHt S.p s →
      ∀ f, S.MatAlg s f → f ∈ U) :
    S.h.ϱ (MvPolynomial.monomial a 1) - S.h.μ (MvPolynomial.monomial a 1) ∈ U := by
  have h := S.h.lift.lead a Finset.univ.toList (Finset.nodup_toList _) fun β => by simp
  rw [← RestrictRight.monomialEqUniv] at h
  refine (iSup₂_le fun s hs f hf => hU s (RestrictRight.finsuppWtE hs.1) hs.2 f (submodSpanInduction_10 hf) : _ ≤ U) h
theorem mvPolyLeDep (a : WCP.ProjH dep) (t : WCP.inrE dep → ℕ) : (S.oneLeVal t).sub3 (S.h.ϱ (MvPolynomial.monomial a 1)) ≤
    S.m.a.G.midFldGt {d | ∃ s : WCP.ProjH dep, (∀ ω, WCP.finsuppWt S.p ω s = WCP.finsuppWt S.p ω a) ∧ d ∈ S.intBd (t + s)} := by
  have one : ∀ s : WCP.ProjH dep, (∀ ω, WCP.finsuppWt S.p ω s = WCP.finsuppWt S.p ω a) → ∀ f, S.MatAlg s f → f ∈ RestrictRight.submSubalgEnd (S.oneLeVal t)
      (S.m.a.G.midFldGt {d | ∃ s : WCP.ProjH dep, (∀ ω, WCP.finsuppWt S.p ω s = WCP.finsuppWt S.p ω a) ∧ d ∈ S.intBd (t + s)}) :=
    fun s hs f hf => (hf.oneLeVal t).trans (S.m.a.G.sSubLe fun d hd _ => ⟨s, hs, hd⟩)
  exact (Submodule.sub_mem_iff_left _ (one a (fun _ => rfl) _ (S.mvPolyMonom_2 a))).1 (S.lead a fun s hs _ => one s hs)
theorem integralBoundEqMvPoly (a : WCP.ProjH dep) (t : WCP.inrE dep → ℕ) :
    S.m.a.G.degMinpoly (S.intBd (t + a)) * S.h.ϱ (MvPolynomial.monomial a 1) * S.m.a.G.degMinpoly (S.intBd t) =
      S.h.μ (MvPolynomial.monomial a 1) * S.m.a.G.degMinpoly (S.intBd t) := by
  have h := S.lead a (U := RestrictRight.sm89 (S.m.a.G.degMinpoly (S.intBd (t + a))) (S.m.a.G.degMinpoly (S.intBd t)))
    fun s _ hs f hf => hf.integralBoundEqZero (fun e => hs.ne (by rw [DFunLike.coe_injective e])) t
  rw [RestrictRight.submodIffMul_2, mul_sub, sub_mul, sub_eq_zero] at h
  exact h.trans (RestrictRight.mul224 _ (S.mvPolyMonom_2 a) fun _ hd => (S.integralBoundIff_8 a).2 hd)
theorem integralBoundEqZero_3 {a a' : WCP.ProjH dep} (hNeA : a' ≠ a) (h : WCP.affHt S.p a ≤ WCP.affHt S.p a') (t : WCP.inrE dep → ℕ) :
    S.m.a.G.degMinpoly (S.intBd (t + a)) * S.h.ϱ (MvPolynomial.monomial a' 1) * S.m.a.G.degMinpoly (S.intBd t) = 0 := by
  have one : ∀ s : WCP.ProjH dep, s ≠ a → ∀ f, S.MatAlg s f →
      f ∈ RestrictRight.sm89 (S.m.a.G.degMinpoly (S.intBd (t + a))) (S.m.a.G.degMinpoly (S.intBd t)) :=
    fun s hs f hf => hf.integralBoundEqZero (fun e => hs (DFunLike.coe_injective e)) t
  exact (Submodule.sub_mem_iff_left _ (one a' hNeA _ (S.mvPolyMonom_2 a'))).1
    (S.lead a' fun s _ hs => one s fun e => (h.trans_lt hs).ne (by rw [e]))
private def top : WCP.ProjH dep := Finsupp.equivFunOnFinite.symm fun β => S.p ^ β.1.2 * S.submodAux_35
private theorem idealEqRH : S.cardEqLinMap = Sub.sub18 (S.h.μ (MvPolynomial.monomial S.top 1)) ⊥ := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  rfl
theorem subBound_14 {a : WCP.ProjH dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.submodAux_35) :
    Sub.sub18 (S.h.μ (MvPolynomial.monomial a 1)) ⊥ ≤ S.cardEqLinMap := by
  have e : (MvPolynomial.monomial S.top 1 : WCP.psIdl (midCl S.p) dep) =
      MvPolynomial.monomial (S.top - a) 1 * MvPolynomial.monomial a 1 := by
    rw [MvPolynomial.monomial_mul_monomial, one_mul, tsub_add_cancel_of_le (show a ≤ S.top from h)]
  rw [S.idealEqRH, e, map_mul, ← (Sub.galConnectionSub _).le_iff_le, Sub.mul15,
    le_bot_iff.1 ((Sub.galConnectionSub _).l_u_le ⊥), Sub.subEqBot5]
theorem sub79 : S.m.a.G.IsLocalIdeal S.cardEqLinMap := S.idealEqRH ▸ S.m.a.G.sub79 (S.mvPolyMonom_2 S.top)
end SrCan
end APF.PPM.WittGeo
end
end
/- P.M19143 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo.ProbabilityMin
open FMS SMS
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
omit [DecidableEq ι] in
theorem ptsIff {p : ℕ} {N : ℝ} {a : WCP.ProjH dep} :
    a ∈ pts (fun β : WCP.inrE dep => (p : ℝ) ^ β.1.2) 0 0 N ↔ WCP.finsuppWt p 1 a < N := by
  rw [sum100]
  refine ⟨fun h => h.2.1, fun h => ⟨fun β => by positivity, h, ?_⟩⟩
  simp
theorem coeffCondEq {B : Type} [Fintype B] {c : ℝ} (hc : 0 ≤ c) (N : ℝ) : CoeffEvalH (0 : B → ℝ) c N = coeffCond B N := by
  ext x
  simp [coeffCond, CoeffEvalH, hc]
variable (S : SrCan dep)
theorem oneLeLam (β : WCP.inrE dep) : (1 : ℝ) ≤ (S.p : ℝ) ^ β.1.2 :=
  one_le_pow₀ (Nat.one_le_cast.2 S.hp.out.pos)
theorem oneBound_44 : S.P.ε ≤ 1 := by
  have h := S.ok.cardDepLe
  have hb : (0 : ℝ) ≤ Fintype.card (WCP.inrE dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  nlinarith [S.ok.ε_pos]
theorem cardBound_79 : Fintype.card (WCP.inrE dep) * S.P.ε ≤ 1 / 100 := by
  nlinarith [S.ok.cardDepLe, S.ok.ε_pos]
theorem volumeLeAnalyticAt : S.P.r * volume.real (coeffCond (WCP.inrE dep) S.P.N) ≤ 2 * S.X.analyticAtA S.P := by
  have h := (abs_le.1 S.analyticAtLeCard).1
  have h₀ : 0 ≤ S.P.r * volume.real (coeffCond (WCP.inrE dep) S.P.N) := mul_nonneg S.ok.r_pos.le measureReal_nonneg
  have h₁ := mul_le_mul_of_nonneg_right (cardBound_79 S) h₀
  nlinarith
theorem depNonneg (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : SrCan dep,
    S.elimInrDep_6 * volume.real (coeffCond (WCP.inrE dep) S.P.N) ≤
        (pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard ∧
      ((pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard : ℝ) ≤
        S.elimInrDep_6 * ((1 + C * S.P.ε) * volume.real (coeffCond (WCP.inrE dep) S.P.N)) := by
  obtain ⟨C, hC, evalBd⟩ := volumeBound_2 (WCP.inrE dep)
  set b : ℝ := ((Fintype.card (WCP.inrE dep) : ℕ) : ℝ)
  have hb0Aux : 0 ≤ b := Nat.cast_nonneg _
  refine ⟨C * b, mul_nonneg hC hb0Aux, fun S => ⟨volumeLePts (oneLeLam S) (fun _ => le_rfl) 0 _, ?_⟩⟩
  have hN := S.valPos7
  have hΔ : 8 ≤ S.P.ε * S.P.N := S.ok.variableChangeEq ▸ S.factorialBoundValuePosLe
  have isIntAdj72 : b / S.P.N ≤ b * S.P.ε := by
    rw [div_le_iff₀ hN]
    nlinarith
  have hCardEqBy_51 : b ≤ S.P.N := by
    have := (div_le_iff₀ hN).1 (isIntAdj72.trans (cardBound_79 S))
    linarith
  refine (ptsLeVolume (oneLeLam S) (τ := 0) (fun _ => ⟨le_rfl, zero_le_one⟩) 0 _).trans ?_
  rw [coeffCondEq (by positivity)]
  refine mul_le_mul_of_nonneg_left ((evalBd _ _ hN hb0Aux hCardEqBy_51).1.trans ?_) S.valuePos_41.le
  rw [mul_assoc]
  gcongr
theorem depNonneg_2 (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ S : SrCan dep, ∃ V' : ℝ,
    S.elimInrDep_6 * V' ≤ (pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) 0 0
        (S.P.N - 4 * Fintype.card (WCP.inrE dep) * S.P.Δ)).ncard ∧ 0 ≤ V' ∧
      V' ≤ volume.real (coeffCond (WCP.inrE dep) S.P.N) ∧ (1 - C * S.P.ε) * volume.real (coeffCond (WCP.inrE dep) S.P.N) ≤ V' := by
  obtain ⟨C, hC, evalBd⟩ := volumeBound_2 (WCP.inrE dep)
  set b : ℝ := ((Fintype.card (WCP.inrE dep) : ℕ) : ℝ)
  have hb0Aux : 0 ≤ b := Nat.cast_nonneg _
  refine ⟨C * (8 * b), by positivity, fun S => ?_⟩
  set s := 4 * b * S.P.Δ with hs
  have hN := S.valPos7
  have hε := S.ok.ε_pos
  have hs' : s = 4 * (b * S.P.ε) * S.P.N := by rw [hs, S.ok.variableChangeEq]; ring
  have hs0 : 0 ≤ s := by rw [hs']; positivity
  have hsN : s ≤ S.P.N / 2 := by rw [hs']; nlinarith [cardBound_79 S]
  have hN' : 0 < S.P.N - s := by linarith
  have hle : volume.real (coeffCond (WCP.inrE dep) (S.P.N - s)) ≤ volume.real (coeffCond (WCP.inrE dep) S.P.N) :=
    volumeBound le_rfl (by linarith)
  refine ⟨volume.real (coeffCond (WCP.inrE dep) (S.P.N - s)), volumeLePts (oneLeLam S) (fun _ => le_rfl) 0 _,
    measureReal_nonneg, hle, ?_⟩
  have h := (evalBd _ s hN' hs0 (by linarith)).1
  rw [sub_add_cancel] at h
  have hq : s / (S.P.N - s) ≤ 8 * b * S.P.ε := by
    rw [div_le_iff₀ hN']
    have : 8 * b * S.P.ε * (S.P.N / 2) ≤ 8 * b * S.P.ε * (S.P.N - s) := by gcongr; linarith
    linarith
  have h' : C * (s / (S.P.N - s)) * volume.real (coeffCond (WCP.inrE dep) (S.P.N - s)) ≤
      C * (8 * b * S.P.ε) * volume.real (coeffCond (WCP.inrE dep) S.P.N) := by gcongr
  linarith
end APF.PPM.WittGeo.ProbabilityMin
end
end
/- P.M30928 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo.ProbabilityMin
open FMS SMS
section CMS
variable {K : Type} [Field K] {M : FMS.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]
theorem galoisConnectionSub_3 (t : Matrix κ ι M.toSMS.saEnd) :
    GaloisConnection (Sub.sub34 t : M.Sub ι → M.Sub κ) (Sub.sub53 t) :=
  fun _ _ => Submodule.map_le_iff_le_comap
theorem subBound_40 (f : M.toSMS.saEnd) {A F : M.Sub ι} (h : F ≤ Sub.sub18 f ⊥) :
    rank (A.sub3 f : M.Sub ι) + rank F ≤ rank (A ⊔ F) := by
  rw [sub6 f (A ⊔ F)]
  exact add_le_add (strictrank.monotone ((Sub.galConnectionSub f).monotone_l le_sup_left))
    (strictrank.monotone (le_inf le_sup_right h))
theorem subEq_41 (t : Matrix κ ι M.toSMS.saEnd) (A : M.Sub ι) (B : M.Sub κ) :
    rank (A.sub34 t ⊔ B : M.Sub κ) - rank B = rank A - rank (A ⊓ B.sub53 t) := by
  have h := congrArg ENNReal.toReal (M.rel26 t A B)
  rw [rel4, rel4, RLat.rel, RLat.rel, inf_eq_right.2 le_sup_right] at h
  exact h
theorem singleSubLe (t : Matrix Unit ι M.toSMS.saEnd) (U : M.Sub Unit) (i : ι) :
    U.sub3 (t () i) ≤ (U.pow ι).sub34 t := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨Pi.single i (x ()), Sub.evalSm3.2 fun k => ?_, funext fun _ => ?_⟩
  · rcases eq_or_ne k i with rfl | hk
    · simpa using hx
    · rw [Pi.single_eq_of_ne hk]
      exact U.1.zero_mem
  · rw [sum15, Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk, map_zero]) (by simp),
      Pi.single_eq_same]
    rfl
end CMS
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : SrCan dep) (t : WCP.inrE dep → ℕ)
theorem subEq_155 (f : S.m.N.toSMS.saEnd) :
    (S.oneLeVal t).sub3 f = Sub.sub3 (f * S.m.a.G.degMinpoly (S.intBd t)) ⊤ := (Sub.mul15 _ _ _).symm
theorem subLeMvPoly {a : WCP.ProjH dep} (h : ∀ β, a β ≤ S.p ^ β.1.2 * S.submodAux_35) :
    rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap) ≤
      rank (((S.oneLeVal t).sub3 (S.h.ϱ (MvPolynomial.monomial a 1))).sub3 (S.m.a.G.degMinpoly (S.intBd (t + a)))) := by
  rw [← Sub.mul15, subEq_155, S.integralBoundEqMvPoly, ← subEq_155]
  have h₁ := sub6 (S.h.μ (MvPolynomial.monomial a 1)) (S.oneLeVal t)
  have h₂ := strictrank.monotone (inf_le_inf_left (S.oneLeVal t) (S.subBound_14 h))
  linarith
theorem cardLeSup (𝒜 : Finset (WCP.ProjH dep)) (h : ∀ a ∈ 𝒜, ∀ β, a β ≤ S.p ^ β.1.2 * S.submodAux_35) :
    𝒜.card * (rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap)) ≤
      rank (𝒜.sup fun a => (S.oneLeVal t).sub3 (S.h.ϱ (MvPolynomial.monomial a 1))) := by
  classical
  induction 𝒜 using Finset.induction_on_min_value (WCP.affHt (dep := dep) S.p) with
  | empty => simp [FMS.rank_bot]
  | insert a s hasAux hminAux ih =>
    have kill : (s.sup fun a' => (S.oneLeVal t).sub3 (S.h.ϱ (MvPolynomial.monomial a' 1))) ≤
        Sub.sub18 (S.m.a.G.degMinpoly (S.intBd (t + a))) ⊥ := Finset.sup_le fun a' ha' => (Sub.galConnectionSub _ _ _).1 <| by
      rw [← Sub.mul15, subEq_155, S.integralBoundEqZero_3 (ne_of_mem_of_not_mem ha' hasAux) (hminAux a' ha'), Sub.botE]
    have h₁ := subBound_40 (A := (S.oneLeVal t).sub3 (S.h.ϱ (MvPolynomial.monomial a 1))) _ kill
    have h₂ := subLeMvPoly S t (h a (Finset.mem_insert_self a s))
    have h₃ := ih fun a' ha' => h a' (Finset.mem_insert_of_mem ha')
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hasAux, Nat.cast_succ]
    linarith
theorem mvPolyLeComap (ht : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ) {a : WCP.ProjH dep}
    (ha : WCP.finsuppWt S.p 1 a < S.P.N - 4 * Fintype.card (WCP.inrE dep) * S.P.Δ) :
    (S.oneLeVal t).sub3 (S.h.ϱ (MvPolynomial.monomial a 1)) ≤
      S.m.a.G.midFldGt {d | ∑ β, S.comapA d β < S.P.N - 2 * Fintype.card (WCP.inrE dep)} := by
  refine (S.mvPolyLeDep a t).trans (S.m.a.G.sSubLe ?_)
  rintro d ⟨s, hs, hd⟩ -
  have one : ∀ β, S.comapA d β ≤ s β / (S.p : ℝ) ^ β.1.2 + (3 * S.P.Δ + 1) := fun β => by
    have h₁ := (S.toCMemIntegralBound.1 hd β).2
    have h₂ : 1 / (S.p : ℝ) ^ β.1.2 ≤ 1 := div_le_self zero_le_one (oneLeLam S β)
    rw [Pi.add_apply, Nat.cast_add, add_div, add_div] at h₁
    linarith [ht β]
  have sum := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_add_distrib, ← sum100, hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at sum
  have hb : (Fintype.card (WCP.inrE dep) : ℝ) * 8 ≤ Fintype.card (WCP.inrE dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left S.factorialBoundValuePosLe (Nat.cast_nonneg _)
  have hb0Aux : (0 : ℝ) ≤ Fintype.card (WCP.inrE dep) := Nat.cast_nonneg _
  change (∑ β, S.comapA d β) < S.P.N - 2 * Fintype.card (WCP.inrE dep)
  linarith
theorem ptsLeMatrixDep (ht : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ) :
    (pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) 0 0 (S.P.N - 4 * Fintype.card (WCP.inrE dep) * S.P.Δ)).ncard *
        (rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap)) + rank (S.m.lift (S.X.psIdl S.P)) ≤
      rank (((S.oneLeVal t).pow _).sub34 S.matDep2 ⊔ S.m.lift (S.X.psIdl S.P) : S.m.N.Sub Unit) := by
  have fin := pts_2 (oneLeLam S) 0 0 (S.P.N - 4 * Fintype.card (WCP.inrE dep) * S.P.Δ)
  have cardBd2 : 0 ≤ 4 * Fintype.card (WCP.inrE dep) * S.P.Δ := by have := S.factorialBoundValuePosLe; positivity
  have small : ∀ a ∈ fin.toFinset, ∀ β, a β ≤ S.p ^ β.1.2 * S.submodAux_35 := fun a ha β => by
    have h₁ := (singleLeSumMemUnivMem _ _ _ _ (fin.mem_toFinset.1 ha) β).2
    rw [div_le_iff₀' (zero_lt_one.trans_le (oneLeLam S β))] at h₁
    have h₂ : S.P.N - 4 * Fintype.card (WCP.inrE dep) * S.P.Δ ≤ S.submodAux_35 := (sub_le_self _ cardBd2).trans (Nat.le_ceil _)
    exact_mod_cast h₁.trans (mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans (oneLeLam S β)))
  have lead := cardLeSup S t _ small
  set F := fin.toFinset.sup fun a => (S.oneLeVal t).sub3 (S.h.ϱ (MvPolynomial.monomial a 1))
  have inside : F ≤ ((S.oneLeVal t).pow _).sub34 S.matDep2 := Finset.sup_le fun a ha =>
    singleSubLe S.matDep2 _ ⟨a, (ptsIff.1 (fin.mem_toFinset.1 ha)).trans_le (by linarith)⟩
  have opTgt := Finset.sup_le fun a ha => mvPolyLeComap S t ht (ptsIff.1 (fin.mem_toFinset.1 ha))
  have mat15 : F ⊓ S.m.lift (S.X.psIdl S.P) = ⊥ := bot_unique <| by
    refine (inf_le_inf opTgt S.liftLeCard_2).trans ?_
    rw [← SASupp.inter3, ← S.m.a.G.emptyEqBot]
    exact S.m.a.G.sSubLe fun d hd _ => lt_irrefl _ (lt_of_lt_of_le (α := ℝ) hd.1 hd.2)
  have add := rankinf F (S.m.lift (S.X.psIdl S.P))
  have mono := strictrank.monotone (sup_le_sup_right inside (S.m.lift (S.X.psIdl S.P)))
  rw [mat15, FMS.rank_bot] at add
  rw [Set.ncard_eq_toFinset_card _ fin]
  linarith
end APF.PPM.WittGeo.ProbabilityMin
end
end
/- P.M69628 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
namespace SrCan
variable (S : SrCan dep) (t : WCP.inrE dep → ℕ)
theorem liftInfMatrixDepEq (Z : S.Ω.Sub Unit) {Z' : S.Ω.Sub Unit} (h : S.X.psIdl S.P ≤ Z') :
    S.existsAlgIndepOnInjective t (Z ⊓ Z') = S.existsAlgIndepOnInjective t Z ⊓ S.existsAlgIndepOnInjective t Z' := by
  rw [existsAlgIndepOnInjective, S.m.lift_inf Z Z' (S.diffEventuallySubsetLe.trans h), (ProbabilityMin.galoisConnectionSub_3 S.matDep2).u_inf, inf_inf_distrib_left]
  rfl
theorem cardEqPts : (Fintype.card (toLexA S.p dep S.P.N) : ℝ) =
    (pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) 0 0 S.P.N).ncard := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
  exact congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun _ => ProbabilityMin.ptsIff.symm))
private theorem GeneralPositionA.valNonneg3 {S : SrCan dep} {t : WCP.inrE dep → ℕ} {C₀ : ℝ} (h : S.GeneralPositionA t C₀) : 0 ≤ C₀ :=
  nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h.mass) S.ok.r_pos) S.ok.ε_pos
private theorem subLeLift {Z : S.Ω.Sub Unit} (h : S.X.psIdl S.P ≤ Z) :
    rank (Z ⊓ S.X.M S.P) - rank (S.X.smMat5 S.P) ≤ rank (S.m.lift Z) ∧
      rank (S.m.lift Z) ≤ rank (Z ⊓ S.X.M S.P) - rank (S.X.smMat5 S.P) + 2 * S.P.ε * S.X.analyticAtA S.P := by
  have lower := S.m.hLiftBound Z
  have upper := S.m.logLePow Z
  rw [inf_eq_right.2 (S.diffEventuallySubsetLe.trans h)] at lower upper
  have hε := S.ok.ε_pos
  have err : S.P.ε ^ 2 * (S.P.r * S.P.Δ ^ Fintype.card (WCP.inrE dep)) ≤ S.P.ε * (2 * S.X.analyticAtA S.P) :=
    mul_le_mul (by nlinarith [ProbabilityMin.oneBound_44 S]) S.cardLeAnalyticAt_2
      (mul_nonneg S.ok.r_pos.le (pow_nonneg (by linarith [S.factorialBoundValuePosLe]) _)) hε.le
  exact ⟨lower, by linarith⟩
private theorem analyticAtEqSub : S.X.analyticAtA S.P = rank (S.X.M S.P) - rank (S.X.psIdl S.P) := by
  rw [MatZeroLocus.analyticAtA, RLat.rel, inf_eq_right.2 S.interSubsetLeftEventuallyLELe]
  rfl
end SrCan
theorem disjointUnionA (dep : ι → ℕ) (C₀ : ℝ) : DepCond_6 dep fun S C => ∀ t, S.GeneralPositionA t C₀ →
    |Fintype.card (toLexA S.p dep S.P.N) * rank (S.oneLeVal t) - S.X.analyticAtA S.P| ≤ C * S.P.ε * S.X.analyticAtA S.P := by
  obtain ⟨C, hC, count⟩ := ProbabilityMin.depNonneg dep
  refine ⟨2 * (C + (1 + C) * |C₀| + 10 * Fintype.card (WCP.inrE dep)), 1, by positivity, one_pos, fun S _ t ht => ?_⟩
  obtain ⟨low, up⟩ := count S
  have hC₀ := ht.valNonneg3
  obtain ⟨m₁, m₂⟩ := abs_le.1 ht.mass
  obtain ⟨l₁, l₂⟩ := abs_le.1 S.analyticAtLeCard
  have hValBoundEq := ProbabilityMin.volumeLeAnalyticAt S
  have hε := S.ok.ε_pos
  have hε₁ := ProbabilityMin.oneBound_44 S
  have hr := S.ok.r_pos
  have hm : 0 ≤ rank (S.oneLeVal t) := ENNReal.toReal_nonneg
  rw [abs_of_nonneg hC₀, S.cardEqPts]
  set V := volume.real (coeffCond (WCP.inrE dep) S.P.N)
  have hV : 0 ≤ V := measureReal_nonneg
  set E := S.P.ε * (S.P.r * V) with hE
  have hE0 : 0 ≤ E := by positivity
  have lower : S.P.r * V - C₀ * E ≤ V * (S.elimInrDep_6 * rank (S.oneLeVal t)) := by
    nlinarith [mul_le_mul_of_nonneg_left m₁ hV]
  have upper : (1 + C * S.P.ε) * (V * (S.elimInrDep_6 * rank (S.oneLeVal t))) ≤ S.P.r * V + (C + (1 + C) * C₀) * E := by
    have h₁ : V * (S.elimInrDep_6 * rank (S.oneLeVal t)) ≤ S.P.r * V + C₀ * E := by nlinarith [mul_le_mul_of_nonneg_left m₂ hV]
    have h₂ : C * C₀ * E * S.P.ε ≤ C * C₀ * E := mul_le_of_le_one_right (by positivity) hε₁
    nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 1 + C * S.P.ε by positivity)]
  have scale : (C + (1 + C) * C₀ + 10 * Fintype.card (WCP.inrE dep)) * E ≤
      (C + (1 + C) * C₀ + 10 * Fintype.card (WCP.inrE dep)) * (S.P.ε * (2 * S.X.analyticAtA S.P)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hValBoundEq hε.le) (by positivity)
  have hCE : 0 ≤ (C + C * C₀) * E := by positivity
  have optionEquivLeftNeAeval := mul_le_mul_of_nonneg_right low hm
  have up' := mul_le_mul_of_nonneg_right up hm
  rw [abs_le]
  constructor <;> linarith
private theorem depCondGtGeneralPosition (dep : ι → ℕ) (C₀ : ℝ) : DepCond_6 dep fun S C => ∀ t, S.GeneralPositionA t C₀ →
    rank (⊤ : S.m.N.Sub Unit) - rank (((S.oneLeVal t).pow _).sub34 S.matDep2 ⊔ S.m.lift (S.X.psIdl S.P) : S.m.N.Sub Unit) ≤
      C * S.P.ε * S.X.analyticAtA S.P := by
  obtain ⟨C, hC, count⟩ := ProbabilityMin.depNonneg_2 dep
  refine ⟨2 * (C + 2 * |C₀| + 10 * Fintype.card (WCP.inrE dep)) + 2, 1, by positivity, one_pos, fun S _ t ht => ?_⟩
  obtain ⟨V', low, hV', V₁, V₂⟩ := count S
  have hC₀ := ht.valNonneg3
  have image := ProbabilityMin.ptsLeMatrixDep S t ht.high
  have top := (S.subLeLift (le_top (a := S.X.psIdl S.P))).2
  have bottomA := (S.subLeLift le_rfl).1
  rw [S.m.lift_top, top_inf_eq] at top
  rw [inf_eq_left.2 S.interSubsetLeftEventuallyLELe] at bottomA
  have l₂ := (abs_le.1 S.analyticAtLeCard).2
  have hValBoundEq := ProbabilityMin.volumeLeAnalyticAt S
  have hε := S.ok.ε_pos
  have hr := S.ok.r_pos
  have hmkImpl : 0 ≤ rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap) := sub_nonneg.2 (strictrank.monotone inf_le_left)
  have mk : S.P.r - 2 * C₀ * S.P.ε * S.P.r ≤ S.elimInrDep_6 * (rank (S.oneLeVal t) - rank (S.oneLeVal t ⊓ S.cardEqLinMap)) := by
    linarith [(abs_le.1 ht.mass).1, ht.ker]
  rw [abs_of_nonneg hC₀]
  set V := volume.real (coeffCond (WCP.inrE dep) S.P.N)
  have h₁ := mul_le_mul_of_nonneg_right low hmkImpl
  have h₂ := mul_le_mul_of_nonneg_left mk hV'
  have h₃ := mul_le_mul_of_nonneg_left V₂ hr.le
  have h₄ := mul_le_mul_of_nonneg_left V₁ (show 0 ≤ 2 * C₀ * S.P.ε * S.P.r by positivity)
  have scale : (C + 2 * C₀ + 10 * Fintype.card (WCP.inrE dep)) * (S.P.ε * (S.P.r * V)) ≤
      (C + 2 * C₀ + 10 * Fintype.card (WCP.inrE dep)) * (S.P.ε * (2 * S.X.analyticAtA S.P)) := by gcongr
  linarith [S.analyticAtEqSub]
theorem zBound (dep : ι → ℕ) (C₀ : ℝ) : DepCond_6 dep fun S C => ∀ t, S.GeneralPositionA t C₀ → ∀ Z, S.X.psIdl S.P ≤ Z → Z ≤ S.X.M S.P →
    |rank (S.existsAlgIndepOnInjective t Z) - (rank Z - rank (S.X.psIdl S.P))| ≤ C * S.P.ε * S.X.analyticAtA S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, tot⟩ := disjointUnionA dep C₀
  obtain ⟨C₂, ε₂, hC₂, hε₂, basAux⟩ := depCondGtGeneralPosition dep C₀
  refine ⟨C₁ + C₂ + 2, min ε₁ ε₂, by positivity, lt_min hε₁ hε₂, fun S hS t ht Z hO hM => ?_⟩
  obtain ⟨t₁, t₂⟩ := abs_le.1 (tot S (hS.trans (min_le_left ..)) t ht)
  have completionE := basAux S (hS.trans (min_le_right ..)) t ht
  have elimNeZero := ProbabilityMin.subEq_41 S.matDep2 ((S.oneLeVal t).pow _) (S.m.lift Z)
  have below := strictrank.monotone (sup_le_sup_left (S.m.mono hO) (((S.oneLeVal t).pow _).sub34 S.matDep2))
  have above := strictrank.monotone (le_top (a := ((S.oneLeVal t).pow _).sub34 S.matDep2 ⊔ S.m.lift Z))
  obtain ⟨u₁, lamSm⟩ := S.subLeLift (le_top (a := S.X.psIdl S.P))
  obtain ⟨z₁, z₂⟩ := S.subLeLift hO
  rw [S.m.lift_top, top_inf_eq] at u₁ lamSm
  rw [inf_eq_left.2 hM] at z₁ z₂
  rw [subEqCard2] at elimNeZero
  have pos : 0 ≤ C₂ * S.P.ε * S.X.analyticAtA S.P := mul_nonneg (mul_nonneg hC₂ S.ok.ε_pos.le) S.analyticAtPos.le
  rw [SrCan.existsAlgIndepOnInjective, abs_le]
  constructor <;> linarith [S.analyticAtEqSub]
end APF.PPM.WittGeo
end
end
/- P.M92652 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo.ProbabilityMono
open FMS SMS
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
omit [DecidableEq ι] in
theorem elimInrE (p : ℕ) (ω : ι → ℝ) (a : WCP.ProjH dep) :
    WCP.finsuppWt p ω a = ∑ β : WCP.inrE dep, ω β.1.1 * (a β / (p : ℝ) ^ β.1.2) := by
  rw [WCP.finsuppWt, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [nsmul_eq_mul]
  ring
omit [Fintype ι] [DecidableEq ι] in
theorem mvPolyLeU {K : Type} [Field K] {s : Set (WCP.ProjH dep)} {U : Submodule K (WCP.psIdl K dep)}
    (h : ∀ a ∈ s, MvPolynomial.monomial a 1 ∈ U) : MvPolynomial.restrictSupport K s ≤ U := fun φ hφ => by
  rw [φ.as_sum]
  refine U.sum_mem fun a ha => ?_
  have := U.smul_mem (φ.coeff a) (h a (hφ ha))
  rwa [MvPolynomial.smul_monomial, smul_eq_mul, mul_one] at this
theorem aevalEqEq_32 (T : Finset ι) (β : WCP.inrE dep) : (eval3 (evalEqZero3 dep T) β : ℝ) = WCP.valLtOne2 T β.1.1 := by
  by_cases h : β.1.1 ∈ T <;> simp [eval3, evalEqZero3, WCP.valLtOne2, h]
variable (S : SrCan dep)
def finrankBound_4 (t : WCP.inrE dep → ℕ) (L : S.m.N.Sub Unit) : Submodule (midCl S.p) (WCP.psIdl (midCl S.p) dep) :=
  { carrier := {φ | (S.oneLeVal t).sub3 (S.h.ϱ φ) ≤ L}
  , add_mem' {φ ψ} hφ hψ := by
      rw [Set.mem_ofPred_eq, map_add]
      exact (Sub.addBd11 _ _ _).trans (sup_le hφ hψ)
    zero_mem' := by
      rw [Set.mem_ofPred_eq, map_zero, Sub.botE]
      exact bot_le
    smul_mem' c φ hφ := by
      rw [Set.mem_ofPred_eq, map_smul]
      exact (Sub.smulMemLe _ _ _).trans hφ }
theorem castPosOutLt : (0 : ℝ) < S.p := Nat.cast_pos.2 S.hp.out.pos
theorem oneLeLam (k : ℕ) : (1 : ℝ) ≤ (S.p : ℝ) ^ k := one_le_pow₀ (Nat.one_le_cast.2 S.hp.out.pos)
theorem comapNonneg_2 (d : WCP.inrE dep → ℕ) (β : WCP.inrE dep) : 0 ≤ S.comapA d β := by
  have := castPosOutLt S
  unfold SrCan.comapA WittGeo.comapA
  positivity
theorem comapEq_17 (d w : WCP.inrE dep → ℕ) (β : WCP.inrE dep) :
    S.comapA (d + w) β = S.comapA d β + w β / (S.p : ℝ) ^ (S.ddA + β.1.2) := by
  simp only [SrCan.comapA, WittGeo.comapA, Pi.add_apply, Nat.cast_add, add_div]
theorem cardBound_75 : Fintype.card (WCP.inrE dep) * S.P.Δ ≤ S.P.N / 100 := by
  have := S.ok.cardDepLe
  have := S.ok.ε_pos
  have := S.valPos7
  rw [S.ok.variableChangeEq]
  nlinarith
variable {S} {t : WCP.inrE dep → ℕ} {C₀ : ℝ}
theorem powLeComap (h : S.GeneralPositionA t C₀) {s : WCP.ProjH dep} {d : WCP.inrE dep → ℕ} (hd : d ∈ S.intBd (t + s)) (β : WCP.inrE dep) :
    2 * S.P.Δ + s β / (S.p : ℝ) ^ β.1.2 ≤ S.comapA d β ∧ S.comapA d β ≤ 3 * S.P.Δ + 1 + s β / (S.p : ℝ) ^ β.1.2 := by
  have hd := S.toCMemIntegralBound.1 hd β
  have one : 1 / (S.p : ℝ) ^ β.1.2 ≤ 1 := div_le_one_of_le₀ (oneLeLam S _) (pow_pos (castPosOutLt S) _).le
  simp only [Pi.add_apply, Nat.cast_add, add_div] at hd
  constructor <;> linarith [h.low β, h.high β, hd.1, hd.2]
theorem submodDepLeFinrankBound (h : S.GeneralPositionA t C₀) : WCP.smDep9 S.p dep (midCl S.p) 1 S.P.N ≤ finrankBound_4 S t (S.m.lift (S.X.psIdl S.P)) := by
  refine mvPolyLeU fun a (ha : S.P.N ≤ _) => ?_
  refine (S.mvPolyLeDep a t).trans (le_trans (S.m.a.G.sSubLe ?_) S.cardLeLift)
  rintro d ⟨s, hs, hd⟩ -
  have low := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => (powLeComap h hd β).1
  rw [← hs, elimInrE] at ha
  simp only [Pi.one_apply, one_mul] at ha
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at low
  have : (Fintype.card (WCP.inrE dep) : ℝ) * (S.P.Δ + 2) ≤ Fintype.card (WCP.inrE dep) * (2 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  change S.P.N + Fintype.card (WCP.inrE dep) * (S.P.Δ + 2) ≤ ∑ β, S.comapA d β
  linarith
theorem scalarColumnImageBound_7 {Z : S.Ω.Sub Unit} {v : toLexA S.p dep S.P.N → midCl S.p}
    (hvAux : ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ finrankBound_4 S t (S.m.lift Z)) : (S.oneLeVal t).colImage v ≤ S.existsAlgIndepOnInjective t Z := by
  intro x hx
  obtain ⟨g, hg, rfl⟩ := Sub.scalarImIff.1 hx
  refine ⟨Sub.evalSm3.2 fun a => (S.oneLeVal t).1.smul_mem (v a) hg, hvAux ⟨_, hg, funext fun _ => ?_⟩⟩
  simp [sum15, SrCan.matDep2]
theorem liftBound_6 (Y : S.Ω.Sub Unit) : S.m.lift Y ≤ S.m.lift (S.X.M S.P ⊓ Y ⊔ S.X.psIdl S.P) := by
  rw [← S.m.hLiftEq Y, inf_comm]
  exact S.m.mono (sup_le_sup_left S.diffEventuallySubsetLe _)
theorem logLeMax {f : S.m.N.toSMS.saEnd} (hf : f ∈ WCP.iteratedPreimage S.p (midCl S.p) (dep := WCP.elimInrDep dep) S.m.a.T
    fun w => (S.p : ℝ) ≤ ∑ β, (w β : ℝ) / (S.p : ℝ) ^ (S.ddA + β.1.2)) (U : S.m.N.Sub Unit) :
    U.sub3 f ≤ S.m.lift (S.X.psIdl S.P) := by
  refine (Sub.monotoneLLe f (le_top.trans S.m.a.G.univEqTop.ge)).trans ((S.depSubmod_2 hf _).trans ?_)
  refine le_trans (S.m.a.G.sSubLe ?_) S.cardLeLift
  rintro _ ⟨d, -, w, hw, rfl⟩ -
  have : (Fintype.card (WCP.inrE dep) : ℝ) * (S.P.Δ + 2) ≤ Fintype.card (WCP.inrE dep) * (2 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have nonneg : 0 ≤ ∑ β, S.comapA d β := Finset.sum_nonneg fun β _ => comapNonneg_2 S d β
  change S.P.N + Fintype.card (WCP.inrE dep) * (S.P.Δ + 2) ≤ ∑ β, S.comapA (d + w) β
  simp only [comapEq_17, Finset.sum_add_distrib]
  linarith [cardBound_75 S, S.cut, S.ok.hMulBound_2, S.factorialBoundValuePosLe, S.valPos7]
theorem sizeBound_10 (h : S.GeneralPositionA t C₀) (z : WCP.inrE dep → ℤ) (T : Finset ι) {θ : ℝ} {a : WCP.ProjH dep}
    (ha : WCP.finsuppWt S.p (WCP.valLtOne2 T) a ≤ θ - 3 * Fintype.card (WCP.inrE dep) * S.P.Δ) {J : S.m.N.toSMS.saEnd}
    (hJA : J ∈ WCP.iteratedPreimage S.p (midCl S.p) (dep := WCP.elimInrDep dep) S.m.a.T fun w => ∀ β, w β ≤ 2 * S.p ^ (S.ddA + β.1.2)) :
    (S.oneLeVal t).sub3
        (WCP.val (dep := WCP.elimInrDep dep) S.m.a.T (WCP.wittVec2 S.p (midCl S.p) z) * J * S.h.ϱ (MvPolynomial.monomial a 1)) ≤
      S.m.lift (S.X.Y z (eval3 (evalEqZero3 dep T)) 0 ((evalEqZero3 dep T).card * S.P.A - θ)) := by
  rw [Sub.mul15, Sub.mul15]
  refine (Sub.monotoneLLe _ ((Sub.monotoneLLe J (S.mvPolyLeDep a t)).trans (S.depSubmod_2 hJA _))).trans ?_
  refine S.m.a.G.sBd3 ?_
  rintro _ ⟨d, ⟨s, hs, hd⟩, w, hw, rfl⟩
  refine S.m.move z _ _ _ ?_
  have powNeZero : ∀ β ∈ evalEqZero3 dep T, S.P.A - (2 * S.P.Δ + 6) - s β / (S.p : ℝ) ^ β.1.2 ≤
      S.P.A + S.P.Δ - 3 - S.comapA (d + w) β := fun β _ => by
    have two : w β / (S.p : ℝ) ^ (S.ddA + β.1.2) ≤ 2 :=
      (div_le_iff₀ (pow_pos (castPosOutLt S) _)).2 (by exact_mod_cast hw β)
    linarith [comapEq_17 S d w β, (powLeComap h hd β).2]
  refine le_trans ?_ (Finset.sum_le_sum powNeZero)
  rw [← hs, elimInrE] at ha
  simp only [← aevalEqEq_32, evalIdEqSum] at ha
  have card : ((evalEqZero3 dep T).card : ℝ) * (2 * S.P.Δ + 6) ≤ Fintype.card (WCP.inrE dep) * (3 * S.P.Δ) :=
    mul_le_mul (Nat.cast_le.2 (Finset.card_le_univ _)) (by linarith [S.factorialBoundValuePosLe]) (by linarith [S.factorialBoundValuePosLe])
      (Nat.cast_nonneg _)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith
theorem submodDepLeFinrankBound_3 (h : S.GeneralPositionA t C₀) (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (WCP.smDep10 S.p dep (midCl S.p) (WCP.valLtOne2 T) (θ - 3 * Fintype.card (WCP.inrE dep) * S.P.Δ)).map
      (LinearMap.mulLeft (midCl S.p) (S.h.e z)) ≤ finrankBound_4 S t (S.m.lift (S.subAux_73 z T θ)) := by
  refine Submodule.map_le_iff_le_comap.2 (mvPolyLeU fun a ha => ?_)
  obtain ⟨J, hJA, err⟩ := S.h.lift.point z
  have main := (sizeBound_10 h (fun β => z β.1.1) T ha hJA).trans (liftBound_6 _)
  have small := (logLeMax err ((S.oneLeVal t).sub3 (S.h.ϱ (MvPolynomial.monomial a 1)))).trans
    (S.m.mono (le_sup_right : _ ≤ S.subAux_73 z T θ))
  rw [← Sub.mul15] at small
  have total := (Sub.addBd11 _ _ _).trans (sup_le main small)
  rw [← add_mul, add_sub_cancel, ← map_mul] at total
  exact total
theorem submodDepLeFinrankBound_2 (h : S.GeneralPositionA t C₀) (ω : ι → ℝ≥0) (γ : ℝ) :
    WCP.smDep9 S.p dep (midCl S.p) (fun l => ω l) γ ≤ finrankBound_4 S t (S.m.lift (S.subAux_74 ω γ)) := by
  refine mvPolyLeU fun a (ha : γ ≤ _) => ?_
  refine (S.mvPolyLeDep a t).trans (S.m.a.G.coordLeZero ?_)
  rintro d ⟨s, hs, hd⟩
  refine (S.m.liftBound_2 d).trans (le_trans (S.m.mono ?_) (liftBound_6 _))
  have measGt : MeasurableSet {x : srA (WCP.inrE dep) | ∀ β, |S.P.y x β - S.comapA d β| ≤ 2} := by
    have := S.P.msSr (B := WCP.inrE dep)
    rw [Set.ofPred_forall]
    exact .iInter fun β => measurableSet_le (by fun_prop) measurable_const
  rw [S.X.one7]
  refine S.X.C.cellBd (S.P.msSetSr2.inter measGt) (msSetBd2 _ _ _)
    (LE.le.eventuallySubset ?_)
  rintro x ⟨⟨box, -⟩, opTgt⟩
  rw [← hs, elimInrE] at ha
  refine ha.trans (Finset.sum_le_sum fun β _ => ?_)
  have v : S.P.A ≤ (x β).1 + (x β).2 := (box β).1
  have y : -2 ≤ S.P.A + S.P.Δ - (x β).1 - S.comapA d β := (abs_le.1 (opTgt β)).1
  rw [Pi.zero_apply, NNReal.coe_zero, zero_mul, zero_add]
  exact mul_le_mul_of_nonneg_left (by linarith [(powLeComap h hd β).1, S.factorialBoundValuePosLe]) (ω _).2
end APF.PPM.WittGeo.ProbabilityMono
end
end
/- P.M89801 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo.ProbabilityMono
open FMS SMS
section Fixed
variable {Ω L : Type} [MeasurableSpace Ω] [CRL L] {C : MsSpaceCell Ω L} {g : L ≃o L}
end Fixed
section mEA
variable {B : Type} [Fintype B] [DecidableEq B]
omit [DecidableEq B] in
theorem sumEq_175 (s : B → ℝ≥0) (ω : srA B) : degNeEval s 0 ω = ∑ β, s β * (ω β).1 := by simp [degNeEval]
variable {p : ℕ} [Fact p.Prime] {j : B → ℕ} {Ω : FMS.{0} (midCl p)} {κ : ℝ} (X : MatZeroLocus p Ω j κ) (P : BindD)
theorem zModE3 (z : B → ℤ) : ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, rank (g S) = rank S) ∧
    (∀ s t c, g (X.Y 0 s t c) = X.Y z s t c) ∧ g (X.M P) = X.M P ∧ g (X.psIdl P) = X.psIdl P := by
  obtain ⟨g, len, hg⟩ := X.move z
  have level : ∀ s t c, s ≤ t → ArHeights2 X.C g {ω | c ≤ degNeEval s t ω} := fun s t c h =>
    ⟨msSetBd2 s t c, by rw [← X.one7, hg, X.fix z s t c h]⟩
  have v : ∀ β c, ArHeights2 X.C g {ω | c ≤ morGt ω β} := fun β c => by
    simpa only [singleEqMorGt] using level (Pi.single β 1) (Pi.single β 1) c le_rfl
  have x : ∀ β, ArHeights2 X.C g {ω | 0 ≤ (ω β).2} := fun β => by
    simpa only [single52] using level 0 (Pi.single β 1) 0 zero_le
  have sum : ArHeights2 X.C g {ω | P.N ≤ ∑ β, (ω β).2} := by
    simpa [degNeEval] using level 0 1 P.N zero_le
  have M : ArHeights2 X.C g P.sr28 := by
    rw [BindD.sr28, Set.ofPred_forall]
    exact .memInter fun β => (v β P.A).eval24 (x β)
  have out : ArHeights2 X.C g {ω | ∃ β, P.A + P.Δ ≤ morGt ω β} := by
    rw [Set.ofPred_exists]
    exact .indicatorA2 fun β => v β _
  exact ⟨g, len, hg, M.2, (M.eval24 (out.mvPNeEval2 sum)).2⟩
theorem realEq_14 (s t : B → ℝ≥0) (c : ℝ) :
    rank (X.M P ⊓ X.Y 0 s t c ⊔ X.psIdl P) = (exCastSubmat j κ).real (P.sr28 ∩ {ω | c ≤ degNeEval s t ω} ∪ P.sr50) := by
  have inter := P.msSetSr.inter (msSetBd2 s t c)
  rw [← cellEqFIff X (inter.union P.msSetSr3), X.C.hCell2 _ _ inter P.msSetSr3,
    X.C.hCellE _ _ P.msSetSr (msSetBd2 s t c), X.one7]
  rfl
theorem realEq_7 (z : B → ℤ) (s t : B → ℝ≥0) (c : ℝ) :
    rank (X.M P ⊓ X.Y z s t c ⊔ X.psIdl P) = (exCastSubmat j κ).real (P.sr28 ∩ {ω | c ≤ degNeEval s t ω} ∪ P.sr50) := by
  obtain ⟨g, len, hg, hM, hO⟩ := zModE3 X P z
  rw [← realEq_14 X, ← len (X.M P ⊓ X.Y 0 s t c ⊔ X.psIdl P), g.map_sup, g.map_inf, hg, hM, hO]
omit [DecidableEq B] in
theorem subringStrictBound_2 {ω : srA B} (h : ω ∈ P.sr28) (h' : ω ∉ P.sr50) :
    ω ∈ P.sr49 ∧ (∀ β, 0 ≤ (ω β).2) ∧ ∑ β, (ω β).2 < P.N := by
  refine ⟨fun β => ⟨(h β).1, not_le.1 fun le => h' ⟨h, .inl ⟨β, le⟩⟩⟩, fun β => (h β).2,
    not_le.1 fun le => h' ⟨h, .inr le⟩⟩
theorem aevalEqLeReal (hΔ : 0 ≤ P.Δ) (z : B → ℤ) (T : Finset B) (θ : ℝ) :
    rank (X.M P ⊓ X.Y z (eval3 T) 0 (T.card * P.A - θ) ⊔ X.psIdl P) - rank (X.psIdl P) ≤
      (exCastSubmat j κ).real (P.subringAux_55 (CoeffEvalH (fun β => eval3 T β) (θ + Fintype.card B * P.Δ) P.N)) := by
  rw [realEq_7, MatZeroLocus.psIdl, cellEqFIff X P.msSetSr3, sub_le_iff_le_add]
  refine le_trans (measureReal_mono fun ω hω => ?_) (measureReal_union_le _ _)
  by_cases out : ω ∈ P.sr50
  · exact .inr out
  obtain ⟨hM, hω⟩ := hω.resolve_right out
  obtain ⟨box, pos, lt⟩ := subringStrictBound_2 P hM out
  refine .inl ⟨box, pos, lt, ?_⟩
  rw [Set.mem_ofPred_eq, sumEq_175, evalIdEqSum] at hω
  have powNeZero := Finset.sum_le_sum fun β (_ : β ∈ T) => (box β).2.le
  have card : (T.card : ℝ) * P.Δ ≤ Fintype.card B * P.Δ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ _)) hΔ
  simp only [morGt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at powNeZero
  rw [evalIdEqSum]
  linarith
theorem subLeAnalyticAt (t : B → ℝ≥0) (γ : ℝ) : rank (X.M P ⊓ X.Y 0 0 t γ ⊔ X.psIdl P) - rank (X.psIdl P) ≤
    X.analyticAtA P - (exCastSubmat j κ).real (P.subringAux_55 (CoeffEvalH (fun β => t β) (γ - 1) P.N)) := by
  have le : X.psIdl P ≤ X.M P :=
    X.C.cellBd P.msSetSr3 P.msSetSr Set.inter_subset_left.eventuallySubset
  have disjointSpan : Disjoint (P.sr28 ∩ {ω | γ ≤ degNeEval 0 t ω} ∪ P.sr50) (P.subringAux_55 (CoeffEvalH (fun β => t β) (γ - 1) P.N)) := by
    refine Set.disjoint_left.2 ?_
    rintro ω (⟨-, hω⟩ | ⟨-, ⟨β, hω⟩ | hω⟩) ⟨box, -, lt, low⟩
    · simp [degNeEval] at hω
      linarith
    · exact (box β).2.not_ge hω
    · exact lt.not_ge hω
  have sub : P.sr28 ∩ {ω | γ ≤ degNeEval 0 t ω} ∪ P.sr50 ∪ P.subringAux_55 (CoeffEvalH (fun β => t β) (γ - 1) P.N) ⊆ P.sr28 :=
    Set.union_subset (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
      fun ω hω β => ⟨(hω.1 β).1, hω.2.1 β⟩
  have add := measureReal_mono (μ := exCastSubmat j κ) sub
  rw [measureReal_union disjointSpan (P.measurableSetSubring_6 (measurableSetAux_3 _ _ _))] at add
  rw [realEq_7, MatZeroLocus.analyticAtA, RLat.rel, inf_eq_right.2 le, subCardEq, subCardEq, MatZeroLocus.M, cellEqFIff X P.msSetSr]
  linarith
end mEA
end APF.PPM.WittGeo.ProbabilityMono
end
end
/- P.M19465 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo.ProbabilityMono
open FMS SMS
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : SrCan dep)
def zMod7 (τ : WCP.inrE dep → ℝ) (c N' : ℝ) : ℝ := S.P.r * volume.real (CoeffEvalH τ c N')
def logLeRk (τ : WCP.inrE dep → ℝ) (c : ℝ) : ℝ := (pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) τ c S.P.N).ncard
def sm3 (τ : WCP.inrE dep → ℝ) : Prop := (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) ∧ ∃ β, 1 / 2 ≤ τ β
theorem cardLeOne_5 : 100 * (Fintype.card (WCP.inrE dep) * S.P.ε) ≤ 1 := by linarith [S.ok.cardDepLe, S.ok.ε_pos]
theorem oneBound_44 : S.P.ε ≤ 1 := by
  have : 0 ≤ Fintype.card (WCP.inrE dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  linarith [S.ok.cardDepLe, S.ok.ε_pos]
theorem zModNonneg (τ : WCP.inrE dep → ℝ) (c N' : ℝ) : 0 ≤ zMod7 S τ c N' := mul_nonneg S.ok.r_pos.le measureReal_nonneg
theorem zModBound_5 (τ : WCP.inrE dep → ℝ) {c c' N₁ N₂ : ℝ} (hc : c ≤ c') (hN : N₁ ≤ N₂) : zMod7 S τ c N₁ ≤ zMod7 S τ c' N₂ :=
  mul_le_mul_of_nonneg_left (volumeBound hc hN) S.ok.r_pos.le
theorem volumeLeAnalyticAt_2 : S.P.r * volume.real (coeffCond (WCP.inrE dep) S.P.N) ≤ 2 * S.X.analyticAtA S.P := by
  have pos : 0 ≤ S.P.r * volume.real (coeffCond (WCP.inrE dep) S.P.N) := zModNonneg S 0 0 _
  have opTgt := (abs_le.1 S.analyticAtLeCard).1
  nlinarith [cardLeOne_5 S]
theorem zModBd (τ : WCP.inrE dep → ℝ) (c : ℝ) : zMod7 S τ c S.P.N ≤ 2 * S.X.analyticAtA S.P := by
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_ (volumeNeTop _ _ _)) S.ok.r_pos.le) (volumeLeAnalyticAt_2 S)
  exact fun x hx => ⟨hx.1, hx.2.1, by simp⟩
theorem depLeCard (τ : WCP.inrE dep → ℝ) (c : ℝ) : |(exCastSubmat (fIff dep) S.κ).real (S.P.subringAux_55 (CoeffEvalH τ c S.P.N)) - zMod7 S τ c S.P.N| ≤
    20 * Fintype.card (WCP.inrE dep) * S.P.ε * S.X.analyticAtA S.P := by
  have flat := S.ok.hMulBound_9 _ (measurableSetAux_3 τ c S.P.N) fun x hx β =>
    ⟨(singleLeSumMemUnivMem τ c _ x hx β).1, by linarith [(singleLeSumMemUnivMem τ c _ x hx β).2, S.valPos7]⟩
  have pos : 0 ≤ 10 * Fintype.card (WCP.inrE dep) * S.P.ε := by have := S.ok.ε_pos; positivity
  exact flat.trans ((mul_le_mul_of_nonneg_left (zModBd S τ c) pos).trans_eq (by ring))
theorem submodLeZMod (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SrCan dep) (τ : WCP.inrE dep → ℝ) (c : ℝ), sm3 τ →
    zMod7 S τ (c + 4 * Fintype.card (WCP.inrE dep) * S.P.Δ) (S.P.N + 4 * Fintype.card (WCP.inrE dep) * S.P.Δ) ≤
      zMod7 S τ c S.P.N + C * S.P.ε * S.X.analyticAtA S.P := by
  obtain ⟨C, hC, evalBd⟩ := volumeBound_2 (WCP.inrE dep)
  refine ⟨8 * Fintype.card (WCP.inrE dep) * C, by positivity, fun S τ c hτ => ?_⟩
  have hΔ : 0 ≤ S.P.Δ := by linarith [S.factorialBoundValuePosLe]
  have hε := S.ok.ε_pos
  have cardBd2 := (evalBd S.P.N (4 * Fintype.card (WCP.inrE dep) * S.P.Δ) S.valPos7 (by positivity)
    (by linarith [cardBound_75 S, S.valPos7])).2 τ c hτ.1 hτ.2
  have ratio : 4 * Fintype.card (WCP.inrE dep) * S.P.Δ / S.P.N = 4 * Fintype.card (WCP.inrE dep) * S.P.ε := by
    rw [S.ok.variableChangeEq, div_eq_iff S.valPos7.ne']
    ring
  rw [ratio] at cardBd2
  have injEqMap := mul_le_mul_of_nonneg_left cardBd2 S.ok.r_pos.le
  have bound := mul_le_mul_of_nonneg_left (volumeLeAnalyticAt_2 S)
    (show 0 ≤ C * (4 * Fintype.card (WCP.inrE dep) * S.P.ε) by positivity)
  unfold zMod7
  linarith
variable {S} {t : WCP.inrE dep → ℕ} {C₀ : ℝ}
theorem mulBoundAux_122 (h : S.GeneralPositionA t C₀) : |S.elimInrDep_6 * rank (S.oneLeVal t) - S.P.r| ≤ |C₀| * S.P.ε * S.P.r :=
  h.mass.trans (by have := S.ok.ε_pos; have := S.ok.r_pos; gcongr; exact le_abs_self C₀)
theorem zModLeAnalyticAt (h : S.GeneralPositionA t C₀) {τ : WCP.inrE dep → ℝ} (hτ : sm3 τ) (c : ℝ) :
    zMod7 S τ c S.P.N ≤ logLeRk S τ c * rank (S.oneLeVal t) + 2 * |C₀| * S.P.ε * S.X.analyticAtA S.P := by
  have count := mul_le_mul_of_nonneg_right (volumeLePts (w := fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2)
    (fun β => oneLeLam S _) (fun β => (hτ.1 β).1) c S.P.N) (CRL.padicNonneg (S.oneLeVal t))
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 (mulBoundAux_122 h)).1
    (measureReal_nonneg (μ := volume) (s := CoeffEvalH τ c S.P.N))
  have bound := mul_le_mul_of_nonneg_left (zModBd S τ c) (mul_nonneg (abs_nonneg C₀) S.ok.ε_pos.le)
  unfold zMod7 logLeRk SrCan.elimInrDep_6 at *
  rw [subCardEq] at count
  linarith
theorem cardBound_94 (dep : ι → ℕ) (C₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SrCan dep) t, S.GeneralPositionA t C₀ →
    ∀ (τ : WCP.inrE dep → ℝ) (c c' : ℝ), sm3 τ → c + Fintype.card (WCP.inrE dep) ≤ c' + 4 * Fintype.card (WCP.inrE dep) * S.P.Δ →
      logLeRk S τ c * rank (S.oneLeVal t) ≤ zMod7 S τ c' S.P.N + C * S.P.ε * S.X.analyticAtA S.P := by
  obtain ⟨C, hC, cardBd2⟩ := submodLeZMod dep
  refine ⟨C + |C₀| * (2 + C), by positivity, fun S t h τ c c' hτ hc => ?_⟩
  have hε := S.ok.ε_pos
  have hl := S.analyticAtPos
  have count := mul_le_mul_of_nonneg_right (ptsLeVolume (w := fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2)
    (fun β => oneLeLam S _) hτ.1 c S.P.N) (CRL.padicNonneg (S.oneLeVal t))
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 (mulBoundAux_122 h)).2 (measureReal_nonneg (μ := volume)
    (s := CoeffEvalH τ (c + Fintype.card (WCP.inrE dep)) (S.P.N + Fintype.card (WCP.inrE dep))))
  have wide : (Fintype.card (WCP.inrE dep) : ℝ) * 1 ≤ Fintype.card (WCP.inrE dep) * (4 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have opTgt := (zModBound_5 S τ hc (N₁ := S.P.N + Fintype.card (WCP.inrE dep)) (by linarith)).trans (cardBd2 S τ c' hτ)
  have small : C * S.P.ε * S.X.analyticAtA S.P ≤ C * 1 * S.X.analyticAtA S.P := by gcongr; exact oneBound_44 S
  have bound : zMod7 S τ (c + Fintype.card (WCP.inrE dep)) (S.P.N + Fintype.card (WCP.inrE dep)) ≤ (2 + C) * S.X.analyticAtA S.P := by
    linarith [zModBd S τ c']
  have injEqMap := mul_le_mul_of_nonneg_left bound (mul_nonneg (abs_nonneg C₀) hε.le)
  unfold zMod7 logLeRk SrCan.elimInrDep_6 at *
  rw [subCardEq] at count
  linarith
variable (S)
theorem ptsIff (ω : ι → ℝ) (c : ℝ) (a : WCP.ProjH dep) :
    a ∈ pts (fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) (fun β => ω β.1.1) c S.P.N ↔
      WCP.finsuppWt S.p 1 a < S.P.N ∧ WCP.finsuppWt S.p ω a ≤ c := by
  have := castPosOutLt S
  simp only [elimInrE, Pi.one_apply, one_mul]
  exact and_iff_right fun β => by positivity
theorem finrankEq_7 (t : WCP.inrE dep → ℕ) (b : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N)) :
    rank (S.subDep t b) = Module.finrank (midCl S.p) b * rank (S.oneLeVal t) := by
  rw [SrCan.subDep, singleEqRk, LinearEquiv.finrank_map_eq]
theorem leRflSubmodLe (t : WCP.inrE dep → ℕ) {b b' : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N)} (h : b ≤ b') :
    S.subDep t b ≤ S.subDep t b' := singleEqIffScalarColumnImage.2 fun v hvAux => singleEqIffScalarColumnImage.1 le_rfl v (Submodule.map_mono h hvAux)
theorem distSubmodLe (z : ι → ℤ) (T : Finset ι) {θ θ' : ℝ} (h : θ ≤ θ') : S.submodDep_11 z T θ ≤ S.submodDep_11 z T θ' := by
  rw [SrCan.submodDep_11, SrCan.submodDep_11, ← S.h.dist.real21 _ S.cutValuePosLe, ← S.h.dist.real21 _ S.cutValuePosLe]
  exact Submodule.map_mono (Submodule.map_mono
    (MvPolynomial.restrictSupport_mono _ fun a (ha : _ ≤ θ) => ha.trans h))
theorem finrankEqAevalEq (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (Module.finrank (midCl S.p) (S.submodDep_11 z T θ) : ℝ) = logLeRk S (fun β => eval3 (evalEqZero3 dep T) β) θ := by
  rw [SrCan.submodDep_11, WCP.finrankEqDep, logLeRk]
  simp only [aevalEqEq_32]
  exact congrArg (fun s : Set (WCP.ProjH dep) => (s.ncard : ℝ)) (Set.ext fun a => (ptsIff S _ θ a).symm)
theorem cardLeFinrank_3 (ω : ι → ℝ≥0) (γ : ℝ) : (Fintype.card (toLexA S.p dep S.P.N) : ℝ) ≤
    Module.finrank (midCl S.p) (S.submodDep_12 ω γ) + logLeRk S (fun β => ω β.1.1) γ := by
  have fin := pts_2 (w := fun β : WCP.inrE dep => (S.p : ℝ) ^ β.1.2) fun β => oneLeLam S _
  have total := ptsIff S 0 0
  rw [S.cardEqPts, SrCan.submodDep_12, WCP.finrankEqDep_3, logLeRk, ← Nat.cast_add, Nat.cast_le]
  refine le_trans (Set.ncard_le_ncard (fun a ha => ?_) (.union ((fin 0 0 S.P.N).subset fun a ha => ?_) (fin _ _ _)))
    (Set.ncard_union_le _ _)
  · have lt := ((total a).1 ha).1
    exact (le_total γ _).imp (fun le => ⟨lt, le⟩) fun le => (ptsIff S (fun l => ω l) γ a).2 ⟨lt, le⟩
  · exact (total a).2 ⟨ha.1, by simp [elimInrE]⟩
theorem submodGtAevalEq {T : Finset ι} (h : (evalEqZero3 dep T).Nonempty) : sm3 fun β => (eval3 (evalEqZero3 dep T) β : ℝ) := by
  obtain ⟨β, hβ⟩ := h
  refine ⟨fun β => ?_, β, by norm_num [eval3, hβ]⟩
  by_cases h : β ∈ evalEqZero3 dep T <;> simp [eval3, h]
end APF.PPM.WittGeo.ProbabilityMono
end
end
/- P.M38633 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
namespace SrCan
variable (S : SrCan dep)
theorem leSupRightSupLeLe (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : S.X.psIdl S.P ≤ S.subAux_73 z T θ ∧ S.subAux_73 z T θ ≤ S.X.M S.P :=
  ⟨le_sup_right, sup_le inf_le_left S.interSubsetLeftEventuallyLELe⟩
theorem leSupRightSupLeLe_2 (ω : ι → ℝ≥0) (γ : ℝ) : S.X.psIdl S.P ≤ S.subAux_74 ω γ ∧ S.subAux_74 ω γ ≤ S.X.M S.P :=
  ⟨le_sup_right, sup_le inf_le_left S.interSubsetLeftEventuallyLELe⟩
theorem scalarColumnImageBound_8 {t C₀} (h : S.GeneralPositionA t C₀) (φ : WCP.psIdl (midCl S.p) dep) {Z : S.Ω.Sub Unit} (hZImpl : S.X.psIdl S.P ≤ Z)
    (hφ : (S.oneLeVal t).sub3 (S.h.ϱ φ) ≤ S.m.lift Z) :
    (S.oneLeVal t).colImage (S.h.bas.equivFun (S.h.π S.P.N φ)) ≤ S.existsAlgIndepOnInjective t Z := by
  set v := S.h.bas.equivFun (S.h.π S.P.N φ)
  have statement_eq_proof_type : S.h.π S.P.N (∑ a, v a • MvPolynomial.monomial a.1 1) = S.h.π S.P.N φ := by
    simp only [map_sum, map_smul, ← S.h.xEqY_25]
    exact S.h.bas.sum_equivFun _
  have signE : φ - ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ ProbabilityMono.finrankBound_4 S t (S.m.lift (S.X.psIdl S.P)) := by
    refine ProbabilityMono.submodDepLeFinrankBound h ((S.h.dist.ker _ S.cutValuePosLe).le ?_)
    rw [LinearMap.mem_ker, map_sub, statement_eq_proof_type, sub_self]
  have hMvPEqLeTrans : φ - ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ ProbabilityMono.finrankBound_4 S t (S.m.lift Z) := le_trans signE (S.m.mono hZImpl)
  exact ProbabilityMono.scalarColumnImageBound_7 (((ProbabilityMono.finrankBound_4 S t (S.m.lift Z)).sub_mem_iff_right hφ).1 hMvPEqLeTrans)
private theorem subDepBound_5 {t C₀} (h : S.GeneralPositionA t C₀) {U : Submodule (midCl S.p) (WCP.psIdl (midCl S.p) dep)}
    {Z : S.Ω.Sub Unit} (hZImpl : S.X.psIdl S.P ≤ Z) (hU : U ≤ ProbabilityMono.finrankBound_4 S t (S.m.lift Z)) :
    S.subDep t (U.map (S.h.π S.P.N)) ≤ S.existsAlgIndepOnInjective t Z := by
  refine singleEqIffScalarColumnImage.2 ?_
  rintro _ ⟨_, ⟨φ, hφ, rfl⟩, rfl⟩
  exact S.scalarColumnImageBound_8 h φ hZImpl (hU hφ)
theorem subDepBound_3 {t C₀} (h : S.GeneralPositionA t C₀) (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    S.subDep t (S.submodDep_11 z T (θ - 3 * Fintype.card (WCP.inrE dep) * S.P.Δ)) ≤ S.existsAlgIndepOnInjective t (S.subAux_73 z T θ) := by
  rw [submodDep_11, ← S.h.dist.real21 _ S.cutValuePosLe]
  exact S.subDepBound_5 h (S.leSupRightSupLeLe z T θ).1 (ProbabilityMono.submodDepLeFinrankBound_3 h z T θ)
theorem subDepBound_4 {t C₀} (h : S.GeneralPositionA t C₀) (ω : ι → ℝ≥0) (γ : ℝ) : S.subDep t (S.submodDep_12 ω γ) ≤ S.existsAlgIndepOnInjective t (S.subAux_74 ω γ) := by
  rw [submodDep_12, ← S.h.dist.signE _ S.cutValuePosLe _ fun l => (ω l).coe_nonneg]
  exact S.subDepBound_5 h (S.leSupRightSupLeLe_2 ω γ).1 (ProbabilityMono.submodDepLeFinrankBound_2 h ω γ)
theorem subLeFIff (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : rank (S.subAux_73 z T θ) - rank (S.X.psIdl S.P) ≤ (exCastSubmat (fIff dep) S.κ).real
    (S.P.subringAux_55 (CoeffEvalH (fun β => eval3 (evalEqZero3 dep T) β) (θ + Fintype.card (WCP.inrE dep) * S.P.Δ) S.P.N)) :=
  ProbabilityMono.aevalEqLeReal S.X S.P (by linarith [S.factorialBoundValuePosLe]) _ _ θ
theorem subLeAnalyticAt_2 (ω : ι → ℝ≥0) (γ : ℝ) : rank (S.subAux_74 ω γ) - rank (S.X.psIdl S.P) ≤
    S.X.analyticAtA S.P - (exCastSubmat (fIff dep) S.κ).real (S.P.subringAux_55 (CoeffEvalH (fun β => ω β.1.1) (γ - 1) S.P.N)) :=
  ProbabilityMono.subLeAnalyticAt S.X S.P _ γ
end SrCan
theorem depLeAnalyticAt (dep : ι → ℕ) (C₀ : ℝ) : DepCond_6 dep fun S C => ∀ t, S.GeneralPositionA t C₀ → ∀ z T θ, (evalEqZero3 dep T).Nonempty →
    RLat.rkDist (S.existsAlgIndepOnInjective t (S.subAux_73 z T θ)) (S.subDep t (S.submodDep_11 z T θ)) ≤ C * S.P.ε * S.X.analyticAtA S.P := by
  obtain ⟨C₁, ε₀, hC₁, hε₀, existsAlgIndepOnInjective⟩ := zBound dep C₀
  obtain ⟨C₂, hC₂, cardBd2⟩ := ProbabilityMono.submodLeZMod dep
  obtain ⟨C₃, hValuePos_31, count⟩ := ProbabilityMono.cardBound_94 dep C₀
  refine ⟨C₁ + 20 * Fintype.card (WCP.inrE dep) + C₂ + C₃ + 4 * |C₀|, ε₀, by positivity, hε₀,
    fun S hε t h z T θ hT => ?_⟩
  have hτ := ProbabilityMono.submodGtAevalEq hT
  have wide : (Fintype.card (WCP.inrE dep) : ℝ) * 1 ≤ Fintype.card (WCP.inrE dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have nonneg : (0 : ℝ) ≤ Fintype.card (WCP.inrE dep) := Nat.cast_nonneg _
  set θ' := θ - 3 * Fintype.card (WCP.inrE dep) * S.P.Δ with hIcoMem
  have below := S.subDepBound_3 h z T θ
  have hIioE := ProbabilityMono.leRflSubmodLe S t (ProbabilityMono.distSubmodLe S z T (show θ' ≤ θ by linarith))
  have triA := RLat.relBd4 (S.existsAlgIndepOnInjective t (S.subAux_73 z T θ)) (S.subDep t (S.submodDep_11 z T θ')) (S.subDep t (S.submodDep_11 z T θ))
  rw [RLat.supInfCommEq _ (S.subDep t (S.submodDep_11 z T θ')), RLat.subE3 below, RLat.subE3 hIioE] at triA
  simp only [subCardEq, ProbabilityMono.finrankEq_7, ProbabilityMono.finrankEqAevalEq] at triA
  have len := (abs_le.1 (existsAlgIndepOnInjective S hε t h _ (S.leSupRightSupLeLe z T θ).1 (S.leSupRightSupLeLe z T θ).2)).2
  have szZMod := S.subLeFIff z T θ
  have flat := (abs_le.1 (ProbabilityMono.depLeCard S (fun β => eval3 (evalEqZero3 dep T) β) (θ + Fintype.card (WCP.inrE dep) * S.P.Δ))).2
  have cut := (ProbabilityMono.zModBound_5 S _ (c := θ + Fintype.card (WCP.inrE dep) * S.P.Δ) (N₁ := S.P.N) (by linarith)
    (by linarith)).trans (cardBd2 S _ θ' hτ)
  have low := ProbabilityMono.zModLeAnalyticAt h hτ θ'
  have high := count S t h _ θ θ' hτ (by linarith)
  linarith
theorem elimInrGe (dep : ι → ℕ) (C₀ : ℝ) : DepCond_6 dep fun S C => ∀ t, S.GeneralPositionA t C₀ → ∀ (ω : ι → ℝ≥0) γ, (∀ l, ω l ≤ 1) →
    (∃ β : WCP.inrE dep, 1 / 2 ≤ ω β.1.1) →
    RLat.rkDist (S.existsAlgIndepOnInjective t (S.subAux_74 ω γ)) (S.subDep t (S.submodDep_12 ω γ)) ≤ C * S.P.ε * S.X.analyticAtA S.P := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, existsAlgIndepOnInjective⟩ := zBound dep C₀
  obtain ⟨C₂, ε₂, hC₂, hε₂, all⟩ := disjointUnionA dep C₀
  obtain ⟨C₃, hValuePos_31, count⟩ := ProbabilityMono.cardBound_94 dep C₀
  refine ⟨C₁ + 20 * Fintype.card (WCP.inrE dep) + C₂ + C₃, min ε₁ ε₂, by positivity, lt_min hε₁ hε₂,
    fun S hε t h ω γ hω mulReal => ?_⟩
  have hτ : ProbabilityMono.sm3 fun β : WCP.inrE dep => (ω β.1.1 : ℝ) :=
    ⟨fun β => ⟨(ω _).2, hω _⟩, mulReal.imp fun β hβ => by exact_mod_cast hβ⟩
  have wide : (Fintype.card (WCP.inrE dep) : ℝ) * 1 ≤ Fintype.card (WCP.inrE dep) * S.P.Δ :=
    mul_le_mul_of_nonneg_left (by linarith [S.factorialBoundValuePosLe]) (Nat.cast_nonneg _)
  have one : (1 : ℝ) ≤ Fintype.card (WCP.inrE dep) := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨mulReal.choose⟩)
  rw [RLat.supInfCommEq, RLat.subE3 (S.subDepBound_4 h ω γ), subCardEq, subCardEq, ProbabilityMono.finrankEq_7]
  have len := (abs_le.1 (existsAlgIndepOnInjective S (hε.trans (min_le_left _ _)) t h _ (S.leSupRightSupLeLe_2 ω γ).1 (S.leSupRightSupLeLe_2 ω γ).2)).2
  have szZMod := S.subLeAnalyticAt_2 ω γ
  have flat := (abs_le.1 (ProbabilityMono.depLeCard S (fun β => ω β.1.1) (γ - 1))).1
  have fueterPolyaConjectureStatement := (abs_le.1 (all S (hε.trans (min_le_right _ _)) t h)).1
  have dim := mul_le_mul_of_nonneg_right (ProbabilityMono.cardLeFinrank_3 S ω γ) (CRL.padicNonneg (S.oneLeVal t))
  have high := count S t h _ γ (γ - 1) hτ (by linarith)
  rw [subCardEq] at dim
  linarith
end APF.PPM.WittGeo
end
end
/- P.M94317 -/
section
open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.ILeSqLe
open UFTopUnif IdxDiscrete
variable {R : UFTopUnif} {σ : Type} [Fintype σ] [DecidableEq σ]
def indepFunAux_2 (Q : ℕ → ℕ) (T X : smVarieties) : smVarieties := fun i ω => Q i * (T i ω / Q i) + X i ω % Q i
theorem locAux_45 (Q : ℕ → ℕ) {T X : smVarieties} (locAux_64 : ∀ i, Loc (T i)) (natural3 : ∀ i, Loc (X i)) (i : ℕ) :
    Loc (indepFunAux_2 Q T X i) :=
  ((locAux_64 i).evalEqZero (natural3 i)).comp fun c => (Q i : ℤ) * (c.1 / Q i) + c.2 % Q i
theorem zMOD (Q : ℕ → ℕ) (T X : smVarieties) (i ω) : X i ω ≡ indepFunAux_2 Q T X i ω [ZMOD Q i] := by
  simp [indepFunAux_2, Int.ModEq]
theorem realZMODCond_8 {Q : ℕ → ℕ} {X X₂ : smVarieties} (h : R.RealZMODCond Q X₂ X) (T : smVarieties) : R.RealZMODCond Q X₂ (indepFunAux_2 Q T X) :=
  FilterRealCond.mono h (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω hc => hω (hc.trans (zMOD Q T X i ω))
theorem realCond_3 {Q : ℕ → ℕ} {X X₂ : smVarieties} (h : R.RealZMODCond Q X₂ X) (T : smVarieties) :
    R.RealCond_2 (indepFunAux_2 Q T X₂) (indepFunAux_2 Q T X) :=
  FilterRealCond.mono h (fun _ => measureReal_nonneg) fun i =>
    measureReal_mono fun ω hω hc => hω (congrArg (Q i * (T i ω / Q i) + ·) hc)
theorem realZMODCond_4 (Q : ℕ → ℕ) (X : smVarieties) : R.RealZMODCond Q X X := by
  simpa [RealZMODCond] using zeroGt
theorem realZMODCond {Q : ℕ → ℕ} {X X₂ : smVarieties} (h : R.RealZMODCond Q X X₂) : R.RealZMODCond Q X₂ X :=
  FilterRealCond.mono h (fun _ => measureReal_nonneg) fun _ => measureReal_mono fun _ hω hc => hω hc.symm
theorem realZMODCondV {Q : ℕ → ℕ} {X Y Z : smVarieties} (h : R.RealZMODCond Q X Y) (h' : R.RealZMODCond Q Y Z) : R.RealZMODCond Q X Z := by
  refine (FilterRealCond.add h h').mono (fun _ => measureReal_nonneg) fun i => ?_
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
  exact hω (hc.1.trans hc.2)
theorem indepFunAux_3 {ι γ : Type} [Fintype ι] [MeasurableSpace γ] {f : MSS → ℤ} {g : MSS → ι → ℤ} {g' : MSS → γ}
    (h : IndepFun f g prodMes) (F : (ι → ℤ) → γ) (e : ∀ ω, g' ω = F (g ω)) : IndepFun f g' prodMes := by
  rw [show g' = F ∘ g from funext e]
  exact h.comp measurable_id Measurable.of_discrete
theorem locExpGt {τ : Type} [Fintype τ] {X T : smVarieties} {x} {V : τ → smVarieties} (hX : R.MesUnif X x) (hT : R.MesUnif T x)
    (l : ∀ β i, Loc (V β i)) (indep41 : R.ProdRealCond X V) (hi : ∀ i, IndepFun (T i) (fun ω => (X i ω, fun β => V β i ω)) prodMes)
    {Q : ℕ → ℕ} (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (x i)) :
    R.MesUnif (indepFunAux_2 Q T X) x ∧ R.ProdRealCond (indepFunAux_2 Q T X) V := by
  have locAux_64 : ∀ i, Loc (T i) := hT.1 ()
  have natural3 : ∀ i, Loc (X i) := hX.1 ()
  have hj : MesProd R X x V := fEqLocIff hX indep41
  have hn := expGt_6 (hQ.mono fun _ h => h.2)
  exact measureFEqFEq (Z₁ := fun i ω => T i ω / Q i) (Z₀ := fun i ω => X i ω % Q i) (V := V)
    (fun i => (locAux_64 i).comp (· / (Q i : ℤ))) (fun i => (natural3 i).comp (· % (Q i : ℤ))) l (hX.2.1 ()) Q hQ
    (FilterRealCond.mono' ((hT.measureGt.add hn).add (FilterRealCond.add hj hn)) (Eventually.of_forall fun _ => valNonneg27 _ _)
      (hQ.mono fun i hQ => prodLeMeasure (locAux_64 i) (natural3 i) (ResGeo.Loc.prodSubms fun β => l β i) (x i) hQ.1 (hi i)))
theorem updateAux_9 {A : σ → smVarieties} {z} (h : R.LocMeasureCond_2 A z) (α : σ) {X : smVarieties} (hX : R.MesUnif X (z α))
    (hi : R.ProdRealCond X fun β : {β // β ≠ α} => A β) : R.LocMeasureCond_2 (Function.update A α X) z := by
  have h₂ := ((h.comp (Function.Embedding.subtype (· ≠ α))).option hX hi).comp
    (Equiv.optionSubtypeNe α).symm.toEmbedding
  convert h₂ using 1 <;> funext β <;> by_cases hβ : β = α <;> simp [hβ]
theorem updateAux_10 {A : σ → smVarieties} {z} (h : R.LocMeasureCond_2 A z) (α : σ) {T : smVarieties} (hT : R.MesUnif T (z α))
    (hi : ∀ i, IndepFun (T i) (fun ω β => A β i ω) prodMes) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) :
    R.LocMeasureCond_2 (Function.update A α (indepFunAux_2 Q T (A α))) z := by
  have h₃ := locExpGt (V := fun β : {β // β ≠ α} => A β) (h.addGtLog α) hT (fun β => h.1 β)
    (h.measureGtMono α Subtype.val fun β => β.2)
    (fun i => indepFunAux_3 (hi i) (fun v => (v α, fun β : {β // β ≠ α} => v β)) fun _ => rfl) hQ
  exact updateAux_9 h α h₃.1 h₃.2
theorem updateAux_11 {A : σ → smVarieties} {z} {α : σ} {X X' : smVarieties} (h : R.LocMeasureCond_2 (Function.update A α X) z)
    (l : ∀ i, Loc (X' i)) (e : R.RealCond_2 X X') : R.LocMeasureCond_2 (Function.update A α X') z := by
  have l' : ∀ β i, Loc (Function.update A α X' β i) := fun β => by
    by_cases hβ : β = α
    · rwa [hβ, Function.update_self]
    · simpa only [Function.update_of_ne hβ] using h.1 β
  refine h.monoValueNonneg_2 l' (monoValueNonneg_3 h.1 l' fun β => ?_)
  by_cases hβ : β = α
  · rwa [hβ, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hβ, Function.update_of_ne hβ]
    exact RealCond_2.reflA _
omit [Fintype σ] in
theorem piecewiseEq {s : Finset σ} {α : σ} (hα : α ∉ s) (C A : σ → smVarieties) (X : smVarieties) :
    s.piecewise (Function.update C α X) A = s.piecewise C A :=
  s.piecewise_congr (fun _ hβ => Function.update_of_ne (ne_of_mem_of_not_mem hβ hα) _ _) fun _ _ => rfl
theorem insertPiecewise {A C : σ → smVarieties} {z} {t : Finset σ} {α : σ}
    (h : ∀ s ⊆ t, R.LocMeasureCond_2 (s.piecewise C A) z) {T : smVarieties} (hT : R.MesUnif T (z α))
    (hi : ∀ i, IndepFun (T i) (fun ω β => Sum.elim C A β i ω) prodMes) {Q : ℕ → ℕ}
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q i ∧ R.J i * Q i ≤ Real.exp (z α i)) {X : smVarieties} (natural3 : ∀ i, Loc (X i))
    (hX : R.RealZMODCond Q (A α) X) :
    ∀ s ⊆ insert α t, R.LocMeasureCond_2 (s.piecewise (Function.update C α (indepFunAux_2 Q T X)) A) z := by
  intro s hs
  have hs' : s.erase α ⊆ t := Finset.subset_insert_iff.1 hs
  by_cases hAddEq_19 : α ∈ s
  · have out : α ∉ s.erase α := s.notMem_erase α
    have ind : ∀ i, IndepFun (T i) (fun ω β => (s.erase α).piecewise C A β i ω) prodMes := fun i => by
      refine indepFunAux_3 (hi i) (fun v => (s.erase α).piecewise (v ∘ .inl) (v ∘ .inr)) fun ω => funext fun β => ?_
      by_cases hβ : β ∈ s.erase α
      · simp only [Finset.piecewise_eq_of_mem _ _ _ hβ, Function.comp_apply, Sum.elim_inl]
      · simp only [Finset.piecewise_eq_of_notMem _ _ _ hβ, Function.comp_apply, Sum.elim_inr]
    have one := updateAux_10 (h _ hs') α hT ind hQ
    rw [Finset.piecewise_eq_of_notMem _ _ _ out] at one
    rw [← Finset.insert_erase hAddEq_19, Finset.piecewise_insert, Function.update_self, piecewiseEq out]
    exact updateAux_11 one (locAux_45 Q (hT.1 ()) natural3) (realCond_3 hX T)
  · rw [piecewiseEq hAddEq_19]
    exact h s (Finset.erase_eq_of_notMem hAddEq_19 ▸ hs')
theorem locSubsetPiecewise {Z Z₂ : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (h₂ : R.LocMeasureCond_2 Z₂ z) (Q : σ → ℕ → ℕ)
    (hQ : ∀ α, ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q α i ∧ R.J i * Q α i ≤ Real.exp (z α i))
    (hc : ∀ α, R.RealZMODCond (Q α) (Z α) (Z₂ α)) (t : Finset σ) :
    ∃ C : σ → smVarieties, (∀ α i, Loc (C α i)) ∧ (∀ α, R.RealZMODCond (Q α) (Z α) (C α)) ∧
      (∀ s ⊆ t, R.LocMeasureCond_2 (s.piecewise C Z) z) ∧ ∀ s ⊆ t, R.LocMeasureCond_2 (s.piecewise C Z₂) z := by
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨Z, h.1, fun α => realZMODCond_4 _ _, fun s hs => ?_, fun s hs => ?_⟩ <;>
      rwa [Finset.subset_empty.1 hs, Finset.piecewise_empty]
  | insert α t hα ih =>
    obtain ⟨C, hLinearMapEqInfLeLeft, mvPolyBound, hZImpl, hZNotMemLattice⟩ := ih
    have l : ∀ β i, Loc (Sum.elim C (Sum.elim Z Z₂) β i) := by
      rintro (β | β | β)
      exacts [hLinearMapEqInfLeLeft β, h.1 β, h₂.1 β]
    obtain ⟨T, hT, hi⟩ := indepFunGt l (h.2.1 α)
    have ind : ∀ (e : σ → σ ⊕ σ) (i : ℕ), IndepFun (T i) (fun ω β => Sum.elim C (Sum.elim Z Z₂ ∘ e) β i ω) prodMes :=
      fun e i => indepFunAux_3 (hi i) (fun v β => v (β.map id e)) fun ω => funext fun β => by cases β <;> rfl
    refine ⟨Function.update C α (indepFunAux_2 (Q α) T (Z α)), fun β => ?_, fun β => ?_,
      insertPiecewise hZImpl hT (ind .inl) (hQ α) (h.1 α) (realZMODCond_4 _ _),
      insertPiecewise hZNotMemLattice hT (ind .inr) (hQ α) (h.1 α) (realZMODCond (hc α))⟩ <;> by_cases hβ : β = α
    · rw [hβ, Function.update_self]
      exact locAux_45 _ (hT.1 ()) (h.1 α)
    · rw [Function.update_of_ne hβ]
      exact hLinearMapEqInfLeLeft β
    · rw [hβ, Function.update_self]
      exact realZMODCond_8 (realZMODCond_4 _ _) T
    · rw [Function.update_of_ne hβ]
      exact mvPolyBound β
end APF.Ultralimits.ILeSqLe
end
/- P.M31256 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.ExpectConst
open RMA
variable {K : Type} [Field K] {M : FMS.{0} K}
variable [Infinite K] (hM : M.mass = 1) {k : ℕ} {c : Fin k → K} (hc : Function.Injective c) (U : Fin k → M.Sub Unit)
theorem sumEq_319 (D : BinFm.Data M k) : D.TotalTop (D.h hM) = (D.h hM).limCofinite (D.h hM) ∧ ∀ p ≠ 0,
    BinFm.IntStep ((D.h hM).fiber p) D.sumR ∧ ((D.h hM).fiber p).mom1 = ∑ v, (D.z v).mom1 ∧
      radius ((D.h hM).fiber p) ^ 2 = (D.h hM).limCofinite (D.h hM) :=
  ⟨D.oneInftyEq, fun _ hp => ⟨D.oneInfty hp, D.sum3 hp, (D.saturatedFil.pow8 hp).symm⟩⟩
abbrev expMemC : BinFm.SaturatedFil M := (dataAux_2 c hc U).h hM
theorem sumEq_76 (s : K) : ((expMemC hM hc U).fiber (s, 1)).mom1 = ∑ v, val (U v) := by
  refine (((sumEq_319 hM (dataAux_2 c hc U)).2 _ (valNeZero4 s)).2.1).trans ?_
  exact Finset.sum_congr rfl fun v _ => L2F.matIdEq (U v)
theorem powEq_118 (s : K) : radius ((expMemC hM hc U).fiber (s, 1)) ^ 2 = (expMemC hM hc U).limCofinite (expMemC hM hc U) :=
  ((sumEq_319 hM (dataAux_2 c hc U)).2 _ (valNeZero4 s)).2.2
theorem stepEqTop_7 (s : K) : ((expMemC hM hc U).fiber (s, 1)).step 0 = ⊤ := by
  let D₀ : BinFm.Data M k := { dataAux_2 c hc U with z := fun _ => 0, R := fun _ => 0, int := fun _ => ceilNonpos }
  have top : ((D₀.h hM).fiber (s, 1)).step (-(D₀.sumR : ℝ)) = ⊤ :=
    ((sumEq_319 hM D₀).2 _ (valNeZero4 s)).1.2.1
  have dEqAdd : D₀.sumR = 0 := Finset.sum_const_zero
  rw [dEqAdd, Nat.cast_zero, neg_zero] at top
  rw [eq_top_iff, ← top]
  refine BinFm.SatF.iSupMonoSubmSysLe (BinFm.stepBd12 D₀ (dataAux_2 c hc U) rfl (fun v a => ?_) 0) _
  change (0 : M.F).step a ≤ (L2F.ofLatEl (U v)).step a
  rw [L2F.stepEqBot, L2F.stepEqBot2]
  split_ifs <;> simp
theorem stepEqBot_6 (s : K) {a : ℝ} (ha : (k : ℝ) < a) : ((expMemC hM hc U).fiber (s, 1)).step a = ⊥ := by
  have lab : BinFm.IntStep ((expMemC hM hc U).fiber (s, 1)) (dataAux_2 c hc U).sumR :=
    ((sumEq_319 hM (dataAux_2 c hc U)).2 _ (valNeZero4 s)).1
  have dEqAdd : (dataAux_2 c hc U).sumR = k := by simp [BinFm.Data.sumR, dataAux_2]
  rw [dEqAdd] at lab
  rw [lab.1, eq_bot_iff, ← lab.2.2]
  refine L2F.anti _ ?_
  have : (k : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  exact_mod_cast this
theorem powLeMatrix_14 (s : K) : radius ((expMemC hM hc U).fiber (s, 1)) ^ 2 + (expMemC hM hc U).rHEqSupp ≤
    ∑ v, cPair (L2F.ofLatEl (U v)) ((expMemC hM hc U).fiber (c v, 1)) := by
  have deg : (dataAux_2 c hc U).TotalTop (expMemC hM hc U) = (expMemC hM hc U).limCofinite (expMemC hM hc U) :=
    (sumEq_319 hM (dataAux_2 c hc U)).1
  rw [powEq_118, ← deg, BinFm.Data.TotalTop, sub_add_cancel]
  refine Finset.sum_le_sum fun v _ => ?_
  simpa [dataAux_2, onePtE5] using
    (BinFm.limLeMat (onePtNeZero (c v)) (expMemC hM hc U) (L2F.ofLatEl (U v)) 1 (ceilNonposOne (U v))).2
theorem distLeOne_5 (v : Fin k) (s : K) :
    dist ((expMemC hM hc U).fiber (s, 1)) ((expMemC hM hc (Function.update U v ⊥)).fiber (s, 1)) ≤ 1 := by
  refine (BinFm.distBd11 (dataAux_2 c hc U) (dataAux_2 c hc (Function.update U v ⊥)) rfl _ (valNeZero4 s)).trans ?_
  rw [Finset.sum_eq_single v (fun w _ hw => by simp [dataAux_2, Function.update_of_ne hw]) (by simp)]
  simpa [dataAux_2, L2F.botEqZero, radius] using oneBd3 (L := M.Sub Unit) hM (U v)
theorem updateEqSuccAboveRightInjective {k : ℕ} {c : Fin (k + 1) → K} (hc : Function.Injective c) (U : Fin (k + 1) → M.Sub Unit)
    (v : Fin (k + 1)) (s : K) : (expMemC hM hc (Function.update U v ⊥)).fiber (s, 1) =
      (expMemC hM (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove)).fiber (s, 1) := by
  have := BinFm.natAbs4 (dataAux_2 _ (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove))
    (dataAux_2 c hc (Function.update U v ⊥)) v.succAboveEmb 0 (fun w => ⟨1, (one_smul _ _).symm⟩)
    (fun w => by simp [dataAux_2]) (fun w hw => ?_) (s, 1) 1 one_ne_zero
  · simpa using this
  · obtain rfl : w = v := by simpa using hw
    simp [dataAux_2, L2F.botEqZero]
theorem distBound_145 {c' : Fin k → K} (hc' : Function.Injective c') (U' : Fin k → M.Sub Unit) (v : Fin k)
    (h : ∀ w ≠ v, c w = c' w ∧ U w = U' w) (s : K) :
    dist ((expMemC hM hc U).fiber (s, 1)) ((expMemC hM hc' U').fiber (s, 1)) ≤ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := v.pos; omega⟩
  have h₁ := distLeOne_5 hM hc U v s
  have h₂ := distLeOne_5 hM hc' U' v s
  have polynomialEqMvPolynomial : c' ∘ v.succAbove = c ∘ v.succAbove := funext fun w => (h _ (v.succAbove_ne w)).1.symm
  have toFunFinsupp : U' ∘ v.succAbove = U ∘ v.succAbove := funext fun w => (h _ (v.succAbove_ne w)).2.symm
  rw [updateEqSuccAboveRightInjective] at h₁ h₂
  simp only [polynomialEqMvPolynomial, toFunFinsupp] at h₂
  linarith [dist_triangle_right ((expMemC hM hc U).fiber (s, 1)) ((expMemC hM hc' U').fiber (s, 1))
    ((expMemC hM (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove)).fiber (s, 1))]
end APF.ResGeo.ExpectConst
end
end
/- P.M40256 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.ExpectConst
open RMA Finset
variable {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} {ι : Type} [Fintype ι]
variable (hM : M.mass = 1) {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F} {σ : Fin (2 * r) → ι}
abbrev lab (ϑ : ℝ) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) (v : Fin (2 * r)) : M.Sub Unit :=
  subAux_72 ϑ r (z (σ v)) v
omit [Fintype ι] in
theorem injectiveDataEqLab (h : Function.Injective (ν ∘ σ)) (s : K) :
    injectiveData hM ν ϑ r z σ s = (ϑ • (expMemC hM h (lab ϑ r z σ)).fiber (s, 1)).shift (-(r * ϑ)) := dite_eq_left h
omit [Fintype ι] in
theorem injectiveDataEqZero_2 (h : ¬ Function.Injective (ν ∘ σ)) (s : K) : injectiveData hM ν ϑ r z σ s = 0 := dite_eq_right h
omit [Fintype ι] in
theorem injectiveDataEqLab_2 (h : Function.Injective (ν ∘ σ)) : injectiveData_2 hM ν ϑ r z σ = ϑ ^ 2 * (expMemC hM h (lab ϑ r z σ)).rHEqSupp :=
  dite_eq_left h
omit [Fintype ι] in
theorem injectiveDataEqZero (h : ¬ Function.Injective (ν ∘ σ)) : injectiveData_2 hM ν ϑ r z σ = 0 := dite_eq_right h
omit [Fintype ι] in
theorem matrixEq_280 (h : Function.Injective (ν ∘ σ)) (s : K) (u : M.F) :
    cPair u (injectiveData hM ν ϑ r z σ s) = -(r * ϑ) * u.mom1 + ϑ * cPair u ((expMemC hM h (lab ϑ r z σ)).fiber (s, 1)) := by
  rw [injectiveDataEqLab hM h, L2F.matE26, matE2, add_comm]
omit [Fintype ι] in
theorem injectiveDataEqLab_3 (h : Function.Injective (ν ∘ σ)) (s : K) :
    (injectiveData hM ν ϑ r z σ s).mom1 = -(r * ϑ) + ϑ * ∑ v, val (lab ϑ r z σ v) := by
  have : totalRank (M.Sub Unit) = 1 := hM
  rw [injectiveDataEqLab hM h, L2F.natAbsEqAdd, L2F.mul2, sumEq_76, this, mul_one, add_comm]
omit [Fintype ι] in
theorem injectiveDataEq_3 (h : Function.Injective (ν ∘ σ)) (s : K) : radius (injectiveData hM ν ϑ r z σ s) ^ 2 =
    -(r * ϑ) * (injectiveData hM ν ϑ r z σ s).mom1 +
      ϑ * (-(r * ϑ) * ∑ v, val (lab ϑ r z σ v) + ϑ * radius ((expMemC hM h (lab ϑ r z σ)).fiber (s, 1)) ^ 2) := by
  rw [← matEqPow, matrixEq_280 hM h, matE, matrixEq_280 hM h, sumEq_76, matEqPow]
omit [Fintype ι] in
theorem stepCondInjectiveData_2 (σ : Fin (2 * r) → ι) (s : K) : StepH (injectiveData hM ν ϑ r z σ s) (r * ϑ) := by
  by_cases h : Function.Injective (ν ∘ σ)
  swap
  · rw [injectiveDataEqZero_2 hM h]
    exact negNonposTransLt (by positivity)
  rw [injectiveDataEqLab hM h]
  rcases eq_or_ne ϑ 0 with rfl | hValuePos_4
  · simpa [RMA.zero_smul'] using negNonposTransLt (L := M.Sub Unit) le_rfl
  have pos : (0 : ℝ) < ϑ := by positivity
  refine ⟨?_, fun a ha => ?_⟩
  · rw [L2F.natAbsEqStep, L2F.stepBd hValuePos_4, sub_self, zero_div, stepEqTop_7]
  · rw [L2F.natAbsEqStep, L2F.stepBd hValuePos_4, stepEqBot_6]
    rw [lt_div_iff₀ pos]
    push_cast
    linarith
omit [Fintype ι] in
theorem injectiveDataLeMul (σ : Fin (2 * r) → ι) (s : K) : radius (injectiveData hM ν ϑ r z σ s) ≤ r * ϑ :=
  rBound_6 hM (by positivity) (stepCondInjectiveData_2 hM σ s)
omit [Fintype ι] in
theorem injectiveDataBound (h : Function.Injective (ν ∘ σ)) (s : K) :
    radius (injectiveData hM ν ϑ r z σ s) ^ 2 + injectiveData_2 hM ν ϑ r z σ ≤ -(r * ϑ) * (injectiveData hM ν ϑ r z σ s).mom1 +
      ϑ * ∑ v, cPair (L2F.ofLatEl (lab ϑ r z σ v)) (injectiveData hM ν ϑ r z σ (ν (σ v))) := by
  have := mul_le_mul_of_nonneg_left (powLeMatrix_14 hM h (lab ϑ r z σ) s) (sq_nonneg (ϑ : ℝ))
  simp only [injectiveDataEq_3 hM h, injectiveDataEqLab_2 hM h, matrixEq_280 hM h, L2F.matIdEq, sum_add_distrib, ← mul_sum]
  simp only [Function.comp] at this ⊢
  linarith
omit [Fintype ι] in
theorem distLeMul_73 (v : Fin (2 * r)) (i : ι) (h : Function.Injective (ν ∘ σ))
    (h' : Function.Injective (ν ∘ Function.update σ v i)) (s : K) :
    dist (injectiveData hM ν ϑ r z (Function.update σ v i) s) (injectiveData hM ν ϑ r z σ s) ≤ 2 * ϑ := by
  rw [injectiveDataEqLab hM h, injectiveDataEqLab hM h', L2F.dist17, RMA.dist_smul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right (distBound_145 hM h' _ h _ v (fun w hw => ?_) s) ϑ.2
  simp [lab, Function.update_of_ne hw]
open Classical in
def suppLeLog (ν : ι → K) {k : ℕ} (σ : Fin k → ι) : ℝ := if Function.Injective (ν ∘ σ) then 0 else 1
omit [Fintype ι] in
theorem matrixLeUpdate (v : Fin (2 * r)) (i : ι) (U : M.Sub Unit) (s : K) :
    cPair (L2F.ofLatEl U) (injectiveData hM ν ϑ r z (Function.update σ v i) s) - cPair (L2F.ofLatEl U) (injectiveData hM ν ϑ r z σ s) ≤
      2 * ϑ + r * ϑ * suppLeLog ν (Function.update σ v i) + r * ϑ * suppLeLog ν σ := by
  have hm : totalRank (M.Sub Unit) = 1 := hM
  have b₁ := (abs_le.1 ((mulLeOfLeOneLeftOneBoundLe hm U _).trans (injectiveDataLeMul hM (ν := ν) (ϑ := ϑ) (z := z) σ s))).1
  have b₂ := (abs_le.1 ((mulLeOfLeOneLeftOneBoundLe hm U _).trans
    (injectiveDataLeMul hM (ν := ν) (ϑ := ϑ) (z := z) (Function.update σ v i) s))).2
  have h₀ : (0 : ℝ) ≤ ϑ := ϑ.2
  have h₁ : (0 : ℝ) ≤ r * ϑ := by positivity
  by_cases h : Function.Injective (ν ∘ σ) <;> by_cases h' : Function.Injective (ν ∘ Function.update σ v i) <;>
    simp only [suppLeLog, h, h', ite_true, ite_false, mul_zero, mul_one, add_zero]
  · exact (matLeDist _ _ _).trans ((mul_le_of_le_one_left dist_nonneg (oneBd3 hm U)).trans
      (distLeMul_73 hM v i h h' s))
  · rw [injectiveDataEqZero_2 hM h', matEqZero]; linarith
  · rw [injectiveDataEqZero_2 hM h, matEqZero]; linarith
  · rw [injectiveDataEqZero_2 hM h, injectiveDataEqZero_2 hM h', matEqZero]; linarith
variable [Nonempty ι]
omit [Field K] [Infinite K] in
theorem powBoundAux_139 (hν : UnivFilterH ν π) : (𝔼 σ : Fin (2 * r) → ι, suppLeLog ν σ) ≤ 2 * r ^ 2 * π := by
  refine (injectiveLePow hν (2 * r)).trans_eq ?_
  push_cast
  ring
theorem matrixLePow_7 (hν : UnivFilterH ν π) (v : Fin (2 * r)) :
    (𝔼 σ : Fin (2 * r) → ι, (cPair (L2F.ofLatEl (lab ϑ r z σ v)) (injectiveData hM ν ϑ r z σ (ν (σ v))) -
      𝔼 i, cPair (L2F.ofLatEl (subAux_72 ϑ r (z i) v)) (injectiveData hM ν ϑ r z σ (ν i)))) ≤ 2 * ϑ + 4 * r ^ 3 * π * ϑ := by
  have step : (𝔼 σ : Fin (2 * r) → ι, 𝔼 i,
      (cPair (L2F.ofLatEl (subAux_72 ϑ r (z i) v)) (injectiveData hM ν ϑ r z (Function.update σ v i) (ν i)) -
        cPair (L2F.ofLatEl (subAux_72 ϑ r (z i) v)) (injectiveData hM ν ϑ r z σ (ν i)))) ≤
      𝔼 σ : Fin (2 * r) → ι, 𝔼 i, (2 * ϑ + r * ϑ * suppLeLog ν (Function.update σ v i) + r * ϑ * suppLeLog ν σ) :=
    expect_le_expect fun σ _ => expect_le_expect fun i _ => matrixLeUpdate hM v i _ _
  simp only [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const,
    update4 (suppLeLog ν) v] at step
  rw [expect_sub_distrib, ← update4 _ v]
  simp only [lab, Function.update_self]
  have := mul_le_mul_of_nonneg_left (powBoundAux_139 (r := r) hν) (show (0 : ℝ) ≤ r * ϑ by positivity)
  linarith
def intCoeff (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) : ℝ :=
  radius (injectiveData hM ν ϑ r z σ 0) ^ 2 - (𝔼 i, cPair (z i) (injectiveData hM ν ϑ r z σ (ν i))) + injectiveData_2 hM ν ϑ r z σ
omit [Nonempty ι] in
theorem valueEqZero_227 (h : ¬ Function.Injective (ν ∘ σ)) : intCoeff hM ν ϑ r z σ = 0 := by
  simp [intCoeff, injectiveDataEqZero_2 hM h, injectiveDataEqZero hM h, matEqZero, valEqZero8]
theorem rangeLeAdd_3 (hValuePos_4 : 0 < ϑ) (hz : ∀ i, StepStep (z i) ϑ (r * ϑ)) (σ : Fin (2 * r) → ι) :
    intCoeff hM ν ϑ r z σ ≤ ϑ * ∑ v, (cPair (L2F.ofLatEl (lab ϑ r z σ v)) (injectiveData hM ν ϑ r z σ (ν (σ v))) -
      𝔼 i, cPair (L2F.ofLatEl (subAux_72 ϑ r (z i) v)) (injectiveData hM ν ϑ r z σ (ν i))) := by
  by_cases h : Function.Injective (ν ∘ σ)
  swap
  · simp [valueEqZero_227 hM h, injectiveDataEqZero_2 hM h, matEqZero]
  have key := injectiveDataBound hM (ϑ := ϑ) (z := z) h 0
  have cellA : ∀ i, cPair (z i) (injectiveData hM ν ϑ r z σ (ν i)) = -(r * ϑ) * (injectiveData hM ν ϑ r z σ 0).mom1 +
      ϑ * ∑ v, cPair (L2F.ofLatEl (subAux_72 ϑ r (z i) v)) (injectiveData hM ν ϑ r z σ (ν i)) := fun i => by
    rw [stepEq_18 hValuePos_4 (hz i), injectiveDataEqLab_3 hM h, injectiveDataEqLab_3 hM h]
    rfl
  simp only [intCoeff, cellA, expect_add_distrib, ← mul_expect, Fintype.expect_const, expect_sum_comm,
    sum_sub_distrib]
  linarith
theorem powBoundAux_164 (hValuePos_4 : 0 < ϑ) (hν : UnivFilterH ν π) (hz : ∀ i, StepStep (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, intCoeff hM ν ϑ r z σ) ≤ 4 * r * ϑ ^ 2 + 8 * r ^ 4 * π * ϑ ^ 2 := by
  refine (expect_le_expect fun σ _ => rangeLeAdd_3 hM hValuePos_4 hz σ).trans ?_
  rw [← mul_expect, expect_sum_comm]
  have := sum_le_card_nsmul univ _ _ fun v _ => matrixLePow_7 hM (ϑ := ϑ) (r := r) (z := z) hν v
  refine (mul_le_mul_of_nonneg_left this ϑ.2).trans_eq ?_
  simp only [card_fin, nsmul_eq_mul, NNReal.val_eq_coe]
  push_cast
  ring
end APF.ResGeo.ExpectConst
end
end
/- P.M18710 -/
section
open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.ExpectConst
open RMA Finset
theorem integralLeToReal {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
    {g : ℝ → ℝ≥0∞} (hg : ∫⁻ t, g t ≠ ∞) (h : ∀ t, ENNReal.ofReal (f t) ≤ g t) :
    ∫ t in a..b, f t ≤ (∫⁻ t, g t).toReal := by
  rw [intervalIntegral.integral_of_le hab, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf.1]
  exact (sub_le_self _ ENNReal.toReal_nonneg).trans
    (ENNReal.toReal_mono hg ((setLIntegral_le_lintegral _ _).trans (lintegral_mono h)))
variable {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} {hM : M.mass = 1} (L : SubHom M hM)
theorem evalEqEq_27 (s : K) (ξ : L2F L.S) : (L.evalEq_14 s ξ).mom1 = ξ.mom1 := L2F.msSndEq _ _ _ ξ
theorem exliftA {k : ℕ} {c : Fin k → K} (hc : Function.Injective c) (U : Fin k → M.Sub Unit) :
    ∃ H : L2F L.S, (∀ s, L.evalEq_14 s H = (expMemC hM hc U).fiber (s, 1)) ∧ L.stepSub_2 H ≤ ENNReal.ofReal (expMemC hM hc U).rHEqSupp ∧
      ∀ (ξ : L2F L.S) (R : ℝ), 0 ≤ R → StepH ξ R → L.stepSub_2 ξ ≠ ∞ →
        ∑ v, cPair (L2F.ofLatEl (U v)) (L.evalEq_14 (c v) ξ) - (L.stepSub_2 ξ).toReal ≤ cPair ξ H := by
  obtain ⟨H, htRank, torsionPoints, hdegAux⟩ := L.hn (dataAux_2 c hc U)
  have ev : ∀ s, L.evalEq_14 s H = (expMemC hM hc U).fiber (s, 1) := fun s => L2F.ext (funext (htRank s))
  refine ⟨H, ev, torsionPoints, fun ξ R hR hξ fin => ?_⟩
  have mean : H.mom1 = ∑ v, val (U v) := by rw [← evalEqEq_27 L 0, ev, sumEq_76]
  have node : ∀ v, cPair (L2F.ofLatEl (U v)) (L.evalEq_14 (c v) ξ) =
      -R * val (U v) + ∫ a in -R..R, cPair (L2F.ofLatEl ((L.evalEq_14 (c v) ξ).step a)) (L2F.ofLatEl (U v)) := fun v => by
    have := (L.stepCondIff (c v)).2 hξ
    rw [matE, L2F.mat60 hR this.1 this.2, L2F.matIdEq]
  have revA := fun v => L2F.intervalGtMat (L.evalEq_14 (c v) ξ) (L2F.ofLatEl (U v)) (-R) R
  have hIntegrableEqInt := L2F.intervalGtMat ξ H (-R) R
  have rangeInt : IntervalIntegrable (fun a => ∑ v, cPair (L2F.ofLatEl ((L.evalEq_14 (c v) ξ).step a)) (L2F.ofLatEl (U v)))
      volume (-R) R := (IntervalIntegrable.sum univ fun v _ => revA v).congr fun a _ => by simp
  have key := integralLeToReal (by linarith) (rangeInt.sub hIntegrableEqInt) fin fun a => by
    rcases eq_or_ne (L.dg (ξ.step a)) ∞ with h | h
    · rw [h]; exact le_top
    refine ENNReal.ofReal_le_of_le_toReal ?_
    have := hdegAux U c (fun _ => rfl) (fun _ => rfl) _ h
    simp only [L2F.mat29, inf_comm _ (U _)]
    exact sub_le_comm.1 this
  rw [intervalIntegral.integral_sub rangeInt hIntegrableEqInt, intervalIntegral.integral_finsetSum fun v _ => revA v] at key
  rw [L2F.mat60 hR hξ.1 hξ.2, mean]
  simp only [node, sum_add_distrib, ← mul_sum, SubHom.stepSub_2]
  linarith
variable {L} {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F} {ξ : L2F L.S}
def matrixLab (L : SubHom M hM) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (ξ : L2F L.S) (σ : Fin (2 * r) → ι) : ℝ :=
  -(r * ϑ) * ξ.mom1 + ϑ * (∑ v, cPair (L2F.ofLatEl (lab ϑ r z σ v)) (L.evalEq_14 (ν (σ v)) ξ) - (L.stepSub_2 ξ).toReal)
theorem matrixLabEq (hValuePos_4 : 0 < ϑ) (hz : ∀ i, StepStep (z i) ϑ (r * ϑ)) (ξ : L2F L.S) :
    (𝔼 σ : Fin (2 * r) → ι, matrixLab L ν ϑ r z ξ σ) = L.matrixEvalEq ν ϑ z ξ := by
  have coord : ∀ v, (𝔼 σ : Fin (2 * r) → ι, cPair (L2F.ofLatEl (lab ϑ r z σ v)) (L.evalEq_14 (ν (σ v)) ξ)) =
      𝔼 i, cPair (L2F.ofLatEl (subAux_72 ϑ r (z i) v)) (L.evalEq_14 (ν i) ξ) := fun v =>
    updateEqEq (fun i => cPair (L2F.ofLatEl (subAux_72 ϑ r (z i) v)) (L.evalEq_14 (ν i) ξ)) v
  have cellA : ∀ i, cPair (z i) (L.evalEq_14 (ν i) ξ) =
      -(r * ϑ) * ξ.mom1 + ϑ * ∑ v, cPair (L2F.ofLatEl (subAux_72 ϑ r (z i) v)) (L.evalEq_14 (ν i) ξ) := fun i => by
    rw [stepEq_18 hValuePos_4 (hz i), evalEqEq_27]
    rfl
  simp only [matrixLab, SubHom.matrixEvalEq, cellA, expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const,
    expect_sum_comm, coord]
  ring
omit [Fintype ι] [Nonempty ι] in
theorem matrixLabLePow (hξ : StepH ξ (r * ϑ)) (σ : Fin (2 * r) → ι) : matrixLab L ν ϑ r z ξ σ ≤ 3 * (r * ϑ) ^ 2 := by
  have hm : totalRank (M.Sub Unit) = 1 := hM
  have h₀ : (0 : ℝ) ≤ r * ϑ := by positivity
  have idealEqLog := rBound_6 L.hOneEq_3 h₀ hξ
  have mean := (abs_le.1 ((rBd5 L.hOneEq_3 ξ).trans idealEqLog)).1
  have algMapIff := sum_le_card_nsmul univ (fun v => cPair (L2F.ofLatEl (lab ϑ r z σ v)) (L.evalEq_14 (ν (σ v)) ξ)) (r * ϑ)
    fun v _ => (le_abs_self _).trans ((mulLeOfLeOneLeftOneBoundLe hm _ _).trans ((L.evalEqEq_11 _ ξ).trans_le idealEqLog))
  rw [card_fin, nsmul_eq_mul] at algMapIff
  push_cast at algMapIff
  have h₁ := mul_le_mul_of_nonneg_left ((sub_le_self _ (L.stepSub_2 ξ).toReal_nonneg).trans algMapIff) ϑ.coe_nonneg
  have h₂ := mul_le_mul_of_nonneg_left mean h₀
  rw [matrixLab]
  linarith
theorem rangeCoeNonneg (hValuePos_4 : 0 < ϑ) (hν : UnivFilterH ν π) (hπ : 2 * r * π ≤ 1) (hz : ∀ i, StepH (z i) (r * ϑ))
    (hξ : L.StepSubSubalgebraEndCond ν ϑ z ξ) : StepH ξ (r * ϑ) := by
  obtain ⟨finIdx, h', range⟩ := L.exMatIsUnit hν (show (0 : ℝ) < ϑ from hValuePos_4) (R := r * ϑ) (by positivity)
    (by nlinarith [ϑ.coe_nonneg]) z hz
  have : dist ξ finIdx ≤ 0 := by simpa using hξ.evalBd h'
  rwa [dist_le_zero.1 this]
theorem distLeMatrixLab (hξ : L.StepSubSubalgebraEndCond ν ϑ z ξ) (range : StepH ξ (r * ϑ)) {σ : Fin (2 * r) → ι}
    (h : Function.Injective (ν ∘ σ)) : ∃ Ξ : L2F L.S, (∀ s, L.evalEq_14 s Ξ = injectiveData hM ν ϑ r z σ s) ∧
      dist Ξ ξ ^ 2 ≤ intCoeff hM ν ϑ r z σ + radius ξ ^ 2 - matrixLab L ν ϑ r z ξ σ := by
  obtain ⟨H, htRank, torsionPoints, hdegAux⟩ := exliftA L h (lab ϑ r z σ)
  have ev : ∀ s, L.evalEq_14 s ((ϑ • H).shift (-(r * ϑ))) = injectiveData hM ν ϑ r z σ s := fun s => by
    rw [L.evalEqEq_21, L.evalEqEq_8, htRank, injectiveDataEqLab hM h]
  refine ⟨_, ev, ?_⟩
  have top22 : L.stepSub_2 H ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top torsionPoints
  have hNatAbsEqMul : L.stepSub_2 ((ϑ • H).shift (-(r * ϑ))) = ϑ * L.stepSub_2 H := by rw [L.natAbsEq_16, L.mulEq_109]
  have up := hξ.finrankBound_22 (ζ := (ϑ • H).shift (-(r * ϑ))) (hNatAbsEqMul ▸ ENNReal.mul_ne_top ENNReal.coe_ne_top top22)
  have dg := mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (valNonneg59 _) torsionPoints) (sq_nonneg (ϑ : ℝ))
  have low := mul_le_mul_of_nonneg_left (hdegAux ξ _ (by positivity) range hξ.1) ϑ.coe_nonneg
  have prod : cPair ((ϑ • H).shift (-(r * ϑ))) ξ = ϑ * cPair ξ H + -(r * ϑ) * ξ.mom1 := by
    rw [L2F.mat33, mat4, matE]
  simp only [SubHom.matrixEvalEq, ev, hNatAbsEqMul, ENNReal.toReal_mul, ENNReal.coe_toReal] at up
  simp only [Function.comp] at low
  rw [intIoi, intCoeff, ← ev 0, L.evalEqEq_11, injectiveDataEqLab_2 hM h, matrixLab]
  linarith
theorem distLeErr_2 (hValuePos_4 : 0 < ϑ) (hν : UnivFilterH ν π) (hπ : 2 * r * π ≤ 1) (hz : ∀ i, StepStep (z i) ϑ (r * ϑ))
    (hξ : L.StepSubSubalgebraEndCond ν ϑ z ξ) : ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 4 * r * ϑ ^ 2 + 14 * r ^ 4 * π * ϑ ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → ∀ s, dist (injectiveData hM ν ϑ r z σ s) (L.evalEq_14 s ξ) ^ 2 ≤ err σ := by
  have range := rangeCoeNonneg hValuePos_4 hν hπ (fun i => (hz i).2) hξ
  have opTgt : ∀ σ, Function.Injective (ν ∘ σ) → ∀ s, dist (injectiveData hM ν ϑ r z σ s) (L.evalEq_14 s ξ) ^ 2 ≤
      intCoeff hM ν ϑ r z σ + radius ξ ^ 2 - matrixLab L ν ϑ r z ξ σ := fun σ h s => by
    obtain ⟨Ξ, ev, powerSeriesCoeff_13⟩ := distLeMatrixLab hξ range h
    rw [← ev]
    exact (pow_le_pow_left₀ dist_nonneg (L.distBound_40 s Ξ ξ) 2).trans powerSeriesCoeff_13
  refine ⟨fun σ => intCoeff hM ν ϑ r z σ + radius ξ ^ 2 - matrixLab L ν ϑ r z ξ σ + 3 * (r * ϑ) ^ 2 * suppLeLog ν σ,
    fun σ => ?_, ?_, fun σ h s => ?_⟩
  · by_cases h : Function.Injective (ν ∘ σ)
    · simpa [suppLeLog, h] using (sq_nonneg _).trans (opTgt σ h 0)
    · have := matrixLabLePow (ν := ν) (z := z) range σ
      simp only [suppLeLog, h, ite_false, valueEqZero_227 hM h]
      linarith [sq_nonneg (radius ξ)]
  · simp only [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const, matrixLabEq hValuePos_4 hz,
      hξ.powEq_53]
    have h₁ := powBoundAux_164 hM hValuePos_4 hν hz
    have h₂ := mul_le_mul_of_nonneg_left (powBoundAux_139 (r := r) hν) (show (0 : ℝ) ≤ 3 * (r * ϑ) ^ 2 by positivity)
    linarith
  · simpa [suppLeLog, h] using opTgt σ h s
end APF.ResGeo.ExpectConst
end
end
/- P.M50908 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA ExpectConst
variable {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} {ι : Type} [Fintype ι]
variable [Nonempty ι] (hM : M.mass = 1) {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F}
omit [Nonempty ι] [Fintype ι] in
theorem injectiveDataNonneg (σ) : 0 ≤ injectiveData_2 hM ν ϑ r z σ := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [injectiveDataEqLab_2 hM h]
    exact mul_nonneg (sq_nonneg _) (valNonneg59 _)
  · rw [injectiveDataEqZero hM h]
omit [Nonempty ι] [Fintype ι] in
theorem stepCondInjectiveData (σ s) : StepH (injectiveData hM ν ϑ r z σ s) (r * ϑ) := stepCondInjectiveData_2 hM σ s
omit [Nonempty ι] [Fintype ι] in
theorem injectiveDataEq_2 (σ s s') : radius (injectiveData hM ν ϑ r z σ s) = radius (injectiveData hM ν ϑ r z σ s') := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [← sq_eq_sq₀ (valNN _) (valNN _)]
    simp only [injectiveDataEq_3 hM h, injectiveDataEqLab_3 hM h, powEq_118]
  · rw [injectiveDataEqZero_2 hM h, injectiveDataEqZero_2 hM h]
omit [Nonempty ι] [Fintype ι] in
theorem matrixBound_38 (hValuePos_4 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) (z₀ u : M.F)
    (h₀ : StepStep z₀ ϑ (r * ϑ)) (hu : ∀ i a, cPair (L2F.ofLatEl ((z i).step a)) u = cPair (L2F.ofLatEl (z₀.step a)) u) (s : K) :
    cPair z₀ u ≤ cPair (injectiveData hM ν ϑ r z σ s) u := by
  have pos := BinFm.aId (dataAux_2 _ h (ExpectConst.lab ϑ r z σ)) _ (valNeZero4 s) u
  rw [stepEq_18 hValuePos_4 h₀, matE (injectiveData hM ν ϑ r z σ s), matrixEq_280 hM h, matE u]
  refine add_le_add_right (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ pos) ϑ.coe_nonneg) _
  exact Finset.sum_congr rfl fun v _ => (hu (σ v) _).symm
omit [Nonempty ι] [Fintype ι] in
theorem injectiveDataEq (hValuePos_4 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) (z₀ : M.F)
    (h₀ : StepStep z₀ ϑ (r * ϑ)) (hu : ∀ i a, val ((z i).step a) = val (z₀.step a)) (s : K) :
    (injectiveData hM ν ϑ r z σ s).mom1 = z₀.mom1 := by
  have hm : totalRank (M.Sub Unit) = 1 := hM
  have cellA := stepEq_18 hValuePos_4 h₀ (L2F.const 1)
  simp only [L2F.cardEqC, matE _ (L2F.const 1), L2F.matEqMul, L2F.matIdEq, hm, one_mul, mul_one] at cellA
  rw [injectiveDataEqLab_3 hM h, cellA]
  simp only [ExpectConst.lab, subAux_72, hu]
  rfl
private theorem unifLeCard {c : ℝ} (hc : c ≤ 80) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) :
    4 * r * (ϑ : ℝ) ^ 2 + c * r ^ 4 * π * ϑ ^ 2 ≤ 5 * r * ϑ ^ 2 := by
  have h₁ : c * r ^ 3 * π ≤ 1 := le_trans (by gcongr) hπ
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show (0 : ℝ) ≤ r * ϑ ^ 2 by positivity)
  linarith
private theorem finrankLeMult {m : ℕ} (hm₀ : m ≠ 0) (hm : m ≤ 3) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) :
    80 * r ^ m * π ≤ 1 := by
  have : (r : ℝ) ^ m ≤ r ^ 3 := by
    rcases r.eq_zero_or_pos with rfl | hr
    · simp [hm₀]
    · exact pow_le_pow_right₀ (Nat.one_le_cast.2 hr) hm
  exact le_trans (by gcongr) hπ
theorem injectiveDataLePow (hValuePos_4 : 0 < ϑ) (hν : UnivFilterH ν π) (hπ : 80 * r ^ 3 * π ≤ 1) (hz : ∀ i, StepStep (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, (radius (injectiveData hM ν ϑ r z σ 0) ^ 2 -
      (𝔼 i, cPair (z i) (injectiveData hM ν ϑ r z σ (ν i))) + injectiveData_2 hM ν ϑ r z σ)) ≤ 5 * r * ϑ ^ 2 :=
  (powBoundAux_164 hM hValuePos_4 hν hz).trans (unifLeCard (by norm_num) (cardBdNonneg hν) hπ)
theorem distLeErr (L : SubHom M hM) (hValuePos_4 : 0 < ϑ) (hν : UnivFilterH ν π) (hπ : 80 * r ^ 3 * π ≤ 1)
    (hz : ∀ i, StepStep (z i) ϑ (r * ϑ)) {ξ : L2F L.S} (hξ : L.StepSubSubalgebraEndCond ν ϑ z ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * ϑ ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → ∀ s, dist (injectiveData hM ν ϑ r z σ s) (L.evalEq_14 s ξ) ^ 2 ≤ err σ := by
  have hπ₀ := cardBdNonneg hν
  have hπ₁ := finrankLeMult one_ne_zero (by norm_num) hπ₀ hπ
  have : 0 ≤ r * π := by positivity
  obtain ⟨err, h₀, h₁, h₂⟩ := distLeErr_2 hValuePos_4 hν (by linarith) hz hξ
  exact ⟨err, h₀, h₁.trans (unifLeCard (by norm_num) hπ₀ hπ), h₂⟩
section Compare
variable {N : FMS.{0} K} (hN : N.mass = 1) (φ : M.toSMS.Hom N.toSMS)
  (hφ : ∀ A : M.Sub Unit, FMS.rank (M := N) (φ.app Unit A) = FMS.rank A)
omit [Infinite K] in
private theorem distEq_71 (x y : M.F) : dist (FMS.mapF φ hφ x) (FMS.mapF φ hφ y) = dist x y :=
  L2F.dist30 _ _ _ (map_inf (φ.app Unit)) x y
omit [Fintype ι] [Nonempty ι] in
private theorem injectiveDataEq_4 (hValuePos_4 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) (s : K) :
    injectiveData hN ν ϑ r (fun i => FMS.mapF φ hφ (z i)) σ s = FMS.mapF φ hφ (injectiveData hM ν ϑ r z σ s) := by
  have hom := BinFm.appD φ hφ (dataAux_2 _ h (ExpectConst.lab ϑ r z σ))
    (dataAux_2 _ h (ExpectConst.lab ϑ r (fun i => FMS.mapF φ hφ (z i)) σ)) rfl (fun v => ?_) (s, 1)
  · rw [injectiveDataEqLab hN h, injectiveDataEqLab hM h, hom]
    apply L2F.ext
    funext a
    simp only [FMS.mapF, L2F.natAbsEqStep, L2F.stepBd hValuePos_4.ne', L2F.stepE2]
  · apply L2F.ext
    funext a
    change (L2F.ofLatEl (φ.app Unit (ExpectConst.lab ϑ r z σ v))).step a = φ.app Unit ((L2F.ofLatEl (ExpectConst.lab ϑ r z σ v)).step a)
    simp only [L2F.stepEqBot2]
    split_ifs
    exacts [(φ.app Unit).map_top'.symm, rfl, (φ.app Unit).map_bot'.symm]
omit [Field K] [Infinite K] in
private theorem jLeRk (hν : UnivFilterH ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {f : (Fin (2 * r) → ι) → ℝ} {B : ℝ}
    (hB : 0 < B) (h₀ : ∀ σ, 0 ≤ f σ) (hf : (𝔼 σ, f σ) ≤ B) : ∃ σ, Function.Injective (ν ∘ σ) ∧ f σ ≤ 2 * B := by
  have hπ₂ := finrankLeMult two_ne_zero (by norm_num) (cardBdNonneg hν) hπ
  have mean : (𝔼 σ, (f σ + 4 * B * suppLeLog ν σ)) ≤ 2 * B := by
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    have : (𝔼 σ : Fin (2 * r) → ι, suppLeLog ν σ) ≤ 1 / 4 := (powBoundAux_139 hν).trans (by linarith)
    nlinarith
  obtain ⟨σ, -, hσ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty mean
  by_cases h : Function.Injective (ν ∘ σ)
  · exact ⟨σ, h, by simpa [suppLeLog, h] using hσ⟩
  · simp only [suppLeLog, h, ite_false] at hσ
    linarith [h₀ σ]
private theorem distLeMul_83 (L : SubHom M hM) (L' : SubHom N hN) (hValuePos_4 : 0 < ϑ) (hν : UnivFilterH ν π)
    (hπ : 80 * r ^ 3 * π ≤ 1) (hr : 0 < r) (hz : ∀ i, StepStep (z i) ϑ (r * ϑ))
    (hz' : ∀ i, StepStep (FMS.mapF φ hφ (z i)) ϑ (r * ϑ)) {ξ : L2F L.S} {finIdx : L2F L'.S} (hξ : L.StepSubSubalgebraEndCond ν ϑ z ξ)
    (hAevalIffEval : L'.StepSubSubalgebraEndCond ν ϑ (fun i => FMS.mapF φ hφ (z i)) finIdx) (s : K) :
    dist (FMS.mapF φ hφ (L.evalEq_14 s ξ)) (L'.evalEq_14 s finIdx) ≤ 7 * √r * ϑ := by
  obtain ⟨e, e₀, e₁, e₂⟩ := distLeErr hM L hValuePos_4 hν hπ hz hξ
  obtain ⟨e', realAux_104, e₁', e₂'⟩ := distLeErr hN L' hValuePos_4 hν hπ hz' hAevalIffEval
  obtain ⟨σ, h, hσ⟩ := jLeRk hν hπ (f := fun σ => e σ + e' σ) (B := 10 * r * ϑ ^ 2) (by positivity)
    (fun σ => add_nonneg (e₀ σ) (realAux_104 σ)) (by rw [Finset.expect_add_distrib]; linarith)
  have h₁ := e₂ σ h s
  have h₂ := e₂' σ h s
  rw [← distEq_71 φ hφ] at h₁
  rw [injectiveDataEq_4 hM hN φ hφ hValuePos_4 h] at h₂
  refine (dist_triangle_left _ _ (FMS.mapF φ hφ (injectiveData hM ν ϑ r z σ s))).trans ?_
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow, mul_pow, Real.sq_sqrt r.cast_nonneg]
  have : (0 : ℝ) ≤ r * ϑ ^ 2 := by positivity
  nlinarith [sq_nonneg (dist (FMS.mapF φ hφ (injectiveData hM ν ϑ r z σ s)) (FMS.mapF φ hφ (L.evalEq_14 s ξ)) -
    dist (FMS.mapF φ hφ (injectiveData hM ν ϑ r z σ s)) (L'.evalEq_14 s finIdx))]
end Compare
omit hM in
private theorem inlBoundBound {hM : M.mass = 1} (L : SubHom M hM) (hValuePos_4 : (0 : ℝ) < ϑ) (hν : UnivFilterH ν π)
    (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ} (hr : R ≤ r * ϑ) (hz : ∀ i, StepH (z i) R) {ξ : L2F L.S}
    (hξ : L.StepSubSubalgebraEndCond ν ϑ z ξ) : ∃ ζ, L.StepSubSubalgebraEndCond ν ϑ (fun i => (z i).discretize ϑ 0 hValuePos_4) ζ ∧ dist ξ ζ ≤ ϑ := by
  have hm : totalRank (M.Sub Unit) = 1 := hM
  have hπ₀ := cardBdNonneg hν
  have hπ₁ := finrankLeMult one_ne_zero (by norm_num) hπ₀ hπ
  have : 0 ≤ r * π := by positivity
  obtain ⟨ζ, hζ, -⟩ := L.exMatIsUnit hν hValuePos_4 (R := r * ϑ) (by positivity) (by nlinarith) _
    fun i => (inlBound_4 hValuePos_4 (hz i) hr).2
  refine ⟨ζ, hζ, (hξ.evalBd hζ).trans (Finset.expect_le Finset.univ_nonempty fun i _ => ?_)⟩
  simpa [hm] using L2F.distLeMul (θ := 0) hValuePos_4 (z i)
theorem appStepCond {N : FMS.{0} K} (hN : N.mass = 1) (φ : M.toSMS.Hom N.toSMS)
    (hφ : ∀ A : M.Sub Unit, FMS.rank (M := N) (φ.app Unit A) = FMS.rank A) (L : SubHom M hM) (L' : SubHom N hN)
    (hValuePos_4 : 0 < ϑ) (hν : UnivFilterH ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ} (hR : 0 ≤ R) (hr : R + ϑ ≤ r * ϑ)
    (hz : ∀ i, StepH (z i) R) {ξ : L2F L.S} {finIdx : L2F L'.S} (hξ : L.StepSubSubalgebraEndCond ν ϑ z ξ)
    (hAevalIffEval : L'.StepSubSubalgebraEndCond ν ϑ (fun i => FMS.mapF φ hφ (z i)) finIdx) (s : K) :
    dist (FMS.mapF φ hφ (L.evalEq_14 s ξ)) (L'.evalEq_14 s finIdx) ≤ 9 * √r * ϑ := by
  have pos : (0 : ℝ) < ϑ := hValuePos_4
  have hr₁ : (1 : ℝ) ≤ r := le_of_mul_le_mul_right (by linarith) pos
  have hr' : R ≤ r * ϑ := by linarith
  have hz' : ∀ i, StepH (FMS.mapF φ hφ (z i)) R := fun i =>
    ⟨(congrArg (φ.app Unit) (hz i).1).trans (map_top _), fun a ha =>
      (congrArg (φ.app Unit) ((hz i).2 a ha)).trans (map_bot _)⟩
  obtain ⟨ζ, hζ, d⟩ := inlBoundBound L pos hν hπ hr' hz hξ
  obtain ⟨ζ', hζ', d'⟩ := inlBoundBound L' pos hν hπ hr' hz' hAevalIffEval
  have cellA := distLeMul_83 hM hN φ hφ L L' hValuePos_4 hν hπ (by exact_mod_cast hr₁)
    (fun i => inlBound_4 pos (hz i) hr') (fun i => inlBound_4 pos (hz' i) hr') hζ hζ' s
  have h₁ := (distEq_71 φ hφ _ _).trans_le ((L.distBound_40 s ξ ζ).trans d)
  have h₂ := (L'.distBound_40 s finIdx ζ').trans d'
  have h₃ := dist_triangle4_right (FMS.mapF φ hφ (L.evalEq_14 s ξ)) (L'.evalEq_14 s finIdx) (FMS.mapF φ hφ (L.evalEq_14 s ζ)) (L'.evalEq_14 s ζ')
  have h₄ : (ϑ : ℝ) ≤ √r * ϑ := le_mul_of_one_le_left pos.le (Real.one_le_sqrt.2 hr₁)
  linarith
end APF.ResGeo
end
end
/- P.M40626 -/
section
open scoped BigOperators
noncomputable section
namespace APF.ResGeo.MatIsSymmCases
open Finset ExpectConst
variable {ι K : Type} [Fintype ι] {ν : ι → K} {π : ℝ}
theorem cardAux_37 [Nonempty ι] (h : Function.Injective ν) : UnivFilterH ν (1 / Fintype.card ι) := fun c => by
  classical
  have pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  rw [one_div, inv_mul_cancel₀ pos.ne', Nat.cast_le_one]
  exact card_le_one.2 fun i hi j hj => h ((mem_filter.1 hi).2.trans (mem_filter.1 hj).2.symm)
open Classical in
def injectiveAux_38 [Zero K] (ν : ι → K) {k : ℕ} (σ : Fin k → ι) : ℝ :=
  if Function.Injective (ν ∘ σ) ∧ ∀ v, ν (σ v) ≠ 0 then 0 else 1
omit [Fintype ι] in
theorem injectiveNonneg [Zero K] {k : ℕ} (σ : Fin k → ι) : 0 ≤ injectiveAux_38 ν σ := by
  unfold injectiveAux_38
  split_ifs <;> norm_num
omit [Fintype ι] in
theorem injectiveNeZero_2 [Zero K] {k : ℕ} {σ : Fin k → ι} (h : injectiveAux_38 ν σ < 1) :
    Function.Injective (ν ∘ σ) ∧ ∀ v, ν (σ v) ≠ 0 := by
  by_contra hn
  simp only [injectiveAux_38, hn, ite_false, lt_self_iff_false] at h
theorem injectiveLePow_2 [Nonempty ι] [Zero K] (hν : UnivFilterH ν π) (k : ℕ) :
    (𝔼 σ : Fin k → ι, injectiveAux_38 ν σ) ≤ (k ^ 2 / 2 + k) * π := by
  classical
  have point : ∀ σ : Fin k → ι, injectiveAux_38 ν σ ≤ (if Function.Injective (ν ∘ σ) then (0 : ℝ) else 1) +
      ∑ v, if ν (σ v) = 0 then (1 : ℝ) else 0 := fun σ => by
    have h₀ : (0 : ℝ) ≤ ∑ v, if ν (σ v) = 0 then (1 : ℝ) else 0 := sum_nonneg fun _ _ => by positivity
    by_cases h : Function.Injective (ν ∘ σ)
    swap
    · simp only [injectiveAux_38, h, false_and, ite_false]
      linarith
    by_cases h' : ∀ v, ν (σ v) ≠ 0
    · simp [injectiveAux_38, h, h']
    obtain ⟨v, hvAux⟩ : ∃ v, ν (σ v) = 0 := by simpa using h'
    have := single_le_sum (f := fun v => if ν (σ v) = 0 then (1 : ℝ) else 0) (fun _ _ => by positivity) (mem_univ v)
    simpa only [injectiveAux_38, h, h', hvAux, and_false, ite_true, ite_false, zero_add] using this
  refine (expect_le_expect fun σ _ => point σ).trans ?_
  rw [expect_add_distrib, expect_sum_comm, add_mul]
  refine add_le_add (injectiveLePow hν k) ?_
  have := sum_le_card_nsmul univ _ π fun (v : Fin k) _ =>
    (updateEqEq (fun i => if ν i = 0 then (1 : ℝ) else 0) v).trans_le (posCardLe_2 hν 0)
  simpa only [card_fin, nsmul_eq_mul] using this
end APF.ResGeo.MatIsSymmCases
end
end
/- P.M89781 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
variable {A : AGG}
theorem stepCondRes (P) {y : A.M.F} {δ R : ℝ} :
    (StepH y R → StepH (A.reduceFil P y) R) ∧ (StepStep y δ R → StepStep (A.reduceFil P y) δ R) :=
  stepH6 _ (A.rank_red P) (A.redEqTop2 P)
theorem existsImpSubsetRfl {y : A.M.F} (h : A.IsFinGenerated y) : ∃ I, RenamingDisjoint I y :=
  h.exElimInrSr.imp fun I hI => moveEq_3 fun t => FMS.sMem3 (hI I subset_rfl t)
variable {d : ArakDeg A} {C : ℝ}
namespace IsRat
variable {y : A.M.F} {R B : ℝ}
end IsRat
theorem stepEq_32 (_hA : NumMap d C) {z : A.M.F} (h : A.IsFinGenerated z) {ϑ : ℝ} (hValuePos_4 : 0 < ϑ) {r : ℕ} (hz : StepStep z ϑ (r * ϑ)) :
    (∀ a, A.IsFinGenerated (L2F.ofLatEl (z.step a))) ∧
    ϑ * ∑ v : Fin (2 * r), d.D (L2F.ofLatEl (z.step (((v : ℕ) + 1 - r) * ϑ))) = d.D z := by
  refine ⟨fun a => .adjTop (h.2 a), ?_⟩
  rw [ArakDeg.D, StepLog.stepEqIoc hValuePos_4 hz d.deg d.degEqZero d.degEqZero2 le_rfl, ← mul_neg, ← Finset.sum_neg_distrib]
  simp only [d.degE]
  refine congrArg _ (Finset.sum_bij (fun v _ => (v : ℕ) + 1 - (r : ℤ)) (fun v _ => ?_) (fun v _ w _ e => ?_)
    (fun i hi => ?_) fun v _ => by push_cast; rfl)
  · rw [Finset.mem_Ioc]
    omega
  · exact Fin.ext (by omega)
  · rw [Finset.mem_Ioc] at hi
    exact ⟨⟨(i + r - 1).toNat, by omega⟩, Finset.mem_univ _, by simp only; omega⟩
end APF.ResGeo
end
end
/- P.M05596 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
def towerOfSubRead {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {D : DigMod W} {n : ℕ} {η l : ℝ}
    (T : SubRead D n η l) (h : WinOK p η l) : TowerConstsAux W n l η where
  G := T.G
  q := T.q
  f := T.f
  valEqZero21 E _ := T.valEqZero21 E
  eqvReflMat := T.eqvReflMat
  hLe_15 j hj := T.diffHj j j le_rfl hj
  hLe_22 j hj E hE := by simpa using T.mul30 j hj (-1) E hE
  zMod_24 j hj E E' _ _ := T.zMod_24 j hj E E'
  diffHj := T.lamGt2
  hPowEqMul j hj E hE := ⟨(T.matEqMul2 j hj E hE).2, SrcSrc.hELeRfl T (by linarith [h.seven_le]) hj hE⟩
  zModGt2 j hj α hα := by
    simpa only [SrcSrc.toNNRealId4 _ _ hα.1] using (T.zModGt2 j hj _ (Real.toNNReal_le_one.2 hα.2)).1
  zModGt_5 j hj α hα := by
    simpa only [SrcSrc.toNNRealId4 _ _ hα.1] using (T.zModGt2 j hj _ (Real.toNNReal_le_one.2 hα.2)).2.1
  toNNRealEqPow _ hj _ hα _ hE := SrcSrc.toNNRealEqPow T hj h hα hE
  hLt2 := T.hLt2
  diagonalLePow := T.diagonalLePow
  hLamBd := T.hLamBd
  eqvInd := T.eqvInd
  valuationLeOne_2 := T.eqvEqv
  hPowEqLog := T.hPowEqLog
  lam12 j hj E₁ E₂ hE := (T.spanGtIndicator j hj 1 le_rfl E₁ E₂ hE).2.2.2
  hSubDvd j hj _ _ _ _ hE hs := SrcSrc.OnePt.stepModEq (y := PPF.mul (hiEndNNReal η l) (T.G j)) (T.hLt3 j hj) hE hs
  toNNRealSubm4 _ hj _ hr _ _ hE := SrcSrc.toNNRealSubm4 T hj hE h.seven_le hr
  hLamGt j hj ρ hρ E hE := ⟨(T.toNNRealLePow j hj ρ hρ).1.isCentered E hE, (T.toNNRealLePow j hj ρ hρ).2 E hE⟩
  lam13 j hj ϱ hLamBd3 E E' hE := by
    have line : isHomMap E E' p = fun ω => E ω + p * E' ω := funext fun ω => by rw [isHomMap, Int.cast_natCast]
    exact line ▸ T.submoduleZMod_38 j hj _ ϱ (Real.toNNReal_le_iff_le_coe.2 hLamBd3) E E' hE
  toNNRealDist _ hj _ _ s _ _ _ hk hc hα hα₁ hE := SrcSrc.toNNRealDist T hj hE hk hc h hα hα₁ s
  distLeMul6 _ hj _ _ s _ _ hk hc hE := SrcSrc.distLeMul6 T hj hE hk hc s
end APF.ResGeo
end
end
/- P.M35359 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
open Classical in
def resAtTop {A : AGG} (d : ArakDeg A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), ExpSr (p := p) (A.res p) n η Λ → Prop) : Prop :=
  ∀ (n C₀ : ℕ) (C₁ : ℝ), 10 ≤ C₀ → ∃ b₀ : ℕ, ∀ b ≥ b₀, ∃ C : ℕ, ∀ᶠ J : ℝ in atTop,
    ∀ Λ : Finset ℝ, (∀ l ∈ Λ, Real.log J ^ b / 2 ≤ l ∧ l ≤ Real.log J ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hiEnd ((Real.log J)⁻¹ ^ 2) l ≤ lo ((Real.log J)⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        ExpSr (p := p) (A.res p) n ((Real.log J)⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').SmMod2 ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : MSS → ℤ), C * Real.log J ≤ z → z ≤ C₁ * J → MesUnif J z L →
        ∃ (y : A.M.F) (suppLeLog : Finset ℕ), A.IsFinGenerated y ∧ y.mom1 = 0 ∧
          y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * lo ((Real.log J)⁻¹ ^ 2) l * winMass ((Real.log J)⁻¹ ^ 2) * z +
            Real.log J ^ C ∧
          (suppLeLog.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ suppLeLog → ∀ (E : MSS → ZMod ((p : ℕ) ^ n)) (I : Finset MAI), LocU E →
            SampPart.IsSuppOn (Setoid.ker E) I → SampPart.IsSuppOn (Setoid.ker L) I →
            sz3 I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.reduceFil p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
              2 * (Real.log J)⁻¹ ^ 5
end APF.ResGeo
end
end
