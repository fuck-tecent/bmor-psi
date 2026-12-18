import Conjectures.Goldbach.AlreadFourTerm.Abc.ArithmeticConstants
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M23734 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.B
open APF APF.Ultralimits Arithmetic.G
open APF.PPM (sm6 mat7 UFRep)
theorem sumNil {α : Type} (l : List α) (F G : α → ℝ) (e : ℝ) (h : ∀ x ∈ l, |F x - G x| ≤ e) :
    |(l.map F).sum - (l.map G).sum| ≤ l.length * e := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have e1 : (List.map F (a :: l)).sum - (List.map G (a :: l)).sum =
        (F a - G a) + ((l.map F).sum - (l.map G).sum) := by
      simp only [List.map_cons, List.sum_cons]; ring
    rw [e1, List.length_cons]
    push_cast
    calc _ ≤ |F a - G a| + |(l.map F).sum - (l.map G).sum| := abs_add_le _ _
      _ ≤ e + l.length * e := add_le_add h1 h2
      _ = (l.length + 1) * e := by ring
theorem sumSumNil {α : Type} (l : List α) (F : α → ℝ) (e : ℝ) (h : ∀ x ∈ l, |F x| ≤ e) :
    |(l.map F).sum| ≤ l.length * e := by
  have := sumNil l F (fun _ => 0) e fun x hx => by rw [sub_zero]; exact h x hx
  have e0 : (l.map fun _ => (0 : ℝ)).sum = 0 := by simp
  rwa [e0, sub_zero] at this
theorem sumEq_516 {α : Type} (l : List α) (F : α → ℝ) (c : ℝ) :
    (l.map fun f => F f / c).sum = (l.map F).sum / c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, add_div]
theorem mulBoundAux_496 {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
theorem mulBoundAux_341 {x y z X Y Z : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) (hz : |z| ≤ Z) : |x * y * z| ≤ X * Y * Z :=
  mulBoundAux_496 (mulBoundAux_496 hx hy) hz
theorem subBound_55 {L D ℓ δ : ℝ} (hℓ : 0 < ℓ) (h : |L - ℓ * D| ≤ δ * ℓ) : |D - L / ℓ| ≤ δ := by
  have e : D - L / ℓ = (ℓ * D - L) / ℓ := by rw [sub_div, mul_div_cancel_left₀ _ hℓ.ne']
  rw [e, abs_div, abs_of_pos hℓ, div_le_iff₀ hℓ, abs_sub_comm]
  exact h
theorem mulLeSum_7 {α : Type} (l : List α) (c SubMembershipMemPtsCond LT : α → ℝ) (A SubgroupZModCond ℓ : ℝ) (hℓ : 0 < ℓ)
    (h : A * SubgroupZModCond ≤ (l.map fun f => c f * (SubMembershipMemPtsCond f + LT f)).sum) :
    A * (SubgroupZModCond / ℓ) ≤ (l.map fun f => c f * (SubMembershipMemPtsCond f / ℓ + LT f / ℓ)).sum := by
  have e : (l.map fun f => c f * (SubMembershipMemPtsCond f / ℓ + LT f / ℓ)) = l.map fun f => c f * (SubMembershipMemPtsCond f + LT f) / ℓ :=
    List.map_congr_left fun f _ => by ring
  rw [e, sumEq_516, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h hℓ.le
theorem sumBound_207 {α : Type} (l : List α) (F : α → ℕ) (a : α) (h : a ∈ l) : F a ≤ (l.map F).sum := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega
theorem sumBound_76 {α : Type} (l : List α) (a a' g mvPolyGt_4 sqrtAux_3 MvPolyDerivationCarrier DualCarrier : α → ℝ) (γ algebraMapRatFunc algebraicClosureAux_4 k ε η : ℝ)
    (hg : ∀ f ∈ l, 0 ≤ g f ∧ g f ≤ k) (ha : ∀ f ∈ l, 0 ≤ a f ∧ a f ≤ 2) (ha' : ∀ f ∈ l, |a' f - a f| ≤ ε)
    (hP : ∀ f ∈ l, |MvPolyDerivationCarrier f - mvPolyGt_4 f| ≤ η) (hT : ∀ f ∈ l, |DualCarrier f - sqrtAux_3 f| ≤ η)
    (hP1 : ∀ f ∈ l, |MvPolyDerivationCarrier f| ≤ 1) (cofNorm : ∀ f ∈ l, |DualCarrier f| ≤ 1) (hK1 : |algebraicClosureAux_4| ≤ 1) (hK : |algebraicClosureAux_4 - algebraMapRatFunc| ≤ η)
    (hγ : 0 ≤ γ ∧ γ ≤ k) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (h : ((l.map fun f => a f * g f).sum - γ) * algebraMapRatFunc ≤ (l.map fun f => a f * g f * (mvPolyGt_4 f + sqrtAux_3 f)).sum) :
    ((l.map fun f => a' f * g f).sum - γ) * algebraicClosureAux_4 ≤ (l.map fun f => a' f * g f * (MvPolyDerivationCarrier f + DualCarrier f)).sum +
      ((l.length : ℝ) * (ε * k) + ((l.length : ℝ) * (2 * k) + k) * η +
        (l.length : ℝ) * (ε * k * 2 + 2 * k * (η + η))) := by
  have hk : 0 ≤ k := hγ.1.trans hγ.2
  have e1 : |(l.map fun f => a' f * g f).sum - (l.map fun f => a f * g f).sum| ≤ l.length * (ε * k) :=
    sumNil l _ _ _ fun f hf => by
      rw [← sub_mul, abs_mul, abs_of_nonneg (hg f hf).1]
      exact mul_le_mul (ha' f hf) (hg f hf).2 (hg f hf).1 hε
  have e2 : |(l.map fun f => a f * g f).sum| ≤ l.length * (2 * k) :=
    sumSumNil l _ _ fun f hf => by
      rw [abs_of_nonneg (mul_nonneg (ha f hf).1 (hg f hf).1)]
      exact mul_le_mul (ha f hf).2 (hg f hf).2 (hg f hf).1 (by norm_num)
  have e4 := sumNil l (fun f => a' f * g f * (MvPolyDerivationCarrier f + DualCarrier f)) (fun f => a f * g f * (mvPolyGt_4 f + sqrtAux_3 f))
    (ε * k * 2 + 2 * k * (η + η)) fun f hf => by
      have eeImpl : a' f * g f * (MvPolyDerivationCarrier f + DualCarrier f) - a f * g f * (mvPolyGt_4 f + sqrtAux_3 f) =
          (a' f - a f) * g f * (MvPolyDerivationCarrier f + DualCarrier f) + a f * g f * ((MvPolyDerivationCarrier f - mvPolyGt_4 f) + (DualCarrier f - sqrtAux_3 f)) := by ring
      have hg' : |g f| ≤ k := by rw [abs_of_nonneg (hg f hf).1]; exact (hg f hf).2
      have ha2Aux : |a f| ≤ 2 := by rw [abs_of_nonneg (ha f hf).1]; exact (ha f hf).2
      have hs : |MvPolyDerivationCarrier f + DualCarrier f| ≤ 2 := (abs_add_le _ _).trans (by linarith [hP1 f hf, cofNorm f hf])
      have hd : |(MvPolyDerivationCarrier f - mvPolyGt_4 f) + (DualCarrier f - sqrtAux_3 f)| ≤ η + η := (abs_add_le _ _).trans (add_le_add (hP f hf) (hT f hf))
      rw [eeImpl]
      exact (abs_add_le _ _).trans (add_le_add (mulBoundAux_341 (ha' f hf) hg' hs) (mulBoundAux_341 ha2Aux hg' hd))
  have inlEq_61 : |((l.map fun f => a' f * g f).sum - (l.map fun f => a f * g f).sum) * algebraicClosureAux_4| ≤ l.length * (ε * k) * 1 :=
    mulBoundAux_496 e1 hK1
  have hSumEqBy_4 : |(l.map fun f => a f * g f).sum - γ| ≤ l.length * (2 * k) + k := by
    rw [abs_le] at e2 ⊢; constructor <;> linarith [hγ.1, hγ.2]
  have inlEqInr_2 := mulBoundAux_496 hSumEqBy_4 hK
  have hSumEq_46 : ((l.map fun f => a' f * g f).sum - γ) * algebraicClosureAux_4 - ((l.map fun f => a f * g f).sum - γ) * algebraMapRatFunc =
      ((l.map fun f => a' f * g f).sum - (l.map fun f => a f * g f).sum) * algebraicClosureAux_4 +
        ((l.map fun f => a f * g f).sum - γ) * (algebraicClosureAux_4 - algebraMapRatFunc) := by ring
  rw [abs_le] at inlEq_61 inlEqInr_2 e4
  nlinarith [inlEq_61.1, inlEq_61.2, inlEqInr_2.1, inlEqInr_2.2, e4.1, e4.2]
def hyperfilterCofiniteEqAtTop (J : ℕ → ℝ) (hJA : Tendsto J atTop atTop) (n : ℕ) : UFTopUnif :=
  ⟨hyperfilter ℕ, by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite, J, hJA, n⟩
def uniformOnAux_2 {V ι : Type} (y : ℕ → V → ι → ℤ) : V → ι → unifOnA := fun v l i => y i v l
theorem tendstoBound_28 {R : UFTopUnif} {z : ℕ → ℝ} {b c : ℝ}
    (h : ∀ᶠ i in (R.U : Filter ℕ), b * R.J i ≤ z i ∧ z i ≤ c * R.J i) (hb : 0 ≤ b) :
    Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.logLeRk2 z)) ∧ b ≤ R.logLeRk2 z ∧ R.logLeRk2 z ≤ c := by
  have hb' : ∀ᶠ i in (R.U : Filter ℕ), b ≤ z i / R.J i ∧ z i / R.J i ≤ c := by
    filter_upwards [h, (UFTopUnif.tendstoFilter (R := R)).eventually_gt_atTop 0] with i hi hJA
    exact ⟨(le_div_iff₀ hJA).2 hi.1, (div_le_iff₀ hJA).2 hi.2⟩
  have ht : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.logLeRk2 z)) :=
    UFTopUnif.tendstoFilter_2 (C := c) (hb'.mono fun i hi => (abs_of_nonneg (hb.trans hi.1)).trans_le hi.2)
  exact ⟨ht, ge_of_tendsto ht (hb'.mono fun _ hi => hi.1), le_of_tendsto ht (hb'.mono fun _ hi => hi.2)⟩
theorem valueEqZero_1116 {R : UFTopUnif} {z : ℕ → ℝ} (h0 : ∀ i, 0 ≤ z i) (h : ∀ i : ℕ, (i : ℝ) * z i ≤ R.J i)
    (hJA : ∀ i : ℕ, (i : ℝ) ≤ R.J i) : R.logLeRk2 z = 0 := by
  unfold UFTopUnif.logLeRk2
  refine UFTopUnif.limsupReal ?_
  have extAux : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ i := (eventually_ge_atTop 1).filter_mono R.hU
  refine squeeze_zero' ?_ ?_ (tendsto_one_div_atTop_nhds_zero_nat.mono_left R.hU)
  · filter_upwards [extAux] with i hi
    exact div_nonneg (h0 i) ((Nat.cast_nonneg i).trans (hJA i))
  · filter_upwards [extAux] with i hi
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have hJ' : 0 < R.J i := lt_of_lt_of_le (by linarith) (hJA i)
    rw [div_le_div_iff₀ hJ' (by linarith)]
    linarith [h i]
theorem expBound_31 (x : ℤ) : |(x : ℝ)| ≤ Real.exp (intHt x) := by
  rw [intHt, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]; exact le_max_right _ _
theorem eventuallyOfForall_3 {R : UFTopUnif} (u : unifOnA) (C : ℝ) (h : ∀ i, intHt (u i) ≤ C * R.J i) : R.FilterExp2 u :=
  ⟨C, Eventually.of_forall fun i => by
    have := (expBound_31 (u i)).trans (Real.exp_le_exp.2 (h i))
    simpa [Int.cast_abs] using this⟩
theorem logEq_231 {x : ℤ} (hx : 0 < x) : Real.log ((x.toNat : ℕ) : ℝ) = intHt x := by
  have h1 : ((x.toNat : ℕ) : ℝ) = (x : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hx.le
  have h1Impl : (1 : ℤ) ≤ x := by omega
  have h2 : (1 : ℝ) ≤ x := by exact_mod_cast h1Impl
  rw [h1, intHt, abs_of_pos (by linarith), max_eq_right h2]
theorem comapLeOne {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ℤ) (x x' : sm6 (IhCases ι V)) : |comapA p dep N y x x'| ≤ 1 := by
  unfold comapA
  generalize x.eval (submodSubfield_11 p dep N y) = A
  generalize x'.eval (submodSubfield_11 p dep N y) = B
  have h1 : Module.finrank (ResGeo.PFC p) B ≤ Module.finrank (ResGeo.PFC p) ↥(A ⊔ B) :=
    Submodule.finrank_mono le_sup_right
  have h2 := Submodule.finrank_le (A ⊔ B)
  have h1Impl := (Nat.cast_le (α := ℝ)).2 h1
  have h2' := (Nat.cast_le (α := ℝ)).2 h2
  have h0 := Nat.cast_nonneg (α := ℝ) (Module.finrank (ResGeo.PFC p) B)
  rw [abs_le, PPM.relativeFinrank]
  constructor
  · exact le_trans (by norm_num) (div_nonneg (by linarith) (Nat.cast_nonneg _))
  · exact div_le_one_of_le₀ (by linarith) (Nat.cast_nonneg _)
theorem nilEventuallyMem {α β : Type} {F : Filter β} (l : List α) {P : α → β → Prop}
    (h : ∀ a ∈ l, ∀ᶠ x in F, P a x) : ∀ᶠ x in F, ∀ a ∈ l, P a x := by
  induction l with
  | nil => exact Eventually.of_forall fun _ a ha => by simp at ha
  | cons b l ih =>
    filter_upwards [h b List.mem_cons_self, ih fun a ha => h a (List.mem_cons_of_mem _ ha)] with x hb hl
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    exacts [hb, hl a ha]
theorem pairwiseGt {α β : Type} {l : List α} {P : β → α → α → Prop} (h : ∀ b, l.Pairwise (P b)) :
    l.Pairwise (fun x x' => ∀ b, P b x x') := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    exact List.pairwise_cons.2 ⟨fun x hx b => (List.pairwise_cons.1 (h b)).1 x hx,
      ih fun b => (List.pairwise_cons.1 (h b)).2⟩
def mvPLeCard (T : FinRules) : List (sm6 (IhCases T.ι T.V) × sm6 (IhCases T.ι T.V)) :=
  T.rules.flatMap fun r => (r.S, r.K T.o) :: r.pl.flatMap fun f => [(r.S, f.P), (r.S, .atom (.t r.z {f.ϖ} r.θ))]
theorem memFlatMapMemConsSelfMem {T : FinRules} {r : SmRules T.ι T.V} (hr : r ∈ T.rules) : (r.S, r.K T.o) ∈ mvPLeCard T :=
  List.mem_flatMap.2 ⟨r, hr, List.mem_cons_self⟩
theorem memFlatMapMemConsOfMemMem {T : FinRules} {r : SmRules T.ι T.V} (hr : r ∈ T.rules) {f : MatAct T.ι T.V} (hf : f ∈ r.pl) :
    (r.S, f.P) ∈ mvPLeCard T :=
  List.mem_flatMap.2 ⟨r, hr, List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, List.mem_cons_self⟩)⟩
theorem submodMembership_156 {T : FinRules} {r : SmRules T.ι T.V} (hr : r ∈ T.rules) {f : MatAct T.ι T.V} (hf : f ∈ r.pl) :
    (r.S, sm6.atom (IhCases.t r.z {f.ϖ} r.θ)) ∈ mvPLeCard T :=
  List.mem_flatMap.2 ⟨r, hr, List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf,
    List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩)⟩
theorem forAllDataLeAdd {T : FinRules} (hT : T.ArBd) {r : SmRules T.ι T.V} (hr : r ∈ T.rules) :
    (0 ≤ r.γ ∧ r.γ ≤ T.k) ∧ ∀ f ∈ r.pl, f.P.ForAllA (IhCases.SrLam T.k) ∧ 0 ≤ f.g + r.θ ∧ f.g + r.θ ≤ T.k := by
  obtain ⟨-, hK, -⟩ := hT.rule r hr
  obtain ⟨h0, hl⟩ := (sm6.forAllD _ _ _).1 hK
  refine ⟨⟨h0.1.2.2.1, h0.1.2.2.2⟩, fun f hf => ?_⟩
  have h := hl _ (List.mem_map.2 ⟨f, hf, rfl⟩)
  exact ⟨h.1.mono fun a ha => ha.1, h.2.1.2.1, h.2.1.2.2⟩
theorem forAllData_5 {T : FinRules} (hT : T.ArBd) :
    ∀ q ∈ mvPLeCard T, q.1.ForAllA (IhCases.SrLam T.k) ∧ q.2.ForAllA (IhCases.SrLam T.k) := by
  intro q hq
  obtain ⟨r, hr, hq⟩ := List.mem_flatMap.1 hq
  obtain ⟨hS, hK, -⟩ := hT.rule r hr
  rcases List.mem_cons.1 hq with rfl | hq
  · exact ⟨hS, hK.mono fun a ha => ha.1⟩
  · obtain ⟨f, hf, hq⟩ := List.mem_flatMap.1 hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨hS, ((forAllDataLeAdd hT hr).2 f hf).1⟩
    · rw [List.mem_singleton] at hq
      subst hq
      exact ⟨hS, ⟨Finset.singleton_nonempty _, hS.2⟩⟩
section MvPolyAevalCond
variable {T : FinRules} (hT : T.ArBd) {J : ℕ → ℝ} (hJA : Tendsto J atTop atTop) {y : ℕ → T.V → T.ι → ℤ}
  (hV : ∀ i : ℕ, (i : ℝ) ≤ J i ∧ T.Val i (J i) (y i))
include hT hV
theorem mulBoundAux_123 (i : ℕ) (v : T.V) (l : T.ι) : intHt (y i v l) ≤ 2 * J i := by
  have hk0Aux : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have hJ0Aux : 0 ≤ J i := (Nat.cast_nonneg i).trans (hV i).1
  have ht := (hT.tau l).2
  have hk1Aux : (0 : ℝ) < 1 / T.k := one_div_pos.2 hk0Aux
  exact ((hV i).2.adm v l).trans (mul_le_mul_of_nonneg_right (by linarith) hJ0Aux)
theorem cardOneDivPos_2 (v : T.V) : NatAbsMin (hyperfilterCofiniteEqAtTop J hJA T.n) T.τ (uniformOnAux_2 y v) := by
  intro l
  have hk0Aux : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have hk1Aux : (0 : ℝ) < 1 / T.k := one_div_pos.2 hk0Aux
  refine ⟨eventuallyOfForall_3 _ 2 fun i => mulBoundAux_123 hT hV i v l, ?_⟩
  have := (tendstoBound_28 (R := hyperfilterCofiniteEqAtTop J hJA T.n) (z := fun i => intHt (y i v l)) (b := 0) (c := T.τ l - 1 / T.k)
    (Eventually.of_forall fun i => ⟨by rw [zero_mul]; exact Real.log_nonneg (le_max_left _ _),
      (hV i).2.adm v l⟩) le_rfl).2.2
  exact lt_of_le_of_lt this (by linarith)
theorem mulBoundLogNonneg (v : T.V) (hvAux : v ∈ T.small) : G.LogMaxCond (hyperfilterCofiniteEqAtTop J hJA T.n) (uniformOnAux_2 y v) := fun l =>
  ⟨eventuallyOfForall_3 _ 2 fun i => mulBoundAux_123 hT hV i v l,
    valueEqZero_1116 (fun i => Real.log_nonneg (le_max_left _ _)) (fun i => (hV i).2.small v hvAux l) fun i => (hV i).1⟩
theorem uniformOnEqZero : uniformOnAux_2 y T.o = 0 := by
  funext l i
  show y i T.o l = 0
  rw [(hV i).2.zero]
  rfl
theorem inlInrEq_5 {r : SmRules T.ι T.V} (hr : r ∈ T.rules) (l : T.ι) :
    r.ω l = T.τ l ∨ r.ω l = 0 ∧ uniformOnAux_2 y r.z l = 0 := by
  by_cases h : r.ω l = T.τ l
  · exact Or.inl h
  · exact Or.inr ⟨(((hV 0).2.wt r hr l).resolve_left h).1,
      funext fun i => (((hV i).2.wt r hr l).resolve_left h).2⟩
theorem valuePos_249 {r : SmRules T.ι T.V} (hr : r ∈ T.rules) {f : MatAct T.ι T.V} (hf : f ∈ r.pl) (i : ℕ) :
    0 < y i r.z f.ϖ :=
  (((hV i).2.mvPIffVal r hr).1 f hf).1
theorem tendstoLeValSubring {r : SmRules T.ι T.V} (hr : r ∈ T.rules) {f : MatAct T.ι T.V} (hf : f ∈ r.pl) :
    Tendsto (fun i => intHt (y i r.z f.ϖ) / J i) ((hyperfilterCofiniteEqAtTop J hJA T.n).U : Filter ℕ)
        (𝓝 ((valSr.fin (toNatAux_3 (uniformOnAux_2 y) r.z f.ϖ)).depth (hyperfilterCofiniteEqAtTop J hJA T.n))) ∧
      1 / (T.k : ℝ) ≤ (valSr.fin (toNatAux_3 (uniformOnAux_2 y) r.z f.ϖ)).depth (hyperfilterCofiniteEqAtTop J hJA T.n) ∧
      (valSr.fin (toNatAux_3 (uniformOnAux_2 y) r.z f.ϖ)).depth (hyperfilterCofiniteEqAtTop J hJA T.n) ≤ (T.τ f.ϖ - 1 / T.k) / 2 := by
  have hk0Aux : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have e : (valSr.fin (toNatAux_3 (uniformOnAux_2 y) r.z f.ϖ)).depth (hyperfilterCofiniteEqAtTop J hJA T.n) = (hyperfilterCofiniteEqAtTop J hJA T.n).logLeRk2 fun i => intHt (y i r.z f.ϖ) := by
    unfold valSr.depth
    congr 1
    funext i
    exact logEq_231 (valuePos_249 hT hV hr hf i)
  have hb : ∀ i, 1 / (T.k : ℝ) * (hyperfilterCofiniteEqAtTop J hJA T.n).J i ≤ intHt (y i r.z f.ϖ) ∧
      intHt (y i r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) / 2 * (hyperfilterCofiniteEqAtTop J hJA T.n).J i := by
    intro i
    obtain ⟨-, h1, h2⟩ := ((hV i).2.mvPIffVal r hr).1 f hf
    show 1 / (T.k : ℝ) * J i ≤ _ ∧ _ ≤ (T.τ f.ϖ - 1 / T.k) / 2 * J i
    constructor
    · rw [one_div_mul_eq_div]; exact h1
    · linarith
  rw [e]
  exact tendstoBound_28 (Eventually.of_forall hb) (one_div_pos.2 hk0Aux).le
theorem valuationSubringFin {r : SmRules T.ι T.V} (hr : r ∈ T.rules) {f : MatAct T.ι T.V} (hf : f ∈ r.pl) :
    (valSr.fin (toNatAux_3 (uniformOnAux_2 y) r.z f.ϖ)).SrLam (hyperfilterCofiniteEqAtTop J hJA T.n) := by
  have hk0Aux : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  refine ⟨?_, ?_, fun _ h => by cases h⟩
  · filter_upwards [(eventually_ge_atTop 1).filter_mono (hyperfilterCofiniteEqAtTop J hJA T.n).hU] with i hi
    show 2 ≤ (y i r.z f.ϖ).toNat
    have hp := valuePos_249 hT hV hr hf i
    obtain ⟨-, h1, -⟩ := ((hV i).2.mvPIffVal r hr).1 f hf
    by_contra hlt
    have h1Impl : y i r.z f.ϖ = 1 := by omega
    rw [h1Impl] at h1
    have e1 : intHt 1 = 0 := by simp [intHt]
    rw [e1] at h1
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have : 0 < J i / T.k := div_pos (by linarith [(hV i).1]) hk0Aux
    linarith
  · refine eventuallyOfForall_3 _ 2 fun i => ?_
    show intHt (((y i r.z f.ϖ).toNat : ℕ) : ℤ) ≤ 2 * J i
    rw [Int.toNat_of_nonneg (valuePos_249 hT hV hr hf i).le]
    exact mulBoundAux_123 hT hV i _ _
theorem pairwiseGtValSubring {r : SmRules T.ι T.V} (hr : r ∈ T.rules) :
    r.pl.Pairwise (fun f f' => (valSr.fin (toNatAux_3 (uniformOnAux_2 y) r.z f.ϖ)).LinearIndependentCond_2 (hyperfilterCofiniteEqAtTop J hJA T.n) (.fin (toNatAux_3 (uniformOnAux_2 y) r.z f'.ϖ))) := by
  have hAevalEqPow := pairwiseGt (fun i => ((hV i).2.mvPIffVal r hr).2)
  refine hAevalEqPow.imp_of_mem @fun f f' hf hf' h => ?_
  show ∀ᶠ i in ((hyperfilterCofiniteEqAtTop J hJA T.n).U : Filter ℕ), Nat.Coprime (toNatAux_3 (uniformOnAux_2 y) r.z f.ϖ i) (toNatAux_3 (uniformOnAux_2 y) r.z f'.ϖ i)
  refine Eventually.of_forall fun i => ?_
  show Nat.Coprime (y i r.z f.ϖ).toNat (y i r.z f'.ϖ).toNat
  rw [← Nat.isCoprime_iff_coprime, Int.toNat_of_nonneg (valuePos_249 hT hV hr hf i).le,
    Int.toNat_of_nonneg (valuePos_249 hT hV hr hf' i).le]
  exact h i
end MvPolyAevalCond
/-- 将每个原子的两次近似误差相加，以总长度 m 控制，得到不超过 1 / k 的误差。 -/
private theorem weightedAtomError {k d n m : ℝ} (hk : 0 < k) (hd : 0 ≤ d)
    (hn : n ≤ m) (hm : 0 ≤ m) (he : d = 1 / (10 * k * k * (m + 1))) :
    n * (d * k) + (n * (2 * k) + k) * d + n * (d * k * 2 + 2 * k * (d + d)) ≤ 1 / k := by
  have e1 : n * (d * k) + (n * (2 * k) + k) * d + n * (d * k * 2 + 2 * k * (d + d)) =
      d * (k * (9 * n + 1)) := by ring
  have e2 : d * (k * (10 * (m + 1))) = 1 / k := by
    rw [he]; field_simp
  rw [e1, ← e2]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hk.le) hd
/-- 在和式上界中只放大误差项。 -/
private theorem weightedAtomLe {x y a b : ℝ} (h : x ≤ y + a) (hab : a ≤ b) : x ≤ y + b :=
  le_trans h (add_le_add le_rfl hab)
set_option maxHeartbeats 250000 in
theorem sumLeAtom {T : FinRules} (hT : T.ArBd) {r : SmRules T.ι T.V} (hr : r ∈ T.rules) {𝔏 : Type} [CRL 𝔏]
    (ev : sm6 (IhCases T.ι T.V) → 𝔏) (D : sm6 (IhCases T.ι T.V) → sm6 (IhCases T.ι T.V) → ℝ)
    (hD : ∀ x x', |D x x'| ≤ 1) (a a' : MatAct T.ι T.V → ℝ) {ℓ δ : ℝ} {m : ℕ} (hℓ : 0 < ℓ)
    (hp : ∀ q ∈ mvPLeCard T, |RLat.rel (ev q.1) (ev q.2) - ℓ * D q.1 q.2| ≤ δ * ℓ)
    (hrule : ((r.pl.map fun f => a f * f.g).sum - r.γ) * RLat.rel (ev r.S) (ev (r.K T.o)) ≤
      (r.pl.map fun f => a f * f.g *
        (RLat.rel (ev r.S) (ev f.P) + RLat.rel (ev r.S) (ev (.atom (.t r.z {f.ϖ} r.θ))))).sum)
    (hd : ∀ f ∈ r.pl, |a' f - a f| ≤ δ)
    (ha : ∀ f ∈ r.pl, 1 / (T.k : ℝ) ≤ a f ∧ a f ≤ (T.τ f.ϖ - 1 / T.k) / 2)
    (hAddEq_8 : δ = 1 / (10 * T.k * T.k * (m + 1))) (hm : m = (T.rules.map fun r => r.pl.length).sum) :
    ((r.pl.map fun f => a' f * f.g).sum - r.γ) * D r.S (r.K T.o) ≤
      (r.pl.map fun f => a' f * f.g * (D r.S f.P + D r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + 1 / T.k := by
  have hk0Aux : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have hk1Aux : (0 : ℝ) < 1 / T.k := one_div_pos.2 hk0Aux
  have hδ : 0 < δ := by rw [hAddEq_8]; positivity
  have hlen : (r.pl.length : ℝ) ≤ m := by rw [hm]; exact_mod_cast sumBound_207 T.rules (fun r => r.pl.length) r hr
  have hKpAux := forAllDataLeAdd hT hr
  have hθ := (hT.rule r hr).1.2
  have ap : ∀ q ∈ mvPLeCard T, |D q.1 q.2 - RLat.rel (ev q.1) (ev q.2) / ℓ| ≤ δ := fun q hq => subBound_55 hℓ (hp q hq)
  have hτ2 : ∀ l, (T.τ l : ℝ) < 2 := fun l => lt_of_le_of_lt (hT.tau l).2 (by linarith only [hk1Aux])
  have key := sumBound_76 r.pl a a' (fun f => f.g) (fun f => RLat.rel (ev r.S) (ev f.P) / ℓ)
    (fun f => RLat.rel (ev r.S) (ev (.atom (.t r.z {f.ϖ} r.θ))) / ℓ)
    (fun f => D r.S f.P) (fun f => D r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (RLat.rel (ev r.S) (ev (r.K T.o)) / ℓ) (D r.S (r.K T.o)) T.k δ δ
    (fun f hf => ⟨((hT.rule r hr).2.2 f hf).2, by linarith only [((hKpAux.2 f hf).2.2), hθ.1]⟩)
    (fun f hf => ⟨hk1Aux.le.trans (ha f hf).1, by linarith only [(ha f hf).2, hτ2 f.ϖ, hk1Aux]⟩)
    hd (fun f hf => ap (r.S, f.P) (memFlatMapMemConsOfMemMem hr hf)) (fun f hf => ap (r.S, .atom (.t r.z {f.ϖ} r.θ)) (submodMembership_156 hr hf))
    (fun f _ => hD r.S f.P) (fun f _ => hD r.S (.atom (.t r.z {f.ϖ} r.θ))) (hD r.S (r.K T.o))
    (ap (r.S, r.K T.o) (memFlatMapMemConsSelfMem hr)) hKpAux.1 hδ.le hδ.le
    (mulLeSum_7 r.pl (fun f => a f * f.g) (fun f => RLat.rel (ev r.S) (ev f.P)) (fun f => RLat.rel (ev r.S) (ev (.atom (.t r.z {f.ϖ} r.θ)))) ((r.pl.map fun f => a f * f.g).sum - r.γ) (RLat.rel (ev r.S) (ev (r.K T.o))) ℓ hℓ hrule)
  have hfinal := weightedAtomLe key (weightedAtomError hk0Aux hδ.le hlen (Nat.cast_nonneg m) hAddEq_8)
  exact hfinal
theorem cardOneDivPos (X : mat7) : ValCondCond_2 X := by
  intro hL hA hR T hT J y M hV
  have hk0Aux : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have hk1Aux : (0 : ℝ) < 1 / T.k := one_div_pos.2 hk0Aux
  have hV' : ∀ i : ℕ, (i : ℝ) ≤ J i ∧ T.Val i (J i) (y i) := fun i => ⟨(hV i).1, (hV i).2.1⟩
  have hJA : Tendsto J atTop atTop := tendsto_atTop_mono (fun i => (hV i).1) tendsto_natCast_atTop_atTop
  have hτ2 : ∀ l, (T.τ l : ℝ) < 2 := fun l => lt_of_le_of_lt (hT.tau l).2 (by linarith)
  have hτ' : ∀ l, 0 < T.τ l ∧ T.τ l < 2 := fun l =>
    ⟨by exact_mod_cast lt_of_lt_of_le (show (0 : ℝ) < _ from by positivity) (hT.tau l).1, by exact_mod_cast hτ2 l⟩
  obtain ⟨W⟩ := hL (hyperfilterCofiniteEqAtTop J hJA T.n) T.dep T.τ hT.ne (fun l => hT.dep l) hτ'
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = (T.rules.map fun r => r.pl.length).sum := ⟨_, rfl⟩
  obtain ⟨δ, hAddEq_8⟩ : ∃ δ : ℝ, δ = 1 / (10 * T.k * T.k * (m + 1)) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hAddEq_8]; positivity
  obtain ⟨s, hs⟩ := hA (hyperfilterCofiniteEqAtTop J hJA T.n) T.dep T.τ W T.k (uniformOnAux_2 y) (mvPLeCard T) δ hT.ne (fun l => hT.dep l)
    (fun l => (hτ' l).1) (cardOneDivPos_2 hT hJA hV') (forAllData_5 hT) hδ
  have hrlImpl := fun r (hr : r ∈ T.rules) => hR (hyperfilterCofiniteEqAtTop J hJA T.n) T.dep T.τ W s T.k (uniformOnAux_2 y) T.o T.small r hT.ne
    (fun l => hT.dep l) hτ' (cardOneDivPos_2 hT hJA hV') (uniformOnEqZero hT hV') (mulBoundLogNonneg hT hJA hV') (hT.rule r hr).1
    (hT.rule r hr).2.1 (inlInrEq_5 hT hV' hr)
    (fun f hf => ⟨((hT.rule r hr).2.2 f hf).1, ((hT.rule r hr).2.2 f hf).2, valuePos_249 hT hV' hr hf,
      valuationSubringFin hT hJA hV' hr hf, lt_of_lt_of_le hk1Aux (tendstoLeValSubring hT hJA hV' hr hf).2.1,
      by linarith [(tendstoLeValSubring hT hJA hV' hr hf).2.2]⟩) (pairwiseGtValSubring hT hJA hV' hr)
  have hU : ∀ᶠ i in ((hyperfilterCofiniteEqAtTop J hJA T.n).U : Filter ℕ), ∀ r ∈ T.rules, ∀ f ∈ r.pl,
      |intHt (y i r.z f.ϖ) / J i - (valSr.fin (toNatAux_3 (uniformOnAux_2 y) r.z f.ϖ)).depth (hyperfilterCofiniteEqAtTop J hJA T.n)| ≤ δ := by
    refine nilEventuallyMem T.rules (P := fun r i => ∀ f ∈ r.pl,
      |intHt (y i r.z f.ϖ) / J i - (valSr.fin (toNatAux_3 (uniformOnAux_2 y) r.z f.ϖ)).depth (hyperfilterCofiniteEqAtTop J hJA T.n)| ≤ δ) fun r hr => ?_
    refine nilEventuallyMem r.pl (P := fun f i =>
      |intHt (y i r.z f.ϖ) / J i - (valSr.fin (toNatAux_3 (uniformOnAux_2 y) r.z f.ϖ)).depth (hyperfilterCofiniteEqAtTop J hJA T.n)| ≤ δ) fun f hf => ?_
    exact (Metric.tendsto_nhds.1 (tendstoLeValSubring hT hJA hV' hr hf).1 δ hδ).mono fun i hi => by
      rw [Real.dist_eq] at hi; exact hi.le
  have hDerivativeEqEvalEval := (hyperfilterCofiniteEqAtTop J hJA T.n).tendstoFilterPrimes.eventually hU
  have hnd := (hyperfilterCofiniteEqAtTop J hJA T.n).filterPrimes_2 M (eventuallyOfForall_3 M T.k fun i => (hV i).2.2.2)
    (Eventually.of_forall fun i => (hV i).2.2.1)
  have hbig := (W.facBd.const_mul_atTop s.valPos7).eventually_ge_atTop ((T.k : ℝ) + 1)
  obtain ⟨p, ⟨ℓ, hℓ, hp⟩, hd, hInjectiveDistinct_2, hsmImpl, hbg⟩ := (hs.and (hDerivativeEqEvalEval.and (hnd.and ((W.small s.N).and hbig)))).exists
  have hN1 : (1 : ℝ) ≤ s.N * W.σ p := by linarith
  have hpk : (T.k : ℝ) + 1 ≤ ((p.2 : ℕ) : ℝ) := hbg.trans ((le_self_pow₀ hN1 three_ne_zero).trans hsmImpl)
  refine ⟨p.1, (p.2 : ℕ), ⟨p.2.2⟩, s.N * W.σ p, hInjectiveDistinct_2, ?_, by linarith, hsmImpl, ?_⟩
  · have : (T.k : ℝ) < ((p.2 : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  intro r hr
  exact sumLeAtom hT hr (W.eval s (uniformOnAux_2 y)) (comapA (p.2 : ℕ) T.dep (s.N * W.σ p) (y p.1)) (fun x x' => comapLeOne _ _ _ _ _ _)
    (fun f => (valSr.fin (toNatAux_3 (uniformOnAux_2 y) r.z f.ϖ)).depth (hyperfilterCofiniteEqAtTop J hJA T.n)) (fun f => intHt (y p.1 r.z f.ϖ) / J p.1) hℓ hp
    (hrlImpl r hr) (fun f hf => hd r hr f hf) (fun f hf => (tendstoLeValSubring hT hJA hV' hr hf).2) hAddEq_8 hm
end Arithmetic.B
end
end
/- P.M34170 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
theorem addLeFactorial_6 (k : ℕ) : k < 2 ^ k := Nat.lt_two_pow_self
theorem mulLePow_77 : ∀ k : ℕ, k * k ≤ 2 * 2 ^ k
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | 3 => by norm_num
  | k + 4 => by
    have ih := mulLePow_77 (k + 3)
    rw [pow_succ]
    nlinarith
theorem powStrictBound_92 (k a b : ℕ) (hk : 1 ≤ k) (ha : a ≤ 1024 * (2 ^ k) ^ 3)
    (hb : b ≤ 1024 * (2 ^ k) ^ 6) : a * 3 ^ (k * k) + b < 2 ^ 2 ^ (k + 4) := by
  have hw2Aux : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hkkImpl := mulLePow_77 k
  have hP : 3 ^ (k * k) ≤ 2 ^ (4 * 2 ^ k) := by
    calc 3 ^ (k * k) ≤ 4 ^ (k * k) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (2 * (k * k)) := by rw [show (4:ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      _ ≤ 2 ^ (4 * 2 ^ k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hPowEq_11 : (2 ^ k) ^ 3 ≤ 2 ^ (4 * 2 ^ k) := by
    calc (2 ^ k) ^ 3 ≤ (2 ^ 2 ^ k) ^ 3 := Nat.pow_le_pow_left (addLeFactorial_6 _).le _
      _ = 2 ^ (2 ^ k * 3) := by rw [pow_mul]
      _ ≤ 2 ^ (4 * 2 ^ k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hY : 256 ≤ 2 ^ (4 * 2 ^ k) := by
    calc 256 = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ (4 * 2 ^ k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hL : 2 ^ 2 ^ (k + 4) = (2 ^ (4 * 2 ^ k)) ^ 4 := by
    rw [← pow_mul]; congr 1; rw [pow_add]; ring
  rw [hL]
  set Y := 2 ^ (4 * 2 ^ k) with hAlgebraMapEqAeval
  set w := 2 ^ k with hw
  have h1 : a * 3 ^ (k * k) ≤ 1024 * Y ^ 2 := by
    calc a * 3 ^ (k * k) ≤ (1024 * w ^ 3) * Y := Nat.mul_le_mul ha hP
      _ ≤ (1024 * Y) * Y := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hPowEq_11) le_rfl
      _ = 1024 * Y ^ 2 := by ring
  have h2 : b ≤ 1024 * Y ^ 2 := by
    calc b ≤ 1024 * w ^ 6 := hb
      _ = 1024 * (w ^ 3) ^ 2 := by ring
      _ ≤ 1024 * Y ^ 2 := Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hPowEq_11 2)
  have h3 : 2048 * Y ^ 2 < Y ^ 4 := by
    have h4 : 65536 ≤ Y ^ 2 := by nlinarith
    have : Y ^ 4 = Y ^ 2 * Y ^ 2 := by ring
    rw [this]; nlinarith
  linarith
theorem intermediateFieldEqPow (k s : ℕ) (hk : 1 ≤ k) :
    intermediateFieldAux_2 k s = 1 / ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
  have hk0Aux : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hr : eCImpl k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold eCImpl; field_simp
  unfold intermediateFieldAux_2 mvPolyBound mvPolyGt
  rw [if_neg one_ne_zero, hr, div_pow, one_pow]
  unfold eCImpl
  push_cast
  field_simp
  ring
theorem powBoundAux_1666 (k s : ℕ) (hs : s ≤ k) :
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) ≤ 2 ^ (4 * k ^ 2 + 10 * k + 11) := by
  have hw := (addLeFactorial_6 k).le
  have h4 : k ^ 4 ≤ 2 ^ (4 * k) := by
    calc k ^ 4 ≤ (2 ^ k) ^ 4 := Nat.pow_le_pow_left hw 4
      _ = 2 ^ (4 * k) := by rw [← pow_mul, mul_comm]
  have h2 : k ^ 2 + k ≤ 2 ^ (2 * k + 1) := by
    have ha : k ^ 2 ≤ 2 ^ (2 * k) := by
      calc k ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left hw 2
        _ = 2 ^ (2 * k) := by rw [← pow_mul, mul_comm]
    have hb : k ≤ 2 ^ (2 * k) := hw.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    calc k ^ 2 + k ≤ 2 * 2 ^ (2 * k) := by omega
      _ = 2 ^ (2 * k + 1) := by rw [pow_succ]; ring
  have h12 : 12 * k ^ 4 ≤ 2 ^ (4 * k + 4) := by
    calc 12 * k ^ 4 ≤ 16 * 2 ^ (4 * k) := by omega
      _ = 2 ^ (4 * k + 4) := by rw [pow_add]; ring
  have hValEq_11 : (12 * k ^ 4) ^ (s - 1) ≤ 2 ^ ((4 * k + 4) * k) := by
    rw [pow_mul]
    calc (12 * k ^ 4) ^ (s - 1) ≤ (2 ^ (4 * k + 4)) ^ (s - 1) := Nat.pow_le_pow_left h12 _
      _ ≤ (2 ^ (4 * k + 4)) ^ k := Nat.pow_le_pow_right (by positivity) (by omega)
  calc 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)
      ≤ 2 ^ 10 * 2 ^ (4 * k) * 2 ^ (2 * k + 1) * 2 ^ ((4 * k + 4) * k) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) h4) h2) hValEq_11
    _ = 2 ^ (4 * k ^ 2 + 10 * k + 11) := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
theorem powBoundAux_163 (k s : ℕ) (hk : 1 ≤ k) : 2 ≤ 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) := by
  have h1 : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ hk
  have h2 : 2 ≤ k ^ 2 + k := by nlinarith
  have h3 : 1 ≤ (12 * k ^ 4) ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
  calc 2 ≤ 960 * 1 * 2 * 1 := by norm_num
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2) h3
theorem powEq_58 (k s : ℕ) (hk : 1 ≤ k) :
    intermediateFieldAux_7 k s = k * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) := by
  unfold intermediateFieldAux_7
  rw [intermediateFieldEqPow k s hk, one_div, div_inv_eq_mul, ← Nat.cast_mul, Nat.ceil_natCast]
theorem powBoundAux_1110 (d n k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) (hd : d ≤ k) (hn : n ≤ k) :
    gBA d n k s ≤ 2 ^ ((k + (4 * k ^ 2 + 10 * k + 11) + 4) * 3 ^ (k * k)) := by
  have h1 : gBA d n k s ≤ arTuple4 (k * k) (intermediateFieldAux_7 k s) :=
    powBoundLeTrans.1 (n * d) (k * k) (intermediateFieldAux_7 k s) (intermediateFieldAux_7 k s) (Nat.mul_le_mul hn hd) le_rfl
  have h2 := powBoundLeTrans.2 (k * k) (intermediateFieldAux_7 k s)
  have hX := powBoundAux_1666 k s hs
  have hw := (addLeFactorial_6 k).le
  have h3 : 8 * intermediateFieldAux_7 k s + 8 ≤ 2 ^ (k + (4 * k ^ 2 + 10 * k + 11) + 4) := by
    rw [powEq_58 k s hk]
    have hA : k * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ 2 ^ (k + (4 * k ^ 2 + 10 * k + 11)) := by
      rw [pow_add]; exact Nat.mul_le_mul hw hX
    have hAddEqAddMem : 1 ≤ 2 ^ (k + (4 * k ^ 2 + 10 * k + 11)) := Nat.one_le_two_pow
    have hE : 2 ^ (k + (4 * k ^ 2 + 10 * k + 11) + 4) = 16 * 2 ^ (k + (4 * k ^ 2 + 10 * k + 11)) := by
      rw [pow_add]; ring
    omega
  calc gBA d n k s ≤ (8 * intermediateFieldAux_7 k s + 8) ^ 3 ^ (k * k) := h1.trans h2
    _ ≤ (2 ^ (k + (4 * k ^ 2 + 10 * k + 11) + 4)) ^ 3 ^ (k * k) := Nat.pow_le_pow_left h3 _
    _ = _ := by rw [← pow_mul]
theorem oneStrictBound_12 (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) : intermediateFieldIoc_2 k s 0 < 1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0Aux : (0 : ℝ) < k := by linarith
  have hq : 0 < mvPolyGt k := by unfold mvPolyGt; positivity
  have hreImpl : eCImpl k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold eCImpl; field_simp
  have hr0 : 0 ≤ eCImpl k / (k : ℝ) ^ 2 := by rw [hreImpl]; positivity
  have hPowLeT_2 : (k : ℝ) ≤ (k : ℝ) ^ 4 := by
    calc (k : ℝ) = k * 1 := by ring
      _ ≤ k * (k : ℝ) ^ 3 := by gcongr; exact one_le_pow₀ hk'
      _ = (k : ℝ) ^ 4 := by ring
  have hr1 : eCImpl k / (k : ℝ) ^ 2 ≤ 1 := by
    rw [hreImpl, div_le_one (by positivity)]; linarith
  have hMulNonneg : (k : ℝ) * (eCImpl k / (k : ℝ) ^ 2) ≤ 1 / 12 := by
    rw [hreImpl, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have htermA : ∀ i ∈ Finset.Ioc 0 s,
      mvPolyBound k s i ≤ 1 / (4 * mvPolyGt k) * (eCImpl k / (k : ℝ) ^ 2 + if i = s then 1 else 0) := by
    intro i hi
    rw [Finset.mem_Ioc] at hi
    unfold mvPolyBound
    rw [if_neg (by omega)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases h : i = s
    · subst h; simp [hr0]
    · rw [if_neg h, add_zero]
      exact pow_le_of_le_one hr0 hr1 (by omega)
  have hsum : ∑ i ∈ Finset.Ioc 0 s, mvPolyBound k s i ≤ 1 / (4 * mvPolyGt k) * (k * (eCImpl k / (k : ℝ) ^ 2) + 1) := by
    refine (Finset.sum_le_sum htermA).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc, Finset.sum_ite_eq']
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hs' : ((s - 0 : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : s - 0 ≤ k)
    rw [nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hs' hr0
    split_ifs <;> linarith
  have intermediateFieldAdjoin_53 : intermediateFieldAux_2 k s ≤ 1 / 2 := by
    rw [intermediateFieldEqPow k s hk]
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast powBoundAux_163 k s hk
  have hqs : mvPolyGt k * ∑ i ∈ Finset.Ioc 0 s, mvPolyBound k s i ≤ (k * (eCImpl k / (k : ℝ) ^ 2) + 1) / 4 := by
    calc _ ≤ mvPolyGt k * (1 / (4 * mvPolyGt k) * (k * (eCImpl k / (k : ℝ) ^ 2) + 1)) :=
          mul_le_mul_of_nonneg_left hsum hq.le
      _ = _ := by field_simp
  unfold intermediateFieldIoc_2
  linarith
theorem powBoundAux_1584 (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) :
    arTuple k s s ≤ (2 : ℝ) ^ ((4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11)) := by
  have hk0Aux : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hValueEqZero_15 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (k : ℝ) ^ 2 / (3 * eCImpl k) = 4 * (k : ℝ) ^ 4 := by unfold eCImpl; field_simp; ring
  have hc : mvPolyBound k s 1 * eCImpl k = 20 * (k : ℝ) ^ 2 * intermediateFieldAux_2 k s := by unfold intermediateFieldAux_2; field_simp
  have hXPos : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    have := powBoundAux_163 k s hk
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  unfold arTuple
  rw [he, hc, intermediateFieldEqPow k s hk]
  have h1 : (4 * (k : ℝ) ^ 4 + 2) ^ (s + 1) /
      (20 * (k : ℝ) ^ 2 * (1 / ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ))) =
      (4 * (k : ℝ) ^ 4 + 2) ^ (s + 1) * ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) /
        (20 * (k : ℝ) ^ 2) := by
    field_simp
  rw [h1]
  refine (div_le_self (by positivity) (by nlinarith)).trans ?_
  have hN : (4 * k ^ 4 + 2) ^ (s + 1) * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤
      2 ^ ((4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11)) := by
    rw [pow_add (2 : ℕ) ((4 * k + 3) * (k + 1))]
    refine Nat.mul_le_mul ?_ (powBoundAux_1666 k s hs)
    have hw := (addLeFactorial_6 k).le
    have h4 : 4 * k ^ 4 + 2 ≤ 2 ^ (4 * k + 3) := by
      have : k ^ 4 ≤ 2 ^ (4 * k) := by
        calc k ^ 4 ≤ (2 ^ k) ^ 4 := Nat.pow_le_pow_left hw 4
          _ = 2 ^ (4 * k) := by rw [← pow_mul, mul_comm]
      have : 1 ≤ 2 ^ (4 * k) := Nat.one_le_two_pow
      calc 4 * k ^ 4 + 2 ≤ 8 * 2 ^ (4 * k) := by omega
        _ = 2 ^ (4 * k + 3) := by rw [pow_add]; ring
    rw [pow_mul]
    calc (4 * k ^ 4 + 2) ^ (s + 1) ≤ (2 ^ (4 * k + 3)) ^ (s + 1) := Nat.pow_le_pow_left h4 _
      _ ≤ (2 ^ (4 * k + 3)) ^ (k + 1) := Nat.pow_le_pow_right (by positivity) (by omega)
  exact_mod_cast hN
theorem powStrictBound_112 (k : ℕ) (hk : 1 ≤ k) : 4 * k ^ 2 + 10 * k + 11 + 1 < 2 ^ 2 ^ (k + 4) := by
  have vAdd_7 : (k + 1) ^ 6 ≤ (2 ^ k) ^ 6 := Nat.pow_le_pow_left (addLeFactorial_6 k) 6
  have z2A := Nat.zero_le (k ^ 2)
  have powMemAddSubmonoid := Nat.zero_le (k ^ 3)
  have finCasesExacts := Nat.zero_le (k ^ 4)
  have connAux := Nat.zero_le (k ^ 5)
  have connAux_2 := Nat.zero_le (k ^ 6)
  have := powStrictBound_92 k 0 (4 * k ^ 2 + 10 * k + 11 + 1) hk (by simp) (by nlinarith)
  simpa using this
theorem powStrictBound_65 (k : ℕ) (hk : 1 ≤ k) : (4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11) +
    (4 * k ^ 2 + 10 * k + 11 + 1) * ((4 * k ^ 2 + 2 * k + 1) * k) < 2 ^ 2 ^ (k + 4) := by
  have vAdd_7 : (k + 1) ^ 6 ≤ (2 ^ k) ^ 6 := Nat.pow_le_pow_left (addLeFactorial_6 k) 6
  have z2A := Nat.zero_le (k ^ 2)
  have powMemAddSubmonoid := Nat.zero_le (k ^ 3)
  have finCasesExacts := Nat.zero_le (k ^ 4)
  have connAux := Nat.zero_le (k ^ 5)
  have connAux_2 := Nat.zero_le (k ^ 6)
  have := powStrictBound_92 k 0 ((4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11) +
    (4 * k ^ 2 + 10 * k + 11 + 1) * ((4 * k ^ 2 + 2 * k + 1) * k)) hk (by simp) (by nlinarith)
  simpa using this
theorem powStrictBound_135 (k : ℕ) (hk : 1 ≤ k) :
    (k + (4 * k ^ 2 + 10 * k + 11) + 4) * (2 * k + 5) * 3 ^ (k * k) < 2 ^ 2 ^ (k + 4) := by
  have hPowEq_11 : (k + 1) ^ 3 ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left (addLeFactorial_6 k) 3
  have z2A := Nat.zero_le (k ^ 2)
  have powMemAddSubmonoid := Nat.zero_le (k ^ 3)
  have := powStrictBound_92 k ((k + (4 * k ^ 2 + 10 * k + 11) + 4) * (2 * k + 5)) 0 hk (by nlinarith) (by simp)
  simpa using this
theorem powStrictBound_142 (k : ℕ) (hk : 1 ≤ k) : 5 * k + 4 + 2 ^ (k + 4) < 2 ^ 2 ^ (k + 4) := by
  have hw := addLeFactorial_6 k
  have exp148 : 2 ^ (k + 4) = 16 * 2 ^ k := by rw [pow_add]; ring
  have h1 : 2 ^ k ≤ (2 ^ k) ^ 6 := Nat.le_self_pow (by norm_num) _
  have := powStrictBound_92 k 0 (5 * k + 4 + 2 ^ (k + 4)) hk (by simp) (by rw [exp148]; omega)
  simpa using this
theorem constantSizeCEqPow (k : ℕ) : (constantSizeC k : ℝ) = (2 : ℝ) ^ (2 ^ 2 ^ (k + 4)) := by simp [constantSizeC]
theorem constantSizeCLtIntermediateField (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) :
    arTuple k s s / constantSizeC k < (intermediateFieldAux_2 k s / 2) ^ ((4 * k ^ 2 + 2 * k + 1) * k) := by
  have hXD := powBoundAux_1666 k s hs
  have intermediateFieldAdjoin_53 := intermediateFieldEqPow k s hk
  have E2 := powStrictBound_65 k hk
  have hθ : (1 : ℝ) / 2 ^ (4 * k ^ 2 + 10 * k + 11 + 1) ≤ intermediateFieldAux_2 k s / 2 := by
    rw [intermediateFieldAdjoin_53, pow_succ, div_div]
    apply one_div_le_one_div_of_le (by positivity)
    have : ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) ≤ 2 ^ (4 * k ^ 2 + 10 * k + 11) := by
      exact_mod_cast hXD
    linarith
  rw [div_lt_iff₀ (by rw [constantSizeCEqPow]; positivity)]
  calc arTuple k s s ≤ (2 : ℝ) ^ ((4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11)) := powBoundAux_1584 k s hk hs
    _ < ((1 : ℝ) / 2 ^ (4 * k ^ 2 + 10 * k + 11 + 1)) ^ ((4 * k ^ 2 + 2 * k + 1) * k) *
          (2 : ℝ) ^ (2 ^ 2 ^ (k + 4)) := by
        rw [div_pow, one_pow, ← pow_mul, div_mul_eq_mul_div, one_mul, lt_div_iff₀ (by positivity),
          ← pow_add]
        exact pow_lt_pow_right₀ (by norm_num) E2
    _ ≤ (intermediateFieldAux_2 k s / 2) ^ ((4 * k ^ 2 + 2 * k + 1) * k) * (constantSizeC k : ℝ) := by
        rw [constantSizeCEqPow]; gcongr
theorem intermediateFieldBound_8 (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) : 2 ≤ intermediateFieldAux_2 k s * constantSizeC k := by
  have hXD := powBoundAux_1666 k s hs
  have hX2 := powBoundAux_163 k s hk
  have E1Impl := powStrictBound_112 k hk
  have hXPos : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  rw [intermediateFieldEqPow k s hk, div_mul_eq_mul_div, one_mul, le_div_iff₀ hXPos]
  have hN : 2 * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ constantSizeC k := by
    calc 2 * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
        ≤ 2 * 2 ^ (4 * k ^ 2 + 10 * k + 11) := Nat.mul_le_mul le_rfl hXD
      _ = 2 ^ (4 * k ^ 2 + 10 * k + 11 + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) E1Impl.le
  exact_mod_cast hN
theorem addLePow_180 (k : ℕ) (hk : 1 ≤ k) :
    3 * k + 4 ≤ k + (4 * k ^ 2 + 10 * k + 11) + 4 ∧
    (k + 1) * (2 * k + 2) ≤ k + (4 * k ^ 2 + 10 * k + 11) + 4 ∧
    k + 1 ≤ 12 * k ^ 3 ∧ 3 ≤ k + (4 * k ^ 2 + 10 * k + 11) + 4 ∧
    (4 * k ^ 2 + 2 * k + 1) * k ≤ 12 * k ^ 3 := by
  have h1 : k ≤ k ^ 3 := Nat.le_self_pow (by norm_num) k
  have h2 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
  refine ⟨by nlinarith, by nlinarith, by omega, by omega, by nlinarith⟩
theorem powBoundAux_1053 (k : ℕ) : 12 * k ^ 3 ≤ 2 ^ (3 * k + 4) := by
  have a : k ^ 3 ≤ 2 ^ (3 * k) := by
    calc k ^ 3 ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left (addLeFactorial_6 k).le 3
      _ = 2 ^ (3 * k) := by rw [← pow_mul, mul_comm]
  calc 12 * k ^ 3 ≤ 16 * 2 ^ (3 * k) := by omega
    _ = 2 ^ (3 * k + 4) := by rw [pow_add]; ring
theorem gLtConstantSizeC (k g e : ℕ) (hk : 1 ≤ k) (hg : g ≤ 2 ^ e) (hExpEq_2 : 3 * k + 4 ≤ e)
    (he2Impl : (k + 1) * (2 * k + 2) ≤ e) (he : e * (2 * k + 5) < 2 ^ 2 ^ (k + 4)) :
    g < constantSizeC k ∧ ((k + 1) * ((g + 2) * (k + 1)) + 2) * (12 * k ^ 3) ≤ constantSizeC k ∧
    (k + 2) ^ (2 * k + 2) * ((g + 2) ^ k + 8) ≤ constantSizeC k := by
  obtain ⟨H, hH⟩ : ∃ H, H = 2 ^ e := ⟨_, rfl⟩
  rw [← hH] at hg
  have hHL : H ^ (2 * k + 5) ≤ constantSizeC k := by
    rw [hH, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) he.le
  have hELeL : e < 2 ^ 2 ^ (k + 4) := by
    have : e ≤ e * (2 * k + 5) := Nat.le_mul_of_pos_right e (by omega)
    omega
  have ncardAux_8 : 8 ≤ H := by
    rw [hH]
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h12 : 12 * k ^ 3 ≤ H := by
    rw [hH]; exact (powBoundAux_1053 k).trans (Nat.pow_le_pow_right (by norm_num) hExpEq_2)
  have hk1Aux : k + 1 ≤ H := by
    have : k + 1 ≤ 12 * k ^ 3 := (addLePow_180 k hk).2.2.1
    omega
  have hk2Aux : (k + 2) ^ (2 * k + 2) ≤ H := by
    have a : k + 2 ≤ 2 ^ (k + 1) := addLeFactorial_6 (k + 1)
    rw [hH]
    calc (k + 2) ^ (2 * k + 2) ≤ (2 ^ (k + 1)) ^ (2 * k + 2) := Nat.pow_le_pow_left a _
      _ = 2 ^ ((k + 1) * (2 * k + 2)) := by rw [← pow_mul]
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he2Impl
  have hPowEqPowLePowRight_18 : H ^ 5 ≤ H ^ (2 * k + 5) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · calc g ≤ H := hg
      _ = 2 ^ e := hH
      _ < 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_lt_pow_right (by norm_num) hELeL
  · have a : (k + 1) * ((g + 2) * (k + 1)) + 2 ≤ H * ((H + H) * H) + H :=
      Nat.add_le_add (Nat.mul_le_mul hk1Aux (Nat.mul_le_mul (Nat.add_le_add hg (by omega)) hk1Aux)) (by omega)
    have b1A : 8 * H ^ 3 ≤ H * H ^ 3 := Nat.mul_le_mul_right _ ncardAux_8
    have b2A : H ≤ H ^ 3 := Nat.le_self_pow (by norm_num) H
    have b : H * ((H + H) * H) + H ≤ H ^ 4 := by
      have e1 : H ^ 4 = H * H ^ 3 := by ring
      have e2 : H * ((H + H) * H) = 2 * H ^ 3 := by ring
      omega
    calc ((k + 1) * ((g + 2) * (k + 1)) + 2) * (12 * k ^ 3) ≤ H ^ 4 * H :=
          Nat.mul_le_mul (a.trans b) h12
      _ = H ^ 5 := by ring
      _ ≤ H ^ (2 * k + 5) := hPowEqPowLePowRight_18
      _ ≤ constantSizeC k := hHL
  · have b0A : g + 2 ≤ H * H := by
      have : 2 * H ≤ H * H := Nat.mul_le_mul_right _ (by omega)
      omega
    have b1A : (g + 2) ^ k ≤ H ^ (2 * k) := by
      calc (g + 2) ^ k ≤ (H * H) ^ k := Nat.pow_le_pow_left b0A k
        _ = H ^ (2 * k) := by ring
    have b2A : H ≤ H ^ (2 * k) := Nat.le_self_pow (by omega) H
    have b3A : (g + 2) ^ k + 8 ≤ H ^ (2 * k + 1) := by
      have e1 : H ^ (2 * k + 1) = H ^ (2 * k) * H := pow_succ _ _
      have e2 : H ^ (2 * k) * 2 ≤ H ^ (2 * k) * H := Nat.mul_le_mul le_rfl (by omega)
      omega
    calc (k + 2) ^ (2 * k + 2) * ((g + 2) ^ k + 8) ≤ H * H ^ (2 * k + 1) := Nat.mul_le_mul hk2Aux b3A
      _ = H ^ (2 * k + 2) := by ring
      _ ≤ H ^ (2 * k + 5) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ constantSizeC k := hHL
theorem nLeConstantSizeC (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) : ∀ d n : ℕ, d ≤ k → n ≤ k →
    gBA d n k s < constantSizeC k ∧
    (k + 1 : ℝ) * Real.log ((gBA d n k s + 2) * (k + 1)) + 2 ≤ eCImpl k / k * constantSizeC k ∧
    (k + 2) ^ (2 * k + 2) * ((gBA d n k s + 2) ^ k + 8) ≤ constantSizeC k := by
  intro d n hd hn
  have hP1 : 1 ≤ 3 ^ (k * k) := Nat.one_le_pow _ _ (by norm_num)
  have hp := addLePow_180 k hk
  have hcP : k + (4 * k ^ 2 + 10 * k + 11) + 4 ≤ (k + (4 * k ^ 2 + 10 * k + 11) + 4) * 3 ^ (k * k) :=
    Nat.le_mul_of_pos_right _ hP1
  have hE : (k + (4 * k ^ 2 + 10 * k + 11) + 4) * 3 ^ (k * k) * (2 * k + 5) < 2 ^ 2 ^ (k + 4) := by
    have := powStrictBound_135 k hk
    rw [mul_right_comm]; exact this
  obtain ⟨h1, h2, h3⟩ := gLtConstantSizeC k (gBA d n k s) _ hk (powBoundAux_1110 d n k s hk hs hd hn)
    (hp.1.trans hcP) (hp.2.1.trans hcP) hE
  refine ⟨h1, ?_, h3⟩
  have hValueEqZero_15 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hx : (0 : ℝ) < ((gBA d n k s : ℝ) + 2) * (k + 1) := by positivity
  have diffExp := Real.log_le_sub_one_of_pos hx
  have heq : eCImpl k / k * (constantSizeC k : ℝ) = (constantSizeC k : ℝ) / (12 * (k : ℝ) ^ 3) := by
    unfold eCImpl; field_simp
  rw [heq, le_div_iff₀ (by positivity)]
  have hN' : (((k : ℝ) + 1) * (((gBA d n k s : ℝ) + 2) * (k + 1)) + 2) * (12 * (k : ℝ) ^ 3) ≤ constantSizeC k := by
    exact_mod_cast h2
  refine le_trans ?_ hN'
  gcongr
  linarith
theorem powLeConstantSizeC (k : ℕ) (hk : 1 ≤ k) : (4 * k ^ 2 + 2 * k + 1) * k ≤ constantSizeC k := by
  have E1Impl := powStrictBound_112 k hk
  have hp := (addLePow_180 k hk).2.2.2.2
  have h3 := powBoundAux_1053 k
  have hpowA : 2 ^ (3 * k + 4) ≤ 2 ^ 2 ^ 2 ^ (k + 4) := by
    apply Nat.pow_le_pow_right (by norm_num)
    have : 3 * k + 4 ≤ 4 * k ^ 2 + 10 * k + 11 + 1 := by omega
    omega
  unfold constantSizeC
  omega
theorem logLeConstantSizeC (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) * Real.log (constantSizeC k) + k * Real.log (k + 1) + 2 ≤ constantSizeC k / (12 * (k : ℝ) ^ 3) := by
  have hw := addLeFactorial_6 k
  have AdicIndexBounds := powStrictBound_142 k hk
  have hValueEqZero_15 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hLog3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hL0Aux : (0 : ℝ) ≤ ((2 ^ 2 ^ (k + 4) : ℕ) : ℝ) := by positivity
  have hLogEqBy_287 : Real.log (constantSizeC k : ℝ) ≤ ((2 ^ 2 ^ (k + 4) : ℕ) : ℝ) := by
    rw [constantSizeCEqPow, Real.log_pow]
    exact mul_le_of_le_one_right hL0Aux hLog3.le
  have hlk : Real.log ((k : ℝ) + 1) ≤ k := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 1 by positivity); linarith
  rw [le_div_iff₀ (by positivity)]
  have hN : (k * 2 ^ 2 ^ (k + 4) + k * k + 2) * (12 * k ^ 3) ≤ constantSizeC k := by
    have hPowEq_21 := powBoundAux_1053 k
    have hL2 : 2 ≤ 2 ^ 2 ^ (k + 4) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
    have a1 : k * 2 ^ 2 ^ (k + 4) + k * k + 2 ≤ (k + 1) ^ 2 * 2 ^ 2 ^ (k + 4) := by nlinarith
    have a2 : (k + 1) ^ 2 ≤ 2 ^ (2 * k) := by
      calc (k + 1) ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left hw 2
        _ = 2 ^ (2 * k) := by rw [← pow_mul, mul_comm]
    calc (k * 2 ^ 2 ^ (k + 4) + k * k + 2) * (12 * k ^ 3)
        ≤ (2 ^ (2 * k) * 2 ^ 2 ^ (k + 4)) * 2 ^ (3 * k + 4) :=
          Nat.mul_le_mul (a1.trans (Nat.mul_le_mul a2 le_rfl)) hPowEq_21
      _ = 2 ^ (5 * k + 4 + 2 ^ (k + 4)) := by rw [← pow_add, ← pow_add]; congr 1; ring
      _ ≤ constantSizeC k := Nat.pow_le_pow_right (by norm_num) AdicIndexBounds.le
  have hN' : ((k : ℝ) * ((2 ^ 2 ^ (k + 4) : ℕ) : ℝ) + k * k + 2) * (12 * (k : ℝ) ^ 3) ≤ constantSizeC k := by
    exact_mod_cast hN
  refine le_trans ?_ hN'
  gcongr
theorem intermediateFieldPos_2 (k s : ℕ) (hk : 1 ≤ k) : 0 < intermediateFieldAux_2 k s := by
  have hX2 := powBoundAux_163 k s hk
  have hXPos : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  rw [intermediateFieldEqPow k s hk]
  exact one_div_pos.mpr hXPos
theorem arithmeticConstantTuple_3 : ConstantSizeCIntermediateField := by
  intro k s hk hs
  exact ⟨constantSizeCLtIntermediateField k s hk hs, intermediateFieldPos_2 k s hk, intermediateFieldBound_8 k s hk hs, oneStrictBound_12 k s hk hs, nLeConstantSizeC k s hk hs, powLeConstantSizeC k hk, logLeConstantSizeC k hk⟩
end Arithmetic.ConstTuple
end
end
/- P.M21597 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
namespace LengthFilterLeOfFnEqMapTheory
theorem addEq_123 {α : Type} (a b : sm6 α) : saMvP2 (a ⊓ b) = saMvP2 a + saMvP2 b := rfl
theorem atomEqOne {α : Type} (a : α) : saMvP2 (sm6.atom a) = 1 := rfl
theorem forAllDataIff {α : Type} (q : α → Prop) (a b : sm6 α) : (a ⊓ b).ForAllA q ↔ a.ForAllA q ∧ b.ForAllA q := Iff.rfl
theorem sumEq_49 {α : Type} (x₀ : sm6 α) : ∀ l : List (sm6 α), saMvP2 (sm6.sm45 x₀ l) = saMvP2 x₀ + (l.map saMvP2).sum
  | [] => by simp [sm6.sm45]
  | a :: l => by
    have ih := sumEq_49 x₀ l
    simp only [sm6.sm45] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, saMvP2, ih]
    omega
theorem forAllD {α : Type} {q : α → Prop} (x₀ : sm6 α) (h₀ : x₀.ForAllA q) :
    ∀ l : List (sm6 α), (∀ w ∈ l, w.ForAllA q) → (sm6.sm45 x₀ l).ForAllA q
  | [], _ => by simpa [sm6.sm45] using h₀
  | a :: l, h => by
    have ih := forAllD x₀ h₀ l (fun w hw => h w (List.mem_cons_of_mem _ hw))
    simp only [sm6.sm45] at ih ⊢
    simp only [List.foldr_cons, sm6.ForAllA]
    exact ⟨h a (by simp), ih⟩
theorem addBound_107 {ι V : Type} (o : V) (r : SmRules ι V) (c : ℕ) (h : ∀ f ∈ r.pl, saMvP2 f.P ≤ c) :
    saMvP2 (r.K o) ≤ 1 + r.pl.length * (c + 1) := by
  have key : ∀ L : List (MatAct ι V), (∀ f ∈ L, saMvP2 f.P ≤ c) →
      ((L.map fun f => f.P ⊓ sm6.atom (IhCases.t o {f.ϖ} (f.g + r.θ))).map saMvP2).sum ≤ L.length * (c + 1) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons f L ih =>
      intro hL
      have h1 := hL f (by simp)
      have h2 := ih (fun g hg => hL g (by simp [hg]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, addEq_123, atomEqOne]
      nlinarith
  unfold SmRules.K
  rw [sumEq_49, atomEqOne]
  exact Nat.add_le_add_left (key r.pl h) 1
theorem forAllData_4 {ι V : Type} (o : V) (r : SmRules ι V) (q : IhCases ι V → Prop) (hc : q (IhCases.c r.ω r.γ))
    (hplAux : ∀ f ∈ r.pl, f.P.ForAllA q ∧ q (IhCases.t o {f.ϖ} (f.g + r.θ))) : (r.K o).ForAllA q := by
  unfold SmRules.K
  refine forAllD (q := q) (sm6.atom _) hc _ ?_
  intro w hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hw
  exact (forAllDataIff q _ _).2 ⟨(hplAux f hf).1, (hplAux f hf).2⟩
section valEqZero23
variable {k s : ℕ}
private theorem valuePos_28 (hk : 1 ≤ k) : 0 < eCImpl k := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold eCImpl; positivity
theorem oneBound_79 (hk : 1 ≤ k) : eCImpl k ≤ 1 := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold eCImpl
  rw [div_le_one (by positivity)]
  nlinarith
private theorem valueNonneg_52 (hk : 1 ≤ k) (j : ℕ) : 0 ≤ mvPolyBound k s j := by
  have he := valuePos_28 hk
  unfold mvPolyBound mvPolyGt
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by positivity) (pow_nonneg (div_nonneg he.le (by positivity)) _)
theorem oneBound_84 (hk : 1 ≤ k) (j : ℕ) : mvPolyBound k s j ≤ 1 := by
  have he0 := valuePos_28 hk
  have he1 := oneBound_79 hk
  have hk1Aux : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold mvPolyBound mvPolyGt
  split_ifs
  · norm_num
  · have h1 : 1 / (4 * ((k : ℝ) ^ 2 + k)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have h3 : 0 ≤ eCImpl k / (k : ℝ) ^ 2 := div_nonneg he0.le (by positivity)
    have h2 : eCImpl k / (k : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    calc 1 / (4 * ((k : ℝ) ^ 2 + k)) * (eCImpl k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 * 1 :=
          mul_le_mul h1 (pow_le_one₀ h3 h2) (pow_nonneg h3 _) zero_le_one
      _ = 1 := one_mul 1
theorem valueNonneg_66 (hk : 1 ≤ k) : 0 ≤ intermediateFieldAux_2 k s := by
  unfold intermediateFieldAux_2
  exact div_nonneg (mul_nonneg (valueNonneg_52 hk 1) (valuePos_28 hk).le) (by positivity)
theorem oneBound_35 (hk : 1 ≤ k) : intermediateFieldAux_2 k s ≤ 1 := by
  have hk1Aux : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold intermediateFieldAux_2
  rw [div_le_one (by positivity)]
  have := mul_le_mul (oneBound_84 (s := s) hk 1) (oneBound_79 hk) (valuePos_28 hk).le zero_le_one
  nlinarith
theorem valueNonneg_93 (hk : 1 ≤ k) (j : ℕ) : 0 ≤ intermediateFieldIoc k s j :=
  mul_nonneg (by positivity) (valueNonneg_66 hk)
theorem addBound_123 (hk : 1 ≤ k) (hs : s ≤ k) (j : ℕ) : intermediateFieldIoc k s j ≤ 1 + 2 * k := by
  unfold intermediateFieldIoc
  have h1 : ((s - j : ℕ) : ℝ) ≤ k := by exact_mod_cast (Nat.sub_le s j).trans hs
  have h0 : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 := valueNonneg_66 (s := s) hk
  have h3 := oneBound_35 (s := s) hk
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + 2 * ((s - j : ℕ) : ℝ)) (by linarith : (0 : ℝ) ≤ 1 - intermediateFieldAux_2 k s)]
theorem kBound_2 (hk : 1 ≤ k) (j G : ℕ) (hG : G ≤ k) : maxIntermediateField k s j G ≤ k := by
  unfold maxIntermediateField maxAux_7
  have hc := oneBound_84 (s := s) hk j
  have hc' := valueNonneg_52 (s := s) hk (j - 1)
  have hθ := valueNonneg_66 (s := s) hk
  have hG0Aux : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have hEBd2 : (G : ℝ) ≤ k := by exact_mod_cast hG
  apply max_le (by positivity)
  nlinarith [mul_nonneg hG0Aux (by linarith : (0 : ℝ) ≤ 2 * mvPolyBound k s (j - 1) + 4 * intermediateFieldAux_2 k s),
    mul_le_mul_of_nonneg_left hc hG0Aux]
theorem valueNonneg_98 (hk : 1 ≤ k) (j : ℕ) {γ' : ℝ} (hγ : 0 ≤ γ') : 0 ≤ intermediateFieldAux_14 k s j γ' := by
  unfold intermediateFieldAux_14
  have := mul_nonneg (valueNonneg_52 (s := s) hk j) hγ
  have := valueNonneg_93 (s := s) hk j
  have := valueNonneg_66 (s := s) hk
  linarith
theorem powBoundAux_207 (hk : 1 ≤ k) (hs : s ≤ k) (j : ℕ) {γ' : ℝ} (hγ : 0 ≤ γ') (hγ' : γ' ≤ (k : ℝ) ^ 2) :
    intermediateFieldAux_14 k s j γ' ≤ (k : ℝ) ^ 2 + 2 * k + 2 := by
  unfold intermediateFieldAux_14
  have := mul_le_mul (oneBound_84 (s := s) hk j) hγ' hγ zero_le_one
  have := addBound_123 hk hs j
  have := oneBound_35 (s := s) hk
  linarith
theorem powLeConstantSizeC_2 (h11Aux : ConstantSizeCIntermediateField) (hk : 1 ≤ k) (hs : s ≤ k) : k ^ 2 + 2 * k + 2 ≤ constantSizeC k := by
  have := (h11Aux k s hk hs).2.2.2.2.2.1
  nlinarith
theorem addBound_69 (W K G k : ℕ) (h : K ≤ 1 + k * (W + G + 2)) : W + K + G + 3 ≤ (k + 2) * (W + G + 3) := by
  nlinarith
end valEqZero23
section encodeBd
variable {ι V : Type}
theorem atomForAllData (R : ℕ) (z : V) (T : Finset ι) (θ : ℝ) :
    (IhCases.t z T θ : IhCases ι V).SrLam R ↔ T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ R := Iff.rfl
theorem iffIffSubalgebra (R : ℕ) (ω : ι → ℝ≥0) (γ : ℝ) :
    (IhCases.c ω γ : IhCases ι V).SrLam R ↔ (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ R := Iff.rfl
theorem subalgebraIff_4 (A : Set V) (z : V) (T : Finset ι) (θ : ℝ) : (IhCases.t z T θ : IhCases ι V).saA A ↔ z ∈ A := Iff.rfl
theorem subalgebraAux_56 (A : Set V) (ω : ι → ℝ≥0) (γ : ℝ) : (IhCases.c ω γ : IhCases ι V).saA A := trivial
end encodeBd
section subgroupElim_2
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
def elimAux_51 (ι : Type) (s B : ℕ) : Set (elim6 ι s B) := {v | ∀ i, v ≠ .inr (.inl i)}
def FamSym (ι κ φ : Type) (s B k : ℕ) (a : IhCases (sgA ι κ φ s) (elim6 ι s B)) : Prop :=
  a.SrLam (constantSizeC k) ∧ a.saA (elimAux_51 ι s B)
theorem inlMemElim (B : ℕ) : (Sum.inl () : elim6 ι s B) ∈ elimAux_51 ι s B := by simp [elimAux_51]
theorem inrMemElim (B : ℕ) (i : Fin s) (g : ι → Fin (B + 1)) :
    (Sum.inr (Sum.inr (i, g)) : elim6 ι s B) ∈ elimAux_51 ι s B := by simp [elimAux_51]
theorem inrMembership_2 (i : Fin s) : (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) : sgA ι κ φ s) ∈ subgroupAux_10 κ i := by
  simp [subgroupAux_10]
theorem inrMembership_3 : (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) : sgA ι κ φ s) ∈ subgroupAux_29 κ := by
  simp [subgroupAux_29]
theorem subBound_18 (hR : 3 ≤ constantSizeC k) (x : CardZModCond ι φ s k) (l : ι) :
    2 / (constantSizeC k : ℝ) ≤ (maxSubgroup x l : ℝ) ∧ (maxSubgroup x l : ℝ) ≤ 1 - 1 / (constantSizeC k : ℝ) := by
  have hvAux : (x.1 l : ℕ) < constantSizeC k := (x.1 l).isLt
  have hm2Aux : 2 ≤ max 2 (x.1 l : ℕ) := le_max_left _ _
  have hm : max 2 (x.1 l : ℕ) + 1 ≤ constantSizeC k := by
    have : max 2 (x.1 l : ℕ) ≤ constantSizeC k - 1 := max_le (by omega) (by omega)
    omega
  have e : (maxSubgroup x l : ℝ) = ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) / (constantSizeC k : ℝ) := by
    rw [maxSubgroup, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
  have hR0Aux : (0 : ℝ) < constantSizeC k := by exact_mod_cast (show 0 < constantSizeC k by omega)
  have hMaxEq_6 : (2 : ℝ) ≤ ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) := by exact_mod_cast hm2Aux
  have hMLeR_2 : ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) + 1 ≤ constantSizeC k := by exact_mod_cast hm
  rw [e]
  refine ⟨div_le_div_of_nonneg_right hMaxEq_6 hR0Aux.le, ?_⟩
  rw [le_sub_iff_add_le, ← add_div, div_le_one hR0Aux]
  exact hMLeR_2
theorem oneEq_65 (x : CardZModCond ι φ s k) (l : sgA ι κ φ s) : (∃ l', subgroupAux_14 x l = maxSubgroup x l') ∨ subgroupAux_14 x l = 1 := by
  rcases l with l | c | p | ⟨j, l⟩ | u
  exacts [Or.inl ⟨l, rfl⟩, Or.inr rfl, Or.inr rfl, Or.inl ⟨l, rfl⟩, Or.inr rfl]
theorem oneEqSubBoundLe (hR : 3 ≤ constantSizeC k) (x : CardZModCond ι φ s k) (l : sgA ι κ φ s) :
    2 / (constantSizeC k : ℝ) ≤ (subgroupAux_14 x l : ℝ) ∧ (subgroupAux_14 x l : ℝ) ≤ 1 := by
  have hR0Aux : (0 : ℝ) < constantSizeC k := by exact_mod_cast (show 0 < constantSizeC k by omega)
  have hR3 : (3 : ℝ) ≤ constantSizeC k := by exact_mod_cast hR
  rcases oneEq_65 x l with ⟨l', h⟩ | h
  · rw [h]
    have hb := subBound_18 hR x l'
    have hp : 0 ≤ 1 / (constantSizeC k : ℝ) := by positivity
    exact ⟨hb.1, by linarith [hb.2]⟩
  · rw [h, NNReal.coe_one]
    exact ⟨by rw [div_le_one hR0Aux]; linarith, le_rfl⟩
private theorem subgroupLeOne (hR : 3 ≤ constantSizeC k) (x : CardZModCond ι φ s k) (l : sgA ι κ φ s) : subgroupAux_14 x l ≤ 1 := by
  have := (oneEqSubBoundLe hR x l).2
  exact_mod_cast this
theorem powNonneg_4 (hk : 1 ≤ k) (x : CardZModCond ι φ s k) (i : Fin s) : 0 ≤ subEvalEq x i ∧ subEvalEq x i ≤ (k : ℝ) ^ 2 := by
  have hR0Aux : (0 : ℝ) < constantSizeC k := by exact_mod_cast (show 0 < constantSizeC k from Nat.one_le_two_pow)
  have hvAux : (x.2.1 i : ℕ) ≤ k * k * constantSizeC k := Nat.lt_succ_iff.1 (x.2.1 i).isLt
  have hVrEqExp : ((x.2.1 i : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 * constantSizeC k := by
    rw [sq]; exact_mod_cast hvAux
  unfold subEvalEq
  exact ⟨by positivity, by rw [div_le_iff₀ hR0Aux]; exact hVrEqExp⟩
theorem elimEqCard_3 (i : Fin s) :
    saMvP2 (sections κ n i : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))) = 1 + (trEnd ι n s k + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ {β : Type} (L : List β) (f : β → sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))),
      (∀ b, saMvP2 (f b) = 1) → ((L.map f).map saMvP2).sum = L.length := by
    intro β L f hf
    induction L with
    | nil => simp
    | cons b L ih => simp only [List.map_cons, List.sum_cons, hf, ih, List.length_cons]; omega
  unfold sections
  rw [sumEq_49, atomEqOne, key _ _ (fun _ => rfl), Finset.length_toList, Finset.card_univ,
    Fintype.card_eq_nat_card, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
theorem inrEq_6 (x : CardZModCond ι φ s k) (i : Fin s) (P : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k))))
    {f : MatAct (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k))} (hf : f ∈ (subgroupElim_4 κ n x i P).pl) :
    f.P = P ⊓ sections κ n i ⊓ natAddZeta κ n ∧
      ∃ f' : φ, f.ϖ = .inr (.inr (.inl (i, f'))) ∧ ∃ j, f.g = maxIntermediateField k s j (x.2.2.1 i f') := by
  simp only [subgroupElim_4, List.mem_map] at hf
  obtain ⟨f', -, rfl⟩ := hf
  exact ⟨rfl, f', rfl, _, rfl⟩
theorem kBound_3 (hφ : Fintype.card φ ≤ k) (x : CardZModCond ι φ s k) (i : Fin s)
    (P : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))) : (subgroupElim_4 κ n x i P).pl.length ≤ k := by
  simp only [subgroupElim_4, List.length_map]
  exact (List.length_filter_le _ _).trans (by rw [Finset.length_toList, Finset.card_univ]; exact hφ)
theorem inlLeCard_2 (hφ : Fintype.card φ ≤ k) (x : CardZModCond ι φ s k) (i : Fin s)
    (P : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))) :
    saMvP2 ((subgroupElim_4 κ n x i P).K (.inl ())) ≤ 1 + k * (saMvP2 P + (1 + (trEnd ι n s k + 1) ^ Fintype.card ι) + 2) := by
  have h := addBound_107 (Sum.inl ()) (subgroupElim_4 κ n x i P) (saMvP2 P + (1 + (trEnd ι n s k + 1) ^ Fintype.card ι) + 1)
    (fun f hf => by rw [(inrEq_6 x i P hf).1, addEq_123, addEq_123, elimEqCard_3]; exact le_rfl)
  have hl := kBound_3 (κ := κ) (n := n) hφ x i P
  calc _ ≤ _ := h
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) 1
theorem subgroupElimEq (x : CardZModCond ι φ s k) (j : ℕ) : subgroupElim_3 κ n x (j + 1) =
    if h : j < s then subgroupElim_3 κ n x j ⊓ sgElim κ n x ⟨j, h⟩ else subgroupElim_3 κ n x j := rfl
theorem cardBound_103 (hφ : Fintype.card φ ≤ k) (x : CardZModCond ι φ s k) : ∀ j : ℕ,
    saMvP2 (subgroupElim_3 κ n x j) + (1 + (trEnd ι n s k + 1) ^ Fintype.card ι) + 3 ≤
      (k + 2) ^ j * ((1 + (trEnd ι n s k + 1) ^ Fintype.card ι) + 4)
  | 0 => by
    simp only [pow_zero, one_mul]
    show 1 + _ + 3 ≤ _
    omega
  | j + 1 => by
    have ih := cardBound_103 hφ x j
    rw [subgroupElimEq]
    split_ifs with h
    · rw [addEq_123]
      have hK : saMvP2 (sgElim κ n x ⟨j, h⟩) ≤
          1 + k * (saMvP2 (subgroupElim_3 κ n x j) + (1 + (trEnd ι n s k + 1) ^ Fintype.card ι) + 2) :=
        inlLeCard_2 hφ x ⟨j, h⟩ (subgroupElim_3 κ n x j)
      calc saMvP2 (subgroupElim_3 κ n x j) + saMvP2 (sgElim κ n x ⟨j, h⟩) + (1 + (trEnd ι n s k + 1) ^ Fintype.card ι) + 3
          ≤ (k + 2) * (saMvP2 (subgroupElim_3 κ n x j) + (1 + (trEnd ι n s k + 1) ^ Fintype.card ι) + 3) := addBound_69 _ _ _ _ hK
        _ ≤ (k + 2) * ((k + 2) ^ j * ((1 + (trEnd ι n s k + 1) ^ Fintype.card ι) + 4)) := Nat.mul_le_mul_left _ ih
        _ = (k + 2) ^ (j + 1) * ((1 + (trEnd ι n s k + 1) ^ Fintype.card ι) + 4) := by ring
    · exact ih.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
theorem rangeEq_54 (x : CardZModCond ι φ s k) : ∀ j : ℕ, saMvP2 (subgroupElim_3 κ n x j) =
    1 + ∑ i ∈ Finset.range j, (if h : i < s then saMvP2 (sgElim κ n x ⟨i, h⟩) else 0)
  | 0 => by rw [Finset.sum_range_zero]; rfl
  | j + 1 => by
    rw [Finset.sum_range_succ, subgroupElimEq]
    split_ifs with h
    · rw [addEq_123, rangeEq_54 x j]; omega
    · rw [rangeEq_54 x j]; omega
theorem cardLePow (h11Aux : ConstantSizeCIntermediateField) (hk : 1 ≤ k) (hs : s ≤ k) (hι : Fintype.card ι ≤ k) (hφ : Fintype.card φ ≤ k)
    (hnk : n ≤ k) (x : CardZModCond ι φ s k) : ((List.finRange s).map fun i => saMvP2 (sgElim κ n x i)).sum ≤ constantSizeC k := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  have e1 : ∑ i : Fin s, saMvP2 (sgElim κ n x i) =
      ∑ i ∈ Finset.range s, (if h : i < s then saMvP2 (sgElim κ n x ⟨i, h⟩) else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < s then saMvP2 (sgElim κ n x ⟨i, h⟩) else 0) s]
    exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  have e2 := rangeEq_54 (κ := κ) (n := n) x s
  have h3 := cardBound_103 (κ := κ) (n := n) hφ x s
  have hB := ((h11Aux k s hk hs).2.2.2.2.1 (Fintype.card ι) n hι hnk).2.2
  have h4 : (k + 2) ^ s ≤ (k + 2) ^ (2 * k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : (trEnd ι n s k + 1) ^ Fintype.card ι ≤ (gBA (Fintype.card ι) n k s + 2) ^ k :=
    (Nat.pow_le_pow_left (by unfold trEnd; omega) _).trans (Nat.pow_le_pow_right (by omega) hι)
  have h6Aux : (k + 2) ^ s * ((1 + (trEnd ι n s k + 1) ^ Fintype.card ι) + 4) ≤
      (k + 2) ^ (2 * k + 2) * ((gBA (Fintype.card ι) n k s + 2) ^ k + 8) :=
    Nat.mul_le_mul h4 (by omega)
  omega
section valLtOne
variable (hk : 1 ≤ k) (hs : s ≤ k) (hR : (k : ℝ) ^ 2 + 2 * k + 2 ≤ constantSizeC k) (hR3 : 3 ≤ constantSizeC k)
include hk hR
theorem elimTraceEnd_8 : (natAddZeta κ n : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))).ForAllA (FamSym ι κ φ s (trEnd ι n s k) k) :=
  ⟨(atomForAllData _ _ _ _).2 ⟨⟨_, inrMembership_3⟩, valueNonneg_66 hk, by nlinarith [oneBound_35 (s := s) hk]⟩, inlMemElim _⟩
theorem elimTraceEnd_7 (i : Fin s) :
    (sections κ n i : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k)))).ForAllA (FamSym ι κ φ s (trEnd ι n s k) k) := by
  have h0 := valueNonneg_66 (s := s) hk
  have h1 := oneBound_35 (s := s) hk
  unfold sections
  refine forAllD (q := FamSym ι κ φ s (trEnd ι n s k) k) _ ?_ _ ?_
  · exact ⟨(atomForAllData _ _ _ _).2 ⟨⟨_, inrMembership_2 i⟩, by linarith, by nlinarith⟩, inrMemElim _ i _⟩
  · intro w hw
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact ⟨(atomForAllData _ _ _ _).2 ⟨⟨_, inrMembership_2 i⟩, by linarith, by nlinarith⟩, inrMemElim _ i _⟩
include hs hR3 in
theorem inlForAllData (x : CardZModCond ι φ s k) (i : Fin s) (P : sm6 (IhCases (sgA ι κ φ s) (elim6 ι s (trEnd ι n s k))))
    (hP : P.ForAllA (FamSym ι κ φ s (trEnd ι n s k) k)) :
    ((subgroupElim_4 κ n x i P).K (.inl ())).ForAllA (FamSym ι κ φ s (trEnd ι n s k) k) := by
  have h0 := valueNonneg_66 (s := s) hk
  have h1 := oneBound_35 (s := s) hk
  have hg := powNonneg_4 hk x i
  apply forAllData_4
  · refine ⟨(iffIffSubalgebra _ _ _).2 ⟨fun l => ?_, ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))), ?_⟩, ?_, ?_⟩, subalgebraAux_56 _ _ _⟩
    · show subgroupAux_25 κ x i l ≤ 1
      unfold subgroupAux_25
      split_ifs
      exacts [subgroupLeOne hR3 x l, zero_le_one]
    · show 1 / 2 ≤ subgroupAux_25 κ x i (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
      unfold subgroupAux_25
      rw [if_pos (inrMembership_2 i)]
      show (1 / 2 : ℝ≥0) ≤ 1
      norm_num
    · exact valueNonneg_98 hk _ hg.1
    · exact (powBoundAux_207 hk hs _ hg.1 hg.2).trans hR
  · intro f hf
    obtain ⟨hfP, f', -, j, hgf⟩ := inrEq_6 x i P hf
    refine ⟨?_, ?_⟩
    · rw [hfP]
      exact ⟨⟨hP, elimTraceEnd_7 hk hR i⟩, elimTraceEnd_8 hk hR⟩
    · have hG := kBound_2 (s := s) hk j _ (Nat.lt_succ_iff.1 (x.2.2.1 i f').isLt)
      refine ⟨(atomForAllData _ _ _ _).2 ⟨⟨_, Finset.mem_singleton_self _⟩, ?_, ?_⟩, inlMemElim _⟩
      · show 0 ≤ f.g + intermediateFieldAux_2 k s
        rw [hgf]
        exact add_nonneg (le_max_left _ _) h0
      · show f.g + intermediateFieldAux_2 k s ≤ _
        rw [hgf]
        nlinarith
include hs hR3 in
theorem forAllDataTraceEnd (x : CardZModCond ι φ s k) : ∀ j : ℕ, (subgroupElim_3 κ n x j).ForAllA (FamSym ι κ φ s (trEnd ι n s k) k)
  | 0 => elimTraceEnd_8 hk hR
  | j + 1 => by
    rw [subgroupElimEq]
    split_ifs with h
    · exact (forAllDataIff _ _ _).2 ⟨forAllDataTraceEnd x j, inlForAllData hk hs hR hR3 x ⟨j, h⟩ _ (forAllDataTraceEnd x j)⟩
    · exact forAllDataTraceEnd x j
end valLtOne
end subgroupElim_2
end LengthFilterLeOfFnEqMapTheory
theorem constantSizeCAux_2 (h11Aux : ConstantSizeCIntermediateField) : CardSubgroupElimCond := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs
  have hk : 1 ≤ k := by omega
  have hE := (h11Aux k s hk hs).2.2.2.2.2.1
  have hR : k ^ 2 + 2 * k + 2 ≤ constantSizeC k := by nlinarith
  have hR3 : 3 ≤ constantSizeC k := by nlinarith
  have sqrtCard_3 : (k : ℝ) ^ 2 + 2 * k + 2 ≤ constantSizeC k := by exact_mod_cast hR
  refine ⟨by nlinarith, fun x => ?_⟩
  refine ⟨⟨?_, (show n ≤ constantSizeC k by omega), (show 0 < constantSizeC k by omega)⟩, ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))⟩, ?_, ?_, ?_, ?_, ?_⟩
  · show Fintype.card (sgA ι κ φ s) ≤ constantSizeC k
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    have h1 := Nat.mul_le_mul hs hφ
    have h2 := Nat.mul_le_mul hs hι
    nlinarith
  · intro l
    show 0 < subgroupAux_11 ι κ φ n s l ∧ subgroupAux_11 ι κ φ n s l ≤ n
    rcases l with l | c | p | q | u
    exacts [⟨hn, le_rfl⟩, ⟨hn, le_rfl⟩, ⟨Nat.one_pos, hn⟩, ⟨hn, le_rfl⟩, ⟨hn, le_rfl⟩]
  · intro l
    show 2 / ((constantSizeC k : ℕ) : ℝ) ≤ (subgroupAux_14 x l : ℝ) ∧ (subgroupAux_14 x l : ℝ) ≤ 2 - 1 / ((constantSizeC k : ℕ) : ℝ)
    have h := LengthFilterLeOfFnEqMapTheory.oneEqSubBoundLe hR3 x l
    have hR0Aux : (1 : ℝ) ≤ constantSizeC k := by exact_mod_cast (show 1 ≤ constantSizeC k by omega)
    have : 1 / ((constantSizeC k : ℕ) : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hR0Aux
    exact ⟨h.1, by linarith [h.2]⟩
  · exact LengthFilterLeOfFnEqMapTheory.inlMemElim _
  · show (((List.finRange s).map fun i => subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)).map
      fun r => saMvP2 (r.K (Sum.inl ()))).sum ≤ constantSizeC k
    rw [List.map_map]
    exact LengthFilterLeOfFnEqMapTheory.cardLePow h11Aux hk hs hι hφ hnk x
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, LengthFilterLeOfFnEqMapTheory.inlForAllData hk hs sqrtCard_3 hR3 x i _ (LengthFilterLeOfFnEqMapTheory.forAllDataTraceEnd hk hs sqrtCard_3 hR3 x i), ?_⟩
    · show IhCases.SrLam (constantSizeC k) (IhCases.t (Sum.inr (Sum.inl i) : elim6 ι s (trEnd ι n s k)) (subgroupAux_10 κ i) (intermediateFieldAux_2 k s))
      exact (LengthFilterLeOfFnEqMapTheory.atomForAllData _ _ _ _).2 ⟨⟨_, LengthFilterLeOfFnEqMapTheory.inrMembership_2 i⟩, LengthFilterLeOfFnEqMapTheory.valueNonneg_66 hk,
        by nlinarith [LengthFilterLeOfFnEqMapTheory.oneBound_35 (s := s) hk]⟩
    · intro f hf
      obtain ⟨-, f', hϖ, j, hgf⟩ := LengthFilterLeOfFnEqMapTheory.inrEq_6 x i _ hf
      refine ⟨?_, ?_⟩
      · show subgroupAux_11 ι κ φ n s f.ϖ = 1
        rw [hϖ]
        rfl
      · rw [hgf]
        exact le_max_left _ _
end Arithmetic.ConstTuple
end
end
/- P.M37448 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
theorem nLtPow_3 (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega
theorem powBoundAux_257 (k : ℕ) : 100 * k ^ 3 ≤ constantSizeC k := by
  have h1 : k ^ 3 ≤ 2 ^ (k * 3) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (nLtPow_3 k).le 3
  have exp148 : 2 ^ (k + 4) = 2 ^ k * 16 := by rw [pow_add]; norm_num
  have h2 : k * 3 + 7 ≤ 2 ^ (k + 4) := by
    have := nLtPow_3 k
    rw [exp148]; omega
  have h3 : 2 ^ (k + 4) ≤ 2 ^ 2 ^ (k + 4) := (nLtPow_3 _).le
  have h5 : 2 ^ (k * 3 + 7) ≤ constantSizeC k := by
    unfold constantSizeC; exact Nat.pow_le_pow_right (by norm_num) (h2.trans h3)
  calc 100 * k ^ 3 ≤ 2 ^ 7 * 2 ^ (k * 3) := Nat.mul_le_mul (by norm_num) h1
    _ = 2 ^ (k * 3 + 7) := by rw [← pow_add, add_comm]
    _ ≤ constantSizeC k := h5
theorem powPos_5 (k s j : ℕ) (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjs : j ≤ s) :
    0 < mvPolyBound k s j ∧ 0 ≤ mvPolyBound k s (j - 1) ∧ mvPolyBound k s (j - 1) ≤ mvPolyBound k s j * (1 / (12 * (k : ℝ) ^ 4)) ∧
      0 ≤ intermediateFieldAux_2 k s ∧ intermediateFieldAux_2 k s ≤ mvPolyBound k s j * (1 / (12 * (k : ℝ) ^ 4)) / 20 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have hq : 0 < 1 / (4 * mvPolyGt k) := by
    unfold mvPolyGt; apply one_div_pos.mpr; nlinarith
  have hr : eCImpl k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold eCImpl; ring
  have h12 : (0 : ℝ) < 12 * (k : ℝ) ^ 4 := mul_pos (by norm_num) (pow_pos hK0 4)
  have hr0 : 0 < 1 / (12 * (k : ℝ) ^ 4) := one_div_pos.mpr h12
  have hr1 : 1 / (12 * (k : ℝ) ^ 4) ≤ 1 := by
    rw [div_le_one h12]
    have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hK
    linarith
  have hcj : mvPolyBound k s j = 1 / (4 * mvPolyGt k) * (1 / (12 * (k : ℝ) ^ 4)) ^ (s - j) := by
    unfold mvPolyBound; rw [if_neg (by omega), hr]
  have hc1 : mvPolyBound k s 1 = 1 / (4 * mvPolyGt k) * (1 / (12 * (k : ℝ) ^ 4)) ^ (s - 1) := by
    unfold mvPolyBound; rw [if_neg (by omega), hr]
  have hcpos : 0 < mvPolyBound k s j := by rw [hcj]; exact mul_pos hq (pow_pos hr0 _)
  have hMulPosEq_3 : 0 < mvPolyBound k s 1 := by rw [hc1]; exact mul_pos hq (pow_pos hr0 _)
  have hprev : 0 ≤ mvPolyBound k s (j - 1) ∧ mvPolyBound k s (j - 1) ≤ mvPolyBound k s j * (1 / (12 * (k : ℝ) ^ 4)) := by
    rcases Nat.lt_or_ge 1 j with h | h
    · have hc' : mvPolyBound k s (j - 1) = 1 / (4 * mvPolyGt k) * (1 / (12 * (k : ℝ) ^ 4)) ^ (s - (j - 1)) := by
        unfold mvPolyBound; rw [if_neg (by omega), hr]
      have hsj : s - (j - 1) = s - j + 1 := by omega
      rw [hc', hsj, pow_succ, hcj]
      exact ⟨mul_nonneg hq.le (mul_nonneg (pow_nonneg hr0.le _) hr0.le), le_of_eq (by ring)⟩
    · have h0 : mvPolyBound k s (j - 1) = 0 := by
        have : j - 1 = 0 := by omega
        rw [this]; unfold mvPolyBound; simp
      rw [h0]
      exact ⟨le_refl 0, mul_nonneg hcpos.le hr0.le⟩
  have intermediateFieldAdjoin_53 : intermediateFieldAux_2 k s = mvPolyBound k s 1 * (1 / (12 * (k : ℝ) ^ 4)) / 20 := by
    unfold intermediateFieldAux_2; rw [← hr]; ring
  have hValEq_20 : mvPolyBound k s 1 ≤ mvPolyBound k s j := by
    rw [hc1, hcj]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1 (by omega)) hq.le
  refine ⟨hcpos, hprev.1, hprev.2, ?_, ?_⟩
  · rw [intermediateFieldAdjoin_53]; exact div_nonneg (mul_nonneg hMulPosEq_3.le hr0.le) (by norm_num)
  · rw [intermediateFieldAdjoin_53]
    have := mul_le_mul_of_nonneg_right hValEq_20 hr0.le
    linarith
theorem addLeS_2 (K R w c e c1 polyMvP mu ga placeMaxMembership S : ℝ) (hK : 1 ≤ K) (hR : 100 * K ^ 3 ≤ R) (hw : 0 ≤ w)
    (hc : c = 12 * K ^ 4 * w) (he : e = 1 / (12 * K ^ 2)) (hC1Nonneg : 0 ≤ c1) (hc1 : c1 ≤ w)
    (hValueNonneg_62 : 0 ≤ polyMvP) (intermediateFieldAdjoin_53 : polyMvP ≤ w / 20) (hmuImpl : mu ≤ (1 + 2 * K) * polyMvP) (hGaNonneg : 0 ≤ ga)
    (hga : ga ≤ K ^ 2 / 4) (hAddBound_25 : placeMaxMembership ≤ ga + 2 * e + 1 / R)
    (hS : (c - 2 * c1 - 4 * polyMvP) * (ga + 1 / K - K ^ 2 * (1 / R)) - K * polyMvP ≤ S) :
    c * placeMaxMembership + mu + polyMvP + c * e ≤ S := by
  subst hc he
  have hK0 : 0 < K := by linarith
  have subgroupAux_124 : 1 ≤ K ^ 3 := one_le_pow₀ hK
  have hR0Aux : 0 < R := by linarith
  have hv0Aux : 0 ≤ 1 / R := one_div_nonneg.mpr hR0Aux.le
  have hu1 : 1 / K ≤ 1 := by rw [div_le_one hK0]; exact hK
  have hKu : K * (1 / K) = 1 := mul_one_div_cancel hK0.ne'
  have h12 : 12 * K ^ 2 * (1 / (12 * K ^ 2)) = 1 :=
    mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 2)).ne'
  have hF : 100 * K ^ 3 * (1 / R) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hR hv0Aux
    have hValueEqZero_16 : R * (1 / R) = 1 := mul_one_div_cancel hR0Aux.ne'
    linarith
  have hExpEqExpLeExp_2 : 0 ≤ K * w := mul_nonneg hK0.le hw
  have hPowEqMulNonneg_3 : 0 ≤ K ^ 3 * w := mul_nonneg (pow_nonneg hK0.le 3) hw
  have hcoordEach := mul_le_mul_of_nonneg_left hF hExpEqExpLeExp_2
  have NumLam := mul_le_mul_of_nonneg_left hF hPowEqMulNonneg_3
  have E1Impl : K ^ 4 * w * (1 / K) = K ^ 3 * w := by linear_combination (K ^ 3 * w) * hKu
  have E2 : K ^ 4 * w * (1 / (12 * K ^ 2)) = K ^ 2 * w / 12 := by
    linear_combination (K ^ 2 * w / 12) * h12
  have colEqMemValSubring : c1 * (1 / K) ≤ c1 := mul_le_of_le_one_right hC1Nonneg hu1
  have BinaryPolynomial : polyMvP * (1 / K) ≤ polyMvP := mul_le_of_le_one_right hValueNonneg_62 hu1
  have MumfordTateBounds : 0 ≤ c1 * (K ^ 2 * (1 / R)) := mul_nonneg hC1Nonneg (mul_nonneg (by positivity) hv0Aux)
  have ModelSpecCond : 0 ≤ polyMvP * (K ^ 2 * (1 / R)) := mul_nonneg hValueNonneg_62 (mul_nonneg (by positivity) hv0Aux)
  have ModelSpecCond_2 : c1 * ga ≤ w * (K ^ 2 / 4) := mul_le_mul hc1 hga hGaNonneg hw
  have AlgNumbersSubgroupCond : polyMvP * ga ≤ w / 20 * (K ^ 2 / 4) := mul_le_mul intermediateFieldAdjoin_53 hga hGaNonneg (by linarith)
  have logLeFinrank_2 : K * polyMvP ≤ K * (w / 20) := mul_le_mul_of_nonneg_left intermediateFieldAdjoin_53 hK0.le
  have NumFieldAlgNumbersCond_3 : polyMvP ≤ K * polyMvP := le_mul_of_one_le_left hValueNonneg_62 hK
  have hMulEqMulLeMulOfNonnegLeft : 12 * K ^ 4 * w * placeMaxMembership ≤ 12 * K ^ 4 * w * (ga + 2 * (1 / (12 * K ^ 2)) + 1 / R) :=
    mul_le_mul_of_nonneg_left hAddBound_25 (mul_nonneg (by positivity) hw)
  have M0 : K ≤ K ^ 2 := by nlinarith
  have M1Impl : K ^ 2 ≤ K ^ 3 := by nlinarith
  have M2 : K ^ 2 * w ≤ K ^ 3 * w := mul_le_mul_of_nonneg_right M1Impl hw
  have M3Impl : K * w ≤ K ^ 3 * w := mul_le_mul_of_nonneg_right (M0.trans M1Impl) hw
  have FrobeniusCongruences : w ≤ K ^ 3 * w := le_mul_of_one_le_left hw subgroupAux_124
  linarith
theorem maxLePow_3 {φ : Type} [Fintype φ] (A : Finset φ) (K c b θ : ℝ) (G : φ → ℕ) (d : φ → ℝ)
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hb : b ≤ c) (hθ : 0 ≤ θ) (hcard : (Fintype.card φ : ℝ) ≤ K)
    (hd : ∀ f, 0 ≤ d f ∧ d f ≤ 1 / 4) (hG : ∀ f, (G f : ℝ) ≤ K) :
    ∑ f ∈ A, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ c * K ^ 2 / 3 := by
  have hKc : 0 ≤ K * c := mul_nonneg hK hc
  have htermA : ∀ f, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ 1 / 4 * (K * c) := by
    intro f
    have hG0Aux : (0 : ℝ) ≤ G f := Nat.cast_nonneg _
    have hm : max 0 ((G f : ℝ) * b - 4 * θ) ≤ K * c := by
      apply max_le hKc
      have : (G f : ℝ) * b ≤ (G f : ℝ) * c := mul_le_mul_of_nonneg_left hb hG0Aux
      have : (G f : ℝ) * c ≤ K * c := mul_le_mul_of_nonneg_right (hG f) hc
      linarith
    exact mul_le_mul (hd f).2 hm (le_max_left _ _) (by norm_num)
  have hMulNonnegEq_6 := mul_nonneg hK hKc
  calc ∑ f ∈ A, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ ∑ f, d f * max 0 ((G f : ℝ) * b - 4 * θ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
          (fun f _ _ => mul_nonneg (hd f).1 (le_max_left _ _))
    _ ≤ ∑ _f : φ, 1 / 4 * (K * c) := Finset.sum_le_sum (fun f _ => htermA f)
    _ = (Fintype.card φ : ℝ) * (1 / 4 * (K * c)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ K * (1 / 4 * (K * c)) := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ ≤ c * K ^ 2 / 3 := by linarith
theorem powLeMax_5 {φ : Type} [Fintype φ] (A : Finset φ) (K R a θ γ : ℝ) (G : φ → ℕ) (d : φ → ℝ)
    (hK : 0 ≤ K) (hR0Aux : 0 < R) (ha : 0 ≤ a) (hθ : 0 ≤ θ) (hcard : (Fintype.card φ : ℝ) ≤ K)
    (hd : ∀ f, 0 ≤ d f ∧ d f ≤ 1 / 4) (hG : ∀ f, (G f : ℝ) ≤ K)
    (hA : ∀ f, f ∉ A → G f = 0 ∨ d f < 1 / R)
    (hsum : γ + 1 / K ≤ ∑ f, (G f : ℝ) * d f) :
    a * (γ + 1 / K - K ^ 2 * (1 / R)) - K * θ ≤ ∑ f ∈ A, d f * max 0 ((G f : ℝ) * a - 4 * θ) := by
  classical
  have hMulDistinct_2 : 0 ≤ K * (1 / R) := mul_nonneg hK (one_div_nonneg.mpr hR0Aux.le)
  have hdA : ∑ f ∈ A, d f ≤ K / 4 := by
    calc ∑ f ∈ A, d f ≤ ∑ f, d f :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun f _ _ => (hd f).1)
      _ ≤ ∑ _f : φ, (1 / 4 : ℝ) := Finset.sum_le_sum (fun f _ => (hd f).2)
      _ = (Fintype.card φ : ℝ) * (1 / 4) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K / 4 := by linarith
  have hex : ∑ f ∈ Aᶜ, (G f : ℝ) * d f ≤ K ^ 2 * (1 / R) := by
    have htermA : ∀ f ∈ Aᶜ, (G f : ℝ) * d f ≤ K * (1 / R) := by
      intro f hf
      rw [Finset.mem_compl] at hf
      rcases hA f hf with h | h
      · rw [h, Nat.cast_zero, zero_mul]; exact hMulDistinct_2
      · exact mul_le_mul (hG f) h.le (hd f).1 hK
    calc ∑ f ∈ Aᶜ, (G f : ℝ) * d f ≤ ∑ _f ∈ Aᶜ, K * (1 / R) := Finset.sum_le_sum htermA
      _ ≤ ∑ _f : φ, K * (1 / R) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hMulDistinct_2)
      _ = (Fintype.card φ : ℝ) * (K * (1 / R)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K * (K * (1 / R)) := mul_le_mul_of_nonneg_right hcard hMulDistinct_2
      _ = K ^ 2 * (1 / R) := by ring
  have hsplit : ∑ f ∈ A, (G f : ℝ) * d f + ∑ f ∈ Aᶜ, (G f : ℝ) * d f = ∑ f, (G f : ℝ) * d f :=
    Finset.sum_add_sum_compl A _
  have hinAux : γ + 1 / K - K ^ 2 * (1 / R) ≤ ∑ f ∈ A, (G f : ℝ) * d f := by linarith
  have hlowAux : ∑ f ∈ A, d f * ((G f : ℝ) * a - 4 * θ) ≤ ∑ f ∈ A, d f * max 0 ((G f : ℝ) * a - 4 * θ) :=
    Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hd f).1)
  have hexpAux : ∑ f ∈ A, d f * ((G f : ℝ) * a - 4 * θ) =
      a * ∑ f ∈ A, (G f : ℝ) * d f - 4 * θ * ∑ f ∈ A, d f := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun f _ => by ring)
  have h1 : a * (γ + 1 / K - K ^ 2 * (1 / R)) ≤ a * ∑ f ∈ A, (G f : ℝ) * d f :=
    mul_le_mul_of_nonneg_left hinAux ha
  have h2 : 4 * θ * ∑ f ∈ A, d f ≤ 4 * θ * (K / 4) := mul_le_mul_of_nonneg_left hdA (by linarith)
  linarith
set_option maxHeartbeats 250000 in
theorem oneLePow_2 : CardCond_14 := by
  intro ι φ _ _ s k _hι hφ hk _hs g τ γ natIdealEq_2 hτ hj
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have subgroupAux_124 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hK
  have hK2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hR : 100 * (k : ℝ) ^ 3 ≤ (constantSizeC k : ℝ) := by exact_mod_cast powBoundAux_257 k
  have hR0Aux : (0 : ℝ) < constantSizeC k := by linarith
  have hRangeMembership : (Fintype.card φ : ℝ) ≤ k := by exact_mod_cast hφ
  have heC : eCImpl k = 1 / (12 * (k : ℝ) ^ 2) := rfl
  have he0 : 0 ≤ eCImpl k := by rw [heC]; positivity
  have hOneDivEq : eCImpl k ≤ 1 / 12 := by
    rw [heC]; apply one_div_le_one_div_of_le (by norm_num); nlinarith
  have mvPolyOptionEquivPoly : eCImpl k / k ≤ 1 / 12 := le_trans (div_le_self he0 hK) hOneDivEq
  have hMulEqMulNonneg_9 : 0 ≤ eCImpl k / k := div_nonneg he0 hK0.le
  have hZModEq_12 : ∀ j, j < s → ∑ f, (g j f : ℝ) * natIdealEq_2 j f ≤ (k : ℝ) ^ 2 / 4 := by
    intro j hj'
    have h := hj j hj'
    calc ∑ f, (g j f : ℝ) * natIdealEq_2 j f ≤ ∑ _f : φ, (k : ℝ) * (1 / 4) :=
          Finset.sum_le_sum (fun f _ => mul_le_mul (by exact_mod_cast (h.1 f).1) (h.1 f).2.2
            (h.1 f).2.1 hK0.le)
      _ = (Fintype.card φ : ℝ) * ((k : ℝ) * (1 / 4)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (k : ℝ) * ((k : ℝ) * (1 / 4)) := mul_le_mul_of_nonneg_right hRangeMembership (by positivity)
      _ = (k : ℝ) ^ 2 / 4 := by ring
  have hCardEq_22 : ∀ j, j < s → γ j ≤ (k : ℝ) ^ 2 / 4 := by
    intro j hj'
    have h1 := (hj j hj').2.2
    have h2 := hZModEq_12 j hj'
    have h3 : 0 ≤ 1 / (k : ℝ) := by positivity
    linarith
  have cardLeOfAddLeRight : ∀ l, ⌈(τ l + eCImpl k / k) * (constantSizeC k : ℝ)⌉₊ < constantSizeC k := by
    intro l
    have hy0 : 0 ≤ (τ l + eCImpl k / k) * (constantSizeC k : ℝ) := mul_nonneg (by linarith [(hτ l).1]) hR0Aux.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2 : (τ l + eCImpl k / k) * (constantSizeC k : ℝ) ≤ (1 / 4 + 1 / 12) * (constantSizeC k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [(hτ l).2]) hR0Aux.le
    have h3 : (⌈(τ l + eCImpl k / k) * (constantSizeC k : ℝ)⌉₊ : ℝ) < constantSizeC k := by linarith
    exact_mod_cast h3
  have hgq : ∀ i : Fin s, ⌈(γ i + 2 * eCImpl k) * (constantSizeC k : ℝ)⌉₊ ≤ k * k * constantSizeC k := by
    intro i
    have hIsLtEq := hCardEq_22 i i.isLt
    have hValueNonneg_24 := (hj i i.isLt).2.1
    have hy0 : 0 ≤ (γ i + 2 * eCImpl k) * (constantSizeC k : ℝ) := mul_nonneg (by linarith) hR0Aux.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2 : (γ i + 2 * eCImpl k) * (constantSizeC k : ℝ) ≤ ((k : ℝ) ^ 2 / 4 + 1 / 6) * (constantSizeC k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hR0Aux.le
    have h4 : (constantSizeC k : ℝ) ≤ (k : ℝ) ^ 2 * (constantSizeC k : ℝ) := le_mul_of_one_le_left hR0Aux.le hK2
    have h3 : (⌈(γ i + 2 * eCImpl k) * (constantSizeC k : ℝ)⌉₊ : ℝ) ≤ ((k * k * constantSizeC k : ℕ) : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast h3
  refine ⟨(fun l => ⟨⌈(τ l + eCImpl k / k) * (constantSizeC k : ℝ)⌉₊, cardLeOfAddLeRight l⟩,
      fun i => ⟨⌈(γ i + 2 * eCImpl k) * (constantSizeC k : ℝ)⌉₊, Nat.lt_succ_of_le (hgq i)⟩,
      fun i f => ⟨g i f, Nat.lt_succ_of_le ((hj i i.isLt).1 f).1⟩,
      fun i f => decide (1 ≤ g i f ∧ 1 / (constantSizeC k : ℝ) ≤ natIdealEq_2 i f)), ?_, ?_, ?_⟩
  · unfold MaxSubgroupCond
    refine ⟨?_, ?_, ?_⟩
    · intro i f h
      dsimp only at h ⊢
      simp only [decide_eq_true_eq] at h
      exact ⟨rfl, h.1⟩
    · intro l
      have hy0 : 0 ≤ (τ l + eCImpl k / k) * (constantSizeC k : ℝ) := mul_nonneg (by linarith [(hτ l).1]) hR0Aux.le
      have h1 := Nat.ceil_lt_add_one hy0
      have h0 := Nat.le_ceil ((τ l + eCImpl k / k) * (constantSizeC k : ℝ))
      have h3 : (τ l + eCImpl k / k + 3 / (constantSizeC k : ℝ)) * (constantSizeC k : ℝ) = (τ l + eCImpl k / k) * (constantSizeC k : ℝ) + 3 := by
        rw [add_mul, div_mul_cancel₀ (3 : ℝ) hR0Aux.ne']
      unfold maxSubgroup
      dsimp only
      push_cast
      constructor
      · rw [le_div_iff₀ hR0Aux]
        exact le_trans h0 (le_max_right _ _)
      · rw [div_le_iff₀ hR0Aux, h3]
        apply max_le <;> linarith
    · intro i
      unfold subEvalEq
      dsimp only
      rw [le_div_iff₀ hR0Aux]
      exact Nat.le_ceil _
  · unfold HeightGap
    refine ⟨?_, ?_, ?_⟩
    · intro i f _
      exact ((hj i i.isLt).1 f).2.1
    · intro i
      unfold intermediateFieldAux_14 maxIntermediateField maxAux_7 subEvalEq
      dsimp only
      have hi := hj i i.isLt
      obtain ⟨hcpos, hValueNonneg_36, hByEq_20, hValuePos_26, hEmbeddingEqNormEmbeddingLeHouse⟩ := powPos_5 k s (↑i + 1) hk (by omega) (by omega)
      have h12 : 12 * (k : ℝ) ^ 4 * (1 / (12 * (k : ℝ) ^ 4)) = 1 :=
        mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 4)).ne'
      have hw : 0 ≤ mvPolyBound k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4)) :=
        mul_nonneg hcpos.le (one_div_nonneg.mpr (by positivity))
      have hwc : mvPolyBound k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4)) ≤ mvPolyBound k s (↑i + 1) * (1 / 12) := by
        apply mul_le_mul_of_nonneg_left _ hcpos.le
        apply one_div_le_one_div_of_le (by norm_num)
        have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hK
        linarith
      have hmuImpl : intermediateFieldIoc k s (↑i + 1) ≤ (1 + 2 * (k : ℝ)) * intermediateFieldAux_2 k s := by
        unfold intermediateFieldIoc
        have : ((s - (↑i + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : s - (↑i + 1) ≤ k)
        exact mul_le_mul_of_nonneg_right (by linarith) hValuePos_26
      have hAddBound_25 : (⌈(γ ↑i + 2 * eCImpl k) * (constantSizeC k : ℝ)⌉₊ : ℝ) / (constantSizeC k : ℝ) ≤
          γ ↑i + 2 * eCImpl k + 1 / (constantSizeC k : ℝ) := by
        have h5 : (γ ↑i + 2 * eCImpl k + 1 / (constantSizeC k : ℝ)) * (constantSizeC k : ℝ) =
            (γ ↑i + 2 * eCImpl k) * (constantSizeC k : ℝ) + 1 := by
          linear_combination one_div_mul_cancel hR0Aux.ne'
        rw [div_le_iff₀ hR0Aux, h5]
        exact (Nat.ceil_lt_add_one (mul_nonneg (by linarith [hi.2.1]) hR0Aux.le)).le
      refine addLeS_2 (k : ℝ) (constantSizeC k : ℝ) (mvPolyBound k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4))) _ _
        (mvPolyBound k s (↑i + 1 - 1)) _ _ (γ ↑i) _ _ hK hR hw
        (by linear_combination (-mvPolyBound k s (↑i + 1)) * h12) heC hValueNonneg_36 hByEq_20 hValuePos_26 hEmbeddingEqNormEmbeddingLeHouse hmuImpl hi.2.1
        (hCardEq_22 i i.isLt) hAddBound_25 ?_
      refine powLeMax_5 _ (k : ℝ) (constantSizeC k : ℝ) _ (intermediateFieldAux_2 k s) (γ ↑i) (fun f => g ↑i f)
        (fun f => natIdealEq_2 ↑i f) hK0.le hR0Aux (by linarith) hValuePos_26 hRangeMembership (fun f => ⟨(hi.1 f).2.1, (hi.1 f).2.2⟩)
        (fun f => by exact_mod_cast (hi.1 f).1) (fun f hf => ?_) hi.2.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, not_and,
        not_le] at hf
      by_cases hg : g ↑i f = 0
      · exact Or.inl hg
      · exact Or.inr (hf (by omega))
    · intro i
      unfold maxIntermediateField maxAux_7
      dsimp only
      have hi := hj i i.isLt
      obtain ⟨hcpos, hValueNonneg_36, -, hValuePos_26, -⟩ := powPos_5 k s (↑i + 1) hk (by omega) (by omega)
      have hb : mvPolyBound k s (↑i + 1) - 2 * mvPolyBound k s (↑i + 1 - 1) - 4 * intermediateFieldAux_2 k s ≤ mvPolyBound k s (↑i + 1) := by linarith
      apply maxLePow_3 _ (k : ℝ) (mvPolyBound k s (↑i + 1)) (mvPolyBound k s (↑i + 1) - 2 * mvPolyBound k s (↑i + 1 - 1) - 4 * intermediateFieldAux_2 k s) (intermediateFieldAux_2 k s) (fun f => g ↑i f)
        (fun f => natIdealEq_2 ↑i f) hK0.le hcpos.le hb hValuePos_26 hRangeMembership
        (fun f => ⟨(hi.1 f).2.1, (hi.1 f).2.2⟩) (fun f => by exact_mod_cast (hi.1 f).1)
  · intro i f
    simp only [decide_eq_true_eq]
end Arithmetic.ConstTuple
end
end
/- P.M11191 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 UFRep)
namespace RenameXSupportMonomSubsetTheory
open APF.PPM.WCP.SuppWt (qMemDep2 qDep4 depDep7 qDep2 univEqOne valNonneg21)
section gen
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ}
  {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [CommRing K] {γ : ℝ}
theorem subEqAddNeg_2 {S : Type} [CommRing S] {Φ : WVD.MulSubgroups S} {g : ℤ} {a b : WittVector p S}
    (ha : WVD.AnalyticAtH Φ g m a) (hb : WVD.AnalyticAtH Φ g m b) : WVD.AnalyticAtH Φ g m (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.exAlgClos
theorem monomialMemSum {S : Type} [CommRing S] [Algebra K S] {Φ : WVD.MulSubgroups S} (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : Pt p σ S} {g : ℤ} (hz : ∀ l, WVD.AnalyticAtH Φ g m (z l))
    (I : ProjH (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (domDeg p I l : ℤ)) :=
  depMem7 Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) fun a ha => by
    classical
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finset.mul_sum]
theorem sumEqMul_10 (g : ℤ) (I : ProjH (fun _ : σ => m + 1)) :
    ((g * ∑ l, (domDeg p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * idlEqP p 1 I := by
  rw [depE]
  push_cast
  simp only [Pi.one_apply, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring
theorem monomialMemDep_2 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : Pt p σ (psIdl K dep)} {g : ℤ}
    (hz : ∀ l, WVD.AnalyticAtH (dep4 p dep K (m + 1) T) g m (z l)) (I : ProjH (fun _ : σ => m + 1)) (c : K) :
    ev K _ z (monomial I c) ∈ smDep p dep K (valLtOne2 T) (g * idlEqP p 1 I) := by
  rw [← sumEqMul_10]
  exact qDep4 hn (monomialMemSum (Φ := dep4 p dep K (m + 1) T) (WVD.monotoneMvP _)
    (fun c => WVD.mvPMem _ c) hz I c)
theorem depMembership_18 (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {z : Pt p σ (psIdl K dep)} {g : ℤ} (hg : 0 ≤ g)
    (hz : ∀ l, WVD.AnalyticAtH (dep4 p dep K (m + 1) T) g m (z l)) {A : psIdl K (fun _ : σ => m + 1)}
    (hA : A ∈ smDep p _ K 1 γ) : ev K _ z A ∈ smDep p dep K (valLtOne2 T) (g * γ) := by
  rw [A.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => qMemDep2 (fun _ => le_rfl) ?_ (monomialMemDep_2 hn hz a _)
  exact mul_le_mul_of_nonneg_left (depIffSupp.1 hA a ha) (by exact_mod_cast hg)
theorem monomialMemDep (hn : ∀ l, dep l ≤ m + 1) {T : Finset ι} {y : Pt p ι K} {z : Pt p σ (psIdl K dep)}
    (hz : ∀ l, WVD.AnalyticAtH (dep10 dep K (m + 1) T y) (-1) m (z l)) {I : ProjH (fun _ : σ => m + 1)}
    (hI : γ < idlEqP p 1 I) : ev K _ z (monomial I 1) ∈ smDep4 dep K y (valLtOne2 T) γ := by
  have h := monomialMemSum (K := K) (Φ := dep10 dep K (m + 1) T y)
    (fun _ _ hxy _ hP => WVD.monotoneMvP _ hxy hP)
    (fun c => by
      show algIndepEqZero dep K y (algebraMap K _ c) ∈ (WVD.mvP14 K _).F 0
      rw [AlgHom.commutes]
      exact WVD.mvPMem _ c) hz I 1
  rw [neg_mul] at h
  have h' := depDep7 hn h
  rw [sumEqMul_10, Int.cast_one, one_mul] at h'
  exact qDep2 hI h'
end gen
private theorem qMemDep_11 {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} {q : smDep5 p dep (ResGeo.PFC p) N} (x₀ : sm6 (IhCases ι V)) (l : List (sm6 (IhCases ι V)))
    (h0 : q ∈ smSm3 p dep N y x₀) (hl : ∀ w ∈ l, q ∈ smSm3 p dep N y w) : q ∈ smSm3 p dep N y (sm6.sm45 x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show q ∈ smSm3 p dep N y a ⊓ smSm3 p dep N y (sm6.sm45 x₀ l)
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..), ih fun w hw => hl w (List.mem_cons_of_mem _ hw)⟩
section pts
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ} {p : ℕ} [Fact p.Prime]
variable (p) in
def ptSm (i : Fin s) : Pt p ι (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ (m + 1) s)) :=
  fun l => subgroupSubfield (κ := κ) (φ := φ) (n := m + 1) p (.inr (.inr (.inr (.inl (i, l)))))
variable (p) in
def inlAux : Pt p ι (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ (m + 1) s)) :=
  fun l => subgroupSubfield (κ := κ) (φ := φ) (n := m + 1) p (.inl l)
theorem pointSubmod_3 (i : Fin s) : ptSm (ι := ι) (κ := κ) (φ := φ) (m := m) p i + totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i =
    inlAux (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p := by
  funext l
  simp only [Pi.add_apply, ptSm, inlAux, totalDegreeLeAeval]
  abel
theorem inlGt_2 (C : psIdl (ResGeo.PFC p) (fun _ : ι => m + 1)) :
    ev (ResGeo.PFC p) (fun _ : ι => m + 1) (inlAux (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p) C =
      supId (κ := κ) (φ := φ) (s := s) p (m + 1) C := by
  have : ev (ResGeo.PFC p) (fun _ : ι => m + 1) (inlAux (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p) =
      supId (κ := κ) (φ := φ) (s := s) p (m + 1) := by
    refine algHom_ext fun v => ?_
    rw [depEqCoeff, supId, rename_X]
    show (aevalId p (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (.inl v.1.1)).coeff v.1.2 = _
    simp only [aevalId, WittVector.coeff_mk]
    rw [dif_pos (show v.1.2 < subgroupAux_11 ι κ φ (m + 1) s (.inl v.1.1) from v.2)]
    rfl
  rw [this]
theorem pointSubmodGt (i : Fin s) (C : psIdl (ResGeo.PFC p) (fun _ : ι => m + 1)) :
    ev (ResGeo.PFC p) (fun _ : ι => m + 1) (ptSm (ι := ι) (κ := κ) (φ := φ) (m := m) p i) C =
      subfieldSubgroup (κ := κ) (φ := φ) p i C := by
  have : ev (ResGeo.PFC p) (fun _ : ι => m + 1) (ptSm (ι := ι) (κ := κ) (φ := φ) (m := m) p i) =
      subfieldSubgroup (κ := κ) (φ := φ) p i := by
    refine algHom_ext fun v => ?_
    rw [depEqCoeff, subfieldSubgroup, rename_X]
    show (aevalId p (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (.inr (.inr (.inr (.inl (i, v.1.1)))))).coeff v.1.2 = _
    simp only [aevalId, WittVector.coeff_mk]
    rw [dif_pos (show v.1.2 < subgroupAux_11 ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, v.1.1))))) from v.2)]
    rfl
  rw [this]
private theorem addBound_32 : ∀ t, subgroupAux_11 ι κ φ (m + 1) s t ≤ m + 1 := by
  intro t
  unfold subgroupAux_11
  split <;> omega
theorem univGt (T : Finset (sgA ι κ φ s)) (t : sgA ι κ φ s) (ht : subgroupAux_11 ι κ φ (m + 1) s t = m + 1) :
    WVD.AnalyticAtH (dep4 p (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (m + 1) T) (if t ∈ T then 1 else 0) m
      (subgroupSubfield (κ := κ) (φ := φ) (n := m + 1) p t) :=
  (depMem3 T t m).ofeqA (by rw [ht, Nat.sub_self, pow_zero])
theorem depAux_88 (T : Finset (sgA ι κ φ s)) (t : sgA ι κ φ s) (ht : subgroupAux_11 ι κ φ (m + 1) s t = m + 1) :
    WVD.AnalyticAtH (dep4 p (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (m + 1) T) 1 m
      (subgroupSubfield (κ := κ) (φ := φ) (n := m + 1) p t) :=
  (univGt T t ht).mono (WVD.monotoneMvP _) (by split_ifs <;> norm_num)
theorem depAux_42 (T : Finset (sgA ι κ φ s)) (i : Fin s) (l : ι) :
    WVD.AnalyticAtH (dep4 p (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (m + 1) T) 1 m
      (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i l) :=
  subEqAddNeg_2 (depAux_88 T _ rfl) (depAux_88 T _ rfl)
theorem depUniv (i : Fin s) (l : ι) :
    WVD.AnalyticAtH (dep4 p (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (m + 1) Finset.univ) 1 m
      (ptSm (ι := ι) (κ := κ) (φ := φ) (m := m) p i l) :=
  (univGt Finset.univ _ rfl).ofeqA (by simp)
theorem depPointSubmod {i i' : Fin s} (hi : i' < i) (l : ι) :
    WVD.AnalyticAtH (dep4 p (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (m + 1) (subgroupAux_10 κ i')) 0 m
      (ptSm (ι := ι) (κ := κ) (φ := φ) (m := m) p i l) := by
  have h : (.inr (.inr (.inr (.inl (i, l)))) : sgA ι κ φ s) ∉ subgroupAux_10 κ i' := by
    simp [subgroupAux_10, not_le.2 hi]
  exact (univGt (subgroupAux_10 κ i') _ rfl).ofeqA (by simp [h])
theorem inlMembership_3 (i : Fin s) (l : ι) : (.inl l : sgA ι κ φ s) ∈ subgroupAux_10 κ i := by
  simp [subgroupAux_10]
theorem inrMembership_4 (i : Fin s) (l : ι) : (.inr (.inr (.inr (.inl (i, l)))) : sgA ι κ φ s) ∈ subgroupAux_10 κ i := by
  simp [subgroupAux_10]
theorem depInl (i : Fin s) (y : sgA ι κ φ s → ℤ)
    (hy : ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) ≡ y (.inl l) [ZMOD (p : ℤ) ^ (m + 1)]) (l : ι) :
    WVD.AnalyticAtH (dep10 (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (m + 1) (subgroupAux_10 κ i) (wittVec2 p _ y)) (-1) m
      (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i l) := by
  have hm := depMem9 (dep := subgroupAux_11 ι κ φ (m + 1) s) (K := ResGeo.PFC p) (n := m + 1) (subgroupAux_10 κ i)
    (wittVec2 p (ResGeo.PFC p) y) (.inl l : sgA ι κ φ s) (show m < subgroupAux_11 ι κ φ (m + 1) s (.inl l) from Nat.lt_succ_self m)
  have hc := depMem9 (dep := subgroupAux_11 ι κ φ (m + 1) s) (K := ResGeo.PFC p) (n := m + 1) (subgroupAux_10 κ i)
    (wittVec2 p (ResGeo.PFC p) y) (.inr (.inr (.inr (.inl (i, l)))) : sgA ι κ φ s)
    (show m < subgroupAux_11 ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, l))))) from Nat.lt_succ_self m)
  rw [if_pos (inlMembership_3 i l)] at hm
  rw [if_pos (inrMembership_4 i l)] at hc
  have e1 : -(p : ℤ) ^ (m + 1 - subgroupAux_11 ι κ φ (m + 1) s (.inl l)) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  have e2 : -(p : ℤ) ^ (m + 1 - subgroupAux_11 ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, l)))))) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  rw [e1] at hm
  rw [e2] at hc
  rw [Pt.wittVecE4] at hm hc
  have hE : WVD.AnalyticAtH (dep10 (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (m + 1) (subgroupAux_10 κ i) (wittVec2 p _ y)) (-1) m
      (wittVec2 p (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ (m + 1) s)) y (.inl l) -
        wittVec2 p (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) := by
    intro j hj
    have h1 : WittVector.truncate (m + 1)
          (wittVec2 p (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) =
        WittVector.truncate (m + 1) (wittVec2 p (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ (m + 1) s)) (fun _ : sgA ι κ φ s => y (.inl l))
          (.inr (.inr (.inr (.inl (i, l)))))) :=
      wittVecE5 (hy l)
    have ht : WittVector.truncate (m + 1)
        (wittVec2 p (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ (m + 1) s)) y (.inl l) -
          wittVec2 p (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) = 0 := by
      rw [map_sub, h1, sub_eq_zero]
      rfl
    have h2 := congrArg (TruncatedWittVector.coeff ⟨j, Nat.lt_succ_of_le hj⟩) ht
    rw [WittVector.coeff_truncate] at h2
    rw [h2]
    simp
  have key : totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i l =
      ((aevalId p (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (.inl l) -
          wittVec2 p (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ (m + 1) s)) y (.inl l)) -
        (aevalId p (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (.inr (.inr (.inr (.inl (i, l))))) -
          wittVec2 p (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l))))))) +
      (wittVec2 p (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ (m + 1) s)) y (.inl l) -
        wittVec2 p (psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ φ (m + 1) s)) y (.inr (.inr (.inr (.inl (i, l)))))) := by
    simp only [totalDegreeLeAeval, subgroupSubfield]
    abel
  rw [key]
  exact (subEqAddNeg_2 hm hc).add hE
end pts
end RenameXSupportMonomSubsetTheory
open APF.PPM.WCP.SuppWt (qMemDep2 valNonneg21) in
theorem hcongSupEq : CardMvPolyCond_8 := by
  intro hcongAux_5 ι κ φ _ _ _ n s k _ _ _ hn _ _ z ρ u p _ N y' _ _ hcong i C A ElimCardValSubringCond DA _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have hZModEq_7 : supId (κ := κ) (φ := φ) (s := s) p (m + 1) C =
      ∑ J ∈ (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support,
        subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) *
          ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) := by
    rw [← RenameXSupportMonomSubsetTheory.inlGt_2 (κ := κ) (φ := φ) (m := m) (s := s) (p := p) C,
      ← RenameXSupportMonomSubsetTheory.pointSubmod_3 (ι := ι) (κ := κ) (φ := φ) (m := m) (p := p) i,
      eval10 _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [RenameXSupportMonomSubsetTheory.pointSubmodGt]
  have hdegAux : ∀ J : ProjH (fun _ : ι => m + 1),
      subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) *
        ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) ∈
        smDep p _ _ 1 ElimCardValSubringCond := by
    intro J
    have hB := RenameXSupportMonomSubsetTheory.depMembership_18 (RenameXSupportMonomSubsetTheory.addBound_32 (ι := ι) (κ := κ) (φ := φ) (s := s)) zero_le_one
      (RenameXSupportMonomSubsetTheory.depUniv (p := p) i) (depMem J hC)
    have hH := RenameXSupportMonomSubsetTheory.monomialMemDep_2 (RenameXSupportMonomSubsetTheory.addBound_32 (ι := ι) (κ := κ) (φ := φ) (s := s))
      (RenameXSupportMonomSubsetTheory.depAux_42 (p := p) Finset.univ i) J 1
    rw [RenameXSupportMonomSubsetTheory.pointSubmodGt, APF.PPM.WCP.SuppWt.univEqOne] at hB
    rw [APF.PPM.WCP.SuppWt.univEqOne] at hH
    exact qMemDep2 (fun _ => le_rfl) (by simp only [Int.cast_one, one_mul, sub_add_cancel, le_refl])
      (mulDep hB hH)
  have hoff : ∀ J : ProjH (fun _ : ι => m + 1), idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N → ∀ i' : Fin s, i' < i →
      subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) *
        ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) ∈
        smDep p _ _ (valLtOne2 (subgroupAux_10 κ i')) (2 * intermediateFieldAux_2 k s * N) := by
    intro J hJA i' hi'
    have hB := RenameXSupportMonomSubsetTheory.depMembership_18 (RenameXSupportMonomSubsetTheory.addBound_32 (ι := ι) (κ := κ) (φ := φ) (s := s)) le_rfl
      (RenameXSupportMonomSubsetTheory.depPointSubmod (p := p) hi') (depMem J hC)
    have hH := RenameXSupportMonomSubsetTheory.monomialMemDep_2 (RenameXSupportMonomSubsetTheory.addBound_32 (ι := ι) (κ := κ) (φ := φ) (s := s))
      (RenameXSupportMonomSubsetTheory.depAux_42 (p := p) (subgroupAux_10 κ i') i) J 1
    rw [RenameXSupportMonomSubsetTheory.pointSubmodGt] at hB
    exact qMemDep2 (fun _ => le_rfl) (by simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]; exact hJA)
      (mulDep hB hH)
  refine ⟨(isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support.filter (fun J => idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N),
    fun J hJA => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 hJA).2
    exact ⟨hJ', hdegAux J, hoff J hJ'⟩
  ·
    have hsplit : supId (κ := κ) (φ := φ) (s := s) p (m + 1) C * A -
        ∑ J ∈ (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support.filter
            (fun J => idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N),
          subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A =
        ∑ J ∈ (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support.filter
            (fun J => ¬ idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N),
          subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A := by
      rw [hZModEq_7, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
        (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support (fun J => idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N)]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    have hOT : ∑ J ∈ (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support.filter
            (fun J => ¬ idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N),
          subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A ∈
        smDep5 p (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) N :=
      Submodule.sum_mem _ fun J _ => depIffSupp4.2 fun a ha => (depIffSupp.1 (mulDep (hdegAux J) hA) a ha).trans_lt hN
    have hptAux : ∀ g : ι → Fin (trEnd ι (m + 1) s k + 1),
        ∑ J ∈ (isRelBind p (fun _ : ι => m + 1) (ResGeo.PFC p) C).support.filter
            (fun J => ¬ idlEqP p 1 J ≤ 2 * intermediateFieldAux_2 k s * N),
          subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) *
            ev (ResGeo.PFC p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A ∈
        smDep4 (subgroupAux_11 ι κ φ (m + 1) s) (ResGeo.PFC p) (wittVec2 p _ (y' (.inr (.inr (i, g))))) (valLtOne2 (subgroupAux_10 κ i))
          (2 * intermediateFieldAux_2 k s * N) := by
      intro g
      have hy : ∀ l, y' (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) ≡
          y' (.inr (.inr (i, g))) (.inl l) [ZMOD (p : ℤ) ^ (m + 1)] := by
        intro l
        have h1 := hcong (.inr (.inr (i, g))) (.inl l)
        have h2 := hcong (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l)))))
        have e : eisensteinSeriesUpperHalfPlane (s := s) (k := k) (m + 1) z ρ u (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) =
            eisensteinSeriesUpperHalfPlane (s := s) (k := k) (m + 1) z ρ u (.inr (.inr (i, g))) (.inl l) := by
          simp [eisensteinSeriesUpperHalfPlane]
        rw [e] at h2
        exact h2.trans h1.symm
      refine Submodule.sum_mem _ fun J hJA => ?_
      have hJ' : 2 * intermediateFieldAux_2 k s * N < idlEqP p 1 J := not_le.1 (Finset.mem_filter.1 hJA).2
      have hI := RenameXSupportMonomSubsetTheory.monomialMemDep (RenameXSupportMonomSubsetTheory.addBound_32 (ι := ι) (κ := κ) (φ := φ) (s := s))
        (RenameXSupportMonomSubsetTheory.depInl (p := p) i _ hy) hJ'
      have := mulDep5 (valNonneg21 _) hI (subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResGeo.PFC p) J C) * A)
      convert this using 1
      ring
    refine ⟨hOT, ?_⟩
    unfold sections
    refine RenameXSupportMonomSubsetTheory.qMemDep_11 _ _ (hptAux _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact hptAux g
end Arithmetic.ConstTuple
end
end
/- P.M31250 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 UFRep)
namespace ContainsSpecialLinearNumField
section TotalTop
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ} {x y : ℝ}
  {S S' S'' Z : Submodule K (psIdl K dep)}
theorem depBound_3 (h : x ≤ y) : smDep p dep K ω x ≤ smDep p dep K ω y :=
  fun _ hQ => depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
theorem depBound_13 : smDep p dep K ω x * smDep p dep K ω y ≤ smDep p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ h _ h' => mulDep h h'
theorem powLeDep (h : S ≤ smDep p dep K ω x) (b : ℕ) : S ^ b ≤ smDep p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using powDep (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans depBound_13
theorem powLeDep_2 (h : S ≤ smDep3 p dep K ω x) (b : ℕ) : S ^ b ≤ smDep3 p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using powDep5 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans (Submodule.mul_le.2 fun _ h _ h' => mulDep4 h h')
theorem iteratedPreimage (e f : ℕ) : (S * smDep p dep K ω x) ^ e * smDep p dep K ω y ^ f ≤ S ^ e * smDep p dep K ω (e * x + f * y) := by
  rw [mul_pow, mul_assoc]
  exact mul_le_mul' le_rfl ((mul_le_mul' (powLeDep le_rfl e) (powLeDep le_rfl f)).trans depBound_13)
theorem pSExpand {E b c : ℕ} (h : S ≤ smDep p dep K ω y) (h' : S' ≤ smDep p dep K ω y) (h'' : S'' ≤ smDep p dep K ω y)
    (z₁ : S ^ E * smDep p dep K ω (E * x + (b + c : ℕ) * (y + x)) ≤ Z)
    (z₂ : S' ^ b * smDep p dep K ω (b * x + (E + c : ℕ) * (y + x)) ≤ Z)
    (z₃ : S'' ^ c * smDep p dep K ω (c * x + (E + b : ℕ) * (y + x)) ≤ Z) :
    ((S ⊔ S' ⊔ S'') * smDep p dep K ω x) ^ (E + b + c) ≤ Z := by
  have w : ∀ {T : Submodule K (psIdl K dep)}, T ≤ smDep p dep K ω y → T * smDep p dep K ω x ≤ smDep p dep K ω (y + x) :=
    fun hT => (mul_le_mul' hT le_rfl).trans depBound_13
  rw [Submodule.sup_mul, Submodule.sup_mul]
  refine (powBoundAux_246 (sup_le (w h) (w h')) (w h'') _ _).trans (sup_le ?_ ((iteratedPreimage _ _).trans z₃))
  refine (mul_le_mul' (powBoundAux_246 (w h) (w h') _ _) le_rfl).trans ?_
  rw [Submodule.sup_mul, mul_assoc, mul_assoc, ← pow_add, ← pow_add]
  exact sup_le ((iteratedPreimage _ _).trans z₁) ((iteratedPreimage _ _).trans z₂)
end TotalTop
section CompletionCond
variable {ι κ φ : Type} {p : ℕ} [Fact p.Prime] {n k : ℕ}
  {r : Pt p κ (psIdl (ResGeo.PFC p) fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
  {U : ℕ → φ → psIdl (ResGeo.PFC p) fun _ : ι => n}
theorem nullEq (j : ℕ) : null p _ n k r τ γ U (j + 1) = null p _ n k r τ γ U j ⊔ submodSubfield_8 p n k r τ γ U j := rfl
theorem infLeLeftNullLe (j : ℕ) : submodSubfield_8 p n k r τ γ U j ≤ smDep p _ _ 1 k := inf_le_left.trans inf_le_left
theorem nullBound_3 (j : ℕ) : null p _ n k r τ γ U j ≤ smDep p _ _ 1 k := by
  induction j with
  | zero => exact bot_le
  | succ j ih => rw [nullEq]; exact sup_le ih (infLeLeftNullLe j)
theorem nullLeZ (m : ℕ → ℕ) {Z : Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : ι => n)} (i : ℕ) (y : ℝ)
    (h : ∀ j < i, submodSubfield_8 p n k r τ γ U j ^ m j *
      smDep p _ _ 1 ((1 + ∑ a ∈ Finset.range i, m a : ℕ) * (k : ℝ) + y) ≤ Z) :
    null p _ n k r τ γ U i ^ (1 + ∑ a ∈ Finset.range i, m a) * smDep p _ _ 1 y ≤ Z := by
  induction i generalizing y with
  | zero =>
    rw [Finset.sum_range_zero, add_zero, pow_one]
    exact (Submodule.bot_mul _).le.trans bot_le
  | succ i ih =>
    rw [Finset.sum_range_succ, ← add_assoc] at h ⊢
    rw [nullEq]
    refine (mul_le_mul' (powBoundAux_246 (nullBound_3 i) (infLeLeftNullLe i) _ _) le_rfl).trans ?_
    rw [Submodule.sup_mul, mul_assoc, mul_assoc]
    refine sup_le ?_ ?_
    · refine (mul_le_mul' le_rfl ((mul_le_mul' (powLeDep le_rfl _) le_rfl).trans depBound_13)).trans (ih _ fun j hj => ?_)
      refine le_trans (mul_le_mul' le_rfl (depBound_3 (le_of_eq ?_))) (h j (by omega))
      push_cast
      ring
    · refine le_trans (mul_le_mul' le_rfl (((mul_le_mul' (powLeDep le_rfl _) le_rfl).trans depBound_13).trans
        (depBound_3 ?_))) (h i (by omega))
      have : (0 : ℝ) ≤ m i * k := by positivity
      push_cast
      linarith
end CompletionCond
section DyadSample
variable {L V : Type} [Fintype L] [DecidableEq L] (p : ℕ) [Fact p.Prime] (dep : L → ℕ) (N : ℝ) (y : V → L → ℤ)
def VecPow (w : sm6 (IhCases L V)) : Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) dep) :=
  (smSm3 p dep N y w).map (smDep5 p dep (ResGeo.PFC p) N).subtype
variable {p dep N y}
theorem submodSubfieldIffDep {w : sm6 (IhCases L V)} {Q : psIdl (ResGeo.PFC p) dep} : Q ∈ VecPow p dep N y w ↔
    ∃ h : Q ∈ smDep5 p dep (ResGeo.PFC p) N, (⟨Q, h⟩ : smDep5 p dep (ResGeo.PFC p) N) ∈ smSm3 p dep N y w :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩
theorem submodSubfieldEq_2 (w w' : sm6 (IhCases L V)) : VecPow p dep N y (w ⊓ w') = VecPow p dep N y w ⊔ VecPow p dep N y w' :=
  Submodule.map_sup _ _ _
theorem qMemSubmodSubfield_2 {w : sm6 (IhCases L V)} {l : List (sm6 (IhCases L V))} {Q : psIdl (ResGeo.PFC p) dep}
    (h : Q ∈ VecPow p dep N y w) (hl : ∀ x ∈ l, Q ∈ VecPow p dep N y x) : Q ∈ VecPow p dep N y (.sm45 w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := submodSubfieldIffDep.1 (hl x List.mem_cons_self)
    obtain ⟨h0, h3⟩ := submodSubfieldIffDep.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact submodSubfieldIffDep.2 ⟨h1, h2, h3⟩
end DyadSample
section depAux_151
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]
theorem supEq_3 {Q : psIdl (ResGeo.PFC p) fun _ : ι => n} {x : ℝ} :
    supId (κ := κ) (φ := φ) (s := s) p n Q ∈ smDep p (subgroupAux_11 ι κ φ n s) _ 1 x ↔ Q ∈ smDep p _ _ 1 x := by
  classical
  have h : ∀ l : ι, (fun _ : ι => n) l = subgroupAux_11 ι κ φ n s (Sum.inl l) := fun _ => rfl
  refine ⟨fun hQ => depIffSupp.2 fun a ha => ?_, fun hQ => SigDep.renameSmDep h (ω := 1) hQ⟩
  have inj : Function.Injective (elimInrSubgroup (ι := ι) (κ := κ) (φ := φ) (s := s) n) := fun v w e => by
    have e' := congrArg Subtype.val e
    have e1 : (Sum.inl v.1.1 : sgA ι κ φ s) = Sum.inl w.1.1 := congrArg Prod.fst e'
    have e2 : (elimInrSubgroup (κ := κ) (φ := φ) (s := s) n v).1.2 = (elimInrSubgroup (κ := κ) (φ := φ) (s := s) n w).1.2 :=
      congrArg Prod.snd e'
    exact Subtype.ext (Prod.ext (Sum.inl.inj e1) e2)
  have := depIffSupp.1 hQ (Finsupp.mapDomain (elimInrSubgroup n) a) (by
    rw [supId, support_rename_of_injective inj]
    exact Finset.mem_image_of_mem _ ha)
  exact (SigDep.finsupp5 h 1 a).symm.trans_le this
theorem memFilterMemUnivLe {i j : Fin s} (h : j ≤ i) (l : sgA ι κ φ s) : valLtOne2 (subgroupAux_10 κ j) l ≤ valLtOne2 (subgroupAux_10 κ i) l := by
  have sub : l ∈ subgroupAux_10 (ι := ι) (φ := φ) κ j → l ∈ subgroupAux_10 (ι := ι) (φ := φ) κ i := by
    simp only [subgroupAux_10, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases l with l | l | l | ⟨a, l⟩ | l
    exacts [id, id, id, fun h' => h'.trans h, id]
  unfold valLtOne2
  split_ifs with h1 h2
  exacts [le_rfl, absurd (sub h1) h2, zero_le_one, le_rfl]
theorem submodSubfieldBound_2 {N : ℝ} {y : elim6 ι s (trEnd ι n s k) → sgA ι κ φ s → ℤ} (x : CardZModCond ι φ s k) (j : Fin s) {i : ℕ}
    (h : (j : ℕ) < i) : VecPow p (subgroupAux_11 ι κ φ n s) N y (sgElim κ n x j) ≤ VecPow p (subgroupAux_11 ι κ φ n s) N y (subgroupElim_3 κ n x i) := by
  induction i, h using Nat.le_induction with
  | base =>
    rw [subgroupElim_3, dif_pos j.2, submodSubfieldEq_2]
    exact le_sup_right
  | succ i _ ih =>
    rw [subgroupElim_3]
    split_ifs
    · rw [submodSubfieldEq_2]
      exact le_sup_of_le_left ih
    · exact ih
end depAux_151
end ContainsSpecialLinearNumField
end Arithmetic.ConstTuple
end
end
/- P.M51124 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF MvPolynomial
def CardMvPolyCond_3 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (AevalEqSubmodSystem : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ), 0 < J → ConstTuple.EvalPairwise s k AevalEqSubmodSystem J z ρ u g τ γ → M ≠ 0 → intHt M ≤ k * J →
  (∀ l, 0 ≤ inlSubgroup (s := s) n k τ u l ∧ inlSubgroup (s := s) n k τ u l ≤ 1 / 4) ∧
  (∀ j < s, (∀ f, g j f ≤ trEqMul k ∧ 0 < eval z (u j f) ∧ eval z (u j f) ∣ M' s z u M ∧
      intHt (eval z (u j f)) ≤ (mvPolySupport_2 k * J) / 4) ∧
    Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧ 0 ≤ inrAevalIff_2 k γ j ∧
    inrAevalIff_2 k γ j + 1 / (trEqMul k : ℝ) ≤ ∑ f, g j f * (intHt (eval z (u j f)) / (mvPolySupport_2 k * J))) ∧
  M' s z u M ≠ 0 ∧ intHt (M' s z u M) ≤ (trEqMul k : ℝ) * (mvPolySupport_2 k * J)
def CardMvPolyCond_17 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (AevalEqSubmodSystem Q' : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (q : ℕ), ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) ≤ J → Q' + 1 ≤ AevalEqSubmodSystem →
    ConstTuple.EvalPairwise s k AevalEqSubmodSystem J z ρ u g τ γ → q.Prime → (q : ℝ) ≤ 2 * (mvPolySupport_2 k * J) ^ 10 →
  ∀ l : ArithCarrier ι φ s, e' n k q J τ z u l * Real.log q ≤ inlSubgroup n k τ u l * (mvPolySupport_2 k * J) ∧
    Q' * (intHt (y' n k q J z u l) - e' n k q J τ z u l * Real.log q) ≤ mvPolySupport_2 k * J
def CardMvPolyCond_16 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (AevalEqSubmodSystem Q' : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (q : ℕ), ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) ≤ J → Q' + 1 ≤ AevalEqSubmodSystem →
    ConstTuple.EvalPairwise s k AevalEqSubmodSystem J z ρ u g τ γ → q.Prime → (q : ℝ) ≤ 2 * (mvPolySupport_2 k * J) ^ 10 →
  (∀ i : ArithCarrier_3 κ φ s, CharZeroH (trEqMul k) Q' (mvPolySupport_2 k * J) (mvPolyAux_53 n k τ ρ u i) ∧
    aeval (fun l => (y' n k q J z u l : ℚ) / (q : ℚ) ^ e' n k q J τ z u l) (mvPolyAux_53 n k τ ρ u i) = 0) ∧
  ∀ j < s, ∀ f, y' n k q J z u (inrAevalIff s j f) = eval z (u j f)
def CardMvPolyCond_4 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (AevalEqSubmodSystem : ℕ) (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (q : ℕ), 0 < J → ConstTuple.EvalPairwise s k AevalEqSubmodSystem J z ρ u g τ γ →
    ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ q →
    (∀ z', ZMODH q ((p : ℤ) ^ n) (y' n k q J z u) (e' n k q J τ z u) z' →
      ConstTuple.NullSF n s (trEqMul k) p z' (mvPolyAux_53 n k τ ρ u) (fun j f => X (inrAevalIff s j f)) g (inlSubgroup n k τ u) (inrAevalIff_2 k γ)) →
    ConstTuple.NullSF n s k p z ρ u g τ γ
end Arithmetic.E.ConstStmt
end
end
/- P.M93411 -/
section
namespace Arithmetic.E.PosMatSubD
open NumberField IsDedekindDomain
def heightOneSpectrum_33 (a c : ℕ) : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  {v | v.valuation ℚ ((a : ℚ) / c) ≠ 1 ∨ v.valuation ℚ ((a : ℚ) / c - 1) ≠ 1}
theorem idealMemPrimeFactors (hV : HeightOneSpectrumIdealCond) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (habc : a + b = c)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hvAux : v ∈ heightOneSpectrum_33 a c) :
    Ideal.absNorm v.asIdeal ∈ (a * b * c).primeFactors := by
  obtain ⟨hp, hvalAux⟩ := hV v
  have hc : 0 < c := by omega
  have key : ∀ n : ℕ, 0 < n → v.valuation ℚ (((n : ℤ) : ℚ)) ≠ 1 → Ideal.absNorm v.asIdeal ∣ n := by
    intro n hn h
    have h' := (hvalAux (n : ℤ) (by exact_mod_cast hn.ne')).1 h
    exact_mod_cast h'
  have e1 : ((a : ℚ) / c) = ((a : ℤ) : ℚ) / ((c : ℤ) : ℚ) := by
    rw [Int.cast_natCast, Int.cast_natCast]
  have e2 : ((a : ℚ) / c - 1) = -(((b : ℤ) : ℚ) / ((c : ℤ) : ℚ)) := by
    have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
    have hcab : (c : ℚ) = a + b := by exact_mod_cast habc.symm
    rw [Int.cast_natCast, Int.cast_natCast, div_sub_one hc', hcab]
    ring
  have hdvd : Ideal.absNorm v.asIdeal ∣ a ∨ Ideal.absNorm v.asIdeal ∣ b ∨ Ideal.absNorm v.asIdeal ∣ c := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    have va : v.valuation ℚ (((a : ℤ) : ℚ)) = 1 := by
      by_contra h
      exact h1 (key a ha h)
    have vb : v.valuation ℚ (((b : ℤ) : ℚ)) = 1 := by
      by_contra h
      exact h2 (key b hb h)
    have comapIffVal_3 : v.valuation ℚ (((c : ℤ) : ℚ)) = 1 := by
      by_contra h
      exact h3 (key c hc h)
    rcases hvAux with hvAux | hvAux
    · apply hvAux
      rw [e1, map_div₀, va, comapIffVal_3, div_one]
    · apply hvAux
      rw [e2, Valuation.map_neg, map_div₀, vb, comapIffVal_3, div_one]
  rw [Nat.mem_primeFactors]
  refine ⟨hp, ?_, by positivity⟩
  rcases hdvd with h | h | h
  · exact (h.mul_right b).mul_right c
  · exact (h.mul_left a).mul_right c
  · exact h.mul_left (a * b)
theorem unfoldAbcStatement : ArithCond_185 := by
  intro hV hN a b c ha hb absNormAux_10 habc
  unfold AbcStatement.logarithmicRadical
  rw [Module.finrank_self, Nat.cast_one, div_one]
  change ∑ᶠ v ∈ heightOneSpectrum_33 a c, Real.log ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ≤ _
  have hsub : (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) '' heightOneSpectrum_33 a c ⊆
      (((a * b * c).primeFactors : Finset ℕ) : Set ℕ) := by
    rintro _ ⟨v, hvAux, rfl⟩
    exact idealMemPrimeFactors hV ha hb habc v hvAux
  have hinj : Set.InjOn (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) (heightOneSpectrum_33 a c) :=
    hN.injOn
  have hfin : ((fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) '' heightOneSpectrum_33 a c).Finite :=
    (Finset.finite_toSet _).subset hsub
  calc ∑ᶠ v ∈ heightOneSpectrum_33 a c, Real.log ((Ideal.absNorm v.asIdeal : ℕ) : ℝ)
      = ∑ᶠ p ∈ (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) '' heightOneSpectrum_33 a c,
          Real.log (p : ℝ) :=
        (finsum_mem_image (f := fun p : ℕ => Real.log (p : ℝ)) hinj).symm
    _ = ∑ p ∈ hfin.toFinset, Real.log (p : ℝ) := finsum_mem_eq_finite_toFinset_sum _ hfin
    _ ≤ ∑ p ∈ (a * b * c).primeFactors, Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (hfin.toFinset_subset.mpr hsub)
          (fun p _ _ => Real.log_natCast_nonneg p)
    _ = Real.log (AbcStatement.naturalRadical (a * b * c) : ℝ) := by
        rw [AbcStatement.naturalRadical, Nat.cast_prod, Real.log_prod]
        intro p hp
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
end Arithmetic.E.PosMatSubD
end
