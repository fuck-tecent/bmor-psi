import Mathlib

open MeasureTheory
open scoped ENNReal

namespace ArakDeg

noncomputable section

/-- a linear endomorphism of `ℂ × ℂ` evaluated through its values on the two basis vectors -/
theorem cov_apply_decomp {G : Type} [AddCommGroup G] [Module ℂ G] (L : (ℂ × ℂ) →ₗ[ℂ] G)
    (v : ℂ × ℂ) : L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
  have hv : v = v.1 • ((1 : ℂ), (0 : ℂ)) + v.2 • ((0 : ℂ), (1 : ℂ)) := by
    ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]

theorem cov_exists_equiv (L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) (hL : Function.Injective L) :
    ∃ e : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ), (e : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) = L :=
  ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hL).toContinuousLinearEquiv, by ext <;> rfl⟩

/-- the derivative of `q ↦ (q.1, F q)` is injective when `F_y ≠ 0` -/
theorem cov_shear_inj (D : (ℂ × ℂ) →L[ℂ] ℂ) (hb : D (0, 1) ≠ 0) :
    Function.Injective ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod D) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', Prod.mk_eq_zero] at hv
  obtain ⟨h1, h2⟩ := hv
  have h3 := cov_apply_decomp D.toLinearMap v
  simp only [ContinuousLinearMap.coe_coe, h1, smul_eq_mul, zero_mul, zero_add] at h3
  rw [h2] at h3
  have h4 : v.2 = 0 := by
    rcases mul_eq_zero.1 h3.symm with h | h
    · exact h
    · exact absurd h hb
  exact Prod.ext h1 h4

/-- the strict derivative of `q ↦ (q.1, F q)` -/
theorem cov_shear_hasStrict (F : ℂ × ℂ → ℂ) (hF : ContDiff ℂ 1 F) (q : ℂ × ℂ) :
    HasStrictFDerivAt (fun q : ℂ × ℂ => (q.1, F q))
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod (fderiv ℂ F q)) q :=
  hasStrictFDerivAt_fst.prodMk
    (hF.contDiffAt.hasStrictFDerivAt (hF.differentiable one_ne_zero q).hasFDerivAt one_ne_zero)

theorem cov_psi_exists (F : ℂ × ℂ → ℂ) (hF : ContDiff ℂ 1 F) (p : ℂ × ℂ)
    (hb : fderiv ℂ F p (0, 1) ≠ 0) :
    ∃ Ψ : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ),
      (⇑Ψ = fun q : ℂ × ℂ => (q.1, F q)) ∧ p ∈ Ψ.source := by
  obtain ⟨e, he⟩ := cov_exists_equiv _ (cov_shear_inj (fderiv ℂ F p) hb)
  have hd : HasStrictFDerivAt (fun q : ℂ × ℂ => (q.1, F q)) (e : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) p := by
    rw [he]; exact cov_shear_hasStrict F hF p
  exact ⟨hd.toOpenPartialHomeomorph _, rfl, hd.mem_toOpenPartialHomeomorph_source⟩

theorem cov_psi_right {F : ℂ × ℂ → ℂ} {Ψ : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ)}
    (hΨ : ⇑Ψ = fun q : ℂ × ℂ => (q.1, F q)) {x : ℂ} (hx : ((x, 0) : ℂ × ℂ) ∈ Ψ.target) :
    (Ψ.symm (x, 0)).1 = x ∧ F (Ψ.symm (x, 0)) = 0 := by
  have h := Ψ.right_inv hx
  rw [hΨ] at h
  exact Prod.mk_inj.1 h

theorem cov_psi_left {F : ℂ × ℂ → ℂ} {Ψ : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ)}
    (hΨ : ⇑Ψ = fun q : ℂ × ℂ => (q.1, F q)) {q : ℂ × ℂ} (hq : q ∈ Ψ.source) (h0 : F q = 0) :
    ((q.1, 0) : ℂ × ℂ) ∈ Ψ.target ∧ Ψ.symm (q.1, 0) = q := by
  have h1 : Ψ q = (q.1, 0) := by rw [hΨ]; show (q.1, F q) = (q.1, 0); rw [h0]
  refine ⟨h1 ▸ Ψ.map_source hq, ?_⟩
  rw [← h1]; exact Ψ.left_inv hq

/-- implicit function theorem, holomorphic branch through a smooth point of `F = 0` -/
theorem local_branch (F : ℂ × ℂ → ℂ) (hF : ContDiff ℂ 1 F) (x₀ y₀ : ℂ) (h0 : F (x₀, y₀) = 0)
    (hy : fderiv ℂ F (x₀, y₀) (0, 1) ≠ 0) :
    ∃ U : Set ℂ, IsOpen U ∧ x₀ ∈ U ∧ ∃ g : ℂ → ℂ, g x₀ = y₀ ∧ ContinuousOn g U ∧
      ∀ x ∈ U, F (x, g x) = 0 := by
  obtain ⟨Ψ, hΨ, hp⟩ := cov_psi_exists F hF (x₀, y₀) hy
  have hι : Continuous fun x : ℂ => ((x, 0) : ℂ × ℂ) := continuous_id.prodMk continuous_const
  obtain ⟨ht, hl⟩ := cov_psi_left hΨ hp h0
  refine ⟨{x | ((x, 0) : ℂ × ℂ) ∈ Ψ.target}, Ψ.open_target.preimage hι, ht,
    fun x => (Ψ.symm (x, 0)).2, by simp only [hl], ?_, ?_⟩
  · exact continuous_snd.comp_continuousOn
      (Ψ.continuousOn_symm.comp hι.continuousOn fun x hx => hx)
  · intro x hx
    obtain ⟨h1, h2⟩ := cov_psi_right hΨ hx
    have : ((x, (Ψ.symm (x, 0)).2) : ℂ × ℂ) = Ψ.symm (x, 0) := Prod.ext h1.symm rfl
    rw [this]; exact h2

/-! ### pieces of the curve which are graphs over the `x` coordinate -/

/-- the `x`-projection of a piece `T` -/
def covA (Ψ : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ)) (T : Set (ℂ × ℂ)) : Set ℂ :=
  {x | ((x, 0) : ℂ × ℂ) ∈ Ψ.target ∧ Ψ.symm (x, 0) ∈ T}

theorem cov_memT {F : ℂ × ℂ → ℂ} {Ψ : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ)}
    (hΨ : ⇑Ψ = fun q : ℂ × ℂ => (q.1, F q)) {T : Set (ℂ × ℂ)}
    (hT : ∀ q ∈ T, q ∈ Ψ.source ∧ F q = 0) (q : ℂ × ℂ) :
    q ∈ T ↔ q.1 ∈ covA Ψ T ∧ Ψ.symm (q.1, 0) = q := by
  constructor
  · intro hq
    obtain ⟨h1, h2⟩ := cov_psi_left hΨ (hT q hq).1 (hT q hq).2
    exact ⟨⟨h1, by rw [h2]; exact hq⟩, h2⟩
  · rintro ⟨⟨_, h⟩, e⟩
    rwa [e] at h

theorem cov_fiber_tsum {F : ℂ × ℂ → ℂ} {Ψ : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ)}
    (hΨ : ⇑Ψ = fun q : ℂ × ℂ => (q.1, F q)) {T : Set (ℂ × ℂ)}
    (hT : ∀ q ∈ T, q ∈ Ψ.source ∧ F q = 0) (f : ℂ × ℂ → ℝ≥0∞) (x : ℂ) :
    ∑' y : {y : ℂ // (x, y) ∈ T}, f (x, y) =
      (covA Ψ T).indicator (fun x => f (Ψ.symm (x, 0))) x := by
  show ∑' y : ({y : ℂ | (x, y) ∈ T} : Set ℂ), f (x, y) = _
  by_cases hx : x ∈ covA Ψ T
  · have h1 := (cov_psi_right hΨ hx.1).1
    have hset : {y : ℂ | (x, y) ∈ T} = {(Ψ.symm (x, 0)).2} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, cov_memT hΨ hT]
      constructor
      · rintro ⟨_, e⟩; rw [e]
      · intro e
        refine ⟨hx, Prod.ext h1 e.symm⟩
    rw [hset, tsum_singleton ((Ψ.symm (x, 0)).2) (fun y => f (x, y)), Set.indicator_of_mem hx]
    congr 1
    exact Prod.ext h1.symm rfl
  · have hset : {y : ℂ | (x, y) ∈ T} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, cov_memT hΨ hT]
      rintro ⟨h, _⟩; exact hx h
    rw [hset, Set.indicator_of_notMem hx]
    simp

theorem cov_measurable_piece {Ψ : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ)}
    {T : Set (ℂ × ℂ)} (hTm : MeasurableSet T) (f : ℂ × ℂ → ℝ≥0∞) (hf : Measurable f) :
    MeasurableSet (covA Ψ T) ∧
      Measurable ((covA Ψ T).indicator (fun x => f (Ψ.symm (x, 0)))) := by
  classical
  have hι : Continuous fun x : ℂ => ((x, 0) : ℂ × ℂ) := continuous_id.prodMk continuous_const
  set O : Set ℂ := {x | ((x, 0) : ℂ × ℂ) ∈ Ψ.target}
  have hO : IsOpen O := Ψ.open_target.preimage hι
  have hk : ContinuousOn (fun x : ℂ => Ψ.symm (x, 0)) O :=
    Ψ.continuousOn_symm.comp hι.continuousOn fun x hx => hx
  have hpw : Measurable (O.piecewise (fun x : ℂ => Ψ.symm (x, 0)) fun _ => (0 : ℂ × ℂ)) :=
    hk.measurable_piecewise continuousOn_const hO.measurableSet
  have hA : covA Ψ T = O ∩ (O.piecewise (fun x : ℂ => Ψ.symm (x, 0)) fun _ => 0) ⁻¹' T := by
    ext x
    simp only [covA, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [Set.piecewise_eq_of_mem O _ _ (show x ∈ O from h1)]⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [Set.piecewise_eq_of_mem O _ _ (show x ∈ O from h1)] at h2⟩
  have hAm : MeasurableSet (covA Ψ T) := by
    rw [hA]; exact hO.measurableSet.inter (hpw hTm)
  refine ⟨hAm, ?_⟩
  have heq : (covA Ψ T).indicator (fun x => f (Ψ.symm (x, 0))) =
      (covA Ψ T).indicator (f ∘ O.piecewise (fun x : ℂ => Ψ.symm (x, 0)) fun _ => 0) := by
    funext x
    by_cases hx : x ∈ covA Ψ T
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Function.comp_apply,
        Set.piecewise_eq_of_mem O _ _ (show x ∈ O from hx.1)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  rw [heq]
  exact (hf.comp hpw).indicator hAm

/-- countable decomposition of `S` into disjoint measurable pieces, each a graph over `x`,
subordinate to given open neighbourhoods `N p` -/
theorem cov_cover (F : ℂ × ℂ → ℂ) (hF : ContDiff ℂ 1 F) (S : Set (ℂ × ℂ)) (hS : MeasurableSet S)
    (hFy : ∀ p ∈ S, fderiv ℂ F p (0, 1) ≠ 0) (hne : S.Nonempty)
    (N : ℂ × ℂ → Set (ℂ × ℂ)) (hN : ∀ p ∈ S, IsOpen (N p) ∧ p ∈ N p) :
    ∃ (Ψ : ℕ → OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ)) (c : ℕ → ℂ × ℂ) (T : ℕ → Set (ℂ × ℂ)),
      (∀ n, ⇑(Ψ n) = fun q : ℂ × ℂ => (q.1, F q)) ∧
      (∀ n, T n ⊆ S ∩ ((Ψ n).source ∩ N (c n))) ∧ (∀ n, MeasurableSet (T n)) ∧
      Pairwise (Function.onFun Disjoint T) ∧ (⋃ n, T n) = S ∧ (∀ n, c n ∈ S) := by
  have key : ∀ p : S, ∃ Ψ : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ),
      (⇑Ψ = fun q : ℂ × ℂ => (q.1, F q)) ∧ (p : ℂ × ℂ) ∈ Ψ.source :=
    fun p => cov_psi_exists F hF p (hFy p p.2)
  choose Ψ hΨ hpΨ using key
  set V : S → Set (ℂ × ℂ) := fun p => (Ψ p).source ∩ N p
  have hVo : ∀ p, IsOpen (V p) := fun p => (Ψ p).open_source.inter (hN p p.2).1
  obtain ⟨C, hCc, hCU⟩ := TopologicalSpace.isOpen_iUnion_countable V hVo
  have hSV : S ⊆ ⋃ i ∈ C, V i := by
    intro p hp
    rw [hCU]
    exact Set.mem_iUnion.2 ⟨⟨p, hp⟩, hpΨ ⟨p, hp⟩, (hN p hp).2⟩
  have hCne : C.Nonempty := by
    obtain ⟨p, hp⟩ := hne
    obtain ⟨i, hi, -⟩ := Set.mem_iUnion₂.1 (hSV hp)
    exact ⟨i, hi⟩
  obtain ⟨f, hf⟩ := hCc.exists_eq_range hCne
  refine ⟨fun n => Ψ (f n), fun n => f n, disjointed fun n => S ∩ V (f n), fun n => hΨ (f n),
    fun n => disjointed_subset _ n,
    MeasurableSet.disjointed fun n => hS.inter (hVo (f n)).measurableSet,
    disjoint_disjointed _, ?_, fun n => (f n).2⟩
  rw [iUnion_disjointed]
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset fun n => Set.inter_subset_left
  · intro p hp
    obtain ⟨i, hi, hpi⟩ := Set.mem_iUnion₂.1 (hSV hp)
    rw [hf] at hi
    obtain ⟨n, rfl⟩ := hi
    exact Set.mem_iUnion.2 ⟨n, hp, hpi⟩

theorem cov_fiber_sum {F : ℂ × ℂ → ℂ} {S : Set (ℂ × ℂ)}
    {Ψ : ℕ → OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ)} {T : ℕ → Set (ℂ × ℂ)}
    (hΨ : ∀ n, ⇑(Ψ n) = fun q : ℂ × ℂ => (q.1, F q))
    (hT : ∀ n, ∀ q ∈ T n, q ∈ (Ψ n).source ∧ F q = 0)
    (hdis : Pairwise (Function.onFun Disjoint T)) (hU : (⋃ n, T n) = S)
    (f : ℂ × ℂ → ℝ≥0∞) (x : ℂ) :
    ∑' y : {y : ℂ // (x, y) ∈ S}, f (x, y) =
      ∑' n, (covA (Ψ n) (T n)).indicator (fun x => f ((Ψ n).symm (x, 0))) x := by
  have hset : {y : ℂ | (x, y) ∈ S} = ⋃ n, {y : ℂ | (x, y) ∈ T n} := by
    ext y; rw [← hU]; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  have hd : Set.univ.PairwiseDisjoint fun n => {y : ℂ | (x, y) ∈ T n} :=
    fun i _ j _ hij => Set.disjoint_left.2 fun y h1 h2 => Set.disjoint_left.1 (hdis hij) h1 h2
  show ∑' y : ({y : ℂ | (x, y) ∈ S} : Set ℂ), f (x, y) = _
  rw [hset, tsum_iUnion (f := fun y => f (x, y)) hd]
  congr 1
  funext n
  exact cov_fiber_tsum (hΨ n) (hT n) f x

theorem fiber_measurable (F : ℂ × ℂ → ℂ) (hF : ContDiff ℂ 1 F) (S : Set (ℂ × ℂ)) (hS : MeasurableSet S)
    (hS0 : ∀ p ∈ S, F p = 0) (hFy : ∀ p ∈ S, fderiv ℂ F p (0, 1) ≠ 0)
    (ψ : ℂ × ℂ → ℝ≥0∞) (hψ : Measurable ψ) :
    Measurable (fun x : ℂ => ∑' y : {y : ℂ // (x, y) ∈ S}, ψ (x, y)) := by
  rcases S.eq_empty_or_nonempty with he | hne
  · have h0 : (fun x : ℂ => ∑' y : {y : ℂ // (x, y) ∈ S}, ψ (x, y)) = fun _ => 0 := by
      funext x
      rw [tsum_eq_zero_iff]
      rintro ⟨y, hy⟩
      rw [he] at hy; exact absurd hy (Set.notMem_empty _)
    rw [h0]; exact measurable_const
  obtain ⟨Ψ, c, T, hΨ, hTS, hTm, hdis, hU, -⟩ :=
    cov_cover F hF S hS hFy hne (fun _ => Set.univ) fun _ _ => ⟨isOpen_univ, Set.mem_univ _⟩
  have hT : ∀ n, ∀ q ∈ T n, q ∈ (Ψ n).source ∧ F q = 0 :=
    fun n q hq => ⟨(hTS n hq).2.1, hS0 q (hTS n hq).1⟩
  have h := funext (cov_fiber_sum hΨ hT hdis hU ψ)
  rw [h]
  exact Measurable.tsum fun n => (cov_measurable_piece (hTm n) ψ hψ).2


/-! ### change of variables from `x` to `R` -/

theorem cov_det (d : ℂ) :
    (((1 : ℂ →L[ℂ] ℂ).smulRight d).restrictScalars ℝ : ℂ →L[ℝ] ℂ).det = Complex.normSq d := by
  rw [← Algebra.norm_complex_apply, Algebra.norm_apply]
  change LinearMap.det _ = _
  congr 1
  apply LinearMap.ext
  intro z
  simp [mul_comm]

theorem cov_theta_exists (F R J : ℂ × ℂ → ℂ) (W : Set (ℂ × ℂ)) (hW : IsOpen W) (hF : ContDiff ℂ 1 F)
    (hR : ContDiffOn ℂ 1 R W) (S : Set (ℂ × ℂ)) (hSW : S ⊆ W)
    (hFy : ∀ p ∈ S, fderiv ℂ F p (0, 1) ≠ 0)
    (hJ : ∀ p ∈ S, J p * (fderiv ℂ R p (1, 0) -
      fderiv ℂ R p (0, 1) * fderiv ℂ F p (1, 0) / fderiv ℂ F p (0, 1)) = 1)
    (p : ℂ × ℂ) (hp : p ∈ S) :
    ∃ Θ : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ),
      (⇑Θ = fun q : ℂ × ℂ => (R q, F q)) ∧ p ∈ Θ.source := by
  have hRp : ContDiffAt ℂ 1 R p := hR.contDiffAt (hW.mem_nhds (hSW hp))
  have hd : HasStrictFDerivAt (fun q : ℂ × ℂ => (R q, F q))
      ((fderiv ℂ R p).prod (fderiv ℂ F p)) p :=
    (hRp.hasStrictFDerivAt (hRp.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero).prodMk
      (hF.contDiffAt.hasStrictFDerivAt (hF.differentiable one_ne_zero p).hasFDerivAt one_ne_zero)
  have hinj : Function.Injective ((fderiv ℂ R p).prod (fderiv ℂ F p)) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    simp only [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hv
    obtain ⟨e1, e2⟩ := hv
    have d1 := cov_apply_decomp (fderiv ℂ R p).toLinearMap v
    have d2 := cov_apply_decomp (fderiv ℂ F p).toLinearMap v
    simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at d1 d2
    rw [e1] at d1
    rw [e2] at d2
    have hb := hFy p hp
    have hDz : fderiv ℂ R p (1, 0) -
        fderiv ℂ R p (0, 1) * fderiv ℂ F p (1, 0) / fderiv ℂ F p (0, 1) ≠ 0 := by
      intro h0
      have := hJ p hp
      rw [h0, mul_zero] at this
      exact zero_ne_one this
    have key : v.1 * (fderiv ℂ R p (1, 0) -
        fderiv ℂ R p (0, 1) * fderiv ℂ F p (1, 0) / fderiv ℂ F p (0, 1)) =
        (v.1 * fderiv ℂ R p (1, 0) + v.2 * fderiv ℂ R p (0, 1)) -
          fderiv ℂ R p (0, 1) / fderiv ℂ F p (0, 1) *
            (v.1 * fderiv ℂ F p (1, 0) + v.2 * fderiv ℂ F p (0, 1)) := by
      field_simp
      ring
    rw [← d1, ← d2, mul_zero, sub_zero] at key
    have h1 : v.1 = 0 := (mul_eq_zero.1 key).resolve_right hDz
    rw [h1, zero_mul, zero_add] at d2
    have h2 : v.2 = 0 := (mul_eq_zero.1 d2.symm).resolve_right hb
    exact Prod.ext h1 h2
  obtain ⟨e, he⟩ := cov_exists_equiv _ hinj
  rw [← he] at hd
  exact ⟨hd.toOpenPartialHomeomorph _, rfl, hd.mem_toOpenPartialHomeomorph_source⟩

theorem cov_hderiv (F R : ℂ × ℂ → ℂ) (W : Set (ℂ × ℂ)) (hW : IsOpen W) (hF : ContDiff ℂ 1 F)
    (hR : ContDiffOn ℂ 1 R W) {Ψ : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ)}
    (hΨ : ⇑Ψ = fun q : ℂ × ℂ => (q.1, F q)) {x : ℂ} (hx : ((x, 0) : ℂ × ℂ) ∈ Ψ.target)
    (hqW : Ψ.symm (x, 0) ∈ W) (hb : fderiv ℂ F (Ψ.symm (x, 0)) (0, 1) ≠ 0) :
    HasDerivAt (fun x : ℂ => R (Ψ.symm (x, 0)))
      (fderiv ℂ R (Ψ.symm (x, 0)) (1, 0) - fderiv ℂ R (Ψ.symm (x, 0)) (0, 1) *
        fderiv ℂ F (Ψ.symm (x, 0)) (1, 0) / fderiv ℂ F (Ψ.symm (x, 0)) (0, 1)) x := by
  set q := Ψ.symm (x, 0) with hq
  obtain ⟨e, he⟩ := cov_exists_equiv _ (cov_shear_inj (fderiv ℂ F q) hb)
  have hΨd : HasFDerivAt Ψ (e : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) q := by
    rw [he, hΨ]; exact (cov_shear_hasStrict F hF q).hasFDerivAt
  have hs := Ψ.hasFDerivAt_symm hx hΨd
  have hι : HasFDerivAt (fun x : ℂ => ((x, 0) : ℂ × ℂ))
      ((ContinuousLinearMap.id ℂ ℂ).prod (0 : ℂ →L[ℂ] ℂ)) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const 0 x)
  have hRq : HasFDerivAt R (fderiv ℂ R q) q :=
    ((hR.differentiableOn one_ne_zero q hqW).differentiableAt (hW.mem_nhds hqW)).hasFDerivAt
  have hc := hRq.comp x (hs.comp x hι)
  rw [hasFDerivAt_iff_hasDerivAt] at hc
  have hes : e.symm (1, 0) = (1, -(fderiv ℂ F q (1, 0) / fderiv ℂ F q (0, 1))) := by
    rw [ContinuousLinearEquiv.symm_apply_eq]
    have h1 := congrArg (fun L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) =>
      L (1, -(fderiv ℂ F q (1, 0) / fderiv ℂ F q (0, 1)))) he
    simp only [ContinuousLinearEquiv.coe_coe] at h1
    rw [h1]
    have h2 := cov_apply_decomp (fderiv ℂ F q).toLinearMap
      (1, -(fderiv ℂ F q (1, 0) / fderiv ℂ F q (0, 1)))
    simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at h2
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', h2]
    congr 1
    field_simp
    ring
  have h3 := cov_apply_decomp (fderiv ℂ R q).toLinearMap
    (1, -(fderiv ℂ F q (1, 0) / fderiv ℂ F q (0, 1)))
  simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at h3
  refine hc.congr_deriv ?_
  show fderiv ℂ R q (e.symm (1, 0)) = _
  rw [hes, h3]
  ring

theorem cov_piece (F R J : ℂ × ℂ → ℂ) (W : Set (ℂ × ℂ)) (hW : IsOpen W) (hF : ContDiff ℂ 1 F)
    (hR : ContDiffOn ℂ 1 R W) (S : Set (ℂ × ℂ)) (hSW : S ⊆ W)
    (hS0 : ∀ p ∈ S, F p = 0) (hFy : ∀ p ∈ S, fderiv ℂ F p (0, 1) ≠ 0)
    (hJ : ∀ p ∈ S, J p * (fderiv ℂ R p (1, 0) -
      fderiv ℂ R p (0, 1) * fderiv ℂ F p (1, 0) / fderiv ℂ F p (0, 1)) = 1)
    (ψ : ℂ × ℂ → ℝ≥0∞) (hψ : Measurable ψ) (Ψ Θ : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ))
    (hΨ : ⇑Ψ = fun q : ℂ × ℂ => (q.1, F q)) (hΘ : ⇑Θ = fun q : ℂ × ℂ => (R q, F q))
    (T : Set (ℂ × ℂ)) (hTm : MeasurableSet T) (hT : T ⊆ S ∩ (Ψ.source ∩ Θ.source)) :
    Measurable (fun z : ℂ => ∑' p : {p : ℂ × ℂ // p ∈ T ∧ R p = z}, ψ p * ‖J p‖ₑ ^ 2) ∧
      ∫⁻ z : ℂ, ∑' p : {p : ℂ × ℂ // p ∈ T ∧ R p = z}, ψ p * ‖J p‖ₑ ^ 2 =
        ∫⁻ x in covA Ψ T, ψ (Ψ.symm (x, 0)) := by
  have hT' : ∀ q ∈ T, q ∈ Ψ.source ∧ F q = 0 := fun q hq => ⟨(hT hq).2.1, hS0 q (hT hq).1⟩
  have hAm : MeasurableSet (covA Ψ T) := (cov_measurable_piece hTm ψ hψ).1
  set A := covA Ψ T with hAdef
  have hι : Continuous fun x : ℂ => ((x, 0) : ℂ × ℂ) := continuous_id.prodMk continuous_const
  set k : ℂ → ℂ × ℂ := fun x => Ψ.symm (x, 0) with hkdef
  have hkT : ∀ x ∈ A, k x ∈ T := fun x hx => hx.2
  have hkS : ∀ x ∈ A, k x ∈ S := fun x hx => (hT (hkT x hx)).1
  have hk1 : ∀ x ∈ A, (k x).1 = x := fun x hx => (cov_psi_right hΨ hx.1).1
  have hkc : ContinuousOn k A := Ψ.continuousOn_symm.comp hι.continuousOn fun x hx => hx.1
  have hRinj : ∀ q ∈ T, ∀ q' ∈ T, R q = R q' → q = q' := by
    intro q hq q' hq' e
    apply Θ.injOn (hT hq).2.2 (hT hq').2.2
    rw [hΘ]
    show (R q, F q) = (R q', F q')
    rw [e, hS0 q (hT hq).1, hS0 q' (hT hq').1]
  set h : ℂ → ℂ := fun x => R (k x) with hhdef
  have hinj : Set.InjOn h A := by
    intro x hx x' hx' e
    rw [← hk1 x hx, ← hk1 x' hx', hRinj _ (hkT x hx) _ (hkT x' hx') e]
  have hhc : ContinuousOn h A :=
    hR.continuousOn.comp hkc fun x hx => hSW (hkS x hx)
  set Φ : ℂ × ℂ → ℝ≥0∞ := fun p => ψ p * ‖J p‖ₑ ^ 2 with hΦ
  set G : ℂ → ℝ≥0∞ := fun z => ∑' p : {p : ℂ × ℂ // p ∈ T ∧ R p = z}, Φ p with hGdef
  have hG1 : ∀ x ∈ A, G (h x) = Φ (k x) := by
    intro x hx
    have hset : {p : ℂ × ℂ | p ∈ T ∧ R p = h x} = {k x} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hp, e⟩; exact hRinj _ hp _ (hkT x hx) e
      · rintro rfl; exact ⟨hkT x hx, rfl⟩
    show ∑' p : ({p : ℂ × ℂ | p ∈ T ∧ R p = h x} : Set (ℂ × ℂ)), Φ p = _
    rw [hset, tsum_singleton (k x) Φ]
  have hG0 : ∀ z, z ∉ h '' A → G z = 0 := by
    intro z hz
    apply tsum_eq_zero_iff.2
    rintro ⟨p, hp, e⟩
    exfalso
    obtain ⟨h1, h2⟩ := (cov_memT hΨ hT' p).1 hp
    refine hz ⟨p.1, h1, ?_⟩
    show R (Ψ.symm (p.1, 0)) = z
    rw [h2, e]
  have hemb : MeasurableEmbedding (A.domRestrict h) := ContinuousOn.measurableEmbedding hAm hhc hinj
  set Dz : ℂ × ℂ → ℂ := fun q => fderiv ℂ R q (1, 0) -
      fderiv ℂ R q (0, 1) * fderiv ℂ F q (1, 0) / fderiv ℂ F q (0, 1) with hDzdef
  have hJk : ∀ x ∈ A, J (k x) = (Dz (k x))⁻¹ :=
    fun x hx => eq_inv_of_mul_eq_one_left (hJ _ (hkS x hx))
  have hfR : ContinuousOn (fun x => fderiv ℂ R (k x)) A :=
    (hR.continuousOn_fderiv_of_isOpen hW le_rfl).comp hkc fun x hx => hSW (hkS x hx)
  have hfF : ContinuousOn (fun x => fderiv ℂ F (k x)) A :=
    (hF.continuous_fderiv one_ne_zero).comp_continuousOn hkc
  have hDc : ContinuousOn (fun x => Dz (k x)) A :=
    (hfR.clm_apply continuousOn_const).sub
      (((hfR.clm_apply continuousOn_const).mul (hfF.clm_apply continuousOn_const)).div
        (hfF.clm_apply continuousOn_const) fun x hx => hFy _ (hkS x hx))
  have hgm : Measurable (fun a : A => ψ (k a) * ‖(Dz (k a))⁻¹‖ₑ ^ 2) :=
    (hψ.comp hkc.domRestrict.measurable).mul (hDc.domRestrict.measurable.inv.eNorm.pow_const 2)
  have hGext : G = Function.extend (A.domRestrict h)
      (fun a : A => ψ (k a) * ‖(Dz (k a))⁻¹‖ₑ ^ 2) 0 := by
    funext z
    by_cases hz : ∃ a : A, A.domRestrict h a = z
    · obtain ⟨a, rfl⟩ := hz
      rw [hemb.injective.extend_apply]
      show G (h a) = _
      rw [hG1 a a.2, ← hJk a a.2]
    · rw [Function.extend_apply' _ _ _ hz, hG0]
      · rfl
      · rintro ⟨x, hx, rfl⟩; exact hz ⟨⟨x, hx⟩, rfl⟩
  have hGm : Measurable G := by
    rw [hGext]; exact hemb.measurable_extend hgm measurable_const
  refine ⟨hGm, ?_⟩
  have hhA : MeasurableSet (h '' A) := hAm.image_of_continuousOn_injOn hhc hinj
  have hind : G = (h '' A).indicator G := by
    funext z
    by_cases hz : z ∈ h '' A
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz, hG0 z hz]
  have hderiv : ∀ x ∈ A, HasFDerivWithinAt h
      (((1 : ℂ →L[ℂ] ℂ).smulRight (Dz (k x))).restrictScalars ℝ) A x := by
    intro x hx
    exact ((cov_hderiv F R W hW hF hR hΨ hx.1 (hSW (hkS x hx)) (hFy _ (hkS x hx))).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  show ∫⁻ z, G z = _
  rw [hind, lintegral_indicator hhA,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hAm hderiv hinj]
  apply setLIntegral_congr_fun hAm
  intro x hx
  simp only [cov_det]
  rw [hG1 x hx, abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hJ1 : J (k x) * Dz (k x) = 1 := hJ _ (hkS x hx)
  calc ‖Dz (k x)‖ₑ ^ 2 * Φ (k x) = ψ (k x) * ‖J (k x) * Dz (k x)‖ₑ ^ 2 := by
        rw [eNorm_mul, mul_pow, hΦ]; ring
    _ = ψ (k x) := by rw [hJ1, eNorm_one, one_pow, mul_one]

/-- change of variables on the smooth part of a plane curve `F = 0`, from the coordinate `x`
to the coordinate `R`. `Dz p = R_x - R_y F_x / F_y` is dR/dx along the curve, `J = 1 / Dz`. -/
theorem curve_cov (F R J : ℂ × ℂ → ℂ) (W : Set (ℂ × ℂ)) (hW : IsOpen W) (hF : ContDiff ℂ 1 F)
    (hR : ContDiffOn ℂ 1 R W) (S : Set (ℂ × ℂ)) (hS : MeasurableSet S) (hSW : S ⊆ W)
    (hS0 : ∀ p ∈ S, F p = 0) (hFy : ∀ p ∈ S, fderiv ℂ F p (0, 1) ≠ 0)
    (hJ : ∀ p ∈ S, J p * (fderiv ℂ R p (1, 0) -
      fderiv ℂ R p (0, 1) * fderiv ℂ F p (1, 0) / fderiv ℂ F p (0, 1)) = 1)
    (ψ : ℂ × ℂ → ℝ≥0∞) (hψ : Measurable ψ) :
    ∫⁻ x : ℂ, ∑' y : {y : ℂ // (x, y) ∈ S}, ψ (x, y) =
      ∫⁻ z : ℂ, ∑' p : {p : ℂ × ℂ // p ∈ S ∧ R p = z}, ψ p * ‖J p‖ₑ ^ 2 := by
  rcases S.eq_empty_or_nonempty with he | hne
  · have h1 : ∀ x : ℂ, ∑' y : {y : ℂ // (x, y) ∈ S}, ψ (x, y) = 0 := by
      intro x
      apply tsum_eq_zero_iff.2
      rintro ⟨y, hy⟩
      rw [he] at hy; exact absurd hy (Set.notMem_empty _)
    have h2 : ∀ z : ℂ, ∑' p : {p : ℂ × ℂ // p ∈ S ∧ R p = z}, ψ p * ‖J p‖ₑ ^ 2 = 0 := by
      intro z
      apply tsum_eq_zero_iff.2
      rintro ⟨p, hp, -⟩
      rw [he] at hp; exact absurd hp (Set.notMem_empty _)
    rw [lintegral_congr h1, lintegral_congr h2]
  have key : ∀ p : ℂ × ℂ, ∃ Θ : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ),
      p ∈ S → ((⇑Θ = fun q : ℂ × ℂ => (R q, F q)) ∧ p ∈ Θ.source) := by
    intro p
    by_cases hp : p ∈ S
    · obtain ⟨Θ, h1, h2⟩ := cov_theta_exists F R J W hW hF hR S hSW hFy hJ p hp
      exact ⟨Θ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨OpenPartialHomeomorph.refl _, fun h => absurd h hp⟩
  choose Θ hΘ using key
  obtain ⟨Ψ, c, T, hΨ, hTS, hTm, hdis, hU, hc⟩ := cov_cover F hF S hS hFy hne
    (fun p => (Θ p).source) fun p hp => ⟨(Θ p).open_source, (hΘ p hp).2⟩
  have hT' : ∀ n, ∀ q ∈ T n, q ∈ (Ψ n).source ∧ F q = 0 :=
    fun n q hq => ⟨(hTS n hq).2.1, hS0 q (hTS n hq).1⟩
  have hpc : ∀ n, _ := fun n => cov_piece F R J W hW hF hR S hSW hS0 hFy hJ ψ hψ (Ψ n)
    (Θ (c n)) (hΨ n) (hΘ (c n) (hc n)).1 (T n) (hTm n) (hTS n)
  have hR' : ∀ z : ℂ, ∑' p : {p : ℂ × ℂ // p ∈ S ∧ R p = z}, ψ p * ‖J p‖ₑ ^ 2 =
      ∑' n, ∑' p : {p : ℂ × ℂ // p ∈ T n ∧ R p = z}, ψ p * ‖J p‖ₑ ^ 2 := by
    intro z
    have hset : {p : ℂ × ℂ | p ∈ S ∧ R p = z} = ⋃ n, {p : ℂ × ℂ | p ∈ T n ∧ R p = z} := by
      ext p; rw [← hU]; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_and_right]
    have hd : Set.univ.PairwiseDisjoint fun n => {p : ℂ × ℂ | p ∈ T n ∧ R p = z} :=
      fun i _ j _ hij => Set.disjoint_left.2 fun p h1 h2 =>
        Set.disjoint_left.1 (hdis hij) h1.1 h2.1
    show ∑' p : ({p : ℂ × ℂ | p ∈ S ∧ R p = z} : Set (ℂ × ℂ)), ψ p * ‖J p‖ₑ ^ 2 = _
    rw [hset, tsum_iUnion (f := fun p => ψ p * ‖J p‖ₑ ^ 2) hd]
    rfl
  rw [lintegral_congr (cov_fiber_sum hΨ hT' hdis hU ψ),
    lintegral_tsum fun n => (cov_measurable_piece (hTm n) ψ hψ).2.aemeasurable,
    lintegral_congr hR', lintegral_tsum fun n => (hpc n).1.aemeasurable]
  congr 1
  funext n
  rw [(hpc n).2, lintegral_indicator (cov_measurable_piece (hTm n) ψ hψ).1]

end

end ArakDeg
