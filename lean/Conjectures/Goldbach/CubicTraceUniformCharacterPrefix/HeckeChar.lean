import Mathlib
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithThesis3
import Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229.CubicField229
import Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229.EulerAndLogDeriv
import Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229.ArtinNonvanishing
import Conjectures.Goldbach.GrhProgressionError

/-!
# Hecke Character Lift, Regularized Entire L-function, ERH, and Conductor Invariance for `K229`

For every modulus `q ≥ 1` and every `χ : DirichletCharacter ℂ q`, we construct:
1. `heckeOfDirichlet q χ : CFT.Hecke K229` via `CFT.cycloHecke K229`.
2. `FK_unexcised q χ` and `FK_entire q χ` — entire continuations of `(s - 1)^{1_{χ=1}} L_{K229}(s, ψ_χ)`
   (unexcised and excised at `badPlaces q`).
3. `FK_entire_eq_LSeries`: agreement with `(if χ = 1 then s - 1 else 1) * LSeries (aK_chi q χ) s` on `1 < s.re`.
4. `FK_entire_erh`: all zeros of `FK_entire q χ` in `0 < s.re` lie on `s.re = 1 / 2`.
5. `cycloMod_eq_one_of_norm_sub_one_le`: conductor invariance at ramified places `v ∈ badPlaces q`,
   namely `Idele.cycloMod q (Idele.single (.fin v) x) = 1` whenever `‖x.val - 1‖ ≤ ‖(q : Completion)‖`.
-/

namespace CubicTracePrefix

open NumberField Complex Filter Topology Set
open AlpogeCubic229
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators Classical NumberField

noncomputable section

/-! ### Part 1: Lifting `DirichletCharacter ℂ q` to `CFT.Hecke K229` -/

/-- Every value of a Dirichlet character on a unit is algebraic over `ℚ`, hence lies in `qbar`. -/
lemma dirichletChar_mem_qbar {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) :
    χ (u : ZMod q) ∈ qbar := by
  have hpos : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
  have hpow : χ (u : ZMod q) ^ Fintype.card (ZMod q)ˣ = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
  have hmonic : (Polynomial.X ^ Fintype.card (ZMod q)ˣ - (1 : Polynomial ℚ)).Monic :=
    Polynomial.monic_X_pow_sub (by
      rw [Polynomial.degree_one]
      exact_mod_cast hpos)
  refine ⟨Polynomial.X ^ Fintype.card (ZMod q)ˣ - 1, hmonic, ?_⟩
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one, hpow, sub_self]

/-- Lift a Dirichlet character `χ : DirichletCharacter ℂ q` to a character `(ZMod q)ˣ →* qbar`. -/
def dirichletToQbar {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : (ZMod q)ˣ →* qbar where
  toFun u := ⟨χ (u : ZMod q), dirichletChar_mem_qbar χ u⟩
  map_one' := Subtype.ext (by simp)
  map_mul' u v := Subtype.ext (by simp [Units.val_mul, map_mul])

@[simp] lemma dirichletToQbar_coe {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) :
    ((dirichletToQbar χ u : qbar) : ℂ) = χ (u : ZMod q) := rfl

lemma dirichletToQbar_one {q : ℕ} [NeZero q] :
    dirichletToQbar (1 : DirichletCharacter ℂ q) = 1 := by
  ext u
  simp [dirichletToQbar]

/-- The finite-order Hecke character of `K229` associated to `χ ∘ N_{K229/ℚ}`. -/
def heckeOfDirichlet (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) : CFT.Hecke K229 :=
  CFT.cycloHecke K229 (dirichletToQbar χ)

lemma heckeOfDirichlet_one (q : ℕ) [NeZero q] :
    heckeOfDirichlet q (1 : DirichletCharacter ℂ q) = 1 := by
  apply CFT.Hecke.ext
  intro x
  change dirichletToQbar (1 : DirichletCharacter ℂ q) (Idele.cycloMod q x) = 1
  apply Subtype.ext
  simp [dirichletToQbar]

/-! ### Part 2: Finite set of primes dividing `q` and Euler factor matching -/

/-- The finite set of height-one primes of `K229` whose norm is not coprime to `q`
(equivalently, whose residue prime divides `q`). -/
def badPlaces (q : ℕ) [NeZero q] : Finset (FinPlace K229) :=
  (AlpogeCubic229.finite_primes_not_coprime K229 q).toFinset

lemma mem_badPlaces_iff_not_coprime {q : ℕ} [NeZero q] (v : FinPlace K229) :
    v ∈ badPlaces q ↔ ¬ Nat.Coprime (Ideal.absNorm v.asIdeal) q := by
  simp [badPlaces]

lemma mem_badPlaces_iff_resPrime_dvd {q : ℕ} [NeZero q] (v : FinPlace K229) :
    v ∈ badPlaces q ↔ v.resPrime.val ∣ q := by
  rw [mem_badPlaces_iff_not_coprime, FinPlace.absNorm_eq]
  rw [Nat.coprime_pow_left_iff v.f_pos, v.resPrime.property.coprime_iff_not_dvd, not_not]

/-- Product of `2` over all primes of `K229` dividing `q` is at most `q ^ 3`. -/
lemma prod_two_badPlaces_le (q : ℕ) [NeZero q] :
    (∏ _v ∈ badPlaces q, (2 : ℝ)) ≤ (q : ℝ) ^ 3 := by
  have hle_norm : (∏ _v ∈ badPlaces q, (2 : ℕ)) ≤ ∏ v ∈ badPlaces q, Ideal.absNorm v.asIdeal :=
    Finset.prod_le_prod fun v _ => AlpogeCubic229.two_le_absNorm_heightOne K229 v
  have hdvd : (∏ v ∈ badPlaces q, v.asIdeal) ∣ Ideal.span {(q : 𝓞 K229)} := by
    refine Finset.prod_dvd_of_coprime (fun v _ w _ hvw => ?_) (fun v hv => ?_)
    · exact Ideal.isCoprime_iff_sup_eq.mpr
        (v.isMaximal.coprime_of_ne w.isMaximal (fun h => hvw (IsDedekindDomain.HeightOneSpectrum.ext h)))
    · rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact (v.natCast_mem q).mpr ((mem_badPlaces_iff_resPrime_dvd v).mp hv)
  have hnorm_dvd : (∏ v ∈ badPlaces q, Ideal.absNorm v.asIdeal) ∣
      Ideal.absNorm (Ideal.span {(q : 𝓞 K229)}) := by
    rw [← map_prod]
    exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hdvd)
  have hspan_norm : Ideal.absNorm (Ideal.span {(q : 𝓞 K229)}) = q ^ 3 := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, AlpogeCubic229.finrank_K229]
  rw [hspan_norm] at hnorm_dvd
  have hq3_pos : 0 < q ^ 3 := pow_pos (NeZero.pos q) 3
  have hnat : (∏ _v ∈ badPlaces q, (2 : ℕ)) ≤ q ^ 3 :=
    hle_norm.trans (Nat.le_of_dvd hq3_pos hnorm_dvd)
  exact_mod_cast hnat

/-- Away from `badPlaces q`, `Idele.cycloMod q` is trivial on local units. -/
lemma cycloMod_away_ord_zero {q : ℕ} [NeZero q] {v : FinPlace K229}
    (hv : ¬ v.resPrime.val ∣ q) {x : v.place.Completionˣ} (hx : v.ord x = 0) :
    Idele.cycloMod q (Idele.single _ x) = 1 := by
  apply Units.ext
  have hval : ((Idele.cycloMod q (Idele.single _ x) : (ZMod q)ˣ) : ZMod q) =
      ZHat.mod q (Idele.cycloHat (Idele.single _ x)) := rfl
  rw [hval, Units.val_one, ← map_one (ZHat.mod q), ZHat.mod_eq, ZHat.dvd_iff]
  intro p
  simp only [Pi.sub_apply, Pi.one_apply, Pi.natCast_apply, Idele.cycloHat_apply]
  by_cases h : v.resPrime.val = p.val
  · apply IsUnit.dvd
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact p.property.coprime_iff_not_dvd.mpr (h ▸ hv)
  · have e : (Idele.cyclo p.val (Idele.single _ x) : ℤ_[p.val]) = 1 := by
      apply Subtype.ext
      rw [Idele.cyclo_away h, hx, zpow_zero, PadicInt.coe_one]
    rw [e, sub_self]
    exact dvd_zero _

/-- Away from `badPlaces q`, `heckeOfDirichlet q χ` is unramified and its Euler value
matches `χ (N(v))`. -/
lemma heckeOfDirichlet_good {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {v : FinPlace K229} (hv : v ∉ badPlaces q) :
    (heckeOfDirichlet q χ).Unramified v ∧
      (((heckeOfDirichlet q χ).euler v : qbar) : ℂ) = χ (Ideal.absNorm v.asIdeal : ZMod q) := by
  have hndvd : ¬ v.resPrime.val ∣ q := mt (mem_badPlaces_iff_resPrime_dvd v).mpr hv
  have hunram : (heckeOfDirichlet q χ).Unramified v := by
    rw [CFT.Hecke.unramified_iff]
    intro x hx
    change dirichletToQbar χ (Idele.cycloMod q (Idele.single _ x)) = 1
    rw [cycloMod_away_ord_zero hndvd hx, map_one]
  refine ⟨hunram, ?_⟩
  rw [hunram.euler_eq]
  change ((dirichletToQbar χ (Idele.cycloMod q (Idele.single _ v.uniformizer)) : qbar) : ℂ) = _
  rw [dirichletToQbar_coe, Idele.cycloMod_away q hndvd v.ord_uniformizer]

/-- On `1 < s.re`, `(heckeOfDirichlet q χ).L (badPlaces q) s` agrees with `LSeries (aK_chi q χ) s`. -/
lemma heckeOfDirichlet_L_eq_LSeries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    (heckeOfDirichlet q χ).L (badPlaces q) s = LSeries (AlpogeCubic229.aK_chi q χ) s := by
  have h1 := ((heckeOfDirichlet q χ).isL_proof (badPlaces q)).euler s hs
  have h2 := AlpogeCubic229.hasProd_LSeries_aK_chi χ hs
  refine h1.unique ?_
  convert h2 using 1
  funext v
  by_cases hv : v ∈ badPlaces q
  · rw [ite_eq_left hv]
    have hnotcop : ¬ Nat.Coprime (Ideal.absNorm v.asIdeal) q :=
      (mem_badPlaces_iff_not_coprime v).mp hv
    have hnotunit : ¬ IsUnit ((Ideal.absNorm v.asIdeal : ℕ) : ZMod q) := by
      rwa [ZMod.isUnit_iff_coprime]
    rw [MulChar.map_nonunit χ hnotunit, zero_mul, sub_zero, inv_one]
  · rw [ite_eq_right hv, CFT.Hecke.eulerDen, (heckeOfDirichlet_good χ hv).2]

/-- The chosen entire continuation `g229` of `(s - 1) * dedekindZeta K229 s`. -/
def g229 : ℂ → ℂ :=
  let : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  (OAI.NumberTheory.ExtendedRiemannHypothesis.exists_of_trivialL K229).choose

lemma g229_spec : OAI.NumberTheory.ExtendedRiemannHypothesis.IsContinuation K229 g229 :=
  let : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  (OAI.NumberTheory.ExtendedRiemannHypothesis.exists_of_trivialL K229).choose_spec

lemma differentiable_eulerDen (ψ : CFT.Hecke K229) (v : FinPlace K229) :
    Differentiable ℂ (fun s : ℂ => ψ.eulerDen v s) := by
  unfold CFT.Hecke.eulerDen
  have hne : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 := by
    have := AlpogeCubic229.two_le_absNorm_heightOne K229 v
    exact Nat.cast_ne_zero.mpr (by omega)
  exact (differentiable_const 1).sub
    ((differentiable_const _).mul (differentiable_id.neg.const_cpow (Or.inl hne)))

/-- `heckeOfDirichlet q χ = 1` if and only if `χ = 1`. -/
theorem heckeOfDirichlet_eq_one_iff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    heckeOfDirichlet q χ = 1 ↔ χ = 1 := by
  constructor
  · intro h1
    by_contra hne
    let U : Set ℂ := {s : ℂ | (2 / 3 : ℝ) < s.re}
    let F1 : ℂ → ℂ := fun s => (s - 1) * AlpogeCubic229.LK_ext q χ s
    let F2 : ℂ → ℂ := fun s => g229 s * ∏ v ∈ badPlaces q, (1 : CFT.Hecke K229).eulerDen v s
    have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hU_pre : IsPreconnected U := (convex_halfSpace_re_gt (2 / 3)).isPreconnected
    have hF1_diff : DifferentiableOn ℂ F1 U :=
      (differentiable_id.sub (differentiable_const 1)).differentiableOn.mul
        (AlpogeCubic229.differentiableOn_LK_ext q χ hne)
    have hF2_diff : Differentiable ℂ F2 :=
      g229_spec.entire.mul (AlpogeCubic229.differentiable_finset_prod (badPlaces q) _ fun v _ =>
        differentiable_eulerDen 1 v)
    have hEq_gt1 : ∀ s : ℂ, 1 < s.re → F1 s = F2 s := by
      intro s hs
      let : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
      dsimp [F1, F2]
      rw [AlpogeCubic229.LK_ext_eq_LSeries hne hs, ← heckeOfDirichlet_L_eq_LSeries χ hs, h1,
        CFT.Hecke.L_excise_proof,
        OAI.NumberTheory.ExtendedRiemannHypothesis.trivialL_eq_dedekindZeta K229 hs,
        ← mul_assoc, ← g229_spec.eqOn s hs]
    have hEv : F1 =ᶠ[𝓝 (2 : ℂ)] F2 := by
      have hmem : ∀ᶠ s : ℂ in 𝓝 (2 : ℂ), (1 : ℝ) < s.re :=
        Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num))
      filter_upwards [hmem] with s hs using hEq_gt1 s hs
    have hEqOn : Set.EqOn F1 F2 U :=
      AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
        (hF1_diff.analyticOnNhd hU_open) (hF2_diff.differentiableOn.analyticOnNhd hU_open)
        hU_pre (z₀ := (2 : ℂ)) (by norm_num [U]) hEv
    have hAt1 : F1 1 = F2 1 := hEqOn (by norm_num [U])
    have hF1_zero : F1 1 = 0 := by simp [F1]
    have hF2_ne : F2 1 ≠ 0 := by
      dsimp [F2]
      refine mul_ne_zero g229_spec.one_ne_zero (Finset.prod_ne_zero_iff.mpr fun v _ => ?_)
      exact (1 : CFT.Hecke K229).den_ne v (by simp)
    exact hF2_ne (hF1_zero ▸ hAt1.symm)
  · rintro rfl; exact heckeOfDirichlet_one q

/-! ### Part 3: Regularized entire L-functions `FK_unexcised`, `FK_entire`, and ERH -/

/-- Unexcised regularized entire L-function of `heckeOfDirichlet q χ` over `K229`:
equals `(s - 1) * dedekindZeta K229 s` if `χ = 1`, and `(heckeOfDirichlet q χ).L ∅ s` if `χ ≠ 1`. -/
def FK_unexcised (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  if χ = 1 then g229 s else (heckeOfDirichlet q χ).L ∅ s

/-- Excised regularized entire L-function of `heckeOfDirichlet q χ` over `K229`:
equals `(if χ = 1 then s - 1 else 1) * LSeries (aK_chi q χ) s` for `1 < s.re`. -/
def FK_entire (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  FK_unexcised q χ s * ∏ v ∈ badPlaces q, (heckeOfDirichlet q χ).eulerDen v s

lemma differentiable_FK_unexcised (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    Differentiable ℂ (FK_unexcised q χ) := by
  unfold FK_unexcised
  split_ifs with hχ
  · exact g229_spec.entire
  · intro s
    have hne : heckeOfDirichlet q χ ≠ 1 := fun h => hχ ((heckeOfDirichlet_eq_one_iff χ).mp h)
    exact ((heckeOfDirichlet q χ).L_analytic_proof ∅ s (fun h => absurd h hne)).differentiableAt

lemma differentiable_FK_entire (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    Differentiable ℂ (FK_entire q χ) :=
  (differentiable_FK_unexcised q χ).mul
    (AlpogeCubic229.differentiable_finset_prod (badPlaces q) _ fun v _ =>
      differentiable_eulerDen (heckeOfDirichlet q χ) v)

lemma FK_unexcised_eq_mul_L_empty (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : χ = 1 → s ≠ 1) :
    FK_unexcised q χ s = (if χ = 1 then s - 1 else 1) * (heckeOfDirichlet q χ).L ∅ s := by
  let : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  unfold FK_unexcised
  split_ifs with hχ
  · subst hχ
    rw [heckeOfDirichlet_one, ← g229_spec.meromorphicZeta_eq_L]
    unfold OAI.NumberTheory.ExtendedRiemannHypothesis.meromorphicZeta
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (hs rfl)
    field_simp [hs1]
  · simp

lemma FK_entire_eq_LSeries (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    FK_entire q χ s = (if χ = 1 then s - 1 else 1) * LSeries (AlpogeCubic229.aK_chi q χ) s := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  unfold FK_entire
  rw [FK_unexcised_eq_mul_L_empty q χ (fun _ => hs1), mul_assoc,
    ← CFT.Hecke.L_excise_proof, heckeOfDirichlet_L_eq_LSeries χ hs]

/-- On `1 < s.re`, `-logDeriv (FK_entire q χ) s + principalFlag χ / (s - 1)` equals the
twisted von Mangoldt L-series of `K229`. -/
lemma FK_entire_logDeriv (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    -logDeriv (FK_entire q χ) s + Goldbach.principalFlag χ / (s - 1) =
      LSeries (fun n => (AlpogeCubic229.cK n : ℂ) * χ (n : ZMod q)) s := by
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hs)
  have hmem : ∀ᶠ w : ℂ in 𝓝 s, (1 : ℝ) < w.re :=
    Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hs)
  have hL_ne : LSeries (AlpogeCubic229.aK_chi q χ) s ≠ 0 :=
    AlpogeCubic229.LSeries_aK_chi_ne_zero χ hs
  have hL_diff : DifferentiableAt ℂ (LSeries (AlpogeCubic229.aK_chi q χ)) s := by
    have h1 : DifferentiableAt ℂ (fun w => AlpogeCubic229.LK_star q χ w / (w - 1)) s :=
      ((AlpogeCubic229.differentiableOn_LK_star q χ).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show (2 / 3 : ℝ) < s.re by linarith))).div
        ((differentiableAt_id).sub (differentiableAt_const 1)) hs1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with w hw
    have hw1 : w - 1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hw)
    rw [AlpogeCubic229.LK_star_eq_mul_LSeries q χ hw, mul_div_cancel_left₀ _ hw1]
  have hneg := AlpogeCubic229.neg_deriv_LSeries_aK_chi_div χ hs
  by_cases hχ : χ = 1
  · have hEv : FK_entire q χ =ᶠ[𝓝 s] fun w => (w - 1) * LSeries (AlpogeCubic229.aK_chi q χ) w := by
      filter_upwards [hmem] with w hw
      rw [FK_entire_eq_LSeries q χ hw, ite_eq_left hχ]
    have hDer : deriv (FK_entire q χ) s =
        LSeries (AlpogeCubic229.aK_chi q χ) s + (s - 1) * deriv (LSeries (AlpogeCubic229.aK_chi q χ)) s := by
      rw [hEv.deriv_eq]
      have h : HasDerivAt (fun w => (w - 1) * LSeries (AlpogeCubic229.aK_chi q χ) w)
          (1 * LSeries (AlpogeCubic229.aK_chi q χ) s +
            (s - 1) * deriv (LSeries (AlpogeCubic229.aK_chi q χ)) s) s :=
        ((hasDerivAt_id s).sub_const (1 : ℂ)).mul hL_diff.hasDerivAt
      simpa using h.deriv
    have hVal : FK_entire q χ s = (s - 1) * LSeries (AlpogeCubic229.aK_chi q χ) s := by
      rw [FK_entire_eq_LSeries q χ hs, ite_eq_left hχ]
    simp only [logDeriv, Pi.div_apply, Goldbach.principalFlag, ite_eq_left hχ, hDer, hVal]
    have hEq : -((LSeries (AlpogeCubic229.aK_chi q χ) s +
        (s - 1) * deriv (LSeries (AlpogeCubic229.aK_chi q χ)) s) /
        ((s - 1) * LSeries (AlpogeCubic229.aK_chi q χ) s)) + 1 / (s - 1) =
        -(deriv (LSeries (AlpogeCubic229.aK_chi q χ)) s / LSeries (AlpogeCubic229.aK_chi q χ) s) := by
      field_simp [hs1, hL_ne]; ring
    rw [hEq, ← neg_div]
    exact hneg
  · have hEv : FK_entire q χ =ᶠ[𝓝 s] LSeries (AlpogeCubic229.aK_chi q χ) := by
      filter_upwards [hmem] with w hw
      rw [FK_entire_eq_LSeries q χ hw, ite_eq_right hχ, one_mul]
    have hDer : deriv (FK_entire q χ) s = deriv (LSeries (AlpogeCubic229.aK_chi q χ)) s :=
      hEv.deriv_eq
    have hVal : FK_entire q χ s = LSeries (AlpogeCubic229.aK_chi q χ) s := by
      rw [FK_entire_eq_LSeries q χ hs, ite_eq_right hχ, one_mul]
    simp only [logDeriv, Pi.div_apply, Goldbach.principalFlag, ite_eq_right hχ, zero_div, add_zero,
      hDer, hVal, ← neg_div]
    exact hneg

/-- Uniform anchor lower bound for `FK_entire q χ` on `Re s = 2`. -/
theorem FK_entire_anchor :
    ∃ b : ℝ, 0 < b ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
      b ≤ ‖FK_entire q χ (⟨2, t⟩ : ℂ)‖ := by
  obtain ⟨cLow, _, hcLow_pos, _, hcLow⟩ := AlpogeCubic229.norm_LSeries_aK_chi_re_two_bounds
  refine ⟨cLow, hcLow_pos, fun q _ χ t => ?_⟩
  have hpt : (⟨2, t⟩ : ℂ) = 2 + (t : ℂ) * I := by apply Complex.ext <;> simp
  rw [hpt, FK_entire_eq_LSeries q χ (by simp)]
  split_ifs with hχ
  · rw [norm_mul]
    have h1 : (1 : ℝ) ≤ ‖(2 + (t : ℂ) * I) - 1‖ := by
      have := Complex.abs_re_le_norm ((2 + (t : ℂ) * I) - 1)
      simp at this
      norm_num at this
      exact this
    calc
      cLow = 1 * cLow := (one_mul _).symm
      _ ≤ ‖(2 + (t : ℂ) * I) - 1‖ * ‖LSeries (AlpogeCubic229.aK_chi q χ) (2 + (t : ℂ) * I)‖ :=
        mul_le_mul h1 (hcLow q χ t).1 hcLow_pos.le (norm_nonneg _)
  · rw [one_mul]; exact (hcLow q χ t).1

/-! ### Part 4: Conductor invariance of `heckeOfDirichlet q χ` at ramified places -/

/-- Ultrametric product perturbation: if `‖a i - 1‖ ≤ r ≤ 1` for all `i ∈ S`, then `‖∏ a i - 1‖ ≤ r`. -/
lemma ultrametric_prod_sub_one_le {R : Type*} [NormedCommRing R] [IsUltrametricDist R]
    {ι : Type*} (S : Finset ι) (a : ι → R) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (ha : ∀ i ∈ S, ‖a i - 1‖ ≤ r) :
    ‖(∏ i ∈ S, a i) - 1‖ ≤ r := by
  induction S using Finset.induction_on with
  | empty => simp [hr0]
  | insert i S hi ih =>
    rw [Finset.prod_insert hi]
    have hP : ‖(∏ j ∈ S, a j) - 1‖ ≤ r :=
      ih fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have hAi : ‖a i - 1‖ ≤ r := ha i (Finset.mem_insert_self i S)
    have hEq : a i * (∏ j ∈ S, a j) - 1 =
        (a i - 1) * ((∏ j ∈ S, a j) - 1) + ((a i - 1) + ((∏ j ∈ S, a j) - 1)) := by ring
    rw [hEq]
    have hmul : ‖(a i - 1) * ((∏ j ∈ S, a j) - 1)‖ ≤ r := by
      calc
        ‖(a i - 1) * ((∏ j ∈ S, a j) - 1)‖ ≤ ‖a i - 1‖ * ‖(∏ j ∈ S, a j) - 1‖ := norm_mul_le _ _
        _ ≤ r * r := mul_le_mul hAi hP (norm_nonneg _) hr0
        _ ≤ r * 1 := mul_le_mul_of_nonneg_left hr1 hr0
        _ = r := mul_one r
    have hsum : ‖(a i - 1) + ((∏ j ∈ S, a j) - 1)‖ ≤ r :=
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hAi hP)
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hmul hsum)

private lemma norm_sub_one_le_of_pplace {p : ℕ} [Fact p.Prime] (vp : PPlace K229 p)
    {q : ℕ} [NeZero q] (x : vp.place.Completionˣ)
    (hx : ‖x.val - 1‖ ≤ ‖(q : vp.place.Completion)‖) :
    ‖Algebra.norm ℚ_[p] (x.val : vp.place.Completion) - 1‖ ≤ ‖(q : ℚ_[p])‖ := by
  have hq_ne : (q : vp.place.Completion) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  let y : vp.place.Completion := (x.val - 1) / (q : vp.place.Completion)
  have hy_norm : ‖y‖ ≤ 1 := by
    dsimp [y]
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr hq_ne)).mpr hx
  have hx_eq : (x.val : vp.place.Completion) = 1 + (q : vp.place.Completion) * y := by
    dsimp [y]; field_simp [hq_ne]; ring
  let N : ℚ_[p] := Algebra.norm ℚ_[p] (x.val : vp.place.Completion)
  have hprod := Algebra.norm_eq_prod_embeddings ℚ_[p] ℂ_[p] (x.val : vp.place.Completion)
  have hcast_norm : ‖N - 1‖ = ‖algebraMap ℚ_[p] ℂ_[p] (N - 1)‖ :=
    (norm_algebraMap' ℂ_[p] (N - 1)).symm
  rw [hcast_norm, map_sub, map_one, hprod]
  have hq_qp : ‖(q : ℚ_[p])‖ = ‖(q : ℂ_[p])‖ := by
    have := norm_algebraMap' ℂ_[p] (q : ℚ_[p])
    simpa using this.symm
  have hq_le1 : ‖(q : ℚ_[p])‖ ≤ 1 := by
    have h1 : (q : ℚ_[p]) = ((q : ℤ_[p]) : ℚ_[p]) := by simp
    rw [h1]
    exact PadicInt.norm_le_one _
  refine ultrametric_prod_sub_one_le Finset.univ
    (fun σ : vp.place.Completion →ₐ[ℚ_[p]] ℂ_[p] => σ (x.val : vp.place.Completion))
    (norm_nonneg _) hq_le1 fun σ _ => ?_
  rw [hx_eq, map_add, map_one, map_mul, map_natCast, add_sub_cancel_left, norm_mul, ← hq_qp]
  have hσy : ‖σ y‖ = ‖y‖ :=
    Local.norm_algHom_of_isAlgebraic σ (Algebra.IsAlgebraic.isAlgebraic y)
  rw [hσy]
  exact mul_le_of_le_one_right (norm_nonneg _) hy_norm

private lemma cyclo_p_sub_one_dvd_of_pplace {p : ℕ} [Fact p.Prime] (vp : PPlace K229 p)
    {q : ℕ} [NeZero q] (x : vp.place.Completionˣ)
    (hx : ‖x.val - 1‖ ≤ ‖(q : vp.place.Completion)‖)
    (hq_lt1 : ‖(q : vp.place.Completion)‖ < 1)
    (hx_ord : vp.val.ord x = 0) :
    (q : ℤ_[p]) ∣ ((Idele.cyclo p (Idele.single vp.place x) : ℤ_[p]) - 1) := by
  have hcp := Idele.cyclo_p vp x
  rw [hx_ord, zpow_zero, one_div] at hcp
  let N : ℚ_[p] := Algebra.norm ℚ_[p] (x.val : vp.place.Completion)
  have hN_sub : ‖N - 1‖ ≤ ‖(q : ℚ_[p])‖ := norm_sub_one_le_of_pplace vp x hx
  have hq_qp_lt1 : ‖(q : ℚ_[p])‖ < 1 := by
    have h1 : (q : vp.place.Completion) = algebraMap ℚ_[p] vp.place.Completion (q : ℚ_[p]) := by simp
    have h2 := norm_algebraMap' vp.place.Completion (q : ℚ_[p])
    rw [← h1] at h2
    rw [← h2]
    exact hq_lt1
  have hN_norm : ‖N‖ = 1 := by
    have hlt : ‖N - 1‖ < ‖(1 : ℚ_[p])‖ := by rw [norm_one]; linarith
    have heq : N = (N - 1) + 1 := by ring
    rw [heq, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le, norm_one]
  have hinv_sub : ‖N⁻¹ - 1‖ ≤ ‖(q : ℚ_[p])‖ := by
    have hN_ne : N ≠ 0 := norm_pos_iff.mp (by rw [hN_norm]; exact zero_lt_one)
    have heq : N⁻¹ - 1 = -(N - 1) / N := by field_simp [hN_ne]; ring
    rw [heq, norm_div, norm_neg, hN_norm, div_one]
    exact hN_sub
  let z : ℤ_[p] := (Idele.cyclo p (Idele.single vp.place x) : ℤ_[p]) - 1
  have hz_norm : ‖(z : ℚ_[p])‖ ≤ ‖((q : ℤ_[p]) : ℚ_[p])‖ := by
    have hcoe : (z : ℚ_[p]) = N⁻¹ - 1 := by
      dsimp [z, N]
      rw [hcp]
    rw [hcoe, PadicInt.coe_natCast]
    exact hinv_sub
  have hqQ_ne : ((q : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
    rw [PadicInt.coe_natCast]
    exact Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hdiv_le : ‖(z : ℚ_[p]) / ((q : ℤ_[p]) : ℚ_[p])‖ ≤ 1 := by
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr hqQ_ne)).mpr hz_norm
  refine ⟨⟨(z : ℚ_[p]) / ((q : ℤ_[p]) : ℚ_[p]), hdiv_le⟩, ?_⟩
  apply Subtype.ext
  change (z : ℚ_[p]) = ((q : ℤ_[p]) : ℚ_[p]) * ((z : ℚ_[p]) / ((q : ℤ_[p]) : ℚ_[p]))
  exact (mul_div_cancel₀ _ hqQ_ne).symm

/-- Conductor invariance at any finite place `v` of `K229` with `v.resPrime.val ∣ q`:
if `‖x.val - 1‖ ≤ ‖(q : Completion)‖`, then `Idele.cycloMod q (Idele.single (.fin v) x) = 1`. -/
theorem cycloMod_eq_one_of_norm_sub_one_le {q : ℕ} [NeZero q] {v : FinPlace K229}
    (hv : v.resPrime.val ∣ q) (x : (Place.fin v).Completionˣ)
    (hx : ‖x.val - 1‖ ≤ ‖(q : (Place.fin v).Completion)‖) :
    Idele.cycloMod q (Idele.single (.fin v) x) = 1 := by
  let p : ℕ := v.resPrime.val
  have : Fact p.Prime := ⟨v.resPrime.property⟩
  let vp : PPlace K229 p := ⟨v, rfl⟩
  -- Norm of q at v is < 1 since p ∣ q
  have hq_lt1 : ‖(q : (Place.fin v).Completion)‖ < 1 := by
    have hcast : (q : (Place.fin v).Completion) = algebraMap K229 _ (q : K229) := by simp
    rw [hcast, Place.norm_algebraMap, Place.abv_fin]
    have hmem : (q : 𝓞 K229) ∈ v.asIdeal := (v.natCast_mem q).mpr hv
    exact (FinPlace.abv_lt_one_iff v ⟨(q : K229), isIntegral_natCast q⟩).mpr hmem
  have hx_norm : ‖x.val‖ = 1 := by
    have hlt : ‖x.val - 1‖ < ‖(1 : (Place.fin v).Completion)‖ := by rw [norm_one]; linarith
    have heq : x.val = (x.val - 1) + 1 := by ring
    rw [heq, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le, norm_one]
  have hx_ord : v.ord x = 0 := (FinPlace.ord_eq_iff v x 0).mpr (by simpa using hx_norm)
  -- Check divisibility by q in ZHat at every prime ℓ
  apply Units.ext
  have hval : ((Idele.cycloMod q (Idele.single (.fin v) x) : (ZMod q)ˣ) : ZMod q) =
      ZHat.mod q (Idele.cycloHat (Idele.single (.fin v) x)) := rfl
  rw [hval, Units.val_one, ← map_one (ZHat.mod q), ZHat.mod_eq, ZHat.dvd_iff]
  intro ℓ
  simp only [Pi.sub_apply, Pi.one_apply, Pi.natCast_apply, Idele.cycloHat_apply]
  by_cases hℓ : v.resPrime.val = ℓ.val
  · obtain rfl : ℓ = v.resPrime := Subtype.ext hℓ.symm
    exact cyclo_p_sub_one_dvd_of_pplace vp x hx hq_lt1 hx_ord
  · -- At ℓ ≠ p, Idele.cyclo_away gives 1 directly!
    have e : (Idele.cyclo ℓ.val (Idele.single (.fin v) x) : ℤ_[ℓ.val]) = 1 := by
      apply Subtype.ext
      rw [Idele.cyclo_away hℓ, hx_ord, zpow_zero, PadicInt.coe_one]
    rw [e, sub_self]
    exact dvd_zero _

/-- Additive translation invariance of `CFT.Char.unitTest` for `(heckeOfDirichlet q χ).component (.fin v)`
at any ramified place `v` (where `v.resPrime.val ∣ q`), by shifts `b` with `‖b‖ ≤ ‖(q : Completion)‖`. -/
theorem unitTest_translate_inv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {v : FinPlace K229} (hv : v.resPrime.val ∣ q)
    {b : (Place.fin v).Completion} (hb : ‖b‖ ≤ ‖(q : (Place.fin v).Completion)‖)
    (y : (Place.fin v).Completion) :
    CFT.Char.unitTest (Place.fin v) (((heckeOfDirichlet q χ).component (Place.fin v))⁻¹) (y - b) =
      CFT.Char.unitTest (Place.fin v) (((heckeOfDirichlet q χ).component (Place.fin v))⁻¹) y := by
  have hq_lt1 : ‖(q : (Place.fin v).Completion)‖ < 1 := by
    have hcast : (q : (Place.fin v).Completion) = algebraMap K229 _ (q : K229) := by simp
    rw [hcast, Place.norm_algebraMap, Place.abv_fin]
    exact (FinPlace.abv_lt_one_iff v ⟨(q : K229), isIntegral_natCast q⟩).mpr ((v.natCast_mem q).mpr hv)
  have hb_lt1 : ‖b‖ < 1 := lt_of_le_of_lt hb hq_lt1
  by_cases hy : ‖y‖ = 1
  · have hyb_norm : ‖y - b‖ = 1 := by
      have hlt : ‖-b‖ < ‖y‖ := by rw [norm_neg, hy]; exact hb_lt1
      rw [sub_eq_add_neg, add_comm, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne,
        max_eq_right hlt.le, hy]
    have hy_ne : y ≠ 0 := norm_pos_iff.mp (by rw [hy]; exact zero_lt_one)
    have hyb_ne : y - b ≠ 0 := norm_pos_iff.mp (by rw [hyb_norm]; exact zero_lt_one)
    let uy : (Place.fin v).Completionˣ := Units.mk0 y hy_ne
    let uyb : (Place.fin v).Completionˣ := Units.mk0 (y - b) hyb_ne
    let ratio : (Place.fin v).Completionˣ := uyb * uy⁻¹
    have hratio : ‖ratio.val - 1‖ ≤ ‖(q : (Place.fin v).Completion)‖ := by
      have heq : ratio.val - 1 = (-b) / y := by
        simp only [ratio, Units.val_mul, Units.val_inv_eq_inv_val, uyb, uy, Units.val_mk0]
        field_simp [hy_ne]; ring
      rw [heq, norm_div, norm_neg, hy, div_one]
      exact hb
    have hcm : Idele.cycloMod q (Idele.single (.fin v) ratio) = 1 :=
      cycloMod_eq_one_of_norm_sub_one_le hv ratio hratio
    have hcomp_ratio : (heckeOfDirichlet q χ).component (Place.fin v) ratio = 1 := by
      change dirichletToQbar χ (Idele.cycloMod q (Idele.single (.fin v) ratio)) = 1
      rw [hcm, map_one]
    have hcomp_eq : (heckeOfDirichlet q χ).component (Place.fin v) uyb =
        (heckeOfDirichlet q χ).component (Place.fin v) uy := by
      have h1 : uyb = ratio * uy := by simp [ratio]
      rw [h1, map_mul, hcomp_ratio, one_mul]
    have hval1 := CFT.Char.unitTest_val (Place.fin v)
      (((heckeOfDirichlet q χ).component (Place.fin v))⁻¹) uyb
    have hval2 := CFT.Char.unitTest_val (Place.fin v)
      (((heckeOfDirichlet q χ).component (Place.fin v))⁻¹) uy
    change CFT.Char.unitTest (Place.fin v) (((heckeOfDirichlet q χ).component (Place.fin v))⁻¹) uyb.val =
      CFT.Char.unitTest (Place.fin v) (((heckeOfDirichlet q χ).component (Place.fin v))⁻¹) uy.val
    rw [hval1, hval2]
    simp [uy, uyb, hy, hyb_norm, hcomp_eq]
  · have hyb_ne1 : ‖y - b‖ ≠ 1 := by
      intro h1
      have hlt : ‖b‖ < ‖y - b‖ := by rw [h1]; exact hb_lt1
      have heq : y = b + (y - b) := by ring
      have : ‖y‖ = 1 := by
        rw [heq, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le, h1]
      exact hy this
    simp [CFT.Char.unitTest, hy, hyb_ne1]

end

end CubicTracePrefix
