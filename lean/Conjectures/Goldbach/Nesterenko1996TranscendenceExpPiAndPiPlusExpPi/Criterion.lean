import Conjectures.Goldbach.Nesterenko1996TranscendenceExpPiAndPiPlusExpPi.Criterion.ThetaBezout
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Nesterenko's Transcendence Criterion (Zero-Integral Elementary Proof)

Proves `nesterenko_transcendence_criterion`: given `ωR : Fin 3 → ℝ` (with `ω := (1, ωR 0, ωR 1, ωR 2)`),
if for all sufficiently large `N` there exist homogeneous `B_N ∈ ℤ[X₀, X₁, X₂, X₃]` of degree `D_N ≥ 1`
and reals `M_N` with:
- `D_N + log ‖B_N‖₁ ≤ C_T * N * (log N)^2`,
- `c₁ * N^4 ≤ M_N ≤ C₂ * N^(9/2)`,
- `exp(-7 * M_N) ≤ ‖B_N(ω)‖ ≤ exp(-5 * M_N)`,
then `AlgebraicIndependent ℚ ωR`.

The proof combines:
1. Constructing a nonzero admissible prime `𝔭` vanishing at `ω` (so `HasDim h𝔭 m` with `m ≤ 2`
   and `chowSkewNorm ω h𝔭 hdim = 0`).
2. Log-form wrappers of `chowSkewNorm_ge_of_mem`, `archimedean_bezout_step`,
   `archimedean_bezout_step_theta`, `archimedean_bezout_dim0`, and `archimedean_bezout_dim0_theta`.
3. Infimum exponent `θ := sInf { x | ∃ K, ∀ N ≥ K, M_N ≤ N^x } ∈ [4, 9/2]` with `δ = 1/20` and
   two downward minimal-index choices `N_*`, `N_{**}` yielding `c * N₁^{5 - θ - 3 δ} / (log N₁)^{11} ≤ C`,
   contradicting `5 - θ - 3 δ ≥ 0.35 > 0`.
-/

namespace Nesterenko1996.Criterion

open MvPolynomial Nesterenko1996.ChowForm

section InitialPrime

/-- Homogenization of `p : MvPolynomial (Fin 3) ℤ` into `MvPolynomial (Fin 4) ℤ` of degree `p.totalDegree`. -/
private noncomputable def homog3 (p : MvPolynomial (Fin 3) ℤ) : MvPolynomial (Fin 4) ℤ :=
  ∑ e ∈ p.support, MvPolynomial.C (p.coeff e) *
    MvPolynomial.X 0 ^ (p.totalDegree - ∑ i : Fin 3, e i) *
    ∏ i : Fin 3, MvPolynomial.X i.succ ^ (e i)

private lemma homog3_isHomogeneous (p : MvPolynomial (Fin 3) ℤ) :
    (homog3 p).IsHomogeneous p.totalDegree := by
  dsimp only [homog3]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he => ?_
  have hle : ∑ i : Fin 3, e i ≤ p.totalDegree := by
    have h1 := MvPolynomial.le_totalDegree he
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
  have hC : (MvPolynomial.C (p.coeff e) : MvPolynomial (Fin 4) ℤ).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C _ _
  have hX0 : ((MvPolynomial.X 0 : MvPolynomial (Fin 4) ℤ) ^ (p.totalDegree - ∑ i : Fin 3, e i)).IsHomogeneous
      (p.totalDegree - ∑ i : Fin 3, e i) := by
    simpa using (MvPolynomial.isHomogeneous_X ℤ (0 : Fin 4)).pow (p.totalDegree - ∑ i : Fin 3, e i)
  have hprod : ∀ s : Finset (Fin 3),
      (∏ i ∈ s, (MvPolynomial.X i.succ : MvPolynomial (Fin 4) ℤ) ^ (e i)).IsHomogeneous (∑ i ∈ s, e i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using MvPolynomial.isHomogeneous_one _ ℤ
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      have hXi : ((MvPolynomial.X i.succ : MvPolynomial (Fin 4) ℤ) ^ (e i)).IsHomogeneous (e i) := by
        simpa using (MvPolynomial.isHomogeneous_X ℤ (i.succ : Fin 4)).pow (e i)
      exact hXi.mul ih
  have htot := (hC.mul hX0).mul (hprod Finset.univ)
  have hdeg : 0 + (p.totalDegree - ∑ i : Fin 3, e i) + ∑ i : Fin 3, e i = p.totalDegree := by omega
  rwa [hdeg] at htot

private lemma dehomogR_homog3 (p : MvPolynomial (Fin 3) ℤ) :
    dehomogR ℤ (homog3 p) = p := by
  dsimp only [homog3]
  rw [map_sum]
  conv_rhs => rw [p.as_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_mul, map_mul, map_pow, map_prod, dehomogR_X0, one_pow, mul_one,
    MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have hC : dehomogR ℤ (MvPolynomial.C (p.coeff e)) = MvPolynomial.C (p.coeff e) :=
    (dehomogR ℤ).commutes (p.coeff e)
  rw [hC]
  exact congrArg (MvPolynomial.C (p.coeff e) * ·)
    (Finset.prod_congr rfl fun i _ => by rw [map_pow, dehomogR_X_succ])

/-- From `¬ AlgebraicIndependent ℚ ωR`, build a nonzero admissible prime `𝔭 ⊂ ℤ[X₀..X₃]` whose
homogeneous elements all vanish at `ω = (1, ωR 0, ωR 1, ωR 2)`, with `HasDim h𝔭 m` for some `m ≤ 2`. -/
theorem exists_admissible_prime_vanishing_of_not_algIndep (ωR : Fin 3 → ℝ)
    (hdep : ¬ AlgebraicIndependent ℚ ωR) :
    let ω : Fin 4 → ℂ := Fin.cases 1 (fun i => (ωR i : ℂ))
    ∃ (𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)) (h𝔭 : AdmissiblePrime 𝔭) (m : ℕ),
      m ≤ 2 ∧ HasDim h𝔭 m ∧
      (∀ (d : ℕ) (H : MvPolynomial (Fin 4) ℤ), H.IsHomogeneous d → H ∈ 𝔭 →
        MvPolynomial.eval₂ (Int.castRingHom ℂ) ω H = 0) := by
  classical
  intro ω
  -- 1. Extract nonzero `P₀ : MvPolynomial (Fin 3) ℚ` with `aeval ωR P₀ = 0`
  have hex_Q : ∃ P₀ : MvPolynomial (Fin 3) ℚ, P₀ ≠ 0 ∧ MvPolynomial.aeval ωR P₀ = 0 := by
    by_contra hall; push Not at hall
    apply hdep
    rw [algebraicIndependent_iff]
    exact fun P hP => by by_contra hne; exact hall P hne hP
  obtain ⟨P₀, hP₀_ne, hP₀_van⟩ := hex_Q
  -- 2. Clear denominators to get nonzero `P₁ : MvPolynomial (Fin 3) ℤ` vanishing at `ωR`
  set D_den : ℕ := ∏ e ∈ P₀.support, (P₀.coeff e).den
  have hD_pos : 0 < D_den := Finset.prod_pos fun e _ => (P₀.coeff e).pos
  let P₁ : MvPolynomial (Fin 3) ℤ :=
    ∑ e ∈ P₀.support, MvPolynomial.monomial e ((P₀.coeff e).num * ((D_den / (P₀.coeff e).den : ℕ) : ℤ))
  have hP₁_map : P₁.map (Int.castRingHom ℚ) = MvPolynomial.C (D_den : ℚ) * P₀ := by
    dsimp only [P₁]
    rw [map_sum]
    conv_rhs => rw [P₀.as_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [MvPolynomial.map_monomial, MvPolynomial.C_mul_monomial]
    congr 1
    have hdvd : (P₀.coeff e).den ∣ D_den := Finset.dvd_prod_of_mem _ he
    have hmul : ((D_den / (P₀.coeff e).den : ℕ) : ℚ) * ((P₀.coeff e).den : ℚ) = (D_den : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hrat : ((P₀.coeff e).num : ℚ) = P₀.coeff e * ((P₀.coeff e).den : ℚ) :=
      (Rat.mul_den_eq_num (P₀.coeff e)).symm
    change (((P₀.coeff e).num * ((D_den / (P₀.coeff e).den : ℕ) : ℤ) : ℤ) : ℚ) = (D_den : ℚ) * P₀.coeff e
    push_cast
    rw [hrat]
    calc P₀.coeff e * ((P₀.coeff e).den : ℚ) * ((D_den / (P₀.coeff e).den : ℕ) : ℚ)
        = P₀.coeff e * (((D_den / (P₀.coeff e).den : ℕ) : ℚ) * ((P₀.coeff e).den : ℚ)) := by ring
      _ = P₀.coeff e * (D_den : ℚ) := by rw [hmul]
      _ = (D_den : ℚ) * P₀.coeff e := by ring
  have hP₁_ne : P₁ ≠ 0 := by
    intro h0
    have h1 := hP₁_map; rw [h0, map_zero] at h1
    have hCne : (MvPolynomial.C (D_den : ℚ) : MvPolynomial (Fin 3) ℚ) ≠ 0 := fun hC =>
      (Nat.cast_ne_zero.mpr hD_pos.ne') (MvPolynomial.C_eq_zero.mp hC)
    exact mul_ne_zero hCne hP₀_ne h1.symm
  have hP₁_van : MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => (ωR i : ℂ)) P₁ = 0 := by
    have hR : MvPolynomial.eval₂ (Int.castRingHom ℝ) ωR P₁ = 0 := by
      have h1 : MvPolynomial.eval₂ (Int.castRingHom ℝ) ωR P₁ =
          MvPolynomial.aeval ωR (P₁.map (Int.castRingHom ℚ)) := by
        rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
        congr 1
      rw [h1, hP₁_map, map_mul, hP₀_van, mul_zero]
    have hC : MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => (ωR i : ℂ)) P₁ =
        ((MvPolynomial.eval₂ (Int.castRingHom ℝ) ωR P₁ : ℝ) : ℂ) := by
      have hcomp : Complex.ofRealHom.comp (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) ωR) =
          MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (fun i => (ωR i : ℂ)) := by
        apply MvPolynomial.ringHom_ext <;> simp
      exact (RingHom.congr_fun hcomp P₁).symm
    rw [hC, hR, Complex.ofReal_zero]
  -- 3. Homogenize `P₁` to `H₁ := homog3 P₁` and extract an irreducible factor `P` vanishing at `ω`!
  set H₁ : MvPolynomial (Fin 4) ℤ := homog3 P₁
  have hH₁_hom : H₁.IsHomogeneous P₁.totalDegree := homog3_isHomogeneous P₁
  have hH₁_ne : H₁ ≠ 0 := fun h0 => hP₁_ne (by
    have h := dehomogR_homog3 P₁; change dehomogR ℤ H₁ = P₁ at h; rw [h0, map_zero] at h; exact h.symm)
  have hH₁_van : MvPolynomial.eval₂ (Int.castRingHom ℂ) ω H₁ = 0 := by
    have hev : MvPolynomial.eval₂ (Int.castRingHom ℂ) ω H₁ =
        MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => (ωR i : ℂ)) (dehomogR ℤ H₁) := by
      have hcomp : (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (fun i => (ωR i : ℂ))).comp (dehomogR ℤ).toRingHom =
          MvPolynomial.eval₂Hom (Int.castRingHom ℂ) ω := by
        apply MvPolynomial.ringHom_ext
        · intro n; simp
        · intro k; refine Fin.cases ?_ (fun i => ?_) k <;> simp [ω]
      exact (RingHom.congr_fun hcomp H₁).symm
    rw [hev, dehomogR_homog3, hP₁_van]
  -- By `WfDvdMonoid.induction_on_irreducible`, find an irreducible homogeneous factor `P` of `H₁` vanishing at `ω`!
  have hex_irred : ∀ (G : MvPolynomial (Fin 4) ℤ) (dG : ℕ), G ≠ 0 → G.IsHomogeneous dG →
      MvPolynomial.eval₂ (Int.castRingHom ℂ) ω G = 0 →
      ∃ (P : MvPolynomial (Fin 4) ℤ) (dP : ℕ), Irreducible P ∧ P.IsHomogeneous dP ∧
        MvPolynomial.eval₂ (Int.castRingHom ℂ) ω P = 0 := by
    intro G
    refine WfDvdMonoid.induction_on_irreducible G
      (fun dG h0 _ _ => (h0 rfl).elim)
      (fun u hu dG _ _ hvan => ?_)
      (fun a b hb hirr ih dG hne hhom hvan => ?_)
    · -- Unit `u` cannot vanish at `ω`!
      obtain ⟨v, hv⟩ := hu.exists_right_inv
      have h1 := congrArg (MvPolynomial.eval₂ (Int.castRingHom ℂ) ω) hv
      rw [MvPolynomial.eval₂_mul, hvan, zero_mul, MvPolynomial.eval₂_one] at h1
      exact (zero_ne_one h1).elim
    · obtain ⟨db, da, hdb, hda, _⟩ := isWeightedHomogeneous_of_mul hne hhom
      rw [MvPolynomial.eval₂_mul] at hvan
      rcases mul_eq_zero.mp hvan with hb0 | ha0
      · exact ⟨b, db, hirr, hdb, hb0⟩
      · exact ih da hb hda ha0
  obtain ⟨P, dP, hP_irr, hP_hom, hP_van⟩ := hex_irred H₁ P₁.totalDegree hH₁_ne hH₁_hom hH₁_van
  -- 4. Build `𝔭 := Ideal.span {P}` and verify `AdmissiblePrime 𝔭`!
  let 𝔭 : Ideal (MvPolynomial (Fin 4) ℤ) := Ideal.span {P}
  have hP_prime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP_irr
  have h𝔭_prime : 𝔭.IsPrime := (Ideal.span_singleton_prime hP_irr.ne_zero).mpr hP_prime
  have h𝔭_homog : IsHomogIdeal 𝔭 := by
    have hdeg_wt : ∀ f : Fin 4 →₀ ℕ, Finsupp.degree f = (Finsupp.weight 1) f := fun f => by
      rw [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum]
      simp
    intro F hF d
    rw [Ideal.mem_span_singleton] at hF ⊢
    obtain ⟨Q, rfl⟩ := hF
    by_cases hd : dP ≤ d
    · refine ⟨MvPolynomial.homogeneousComponent (d - dP) Q, ?_⟩
      ext e
      rw [MvPolynomial.coeff_homogeneousComponent, hdeg_wt]
      by_cases he : (Finsupp.weight 1) e = d
      · rw [ite_eq_left he, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
        refine Finset.sum_congr rfl fun ab hab => ?_
        by_cases hPa : P.coeff ab.1 = 0
        · simp [hPa]
        · have hw1 : (Finsupp.weight 1) ab.1 = dP := hP_hom hPa
          have hw2 : (Finsupp.weight 1) ab.2 = d - dP := by
            have hadd : ab.1 + ab.2 = e := Finset.mem_antidiagonal.mp hab
            have := congrArg (Finsupp.weight (1 : Fin 4 → ℕ)) hadd
            rw [map_add, hw1, he] at this; omega
          rw [MvPolynomial.coeff_homogeneousComponent, hdeg_wt, ite_eq_left hw2]
      · rw [ite_eq_right he, MvPolynomial.coeff_mul]
        symm
        refine Finset.sum_eq_zero fun ab hab => ?_
        by_cases hPa : P.coeff ab.1 = 0
        · simp [hPa]
        · have hw1 : (Finsupp.weight 1) ab.1 = dP := hP_hom hPa
          rw [MvPolynomial.coeff_homogeneousComponent, hdeg_wt]
          have hne2 : (Finsupp.weight 1) ab.2 ≠ d - dP := by
            intro heq2
            have hadd : ab.1 + ab.2 = e := Finset.mem_antidiagonal.mp hab
            have := congrArg (Finsupp.weight (1 : Fin 4 → ℕ)) hadd
            rw [map_add, hw1, heq2] at this
            exact he (by omega)
          rw [ite_eq_right hne2, mul_zero]
    · refine ⟨0, ?_⟩
      rw [mul_zero]
      ext e
      rw [MvPolynomial.coeff_homogeneousComponent, hdeg_wt, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      split_ifs with he
      · rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun ab hab => ?_
        by_cases hPa : P.coeff ab.1 = 0
        · simp [hPa]
        · have hw1 : (Finsupp.weight 1) ab.1 = dP := hP_hom hPa
          have hadd : ab.1 + ab.2 = e := Finset.mem_antidiagonal.mp hab
          have := congrArg (Finsupp.weight (1 : Fin 4 → ℕ)) hadd
          rw [map_add, hw1, he] at this; omega
      · rfl
  have h𝔭_comapC : ∀ c : ℤ, MvPolynomial.C c ∈ 𝔭 → c = 0 := by
    intro c hc
    rw [Ideal.mem_span_singleton] at hc
    obtain ⟨Q, hQ⟩ := hc
    have h1 := congrArg (MvPolynomial.eval₂ (Int.castRingHom ℂ) ω) hQ
    rw [MvPolynomial.eval₂_C, MvPolynomial.eval₂_mul, hP_van, zero_mul] at h1
    simpa using h1
  have h𝔭_X0 : MvPolynomial.X 0 ∉ 𝔭 := by
    intro hX0
    rw [Ideal.mem_span_singleton] at hX0
    obtain ⟨Q, hQ⟩ := hX0
    have h1 := congrArg (MvPolynomial.eval₂ (Int.castRingHom ℂ) ω) hQ
    rw [MvPolynomial.eval₂_X, MvPolynomial.eval₂_mul, hP_van, zero_mul] at h1
    simp [ω] at h1
  have h𝔭 : AdmissiblePrime 𝔭 := ⟨h𝔭_prime, h𝔭_homog, h𝔭_comapC, h𝔭_X0⟩
  have h𝔭_ne_bot : 𝔭 ≠ ⊥ := by
    intro hbot
    have hmem : P ∈ 𝔭 := Ideal.subset_span (Set.mem_singleton P)
    rw [hbot, Ideal.mem_bot] at hmem
    exact hP_irr.ne_zero hmem
  obtain ⟨m, _, hdim⟩ := exists_hasDim h𝔭
  have hm_lt3 : m < 3 := hasDim_lt_three_of_ne_bot h𝔭 h𝔭_ne_bot hdim
  refine ⟨𝔭, h𝔭, m, by omega, hdim, fun _ H _ hH => ?_⟩
  rw [Ideal.mem_span_singleton] at hH
  obtain ⟨Q, rfl⟩ := hH
  rw [MvPolynomial.eval₂_mul, hP_van, zero_mul]

end InitialPrime

section LogBezoutWrappers

/-- Height `log(chowNorm h𝔭 hdim) ≥ 0`. -/
noncomputable def chowHeight {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m) : ℝ :=
  Real.log (chowNorm h𝔭 hdim)

/-- Combined degree-height size `t(𝔭) := chowDeg + chowHeight ≥ 1`. -/
noncomputable def chowSize {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m) : ℝ :=
  (chowDeg h𝔭 hdim : ℝ) + chowHeight h𝔭 hdim

/-- Logarithmic archimedean valuation `V(𝔭) := - log(chowSkewNorm ω h𝔭 hdim)`. -/
noncomputable def chowVal (ω : Fin 4 → ℂ) {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m) : ℝ :=
  -Real.log (chowSkewNorm ω h𝔭 hdim)

lemma chowHeight_nonneg {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m) :
    0 ≤ chowHeight h𝔭 hdim :=
  Real.log_nonneg (chowNorm_ge_one h𝔭 hdim)

lemma chowSize_ge_deg {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m) :
    (chowDeg h𝔭 hdim : ℝ) ≤ chowSize h𝔭 hdim := by
  dsimp only [chowSize]; linarith [chowHeight_nonneg h𝔭 hdim]

lemma chowSize_ge_one {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)}
    (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hdim : HasDim h𝔭 m) :
    1 ≤ chowSize h𝔭 hdim := by
  have hd : (1 : ℝ) ≤ (chowDeg h𝔭 hdim : ℝ) := by exact_mod_cast chowDeg_pos h𝔭 hdim
  exact hd.trans (chowSize_ge_deg h𝔭 hdim)

lemma log_factorial_le (n : ℕ) : Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log ((n : ℝ) + 2) := by
  have h1 : (n.factorial : ℝ) ≤ ((n : ℝ) + 2) ^ n := by
    have hnat : n.factorial ≤ (n + 2) ^ n :=
      (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (by omega) n)
    exact_mod_cast hnat
  calc Real.log (n.factorial : ℝ)
      ≤ Real.log (((n : ℝ) + 2) ^ n) := Real.log_le_log (by exact_mod_cast Nat.factorial_pos n) h1
    _ = (n : ℝ) * Real.log ((n : ℝ) + 2) := Real.log_pow _ _

/-- Universal constant `K_ω := 400 + 20 * log (3 * vecNorm ω)` absorbing all combinatorial factors
for `m ≤ 2`. -/
noncomputable def logConst (ω : Fin 4 → ℂ) : ℝ :=
  400 + 20 * Real.log (3 * vecNorm ω)

lemma logConst_ge_400 {ω : Fin 4 → ℂ} (hω0 : ω 0 = 1) : 400 ≤ logConst ω := by
  have h1 : 1 ≤ vecNorm ω := by have := norm_coord_le_vecNorm ω 0; rwa [hω0, norm_one] at this
  have hlog : 0 ≤ Real.log (3 * vecNorm ω) := Real.log_nonneg (by linarith)
  dsimp only [logConst]; linarith

/-- Log-form ideal-membership upper bound on `V(𝔭) / t(𝔭)` when `B ∈ 𝔭` (`m ≤ 2`). -/
lemma log_chowVal_div_size_le_of_mem {ω : Fin 4 → ℂ} (hω0 : ω 0 = 1)
    {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)} (h𝔭 : AdmissiblePrime 𝔭) {m : ℕ} (hm : m ≤ 2) (hdim : HasDim h𝔭 m)
    {DB : ℕ} (hDB : 1 ≤ DB) {B : MvPolynomial (Fin 4) ℤ} (hB_hom : B.IsHomogeneous DB)
    (hB_mem : B ∈ 𝔭) {T M : ℝ} (hT : 2 ≤ T) (hM : 0 ≤ M)
    (hB_size : (DB : ℝ) + Real.log (l1Norm (B.map (Int.castRingHom ℂ))) ≤ T)
    (hB_lo : Real.exp (-7 * M) ≤ ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) ω B‖) :
    0 < chowSkewNorm ω h𝔭 hdim ∧
    chowVal ω h𝔭 hdim / chowSize h𝔭 hdim ≤ 7 * M + logConst ω * (T + Real.log (chowSize h𝔭 hdim + 2)) := by
  have hω_ge1 : 1 ≤ vecNorm ω := by have := norm_coord_le_vecNorm ω 0; rwa [hω0, norm_one] at this
  have hω_pos : 0 < vecNorm ω := lt_of_lt_of_le zero_lt_one hω_ge1
  have hB_ne : MvPolynomial.eval₂ (Int.castRingHom ℂ) ω B ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hB_lo; linarith [Real.exp_pos (-7 * M)]
  have hB0 : B ≠ 0 := fun h0 => hB_ne (by rw [h0, MvPolynomial.eval₂_zero])
  set BC := B.map (Int.castRingHom ℂ)
  have hBC_ge1 : 1 ≤ l1Norm BC := l1Norm_ge_one_of_int_ne_zero hB0
  have hBC_pos : 0 < l1Norm BC := lt_of_lt_of_le zero_lt_one hBC_ge1
  set d := chowDeg h𝔭 hdim
  have hd1 : 1 ≤ d := chowDeg_pos h𝔭 hdim
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  set δ_B := ‖MvPolynomial.eval ω BC‖ / (Real.sqrt 2 * (DB : ℝ) * l1Norm BC * (vecNorm ω) ^ DB)
  have hBω_eq : MvPolynomial.eval ω BC = MvPolynomial.eval₂ (Int.castRingHom ℂ) ω B := by
    dsimp only [BC]; rw [MvPolynomial.eval_map]
  have hδ_pos : 0 < δ_B := by
    dsimp only [δ_B]; rw [hBω_eq]; have : 0 < ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) ω B‖ :=
      lt_of_lt_of_le (Real.exp_pos _) hB_lo
    positivity
  obtain ⟨hmain, hskew_pos⟩ := chowSkewNorm_ge_of_mem hω0 h𝔭 hdim hDB hB_hom hB_mem hB_ne
  refine ⟨hskew_pos, ?_⟩
  -- Take `log` of `hmain`!
  have hLHS_pos : 0 < chowNorm h𝔭 hdim * δ_B ^ d :=
    mul_pos (lt_of_lt_of_le zero_lt_one (chowNorm_ge_one h𝔭 hdim)) (pow_pos hδ_pos d)
  have hlog := Real.log_le_log hLHS_pos hmain
  set C1 : ℝ := (((2 ^ (4 * (m + 1)) * (4 * (m + 1)) * ((2 * m + 1) * d + 1)) ^ ((2 * m + 1) * d) : ℕ) : ℝ)
  set C2 : ℝ := (2 : ℝ) ^ ((m + 2) * d)
  set C3 : ℝ := ((m + 1) * (d : ℝ) + 1) ^ (6 * m + 4)
  set C4 : ℝ := Real.sqrt (d.factorial : ℝ)
  have hC1_pos : 0 < C1 := by dsimp only [C1]; positivity
  have hC2_pos : 0 < C2 := by dsimp only [C2]; positivity
  have hC3_pos : 0 < C3 := by dsimp only [C3]; positivity
  have hC4_pos : 0 < C4 := Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos d)
  rw [Real.log_mul (lt_of_lt_of_le zero_lt_one (chowNorm_ge_one h𝔭 hdim)).ne' (pow_pos hδ_pos d).ne',
    Real.log_pow,
    Real.log_mul (by positivity) hskew_pos.ne',
    Real.log_mul (by positivity) hC4_pos.ne',
    Real.log_mul (by positivity) hC3_pos.ne',
    Real.log_mul hC1_pos.ne' hC2_pos.ne'] at hlog
  -- Bound `- log δ_B ≤ 7 M + (2 + log (3 W)) * T`
  have hneg_log_δ : -Real.log δ_B ≤ 7 * M + (2 + Real.log (3 * vecNorm ω)) * T := by
    have hBω_pos : 0 < ‖MvPolynomial.eval ω BC‖ := by
      rw [hBω_eq]; exact lt_of_lt_of_le (Real.exp_pos _) hB_lo
    have hlog_Bω : -7 * M ≤ Real.log ‖MvPolynomial.eval ω BC‖ := by
      rw [hBω_eq]; exact (Real.log_exp (-7 * M)) ▸ Real.log_le_log (Real.exp_pos _) hB_lo
    have hden_pos : 0 < Real.sqrt 2 * (DB : ℝ) * l1Norm BC * (vecNorm ω) ^ DB := by positivity
    rw [show δ_B = ‖MvPolynomial.eval ω BC‖ / (Real.sqrt 2 * (DB : ℝ) * l1Norm BC * (vecNorm ω) ^ DB) from rfl,
      Real.log_div hBω_pos.ne' hden_pos.ne',
      Real.log_mul (by positivity) (pow_pos hω_pos DB).ne',
      Real.log_mul (by positivity) hBC_pos.ne',
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    have hlog_rt2 : Real.log (Real.sqrt 2) ≤ 1 := by
      have h1 : Real.sqrt 2 ≤ Real.exp 1 := by
        have h2 : (2 : ℝ) ≤ (Real.exp 1) ^ 2 := by
          have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          nlinarith
        calc Real.sqrt 2 ≤ Real.sqrt ((Real.exp 1) ^ 2) := Real.sqrt_le_sqrt h2
          _ = Real.exp 1 := Real.sqrt_sq (Real.exp_pos 1).le
      exact (Real.log_le_log (by positivity) h1).trans (by rw [Real.log_exp])
    have hlog_DB : Real.log (DB : ℝ) ≤ (DB : ℝ) := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hlog_W : Real.log (vecNorm ω) ≤ Real.log (3 * vecNorm ω) :=
      Real.log_le_log hω_pos (by linarith)
    have hDB_le_T : (DB : ℝ) ≤ T := by linarith [Real.log_nonneg hBC_ge1]
    have hlogW_nn : 0 ≤ Real.log (3 * vecNorm ω) := Real.log_nonneg (by linarith)
    have hDB_logW : (DB : ℝ) * Real.log (vecNorm ω) ≤ T * Real.log (3 * vecNorm ω) :=
      mul_le_mul hDB_le_T hlog_W (Real.log_nonneg hω_ge1) (by linarith)
    linarith
  -- Bound `log C1 + log C2 + log C3 + log C4 ≤ 350 * d * log (d + 2)`!
  have hlogd2 : 1 ≤ Real.log ((d : ℝ) + 2) := by
    have h3 : Real.exp 1 ≤ (d : ℝ) + 2 := by
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      linarith
    exact (Real.log_exp 1) ▸ Real.log_le_log (Real.exp_pos 1) h3
  have hC1_log : Real.log C1 ≤ 150 * (d : ℝ) * Real.log ((d : ℝ) + 2) := by
    dsimp only [C1]
    rw [Nat.cast_pow, Real.log_pow]
    have hm1 : 2 ^ (4 * (m + 1)) * (4 * (m + 1)) ≤ 2 ^ 12 * 12 := by
      have h1 : 4 * (m + 1) ≤ 12 := by omega
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h1) h1
    have hm2 : (2 * m + 1) * d + 1 ≤ 6 * (d + 2) := by
      have h1 : (2 * m + 1) * d ≤ 5 * d := Nat.mul_le_mul_right d (by omega)
      omega
    have hbase_le : ((2 ^ (4 * (m + 1)) * (4 * (m + 1)) * ((2 * m + 1) * d + 1) : ℕ) : ℝ) ≤
        ((d : ℝ) + 2) ^ (18 : ℕ) := by
      have h3d : 3 ≤ d + 2 := by omega
      have hpow : 2 ^ 12 * 12 * 6 ≤ 3 ^ 17 := by norm_num
      have hnat : 2 ^ (4 * (m + 1)) * (4 * (m + 1)) * ((2 * m + 1) * d + 1) ≤ (d + 2) ^ 18 := by
        calc 2 ^ (4 * (m + 1)) * (4 * (m + 1)) * ((2 * m + 1) * d + 1)
            ≤ (2 ^ 12 * 12) * (6 * (d + 2)) := Nat.mul_le_mul hm1 hm2
          _ = (2 ^ 12 * 12 * 6) * (d + 2) := by ring
          _ ≤ 3 ^ 17 * (d + 2) := Nat.mul_le_mul_right _ hpow
          _ ≤ (d + 2) ^ 17 * (d + 2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h3d 17)
          _ = (d + 2) ^ 18 := by ring
      exact_mod_cast hnat
    have hlog_base : Real.log ((2 ^ (4 * (m + 1)) * (4 * (m + 1)) * ((2 * m + 1) * d + 1) : ℕ) : ℝ) ≤
        18 * Real.log ((d : ℝ) + 2) := by
      refine (Real.log_le_log (by positivity) hbase_le).trans ?_
      rw [Real.log_pow]; norm_num
    have hexp_le : (((2 * m + 1) * d : ℕ) : ℝ) ≤ 5 * (d : ℝ) := by
      have : (2 * m + 1) * d ≤ 5 * d := Nat.mul_le_mul_right d (by omega)
      exact_mod_cast this
    have h1 := mul_le_mul hexp_le hlog_base (Real.log_nonneg (by
      have hpos : 0 < 2 ^ (4 * (m + 1)) * (4 * (m + 1)) * ((2 * m + 1) * d + 1) := by positivity
      exact_mod_cast Nat.succ_le_of_lt hpos)) (by positivity)
    have hnn : 0 ≤ (d : ℝ) * Real.log ((d : ℝ) + 2) := by positivity
    linarith [show 5 * (d : ℝ) * (18 * Real.log ((d : ℝ) + 2)) = 90 * ((d : ℝ) * Real.log ((d : ℝ) + 2)) by ring]
  have hC2_log : Real.log C2 ≤ 4 * (d : ℝ) * Real.log ((d : ℝ) + 2) := by
    dsimp only [C2]; rw [Real.log_pow]
    have hlog2 : Real.log 2 ≤ Real.log ((d : ℝ) + 2) := Real.log_le_log (by norm_num) (by linarith)
    have hexp : (((m + 2) * d : ℕ) : ℝ) ≤ 4 * (d : ℝ) := by
      have : (m + 2) * d ≤ 4 * d := Nat.mul_le_mul_right d (by omega)
      exact_mod_cast this
    have := mul_le_mul hexp hlog2 (Real.log_nonneg (by norm_num)) (by positivity)
    linarith
  have hC3_log : Real.log C3 ≤ 50 * (d : ℝ) * Real.log ((d : ℝ) + 2) := by
    dsimp only [C3]; rw [Real.log_pow]
    have hbase : (m + 1 : ℝ) * (d : ℝ) + 1 ≤ ((d : ℝ) + 2) ^ (2 : ℕ) := by
      have hmR : (m : ℝ) ≤ 2 := by exact_mod_cast hm
      nlinarith
    have hlog_b : Real.log ((m + 1 : ℝ) * (d : ℝ) + 1) ≤ 2 * Real.log ((d : ℝ) + 2) := by
      refine (Real.log_le_log (by positivity) hbase).trans ?_
      rw [Real.log_pow]; norm_num
    have hexp : ((6 * m + 4 : ℕ) : ℝ) ≤ 16 * (d : ℝ) := by
      have hm16 : 6 * m + 4 ≤ 16 := by omega
      have : 6 * m + 4 ≤ 16 * d := hm16.trans (Nat.le_mul_of_pos_right 16 hd1)
      exact_mod_cast this
    have h1 := mul_le_mul hexp hlog_b (Real.log_nonneg (by nlinarith)) (by positivity)
    have hnn : 0 ≤ (d : ℝ) * Real.log ((d : ℝ) + 2) := by positivity
    linarith [show 16 * (d : ℝ) * (2 * Real.log ((d : ℝ) + 2)) = 32 * ((d : ℝ) * Real.log ((d : ℝ) + 2)) by ring]
  have hC4_log : Real.log C4 ≤ (d : ℝ) * Real.log ((d : ℝ) + 2) := by
    dsimp only [C4]; rw [Real.log_sqrt (Nat.cast_nonneg _)]
    have h1 := log_factorial_le d
    have hnn : 0 ≤ (d : ℝ) * Real.log ((d : ℝ) + 2) := by positivity
    linarith
  -- Assemble bound on `chowVal ω h𝔭 hdim` and divide by `chowSize h𝔭 hdim ≥ d ≥ 1`!
  have hVal_le : chowVal ω h𝔭 hdim ≤
      (d : ℝ) * (7 * M + (2 + Real.log (3 * vecNorm ω)) * T) +
      205 * (d : ℝ) * Real.log ((d : ℝ) + 2) := by
    have hV : chowVal ω h𝔭 hdim = -Real.log (chowSkewNorm ω h𝔭 hdim) := rfl
    have hH : 0 ≤ Real.log (chowNorm h𝔭 hdim) := chowHeight_nonneg h𝔭 hdim
    have hmulδ : (d : ℝ) * (-Real.log δ_B) ≤ (d : ℝ) * (7 * M + (2 + Real.log (3 * vecNorm ω)) * T) :=
      mul_le_mul_of_nonneg_left hneg_log_δ (by positivity)
    linarith
  have ht_pos : 0 < chowSize h𝔭 hdim := lt_of_lt_of_le zero_lt_one (chowSize_ge_one h𝔭 hdim)
  have hd_le_t : (d : ℝ) ≤ chowSize h𝔭 hdim := chowSize_ge_deg h𝔭 hdim
  have hlog_dt : Real.log ((d : ℝ) + 2) ≤ Real.log (chowSize h𝔭 hdim + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [div_le_iff₀ ht_pos]
  have hRHS_ge : (d : ℝ) * (7 * M + (2 + Real.log (3 * vecNorm ω)) * T + 205 * Real.log ((d : ℝ) + 2)) ≤
      (7 * M + logConst ω * (T + Real.log (chowSize h𝔭 hdim + 2))) * chowSize h𝔭 hdim := by
    have hinner : 7 * M + (2 + Real.log (3 * vecNorm ω)) * T + 205 * Real.log ((d : ℝ) + 2) ≤
        7 * M + logConst ω * (T + Real.log (chowSize h𝔭 hdim + 2)) := by
      have hlogW_nn : 0 ≤ Real.log (3 * vecNorm ω) := Real.log_nonneg (by linarith)
      have hlogt_nn : 0 ≤ Real.log (chowSize h𝔭 hdim + 2) := le_trans (by linarith) hlog_dt
      dsimp only [logConst]
      nlinarith
    have hnn : 0 ≤ 7 * M + (2 + Real.log (3 * vecNorm ω)) * T + 205 * Real.log ((d : ℝ) + 2) := by
      have hlogW_nn : 0 ≤ Real.log (3 * vecNorm ω) := Real.log_nonneg (by linarith)
      nlinarith
    calc (d : ℝ) * (7 * M + (2 + Real.log (3 * vecNorm ω)) * T + 205 * Real.log ((d : ℝ) + 2))
        ≤ chowSize h𝔭 hdim * (7 * M + logConst ω * (T + Real.log (chowSize h𝔭 hdim + 2))) :=
          mul_le_mul hd_le_t hinner hnn ht_pos.le
      _ = _ := by ring
  linarith

/-- Helper: log of combinatorial Bézout overhead for `m ≤ 2`, `d ≥ 1`, `D ≥ 1`, `t = d + H ≥ d`, `T ≥ 2`. -/
private lemma log_bezout_overhead_le {ω : Fin 4 → ℂ} (hω0 : ω 0 = 1)
    {m d D : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ 2) (hd : 1 ≤ d) (hD : 1 ≤ D)
    {H NQ T : ℝ} (hH : 0 ≤ H) (hNQ : 1 ≤ NQ) (hT : 2 ≤ T)
    (hQ_size : (D : ℝ) + Real.log NQ ≤ T) :
    let t := (d : ℝ) + H
    let TD := m * (d * D)
    (d : ℝ) * (D : ℝ) +
    Real.log ((((2 ^ (6 * m) * (6 * m) * (TD + 1)) ^ TD : ℕ) : ℝ)) +
    Real.log ((TD + 1 : ℝ) ^ (6 * m)) +
    (d : ℝ) * Real.log (2 * Real.sqrt 2 * (D : ℝ) * NQ) +
    (D : ℝ) * Real.log (Real.sqrt (d.factorial : ℝ)) +
    (D : ℝ) * ((m : ℝ) * (d : ℝ) * Real.log (3 * vecNorm ω) + H) +
    (d : ℝ) * Real.log 2 ≤
      logConst ω * t * T * Real.log (t * T + 2) := by
  intro t TD
  have hω1 : 1 ≤ vecNorm ω := by have := norm_coord_le_vecNorm ω 0; rwa [hω0, norm_one] at this
  have hlogW : 0 ≤ Real.log (3 * vecNorm ω) := Real.log_nonneg (by linarith)
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hDR : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have ht1 : 1 ≤ t := by dsimp only [t]; linarith
  have hdt : (d : ℝ) ≤ t := by dsimp only [t]; linarith
  have hHt : H ≤ t := by dsimp only [t]; linarith
  have hDT : (D : ℝ) ≤ T := by linarith [Real.log_nonneg hNQ]
  have htT_ge2 : 2 ≤ t * T := by nlinarith
  have hlogtT : 1 ≤ Real.log (t * T + 2) := by
    have h4 : Real.exp 1 ≤ t * T + 2 := lt_trans Real.exp_one_lt_d9 (by linarith) |>.le
    exact (Real.log_exp 1) ▸ Real.log_le_log (Real.exp_pos 1) h4
  have hL_nn : 0 ≤ t * T * Real.log (t * T + 2) := by positivity
  have hTD_le : (TD : ℝ) ≤ 2 * (t * T) := by
    have hmR : (m : ℝ) ≤ 2 := by exact_mod_cast hm2
    have hdD : (d : ℝ) * (D : ℝ) ≤ t * T := mul_le_mul hdt hDT (by positivity) (by positivity)
    have hcast : (TD : ℝ) = (m : ℝ) * ((d : ℝ) * (D : ℝ)) := by dsimp only [TD]; push_cast; ring
    rw [hcast]; nlinarith
  have hTD1_le : (TD : ℝ) + 1 ≤ 2 * (t * T + 2) := by linarith
  -- 1. `log((2^(6m) * 6m * (TD+1))^TD) ≤ 20 * t * T * log(t*T+2)`
  have h1 : Real.log ((((2 ^ (6 * m) * (6 * m) * (TD + 1)) ^ TD : ℕ) : ℝ)) ≤
      20 * (t * T * Real.log (t * T + 2)) := by
    rw [Nat.cast_pow, Real.log_pow]
    have hcm : 2 ^ (6 * m) * (6 * m) ≤ 2 ^ 12 * 12 := by
      have h6 : 6 * m ≤ 12 := by omega
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h6) h6
    have hcmR : ((2 ^ (6 * m) * (6 * m) : ℕ) : ℝ) ≤ 49152 := by
      have : 2 ^ (6 * m) * (6 * m) ≤ 49152 := hcm.trans (by norm_num)
      exact_mod_cast this
    have hbase : (((2 ^ (6 * m) * (6 * m) * (TD + 1) : ℕ) : ℝ)) ≤ (t * T + 2) ^ (10 : ℕ) := by
      have h4pow : (49152 : ℝ) * 2 ≤ (t * T + 2) ^ (9 : ℕ) := by
        have h4 : (4 : ℝ) ≤ t * T + 2 := by linarith
        calc (49152 : ℝ) * 2 ≤ (4 : ℝ) ^ (9 : ℕ) := by norm_num
          _ ≤ (t * T + 2) ^ (9 : ℕ) := pow_le_pow_left₀ (by norm_num) h4 9
      push_cast
      calc (2 : ℝ) ^ (6 * m) * (6 * (m : ℝ)) * ((TD : ℝ) + 1)
          ≤ 49152 * (2 * (t * T + 2)) := by
            have hcast : ((2 ^ (6 * m) * (6 * m) : ℕ) : ℝ) = (2 : ℝ) ^ (6 * m) * (6 * (m : ℝ)) := by push_cast; ring
            rw [← hcast]
            exact mul_le_mul hcmR hTD1_le (by positivity) (by norm_num)
        _ = (49152 * 2) * (t * T + 2) := by ring
        _ ≤ (t * T + 2) ^ (9 : ℕ) * (t * T + 2) := mul_le_mul_of_nonneg_right h4pow (by linarith)
        _ = (t * T + 2) ^ (10 : ℕ) := by ring
    have hlogb : Real.log (((2 ^ (6 * m) * (6 * m) * (TD + 1) : ℕ) : ℝ)) ≤ 10 * Real.log (t * T + 2) := by
      refine (Real.log_le_log (by positivity) hbase).trans ?_
      rw [Real.log_pow]; norm_num
    have hmul := mul_le_mul hTD_le hlogb (Real.log_nonneg (by
      have hpos : 0 < 2 ^ (6 * m) * (6 * m) * (TD + 1) := by positivity
      exact_mod_cast Nat.succ_le_of_lt hpos)) (by positivity)
    linarith [show 2 * (t * T) * (10 * Real.log (t * T + 2)) = 20 * (t * T * Real.log (t * T + 2)) by ring]
  -- 2. `log((TD+1)^(6m)) ≤ 12 * t * T * log(t*T+2)`
  have h2 : Real.log ((TD + 1 : ℝ) ^ (6 * m)) ≤ 12 * (t * T * Real.log (t * T + 2)) := by
    rw [Real.log_pow]
    have hsq : (TD : ℝ) + 1 ≤ (t * T + 2) ^ (2 : ℕ) := by nlinarith
    have hlogb : Real.log ((TD : ℝ) + 1) ≤ 2 * Real.log (t * T + 2) := by
      refine (Real.log_le_log (by positivity) hsq).trans ?_
      rw [Real.log_pow]; norm_num
    have hexp : ((6 * m : ℕ) : ℝ) ≤ 6 * (t * T) := by
      have h6nat : 6 * m ≤ 12 := by omega
      have h6R : ((6 * m : ℕ) : ℝ) ≤ 12 := by exact_mod_cast h6nat
      linarith
    have hmul := mul_le_mul hexp hlogb (Real.log_nonneg (by linarith)) (by positivity)
    linarith [show 6 * (t * T) * (2 * Real.log (t * T + 2)) = 12 * (t * T * Real.log (t * T + 2)) by ring]
  -- 3. `d * log(2 * √2 * D * NQ) ≤ 2 * t * T * log(t*T+2)`
  have h3 : (d : ℝ) * Real.log (2 * Real.sqrt 2 * (D : ℝ) * NQ) ≤ 2 * (t * T * Real.log (t * T + 2)) := by
    have hlog2rt : Real.log (2 * Real.sqrt 2) ≤ 2 := by
      have hsq : (2 * Real.sqrt 2) ^ 2 ≤ (Real.exp 2) ^ 2 := by
        have he : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
        have hr : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith
      have hle : 2 * Real.sqrt 2 ≤ Real.exp 2 := by nlinarith [Real.sqrt_nonneg 2, Real.exp_pos 2]
      exact (Real.log_le_log (by positivity) hle).trans (by rw [Real.log_exp])
    have hlogD : Real.log (D : ℝ) ≤ (D : ℝ) := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hlogprod : Real.log (2 * Real.sqrt 2 * (D : ℝ) * NQ) ≤ 2 * T := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
      linarith
    have h1 := mul_le_mul hdt hlogprod (Real.log_nonneg (by
      have hrt : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      have hDNQ : 1 ≤ (D : ℝ) * NQ := one_mul (1 : ℝ) ▸ mul_le_mul hDR hNQ zero_le_one (by positivity)
      have h2rt : 1 ≤ 2 * Real.sqrt 2 := by linarith
      nlinarith)) (by positivity)
    have h2 : 2 * (t * T) ≤ 2 * (t * T * Real.log (t * T + 2)) := by nlinarith
    linarith
  -- 4. `D * log(√(d!)) ≤ t * T * log(t*T+2)`
  have h4 : (D : ℝ) * Real.log (Real.sqrt (d.factorial : ℝ)) ≤ t * T * Real.log (t * T + 2) := by
    rw [Real.log_sqrt (Nat.cast_nonneg _)]
    have hfac := log_factorial_le d
    have hlogd : Real.log ((d : ℝ) + 2) ≤ Real.log (t * T + 2) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have hfac2 : (1 / 2 : ℝ) * Real.log (d.factorial : ℝ) ≤ t * Real.log (t * T + 2) := by
      have h1 : (d : ℝ) * Real.log ((d : ℝ) + 2) ≤ t * Real.log (t * T + 2) :=
        mul_le_mul hdt hlogd (Real.log_nonneg (by linarith)) (by positivity)
      have hnn : 0 ≤ Real.log (d.factorial : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.factorial_pos d)
      linarith
    have hmul := mul_le_mul hDT hfac2 (by
      have := Real.log_nonneg (show (1 : ℝ) ≤ (d.factorial : ℝ) by exact_mod_cast Nat.factorial_pos d)
      linarith) (by positivity)
    linarith [show T * (t * Real.log (t * T + 2)) = t * T * Real.log (t * T + 2) by ring]
  -- 5. `D * (m * d * log(3 W) + H) ≤ (1 + 2 * log(3 W)) * t * T * log(t*T+2)`
  have h5 : (D : ℝ) * ((m : ℝ) * (d : ℝ) * Real.log (3 * vecNorm ω) + H) ≤
      (1 + 2 * Real.log (3 * vecNorm ω)) * (t * T * Real.log (t * T + 2)) := by
    have hmR : (m : ℝ) ≤ 2 := by exact_mod_cast hm2
    have hinner : (m : ℝ) * (d : ℝ) * Real.log (3 * vecNorm ω) + H ≤ t * (1 + 2 * Real.log (3 * vecNorm ω)) := by
      have hmd : (m : ℝ) * (d : ℝ) ≤ 2 * t := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right hmd hlogW
      linarith
    have hmul := mul_le_mul hDT hinner (by positivity) (by positivity)
    have hscale : T * (t * (1 + 2 * Real.log (3 * vecNorm ω))) ≤
        (1 + 2 * Real.log (3 * vecNorm ω)) * (t * T * Real.log (t * T + 2)) := by
      have hnn : 0 ≤ (1 + 2 * Real.log (3 * vecNorm ω)) * (t * T) := by positivity
      calc T * (t * (1 + 2 * Real.log (3 * vecNorm ω)))
          = (1 + 2 * Real.log (3 * vecNorm ω)) * (t * T) * 1 := by ring
        _ ≤ (1 + 2 * Real.log (3 * vecNorm ω)) * (t * T) * Real.log (t * T + 2) :=
            mul_le_mul_of_nonneg_left hlogtT hnn
        _ = _ := by ring
    exact hmul.trans hscale
  -- 6. `d * D + d * log 2 ≤ 2 * t * T * log(t*T+2)`
  have h6 : (d : ℝ) * (D : ℝ) + (d : ℝ) * Real.log 2 ≤ 2 * (t * T * Real.log (t * T + 2)) := by
    have hdD : (d : ℝ) * (D : ℝ) ≤ t * T := mul_le_mul hdt hDT (by positivity) (by positivity)
    have hlog2 : Real.log 2 ≤ T := le_trans (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)) (by linarith)
    have hd2 : (d : ℝ) * Real.log 2 ≤ t * T := mul_le_mul hdt hlog2 (Real.log_nonneg (by norm_num)) (by positivity)
    nlinarith
  -- Combine all 6 bounds!
  have hconst : 38 + 2 * Real.log (3 * vecNorm ω) ≤ logConst ω := by dsimp only [logConst]; linarith
  have hfin := mul_le_mul_of_nonneg_right hconst hL_nn
  linarith [show logConst ω * t * T * Real.log (t * T + 2) = logConst ω * (t * T * Real.log (t * T + 2)) by ring]

/-- Log-form dimension-0 Bézout bound when `chowSkewNorm = 0`: `5 * M ≤ logConst ω * t(𝔭) * T * log(t(𝔭) * T + 2)`. -/
lemma log_bezout_dim0_zero {ω : Fin 4 → ℂ} (hω0 : ω 0 = 1)
    {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)} (h𝔭 : AdmissiblePrime 𝔭) (hdim : HasDim h𝔭 0)
    (hskew0 : chowSkewNorm ω h𝔭 hdim = 0)
    {D : ℕ} (hD : 1 ≤ D) {Q : MvPolynomial (Fin 4) ℤ} (hQ_hom : Q.IsHomogeneous D) (hQ : Q ∉ 𝔭)
    {T M : ℝ} (hT : 2 ≤ T)
    (hQ_size : (D : ℝ) + Real.log (l1Norm (Q.map (Int.castRingHom ℂ))) ≤ T)
    (hQ_up : ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) ω Q‖ ≤ Real.exp (-5 * M)) :
    5 * M ≤ logConst ω * chowSize h𝔭 hdim * T * Real.log (chowSize h𝔭 hdim * T + 2) := by
  have hω1 : 1 ≤ vecNorm ω := by have := norm_coord_le_vecNorm ω 0; rwa [hω0, norm_one] at this
  have hQ0 : Q ≠ 0 := fun h0 => hQ (h0 ▸ 𝔭.zero_mem)
  set QC := Q.map (Int.castRingHom ℂ)
  have hQC1 : 1 ≤ l1Norm QC := l1Norm_ge_one_of_int_ne_zero hQ0
  have hQC_pos : 0 < l1Norm QC := lt_of_lt_of_le zero_lt_one hQC1
  have hbez := archimedean_bezout_dim0 hω0 h𝔭 hdim hD hQ_hom hQ
  dsimp only at hbez
  rw [hskew0, add_zero] at hbez
  set d := chowDeg h𝔭 hdim
  have hd1 : 1 ≤ d := chowDeg_pos h𝔭 hdim
  have hq0_le : (if l1Norm QC = 0 then (0 : ℝ)
      else min 1 (‖MvPolynomial.eval ω QC‖ / (Real.sqrt 2 * (D : ℝ) * l1Norm QC * (vecNorm ω) ^ D))) ≤
      Real.exp (-5 * M) := by
    rw [ite_eq_right hQC_pos.ne']
    refine (min_le_right _ _).trans ?_
    have hden1 : 1 ≤ Real.sqrt 2 * (D : ℝ) * l1Norm QC * (vecNorm ω) ^ D := by
      have hrt : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      have hDR : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      have hWpow : 1 ≤ (vecNorm ω) ^ D := one_le_pow₀ hω1
      nlinarith [mul_le_mul hrt hDR zero_le_one (by positivity),
        mul_le_mul hQC1 hWpow zero_le_one (by positivity)]
    have hdiv : ‖MvPolynomial.eval ω QC‖ / (Real.sqrt 2 * (D : ℝ) * l1Norm QC * (vecNorm ω) ^ D) ≤
        ‖MvPolynomial.eval ω QC‖ := div_le_self (norm_nonneg _) hden1
    refine hdiv.trans ?_
    simpa [QC, MvPolynomial.eval_map] using hQ_up
  have hC1 : (Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d ≤ (2 * Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d := by
    have hnn : 0 ≤ Real.sqrt 2 * (D : ℝ) * l1Norm QC := by positivity
    exact pow_le_pow_left₀ hnn (by linarith) d
  have hpowN : (chowNorm h𝔭 hdim) ^ (D - 1) * chowNorm h𝔭 hdim = (chowNorm h𝔭 hdim) ^ D := by
    rw [← pow_succ, Nat.sub_add_cancel hD]
  have hmain : (1 : ℝ) ≤ (2 * Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d *
      (Real.sqrt (d.factorial : ℝ)) ^ D * (chowNorm h𝔭 hdim) ^ D * (2 : ℝ) ^ d * Real.exp (-5 * M) := by
    have hstep : (Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d * (Real.sqrt (d.factorial : ℝ)) ^ D *
        (chowNorm h𝔭 hdim) ^ (D - 1) *
        ((2 : ℝ) ^ d * (if l1Norm QC = 0 then (0 : ℝ) else
          min 1 (‖MvPolynomial.eval ω QC‖ / (Real.sqrt 2 * (D : ℝ) * l1Norm QC * (vecNorm ω) ^ D))) *
          chowNorm h𝔭 hdim) ≤
        (2 * Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d * (Real.sqrt (d.factorial : ℝ)) ^ D *
        ((chowNorm h𝔭 hdim) ^ (D - 1) * chowNorm h𝔭 hdim) * (2 : ℝ) ^ d * Real.exp (-5 * M) := by
      have hN_nn : 0 ≤ chowNorm h𝔭 hdim := (lt_of_lt_of_le zero_lt_one (chowNorm_ge_one h𝔭 hdim)).le
      have h1 : (2 : ℝ) ^ d * (if l1Norm QC = 0 then (0 : ℝ) else
          min 1 (‖MvPolynomial.eval ω QC‖ / (Real.sqrt 2 * (D : ℝ) * l1Norm QC * (vecNorm ω) ^ D))) *
          chowNorm h𝔭 hdim ≤ (2 : ℝ) ^ d * Real.exp (-5 * M) * chowNorm h𝔭 hdim :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq0_le (by positivity)) hN_nn
      have h2 := mul_le_mul hC1 h1 (by positivity) (by positivity)
      have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (Real.sqrt (d.factorial : ℝ)) ^ D *
        (chowNorm h𝔭 hdim) ^ (D - 1) by positivity)
      linarith
    rw [hpowN] at hstep
    exact hbez.trans hstep
  have hlog := Real.log_le_log zero_lt_one hmain
  rw [Real.log_one] at hlog
  have hN_pos : 0 < chowNorm h𝔭 hdim := lt_of_lt_of_le zero_lt_one (chowNorm_ge_one h𝔭 hdim)
  have hfac_pos : 0 < Real.sqrt (d.factorial : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos d)
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (pow_pos hN_pos D).ne',
    Real.log_mul (by positivity) (pow_pos hfac_pos D).ne',
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have hov := log_bezout_overhead_le hω0 (m := 1) le_rfl (by norm_num) hd1 hD
    (chowHeight_nonneg h𝔭 hdim) hQC1 hT hQ_size
  dsimp only at hov
  have hnn1 : 0 ≤ Real.log ((((2 ^ (6 * 1) * (6 * 1) * (1 * (d * D) + 1)) ^ (1 * (d * D)) : ℕ) : ℝ)) :=
    Real.log_nonneg (by
      have hpos : 0 < (2 ^ (6 * 1) * (6 * 1) * (1 * (d * D) + 1)) ^ (1 * (d * D)) := by positivity
      exact_mod_cast Nat.succ_le_of_lt hpos)
  have hnn2 : 0 ≤ Real.log (((1 * (d * D) : ℕ) + 1 : ℝ) ^ (6 * 1)) :=
    Real.log_nonneg (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (1 * (d * D))]))
  have hnn3 : 0 ≤ (D : ℝ) * (((1 : ℕ) : ℝ) * (d : ℝ) * Real.log (3 * vecNorm ω)) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))
  have hH_eq : Real.log (chowNorm h𝔭 hdim) = chowHeight h𝔭 hdim := rfl
  have ht_eq : (d : ℝ) + chowHeight h𝔭 hdim = chowSize h𝔭 hdim := rfl
  rw [ht_eq] at hov
  rw [hH_eq] at hlog
  have hDsplit : (D : ℝ) * (((1 : ℕ) : ℝ) * (d : ℝ) * Real.log (3 * vecNorm ω) + chowHeight h𝔭 hdim) =
      (D : ℝ) * (((1 : ℕ) : ℝ) * (d : ℝ) * Real.log (3 * vecNorm ω)) + (D : ℝ) * chowHeight h𝔭 hdim :=
    mul_add _ _ _
  linarith [show (0 : ℝ) ≤ (d : ℝ) * (D : ℝ) by positivity]

/-- Weighted-average pigeonhole: if `∑ e_k * V_k ≥ A > 0` and `∑ e_k * t_k ≤ E` with `e_k ≥ 1`, `t_k > 0`,
then some `k` satisfies `t_k ≤ E` and `A / E ≤ V_k / t_k`. -/
private lemma exists_weighted_avg_ge {n : ℕ} {e : Fin n → ℕ} (he : ∀ k, 1 ≤ e k)
    {V t : Fin n → ℝ} (ht : ∀ k, 0 < t k) {A E : ℝ} (hA : 0 < A) (hE : 0 < E)
    (hV_sum : A ≤ ∑ k : Fin n, (e k : ℝ) * V k)
    (ht_sum : ∑ k : Fin n, (e k : ℝ) * t k ≤ E) :
    ∃ k : Fin n, t k ≤ E ∧ A / E ≤ V k / t k := by
  by_contra hall; push Not at hall
  have hstrict : ∀ k : Fin n, V k < (A / E) * t k := fun k => by
    have htk : t k ≤ E := by
      have h1 : (e k : ℝ) * t k ≤ ∑ j : Fin n, (e j : ℝ) * t j :=
        Finset.single_le_sum (f := fun j => (e j : ℝ) * t j)
          (fun j _ => mul_nonneg (Nat.cast_nonneg _) (ht j).le) (Finset.mem_univ k)
      have he1 : (1 : ℝ) ≤ (e k : ℝ) := by exact_mod_cast he k
      have h2 : t k ≤ (e k : ℝ) * t k := by nlinarith [ht k]
      linarith
    exact (div_lt_iff₀ (ht k)).mp (hall k htk)
  have hne : Nonempty (Fin n) := by
    by_contra hemp
    have h0 : ∑ k : Fin n, (e k : ℝ) * V k = 0 :=
      Finset.sum_eq_zero fun k _ => (hemp ⟨k⟩).elim
    linarith
  have hsum_lt : ∑ k : Fin n, (e k : ℝ) * V k < ∑ k : Fin n, (e k : ℝ) * ((A / E) * t k) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ => by
      have he_pos : (0 : ℝ) < (e k : ℝ) := by exact_mod_cast he k
      exact mul_lt_mul_of_pos_left (hstrict k) he_pos
  have hfactor : ∑ k : Fin n, (e k : ℝ) * ((A / E) * t k) = (A / E) * ∑ k : Fin n, (e k : ℝ) * t k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [hfactor] at hsum_lt
  have hle : (A / E) * ∑ k : Fin n, (e k : ℝ) * t k ≤ (A / E) * E :=
    mul_le_mul_of_nonneg_left ht_sum (div_nonneg hA.le hE.le)
  rw [div_mul_cancel₀ _ hE.ne'] at hle
  linarith

/-- Log-form Step 1 (`m' + 1 → m'`, `m' ≤ 1`) when `chowSkewNorm = 0`:
if `E := logConst ω * t(𝔭) * T * log(t(𝔭) * T + 2) < 5 * M`, produces an admissible prime `𝔮`
of dimension `m'` containing `Q` with `0 < chowSkewNorm ω 𝔮`, `t(𝔮) ≤ E`, and `(5 * M - E) / E ≤ V(𝔮) / t(𝔮)`. -/
lemma log_bezout_step1 {ω : Fin 4 → ℂ} (hω0 : ω 0 = 1)
    {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)} (h𝔭 : AdmissiblePrime 𝔭) {m' : ℕ} (hm' : m' ≤ 1)
    (hdim : HasDim h𝔭 (m' + 1)) (hskew0 : chowSkewNorm ω h𝔭 hdim = 0)
    {D : ℕ} (hD : 1 ≤ D) {Q : MvPolynomial (Fin 4) ℤ} (hQ_hom : Q.IsHomogeneous D) (hQ : Q ∉ 𝔭)
    {T M : ℝ} (hT : 2 ≤ T)
    (hQ_size : (D : ℝ) + Real.log (l1Norm (Q.map (Int.castRingHom ℂ))) ≤ T)
    (hQ_ne : MvPolynomial.eval₂ (Int.castRingHom ℂ) ω Q ≠ 0)
    (hQ_up : ‖MvPolynomial.eval₂ (Int.castRingHom ℂ) ω Q‖ ≤ Real.exp (-5 * M))
    (hE_lt : logConst ω * chowSize h𝔭 hdim * T * Real.log (chowSize h𝔭 hdim * T + 2) < 5 * M) :
    let E := logConst ω * chowSize h𝔭 hdim * T * Real.log (chowSize h𝔭 hdim * T + 2)
    ∃ (𝔮 : Ideal (MvPolynomial (Fin 4) ℤ)) (h𝔮 : AdmissiblePrime 𝔮) (hdim_q : HasDim h𝔮 m'),
      Q ∈ 𝔮 ∧ 0 < chowSkewNorm ω h𝔮 hdim_q ∧
      chowSize h𝔮 hdim_q ≤ E ∧ (5 * M - E) / E ≤ chowVal ω h𝔮 hdim_q / chowSize h𝔮 hdim_q := by
  intro E
  have hω1 : 1 ≤ vecNorm ω := by have := norm_coord_le_vecNorm ω 0; rwa [hω0, norm_one] at this
  have hQ0 : Q ≠ 0 := fun h0 => hQ (h0 ▸ 𝔭.zero_mem)
  set QC := Q.map (Int.castRingHom ℂ)
  have hQC1 : 1 ≤ l1Norm QC := l1Norm_ge_one_of_int_ne_zero hQ0
  have hQC_pos : 0 < l1Norm QC := lt_of_lt_of_le zero_lt_one hQC1
  set d := chowDeg h𝔭 hdim
  have hd1 : 1 ≤ d := chowDeg_pos h𝔭 hdim
  set m := m' + 1
  obtain ⟨n, 𝔮, h𝔮, hdim_q, e, hq_prop, hbez_deg, hbez_H, hbez_S⟩ :=
    archimedean_bezout_step hω0 h𝔭 hdim hD hQ_hom hQ
  rw [hskew0, add_zero] at hbez_S
  have hskew_q_pos : ∀ k : Fin n, 0 < chowSkewNorm ω (h𝔮 k) (hdim_q k) := fun k =>
    (chowSkewNorm_ge_of_mem hω0 (h𝔮 k) (hdim_q k) hD hQ_hom (hq_prop k).2.1 hQ_ne).2
  have hov := log_bezout_overhead_le hω0 (m := m) (by omega) (by omega) hd1 hD
    (chowHeight_nonneg h𝔭 hdim) hQC1 hT hQ_size
  have ht_eq : (d : ℝ) + chowHeight h𝔭 hdim = chowSize h𝔭 hdim := rfl
  dsimp only at hov; rw [ht_eq] at hov
  -- 1. Size sum: `∑ e_k * t(𝔮_k) ≤ E`
  have ht_sum : ∑ k : Fin n, (e k : ℝ) * chowSize (h𝔮 k) (hdim_q k) ≤ E := by
    have hH_pos : 0 < ∏ k : Fin n, (chowNorm (h𝔮 k) (hdim_q k)) ^ (e k) :=
      Finset.prod_pos fun k _ => pow_pos (lt_of_lt_of_le zero_lt_one (chowNorm_ge_one (h𝔮 k) (hdim_q k))) _
    have hlogH := Real.log_le_log hH_pos hbez_H
    rw [Real.log_prod fun k _ => (pow_pos (lt_of_lt_of_le zero_lt_one (chowNorm_ge_one (h𝔮 k) (hdim_q k))) _).ne'] at hlogH
    have hsumH : ∑ k : Fin n, Real.log ((chowNorm (h𝔮 k) (hdim_q k)) ^ (e k)) =
        ∑ k : Fin n, (e k : ℝ) * chowHeight (h𝔮 k) (hdim_q k) :=
      Finset.sum_congr rfl fun k _ => by rw [Real.log_pow]; rfl
    rw [hsumH] at hlogH
    have hN_pos : 0 < chowNorm h𝔭 hdim := lt_of_lt_of_le zero_lt_one (chowNorm_ge_one h𝔭 hdim)
    have hfac_pos : 0 < Real.sqrt (d.factorial : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos d)
    set TD := m * (d * D)
    rw [Real.log_mul (by positivity) (pow_pos hN_pos D).ne',
      Real.log_mul (by positivity) (pow_pos hfac_pos D).ne',
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlogH
    have h46_1 : Real.log ((((2 ^ (4 * m) * (4 * m) * (TD + 1)) ^ TD : ℕ) : ℝ)) ≤
        Real.log ((((2 ^ (6 * m) * (6 * m) * (TD + 1)) ^ TD : ℕ) : ℝ)) := by
      refine Real.log_le_log (by positivity) ?_
      have h1 : 4 * m ≤ 6 * m := by omega
      have hnat : (2 ^ (4 * m) * (4 * m) * (TD + 1)) ^ TD ≤ (2 ^ (6 * m) * (6 * m) * (TD + 1)) ^ TD :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h1) h1)) TD
      exact_mod_cast hnat
    have h46_2 : Real.log ((TD + 1 : ℝ) ^ (4 * m)) ≤ Real.log ((TD + 1 : ℝ) ^ (6 * m)) := by
      refine Real.log_le_log (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
    have hdegR : ∑ k : Fin n, (e k : ℝ) * (chowDeg (h𝔮 k) (hdim_q k) : ℝ) ≤ (d : ℝ) * (D : ℝ) := by
      exact_mod_cast hbez_deg
    have hsplit : ∑ k : Fin n, (e k : ℝ) * chowSize (h𝔮 k) (hdim_q k) =
        (∑ k : Fin n, (e k : ℝ) * (chowDeg (h𝔮 k) (hdim_q k) : ℝ)) +
        (∑ k : Fin n, (e k : ℝ) * chowHeight (h𝔮 k) (hdim_q k)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => by dsimp only [chowSize]; ring
    rw [hsplit]
    have hlogW_nn : 0 ≤ Real.log (3 * vecNorm ω) := Real.log_nonneg (by linarith)
    have hH_eq : Real.log (chowNorm h𝔭 hdim) = chowHeight h𝔭 hdim := rfl
    rw [hH_eq] at hlogH
    have hnn3 : 0 ≤ (D : ℝ) * ((m : ℝ) * (d : ℝ) * Real.log (3 * vecNorm ω)) := by positivity
    have hnn4 : 0 ≤ (d : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
    rw [Real.log_pow] at h46_2
    linarith
  -- 2. Valuation sum: `5 * M - E ≤ ∑ e_k * V(𝔮_k)`
  have hV_sum : 5 * M - E ≤ ∑ k : Fin n, (e k : ℝ) * chowVal ω (h𝔮 k) (hdim_q k) := by
    have hS_pos : 0 < ∏ k : Fin n, (chowSkewNorm ω (h𝔮 k) (hdim_q k)) ^ (e k) :=
      Finset.prod_pos fun k _ => pow_pos (hskew_q_pos k) _
    set Fmax : ℝ := (3 * vecNorm ω) ^ (m * d) * chowNorm h𝔭 hdim
    have hFmax_pos : 0 < Fmax := mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one (chowNorm_ge_one h𝔭 hdim))
    have hq0_le : (if l1Norm QC = 0 then (0 : ℝ)
        else min 1 (‖MvPolynomial.eval ω QC‖ / (Real.sqrt 2 * (D : ℝ) * l1Norm QC * (vecNorm ω) ^ D))) ≤
        Real.exp (-5 * M) := by
      rw [ite_eq_right hQC_pos.ne']
      refine (min_le_right _ _).trans ?_
      have hden1 : 1 ≤ Real.sqrt 2 * (D : ℝ) * l1Norm QC * (vecNorm ω) ^ D := by
        have hrt : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        have hDR : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
        have hWpow : 1 ≤ (vecNorm ω) ^ D := one_le_pow₀ hω1
        nlinarith [mul_le_mul hrt hDR zero_le_one (by positivity),
          mul_le_mul hQC1 hWpow zero_le_one (by positivity)]
      exact (div_le_self (norm_nonneg _) hden1).trans (by simpa [QC, MvPolynomial.eval_map] using hQ_up)
    set TD := m * (d * D)
    have hFpow : Fmax ^ (D - 1) * Fmax = Fmax ^ D := by rw [← pow_succ, Nat.sub_add_cancel hD]
    have hbez_S2 : ∏ k : Fin n, (chowSkewNorm ω (h𝔮 k) (hdim_q k)) ^ (e k) ≤
        (((2 ^ (6 * m) * (6 * m) * (TD + 1)) ^ TD : ℕ) : ℝ) * ((TD + 1 : ℝ) ^ (6 * m)) *
        (2 * Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d * (Real.sqrt (d.factorial : ℝ)) ^ D *
        Fmax ^ D * (2 : ℝ) ^ d * Real.exp (-5 * M) := by
      have hC1 : (Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d ≤ (2 * Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d := by
        have hnn : 0 ≤ Real.sqrt 2 * (D : ℝ) * l1Norm QC := by positivity
        exact pow_le_pow_left₀ hnn (by linarith) d
      have h1 : (2 : ℝ) ^ d * (if l1Norm QC = 0 then (0 : ℝ) else
          min 1 (‖MvPolynomial.eval ω QC‖ / (Real.sqrt 2 * (D : ℝ) * l1Norm QC * (vecNorm ω) ^ D))) * Fmax ≤
          (2 : ℝ) ^ d * Real.exp (-5 * M) * Fmax :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq0_le (by positivity)) hFmax_pos.le
      have h2 := mul_le_mul hC1 h1 (by positivity) (by positivity)
      have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (((2 ^ (6 * m) * (6 * m) * (TD + 1)) ^ TD : ℕ) : ℝ) *
        ((TD + 1 : ℝ) ^ (6 * m)) * (Real.sqrt (d.factorial : ℝ)) ^ D * Fmax ^ (D - 1) by positivity)
      have hstep : (((2 ^ (6 * m) * (6 * m) * (TD + 1)) ^ TD : ℕ) : ℝ) * ((TD + 1 : ℝ) ^ (6 * m)) *
          (Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d * (Real.sqrt (d.factorial : ℝ)) ^ D *
          Fmax ^ (D - 1) * ((2 : ℝ) ^ d * (if l1Norm QC = 0 then (0 : ℝ) else
            min 1 (‖MvPolynomial.eval ω QC‖ / (Real.sqrt 2 * (D : ℝ) * l1Norm QC * (vecNorm ω) ^ D))) * Fmax) ≤
          (((2 ^ (6 * m) * (6 * m) * (TD + 1)) ^ TD : ℕ) : ℝ) * ((TD + 1 : ℝ) ^ (6 * m)) *
          (2 * Real.sqrt 2 * (D : ℝ) * l1Norm QC) ^ d * (Real.sqrt (d.factorial : ℝ)) ^ D *
          (Fmax ^ (D - 1) * Fmax) * (2 : ℝ) ^ d * Real.exp (-5 * M) := by linarith
      rw [hFpow] at hstep
      exact hbez_S.trans hstep
    have hlogS := Real.log_le_log hS_pos hbez_S2
    rw [Real.log_prod fun k _ => (pow_pos (hskew_q_pos k) _).ne'] at hlogS
    have hsumS : ∑ k : Fin n, Real.log ((chowSkewNorm ω (h𝔮 k) (hdim_q k)) ^ (e k)) =
        -(∑ k : Fin n, (e k : ℝ) * chowVal ω (h𝔮 k) (hdim_q k)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by rw [Real.log_pow]; dsimp only [chowVal]; ring
    rw [hsumS] at hlogS
    have hfac_pos : 0 < Real.sqrt (d.factorial : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos d)
    have hlogF : Real.log Fmax = (m : ℝ) * (d : ℝ) * Real.log (3 * vecNorm ω) + chowHeight h𝔭 hdim := by
      dsimp only [Fmax, chowHeight]
      rw [Real.log_mul (by positivity) (lt_of_lt_of_le zero_lt_one (chowNorm_ge_one h𝔭 hdim)).ne',
        Real.log_pow, Nat.cast_mul]
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (pow_pos hFmax_pos D).ne',
      Real.log_mul (by positivity) (pow_pos hfac_pos D).ne',
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, hlogF] at hlogS
    have hov' := hov
    rw [Real.log_pow ((TD : ℝ) + 1) (6 * m)] at hov'
    change _ ≤ E at hov'
    linarith [show (0 : ℝ) ≤ (d : ℝ) * (D : ℝ) by positivity]
  have hE_pos : 0 < E := by
    have hK : 400 ≤ logConst ω := logConst_ge_400 hω0
    have ht1 : 1 ≤ chowSize h𝔭 hdim := chowSize_ge_one h𝔭 hdim
    have hlog : 0 < Real.log (chowSize h𝔭 hdim * T + 2) := Real.log_pos (by nlinarith)
    dsimp only [E]; positivity
  obtain ⟨k, htk, hVk⟩ := exists_weighted_avg_ge (fun k => (hq_prop k).2.2)
    (fun k => lt_of_lt_of_le zero_lt_one (chowSize_ge_one (h𝔮 k) (hdim_q k)))
    (sub_pos.mpr hE_lt) hE_pos hV_sum ht_sum
  exact ⟨𝔮 k, h𝔮 k, hdim_q k, (hq_prop k).2.1, hskew_q_pos k, htk, hVk⟩

/-- Log-form Step 2 (`1 → 0`) via `archimedean_bezout_step_theta`:
given `B ∈ 𝔭`, `Q ∉ 𝔭`, `0 < θ ≤ 1` with `q₀ ≤ δ_B ^ θ`, and `E < θ * V(𝔭)`,
produces a dim-0 admissible prime `𝔮` containing `Q` with `0 < chowSkewNorm ω 𝔮`,
`t(𝔮) ≤ E`, and `(θ * V(𝔭) - E) / E ≤ V(𝔮) / t(𝔮)`. -/
lemma log_bezout_step2_theta {ω : Fin 4 → ℂ} (hω0 : ω 0 = 1)
    {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)} (h𝔭 : AdmissiblePrime 𝔭) (hdim : HasDim h𝔭 1)
    {DB : ℕ} (hDB : 1 ≤ DB) {B : MvPolynomial (Fin 4) ℤ} (hB_hom : B.IsHomogeneous DB)
    (hB_mem : B ∈ 𝔭) (hB_ne : MvPolynomial.eval₂ (Int.castRingHom ℂ) ω B ≠ 0)
    {D : ℕ} (hD : 1 ≤ D) {Q : MvPolynomial (Fin 4) ℤ} (hQ_hom : Q.IsHomogeneous D) (hQ : Q ∉ 𝔭)
    (hQ_ne : MvPolynomial.eval₂ (Int.castRingHom ℂ) ω Q ≠ 0)
    {T θ : ℝ} (hT : 2 ≤ T) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hQ_size : (D : ℝ) + Real.log (l1Norm (Q.map (Int.castRingHom ℂ))) ≤ T)
    (hθ_q₀ :
      let QC := Q.map (Int.castRingHom ℂ)
      let BC := B.map (Int.castRingHom ℂ)
      let δ_B := ‖MvPolynomial.eval ω BC‖ / (Real.sqrt 2 * (DB : ℝ) * l1Norm BC * (vecNorm ω) ^ DB)
      let q₀ := if l1Norm QC = 0 then 0
        else min 1 (‖MvPolynomial.eval ω QC‖ / (Real.sqrt 2 * (D : ℝ) * l1Norm QC * (vecNorm ω) ^ D))
      q₀ ≤ δ_B ^ θ)
    (hE_lt : logConst ω * chowSize h𝔭 hdim * T * Real.log (chowSize h𝔭 hdim * T + 2) <
      θ * chowVal ω h𝔭 hdim) :
    let E := logConst ω * chowSize h𝔭 hdim * T * Real.log (chowSize h𝔭 hdim * T + 2)
    ∃ (𝔮 : Ideal (MvPolynomial (Fin 4) ℤ)) (h𝔮 : AdmissiblePrime 𝔮) (hdim_q : HasDim h𝔮 0),
      Q ∈ 𝔮 ∧ 0 < chowSkewNorm ω h𝔮 hdim_q ∧
      chowSize h𝔮 hdim_q ≤ E ∧ (θ * chowVal ω h𝔭 hdim - E) / E ≤ chowVal ω h𝔮 hdim_q / chowSize h𝔮 hdim_q := by
  intro E
  have hω1 : 1 ≤ vecNorm ω := by have := norm_coord_le_vecNorm ω 0; rwa [hω0, norm_one] at this
  have hQ0 : Q ≠ 0 := fun h0 => hQ (h0 ▸ 𝔭.zero_mem)
  set QC := Q.map (Int.castRingHom ℂ)
  have hQC1 : 1 ≤ l1Norm QC := l1Norm_ge_one_of_int_ne_zero hQ0
  set d := chowDeg h𝔭 hdim
  have hd1 : 1 ≤ d := chowDeg_pos h𝔭 hdim
  have hskew_p_pos : 0 < chowSkewNorm ω h𝔭 hdim :=
    (chowSkewNorm_ge_of_mem hω0 h𝔭 hdim hDB hB_hom hB_mem hB_ne).2
  obtain ⟨n, 𝔮, h𝔮, hdim_q, e, hq_prop, hbez_deg, hbez_H, hbez_S⟩ :=
    archimedean_bezout_step_theta hω0 h𝔭 hdim hDB hB_hom hB_mem hB_ne hD hQ_hom hQ hθ0 hθ1 hθ_q₀
  have hskew_q_pos : ∀ k : Fin n, 0 < chowSkewNorm ω (h𝔮 k) (hdim_q k) := fun k =>
    (chowSkewNorm_ge_of_mem hω0 (h𝔮 k) (hdim_q k) hD hQ_hom (hq_prop k).2.1 hQ_ne).2
  have hov := log_bezout_overhead_le hω0 (m := 1) le_rfl (by norm_num) hd1 hD
    (chowHeight_nonneg h𝔭 hdim) hQC1 hT hQ_size
  have ht_eq : (d : ℝ) + chowHeight h𝔭 hdim = chowSize h𝔭 hdim := rfl
  dsimp only at hov; rw [ht_eq] at hov
  -- 1. Size sum: `∑ e_k * t(𝔮_k) ≤ E`
  have ht_sum : ∑ k : Fin n, (e k : ℝ) * chowSize (h𝔮 k) (hdim_q k) ≤ E := by
    have hH_pos : 0 < ∏ k : Fin n, (chowNorm (h𝔮 k) (hdim_q k)) ^ (e k) :=
      Finset.prod_pos fun k _ => pow_pos (lt_of_lt_of_le zero_lt_one (chowNorm_ge_one (h𝔮 k) (hdim_q k))) _
    have hlogH := Real.log_le_log hH_pos hbez_H
    rw [Real.log_prod fun k _ => (pow_pos (lt_of_lt_of_le zero_lt_one (chowNorm_ge_one (h𝔮 k) (hdim_q k))) _).ne'] at hlogH
    have hsumH : ∑ k : Fin n, Real.log ((chowNorm (h𝔮 k) (hdim_q k)) ^ (e k)) =
        ∑ k : Fin n, (e k : ℝ) * chowHeight (h𝔮 k) (hdim_q k) :=
      Finset.sum_congr rfl fun k _ => by rw [Real.log_pow]; rfl
    rw [hsumH] at hlogH
    have hN_pos : 0 < chowNorm h𝔭 hdim := lt_of_lt_of_le zero_lt_one (chowNorm_ge_one h𝔭 hdim)
    have hfac_pos : 0 < Real.sqrt (d.factorial : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos d)
    set TD := 1 * (d * D)
    rw [Real.log_mul (by positivity) (pow_pos hN_pos D).ne',
      Real.log_mul (by positivity) (pow_pos hfac_pos D).ne',
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlogH
    have h46_1 : Real.log ((((2 ^ (4 * 1) * (4 * 1) * (TD + 1)) ^ TD : ℕ) : ℝ)) ≤
        Real.log ((((2 ^ (6 * 1) * (6 * 1) * (TD + 1)) ^ TD : ℕ) : ℝ)) := by
      refine Real.log_le_log (by positivity) ?_
      have hnat : (2 ^ (4 * 1) * (4 * 1) * (TD + 1)) ^ TD ≤ (2 ^ (6 * 1) * (6 * 1) * (TD + 1)) ^ TD :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by norm_num)) TD
      exact_mod_cast hnat
    have h46_2 : Real.log ((TD + 1 : ℝ) ^ (4 * 1)) ≤ Real.log ((TD + 1 : ℝ) ^ (6 * 1)) :=
      Real.log_le_log (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
    have hdegR : ∑ k : Fin n, (e k : ℝ) * (chowDeg (h𝔮 k) (hdim_q k) : ℝ) ≤ (d : ℝ) * (D : ℝ) := by
      exact_mod_cast hbez_deg
    have hsplit : ∑ k : Fin n, (e k : ℝ) * chowSize (h𝔮 k) (hdim_q k) =
        (∑ k : Fin n, (e k : ℝ) * (chowDeg (h𝔮 k) (hdim_q k) : ℝ)) +
        (∑ k : Fin n, (e k : ℝ) * chowHeight (h𝔮 k) (hdim_q k)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => by dsimp only [chowSize]; ring
    rw [hsplit]
    have hlogW_nn : 0 ≤ Real.log (3 * vecNorm ω) := Real.log_nonneg (by linarith)
    have hH_eq : Real.log (chowNorm h𝔭 hdim) = chowHeight h𝔭 hdim := rfl
    rw [hH_eq] at hlogH
    have hnn3 : 0 ≤ (D : ℝ) * (((1 : ℕ) : ℝ) * (d : ℝ) * Real.log (3 * vecNorm ω)) := by positivity
    have hnn4 : 0 ≤ (d : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
    rw [Real.log_pow] at h46_2
    have hlogH' : ∑ k : Fin n, (e k : ℝ) * chowHeight (h𝔮 k) (hdim_q k) ≤
        Real.log ((((2 ^ (4 * 1) * (4 * 1) * (TD + 1)) ^ TD : ℕ) : ℝ)) +
        ((4 * 1 : ℕ) : ℝ) * Real.log ((TD : ℝ) + 1) +
        (d : ℝ) * Real.log (2 * Real.sqrt 2 * (D : ℝ) * l1Norm QC) +
        (D : ℝ) * Real.log (Real.sqrt (d.factorial : ℝ)) +
        (D : ℝ) * chowHeight h𝔭 hdim := hlogH
    have hov' := hov
    rw [mul_add] at hov'
    change _ ≤ E at hov'
    linarith
  -- 2. Valuation sum: `θ * V(𝔭) - E ≤ ∑ e_k * V(𝔮_k)`
  have hV_sum : θ * chowVal ω h𝔭 hdim - E ≤ ∑ k : Fin n, (e k : ℝ) * chowVal ω (h𝔮 k) (hdim_q k) := by
    have hS_pos : 0 < ∏ k : Fin n, (chowSkewNorm ω (h𝔮 k) (hdim_q k)) ^ (e k) :=
      Finset.prod_pos fun k _ => pow_pos (hskew_q_pos k) _
    set Fmax : ℝ := (3 * vecNorm ω) ^ (1 * d) * chowNorm h𝔭 hdim
    have hFmax_ge1 : 1 ≤ Fmax := by
      have h1 : 1 ≤ (3 * vecNorm ω) ^ (1 * d) := one_le_pow₀ (by linarith)
      have h2 : 1 ≤ chowNorm h𝔭 hdim := chowNorm_ge_one h𝔭 hdim
      dsimp only [Fmax]; nlinarith
    have hFmax_pos : 0 < Fmax := lt_of_lt_of_le zero_lt_one hFmax_ge1
    have hlogS := Real.log_le_log hS_pos hbez_S
    rw [Real.log_prod fun k _ => (pow_pos (hskew_q_pos k) _).ne'] at hlogS
    have hsumS : ∑ k : Fin n, Real.log ((chowSkewNorm ω (h𝔮 k) (hdim_q k)) ^ (e k)) =
        -(∑ k : Fin n, (e k : ℝ) * chowVal ω (h𝔮 k) (hdim_q k)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by rw [Real.log_pow]; dsimp only [chowVal]; ring
    rw [hsumS] at hlogS
    have hfac_pos : 0 < Real.sqrt (d.factorial : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos d)
    have hlogF : Real.log Fmax = (((1 : ℕ) : ℝ) * (d : ℝ) * Real.log (3 * vecNorm ω) + chowHeight h𝔭 hdim) := by
      dsimp only [Fmax, chowHeight]
      rw [Real.log_mul (by positivity) (lt_of_lt_of_le zero_lt_one (chowNorm_ge_one h𝔭 hdim)).ne',
        Real.log_pow, Nat.cast_mul]
    rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hskew_p_pos _).ne',
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos hFmax_pos _).ne',
      Real.log_mul (by positivity) (pow_pos hfac_pos D).ne',
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hskew_p_pos, Real.log_rpow hFmax_pos,
      Real.log_pow, Real.log_pow, hlogF] at hlogS
    have hF_le : ((D : ℝ) - θ) * (((1 : ℕ) : ℝ) * (d : ℝ) * Real.log (3 * vecNorm ω) + chowHeight h𝔭 hdim) ≤
        (D : ℝ) * (((1 : ℕ) : ℝ) * (d : ℝ) * Real.log (3 * vecNorm ω) + chowHeight h𝔭 hdim) := by
      have hnn : 0 ≤ ((1 : ℕ) : ℝ) * (d : ℝ) * Real.log (3 * vecNorm ω) + chowHeight h𝔭 hdim := by
        have := Real.log_nonneg (show 1 ≤ 3 * vecNorm ω by linarith)
        have := chowHeight_nonneg h𝔭 hdim; positivity
      exact mul_le_mul_of_nonneg_right (by linarith) hnn
    have hnn4 : 0 ≤ (d : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
    have hV_eq : Real.log (chowSkewNorm ω h𝔭 hdim) = -chowVal ω h𝔭 hdim := by dsimp only [chowVal]; ring
    rw [hV_eq] at hlogS
    set TD := 1 * (d * D)
    have hlogS' : -(∑ k : Fin n, (e k : ℝ) * chowVal ω (h𝔮 k) (hdim_q k)) ≤
        Real.log ((((2 ^ (6 * 1) * (6 * 1) * (TD + 1)) ^ TD : ℕ) : ℝ)) +
        Real.log (((TD : ℝ) + 1) ^ (6 * 1)) +
        (d : ℝ) * Real.log (2 * Real.sqrt 2 * (D : ℝ) * l1Norm QC) +
        (D : ℝ) * Real.log (Real.sqrt (d.factorial : ℝ)) +
        ((D : ℝ) - θ) * (((1 : ℕ) : ℝ) * (d : ℝ) * Real.log (3 * vecNorm ω) + chowHeight h𝔭 hdim) +
        θ * -chowVal ω h𝔭 hdim := by
      simpa only [Real.log_pow, TD, d, QC] using hlogS
    have hov' := hov
    change _ ≤ E at hov'
    linarith [show (0 : ℝ) ≤ (d : ℝ) * (D : ℝ) by positivity]
  have hE_pos : 0 < E := by
    have hK : 400 ≤ logConst ω := logConst_ge_400 hω0
    have ht1 : 1 ≤ chowSize h𝔭 hdim := chowSize_ge_one h𝔭 hdim
    have hlog : 0 < Real.log (chowSize h𝔭 hdim * T + 2) := Real.log_pos (by nlinarith)
    dsimp only [E]; positivity
  obtain ⟨k, htk, hVk⟩ := exists_weighted_avg_ge (fun k => (hq_prop k).2.2)
    (fun k => lt_of_lt_of_le zero_lt_one (chowSize_ge_one (h𝔮 k) (hdim_q k)))
    (sub_pos.mpr hE_lt) hE_pos hV_sum ht_sum
  exact ⟨𝔮 k, h𝔮 k, hdim_q k, (hq_prop k).2.1, hskew_q_pos k, htk, hVk⟩

/-- Log-form Step 3 (`m = 0`) via `archimedean_bezout_dim0_theta`:
`θ * V(𝔭) ≤ logConst ω * t(𝔭) * T * log(t(𝔭) * T + 2)`. -/
lemma log_bezout_dim0_theta {ω : Fin 4 → ℂ} (hω0 : ω 0 = 1)
    {𝔭 : Ideal (MvPolynomial (Fin 4) ℤ)} (h𝔭 : AdmissiblePrime 𝔭) (hdim : HasDim h𝔭 0)
    {DB : ℕ} (hDB : 1 ≤ DB) {B : MvPolynomial (Fin 4) ℤ} (hB_hom : B.IsHomogeneous DB)
    (hB_mem : B ∈ 𝔭) (hB_ne : MvPolynomial.eval₂ (Int.castRingHom ℂ) ω B ≠ 0)
    {D : ℕ} (hD : 1 ≤ D) {Q : MvPolynomial (Fin 4) ℤ} (hQ_hom : Q.IsHomogeneous D) (hQ : Q ∉ 𝔭)
    {T θ : ℝ} (hT : 2 ≤ T) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hQ_size : (D : ℝ) + Real.log (l1Norm (Q.map (Int.castRingHom ℂ))) ≤ T)
    (hθ_q₀ :
      let QC := Q.map (Int.castRingHom ℂ)
      let BC := B.map (Int.castRingHom ℂ)
      let δ_B := ‖MvPolynomial.eval ω BC‖ / (Real.sqrt 2 * (DB : ℝ) * l1Norm BC * (vecNorm ω) ^ DB)
      let q₀ := if l1Norm QC = 0 then 0
        else min 1 (‖MvPolynomial.eval ω QC‖ / (Real.sqrt 2 * (D : ℝ) * l1Norm QC * (vecNorm ω) ^ D))
      q₀ ≤ δ_B ^ θ) :
    θ * chowVal ω h𝔭 hdim ≤ logConst ω * chowSize h𝔭 hdim * T * Real.log (chowSize h𝔭 hdim * T + 2) := by
  have hω1 : 1 ≤ vecNorm ω := by have := norm_coord_le_vecNorm ω 0; rwa [hω0, norm_one] at this
  have hQ0 : Q ≠ 0 := fun h0 => hQ (h0 ▸ 𝔭.zero_mem)
  set QC := Q.map (Int.castRingHom ℂ)
  have hQC1 : 1 ≤ l1Norm QC := l1Norm_ge_one_of_int_ne_zero hQ0
  set d := chowDeg h𝔭 hdim
  have hd1 : 1 ≤ d := chowDeg_pos h𝔭 hdim
  have hskew_p_pos : 0 < chowSkewNorm ω h𝔭 hdim :=
    (chowSkewNorm_ge_of_mem hω0 h𝔭 hdim hDB hB_hom hB_mem hB_ne).2
  have hbez := archimedean_bezout_dim0_theta hω0 h𝔭 hdim hDB hB_hom hB_mem hB_ne hD hQ_hom hQ hθ0 hθ1 hθ_q₀
  dsimp only at hbez
  have hlog := Real.log_le_log zero_lt_one hbez
  rw [Real.log_one] at hlog
  have hN_pos : 0 < chowNorm h𝔭 hdim := lt_of_lt_of_le zero_lt_one (chowNorm_ge_one h𝔭 hdim)
  have hfac_pos : 0 < Real.sqrt (d.factorial : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos d)
  rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hskew_p_pos _).ne',
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hN_pos _).ne',
    Real.log_mul (by positivity) (pow_pos hfac_pos D).ne',
    Real.log_rpow hskew_p_pos, Real.log_rpow hN_pos,
    Real.log_pow, Real.log_pow] at hlog
  have hov := log_bezout_overhead_le hω0 (m := 1) le_rfl (by norm_num) hd1 hD
    (chowHeight_nonneg h𝔭 hdim) hQC1 hT hQ_size
  have ht_eq : (d : ℝ) + chowHeight h𝔭 hdim = chowSize h𝔭 hdim := rfl
  dsimp only at hov; rw [ht_eq] at hov
  have hH_eq : Real.log (chowNorm h𝔭 hdim) = chowHeight h𝔭 hdim := rfl
  have hV_eq : Real.log (chowSkewNorm ω h𝔭 hdim) = -chowVal ω h𝔭 hdim := by dsimp only [chowVal]; ring
  rw [hH_eq, hV_eq] at hlog
  have hH_le : ((D : ℝ) - θ) * chowHeight h𝔭 hdim ≤ (D : ℝ) * chowHeight h𝔭 hdim :=
    mul_le_mul_of_nonneg_right (by linarith) (chowHeight_nonneg h𝔭 hdim)
  have hnn1 : 0 ≤ Real.log ((((2 ^ (6 * 1) * (6 * 1) * (1 * (d * D) + 1)) ^ (1 * (d * D)) : ℕ) : ℝ)) :=
    Real.log_nonneg (by
      have hpos : 0 < (2 ^ (6 * 1) * (6 * 1) * (1 * (d * D) + 1)) ^ (1 * (d * D)) := by positivity
      exact_mod_cast Nat.succ_le_of_lt hpos)
  have hnn2 : 0 ≤ Real.log (((1 * (d * D) : ℕ) + 1 : ℝ) ^ (6 * 1)) :=
    Real.log_nonneg (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (1 * (d * D))]))
  have hnn3 : 0 ≤ (D : ℝ) * (((1 : ℕ) : ℝ) * (d : ℝ) * Real.log (3 * vecNorm ω)) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))
  have hnn4 : 0 ≤ (d : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  have hlog' : (0 : ℝ) ≤ (d : ℝ) * Real.log (2 * Real.sqrt 2 * (D : ℝ) * l1Norm QC) +
      (D : ℝ) * Real.log (Real.sqrt (d.factorial : ℝ)) +
      ((D : ℝ) - θ) * chowHeight h𝔭 hdim + θ * -chowVal ω h𝔭 hdim := hlog
  have hDsplit : (D : ℝ) * (((1 : ℕ) : ℝ) * (d : ℝ) * Real.log (3 * vecNorm ω) + chowHeight h𝔭 hdim) =
      (D : ℝ) * (((1 : ℕ) : ℝ) * (d : ℝ) * Real.log (3 * vecNorm ω)) + (D : ℝ) * chowHeight h𝔭 hdim :=
    mul_add _ _ _
  linarith [show (0 : ℝ) ≤ (d : ℝ) * (D : ℝ) by positivity]

end LogBezoutWrappers

end Nesterenko1996.Criterion
