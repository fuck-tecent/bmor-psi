import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic

section

open Polynomial
open scoped BigOperators

noncomputable section

namespace GoldbachFirsthit

def criticalProduct {n : ℕ} (ζ : Fin n → ℂ) : ℂ[X] :=
  ∏ j, (1 - C (ζ j)⁻¹ * X)

def primitive (Q : ℂ[X]) : ℂ[X] :=
  Q.sum fun k a => monomial (k + 1) (a / (k + 1 : ℕ))

theorem primitive_derivative (Q : ℂ[X]) : (primitive Q).derivative = Q := by
  unfold primitive Polynomial.sum
  rw [Polynomial.derivative_sum]
  conv_rhs => rw [← Polynomial.sum_C_mul_X_pow_eq Q]
  unfold Polynomial.sum
  apply Finset.sum_congr rfl
  intro k _
  rw [Polynomial.derivative_monomial, Nat.add_sub_cancel, ← Polynomial.C_mul_X_pow_eq_monomial]
  push_cast
  have hk : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  congr 1
  field_simp

theorem primitive_eval_zero (Q : ℂ[X]) : (primitive Q).eval 0 = 0 := by
  unfold primitive Polynomial.sum
  change evalRingHom 0 (∑ k ∈ Q.support, monomial (k + 1) (Q.coeff k / (k + 1 : ℕ))) = 0
  rw [map_sum]
  simp [pow_succ]

theorem criticalProduct_eval {n : ℕ} (ζ : Fin n → ℂ) (z : ℂ) :
    (criticalProduct ζ).eval z = ∏ j, (1 - z / ζ j) := by
  change evalRingHom z (∏ j, (1 - C (ζ j)⁻¹ * X)) = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro j _
  change (1 - C (ζ j)⁻¹ * X).eval z = _
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
  rw [div_eq_mul_inv, mul_comm z]

def criticalPolynomial {n : ℕ} (ζ : Fin n → ℂ) : ℂ[X] :=
  primitive (criticalProduct ζ)

theorem criticalPolynomial_eval_zero {n : ℕ} (ζ : Fin n → ℂ) :
    (criticalPolynomial ζ).eval 0 = 0 :=
  primitive_eval_zero _

theorem criticalPolynomial_derivative_eval {n : ℕ} (ζ : Fin n → ℂ) (z : ℂ) :
    (criticalPolynomial ζ).derivative.eval z = ∏ j, (1 - z / ζ j) := by
  rw [criticalPolynomial, primitive_derivative, criticalProduct_eval]

theorem criticalPolynomial_eval_integral {n : ℕ} (ζ : Fin n → ℂ) (z : ℂ) :
    (criticalPolynomial ζ).eval z =
      z * ∫ t in (0 : ℝ)..1, ∏ j, (1 - (t : ℂ) * (z / ζ j)) := by
  have hD (t : ℝ) : HasDerivAt (fun t : ℝ => (criticalPolynomial ζ).eval ((t : ℂ) * z))
      (z * ∏ j, (1 - (t : ℂ) * (z / ζ j))) t := by
    have hlinear : HasDerivAt (fun w : ℂ => w * z) z (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).mul_const z
    have hpoly := ((criticalPolynomial ζ).hasDerivAt ((t : ℂ) * z)).comp (t : ℂ) hlinear
    have h := hpoly.comp_ofReal
    change HasDerivAt (fun t : ℝ => (criticalPolynomial ζ).eval ((t : ℂ) * z))
      ((criticalPolynomial ζ).derivative.eval ((t : ℂ) * z) * z) t at h
    rw [criticalPolynomial_derivative_eval] at h
    simpa only [mul_div_assoc, mul_comm z (∏ j, (1 - (t : ℂ) * (z / ζ j)))] using h
  have hcont : Continuous (fun t : ℝ => z * ∏ j, (1 - (t : ℂ) * (z / ζ j))) := by
    exact continuous_const.mul (continuous_finsetProd _ fun j _ =>
      continuous_const.sub (Complex.continuous_ofReal.mul continuous_const))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hD t) (hcont.intervalIntegrable 0 1)
  simpa only [intervalIntegral.integral_const_mul, Complex.ofReal_one, one_mul,
    Complex.ofReal_zero, zero_mul, criticalPolynomial_eval_zero, sub_zero] using h.symm

private theorem criticalFactor_eq (c : ℂ) (hc : c ≠ 0) :
    1 - C c⁻¹ * X = C (-c⁻¹) * (X - C c) := by
  rw [mul_sub, ← C_mul, neg_mul, inv_mul_cancel₀ hc, C_neg, C_neg, map_one]
  ring

theorem criticalPolynomial_roots {n : ℕ} (ζ : Fin n → ℂ) (hζ : ∀ j, ζ j ≠ 0) :
    (criticalPolynomial ζ).derivative.roots = (Finset.univ : Finset (Fin n)).val.map ζ := by
  classical
  rw [criticalPolynomial, primitive_derivative, criticalProduct, roots_prod]
  · have hr (j : Fin n) : (1 - C (ζ j)⁻¹ * X : ℂ[X]).roots = {ζ j} := by
      rw [criticalFactor_eq (ζ j) (hζ j), roots_C_mul _ (neg_ne_zero.mpr (inv_ne_zero (hζ j))),
        roots_X_sub_C]
    simp_rw [hr, Multiset.bind_singleton]
  · apply Finset.prod_ne_zero_iff.mpr
    intro j _
    rw [criticalFactor_eq (ζ j) (hζ j)]
    exact mul_ne_zero (by simpa using neg_ne_zero.mpr (inv_ne_zero (hζ j))) (X_sub_C_ne_zero _)

theorem criticalPolynomial_degree {n : ℕ} (hn : 0 < n) (ζ : Fin n → ℂ)
    (hζ : ∀ j, ζ j ≠ 0) : (criticalPolynomial ζ).natDegree = n + 1 := by
  have hd : (criticalPolynomial ζ).derivative.natDegree = n := by
    rw [criticalPolynomial, primitive_derivative, criticalProduct, natDegree_prod]
    · have h (j : Fin n) : (1 - C (ζ j)⁻¹ * X : ℂ[X]).natDegree = 1 := by
        rw [criticalFactor_eq (ζ j) (hζ j), natDegree_C_mul (neg_ne_zero.mpr (inv_ne_zero (hζ j))),
          natDegree_X_sub_C]
      simp [h]
    · intro j _
      rw [criticalFactor_eq (ζ j) (hζ j)]
      exact mul_ne_zero (by simpa using neg_ne_zero.mpr (inv_ne_zero (hζ j))) (X_sub_C_ne_zero _)
  rw [natDegree_derivative] at hd
  omega

end GoldbachFirsthit
end

end

section

open Filter Set Finset Polynomial
open scoped Topology BigOperators

noncomputable section

namespace GoldbachFirsthit

theorem prod_add_ge_first_order {ι : Type*} (s : Finset ι) (a : ι → ℝ) (x : ℝ)
    (hx : 0 ≤ x) (ha : ∀ i ∈ s, 0 ≤ a i) :
    x ^ s.card + x ^ (s.card - 1) * (∑ i ∈ s, a i) ≤ ∏ i ∈ s, (x + a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hai := ha i (mem_insert_self i s)
    have has : ∀ j ∈ s, 0 ≤ a j := fun j hj => ha j (mem_insert_of_mem hj)
    have hs : 0 ≤ ∑ j ∈ s, a j := sum_nonneg has
    rw [card_insert_of_notMem hi, sum_insert hi, prod_insert hi]
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · simp
    have hp : x ^ s.card = x ^ (s.card - 1) * x := by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ s.card from card_pos.mpr hsne)]
      rw [pow_succ]
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih has) (add_nonneg hx hai))
    rw [Nat.add_sub_cancel, pow_succ]
    have hcross : 0 ≤ a i * (x ^ (s.card - 1) * ∑ j ∈ s, a j) := by positivity
    calc
      x ^ s.card * x + x ^ s.card * (a i + ∑ j ∈ s, a j) =
          x * (x ^ s.card + x ^ (s.card - 1) * ∑ j ∈ s, a j) + a i * x ^ s.card := by
        rw [mul_add x, ← mul_assoc x, mul_comm x (x ^ (s.card - 1)), ← hp]
        ring
      _ ≤ (x + a i) * (x ^ s.card + x ^ (s.card - 1) * ∑ j ∈ s, a j) := by
        linarith only [hcross]


def normalizedCentroid {n : ℕ} (ζ : Fin n → ℂ) (r : ℝ) : ℝ :=
  ‖(1 / (n : ℂ)) * ∑ j, ((r : ℂ) / ζ j)‖

def radialLower (n : ℕ) (R x : ℝ) : ℝ :=
  (1 - x) ^ n + (1 - x) ^ (n - 1) * ((n : ℝ) * x * (1 - R))

theorem radialLower_le_derivative {n : ℕ} (hn : 0 < n) (ζ : Fin n → ℂ)
    {r : ℝ} (hr : 0 < r) (hmin : ∀ j, r ≤ ‖ζ j‖) {z : ℂ} (hz : ‖z‖ ≤ r) :
    radialLower n (normalizedCentroid ζ r) (‖z‖ / r) ≤
      ‖(criticalPolynomial ζ).derivative.eval z‖ := by
  let x := ‖z‖ / r
  let a (j : Fin n) := x - (z / ζ j).re
  have hx : 0 ≤ 1 - x := sub_nonneg.mpr ((div_le_one hr).mpr hz)
  have ha (j : Fin n) : 0 ≤ a j := by
    apply sub_nonneg.mpr
    exact (Complex.re_le_norm _).trans (by
      rw [norm_div]
      exact div_le_div_of_nonneg_left (norm_nonneg z) hr (hmin j))
  have hsum : ∑ j, z / ζ j = (z / (r : ℂ)) * ∑ j, (r : ℂ) / ζ j := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← mul_div_assoc, div_mul_cancel₀]
    exact_mod_cast hr.ne'
  have hscaled : ‖∑ j, (r : ℂ) / ζ j‖ = (n : ℝ) * normalizedCentroid ζ r := by
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    simp only [normalizedCentroid, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    field_simp
  have hre : (∑ j, z / ζ j).re ≤ x * ((n : ℝ) * normalizedCentroid ζ r) := by
    refine (Complex.re_le_norm _).trans_eq ?_
    rw [hsum, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, hscaled]
  have ha_sum : (n : ℝ) * x * (1 - normalizedCentroid ζ r) ≤ ∑ j, a j := by
    simp only [a, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hmap := map_sum Complex.reAddGroupHom (fun j => z / ζ j) univ
    change (∑ j, z / ζ j).re = ∑ j, (z / ζ j).re at hmap
    rw [← hmap]
    change (n : ℝ) * x * (1 - normalizedCentroid ζ r) ≤
      (n : ℝ) * x - (∑ j, z / ζ j).re
    linarith only [hre]
  rw [criticalPolynomial_derivative_eval, norm_prod]
  calc
    radialLower n (normalizedCentroid ζ r) x ≤
        (1 - x) ^ n + (1 - x) ^ (n - 1) * ∑ j, a j := by
      exact add_le_add_right (mul_le_mul_of_nonneg_left ha_sum (pow_nonneg hx _)) _
    _ ≤ ∏ j, (1 - x + a j) := by
      simpa only [card_univ, Fintype.card_fin] using
        prod_add_ge_first_order univ a (1 - x) hx (fun j _ => ha j)
    _ ≤ ∏ j, ‖1 - z / ζ j‖ := by
      apply Finset.prod_le_prod₀ (fun j _ => add_nonneg hx (ha j))
      intro j _
      have heq : 1 - x + a j = (1 - z / ζ j).re := by
        simp only [a, Complex.sub_re, Complex.one_re]
        ring
      rw [heq]
      exact Complex.re_le_norm _

private theorem continuous_radialLower (n : ℕ) (R : ℝ) :
    Continuous (radialLower n R) := by
  unfold radialLower
  fun_prop

private theorem integral_radialLower {n : ℕ} (hn : 0 < n) (R : ℝ) :
    (∫ x in (0 : ℝ)..1, radialLower n R x) = (2 - R) / (n + 1 : ℕ) := by
  have hpow (k : ℕ) : (∫ x in (0 : ℝ)..1, (1 - x) ^ k) = 1 / (k + 1 : ℕ) := by
    rw [intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => x ^ k)]
    simp [integral_pow]
  have hrewrite (x : ℝ) : radialLower n R x =
      (1 - x) ^ n + (n * (1 - R)) * ((1 - x) ^ (n - 1) - (1 - x) ^ n) := by
    have heq : (1 - x) ^ n = (1 - x) ^ (n - 1) * (1 - x) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn]
      rw [pow_succ]
    rw [radialLower, heq]
    ring
  simp_rw [hrewrite]
  have hc (k : ℕ) : Continuous (fun x : ℝ => (1 - x) ^ k) := by fun_prop
  have hd : Continuous (fun x : ℝ => (n * (1 - R)) * ((1 - x) ^ (n - 1) - (1 - x) ^ n)) :=
    continuous_const.mul ((hc (n - 1)).sub (hc n))
  rw [intervalIntegral.integral_add ((hc n).intervalIntegrable _ _) (hd.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((hc (n - 1)).intervalIntegrable _ _)
      ((hc n).intervalIntegrable _ _), hpow, hpow,
    Nat.sub_add_cancel hn]
  push_cast
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

private theorem radialComparison {P : ℂ[X]} {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (q : ℝ → ℝ) (hq : Continuous q) (hq0 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ q x)
    (hbound : ∀ z : ℂ, ‖z‖ ≤ r → q (‖z‖ / r) ≤ ‖P.derivative.eval z‖)
    (g : ℝ → ℂ) (hg0 : g 0 = 0)
    (hg : ∀ t ∈ Ico (0 : ℝ) 1, DifferentiableAt ℝ g t)
    (hnz : ∀ t ∈ Ioo (0 : ℝ) 1, g t ≠ 0)
    (hvel : ∀ t ∈ Ioo (0 : ℝ) 1, ‖P.derivative.eval (g t)‖ * ‖deriv g t‖ = ρ)
    {z₁ : ℂ} (hlim : Tendsto g (𝓝[<] (1 : ℝ)) (𝓝 z₁)) (hr₁ : r ≤ ‖z₁‖) :
    r * (∫ x in (0 : ℝ)..1, q x) ≤ ρ := by
  let F (y : ℝ) := r * ∫ x in (0 : ℝ)..(y / r), q x
  have hF (y : ℝ) : HasDerivAt F (q (y / r)) y := by
    have h := (hq.integral_hasStrictDerivAt 0 (y / r)).hasDerivAt.comp y
      ((hasDerivAt_id y).div_const r)
    have h' := h.const_mul r
    change HasDerivAt F (r * (q (y / r) * (1 / r))) y at h'
    rwa [show r * (q (y / r) * (1 / r)) = q (y / r) by field_simp] at h'
  have hF0 : F 0 = 0 := by simp [F]
  have hFr : F r = r * (∫ x in (0 : ℝ)..1, q x) := by simp [F, div_self hr.ne']
  rw [← hFr]
  let S := {y : ℝ | F y ≤ ρ}
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun y => (hF y).continuousAt
  have hS : IsClosed S := isClosed_le hFc continuous_const
  refine (hS.closure_subset_iff (s := Ioo 0 r)).mpr ?_ ?_
  · intro s hs
    have hbig : ∀ᶠ t in 𝓝[<] (1 : ℝ), s < ‖g t‖ :=
      (hlim.norm.eventually (lt_mem_nhds (hs.2.trans_le hr₁)))
    have hTmem : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo 0 (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
    obtain ⟨T, hT, hTs⟩ := (hTmem.and hbig).exists
    have hgc : ContinuousOn (fun t => ‖g t‖) (Icc 0 T) := by
      intro t ht
      exact (hg t ⟨ht.1, ht.2.trans_lt hT.2⟩).continuousAt.norm.continuousWithinAt
    let E := Icc 0 T ∩ (fun t => ‖g t‖) ⁻¹' {s}
    have hE : IsCompact E := isCompact_Icc.of_isClosed_subset
      (hgc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
    have hEne : E.Nonempty := by
      have hmem : s ∈ Icc ‖g 0‖ ‖g T‖ := ⟨by simpa [hg0] using hs.1.le, hTs.le⟩
      obtain ⟨t, ht, hts⟩ := intermediate_value_Icc hT.1.le hgc hmem
      exact ⟨t, ht, hts⟩
    obtain ⟨t₁, ht₁, htmin⟩ := hE.exists_isMinOn hEne continuous_id.continuousOn
    have ht : t₁ ∈ Icc 0 T := ht₁.1
    have hts : ‖g t₁‖ = s := ht₁.2
    have hsmall (t : ℝ) (ht' : t ∈ Icc 0 t₁) : ‖g t‖ ≤ s := by
      by_contra! h
      have ht'c : ContinuousOn (fun t => ‖g t‖) (Icc 0 t) :=
        hgc.mono (Icc_subset_Icc_right (ht'.2.trans ht.2))
      have hmem : s ∈ Icc ‖g 0‖ ‖g t‖ := ⟨by simpa [hg0] using hs.1.le, h.le⟩
      obtain ⟨u, hu, hus⟩ := intermediate_value_Icc ht'.1 ht'c hmem
      have huE : u ∈ E := ⟨⟨hu.1, hu.2.trans (ht'.2.trans ht.2)⟩, hus⟩
      have heq : u = t₁ := le_antisymm (hu.2.trans ht'.2) (htmin huE)
      have : t = t₁ := le_antisymm ht'.2 (heq ▸ hu.2)
      exact h.ne' (this ▸ hts)
    have hdiff (t : ℝ) (ht' : t ∈ Ioo 0 t₁) : ∃ v : ℝ,
        HasDerivAt (fun t => F ‖g t‖) v t ∧ v ≤ ρ := by
      have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht'.1, ht'.2.trans (ht.2.trans_lt hT.2)⟩
      have hdg := (hg t ⟨ht01.1.le, ht01.2⟩).hasDerivAt
      have hN : DifferentiableAt ℝ (fun z : ℂ => ‖z‖) (g t) :=
        (contDiffAt_norm ℝ (hnz t ht01)).differentiableAt one_ne_zero
      have hd := hN.hasFDerivAt.comp_hasDerivAt t hdg
      have hv : ‖fderiv ℝ (fun z : ℂ => ‖z‖) (g t) (deriv g t)‖ ≤ ‖deriv g t‖ :=
        ((fderiv ℝ (fun z : ℂ => ‖z‖) (g t)).le_opNorm _).trans (by
          have hop := norm_fderiv_le_of_lipschitz ℝ (x₀ := g t) lipschitzWith_one_norm
          exact mul_le_of_le_one_left (norm_nonneg _) hop)
      have hD := (hF ‖g t‖).comp t hd
      refine ⟨_, hD, ?_⟩
      calc
        _ ≤ ‖q (‖g t‖ / r) * fderiv ℝ (fun z : ℂ => ‖z‖) (g t) (deriv g t)‖ :=
          le_abs_self _
        _ ≤ ‖P.derivative.eval (g t)‖ * ‖deriv g t‖ := by
          rw [norm_mul]
          have hgsmall : ‖g t‖ ≤ r := (hsmall t ⟨ht'.1.le, ht'.2.le⟩).trans hs.2.le
          rw [Real.norm_of_nonneg (hq0 _ ⟨div_nonneg (norm_nonneg _) hr.le,
            (div_le_one hr).mpr hgsmall⟩)]
          exact mul_le_mul (hbound _ hgsmall) hv (norm_nonneg _) (norm_nonneg _)
        _ = ρ := hvel t ht01
    have hcomp : ContinuousOn (fun t => F ‖g t‖) (Icc 0 t₁) :=
      hFc.comp_continuousOn
        (hgc.mono (Icc_subset_Icc_right ht.2))
    have hle := (convex_Icc (0 : ℝ) t₁).image_sub_le_mul_sub_of_deriv_le hcomp
      (by
        rw [interior_Icc]
        exact fun t ht' => let ⟨_, hd, _⟩ := hdiff t ht'; hd.differentiableAt.differentiableWithinAt)
      (C := ρ) (by
        rw [interior_Icc]
        intro t ht'
        obtain ⟨v, hd, hv⟩ := hdiff t ht'
        rwa [hd.deriv])
      0 ⟨le_rfl, ht.1⟩ t₁ ⟨ht.1, le_rfl⟩ ht.1
    simpa [S, hts, hg0, hF0] using hle.trans
      (mul_le_of_le_one_right hρ.le (by linarith [ht.2, hT.2] : t₁ - 0 ≤ 1))
  · rw [closure_Ioo hr.ne]
    exact ⟨hr.le, le_rfl⟩

theorem radial_firstHit {n : ℕ} (hn : 0 < n) (ζ : Fin n → ℂ) {r ρ : ℝ}
    (hr : 0 < r) (hmin : ∀ j, r ≤ ‖ζ j‖) {A : ℂ} {f : ℂ → ℂ}
    (hρ : 0 < ρ) (hA : ‖A‖ = ρ) (hf : DifferentiableOn ℂ f (Metric.ball 0 ρ))
    (hf0 : f 0 = 0) (hinv : ∀ w ∈ Metric.ball (0 : ℂ) ρ, (criticalPolynomial ζ).eval (f w) = w)
    {j : Fin n} (hlim : Tendsto (fun t : ℝ => f ((t : ℂ) * A)) (𝓝[<] (1 : ℝ)) (𝓝 (ζ j))) :
    (2 - normalizedCentroid ζ r) * r ≤ (n + 1 : ℕ) * ρ := by
  let g (t : ℝ) := f ((t : ℂ) * A)
  have hcent : normalizedCentroid ζ r ≤ 1 := by
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    unfold normalizedCentroid
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast, one_div, ← div_eq_inv_mul]
    apply (div_le_one hnR).mpr
    calc
      ‖∑ j, (r : ℂ) / ζ j‖ ≤ ∑ j, ‖(r : ℂ) / ζ j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin n, (1 : ℝ) := by
        apply sum_le_sum
        intro i _
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
        exact (div_le_one (hr.trans_le (hmin i))).mpr (hmin i)
      _ = n := by simp
  have hball (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : (t : ℂ) * A ∈ Metric.ball (0 : ℂ) ρ := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht.1, hA]
    exact (mul_lt_iff_lt_one_left hρ).mpr ht.2
  have hdiff (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      HasDerivAt g (deriv f ((t : ℂ) * A) * A) t := by
    have H := (hf.differentiableAt (Metric.isOpen_ball.mem_nhds (hball t ht))).hasDerivAt
    have hlin : HasDerivAt (fun z : ℂ => z * A) A (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).mul_const A
    exact (H.comp (t : ℂ) hlin).comp_ofReal
  have hnz (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : g t ≠ 0 := by
    intro hg
    have h := hinv _ (hball t ⟨ht.1.le, ht.2⟩)
    change (criticalPolynomial ζ).eval (g t) = _ at h
    rw [hg, criticalPolynomial_eval_zero] at h
    have hA0 : A ≠ 0 := norm_ne_zero_iff.mp (hA ▸ hρ.ne')
    exact (mul_ne_zero (by exact_mod_cast ht.1.ne') hA0) h.symm
  have hvelocity (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      ‖(criticalPolynomial ζ).derivative.eval (g t)‖ * ‖deriv g t‖ = ρ := by
    have hmem := Metric.isOpen_ball.mem_nhds (hball t ⟨ht.1.le, ht.2⟩)
    have hd := ((criticalPolynomial ζ).hasDerivAt (g t)).comp ((t : ℂ) * A)
      (hf.differentiableAt hmem).hasDerivAt
    have hi := (hasDerivAt_id ((t : ℂ) * A)).congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hmem, hinv⟩)
    have he := hd.unique hi
    rw [(hdiff t ⟨ht.1.le, ht.2⟩).deriv, ← norm_mul, ← mul_assoc, he, one_mul, hA]
  have hnonneg (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      0 ≤ radialLower n (normalizedCentroid ζ r) x := by
    unfold radialLower
    exact add_nonneg (pow_nonneg (sub_nonneg.mpr hx.2) _)
      (mul_nonneg (pow_nonneg (sub_nonneg.mpr hx.2) _)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hx.1) (sub_nonneg.mpr hcent)))
  have H := radialComparison hr hρ _ (continuous_radialLower n _) hnonneg
    (fun z hz => radialLower_le_derivative hn ζ hr hmin hz) g (by simp [g, hf0])
    (fun t ht => (hdiff t ht).differentiableAt) hnz hvelocity hlim (hmin j)
  rw [integral_radialLower hn] at H
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at H
  simpa only [mul_comm] using H

end GoldbachFirsthit
end

end

section

open Finset MeasureTheory Set
open scoped BigOperators

noncomputable section

namespace GoldbachFirsthit

theorem layerCake {ι : Type*} [Fintype ι] (u w : ι → ℝ) (c : ℝ)
    (hu : ∀ j, u j ∈ Icc (0 : ℝ) 1)
    (hmass : ∀ h ∈ Ioo (0 : ℝ) 1,
      c * (1 - h) < ∑ j, if h ≤ u j then w j else 0) :
    c / 3 < ∑ j, w j * (u j) ^ 2 := by
  classical
  let g (j : ι) (h : ℝ) := (Iic (u j)).indicator (fun t => w j * (2 * t)) h
  let b (h : ℝ) := 2 * h * (c * (1 - h))
  have hg (j : ι) : IntervalIntegrable (g j) volume 0 1 := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    have hcont : Continuous (fun t : ℝ => w j * (2 * t)) := by fun_prop
    exact (hcont.intervalIntegrable 0 1).1.indicator measurableSet_Iic
  have hb : Continuous b := by unfold b; fun_prop
  have hS : IntervalIntegrable (fun h => ∑ j, g j h) volume 0 1 :=
    by
      convert IntervalIntegrable.sum univ (fun j _ => hg j) using 1
      funext h
      exact (map_sum (Pi.evalAddMonoidHom (fun _ : ℝ => ℝ) h) g univ).symm
  have hint := intervalIntegral.intervalIntegral_pos_of_pos_on
    (hS.sub (hb.intervalIntegrable 0 1)) (fun h hh => show 0 < (∑ j, g j h) - b h from by
      have heq : (∑ j, g j h) = 2 * h * ∑ j, if h ≤ u j then w j else 0 := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        by_cases hj : h ≤ u j
        · simp only [g, ite_eq_left hj, indicator_of_mem (show h ∈ Iic (u j) from hj)]
          exact mul_comm _ _
        · simp only [g, ite_eq_right hj, indicator_of_notMem (show h ∉ Iic (u j) from hj), mul_zero]
      rw [heq, sub_pos]
      dsimp only [b]
      exact mul_lt_mul_of_pos_left (hmass h hh) (by linarith [hh.1])) zero_lt_one
  rw [intervalIntegral.integral_sub hS (hb.intervalIntegrable 0 1),
    intervalIntegral.integral_finsetSum (fun j _ => hg j), sub_pos] at hint
  have hgi (j : ι) : (∫ h in (0 : ℝ)..1, g j h) = w j * (u j) ^ 2 := by
    change (∫ h in (0 : ℝ)..1, ({h | h ≤ u j} : Set ℝ).indicator
      (fun t => w j * (2 * t)) h) = _
    rw [intervalIntegral.integral_indicator (hu j), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id]
    ring
  have hbi : (∫ h in (0 : ℝ)..1, b h) = c / 3 := by
    have heq (h : ℝ) : b h = (2 * c) * (h - h ^ 2) := by unfold b; ring
    simp_rw [heq]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ => x ^ 2) from continuous_id.pow 2).intervalIntegrable _ _),
      integral_id, integral_pow]
    ring
  simpa only [hgi, hbi] using hint

theorem truncated_of_localMass {ι : Type*} [Fintype ι] (v : ι → ℝ)
    (hv : ∀ j, 0 < v j) {d ρ M : ℝ} (hd : 0 < d) (hρ : 0 < ρ) (hM : 0 ≤ M)
    (layer : ℝ → ι → Prop) [∀ h j, Decidable (layer h j)]
    (hheight : ∀ h ∈ Ioo (0 : ℝ) 1, ∀ j, layer h j → h * ρ ≤ M * v j / d)
    (hmass : ∀ h ∈ Ioo (0 : ℝ) 1,
      12 / 25 * (1 - h) < d * ∑ j, if layer h j then (ρ / v j) ^ 2 else 0) :
    4 / 25 * d < ∑ j, min (M ^ 2) ((d * ρ / v j) ^ 2) := by
  let W (j : ι) := d * ρ / v j
  let U (j : ι) := min 1 (M / W j)
  have hW (j : ι) : 0 < W j := div_pos (mul_pos hd hρ) (hv j)
  have hU (j : ι) : U j ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (div_nonneg hM (hW j).le), min_le_left _ _⟩
  have hc (h : ℝ) (hh : h ∈ Ioo (0 : ℝ) 1) :
      (12 / 25 * d) * (1 - h) < ∑ j, if h ≤ U j then W j ^ 2 else 0 := by
    have heq : d * (d * ∑ j, if layer h j then (ρ / v j) ^ 2 else 0) =
        ∑ j, if layer h j then W j ^ 2 else 0 := by
      rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro j _
      by_cases hj : layer h j
      · simp only [ite_eq_left hj, W]
        ring
      · simp only [ite_eq_right hj, mul_zero]
    calc
      _ = d * (12 / 25 * (1 - h)) := by ring
      _ < d * (d * ∑ j, if layer h j then (ρ / v j) ^ 2 else 0) :=
        mul_lt_mul_of_pos_left (hmass h hh) hd
      _ = _ := heq
      _ ≤ _ := by
        apply sum_le_sum
        intro j _
        by_cases hj : layer h j
        · have hcut : h ≤ U j := by
            refine le_min hh.2.le ((le_div_iff₀ (hW j)).mpr ?_)
            have hb := hheight h hh j hj
            calc
              h * W j = (d * (h * ρ)) / v j := by unfold W; ring
              _ ≤ M := (div_le_iff₀ (hv j)).mpr (by
                rw [mul_comm d]
                exact (le_div_iff₀ hd).mp hb)
          rw [ite_eq_left hj, ite_eq_left hcut]
        · rw [ite_eq_right hj]
          split <;> positivity
  have hres := layerCake U (fun j => W j ^ 2) (12 / 25 * d) hU hc
  have heq (j : ι) : W j ^ 2 * U j ^ 2 = min (M ^ 2) (W j ^ 2) := by
    by_cases hj : M ≤ W j
    · rw [min_eq_left (pow_le_pow_left₀ hM hj 2)]
      have hl : M / W j ≤ 1 := (div_le_one (hW j)).mpr hj
      simp only [U, min_eq_right hl]
      field_simp [ne_of_gt (hW j)]
    · have hl : 1 ≤ M / W j := (le_div_iff₀ (hW j)).mpr (by linarith)
      rw [min_eq_right (pow_le_pow_left₀ (hW j).le (le_of_lt (lt_of_not_ge hj)) 2)]
      simp [U, min_eq_left hl]
  simpa only [heq, show (12 / 25 * d) / 3 = 4 / 25 * d by ring] using hres

end GoldbachFirsthit
end

end

section

open Finset Set
open scoped BigOperators

noncomputable section

namespace GoldbachFirsthit

def criticalQuotient (n : ℕ) (z : Fin n → ℂ) : ℂ :=
  ((n + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, ∏ j, (1 - (t : ℂ) * z j)

def maxQuotient {n : ℕ} (ζ : Fin n → ℂ) (j₀ : Fin n) : ℝ :=
  univ.sup' ⟨j₀, mem_univ j₀⟩ fun k => ‖criticalQuotient n (fun l => ζ k / ζ l)‖

theorem criticalPolynomial_eval_quotient {n : ℕ} (ζ : Fin n → ℂ) (z : ℂ) :
    (criticalPolynomial ζ).eval z =
      (z / ((n + 1 : ℕ) : ℂ)) * criticalQuotient n (fun l => z / ζ l) := by
  rw [criticalPolynomial_eval_integral, criticalQuotient, ← mul_assoc,
    div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero n)]

theorem indexed_filter_weight {n : ℕ} (ζ : Fin n → ℂ) (layer : ℂ → Prop)
    [DecidablePred layer] (w : ℂ → ℝ) :
    (((univ : Finset (Fin n)).val.map ζ).filter layer |>.map w).sum =
      ∑ j, if layer (ζ j) then w (ζ j) else 0 := by
  rw [Multiset.filter_map, Multiset.map_map]
  change (∑ j ∈ univ.filter (fun j => layer (ζ j)), w (ζ j)) = _
  rw [sum_filter]

theorem firstHit_truncated_sum {n : ℕ} (ζ : Fin n → ℂ) (hζ : ∀ j, ζ j ≠ 0)
    (j₀ : Fin n) {ρ : ℝ} (hρ : 0 < ρ)
    (layer : ℝ → ℂ → Prop) [∀ h c, Decidable (layer h c)]
    (hheight : ∀ h ∈ Ioo (0 : ℝ) 1, ∀ j, layer h (ζ j) →
      h * ρ < ‖(criticalPolynomial ζ).eval (ζ j)‖)
    (hmass : ∀ h ∈ Ioo (0 : ℝ) 1,
      12 / 25 * (1 - h) < ((n + 1 : ℕ) : ℝ) *
        ∑ j, if layer h (ζ j) then (ρ / ‖ζ j‖) ^ 2 else 0) :
    4 / 25 * ((n + 1 : ℕ) : ℝ) <
      ∑ j, min ((maxQuotient ζ j₀) ^ 2) ((((n + 1 : ℕ) : ℝ) * ρ / ‖ζ j‖) ^ 2) := by
  let M := maxQuotient ζ j₀
  have hsup (j : Fin n) : ‖criticalQuotient n (fun l => ζ j / ζ l)‖ ≤ M :=
    le_sup' (f := fun k => ‖criticalQuotient n (fun l => ζ k / ζ l)‖) (mem_univ j)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hsup j₀)
  have hd : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  refine truncated_of_localMass (fun j => ‖ζ j‖) (fun j => norm_pos_iff.mpr (hζ j))
    hd hρ hM (fun h j => layer h (ζ j)) ?_ hmass
  intro h hh j hj
  refine (hheight h hh j hj).le.trans ?_
  rw [criticalPolynomial_eval_quotient, norm_mul, norm_div, Complex.norm_natCast]
  calc
    _ ≤ (‖ζ j‖ / ((n + 1 : ℕ) : ℝ)) * M :=
      mul_le_mul_of_nonneg_left (hsup j) (div_nonneg (norm_nonneg _) hd.le)
    _ = _ := by ring

end GoldbachFirsthit
end

end
