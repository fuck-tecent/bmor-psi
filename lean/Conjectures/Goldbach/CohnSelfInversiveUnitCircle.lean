import Mathlib

namespace cohnA_ns

open Polynomial

/-- Pointwise inequality: for `1 ≤ ‖z‖` and `‖w‖ ≤ 1`, `‖1 - conj z * w‖ ≤ ‖z - w‖`. -/
theorem cohnA_ineq (z w : ℂ) (hz : 1 ≤ ‖z‖) (hw : ‖w‖ ≤ 1) :
    ‖1 - starRingEnd ℂ z * w‖ ≤ ‖z - w‖ := by
  have hz2 : 1 ≤ z.re * z.re + z.im * z.im := by
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    nlinarith
  have hw2 : w.re * w.re + w.im * w.im ≤ 1 := by
    have h := Complex.sq_norm w
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg w]
  have h1 : ‖1 - starRingEnd ℂ z * w‖ ^ 2 ≤ ‖z - w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    nlinarith [mul_nonneg (sub_nonneg.2 hz2) (sub_nonneg.2 hw2)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

/-- Reciprocal bound: if all roots of `Q` lie in the closed unit disk and `1 ≤ ‖x‖`, then
`‖x‖ ^ deg Q * ‖Q (1 / conj x)‖ ≤ ‖Q x‖`. -/
theorem cohnA_recip_bound (Q : ℂ[X]) (hQ : ∀ w : ℂ, Q.eval w = 0 → ‖w‖ ≤ 1) (x : ℂ)
    (hx : 1 ≤ ‖x‖) :
    ‖x‖ ^ Q.natDegree * ‖Q.eval (starRingEnd ℂ x)⁻¹‖ ≤ ‖Q.eval x‖ := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    norm_num at hx
  have hcx : starRingEnd ℂ x ≠ 0 := by simpa using hx0
  have hs := IsAlgClosed.splits Q
  rw [hs.eval_eq_prod_roots, hs.eval_eq_prod_roots, hs.natDegree_eq_card_roots]
  rw [norm_mul, norm_mul, Multiset.norm_prod, Multiset.norm_prod, Multiset.map_map,
    Multiset.map_map]
  have hpow : ‖x‖ ^ Multiset.card Q.roots = (Q.roots.map (fun _ => ‖x‖)).prod := by
    rw [Multiset.map_const', Multiset.prod_replicate]
  rw [hpow, mul_left_comm, ← Multiset.prod_map_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Multiset.prod_map_le_prod_map₀
  · intro i _
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · intro w hw
    have hw1 : ‖w‖ ≤ 1 := hQ w (isRoot_of_mem_roots hw)
    have e : ‖x‖ * ‖(starRingEnd ℂ x)⁻¹ - w‖ = ‖1 - starRingEnd ℂ x * w‖ := by
      rw [← Complex.norm_conj x, ← norm_mul, mul_sub, mul_inv_cancel₀ hcx]
    simp only [Function.comp]
    rw [e]
    exact cohnA_ineq x w hx hw1

/-- Derivative evaluation as an explicit finite sum. -/
theorem cohnA_deriv_eval (P : ℂ[X]) (n : ℕ) (hn : 1 ≤ n) (hP : P.natDegree = n) (x : ℂ) :
    (derivative P).eval x = ∑ k ∈ Finset.range (n + 1), P.coeff k * (k : ℂ) * x ^ (k - 1) := by
  rw [eval_eq_sum_range' (n := n), Finset.sum_range_succ']
  · simp [coeff_derivative]
  · rw [natDegree_derivative, hP]
    omega

/-- Cohn's identity. -/
theorem cohnA_identity (n : ℕ) (hn : 1 ≤ n) (P : ℂ[X]) (hP : P.natDegree = n) (ω : ℂ)
    (hc : ∀ k : ℕ, k ≤ n → P.coeff (n - k) = ω * starRingEnd ℂ (P.coeff k)) (z : ℂ)
    (hz : z ≠ 0) :
    (n : ℂ) * P.eval z = z * (derivative P).eval z
      + ω * z ^ (n - 1) * starRingEnd ℂ ((derivative P).eval (starRingEnd ℂ z)⁻¹) := by
  have h1 : ∀ k ∈ Finset.range (n + 1),
      z * (P.coeff k * (k : ℂ) * z ^ (k - 1)) = P.coeff k * (k : ℂ) * z ^ k := by
    intro k _
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ]
      ring
  have h2 : ∀ k ∈ Finset.range (n + 1),
      ω * z ^ (n - 1) * starRingEnd ℂ (P.coeff k * (k : ℂ) * ((starRingEnd ℂ z)⁻¹) ^ (k - 1))
        = P.coeff (n - k) * (k : ℂ) * z ^ (n - k) := by
    intro k hk
    have hk' : k ≤ n := by
      simp only [Finset.mem_range] at hk
      omega
    rw [hc k hk']
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · simp only [map_mul, map_pow, map_inv₀, Complex.conj_conj, map_natCast]
      have e : z ^ (n - k) = z ^ (n - 1) * (z ^ (k - 1))⁻¹ := by
        rw [← pow_sub₀ z hz (by omega)]
        congr 1
        omega
      rw [e, inv_pow]
      ring
  have h3 : ∑ k ∈ Finset.range (n + 1), P.coeff (n - k) * (k : ℂ) * z ^ (n - k)
      = ∑ j ∈ Finset.range (n + 1), P.coeff j * ((n : ℂ) - j) * z ^ j := by
    rw [← Finset.sum_range_reflect (fun j => P.coeff j * ((n : ℂ) - j) * z ^ j) (n + 1)]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ n := by
      simp only [Finset.mem_range] at hk
      omega
    have e1 : n + 1 - 1 - k = n - k := by omega
    simp only [e1, Nat.cast_sub hk']
    ring
  have hA : z * (derivative P).eval z
      = ∑ k ∈ Finset.range (n + 1), P.coeff k * (k : ℂ) * z ^ k := by
    rw [cohnA_deriv_eval P n hn hP, Finset.mul_sum]
    exact Finset.sum_congr rfl h1
  have hB : ω * z ^ (n - 1) * starRingEnd ℂ ((derivative P).eval (starRingEnd ℂ z)⁻¹)
      = ∑ k ∈ Finset.range (n + 1), P.coeff (n - k) * (k : ℂ) * z ^ (n - k) := by
    rw [cohnA_deriv_eval P n hn hP, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl h2
  rw [hA, hB, h3, eval_eq_sum_range, hP, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Reflection: roots are symmetric under `z ↦ 1 / conj z`. -/
theorem cohnA_reflect (n : ℕ) (P : ℂ[X]) (hP : P.natDegree = n) (ω : ℂ)
    (hc : ∀ k : ℕ, k ≤ n → P.coeff (n - k) = ω * starRingEnd ℂ (P.coeff k)) (z : ℂ)
    (hz : z ≠ 0) :
    P.eval (starRingEnd ℂ z)⁻¹ = ω * starRingEnd ℂ (P.eval z) * ((starRingEnd ℂ z)⁻¹) ^ n := by
  have hcz : starRingEnd ℂ z ≠ 0 := by simpa using hz
  rw [eval_eq_sum_range, eval_eq_sum_range, hP, map_sum, Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_range_reflect (fun k => P.coeff k * ((starRingEnd ℂ z)⁻¹) ^ k) (n + 1)]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := by
    simp only [Finset.mem_range] at hk
    omega
  have e1 : n + 1 - 1 - k = n - k := by omega
  have key : ((starRingEnd ℂ z)⁻¹) ^ (n - k)
      = starRingEnd ℂ z ^ k * ((starRingEnd ℂ z)⁻¹) ^ n := by
    rw [pow_sub₀ _ (inv_ne_zero hcz) hk', inv_pow (starRingEnd ℂ z) k, inv_inv]
    ring
  simp only [e1]
  rw [hc k hk', map_mul, map_pow, key]
  ring

/-- Gauss–Lucas direction. -/
theorem cohnA_forward (P : ℂ[X]) (hdeg : 1 ≤ P.natDegree)
    (h : ∀ z : ℂ, P.eval z = 0 → ‖z‖ = 1) (w : ℂ) (hw : (derivative P).eval w = 0) :
    ‖w‖ ≤ 1 := by
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at hdeg
  have hdeg' : 0 < P.degree := by
    rw [degree_eq_natDegree hP0]
    exact_mod_cast hdeg
  have hD0 : derivative P ≠ 0 := by
    rw [Ne, derivative_eq_zero]
    omega
  have hmem : w ∈ (derivative P).rootSet ℂ := by
    rw [mem_rootSet]
    exact ⟨hD0, by simpa using hw⟩
  have hsub : P.rootSet ℂ ⊆ Metric.closedBall (0 : ℂ) 1 := by
    intro x hx
    rw [mem_rootSet] at hx
    have hx2 : P.eval x = 0 := by simpa using hx.2
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (h x hx2).le
  have hw2 := convexHull_min hsub (convex_closedBall (0 : ℂ) 1)
    (rootSet_derivative_subset_convexHull_rootSet hdeg' hmem)
  rw [Metric.mem_closedBall, dist_zero_right] at hw2
  exact hw2

/-- Backward direction: no roots outside the closed unit disk. -/
theorem cohnA_no_outer (n : ℕ) (hn : 1 ≤ n) (P : ℂ[X]) (hP : P.natDegree = n) (ω : ℂ)
    (hω : ‖ω‖ = 1)
    (hc : ∀ k : ℕ, k ≤ n → P.coeff (n - k) = ω * starRingEnd ℂ (P.coeff k))
    (h : ∀ w : ℂ, (derivative P).eval w = 0 → ‖w‖ ≤ 1) (z : ℂ) (hz : 1 < ‖z‖) :
    P.eval z ≠ 0 := by
  intro hPz
  have hz0 : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  have hid := cohnA_identity n hn P hP ω hc z hz0
  rw [hPz, mul_zero] at hid
  have hD : (derivative P).eval z ≠ 0 := by
    intro hD
    have := h z hD
    linarith
  have hb := cohnA_recip_bound (derivative P) h z hz.le
  rw [natDegree_derivative, hP] at hb
  have hD' : 0 < ‖(derivative P).eval z‖ := norm_pos_iff.2 hD
  have heq : ‖z * (derivative P).eval z‖
      = ‖ω * z ^ (n - 1) * starRingEnd ℂ ((derivative P).eval (starRingEnd ℂ z)⁻¹)‖ := by
    rw [eq_neg_of_add_eq_zero_left hid.symm, norm_neg]
  rw [norm_mul, norm_mul, norm_mul, hω, norm_pow, Complex.norm_conj, one_mul] at heq
  nlinarith

end cohnA_ns

open cohnA_ns in
theorem Conjectures.Goldbach.CohnSelfInversiveUnitCircle : (∀ (n : ℕ), 1 ≤ n → ∀ (P : Polynomial ℂ), P.natDegree = n → ∀ (ω : ℂ), ‖ω‖ = 1 → (∀ k : ℕ, k ≤ n → P.coeff (n - k) = ω * starRingEnd ℂ (P.coeff k)) → ((∀ z : ℂ, Polynomial.eval z P = 0 → ‖z‖ = 1) ↔ (∀ w : ℂ, Polynomial.eval w (Polynomial.derivative P) = 0 → ‖w‖ ≤ 1))) := by
  intro n hn P hP ω hω hc
  constructor
  · intro h w hw
    exact cohnA_forward P (by omega) h w hw
  · intro h z hz
    have hP0 : P ≠ 0 := by
      rintro rfl
      simp at hP
      omega
    have hz0 : z ≠ 0 := by
      rintro rfl
      have h0 := hc n le_rfl
      rw [Nat.sub_self] at h0
      have hlead : P.coeff n ≠ 0 := by
        rw [← hP]
        exact Polynomial.leadingCoeff_ne_zero.2 hP0
      have hω0 : ω ≠ 0 := by
        rintro rfl
        simp at hω
      rw [← Polynomial.coeff_zero_eq_eval_zero, h0] at hz
      have hcl : starRingEnd ℂ (P.coeff n) ≠ 0 := by simpa using hlead
      exact mul_ne_zero hω0 hcl hz
    rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
    · exfalso
      have href := cohnA_reflect n P hP ω hc z hz0
      rw [hz, map_zero, mul_zero, zero_mul] at href
      have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have hgt : 1 < ‖(starRingEnd ℂ z)⁻¹‖ := by
        rw [norm_inv, Complex.norm_conj]
        exact one_lt_inv_iff₀.2 ⟨hpos, hlt⟩
      exact cohnA_no_outer n hn P hP ω hω hc h _ hgt href
    · exact heq
    · exact absurd hz (cohnA_no_outer n hn P hP ω hω hc h z hgt)
