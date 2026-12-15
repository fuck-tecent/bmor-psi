import Mathlib

open Finset

private theorem chordBound (u : ℝ) (hu : |u| ≤ Real.pi / 2) :
    4 / Real.pi * |u| ≤ ‖Complex.exp (2 * (u:ℂ) * Complex.I) - 1‖ := by
  have he : Complex.exp (2 * (u:ℂ) * Complex.I) - 1 =
      (2 * (Real.sin u:ℂ) * Complex.I) * Complex.exp ((u:ℂ) * Complex.I) := by
    have hdiff : Complex.exp ((u:ℂ) * Complex.I) - Complex.exp (-(u:ℂ) * Complex.I) =
        2 * (Real.sin u:ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg,
        Complex.sin_neg, Complex.ofReal_sin]
      ring
    rw [← hdiff, sub_mul, ← Complex.exp_add, ← Complex.exp_add,
      show -(u:ℂ)*Complex.I + u*Complex.I = 0 by ring,
      show (u:ℂ)*Complex.I + u*Complex.I = 2 * u * Complex.I by ring,
      Complex.exp_zero]
  rw [he, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
  have hh : Real.sin |u| ≤ |Real.sin u| := by
    rcases le_total 0 u with h|h
    · rw [abs_of_nonneg h]
      exact le_abs_self _
    · rw [abs_of_nonpos h, Real.sin_neg]
      exact neg_le_abs _
  rw [show 4 / Real.pi * |u| = 2 * (2 / Real.pi * |u|) by ring]
  linarith [Real.mul_le_sin (abs_nonneg u) hu]

theorem Conjectures.TriangleLogSaving.A05a : (∀ (h : ℕ) (α : ℝ), 0 < h →
  let e : ℝ → ℂ := fun x => Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))
  let S : ℂ := ∑ s ∈ Finset.range h, e ((s : ℝ) * α)
  let cnt : ℕ → ℕ := fun t =>
    ((Finset.range h ×ˢ Finset.range h).filter (fun p => p.1 + p.2 = t)).card
  let ghat : ℂ := (1 / (2 * (h : ℂ))) *
    ∑ t ∈ Finset.range (2 * h - 1), (cnt t : ℂ) * e (-(t : ℝ) * α)
  let d : ℝ := |α - (round α : ℝ)|
  ‖ghat‖ = ‖S‖ ^ 2 / (2 * (h : ℝ)) ∧
  ‖S‖ ^ 2 / (2 * (h : ℝ)) ≤ (h : ℝ) / 2 ∧
  ((¬ ∃ n : ℤ, α = (n : ℝ)) →
    ‖S‖ ^ 2 / (2 * (h : ℝ)) ≤ 1 / (8 * (h : ℝ) * d ^ 2)) ∧
  ((∃ n : ℤ, α = (n : ℝ)) →
    ‖S‖ ^ 2 / (2 * (h : ℝ)) = (h : ℝ) / 2)) := by
  intro h α hh e S cnt ghat d
  have hp : (0:ℝ) < h := by exact_mod_cast hh
  have hnorm (x : ℝ) : ‖e x‖ = 1 := by
    unfold e
    rw [show 2*(Real.pi:ℂ)*Complex.I*x = ((2*Real.pi*x:ℝ):ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have plus (x y : ℝ) : e (x+y) = e x * e y := by
    unfold e
    rw [Complex.ofReal_add, mul_add, Complex.exp_add]
  have eint (n : ℤ) : e n = 1 := by
    unfold e
    rw [Complex.ofReal_intCast, mul_comm, Complex.exp_int_mul_two_pi_mul_I]
  have powers (s : ℕ) : e (s * α) = (e α)^s := by
    unfold e
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, ← Complex.exp_nat_mul]
    congr 1
    ring
  have phase (x : ℝ) : e (-x) = (starRingEnd ℂ) (e x) := by
    unfold e
    rw [← Complex.exp_conj, Complex.ofReal_neg]
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring_nf
  have hcount : (∑ t ∈ range (2*h-1), (cnt t:ℂ) * e (-(t:ℝ) * α)) =
      ((starRingEnd ℂ) S)^2 := by
    let W := range h ×ˢ range h
    let f := fun p : ℕ × ℕ => p.1 + p.2
    have hm : ∀ p ∈ W, f p ∈ range (2*h-1) := by
      intro p hw
      simp only [W, mem_product, mem_range] at hw
      apply mem_range.mpr
      unfold f
      omega
    let v := fun i : ℕ => e (-(i:ℝ) * α)
    calc
      _ = ∑ t ∈ range (2*h-1), ∑ p ∈ W.filter (fun p => f p = t), v (f p) := by
        apply sum_congr rfl
        intro t _
        calc
          _ = ∑ _p ∈ W.filter (fun p => f p = t), v t := by
            rw [sum_const, nsmul_eq_mul]
          _ = _ := sum_congr rfl fun p hp' => by rw [(mem_filter.mp hp').2]
      _ = ∑ p ∈ W, v (f p) := sum_fiberwise_of_maps_to hm _
      _ = _ := by
        unfold W S
        rw [sum_product, pow_two, map_sum, sum_mul]
        apply sum_congr rfl
        intro i _
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        unfold v f
        simp only [Nat.cast_add]
        rw [← phase, ← phase, ← plus]
        congr 1
        ring
  have hupper : ‖S‖ ≤ (h:ℝ) := by
    unfold S
    apply (norm_sum_le _ _).trans
    simp [hnorm]
  have hzero : (∃ n : ℤ, α = n) → ‖S‖ = (h:ℝ) := by
    rintro ⟨n, hn⟩
    have he : e α = 1 := hn ▸ eint n
    unfold S
    simp_rw [powers, he, one_pow]
    rw [sum_const, card_range, nsmul_eq_mul, mul_one, Complex.norm_natCast]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold ghat
    rw [hcount, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
      Complex.norm_natCast, norm_pow, Complex.norm_conj]
    ring
  · apply (div_le_iff₀ (by positivity : 0 < 2 * (h:ℝ))).mpr
    nlinarith [pow_le_pow_left₀ (norm_nonneg S) hupper 2]
  · intro hni
    have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr fun he => hni ⟨round α, he⟩)
    have hl : 4*d ≤ ‖e α - 1‖ := by
      let β := α - (round α:ℝ)
      have he : e α = e β := by
        have e' := plus β (round α)
        rw [eint, mul_one, show β + (round α:ℝ) = α by unfold β; ring] at e'
        exact e'
      have ha : |Real.pi * β| ≤ Real.pi / 2 := by
        rw [abs_mul, abs_of_pos Real.pi_pos]
        nlinarith [mul_le_mul_of_nonneg_left (abs_sub_round α) Real.pi_pos.le]
      have hc := chordBound _ ha
      rw [abs_mul, abs_of_pos Real.pi_pos, Complex.ofReal_mul] at hc
      rw [he]
      unfold e
      rw [show 2*(Real.pi:ℂ)*Complex.I*β = 2 * ((Real.pi:ℂ)*β) * Complex.I by ring]
      apply le_trans _ hc
      change 4 * |β| ≤ _
      have := Real.pi_pos
      field_simp
      exact le_rfl
    have hgeom : S * (e α - 1) = (e α)^h - 1 := by
      unfold S
      simp_rw [powers]
      exact geom_sum_mul _ _
    have hu : ‖S‖ * (4*d) ≤ 2 := by
      apply (mul_le_mul_of_nonneg_left hl (norm_nonneg S)).trans
      rw [← norm_mul, hgeom]
      apply (norm_sub_le _ _).trans
      rw [norm_pow, hnorm, one_pow, norm_one]
      norm_num
    have hs : ‖S‖^2 * d^2 ≤ 1/4 := by
      have hv := pow_le_pow_left₀ (by positivity : 0 ≤ ‖S‖ * (4*d)) hu 2
      nlinarith
    field_simp
    nlinarith
  · intro hα
    rw [hzero hα]
    field_simp
