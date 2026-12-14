import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

namespace Conjectures.Goldbach.Dirichlet1839Aux

-- Part 1: Elementary trigonometric identities and Fourier bound via Mean Value Theorem

private lemma dirichlet_kernel_cos (M : ℕ) (x : ℝ) :
    2 * Real.sin (x / 2) * (1 / 2 + ∑ n ∈ Finset.Icc 1 M, Real.cos ((n : ℝ) * x)) =
      Real.sin (((M : ℝ) + 1 / 2) * x) := by
  induction M with
  | zero =>
    simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, add_zero,
      Nat.cast_zero, zero_add]
    rw [show (1 / 2 : ℝ) * x = x / 2 by ring]
    ring
  | succ M ih =>
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hlin :
        2 * Real.sin (x / 2) * (1 / 2 + (Real.cos (((M + 1 : ℕ) : ℝ) * x) +
          ∑ n ∈ Finset.Icc 1 M, Real.cos ((n : ℝ) * x))) =
        2 * Real.sin (x / 2) * (1 / 2 + ∑ n ∈ Finset.Icc 1 M, Real.cos ((n : ℝ) * x)) +
          2 * Real.sin (x / 2) * Real.cos (((M + 1 : ℕ) : ℝ) * x) := by ring
    rw [hlin, ih]
    have h1 : (((M : ℝ) + 1 / 2) * x) = (((M + 1 : ℕ) : ℝ) * x) - x / 2 := by push_cast; ring
    have h2 : ((((M + 1 : ℕ) : ℝ) + 1 / 2) * x) = (((M + 1 : ℕ) : ℝ) * x) + x / 2 := by
      push_cast; ring
    rw [h1, h2, Real.sin_sub, Real.sin_add]
    ring

private lemma sin_div_ge_on_interval {θ x : ℝ} (hθ0 : 0 < θ) (hθ2 : θ < 2 * Real.pi)
    (hx : x ∈ Set.Icc (min θ Real.pi) (max θ Real.pi)) :
    Real.sin (θ / 2) ≤ Real.sin (x / 2) := by
  rcases hx with ⟨hx1, hx2⟩
  by_cases hle : θ ≤ Real.pi
  · rw [min_eq_left hle] at hx1
    rw [max_eq_right hle] at hx2
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  · push Not at hle
    rw [min_eq_right hle.le] at hx1
    rw [max_eq_left hle.le] at hx2
    rw [← Real.sin_pi_sub (θ / 2), ← Real.sin_pi_sub (x / 2)]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)

private lemma sum_sin_div_approx (θ : ℝ) (hθ0 : 0 < θ) (hθ2 : θ < 2 * Real.pi) (M : ℕ) :
    |(∑ n ∈ Finset.Icc 1 M, Real.sin ((n : ℝ) * θ) / (n : ℝ)) - (Real.pi - θ) / 2| ≤
      (Real.pi / (2 * (Real.sin (θ / 2)) ^ 2) + 1 / Real.sin (θ / 2)) / (2 * (M : ℝ) + 1) := by
  have hsinθ_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h2M_pos : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
  let s : Set ℝ := Set.Icc (min θ Real.pi) (max θ Real.pi)
  let F : ℝ → ℝ := fun x => (∑ n ∈ Finset.Icc 1 M, Real.sin ((n : ℝ) * x) / (n : ℝ)) + x / 2
  let G : ℝ → ℝ := fun x =>
    -Real.cos (((M : ℝ) + 1 / 2) * x) / ((2 * (M : ℝ) + 1) * Real.sin (x / 2))
  let H : ℝ → ℝ := fun x => F x - G x
  let H' : ℝ → ℝ := fun x =>
    -Real.cos (((M : ℝ) + 1 / 2) * x) * Real.cos (x / 2) /
      (2 * (2 * (M : ℝ) + 1) * (Real.sin (x / 2)) ^ 2)
  have hderiv : ∀ x ∈ s, HasDerivWithinAt H (H' x) s x := by
    intro x hx
    have hsinx_pos : 0 < Real.sin (x / 2) := lt_of_lt_of_le hsinθ_pos (sin_div_ge_on_interval hθ0 hθ2 hx)
    have hF_deriv : HasDerivAt F (1 / 2 + ∑ n ∈ Finset.Icc 1 M, Real.cos ((n : ℝ) * x)) x := by
      have hsum : HasDerivAt (fun t => ∑ n ∈ Finset.Icc 1 M, Real.sin ((n : ℝ) * t) / (n : ℝ))
          (∑ n ∈ Finset.Icc 1 M, Real.cos ((n : ℝ) * x)) x := by
        have hterm : ∀ n ∈ Finset.Icc 1 M,
            HasDerivAt (fun t => Real.sin ((n : ℝ) * t) / (n : ℝ)) (Real.cos ((n : ℝ) * x)) x := by
          intro n hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := by
            have := (Finset.mem_Icc.mp hn).1
            exact_mod_cast (by omega : 0 < n)
          have h1 : HasDerivAt (fun t => (n : ℝ) * t) ((n : ℝ) * 1) x :=
            (hasDerivAt_id x).const_mul (n : ℝ)
          have h2 : HasDerivAt (fun t => Real.sin ((n : ℝ) * t)) (Real.cos ((n : ℝ) * x) * ((n : ℝ) * 1)) x :=
            (Real.hasDerivAt_sin ((n : ℝ) * x)).comp x h1
          have h3 := h2.div_const (n : ℝ)
          convert h3 using 1
          field_simp [hn_pos.ne']
        simpa using HasDerivAt.fun_sum hterm
      have hhalf : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
      have hadd := hsum.add hhalf
      convert hadd using 1
      ring
    have hG_deriv : HasDerivAt G
        (Real.sin (((M : ℝ) + 1 / 2) * x) / (2 * Real.sin (x / 2)) +
          Real.cos (((M : ℝ) + 1 / 2) * x) * Real.cos (x / 2) /
            (2 * (2 * (M : ℝ) + 1) * (Real.sin (x / 2)) ^ 2)) x := by
      have hu1 : HasDerivAt (fun t => ((M : ℝ) + 1 / 2) * t) (((M : ℝ) + 1 / 2) * 1) x :=
        (hasDerivAt_id x).const_mul ((M : ℝ) + 1 / 2)
      have hu2 : HasDerivAt (fun t => Real.cos (((M : ℝ) + 1 / 2) * t))
          (-Real.sin (((M : ℝ) + 1 / 2) * x) * (((M : ℝ) + 1 / 2) * 1)) x :=
        (Real.hasDerivAt_cos (((M : ℝ) + 1 / 2) * x)).comp x hu1
      have hu : HasDerivAt (fun t => -Real.cos (((M : ℝ) + 1 / 2) * t))
          (-(-Real.sin (((M : ℝ) + 1 / 2) * x) * (((M : ℝ) + 1 / 2) * 1))) x := hu2.neg
      have hv1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
      have hv2 : HasDerivAt (fun t => Real.sin (t / 2)) (Real.cos (x / 2) * (1 / 2)) x :=
        hv1.sin
      have hv : HasDerivAt (fun t => (2 * (M : ℝ) + 1) * Real.sin (t / 2))
          ((2 * (M : ℝ) + 1) * (Real.cos (x / 2) * (1 / 2))) x :=
        hv2.const_mul (2 * (M : ℝ) + 1)
      have hv_ne : (2 * (M : ℝ) + 1) * Real.sin (x / 2) ≠ 0 := mul_ne_zero h2M_pos.ne' hsinx_pos.ne'
      have hdiv := hu.div hv hv_ne
      convert hdiv using 1
      field_simp [h2M_pos.ne', hsinx_pos.ne']
      ring
    have hH_deriv := hF_deriv.sub hG_deriv
    have hker := dirichlet_kernel_cos M x
    have hF_eq : 1 / 2 + ∑ n ∈ Finset.Icc 1 M, Real.cos ((n : ℝ) * x) =
        Real.sin (((M : ℝ) + 1 / 2) * x) / (2 * Real.sin (x / 2)) := by
      rw [eq_div_iff (by positivity : 2 * Real.sin (x / 2) ≠ 0)]
      linarith
    have hsub_eq :
        (1 / 2 + ∑ n ∈ Finset.Icc 1 M, Real.cos ((n : ℝ) * x)) -
          (Real.sin (((M : ℝ) + 1 / 2) * x) / (2 * Real.sin (x / 2)) +
            Real.cos (((M : ℝ) + 1 / 2) * x) * Real.cos (x / 2) /
              (2 * (2 * (M : ℝ) + 1) * (Real.sin (x / 2)) ^ 2)) = H' x := by
      rw [hF_eq]; dsimp only [H']; ring
    rw [hsub_eq] at hH_deriv
    exact hH_deriv.hasDerivWithinAt
  have hbound : ∀ x ∈ s, ‖H' x‖ ≤ 1 / (2 * (2 * (M : ℝ) + 1) * (Real.sin (θ / 2)) ^ 2) := by
    intro x hx
    have hsin_le := sin_div_ge_on_interval hθ0 hθ2 hx
    have hsinx_pos : 0 < Real.sin (x / 2) := lt_of_lt_of_le hsinθ_pos hsin_le
    rw [Real.norm_eq_abs]
    dsimp only [H']
    rw [abs_div, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * (2 * (M : ℝ) + 1) * (Real.sin (x / 2)) ^ 2)]
    have hnum : |Real.cos (((M : ℝ) + 1 / 2) * x)| * |Real.cos (x / 2)| ≤ 1 := by
      calc |Real.cos (((M : ℝ) + 1 / 2) * x)| * |Real.cos (x / 2)|
          ≤ 1 * 1 := mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
        _ = 1 := one_mul 1
    have hden : 2 * (2 * (M : ℝ) + 1) * (Real.sin (θ / 2)) ^ 2 ≤
        2 * (2 * (M : ℝ) + 1) * (Real.sin (x / 2)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsinθ_pos.le hsin_le 2) (by positivity)
    exact div_le_div₀ (by norm_num) hnum (by positivity) hden
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc _ _)
    (show Real.pi ∈ s from ⟨min_le_right _ _, le_max_right _ _⟩)
    (show θ ∈ s from ⟨min_le_left _ _, le_max_left _ _⟩)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have hH_pi : H Real.pi = Real.pi / 2 := by
    dsimp only [H, F, G]
    have hF_pi : ∑ n ∈ Finset.Icc 1 M, Real.sin ((n : ℝ) * Real.pi) / (n : ℝ) = 0 := by
      apply Finset.sum_eq_zero; intro n _
      rw [Real.sin_nat_mul_pi, zero_div]
    have hcos_pi : Real.cos (((M : ℝ) + 1 / 2) * Real.pi) = 0 := by
      have : ((M : ℝ) + 1 / 2) * Real.pi = (M : ℝ) * Real.pi + Real.pi / 2 := by ring
      rw [this, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
    rw [hF_pi, hcos_pi]
    simp
  have hG_abs : |G θ| ≤ 1 / ((2 * (M : ℝ) + 1) * Real.sin (θ / 2)) := by
    dsimp only [G]
    rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < (2 * (M : ℝ) + 1) * Real.sin (θ / 2))]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)
  have hdist : |θ - Real.pi| ≤ Real.pi := by
    rw [abs_le]; constructor <;> linarith
  have hH_diff : |H θ - Real.pi / 2| ≤ Real.pi / (2 * (2 * (M : ℝ) + 1) * (Real.sin (θ / 2)) ^ 2) := by
    rw [hH_pi] at hmvt
    have h1 := mul_le_mul_of_nonneg_left hdist
      (by positivity : 0 ≤ 1 / (2 * (2 * (M : ℝ) + 1) * (Real.sin (θ / 2)) ^ 2))
    have h2 : 1 / (2 * (2 * (M : ℝ) + 1) * (Real.sin (θ / 2)) ^ 2) * Real.pi =
        Real.pi / (2 * (2 * (M : ℝ) + 1) * (Real.sin (θ / 2)) ^ 2) := by ring
    linarith
  have heq : (∑ n ∈ Finset.Icc 1 M, Real.sin ((n : ℝ) * θ) / (n : ℝ)) - (Real.pi - θ) / 2 =
      (H θ - Real.pi / 2) + G θ := by
    dsimp only [H, F]; ring
  rw [heq]
  have htri : |(H θ - Real.pi / 2) + G θ| ≤ |H θ - Real.pi / 2| + |G θ| := abs_add_le _ _
  have hsum_eq :
      Real.pi / (2 * (2 * (M : ℝ) + 1) * (Real.sin (θ / 2)) ^ 2) +
        1 / ((2 * (M : ℝ) + 1) * Real.sin (θ / 2)) =
      (Real.pi / (2 * (Real.sin (θ / 2)) ^ 2) + 1 / Real.sin (θ / 2)) / (2 * (M : ℝ) + 1) := by
    field_simp [h2M_pos.ne', hsinθ_pos.ne']
  linarith

private lemma sum_cos_step (t : ℝ) :
    ∀ N : ℕ, 2 * Real.sin (t / 2) * ∑ n ∈ Finset.range N, Real.cos ((n : ℝ) * t) =
      Real.sin (((N : ℝ) - 1 / 2) * t) - Real.sin (-(1 / 2 : ℝ) * t)
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, mul_add, sum_cos_step t N]
    have h1 : (((N : ℝ) - 1 / 2) * t) = (N : ℝ) * t - t / 2 := by ring
    have h2 : ((((N + 1 : ℕ) : ℝ) - 1 / 2) * t) = (N : ℝ) * t + t / 2 := by push_cast; ring
    rw [h1, h2, Real.sin_sub, Real.sin_add]
    ring

private lemma sum_cos_roots (p : ℕ) (hp : 0 < p) (k : ℤ) :
    ∑ n ∈ Finset.range p, Real.cos (2 * Real.pi * (k : ℝ) * (n : ℝ) / (p : ℝ)) =
      if (p : ℤ) ∣ k then (p : ℝ) else 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  by_cases hdvd : (p : ℤ) ∣ k
  · simp only [hdvd, ↓reduceIte]
    rcases hdvd with ⟨m, rfl⟩
    have h1 : ∀ n ∈ Finset.range p,
        Real.cos (2 * Real.pi * (((p : ℤ) * m : ℤ) : ℝ) * (n : ℝ) / (p : ℝ)) = 1 := by
      intro n _
      have heq : 2 * Real.pi * (((p : ℤ) * m : ℤ) : ℝ) * (n : ℝ) / (p : ℝ) =
          ((m * (n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; field_simp [hp_pos.ne']
      rw [heq, Real.cos_int_mul_two_pi]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · simp only [hdvd, ↓reduceIte]
    set t : ℝ := 2 * Real.pi * (k : ℝ) / (p : ℝ)
    have hsin_ne : Real.sin (t / 2) ≠ 0 := by
      intro hzero
      rw [Real.sin_eq_zero_iff] at hzero
      rcases hzero with ⟨m, hm⟩
      have h1 : (m : ℝ) * Real.pi = (k : ℝ) / (p : ℝ) * Real.pi := by
        dsimp only [t] at hm
        have : 2 * Real.pi * (k : ℝ) / (p : ℝ) / 2 = (k : ℝ) / (p : ℝ) * Real.pi := by ring
        linarith
      have h2 : (m : ℝ) = (k : ℝ) / (p : ℝ) := mul_right_cancel₀ Real.pi_ne_zero h1
      have h3 : (k : ℝ) = (p : ℝ) * (m : ℝ) := by
        have := (eq_div_iff hp_pos.ne').mp h2
        linarith
      have h4 : k = (p : ℤ) * m := by exact_mod_cast h3
      exact hdvd ⟨m, h4⟩
    have hrew : ∑ n ∈ Finset.range p, Real.cos (2 * Real.pi * (k : ℝ) * (n : ℝ) / (p : ℝ)) =
        ∑ n ∈ Finset.range p, Real.cos ((n : ℝ) * t) := by
      apply Finset.sum_congr rfl; intro n _; congr 1; dsimp only [t]; ring
    rw [hrew]
    have hstep := sum_cos_step t p
    have hper : Real.sin (((p : ℝ) - 1 / 2) * t) = Real.sin (-(1 / 2 : ℝ) * t) := by
      have : ((p : ℝ) - 1 / 2) * t = -(1 / 2 : ℝ) * t + (k : ℝ) * (2 * Real.pi) := by
        dsimp only [t]; field_simp [hp_pos.ne']; ring
      rw [this, Real.sin_add_int_mul_two_pi]
    rw [hper, sub_self] at hstep
    have hmul_ne : 2 * Real.sin (t / 2) ≠ 0 := mul_ne_zero (by norm_num) hsin_ne
    exact (mul_eq_zero.mp hstep).resolve_left hmul_ne

-- Part 2: Legendre symbol properties and real Gauss sum for p > 3, p ≡ 3 (mod 4)

private lemma legendre_eq_of_zmod_eq (p : ℕ) [Fact (Nat.Prime p)] {a b : ℤ}
    (h : (a : ZMod p) = (b : ZMod p)) : legendreSym p a = legendreSym p b := by
  simp only [legendreSym, h]

private lemma legendre_sq_one_of_not_dvd (p : ℕ) [Fact (Nat.Prime p)] (a : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) : legendreSym p a * legendreSym p a = 1 := by
  have hne : (a : ZMod p) ≠ 0 := by
    intro h0; exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0)
  rcases legendreSym.eq_one_or_neg_one p hne with h1 | h1 <;> simp [h1]

private lemma legendre_neg_one_of_mod4_eq3 (p : ℕ) [hp : Fact (Nat.Prime p)]
    (hp3 : 3 < p) (hp4 : Nat.mod p 4 = 3) : legendreSym p (-1) = -1 := by
  have hne : ((-1 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hd : (p : ℤ) ∣ (-1 : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd (-1) p).mp h0
    have h1 : (p : ℤ) ∣ 1 := dvd_neg.mp hd
    have hle : p ≤ 1 := by exact_mod_cast Int.le_of_dvd (by norm_num) h1
    omega
  have hpow := legendreSym.eq_pow p (-1)
  have hodd : Odd (p / 2) := by
    refine ⟨p / 4, ?_⟩
    have hdiv : 4 * (p / 4) + Nat.mod p 4 = p := Nat.div_add_mod p 4
    rw [hp4] at hdiv
    omega
  have hm1 : ((-1 : ZMod p) ^ (p / 2)) = -1 := hodd.neg_one_pow
  rw [Int.cast_neg, Int.cast_one, hm1] at hpow
  rcases legendreSym.eq_one_or_neg_one p hne with h1 | h1
  · exfalso
    rw [h1, Int.cast_one] at hpow
    have h2 : ((2 : ℤ) : ZMod p) = 0 := by
      have h11 : (1 : ZMod p) + (1 : ZMod p) = 0 := by linear_combination hpow
      rw [show ((2 : ℤ) : ZMod p) = (1 : ZMod p) + (1 : ZMod p) by norm_num]
      exact h11
    have hd2 : (p : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp h2
    have hle : p ≤ 2 := by exact_mod_cast Int.le_of_dvd (by norm_num) hd2
    omega
  · exact h1

private lemma legendre_sub_self (p : ℕ) [Fact (Nat.Prime p)] (hp3 : 3 < p) (hp4 : Nat.mod p 4 = 3)
    (a : ℕ) (ha : a ≤ p) : legendreSym p ((p - a : ℕ) : ℤ) = -legendreSym p (a : ℤ) := by
  have hz : (((p - a : ℕ) : ℤ) : ZMod p) = ((-a : ℤ) : ZMod p) := by
    rw [Int.cast_natCast, Nat.cast_sub ha, ZMod.natCast_self, zero_sub, Int.cast_neg, Int.cast_natCast]
  rw [legendre_eq_of_zmod_eq p hz, show (-a : ℤ) = (-1 : ℤ) * (a : ℤ) by ring,
    legendreSym.mul, legendre_neg_one_of_mod4_eq3 p hp3 hp4]
  ring

private lemma sum_legendre_Icc_eq_zero (p : ℕ) [Fact (Nat.Prime p)] (hp3 : 3 < p)
    (hp4 : Nat.mod p 4 = 3) : ∑ a ∈ Finset.Icc 1 (p - 1), legendreSym p (a : ℤ) = 0 := by
  have hrev :
      ∑ a ∈ Finset.Icc 1 (p - 1), legendreSym p (a : ℤ) =
        ∑ a ∈ Finset.Icc 1 (p - 1), legendreSym p ((p - a : ℕ) : ℤ) := by
    refine Finset.sum_bij (fun a _ => p - a) ?_ ?_ ?_ ?_
    · intro a ha; rw [Finset.mem_Icc] at ha ⊢; omega
    · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
    · intro b hb; refine ⟨p - b, ?_, ?_⟩
      · rw [Finset.mem_Icc] at hb ⊢; omega
      · rw [Finset.mem_Icc] at hb; omega
    · intro a ha
      have ha' := Finset.mem_Icc.mp ha
      congr 1; omega
  have hneg :
      ∑ a ∈ Finset.Icc 1 (p - 1), legendreSym p ((p - a : ℕ) : ℤ) =
        -(∑ a ∈ Finset.Icc 1 (p - 1), legendreSym p (a : ℤ)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro a ha
    have ha' := Finset.mem_Icc.mp ha
    exact legendre_sub_self p hp3 hp4 a (by omega)
  linarith

private lemma dvd_sum_mul_legendre (p : ℕ) [hp : Fact (Nat.Prime p)] (hp3 : 3 < p) :
    (p : ℤ) ∣ ∑ a ∈ Finset.Icc 1 (p - 1), (a : ℤ) * legendreSym p (a : ℤ) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have hpow :
      ∑ a ∈ Finset.Icc 1 (p - 1), (a : ZMod p) * (legendreSym p (a : ℤ) : ZMod p) =
        ∑ a ∈ Finset.Icc 1 (p - 1), (a : ZMod p) ^ (p / 2 + 1) := by
    apply Finset.sum_congr rfl; intro a _
    rw [legendreSym.eq_pow, Int.cast_natCast, pow_succ']
  rw [hpow]
  have hunits :
      ∑ a ∈ Finset.Icc 1 (p - 1), (a : ZMod p) ^ (p / 2 + 1) =
        ∑ u : (ZMod p)ˣ, ((u : ZMod p) ^ (p / 2 + 1)) := by
    symm
    refine Finset.sum_bij (fun u _ => (u : ZMod p).val) ?_ ?_ ?_ ?_
    · intro u _
      have hne : (u : ZMod p) ≠ 0 := Units.ne_zero u
      have hval_ne : (u : ZMod p).val ≠ 0 := by
        intro h0
        apply hne
        rw [← ZMod.natCast_zmod_val (u : ZMod p), h0, Nat.cast_zero]
      have hlt : (u : ZMod p).val < p := ZMod.val_lt _
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro u _ v _ huv
      ext
      rw [← ZMod.natCast_zmod_val (u : ZMod p), ← ZMod.natCast_zmod_val (v : ZMod p), huv]
    · intro a ha
      have ha' := Finset.mem_Icc.mp ha
      have hne : (a : ZMod p) ≠ 0 := by
        intro h0
        have hd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp h0
        have hle := Nat.le_of_dvd (by omega) hd
        omega
      refine ⟨Units.mk0 (a : ZMod p) hne, Finset.mem_univ _, ?_⟩
      simp only [Units.val_mk0]
      exact ZMod.val_natCast_of_lt (by omega)
    · intro u _
      rw [ZMod.natCast_zmod_val]
  rw [hunits]
  rcases IsCyclic.exists_generator (α := (ZMod p)ˣ) with ⟨g, hg⟩
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hp5 : 5 ≤ p := by
    have hne4 : p ≠ 4 := by intro h4; subst h4; exact absurd hp.out (by decide)
    omega
  have hk_lt : p / 2 + 1 < orderOf g := by rw [hord]; omega
  have hg_ne1 : g ^ (p / 2 + 1) ≠ 1 := by
    intro h1
    have hdvd := orderOf_dvd_iff_pow_eq_one.mpr h1
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hg_val_ne1 : ((g : ZMod p) ^ (p / 2 + 1)) ≠ 1 := by
    intro h1
    apply hg_ne1
    ext
    simpa using h1
  set S : ZMod p := ∑ u : (ZMod p)ˣ, ((u : ZMod p) ^ (p / 2 + 1))
  have hmul : ((g : ZMod p) ^ (p / 2 + 1)) * S = S := by
    dsimp only [S]
    rw [Finset.mul_sum]
    have h1 :
        ∑ u : (ZMod p)ˣ, ((g : ZMod p) ^ (p / 2 + 1)) * ((u : ZMod p) ^ (p / 2 + 1)) =
          ∑ u : (ZMod p)ˣ, (((g * u : (ZMod p)ˣ) : ZMod p) ^ (p / 2 + 1)) := by
      apply Finset.sum_congr rfl; intro u _
      rw [Units.val_mul, mul_pow]
    rw [h1]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
  have hsub : (((g : ZMod p) ^ (p / 2 + 1)) - 1) * S = 0 := by linear_combination hmul
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hg_val_ne1)

private lemma gauss_real_fourier (p : ℕ) [hp : Fact (Nat.Prime p)] (n : ℕ) :
    let G : ℝ := ∑ a ∈ Finset.Icc 1 (p - 1),
      (legendreSym p (a : ℤ) : ℝ) * Real.sin (2 * Real.pi * (a : ℝ) / (p : ℝ))
    ∑ a ∈ Finset.Icc 1 (p - 1),
      (legendreSym p (a : ℤ) : ℝ) * Real.sin (2 * Real.pi * (a : ℝ) * (n : ℝ) / (p : ℝ)) =
      (legendreSym p (n : ℤ) : ℝ) * G := by
  intro G
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  by_cases hdvd : p ∣ n
  · rcases hdvd with ⟨m, rfl⟩
    have hleg : legendreSym p ((p * m : ℕ) : ℤ) = 0 := by
      have hz : (((p * m : ℕ) : ℤ) : ZMod p) = ((0 : ℤ) : ZMod p) := by push_cast; simp
      rw [legendre_eq_of_zmod_eq p hz, legendreSym.at_zero]
    rw [hleg, Int.cast_zero, zero_mul]
    apply Finset.sum_eq_zero; intro a _
    have harg : 2 * Real.pi * (a : ℝ) * ((p * m : ℕ) : ℝ) / (p : ℝ) =
        ((2 * a * m : ℕ) : ℝ) * Real.pi := by push_cast; field_simp [hp_pos.ne']
    rw [harg, Real.sin_nat_mul_pi, mul_zero]
  · have hn_ne : (n : ZMod p) ≠ 0 := by
      intro h0; exact hdvd ((ZMod.natCast_eq_zero_iff n p).mp h0)
    have hndvdZ : ¬ (p : ℤ) ∣ (n : ℤ) := by exact_mod_cast hdvd
    have hnsq : (legendreSym p (n : ℤ) : ℝ) * (legendreSym p (n : ℤ) : ℝ) = 1 := by
      exact_mod_cast legendre_sq_one_of_not_dvd p (n : ℤ) hndvdZ
    dsimp only [G]
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun a _ => ((a : ZMod p) * (n : ZMod p)).val) ?_ ?_ ?_ ?_
    · intro a ha
      have ha' := Finset.mem_Icc.mp ha
      have ha_ne : (a : ZMod p) ≠ 0 := by
        intro h0
        have hd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp h0
        have hle := Nat.le_of_dvd (by omega) hd
        omega
      have hprod_ne : (a : ZMod p) * (n : ZMod p) ≠ 0 := mul_ne_zero ha_ne hn_ne
      have hval_ne : ((a : ZMod p) * (n : ZMod p)).val ≠ 0 := by
        intro h0; apply hprod_ne
        rw [← ZMod.natCast_zmod_val ((a : ZMod p) * (n : ZMod p)), h0, Nat.cast_zero]
      have hlt := ZMod.val_lt ((a : ZMod p) * (n : ZMod p))
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a ha b hb hab
      have ha' := Finset.mem_Icc.mp ha
      have hb' := Finset.mem_Icc.mp hb
      have hz : (a : ZMod p) * (n : ZMod p) = (b : ZMod p) * (n : ZMod p) := by
        rw [← ZMod.natCast_zmod_val ((a : ZMod p) * (n : ZMod p)),
          ← ZMod.natCast_zmod_val ((b : ZMod p) * (n : ZMod p)), hab]
      have hab_z : (a : ZMod p) = (b : ZMod p) := mul_right_cancel₀ hn_ne hz
      have h1 : ((a : ZMod p)).val = a := ZMod.val_natCast_of_lt (by omega)
      have h2 : ((b : ZMod p)).val = b := ZMod.val_natCast_of_lt (by omega)
      rw [← h1, ← h2, hab_z]
    · intro b hb
      have hb' := Finset.mem_Icc.mp hb
      have hb_ne : (b : ZMod p) ≠ 0 := by
        intro h0
        have hd : p ∣ b := (ZMod.natCast_eq_zero_iff b p).mp h0
        have hle := Nat.le_of_dvd (by omega) hd
        omega
      set a0 : ℕ := ((b : ZMod p) * (n : ZMod p)⁻¹).val
      have ha0_ne : (b : ZMod p) * (n : ZMod p)⁻¹ ≠ 0 := mul_ne_zero hb_ne (inv_ne_zero hn_ne)
      have ha0_val_ne : a0 ≠ 0 := by
        intro h0; apply ha0_ne
        have hcast0 : (a0 : ZMod p) = (b : ZMod p) * (n : ZMod p)⁻¹ := ZMod.natCast_zmod_val _
        rw [← hcast0, h0, Nat.cast_zero]
      have ha0_lt : a0 < p := ZMod.val_lt _
      refine ⟨a0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      have hcast : (a0 : ZMod p) = (b : ZMod p) * (n : ZMod p)⁻¹ := ZMod.natCast_zmod_val _
      rw [hcast, mul_assoc, inv_mul_cancel₀ hn_ne, mul_one]
      exact ZMod.val_natCast_of_lt (by omega)
    · intro a _
      set b : ℕ := ((a : ZMod p) * (n : ZMod p)).val
      have hbz : ((b : ℤ) : ZMod p) = (((a : ℤ) * (n : ℤ) : ℤ) : ZMod p) := by
        rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
      have hleg_b : legendreSym p (b : ℤ) = legendreSym p (a : ℤ) * legendreSym p (n : ℤ) := by
        rw [legendre_eq_of_zmod_eq p hbz, legendreSym.mul]
      have hleg_a : (legendreSym p (a : ℤ) : ℝ) =
          (legendreSym p (n : ℤ) : ℝ) * (legendreSym p (b : ℤ) : ℝ) := by
        rw [hleg_b, Int.cast_mul]
        linear_combination (legendreSym p (a : ℤ) : ℝ) * (-hnsq)
      have hdvd_diff : (p : ℤ) ∣ ((a : ℤ) * (n : ℤ) - (b : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [← Int.cast_natCast b, hbz]; push_cast; ring
      rcases hdvd_diff with ⟨q, hq⟩
      have hsin_eq : Real.sin (2 * Real.pi * (a : ℝ) * (n : ℝ) / (p : ℝ)) =
          Real.sin (2 * Real.pi * (b : ℝ) / (p : ℝ)) := by
        have harg : 2 * Real.pi * (a : ℝ) * (n : ℝ) / (p : ℝ) =
            2 * Real.pi * (b : ℝ) / (p : ℝ) + (q : ℝ) * (2 * Real.pi) := by
          have hqR : (a : ℝ) * (n : ℝ) - (b : ℝ) = (p : ℝ) * (q : ℝ) := by exact_mod_cast hq
          field_simp [hp_pos.ne']
          linarith
        rw [harg, Real.sin_add_int_mul_two_pi]
      rw [hsin_eq, hleg_a, mul_assoc]

private lemma gauss_real_sq (p : ℕ) [hp : Fact (Nat.Prime p)] (hp3 : 3 < p) (hp4 : Nat.mod p 4 = 3) :
    (∑ a ∈ Finset.Icc 1 (p - 1),
      (legendreSym p (a : ℤ) : ℝ) * Real.sin (2 * Real.pi * (a : ℝ) / (p : ℝ))) ^ 2 = (p : ℝ) := by
  set G : ℝ := ∑ a ∈ Finset.Icc 1 (p - 1),
    (legendreSym p (a : ℤ) : ℝ) * Real.sin (2 * Real.pi * (a : ℝ) / (p : ℝ))
  have hp_pos : 0 < p := hp.out.pos
  have hlhs :
      ∑ n ∈ Finset.range p, ((legendreSym p (n : ℤ) : ℝ) * G) ^ 2 = ((p - 1 : ℕ) : ℝ) * G ^ 2 := by
    have hsplit : Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h0 : ((legendreSym p ((0 : ℕ) : ℤ) : ℝ) * G) ^ 2 = 0 := by simp
    rw [h0, zero_add]
    have hconst : ∀ n ∈ Finset.Icc 1 (p - 1), ((legendreSym p (n : ℤ) : ℝ) * G) ^ 2 = G ^ 2 := by
      intro n hn
      have hn' := Finset.mem_Icc.mp hn
      have hndvd : ¬ (p : ℤ) ∣ (n : ℤ) := by
        intro hd
        have hdN : p ∣ n := by exact_mod_cast hd
        have hle := Nat.le_of_dvd (by omega) hdN
        omega
      have hsq : (legendreSym p (n : ℤ) : ℝ) ^ 2 = 1 := by
        rw [sq]; exact_mod_cast legendre_sq_one_of_not_dvd p (n : ℤ) hndvd
      rw [mul_pow, hsq, one_mul]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : p - 1 + 1 - 1 = p - 1 := by omega
    rw [hcard]
  have hrhs :
      2 * ∑ n ∈ Finset.range p, ((legendreSym p (n : ℤ) : ℝ) * G) ^ 2 =
        2 * (p : ℝ) * ((p - 1 : ℕ) : ℝ) := by
    have hrew :
        ∑ n ∈ Finset.range p, ((legendreSym p (n : ℤ) : ℝ) * G) ^ 2 =
          ∑ n ∈ Finset.range p,
            (∑ a ∈ Finset.Icc 1 (p - 1),
              (legendreSym p (a : ℤ) : ℝ) * Real.sin (2 * Real.pi * (a : ℝ) * (n : ℝ) / (p : ℝ))) ^ 2 := by
      apply Finset.sum_congr rfl; intro n _
      rw [← gauss_real_fourier p n]
    rw [hrew]
    have hexp :
        2 * ∑ n ∈ Finset.range p,
            (∑ a ∈ Finset.Icc 1 (p - 1),
              (legendreSym p (a : ℤ) : ℝ) * Real.sin (2 * Real.pi * (a : ℝ) * (n : ℝ) / (p : ℝ))) ^ 2 =
          ∑ a ∈ Finset.Icc 1 (p - 1), ∑ b ∈ Finset.Icc 1 (p - 1),
            (legendreSym p (a : ℤ) : ℝ) * (legendreSym p (b : ℤ) : ℝ) *
              (∑ n ∈ Finset.range p,
                (Real.cos (2 * Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * (n : ℝ) / (p : ℝ)) -
                  Real.cos (2 * Real.pi * (((a : ℤ) + (b : ℤ) : ℤ) : ℝ) * (n : ℝ) / (p : ℝ)))) := by
      have hinner : ∀ n ∈ Finset.range p,
          2 * (∑ a ∈ Finset.Icc 1 (p - 1),
              (legendreSym p (a : ℤ) : ℝ) * Real.sin (2 * Real.pi * (a : ℝ) * (n : ℝ) / (p : ℝ))) ^ 2 =
            ∑ a ∈ Finset.Icc 1 (p - 1), ∑ b ∈ Finset.Icc 1 (p - 1),
              (legendreSym p (a : ℤ) : ℝ) * (legendreSym p (b : ℤ) : ℝ) *
                (Real.cos (2 * Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * (n : ℝ) / (p : ℝ)) -
                  Real.cos (2 * Real.pi * (((a : ℤ) + (b : ℤ) : ℤ) : ℝ) * (n : ℝ) / (p : ℝ))) := by
        intro n _
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _
        have htrig :
            2 * (Real.sin (2 * Real.pi * (a : ℝ) * (n : ℝ) / (p : ℝ)) *
              Real.sin (2 * Real.pi * (b : ℝ) * (n : ℝ) / (p : ℝ))) =
              Real.cos (2 * Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * (n : ℝ) / (p : ℝ)) -
                Real.cos (2 * Real.pi * (((a : ℤ) + (b : ℤ) : ℤ) : ℝ) * (n : ℝ) / (p : ℝ)) := by
          have h1 : 2 * Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * (n : ℝ) / (p : ℝ) =
              2 * Real.pi * (a : ℝ) * (n : ℝ) / (p : ℝ) - 2 * Real.pi * (b : ℝ) * (n : ℝ) / (p : ℝ) := by
            push_cast; ring
          have h2 : 2 * Real.pi * (((a : ℤ) + (b : ℤ) : ℤ) : ℝ) * (n : ℝ) / (p : ℝ) =
              2 * Real.pi * (a : ℝ) * (n : ℝ) / (p : ℝ) + 2 * Real.pi * (b : ℝ) * (n : ℝ) / (p : ℝ) := by
            push_cast; ring
          rw [h1, h2, Real.cos_sub, Real.cos_add]
          ring
        linear_combination (legendreSym p (a : ℤ) : ℝ) * (legendreSym p (b : ℤ) : ℝ) * htrig
      rw [Finset.mul_sum, Finset.sum_congr rfl hinner, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.mul_sum]
    rw [hexp]
    have houter : ∀ a ∈ Finset.Icc 1 (p - 1),
        ∑ b ∈ Finset.Icc 1 (p - 1),
          (legendreSym p (a : ℤ) : ℝ) * (legendreSym p (b : ℤ) : ℝ) *
            (∑ n ∈ Finset.range p,
              (Real.cos (2 * Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * (n : ℝ) / (p : ℝ)) -
                Real.cos (2 * Real.pi * (((a : ℤ) + (b : ℤ) : ℤ) : ℝ) * (n : ℝ) / (p : ℝ)))) =
          2 * (p : ℝ) := by
      intro a ha
      have ha' := Finset.mem_Icc.mp ha
      have ha_ndvd : ¬ (p : ℤ) ∣ (a : ℤ) := by
        intro hd
        have hdN : p ∣ a := by exact_mod_cast hd
        have hle := Nat.le_of_dvd (by omega) hdN
        omega
      have ha_sq : (legendreSym p (a : ℤ) : ℝ) * (legendreSym p (a : ℤ) : ℝ) = 1 := by
        exact_mod_cast legendre_sq_one_of_not_dvd p (a : ℤ) ha_ndvd
      have hterm : ∀ b ∈ Finset.Icc 1 (p - 1),
          (legendreSym p (a : ℤ) : ℝ) * (legendreSym p (b : ℤ) : ℝ) *
            (∑ n ∈ Finset.range p,
              (Real.cos (2 * Real.pi * (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * (n : ℝ) / (p : ℝ)) -
                Real.cos (2 * Real.pi * (((a : ℤ) + (b : ℤ) : ℤ) : ℝ) * (n : ℝ) / (p : ℝ)))) =
            (if b = a then (p : ℝ) else 0) + (if b = p - a then (p : ℝ) else 0) := by
        intro b hb
        have hb' := Finset.mem_Icc.mp hb
        rw [Finset.sum_sub_distrib, sum_cos_roots p hp_pos ((a : ℤ) - (b : ℤ)),
          sum_cos_roots p hp_pos ((a : ℤ) + (b : ℤ))]
        have hiff1 : ((p : ℤ) ∣ (a : ℤ) - (b : ℤ)) ↔ b = a := by
          constructor
          · rintro ⟨q, hq⟩
            have hlt : -((p : ℤ)) < (a : ℤ) - (b : ℤ) ∧ (a : ℤ) - (b : ℤ) < (p : ℤ) := by omega
            have hq0 : q = 0 := by nlinarith
            subst hq0; omega
          · rintro rfl; simp
        have hiff2 : ((p : ℤ) ∣ (a : ℤ) + (b : ℤ)) ↔ b = p - a := by
          constructor
          · rintro ⟨q, hq⟩
            have hlt : (0 : ℤ) < (a : ℤ) + (b : ℤ) ∧ (a : ℤ) + (b : ℤ) < 2 * (p : ℤ) := by omega
            have hq1 : q = 1 := by nlinarith
            subst hq1; omega
          · rintro rfl
            refine ⟨1, ?_⟩; omega
        simp only [hiff1, hiff2]
        have hp_div4 : 4 * (p / 4) + Nat.mod p 4 = p := Nat.div_add_mod p 4
        rw [hp4] at hp_div4
        by_cases hba : b = a <;> by_cases hbp : b = p - a
        · exfalso; omega
        · simp only [hbp, ↓reduceIte]
          simp only [hba, ↓reduceIte, sub_zero, add_zero]
          rw [ha_sq, one_mul]
        · simp only [hba, ↓reduceIte]
          simp only [hbp, ↓reduceIte, zero_sub, zero_add]
          have hsub : (legendreSym p ((p - a : ℕ) : ℤ) : ℝ) = -(legendreSym p (a : ℤ) : ℝ) := by
            exact_mod_cast legendre_sub_self p hp3 hp4 a (by omega)
          rw [hsub]
          linear_combination (p : ℝ) * ha_sq
        · simp [hba, hbp]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hmem_a : a ∈ Finset.Icc 1 (p - 1) := ha
      have hmem_pa : p - a ∈ Finset.Icc 1 (p - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [Finset.sum_ite_eq' _ a, Finset.sum_ite_eq' _ (p - a)]
      simp only [hmem_a, hmem_pa, ↓reduceIte]
      ring
    rw [Finset.sum_congr rfl houter, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : p - 1 + 1 - 1 = p - 1 := by omega
    rw [hcard]; ring
  rw [hlhs] at hrhs
  have hpm1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
  nlinarith

-- Part 3: Convergence of finite sums with explicit O(1/M) error

private lemma dirichlet_L_explicit_rate (p : ℕ) [hp : Fact (Nat.Prime p)] (hp3 : 3 < p)
    (hp4 : Nat.mod p 4 = 3) :
    let G : ℝ := ∑ a ∈ Finset.Icc 1 (p - 1),
      (legendreSym p (a : ℤ) : ℝ) * Real.sin (2 * Real.pi * (a : ℝ) / (p : ℝ))
    let L : ℝ := -(Real.pi / ((p : ℝ) * G)) *
      ∑ a ∈ Finset.Icc 1 (p - 1), (a : ℝ) * (legendreSym p (a : ℤ) : ℝ)
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
      |(∑ n ∈ Finset.Icc 1 M, (legendreSym p (n : ℤ) : ℝ) / (n : ℝ)) - L| ≤ C / (M : ℝ) := by
  intro G L
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hGsq : G ^ 2 = (p : ℝ) := gauss_real_sq p hp3 hp4
  have hG_ne : G ≠ 0 := by intro h0; rw [h0] at hGsq; nlinarith
  have hGabs_pos : 0 < |G| := abs_pos.mpr hG_ne
  let c_a : ℕ → ℝ := fun a =>
    Real.pi / (2 * (Real.sin (2 * Real.pi * (a : ℝ) / (p : ℝ) / 2)) ^ 2) +
      1 / Real.sin (2 * Real.pi * (a : ℝ) / (p : ℝ) / 2)
  let C : ℝ := (1 + ∑ a ∈ Finset.Icc 1 (p - 1), c_a a) / |G|
  have hca_pos : ∀ a ∈ Finset.Icc 1 (p - 1), 0 < c_a a := by
    intro a ha
    have ha' := Finset.mem_Icc.mp ha
    have hθ0 : 0 < 2 * Real.pi * (a : ℝ) / (p : ℝ) := by
      have : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
      positivity
    have hθ2 : 2 * Real.pi * (a : ℝ) / (p : ℝ) < 2 * Real.pi := by
      have hlt : (a : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : a < p)
      rw [div_lt_iff₀ hp_pos]
      nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin (2 * Real.pi * (a : ℝ) / (p : ℝ) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    dsimp only [c_a]
    positivity
  have hC_pos : 0 < C := by
    dsimp only [C]
    have hsum_nn : 0 ≤ ∑ a ∈ Finset.Icc 1 (p - 1), c_a a :=
      Finset.sum_nonneg (fun a ha => (hca_pos a ha).le)
    positivity
  refine ⟨C, hC_pos, fun M hM => ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hGL : G * L =
      ∑ a ∈ Finset.Icc 1 (p - 1),
        (legendreSym p (a : ℤ) : ℝ) * ((Real.pi - 2 * Real.pi * (a : ℝ) / (p : ℝ)) / 2) := by
    have hsum0 : ∑ a ∈ Finset.Icc 1 (p - 1), (legendreSym p (a : ℤ) : ℝ) = 0 := by
      exact_mod_cast sum_legendre_Icc_eq_zero p hp3 hp4
    have hrew :
        ∑ a ∈ Finset.Icc 1 (p - 1),
            (legendreSym p (a : ℤ) : ℝ) * ((Real.pi - 2 * Real.pi * (a : ℝ) / (p : ℝ)) / 2) =
          (Real.pi / 2) * (∑ a ∈ Finset.Icc 1 (p - 1), (legendreSym p (a : ℤ) : ℝ)) -
          (Real.pi / (p : ℝ)) *
            (∑ a ∈ Finset.Icc 1 (p - 1), (a : ℝ) * (legendreSym p (a : ℤ) : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro a _; ring
    rw [hrew, hsum0, mul_zero, zero_sub]
    dsimp only [L]
    field_simp [hp_pos.ne', hG_ne]
  have hGsum :
      G * (∑ n ∈ Finset.Icc 1 M, (legendreSym p (n : ℤ) : ℝ) / (n : ℝ)) =
        ∑ a ∈ Finset.Icc 1 (p - 1),
          (legendreSym p (a : ℤ) : ℝ) *
            (∑ n ∈ Finset.Icc 1 M, Real.sin ((n : ℝ) * (2 * Real.pi * (a : ℝ) / (p : ℝ))) / (n : ℝ)) := by
    rw [Finset.mul_sum]
    have h1 :
        ∑ n ∈ Finset.Icc 1 M, G * ((legendreSym p (n : ℤ) : ℝ) / (n : ℝ)) =
          ∑ n ∈ Finset.Icc 1 M,
            ∑ a ∈ Finset.Icc 1 (p - 1),
              (legendreSym p (a : ℤ) : ℝ) *
                (Real.sin ((n : ℝ) * (2 * Real.pi * (a : ℝ) / (p : ℝ))) / (n : ℝ)) := by
      apply Finset.sum_congr rfl; intro n _
      have hfour := gauss_real_fourier p n
      have hmul : G * ((legendreSym p (n : ℤ) : ℝ) / (n : ℝ)) =
          ((legendreSym p (n : ℤ) : ℝ) * G) / (n : ℝ) := by ring
      rw [hmul, ← hfour, Finset.sum_div]
      apply Finset.sum_congr rfl; intro a _
      have harg : 2 * Real.pi * (a : ℝ) * (n : ℝ) / (p : ℝ) =
          (n : ℝ) * (2 * Real.pi * (a : ℝ) / (p : ℝ)) := by ring
      rw [harg]; ring
    rw [h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum]
  have hdiff :
      |G * ((∑ n ∈ Finset.Icc 1 M, (legendreSym p (n : ℤ) : ℝ) / (n : ℝ)) - L)| ≤
        (∑ a ∈ Finset.Icc 1 (p - 1), c_a a) / (2 * (M : ℝ) + 1) := by
    rw [mul_sub, hGsum, hGL, ← Finset.sum_sub_distrib]
    calc |∑ a ∈ Finset.Icc 1 (p - 1),
            ((legendreSym p (a : ℤ) : ℝ) *
              (∑ n ∈ Finset.Icc 1 M, Real.sin ((n : ℝ) * (2 * Real.pi * (a : ℝ) / (p : ℝ))) / (n : ℝ)) -
              (legendreSym p (a : ℤ) : ℝ) * ((Real.pi - 2 * Real.pi * (a : ℝ) / (p : ℝ)) / 2))|
        ≤ ∑ a ∈ Finset.Icc 1 (p - 1),
            |(legendreSym p (a : ℤ) : ℝ) *
              (∑ n ∈ Finset.Icc 1 M, Real.sin ((n : ℝ) * (2 * Real.pi * (a : ℝ) / (p : ℝ))) / (n : ℝ)) -
              (legendreSym p (a : ℤ) : ℝ) * ((Real.pi - 2 * Real.pi * (a : ℝ) / (p : ℝ)) / 2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ Finset.Icc 1 (p - 1), c_a a / (2 * (M : ℝ) + 1) := by
          apply Finset.sum_le_sum; intro a ha
          have ha' := Finset.mem_Icc.mp ha
          have hθ0 : 0 < 2 * Real.pi * (a : ℝ) / (p : ℝ) := by
            have : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
            positivity
          have hθ2 : 2 * Real.pi * (a : ℝ) / (p : ℝ) < 2 * Real.pi := by
            have hlt : (a : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : a < p)
            rw [div_lt_iff₀ hp_pos]
            nlinarith [Real.pi_pos]
          rw [← mul_sub, abs_mul]
          have hleg_abs : |(legendreSym p (a : ℤ) : ℝ)| ≤ 1 := by
            have hndvd : ¬ (p : ℤ) ∣ (a : ℤ) := by
              intro hd
              have hdN : p ∣ a := by exact_mod_cast hd
              have hle := Nat.le_of_dvd (by omega) hdN
              omega
            have hsq : (legendreSym p (a : ℤ) : ℝ) ^ 2 = 1 := by
              rw [sq]; exact_mod_cast legendre_sq_one_of_not_dvd p (a : ℤ) hndvd
            rw [← sq_abs] at hsq
            nlinarith [abs_nonneg (legendreSym p (a : ℤ) : ℝ)]
          have happ := sum_sin_div_approx (2 * Real.pi * (a : ℝ) / (p : ℝ)) hθ0 hθ2 M
          have hmul := mul_le_mul hleg_abs happ (abs_nonneg _) (by norm_num)
          simpa only [one_mul, c_a] using hmul
      _ = (∑ a ∈ Finset.Icc 1 (p - 1), c_a a) / (2 * (M : ℝ) + 1) := by rw [Finset.sum_div]
  rw [abs_mul] at hdiff
  have hdiv : |(∑ n ∈ Finset.Icc 1 M, (legendreSym p (n : ℤ) : ℝ) / (n : ℝ)) - L| ≤
      ((∑ a ∈ Finset.Icc 1 (p - 1), c_a a) / (2 * (M : ℝ) + 1)) / |G| := by
    rw [le_div_iff₀ hGabs_pos]; linarith
  have hsum_nn : 0 ≤ ∑ a ∈ Finset.Icc 1 (p - 1), c_a a :=
    Finset.sum_nonneg (fun a ha => (hca_pos a ha).le)
  have h1 : (∑ a ∈ Finset.Icc 1 (p - 1), c_a a) / (2 * (M : ℝ) + 1) ≤
      (1 + ∑ a ∈ Finset.Icc 1 (p - 1), c_a a) / (M : ℝ) :=
    div_le_div₀ (by linarith) (by linarith) hM_pos (by linarith)
  have h2 := div_le_div_of_nonneg_right h1 hGabs_pos.le
  have h3 : ((1 + ∑ a ∈ Finset.Icc 1 (p - 1), c_a a) / (M : ℝ)) / |G| = C / (M : ℝ) := by
    dsimp only [C]; ring
  linarith

-- Part 4: Positivity L > 0 via Dirichlet's hyperbola method

private lemma sum_legendre_block_zero (p : ℕ) [hp : Fact (Nat.Prime p)] (hp3 : 3 < p)
    (hp4 : Nat.mod p 4 = 3) (k : ℕ) :
    ∑ n ∈ Finset.Ico k (k + p), (legendreSym p (n : ℤ) : ℝ) = 0 := by
  have hbij :
      ∑ n ∈ Finset.Ico k (k + p), (legendreSym p (n : ℤ) : ℝ) =
        ∑ r ∈ Finset.range p, (legendreSym p (r : ℤ) : ℝ) := by
    refine Finset.sum_bij (fun n _ => ((n : ZMod p)).val) ?_ ?_ ?_ ?_
    · intro n _; exact Finset.mem_range.mpr (ZMod.val_lt _)
    · intro a ha b hb hab
      have ha' := Finset.mem_Ico.mp ha
      have hb' := Finset.mem_Ico.mp hb
      have hz : (a : ZMod p) = (b : ZMod p) := by
        rw [← ZMod.natCast_zmod_val (a : ZMod p), ← ZMod.natCast_zmod_val (b : ZMod p), hab]
      have hdvd : (p : ℤ) ∣ ((a : ℤ) - (b : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hz, sub_self]
      rcases hdvd with ⟨q, hq⟩
      have hq0 : q = 0 := by nlinarith
      subst hq0; omega
    · intro r hr
      have hr' := Finset.mem_range.mp hr
      set d : ℕ := ((r : ZMod p) - (k : ZMod p)).val
      have hd_lt : d < p := ZMod.val_lt _
      refine ⟨k + d, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      have hcast : ((k + d : ℕ) : ZMod p) = (r : ZMod p) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]; ring
      rw [hcast]
      exact ZMod.val_natCast_of_lt hr'
    · intro n _
      have hz : ((n : ℤ) : ZMod p) = ((((n : ZMod p).val : ℕ) : ℤ) : ZMod p) := by
        rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [legendre_eq_of_zmod_eq p hz]
  rw [hbij]
  have hsplit : Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
    ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have h0 : (legendreSym p ((0 : ℕ) : ℤ) : ℝ) = 0 := by simp
  rw [h0, zero_add]
  exact_mod_cast sum_legendre_Icc_eq_zero p hp3 hp4

private lemma abs_legendre_le_one (p : ℕ) [Fact (Nat.Prime p)] (a : ℤ) :
    |(legendreSym p a : ℝ)| ≤ 1 := by
  by_cases h0 : (a : ZMod p) = 0
  · rw [legendre_eq_of_zmod_eq p (show (a : ZMod p) = ((0 : ℤ) : ZMod p) by simpa using h0),
      legendreSym.at_zero, Int.cast_zero, abs_zero]
    norm_num
  · rcases legendreSym.eq_one_or_neg_one p h0 with h | h <;> simp [h]

private lemma sum_legendre_Icc_bound (p : ℕ) [hp : Fact (Nat.Prime p)] (hp3 : 3 < p)
    (hp4 : Nat.mod p 4 = 3) :
    ∀ len A : ℕ, |∑ n ∈ Finset.Ico A (A + len), (legendreSym p (n : ℤ) : ℝ)| ≤ (p : ℝ) := by
  intro len
  induction len using Nat.strong_induction_on with
  | ind len ih =>
    intro A
    by_cases hlt : len < p
    · calc |∑ n ∈ Finset.Ico A (A + len), (legendreSym p (n : ℤ) : ℝ)|
          ≤ ∑ n ∈ Finset.Ico A (A + len), |(legendreSym p (n : ℤ) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Finset.Ico A (A + len), (1 : ℝ) :=
            Finset.sum_le_sum (fun n _ => abs_legendre_le_one p (n : ℤ))
        _ = (len : ℝ) := by
            rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul, mul_one]
        _ ≤ (p : ℝ) := by exact_mod_cast hlt.le
    · have hsplit : Finset.Ico A (A + len) = Finset.Ico A (A + p) ∪ Finset.Ico (A + p) (A + len) := by
        ext m; simp only [Finset.mem_Ico, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ico A (A + p)) (Finset.Ico (A + p) (A + len)) := by
        rw [Finset.disjoint_left]; intro m h1 h2
        simp only [Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj, sum_legendre_block_zero p hp3 hp4 A, zero_add]
      have heq : A + len = (A + p) + (len - p) := by omega
      rw [heq]
      exact ih (len - p) (by omega) (A + p)

private lemma sum_legendre_Icc_abs_le (p : ℕ) [hp : Fact (Nat.Prime p)] (hp3 : 3 < p)
    (hp4 : Nat.mod p 4 = 3) (A B : ℕ) :
    |∑ n ∈ Finset.Icc A B, (legendreSym p (n : ℤ) : ℝ)| ≤ (p : ℝ) := by
  by_cases h : A ≤ B
  · have heq : Finset.Icc A B = Finset.Ico A (A + (B + 1 - A)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [heq]
    exact sum_legendre_Icc_bound p hp3 hp4 (B + 1 - A) A
  · have hemp : Finset.Icc A B = ∅ := Finset.Icc_eq_empty h
    rw [hemp, Finset.sum_empty, abs_zero]
    exact Nat.cast_nonneg p

private lemma abel_sum_Icc (a w : ℕ → ℝ) (A : ℕ) :
    ∀ d : ℕ,
      ∑ n ∈ Finset.Icc A (A + d), a n * w n =
        (∑ k ∈ Finset.Ico A (A + d), (∑ n ∈ Finset.Icc A k, a n) * (w k - w (k + 1))) +
        (∑ n ∈ Finset.Icc A (A + d), a n) * w (A + d)
  | 0 => by simp
  | d + 1 => by
    have ih := abel_sum_Icc a w A d
    have hIcc : Finset.Icc A (A + (d + 1)) = insert (A + d + 1) (Finset.Icc A (A + d)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIco : Finset.Ico A (A + (d + 1)) = insert (A + d) (Finset.Ico A (A + d)) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot1 : A + d + 1 ∉ Finset.Icc A (A + d) := by simp
    have hnot2 : A + d ∉ Finset.Ico A (A + d) := by simp
    rw [hIcc, Finset.sum_insert hnot1, Finset.sum_insert hnot1, hIco, Finset.sum_insert hnot2, ih]
    have hadd : A + (d + 1) = A + d + 1 := by omega
    rw [hadd]
    ring

private lemma abel_bound_antitone (a w : ℕ → ℝ) (A B : ℕ) (P : ℝ) (_hP : 0 ≤ P)
    (hS : ∀ k, A ≤ k → k ≤ B → |∑ n ∈ Finset.Icc A k, a n| ≤ P)
    (hw_nn : ∀ k, A ≤ k → k ≤ B → 0 ≤ w k)
    (hw_anti : ∀ k, A ≤ k → k < B → w (k + 1) ≤ w k) (hAB : A ≤ B) :
    |∑ n ∈ Finset.Icc A B, a n * w n| ≤ P * w A := by
  set d : ℕ := B - A
  have hBd : B = A + d := by omega
  rw [hBd, abel_sum_Icc a w A d]
  have htel : ∀ m : ℕ, (∑ k ∈ Finset.Ico A (A + m), (w k - w (k + 1))) + w (A + m) = w A := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hIco : Finset.Ico A (A + (m + 1)) = insert (A + m) (Finset.Ico A (A + m)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp)]
      have hadd : A + (m + 1) = A + m + 1 := by omega
      rw [hadd]
      linarith
  calc |(∑ k ∈ Finset.Ico A (A + d), (∑ n ∈ Finset.Icc A k, a n) * (w k - w (k + 1))) +
          (∑ n ∈ Finset.Icc A (A + d), a n) * w (A + d)|
      ≤ |∑ k ∈ Finset.Ico A (A + d), (∑ n ∈ Finset.Icc A k, a n) * (w k - w (k + 1))| +
          |(∑ n ∈ Finset.Icc A (A + d), a n) * w (A + d)| := abs_add_le _ _
    _ ≤ (∑ k ∈ Finset.Ico A (A + d), |(∑ n ∈ Finset.Icc A k, a n) * (w k - w (k + 1))|) +
          |(∑ n ∈ Finset.Icc A (A + d), a n) * w (A + d)| := by
        linarith [Finset.abs_sum_le_sum_abs (fun k => (∑ n ∈ Finset.Icc A k, a n) * (w k - w (k + 1))) (Finset.Ico A (A + d))]
    _ ≤ (∑ k ∈ Finset.Ico A (A + d), P * (w k - w (k + 1))) + P * w (A + d) := by
        have hpart1 :
            ∑ k ∈ Finset.Ico A (A + d), |(∑ n ∈ Finset.Icc A k, a n) * (w k - w (k + 1))| ≤
              ∑ k ∈ Finset.Ico A (A + d), P * (w k - w (k + 1)) := by
          apply Finset.sum_le_sum; intro k hk
          have hk' := Finset.mem_Ico.mp hk
          rw [abs_mul]
          have hdiff : 0 ≤ w k - w (k + 1) := sub_nonneg.mpr (hw_anti k hk'.1 (by omega))
          rw [abs_of_nonneg hdiff]
          exact mul_le_mul_of_nonneg_right (hS k hk'.1 (by omega)) hdiff
        have hpart2 :
            |(∑ n ∈ Finset.Icc A (A + d), a n) * w (A + d)| ≤ P * w (A + d) := by
          rw [abs_mul, abs_of_nonneg (hw_nn (A + d) (by omega) (by omega))]
          exact mul_le_mul_of_nonneg_right (hS (A + d) (by omega) (by omega))
            (hw_nn (A + d) (by omega) (by omega))
        linarith
    _ = P * ((∑ k ∈ Finset.Ico A (A + d), (w k - w (k + 1))) + w (A + d)) := by
        rw [← Finset.mul_sum, mul_add]
    _ = P * w A := by rw [htel d]

private lemma div_sum_mul_of_coprime (p : ℕ) [Fact (Nat.Prime p)] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hcop : m.Coprime n) :
    (∑ d ∈ (m * n).divisors, legendreSym p (d : ℤ)) =
      (∑ d ∈ m.divisors, legendreSym p (d : ℤ)) * (∑ d ∈ n.divisors, legendreSym p (d : ℤ)) := by
  rw [Finset.sum_mul]
  have hprod :
      ∑ d1 ∈ m.divisors, legendreSym p (d1 : ℤ) * ∑ d2 ∈ n.divisors, legendreSym p (d2 : ℤ) =
        ∑ dd ∈ m.divisors ×ˢ n.divisors, legendreSym p ((dd.1 * dd.2 : ℕ) : ℤ) := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl; intro d1 _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro d2 _
    rw [Nat.cast_mul, legendreSym.mul]
  rw [hprod]
  symm
  refine Finset.sum_bij (fun dd _ => dd.1 * dd.2) ?_ ?_ ?_ ?_
  · intro dd hdd
    rcases Finset.mem_product.mp hdd with ⟨h1, h2⟩
    rw [Nat.mem_divisors] at h1 h2 ⊢
    exact ⟨mul_dvd_mul h1.1 h2.1, mul_ne_zero hm.ne' hn.ne'⟩
  · intro x hx y hy hxy
    rcases Finset.mem_product.mp hx with ⟨hx1, hx2⟩
    rcases Finset.mem_product.mp hy with ⟨hy1, hy2⟩
    have hx1d := (Nat.mem_divisors.mp hx1).1
    have hx2d := (Nat.mem_divisors.mp hx2).1
    have hy1d := (Nat.mem_divisors.mp hy1).1
    have hy2d := (Nat.mem_divisors.mp hy2).1
    have hcop_x1_y2 : x.1.Coprime y.2 := (hcop.coprime_dvd_left hx1d).coprime_dvd_right hy2d
    have hcop_y1_x2 : y.1.Coprime x.2 := (hcop.coprime_dvd_left hy1d).coprime_dvd_right hx2d
    have hd1 : x.1 ∣ y.1 := hcop_x1_y2.dvd_of_dvd_mul_right ⟨x.2, by linarith⟩
    have hd2 : y.1 ∣ x.1 := hcop_y1_x2.dvd_of_dvd_mul_right ⟨y.2, by linarith⟩
    have h1eq : x.1 = y.1 := Nat.dvd_antisymm hd1 hd2
    have hx1_pos : 0 < x.1 := Nat.pos_of_dvd_of_pos hx1d hm
    have h2eq : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left hx1_pos (by rw [← h1eq] at hxy; exact hxy)
    exact Prod.ext h1eq h2eq
  · intro d hd
    have hdd := (Nat.mem_divisors.mp hd).1
    set d1 := Nat.gcd d m
    set d2 := Nat.gcd d n
    have hd1m : d1 ∣ m := Nat.gcd_dvd_right d m
    have hd2n : d2 ∣ n := Nat.gcd_dvd_right d n
    have hd1d : d1 ∣ d := Nat.gcd_dvd_left d m
    have hd2d : d2 ∣ d := Nat.gcd_dvd_left d n
    have hcop12 : d1.Coprime d2 := (hcop.coprime_dvd_left hd1m).coprime_dvd_right hd2n
    have hmul_dvd : d1 * d2 ∣ d := hcop12.mul_dvd_of_dvd_of_dvd hd1d hd2d
    have hdiv_d : d ∣ d1 * d2 := by
      have hcop_d_n : (d / d1).Coprime (m / d1) := by
        have hd1_pos : 0 < d1 := Nat.pos_of_dvd_of_pos hd1m hm
        exact Nat.coprime_div_gcd_div_gcd hd1_pos
      have hd_eq : d1 * (d / d1) = d := Nat.mul_div_cancel' hd1d
      have hm_eq : d1 * (m / d1) = m := Nat.mul_div_cancel' hd1m
      have hdvd_mn : d1 * (d / d1) ∣ d1 * ((m / d1) * n) := by
        rw [hd_eq, ← mul_assoc, hm_eq]; exact hdd
      have hd1_pos : 0 < d1 := Nat.pos_of_dvd_of_pos hd1m hm
      have hdiv1 : (d / d1) ∣ (m / d1) * n := (mul_dvd_mul_iff_left hd1_pos.ne').mp hdvd_mn
      have hdiv2 : (d / d1) ∣ n := hcop_d_n.dvd_of_dvd_mul_left hdiv1
      have hdiv3 : (d / d1) ∣ d2 := Nat.dvd_gcd (Nat.div_dvd_of_dvd hd1d) hdiv2
      calc d = d1 * (d / d1) := hd_eq.symm
        _ ∣ d1 * d2 := mul_dvd_mul_left d1 hdiv3
    have heq : d1 * d2 = d := Nat.dvd_antisymm hmul_dvd hdiv_d
    refine ⟨(d1, d2), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd1m, hm.ne'⟩,
      Nat.mem_divisors.mpr ⟨hd2n, hn.ne'⟩⟩, heq⟩
  · intro dd _; rfl

private lemma div_sum_prime_pow (p : ℕ) [Fact (Nat.Prime p)] {q : ℕ} (hq : Nat.Prime q) (e : ℕ) :
    0 ≤ ∑ d ∈ (q ^ e).divisors, legendreSym p (d : ℤ) ∧
      (Even e → 1 ≤ ∑ d ∈ (q ^ e).divisors, legendreSym p (d : ℤ)) := by
  rw [Nat.divisors_prime_pow hq, Finset.sum_map]
  have hleg_pow : ∀ i : ℕ, legendreSym p (((q ^ i : ℕ) : ℤ)) = (legendreSym p (q : ℤ)) ^ i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, Nat.cast_mul, legendreSym.mul, ih, pow_succ]
  have hpow :
      ∑ i ∈ Finset.range (e + 1), legendreSym p (((q ^ i : ℕ) : ℤ)) =
        ∑ i ∈ Finset.range (e + 1), (legendreSym p (q : ℤ)) ^ i := by
    apply Finset.sum_congr rfl; intro i _
    exact hleg_pow i
  simp only [Function.Embedding.coeFn_mk]
  rw [hpow]
  clear hpow
  by_cases h0 : ((q : ℤ) : ZMod p) = 0
  · have hleg : legendreSym p (q : ℤ) = 0 := by
      rw [legendre_eq_of_zmod_eq p (show ((q : ℤ) : ZMod p) = ((0 : ℤ) : ZMod p) by simpa using h0),
        legendreSym.at_zero]
    rw [hleg]
    have hsum : ∑ i ∈ Finset.range (e + 1), (0 : ℤ) ^ i = 1 := by
      induction e with
      | zero => simp
      | succ e ih => rw [Finset.sum_range_succ, ih]; simp
    rw [hsum]; exact ⟨by norm_num, fun _ => le_rfl⟩
  · rcases legendreSym.eq_one_or_neg_one p h0 with h1 | h1
    · rw [h1]
      have hsum : ∑ i ∈ Finset.range (e + 1), (1 : ℤ) ^ i = (e + 1 : ℤ) := by
        simp [Finset.sum_const, Finset.card_range]
      rw [hsum]; exact ⟨by omega, fun _ => by omega⟩
    · rw [h1]
      have hsum : ∑ i ∈ Finset.range (e + 1), (-1 : ℤ) ^ i = if Even e then 1 else 0 := by
        induction e with
        | zero => simp
        | succ e ih =>
          rw [Finset.sum_range_succ, ih]
          by_cases he : Even e
          · have hne : ¬ Even (e + 1) := by rcases he with ⟨k, hk⟩; intro ⟨j, hj⟩; omega
            have hpow_neg : (-1 : ℤ) ^ (e + 1) = -1 := by
              rw [pow_succ, he.neg_one_pow]; norm_num
            simp [he, hne, hpow_neg]
          · have he1 : Even (e + 1) := by
              rcases Nat.even_or_odd e with h | ⟨k, hk⟩
              · exact absurd h he
              · exact ⟨k + 1, by omega⟩
            have hpow_pos : (-1 : ℤ) ^ (e + 1) = 1 := he1.neg_one_pow
            simp [he, he1, hpow_pos]
      rw [hsum]
      split_ifs with he
      · exact ⟨by norm_num, fun _ => le_rfl⟩
      · exact ⟨le_rfl, fun h => absurd h he⟩

private lemma div_sum_nonneg (p : ℕ) [Fact (Nat.Prime p)] :
    ∀ n : ℕ, 1 ≤ n → 0 ≤ ∑ d ∈ n.divisors, legendreSym p (d : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst h1; simp
    · set q := n.minFac
      have hq : Nat.Prime q := Nat.minFac_prime h1
      set e := n.factorization q
      set r := n / q ^ e
      have hsplit : q ^ e * r = n := Nat.ordProj_mul_ordCompl_eq_self n q
      have hcop : (q ^ e).Coprime r :=
        (Nat.coprime_ordCompl hq (by omega)).pow_left e
      have hqe_pos : 0 < q ^ e := pow_pos hq.pos e
      have hr_pos : 0 < r := by
        by_contra hr0; push Not at hr0
        have : r = 0 := Nat.le_zero.mp hr0
        rw [this, mul_zero] at hsplit; omega
      have he_pos : 1 ≤ e := by
        have hdvd : q ∣ n := Nat.minFac_dvd n
        have hmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hdvd, by omega⟩
        have := Nat.Prime.factorization_pos_of_dvd hq (by omega) hdvd
        omega
      have hlt : r < n := by
        have hq2 : 2 ≤ q ^ e := le_trans hq.two_le (Nat.le_self_pow (by omega) q)
        nlinarith
      rw [← hsplit, div_sum_mul_of_coprime p hqe_pos hr_pos hcop]
      exact mul_nonneg (div_sum_prime_pow p hq e).1 (ih r hlt (by omega))

private lemma div_sum_sq_ge_one (p : ℕ) [Fact (Nat.Prime p)] :
    ∀ m : ℕ, 1 ≤ m → 1 ≤ ∑ d ∈ (m * m).divisors, legendreSym p (d : ℤ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_cases h1 : m = 1
    · subst h1; simp
    · set q := m.minFac
      have hq : Nat.Prime q := Nat.minFac_prime h1
      set e := m.factorization q
      set r := m / q ^ e
      have hsplit : q ^ e * r = m := Nat.ordProj_mul_ordCompl_eq_self m q
      have hcop : (q ^ e).Coprime r :=
        (Nat.coprime_ordCompl hq (by omega)).pow_left e
      have hqe_pos : 0 < q ^ e := pow_pos hq.pos e
      have hr_pos : 0 < r := by
        by_contra hr0; push Not at hr0
        have : r = 0 := Nat.le_zero.mp hr0
        rw [this, mul_zero] at hsplit; omega
      have he_pos : 1 ≤ e :=
        Nat.Prime.factorization_pos_of_dvd hq (by omega) (Nat.minFac_dvd m)
      have hlt : r < m := by
        have hq2 : 2 ≤ q ^ e := le_trans hq.two_le (Nat.le_self_pow (by omega) q)
        nlinarith
      have hmsq : m * m = q ^ (2 * e) * (r * r) := by
        rw [← hsplit, show q ^ (2 * e) = q ^ e * q ^ e by rw [← pow_add, two_mul]]
        ring
      have hcop2 : (q ^ (2 * e)).Coprime (r * r) := by
        have hqr : q.Coprime r := Nat.coprime_ordCompl hq (by omega)
        exact (hqr.mul_right hqr).pow_left (2 * e)
      rw [hmsq, div_sum_mul_of_coprime p (pow_pos hq.pos _) (mul_pos hr_pos hr_pos) hcop2]
      have hA : 1 ≤ ∑ d ∈ (q ^ (2 * e)).divisors, legendreSym p (d : ℤ) :=
        (div_sum_prime_pow p hq (2 * e)).2 ⟨e, by omega⟩
      have hB : 1 ≤ ∑ d ∈ (r * r).divisors, legendreSym p (d : ℤ) := ih r hlt (by omega)
      nlinarith

private lemma harmonic_pow_two_ge :
    ∀ t : ℕ, 1 + (t : ℝ) / 2 ≤ ∑ m ∈ Finset.Icc (1 : ℕ) (2 ^ t), 1 / (m : ℝ)
  | 0 => by simp
  | t + 1 => by
    have ih := harmonic_pow_two_ge t
    have hsplit : Finset.Icc 1 (2 ^ (t + 1)) =
        Finset.Icc 1 (2 ^ t) ∪ Finset.Icc (2 ^ t + 1) (2 ^ (t + 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]
      have : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by norm_num)
      have : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
      omega
    have hdisj : Disjoint (Finset.Icc 1 (2 ^ t)) (Finset.Icc (2 ^ t + 1) (2 ^ (t + 1))) := by
      rw [Finset.disjoint_left]; intro m h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hblock : (1 / 2 : ℝ) ≤ ∑ m ∈ Finset.Icc (2 ^ t + 1 : ℕ) (2 ^ (t + 1)), 1 / (m : ℝ) := by
      have hpt : ∀ m ∈ Finset.Icc (2 ^ t + 1 : ℕ) (2 ^ (t + 1)),
          1 / ((2 ^ (t + 1) : ℕ) : ℝ) ≤ 1 / (m : ℝ) := by
        intro m hm
        have hm' := Finset.mem_Icc.mp hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        exact one_div_le_one_div_of_le hm_pos (by exact_mod_cast hm'.2)
      calc (1 / 2 : ℝ)
          = ((2 ^ t : ℕ) : ℝ) * (1 / ((2 ^ (t + 1) : ℕ) : ℝ)) := by
            push_cast; rw [pow_succ]; field_simp
        _ = ∑ _m ∈ Finset.Icc (2 ^ t + 1 : ℕ) (2 ^ (t + 1)), 1 / ((2 ^ (t + 1) : ℕ) : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            congr 2
            have : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
            omega
        _ ≤ ∑ m ∈ Finset.Icc (2 ^ t + 1 : ℕ) (2 ^ (t + 1)), 1 / (m : ℝ) := Finset.sum_le_sum hpt
    push_cast
    linarith

private lemma inv_sqrt_step_le (b : ℕ) (hb : 2 ≤ b) :
    1 / Real.sqrt (b : ℝ) ≤ 2 * (Real.sqrt (b : ℝ) - Real.sqrt ((b - 1 : ℕ) : ℝ)) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hb1_nn : (0 : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsqb_pos : 0 < Real.sqrt (b : ℝ) := Real.sqrt_pos.mpr hb_pos
  have hdiff_eq : (Real.sqrt (b : ℝ) - Real.sqrt ((b - 1 : ℕ) : ℝ)) *
      (Real.sqrt (b : ℝ) + Real.sqrt ((b - 1 : ℕ) : ℝ)) = 1 := by
    have h1 : (Real.sqrt (b : ℝ)) ^ 2 - (Real.sqrt ((b - 1 : ℕ) : ℝ)) ^ 2 = 1 := by
      rw [Real.sq_sqrt hb_pos.le, Real.sq_sqrt hb1_nn]
      have : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ b)]; norm_num
      linarith
    linarith
  have hsum_le : Real.sqrt (b : ℝ) + Real.sqrt ((b - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (b : ℝ) := by
    have : Real.sqrt ((b - 1 : ℕ) : ℝ) ≤ Real.sqrt (b : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : b - 1 ≤ b))
    linarith
  have hsum_pos : 0 < Real.sqrt (b : ℝ) + Real.sqrt ((b - 1 : ℕ) : ℝ) := add_pos_of_pos_of_nonneg hsqb_pos (Real.sqrt_nonneg _)
  rw [div_le_iff₀ hsqb_pos]
  have hmul := mul_le_mul_of_nonneg_left hsum_le
    (sub_nonneg.mpr (Real.sqrt_le_sqrt (show ((b - 1 : ℕ) : ℝ) ≤ (b : ℝ) by exact_mod_cast (by omega : b - 1 ≤ b))))
  linarith

private lemma inv_sqrt_step_ge (b : ℕ) (hb : 1 ≤ b) :
    2 * (Real.sqrt ((b + 1 : ℕ) : ℝ) - Real.sqrt (b : ℝ)) ≤ 1 / Real.sqrt (b : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hsqb_pos : 0 < Real.sqrt (b : ℝ) := Real.sqrt_pos.mpr hb_pos
  have hdiff_eq : (Real.sqrt ((b + 1 : ℕ) : ℝ) - Real.sqrt (b : ℝ)) *
      (Real.sqrt ((b + 1 : ℕ) : ℝ) + Real.sqrt (b : ℝ)) = 1 := by
    have h1 : (Real.sqrt ((b + 1 : ℕ) : ℝ)) ^ 2 - (Real.sqrt (b : ℝ)) ^ 2 = 1 := by
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hb_pos.le]
      push_cast; ring
    linarith
  have hsum_ge : 2 * Real.sqrt (b : ℝ) ≤ Real.sqrt ((b + 1 : ℕ) : ℝ) + Real.sqrt (b : ℝ) := by
    have : Real.sqrt (b : ℝ) ≤ Real.sqrt ((b + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : b ≤ b + 1))
    linarith
  rw [le_div_iff₀ hsqb_pos]
  have hmul := mul_le_mul_of_nonneg_left hsum_ge
    (sub_nonneg.mpr (Real.sqrt_le_sqrt (show (b : ℝ) ≤ ((b + 1 : ℕ) : ℝ) by exact_mod_cast (by omega : b ≤ b + 1))))
  linarith

private lemma sum_inv_sqrt_le (N : ℕ) :
    ∑ b ∈ Finset.Icc 1 N, 1 / Real.sqrt (b : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    by_cases hN0 : N = 0
    · subst hN0; simp
    · have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hstep := inv_sqrt_step_le (N + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hstep
      linarith

private lemma sum_inv_sqrt_ge (N : ℕ) :
    2 * Real.sqrt (N : ℝ) - 2 ≤ ∑ b ∈ Finset.Icc 1 N, 1 / Real.sqrt (b : ℝ) := by
  have hstrong : 2 * Real.sqrt ((N + 1 : ℕ) : ℝ) - 2 ≤ ∑ b ∈ Finset.Icc 1 N, 1 / Real.sqrt (b : ℝ) := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hstep := inv_sqrt_step_ge (N + 1) (by omega)
      linarith
  have hmono : Real.sqrt (N : ℝ) ≤ Real.sqrt ((N + 1 : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast (by omega : N ≤ N + 1))
  linarith

private lemma inv_sqrt_rem_antitone {N1 N2 : ℕ} (hN1 : 1 ≤ N1) (hle : N1 ≤ N2) :
    (∑ b ∈ Finset.Icc 1 N2, 1 / Real.sqrt (b : ℝ)) - 2 * Real.sqrt (N2 : ℝ) ≤
      (∑ b ∈ Finset.Icc 1 N1, 1 / Real.sqrt (b : ℝ)) - 2 * Real.sqrt (N1 : ℝ) := by
  induction N2 with
  | zero => omega
  | succ N2 ih =>
    by_cases heq : N1 = N2 + 1
    · rw [heq]
    · have hle' : N1 ≤ N2 := by omega
      have hIcc : Finset.Icc 1 (N2 + 1) = insert (N2 + 1) (Finset.Icc 1 N2) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hstep := inv_sqrt_step_le (N2 + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hstep
      linarith [ih hle']

private lemma hyperbola_partition (K : ℕ) (hK : 1 ≤ K) (g : ℕ × ℕ → ℝ) :
    ∑ ab ∈ (Finset.Icc 1 (K * K) ×ˢ Finset.Icc 1 (K * K)).filter (fun ab => ab.1 * ab.2 ≤ K * K), g ab =
      (∑ a ∈ Finset.Icc 1 K, ∑ b ∈ Finset.Icc 1 (K * K / a), g (a, b)) +
      (∑ b ∈ Finset.Icc 1 K, ∑ a ∈ Finset.Icc (K + 1) (K * K / b), g (a, b)) := by
  let P := (Finset.Icc 1 (K * K) ×ˢ Finset.Icc 1 (K * K)).filter (fun ab => ab.1 * ab.2 ≤ K * K)
  let P1 := P.filter (fun ab => ab.1 ≤ K)
  let P2 := P.filter (fun ab => K < ab.1)
  have hP_union : P = P1 ∪ P2 := by
    ext ab; simp only [P1, P2, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      by_cases h1 : ab.1 ≤ K
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, by omega⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hP_disj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]; intro ab h1 h2
    simp only [P1, P2, Finset.mem_filter] at h1 h2; omega
  have hsum_split : ∑ ab ∈ P, g ab = (∑ ab ∈ P1, g ab) + (∑ ab ∈ P2, g ab) := by
    rw [hP_union, Finset.sum_union hP_disj]
  have hK2 : K ≤ K * K := Nat.le_mul_self K
  have hP1 : ∑ ab ∈ P1, g ab = ∑ a ∈ Finset.Icc 1 K, ∑ b ∈ Finset.Icc 1 (K * K / a), g (a, b) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun ab _ => ⟨ab.1, ab.2⟩) ?_ ?_ ?_ ?_
    · intro ab hab
      simp only [P1, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hab
      simp only [Finset.mem_sigma, Finset.mem_Icc]
      refine ⟨⟨hab.1.1.1.1, hab.2⟩, ⟨hab.1.1.2.1, ?_⟩⟩
      exact (Nat.le_div_iff_mul_le (by omega : 0 < ab.1)).mpr (by rw [mul_comm]; exact hab.1.2)
    · intro x _ y _ hxy
      have h1 : x.1 = y.1 := congrArg Sigma.fst hxy
      have h2 : x.2 = y.2 := by simpa using congrArg Sigma.snd hxy
      exact Prod.ext h1 h2
    · intro s hs
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hs
      refine ⟨(s.1, s.2), ?_, rfl⟩
      simp only [P1, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      have hmul : s.1 * s.2 ≤ K * K := by
        have := (Nat.le_div_iff_mul_le (by omega : 0 < s.1)).mp hs.2.2
        linarith
      have hs2_le : s.2 ≤ K * K := le_trans (Nat.le_mul_of_pos_left s.2 (by omega : 0 < s.1)) hmul
      exact ⟨⟨⟨⟨hs.1.1, by omega⟩, ⟨hs.2.1, hs2_le⟩⟩, hmul⟩, hs.1.2⟩
    · intro ab _; rfl
  have hP2 : ∑ ab ∈ P2, g ab =
      ∑ b ∈ Finset.Icc 1 K, ∑ a ∈ Finset.Icc (K + 1) (K * K / b), g (a, b) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun ab _ => ⟨ab.2, ab.1⟩) ?_ ?_ ?_ ?_
    · intro ab hab
      simp only [P2, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hab
      simp only [Finset.mem_sigma, Finset.mem_Icc]
      have hbK : ab.2 ≤ K := by nlinarith
      refine ⟨⟨hab.1.1.2.1, hbK⟩, ⟨by omega, ?_⟩⟩
      exact (Nat.le_div_iff_mul_le (by omega : 0 < ab.2)).mpr hab.1.2
    · intro x _ y _ hxy
      have h2 : x.2 = y.2 := congrArg Sigma.fst hxy
      have h1 : x.1 = y.1 := by simpa using congrArg Sigma.snd hxy
      exact Prod.ext h1 h2
    · intro s hs
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hs
      refine ⟨(s.2, s.1), ?_, rfl⟩
      simp only [P2, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      have hmul : s.2 * s.1 ≤ K * K := (Nat.le_div_iff_mul_le (by omega : 0 < s.1)).mp hs.2.2
      have hs2_le : s.2 ≤ K * K := le_trans (Nat.le_mul_of_pos_right s.2 (by omega : 0 < s.1)) hmul
      exact ⟨⟨⟨⟨by omega, hs2_le⟩, ⟨hs.1.1, by omega⟩⟩, hmul⟩, by omega⟩
    · intro ab _; rfl
  rw [hsum_split, hP1, hP2]

private lemma dirichlet_L_pos (p : ℕ) [hp : Fact (Nat.Prime p)] (hp3 : 3 < p)
    (hp4 : Nat.mod p 4 = 3) (L C : ℝ) (_hC : 0 < C)
    (hrate : ∀ M : ℕ, 1 ≤ M →
      |(∑ n ∈ Finset.Icc 1 M, (legendreSym p (n : ℤ) : ℝ) / (n : ℝ)) - L| ≤ C / (M : ℝ)) :
    0 < L := by
  by_contra hLle
  push Not at hLle
  let χ : ℕ → ℝ := fun n => (legendreSym p (n : ℤ) : ℝ)
  let f : ℕ → ℤ := fun n => ∑ d ∈ n.divisors, legendreSym p (d : ℤ)
  let H : ℕ → ℝ := fun N => ∑ b ∈ Finset.Icc 1 N, 1 / Real.sqrt (b : ℝ)
  let d : ℕ → ℝ := fun N => H N - 2 * Real.sqrt (N : ℝ)
  have hS_upper : ∀ K : ℕ, 1 ≤ K →
      ∑ n ∈ Finset.Icc 1 (K * K), (f n : ℝ) / Real.sqrt (n : ℝ) ≤ 2 * C + 2 + 4 * (p : ℝ) := by
    intro K hK
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hK2_pos : 0 < K * K := mul_pos (by omega) (by omega)
    have hconv :
        ∑ n ∈ Finset.Icc 1 (K * K), (f n : ℝ) / Real.sqrt (n : ℝ) =
          ∑ ab ∈ (Finset.Icc 1 (K * K) ×ˢ Finset.Icc 1 (K * K)).filter (fun ab => ab.1 * ab.2 ≤ K * K),
            χ ab.1 / Real.sqrt ((ab.1 * ab.2 : ℕ) : ℝ) := by
      have h1 :
          ∑ n ∈ Finset.Icc 1 (K * K), (f n : ℝ) / Real.sqrt (n : ℝ) =
            ∑ n ∈ Finset.Icc 1 (K * K), ∑ a ∈ n.divisors, χ a / Real.sqrt (n : ℝ) := by
        apply Finset.sum_congr rfl; intro n _
        dsimp only [f, χ]
        rw [Int.cast_sum, Finset.sum_div]
      rw [h1, Finset.sum_sigma']
      refine Finset.sum_bij (fun s _ => (s.2, s.1 / s.2)) ?_ ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hs
        have ha_pos : 0 < s.2 := Nat.pos_of_dvd_of_pos hs.2.1 (by omega)
        have hmul : s.2 * (s.1 / s.2) = s.1 := Nat.mul_div_cancel' hs.2.1
        have hb_pos : 0 < s.1 / s.2 := by
          by_contra h0; push Not at h0
          have : s.1 / s.2 = 0 := Nat.le_zero.mp h0
          rw [this, mul_zero] at hmul; omega
        have ha_le : s.2 ≤ K * K := le_trans (Nat.le_of_dvd (by omega) hs.2.1) hs.1.2
        have hb_le : s.1 / s.2 ≤ K * K := le_trans (Nat.div_le_self s.1 s.2) hs.1.2
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨ha_pos, ha_le⟩, ⟨hb_pos, hb_le⟩⟩, by rw [hmul]; exact hs.1.2⟩
      · intro s1 hs1 s2 hs2 heq
        simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hs1 hs2
        have hfst : s1.2 = s2.2 := congrArg Prod.fst heq
        have hsnd : s1.1 / s1.2 = s2.1 / s2.2 := congrArg Prod.snd heq
        have h1eq : s1.1 = s2.1 := by
          rw [← Nat.mul_div_cancel' hs1.2.1, ← Nat.mul_div_cancel' hs2.2.1, hsnd, hfst]
        exact Sigma.ext h1eq (heq_of_eq hfst)
      · intro ab hab
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hab
        refine ⟨⟨ab.1 * ab.2, ab.1⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
          have hmul_pos : 1 ≤ ab.1 * ab.2 := Nat.mul_pos (by omega) (by omega)
          exact ⟨⟨hmul_pos, hab.2⟩, ⟨dvd_mul_right ab.1 ab.2, by omega⟩⟩
        · ext
          · rfl
          · exact Nat.mul_div_cancel_left ab.2 (by omega)
      · intro s hs
        simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hs
        rw [Nat.mul_div_cancel' hs.2.1]
    rw [hconv, hyperbola_partition K hK]
    have hR1_rew :
        ∑ a ∈ Finset.Icc 1 K, ∑ b ∈ Finset.Icc 1 (K * K / a), χ a / Real.sqrt ((a * b : ℕ) : ℝ) =
          ∑ a ∈ Finset.Icc 1 K, (χ a / Real.sqrt (a : ℝ)) * H (K * K / a) := by
      apply Finset.sum_congr rfl; intro a _
      dsimp only [H]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b _
      rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg a)]
      ring
    have hR2_rew :
        ∑ b ∈ Finset.Icc 1 K, ∑ a ∈ Finset.Icc (K + 1) (K * K / b), χ a / Real.sqrt ((a * b : ℕ) : ℝ) =
          ∑ b ∈ Finset.Icc 1 K, (1 / Real.sqrt (b : ℝ)) *
            ∑ a ∈ Finset.Icc (K + 1) (K * K / b), χ a * (1 / Real.sqrt (a : ℝ)) := by
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg a)]
      ring
    rw [hR1_rew, hR2_rew]
    -- Split Region 1 into main term + floor error + monotone remainder
    have hR1_split :
        ∑ a ∈ Finset.Icc 1 K, (χ a / Real.sqrt (a : ℝ)) * H (K * K / a) =
          2 * (K : ℝ) * (∑ a ∈ Finset.Icc 1 K, χ a / (a : ℝ)) +
          (∑ a ∈ Finset.Icc 1 K, (χ a / Real.sqrt (a : ℝ)) *
            (2 * Real.sqrt ((K * K / a : ℕ) : ℝ) - 2 * (K : ℝ) / Real.sqrt (a : ℝ))) -
          (∑ a ∈ Finset.Icc 1 K, χ a * ((-d (K * K / a)) / Real.sqrt (a : ℝ))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro a ha
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp ha).1; omega : 0 < a)
      have hsq : Real.sqrt (a : ℝ) * Real.sqrt (a : ℝ) = (a : ℝ) := Real.mul_self_sqrt ha_pos.le
      have hsq_ne : Real.sqrt (a : ℝ) ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
      dsimp only [d]
      field_simp [hsq_ne, ha_pos.ne']
      rw [Real.sq_sqrt ha_pos.le]; ring
    have hmain : 2 * (K : ℝ) * (∑ a ∈ Finset.Icc 1 K, χ a / (a : ℝ)) ≤ 2 * C := by
      have hr := (abs_le.mp (hrate K hK)).2
      have hmul : 2 * (K : ℝ) * (∑ a ∈ Finset.Icc 1 K, χ a / (a : ℝ)) ≤
          2 * (K : ℝ) * (L + C / (K : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hcalc : 2 * (K : ℝ) * (L + C / (K : ℝ)) = 2 * (K : ℝ) * L + 2 * C := by
        field_simp [hK_pos.ne']
      nlinarith
    have hfloor :
        |∑ a ∈ Finset.Icc 1 K, (χ a / Real.sqrt (a : ℝ)) *
          (2 * Real.sqrt ((K * K / a : ℕ) : ℝ) - 2 * (K : ℝ) / Real.sqrt (a : ℝ))| ≤ 2 := by
      calc |∑ a ∈ Finset.Icc 1 K, (χ a / Real.sqrt (a : ℝ)) *
              (2 * Real.sqrt ((K * K / a : ℕ) : ℝ) - 2 * (K : ℝ) / Real.sqrt (a : ℝ))|
          ≤ ∑ a ∈ Finset.Icc 1 K, |(χ a / Real.sqrt (a : ℝ)) *
              (2 * Real.sqrt ((K * K / a : ℕ) : ℝ) - 2 * (K : ℝ) / Real.sqrt (a : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a ∈ Finset.Icc 1 K, (2 / (K : ℝ)) := by
            apply Finset.sum_le_sum; intro a ha
            have ha' := Finset.mem_Icc.mp ha
            have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
            have hsqa_pos : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr ha_pos
            have hq_le : ((K * K / a : ℕ) : ℝ) ≤ (K : ℝ) ^ 2 / (a : ℝ) := by
              rw [le_div_iff₀ ha_pos]
              have : (K * K / a) * a ≤ K * K := Nat.div_mul_le_self (K * K) a
              have hcast : ((K * K / a : ℕ) : ℝ) * (a : ℝ) ≤ (K : ℝ) * (K : ℝ) := by exact_mod_cast this
              linarith [show (K : ℝ) ^ 2 = (K : ℝ) * (K : ℝ) by ring]
            have hq_ge : (K : ℝ) ^ 2 / (a : ℝ) - 1 ≤ ((K * K / a : ℕ) : ℝ) := by
              have hlt := Nat.lt_div_mul_add (a := K * K) (b := a) (by omega)
              have hcast : (K : ℝ) * (K : ℝ) < ((K * K / a : ℕ) : ℝ) * (a : ℝ) + (a : ℝ) := by
                exact_mod_cast hlt
              rw [sub_le_iff_le_add, div_le_iff₀ ha_pos]
              nlinarith
            have hsq_le : Real.sqrt ((K * K / a : ℕ) : ℝ) ≤ (K : ℝ) / Real.sqrt (a : ℝ) := by
              calc Real.sqrt ((K * K / a : ℕ) : ℝ)
                  ≤ Real.sqrt ((K : ℝ) ^ 2 / (a : ℝ)) := Real.sqrt_le_sqrt hq_le
                _ = (K : ℝ) / Real.sqrt (a : ℝ) := by
                    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hK_pos.le]
            have hdiff_le : (K : ℝ) / Real.sqrt (a : ℝ) - Real.sqrt ((K * K / a : ℕ) : ℝ) ≤
                Real.sqrt (a : ℝ) / (K : ℝ) := by
              have hprod : ((K : ℝ) / Real.sqrt (a : ℝ) - Real.sqrt ((K * K / a : ℕ) : ℝ)) *
                  ((K : ℝ) / Real.sqrt (a : ℝ) + Real.sqrt ((K * K / a : ℕ) : ℝ)) ≤ 1 := by
                have h1 : ((K : ℝ) / Real.sqrt (a : ℝ)) ^ 2 - (Real.sqrt ((K * K / a : ℕ) : ℝ)) ^ 2 =
                    (K : ℝ) ^ 2 / (a : ℝ) - ((K * K / a : ℕ) : ℝ) := by
                  rw [div_pow, Real.sq_sqrt ha_pos.le, Real.sq_sqrt (Nat.cast_nonneg _)]
                linarith
              have hsum_ge : (K : ℝ) / Real.sqrt (a : ℝ) ≤
                  (K : ℝ) / Real.sqrt (a : ℝ) + Real.sqrt ((K * K / a : ℕ) : ℝ) :=
                le_add_of_nonneg_right (Real.sqrt_nonneg _)
              have hmul := mul_le_mul_of_nonneg_left hsum_ge (sub_nonneg.mpr hsq_le)
              have hle1 : ((K : ℝ) / Real.sqrt (a : ℝ) - Real.sqrt ((K * K / a : ℕ) : ℝ)) *
                  ((K : ℝ) / Real.sqrt (a : ℝ)) ≤ 1 := le_trans hmul hprod
              have hinv : 1 / ((K : ℝ) / Real.sqrt (a : ℝ)) = Real.sqrt (a : ℝ) / (K : ℝ) := by
                field_simp [hK_pos.ne', hsqa_pos.ne']
              rw [← hinv, le_div_iff₀ (div_pos hK_pos hsqa_pos)]
              exact hle1
            rw [abs_mul, abs_div, abs_of_pos hsqa_pos]
            have h2abs : |2 * Real.sqrt ((K * K / a : ℕ) : ℝ) - 2 * (K : ℝ) / Real.sqrt (a : ℝ)| ≤
                2 * (Real.sqrt (a : ℝ) / (K : ℝ)) := by
              have hrew2 : 2 * (K : ℝ) / Real.sqrt (a : ℝ) = 2 * ((K : ℝ) / Real.sqrt (a : ℝ)) := by ring
              rw [hrew2, abs_le]; constructor <;> linarith
            have hχ1 : |χ a| / Real.sqrt (a : ℝ) ≤ 1 / Real.sqrt (a : ℝ) :=
              div_le_div_of_nonneg_right (abs_legendre_le_one p (a : ℤ)) hsqa_pos.le
            calc |χ a| / Real.sqrt (a : ℝ) *
                  |2 * Real.sqrt ((K * K / a : ℕ) : ℝ) - 2 * (K : ℝ) / Real.sqrt (a : ℝ)|
                ≤ (1 / Real.sqrt (a : ℝ)) * (2 * (Real.sqrt (a : ℝ) / (K : ℝ))) :=
                  mul_le_mul hχ1 h2abs (abs_nonneg _) (by positivity)
              _ = 2 / (K : ℝ) := by field_simp [hsqa_pos.ne', hK_pos.ne']
        _ = 2 := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have : K + 1 - 1 = K := by omega
            rw [this]; field_simp [hK_pos.ne']
    have hrem : |∑ a ∈ Finset.Icc 1 K, χ a * ((-d (K * K / a)) / Real.sqrt (a : ℝ))| ≤ 2 * (p : ℝ) := by
      let w : ℕ → ℝ := fun a => (-d (K * K / a)) / Real.sqrt (a : ℝ)
      have hab := abel_bound_antitone χ w 1 K (p : ℝ) (Nat.cast_nonneg p)
        (fun k _ _ => sum_legendre_Icc_abs_le p hp3 hp4 1 k)
        (fun k hk1 _ => by
          dsimp only [w, d, H]
          have h1 : 0 ≤ -(∑ b ∈ Finset.Icc 1 (K * K / k), 1 / Real.sqrt (b : ℝ) -
              2 * Real.sqrt ((K * K / k : ℕ) : ℝ)) := by linarith [sum_inv_sqrt_le (K * K / k)]
          exact div_nonneg h1 (Real.sqrt_nonneg _))
        (fun k hk1 hkK => by
          dsimp only [w]
          have hq1_ge : 1 ≤ K * K / (k + 1) := by
            have : k + 1 ≤ K * K := le_trans (by omega : k + 1 ≤ K) (Nat.le_mul_self K)
            exact (Nat.le_div_iff_mul_le (by omega : 0 < k + 1)).mpr (by omega)
          have hq_anti : K * K / (k + 1) ≤ K * K / k := Nat.div_le_div_left (by omega) (by omega)
          have hd_mono : d (K * K / k) ≤ d (K * K / (k + 1)) := inv_sqrt_rem_antitone hq1_ge hq_anti
          have hnum_le : -d (K * K / (k + 1)) ≤ -d (K * K / k) := by linarith
          have hnum_nn : 0 ≤ -d (K * K / (k + 1)) := by
            dsimp only [d, H]; linarith [sum_inv_sqrt_le (K * K / (k + 1))]
          have hsqk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < k))
          have hsq_le : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast (by omega : k ≤ k + 1))
          exact div_le_div₀ (by linarith) hnum_le hsqk_pos hsq_le)
        hK
      have hw1 : w 1 ≤ 2 := by
        dsimp only [w, d, H]
        simp only [Nat.cast_one, Real.sqrt_one, div_one]
        linarith [sum_inv_sqrt_ge (K * K / 1)]
      calc |∑ a ∈ Finset.Icc 1 K, χ a * w a| ≤ (p : ℝ) * w 1 := hab
        _ ≤ (p : ℝ) * 2 := mul_le_mul_of_nonneg_left hw1 (Nat.cast_nonneg p)
        _ = 2 * (p : ℝ) := by ring
    have hR2 :
        ∑ b ∈ Finset.Icc 1 K, (1 / Real.sqrt (b : ℝ)) *
          ∑ a ∈ Finset.Icc (K + 1) (K * K / b), χ a * (1 / Real.sqrt (a : ℝ)) ≤ 2 * (p : ℝ) := by
      have hinner : ∀ b ∈ Finset.Icc 1 K,
          (1 / Real.sqrt (b : ℝ)) *
            ∑ a ∈ Finset.Icc (K + 1) (K * K / b), χ a * (1 / Real.sqrt (a : ℝ)) ≤
            (1 / Real.sqrt (b : ℝ)) * ((p : ℝ) / Real.sqrt (K : ℝ)) := by
        intro b _
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        by_cases hle : K + 1 ≤ K * K / b
        · have hab := abel_bound_antitone χ (fun a => 1 / Real.sqrt (a : ℝ)) (K + 1) (K * K / b)
            (p : ℝ) (Nat.cast_nonneg p)
            (fun k _ _ => sum_legendre_Icc_abs_le p hp3 hp4 (K + 1) k)
            (fun k _ _ => by positivity)
            (fun k hk1 _ => one_div_le_one_div_of_le
              (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < k)))
              (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : k ≤ k + 1))))
            hle
          have hsq_le : 1 / Real.sqrt ((K + 1 : ℕ) : ℝ) ≤ 1 / Real.sqrt (K : ℝ) :=
            one_div_le_one_div_of_le (Real.sqrt_pos.mpr hK_pos)
              (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : K ≤ K + 1)))
          have h1 := (abs_le.mp hab).2
          have h2 : (p : ℝ) * (1 / Real.sqrt ((K + 1 : ℕ) : ℝ)) ≤ (p : ℝ) / Real.sqrt (K : ℝ) := by
            rw [← mul_one_div (p : ℝ)]; exact mul_le_mul_of_nonneg_left hsq_le (Nat.cast_nonneg p)
          linarith
        · rw [Finset.Icc_eq_empty hle, Finset.sum_empty]
          positivity
      calc ∑ b ∈ Finset.Icc 1 K, (1 / Real.sqrt (b : ℝ)) *
              ∑ a ∈ Finset.Icc (K + 1) (K * K / b), χ a * (1 / Real.sqrt (a : ℝ))
          ≤ ∑ b ∈ Finset.Icc 1 K, (1 / Real.sqrt (b : ℝ)) * ((p : ℝ) / Real.sqrt (K : ℝ)) :=
            Finset.sum_le_sum hinner
        _ = (∑ b ∈ Finset.Icc 1 K, 1 / Real.sqrt (b : ℝ)) * ((p : ℝ) / Real.sqrt (K : ℝ)) := by
            rw [← Finset.sum_mul]
        _ ≤ (2 * Real.sqrt (K : ℝ)) * ((p : ℝ) / Real.sqrt (K : ℝ)) :=
            mul_le_mul_of_nonneg_right (sum_inv_sqrt_le K) (by positivity)
        _ = 2 * (p : ℝ) := by field_simp [(Real.sqrt_pos.mpr hK_pos).ne']
    have hfl2 := (abs_le.mp hfloor).2
    have hrem1 := (abs_le.mp hrem).1
    rw [hR1_split]
    linarith
  have hS_lower : ∀ t : ℕ,
      1 + (t : ℝ) / 2 ≤ ∑ n ∈ Finset.Icc 1 (2 ^ t * 2 ^ t), (f n : ℝ) / Real.sqrt (n : ℝ) := by
    intro t
    set K := 2 ^ t
    have hK1 : 1 ≤ K := Nat.one_le_pow t 2 (by norm_num)
    have hsub : (Finset.Icc 1 K).image (fun m => m * m) ⊆ Finset.Icc 1 (K * K) := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
      have hm' := Finset.mem_Icc.mp hm
      exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (by omega) (by omega), Nat.mul_le_mul hm'.2 hm'.2⟩
    have hsum_le :
        ∑ n ∈ (Finset.Icc 1 K).image (fun m => m * m), (f n : ℝ) / Real.sqrt (n : ℝ) ≤
          ∑ n ∈ Finset.Icc 1 (K * K), (f n : ℝ) / Real.sqrt (n : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro n hn _
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hfn : (0 : ℝ) ≤ (f n : ℝ) := by exact_mod_cast div_sum_nonneg p n hn1
      exact div_nonneg hfn (Real.sqrt_nonneg _)
    have hinj : Set.InjOn (fun m : ℕ => m * m) (Finset.Icc 1 K : Set ℕ) := by
      intro a _ b _ hab
      nlinarith
    rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)] at hsum_le
    have hterm_ge : ∀ m ∈ Finset.Icc 1 K,
        1 / (m : ℝ) ≤ (f (m * m) : ℝ) / Real.sqrt ((m * m : ℕ) : ℝ) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hfm : (1 : ℝ) ≤ (f (m * m) : ℝ) := by exact_mod_cast div_sum_sq_ge_one p m hm1
      have hsq : Real.sqrt ((m * m : ℕ) : ℝ) = (m : ℝ) := by
        rw [Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg m)]
      rw [hsq]
      exact div_le_div_of_nonneg_right hfm (Nat.cast_nonneg m)
    exact le_trans (harmonic_pow_two_ge t) (le_trans (Finset.sum_le_sum hterm_ge) hsum_le)
  set t : ℕ := ⌈2 * (2 * C + 2 + 4 * (p : ℝ))⌉₊ + 2
  have hlow := hS_lower t
  have hup := hS_upper (2 ^ t) (Nat.one_le_pow t 2 (by norm_num))
  have ht_ge : 2 * (2 * C + 2 + 4 * (p : ℝ)) + 2 ≤ (t : ℝ) := by
    dsimp only [t]; push_cast; linarith [Nat.le_ceil (2 * (2 * C + 2 + 4 * (p : ℝ)))]
  linarith

private lemma dirichlet_1839_main (p : ℕ) (hp : Nat.Prime p) (hp3 : p > 3) (hp4 : Nat.mod p 4 = 3) :
    haveI : Fact (Nat.Prime p) := ⟨hp⟩
    ∃ L : ℝ, L ≥ Real.pi / Real.sqrt (p : ℝ) ∧
      ∀ ε : ℝ, ε > 0 → ∃ M₀ : ℕ, ∀ M : ℕ, M ≥ M₀ →
        |(∑ n ∈ Finset.Icc 1 M, ((legendreSym p (n : ℤ) : ℝ) / (n : ℝ))) - L| ≤ ε := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let G : ℝ := ∑ a ∈ Finset.Icc 1 (p - 1),
    (legendreSym p (a : ℤ) : ℝ) * Real.sin (2 * Real.pi * (a : ℝ) / (p : ℝ))
  let S_int : ℤ := ∑ a ∈ Finset.Icc 1 (p - 1), (a : ℤ) * legendreSym p (a : ℤ)
  let L : ℝ := -(Real.pi / ((p : ℝ) * G)) * (S_int : ℝ)
  have hS_cast : (S_int : ℝ) = ∑ a ∈ Finset.Icc 1 (p - 1), (a : ℝ) * (legendreSym p (a : ℤ) : ℝ) := by
    dsimp only [S_int]; push_cast; rfl
  rcases dirichlet_L_explicit_rate p hp3 hp4 with ⟨C, hC_pos, hrate⟩
  have hrate' : ∀ M : ℕ, 1 ≤ M →
      |(∑ n ∈ Finset.Icc 1 M, (legendreSym p (n : ℤ) : ℝ) / (n : ℝ)) - L| ≤ C / (M : ℝ) := by
    intro M hM
    have h := hrate M hM
    dsimp only [L]
    rw [hS_cast]
    exact h
  have hL_pos : 0 < L := dirichlet_L_pos p hp3 hp4 L C hC_pos hrate'
  have hGsq : G ^ 2 = (p : ℝ) := gauss_real_sq p hp3 hp4
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hGabs : |G| = Real.sqrt (p : ℝ) := by
    rw [← Real.sqrt_sq_eq_abs, hGsq]
  rcases dvd_sum_mul_legendre p hp3 with ⟨h_int, hh_eq⟩
  have hL_eq : L = -(Real.pi / G) * (h_int : ℝ) := by
    dsimp only [L]
    have hS_eq : (S_int : ℝ) = (p : ℝ) * (h_int : ℝ) := by exact_mod_cast hh_eq
    rw [hS_eq]
    field_simp [hp_pos.ne']
  have hL_abs : L = (Real.pi / Real.sqrt (p : ℝ)) * |(h_int : ℝ)| := by
    have h1 : L = |L| := (abs_of_pos hL_pos).symm
    rw [h1, hL_eq, abs_mul, abs_neg, abs_div, abs_of_pos Real.pi_pos, hGabs]
  have hh_ne : h_int ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, mul_zero] at hL_eq
    linarith
  have hh_ge1 : (1 : ℝ) ≤ |(h_int : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |h_int| := Int.one_le_abs hh_ne
    exact_mod_cast h1
  have hL_ge : L ≥ Real.pi / Real.sqrt (p : ℝ) := by
    rw [hL_abs]
    have hmul := mul_le_mul_of_nonneg_left hh_ge1 (div_nonneg Real.pi_pos.le (Real.sqrt_nonneg (p : ℝ)))
    linarith
  refine ⟨L, hL_ge, fun ε hε => ?_⟩
  refine ⟨max 1 (⌈C / ε⌉₊ + 1), fun M hM => ?_⟩
  have hM1 : 1 ≤ M := le_trans (le_max_left _ _) hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_ge : C / ε ≤ (M : ℝ) := by
    have h1 : ⌈C / ε⌉₊ ≤ M := by omega
    exact le_trans (Nat.le_ceil (C / ε)) (by exact_mod_cast h1)
  have hdiv : C / (M : ℝ) ≤ ε := by
    rw [div_le_iff₀ hM_pos]
    have := (div_le_iff₀ hε).mp hM_ge
    linarith
  exact le_trans (hrate' M hM1) hdiv

end Conjectures.Goldbach.Dirichlet1839Aux

theorem Conjectures.Goldbach.Dirichlet1839ClassNumberFormulaImaginaryQuadratic : (letI := Classical.propDecidable;
∀ p : ℕ, ∀ hp : Nat.Prime p, p > 3 → p % 4 = 3 →
  haveI : Fact (Nat.Prime p) := ⟨hp⟩;
  ∃ L : ℝ, L ≥ Real.pi / Real.sqrt (p : ℝ) ∧
    ∀ ε : ℝ, ε > 0 → ∃ M₀ : ℕ, ∀ M : ℕ, M ≥ M₀ →
      |(∑ n ∈ Finset.Icc 1 M, ((legendreSym p (n : ℤ) : ℝ) / (n : ℝ))) - L| ≤ ε) := by
  intro p hp hp3 hp4
  exact Conjectures.Goldbach.Dirichlet1839Aux.dirichlet_1839_main p hp hp3 hp4
