import Mathlib
import Conjectures.Goldbach.DualsmaleFullplaneLyapunovHighCentroid
import Conjectures.Goldbach.DualsmaleTrimmedOuterCentroidAndHorocycle.InpertB

/-
Skeleton for DualsmaleTrimmedOuterCentroidAndHorocycle.
Notation used in comments: n = d - 1 critical points, O = univ.erase j_in (the d - 2 outer points),
Z = (1/(d-2)) * sum over O of zeta j_in / zeta j (scale and rotation invariant),
D_d = closed disk (2d-1)|Z|^2 - 2d Re Z + 1 <= 0 (diameter [1/(2d-1), 1]).
Cases: Re Z >= 0.95 (region HI, via the verified high centroid theorem),
Re Z < 0.95 and Z in D_d (region IN: k = j_in),
Re Z < 0.95 and Z outside D_d (region OUT: some outer k).
-/

namespace DualsmaleTOC

/-! ### Region IDENT -/

theorem idt_gen (μ : ℂ) (b : ℕ → ℂ) (h0 : b 0 = 1) (h1 : b 1 = μ) :
    ∀ N : ℕ, 2 ≤ N →
    Finset.sum (Finset.Ico 1 N) (fun l => ((l + 1 : ℕ) : ℂ) * (μ * b l - b (l + 1))) =
      (Finset.sum (Finset.range N) (fun l => b l)) -
        (1 - μ) * (Finset.sum (Finset.range N) (fun l => ((l + 1 : ℕ) : ℂ) * b l))
        - (N : ℂ) * b N := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.Ico_succ_singleton,
      Finset.sum_singleton, h0, h1]
    push_cast
    ring
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ih, Finset.sum_range_succ, Finset.sum_range_succ]
    push_cast
    ring

theorem ident (N : ℕ) (μ : ℂ) (b : ℕ → ℂ) (hN : 2 ≤ N) (h0 : b 0 = 1) (h1 : b 1 = μ)
    (hbN : b N = 0) :
    Finset.sum (Finset.Ico 1 N) (fun l => ((l + 1 : ℕ) : ℂ) * (μ * b l - b (l + 1))) =
      (Finset.sum (Finset.range N) (fun l => b l)) -
        (1 - μ) * (Finset.sum (Finset.range N) (fun l => ((l + 1 : ℕ) : ℂ) * b l)) := by
  rw [idt_gen μ b h0 h1 N hN, hbN]
  ring

/-! ### Region HI -/

theorem regHi {d : ℕ} (ζ : Fin (d - 1) → ℂ) (j_in : Fin (d - 1))
    (hne : ∀ j : Fin (d - 1), ζ j ≠ 0)
    (hmin : ∀ j : Fin (d - 1), ‖ζ j_in‖ ≤ ‖ζ j‖)
    (hd : 241 ≤ d) (Z : ℂ)
    (hZ : Z = ζ j_in * Finset.sum (Finset.univ.erase j_in) (fun j => 1 / ζ j) / ((d - 2 : ℕ) : ℂ))
    (hZre : (95 : ℝ) / 100 ≤ Z.re) :
    ∃ k : Fin (d - 1),
      (1 : ℝ) ≤ ‖((d - 1 + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1,
          Finset.prod Finset.univ (fun j : Fin (d - 1) => (1 - (t : ℂ) * (ζ k / ζ j)))‖ ∧
      ((∃ i j : Fin (d - 1), ζ i ≠ ζ j) →
        (1 : ℝ) < ‖((d - 1 + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1,
          Finset.prod Finset.univ (fun j : Fin (d - 1) => (1 - (t : ℂ) * (ζ k / ζ j)))‖) := by
  classical
  have hn6 : 6 ≤ d - 1 := by omega
  have hd2pos : (0 : ℝ) < ((d - 2 : ℕ) : ℝ) := by
    have h : 0 < d - 2 := by omega
    exact_mod_cast h
  have hd2ne : ((d - 2 : ℕ) : ℂ) ≠ 0 := by
    have h : d - 2 ≠ 0 := by omega
    exact_mod_cast h
  have hcast : ((d - 1 : ℕ) : ℝ) = ((d - 2 : ℕ) : ℝ) + 1 := by
    have h : d - 1 = (d - 2) + 1 := by omega
    rw [h]; push_cast; ring
  have hn_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by rw [hcast]; linarith
  set c : Fin (d - 1) → ℂ := fun j => ζ j_in / ζ j with hc
  have hc_norm : ∀ j, ‖c j‖ ≤ 1 := by
    intro j
    simp only [hc, norm_div]
    rw [div_le_one (norm_pos_iff.2 (hne j))]
    exact hmin j
  have hc_in : c j_in = 1 := div_self (hne j_in)
  set V : ℂ := ∑ j, c j with hVdef
  have hV : V = 1 + ((d - 2 : ℕ) : ℂ) * Z := by
    have h1 : ((d - 2 : ℕ) : ℂ) * Z = ζ j_in * Finset.sum (Finset.univ.erase j_in) (fun j => 1 / ζ j) := by
      rw [hZ]; field_simp
    rw [h1, Finset.mul_sum, hVdef, ← Finset.add_sum_erase Finset.univ c (Finset.mem_univ j_in), hc_in]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro j _
    simp only [hc]
    ring
  have hVre : V.re = 1 + ((d - 2 : ℕ) : ℝ) * Z.re := by
    rw [hV]; simp
  have hVnorm_ge : 1 + ((d - 2 : ℕ) : ℝ) * Z.re ≤ ‖V‖ := hVre ▸ Complex.re_le_norm V
  have hVpos : 0 < ‖V‖ := by nlinarith
  have hVne : V ≠ 0 := norm_pos_iff.1 hVpos
  have hVle : ‖V‖ ≤ ((d - 1 : ℕ) : ℝ) := by
    calc ‖V‖ ≤ ∑ j, ‖c j‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin (d - 1), (1 : ℝ) := Finset.sum_le_sum (fun j _ => hc_norm j)
      _ = ((d - 1 : ℕ) : ℝ) := by simp
  set u : ℂ := (‖V‖ : ℂ) / V with hu
  have hu_norm : ‖u‖ = 1 := by
    rw [hu, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hVpos, div_self hVpos.ne']
  have hu_ne : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hu_norm
    exact zero_ne_one hu_norm
  set w : Fin (d - 1) → ℂ := fun j => u * c j with hw
  have hw_norm : ∀ j, ‖w j‖ ≤ 1 := by
    intro j
    simp only [hw, norm_mul, hu_norm, one_mul]
    exact hc_norm j
  have hw_in : ‖w j_in‖ = 1 := by
    simp only [hw, norm_mul, hu_norm, hc_in, norm_one, one_mul]
  have hw_sum : ∑ j, w j = (‖V‖ : ℂ) := by
    simp only [hw]
    rw [← Finset.mul_sum, ← hVdef, hu, div_mul_cancel₀ _ hVne]
  have hw_im : (∑ j, w j).im = 0 := by rw [hw_sum]; simp
  have hR : ((∑ j, w j) / ((d - 1 : ℕ) : ℂ)).re = ‖V‖ / ((d - 1 : ℕ) : ℝ) := by
    rw [hw_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
  have hR_ge : (95 : ℝ) / 100 ≤ ‖V‖ / ((d - 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ hn_pos, hcast]; nlinarith
  have hR_le : ‖V‖ / ((d - 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]; exact hVle
  obtain ⟨k₀, -, hk₀⟩ :=
    Finset.exists_max_image Finset.univ (fun j => (w j).re) ⟨j_in, Finset.mem_univ _⟩
  have hratio : ∀ j, w j / w k₀ = ζ k₀ / ζ j := by
    intro j
    simp only [hw, hc]
    have h1 := hne j
    have h2 := hne k₀
    have h3 := hne j_in
    field_simp
  rcases lt_or_eq_of_le hR_le with hlt | heq
  · have H := (Conjectures.Goldbach.DualsmaleFullplaneLyapunovHighCentroid).2.2 (d - 1) w k₀ hn6
      hw_norm ⟨j_in, hw_in⟩ hw_im (fun j => hk₀ j (Finset.mem_univ j))
    simp only at H
    have H2 := H (by rw [hR]; exact hlt)
      (Or.inr (Or.inr (Or.inl ⟨by omega, by rw [hR]; exact hR_ge⟩)))
    simp only [hratio] at H2
    exact ⟨k₀, le_of_lt H2, fun _ => H2⟩
  · have hVeq : ‖V‖ = ((d - 1 : ℕ) : ℝ) := (div_eq_one_iff_eq hn_pos.ne').1 heq
    have hsumre : ∑ j, (w j).re = ((d - 1 : ℕ) : ℝ) := by
      rw [← Complex.re_sum, hw_sum, Complex.ofReal_re, hVeq]
    have hzero : ∑ j, (1 - (w j).re) = 0 := by
      rw [Finset.sum_sub_distrib, hsumre]; simp
    have hre1 : ∀ j, (w j).re = 1 := by
      intro j
      have hnn : ∀ i ∈ Finset.univ, 0 ≤ 1 - (w i).re := fun i _ => by
        linarith [Complex.re_le_norm (w i), hw_norm i]
      have h := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hzero j (Finset.mem_univ j)
      linarith
    have hw1 : ∀ j, w j = 1 := by
      intro j
      have hle1 := hw_norm j
      have hge := Complex.abs_re_le_norm (w j)
      rw [hre1 j, abs_one] at hge
      have him : (w j).im = 0 := Complex.abs_re_eq_norm.1 (by rw [hre1 j, abs_one]; exact le_antisymm hge hle1)
      exact Complex.ext (by simp [hre1 j]) (by simp [him])
    have hζeq : ∀ j, ζ j = ζ j_in := by
      intro j
      have hcj : c j = 1 := by
        have h : u * c j = u * c j_in := by
          rw [show u * c j = w j from rfl, show u * c j_in = w j_in from rfl, hw1 j, hw1 j_in]
        rw [mul_left_cancel₀ hu_ne h, hc_in]
      exact ((div_eq_one_iff_eq (hne j)).1 hcj).symm
    have hint : ((d - 1 + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1,
        Finset.prod Finset.univ (fun j : Fin (d - 1) => (1 - (t : ℂ) * (ζ j_in / ζ j))) = 1 := by
      have hfun : (fun t : ℝ => Finset.prod Finset.univ
          (fun j : Fin (d - 1) => (1 - (t : ℂ) * (ζ j_in / ζ j)))) =
          fun t : ℝ => (((1 - t) ^ (d - 1) : ℝ) : ℂ) := by
        funext t
        rw [Finset.prod_congr rfl (fun j _ => by rw [hζeq j, div_self (hne j_in), mul_one])]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        push_cast
        ring
      rw [hfun, intervalIntegral.integral_ofReal]
      have h1 : ∫ t in (0 : ℝ)..1, (1 - t) ^ (d - 1) = 1 / (((d - 1 : ℕ) : ℝ) + 1) := by
        rw [intervalIntegral.integral_comp_sub_left (fun x => x ^ (d - 1)) 1]
        simp [integral_pow]
      rw [h1]
      have h2 : (((d - 1 : ℕ) : ℝ) + 1) ≠ 0 := by linarith
      rw [Complex.ofReal_div, Complex.ofReal_one]
      push_cast
      have h3 : (((d - 1 : ℕ) : ℂ) + 1) ≠ 0 := by exact_mod_cast h2
      field_simp
    refine ⟨j_in, by rw [hint]; simp, fun ⟨i, j, hij⟩ => absurd ((hζeq i).trans (hζeq j).symm) hij⟩

/-! ### Region INMAIN -/

theorem inm_integral (m : ℕ) (Z : ℂ) (hZ : Z ≠ 0) :
    ∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) * (1 - (t : ℂ) * Z) ^ m =
      (((m + 1 + 1 : ℕ) : ℂ) * Z - 1 + (1 - Z) ^ (m + 1 + 1)) /
        (((m + 1 : ℕ) : ℂ) * ((m + 1 + 1 : ℕ) : ℂ) * Z ^ 2) := by
  have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hm2 : ((m + 1 + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
  have hG : ∀ t : ℝ, HasDerivAt (fun t : ℝ => -(((Z - 1) * ((m + 1 + 1 : ℕ) : ℂ) *
      (1 - (t : ℂ) * Z) ^ (m + 1) + ((m + 1 : ℕ) : ℂ) * (1 - (t : ℂ) * Z) ^ (m + 1 + 1)) /
        (((m + 1 : ℕ) : ℂ) * ((m + 1 + 1 : ℕ) : ℂ) * Z ^ 2)))
      ((1 - (t : ℂ)) * (1 - (t : ℂ) * Z) ^ m) t := by
    intro t
    have h0 : HasDerivAt (fun t : ℝ => ((t : ℝ) : ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    have h1 : HasDerivAt (fun t : ℝ => 1 - (t : ℂ) * Z) (-Z) t := by
      simpa using (h0.mul_const Z).const_sub 1
    have h2 := h1.pow (m + 1)
    have h3 := h1.pow (m + 1 + 1)
    have h4 := (((h2.const_mul ((Z - 1) * ((m + 1 + 1 : ℕ) : ℂ))).add
      (h3.const_mul ((m + 1 : ℕ) : ℂ))).div_const
        (((m + 1 : ℕ) : ℂ) * ((m + 1 + 1 : ℕ) : ℂ) * Z ^ 2)).neg
    refine h4.congr_deriv ?_
    simp only [Nat.add_sub_cancel]
    field_simp
    rw [pow_succ]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG t)]
  · simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul, sub_zero, one_pow, mul_one]
    field_simp
    push_cast
    ring
  · apply Continuous.intervalIntegrable
    fun_prop

theorem inm_binom {R : Type*} [CommRing R] (m : ℕ) (y : R) :
    (1 + y) ^ (m + 2) = 1 + ((m + 2 : ℕ) : R) * y + (((m + 2).choose 2 : ℕ) : R) * y ^ 2 +
      ∑ k ∈ Finset.range m, (((m + 2).choose (k + 3) : ℕ) : R) * y ^ (k + 3) := by
  rw [add_comm, add_pow]
  rw [show m + 2 + 1 = m + 1 + 1 + 1 from rfl]
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
  simp
  ring_nf

theorem inm_exp : Real.exp (17 / 10) ≤ 548 / 100 := by
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp (7 / 10) ≤ 20139 / 10000 := by
    have h := Real.exp_bound (x := 7 / 10) (by norm_num [abs_of_pos]) (n := 5) (by norm_num)
    have h' := (abs_le.mp h).2
    simp [Finset.sum_range_succ, Nat.factorial] at h'
    norm_num [abs_of_pos] at h'
    linarith
  have h3 : Real.exp (17 / 10) = Real.exp 1 * Real.exp (7 / 10) := by
    rw [← Real.exp_add]; norm_num
  rw [h3]
  nlinarith [Real.exp_pos 1, Real.exp_pos (7 / 10)]

theorem inm_poly (N r : ℝ) (hN : 241 ≤ N) (hr : 17 / 10 ≤ N * r) (hr0 : 0 ≤ r)
    (hr2 : r ^ 2 ≤ 95 / 100) :
    102 / 100 * (N - 1) * r ^ 2 ≤ N * r - 5 / 3 := by
  have hn0 : (0 : ℝ) ≤ N - 1 := by linarith
  have hN241 : (0 : ℝ) ≤ N - 241 := by linarith
  rcases le_or_gt r (15 / 1000) with h1 | h1
  · nlinarith [mul_nonneg (mul_nonneg hn0 hr0) (by linarith : (0 : ℝ) ≤ 15 / 1000 - r)]
  rcases le_or_gt r (1 / 2) with h2 | h2
  · nlinarith [mul_nonneg (mul_nonneg hn0 hr0) (by linarith : (0 : ℝ) ≤ 1 / 2 - r),
      mul_nonneg hN241 hr0]
  rcases le_or_gt r (95 / 100) with h3 | h3
  · nlinarith [mul_nonneg (mul_nonneg hn0 hr0) (by linarith : (0 : ℝ) ≤ 95 / 100 - r),
      mul_nonneg hN241 hr0]
  · have h4 : r ≤ 9747 / 10000 := by nlinarith
    nlinarith [mul_nonneg (mul_nonneg hn0 hr0) (by linarith : (0 : ℝ) ≤ 9747 / 10000 - r),
      mul_nonneg hN241 hr0]

theorem inm_caseA (N : ℕ) (hN : 241 ≤ N) (Z : ℂ) (hZre : Z.re ≤ (95 : ℝ) / 100)
    (hD : (2 * (N : ℝ) - 1) * ‖Z‖ ^ 2 - 2 * (N : ℝ) * Z.re + 1 ≤ 0)
    (hr : 17 / 10 ≤ (N : ℝ) * ‖Z‖) :
    (102 : ℝ) / 100 * ((N : ℝ) - 1) * ‖Z‖ ^ 2 ≤ ‖(N : ℂ) * Z - 1 + (1 - Z) ^ N‖ := by
  have hNge : (241 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hr0 : 0 ≤ ‖Z‖ := norm_nonneg Z
  have hsq : ‖Z‖ ^ 2 = Z.re ^ 2 + Z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hw : ‖1 - Z‖ ^ 2 = 1 - 2 * Z.re + ‖Z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hsq]; simp; ring
  have hx1 : 1 ≤ (2 * (N : ℝ) - 1) * Z.re := by
    by_contra h
    rw [not_le] at h
    nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - (2 * (N : ℝ) - 1) * Z.re)
      (by linarith : (0 : ℝ) < 1 - Z.re), sq_nonneg Z.im]
  have hr2 : ‖Z‖ ^ 2 ≤ 95 / 100 := by nlinarith
  have hwq : (2 * (N : ℝ) - 1) * ‖1 - Z‖ ≤ 2 * (N : ℝ) - 2 := by
    have h1 : (2 * (N : ℝ) - 1) * ‖1 - Z‖ ^ 2 ≤ (2 * (N : ℝ) - 2) * (1 - Z.re) := by
      rw [hw]; nlinarith
    have h2 : (2 * (N : ℝ) - 1) * (2 * (N : ℝ) - 2) * (1 - Z.re) ≤ (2 * (N : ℝ) - 2) ^ 2 := by
      nlinarith
    have h3 : ((2 * (N : ℝ) - 1) * ‖1 - Z‖) ^ 2 ≤ (2 * (N : ℝ) - 2) ^ 2 := by
      nlinarith
    nlinarith [norm_nonneg (1 - Z)]
  have hpos : (0 : ℝ) < 2 * (N : ℝ) - 2 := by linarith
  have hpos1 : (0 : ℝ) < 2 * (N : ℝ) - 1 := by linarith
  have hne : (2 * (N : ℝ) - 2) ≠ 0 := ne_of_gt hpos
  have hne1 : (2 * (N : ℝ) - 1) ≠ 0 := ne_of_gt hpos1
  have hne2 : ((N : ℝ) - 1) ≠ 0 := by intro h; linarith
  have hqN : ((2 * (N : ℝ) - 2) / (2 * (N : ℝ) - 1)) ^ N ≤ 2 / 3 := by
    have hp := one_add_mul_le_pow (a := 1 / (2 * (N : ℝ) - 2))
      (by have : 0 < 1 / (2 * (N : ℝ) - 2) := by positivity
          linarith) N
    have hqp : (2 * (N : ℝ) - 2) / (2 * (N : ℝ) - 1) * (1 + 1 / (2 * (N : ℝ) - 2)) = 1 := by
      field_simp; ring
    have hprod : ((2 * (N : ℝ) - 2) / (2 * (N : ℝ) - 1)) ^ N *
        (1 + 1 / (2 * (N : ℝ) - 2)) ^ N = 1 := by
      rw [← mul_pow, hqp, one_pow]
    have hge : (3 : ℝ) / 2 ≤ 1 + (N : ℝ) * (1 / (2 * (N : ℝ) - 2)) := by
      rw [mul_one_div, ← sub_nonneg]
      have : 1 + (N : ℝ) / (2 * (N : ℝ) - 2) - 3 / 2 = 1 / (2 * (N : ℝ) - 2) := by
        field_simp; ring
      rw [this]; positivity
    have hq0 : 0 ≤ ((2 * (N : ℝ) - 2) / (2 * (N : ℝ) - 1)) ^ N := by positivity
    nlinarith
  have hwN : ‖(1 - Z) ^ N‖ ≤ 2 / 3 := by
    rw [norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) ?_ _).trans hqN
    rw [le_div_iff₀ hpos1]; linarith
  have hlin : (N : ℝ) * ‖Z‖ - 1 ≤ ‖(N : ℂ) * Z - 1‖ := by
    have := norm_sub_norm_le ((N : ℂ) * Z) 1
    rw [norm_mul, Complex.norm_natCast, norm_one] at this
    exact this
  have htri : ‖(N : ℂ) * Z - 1‖ - ‖(1 - Z) ^ N‖ ≤ ‖(N : ℂ) * Z - 1 + (1 - Z) ^ N‖ := by
    have := norm_sub_le ((N : ℂ) * Z - 1 + (1 - Z) ^ N) ((1 - Z) ^ N)
    rw [add_sub_cancel_right] at this
    linarith
  have := inm_poly (N : ℝ) ‖Z‖ hNge hr hr0 hr2
  linarith

theorem inm_caseB (N : ℕ) (hN : 241 ≤ N) (Z : ℂ) (hr : (N : ℝ) * ‖Z‖ ≤ 17 / 10) :
    (102 : ℝ) / 100 * ((N : ℝ) - 1) * ‖Z‖ ^ 2 ≤ ‖(N : ℂ) * Z - 1 + (1 - Z) ^ N‖ := by
  obtain ⟨m, hm⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  have hNge : (241 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hc2 : ((N.choose 2 : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
    rw [Nat.cast_choose_two]
  have hc2C : ((N.choose 2 : ℕ) : ℂ) = (((N.choose 2 : ℕ) : ℝ) : ℂ) := by norm_cast
  have hr0 : 0 ≤ ‖Z‖ := norm_nonneg Z
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 17 / 10 / (N : ℝ) := ⟨_, rfl⟩
  have hρpos : 0 < ρ := by rw [hρ]; positivity
  have hNρ : (N : ℝ) * ρ = 17 / 10 := by rw [hρ]; field_simp
  have hrρ : ‖Z‖ ≤ ρ := by
    rw [hρ, le_div_iff₀ hNpos]; linarith [mul_comm (N : ℝ) ‖Z‖]
  have hexp := inm_binom (R := ℂ) m (-Z)
  rw [← hm] at hexp
  have hnum : (N : ℂ) * Z - 1 + (1 - Z) ^ N =
      ((N.choose 2 : ℕ) : ℂ) * Z ^ 2 +
        ∑ k ∈ Finset.range m, ((N.choose (k + 3) : ℕ) : ℂ) * (-Z) ^ (k + 3) := by
    rw [sub_eq_add_neg (1 : ℂ) Z, hexp]; ring
  have hSle : ‖∑ k ∈ Finset.range m, ((N.choose (k + 3) : ℕ) : ℂ) * (-Z) ^ (k + 3)‖ ≤
      ∑ k ∈ Finset.range m, ((N.choose (k + 3) : ℕ) : ℝ) * ‖Z‖ ^ (k + 3) := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [norm_mul, norm_pow, norm_neg, Complex.norm_natCast]
  have hST : ρ ^ 2 * ∑ k ∈ Finset.range m, ((N.choose (k + 3) : ℕ) : ℝ) * ‖Z‖ ^ (k + 3) ≤
      ‖Z‖ ^ 2 * ∑ k ∈ Finset.range m, ((N.choose (k + 3) : ℕ) : ℝ) * ρ ^ (k + 3) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum (fun k _ => ?_)
    have hk : ‖Z‖ ^ (k + 1) ≤ ρ ^ (k + 1) := pow_le_pow_left₀ hr0 hrρ _
    have hc : (0 : ℝ) ≤ ((N.choose (k + 3) : ℕ) : ℝ) := Nat.cast_nonneg _
    have e1 : ρ ^ 2 * (((N.choose (k + 3) : ℕ) : ℝ) * ‖Z‖ ^ (k + 3)) =
        (((N.choose (k + 3) : ℕ) : ℝ) * ρ ^ 2 * ‖Z‖ ^ 2) * ‖Z‖ ^ (k + 1) := by ring
    have e2 : ‖Z‖ ^ 2 * (((N.choose (k + 3) : ℕ) : ℝ) * ρ ^ (k + 3)) =
        (((N.choose (k + 3) : ℕ) : ℝ) * ρ ^ 2 * ‖Z‖ ^ 2) * ρ ^ (k + 1) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hk (by positivity)
  have hexpR := inm_binom (R := ℝ) m ρ
  rw [← hm] at hexpR
  have hpow : (1 + ρ) ^ N ≤ 548 / 100 := by
    have h1 : (1 + ρ) ^ N ≤ Real.exp ρ ^ N :=
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp ρ]) _
    have h2 : Real.exp ρ ^ N = Real.exp (17 / 10) := by
      rw [← Real.exp_nat_mul, hNρ]
    linarith [inm_exp]
  have hT : ∑ k ∈ Finset.range m, ((N.choose (k + 3) : ℕ) : ℝ) * ρ ^ (k + 3) ≤
      278 / 100 - (N : ℝ) * ((N : ℝ) - 1) / 2 * ρ ^ 2 := by
    have : ∑ k ∈ Finset.range m, ((N.choose (k + 3) : ℕ) : ℝ) * ρ ^ (k + 3) =
        (1 + ρ) ^ N - 1 - (N : ℝ) * ρ - ((N.choose 2 : ℕ) : ℝ) * ρ ^ 2 := by
      rw [hexpR]; ring
    rw [this, hc2]; linarith
  set s := ‖∑ k ∈ Finset.range m, ((N.choose (k + 3) : ℕ) : ℂ) * (-Z) ^ (k + 3)‖ with hs
  have hρ2 : (N : ℝ) ^ 2 * ρ ^ 2 = 289 / 100 := by rw [← mul_pow, hNρ]; norm_num
  have key : ρ ^ 2 * s ≤ ‖Z‖ ^ 2 * (278 / 100 - (N : ℝ) * ((N : ℝ) - 1) / 2 * ρ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hSle (sq_nonneg ρ)
    have h2 := mul_le_mul_of_nonneg_left hT (sq_nonneg ‖Z‖)
    linarith
  have key2 : 289 / 100 * s ≤
      ‖Z‖ ^ 2 * (278 / 100 * (N : ℝ) ^ 2 - (N : ℝ) * ((N : ℝ) - 1) / 2 * (289 / 100)) := by
    calc 289 / 100 * s = (N : ℝ) ^ 2 * (ρ ^ 2 * s) := by rw [← hρ2]; ring
      _ ≤ (N : ℝ) ^ 2 * (‖Z‖ ^ 2 * (278 / 100 - (N : ℝ) * ((N : ℝ) - 1) / 2 * ρ ^ 2)) :=
          mul_le_mul_of_nonneg_left key (sq_nonneg _)
      _ = ‖Z‖ ^ 2 * (278 / 100 * (N : ℝ) ^ 2 - (N : ℝ) * ((N : ℝ) - 1) / 2 * ((N : ℝ) ^ 2 * ρ ^ 2)) := by
          ring
      _ = _ := by rw [hρ2]
  have hnorm : (N : ℝ) * ((N : ℝ) - 1) / 2 * ‖Z‖ ^ 2 - s ≤ ‖(N : ℂ) * Z - 1 + (1 - Z) ^ N‖ := by
    rw [hnum]
    have := norm_sub_le (((N.choose 2 : ℕ) : ℂ) * Z ^ 2 +
        ∑ k ∈ Finset.range m, ((N.choose (k + 3) : ℕ) : ℂ) * (-Z) ^ (k + 3))
      (∑ k ∈ Finset.range m, ((N.choose (k + 3) : ℕ) : ℂ) * (-Z) ^ (k + 3))
    rw [add_sub_cancel_right, norm_mul, norm_pow, Complex.norm_natCast, hc2] at this
    linarith
  have hpoly : 0 ≤ 11 / 100 * (N : ℝ) ^ 2 - 58378 / 10000 * (N : ℝ) + 29478 / 10000 := by
    nlinarith
  nlinarith [mul_nonneg (sq_nonneg ‖Z‖) hpoly]

theorem inMain (n : ℕ) (hn : 240 ≤ n) (Z : ℂ) (hZre : Z.re ≤ (95 : ℝ) / 100)
    (hD : (2 * ((n + 1 : ℕ) : ℝ) - 1) * ‖Z‖ ^ 2 - 2 * ((n + 1 : ℕ) : ℝ) * Z.re + 1 ≤ 0) :
    (102 : ℝ) / 100 ≤
      ‖((n + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) * (1 - (t : ℂ) * Z) ^ (n - 1)‖ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hZ0 : Z ≠ 0 := by
    rintro rfl
    norm_num at hD
  rw [Nat.add_sub_cancel, inm_integral m Z hZ0]
  have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hm2 : ((m + 1 + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
  have hF : ((m + 1 + 1 : ℕ) : ℂ) * ((((m + 1 + 1 : ℕ) : ℂ) * Z - 1 + (1 - Z) ^ (m + 1 + 1)) /
        (((m + 1 : ℕ) : ℂ) * ((m + 1 + 1 : ℕ) : ℂ) * Z ^ 2)) =
      (((m + 1 + 1 : ℕ) : ℂ) * Z - 1 + (1 - Z) ^ (m + 1 + 1)) / (((m + 1 : ℕ) : ℂ) * Z ^ 2) := by
    field_simp
  rw [hF, norm_div, norm_mul, norm_pow, Complex.norm_natCast]
  have hZpos : 0 < ‖Z‖ := norm_pos_iff.mpr hZ0
  rw [le_div_iff₀ (by positivity)]
  have key : (102 : ℝ) / 100 * (((m + 1 + 1 : ℕ) : ℝ) - 1) * ‖Z‖ ^ 2 ≤
      ‖((m + 1 + 1 : ℕ) : ℂ) * Z - 1 + (1 - Z) ^ (m + 1 + 1)‖ := by
    rcases le_total (((m + 1 + 1 : ℕ) : ℝ) * ‖Z‖) (17 / 10) with h | h
    · exact inm_caseB (m + 1 + 1) (by omega) Z h
    · exact inm_caseA (m + 1 + 1) (by omega) Z hZre hD h
  have hc : (((m + 1 + 1 : ℕ) : ℝ) - 1) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hc] at key
  linarith


/-! ### Region INPERT -/

theorem inPert {d : ℕ} (ζ : Fin (d - 1) → ℂ) (j_in j_out : Fin (d - 1))
    (hne : ∀ j : Fin (d - 1), ζ j ≠ 0) (hio : j_in ≠ j_out)
    (hmin : ∀ j : Fin (d - 1), ‖ζ j_in‖ ≤ ‖ζ j‖)
    (hmin2 : ∀ j : Fin (d - 1), j ≠ j_in → ‖ζ j_out‖ ≤ ‖ζ j‖) (R : ℝ)
    (hR : R = ‖(1 / ((d - 2 : ℕ) : ℂ)) *
      Finset.sum (Finset.univ.erase j_in) (fun j => ((‖ζ j_out‖ : ℂ) / ζ j))‖)
    (hcase : (241 ≤ d ∧ (985 : ℝ) / 1000 ≤ R) ∨ (412 ≤ d ∧ (95 : ℝ) / 100 ≤ R)) (Z : ℂ)
    (hZ : Z = ζ j_in * Finset.sum (Finset.univ.erase j_in) (fun j => 1 / ζ j) / ((d - 2 : ℕ) : ℂ))
    (hZre : Z.re < (95 : ℝ) / 100)
    (hD : (2 * (d : ℝ) - 1) * ‖Z‖ ^ 2 - 2 * (d : ℝ) * Z.re + 1 ≤ 0) :
    ‖((d - 1 + 1 : ℕ) : ℂ) * (∫ t in (0 : ℝ)..1,
        Finset.prod Finset.univ (fun j : Fin (d - 1) => (1 - (t : ℂ) * (ζ j_in / ζ j)))) -
      ((d - 1 + 1 : ℕ) : ℂ) * (∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) * (1 - (t : ℂ) * Z) ^ (d - 1 - 1))‖ ≤
      (1 / 100 : ℝ) *
        ‖((d - 1 + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) * (1 - (t : ℂ) * Z) ^ (d - 1 - 1)‖ := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by rcases hcase with h | h <;> omega⟩
  exact inp_core m ζ j_in j_out hne hmin2 R hR hcase Z hZ hZre hD

/-! ### Region OUT -/

section
open Finset MeasureTheory Polynomial
open scoped BigOperators Interval

theorem out_varianceBound {n : ℕ} (x : Fin n → ℝ) {R M : ℝ}
    (hmean : ∑ j, x j = (n : ℝ) * R)
    (hlo : ∀ j, -1 ≤ x j) (hhi : ∀ j, x j ≤ M) :
    ∑ j, (x j - R)^2 ≤ (n : ℝ) * (1 + R) * (M - R) := by
  have hzero : ∑ j, (x j - R) = 0 := by
    rw [Finset.sum_sub_distrib, hmean]
    simp
  calc
    ∑ j, (x j - R)^2 ≤
        ∑ j, ((M - R - (1 + R)) * (x j - R) + (1 + R) * (M - R)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hp := mul_nonneg (show 0 ≤ x j + 1 by linarith [hlo j])
        (sub_nonneg.mpr (hhi j))
      nlinarith
    _ = (n : ℝ) * (1 + R) * (M - R) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hzero]
      simp
      ring

theorem out_complexMeanEq {n : ℕ} (w : Fin n → ℂ) (hn : 0 < n)
    (him : (∑ j, w j).im = 0) :
    (∑ j, w j) = (n : ℂ) * (((∑ j, w j) / (n : ℂ)).re : ℂ) := by
  apply Complex.ext
  · rw [Complex.div_natCast_re, Complex.mul_re]
    simp [mul_div_cancel₀, (show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne')]
  · rw [him, Complex.mul_im]
    simp

theorem out_normalizedCoordinates (z : ℂ) {R : ℝ} (hR : 0 < R) :
    ((z / (R : ℂ) - 1).re = (z.re - R) / R) ∧
      ((z / (R : ℂ) - 1).im = z.im / R) := by
  constructor
  · rw [Complex.sub_re, Complex.div_ofReal_re, Complex.one_re, sub_div, div_self hR.ne']
  · simp

theorem out_normalizedMoments {n : ℕ} (w : Fin n → ℂ) (R : ℝ)
    (hR : 0 < R) (hmean : (∑ j, w j) = (n : ℂ) * (R : ℂ)) :
    let a : Fin n → ℂ := fun j => w j / (R : ℂ) - 1
    (∑ j, a j) = 0 ∧
      R ^ 2 * (∑ j, ‖a j‖ ^ 2) = (∑ j, ‖w j‖ ^ 2) - (n : ℝ) * R ^ 2 ∧
      (∑ j, (a j).re ^ 2) = (∑ j, ((w j).re - R) ^ 2) / R ^ 2 ∧
      (∑ j, (a j).im ^ 2) = (∑ j, (w j).im ^ 2) / R ^ 2 := by
  intro a
  have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have ha (j : Fin n) : a j = (w j - (R : ℂ)) / (R : ℂ) := by
    dsimp only [a]
    rw [sub_div, div_self hRC]
  have hre : ∑ j, (w j).re = (n : ℝ) * R := by
    simpa [Complex.re_sum, Complex.mul_re] using congrArg Complex.re hmean
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [a, Finset.sum_sub_distrib, ← Finset.sum_div, hmean,
      mul_div_cancel_right₀ _ hRC, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sub_self]
  · calc
      R ^ 2 * (∑ j, ‖a j‖ ^ 2) = ∑ j, ‖w j - (R : ℂ)‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ha, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, div_pow]
        field_simp
      _ = ∑ j, (‖w j‖ ^ 2 + R ^ 2 - (2 * R) * (w j).re) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
          Complex.normSq_eq_norm_sq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
        simp [Complex.mul_re]
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hre]
        simp
        ring
  · simp only [a, fun j => (out_normalizedCoordinates (w j) hR).1, div_pow, Finset.sum_div]
  · simp only [a, fun j => (out_normalizedCoordinates (w j) hR).2, div_pow, Finset.sum_div]

theorem out_sumSquareRe {n : ℕ} (a : Fin n → ℂ) :
    (∑ j, a j ^ 2).re = (∑ j, (a j).re ^ 2) - (∑ j, (a j).im ^ 2) := by
  simp [Complex.re_sum, pow_two, Complex.mul_re, Finset.sum_sub_distrib]

theorem out_sumNormSqParts {n : ℕ} (a : Fin n → ℂ) :
    (∑ j, ‖a j‖ ^ 2) = (∑ j, (a j).re ^ 2) + (∑ j, (a j).im ^ 2) := by
  simp_rw [Complex.sq_norm, Complex.normSq_apply, Finset.sum_add_distrib, pow_two]

theorem out_normProdLePow {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (z : ι → ℂ)
    {c : ℝ} (hc : 0 ≤ c) (hle : ∑ j ∈ s, ‖z j‖ ^ 2 ≤ (s.card : ℝ) * c ^ 2) :
    ‖∏ j ∈ s, z j‖ ≤ c ^ s.card := by
  have hspos : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have hgm := Real.geom_mean_le_arith_mean s (fun _ => (1 : ℝ)) (fun j => ‖z j‖ ^ 2)
    (fun _ _ => zero_le_one) (by simpa using hspos) (fun _ _ => sq_nonneg _)
  simp only [Real.rpow_one, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at hgm
  have h' : (∑ j ∈ s, ‖z j‖ ^ 2) / (s.card : ℝ) ≤ c ^ 2 :=
    (div_le_iff₀ hspos).mpr ((mul_comm (s.card : ℝ) (c ^ 2)) ▸ hle)
  have h := hgm.trans h'
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg
    (fun j _ => sq_nonneg ‖z j‖)) _) h s.card
  rw [Real.rpow_inv_natCast_pow (Finset.prod_nonneg (fun j _ => sq_nonneg ‖z j‖))
    hs.card_pos.ne', Finset.prod_pow, ← norm_prod, ← pow_mul, Nat.mul_comm, pow_mul] at hpow
  exact (sq_le_sq₀ (norm_nonneg _) (pow_nonneg hc _)).mp hpow

theorem out_centeredNormSqSum {n : ℕ} (a : Fin n → ℂ) (q : ℂ)
    (ha : ∑ j, a j = 0) :
    ∑ j, ‖(1 : ℂ) - q * (1 + a j)‖ ^ 2 =
      (n : ℝ) * ‖(1 : ℂ) - q‖ ^ 2 + ‖q‖ ^ 2 * ∑ j, ‖a j‖ ^ 2 := by
  calc
    ∑ j, ‖(1 : ℂ) - q * (1 + a j)‖ ^ 2 =
        ∑ j, (‖(1 : ℂ) - q‖ ^ 2 + ‖q‖ ^ 2 * ‖a j‖ ^ 2 -
          2 * (((1 : ℂ) - q) * star (q * a j)).re) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (1 : ℂ) - q * (1 + a j) = (1 - q) - q * a j by ring,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
        Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_mul, mul_pow]
      rfl
    _ = _ := by
      have hstar : ∑ j, star (q * a j) = 0 := by
        change ∑ j, (starRingEnd ℂ) (q * a j) = 0
        rw [← map_sum, ← Finset.mul_sum, ha, mul_zero, map_zero]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum, hstar]
      simp

theorem out_highCoefficientBound {n k : ℕ} (a : Fin n → ℂ)
    (hk₂ : 2 ≤ k) (hkn : k ≤ n) (hhalf : n / 2 < k)
    (hV : ∑ j, ‖a j‖ ^ 2 ≤ (n : ℝ) / 5) :
    ‖∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ j ∈ S, a j‖ /
      (n.choose k : ℝ) ≤
      (2 * (∑ j, ‖a j‖ ^ 2) / (n : ℝ)) * (16 / 25 : ℝ) ^ (k - 2) := by
  classical
  let V : ℝ := ∑ j, ‖a j‖ ^ 2
  let c : ℝ := Real.sqrt (V / (k : ℝ))
  have hV₀ : 0 ≤ V := Finset.sum_nonneg fun j _ => sq_nonneg ‖a j‖
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk₀ : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkn₂ : (n : ℝ) ≤ 2 * (k : ℝ) := by
    exact_mod_cast (show n ≤ 2 * k by omega)
  have hc₀ : 0 ≤ c := Real.sqrt_nonneg _
  have hc₂ : c ^ 2 = V / (k : ℝ) := Real.sq_sqrt (div_nonneg hV₀ hk₀.le)
  have hc₂le : c ^ 2 ≤ 2 * V / (n : ℝ) := by
    rw [hc₂, div_le_div_iff₀ hk₀ hn₀]
    calc
      V * (n : ℝ) ≤ V * (2 * (k : ℝ)) := mul_le_mul_of_nonneg_left hkn₂ hV₀
      _ = 2 * V * (k : ℝ) := by ring
  have hc : c ≤ 16 / 25 := by
    apply (sq_le_sq₀ hc₀ (by norm_num)).mp
    have h : 2 * V / (n : ℝ) ≤ 2 / 5 := by
      apply (div_le_iff₀ hn₀).mpr
      have hV' : V ≤ (n : ℝ) / 5 := hV
      linarith
    exact hc₂le.trans (h.trans (by norm_num))
  have hprod (S : Finset (Fin n))
      (hS : S ∈ (Finset.univ : Finset (Fin n)).powersetCard k) :
      ‖∏ j ∈ S, a j‖ ≤ c ^ k := by
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have hSne : S.Nonempty := Finset.card_pos.mp (by rw [hScard]; omega)
    rw [← hScard]
    apply out_normProdLePow S hSne a hc₀
    rw [hScard, hc₂, mul_div_cancel₀ _ hk₀.ne']
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun j _ _ =>
      sq_nonneg ‖a j‖
  have hchoose : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  calc
    _ ≤ c ^ k := by
      apply (div_le_iff₀ hchoose).mpr
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hprod).trans_eq ?_)
      simp [Finset.card_powersetCard, mul_comm]
    _ = c ^ 2 * c ^ (k - 2) := by
      rw [← pow_add, show 2 + (k - 2) = k by omega]
    _ ≤ _ := mul_le_mul hc₂le (pow_le_pow_left₀ hc₀ hc _) (pow_nonneg hc₀ _)
      (div_nonneg (mul_nonneg (by norm_num) hV₀) hn₀.le)


theorem out_segmentProductBound {n : ℕ} (hn : 40 ≤ n) (a : Fin n → ℂ)
    (ha : ∑ j, a j = 0) (u : ℂ) (hu : ‖u‖ ≤ 1) (hu₁ : ‖1 - u‖ ^ 2 ≤ 1 / 5)
    (huV : ‖1 - u‖ ^ 2 ≤ ∑ j, ‖a j‖ ^ 2)
    (hv : ∑ j, ‖a j‖ ^ 2 ≤ (n : ℝ) / 5) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    ‖∏ j, (1 - (1 + (t : ℂ) * (u - 1)) * (1 + a j))‖ ≤
      2 * (∑ j, ‖a j‖ ^ 2) * (16 / 25 : ℝ) ^ (n - 2) := by
  let V : ℝ := ∑ j, ‖a j‖ ^ 2
  let z : ℂ := 1 + (t : ℂ) * (u - 1)
  let m : ℝ := ‖1 - z‖ ^ 2 + V / (n : ℝ)
  let b : ℝ := Real.sqrt m
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : 0 < (n : ℝ) := by linarith
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun j _ => sq_nonneg ‖a j‖
  have hz : ‖z‖ ≤ 1 := by
    have hz' : z = ((1 - t : ℝ) : ℂ) + (t : ℂ) * u := by
      dsimp only [z]
      push_cast
      ring
    rw [hz']
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0]
    have htu : t * ‖u‖ ≤ t := by simpa using mul_le_mul_of_nonneg_left hu ht0
    linarith only [htu]
  have hdist : ‖1 - z‖ ≤ ‖1 - u‖ := by
    have hz' : 1 - z = (t : ℂ) * (1 - u) := by dsimp only [z]; ring
    rw [hz', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
    simpa using mul_le_mul_of_nonneg_right ht1 (norm_nonneg (1 - u))
  have hsq : ‖1 - z‖ ^ 2 ≤ ‖1 - u‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdist 2
  have hzsq : ‖z‖ ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg z) hz 2
  have hm0 : 0 ≤ m := add_nonneg (sq_nonneg _) (div_nonneg hV0 hn0.le)
  have hb0 : 0 ≤ b := Real.sqrt_nonneg m
  have hb2 : b ^ 2 = m := Real.sq_sqrt hm0
  have hVr : V / (n : ℝ) ≤ 1 / 5 := by
    apply (div_le_iff₀ hn0).mpr
    change V ≤ (1 / 5) * (n : ℝ)
    linarith only [show V ≤ (n : ℝ) / 5 from hv]
  have hVn : V / (n : ℝ) ≤ V :=
    (div_le_iff₀ hn0).mpr (le_mul_of_one_le_right hV0 hn1)
  have hbm : b ≤ 16 / 25 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    change ‖1 - z‖ ^ 2 + V / (n : ℝ) ≤ (16 / 25 : ℝ) ^ 2
    linarith only [hsq.trans hu₁, hVr]
  have hbV : b ^ 2 ≤ 2 * V := by
    rw [hb2]
    change ‖1 - z‖ ^ 2 + V / (n : ℝ) ≤ 2 * V
    linarith only [hsq.trans huV, hVn]
  have hmean : ∑ j, ‖(1 : ℂ) - z * (1 + a j)‖ ^ 2 ≤ (n : ℝ) * b ^ 2 := by
    rw [out_centeredNormSqSum a z ha, hb2]
    change (n : ℝ) * ‖1 - z‖ ^ 2 + ‖z‖ ^ 2 * V ≤
      (n : ℝ) * (‖1 - z‖ ^ 2 + V / (n : ℝ))
    have hzV := mul_le_mul_of_nonneg_right hzsq hV0
    rw [mul_add, mul_div_cancel₀ V hn0.ne']
    linarith only [hzV]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr
    ⟨⟨0, by omega⟩⟩
  have hp := out_normProdLePow Finset.univ hne (fun j => (1 : ℂ) - z * (1 + a j)) hb0
    (by simpa only [Finset.card_fin] using hmean)
  simp only [Finset.card_fin] at hp
  calc
    _ ≤ b ^ n := hp
    _ = b ^ 2 * b ^ (n - 2) := by rw [← pow_add, show 2 + (n - 2) = n by omega]
    _ ≤ _ := mul_le_mul hbV (pow_le_pow_left₀ hb0 hbm _) (pow_nonneg hb0 _)
      (mul_nonneg (by norm_num) hV0)

theorem out_chooseTwo (n : ℕ) (hn : 6 ≤ n) :
    (n.choose 2 : ℝ) * 2 = (n : ℝ) * ((n : ℝ) - 1) := by
  have h : (n - 1) * n = 2 * n.choose 2 := by
    have h := Nat.descFactorial_eq_factorial_mul_choose n 2
    norm_num [show (2 : ℕ) = 1 + 1 by rfl, Nat.descFactorial_succ,
      Nat.descFactorial_one, Nat.descFactorial_zero, Nat.factorial_succ, Nat.factorial_zero] at h
    exact h
  have h' : (((n - 1 : ℕ) : ℝ)) * (n : ℝ) = 2 * (n.choose 2 : ℝ) := by
    exact_mod_cast h
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h'
  linarith only [h']

theorem out_chooseThree (n : ℕ) (hn : 6 ≤ n) :
    (n.choose 3 : ℝ) * 6 = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  have h : (n - 2) * ((n - 1) * n) = 6 * n.choose 3 := by
    have h := Nat.descFactorial_eq_factorial_mul_choose n 3
    norm_num [show (3 : ℕ) = 2 + 1 by rfl, show (2 : ℕ) = 1 + 1 by rfl,
      Nat.descFactorial_succ, Nat.descFactorial_one, Nat.descFactorial_zero,
      Nat.factorial_succ, Nat.factorial_zero] at h
    exact h
  have h' : (((n - 2 : ℕ) : ℝ)) * ((((n - 1 : ℕ) : ℝ)) * (n : ℝ)) =
      6 * (n.choose 3 : ℝ) := by exact_mod_cast h
  rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 1 ≤ n),
    Nat.cast_one, Nat.cast_ofNat] at h'
  linarith only [h']

noncomputable def out_elemSymmC (n : ℕ) (δ : Fin n → ℂ) (k : ℕ) : ℂ :=
  Finset.sum ((Finset.univ : Finset (Fin n)).powersetCard k)
    (fun S => Finset.prod S (fun j => δ j))

theorem out_prod_one_add_mul_C (n : ℕ) (δ : Fin n → ℂ) (w : ℂ) :
    Finset.prod Finset.univ (fun j : Fin n => (1 : ℂ) + δ j * w) =
      Finset.sum (Finset.range (n + 1)) (fun m => out_elemSymmC n δ m * w ^ m) := by
  rw [Finset.prod_one_add, Finset.powerset_card_disjiUnion]
  erw [Finset.sum_disjiUnion]
  rw [Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  unfold out_elemSymmC
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  have hcard : S.card = m := (Finset.mem_powersetCard.mp hS).2
  rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]

theorem out_orth_two_pi (d : ℤ) :
    intervalIntegral (fun θ : ℝ => Complex.exp (((d : ℂ) * Complex.I) * (θ : ℂ)))
      0 (2 * Real.pi) volume =
      if d = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hd : d = 0
  · subst hd
    simp
  · have hdc : (d : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hd) Complex.I_ne_zero
    rw [integral_exp_mul_complex hdc]
    have h2pi : Complex.exp (((d : ℂ) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have harg : ((d : ℂ) * Complex.I) * ((2 * Real.pi : ℝ) : ℂ) =
          (d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    push_cast at h2pi
    simp [hd, h2pi]

theorem out_norm_one_add_le_exp (z : ℂ) :
    ‖(1 : ℂ) + z‖ ≤ Real.exp (z.re + ‖z‖ ^ 2 / 2) := by
  have hsq : ‖(1 : ℂ) + z‖ ^ 2 = 1 + (2 * z.re + ‖z‖ ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      zero_add]
    ring
  have hexp : 1 + (2 * z.re + ‖z‖ ^ 2) ≤ Real.exp (2 * z.re + ‖z‖ ^ 2) := by
    linarith [Real.add_one_le_exp (2 * z.re + ‖z‖ ^ 2)]
  have hsq_exp : Real.exp (2 * z.re + ‖z‖ ^ 2) = (Real.exp (z.re + ‖z‖ ^ 2 / 2)) ^ 2 := by
    rw [pow_two (Real.exp _), ← Real.exp_add]
    congr 1
    ring
  rw [← sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le, hsq, ← hsq_exp]
  exact hexp

theorem out_centeredCoefficientBound :
    ∀ (n k : ℕ) (δ : Fin n → ℂ), 2 ≤ k → k ≤ n → Finset.sum Finset.univ (fun j : Fin n => δ j) = 0 →
      let σ2 : ℝ := Finset.sum Finset.univ (fun j : Fin n => ‖δ j‖ ^ 2);
      ‖Finset.sum ((Finset.univ : Finset (Fin n)).powersetCard k) (fun S => Finset.prod S (fun j => δ j))‖ ≤
        (Real.exp 1 * σ2 / (k : ℝ)) ^ ((k : ℝ) / 2) := by
  intro n k δ hk2 hkn hsum
  dsimp only
  set σ2 : ℝ := Finset.sum Finset.univ (fun j : Fin n => ‖δ j‖ ^ 2)
  have hσ2_nonneg : 0 ≤ σ2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  by_cases hσ2_zero : σ2 = 0
  · have hδ_zero : ∀ j : Fin n, δ j = 0 := by
      have hsq : ∀ j ∈ (Finset.univ : Finset (Fin n)), ‖δ j‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hσ2_zero
      intro j
      have h1 : ‖δ j‖ ^ 2 = 0 := hsq j (Finset.mem_univ j)
      have h2 : ‖δ j‖ = 0 := sq_eq_zero_iff.mp h1
      exact norm_eq_zero.mp h2
    have hprod_zero : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        Finset.prod S (fun j => δ j) = 0 := by
      intro S hS
      have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨j, hj⟩
      exact Finset.prod_eq_zero hj (hδ_zero j)
    rw [Finset.sum_eq_zero hprod_zero, norm_zero]
    rw [hσ2_zero, mul_zero, zero_div, Real.zero_rpow (by positivity)]
  · have hσ2_pos : 0 < σ2 := lt_of_le_of_ne hσ2_nonneg (Ne.symm hσ2_zero)
    set r : ℝ := Real.sqrt ((k : ℝ) / σ2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr_sq : r ^ 2 = (k : ℝ) / σ2 := Real.sq_sqrt (by positivity)
    let F : ℝ → ℂ := fun θ =>
      Finset.prod Finset.univ (fun j : Fin n => (1 : ℂ) + δ j * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
    let G : ℝ → ℂ := fun θ => F θ * Complex.exp (-(((k : ℕ) : ℂ) * (θ : ℂ)) * Complex.I)
    have hG_eq : ∀ θ : ℝ, G θ = Finset.sum (Finset.range (n + 1)) (fun m =>
        (out_elemSymmC n δ m * (r : ℂ) ^ m) *
          Complex.exp (((((m : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I) * (θ : ℂ))) := by
      intro θ
      dsimp only [G, F]
      rw [out_prod_one_add_mul_C n δ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)), Finset.sum_mul]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      have hpow : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ m =
          (r : ℂ) ^ m * Complex.exp (((m : ℕ) : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [mul_pow, ← Complex.exp_nat_mul]
        congr 2
        ring
      rw [hpow]
      have hexp : Complex.exp (((m : ℕ) : ℂ) * (θ : ℂ) * Complex.I) *
          Complex.exp (-(((k : ℕ) : ℂ) * (θ : ℂ)) * Complex.I) =
          Complex.exp (((((m : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I) * (θ : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc out_elemSymmC n δ m * ((r : ℂ) ^ m * Complex.exp (((m : ℕ) : ℂ) * (θ : ℂ) * Complex.I)) *
            Complex.exp (-(((k : ℕ) : ℂ) * (θ : ℂ)) * Complex.I)
          = (out_elemSymmC n δ m * (r : ℂ) ^ m) *
              (Complex.exp (((m : ℕ) : ℂ) * (θ : ℂ) * Complex.I) *
                Complex.exp (-(((k : ℕ) : ℂ) * (θ : ℂ)) * Complex.I)) := by ring
        _ = _ := by rw [hexp]
    have hG_int : intervalIntegral G 0 (2 * Real.pi) volume =
        (2 * Real.pi : ℂ) * (r : ℂ) ^ k * out_elemSymmC n δ k := by
      have hfun : G = fun θ : ℝ => Finset.sum (Finset.range (n + 1)) (fun m =>
          (out_elemSymmC n δ m * (r : ℂ) ^ m) *
            Complex.exp (((((m : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I) * (θ : ℂ))) :=
        funext hG_eq
      rw [hfun, intervalIntegral.integral_finsetSum]
      · have hterm : ∀ m ∈ Finset.range (n + 1),
            intervalIntegral (fun θ : ℝ => (out_elemSymmC n δ m * (r : ℂ) ^ m) *
              Complex.exp (((((m : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I) * (θ : ℂ)))
              0 (2 * Real.pi) volume =
            if m = k then (2 * Real.pi : ℂ) * (r : ℂ) ^ k * out_elemSymmC n δ k else 0 := by
          intro m _
          rw [intervalIntegral.integral_const_mul, out_orth_two_pi ((m : ℤ) - (k : ℤ))]
          by_cases hmk : m = k
          · subst hmk
            simp [sub_self]
            ring
          · have hne : (m : ℤ) - (k : ℤ) ≠ 0 := by omega
            simp [hmk, hne]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)]
      · intro m _
        have hc : Continuous (fun θ : ℝ => (out_elemSymmC n δ m * (r : ℂ) ^ m) *
            Complex.exp (((((m : ℤ) - (k : ℤ) : ℤ) : ℂ) * Complex.I) * (θ : ℂ))) := by
          fun_prop
        exact hc.intervalIntegrable 0 (2 * Real.pi)
    have hG_pt : ∀ θ : ℝ, ‖G θ‖ ≤ Real.exp ((k : ℝ) / 2) := by
      intro θ
      let z : Fin n → ℂ := fun j => δ j * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      have hnorm_exp : ‖Complex.exp (-(((k : ℕ) : ℂ) * (θ : ℂ)) * Complex.I)‖ = 1 := by
        have harg : -(((k : ℕ) : ℂ) * (θ : ℂ)) * Complex.I =
            (((-(k : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
          push_cast
          ring
        rw [harg]
        exact Complex.norm_exp_ofReal_mul_I _
      have hGnorm : ‖G θ‖ = Finset.prod Finset.univ (fun j : Fin n => ‖(1 : ℂ) + z j‖) := by
        dsimp only [G, F]
        rw [norm_mul, hnorm_exp, mul_one, norm_prod]
      rw [hGnorm]
      have hle : Finset.prod Finset.univ (fun j : Fin n => ‖(1 : ℂ) + z j‖) ≤
          Finset.prod Finset.univ (fun j : Fin n => Real.exp ((z j).re + ‖z j‖ ^ 2 / 2)) := by
        gcongr with j
        exact out_norm_one_add_le_exp (z j)
      refine hle.trans_eq ?_
      rw [← Real.exp_sum]
      congr 1
      have hre_sum : Finset.sum Finset.univ (fun j : Fin n => (z j).re) = 0 := by
        have h1 : Finset.sum Finset.univ (fun j : Fin n => (z j).re) =
            (Finset.sum Finset.univ z).re := (Complex.re_sum _ _).symm
        have h2 : Finset.sum Finset.univ z =
            (Finset.sum Finset.univ δ) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
          dsimp only [z]
          rw [← Finset.sum_mul]
        rw [h1, h2, hsum, zero_mul, Complex.zero_re]
      have hsq_sum : Finset.sum Finset.univ (fun j : Fin n => ‖z j‖ ^ 2) = (k : ℝ) := by
        have h1 : ∀ j : Fin n, ‖z j‖ ^ 2 = ‖δ j‖ ^ 2 * r ^ 2 := by
          intro j
          dsimp only [z]
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
            Complex.norm_exp_ofReal_mul_I, mul_one, mul_pow]
        simp_rw [h1, ← Finset.sum_mul]
        change σ2 * r ^ 2 = (k : ℝ)
        rw [hr_sq]
        field_simp [hσ2_pos.ne']
      rw [Finset.sum_add_distrib, hre_sum, zero_add, ← Finset.sum_div, hsq_sum]
    have h2pi_nonneg : 0 ≤ 2 * Real.pi := by positivity
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hint_bound : ‖intervalIntegral G 0 (2 * Real.pi) volume‖ ≤
        (2 * Real.pi) * Real.exp ((k : ℝ) / 2) := by
      have h1 := intervalIntegral.norm_integral_le_integral_norm (f := G) (μ := volume) h2pi_nonneg
      have hG_int_norm : IntervalIntegrable (fun θ => ‖G θ‖) volume 0 (2 * Real.pi) := by
        have hc : Continuous G := by
          dsimp only [G, F]
          fun_prop
        exact hc.norm.intervalIntegrable 0 (2 * Real.pi)
      have hconst_int : IntervalIntegrable (fun _ : ℝ => Real.exp ((k : ℝ) / 2)) volume 0 (2 * Real.pi) :=
        continuous_const.intervalIntegrable 0 (2 * Real.pi)
      have h2 := intervalIntegral.integral_mono_on h2pi_nonneg hG_int_norm hconst_int
        (fun θ _ => hG_pt θ)
      simpa using h1.trans h2
    have hnorm_lhs : ‖intervalIntegral G 0 (2 * Real.pi) volume‖ =
        (2 * Real.pi) * r ^ k * ‖out_elemSymmC n δ k‖ := by
      rw [hG_int, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg Real.pi_nonneg,
        Real.norm_of_nonneg hr_pos.le]
    rw [hnorm_lhs] at hint_bound
    have hrk_pos : 0 < r ^ k := pow_pos hr_pos k
    have hdiv : ‖out_elemSymmC n δ k‖ ≤ Real.exp ((k : ℝ) / 2) / r ^ k := by
      have h1 : (2 * Real.pi * r ^ k) * ‖out_elemSymmC n δ k‖ ≤
          (2 * Real.pi * r ^ k) * (Real.exp ((k : ℝ) / 2) / r ^ k) := by
        have hcancel : (2 * Real.pi * r ^ k) * (Real.exp ((k : ℝ) / 2) / r ^ k) =
            2 * Real.pi * Real.exp ((k : ℝ) / 2) := by
          field_simp [hrk_pos.ne']
        linarith
      exact le_of_mul_le_mul_left h1 (by positivity)
    refine hdiv.trans_eq ?_
    have hexp_eq : Real.exp ((k : ℝ) / 2) = (Real.exp 1) ^ ((k : ℝ) / 2) := by
      rw [← Real.exp_one_rpow]
    have hrk_eq : r ^ k = ((k : ℝ) / σ2) ^ ((k : ℝ) / 2) := by
      calc r ^ k = r ^ (k : ℝ) := (Real.rpow_natCast r k).symm
        _ = r ^ ((2 : ℝ) * ((k : ℝ) / 2)) := by congr 1; ring
        _ = (r ^ (2 : ℝ)) ^ ((k : ℝ) / 2) := Real.rpow_mul hr_pos.le 2 ((k : ℝ) / 2)
        _ = (r ^ 2) ^ ((k : ℝ) / 2) := by rw [Real.rpow_two]
        _ = ((k : ℝ) / σ2) ^ ((k : ℝ) / 2) := by rw [hr_sq]
    rw [hexp_eq, hrk_eq, ← Real.div_rpow (Real.exp_pos 1).le (by positivity)]
    congr 1
    field_simp [hσ2_pos.ne']

theorem out_elemSymmC_zero (n : ℕ) (δ : Fin n → ℂ) : out_elemSymmC n δ 0 = 1 := by
  simp [out_elemSymmC, Finset.powersetCard_zero]

theorem out_elemSymmC_one (n : ℕ) (δ : Fin n → ℂ) :
    out_elemSymmC n δ 1 = Finset.sum Finset.univ δ := by
  simp [out_elemSymmC, Finset.powersetCard_one]

theorem out_sum_sq_eq_sq_sum_add_two_elemSymmC {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℂ) :
    (Finset.sum s f) ^ 2 =
      Finset.sum s (fun i => (f i) ^ 2) +
        2 * Finset.sum (s.powersetCard 2) (fun S => Finset.prod S f) := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : Finset.powersetCard 2 (∅ : Finset ι) = ∅ := Finset.powersetCard_eq_empty.mpr (by simp)
    simp [h0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    rw [Finset.powersetCard_succ_insert ha 1]
    have hdisj : Disjoint (s.powersetCard 2) ((s.powersetCard 1).image (insert a)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rw [Finset.mem_powersetCard] at hS1
      rw [Finset.mem_image] at hS2
      rcases hS2 with ⟨T, hT, rfl⟩
      rw [Finset.mem_powersetCard] at hT
      exact ha (hS1.1 (Finset.mem_insert_self a T))
    rw [Finset.sum_union hdisj]
    have himg : Finset.sum ((s.powersetCard 1).image (insert a)) (fun S => Finset.prod S f) =
        f a * Finset.sum s f := by
      rw [Finset.sum_image]
      · have hterm : ∀ T ∈ s.powersetCard 1, Finset.prod (insert a T) f = f a * Finset.prod T f := by
          intro T hT
          have haT : a ∉ T := fun h => ha ((Finset.mem_powersetCard.mp hT).1 h)
          exact Finset.prod_insert haT
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.powersetCard_one,
          Finset.sum_map]
        simp
      · intro T₁ hT₁ T₂ hT₂ heq
        have ha1 : a ∉ T₁ := fun h => ha ((Finset.mem_powersetCard.mp hT₁).1 h)
        have ha2 : a ∉ T₂ := fun h => ha ((Finset.mem_powersetCard.mp hT₂).1 h)
        ext x
        by_cases hx : x = a
        · subst hx; simp [ha1, ha2]
        · have hx1 : x ∈ insert a T₁ ↔ x ∈ T₁ := by simp [hx]
          have hx2 : x ∈ insert a T₂ ↔ x ∈ T₂ := by simp [hx]
          rw [← hx1, ← hx2, heq]
    rw [himg, add_sq, ih]
    ring

theorem out_elemSymmC_two_of_sum_zero (n : ℕ) (δ : Fin n → ℂ)
    (hsum : Finset.sum Finset.univ δ = 0) :
    2 * out_elemSymmC n δ 2 = -Finset.sum Finset.univ (fun j => (δ j) ^ 2) := by
  have h := out_sum_sq_eq_sq_sum_add_two_elemSymmC Finset.univ δ
  rw [hsum, zero_pow two_ne_zero] at h
  change 0 = Finset.sum Finset.univ (fun j => (δ j) ^ 2) + 2 * out_elemSymmC n δ 2 at h
  linear_combination -h

theorem out_prod_one_sub_centered (n : ℕ) (u : ℂ) (δ : Fin n → ℂ) (t : ℂ) :
    Finset.prod Finset.univ (fun j : Fin n => (1 : ℂ) - t * (u + δ j)) =
      Finset.sum (Finset.range (n + 1)) (fun k =>
        ((-1 : ℂ) ^ k * out_elemSymmC n δ k) * (t ^ k * (1 - t * u) ^ (n - k))) := by
  have hrew : Finset.prod Finset.univ (fun j : Fin n => (1 : ℂ) - t * (u + δ j)) =
      Finset.prod Finset.univ (fun j : Fin n => (-t * δ j) + (1 - t * u)) := by
    refine Finset.prod_congr rfl (fun j _ => by ring)
  rw [hrew, Finset.prod_add, Finset.powerset_card_disjiUnion]
  erw [Finset.sum_disjiUnion]
  rw [Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  unfold out_elemSymmC
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
  have hsdiff : (Finset.univ \ S).card = n - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hcard]
  rw [Finset.prod_const, hsdiff]
  have hprodS : Finset.prod S (fun j => -t * δ j) = (-1 : ℂ) ^ k * t ^ k * Finset.prod S (fun j => δ j) := by
    have h1 : Finset.prod S (fun j => -t * δ j) =
        Finset.prod S (fun _ => (-1 : ℂ) * t) * Finset.prod S (fun j => δ j) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun j _ => by ring)
    rw [h1, Finset.prod_const, hcard, mul_pow]
  rw [hprodS]
  ring

theorem out_polynomialPrimitive (D : Polynomial ℂ) :
    ∃ F : Polynomial ℂ, F.derivative = D ∧ F.eval 0 = 0 := by
  classical
  let F : Polynomial ℂ := ∑ m ∈ Finset.range (D.natDegree + 1),
    C (D.coeff m / ((m + 1 : ℕ) : ℂ)) * X ^ (m + 1)
  refine ⟨F, ?_, by simp [F, Polynomial.eval_finsetSum]⟩
  conv_rhs => rw [Polynomial.as_sum_range' D (D.natDegree + 1) (Nat.lt_succ_self _)]
  unfold F
  rw [Polynomial.derivative_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [Polynomial.derivative_C_mul_X_pow, ← Polynomial.C_mul_X_pow_eq_monomial]
  have hm : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  congr 1
  congr 1
  field_simp


theorem out_coeffSquare (n k : ℕ) (a : Fin n → ℂ) (hk : 2 ≤ k) (hkn : k ≤ n)
    (ha : ∑ j, a j = 0) :
    let V := ∑ j, ‖a j‖ ^ 2
    (‖out_elemSymmC n a k‖ / (n.choose k : ℝ)) ^ 2 * (k : ℝ) ^ k *
      (n.choose k : ℝ) ^ 2 ≤ (3 * V) ^ k := by
  dsimp only
  let V := ∑ j, ‖a j‖ ^ 2
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hkR : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hc : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have h := out_centeredCoefficientBound n k a hk hkn ha
  change ‖out_elemSymmC n a k‖ ≤ (Real.exp 1 * V / (k : ℝ)) ^ ((k : ℝ) / 2) at h
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  have hb : 0 ≤ Real.exp 1 * V / (k : ℝ) := by positivity
  have he : ((Real.exp 1 * V / (k : ℝ)) ^ ((k : ℝ) / 2)) ^ (2 : ℕ) =
      (Real.exp 1 * V / (k : ℝ)) ^ k := by
    rw [← Real.rpow_natCast ((Real.exp 1 * V / (k : ℝ)) ^ ((k : ℝ) / 2)) 2,
      ← Real.rpow_mul hb]
    norm_num
  rw [he] at hh
  calc
    _ = ‖out_elemSymmC n a k‖ ^ 2 * (k : ℝ) ^ k := by field_simp [hc.ne']
    _ ≤ (Real.exp 1 * V / (k : ℝ)) ^ k * (k : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right hh (by positivity)
    _ = (Real.exp 1 * V) ^ k := by rw [← mul_pow, div_mul_cancel₀ _ hkR.ne']
    _ ≤ (3 * V) ^ k := pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le hV) _

theorem out_primitiveSegment (F : Polynomial ℂ) (x y : ℂ) :
    F.eval y - F.eval x = ∫ t : ℝ in 0..1,
      (y - x) * F.derivative.eval (x + (t : ℂ) * (y - x)) := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => F.eval (x + (t : ℂ) * (y - x)))
      ((y - x) * F.derivative.eval (x + (t : ℂ) * (y - x))) t := by
    have h₁ : HasDerivAt (fun t : ℝ => x + (t : ℂ) * (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.mul_const (y - x)).const_add x
    have hc := (Polynomial.hasDerivAt F (x + (t : ℂ) * (y - x))).comp t h₁
    rw [mul_comm] at hc
    exact hc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)]
  · simp
  · apply Continuous.intervalIntegrable
    fun_prop

noncomputable def out_productPoly {n : ℕ} (a : Fin n → ℂ) : Polynomial ℂ :=
  ∏ j, (1 - Polynomial.X * Polynomial.C (1 + a j))

theorem out_eval_productPoly {n : ℕ} (a : Fin n → ℂ) (x : ℂ) :
    (out_productPoly a).eval x = ∏ j, (1 - x * (1 + a j)) := by
  simp [out_productPoly, Polynomial.eval_prod]

theorem out_integrateProduct {n : ℕ} (a : Fin n → ℂ) (u : ℂ)
    (F : Polynomial ℂ) (hF : F.derivative = out_productPoly a) (hF0 : F.eval 0 = 0) :
    F.eval u = u * ∫ t : ℝ in 0..1, ∏ j, (1 - (t : ℂ) * (u * (1 + a j))) := by
  simpa only [hF, hF0, sub_zero, zero_add, out_eval_productPoly, ← mul_assoc,
    intervalIntegral.integral_const_mul] using out_primitiveSegment F 0 u

theorem out_geomTail (n : ℕ) (hn : 40 ≤ n) :
    ∑ k ∈ Finset.Icc (n / 2 + 1) n, (16 / 25 : ℝ) ^ (k - 2) ≤
      (16 / 25 : ℝ) ^ (n / 2 - 1) / (1 - 16 / 25) := by
  let p : ℝ := 16 / 25
  have hp : 0 < 1 - p := by norm_num [p]
  have hset : Finset.Icc (n / 2 + 1) n = Finset.Ico (n / 2 + 1) (n + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hset, Finset.sum_Ico_eq_sum_range]
  have he : ∀ i : ℕ, n / 2 + 1 + i - 2 = i + (n / 2 - 1) := by omega
  simp_rw [he, pow_add]
  rw [← Finset.sum_mul]
  change (∑ i ∈ Finset.range _, p ^ i) * p ^ (n / 2 - 1) ≤ p ^ (n / 2 - 1) / (1 - p)
  apply (le_div_iff₀ hp).mpr
  rw [mul_right_comm, geom_sum_mul_neg]
  have hpow : 0 ≤ p ^ (n + 1 - (n / 2 + 1)) := by positivity
  have hb : 1 - p ^ (n + 1 - (n / 2 + 1)) ≤ 1 := by linarith
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hb (pow_nonneg (by positivity) _)

theorem out_inverseEndpoint {R : ℝ} {z : ℂ} (hR : 0 < R) (hRe : R ≤ z.re)
    (hz : ‖z‖ ≤ 1) :
    let u := (R : ℂ) / z
    ‖u‖ = R / ‖z‖ ∧ ‖u‖ ≤ 1 ∧ ‖1 - u‖ ^ 2 ≤ 1 - R ^ 2 := by
  intro u
  have hρ : R ≤ ‖z‖ := hRe.trans (Complex.re_le_norm _)
  have hρ0 : 0 < ‖z‖ := hR.trans_le hρ
  have hz0 : z ≠ 0 := norm_pos_iff.mp hρ0
  have hu : ‖u‖ = R / ‖z‖ := by
    dsimp only [u]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  refine ⟨hu, hu.trans_le ((div_le_one hρ0).mpr hρ), ?_⟩
  have he : 1 - u = (z - (R : ℂ)) / z := by
    dsimp only [u]
    field_simp
  have hsq : ‖z - (R : ℂ)‖ ^ 2 = ‖z‖ ^ 2 - 2 * R * z.re + R ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero]
    ring
  have hm : 0 ≤ R * (z.re - R) := mul_nonneg hR.le (sub_nonneg.mpr hRe)
  have hρ2 : ‖z‖ ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ 1 + ‖z‖ by positivity)]
  have hh : ‖z‖ ^ 2 - 2 * R * z.re + R ^ 2 ≤ (1 - R ^ 2) * ‖z‖ ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg R) (sub_nonneg.mpr hρ2)]
  rw [he, norm_div, div_pow, hsq]
  exact (div_le_iff₀ (by positivity)).mpr hh
theorem out_betaC (n k : ℕ) (hkn : k ≤ n) :
    ((n + 1 : ℕ) : ℂ) * ∫ t : ℝ in 0..1,
      (t : ℂ) ^ k * (1 - (t : ℂ)) ^ (n - k) = 1 / (n.choose k : ℂ) := by
  have hf : (fun t : ℝ => (t : ℂ) ^ k * (1 - (t : ℂ)) ^ (n - k)) =
      fun t : ℝ => ((t ^ k * (1 - t) ^ (n - k) : ℝ) : ℂ) := by
    funext t
    push_cast
    rfl
  rw [hf, intervalIntegral.integral_ofReal]
  have h : ((n + 1 : ℕ) : ℂ) * ((∫ t : ℝ in (0 : ℝ)..1, t ^ k * (1 - t) ^ (n - k) : ℝ) : ℂ) =
      ((1 / (n.choose k : ℝ) : ℝ) : ℂ) := by
    exact_mod_cast HighCentroidPhase.beta n k hkn
  rw [h]
  push_cast
  rfl

theorem out_L (m : ℕ) (a : Fin m → ℂ) :
    ((m + 1 : ℕ) : ℂ) * (∫ t : ℝ in 0..1, ∏ j, (1 - (t : ℂ) * (1 + a j))) =
      ∑ k ∈ range (m + 1), (-1 : ℂ) ^ k * out_elemSymmC m a k / (m.choose k : ℂ) ∧
    ((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) *
        (∫ t : ℝ in 0..1, (t : ℂ) * ∏ j, (1 - (t : ℂ) * (1 + a j))) =
      ∑ k ∈ range (m + 1),
        (-1 : ℂ) ^ k * out_elemSymmC m a k * ((k + 1 : ℕ) : ℂ) / (m.choose k : ℂ) := by
  have hP : ∀ t : ℝ, ∏ j, (1 - (t : ℂ) * (1 + a j)) =
      ∑ k ∈ range (m + 1), ((-1 : ℂ) ^ k * out_elemSymmC m a k) *
        ((t : ℂ) ^ k * (1 - (t : ℂ)) ^ (m - k)) := by
    intro t
    simpa using out_prod_one_sub_centered m 1 a (t : ℂ)
  constructor
  · simp_rw [hP]
    rw [intervalIntegral.integral_finsetSum (fun k _ => by
      apply Continuous.intervalIntegrable; fun_prop), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [intervalIntegral.integral_const_mul, mul_left_comm, out_betaC m k hkm]
    ring
  · have hP2 : ∀ t : ℝ, (t : ℂ) * ∏ j, (1 - (t : ℂ) * (1 + a j)) =
        ∑ k ∈ range (m + 1), ((-1 : ℂ) ^ k * out_elemSymmC m a k) *
          ((t : ℂ) ^ (k + 1) * (1 - (t : ℂ)) ^ ((m + 1) - (k + 1))) := by
      intro t
      rw [hP, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Nat.add_sub_add_right, pow_succ]
      ring
    simp_rw [hP2]
    rw [intervalIntegral.integral_finsetSum (fun k _ => by
      apply Continuous.intervalIntegrable; fun_prop), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [intervalIntegral.integral_const_mul]
    have hb := out_betaC (m + 1) (k + 1) (by omega)
    have hch : ((m + 1 : ℕ) : ℂ) * (m.choose k : ℂ) =
        ((m + 1).choose (k + 1) : ℂ) * ((k + 1 : ℕ) : ℂ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq m k
    have hc0 : (m.choose k : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkm).ne'
    have hc1 : ((m + 1).choose (k + 1) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega : k + 1 ≤ m + 1)).ne'
    have e2 : ((m + 1 + 1 : ℕ) : ℂ) = ((m + 2 : ℕ) : ℂ) := rfl
    rw [e2] at hb
    calc ((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * (((-1 : ℂ) ^ k * out_elemSymmC m a k) *
          ∫ t : ℝ in 0..1, (t : ℂ) ^ (k + 1) * (1 - (t : ℂ)) ^ ((m + 1) - (k + 1)))
        = ((-1 : ℂ) ^ k * out_elemSymmC m a k) * ((m + 1 : ℕ) : ℂ) * (((m + 2 : ℕ) : ℂ) *
          ∫ t : ℝ in 0..1, (t : ℂ) ^ (k + 1) * (1 - (t : ℂ)) ^ ((m + 1) - (k + 1))) := by ring
      _ = ((-1 : ℂ) ^ k * out_elemSymmC m a k) * ((m + 1 : ℕ) : ℂ) *
          (1 / ((m + 1).choose (k + 1) : ℂ)) := by rw [hb]
      _ = _ := by
        have h1 : (1 / ((m + 1).choose (k + 1) : ℂ)) =
            ((k + 1 : ℕ) : ℂ) / (((m + 1 : ℕ) : ℂ) * (m.choose k : ℂ)) := by
          rw [hch]; field_simp
        have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero m)
        rw [h1]; field_simp

theorem out_L2 (m : ℕ) (hm : 6 ≤ m) (a : Fin m → ℂ) (ha : ∑ j, a j = 0) :
    ((m + 1 : ℕ) : ℂ) * (∫ t : ℝ in 0..1, ∏ j, (1 - (t : ℂ) * (1 + a j))) =
      1 - (∑ j, a j ^ 2) / ((m : ℂ) * ((m : ℂ) - 1)) +
        ∑ k ∈ Icc 3 m, (-1 : ℂ) ^ k * out_elemSymmC m a k / (m.choose k : ℂ) ∧
    ((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) *
        (∫ t : ℝ in 0..1, (t : ℂ) * ∏ j, (1 - (t : ℂ) * (1 + a j))) =
      1 - 3 * ((∑ j, a j ^ 2) / ((m : ℂ) * ((m : ℂ) - 1))) +
        ∑ k ∈ Icc 3 m,
          (-1 : ℂ) ^ k * out_elemSymmC m a k * ((k + 1 : ℕ) : ℂ) / (m.choose k : ℂ) := by
  obtain ⟨h1, h2⟩ := out_L m a
  have hsplit : range (m + 1) = insert 0 (insert 1 (insert 2 (Icc 3 m))) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have e0 := out_elemSymmC_zero m a
  have e1 : out_elemSymmC m a 1 = 0 := by rw [out_elemSymmC_one]; exact ha
  have e2 := out_elemSymmC_two_of_sum_zero m a ha
  have hc2 := out_chooseTwo m hm
  have hc2' : ((m.choose 2 : ℕ) : ℂ) * 2 = (m : ℂ) * ((m : ℂ) - 1) := by exact_mod_cast hc2
  have hD : (m : ℂ) * ((m : ℂ) - 1) ≠ 0 := by
    have : (6 : ℝ) ≤ m := by exact_mod_cast hm
    have h' : (m : ℝ) * ((m : ℝ) - 1) ≠ 0 := by nlinarith
    exact_mod_cast h'
  have hc20 : ((m.choose 2 : ℕ) : ℂ) ≠ 0 := by
    intro h; rw [h, zero_mul] at hc2'; exact hD hc2'.symm
  have hE2 : out_elemSymmC m a 2 / (m.choose 2 : ℂ) =
      -((∑ j, a j ^ 2) / ((m : ℂ) * ((m : ℂ) - 1))) := by
    rw [← hc2']
    field_simp
    linear_combination e2
  rw [hsplit] at h1 h2
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at h1 h2
  constructor
  · rw [h1, e0, e1]
    have : (-1 : ℂ) ^ 2 * out_elemSymmC m a 2 / (m.choose 2 : ℂ) =
        out_elemSymmC m a 2 / (m.choose 2 : ℂ) := by ring
    rw [this, hE2]
    simp
    ring
  · rw [h2, e0, e1]
    have : (-1 : ℂ) ^ 2 * out_elemSymmC m a 2 * ((2 + 1 : ℕ) : ℂ) / (m.choose 2 : ℂ) =
        3 * (out_elemSymmC m a 2 / (m.choose 2 : ℂ)) := by push_cast; ring
    rw [this, hE2]
    simp
    ring

def out_den (n k : ℕ) : ℝ := (k : ℝ) ^ k * (n.choose k : ℝ) ^ 2

theorem out_den_pos {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) : 0 < out_den n k := by
  have ha : (0 : ℝ) < k := by exact_mod_cast hk
  have hb : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  unfold out_den
  positivity

theorem out_den_step {n k : ℕ} {V : ℝ} (hV : V ≤ (n : ℝ) / 9)
    (hk : 3 ≤ k) (hkn : k + 1 ≤ n / 2) :
    (3 * V) * out_den n k ≤ (1 / 3 : ℝ) * out_den n (k + 1) := by
  have hkk : k ≤ n := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hkp1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hsplit : k - 1 + 1 = k := by omega
  have hpow : (k : ℝ) ^ k = (k : ℝ) ^ (k - 1) * (k : ℝ) := by
    calc
      (k : ℝ) ^ k = (k : ℝ) ^ (k - 1 + 1) :=
        congrArg (fun m : ℕ => (k : ℝ) ^ m) hsplit.symm
      _ = _ := pow_succ _ _
  have hBernoulli : 2 * (k : ℝ) ^ k ≤ ((k : ℝ) + 1) ^ k := by
    calc
      2 * (k : ℝ) ^ k = (k : ℝ) ^ k + (k : ℝ) * (k : ℝ) ^ (k - 1) * 1 := by
        rw [hpow]
        ring
      _ ≤ ((k : ℝ) + 1) ^ k :=
        pow_add_mul_le_add_pow hkpos.le (by positivity) k
  have hch : (n.choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
      (n.choose k : ℝ) * ((n : ℝ) - (k : ℝ)) := by
    have h := congrArg (fun j : ℕ => (j : ℝ)) (Nat.choose_succ_right_eq n k)
    push_cast [Nat.cast_sub hkk] at h
    exact h
  have hD : out_den n (k + 1) * ((k : ℝ) + 1) =
      ((k : ℝ) + 1) ^ k * ((n.choose k : ℝ) * ((n : ℝ) - (k : ℝ))) ^ 2 := by
    unfold out_den
    rw [Nat.cast_add, Nat.cast_one, pow_succ, ← hch]
    ring
  have hn2 : (n : ℝ) ≤ 2 * ((n : ℝ) - (k : ℝ)) := by
    have h : 2 * k ≤ n := by omega
    have h' : (2 : ℝ) * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
    linarith
  have hkn2 : (k : ℝ) + 1 ≤ (n : ℝ) - (k : ℝ) := by
    have h : 2 * k + 1 ≤ n := by omega
    have h' : (2 : ℝ) * (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h
    linarith
  have hnk_nonneg : 0 ≤ (n : ℝ) - (k : ℝ) := by linarith
  have hVstep : (3 * V) * ((k : ℝ) + 1) ≤ (2 / 3 : ℝ) * ((n : ℝ) - (k : ℝ)) ^ 2 := by
    calc
      (3 * V) * ((k : ℝ) + 1) ≤ (3 * ((n : ℝ) / 9)) * ((k : ℝ) + 1) := by gcongr
      _ ≤ (3 * (2 * ((n : ℝ) - (k : ℝ)) / 9)) * ((n : ℝ) - (k : ℝ)) := by gcongr
      _ = _ := by ring
  apply (mul_le_mul_iff_of_pos_right hkp1).mp
  rw [mul_assoc (1 / 3 : ℝ), hD]
  calc
    _ = ((3 * V) * ((k : ℝ) + 1)) * out_den n k := by ring
    _ ≤ ((2 / 3 : ℝ) * ((n : ℝ) - (k : ℝ)) ^ 2) * out_den n k :=
      mul_le_mul_of_nonneg_right hVstep (out_den_pos (by omega) hkk).le
    _ = (1 / 3 : ℝ) * (2 * (k : ℝ) ^ k) *
        ((n.choose k : ℝ) * ((n : ℝ) - (k : ℝ))) ^ 2 := by unfold out_den; ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hBernoulli (sq_nonneg _)) (by norm_num)

theorem out_pw (q : ℕ) (hq : 100 ≤ q) :
    ((q : ℝ) + 4) ^ 4 * (16 / 25 : ℝ) ^ q ≤ 1 / 10 ^ 9 := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
    have hq' : (100 : ℝ) ≤ q := by exact_mod_cast hq
    have hx : ((q : ℝ) + 1 + 4) ^ 4 ≤ (5 / 4) * ((q : ℝ) + 4) ^ 4 := by
      have h0 : (0 : ℝ) ≤ (q : ℝ) + 4 := by linarith
      nlinarith [pow_nonneg h0 2, pow_nonneg h0 3, mul_nonneg h0 (pow_nonneg h0 3),
        mul_nonneg (sub_nonneg.mpr hq') (pow_nonneg h0 3)]
    rw [Nat.cast_succ, pow_succ]
    calc
      ((q : ℝ) + 1 + 4) ^ 4 * ((16 / 25 : ℝ) ^ q * (16 / 25)) ≤
          ((5 / 4) * ((q : ℝ) + 4) ^ 4) * ((16 / 25 : ℝ) ^ q * (16 / 25)) :=
        mul_le_mul_of_nonneg_right hx (by positivity)
      _ = (4 / 5) * (((q : ℝ) + 4) ^ 4 * (16 / 25 : ℝ) ^ q) := by ring
      _ ≤ (4 / 5) * (1 / 10 ^ 9) := by gcongr
      _ ≤ _ := by norm_num

theorem out_poly (m : ℕ) (hm : 239 ≤ m) :
    (50 / 9) * (2 * (m : ℝ) + 1) * ((m : ℝ) - 1) * (16 / 25 : ℝ) ^ (m / 2 - 1) ≤ 1 / 10 ^ 9 := by
  have hq := out_pw (m / 2 - 1) (by omega)
  have hpoly : (50 / 9) * (2 * (m : ℝ) + 1) * ((m : ℝ) - 1) ≤ (((m / 2 - 1 : ℕ) : ℝ) + 4) ^ 4 := by
    have hmq : (m : ℝ) ≤ 2 * ((m / 2 - 1 : ℕ) : ℝ) + 3 := by
      have : m ≤ 2 * (m / 2 - 1) + 3 := by omega
      exact_mod_cast this
    have hq1 : (100 : ℝ) ≤ ((m / 2 - 1 : ℕ) : ℝ) := by
      have : 100 ≤ m / 2 - 1 := by omega
      exact_mod_cast this
    have hmR : (239 : ℝ) ≤ m := by exact_mod_cast hm
    generalize ((m / 2 - 1 : ℕ) : ℝ) = q at hmq hq1 ⊢
    have h1 : (2 * (m : ℝ) + 1) * ((m : ℝ) - 1) ≤ (4 * q + 7) * (2 * q + 2) := by
      nlinarith
    have h2 : (4 * q + 7) * (2 * q + 2) ≤ 8 * (q + 4) ^ 2 := by nlinarith
    have h3 : 100 * (q + 4) ^ 2 ≤ (q + 4) ^ 4 := by
      have : (100 : ℝ) ≤ (q + 4) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (q + 4)]
    nlinarith
  have hp0 : (0 : ℝ) ≤ (16 / 25 : ℝ) ^ (m / 2 - 1) := by positivity
  exact (mul_le_mul_of_nonneg_right hpoly hp0).trans hq

theorem out_high (m : ℕ) (hm : 239 ≤ m) (V : ℝ) (hV0 : 0 ≤ V) (c : ℕ → ℝ) (hc0 : ∀ k, 0 ≤ c k)
    (hhi : ∀ k, m / 2 < k → k ≤ m → c k ≤ 2 * V / (m : ℝ) * (16 / 25 : ℝ) ^ (k - 2)) :
    ∑ k ∈ Icc (m / 2 + 1) m, (2 * (k : ℝ) + 1) * c k ≤
      V / (1000 * ((m : ℝ) * ((m : ℝ) - 1))) := by
  have hmR : (239 : ℝ) ≤ m := by exact_mod_cast hm
  have hnp : (0 : ℝ) < m := by linarith
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hkey := out_poly m hm
  calc
    _ ≤ ∑ k ∈ Icc (m / 2 + 1) m, (2 * (m : ℝ) + 1) * (2 * V / (m : ℝ) * (16 / 25 : ℝ) ^ (k - 2)) := by
      apply Finset.sum_le_sum
      intro k hk
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      have hkm : (k : ℝ) ≤ m := by exact_mod_cast hk2
      apply mul_le_mul (by linarith) (hhi k (by omega) hk2) (hc0 k) (by linarith)
    _ = (2 * (m : ℝ) + 1) * (2 * V / (m : ℝ)) *
        ∑ k ∈ Icc (m / 2 + 1) m, (16 / 25 : ℝ) ^ (k - 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    _ ≤ (2 * (m : ℝ) + 1) * (2 * V / (m : ℝ)) * ((16 / 25 : ℝ) ^ (m / 2 - 1) / (1 - 16 / 25)) :=
      mul_le_mul_of_nonneg_left (out_geomTail m (by omega)) (by positivity)
    _ = (V / (m : ℝ)) * ((50 / 9) * (2 * (m : ℝ) + 1) * (16 / 25 : ℝ) ^ (m / 2 - 1)) := by
      field_simp; ring
    _ ≤ (V / (m : ℝ)) * (1 / (1000 * ((m : ℝ) - 1))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [le_div_iff₀ (by positivity)]
      nlinarith [hkey]
    _ = _ := by field_simp

theorem out_tail (m : ℕ) (hm : 239 ≤ m) (V : ℝ) (hV0 : 0 ≤ V) (hV1 : V ≤ (m : ℝ) / 9)
    (hV2 : 3600 * V ≤ ((m : ℝ) - 2) ^ 2) (c : ℕ → ℝ) (hc0 : ∀ k, 0 ≤ c k)
    (hsq : ∀ k, 3 ≤ k → k ≤ m → c k ^ 2 * (k : ℝ) ^ k * (m.choose k : ℝ) ^ 2 ≤ (3 * V) ^ k)
    (hhi : ∀ k, m / 2 < k → k ≤ m → c k ≤ 2 * V / (m : ℝ) * (16 / 25 : ℝ) ^ (k - 2)) :
    ∑ k ∈ Icc 3 m, (2 * (k : ℝ) + 1) * c k ≤ (21 / 25) * V / ((m : ℝ) * ((m : ℝ) - 1)) := by
  have hmR : (239 : ℝ) ≤ m := by exact_mod_cast hm
  set D : ℝ := (m : ℝ) * ((m : ℝ) - 1) with hDdef
  have hD : 0 < D := by rw [hDdef]; nlinarith
  set B : ℝ := V / (10 * D) with hB
  have hB0 : 0 ≤ B := by positivity
  let g : ℕ → ℝ := fun k => (3 * V) ^ k / out_den m k
  have hcg : ∀ k, 3 ≤ k → k ≤ m → c k ^ 2 ≤ g k := by
    intro k hk hkm
    rw [le_div_iff₀ (out_den_pos (by omega) hkm), out_den, ← mul_assoc]
    exact hsq k hk hkm
  have hch3 := out_chooseThree m (by omega)
  have hC3 : (0 : ℝ) < (m.choose 3 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 3 ≤ m)
  have hm2 : (0 : ℝ) < (m : ℝ) - 2 := by linarith
  have hg3 : g 3 ≤ B ^ 2 := by
    change (3 * V) ^ 3 / out_den m 3 ≤ B ^ 2
    rw [div_le_iff₀ (out_den_pos (by omega) (by omega)), out_den, hB]
    have hC3' : (m.choose 3 : ℝ) = D * ((m : ℝ) - 2) / 6 := by rw [hDdef]; linarith
    rw [hC3']
    have hV3 : V ^ 3 * 3600 ≤ V ^ 2 * ((m : ℝ) - 2) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hV2 (sq_nonneg V)
      nlinarith
    field_simp
    push_cast
    nlinarith [hV3, sq_nonneg D, mul_nonneg (sq_nonneg D) (sq_nonneg V)]
  have hC4 : (m.choose 4 : ℝ) * 4 = (m.choose 3 : ℝ) * ((m : ℝ) - 3) := by
    have h := congrArg (fun j : ℕ => (j : ℝ)) (Nat.choose_succ_right_eq m 3)
    push_cast [Nat.cast_sub (show 3 ≤ m by omega)] at h
    linarith
  have hg4 : g 4 ≤ g 3 / 576 := by
    change (3 * V) ^ 4 / out_den m 4 ≤ (3 * V) ^ 3 / out_den m 3 / 576
    rw [div_div, div_le_div_iff₀ (out_den_pos (by omega) (by omega))
      (by have := out_den_pos (n := m) (k := 3) (by omega) (by omega); positivity)]
    unfold out_den
    have hm3 : (0 : ℝ) < (m : ℝ) - 3 := by linarith
    have hVb : 2916 * V ≤ ((m : ℝ) - 3) ^ 2 := by nlinarith
    have hC4' : (m.choose 4 : ℝ) = (m.choose 3 : ℝ) * ((m : ℝ) - 3) / 4 := by linarith
    rw [hC4']
    push_cast
    have hV3 : 0 ≤ V ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hVb (mul_nonneg hV3 (sq_nonneg (m.choose 3 : ℝ))),
      sq_nonneg (m.choose 3 : ℝ)]
  have hgstep : ∀ k, 4 ≤ k → k + 1 ≤ m / 2 → g (k + 1) ≤ g k / 3 := by
    intro k hk hkn
    change (3 * V) ^ (k + 1) / out_den m (k + 1) ≤ (3 * V) ^ k / out_den m k / 3
    have h1 := out_den_pos (n := m) (k := k) (by omega) (by omega)
    have h2 := out_den_pos (n := m) (k := k + 1) (by omega) (by omega)
    rw [div_div, div_le_div_iff₀ h2 (by positivity), pow_succ]
    have hs := out_den_step (n := m) (k := k) hV1 (by omega) hkn
    have hp : 0 ≤ (3 * V) ^ k := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hs hp]
  have henv : ∀ j : ℕ, j + 4 ≤ m / 2 →
      (2 * ((j + 4 : ℕ) : ℝ) + 1) ^ 2 * g (j + 4) ≤ ((3 / 8) * B * (5 / 7 : ℝ) ^ j) ^ 2 := by
    intro j
    induction j with
    | zero =>
      intro _
      have : (2 * ((0 + 4 : ℕ) : ℝ) + 1) ^ 2 = 81 := by norm_num
      rw [this]
      simp only [pow_zero, mul_one]
      nlinarith [hg4, hg3]
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      have hs := hgstep (j + 4) (by omega) (by omega)
      have e1 : j + 1 + 4 = j + 4 + 1 := by omega
      rw [e1]
      have hw : (2 * ((j + 4 + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
          (121 / 81) * (2 * ((j + 4 : ℕ) : ℝ) + 1) ^ 2 := by
        push_cast
        have : (0 : ℝ) ≤ j := by positivity
        nlinarith
      have hg0 : 0 ≤ g (j + 4 + 1) := by
        change 0 ≤ (3 * V) ^ (j + 4 + 1) / out_den m (j + 4 + 1)
        have := out_den_pos (n := m) (k := j + 4 + 1) (by omega) (by omega)
        positivity
      have hg0' : 0 ≤ g (j + 4) := by
        change 0 ≤ (3 * V) ^ (j + 4) / out_den m (j + 4)
        have := out_den_pos (n := m) (k := j + 4) (by omega) (by omega)
        positivity
      calc
        (2 * ((j + 4 + 1 : ℕ) : ℝ) + 1) ^ 2 * g (j + 4 + 1) ≤
            ((121 / 81) * (2 * ((j + 4 : ℕ) : ℝ) + 1) ^ 2) * (g (j + 4) / 3) :=
          mul_le_mul hw hs hg0 (by positivity)
        _ = (121 / 243) * ((2 * ((j + 4 : ℕ) : ℝ) + 1) ^ 2 * g (j + 4)) := by ring
        _ ≤ (25 / 49) * ((3 / 8) * B * (5 / 7 : ℝ) ^ j) ^ 2 := by
          have h0 : 0 ≤ (2 * ((j + 4 : ℕ) : ℝ) + 1) ^ 2 * g (j + 4) := by positivity
          nlinarith
        _ = ((3 / 8) * B * (5 / 7 : ℝ) ^ (j + 1)) ^ 2 := by ring
  -- bound for each low k
  have hlow : ∀ k ∈ Icc 4 (m / 2), (2 * (k : ℝ) + 1) * c k ≤ (3 / 8) * B * (5 / 7 : ℝ) ^ (k - 4) := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    have h := henv (k - 4) (by omega)
    rw [show k - 4 + 4 = k by omega] at h
    have hc := hcg k (by omega) (by omega)
    apply (sq_le_sq₀ (by have := hc0 k; positivity) (by positivity)).mp
    calc ((2 * (k : ℝ) + 1) * c k) ^ 2 = (2 * (k : ℝ) + 1) ^ 2 * c k ^ 2 := by ring
      _ ≤ (2 * (k : ℝ) + 1) ^ 2 * g k := mul_le_mul_of_nonneg_left hc (sq_nonneg _)
      _ ≤ _ := h
  have hgeom : ∑ k ∈ Icc 4 (m / 2), (5 / 7 : ℝ) ^ (k - 4) ≤ 7 / 2 := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
    have hg := geom_sum_Ico_le_of_lt_one (m := 0) (n := m / 2 + 1 - 4)
      (by norm_num) (by norm_num : (5 / 7 : ℝ) < 1)
    rw [Nat.Ico_zero_eq_range] at hg
    norm_num at hg ⊢
    linarith
  have hc3 : c 3 ≤ B := by
    apply (sq_le_sq₀ (hc0 3) hB0).mp
    exact (hcg 3 le_rfl (by omega)).trans hg3
  have hsplit : Icc 3 m = insert 3 (Icc 4 (m / 2)) ∪ Icc (m / 2 + 1) m := by
    ext k
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (insert 3 (Icc 4 (m / 2))) (Icc (m / 2 + 1) m) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_insert, Finset.mem_Icc] at hk1 hk2
    omega
  have hhigh := out_high m hm V hV0 c hc0 hhi
  rw [← hDdef] at hhigh
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert (by simp)]
  have hlowsum : ∑ k ∈ Icc 4 (m / 2), (2 * (k : ℝ) + 1) * c k ≤ (21 / 16) * B := by
    calc
      _ ≤ ∑ k ∈ Icc 4 (m / 2), (3 / 8) * B * (5 / 7 : ℝ) ^ (k - 4) := Finset.sum_le_sum hlow
      _ = (3 / 8) * B * ∑ k ∈ Icc 4 (m / 2), (5 / 7 : ℝ) ^ (k - 4) := by rw [Finset.mul_sum]
      _ ≤ (3 / 8) * B * (7 / 2) := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = _ := by ring
  have h3 : (2 * ((3 : ℕ) : ℝ) + 1) * c 3 ≤ 7 * B := by norm_num; linarith
  have hfin : 7 * B + (21 / 16) * B + V / (1000 * D) ≤ (21 / 25) * V / D := by
    rw [hB]
    have : 0 ≤ V / D := by positivity
    have e : 7 * (V / (10 * D)) + 21 / 16 * (V / (10 * D)) + V / (1000 * D) =
        (3329 / 4000) * (V / D) := by field_simp; ring
    rw [e, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) this
  linarith

theorem out_seg (m : ℕ) (hm : 239 ≤ m) (a : Fin m → ℂ) (ha : ∑ j, a j = 0) (u : ℂ)
    (hu : ‖u‖ ≤ 1) (hu₁ : ‖1 - u‖ ^ 2 ≤ 1 / 5) (huV : ‖1 - u‖ ^ 2 ≤ ∑ j, ‖a j‖ ^ 2)
    (hv : ∑ j, ‖a j‖ ^ 2 ≤ (m : ℝ) / 5) (F H : Polynomial ℂ)
    (hF : F.derivative = out_productPoly a)
    (hH : H.derivative = Polynomial.X * out_productPoly a) :
    ‖((m + 1 : ℕ) : ℂ) * (F.eval u - F.eval 1)‖ ≤
        (∑ j, ‖a j‖ ^ 2) / (1000 * ((m : ℝ) * ((m : ℝ) - 1))) ∧
      ‖((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * (H.eval u - H.eval 1)‖ ≤
        (∑ j, ‖a j‖ ^ 2) / (1000 * ((m : ℝ) * ((m : ℝ) - 1))) := by
  have hB := out_segmentProductBound (by omega : 40 ≤ m) a ha u hu hu₁ huV hv
  have hV0 : 0 ≤ ∑ j, ‖a j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  generalize hVd : ∑ j, ‖a j‖ ^ 2 = V at hB hV0 ⊢
  have hu' : ‖u - 1‖ ≤ 1 := by
    rw [norm_sub_rev]
    nlinarith [norm_nonneg (1 - u)]
  have hx : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(1 : ℂ) + (t : ℂ) * (u - 1)‖ ≤ 1 := by
    intro t ht
    have hz' : (1 : ℂ) + (t : ℂ) * (u - 1) = ((1 - t : ℝ) : ℂ) + (t : ℂ) * u := by
      push_cast
      ring
    rw [hz']
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
    have htu : t * ‖u‖ ≤ t := by simpa using mul_le_mul_of_nonneg_left hu ht.1
    linarith only [htu]
  have hIcc : ∀ t ∈ Set.uIoc (0 : ℝ) 1, t ∈ Set.Icc (0 : ℝ) 1 := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact ⟨ht.1.le, ht.2⟩
  have hF1 : ‖F.eval u - F.eval 1‖ ≤ 2 * V * (16 / 25 : ℝ) ^ (m - 2) := by
    have h := out_primitiveSegment F 1 u
    rw [hF] at h
    simp only [out_eval_productPoly] at h
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := 2 * V * (16 / 25 : ℝ) ^ (m - 2))
      (f := fun t : ℝ => (u - 1) * ∏ j, (1 - (1 + (t : ℂ) * (u - 1)) * (1 + a j))) (by
        intro t ht
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hu').trans (hB t (hIcc t ht)))
    norm_num only [sub_zero, abs_one, mul_one] at hi
    rw [h]
    exact hi
  have hH1 : ‖H.eval u - H.eval 1‖ ≤ 2 * V * (16 / 25 : ℝ) ^ (m - 2) := by
    have h := out_primitiveSegment H 1 u
    rw [hH] at h
    simp only [Polynomial.eval_mul, Polynomial.eval_X, out_eval_productPoly] at h
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := 2 * V * (16 / 25 : ℝ) ^ (m - 2))
      (f := fun t : ℝ => (u - 1) * ((1 + (t : ℂ) * (u - 1)) *
        ∏ j, (1 - (1 + (t : ℂ) * (u - 1)) * (1 + a j)))) (by
        intro t ht
        rw [norm_mul, norm_mul]
        have h1 := hx t (hIcc t ht)
        have h2 := hB t (hIcc t ht)
        have h3 : 0 ≤ ‖∏ j, (1 - (1 + (t : ℂ) * (u - 1)) * (1 + a j))‖ := norm_nonneg _
        calc ‖u - 1‖ * (‖1 + (t : ℂ) * (u - 1)‖ *
              ‖∏ j, (1 - (1 + (t : ℂ) * (u - 1)) * (1 + a j))‖)
            ≤ 1 * (1 * ‖∏ j, (1 - (1 + (t : ℂ) * (u - 1)) * (1 + a j))‖) := by
              gcongr
          _ ≤ _ := by linarith)
    norm_num only [sub_zero, abs_one, mul_one] at hi
    rw [h]
    exact hi
  have hmR : (239 : ℝ) ≤ m := by exact_mod_cast hm
  have hc := out_pw (m - 2) (by omega)
  have hcast : ((m - 2 : ℕ) : ℝ) = (m : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ m)]; norm_num
  rw [hcast] at hc
  have hp0 : (0 : ℝ) ≤ (16 / 25 : ℝ) ^ (m - 2) := by positivity
  generalize (16 / 25 : ℝ) ^ (m - 2) = p at hc hp0 hF1 hH1
  have hD : 0 < (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
  have hkey : ((m : ℝ) + 1) * ((m : ℝ) + 2) * (2 * V * p) ≤
      V / (1000 * ((m : ℝ) * ((m : ℝ) - 1))) := by
    rw [le_div_iff₀ (by positivity)]
    have hpoly : ((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) * ((m : ℝ) - 1)) ≤
        ((m : ℝ) - 2 + 4) ^ 4 := by nlinarith
    have h2 : ((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) * ((m : ℝ) - 1)) * p ≤ 1 / 10 ^ 9 :=
      (mul_le_mul_of_nonneg_right hpoly hp0).trans hc
    nlinarith [mul_le_mul_of_nonneg_left h2 hV0]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 2 := by linarith
  have hseg0 : 0 ≤ 2 * V * p := by positivity
  constructor
  · rw [norm_mul, Complex.norm_natCast]
    push_cast
    calc ((m : ℝ) + 1) * ‖F.eval u - F.eval 1‖ ≤ ((m : ℝ) + 1) * (2 * V * p) := by gcongr
      _ ≤ ((m : ℝ) + 1) * ((m : ℝ) + 2) * (2 * V * p) := by nlinarith
      _ ≤ _ := hkey
  · rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    push_cast
    calc ((m : ℝ) + 1) * ((m : ℝ) + 2) * ‖H.eval u - H.eval 1‖ ≤
          ((m : ℝ) + 1) * ((m : ℝ) + 2) * (2 * V * p) := by gcongr
      _ ≤ _ := hkey

theorem out_arith (m A r x y T1 T2 reB nab : ℝ) (hm : 239 ≤ m) (hA : 0 ≤ A) (hx0 : 0 ≤ x)
    (hy0 : 0 ≤ y) (hxA : x * (m - 1) ≤ 3 * A) (hr : 95 / 100 ≤ r) (hrA : 1 - r = r * A)
    (hT1 : 0 ≤ T1) (hT2 : 0 ≤ T2) (hT : T1 + T2 ≤ 21 / 25 * (x + y))
    (hreB : 1 - 3 * (x - y) - T1 - (x + y) / 1000 ≤ reB)
    (hnab : nab ≤ 2 * (x + y) + T2 + 2 * ((x + y) / 1000)) :
    (m + 1) * r ≤ (m + 1) * reB - (m + 2) * nab := by
  have hrA' : 95 / 100 * A ≤ r * A := mul_le_mul_of_nonneg_right hr hA
  have hx' : 238 * x ≤ 3 * A := by nlinarith
  have h1 : 69 * x + (3 / 20) * y ≤ reB - nab - r := by linarith
  have h2 : nab ≤ 3 * (x + y) := by linarith
  have h0 : 0 ≤ reB - nab - r := by linarith
  have h3 : 240 * (reB - nab - r) ≤ (m + 1) * (reB - nab - r) :=
    mul_le_mul_of_nonneg_right (by linarith) h0
  nlinarith

theorem out_intH {m : ℕ} (a : Fin m → ℂ) (H : Polynomial ℂ)
    (hH : H.derivative = Polynomial.X * out_productPoly a) (hH0 : H.eval 0 = 0) (v : ℂ) :
    H.eval v = v ^ 2 * ∫ t : ℝ in 0..1, (t : ℂ) * ∏ j, (1 - (t : ℂ) * (v * (1 + a j))) := by
  have h := out_primitiveSegment H 0 v
  rw [hH, hH0, sub_zero, sub_zero] at h
  simp only [Polynomial.eval_mul, Polynomial.eval_X, out_eval_productPoly, zero_add] at h
  rw [h, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  have hp : ∏ j, (1 - (t : ℂ) * v * (1 + a j)) = ∏ j, (1 - (t : ℂ) * (v * (1 + a j))) :=
    Finset.prod_congr rfl (fun j _ => by ring)
  rw [hp]
  ring

theorem out_vb (m R V : ℝ) (hm : 239 ≤ m) (hV0 : 0 ≤ V) (hVR : R ^ 2 * V ≤ m * (1 - R ^ 2))
    (hreg : (985 / 1000 ≤ R) ∨ (410 ≤ m ∧ 95 / 100 ≤ R)) :
    V ≤ m / 9 ∧ 3600 * V ≤ (m - 2) ^ 2 := by
  rcases hreg with h | h
  · have hR2 : (970225 / 1000000 : ℝ) ≤ R ^ 2 := by nlinarith
    have h1 : (970225 / 1000000 : ℝ) * V ≤ R ^ 2 * V := mul_le_mul_of_nonneg_right hR2 hV0
    have h2 : m * (1 - R ^ 2) ≤ m * (29775 / 1000000) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 : V ≤ m * (31 / 1000) := by linarith
    constructor
    · linarith
    · nlinarith
  · have hR2 : (9025 / 10000 : ℝ) ≤ R ^ 2 := by nlinarith
    have h1 : (9025 / 10000 : ℝ) * V ≤ R ^ 2 * V := mul_le_mul_of_nonneg_right hR2 hV0
    have h2 : m * (1 - R ^ 2) ≤ m * (975 / 10000) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 : V ≤ m * (109 / 1000) := by linarith
    constructor
    · linarith
    · nlinarith

theorem out_intsplit {m : ℕ} (b : Fin m → ℂ) (c : ℂ) :
    (∫ t : ℝ in 0..1, (1 - (t : ℂ) * c) * ∏ j, (1 - (t : ℂ) * b j)) =
      (∫ t : ℝ in 0..1, ∏ j, (1 - (t : ℂ) * b j)) -
        c * ∫ t : ℝ in 0..1, (t : ℂ) * ∏ j, (1 - (t : ℂ) * b j) := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  ring

theorem out_final (m : ℕ) (W u α β J0 J1 : ℂ)
    (hW : ((m + 1 : ℕ) : ℝ) < ‖((m + 2 : ℕ) : ℂ) - W‖) (hu : 0 < ‖u‖)
    (hfin : ((m : ℝ) + 1) * ‖u‖ ≤ ((m : ℝ) + 1) * β.re - ((m : ℝ) + 2) * ‖α - β‖)
    (hα : α = ((m + 1 : ℕ) : ℂ) * (u * J0))
    (hβ : β = ((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * (u ^ 2 * J1)) :
    1 < ‖((m + 2 : ℕ) : ℂ) * (J0 - W * u * J1)‖ := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hβre : ‖u‖ ≤ β.re := by
    have hm2 : (0 : ℝ) ≤ ((m : ℝ) + 2) * ‖α - β‖ := by positivity
    by_contra hneg
    have := mul_lt_mul_of_pos_left (not_le.mp hneg) hm1
    linarith
  have hβpos : 0 < ‖β‖ := lt_of_lt_of_le hu (hβre.trans (Complex.re_le_norm β))
  have hmain : ((m + 1 : ℕ) : ℝ) * ‖u‖ < ‖((m + 2 : ℕ) : ℂ) * α - W * β‖ := by
    have hid : ((m + 2 : ℕ) : ℂ) * α - W * β =
        (((m + 2 : ℕ) : ℂ) - W) * β + ((m + 2 : ℕ) : ℂ) * (α - β) := by ring
    rw [hid]
    have h1 := norm_sub_le ((((m + 2 : ℕ) : ℂ) - W) * β + ((m + 2 : ℕ) : ℂ) * (α - β))
      (((m + 2 : ℕ) : ℂ) * (α - β))
    rw [add_sub_cancel_right, norm_mul, norm_mul, Complex.norm_natCast] at h1
    have h2 : ((m + 1 : ℕ) : ℝ) * ‖β‖ < ‖((m + 2 : ℕ) : ℂ) - W‖ * ‖β‖ :=
      mul_lt_mul_of_pos_right hW hβpos
    have h3 : ((m : ℝ) + 1) * β.re ≤ ((m : ℝ) + 1) * ‖β‖ :=
      mul_le_mul_of_nonneg_left (Complex.re_le_norm β) hm1.le
    push_cast at h1 h2 ⊢
    linarith
  have hid2 : ((m + 2 : ℕ) : ℂ) * α - W * β =
      (((m + 1 : ℕ) : ℂ) * u) * (((m + 2 : ℕ) : ℂ) * (J0 - W * u * J1)) := by
    rw [hα, hβ]
    ring
  rw [hid2, norm_mul, norm_mul, Complex.norm_natCast] at hmain
  have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) * ‖u‖ := by positivity
  by_contra hneg
  have := mul_le_mul_of_nonneg_left (not_lt.mp hneg) hpos.le
  linarith

set_option maxHeartbeats 1000000 in
theorem out_core (m : ℕ) (w : Fin m → ℂ) (k₀ : Fin m) (hw : ∀ j, ‖w j‖ ≤ 1)
    (him : (∑ j, w j).im = 0) (hmax : ∀ j, (w j).re ≤ (w k₀).re)
    (hreg : (239 ≤ m ∧ (985 : ℝ) / 1000 ≤ ((∑ j, w j) / (m : ℂ)).re) ∨
      (410 ≤ m ∧ (95 : ℝ) / 100 ≤ ((∑ j, w j) / (m : ℂ)).re))
    (W : ℂ) (hW : ((m + 1 : ℕ) : ℝ) < ‖((m + 2 : ℕ) : ℂ) - W‖) :
    1 < ‖((m + 2 : ℕ) : ℂ) * ∫ t : ℝ in 0..1,
      (1 - (t : ℂ) * (W * ((((∑ j, w j) / (m : ℂ)).re : ℂ) / w k₀))) *
        ∏ j, (1 - (t : ℂ) * (w j / w k₀))‖ := by
  have hm : 239 ≤ m := by rcases hreg with h | h <;> omega
  have hmean : (∑ j, w j) = (m : ℂ) * ((((∑ j, w j) / (m : ℂ)).re : ℝ) : ℂ) :=
    out_complexMeanEq w (by omega) him
  generalize hRdef : ((∑ j, w j) / (m : ℂ)).re = R at hmean hreg ⊢
  have hR95 : (95 : ℝ) / 100 ≤ R := by rcases hreg with h | h <;> linarith [h.2]
  have hR : 0 < R := by linarith
  have hmR : (239 : ℝ) ≤ m := by exact_mod_cast hm
  have hnR : (0 : ℝ) < m := by linarith
  have hxmean : ∑ j : Fin m, (w j).re = (m : ℝ) * R := by
    simpa [Complex.re_sum, Complex.mul_re] using congrArg Complex.re hmean
  let a : Fin m → ℂ := fun j => w j / (R : ℂ) - 1
  obtain ⟨hs, hV, hX, hY⟩ := out_normalizedMoments w R hR hmean
  change ∑ j, a j = 0 at hs
  change R ^ 2 * (∑ j, ‖a j‖ ^ 2) = _ at hV
  change (∑ j, (a j).re ^ 2) = _ at hX
  let ρ : ℝ := ‖w k₀‖
  let A : ℝ := (ρ - R) / R
  have hmaxR : R ≤ (w k₀).re := by
    apply le_of_mul_le_mul_left _ hnR
    rw [← hxmean]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hmax j)
  have hρR : R ≤ ρ := hmaxR.trans (Complex.re_le_norm _)
  have hρ0 : 0 < ρ := hR.trans_le hρR
  have hρ1 : ρ ≤ 1 := hw k₀
  have hA : 0 ≤ A := div_nonneg (sub_nonneg.mpr hρR) hR.le
  have hw₀ : w k₀ ≠ 0 := norm_pos_iff.mp hρ0
  have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  -- second moments
  have hV0 : 0 ≤ ∑ j, ‖a j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hX0 : 0 ≤ ∑ j, (a j).re ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hY0 : 0 ≤ ∑ j, (a j).im ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hVXY : (∑ j, ‖a j‖ ^ 2) = (∑ j, (a j).re ^ 2) + (∑ j, (a j).im ^ 2) :=
    out_sumNormSqParts a
  have hnrm : ∑ j, ‖w j‖ ^ 2 ≤ (m : ℝ) := by
    calc
      ∑ j, ‖w j‖ ^ 2 ≤ ∑ _j : Fin m, (1 : ℝ) ^ 2 := by
        exact Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hw j) _
      _ = _ := by simp
  have hVR : R ^ 2 * (∑ j, ‖a j‖ ^ 2) ≤ (m : ℝ) * (1 - R ^ 2) := by rw [hV]; linarith
  have hXA : (∑ j, (a j).re ^ 2) ≤ 3 * (m : ℝ) * A := by
    have hxlo (j : Fin m) : -1 ≤ (w j).re :=
      (abs_le.mp ((Complex.abs_re_le_norm _).trans (hw j))).1
    have hxhi (j : Fin m) : (w j).re ≤ ρ := (hmax j).trans (Complex.re_le_norm _)
    have hR2 : 0 < R ^ 2 := by positivity
    calc
      _ = (∑ j, ((w j).re - R) ^ 2) / R ^ 2 := hX
      _ ≤ ((m : ℝ) * (1 + R) * (ρ - R)) / R ^ 2 :=
        div_le_div_of_nonneg_right (out_varianceBound (fun j => (w j).re) hxmean hxlo hxhi) hR2.le
      _ = ((1 + R) / R) * (m : ℝ) * A := by
        dsimp only [A]
        field_simp
      _ ≤ 3 * (m : ℝ) * A := by
        gcongr
        exact (div_le_iff₀ hR).mpr (by linarith)
  generalize hVd : (∑ j, ‖a j‖ ^ 2) = V at hV0 hVXY hVR
  generalize hXd : (∑ j, (a j).re ^ 2) = X at hX0 hVXY hXA
  generalize hYd : (∑ j, (a j).im ^ 2) = Y at hY0 hVXY
  have hVB := out_vb (m : ℝ) R V hmR hV0 hVR (by
    rcases hreg with h | h
    · exact Or.inl h.2
    · exact Or.inr ⟨by exact_mod_cast h.1, h.2⟩)
  obtain ⟨hV1, hV2⟩ := hVB
  have hv5 : V ≤ (m : ℝ) / 5 := by linarith
  -- inverse endpoint
  let u : ℂ := (R : ℂ) / w k₀
  obtain ⟨hr, hu, hdist⟩ := out_inverseEndpoint hR hmaxR hρ1
  change ‖u‖ = R / ρ at hr
  change ‖u‖ ≤ 1 at hu
  change ‖1 - u‖ ^ 2 ≤ 1 - R ^ 2 at hdist
  have hu₁ : ‖1 - u‖ ^ 2 ≤ 1 / 5 := by nlinarith
  have hmul (j : Fin m) : u * (1 + a j) = w j / w k₀ := by
    dsimp only [u, a]
    field_simp [hw₀, hRC]
    ring
  have he : 1 - u = u * a k₀ := by
    have heq := hmul k₀
    rw [div_self hw₀] at heq
    linear_combination -heq
  have huV : ‖1 - u‖ ^ 2 ≤ ∑ j, ‖a j‖ ^ 2 := by
    rw [he, norm_mul, mul_pow]
    have hus : ‖u‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg u) hu 2
    exact (mul_le_of_le_one_left (sq_nonneg _) hus).trans
      (Finset.single_le_sum (f := fun j => ‖a j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ k₀))
  have hrR : R ≤ ‖u‖ := by
    rw [hr]
    exact (le_div_iff₀ hρ0).mpr (by nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hρ1)])
  have hrA : 1 - ‖u‖ = ‖u‖ * A := by
    rw [hr]
    dsimp only [A]
    field_simp
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hrR
    linarith
  -- primitives
  obtain ⟨F, hF, hF0⟩ := out_polynomialPrimitive (out_productPoly a)
  obtain ⟨H, hH, hH0⟩ := out_polynomialPrimitive (Polynomial.X * out_productPoly a)
  have hFu := out_integrateProduct a u F hF hF0
  have hF1 := out_integrateProduct a 1 F hF hF0
  have hHu := out_intH a H hH hH0 u
  have hH1 := out_intH a H hH hH0 1
  simp only [one_mul, one_pow] at hF1 hH1
  obtain ⟨hα1, hβ1⟩ := out_L2 m (by omega) a hs
  rw [← hF1] at hα1
  rw [← hH1] at hβ1
  -- tail
  let c : ℕ → ℝ := fun k => ‖out_elemSymmC m a k‖ / (m.choose k : ℝ)
  have hc0 : ∀ k, 0 ≤ c k := fun k => by positivity
  have hT := out_tail m hm V hV0 hV1 hV2 c hc0 (fun k hk hkm => by
      have h := out_coeffSquare m k a (by omega) hkm hs
      simp only [] at h
      rw [hVd] at h
      exact h)
    (fun k hk hkm => by
      have h := out_highCoefficientBound a (by omega) hkm hk (by rw [hVd]; exact hv5)
      rw [hVd] at h
      exact h)
  have hnE : ∀ k, ‖(-1 : ℂ) ^ k * out_elemSymmC m a k / (m.choose k : ℂ)‖ = c k := by
    intro k
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
  have hEβb : ‖∑ k ∈ Icc 3 m, (-1 : ℂ) ^ k * out_elemSymmC m a k * ((k + 1 : ℕ) : ℂ) /
      (m.choose k : ℂ)‖ ≤ ∑ k ∈ Icc 3 m, ((k : ℝ) + 1) * c k := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    have e : (-1 : ℂ) ^ k * out_elemSymmC m a k * ((k + 1 : ℕ) : ℂ) / (m.choose k : ℂ) =
        ((k + 1 : ℕ) : ℂ) * ((-1 : ℂ) ^ k * out_elemSymmC m a k / (m.choose k : ℂ)) := by ring
    rw [e, norm_mul, hnE, Complex.norm_natCast]
    push_cast
    exact le_rfl
  have hEαβ : ‖(∑ k ∈ Icc 3 m, (-1 : ℂ) ^ k * out_elemSymmC m a k / (m.choose k : ℂ)) -
      ∑ k ∈ Icc 3 m, (-1 : ℂ) ^ k * out_elemSymmC m a k * ((k + 1 : ℕ) : ℂ) /
        (m.choose k : ℂ)‖ ≤ ∑ k ∈ Icc 3 m, (k : ℝ) * c k := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    have e : (-1 : ℂ) ^ k * out_elemSymmC m a k / (m.choose k : ℂ) -
        (-1 : ℂ) ^ k * out_elemSymmC m a k * ((k + 1 : ℕ) : ℂ) / (m.choose k : ℂ) =
        -((k : ℂ) * ((-1 : ℂ) ^ k * out_elemSymmC m a k / (m.choose k : ℂ))) := by
      push_cast
      ring
    rw [e, norm_neg, norm_mul, hnE, Complex.norm_natCast]
  have hTs : ∑ k ∈ Icc 3 m, ((k : ℝ) + 1) * c k + ∑ k ∈ Icc 3 m, (k : ℝ) * c k =
      ∑ k ∈ Icc 3 m, (2 * (k : ℝ) + 1) * c k := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  generalize hEα : (∑ k ∈ Icc 3 m, (-1 : ℂ) ^ k * out_elemSymmC m a k / (m.choose k : ℂ)) = Eα
    at hα1 hEαβ
  generalize hEβ : (∑ k ∈ Icc 3 m, (-1 : ℂ) ^ k * out_elemSymmC m a k * ((k + 1 : ℕ) : ℂ) /
      (m.choose k : ℂ)) = Eβ at hβ1 hEαβ hEβb
  have hT1 : 0 ≤ ∑ k ∈ Icc 3 m, ((k : ℝ) + 1) * c k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (hc0 k)
  have hT2 : 0 ≤ ∑ k ∈ Icc 3 m, (k : ℝ) * c k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (hc0 k)
  generalize hT1d : ∑ k ∈ Icc 3 m, ((k : ℝ) + 1) * c k = T1 at hT1 hTs hEβb
  generalize hT2d : ∑ k ∈ Icc 3 m, (k : ℝ) * c k = T2 at hT2 hTs hEαβ
  rw [← hTs] at hT
  -- the second moment term
  have hDpos : 0 < (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
  have hDC : (m : ℂ) * ((m : ℂ) - 1) = (((m : ℝ) * ((m : ℝ) - 1) : ℝ) : ℂ) := by push_cast; ring
  have hs_re : ((∑ j, a j ^ 2) / ((m : ℂ) * ((m : ℂ) - 1))).re =
      (X - Y) / ((m : ℝ) * ((m : ℝ) - 1)) := by
    rw [hDC, Complex.div_ofReal_re, out_sumSquareRe, hXd, hYd]
  have hs_norm : ‖(∑ j, a j ^ 2) / ((m : ℂ) * ((m : ℂ) - 1))‖ ≤
      V / ((m : ℝ) * ((m : ℝ) - 1)) := by
    rw [hDC, norm_div, Complex.norm_real, Real.norm_of_nonneg hDpos.le]
    apply div_le_div_of_nonneg_right _ hDpos.le
    rw [← hVd]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp [norm_pow]
  generalize hsd : (∑ j, a j ^ 2) / ((m : ℂ) * ((m : ℂ) - 1)) = s at hs_re hs_norm hα1 hβ1
  -- segment errors
  obtain ⟨hsF, hsH⟩ := out_seg m hm a hs u hu hu₁ huV (by rw [hVd]; exact hv5) F H hF hH
  rw [hVd] at hsF hsH
  -- main quantities
  have hα : ((m + 1 : ℕ) : ℂ) * F.eval u =
      (1 - s + Eα) + ((m + 1 : ℕ) : ℂ) * (F.eval u - F.eval 1) := by
    rw [← hα1]; ring
  have hβ : ((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * H.eval u =
      (1 - 3 * s + Eβ) + ((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * (H.eval u - H.eval 1) := by
    rw [← hβ1]; ring
  generalize hαd : ((m + 1 : ℕ) : ℂ) * F.eval u = α at hα
  generalize hβd : ((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * H.eval u = β at hβ
  set D : ℝ := (m : ℝ) * ((m : ℝ) - 1) with hDdef
  have hreB : 1 - 3 * (X / D - Y / D) - T1 - (X / D + Y / D) / 1000 ≤ β.re := by
    rw [hβ, Complex.add_re, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re]
    have h1 := Complex.abs_re_le_norm Eβ
    have h2 := Complex.abs_re_le_norm
      (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * (H.eval u - H.eval 1))
    have h3 : (3 : ℂ).re = 3 := by norm_num
    have h4 : (3 : ℂ).im = 0 := by norm_num
    rw [h3, h4, hs_re]
    have hVD : V / D = X / D + Y / D := by rw [hVXY, add_div]
    rw [hVXY] at hsH
    have e1 : (X + Y) / (1000 * D) = (X / D + Y / D) / 1000 := by field_simp
    rw [e1] at hsH
    have e2 : (X - Y) / D = X / D - Y / D := sub_div _ _ _
    rw [e2]
    have := abs_le.mp h1
    have := abs_le.mp h2
    linarith
  have hnab : ‖α - β‖ ≤ 2 * (X / D + Y / D) + T2 + 2 * ((X / D + Y / D) / 1000) := by
    have e : α - β = 2 * s + (Eα - Eβ) + ((m + 1 : ℕ) : ℂ) * (F.eval u - F.eval 1) -
        ((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * (H.eval u - H.eval 1) := by
      rw [hα, hβ]; ring
    rw [e]
    have h1 := norm_sub_le (2 * s + (Eα - Eβ) + ((m + 1 : ℕ) : ℂ) * (F.eval u - F.eval 1))
      (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ) * (H.eval u - H.eval 1))
    have h2 := norm_add_le (2 * s + (Eα - Eβ)) (((m + 1 : ℕ) : ℂ) * (F.eval u - F.eval 1))
    have h3 := norm_add_le (2 * s) (Eα - Eβ)
    have h4 : ‖2 * s‖ = 2 * ‖s‖ := by rw [norm_mul]; norm_num
    rw [hVXY] at hsH hsF hs_norm
    have e1 : (X + Y) / (1000 * D) = (X / D + Y / D) / 1000 := by field_simp
    have e2 : (X + Y) / D = X / D + Y / D := add_div _ _ _
    rw [e1] at hsH hsF
    rw [e2] at hs_norm
    linarith
  have hxA : X / D * ((m : ℝ) - 1) ≤ 3 * A := by
    rw [hDdef, div_mul_eq_mul_div, div_le_iff₀ hDpos]
    have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
    calc X * ((m : ℝ) - 1) ≤ (3 * (m : ℝ) * A) * ((m : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right hXA hm1
      _ = 3 * A * ((m : ℝ) * ((m : ℝ) - 1)) := by ring
  have hT' : T1 + T2 ≤ 21 / 25 * (X / D + Y / D) := by
    have e : 21 / 25 * V / D = 21 / 25 * (X / D + Y / D) := by
      rw [hVXY, mul_div_assoc, add_div]
    rw [← e]
    exact hT
  have hfin := out_arith (m : ℝ) A ‖u‖ (X / D) (Y / D) T1 T2 β.re ‖α - β‖ hmR hA
    (by positivity) (by positivity) hxA (by linarith) hrA hT1 hT2 hT' hreB hnab
  -- conclusion
  change 1 < ‖((m + 2 : ℕ) : ℂ) * ∫ t : ℝ in 0..1, (1 - (t : ℂ) * (W * u)) *
    ∏ j, (1 - (t : ℂ) * (w j / w k₀))‖
  have hprod : ∀ t : ℝ, (1 - (t : ℂ) * (W * u)) * ∏ j, (1 - (t : ℂ) * (w j / w k₀)) =
      (1 - (t : ℂ) * (W * u)) * ∏ j, (1 - (t : ℂ) * (u * (1 + a j))) :=
    fun t => by rw [Finset.prod_congr rfl (fun j _ => by rw [← hmul j])]
  rw [intervalIntegral.integral_congr (fun t _ => hprod t), out_intsplit]
  rw [hFu] at hαd
  rw [hHu] at hβd
  exact out_final m W u α β _ _ hW (by linarith) hfin hαd.symm hβd.symm

theorem out_erase {m : ℕ} (f : Fin (m + 1) → ℂ) (p : Fin (m + 1)) :
    ∑ j ∈ Finset.univ.erase p, f j = ∑ i : Fin m, f (p.succAbove i) := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ p), Fin.sum_univ_succAbove f p]
  ring

theorem out_hW (m : ℕ) (Z : ℂ) (hZ : Z ≠ 0)
    (hD : 0 < (2 * ((m : ℝ) + 2) - 1) * ‖Z‖ ^ 2 - 2 * ((m : ℝ) + 2) * Z.re + 1) :
    ((m + 1 : ℕ) : ℝ) < ‖((m + 2 : ℕ) : ℂ) - 1 / Z‖ := by
  have hZn : 0 < ‖Z‖ := norm_pos_iff.mpr hZ
  have e : ((m + 2 : ℕ) : ℂ) - 1 / Z = (((m + 2 : ℕ) : ℂ) * Z - 1) / Z := by
    field_simp
  rw [e, norm_div, lt_div_iff₀ hZn]
  have hsq : ‖((m + 2 : ℕ) : ℂ) * Z - 1‖ ^ 2 =
      ((m : ℝ) + 2) ^ 2 * ‖Z‖ ^ 2 - 2 * ((m : ℝ) + 2) * Z.re + 1 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.natCast_re, Complex.natCast_im, Complex.one_re, Complex.one_im]
    push_cast
    ring
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [hsq, mul_pow]
  push_cast
  nlinarith

set_option maxHeartbeats 1000000 in
theorem out_red (m : ℕ) (hm : 239 ≤ m) (ζ : Fin (m + 1) → ℂ) (p q : Fin (m + 1))
    (hne : ∀ j, ζ j ≠ 0) (hmin2 : ∀ j, j ≠ p → ‖ζ q‖ ≤ ‖ζ j‖) (R : ℝ)
    (hR : R = ‖(1 / (m : ℂ)) * ∑ j ∈ Finset.univ.erase p, ((‖ζ q‖ : ℂ) / ζ j)‖)
    (hcase : (239 ≤ m ∧ (985 : ℝ) / 1000 ≤ R) ∨ (410 ≤ m ∧ (95 : ℝ) / 100 ≤ R)) (Z : ℂ)
    (hZ : Z = ζ p * (∑ j ∈ Finset.univ.erase p, 1 / ζ j) / (m : ℂ))
    (hD : 0 < (2 * ((m : ℝ) + 2) - 1) * ‖Z‖ ^ 2 - 2 * ((m : ℝ) + 2) * Z.re + 1) :
    ∃ k : Fin (m + 1), 1 < ‖((m + 2 : ℕ) : ℂ) * ∫ t : ℝ in 0..1,
      ∏ j : Fin (m + 1), (1 - (t : ℂ) * (ζ k / ζ j))‖ := by
  have hmR : (239 : ℝ) ≤ m := by exact_mod_cast hm
  have hmC : (m : ℂ) ≠ 0 := by
    have : (m : ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  have hR95 : (95 : ℝ) / 100 ≤ R := by rcases hcase with h | h <;> linarith [h.2]
  set ρ0 : ℝ := ‖ζ q‖ with hρ0d
  have hρ0 : 0 < ρ0 := norm_pos_iff.mpr (hne q)
  rw [out_erase] at hR
  rw [out_erase] at hZ
  generalize hTd : ∑ i : Fin m, (ρ0 : ℂ) / ζ (p.succAbove i) = T at hR
  generalize hSd : ∑ i : Fin m, 1 / ζ (p.succAbove i) = S0 at hZ
  have hTS : T = (ρ0 : ℂ) * S0 := by
    rw [← hTd, ← hSd, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hRT : R = ‖T‖ / (m : ℝ) := by
    rw [hR, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    ring
  have hT0 : T ≠ 0 := by
    intro h
    rw [h, norm_zero, zero_div] at hRT
    linarith
  have hTn : 0 < ‖T‖ := norm_pos_iff.mpr hT0
  set c : ℂ := ((‖T‖ : ℂ) / T) * (ρ0 : ℂ) with hcd
  have hc0 : c ≠ 0 := by
    have h1 : (‖T‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hTn.ne'
    have h2 : (ρ0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
    exact mul_ne_zero (div_ne_zero h1 hT0) h2
  have hcn : ‖c‖ = ρ0 := by
    rw [hcd, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hTn.le,
      div_self hTn.ne', one_mul, Real.norm_of_nonneg hρ0.le]
  let w : Fin m → ℂ := fun i => c / ζ (p.succAbove i)
  have hw : ∀ i, ‖w i‖ ≤ 1 := by
    intro i
    have hz : 0 < ‖ζ (p.succAbove i)‖ := norm_pos_iff.mpr (hne _)
    change ‖c / ζ (p.succAbove i)‖ ≤ 1
    rw [norm_div, hcn, div_le_one hz]
    exact hmin2 _ (Fin.succAbove_ne p i)
  have hsumw : ∑ i, w i = (‖T‖ : ℂ) := by
    have e : ∑ i, w i = ((‖T‖ : ℂ) / T) * ∑ i : Fin m, (ρ0 : ℂ) / ζ (p.succAbove i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by simp only [w, hcd]; ring)
    rw [e, hTd]
    field_simp
  have him : (∑ i, w i).im = 0 := by rw [hsumw, Complex.ofReal_im]
  have hRe : ((∑ i, w i) / (m : ℂ)).re = R := by
    rw [hsumw, hRT]
    have : (‖T‖ : ℂ) / (m : ℂ) = ((‖T‖ / (m : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
  have hne0 : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_max_image Finset.univ (fun i => (w i).re) hne0
  have hS0 : S0 ≠ 0 := by
    intro h
    rw [h, mul_zero] at hTS
    exact hT0 hTS
  have hZ0 : Z ≠ 0 := by
    rw [hZ]
    exact div_ne_zero (mul_ne_zero (hne p) hS0) hmC
  have hW := out_hW m Z hZ0 hD
  have hcore := out_core m w k₀ hw him (fun j => hk₀ j (Finset.mem_univ j))
    (by rw [hRe]; exact hcase) (1 / Z) hW
  rw [hRe] at hcore
  refine ⟨p.succAbove k₀, ?_⟩
  have hk1 : ζ (p.succAbove k₀) / ζ p = 1 / Z * ((R : ℂ) / w k₀) := by
    have hRC : (R : ℂ) = (‖T‖ : ℂ) / (m : ℂ) := by rw [hRT]; push_cast; ring
    have h2 : (ρ0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
    have hS0T : S0 = T / (ρ0 : ℂ) := by rw [hTS]; field_simp
    change ζ (p.succAbove k₀) / ζ p = 1 / Z * ((R : ℂ) / (c / ζ (p.succAbove k₀)))
    rw [hRC, hZ, hcd, hS0T]
    have h1 : (‖T‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hTn.ne'
    have h3 := hne (p.succAbove k₀)
    have h4 := hne p
    field_simp
  have hk2 : ∀ i : Fin m, ζ (p.succAbove k₀) / ζ (p.succAbove i) = w i / w k₀ := by
    intro i
    change _ = (c / ζ (p.succAbove i)) / (c / ζ (p.succAbove k₀))
    have h3 := hne (p.succAbove k₀)
    have h4 := hne (p.succAbove i)
    field_simp
  have hpt : ∀ t : ℝ, ∏ j : Fin (m + 1), (1 - (t : ℂ) * (ζ (p.succAbove k₀) / ζ j)) =
      (1 - (t : ℂ) * (1 / Z * ((R : ℂ) / w k₀))) * ∏ i, (1 - (t : ℂ) * (w i / w k₀)) := by
    intro t
    rw [Fin.prod_univ_succAbove _ p, hk1]
    simp_rw [hk2]
  rw [intervalIntegral.integral_congr (fun t _ => hpt t)]
  exact hcore

end

theorem regOut {d : ℕ} (ζ : Fin (d - 1) → ℂ) (j_in j_out : Fin (d - 1))
    (hne : ∀ j : Fin (d - 1), ζ j ≠ 0) (hio : j_in ≠ j_out)
    (hmin : ∀ j : Fin (d - 1), ‖ζ j_in‖ ≤ ‖ζ j‖)
    (hmin2 : ∀ j : Fin (d - 1), j ≠ j_in → ‖ζ j_out‖ ≤ ‖ζ j‖) (R : ℝ)
    (hR : R = ‖(1 / ((d - 2 : ℕ) : ℂ)) *
      Finset.sum (Finset.univ.erase j_in) (fun j => ((‖ζ j_out‖ : ℂ) / ζ j))‖)
    (hcase : (241 ≤ d ∧ (985 : ℝ) / 1000 ≤ R) ∨ (412 ≤ d ∧ (95 : ℝ) / 100 ≤ R)) (Z : ℂ)
    (hZ : Z = ζ j_in * Finset.sum (Finset.univ.erase j_in) (fun j => 1 / ζ j) / ((d - 2 : ℕ) : ℂ))
    (hZre : Z.re < (95 : ℝ) / 100)
    (hD : 0 < (2 * (d : ℝ) - 1) * ‖Z‖ ^ 2 - 2 * (d : ℝ) * Z.re + 1) :
    ∃ k : Fin (d - 1), (1 : ℝ) < ‖((d - 1 + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1,
        Finset.prod Finset.univ (fun j : Fin (d - 1) => (1 - (t : ℂ) * (ζ k / ζ j)))‖ := by
  have hd : 241 ≤ d := by rcases hcase with h | h <;> omega
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  have e2 : m + 2 - 2 = m := by omega
  have e1 : m + 2 - 1 + 1 = m + 2 := by omega
  rw [e2] at hR hZ
  rw [e1]
  have hcast : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
  rw [hcast] at hD
  exact out_red m (by omega) ζ j_in j_out hne (fun j hj => hmin2 j hj) R hR
    (by
      rcases hcase with h | h
      · exact Or.inl ⟨by omega, h.2⟩
      · exact Or.inr ⟨by omega, h.2⟩) Z hZ hD

/-! ### Region MAIN -/

theorem regIn {d : ℕ} (ζ : Fin (d - 1) → ℂ) (j_in j_out : Fin (d - 1))
    (hne : ∀ j : Fin (d - 1), ζ j ≠ 0) (hio : j_in ≠ j_out)
    (hmin : ∀ j : Fin (d - 1), ‖ζ j_in‖ ≤ ‖ζ j‖)
    (hmin2 : ∀ j : Fin (d - 1), j ≠ j_in → ‖ζ j_out‖ ≤ ‖ζ j‖) (R : ℝ)
    (hR : R = ‖(1 / ((d - 2 : ℕ) : ℂ)) *
      Finset.sum (Finset.univ.erase j_in) (fun j => ((‖ζ j_out‖ : ℂ) / ζ j))‖)
    (hcase : (241 ≤ d ∧ (985 : ℝ) / 1000 ≤ R) ∨ (412 ≤ d ∧ (95 : ℝ) / 100 ≤ R)) (Z : ℂ)
    (hZ : Z = ζ j_in * Finset.sum (Finset.univ.erase j_in) (fun j => 1 / ζ j) / ((d - 2 : ℕ) : ℂ))
    (hZre : Z.re < (95 : ℝ) / 100)
    (hD : (2 * (d : ℝ) - 1) * ‖Z‖ ^ 2 - 2 * (d : ℝ) * Z.re + 1 ≤ 0) :
    (1 : ℝ) < ‖((d - 1 + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1,
        Finset.prod Finset.univ (fun j : Fin (d - 1) => (1 - (t : ℂ) * (ζ j_in / ζ j)))‖ := by
  have hd : 241 ≤ d := by rcases hcase with h | h <;> omega
  have hdd : ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d)]
  have hM := inMain (d - 1) (by omega) Z hZre.le (by rw [hdd]; exact hD)
  have hP := inPert ζ j_in j_out hne hio hmin hmin2 R hR hcase Z hZ hZre hD
  have key : ∀ v F : ℂ, (102 : ℝ) / 100 ≤ ‖F‖ → ‖v - F‖ ≤ (1 / 100 : ℝ) * ‖F‖ → 1 < ‖v‖ := by
    intro v F h1 h2
    have h3 := norm_sub_le v (v - F)
    rw [sub_sub_cancel] at h3
    linarith
  exact key _ _ hM hP

theorem main : ((∀ (N : ℕ) (μ : ℂ) (b : ℕ → ℂ), 2 ≤ N → b 0 = 1 → b 1 = μ → b N = 0 → Finset.sum (Finset.Ico 1 N) (fun l => ((l + 1 : ℕ) : ℂ) * (μ * b l - b (l + 1))) = (Finset.sum (Finset.range N) (fun l => b l)) - (1 - μ) * (Finset.sum (Finset.range N) (fun l => ((l + 1 : ℕ) : ℂ) * b l))) ∧ (∀ {d : ℕ}, ∀ (ζ : Fin (d - 1) → ℂ) (j_in j_out : Fin (d - 1)), (∀ j : Fin (d - 1), ζ j ≠ 0) → j_in ≠ j_out → (∀ j : Fin (d - 1), ‖ζ j_in‖ ≤ ‖ζ j‖) → (∀ j : Fin (d - 1), j ≠ j_in → ‖ζ j_out‖ ≤ ‖ζ j‖) → let R_trim1 : ℝ := ‖(1 / ((d - 2 : ℕ) : ℂ)) * Finset.sum (Finset.univ.erase j_in) (fun j => ((‖ζ j_out‖ : ℂ) / ζ j))‖; let cq := (fun (n : ℕ) (z : Fin n → ℂ) => ((n + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, Finset.prod Finset.univ (fun j : Fin n => (1 - (t : ℂ) * z j))); ((241 ≤ d ∧ (985 : ℝ) / 1000 ≤ R_trim1) ∨ (412 ≤ d ∧ (95 : ℝ) / 100 ≤ R_trim1)) → ∃ k : Fin (d - 1), (1 : ℝ) ≤ ‖cq (d - 1) (fun j => ζ k / ζ j)‖ ∧ ((∃ i j : Fin (d - 1), ζ i ≠ ζ j) → (1 : ℝ) < ‖cq (d - 1) (fun j => ζ k / ζ j)‖))) := by
  refine ⟨fun N μ b hN h0 h1 hbN => ident N μ b hN h0 h1 hbN, ?_⟩
  intro d ζ j_in j_out hne hio hmin hmin2 R_trim1 cq hcase
  have hd : 241 ≤ d := by rcases hcase with h | h <;> omega
  set Z : ℂ := ζ j_in * Finset.sum (Finset.univ.erase j_in) (fun j => 1 / ζ j) / ((d - 2 : ℕ) : ℂ)
    with hZ
  by_cases hhi : (95 : ℝ) / 100 ≤ Z.re
  · exact regHi ζ j_in hne hmin hd Z hZ hhi
  · have hlo : Z.re < (95 : ℝ) / 100 := not_le.mp hhi
    by_cases hD : 0 < (2 * (d : ℝ) - 1) * ‖Z‖ ^ 2 - 2 * (d : ℝ) * Z.re + 1
    · obtain ⟨k, hk⟩ := regOut ζ j_in j_out hne hio hmin hmin2 R_trim1 rfl hcase Z hZ hlo hD
      exact ⟨k, hk.le, fun _ => hk⟩
    · have hk := regIn ζ j_in j_out hne hio hmin hmin2 R_trim1 rfl hcase Z hZ hlo (not_lt.mp hD)
      exact ⟨j_in, hk.le, fun _ => hk⟩

end DualsmaleTOC

/-! ### Region FINAL -/

theorem Conjectures.Goldbach.DualsmaleTrimmedOuterCentroidAndHorocycle : ((∀ (N : ℕ) (μ : ℂ) (b : ℕ → ℂ), 2 ≤ N → b 0 = 1 → b 1 = μ → b N = 0 → Finset.sum (Finset.Ico 1 N) (fun l => ((l + 1 : ℕ) : ℂ) * (μ * b l - b (l + 1))) = (Finset.sum (Finset.range N) (fun l => b l)) - (1 - μ) * (Finset.sum (Finset.range N) (fun l => ((l + 1 : ℕ) : ℂ) * b l))) ∧ (∀ {d : ℕ}, ∀ (ζ : Fin (d - 1) → ℂ) (j_in j_out : Fin (d - 1)), (∀ j : Fin (d - 1), ζ j ≠ 0) → j_in ≠ j_out → (∀ j : Fin (d - 1), ‖ζ j_in‖ ≤ ‖ζ j‖) → (∀ j : Fin (d - 1), j ≠ j_in → ‖ζ j_out‖ ≤ ‖ζ j‖) → let R_trim1 : ℝ := ‖(1 / ((d - 2 : ℕ) : ℂ)) * Finset.sum (Finset.univ.erase j_in) (fun j => ((‖ζ j_out‖ : ℂ) / ζ j))‖; let cq := (fun (n : ℕ) (z : Fin n → ℂ) => ((n + 1 : ℕ) : ℂ) * ∫ t in (0 : ℝ)..1, Finset.prod Finset.univ (fun j : Fin n => (1 - (t : ℂ) * z j))); ((241 ≤ d ∧ (985 : ℝ) / 1000 ≤ R_trim1) ∨ (412 ≤ d ∧ (95 : ℝ) / 100 ≤ R_trim1)) → ∃ k : Fin (d - 1), (1 : ℝ) ≤ ‖cq (d - 1) (fun j => ζ k / ζ j)‖ ∧ ((∃ i j : Fin (d - 1), ζ i ≠ ζ j) → (1 : ℝ) < ‖cq (d - 1) (fun j => ζ k / ζ j)‖))) := by
  exact DualsmaleTOC.main
