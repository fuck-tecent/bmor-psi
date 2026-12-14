import Mathlib
import Conjectures.Goldbach.ContinuousParseval
import Conjectures.Goldbach.BlueSubpowerLinnikTripleDiagonalCount

/- Core -/
section

/-! Uniform short-range form of the first-moment reduction.
The argument follows the public LinnikTripleCenteredEnergy.lean by ranko-sama
(57de868b029435038cdb1efc946b5e09d7b17258), Section 1, ultimately from
Discussion 6763. Here the number of exponents is independent of the prime cutoff. -/

namespace GBLin
open scoped Classical BigOperators Topology Interval ComplexConjugate ENNReal
open Finset Filter MeasureTheory

noncomputable def pw (x : ℕ) : ℝ :=
  if Nat.Prime x then Real.log (x : ℝ) else 0

theorem pw_nonneg (x : ℕ) : 0 ≤ pw x := by
  unfold pw
  split_ifs
  · exact Real.log_natCast_nonneg x
  · exact le_refl 0

noncomputable def rr (L m : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 L, ∑ b ∈ Icc 1 L, ∑ c ∈ Icc 1 L,
    pw (m - (2 ^ a + 2 ^ b + 2 ^ c))

theorem card_odd_range (n : ℕ) : ((range (2 * n + 1)).filter Odd).card = n := by
  induction n with
  | zero => decide
  | succ k ih =>
    have e : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by ring
    have h1 : ¬ Odd (2 * k + 1 + 1) := by
      rw [Nat.not_odd_iff_even]
      exact ⟨k + 1, by ring⟩
    have h2 : Odd (2 * k + 1) := ⟨k, rfl⟩
    rw [e, range_add_one, range_add_one, filter_insert, filter_insert, ite_eq_right h1,
      ite_eq_left h2, card_insert_of_notMem, ih]
    simp

theorem theta_lower (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → (1 - η) * x - C ≤ Chebyshev.theta x := by
  have h := Chebyshev.tendsto_theta_div_atTop
  have hev : ∀ᶠ x in Filter.atTop, 1 - η < Chebyshev.theta x / x :=
    h.eventually (lt_mem_nhds (by linarith))
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max X 1, by positivity, fun x hx => ?_⟩
  have hm1 := le_max_right X 1
  have hmX := le_max_left X 1
  by_cases hxX : max X 1 ≤ x
  · have hx1 : 0 < x := by linarith
    have h1 := hX x (le_trans hmX hxX)
    rw [lt_div_iff₀ hx1] at h1
    linarith
  · rw [not_le] at hxX
    have h0 := Chebyshev.theta_nonneg x
    have h2 : (1 - η) * x ≤ x := by nlinarith
    linarith

theorem theta_sub_le (N s : ℕ) (hs : Even s) :
    Chebyshev.theta ((N - s : ℕ) : ℝ) - Real.log 2 ≤
      ∑ m ∈ (range (N + 1)).filter Odd, pw (m - s) := by
  have hθ : Chebyshev.theta ((N - s : ℕ) : ℝ) =
      ∑ p ∈ (Ioc 0 (N - s)).filter Nat.Prime, Real.log (p : ℝ) := by
    unfold Chebyshev.theta
    rw [Nat.floor_natCast]
  rw [hθ, ← sum_filter_add_sum_filter_not ((Ioc 0 (N - s)).filter Nat.Prime) (fun p => p = 2)]
  have hA : ∑ p ∈ ((Ioc 0 (N - s)).filter Nat.Prime).filter (fun p => p = 2), Real.log (p : ℝ)
      ≤ Real.log 2 := by
    have hsub : ((Ioc 0 (N - s)).filter Nat.Prime).filter (fun p => p = 2) ⊆ {2} := by
      intro p hp
      rw [mem_filter] at hp
      rw [mem_singleton]
      exact hp.2
    have := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => Real.log (p : ℝ)) hsub
      (fun p _ _ => Real.log_natCast_nonneg p)
    simpa using this
  have hB : ∑ p ∈ ((Ioc 0 (N - s)).filter Nat.Prime).filter (fun p => ¬ p = 2), Real.log (p : ℝ)
      ≤ ∑ m ∈ (range (N + 1)).filter Odd, pw (m - s) := by
    set T := ((Ioc 0 (N - s)).filter Nat.Prime).filter (fun p => ¬ p = 2) with hT
    have himg : ∑ p ∈ T, Real.log (p : ℝ) = ∑ m ∈ T.image (fun p => p + s), pw (m - s) := by
      rw [sum_image (fun x _ y _ hxy => by simpa using hxy)]
      refine sum_congr rfl (fun p hp => ?_)
      rw [hT, mem_filter, mem_filter] at hp
      rw [Nat.add_sub_cancel]
      unfold pw
      rw [ite_eq_left hp.1.2]
    rw [himg]
    apply sum_le_sum_of_subset_of_nonneg
    · intro m hm
      rw [mem_image] at hm
      obtain ⟨p, hp, rfl⟩ := hm
      rw [hT, mem_filter, mem_filter, mem_Ioc] at hp
      obtain ⟨⟨⟨hp0, hpN⟩, hpp⟩, hp2⟩ := hp
      rw [mem_filter, mem_range]
      refine ⟨by omega, ?_⟩
      exact (hpp.eq_two_or_odd'.resolve_left hp2).add_even hs
    · intro m _ _
      exact pw_nonneg _
  linarith

theorem triple_lower (η C : ℝ) (hη1 : η ≤ 1)
    (hC : ∀ x : ℝ, 0 ≤ x → (1 - η) * x - C ≤ Chebyshev.theta x) (N s : ℕ) (hs : Even s) :
    (1 - η) * ((N : ℝ) - s) - C - Real.log 2 ≤
      ∑ m ∈ (range (N + 1)).filter Odd, pw (m - s) := by
  have h1 := theta_sub_le N s hs
  have h2 := hC ((N - s : ℕ) : ℝ) (Nat.cast_nonneg _)
  have h3 : ((N : ℝ) - s) ≤ ((N - s : ℕ) : ℝ) := by
    rcases le_total s N with h | h
    · rw [Nat.cast_sub h]
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
      have : (N : ℝ) ≤ s := by exact_mod_cast h
      linarith
  have h4 : (1 - η) * ((N : ℝ) - s) ≤ (1 - η) * ((N - s : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left h3 (by linarith)
  linarith

theorem triple_sum_eq (I : Finset ℕ) (K B : ℝ) (f : ℕ → ℝ) :
    ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, (K - B * (f a + f b + f c)) =
      (I.card : ℝ) ^ 3 * K - 3 * B * (I.card : ℝ) ^ 2 * ∑ a ∈ I, f a := by
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_add_distrib]
  ring

theorem geom_le (L : ℕ) : ∑ a ∈ Icc 1 L, (2 : ℝ) ^ a ≤ 2 ^ (L + 1) := by
  induction L with
  | zero => simp
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega), pow_succ (2 : ℝ) (k + 1)]
    linarith

theorem first_moment_lower (ε₁ : ℝ) (hε₁ : 0 < ε₁) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ L : ℕ,
      (Nat.log 2 N)^3 ≤ L^4 → L ≤ Nat.log 2 N →
      (1 - ε₁) * (L : ℝ) ^ 3 * (N : ℝ) ≤
        ∑ m ∈ (range (N + 1)).filter Odd, rr L m := by
  set η : ℝ := min (ε₁ / 3) 1 with hη
  have hη0 : 0 < η := lt_min (by linarith) one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  have hη3 : η ≤ ε₁ / 3 := min_le_left _ _
  obtain ⟨C, hC0, hC⟩ := theta_lower η hη0
  set C' : ℝ := C + Real.log 2 with hC'
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hC'0 : 0 ≤ C' := by linarith
  obtain ⟨K1, hK1⟩ := exists_nat_ge (3 * C' / ε₁)
  obtain ⟨K2, hK2⟩ := exists_nat_ge (18 / ε₁)
  refine ⟨max (max K1 (2 ^ (K2^4))) 1, fun N hN L hmin hmax => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNK1 : K1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNK2 : 2 ^ (K2^4) ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hb : K2^4 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by norm_num) hNK2
  have hLK2 : K2 ≤ L := by
    by_contra! hlt
    have h1 : L^4 < K2^4 := Nat.pow_lt_pow_left hlt (by decide)
    have h2 : Nat.log 2 N ≤ (Nat.log 2 N)^3 := Nat.le_self_pow (by decide) _
    omega
  have h2L : (2 : ℝ) ^ L ≤ N := by
    have hh : (2 : ℕ) ^ L ≤ N :=
      (Nat.pow_le_pow_right (by decide) hmax).trans (Nat.pow_log_le_self 2 (by omega))
    exact_mod_cast hh
  have hswap : ∑ m ∈ (range (N + 1)).filter Odd, rr L m =
      ∑ a ∈ Icc 1 L, ∑ b ∈ Icc 1 L, ∑ c ∈ Icc 1 L,
        ∑ m ∈ (range (N + 1)).filter Odd, pw (m - (2 ^ a + 2 ^ b + 2 ^ c)) := by
    unfold rr
    rw [sum_comm]
    refine sum_congr rfl (fun a _ => ?_)
    rw [sum_comm]
    refine sum_congr rfl (fun b _ => ?_)
    rw [sum_comm]
  have hlow : ∑ a ∈ Icc 1 L, ∑ b ∈ Icc 1 L, ∑ c ∈ Icc 1 L,
        (((1 - η) * (N : ℝ) - C') - (1 - η) * ((2 : ℝ) ^ a + (2 : ℝ) ^ b + (2 : ℝ) ^ c)) ≤
      ∑ a ∈ Icc 1 L, ∑ b ∈ Icc 1 L, ∑ c ∈ Icc 1 L,
        ∑ m ∈ (range (N + 1)).filter Odd, pw (m - (2 ^ a + 2 ^ b + 2 ^ c)) := by
    apply sum_le_sum
    intro a ha
    apply sum_le_sum
    intro b hb
    apply sum_le_sum
    intro c hc
    rw [mem_Icc] at ha hb hc
    have hev : Even (2 ^ a + 2 ^ b + 2 ^ c) :=
      ((Nat.even_pow.mpr ⟨even_two, by omega⟩).add (Nat.even_pow.mpr ⟨even_two, by omega⟩)).add
        (Nat.even_pow.mpr ⟨even_two, by omega⟩)
    have := triple_lower η C hη1 hC N (2 ^ a + 2 ^ b + 2 ^ c) hev
    push_cast at this
    linarith
  rw [triple_sum_eq] at hlow
  rw [hswap]
  have hcard : ((Icc 1 L).card : ℝ) = L := by simp
  rw [hcard] at hlow
  have hG := geom_le L
  have hG0 : 0 ≤ ∑ a ∈ Icc 1 L, (2 : ℝ) ^ a := sum_nonneg (fun a _ => by positivity)
  have hG2 : ∑ a ∈ Icc 1 L, (2 : ℝ) ^ a ≤ 2 * N := by
    rw [pow_succ] at hG
    linarith
  have hNr : (K1 : ℝ) ≤ N := by exact_mod_cast hNK1
  have hLr : (K2 : ℝ) ≤ L := by exact_mod_cast hLK2
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNC : C' ≤ ε₁ / 3 * N := by
    have : 3 * C' / ε₁ ≤ N := le_trans hK1 hNr
    rw [div_le_iff₀ hε₁] at this
    linarith
  have hL18 : 6 ≤ ε₁ / 3 * L := by
    have : 18 / ε₁ ≤ L := le_trans hK2 hLr
    rw [div_le_iff₀ hε₁] at this
    linarith
  have e1 : C' * (L : ℝ) ^ 3 ≤ ε₁ / 3 * N * (L : ℝ) ^ 3 :=
    mul_le_mul_of_nonneg_right hNC (by positivity)
  have e2 : 6 * ((L : ℝ) ^ 2 * N) ≤ ε₁ / 3 * L * ((L : ℝ) ^ 2 * N) :=
    mul_le_mul_of_nonneg_right hL18 (by positivity)
  have e3 : 3 * (1 - η) * (L : ℝ) ^ 2 * ∑ a ∈ Icc 1 L, (2 : ℝ) ^ a ≤
      3 * 1 * (L : ℝ) ^ 2 * (2 * N) := by
    apply mul_le_mul _ hG2 hG0 (by positivity)
    have : (1 - η) ≤ 1 := by linarith
    have : 0 ≤ (L : ℝ) ^ 2 := by positivity
    nlinarith
  have e4 : (1 - ε₁ / 3) * (L : ℝ) ^ 3 * N ≤ (1 - η) * (L : ℝ) ^ 3 * N := by
    apply mul_le_mul_of_nonneg_right _ hN0
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith
  nlinarith

theorem sq_expand (M : Finset ℕ) (r : ℕ → ℝ) (μ : ℝ) :
    ∑ m ∈ M, (r m - μ) ^ 2 =
      ∑ m ∈ M, r m ^ 2 - 2 * μ * ∑ m ∈ M, r m + (M.card : ℝ) * μ ^ 2 := by
  have h : ∀ m ∈ M, (r m - μ) ^ 2 = r m ^ 2 - 2 * μ * r m + μ ^ 2 := fun m _ => by ring
  rw [sum_congr rfl h, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]


end GBLin

end

/- Parseval -/
section

/-! Uniform Parseval bridge for two independent cutoffs. Adapted from the
full-length proof of LinnikTripleCenteredEnergy.lean, §1 by ranko-sama
(57de868b029435038cdb1efc946b5e09d7b17258), using ContinuousParseval. -/

namespace GBLin
open scoped Classical BigOperators Topology Interval ComplexConjugate ENNReal
open Finset Filter MeasureTheory

noncomputable def ph (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

theorem ph_add (x y : ℝ) : ph (x + y) = ph x * ph y := by
  unfold ph
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

noncomputable def Sp (N : ℕ) (t : ℝ) : ℂ :=
  ∑ p ∈ range (N + 1), (pw p : ℂ) * ph ((p : ℝ) * t)

noncomputable def G2 (L : ℕ) (t : ℝ) : ℂ :=
  ∑ a ∈ Icc 1 L, ph (((2 ^ a : ℕ) : ℝ) * t)

noncomputable def coef (N L k : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 L, ∑ b ∈ Icc 1 L, ∑ c ∈ Icc 1 L,
    ∑ p ∈ range (N + 1), if p + (2 ^ a + 2 ^ b + 2 ^ c) = k then pw p else 0

def degB (N L : ℕ) : ℕ := N + 3 * 2 ^ L

theorem inner_eq (N m s : ℕ) (hm : m ≤ N) :
    ∑ p ∈ range (N + 1), (if p + s = m then pw p else 0) = pw (m - s) := by
  rw [sum_eq_single (m - s)]
  · by_cases h : m - s + s = m
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      have h0 : m - s = 0 := by omega
      rw [h0]
      unfold pw
      rw [ite_eq_right Nat.not_prime_zero]
  · intro p _ hp
    have h : ¬ p + s = m := by omega
    rw [ite_eq_right h]
  · intro h
    exfalso
    apply h
    rw [mem_range]
    omega

theorem coef_eq (N L m : ℕ) (hm : m ≤ N) : coef N L m = rr L m := by
  unfold coef rr
  refine sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => sum_congr rfl (fun c _ => ?_)))
  exact inner_eq N m _ hm

theorem cube_sum (I : Finset ℕ) (g : ℕ → ℂ) :
    (∑ a ∈ I, g a) ^ 3 = ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, g a * g b * g c := by
  rw [pow_three', sum_mul_sum, sum_mul]
  refine sum_congr rfl (fun a _ => ?_)
  rw [sum_mul]
  refine sum_congr rfl (fun b _ => ?_)
  rw [mul_sum]

theorem SG_eq (N L : ℕ) (t : ℝ) :
    Sp N t * G2 L t ^ 3 = ∑ k ∈ range (degB N L + 1), (coef N L k : ℂ) * ph ((k : ℝ) * t) := by
  have hX : ∑ k ∈ range (degB N L + 1), (coef N L k : ℂ) * ph ((k : ℝ) * t) =
      ∑ a ∈ Icc 1 L, ∑ b ∈ Icc 1 L, ∑ c ∈ Icc 1 L,
        ∑ p ∈ range (N + 1), (pw p : ℂ) * ph (((p + (2 ^ a + 2 ^ b + 2 ^ c) : ℕ) : ℝ) * t) := by
    unfold coef
    simp only [Complex.ofReal_sum, apply_ite (fun x : ℝ => (x : ℂ)), Complex.ofReal_zero, sum_mul,
      ite_mul, zero_mul]
    rw [sum_comm]
    refine sum_congr rfl (fun a ha => ?_)
    rw [sum_comm]
    refine sum_congr rfl (fun b hb => ?_)
    rw [sum_comm]
    refine sum_congr rfl (fun c hc => ?_)
    rw [sum_comm]
    refine sum_congr rfl (fun p hp => ?_)
    rw [sum_ite_eq, ite_eq_left]
    rw [mem_Icc] at ha hb hc
    rw [mem_range] at hp ⊢
    have h1 : 2 ^ a ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) ha.2
    have h2 : 2 ^ b ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hb.2
    have h3 : 2 ^ c ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hc.2
    unfold degB
    omega
  unfold G2
  rw [hX, cube_sum, mul_sum]
  refine sum_congr rfl (fun a _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun b _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun c _ => ?_)
  unfold Sp
  rw [sum_mul]
  refine sum_congr rfl (fun p _ => ?_)
  have e : (((p + (2 ^ a + 2 ^ b + 2 ^ c) : ℕ) : ℝ) * t) =
      (p : ℝ) * t + ((2 ^ a : ℕ) : ℝ) * t + ((2 ^ b : ℕ) : ℝ) * t + ((2 ^ c : ℕ) : ℝ) * t := by
    push_cast
    ring
  rw [e, ph_add, ph_add, ph_add]
  ring

theorem parseval_bridge (N L : ℕ) :
    ∑ m ∈ (range (N + 1)).filter Odd, rr L m ^ 2 ≤
      ∫ t in (0 : ℝ)..1, ‖Sp N t * G2 L t ^ 3‖ ^ 2 := by
  have hP : ∀ (n : ℕ) (w : ℕ → ℝ),
      ∫ t in (0 : ℝ)..1, ‖∑ k ∈ range (n + 1), (w k : ℂ) * ph ((k : ℝ) * t)‖ ^ 2 =
        ∑ k ∈ range (n + 1), (w k) ^ 2 := Conjectures.Goldbach.ContinuousParseval
  have hI : ∫ t in (0 : ℝ)..1, ‖Sp N t * G2 L t ^ 3‖ ^ 2 =
      ∑ k ∈ range (degB N L + 1), (coef N L k) ^ 2 := by
    rw [← hP]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    simp only [SG_eq]
  rw [hI]
  have hc : ∑ m ∈ (range (N + 1)).filter Odd, rr L m ^ 2 =
      ∑ m ∈ (range (N + 1)).filter Odd, coef N L m ^ 2 := by
    refine sum_congr rfl (fun m hm => ?_)
    rw [mem_filter, mem_range] at hm
    rw [coef_eq N L m (by omega)]
  rw [hc]
  apply sum_le_sum_of_subset_of_nonneg
  · intro m hm
    rw [mem_filter, mem_range] at hm
    rw [mem_range]
    unfold degB
    omega
  · intro k _ _
    exact sq_nonneg _

end GBLin

end

/- Center -/
section

/-! Physical-space compression of the variance. The square expansion is
based on LinnikTripleCenteredEnergy.lean by ranko-sama (57de868b029435038cdb1efc946b5e09d7b17258).
All lengths share a single cutoff. -/

namespace GBLin
open scoped Classical BigOperators Topology
open Finset Filter

noncomputable def mass (N L : ℕ) : ℝ :=
  ∑ m ∈ (range (N + 1)).filter Odd, rr L m ^ 2

noncomputable def fluct (N L : ℕ) : ℝ :=
  ∑ m ∈ (range (N + 1)).filter Odd, (rr L m - 2 * (L : ℝ)^3)^2

def admissible (N L : ℕ) : Prop :=
  (Nat.log 2 N)^3 ≤ L^4 ∧ L ≤ Nat.log 2 N

theorem centered (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ L : ℕ, admissible N L →
      mass N L ≤ (2 - ε) * 2 * (N : ℝ) * (L : ℝ)^6 →
      fluct N L ≤ (1 - ε / 2) * 2 * (N : ℝ) * (L : ℝ)^6 := by
  obtain ⟨N₀, h₀⟩ := first_moment_lower (ε / 4) (by linarith)
  filter_upwards [eventually_ge_atTop N₀] with N hN hev L hL h₂
  have h₁ := h₀ N hN L hL.1 hL.2
  obtain ⟨n, hn⟩ := hev
  unfold fluct
  rw [sq_expand]
  have hcard : (((range (N + 1)).filter Odd).card : ℝ) = n := by
    have e : N = 2 * n := by omega
    rw [e, card_odd_range]
  rw [hcard]
  have hNn : (N : ℝ) = 2 * n := by rw [hn]; push_cast; ring
  have h₃ : 2 * (2 * (L : ℝ)^3) * ((1 - ε / 4) * (L : ℝ)^3 * N) ≤
      2 * (2 * (L : ℝ)^3) * ∑ m ∈ (range (N + 1)).filter Odd, rr L m :=
    mul_le_mul_of_nonneg_left h₁ (by positivity)
  unfold mass at h₂
  rw [hNn] at h₂ h₃ ⊢
  linarith

lemma rr_nonneg (L m : ℕ) : 0 ≤ rr L m :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => pw_nonneg _

theorem rr_mono {L K : ℕ} (h : L ≤ K) (m : ℕ) : rr L m ≤ rr K m := by
  have sub : Icc 1 L ⊆ Icc 1 K := Icc_subset_Icc_right h
  have ext (f g : ℕ → ℝ) (hf : ∀ i, f i ≤ g i) (hg : ∀ i, 0 ≤ g i) :
      ∑ i ∈ Icc 1 L, f i ≤ ∑ i ∈ Icc 1 K, g i :=
    (sum_le_sum fun i _ => hf i).trans (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => hg i))
  unfold rr
  refine ext _ _ (fun _ => ext _ _ (fun _ => ext _ _ (fun _ => le_rfl) (fun _ => pw_nonneg _))
    (fun _ => sum_nonneg fun _ _ => pw_nonneg _)) ?_
  exact fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => pw_nonneg _

theorem mass_mono {L K : ℕ} (h : L ≤ K) (N : ℕ) : mass N L ≤ mass N K :=
  sum_le_sum fun m _ => pow_le_pow_left₀ (rr_nonneg L m) (rr_mono h m) 2

theorem near_transfer {N L B : ℕ} (h : L ≤ B) (ht : 9999 * B ≤ 10000 * L)
    (h₂ : mass N B ≤ (2 - 1 / 200) * 2 * (N : ℝ) * (B : ℝ)^6) :
    mass N L ≤ (2 - 1 / 500) * 2 * (N : ℝ) * (L : ℝ)^6 := by
  have ht' : 9999 * (B : ℝ) ≤ 10000 * (L : ℝ) := by exact_mod_cast ht
  have hh : (9999 / 10000) * (B : ℝ) ≤ (L : ℝ) := by linarith
  calc
    _ ≤ _ := (mass_mono h N).trans h₂
    _ ≤ (2 - 1 / 500) * 2 * (N : ℝ) * ((9999 / 10000) * (B : ℝ))^6 := by
      linarith [show 0 ≤ (N : ℝ) * (B : ℝ)^6 by positivity]
    _ ≤ _ := by gcongr

end GBLin

end

/- Edge -/
section

/-!
Quantitative comparison of the full integral with the odd-target energy.
The omitted frequencies lie at the right endpoint, or come from the prime 2.
Neither the prime number theorem nor estimates for prime pairs enter this step.
-/

namespace GBLin
open Finset MeasureTheory
open scoped Classical Topology Interval

noncomputable def energy (N L : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ‖Sp N t * G2 L t ^ 3‖ ^ 2

theorem energy_coeff (N L : ℕ) :
    energy N L = ∑ m ∈ range (degB N L + 1), coef N L m ^ 2 := by
  have hP : ∀ (n : ℕ) (w : ℕ → ℝ),
      ∫ t in (0 : ℝ)..1, ‖∑ k ∈ range (n + 1), (w k : ℂ) * ph ((k : ℝ) * t)‖ ^ 2 =
        ∑ k ∈ range (n + 1), (w k) ^ 2 := Conjectures.Goldbach.ContinuousParseval
  rw [energy, ← hP]
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  simp only [SG_eq]

private theorem edge_row_le (N m s : ℕ) :
    ∑ p ∈ range (N + 1), (if p + s = m then pw p else 0) ≤ Real.log N := by
  by_cases h : m - s ≤ N
  · rw [sum_eq_single_of_mem (m - s) (mem_range.mpr (by omega))]
    · split_ifs
      · unfold pw
        split_ifs with hp
        · exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast h)
        · exact Real.log_natCast_nonneg _
      · exact Real.log_natCast_nonneg _
    · intro p _ hp
      rw [ite_eq_right (by omega)]
  · refine (le_of_eq (sum_eq_zero fun p hp => ?_)).trans (Real.log_natCast_nonneg N)
    rw [mem_range] at hp
    rw [ite_eq_right (by omega)]

private theorem edge_coef_bd (N L m : ℕ) :
    coef N L m ^ 2 ≤ (L : ℝ)^6 * (Real.log N)^2 := by
  have hn : 0 ≤ coef N L m := by
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => ite_nonneg (pw_nonneg _) le_rfl
  have hu : coef N L m ≤ (L : ℝ)^3 * Real.log N := by
    refine (sum_le_sum (s := Icc 1 L) fun a _ => sum_le_sum (s := Icc 1 L)
      fun b _ => sum_le_sum (s := Icc 1 L) fun c _ =>
        edge_row_le N m (2^a + 2^b + 2^c)).trans ?_
    simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    exact le_of_eq (by ring)
  simpa only [mul_pow, ← pow_mul] using pow_le_pow_left₀ hn hu 2

private theorem edge_even_zero {N L m : ℕ} (h : ¬Odd m) (ht : 3 * 2 ^ L + 2 < m) :
    coef N L m = 0 := by
  refine sum_eq_zero fun a ha => sum_eq_zero fun b hb =>
    sum_eq_zero fun c hc => sum_eq_zero fun p _ => ?_
  rw [mem_Icc] at ha hb hc
  have ha' := Nat.pow_le_pow_right (by decide : 0 < 2) ha.2
  have hb' := Nat.pow_le_pow_right (by decide : 0 < 2) hb.2
  have hc' := Nat.pow_le_pow_right (by decide : 0 < 2) hc.2
  unfold pw
  split_ifs with he hp
  · exfalso
    apply h
    rw [← he]
    exact (hp.eq_two_or_odd'.resolve_left (by omega)).add_even
      (((even_two.pow_of_ne_zero (by omega : a ≠ 0)).add
        (even_two.pow_of_ne_zero (by omega : b ≠ 0))).add
        (even_two.pow_of_ne_zero (by omega : c ≠ 0)))
  all_goals rfl

theorem energy_le_mass_edge (N L : ℕ) :
    energy N L ≤ mass N L + 9 * (2 : ℝ)^L * (Real.log N)^2 * (L : ℝ)^6 := by
  let O := (range (N + 1)).filter Odd
  let T := range (degB N L + 1)
  let J := range (3 * 2 ^ L + 3) ∪ Ioc N (degB N L)
  have hOT : O ⊆ T := by
    intro m hm
    simp only [O, T, mem_filter, mem_range, degB] at hm ⊢
    omega
  have hO : mass N L = ∑ m ∈ O, coef N L m ^ 2 := by
    refine sum_congr rfl (fun m hm => ?_)
    rw [mem_filter, mem_range] at hm
    rw [coef_eq N L m (by omega)]
  have hJ : J.card ≤ 9 * 2^L := by
    apply (card_union_le _ _).trans
    rw [card_range, Nat.card_Ioc, degB]
    have := pow_pos (show 0 < (2 : ℕ) by decide) L
    omega
  rw [energy_coeff, hO, ← sum_sdiff hOT]
  rw [add_comm (∑ _ ∈ T \ O, _)]
  apply add_le_add_right
  have hsub : ∑ m ∈ T \ O, coef N L m ^ 2 =
      ∑ m ∈ (T \ O) ∩ J, coef N L m ^ 2 := by
    symm
    apply sum_subset inter_subset_left
    intro m hm hj
    have hj' : m ∉ J := fun h => hj (mem_inter.mpr ⟨hm,h⟩)
    simp only [T,O,mem_sdiff, mem_filter, mem_range] at hm
    simp only [J,mem_union,mem_range,mem_Ioc] at hj'
    rw [edge_even_zero (fun h => hm.2 ⟨by omega, h⟩) (by omega), zero_pow (by decide : 2 ≠ 0)]
  rw [hsub]
  calc
    _ ≤ ∑ _m ∈ J, (L : ℝ)^6 * (Real.log N)^2 :=
      (sum_le_sum (fun m _ => edge_coef_bd N L m)).trans
        (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => by positivity))
    _ = (J.card : ℝ) * ((L : ℝ)^6 * (Real.log N)^2) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 9 * (2 : ℝ)^L * ((L : ℝ)^6 * (Real.log N)^2) := by
      gcongr
      exact_mod_cast hJ
    _ = _ := by ring

end GBLin

end

/- EdgeDecay -/
section

/-! The support error is uniformly negligible for any fixed fractional
gap between the cutoff and the full binary length. -/

namespace GBLin
open Filter
open scoped Topology

theorem log_height_le {N : ℕ} (hN : 2 ≤ N) :
    Real.log N ≤ 2 * (Nat.log 2 N : ℝ) := by
  have hb : (1 : ℝ) ≤ (Nat.log 2 N : ℝ) := by
    exact_mod_cast (show 1 ≤ Nat.log 2 N from Nat.le_log_of_pow_le (by decide) hN)
  have hlt : (N : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 N + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  have hl := Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) hlt
  rw [Real.log_pow] at hl
  have htwo : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hc := mul_le_mul_of_nonneg_left htwo
    (Nat.cast_nonneg (α := ℝ) (Nat.log 2 N + 1))
  push_cast at hl hc
  linarith

theorem edge_decay (D : ℕ) (hd : 0 < D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ L : ℕ, D * L + Nat.log 2 N ≤ D * Nat.log 2 N →
      9 * (2 : ℝ)^L * (Real.log N)^2 ≤ ε * N := by
  have hsmall := (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2)).eventually
    (gt_mem_nhds (show 0 < ε / (36 * (D : ℝ)^2) by positivity))
  obtain ⟨K, hK⟩ := eventually_atTop.mp hsmall
  filter_upwards [eventually_ge_atTop (2 ^ (D*K)), eventually_ge_atTop (2 : ℕ)]
    with N hNK hN L hL
  let b := Nat.log 2 N
  change D * L + b ≤ D * b at hL
  have hLb : L ≤ b := by
    exact le_of_mul_le_mul_left (le_trans (Nat.le_add_right _ _) hL) hd
  let k := b - L
  have hbk : b ≤ D * k := by
    unfold k
    rw [Nat.mul_sub]
    omega
  have hKk : K ≤ k :=
    le_of_mul_le_mul_left ((Nat.le_log_of_pow_le (by decide) hNK).trans hbk) hd
  have hs := (div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)
    (by positivity : (0 : ℝ) < 36 * (D : ℝ)^2)).mp (hK k hKk)
  have hpow : (2 : ℝ)^L * 2^k ≤ N := by
    rw [← pow_add, show L + k = b by unfold k; omega]
    exact_mod_cast Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
  calc
    _ ≤ 9 * (2 : ℝ)^L * (2 * ((D : ℝ) * k))^2 := by
      have hlog := Real.log_natCast_nonneg N
      gcongr
      exact (log_height_le hN).trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hbk) (by norm_num))
    _ = (2 : ℝ)^L * ((k : ℝ)^2 * (36 * (D : ℝ)^2)) := by ring
    _ ≤ (2 : ℝ)^L * (ε * 2^k) := mul_le_mul_of_nonneg_left hs.le (by positivity)
    _ = ε * ((2 : ℝ)^L * 2^k) := by ring
    _ ≤ _ := by gcongr

theorem energy_le_mass_short {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ L : ℕ, 10000 * L ≤ 9999 * Nat.log 2 N →
      energy N L ≤ mass N L + ε * N * (L : ℝ)^6 := by
  filter_upwards [edge_decay 10000 (by decide) hε] with N h L hL
  exact (energy_le_mass_edge N L).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (h L (by omega)) (by positivity)) _)

end GBLin

end

/- PairSpace -/
section

namespace GBLin
open Finset
open scoped Classical

def indices (L : ℕ) := Fintype.piFinset (fun _ : Fin 3 => Icc 1 L)
def offset (a : Fin 3 → ℕ) := ∑ i, (2 : ℕ)^(a i)
def ties (L : ℕ) :=
  ((indices L).product (indices L)).filter (fun z => offset z.1 = offset z.2)
def distinctPairs (L : ℕ) :=
  ((indices L).product (indices L)).filter (fun z => offset z.1 ≠ offset z.2)
noncomputable def pairTerm (N : ℕ) (z : (Fin 3 → ℕ) × (Fin 3 → ℕ)) : ℝ :=
  ∑ m ∈ (range (N + 1)).filter Odd, pw (m - offset z.1) * pw (m - offset z.2)
noncomputable def tieMass (N L : ℕ) : ℝ :=
  ∑ z ∈ ties L, pairTerm N z
noncomputable def diffMass (N L : ℕ) : ℝ :=
  ∑ z ∈ distinctPairs L, pairTerm N z

end GBLin

end

/- PairSplit -/
section

/-! Reindexing the triple sum over `Fin 3 → ℕ` and partitioning the expanded
second moment into tied and distinct offset pairs. -/

namespace GBLin
open Finset
open scoped Classical

theorem rr_indices (L m : ℕ) : rr L m = ∑ a ∈ indices L, pw (m - offset a) := by
  have htriple :
      rr L m =
        ∑ x ∈ (Icc 1 L) ×ˢ ((Icc 1 L) ×ˢ (Icc 1 L)),
          pw (m - (2 ^ x.1 + 2 ^ x.2.1 + 2 ^ x.2.2)) := by
    unfold rr
    rw [sum_product]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_product]
  rw [htriple]
  symm
  refine sum_bij (fun a _ => (a 0, (a 1, a 2))) ?_ ?_ ?_ ?_
  · intro a ha
    rw [indices, Fintype.mem_piFinset] at ha
    exact mem_product.mpr ⟨ha 0, mem_product.mpr ⟨ha 1, ha 2⟩⟩
  · intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    funext i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  · intro x hx
    rcases mem_product.mp hx with ⟨hx0, hx12⟩
    rcases mem_product.mp hx12 with ⟨hx1, hx2⟩
    refine ⟨![x.1, x.2.1, x.2.2], ?_, ?_⟩
    · rw [indices, Fintype.mem_piFinset]
      intro i
      fin_cases i
      · simpa using hx0
      · simpa using hx1
      · simpa using hx2
    · simp
  · intro a _
    rw [offset, Fin.sum_univ_three]

theorem mass_split (N L : ℕ) : mass N L = tieMass N L + diffMass N L := by
  calc
    mass N L
        = ∑ m ∈ (range (N + 1)).filter Odd,
            (∑ a ∈ indices L, pw (m - offset a)) ^ 2 := by
          unfold mass
          refine sum_congr rfl fun m _ => ?_
          rw [rr_indices]
    _ = ∑ m ∈ (range (N + 1)).filter Odd,
          ∑ z ∈ (indices L).product (indices L),
            pw (m - offset z.1) * pw (m - offset z.2) := by
          refine sum_congr rfl fun m _ => ?_
          rw [sq, sum_mul_sum, product_eq_sprod, sum_product]
    _ = ∑ z ∈ (indices L).product (indices L), pairTerm N z := by
          rw [sum_comm]
          rfl
    _ = tieMass N L + diffMass N L := by
          rw [tieMass, diffMass, ties, distinctPairs,
            sum_filter_add_sum_filter_not ((indices L).product (indices L))
              (fun z => offset z.1 = offset z.2)]

end GBLin

end

/- TieBound -/
section

/-! Diagonal tie-mass bound for the subpower Linnik triple variance.
Adapted from BlueLinnikSubpowerDiagonalPrimeMass.lean using the combinatorics
bound from BlueSubpowerLinnikTripleDiagonalCount.lean. -/

namespace GBLin
open Finset
open scoped Classical BigOperators

private lemma tie_card_odd_le (N : ℕ) : ((range (N + 1)).filter Odd).card ≤ N := by
  calc ((range (N + 1)).filter Odd).card
      ≤ (Icc 1 N).card := card_le_card fun m hm => by
        rw [mem_filter, mem_range] at hm
        obtain ⟨_, _k, _⟩ := hm
        rw [mem_Icc]
        omega
    _ = N := by simp

private lemma tie_pw_le_log {N t : ℕ} (hN : 1 ≤ N) (ht : t ≤ N) :
    pw t ≤ Real.log (N : ℝ) := by
  unfold pw
  by_cases hp : Nat.Prime t
  · rw [ite_eq_left hp]
    exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast ht)
  · rw [ite_eq_right hp]
    exact Real.log_nonneg (by exact_mod_cast hN)

private lemma tie_pairTerm_le {N : ℕ} (hN : 1 ≤ N) (z : (Fin 3 → ℕ) × (Fin 3 → ℕ)) :
    pairTerm N z ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  calc pairTerm N z
      ≤ ∑ _m ∈ (range (N + 1)).filter Odd, (Real.log (N : ℝ)) ^ 2 := by
        unfold pairTerm
        refine sum_le_sum fun m hm => ?_
        rw [mem_filter, mem_range] at hm
        rw [sq]
        exact mul_le_mul (tie_pw_le_log hN (by omega)) (tie_pw_le_log hN (by omega))
          (pw_nonneg _) (Real.log_nonneg (by exact_mod_cast hN))
    _ = (((range (N + 1)).filter Odd).card : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast tie_card_odd_le N) (sq_nonneg _)

private lemma tie_card_le (L : ℕ) : (ties L).card ≤ 18 * L ^ 3 := by
  refine (le_of_eq ?_).trans (Conjectures.Goldbach.BlueSubpowerLinnikTripleDiagonalCount L)
  congr 1

theorem tie_bound {N L : ℕ} (hN : 1 ≤ N) :
    tieMass N L ≤ 18 * (L : ℝ)^3 * (N : ℝ) * (Real.log (N : ℝ))^2 := by
  have hcard : ((ties L).card : ℝ) ≤ 18 * (L : ℝ) ^ 3 := by
    exact_mod_cast tie_card_le L
  calc tieMass N L
      ≤ ∑ _z ∈ ties L, (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
        unfold tieMass
        exact sum_le_sum fun z _ => tie_pairTerm_le hN z
    _ = ((ties L).card : ℝ) * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (18 * (L : ℝ) ^ 3) * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
        exact mul_le_mul_of_nonneg_right hcard (mul_nonneg (Nat.cast_nonneg N) (sq_nonneg _))
    _ = 18 * (L : ℝ)^3 * (N : ℝ) * (Real.log (N : ℝ))^2 := by
        ring

end GBLin

end

/- TieDecay -/
section

/-! Asymptotic decay of the tie-mass upper bound for admissible `(N, L)`.
Uses the `K^4 ≤ Nat.log 2 N` threshold pattern from `Core.lean`. -/

namespace GBLin
open Filter

theorem tie_decay {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ L : ℕ, admissible N L →
      18 * (L : ℝ)^3 * (N : ℝ) * (Real.log (N : ℝ))^2 ≤ ε * (N : ℝ) * (L : ℝ)^6 := by
  obtain ⟨K, hK⟩ := exists_nat_ge ((72 : ℝ)^3 / ε^3)
  rw [eventually_atTop]
  refine ⟨max 2 (2 ^ (K ^ 4)), fun N hN L hL => ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hNK : 2 ^ (K ^ 4) ≤ N := le_trans (le_max_right _ _) hN
  set b : ℕ := Nat.log 2 N
  have hb1 : 1 ≤ b := Nat.le_log_of_pow_le (by decide) (by omega)
  have hKb : K ^ 4 ≤ b := Nat.le_log_of_pow_le (by decide) hNK
  have hb3 : b ^ 3 ≤ L ^ 4 := hL.1
  have hKL : K ≤ L := by
    by_contra! hlt
    have h1 : L ^ 4 < K ^ 4 := Nat.pow_lt_pow_left hlt (by decide)
    have h2 : b ≤ b ^ 3 := Nat.le_self_pow (by decide) b
    omega
  have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hlog_le : Real.log (N : ℝ) ≤ 2 * (b : ℝ) := by
    have hNlt : N < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by decide) N
    have hNle : (N : ℝ) ≤ (2 : ℝ) ^ (b + 1) := by
      exact_mod_cast le_of_lt hNlt
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      exact_mod_cast (by omega : 0 < N)
    have h1 : Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ (b + 1)) :=
      Real.log_le_log hNpos hNle
    rw [Real.log_pow] at h1
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hb1r : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
    have hbp : (0 : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : ((b + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((b + 1 : ℕ) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hlog2 hbp
    push_cast at h1 h2
    linarith
  have hlog_sq : (Real.log (N : ℝ)) ^ 2 ≤ 4 * (b : ℝ) ^ 2 := by
    calc
      (Real.log (N : ℝ)) ^ 2 ≤ (2 * (b : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hlog_nonneg hlog_le 2
      _ = 4 * (b : ℝ) ^ 2 := by ring
  have hb6L8 : (b : ℝ) ^ 6 ≤ (L : ℝ) ^ 8 := by
    have hnat : b ^ 6 ≤ L ^ 8 := by
      have hsq : (b ^ 3) ^ 2 ≤ (L ^ 4) ^ 2 := Nat.pow_le_pow_left hb3 2
      simpa [← pow_mul] using hsq
    exact_mod_cast hnat
  have h72L : (72 : ℝ) ^ 3 ≤ ε ^ 3 * (L : ℝ) := by
    have hKLr : (K : ℝ) ≤ (L : ℝ) := by exact_mod_cast hKL
    have hdiv : (72 : ℝ) ^ 3 / ε ^ 3 ≤ (L : ℝ) := le_trans hK hKLr
    have hε3 : 0 < ε ^ 3 := pow_pos hε 3
    rw [div_le_iff₀ hε3] at hdiv
    linarith
  have hcube : (72 * (b : ℝ) ^ 2) ^ 3 ≤ (ε * (L : ℝ) ^ 3) ^ 3 := by
    have h1 : (72 : ℝ) ^ 3 * (b : ℝ) ^ 6 ≤ (72 : ℝ) ^ 3 * (L : ℝ) ^ 8 :=
      mul_le_mul_of_nonneg_left hb6L8 (by positivity)
    have h2 : (72 : ℝ) ^ 3 * (L : ℝ) ^ 8 ≤ (ε ^ 3 * (L : ℝ)) * (L : ℝ) ^ 8 :=
      mul_le_mul_of_nonneg_right h72L (by positivity)
    calc
      (72 * (b : ℝ) ^ 2) ^ 3 = (72 : ℝ) ^ 3 * (b : ℝ) ^ 6 := by ring
      _ ≤ (72 : ℝ) ^ 3 * (L : ℝ) ^ 8 := h1
      _ ≤ (ε ^ 3 * (L : ℝ)) * (L : ℝ) ^ 8 := h2
      _ = (ε * (L : ℝ) ^ 3) ^ 3 := by ring
  have h72b2 : 72 * (b : ℝ) ^ 2 ≤ ε * (L : ℝ) ^ 3 := by
    by_contra! hlt
    have hpow : (ε * (L : ℝ) ^ 3) ^ 3 < (72 * (b : ℝ) ^ 2) ^ 3 :=
      pow_lt_pow_left₀ hlt (by positivity) (by decide)
    linarith
  have hmain : 18 * (Real.log (N : ℝ)) ^ 2 ≤ ε * (L : ℝ) ^ 3 := by linarith
  calc
    18 * (L : ℝ) ^ 3 * (N : ℝ) * (Real.log (N : ℝ)) ^ 2
        = 18 * (Real.log (N : ℝ)) ^ 2 * ((N : ℝ) * (L : ℝ) ^ 3) := by ring
    _ ≤ ε * (L : ℝ) ^ 3 * ((N : ℝ) * (L : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_right hmain (by positivity)
    _ = ε * (N : ℝ) * (L : ℝ) ^ 6 := by ring

end GBLin

end

/- MassUpper -/
section

/-! Uniform first-moment upper bound for the shifted prime-weight representation function.
Converse direction of the first-moment reduction in Core.lean, adapted from
LinnikTripleCenteredEnergy.lean by ranko-sama (57de868b029435038cdb1efc946b5e09d7b17258),
Section 1 (Discussion 6763). -/

namespace GBLin
open scoped Classical BigOperators
open Filter Finset

private lemma pw_zero : pw 0 = 0 := by
  unfold pw
  exact ite_eq_right Nat.not_prime_zero

private lemma pw_sub_eq_zero {m s : ℕ} (h : m ≤ s) : pw (m - s) = 0 := by
  rw [Nat.sub_eq_zero_of_le h, pw_zero]

private lemma sum_pw_range_eq_theta (K : ℕ) :
    ∑ p ∈ range (K + 1), pw p = Chebyshev.theta (K : ℝ) := by
  unfold pw Chebyshev.theta
  rw [Nat.floor_natCast, ← sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [mem_filter, mem_range, mem_Ioc]
  constructor
  · rintro ⟨hpK, hpp⟩
    exact ⟨⟨hpp.pos, by omega⟩, hpp⟩
  · rintro ⟨⟨_, hpK⟩, hpp⟩
    exact ⟨by omega, hpp⟩

private lemma sum_odd_pw_sub_le_theta (N s : ℕ) :
    ∑ m ∈ (range (N + 1)).filter Odd, pw (m - s) ≤ Chebyshev.theta (N : ℝ) := by
  have hsub : ∑ m ∈ (range (N + 1)).filter Odd, pw (m - s) ≤
      ∑ m ∈ range (N + 1), pw (m - s) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => pw_nonneg _)
  refine hsub.trans ?_
  by_cases hs : s ≤ N
  · have hsplit : N + 1 = s + (N - s + 1) := by omega
    rw [hsplit, sum_range_add]
    have hzero : ∑ m ∈ range s, pw (m - s) = 0 := by
      refine sum_eq_zero (fun m hm => ?_)
      rw [mem_range] at hm
      exact pw_sub_eq_zero (by omega)
    have hshift : ∑ p ∈ range (N - s + 1), pw (s + p - s) =
        ∑ p ∈ range (N - s + 1), pw p :=
      sum_congr rfl (fun p _ => by rw [Nat.add_sub_cancel_left])
    rw [hzero, zero_add, hshift]
    have hmono : ∑ p ∈ range (N - s + 1), pw p ≤ ∑ p ∈ range (N + 1), pw p :=
      sum_le_sum_of_subset_of_nonneg
        (fun p hp => by
          rw [mem_range] at hp ⊢
          omega)
        (fun _ _ _ => pw_nonneg _)
    exact hmono.trans (le_of_eq (sum_pw_range_eq_theta N))
  · have hzero : ∑ m ∈ range (N + 1), pw (m - s) = 0 := by
      refine sum_eq_zero (fun m hm => ?_)
      rw [mem_range] at hm
      exact pw_sub_eq_zero (by omega)
    rw [hzero]
    exact Chebyshev.theta_nonneg (N : ℝ)

theorem first_moment_upper {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ L : ℕ,
      (∑ m ∈ (range (N + 1)).filter Odd, rr L m) ≤ (1 + ε) * (L : ℝ)^3 * N := by
  have hev : ∀ᶠ x : ℝ in atTop, Chebyshev.theta x / x < 1 + ε :=
    Chebyshev.tendsto_theta_div_atTop.eventually (gt_mem_nhds (by linarith))
  obtain ⟨X, hX⟩ := eventually_atTop.mp hev
  obtain ⟨K, hK⟩ := exists_nat_ge (max X 1)
  filter_upwards [eventually_ge_atTop (max K 1)] with N hN L
  have hN1 : 1 ≤ N := (le_max_right K 1).trans hN
  have hNK : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_left K 1).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hX1 : X ≤ max X 1 := le_max_left X 1
  have hθdiv : Chebyshev.theta (N : ℝ) / (N : ℝ) < 1 + ε :=
    hX (N : ℝ) (by linarith)
  rw [div_lt_iff₀ hNpos] at hθdiv
  have hθN : Chebyshev.theta (N : ℝ) ≤ (1 + ε) * (N : ℝ) := le_of_lt hθdiv
  have hswap : ∑ m ∈ (range (N + 1)).filter Odd, rr L m =
      ∑ a ∈ Icc 1 L, ∑ b ∈ Icc 1 L, ∑ c ∈ Icc 1 L,
        ∑ m ∈ (range (N + 1)).filter Odd, pw (m - (2 ^ a + 2 ^ b + 2 ^ c)) := by
    unfold rr
    rw [sum_comm]
    refine sum_congr rfl (fun _ _ => ?_)
    rw [sum_comm]
    refine sum_congr rfl (fun _ _ => ?_)
    rw [sum_comm]
  rw [hswap]
  have hup : ∑ a ∈ Icc 1 L, ∑ b ∈ Icc 1 L, ∑ c ∈ Icc 1 L,
        ∑ m ∈ (range (N + 1)).filter Odd, pw (m - (2 ^ a + 2 ^ b + 2 ^ c)) ≤
      ∑ _ ∈ Icc 1 L, ∑ _ ∈ Icc 1 L, ∑ _ ∈ Icc 1 L, ((1 + ε) * (N : ℝ)) :=
    sum_le_sum fun a _ => sum_le_sum fun b _ => sum_le_sum fun c _ =>
      (sum_odd_pw_sub_le_theta N (2 ^ a + 2 ^ b + 2 ^ c)).trans hθN
  have hcard : ((Icc 1 L).card : ℝ) = (L : ℝ) := by simp
  simp only [sum_const, nsmul_eq_mul, hcard] at hup
  have hring : (L : ℝ) * ((L : ℝ) * ((L : ℝ) * ((1 + ε) * (N : ℝ)))) =
      (1 + ε) * (L : ℝ)^3 * N := by ring
  linarith

end GBLin

end

/- Reduction -/
section

/-!
An equivalence between the centered problem and a positive count of *distinct*
shifts. Both implications keep a uniform positive margin. No assumption on
prime pairs is used for the reduction.
-/

namespace GBLin
open Finset Filter
open scoped Classical Topology

def Target : Prop := (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0
    let r := fun L m : ℕ =>
      ∑ a ∈ Finset.Icc 1 L, ∑ b ∈ Finset.Icc 1 L, ∑ c ∈ Finset.Icc 1 L,
        w (m-((2 : ℕ)^a + 2^b + 2^c))
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ N ≥ N₀, Even N → ∀ L : ℕ, (Nat.log 2 N)^3 ≤ L^4 → L ≤ Nat.log 2 N →
        (∑ m ∈ (Finset.range (N+1)).filter Odd, (r L m-2*(L : ℝ)^3)^2) ≤
          (1-δ)*2*(N : ℝ)*(L : ℝ)^6)

def PairSaving : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ L : ℕ, admissible N L →
    diffMass N L ≤ (2 - ε) * 2 * (N : ℝ) * (L : ℝ)^6

theorem ties_negligible {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ L : ℕ, admissible N L →
      tieMass N L ≤ ε * (N : ℝ) * (L : ℝ)^6 := by
  filter_upwards [tie_decay hε, eventually_ge_atTop 1] with N h hN L hL
  exact (tie_bound hN).trans (h L hL)

theorem mass_eq_centered (N L : ℕ) (hev : Even N) :
    mass N L = fluct N L +
      4 * (L : ℝ)^3 * (∑ m ∈ (range (N + 1)).filter Odd, rr L m) -
      2 * (N : ℝ) * (L : ℝ)^6 := by
  obtain ⟨n, hn⟩ := hev
  have hcard : (((range (N + 1)).filter Odd).card : ℝ) = n := by
    have e : N = 2 * n := by omega
    rw [e, card_odd_range]
  unfold mass fluct
  rw [sq_expand, hcard, show (N : ℝ) = 2 * n by rw [hn]; push_cast; ring]
  ring

theorem target_of_mass {ε : ℝ} (hε : 0 < ε) (he : ε < 1)
    (hm : ∀ᶠ N : ℕ in atTop, Even N → ∀ L : ℕ, admissible N L →
      mass N L ≤ (2 - ε) * 2 * (N : ℝ) * (L : ℝ)^6) : Target := by
  obtain ⟨N₀, h₀⟩ := eventually_atTop.mp (hm.and (centered ε hε))
  refine ⟨ε / 2, by linarith, by linarith, max 16 N₀, le_max_left _ _, ?_⟩
  intro N hN hev L hlo hhi
  obtain ⟨hmass, hcenter⟩ := h₀ N ((le_max_right _ _).trans hN)
  exact hcenter hev L ⟨hlo,hhi⟩ (hmass hev L ⟨hlo,hhi⟩)

theorem pair_iff_target : PairSaving ↔ Target := by
  constructor
  · rintro ⟨ε,hε,he,h⟩
    apply target_of_mass (ε := ε / 2) (by linarith) (by linarith)
    filter_upwards [h, ties_negligible hε] with N hdiff ht hev L hL
    rw [mass_split]
    linarith [ht L hL, hdiff hev L hL]
  · rintro ⟨δ,hδ,hd,N₀,_,h⟩
    refine ⟨δ / 2, by linarith, by linarith, ?_⟩
    filter_upwards [first_moment_upper (show 0 < δ / 4 by linarith), eventually_ge_atTop N₀]
      with N h1 hN hev L hL
    have hv : fluct N L ≤ (1 - δ) * 2 * (N : ℝ) * (L : ℝ)^6 := h N hN hev L hL.1 hL.2
    have hlin := mul_le_mul_of_nonneg_left (h1 L) (show 0 ≤ 4 * (L : ℝ)^3 by positivity)
    have ht : 0 ≤ tieMass N L :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (pw_nonneg _) (pw_nonneg _)
    have hsplit := (mass_split N L).symm.trans (mass_eq_centered N L hev)
    linarith

end GBLin

end

/- Short -/
section

/-! A positive off-diagonal inequality is equivalent to a circle estimate
on the shorter lengths. Both changes of variables preserve a uniform gap. -/

namespace GBLin
open Filter Finset
open scoped Classical Topology

def ShortPairSaving : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ L : ℕ, admissible N L → 10000 * L < 9999 * Nat.log 2 N →
    diffMass N L ≤ (2 - ε) * 2 * (N : ℝ) * (L : ℝ)^6

def ShortEnergySaving : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ L : ℕ, admissible N L → 10000 * L < 9999 * Nat.log 2 N →
    energy N L ≤ (2 - ε) * 2 * (N : ℝ) * (L : ℝ)^6

theorem short_energy_iff_pairs : ShortEnergySaving ↔ ShortPairSaving := by
  constructor
  · rintro ⟨ε,hε,he,h⟩
    refine ⟨ε,hε,he,?_⟩
    filter_upwards [h] with N hN hev L hL hS
    have ht : 0 ≤ tieMass N L :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (pw_nonneg _) (pw_nonneg _)
    calc
      _ ≤ mass N L := by rw [mass_split]; exact le_add_of_nonneg_left ht
      _ ≤ energy N L := parseval_bridge N L
      _ ≤ _ := hN hev L hL hS
  · rintro ⟨ε,hε,he,h⟩
    have ha : 0 < ε / 2 := by linarith
    refine ⟨ε / 2, ha, by linarith, ?_⟩
    filter_upwards [h, ties_negligible ha, energy_le_mass_short ha]
      with N hdiff hties htail hev L hL hS
    have hu := htail L hS.le
    rw [mass_split] at hu
    linarith [hties L hL, hdiff hev L hL hS]

noncomputable def avgEnergy (N L : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ‖Sp N t * (G2 L t / (L : ℂ))^3‖^2

theorem energy_eq_scaled {N L : ℕ} (hL : 0 < L) :
    energy N L = (L : ℝ)^6 * avgEnergy N L := by
  have h : (L : ℝ) ≠ 0 := by positivity
  unfold energy avgEnergy
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [div_pow, ← mul_div_assoc, norm_div, norm_pow, Complex.norm_natCast, div_pow, ← pow_mul,
    show 3 * 2 = 6 by decide]
  field_simp

def ShortIntegral : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ L : ℕ, admissible N L → 10000 * L < 9999 * Nat.log 2 N →
    avgEnergy N L ≤ (2 - ε) * (2 * (N : ℝ))

theorem short_integral_iff : ShortIntegral ↔ ShortEnergySaving := by
  have heal {N L : ℕ} (η : ℝ) (hN : 2 ≤ N) (hL : admissible N L) :
      avgEnergy N L ≤ (2 - η) * (2 * (N : ℝ)) ↔
        energy N L ≤ (2 - η) * 2 * (N : ℝ) * (L : ℝ)^6 := by
    have hb : 0 < Nat.log 2 N := Nat.log_pos (by decide) hN
    have hp : 0 < L := by
      by_contra! h
      have h0 : L = 0 := by omega
      have := hL.1
      rw [h0, zero_pow (by decide : 4 ≠ 0)] at this
      exact (not_lt.mpr this) (pow_pos hb _)
    rw [energy_eq_scaled hp, show (2 - η) * 2 * (N : ℝ) * (L : ℝ)^6 =
      (L : ℝ)^6 * ((2 - η) * (2 * (N : ℝ))) by ring]
    exact (mul_le_mul_iff_right₀ (by positivity : 0 < (L : ℝ)^6)).symm
  constructor
  · rintro ⟨ε,hε,he,h⟩
    refine ⟨ε,hε,he,?_⟩
    filter_upwards [h,eventually_ge_atTop 2] with N hN hn hev L hL hS
    exact (heal ε hn hL).mp (hN hev L hL hS)
  · rintro ⟨ε,hε,he,h⟩
    refine ⟨ε,hε,he,?_⟩
    filter_upwards [h,eventually_ge_atTop 2] with N hN hn hev L hL hS
    exact (heal ε hn hL).mpr (hN hev L hL hS)

end GBLin

end
