import Conjectures.Goldbach.R32S0LeFour.Batch18
import Mathlib
import Conjectures.Goldbach.R32S0LeFour.Upper01
import Conjectures.Goldbach.R32S0LeFour.Upper04

/- Adapted for version 4.36 and regrouped from elliotglazer/ternary-goldbach
   commit 3ca2fcf7e3dd1897ff242d8e482aa7f82abe263b, Apache License 2.0.
   Elliot Glazer and contributors, building on Charlie Reams,
   Copyright 2026 Charlie Reams, and the proof by Harald Helfgott. -/

-- Coefficient
noncomputable section
open MeasureTheory TernaryGoldbach TernaryGoldbach.Helfgott Real Finset ArithmeticFunction
open scoped ArithmeticFunction
namespace GoldbachEnergy

noncomputable def integrand (N : ℕ) (x : ℝ) : ℂ := wave N x ^ 3 * e (-(N*x))

theorem coefficient (N : ℕ) (hn : 0<N) :
    (∫ x in Set.Ioc (0:ℝ) 1, integrand N x).re = tri (amp N) (amp N) (amp N) N := by
  let a := fun n : ℕ => (amp N n : ℂ)
  have hnon (n : ℕ) : 0 ≤ amp N n := mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le
  have ha : Summable (fun n => ‖a n‖) := by
    simpa [a, Real.norm_eq_abs, abs_of_nonneg (hnon _)] using
      amp_summable N (by exact_mod_cast hn)
  have hx := (circle_identity_tsum N ha ha ha).2
  have hi : (∫ x in Set.Ioc (0:ℝ) 1, integrand N x) =
      ∑ i ∈ range (N+1), ∑ j ∈ range (N+1), ∑ k ∈ range (N+1),
       if i+j+k=N then a i*a j*a k else 0 := by
    simpa only [integrand, wave, expTsum, pow_succ, pow_zero, one_mul, a] using hx
  rw [hi]
  simp [tri, a, ← Complex.ofReal_mul, apply_ite Complex.re]

private noncomputable def bad (n : ℕ) : ℝ := if n.Prime then 0 else Λ n
private theorem bad_nonneg (n : ℕ) : 0 ≤ bad n := by unfold bad; split <;> positivity

private theorem bad_sum (N : ℕ) :
    ∑ n ∈ range (N+1), bad n = Chebyshev.psi N - Chebyshev.theta N := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter,
    Nat.range_succ_eq_Icc_zero, ← Finset.Ioc_insert_left (Nat.zero_le N), sum_insert (by simp)]
  simp [bad, Finset.mem_Ioc, ite_not]

private theorem all_sum (N : ℕ) :
    ∑ n ∈ range (N+1), Λ n = Chebyshev.psi N := by
  simp [Chebyshev.psi_eq_sum_Icc, Nat.range_succ_eq_Icc_zero]

private theorem small_nonprime {N : ℕ} (hN : 2*10^19 ≤ N) (h : ¬IsSumOfThreePrimes N) :
    tri (amp N) (amp N) (amp N) N ≤ 12 * (N:ℝ) * √(N:ℝ) * Real.log N^2 := by
  classical
  let f := fun n : ℕ => (Λ n : ℝ)
  have hf (n : ℕ) : 0 ≤ f n := vonMangoldt_nonneg
  have ha (n : ℕ) : amp N n ≤ f n := by
    apply mul_le_of_le_one_right (hf n)
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  have ha0 (n : ℕ) : 0 ≤ amp N n := mul_nonneg (hf _) (exp_pos _).le
  have hp (i j k : ℕ) (hs : i+j+k=N) :
      amp N i*amp N j*amp N k ≤ bad i*f j*f k + f i*bad j*f k + f i*f j*bad k := by
    have hprod := mul_le_mul (mul_le_mul (ha i) (ha j) (ha0 j) (hf i)) (ha k) (ha0 k)
      (mul_nonneg (hf i) (hf j))
    have b1 := mul_nonneg (mul_nonneg (bad_nonneg i) (hf j)) (hf k)
    have b2 := mul_nonneg (mul_nonneg (hf i) (bad_nonneg j)) (hf k)
    have b3 := mul_nonneg (mul_nonneg (hf i) (hf j)) (bad_nonneg k)
    refine hprod.trans ?_
    by_cases hi : i.Prime
    · by_cases hj : j.Prime
      · have hk : ¬k.Prime := fun hp => h ⟨i,j,k,hi,hj,hp,hs⟩
        simp only [bad, hk, if_false, f] at *; linarith
      · simp only [bad, hj, if_false, f] at *; linarith
    · simp only [bad, hi, if_false, f] at *; linarith
  have hu : tri (amp N) (amp N) (amp N) N ≤
      tri bad f f N + tri f bad f N + tri f f bad N := by
    unfold tri
    simp only [← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
    by_cases hs : i+j+k=N <;> simp [hs, hp]
  have hNat : 1 ≤ N := by omega
  have hR : 1 ≤ (N:ℝ) := by exact_mod_cast hNat
  have hnR : 2*(10:ℝ)^19 ≤ N := by exact_mod_cast hN
  have hL := Real.log_nonneg hR
  have hup (n : ℕ) (hn : n ≤ N) : f n ≤ Real.log N := vonMangoldt_le_log_of_le hNat hn
  have h1 := tri_le bad_nonneg hf hf hup
  have h2 := tri_le hf bad_nonneg hf hup
  rw [tri_swap23 f f bad] at hu
  rw [bad_sum, show (∑ n ∈ range (N+1), f n) = Chebyshev.psi N from all_sum N] at h1 h2
  have hb := Chebyshev.psi_sub_theta_le hR
  have hall : Chebyshev.psi N ≤ 2*(N:ℝ) := by linarith [psi_affine (show 0 ≤ (N:ℝ) by positivity)]
  have hb0 : 0 ≤ 2*√(N:ℝ)*Real.log N := by positivity
  have hr := mul_le_mul_of_nonneg_right (mul_le_mul hb hall (Chebyshev.psi_nonneg _) hb0) hL
  rw [mul_comm (Chebyshev.psi N) (Chebyshev.psi N - Chebyshev.theta N)] at h2
  linarith

theorem three_primes_from_arc_bounds {m c : ℝ} (hc : 0 ≤ c)
    (margin : 0.705*c+0.001 ≤ m) (N : ℕ) (hn : 10^20 ≤ N) {E : Set ℝ}
    (hE : MeasurableSet E) (hsub : E ⊆ Set.Ioc 0 1)
    (hminor : ∀ α ∈ E, ‖wave N α‖ ≤ c*N/Real.log N)
    (hmajor : m*(N:ℝ)^2 < (∫ x in Set.Ioc (0:ℝ) 1 \ E, integrand N x).re) :
    IsSumOfThreePrimes N := by
  by_contra h
  have hn0 : 0<N := by omega
  have hr0 : 0<(N:ℝ) := by exact_mod_cast hn0
  have hr : (10:ℝ)^20 ≤ N := by exact_mod_cast hn
  have hu := small_nonprime ((by norm_num : (2:ℕ)*10^19 ≤ 10^20).trans hn) h
  rw [← coefficient N hn0] at hu
  have hL := LeanLab.Zinoviev1997.log_1e20_ge.trans (Real.log_le_log (by norm_num) hr)
  have hcube := LeanLab.Zinoviev1997.cube_lt_exp (Real.log N) hL
  rw [Real.exp_half, Real.exp_log hr0] at hcube
  have hsq : 12*Real.log N^2 ≤ 0.001*√(N:ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hL) (sq_nonneg (Real.log N)), Real.sqrt_nonneg (N:ℝ)]
  have hbound : 12 * (N:ℝ) * √(N:ℝ) * Real.log N^2 ≤ 0.001 * (N:ℝ)^2 := by
    have tmp := mul_le_mul_of_nonneg_left hsq (mul_nonneg hr0.le (Real.sqrt_nonneg (N:ℝ)))
    calc _ = ((N:ℝ)*√(N:ℝ))*(12*Real.log N^2) := by ring
         _ ≤ _ := tmp
         _ = _ := by nlinarith only [congrArg (fun y : ℝ => (N:ℝ) * y) (Real.sq_sqrt hr0.le)]
  have hcint : Continuous (integrand N) :=
    ((continuous_wave N hr0).pow 3).mul (continuous_e.comp (continuous_const.mul continuous_id).neg)
  have his : IntegrableOn (integrand N) (Set.Ioc (0:ℝ) 1) volume := hcint.integrableOn_Ioc
  rw [setIntegral_sdiff hE his hsub, Complex.sub_re] at hmajor
  have hm : ‖∫ x in E, integrand N x‖ ≤ (c*0.705) * (N:ℝ)^2 := by
    simpa only [integrand, neg_mul] using minor_integral_scaled hc hr hE hsub hminor
  have hlow := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hm)
  linarith [hu.trans hbound, mul_le_mul_of_nonneg_right margin (sq_nonneg (N:ℝ))]

theorem three_primes_from_bounded_arcs {m c : ℝ} (hc : 0 ≤ c)
    (margin : 0.705*c+0.001 ≤ m) (N : ℕ) (hn : 2*10^19 ≤ N) (hx : N ≤ 10^20) {E : Set ℝ}
    (hE : MeasurableSet E) (hsub : E ⊆ Set.Ioc 0 1)
    (hminor : ∀ α ∈ E, ‖wave N α‖ ≤ c*N/Real.log N)
    (hmajor : m*(N:ℝ)^2 < (∫ x in Set.Ioc (0:ℝ) 1 \ E, integrand N x).re) :
    IsSumOfThreePrimes N := by
  by_contra h
  have hn0 : 0<N := by omega
  have hr0 : 0<(N:ℝ) := by exact_mod_cast hn0
  have hr : 2*(10:ℝ)^19 ≤ N := by exact_mod_cast hn
  have hu := small_nonprime hn h
  rw [← coefficient N hn0] at hu
  have hupper : (N:ℝ) ≤ 10^20 := by exact_mod_cast hx
  have hL := Real.log_le_log hr0 hupper
  rw [Real.log_pow] at hL
  norm_num1 at hL
  have hL' : Real.log N ≤ 47 := hL.trans (by linarith only [LeanLab.Zinoviev1997.log_ten_bounds.2])
  have hL0 := Real.log_nonneg (show 1 ≤ (N:ℝ) by linarith)
  have hs : (1000000000:ℝ) ≤ √(N:ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have hsq : 12*Real.log N^2 ≤ 0.001*√(N:ℝ) := by
    nlinarith only [mul_self_le_mul_self hL0 hL', hs]
  have hbound : 12 * (N:ℝ) * √(N:ℝ) * Real.log N^2 ≤ 0.001 * (N:ℝ)^2 := by
    have tmp := mul_le_mul_of_nonneg_left hsq (mul_nonneg hr0.le (Real.sqrt_nonneg (N:ℝ)))
    calc _ = ((N:ℝ)*√(N:ℝ))*(12*Real.log N^2) := by ring
         _ ≤ _ := tmp
         _ = _ := by nlinarith only [congrArg (fun y : ℝ => (N:ℝ) * y) (Real.sq_sqrt hr0.le)]
  have hcint : Continuous (integrand N) :=
    ((continuous_wave N hr0).pow 3).mul (continuous_e.comp (continuous_const.mul continuous_id).neg)
  have his : IntegrableOn (integrand N) (Set.Ioc (0:ℝ) 1) volume := hcint.integrableOn_Ioc
  rw [setIntegral_sdiff hE his hsub, Complex.sub_re] at hmajor
  have hm : ‖∫ x in E, integrand N x‖ ≤ (c*0.705) * (N:ℝ)^2 := by
    simpa only [integrand, neg_mul] using minor_integral_scaled_from_two_e19 hc hr hE hsub hminor
  have hlow := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hm)
  linarith [hu.trans hbound, mul_le_mul_of_nonneg_right margin (sq_nonneg (N:ℝ))]

theorem three_primes_from_arcs (N : ℕ) (hn : 10^20 ≤ N) {E : Set ℝ}
    (hE : MeasurableSet E) (hsub : E ⊆ Set.Ioc 0 1)
    (hminor : ∀ α ∈ E, ‖wave N α‖ ≤ 0.21*N/Real.log N)
    (hmajor : 0.18*(N:ℝ)^2 < (∫ x in Set.Ioc (0:ℝ) 1 \ E, integrand N x).re) :
    IsSumOfThreePrimes N :=
  three_primes_from_arc_bounds (by norm_num : (0:ℝ)≤0.21) (by norm_num : 0.705*(0.21:ℝ)+0.001≤0.18)
    N hn hE hsub hminor hmajor

end GoldbachEnergy
end

-- SingularBase
noncomputable section
open Finset
namespace GoldbachSingular
theorem sum_inv_mul_pred_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Ioc a b, (1 : ℝ) / (n * (n - 1)) ≤ 1 / a - 1 / b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h | h
    · have hab' : a ≤ b := by omega
      rw [sum_Ioc_succ_top hab']
      have := ih hab'
      have hb : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
      have e : (1 : ℝ) / (((b : ℝ) + 1) * ((b : ℝ) + 1 - 1)) = 1 / b - 1 / (b + 1) := by
        rw [show (b : ℝ) + 1 - 1 = b by ring]; field_simp; ring
      push_cast; rw [e]; linarith
    · have : a = b + 1 := by omega
      subst this; simp

noncomputable def divW (n : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d ∣ n then (d : ℝ) else 0, by simp⟩

theorem divW_apply (n d : ℕ) : divW n d = if d ∣ n then (d : ℝ) else 0 := rfl

noncomputable def aP (N p : ℕ) : ℝ := (1 - divW N p) / ((p : ℝ) - 1) ^ 3

noncomputable def coefN (N q : ℕ) : ℝ := if Squarefree q then ∏ p ∈ q.primeFactors, aP N p else 0

theorem divW_two_of_odd {N : ℕ} (hN : Odd N) : divW N 2 = 0 := by
  rw [divW_apply, if_neg]; exact fun h => (Nat.not_even_iff_odd.2 hN) (even_iff_two_dvd.2 h)

theorem coefN_two_mul {N : ℕ} (hN : Odd N) (q : ℕ) : coefN N (2 * q) = if Odd q then coefN N q else 0 := by
  split_ifs with ho
  · have hcop : Nat.Coprime 2 q := (Nat.coprime_two_left).2 ho
    have hsq : Squarefree (2 * q) ↔ Squarefree q := by
      rw [Nat.squarefree_mul hcop]; simp [Nat.squarefree_two]
    unfold coefN
    by_cases h : Squarefree q
    · rw [if_pos (hsq.2 h), if_pos h, Nat.primeFactors_mul (by norm_num) (by rintro rfl; simp at ho),
        Nat.Prime.primeFactors Nat.prime_two]
      have h2 : 2 ∉ q.primeFactors := fun hm =>
        (Nat.not_even_iff_odd.2 ho) (even_iff_two_dvd.2 (Nat.dvd_of_mem_primeFactors hm))
      rw [show ({2} : Finset ℕ) ∪ q.primeFactors = insert 2 q.primeFactors by rfl, prod_insert h2]
      unfold aP; rw [divW_two_of_odd hN]; norm_num
    · rw [if_neg (fun h' => h (hsq.1 h')), if_neg h]
  · have he : Even q := Nat.not_odd_iff_even.1 ho
    obtain ⟨k, rfl⟩ := he
    have hns : ¬Squarefree (2 * (k + k)) := by
      intro hs
      have h4 : 2 * 2 ∣ 2 * (k + k) := ⟨k, by ring⟩
      have := hs 2 h4
      norm_num at this
    unfold coefN; rw [if_neg hns]

def oddPrimes (R : ℕ) : Finset ℕ := (Icc 3 R).filter Nat.Prime

theorem mem_oddPrimes {R p : ℕ} : p ∈ oddPrimes R ↔ (3 ≤ p ∧ p ≤ R) ∧ p.Prime := by
  unfold oddPrimes; rw [mem_filter, mem_Icc]

theorem sum_odd_sqfree_eq (g : ℕ → ℝ) (R : ℕ) :
    ∑ q ∈ (Icc 1 R).filter Odd, (if Squarefree q then ∏ p ∈ q.primeFactors, g p else 0) =
      ∑ t ∈ (oddPrimes R).powerset.filter (fun t => ∏ p ∈ t, p ≤ R), ∏ p ∈ t, g p := by
  have e1 : ∑ q ∈ (Icc 1 R).filter Odd, (if Squarefree q then ∏ p ∈ q.primeFactors, g p else 0) =
      ∑ q ∈ ((Icc 1 R).filter Odd).filter Squarefree, ∏ p ∈ q.primeFactors, g p := by
    symm; rw [sum_filter]
  rw [e1]
  refine sum_bij' (fun q _ => q.primeFactors) (fun t _ => ∏ p ∈ t, p) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    simp only [mem_filter, mem_Icc] at hq
    obtain ⟨⟨⟨h1, h2⟩, ho⟩, hsq⟩ := hq
    rw [mem_filter, mem_powerset, Nat.prod_primeFactors_of_squarefree hsq]
    refine ⟨fun p hp => ?_, h2⟩
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpq := Nat.dvd_of_mem_primeFactors hp
    rw [mem_oddPrimes]
    refine ⟨⟨?_, (Nat.le_of_dvd (by omega) hpq).trans h2⟩, hpp⟩
    have h2p := hpp.two_le
    by_contra h3
    have : p = 2 := by omega
    subst this
    exact (Nat.not_even_iff_odd.2 ho) (even_iff_two_dvd.2 hpq)
  · intro t ht
    rw [mem_filter, mem_powerset] at ht
    obtain ⟨hts, hle⟩ := ht
    have hprime : ∀ p ∈ t, p.Prime := fun p hp => (mem_oddPrimes.1 (hts hp)).2
    have hpos : 0 < ∏ p ∈ t, p := prod_pos fun p hp => (hprime p hp).pos
    simp only [mem_filter, mem_Icc]
    refine ⟨⟨⟨hpos, hle⟩, ?_⟩, ?_⟩
    · refine Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one fun p hp => ?_
      have h3 := (mem_oddPrimes.1 (hts hp)).1.1
      exact (hprime p hp).odd_of_ne_two (by omega)
    · refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ fun p hp => (hprime p hp).squarefree
      intro a ha b hb hab
      exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (hprime a ha) (hprime b hb)).2 hab)
  · intro q hq
    simp only [mem_filter] at hq
    exact Nat.prod_primeFactors_of_squarefree hq.2
  · intro t ht
    rw [mem_filter, mem_powerset] at ht
    exact Nat.primeFactors_prod fun p hp => (mem_oddPrimes.1 (ht.1 hp)).2
  · intro q _; rfl

theorem sum_odd_coefN_eq (N R : ℕ) :
    ∑ q ∈ (Icc 1 R).filter Odd, coefN N q =
      ∑ t ∈ (oddPrimes R).powerset.filter (fun t => ∏ p ∈ t, p ≤ R), ∏ p ∈ t, aP N p :=
  sum_odd_sqfree_eq (aP N) R

theorem oddPrimes_200 : oddPrimes 200 = {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199} := by
  ext p
  rw [mem_oddPrimes]
  simp only [mem_insert, mem_singleton]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp⟩
    interval_cases p <;> revert hp <;> norm_num
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num

theorem prod_200_upper : ∏ p ∈ oddPrimes 200, (1 + 1 / ((p : ℝ) - 1) ^ 2) ≤ 1.4122 := by
  rw [oddPrimes_200]; norm_num

theorem aP_cases {N p : ℕ} (hp : 3 ≤ p) :
    aP N p = -(1 / ((p : ℝ) - 1) ^ 2) ∨ (0 ≤ aP N p ∧ aP N p ≤ 1 / ((p : ℝ) - 1) ^ 2) := by
  have hp1 : (2 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  unfold aP; rw [divW_apply]
  split_ifs with h
  · left; field_simp; ring
  · right
    rw [sub_zero]
    constructor
    · positivity
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

theorem aP_ge {N p : ℕ} (hp : 3 ≤ p) : -(1 / ((p : ℝ) - 1) ^ 2) ≤ aP N p := by
  rcases aP_cases (N := N) hp with h | ⟨h0, -⟩
  · rw [h]
  · have : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
    linarith

theorem abs_aP_le {N p : ℕ} (hp : 3 ≤ p) : |aP N p| ≤ 1 / ((p : ℝ) - 1) ^ 2 := by
  rcases aP_cases (N := N) hp with h | ⟨h0, h1⟩
  · rw [h, abs_neg, abs_of_nonneg (by positivity)]
  · rw [abs_of_nonneg h0]; exact h1

theorem sum_rest_le {R : ℕ} (hR : 200 ≤ R) :
    ∑ p ∈ oddPrimes R \ oddPrimes 200, 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 199 := by
  set rest := oddPrimes R \ oddPrimes 200
  have hmem : ∀ p ∈ rest, 201 ≤ p ∧ p ≤ R := by
    intro p hp
    rw [mem_sdiff, mem_oddPrimes, mem_oddPrimes] at hp
    obtain ⟨⟨⟨h3, hR'⟩, hpr⟩, hn⟩ := hp
    refine ⟨?_, hR'⟩
    by_contra h
    exact hn ⟨⟨h3, by omega⟩, hpr⟩
  set g : ℕ → ℝ := fun m => 1 / ((m : ℝ) * ((m : ℝ) - 1)) with hg
  have hle : ∀ p ∈ rest, 1 / ((p : ℝ) - 1) ^ 2 ≤ g (p - 1) := by
    intro p hp
    obtain ⟨h1, -⟩ := hmem p hp
    have hc : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p)]; push_cast; ring
    simp only [hg, hc]
    have hp' : (201 : ℝ) ≤ p := by exact_mod_cast h1
    rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]; nlinarith
  have hinj : ∀ a ∈ rest, ∀ b ∈ rest, a - 1 = b - 1 → a = b := by
    intro a ha b hb hab
    have := (hmem a ha).1; have := (hmem b hb).1
    omega
  have hsub : rest.image (· - 1) ⊆ Ioc 199 R := by
    intro m hm
    rw [mem_image] at hm
    obtain ⟨p, hp, rfl⟩ := hm
    obtain ⟨h1, h2⟩ := hmem p hp
    rw [mem_Ioc]; constructor <;> omega
  have hg0 : ∀ m ∈ Ioc 199 R, 0 ≤ g m := by
    intro m hm
    rw [mem_Ioc] at hm
    have : (200 : ℝ) ≤ m := by exact_mod_cast hm.1
    simp only [hg]
    have : 0 < (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
    positivity
  have htel : ∑ m ∈ Ioc 199 R, g m ≤ 1 / 199 - 1 / R :=
    sum_inv_mul_pred_le (by norm_num) (by omega)
  have hR0 : (0 : ℝ) ≤ 1 / R := by positivity
  calc ∑ p ∈ rest, 1 / ((p : ℝ) - 1) ^ 2 ≤ ∑ p ∈ rest, g (p - 1) := sum_le_sum hle
    _ = ∑ m ∈ rest.image (· - 1), g m := (sum_image hinj).symm
    _ ≤ ∑ m ∈ Ioc 199 R, g m := sum_le_sum_of_subset_of_nonneg hsub fun m hm _ => hg0 m hm
    _ ≤ 1 / 199 := by linarith

theorem oddPrimes_200_subset {R : ℕ} (hR : 200 ≤ R) : oddPrimes 200 ⊆ oddPrimes R := by
  intro p hp; rw [mem_oddPrimes] at hp ⊢; exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩

theorem three_le_of_mem {R p : ℕ} (hp : p ∈ oddPrimes R) : 3 ≤ p := (mem_oddPrimes.1 hp).1.1

theorem two_le_sub_one {p : ℕ} (hp : 3 ≤ p) : (2 : ℝ) ≤ (p : ℝ) - 1 := by
  have : (3 : ℝ) ≤ p := by exact_mod_cast hp
  linarith

theorem prod_upper_bound {R : ℕ} (hR : 200 ≤ R) :
    ∏ p ∈ oddPrimes R, (1 + 1 / ((p : ℝ) - 1) ^ 2) ≤ 1.4122 * Real.exp (1 / 199) := by
  rw [← prod_sdiff (oddPrimes_200_subset hR)]
  have hrest : ∏ p ∈ oddPrimes R \ oddPrimes 200, (1 + 1 / ((p : ℝ) - 1) ^ 2) ≤ Real.exp (1 / 199) := by
    calc ∏ p ∈ oddPrimes R \ oddPrimes 200, (1 + 1 / ((p : ℝ) - 1) ^ 2)
        ≤ ∏ p ∈ oddPrimes R \ oddPrimes 200, Real.exp (1 / ((p : ℝ) - 1) ^ 2) := by
          refine Finset.prod_le_prod₀ (fun p _ => by positivity) (fun p _ => ?_)
          have := Real.add_one_le_exp (1 / ((p : ℝ) - 1) ^ 2); linarith
      _ = Real.exp (∑ p ∈ oddPrimes R \ oddPrimes 200, 1 / ((p : ℝ) - 1) ^ 2) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (1 / 199) := Real.exp_le_exp.2 (sum_rest_le hR)
  calc (∏ p ∈ oddPrimes R \ oddPrimes 200, (1 + 1 / ((p : ℝ) - 1) ^ 2)) *
        ∏ p ∈ oddPrimes 200, (1 + 1 / ((p : ℝ) - 1) ^ 2)
      ≤ Real.exp (1 / 199) * 1.4122 := mul_le_mul hrest prod_200_upper (by positivity) (by positivity)
    _ = 1.4122 * Real.exp (1 / 199) := by ring

theorem exp_inv199_le : Real.exp (1 / 199) ≤ 1.006 := by
  have h := Real.add_one_le_exp (-(1 / 199))
  have hp := Real.exp_pos (1 / 199)
  have : Real.exp (-(1 / 199)) * Real.exp (1 / 199) = 1 := by rw [← Real.exp_add]; simp
  nlinarith

end GoldbachSingular
end

-- SingularWindow
noncomputable section
open Finset
namespace GoldbachSingular

private def corePrimes : Finset ℕ := {3,5,7}
private noncomputable def envelope (p : ℕ) : ℝ := 1 / ((p:ℝ)-1)^2

private theorem core_subset {R : ℕ} (hR : 200 ≤ R) : corePrimes ⊆ oddPrimes R := by
  intro p hp
  simp only [corePrimes, mem_insert, mem_singleton] at hp
  rcases hp with rfl|rfl|rfl <;> rw [mem_oddPrimes] <;> exact ⟨⟨by norm_num,by omega⟩,by decide⟩

private theorem sum_odd_lower (N R : ℕ) (hR : 200 ≤ R) :
    0.625 ≤ ∑ q ∈ (Icc 1 R).filter Odd, coefN N q := by
  classical
  rw [sum_odd_coefN_eq]
  let P := (oddPrimes R).powerset
  let S := P.filter (fun t => ∏ p ∈ t, p ≤ R)
  let D := corePrimes.powerset
  let F (t : Finset ℕ) := ∏ p ∈ t, aP N p
  let G (t : Finset ℕ) := ∏ p ∈ t, envelope p
  have dsub : D ⊆ S := by
    intro t ht
    have h := mem_powerset.mp ht
    have prod_le : ∏ p ∈ t, p ≤ ∏ p ∈ corePrimes, p :=
      prod_le_prod_of_subset_of_one_le' h fun p hp _ => by
        have := mem_oddPrimes.mp (core_subset hR hp); omega
    have v : ∏ p ∈ corePrimes, p = 105 := by decide
    exact mem_filter.mpr ⟨mem_powerset.mpr (h.trans (core_subset hR)), by omega⟩
  have sub : S ⊆ P := filter_subset _ _
  have hfg (t : Finset ℕ) (ht : t ∈ P) : |F t| ≤ G t := by
    rw [show |F t| = ∏ p ∈ t, |aP N p| from Finset.abs_prod _ _]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp =>
      abs_aP_le (three_le_of_mem (mem_powerset.mp ht hp))
  have hr : -(∑ t ∈ P \ D, G t) ≤ ∑ t ∈ S \ D, F t := by
    have hsum : -(∑ t ∈ S \ D, G t) ≤ ∑ t ∈ S \ D, F t := by
      rw [← sum_neg_distrib]
      exact sum_le_sum fun t ht => neg_le_of_abs_le (hfg t (sub (mem_sdiff.mp ht).1))
    have hrest : S \ D ⊆ P \ D := fun t ht =>
      mem_sdiff.mpr ⟨sub (mem_sdiff.mp ht).1,(mem_sdiff.mp ht).2⟩
    exact (neg_le_neg (sum_le_sum_of_subset_of_nonneg hrest
      (fun t _ _ => prod_nonneg (fun p _ => by dsimp [envelope]; positivity)))).trans hsum
  have hwhole : ∑ t ∈ P, G t ≤ 1.4122*1.006 := by
    change ∑ t ∈ (oddPrimes R).powerset, (∏ p ∈ t, envelope p) ≤ _
    rw [← prod_one_add]
    exact (prod_upper_bound hR).trans (mul_le_mul_of_nonneg_left exp_inv199_le (by norm_num))
  have hcoreG : ∑ t ∈ D, G t = (1+1/4:ℝ)*(1+1/16)*(1+1/36) := by
    dsimp only [D,G]; rw [← prod_one_add]; norm_num [corePrimes,envelope]
  have hcoreF : (1-1/4:ℝ)*(1-1/16)*(1-1/36) ≤ ∑ t ∈ D, F t := by
    dsimp only [D,F]; rw [← prod_one_add]
    calc _ = ∏ p ∈ corePrimes, (1-envelope p) := by norm_num [corePrimes,envelope]
         _ ≤ _ := by
           apply prod_le_prod₀
           · intro p hp; simp only [corePrimes,mem_insert,mem_singleton] at hp
             rcases hp with rfl|rfl|rfl <;> norm_num [envelope]
           · intro p hp
             unfold envelope
             linarith only [aP_ge (N := N) (three_le_of_mem (core_subset hR hp))]
  have ha := sum_sdiff (dsub.trans sub) (f := G)
  have hb := sum_sdiff dsub (f := F)
  change _ ≤ ∑ t ∈ S, F t
  linarith

private theorem split_at_half (Q : ℕ) (f : ℕ → ℝ)
    (hf : ∀ k, f (2*k) = if Odd k then f k else 0) :
    ∑ q ∈ Icc 1 Q, f q =
      (∑ q ∈ (Icc 1 Q).filter Odd, f q) +
      ∑ q ∈ (Icc 1 (Q/2)).filter Odd, f q := by
  classical
  have heven : ((Icc 1 Q).filter (fun n => ¬Odd n)) =
      (Icc 1 (Q/2)).image (fun k => 2*k) := by
    ext i
    simp only [mem_image, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hl,hh⟩,ho'⟩
      obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp ho'
      exact ⟨k,⟨by omega,by omega⟩,by omega⟩
    · rintro ⟨k,⟨hl,hh⟩,rfl⟩
      exact ⟨⟨by omega,by omega⟩,fun ⟨j,h⟩ => by omega⟩
  have hpart := sum_filter_add_sum_filter_not (Icc 1 Q) Odd f
  rw [heven, sum_image (fun a _ b _ h => by omega)] at hpart
  simp_rw [hf] at hpart
  rw [← sum_filter] at hpart
  exact hpart.symm

theorem truncated_lower {N Q : ℕ} (ho : Odd N) (hQ : 400 ≤ Q) :
    1.25 ≤ ∑ q ∈ Icc 1 Q, coefN N q := by
  rw [split_at_half Q _ (coefN_two_mul ho)]
  linarith [sum_odd_lower N Q (by omega),sum_odd_lower N (Q/2) (by omega)]

private theorem abs_odd_upper (N R : ℕ) (hR : 200 ≤ R) :
    ∑ q ∈ (Icc 1 R).filter Odd, |coefN N q| ≤ 1.4122*1.006 := by
  classical
  have h (q : ℕ) : |coefN N q| =
      if Squarefree q then ∏ p ∈ q.primeFactors, |aP N p| else 0 := by
    by_cases hs : Squarefree q <;> simp [coefN,hs,Finset.abs_prod]
  simp_rw [h]
  rw [sum_odd_sqfree_eq]
  calc _ ≤ ∑ t ∈ (oddPrimes R).powerset, ∏ p ∈ t, |aP N p| :=
         sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ => prod_nonneg fun _ _ => abs_nonneg _
       _ = ∏ p ∈ oddPrimes R, (1+|aP N p|) := (prod_one_add _).symm
       _ ≤ ∏ p ∈ oddPrimes R, (1+envelope p) := by
          apply prod_le_prod₀ (fun p _ => by positivity)
          exact fun p hp => add_le_add_right (abs_aP_le (three_le_of_mem hp)) _
       _ ≤ _ := (prod_upper_bound hR).trans (mul_le_mul_of_nonneg_left exp_inv199_le (by norm_num))

theorem summable_coefficient {N : ℕ} (ho : Odd N) : Summable (fun j => coefN N (j+1)) := by
  apply Summable.of_norm
  apply summable_of_sum_range_le (fun j => norm_nonneg _) (c := 3)
  intro k
  have hchange : (∑ j ∈ range k, ‖coefN N (j+1)‖) = ∑ q ∈ Icc 1 k, |coefN N q| := by
    rw [← Finset.Ico_add_one_right_eq_Icc 1 k, sum_Ico_eq_sum_range]
    simp [Nat.add_comm,Real.norm_eq_abs]
  rw [hchange]
  let K := max k 400
  have hK : 400 ≤ K := le_max_right _ _
  have h := split_at_half K (fun q => |coefN N q|) (by
    intro q; rw [coefN_two_mul ho]; split_ifs <;> simp)
  have hsub : Icc 1 k ⊆ Icc 1 K := Icc_subset_Icc le_rfl (le_max_left _ _)
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => abs_nonneg (coefN N a))).trans
  linarith [abs_odd_upper N K (by omega),abs_odd_upper N (K/2) (by omega)]

theorem singular_series_lower {N : ℕ} (ho : Odd N) :
    1.25 ≤ ∑' j : ℕ, coefN N (j+1) := by
  apply ge_of_tendsto (summable_coefficient ho).hasSum.tendsto_sum_nat
  filter_upwards [Filter.eventually_ge_atTop 400] with k hk
  have h := truncated_lower ho hk
  rw [← Finset.Ico_add_one_right_eq_Icc 1 k, sum_Ico_eq_sum_range] at h
  simpa [Nat.add_comm] using h

end GoldbachSingular
end

-- Ramanujan
noncomputable section
open Finset
open ArithmeticFunction (moebius)
open scoped ArithmeticFunction.Moebius
open TernaryGoldbach (e)
namespace GoldbachSingular
private def unitsBelow (q : ℕ) := (range q).filter (fun b => Nat.Coprime b q)
theorem ramanujan_sum (q n : ℕ) (hq : 1 ≤ q) :
    ∑ a ∈ (range q).filter q.Coprime, e (a * n / q) =
      ∑ d ∈ q.divisors, (μ d : ℂ) * (if q / d ∣ n then ((q / d : ℕ) : ℂ) else 0) := by
  rw [sum_filter]
  have h1 : ∀ a ∈ range q, (if q.Coprime a then e (a * n / q) else 0) =
      ∑ d ∈ q.divisors, if d ∣ a then (μ d : ℂ) * e (a * n / q) else 0 := by
    intro a _
    have hg : 1 ≤ Nat.gcd q a := Nat.gcd_pos_of_pos_left _ (by omega)
    have := TernaryGoldbach.sum_moebius_divisors (Nat.gcd q a) hg
    rw [← sum_filter]
    have hfilt : q.divisors.filter (· ∣ a) = (Nat.gcd q a).divisors := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨⟨h1, h2⟩, by omega⟩
      · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h1, by omega⟩, h2⟩
    rw [hfilt, ← sum_mul, this]
    simp only [Nat.Coprime]
    split_ifs <;> simp
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [Nat.mem_divisors] at hd
  obtain ⟨⟨m, hm⟩, _⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hm; omega)
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm; omega)
  have hqd : q / d = m := by rw [hm, Nat.mul_div_cancel_left _ hd0]
  rw [← sum_filter, ← mul_sum]
  have himg : (range q).filter (d ∣ ·) = (range m).map ⟨(d * ·), mul_right_injective₀ hd0.ne'⟩ := by
    ext a
    simp only [mem_filter, mem_range, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨ha, ⟨b, rfl⟩⟩
      exact ⟨b, by rw [hm] at ha; exact (Nat.mul_lt_mul_left hd0).1 ha, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨by rw [hm]; exact (Nat.mul_lt_mul_left hd0).2 hb, dvd_mul_right _ _⟩
  rw [himg, sum_map]
  have h3 : ∀ b ∈ range m, e (((d * b : ℕ) : ℝ) * n / q) = e (b * n / m) := by
    intro b _
    congr 1; rw [hm]; push_cast
    have : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
    field_simp
  simp only [Function.Embedding.coeFn_mk]
  rw [sum_congr rfl h3, TernaryGoldbach.sum_e_range m n hm1, hqd]

theorem isMultiplicative_divW (n : ℕ) : (divW n).IsMultiplicative := by
  refine ⟨by simp [divW_apply], fun {a b} hab => ?_⟩
  simp only [divW_apply]
  by_cases ha : a ∣ n <;> by_cases hb : b ∣ n
  · rw [if_pos (hab.mul_dvd_of_dvd_of_dvd ha hb), if_pos ha, if_pos hb]; push_cast; ring
  · rw [if_neg (fun h => hb ((dvd_mul_left b a).trans h)), if_neg hb, mul_zero]
  · rw [if_neg (fun h => ha ((dvd_mul_right a b).trans h)), if_neg ha, zero_mul]
  · rw [if_neg (fun h => ha ((dvd_mul_right a b).trans h)), if_neg ha, zero_mul]

theorem moebius_div_mul_moebius {q d : ℕ} (hq : Squarefree q) (hd : d ∣ q) :
    (μ (q / d) : ℝ) * μ q = μ d := by
  obtain ⟨k, rfl⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hq)
  rw [Nat.mul_div_cancel_left _ hd0]
  have hcop : Nat.Coprime d k := Nat.coprime_of_squarefree_mul hq
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop]
  have hk : Squarefree k := Squarefree.of_mul_right hq
  have : (μ k : ℝ) ^ 2 = 1 := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree hk]; push_cast
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  push_cast
  linear_combination (μ d : ℝ) * this

theorem moebius_mul_ramanujan {q : ℕ} (hq : Squarefree q) (n : ℕ) :
    (μ q : ℂ) * ∑ a ∈ (range q).filter q.Coprime, e (a * n / q) =
      ((∏ p ∈ q.primeFactors, (1 - divW n p) : ℝ) : ℂ) := by
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (by rintro rfl; simp at hq)
  rw [ramanujan_sum q n hq1,
    (isMultiplicative_divW n).prodPrimeFactors_one_sub_of_squarefree _ hq, mul_sum]
  push_cast
  rw [← Nat.sum_div_divisors q (fun d => (μ d : ℂ) * ((divW n d : ℝ) : ℂ))]
  refine sum_congr rfl fun d hd => ?_
  have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have hqd : q / (q / d) = d := Nat.div_div_self hdq (by omega)
  have hm := moebius_div_mul_moebius hq (Nat.div_dvd_of_dvd hdq)
  rw [hqd] at hm
  have hm' : (μ q : ℂ) * μ d = μ (q / d) := by rw [mul_comm]; exact_mod_cast hm
  rw [divW_apply, ← hm']
  split_ifs with h
  · push_cast; ring
  · simp

theorem totient_of_squarefree {q : ℕ} (hq : Squarefree q) :
    (q.totient : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hq)
  rw [Nat.totient_eq_div_primeFactors_mul q, Nat.prod_primeFactors_of_squarefree hq,
    Nat.div_self hq0, one_mul]
  push_cast
  refine prod_congr rfl fun p hp => ?_
  have := (Nat.prime_of_mem_primeFactors hp).one_le
  push_cast [Nat.cast_sub this]; ring

theorem moebius_cube {q : ℕ} : (μ q : ℂ) ^ 3 = μ q := by
  by_cases hq : Squarefree q
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hq]; push_cast
    rw [← pow_mul, show ArithmeticFunction.cardFactors q * 3 = ArithmeticFunction.cardFactors q +
      2 * ArithmeticFunction.cardFactors q by ring, pow_add, pow_mul]; norm_num
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq]; simp

theorem e_neg_eq_conj (t : ℝ) : e (-t) = (starRingEnd ℂ) (e t) := by
  unfold TernaryGoldbach.e
  rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; push_cast; ring

private theorem coef_eq {N q : ℕ} (hq : 1 ≤ q) :
    ((μ q : ℂ) / q.totient) ^ 3 * ∑ b ∈ unitsBelow q, e (-(N * ((b : ℝ) / q))) =
      (coefN N q : ℂ) := by
  unfold coefN
  split_ifs with hsq
  · have hR := moebius_mul_ramanujan hsq N
    have hB : unitsBelow q = (range q).filter q.Coprime := by
      unfold unitsBelow
      exact filter_congr fun b _ => Nat.coprime_comm
    have hsum : ∑ b ∈ unitsBelow q, e (-(N * ((b : ℝ) / q))) =
        (starRingEnd ℂ) (∑ a ∈ (range q).filter q.Coprime, e (a * N / q)) := by
      rw [hB, map_sum]; refine sum_congr rfl fun b _ => ?_
      rw [← e_neg_eq_conj]; congr 1; ring
    have hconj : (μ q : ℂ) * ∑ b ∈ unitsBelow q, e (-(N * ((b : ℝ) / q))) =
        ((∏ p ∈ q.primeFactors, (1 - divW N p) : ℝ) : ℂ) := by
      rw [hsum, show (μ q : ℂ) = (starRingEnd ℂ) (μ q) by simp, ← map_mul, hR, Complex.conj_ofReal]
    rw [div_pow, moebius_cube, div_mul_eq_mul_div, hconj]
    have ht : ((q.totient : ℕ) : ℂ) = ((∏ p ∈ q.primeFactors, ((p : ℝ) - 1) : ℝ) : ℂ) := by
      rw [← totient_of_squarefree hsq]; push_cast; rfl
    rw [ht]
    unfold aP
    rw [prod_div_distrib, prod_pow]
    push_cast; ring
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp

noncomputable def fourierCoefficient (N q : ℕ) : ℂ :=
  ((μ q : ℂ) / q.totient)^3 *
    ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q), e (-(N*((b:ℝ)/q)))

theorem truncated_ramanujan_lower {N Q : ℕ} (ho : Odd N) (hQ : 400 ≤ Q) :
    1.25 ≤ (∑ q ∈ Icc 1 Q, fourierCoefficient N q).re := by
  have eq : ∀ q ∈ Icc 1 Q, fourierCoefficient N q = (coefN N q : ℂ) :=
    fun q hq => coef_eq (mem_Icc.mp hq).1
  rw [sum_congr rfl eq, ← Complex.ofReal_sum, Complex.ofReal_re]
  exact truncated_lower ho hQ

theorem full_ramanujan_lower {N : ℕ} (ho : Odd N) :
    1.25 ≤ (∑' j : ℕ, fourierCoefficient N (j+1)).re := by
  have h (j : ℕ) : fourierCoefficient N (j+1) = (coefN N (j+1) : ℂ) := coef_eq (by omega)
  simp_rw [h]
  rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  exact singular_series_lower ho

end GoldbachSingular
end

-- MajorBudget
noncomputable section
open Real Finset MeasureTheory TernaryGoldbach
namespace GoldbachEnergy

theorem major_from_expansion {n σ θ₁ θ₂ j : ℝ} (hn : 10^20 ≤ n) (hs : 1.25 ≤ σ)
    (h1 : |θ₁| ≤ 1) (h2 : |θ₂| ≤ 1)
    (hj : j = σ/exp 1 * (n^2/2+8*θ₁*n) + 0.04*θ₂*n^2) :
    0.1898*n^2 < j := by
  have hn0 : 0<n := lt_of_lt_of_le (by norm_num) hn
  have hr : 0.4598 < σ/exp 1 := by
    rw [lt_div_iff₀ (exp_pos _)]; linarith [exp_one_lt_d9]
  have ha : n^2/2-8*n ≤ n^2/2+8*θ₁*n := by
    nlinarith only [mul_le_mul_of_nonneg_right (abs_le.mp h1).1 hn0.le]
  have hn2 := mul_nonneg hn0.le (show 0 ≤ n-100000 by linarith)
  have hmain := mul_le_mul hr.le ha (by nlinarith only [hn2,hn0.le]) (by linarith : 0 ≤ σ/exp 1)
  have herr := mul_le_mul_of_nonneg_right (abs_le.mp h2).1 (sq_nonneg n)
  rw [hj]; nlinarith only [hmain,herr,hn2,hn0]

theorem three_primes_from_expansion {N Q : ℕ} (ho : Odd N) (hn : 10^20 ≤ N)
    (hQ : 400 ≤ Q) {E : Set ℝ} (hE : MeasurableSet E) (hs : E ⊆ Set.Ioc 0 1)
    (hminor : ∀ α ∈ E, ‖wave N α‖ ≤ 0.2675*N/Real.log N)
    (hmaj : ∃ θ₁ θ₂ : ℝ, |θ₁| ≤ 1 ∧ |θ₂| ≤ 1 ∧
      (∫ x in Set.Ioc (0:ℝ) 1 \ E, integrand N x).re =
      (∑ q ∈ Icc 1 Q, GoldbachSingular.fourierCoefficient N q).re / exp 1 *
      ((N:ℝ)^2/2+8*θ₁*N)+0.04*θ₂*(N:ℝ)^2) : IsSumOfThreePrimes N := by
  obtain ⟨θ₁,θ₂,h1,h2,hj⟩ := hmaj
  exact three_primes_from_arc_bounds (c := 0.2675) (m := 0.1898) (by norm_num)
    (by norm_num) N hn hE hs hminor (major_from_expansion (by exact_mod_cast hn)
      (GoldbachSingular.truncated_ramanujan_lower ho hQ) h1 h2 hj)

theorem sup_from_remainder {N p err s c : ℝ} (hn : 10^20 ≤ N) {q : ℕ}
    (hq : 1.1*(Real.log N)^2 < q) (hp : p ≤ N/q.totient)
    (he : err ≤ (c-0.088)*N/Real.log N) (hs : s ≤ p+err) : s ≤ c*N/Real.log N := by
  have hn0 : 0<N := lt_of_lt_of_le (by norm_num) hn
  have hL : 0<Real.log N := Real.log_pos (by linarith)
  have hq0 : (0:ℝ)<q := lt_trans (by positivity) hq
  have hφ : (0:ℝ)<q.totient := by
    exact_mod_cast (Nat.totient_pos.mpr (show 0<q by exact_mod_cast hq0))
  have hratio := principal_ratio N q hn hq
  rw [div_lt_iff₀ hφ] at hratio
  have hpr : N/q.totient ≤ 0.088*N/Real.log N := by
    rw [le_div_iff₀ hL, div_mul_eq_mul_div, div_le_iff₀ hφ]
    nlinarith only [mul_le_mul_of_nonneg_left hratio.le hn0.le]
  calc s ≤ 0.088*N/Real.log N + (c-0.088)*N/Real.log N := hs.trans (add_le_add (hp.trans hpr) he)
       _ = _ := by ring

end GoldbachEnergy
end

-- PrincipalWave
noncomputable section
open Real ArithmeticFunction TernaryGoldbach
open scoped ArithmeticFunction.Moebius
namespace GoldbachEnergy

noncomputable def principalWave (N : ℝ) (q : ℕ) (β : ℝ) : ℂ :=
  (((μ q : ℝ) / q.totient : ℝ) : ℂ) / ((1/N : ℝ) - ((2*π*β : ℝ):ℂ)*Complex.I)

theorem norm_principal_of_den {N β d : ℝ} {q : ℕ} (hq : 0<q) (hn : 0<N)
    (hd : 0<d)
    (hden : d/N ≤ ‖((1/N : ℝ):ℂ) - ((2*π*β : ℝ):ℂ)*Complex.I‖) :
    ‖principalWave N q β‖ ≤ (N/q.totient)/d := by
  have hφ : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hm : |(μ q : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := q))
  unfold principalWave
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs,abs_div,abs_of_pos hφ]
  calc _ ≤ (1/(q.totient:ℝ))/(d/N) :=
        div_le_div₀ (by positivity) (div_le_div_of_nonneg_right hm hφ.le) (by positivity) hden
       _ = _ := by field_simp

theorem norm_principal (N : ℝ) (q : ℕ) (β : ℝ) (hn : 0<N) (hq : 0<q) :
    ‖principalWave N q β‖ ≤ N/q.totient := by
  have h := Complex.abs_re_le_norm (((1/N : ℝ):ℂ) - ((2*π*β : ℝ):ℂ)*Complex.I)
  have hd : (1:ℝ)/N ≤ ‖((1/N : ℝ):ℂ) - ((2*π*β : ℝ):ℂ)*Complex.I‖ := by
    simpa [abs_of_pos hn] using h
  simpa using norm_principal_of_den hq hn zero_lt_one hd

theorem norm_principal_off_center {N β : ℝ} {q : ℕ} (hn : 0<N) (hq : 0<q)
    (hoff : 10 ≤ 2*π*N*|β|) : ‖principalWave N q β‖ ≤ (N/q.totient)/10 := by
  have h := Complex.abs_im_le_norm (((1/N : ℝ):ℂ) - ((2*π*β : ℝ):ℂ)*Complex.I)
  have h0 : 2*π*|β| ≤ ‖((1/N : ℝ):ℂ) - ((2*π*β : ℝ):ℂ)*Complex.I‖ := by
    simpa [abs_mul,abs_of_pos Real.pi_pos] using h
  apply norm_principal_of_den hq hn (by norm_num)
  exact ((div_le_iff₀ hn).mpr (by linarith only [hoff])).trans h0

theorem wave_large_q_of_error {N α β c : ℝ} {q : ℕ} (hn : 10^20 ≤ N)
    (hq : 1.1*(Real.log N)^2 < q)
    (he : ‖wave N α - principalWave N q β‖ ≤ (c-0.088)*N/Real.log N) :
    ‖wave N α‖ ≤ c*N/Real.log N := by
  have hn0 : 0<N := lt_of_lt_of_le (by norm_num) hn
  have hq0 : (0:ℝ)<q := lt_of_le_of_lt (by positivity) hq
  have hp := norm_principal N q β hn0 (by exact_mod_cast hq0)
  apply sup_from_remainder hn hq hp he
  have ht := norm_add_le (wave N α-principalWave N q β) (principalWave N q β)
  rw [sub_add_cancel] at ht; linarith

end GoldbachEnergy
end

-- FiniteBridge
noncomputable section
open Real TernaryGoldbach
namespace GoldbachFinite

def BackwardGap := ∀ x : ℝ, 2 ≤ x → ∃ p : ℕ, p.Prime ∧
    x - (4/Real.pi)*Real.sqrt x*Real.log x < p ∧ (p : ℝ) ≤ x

theorem gap_width {x : ℝ} (hx : 2 ≤ x) (ht : x ≤ 10^20) :
    (4/Real.pi)*Real.sqrt x*Real.log x ≤ 587000000000-4 := by
  have hlog := Real.log_le_log (show 0 < x by linarith) ht
  rw [Real.log_pow, Real.log_ten_eq] at hlog
  have hL : Real.log x ≤ 46.052 := by
    push_cast at hlog; linarith [Real.log_two_lt_d9,Real.log_five_lt_d9]
  have hs : Real.sqrt x ≤ 10^10 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by nlinarith⟩
  have hpi : 4/Real.pi ≤ (1.274 : ℝ) := by
    rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_d6]
  calc (4/Real.pi)*Real.sqrt x*Real.log x ≤ 1.274*(10^10)*46.052 := by
         have hL0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
         gcongr
       _ ≤ _ := by norm_num

theorem through_1e20 (gap : BackwardGap) (bg : BinaryGoldbachUpTo 587000000000) :
    TernaryGoldbachUpTo (10^20) := by
  intro n hn h5 htop
  by_cases h : n ≤ 587000000000+3
  · have hev : Even (n-3) := Nat.Odd.sub_odd hn (by decide : Odd 3)
    obtain ⟨q,r,hq,hr,hs⟩ := bg (n-3) hev (by obtain ⟨k,hk⟩ := hn; omega) (by omega)
    exact ⟨3,q,r,Nat.prime_three,hq,hr,by omega⟩
  · let x : ℝ := (n:ℝ)-4
    have hn' : (587000000003:ℝ) < n := by exact_mod_cast (show 587000000003<n by omega)
    have hx : 2 ≤ x := by dsimp [x]; linarith
    have ht : x ≤ 10^20 := by
      have hh : (n:ℝ) ≤ 10^20 := by exact_mod_cast htop
      dsimp [x]; linarith
    obtain ⟨p,hp,hpl,hpu⟩ := gap x hx
    have hd := gap_width hx ht
    have low : n ≤ p+587000000000 := by
      have : (n:ℝ) ≤ (p:ℝ)+587000000000 := by dsimp [x] at *; linarith
      exact_mod_cast this
    have high : p+4 ≤ n := by
      have : (p:ℝ)+4 ≤ n := by dsimp [x] at hpu; linarith
      exact_mod_cast this
    have po := hp.odd_of_ne_two (by omega)
    have hev : Even (n-p) := Nat.Odd.sub_odd hn po
    obtain ⟨q,r,hq,hr,hs⟩ := bg (n-p) hev (by omega) (by omega)
    exact ⟨p,q,r,hp,hq,hr,by omega⟩

end GoldbachFinite
end

-- Route
noncomputable section
open MeasureTheory TernaryGoldbach
namespace GoldbachRoute

def ArcEstimates (N : ℕ) : Prop :=
  ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Ioc 0 1 ∧
    (∀ x ∈ E, ‖GoldbachEnergy.wave N x‖ ≤ 0.25*N/Real.log N) ∧
    0.18*(N:ℝ)^2 < (∫ x in Set.Ioc (0:ℝ) 1 \ E, GoldbachEnergy.integrand N x).re

theorem large (arcs : ∀ N : ℕ, Odd N → 10^20 ≤ N → ArcEstimates N) :
    TernaryGoldbachFrom (10^20) := by
  intro N ho hn
  obtain ⟨E,hm,hs,hmin,hmaj⟩ := arcs N ho hn
  exact GoldbachEnergy.three_primes_from_arc_bounds (c := 0.25) (m := 0.18)
    (by norm_num) (by norm_num) N hn hm hs hmin hmaj

theorem ternary_goldbach
    (arcs : ∀ N : ℕ, Odd N → 10^20 ≤ N → ArcEstimates N)
    (gap : GoldbachFinite.BackwardGap)
    (bg : BinaryGoldbachUpTo 587000000000) : Statement :=
  statement_of_upTo_of_from (GoldbachFinite.through_1e20 gap bg) (large arcs)

end GoldbachRoute
end

-- RationalArcs
noncomputable section
open Real MeasureTheory TernaryGoldbach
namespace GoldbachEnergy

noncomputable def modulusCutoff (N : ℝ) := 1.1*(Real.log N)^2
noncomputable def approximationOrder (N : ℝ) := 4900*(Real.log N)^4
noncomputable def radius (N : ℝ) (q : ℕ) := 2*Real.log N/(q.totient*N)

def centralArcs (N : ℝ) : Set ℝ :=
  ⋃ r : {r : ℚ // (r.den:ℝ) ≤ modulusCutoff N},
    Set.Icc ((r.val:ℝ)-radius N r.val.den) ((r.val:ℝ)+radius N r.val.den)
def minorArcs (N : ℝ) := Set.Ioc (0:ℝ) 1 \ centralArcs N

theorem measurable_minorArcs (N : ℝ) : MeasurableSet (minorArcs N) :=
  measurableSet_Ioc.diff (MeasurableSet.iUnion (fun _ => measurableSet_Icc))

theorem rational_cover {τ x : ℝ} (hτ : 1 ≤ τ) :
    ∃ r : ℚ, (r.den:ℝ) ≤ τ ∧ |x-r| ≤ 1/(τ*r.den) := by
  have hf : 1 ≤ ⌊τ⌋₊ := Nat.le_floor (by simpa using hτ)
  obtain ⟨r,he,hd⟩ := Real.exists_rat_abs_sub_le_and_den_le x (by omega : 0<⌊τ⌋₊)
  have hf' := Nat.lt_floor_add_one τ
  have hr : 0 < (r.den:ℝ) := by exact_mod_cast r.pos
  refine ⟨r, (show (r.den:ℝ) ≤ (⌊τ⌋₊:ℕ) by exact_mod_cast hd).trans (Nat.floor_le (by linarith)),he.trans ?_⟩
  apply one_div_le_one_div_of_le (mul_pos (by linarith) hr)
  exact mul_le_mul_of_nonneg_right hf'.le hr.le

theorem principal_small_q {N α : ℝ} {r : ℚ} (hn : 1 < N) (hα : α ∉ centralArcs N)
    (hq : (r.den:ℝ) ≤ modulusCutoff N) :
    ‖principalWave N r.den (α-r)‖ ≤ 0.08*N/Real.log N := by
  let β := α-(r:ℝ)
  have hn0 : 0<N := by linarith
  have hL := Real.log_pos hn
  have hφ : (0:ℝ)<r.den.totient := by exact_mod_cast Nat.totient_pos.mpr r.pos
  have hoff : radius N r.den < |β| := by
    by_contra! h
    apply hα
    apply Set.mem_iUnion.mpr
    refine ⟨⟨r,hq⟩,?_⟩
    dsimp only [β] at h
    exact ⟨by linarith [(abs_le.mp h).2, (abs_le.mp h).1],
           by linarith [(abs_le.mp h).2, (abs_le.mp h).1]⟩
  have hx := (div_lt_iff₀ (mul_pos hφ hn0)).mp hoff
  have hi := Complex.abs_im_le_norm (((1/N : ℝ):ℂ) - ((2*π*β : ℝ):ℂ)*Complex.I)
  have hIm : 2*π*|β| ≤ ‖((1/N : ℝ):ℂ) - ((2*π*β : ℝ):ℂ)*Complex.I‖ := by
    simpa [abs_mul,abs_of_pos Real.pi_pos] using hi
  have hfactor : 1 ≤ (0.08:ℝ)*2*π*2 := by linarith [Real.pi_gt_d6]
  have hnum : Real.log N ≤ (0.08*2*π)*(|β| *(r.den.totient*N)) := by
    have h1 := mul_le_mul_of_nonneg_right hfactor hL.le
    have h2 := mul_le_mul_of_nonneg_left hx.le (show (0:ℝ)≤0.08*2*π by positivity)
    calc Real.log N = 1 * Real.log N := (one_mul _).symm
         _ ≤ (0.08*2*π*2)*Real.log N := h1
         _ = (0.08*2*π)*(2*Real.log N) := by ring
         _ ≤ _ := h2
  let d := Real.log N/(0.08*r.den.totient)
  have hd : 0<d := by dsimp [d]; positivity
  have hden : d/N ≤ 2*π*|β| := by
    rw [div_le_iff₀ hn0]; unfold d; rw [div_le_iff₀ (by positivity)]
    calc _ ≤ _ := hnum
         _ = _ := by ring
  apply (norm_principal_of_den r.pos hn0 hd (hden.trans hIm)).trans_eq
  dsimp [d]; field_simp

theorem principal_on_minor {N α : ℝ} (hn : 10^20 ≤ N) (hα : α ∈ minorArcs N) (r : ℚ) :
    ‖principalWave N r.den (α-r)‖ ≤ 0.088*N/Real.log N := by
  have hn1 : 1<N := lt_of_lt_of_le (by norm_num) hn
  have hn0 : 0<N := by linarith
  have hl := Real.log_pos hn1
  by_cases hq : (r.den:ℝ) ≤ modulusCutoff N
  · apply (principal_small_q hn1 hα.2 hq).trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hn0.le) hl.le
  · have hratio := principal_ratio N r.den hn (lt_of_not_ge hq)
    have hφ : (0:ℝ)<r.den.totient := by exact_mod_cast Nat.totient_pos.mpr r.pos
    rw [div_lt_iff₀ hφ] at hratio
    apply (norm_principal N r.den (α-r) hn0 r.pos).trans
    rw [le_div_iff₀ hl,div_mul_eq_mul_div,div_le_iff₀ hφ]
    nlinarith only [mul_le_mul_of_nonneg_left hratio.le hn0.le]

theorem pointwise_from_twisted_estimate {N : ℝ} (hn : 10^20 ≤ N) {c : ℝ}
    (hrem : ∀ α ∈ minorArcs N, ∀ r : ℚ, (r.den:ℝ) ≤ approximationOrder N →
      |α-r| ≤ 1/(approximationOrder N*r.den) →
      ‖wave N α - principalWave N r.den (α-r)‖ ≤ (c-0.088)*N/Real.log N) :
    ∀ α ∈ minorArcs N, ‖wave N α‖ ≤ c*N/Real.log N := by
  intro α hα
  have hL := LeanLab.Zinoviev1997.log_1e20_ge.trans (Real.log_le_log (by norm_num) hn)
  have ht : 1 ≤ approximationOrder N := by
    dsimp [approximationOrder]
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤46) hL 4]
  obtain ⟨r,hq,hβ⟩ := rational_cover (x := α) ht
  have h := hrem α hα r hq hβ
  have hp := principal_on_minor hn hα r
  have htri := norm_add_le (wave N α-principalWave N r.den (α-r)) (principalWave N r.den (α-r))
  rw [sub_add_cancel] at htri
  calc ‖wave N α‖ ≤ (c-0.088)*N/Real.log N + 0.088*N/Real.log N := htri.trans (add_le_add h hp)
       _ = _ := by ring

end GoldbachEnergy
end

-- PrincipalTail
noncomputable section
open Real MeasureTheory Set Filter Finset ArithmeticFunction TernaryGoldbach
open scoped ArithmeticFunction.Moebius

namespace GoldbachEnergy

theorem principal_off_axis {N β : ℝ} {q : ℕ} (hq : 0<q) (hβ : 0 < |β|) :
    ‖principalWave N q β‖ ≤ 1/((q.totient:ℝ)*(2*π)*|β|) := by
  have hφ : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hm : |(μ q : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := q))
  have hd := Complex.abs_im_le_norm (((1/N : ℝ):ℂ) - ((2*π*β : ℝ):ℂ)*Complex.I)
  have hd' : 2*π*|β| ≤ ‖((1/N : ℝ):ℂ) - ((2*π*β : ℝ):ℂ)*Complex.I‖ := by
    simpa [abs_mul,abs_of_pos Real.pi_pos] using hd
  unfold principalWave
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hφ]
  calc _ ≤ (1/(q.totient:ℝ))/(2*π*|β|) := div_le_div₀ (by positivity)
          (div_le_div_of_nonneg_right hm hφ.le) (by positivity) hd'
       _ = _ := by ring

theorem principal_half_tail (N : ℝ) {q : ℕ} (hq : 0<q) {R s : ℝ} (hR : 0<R)
    (hs : |s| = 1) :
    (∫ t in Ioi R, ‖principalWave N q (s*t)‖^3) ≤
      1 / (2*((q.totient:ℝ)*(2*π))^3*R^2) := by
  let A := (q.totient:ℝ)*(2*π)
  have hφ : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hA : 0<A := by dsimp [A]; positivity
  have hg := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3:ℝ)< -1) hR).const_mul (1/A^3)
  calc _ ≤ ∫ t in Ioi R, (1/A^3)*t^(-3:ℝ) := by
         apply integral_mono_of_nonneg (Eventually.of_forall (fun t => by positivity)) hg
         filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
         have ht' := hR.trans ht
         have ha : |s*t| = t := by rw [abs_mul, hs,one_mul,abs_of_pos ht']
         have hp := principal_off_axis (N := N) (β := s*t) hq (by rwa [ha])
         rw [ha] at hp
         apply (pow_le_pow_left₀ (norm_nonneg _) hp 3).trans_eq
         rw [Real.rpow_neg ht'.le]
         norm_num [A] <;> ring
       _ = _ := by
         rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hR]
         norm_num [Real.rpow_neg hR.le,A] <;> ring

theorem principal_two_tails {N : ℝ} (hN : 1<N) {q : ℕ} (hq : 0<q) :
    (∫ t in Ioi (radius N q), ‖principalWave N q t‖^3) +
      (∫ t in Ioi (radius N q), ‖principalWave N q (-t)‖^3) ≤
      N^2/(32*π^3*(Real.log N)^2*q.totient) := by
  have hl := Real.log_pos hN
  have hn : 0<N := by linarith
  have hφ : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hr : 0<radius N q := by unfold radius; positivity
  have h₁ := principal_half_tail N hq hr (by norm_num : |(1:ℝ)|=1)
  have h₂ := principal_half_tail N hq hr (by norm_num : |(-1:ℝ)|=1)
  simp only [one_mul, neg_one_mul] at h₁ h₂
  apply (add_le_add h₁ h₂).trans_eq
  unfold radius
  field_simp
  <;> ring

theorem sum_principal_tails_from_two_e19 {N : ℝ} (hN : (2*10^19)≤N) :
    (∑ q ∈ Icc 1 ⌊modulusCutoff N⌋₊, (q.totient:ℝ) *
      ((∫ t in Ioi (radius N q), ‖principalWave N q t‖^3) +
       (∫ t in Ioi (radius N q), ‖principalWave N q (-t)‖^3))) ≤ 0.00112*N^2 := by
  have hn : 1<N := lt_of_lt_of_le (by norm_num) hN
  have hl := Real.log_pos hn
  have hQ : (⌊modulusCutoff N⌋₊:ℝ) ≤ 1.1*(Real.log N)^2 :=
    Nat.floor_le (by unfold modulusCutoff; positivity)
  calc _ ≤ ∑ _q ∈ Icc 1 ⌊modulusCutoff N⌋₊, N^2/(32*π^3*(Real.log N)^2) := by
         apply sum_le_sum
         intro q hq
         have hp : 0<q := (Finset.mem_Icc.mp hq).1
         have hφ : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr hp
         apply (mul_le_mul_of_nonneg_left (principal_two_tails hn hp) hφ.le).trans_eq
         field_simp
       _ ≤ _ := by
         simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
         rw [mul_div_assoc', div_le_iff₀ (by positivity)]
         have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3.14) (by linarith [Real.pi_gt_d6] : 3.14 ≤ π) 3
         have hc : 1.1 ≤ 0.00112*32*π^3 := by linarith
         calc _ ≤ (1.1*(Real.log N)^2)*N^2 := mul_le_mul_of_nonneg_right hQ (sq_nonneg _)
              _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg (Real.log N)) (sq_nonneg N))]

theorem sum_principal_tails {N : ℝ} (hN : 10^20≤N) :
    (∑ q ∈ Icc 1 ⌊modulusCutoff N⌋₊, (q.totient:ℝ) *
      ((∫ t in Ioi (radius N q), ‖principalWave N q t‖^3) +
       (∫ t in Ioi (radius N q), ‖principalWave N q (-t)‖^3))) ≤ 0.00112*N^2 :=
  sum_principal_tails_from_two_e19 ((by norm_num : (2:ℝ)*10^19 ≤ 10^20).trans hN)

end GoldbachEnergy
end

-- LaplaceCube
noncomputable section
open Filter MeasureTheory Set Real
open scoped Topology FourierTransform

namespace GoldbachEnergy

theorem integrable_power_decay (k : ℕ) {z : ℂ} (hz : z.re < 0) :
    IntegrableOn (fun t : ℝ => (t:ℂ)^k * Complex.exp (z*t)) (Ioi 0) := by
  have hh := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k:ℝ)) (b := -z.re)
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num) (by linarith)
  apply (integrable_norm_iff (by fun_prop)).mp
  apply hh.congr_fun _ measurableSet_Ioi
  intro t ht
  change 0 < t at ht
  simp [Complex.norm_exp,Complex.mul_re,Real.rpow_natCast,abs_of_pos ht]

private theorem limit_power_decay (k : ℕ) {z : ℂ} (hz : z.re < 0) :
    Tendsto (fun t : ℝ => (t:ℂ)^k * Complex.exp (z*t)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) (-z.re) (by linarith)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp [Complex.norm_exp,Complex.mul_re,Real.rpow_natCast,abs_of_pos ht]

theorem laplace_square {z : ℂ} (hz : z.re < 0) :
    (∫ t : ℝ in Ioi 0, (t:ℂ)^2*Complex.exp (z*t)) = -2/z^3 := by
  have hz0 : z ≠ 0 := by rintro rfl; simpa using hz
  let F := fun t : ℂ => (t^2/z - 2*t/z^2 + 2/z^3)*Complex.exp (z*t)
  have hd (t : ℂ) : HasDerivAt F (t^2*Complex.exp (z*t)) t := by
    unfold F
    have h := (((((hasDerivAt_id t).pow 2).div_const z).sub
      (((hasDerivAt_id t).const_mul 2).div_const (z^2))).add_const (2/z^3)).mul
      ((Complex.hasDerivAt_exp _).comp t ((hasDerivAt_id t).const_mul z))
    change HasDerivAt (fun x : ℂ => (x^2/z - 2*x/z^2 + 2/z^3)*Complex.exp (z*x)) _ t
    apply h.congr_deriv
    dsimp
    field_simp [hz0] <;> ring
  have h₂ := (limit_power_decay 2 hz).div_const z
  have h₁ := ((limit_power_decay 1 hz).const_mul 2).div_const (z^2)
  have h₀ := (limit_power_decay 0 hz).const_mul (2/z^3)
  have ht : Tendsto (fun t : ℝ => F t) atTop (𝓝 0) := by
    convert (h₂.sub h₁).add h₀ using 1
    · ext t; dsimp [F]; ring
    · simp
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := fun t : ℝ => F t) (fun t _ => (hd t).comp_ofReal) (integrable_power_decay 2 hz) ht
  simpa [F,neg_div] using h

end GoldbachEnergy
end

-- PrincipalTransform
noncomputable section
open MeasureTheory Filter Set Real TernaryGoldbach
open scoped FourierTransform Topology

namespace GoldbachEnergy

def centralDen (a u : ℝ) : ℂ := (a:ℂ)-((2*π*u:ℝ):ℂ)*Complex.I

private def density (a : ℝ) : ℝ → ℂ :=
  (Ioi (0:ℝ)).indicator (fun t : ℝ => (t:ℂ)^2 * Complex.exp ((-(a:ℂ))*t) / 2)

private theorem integrable_density {a : ℝ} (ha : 0<a) : Integrable (density a) := by
  apply (integrable_indicator_iff measurableSet_Ioi).mpr
  have h := integrable_power_decay 2 (z := -(a:ℂ)) (by simpa)
  exact h.div_const 2

private theorem norm_centralDen (a u : ℝ) :
    |a| ≤ ‖centralDen a u‖ ∧ 2*π*|u| ≤ ‖centralDen a u‖ := by
  exact ⟨by simpa [centralDen] using Complex.abs_re_le_norm (centralDen a u),
    by simpa [centralDen,abs_mul,abs_of_pos Real.pi_pos] using Complex.abs_im_le_norm (centralDen a u)⟩

theorem integrable_invDen {a : ℝ} (ha : 0<a) :
    Integrable (fun u : ℝ => (1:ℂ)/(centralDen a u)^3) := by
  have hd (u : ℝ) : a ≤ ‖centralDen a u‖ := by simpa [abs_of_pos ha] using (norm_centralDen a u).1
  have hd0 (u : ℝ) : centralDen a u ≠ 0 := norm_pos_iff.mp (ha.trans_le (hd u))
  have hcont : Continuous (fun u : ℝ => (1:ℂ)/(centralDen a u)^3) := by
    unfold centralDen at *; fun_prop (disch := aesop)
  apply (integrable_inv_one_add_sq.const_mul (1/a^3+1/a)).mono' hcont.aestronglyMeasurable
  apply Eventually.of_forall
  intro u
  have hm := (norm_centralDen a u).2
  have huc : |u| ≤ ‖centralDen a u‖ := by
    calc |u| ≤ (2*π)*|u| := le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])
         _ ≤ _ := hm
  have hu : u^2 ≤ ‖centralDen a u‖^2 := by simpa using pow_le_pow_left₀ (abs_nonneg u) huc 2
  have h₁ : 1 ≤ (1/a^3)*‖centralDen a u‖^3 := by
    rw [one_div_mul_eq_div,le_div_iff₀ (by positivity)]
    simpa using pow_le_pow_left₀ ha.le (hd u) 3
  have h₂ : u^2 ≤ (1/a)*‖centralDen a u‖^3 := by
    rw [one_div_mul_eq_div,le_div_iff₀ ha]
    calc _ ≤ ‖centralDen a u‖^2 * ‖centralDen a u‖ := mul_le_mul hu (hd u) ha.le (sq_nonneg _)
         _ = _ := by ring
  simp only [norm_div, norm_one,norm_pow]
  rw [← div_eq_mul_inv,div_le_div_iff₀ (pow_pos (ha.trans_le (hd u)) _) (by positivity)]
  linarith only [h₁,h₂]

private theorem transform_density {a : ℝ} (ha : 0<a) (u : ℝ) :
    𝓕⁻ (density a) u = 1 / centralDen a u ^ 3 := by
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  let z := -centralDen a u
  have hz : z.re < 0 := by simpa [z,centralDen]
  have he : (fun t : ℝ => Complex.exp ((↑(-2*π*t*(-u)):ℂ)*Complex.I) * density a t) =
      (Ioi (0:ℝ)).indicator (fun t : ℝ => (t:ℂ)^2 * Complex.exp (z*t) / 2) := by
    funext t
    by_cases ht : t ∈ Ioi (0:ℝ)
    · simp only [density, indicator_of_mem ht]
      rw [mul_div_assoc', mul_left_comm, ← Complex.exp_add]
      congr 3
      dsimp [z,centralDen]; push_cast; ring
    · simp [density, indicator_of_notMem ht]
  rw [he,integral_indicator measurableSet_Ioi, integral_div,laplace_square hz]
  dsimp [z]; ring

set_option maxHeartbeats 12000000 in
theorem central_integral {a y : ℝ} (ha : 0<a) (hy : 0<y) :
    (∫ u : ℝ, (1/centralDen a u^3) * e (-y*u)) =
      (y:ℂ)^2 * Complex.exp (-(a:ℂ)*y) / 2 := by
  have hi : Integrable (𝓕⁻ (density a)) := by
    simpa only [funext (transform_density ha)] using integrable_invDen ha
  have hc : ContinuousAt (density a) y := by
    apply ContinuousAt.congr_of_eventuallyEq (f := fun t : ℝ => (t:ℂ)^2 * Complex.exp ((-(a:ℂ))*t) / 2)
      (by fun_prop)
    filter_upwards [Ioi_mem_nhds hy] with t ht using indicator_of_mem ht _
  have hforward : Integrable (𝓕 (density a)) := by
    simpa only [Real.fourierInv_eq_fourier_neg,neg_neg] using hi.comp_neg
  have h := (integrable_density ha).fourier_fourierInv_eq hforward hc
  have hv : density a y = (y:ℂ)^2 * Complex.exp (-(a:ℂ)*y) / 2 :=
    indicator_of_mem (show y ∈ Ioi (0:ℝ) from hy) _
  rw [Real.fourier_real_eq_integral_exp_smul,hv] at h
  calc
    _ = ∫ u : ℝ, Complex.exp (↑(-2*π*u*y)*Complex.I) • 𝓕⁻ (density a) u := by
      apply integral_congr_ae
      filter_upwards with u
      rw [transform_density ha,smul_eq_mul]
      have he : e (-y*u) = Complex.exp (↑(-2*π*u*y)*Complex.I) := by
        unfold e
        apply congrArg Complex.exp
        push_cast
        ring
      rw [he,mul_comm]
    _ = _ := h

end GoldbachEnergy
end

-- PrincipalMajor
noncomputable section
open Real MeasureTheory Finset ArithmeticFunction TernaryGoldbach Filter
open scoped ArithmeticFunction.Moebius

namespace GoldbachEnergy

def ratAmplitude (q : ℕ) : ℂ := ((μ q : ℂ)/q.totient)^3
def centrePhase (N q : ℕ) : ℂ :=
  ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q), e (-(N*((b:ℝ)/q)))
def localCube (N : ℝ) (q : ℕ) (u : ℝ) : ℂ :=
  principalWave N q u ^ 3 * e (-N*u)
def restrictedModel (N : ℕ) : ℂ :=
  ∑ q ∈ Icc 1 ⌊modulusCutoff N⌋₊, centrePhase N q *
    ∫ u in Set.Ioc (-radius N q) (radius N q), localCube N q u

theorem localCube_eq (N : ℝ) (q : ℕ) (u : ℝ) :
    localCube N q u = ratAmplitude q * ((1/centralDen (1/N) u^3)*e (-N*u)) := by
  unfold localCube principalWave centralDen ratAmplitude
  push_cast
  simp [div_eq_mul_inv,mul_pow,← inv_pow,mul_assoc]

theorem integrable_localCube {N : ℝ} (hN : 0<N) (q : ℕ) : Integrable (localCube N q) := by
  simp_rw [funext (localCube_eq N q)]
  apply Integrable.const_mul
  apply (integrable_invDen (one_div_pos.mpr hN)).mul_bdd (c := 1)
  · exact (continuous_e.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun u => (norm_e _).le

theorem localCube_full {N : ℝ} (hN : 0<N) (q : ℕ) :
    (∫ u : ℝ, localCube N q u) = ratAmplitude q * ((N^2/(2*Real.exp 1) : ℝ):ℂ) := by
  simp_rw [localCube_eq, integral_const_mul, central_integral (one_div_pos.mpr hN) hN]
  have ha : (-(↑(1/N):ℂ))*(N:ℂ) = -1 := by push_cast; field_simp [show (N:ℂ) ≠ 0 by exact_mod_cast hN.ne']
  rw [ha, ← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_exp,Real.exp_neg]
  push_cast; ring

theorem localCube_window_error {N : ℝ} (hN : 1<N) (q : ℕ) (hq : 0<q) :
    ‖(∫ u in Set.Ioc (-radius N q) (radius N q), localCube N q u) - ∫ u, localCube N q u‖ ≤
    (∫ t in Set.Ioi (radius N q), ‖principalWave N q t‖^3) +
    (∫ t in Set.Ioi (radius N q), ‖principalWave N q (-t)‖^3) := by
  let R := radius N q
  have hi := integrable_localCube (show 0<N by linarith) q
  have hφ : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hR : 0 ≤ R := by dsimp [R,radius]; positivity [Real.log_pos hN]
  have hc : (Set.Ioc (-R) R)ᶜ = Set.Iic (-R) ∪ Set.Ioi R := by
    ext t; simp only [Set.mem_compl_iff, Set.mem_Ioc,Set.mem_union,Set.mem_Iic,Set.mem_Ioi]; grind
  have hd : Disjoint (Set.Iic (-R)) (Set.Ioi R) := by
    apply Set.disjoint_left.mpr
    intro t h₁ h₂
    change t ≤ -R at h₁
    change R < t at h₂
    linarith
  rw [← integral_add_compl (s := Set.Ioc (-R) R) measurableSet_Ioc hi, sub_add_cancel_left, norm_neg]
  rw [hc, setIntegral_union hd measurableSet_Ioi hi.integrableOn hi.integrableOn]
  apply (norm_add_le _ _).trans
  rw [add_comm]
  apply add_le_add
  · simpa [localCube,norm_mul,norm_e] using (show ‖∫ t in Set.Ioi R, localCube N q t‖ ≤ ∫ t in Set.Ioi R, ‖localCube N q t‖ from norm_integral_le_integral_norm _)
  · rw [← integral_comp_neg_Ioi R (localCube N q)]
    simpa [localCube,norm_mul,norm_e] using (show ‖∫ t in Set.Ioi R, localCube N q (-t)‖ ≤ ∫ t in Set.Ioi R, ‖localCube N q (-t)‖ from norm_integral_le_integral_norm _)

theorem norm_centrePhase (N q : ℕ) : ‖centrePhase N q‖ ≤ q.totient := by
  unfold centrePhase
  apply (norm_sum_le _ _).trans_eq
  simp [norm_e,Nat.totient_eq_card_coprime,Nat.coprime_comm]

theorem restrictedModel_error_from_two_e19 {N : ℕ} (hN : (2*10^19) ≤ N) :
    ‖restrictedModel N - (∑ q ∈ Icc 1 ⌊modulusCutoff N⌋₊,
      GoldbachSingular.fourierCoefficient N q) * (((N:ℝ)^2/(2*Real.exp 1):ℝ):ℂ)‖ ≤
      0.00112*(N:ℝ)^2 := by
  have hn : 1<(N:ℝ) := by exact_mod_cast (show 1<N by omega)
  have hM (q : ℕ) : GoldbachSingular.fourierCoefficient N q * (((N:ℝ)^2/(2*Real.exp 1):ℝ):ℂ) =
      centrePhase N q * ∫ u, localCube N q u := by
    rw [localCube_full (show 0<(N:ℝ) by linarith)]
    change (ratAmplitude q * centrePhase N q) * _ = _
    ring
  unfold restrictedModel
  rw [sum_mul]
  simp_rw [hM]
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (sum_principal_tails_from_two_e19 (by exact_mod_cast hN))
  apply sum_le_sum
  intro q hq
  rw [norm_mul]
  exact mul_le_mul (norm_centrePhase N q) (localCube_window_error hn q (mem_Icc.mp hq).1)
    (norm_nonneg _) (by positivity)

theorem restrictedModel_error {N : ℕ} (hN : 10^20 ≤ N) :
    ‖restrictedModel N - (∑ q ∈ Icc 1 ⌊modulusCutoff N⌋₊,
      GoldbachSingular.fourierCoefficient N q) * (((N:ℝ)^2/(2*Real.exp 1):ℝ):ℂ)‖ ≤
      0.00112*(N:ℝ)^2 :=
  restrictedModel_error_from_two_e19 ((by norm_num : (2:ℕ)*10^19 ≤ 10^20).trans hN)

end GoldbachEnergy
end

-- RouteOnArcs
noncomputable section
open Real MeasureTheory TernaryGoldbach GoldbachEnergy
namespace GoldbachRoute

def TwistedEstimate (N : ℕ) : Prop :=
  ∀ α ∈ minorArcs N, ∃ r : ℚ, (r.den:ℝ) ≤ approximationOrder N ∧
    |α-r| ≤ 1/(approximationOrder N*r.den) ∧
    ‖wave N α - principalWave N r.den (α-r)‖ ≤ 0.1795*N/Real.log N

def CentralExpansion (N : ℕ) : Prop :=
  ∃ θ₁ θ₂ : ℝ, |θ₁| ≤ 1 ∧ |θ₂| ≤ 1 ∧
    (∫ x in Set.Ioc (0:ℝ) 1 \ minorArcs N, integrand N x).re =
      (∑ q ∈ Finset.Icc 1 ⌊modulusCutoff N⌋₊, GoldbachSingular.fourierCoefficient N q).re /
      exp 1 * ((N:ℝ)^2/2+8*θ₁*N) + 0.04*θ₂*(N:ℝ)^2

def MinorEstimate (N : ℕ) : Prop :=
  ∀ α ∈ minorArcs N, ‖wave N α‖ ≤ 0.2675*N/Real.log N

theorem large_of_pointwise
    (h : ∀ N : ℕ, Odd N → 10^20 ≤ N → CentralExpansion N ∧ MinorEstimate N) :
    TernaryGoldbachFrom (10^20) := by
  intro N ho hn
  obtain ⟨hmajor,hminor⟩ := h N ho hn
  have hn' : (10:ℝ)^20 ≤ N := by exact_mod_cast hn
  have hL := LeanLab.Zinoviev1997.log_1e20_ge.trans (Real.log_le_log (by norm_num) hn')
  have hQ : 400 ≤ ⌊modulusCutoff N⌋₊ := by
    apply Nat.le_floor
    unfold modulusCutoff
    nlinarith only [sq_nonneg (Real.log N-46),hL]
  exact three_primes_from_expansion ho hn hQ (measurable_minorArcs N) Set.sdiff_subset hminor hmajor

theorem large_on_rational_arcs
    (h : ∀ N : ℕ, Odd N → 10^20 ≤ N → CentralExpansion N ∧ TwistedEstimate N) :
    TernaryGoldbachFrom (10^20) := by
  apply large_of_pointwise
  intro N ho hn
  obtain ⟨hmajor,hminor⟩ := h N ho hn
  have hn' : (10:ℝ)^20 ≤ N := by exact_mod_cast hn
  refine ⟨hmajor,?_⟩
  intro α hα
  obtain ⟨r,_,_,hr⟩ := hminor α hα
  have hp := principal_on_minor hn' hα r
  have ht := norm_add_le (wave N α-principalWave N r.den (α-r)) (principalWave N r.den (α-r))
  rw [sub_add_cancel] at ht
  calc _ ≤ _ := ht.trans (add_le_add hr hp)
       _ = _ := by ring

end GoldbachRoute
end

-- ModelRoute
noncomputable section
open MeasureTheory Real Finset TernaryGoldbach GoldbachEnergy

namespace GoldbachRoute

theorem restricted_model_lower {N : ℕ} (ho : Odd N) (hn : 10^20 ≤ N) :
    0.2287*(N:ℝ)^2 < (restrictedModel N).re := by
  have hn' : (10:ℝ)^20 ≤ N := by exact_mod_cast hn
  have hp : 0<(N:ℝ) := lt_of_lt_of_le (by norm_num) hn'
  have hL := LeanLab.Zinoviev1997.log_1e20_ge.trans (Real.log_le_log (by norm_num) hn')
  have hQ : 400 ≤ ⌊modulusCutoff N⌋₊ := by
    apply Nat.le_floor
    unfold modulusCutoff
    nlinarith only [sq_nonneg (Real.log N-46),hL]
  let S := ∑ q ∈ Icc 1 ⌊modulusCutoff N⌋₊, GoldbachSingular.fourierCoefficient N q
  have hS : 1.25 ≤ S.re := GoldbachSingular.truncated_ramanujan_lower ho hQ
  have he : 0.22983 < S.re/(2*exp 1) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith [exp_one_lt_d9]
  have herr := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans (restrictedModel_error hn))
  change -(0.00112*(N:ℝ)^2) ≤ (restrictedModel N-S*(((N:ℝ)^2/(2*exp 1):ℝ):ℂ)).re at herr
  rw [Complex.sub_re,Complex.mul_re] at herr
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at herr
  rw [show S.re*((N:ℝ)^2/(2*exp 1)) = (S.re/(2*exp 1))*(N:ℝ)^2 by ring] at herr
  linarith only [herr,mul_lt_mul_of_pos_right he (sq_pos_of_pos hp),sq_pos_of_pos hp]

theorem primes_of_model_comparison {N : ℕ} (ho : Odd N) (hn : 10^20 ≤ N) {c d : ℝ}
    (hc : 0 ≤ c) (hbudget : 0.705*c+d+0.001 ≤ 0.2287)
    (hmin : ∀ u ∈ minorArcs N, ‖wave N u‖ ≤ c*N/Real.log N)
    (hmaj : (restrictedModel N).re - d*(N:ℝ)^2 ≤
      (∫ u in Set.Ioc (0:ℝ) 1 \ minorArcs N, integrand N u).re) : IsSumOfThreePrimes N := by
  apply three_primes_from_arc_bounds (m := 0.2287-d) hc (by linarith) N hn
    (measurable_minorArcs N) Set.sdiff_subset hmin
  linarith only [restricted_model_lower ho hn,hmaj]

end GoldbachRoute
end

-- LowerModel
noncomputable section
open MeasureTheory Real Finset TernaryGoldbach GoldbachEnergy

namespace GoldbachRoute

theorem restricted_model_lower_from_two_e19 {N : ℕ} (ho : Odd N) (hn : 2*10^19 ≤ N) :
    0.2287*(N:ℝ)^2 < (restrictedModel N).re := by
  have hn' : 2*(10:ℝ)^19 ≤ N := by exact_mod_cast hn
  have hp : 0<(N:ℝ) := lt_of_lt_of_le (by norm_num) hn'
  have hL : 44 ≤ Real.log N := by
    apply (Real.le_log_iff_exp_le hp).mpr
    calc Real.exp 44 = Real.exp 1^44 := by rw [← Real.exp_nat_mul]; norm_num
         _ ≤ (2.7182818286:ℝ)^44 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le _
         _ ≤ 2*10^19 := by norm_num
         _ ≤ _ := hn'
  have hQ : 400 ≤ ⌊modulusCutoff N⌋₊ := by
    apply Nat.le_floor
    unfold modulusCutoff
    nlinarith only [sq_nonneg (Real.log N-44),hL]
  let S := ∑ q ∈ Icc 1 ⌊modulusCutoff N⌋₊, GoldbachSingular.fourierCoefficient N q
  have hS : 1.25 ≤ S.re := GoldbachSingular.truncated_ramanujan_lower ho hQ
  have he : 0.22983 < S.re/(2*exp 1) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith [exp_one_lt_d9]
  have herr := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans (restrictedModel_error_from_two_e19 hn))
  change -(0.00112*(N:ℝ)^2) ≤ (restrictedModel N-S*(((N:ℝ)^2/(2*exp 1):ℝ):ℂ)).re at herr
  rw [Complex.sub_re,Complex.mul_re] at herr
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at herr
  rw [show S.re*((N:ℝ)^2/(2*exp 1)) = (S.re/(2*exp 1))*(N:ℝ)^2 by ring] at herr
  linarith only [herr,mul_lt_mul_of_pos_right he (sq_pos_of_pos hp),sq_pos_of_pos hp]

theorem primes_from_two_e19_comparison {N : ℕ} (ho : Odd N) (hn : 2*10^19 ≤ N)
    (hmin : ∀ u ∈ minorArcs N, ‖wave N u‖ ≤ 0.315*N/Real.log N)
    (hmaj : (restrictedModel N).re - 0.005*(N:ℝ)^2 ≤
      (∫ u in Set.Ioc (0:ℝ) 1 \ minorArcs N, integrand N u).re) : IsSumOfThreePrimes N := by
  by_cases hbig : 10^20 ≤ N
  · exact primes_of_model_comparison ho hbig (by norm_num) (by norm_num) hmin hmaj
  apply three_primes_from_bounded_arcs (c:=0.315) (m:=0.2287-0.005) (by norm_num)
    (by norm_num) N hn (by omega) (measurable_minorArcs N) Set.sdiff_subset hmin
  linarith only [restricted_model_lower_from_two_e19 ho hn,hmaj]

end GoldbachRoute
end

-- ArcTranslation
noncomputable section
open Real MeasureTheory TernaryGoldbach

namespace GoldbachEnergy

def translatedCube (N : ℕ) (q : ℕ) (a x : ℝ) : ℂ :=
  principalWave N q (x-a)^3*e (-(N*x))

set_option maxHeartbeats 12000000 in
theorem translated_integral {lo hi : ℝ} (h : lo ≤ hi) (N q : ℕ) (a : ℝ) :
    (∫ x in Set.Ioc (a+lo) (a+hi), translatedCube N q a x) =
      e (-(N*a))*∫ t in Set.Ioc lo hi, localCube N q t := by
  have he (x : ℝ) : translatedCube N q a x = e (-(N*a))*localCube N q (x-a) := by
    unfold translatedCube localCube
    rw [show (-(N*x):ℝ) = -(N*a)+(-N*(x-a)) by ring,e_add]; ring
  rw [funext he,integral_const_mul]
  apply congrArg (fun z : ℂ => e (-(N*a))*z)
  rw [← intervalIntegral.integral_of_le (add_le_add (le_refl a) h), ← intervalIntegral.integral_of_le h]
  rw [intervalIntegral.integral_comp_sub_right]
  simp only [add_sub_cancel_left]

theorem endpoint_phase (N : ℕ) : e (-(N*(1:ℝ)))=1 := by
  rw [mul_one]
  rw [e,show 2*(π:ℂ)*Complex.I*((-(N:ℝ):ℝ):ℂ) = (-(N:ℤ):ℤ)*(2*π*Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I (-(N:ℤ))

theorem endpoint_halves {R : ℝ} (hr : 0≤R) {N : ℕ} (hn : 0<N) :
    (∫ x in Set.Ioc 0 R, translatedCube N 1 0 x) +
    (∫ x in Set.Ioc (1-R) 1, translatedCube N 1 1 x) =
    ∫ x in Set.Ioc (-R) R, localCube N 1 x := by
  have hpos := translated_integral (lo := 0) (hi := R) hr N 1 0
  have hneg := translated_integral (lo := -R) (hi := 0) (neg_nonpos.mpr hr) N 1 1
  simp only [zero_add,mul_zero,neg_zero,e_zero,one_mul] at hpos
  simp only [add_zero,← sub_eq_add_neg,endpoint_phase,one_mul] at hneg
  rw [hpos,hneg,add_comm,← intervalIntegral.integral_of_le (neg_nonpos.mpr hr),
    ← intervalIntegral.integral_of_le hr,← intervalIntegral.integral_of_le (by linarith : -R≤R)]
  exact intervalIntegral.integral_add_adjacent_intervals
    (integrable_localCube (by exact_mod_cast hn) 1).intervalIntegrable
    (integrable_localCube (by exact_mod_cast hn) 1).intervalIntegrable

end GoldbachEnergy
end

-- ArcSeparation
noncomputable section
open Real Set

namespace GoldbachEnergy

theorem log_two_e19 {N : ℝ} (hn : 2*10^19 ≤ N) : 44 ≤ Real.log N := by
  have hn0 : 0<N := lt_of_lt_of_le (by norm_num) hn
  apply (Real.le_log_iff_exp_le hn0).mpr
  calc Real.exp 44 = Real.exp 1^44 := by rw [← Real.exp_nat_mul]; norm_num
       _ ≤ (2.7182818286:ℝ)^44 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le _
       _ ≤ 2*10^19 := by norm_num
       _ ≤ _ := hn

theorem separation_budget_from_two_e19 {N : ℝ} (hn : (2*10^19) ≤ N) :
    4*Real.log N*(modulusCutoff N)^2 < N := by
  have h0 : 0<N := lt_of_lt_of_le (by norm_num) hn
  have hl := log_two_e19 hn
  have hL : 0<Real.log N := by linarith
  have h := Real.pow_div_factorial_le_exp (Real.log N) hL.le 9
  rw [Real.exp_log h0] at h
  have hf : ((9:ℕ).factorial : ℝ) = 362880 := by norm_num [Nat.factorial]
  rw [hf] at h
  have h₄ := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤44) hl 4
  have ht : 4.84*362880 < (Real.log N)^4 := by linarith
  have h₅ : 0 < (Real.log N)^5 := by positivity
  unfold modulusCutoff
  nlinarith only [mul_lt_mul_of_pos_right ht h₅,h]

theorem separation_budget {N : ℝ} (hn : 10^20 ≤ N) :
    4*Real.log N*(modulusCutoff N)^2 < N :=
  separation_budget_from_two_e19 ((by norm_num : (2:ℝ)*10^19 ≤ 10^20).trans hn)

theorem rat_distance_lower {r s : ℚ} (hrs : r ≠ s) :
    1/((r.den:ℝ)*s.den) ≤ |(r:ℝ)-s| := by
  have hdet : r.num*(s.den:ℤ)-s.num*(r.den:ℤ) ≠ 0 :=
    sub_ne_zero.mpr (fun h => hrs (Rat.eq_iff_mul_eq_mul.mpr h))
  have hInt : (1:ℤ) ≤ |r.num*(s.den:ℤ)-s.num*(r.den:ℤ)| := by
    have hp := abs_pos.mpr hdet
    omega
  have hR : (1:ℝ) ≤ |(r.num:ℝ)*s.den-s.num*r.den| := by exact_mod_cast hInt
  have hr : 0 < (r.den:ℝ) := by exact_mod_cast r.pos
  have hs : 0 < (s.den:ℝ) := by exact_mod_cast s.pos
  rw [div_le_iff₀ (mul_pos hr hs)]
  have he : ((r:ℝ)-(s:ℝ))*((r.den:ℝ)*s.den) = (r.num:ℝ)*s.den-s.num*r.den := by
    rw [Rat.cast_def,Rat.cast_def]
    push_cast
    field_simp
  simpa [← he,abs_mul,abs_of_pos hr,abs_of_pos hs,mul_assoc] using hR

theorem disjoint_central_windows_from_two_e19 {N : ℝ} (hn : (2*10^19) ≤ N) {r s : ℚ} (hrs : r ≠ s)
    (hr : (r.den:ℝ) ≤ modulusCutoff N) (hs : (s.den:ℝ) ≤ modulusCutoff N) :
    Disjoint (Icc ((r:ℝ)-radius N r.den) ((r:ℝ)+radius N r.den))
      (Icc ((s:ℝ)-radius N s.den) ((s:ℝ)+radius N s.den)) := by
  have hn0 : 0<N := lt_of_lt_of_le (by norm_num) hn
  have hL := Real.log_pos (show 1<N from lt_of_lt_of_le (by norm_num) hn)
  have hden (a : ℚ) : 0<(a.den:ℝ) := by exact_mod_cast a.pos
  have hφ (a : ℚ) : (1:ℝ) ≤ a.den.totient := by exact_mod_cast Nat.totient_pos.mpr a.pos
  have hrad (a : ℚ) : radius N a.den ≤ 2*Real.log N/N := by
    apply div_le_div_of_nonneg_left (by positivity) hn0
    simpa using mul_le_mul_of_nonneg_right (hφ a) hn0.le
  have hsmall : 4*Real.log N/N < 1/((r.den:ℝ)*s.den) := by
    rw [div_lt_div_iff₀ hn0 (mul_pos (hden r) (hden s)),one_mul]
    have hprod := mul_le_mul hr hs (hden s).le ((hden r).le.trans hr)
    exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_lt (by simpa [sq] using separation_budget_from_two_e19 hn)
  refine Set.disjoint_left.mpr fun t ht hu => ?_
  have hd := rat_distance_lower hrs
  have hd' : |(r:ℝ)-s| ≤ radius N r.den + radius N s.den := by
    apply abs_le.mpr
    exact ⟨by linarith [ht.1,hu.2,ht.2,hu.1],by linarith [ht.1,hu.2,ht.2,hu.1]⟩
  apply (not_lt_of_ge (hd.trans (hd'.trans ((add_le_add (hrad r) (hrad s)).trans_eq (by ring))))) hsmall

theorem disjoint_central_windows {N : ℝ} (hn : 10^20 ≤ N) {r s : ℚ} (hrs : r ≠ s)
    (hr : (r.den:ℝ) ≤ modulusCutoff N) (hs : (s.den:ℝ) ≤ modulusCutoff N) :
    Disjoint (Icc ((r:ℝ)-radius N r.den) ((r:ℝ)+radius N r.den))
      (Icc ((s:ℝ)-radius N s.den) ((s:ℝ)+radius N s.den)) :=
  disjoint_central_windows_from_two_e19 ((by norm_num : (2:ℝ)*10^19 ≤ 10^20).trans hn) hrs hr hs

end GoldbachEnergy
end

-- ArcCenters
noncomputable section
open Real Set Finset

namespace GoldbachEnergy

def window (N : ℝ) (r : ℚ) : Set ℝ :=
  Icc ((r:ℝ)-radius N r.den) ((r:ℝ)+radius N r.den)

theorem radius_nonneg {N : ℝ} (hn : 1 ≤ N) (q : ℕ) : 0 ≤ radius N q :=
  div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hn))
    (mul_nonneg (Nat.cast_nonneg _) (by linarith))

private theorem one_below_cutoff {N : ℝ} (hn : (2*10^19) ≤ N) : 1 ≤ modulusCutoff N := by
  have h := log_two_e19 hn
  unfold modulusCutoff; nlinarith [sq_nonneg (Real.log N-44)]

theorem centre_in_unit {N α : ℝ} (hn : (2*10^19) ≤ N) {r : ℚ}
    (hr : (r.den:ℝ) ≤ modulusCutoff N) (hx : α ∈ Set.Icc (0:ℝ) 1) (ha : α ∈ window N r) :
    0 ≤ r ∧ r ≤ 1 := by
  have hn1 : 1≤N := le_trans (by norm_num) hn
  have hR := radius_nonneg hn1 r.den
  have hR0 := radius_nonneg hn1 1
  constructor
  · by_contra! h
    have h' : (r:ℝ)<0 := by exact_mod_cast h
    exact Set.disjoint_left.mp (disjoint_central_windows_from_two_e19 hn h.ne hr (s:=0) (by simpa using one_below_cutoff hn))
      (show (0:ℝ) ∈ window N r from ⟨by linarith,le_trans hx.1 ha.2⟩) (by simpa using hR0)
  · by_contra! h
    have h' : 1<(r:ℝ) := by exact_mod_cast h
    exact Set.disjoint_left.mp (disjoint_central_windows_from_two_e19 hn h.ne' hr (s:=1) (by simpa using one_below_cutoff hn))
      (show (1:ℝ) ∈ window N r from ⟨ha.1.trans hx.2,by linarith⟩) (by simpa using hR0)

theorem interior_window {N : ℝ} (hn : (2*10^19) ≤ N) {r : ℚ}
    (hr : (r.den:ℝ) ≤ modulusCutoff N) (h0 : 0 < r) (h1 : r < 1) :
    window N r ⊆ Ioo 0 1 := by
  have hR := radius_nonneg (le_trans (by norm_num) hn : 1≤N)
  have hd0 := Set.disjoint_left.mp (disjoint_central_windows_from_two_e19 hn h0.ne' hr (s:=0) (by simpa using one_below_cutoff hn))
  have hd1 := Set.disjoint_left.mp (disjoint_central_windows_from_two_e19 hn h1.ne hr (s:=1) (by simpa using one_below_cutoff hn))
  have hr0 : 0<(r:ℝ) := by exact_mod_cast h0
  have hr1 : (r:ℝ)<1 := by exact_mod_cast h1
  intro x hx
  constructor
  · by_contra! h
    exact hd0 (show (0:ℝ) ∈ window N r from ⟨hx.1.trans h,by linarith [hR r.den]⟩)
      (by simp [radius_nonneg (le_trans (by norm_num) hn : 1≤N)])
  · by_contra! h
    exact hd1 (show (1:ℝ) ∈ window N r from ⟨by linarith [hR r.den],h.trans hx.2⟩)
      (by simp [radius_nonneg (le_trans (by norm_num) hn : 1≤N)])

end GoldbachEnergy
end

-- MajorEnergy
noncomputable section
open MeasureTheory Real TernaryGoldbach

namespace GoldbachEnergy

theorem cube_difference {a b : ℂ} {E : ℝ} (h : ‖a-b‖ ≤ E) :
    ‖a^3-b^3‖ ≤ 4.5*E*‖a‖^2 + 2.5*E^3 := by
  have hE := (norm_nonneg _).trans h
  have hb : ‖b‖ ≤ ‖a‖+E := by
    have h' := norm_sub_le a (a-b)
    rw [sub_sub_cancel] at h'
    linarith
  rw [show a^3-b^3=(a-b)*(a^2+a*b+b^2) by ring,norm_mul]
  have ht : ‖a^2+a*b+b^2‖ ≤ ‖a‖^2+‖a‖*‖b‖+‖b‖^2 := by
    calc _ ≤ ‖a^2+a*b‖+‖b^2‖ := norm_add_le _ _
         _ ≤ (‖a^2‖+‖a*b‖)+‖b^2‖ := add_le_add (norm_add_le _ _) (le_refl _)
         _ = _ := by rw [norm_pow,norm_pow,norm_mul]
  calc _ ≤ E*(‖a‖^2+‖a‖*‖b‖+‖b‖^2) := mul_le_mul h ht (norm_nonneg _) hE
       _ ≤ E*(‖a‖^2+‖a‖*(‖a‖+E)+(‖a‖+E)^2) := by gcongr
       _ ≤ _ := by nlinarith only [mul_nonneg hE (sq_nonneg (‖a‖-E))]

theorem major_error_of_energy {N : ℝ} (hn : (2*10^19) ≤ N) {S : Set ℝ}
    (hS : MeasurableSet S) (hsub : S ⊆ Set.Ioc 0 1)
    (hlen : volume.real S ≤ 4.4*(Real.log N)^3/N) {P : ℝ → ℂ}
    (hp : ∀ x ∈ S, ‖wave N x-P x‖ ≤ 0.001*N/Real.log N) :
    ‖∫ x in S, ((wave N x)^3-(P x)^3)*e (-N*x)‖ ≤ 0.0032*N^2 := by
  have hn0 : 0<N := lt_of_lt_of_le (by norm_num) hn
  have hL : 0<Real.log N := Real.log_pos (by linarith)
  let E := 0.001*N/Real.log N
  have hE : 0≤E := by dsimp [E]; positivity
  have hw := continuous_wave N hn0
  have hi : IntegrableOn (fun x => ‖wave N x‖^2) (Set.Ioc (0:ℝ) 1) volume := (hw.norm.pow 2).integrableOn_Ioc
  have hei := setIntegral_mono_set hi (ae_of_all _ (fun x => sq_nonneg _)) (ae_of_all _ (fun _ hx => hsub hx))
  have hbound := hei.trans (integral_energy_sharp_from_two_e19 N hn)
  have hsfin : volume S ≠ ⊤ := (measure_mono hsub).trans_lt (by simp) |>.ne
  have hk : IntegrableOn (fun _ : ℝ => 2.5*E^3) S volume := integrableOn_const hsfin
  have hi' := (hi.mono_set hsub).const_mul (4.5*E)
  apply (norm_integral_le_of_norm_le (hi'.add hk) ((ae_restrict_mem hS).mono (fun x hx => ?_))).trans
  · simp only [Pi.add_apply]
    rw [integral_add hi' hk, integral_const_mul, setIntegral_const, smul_eq_mul]
    calc _ ≤ 4.5*E*(0.705*N*Real.log N) + (4.4*(Real.log N)^3/N)*(2.5*E^3) := by gcongr
         _ ≤ _ := by
           dsimp [E]
           rw [show 4.5*(0.001*N/Real.log N)*(0.705*N*Real.log N)+(4.4*(Real.log N)^3/N)*(2.5*(0.001*N/Real.log N)^3) = 0.003172511*N^2 by field_simp; ring]
           exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  · rw [norm_mul,norm_e,mul_one]
    exact cube_difference (hp x hx)

end GoldbachEnergy
end

-- ArcMeasure
noncomputable section
open Real Set Finset MeasureTheory

namespace GoldbachEnergy

def arcNumerators (q : ℕ) := (range q).filter (fun b => q.Coprime b)

def arcAtom (N : ℝ) (q b : ℕ) : Set ℝ :=
  if q=1 then Icc (0:ℝ) (radius N 1) ∪ Icc (1-radius N 1) 1
  else Icc ((b:ℝ)/q-radius N q) ((b:ℝ)/q+radius N q)

theorem major_in_atoms {N : ℝ} (hn : (2*10^19) ≤ N) :
    Set.Ioc (0:ℝ) 1 \ minorArcs N ⊆
      ⋃ q ∈ Finset.Icc 1 ⌊modulusCutoff N⌋₊, ⋃ b ∈ arcNumerators q, arcAtom N q b := by
  intro α hα
  have hh : α ∈ centralArcs N := by
    by_contra h; exact hα.2 ⟨hα.1,h⟩
  obtain ⟨⟨r,hr⟩,hx⟩ := mem_iUnion.mp hh
  have hxu : α ∈ Set.Icc (0:ℝ) 1 := ⟨hα.1.1.le,hα.1.2⟩
  have hc := centre_in_unit hn hr hxu hx
  have hq : r.den ∈ Finset.Icc 1 ⌊modulusCutoff N⌋₊ := Finset.mem_Icc.mpr ⟨r.pos,Nat.le_floor hr⟩
  refine mem_iUnion.mpr ⟨r.den,mem_iUnion.mpr ⟨hq,?_⟩⟩
  have hn0 := Rat.num_nonneg.mpr hc.1
  have hcoef : ((r.num.natAbs:ℕ):ℝ) = r.num := by
    have h := congrArg (fun a : ℤ => (a:ℝ)) (Int.natAbs_of_nonneg hn0)
    simpa only [Int.cast_natCast] using h
  have hfrac : (r:ℝ) = (r.num.natAbs:ℝ)/r.den := by rw [Rat.cast_def,hcoef]
  by_cases hd : r.den = 1
  · refine mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨by simp [arcNumerators,hd],?_⟩⟩
    simp only [arcAtom,hd,if_true]
    have hnum : r.num.natAbs ≤ 1 := by
      have h' : (r:ℝ)≤1 := by exact_mod_cast hc.2
      rw [hfrac,hd,Nat.cast_one,div_one] at h'; exact_mod_cast h'
    have hv : r.num.natAbs = 0 ∨ r.num.natAbs = 1 := by omega
    obtain hh|hh := hv
    · left; refine ⟨hxu.1,?_⟩; simpa [hd,hfrac,hh] using hx.2
    · right; refine ⟨?_,hxu.2⟩; simpa [hd,hfrac,hh] using hx.1
  · have hr1 : r<1 := lt_of_le_of_ne hc.2 (fun e => hd (by simp [e]))
    have hbound : r.num.natAbs < r.den := by
      have h' : (r:ℝ)<1 := by exact_mod_cast hr1
      rw [hfrac,div_lt_iff₀ (by exact_mod_cast r.pos),one_mul] at h'
      exact_mod_cast h'
    refine mem_iUnion.mpr ⟨r.num.natAbs,mem_iUnion.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hbound,r.reduced.symm⟩,?_⟩⟩
    simpa only [arcAtom,if_neg hd,← hfrac] using hx

theorem major_length {N : ℝ} (hn : (2*10^19) ≤ N) :
    volume.real (Set.Ioc (0:ℝ) 1 \ minorArcs N) ≤ 4.4*(Real.log N)^3/N := by
  let Q := ⌊modulusCutoff N⌋₊
  let Iq := Finset.Icc 1 Q
  have hn0 : 0<N := lt_of_lt_of_le (by norm_num) hn
  have hR := radius_nonneg (le_trans (by norm_num) hn : 1≤N)
  have hfin (q b : ℕ) : volume (arcAtom N q b) < ⊤ := by
    unfold arcAtom; split
    · exact measure_union_lt_top measure_Icc_lt_top measure_Icc_lt_top
    · exact measure_Icc_lt_top
  have hlen (q b : ℕ) : volume.real (arcAtom N q b) ≤ 2*radius N q := by
    unfold arcAtom; split
    · rename_i h; subst q
      apply (measureReal_union_le _ _).trans
      rw [Real.volume_real_Icc_of_le (hR _),Real.volume_real_Icc_of_le (by linarith [hR 1])]
      linarith
    · rw [Real.volume_real_Icc_of_le (by linarith [hR q])]; linarith
  have heach (q : ℕ) (hq : q ∈ Iq) : volume.real (⋃ b ∈ arcNumerators q, arcAtom N q b) ≤ 4*Real.log N/N := by
    apply (measureReal_biUnion_finset_le _ _).trans
    apply (sum_le_sum (fun b _ => hlen q b)).trans_eq
    rw [sum_const,nsmul_eq_mul,show (arcNumerators q).card=q.totient from rfl]
    have hf : (q.totient:ℝ)≠0 := by exact_mod_cast (Nat.totient_pos.mpr (Finset.mem_Icc.mp hq).1).ne'
    unfold radius; field_simp; ring
  apply (measureReal_mono (major_in_atoms hn) (by
    apply ne_of_lt; apply measure_biUnion_lt_top Iq.finite_toSet; intro q _
    exact measure_biUnion_lt_top (arcNumerators q).finite_toSet (fun b _ => hfin q b))).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  apply (sum_le_sum heach).trans
  rw [sum_const,nsmul_eq_mul]
  have hQ : (Q:ℝ) ≤ 1.1*(Real.log N)^2 := Nat.floor_le (by unfold modulusCutoff; positivity)
  have hL := Real.log_pos (show 1<N by linarith)
  simp only [Iq,Nat.card_Icc,Nat.add_sub_cancel]
  calc _ ≤ (1.1*(Real.log N)^2)*(4*Real.log N/N) := mul_le_mul_of_nonneg_right hQ (by positivity)
       _ = _ := by ring

end GoldbachEnergy
end

-- ArcUnion
noncomputable section
open Real Set Finset MeasureTheory

namespace GoldbachEnergy

def reducedCentre (q b : ℕ) (hq : 0 < q) (hb : q.Coprime b) : ℚ :=
  ⟨(b:ℤ),q,hq.ne',by simpa using hb.symm⟩

private theorem real_centre (q b : ℕ) (hq : 0<q) (hb : q.Coprime b) :
    ((reducedCentre q b hq hb : ℚ):ℝ) = (b:ℝ)/q := by
  rw [Rat.cast_def]; simp [reducedCentre]

theorem major_eq_atoms {N : ℝ} (hn : 2*10^19 ≤ N) :
    Set.Ioc (0:ℝ) 1 \ minorArcs N =
      ⋃ q ∈ Finset.Icc 1 ⌊modulusCutoff N⌋₊, ⋃ b ∈ arcNumerators q, Set.Ioc (0:ℝ) 1 ∩ arcAtom N q b := by
  ext x
  constructor
  · intro hx
    obtain ⟨q,hq⟩ := mem_iUnion.mp (major_in_atoms hn hx)
    obtain ⟨hq,hidx⟩ := mem_iUnion.mp hq
    obtain ⟨b,hb⟩ := mem_iUnion.mp hidx
    obtain ⟨hb,ha⟩ := mem_iUnion.mp hb
    exact mem_iUnion.mpr ⟨q,mem_iUnion.mpr ⟨hq,mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨hb,hx.1,ha⟩⟩⟩⟩
  · intro hx
    obtain ⟨q,hq⟩ := mem_iUnion.mp hx
    obtain ⟨hq,hidx⟩ := mem_iUnion.mp hq
    obtain ⟨b,hb⟩ := mem_iUnion.mp hidx
    obtain ⟨hb,hx,ha⟩ := mem_iUnion.mp hb
    have hlim : (q:ℝ) ≤ modulusCutoff N := (Nat.le_floor_iff (by unfold modulusCutoff; positivity)).mp (Finset.mem_Icc.mp hq).2
    have hq0 : 0<q := (Finset.mem_Icc.mp hq).1
    have hred := (mem_filter.mp hb).2
    have take (r : ℚ) (hr : (r.den:ℝ)≤ modulusCutoff N) (hwin : x ∈ window N r) : x ∈ centralArcs N :=
      mem_iUnion.mpr ⟨⟨r,hr⟩,hwin⟩
    refine ⟨hx,fun hm => hm.2 ?_⟩
    by_cases h : q=1
    · subst q; rw [arcAtom,if_pos rfl] at ha
      have hR := radius_nonneg (le_trans (by norm_num) hn : 1≤N) 1
      rcases ha with ha|ha
      · apply take 0 (by simpa using hlim)
        change x ∈ Set.Icc ((0:ℚ)-radius N (0:ℚ).den) ((0:ℚ)+radius N (0:ℚ).den)
        simp only [Rat.cast_zero,Rat.den_zero,zero_sub,zero_add,Set.mem_Icc]
        exact ⟨by linarith [ha.1],ha.2⟩
      · apply take 1 (by simpa using hlim)
        change x ∈ Set.Icc ((1:ℚ)-radius N (1:ℚ).den) ((1:ℚ)+radius N (1:ℚ).den)
        simp only [Rat.cast_one,Rat.den_one,Set.mem_Icc]
        exact ⟨ha.1,by linarith [ha.2]⟩
    · apply take (reducedCentre q b hq0 hred) hlim
      change x ∈ Set.Icc (_-radius N q) (_+radius N q)
      rw [real_centre]
      simpa only [arcAtom,if_neg h] using ha

end GoldbachEnergy
end

-- AtomIntegral
noncomputable section
open Real MeasureTheory Finset TernaryGoldbach

namespace GoldbachEnergy

set_option maxHeartbeats 1000000 in
theorem continuous_translatedCube {N : ℕ} (hn : 0<N) (q : ℕ) (a : ℝ) :
    Continuous (translatedCube N q a) := by
  have hp : Continuous (principalWave N q) := by
    unfold principalWave
    apply Continuous.div continuous_const
    · fun_prop
    · intro x h
      have hr := congrArg Complex.re h
      simp [Nat.ne_of_gt hn] at hr
  unfold translatedCube
  exact ((hp.comp (continuous_id.sub continuous_const)).pow 3).mul
    (continuous_e.comp (continuous_const.mul continuous_id).neg)

theorem interior_atom_period {N : ℝ} (hn : 2*10^19 ≤ N) {q b : ℕ}
    (hq : q ∈ Finset.Icc 1 ⌊modulusCutoff N⌋₊) (hb : b ∈ arcNumerators q) (h : q ≠ 1) :
    Set.Ioc (0:ℝ) 1 ∩ arcAtom N q b = arcAtom N q b := by
  have hq0 : 0<q := (Finset.mem_Icc.mp hq).1
  obtain ⟨hbr,hc⟩ := mem_filter.mp hb
  have hbr' := mem_range.mp hbr
  have hb0 : 0<b := by
    by_contra! hh
    have : b=0 := by omega
    subst b; simp_all
  let r := reducedCentre q b hq0 hc
  have hr : (r:ℝ) = (b:ℝ)/q := by rw [Rat.cast_def]; simp [r,reducedCentre]
  have h0 : (0:ℝ)<r := hr.symm ▸ div_pos (by exact_mod_cast hb0) (by exact_mod_cast hq0)
  have h1 : (r:ℝ)<1 := by rw [hr,div_lt_one (by exact_mod_cast hq0)]; exact_mod_cast hbr'
  have hl : (r.den:ℝ) ≤ modulusCutoff N :=
    (Nat.le_floor_iff (by unfold modulusCutoff; positivity)).mp (Finset.mem_Icc.mp hq).2
  have hi := interior_window hn hl (by exact_mod_cast h0 : 0<r) (by exact_mod_cast h1 : r<1)
  apply Set.inter_eq_right.mpr
  intro x hx
  have hx' : x ∈ window N r := by
    unfold window; rw [hr,show r.den=q by rfl]; simpa only [arcAtom,if_neg h] using hx
  exact ⟨(hi hx').1,(hi hx').2.le⟩

theorem radius_one_small {N : ℝ} (hn : 2*10^19 ≤ N) : radius N 1 < 1/2 := by
  have hn' : 0<N := lt_of_lt_of_le (by norm_num) hn
  have hl := log_two_e19 hn
  have hQ : 1 ≤ modulusCutoff N := by unfold modulusCutoff; nlinarith [sq_nonneg (Real.log N-44)]
  have hs := separation_budget_from_two_e19 hn
  have hq2 := pow_le_pow_left₀ zero_le_one hQ 2
  have hh := mul_le_mul_of_nonneg_left hq2 (by linarith : 0≤4*Real.log N)
  simp only [one_pow,mul_one] at hh
  simp only [radius,Nat.totient_one,Nat.cast_one,one_mul]
  apply (div_lt_iff₀ hn').mpr; linarith

theorem endpoint_atom_period {N : ℝ} (hn : 2*10^19 ≤ N) :
    Set.Ioc (0:ℝ) 1 ∩ arcAtom N 1 0 =
    Set.Ioc 0 (radius N 1) ∪ Set.Icc (1-radius N 1) 1 := by
  have h := radius_one_small hn
  ext x
  simp only [arcAtom,if_pos rfl,Set.mem_inter_iff,Set.mem_union,Set.mem_Ioc,Set.mem_Icc]
  constructor
  · rintro ⟨h1,h2|h2⟩
    · exact Or.inl ⟨h1.1,h2.2⟩
    · exact Or.inr h2
  · rintro (h1|h1)
    · exact ⟨⟨h1.1,by linarith [h1.2]⟩,Or.inl ⟨h1.1.le,h1.2⟩⟩
    · exact ⟨⟨by linarith [h1.1],h1.2⟩,Or.inr h1⟩

end GoldbachEnergy
end

-- MajorComparison
noncomputable section
open MeasureTheory Real TernaryGoldbach

namespace GoldbachEnergy

theorem major_from_pointwise {N : ℕ} (hn : (2*10^19) ≤ N) (P : ℝ → ℂ)
    (hp : ∀ x ∈ Set.Ioc (0:ℝ) 1 \ minorArcs N,
      ‖wave N x - P x‖ ≤ 0.001*N/Real.log N)
    (hi : IntegrableOn (fun x => (P x)^3*e (-(N*x))) (Set.Ioc (0:ℝ) 1 \ minorArcs N) volume)
    (hid : (∫ x in Set.Ioc (0:ℝ) 1 \ minorArcs N, (P x)^3*e (-(N*x))) = restrictedModel N) :
    (restrictedModel N).re - 0.0032*(N:ℝ)^2 ≤
      (∫ x in Set.Ioc (0:ℝ) 1 \ minorArcs N, integrand N x).re := by
  let S := Set.Ioc (0:ℝ) 1 \ minorArcs N
  have hn' : (2*(10:ℝ)^19) ≤ N := by exact_mod_cast hn
  have hc : Continuous (integrand N) := ((continuous_wave N (lt_of_lt_of_le (by norm_num) hn')).pow 3).mul
    (continuous_e.comp (continuous_const.mul continuous_id).neg)
  have hif : IntegrableOn (integrand N) S volume := hc.integrableOn_Ioc.mono_set Set.sdiff_subset
  have h := major_error_of_energy hn' (measurableSet_Ioc.diff (measurable_minorArcs N))
    Set.sdiff_subset (major_length hn') hp
  simp only [sub_mul,neg_mul] at h
  change ‖∫ x in S, integrand N x - (P x)^3*e (-(N*x))‖ ≤ _ at h
  rw [integral_sub hif hi,hid] at h
  have hv := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans h)
  rw [Complex.sub_re] at hv; linarith only [hv]

end GoldbachEnergy
end

-- ArcDisjoint
noncomputable section
open Real Set Finset

namespace GoldbachEnergy

private theorem atom_witness {N x : ℝ} (hn : 2*10^19 ≤ N) {q b : ℕ}
    (hq : q ∈ Finset.Icc 1 ⌊modulusCutoff N⌋₊) (hb : b ∈ arcNumerators q)
    (hx : x ∈ arcAtom N q b) :
    ∃ r : ℚ, r.den=q ∧ (r.num.natAbs % q)=b ∧ x ∈ window N r := by
  have hp : 0<q := (Finset.mem_Icc.mp hq).1
  obtain ⟨hbr,hc⟩ := mem_filter.mp hb
  have hl := mem_range.mp hbr
  have hR := radius_nonneg (le_trans (by norm_num) hn : 1≤N) q
  by_cases h : q=1
  · subst q
    have he : b=0 := by omega
    subst b; rw [arcAtom,if_pos rfl] at hx
    rcases hx with h|h
    · refine ⟨0,by decide,by decide,?_⟩
      change x ∈ Set.Icc ((0:ℚ)-radius N (0:ℚ).den) ((0:ℚ)+radius N (0:ℚ).den)
      simp only [Rat.cast_zero,Rat.den_zero,zero_sub,zero_add,Set.mem_Icc]
      exact ⟨by linarith [h.1],h.2⟩
    · refine ⟨1,by decide,by decide,?_⟩
      change x ∈ Set.Icc ((1:ℚ)-radius N (1:ℚ).den) ((1:ℚ)+radius N (1:ℚ).den)
      simp only [Rat.cast_one,Rat.den_one,Set.mem_Icc]
      exact ⟨h.1,by linarith [h.2]⟩
  · refine ⟨reducedCentre q b hp hc,rfl,?_,?_⟩
    · simpa [reducedCentre] using Nat.mod_eq_of_lt hl
    · simpa only [window,reducedCentre,Rat.cast_def,Int.cast_natCast,arcAtom,if_neg h] using hx

theorem indexed_atoms_disjoint {N : ℝ} (hn : 2*10^19 ≤ N) {q q' b b' : ℕ}
    (hq : q ∈ Finset.Icc 1 ⌊modulusCutoff N⌋₊) (hb : b ∈ arcNumerators q)
    (hq' : q' ∈ Finset.Icc 1 ⌊modulusCutoff N⌋₊) (hb' : b' ∈ arcNumerators q')
    (hne : (q,b) ≠ (q',b')) : Disjoint (arcAtom N q b) (arcAtom N q' b') := by
  apply Set.disjoint_left.mpr
  intro x ha ha'
  obtain ⟨r,hr,hb1,hx⟩ := atom_witness hn hq hb ha
  obtain ⟨s,hs,hb2,hy⟩ := atom_witness hn hq' hb' ha'
  have hrs : r ≠ s := by
    rintro rfl; apply hne; subst q; subst q'; rw [← hb1,← hb2]
  have hQ : 0 ≤ modulusCutoff N := by unfold modulusCutoff; positivity
  refine Set.disjoint_left.mp (disjoint_central_windows_from_two_e19 hn hrs ?_ ?_) hx hy
  · rw [hr]; exact (Nat.le_floor_iff hQ).mp (Finset.mem_Icc.mp hq).2
  · rw [hs]; exact (Nat.le_floor_iff hQ).mp (Finset.mem_Icc.mp hq').2

end GoldbachEnergy
end

namespace FourPrime.Raw
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch18x13 : RangeOK 382865506310 383905693702 :=
  checked dataBatch18x13 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch18x14 : RangeOK 383905693702 384945881094 :=
  checked dataBatch18x14 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch18x15 : RangeOK 384945881094 385986068486 :=
  checked dataBatch18x15 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch18x16 : RangeOK 385986068486 387026255878 :=
  checked dataBatch18x16 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch18x17 : RangeOK 387026255878 388066443270 :=
  checked dataBatch18x17 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch18x18 : RangeOK 388066443270 389009113094 :=
  checked dataBatch18x18 (by decide +kernel) (by decide) (by decide +kernel)
end FourPrime.Raw
