import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.NearPhase
import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.Archive.ExactWeylKernel

open Finset

noncomputable section

namespace KcCriticalNear

private theorem multiples_sum (q b : ℕ) [NeZero q] (hb : b ∈ q.divisors) (F : ZMod q → ℂ) :
    (b : ℂ) * (∑ n ∈ (range q).filter (fun n => b ∣ n), F n) =
      ∑ x : ZMod q, F ((b : ZMod q)*x) := by
  classical
  obtain ⟨m, hm⟩ := (Nat.mem_divisors.mp hb).1
  have hb0 := Nat.pos_of_mem_divisors hb
  have he : (∑ n ∈ (range q).filter (fun n => b ∣ n), F n) =
      ∑ i ∈ range m, F ((b*i : ℕ) : ZMod q) := by
    symm
    apply sum_bij (fun i _ => b*i)
    · intro i hi
      exact mem_filter.mpr ⟨mem_range.mpr (hm ▸ Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) hb0), dvd_mul_right ..⟩
    · intro i hi j hj h
      exact Nat.eq_of_mul_eq_mul_left hb0 h
    · intro n hn
      obtain ⟨hn, k, rfl⟩ := mem_filter.mp hn
      refine ⟨k, mem_range.mpr ?_, rfl⟩
      exact Nat.lt_of_mul_lt_mul_left (hm ▸ mem_range.mp hn)
    · exact fun _ _ => rfl
  rw [he, KcNearCompleteGcd.zmod_sum_range q]
  let G := fun n : ℕ => F ((b : ZMod q)*(n : ZMod q))
  have hp (n : ℕ) : G (n+m) = G n := by
    dsimp [G]
    rw [Nat.cast_add, mul_add, ← Nat.cast_mul b m, ← hm, ZMod.natCast_self, add_zero]
  have H := KcNearCompleteGcd.sum_full_periods m b G hp
  rw [← hm, nsmul_eq_mul] at H
  simpa only [G, Nat.cast_mul] using H.symm

private theorem mobius_decompose (q : ℕ) [NeZero q] (F : ℕ → ℂ) :
    ∑ n ∈ classes q, F n =
      ∑ b ∈ q.divisors, (ArithmeticFunction.moebius b : ℂ) *
        ∑ n ∈ (range q).filter (fun n => b ∣ n), F n := by
  classical
  unfold classes
  simp only [sum_filter, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  have H := KcNearGcdMass.exact_gcd_indicator 1 q n (by norm_num) (NeZero.pos q)
  simp only [one_mul, Nat.gcd_comm q n] at H
  have e : (∑ b ∈ q.divisors, if b ∣ n then (ArithmeticFunction.moebius b : ℂ) else 0) =
      (if n.Coprime q then 1 else 0 : ℂ) := by
    change _ = (if n.gcd q = 1 then 1 else 0 : ℂ)
    exact_mod_cast H
  calc
    _ = (if n.Coprime q then 1 else 0 : ℂ)*F n := by split_ifs <;> simp_all
    _ = _ := by
      rw [← e, sum_mul]
      apply sum_congr rfl
      intro b _
      split_ifs <;> simp

private theorem kernel (d : ℕ) (hd : 2 ≤ d) :
    let κ : ℝ := (3/4 : ℝ) / ((2^(d-1) : ℕ) : ℝ)
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (a : ℤ), Int.gcd a q = 1 →
      ∀ b ∈ q.divisors, ‖∑ x : ZMod q,
        ZMod.stdAddChar ((a : ZMod q)*(((b : ZMod q)*x)^d))‖ ≤ (C*q*(q : ℝ)^(-κ))*b := by
  let κ : ℝ := (3/4 : ℝ) / ((2^(d-1) : ℕ) : ℝ)
  obtain ⟨C,hC,H⟩ := KcNearPointWeylDecay.complete_power_saving d hd
  refine ⟨C,hC,?_⟩
  intro q _ a ha b hbq
  have hq := NeZero.pos q
  have hb := Nat.pos_of_mem_divisors hbq
  obtain ⟨g,q',a',hg,hgt,hqp,hqe,hae,ha'⟩ :=
    KcNearCompleteGcd.reduced_parameters q b d hq hb a ha
  have : NeZero q' := ⟨hqp.ne'⟩
  have cost := KcNearCompleteGcd.complete_gcd_cost q q' g b d hg hb hgt hqe κ
    (by dsimp [κ]; positivity) (KcNearPointWeylDecay.complete_decay_exponent_budget d hd).1
  have he : (∑ x : ZMod q', ZMod.stdAddChar ((a' : ZMod q')*x^d)) =
      KcNearWeylReplay.hua_S d q' [] ((a' : ℝ)/(q' : ℝ)) := by
    rw [KcNearCompleteGcd.complete_exp_eq,KcNearPointWeyl.power_sum_eq]
    rfl
  have hW : ‖KcNearWeylReplay.hua_S d q' [] ((a' : ℝ)/(q' : ℝ))‖ ≤ C*(q' : ℝ)^(-κ)*q' :=
    (div_le_iff₀ (by exact_mod_cast hqp : 0 < (q' : ℝ))).mp (H q' hqp a' ha')
  rw [KcNearCompleteGcd.complete_modulus_reduction q q' g b d hg hqe _ _ hae,
    nsmul_eq_mul,norm_mul,Complex.norm_natCast,he]
  calc
    _ ≤ (g : ℝ) * (C * ((q : ℝ)^(-κ)*b) * q') :=
      mul_le_mul_of_nonneg_left (hW.trans (by gcongr)) (Nat.cast_nonneg _)
    _ = _ := by
      rw [show (q : ℝ) = (g : ℝ)*(q' : ℝ) by exact_mod_cast hqe]
      ring

theorem rational_mean_decay (d : ℕ) (hd : 2 ≤ d) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (q : ℕ) [NeZero q] (a : ℤ), Int.gcd a q = 1 →
      ‖mean q (rationalFactor q d a)‖ ≤ C*(q : ℝ)^(-δ) := by
  let κ : ℝ := (3/4 : ℝ) / ((2^(d-1) : ℕ) : ℝ)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  obtain ⟨C,hC,H⟩ := kernel d hd
  obtain ⟨B,hB,hτ⟩ := KcNearPointWeylDecay.card_divisors_le_rpow (κ/4) (by positivity)
  refine ⟨κ/2, C*B^2, by positivity, by positivity, ?_⟩
  intro q _ a ha
  let F := fun x : ZMod q => ZMod.stdAddChar ((a : ZMod q)*x^d)
  let A := C*(q : ℝ)*(q : ℝ)^(-κ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hmul (b : ℕ) (hb : b ∈ q.divisors) :
      ‖∑ n ∈ (range q).filter (fun n => b ∣ n), F n‖ ≤ A := by
    have h := H q a ha b hb
    change ‖∑ x : ZMod q, F ((b : ZMod q)*x)‖ ≤ A * (b : ℝ) at h
    rw [← multiples_sum q b hb F, norm_mul, Complex.norm_natCast, mul_comm A] at h
    exact le_of_mul_le_mul_left h (by exact_mod_cast Nat.pos_of_mem_divisors hb)
  have hsum : ‖∑ n ∈ classes q, rationalFactor q d a n‖ ≤ (q.divisors.card : ℝ)*A := by
    rw [mobius_decompose]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _b ∈ q.divisors, A := by
        apply sum_le_sum
        intro b hb
        rw [norm_mul]
        have hm : ‖(ArithmeticFunction.moebius b : ℂ)‖ ≤ 1 := by
          rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
          exact_mod_cast (@ArithmeticFunction.abs_moebius_le_one b)
        exact (mul_le_mul hm (hmul _ hb) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hq : 0 < q := NeZero.pos q
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hf : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hφ : (q : ℝ) ≤ q.divisors.card*q.totient := by
    exact_mod_cast KcNearLayerNorm.totient_divisor_count q q (Nat.mem_divisors.mpr ⟨dvd_refl _,hq.ne'⟩)
  have hτq := hτ q hq
  have he : (q : ℝ)^(-κ)*(q : ℝ)^(κ/4)*(q : ℝ)^(κ/4) = (q : ℝ)^(-(κ/2)) := by
    rw [← Real.rpow_add hqr, ← Real.rpow_add hqr]
    congr 1
    ring
  unfold mean
  rw [norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ hf).mpr
  refine hsum.trans ?_
  calc
    _ = C*(q : ℝ)^(-κ)*(q.divisors.card : ℝ)*q := by dsimp [A]; ring
    _ ≤ C*(q : ℝ)^(-κ)*(B*(q : ℝ)^(κ/4))*((B*(q : ℝ)^(κ/4))*q.totient) := by
      apply mul_le_mul
      · gcongr
      · exact hφ.trans (mul_le_mul_of_nonneg_right hτq (Nat.cast_nonneg _))
      · exact hqr.le
      · positivity
    _ = _ := by rw [← he]; ring

end KcCriticalNear
