import Mathlib
import Conjectures.Goldbach.CentralSieveUpper

section EEsec0
open Complex Finset

theorem EEF_pow_inj (d : ℕ) (hd : 0 < d) (ω : ℂ) (hω : IsPrimitiveRoot ω d) (a b : ℕ)
    (hab : b ≤ a) (had : a - b < d) (h : ω ^ a = ω ^ b) : a = b := by
  have hω0 : ω ≠ 0 := hω.ne_zero hd.ne'
  have h1 : ω ^ (a - b) = 1 := by
    have : ω ^ a = ω ^ b * ω ^ (a - b) := by rw [← pow_add]; congr 1; omega
    rw [this] at h
    have hb : ω ^ b ≠ 0 := pow_ne_zero _ hω0
    have := mul_left_cancel₀ hb (h.trans (mul_one _).symm)
    exact this
  have hdvd : d ∣ a - b := (hω.pow_eq_one_iff_dvd _).1 h1
  have := Nat.eq_zero_of_dvd_of_lt hdvd had
  omega

theorem EEF_sum_pow (d : ℕ) (hd : 0 < d) (ω : ℂ) (hω : IsPrimitiveRoot ω d) (a b : ℕ)
    (ha : d < a ∧ a ≤ 2 * d) (hb : d < b ∧ b ≤ 2 * d) :
    (∑ t ∈ range d, (ω ^ a / ω ^ b) ^ t) = if a = b then (d : ℂ) else 0 := by
  have hω0 : ω ≠ 0 := hω.ne_zero hd.ne'
  have hb0 : ω ^ b ≠ 0 := pow_ne_zero _ hω0
  split_ifs with h
  · subst h
    rw [div_self hb0]
    simp
  · have hne : ω ^ a / ω ^ b ≠ 1 := by
      intro h1
      apply h
      have h2 : ω ^ a = ω ^ b := by rw [div_eq_one_iff_eq hb0] at h1; exact h1
      rcases le_total b a with hle | hle
      · exact EEF_pow_inj d hd ω hω a b hle (by omega) h2
      · exact (EEF_pow_inj d hd ω hω b a hle (by omega) h2.symm).symm
    rw [geom_sum_eq hne]
    have : (ω ^ a / ω ^ b) ^ d = 1 := by
      rw [div_pow, ← pow_mul, ← pow_mul, mul_comm a, mul_comm b, pow_mul, pow_mul,
        hω.pow_eq_one]
      simp
    rw [this]
    simp

theorem EE_fourier (d : ℕ) (hd : 0 < d) (P : Finset ℕ) (hP : ∀ r ∈ P, d / 2 < r ∧ r ≤ d) :
    (Finset.univ.sum fun t : Fin d =>
      ‖P.sum fun r => Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (t.val : ℂ) / (d : ℂ))‖ ^ 4)
    = (d : ℝ) * ∑ n ∈ Finset.range (2 * d + 1),
        (((P ×ˢ P).filter (fun x : ℕ × ℕ => x.1 + x.2 = n)).card : ℝ) ^ 2 := by
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / d) with hωdef
  have hω : IsPrimitiveRoot ω d := Complex.isPrimitiveRoot_exp d hd.ne'
  have hω0 : ω ≠ 0 := hω.ne_zero hd.ne'
  have hnorm : ∀ k : ℕ, ‖ω ^ k‖ = 1 := fun k => by
    rw [norm_pow, hω.norm'_eq_one hd.ne', one_pow]
  have hexp : ∀ r t : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (t : ℂ) / (d : ℂ)) = (ω ^ t) ^ r := by
    intro r t
    rw [← pow_mul, hωdef, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  set S : ℕ → ℂ := fun t => ∑ r ∈ P, (ω ^ t) ^ r with hS
  have hLHS : ∀ t : Fin d,
      ‖P.sum fun r => Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (t.val : ℂ) / (d : ℂ))‖ ^ 4
        = ‖S t.val‖ ^ 4 := by
    intro t
    simp only [hS, hexp]
  -- sum of two elements lies in (d, 2d]
  have hrange : ∀ x ∈ P ×ˢ P, d < x.1 + x.2 ∧ x.1 + x.2 ≤ 2 * d := by
    intro x hx
    rw [Finset.mem_product] at hx
    have h1 := hP _ hx.1
    have h2 := hP _ hx.2
    omega
  have key : ∀ t : ℕ, ((‖S t‖ ^ 4 : ℝ) : ℂ) =
      ∑ x ∈ P ×ˢ P, ∑ y ∈ P ×ˢ P, (ω ^ (x.1 + x.2) / ω ^ (y.1 + y.2)) ^ t := by
    intro t
    have hc : (starRingEnd ℂ) (S t) = ∑ r ∈ P, ((ω ^ t) ^ r)⁻¹ := by
      simp only [hS, map_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Complex.inv_eq_conj]
      rw [← pow_mul]
      exact hnorm _
    have h4 : ((‖S t‖ ^ 4 : ℝ) : ℂ) = (S t * (starRingEnd ℂ) (S t)) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    have hS2 : S t ^ 2 = ∑ x ∈ P ×ˢ P, (ω ^ t) ^ (x.1 + x.2) := by
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [pow_add]
    have hC2 : (∑ r ∈ P, ((ω ^ t) ^ r)⁻¹) ^ 2 = ∑ y ∈ P ×ˢ P, ((ω ^ t) ^ (y.1 + y.2))⁻¹ := by
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [pow_add, mul_inv]
    rw [h4, hc, mul_pow, hS2, hC2, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    rw [div_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, div_eq_mul_inv, mul_comm t, mul_comm t]
  have hsum : (Finset.univ.sum fun t : Fin d => ‖S t.val‖ ^ 4) =
      ∑ t ∈ range d, ‖S t‖ ^ 4 :=
    Fin.sum_univ_eq_sum_range (fun t => ‖S t‖ ^ 4) d
  rw [Finset.sum_congr rfl (fun t _ => hLHS t), hsum]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [key]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := range d)]
  rw [Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (fun y hy =>
    EEF_sum_pow d hd ω hω _ _ (hrange x hx) (hrange y hy)))]
  -- now count
  have hinner : ∀ x ∈ P ×ˢ P,
      (∑ y ∈ P ×ˢ P, if x.1 + x.2 = y.1 + y.2 then (d : ℂ) else 0) =
        (d : ℂ) * (((P ×ˢ P).filter (fun y : ℕ × ℕ => y.1 + y.2 = x.1 + x.2)).card : ℂ) := by
    intro x _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 3
    ext y
    simp [eq_comm]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  push_cast
  congr 1
  have hmaps : ∀ x ∈ P ×ˢ P, x.1 + x.2 ∈ range (2 * d + 1) := by
    intro x hx
    have := hrange x hx
    rw [Finset.mem_range]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [Finset.sum_congr rfl (fun x hx => by
    rw [(Finset.mem_filter.1 hx).2])]
  rw [Finset.sum_const, nsmul_eq_mul, sq]
end EEsec0

section EEsec1
open Finset

lemma EES_factor (p : ℕ) (hp : 2 < p) :
    (1 + 1 / ((p : ℝ) - 2)) ^ 2 ≤ 1 + 9 / (p : ℝ) := by
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have h2 : 0 < (p : ℝ) - 2 := by linarith
  have hp0 : 0 < (p : ℝ) := by linarith
  have e1 : (1 + 1 / ((p : ℝ) - 2)) = ((p:ℝ) - 1) / ((p:ℝ) - 2) := by
    field_simp; ring
  have e2 : (1 + 9 / (p : ℝ)) = ((p:ℝ) + 9) / (p:ℝ) := by
    field_simp
  rw [e1, e2, div_pow, div_le_div_iff₀ (by positivity) hp0]
  nlinarith [mul_nonneg (sub_nonneg.mpr h3) (by linarith : (0:ℝ) ≤ 7 * p - 12)]

lemma EES_sq_le (n : ℕ) :
    (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2))) ^ 2
      ≤ ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), (1 + 9 / (p : ℝ)) := by
  rw [← Finset.prod_pow]
  apply Finset.prod_le_prod₀
  · intro p hp
    have : (2:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
    have : 0 < (p:ℝ) - 2 := by linarith
    positivity
  · intro p hp
    exact EES_factor p (Finset.mem_filter.mp hp).2

lemma EES_expand (N n : ℕ) (hnN : n ≤ N) :
    ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), (1 + 9 / (p : ℝ))
      ≤ ∑ s ∈ (Finset.Icc 2 N).powerset,
          (if (∏ p ∈ s, p) ∣ n then ∏ p ∈ s, (9 / (p : ℝ)) else 0) := by
  have hTA : n.primeFactors.filter (fun p => 2 < p) ⊆ Finset.Icc 2 N := by
    intro p hp
    have h1 := Finset.mem_filter.mp hp
    have hp' := Nat.prime_of_mem_primeFactors h1.1
    exact Finset.mem_Icc.mpr ⟨hp'.two_le, (Nat.le_of_mem_primeFactors h1.1).trans hnN⟩
  rw [Finset.prod_one_add]
  calc ∑ s ∈ (n.primeFactors.filter (fun p => 2 < p)).powerset, ∏ p ∈ s, (9 / (p:ℝ))
      = ∑ s ∈ (n.primeFactors.filter (fun p => 2 < p)).powerset,
          (if (∏ p ∈ s, p) ∣ n then ∏ p ∈ s, (9 / (p : ℝ)) else 0) := by
        apply Finset.sum_congr rfl
        intro s hs
        have hsT := Finset.mem_powerset.mp hs
        have hdvd : (∏ p ∈ s, p) ∣ n :=
          (Finset.prod_dvd_prod_of_subset _ _ _ (hsT.trans (Finset.filter_subset _ _))).trans
            (Nat.prod_primeFactors_dvd n)
        rw [if_pos hdvd]
    _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.powerset_mono.mpr hTA)
        intro s _ _
        split_ifs
        · exact Finset.prod_nonneg (fun p _ => by positivity)
        · exact le_refl 0

lemma EES_count (N k : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    ∑ n ∈ Finset.range N, (if k ∣ n + 1 then c else 0) ≤ c * ((N : ℝ) / k) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.card_multiples, mul_comm]
  exact mul_le_mul_of_nonneg_left Nat.cast_div_le hc

lemma EES_inv_sq_sum (K : ℕ) : ∑ m ∈ Finset.Icc 2 K, 1 / ((m : ℝ) ^ 2) ≤ 1 - 1 / (K : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rcases Nat.eq_zero_or_pos K with h | h
    · subst h; simp
    · rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ K + 1)]
      have hK : (1:ℝ) ≤ K := by exact_mod_cast h
      have key : 1 / (((K+1 : ℕ) : ℝ) ^ 2) ≤ 1 / (K:ℝ) - 1 / ((K + 1 : ℕ) : ℝ) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity)]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith

lemma EES_prod_bound (N : ℕ) : ∏ p ∈ Finset.Icc 2 N, (1 + 9 / ((p:ℝ)^2)) ≤ 20000 := by
  calc ∏ p ∈ Finset.Icc 2 N, (1 + 9 / ((p:ℝ)^2))
        ≤ ∏ p ∈ Finset.Icc 2 N, Real.exp (9 / ((p:ℝ)^2)) := by
          apply Finset.prod_le_prod₀
          · intro p _; positivity
          · intro p _; rw [add_comm]; exact Real.add_one_le_exp _
    _ = Real.exp (∑ p ∈ Finset.Icc 2 N, 9 / ((p:ℝ)^2)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp 9 := by
          apply Real.exp_le_exp.mpr
          have := EES_inv_sq_sum N
          have h1 : ∑ p ∈ Finset.Icc 2 N, 9 / ((p:ℝ)^2)
              = 9 * ∑ p ∈ Finset.Icc 2 N, 1 / ((p:ℝ)^2) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
          have h2 : (0:ℝ) ≤ 1 / (N:ℝ) := by positivity
          rw [h1]; linarith
    _ ≤ 20000 := by
          have := Real.exp_one_lt_d9
          have e : Real.exp 9 = Real.exp 1 ^ 9 := by
            rw [← Real.exp_nat_mul]; norm_num
          rw [e]
          have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
          calc Real.exp 1 ^ 9 ≤ (2.7182818286:ℝ) ^ 9 := pow_le_pow_left₀ h0 this.le 9
            _ ≤ 20000 := by norm_num

theorem EE_sing_sq (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1),
      (∏ p ∈ n.primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2))) ^ 2
      ≤ 1000000 * ((N : ℝ) + 1) := by
  rw [Finset.sum_range_succ']
  have h0 : (∏ p ∈ (0:ℕ).primeFactors.filter (fun p => 2 < p),
      (1 + 1 / ((p : ℝ) - 2))) ^ 2 = 1 := by
    simp
  rw [h0]
  have hterm : ∀ n ∈ Finset.range N,
      (∏ p ∈ (n+1).primeFactors.filter (fun p => 2 < p), (1 + 1 / ((p : ℝ) - 2))) ^ 2
        ≤ ∑ s ∈ (Finset.Icc 2 N).powerset,
          (if (∏ p ∈ s, p) ∣ n + 1 then ∏ p ∈ s, (9 / (p : ℝ)) else 0) := by
    intro n hn
    have hnN : n + 1 ≤ N := by have := Finset.mem_range.mp hn; omega
    exact (EES_sq_le (n+1)).trans (EES_expand N (n+1) hnN)
  have hsum1 := Finset.sum_le_sum hterm
  have hswap : ∑ n ∈ Finset.range N, ∑ s ∈ (Finset.Icc 2 N).powerset,
          (if (∏ p ∈ s, p) ∣ n + 1 then ∏ p ∈ s, (9 / (p : ℝ)) else 0)
        ≤ (N:ℝ) * ∏ p ∈ Finset.Icc 2 N, (1 + 9 / ((p:ℝ)^2)) := by
    rw [Finset.sum_comm]
    calc ∑ s ∈ (Finset.Icc 2 N).powerset, ∑ n ∈ Finset.range N,
          (if (∏ p ∈ s, p) ∣ n + 1 then ∏ p ∈ s, (9 / (p : ℝ)) else 0)
        ≤ ∑ s ∈ (Finset.Icc 2 N).powerset,
            (∏ p ∈ s, (9 / (p : ℝ))) * ((N:ℝ) / ((∏ p ∈ s, p : ℕ) : ℝ)) := by
          apply Finset.sum_le_sum
          intro s _
          exact EES_count N _ _ (Finset.prod_nonneg (fun p _ => by positivity))
      _ = ∑ s ∈ (Finset.Icc 2 N).powerset, (N:ℝ) * ∏ p ∈ s, (9 / ((p : ℝ)^2)) := by
          apply Finset.sum_congr rfl
          intro s _
          rw [Nat.cast_prod, mul_div_assoc', mul_comm _ (N:ℝ), mul_div_assoc,
            ← Finset.prod_div_distrib]
          congr 1
          apply Finset.prod_congr rfl
          intro p _
          rw [div_div, sq]
      _ = _ := by rw [← Finset.mul_sum, ← Finset.prod_one_add]
  have hprod := EES_prod_bound N
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith [mul_le_mul_of_nonneg_left hprod hN]
end EEsec1

section EEsec2
open Nat Finset

theorem EEC_binom_bound (n : ℕ) (n_large : 2 < n) :
    centralBinom n ≤ (2 * n) ^ sqrt (2 * n) * 4 ^ (2 * n / 3) *
      (2 * n) ^ ((Finset.Ico (2 * n / 3 + 1) (2 * n + 1)).filter
        (fun x => x.Prime ∧ n < x)).card := by
  have n_pos : 0 < n := by omega
  have n2_pos : 1 ≤ 2 * n := by omega
  let f x := x ^ n.centralBinom.factorization x
  have hsplit : (∏ x ∈ Finset.range (2 * n / 3 + 1), f x) *
      (∏ x ∈ Finset.Ico (2 * n / 3 + 1) (2 * n + 1), f x) = centralBinom n := by
    rw [Finset.prod_range_mul_prod_Ico _ (by omega)]
    exact n.prod_pow_factorization_centralBinom
  rw [← hsplit]
  apply mul_le_mul'
  · let S := {p ∈ Finset.range (2 * n / 3 + 1) | Nat.Prime p}
    have : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2 * n / 3 + 1), f x := by
      refine Finset.prod_filter_of_ne fun p _ h => ?_
      contrapose h; dsimp only [f]
      rw [factorization_eq_zero_of_not_prime n.centralBinom h, Nat.pow_zero]
    rw [← this, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ sqrt (2 * n))]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
      · exact pow_factorization_choose_le (mul_pos two_pos n_pos)
      have : #(Finset.Icc 1 (sqrt (2 * n))) = sqrt (2 * n) := by rw [card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine pow_right_mono₀ n2_pos ((Finset.card_le_card fun x hx => ?_).trans this.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (Finset.prod_le_prod fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
        refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (sqrt_lt'.mp <| not_le.1 h2)
      refine Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le
  · calc (∏ x ∈ Finset.Ico (2 * n / 3 + 1) (2 * n + 1), f x)
        ≤ ∏ x ∈ Finset.Ico (2 * n / 3 + 1) (2 * n + 1),
            (if x.Prime ∧ n < x then 2 * n else 1) := by
          apply Finset.prod_le_prod
          intro x hx
          rw [Finset.mem_Ico] at hx
          split_ifs with h
          · exact pow_factorization_choose_le (mul_pos two_pos n_pos)
          · dsimp only [f]
            by_cases hp : x.Prime
            · have hxn : x ≤ n := by
                by_contra hc
                exact h ⟨hp, by omega⟩
              rw [factorization_centralBinom_of_two_mul_self_lt_three_mul n_large hxn
                (by omega), pow_zero]
            · rw [factorization_eq_zero_of_not_prime _ hp, pow_zero]
      _ = _ := by
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

theorem EEC_log_le (x : ℝ) (hx : 0 < x) : Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
  set t := Real.sqrt (Real.sqrt x) with ht
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have htp : 0 < t := Real.sqrt_pos.mpr hs
  have hx4 : x = t ^ 4 := by
    have h1 : t ^ 2 = Real.sqrt x := Real.sq_sqrt hs.le
    have h2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
    rw [← h2, ← h1]; ring
  have hl : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos htp
  rw [hx4, Real.log_pow]
  push_cast
  linarith

theorem EE_cheb (d : ℕ) (hd : 10 ^ 28 ≤ d) :
    (d : ℝ) ≤ 6 * Real.log d * (((Finset.Ioc (d / 2) d).filter Nat.Prime).card : ℝ) := by
  obtain ⟨n, hn⟩ : ∃ n, n = d / 2 := ⟨_, rfl⟩
  have n_large : 2 < n := by omega
  set c := ((Finset.Ico (2 * n / 3 + 1) (2 * n + 1)).filter (fun x => x.Prime ∧ n < x)).card
    with hc
  have hcP : c ≤ ((Finset.Ioc (d / 2) d).filter Nat.Prime).card := by
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc] at hx ⊢
    refine ⟨⟨by omega, by omega⟩, hx.2.1⟩
  have hb := EEC_binom_bound n n_large
  have h4 := four_pow_le_two_mul_add_one_mul_centralBinom n
  set s := sqrt (2 * n) with hs
  have hnat : 4 ^ n ≤ (2 * n + 1) * ((2 * n) ^ s * 4 ^ (2 * n / 3) * (2 * n) ^ c) :=
    h4.trans (Nat.mul_le_mul_left _ hb)
  have hreal : (4 : ℝ) ^ n ≤ ((2 * n + 1 : ℕ) : ℝ) * (((2 * n : ℕ) : ℝ) ^ s *
      (4 : ℝ) ^ (2 * n / 3) * ((2 * n : ℕ) : ℝ) ^ c) := by
    exact_mod_cast hnat
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h2n : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
  have hlog := Real.log_le_log (by positivity) hreal
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_pow] at hlog
  -- log (2n+1) ≤ 2 log (2n)
  have hl1 : Real.log ((2 * n + 1 : ℕ) : ℝ) ≤ 2 * Real.log ((2 * n : ℕ) : ℝ) := by
    have e : 2 * Real.log ((2 * n : ℕ) : ℝ) = Real.log (((2 * n : ℕ) : ℝ) ^ 2) := by
      rw [Real.log_pow]; norm_num
    rw [e]
    apply Real.log_le_log (by positivity)
    have : (2 * n + 1) ≤ (2 * n) ^ 2 := by nlinarith
    exact_mod_cast this
  have hdiv : ((2 * n / 3 : ℕ) : ℝ) ≤ 2 * (n : ℝ) / 3 := by
    rw [le_div_iff₀ (by norm_num)]
    have : (2 * n / 3) * 3 ≤ 2 * n := Nat.div_mul_le_self _ _
    exact_mod_cast this
  have hlog4 : (1.38 : ℝ) ≤ Real.log 4 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]; linarith [Real.log_two_gt_d9]
  have hl4pos : 0 ≤ Real.log 4 := by linarith
  have h2nd : ((2 * n : ℕ) : ℝ) ≤ d := by exact_mod_cast (by omega : 2 * n ≤ d)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hlogle : Real.log ((2 * n : ℕ) : ℝ) ≤ Real.log d := Real.log_le_log h2n h2nd
  have hlog2n : 0 ≤ Real.log ((2 * n : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * n))
  have hsle : (s : ℝ) ≤ Real.sqrt d := by
    rw [Real.le_sqrt (by positivity) hdpos.le]
    have : s ^ 2 ≤ d := (Nat.sqrt_le' _).trans (by omega)
    exact_mod_cast this
  -- key: (n/3) log 4 ≤ (s + 2 + c) log (2n)
  have hkey : (n : ℝ) / 3 * Real.log 4 ≤ ((s : ℝ) + 2 + c) * Real.log d := by
    have e1 : (n : ℝ) * Real.log 4 ≤ 2 * Real.log ((2 * n : ℕ) : ℝ) +
        ((s : ℝ) * Real.log ((2 * n : ℕ) : ℝ) + 2 * (n : ℝ) / 3 * Real.log 4 +
          (c : ℝ) * Real.log ((2 * n : ℕ) : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hdiv hl4pos
      linarith
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hlogle hc0, mul_le_mul_of_nonneg_left hlogle hs0]
  -- (√d + 2) log d ≤ d / 20
  have hsmall : (Real.sqrt d + 2) * Real.log d ≤ (d : ℝ) / 20 := by
    have hL := EEC_log_le d hdpos
    set t := Real.sqrt (Real.sqrt d) with ht
    have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdpos
    have h1 : t ^ 2 = Real.sqrt d := Real.sq_sqrt hs.le
    have h2 : Real.sqrt d ^ 2 = d := Real.sq_sqrt hdpos.le
    have ht100 : 100 ≤ t := by
      have : (100 : ℝ) ^ 4 ≤ t ^ 4 := by
        rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, h1, h2]
        have : ((10 : ℕ) ^ 28 : ℕ) ≤ d := hd
        have h' : ((10 ^ 28 : ℕ) : ℝ) ≤ d := by exact_mod_cast this
        norm_num at h' ⊢; linarith
      by_contra hcon
      push Not at hcon
      have : t ^ 4 < 100 ^ 4 := by
        apply pow_lt_pow_left₀ hcon (Real.sqrt_nonneg _) (by norm_num)
      linarith
    have hlogd0 : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
    rw [← h1]
    calc (t ^ 2 + 2) * Real.log d ≤ (t ^ 2 + 2) * (4 * t) :=
          mul_le_mul_of_nonneg_left hL (by positivity)
      _ ≤ d / 20 := by
          rw [← h2, ← h1]
          nlinarith [mul_le_mul_of_nonneg_left ht100 (by positivity : (0:ℝ) ≤ t ^ 3)]
  have hnd : (d : ℝ) - 1 ≤ 2 * n := by
    have : d ≤ 2 * n + 1 := by omega
    have : (d : ℝ) ≤ 2 * n + 1 := by exact_mod_cast this
    linarith
  have hcPr : (c : ℝ) ≤ (((Finset.Ioc (d / 2) d).filter Nat.Prime).card : ℝ) := by
    exact_mod_cast hcP
  have hlogd0 : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  have hd1 : (100 : ℝ) ≤ d := by
    have : 100 ≤ d := le_trans (by norm_num) hd
    exact_mod_cast this
  have hA := mul_le_mul_of_nonneg_left hcPr hlogd0
  have hB := mul_le_mul_of_nonneg_right hsle hlogd0
  have hC := mul_le_mul_of_nonneg_left hlog4 (by positivity : (0:ℝ) ≤ (n : ℝ) / 3)
  linarith
end EEsec2

section EEsieve
open Finset

theorem EE_root32 (d : ℕ) : ∃ y : ℕ, y ^ 32 ≤ d ∧ d < (y + 1) ^ 32 := by
  classical
  have h : ∃ y : ℕ, d < (y + 1) ^ 32 :=
    ⟨d, lt_of_lt_of_le (Nat.lt_succ_self d) (Nat.le_self_pow (by norm_num) _)⟩
  refine ⟨Nat.find h, ?_, Nat.find_spec h⟩
  rcases Nat.eq_zero_or_pos (Nat.find h) with h0 | hpos
  · rw [h0]; simp
  · have hlt : Nat.find h - 1 < Nat.find h := by omega
    have h2 := not_lt.mp (Nat.find_min h hlt)
    rwa [Nat.sub_add_cancel hpos] at h2

theorem EE_sieve_n (n y : ℕ) (hn : 2 ∣ n) (hn0 : 0 < n) (hy : 2 ≤ y) :
    ((OAI.Problem337.PrimePairSieve.primePairs n).card : ℝ) ≤
      4 * n * CentralSelberg.singular n / (Real.log ((y : ℝ) + 1)) ^ 2 +
      ((((y ^ 8 : ℕ) : ℝ)) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + 2 * (y : ℝ)) := by
  have zpos : 1 ≤ y ^ 8 := Nat.one_le_pow _ _ (by omega)
  have hD : 0 < OAI.Problem337.GoldbachSelberg.denominator n (primorial y) (y ^ 8) :=
    OAI.Problem337.GoldbachSelberg.denominator_pos n _ hn (squarefree_primorial _) zpos
  have hEu := CentralSelberg.euler_mass n y hn hn0
  have hcut := CentralSelberg.retained n y hn hy
  change _ ≤ 2 * CentralSelberg.singular n * CentralSelberg.mass n y at hEu
  have hsing := CentralSelberg.singular_one_le n
  have hs := OAI.Problem337.GoldbachSelberg.primePairs_le n (primorial y) hn
    (squarefree_primorial _) zpos
  rw [primeFactors_primorial] at hs
  have hcard : ((Nat.primesLE y).card : ℝ) ≤ y := by
    exact_mod_cast Finset.card_le_card (s := y.primesLE) (t := Icc 1 y) (fun p hp =>
      Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_le,
        (Nat.mem_primesLE.mp hp).1⟩) |>.trans_eq (by simp)
  have hy2 : (2 : ℝ) ≤ y := by exact_mod_cast hy
  have hly : 0 < Real.log ((y : ℝ) + 1) := Real.log_pos (by linarith)
  have hl2 : 0 < (Real.log ((y : ℝ) + 1)) ^ 2 := by positivity
  have hDen : (Real.log ((y : ℝ) + 1)) ^ 2 ≤
      4 * CentralSelberg.singular n *
        OAI.Problem337.GoldbachSelberg.denominator n (primorial y) (y ^ 8) := by
    nlinarith
  have hfirst : ((n - 1 : ℕ) : ℝ) /
      OAI.Problem337.GoldbachSelberg.denominator n (primorial y) (y ^ 8) ≤
      4 * n * CentralSelberg.singular n / (Real.log ((y : ℝ) + 1)) ^ 2 := by
    rw [div_le_div_iff₀ hD hl2]
    have hnle : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    calc ((n - 1 : ℕ) : ℝ) * (Real.log ((y : ℝ) + 1)) ^ 2
        ≤ n * (4 * CentralSelberg.singular n *
            OAI.Problem337.GoldbachSelberg.denominator n (primorial y) (y ^ 8)) :=
          mul_le_mul hnle hDen (by positivity) (by positivity)
      _ = _ := by ring
  linarith

theorem EE_R_le_k (P : Finset ℕ) (n : ℕ) :
    ((P ×ˢ P).filter (fun x : ℕ × ℕ => x.1 + x.2 = n)).card ≤ P.card := by
  apply Finset.card_le_card_of_injOn (fun x => x.1)
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at hx
    exact hx.1.1
  · intro x hx z hz hxz
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at hx hz
    simp only at hxz
    ext
    · exact hxz
    · omega

theorem EE_R_sum (d : ℕ) (P : Finset ℕ) (hP : ∀ r ∈ P, d / 2 < r ∧ r ≤ d) :
    ∑ n ∈ Finset.range (2 * d + 1),
      ((P ×ˢ P).filter (fun x : ℕ × ℕ => x.1 + x.2 = n)).card = P.card * P.card := by
  rw [← Finset.card_product]
  symm
  apply Finset.card_eq_sum_card_fiberwise
  intro x hx
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hx ⊢
  have h1 := hP _ hx.1
  have h2 := hP _ hx.2
  omega

theorem EE_E_triv (d : ℕ) (P : Finset ℕ) (hP : ∀ r ∈ P, d / 2 < r ∧ r ≤ d) :
    ∑ n ∈ Finset.range (2 * d + 1),
      (((P ×ˢ P).filter (fun x : ℕ × ℕ => x.1 + x.2 = n)).card : ℝ) ^ 2 ≤ (P.card : ℝ) ^ 3 := by
  have h1 : ∀ n ∈ Finset.range (2 * d + 1),
      (((P ×ˢ P).filter (fun x : ℕ × ℕ => x.1 + x.2 = n)).card : ℝ) ^ 2 ≤
      (P.card : ℝ) * (((P ×ˢ P).filter (fun x : ℕ × ℕ => x.1 + x.2 = n)).card : ℝ) := by
    intro n _
    have h := EE_R_le_k P n
    have hr : (((P ×ˢ P).filter (fun x : ℕ × ℕ => x.1 + x.2 = n)).card : ℝ) ≤ P.card := by
      exact_mod_cast h
    have h0 : (0 : ℝ) ≤ (((P ×ˢ P).filter (fun x : ℕ × ℕ => x.1 + x.2 = n)).card : ℝ) :=
      Nat.cast_nonneg _
    nlinarith
  calc _ ≤ ∑ n ∈ Finset.range (2 * d + 1), (P.card : ℝ) *
        (((P ×ˢ P).filter (fun x : ℕ × ℕ => x.1 + x.2 = n)).card : ℝ) := Finset.sum_le_sum h1
    _ = (P.card : ℝ) * ((∑ n ∈ Finset.range (2 * d + 1),
        ((P ×ˢ P).filter (fun x : ℕ × ℕ => x.1 + x.2 = n)).card : ℕ) : ℝ) := by
          rw [← Finset.mul_sum]; push_cast; rfl
    _ = (P.card : ℝ) ^ 3 := by
          rw [EE_R_sum d P hP]; push_cast; ring

set_option maxHeartbeats 4000000 in
theorem EE_E_sieve (d : ℕ) (P : Finset ℕ) (hP : ∀ r ∈ P, d / 2 < r ∧ r ≤ d)
    (hPp : ∀ r ∈ P, r.Prime) (hd : 1000 ≤ d) (y : ℕ) (hy : 2 ≤ y) :
    ∑ n ∈ Finset.range (2 * d + 1),
      (((P ×ˢ P).filter (fun x : ℕ × ℕ => x.1 + x.2 = n)).card : ℝ) ^ 2 ≤
      (2 * (d : ℝ) + 1) * (2 * (8 * (d : ℝ) / (Real.log ((y : ℝ) + 1)) ^ 2) ^ 2 * 1000000 +
        2 * ((((y ^ 8 : ℕ) : ℝ)) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + 2 * (y : ℝ)) ^ 2)
    := by
  have hy2 : (2 : ℝ) ≤ y := by exact_mod_cast hy
  have hly : 0 < Real.log ((y : ℝ) + 1) := Real.log_pos (by linarith)
  have hl2 : 0 < (Real.log ((y : ℝ) + 1)) ^ 2 := by positivity
  have he0 : 0 ≤ ((((y ^ 8 : ℕ) : ℝ)) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 +
      2 * (y : ℝ)) := by
    have : 0 ≤ Real.log ((y ^ 8 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_pow _ _ (by omega))
    positivity
  have hper : ∀ n ∈ Finset.range (2 * d + 1),
      (((P ×ˢ P).filter (fun x : ℕ × ℕ => x.1 + x.2 = n)).card : ℝ) ^ 2 ≤
      2 * (8 * (d : ℝ) / (Real.log ((y : ℝ) + 1)) ^ 2) ^ 2 * (CentralSelberg.singular n) ^ 2 +
        2 * ((((y ^ 8 : ℕ) : ℝ)) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 +
          2 * (y : ℝ)) ^ 2 := by
    intro n hn
    have hn2 : n ≤ 2 * d := by have := Finset.mem_range.mp hn; omega
    by_cases h0 : ((P ×ˢ P).filter (fun x : ℕ × ℕ => x.1 + x.2 = n)).card = 0
    · rw [h0, Nat.cast_zero, zero_pow two_ne_zero]; positivity
    · obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      rw [Finset.mem_filter, Finset.mem_product] at hx
      obtain ⟨⟨h1, h2⟩, hsum⟩ := hx
      have p1 := hPp _ h1
      have p2 := hPp _ h2
      have m1 := hP _ h1
      have m2 := hP _ h2
      have o1 : x.1 % 2 = 1 := by
        rcases p1.eq_two_or_odd with h | h
        · omega
        · exact h
      have o2 : x.2 % 2 = 1 := by
        rcases p2.eq_two_or_odd with h | h
        · omega
        · exact h
      have hev : 2 ∣ n := by omega
      have hn0 : 0 < n := by omega
      have hRle : ((P ×ˢ P).filter (fun x : ℕ × ℕ => x.1 + x.2 = n)).card ≤
          (OAI.Problem337.PrimePairSieve.primePairs n).card := by
        apply Finset.card_le_card_of_injOn (fun x => x.1)
        · intro z hz
          simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at hz
          obtain ⟨⟨hz1, hz2⟩, hzs⟩ := hz
          have q1 := hPp _ hz1
          have q2 := hPp _ hz2
          have q1' := q1.two_le
          have q2' := q2.two_le
          simp only [OAI.Problem337.PrimePairSieve.primePairs, Finset.coe_filter,
            Finset.mem_Icc, Set.mem_setOf_eq]
          refine ⟨⟨by omega, by omega⟩, q1, ?_⟩
          have : n - z.1 = z.2 := by omega
          rw [this]; exact q2
        · intro z hz w hw hzw
          simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at hz hw
          simp only at hzw
          ext
          · exact hzw
          · omega
      have hs := EE_sieve_n n y hev hn0 hy
      have hS1 := CentralSelberg.singular_one_le n
      have hRr : (((P ×ˢ P).filter (fun x : ℕ × ℕ => x.1 + x.2 = n)).card : ℝ) ≤
          (OAI.Problem337.PrimePairSieve.primePairs n).card := by exact_mod_cast hRle
      have h4n : 4 * (n : ℝ) * CentralSelberg.singular n / (Real.log ((y : ℝ) + 1)) ^ 2 ≤
          (8 * (d : ℝ) / (Real.log ((y : ℝ) + 1)) ^ 2) * CentralSelberg.singular n := by
        rw [div_mul_eq_mul_div]
        apply div_le_div_of_nonneg_right _ hl2.le
        have : (n : ℝ) ≤ 2 * d := by exact_mod_cast hn2
        nlinarith
      have hR0 : (0 : ℝ) ≤ (((P ×ˢ P).filter (fun x : ℕ × ℕ => x.1 + x.2 = n)).card : ℝ) :=
        Nat.cast_nonneg _
      have hA0 : 0 ≤ (8 * (d : ℝ) / (Real.log ((y : ℝ) + 1)) ^ 2) * CentralSelberg.singular n := by
        apply mul_nonneg (by positivity) (by linarith)
      set A := (8 * (d : ℝ) / (Real.log ((y : ℝ) + 1)) ^ 2) with hA
      set e := ((((y ^ 8 : ℕ) : ℝ)) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + 2 * (y : ℝ))
        with he
      set R := (((P ×ˢ P).filter (fun x : ℕ × ℕ => x.1 + x.2 = n)).card : ℝ) with hRdef
      have hfin : R ≤ A * CentralSelberg.singular n + e := by linarith
      have hsq : R ^ 2 ≤ (A * CentralSelberg.singular n + e) ^ 2 :=
        pow_le_pow_left₀ hR0 hfin 2
      nlinarith [sq_nonneg (A * CentralSelberg.singular n - e)]
  have hsing := EE_sing_sq (2 * d)
  have hsing' : ∑ n ∈ Finset.range (2 * d + 1), (CentralSelberg.singular n) ^ 2 ≤
      1000000 * (2 * (d : ℝ) + 1) := by
    have : ((2 * d : ℕ) : ℝ) = 2 * (d : ℝ) := by push_cast; ring
    rw [this] at hsing
    exact hsing
  calc _ ≤ ∑ n ∈ Finset.range (2 * d + 1),
        (2 * (8 * (d : ℝ) / (Real.log ((y : ℝ) + 1)) ^ 2) ^ 2 * (CentralSelberg.singular n) ^ 2 +
          2 * ((((y ^ 8 : ℕ) : ℝ)) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 +
            2 * (y : ℝ)) ^ 2) := Finset.sum_le_sum hper
    _ = 2 * (8 * (d : ℝ) / (Real.log ((y : ℝ) + 1)) ^ 2) ^ 2 *
          (∑ n ∈ Finset.range (2 * d + 1), (CentralSelberg.singular n) ^ 2) +
        (2 * (d : ℝ) + 1) * (2 * ((((y ^ 8 : ℕ) : ℝ)) ^ 2 *
          (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + 2 * (y : ℝ)) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
          push_cast; ring
    _ ≤ 2 * (8 * (d : ℝ) / (Real.log ((y : ℝ) + 1)) ^ 2) ^ 2 * (1000000 * (2 * (d : ℝ) + 1)) +
        (2 * (d : ℝ) + 1) * (2 * ((((y ^ 8 : ℕ) : ℝ)) ^ 2 *
          (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + 2 * (y : ℝ)) ^ 2) := by
          gcongr
    _ = _ := by ring

theorem EE_arith (L D s : ℝ) (hL : 0 < L) (hD : 0 < D) (hs : s ^ 2 = D) :
    (6 * L / D) ^ 4 * (D * ((3 * D) * (2 * (8192 * D / L ^ 2) ^ 2 * 1000000 +
      2 * (3 * s * (1 + L) ^ 4) ^ 2))) =
      6 * 1000000 * 1296 * 8192 ^ 2 + 69984 * (L ^ 4 * (1 + L) ^ 8) / D := by
  have hs2 : (3 * s * (1 + L) ^ 4) ^ 2 = 9 * D * (1 + L) ^ 8 := by
    rw [mul_pow, mul_pow, hs]; ring
  rw [hs2]
  have hL' : L ≠ 0 := hL.ne'
  have hD' : D ≠ 0 := hD.ne'
  field_simp
  ring

end EEsieve

set_option maxHeartbeats 4000000 in
theorem Conjectures.Erdos.Beal16SelbergPrimeFourthMoment : (
∀ d : ℕ, 1000 ≤ d →
  let P : Finset ℕ := (Finset.Ioc (d / 2) d).filter Nat.Prime
  0 < P.card ∧
  (Finset.univ.sum fun t : Fin d =>
    ‖((P.card : ℂ)⁻¹ *
      P.sum fun r =>
        Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (t.val : ℂ) / (d : ℂ)))‖ ^ 4)
    ≤ (10 : ℝ) ^ 28) := by
  intro d hd P
  have hPmem : ∀ r ∈ P, d / 2 < r ∧ r ≤ d := by
    intro r hr
    exact Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1
  have hPprime : ∀ r ∈ P, r.Prime := fun r hr => (Finset.mem_filter.mp hr).2
  have hkpos : 0 < P.card := by
    obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (d / 2) (by omega)
    apply Finset.card_pos.mpr
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h1, by omega⟩, hp⟩⟩
  refine ⟨hkpos, ?_⟩
  have hK : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast hkpos
  have hK1 : (1 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hkpos
  have hD : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hT : (Finset.univ.sum fun t : Fin d =>
      ‖((P.card : ℂ)⁻¹ * P.sum fun r =>
        Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (t.val : ℂ) / (d : ℂ)))‖ ^ 4)
      = ((P.card : ℝ)⁻¹) ^ 4 * ((d : ℝ) * ∑ n ∈ Finset.range (2 * d + 1),
        (((P ×ˢ P).filter (fun x : ℕ × ℕ => x.1 + x.2 = n)).card : ℝ) ^ 2) := by
    rw [← EE_fourier d (by omega) P hPmem, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
  rw [hT]
  have hE0 : 0 ≤ ∑ n ∈ Finset.range (2 * d + 1),
      (((P ×ˢ P).filter (fun x : ℕ × ℕ => x.1 + x.2 = n)).card : ℝ) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  -- trivial bound: T ≤ d / k
  have htriv : ((P.card : ℝ)⁻¹) ^ 4 * ((d : ℝ) * ∑ n ∈ Finset.range (2 * d + 1),
      (((P ×ˢ P).filter (fun x : ℕ × ℕ => x.1 + x.2 = n)).card : ℝ) ^ 2) ≤
      (d : ℝ) / (P.card : ℝ) := by
    have hE := EE_E_triv d P hPmem
    calc _ ≤ ((P.card : ℝ)⁻¹) ^ 4 * ((d : ℝ) * (P.card : ℝ) ^ 3) := by gcongr
      _ = (d : ℝ) / (P.card : ℝ) := by field_simp
  by_cases hsmall : d ≤ 10 ^ 28
  · have hd28 : (d : ℝ) ≤ 10 ^ 28 := by exact_mod_cast hsmall
    refine htriv.trans ?_
    rw [div_le_iff₀ hK]
    linarith
  have hbig : 10 ^ 28 ≤ d := by omega
  have hcheb := EE_cheb d hbig
  change (d : ℝ) ≤ 6 * Real.log d * (P.card : ℝ) at hcheb
  by_cases hmid : Real.log d ≤ 10 ^ 27
  · refine htriv.trans ?_
    rw [div_le_iff₀ hK]
    have h1 := mul_le_mul_of_nonneg_right hmid hK.le
    linarith
  push Not at hmid
  set L := Real.log (d : ℝ) with hL
  have hL0 : 0 < L := by linarith
  obtain ⟨y, hy1, hy2⟩ := EE_root32 d
  have hy3 : 2 ≤ y := by
    by_contra hcon
    have h1 : y + 1 ≤ 2 := by omega
    have := Nat.pow_le_pow_left h1 32
    norm_num at this
    omega
  have hE := EE_E_sieve d P hPmem hPprime hd y hy3
  -- l ≥ L / 32
  have hyR : (2 : ℝ) ≤ y := by exact_mod_cast hy3
  have hlL : L ≤ 32 * Real.log ((y : ℝ) + 1) := by
    have h1 : (d : ℝ) ≤ ((y : ℝ) + 1) ^ 32 := by exact_mod_cast hy2.le
    have h2 := Real.log_le_log hD h1
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith
  have hly : 0 < Real.log ((y : ℝ) + 1) := Real.log_pos (by linarith)
  have hA : 8 * (d : ℝ) / (Real.log ((y : ℝ) + 1)) ^ 2 ≤ 8192 * (d : ℝ) / L ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : L ^ 2 ≤ 1024 * (Real.log ((y : ℝ) + 1)) ^ 2 := by
      calc L ^ 2 ≤ (32 * Real.log ((y : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ hL0.le hlL 2
        _ = 1024 * (Real.log ((y : ℝ) + 1)) ^ 2 := by ring
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * (d : ℝ))
    linarith
  -- error term
  have hsq : Real.sqrt (d : ℝ) ^ 2 = d := Real.sq_sqrt hD.le
  have hy16 : (((y ^ 8 : ℕ) : ℝ)) ^ 2 ≤ Real.sqrt d := by
    rw [Real.le_sqrt (by positivity) hD.le]
    have : ((y ^ 8) ^ 2) ^ 2 ≤ d := by
      calc ((y ^ 8) ^ 2) ^ 2 = y ^ 32 := by ring
        _ ≤ d := hy1
    exact_mod_cast this
  have hy8d : (((y ^ 8 : ℕ) : ℝ)) ≤ d := by
    have : y ^ 8 ≤ d := le_trans (Nat.pow_le_pow_right (by omega) (by norm_num)) hy1
    exact_mod_cast this
  have hy8pos : (1 : ℝ) ≤ (((y ^ 8 : ℕ) : ℝ)) := by
    exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hlog8 : Real.log (((y ^ 8 : ℕ) : ℝ)) ≤ L := Real.log_le_log (by linarith) hy8d
  have hlog80 : 0 ≤ Real.log (((y ^ 8 : ℕ) : ℝ)) := Real.log_nonneg hy8pos
  have hyle : (y : ℝ) ≤ Real.sqrt d := by
    refine le_trans ?_ hy16
    have : y ≤ (y ^ 8) ^ 2 := by
      calc y ≤ y ^ 16 := Nat.le_self_pow (by norm_num) _
        _ = (y ^ 8) ^ 2 := by ring
    exact_mod_cast this
  have hL1 : (1 : ℝ) ≤ (1 + L) ^ 4 := one_le_pow₀ (by linarith)
  have he : ((((y ^ 8 : ℕ) : ℝ)) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 + 2 * (y : ℝ)) ≤
      3 * Real.sqrt d * (1 + L) ^ 4 := by
    have h1 : (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 ≤ (1 + L) ^ 4 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 4
    have hs0 : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
    have h2 : (((y ^ 8 : ℕ) : ℝ)) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 ≤
        Real.sqrt d * (1 + L) ^ 4 := mul_le_mul hy16 h1 (by positivity) hs0
    have h3 : Real.sqrt d ≤ Real.sqrt d * (1 + L) ^ 4 := le_mul_of_one_le_right hs0 hL1
    linarith
  have he0 : 0 ≤ ((((y ^ 8 : ℕ) : ℝ)) ^ 2 * (1 + Real.log ((y ^ 8 : ℕ) : ℝ)) ^ 4 +
      2 * (y : ℝ)) := by positivity
  have hA0 : 0 ≤ 8 * (d : ℝ) / (Real.log ((y : ℝ) + 1)) ^ 2 := by positivity
  have hE2 : ∑ n ∈ Finset.range (2 * d + 1),
      (((P ×ˢ P).filter (fun x : ℕ × ℕ => x.1 + x.2 = n)).card : ℝ) ^ 2 ≤
      (3 * (d : ℝ)) * (2 * (8192 * (d : ℝ) / L ^ 2) ^ 2 * 1000000 +
        2 * (3 * Real.sqrt d * (1 + L) ^ 4) ^ 2) := by
    refine hE.trans ?_
    have hd1 : 2 * (d : ℝ) + 1 ≤ 3 * d := by
      have : (1000 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    gcongr
  -- k⁻¹ ≤ 6 L / d
  have hkinv : (P.card : ℝ)⁻¹ ≤ 6 * L / d := by
    rw [inv_le_iff_one_le_mul₀ hK, div_mul_eq_mul_div, le_div_iff₀ hD]
    linarith
  have hkinv0 : 0 ≤ (P.card : ℝ)⁻¹ := by positivity
  -- u ≤ d
  have hu : L ^ 4 * (1 + L) ^ 8 ≤ d := by
    have hexp : Real.exp L = d := Real.exp_log hD
    have h13 := Real.pow_div_factorial_le_exp L hL0.le 13
    have hfac : ((Nat.factorial 13 : ℕ) : ℝ) = 6227020800 := by
      norm_num [Nat.factorial]
    rw [hfac, hexp] at h13
    have h2L : (1 + L) ^ 8 ≤ (2 * L) ^ 8 := pow_le_pow_left₀ (by linarith) (by linarith) 8
    have hL12 : 0 ≤ L ^ 12 := by positivity
    have hbigL : (256 * 6227020800 : ℝ) ≤ L := by linarith
    have : L ^ 4 * (1 + L) ^ 8 ≤ 256 * L ^ 12 := by
      calc L ^ 4 * (1 + L) ^ 8 ≤ L ^ 4 * (2 * L) ^ 8 :=
            mul_le_mul_of_nonneg_left h2L (by positivity)
        _ = 256 * L ^ 12 := by ring
    have h3 : 256 * L ^ 12 * 6227020800 ≤ L ^ 13 := by
      have := mul_le_mul_of_nonneg_right hbigL hL12
      have e : L * L ^ 12 = L ^ 13 := by ring
      linarith
    have h4 : L ^ 13 / 6227020800 ≤ d := h13
    rw [div_le_iff₀ (by norm_num)] at h4
    linarith
  calc ((P.card : ℝ)⁻¹) ^ 4 * ((d : ℝ) * ∑ n ∈ Finset.range (2 * d + 1),
        (((P ×ˢ P).filter (fun x : ℕ × ℕ => x.1 + x.2 = n)).card : ℝ) ^ 2)
      ≤ (6 * L / d) ^ 4 * ((d : ℝ) * ((3 * (d : ℝ)) * (2 * (8192 * (d : ℝ) / L ^ 2) ^ 2 * 1000000 +
        2 * (3 * Real.sqrt d * (1 + L) ^ 4) ^ 2))) :=
        mul_le_mul (pow_le_pow_left₀ hkinv0 hkinv 4) (mul_le_mul_of_nonneg_left hE2 hD.le)
          (mul_nonneg hD.le hE0) (by positivity)
    _ = 6 * 1000000 * 1296 * 8192 ^ 2 + 69984 * (L ^ 4 * (1 + L) ^ 8) / d :=
        EE_arith L d (Real.sqrt d) hL0 hD hsq
    _ ≤ 6 * 1000000 * 1296 * 8192 ^ 2 + 69984 := by
        have : 69984 * (L ^ 4 * (1 + L) ^ 8) / d ≤ 69984 := by
          rw [div_le_iff₀ hD]; linarith
        linarith
    _ ≤ (10 : ℝ) ^ 28 := by norm_num
