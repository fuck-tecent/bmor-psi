import Mathlib

namespace WeightedConductor

open Finset
open scoped BigOperators

private structure Row where
  base : ℕ
  upper : ℚ
  lower : ℚ
  bound : ℚ

private def table : Fin 10 → Row := ![
  ⟨2, 177/250, 261/250, 483/100⟩,
  ⟨3, 289/500, 1071/1000, 129/50⟩,
  ⟨5, 56/125, 221/200, 169/100⟩,
  ⟨7, 189/500, 1129/1000, 143/100⟩,
  ⟨11, 151/500, 1161/1000, 31/25⟩,
  ⟨13, 139/500, 1173/1000, 119/100⟩,
  ⟨17, 243/1000, 1193/1000, 111/100⟩,
  ⟨19, 23/100, 601/500, 109/100⟩,
  ⟨23, 209/1000, 152/125, 26/25⟩,
  ⟨29, 93/500, 617/500, 1⟩]

private def rowIndex (p : ℕ) : Fin 10 :=
  if p = 2 then 0 else if p = 3 then 1 else if p = 5 then 2 else
  if p = 7 then 3 else if p = 11 then 4 else if p = 13 then 5 else
  if p = 17 then 6 else if p = 19 then 7 else if p = 23 then 8 else 9

def cap (p : ℕ) : ℚ := (table (rowIndex p)).bound

private theorem index_large {p : ℕ} (hp : 29 ≤ p) : rowIndex p = 9 := by
  unfold rowIndex
  split_ifs <;> omega

private theorem row_le {p : ℕ} (hp : p.Prime) : (table (rowIndex p)).base ≤ p := by
  by_cases h : p < 29
  · have hf : ∀ j : Fin 29, j.val.Prime → (table (rowIndex j.val)).base ≤ j.val := by decide +kernel
    exact hf ⟨p,h⟩ hp
  · rw [index_large (by omega)]
    exact (by decide : (table 9).base ≤ 29) |>.trans (by omega)

-- The first ten exponents are verified in ℚ. At all higher exponents the
-- complete geometric series, divided by the tenth power, gives an upper bound.
set_option maxRecDepth 10000 in
private theorem certificate (i : Fin 10) :
    let r := table i
    1 < r.base ∧ 0 ≤ r.upper ∧ r.upper < 1 ∧ 1 ≤ r.lower ∧ 1 ≤ r.bound ∧
    1 ≤ (r.base : ℚ) * r.upper ^ 2 ∧ r.lower ^ 16 ≤ (r.base : ℚ) ∧
    (∀ e : Fin 10, (r.base : ℚ) / (r.base-1) *
      (∑ k ∈ Finset.range (e.val+2), r.upper ^ k) ≤ r.bound * r.lower ^ (e.val+1)) ∧
    (r.base : ℚ) / (r.base-1) ≤ r.bound * r.lower ^ 10 * (1-r.upper) := by
  revert i
  decide +kernel

theorem cap_one_le (p : ℕ) : (1 : ℝ) ≤ (cap p : ℝ) := by
  exact_mod_cast (certificate (rowIndex p)).2.2.2.2.1

private theorem rational_bound (i : Fin 10) (e : ℕ) (he : 0 < e) :
    let r := table i
    (r.base : ℚ) / (r.base-1) * (∑ k ∈ Finset.range (e+1), r.upper ^ k) ≤
      r.bound * r.lower ^ e := by
  obtain ⟨hb, hu0, hu1, hl, hc, _, _, hfinite, htail⟩ := certificate i
  dsimp only
  let r := table i
  change (r.base : ℚ) / (r.base-1) * (∑ k ∈ Finset.range (e+1), r.upper ^ k) ≤ r.bound * r.lower ^ e
  change 1 < r.base at hb
  change 0 ≤ r.upper at hu0
  change r.upper < 1 at hu1
  change 1 ≤ r.lower at hl
  change 1 ≤ r.bound at hc
  by_cases hs : e ≤ 10
  · simpa only [show e-1+2=e+1 by omega, show e-1+1=e by omega] using
      hfinite ⟨e-1, by omega⟩
  · have ht : 0 < 1-r.upper := sub_pos.mpr hu1
    have hb' : (1 : ℚ) < r.base := by exact_mod_cast hb
    have hb0 : 0 ≤ (r.base : ℚ) / (r.base-1) := by positivity
    have hsum : (∑ k ∈ Finset.range (e+1), r.upper ^ k) * (1-r.upper) ≤ 1 := by
      nlinarith [geom_sum_mul r.upper (e+1), pow_nonneg hu0 (e+1)]
    apply (le_of_mul_le_mul_right · ht)
    calc
      _ = (r.base : ℚ) / (r.base-1) * ((∑ k ∈ Finset.range (e+1), r.upper ^ k) * (1-r.upper)) := by ring
      _ ≤ (r.base : ℚ) / (r.base-1) := by simpa using mul_le_mul_of_nonneg_left hsum hb0
      _ ≤ r.bound * r.lower ^ 10 * (1-r.upper) := htail
      _ ≤ r.bound * r.lower ^ e * (1-r.upper) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hl (by omega)) (by linarith)) ht.le

theorem local_bound {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    (p : ℝ) / (p - 1) * (∑ k ∈ Finset.range (e+1), ((p : ℝ)^(-(1/2 : ℝ))) ^ k)
      ≤ (cap p : ℝ) * ((p : ℝ) ^ (1/16 : ℝ)) ^ e := by
  let i := rowIndex p
  let r := table i
  obtain ⟨hb, hu0, _, hl, hc, hsq, hpow, _, _⟩ := certificate i
  have hb' : (1 : ℝ) < r.base := by exact_mod_cast hb
  have hb_le : (r.base : ℝ) ≤ p := by exact_mod_cast row_le hp
  have hp' : (1 : ℝ) < p := hb'.trans_le hb_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hU : 0 ≤ (r.upper : ℝ) := by exact_mod_cast hu0
  have hL : (1 : ℝ) ≤ r.lower := by exact_mod_cast hl
  have hB : (1 : ℝ) ≤ r.bound := by exact_mod_cast hc
  have hsq' : (1 : ℝ) ≤ r.base * (r.upper : ℝ)^2 := by exact_mod_cast hsq
  have hpow' : (r.lower : ℝ)^16 ≤ r.base := by exact_mod_cast hpow
  have hU' : (p : ℝ)^(-(1/2 : ℝ)) ≤ (r.upper : ℝ) := by
    rw [Real.rpow_neg hp0.le, ← Real.sqrt_eq_rpow, inv_le_iff_one_le_mul₀ (Real.sqrt_pos.2 hp0)]
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg hU (Real.sqrt_nonneg _))
    rw [one_pow, mul_pow, Real.sq_sqrt hp0.le, mul_comm]
    exact hsq'.trans (mul_le_mul_of_nonneg_right hb_le (sq_nonneg _))
  have hL' : (r.lower : ℝ) ≤ (p : ℝ) ^ (1/16 : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 16) (by decide) (Real.rpow_nonneg hp0.le _)
    rw [one_div, show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num,
      Real.rpow_inv_natCast_pow hp0.le (by decide : (16 : ℕ) ≠ 0)]
    exact hpow'.trans hb_le
  have hquot : (p : ℝ)/(p-1) ≤ (r.base : ℝ)/(r.base-1) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hgeom : (∑ k ∈ Finset.range (e+1), ((p : ℝ)^(-(1/2:ℝ)))^k) ≤
      ∑ k ∈ Finset.range (e+1), (r.upper:ℝ)^k :=
    Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (Real.rpow_nonneg hp0.le _) hU' k
  calc
    _ ≤ (r.base : ℝ)/(r.base-1) * ∑ k ∈ Finset.range (e+1), (r.upper:ℝ)^k :=
      mul_le_mul hquot hgeom (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ ≤ (r.bound:ℝ) * (r.lower:ℝ)^e := by exact_mod_cast rational_bound i e he
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hL' e) (by linarith)

theorem caps_bound (S : Finset ℕ) : (∏ p ∈ S, (cap p : ℝ)) ≤ 64 := by
  classical
  let R := Finset.range 29
  have houtside (p : ℕ) (h : p ∉ R) : (cap p : ℝ) = 1 := by
    have hp : 29 ≤ p := by simpa [R] using h
    rw [cap,index_large hp]
    norm_num [table]
  have hinter : (∏ p ∈ S ∩ R, (cap p : ℝ)) = ∏ p ∈ S, (cap p : ℝ) := by
    refine Finset.prod_subset Finset.inter_subset_left ?_
    intro p hp h
    exact houtside p (fun hr => h (Finset.mem_inter.mpr ⟨hp,hr⟩))
  have hall : (∏ p ∈ R, (cap p : ℝ)) ≤ 64 := by
    have hq : (∏ p ∈ Finset.range 29, cap p) ≤ (64 : ℚ) := by decide +kernel
    exact_mod_cast hq
  rw [← hinter]
  have hdiff : (1 : ℝ) ≤ ∏ p ∈ R \ (S∩R), (cap p : ℝ) := by
    calc
      (1 : ℝ) = ∏ _p ∈ R \ (S ∩ R), (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun p _ => cap_one_le p)
  calc
    _ ≤ (∏ p ∈ R \ (S ∩ R), (cap p : ℝ)) * (∏ p ∈ S ∩ R, (cap p : ℝ)) :=
      le_mul_of_one_le_left (Finset.prod_nonneg fun p _ => zero_le_one.trans (cap_one_le p)) hdiff
    _ = ∏ p ∈ R, (cap p : ℝ) := Finset.prod_sdiff Finset.inter_subset_right
    _ ≤ _ := hall

end WeightedConductor
namespace WeightedConductor

theorem weighted_sum (N : ℕ) (hN : 2 ≤ N) (s : ℝ) (hs : (1/2:ℝ) ≤ s) :
    (∑ q ∈ N.divisors, ((q:ℝ)/(N:ℝ))^s) ≤
      ∏ p ∈ N.primeFactors, ∑ k ∈ Finset.range (N.factorization p + 1),
        ((p:ℝ)^(-(1/2:ℝ)))^k := by
  classical
  let a : ArithmeticFunction ℝ :=
    ⟨fun d : ℕ => (d : ℝ)^(-(1/2:ℝ)), by norm_num⟩
  have ha : a.IsMultiplicative := by
    constructor
    · change ((1:ℕ):ℝ)^(-(1/2:ℝ))=1
      simp
    · intro m n _
      change ((m*n:ℕ):ℝ)^(-(1/2:ℝ)) = _ * _
      rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      rfl
  let g : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * a
  have hg : g.IsMultiplicative := ArithmeticFunction.isMultiplicative_zeta.natCast.mul ha
  have hsum (d : ℕ) : g d = ∑ e ∈ d.divisors, a e :=
    ArithmeticFunction.coe_zeta_mul_apply
  calc
    _ ≤ ∑ q ∈ N.divisors, ((q:ℝ)/(N:ℝ))^(1/2:ℝ) := by
      refine Finset.sum_le_sum fun q hq => ?_
      have qpos := Nat.pos_of_mem_divisors hq
      have npos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      apply Real.rpow_le_rpow_of_exponent_ge (div_pos (by exact_mod_cast qpos) npos) _ hs
      exact (div_le_one npos).2 (by exact_mod_cast Nat.divisor_le hq)
    _ = ∑ q ∈ N.divisors, a (N/q) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have qpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hq
      change _ = ((N/q:ℕ):ℝ)^(-(1/2:ℝ))
      rw [Nat.cast_div (Nat.dvd_of_mem_divisors hq) qpos.ne',
        Real.rpow_neg_eq_inv_rpow, inv_div]
    _ = g N := (Nat.sum_div_divisors N a).trans (hsum N).symm
    _ = _ := by
      rw [hg.multiplicative_factorization g (by omega : N ≠ 0)]
      refine Finset.prod_congr N.support_factorization fun p hp => ?_
      change g (p^(N.factorization p)) = _
      rw [hsum, Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors hp)]
      refine Finset.sum_congr rfl fun k _ => ?_
      change ((p^k:ℕ):ℝ)^(-(1/2:ℝ)) = _
      rw [Nat.cast_pow, Real.rpow_pow_comm (Nat.cast_nonneg _) (-(1/2:ℝ)) k]

end WeightedConductor
open Finset

namespace WeightedConductor

private theorem totient_ratio {N : ℕ} (hN : 0 < N) :
    (N:ℝ)/(N.totient:ℝ) = ∏ p ∈ N.primeFactors, (p:ℝ)/((p:ℝ)-1) := by
  have hp1 (p : ℕ) (hp : p ∈ N.primeFactors) : 1 < p :=
    (Nat.prime_of_mem_primeFactors hp).one_lt
  have hphi : (N.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hN).ne'
  have hP : (∏ p ∈ N.primeFactors, ((p:ℝ)-1)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have h : (1:ℝ) < p := by exact_mod_cast hp1 p hp
    linarith
  have hD : ∏ p ∈ N.primeFactors, (↑(p-1):ℝ) = ∏ p ∈ N.primeFactors, ((p:ℝ)-1) := by
    refine Finset.prod_congr rfl (fun p hp => ?_)
    rw [Nat.cast_sub (by have := hp1 p hp; omega)]
    norm_num
  have h : (N.totient:ℝ) * (∏ p ∈ N.primeFactors, (p:ℝ)) =
      (N:ℝ) * (∏ p ∈ N.primeFactors, ((p:ℝ)-1)) := by
    rw [← hD]
    simpa only [Nat.cast_mul, Nat.cast_prod] using
      congrArg (fun n : ℕ => (n:ℝ)) (Nat.totient_mul_prod_primeFactors N)
  rw [Finset.prod_div_distrib, div_eq_div_iff hphi hP]
  linarith only [h]

private theorem primePower_prod {N : ℕ} (hN : 0 < N) :
    (∏ p ∈ N.primeFactors, ((p:ℝ) ^ (1/16:ℝ))^(N.factorization p)) = (N:ℝ)^(1/16:ℝ) := by
  calc
    _ = ∏ p ∈ N.primeFactors, (((p:ℝ)^(N.factorization p))^(1/16:ℝ)) := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast_mul (by positivity), mul_comm]
    _ = (∏ p ∈ N.primeFactors, ((p:ℝ)^(N.factorization p)))^(1/16:ℝ) :=
      Real.finsetProd_rpow _ _ (by intros; positivity) _
    _ = (N:ℝ)^(1/16:ℝ) := by
      congr 1
      exact_mod_cast (show (∏ p ∈ N.primeFactors, p^(N.factorization p)) = N by
        simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hN.ne')

theorem assemble (cap : ℕ → ℚ)
    (localBound : ∀ {p e : ℕ}, p.Prime → 0 < e →
      (p:ℝ)/((p:ℝ)-1) * (∑ k ∈ Finset.range (e+1), ((p:ℝ)^(-(1/2:ℝ)))^k) ≤
      (cap p : ℝ) * ((p:ℝ)^(1/16:ℝ))^e)
    (allCaps : ∀ S : Finset ℕ, (∏ p ∈ S, (cap p : ℝ)) ≤ 64)
    (N : ℕ) (hN : 2 ≤ N) (s : ℝ)
    (divSum : (∑ q ∈ N.divisors, ((q:ℝ)/(N:ℝ))^s) ≤
      ∏ p ∈ N.primeFactors, ∑ k ∈ Finset.range (N.factorization p+1), ((p:ℝ)^(-(1/2:ℝ)))^k) :
    (N:ℝ)/(N.totient:ℝ) * (∑ q ∈ N.divisors, ((q:ℝ)/(N:ℝ))^s) ≤
      64*(N:ℝ)^(1/16:ℝ) := by
  have hpos : 0 < N := by omega
  calc
    _ ≤ (N:ℝ)/(N.totient:ℝ) * (∏ p ∈ N.primeFactors, ∑ k ∈ Finset.range (N.factorization p+1), ((p:ℝ)^(-(1/2:ℝ)))^k) := by
      exact mul_le_mul_of_nonneg_left divSum (by positivity)
    _ = _ := by rw [totient_ratio hpos, ← Finset.prod_mul_distrib]
    _ ≤ ∏ p ∈ N.primeFactors, (cap p : ℝ) * ((p:ℝ)^(1/16:ℝ))^(N.factorization p) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        have h : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
        positivity
      · intro p hp
        have prime := Nat.prime_of_mem_primeFactors hp
        exact localBound prime (prime.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors hp))
    _ = (∏ p ∈ N.primeFactors, (cap p : ℝ)) * (N:ℝ)^(1/16:ℝ) := by
      rw [Finset.prod_mul_distrib, primePower_prod hpos]
    _ ≤ _ := mul_le_mul_of_nonneg_right (allCaps _) (by positivity)

end WeightedConductor

theorem Conjectures.Goldbach.AlpogeRouteWeightedConductorBudget :
∀ (N : ℕ), 2 ≤ N → ∀ s : ℝ, (1/2 : ℝ) ≤ s →
  ((N : ℝ) / (N.totient : ℝ)) *
    (∑ q ∈ N.divisors, ((q : ℝ) / (N : ℝ)) ^ s) ≤
    64 * (N : ℝ) ^ (1/16 : ℝ) := by
  intro N hN s hs
  exact WeightedConductor.assemble WeightedConductor.cap WeightedConductor.local_bound
    WeightedConductor.caps_bound N hN s (WeightedConductor.weighted_sum N hN s hs)
