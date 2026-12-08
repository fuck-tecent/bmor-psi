import Conjectures.Goldbach.LinnikFourUnconditional.A1
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-
Derived from goldbach-frontier. Copyright 2026 the authors.
Apache License, Version 2.0; see repository LICENSE.
Source: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Revision: b9a1090c996159da138958e0939535a836e49d63
Files: lean/Goldbach/Linnik4Pairs.lean; lean/Goldbach/Linnik4PairsAuxBound.lean; lean/Goldbach/Linnik4PairsAuxCentre.lean; lean/Goldbach/Linnik4PairsAuxClass.lean; lean/Goldbach/Linnik4PairsAuxFourier.lean; lean/Goldbach/Linnik4PairsAuxOrder.lean; lean/Goldbach/Linnik4PairsAuxRam.lean
Modified by cjz97: module regrouping and supported command scopes; local compatibility spellings; local continuity witnesses where needed
-/


section
namespace Goldbach
open Finset ArithmeticFunction
open scoped Classical
noncomputable section
namespace Linnik4Pairs
open ModelCount
def dvdId (a : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ∣ a then (n : ℝ) else 0, by simp⟩
lemma dvdId_apply (a n : ℕ) : dvdId a n = if n ∣ a then (n : ℝ) else 0 := rfl
lemma dvdId_mult (a : ℕ) : (dvdId a).IsMultiplicative := by
  refine ⟨by simp [dvdId_apply], fun {m n} hmn => ?_⟩
  simp only [dvdId_apply]
  by_cases hm : m ∣ a <;> by_cases hn : n ∣ a
  · rw [if_pos (hmn.mul_dvd_of_dvd_of_dvd hm hn), if_pos hm, if_pos hn]; push_cast; ring
  · rw [if_neg (fun h => hn ((dvd_mul_left n m).trans h)), if_neg hn]; simp
  · rw [if_neg (fun h => hm ((dvd_mul_right m n).trans h)), if_neg hm]; simp
  · rw [if_neg (fun h => hm ((dvd_mul_right m n).trans h)), if_neg hm]; simp
lemma ram_eq (q a : ℕ) :
    ram q a = (((moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) * dvdId a) q := by
  rw [ArithmeticFunction.mul_apply]
  rfl
lemma ram_mult (a : ℕ) :
    (((moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) * dvdId a).IsMultiplicative :=
  isMultiplicative_moebius.intCast.mul (dvdId_mult a)
lemma ram_mul {m n : ℕ} (a : ℕ) (h : m.Coprime n) : ram (m * n) a = ram m a * ram n a := by
  simp only [ram_eq]
  exact (ram_mult a).map_mul_of_coprime h
lemma ram_one (a : ℕ) : ram 1 a = 1 := by
  rw [ram_eq]; exact (ram_mult a).map_one
lemma ram_prime {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ram p a = (if p ∣ a then (p : ℝ) else 0) - 1 := by
  unfold ram
  rw [Nat.sum_divisorsAntidiagonal (fun i j => ((moebius i : ℤ) : ℝ) *
    (if j ∣ a then (j : ℝ) else 0)), hp.divisors, sum_pair (Ne.symm hp.ne_one)]
  simp [moebius_apply_prime hp, Nat.div_self hp.pos]
  ring
lemma ram_coprime_three {q : ℕ} (hq : q.Coprime 3) (a : ℕ) : ram q (3 * a) = ram q a := by
  unfold ram
  refine sum_congr rfl fun x hx => ?_
  have hx2 : x.2 ∣ q := ⟨x.1, by rw [mul_comm]; exact (Nat.mem_divisorsAntidiagonal.mp hx).1.symm⟩
  have hc : x.2.Coprime 3 := Nat.Coprime.coprime_dvd_left hx2 hq
  simp only [Nat.Coprime.dvd_mul_left hc]
lemma not_three_coprime {q : ℕ} (h : ¬ 3 ∣ q) : q.Coprime 3 :=
  ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h).symm
lemma ram_three_mul {q : ℕ} (h : ¬ 3 ∣ q) (a : ℕ) : ram (3 * q) (3 * a) = 2 * ram q a := by
  rw [ram_mul _ (not_three_coprime h).symm, ram_prime Nat.prime_three,
    if_pos (dvd_mul_right 3 a), ram_coprime_three (not_three_coprime h)]
  norm_num
lemma moebius_three_mul {q : ℕ} (h : ¬ 3 ∣ q) :
    ((moebius (3 * q) : ℤ) : ℝ) = -((moebius q : ℤ) : ℝ) := by
  rw [isMultiplicative_moebius.map_mul_of_coprime (not_three_coprime h).symm,
    moebius_apply_prime Nat.prime_three]
  push_cast; ring
lemma totient_three_mul {q : ℕ} (h : ¬ 3 ∣ q) :
    ((Nat.totient (3 * q) : ℕ) : ℝ) = 2 * (Nat.totient q : ℝ) := by
  rw [Nat.totient_mul (not_three_coprime h).symm, Nat.totient_prime Nat.prime_three]
  push_cast; ring
lemma moebius_three_mul_of_dvd {q : ℕ} (h : 3 ∣ q) : moebius (3 * q) = 0 := by
  apply moebius_eq_zero_of_not_squarefree
  rw [Nat.squarefree_mul_iff]
  rintro ⟨hc, -, -⟩
  exact Nat.prime_three.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc h)
def T3 (Q a : ℕ) : ℝ :=
  ∑ q ∈ (Icc 1 Q).filter (fun q => ¬ 3 ∣ q),
    (((moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)) ^ 2 * ram q a
lemma three_mul_image (Q : ℕ) :
    (Icc 1 Q).filter (fun q => 3 ∣ q) = (Icc 1 (Q / 3)).image (fun q => 3 * q) := by
  ext q
  simp only [mem_filter, mem_Icc, mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, k, rfl⟩
    exact ⟨k, ⟨by omega, by omega⟩, rfl⟩
  · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨by omega, by omega⟩, dvd_mul_right 3 k⟩
theorem sing_three (Q a : ℕ) : sing Q (3 * a) = T3 Q a + T3 (Q / 3) a / 2 := by
  rw [sing_eq, ← sum_filter_add_sum_filter_not (Icc 1 Q) (fun q => 3 ∣ q), add_comm]
  congr 1
  · refine sum_congr rfl fun q hq => ?_
    rw [ram_coprime_three (not_three_coprime (mem_filter.mp hq).2)]
  · rw [three_mul_image, sum_image (fun x _ y _ hxy => by omega), T3, sum_div,
      ← sum_filter_add_sum_filter_not (Icc 1 (Q / 3)) (fun q => 3 ∣ q)]
    have h0 : ∑ q ∈ (Icc 1 (Q / 3)).filter (fun q => 3 ∣ q),
        (((moebius (3 * q) : ℤ) : ℝ) / (Nat.totient (3 * q) : ℝ)) ^ 2 * ram (3 * q) (3 * a) = 0 :=
      sum_eq_zero fun q hq => by
        rw [moebius_three_mul_of_dvd (mem_filter.mp hq).2]; simp
    rw [h0, zero_add]
    refine sum_congr rfl fun q hq => ?_
    have h3 := (mem_filter.mp hq).2
    rw [moebius_three_mul h3, totient_three_mul h3, ram_three_mul h3]
    have hq0 : 0 < q := (mem_Icc.mp (mem_filter.mp hq).1).1
    have hφ : (Nat.totient q : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq0).ne'
    field_simp
def D3 (R : ℕ) : Finset ℕ := (Icc 1 R).filter (fun d => ¬ 3 ∣ d)
def S3 (R a : ℕ) : ℝ :=
  ∑ d1 ∈ D3 R, ∑ d2 ∈ D3 R, modelWeight R d1 * modelWeight R d2 * gterm d1 d2 a
lemma quad_eq (R a : ℕ) (D : Finset ℕ) (hD : D ⊆ Icc 1 R) :
    ∑ d1 ∈ D, ∑ d2 ∈ D, modelWeight R d1 * modelWeight R d2 * gterm d1 d2 a =
      ∑ q ∈ Icc 1 R, (∑ d ∈ D.filter (fun d => q ∣ d), modelWeight R d / (d : ℝ)) ^ 2 *
        ram q a := by
  have h1 : ∀ d1 ∈ D, ∀ d2 ∈ D,
      modelWeight R d1 * modelWeight R d2 * gterm d1 d2 a
        = ∑ q ∈ Icc 1 R, (if q ∣ d1 then modelWeight R d1 / (d1 : ℝ) else 0) *
            (if q ∣ d2 then modelWeight R d2 / (d2 : ℝ) else 0) * ram q a := by
    intro d1 hd1 d2 hd2
    have hd1' := mem_Icc.mp (hD hd1)
    have hg : 0 < Nat.gcd d1 d2 := Nat.gcd_pos_of_pos_left d2 hd1'.1
    have hdiv : (Nat.gcd d1 d2).divisors = (Icc 1 R).filter (fun q => q ∣ d1 ∧ q ∣ d2) := by
      ext q
      simp only [Nat.mem_divisors, mem_filter, mem_Icc, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨hq1, hq2⟩, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hq1 hd1'.1, (Nat.le_of_dvd hd1'.1 hq1).trans hd1'.2⟩,
          hq1, hq2⟩
      · rintro ⟨_, hq1, hq2⟩
        exact ⟨⟨hq1, hq2⟩, hg.ne'⟩
    unfold gterm
    rw [← sum_ram_divisors a _ hg, hdiv, sum_filter, sum_div, mul_sum]
    refine sum_congr rfl fun q _ => ?_
    by_cases hq1 : q ∣ d1
    · by_cases hq2 : q ∣ d2
      · rw [if_pos ⟨hq1, hq2⟩, if_pos hq1, if_pos hq2]; ring
      · rw [if_neg (fun h : q ∣ d1 ∧ q ∣ d2 => hq2 h.2), if_neg hq2]; ring
    · rw [if_neg (fun h : q ∣ d1 ∧ q ∣ d2 => hq1 h.1), if_neg hq1]; ring
  refine (sum_congr rfl fun d1 hd1 => sum_congr rfl fun d2 hd2 => h1 d1 hd1 d2 hd2).trans ?_
  rw [sum_congr rfl fun d1 _ => sum_comm, sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_filter, pow_two, sum_mul_sum, sum_mul]
  refine sum_congr rfl fun d1 _ => ?_
  rw [sum_mul]
lemma k1_three (R q : ℕ) (hq : q ∈ Icc 1 R) :
    ∑ d ∈ (D3 R).filter (fun d => q ∣ d), modelWeight R d / (d : ℝ) =
      if 3 ∣ q then 0 else ((moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) *
        (1 + if 3 * q ≤ R then 1 / 2 else 0) := by
  by_cases h3 : 3 ∣ q
  · rw [if_pos h3]
    refine sum_eq_zero fun d hd => ?_
    simp only [D3, mem_filter] at hd
    exact absurd (h3.trans hd.2) hd.1.2
  rw [if_neg h3]
  have hset : (D3 R).filter (fun d => q ∣ d) =
      ((Icc 1 R).filter (fun d => q ∣ d)).filter (fun d => ¬ 3 ∣ d) := by
    ext d; simp only [D3, mem_filter]; tauto
  have hset3 : ((Icc 1 R).filter (fun d => q ∣ d)).filter (fun d => 3 ∣ d) =
      (Icc 1 R).filter (fun d => 3 * q ∣ d) := by
    ext d
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hd, hqd⟩, h3d⟩
      exact ⟨hd, (not_three_coprime h3).symm.mul_dvd_of_dvd_of_dvd h3d hqd⟩
    · rintro ⟨hd, h⟩
      exact ⟨⟨hd, (dvd_mul_left q 3).trans h⟩, (dvd_mul_right 3 q).trans h⟩
  have hsplit := sum_filter_add_sum_filter_not ((Icc 1 R).filter (fun d => q ∣ d))
    (fun d => 3 ∣ d) (fun d => modelWeight R d / (d : ℝ))
  rw [hset3, weight_key R q hq] at hsplit
  rw [hset]
  have hq0 : 0 < q := (mem_Icc.mp hq).1
  have hφ : (Nat.totient q : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq0).ne'
  by_cases h3R : 3 * q ≤ R
  · rw [weight_key R (3 * q) (mem_Icc.mpr ⟨by omega, h3R⟩), moebius_three_mul h3,
      totient_three_mul h3] at hsplit
    rw [if_pos h3R]
    field_simp at hsplit ⊢
    linarith
  · have hE : (Icc 1 R).filter (fun d => 3 * q ∣ d) = ∅ := by
      refine filter_eq_empty_iff.mpr fun d hd hdv => h3R ?_
      exact (Nat.le_of_dvd (mem_Icc.mp hd).1 hdv).trans (mem_Icc.mp hd).2
    rw [hE, sum_empty, zero_add] at hsplit
    rw [if_neg h3R, hsplit]
    ring
theorem S3_eq (R a : ℕ) : S3 R a = T3 R a + 5 / 4 * T3 (R / 3) a := by
  unfold S3
  rw [quad_eq R a (D3 R) (filter_subset _ _)]
  rw [sum_congr rfl fun q hq => by rw [k1_three R q hq]]
  have hsub : (Icc 1 (R / 3)).filter (fun q => ¬ 3 ∣ q) =
      (Icc 1 R).filter (fun q => ¬ 3 ∣ q ∧ 3 * q ≤ R) := by
    ext q; simp only [mem_filter, mem_Icc]; omega
  rw [T3, T3, hsub, sum_filter, sum_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  by_cases h3 : 3 ∣ q
  · simp [h3]
  · by_cases hR : 3 * q ≤ R
    · simp only [h3, hR, if_true, if_false, not_false_eq_true, and_self]
      ring
    · simp only [h3, hR, if_true, if_false, not_false_eq_true, and_false]
      ring
def invPhi : ArithmeticFunction ℝ := ⟨fun n => ((Nat.totient n : ℝ))⁻¹, by simp⟩
lemma invPhi_mult : invPhi.IsMultiplicative := by
  refine ⟨by simp [invPhi], fun {m n} hmn => ?_⟩
  simp only [invPhi, coe_mk, Nat.totient_mul hmn]
  push_cast
  rw [mul_inv]
def copRatio (n : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d.Coprime n then (d : ℝ) / (Nat.totient d : ℝ) else 0, by simp⟩
lemma copRatio_mult (n : ℕ) : (copRatio n).IsMultiplicative := by
  refine ⟨by simp [copRatio], fun {m k} hmk => ?_⟩
  simp only [copRatio, coe_mk]
  rw [Nat.totient_mul hmk]
  by_cases hm : m.Coprime n <;> by_cases hk : k.Coprime n
  · rw [if_pos (Nat.Coprime.mul_left hm hk), if_pos hm, if_pos hk]; push_cast; rw [mul_div_mul_comm]
  · rw [if_neg (fun h => hk (Nat.coprime_mul_iff_left.mp h).2), if_neg hk, mul_zero]
  · rw [if_neg (fun h => hm (Nat.coprime_mul_iff_left.mp h).1), if_neg hm, zero_mul]
  · rw [if_neg (fun h => hm (Nat.coprime_mul_iff_left.mp h).1), if_neg hm, zero_mul]
def ramTerm (n : ℕ) : ArithmeticFunction ℝ :=
  ((((moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ).pmul
    (((moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) * dvdId n)).pmul invPhi)
lemma ramTerm_apply (n q : ℕ) :
    ramTerm n q = ((moebius q : ℤ) : ℝ) * ram q n / (Nat.totient q : ℝ) := by
  change ((moebius q : ℤ) : ℝ) * ((((moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) *
    dvdId n) q) * ((Nat.totient q : ℝ))⁻¹ = _
  rw [← ram_eq, div_eq_mul_inv]
lemma ramTerm_mult (n : ℕ) : (ramTerm n).IsMultiplicative :=
  (isMultiplicative_moebius.intCast.pmul (ram_mult n)).pmul invPhi_mult
lemma divisor_ram_sum (n d : ℕ) (hd : d ≠ 0) :
    ∑ q ∈ d.divisors, ((moebius q : ℤ) : ℝ) * ram q n / (Nat.totient q : ℝ) =
      if d.Coprime n then (d : ℝ) / (Nat.totient d : ℝ) else 0 := by
  have key : ramTerm n * ((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) = copRatio n := by
    refine (IsMultiplicative.eq_iff_eq_on_prime_powers _
      ((ramTerm_mult n).mul isMultiplicative_zeta.natCast) _ (copRatio_mult n)).mpr ?_
    intro p i hp
    rcases i with _ | k
    · rw [pow_zero, ((ramTerm_mult n).mul isMultiplicative_zeta.natCast).map_one,
        (copRatio_mult n).map_one]
    rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp, sum_range_succ', sum_range_succ',
      sum_eq_zero (fun j _ => by
        rw [ramTerm_apply, show j + 1 + 1 = j + 2 by ring, moebius_apply_prime_pow hp (by omega),
          if_neg (by omega)]
        simp)]
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hpm : (p : ℝ) - 1 ≠ 0 := by linarith
    simp only [zero_add, pow_one, pow_zero, ramTerm_apply, ram_one, ram_prime hp,
      moebius_apply_prime hp, Nat.totient_prime hp, Nat.totient_one, copRatio, coe_mk,
      Nat.coprime_pow_left_iff (Nat.succ_pos k), Nat.Prime.coprime_iff_not_dvd hp,
      Nat.totient_prime_pow_succ hp, moebius_apply_one]
    have hcs : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp.one_le, Nat.cast_one]
    push_cast
    simp only [hcs]
    by_cases hpn : p ∣ n
    · simp only [hpn, if_true, not_true_eq_false, if_false]
      field_simp
      ring
    · simp only [hpn, if_false, not_false_eq_true, if_true]
      have hpk : (p : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by linarith)
      field_simp
      ring
  have h := congrArg (fun F : ArithmeticFunction ℝ => F d) key
  simp only [coe_mul_zeta_apply, ramTerm_apply] at h
  rw [h]
  rfl
theorem sing_coprime (R n : ℕ) :
    sing R n = ∑ d ∈ Icc 1 R,
      if d.Coprime n then modelWeight R d / (Nat.totient d : ℝ) else 0 := by
  rw [sing_eq]
  have h1 : ∀ q ∈ Icc 1 R,
      (((moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)) ^ 2 * ram q n =
        ∑ d ∈ Icc 1 R, if q ∣ d then modelWeight R d / (d : ℝ) *
          (((moebius q : ℤ) : ℝ) * ram q n / (Nat.totient q : ℝ)) else 0 := by
    intro q hq
    rw [← sum_filter, ← sum_mul, weight_key R q hq]
    ring
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun d hd => ?_
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  rw [← sum_filter]
  have hset : (Icc 1 R).filter (fun q => q ∣ d) = d.divisors := by
    ext q
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, h⟩; exact ⟨h, hd0.ne'⟩
    · rintro ⟨h, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h hd0, (Nat.le_of_dvd hd0 h).trans (mem_Icc.mp hd).2⟩, h⟩
  rw [hset, ← mul_sum, divisor_ram_sum n d hd0.ne']
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
  by_cases hc : d.Coprime n
  · rw [if_pos hc, if_pos hc]; field_simp
  · rw [if_neg hc, if_neg hc, mul_zero]
end Linnik4Pairs
end
end Goldbach
end

section
namespace Goldbach
open Finset Linnik Linnik4 ModelCount
open scoped Classical
noncomputable section
namespace Linnik4Pairs
def cls3 (M x : ℕ) : Finset ℕ := (Icc 1 M).filter (fun k => k % 3 = x)
def g3 (d1 d2 c : ℕ) : ℝ := if 3 ∣ d1 ∨ 3 ∣ d2 then 0 else gterm d1 d2 c / 3
lemma dvd_add_iff_modEq {d k c : ℕ} (hd : 0 < d) : d ∣ k + c ↔ k ≡ d * c - c [MOD d] := by
  have hle : c ≤ d * c := Nat.le_mul_of_pos_left c hd
  have hz : d * c ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right d c)
  constructor
  · intro h
    have e1 : k + c ≡ (d * c - c) + c [MOD d] := by
      rw [Nat.sub_add_cancel hle]
      exact (Nat.modEq_zero_iff_dvd.mpr h).trans hz.symm
    exact Nat.ModEq.add_right_cancel' c e1
  · intro h
    have e1 : k + c ≡ (d * c - c) + c [MOD d] := Nat.ModEq.add_right c h
    rw [Nat.sub_add_cancel hle] at e1
    exact Nat.modEq_zero_iff_dvd.mp (e1.trans hz)
lemma crt3 {d : ℕ} (hd : ¬ 3 ∣ d) (a b : ℕ) : ∃ r : ℕ, r ≡ a [MOD 3] ∧ r ≡ b [MOD d] ∧
    ∀ k, (k ≡ r [MOD 3 * d] ↔ k ≡ a [MOD 3] ∧ k ≡ b [MOD d]) := by
  have hc : Nat.Coprime 3 d := (not_three_coprime hd).symm
  obtain ⟨r, hr3, hrd⟩ := Nat.chineseRemainder hc a b
  refine ⟨r, hr3, hrd, fun k => ?_⟩
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hc]
  exact ⟨fun h => ⟨h.1.trans hr3, h.2.trans hrd⟩,
    fun h => ⟨h.1.trans hr3.symm, h.2.trans hrd.symm⟩⟩
lemma mod3_iff {k x : ℕ} (hx : x < 3) : k ≡ x [MOD 3] ↔ k % 3 = x := by
  unfold Nat.ModEq; rw [Nat.mod_eq_of_lt hx]
lemma coprime_three_of {x : ℕ} (hx : x % 3 ≠ 0) : x.Coprime 3 := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
  omega
lemma coprime_sub_mul {d c : ℕ} (hd : 0 < d) : (d * c - c).Coprime d ↔ c.Coprime d := by
  rw [show d * c - c = (d - 1) * c by rw [Nat.sub_one_mul], Nat.coprime_mul_iff_left]
  have h1 : (d - 1).Coprime d := by
    have := (Nat.coprime_add_self_right (m := d - 1) (n := 1)).mpr (Nat.coprime_one_right _)
    rwa [show 1 + (d - 1) = d by omega] at this
  exact ⟨fun h => h.2, fun h => ⟨h1, h⟩⟩
lemma coprime_of_modEq {r a m : ℕ} (h : r ≡ a [MOD m]) : r.Coprime m ↔ a.Coprime m := by
  unfold Nat.Coprime; rw [h.gcd_eq]
theorem class_count (M c x d1 d2 : ℕ) (hx3 : x < 3) (hx : x % 3 ≠ 0) (hxc : (x + c) % 3 ≠ 0)
    (h1 : 0 < d1) (h2 : 0 < d2) :
    |(((cls3 M x).filter (fun k => d1 ∣ k ∧ d2 ∣ k + c)).card : ℝ) - (M : ℝ) * g3 d1 d2 c| ≤ 1 := by
  unfold g3
  by_cases h3 : 3 ∣ d1 ∨ 3 ∣ d2
  · rw [if_pos h3, mul_zero, sub_zero]
    have hE : (cls3 M x).filter (fun k => d1 ∣ k ∧ d2 ∣ k + c) = ∅ := by
      refine filter_eq_empty_iff.mpr fun k hk hdk => ?_
      have hk3 := (mem_filter.mp hk).2
      rcases h3 with h | h
      · have := h.trans hdk.1; omega
      · have := h.trans hdk.2; omega
    rw [hE]; simp
  rw [if_neg h3]
  push Not at h3
  obtain ⟨r, hr3, hrd, hk⟩ := crt3 h3.2 x (d2 * c - c)
  have hset : (cls3 M x).filter (fun k => d1 ∣ k ∧ d2 ∣ k + c) =
      {k ∈ Ioc 0 M | k ≡ 0 [MOD d1] ∧ k ≡ r [MOD 3 * d2]} := by
    ext k
    simp only [cls3, mem_filter, mem_Icc, mem_Ioc, Nat.modEq_zero_iff_dvd, hk, mod3_iff hx3,
      dvd_add_iff_modEq h2]
    constructor
    · rintro ⟨⟨⟨hk1, hkM⟩, hkx⟩, hd1, hd2⟩; exact ⟨⟨by omega, hkM⟩, hd1, hkx, hd2⟩
    · rintro ⟨⟨hk0, hkM⟩, hd1, hkx, hd2⟩; exact ⟨⟨⟨by omega, hkM⟩, hkx⟩, hd1, hd2⟩
  rw [hset]
  have hb := card_pair_bound 0 M d1 (3 * d2) r h1 (by omega) (Nat.zero_le _)
  have hg : Nat.gcd d1 (3 * d2) = Nat.gcd d1 d2 :=
    Nat.Coprime.gcd_mul_left_cancel_right d2 (not_three_coprime h3.1).symm
  have hdiv : Nat.gcd d1 d2 ∣ r ↔ Nat.gcd d1 d2 ∣ c := by
    rw [(hrd.of_dvd (dvd_refl _)).dvd_iff (Nat.gcd_dvd_right d1 d2)]
    exact Nat.dvd_sub_iff_right (Nat.le_mul_of_pos_left c h2)
      (Dvd.dvd.mul_right (Nat.gcd_dvd_right d1 d2) c)
  have hgt : gterm d1 (3 * d2) r = gterm d1 d2 c / 3 := by
    unfold gterm
    rw [hg]
    by_cases hgc : Nat.gcd d1 d2 ∣ c
    · rw [if_pos (hdiv.mpr hgc), if_pos hgc]; push_cast; field_simp
    · rw [if_neg (fun h => hgc (hdiv.mp h)), if_neg hgc]; simp
  rw [hgt, Nat.cast_zero, sub_zero] at hb
  exact hb
lemma sum_g3 (R c : ℕ) :
    ∑ d1 ∈ Icc 1 R, ∑ d2 ∈ Icc 1 R, modelWeight R d1 * modelWeight R d2 * g3 d1 d2 c =
      S3 R c / 3 := by
  unfold S3 D3
  rw [sum_filter, sum_div]
  refine sum_congr rfl fun d1 _ => ?_
  rw [sum_filter]
  by_cases h1 : 3 ∣ d1
  · rw [if_neg (not_not.mpr h1), zero_div]
    exact sum_eq_zero fun d2 _ => by unfold g3; rw [if_pos (Or.inl h1)]; ring
  · rw [if_pos h1, sum_div]
    refine sum_congr rfl fun d2 _ => ?_
    unfold g3
    by_cases h2 : 3 ∣ d2
    · rw [if_pos (Or.inr h2), if_neg (not_not.mpr h2)]; ring
    · rw [if_neg (by tauto), if_pos h2]; ring
theorem model_model_class (R M c x : ℕ) (hx3 : x < 3) (hx : x % 3 ≠ 0)
    (hxc : (x + c) % 3 ≠ 0) :
    |∑ k ∈ cls3 M x, modelR R k * modelR R (k + c) - (M : ℝ) * (S3 R c / 3)| ≤
      weightTotal R ^ 2 := by
  have hexp : ∑ k ∈ cls3 M x, modelR R k * modelR R (k + c) =
      ∑ d1 ∈ Icc 1 R, ∑ d2 ∈ Icc 1 R, modelWeight R d1 * modelWeight R d2 *
        ((((cls3 M x).filter (fun k => d1 ∣ k ∧ d2 ∣ k + c)).card : ℕ) : ℝ) := by
    simp only [modelR]
    exact pair_expand _ (Icc 1 R) (fun k => k) (fun k => k + c) (modelWeight R)
  rw [hexp, ← sum_g3]
  have h := quad_error (Icc 1 R) (modelWeight R)
    (fun d1 d2 => ((((cls3 M x).filter (fun k => d1 ∣ k ∧ d2 ∣ k + c)).card : ℕ) : ℝ))
    (fun d1 d2 => g3 d1 d2 c) (M : ℝ) 1 (fun d1 hd1 d2 hd2 =>
      class_count M c x d1 d2 hx3 hx hxc (mem_Icc.mp hd1).1 (mem_Icc.mp hd2).1)
  rw [one_mul] at h
  exact h
lemma weighted_sum_error (R : ℕ) (E δ : ℕ → ℝ) (A B : ℝ)
    (hE : ∀ d ∈ Icc 1 R, |E d - A * δ d| ≤ B) :
    |∑ d ∈ Icc 1 R, modelWeight R d * E d - A * ∑ d ∈ Icc 1 R, modelWeight R d * δ d| ≤
      weightTotal R * B := by
  rw [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  unfold weightTotal
  rw [sum_mul]
  refine sum_le_sum fun d hd => ?_
  rw [show modelWeight R d * E d - A * (modelWeight R d * δ d) =
    modelWeight R d * (E d - A * δ d) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left (hE d hd) (abs_nonneg _)
def delta3 (c d : ℕ) : ℝ := if d.Coprime (3 * c) then 1 / (2 * (Nat.totient d : ℝ)) else 0
lemma sum_delta3 (R c : ℕ) :
    ∑ d ∈ Icc 1 R, modelWeight R d * delta3 c d = sing R (3 * c) / 2 := by
  rw [sing_coprime, sum_div]
  refine sum_congr rfl fun d _ => ?_
  unfold delta3
  split_ifs <;> ring
lemma dens_crt {d r a b c : ℕ} (hd : 0 < d) (h3 : ¬ 3 ∣ d) (ha : a % 3 ≠ 0)
    (hr3 : r ≡ a [MOD 3]) (hrd : r ≡ b [MOD d]) (hb : b.Coprime d ↔ c.Coprime d) :
    dens (3 * d) r = ((delta3 c d : ℝ) : ℂ) := by
  unfold dens delta3
  have hcop : r.Coprime (3 * d) ↔ d.Coprime (3 * c) := by
    rw [Nat.coprime_mul_iff_right, coprime_of_modEq hr3, coprime_of_modEq hrd, hb,
      Nat.coprime_comm (m := d), Nat.coprime_mul_iff_right]
    have := coprime_three_of ha
    have h3d : d.Coprime 3 := not_three_coprime h3
    tauto
  by_cases hc : d.Coprime (3 * c)
  · rw [if_pos (hcop.mpr hc), if_pos hc, Nat.totient_mul (not_three_coprime h3).symm,
      Nat.totient_prime Nat.prime_three]
    push_cast; ring
  · rw [if_neg (fun h => hc (hcop.mp h)), if_neg hc]; simp
lemma re_classSum (lo hi t r : ℕ) :
    (classSum vM lo hi t r).re = ∑ n ∈ (Ioc lo hi).filter (fun n => n ≡ r [MOD t]), ArithmeticFunction.vonMangoldt n := by
  unfold classSum
  rw [Complex.re_sum]
  rfl
lemma abs_re_sub_le (z : ℂ) (a : ℝ) : |z.re - a| ≤ ‖z - (a : ℂ)‖ := by
  have := Complex.abs_re_le_norm (z - (a : ℂ))
  simpa using this
theorem lam_model_class (H : DirichletLZerosOnLine) : ∃ C : ℝ, 0 < C ∧
    ∀ X R c t : ℕ, 3 ≤ X → 3 * R ≤ X → c ≤ Y X → t < 3 → t % 3 ≠ 0 → (t + c) % 3 ≠ 0 →
      |∑ k ∈ cls3 (Y X - c) t, ArithmeticFunction.vonMangoldt k * modelR R (k + c) - ((Y X : ℝ) - c) *
        (sing R (3 * c) / 2)| ≤ weightTotal R * (C * Real.sqrt (x X) * L X ^ 2) ∧
      |∑ k ∈ cls3 (Y X - c) t, modelR R k * ArithmeticFunction.vonMangoldt (k + c) - ((Y X : ℝ) - c) *
        (sing R (3 * c) / 2)| ≤ weightTotal R * (C * Real.sqrt (x X) * L X ^ 2) := by
  obtain ⟨C, hC, hprime⟩ := ps_prime_class_of H
  refine ⟨C, hC, fun X R c t hX hR hc hx3 hx hxc => ?_⟩
  have hB : 0 ≤ C * Real.sqrt (x X) * L X ^ 2 := by positivity
  have hcast : (((Y X - c) - 0 : ℕ) : ℝ) = (Y X : ℝ) - c := by
    rw [Nat.sub_zero, Nat.cast_sub hc]
  have hcast' : ((Y X - c : ℕ) : ℝ) = (Y X : ℝ) - c := by rw [Nat.cast_sub hc]
  constructor
  ·
    have hexp : ∑ k ∈ cls3 (Y X - c) t, ArithmeticFunction.vonMangoldt k * modelR R (k + c) =
        ∑ d ∈ Icc 1 R, modelWeight R d *
          ∑ k ∈ (cls3 (Y X - c) t).filter (fun k => d ∣ k + c), ArithmeticFunction.vonMangoldt k := by
      simp only [modelR, sum_filter, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun d _ => sum_congr rfl fun k _ => by split_ifs <;> ring
    rw [hexp, ← sum_delta3]
    refine weighted_sum_error R _ _ _ _ fun d hd => ?_
    have hd0 : 0 < d := (mem_Icc.mp hd).1
    have hdR : d ≤ R := (mem_Icc.mp hd).2
    by_cases h3 : 3 ∣ d
    · have hE : (cls3 (Y X - c) t).filter (fun k => d ∣ k + c) = ∅ := by
        refine filter_eq_empty_iff.mpr fun k hk hdk => ?_
        have := (mem_filter.mp hk).2
        have := h3.trans hdk
        omega
      have hδ : delta3 c d = 0 := by
        unfold delta3
        rw [if_neg]
        intro hcop
        have := Nat.Coprime.coprime_dvd_left h3 hcop
        exact absurd (Nat.Coprime.coprime_dvd_right (dvd_mul_right 3 c) this) (by norm_num)
      rw [hE, hδ, sum_empty]; simpa using hB
    obtain ⟨r, hr3, hrd, hk⟩ := crt3 h3 t (d * c - c)
    have hset : (cls3 (Y X - c) t).filter (fun k => d ∣ k + c) =
        (Ioc 0 (Y X - c)).filter (fun k => k ≡ r [MOD 3 * d]) := by
      ext k
      simp only [cls3, mem_filter, mem_Icc, mem_Ioc, hk, mod3_iff hx3, dvd_add_iff_modEq hd0]
      constructor
      · rintro ⟨⟨⟨hk1, hkM⟩, hkx⟩, hdk⟩; exact ⟨⟨by omega, hkM⟩, hkx, hdk⟩
      · rintro ⟨⟨hk0, hkM⟩, hkx, hdk⟩; exact ⟨⟨⟨by omega, hkM⟩, hkx⟩, hdk⟩
    rw [hset, ← re_classSum]
    have hp := hprime X (3 * d) r 0 (Y X - c) hX (by omega) (by omega) (Nat.zero_le _)
      (Nat.sub_le _ _)
    rw [dens_crt hd0 h3 hx hr3 hrd (coprime_sub_mul hd0)] at hp
    have hcc : ((Y X - c - 0 : ℕ) : ℂ) * ((delta3 c d : ℝ) : ℂ) =
        ((((Y X : ℝ) - c) * delta3 c d : ℝ) : ℂ) := by
      rw [Nat.sub_zero]; push_cast [Nat.cast_sub hc]; ring
    rw [hcc] at hp
    exact (abs_re_sub_le _ _).trans hp
  ·
    have hexp : ∑ k ∈ cls3 (Y X - c) t, modelR R k * ArithmeticFunction.vonMangoldt (k + c) =
        ∑ d ∈ Icc 1 R, modelWeight R d *
          ∑ k ∈ (cls3 (Y X - c) t).filter (fun k => d ∣ k), ArithmeticFunction.vonMangoldt (k + c) := by
      simp only [modelR, sum_filter, mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun d _ => sum_congr rfl fun k _ => by split_ifs <;> ring
    rw [hexp, ← sum_delta3]
    refine weighted_sum_error R _ _ _ _ fun d hd => ?_
    have hd0 : 0 < d := (mem_Icc.mp hd).1
    have hdR : d ≤ R := (mem_Icc.mp hd).2
    by_cases h3 : 3 ∣ d
    · have hE : (cls3 (Y X - c) t).filter (fun k => d ∣ k) = ∅ := by
        refine filter_eq_empty_iff.mpr fun k hk hdk => ?_
        have := (mem_filter.mp hk).2
        have := h3.trans hdk
        omega
      have hδ : delta3 c d = 0 := by
        unfold delta3
        rw [if_neg]
        intro hcop
        have := Nat.Coprime.coprime_dvd_left h3 hcop
        exact absurd (Nat.Coprime.coprime_dvd_right (dvd_mul_right 3 c) this) (by norm_num)
      rw [hE, hδ, sum_empty]; simpa using hB
    obtain ⟨r, hr3, hrd, hk⟩ := crt3 h3 (t + c) c
    have hshift : ∀ k, (k + c ≡ r [MOD 3 * d] ↔ k % 3 = t ∧ d ∣ k) := by
      intro k
      rw [hk, ← mod3_iff hx3, ← Nat.modEq_zero_iff_dvd]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨Nat.ModEq.add_right_cancel' c h1, Nat.ModEq.add_right_cancel' c (by simpa using h2)⟩
      · rintro ⟨h1, h2⟩
        exact ⟨Nat.ModEq.add_right c h1, by simpa using Nat.ModEq.add_right c h2⟩
    have himg : (Ioc c (Y X)).filter (fun m => m ≡ r [MOD 3 * d]) =
        ((cls3 (Y X - c) t).filter (fun k => d ∣ k)).image (fun k => k + c) := by
      ext m
      simp only [mem_filter, mem_Ioc, mem_image, cls3, mem_Icc]
      constructor
      · rintro ⟨⟨hm1, hm2⟩, hmr⟩
        obtain ⟨k, rfl⟩ : ∃ k, m = k + c := ⟨m - c, by omega⟩
        exact ⟨k, ⟨⟨⟨by omega, by omega⟩, ((hshift k).mp hmr).1⟩, ((hshift k).mp hmr).2⟩, rfl⟩
      · rintro ⟨k, ⟨⟨⟨hk1, hk2⟩, hkx⟩, hdk⟩, rfl⟩
        exact ⟨⟨by omega, by omega⟩, (hshift k).mpr ⟨hkx, hdk⟩⟩
    rw [← sum_image (s := (cls3 (Y X - c) t).filter (fun k => d ∣ k)) (g := fun k => k + c)
      (f := ArithmeticFunction.vonMangoldt) (fun a _ b _ hab => Nat.add_right_cancel hab), ← himg, ← re_classSum]
    have hp := hprime X (3 * d) r c (Y X) hX (by omega) (by omega) hc le_rfl
    rw [dens_crt hd0 h3 hxc hr3 hrd Iff.rfl] at hp
    have hcc : ((Y X - c : ℕ) : ℂ) * ((delta3 c d : ℝ) : ℂ) =
        ((((Y X : ℝ) - c) * delta3 c d : ℝ) : ℂ) := by
      push_cast [Nat.cast_sub hc]; ring
    rw [hcc] at hp
    exact (abs_re_sub_le _ _).trans hp
end Linnik4Pairs
end
end Goldbach
end

section
namespace Goldbach
open Finset Linnik Linnik4 LinnikPairs
open scoped Classical
noncomputable section
namespace Linnik4Pairs
lemma not_three_coprime' {q : ℕ} (h : ¬ 3 ∣ q) : q.Coprime 3 :=
  ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h).symm
lemma ord_pos' {d : ℕ} (hd : Odd d) : 0 < ord d := by
  by_cases hd₁ : d = 1
  · simp [ord, hd₁]
  rw [ord, if_neg hd₁]
  let : NeZero d := ⟨by rintro rfl; simp at hd⟩
  let u := ZMod.unitOfCoprime 2 hd.coprime_two_left
  have h := orderOf_pos u
  rwa [← orderOf_units, ZMod.coe_unitOfCoprime, Nat.cast_two] at h
lemma ord_dvd_iff {d : ℕ} (hd : Odd d) (k : ℕ) : ord d ∣ k ↔ d ∣ 2 ^ k - 1 := by
  by_cases hd₁ : d = 1
  · simp [ord, hd₁]
  rw [ord, if_neg hd₁, orderOf_dvd_iff_pow_eq_one, ← Nat.modEq_iff_dvd' Nat.one_le_two_pow,
    Nat.ModEq.comm, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_two, Nat.cast_one]
lemma ord_three : ord 3 = 2 := by
  rw [ord, if_neg (by decide)]
  exact orderOf_eq_prime (by decide) (by decide)
lemma ord_three_mul {d : ℕ} (hd : Odd d) (h3 : ¬ 3 ∣ d) : ord (3 * d) = Nat.lcm 2 (ord d) := by
  have hodd : Odd (3 * d) := Nat.odd_mul.mpr ⟨by decide, hd⟩
  have hc : Nat.Coprime 3 d := (not_three_coprime' h3).symm
  have key (k : ℕ) : ord (3 * d) ∣ k ↔ Nat.lcm 2 (ord d) ∣ k := by
    have h3' := ord_dvd_iff (d := 3) (by decide) k
    rw [ord_three] at h3'
    rw [ord_dvd_iff hodd, Nat.lcm_dvd_iff, h3', ord_dvd_iff hd]
    exact ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
      fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  exact Nat.dvd_antisymm ((key _).2 dvd_rfl) ((key _).1 dvd_rfl)
lemma lcm_two_of_odd {o : ℕ} (h : Odd o) : Nat.lcm 2 o = 2 * o :=
  Nat.Coprime.lcm_eq_mul (Nat.coprime_two_left.mpr h)
lemma lcm_two_of_even {o : ℕ} (h : Even o) : Nat.lcm 2 o = o := by
  rw [Nat.lcm, Nat.gcd_eq_left (even_iff_two_dvd.mp h)]
  omega
lemma eligible_three_mul {d : ℕ} (h3 : ¬ 3 ∣ d) : eligible (3 * d) ↔ eligible d := by
  unfold eligible
  rw [Nat.odd_mul, Nat.squarefree_mul_iff]
  have hc : Nat.Coprime 3 d := (not_three_coprime' h3).symm
  have hs : Squarefree 3 := Nat.prime_three.squarefree
  constructor
  · rintro ⟨⟨_, ho⟩, _, _, hs'⟩; exact ⟨ho, hs'⟩
  · rintro ⟨ho, hs'⟩; exact ⟨⟨by decide, ho⟩, hc, hs, hs'⟩
lemma hWeight_three_mul {d : ℕ} (h3 : ¬ 3 ∣ d) : hWeight (3 * d) = hWeight d := by
  unfold hWeight
  rw [show (eligible (3 * d) ↔ eligible d) from eligible_three_mul h3]
  split_ifs with he
  · have hd0 : d ≠ 0 := by rintro rfl; exact h3 (dvd_zero 3)
    rw [Nat.primeFactors_mul (by norm_num) hd0, Nat.prime_three.primeFactors,
      show ({3} : Finset ℕ) ∪ d.primeFactors = insert 3 d.primeFactors from rfl,
      prod_insert (fun h => h3 (Nat.dvd_of_mem_primeFactors h))]
    norm_num
  · rfl
lemma hWeight_three_mul_of_dvd {d : ℕ} (h3 : 3 ∣ d) : hWeight (3 * d) = 0 := by
  unfold hWeight
  rw [if_neg]
  rintro ⟨-, hs⟩
  rw [Nat.squarefree_mul_iff] at hs
  exact Nat.prime_three.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hs.1 h3)
def oddTerm (d : ℕ) : ℝ :=
  if eligible d ∧ ¬ 3 ∣ d ∧ Odd (ord d) then hWeight d / (2 * (ord d : ℝ)) else 0
lemma sigmaOdd_eq : sigmaOdd = ∑' d, oddTerm d := rfl
lemma oddTerm_nonneg (d : ℕ) : 0 ≤ oddTerm d := by
  unfold oddTerm
  split_ifs
  · exact div_nonneg (Goldbach.Linnik.hWeight_nonneg d) (by positivity)
  · exact le_rfl
lemma oddTerm_le (d : ℕ) : oddTerm d ≤ orderTerm d := by
  unfold oddTerm orderTerm
  split_ifs with h
  · have ho : (0 : ℝ) < ord d := Nat.cast_pos.mpr (ord_pos' h.1.1)
    exact div_le_div_of_nonneg_left (Goldbach.Linnik.hWeight_nonneg d) ho (by linarith)
  · exact Goldbach.Linnik.orderTerm_nonneg d
lemma summable_oddTerm (hs : Summable orderTerm) : Summable oddTerm :=
  Summable.of_nonneg_of_le oddTerm_nonneg oddTerm_le hs
lemma oddTerm_prime {p o : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3)
    (ho : orderOf (2 : ZMod p) = o) (hoo : Odd o) :
    oddTerm p = 1 / ((p : ℝ) - 2) / (2 * o) := by
  have hord : ord p = o := by rw [ord, if_neg hp.one_lt.ne', ho]
  have hel : eligible p := ⟨hp.odd_of_ne_two h2, hp.squarefree⟩
  have hn3 : ¬ 3 ∣ p := fun h => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  rw [oddTerm, if_pos ⟨hel, hn3, hord ▸ hoo⟩, hord, hWeight, if_pos hel, hp.primeFactors,
    prod_singleton]
lemma oddTerm_one : oddTerm 1 = 1 / 2 := by
  have hel : eligible 1 := ⟨odd_one, squarefree_one⟩
  rw [oddTerm, if_pos ⟨hel, by decide, by simp [ord]⟩, hWeight, if_pos hel]
  simp [ord]
theorem sigma_odd_bound (hsum : lk_order_sum) : lk4_sigma_odd := by
  have h7 : oddTerm 7 = 1 / 30 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [oddTerm_prime (o := 3) (by norm_num) (by norm_num) (by norm_num)
      (orderOf_eq_prime (by decide) (by decide)) (by decide)]
    norm_num
  have h23 : oddTerm 23 = 1 / 462 := by
    have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    rw [oddTerm_prime (o := 11) (by norm_num) (by norm_num) (by norm_num)
      (orderOf_eq_prime (by decide) (by decide)) (by decide)]
    norm_num
  have h31 : oddTerm 31 = 1 / 290 := by
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    rw [oddTerm_prime (o := 5) (by norm_num) (by norm_num) (by norm_num)
      (orderOf_eq_prime (by decide) (by decide)) (by decide)]
    norm_num
  have h47 : oddTerm 47 = 1 / 2070 := by
    have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
    rw [oddTerm_prime (o := 23) (by norm_num) (by norm_num) (by norm_num)
      (orderOf_eq_prime (by decide) (by decide)) (by decide)]
    norm_num
  have h127 : oddTerm 127 = 1 / 1750 := by
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    rw [oddTerm_prime (o := 7) (by norm_num) (by norm_num) (by norm_num)
      (orderOf_eq_prime (by decide) (by decide)) (by decide)]
    norm_num
  have hle := (summable_oddTerm hsum.1).sum_le_tsum ({1, 7, 23, 31, 47, 127} : Finset ℕ)
    (fun d _ => oddTerm_nonneg d)
  rw [← sigmaOdd_eq] at hle
  refine le_trans ?_ hle
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton, oddTerm_one, h7, h23, h31,
    h47, h127]
  norm_num
def tauTerm (d : ℕ) : ℝ :=
  if eligible d ∧ ¬ 3 ∣ d then hWeight d / (Nat.lcm 2 (ord d) : ℝ) else 0
lemma tauTerm_nonneg (d : ℕ) : 0 ≤ tauTerm d := by
  unfold tauTerm
  split_ifs
  · exact div_nonneg (Goldbach.Linnik.hWeight_nonneg d) (Nat.cast_nonneg _)
  · exact le_rfl
lemma orderTerm_three_mul (d : ℕ) : orderTerm (3 * d) = tauTerm d := by
  unfold orderTerm tauTerm
  by_cases h3 : 3 ∣ d
  · rw [hWeight_three_mul_of_dvd h3, if_neg (fun h => h.2 h3), zero_div]
  by_cases he : eligible d
  · rw [if_pos ⟨he, h3⟩, hWeight_three_mul h3, ord_three_mul he.1 h3]
  · rw [if_neg (fun h => he h.1), hWeight, if_neg (by rwa [eligible_three_mul h3]), zero_div]
lemma orderTerm_not_three {d : ℕ} (h3 : ¬ 3 ∣ d) : orderTerm d = tauTerm d + oddTerm d := by
  unfold orderTerm tauTerm oddTerm
  by_cases he : eligible d
  · have ho := ord_pos' he.1
    have hoR : (0 : ℝ) < ord d := Nat.cast_pos.mpr ho
    rcases Nat.even_or_odd (ord d) with hev | hodd
    · rw [if_pos ⟨he, h3⟩, if_neg (fun h => (Nat.not_odd_iff_even.mpr hev) h.2.2),
        lcm_two_of_even hev, add_zero]
    · rw [if_pos ⟨he, h3⟩, if_pos ⟨he, h3, hodd⟩, lcm_two_of_odd hodd]
      push_cast
      field_simp
      ring
  · simp [hWeight, he]
lemma summable_tauTerm (hs : Summable orderTerm) : Summable tauTerm := by
  have h := hs.comp_injective (mul_right_injective₀ (show (3 : ℕ) ≠ 0 by norm_num))
  exact h.congr fun d => orderTerm_three_mul d
theorem sigma_split (hs : Summable orderTerm) : sigma = 2 * (∑' d, tauTerm d) + sigmaOdd := by
  let A : ℕ → ℝ := fun d => if 3 ∣ d then orderTerm d else 0
  let B : ℕ → ℝ := fun d => if 3 ∣ d then 0 else orderTerm d
  have hAB : ∀ d, orderTerm d = A d + B d := fun d => by
    simp only [A, B]; split_ifs <;> simp
  have hA : Summable A := Summable.of_nonneg_of_le (fun d => by
      simp only [A]; split_ifs <;> simp [Goldbach.Linnik.orderTerm_nonneg])
    (fun d => by simp only [A]; split_ifs <;> simp [Goldbach.Linnik.orderTerm_nonneg]) hs
  have hB : Summable B := Summable.of_nonneg_of_le (fun d => by
      simp only [B]; split_ifs <;> simp [Goldbach.Linnik.orderTerm_nonneg])
    (fun d => by simp only [B]; split_ifs <;> simp [Goldbach.Linnik.orderTerm_nonneg]) hs
  have hAtau : ∑' d, A d = ∑' d, tauTerm d := by
    have hinj : Function.Injective (fun d : ℕ => 3 * d) :=
      mul_right_injective₀ (show (3 : ℕ) ≠ 0 by norm_num)
    rw [← hinj.tsum_eq (f := A)]
    · exact tsum_congr fun d => by
        simp only [A, if_pos (dvd_mul_right 3 d), orderTerm_three_mul]
    · intro d hd
      simp only [Function.mem_support, A] at hd
      split_ifs at hd with h
      · obtain ⟨k, rfl⟩ := h; exact ⟨k, rfl⟩
      · exact absurd rfl hd
  have hBsplit : ∀ d, B d = tauTerm d + oddTerm d := fun d => by
    simp only [B]
    split_ifs with h
    · unfold tauTerm oddTerm
      rw [if_neg (fun h' => h'.2 h), if_neg (fun h' => h'.2.1 h), add_zero]
    · exact orderTerm_not_three h
  have hBt : ∑' d, B d = ∑' d, tauTerm d + sigmaOdd := by
    rw [tsum_congr hBsplit, (summable_tauTerm hs).tsum_add (summable_oddTerm hs), sigmaOdd_eq]
  unfold sigma
  rw [tsum_congr hAB, hA.tsum_add hB, hAtau, hBt]
  ring
lemma localMass3_nonneg (n : ℕ) : 0 ≤ localMass3 n :=
  sum_nonneg fun _ _ => Goldbach.Linnik.hWeight_nonneg _
lemma localMass_three_mul {h : ℕ} (hh : h ≠ 0) : localMass (3 * h) = 2 * localMass3 h := by
  unfold localMass localMass3
  rw [← sum_filter_add_sum_filter_not (3 * h).divisors (fun d => 3 ∣ d)]
  have h1 : (3 * h).divisors.filter (fun d => ¬ 3 ∣ d) = h.divisors.filter (fun d => ¬ 3 ∣ d) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd, _⟩, h3⟩
      exact ⟨⟨(not_three_coprime' h3).dvd_mul_left.mp hd, hh⟩, h3⟩
    · rintro ⟨⟨hd, _⟩, h3⟩
      exact ⟨⟨hd.mul_left 3, by omega⟩, h3⟩
  have h2 : (3 * h).divisors.filter (fun d => 3 ∣ d) = h.divisors.image (fun d => 3 * d) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_image]
    constructor
    · rintro ⟨⟨hd, _⟩, k, rfl⟩
      exact ⟨k, ⟨Nat.dvd_of_mul_dvd_mul_left (by norm_num) hd, hh⟩, rfl⟩
    · rintro ⟨k, ⟨hk, _⟩, rfl⟩
      exact ⟨⟨Nat.mul_dvd_mul_left 3 hk, by omega⟩, dvd_mul_right 3 k⟩
  rw [h1, h2, sum_image (fun x _ y _ hxy => by omega),
    ← sum_filter_add_sum_filter_not h.divisors (fun d => 3 ∣ d)]
  rw [sum_eq_zero (fun d hd => hWeight_three_mul_of_dvd (mem_filter.mp hd).2), zero_add,
    sum_congr rfl (fun d hd => hWeight_three_mul (mem_filter.mp hd).2)]
  ring
lemma shiftFactor_three_mul {h : ℕ} (hh : h ≠ 0) : shiftFactor (3 * h) = 2 * shiftFactor3 h := by
  unfold shiftFactor shiftFactor3
  rw [Nat.primeFactors_mul (by norm_num) hh, Nat.prime_three.primeFactors,
    show ({3} : Finset ℕ) ∪ h.primeFactors = insert 3 h.primeFactors from rfl,
    filter_insert, if_pos (by norm_num)]
  have hset : insert 3 (h.primeFactors.filter (fun p => 2 < p)) =
      insert 3 (h.primeFactors.filter (fun p => 3 < p)) := by
    ext p
    simp only [mem_insert, mem_filter]
    constructor
    · rintro (rfl | ⟨hp, h2⟩)
      · exact Or.inl rfl
      · by_cases hp3 : p = 3
        · exact Or.inl hp3
        · exact Or.inr ⟨hp, by omega⟩
    · rintro (rfl | ⟨hp, h3⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hp, by omega⟩
  rw [hset, prod_insert (by simp)]
  norm_num
lemma shiftFactor3_eq (harith : lk_arithmetic) {h : ℕ} (hh : 0 < h) (he : Even h) :
    shiftFactor3 h = localMass3 h := by
  have h3 : 0 < 3 * h := by omega
  have he3 : Even (3 * h) := he.mul_left 3
  have := harith.1 (3 * h) h3 he3
  rw [localMass_three_mul hh.ne', shiftFactor_three_mul hh.ne'] at this
  linarith
lemma dvd_dist_two_pow' {d : ℕ} (hd : Odd d) (ν μ : ℕ) :
    d ∣ Nat.dist (2^ν) (2^μ) ↔ ord d ∣ Nat.dist ν μ := by
  wlog h : μ ≤ ν
  · rw [Nat.dist_comm (2^ν) (2^μ), Nat.dist_comm ν μ]
    exact this hd μ ν (by omega)
  have hle : (2 : ℕ)^μ ≤ 2^ν := Nat.pow_le_pow_right (by decide) h
  rw [Nat.dist_eq_sub_of_le_right h, Nat.dist_eq_sub_of_le_right hle, ord_dvd_iff hd]
  have hpow : (2 : ℕ)^ν - 2^μ = 2^μ * (2^(ν - μ) - 1) := by
    rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' h]
  rw [hpow]
  exact (Nat.Coprime.pow_right μ (Nat.coprime_two_right.mpr hd)).dvd_mul_left
lemma odd_dist_iff (ν μ : ℕ) : Odd (Nat.dist ν μ) ↔ ν % 2 ≠ μ % 2 := by
  rw [Nat.odd_iff]
  unfold Nat.dist
  omega
private lemma order_row_card' (l ν o : ℕ) (hν : ν ∈ Icc 1 l) (ho : 0 < o) :
    (((Icc 1 l).erase ν).filter (fun μ => o ∣ Nat.dist ν μ)).card ≤ (l - 1) / o := by
  let A := ((Icc 1 l).erase ν).filter (fun μ => o ∣ Nat.dist ν μ)
  change A.card ≤ _
  rw [← card_filter_add_card_filter_not (s := A) (fun μ => μ < ν)]
  have hν' := mem_Icc.mp hν
  have h₁ : (A.filter (fun μ => μ < ν)).card ≤ (ν - 1) / o := by
    rw [← Nat.card_multiples']
    refine card_le_card_of_injOn (fun μ => ν - μ) ?_ ?_
    · intro m hm
      obtain ⟨hmA, hlt⟩ := mem_filter.mp hm
      have hm₁ := (mem_Icc.mp (mem_of_mem_erase (mem_filter.mp hmA).1)).1
      have hdvd := (mem_filter.mp hmA).2
      rw [Nat.dist_eq_sub_of_le_right hlt.le] at hdvd
      change ν - m ∈ (range (ν - 1).succ).filter (fun k => k ≠ 0 ∧ o ∣ k)
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.sub_ne_zero_of_lt hlt, hdvd⟩
    · intro m hm k hk he
      have hmlt := (mem_filter.mp hm).2
      have hklt := (mem_filter.mp hk).2
      change ν - m = ν - k at he
      omega
  have h₂ : (A.filter (fun μ => ¬μ < ν)).card ≤ (l - ν) / o := by
    rw [← Nat.card_multiples']
    refine card_le_card_of_injOn (fun μ => μ - ν) ?_ ?_
    · intro m hm
      obtain ⟨hmA, hle⟩ := mem_filter.mp hm
      have hle' : ν ≤ m := by omega
      obtain ⟨hmS, hdvd⟩ := mem_filter.mp hmA
      obtain ⟨hne, hmI⟩ := mem_erase.mp hmS
      have hm₂ := (mem_Icc.mp hmI).2
      rw [Nat.dist_eq_sub_of_le hle'] at hdvd
      change m - ν ∈ (range (l - ν).succ).filter (fun k => k ≠ 0 ∧ o ∣ k)
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),
        Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hle' hne.symm), hdvd⟩
    · intro m hm k hk he
      have hm' := (mem_filter.mp hm).2
      have hk' := (mem_filter.mp hk).2
      change m - ν = k - ν at he
      omega
  refine (add_le_add h₁ h₂).trans ?_
  apply (Nat.le_div_iff_mul_le ho).2
  rw [add_mul]
  have h₃ := Nat.div_mul_le_self (ν - 1) o
  have h₄ := Nat.div_mul_le_self (l - ν) o
  omega
private lemma same_row_bound (l ν d : ℕ) (hν : ν ∈ Icc 1 l) :
    (∑ μ ∈ (Icc 1 l).erase ν,
      if ν % 2 = μ % 2 ∧ d ∣ Nat.dist (2^ν) (2^μ) ∧ ¬ 3 ∣ d then hWeight d else 0)
      ≤ (l : ℝ) * tauTerm d := by
  by_cases hd : eligible d ∧ ¬ 3 ∣ d
  · have hpos : 0 < Nat.lcm 2 (ord d) := Nat.lcm_pos (by norm_num) (ord_pos' hd.1.1)
    have hiff : ∀ μ, (ν % 2 = μ % 2 ∧ d ∣ Nat.dist (2^ν) (2^μ) ∧ ¬ 3 ∣ d) ↔
        Nat.lcm 2 (ord d) ∣ Nat.dist ν μ := by
      intro μ
      rw [dvd_dist_two_pow' hd.1.1, Nat.lcm_dvd_iff, ← even_iff_two_dvd, ← Nat.not_odd_iff_even,
        odd_dist_iff]
      tauto
    simp only [hiff, ← sum_filter, sum_const, nsmul_eq_mul]
    have hcard := order_row_card' l ν (Nat.lcm 2 (ord d)) hν hpos
    have hcast : ((((Icc 1 l).erase ν).filter
        (fun μ => Nat.lcm 2 (ord d) ∣ Nat.dist ν μ)).card : ℝ) ≤
        (l : ℝ) / (Nat.lcm 2 (ord d) : ℝ) := by
      apply (le_div_iff₀ (Nat.cast_pos.mpr hpos)).2
      exact_mod_cast ((Nat.le_div_iff_mul_le hpos).mp hcard).trans (Nat.sub_le l 1)
    calc
      _ ≤ ((l : ℝ) / Nat.lcm 2 (ord d)) * hWeight d :=
        mul_le_mul_of_nonneg_right hcast (Goldbach.Linnik.hWeight_nonneg d)
      _ = _ := by unfold tauTerm; rw [if_pos hd]; ring
  · have h0 : ∀ μ, (if ν % 2 = μ % 2 ∧ d ∣ Nat.dist (2^ν) (2^μ) ∧ ¬ 3 ∣ d then hWeight d
        else 0) = 0 := by
      intro μ
      split_ifs with h
      · simp only [hWeight, if_neg (fun he => hd ⟨he, h.2.2⟩)]
      · rfl
    simp only [h0, sum_const_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (tauTerm_nonneg d)
private lemma odd_sum_closed (l o : ℝ) (J : ℕ) :
    ∑ j ∈ range J, (l - (2 * j + 1) * o) = J * l - (J : ℝ)^2 * o := by
  induction J with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
private lemma pos_part_initial (t : ℕ → ℝ) (ht : ∀ i j, i ≤ j → t j ≤ t i) (n : ℕ) :
    ∃ J ≤ n, (∑ j ∈ range n, max (t j) 0 = ∑ j ∈ range J, t j) ∧ (J < n → t J ≤ 0) := by
  induction n with
  | zero => exact ⟨0, le_rfl, by simp, fun h => absurd h (by omega)⟩
  | succ n ih =>
    obtain ⟨J, hJ, hsum, hlt⟩ := ih
    rw [sum_range_succ, hsum]
    rcases lt_or_eq_of_le hJ with hJn | rfl
    · have hn : t n ≤ 0 := (ht J n hJn.le).trans (hlt hJn)
      exact ⟨J, by omega, by rw [max_eq_right hn, add_zero], fun _ => hlt hJn⟩
    · by_cases hn : 0 < t J
      · exact ⟨J + 1, le_rfl, by rw [max_eq_left hn.le, sum_range_succ],
          fun h => absurd h (by omega)⟩
      · push Not at hn
        exact ⟨J, by omega, by rw [max_eq_right hn, add_zero], fun _ => hn⟩
private lemma odd_multiple_sum (l o : ℕ) (ho : 0 < o) (n : ℕ) :
    4 * (o : ℝ) * ∑ j ∈ range n, ((l - (2 * j + 1) * o : ℕ) : ℝ) ≤ (l : ℝ)^2 := by
  have hcast : ∀ j : ℕ, ((l - (2 * j + 1) * o : ℕ) : ℝ) =
      max ((l : ℝ) - (2 * j + 1) * o) 0 := by
    intro j
    rcases le_total ((2 * j + 1) * o) l with h | h
    · rw [Nat.cast_sub h, max_eq_left (by push_cast; exact_mod_cast (sub_nonneg.mpr
        (by exact_mod_cast h : (((2 * j + 1) * o : ℕ) : ℝ) ≤ l)))]
      push_cast; ring
    · rw [Nat.sub_eq_zero_of_le h, max_eq_right]
      · simp
      · have : (l : ℝ) ≤ (((2 * j + 1) * o : ℕ) : ℝ) := by exact_mod_cast h
        push_cast at this; linarith
  simp only [hcast]
  obtain ⟨J, -, hsum, -⟩ := pos_part_initial (fun j => (l : ℝ) - (2 * j + 1) * o)
    (fun i j hij => by
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      have hoR : (0 : ℝ) ≤ o := Nat.cast_nonneg _
      nlinarith) n
  rw [hsum, odd_sum_closed]
  nlinarith [sq_nonneg ((l : ℝ) - 2 * J * o)]
private lemma dist_pairs (l m : ℕ) (hm : 1 ≤ m) :
    (∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l, if Nat.dist ν μ = m then (1 : ℝ) else 0) ≤
      2 * ((l - m : ℕ) : ℝ) := by
  have hrow : ∀ ν ∈ Icc 1 l, (∑ μ ∈ Icc 1 l, if Nat.dist ν μ = m then (1 : ℝ) else 0) ≤
      (if m < ν then 1 else 0) + (if ν + m ≤ l then 1 else 0) := by
    intro ν _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hsub : (Icc 1 l).filter (fun μ => Nat.dist ν μ = m) ⊆
        (if m < ν then {ν - m} else ∅) ∪ (if ν + m ≤ l then {ν + m} else ∅) := by
      intro μ hμ
      obtain ⟨hμI, hd⟩ := mem_filter.mp hμ
      have hμI' := mem_Icc.mp hμI
      unfold Nat.dist at hd
      rw [mem_union]
      rcases le_total μ ν with h | h
      · left
        rw [if_pos (by omega)]
        exact mem_singleton.mpr (by omega)
      · right
        rw [if_pos (by omega)]
        exact mem_singleton.mpr (by omega)
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    have hc' : (((Icc 1 l).filter (fun μ => Nat.dist ν μ = m)).card : ℝ) ≤
        (((if m < ν then {ν - m} else ∅ : Finset ℕ)).card : ℝ) +
          (((if ν + m ≤ l then {ν + m} else ∅ : Finset ℕ)).card : ℝ) := by exact_mod_cast hc
    refine hc'.trans (add_le_add ?_ ?_) <;> split_ifs <;> simp
  refine (sum_le_sum hrow).trans ?_
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, mul_one, mul_one]
  have h1 : (Icc 1 l).filter (fun ν => m < ν) = Icc (m + 1) l := by
    ext ν; simp only [mem_filter, mem_Icc]; omega
  have h2 : (Icc 1 l).filter (fun ν => ν + m ≤ l) = Icc 1 (l - m) := by
    ext ν; simp only [mem_filter, mem_Icc]; omega
  rw [h1, h2, Nat.card_Icc, Nat.card_Icc]
  have e1 : l + 1 - (m + 1) = l - m := by omega
  have e2 : l - m + 1 - 1 = l - m := by omega
  rw [e1, e2]
  ring_nf
  exact le_rfl
private lemma mix_pairs (l o : ℕ) (ho : 0 < o) :
    (∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l,
      if o ∣ Nat.dist ν μ ∧ Odd (Nat.dist ν μ) then (1 : ℝ) else 0) * (2 * o) ≤ (l : ℝ)^2 := by
  have hpt : ∀ ν ∈ Icc 1 l, ∀ μ ∈ Icc 1 l,
      (if o ∣ Nat.dist ν μ ∧ Odd (Nat.dist ν μ) then (1 : ℝ) else 0) ≤
        ∑ j ∈ range l, if Nat.dist ν μ = (2 * j + 1) * o then 1 else 0 := by
    intro ν hν μ hμ
    split_ifs with h
    · obtain ⟨⟨k, hk⟩, hodd⟩ := h
      have hko : Odd k := by
        rw [hk] at hodd; exact (Nat.odd_mul.mp hodd).2
      obtain ⟨j, rfl⟩ := hko
      have hlt : Nat.dist ν μ < l := by
        have := mem_Icc.mp hν; have := mem_Icc.mp hμ; unfold Nat.dist; omega
      have hj : j ∈ range l := by
        rw [mem_range]
        have : 2 * j + 1 ≤ o * (2 * j + 1) := Nat.le_mul_of_pos_left _ ho
        omega
      rw [← sum_filter]
      have hmem : j ∈ (range l).filter (fun i => Nat.dist ν μ = (2 * i + 1) * o) :=
        mem_filter.mpr ⟨hj, by rw [hk]; ring⟩
      rw [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast card_pos.mpr ⟨j, hmem⟩
    · exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hb : (∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l,
      if o ∣ Nat.dist ν μ ∧ Odd (Nat.dist ν μ) then (1 : ℝ) else 0) ≤
      ∑ j ∈ range l, 2 * ((l - (2 * j + 1) * o : ℕ) : ℝ) := by
    calc
      _ ≤ ∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l, ∑ j ∈ range l,
          (if Nat.dist ν μ = (2 * j + 1) * o then (1 : ℝ) else 0) :=
        sum_le_sum fun ν hν => sum_le_sum fun μ hμ => hpt ν hν μ hμ
      _ = ∑ j ∈ range l, ∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l,
          (if Nat.dist ν μ = (2 * j + 1) * o then (1 : ℝ) else 0) := by
        rw [sum_congr rfl fun ν _ => sum_comm, sum_comm]
      _ ≤ _ := sum_le_sum fun j _ => dist_pairs l _ (by nlinarith)
  have hoR : (0 : ℝ) < o := Nat.cast_pos.mpr ho
  have := odd_multiple_sum l o ho l
  rw [← mul_sum] at hb
  nlinarith
private lemma mix_d_bound (l d : ℕ) :
    (∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l,
      if ν % 2 ≠ μ % 2 ∧ d ∣ Nat.dist (2^ν) (2^μ) ∧ ¬ 3 ∣ d then hWeight d else 0)
      ≤ (l : ℝ)^2 * oddTerm d := by
  by_cases hd : eligible d ∧ ¬ 3 ∣ d
  · have hpos := ord_pos' hd.1.1
    have hiff : ∀ ν μ, (ν % 2 ≠ μ % 2 ∧ d ∣ Nat.dist (2^ν) (2^μ) ∧ ¬ 3 ∣ d) ↔
        (ord d ∣ Nat.dist ν μ ∧ Odd (Nat.dist ν μ)) := by
      intro ν μ
      rw [dvd_dist_two_pow' hd.1.1, odd_dist_iff]
      tauto
    have hrw : ∀ ν μ, (if ν % 2 ≠ μ % 2 ∧ d ∣ Nat.dist (2^ν) (2^μ) ∧ ¬ 3 ∣ d then hWeight d
        else 0) = hWeight d * (if ord d ∣ Nat.dist ν μ ∧ Odd (Nat.dist ν μ) then 1 else 0) := by
      intro ν μ
      rw [if_congr (hiff ν μ) rfl rfl]
      split_ifs <;> simp
    simp only [hrw, ← mul_sum]
    rcases Nat.even_or_odd (ord d) with hev | hodd
    · have h0 : ∀ ν μ, (if ord d ∣ Nat.dist ν μ ∧ Odd (Nat.dist ν μ) then (1 : ℝ) else 0) = 0 :=
        fun ν μ => if_neg fun h => (Nat.not_odd_iff_even.mpr
          ((even_iff_two_dvd.mp hev).trans h.1 |> even_iff_two_dvd.mpr)) h.2
      simp only [h0, sum_const_zero, mul_zero]
      exact mul_nonneg (sq_nonneg _) (oddTerm_nonneg d)
    · have hm := mix_pairs l (ord d) hpos
      have hoR : (0 : ℝ) < ord d := Nat.cast_pos.mpr hpos
      rw [oddTerm, if_pos ⟨hd.1, hd.2, hodd⟩]
      have hS := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ord d)).mpr hm
      calc
        _ ≤ hWeight d * ((l : ℝ)^2 / (2 * ord d)) :=
          mul_le_mul_of_nonneg_left hS (Goldbach.Linnik.hWeight_nonneg d)
        _ = _ := by ring
  · have h0 : ∀ ν μ, (if ν % 2 ≠ μ % 2 ∧ d ∣ Nat.dist (2^ν) (2^μ) ∧ ¬ 3 ∣ d then hWeight d
        else 0) = 0 := by
      intro ν μ
      split_ifs with h
      · simp only [hWeight, if_neg (fun he => hd ⟨he, h.2.2⟩)]
      · rfl
    simp only [h0, sum_const_zero]
    exact mul_nonneg (sq_nonneg _) (oddTerm_nonneg d)
private lemma localMass3_as_sum {l h : ℕ} (hp : 0 < h) (hb : h ≤ 2^l) :
    localMass3 h = ∑ d ∈ Icc 1 (2^l), if d ∣ h ∧ ¬ 3 ∣ d then hWeight d else 0 := by
  rw [localMass3, ← sum_filter]
  congr 1
  ext d
  simp only [mem_filter, Nat.mem_divisors, mem_Icc]
  constructor
  · rintro ⟨⟨hd, _⟩, h3⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd hp, (Nat.le_of_dvd hp hd).trans hb⟩, hd, h3⟩
  · rintro ⟨_, hd, h3⟩
    exact ⟨⟨hd, hp.ne'⟩, h3⟩
theorem same_order_average (hsum : lk_order_sum) (l : ℕ) :
    (∑ ν ∈ Icc 1 l, ∑ μ ∈ (Icc 1 l).erase ν,
      if ν % 2 = μ % 2 then localMass3 (Nat.dist (2^ν) (2^μ)) else 0) ≤
      (l : ℝ)^2 * ∑' d, tauTerm d := by
  let S := Icc 1 l
  let B := Icc 1 (2^l)
  calc
    _ = ∑ ν ∈ S, ∑ μ ∈ S.erase ν, ∑ d ∈ B,
        if ν % 2 = μ % 2 ∧ d ∣ Nat.dist (2^ν) (2^μ) ∧ ¬ 3 ∣ d then hWeight d else 0 := by
      refine sum_congr rfl fun ν hν => sum_congr rfl fun μ hμ => ?_
      have hne := (mem_erase.mp hμ).1
      have hp : 0 < Nat.dist (2^ν) (2^μ) := dist_two_pow_pos hne.symm
      have hb : Nat.dist (2^ν) (2^μ) ≤ 2^l := dist_two_pow_le (mem_Icc.mp hν).2
        (mem_Icc.mp (mem_of_mem_erase hμ)).2
      split_ifs with hpar
      · rw [localMass3_as_sum hp hb]
        exact sum_congr rfl fun d _ => by simp only [hpar, true_and]
      · exact (sum_eq_zero fun d _ => if_neg fun h => hpar h.1).symm
    _ = ∑ d ∈ B, ∑ ν ∈ S, ∑ μ ∈ S.erase ν,
        if ν % 2 = μ % 2 ∧ d ∣ Nat.dist (2^ν) (2^μ) ∧ ¬ 3 ∣ d then hWeight d else 0 := by
      rw [sum_congr rfl fun ν _ => sum_comm, sum_comm]
    _ ≤ ∑ d ∈ B, ∑ _ν ∈ S, (l : ℝ) * tauTerm d :=
      sum_le_sum fun d _ => sum_le_sum fun ν hν => same_row_bound l ν d hν
    _ = (l : ℝ)^2 * ∑ d ∈ B, tauTerm d := by
      rw [mul_sum]
      refine sum_congr rfl fun d _ => ?_
      simp [S, Nat.card_Icc, nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((summable_tauTerm hsum.1).sum_le_tsum B (fun d _ => tauTerm_nonneg d)) (sq_nonneg _)
theorem mix_order_average (hsum : lk_order_sum) (l : ℕ) :
    (∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l,
      if ν % 2 ≠ μ % 2 then localMass3 (Nat.dist (2^ν) (2^μ)) else 0) ≤
      (l : ℝ)^2 * sigmaOdd := by
  let S := Icc 1 l
  let B := Icc 1 (2^l)
  calc
    _ = ∑ ν ∈ S, ∑ μ ∈ S, ∑ d ∈ B,
        if ν % 2 ≠ μ % 2 ∧ d ∣ Nat.dist (2^ν) (2^μ) ∧ ¬ 3 ∣ d then hWeight d else 0 := by
      refine sum_congr rfl fun ν hν => sum_congr rfl fun μ hμ => ?_
      split_ifs with hpar
      · have hne : ν ≠ μ := fun h => hpar (h ▸ rfl)
        have hp : 0 < Nat.dist (2^ν) (2^μ) := dist_two_pow_pos hne
        have hb : Nat.dist (2^ν) (2^μ) ≤ 2^l :=
          dist_two_pow_le (mem_Icc.mp hν).2 (mem_Icc.mp hμ).2
        rw [localMass3_as_sum hp hb]
        exact sum_congr rfl fun d _ => by simp only [hpar, ne_eq, not_false_eq_true, true_and]
      · exact (sum_eq_zero fun d _ => if_neg fun h => h.1 (by simpa using hpar)).symm
    _ = ∑ d ∈ B, ∑ ν ∈ S, ∑ μ ∈ S,
        if ν % 2 ≠ μ % 2 ∧ d ∣ Nat.dist (2^ν) (2^μ) ∧ ¬ 3 ∣ d then hWeight d else 0 := by
      rw [sum_congr rfl fun ν _ => sum_comm, sum_comm]
    _ ≤ ∑ d ∈ B, (l : ℝ)^2 * oddTerm d := sum_le_sum fun d _ => mix_d_bound l d
    _ = (l : ℝ)^2 * ∑ d ∈ B, oddTerm d := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((summable_oddTerm hsum.1).sum_le_tsum B (fun d _ => oddTerm_nonneg d)) (sq_nonneg _)
end Linnik4Pairs
end
end Goldbach
end

section
namespace Goldbach
open Filter Finset Linnik Linnik4 ModelCount LinnikPairs
open scoped Classical Topology
noncomputable section
namespace Linnik4Pairs
def f2r (X n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n - modelR (Q₂ X) n
def R3 (X c t : ℕ) : ℝ := ∑ k ∈ cls3 (Y X - c) t, f2r X k * f2r X (k + c)
lemma R3_expand (X c t : ℕ) : R3 X c t =
    ∑ k ∈ cls3 (Y X - c) t, ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (k + c) -
      ∑ k ∈ cls3 (Y X - c) t, ArithmeticFunction.vonMangoldt k * modelR (Q₂ X) (k + c) -
      ∑ k ∈ cls3 (Y X - c) t, modelR (Q₂ X) k * ArithmeticFunction.vonMangoldt (k + c) +
      ∑ k ∈ cls3 (Y X - c) t, modelR (Q₂ X) k * modelR (Q₂ X) (k + c) := by
  unfold R3 f2r
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring
lemma hWeight_le_one (d : ℕ) : hWeight d ≤ 1 := by
  unfold hWeight
  by_cases he : eligible d
  · rw [if_pos he]
    refine Finset.prod_le_one₀ (fun p hp => ?_) (fun p hp => ?_)
    · have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      exact div_nonneg zero_le_one (by linarith)
    · have hp' := Nat.prime_of_mem_primeFactors hp
      have hodd : p ≠ 2 := fun h2 => by
        have := Nat.dvd_of_mem_primeFactors hp
        rw [h2] at this
        exact (Nat.not_even_iff_odd.mpr he.1) (even_iff_two_dvd.mpr this)
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp'.two_le; omega)
      rw [div_le_one (by linarith)]
      linarith
  · rw [if_neg he]; norm_num
lemma localMass_le_card (n : ℕ) : localMass n ≤ (n.divisors.card : ℝ) := by
  unfold localMass
  calc _ ≤ ∑ _d ∈ n.divisors, (1 : ℝ) := sum_le_sum fun d _ => hWeight_le_one d
    _ = _ := by simp
lemma quarter_pow {y : ℝ} (hy : 0 ≤ y) : (y ^ (1/4 : ℝ)) ^ 4 = y := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num
lemma le_of_pow4_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 4 ≤ b ^ 4) : a ≤ b :=
  (pow_le_pow_iff_left₀ ha hb (by norm_num)).mp h
lemma T3_zero (c : ℕ) : T3 0 c = 0 := by simp [T3]
theorem T3_approx (twin : lk_twin) : ∃ M : ℝ, 0 < M ∧ ∀ c Q : ℕ, 0 < c → Even c →
    |T3 Q c - 2 / 3 * series (3 * c)| * ((Q : ℝ) + 1) ^ (1/4 : ℝ) ≤
      M * ((3 * c).divisors.card : ℝ) := by
  obtain ⟨K, hK, hsing⟩ := singular_uniform_bound twin
  refine ⟨max 2 (8 * K), by positivity, fun c Q hc he => ?_⟩
  set M := max 2 (8 * K) with hM
  set d : ℝ := ((3 * c).divisors.card : ℝ) with hd
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  set S := series (3 * c) with hS
  have hS0 : 0 ≤ S := series_nonneg _
  have hSd : S ≤ 2 * d := by
    have h3 : 0 < 3 * c ∧ Even (3 * c) := ⟨by omega, he.mul_left 3⟩
    rw [hS, series, if_pos h3]
    have := localMass_le_card (3 * c)
    have hl := localMass_nonneg (3 * c)
    nlinarith [twin.2.2.1, C₂_nonneg]
  induction Q using Nat.strong_induction_on with
  | _ Q ih =>
    rcases Nat.eq_zero_or_pos Q with rfl | hQ
    · rw [T3_zero]
      simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one, zero_sub, abs_neg]
      rw [abs_of_nonneg (by positivity)]
      have : (2 : ℝ) ≤ M := le_max_left _ _
      nlinarith
    · have hQ3 := ih (Q / 3) (by omega)
      have hsT : singularTrunc Q (3 * c) = T3 Q c + T3 (Q / 3) c / 2 := by
        rw [← GeneralTargets.sing_eq_singularTrunc, sing_three]
      have hr := hsing (3 * c) Q (by omega) (he.mul_left 3) hQ
      rw [← hd, ← hS] at hr
      set u := ((Q : ℝ) + 1) ^ (1/4 : ℝ) with hu
      set u3 := (((Q / 3 : ℕ) : ℝ) + 1) ^ (1/4 : ℝ) with hu3
      set q4 := (Q : ℝ) ^ (1/4 : ℝ) with hq4
      have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
      have hq4p : 0 < q4 := Real.rpow_pos_of_pos (by linarith) _
      have hu0 : 0 ≤ u := Real.rpow_nonneg (by positivity) _
      have hu30 : 0 ≤ u3 := Real.rpow_nonneg (by positivity) _
      have hu_le : u ≤ 2 * q4 := by
        refine le_of_pow4_le hu0 (by positivity) ?_
        rw [mul_pow, hu, hq4, quarter_pow (by positivity), quarter_pow (by positivity)]
        linarith
      have hu3_le : u ≤ 3 / 2 * u3 := by
        refine le_of_pow4_le hu0 (by positivity) ?_
        rw [mul_pow, hu, hu3, quarter_pow (by positivity), quarter_pow (by positivity)]
        have h3 : (Q : ℝ) ≤ 3 * ((Q / 3 : ℕ) : ℝ) + 2 := by
          have : Q ≤ 3 * (Q / 3) + 2 := by omega
          exact_mod_cast this
        nlinarith
      have hrq : |singularTrunc Q (3 * c) - S| * q4 ≤ K * d :=
        (le_div_iff₀ hq4p).mp hr
      have key : T3 Q c - 2 / 3 * S =
          (singularTrunc Q (3 * c) - S) - (T3 (Q / 3) c - 2 / 3 * S) / 2 := by
        rw [hsT]; ring
      have h8K : 8 * K ≤ M := le_max_right _ _
      calc
        |T3 Q c - 2 / 3 * S| * u
            ≤ (|singularTrunc Q (3 * c) - S| + |T3 (Q / 3) c - 2 / 3 * S| / 2) * u := by
          rw [key]
          refine mul_le_mul_of_nonneg_right ?_ hu0
          refine (abs_sub _ _).trans ?_
          rw [abs_div, abs_two]
        _ = |singularTrunc Q (3 * c) - S| * u + |T3 (Q / 3) c - 2 / 3 * S| * u / 2 := by ring
        _ ≤ |singularTrunc Q (3 * c) - S| * (2 * q4) +
              |T3 (Q / 3) c - 2 / 3 * S| * (3 / 2 * u3) / 2 := by
          gcongr
        _ = 2 * (|singularTrunc Q (3 * c) - S| * q4) +
              3 / 4 * (|T3 (Q / 3) c - 2 / 3 * S| * u3) := by ring
        _ ≤ 2 * (K * d) + 3 / 4 * (M * d) := by gcongr
        _ ≤ M * d := by nlinarith
lemma beta4_pos : (0 : ℝ) < beta4 := by norm_num [beta4]
lemma Q₂_le (X : ℕ) : (Q₂ X : ℝ) ≤ x X ^ beta4 :=
  Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
lemma lt_Q₂_add_one (X : ℕ) : x X ^ beta4 < (Q₂ X : ℝ) + 1 := Nat.lt_floor_add_one _
lemma one_le_rpow_beta {X : ℕ} (hX : 1 ≤ X) : 1 ≤ x X ^ beta4 :=
  Real.one_le_rpow (PowerSavingShell.one_le_x hX) beta4_pos.le
lemma Q₂_pos {X : ℕ} (hX : 1 ≤ X) : 1 ≤ Q₂ X :=
  Nat.le_floor (by exact_mod_cast one_le_rpow_beta hX)
lemma Q₂_atTop : Tendsto Q₂ atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop beta4_pos).comp tendsto_natCast_atTop_atTop)
lemma rpow_beta_le_sqrt {X : ℕ} (hX : 1 ≤ X) : x X ^ beta4 ≤ Real.sqrt (x X) := by
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le (PowerSavingShell.one_le_x hX) (by norm_num [beta4])
lemma eventually_three_Q₂ : ∀ᶠ X : ℕ in atTop, 3 * Q₂ X ≤ X := by
  filter_upwards [eventually_ge_atTop 9] with X hX
  have hx : (9 : ℝ) ≤ x X := by change (9 : ℝ) ≤ (X : ℝ); exact_mod_cast hX
  have hs : Real.sqrt (x X) * 3 ≤ x X := by
    have h3 : (3 : ℝ) ≤ Real.sqrt (x X) := by
      rw [show (3 : ℝ) = Real.sqrt 9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hx
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ x X by linarith)
    nlinarith
  have h := (Q₂_le X).trans (rpow_beta_le_sqrt (by omega))
  have : ((3 * Q₂ X : ℕ) : ℝ) ≤ (X : ℝ) := by push_cast; change _ ≤ x X; linarith
  exact_mod_cast this
lemma weightTotal_Q₂ {X : ℕ} (hX : 1 ≤ X) :
    weightTotal (Q₂ X) ≤ 3 * x X ^ beta4 * L X ^ 2 := by
  have hR := Q₂_pos hX
  have hW := (ps_model_weights_of (Q₂ X) hR).2
  have hlog : 1 + Real.log (Q₂ X) ≤ L X := PowerSavingShell.one_add_log_le_L (by omega) (by
    have := (Q₂_le X).trans (rpow_beta_le_sqrt hX)
    have h2 : Real.sqrt (x X) ≤ x X := by
      rw [Real.sqrt_le_left (by linarith [PowerSavingShell.one_le_x hX])]; nlinarith [PowerSavingShell.one_le_x hX]
    linarith [PowerSavingShell.one_le_x hX])
  have hl0 : 0 ≤ 1 + Real.log (Q₂ X) := by
    have := Real.log_natCast_nonneg (Q₂ X); linarith
  calc weightTotal (Q₂ X) ≤ (Q₂ X : ℝ) * weightBound (Q₂ X) := hW
    _ ≤ x X ^ beta4 * (3 * L X ^ 2) := by
      apply mul_le_mul (Q₂_le X) _ (by unfold weightBound; positivity)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      unfold weightBound
      gcongr
    _ = _ := by ring
lemma weightTotal_nonneg (R : ℕ) : 0 ≤ weightTotal R :=
  sum_nonneg fun _ _ => abs_nonneg _
lemma budget (K : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, K * x X ^ (9999 / 10000 : ℝ) * L X ^ 4 ≤ η * x X := by
  obtain ⟨X₀, h₀, hBudget⟩ := ps_log_budget_of (K / η) (1 / 10000) 4 (by norm_num)
  filter_upwards [eventually_ge_atTop X₀] with X hX
  have hx : 0 < x X := zero_lt_one.trans_le (PowerSavingShell.one_le_x (by omega))
  have hfactor : K * L X ^ 4 ≤ η * x X ^ (1 / 10000 : ℝ) := by
    rw [mul_comm η]
    apply (div_le_iff₀ hη).1
    rw [mul_div_right_comm]
    exact (mul_le_mul_of_nonneg_right (le_abs_self _)
      (pow_nonneg (zero_le_one.trans (PowerSavingGap.one_le_L X)) _)).trans (hBudget X hX)
  calc
    _ = K * L X ^ 4 * x X ^ (9999 / 10000 : ℝ) := by ring
    _ ≤ (η * x X ^ (1 / 10000 : ℝ)) * x X ^ (9999 / 10000 : ℝ) := by gcongr
    _ = η * x X := by rw [mul_assoc, ← Real.rpow_add hx]; norm_num
lemma divisor_small (M : ℝ) {η : ℝ} (hM : 0 < M) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∀ c : ℕ, 0 < c → c ≤ Y X →
      M * ((3 * c).divisors.card : ℝ) ≤ η * ((((Q₂ X / 3 : ℕ) : ℝ) + 1) ^ (1/4 : ℝ)) := by
  obtain ⟨A, hA, hdiv⟩ := card_divisors_pow_le 24
  let B : ℝ := 729 * 6 * A * (M / η) ^ 24
  filter_upwards [eventually_ge_atTop 1, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop B]
    with X hX hXB
  intro c hc hcY
  have hx1 := PowerSavingShell.one_le_x hX
  set d : ℝ := ((3 * c).divisors.card : ℝ)
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  set u3 := (((Q₂ X / 3 : ℕ) : ℝ) + 1) ^ (1/4 : ℝ)
  have hu30 : 0 ≤ u3 := Real.rpow_nonneg (by positivity) _
  have hu4 : x X ^ beta4 / 3 ≤ u3 ^ 4 := by
    rw [quarter_pow (by positivity)]
    have h3 : (Q₂ X : ℝ) ≤ 3 * ((Q₂ X / 3 : ℕ) : ℝ) + 2 := by
      have : Q₂ X ≤ 3 * (Q₂ X / 3) + 2 := by omega
      exact_mod_cast this
    have := lt_Q₂_add_one X
    linarith
  have hd24 : d ^ 24 ≤ 6 * A * x X := by
    have h := hdiv (3 * c) (by omega)
    have hc' : ((3 * c : ℕ) : ℝ) ≤ 6 * x X := by
      have : 3 * c ≤ 6 * X := by unfold Y at hcY; omega
      have h' : ((3 * c : ℕ) : ℝ) ≤ ((6 * X : ℕ) : ℝ) := by exact_mod_cast this
      simpa [x] using h'
    nlinarith
  have hx6 : x X ^ 2 ≤ (x X ^ beta4) ^ 6 := by
    rw [← Real.rpow_natCast (x X ^ beta4), ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (x X)]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [beta4])
  have hxB : B ≤ x X := hXB
  have h6 : (M * d) ^ 24 ≤ (η ^ 4 * (x X ^ beta4 / 3)) ^ 6 := by
    have hη24 : 0 < η ^ 24 := by positivity
    have e1 : (M * d) ^ 24 = M ^ 24 * d ^ 24 := by ring
    have e2 : (η ^ 4 * (x X ^ beta4 / 3)) ^ 6 = η ^ 24 * (x X ^ beta4) ^ 6 / 729 := by ring
    rw [e1, e2]
    have hMη : M ^ 24 = η ^ 24 * (M / η) ^ 24 := by field_simp
    have hB' : 729 * 6 * A * (M / η) ^ 24 ≤ x X := hxB
    have hx0 : 0 ≤ x X := by linarith
    calc M ^ 24 * d ^ 24 ≤ M ^ 24 * (6 * A * x X) := by gcongr
      _ = η ^ 24 * (6 * A * (M / η) ^ 24 * x X) := by rw [hMη]; ring
      _ ≤ η ^ 24 * (x X * x X / 729) := by
        apply mul_le_mul_of_nonneg_left _ hη24.le
        nlinarith
      _ ≤ η ^ 24 * (x X ^ beta4) ^ 6 / 729 := by
        have : x X * x X = x X ^ 2 := by ring
        rw [this, mul_div_assoc]
        apply mul_le_mul_of_nonneg_left _ hη24.le
        linarith
  have h4 : (M * d) ^ 4 ≤ (η * u3) ^ 4 := by
    have hpos : 0 ≤ η ^ 4 * (x X ^ beta4 / 3) := by positivity
    have h' : (M * d) ^ 4 ≤ η ^ 4 * (x X ^ beta4 / 3) := by
      have h6' : ((M * d) ^ 4) ^ 6 ≤ (η ^ 4 * (x X ^ beta4 / 3)) ^ 6 := by
        rw [← pow_mul]; exact h6
      exact (pow_le_pow_iff_left₀ (pow_nonneg (by positivity) 4) hpos
        (by norm_num : (6 : ℕ) ≠ 0)).mp h6'
    calc (M * d) ^ 4 ≤ η ^ 4 * (x X ^ beta4 / 3) := h'
      _ ≤ η ^ 4 * u3 ^ 4 := by gcongr
      _ = (η * u3) ^ 4 := by ring
  exact le_of_pow4_le (by positivity) (by positivity) h4
lemma lam_lam_class (harith : lk_arithmetic) {C : ℝ} (PB : PairBound3 C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ h t : ℕ, 0 < h → h < N → Even h → (t = 1 ∨ t = 2) → (t + h) % 3 ≠ 0 →
      ∑ k ∈ cls3 (N - h) t, ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (k + h) ≤
        (C / 2 + ε) * N * (2 * C₂ * localMass3 h) + 4 * Real.sqrt N * Real.log N ^ 2 := by
  obtain ⟨N₀, hN₀⟩ := PB (2 * ε) (by positivity)
  filter_upwards [eventually_ge_atTop N₀, eventually_ge_atTop (2 : ℕ)] with N hN hN2
  intro h t hh hlt he ht hth
  let S := cls3 (N - h) t
  let good : ℕ → Prop := fun m => m.Prime ∧ (m + h).Prime
  let a : ℕ → ℝ := fun m => ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (m + h)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN2)
  have hn : ∀ m ∈ S, 0 < m ∧ m ≤ N ∧ 0 < m + h ∧ m + h ≤ N := by
    intro m hm
    have := mem_Icc.mp (mem_filter.mp hm).1
    omega
  have hcard : (S.filter good).card = jtPairs3 N h t := by
    unfold jtPairs3
    congr 1
    ext p
    simp only [S, good, cls3, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨⟨hp1, hp2⟩, hpt⟩, hpp, hph⟩; exact ⟨⟨hp1, by omega⟩, hpt, hpp, hph, by omega⟩
    · rintro ⟨⟨hp1, _⟩, hpt, hpp, hph, hpN⟩; exact ⟨⟨⟨hp1, by omega⟩, hpt⟩, hpp, hph⟩
  have hgood : (∑ m ∈ S.filter good, a m) ≤ (jtPairs3 N h t : ℝ) * Real.log N ^ 2 := by
    rw [← hcard]
    calc
      _ ≤ ∑ _m ∈ S.filter good, Real.log N * Real.log N := by
        apply sum_le_sum
        intro m hm
        have ⟨hmS, _⟩ := mem_filter.mp hm
        have ⟨hm₁, hmN, hm₂, hmhN⟩ := hn m hmS
        apply mul_le_mul
        · exact ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (Nat.cast_pos.mpr hm₁) (Nat.cast_le.mpr hmN))
        · exact ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (Nat.cast_pos.mpr hm₂) (Nat.cast_le.mpr hmhN))
        · exact ArithmeticFunction.vonMangoldt_nonneg
        · exact hlog.le
      _ = _ := by rw [sum_const, nsmul_eq_mul, sq]
  have hrest : (∑ m ∈ S.filter (fun m => ¬good m), a m) ≤
      4 * Real.sqrt N * Real.log N ^ 2 := by
    apply Exc.pair_sum_le (by omega : 1 ≤ N) _ (fun m => m + h)
    · exact fun m hm => ⟨(hn m (mem_filter.mp hm).1).1, (hn m (mem_filter.mp hm).1).2.1⟩
    · exact fun m hm => (hn m (mem_filter.mp hm).1).2.2
    · intro m _ k _ hmk
      exact Nat.add_right_cancel hmk
    · exact fun m hm => (mem_filter.mp hm).2
  have hprime : (jtPairs3 N h t : ℝ) * Real.log N ^ 2 ≤
      (C / 2 + ε) * N * (2 * C₂ * localMass3 h) := by
    calc
      _ ≤ ((C + 2 * ε) * C₂ * (N : ℝ) / Real.log N ^ 2 * shiftFactor3 h) *
          Real.log N ^ 2 := mul_le_mul_of_nonneg_right (hN₀ N hN h t hh hlt he ht hth) (sq_nonneg _)
      _ = _ := by
        rw [shiftFactor3_eq harith hh he]
        field_simp [hlog.ne']
        try ring
  change (∑ m ∈ S, a m) ≤ _
  rw [← sum_filter_add_sum_filter_not S good a]
  exact add_le_add (hgood.trans hprime) hrest
lemma lam_sq_class (H : DirichletLZerosOnLine) : ∃ C : ℝ, 0 < C ∧ ∀ X t : ℕ, 3 ≤ X → t < 3 →
    t % 3 ≠ 0 → ∑ k ∈ cls3 (Y X - 0) t, ArithmeticFunction.vonMangoldt k * ArithmeticFunction.vonMangoldt (k + 0) ≤
      Real.log (Y X) * ((Y X : ℝ) / 2 + C * Real.sqrt (x X) * L X ^ 2) := by
  obtain ⟨C, hC, hprime⟩ := ps_prime_class_of H
  refine ⟨C, hC, fun X t hX ht3 ht => ?_⟩
  have hset : cls3 (Y X - 0) t = (Ioc 0 (Y X)).filter (fun k => k ≡ t [MOD 3]) := by
    ext k
    simp only [cls3, mem_filter, mem_Icc, mem_Ioc, mod3_iff ht3, Nat.sub_zero]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, h2⟩, h3⟩
  have hp := hprime X 3 t 0 (Y X) hX (by norm_num) (by omega) (Nat.zero_le _) le_rfl
  have hdens : dens 3 t = ((1 / 2 : ℝ) : ℂ) := by
    unfold dens
    rw [if_pos (coprime_three_of ht), Nat.totient_prime Nat.prime_three]
    push_cast; ring
  have hcc : ((Y X - 0 : ℕ) : ℂ) * dens 3 t = (((Y X : ℝ) * (1 / 2) : ℝ) : ℂ) := by
    rw [hdens, Nat.sub_zero]; push_cast; ring
  rw [hcc] at hp
  have hsum := (abs_le.mp ((abs_re_sub_le _ _).trans hp)).2
  rw [re_classSum, ← hset] at hsum
  have hlogN : 0 ≤ Real.log (Y X) := Real.log_natCast_nonneg _
  calc
    _ ≤ ∑ k ∈ cls3 (Y X - 0) t, Real.log (Y X) * ArithmeticFunction.vonMangoldt k := by
      refine sum_le_sum fun k hk => ?_
      have hk' := mem_Icc.mp (mem_filter.mp hk).1
      rw [add_zero, mul_comm]
      apply mul_le_mul_of_nonneg_right _ ArithmeticFunction.vonMangoldt_nonneg
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega)))
    _ = Real.log (Y X) * ∑ k ∈ cls3 (Y X - 0) t, ArithmeticFunction.vonMangoldt k := by rw [mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hlogN
      linarith
end Linnik4Pairs
end
end Goldbach
end

section
namespace Goldbach
open Filter Finset Linnik Linnik5 Linnik4 ModelCount LinnikPairs
open scoped Classical Topology
noncomputable section
namespace Linnik4Pairs
lemma error_terms {X : ℕ} (hX : 1 ≤ X) {C : ℝ} (hC : 0 ≤ C) :
    let W := weightTotal (Q₂ X)
    4 * Real.sqrt (Y X) * Real.log (Y X) ^ 2 + 2 * (W * (C * Real.sqrt (x X) * L X ^ 2)) +
      W ^ 2 + Real.log (Y X) * (C * Real.sqrt (x X) * L X ^ 2) ≤
      (7 * C + 17) * (x X ^ (9999 / 10000 : ℝ) * L X ^ 4) := by
  intro W
  have hx1 := PowerSavingShell.one_le_x hX
  have hx0 : 0 < x X := by linarith
  have hL1 : 1 ≤ L X := PowerSavingGap.one_le_L X
  have hW0 : 0 ≤ W := weightTotal_nonneg _
  have hW := weightTotal_Q₂ hX
  set B := x X ^ (9999 / 10000 : ℝ) * L X ^ 4 with hB
  have hsq : Real.sqrt (x X) = x X ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have hβs : x X ^ beta4 * Real.sqrt (x X) = x X ^ (9999 / 10000 : ℝ) := by
    rw [hsq, ← Real.rpow_add hx0]; norm_num [beta4]
  have h2β : x X ^ beta4 * x X ^ beta4 ≤ x X ^ (9999 / 10000 : ℝ) := by
    rw [← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [beta4])
  have hsB : Real.sqrt (x X) ≤ x X ^ (9999 / 10000 : ℝ) := by
    rw [hsq]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hlog : Real.log (Y X) ≤ L X := by rw [y_cast, L]; linarith
  have hlog0 : 0 ≤ Real.log (Y X) := Real.log_natCast_nonneg _
  have hsY := PowerSavingGap.sqrt_Y_le X
  have hs0 : 0 ≤ Real.sqrt (x X) := Real.sqrt_nonneg _
  have hb0 : 0 ≤ x X ^ beta4 := Real.rpow_nonneg hx0.le _
  have hL2 : L X ^ 2 ≤ L X ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL3 : L X ^ 3 ≤ L X ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
  have hB0 : 0 ≤ x X ^ (9999 / 10000 : ℝ) := Real.rpow_nonneg hx0.le _
  have e1 : 4 * Real.sqrt (Y X) * Real.log (Y X) ^ 2 ≤ 8 * B := by
    have : Real.log (Y X) ^ 2 ≤ L X ^ 2 := pow_le_pow_left₀ hlog0 hlog 2
    calc 4 * Real.sqrt (Y X) * Real.log (Y X) ^ 2 ≤ 4 * (2 * Real.sqrt (x X)) * L X ^ 2 := by
          gcongr
      _ ≤ 8 * (x X ^ (9999 / 10000 : ℝ) * L X ^ 4) := by
          have := mul_le_mul hsB hL2 (by positivity) hB0
          nlinarith
  have e2 : 2 * (W * (C * Real.sqrt (x X) * L X ^ 2)) ≤ 6 * C * B := by
    calc 2 * (W * (C * Real.sqrt (x X) * L X ^ 2)) ≤
        2 * ((3 * x X ^ beta4 * L X ^ 2) * (C * Real.sqrt (x X) * L X ^ 2)) := by gcongr
      _ = 6 * C * ((x X ^ beta4 * Real.sqrt (x X)) * L X ^ 4) := by ring
      _ = _ := by rw [hβs]
  have e3 : W ^ 2 ≤ 9 * B := by
    calc W ^ 2 ≤ (3 * x X ^ beta4 * L X ^ 2) ^ 2 := pow_le_pow_left₀ hW0 hW 2
      _ = 9 * ((x X ^ beta4 * x X ^ beta4) * L X ^ 4) := by ring
      _ ≤ 9 * B := by rw [hB]; gcongr
  have e4 : Real.log (Y X) * (C * Real.sqrt (x X) * L X ^ 2) ≤ C * B := by
    calc Real.log (Y X) * (C * Real.sqrt (x X) * L X ^ 2) ≤
        L X * (C * Real.sqrt (x X) * L X ^ 2) := by gcongr
      _ = C * (Real.sqrt (x X) * L X ^ 3) := by ring
      _ ≤ C * B := by rw [hB]; gcongr
  linarith
lemma Y_sub_cast {X c : ℕ} (hc : c ≤ Y X) : ((Y X - c : ℕ) : ℝ) = (Y X : ℝ) - c :=
  Nat.cast_sub hc
theorem offdiag_bound (H : DirichletLZerosOnLine) (PB : PairBound3 selbergC₁) (hcut : lk_cutoff)
    (twin : lk_twin) (harith : lk_arithmetic) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∀ c t : ℕ, 0 < c → c ≤ 2 ^ ell (Y X) → Even c → t < 3 → t % 3 ≠ 0 →
      (t + c) % 3 ≠ 0 →
      R3 X c t ≤ (3 + η) * (Y X : ℝ) * (2 * C₂ * localMass3 c) + η * Y X := by
  obtain ⟨C, hC, hLg⟩ := lam_model_class H
  obtain ⟨M, hM, hT⟩ := T3_approx twin
  filter_upwards [eventually_ge_atTop 3, eventually_three_Q₂,
    y_atTop.eventually (lam_lam_class harith PB (show 0 < η / 2 by positivity)),
    eventually_small_shifts hcut (show 0 < η / 2 by positivity),
    eventually_small_shifts hcut (show (0 : ℝ) < 1 / 2 by norm_num),
    divisor_small M hM (show 0 < η / 16 by positivity),
    budget (7 * C + 17) (show 0 < η / 8 by positivity)]
    with X hX hR3 hPB hshift hshift2 hdiv hbud
  intro c t hc hcl he ht3 ht hct
  have hsh0 : 0 ≤ 2 * C₂ * localMass3 c :=
    mul_nonneg (mul_nonneg (by norm_num) C₂_nonneg) (localMass3_nonneg c)
  have hN0 : 0 ≤ (Y X : ℝ) := Nat.cast_nonneg _
  have hcR : (c : ℝ) ≤ 1 / 2 * (Y X : ℝ) := hshift2 c hcl
  have hY0 : 0 < Y X := by unfold Y; omega
  have hNpos : (0 : ℝ) < (Y X : ℝ) := by exact_mod_cast hY0
  have hcY : c ≤ Y X := by
    have : (c : ℝ) ≤ (Y X : ℝ) := by linarith
    exact_mod_cast this
  have hcN : c < Y X := by
    have : (c : ℝ) < (Y X : ℝ) := by linarith
    exact_mod_cast this
  have hexp := R3_expand X c t
  have hΛΛ := hPB c t hc hcN he (by omega) hct
  rw [show selbergC₁ / 2 + η / 2 = 4 + η / 2 by norm_num [selbergC₁]] at hΛΛ
  obtain ⟨hL1, hL2⟩ := hLg X (Q₂ X) c t hX hR3 hcY ht3 ht hct
  have hG := model_model_class (Q₂ X) (Y X - c) c t ht3 ht hct
  rw [Y_sub_cast hcY] at hG
  have hS : series (3 * c) = 2 * (2 * C₂ * localMass3 c) := by
    rw [series, if_pos ⟨by omega, he.mul_left 3⟩, localMass_three_mul hc.ne']; ring
  have hid : S3 (Q₂ X) c / 3 = 2 * (sing (Q₂ X) (3 * c) / 2) - 2 * C₂ * localMass3 c -
      (2 / 3 * (T3 (Q₂ X) c - 2 / 3 * series (3 * c)) +
        1 / 12 * (T3 (Q₂ X / 3) c - 2 / 3 * series (3 * c))) := by
    rw [S3_eq, sing_three, hS]; ring
  have hd := hdiv c hc hcY
  have hu3 : 1 ≤ (((Q₂ X / 3 : ℕ) : ℝ) + 1) ^ (1/4 : ℝ) := Real.one_le_rpow (by
    have : (0 : ℝ) ≤ ((Q₂ X / 3 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith) (by norm_num)
  have huR : (((Q₂ X / 3 : ℕ) : ℝ) + 1) ^ (1/4 : ℝ) ≤ ((Q₂ X : ℝ) + 1) ^ (1/4 : ℝ) := by
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    have : ((Q₂ X / 3 : ℕ) : ℝ) ≤ Q₂ X := by exact_mod_cast Nat.div_le_self (Q₂ X) 3
    linarith
  have ha1 : |T3 (Q₂ X) c - 2 / 3 * series (3 * c)| ≤ η / 16 := by
    have h1 := hT c (Q₂ X) hc he
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < (((Q₂ X / 3 : ℕ) : ℝ) + 1) ^ (1/4 : ℝ)
      by linarith)
    calc _ ≤ |T3 (Q₂ X) c - 2 / 3 * series (3 * c)| * ((Q₂ X : ℝ) + 1) ^ (1/4 : ℝ) :=
          mul_le_mul_of_nonneg_left huR (abs_nonneg _)
      _ ≤ _ := h1.trans hd
  have ha2 : |T3 (Q₂ X / 3) c - 2 / 3 * series (3 * c)| ≤ η / 16 := by
    have h2 := hT c (Q₂ X / 3) hc he
    refine le_of_mul_le_mul_right (h2.trans hd) (by linarith)
  set a1 := T3 (Q₂ X) c - 2 / 3 * series (3 * c)
  set a2 := T3 (Q₂ X / 3) c - 2 / 3 * series (3 * c)
  have hNc : 0 ≤ (Y X : ℝ) - c := by linarith [Nat.cast_nonneg (α := ℝ) c]
  have hΔ : -(((Y X : ℝ) - c) * (2 / 3 * a1 + 1 / 12 * a2)) ≤ η / 16 * (Y X : ℝ) := by
    have habs : |2 / 3 * a1 + 1 / 12 * a2| ≤ η / 16 := by
      calc |2 / 3 * a1 + 1 / 12 * a2| ≤ |2 / 3 * a1| + |1 / 12 * a2| := abs_add_le _ _
        _ = 2 / 3 * |a1| + 1 / 12 * |a2| := by
          rw [abs_mul, abs_mul]; norm_num
        _ ≤ _ := by linarith
    have h1 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le habs) hNc
    have h2 : ((Y X : ℝ) - c) * (η / 16) ≤ (Y X : ℝ) * (η / 16) :=
      mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) c]) (by positivity)
    nlinarith
  have hcs : (c : ℝ) * (2 * C₂ * localMass3 c) ≤ η / 2 * (Y X : ℝ) * (2 * C₂ * localMass3 c) :=
    mul_le_mul_of_nonneg_right (hshift c hcl) hsh0
  have herr := error_terms (by omega : 1 ≤ X) hC.le
  simp only at herr
  have hbud' : (7 * C + 17) * (x X ^ (9999 / 10000 : ℝ) * L X ^ 4) ≤ η / 8 * x X := by
    rw [← mul_assoc]; exact hbud
  have hxN : x X = (Y X : ℝ) / 2 := by rw [y_cast]; ring
  have hlogt : 0 ≤ Real.log (Y X) * (C * Real.sqrt (x X) * L X ^ 2) :=
    mul_nonneg (Real.log_natCast_nonneg _) (by positivity)
  have hL1' := (abs_le.mp hL1).1
  have hL2' := (abs_le.mp hL2).1
  have hG' := (abs_le.mp hG).2
  have hkey : ((Y X : ℝ) - c) * (S3 (Q₂ X) c / 3) =
      2 * (((Y X : ℝ) - c) * (sing (Q₂ X) (3 * c) / 2)) -
        ((Y X : ℝ) - c) * (2 * C₂ * localMass3 c) -
        ((Y X : ℝ) - c) * (2 / 3 * a1 + 1 / 12 * a2) := by
    rw [hid]; ring
  have step1 : R3 X c t ≤ (4 + η / 2) * (Y X : ℝ) * (2 * C₂ * localMass3 c) +
      4 * Real.sqrt (Y X) * Real.log (Y X) ^ 2 +
      2 * (weightTotal (Q₂ X) * (C * Real.sqrt (x X) * L X ^ 2)) + weightTotal (Q₂ X) ^ 2 -
      ((Y X : ℝ) - c) * (2 * C₂ * localMass3 c) -
      ((Y X : ℝ) - c) * (2 / 3 * a1 + 1 / 12 * a2) := by
    rw [hexp]; linarith
  have step2 : 4 * Real.sqrt (Y X) * Real.log (Y X) ^ 2 +
      2 * (weightTotal (Q₂ X) * (C * Real.sqrt (x X) * L X ^ 2)) + weightTotal (Q₂ X) ^ 2 ≤
      η / 16 * (Y X : ℝ) := by
    have h16 : η / 8 * x X = η / 16 * (Y X : ℝ) := by rw [hxN]; ring
    linarith
  have step3 : ((Y X : ℝ) - c) * (2 * C₂ * localMass3 c) =
      (Y X : ℝ) * (2 * C₂ * localMass3 c) - c * (2 * C₂ * localMass3 c) := by ring
  rw [step3] at step1
  have hηN : 0 ≤ η * (Y X : ℝ) := by positivity
  linarith
theorem diag_bound (H : DirichletLZerosOnLine) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∀ᶠ X : ℕ in atTop, ∀ t : ℕ, t < 3 → t % 3 ≠ 0 →
      R3 X 0 t ≤ (Y X : ℝ) / 2 * ((1 - beta4 + η) * Real.log (Y X)) := by
  obtain ⟨C, hC, hLg⟩ := lam_model_class H
  obtain ⟨C', hC', hsq⟩ := lam_sq_class H
  have hratio := (selbergG_div_log.comp Q₂_atTop).eventually
    (Ioi_mem_nhds (show 1 - η / 2 < (1 : ℝ) by linarith))
  have hlogN := (Real.tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp y_atTop)).eventually_ge_atTop
    ((4 * Real.log 2 + 1) / η)
  filter_upwards [eventually_ge_atTop 3, eventually_three_Q₂, hratio, hlogN,
    Q₂_atTop.eventually_ge_atTop 2,
    budget (7 * (C + C') + 17) (show 0 < η / 8 by positivity)]
    with X hX hR3 hrat hlN hQ2 hbud
  intro t ht3 ht
  simp only [Function.comp_apply, Set.mem_Ioi] at hrat hlN
  have hexp := R3_expand X 0 t
  have hΛ2 := hsq X t hX ht3 ht
  obtain ⟨hL1, hL2⟩ := hLg X (Q₂ X) 0 t hX hR3 (Nat.zero_le _) ht3 ht (by omega)
  have hG := model_model_class (Q₂ X) (Y X - 0) 0 t ht3 ht (by omega)
  rw [Y_sub_cast (Nat.zero_le _)] at hG
  rw [show 3 * 0 = 0 by rfl, sing_zero] at hL1 hL2
  have hmono : T3 (Q₂ X / 3) 0 ≤ T3 (Q₂ X) 0 := by
    unfold T3
    apply sum_le_sum_of_subset_of_nonneg
    · intro q hq
      simp only [mem_filter, mem_Icc] at hq ⊢
      exact ⟨⟨hq.1.1, hq.1.2.trans (Nat.div_le_self _ _)⟩, hq.2⟩
    · intro q hq _
      rw [ram_zero q (mem_Icc.mp (mem_filter.mp hq).1).1]
      positivity
  have hS3 : S3 (Q₂ X) 0 / 3 ≤ selbergG (Q₂ X) / 2 := by
    have h1 := S3_eq (Q₂ X) 0
    have h2 := sing_three (Q₂ X) 0
    rw [Nat.mul_zero, sing_zero] at h2
    rw [h1, h2]; linarith only [hmono]
  have hlogR : 0 < Real.log (Q₂ X) := Real.log_pos (by exact_mod_cast hQ2)
  have hGl : (1 - η / 2) * Real.log (Q₂ X) ≤ selbergG (Q₂ X) := by
    have := (lt_div_iff₀ hlogR).mp hrat
    linarith only [this]
  have hx1 := PowerSavingShell.one_le_x (show 1 ≤ X by omega)
  have hx0 : 0 < x X := by linarith only [hx1]
  have hRx : x X ^ beta4 / 2 ≤ Q₂ X := by
    have h1 := lt_Q₂_add_one X
    have h2 : (1 : ℝ) ≤ Q₂ X := by exact_mod_cast (show 1 ≤ Q₂ X by omega)
    linarith only [h1, h2]
  have hlR : beta4 * Real.log (x X) - Real.log 2 ≤ Real.log (Q₂ X) := by
    have := Real.log_le_log (by positivity) hRx
    rw [Real.log_div (Real.rpow_pos_of_pos hx0 _).ne' (by norm_num), Real.log_rpow hx0] at this
    exact this
  have hlogx : Real.log (Y X) = Real.log 2 + Real.log (x X) := by
    rw [y_cast, Real.log_mul (by norm_num) hx0.ne']
  have hlx0 : 0 ≤ Real.log (x X) := Real.log_nonneg hx1
  have herr := error_terms (C := C + C') (by omega : 1 ≤ X) (by positivity)
  simp only at herr
  have hbud' : (7 * (C + C') + 17) * (x X ^ (9999 / 10000 : ℝ) * L X ^ 4) ≤ η / 8 * x X := by
    rw [← mul_assoc]; exact hbud
  have hN0 : 0 ≤ (Y X : ℝ) := Nat.cast_nonneg _
  have h16 : η / 8 * x X = η / 16 * (Y X : ℝ) := by rw [y_cast]; ring
  have hW0 := weightTotal_nonneg (Q₂ X)
  have hs0 : 0 ≤ Real.sqrt (x X) * L X ^ 2 := by positivity
  have hEC : weightTotal (Q₂ X) * (C * Real.sqrt (x X) * L X ^ 2) ≤
      weightTotal (Q₂ X) * ((C + C') * Real.sqrt (x X) * L X ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hW0
    nlinarith only [hs0, hC']
  have hEC' : Real.log (Y X) * (C' * Real.sqrt (x X) * L X ^ 2) ≤
      Real.log (Y X) * ((C + C') * Real.sqrt (x X) * L X ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ (Real.log_natCast_nonneg _)
    nlinarith only [hs0, hC]
  have hsum0 : 0 ≤ 4 * Real.sqrt (Y X) * Real.log (Y X) ^ 2 := by positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmain : Real.log (Y X) - selbergG (Q₂ X) ≤
      (1 - beta4 + η / 2) * Real.log (Y X) + 2 * Real.log 2 := by
    have h1 : (1 - η / 2) * (beta4 * Real.log (x X) - Real.log 2) ≤
        (1 - η / 2) * Real.log (Q₂ X) :=
      mul_le_mul_of_nonneg_left hlR (by linarith only [hη1])
    have key : Real.log (Y X) - selbergG (Q₂ X) ≤
        Real.log (Y X) - (1 - η / 2) * (beta4 * Real.log (x X) - Real.log 2) := by
      linarith only [h1, hGl]
    have hβ1 : 0 ≤ 1 - beta4 := by norm_num [beta4]
    have hid : (1 - beta4 + η / 2) * Real.log (Y X) + 2 * Real.log 2 -
        (Real.log (Y X) - (1 - η / 2) * (beta4 * Real.log (x X) - Real.log 2)) =
        (1 - beta4 + η) * Real.log 2 + η / 2 * (1 - beta4) * Real.log (x X) := by
      rw [hlogx]; ring
    have hpos : 0 ≤ (1 - beta4 + η) * Real.log 2 + η / 2 * (1 - beta4) * Real.log (x X) := by
      have : 0 ≤ 1 - beta4 + η := by linarith only [hβ1, hη]
      positivity
    linarith only [key, hid, hpos]
  have hlN' : 4 * Real.log 2 + 1 ≤ η * Real.log (Y X) := by
    have := (div_le_iff₀ hη).mp hlN
    linarith only [this]
  have hm1 := mul_le_mul_of_nonneg_left hmain (show 0 ≤ (Y X : ℝ) / 2 by linarith only [hN0])
  have hm2 := mul_le_mul_of_nonneg_left hlN' (show 0 ≤ (Y X : ℝ) / 2 by linarith only [hN0])
  have hm3 := mul_le_mul_of_nonneg_left hS3 hN0
  have hL1' := (abs_le.mp hL1).1
  have hL2' := (abs_le.mp hL2).1
  have hG' := (abs_le.mp hG).2
  rw [hexp]
  simp only [add_zero, Nat.cast_zero, sub_zero] at hΛ2 hL1' hL2' hG' ⊢
  have hηN : 0 ≤ η * (Y X : ℝ) := by positivity
  linarith only [hΛ2, hL1', hL2', hG', hm1, hm2, hm3, herr, hbud', h16, hEC, hEC', hsum0, hηN,
    hη1, hl2, mul_nonneg (sub_nonneg.mpr hη1) hN0, hN0]
lemma fW_eq (κ : ℝ) (X n : ℕ) : fW κ X n = ((wt κ n * f2r X n : ℝ) : ℂ) := by
  simp only [fW, f₂, g₂, vM, model, f2r]
  push_cast; ring
lemma wt_mod (κ : ℝ) (n : ℕ) : wt κ n = wt κ (n % 3) := by
  unfold wt; simp only [Nat.mod_mod]
lemma wt_zero_of {κ : ℝ} {n : ℕ} (h : n % 3 = 0) : wt κ n = 0 := by
  unfold wt; rw [if_neg (by omega), if_neg (by omega)]
lemma wt_nonneg {κ : ℝ} (hκ : κ ^ 2 ≤ 1) (n : ℕ) : 0 ≤ wt κ n := by
  have h1 : 0 ≤ 1 + κ := by nlinarith [sq_nonneg (1 + κ), sq_nonneg (1 - κ)]
  have h2 : 0 ≤ 1 - κ := by nlinarith [sq_nonneg (1 + κ), sq_nonneg (1 - κ)]
  unfold wt; split_ifs <;> linarith
theorem subCount_fW_re (κ : ℝ) (X h : ℕ) :
    (subCount (fW κ X) (fW κ X) (Y X) h).re =
      wt κ 1 * wt κ (1 + h) * R3 X h 1 + wt κ 2 * wt κ (2 + h) * R3 X h 2 := by
  unfold subCount
  rw [Complex.re_sum]
  have hpt : ∀ k, (fW κ X k * (starRingEnd ℂ) (fW κ X (k + h))).re =
      wt κ k * wt κ (k + h) * (f2r X k * f2r X (k + h)) := by
    intro k
    rw [fW_eq, fW_eq, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  simp only [hpt]
  rw [← sum_fiberwise_of_maps_to (s := Icc 1 (Y X - h)) (t := range 3) (g := fun k => k % 3)
    (fun k _ => mem_range.mpr (Nat.mod_lt _ (by norm_num)))]
  rw [sum_range_succ, sum_range_succ, sum_range_one]
  have hfib : ∀ t, ∑ k ∈ (Icc 1 (Y X - h)).filter (fun k => k % 3 = t),
      wt κ k * wt κ (k + h) * (f2r X k * f2r X (k + h)) =
      wt κ t * wt κ (t + h) * R3 X h t := by
    intro t
    unfold R3 cls3
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hkt := (mem_filter.mp hk).2
    rw [wt_mod κ k, wt_mod κ (k + h), hkt, show (k + h) % 3 = (t + h) % 3 by omega,
      ← wt_mod κ (t + h)]
  rw [hfib 0, hfib 1, hfib 2, wt_zero_of (show 0 % 3 = 0 by rfl)]
  ring
lemma weight_sum (κ : ℝ) (h : ℕ) :
    wt κ 1 * wt κ (1 + h) + wt κ 2 * wt κ (2 + h) =
      if h % 3 = 0 then 2 * (1 + κ ^ 2) else 1 - κ ^ 2 := by
  obtain h0 | h1 | h2 : h % 3 = 0 ∨ h % 3 = 1 ∨ h % 3 = 2 := by omega
  · have a : (1 + h) % 3 = 1 := by omega
    have b : (2 + h) % 3 = 2 := by omega
    simp only [wt, a, b, h0, if_true]; norm_num; ring
  · have a : (1 + h) % 3 = 2 := by omega
    have b : (2 + h) % 3 = 0 := by omega
    simp only [wt, a, b, h1]; norm_num; ring
  · have a : (1 + h) % 3 = 0 := by omega
    have b : (2 + h) % 3 = 1 := by omega
    simp only [wt, a, b, h2]; norm_num; ring
lemma subCount_le {κ : ℝ} (hκ : κ ^ 2 ≤ 1) (X h : ℕ) (B : ℝ)
    (hB : ∀ t : ℕ, t < 3 → t % 3 ≠ 0 → (t + h) % 3 ≠ 0 → R3 X h t ≤ B) :
    (subCount (fW κ X) (fW κ X) (Y X) h).re ≤
      (if h % 3 = 0 then 2 * (1 + κ ^ 2) else 1 - κ ^ 2) * B := by
  rw [subCount_fW_re, ← weight_sum, add_mul]
  have hterm : ∀ t : ℕ, t < 3 → t % 3 ≠ 0 →
      wt κ t * wt κ (t + h) * R3 X h t ≤ wt κ t * wt κ (t + h) * B := by
    intro t ht3 ht
    by_cases hth : (t + h) % 3 = 0
    · rw [wt_zero_of hth]; simp
    · exact mul_le_mul_of_nonneg_left (hB t ht3 ht hth)
        (mul_nonneg (wt_nonneg hκ _) (wt_nonneg hκ _))
  exact add_le_add (hterm 1 (by norm_num) (by norm_num)) (hterm 2 (by norm_num) (by norm_num))
lemma two_pow_mod3 (ν : ℕ) : 2 ^ ν % 3 = if ν % 2 = 0 then 1 else 2 := by
  induction ν with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs with h1 h2 h2 <;> omega
lemma dist_mod3 (ν μ : ℕ) : Nat.dist (2 ^ ν) (2 ^ μ) % 3 = 0 ↔ ν % 2 = μ % 2 := by
  have ha := two_pow_mod3 ν
  have hb := two_pow_mod3 μ
  unfold Nat.dist
  split_ifs at ha hb <;> omega
end Linnik4Pairs
end
end Goldbach
end

section
namespace Goldbach
open Filter Finset Linnik Linnik4 MeasureTheory
open scoped Classical
noncomputable section
namespace Linnik4Pairs
lemma continuous_e' : Continuous e := by
  unfold e
  (first | fun_prop | (have contAux0 := @Goldbach.LinnikMass.continuous_e; have contAux1 := @Goldbach.LinnikMass.continuous_expSum; fun_prop))
lemma continuous_expSum' (a : ℕ → ℂ) (N : ℕ) : Continuous (expSum a N) :=
  continuous_finsetSum _ fun _ _ => by (first | fun_prop | (have contAux0 := @Goldbach.LinnikMass.continuous_e; have contAux1 := @Goldbach.LinnikMass.continuous_expSum; fun_prop))
lemma integrable_haar' {u : ℝ → ℂ} (hu : Continuous u) : Integrable u haar :=
  hu.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
lemma integral_double_sum' {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (u : ι → κ → ℝ → ℂ) (hu : ∀ i j, Continuous (u i j)) :
    (∫ α, ∑ i ∈ s, ∑ j ∈ t, u i j α ∂haar) =
      ∑ i ∈ s, ∑ j ∈ t, ∫ α, u i j α ∂haar := by
  rw [integral_finsetSum s (fun i _ =>
    integrable_haar' (continuous_finsetSum t fun j _ => hu i j))]
  exact sum_congr rfl fun i _ => integral_finsetSum t fun j _ => integrable_haar' (hu i j)
lemma integral_integer_phase' (k : ℤ) :
    (∫ α, e ((k : ℝ)*α) ∂haar) = if k = 0 then 1 else 0 := by
  rw [haar, circle, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  by_cases hk : k = 0
  · simp [hk, e]
  have hcast : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hp : ∀ α : ℝ, e ((k : ℝ)*α) = Complex.exp (((k : ℂ)*(2*Real.pi*Complex.I))*α) := by
    intro α
    unfold e
    congr 1
    push_cast
    ring
  simp_rw [hp]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [integral_exp_mul_complex
    (mul_ne_zero hcast (mul_ne_zero (mul_ne_zero (by norm_num) hπ) Complex.I_ne_zero))]
  simp [hk, Complex.exp_int_mul_two_pi_mul_I]
lemma integral_subCount' (a : ℕ → ℂ) (N h : ℕ) :
    (∫ α, expSum a N α * (starRingEnd ℂ) (expSum a N α) * e ((h : ℝ)*α) ∂haar) =
      subCount a a N h := by
  let S := Icc 1 N
  have hS : S.filter (fun i => i + h ≤ N) = Icc 1 (N - h) := by
    ext i
    simp only [S, mem_filter, mem_Icc]
    omega
  calc
    _ = ∫ α, ∑ i ∈ S, ∑ j ∈ S, (a i * (starRingEnd ℂ) (a j)) *
        e ((((i : ℤ) - j + h : ℤ) : ℝ)*α) ∂haar := by
      apply integral_congr_ae
      exact Eventually.of_forall fun α => by
        simp only [S, expSum, map_sum, map_mul]
        rw [sum_mul]
        simp only [sum_mul, mul_sum]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        have he : e ((i : ℝ)*α) * e (-((j : ℝ)*α)) * e ((h : ℝ)*α) =
            e ((((i : ℤ) - j + h : ℤ) : ℝ)*α) := by
          rw [← Fourier.e_add, ← Fourier.e_add]
          congr 1
          push_cast
          ring
        rw [Fourier.conj_e, ← he]
        ring
    _ = ∑ i ∈ S, ∑ j ∈ S,
        if (i : ℤ) - j + h = 0 then a i * (starRingEnd ℂ) (a j) else 0 := by
      rw [integral_double_sum' _ _ _ (fun _ _ => by (first | fun_prop | (have contAux0 := @Goldbach.LinnikMass.continuous_e; have contAux1 := @Goldbach.LinnikMass.continuous_expSum; fun_prop)))]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, integral_integer_phase']
      split_ifs <;> simp
    _ = ∑ i ∈ S, if i + h ≤ N then a i * (starRingEnd ℂ) (a (i+h)) else 0 := by
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_Icc.mp hi
      by_cases hih : i + h ≤ N
      · rw [if_pos hih, sum_eq_single (i+h)]
        · rw [if_pos (by omega)]
        · intro j _ hj
          rw [if_neg (by omega)]
        · intro hn
          exact (hn (mem_Icc.mpr ⟨by omega, hih⟩)).elim
      · rw [if_neg hih]
        refine sum_eq_zero fun j hj => if_neg ?_
        have hj' := mem_Icc.mp hj
        omega
    _ = _ := by rw [← sum_filter, hS, subCount]
lemma integral_correlation' (a : ℕ → ℂ) (N b c : ℕ) :
    (∫ α, expSum a N α * (starRingEnd ℂ) (expSum a N α) * e (((b : ℝ) - c)*α) ∂haar).re =
      (subCount a a N (Nat.dist b c)).re := by
  rcases le_total c b with h | h
  · rw [Nat.dist_eq_sub_of_le_right h, ← Nat.cast_sub h, integral_subCount']
  · have heq (α : ℝ) :
        expSum a N α * (starRingEnd ℂ) (expSum a N α) * e (((b : ℝ) - c)*α) =
          (starRingEnd ℂ) (expSum a N α * (starRingEnd ℂ) (expSum a N α) * e (((c : ℝ) - b)*α)) := by
      rw [map_mul, map_mul, Complex.conj_conj, Fourier.conj_e]
      rw [show -(((c : ℝ) - b)*α) = ((b : ℝ) - c)*α by ring]
      ring
    simp_rw [heq]
    rw [integral_conj, Complex.conj_re, Nat.dist_eq_sub_of_le h, ← Nat.cast_sub h,
      integral_subCount']
def Gp (l : ℕ) (P : ℕ → Prop) [DecidablePred P] (α : ℝ) : ℂ :=
  ∑ ν ∈ Icc 1 l, if P ν then e ((2 : ℝ)^ν * α) else 0
lemma Ge_eq (l : ℕ) (α : ℝ) : Ge l α = Gp l (fun ν => Even ν) α := by
  unfold Ge Gp evens; rw [sum_filter]
lemma Go_eq (l : ℕ) (α : ℝ) : Go l α = Gp l (fun ν => Odd ν) α := by
  unfold Go Gp odds; rw [sum_filter]
lemma Gp_mul_conj (l : ℕ) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] (α : ℝ) :
    Gp l P α * (starRingEnd ℂ) (Gp l Q α) = ∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l,
      if P ν ∧ Q μ then e ((((2^ν : ℕ) : ℝ) - ((2^μ : ℕ) : ℝ)) * α) else 0 := by
  unfold Gp
  rw [map_sum, sum_mul_sum]
  refine sum_congr rfl fun ν _ => sum_congr rfl fun μ _ => ?_
  by_cases hP : P ν <;> by_cases hQ : Q μ <;> simp only [hP, hQ, if_true, if_false,
    and_true, and_false, true_and, false_and, map_zero, mul_zero, zero_mul]
  rw [Fourier.conj_e, ← Fourier.e_add]
  congr 1
  push_cast
  ring
lemma integral_mask (a : ℕ → ℂ) (N l : ℕ) (P : ℕ → ℕ → Prop) [∀ ν μ, Decidable (P ν μ)] :
    (∫ α, expSum a N α * (starRingEnd ℂ) (expSum a N α) * ∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l,
      (if P ν μ then e ((((2^ν : ℕ) : ℝ) - ((2^μ : ℕ) : ℝ)) * α) else 0) ∂haar).re =
      ∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l,
        if P ν μ then (subCount a a N (Nat.dist (2^ν) (2^μ))).re else 0 := by
  have h1 : ∀ α, expSum a N α * (starRingEnd ℂ) (expSum a N α) * ∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l,
      (if P ν μ then e ((((2^ν : ℕ) : ℝ) - ((2^μ : ℕ) : ℝ)) * α) else 0) =
      ∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l, (if P ν μ then expSum a N α * (starRingEnd ℂ) (expSum a N α) *
        e ((((2^ν : ℕ) : ℝ) - ((2^μ : ℕ) : ℝ)) * α) else 0) := by
    intro α
    rw [mul_sum]
    refine sum_congr rfl fun ν _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun μ _ => ?_
    split_ifs <;> simp
  simp_rw [h1]
  rw [integral_double_sum' _ _ _ (fun ν μ => by
    split_ifs <;> (first | fun_prop | (have contAux0 := @Goldbach.LinnikMass.continuous_e; have contAux1 := @Goldbach.LinnikMass.continuous_expSum; fun_prop)))]
  rw [Complex.re_sum]
  refine sum_congr rfl fun ν _ => ?_
  rw [Complex.re_sum]
  refine sum_congr rfl fun μ _ => ?_
  split_ifs
  · exact integral_correlation' a N _ _
  · simp
theorem same_identity (κ : ℝ) (X : ℕ) :
    let l := ell (Y X)
    (l : ℝ)^2 * sameEnergy κ X = ∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l,
      if ν % 2 = μ % 2 then (subCount (fW κ X) (fW κ X) (Y X) (Nat.dist (2^ν) (2^μ))).re
      else 0 := by
  intro l
  by_cases hl : l = 0
  · simp [hl]
  have hl₀ : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  let A : ℝ → ℂ := fun α => FW κ X α * (starRingEnd ℂ) (FW κ X α)
  have hpar : ∀ ν μ : ℕ, ((Even ν ∧ Even μ) ∨ (Odd ν ∧ Odd μ)) ↔ ν % 2 = μ % 2 := by
    intro ν μ
    rw [Nat.even_iff, Nat.even_iff, Nat.odd_iff, Nat.odd_iff]
    omega
  have key : ∀ α, ((((l : ℝ)^2 * (‖FW κ X α‖^2 *
      (‖(uv l α).1‖^2 + ‖(uv l α).2‖^2)) : ℝ)) : ℂ) =
      A α * ∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l,
        (if ν % 2 = μ % 2 then e ((((2^ν : ℕ) : ℝ) - ((2^μ : ℕ) : ℝ)) * α) else 0) := by
    intro α
    have hs : (∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l,
        (if ν % 2 = μ % 2 then e ((((2^ν : ℕ) : ℝ) - ((2^μ : ℕ) : ℝ)) * α) else 0)) =
        Gp l (fun ν => Even ν) α * (starRingEnd ℂ) (Gp l (fun ν => Even ν) α) +
          Gp l (fun ν => Odd ν) α * (starRingEnd ℂ) (Gp l (fun ν => Odd ν) α) := by
      rw [Gp_mul_conj, Gp_mul_conj, ← sum_add_distrib]
      refine sum_congr rfl fun ν _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun μ _ => ?_
      by_cases h1 : Even ν ∧ Even μ
      · have h2 : ¬ (Odd ν ∧ Odd μ) := fun h => (Nat.not_odd_iff_even.mpr h1.1) h.1
        rw [if_pos ((hpar ν μ).mp (Or.inl h1)), if_pos h1, if_neg h2, add_zero]
      · by_cases h2 : Odd ν ∧ Odd μ
        · rw [if_pos ((hpar ν μ).mp (Or.inr h2)), if_neg h1, if_pos h2, zero_add]
        · rw [if_neg (fun h => ((hpar ν μ).mpr h).elim h1 h2), if_neg h1, if_neg h2, add_zero]
    rw [hs, ← Ge_eq, ← Go_eq]
    simp only [A, uv, Complex.mul_conj', norm_div, Complex.norm_natCast]
    push_cast
    field_simp
    try ring
  have hint : (l : ℝ)^2 * sameEnergy κ X =
      (∫ α, ((((l : ℝ)^2 * (‖FW κ X α‖^2 *
        (‖(uv l α).1‖^2 + ‖(uv l α).2‖^2)) : ℝ)) : ℂ) ∂haar).re := by
    rw [integral_complex_ofReal, Complex.ofReal_re, sameEnergy, integral_const_mul]
  rw [hint, integral_congr_ae (Eventually.of_forall key)]
  exact integral_mask (fW κ X) (Y X) l (fun ν μ => ν % 2 = μ % 2)
theorem mix_identity (κ : ℝ) (X : ℕ) :
    let l := ell (Y X)
    (l : ℝ)^2 * mixEnergy κ X = ∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l,
      if ν % 2 ≠ μ % 2 then (subCount (fW κ X) (fW κ X) (Y X) (Nat.dist (2^ν) (2^μ))).re
      else 0 := by
  intro l
  by_cases hl : l = 0
  · simp [hl]
  have hl₀ : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  let A : ℝ → ℂ := fun α => FW κ X α * (starRingEnd ℂ) (FW κ X α)
  have hpar : ∀ ν μ : ℕ, ((Even ν ∧ Odd μ) ∨ (Odd ν ∧ Even μ)) ↔ ν % 2 ≠ μ % 2 := by
    intro ν μ
    rw [Nat.even_iff, Nat.even_iff, Nat.odd_iff, Nat.odd_iff]
    omega
  have key : ∀ α, ((((l : ℝ)^2 * (‖FW κ X α‖^2 *
      (2 * ((uv l α).1 * (starRingEnd ℂ) (uv l α).2).re)) : ℝ)) : ℂ) =
      A α * ∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l,
        (if ν % 2 ≠ μ % 2 then e ((((2^ν : ℕ) : ℝ) - ((2^μ : ℕ) : ℝ)) * α) else 0) := by
    intro α
    have hs : (∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l,
        (if ν % 2 ≠ μ % 2 then e ((((2^ν : ℕ) : ℝ) - ((2^μ : ℕ) : ℝ)) * α) else 0)) =
        Gp l (fun ν => Even ν) α * (starRingEnd ℂ) (Gp l (fun ν => Odd ν) α) +
          Gp l (fun ν => Odd ν) α * (starRingEnd ℂ) (Gp l (fun ν => Even ν) α) := by
      rw [Gp_mul_conj, Gp_mul_conj, ← sum_add_distrib]
      refine sum_congr rfl fun ν _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun μ _ => ?_
      by_cases h1 : Even ν ∧ Odd μ
      · have h2 : ¬ (Odd ν ∧ Even μ) := fun h => (Nat.not_odd_iff_even.mpr h1.1) h.1
        rw [if_pos ((hpar ν μ).mp (Or.inl h1)), if_pos h1, if_neg h2, add_zero]
      · by_cases h2 : Odd ν ∧ Even μ
        · rw [if_pos ((hpar ν μ).mp (Or.inr h2)), if_neg h1, if_pos h2, zero_add]
        · rw [if_neg (fun h => ((hpar ν μ).mpr h).elim h1 h2), if_neg h1, if_neg h2, add_zero]
    rw [hs, ← Ge_eq, ← Go_eq]
    have hre : ((2 * ((uv l α).1 * (starRingEnd ℂ) (uv l α).2).re : ℝ) : ℂ) =
        (Ge l α * (starRingEnd ℂ) (Go l α) + Go l α * (starRingEnd ℂ) (Ge l α)) / ((l : ℂ)^2) := by
      have : ((2 * ((uv l α).1 * (starRingEnd ℂ) (uv l α).2).re : ℝ) : ℂ) =
          (uv l α).1 * (starRingEnd ℂ) (uv l α).2 + (starRingEnd ℂ) ((uv l α).1 * (starRingEnd ℂ) (uv l α).2) := by
        rw [Complex.add_conj]; try (push_cast; ring)
      rw [this]
      simp only [uv, map_div₀, map_mul, Complex.conj_conj, map_natCast]
      field_simp
      try ring
    have hF : ((‖FW κ X α‖^2 : ℝ) : ℂ) = A α := by
      simp only [A, Complex.mul_conj']; push_cast; ring
    push_cast [hre] at hF ⊢
    rw [← hF]
    field_simp
    try ring
  have hint : (l : ℝ)^2 * mixEnergy κ X =
      (∫ α, ((((l : ℝ)^2 * (‖FW κ X α‖^2 *
        (2 * ((uv l α).1 * (starRingEnd ℂ) (uv l α).2).re)) : ℝ)) : ℂ) ∂haar).re := by
    rw [integral_complex_ofReal, Complex.ofReal_re, mixEnergy, integral_const_mul]
  rw [hint, integral_congr_ae (Eventually.of_forall key)]
  exact integral_mask (fW κ X) (Y X) l (fun ν μ => ν % 2 ≠ μ % 2)
end Linnik4Pairs
end
end Goldbach
end

section
namespace Goldbach
open Filter Finset Linnik Linnik5 Linnik4 LinnikPairs Linnik4Pairs
open scoped Classical Topology
noncomputable section
namespace Linnik4Pairs
lemma same_coeff {K η A C τ lg ε : ℝ} (hK1 : 1 ≤ K) (hK2 : K ≤ 2) (hη : 0 ≤ η) (hη1 : η ≤ 1 / 2)
    (hηε : η ≤ ε / 20) (hA0 : 0 ≤ A) (hA : A ≤ lg + η) (hlg0 : 0 ≤ lg) (hlg : lg ≤ 7 / 10)
    (hC0 : 0 ≤ C) (hC1 : C ≤ 1) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    K * (1 - beta4 + η) * A + 2 * K * (3 + η) * (2 * C * τ) + 2 * K * η ≤
      K * ((1 - beta4) * lg + 3 * (2 * C) * (2 * τ)) + ε := by
  have hβ : (0 : ℝ) ≤ 1 - beta4 := by norm_num [beta4]
  have hβ1 : 1 - beta4 ≤ (1 : ℝ) := by norm_num [beta4]
  have h1 : K * (1 - beta4 + η) * A ≤ K * (1 - beta4 + η) * (lg + η) :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  have h2 : K * η * (1 - beta4 + lg + η) ≤ 2 * η * 3 := by
    have : 1 - beta4 + lg + η ≤ 3 := by linarith
    have hKη : K * η ≤ 2 * η := mul_le_mul_of_nonneg_right hK2 hη
    calc K * η * (1 - beta4 + lg + η) ≤ (2 * η) * 3 :=
          mul_le_mul hKη this (by linarith) (by positivity)
      _ = _ := by ring
  have h3 : K * η * C * τ ≤ 2 * η := by
    have hCτ : C * τ ≤ 1 := by nlinarith
    have hKη : K * η ≤ 2 * η := mul_le_mul_of_nonneg_right hK2 hη
    calc K * η * C * τ = (K * η) * (C * τ) := by ring
      _ ≤ (2 * η) * 1 := mul_le_mul hKη hCτ (by positivity) (by positivity)
      _ = _ := by ring
  have hKη2 : K * η ≤ 2 * η := mul_le_mul_of_nonneg_right hK2 hη
  have e1 : K * (1 - beta4 + η) * (lg + η) = K * ((1 - beta4) * lg) +
      K * η * (1 - beta4 + lg + η) := by ring
  have e2 : 2 * K * (3 + η) * (2 * C * τ) = K * (3 * (2 * C) * (2 * τ)) + 4 * (K * η * C * τ) := by
    ring
  nlinarith
lemma mix_coeff {K η C s ε : ℝ} (hK0 : 0 ≤ K) (hK1 : K ≤ 1) (hη : 0 ≤ η) (hηε : η ≤ ε / 20)
    (hC0 : 0 ≤ C) (hC1 : C ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 2) :
    K * ((3 + η) * (2 * C * s) + η) ≤ K * (3 * (2 * C * s)) + ε := by
  have hCs : 2 * C * s ≤ 4 := by nlinarith
  have h1 : K * (η * (2 * C * s + 1)) ≤ 1 * (η * 5) := by
    apply mul_le_mul hK1 _ (by positivity) zero_le_one
    nlinarith
  nlinarith
end Linnik4Pairs
open Linnik4Pairs
theorem lk4_sigma_odd_of (hsum : lk_order_sum) : lk4_sigma_odd := sigma_odd_bound hsum
theorem lk4_pair_energy_of (hcut : lk_cutoff) (twin : lk_twin) (hsum : lk_order_sum)
    (harith : lk_arithmetic) : lk4_pair_energy := by
  intro H PB κ hκ ε hε
  set η : ℝ := min (1 / 2) (ε / 20) with hηdef
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 / 2 := min_le_left _ _
  have hηε : η ≤ ε / 20 := min_le_right _ _
  have hratio := (hcut.2.1.comp y_atTop).eventually
    (gt_mem_nhds (show Real.log 2 < Real.log 2 + η by linarith))
  filter_upwards [offdiag_bound H PB hcut twin harith hη, diag_bound H hη (by linarith),
    (hcut.1.comp y_atTop).eventually_ge_atTop 1, hratio] with X hoff hdiag hℓ hrat
  simp only [Function.comp_apply] at hℓ hrat
  set l := ell (Y X) with hl
  set N : ℝ := (Y X : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hlR : (0 : ℝ) < l := by exact_mod_cast hℓ
  have hl2 : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
  have hκ0 : 0 ≤ 1 - κ ^ 2 := by linarith
  have hK1 : 1 ≤ 1 + κ ^ 2 := by nlinarith [sq_nonneg κ]
  have hC₂0 : 0 ≤ C₂ := C₂_nonneg
  have hC₂1 : C₂ ≤ 1 := by linarith [twin.2.2.1]
  let Rc : ℕ → ℝ := fun h => (subCount (fW κ X) (fW κ X) (Y X) h).re
  have hRoff : ∀ ν ∈ Icc 1 l, ∀ μ ∈ Icc 1 l, ν ≠ μ →
      Rc (Nat.dist (2^ν) (2^μ)) ≤
        (if Nat.dist (2^ν) (2^μ) % 3 = 0 then 2 * (1 + κ ^ 2) else 1 - κ ^ 2) *
          ((3 + η) * N * (2 * C₂ * localMass3 (Nat.dist (2^ν) (2^μ))) + η * N) := by
    intro ν hν μ hμ hne
    have hpos := dist_two_pow_pos hne
    have hle := dist_two_pow_le (mem_Icc.mp hν).2 (mem_Icc.mp hμ).2
    have hev := dist_two_pow_even (mem_Icc.mp hν).1 (mem_Icc.mp hμ).1
    exact subCount_le hκ X _ _ fun t ht3 ht hth => hoff _ t hpos hle hev ht3 ht hth
  have hR0 : Rc 0 ≤ 2 * (1 + κ ^ 2) * (N / 2 * ((1 - beta4 + η) * Real.log N)) := by
    have := subCount_le hκ X 0 (N / 2 * ((1 - beta4 + η) * Real.log N))
      fun t ht3 ht _ => hdiag t ht3 ht
    simpa using this
  have hlogN0 : 0 ≤ Real.log N := Real.log_natCast_nonneg _
  have hA0 : 0 ≤ Real.log N / l := div_nonneg hlogN0 hlR.le
  have htau0 : 0 ≤ ∑' d, tauTerm d := tsum_nonneg tauTerm_nonneg
  have hodd0 : 0 ≤ sigmaOdd := by rw [sigmaOdd_eq]; exact tsum_nonneg oddTerm_nonneg
  have hsplit := sigma_split hsum.1
  have hσ := hsum.2
  constructor
  ·
    have hId := same_identity κ X
    simp only at hId
    rw [← hl] at hId
    have hsplitS : (∑ ν ∈ Icc 1 l, ∑ μ ∈ Icc 1 l,
        if ν % 2 = μ % 2 then Rc (Nat.dist (2^ν) (2^μ)) else 0) =
        ∑ ν ∈ Icc 1 l, (Rc 0 + ∑ μ ∈ (Icc 1 l).erase ν,
          if ν % 2 = μ % 2 then Rc (Nat.dist (2^ν) (2^μ)) else 0) := by
      refine sum_congr rfl fun ν hν => ?_
      rw [← sum_erase_add _ _ hν, add_comm, if_pos rfl, Nat.dist_self]
    have hoffS : ∀ ν ∈ Icc 1 l, (∑ μ ∈ (Icc 1 l).erase ν,
        if ν % 2 = μ % 2 then Rc (Nat.dist (2^ν) (2^μ)) else 0) ≤
        ∑ μ ∈ (Icc 1 l).erase ν, 2 * (1 + κ ^ 2) * ((3 + η) * N * (2 * C₂ *
          (if ν % 2 = μ % 2 then localMass3 (Nat.dist (2^ν) (2^μ)) else 0)) + η * N) := by
      intro ν hν
      refine sum_le_sum fun μ hμ => ?_
      have hne := (mem_erase.mp hμ).1
      by_cases hp : ν % 2 = μ % 2
      · rw [if_pos hp, if_pos hp]
        have h := hRoff ν hν μ (mem_of_mem_erase hμ) (Ne.symm hne)
        rwa [if_pos ((dist_mod3 ν μ).mpr hp)] at h
      · rw [if_neg hp, if_neg hp]
        have : 0 ≤ η * N := by positivity
        nlinarith
    have hord := same_order_average hsum l
    have hcount : (∑ ν ∈ Icc 1 l, ∑ _μ ∈ (Icc 1 l).erase ν, (1 : ℝ)) ≤ (l : ℝ) ^ 2 := by
      calc _ ≤ ∑ ν ∈ Icc 1 l, ∑ _μ ∈ Icc 1 l, (1 : ℝ) :=
            sum_le_sum fun ν _ => sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
              (fun _ _ _ => zero_le_one)
        _ = _ := by simp [Nat.card_Icc]; ring
    have hsumOff : (∑ ν ∈ Icc 1 l, ∑ μ ∈ (Icc 1 l).erase ν,
        2 * (1 + κ ^ 2) * ((3 + η) * N * (2 * C₂ *
          (if ν % 2 = μ % 2 then localMass3 (Nat.dist (2^ν) (2^μ)) else 0)) + η * N)) =
        2 * (1 + κ ^ 2) * ((3 + η) * N * (2 * C₂ * (∑ ν ∈ Icc 1 l, ∑ μ ∈ (Icc 1 l).erase ν,
          if ν % 2 = μ % 2 then localMass3 (Nat.dist (2^ν) (2^μ)) else 0)) +
          η * N * (∑ ν ∈ Icc 1 l, ∑ _μ ∈ (Icc 1 l).erase ν, (1 : ℝ))) := by
      simp only [mul_add, mul_sum, sum_add_distrib, mul_one]
    have hdiagS : (∑ _ν ∈ Icc 1 l, Rc 0) = l * Rc 0 := by simp [Nat.card_Icc]
    have hbound : (l : ℝ) ^ 2 * sameEnergy κ X ≤
        l * (2 * (1 + κ ^ 2) * (N / 2 * ((1 - beta4 + η) * Real.log N))) +
        2 * (1 + κ ^ 2) * ((3 + η) * N * (2 * C₂ * ((l : ℝ) ^ 2 * ∑' d, tauTerm d)) +
          η * N * (l : ℝ) ^ 2) := by
      rw [hId, hsplitS, sum_add_distrib, hdiagS]
      refine add_le_add (mul_le_mul_of_nonneg_left hR0 hlR.le) ?_
      refine (sum_le_sum hoffS).trans ?_
      rw [hsumOff]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hord (by positivity)
      · exact mul_le_mul_of_nonneg_left hcount (by positivity)
    have hE : sameEnergy κ X ≤ N * ((1 + κ ^ 2) * (1 - beta4 + η) * (Real.log N / l) +
        2 * (1 + κ ^ 2) * (3 + η) * (2 * C₂ * ∑' d, tauTerm d) + 2 * (1 + κ ^ 2) * η) := by
      have hrhs : l * (2 * (1 + κ ^ 2) * (N / 2 * ((1 - beta4 + η) * Real.log N))) +
          2 * (1 + κ ^ 2) * ((3 + η) * N * (2 * C₂ * ((l : ℝ) ^ 2 * ∑' d, tauTerm d)) +
            η * N * (l : ℝ) ^ 2) = (l : ℝ) ^ 2 * (N * ((1 + κ ^ 2) * (1 - beta4 + η) *
          (Real.log N / l) + 2 * (1 + κ ^ 2) * (3 + η) * (2 * C₂ * ∑' d, tauTerm d) +
            2 * (1 + κ ^ 2) * η)) := by
        field_simp
        ring
      rw [hrhs] at hbound
      exact le_of_mul_le_mul_left hbound hl2
    have hcoef := same_coeff (K := 1 + κ ^ 2) (A := Real.log N / l) (C := C₂)
      (τ := ∑' d, tauTerm d) (lg := Real.log 2) (ε := ε) hK1 (by nlinarith) hη.le hη1 hηε hA0
      hrat.le (Real.log_nonneg (by norm_num)) (by linarith [twin.2.2.2]) hC₂0 hC₂1 htau0
      (by linarith)
    have hconst : sameConstant κ = (1 + κ ^ 2) * ((1 - beta4) * Real.log 2 +
        3 * (2 * C₂) * (2 * ∑' d, tauTerm d)) := by
      unfold sameConstant
      rw [show selbergCs - 1 = (3 : ℝ) by norm_num [selbergCs, selbergC₁],
        show sigma - sigmaOdd = 2 * ∑' d, tauTerm d by linarith]
      ring
    rw [hconst]
    calc sameEnergy κ X ≤ _ := hE
      _ ≤ N * ((1 + κ ^ 2) * ((1 - beta4) * Real.log 2 + 3 * (2 * C₂) *
          (2 * ∑' d, tauTerm d)) + ε) := by
        apply mul_le_mul_of_nonneg_left _ hN0
        exact hcoef
      _ = _ := by ring
  ·
    have hId := mix_identity κ X
    simp only at hId
    rw [← hl] at hId
    have hterm : ∀ ν ∈ Icc 1 l, ∀ μ ∈ Icc 1 l,
        (if ν % 2 ≠ μ % 2 then Rc (Nat.dist (2^ν) (2^μ)) else 0) ≤
        (1 - κ ^ 2) * ((3 + η) * N * (2 * C₂ *
          (if ν % 2 ≠ μ % 2 then localMass3 (Nat.dist (2^ν) (2^μ)) else 0)) + η * N) := by
      intro ν hν μ hμ
      by_cases hp : ν % 2 ≠ μ % 2
      · rw [if_pos hp, if_pos hp]
        have hne : ν ≠ μ := fun h => hp (h ▸ rfl)
        have h := hRoff ν hν μ hμ hne
        rwa [if_neg (fun h3 => hp ((dist_mod3 ν μ).mp h3))] at h
      · rw [if_neg hp, if_neg hp]
        have : 0 ≤ η * N := by positivity
        nlinarith
    have hord := mix_order_average hsum l
    have hcount : (∑ _ν ∈ Icc 1 l, ∑ _μ ∈ Icc 1 l, (1 : ℝ)) = (l : ℝ) ^ 2 := by
      simp [Nat.card_Icc]; ring
    have hbound : (l : ℝ) ^ 2 * mixEnergy κ X ≤
        (1 - κ ^ 2) * ((3 + η) * N * (2 * C₂ * ((l : ℝ) ^ 2 * sigmaOdd)) +
          η * N * (l : ℝ) ^ 2) := by
      rw [hId]
      refine (sum_le_sum fun ν hν => sum_le_sum fun μ hμ => hterm ν hν μ hμ).trans ?_
      rw [← hcount]
      simp only [mul_add, mul_sum, sum_add_distrib, mul_one]
      apply add_le_add _ le_rfl
      simp only [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ hκ0
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [hcount]
      exact hord
    have hE : mixEnergy κ X ≤ N * ((1 - κ ^ 2) * ((3 + η) * (2 * C₂ * sigmaOdd) + η)) := by
      have hrhs : (1 - κ ^ 2) * ((3 + η) * N * (2 * C₂ * ((l : ℝ) ^ 2 * sigmaOdd)) +
          η * N * (l : ℝ) ^ 2) =
          (l : ℝ) ^ 2 * (N * ((1 - κ ^ 2) * ((3 + η) * (2 * C₂ * sigmaOdd) + η))) := by ring
      rw [hrhs] at hbound
      exact le_of_mul_le_mul_left hbound hl2
    have hcoef := mix_coeff (K := 1 - κ ^ 2) (η := η) (C := C₂) (s := sigmaOdd) (ε := ε) hκ0
      (by nlinarith [sq_nonneg κ]) hη.le hηε hC₂0 hC₂1 hodd0 (by linarith)
    have hconst : mixConstant κ = (1 - κ ^ 2) * (3 * (2 * C₂ * sigmaOdd)) := by
      unfold mixConstant
      rw [show selbergCs - 1 = (3 : ℝ) by norm_num [selbergCs, selbergC₁]]
      ring
    rw [hconst]
    calc mixEnergy κ X ≤ _ := hE
      _ ≤ N * ((1 - κ ^ 2) * (3 * (2 * C₂ * sigmaOdd)) + ε) :=
        mul_le_mul_of_nonneg_left hcoef hN0
      _ = _ := by ring
end
end Goldbach
end
