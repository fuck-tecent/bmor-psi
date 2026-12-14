import Conjectures.Goldbach.Anon12Factor.AfPCommon
import Conjectures.Goldbach.Anon12Factor.AfPSeries

namespace Conjectures.Goldbach.Anon12Factor_aux

open Finset Filter Topology Ogp12ErdosTotal_aux Ogp12SieveShift_aux
open Ogp12FiPrimes_aux (primeErr primeIntegral primeMass primeMain)
open scoped Classical
noncomputable section

open ArithmeticFunction (vonMangoldt vonMangoldt_sum vonMangoldt_le_log
  vonMangoldt_apply_prime vonMangoldt_eq_zero_iff)

lemma afPow_sum (n N : ℕ) (hn : 0 < n) (hle : n ≤ N) :
    afPow n ≤ ∑ d ∈ afPowers N, if d ∣ n then Real.log d else 0 := by
  have hp : (∑ q ∈ n.primeFactors, Real.log q) =
      ∑ q ∈ n.divisors with q.Prime, vonMangoldt q := by
    rw [Nat.primeFactors_eq_to_filter_divisors_prime]
    exact sum_congr rfl fun q hq => (vonMangoldt_apply_prime (mem_filter.mp hq).2).symm
  rw [afPow,hp,← vonMangoldt_sum,← sum_filter_add_sum_filter_not n.divisors Nat.Prime, add_sub_cancel_left,
      ← sum_filter]
  let D := n.divisors.filter fun q => ¬q.Prime
  have he : (∑ q ∈ D, vonMangoldt q) =
      ∑ q ∈ D with IsPrimePow q, vonMangoldt q := by
    conv_rhs => rw [sum_filter]
    refine sum_congr rfl fun q _ => ?_
    by_cases hq : IsPrimePow q
    · rw [if_pos hq]
    · rw [if_neg hq,vonMangoldt_eq_zero_iff.mpr hq]
  rw [he]
  have hs : (D.filter IsPrimePow) ⊆ ((afPowers N).filter fun d => d ∣ n) := by
    intro q hq
    obtain ⟨h1,h2⟩ := mem_filter.mp hq
    obtain ⟨h3,h4⟩ := mem_filter.mp h1
    have hq' := Nat.dvd_of_mem_divisors h3
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h3,
      (Nat.le_of_dvd hn hq').trans hle⟩,h2,h4⟩,hq'⟩
  refine (sum_le_sum (fun _ _ => vonMangoldt_le_log)).trans ?_
  refine sum_le_sum_of_subset_of_nonneg hs fun q hq _ => Real.log_nonneg ?_
  exact_mod_cast (mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1).1

lemma afPow_total (a X : ℕ) (ha : 0 < a) :
    (∑ p ∈ afS X, afPow (p+a)) ≤
      ∑ d ∈ afPowers (X+a), Real.log d * (afFiber a (afS X) d).card := by
  refine (sum_le_sum (fun p hp => afPow_sum (p+a) (X+a) (by omega)
    (Nat.add_le_add_right (afS_mem.mp hp).1 _))).trans ?_
  rw [sum_comm]
  exact le_of_eq (sum_congr rfl fun d hd => by
    rw [← sum_filter, sum_const, nsmul_eq_mul,mul_comm,afFiber])

lemma afFiber_trivial {a X d : ℕ} (ha : 0 < a) (hX : a ≤ X) (hd : 0 < d) :
    ((afFiber a (afS X) d).card:ℝ) ≤ 2 * X / d := by
  have hcard : (afFiber a (afS X) d).card ≤ (Icc 1 ((X+a)/d)).card := by
    refine card_le_card_of_injOn (fun p => (p+a)/d) ?_ ?_
    · intro p hp
      obtain ⟨h1,h2⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hd).mpr (by
        rw [one_mul]; exact Nat.le_of_dvd (by omega) h2),
        Nat.div_le_div_right (Nat.add_le_add_right (afS_mem.mp h1).1 a)⟩
    · intro p hp q hq he
      have hp' := Nat.div_mul_cancel (mem_filter.mp hp).2
      have hq' := Nat.div_mul_cancel (mem_filter.mp hq).2
      exact Nat.add_right_cancel (hp'.symm.trans ((congrArg (· * d) he).trans hq'))
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_right d hcard).trans
    ((Nat.div_mul_le_self (X+a) d).trans (show X+a ≤ 2*X by omega))

lemma afFiber_large {a X d : ℕ} (ha : 0 < a) (hX : a ≤ X) (hd : 0 < d)
    (hcut : (X:ℝ)^(0.1:ℝ) ≤ d) :
    ((afFiber a (afS X) d).card:ℝ) ≤ (2 * (X:ℝ)^(0.975:ℝ)) / (d:ℝ)^(3/4:ℝ) := by
  have hd' : (0:ℝ) < d := by positivity
  have hx : (0:ℝ) < X := Nat.cast_pos.mpr (ha.trans_le hX)
  refine (afFiber_trivial ha hX hd).trans ?_
  rw [div_le_div_iff₀ hd' (by positivity)]
  have hh := Real.rpow_le_rpow (by positivity) hcut (show (0:ℝ) ≤ 1/4 by norm_num)
  rw [← Real.rpow_mul hx.le, show (0.1*(1/4):ℝ) = 0.025 by norm_num] at hh
  calc
    _ = (2 * (X:ℝ)^(0.975:ℝ)) * ((X:ℝ)^(0.025:ℝ) * (d:ℝ)^(3/4:ℝ)) := by
      rw [← mul_assoc, mul_assoc 2 ((X:ℝ)^(0.975:ℝ)), ← Real.rpow_add hx]
      norm_num
    _ ≤ (2 * (X:ℝ)^(0.975:ℝ)) * ((d:ℝ)^(1/4:ℝ) * (d:ℝ)^(3/4:ℝ)) := by gcongr
    _ = _ := by rw [← Real.rpow_add hd']; norm_num

lemma afPowers_weight {N : ℕ} {D : Finset ℕ} (hD : D ⊆ afPowers N)
    {U : ℝ} {f : ℕ → ℝ} (hf : ∀ d ∈ D, f d ≤ U / (d:ℝ)^(3/4:ℝ)) :
    (∑ d ∈ D, f d * Real.log d) ≤ U * ∑ d ∈ D, Real.log d / (d:ℝ)^(3/4:ℝ) := by
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp (mem_filter.mp (hD hd)).1).1
  refine (mul_le_mul_of_nonneg_right (hf d hd) (Real.log_nonneg hd1)).trans_eq ?_
  ring

theorem afHigher (h : SsVolume) (hb : SsBV) (a : ℕ) (ha : 0 < a) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (∑ p ∈ afS X, afPow (p+a)) ≤ ε * (ssBase X * Real.log X) := by
  obtain ⟨B,hB,hlaw⟩ := law_bound
  obtain ⟨C,_,hC⟩ := afPowers_converge
  have he' : 0 < ε/2 := half_pos he
  filter_upwards [afBV_weight h hb a (by norm_num : (0:ℝ) ≤ 0.1) (by norm_num) he',
    afPowSmall h (by norm_num : (0.975:ℝ) < 1) 2 zero_lt_one,
    ssBase_pos h, eventually_ge_atTop a,
    ssLog.eventually (eventually_ge_atTop ((B*C+C)/(ε/2)))] with X hBV hX hbX hXa hlog
  rw [one_mul] at hX
  rw [div_le_iff₀ he'] at hlog
  let P := fun d : ℕ => (d:ℝ) ≤ (X:ℝ)^(0.1:ℝ)
  let T := afPowers (X+a)
  let D := T.filter P
  let E := T.filter fun d => ¬ P d
  have hd (d : ℕ) (hd : d ∈ D) : 0 < d ∧ (d:ℝ) ≤ (X:ℝ)^(0.1:ℝ) :=
    ⟨(mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1).1,(mem_filter.mp hd).2⟩
  have hD : D ⊆ afPowers (X+a) := filter_subset ..
  have hE : E ⊆ afPowers (X+a) := filter_subset ..
  have hmain : (∑ d ∈ D, law (ssRes (-(a:ℤ)) d) d * Real.log d) ≤ B * C :=
    (afPowers_weight hD (f := fun d => law (ssRes (-(a:ℤ)) d) d) (fun d hd' => hlaw (ssRes (-(a:ℤ)) d) d (hd d hd').1)).trans
      (mul_le_mul_of_nonneg_left (hC _ _ hD) hB.le)
  have hlarge : (∑ d ∈ E, Real.log d * (afFiber a (afS X) d).card) ≤ ssBase X * C := by
    have hle (d : ℕ) (hd : d ∈ E) :
        ((afFiber a (afS X) d).card:ℝ) ≤ ssBase X / (d:ℝ)^(3/4:ℝ) := by
      have hd' : 0 < d := (mem_Icc.mp (mem_filter.mp (hE hd)).1).1
      exact (afFiber_large ha hXa hd' (le_of_not_ge (mem_filter.mp hd).2)).trans
        (div_le_div_of_nonneg_right hX (by positivity))
    simp_rw [mul_comm (Real.log _) _]
    exact (afPowers_weight hE hle).trans (mul_le_mul_of_nonneg_left (hC _ _ hE) hbX.le)
  refine (afPow_total a X ha).trans ?_
  rw [← sum_filter_add_sum_filter_not T P]
  refine (add_le_add ((hBV D hd).trans (add_le_add
    (mul_le_mul_of_nonneg_left hmain hbX.le) le_rfl)) hlarge).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hlog hbX.le]

end
end Conjectures.Goldbach.Anon12Factor_aux
