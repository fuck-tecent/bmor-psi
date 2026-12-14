import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APBiasPrice

/-! Small-modulus atoms are inexpensive combinations of congruence classes. -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap FourierTransform
open scoped ContDiff Topology

open Filter
namespace Bias


open ArithmeticFunction
variable {T q n z v : ℕ} {A B : ℝ}

private theorem sieve_sum (hq : 0 < q) (m : ℕ) :
    (∑ d ∈ q.divisors, (moebius d:ℝ) * (if d ∣ m then (1:ℝ) else 0)) =
      if m.Coprime q then 1 else 0 := by
  have hf : q.divisors.filter (fun d => d ∣ m) = (m.gcd q).divisors := by
    ext d
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨⟨h.2,h.1.1⟩,(Nat.gcd_pos_of_pos_right m hq).ne'⟩,
      fun h => ⟨⟨h.1.2,hq.ne'⟩,h.1.1⟩⟩
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,hf,← intCoe_apply,
    ← coe_mul_zeta_apply,coe_moebius_mul_coe_zeta,ArithmeticFunction.one_apply,
    Nat.coprime_iff_gcd_eq_one]

private theorem mob_cost {f : ℕ → ℝ} (hf : Price T A f) (ha : 0 ≤ A) (d : ℕ) :
    Price T A (fun l => (moebius d:ℝ) * f l) := by
  have hm : |(moebius d:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=d))
  exact (hf.scale _).mono (mul_le_of_le_one_left ha hm)

theorem units (hq : 0 < q) (hd : q ∣ T) (hA : (q.divisors.card:ℝ) ≤ A) :
    Price T A (fun l => if l.Coprime q then 1 else 0) := by
  simp_rw [← sieve_sum hq]
  rw [← mul_one A]
  refine Price.sum (F:=fun d l => (moebius d:ℝ)*(if d ∣ l then (1:ℝ) else 0))
    hA zero_le_one (fun d h => ?_)
  exact mob_cost (Single.multiple (Nat.pos_of_mem_divisors h)
    (dvd_trans (Nat.dvd_of_mem_divisors h) hd)).price zero_le_one d

private theorem atomic (a : ℤ) (hq : 0 < q) (hd : q ∣ T) (hn : n.Coprime q)
    (hA : (q.divisors.card:ℝ) ≤ A) (hv : v ∈ q.divisors) (hz : v ≤ z) :
    Price T (z/(q.totient:ℝ)*A) (fun l => atom a q v (l*n)) := by
  have hdv := Nat.dvd_of_mem_divisors hv
  have h₁ := units hq hd hA
  have h₂ := (Single.hits a (Nat.pos_of_mem_divisors hv) (hdv.trans hd)
    (hn.of_dvd_right hdv)).price
  have he : (fun l => atom a q v (l*n)) = (fun l =>
      ((v.totient:ℝ)/q.totient)*((if l.Coprime q then (1:ℝ) else 0)*hit a v (l*n))) := by
    funext l
    by_cases h : l.Coprime q
    · rw [atom,ite_eq_left (h.mul_left hn),ite_eq_left h,one_mul]
    · have hm : ¬ (l*n).Coprime q := fun he => h he.coprime_mul_right
      rw [atom,ite_eq_right hm,ite_eq_right h,zero_mul,mul_zero]
  rw [he]
  refine ((h₁.mul h₂ zero_le_one).scale _).mono ?_
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ v.totient / (q.totient:ℝ)),mul_one]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr ((Nat.totient_le v).trans hz)) (by positivity))
    ((Nat.cast_nonneg _).trans hA)

theorem low_cost (a : ℤ) (hq : 0 < q) (hd : q ∣ T) (hn : n.Coprime q)
    (hA : (q.divisors.card:ℝ) ≤ A) :
    Price T (A * (A * (z/(q.totient:ℝ)*A))) (fun l => low z a q (l*n)) := by
  have ha : 0 ≤ A := (Nat.cast_nonneg _).trans hA
  unfold low proj
  refine Price.sum (F:=fun d l => ∑ v ∈ d.divisors,
    (moebius (d/v):ℝ) * atom a q v (l*n))
    ((Nat.cast_le.mpr (card_filter_le _ _)).trans hA) (by positivity) ?_
  intro d h
  obtain ⟨hdq,hdz⟩ := mem_filter.mp h
  have hs := Nat.divisors_subset_of_dvd hq.ne' (Nat.dvd_of_mem_divisors hdq)
  refine Price.sum (F:=fun v l => (moebius (d/v):ℝ) * atom a q v (l*n))
    ((Nat.cast_le.mpr (card_le_card hs)).trans hA) (by positivity) ?_
  intro v hv
  exact mob_cost (atomic a hq hd hn hA (hs hv) ((Nat.le_of_dvd
    (Nat.pos_of_mem_divisors hdq) (Nat.dvd_of_mem_divisors hv)).trans hdz)) (by positivity) _

end Bias

end TDAP.Complete
end
