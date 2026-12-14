import Conjectures.Goldbach.Ogp05Divisor.AdBase

open Finset Real Filter GaussianChen GaussDisk
open scoped Classical
noncomputable section
namespace Dv05Aux

namespace Sieve

def coeff (u v : ℂ) (p z : G) : ℂ :=
  1 + (if p ∣ z + 1 then u else 0) + (if p ∣ z then v else 0)

def localMean (u v : ℂ) (p : G) : ℂ := 1 + (u + v) / (N p : ℂ)

def error (u v : ℂ) (X : ℝ) (s : Finset G) (q a : G) : ℂ :=
  (∑ z ∈ coset X q a, ∏ p ∈ s, coeff u v p z) -
    (↑(π * X / N q) : ℂ) * ∏ p ∈ s, localMean u v p

lemma common {q p : G} (h : IsCoprime q p) (X : ℝ) (a b : G) :
    ∃ c, ((coset X q a).filter fun z => p ∣ z - b) = coset X (q*p) c := by
  obtain ⟨u,v,hu⟩ := h
  let c := a + q * (u * (b-a))
  have hq : q ∣ c - a := ⟨u*(b-a), by unfold c; ring⟩
  have hp : p ∣ c - b := ⟨v*(a-b), by unfold c; linear_combination (b-a)*hu⟩
  refine ⟨c, ?_⟩
  ext z
  have aux {d e : G} (hd : d ∣ c - e) : d ∣ z - e ↔ d ∣ z - c := by
    simpa only [sub_sub_sub_cancel_right] using (dvd_sub_left (b := z-e) hd).symm
  simp only [mem_filter, mem_coset, aux hq, aux hp, and_assoc]
  exact and_congr_right fun _ => ⟨fun h' => IsCoprime.mul_dvd ⟨u,v,hu⟩ h'.1 h'.2,
    fun h' => ⟨dvd_of_mul_right_dvd h', dvd_of_mul_left_dvd h'⟩⟩

set_option maxHeartbeats 500000 in
lemma peel (u v : ℂ) (X : ℝ) (s : Finset G) {q p : G} (a : G)
    (hp : p ∉ s) (hc : IsCoprime q p) :
    ∃ b c, error u v X (insert p s) q a =
      error u v X s q a + u * error u v X s (q*p) b + v * error u v X s (q*p) c := by
  obtain ⟨b,hb⟩ := common hc X a (-1)
  obtain ⟨c,hc'⟩ := common hc X a 0
  simp only [sub_neg_eq_add] at hb
  simp only [sub_zero] at hc'
  refine ⟨b,c,?_⟩
  unfold error
  simp only [prod_insert hp, coeff, add_mul, one_mul, ite_mul, zero_mul,
    sum_add_distrib, ← sum_filter, hb, hc', ← mul_sum, localMean, N_mul,
    ← div_div, Complex.ofReal_div, Complex.ofReal_mul]
  ring
end Sieve
end Dv05Aux
