import Conjectures.Goldbach.Ogp12FactorWeighted.FwPBadMass
import Conjectures.Goldbach.Ogp12FiWeighted.Discard

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset
open scoped Classical
noncomputable section

def fwCharge (G : ℝ) (q n : ℕ) : ℝ :=
  tau n ^ 4 + tau q + if Badd (G^8) q then G^4 else 0

lemma fwCharge_nonneg (G : ℝ) (q n : ℕ) : 0 ≤ fwCharge G q n := by
  unfold fwCharge tau; split <;> positivity

lemma fwCharge_bound {G : ℝ} (hg : 1 ≤ G) {q n : ℕ}
    (href : G^4 < tau q ∨ G < tau n ∨ Badd (G^8) q) :
    G * tau n ^ 3 ≤ fwCharge G q n := by
  have hn : 0 ≤ tau n := Nat.cast_nonneg _
  have hq : 0 ≤ tau q := Nat.cast_nonneg _
  have he : 0 ≤ if Badd (G^8) q then G^4 else 0 := by split <;> positivity
  unfold fwCharge
  rcases le_or_gt (tau n) G with h|h
  · have hb : G * tau n ^ 3 ≤ G^4 := by
      rw [pow_succ' G 3]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn h 3) (by linarith)
    apply hb.trans
    rcases href with ht|ht|ht
    · exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) ht.le) he
    · exact (h.not_gt ht).elim
    · rw [ite_eq_left ht]; exact le_add_of_nonneg_left (by positivity)
  · apply le_add_of_le_of_nonneg _ he
    apply le_add_of_le_of_nonneg _ hq
    rw [pow_succ' (tau n) 3]
    exact mul_le_mul_of_nonneg_right h.le (by positivity)

lemma fwCharge_linear (x y : ℝ) : 2*x*y + x*y + 2*x*y + 2*x*y = 7*x*y := by ring

lemma fwCharge_sum {G X : ℝ} {R : ℕ} {Q : Finset ℕ} (hg : 1 ≤ G) (hr : 1 ≤ R)
    (hR : (R:ℝ)^2 ≤ X) (hs : Q ⊆ Icc 1 R) (c : ℕ → ℕ) :
    (∑ q ∈ Q, ∑ n ∈ Icc 1 ⌊X⌋₊ with n % q = c q % q, fwCharge G q n) ≤
      7 * X * (1 + Real.log X)^256 := by
  have hr' : 1 ≤ (R:ℝ) := Nat.one_le_cast.mpr hr
  have hRX := (le_self_pow₀ hr' (by decide : (2:ℕ) ≠ 0)).trans hR
  have hx := hr'.trans hRX
  let I := Icc 1 ⌊X⌋₊
  let L := (1 + Real.log X)^256
  have hle (k : ℕ) (hk : k ≤ 256) : 2*X*(1 + Real.log R)^k ≤ 2*X*L := by
    have := Real.log_nonneg hr'
    have hL := Real.log_nonneg hx
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (pow_le_pow_left₀ (by positivity)
      (add_le_add (le_refl 1) (Real.log_le_log (by positivity) hRX)) k).trans
        (pow_le_pow_right₀ (by linarith) hk)
  have hm := (multiplicity_second hr hR hs c).trans (hle _ (by decide))
  have hu := (weighted_moduli hr hR hs c).trans (hle _ (by decide))
  have hv := (fwBadHits hg hr hR ((filter_subset (Badd (G^8)) Q).trans hs)
    (fun _ hq => (mem_filter.mp hq).2) c).trans (hle _ (by decide))
  have ht : (∑ q ∈ Q, ∑ n ∈ I, hits c n q * tau n ^ 4) ≤ 2*X*L + X*L := by
    rw [sum_comm]; simp only [← sum_mul]
    refine le_trans ?_ (add_le_add hm (tau_moment hx 8))
    rw [← sum_add_distrib]
    refine sum_le_sum fun n _ => ?_
    change Ogp12FiWeighted_aux.multiplicity Q c n * tau n ^ 4 ≤ _
    nlinarith only [sq_nonneg (Ogp12FiWeighted_aux.multiplicity Q c n - tau n ^ 4),
      sq_nonneg (Ogp12FiWeighted_aux.multiplicity Q c n),sq_nonneg (tau n ^ 4)]
  refine le_trans ?_ ((add_le_add (add_le_add ht hu) hv).trans_eq
    (fwCharge_linear X L))
  apply le_of_eq
  simp only [Ogp12FiWeighted_aux.multiplicity,mul_sum]
  rw [sum_comm (s := Icc 1 ⌊X⌋₊),sum_filter (p := Badd (G^8)),← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  dsimp only [I]
  rw [sum_filter, ← sum_add_distrib]
  by_cases hq : Badd (G^8) q
  · rw [ite_eq_left hq, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    simp only [fwCharge,ite_eq_left hq,hits]
    split <;> ring
  · rw [ite_eq_right hq, add_zero]
    refine sum_congr rfl fun n _ => ?_
    simp only [fwCharge,ite_eq_right hq,hits]
    split <;> ring

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
