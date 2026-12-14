import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.PrimeArc
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.LocalSeries

namespace KawadaWooley
open Finset KawadaGauss
noncomputable section

private theorem oscillation_split (m q a n r : ℕ) (hq : 0 < q)
    (hr : n % q = r % q) (β : ℝ) :
    oscillation m ((a : ℝ)/q + β) n =
      oscillation m ((a : ℝ)/q) r * oscillation m β n := by
  have : NeZero q := ⟨hq.ne'⟩
  have hc : (n : ZMod q) = r := (ZMod.natCast_eq_natCast_iff ..).mpr hr
  have he (x : ℕ) : oscillation m ((a : ℝ)/q) x =
      ZMod.stdAddChar ((a : ZMod q)*(x : ZMod q)^(m+1)) := by
    have h := stdAddChar_eq_phase (q := q) ((a : ℤ)*(x : ℤ)^(m+1))
    push_cast at h
    rw [h]
    unfold oscillation
    congr 1
    ring
  have hsplit : oscillation m ((a : ℝ)/q + β) n =
      oscillation m ((a : ℝ)/q) n * oscillation m β n := by
    unfold oscillation phase
    rw [add_mul,Complex.ofReal_add,mul_add,Complex.exp_add]
  rw [hsplit,he,he,hc]

/-- For moduli at most the lower endpoint only reduced residue classes occur. -/
theorem sum_prime_class_decomposition (m q a : ℕ) (P β : ℝ) (hq : 0 < q) (hP : q ≤ P) :
    (∑ n ∈ primeDyadic P, oscillation m ((a : ℝ)/q + β) n) =
      ∑ r ∈ (range q).filter (fun r => Nat.Coprime r q),
        oscillation m ((a : ℝ)/q) r * classSum m q r P β := by
  have hmap : ∀ n ∈ primeDyadic P, n % q ∈ (range q).filter (fun r => Nat.Coprime r q) := by
    intro n hn
    obtain ⟨hn,hprime⟩ := mem_filter.mp hn
    have hp : P < n := (Nat.floor_lt ((Nat.cast_nonneg q).trans hP)).mp (mem_Ioc.mp hn).1
    have hqn : q < n := by exact_mod_cast hP.trans_lt hp
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),?_⟩
    have hc : n.Coprime q := hprime.coprime_iff_not_dvd.mpr (fun h => (Nat.le_of_dvd hq h).not_gt hqn)
    change Nat.gcd (n % q) q = 1
    rw [← Nat.gcd_rec]
    exact hc.symm
  rw [← sum_fiberwise_of_maps_to hmap]
  refine sum_congr rfl fun r hr => ?_
  have hrq := mem_range.mp (mem_filter.mp hr).1
  unfold classSum
  rw [Nat.mod_eq_of_lt hrq,mul_sum]
  exact sum_congr rfl fun n hn => oscillation_split m q a n r hq
    ((mem_filter.mp hn).2.trans (Nat.mod_eq_of_lt hrq).symm) β

theorem sum_prime_arc_error (m q a : ℕ) (P β E : ℝ) (hq : 0 < q) (hP : q ≤ P) (hE : 0 ≤ E)
    (h : ∀ r < q, Nat.Coprime r q →
      ‖classSum m q r P β - (q.totient : ℂ)⁻¹ * modelIntegral m P β‖ ≤ E) :
    ‖(∑ n ∈ primeDyadic P, oscillation m ((a : ℝ)/q + β) n) -
      unitGauss (m+1) q a / (q.totient : ℂ) * modelIntegral m P β‖ ≤ (q : ℝ)*E := by
  let B := (range q).filter (fun r => Nat.Coprime r q)
  let f (r : ℕ) := oscillation m ((a : ℝ)/q) r
  let I := (q.totient : ℂ)⁻¹ * modelIntegral m P β
  have he : unitGauss (m+1) q a / (q.totient : ℂ) * modelIntegral m P β = ∑ r ∈ B, f r * I := by
    change (∑ r ∈ B, f r) / _ * _ = _
    rw [← sum_mul]
    simp [I,div_eq_mul_inv,mul_assoc]
  rw [sum_prime_class_decomposition m q a P β hq hP,he]
  change ‖(∑ r ∈ B, f r * classSum m q r P β) - (∑ r ∈ B, f r * I)‖ ≤ _
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _r ∈ B, E := by
      apply sum_le_sum
      intro r hr
      have hf : ‖f r‖ = 1 := (show ∀ y : ℝ, ‖phase y‖ = 1 from fun y => by simp [phase,Complex.norm_exp]) _
      rw [← mul_sub,norm_mul,hf,one_mul]
      exact h r (mem_range.mp (mem_filter.mp hr).1) (mem_filter.mp hr).2
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ hE
      exact_mod_cast (card_filter_le _ _).trans (card_range q).le

end
end KawadaWooley
