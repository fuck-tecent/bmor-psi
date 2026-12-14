import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.CorrelationDefs
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.PrimeCubic

/- Adapted for PrimeGap186 from Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.CorrelationBasic.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-! Fourier identities for the binary Kloosterman sum.
The Weil estimate uses the verified hyper-Kloosterman theorem at rank two. -/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace Dwork.FKM
open Dwork.Tau

variable {p : ℕ} [Fact p.Prime]

theorem sum_kl_units (f : ZMod p → ℂ) :
    (∑ x : (ZMod p)ˣ, f (x : ZMod p)) = ∑ x : ZMod p, if x = 0 then 0 else f x := by
  have h (x : ZMod p) : (if x = 0 then 0 else f x) = if x ≠ 0 then f x else 0 := by
    simp only [ne_eq, ite_not]
  simp_rw [h]
  rw [← sum_filter]
  refine sum_bij (fun x _ => (x : ZMod p)) (fun x _ => mem_filter.mpr ⟨mem_univ _,x.ne_zero⟩)
    (fun _ _ _ _ h => Units.ext h) ?_ (fun _ _ => rfl)
  intro x hx
  exact ⟨Units.mk0 x (mem_filter.mp hx).2, mem_univ _, rfl⟩

theorem sum_kl_units_add (f : ZMod p → ℂ) :
    (∑ x : (ZMod p)ˣ, f (x : ZMod p)) + f 0 = ∑ x : ZMod p, f x := by
  rw [sum_kl_units]
  calc
    _ = ∑ x : ZMod p, ((if x = 0 then 0 else f x) + if x = 0 then f x else 0) := by
      rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _)]
    _ = _ := by refine sum_congr rfl fun x _ => ?_; split <;> simp

theorem sum_kl_phase {a : ZMod p} (ha : a ≠ 0) :
    (∑ x : (ZMod p)ˣ, phase (a * (x : ZMod p))) = -1 := by
  have h := sum_kl_units_add (fun t : ZMod p => phase (a*t))
  rw [phase_orthog, ite_eq_right ha, mul_zero, phase_zero] at h
  exact eq_neg_of_add_eq_zero_left h

theorem sum_kl_phase_one (p : ℕ) [Fact p.Prime] :
    (∑ x : (ZMod p)ˣ, phase (x : ZMod p)) = -1 := by
  simpa only [one_mul] using sum_kl_phase (one_ne_zero : (1 : ZMod p) ≠ 0)

theorem kl_zero (p : ℕ) [Fact p.Prime] : kl (0 : ZMod p) = -1 := by
  simp only [kl, zero_div, add_zero, sum_kl_phase_one]

theorem conj_kl (x : ZMod p) : conj (kl x) = kl x := by
  unfold kl
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.neg (ZMod p)ˣ) _ _ fun u => ?_
  rw [conj_phase_prime_aux]
  change _ = phase (((-u : (ZMod p)ˣ) : ZMod p) + x / ((-u : (ZMod p)ˣ) : ZMod p))
  rw [Units.val_neg, div_neg, neg_add]

theorem kl_hyper (a : (ZMod p)ˣ) :
    kl (a : ZMod p) = ZMod.stdAddChar.hyperKloostermanSum 2 a := by
  rw [AddChar.hyperKloostermanSum_succ ZMod.stdAddChar 1 a]
  refine sum_congr rfl fun u _ => ?_
  simp only [phase, AddChar.hyperKloostermanSum_one, Units.val_mul,
    Units.val_inv_eq_inv_val, ← AddChar.map_add_eq_mul, div_eq_mul_inv, add_comm]

theorem standard_ne_one (p : ℕ) [Fact p.Prime] : (ZMod.stdAddChar (N := p)) ≠ 1 := by
  intro h
  apply (one_ne_zero : (1 : ZMod p) ≠ 0)
  apply ZMod.injective_stdAddChar
  rw [h]
  rfl

theorem one_le_sqrt_prime (p : ℕ) [Fact p.Prime] : 1 ≤ Real.sqrt (p : ℝ) :=
  Real.one_le_sqrt.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)

theorem norm_kl (x : ZMod p) : ‖kl x‖ ≤ 2 * Real.sqrt (p : ℝ) := by
  by_cases hx : x = 0
  · rw [hx, kl_zero, norm_neg, norm_one]
    linarith [one_le_sqrt_prime p]
  let a := Units.mk0 x hx
  change ‖kl (a : ZMod p)‖ ≤ _
  rw [kl_hyper]
  refine (Dwork.deligne_hyperKloosterman_bound_proof (n := 2)
    (standard_ne_one p) (by decide) a).trans_eq ?_
  norm_num [ZMod.card,Real.sqrt_eq_rpow]

theorem sum_kl (p : ℕ) [Fact p.Prime] : (∑ x : ZMod p, kl x) = 0 := by
  unfold kl
  rw [sum_comm]
  refine sum_eq_zero fun u _ => ?_
  simp_rw [phase_add, div_eq_mul_inv]
  rw [← mul_sum, phase_orthog', ite_eq_right (inv_ne_zero u.ne_zero), mul_zero]

theorem kl_sum_units (p : ℕ) [Fact p.Prime] :
    (∑ x : (ZMod p)ˣ, kl (x : ZMod p)) = 1 := by
  have h := sum_kl_units_add (fun x : ZMod p => kl x)
  rw [sum_kl, kl_zero] at h
  exact sub_eq_zero.mp h

end Dwork.FKM
