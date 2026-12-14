import Conjectures.Goldbach.Ogp12FactorWeighted.FwPCircle
import Conjectures.Goldbach.Ogp12FactorWeighted.FwPAffine
import Conjectures.Goldbach.Ogp12FactorWeighted.FwPInduct

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
namespace PDisp
open Finset
noncomputable section

def shift (h : ℤ) (W : Kernel) : Kernel := fun z w => W (z + h • w) w

lemma Per.shift {q : ℕ} {W : Kernel} (hw : Per q W) (h : ℤ) : Per q (shift h W) := by
  intro i j i' j' hi hj
  exact hw (by rw [red_add,red_add,red_smul,red_smul,hi,hj]) hj

lemma mass_shift {q : ℕ} [NeZero q] {W : Kernel} (hw : Per q W) (h : ℤ) :
    mass q (shift h W) ≤ mass q W := by
  refine mass_push hw (fun i j => i + h • j) (fun _ j => j) ?_
  intro i j i' j' hu hv
  rw [red_add,red_add,red_smul,red_smul,hv] at hu
  exact ⟨add_right_cancel hu,hv⟩

def both (q a : ℕ) (h : ℤ) : Kernel := fun z w => M q a z w * shift h (M q a) z w

lemma both_per (q a : ℕ) (h : ℤ) : Per q (both q a h) := by
  intro i j i' j' hi hj
  exact congrArg₂ (· * ·) (M_per q a hi hj) ((M_per q a).shift h hi hj)

lemma both_crt {q d : ℕ} (hqd : q.Coprime d) (a : ℕ) (h : ℤ) :
    both (q*d) a h = fun z w => both q a h z w * both d a h z w := by
  funext z w
  simp only [both, shift, M_crt hqd]
  ring

lemma both_row {p a : ℕ} [Fact p.Prime] (hi : Inter) (hp : 2 < p)
    (ha : a.Coprime p) (h : ℤ) (w : V p) :
    (∑ z : V p, ‖both p a h (rep z) (rep w)‖) ≤ 2 * (h.natAbs.gcd p : ℝ) := by
  have ha' := ((ZMod.isUnit_iff_coprime _ _).mpr ha).ne_zero
  by_cases hh : h.natAbs.Coprime p
  · have he := two_circle hi hp _ ha' w _ (unit_cast hh).ne_zero
    rw [hh.gcd_eq_one]
    simp only [both, shift, norm_mul, M_norm, red_rep, red_add, red_smul, ite_mul,one_mul,zero_mul,
      ← ite_and, ← sum_filter, sum_const, nsmul_eq_mul,mul_one,Nat.cast_one]
    exact_mod_cast he
  · have hpr : p.Prime := Fact.out
    have hd := of_not_not (fun hne : ¬p ∣ h.natAbs => hh (hpr.coprime_iff_not_dvd.mpr hne).symm)
    rw [Nat.gcd_eq_right hd]
    refine le_trans (b := ∑ z : V p, ‖M p a (rep z) (rep w)‖) ?_ ?_
    · refine sum_le_sum fun z _ => ?_
      rw [both, shift,norm_mul, M_norm (q := p) (a := a) (rep z + h • rep w)]
      exact mul_le_of_le_one_right (norm_nonneg _) (by split <;> norm_num)
    · have he := one_circle hi hp _ ha' w
      simp only [M_norm, red_rep, ← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast (show _ ≤ 2*p from he.trans (by omega))

lemma both_prime {p a : ℕ} [Fact p.Prime] (hi : Inter) (hp : 2 < p)
    (ha : a.Coprime p) (h : ℤ) :
    mass p (both p a h) ≤ 2 * (p:ℝ)^2 * h.natAbs.gcd p := by
  unfold mass
  rw [sum_comm]
  apply (sum_le_sum fun w _ => both_row hi hp ha h w).trans
  rw [sum_const,card_univ,nsmul_eq_mul,cardV,Nat.cast_pow]; exact le_of_eq (by ring)

end
end PDisp
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
