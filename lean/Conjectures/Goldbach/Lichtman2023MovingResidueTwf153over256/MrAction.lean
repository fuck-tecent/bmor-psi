import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrDefs

/-!
Linearity for the shell. Adapted from the Window and HBLong sections of
PortWangSieveSbbSameBandPairLowerPremise, Goldbach-Proofs, Apache-2.0,
with original work from logtrusoul's RoughSemiprimeJointTenth.
-/

noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open Wang2.Pack (Weight save clean)
open BB.Blocks (cut cut_apply)
open scoped Classical
namespace MR

variable {H : ℕ} {x : Shell} {F G : Weight}

theorem action_add (H : ℕ) (x : Shell) (F G : Weight) :
    action H x (F+G) = action H x F + action H x G := by
  simp only [action, centered, add_apply, add_mul, sum_add_distrib, mul_add]

theorem action_sub (H : ℕ) (x : Shell) (F G : Weight) :
    action H x (F-G) = action H x F - action H x G := by
  simp only [action, centered, sub_apply, sub_mul, sum_sub_distrib, mul_sub]

theorem action_sum {ι : Type*} (H : ℕ) (x : Shell) (S : Finset ι) (f : ι → Weight) :
    action H x (∑ i ∈ S, f i) = ∑ i ∈ S, action H x (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [action, centered]
  | @insert i S hi ih => rw [sum_insert hi, sum_insert hi, action_add, ih]

theorem action_congr (h : ∀ n ∈ Ico 1 H, F n = G n) : action H x F = action H x G := by
  unfold action centered
  refine sum_congr rfl fun q _ => congrArg (x.lam q * ·) ?_
  exact sum_congr rfl fun n hn => by rw [h _ (mem_filter.mp hn).1]

theorem probe_add (H : ℕ) (x : Shell) (F G : Weight) :
    probe H x (F+G) = probe H x F + probe H x G := by
  unfold probe
  rw [← action_add]
  apply action_congr
  intro n _
  simp only [cut_apply, add_apply]
  split <;> simp

theorem probe_sub (H : ℕ) (x : Shell) (F G : Weight) :
    probe H x (F-G) = probe H x F - probe H x G := by
  unfold probe
  rw [← action_sub]
  apply action_congr
  intro n _
  simp only [cut_apply, sub_apply]
  split <;> simp

theorem probe_on (h : ∀ d ∈ Ioc 0 H, F d = G d) : probe H x F = probe H x G := by
  apply action_congr
  intro n hn
  obtain ⟨hl,hr⟩ := mem_Ico.mp hn
  simp only [cut_apply, h n (mem_Ioc.mpr ⟨hl,hr.le⟩)]

theorem cut_full_congr (H : ℕ) (x : Shell) (X Y : Weight) :
    probe H x (cut 0 H X * Y) = probe H x (X*Y) := by
  apply probe_on
  intro n hn
  refine BB.Blocks.mul_congr fun d hd => ?_
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
  rw [cut_apply, ite_eq_left (mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hd,
    (Nat.le_of_dvd hl (Nat.dvd_of_mem_divisors hd)).trans hu⟩)]

end MR
end
