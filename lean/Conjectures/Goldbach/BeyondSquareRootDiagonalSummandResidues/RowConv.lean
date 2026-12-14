import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.RowProject
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.RowSquare

namespace GBDiag

noncomputable section
open Finset

variable {r N M W : ℕ} {u v : ℤ → ℝ}

theorem energy_eq_row [NeZero r] (hN : N ≤ r * M)
    (hu : ∀ x, x ∉ seg N → u x = 0) :
    energy N M r u =
      ∑ h ∈ rad M, ∑ b : ZMod r, Row.corr N r u h b ^ 2 := by
  unfold energy
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  let F : ℤ → ℝ := fun x => u x * u (x + (r : ℤ)*h)
  have hF : ∀ x, x ∉ seg N → F x = 0 := fun x hx => by simp [F, hu _ hx]
  have hh := row_square (r := r) (Y := M) (hN.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))) hF
  rw [← show (∑ x ∈ seg N, ∑ g ∈ rad M, F x * F (x + (r : ℤ)*g)) =
      ∑ b : ZMod r, Row.corr N r u h b ^ 2 from hh]
  refine sum_congr rfl fun x _ => sum_congr rfl fun g _ => ?_
  simp [quad, F, add_right_comm x ((r : ℤ)*g) ((r : ℤ)*h), mul_assoc]

theorem energy_nonneg [NeZero r] (hN : N ≤ r * M)
    (hu : ∀ x, x ∉ seg N → u x = 0) :
    0 ≤ energy N M r u := by
  rw [energy_eq_row hN hu]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

namespace Row

variable [Fact r.Prime]

theorem pick_sq_le (hr : 2 < r) (hN : N ≤ r * M)
    (hu : ∀ x, x ∉ seg N → u x = 0) (hv : ∀ y, y ∉ seg N → v y = 0)
    (a : ZMod r) :
    (∑ t ∈ seg (2*N), pick N u v a t ^ 2) ≤
      Real.sqrt (energy N M r u) * Real.sqrt (energy N M r v) := by
  rw [pick_sq hr hN hu hv a, energy_eq_row hN hu, energy_eq_row hN hv]
  have cs := Real.sum_mul_le_sqrt_mul_sqrt (rad M ×ˢ (univ : Finset (ZMod r)))
    (fun z => corr N r u z.1 z.2) (fun z => corr N r v z.1 (z.2 - a))
  simp only [sum_product] at cs
  refine cs.trans_eq ?_
  have e : ∀ h, (∑ b : ZMod r, corr N r v h (b - a) ^ 2) =
      ∑ b : ZMod r, corr N r v h b ^ 2 :=
    fun h => (Equiv.subRight a).sum_comp (fun b => corr N r v h b ^ 2)
  simp only [e]

theorem pick_vanish (u : ℤ → ℝ) (hv : ∀ y, y ∉ seg N → v y = 0)
    (a : ZMod r) {t : ℤ} (ht : t ∉ seg (2*N)) : pick N u v a t = 0 := by
  apply sum_eq_zero
  intro x hx
  have hv' : v (t-x) = 0 := by
    apply hv
    simp only [seg, mem_Icc, Nat.cast_mul, Nat.cast_ofNat] at ht hx ⊢
    omega
  simp [hv']

theorem pick_sq_le_any (hr : 2 < r) (hN : N ≤ r * M)
    (hu : ∀ x, x ∉ seg N → u x = 0) (hv : ∀ y, y ∉ seg N → v y = 0)
    (a : ZMod r) (S : Finset ℤ) :
    (∑ t ∈ S, pick N u v a t ^ 2) ≤
      Real.sqrt (energy N M r u) * Real.sqrt (energy N M r v) := by
  refine le_trans ?_ (pick_sq_le hr hN hu hv a)
  have he : (∑ t ∈ S ∩ seg (2*N), pick N u v a t ^ 2) =
      ∑ t ∈ S, pick N u v a t ^ 2 := by
    refine sum_subset inter_subset_left fun t ht hn => ?_
    rw [pick_vanish u hv a (fun h => hn (mem_inter.mpr ⟨ht,h⟩)), sq, zero_mul]
  rw [← he]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => sq_nonneg _

def residue (r W b c : ℕ) [Fact r.Prime] : ZMod r :=
  ((c : ZMod r) - b) / W

theorem mod_iff (hW : 0 < W) (hWr : W < r) (b c : ℕ) (x y : ℤ) :
    (((W : ℤ)*x + b) ≡ ((W : ℤ)*y + c) [ZMOD r]) ↔
      (x : ZMod r) - y = residue r W b c := by
  have hw : (W : ZMod r) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff W r).mp (Nat.not_dvd_of_pos_of_lt hW hWr)
  rw [← ZMod.intCast_eq_intCast_iff, residue, eq_div_iff hw]
  push_cast
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

theorem sum_pick (N : ℕ) (u v : ℤ → ℝ) (t : ℤ) :
    (∑ a : ZMod r, pick N u v a t) = ∑ x ∈ seg N, u x * v (t-x) := by
  unfold pick
  rw [sum_comm]
  simp

theorem total_sq (hr : 2 < r) (hN : N ≤ r * M)
    (hu : ∀ x, x ∉ seg N → u x = 0) (hv : ∀ y, y ∉ seg N → v y = 0)
    (S : Finset ℤ) :
    (∑ t ∈ S, (∑ x ∈ seg N, u x * v (t-x)) ^ 2) ≤
      (r : ℝ)^2 * (Real.sqrt (energy N M r u) * Real.sqrt (energy N M r v)) := by
  calc
    _ ≤ ∑ t ∈ S, (r : ℝ) * ∑ a : ZMod r, pick N u v a t ^ 2 := by
      refine sum_le_sum fun t _ => ?_
      simpa [sum_pick, ZMod.card] using
        (sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod r)) (fun _ => (1 : ℝ))
          (fun a => pick N u v a t))
    _ = (r : ℝ) * ∑ a : ZMod r, ∑ t ∈ S, pick N u v a t ^ 2 := by
      rw [← mul_sum, sum_comm]
    _ ≤ (r : ℝ) * ∑ _a : ZMod r, Real.sqrt (energy N M r u) * Real.sqrt (energy N M r v) :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun a _ => pick_sq_le_any hr hN hu hv a S))
        (Nat.cast_nonneg _)
    _ = _ := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul, sq, mul_assoc]

end Row

theorem rowDelta_sq [Fact r.Prime] (hr : 2 < r) (hN : N ≤ r * M)
    (hW : 0 < W) (hWr : W < r)
    (hu : ∀ x, x ∉ seg N → u x = 0) (hv : ∀ y, y ∉ seg N → v y = 0)
    (b c : ℕ) (S : Finset ℤ) :
    (∑ t ∈ S, rowDelta W r b c N u v t ^ 2) ≤
      4 * (r : ℝ)^2 * (Real.sqrt (energy N M r u) * Real.sqrt (energy N M r v)) := by
  let a := Row.residue r W b c
  let L := fun t : ℤ => ∑ x ∈ seg N, u x * v (t-x)
  have hp := Row.pick_sq_le_any hr hN hu hv a S
  have ht := Row.total_sq hr hN hu hv S
  calc
    _ ≤ ∑ t ∈ S, (2 * (r : ℝ)^2 * (Row.pick N u v a t)^2 + 2 * L t ^ 2) := by
      refine sum_le_sum fun t _ => ?_
      have he : rowDelta W r b c N u v t = (r : ℝ) * Row.pick N u v a t - L t := by
        simp only [rowDelta, Row.pick, Row.mod_iff hW hWr, a, L]
      rw [he]
      nlinarith only [sq_nonneg ((r : ℝ) * Row.pick N u v a t + L t)]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      dsimp only [L]
      nlinarith only [ht, mul_le_mul_of_nonneg_left hp (sq_nonneg (r : ℝ))]

end

end GBDiag
