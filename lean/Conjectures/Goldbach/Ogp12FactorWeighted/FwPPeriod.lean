import Conjectures.Goldbach.Ogp12FactorWeighted.FwPGrouping
import Mathlib.Data.Int.ModEq

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
namespace PDisp
open Finset
noncomputable section

abbrev Kernel := Point → Point → ℂ

def rep {q : ℕ} (x : V q) : Point := ((x.1.val : ℤ), (x.2.val : ℤ))

lemma red_rep {q : ℕ} [NeZero q] (x : V q) : red q (rep x) = x := by
  simp [red, rep]

lemma red_add (q : ℕ) (x y : Point) : red q (x+y) = red q x + red q y := by
  ext <;> simp [red]

lemma red_sub (q : ℕ) (x y : Point) : red q (x-y) = red q x - red q y := by
  ext <;> simp [red]

lemma red_smul (q : ℕ) (t : ℤ) (x : Point) : red q (t • x) = (t:ZMod q) • red q x := by
  ext <;> simp [red, smul_eq_mul]

lemma red_N (q : ℕ) (x : Point) : N (red q x) = ((N x : ℤ) : ZMod q) := by
  simp [N, red]

lemma cast_crt {q r : ℕ} (h : q.Coprime r) (a b : ℤ) :
    ((a : ZMod (q*r)) = b) ↔ ((a : ZMod q) = b) ∧ ((a : ZMod r) = b) := by
  simp only [ZMod.intCast_eq_intCast_iff, Nat.cast_mul]
  exact (Int.modEq_and_modEq_iff_modEq_mul (by simpa using h)).symm

lemma red_crt {q r : ℕ} (h : q.Coprime r) (x y : Point) :
    red (q*r) x = red (q*r) y ↔ red q x = red q y ∧ red r x = red r y := by
  simp only [red, Prod.mk.injEq, cast_crt h]
  exact and_and_and_comm

def Per (q : ℕ) (W : Kernel) : Prop :=
  ∀ ⦃x y u v : Point⦄, red q x = red q u → red q y = red q v → W x y = W u v

def mass (q : ℕ) [NeZero q] (W : Kernel) : ℝ :=
  ∑ x : V q, ∑ y : V q, ‖W (rep x) (rep y)‖

lemma mass_nonneg (q : ℕ) [NeZero q] (W : Kernel) : 0 ≤ mass q W :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _

lemma Per.mul {q r : ℕ} {W T : Kernel} (h : q.Coprime r) (hW : Per q W) (hT : Per r T) :
    Per (q*r) (fun x y => W x y * T x y) := by
  intro x y u v hx hy
  rw [red_crt h] at hx hy
  dsimp only
  rw [hW hx.1 hy.1, hT hx.2 hy.2]

lemma sum_le_map {α β : Type} [Fintype α] [Fintype β] (f : α → β)
    (hf : Function.Injective f) (w : β → ℝ) (hw : ∀ b, 0 ≤ w b) :
    ∑ a, w (f a) ≤ ∑ b, w b := by
  classical
  rw [← sum_image (f := w) (g := f) (s := univ) hf.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun b _ _ => hw b

lemma mass_mul {q r : ℕ} [NeZero q] [NeZero r] {W T : Kernel} (h : q.Coprime r)
    (hW : Per q W) (hT : Per r T) :
    mass (q*r) (fun x y => W x y * T x y) ≤ mass q W * mass r T := by
  let f : V (q*r) → V q × V r := fun a => (red q (rep a), red r (rep a))
  have hinj : Function.Injective f := by
    intro x y hxy
    have he := (red_crt h (rep x) (rep y)).mpr (Prod.mk.inj hxy)
    simpa only [red_rep] using he
  let A (x y : V q × V r) := ‖W (rep x.1) (rep y.1)‖ * ‖T (rep x.2) (rep y.2)‖
  have ha : ∀ x y, 0 ≤ A x y := fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  calc
    _ = ∑ x : V (q*r), ∑ y : V (q*r), A (f x) (f y) := by
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      dsimp only [A, f]
      rw [norm_mul, hW (red_rep _).symm (red_rep _).symm, hT (red_rep _).symm (red_rep _).symm]
    _ ≤ ∑ x : V (q*r), ∑ y, A (f x) y :=
      sum_le_sum fun x _ => sum_le_map f hinj (A (f x)) (ha (f x))
    _ ≤ ∑ x, ∑ y, A x y :=
      sum_le_map f hinj (fun x => ∑ y, A x y) (fun x => sum_nonneg fun y _ => ha x y)
    _ = _ := by
      simp only [Fintype.sum_prod_type, A, mass, ← mul_sum, ← sum_mul]

end
end PDisp
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
