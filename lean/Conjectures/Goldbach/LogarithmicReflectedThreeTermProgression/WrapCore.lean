import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.WinFactor
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.LiftResidue

/-! Finite choices for reducing shifted short coordinates to the chosen representatives. -/

noncomputable section
namespace ShortAP.Wrap
open Finset Directional Lift
open scoped BigOperators

variable {d a b q : ℕ}

abbrev Tags (a b : ℕ) := (Fin a → Fin 4) × (Fin b → Fin 4)

def Small (q : ℕ) (A : Vec d → Vec a) : Prop :=
  ∀ l ∈ box d q, ∀ i, -(q : ℤ) ≤ A l i ∧ A l i < 2 * (q : ℤ)

def Bounded (q : ℕ) (A : Vec d → Vec a) : Prop :=
  ∀ l ∈ box d q, ∀ i, |A l i| ≤ 10 * (q : ℤ)

def adjust (q : ℕ) (t : Fin 4) (x : ℤ) : ℤ :=
  x - ((t.val : ℤ) - 1) * q

def shift (q : ℕ) (A : Vec d → Vec a) (u : Fin a → Fin 4) : Vec d → Vec a :=
  fun l i => adjust q (u i) (A l i)

theorem cast_shift (q : ℕ) (A : Vec d → Vec a) (u : Fin a → Fin 4) (l : Vec d) (i) :
    (shift q A u l i : ZMod q) = A l i := by
  simp [shift, adjust]

theorem linear_shift {A : Vec d → Vec a} {r : ℤ} (h : LinearShift A r)
    (q : ℕ) (u : Fin a → Fin 4) : LinearShift (shift q A u) r := by
  intro l k i
  rw [shift, adjust, h l k i]
  unfold shift adjust
  ring

theorem linear_neg {A : Vec d → Vec a} {r : ℤ} (h : LinearShift A r) :
    LinearShift (-A) (-r) := by
  intro l k i
  simp only [Pi.neg_apply, h l k i]
  ring

theorem bounded_shift {A : Vec d → Vec a} (h : Small q A) (u : Fin a → Fin 4) :
    Bounded q (shift q A u) := by
  intro l hl i
  have hh := h l hl i
  rw [shift, adjust, abs_le]
  generalize u i = t
  fin_cases t <;> norm_num <;> omega

theorem bounded_neg {A : Vec d → Vec a} (h : Bounded q A) : Bounded q (-A) := by
  intro l hl i
  simpa only [Pi.neg_apply, abs_neg] using h l hl i

variable [NeZero q]

def digit (z : ZMod q) (x : ℤ) : Fin 4 :=
  if (z.val : ℤ) + x < 0 then 0
  else if (z.val : ℤ) + x < (q : ℤ) then 1
  else if (z.val : ℤ) + x < 2 * (q : ℤ) then 2
  else 3

def tag (z : ZMod q) (A : Vec d → Vec a) (l : Vec d) : Fin a → Fin 4 :=
  fun i => digit z (A l i)

theorem val_add (z : ZMod q) {x : ℤ} (hx : -(q : ℤ) ≤ x ∧ x < 2 * (q : ℤ)) :
    ((z + x : ZMod q).val : ℤ) = (z.val : ℤ) + adjust q (digit z x) x := by
  have h : ((z.val : ℤ) + adjust q (digit z x) x : ℤ) ∈ Directional.segment q := by
    rw [Directional.segment, mem_Ico]
    have hz := z.val_lt
    unfold adjust digit
    generalize z.val = v at hz ⊢
    split_ifs <;> norm_num <;> omega
  have he : (((z.val : ℤ) + adjust q (digit z x) x : ℤ) : ZMod q) = z + x := by
    simp [adjust]
  rw [← he, ZMod.val_intCast]
  exact Int.emod_eq_of_lt (mem_Ico.mp h).1 (mem_Ico.mp h).2

def Active (z : ZMod q) (A : Vec d → Vec a) (l : Vec d) : Prop :=
  ∀ i, (z + (A l i : ZMod q)).val < q / 4

theorem prod_winFactor (X : ℕ) (ω : ℕ × ℕ) (z : ZMod q)
    {A : Vec d → Vec a} (hA : Small q A) {l : Vec d} (hl : l ∈ box d q)
    (h : Active z A l) :
    (∏ i, F X ω (z + (A l i : ZMod q))) =
      ∏ i, winFactor X ω z (shift q A (tag z A l) l i) := by
  refine prod_congr rfl fun i _ => ?_
  rw [F, ite_eq_left (h i)]
  have he : coord X ω (z + (A l i : ZMod q)) =
      coord X ω z + (W X : ℤ) * shift q A (tag z A l) l i := by
    unfold coord shift tag
    rw [val_add z (hA l hl i)]
    ring
  rw [he, winFactor, sub_add_eq_sub_sub]

omit [NeZero q] in
theorem prod_zero (X : ℕ) (ω : ℕ × ℕ) (z : ZMod q) {A : Vec d → Vec a}
    {l : Vec d} (h : ¬ Active z A l) :
    (∏ i, F X ω (z + (A l i : ZMod q))) = 0 := by
  unfold Active at h
  obtain ⟨i, hi⟩ := not_forall.mp h
  exact prod_eq_zero (mem_univ i) (by rw [F, ite_eq_right hi])

end ShortAP.Wrap
