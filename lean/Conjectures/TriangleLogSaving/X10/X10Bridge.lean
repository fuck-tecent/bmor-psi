import Mathlib

open scoped BigOperators Topology
open Filter

namespace X10
noncomputable section

def wordVal {d : ℕ} (a : Fin d → Bool) : ℕ :=
    ∑ i : Fin d, if a i = true then (2:ℕ)^i.val else 0

lemma wordVal_succ {d : ℕ} (a : Fin (d+1) → Bool) :
    wordVal a = 2 * wordVal (fun i : Fin d => a i.succ) + if a 0 then 1 else 0 := by
  rw [wordVal, Fin.sum_univ_succ]
  have h (i : Fin d) :
      (if a i.succ = true then (2:ℕ)^i.succ.val else 0) =
        2 * (if a i.succ = true then (2:ℕ)^i.val else 0) := by
    split_ifs <;> simp [Fin.val_succ, pow_succ, mul_comm]
  rw [Finset.sum_congr rfl (fun i _ => h i), ← Finset.mul_sum]
  simp [wordVal, add_comm]

lemma wordVal_lt {d : ℕ} (a : Fin d → Bool) : wordVal a < (2:ℕ)^d := by
  induction d with
  | zero => simp [wordVal]
  | succ d ih =>
    have h := ih (fun i : Fin d => a i.succ)
    rw [wordVal_succ, pow_succ]
    cases a 0
    · change 2 * wordVal (fun i : Fin d => a i.succ) + 0 < 2^d * 2
      omega
    · change 2 * wordVal (fun i : Fin d => a i.succ) + 1 < 2^d * 2
      omega

lemma wordVal_bit {d : ℕ} (a : Fin d → Bool) (i : Fin d) :
    (wordVal a).testBit i.val = a i := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [wordVal_succ]
      simp only [Fin.val_zero, Nat.testBit_zero]
      cases a 0 <;> simp
    · rw [wordVal_succ]
      change (2 * wordVal (fun j : Fin d => a j.succ) + (if a 0 then 1 else 0)).testBit
        (j.val+1) = a j.succ
      rw [Nat.testBit_succ, ← ih (fun k : Fin d => a k.succ) j]
      congr 1
      cases a 0 <;> simp
      omega

def words (d : ℕ) : (Fin d → Bool) ≃ Fin (2^d) :=
    Equiv.ofBijective (fun a => ⟨wordVal a, wordVal_lt a⟩) <| by
      apply (Fintype.bijective_iff_injective_and_card _).mpr
      refine ⟨?_, by simp⟩
      intro a b h
      funext i
      rw [← wordVal_bit a i, ← wordVal_bit b i, Fin.mk.inj h]

@[simp] lemma words_val {d : ℕ} (a : Fin d → Bool) : (words d a).val = wordVal a := rfl

@[simp] lemma words_bit {d : ℕ} (a : Fin d → Bool) (i : Fin d) :
    (words d a).val.testBit i.val = a i := wordVal_bit a i

abbrev MatrixFin (d : ℕ) := Fin (2^d) → Fin (2^d) → ℝ

def tri (d : ℕ) (P : MatrixFin d) : ℝ :=
  ∑ x, ∑ y, if x.val+y.val < 2^d then P x y else 0

def mom (d : ℕ) (P : MatrixFin d) (k : ℤ) (j : ℕ) : ℝ :=
  ∑ x, ∑ y, if (x.val:ℤ)-y.val=k then P x y * (((x.val:ℝ)+y.val)/(2*(2:ℝ)^d))^j else 0

def intOk (d b : ℕ) (P : MatrixFin d) : Prop :=
  (∀ x y, 0 ≤ P x y ∧ P x y ≤ 2/((2:ℝ)^d)^2) ∧
  (∀ x, (∑ y, P x y) = 1/(2:ℝ)^d ∧ (∑ y, P y x) = 1/(2:ℝ)^d) ∧
  ∀ A B : Finset (Fin d), A.card+B.card ≤ b → ∀ u v : Fin d → Bool,
    (∑ x : Fin (2^d), ∑ y : Fin (2^d),
       if (∀ i ∈ A, x.val.testBit i.val = u i) ∧ (∀ j ∈ B, y.val.testBit j.val = v j)
       then P x y else 0) = 1/(2:ℝ)^(A.card+B.card)

def intGood (d b s : ℕ) : Prop :=
  ∀ P Q, intOk d b P → intOk d b Q →
    (∀ k, ∀ j ≤ s, mom d P k j = mom d Q k j) → |tri d P - tri d Q| ≤ 1/(2:ℝ)^b

abbrev MatrixWord (d : ℕ) := (Fin d → Bool) → (Fin d → Bool) → ℝ

def wordTri (d : ℕ) (P : MatrixWord d) : ℝ :=
  ∑ x, ∑ y, if wordVal x + wordVal y < 2^d then P x y else 0

def wordMom (d : ℕ) (P : MatrixWord d) (k : ℤ) (j : ℕ) : ℝ :=
  ∑ x, ∑ y, if (wordVal x:ℤ)-wordVal y=k then P x y *
    (((wordVal x:ℝ)+wordVal y)/(2*(2:ℝ)^d))^j else 0

def wordOk (d b : ℕ) (P : MatrixWord d) : Prop :=
  (∀ x y, 0 ≤ P x y ∧ P x y ≤ 2/((2:ℝ)^d)^2) ∧
  (∀ x, (∑ y, P x y) = 1/(2:ℝ)^d ∧ (∑ y, P y x) = 1/(2:ℝ)^d) ∧
  ∀ A B : Finset (Fin d), A.card+B.card ≤ b → ∀ u v : Fin d → Bool,
    (∑ x, ∑ y, if (∀ i ∈ A, x i = u i) ∧ (∀ j ∈ B, y j = v j)
      then P x y else 0) = 1/(2:ℝ)^(A.card+B.card)

def wordGood (d b s : ℕ) : Prop :=
  ∀ P Q, wordOk d b P → wordOk d b Q →
    (∀ k, ∀ j ≤ s, wordMom d P k j = wordMom d Q k j) →
    |wordTri d P - wordTri d Q| ≤ 1/(2:ℝ)^b

def pull (d : ℕ) (P : MatrixFin d) : MatrixWord d := fun x y => P (words d x) (words d y)
def push (d : ℕ) (P : MatrixWord d) : MatrixFin d := fun x y => P ((words d).symm x) ((words d).symm y)

@[simp] lemma pull_push (d : ℕ) (P : MatrixWord d) : pull d (push d P) = P := by
  funext x y
  simp [pull,push]

lemma sum_words₂ (d : ℕ) (g : Fin (2^d) → Fin (2^d) → ℝ) :
    ∑ x, ∑ y, g (words d x) (words d y) = ∑ x, ∑ y, g x y := by
  calc
    _ = ∑ x, ∑ y, g (words d x) y := Finset.sum_congr rfl
      (fun x _ => (words d).sum_comp (g (words d x)))
    _ = _ := (words d).sum_comp (fun x => ∑ y, g x y)

lemma tri_pull (d : ℕ) (P : MatrixFin d) : wordTri d (pull d P) = tri d P :=
  sum_words₂ d (fun x y => if x.val+y.val < 2^d then P x y else 0)

lemma mom_pull (d : ℕ) (P : MatrixFin d) (k : ℤ) (j : ℕ) :
    wordMom d (pull d P) k j = mom d P k j :=
  sum_words₂ d (fun x y => if (x.val:ℤ)-y.val=k then P x y *
    (((x.val:ℝ)+y.val)/(2*(2:ℝ)^d))^j else 0)

lemma box_pull (d : ℕ) (P : MatrixFin d) (A B : Finset (Fin d)) (u v : Fin d → Bool) :
    (∑ x, ∑ y, if (∀ i ∈ A, x i = u i) ∧ (∀ j ∈ B, y j = v j)
      then pull d P x y else 0) =
    (∑ x : Fin (2^d), ∑ y : Fin (2^d),
       if (∀ i ∈ A, x.val.testBit i.val = u i) ∧ (∀ j ∈ B, y.val.testBit j.val = v j)
       then P x y else 0) := by
  let g (x y : Fin (2^d)) : ℝ := if (∀ i ∈ A, x.val.testBit i.val = u i) ∧
      (∀ j ∈ B, y.val.testBit j.val = v j) then P x y else 0
  calc
    _ = ∑ x, ∑ y, g (words d x) (words d y) := by simp only [g, words_bit, pull]
    _ = _ := sum_words₂ d g

lemma ok_pull (d b : ℕ) (P : MatrixFin d) : wordOk d b (pull d P) ↔ intOk d b P := by
  constructor
  · rintro ⟨hb,hm,hbnd⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      simpa [pull] using hb ((words d).symm x) ((words d).symm y)
    · intro x
      have h := hm ((words d).symm x)
      simp only [pull, Equiv.apply_symm_apply] at h
      exact ⟨((words d).sum_comp (P x)).symm.trans h.1,
        ((words d).sum_comp (fun y => P y x)).symm.trans h.2⟩
    · intro A B h u v
      rw [← box_pull]
      exact hbnd A B h u v
  · rintro ⟨hb,hm,hbnd⟩
    refine ⟨fun x y => hb _ _, ?_, ?_⟩
    · intro x
      have h := hm (words d x)
      exact ⟨((words d).sum_comp (P (words d x))).trans h.1,
        ((words d).sum_comp (fun y => P y (words d x))).trans h.2⟩
    · intro A B h u v
      rw [box_pull]
      exact hbnd A B h u v

theorem good_transfer (d b s : ℕ) : wordGood d b s ↔ intGood d b s := by
  constructor
  · intro h P Q hp hq hm
    have hh := h (pull d P) (pull d Q) ((ok_pull d b P).2 hp) ((ok_pull d b Q).2 hq)
      (fun k j hj => by simpa only [mom_pull] using hm k j hj)
    simpa only [tri_pull] using hh
  · intro h P Q hp hq hm
    have hp' : intOk d b (push d P) := (ok_pull d b _).1 (by simpa only [pull_push] using hp)
    have hq' : intOk d b (push d Q) := (ok_pull d b _).1 (by simpa only [pull_push] using hq)
    have hh := h (push d P) (push d Q) hp' hq' (fun k j hj => by
      rw [← mom_pull d (push d P), ← mom_pull d (push d Q), pull_push, pull_push]
      exact hm k j hj)
    simpa only [← tri_pull d (push d P), ← tri_pull d (push d Q), pull_push] using hh

lemma card_fixed (d : ℕ) (A : Finset (Fin d)) (u : Fin d → Bool) :
    ((Finset.univ : Finset (Fin d → Bool)).filter (fun x => ∀ i ∈ A, x i = u i)).card =
      2^(d-A.card) := by
  classical
  let p : (Fin d → Bool) → Prop := fun x => ∀ i ∈ A, x i = u i
  let B : Finset (Fin d) := Aᶜ
  let e : {x // p x} ≃ (↥B → Bool) :=
    { toFun := fun x i => x.val i.val
      invFun := fun f => ⟨fun i => if h : i ∈ A then u i else f ⟨i, by simpa [B] using h⟩,
        by intro i hi; simp [hi]⟩
      left_inv := by
        intro x
        ext i
        by_cases hi : i ∈ A
        · simpa [hi] using (x.property i hi).symm
        · simp [hi]
      right_inv := by
        intro f
        funext i
        have hi : i.val ∉ A := Finset.mem_compl.mp (show i.val ∈ Aᶜ from i.property)
        simp [hi] }
  have h := Fintype.card_congr e
  rw [Fintype.card_subtype p, Fintype.card_fun] at h
  simpa [B, p, Finset.card_compl] using h

end
end X10

