import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SquareRatioCoefficient
import Mathlib.Data.Fintype.EquivFin
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WordTransferArrays
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.GroupedPhaseFactorization

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/GraphCopySchedule.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

universe u

def CopyScheduleVertex (I : Type u) : ℕ → Type u
  | 0 => I
  | n + 1 => (Bool × CopyScheduleVertex I n) ⊕ CopyScheduleVertex I n

noncomputable def copyScheduleOutside {I : Type*} : (n : ℕ) → I → CopyScheduleVertex I n
  | 0, i => i
  | n + 1, i => Sum.inr (copyScheduleOutside n i)

noncomputable def copySchedulePositive {I : Type*} : (n : ℕ) → I → CopyScheduleVertex I n
  | 0, i => i
  | n + 1, i => Sum.inl (true, copySchedulePositive n i)

noncomputable def copySchedulePath {I : Type*} :
    (n : ℕ) → (Fin n → Bool) → I → CopyScheduleVertex I n
  | 0, _, i => i
  | n + 1, t, i => Sum.inl (t (Fin.last n), copySchedulePath n (fun j => t j.castSucc) i)


noncomputable def copyScheduleAnchor {I : Type*} :
    (n : ℕ) → ℕ → Bool → I → CopyScheduleVertex I n
  | 0, _, _, i => i
  | n + 1, j, b, i =>
      if j = n then Sum.inl (b, copyScheduleOutside n i)
      else Sum.inr (copyScheduleAnchor n j b i)

theorem copyScheduleAnchor_new {I : Type*} (n : ℕ) (b : Bool) (i : I) :
    copyScheduleAnchor (n + 1) n b i = Sum.inl (b, copyScheduleOutside n i) := by
  change (if n = n then (Sum.inl (b, copyScheduleOutside n i) :
    (Bool × CopyScheduleVertex I n) ⊕ CopyScheduleVertex I n)
    else Sum.inr (copyScheduleAnchor n n b i)) = _
  exact ite_eq_left rfl

theorem copyScheduleAnchor_old {I : Type*} (n j : ℕ) (b : Bool) (i : I) (hj : j ≠ n) :
    copyScheduleAnchor (n + 1) j b i = Sum.inr (copyScheduleAnchor n j b i) := by
  change (if j = n then (Sum.inl (b, copyScheduleOutside n i) :
    (Bool × CopyScheduleVertex I n) ⊕ CopyScheduleVertex I n)
    else Sum.inr (copyScheduleAnchor n j b i)) = _
  exact ite_eq_right hj


def copySchedulePredecessor {I : Type*} {n : ℕ} (p : CopyScheduleVertex I n) :
    Option (CopyScheduleVertex I n ⊕ CopyScheduleVertex I n) → CopyScheduleVertex I n
  | none => p
  | some (.inl i) => i
  | some (.inr i) => i

noncomputable def copyScheduleGraph {I : Type*} (g : I → I → ℤ) (pivot : ℕ → I) :
    (n : ℕ) → CopyScheduleVertex I n → CopyScheduleVertex I n → ℤ
  | 0 => g
  | n + 1 => transferredGraph (fun i j =>
      copyScheduleGraph g pivot n
        (copySchedulePredecessor (copySchedulePositive n (pivot n)) i)
        (copySchedulePredecessor (copySchedulePositive n (pivot n)) j))

@[simp] theorem copySchedulePath_snoc {I : Type*} {n : ℕ}
    (t : Fin n → Bool) (b : Bool) (i : I) :
    copySchedulePath (n + 1) (Fin.snoc t b) i =
      Sum.inl (b, copySchedulePath n t i) := by
  simp only [copySchedulePath, Fin.snoc_last, Fin.snoc_castSucc]
  rfl

@[simp] theorem copyScheduleGraph_outside_copy {I : Type*}
    (g : I → I → ℤ) (pivot : ℕ → I) (n : ℕ)
    (a i : CopyScheduleVertex I n) (b : Bool) :
    copyScheduleGraph g pivot (n + 1) (.inr a) (.inl (b, i)) =
      transferCopySign b * copyScheduleGraph g pivot n a i := rfl

@[simp] theorem copyScheduleGraph_copy_outside {I : Type*}
    (g : I → I → ℤ) (pivot : ℕ → I) (n : ℕ)
    (i a : CopyScheduleVertex I n) (b : Bool) :
    copyScheduleGraph g pivot (n + 1) (.inl (b, i)) (.inr a) =
      transferCopySign b * copyScheduleGraph g pivot n i a := rfl

@[simp] theorem copyScheduleGraph_copy_copy {I : Type*}
    (g : I → I → ℤ) (pivot : ℕ → I) (n : ℕ)
    (i j : CopyScheduleVertex I n) (b c : Bool) :
    copyScheduleGraph g pivot (n + 1) (.inl (b, i)) (.inl (c, j)) =
      if b = c then transferCopySign b * copyScheduleGraph g pivot n i j
      else transferCopySign b * copyScheduleGraph g pivot n i
        (copySchedulePositive n (pivot n)) := rfl

theorem copyScheduleGraph_diagonal {I : Type*} (g : I → I → ℤ) (pivot : ℕ → I)
    (hg : ∀ i, g i i = 0) (n : ℕ) : ∀ i, copyScheduleGraph g pivot n i i = 0 := by
  induction n with
  | zero => exact hg
  | succ n ih =>
    apply transferredGraph_diagonal
    intro i
    exact ih _


theorem copyScheduleGraph_fresh_to_path {I : Type*}
    (g : I → I → ℤ) (pivot : ℕ → I) (n : ℕ) (a i : I) (t : Fin n → Bool) :
    copyScheduleGraph g pivot n (copyScheduleOutside n a) (copySchedulePath n t i) =
      finalCopyParity t * g a i := by
  induction n with
  | zero => simp [copyScheduleGraph, copyScheduleOutside, copySchedulePath, finalCopyParity, copyPathParity]
  | succ n ih =>
    change transferCopySign (t (Fin.last n)) *
      copyScheduleGraph g pivot n (copyScheduleOutside n a)
        (copySchedulePath n (fun j => t j.castSucc) i) = _
    rw [ih]
    have ht : Fin.snoc (fun j => t j.castSucc) (t (Fin.last n)) = t := by
      ext j
      refine Fin.lastCases ?_ (fun k => ?_) j <;> simp
    rw [← ht, finalCopyParity_snoc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_assoc]

theorem copyScheduleGraph_fresh_to_positive {I : Type*}
    (g : I → I → ℤ) (pivot : ℕ → I) (n : ℕ) (a i : I) :
    copyScheduleGraph g pivot n (copyScheduleOutside n a) (copySchedulePositive n i) = g a i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change transferCopySign true *
      copyScheduleGraph g pivot n (copyScheduleOutside n a) (copySchedulePositive n i) = _
    simpa [transferCopySign] using ih


theorem copyScheduleGraph_path_to_positive {I : Type*}
    (g : I → I → ℤ) (pivot : ℕ → I) (n : ℕ) (i a : I)
    (hp : ∀ k < n, g i (pivot k) = 1) (ha : g i a = 1) (t : Fin n → Bool) :
    copyScheduleGraph g pivot n (copySchedulePath n t i) (copySchedulePositive n a) =
      finalCopyParity t := by
  induction n generalizing a with
  | zero => simpa [copyScheduleGraph, copySchedulePath, copySchedulePositive, finalCopyParity, copyPathParity] using ha
  | succ n ih =>
    change (if t (Fin.last n) = true then
      transferCopySign (t (Fin.last n)) * copyScheduleGraph g pivot n
        (copySchedulePath n (fun j => t j.castSucc) i) (copySchedulePositive n a)
      else transferCopySign (t (Fin.last n)) * copyScheduleGraph g pivot n
        (copySchedulePath n (fun j => t j.castSucc) i) (copySchedulePositive n (pivot n))) = _
    have hprev : ∀ k < n, g i (pivot k) = 1 := fun k hk => hp k (by omega)
    rw [ih a hprev ha, ih (pivot n) hprev (hp n (by omega))]
    split_ifs <;>
      have ht : Fin.snoc (fun j => t j.castSucc) (t (Fin.last n)) = t := by
        ext j
        refine Fin.lastCases ?_ (fun k => ?_) j <;> simp
    all_goals rw [← ht, finalCopyParity_snoc]; simp

theorem copyScheduleGraph_path_to_fresh {I : Type*}
    (g : I → I → ℤ) (pivot : ℕ → I) (n : ℕ) (i a : I)
    (ha : g i a = 1) (t : Fin n → Bool) :
    copyScheduleGraph g pivot n (copySchedulePath n t i) (copyScheduleOutside n a) =
      finalCopyParity t := by
  induction n with
  | zero => simpa [copyScheduleGraph, copySchedulePath, copyScheduleOutside, finalCopyParity, copyPathParity] using ha
  | succ n ih =>
    change transferCopySign (t (Fin.last n)) * copyScheduleGraph g pivot n
      (copySchedulePath n (fun j => t j.castSucc) i) (copyScheduleOutside n a) = _
    rw [ih]
    have ht : Fin.snoc (fun j => t j.castSucc) (t (Fin.last n)) = t := by
      ext j
      refine Fin.lastCases ?_ (fun k => ?_) j <;> simp
    rw [← ht, finalCopyParity_snoc]
    simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/CopyScheduleSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

inductive CopyScheduleRole where
  | word
  | pivot (step : ℕ)
  | anchor (step : ℕ)
  | outside
  deriving DecidableEq

namespace CopyScheduleRole

def copiedAt (j : ℕ) : CopyScheduleRole → Bool
  | .word => true
  | .pivot k => decide (j < k)
  | .anchor k => decide (j = k)
  | .outside => false

def erasedAt (j : ℕ) : CopyScheduleRole → Bool
  | .pivot k => decide (j = k)
  | _ => false

def afterCopy (b : Bool) : CopyScheduleRole → CopyScheduleRole
  | .word => .word
  | .pivot k => if b then .pivot k else .outside
  | _ => .outside

end CopyScheduleRole

def copyScheduleRole {I : Type*} (role : I → CopyScheduleRole) :
    (n : ℕ) → CopyScheduleVertex I n → CopyScheduleRole
  | 0, i => role i
  | n + 1, .inl (b, i) => (copyScheduleRole role n i).afterCopy b
  | n + 1, .inr i => copyScheduleRole role n i


def CopyScheduleSurvives {I : Type*} (role : I → CopyScheduleRole) :
    (n : ℕ) → CopyScheduleVertex I n → Prop
  | 0, _ => True
  | n + 1, .inl (_, i) => CopyScheduleSurvives role n i ∧
      (copyScheduleRole role n i).copiedAt n = true
  | n + 1, .inr i => CopyScheduleSurvives role n i ∧
      (copyScheduleRole role n i).copiedAt n = false ∧
      (copyScheduleRole role n i).erasedAt n = false

abbrev CopyScheduleH {I : Type*} (role : I → CopyScheduleRole) (n : ℕ) :=
  {i : CopyScheduleVertex I n // CopyScheduleSurvives role n i ∧
    (copyScheduleRole role n i).copiedAt n = true}

abbrev CopyScheduleY {I : Type*} (role : I → CopyScheduleRole) (n : ℕ) :=
  {i : CopyScheduleVertex I n // CopyScheduleSurvives role n i ∧
    (copyScheduleRole role n i).copiedAt n = false ∧
    (copyScheduleRole role n i).erasedAt n = false}

def copyScheduleSurvivorEquiv {I : Type*} (role : I → CopyScheduleRole) (n : ℕ) :
    {i : CopyScheduleVertex I (n + 1) // CopyScheduleSurvives role (n + 1) i} ≃
      (Bool × CopyScheduleH role n) ⊕ CopyScheduleY role n where
  toFun i := match i with
    | ⟨.inl (b, j), h⟩ => .inl (b, ⟨j, h⟩)
    | ⟨.inr j, h⟩ => .inr ⟨j, h⟩
  invFun i := match i with
    | .inl (b, j) => ⟨.inl (b, j.val), j.property⟩
    | .inr j => ⟨.inr j.val, j.property⟩
  left_inv i := by
    rcases i with ⟨i, hi⟩
    cases i with
    | inl p => rcases p with ⟨b, j⟩; rfl
    | inr j => rfl
  right_inv i := by
    cases i with
    | inl p => rcases p with ⟨b, j⟩; rfl
    | inr j => rfl

theorem copyScheduleRole_path {I : Type*} (role : I → CopyScheduleRole)
    (i : I) (hi : role i = .word) (n : ℕ) (t : Fin n → Bool) :
    copyScheduleRole role n (copySchedulePath n t i) = .word := by
  induction n with
  | zero => exact hi
  | succ n ih =>
    change (copyScheduleRole role n (copySchedulePath n (fun k => t k.castSucc) i)).afterCopy _ = _
    rw [ih]
    rfl

theorem copyScheduleSurvives_path {I : Type*} (role : I → CopyScheduleRole)
    (i : I) (hi : role i = .word) (n : ℕ) (t : Fin n → Bool) :
    CopyScheduleSurvives role n (copySchedulePath n t i) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    change CopyScheduleSurvives role n (copySchedulePath n (fun k => t k.castSucc) i) ∧ _
    exact ⟨ih _, by rw [copyScheduleRole_path role i hi]; rfl⟩

theorem copyScheduleRole_positive {I : Type*} (role : I → CopyScheduleRole)
    (i : I) (k : ℕ) (hi : role i = .pivot k) (n : ℕ) :
    copyScheduleRole role n (copySchedulePositive n i) = .pivot k := by
  induction n with
  | zero => exact hi
  | succ n ih =>
    change (copyScheduleRole role n (copySchedulePositive n i)).afterCopy true = _
    rw [ih]
    rfl

theorem copyScheduleSurvives_positive {I : Type*} (role : I → CopyScheduleRole)
    (i : I) (k : ℕ) (hi : role i = .pivot k) (n : ℕ) (hn : n ≤ k) :
    CopyScheduleSurvives role n (copySchedulePositive n i) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    change CopyScheduleSurvives role n (copySchedulePositive n i) ∧ _
    refine ⟨ih (by omega), ?_⟩
    rw [copyScheduleRole_positive role i k hi]
    simpa [CopyScheduleRole.copiedAt] using (show n < k by omega)

@[simp] theorem copyScheduleRole_outside {I : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (i : I) : copyScheduleRole role n (copyScheduleOutside n i) = role i := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem copyScheduleSurvives_reserved {I : Type*} (role : I → CopyScheduleRole)
    (i : I) (k : ℕ) (hi : role i = .anchor k) (n : ℕ) (hn : n ≤ k) :
    CopyScheduleSurvives role n (copyScheduleOutside n i) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    change CopyScheduleSurvives role n (copyScheduleOutside n i) ∧ _
    refine ⟨ih (by omega), ?_⟩
    rw [copyScheduleRole_outside, hi]
    simp [CopyScheduleRole.copiedAt, CopyScheduleRole.erasedAt, show n ≠ k by omega]

theorem copyScheduleRole_anchor {I : Type*} (role : I → CopyScheduleRole)
    (i : I) (k : ℕ) (hi : role i = .anchor k) (n : ℕ) (hn : k < n) (b : Bool) :
    copyScheduleRole role n (copyScheduleAnchor n k b i) = .outside := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hk : k = n
    · subst k
      have he : copyScheduleAnchor (n + 1) n b i = .inl (b, copyScheduleOutside n i) := copyScheduleAnchor_new n b i
      rw [he]
      change (copyScheduleRole role n (copyScheduleOutside n i)).afterCopy b = _
      rw [copyScheduleRole_outside, hi]
      rfl
    · have he : copyScheduleAnchor (n + 1) k b i = .inr (copyScheduleAnchor n k b i) := copyScheduleAnchor_old n k b i hk
      rw [he]
      exact ih (by omega)

theorem copyScheduleSurvives_anchor {I : Type*} (role : I → CopyScheduleRole)
    (i : I) (k : ℕ) (hi : role i = .anchor k) (n : ℕ) (hn : k < n) (b : Bool) :
    CopyScheduleSurvives role n (copyScheduleAnchor n k b i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hk : k = n
    · subst k
      have he : copyScheduleAnchor (n + 1) n b i = .inl (b, copyScheduleOutside n i) := copyScheduleAnchor_new n b i
      rw [he]
      change CopyScheduleSurvives role n (copyScheduleOutside n i) ∧ _
      refine ⟨copyScheduleSurvives_reserved role i n hi n le_rfl, ?_⟩
      rw [copyScheduleRole_outside, hi]
      simp [CopyScheduleRole.copiedAt]
    · have he : copyScheduleAnchor (n + 1) k b i = .inr (copyScheduleAnchor n k b i) := copyScheduleAnchor_old n k b i hk
      rw [he]
      change CopyScheduleSurvives role n (copyScheduleAnchor n k b i) ∧ _
      refine ⟨ih (by omega), ?_⟩
      rw [copyScheduleRole_anchor role i k hi n (by omega)]
      exact ⟨rfl, rfl⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduleWordSlots.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

noncomputable instance copyScheduleVertexFintype {I : Type*} [Fintype I] (n : ℕ) :
    Fintype (CopyScheduleVertex I n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype I)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype ((Bool × CopyScheduleVertex I n) ⊕ CopyScheduleVertex I n))

theorem copySchedulePath_injective {I : Type*} (n : ℕ) :
    Function.Injective (fun x : (Fin n → Bool) × I => copySchedulePath n x.1 x.2) := by
  induction n with
  | zero =>
    intro x y h
    apply Prod.ext
    · exact Subsingleton.elim _ _
    · exact h
  | succ n ih =>
    rintro ⟨t, i⟩ ⟨u, j⟩ h
    change Sum.inl (t (Fin.last n), copySchedulePath n (fun k => t k.castSucc) i) =
      Sum.inl (u (Fin.last n), copySchedulePath n (fun k => u k.castSucc) j) at h
    have he := Prod.mk.inj (Sum.inl.inj h)
    have hp : ((fun k : Fin n => t k.castSucc), i) = ((fun k : Fin n => u k.castSucc), j) := ih he.2
    apply Prod.ext
    · funext k
      refine Fin.lastCases he.1 (fun a => ?_) k
      exact congrFun (congrArg Prod.fst hp) a
    · exact congrArg (fun z : (Fin n → Bool) × I => z.2) hp

theorem surviving_word_is_path {I : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (v : CopyScheduleVertex I n)
    (hv : CopyScheduleSurvives role n v) (hw : copyScheduleRole role n v = .word) :
    ∃ (t : Fin n → Bool) (i : I), role i = .word ∧ v = copySchedulePath n t i := by
  induction n with
  | zero => exact ⟨fun j => Fin.elim0 j, v, hw, rfl⟩
  | succ n ih =>
    cases v with
    | inl q =>
      rcases q with ⟨b, v⟩
      change CopyScheduleSurvives role n v ∧ _ at hv
      change (copyScheduleRole role n v).afterCopy b = .word at hw
      have hrole : copyScheduleRole role n v = .word := by
        cases hr : copyScheduleRole role n v <;>
          cases b <;> simp_all [CopyScheduleRole.afterCopy]
      obtain ⟨t, i, hi, rfl⟩ := ih v hv.1 hrole
      exact ⟨Fin.snoc t b, i, hi, (copySchedulePath_snoc t b i).symm⟩
    | inr v =>
      change CopyScheduleSurvives role n v ∧ _ ∧ _ at hv
      change copyScheduleRole role n v = .word at hw
      have hc := hv.2.1
      rw [hw] at hc
      cases hc

abbrev SurvivingWordSlot {I : Type*} (role : I → CopyScheduleRole) (n : ℕ) :=
  {v : CopyScheduleVertex I n // CopyScheduleSurvives role n v ∧ copyScheduleRole role n v = .word}

noncomputable def survivingWordEquiv {I : Type*} (role : I → CopyScheduleRole) (n : ℕ) :
    ((Fin n → Bool) × {i : I // role i = .word}) ≃ SurvivingWordSlot role n :=
  Equiv.ofBijective (fun x => ⟨copySchedulePath n x.1 x.2.val,
    copyScheduleSurvives_path role x.2.val x.2.property n x.1,
    copyScheduleRole_path role x.2.val x.2.property n x.1⟩) (by
      constructor
      · intro x y h
        have he : (x.1, x.2.val) = (y.1, y.2.val) :=
          copySchedulePath_injective n (congrArg Subtype.val h)
        refine Prod.ext ?_ ?_
        · exact congrArg (fun z : (Fin n → Bool) × I => z.1) he
        · exact Subtype.ext (congrArg (fun z : (Fin n → Bool) × I => z.2) he)
      · intro v
        obtain ⟨t, i, hi, he⟩ := surviving_word_is_path role n v.val v.property.1 v.property.2
        exact ⟨(t, ⟨i, hi⟩), Subtype.ext he.symm⟩)


theorem surviving_word_card {I : Type*} [Fintype I] (role : I → CopyScheduleRole)
    (n : ℕ) :
    Nat.card (SurvivingWordSlot role n) =
      2 ^ n * Nat.card {i : I // role i = .word} := by
  classical
  calc
    _ = Nat.card ((Fin n → Bool) × {i : I // role i = .word}) :=
      (Nat.card_congr (survivingWordEquiv role n)).symm
    _ = _ := by simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SchedulePivotSlots.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem CopyScheduleRole.afterCopy_eq_pivot (r : CopyScheduleRole) (b : Bool) (k : ℕ) :
    r.afterCopy b = .pivot k ↔ b = true ∧ r = .pivot k := by
  cases r <;> cases b <;> simp [afterCopy]

theorem copySchedulePositive_injective {I : Type*} (n : ℕ) :
    Function.Injective (copySchedulePositive (I := I) n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih =>
    intro i j h
    exact ih (Prod.mk.inj (Sum.inl.inj h)).2


theorem surviving_pivot_is_positive {I : Type*} (role : I → CopyScheduleRole)
    (n k : ℕ) (v : CopyScheduleVertex I n)
    (hv : CopyScheduleSurvives role n v) (hw : copyScheduleRole role n v = .pivot k) :
    n ≤ k ∧ ∃ i : I, role i = .pivot k ∧ v = copySchedulePositive n i := by
  induction n with
  | zero => exact ⟨Nat.zero_le _, v, hw, rfl⟩
  | succ n ih =>
    cases v with
    | inl q =>
      rcases q with ⟨b, v⟩
      change CopyScheduleSurvives role n v ∧ _ at hv
      change (copyScheduleRole role n v).afterCopy b = .pivot k at hw
      obtain ⟨rfl, hrole⟩ := (CopyScheduleRole.afterCopy_eq_pivot _ b k).mp hw
      have hnk : n < k := by
        have hc := hv.2
        rw [hrole] at hc
        simpa [CopyScheduleRole.copiedAt] using hc
      obtain ⟨_, i, hi, rfl⟩ := ih v hv.1 hrole
      exact ⟨by omega, i, hi, rfl⟩
    | inr v =>
      change CopyScheduleSurvives role n v ∧ _ ∧ _ at hv
      change copyScheduleRole role n v = .pivot k at hw
      obtain ⟨hnk, _⟩ := ih v hv.1 hw
      have hc := hv.2.1
      have he := hv.2.2
      rw [hw] at hc he
      have hnlt : ¬n < k := by simpa [CopyScheduleRole.copiedAt] using hc
      have hnne : n ≠ k := by simpa [CopyScheduleRole.erasedAt] using he
      omega

abbrev SurvivingPivotSlot {I : Type*} (role : I → CopyScheduleRole) (n k : ℕ) :=
  {v : CopyScheduleVertex I n // CopyScheduleSurvives role n v ∧ copyScheduleRole role n v = .pivot k}

noncomputable def survivingPivotEquiv {I : Type*} (role : I → CopyScheduleRole)
    (n k : ℕ) (hn : n ≤ k) :
    {i : I // role i = .pivot k} ≃ SurvivingPivotSlot role n k :=
  Equiv.ofBijective (fun i => ⟨copySchedulePositive n i.val,
    copyScheduleSurvives_positive role i.val k i.property n hn,
    copyScheduleRole_positive role i.val k i.property n⟩) (by
      constructor
      · intro i j h
        apply Subtype.ext
        exact copySchedulePositive_injective n (congrArg Subtype.val h)
      · intro v
        obtain ⟨_, i, hi, he⟩ := surviving_pivot_is_positive role n k v.val v.property.1 v.property.2
        exact ⟨⟨i, hi⟩, Subtype.ext he.symm⟩)

theorem surviving_pivot_card {I : Type*} [Fintype I] (role : I → CopyScheduleRole)
    (n k : ℕ) (hn : n ≤ k) :
    Nat.card (SurvivingPivotSlot role n k) = Nat.card {i : I // role i = .pivot k} := by
  classical
  exact (Nat.card_congr (survivingPivotEquiv role n k hn)).symm


theorem unique_active_pivot_atom {I : Type*} (role : I → CopyScheduleRole)
    (k : ℕ) (p : I) (hp : role p = .pivot k)
    (hunique : ∀ i, role i = .pivot k → i = p) :
    ∃! v : CopyScheduleVertex I k,
      CopyScheduleSurvives role k v ∧ copyScheduleRole role k v = .pivot k := by
  refine ⟨copySchedulePositive k p,
    ⟨copyScheduleSurvives_positive role p k hp k le_rfl,
      copyScheduleRole_positive role p k hp k⟩, ?_⟩
  intro v hv
  obtain ⟨_, i, hi, he⟩ := surviving_pivot_is_positive role k k v hv.1 hv.2
  simpa only [hunique i hi] using he

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ReverseCopyMap.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

abbrev CopyScheduleAtoms {I : Type*} (role : I → CopyScheduleRole) (n : ℕ) :=
  {i : CopyScheduleVertex I n // CopyScheduleSurvives role n i}


noncomputable def reverseCopyLabelMap {I σ : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (b : Bool) (pivot : σ) (current : CopyScheduleAtoms role (n + 1) → σ)
    (i : CopyScheduleAtoms role n) : σ :=
  if hc : (copyScheduleRole role n i.val).copiedAt n = true then
    current ⟨.inl (b, i.val), i.property, hc⟩
  else if he : (copyScheduleRole role n i.val).erasedAt n = true then pivot
  else current ⟨.inr i.val, i.property, Bool.eq_false_iff.mpr hc, Bool.eq_false_iff.mpr he⟩

theorem reverseCopyLabelMap_copied {I σ : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (b : Bool) (pivot : σ) (current : CopyScheduleAtoms role (n + 1) → σ)
    (i : CopyScheduleH role n) :
    reverseCopyLabelMap role n b pivot current ⟨i.val, i.property.1⟩ =
      current ⟨.inl (b, i.val), i.property⟩ := by
  simp only [reverseCopyLabelMap, i.property.2, dite_true]

theorem reverseCopyLabelMap_retained {I σ : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (b : Bool) (pivot : σ) (current : CopyScheduleAtoms role (n + 1) → σ)
    (i : CopyScheduleY role n) :
    reverseCopyLabelMap role n b pivot current ⟨i.val, i.property.1⟩ =
      current ⟨.inr i.val, i.property⟩ := by
  simp only [reverseCopyLabelMap, i.property.2.1, Bool.false_eq_true, dite_false, i.property.2.2]

theorem reverseCopyLabelMap_erased {I σ : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (b : Bool) (pivot : σ) (current : CopyScheduleAtoms role (n + 1) → σ)
    (i : CopyScheduleAtoms role n) (hi : copyScheduleRole role n i.val = .pivot n) :
    reverseCopyLabelMap role n b pivot current i = pivot := by
  simp [reverseCopyLabelMap, hi, CopyScheduleRole.copiedAt, CopyScheduleRole.erasedAt]


theorem reverseCopyLabelMap_unique_pivot {I σ : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (b : Bool) (pivot : σ) (current : CopyScheduleAtoms role (n + 1) → σ)
    (p : I) (hp : role p = .pivot n) (hunique : ∀ i, role i = .pivot n → i = p) :
    ∃! i : CopyScheduleAtoms role n,
      copyScheduleRole role n i.val = .pivot n ∧ reverseCopyLabelMap role n b pivot current i = pivot := by
  let i : CopyScheduleAtoms role n := ⟨copySchedulePositive n p,
    copyScheduleSurvives_positive role p n hp n le_rfl⟩
  have hi : copyScheduleRole role n i.val = .pivot n := copyScheduleRole_positive role p n hp n
  refine ⟨i, ⟨hi, reverseCopyLabelMap_erased role n b pivot current i hi⟩, ?_⟩
  intro j hj
  apply Subtype.ext
  obtain ⟨_, q, hq, hval⟩ := surviving_pivot_is_positive role n n j.val j.property hj.1
  simpa only [hunique q hq] using hval

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledWordTemplate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def scheduledHWord {I σ : Type*} [Fintype I] (role : I → CopyScheduleRole)
    (n : ℕ) (b : Bool) (current : CopyScheduleAtoms role (n + 1) → σ) : List σ :=
  (Finset.univ.toList : List (CopyScheduleH role n)).map fun i =>
    current ⟨.inl (b, i.val), i.property⟩


noncomputable def scheduledWordTemplate {I σ : Type*} [Fintype I] (role : I → CopyScheduleRole)
    (address : ℕ → List Bool → σ) (childBound pivotBound : ℕ → ℕ) :
    (n : ℕ) → List Bool → (CopyScheduleAtoms role n → σ) → WordTransferTemplate σ n
  | 0, _, current => .leaf ((Finset.univ.toList : List (CopyScheduleAtoms role 0)).map current)
  | n + 1, path, current =>
      .node ⟨address n path, scheduledHWord role n true current,
        scheduledHWord role n false current, childBound n, pivotBound n⟩
        (scheduledWordTemplate role address childBound pivotBound n (true :: path)
          (reverseCopyLabelMap role n true (address n path) current))
        (scheduledWordTemplate role address childBound pivotBound n (false :: path)
          (reverseCopyLabelMap role n false (address n path) current))

theorem scheduledHWord_length {I σ : Type*} [Fintype I] (role : I → CopyScheduleRole)
    (n : ℕ) (b : Bool) (current : CopyScheduleAtoms role (n + 1) → σ) :
    (scheduledHWord role n b current).length = Fintype.card (CopyScheduleH role n) := by
  simp only [scheduledHWord, List.length_map, Finset.length_toList, Finset.card_univ]


theorem scheduledWordTemplate_words_bounded {I σ : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (address : ℕ → List Bool → σ)
    (childBound pivotBound : ℕ → ℕ) (n : ℕ) (B : ℕ)
    (hbase : Fintype.card (CopyScheduleAtoms role 0) + 1 ≤ B)
    (hH : ∀ j < n, 2 * Fintype.card (CopyScheduleH role j) + 4 ≤ B)
    (path : List Bool) (current : CopyScheduleAtoms role n → σ) :
    (scheduledWordTemplate role address childBound pivotBound n path current).WordsBounded B := by
  induction n generalizing path with
  | zero =>
    simpa only [scheduledWordTemplate, WordTransferTemplate.WordsBounded,
      List.length_map, Finset.length_toList, Finset.card_univ] using hbase
  | succ n ih =>
    change _ ∧ _ ∧ _
    refine ⟨?_, ih (fun j hj => hH j (by omega)) _ _, ih (fun j hj => hH j (by omega)) _ _⟩
    simp only [scheduledHWord_length]
    have hh := hH n (by omega)
    omega

theorem scheduledHWord_product {I σ : Type*} [Fintype I] (role : I → CopyScheduleRole)
    (n : ℕ) (b : Bool) (current : CopyScheduleAtoms role (n + 1) → σ) (x : σ → ℕ) :
    ((scheduledHWord role n b current).map x).prod =
      ∏ i : CopyScheduleH role n, x (current ⟨.inl (b, i.val), i.property⟩) := by
  simp only [scheduledHWord, List.map_map, Function.comp_def]
  exact Finset.prod_map_toList _ _


theorem scheduledWordTemplate_products {I σ : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (address : ℕ → List Bool → σ)
    (childBound pivotBound : ℕ → ℕ) (n : ℕ) (path : List Bool)
    (current : CopyScheduleAtoms role (n + 1) → σ) (x : σ → ℕ) :
    wordTransferLeft ((scheduledWordTemplate role address childBound pivotBound (n + 1) path current).state x) =
      (∏ i : CopyScheduleH role n, x (current ⟨.inl (true, i.val), i.property⟩)) ∧
    wordTransferRight ((scheduledWordTemplate role address childBound pivotBound (n + 1) path current).state x) =
      (∏ i : CopyScheduleH role n, x (current ⟨.inl (false, i.val), i.property⟩)) :=
  ⟨scheduledHWord_product role n true current x, scheduledHWord_product role n false current x⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledTemplateBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

theorem copyScheduleVertex_card {I : Type*} [Fintype I] (n : ℕ) :
    Fintype.card (CopyScheduleVertex I n) = 3 ^ n * Fintype.card I := by
  induction n with
  | zero =>
    simp only [pow_zero, one_mul]
    exact Fintype.card_congr (Equiv.refl I)
  | succ n ih =>
    change Fintype.card ((Bool × CopyScheduleVertex I n) ⊕ CopyScheduleVertex I n) = _
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, ih, pow_succ]
    ring

theorem copyScheduleAtoms_zero_card {I : Type*} [Fintype I] (role : I → CopyScheduleRole) :
    Fintype.card (CopyScheduleAtoms role 0) = Fintype.card I := by
  let e : CopyScheduleAtoms role 0 ≃ I :=
    ⟨Subtype.val, fun i => ⟨i, True.intro⟩, (by intro i; rfl), (by intro i; rfl)⟩
  exact Fintype.card_congr e

theorem copyScheduleH_card_le {I : Type*} [Fintype I] (role : I → CopyScheduleRole) (n : ℕ) :
    Fintype.card (CopyScheduleH role n) ≤ 3 ^ n * Fintype.card I := by
  rw [← copyScheduleVertex_card n]
  exact Fintype.card_subtype_le _

def scheduledTemplateWordBound (I : Type*) [Fintype I] (n : ℕ) : ℕ :=
  2 * 3 ^ n * Fintype.card I + 4

theorem scheduledTemplateWordBound_pos (I : Type*) [Fintype I] (n : ℕ) :
    1 ≤ scheduledTemplateWordBound I n := by
  unfold scheduledTemplateWordBound
  omega


theorem scheduledWordTemplate_size {I σ : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (address : ℕ → List Bool → σ)
    (childBound pivotBound : ℕ → ℕ) (n : ℕ)
    (path : List Bool) (current : CopyScheduleAtoms role n → σ) :
    (scheduledWordTemplate role address childBound pivotBound n path current).WordsBounded
      (scheduledTemplateWordBound I n) := by
  apply scheduledWordTemplate_words_bounded
  · rw [copyScheduleAtoms_zero_card]
    unfold scheduledTemplateWordBound
    have hp : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by omega)
    nlinarith
  · intro j hj
    have hcard := copyScheduleH_card_le role j
    have hpow : 3 ^ j ≤ 3 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    have hm := Nat.mul_le_mul_right (Fintype.card I) hpow
    unfold scheduledTemplateWordBound
    nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ExpandedScheduledTemplate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def expandedHWord {I σ : Type*} [Fintype I] (role : I → CopyScheduleRole)
    (n : ℕ) (b : Bool) (current : CopyScheduleAtoms role (n + 1) → List σ) : List σ :=
  (Finset.univ.toList : List (CopyScheduleH role n)).flatMap fun i =>
    current ⟨.inl (b, i.val), i.property⟩


noncomputable def expandedScheduledTemplate {I σ : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (address : ℕ → List Bool → σ) (childBound pivotBound : ℕ → ℕ) :
    (n : ℕ) → List Bool → (CopyScheduleAtoms role n → List σ) → WordTransferTemplate σ n
  | 0, _, current => .leaf ((Finset.univ.toList : List (CopyScheduleAtoms role 0)).flatMap current)
  | n + 1, path, current =>
      .node ⟨address n path, expandedHWord role n true current, expandedHWord role n false current,
        childBound n, pivotBound n⟩
        (expandedScheduledTemplate role address childBound pivotBound n (true :: path)
          (reverseCopyLabelMap role n true [address n path] current))
        (expandedScheduledTemplate role address childBound pivotBound n (false :: path)
          (reverseCopyLabelMap role n false [address n path] current))

theorem list_flatMap_length_bound {α β : Type*} (l : List α) (f : α → List β) (M : ℕ)
    (h : ∀ a ∈ l, (f a).length ≤ M) : (l.flatMap f).length ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have ha := h a (by simp)
    have hl := ih (fun b hb => h b (by simp [hb]))
    nlinarith

theorem reverseCopyLabelMap_list_length {I σ : Type*} (role : I → CopyScheduleRole)
    (n : ℕ) (b : Bool) (pivot : σ) (current : CopyScheduleAtoms role (n + 1) → List σ)
    (M : ℕ) (hM : 1 ≤ M) (hc : ∀ i, (current i).length ≤ M) :
    ∀ i, (reverseCopyLabelMap role n b [pivot] current i).length ≤ M := by
  intro i
  unfold reverseCopyLabelMap
  split_ifs
  · exact hc _
  · exact hM
  · exact hc _

theorem expandedHWord_length {I σ : Type*} [Fintype I] (role : I → CopyScheduleRole)
    (n : ℕ) (b : Bool) (current : CopyScheduleAtoms role (n + 1) → List σ)
    (M : ℕ) (hc : ∀ i, (current i).length ≤ M) :
    (expandedHWord role n b current).length ≤ Fintype.card (CopyScheduleH role n) * M := by
  simpa only [expandedHWord, Finset.length_toList, Finset.card_univ] using
    list_flatMap_length_bound (Finset.univ.toList : List (CopyScheduleH role n))
      (fun i => current ⟨.inl (b, i.val), i.property⟩) M (fun _ _ => hc _)

theorem expandedScheduledTemplate_words_bounded {I σ : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (address : ℕ → List Bool → σ) (childBound pivotBound : ℕ → ℕ)
    (n M B : ℕ) (hM : 1 ≤ M) (hbase : Fintype.card (CopyScheduleAtoms role 0) * M + 1 ≤ B)
    (hH : ∀ j < n, 2 * Fintype.card (CopyScheduleH role j) * M + 4 ≤ B)
    (path : List Bool) (current : CopyScheduleAtoms role n → List σ)
    (hc : ∀ i, (current i).length ≤ M) :
    (expandedScheduledTemplate role address childBound pivotBound n path current).WordsBounded B := by
  induction n generalizing path with
  | zero =>
    change (List.flatMap current (Finset.univ.toList : List (CopyScheduleAtoms role 0))).length + 1 ≤ B
    have hh := list_flatMap_length_bound (Finset.univ.toList : List (CopyScheduleAtoms role 0)) current M
      (fun i _ => hc i)
    simp only [Finset.length_toList, Finset.card_univ] at hh
    omega
  | succ n ih =>
    change _ ∧ _ ∧ _
    refine ⟨?_, ih (fun j hj => hH j (by omega)) _ _
      (reverseCopyLabelMap_list_length role n true _ current M hM hc),
      ih (fun j hj => hH j (by omega)) _ _
      (reverseCopyLabelMap_list_length role n false _ current M hM hc)⟩
    have hL := expandedHWord_length role n true current M hc
    have hR := expandedHWord_length role n false current M hc
    have hh := hH n (by omega)
    dsimp only
    nlinarith

theorem list_flatMap_product {α σ : Type*} (l : List α) (f : α → List σ) (x : σ → ℕ) :
    ((l.flatMap f).map x).prod = (l.map (fun a => ((f a).map x).prod)).prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons, List.prod_cons, ih]

theorem expandedHWord_product {I σ : Type*} [Fintype I] (role : I → CopyScheduleRole)
    (n : ℕ) (b : Bool) (current : CopyScheduleAtoms role (n + 1) → List σ) (x : σ → ℕ) :
    ((expandedHWord role n b current).map x).prod =
      ∏ i : CopyScheduleH role n, ((current ⟨.inl (b, i.val), i.property⟩).map x).prod := by
  rw [expandedHWord, list_flatMap_product]
  exact Finset.prod_map_toList _ _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ExpandedScheduleState.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

theorem wordTransferLeftState_node {σ : Type*} [DecidableEq σ] {n : ℕ}
    (d : WordTransferNode σ) (l r : WordTransferTemplate σ n) (x : σ → ℕ) (P : ℕ) :
    (wordTransferSystem σ).leftState ((WordTransferTemplate.node d l r).state x) P =
      l.state (Function.update x d.target P) := by
  change (⟨n, l, _⟩ : WordTransferState σ) = ⟨n, l, _⟩
  congr 2
  funext i
  by_cases hi : i = d.target <;> simp only [Function.update_apply, hi, ite_true, ite_false]

theorem wordTransferRightState_node {σ : Type*} [DecidableEq σ] {n : ℕ}
    (d : WordTransferNode σ) (l r : WordTransferTemplate σ n) (x : σ → ℕ) (P : ℕ) :
    (wordTransferSystem σ).rightState ((WordTransferTemplate.node d l r).state x) P =
      r.state (Function.update x d.target P) := by
  change (⟨n, r, _⟩ : WordTransferState σ) = ⟨n, r, _⟩
  congr 2
  funext i
  by_cases hi : i = d.target <;> simp only [Function.update_apply, hi, ite_true, ite_false]

theorem word_product_update_of_fresh {σ : Type*} [DecidableEq σ] (word : List σ) (x : σ → ℕ)
    (pivot : σ) (P : ℕ) (hfresh : ∀ i ∈ word, i ≠ pivot) :
    (word.map (Function.update x pivot P)).prod = (word.map x).prod := by
  apply congrArg List.prod
  apply List.map_congr_left
  intro i hi
  exact Function.update_of_ne (hfresh i hi) P x


theorem reverseCopyLabelMap_product_update {I σ : Type*} [DecidableEq σ] (role : I → CopyScheduleRole)
    (n : ℕ) (b : Bool) (pivot : σ) (P : ℕ)
    (current : CopyScheduleAtoms role (n + 1) → List σ) (x : σ → ℕ)
    (hfresh : ∀ i j, j ∈ current i → j ≠ pivot) (i : CopyScheduleAtoms role n) :
    ((reverseCopyLabelMap role n b [pivot] current i).map (Function.update x pivot P)).prod =
      reverseCopyLabelMap role n b P (fun j => ((current j).map x).prod) i := by
  unfold reverseCopyLabelMap
  split_ifs
  · exact word_product_update_of_fresh _ x pivot P (hfresh _)
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      Function.update_self, mul_one]
  · exact word_product_update_of_fresh _ x pivot P (hfresh _)


theorem expandedHWord_product_update {I σ : Type*} [Fintype I] [DecidableEq σ] (role : I → CopyScheduleRole)
    (n : ℕ) (b : Bool) (current : CopyScheduleAtoms role (n + 1) → List σ)
    (x : σ → ℕ) (pivot : σ) (P : ℕ) (hfresh : ∀ i j, j ∈ current i → j ≠ pivot) :
    ((expandedHWord role n b current).map (Function.update x pivot P)).prod =
      ((expandedHWord role n b current).map x).prod := by
  rw [expandedHWord_product, expandedHWord_product]
  apply Finset.prod_congr rfl
  intro i _
  exact word_product_update_of_fresh _ x pivot P (hfresh _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ExpandedScheduleCoordinates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

abbrev ExpandedScheduledVariable (α : Type*) (depth : ℕ) :=
  α ⊕ (Fin (depth + 1) × (Fin depth → Bool))

def expandedPivotAddress (α : Type*) (depth j : ℕ) (path : List Bool) : ExpandedScheduledVariable α depth :=
  .inr (⟨j % (depth + 1), Nat.mod_lt _ (by omega)⟩, fun i => path.getD i.val false)

def ExpandedCoordinateAfter {α : Type*} {depth : ℕ} (j : ℕ) : ExpandedScheduledVariable α depth → Prop
  | .inl _ => True
  | .inr p => j ≤ p.1.val

theorem ExpandedCoordinateAfter.mono {α : Type*} {depth j k : ℕ}
    {v : ExpandedScheduledVariable α depth} (h : ExpandedCoordinateAfter k v) (hjk : j ≤ k) :
    ExpandedCoordinateAfter j v := by
  cases v with
  | inl a => trivial
  | inr p => exact hjk.trans h

theorem expandedPivotAddress_after (α : Type*) (depth j : ℕ) (hj : j ≤ depth) (path : List Bool) :
    ExpandedCoordinateAfter j (expandedPivotAddress α depth j path) := by
  change j ≤ j % (depth + 1)
  rw [Nat.mod_eq_of_lt (by omega)]

theorem expandedPivotAddress_fresh {α : Type*} {depth j : ℕ} (hj : j ≤ depth)
    (path : List Bool) (v : ExpandedScheduledVariable α depth)
    (hv : ExpandedCoordinateAfter (j + 1) v) : v ≠ expandedPivotAddress α depth j path := by
  intro he
  subst v
  change j + 1 ≤ j % (depth + 1) at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega


theorem reverseExpandedCoordinates_after {I α : Type*} (role : I → CopyScheduleRole)
    (depth j : ℕ) (hj : j ≤ depth) (b : Bool) (path : List Bool)
    (current : CopyScheduleAtoms role (j + 1) → List (ExpandedScheduledVariable α depth))
    (hc : ∀ i v, v ∈ current i → ExpandedCoordinateAfter (j + 1) v) :
    ∀ i v, v ∈ reverseCopyLabelMap role j b [expandedPivotAddress α depth j path] current i →
      ExpandedCoordinateAfter j v := by
  intro i v hv
  unfold reverseCopyLabelMap at hv
  split_ifs at hv
  · exact (hc _ v hv).mono (by omega)
  · have he : v = expandedPivotAddress α depth j path := List.mem_singleton.mp hv
    rw [he]
    exact expandedPivotAddress_after α depth j hj path
  · exact (hc _ v hv).mono (by omega)

noncomputable def expandedRootTemplate {I α : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (depth : ℕ) (words : CopyScheduleAtoms role depth → List α)
    (childBound pivotBound : ℕ → ℕ) : WordTransferTemplate (ExpandedScheduledVariable α depth) depth :=
  expandedScheduledTemplate role (expandedPivotAddress α depth) childBound pivotBound depth []
    (fun i => (words i).map Sum.inl)

theorem expandedRootCoordinates_after {I α : Type*} (role : I → CopyScheduleRole)
    (depth : ℕ) (words : CopyScheduleAtoms role depth → List α) :
    ∀ i v, v ∈ (words i).map (Sum.inl : α → ExpandedScheduledVariable α depth) →
      ExpandedCoordinateAfter depth v := by
  intro i v hv
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
  trivial

theorem expandedRootTemplate_size {I α : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (depth : ℕ) (words : CopyScheduleAtoms role depth → List α)
    (childBound pivotBound : ℕ → ℕ) (M : ℕ) (hM : 1 ≤ M)
    (hwords : ∀ i, (words i).length ≤ M) :
    (expandedRootTemplate role depth words childBound pivotBound).WordsBounded
      (2 * 3 ^ depth * Fintype.card I * M + 4) := by
  apply expandedScheduledTemplate_words_bounded role _ _ _ depth M _ hM
  · rw [copyScheduleAtoms_zero_card]
    have hp : 1 ≤ 3 ^ depth := Nat.one_le_pow _ _ (by omega)
    have hm := Nat.mul_le_mul_right (Fintype.card I * M) hp
    nlinarith only [hm]
  · intro j hj
    have hc := copyScheduleH_card_le role j
    have hp : 3 ^ j ≤ 3 ^ depth := Nat.pow_le_pow_right (by omega) (by omega)
    have hmul := Nat.mul_le_mul_right (Fintype.card I) hp
    have hmulM := Nat.mul_le_mul_right M (hc.trans hmul)
    nlinarith
  · intro i
    simpa only [List.length_map] using hwords i

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduleAtomSystem.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

abbrev ScheduleAtomState {I : Type*} (role : I → CopyScheduleRole) :=
  Σ n : ℕ, CopyScheduleAtoms role n → ℕ

noncomputable def scheduleAtomLeft {I : Type*} [Fintype I] (role : I → CopyScheduleRole) :
    ScheduleAtomState role → ℕ
  | ⟨0, _⟩ => 1
  | ⟨n + 1, x⟩ => ∏ i : CopyScheduleH role n, x ⟨.inl (true, i.val), i.property⟩

noncomputable def scheduleAtomRight {I : Type*} [Fintype I] (role : I → CopyScheduleRole) :
    ScheduleAtomState role → ℕ
  | ⟨0, _⟩ => 1
  | ⟨n + 1, x⟩ => ∏ i : CopyScheduleH role n, x ⟨.inl (false, i.val), i.property⟩

def scheduleAtomBound {I : Type*} (role : I → CopyScheduleRole) (bound : ℕ → ℕ) :
    ScheduleAtomState role → ℕ
  | ⟨0, _⟩ => 0
  | ⟨n + 1, _⟩ => bound n

noncomputable def scheduleAtomChild {I : Type*} (role : I → CopyScheduleRole) (b : Bool) :
    ScheduleAtomState role → ℕ → ScheduleAtomState role
  | ⟨0, x⟩, _ => ⟨0, x⟩
  | ⟨n + 1, x⟩, P => ⟨n, reverseCopyLabelMap role n b P x⟩

noncomputable def scheduleAtomSystem {I : Type*} [Fintype I] (role : I → CopyScheduleRole)
    (childBound pivotBound : ℕ → ℕ) : TransferHistorySystem (ScheduleAtomState role) where
  leftProduct := scheduleAtomLeft role
  rightProduct := scheduleAtomRight role
  childBound := scheduleAtomBound role childBound
  pivotBound := scheduleAtomBound role pivotBound
  leftState := scheduleAtomChild role true
  rightState := scheduleAtomChild role false

noncomputable def expandedAtomValues {I σ : Type*} (role : I → CopyScheduleRole) (n : ℕ)
    (current : CopyScheduleAtoms role n → List σ) (x : σ → ℕ) : CopyScheduleAtoms role n → ℕ :=
  fun i => ((current i).map x).prod

theorem expanded_schedule_node_iff {I σ : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (address : ℕ → List Bool → σ) (childBound pivotBound : ℕ → ℕ)
    (n : ℕ) (path : List Bool) (current : CopyScheduleAtoms role (n + 1) → List σ)
    (x : σ → ℕ) (s v w : ℤ) (P : ℕ) :
    ValidTransferNode (wordTransferSystem σ)
      ((expandedScheduledTemplate role address childBound pivotBound (n + 1) path current).state x) s v w P ↔
    ValidTransferNode (scheduleAtomSystem role childBound pivotBound)
      ⟨n + 1, expandedAtomValues role (n + 1) current x⟩ s v w P := by
  let wordState := (expandedScheduledTemplate role address childBound pivotBound (n + 1) path current).state x
  let atomState : ScheduleAtomState role := ⟨n + 1, expandedAtomValues role (n + 1) current x⟩
  have hL : (wordTransferSystem σ).leftProduct wordState =
      (scheduleAtomSystem role childBound pivotBound).leftProduct atomState :=
    expandedHWord_product role n true current x
  have hR : (wordTransferSystem σ).rightProduct wordState =
      (scheduleAtomSystem role childBound pivotBound).rightProduct atomState :=
    expandedHWord_product role n false current x
  have hPB : (wordTransferSystem σ).pivotBound wordState =
      (scheduleAtomSystem role childBound pivotBound).pivotBound atomState := rfl
  have hCB : (wordTransferSystem σ).childBound wordState =
      (scheduleAtomSystem role childBound pivotBound).childBound atomState := rfl
  dsimp only [wordState, atomState] at hL hR hPB hCB
  constructor
  · intro h
    exact ⟨h.root_ne_zero, by simpa only [hR] using h.root_unit,
      by simpa only [hL, hR] using h.relation, h.pivot_pos, h.pivot_bound,
      h.left_bound, h.right_bound, by simpa only [hR, hPB, hCB] using h.range_gap, h.pivot_unit⟩
  · intro h
    exact ⟨h.root_ne_zero, by simpa only [hR] using h.root_unit,
      by simpa only [hL, hR] using h.relation, h.pivot_pos, h.pivot_bound,
      h.left_bound, h.right_bound, by simpa only [hR, hPB, hCB] using h.range_gap, h.pivot_unit⟩


theorem expanded_schedule_child_state {I α : Type*} (role : I → CopyScheduleRole)
    (depth n : ℕ) (hn : n ≤ depth) (b : Bool) (path : List Bool)
    (current : CopyScheduleAtoms role (n + 1) → List (ExpandedScheduledVariable α depth))
    (hc : ∀ i v, v ∈ current i → ExpandedCoordinateAfter (n + 1) v)
    (x : ExpandedScheduledVariable α depth → ℕ) (P : ℕ) :
    expandedAtomValues role n
      (reverseCopyLabelMap role n b [expandedPivotAddress α depth n path] current)
      (Function.update x (expandedPivotAddress α depth n path) P) =
      reverseCopyLabelMap role n b P (expandedAtomValues role (n + 1) current x) := by
  funext i
  unfold expandedAtomValues
  exact reverseCopyLabelMap_product_update role n b _ P current x
    (fun j v hv => expandedPivotAddress_fresh hn path v (hc j v hv)) i

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ExpandedScheduleHistory.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

theorem expanded_schedule_history_iff {I α : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (depth n : ℕ) (hn : n ≤ depth) (path : List Bool)
    (current : CopyScheduleAtoms role n → List (ExpandedScheduledVariable α depth))
    (hc : ∀ i v, v ∈ current i → ExpandedCoordinateAfter n v)
    (x : ExpandedScheduledVariable α depth → ℕ) (t : FrequencyTree ℤ n) :
    ValidTransferHistory (wordTransferSystem (ExpandedScheduledVariable α depth)) n
      ((expandedScheduledTemplate role (expandedPivotAddress α depth) childBound pivotBound n path current).state x) t ↔
    ValidTransferHistory (scheduleAtomSystem role childBound pivotBound) n
      ⟨n, expandedAtomValues role n current x⟩ t := by
  induction n generalizing path x with
  | zero => trivial
  | succ n ih =>
    have hn' : n ≤ depth := by omega
    change (∃ P, ValidTransferNode _ _ _ _ _ P ∧ _ ∧ _) ↔
      (∃ P, ValidTransferNode _ _ _ _ _ P ∧ _ ∧ _)
    apply exists_congr
    intro P
    apply and_congr (expanded_schedule_node_iff role (expandedPivotAddress α depth)
      childBound pivotBound n path current x _ _ _ P)
    apply and_congr
    · have he := expanded_schedule_child_state role depth n hn' true path current hc x P
      have hh := ih hn' (true :: path)
        (reverseCopyLabelMap role n true [expandedPivotAddress α depth n path] current)
        (reverseExpandedCoordinates_after role depth n hn' true path current hc)
        (Function.update x (expandedPivotAddress α depth n path) P) t.2.1
      rw [he] at hh
      rw [expandedScheduledTemplate, wordTransferLeftState_node]
      exact hh
    · have he := expanded_schedule_child_state role depth n hn' false path current hc x P
      have hh := ih hn' (false :: path)
        (reverseCopyLabelMap role n false [expandedPivotAddress α depth n path] current)
        (reverseExpandedCoordinates_after role depth n hn' false path current hc)
        (Function.update x (expandedPivotAddress α depth n path) P) t.2.2
      rw [he] at hh
      rw [expandedScheduledTemplate, wordTransferRightState_node]
      exact hh


theorem expandedRootTemplate_history_iff {I α : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (depth : ℕ) (words : CopyScheduleAtoms role depth → List α)
    (childBound pivotBound : ℕ → ℕ) (x : ExpandedScheduledVariable α depth → ℕ)
    (t : FrequencyTree ℤ depth) :
    ValidTransferHistory (wordTransferSystem (ExpandedScheduledVariable α depth)) depth
      ((expandedRootTemplate role depth words childBound pivotBound).state x) t ↔
    ValidTransferHistory (scheduleAtomSystem role childBound pivotBound) depth
      ⟨depth, fun i => (((words i).map Sum.inl).map x).prod⟩ t :=
  expanded_schedule_history_iff role childBound pivotBound depth depth le_rfl []
    (fun i => (words i).map Sum.inl) (expandedRootCoordinates_after role depth words) x t

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ExpandedScheduleWeight.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical SchwartzMap FourierTransform ComplexConjugate

noncomputable def scheduleAtomTotal {I : Type*} [Fintype I] (role : I → CopyScheduleRole) :
    ScheduleAtomState role → ℕ
  | ⟨n, x⟩ => ∏ i : CopyScheduleAtoms role n, x i

theorem expanded_schedule_leaf_total {I σ : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (address : ℕ → List Bool → σ) (childBound pivotBound : ℕ → ℕ)
    (path : List Bool) (current : CopyScheduleAtoms role 0 → List σ) (x : σ → ℕ) :
    wordTransferLeafValue
      ((expandedScheduledTemplate role address childBound pivotBound 0 path current).state x) =
      scheduleAtomTotal role ⟨0, expandedAtomValues role 0 current x⟩ := by
  change ((Finset.univ.toList.flatMap current).map x).prod = _
  rw [list_flatMap_product]
  exact Finset.prod_map_toList _ _

theorem recursiveTransferWeight_eq_zero_of_not_valid {State : Type*}
    (sys : TransferHistorySystem State) (leaf : State → ℤ → ℂ)
    (cutoff : State → ℤ → ℤ → ℤ → ℝ) (n : ℕ) (x : State) (t : FrequencyTree ℤ n)
    (h : ¬ ValidTransferHistory sys n x t) :
    recursiveTransferWeight sys leaf cutoff n x t = 0 := by
  by_contra hn
  exact h (recursiveTransferWeight_nonzero_valid sys leaf cutoff n x t hn)


theorem expanded_schedule_weight_eq {I α : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (childBound pivotBound : ℕ → ℕ)
    (F : ℕ → ℤ → ℂ) (depth n : ℕ) (hn : n ≤ depth) (path : List Bool)
    (current : CopyScheduleAtoms role n → List (ExpandedScheduledVariable α depth))
    (hc : ∀ i v, v ∈ current i → ExpandedCoordinateAfter n v)
    (x : ExpandedScheduledVariable α depth → ℕ) (t : FrequencyTree ℤ n) :
    recursiveTransferWeight (wordTransferSystem (ExpandedScheduledVariable α depth))
      (fun τ v => F (wordTransferLeafValue τ) v) (fun _ _ _ _ => 1) n
      ((expandedScheduledTemplate role (expandedPivotAddress α depth)
        childBound pivotBound n path current).state x) t =
    recursiveTransferWeight (scheduleAtomSystem role childBound pivotBound)
      (fun τ v => F (scheduleAtomTotal role τ) v) (fun _ _ _ _ => 1) n
      ⟨n, expandedAtomValues role n current x⟩ t := by
  induction n generalizing path x with
  | zero =>
    change F _ t = F _ t
    rw [expanded_schedule_leaf_total]
  | succ n ih =>
    by_cases hv : ValidTransferHistory (wordTransferSystem (ExpandedScheduledVariable α depth)) (n + 1)
        ((expandedScheduledTemplate role (expandedPivotAddress α depth)
          childBound pivotBound (n + 1) path current).state x) t
    · obtain ⟨P, hp, _, _⟩ := hv
      have hpa := (expanded_schedule_node_iff role (expandedPivotAddress α depth)
        childBound pivotBound n path current x _ _ _ P).mp hp
      rw [recursiveTransferWeight_node _ _ _ _ _ _ P hp,
        recursiveTransferWeight_node _ _ _ _ _ _ P hpa]
      have hn' : n ≤ depth := by omega
      have hl := ih hn' (true :: path)
        (reverseCopyLabelMap role n true [expandedPivotAddress α depth n path] current)
        (reverseExpandedCoordinates_after role depth n hn' true path current hc)
        (Function.update x (expandedPivotAddress α depth n path) P) t.2.1
      have hr := ih hn' (false :: path)
        (reverseCopyLabelMap role n false [expandedPivotAddress α depth n path] current)
        (reverseExpandedCoordinates_after role depth n hn' false path current hc)
        (Function.update x (expandedPivotAddress α depth n path) P) t.2.2
      rw [expanded_schedule_child_state role depth n hn' true path current hc x P] at hl
      rw [expanded_schedule_child_state role depth n hn' false path current hc x P] at hr
      simp only [expandedScheduledTemplate, wordTransferLeftState_node, wordTransferRightState_node]
      rw [hl, hr]
      rfl
    · have hva := mt (expanded_schedule_history_iff role childBound pivotBound depth (n + 1)
          hn path current hc x t).mpr hv
      rw [recursiveTransferWeight_eq_zero_of_not_valid _ _ _ _ _ _ hv,
        recursiveTransferWeight_eq_zero_of_not_valid _ _ _ _ _ _ hva]


theorem expandedRootTemplate_weight_coefficient {I α : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (depth : ℕ) (words : CopyScheduleAtoms role depth → List α)
    (childBound pivotBound : ℕ → ℕ) (x : ExpandedScheduledVariable α depth → ℕ)
    (t : FrequencyTree ℤ depth) (ht : NonzeroInternalFrequencies depth t)
    (ψ : 𝓢(ℝ, ℂ)) (hreal : ∀ y, conj (ψ y) = ψ y) (X lo hi : ℝ)
    (hlo : 1 ≤ lo) (hhi : lo ≤ hi) :
    recursiveTransferWeight (scheduleAtomSystem role childBound pivotBound)
      (fun τ v => (if (scheduleAtomTotal role τ : ℝ) / X ∈ Set.Icc lo hi then (1 : ℂ) else 0) *
        normalizedFourierProfile (𝓕 ψ : 𝓢(ℝ, ℂ)) v ((scheduleAtomTotal role τ : ℝ) / X))
      (fun _ _ _ _ => 1) depth
      ⟨depth, fun i => (((words i).map Sum.inl).map x).prod⟩ t =
      (WordFourierParameters.uniform depth (𝓕 ψ : 𝓢(ℝ, ℂ)) X lo hi hlo hhi).coefficient
        (expandedRootTemplate role depth words childBound pivotBound) t ht (fun i => (x i : ℤ)) := by
  have he := expanded_schedule_weight_eq role childBound pivotBound
    (fun M v => (if (M : ℝ) / X ∈ Set.Icc lo hi then (1 : ℂ) else 0) *
      normalizedFourierProfile (𝓕 ψ : 𝓢(ℝ, ℂ)) v ((M : ℝ) / X)) depth depth le_rfl []
      (fun i => (words i).map Sum.inl) (expandedRootCoordinates_after role depth words) x t
  exact he.symm.trans
    (WordTransferTemplate.recursive_weight_coefficient _ x t ht ψ hreal X lo hi hlo hhi)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WordRangeReplay.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann

open scoped Classical

structure WordRange (σ : Type*) where
  word : List σ
  lower : ℝ
  upper : ℝ

structure HistoryRange (σ : Type*) where
  formula : HistoryFormula σ
  lower : ℝ
  upper : ℝ

noncomputable def WordRange.Holds {σ : Type*} (r : WordRange σ) (x : σ → ℕ) : Prop :=
  ((r.word.map x).prod : ℝ) ∈ Set.Icc r.lower r.upper

noncomputable def HistoryRange.Holds {σ : Type*} (r : HistoryRange σ) (a : σ → ℤ) : Prop :=
  r.formula.realValue a ∈ Set.Icc r.lower r.upper

noncomputable def WordRange.toHistory {σ : Type*} (r : WordRange σ)
    (env : σ → HistoryFormula σ) : HistoryRange σ :=
  ⟨HistoryFormula.listProduct (r.word.map env), r.lower, r.upper⟩

theorem WordRange.toHistory_holds {σ : Type*} (r : WordRange σ)
    (env : σ → HistoryFormula σ) (a : σ → ℤ) (x : σ → ℕ)
    (henv : ∀ i, (env i).value (fun j => (a j : ℚ)) = (x i : ℚ)) :
    (r.toHistory env).Holds a ↔ r.Holds x := by
  have hval := BranchingWordHistory.wordFormula_value r.word env (fun j => (a j : ℚ))
    (fun i => (x i : ℤ)) (fun i => by simpa only [Int.cast_natCast] using henv i)
  have hprod : (r.word.map (fun i => (x i : ℤ))).prod = ((r.word.map x).prod : ℤ) := by
    induction r.word with
    | nil => rfl
    | cons i is ih => simp only [List.map_cons, List.prod_cons, ih, Nat.cast_mul]
  rw [hprod] at hval
  have hreal : (HistoryFormula.listProduct (r.word.map env)).realValue a = ((r.word.map x).prod : ℝ) := by
    rw [HistoryFormula.realValue_ratCast, hval, Rat.cast_intCast, Int.cast_natCast]
  exact Iff.of_eq (congrArg (fun z : ℝ => z ∈ Set.Icc r.lower r.upper) hreal)

inductive WordRangeDecoration (σ : Type*) : ℕ → Type _ where
  | leaf (ranges : List (WordRange σ)) : WordRangeDecoration σ 0
  | node {n : ℕ} (ranges : List (WordRange σ))
      (left right : WordRangeDecoration σ n) : WordRangeDecoration σ (n + 1)

noncomputable def WordRangeDecoration.ValidAt {σ : Type*} :
    {n : ℕ} → WordRangeDecoration σ n → WordTransferTemplate σ n →
      (σ → ℕ) → FrequencyTree ℤ n → Prop
  | 0, .leaf ranges, .leaf _, x, _ => ∀ r ∈ ranges, r.Holds x
  | n + 1, .node ranges L R, .node d l r, x, t =>
      let P := historyPivot (wordTransferSystem σ) ((WordTransferTemplate.node d l r).state x)
        t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2)
      (∀ q ∈ ranges, q.Holds x) ∧
        L.ValidAt l (Function.update x d.target P) t.2.1 ∧
        R.ValidAt r (Function.update x d.target P) t.2.2

noncomputable def WordRangeDecoration.formulas {σ : Type*} :
    {n : ℕ} → WordRangeDecoration σ n → WordTransferTemplate σ n →
      (t : FrequencyTree ℤ n) → NonzeroInternalFrequencies n t →
        (σ → HistoryFormula σ) → List (HistoryRange σ)
  | 0, .leaf ranges, .leaf _, _, _, env => ranges.map (fun r => r.toHistory env)
  | n + 1, .node ranges L R, .node d l r, t, ht, env =>
      let next := BranchingWordHistory.updatedFormulas
        (wordTransferStep d t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) ht.1) env
      ranges.map (fun q => q.toHistory env) ++
        (L.formulas l t.2.1 ht.2.1 next ++ R.formulas r t.2.2 ht.2.2 next)


theorem WordRangeDecoration.formulas_iff {σ : Type*} {n : ℕ}
    (D : WordRangeDecoration σ n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t)
    (env : σ → HistoryFormula σ) (a : σ → ℤ) (x : σ → ℕ)
    (henv : ∀ i, (env i).value (fun j => (a j : ℚ)) = (x i : ℚ))
    (hv : ValidTransferHistory (wordTransferSystem σ) n (template.state x) t) :
    (∀ r ∈ D.formulas template t ht env, r.Holds a) ↔ D.ValidAt template x t := by
  induction template generalizing env x with
  | leaf word =>
    cases D with
    | leaf ranges =>
      simp only [formulas, ValidAt, List.forall_mem_map]
      exact forall₂_congr fun r _ => r.toHistory_holds env a x henv
  | @node n d l r ihL ihR =>
    cases D with
    | node ranges L R =>
      obtain ⟨P, hp, hvL, hvR⟩ := hv
      have hu := wordTransferUpdatedFormulas_nat d l r x _ _ _ ht.1 P hp env a henv
      simp only [formulas, List.forall_mem_append, List.forall_mem_map, ValidAt, hp.historyPivot_eq]
      apply and_congr (forall₂_congr fun q _ => q.toHistory_holds env a x henv)
      apply and_congr
      · exact ihL L t.2.1 ht.2.1 _ _ hu hvL
      · exact ihR R t.2.2 ht.2.2 _ _ hu hvR

def WordRangeDecoration.count {σ : Type*} : {n : ℕ} → WordRangeDecoration σ n → ℕ
  | 0, .leaf ranges => ranges.length
  | _ + 1, .node ranges L R => ranges.length + L.count + R.count

theorem WordRangeDecoration.formulas_length {σ : Type*} {n : ℕ}
    (D : WordRangeDecoration σ n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t) (env : σ → HistoryFormula σ) :
    (D.formulas template t ht env).length = D.count := by
  induction template generalizing env with
  | leaf word => cases D; simp only [formulas, count, List.length_map]
  | node d l r ihL ihR =>
    cases D
    simp only [formulas, count, List.length_append, List.length_map, ihL, ihR]
    omega

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WordRangeBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

theorem WordRange.toHistory_cost {σ : Type*} (r : WordRange σ)
    (env : σ → HistoryFormula σ) (B C : ℕ) (hC : 1 ≤ C)
    (hr : r.word.length + 1 ≤ B) (henv : ∀ i, (env i).cost ≤ C) :
    (r.toHistory env).formula.cost ≤ C * B := by
  change (HistoryFormula.listProduct (r.word.map env)).cost ≤ C * B
  rw [HistoryFormula.cost_listProduct, List.map_map]
  have hs : (r.word.map (fun i => (env i).cost)).sum ≤ r.word.length * C := by
    induction r.word with
    | nil => simp
    | cons i is ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      nlinarith [henv i]
  have hb := Nat.mul_le_mul_left C hr
  simp only [Function.comp_def]
  nlinarith

def WordRangeDecoration.WordsBounded {σ : Type*} (B : ℕ) :
    {n : ℕ} → WordRangeDecoration σ n → Prop
  | 0, .leaf ranges => ∀ r ∈ ranges, r.word.length + 1 ≤ B
  | _ + 1, .node ranges L R =>
      (∀ r ∈ ranges, r.word.length + 1 ≤ B) ∧ L.WordsBounded B ∧ R.WordsBounded B

theorem WordRangeDecoration.formulas_cost {σ : Type*} {n : ℕ}
    (D : WordRangeDecoration σ n) (template : WordTransferTemplate σ n)
    (t : FrequencyTree ℤ n) (ht : NonzeroInternalFrequencies n t)
    (env : σ → HistoryFormula σ) (B C : ℕ) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (hwords : template.WordsBounded B) (hD : D.WordsBounded B)
    (henv : ∀ i, (env i).cost ≤ C) :
    ∀ r ∈ D.formulas template t ht env, r.formula.cost ≤ C * B ^ (n + 1) := by
  induction template generalizing C env with
  | leaf word =>
    cases D with
    | leaf ranges =>
      intro r hr
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
      simpa only [Nat.zero_add, pow_one] using q.toHistory_cost env B C hC (hD q hq) henv
  | @node n d l r ihL ihR =>
    cases D with
    | node ranges L R =>
      let step := wordTransferStep d t.1 (frequencyRoot n t.2.1) (frequencyRoot n t.2.2) ht.1
      have hstep : (step.formula.bind env).cost ≤ C * B := by
        apply (HistoryFormula.cost_bind_le step.formula env C hC henv).trans
        rw [HistoryPivotStep.formula_cost]
        exact Nat.mul_le_mul_left C hwords.1
      have hCB : 1 ≤ C * B := by simpa using Nat.mul_le_mul hC hB
      have hu : ∀ i, (BranchingWordHistory.updatedFormulas step env i).cost ≤ C * B := by
        intro i
        by_cases hi : i = step.target
        · subst i
          simpa only [BranchingWordHistory.updatedFormulas, Function.update_self] using hstep
        · simpa only [BranchingWordHistory.updatedFormulas, Function.update_of_ne hi] using
            (henv i).trans (by simpa using Nat.mul_le_mul_left C hB)
      have hL := ihL L t.2.1 ht.2.1 _ (C * B) hCB hwords.2.1 hD.2.1 hu
      have hR := ihR R t.2.2 ht.2.2 _ (C * B) hCB hwords.2.2 hD.2.2 hu
      have he : C * B * B ^ (n + 1) = C * B ^ (n + 1 + 1) := by rw [pow_succ]; ring
      have hb : C * B ≤ C * B ^ (n + 1 + 1) := by
        apply Nat.mul_le_mul_left C
        simpa only [pow_one] using
          (show B ^ 1 ≤ B ^ (n + 1 + 1) from Nat.pow_le_pow_right hB (by omega))
      intro q hq
      change q ∈ ranges.map (fun q => q.toHistory env) ++ _ at hq
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨q0, hq0, heq⟩ := List.mem_map.mp hq
        rw [← heq]
        exact (q0.toHistory_cost env B C hC (hD.1 q0 hq0) henv).trans hb
      · rcases List.mem_append.mp hq with hq | hq
        · exact (hL q hq).trans_eq he
        · exact (hR q hq).trans_eq he

def WordRangeDecoration.CountBounded {σ : Type*} (K : ℕ) :
    {n : ℕ} → WordRangeDecoration σ n → Prop
  | 0, .leaf ranges => ranges.length ≤ K
  | _ + 1, .node ranges L R => ranges.length ≤ K ∧ L.CountBounded K ∧ R.CountBounded K

theorem WordRangeDecoration.count_le {σ : Type*} {n : ℕ}
    (D : WordRangeDecoration σ n) (K : ℕ) (hD : D.CountBounded K) :
    D.count ≤ K * (2 ^ (n + 1) - 1) := by
  induction D with
  | leaf ranges => simpa only [count, CountBounded, Nat.zero_add, pow_one, Nat.reduceSub, Nat.mul_one] using hD
  | @node n ranges L R ihL ihR =>
    have hL := ihL hD.2.1
    have hR := ihR hD.2.2
    have hp := Nat.one_le_two_pow (n := n + 1)
    change ranges.length + L.count + R.count ≤ K * (2 ^ (n + 1 + 1) - 1)
    rw [pow_succ]
    have he : 2 ^ (n + 1) * 2 - 1 = (2 ^ (n + 1) - 1) * 2 + 1 := by omega
    rw [he]
    nlinarith only [hD.1, hL, hR]

end Ostmann

end OAI

end
