import Conjectures.Cuts.Refute11641ed24b11009f3620ec1c.Graph
import Conjectures.Cuts.Refute11641ed24b11009f3620ec1c.Enumeration
import Conjectures.Cuts.Refute11641ed24b11009f3620ec1c.StaticRup

namespace Independent180
open Finset

def maskSet (n : ℕ) : Finset (Fin 81) := univ.filter (fun v => n.testBit v.val = true)

def positive (v : Fin 81) : ℕ := 2*v.val
def counter (i k : ℕ) : ℕ := 2*(81+(i-1)*36+(k-1))

inductive Constraint where
  | dominate (v : Fin 81)
  | force (v : Fin 81)
  | one (i : ℕ)
  | monotone (i k : ℕ)
  | increment (i k : ℕ)
  | limit (i : ℕ)
  | separate (v : Fin 81) (component boundary : Finset (Fin 81))

def Constraint.clause : Constraint → Rup.Clause
  | .dominate v => (enumerate (row v)).map positive
  | .force v => [positive v]
  | .one i => [2*(i-1)+1, counter i 1]
  | .monotone i k => [counter (i-1) k+1, counter i k]
  | .increment i k => [2*(i-1)+1, counter (i-1) (k-1)+1, counter i k]
  | .limit i => [2*(i-1)+1, counter (i-1) 36+1]
  | .separate v _ b => (positive v+1)::(enumerate b).map positive

def Constraint.WellFormed : Constraint → Prop
  | .dominate _ => True
  | .force v => v ∈ Q
  | .one i => 1 ≤ i ∧ i ≤ 80
  | .monotone i k => 2 ≤ i ∧ i ≤ 80 ∧ 1 ≤ k ∧ k ≤ 36
  | .increment i k => 2 ≤ i ∧ i ≤ 80 ∧ 2 ≤ k ∧ k ≤ 36
  | .limit i => 2 ≤ i ∧ i ≤ 81
  | .separate v c b => v ∈ c ∧ (1 : Fin 81) ∉ c ∧ ∀ u ∈ c, row u ⊆ c ∪ b

instance (c : Constraint) : Decidable c.WellFormed := by
  cases c <;> unfold Constraint.WellFormed <;> infer_instance

inductive InputTable where
  | leaf (constraint : Constraint)
  | node (split : ℕ) (left right : InputTable)

def InputTable.get : InputTable → ℕ → Constraint
  | .leaf c, _ => c
  | .node n l r, i => if i < n then l.get i else r.get (i-n)

def InputTable.WellFormed : InputTable → Prop
  | .leaf c => c.WellFormed
  | .node _ l r => l.WellFormed ∧ r.WellFormed

instance inputDecidable : (t : InputTable) → Decidable t.WellFormed
  | .leaf c => inferInstanceAs (Decidable c.WellFormed)
  | .node _ l r => @instDecidableAnd l.WellFormed r.WellFormed (inputDecidable l) (inputDecidable r)

theorem InputTable.get_wellFormed (t : InputTable) (h : t.WellFormed) (i : ℕ) :
    (t.get i).WellFormed := by
  induction t generalizing i with
  | leaf c => exact h
  | node n l r ihl ihr =>
    have ht : l.WellFormed ∧ r.WellFormed := h
    dsimp [InputTable.get]
    split_ifs
    · exact ihl ht.1 i
    · exact ihr ht.2 (i-n)

def prefixCount (D : Finset (Fin 81)) (i : ℕ) : ℕ :=
  (D.filter (fun v => v.val < i)).card

def assignment (D : Finset (Fin 81)) (i : ℕ) : Bool :=
  if h : i < 81 then decide (⟨i,h⟩ ∈ D)
  else decide ((i-81) % 36+1 ≤ prefixCount D ((i-81)/36+1))

lemma assignment_vertex (D : Finset (Fin 81)) (v : Fin 81) :
    assignment D v.val = decide (v ∈ D) := by simp [assignment, v.isLt]

lemma assignment_counter (D : Finset (Fin 81)) (i k : ℕ)
    (hi : 1 ≤ i) (hk : 1 ≤ k) (hk' : k ≤ 36) :
    assignment D (81+(i-1)*36+(k-1)) = decide (k ≤ prefixCount D i) := by
  have hlt : ¬81+(i-1)*36+(k-1) < 81 := by omega
  have hdiv : (81+(i-1)*36+(k-1)-81)/36+1 = i := by omega
  have hmod : (81+(i-1)*36+(k-1)-81) % 36+1 = k := by omega
  simp [assignment, hlt, hdiv, hmod]

lemma value_positive (D : Finset (Fin 81)) (v : Fin 81) :
    Rup.value (assignment D) (positive v) = decide (v ∈ D) := by
  simpa [Rup.value, positive] using assignment_vertex D v

lemma value_counter (D : Finset (Fin 81)) (i k : ℕ)
    (hi : 1 ≤ i) (hk : 1 ≤ k) (hk' : k ≤ 36) :
    Rup.value (assignment D) (counter i k) = decide (k ≤ prefixCount D i) := by
  simpa [Rup.value, counter] using assignment_counter D i k hi hk hk'

lemma value_negative (v : ℕ → Bool) (n : ℕ) :
    Rup.value v (2*n+1) = !(Rup.value v (2*n)) := by
  have hdiv : (2*n+1)/2 = n := by omega
  simp [Rup.value, hdiv]

lemma prefixCount_le (D : Finset (Fin 81)) (i : ℕ) : prefixCount D i ≤ D.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

lemma prefixCount_mono (D : Finset (Fin 81)) {i j : ℕ} (hij : i ≤ j) :
    prefixCount D i ≤ prefixCount D j := by
  apply Finset.card_le_card
  intro v hv
  simp only [Finset.mem_filter] at hv ⊢
  exact ⟨hv.1, lt_of_lt_of_le hv.2 hij⟩

lemma prefixCount_succ (D : Finset (Fin 81)) (i : ℕ) (hi : i < 81) :
    prefixCount D (i+1) = prefixCount D i + if (⟨i,hi⟩ : Fin 81) ∈ D then 1 else 0 := by
  let v : Fin 81 := ⟨i,hi⟩
  change prefixCount D (i+1) = prefixCount D i + if v ∈ D then 1 else 0
  have hn : v ∉ D.filter (fun w => w.val < i) := by simp [v]
  by_cases hv : v ∈ D
  · have he : D.filter (fun w => w.val < i+1) = insert v (D.filter (fun w => w.val < i)) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · intro hw
        by_cases hwv : w = v
        · exact Or.inl hwv
        · right
          have hne : w.val ≠ i := by intro he; apply hwv; exact Fin.ext he
          exact ⟨hw.1, by omega⟩
      · rintro (rfl | hw)
        · exact ⟨hv, by simp [v]⟩
        · exact ⟨hw.1, by omega⟩
    simp only [prefixCount, he, Finset.card_insert_of_notMem hn, ite_eq_left hv]
  · have he : D.filter (fun w => w.val < i+1) = D.filter (fun w => w.val < i) := by
      ext w
      simp only [Finset.mem_filter]
      constructor
      · intro hw
        have hne : w.val ≠ i := by
          intro he
          have hwv : w = v := Fin.ext he
          exact hv (hwv ▸ hw.1)
        exact ⟨hw.1, by omega⟩
      · intro hw
        exact ⟨hw.1, by omega⟩
    simp only [prefixCount, he, ite_eq_right hv, Nat.add_zero]

end Independent180
