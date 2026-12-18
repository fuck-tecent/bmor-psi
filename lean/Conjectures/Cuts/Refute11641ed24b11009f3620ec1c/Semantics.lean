import Conjectures.Cuts.Refute11641ed24b11009f3620ec1c.Constraints
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

namespace Independent180
open Finset SimpleGraph

lemma positive_negative (D : Finset (Fin 81)) (v : Fin 81) :
    Rup.value (assignment D) (positive v+1) = !(decide (v ∈ D)) := by
  rw [positive, value_negative]
  exact congrArg Bool.not (value_positive D v)

lemma counter_negative (D : Finset (Fin 81)) (i k : ℕ)
    (hi : 1 ≤ i) (hk : 1 ≤ k) (hk' : k ≤ 36) :
    Rup.value (assignment D) (counter i k+1) = !(decide (k ≤ prefixCount D i)) := by
  rw [counter, value_negative]
  exact congrArg Bool.not (value_counter D i k hi hk hk')

lemma index_value (D : Finset (Fin 81)) (i : ℕ) (hi : i-1 < 81) :
    Rup.value (assignment D) (2*(i-1)) = decide ((⟨i-1,hi⟩ : Fin 81) ∈ D) :=
  value_positive D ⟨i-1,hi⟩

lemma clause_of_selected (D B : Finset (Fin 81)) (w : Fin 81) (hwB : w ∈ B) (hwD : w ∈ D) :
    Rup.ValidClause (assignment D) ((enumerate B).map positive) := by
  apply List.any_eq_true.mpr
  refine ⟨positive w, List.mem_map.mpr ⟨w, ?_, rfl⟩, ?_⟩
  · simpa using hwB
  · simp [value_positive, hwD]

lemma separator_meets (D C B : Finset (Fin 81)) (v : Fin 81)
    (hconn : (witnessGraph.induce (D : Set (Fin 81))).Connected)
    (hvD : v ∈ D) (h1D : (1 : Fin 81) ∈ D)
    (hvC : v ∈ C) (h1C : (1 : Fin 81) ∉ C)
    (hb : ∀ u ∈ C, row u ⊆ C ∪ B) : ∃ w ∈ B, w ∈ D := by
  by_contra hn
  have hBD : ∀ w ∈ B, w ∉ D := by simpa using hn
  obtain ⟨p⟩ := hconn.preconnected ⟨v,hvD⟩ ⟨1,h1D⟩
  have preserve : ∀ {x y : D}, (witnessGraph.induce (D : Set (Fin 81))).Walk x y →
      x.val ∈ C → y.val ∈ C := by
    intro x y walk
    induction walk with
    | nil => exact id
    | @cons x t y hxt rest ih =>
      intro hx
      have hg : witnessGraph.Adj x.val t.val := hxt
      have ht : t.val ∈ C ∪ B := hb x.val hx hg
      rcases Finset.mem_union.mp ht with ht | ht
      · exact ih ht
      · exact (hBD t.val ht t.property).elim
  exact h1C (preserve p hvC)

variable (D : Finset (Fin 81)) (hbound : D.card ≤ 36) (hQ : Q ⊆ D)
    (hdom : ∀ v : Fin 81, ∃ w ∈ D, witnessGraph.Adj v w)
    (hconn : (witnessGraph.induce (D : Set (Fin 81))).Connected)

include hbound hQ hdom hconn in
lemma Constraint.valid (c : Constraint) (hc : c.WellFormed) :
    Rup.ValidClause (assignment D) c.clause := by
  cases c with
  | dominate v =>
    obtain ⟨w, hwD, hvw⟩ := hdom v
    exact clause_of_selected D (row v) w hvw hwD
  | force v =>
    have hv := hQ hc
    simp [Constraint.clause, Rup.ValidClause, value_positive, hv]
  | one i =>
    obtain ⟨hi, hi80⟩ := hc
    have hvlt : i-1 < 81 := by omega
    let v : Fin 81 := ⟨i-1,hvlt⟩
    have hv := index_value D i hvlt
    have hn := value_negative (assignment D) (i-1)
    have hs := value_counter D i 1 hi (by omega) (by omega)
    by_cases hm : v ∈ D
    · have hp := prefixCount_succ D (i-1) hvlt
      have he : i-1+1 = i := by omega
      have hh : prefixCount D i = prefixCount D (i-1)+1 := by simpa [he, hm, v] using hp
      have hpi : 1 ≤ prefixCount D i := by omega
      simp [Constraint.clause, Rup.ValidClause, hn, hv, hs, hpi]
    · simp [Constraint.clause, Rup.ValidClause, hn, hv, hm, v]
  | monotone i k =>
    obtain ⟨hi, hi80, hk, hk36⟩ := hc
    have hpv := counter_negative D (i-1) k (by omega) hk hk36
    have hnv := value_counter D i k (by omega) hk hk36
    by_cases hp : k ≤ prefixCount D (i-1)
    · have hnext : k ≤ prefixCount D i := le_trans hp (prefixCount_mono D (by omega))
      simp [Constraint.clause, Rup.ValidClause, hpv, hnv, hnext]
    · simp [Constraint.clause, Rup.ValidClause, hpv, hnv, hp]
  | increment i k =>
    obtain ⟨hi, hi80, hk, hk36⟩ := hc
    have hvlt : i-1 < 81 := by omega
    let v : Fin 81 := ⟨i-1,hvlt⟩
    have hv := index_value D i hvlt
    have hn := value_negative (assignment D) (i-1)
    have hpv := counter_negative D (i-1) (k-1) (by omega) (by omega) (by omega)
    have hnv := value_counter D i k (by omega) (by omega) hk36
    by_cases hm : v ∈ D
    · by_cases hp : k-1 ≤ prefixCount D (i-1)
      · have hsucc := prefixCount_succ D (i-1) hvlt
        have he : i-1+1 = i := by omega
        have hnext : k ≤ prefixCount D i := by
          have hh : prefixCount D i = prefixCount D (i-1)+1 := by simpa [he, hm, v] using hsucc
          omega
        simp [Constraint.clause, Rup.ValidClause, hn, hv, hpv, hnv, hnext]
      · simp [Constraint.clause, Rup.ValidClause, hn, hv, hpv, hnv, hp]
    · simp [Constraint.clause, Rup.ValidClause, hn, hv, hm, v]
  | limit i =>
    obtain ⟨hi, hi81⟩ := hc
    have hvlt : i-1 < 81 := by omega
    let v : Fin 81 := ⟨i-1,hvlt⟩
    have hv := index_value D i hvlt
    have hn := value_negative (assignment D) (i-1)
    have hpv := counter_negative D (i-1) 36 (by omega) (by omega) (by omega)
    by_cases hm : v ∈ D
    · have hsucc := prefixCount_succ D (i-1) hvlt
      have he : i-1+1 = i := by omega
      have hh : prefixCount D i = prefixCount D (i-1)+1 := by simpa [he, hm, v] using hsucc
      have hp : ¬36 ≤ prefixCount D (i-1) := by have := prefixCount_le D i; omega
      simp [Constraint.clause, Rup.ValidClause, hn, hv, hpv, hp]
    · simp [Constraint.clause, Rup.ValidClause, hn, hv, hm, v]
  | separate v C B =>
    obtain ⟨hvC, h1C, hB⟩ := hc
    by_cases hvD : v ∈ D
    · obtain ⟨w, hwB, hwD⟩ := separator_meets D C B v hconn hvD (hQ (by decide)) hvC h1C hB
      have hb := clause_of_selected D B w hwB hwD
      simpa [Constraint.clause, Rup.ValidClause] using (show
        Rup.value (assignment D) (positive v+1) || ((enumerate B).map positive).any (Rup.value (assignment D)) = true from by rw [hb]; simp)
    · simp [Constraint.clause, Rup.ValidClause, positive_negative, hvD]

end Independent180
