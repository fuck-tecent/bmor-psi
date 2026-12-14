import Conjectures.Cuts.Refute300048b4022f97f7b2833716.ABC123
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Set.Card

namespace SquareGrid
open Finset MvPolynomial

abbrev V := I ⊕ J

def values (z : V → ℚ) (e : E) := z (.inl e.1) + z (.inr e.2)

noncomputable def edgePolynomial (k : A) : MvPolynomial V ℚ :=
  X (.inl (basic.val k).1) + X (.inr (basic.val k).2)

lemma substitute (Q : MvPolynomial A ℚ) (z : V → ℚ) :
    eval z (aeval edgePolynomial Q) = eval (values z ∘ basic.val) Q := by
  rw [← aeval_eq_eval,comp_aeval_apply]
  simp only [aeval_eq_eval,edgePolynomial,map_add,eval_X]
  rfl

lemma nonzero_sub {Q : MvPolynomial A ℚ} (hQ : Q ≠ 0) : aeval edgePolynomial Q ≠ 0 := by
  intro h
  apply hQ
  apply MvPolynomial.funext
  intro q
  let z : V → ℚ := Sum.elim (fun i => q (.inl i)) (fun j =>
    j.elim 0 fun i => q (.inr i) - q (.inl 0))
  have eq : values z ∘ basic.val = q := by
    funext k
    cases k with
    | inl i =>
      change q (.inl i) + (if i = 0 then none else (none:J)).elim 0 _ = _
      simp
    | inr j =>
      change q (.inl 0) + (q (.inr j) - q (.inl 0)) = _
      ring
  have e := substitute Q z
  rw [eq,h,map_zero] at e
  rw [← e,map_zero]

lemma grid_avoid {P : MvPolynomial V ℚ} (hP : P ≠ 0)
    (X Y : Finset ℚ) (hx : P.totalDegree < X.card) (hy : P.totalDegree < Y.card) :
    ∃ z : V → ℚ, (∀ i, z (.inl i) ∈ X) ∧ (∀ j, z (.inr j) ∈ Y) ∧ eval z P ≠ 0 := by
  obtain ⟨t,ht,he⟩ := exists_mem_eq_sup P.support (support_nonempty.mpr hP)
    (fun t => Finsupp.degree t)
  have eq : P.totalDegree = t.degree := he
  let S : V → Finset ℚ := Sum.elim (fun _ => X) (fun _ => Y)
  have hs (k : V) : t k < (S k).card := by
    refine (Finsupp.le_degree k t).trans_lt ?_
    rw [← eq]
    cases k
    · exact hx
    · exact hy
  obtain ⟨z,hz,h⟩ := combinatorial_nullstellensatz_exists_eval_ne_zero P t
    (mem_support_iff.mp ht) eq S hs
  exact ⟨z,fun i => hz (.inl i),fun j => hz (.inr j),h⟩

lemma no_large :
    ∃ B : ℕ, ∀ X Y : Finset ℚ, B < X.card → B < Y.card →
      (∀ r ∈ X, ∀ s ∈ Y, r + s ≠ 0 ∧ ∃ t, r + s = t ^ 2) → False := by
  obtain ⟨Q,hQ,h⟩ := exceptional
  refine ⟨(aeval edgePolynomial Q).totalDegree,?_⟩
  intro X Y hx hy hg
  obtain ⟨z,hx',hy',hz⟩ := grid_avoid (nonzero_sub hQ) X Y hx hy
  let x : A → ℚ := Sum.elim (fun i => z (.inl i) + z (.inr none))
    (fun j => z (.inr none) - z (.inr (some j)))
  have eq : evalEdge x = values z := by
    funext e
    obtain ⟨i,_|j⟩ := e <;> simp [evalEdge,x,values]; ring
  have all (e : E) := hg _ (hx' e.1) _ (hy' e.2)
  exact hz ((substitute Q z).trans (h x _ eq (fun e => (all e).1) (fun e => (all e).2)))

end SquareGrid

-- Grid arguments for the present problem, using OpenAI math (Apache-2.0), family 383.
