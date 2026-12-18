import Mathlib
import Conjectures.Vizing.FractionalCliqueCoverCapacity

theorem Conjectures.Vizing.FractionalCliqueCoverElimination : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) (g a n : ℕ)
      (C : Fin n → Finset V),
    let cov : {A : Type} → SimpleGraph A → Finset A → Finset A → Prop :=
      fun {A} K S T => ∀ v ∈ T, ∃ u ∈ S, u = v ∨ K.Adj u v
    let minD : {A : Type} → SimpleGraph A → Finset A → ℕ → Prop :=
      fun {A} K T k => IsLeast {m : ℕ | ∃ S : Finset A, S.card = m ∧ cov K S T} k
    minD G Finset.univ g → 0 < a → n ≤ a * g →
    (∀ i, ∀ x ∈ C i, ∀ y ∈ C i, x ≠ y → G.Adj x y) →
    (∀ x : V, a ≤ (Finset.univ.filter (fun i => x ∈ C i)).card) →
    ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (h : ℕ) (D : Finset (V × W)),
      minD H Finset.univ h → cov (G.boxProd H) D Finset.univ → g * h ≤ D.card) := by
  classical
  intro V _ _ G g a n C cov minD hg ha hn hc hcov W _ H h D hh hD
  choose A hAs hAc using fun x => Finset.exists_subset_card_eq (hcov x)
  let B : Fin n → Finset V := fun i => Finset.univ.filter (fun x => i ∈ A x)
  have hBC (i : Fin n) : B i ⊆ C i := by
    intro x hx
    exact (Finset.mem_filter.mp (hAs x (Finset.mem_filter.mp hx).2)).2
  have hBexact (x : V) : (Finset.univ.filter (fun i => x ∈ B i)).card = a := by
    have he : Finset.univ.filter (fun i => x ∈ B i) = A x := by
      ext i
      simp [B]
    rw [he, hAc]
  let I := Finset.univ.filter (fun i => (B i).Nonempty)
  let e := I.equivFin
  let C' : Fin I.card → Finset V := fun j => B (e.symm j).val
  have hC' (j : Fin I.card) : (C' j).Nonempty ∧
      ∀ x ∈ C' j, ∀ y ∈ C' j, x ≠ y → G.Adj x y := by
    refine ⟨(Finset.mem_filter.mp (e.symm j).property).2, ?_⟩
    intro x hx y hy hxy
    exact hc _ x (hBC _ hx) y (hBC _ hy) hxy
  have hExact (x : V) : (Finset.univ.filter (fun j => x ∈ C' j)).card = a := by
    rw [← hBexact x]
    apply Finset.card_bij (fun j _ => (e.symm j).val)
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
    · intro j hj k hk hjk
      apply e.symm.injective
      exact Subtype.ext hjk
    · intro i hi
      have hx := (Finset.mem_filter.mp hi).2
      let ii : I := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hx⟩⟩⟩
      refine ⟨e ii, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change x ∈ B (e.symm (e ii)).val
        simpa using hx
      · change (e.symm (e ii)).val = i
        simpa [ii] using congrArg Subtype.val (e.symm_apply_apply ii)
  have hI : I.card ≤ n := by
    simpa using Finset.card_le_univ I
  have hCap := Conjectures.Vizing.FractionalCliqueCoverCapacity V G g a I.card C'
    (by simpa [minD, cov] using hg) ha hC' hExact
  have heq : I.card = a*g := Nat.le_antisymm (hI.trans hn) hCap.1
  have hBound := hCap.2.2.2.2 W H h D (by simpa [minD, cov] using hh) (fun v => hD v (Finset.mem_univ _))
  rw [heq, Nat.sub_self, Nat.zero_add] at hBound
  have : a * (g*h) ≤ a * D.card := by simpa [Nat.mul_assoc] using hBound
  exact Nat.le_of_mul_le_mul_left this ha
