import Conjectures.CaccettaHaggkvist.SinkSccAndBaseCases
import Conjectures.CaccettaHaggkvist.ShenLargeOrderElimination
import Conjectures.CaccettaHaggkvist.OutdegreeTwoElimination
import Conjectures.CaccettaHaggkvist.VertexTransitiveElimination
import Conjectures.CaccettaHaggkvist.IndependenceTwoElimination
import Conjectures.CaccettaHaggkvist.HighOutConnectivityElimination

open Finset Conjectures.CaccettaHaggkvist

theorem Conjectures.CaccettaHaggkvist.ExactBranchFrontierEndpoint : (by
  classical
  exact
    (∀ (V : Type) [Fintype V] [Nonempty V],
      let Rel : Type := V → V → Prop
      let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
      let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i + 1))
      let Frontier : Rel → Finset V → Finset V := fun A X => Finset.univ.filter (fun y => y ∉ X ∧ ∃ x ∈ X, A x y)
      let Cycle : Rel → ℕ → Prop := fun A m => ∃ f : Fin m → V, Function.Injective f ∧ ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
      let Prem : Rel → ℕ → Prop := fun A r => 0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
      let Target : Rel → ℕ → Prop := fun A r => ∃ m, 2 ≤ m ∧ m ≤ (Fintype.card V + r - 1) / r ∧ Cycle A m
      let StrongConn : Rel → Prop := fun A => ∀ u v : V, u = v ∨ ∃ m, 0 < m ∧ Walk A m u v
      let Oriented : Rel → Prop := fun A => ∀ u v : V, A u v → ¬ A v u
      let VertexTrans : Rel → Prop := fun A =>
        ∀ u v : V, ∃ σ : Equiv.Perm V, σ u = v ∧ ∀ x y : V, (A (σ x) (σ y) ↔ A x y)
      let IndepTwo : Rel → Prop := fun A =>
        ∀ x y z : V, x ≠ y → y ≠ z → x ≠ z → A x y ∨ A y x ∨ A y z ∨ A z y ∨ A x z ∨ A z x
      ∀ A r, Prem A r → 3 ≤ r → StrongConn A → Oriented A → ¬ VertexTrans A → ¬ IndepTwo A →
        (∃ X : Finset V, X.Nonempty ∧ X ∪ Frontier A X ≠ Finset.univ ∧ (Frontier A X).card < r) →
        2 * r < Fintype.card V → Fintype.card V + 3 * r ≤ 2 * r * r → Target A r) →
    (∀ (V : Type) [Fintype V] [Nonempty V],
      let Rel : Type := V → V → Prop
      let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
      let Cycle : Rel → ℕ → Prop := fun A m => ∃ f : Fin m → V, Function.Injective f ∧ ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
      let Prem : Rel → ℕ → Prop := fun A r => 0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
      let Target : Rel → ℕ → Prop := fun A r => ∃ m, 2 ≤ m ∧ m ≤ (Fintype.card V + r - 1) / r ∧ Cycle A m
      ∀ A r, Prem A r → Target A r)) := by
  classical
  intro frontier V _ _ Rel Out Cycle Prem Target A r prem
  obtain ⟨⟨S, ne, closed, reach⟩, _, _⟩ := SinkSccAndBaseCases V A r prem
  let instS : Nonempty ↥S := ne.to_subtype
  let R : ↥S → ↥S → Prop := fun u v => A u.val v.val
  have hr : 0 < r := prem.1
  have loop (u : ↥S) : ¬ R u u := prem.2.1 _
  have deg (u : ↥S) : r ≤ (univ.filter (R u)).card := by
    have sub : Out A u.val ⊆ (univ.filter (R u)).image Subtype.val := by
      intro v hv
      have e : A u.val v := (mem_filter.mp hv).2
      exact mem_image.mpr ⟨⟨v, closed _ u.property v e⟩, mem_filter.mpr ⟨mem_univ _, e⟩, rfl⟩
    exact (prem.2.2 _).trans ((card_le_card sub).trans card_image_le)
  have conn (u v : ↥S) : u = v ∨ ∃ m : ℕ, 0 < m ∧ ∃ f : ℕ → ↥S,
      f 0 = u ∧ f m = v ∧ ∀ i < m, R (f i) (f (i+1)) := by
    rcases reach _ u.property _ v.property with e | ⟨m, hm, f, h0, hend, edges⟩
    · exact Or.inl (Subtype.ext e)
    have mem (i : ℕ) (hi : i ≤ m) : f i ∈ S := by
      induction i with
      | zero => rw [h0]; exact u.property
      | succ i ih => exact closed _ (ih (by omega)) _ (edges i hi)
    let g (i : ℕ) : ↥S := if h : i ≤ m then ⟨f i, mem i h⟩ else u
    have same (i : ℕ) (hi : i ≤ m) : (g i).val = f i := by simp [g, hi]
    refine Or.inr ⟨m, hm, g, Subtype.ext ((same 0 (by omega)).trans h0),
      Subtype.ext ((same m le_rfl).trans hend), ?_⟩
    intro i hi
    unfold R
    rw [same _ hi.le, same _ hi]
    exact edges i hi
  let Cy (m : ℕ) := ∃ g : Fin m → ↥S, Function.Injective g ∧
    ∀ i, R (g i) (g ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
  let N := Fintype.card ↥S
  have solve : ∃ m, 2 ≤ m ∧ m ≤ (N + r - 1) / r ∧ Cy m := by
    have base := SinkSccAndBaseCases ↥S R r ⟨hr, loop, deg⟩
    by_cases one : r = 1
    · subst r
      exact base.2.1 rfl
    by_cases two : r = 2
    · subst r
      exact OutdegreeTwoElimination ↥S R ⟨hr, loop, deg⟩
    have hr3 : 3 ≤ r := by omega
    by_cases large : 2*r*r + 1 ≤ N + 3*r
    · exact ShenLargeOrderElimination ↥S R r ⟨hr, loop, deg⟩ large
    have width : r < N := by
      let u : ↥S := Classical.choice inferInstance
      have sub : univ.filter (R u) ⊆ univ.erase u := by
        intro v hv
        refine mem_erase.mpr ⟨?_, mem_univ _⟩
        rintro rfl
        exact loop _ (mem_filter.mp hv).2
      have le := (deg u).trans (card_le_card sub)
      rw [card_erase_of_mem (mem_univ _), card_univ] at le
      unfold N
      omega
    have twoOK : 2 ≤ (N + r - 1) / r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
    by_contra fail
    have no2 : ¬ Cy 2 := fun c => fail ⟨2, le_rfl, twoOK, c⟩
    have sparse : 2*r < N := lt_of_not_ge (fun le => no2 (base.2.2 le))
    have orient (u v : ↥S) (e : R u v) (rev : R v u) : False := by
      have hne : u ≠ v := by rintro rfl; exact loop _ e
      apply no2
      refine ⟨![u, v], ?_, ?_⟩
      · intro i j
        fin_cases i <;> fin_cases j <;> simp [hne, Ne.symm hne]
      · intro i
        fin_cases i
        · exact e
        · exact rev
    apply fail
    apply frontier ↥S R r ⟨hr, loop, deg⟩ hr3 conn orient _ _ _ sparse (by omega)
    · exact fun vt => fail (VertexTransitiveElimination ↥S R r ⟨hr, loop, deg⟩ vt)
    · exact fun ind => fail (IndependenceTwoElimination ↥S R r ⟨hr, loop, deg⟩ ind)
    · by_contra! h
      exact fail (HighOutConnectivityElimination ↥S R r ⟨hr, loop, deg⟩ h)
  obtain ⟨m, lo, hi, g, inj, edges⟩ := solve
  have sub : N ≤ Fintype.card V := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  exact ⟨m, lo, hi.trans (Nat.div_le_div_right (by omega)), fun i => (g i).val,
    Subtype.val_injective.comp inj, edges⟩
