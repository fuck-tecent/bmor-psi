import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.Core
import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4PlanarSep.PermOrbits

/-!
# Euler Inequality and Deletion Operations for Combinatorial Dart Maps

Proves:
- Basic `DartMap` invariants (even dart count, `SameComp` / `SameFace` equivalences)
- `deleteEdge` and exact `eulerDefect` change (`0` or `+2`)
- `dartMap_euler_le_internal`: `V - E + F ≤ 2 * C` for every finite `DartMap`
- `deleteEdge_isPlanar` and `planar_not_sameFace_of_not_bridge`
- `deleteIsolated` and `exists_induced_planar_submap`
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4PlanarSep

open Conjectures.Cuts.Refute386f98f1c42de874af53aaf5

section BasicDartMap

lemma nat_card_option {α : Type} [Finite α] :
    Nat.card (Option α) = Nat.card α + 1 := by
  cases nonempty_fintype α
  simp [Nat.card_eq_fintype_card]

lemma dm_α_inv_eq (M : DartMap) : M.α⁻¹ = M.α := by
  apply Equiv.ext
  intro d
  apply M.α.injective
  rw [perm_apply_inv, M.α_invol]

lemma dm_src_σ_inv (M : DartMap) (d : M.D) : M.src (M.σ⁻¹ d) = M.src d := by
  have h := M.src_σ (M.σ⁻¹ d)
  rw [perm_apply_inv] at h
  exact h.symm

lemma dm_src_σ_pow (M : DartMap) (k : ℕ) (d : M.D) : M.src ((M.σ ^ k) d) = M.src d := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, M.src_σ, ih]

lemma dm_sameOrbit_σ_iff (M : DartMap) (d₁ d₂ : M.D) :
    SameOrbit M.σ d₁ d₂ ↔ M.src d₁ = M.src d₂ := by
  constructor
  · rintro ⟨k, rfl⟩
    exact (dm_src_σ_pow M k d₁).symm
  · exact M.σ_trans d₁ d₂

lemma dm_φ_apply (M : DartMap) (d : M.D) : M.φ d = M.α (M.σ⁻¹ d) := rfl

lemma dm_φ_σ (M : DartMap) (d : M.D) : M.φ (M.σ d) = M.α d := by
  rw [dm_φ_apply, perm_inv_apply]

lemma dm_φ_inv_apply (M : DartMap) (d : M.D) : M.φ⁻¹ d = M.σ (M.α d) := by
  change (M.α * M.σ⁻¹)⁻¹ d = M.σ (M.α d)
  rw [mul_inv_rev, inv_inv, dm_α_inv_eq M]
  rfl

lemma dm_sameFace_eq_sameOrbit (M : DartMap) : M.SameFace = SameOrbit M.φ := rfl

lemma dm_numDartFaces_eq_numOrbits (M : DartMap) : M.numDartFaces = numOrbits M.φ := rfl

lemma dm_sameFace_σ_α (M : DartMap) (d : M.D) : M.SameFace (M.σ d) (M.α d) :=
  ⟨1, by simpa using dm_φ_σ M d⟩

lemma dm_card_D_even (M : DartMap) : Even (Fintype.card M.D) := by
  let e : M.D ≃ Fin (Fintype.card M.D) := Fintype.equivFin M.D
  let A : Finset M.D := Finset.univ.filter (fun d => (e d).1 < (e (M.α d)).1)
  let B : Finset M.D := Finset.univ.filter (fun d => (e (M.α d)).1 < (e d).1)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro d hA hB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
    omega
  have hunion : A ∪ B = Finset.univ := by
    ext d
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hne : (e d).1 ≠ (e (M.α d)).1 := by
      intro h
      exact M.α_ne_self d (e.injective (Fin.ext h)).symm
    omega
  have hcard_eq : A.card = B.card := by
    refine Finset.card_bij (fun d _ => M.α d) ?_ ?_ ?_
    · intro d hd
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, M.α_invol] at hd ⊢
      exact hd
    · intro d₁ _ d₂ _ h
      exact M.α.injective h
    · intro d hd
      refine ⟨M.α d, ?_, M.α_invol d⟩
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, M.α_invol] at hd ⊢
      exact hd
  refine ⟨A.card, ?_⟩
  have htot : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, hcard_eq] at htot
  omega

lemma dm_two_mul_numEdges (M : DartMap) : 2 * M.numEdges = Fintype.card M.D := by
  rcases dm_card_D_even M with ⟨k, hk⟩
  dsimp only [DartMap.numEdges]
  omega

lemma dm_adj_symm (M : DartMap) {u v : M.V} (h : M.Adj u v) : M.Adj v u := by
  rcases h with ⟨d, rfl, rfl⟩
  exact ⟨M.α d, rfl, by rw [M.α_invol]⟩

lemma dm_sameComp_refl (M : DartMap) (u : M.V) : M.SameComp u u :=
  Relation.ReflTransGen.refl

lemma dm_sameComp_trans (M : DartMap) {u v w : M.V}
    (h1 : M.SameComp u v) (h2 : M.SameComp v w) : M.SameComp u w :=
  Relation.ReflTransGen.trans h1 h2

lemma dm_sameComp_symm (M : DartMap) {u v : M.V} (h : M.SameComp u v) :
    M.SameComp v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (dm_adj_symm M hstep)) ih

lemma dm_sameComp_equivalence (M : DartMap) : Equivalence M.SameComp where
  refl := dm_sameComp_refl M
  symm := fun h => dm_sameComp_symm M h
  trans := fun h1 h2 => dm_sameComp_trans M h1 h2

lemma dm_sameComp_iff_quot_eq (M : DartMap) (u v : M.V) :
    M.SameComp u v ↔ Quot.mk M.SameComp u = Quot.mk M.SameComp v := by
  constructor
  · exact Quot.sound
  · intro h
    let s : Setoid M.V := ⟨M.SameComp, dm_sameComp_equivalence M⟩
    exact Quotient.exact (s := s) h

lemma dm_sameComp_src_α (M : DartMap) (d : M.D) :
    M.SameComp (M.src d) (M.src (M.α d)) :=
  Relation.ReflTransGen.single ⟨d, rfl, rfl⟩

lemma dm_sameComp_src_φ (M : DartMap) (d : M.D) :
    M.SameComp (M.src d) (M.src (M.φ d)) := by
  rw [dm_φ_apply, ← dm_src_σ_inv M d]
  exact dm_sameComp_src_α M (M.σ⁻¹ d)

lemma dm_sameComp_of_sameFace (M : DartMap) {d₁ d₂ : M.D} (h : M.SameFace d₁ d₂) :
    M.SameComp (M.src d₁) (M.src d₂) := by
  rcases h with ⟨k, rfl⟩
  induction k with
  | zero => exact dm_sameComp_refl M _
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact dm_sameComp_trans M ih (dm_sameComp_src_φ M _)

/-- Euler defect `V - E + F - 2 * C`. Always `≤ 0`, and `= 0` iff planar. -/
noncomputable def eulerDefect (M : DartMap) : ℤ :=
  (Fintype.card M.V : ℤ) - (M.numEdges : ℤ) + (M.numFaces : ℤ) - 2 * (M.numComponents : ℤ)

lemma isPlanar_iff_eulerDefect (M : DartMap) : M.IsPlanar ↔ eulerDefect M = 0 := by
  simp only [DartMap.IsPlanar, eulerDefect]
  omega

lemma eulerDefect_of_isEmpty_D (M : DartMap) [IsEmpty M.D] :
    eulerDefect M = 0 := by
  have hE : M.numEdges = 0 := by
    simp [DartMap.numEdges, Fintype.card_eq_zero]
  have hDF : M.numDartFaces = 0 :=
    numOrbits_eq_zero_of_isEmpty M.φ
  have hIso : M.numIsolated = Fintype.card M.V := by
    simp [DartMap.numIsolated]
  have hComp : M.numComponents = Fintype.card M.V := by
    have hsc : ∀ u v : M.V, M.SameComp u v ↔ u = v := by
      intro u v
      constructor
      · intro h
        induction h with
        | refl => rfl
        | tail _ hstep _ =>
          rcases hstep with ⟨d, _, _⟩
          exact isEmptyElim d
      · rintro rfl
        exact dm_sameComp_refl M u
    let eqv : Quot M.SameComp ≃ M.V :=
      { toFun := Quot.lift id (fun u v h => (hsc u v).mp h)
        invFun := Quot.mk _
        left_inv := fun c => Quot.inductionOn c (fun _ => rfl)
        right_inv := fun _ => rfl }
    rw [DartMap.numComponents, Nat.card_congr eqv, Nat.card_eq_fintype_card]
  simp only [eulerDefect, DartMap.numFaces, hE, hDF, hIso, hComp]
  omega

end BasicDartMap

section DeleteEdge

/-- Intermediate permutation `σ₁` detaching `d₀` from `M.σ`. -/
def delσ1 (M : DartMap) (d₀ : M.D) : Equiv.Perm M.D :=
  detach d₀ M.σ

/-- Intermediate permutation `σ₂` detaching `M.α d₀` from `delσ1 M d₀`. -/
def delσ2 (M : DartMap) (d₀ : M.D) : Equiv.Perm M.D :=
  detach (M.α d₀) (delσ1 M d₀)

lemma delσ1_self (M : DartMap) (d₀ : M.D) : delσ1 M d₀ d₀ = d₀ :=
  detach_self d₀ M.σ

lemma delσ1_src (M : DartMap) (d₀ d : M.D) : M.src (delσ1 M d₀ d) = M.src d := by
  by_cases hd : d = d₀
  · rw [hd, delσ1_self]
  · rw [delσ1, detach_of_ne d₀ M.σ hd]
    split_ifs with h
    · rw [M.src_σ, ← h, M.src_σ]
    · exact M.src_σ d

lemma delσ1_inv_src (M : DartMap) (d₀ d : M.D) : M.src ((delσ1 M d₀)⁻¹ d) = M.src d := by
  have h := delσ1_src M d₀ ((delσ1 M d₀)⁻¹ d)
  rw [perm_apply_inv] at h
  exact h.symm

lemma delσ2_self_α (M : DartMap) (d₀ : M.D) : delσ2 M d₀ (M.α d₀) = M.α d₀ :=
  detach_self (M.α d₀) (delσ1 M d₀)

lemma delσ2_self (M : DartMap) (d₀ : M.D) : delσ2 M d₀ d₀ = d₀ := by
  have hne : d₀ ≠ M.α d₀ := (M.α_ne_self d₀).symm
  rw [delσ2, detach_of_ne (M.α d₀) (delσ1 M d₀) hne, delσ1_self]
  simp [hne]

lemma delσ2_src (M : DartMap) (d₀ d : M.D) : M.src (delσ2 M d₀ d) = M.src d := by
  by_cases hd : d = M.α d₀
  · rw [hd, delσ2_self_α]
  · rw [delσ2, detach_of_ne (M.α d₀) (delσ1 M d₀) hd]
    split_ifs with h
    · rw [delσ1_src, ← h, delσ1_src]
    · exact delσ1_src M d₀ d

lemma delσ2_preserves_sub (M : DartMap) (d₀ d : M.D) :
    (delσ2 M d₀ d ≠ d₀ ∧ delσ2 M d₀ d ≠ M.α d₀) ↔ (d ≠ d₀ ∧ d ≠ M.α d₀) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun heq => h1 (by rw [heq, delσ2_self]),
            fun heq => h2 (by rw [heq, delσ2_self_α])⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun heq => h1 ((delσ2 M d₀).injective (heq.trans (delσ2_self M d₀).symm)),
            fun heq => h2 ((delσ2 M d₀).injective (heq.trans (delσ2_self_α M d₀).symm))⟩

lemma delσ2_sameOrbit_iff (M : DartMap) (d₀ : M.D)
    (d₁ d₂ : {d : M.D // d ≠ d₀ ∧ d ≠ M.α d₀}) :
    SameOrbit (restrictPerm (delσ2 M d₀) (fun d => d ≠ d₀ ∧ d ≠ M.α d₀)
      (delσ2_preserves_sub M d₀)) d₁ d₂ ↔ M.src d₁.1 = M.src d₂.1 := by
  rw [sameOrbit_restrictPerm_iff]
  have h1 : SameOrbit (delσ2 M d₀) d₁.1 d₂.1 ↔
      SameOrbit (bypass (M.α d₀) (delσ1 M d₀)) ⟨d₁.1, d₁.2.2⟩ ⟨d₂.1, d₂.2.2⟩ := by
    symm
    exact sameOrbit_restrictPerm_iff (delσ2 M d₀) (fun d => d ≠ M.α d₀) _ _ _
  rw [h1, sameOrbit_bypass_iff]
  have h2 : SameOrbit (delσ1 M d₀) d₁.1 d₂.1 ↔
      SameOrbit (bypass d₀ M.σ) ⟨d₁.1, d₁.2.1⟩ ⟨d₂.1, d₂.2.1⟩ := by
    symm
    exact sameOrbit_restrictPerm_iff (delσ1 M d₀) (fun d => d ≠ d₀) _ _ _
  rw [h2, sameOrbit_bypass_iff]
  exact dm_sameOrbit_σ_iff M d₁.1 d₂.1

/-- Delete the undirected edge `{d₀, M.α d₀}` from a `DartMap`. -/
def deleteEdge (M : DartMap) (d₀ : M.D) : DartMap where
  V := M.V
  finV := M.finV
  decV := M.decV
  D := {d : M.D // d ≠ d₀ ∧ d ≠ M.α d₀}
  finD := inferInstance
  decD := inferInstance
  src d := M.src d.1
  α := restrictPerm M.α (fun d => d ≠ d₀ ∧ d ≠ M.α d₀) (by
    intro d
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun heq => h2 (by rw [heq]),
              fun heq => h1 (by rw [heq, M.α_invol])⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun heq => h2 (by rw [← M.α_invol d, heq]),
              fun heq => h1 (M.α.injective heq)⟩)
  σ := restrictPerm (delσ2 M d₀) (fun d => d ≠ d₀ ∧ d ≠ M.α d₀) (delσ2_preserves_sub M d₀)
  α_invol d := Subtype.ext (M.α_invol d.1)
  α_ne_self d h := M.α_ne_self d.1 (congrArg Subtype.val h)
  src_σ d := delσ2_src M d₀ d.1
  σ_trans d₁ d₂ h := (delσ2_sameOrbit_iff M d₀ d₁ d₂).mpr h

lemma deleteEdge_card_D (M : DartMap) (d₀ : M.D) :
    Fintype.card (deleteEdge M d₀).D + 2 = Fintype.card M.D := by
  have hcard : Fintype.card (deleteEdge M d₀).D =
      (Finset.univ.filter (fun d : M.D => d ≠ d₀ ∧ d ≠ M.α d₀)).card :=
    Fintype.card_subtype _
  have hcomp : (Finset.univ.filter (fun d : M.D => d ≠ d₀ ∧ d ≠ M.α d₀)) =
      Finset.univ \ ({d₀, M.α d₀} : Finset M.D) := by
    ext d
    simp [not_or]
  rw [hcard, hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Finset.card_pair (M.α_ne_self d₀).symm]
  have hle : 2 ≤ Fintype.card M.D := by
    have : ({d₀, M.α d₀} : Finset M.D).card ≤ Fintype.card M.D := Finset.card_le_univ _
    rw [Finset.card_pair (M.α_ne_self d₀).symm] at this
    exact this
  omega

lemma deleteEdge_numEdges (M : DartMap) (d₀ : M.D) :
    (deleteEdge M d₀).numEdges + 1 = M.numEdges := by
  have h1 := dm_two_mul_numEdges (deleteEdge M d₀)
  have h2 := dm_two_mul_numEdges M
  have h3 := deleteEdge_card_D M d₀
  omega

/-- Auxiliary face permutation `φ₁ = M.α * (delσ1 M d₀)⁻¹`. -/
def delφ1 (M : DartMap) (d₀ : M.D) : Equiv.Perm M.D :=
  M.α * (delσ1 M d₀)⁻¹

/-- Auxiliary face permutation `φ₂ = M.α * (delσ2 M d₀)⁻¹`. -/
def delφ2 (M : DartMap) (d₀ : M.D) : Equiv.Perm M.D :=
  M.α * (delσ2 M d₀)⁻¹

lemma delφ1_eq (M : DartMap) (d₀ : M.D) :
    delφ1 M d₀ = Equiv.swap (M.α d₀) (M.φ d₀) * M.φ := by
  apply Equiv.ext
  intro d
  change M.α ((detach d₀ M.σ)⁻¹ d) = Equiv.swap (M.α d₀) (M.φ d₀) (M.α (M.σ⁻¹ d))
  rw [detach_inv, Equiv.Perm.mul_apply]
  have hconj : ∀ x : M.D,
      M.α (Equiv.swap d₀ (M.σ⁻¹ d₀) x) = Equiv.swap (M.α d₀) (M.α (M.σ⁻¹ d₀)) (M.α x) := by
    intro x
    by_cases h1 : x = d₀
    · subst h1; simp
    · by_cases h2 : x = M.σ⁻¹ d₀
      · subst h2; simp
      · have h1' : M.α x ≠ M.α d₀ := fun h => h1 (M.α.injective h)
        have h2' : M.α x ≠ M.α (M.σ⁻¹ d₀) := fun h => h2 (M.α.injective h)
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2']
  exact hconj (M.σ⁻¹ d)

lemma delφ1_apply_d0 (M : DartMap) (d₀ : M.D) : delφ1 M d₀ d₀ = M.α d₀ := by
  change M.α ((delσ1 M d₀)⁻¹ d₀) = M.α d₀
  have hinv : (delσ1 M d₀)⁻¹ d₀ = d₀ := by
    apply (delσ1 M d₀).injective
    rw [perm_apply_inv, delσ1_self]
  rw [hinv]

lemma delφ2_eq (M : DartMap) (d₀ : M.D) :
    delφ2 M d₀ = Equiv.swap d₀ (delφ1 M d₀ (M.α d₀)) * delφ1 M d₀ := by
  apply Equiv.ext
  intro d
  change M.α ((detach (M.α d₀) (delσ1 M d₀))⁻¹ d) =
    Equiv.swap d₀ (M.α ((delσ1 M d₀)⁻¹ (M.α d₀))) (M.α ((delσ1 M d₀)⁻¹ d))
  rw [detach_inv, Equiv.Perm.mul_apply]
  have hconj : ∀ x : M.D,
      M.α (Equiv.swap (M.α d₀) ((delσ1 M d₀)⁻¹ (M.α d₀)) x) =
      Equiv.swap d₀ (M.α ((delσ1 M d₀)⁻¹ (M.α d₀))) (M.α x) := by
    intro x
    by_cases h1 : x = M.α d₀
    · subst h1; simp [M.α_invol]
    · by_cases h2 : x = (delσ1 M d₀)⁻¹ (M.α d₀)
      · subst h2; simp [M.α_invol]
      · have h1' : M.α x ≠ d₀ := fun h => h1 (by rw [← h, M.α_invol])
        have h2' : M.α x ≠ M.α ((delσ1 M d₀)⁻¹ (M.α d₀)) := fun h => h2 (M.α.injective h)
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2']
  exact hconj ((delσ1 M d₀)⁻¹ d)

lemma delφ2_apply_d0 (M : DartMap) (d₀ : M.D) : delφ2 M d₀ d₀ = M.α d₀ := by
  change M.α ((delσ2 M d₀)⁻¹ d₀) = M.α d₀
  have hinv : (delσ2 M d₀)⁻¹ d₀ = d₀ := by
    apply (delσ2 M d₀).injective
    rw [perm_apply_inv, delσ2_self]
  rw [hinv]

lemma delφ2_apply_α (M : DartMap) (d₀ : M.D) : delφ2 M d₀ (M.α d₀) = d₀ := by
  change M.α ((delσ2 M d₀)⁻¹ (M.α d₀)) = d₀
  have hinv : (delσ2 M d₀)⁻¹ (M.α d₀) = M.α d₀ := by
    apply (delσ2 M d₀).injective
    rw [perm_apply_inv, delσ2_self_α]
  rw [hinv, M.α_invol]

lemma deleteEdge_numDartFaces_add_one (M : DartMap) (d₀ : M.D) :
    (deleteEdge M d₀).numDartFaces + 1 = numOrbits (delφ2 M d₀) := by
  let P : M.D → Prop := fun d => d ≠ d₀ ∧ d ≠ M.α d₀
  have hP : ∀ d, P (delφ2 M d₀ d) ↔ P d := by
    intro d
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun heq => h2 (by rw [heq, delφ2_apply_d0]),
              fun heq => h1 (by rw [heq, delφ2_apply_α])⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun heq => h2 ((delφ2 M d₀).injective (heq.trans (delφ2_apply_α M d₀).symm)),
              fun heq => h1 ((delφ2 M d₀).injective (heq.trans (delφ2_apply_d0 M d₀).symm))⟩
  have hsplit := numOrbits_split (delφ2 M d₀) P hP
  have hmatch : restrictPerm (delφ2 M d₀) P hP = (deleteEdge M d₀).φ := by
    apply Equiv.ext
    intro d
    apply Subtype.ext
    rfl
  have hone : numOrbits (restrictPerm (delφ2 M d₀) (fun d => ¬ P d)
      (fun d => not_congr (hP d))) = 1 := by
    let q2 := restrictPerm (delφ2 M d₀) (fun d => ¬ P d) (fun d => not_congr (hP d))
    have hd0_mem : ¬ P d₀ := fun h => h.1 rfl
    have : Unique (Quot (SameOrbit q2)) :=
      { default := Quot.mk _ ⟨d₀, hd0_mem⟩
        uniq := by
          intro c
          refine Quot.inductionOn c ?_
          intro x
          have hx : x.1 = d₀ ∨ x.1 = M.α d₀ := by
            by_cases h1 : x.1 = d₀
            · exact Or.inl h1
            · right
              by_contra h2
              exact x.2 ⟨h1, h2⟩
          rcases hx with hx1 | hx2
          · have : x = ⟨d₀, hd0_mem⟩ := Subtype.ext hx1
            rw [this]
          · apply Quot.sound
            rw [sameOrbit_restrictPerm_iff]
            exact ⟨1, by simpa [hx2] using delφ2_apply_α M d₀⟩ }
    exact Nat.card_unique
  rw [hsplit, hmatch, hone]
  rfl

lemma numOrbits_delφ2_eq (M : DartMap) (d₀ : M.D) :
    (deleteEdge M d₀).numDartFaces + (if delσ1 M d₀ (M.α d₀) = M.α d₀ then 1 else 0) =
      numOrbits (delφ1 M d₀) := by
  have hbase := deleteEdge_numDartFaces_add_one M d₀
  by_cases hfix : delσ1 M d₀ (M.α d₀) = M.α d₀
  · simp only [hfix, ↓reduceIte]
    have hinv : (delσ1 M d₀)⁻¹ (M.α d₀) = M.α d₀ := by
      apply (delσ1 M d₀).injective
      rw [perm_apply_inv, hfix]
    have hφ1_α : delφ1 M d₀ (M.α d₀) = d₀ := by
      change M.α ((delσ1 M d₀)⁻¹ (M.α d₀)) = d₀
      rw [hinv, M.α_invol]
    have hφ2 : delφ2 M d₀ = delφ1 M d₀ := by
      apply Equiv.ext
      intro d
      simp [delφ2_eq, hφ1_α]
    rw [hφ2] at hbase
    exact hbase
  · simp only [hfix, ↓reduceIte, add_zero]
    have hne : d₀ ≠ delφ1 M d₀ (M.α d₀) := by
      intro heq
      apply hfix
      have h1 : (delσ1 M d₀)⁻¹ (M.α d₀) = M.α d₀ := by
        apply M.α.injective
        rw [M.α_invol]
        exact heq.symm
      calc
        delσ1 M d₀ (M.α d₀) = delσ1 M d₀ ((delσ1 M d₀)⁻¹ (M.α d₀)) := by rw [h1]
        _ = M.α d₀ := perm_apply_inv _ _
    have hsame : SameOrbit (delφ1 M d₀) d₀ (delφ1 M d₀ (M.α d₀)) := by
      refine ⟨2, ?_⟩
      rw [pow_two, Equiv.Perm.mul_apply, delφ1_apply_d0]
    have hstep := numOrbits_swap_mul_same (delφ1 M d₀) hne hsame
    rw [← delφ2_eq] at hstep
    omega

lemma deleteEdge_numIsolated (M : DartMap) (d₀ : M.D) :
    (deleteEdge M d₀).numIsolated =
      M.numIsolated +
        (if M.σ d₀ = d₀ then 1 else 0) +
        (if delσ1 M d₀ (M.α d₀) = M.α d₀ then 1 else 0) := by
  let S_old := Finset.univ.filter (fun v : M.V => ∀ d : M.D, M.src d ≠ v)
  let S_new := Finset.univ.filter (fun v : M.V =>
    ∀ d : {d : M.D // d ≠ d₀ ∧ d ≠ M.α d₀}, M.src d.1 ≠ v)
  have hsub : S_old ⊆ S_new := by
    intro v hv
    simp only [S_old, S_new, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    intro d
    exact hv d.1
  have hcard_split : S_new.card = S_old.card + (S_new \ S_old).card := by
    have := Finset.card_sdiff_add_card_eq_card hsub
    omega
  change S_new.card = S_old.card + _ + _
  rw [hcard_split, add_assoc]
  congr 1
  have hmem_diff : ∀ v : M.V, v ∈ S_new \ S_old ↔
      (v = M.src d₀ ∨ v = M.src (M.α d₀)) ∧
      ∀ d : M.D, M.src d = v → d = d₀ ∨ d = M.α d₀ := by
    intro v
    simp only [Finset.mem_sdiff, S_new, S_old, Finset.mem_filter, Finset.mem_univ, true_and,
      not_forall, not_not]
    constructor
    · rintro ⟨h1, ⟨d, hd⟩⟩
      have hall : ∀ d' : M.D, M.src d' = v → d' = d₀ ∨ d' = M.α d₀ := by
        intro d' hd'
        by_contra hne
        push Not at hne
        exact h1 ⟨d', hne⟩ hd'
      rcases hall d hd with rfl | rfl
      · exact ⟨Or.inl hd.symm, hall⟩
      · exact ⟨Or.inr hd.symm, hall⟩
    · rintro ⟨hv, hall⟩
      refine ⟨?_, ?_⟩
      · intro d hd
        rcases hall d.1 hd with h | h
        · exact d.2.1 h
        · exact d.2.2 h
      · rcases hv with rfl | rfl
        · exact ⟨d₀, rfl⟩
        · exact ⟨M.α d₀, rfl⟩
  have hfix0_iff : M.σ d₀ = d₀ ↔ ∀ d : M.D, M.src d = M.src d₀ → d = d₀ := by
    constructor
    · intro hfix d hd
      rcases M.σ_trans d₀ d hd.symm with ⟨k, hk⟩
      have hpow : ∀ n : ℕ, (M.σ ^ n) d₀ = d₀ := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
      rw [← hk, hpow k]
    · intro hall
      exact hall (M.σ d₀) (M.src_σ d₀)
  have hfix1_iff : delσ1 M d₀ (M.α d₀) = M.α d₀ ↔
      ∀ d : M.D, M.src d = M.src (M.α d₀) → d = d₀ ∨ d = M.α d₀ := by
    constructor
    · intro hfix d hd
      by_cases hd0 : d = d₀
      · exact Or.inl hd0
      · right
        have horb : SameOrbit (bypass d₀ M.σ) ⟨M.α d₀, M.α_ne_self d₀⟩ ⟨d, hd0⟩ :=
          (sameOrbit_bypass_iff d₀ M.σ _ _).mpr ((dm_sameOrbit_σ_iff M _ _).mpr hd.symm)
        rcases horb with ⟨k, hk⟩
        have hstep : bypass d₀ M.σ ⟨M.α d₀, M.α_ne_self d₀⟩ =
            ⟨M.α d₀, M.α_ne_self d₀⟩ := by
          apply Subtype.ext
          change delσ1 M d₀ (M.α d₀) = M.α d₀
          exact hfix
        have hpow : ∀ n : ℕ, (bypass d₀ M.σ ^ n) ⟨M.α d₀, M.α_ne_self d₀⟩ =
            ⟨M.α d₀, M.α_ne_self d₀⟩ := by
          intro n
          induction n with
          | zero => rfl
          | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hstep]
        rw [hpow k] at hk
        exact (congrArg Subtype.val hk).symm
    · intro hall
      have hsrc : M.src (delσ1 M d₀ (M.α d₀)) = M.src (M.α d₀) := delσ1_src M d₀ (M.α d₀)
      rcases hall _ hsrc with h0 | hα
      · exfalso
        have : M.α d₀ = d₀ := (delσ1 M d₀).injective (h0.trans (delσ1_self M d₀).symm)
        exact M.α_ne_self d₀ this
      · exact hα
  by_cases h0 : M.σ d₀ = d₀
  · have hsrc_ne : M.src d₀ ≠ M.src (M.α d₀) := by
      intro heq
      exact M.α_ne_self d₀ (hfix0_iff.mp h0 (M.α d₀) heq.symm)
    by_cases h1 : delσ1 M d₀ (M.α d₀) = M.α d₀
    · simp only [h0, h1, ↓reduceIte]
      have hset : S_new \ S_old = {M.src d₀, M.src (M.α d₀)} := by
        ext v
        rw [hmem_diff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun h => h.1
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, fun d hd => Or.inl (hfix0_iff.mp h0 d hd)⟩
          · exact ⟨Or.inr rfl, hfix1_iff.mp h1⟩
      rw [hset, Finset.card_pair hsrc_ne]
    · simp only [h0, h1, ↓reduceIte, add_zero]
      have hset : S_new \ S_old = {M.src d₀} := by
        ext v
        rw [hmem_diff, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hall⟩
          · rfl
          · exact (h1 (hfix1_iff.mpr hall)).elim
        · rintro rfl
          exact ⟨Or.inl rfl, fun d hd => Or.inl (hfix0_iff.mp h0 d hd)⟩
      rw [hset, Finset.card_singleton]
  · by_cases h1 : delσ1 M d₀ (M.α d₀) = M.α d₀
    · simp only [h0, h1, ↓reduceIte, zero_add]
      have hset : S_new \ S_old = {M.src (M.α d₀)} := by
        ext v
        rw [hmem_diff, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hall⟩
          · by_contra hne
            apply h0
            apply hfix0_iff.mpr
            intro d hd
            rcases hall d hd with h | h
            · exact h
            · exact (hne (hd.symm.trans (congrArg M.src h))).elim
          · rfl
        · rintro rfl
          exact ⟨Or.inr rfl, hfix1_iff.mp h1⟩
      rw [hset, Finset.card_singleton]
    · simp only [h0, h1, ↓reduceIte, add_zero]
      have hset : S_new \ S_old = ∅ := by
        ext v
        rw [hmem_diff]
        simp only [Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl) hall
        · by_cases hsame : M.src d₀ = M.src (M.α d₀)
          · exact h1 (hfix1_iff.mpr (hsame ▸ hall))
          · apply h0
            apply hfix0_iff.mpr
            intro d hd
            rcases hall d hd with h | h
            · exact h
            · exact (hsame (hd.symm.trans (congrArg M.src h))).elim
        · exact h1 (hfix1_iff.mpr hall)
      rw [hset, Finset.card_empty]

lemma deleteEdge_numFaces_eq (M : DartMap) (d₀ : M.D) :
    (deleteEdge M d₀).numFaces =
      numOrbits (delφ1 M d₀) + M.numIsolated + (if M.σ d₀ = d₀ then 1 else 0) := by
  have h1 := numOrbits_delφ2_eq M d₀
  have h2 := deleteEdge_numIsolated M d₀
  dsimp only [DartMap.numFaces]
  omega

lemma deleteEdge_adj_iff (M : DartMap) (d₀ : M.D) (u v : M.V) :
    (deleteEdge M d₀).Adj u v ↔
      ∃ d : M.D, d ≠ d₀ ∧ d ≠ M.α d₀ ∧ M.src d = u ∧ M.src (M.α d) = v := by
  constructor
  · rintro ⟨d, h1, h2⟩
    exact ⟨d.1, d.2.1, d.2.2, h1, h2⟩
  · rintro ⟨d, h1, h2, h3, h4⟩
    exact ⟨⟨d, h1, h2⟩, h3, h4⟩

lemma deleteEdge_sameComp_imp (M : DartMap) (d₀ : M.D) {u v : M.V}
    (h : (deleteEdge M d₀).SameComp u v) : M.SameComp u v := by
  induction h with
  | refl => exact dm_sameComp_refl M _
  | tail _ hstep ih =>
    rcases (deleteEdge_adj_iff M d₀ _ _).mp hstep with ⟨d, _, _, rfl, rfl⟩
    exact dm_sameComp_trans M ih (dm_sameComp_src_α M d)

lemma deleteEdge_numComponents_of_sameComp (M : DartMap) (d₀ : M.D)
    (hsc : (deleteEdge M d₀).SameComp (M.src d₀) (M.src (M.α d₀))) :
    (deleteEdge M d₀).numComponents = M.numComponents := by
  have hiff : ∀ x y : M.V, (deleteEdge M d₀).SameComp x y ↔ M.SameComp x y := by
    intro x y
    constructor
    · exact deleteEdge_sameComp_imp M d₀
    · intro h
      induction h with
      | refl => exact dm_sameComp_refl (deleteEdge M d₀) _
      | tail _ hstep ih =>
        rcases hstep with ⟨d, rfl, rfl⟩
        by_cases h1 : d = d₀
        · rw [h1] at ih ⊢
          exact dm_sameComp_trans (deleteEdge M d₀) ih hsc
        · by_cases h2 : d = M.α d₀
          · rw [h2] at ih ⊢
            rw [M.α_invol]
            exact dm_sameComp_trans (deleteEdge M d₀) ih
              (dm_sameComp_symm (deleteEdge M d₀) hsc)
          · exact dm_sameComp_trans (deleteEdge M d₀) ih
              (Relation.ReflTransGen.single ((deleteEdge_adj_iff M d₀ _ _).mpr
                ⟨d, h1, h2, rfl, rfl⟩))
  let eqv : Quot (deleteEdge M d₀).SameComp ≃ Quot M.SameComp :=
    { toFun := Quot.lift (Quot.mk _) (fun _ _ h => Quot.sound ((hiff _ _).mp h))
      invFun := Quot.lift (Quot.mk _) (fun _ _ h => Quot.sound ((hiff _ _).mpr h))
      left_inv := fun c => Quot.inductionOn c (fun _ => rfl)
      right_inv := fun c => Quot.inductionOn c (fun _ => rfl) }
  exact Nat.card_congr eqv

lemma deleteEdge_numComponents_of_not_sameComp (M : DartMap) (d₀ : M.D)
    (hns : ¬ (deleteEdge M d₀).SameComp (M.src d₀) (M.src (M.α d₀))) :
    (deleteEdge M d₀).numComponents = M.numComponents + 1 := by
  classical
  let M' := deleteEdge M d₀
  let u := M.src d₀
  let v := M.src (M.α d₀)
  have hM_iff : ∀ x y : M.V, M.SameComp x y ↔
      M'.SameComp x y ∨
      (M'.SameComp x u ∧ M'.SameComp v y) ∨
      (M'.SameComp x v ∧ M'.SameComp u y) := by
    intro x y
    constructor
    · intro h
      induction h with
      | refl => exact Or.inl (dm_sameComp_refl M' _)
      | tail _ hstep ih =>
        rcases hstep with ⟨d, rfl, rfl⟩
        by_cases h1 : d = d₀
        · rw [h1] at ih ⊢
          rcases ih with h | ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inr (Or.inl ⟨h, dm_sameComp_refl M' _⟩)
          · exact (hns (dm_sameComp_symm M' hb)).elim
          · exact Or.inl (dm_sameComp_trans M' ha (dm_sameComp_refl M' _))
        · by_cases h2 : d = M.α d₀
          · rw [h2] at ih ⊢
            rw [M.α_invol]
            rcases ih with h | ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exact Or.inr (Or.inr ⟨h, dm_sameComp_refl M' _⟩)
            · exact Or.inl (dm_sameComp_trans M' ha (dm_sameComp_refl M' _))
            · exact (hns hb).elim
          · have hadj : M'.SameComp (M.src d) (M.src (M.α d)) :=
              Relation.ReflTransGen.single ((deleteEdge_adj_iff M d₀ _ _).mpr
                ⟨d, h1, h2, rfl, rfl⟩)
            rcases ih with h | ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exact Or.inl (dm_sameComp_trans M' h hadj)
            · exact Or.inr (Or.inl ⟨ha, dm_sameComp_trans M' hb hadj⟩)
            · exact Or.inr (Or.inr ⟨ha, dm_sameComp_trans M' hb hadj⟩)
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact deleteEdge_sameComp_imp M d₀ h
      · exact dm_sameComp_trans M (deleteEdge_sameComp_imp M d₀ h1)
          (dm_sameComp_trans M (dm_sameComp_src_α M d₀) (deleteEdge_sameComp_imp M d₀ h2))
      · exact dm_sameComp_trans M (deleteEdge_sameComp_imp M d₀ h1)
          (dm_sameComp_trans M (dm_sameComp_symm M (dm_sameComp_src_α M d₀))
            (deleteEdge_sameComp_imp M d₀ h2))
  let eqv : Quot M'.SameComp ≃ Option (Quot M.SameComp) :=
    { toFun := Quot.lift
        (fun x => if M'.SameComp x v then none else some (Quot.mk M.SameComp x))
        (by
          intro x y hxy
          have hiff : M'.SameComp x v ↔ M'.SameComp y v :=
            ⟨fun h => dm_sameComp_trans M' (dm_sameComp_symm M' hxy) h,
             fun h => dm_sameComp_trans M' hxy h⟩
          by_cases hx : M'.SameComp x v
          · have hy : M'.SameComp y v := hiff.mp hx
            simp [hx, hy]
          · have hy : ¬ M'.SameComp y v := fun h => hx (hiff.mpr h)
            simp only [hx, hy, ↓reduceIte]
            congr 1
            exact Quot.sound (deleteEdge_sameComp_imp M d₀ hxy))
      invFun := fun o =>
        match o with
        | none => Quot.mk M'.SameComp v
        | some c => Quot.lift
            (fun x => if M'.SameComp x v then Quot.mk M'.SameComp u else Quot.mk M'.SameComp x)
            (by
              intro x y hxy
              rcases (hM_iff x y).mp hxy with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · by_cases hx : M'.SameComp x v
                · have hy : M'.SameComp y v := dm_sameComp_trans M' (dm_sameComp_symm M' h) hx
                  simp [hx, hy]
                · have hy : ¬ M'.SameComp y v := fun h' => hx (dm_sameComp_trans M' h h')
                  simp only [hx, hy, ↓reduceIte]
                  exact Quot.sound h
              · have hx : ¬ M'.SameComp x v := fun h =>
                  hns (dm_sameComp_trans M' (dm_sameComp_symm M' h1) h)
                have hy : M'.SameComp y v := dm_sameComp_symm M' h2
                simp only [hx, hy, ↓reduceIte]
                exact Quot.sound h1
              · have hx : M'.SameComp x v := h1
                have hy : ¬ M'.SameComp y v := fun h => hns (dm_sameComp_trans M' h2 h)
                simp only [hx, hy, ↓reduceIte]
                exact Quot.sound h2) c
      left_inv := by
        intro c
        refine Quot.inductionOn c ?_
        intro x
        by_cases hx : M'.SameComp x v
        · simp only [hx, ↓reduceIte]
          exact Quot.sound (dm_sameComp_symm M' hx)
        · simp only [hx, ↓reduceIte]
      right_inv := by
        intro o
        cases o with
        | none =>
          simp [dm_sameComp_refl M' v]
        | some c =>
          refine Quot.inductionOn c ?_
          intro x
          by_cases hx : M'.SameComp x v
          · have hns' : ¬ M'.SameComp u v := hns
            simp only [hx, hns', ↓reduceIte]
            congr 1
            exact Quot.sound (dm_sameComp_trans M (dm_sameComp_src_α M d₀)
              (deleteEdge_sameComp_imp M d₀ (dm_sameComp_symm M' hx)))
          · simp only [hx, ↓reduceIte] }
  have : Finite (Quot M.SameComp) := Finite.of_surjective _ Quot.exists_rep
  change Nat.card (Quot M'.SameComp) = Nat.card (Quot M.SameComp) + 1
  rw [Nat.card_congr eqv, nat_card_option]

/-- If deleting `{d₀, M.α d₀}` disconnects `M.src d₀` from `M.src (M.α d₀)`, then
    `d₀` and `M.α d₀` must lie in the SAME face (`φ`-orbit) of `M`. -/
lemma sameFace_of_bridge (M : DartMap) (d₀ : M.D)
    (hns : ¬ (deleteEdge M d₀).SameComp (M.src d₀) (M.src (M.α d₀))) :
    M.SameFace d₀ (M.α d₀) := by
  classical
  let M' := deleteEdge M d₀
  let u := M.src d₀
  let U : M.D → Prop := fun d => M'.SameComp u (M.src d)
  have hd0_in : U d₀ := dm_sameComp_refl M' u
  have hinv_out : ¬ U (M.φ⁻¹ d₀) := by
    intro h
    dsimp only [U] at h
    rw [dm_φ_inv_apply M, M.src_σ] at h
    exact hns h
  have hex : ∃ k : ℕ, ¬ U ((M.φ ^ k) d₀) := by
    refine ⟨orbitLen M.φ d₀ - 1, ?_⟩
    have hpos : 0 < orbitLen M.φ d₀ := orbitLen_pos M.φ d₀
    have heq : (M.φ ^ (orbitLen M.φ d₀ - 1)) d₀ = M.φ⁻¹ d₀ := by
      apply M.φ.injective
      rw [perm_apply_inv, ← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hpos,
          pow_orbitLen_eq_self]
    rw [heq]
    exact hinv_out
  let k := Nat.find hex
  have hk_out : ¬ U ((M.φ ^ k) d₀) := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra h0
    have hkz : k = 0 := by omega
    rw [hkz, pow_zero, Equiv.Perm.one_apply] at hk_out
    exact hk_out hd0_in
  have hprev_in : U ((M.φ ^ (k - 1)) d₀) := by
    by_contra hnot
    exact Nat.find_min hex (by omega) hnot
  let x := (M.φ ^ (k - 1)) d₀
  have hφx_out : ¬ U (M.φ x) := by
    have : M.φ x = (M.φ ^ k) d₀ := by
      dsimp only [x]
      rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hk_pos]
    rw [this]
    exact hk_out
  have hσinv_ne_α : M.σ⁻¹ x ≠ M.α d₀ := by
    intro heq
    have hsrc : M.src x = M.src (M.α d₀) := by
      rw [← dm_src_σ_inv M x, heq]
    exact hns (hsrc ▸ hprev_in)
  have hσinv_eq : M.σ⁻¹ x = d₀ := by
    by_contra hne
    have hadj : M'.Adj (M.src (M.σ⁻¹ x)) (M.src (M.α (M.σ⁻¹ x))) :=
      (deleteEdge_adj_iff M d₀ _ _).mpr ⟨M.σ⁻¹ x, hne, hσinv_ne_α, rfl, rfl⟩
    rw [dm_src_σ_inv M x] at hadj
    exact hφx_out (dm_sameComp_trans M' hprev_in (Relation.ReflTransGen.single hadj))
  refine ⟨k, ?_⟩
  have hstep : (M.φ ^ k) d₀ = M.φ x := by
    dsimp only [x]
    rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hk_pos]
  rw [hstep, dm_φ_apply, hσinv_eq]

lemma deleteEdge_not_sameComp_of_σ_fixed (M : DartMap) (d₀ : M.D) (hfix0 : M.σ d₀ = d₀) :
    ¬ (deleteEdge M d₀).SameComp (M.src d₀) (M.src (M.α d₀)) := by
  have hpow : ∀ n : ℕ, (M.σ ^ n) d₀ = d₀ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix0]
  have hsrc_ne : M.src d₀ ≠ M.src (M.α d₀) := by
    intro heq
    rcases M.σ_trans d₀ (M.α d₀) heq with ⟨k, hk⟩
    rw [hpow k] at hk
    exact M.α_ne_self d₀ hk.symm
  have hiso : ∀ a w : M.V, a = M.src d₀ → (deleteEdge M d₀).SameComp a w → w = M.src d₀ := by
    intro a w ha hw
    induction hw using Relation.ReflTransGen.head_induction_on with
    | refl => exact ha
    | head hstep _ _ =>
      rcases (deleteEdge_adj_iff M d₀ _ _).mp hstep with ⟨d, hd0, _, hsrc, _⟩
      rcases M.σ_trans d₀ d (hsrc.trans ha).symm with ⟨k, hk⟩
      rw [hpow k] at hk
      exact (hd0 hk.symm).elim
  intro hsc
  exact hsrc_ne (hiso (M.src d₀) (M.src (M.α d₀)) rfl hsc).symm

/-- Exact Euler-defect transition under deleting a single edge `{d₀, M.α d₀}`. -/
lemma deleteEdge_eulerDefect (M : DartMap) (d₀ : M.D) :
    eulerDefect (deleteEdge M d₀) = eulerDefect M ∨
      (eulerDefect (deleteEdge M d₀) = eulerDefect M + 2 ∧
        M.SameFace d₀ (M.α d₀) ∧
        (deleteEdge M d₀).SameComp (M.src d₀) (M.src (M.α d₀))) := by
  have hE := deleteEdge_numEdges M d₀
  have hF := deleteEdge_numFaces_eq M d₀
  by_cases hfix0 : M.σ d₀ = d₀
  · left
    have hns := deleteEdge_not_sameComp_of_σ_fixed M d₀ hfix0
    have hC := deleteEdge_numComponents_of_not_sameComp M d₀ hns
    have hφ1 : delφ1 M d₀ = M.φ := by
      have hinv : M.σ⁻¹ d₀ = d₀ := by
        apply M.σ.injective; rw [perm_apply_inv, hfix0]
      have hφd0 : M.φ d₀ = M.α d₀ := by rw [dm_φ_apply, hinv]
      apply Equiv.ext; intro d; simp [delφ1_eq, hφd0]
    simp only [hfix0, ↓reduceIte, hφ1] at hF
    have hF' : (deleteEdge M d₀).numFaces = M.numFaces + 1 := by
      rw [← dm_numDartFaces_eq_numOrbits M] at hF
      rw [hF]
      rfl
    simp only [eulerDefect]
    change (Fintype.card M.V : ℤ) - _ + _ - _ = _
    omega
  · simp only [hfix0, ↓reduceIte, add_zero] at hF
    have hne_swap : M.α d₀ ≠ M.φ d₀ := by
      intro heq
      apply hfix0
      have h1 : M.σ⁻¹ d₀ = d₀ := M.α.injective heq.symm
      calc
        M.σ d₀ = M.σ (M.σ⁻¹ d₀) := by rw [h1]
        _ = d₀ := perm_apply_inv _ _
    have hsame_iff : SameOrbit M.φ (M.α d₀) (M.φ d₀) ↔ M.SameFace d₀ (M.α d₀) := by
      rw [dm_sameFace_eq_sameOrbit M, sameOrbit_apply_right]
      exact ⟨sameOrbit_symm M.φ, sameOrbit_symm M.φ⟩
    by_cases hsf : M.SameFace d₀ (M.α d₀)
    · have hφ1_orbs : numOrbits (delφ1 M d₀) = M.numDartFaces + 1 := by
        rw [delφ1_eq, dm_numDartFaces_eq_numOrbits M]
        exact numOrbits_swap_mul_same M.φ hne_swap (hsame_iff.mpr hsf)
      have hF' : (deleteEdge M d₀).numFaces = M.numFaces + 1 := by
        rw [hF, hφ1_orbs]; dsimp only [DartMap.numFaces]; omega
      by_cases hsc : (deleteEdge M d₀).SameComp (M.src d₀) (M.src (M.α d₀))
      · right
        have hC := deleteEdge_numComponents_of_sameComp M d₀ hsc
        refine ⟨?_, hsf, hsc⟩
        simp only [eulerDefect]
        change (Fintype.card M.V : ℤ) - _ + _ - _ = _
        omega
      · left
        have hC := deleteEdge_numComponents_of_not_sameComp M d₀ hsc
        simp only [eulerDefect]
        change (Fintype.card M.V : ℤ) - _ + _ - _ = _
        omega
    · left
      have hφ1_orbs : numOrbits (delφ1 M d₀) + 1 = M.numDartFaces := by
        rw [delφ1_eq, dm_numDartFaces_eq_numOrbits M]
        exact numOrbits_swap_mul_diff M.φ (fun h => hsf (hsame_iff.mp h))
      have hF' : (deleteEdge M d₀).numFaces + 1 = M.numFaces := by
        rw [hF]; dsimp only [DartMap.numFaces]; omega
      have hsc : (deleteEdge M d₀).SameComp (M.src d₀) (M.src (M.α d₀)) := by
        by_contra hns
        exact hsf (sameFace_of_bridge M d₀ hns)
      have hC := deleteEdge_numComponents_of_sameComp M d₀ hsc
      simp only [eulerDefect]
      change (Fintype.card M.V : ℤ) - _ + _ - _ = _
      omega

lemma deleteEdge_eulerDefect_le (M : DartMap) (d₀ : M.D) :
    eulerDefect M ≤ eulerDefect (deleteEdge M d₀) := by
  rcases deleteEdge_eulerDefect M d₀ with h | ⟨h, _, _⟩ <;> omega

end DeleteEdge

section EulerInequality

/-- Euler inequality `V - E + F ≤ 2 * C` for every finite combinatorial dart map. -/
theorem dartMap_euler_le_internal (M : DartMap) :
    (Fintype.card M.V : ℤ) - (M.numEdges : ℤ) + (M.numFaces : ℤ) ≤
      2 * (M.numComponents : ℤ) := by
  suffices h : ∀ n : ℕ, ∀ N : DartMap, N.numEdges = n → eulerDefect N ≤ 0 by
    have := h M.numEdges M rfl
    simp only [eulerDefect] at this
    omega
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro N hn
    cases isEmpty_or_nonempty N.D with
    | inl hemp =>
      rw [eulerDefect_of_isEmpty_D N]
    | inr hne =>
      obtain ⟨d₀⟩ := hne
      have hdrop := deleteEdge_numEdges N d₀
      have hstep := deleteEdge_eulerDefect_le N d₀
      have hrec := ih (deleteEdge N d₀).numEdges (by omega) (deleteEdge N d₀) rfl
      omega

lemma eulerDefect_nonpos (M : DartMap) : eulerDefect M ≤ 0 := by
  have := dartMap_euler_le_internal M
  simp only [eulerDefect]
  omega

/-- Deleting any edge from a planar dart map preserves planarity. -/
lemma deleteEdge_isPlanar (M : DartMap) (hP : M.IsPlanar) (d₀ : M.D) :
    (deleteEdge M d₀).IsPlanar := by
  rw [isPlanar_iff_eulerDefect] at hP ⊢
  have h1 := deleteEdge_eulerDefect_le M d₀
  have h2 := eulerDefect_nonpos (deleteEdge M d₀)
  omega

/-- In a planar dart map, any non-bridge edge separates two DISTINCT faces (`φ`-orbits). -/
lemma planar_not_sameFace_of_not_bridge (M : DartMap) (hP : M.IsPlanar) (d₀ : M.D)
    (hsc : (deleteEdge M d₀).SameComp (M.src d₀) (M.src (M.α d₀))) :
    ¬ M.SameFace d₀ (M.α d₀) := by
  intro hsf
  have hP0 : eulerDefect M = 0 := (isPlanar_iff_eulerDefect M).mp hP
  have hP1 : eulerDefect (deleteEdge M d₀) = 0 :=
    (isPlanar_iff_eulerDefect (deleteEdge M d₀)).mp (deleteEdge_isPlanar M hP d₀)
  have hnot_fix : M.σ d₀ ≠ d₀ := fun hfix =>
    deleteEdge_not_sameComp_of_σ_fixed M d₀ hfix hsc
  have hE := deleteEdge_numEdges M d₀
  have hF := deleteEdge_numFaces_eq M d₀
  simp only [hnot_fix, ↓reduceIte, add_zero] at hF
  have hne_swap : M.α d₀ ≠ M.φ d₀ := by
    intro heq
    apply hnot_fix
    have h1 : M.σ⁻¹ d₀ = d₀ := M.α.injective heq.symm
    calc M.σ d₀ = M.σ (M.σ⁻¹ d₀) := by rw [h1]
      _ = d₀ := perm_apply_inv _ _
  have hsame : SameOrbit M.φ (M.α d₀) (M.φ d₀) :=
    (sameOrbit_apply_right M.φ (M.α d₀) d₀).mpr (sameOrbit_symm M.φ hsf)
  have hφ1_orbs : numOrbits (delφ1 M d₀) = M.numDartFaces + 1 := by
    rw [delφ1_eq, dm_numDartFaces_eq_numOrbits M]
    exact numOrbits_swap_mul_same M.φ hne_swap hsame
  have hF' : (deleteEdge M d₀).numFaces = M.numFaces + 1 := by
    rw [hF, hφ1_orbs]; dsimp only [DartMap.numFaces]; omega
  have hC := deleteEdge_numComponents_of_sameComp M d₀ hsc
  simp only [eulerDefect] at hP0 hP1
  change (Fintype.card M.V : ℤ) - _ + _ - _ = 0 at hP1
  omega

end EulerInequality

section DeleteVertexAndSubmap

/-- Delete an isolated vertex `v₀` from a `DartMap`. -/
def deleteIsolated (M : DartMap) (v₀ : M.V) (hiso : ∀ d : M.D, M.src d ≠ v₀) : DartMap where
  V := {v : M.V // v ≠ v₀}
  finV := inferInstance
  decV := inferInstance
  D := M.D
  finD := M.finD
  decD := M.decD
  src d := ⟨M.src d, hiso d⟩
  α := M.α
  σ := M.σ
  α_invol := M.α_invol
  α_ne_self := M.α_ne_self
  src_σ d := Subtype.ext (M.src_σ d)
  σ_trans d₁ d₂ h := M.σ_trans d₁ d₂ (congrArg Subtype.val h)

lemma deleteIsolated_adj (M : DartMap) (v₀ : M.V) (hiso : ∀ d, M.src d ≠ v₀)
    (u v : {w : M.V // w ≠ v₀}) :
    (deleteIsolated M v₀ hiso).Adj u v ↔ M.Adj u.1 v.1 := by
  constructor
  · rintro ⟨d, h1, h2⟩
    exact ⟨d, congrArg Subtype.val h1, congrArg Subtype.val h2⟩
  · rintro ⟨d, h1, h2⟩
    exact ⟨d, Subtype.ext h1, Subtype.ext h2⟩

lemma deleteIsolated_eulerDefect (M : DartMap) (v₀ : M.V)
    (hiso : ∀ d : M.D, M.src d ≠ v₀) :
    eulerDefect (deleteIsolated M v₀ hiso) = eulerDefect M := by
  classical
  let M' := deleteIsolated M v₀ hiso
  have hV : Fintype.card M'.V + 1 = Fintype.card M.V := by
    have h1 : Fintype.card M'.V = (Finset.univ.filter (fun v : M.V => v ≠ v₀)).card :=
      Fintype.card_subtype _
    have h2 : Finset.univ.filter (fun v : M.V => v ≠ v₀) = Finset.univ.erase v₀ := by
      ext v; simp [Finset.mem_erase]
    rw [h1, h2, Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ]
    have hpos : 0 < Fintype.card M.V := Fintype.card_pos_iff.mpr ⟨v₀⟩
    omega
  have hE : M'.numEdges = M.numEdges := rfl
  have hDF : M'.numDartFaces = M.numDartFaces := rfl
  have hIso : M'.numIsolated + 1 = M.numIsolated := by
    let S' := Finset.univ.filter (fun v : M'.V => ∀ d : M'.D, M'.src d ≠ v)
    let S := Finset.univ.filter (fun v : M.V => ∀ d : M.D, M.src d ≠ v)
    have hv0_mem : v₀ ∈ S := by
      simp [S, hiso]
    have hbij : S'.card = (S.erase v₀).card := by
      refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
      · intro v hv
        simp only [S', S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact ⟨v.2, fun d hd => hv d (Subtype.ext hd)⟩
      · intro v₁ _ v₂ _ h; exact Subtype.ext h
      · intro v hv
        simp only [S', S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        exact ⟨⟨v, hv.1⟩, fun d hd => hv.2 d (congrArg Subtype.val hd), rfl⟩
    change S'.card + 1 = S.card
    rw [hbij, Finset.card_erase_of_mem hv0_mem]
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨v₀, hv0_mem⟩
    omega
  have hsc_iff : ∀ u v : M'.V, M'.SameComp u v ↔ M.SameComp u.1 v.1 := by
    intro u v
    constructor
    · intro h
      induction h with
      | refl => exact dm_sameComp_refl M _
      | tail _ hstep ih =>
        exact dm_sameComp_trans M ih
          (Relation.ReflTransGen.single ((deleteIsolated_adj M v₀ hiso _ _).mp hstep))
    · intro h
      have hne_step : ∀ x y : M.V, M.Adj x y → x ≠ v₀ ∧ y ≠ v₀ := by
        rintro x y ⟨d, rfl, rfl⟩
        exact ⟨hiso d, hiso (M.α d)⟩
      suffices ∀ x : M.V, M.SameComp u.1 x → ∀ hx : x ≠ v₀, M'.SameComp u ⟨x, hx⟩ by
        exact this v.1 h v.2
      intro x hx_sc
      induction hx_sc with
      | refl => intro _; exact dm_sameComp_refl M' _
      | @tail y z _ hstep ih =>
        intro hz
        have hy : y ≠ v₀ := (hne_step y z hstep).1
        exact dm_sameComp_trans M' (ih hy)
          (Relation.ReflTransGen.single ((deleteIsolated_adj M v₀ hiso ⟨y, hy⟩ ⟨z, hz⟩).mpr hstep))
  have hv0_iso_comp : ∀ x : M.V, M.SameComp x v₀ ↔ x = v₀ := by
    intro x
    constructor
    · intro h
      have hsym := dm_sameComp_symm M h
      cases hsym using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | head hs _ _ =>
        rcases hs with ⟨d', hd', _⟩
        exact (hiso d' hd').elim
    · rintro rfl; exact dm_sameComp_refl M _
  have hComp : M'.numComponents + 1 = M.numComponents := by
    let eqv : Option (Quot M'.SameComp) ≃ Quot M.SameComp :=
      { toFun := fun o =>
          match o with
          | none => Quot.mk M.SameComp v₀
          | some c => Quot.lift (fun u => Quot.mk M.SameComp u.1)
              (fun u v h => Quot.sound ((hsc_iff u v).mp h)) c
        invFun := Quot.lift
          (fun x => if hx : x = v₀ then none else some (Quot.mk M'.SameComp ⟨x, hx⟩))
          (by
            intro x y hxy
            by_cases hx : x = v₀
            · have hy : y = v₀ := (hv0_iso_comp y).mp (dm_sameComp_symm M (hx ▸ hxy))
              simp [hx, hy]
            · have hy : y ≠ v₀ := fun h => hx ((hv0_iso_comp x).mp (h ▸ hxy))
              simp only [hx, hy, ↓reduceDIte]
              congr 1
              exact Quot.sound ((hsc_iff ⟨x, hx⟩ ⟨y, hy⟩).mpr hxy))
        left_inv := by
          intro o
          cases o with
          | none => simp
          | some c =>
            refine Quot.inductionOn c ?_
            intro u
            simp only [u.2, ↓reduceDIte]
            rfl
        right_inv := by
          intro c
          refine Quot.inductionOn c ?_
          intro x
          by_cases hx : x = v₀
          · simp [hx]
          · simp [hx] }
    have : Finite (Quot M'.SameComp) := Finite.of_surjective _ Quot.exists_rep
    change Nat.card (Quot M'.SameComp) + 1 = Nat.card (Quot M.SameComp)
    rw [← Nat.card_congr eqv, nat_card_option]
  dsimp only [M'] at hV hE hDF hIso hComp
  simp only [eulerDefect, DartMap.numFaces]
  omega

lemma deleteIsolated_isPlanar (M : DartMap) (hP : M.IsPlanar) (v₀ : M.V)
    (hiso : ∀ d : M.D, M.src d ≠ v₀) :
    (deleteIsolated M v₀ hiso).IsPlanar := by
  rw [isPlanar_iff_eulerDefect] at hP ⊢
  rw [deleteIsolated_eulerDefect M v₀ hiso]
  exact hP

/-- Delete all edges incident to `v₀`, producing a planar map with vertex equivalence `e : M'.V ≃ M.V`
    where `e.symm v₀` is isolated and all adjacencies away from `v₀` are preserved. -/
lemma exists_isolate_vertex (M : DartMap) (hP : M.IsPlanar) (v₀ : M.V) :
    ∃ M' : DartMap, ∃ e : M'.V ≃ M.V,
      M'.IsPlanar ∧
      (∀ d : M'.D, e (M'.src d) ≠ v₀) ∧
      (∀ u v : M'.V, e u ≠ v₀ → e v ≠ v₀ → (M'.Adj u v ↔ M.Adj (e u) (e v))) := by
  suffices h : ∀ k : ℕ, ∀ N : DartMap, N.IsPlanar →
      ∀ (e : N.V ≃ M.V),
      (Finset.univ.filter (fun d : N.D => e (N.src d) = v₀)).card = k →
      ∃ N' : DartMap, ∃ e' : N'.V ≃ M.V,
        N'.IsPlanar ∧
        (∀ d : N'.D, e' (N'.src d) ≠ v₀) ∧
        (∀ u v : N'.V, e' u ≠ v₀ → e' v ≠ v₀ →
          (N'.Adj u v ↔ N.Adj (e.symm (e' u)) (e.symm (e' v)))) by
    obtain ⟨N', e', hNP, hiso, hadj⟩ := h _ M hP (Equiv.refl M.V) rfl
    exact ⟨N', e', hNP, hiso, fun u v hu hv => by simpa using hadj u v hu hv⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro N hNP e hk
    by_cases hk0 : k = 0
    · refine ⟨N, e, hNP, ?_, ?_⟩
      · intro d hd
        have hmem : d ∈ Finset.univ.filter (fun d : N.D => e (N.src d) = v₀) := by simp [hd]
        have hpos : 0 < k := hk ▸ Finset.card_pos.mpr ⟨d, hmem⟩
        omega
      · intro u v _ _
        simp
    · have hpos : 0 < (Finset.univ.filter (fun d : N.D => e (N.src d) = v₀)).card := by omega
      obtain ⟨d₀, hd₀_mem⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd₀_mem
      let N1 := deleteEdge N d₀
      have hN1P : N1.IsPlanar := deleteEdge_isPlanar N hNP d₀
      let S0 := Finset.univ.filter (fun d : N.D => e (N.src d) = v₀)
      let S1 := Finset.univ.filter (fun d : N1.D => e (N1.src d) = v₀)
      have hlt : S1.card < k := by
        have hlt_sub : S1.card < S0.card := by
          have hinj : S1.card ≤ (S0.erase d₀).card := by
            refine Finset.card_le_card_of_injOn (fun d => d.1) ?_ ?_
            · intro d hd
              simp only [S1, S0, Finset.mem_coe, Finset.mem_erase, Finset.mem_filter,
                Finset.mem_univ, true_and] at hd ⊢
              exact ⟨d.2.1, hd⟩
            · intro a _ b _ h; exact Subtype.ext h
          have hd0_S0 : d₀ ∈ S0 := by simp [S0, hd₀_mem]
          have herase := Finset.card_erase_lt_of_mem hd0_S0
          omega
        change S0.card = k at hk
        omega
      obtain ⟨N', e', hN'P, hiso', hadj'⟩ := ih S1.card hlt N1 hN1P e rfl
      refine ⟨N', e', hN'P, hiso', ?_⟩
      intro u v hu hv
      rw [hadj' u v hu hv]
      change (deleteEdge N d₀).Adj (e.symm (e' u)) (e.symm (e' v)) ↔
        N.Adj (e.symm (e' u)) (e.symm (e' v))
      rw [deleteEdge_adj_iff]
      constructor
      · rintro ⟨d, _, _, h1, h2⟩
        exact ⟨d, h1, h2⟩
      · rintro ⟨d, h1, h2⟩
        refine ⟨d, ?_, ?_, h1, h2⟩
        · intro heq
          apply hu
          have : e (N.src d) = v₀ := by rw [heq, hd₀_mem]
          rw [h1, e.apply_symm_apply] at this
          exact this
        · intro heq
          apply hv
          have : e (N.src (N.α d)) = v₀ := by rw [heq, N.α_invol, hd₀_mem]
          rw [h2, e.apply_symm_apply] at this
          exact this

/-- Every induced vertex subset `U : Finset M.V` of a planar `DartMap` supports a planar
    `DartMap` on `{v : M.V // v ∈ U}` with identical adjacency on `U`. -/
theorem exists_induced_planar_submap (M : DartMap) (hP : M.IsPlanar) (U : Finset M.V) :
    ∃ M' : DartMap, ∃ e : M'.V ≃ {v : M.V // v ∈ U},
      M'.IsPlanar ∧
      ∀ u v : M'.V, M'.Adj u v ↔ M.Adj (e u).1 (e v).1 := by
  classical
  suffices h : ∀ k : ℕ, ∀ (N : DartMap) (hNP : N.IsPlanar) (W : Finset N.V),
      (Finset.univ \ W).card = k →
      ∃ M' : DartMap, ∃ e : M'.V ≃ {v : N.V // v ∈ W},
        M'.IsPlanar ∧
        ∀ u v : M'.V, M'.Adj u v ↔ N.Adj (e u).1 (e v).1 by
    exact h _ M hP U rfl
  intro k
  induction k with
  | zero =>
    intro N hNP W hk
    have hW_univ : W = Finset.univ := by
      ext v
      simp only [Finset.mem_univ, iff_true]
      by_contra hv
      have hmem : v ∈ Finset.univ \ W := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
      have hpos : 0 < (Finset.univ \ W).card := Finset.card_pos.mpr ⟨v, hmem⟩
      omega
    let e : N.V ≃ {v : N.V // v ∈ W} :=
      { toFun := fun v => ⟨v, by rw [hW_univ]; exact Finset.mem_univ v⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact ⟨N, e, hNP, fun _ _ => Iff.rfl⟩
  | succ k ih =>
    intro N hNP W hk
    have hpos : 0 < (Finset.univ \ W).card := by omega
    obtain ⟨v₀, hv₀_mem⟩ := Finset.card_pos.mp hpos
    have hv₀_notW : v₀ ∉ W := (Finset.mem_sdiff.mp hv₀_mem).2
    obtain ⟨N1, ec, hN1P, hiso1, hadj1⟩ := exists_isolate_vertex N hNP v₀
    have hiso1' : ∀ d : N1.D, N1.src d ≠ ec.symm v₀ := by
      intro d hd
      apply hiso1 d
      rw [hd, ec.apply_symm_apply]
    let N2 := deleteIsolated N1 (ec.symm v₀) hiso1'
    have hN2P : N2.IsPlanar := deleteIsolated_isPlanar N1 hN1P (ec.symm v₀) hiso1'
    let W2 : Finset N2.V := Finset.univ.filter (fun u => ec u.1 ∈ W)
    have hcard2 : (Finset.univ \ W2).card = k := by
      have hbij : (Finset.univ \ W2).card = ((Finset.univ \ W).erase v₀).card := by
        refine Finset.card_bij (fun u _ => ec u.1) ?_ ?_ ?_
        · intro u hu
          simp only [W2, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter,
            Finset.mem_erase] at hu ⊢
          refine ⟨fun h => u.2 (ec.injective (h.trans (ec.apply_symm_apply v₀).symm)), hu⟩
        · intro u₁ _ u₂ _ h
          exact Subtype.ext (ec.injective h)
        · intro w hw
          simp only [W2, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_filter] at hw ⊢
          refine ⟨⟨ec.symm w, fun h => hw.1 (by rw [← ec.apply_symm_apply w, h, ec.apply_symm_apply])⟩,
            by simpa using hw.2, ec.apply_symm_apply w⟩
      rw [hbij, Finset.card_erase_of_mem hv₀_mem, hk]
      omega
    obtain ⟨M', e2, hM'P, hadj2⟩ := ih N2 hN2P W2 hcard2
    let eW : {u : N2.V // u ∈ W2} ≃ {v : N.V // v ∈ W} :=
      { toFun := fun u => ⟨ec u.1.1, by
          have := u.2; simp only [W2, Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this⟩
        invFun := fun v =>
          ⟨⟨ec.symm v.1, fun h => hv₀_notW (by
            have : v.1 = v₀ := by rw [← ec.apply_symm_apply v.1, h, ec.apply_symm_apply]
            exact this ▸ v.2)⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [v.2]⟩⟩
        left_inv := fun u => Subtype.ext (Subtype.ext (ec.symm_apply_apply u.1.1))
        right_inv := fun v => Subtype.ext (ec.apply_symm_apply v.1) }
    refine ⟨M', e2.trans eW, hM'P, ?_⟩
    intro u v
    rw [hadj2 u v]
    have hu_ne : ec (e2 u).1.1 ≠ v₀ := fun h => hv₀_notW (h ▸ (eW (e2 u)).2)
    have hv_ne : ec (e2 v).1.1 ≠ v₀ := fun h => hv₀_notW (h ▸ (eW (e2 v)).2)
    exact (deleteIsolated_adj N1 (ec.symm v₀) hiso1' (e2 u).1 (e2 v).1).trans
      (hadj1 (e2 u).1.1 (e2 v).1.1 hu_ne hv_ne)

end DeleteVertexAndSubmap

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4PlanarSep
