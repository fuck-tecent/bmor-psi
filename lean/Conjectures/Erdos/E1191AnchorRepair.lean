import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Int.Basic

theorem Conjectures.Erdos.E1191AnchorRepair : (by
  classical
  exact ∀ (E T : Finset ℤ) (a : ℤ → ℤ),
    let sidon := fun A : Finset ℤ =>
      ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ w ∈ A,
        x < y → z < w → y - x = w - z → x = z ∧ y = w
    let label := fun x : ℤ => x - a x
    let old := fun d : ℤ => ∃ u ∈ E, ∃ v ∈ E, u < v ∧ v - u = d
    let bad := T.filter (fun z =>
      (∃ x ∈ T, x < z ∧ label x ≠ label z ∧ old (z - x)) ∨
      (∃ u ∈ E, old (z - u)) ∨
      (∃ x ∈ T, ∃ y ∈ T, ∃ u ∈ E, z - x = y - u))
    sidon E → sidon T → (∀ u ∈ E, ∀ x ∈ T, u < x) →
    (∀ x ∈ T, a x ∈ E) →
    ∀ S : Finset ℤ, S ⊆ T →
      (sidon (E ∪ S) → Set.InjOn label (S : Set ℤ)) ∧
      (Set.InjOn label (S : Set ℤ) → sidon (E ∪ (S \ bad)))) := by
  classical
  intro E T a sidon label old bad hE hT sep anchors S sub
  constructor
  · intro h x hx y hy he
    have ax := anchors x (sub hx)
    have ay := anchors y (sub hy)
    exact (h (a x) (Finset.mem_union_left _ ax) x (Finset.mem_union_right _ hx)
      (a y) (Finset.mem_union_left _ ay) y (Finset.mem_union_right _ hy)
      (sep _ ax x (sub hx)) (sep _ ay y (sub hy)) he).2
  intro inj
  let R := S \ bad
  have keep {x : ℤ} (hx : x ∈ R) : x ∈ S := (Finset.mem_sdiff.mp hx).1
  have ht {x : ℤ} (hx : x ∈ R) : x ∈ T := sub (keep hx)
  have clean {x : ℤ} (hx : x ∈ R) : x ∉ bad := (Finset.mem_sdiff.mp hx).2
  -- Each kind of unwanted equality forces the upper point into the deletion set.
  have fresh {x y : ℤ} (hx : x ∈ R) (hy : y ∈ R) (hxy : x < y) :
      ¬ old (y - x) := by
    intro ho
    have ne : label x ≠ label y := fun e => (ne_of_lt hxy) (inj (keep hx) (keep hy) e)
    exact clean hy (Finset.mem_filter.mpr ⟨ht hy, Or.inl ⟨x, ht hx, hxy, ne, ho⟩⟩)
  have cross {x y : ℤ} (hx : x ∈ E) (hy : y ∈ R) : ¬ old (y - x) := by
    intro ho
    exact clean hy (Finset.mem_filter.mpr ⟨ht hy, Or.inr (Or.inl ⟨x, hx, ho⟩)⟩)
  have mixed {x y z w : ℤ} (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ E) (hw : w ∈ R) :
      y - x ≠ w - z := by
    intro he
    exact clean hy (Finset.mem_filter.mpr ⟨ht hy,
      Or.inr (Or.inr ⟨x, ht hx, w, ht hw, z, hz, he⟩)⟩)
  have casesPair {x y : ℤ} (hx : x ∈ E ∪ R) (hy : y ∈ E ∪ R) (hlt : x < y) :
      (x ∈ E ∧ y ∈ E) ∨ (x ∈ E ∧ y ∈ R) ∨ (x ∈ R ∧ y ∈ R) := by
    rcases Finset.mem_union.mp hx with e | r <;> rcases Finset.mem_union.mp hy with f | s
    · exact Or.inl ⟨e, f⟩
    · exact Or.inr (Or.inl ⟨e, s⟩)
    · exact absurd hlt (not_lt_of_ge (sep y f x (ht r)).le)
    · exact Or.inr (Or.inr ⟨r, s⟩)
  intro x hx y hy z hz w hw hxy hzw he
  rcases casesPair hx hy hxy with ⟨a₁, b₁⟩ | ⟨a₁, b₁⟩ | ⟨a₁, b₁⟩ <;>
    rcases casesPair hz hw hzw with ⟨a₂, b₂⟩ | ⟨a₂, b₂⟩ | ⟨a₂, b₂⟩
  · exact hE x a₁ y b₁ z a₂ w b₂ hxy hzw he
  · exact (cross a₂ b₂ ⟨x, a₁, y, b₁, hxy, he⟩).elim
  · exact (fresh a₂ b₂ hzw ⟨x, a₁, y, b₁, hxy, he⟩).elim
  · exact (cross a₁ b₁ ⟨z, a₂, w, b₂, hzw, he.symm⟩).elim
  · rcases lt_trichotomy y w with h | h | h
    · exact (fresh b₁ b₂ h ⟨x, a₁, z, a₂, by omega, by omega⟩).elim
    · exact ⟨by omega, h⟩
    · exact (fresh b₂ b₁ h ⟨z, a₂, x, a₁, by omega, by omega⟩).elim
  · exact (mixed a₂ b₂ a₁ b₁ he.symm).elim
  · exact (fresh a₁ b₁ hxy ⟨z, a₂, w, b₂, hzw, he.symm⟩).elim
  · exact (mixed a₁ b₁ a₂ b₂ he).elim
  · exact hT x (ht a₁) y (ht b₁) z (ht a₂) w (ht b₂) hxy hzw he
