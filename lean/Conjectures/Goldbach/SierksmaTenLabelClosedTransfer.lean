import Mathlib

namespace TenClosed

abbrev Plane := ℝ × ℝ
abbrev Config := Fin 10 → Plane
abbrev Block := Finset (Fin 10)

noncomputable def bary (B : Block) (P : Config) (w : stdSimplex ℝ B) : Plane :=
  ∑ i : B, w.val i • P i

lemma bary_mem (B : Block) (P : Config) (y : Plane) :
    y ∈ convexHull ℝ (P '' (B : Set (Fin 10))) ↔
      ∃ w : stdSimplex ℝ B, bary B P w = y := by
  classical
  constructor
  · rw [Set.image_eq_range, convexHull_range_eq_exists_affineCombination]
    rintro ⟨s, w, h, h1, rfl⟩
    have hw : ∑ i : B, (s : Set B).indicator w i = 1 := by
      exact (Finset.sum_indicator_subset _ s.subset_univ).trans h1
    refine ⟨⟨_, ?_, hw⟩, ?_⟩
    · intro i
      by_cases hi : i ∈ s
      · simpa [hi] using h i hi
      · simp [hi]
    · rw [Finset.affineCombination_indicator_subset _ _ s.subset_univ,
        Finset.affineCombination_eq_linear_combination _ _ _ hw]
      rfl
  · rintro ⟨w, rfl⟩
    exact mem_convexHull_of_exists_fintype w.val (fun i : B => P i) w.property.1
      w.property.2 (fun i => ⟨i.val, i.property, rfl⟩) rfl

lemma project {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    (p : X → Y → Prop) (h : IsClosed {z : X × Y | p z.1 z.2}) :
    IsClosed {x | ∃ y, p x y} := by
  convert isClosedMap_fst_of_compactSpace _ h using 1
  ext x
  exact ⟨fun ⟨y, hy⟩ => ⟨(x,y), hy, rfl⟩, by rintro ⟨⟨x,y⟩, hxy, rfl⟩; exact ⟨y,hxy⟩⟩

lemma cont {X : Type} [TopologicalSpace X] (B : Block)
    {P : X → Config} {w : X → stdSimplex ℝ B} (hp : Continuous P) (hw : Continuous w) :
    Continuous (fun x => bary B (P x) (w x)) := by
  unfold bary
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).comp (continuous_subtype_val.comp hw)).smul
    ((continuous_apply i.val).comp hp)

lemma closedHull {X : Type} [TopologicalSpace X] (B : Block)
    {P : X → Config} {y : X → Plane} (hp : Continuous P) (hy : Continuous y) :
    IsClosed {x | y x ∈ convexHull ℝ (P x '' (B : Set (Fin 10)))} := by
  simp_rw [bary_mem]
  apply project
  exact isClosed_eq (cont B (hp.comp continuous_fst) continuous_snd) (hy.comp continuous_fst)

lemma common (F : Finset Block) (hf : F.Nonempty) :
    IsClosed {P : Config | ∃ y : Plane, ∀ B ∈ F, y ∈ convexHull ℝ (P '' (B : Set (Fin 10)))} := by
  obtain ⟨A,hA⟩ := hf
  have h : IsClosed {P : Config | ∃ w : stdSimplex ℝ A, ∀ B ∈ F,
      bary A P w ∈ convexHull ℝ (P '' (B : Set (Fin 10)))} := by
    apply project
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro B
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ => closedHull B continuous_fst
      (cont A continuous_fst continuous_snd)
  convert h using 1
  ext P
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨w,rfl⟩ := (bary_mem A P y).mp (hy A hA)
    exact ⟨w, hy⟩
  · rintro ⟨w,hw⟩
    exact ⟨_,hw⟩

lemma threshold {X I : Type} [TopologicalSpace X] [Fintype I]
    (p : X → I → Prop) [∀ x, DecidablePred (p x)]
    (h : ∀ i, IsClosed {x | p x i}) (m : ℕ) :
    IsClosed {x | m ≤ (Finset.univ.filter (p x)).card} := by
  classical
  simp_rw [Finset.le_card_iff_exists_subset_card]
  rw [Set.ofPred_exists]
  apply isClosed_iUnion_of_finite
  intro s
  rw [Set.ofPred_and]
  refine IsClosed.inter ?_ isClosed_const
  have e : ∀ x, s ⊆ Finset.univ.filter (p x) ↔ ∀ i ∈ s, p x i := by
    intro x
    simp [Finset.subset_iff]
  simp_rw [e]
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun _ => h i

end TenClosed


theorem Conjectures.Goldbach.SierksmaTenLabelClosedTransfer : (by
  classical
  exact
    let valid := fun (P : Fin 10 → ℝ × ℝ) (F : Finset (Finset (Fin 10))) =>
      F.card = 4 ∧ (∀ B ∈ F, B.Nonempty) ∧
      (∀ i : Fin 10, ∃! B, B ∈ F ∧ i ∈ B) ∧
      ∃ y : ℝ × ℝ, ∀ B ∈ F, y ∈ convexHull ℝ (P '' (B : Set (Fin 10)))
    ∀ m : ℕ, IsClosed {P : Fin 10 → ℝ × ℝ |
      m ≤ (Finset.univ.filter (valid P)).card}) := by
  classical
  intro valid m
  apply TenClosed.threshold valid _ m
  intro F
  unfold valid
  by_cases hf : F.card = 4
  · rw [Set.ofPred_and, Set.ofPred_and, Set.ofPred_and]
    exact isClosed_const.inter (isClosed_const.inter (isClosed_const.inter
      (TenClosed.common F (Finset.card_pos.mp (by omega)))))
  · simp [hf]
