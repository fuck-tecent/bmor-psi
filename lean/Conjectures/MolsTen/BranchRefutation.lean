import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Tauto
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option maxHeartbeats 800000 in
theorem Conjectures.MolsTen.BranchRefutation : (by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Pool : Type := Finset Line
  let Letter : Type := Fin 10
  let Base : Type := Fin 4 → Grid → Letter
  let Joint : (Grid → Letter) → (Grid → Letter) → Prop := fun f g => Function.Bijective (fun x => (f x, g x))
  let Four : Base → Prop := fun F => ∀ i j, i ≠ j → Joint (F i) (F j)
  let Hit : (Grid → Letter) → Line → Prop := fun f T => T.card = 10 ∧ (T.image f).card = 10
  let Trans : Base → Line → Prop := fun F T => ∀ i, Hit (F i) T
  let Pair : Pool → Prop := fun E => ∀ T ∈ E, ∀ U ∈ E, T ≠ U → Disjoint T U
  let Packing : Base → Pool → Prop := fun F E => Pair E ∧ ∀ T ∈ E, Trans F T
  let Rest : Pool → Line := fun E => Finset.univ \ E.biUnion id
  let Cover : Base → Pool → Prop := fun F E => Packing F E ∧ E.card = 10
  let Candidates : Base → Line → Pool := fun F R => Finset.univ.filter (fun T => T ⊆ R ∧ Trans F T)
  let Extend : Base → Pool → Prop := fun F E => ∃ C, Cover F C ∧ E ⊆ C
  let LinearCut : Base → Pool → Prop := fun F E => ∃ (w : Grid → ℤ) (b : ℤ), (∀ T ∈ Candidates F (Rest E), (∑ x ∈ T, w x) ≤ b) ∧ ((10 - E.card : ℕ) : ℤ)*b < (∑ x ∈ Rest E, w x)
  let ParityCut : Base → Pool → Prop := fun F E => ∃ (w : Grid → ZMod 2) (b : ZMod 2), (∀ T ∈ Candidates F (Rest E), (∑ x ∈ T, w x) = b) ∧ ((10 - E.card : ℕ) : ZMod 2)*b ≠ (∑ x ∈ Rest E, w x)
  exact (∀ F, Four F → ∀ (B : Finset Pool), (∀ E ∈ B, Packing F E ∧ E.card < 10 ∧ ((LinearCut F E ∨ ParityCut F E) ∨ ∃ x ∈ Rest E, ∀ T ∈ Candidates F (Rest E), x ∈ T → insert T E ∈ B)) → ∀ E ∈ B, ¬ Extend F E)) := by
  dsimp only
  rintro F _ B hB A hA ⟨C,hc,hAC⟩
  classical
  let S := B.filter (fun E => E ⊆ C)
  obtain ⟨E,hE,hm⟩ := Finset.exists_max_image S Finset.card ⟨A, Finset.mem_filter.mpr ⟨hA,hAC⟩⟩
  obtain ⟨hbE, he⟩ := Finset.mem_filter.mp hE
  have hdis : (↑C : Set _).PairwiseDisjoint id :=
    fun T hT V hV hne => hc.1.1 T hT V hV hne
  have hall : C.biUnion id = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_biUnion hdis, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
    have hs : (∑ T ∈ C, T.card) = ∑ _T ∈ C, (10 : ℕ) :=
      Finset.sum_congr rfl (fun T ht => (hc.1.2 T ht 0).1)
    change 10 * 10 ≤ ∑ T ∈ C, T.card
    rw [hs, Finset.sum_const, smul_eq_mul, hc.2]
  let D := C \ E
  have hd : (↑D : Set _).PairwiseDisjoint id :=
    fun T ht V hv h => hdis (Finset.mem_sdiff.mp ht).1 (Finset.mem_sdiff.mp hv).1 h
  have hcard : D.card = 10 - E.card := (Finset.card_sdiff_of_subset he).trans (by rw [hc.2])
  have hsub (T) (ht : T ∈ D) : T ⊆ Finset.univ \ E.biUnion id := by
    obtain ⟨tc, te⟩ := Finset.mem_sdiff.mp ht
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    intro h
    obtain ⟨V, hv, hvx⟩ := Finset.mem_biUnion.mp h
    have hn : T ≠ V := fun eq => te (eq.symm ▸ hv)
    exact Finset.disjoint_left.mp (hc.1.1 T tc V (he hv) hn) hx hvx
  have hr : Finset.univ \ E.biUnion id = D.biUnion id := by
    ext x
    constructor
    · intro hx
      have hh : x ∈ C.biUnion id := hall.symm ▸ Finset.mem_univ x
      obtain ⟨T, ht, hxt⟩ := Finset.mem_biUnion.mp hh
      have hn : T ∉ E := fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨T,h,hxt⟩)
      exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_sdiff.mpr ⟨ht, hn⟩, hxt⟩
    · intro hx
      obtain ⟨T, ht, hxt⟩ := Finset.mem_biUnion.mp hx
      exact hsub T ht hxt
  rcases (hB E hbE).2.2 with ((⟨w,b,hw,hb⟩ | ⟨w,b,hw,hb⟩) | ⟨x,hx,hstep⟩)
  · apply (not_le.mpr hb)
    rw [hr, Finset.sum_biUnion hd]
    calc
      _ ≤ ∑ _T ∈ D, b := Finset.sum_le_sum fun T ht => hw T (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hsub T ht, hc.1.2 T (Finset.mem_sdiff.mp ht).1⟩)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
  · apply hb
    rw [hr, Finset.sum_biUnion hd]
    symm
    calc
      _ = ∑ _T ∈ D, b := Finset.sum_congr rfl fun T ht => hw T (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hsub T ht, hc.1.2 T (Finset.mem_sdiff.mp ht).1⟩)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
  · rw [hr] at hx
    obtain ⟨T, ht, hxt⟩ := Finset.mem_biUnion.mp hx
    have hnew := hstep T (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hsub T ht, hc.1.2 T (Finset.mem_sdiff.mp ht).1⟩) hxt
    obtain ⟨htC, htE⟩ := Finset.mem_sdiff.mp ht
    have hle := hm (insert T E) (Finset.mem_filter.mpr ⟨hnew, Finset.insert_subset htC he⟩)
    rw [Finset.card_insert_of_notMem htE] at hle
    exact Nat.not_succ_le_self _ hle
