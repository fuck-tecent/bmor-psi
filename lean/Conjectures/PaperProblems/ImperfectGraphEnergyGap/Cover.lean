import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Order.WellQuasiOrder
import Mathlib.Tactic.Linarith

/- IGBase -/

noncomputable section
open Finset
open scoped Classical
namespace IGE

variable {V : Type}

def ind (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y

def alpha (G : SimpleGraph V) (T : Finset V) : ℕ :=
  T.powerset.sup fun A => if ind G A then A.card else 0

def cover (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∃ f : V → ℕ, (∀ i ∈ T, f i < alpha G T) ∧
    ∀ i ∈ T, ∀ j ∈ T, f i = f j → i = j ∨ G.Adj i j

structure Frame (G : SimpleGraph V) (T : Finset V) where
  row : V → V → Prop
  col : V → V → Prop
  row_refl : ∀ i ∈ T, row i i
  row_symm : ∀ i ∈ T, ∀ j ∈ T, row i j → row j i
  row_trans : ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, row i j → row j k → row i k
  col_refl : ∀ i ∈ T, col i i
  col_symm : ∀ i ∈ T, ∀ j ∈ T, col i j → col j i
  col_trans : ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, col i j → col j k → col i k
  adj : ∀ i ∈ T, ∀ j ∈ T, G.Adj i j ↔
    (row i j ∧ ¬ col i j) ∨ (col i j ∧ ¬ row i j)
  two : ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, col i j → col j k → row i j ∨ row j k ∨ row i k

end IGE
end


/- IGAlpha -/

noncomputable section
open Finset
open scoped Classical
namespace IGE

variable {V : Type} {G : SimpleGraph V} {T A B : Finset V}

theorem le_alpha (h : A ⊆ T) (hi : ind G A) : A.card ≤ alpha G T := by
  unfold alpha
  apply Finset.le_sup_of_le (mem_powerset.mpr h)
  simp [hi]

theorem exists_alpha (G : SimpleGraph V) (T : Finset V) :
    ∃ A ⊆ T, ind G A ∧ A.card = alpha G T := by
  obtain ⟨A, hA, he⟩ := Finset.exists_mem_eq_sup T.powerset
    ⟨∅, mem_powerset.mpr (empty_subset _)⟩ (fun A => if ind G A then A.card else 0)
  unfold alpha
  rw [he]
  split
  · exact ⟨A, mem_powerset.mp hA, by assumption, rfl⟩
  · exact ⟨∅, empty_subset _, by simp [ind], rfl⟩

theorem alpha_mono (G : SimpleGraph V) (h : A ⊆ T) : alpha G A ≤ alpha G T := by
  obtain ⟨B, hB, hi, he⟩ := exists_alpha G A
  rw [← he]
  exact le_alpha (hB.trans h) hi

theorem alpha_le_card (G : SimpleGraph V) (T : Finset V) : alpha G T ≤ T.card := by
  obtain ⟨A, hA, _, he⟩ := exists_alpha G T
  rw [← he]
  exact card_le_card hA

theorem alpha_le {n : ℕ} (h : ∀ A ⊆ T, ind G A → A.card ≤ n) : alpha G T ≤ n := by
  obtain ⟨A, hA, hi, he⟩ := exists_alpha G T
  rw [← he]
  exact h A hA hi

theorem ind.mono (hi : ind G A) (hs : B ⊆ A) : ind G B :=
  fun x hx y hy => hi x (hs hx) y (hs hy)

theorem alpha_union_le (G : SimpleGraph V) (A B : Finset V) :
    alpha G (A ∪ B) ≤ alpha G A + alpha G B := by
  refine alpha_le ?_
  intro S hS hi
  have hu : S ⊆ (S ∩ A) ∪ (S ∩ B) := by
    intro x hx
    exact mem_union.mpr ((mem_union.mp (hS hx)).imp (fun ha => mem_inter.mpr ⟨hx, ha⟩)
      (fun hb => mem_inter.mpr ⟨hx, hb⟩))
  exact (card_le_card hu).trans ((card_union_le _ _).trans (Nat.add_le_add
    (le_alpha inter_subset_right (hi.mono inter_subset_left))
    (le_alpha inter_subset_right (hi.mono inter_subset_left))))

theorem cover_union (ha : cover G A) (hb : cover G B)
    (h : alpha G A + alpha G B ≤ alpha G (A ∪ B)) : cover G (A ∪ B) := by
  obtain ⟨f, hf, hf'⟩ := ha
  obtain ⟨g, hg, hg'⟩ := hb
  refine ⟨fun x => if x ∈ A then f x else alpha G A + g x, ?_, ?_⟩
  · intro x hx
    dsimp only
    split
    · rename_i hxa
      exact lt_of_lt_of_le (hf x hxa) ((Nat.le_add_right _ _).trans h)
    · rename_i hxa
      exact lt_of_lt_of_le (Nat.add_lt_add_left (hg x ((mem_union.mp hx).resolve_left hxa)) _) h
  · intro x hx y hy he
    dsimp only at he
    split at he <;> rename_i hxa <;> split at he <;> rename_i hya
    · exact hf' x hxa y hya he
    · have := hf x hxa
      omega
    · have := hf y hya
      omega
    · exact hg' x ((mem_union.mp hx).resolve_left hxa) y
        ((mem_union.mp hy).resolve_left hya) (Nat.add_left_cancel he)

end IGE
end


/- IGMinimal -/

noncomputable section
open Finset
open scoped Classical
namespace IGE

variable {V : Type} {G : SimpleGraph V} {T A B : Finset V}

private lemma alpha_le_equiv {W : Type} {H : SimpleGraph W} {U : Finset W}
    (e : ↥T ≃ ↥U) (he : ∀ x y : ↥T, G.Adj x y ↔ H.Adj (e x) (e y)) :
    alpha G T ≤ alpha H U := by
  obtain ⟨S, hs, hi, hc⟩ := exists_alpha G T
  let g : ↥S → ↥T := fun x => ⟨x, hs x.property⟩
  let f : ↥S → W := fun x => e (g x)
  have hf : Function.Injective f := by
    intro x y eq
    have h : e (g x) = e (g y) := Subtype.ext eq
    exact Subtype.ext (congrArg (fun z : ↥T => z.val) (e.injective h))
  have hm : S.attach.image f ⊆ U := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact (e (g i)).property
  have hn : ind H (S.attach.image f) := by
    intro x hx y hy h
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    exact hi i i.property j j.property ((he (g i) (g j)).mpr h)
  simpa only [card_image_of_injective _ hf, card_attach, hc] using le_alpha hm hn

theorem alpha_equiv {W : Type} {H : SimpleGraph W} {U : Finset W}
    (e : ↥T ≃ ↥U) (he : ∀ x y : ↥T, G.Adj x y ↔ H.Adj (e x) (e y)) :
    alpha G T = alpha H U := by
  refine le_antisymm (alpha_le_equiv e he) (alpha_le_equiv e.symm ?_)
  intro x y
  simpa only [Equiv.apply_symm_apply] using (he (e.symm x) (e.symm y)).symm

structure Minimal (G : SimpleGraph V) (T : Finset V) : Prop where
  bad : ¬ cover G T
  ne : T.Nonempty
  strict : ∀ A ⊂ T, A.Nonempty → alpha G T < alpha G A + alpha G (T \ A)
  avoid : ∀ C ⊆ T, C.Nonempty → (∀ i ∈ C, ∀ j ∈ C, i = j ∨ G.Adj i j) →
    ∃ I ⊆ T \ C, ind G I ∧ I.card = alpha G T
  cross : ∀ A ⊂ T, A.Nonempty → ∃ i ∈ A, ∃ j ∈ T \ A, G.Adj i j

lemma alpha_pos (G : SimpleGraph V) (ht : T.Nonempty) : 0 < alpha G T := by
  obtain ⟨x, hx⟩ := ht
  change 1 ≤ alpha G T
  simpa using le_alpha (singleton_subset_iff.mpr hx) (G := G) (by simp [ind])

lemma minimal_of_strict (hb : ¬cover G T)
    (hs : ∀ A ⊂ T, A.Nonempty → alpha G T < alpha G A + alpha G (T \ A)) :
    Minimal G T := by
  have ht : T.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn] at hb
    exact hb ⟨fun _ => 0, by simp, by simp⟩
  refine ⟨hb, ht, hs, ?_, ?_⟩
  · intro C hC hne hcl
    have hct : C ⊂ T := by
      refine ⟨hC, fun h => hb ⟨fun _ => 0, fun _ _ => alpha_pos G ht, ?_⟩⟩
      exact fun i hi j hj _ => hcl i (h hi) j (h hj)
    have h1 : alpha G C ≤ 1 := by
      apply alpha_le
      intro A ha hi
      exact card_le_one.mpr (fun i hx j hy =>
        (hcl i (ha hx) j (ha hy)).resolve_right (hi i hx j hy))
    have h2 := hs C hct hne
    have h3 := alpha_mono (A := T \ C) (T := T) G sdiff_subset
    obtain ⟨I, hI, hi, he⟩ := exists_alpha G (T \ C)
    exact ⟨I, hI, hi, by omega⟩
  · intro A ha hne
    by_contra hn
    push Not at hn
    obtain ⟨I, hI, hi, ci⟩ := exists_alpha G A
    obtain ⟨J, hJ, hj, cj⟩ := exists_alpha G (T \ A)
    have hu : I ∪ J ⊆ T := union_subset (hI.trans ha.1) (hJ.trans sdiff_subset)
    have hind : ind G (I ∪ J) := by
      intro x hx y hy he
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact hi x hx y hy he
      · exact hn x (hI hx) y (hJ hy) he
      · exact hn y (hI hy) x (hJ hx) he.symm
      · exact hj x hx y hy he
    have h := le_alpha hu hind
    rw [card_union_of_disjoint (Disjoint.mono hI hJ disjoint_sdiff), ci, cj] at h
    exact (hs A ha hne).not_ge h

lemma minimal_of_defect (D : SimpleGraph V → Finset V → ℝ)
    (hn : ∀ A, 0 ≤ D G A)
    (hd : ∀ A ⊆ T, alpha G A + alpha G (T \ A) = alpha G T →
      D G A + D G (T \ A) ≤ D G T)
    (hb : ¬cover G T) (hmin : ∀ A ⊂ T, D G A ≤ D G T → cover G A) :
    Minimal G T := by
  apply minimal_of_strict hb
  intro A ha hne
  by_contra! he
  have hu := union_sdiff_of_subset ha.1
  have h := alpha_union_le G A (T \ A)
  rw [hu] at h
  have hp := hd A ha.1 (le_antisymm he h)
  have ca := hmin A ha ((le_add_of_nonneg_right (hn _)).trans hp)
  have cb := hmin _ (sdiff_ssubset ha.1 hne) ((le_add_of_nonneg_left (hn _)).trans hp)
  have hc := cover_union ca cb (by rw [hu]; exact he)
  rw [hu] at hc
  exact hb hc

end IGE
end


/- IGDickson -/

noncomputable section
open Finset
open scoped Classical
namespace IGE

variable {V : Type} {G : SimpleGraph V} {T A B : Finset V}

namespace Twin

variable {m : ℕ}

/- Record the sizes of twin cells. For every collection of cells record whether its union
   is independent, and in that case also how far its size is from the maximum. -/
structure Data (m : ℕ) where
  V : Type
  G : SimpleGraph V
  T : Finset V
  label : V → Fin m
  good : Minimal G T
  twins : ∀ x ∈ T, ∀ y ∈ T, label x = label y → ∀ z ∈ T, G.Adj x z ↔ G.Adj y z

namespace Data

variable (c : Data m)

def cells (s : Finset c.V) (I : Finset (Fin m)) : Finset c.V :=
  s.filter (fun x => c.label x ∈ I)

def mass (i : Fin m) : ℕ := (c.T.filter fun x => c.label x = i).card

def mask (I : Finset (Fin m)) : ℕ :=
  if ind c.G (c.cells c.T I) then 0 else 1

def slack (I : Finset (Fin m)) : ℕ := alpha c.G c.T - (c.cells c.T I).card

def record : (Fin m → ℕ) × (Finset (Fin m) → ℕ) × (Finset (Fin m) → ℕ) :=
  (c.mass, c.mask, c.slack)

lemma sum_mass (I : Finset (Fin m)) :
    ∑ i ∈ I, c.mass i = (c.cells c.T I).card :=
  sum_card_fiberwise_eq_card_filter c.T I c.label

lemma extend_ind {s : Finset c.V} (hs : s ⊆ c.T) (hi : ind c.G s) :
    ind c.G (c.cells c.T (s.image c.label)) := by
  intro x hx y hy h
  obtain ⟨hxt, hxl⟩ := mem_filter.mp hx
  obtain ⟨hyt, hyl⟩ := mem_filter.mp hy
  obtain ⟨i, his, hie⟩ := mem_image.mp hxl
  obtain ⟨j, hjs, hje⟩ := mem_image.mp hyl
  have hiy := (c.twins i (hs his) x hxt hie y hyt).mpr h
  exact hi j hjs i his ((c.twins j (hs hjs) y hyt hje i (hs his)).mpr hiy.symm)

lemma subset_cells {s u : Finset c.V} (hs : s ⊆ u) :
    s ⊆ c.cells u (s.image c.label) :=
  fun _ hx => mem_filter.mpr ⟨hs hx, mem_image_of_mem _ hx⟩

lemma cells_count {s : Finset c.V} (I : Finset (Fin m))
    (t : Data m) (h : ∀ i, (s.filter fun x => c.label x = i).card = t.mass i) :
    (c.cells s I).card = (t.cells t.T I).card := by
  unfold cells
  rw [← sum_card_fiberwise_eq_card_filter, ← sum_card_fiberwise_eq_card_filter]
  exact sum_congr rfl fun i _ => h i

lemma select (t : Data m) (hw : t.mass ≤ c.mass) :
    ∃ s ⊆ c.T, s.card = t.T.card ∧ ∀ I, (c.cells s I).card = (t.cells t.T I).card := by
  have hex : ∀ i : Fin m, ∃ u ⊆ c.T.filter (fun x => c.label x = i), u.card = t.mass i :=
    fun i => exists_subset_card_eq (hw i)
  choose u hu hc using hex
  let s := univ.biUnion u
  have hs : s ⊆ c.T := by
    intro x hx
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp (hu i hi)).1
  have hmass : ∀ i, (s.filter fun x => c.label x = i).card = t.mass i := by
    intro i
    rw [← hc i]
    congr 1
    ext x
    constructor
    · intro h
      obtain ⟨hx, hxi⟩ := mem_filter.mp h
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp hx
      have e : j = i := (mem_filter.mp (hu j hj)).2.symm.trans hxi
      exact e ▸ hj
    · intro h
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ _, h⟩, (mem_filter.mp (hu i h)).2⟩
  have hcount := fun I => c.cells_count I t hmass
  exact ⟨s, hs, by simpa [cells] using hcount univ, hcount⟩

lemma mask_ind (t : Data m) (h : t.mask ≤ c.mask) {I : Finset (Fin m)}
    (hi : ind c.G (c.cells c.T I)) : ind t.G (t.cells t.T I) := by
  by_contra hn
  have h' := h I
  simp [mask, hi, hn] at h'

lemma no_split (t : Data m) (h : t.record ≤ c.record) (hlt : t.T.card < c.T.card) :
    False := by
  obtain ⟨s, hs, hcard, he⟩ := c.select t h.1
  have ha : alpha c.G s ≤ alpha t.G t.T := by
    refine alpha_le ?_
    intro A hA hi
    have hi' := c.extend_ind (hA.trans hs) hi
    have hu := c.mask_ind t h.2.1 hi'
    have hle := card_le_card (c.subset_cells hA)
    rw [he] at hle
    exact hle.trans (le_alpha (filter_subset _ _) hu)
  obtain ⟨B, hB, hi, hb⟩ := exists_alpha c.G (c.T \ s)
  let I := B.image c.label
  have hci : ind c.G (c.cells c.T I) := c.extend_ind (hB.trans sdiff_subset) hi
  have hti := c.mask_ind t h.2.1 hci
  have h1 := le_alpha (filter_subset _ _) hci
  have h2 := le_alpha (filter_subset _ _) hti
  change (c.cells c.T I).card ≤ alpha c.G c.T at h1
  change (t.cells t.T I).card ≤ alpha t.G t.T at h2
  have h3 : t.slack I ≤ c.slack I := h.2.2 I
  unfold slack at h3
  have h4 : B ∪ c.cells s I ⊆ c.cells c.T I := by
    apply union_subset (c.subset_cells (hB.trans sdiff_subset))
    intro x hx
    exact mem_filter.mpr ((mem_filter.mp hx).imp_left (fun h => hs h))
  have h5 : Disjoint B (c.cells s I) :=
    Disjoint.mono hB (filter_subset _ _) disjoint_sdiff.symm
  have h6 := card_le_card h4
  rw [card_union_of_disjoint h5, he] at h6
  have h7 := c.good.strict s (ssubset_iff_of_subset hs |>.mpr (by
    obtain ⟨x,hx⟩ := sdiff_nonempty_of_card_lt_card (hcard ▸ hlt : s.card < c.T.card)
    exact ⟨x, mem_sdiff.mp hx⟩)) (card_pos.mp (hcard.symm ▸ card_pos.mpr t.good.ne))
  omega

end Data

theorem order_bound (m : ℕ) : ∃ N : ℕ, ∀ c : Data m, c.T.card ≤ N := by
  by_contra! hh
  choose f hf using hh
  let d : ℕ → Data m := Nat.rec (f 0) (fun _ c => f c.T.card)
  have hmon : StrictMono (fun i => (d i).T.card) := by
    apply strictMono_nat_of_lt_succ
    intro i
    exact hf (d i).T.card
  obtain ⟨i,j,hij,h⟩ := wellQuasiOrdered_le (fun i => (d i).record)
  exact (d j).no_split (d i) h (hmon hij)

end Twin

def BoundedTwins (m : ℕ) (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∃ U ⊆ T, U.card ≤ m ∧ ∀ i ∈ T, ∃ j ∈ U, ∀ z ∈ T, G.Adj i z ↔ G.Adj j z

theorem bounded_minimal_order (m : ℕ) : ∃ N : ℕ, ∀ {V : Type} (G : SimpleGraph V)
    (T : Finset V), Minimal G T → BoundedTwins m G T → T.card ≤ N := by
  obtain ⟨N,hN⟩ := Twin.order_bound m
  refine ⟨N, ?_⟩
  intro V G T hm ht
  obtain ⟨U, _, hU, hp⟩ := ht
  obtain ⟨i, hi⟩ := hm.ne
  obtain ⟨j, hj, _⟩ := hp i hi
  obtain ⟨e⟩ : Nonempty (↥U ↪ Fin m) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hU)
  have hex : ∀ i : V, ∃ r : ↥U, i ∈ T → ∀ z ∈ T, G.Adj i z ↔ G.Adj r z := by
    intro x
    by_cases hx : x ∈ T
    · obtain ⟨r, hr, he⟩ := hp x hx
      exact ⟨⟨r, hr⟩, fun _ => he⟩
    · exact ⟨⟨j, hj⟩, fun h => (hx h).elim⟩
  choose r hr using hex
  have hgood : ∀ x ∈ T, ∀ y ∈ T, e (r x) = e (r y) →
      ∀ z ∈ T, G.Adj x z ↔ G.Adj y z := by
    intro x hx y hy he z hz
    rw [hr x hx z hz, hr y hy z hz, e.injective he]
  exact hN ⟨V, G, T, fun x => e (r x), hm, hgood⟩


end IGE
end


/- IGGap -/

noncomputable section
open Finset
open scoped Classical
namespace IGE

variable {V : Type} {G : SimpleGraph V} {T A B : Finset V}

private lemma small_positive_range {ι : Type} [Fintype ι] (f : ι → ℝ) {e : ℝ} (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ e ∧ ∀ i, 0 < f i → δ < f i := by
  let s := insert e ((univ.image f).filter fun r => 0 < r)
  have hne : s.Nonempty := ⟨e, mem_insert_self _ _⟩
  have hpos : 0 < s.min' hne := by
    rcases mem_insert.mp (s.min'_mem hne) with h | h
    · exact h.symm ▸ he
    · exact (mem_filter.mp h).2
  have hle : s.min' hne ≤ e := s.min'_le _ (mem_insert_self _ _)
  refine ⟨s.min' hne / 2, by linarith, by linarith, ?_⟩
  intro i hi
  have h : f i ∈ s :=
    mem_insert_of_mem (mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i), hi⟩)
  have := s.min'_le _ h
  linarith

variable (D : ∀ {V : Type}, SimpleGraph V → Finset V → ℝ)

private lemma small_order_gap (N : ℕ) {e : ℝ} (he : 0 < e)
    (heq : ∀ {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {T : Finset V}
        {U : Finset W} (f : ↥T ≃ ↥U), (∀ x y : ↥T, G.Adj x y ↔ H.Adj (f x) (f y)) →
        D G T = D H U) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ e ∧ ∀ {V : Type} (G : SimpleGraph V) (T : Finset V),
        T.card ≤ N → 0 < D G T → δ < D G T := by
  let f := fun z : (Σ n : Fin (N+1), SimpleGraph (Fin n.val)) => D z.2 univ
  obtain ⟨δ, hd, hd', hf⟩ := small_positive_range f he
  refine ⟨δ, hd, hd', ?_⟩
  intro V G T hn hpos
  let n : Fin (N+1) := ⟨T.card, Nat.lt_succ_of_le hn⟩
  let l : ↥T ≃ Fin n.val := Fintype.equivFinOfCardEq (by simp [n])
  let H : SimpleGraph (Fin n.val) := G.comap (fun i => (l.symm i).val)
  let u : Fin n.val ≃ ↥(univ : Finset (Fin n.val)) :=
    ⟨fun i => ⟨i, mem_univ _⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
  have h : D G T = f ⟨n,H⟩ := by
    apply heq (G := G) (H := H) (l.trans u)
    intro x y
    change G.Adj x y ↔ G.Adj (l.symm (l x)) (l.symm (l y))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [h] at hpos ⊢
  exact hf _ hpos

theorem gap_cover {m : ℕ} {e : ℝ} (he : 0 < e)
    (hn : ∀ {V : Type} (G : SimpleGraph V) (T : Finset V), 0 ≤ D G T)
    (hs : ∀ {V : Type} (G : SimpleGraph V) (T : Finset V), ∀ A ⊆ T,
        alpha G A + alpha G (T \ A) = alpha G T → D G A + D G (T \ A) ≤ D G T)
    (heq : ∀ {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {T : Finset V}
        {U : Finset W} (f : ↥T ≃ ↥U), (∀ x y : ↥T, G.Adj x y ↔ H.Adj (f x) (f y)) →
        D G T = D H U)
    (hzero : ∀ {V : Type} (G : SimpleGraph V) (T : Finset V), Minimal G T →
        (∀ A ⊂ T, D G A ≤ D G T → cover G A) → D G T = 0 → cover G T)
    (htwin : ∀ {V : Type} (G : SimpleGraph V) (T : Finset V), Minimal G T →
        (∀ A ⊂ T, D G A ≤ D G T → cover G A) → D G T ≤ e → BoundedTwins m G T) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ e ∧ ∀ {V : Type} (G : SimpleGraph V) (T : Finset V),
        D G T ≤ δ → cover G T := by
  obtain ⟨N,hN⟩ := bounded_minimal_order m
  obtain ⟨δ,hd,hd',hr⟩ := small_order_gap (@D) N he heq
  refine ⟨δ,hd,hd',?_⟩
  intro V G T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro ht
    have hmin : ∀ A ⊂ T, D G A ≤ D G T → cover G A :=
      fun A ha h => ih A ha (h.trans ht)
    by_contra hb
    have hm := minimal_of_defect D (hn G) (hs G T) hb hmin
    have hcard := hN G T hm (htwin G T hm hmin (ht.trans hd'))
    have hp : 0 < D G T :=
      lt_of_le_of_ne (hn G T) (fun h => hb (hzero G T hm hmin h.symm))
    exact (hr G T hcard hp).not_ge ht

end IGE
end


/- IGKeys -/

noncomputable section
open Finset
open scoped Classical
namespace IGE

variable {V : Type} {G : SimpleGraph V} {T A B : Finset V}

theorem twin_keys {ι : Type} (K : Finset ι) (R : V → ι → Prop)
    (he : ∀ x ∈ A, ∃ k ∈ K, R x k)
    (hr : ∀ x ∈ A, ∀ y ∈ A, ∀ k ∈ K, R x k → R y k →
      ∀ z ∈ T, G.Adj x z ↔ G.Adj y z) :
    ∃ U ⊆ A, U.card ≤ K.card ∧ ∀ x ∈ A, ∃ y ∈ U, ∀ z ∈ T, G.Adj x z ↔ G.Adj y z := by
  let J := K.filter fun k => ∃ x ∈ A, R x k
  have hh : ∀ k : ↥J, ∃ x ∈ A, R x k := fun k => (mem_filter.mp k.property).2
  choose f hf hf' using hh
  refine ⟨J.attach.image f, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact hf i
  · exact card_image_le.trans (card_attach.trans_le (card_le_card (filter_subset _ _)))
  · intro x hx
    obtain ⟨k, hk, h⟩ := he x hx
    let j : ↥J := ⟨k, mem_filter.mpr ⟨hk,x,hx,h⟩⟩
    exact ⟨f j, mem_image_of_mem _ (mem_attach _ _), hr x hx (f j) (hf j) k hk h (hf' j)⟩

theorem merge_twins {m b : ℕ} {H P : Finset V} (hs : H ⊆ T)
    (ht : BoundedTwins m G H) (hp : P ⊆ T) (hb : P.card ≤ b)
    (hn : ∀ i ∈ T \ H, ∃ j ∈ P, ∀ z ∈ T, G.Adj i z ↔ G.Adj j z) :
    BoundedTwins (m * 2^b + b) G T := by
  obtain ⟨U, _, hu, hrep⟩ := ht
  let K := U ×ˢ P.powerset
  let R := fun x : V => fun k : V × Finset V =>
    (∀ z ∈ H, G.Adj x z ↔ G.Adj k.1 z) ∧ (P.filter (G.Adj x)) = k.2
  have he : ∀ x ∈ H, ∃ k ∈ K, R x k := by
    intro x hx
    obtain ⟨y,hy,h⟩ := hrep x hx
    exact ⟨(y,P.filter (G.Adj x)), mem_product.mpr
      ⟨hy,mem_powerset.mpr (filter_subset _ _)⟩, h, rfl⟩
  have hr : ∀ x ∈ H, ∀ y ∈ H, ∀ k ∈ K, R x k → R y k →
      ∀ z ∈ T, G.Adj x z ↔ G.Adj y z := by
    intro x hx y hy k _ h1 h2 z hz
    by_cases hh : z ∈ H
    · exact (h1.1 z hh).trans (h2.1 z hh).symm
    obtain ⟨j,hj,hn'⟩ := hn z (mem_sdiff.mpr ⟨hz,hh⟩)
    have h : G.Adj x j ↔ G.Adj y j := by
      have h' := congrArg (fun s : Finset V => j ∈ s) (h1.2.trans h2.2.symm)
      simpa [hj] using h'
    rw [G.adj_comm (u := x), G.adj_comm (u := y), hn' x (hs hx), hn' y (hs hy),
        G.adj_comm (u := j) (v := x), G.adj_comm (u := j) (v := y)]
    exact h
  obtain ⟨W,hw,hc,hr'⟩ := twin_keys K R he hr
  refine ⟨W ∪ P, union_subset (hw.trans hs) hp, ?_, ?_⟩
  · have h : K.card ≤ m * 2^b := by
      rw [show K = U ×ˢ P.powerset from rfl, card_product, card_powerset]
      exact Nat.mul_le_mul hu (Nat.pow_le_pow_right (by decide) hb)
    exact (card_union_le _ _).trans (Nat.add_le_add (hc.trans h) hb)
  · intro x hx
    by_cases h : x ∈ H
    · obtain ⟨j,hj,h'⟩ := hr' x h
      exact ⟨j,mem_union_left _ hj,h'⟩
    · obtain ⟨j,hj,h'⟩ := hn x (mem_sdiff.mpr ⟨hx,h⟩)
      exact ⟨j,mem_union_right _ hj,h'⟩

end IGE
end


/- IGCMatch -/

noncomputable section
open Finset
open scoped Classical
namespace IGE.Color

variable {I : Type} [Fintype I]

private def cost (r c : I → ℕ) : ℕ := (∑ i, r i) + ∑ j, c j

private theorem cheaper {w : I → I → ℕ} {r c : I → ℕ}
    (h : ∀ i j, w i j ≤ r i + c j) {s t : Finset I}
    (hs : ∀ i ∈ s, 0 < r i) (hst : ∀ i ∈ s, ∀ j, w i j = r i + c j → j ∈ t)
    (hlt : t.card < s.card) :
    ∃ f g : I → ℕ, (∀ i j, w i j ≤ f i + g j) ∧ cost f g < cost r c := by
  let f (i : I) := r i - if i ∈ s then 1 else 0
  let g (i : I) := c i + if i ∈ t then 1 else 0
  refine ⟨f, g, ?_, ?_⟩
  · intro i j
    have H := h i j
    dsimp [f, g]
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi]
      by_cases hj : j ∈ t
      · rw [ite_eq_left hj]
        omega
      · have hne : w i j ≠ r i + c j := fun e => hj (hst i hi j e)
        omega
    · rw [ite_eq_right hi]
      omega
  · have hf : (∑ i, f i) + s.card = ∑ i, r i := by
      have h₁ : (∑ i : I, if i ∈ s then 1 else 0 : ℕ) = s.card := by
        rw [← sum_filter]
        simp
      rw [← h₁, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      dsimp [f]
      split
      · exact Nat.sub_add_cancel (hs i ‹_›)
      · simp
    have hg : (∑ i, g i) = (∑ i, c i) + t.card := by
      simp only [g, sum_add_distrib, ← sum_filter]
      simp
    unfold cost
    omega

theorem assigned (w : I → I → ℕ) :
    ∃ (r c : I → ℕ) (e : Equiv.Perm I),
      (∀ i j, w i j ≤ r i + c j) ∧ (∑ i, w i (e i)) = (∑ i, r i) + ∑ j, c j := by
  have H : ∃ n : ℕ, ∃ r c : I → ℕ, (∀ i j, w i j ≤ r i + c j) ∧ cost r c = n := by
    refine ⟨_, fun i => univ.sup (w i), fun _ => 0, fun i j => ?_, rfl⟩
    exact le_trans (le_sup (f := w i) (mem_univ j))
      (Nat.le_add_right ..)
  obtain ⟨r, c, hw, he⟩ := Nat.find_spec H
  have hmin (f g : I → ℕ) (h : ∀ i j, w i j ≤ f i + g j) : cost r c ≤ cost f g := by
    rw [he]
    exact Nat.find_min' H ⟨f, g, h, rfl⟩
  let u (i : I) := univ.filter fun j => w i j = r i + c j
  have hall : ∀ s : Finset I, s.card ≤ (s.biUnion u).card := by
    intro s
    let t := s.biUnion u
    have htt : ∀ i ∈ s, ∀ j, w i j = r i + c j → j ∈ t :=
      fun i hi j hij => mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, hij⟩⟩
    by_contra! hl
    change t.card < s.card at hl
    by_cases hs : ∀ i ∈ s, 0 < r i
    · obtain ⟨f,g,hg,hfg⟩ := cheaper hw hs htt hl
      exact (hmin f g hg).not_gt hfg
    · push Not at hs
      obtain ⟨i,hi,hi'⟩ := hs
      have ht : ∀ j ∈ tᶜ, 0 < c j := by
        intro j hj
        have := hw i j
        have hne : w i j ≠ r i + c j := fun e => mem_compl.mp hj (htt i hi j e)
        omega
      have hts : ∀ j ∈ tᶜ, ∀ i, w i j = c j + r i → i ∈ sᶜ := by
        intro j hj k hk
        rw [Nat.add_comm] at hk
        exact mem_compl.mpr fun hks => mem_compl.mp hj (htt k hks j hk)
      have hlt : sᶜ.card < tᶜ.card := by
        have := card_le_univ s
        rw [card_compl, card_compl]
        omega
      obtain ⟨g,f,hg,hfg⟩ := cheaper (w := fun j i => w i j)
        (fun j k => by rw [Nat.add_comm]; exact hw k j) ht hts hlt
      have hm := hmin f g fun k j => by rw [Nat.add_comm]; exact hg j k
      unfold cost at hm hfg
      omega
  obtain ⟨f,hf,hf'⟩ := (all_card_le_biUnion_card_iff_existsInjective' u).mp hall
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  refine ⟨r,c,e,hw,?_⟩
  calc
    _ = ∑ i, (r i + c (e i)) := sum_congr rfl fun i _ => (mem_filter.mp (hf' i)).2
    _ = _ := by rw [sum_add_distrib, Equiv.sum_comp e c]

end IGE.Color
end


/- IGCCover -/

noncomputable section
open Finset
open scoped Classical
namespace IGE
namespace Color

variable {U I V : Type} {G : SimpleGraph V} {T : Finset V}

def relation (p q : U → I) (x y : U) : Prop :=
  (p x = p y ∧ q x ≠ q y) ∨ (q x = q y ∧ p x ≠ p y)

theorem coords (F : Frame G T) {S : Finset V} (hs : S ⊆ T) :
    ∃ p q : S → Finset S, ∀ x y : S, G.Adj x y ↔ relation p q x y := by
  let p (x : S) := univ.filter fun y : S => F.row x y
  let q (x : S) := univ.filter fun y : S => F.col x y
  refine ⟨p, q, fun x y => ?_⟩
  have hs' (i : S) := hs i.property
  have hr : F.row x y ↔ p x = p y := by
    constructor
    · intro h
      ext z
      simp only [p, mem_filter, mem_univ, true_and]
      exact ⟨F.row_trans _ (hs' y) _ (hs' x) _ (hs' z)
        (F.row_symm _ (hs' x) _ (hs' y) h),
        F.row_trans _ (hs' x) _ (hs' y) _ (hs' z) h⟩
    · intro h
      have : y ∈ p y := mem_filter.mpr ⟨mem_univ _, F.row_refl _ (hs' y)⟩
      exact (mem_filter.mp (h.symm ▸ this : y ∈ p x)).2
  have hc : F.col x y ↔ q x = q y := by
    constructor
    · intro h
      ext z
      simp only [q, mem_filter, mem_univ, true_and]
      exact ⟨F.col_trans _ (hs' y) _ (hs' x) _ (hs' z)
        (F.col_symm _ (hs' x) _ (hs' y) h),
        F.col_trans _ (hs' x) _ (hs' y) _ (hs' z) h⟩
    · intro h
      have : y ∈ q y := mem_filter.mpr ⟨mem_univ _, F.col_refl _ (hs' y)⟩
      exact (mem_filter.mp (h.symm ▸ this : y ∈ q x)).2
  rw [F.adj _ (hs' x) _ (hs' y), hr, hc]
  rfl

private abbrev Palette (r c : I → ℕ) := (Σ i, Fin (r i)) ⊕ (Σ j, Fin (c j))

private def tag {r c : I → ℕ} (i j : I) :
    Fin (r i) ⊕ Fin (c j) → Palette r c
  | .inl x => .inl ⟨i, x⟩
  | .inr y => .inr ⟨j, y⟩

private theorem tag_inj {r c : I → ℕ} (i j : I) :
    Function.Injective (tag (r := r) (c := c) i j) := by
  intro x y h
  cases x <;> cases y <;> simp [tag] at h ⊢ <;> assumption

private theorem tag_shared {r c : I → ℕ} {i j k l : I}
    (x : Fin (r i) ⊕ Fin (c j)) (y : Fin (r k) ⊕ Fin (c l))
    (h : tag (r := r) (c := c) i j x = tag k l y) : i = k ∨ j = l := by
  cases x <;> cases y <;> simp [tag] at h
  · exact Or.inl h.1
  · exact Or.inr h.1

private theorem clique_codes [Fintype U] [Fintype I] (p q : U → I) :
    ∃ (f : U → ℕ) (A : Finset U), (∀ x, f x < A.card) ∧
      (∀ x y, f x = f y → x = y ∨ relation p q x y) ∧
      ∀ x ∈ A, ∀ y ∈ A, ¬ relation p q x y := by
  let cell (i j : I) := univ.filter fun x => p x = i ∧ q x = j
  obtain ⟨r,c,e,hw,hc⟩ := assigned (fun i j => (cell i j).card)
  let A := univ.filter fun x => q x = e (p x)
  have hcard : A.card = Fintype.card (Palette r c) := by
    rw [card_eq_sum_card_fiberwise (f := p) (t := univ) (s := A) (fun _ _ => mem_univ _)]
    have hh (i : I) : A.filter (fun x => p x = i) = cell i (e i) := by
      ext x
      simp only [A, cell, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨a,b⟩ => ⟨b, a.trans (congrArg e b)⟩,
        fun ⟨a,b⟩ => ⟨b.trans (congrArg e a.symm), a⟩⟩
    simp only [hh]
    rw [hc]
    simp [Palette, Fintype.card_sigma]
  have hf (i j : I) : Nonempty ((cell i j) ↪ (Fin (r i) ⊕ Fin (c j))) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa using hw i j
  let f (i j : I) (x : cell i j) : Palette r c := tag i j ((hf i j).some x)
  have hinj (i j : I) : Function.Injective (f i j) :=
    (tag_inj i j).comp (hf i j).some.injective
  let y (x : U) : cell (p x) (q x) := ⟨x, by simp [cell]⟩
  let code (x : U) := f (p x) (q x) (y x)
  let E := Fintype.equivFin (Palette r c)
  refine ⟨fun x => (E (code x)).val,A,?_,?_,?_⟩
  · intro x
    rw [hcard]
    exact (E (code x)).isLt
  · intro x z h
    have he : code x = code z := E.injective (Fin.ext h)
    have hs : p x = p z ∨ q x = q z :=
      tag_shared (r := r) (c := c) (i := p x) (j := q x) (k := p z) (l := q z)
        ((hf _ _).some (y x)) ((hf _ _).some (y z)) he
    by_cases hr : p x = p z
    · by_cases hq : q x = q z
      · left
        have hh (i j k l : I) (u : cell i j) (v : cell k l) (hi : i = k) (hj : j = l)
            (hu : f i j u = f k l v) : u.val = v.val := by
          subst k l
          exact congrArg Subtype.val (hinj i j hu)
        exact hh _ _ _ _ (y x) (y z) hr hq he
      · exact Or.inr (Or.inl ⟨hr,hq⟩)
    · exact Or.inr (Or.inr ⟨hs.resolve_left hr, hr⟩)
  · intro x hx z hz
    have hu : q x = e (p x) := (mem_filter.mp hx).2
    have hv : q z = e (p z) := (mem_filter.mp hz).2
    simp [relation, hu, hv]

end Color

theorem Frame.cover {V : Type} {G : SimpleGraph V} {T : Finset V} (F : Frame G T) :
    IGE.cover G T := by
  obtain ⟨p,q,h⟩ := Color.coords F (S := T) (Subset.refl T)
  obtain ⟨f,A,hf,hf',ha⟩ := Color.clique_codes p q
  have hn : A.card ≤ alpha G T := by
    rw [← card_image_of_injective A (Subtype.val_injective (p := fun x => x ∈ T))]
    apply le_alpha
    · intro i hi
      obtain ⟨x,_,rfl⟩ := mem_image.mp hi
      exact x.property
    · intro i hi j hj
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
      exact fun e => ha x hx y hy ((h x y).mp e)
  refine ⟨fun i => if hi : i ∈ T then f ⟨i,hi⟩ else 0, ?_, ?_⟩
  · intro i hi
    simpa [hi] using (hf ⟨i,hi⟩).trans_le hn
  · intro i hi j hj he
    simp only [dite_eq_left hi, dite_eq_left hj] at he
    exact (hf' ⟨i,hi⟩ ⟨j,hj⟩ he).imp (congrArg Subtype.val) (h _ _).mpr

end IGE
end


/- IGCEdge -/

noncomputable section
open Finset
open scoped Classical
namespace IGE.Color

variable {I : Type} [Fintype I]

def neigh (R : I → I → Prop) (i : I) := univ.filter (R i)
def opp (R : I → I → Prop) (i j : I) := R j i

private theorem eval_sum (R : I → I → Prop) (r c : I → ℕ) :
    (∑ i, ∑ j ∈ neigh R i, (r i + c j)) =
      (∑ i, (neigh R i).card * r i) + ∑ j, (neigh (opp R) j).card * c j := by
  simp only [sum_add_distrib, sum_const, smul_eq_mul]
  congr 1
  simp only [neigh, opp, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul]
  rfl

private theorem full_perm {R : I → I → Prop} {d : ℕ} (hd : 0 < d)
    (hl : ∀ i, (neigh R i).card ≤ d)
    (hr : ∀ j, (neigh (opp R) j).card ≤ d) :
    ∃ e : Equiv.Perm I, ∀ i,
      (neigh R i).card = d ∨ (neigh (opp R) (e i)).card = d → R i (e i) := by
  let u (i : I) : ℕ := if (neigh R i).card = d then 1 else 0
  let v (j : I) : ℕ := if (neigh (opp R) j).card = d then 1 else 0
  let w (i j : I) := if R i j then u i + v j else 0
  obtain ⟨r,c,e,hw,hcost⟩ := assigned w
  have hsum : (∑ i, u i) + ∑ j, v j ≤ (∑ i, r i) + ∑ j, c j := by
    apply Nat.le_of_mul_le_mul_left _ hd
    calc
      d * ((∑ i, u i) + ∑ j, v j) =
          ∑ i, ∑ j ∈ neigh R i, (u i + v j) := by
        rw [eval_sum, Nat.mul_add, mul_sum, mul_sum]
        congr 1
        · refine sum_congr rfl fun i _ => ?_
          dsimp [u]
          split <;> simp [*]
        · refine sum_congr rfl fun j _ => ?_
          dsimp [v]
          split <;> simp [*]
      _ ≤ ∑ i, ∑ j ∈ neigh R i, (r i + c j) := by
        refine sum_le_sum fun i _ => sum_le_sum fun j hj => ?_
        have hR : R i j := (mem_filter.mp hj).2
        simpa [w, hR] using hw i j
      _ ≤ _ := by
        rw [eval_sum, Nat.mul_add, mul_sum, mul_sum]
        exact Nat.add_le_add (sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hl i))
          (sum_le_sum fun j _ => Nat.mul_le_mul_right _ (hr j))
  have hl' (i : I) (_ : i ∈ univ) : w i (e i) ≤ u i + v (e i) := by
    dsimp [w]
    split <;> omega
  have heq : (∑ i, w i (e i)) = ∑ i, (u i + v (e i)) := by
    refine (sum_le_sum hl').antisymm ?_
    rw [sum_add_distrib, Equiv.sum_comp e v, hcost]
    exact hsum
  refine ⟨e, fun i hi => ?_⟩
  have hi' := (sum_eq_sum_iff_of_le hl').mp heq i (mem_univ _)
  by_contra hn
  rcases hi with h | h
  · simp [w, hn, u, h] at hi'
    omega
  · simp [w, hn, v, h] at hi'

private theorem fewer {R S : I → I → Prop} {d : ℕ} (h : ∀ i j, S i j → R i j)
    (hl : ∀ i, (neigh R i).card ≤ d + 1)
    (hx : ∀ i, (neigh R i).card = d + 1 → ∃ j, R i j ∧ ¬ S i j) :
    ∀ i, (neigh S i).card ≤ d := by
  intro i
  have hs : neigh S i ⊆ neigh R i := fun j hj =>
    mem_filter.mpr ⟨mem_univ _,h i j (mem_filter.mp hj).2⟩
  by_cases hi : (neigh R i).card = d + 1
  · obtain ⟨j,hj,hj'⟩ := hx i hi
    have hh : (neigh S i).card < (neigh R i).card :=
      card_lt_card ⟨hs,fun hn => hj' (mem_filter.mp (hn (mem_filter.mpr ⟨mem_univ j,hj⟩))).2⟩
    omega
  · have := card_le_card hs
    have := hl i
    omega

theorem edge_codes (R : I → I → Prop) (d : ℕ)
    (hl : ∀ i, (neigh R i).card ≤ d)
    (hr : ∀ j, (neigh (opp R) j).card ≤ d) :
    ∃ f : I → I → ℕ, (∀ i j, R i j → f i j < d) ∧
      ∀ i j k l, R i j → R k l → f i j = f k l → (i = k ↔ j = l) := by
  induction d generalizing R with
  | zero =>
    have hh (i j : I) (h : R i j) : False :=
      (hl i).not_gt (card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    exact ⟨fun _ _ => 0,fun i j h => (hh i j h).elim,fun i j _ _ h => (hh i j h).elim⟩
  | succ d ih =>
    obtain ⟨e,he⟩ := full_perm (Nat.succ_pos d) hl hr
    let S (i j : I) := R i j ∧ e i ≠ j
    have hl' : ∀ i, (neigh S i).card ≤ d := by
      apply fewer (fun _ _ h => h.1) hl
      exact fun i hi => ⟨e i, he i (Or.inl hi), fun h => h.2 rfl⟩
    have hr' : ∀ j, (neigh (opp S) j).card ≤ d := by
      apply fewer (fun _ _ h => h.1) hr
      intro j hj
      obtain ⟨i,rfl⟩ := e.surjective j
      exact ⟨i,he i (Or.inr hj),fun h => h.2 rfl⟩
    obtain ⟨f,hf,hf'⟩ := ih S hl' hr'
    refine ⟨fun i j => if e i = j then d else f i j, ?_, ?_⟩
    · intro i j h
      dsimp only
      split
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hf i j ⟨h,‹_›⟩)
    · intro i j k l hij hkl heq
      dsimp only at heq
      split at heq <;> rename_i h <;> split at heq <;> rename_i h'
      · rw [← h, ← h', e.apply_eq_iff_eq]
      · exact ((hf k l ⟨hkl,h'⟩).ne heq.symm).elim
      · exact ((hf i j ⟨hij,h⟩).ne heq).elim
      · exact hf' _ _ _ _ ⟨hij,h⟩ ⟨hkl,h'⟩ heq

end IGE.Color
end


/- IGCPerfect -/

noncomputable section
open Finset
open scoped Classical
namespace IGE
namespace Color

private theorem degree_bound {I U : Type} [Fintype I] [Fintype U]
    (H : SimpleGraph U) (p q : U → I) (R : I → I → Prop)
    (h : ∀ x y, p x = p y → q x ≠ q y → H.Adj x y)
    (he : ∀ i j, R i j → ∃ x, p x = i ∧ q x = j)
    (i : I) : (neigh R i).card ≤ H.cliqueNum := by
  have ht (j : neigh R i) : ∃ x, p x = i ∧ q x = j.val :=
    he i j (mem_filter.mp j.property).2
  choose f hf hf' using ht
  have hi : Function.Injective f := by
    intro a b h
    exact Subtype.ext ((hf' a).symm.trans ((congrArg q h).trans (hf' b)))
  have hh : H.IsClique (univ.image f) := by
    intro x hx y hy hn
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    refine h _ _ ((hf a).trans (hf b).symm) fun e => ?_
    exact hn (congrArg f (Subtype.ext ((hf' a).symm.trans (e.trans (hf' b)))))
  simpa [card_image_of_injective _ hi] using hh.card_le_cliqueNum

theorem perfect_of_codes {I U : Type} [Fintype I] [Fintype U]
    (H : SimpleGraph U) (p q : U → I)
    (h : ∀ x y, H.Adj x y ↔ relation p q x y) :
    H.chromaticNumber = (H.cliqueNum : ℕ∞) := by
  let R (i j : I) := ∃ x, p x = i ∧ q x = j
  have hl := degree_bound H p q R (fun x y a b => (h x y).mpr (Or.inl ⟨a,b⟩))
    (fun _ _ a => a)
  have hr := degree_bound H q p (opp R) (fun x y a b => (h x y).mpr (Or.inr ⟨a,b⟩))
    (fun _ _ ⟨x,a,b⟩ => ⟨x,b,a⟩)
  obtain ⟨f,hf,hf'⟩ := edge_codes R H.cliqueNum hl hr
  refine le_antisymm (SimpleGraph.Colorable.chromaticNumber_le ?_)
    SimpleGraph.cliqueNum_le_chromaticNumber
  have mem (x : U) : R (p x) (q x) := ⟨x,rfl,rfl⟩
  refine ⟨SimpleGraph.Coloring.mk (fun x => ⟨f (p x) (q x), hf _ _ (mem x)⟩) ?_⟩
  intro x y hxy he
  have hh := hf' _ _ _ _ (mem x) (mem y) (congrArg Fin.val he)
  rcases (h x y).mp hxy with ⟨e,ne⟩ | ⟨e,ne⟩
  · exact ne (hh.mp e)
  · exact ne (hh.mpr e)

end Color

theorem Frame.perfect {V : Type} {G : SimpleGraph V} {T : Finset V} (F : Frame G T)
    (S : Finset V) (h : S ⊆ T) :
    (G.induce (S : Set V)).chromaticNumber = ((G.induce (S : Set V)).cliqueNum : ℕ∞) := by
  obtain ⟨p,q,hpq⟩ := Color.coords F h
  exact Color.perfect_of_codes (G.induce (S : Set V)) p q hpq

end IGE
end
