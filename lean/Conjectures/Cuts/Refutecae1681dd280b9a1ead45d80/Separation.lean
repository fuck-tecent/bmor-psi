import Mathlib
import Conjectures.Cuts.Refutecae1681dd280b9a1ead45d80.Framework

/-
Pairwise common contexts constrain overlaps of projected footprints, even without a global common context.
-/

section

open Finset

namespace E611

variable {V : Type} [DecidableEq V] {A B : Finset (Finset V)} {b : ℕ}

def Thin (A : Finset (Finset V)) : Prop :=
  ∀ X ∈ A, ∀ Y ∈ A, ∀ u ∈ X, u ∈ Y → ∀ v ∈ X, v ∈ Y → u ≠ v → X = Y

def Meets (A B : Finset (Finset V)) : Prop :=
  ∀ X ∈ A, ∀ Y ∈ B, ∃ u ∈ X, u ∈ Y

omit [DecidableEq V] in
theorem Meets.symm (h : Meets A B) : Meets B A := by
  intro Y hY X hX
  obtain ⟨u,hu,hv⟩ := h X hX Y hY
  exact ⟨u,hv,hu⟩

private theorem pin (ht : Thin A) (hm : Meets A B)
    (hs : ∀ X ∈ B, X.card ≤ b) (u : V) (h : b < (A.filter (u ∈ ·)).card) :
    ∀ Y ∈ B, u ∈ Y := by
  intro Y hY
  by_contra hu
  let P := A.filter (u ∈ ·)
  have hp : ∀ X ∈ P, ∃ v ∈ X, v ∈ Y := fun X hx => hm X (mem_filter.mp hx).1 Y hY
  have hi : ∀ v ∈ Y, (P.filter (v ∈ ·)).card ≤ 1 := by
    intro v hv
    rw [card_le_one]
    intro X hX X' hX'
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hX
    obtain ⟨h₃,h₄⟩ := mem_filter.mp hX'
    obtain ⟨h₅,h₆⟩ := mem_filter.mp h₁
    obtain ⟨h₇,h₈⟩ := mem_filter.mp h₃
    exact ht X h₅ X' h₇ u h₆ h₈ v h₂ h₄ (by rintro rfl; contradiction)
  have hsub : P ⊆ Y.biUnion (fun v => P.filter (v ∈ ·)) := by
    intro X hX
    obtain ⟨v,hv,hy⟩ := hp X hX
    exact mem_biUnion.mpr ⟨v,hy,mem_filter.mpr ⟨hX,hv⟩⟩
  apply (Nat.not_le_of_lt h)
  calc
    P.card ≤ _ := card_le_card hsub
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _v ∈ Y, 1 := sum_le_sum hi
    _ = Y.card := by simp
    _ ≤ b := hs _ hY

theorem thin_common (ht : Thin A) (hu : Thin B) (hm : Meets A B)
    (hs : ∀ X ∈ A, X.card ≤ b) (hs' : ∀ X ∈ B, X.card ≤ b)
    (ha : b*b < A.card) (hb : b*b < B.card) :
    ∃ u, (∀ X ∈ A, u ∈ X) ∧ (∀ X ∈ B, u ∈ X) := by
  obtain ⟨Y,hY⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt hb)
  have he : ∃ u ∈ Y, b < (A.filter (u ∈ ·)).card := by
    by_contra! h
    have hsub : A ⊆ Y.biUnion (fun u => A.filter (u ∈ ·)) := by
      intro X hX
      obtain ⟨u,hx,hy⟩ := hm X hX Y hY
      exact mem_biUnion.mpr ⟨u,hy,mem_filter.mpr ⟨hX,hx⟩⟩
    apply Nat.not_le_of_lt ha
    calc
      A.card ≤ _ := card_le_card hsub
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _u ∈ Y, b := sum_le_sum h
      _ = Y.card * b := by simp
      _ ≤ b*b := Nat.mul_le_mul_right _ (hs' _ hY)
  obtain ⟨u, hy, hx⟩ := he
  have huB := pin ht hm hs' u hx
  refine ⟨u, pin hu hm.symm hs u ?_, huB⟩
  rw [filter_true_of_mem huB]
  exact (Nat.le_mul_of_pos_right b (by have := card_pos.mpr ⟨u,hy⟩; have := hs' _ hY; omega)).trans_lt hb

end E611

end

section

open Finset
open scoped Classical
noncomputable section

namespace E611

variable {J m d : ℕ} {L : Fin m → Type} {D : Device J m d L} {t u : Kind d}
  {a b : Label J L} {s r : Slot J m} {i j : Fin m} {n : ℕ}
  {A B : Finset (Label J L)}

def Joint (D : Device J m d L) (t : Kind d) (a : Label J L)
    (u : Kind d) (b : Label J L) (n : ℕ) : Prop :=
  ∃ s r c, n ≤ s.1.val ∧ n ≤ r.1.val ∧ AtKey D t a s c ∧ AtKey D u b r c

def Cross (D : Device J m d L) (t : Kind d) (A : Finset (Label J L))
    (u : Kind d) (B : Finset (Label J L)) (n : ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, Joint D t a u b n

def Apart (D : Device J m d L) (t : Kind d) (a : Label J L)
    (u : Kind d) (b : Label J L) (f g : Equiv.Perm (Bits (height J m))) : Prop :=
  ∀ s r c, AtKey D t a s c → AtKey D u b r c →
    Disjoint ((tree D t a s).image f) ((tree D u b r).image g)

def tails (D : Device J m d L) (t : Kind d) (A : Finset (Label J L)) (n : ℕ) :
    Finset (Bits (height J m)) :=
  univ.filter fun y => ∃ a ∈ A, ∃ s : Slot J m, n ≤ s.1.val ∧ y ∈ tree D t a s

theorem mem_tails {y : Bits (height J m)} :
    y ∈ tails D t A n ↔ ∃ a ∈ A, ∃ s : Slot J m, n ≤ s.1.val ∧ y ∈ tree D t a s := by
  simp only [tails, mem_filter, mem_univ, true_and]

theorem Joint.symm (h : Joint D t a u b n) : Joint D u b t a n := by
  obtain ⟨s,r,c,hs,hr,ha,hb⟩ := h
  exact ⟨r,s,c,hr,hs,hb,ha⟩

theorem Cross.symm (h : Cross D t A u B n) : Cross D u B t A n :=
  fun b hb a ha => (h a ha b hb).symm

theorem Apart.symm {f g : Equiv.Perm (Bits (height J m))} (h : Apart D t a u b f g) :
    Apart D u b t a g f := fun r s c hb ha => (h s r c ha hb).symm

theorem common_of_key (hne : t ≠ u) {c : Ctx L}
    (hs : AtKey D t a s c) (hr : AtKey D u b r c) (hi : i ≤ s.1) (hj : i ≤ r.1)
    {l : L i} (hl : l ∈ D.block t a.1 i) (hk : l ∈ D.block u b.1 i) : c i = l := by
  have ea := point_mem (D := D) (t := t) (a := a) hi
  have eb := point_mem (D := D) (t := u) (a := b) hj
  rw [hs.eq (by omega)] at ea
  rw [hr.eq (by omega)] at eb
  by_contra e
  exact D.block_diff _ _ _ _ _ hne (D.block_unique _ _ _ _ _ _ _ ea eb hl hk e)

theorem Joint.past (h : Joint D t a u b i.val) {j : Fin m} (hj : j < i) :
    a.1.1.2 j = b.1.1.2 j := by
  obtain ⟨s,r,c,hs,hr,ha,hb⟩ := h
  have q := (ha.eq (j := j) (by omega)).trans (hb.eq (by omega)).symm
  rw [point_prev (show j < s.1 by omega), point_prev (show j < r.1 by omega)] at q
  exact q

def lines (D : Device J m d L) (t : Kind d) (A : Finset (Label J L)) (i : Fin m) :
    Finset (Finset (L i)) := A.image (fun a => D.block t a.1 i)

theorem lines_thin (D : Device J m d L) (t : Kind d) (A : Finset (Label J L)) (i : Fin m) :
    Thin (lines D t A i) := by
  intro X hx Y hy
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  obtain ⟨b,_,rfl⟩ := mem_image.mp hy
  intro l h₁ h₂ k h₃ h₄ e
  exact D.block_unique _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ e

theorem lines_bound {X : Finset (L i)} (h : X ∈ lines D t A i) :
    X.card ≤ 2 * unitSize J i.val := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp h
  exact D.block_card _ _ _

theorem Cross.lines_meet (h : Cross D t A u B i.val) :
    Meets (lines D t A i) (lines D u B i) := by
  intro X hX Y hY
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hX
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hY
  obtain ⟨s,r,c,hs,hr,h₁,h₂⟩ := h a ha b hb
  refine ⟨c i, ?_, ?_⟩
  · rw [← h₁.eq (by omega)]
    exact point_mem hs
  · rw [← h₂.eq (by omega)]
    exact point_mem hr

def Shared (D : Device J m d L) (t : Kind d) (A : Finset (Label J L))
    (i : Fin m) (l : L i) : Prop := ∀ a ∈ A, l ∈ D.block t a.1 i

theorem line_in {i : Fin m} (D : Device J m d L) (t : Kind d) (ha : a ∈ A) :
    D.block t a.1 i ∈ lines D t A i := mem_image_of_mem _ ha

theorem Cross.get_shared (h : Cross D t A u B i.val)
    (ha : (2 * unitSize J i.val) * (2 * unitSize J i.val) < (lines D t A i).card)
    (hb : (2 * unitSize J i.val) * (2 * unitSize J i.val) < (lines D u B i).card) :
    ∃ l : L i, Shared D t A i l ∧ Shared D u B i l := by
  obtain ⟨l,hl,hl'⟩ := thin_common (lines_thin _ _ _ _) (lines_thin _ _ _ _)
    h.lines_meet (fun _ hx => lines_bound hx) (fun _ hx => lines_bound hx) ha hb
  exact ⟨l, fun _ h' => hl _ (line_in _ _ h'), fun _ h' => hl' _ (line_in _ _ h')⟩

def stays (A : Finset (Label J L)) (i : Fin m) (l : L i) :=
  A.filter fun a => a.1.1.2 i = l

theorem stays_iff {l : L i} :
    a ∈ stays A i l ↔ a ∈ A ∧ a.1.1.2 i = l := mem_filter

theorem stays_later {l : L i} (e : a.1.1.2 i = l) (hs : i ≤ s.1)
    (hp : (point D t a s).2 i = l) : i < s.1 := by
  rcases hs.eq_or_lt with he|he
  · subst i
    exact False.elim (point_ne _ _ _ _ (hp.trans e.symm))
  · exact he

theorem stops_now {l : L i} (e : a.1.1.2 i ≠ l) (hs : i ≤ s.1)
    (hp : (point D t a s).2 i = l) : i = s.1 := by
  rcases hs.eq_or_lt with he|he
  · exact he
  · rw [point_prev he] at hp
    contradiction

theorem Cross.next (h : Cross D t A u B i.val) (hne : t ≠ u) {l : L i}
    (ha : Shared D t A i l) (hb : Shared D u B i l) :
    Cross D t (stays A i l) u (stays B i l) (i.val+1) := by
  intro a ax b bx
  obtain ⟨ax',aa⟩ := stays_iff.mp ax
  obtain ⟨bx',bb⟩ := stays_iff.mp bx
  obtain ⟨s,r,c,hs,hr,h₁,h₂⟩ := h a ax' b bx'
  have e := common_of_key hne h₁ h₂ (i := i) hs hr (ha _ ax') (hb _ bx')
  exact ⟨s,r,c,stays_later aa hs ((h₁.eq (by omega)).trans e),
    stays_later bb hr ((h₂.eq (by omega)).trans e), h₁,h₂⟩

end E611
end

end

section

open Finset
open scoped Classical
noncomputable section

namespace E611

variable {J m d : ℕ} {L : Fin m → Type} {D : Device J m d L} {t u : Kind d}
  {a b : Label J L} {s r : Slot J m} {i j : Fin m} {n : ℕ}
  {A B : Finset (Label J L)}

def width (J m n : ℕ) : ℝ := small J n * 2^height J m

theorem width_nn (J m n : ℕ) : 0 ≤ width J m n := by
  unfold width small
  positivity

theorem shield_exists (D : Device J m d L) (i : Fin m) (X : Finset (L i)) :
    ∃ E : Finset (Bits (height J m)), (E.card : ℝ) ≤ 2 * width J m i.val ∧
      ∀ (t : Kind d) (a : Label J L) (s : Slot J m), i ≤ s.1 → X ⊆ D.block t a.1 i →
      ∀ l ∈ X, l ≠ (point D t a s).2 i → tree D t a s ⊆ E := by
  by_cases hx : X.Nonempty
  · obtain ⟨l,hl⟩ := hx
    by_cases hh : ∃ k ∈ X, k ≠ l
    · obtain ⟨k,hk,hkl⟩ := hh
      refine ⟨D.slice i l ∪ D.slice i k, ?_, ?_⟩
      · have hc : (((D.slice i l ∪ D.slice i k).card) : ℝ) ≤
            ((D.slice i l).card : ℝ) + (D.slice i k).card := by
          exact_mod_cast card_union_le (D.slice i l) (D.slice i k)
        unfold width
        linarith only [hc,D.slice_card i l,D.slice_card i k]
      · intro t a s h hs v hv _
        by_cases e : l = (point D t a s).2 i
        · exact Subset.trans (tree_avoid h (hs hk) (by rw [← e]; exact hkl)) subset_union_right
        · exact Subset.trans (tree_avoid h (hs hl) e) subset_union_left
    · push Not at hh
      refine ⟨D.slice i l, (D.slice_card i l).trans ?_, ?_⟩
      · change width J m i.val ≤ _
        linarith only [width_nn J m i.val]
      · intro t a s h hs v hv e
        rw [hh v hv] at e
        exact tree_avoid h (hs hl) e
  · refine ⟨∅, by simpa using mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (width_nn J m i.val), ?_⟩
    intro t a s h hs v hv
    exact (hx ⟨v,hv⟩).elim

def shield (D : Device J m d L) (i : Fin m) (X : Finset (L i)) :=
  (shield_exists D i X).choose

theorem shield_card (D : Device J m d L) (i : Fin m) (X : Finset (L i)) :
    ((shield D i X).card : ℝ) ≤ 2 * width J m i.val := (shield_exists D i X).choose_spec.1

theorem shield_sub {X : Finset (L i)} (h : i ≤ s.1) (hb : X ⊆ D.block t a.1 i)
    {l : L i} (hl : l ∈ X) (he : l ≠ (point D t a s).2 i) :
    tree D t a s ⊆ shield D i X := (shield_exists D i X).choose_spec.2 _ _ _ h hb _ hl he

theorem full_shield (D : Device J m d L) (t : Kind d) (a : Label J L)
    (h : i ≤ s.1) : tree D t a s ⊆ shield D i (D.block t a.1 i) := by
  by_cases e : a.1.1.2 i = (point D t a s).2 i
  · let v : Exit J i := ⟨0, unit_pos _ _⟩
    exact shield_sub h (Subset.refl _) (D.turn_mem t a.1 i v)
      (by rw [← e]; exact D.turn_ne _ _ _ _)
  · exact shield_sub h (Subset.refl _) (D.stay_mem _ _ _) e

theorem tails_bound (D : Device J m d L) (t : Kind d) (A : Finset (Label J L))
    (i : Fin m) : ((tails D t A i.val).card : ℝ) ≤
      (lines D t A i).card * (2 * width J m i.val) := by
  have he : tails D t A i.val ⊆ (lines D t A i).biUnion (shield D i) := by
    intro y hy
    obtain ⟨a,ha,s,hs,hys⟩ := mem_tails.mp hy
    exact mem_biUnion.mpr ⟨_,line_in D t ha,full_shield D t a hs hys⟩
  calc
    _ ≤ ((∑ X ∈ lines D t A i, (shield D i X).card : ℕ) : ℝ) := by
      exact_mod_cast (card_le_card he).trans card_biUnion_le
    _ = ∑ X ∈ lines D t A i, ((shield D i X).card : ℝ) := by rw [Nat.cast_sum]
    _ ≤ ∑ _ ∈ lines D t A i, 2 * width J m i.val :=
      sum_le_sum fun X _ => shield_card D i X
    _ = _ := by rw [sum_const, nsmul_eq_mul]

def demands (A : Finset (Label J L)) (i : Fin m) (l : L i) (j : Fin m) :=
  (A.filter (fun a => a.1.1.2 i ≠ l)).image (fun a => a.1.1.2 j)

theorem demand_mem (ha : a ∈ A) {l : L i} (e : a.1.1.2 i ≠ l) (j : Fin m) :
    a.1.1.2 j ∈ demands A i l j :=
  mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,e⟩,rfl⟩

theorem Cross.demand_common (h : Cross D t A u B i.val) (hne : t ≠ u) {l : L i}
    (ha : Shared D t A i l) (hb : Shared D u B i l)
    (bc : b ∈ stays B i l) (hj : j.val = i.val+1) :
    demands A i l j ⊆ D.block u b.1 j := by
  intro v hv
  obtain ⟨a,ax,rfl⟩ := mem_image.mp hv
  obtain ⟨aA,aa⟩ := mem_filter.mp ax
  obtain ⟨bB,bb⟩ := stays_iff.mp bc
  obtain ⟨s,r,c,hs,hr,h₁,h₂⟩ := h a aA b bB
  have e := common_of_key hne h₁ h₂ (i := i) hs hr (ha _ aA) (hb _ bB)
  have e₁ := stops_now aa hs ((h₁.eq (by omega)).trans e)
  have e₂ := stays_later bb hr ((h₂.eq (by omega)).trans e)
  rw [← point_other (D := D) (t := t) (a := a) (s := s) (i := j) (by omega),
    h₁.eq (by omega), ← h₂.eq (by omega)]
  exact point_mem (by omega)

def margin (D : Device J m d L) (A : Finset (Label J L)) (i : Fin m) (l : L i) :
    Finset (Bits (height J m)) :=
  if hj : i.val+1 < m then
    shield D ⟨i.val+1,hj⟩ (demands A i l ⟨i.val+1,hj⟩)
  else ∅

theorem margin_card (D : Device J m d L) (A : Finset (Label J L)) (i : Fin m) (l : L i) :
    ((margin D A i l).card : ℝ) ≤ 2 * width J m (i.val+1) := by
  unfold margin
  split
  · exact shield_card _ _ _
  · simp only [card_empty,Nat.cast_zero]
    exact mul_nonneg (by norm_num) (width_nn _ _ _)

theorem Cross.key_next (h : Cross D t A u B i.val) (hne : t ≠ u) {l : L i}
    (ha : Shared D t A i l) (hb : Shared D u B i l) (ax : a ∈ A) (bx : b ∈ B)
    (hs : i = s.1) (hr : i < r.1) (es : (point D t a s).2 i = l)
    (er : (point D u b r).2 i = l) {y : Bits (height J m)}
    (hy : y ∈ tree D u b r) (hn : y ∉ margin D A i l) :
    AtKey D t a s (point D u b r).2 := by
  intro k hk
  rcases lt_trichotomy k i with hi | hi | hi
  · rw [point_prev (show k < s.1 by omega), point_prev (lt_trans hi hr)]
    exact (h _ ax _ bx).past hi
  · subst k
    exact es.trans er.symm
  · have he : k.val = i.val+1 := by omega
    rw [point_other (show k ≠ s.1 by omega)]
    by_contra e
    apply hn
    have hh : i.val+1 < m := by omega
    rw [margin,dite_eq_left hh]
    have heq : (⟨i.val+1,hh⟩ : Fin m) = k := Fin.ext he.symm
    rw [heq]
    have bc : b ∈ stays B i l := stays_iff.mpr ⟨bx, by rw [point_prev hr] at er; exact er⟩
    have aa : a.1.1.2 i ≠ l := by
      intro hh'
      have := stays_later hh' (le_of_eq hs) es
      omega
    exact shield_sub (show k ≤ r.1 by omega) (h.demand_common hne ha hb bc he)
      (demand_mem ax aa k) e hy

end E611
end

end

section

open Finset
open scoped Classical
noncomputable section

namespace E611

variable {J m d : ℕ} {L : Fin m → Type} {D : Device J m d L} {t u : Kind d}
  {a b : Label J L} {s r : Slot J m} {i j : Fin m} {n : ℕ}
  {A B : Finset (Label J L)} {l : L i}
  {f g : Equiv.Perm (Bits (height J m))}

def overhang (D : Device J m d L) (A : Finset (Label J L)) (i : Fin m) (l : L i) :=
  D.slice i l ∪ margin D A i l

theorem cast_union_card {V : Type} [DecidableEq V] (X Y : Finset V) :
    ((X ∪ Y).card : ℝ) ≤ (X.card : ℝ) + Y.card := by
  exact_mod_cast card_union_le X Y

theorem overhang_card (D : Device J m d L) (A : Finset (Label J L)) (i : Fin m) (l : L i)
    (f : Equiv.Perm (Bits (height J m))) :
    (((overhang D A i l).image f).card : ℝ) ≤ width J m i.val + 2 * width J m (i.val+1) := by
  rw [card_image_of_injective _ f.injective]
  unfold overhang
  apply (cast_union_card (D.slice i l) (margin D A i l)).trans
  exact add_le_add (D.slice_card i l) (margin_card D A i l)

theorem point_forced (hs : i ≤ s.1) (ha : Shared D t A i l) (ax : a ∈ A)
    {x : Bits (height J m)} (hx : x ∈ tree D t a s) (hn : x ∉ overhang D B i l) :
    (point D t a s).2 i = l := by
  by_contra e
  exact hn (mem_union_left _ (tree_avoid hs (ha _ ax) (Ne.symm e) hx))

theorem Cross.must_continue (h : Cross D t A u B i.val) (hne : t ≠ u)
    (ha : Shared D t A i l) (hb : Shared D u B i l)
    (ax : a ∈ A) (bx : b ∈ B) (hs : i ≤ s.1) (hr : i ≤ r.1)
    (es : (point D t a s).2 i = l) (er : (point D u b r).2 i = l)
    (hp : Apart D t a u b f g) {x y : Bits (height J m)}
    (hx : x ∈ tree D t a s) (hy : y ∈ tree D u b r) (e : f x = g y)
    (hn : y ∉ overhang D A i l) : i < s.1 := by
  by_contra! hle
  have he := le_antisymm hs hle
  have hbad : ¬∃ c, AtKey D t a s c ∧ AtKey D u b r c := by
    rintro ⟨c, ca, cb⟩
    exact disjoint_iff_ne.mp (hp _ _ _ ca cb) _ (mem_image_of_mem _ hx)
      _ (mem_image_of_mem _ hy) e
  apply hbad
  rcases hr.eq_or_lt with he'|hr'
  · obtain ⟨s',r',c,hs',hr',ca,cb⟩ := h _ ax _ bx
    have ec := common_of_key hne ca cb (i := i) hs' hr' (ha _ ax) (hb _ bx)
    have es' : s = s' := by
      apply key_force (show s.1 ≤ s'.1 by omega)
      rw [← he, es, ca.eq (by omega), ec]
    have er' : r = r' := by
      apply key_force (show r.1 ≤ r'.1 by omega)
      rw [← he', er, cb.eq (by omega), ec]
    exact ⟨c, es'.symm ▸ ca, er'.symm ▸ cb⟩
  · exact ⟨_, h.key_next hne ha hb ax bx he hr' es er hy
      (fun e' => hn (mem_union_right _ e')), Key.refl _ _⟩

def clash (D : Device J m d L) (t : Kind d) (A : Finset (Label J L))
    (u : Kind d) (B : Finset (Label J L)) (n : ℕ) (f g : Equiv.Perm (Bits (height J m))) :=
  (tails D t A n).image f ∩ (tails D u B n).image g

theorem Cross.clash_step (h : Cross D t A u B i.val) (hne : t ≠ u)
    (ha : Shared D t A i l) (hb : Shared D u B i l)
    (hp : ∀ a ∈ A, ∀ b ∈ B, Apart D t a u b f g) :
    clash D t A u B i.val f g ⊆
      (overhang D B i l).image f ∪ (overhang D A i l).image g ∪
      clash D t (stays A i l) u (stays B i l) (i.val+1) f g := by
  intro z hz
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h₁
  obtain ⟨y,hy,e⟩ := mem_image.mp h₂
  obtain ⟨a,ax,s,hs,hx⟩ := mem_tails.mp hx
  obtain ⟨b,bx,r,hr,hy⟩ := mem_tails.mp hy
  by_cases hn : x ∈ overhang D B i l
  · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hn))
  by_cases hm : y ∈ overhang D A i l
  · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨y, hm, e⟩))
  have es := point_forced hs ha ax hx hn
  have er := point_forced hr hb bx hy hm
  have hs' := h.must_continue hne ha hb ax bx hs hr es er (hp _ ax _ bx) hx hy e.symm hm
  have hr' := h.symm.must_continue hne.symm hb ha bx ax hr hs er es (hp _ ax _ bx).symm hy hx e hn
  rw [point_prev hs'] at es
  rw [point_prev hr'] at er
  apply mem_union_right
  refine mem_inter.mpr ⟨mem_image_of_mem _ (mem_tails.mpr ?_),
    mem_image.mpr ⟨y,mem_tails.mpr ?_,e⟩⟩
  · exact ⟨a,stays_iff.mpr ⟨ax,es⟩,s,hs',hx⟩
  · exact ⟨b,stays_iff.mpr ⟨bx,er⟩,r,hr',hy⟩

def fee (J m n : ℕ) : ℝ :=
  (2 + 2 * ((2 * unitSize J n : ℕ) : ℝ) * ((2 * unitSize J n : ℕ) : ℝ)) * width J m n +
    4 * width J m (n+1)

theorem fee_nn (J m n : ℕ) : 0 ≤ fee J m n := by
  unfold fee
  have := width_nn J m n
  have := width_nn J m (n+1)
  positivity

theorem small_side (hc : (lines D t A i).card ≤ (2 * unitSize J i.val) * (2 * unitSize J i.val))
    (f : Equiv.Perm (Bits (height J m))) :
    (((tails D t A i.val).image f).card : ℝ) ≤ fee J m i.val := by
  rw [card_image_of_injective _ f.injective]
  apply (tails_bound _ _ _ _).trans
  have hb : ((lines D t A i).card : ℝ) ≤ ((2 * unitSize J i.val : ℕ) : ℝ) *
      ((2 * unitSize J i.val : ℕ) : ℝ) := by exact_mod_cast hc
  unfold fee
  have h₁ := width_nn J m i.val
  linarith only [mul_le_mul_of_nonneg_right hb h₁,h₁,width_nn J m (i.val+1)]

set_option maxHeartbeats 800000 in
theorem Cross.clash_cost (h : Cross D t A u B n) (hne : t ≠ u)
    (hp : ∀ a ∈ A, ∀ b ∈ B, Apart D t a u b f g) (hn : n ≤ m) :
    ((clash D t A u B n f g).card : ℝ) ≤ ∑ k ∈ Ico n m, fee J m k := by
  induction hn using Nat.decreasingInduction generalizing A B with
  | self =>
    have he : tails D t A m = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨a,_,s,hs,_⟩ := mem_tails.mp hx
      omega
    simp [clash, he]
  | of_succ n hn ih =>
    let i : Fin m := ⟨n,hn⟩
    have hb : fee J m n ≤ ∑ k ∈ Ico n m, fee J m k :=
      single_le_sum (fun k _ => fee_nn _ _ k) (mem_Ico.mpr ⟨le_rfl,hn⟩)
    by_cases ha : (lines D t A i).card ≤ (2 * unitSize J n) * (2 * unitSize J n)
    · exact (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans ((small_side ha f).trans hb)
    by_cases hb' : (lines D u B i).card ≤ (2 * unitSize J n) * (2 * unitSize J n)
    · exact (Nat.cast_le.mpr (card_le_card inter_subset_right)).trans ((small_side hb' g).trans hb)
    have hi : Cross D t A u B i.val := h
    obtain ⟨l,h₁,h₂⟩ := hi.get_shared (lt_of_not_ge ha) (lt_of_not_ge hb')
    have hv := hi.next hne h₁ h₂
    have hw := ih hv (fun a ax b bx => hp _ (stays_iff.mp ax).1 _ (stays_iff.mp bx).1)
    have hx := Nat.cast_le (α := ℝ) |>.mpr (card_le_card (hi.clash_step hne h₁ h₂ hp))
    apply hx.trans
    apply (cast_union_card _ _).trans
    have hI : Ico n m = insert n (Ico (n+1) m) := by
      ext k
      simp only [mem_Ico,mem_insert]
      omega
    rw [hI,sum_insert (by simp)]
    refine add_le_add ?_ hw
    apply (cast_union_card _ _).trans
    apply (add_le_add (overhang_card D B i l f) (overhang_card D A i l g)).trans
    change width J m n + 2 * width J m (n+1) + (width J m n + 2 * width J m (n+1)) ≤ fee J m n
    unfold fee
    have hh := width_nn J m n
    nlinarith only [mul_nonneg (sq_nonneg (((2 * unitSize J n : ℕ) : ℝ))) hh]

end E611
end

end

section

open Finset
noncomputable section

namespace E611

def budget (J m : ℕ) : ℝ := ∑ n ∈ range m, fee J m n

theorem budget_nn (J m : ℕ) : 0 ≤ budget J m :=
  sum_nonneg fun _ _ => fee_nn _ _ _

theorem width_bound (J m n : ℕ) :
    (2:ℝ)^(5*(J+n)) * width J m n ≤ 2 * 2^height J m := by
  have hh : (2:ℝ) * ((J : ℝ) + n) + 1 ≤ 2 * 2^(J+n) := by
    exact_mod_cast (by have : J+n < 2^(J+n) := Nat.lt_two_pow_self; omega :
      2 * (J+n) + 1 ≤ 2 * 2^(J+n))
  have hpow : (2:ℝ)^(5*(J+n)) * 2^(J+n) ≤ 2^(10*(J+n)) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  unfold width small
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (2:ℝ)^(5*(J+n))),hpow]

theorem unit_pow (J n : ℕ) :
    (2:ℝ)^(4*(J+n)) = (unitSize J n : ℝ)^2 := by
  unfold unitSize
  rw [Nat.cast_pow,← pow_mul,Nat.mul_comm (J+n) 2,pow_mul, pow_mul (↑(4:ℕ) : ℝ)]
  norm_num

theorem fee_bound (J m n : ℕ) :
    (2:ℝ)^(J+n) * fee J m n ≤ 28 * (2:ℝ)^height J m := by
  have hh := width_bound J m n
  have hpow : (2:ℝ)^(5*(J+n)) = 2^(J+n) * (unitSize J n : ℝ)^2 := by
    rw [← unit_pow, ← pow_add]
    congr 1
    omega
  rw [hpow] at hh
  have ha := (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num)
    (show J+n ≤ 5*(J+n) by omega))
  have hb := (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num)
    (show J+n ≤ 5*(J+(n+1)) by omega))
  have h₁ := (mul_le_mul_of_nonneg_right ha (width_nn J m n)).trans (width_bound J m n)
  have h₂ := (mul_le_mul_of_nonneg_right hb (width_nn J m (n+1))).trans (width_bound J m (n+1))
  unfold fee
  push_cast
  linarith only [hh,h₁,h₂]

theorem geom_half (m : ℕ) : (∑ n ∈ range m, (1 / 2:ℝ)^n) ≤ 2 := by
  have e := geom_sum_mul (1/2:ℝ) m
  linarith only [e, pow_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) m]

theorem budget_bound (J m : ℕ) :
    (2:ℝ)^J * budget J m ≤ 56 * (2:ℝ)^height J m := by
  unfold budget
  rw [mul_sum]
  calc
    _ ≤ ∑ n ∈ range m, (28 * (2:ℝ)^height J m) * (1/2:ℝ)^n := by
      refine sum_le_sum fun n _ => ?_
      rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_right_comm,
        ← pow_add]
      exact fee_bound J m n
    _ = 28 * (2:ℝ)^height J m * ∑ n ∈ range m, (1/2:ℝ)^n := by rw [mul_sum]
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left (geom_half m)
        (by positivity : 0 ≤ 28 * (2:ℝ)^height J m)]

theorem budget_small (R J m : ℕ) (h : 56*R ≤ J) :
    (R:ℝ) * budget J m ≤ 2^height J m := by
  have hh : (56:ℝ)*R ≤ 2^J := by exact_mod_cast h.trans (Nat.lt_two_pow_self : J < 2^J).le
  linarith only [(mul_le_mul_of_nonneg_right hh (budget_nn _ _)).trans (budget_bound J m)]

theorem width_le_fee (J m n : ℕ) : width J m n ≤ fee J m n := by
  unfold fee
  have h₀ := width_nn J m n
  have h₁ := width_nn J m (n+1)
  linarith only [h₀,h₁, mul_nonneg (sq_nonneg (((2 * unitSize J n : ℕ) : ℝ))) h₀]

variable {J m d : ℕ} {L : Fin m → Type} {D : Device J m d L}

theorem marked_budget (D : Device J m d L) (c : Ctx L) :
    ((marked D c).card : ℝ) ≤ budget J m := by
  unfold budget marked
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ ≤ ((∑ i : Fin m, (D.slice i (c i)).card : ℕ) : ℝ) := by
      exact_mod_cast (card_biUnion_le (s := univ) (t := fun i => D.slice i (c i)))
    _ = ∑ i : Fin m, ((D.slice i (c i)).card : ℝ) := Nat.cast_sum _ _
    _ ≤ _ := sum_le_sum fun i _ => (D.slice_card _ _).trans (width_le_fee _ _ _)

theorem clash_budget {t u : Kind d} {A B : Finset (Label J L)}
    {f g : Equiv.Perm (Bits (height J m))} (hne : t ≠ u) (h : Cross D t A u B 0)
    (hp : ∀ a ∈ A, ∀ b ∈ B, Apart D t a u b f g) :
    (((A.biUnion (foot D t)).image f ∩ (B.biUnion (foot D u)).image g).card : ℝ) ≤ budget J m := by
  have ht (t : Kind d) (A : Finset (Label J L)) : A.biUnion (foot D t) = tails D t A 0 := by
    ext x
    simp [foot, mem_tails]
  rw [ht,ht]
  have hc := h.clash_cost hne hp (Nat.zero_le m)
  have hr : Ico 0 m = range m := by ext k; simp
  rw [hr] at hc
  exact hc

end E611
end

end

section

open Finset
open scoped Classical
noncomputable section

namespace E611

private theorem charge {I V : Type} [DecidableEq V] (X : I → Finset V)
    {b : ℝ} (hb : 0 ≤ b) (hm : ∀ i j, i ≠ j → ((X i ∩ X j).card : ℝ) ≤ b)
    (S : Finset I) :
    (∑ i ∈ S, ((X i).card : ℝ)) ≤ ((S.biUnion X).card : ℝ) + (S.card : ℝ)^2 * b := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hn ih =>
    have ha : X i ∩ S.biUnion X ⊆ S.biUnion (fun j => X i ∩ X j) := by
      intro x h
      obtain ⟨h₁,h₂⟩ := mem_inter.mp h
      obtain ⟨j,hj,hx⟩ := mem_biUnion.mp h₂
      exact mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨h₁,hx⟩⟩
    have hd : ((X i ∩ S.biUnion X).card : ℝ) ≤ (S.card : ℝ) * b := by
      calc
        _ ≤ ((∑ j ∈ S, (X i ∩ X j).card : ℕ) : ℝ) := by
          exact_mod_cast (card_le_card ha).trans card_biUnion_le
        _ = ∑ j ∈ S, ((X i ∩ X j).card : ℝ) := Nat.cast_sum _ _
        _ ≤ ∑ _ ∈ S, b := sum_le_sum fun j hj => hm i j (by rintro rfl; contradiction)
        _ = _ := by rw [sum_const,nsmul_eq_mul]
    have hu : ((X i ∪ S.biUnion X).card : ℝ) + (X i ∩ S.biUnion X).card =
        ((X i).card : ℝ) + (S.biUnion X).card := by exact_mod_cast card_union_add_card_inter _ _
    rw [biUnion_insert, card_insert_of_notMem hn, sum_insert hn, Nat.cast_add, Nat.cast_one]
    linarith only [ih,hu,hd,hb,mul_nonneg (Nat.cast_nonneg S.card) hb]

namespace Catalog

variable {J m d M : ℕ} {L : Fin m → Type} [∀ i, Fintype (L i)]
  {D : Device J m d L} {p : Fin d → Equiv.Perm (Bits (height J m))}
  {P : Catalog D M} {t u : Kind d} {X : Finset (Token (height J m) d M)}

def band (P : Catalog D M) (X : Finset (Token (height J m) d M)) (t : Kind d) :=
  (univ.filter fun w : Ticket (height J m) M => (t,w) ∈ X).biUnion fun w => P.paint (t,w)

def cloud (P : Catalog D M) (X : Finset (Token (height J m) d M)) (t : Kind d) :=
  (univ.filter fun i : Fin M => (t, Sum.inr i) ∈ X).image (P.draw t)

theorem mem_band {x : Bits (height J m)} : x ∈ P.band X t ↔ ∃ w, (t,w) ∈ X ∧ x ∈ P.paint (t,w) := by
  simp [band]

theorem mem_cloud {a : Label J L} :
    a ∈ P.cloud X t ↔ ∃ i : Fin M, (t,Sum.inr i) ∈ X ∧ P.draw t i = a := by
  simp [cloud]

theorem paint_show {z : Token (height J m) d M} {x : Bits (height J m)}
    (h : x ∈ P.paint z) [∀ i, Nonempty (L i)] :
    ∃ c y, P.showAt c z y ∧ x ∈ y := by
  obtain ⟨t, l|i⟩ := z
  · exact ⟨Classical.arbitrary (Ctx L), {l}, rfl, h⟩
  · obtain ⟨s,_,hs⟩ := mem_biUnion.mp h
    exact ⟨(point D t (P.draw t i) s).2, _, ⟨s,Key.refl _ _,rfl⟩,hs⟩

theorem paint_cross (hf : Friendly (P.ok p) X) (htu : t ≠ u) :
    Cross D t (P.cloud X t) u (P.cloud X u) 0 := by
  intro a ha b hb
  obtain ⟨i,hi,rfl⟩ := mem_cloud.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_cloud.mp hb
  obtain ⟨⟨c,x,y,hs,hr⟩,_⟩ := (hf _ hi _ hj).resolve_left htu
  obtain ⟨s,hs,_⟩ := hs
  obtain ⟨r,hr,_⟩ := hr
  exact ⟨s,r,c,Nat.zero_le _,Nat.zero_le _,hs,hr⟩

theorem paint_apart (hf : Friendly (P.ok p) X) (htu : t ≠ u) (hcol : t.2.2 = u.2.2) :
    ∀ a ∈ P.cloud X t, ∀ b ∈ P.cloud X u, Apart D t a u b (p t.2.1) (p u.2.1) := by
  intro a ha b hb s r c hs hr
  obtain ⟨i,hi,rfl⟩ := mem_cloud.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_cloud.mp hb
  have he := ((hf _ hi _ hj).resolve_left htu).2 c
    (tree D t (P.draw t i) s) (tree D u (P.draw u j) r) ⟨s,hs,rfl⟩ ⟨r,hr,rfl⟩
  exact (he.resolve_left (fun h => bond_color h hcol)).2

theorem paint_in_cloud [∀ i, Nonempty (L i)] (hf : Friendly (P.ok p) X) (htu : t ≠ u)
    (hcol : t.2.2 = u.2.2) {x : Bits (height J m)}
    (ha : x ∈ (P.band X t).image (p t.2.1)) (hb : x ∈ (P.band X u).image (p u.2.1)) :
    x ∈ ((P.cloud X t).biUnion (foot D t)).image (p t.2.1) := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
  obtain ⟨w,hw,ha⟩ := mem_band.mp hy
  cases w with
  | inr i =>
    exact mem_image_of_mem _ (mem_biUnion.mpr ⟨P.draw t i,mem_cloud.mpr ⟨i,hw,rfl⟩,ha⟩)
  | inl l =>
    obtain ⟨z,hz,e⟩ := mem_image.mp hb
    obtain ⟨v,hv,hb⟩ := mem_band.mp hz
    obtain ⟨c,Z,hZ,hz⟩ := paint_show hb
    have hh := ((hf _ hw _ hv).resolve_left htu).2 c {l} Z rfl hZ
    have hd := (hh.resolve_left (fun h => bond_color h hcol)).2
    exact False.elim (disjoint_iff_ne.mp hd _ (mem_image_of_mem _ ha)
      _ (mem_image_of_mem _ hz) e.symm)

theorem band_charge [∀ i, Nonempty (L i)] (hf : Friendly (P.ok p) X) (htu : t ≠ u)
    (hcol : t.2.2 = u.2.2) :
    (((P.band X t).image (p t.2.1) ∩ (P.band X u).image (p u.2.1)).card : ℝ) ≤ budget J m := by
  have ha := clash_budget htu (paint_cross hf htu) (paint_apart hf htu hcol)
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) ha
  intro x hx
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
  exact mem_inter.mpr ⟨paint_in_cloud hf htu hcol h₁ h₂,paint_in_cloud hf htu.symm hcol.symm h₂ h₁⟩

def face (P : Catalog D M) (X : Finset (Token (height J m) d M)) (b : Bool) (e : Dir d) :=
  rows (H := height J m) (e.1,P.band X (shade e b))

theorem color_charge [∀ i, Nonempty (L i)] (hf : Friendly (P.ok p) X) (b : Bool) :
    (((univ.biUnion (P.face X b)).card : ℝ)) ≤ (2:ℝ)^height J m +
      (Fintype.card (Dir d) : ℝ)^2 * budget J m := by
  let Y := fun e : Dir d => (P.band X (shade e b)).image (p e.2)
  have hy : ∀ e f, e ≠ f → ((Y e ∩ Y f).card : ℝ) ≤ budget J m := by
    intro e f h
    exact band_charge (t := shade e b) (u := shade f b) hf (fun a => h (shade_inj a).1) rfl
  have hh := charge Y (budget_nn J m) hy univ
  rw [card_univ] at hh
  have hcap : ((univ.biUnion Y).card : ℝ) ≤ 2^height J m := by
    have hc := card_le_univ (univ.biUnion Y)
    rw [card_bits] at hc
    exact_mod_cast hc
  refine le_trans ?_ (hh.trans (add_le_add_left hcap _))
  have he (e : Dir d) : (P.face X b e).card = (Y e).card := by
    unfold face Y
    rw [rows_card,card_image_of_injective _ (p e.2).injective]
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr (card_biUnion_le.trans (sum_le_sum fun i _ => (he i).le))

theorem coverage [∀ i, Nonempty (L i)] (hf : Friendly (P.ok p) X)
    (hb : (Fintype.card (Dir d) : ℝ)^2 * budget J m ≤ 2^height J m) :
    (X.biUnion P.host).card ≤ 16 * 2^height J m := by
  have hs : X.biUnion P.host ⊆ univ.biUnion (P.face X false) ∪ univ.biUnion (P.face X true) := by
    intro r hr
    obtain ⟨⟨⟨q,e,b⟩,w⟩,hw,hy⟩ := mem_biUnion.mp hr
    obtain ⟨h₁,h₂⟩ := mem_rows.mp hy
    have hv : r ∈ univ.biUnion (P.face X b) :=
      mem_biUnion.mpr ⟨(q,e),mem_univ _,mem_rows.mpr ⟨h₁,mem_band.mpr ⟨w,hw,h₂⟩⟩⟩
    cases b
    · exact mem_union_left _ hv
    · exact mem_union_right _ hv
  have hd := (Nat.cast_le (α := ℝ)).mpr ((card_le_card hs).trans (card_union_le _ _))
  rw [Nat.cast_add] at hd
  have hu : ((X.biUnion P.host).card : ℝ) ≤ 16 * 2^height J m := by
    linarith only [hd,color_charge hf false,color_charge hf true,hb,
      pow_nonneg (by norm_num : (0:ℝ) ≤ 2) (height J m)]
  exact_mod_cast hu

end Catalog
end E611
end

end
