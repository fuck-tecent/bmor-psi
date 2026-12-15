import Conjectures.LogRank.McgDepth.Potential
import Conjectures.LogRank.McgDepth.Pack
namespace MCdepth
open Finset
open scoped Classical
variable {n : ℕ}
noncomputable def fixOn (a : SetN n → ℝ) (Y S : SetN n) :=
  ∑ T, if T \ Y = S then a T else 0

theorem memTerms (a : SetN n → ℝ) (S : SetN n) :
    S ∈ terms a ↔ S ≠ ∅ ∧ a S ≠ 0 := by simp [terms]

theorem val_eq (a : SetN n → ℝ) (X : SetN n) :
    val a X = ∑ T, if T ⊆ X then a T else 0 := by
  rw [← sum_filter,val]
  congr 1
  ext; simp

theorem val_fix (a : SetN n → ℝ) (Y X : SetN n) :
    val (fixOn a Y) X = val a (Y ∪ X) := by
  rw [val, val_eq]
  unfold fixOn
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  have e : T \ Y ⊆ X ↔ T ⊆ Y ∪ X := by
    constructor
    · intro g i hi
      by_cases k : i ∈ Y
      · exact mem_union_left _ k
      · exact mem_union_right _ (g (mem_sdiff.mpr ⟨hi,k⟩))
    · intro g i hi
      exact (mem_union.mp (g (mem_sdiff.mp hi).1)).resolve_left (mem_sdiff.mp hi).2
  simp only [sum_ite_eq,mem_powerset,e]

theorem fix_twice (a : SetN n → ℝ) {Y Z : SetN n} (h : Y ⊆ Z) :
    fixOn (fixOn a Y) Z = fixOn a Z := by
  funext S
  unfold fixOn
  rw [← sum_filter, sum_comm]
  refine sum_congr rfl fun T _ => ?_
  have hh : (T \ Y) \ Z = T \ Z := by
    ext i
    simp only [mem_sdiff]
    exact ⟨fun k => ⟨k.1.1,k.2⟩,fun k => ⟨⟨k.1,fun hy => k.2 (h hy)⟩,k.2⟩⟩
  simp [sum_ite_eq,hh]

theorem source (a : SetN n → ℝ) (Y S : SetN n) (h : S ∈ terms (fixOn a Y)) :
    ∃ T ∈ terms a, S = T \ Y := by
  obtain ⟨hne,hv⟩ := (memTerms _ _).mp h
  obtain ⟨T,_,ht⟩ := exists_ne_zero_of_sum_ne_zero hv
  change (if T \ Y = S then a T else 0) ≠ 0 at ht
  split at ht
  next e =>
    refine ⟨T,(memTerms _ _).mpr ⟨?_,ht⟩,e.symm⟩
    intro h0
    simp [h0, Ne.symm hne] at e
  next => contradiction

noncomputable def live (a : SetN n → ℝ) (Y : SetN n) (P : SetN n → Prop) :=
  (terms (fixOn a Y)).filter fun S => P (Y ∪ S)

theorem live_sub (a : SetN n → ℝ) {Y Z : SetN n} (h : Y ⊆ Z)
    (P : SetN n → Prop) (down : ∀ X X', X ⊆ X' → P X' → P X) :
    (live a Z P).card ≤ (live a Y P).card := by
  suffices live a Z P ⊆ (live a Y P).image (· \ Z) from (card_le_card this).trans card_image_le
  intro S hs
  obtain ⟨hs,hp⟩ := mem_filter.mp hs
  rw [← fix_twice a h] at hs
  obtain ⟨T,ht,rfl⟩ := source _ _ _ hs
  refine mem_image.mpr ⟨T,mem_filter.mpr ⟨ht,down _ _ ?_ hp⟩,rfl⟩
  refine union_subset (h.trans subset_union_left) ?_
  intro x hx
  by_cases hz : x ∈ Z
  · exact mem_union_left _ hz
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,hz⟩)

theorem empty_val (a : SetN n → ℝ) (X : SetN n)
    (he : ∀ S ∈ terms a, ¬ S ⊆ X) : val a X = a ∅ := by
  apply sum_eq_single_of_mem ∅ (by simp)
  intro S hs hn
  by_contra hv
  exact he S ((memTerms _ _).mpr ⟨hn,hv⟩) (mem_powerset.mp hs)

theorem singleton_val (a : SetN n → ℝ) (X T : SetN n) (ht : T ∈ terms a) (h : T ⊆ X)
    (he : ∀ S ∈ terms a, S ⊆ X → S = T) : val a X ≠ a ∅ := by
  obtain ⟨hn,hv⟩ := (memTerms _ _).mp ht
  have e : val a X = ∑ S ∈ ({∅,T} : Finset (SetN n)), a S := by
    apply Eq.symm
    refine sum_subset ?_ ?_
    · intro x hx
      simp at hx
      rcases hx with rfl|rfl <;> simp_all
    · intro S hs hnot
      by_contra hh
      simp at hnot
      exact hnot.2 (he S ((memTerms _ _).mpr ⟨hnot.1,hh⟩) (mem_powerset.mp hs))
  rw [e,sum_insert (by simp [Ne.symm hn]),sum_singleton]
  exact fun h => hv (by linarith)
end MCdepth
namespace MCdepth
open Finset
open scoped Classical
variable {n : ℕ}

theorem pop (a : B n → ℝ) (Y : B n) (L : Finset (B n))
    (ls : L ⊆ terms (fixOn a Y)) (ln : L.Nonempty)
    (b l : ℕ) (hb : 0 < b) (hl : 0 < l) (hs : (terms a).card < 2^l)
    (pack : Packed (val a) b) :
    ∃ D, residual (terms a) Y (1+2*l*(4*b)) D ∧
      L.card < 8*b*(L.filter fun T => D ⊆ T).card := by
  let H := terms (fixOn a Y)
  let G := terms a
  have sh : H.card < 2^l := by
    have sub : H ⊆ G.image (· \ Y) := by
      intro S hS
      obtain ⟨T,ht,e⟩ := source a Y S hS
      exact mem_image.mpr ⟨T,ht,e.symm⟩
    exact lt_of_le_of_lt ((card_le_card sub).trans card_image_le) hs
  let I := (H ×ˢ insert ∅ H).filter fun p => ¬ p.1 ⊆ p.2
  let R (i : ↥I) := i.val.1 \ i.val.2
  have ic : Fintype.card ↥I ≤ 2^(2*l) := by
    rw [Fintype.card_coe,two_mul,pow_add]
    refine (card_filter_le _ _).trans ?_
    rw [card_product]
    exact Nat.mul_le_mul sh.le ((card_insert_le _ _).trans sh)
  have hr (i : ↥I) : residual G Y 1 (R i) := by
    obtain ⟨hp,hne⟩ := mem_filter.mp i.property
    obtain ⟨hs,ht⟩ := mem_product.mp hp
    obtain ⟨S,hS,e⟩ := source a Y _ hs
    refine ⟨sdiff_nonempty.mpr hne,?_⟩
    rcases mem_insert.mp ht with e'|h'
    · exact ⟨S,poolMono G (Nat.zero_le 1) (show S ∈ pool G 0 from hS),by simp [R,e',e]⟩
    · obtain ⟨T,hT,et⟩ := source a Y _ h'
      refine ⟨S \ T,?_,?_⟩
      · rw [pool]
        exact mem_union_right _ (mem_image.mpr ⟨(S,T),mem_product.mpr ⟨hS,hT⟩,rfl⟩)
      · unfold R; rw [e,et]; ext; simp; tauto
  have mins (j : ↥L) : ∃ A ∈ H, A ⊆ j.val ∧ ∀ S ∈ H, S ⊆ A → S = A := by
    obtain ⟨A,hA,hmin⟩ := exists_min_image (H.filter fun S => S ⊆ j.val) card
      ⟨j.val,mem_filter.mpr ⟨ls j.property,Subset.rfl⟩⟩
    obtain ⟨hA,ha⟩ := mem_filter.mp hA
    exact ⟨A,hA,ha,fun S hS h => eq_of_subset_of_card_le h
      (hmin S (mem_filter.mpr ⟨hS,h.trans ha⟩))⟩
  choose A hA ha minimal using mins
  have ja (j : ↥L) := source a Y _ (hA j)
  let : Nonempty ↥L := ln.to_subtype
  by_contra! bad
  have light (D : B n) (hD : residual G Y (1+2*l*(4*b)) D) :
      2*(4*b) * (univ.filter fun j => D ⊆ A j).card ≤ Fintype.card ↥L := by
    rw [Fintype.card_coe,← mul_assoc]
    refine le_trans (Nat.mul_le_mul_left _ ?_) (bad D hD)
    exact card_le_card_of_injOn Subtype.val
      (fun j hj => mem_filter.mpr ⟨j.property,(mem_filter.mp hj).2.trans (ha j)⟩)
      Subtype.val_injective.injOn
  obtain ⟨D,c,w,hD,hw,hwc⟩ := evolve G Y A ja (4*b) (1+2*l*(4*b)) light
    (2*l) 0 (by omega) (by omega) R hr
  simp only [add_zero,tsub_zero] at hw hwc
  have wc := Nat.le_of_mul_le_mul_left hwc (by positivity)
  let Z := univ.filter fun x => 8*l ≤ freq A w x
  have sep (S T : B n) (hS : S ∈ H) (hT : T ∈ insert ∅ H) (sub : S ⊆ Z ∪ T) : S ⊆ T := by
    by_contra hn
    let i : ↥I := ⟨(S,T),mem_filter.mpr ⟨mem_product.mpr ⟨hS,hT⟩,hn⟩⟩
    obtain ⟨x,hx⟩ := (hD i).1.1
    have hx' : x ∈ S \ T := (hD i).2.1 hx
    have hz := (mem_union.mp (sub (mem_sdiff.mp hx').1)).resolve_right (mem_sdiff.mp hx').2
    have low := le_trans (mem_filter.mp hz).2 ((hD i).2.2 x hx)
    have ub := (single_le_sum (f := fun i => 2^(c i)) (fun i _ => Nat.zero_le _) (mem_univ i)).trans
      (wc.trans (Nat.mul_le_mul_left _ ic))
    rw [← pow_add] at ub
    exact (not_le.mpr (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : 2*l+2*l < c i))) ub
  have h0 : val (fixOn a Y) Z = fixOn a Y ∅ := by
    apply empty_val
    intro S hS sub
    have e := sep S ∅ hS (mem_insert_self _ _) (by simpa)
    exact ((memTerms _ _).mp hS).1 (by simpa using e)
  have sens (j : ↥L) : Disjoint (Y ∪ Z) (A j \ Z) ∧
      val a (Y ∪ Z ∪ (A j \ Z)) ≠ val a (Y ∪ Z) := by
    constructor
    · obtain ⟨S,_,e⟩ := ja j
      rw [e,disjoint_left];intro x hx h;rcases mem_union.mp hx with u|u;exact (mem_sdiff.mp (mem_sdiff.mp h).1).2 u;exact (mem_sdiff.mp h).2 u
    · have h1 := singleton_val (fixOn a Y) (Z ∪ A j) (A j) (hA j) subset_union_right
        fun S hS sub => minimal j S hS (sep S (A j) hS (mem_insert_of_mem (hA j)) sub)
      rw [← h0,val_fix,val_fix] at h1
      rw [union_assoc,show Z ∪ (A j \ Z) = Z ∪ A j by ext;simp]
      exact h1
  have hcap := capacity pack (Y ∪ Z) (fun j => A j \ Z) w sens (8*l-1) (by omega) (by
    intro x
    by_cases hx : x ∈ Z
    · simp [hx]
    · have e : ¬ 8*l ≤ freq A w x := fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)
      simpa [hx,freq] using (show freq A w x ≤ 8*l-1 by omega))
  rw [hw,show 2*l*(4*b) = b*(8*l) by ring] at hcap
  exact (not_le.mpr (Nat.mul_lt_mul_of_pos_left (by omega : 8*l-1 < 8*l) hb)) hcap
end MCdepth
