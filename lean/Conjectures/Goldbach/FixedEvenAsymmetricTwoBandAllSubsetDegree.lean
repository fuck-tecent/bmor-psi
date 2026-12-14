import Mathlib
open Finset
namespace Conjectures.Goldbach.BandsAux
lemma totalLe {U : Finset ℕ} {t : ℕ → ℝ} {c : ℝ} (h : ∀ x ∈ U, t x ≤ c) :
    ∑ x ∈ U, t x ≤ (U.card : ℝ) * c := by
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul U t c h

lemma totalGe {U : Finset ℕ} {t : ℕ → ℝ} {c : ℝ} (h : ∀ x ∈ U, c ≤ t x) :
    (U.card : ℝ) * c ≤ ∑ x ∈ U, t x := by
  simpa only [nsmul_eq_mul] using card_nsmul_le_sum U t c h

lemma avg {U : Finset ℕ} {t : ℕ → ℝ}
    (h : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → 255.30 ≤ t x + t y)
    (hc : U.card ≠ 1) : (U.card : ℝ) * 127.65 ≤ ∑ x ∈ U, t x := by
  rcases U.eq_empty_or_nonempty with h0|h0
  · simp [h0]
  obtain ⟨x,hx,hmin⟩ := exists_min_image U t h0
  by_cases h1 : 127.65 ≤ t x
  · exact totalGe fun y hy => h1.trans (hmin y hy)
  have h2 : 2 ≤ (U.card : ℝ) := by
    have := card_pos.mpr h0
    exact_mod_cast (show 2 ≤ U.card by omega)
  have h3 := totalGe (U := U.erase x) (t := t) (c := 255.30 - t x)
    (fun y hy => by
      obtain ⟨hne,hy⟩ := mem_erase.mp hy
      linarith [h y hy x hx hne])
  rw [card_erase_of_mem hx, Nat.cast_sub (by have := card_pos.mpr h0; omega), Nat.cast_one] at h3
  nlinarith [sum_erase_add U t hx]
end Conjectures.Goldbach.BandsAux
open Conjectures.Goldbach.BandsAux
set_option maxHeartbeats 2400000 in
theorem Conjectures.Goldbach.FixedEvenAsymmetricTwoBandAllSubsetDegree : (by
  classical
  exact ∀ (S M : Finset ℕ) (t : ℕ → ℝ) (α : ℝ),
    Disjoint S M → 148.68 ≤ α → α ≤ 156 →
    let A := α + 0.01
    let g := 500 - α/2 - 0.01
    let small := fun x : ℝ => 67.60 ≤ x ∧ x ≤ A
    let mid := fun x : ℝ => 255.30 ≤ x ∧ x ≤ 333.31
    (∀ p ∈ S, small (t p)) → (∀ p ∈ M, mid (t p)) →
    let I := S ∪ M
    let cost := fun D : Finset ℕ => ∑ p ∈ D, t p
    let T := cost I
    1000 ≤ T → T ≤ 1000.1 →
    (∀ D ∈ I.powerset, D.Nonempty →
      small (cost D) ∨ mid (cost D) ∨ g ≤ cost D) →
    let q := fun D : Finset ℕ => (D ∩ S).card + 2*(D ∩ M).card
    (∀ p ∈ S, A-67.60 < t p) ∧
    (S.card,M.card) ∈ ({(1,3), (3,2), (5,1), (7,0)} : Finset (ℕ × ℕ)) ∧
    (∀ D ∈ I.powerset,
      (g ≤ cost D ↔ 3 ≤ q D) ∧
      (2 * cost D < T ↔ q D ≤ 3) ∧
      (cost D ≤ T-g ↔ q D ≤ 4))) := by
  intro S M t α hdis hα hα' A g small mid hs hm I cost T hT hT' hband q
  have sLo (x) (hx : x ∈ S) : 67.60 ≤ t x := (hs x hx).1
  have sHi (x) (hx : x ∈ S) : t x ≤ A := (hs x hx).2
  have mLo (x) (hx : x ∈ M) : 255.30 ≤ t x := (hm x hx).1
  have mHi (x) (hx : x ∈ M) : t x ≤ 333.31 := (hm x hx).2
  have hg : 421.99 ≤ g := by unfold g; linarith
  have ha : A ≤ 156.01 := by unfold A; linarith
  have ha' : 148.69 ≤ A := by unfold A; linarith
  have sm : S ⊆ I := subset_union_left
  have mm : M ⊆ I := subset_union_right
  have pair (x) (hx : x ∈ I) (y) (hy : y ∈ I) (hne : x ≠ y) :
      t x + t y ≤ A ∨ (255.30 ≤ t x + t y ∧ t x + t y ≤ 333.31) ∨ g ≤ t x + t y := by
    have h := hband {x,y} (mem_powerset.mpr (by simp [Finset.insert_subset_iff,hx,hy])) (by simp)
    unfold cost at h
    rw [sum_pair hne] at h
    exact h.imp_left And.right
  have ht : T = ∑ x ∈ S, t x + ∑ x ∈ M, t x := sum_union hdis
  have low : ∀ p ∈ S, A-67.60 < t p := by
    intro p hp
    by_contra! h
    have hsmall (x) (hx : x ∈ S) : t x ≤ 88.41 := by
      by_cases e : x = p
      · subst x; linarith
      rcases pair x (sm hx) p (sm hp) e with h1|h1|h1 <;>
        linarith [sLo p hp, sHi x hx]
    have hmid (x) (hx : x ∈ M) : t x ≤ 265.71 := by
      have e : p ≠ x := fun he => disjoint_left.mp hdis hp (he.symm ▸ hx)
      rcases pair p (sm hp) x (mm hx) e with h1|h1|h1 <;>
        linarith [sLo p hp, mHi x hx]
    have hc : S.card ≤ 2 := by
      by_contra! hc
      have he : 1 < (S.erase p).card := by rw [card_erase_of_mem hp]; omega
      obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp he
      obtain ⟨hxp,hx⟩ := mem_erase.mp hx
      obtain ⟨hyp,hy⟩ := mem_erase.mp hy
      have hpx : t p + t x ≤ A := by
        rcases pair p (sm hp) x (sm hx) hxp.symm with h1|h1|h1 <;> linarith [hsmall x hx]
      have h3 := hband {p,x,y} (mem_powerset.mpr (by simp [Finset.insert_subset_iff,sm hp, sm hx, sm hy])) (by simp)
      unfold cost small mid at h3
      rw [sum_insert (by simp [Ne.symm hxp, Ne.symm hyp]), sum_pair hxy] at h3
      rcases h3 with h3|h3|h3 <;> linarith [sLo p hp, sLo x hx, sLo y hy, hsmall y hy]
    have hc' : (S.card : ℝ) ≤ 2 := by exact_mod_cast hc
    by_cases hm4 : (M.card : ℝ) ≤ 3
    · linarith [totalLe hsmall, totalLe hmid]
    have hm4' : 4 ≤ (M.card : ℝ) := by
      have : ¬ M.card ≤ 3 := by exact_mod_cast hm4
      exact_mod_cast (show 4 ≤ M.card by omega)
    have hz : 0 ≤ (S.card : ℝ) := by positivity
    linarith [totalGe sLo, totalGe mLo]
  have good (x) (hx : x ∈ S) (y) (hy : y ∈ S) (hne : x ≠ y) : 255.30 ≤ t x + t y := by
    rcases pair x (sm hx) y (sm hy) hne with h|h|h <;> linarith [low x hx, sLo y hy]
  have bounds (D : Finset ℕ) (hD : D ⊆ I) :
      cost D ≤ (q D : ℝ) * 166.655 ∧
      (3 ≤ q D → 333.31 < cost D) ∧
      (4 ≤ q D → 510.60 ≤ cost D) ∧
      (8 ≤ q D → 1021.20 ≤ cost D) := by
    have hd : Disjoint (D ∩ S) (D ∩ M) :=
      hdis.mono inter_subset_right inter_subset_right
    have hsum : cost D = ∑ x ∈ D ∩ S, t x + ∑ x ∈ D ∩ M, t x := by
      rw [← sum_union hd, ← inter_union_distrib_left, inter_eq_left.mpr hD]
    have he : (q D : ℝ) = ((D ∩ S).card : ℝ) + 2*((D ∩ M).card : ℝ) := by
      unfold q; push_cast; rfl
    have h1 := totalGe (U := D ∩ M) (t := t) (c := 255.30)
      (fun x hx => mLo x (mem_inter.mp hx).2)
    constructor
    · have h2 := totalLe (U := D ∩ S) (t := t) (c := 156.01)
        (fun x hx => (sHi x (mem_inter.mp hx).2).trans ha)
      have h3 := totalLe (U := D ∩ M) (t := t) (c := 333.31)
        (fun x hx => mHi x (mem_inter.mp hx).2)
      linarith only [hsum,he,h2,h3,Nat.cast_nonneg (α := ℝ) (D ∩ S).card]
    by_cases hc : (D ∩ S).card = 1
    · have h2 := totalGe (U := D ∩ S) (t := t) (c := 81.09)
        (fun x hx => by linarith only [ha',low x (mem_inter.mp hx).2])
      rw [hc, Nat.cast_one] at h2 he
      have hq : q D = 1 + 2*(D ∩ M).card := by unfold q; rw [hc]
      refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
      · have hh : (3 : ℝ) ≤ q D := by exact_mod_cast h
        linarith only [hh,hsum,he,h1,h2]
      · have hh : (5 : ℝ) ≤ q D := by exact_mod_cast (show 5 ≤ q D by omega)
        linarith only [hh,hsum,he,h1,h2]
      · have hh : (9 : ℝ) ≤ q D := by exact_mod_cast (show 9 ≤ q D by omega)
        linarith only [hh,hsum,he,h1,h2]
    have h2 := avg (t := t) (fun x hx y hy =>
      good x (mem_inter.mp hx).2 y (mem_inter.mp hy).2) hc
    refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
    all_goals
      have hh := Nat.cast_le (α := ℝ) |>.mpr h
      push_cast at hh
      linarith only [hh,hsum,he,h1,h2]
  have total : q I = 7 := by
    obtain ⟨hu,_,_,hl⟩ := bounds I (by rfl)
    change T ≤ _ at hu
    change 8 ≤ q I → 1021.20 ≤ T at hl
    by_contra h
    rcases (show q I ≤ 6 ∨ 8 ≤ q I by omega) with h6|h8
    · have : (q I : ℝ) ≤ 6 := by exact_mod_cast h6
      linarith only [hu,hT,this]
    · linarith only [hl h8,hT']
  have equiv (D : Finset ℕ) (hD : D ⊆ I) : g ≤ cost D ↔ 3 ≤ q D := by
    obtain ⟨hu,hl,_⟩ := bounds D hD
    constructor
    · intro h
      by_contra! h2
      have hh : (q D : ℝ) ≤ 2 := by exact_mod_cast (show q D ≤ 2 by omega)
      linarith only [hg,h,hh,hu]
    intro h
    have hn : D.Nonempty := by
      by_contra! e
      simp [e,q] at h
    rcases hband D (mem_powerset.mpr hD) hn with h0|h0|h0
    · linarith only [h0.2,ha,hl h]
    · linarith only [h0.2,hl h]
    · exact h0
  refine ⟨low,?_,?_⟩
  · unfold q at total
    rw [inter_eq_right.mpr sm, inter_eq_right.mpr mm] at total
    simp only [mem_insert,mem_singleton,Prod.mk.injEq]
    omega
  intro D hmD
  have hD := mem_powerset.mp hmD
  refine ⟨equiv D hD,?_,?_⟩
  · obtain ⟨hu,_,hl,_⟩ := bounds D hD
    constructor
    · intro h
      by_contra! h4
      linarith only [hl h4,h,hT']
    · intro h
      have hh : (q D : ℝ) ≤ 3 := by exact_mod_cast h
      linarith only [hu,hh,hT]
  · have hsum : cost (I \ D) + cost D = T := sum_sdiff hD
    have hcard (U : Finset ℕ) : ((I \ D) ∩ U).card + (D ∩ U).card = (I ∩ U).card := by
      have e : (I \ D) ∩ U = (I ∩ U) \ (D ∩ U) := by ext; simp; tauto
      rw [e,card_sdiff_of_subset (inter_subset_inter_right hD)]
      exact Nat.sub_add_cancel (card_le_card (inter_subset_inter_right hD))
    have hdeg : q (I \ D) + q D = 7 := by
      rw [← total]
      unfold q
      have := hcard S
      have := hcard M
      omega
    rw [show cost D ≤ T-g ↔ g ≤ cost (I \ D) by constructor <;> intro h <;> linarith only [h,hsum],
      equiv _ sdiff_subset]
    omega
