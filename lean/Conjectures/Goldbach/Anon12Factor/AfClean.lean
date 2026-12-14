import Conjectures.Goldbach.Anon12Factor.AfBase

namespace Conjectures.Goldbach.Anon12Factor_aux

open Finset Filter Topology Ogp12ErdosTotal_aux Ogp12SieveShift_aux
open scoped Classical
noncomputable section

def afLow (δ : ℝ) (X : ℕ) : Finset ℕ :=
  range (⌊(X:ℝ)^(1-δ:ℝ)⌋₊+1) ∪
    (((range (⌊(X:ℝ)^(0.4:ℝ)⌋₊+1)) ×ˢ (range (⌊Real.sqrt X⌋₊+1))).image
      fun z : ℕ × ℕ => z.1^2 + z.2^2)

def afClean (δ : ℝ) (X : ℕ) := afS X \ afLow δ X

lemma afLow_card {δ : ℝ} (hδ : δ < 1/10) {X : ℕ} (hx : 1 ≤ X) :
    ((afLow δ X).card:ℝ) ≤ 6 * (X:ℝ)^(1-δ:ℝ) := by
  have hx1 : (1:ℝ) ≤ X := Nat.one_le_cast.mpr hx
  have hx0 : (0:ℝ) < X := by linarith
  have h (b : ℝ) (hb : 0 ≤ b) :
      (↑(⌊(X:ℝ)^b⌋₊+1) : ℝ) ≤ 2 * (X:ℝ)^b := by
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ (X:ℝ)^b), Real.one_le_rpow hx1 hb]
  unfold afLow
  refine le_trans (Nat.cast_le.mpr ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))) ?_
  rw [card_product, card_range, card_range, card_range, Nat.cast_add, Nat.cast_mul,Real.sqrt_eq_rpow]
  refine le_trans (add_le_add (h (1-δ) (by linarith)) (mul_le_mul
    (h 0.4 (by norm_num)) (h (1/2) (by norm_num)) (by positivity) (by positivity))) ?_
  have ht := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : (0.4:ℝ) + 1/2 ≤ (1-δ))
  rw [Real.rpow_add hx0] at ht
  linarith only [ht]

lemma afClean_mem {δ : ℝ} {X p : ℕ} (hp : p ∈ afClean δ X) :
    p.Prime ∧ (∃ u v : ℕ, u.Prime ∧ (X:ℝ)^(0.4:ℝ)<u ∧ p=u^2+v^2) ∧
    (X:ℝ)^(1-δ:ℝ)<p ∧ p≤X := by
  obtain ⟨hr,hl⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hb,hpr,⟨u,v,hu,he⟩⟩ := afS_mem.mp hr
  refine ⟨hpr,⟨u,v,hu,?_,he⟩,?_,hb⟩
  · by_contra! hle
    have hv : (v:ℝ) ≤ Real.sqrt X :=
      (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast
        (show v^2 ≤ X by omega))
    exact hl (mem_union.mpr (Or.inr (mem_image.mpr
      ⟨(u,v),mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hle)),
        mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hv))⟩,he.symm⟩)))
  · by_contra! hle
    exact hl (mem_union.mpr (Or.inl (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hle)))))

lemma afBalance (h : SsVolume) (hb : SsBV) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, |((afS X).card:ℝ) - ssBase X| ≤ ε * ssBase X := by
  obtain ⟨K,_,hK⟩ := ssTail_le hb 1 (le_refl 0) (by norm_num)
  filter_upwards [hK,afBudget_le h K he] with X hx hX
  have ht : tau 1 = 1 := by simp [tau]
  simpa [afS,ssTail,ssE,ht,law_one] using hx.trans hX

lemma afClean_size (h : SsVolume) (hb : SsBV) {ε δ : ℝ} (he : 0 < ε)
    (hε : ε < 0.01) (hd : 0 < δ) (hδ : δ < 1/10) :
    ∀ᶠ X : ℕ in atTop, (1-2*ε)*ssBase X ≤ ((afClean δ X).card:ℝ) ∧
      ((afS X).card:ℝ) ≤ 2*ssBase X := by
  filter_upwards [afBalance h hb he,ssBase_pos h,eventually_ge_atTop 1,
    afPowSmall h (b:=1-δ) (by linarith) 6 he] with X hx hp h1 hl
  have hlo := (afLow_card hδ h1).trans hl
  have hcard : ((afS X).card : ℝ) ≤ ((afClean δ X).card : ℝ) + (afLow δ X).card := by
    have hsub : afS X ⊆ afClean δ X ∪ afLow δ X := by
      intro p h
      by_cases hu : p ∈ afLow δ X
      · exact mem_union.mpr (.inr hu)
      · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨h,hu⟩))
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  constructor
  · linarith only [(abs_le.mp hx).1,hlo,hcard]
  · nlinarith only [(abs_le.mp hx).2,hp,hε]

end
end Conjectures.Goldbach.Anon12Factor_aux
