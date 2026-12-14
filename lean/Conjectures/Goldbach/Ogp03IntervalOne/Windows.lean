import Conjectures.Goldbach.Ogp03IntervalOne.Factors
import Conjectures.Goldbach.Anon03Single.AsChar
/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, Anon03Single.AsOuterBounds and Anon03Double.Outer.
Pass to half-open intervals and impose progressions on the unrestricted factor.
-/

open Finset Filter ArithmeticFunction ASingle ChowlaPoolTypeI
open scoped Classical
noncomputable section
namespace Ogp

theorem window (a T h H : ℕ) (ha : 1 ≤ a) (hend : a + T + h ≤ H)
    (P : ℕ → Prop) [DecidablePred P] (G F : ℕ → ℂ) (R : ℝ)
    (hr : ∀ X : ℕ, X ≤ H →
      ‖∑ n ∈ (Ioo 0 X).filter (fun n => P (n-h)),
        G n * F (n-h)‖ ≤ R) :
    ‖∑ n ∈ (Ico a (a+T)).filter P,
        F n * G (n+h)‖ ≤ 2 * R := by
  let S (X : ℕ) := (Ioo 0 X).filter (fun n => P (n-h))
  let W (n : ℕ) := G n * F (n-h)
  have hsub : S (a+h) ⊆ S (a+T+h) := by
    exact filter_subset_filter _ (Ioo_subset_Ioo le_rfl (by omega))
  have heq : (∑ n ∈ (Ico a (a+T)).filter P,
        F n * G (n+h)) =
      ∑ n ∈ S (a+T+h) \ S (a+h), W n := by
    refine sum_nbij' (fun n => n+h) (fun n => n-h) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hn,hp⟩ := mem_filter.mp hn
      obtain ⟨hl,hu⟩ := mem_Ico.mp hn
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega, by omega⟩,
        by simpa using hp⟩, fun h' => by
          have := (mem_Ioo.mp (mem_filter.mp h').1).2
          omega⟩
    · intro n hn
      obtain ⟨hn,hout⟩ := mem_sdiff.mp hn
      obtain ⟨hn,hp⟩ := mem_filter.mp hn
      obtain ⟨hl,hu⟩ := mem_Ioo.mp hn
      have : ¬ n < a+h := fun h' => hout (mem_filter.mpr ⟨mem_Ioo.mpr ⟨hl,h'⟩,hp⟩)
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩,hp⟩
    · intro n _
      exact Nat.add_sub_cancel n h
    · intro n hn
      obtain ⟨hn,hout⟩ := mem_sdiff.mp hn
      obtain ⟨hn,hp⟩ := mem_filter.mp hn
      obtain ⟨hl,_⟩ := mem_Ioo.mp hn
      have : ¬ n < a+h := fun h' => hout (mem_filter.mpr ⟨mem_Ioo.mpr ⟨hl,h'⟩,hp⟩)
      omega
    · intro n hn
      have := (mem_Ico.mp (mem_filter.mp hn).1).1
      unfold W
      rw [Nat.add_sub_cancel, mul_comm]
  rw [heq, sum_sdiff_eq_sub hsub, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hr _ hend) (hr _ (by omega)))

lemma posWindow (a T h H : ℕ) (ha : 1 ≤ a) (hend : a + T ≤ H)
    (P : ℕ → Prop) [DecidablePred P] (G F : ℕ → ℂ) (R : ℝ)
    (hr : ∀ X : ℕ, X ≤ H →
      ‖∑ n ∈ (Ioo 0 X).filter P, G n * F (n+h)‖ ≤ R) :
    ‖∑ n ∈ (Ico a (a+T)).filter P, G n * F (n+h)‖ ≤ 2 * R := by
  let S (X : ℕ) := (Ioo 0 X).filter P
  have hsub : S a ⊆ S (a+T) :=
    filter_subset_filter _ (Ioo_subset_Ioo le_rfl (by omega))
  have heq : (Ico a (a+T)).filter P = S (a+T) \ S a := by
    ext n
    rw [Finset.mem_sdiff]
    simp only [S, mem_filter, mem_Ioo, mem_Ico]
    by_cases hp : P n <;> simp only [hp, and_true, and_false, not_false_eq_true] <;> omega
  rw [heq, sum_sdiff_eq_sub hsub,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hr _ hend) (hr _ (by omega)))

lemma posChar {ε : ℝ} {H q : ℕ} (hq : 1 ≤ q)
    (hc : ∀ j < poolB ε H, ∀ p ∈ poolH ε H j, p.Coprime q)
    (b h : ℕ) (hh : 1 ≤ h) (G f : ℕ → ℂ) (hF : Bdd f) (s : Finset ℕ) (R : ℝ)
    (hf : ∀ F σ : ℕ → ℂ, Good ε H F σ →
      ‖∑ n ∈ s, G n * F (n+h)‖ ≤ R) :
    ‖∑ n ∈ s.filter (fun n => n % q = b % q), G n * f (n+h)‖ ≤ R := by
  let W (v : ℕ) := G (v-h)
  have transSum (u : Finset ℕ) (F : ℕ → ℂ) :
      (∑ n ∈ u, G n * F (n+h)) = ∑ v ∈ u.image (fun n => n+h), F v * W v := by
    rw [sum_image (fun _ _ _ _ e => Nat.add_right_cancel e)]
    refine sum_congr rfl fun n _ => ?_
    rw [show W (n+h) = G n by unfold W; rw [Nat.add_sub_cancel], mul_comm]
  have hset : (s.filter (fun n => n % q = b % q)).image (fun n => n+h) =
      (s.image (fun n => n+h)).filter (fun n => n % q = (b+h) % q) := by
    ext n
    constructor
    · intro hn
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
      obtain ⟨hs,he⟩ := mem_filter.mp hm
      exact mem_filter.mpr ⟨mem_image.mpr ⟨m,hs,rfl⟩, (show m ≡ b [MOD q] from he).add_right h⟩
    · intro hn
      obtain ⟨hi,he⟩ := mem_filter.mp hn
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hi
      exact mem_image.mpr ⟨m,mem_filter.mpr ⟨hm,Nat.ModEq.add_right_cancel' h he⟩,rfl⟩
  rw [transSum _ f,hset]
  refine char_bound hq hc (b+h) f hF.bd hF.mul _ ?_ W R ?_
  · intro n hn
    obtain ⟨m,_,rfl⟩ := mem_image.mp hn
    omega
  · intro F σ hF
    rw [← transSum s F]
    exact hf F σ hF

def Progress (ε B A : ℝ) (H k k' : ℕ) : Prop :=
  ∀ a T q b h : ℕ, 1 ≤ a → a+T+h ≤ H →
    1 ≤ h → h ∣ H → (h:ℝ) ≤ (Real.log H)^B → 1 ≤ q → (q:ℝ) ≤ (Real.log H)^B →
    ∀ (G f : ℕ → ℂ), Uniform (bigZ ε H) h G → Bdd f →
    let S := (Ico a (a+T)).filter (fun n => n % q = b % q)
    (‖∑ n ∈ S.filter (Typical ε H k), f n * G (n+h)‖ ≤ 2 * ((H:ℝ)/(Real.log H)^A)) ∧
    (‖∑ n ∈ S.filter (fun n => Typical ε H k' (n+h)), G n * f (n+h)‖ ≤ 2 * ((H:ℝ)/(Real.log H)^A))

theorem progress {ε B A : ℝ} (he : 0 < ε) (he1 : ε < 1) (hB : 0 < B) (hA : 0 < A) :
    ∃ k k' : ℕ, 1 ≤ k ∧ 1 ≤ k' ∧ ∀ᶠ H : ℕ in atTop, Progress ε B A H k k' := by
  obtain ⟨k,hk,hm⟩ := typical_unrestricted false he he1 hB hA
  obtain ⟨k',hk',hp⟩ := typical_unrestricted true he he1 hB hA
  refine ⟨k,k',hk,hk',?_⟩
  filter_upwards [hm,hp,pool_coprime he hB]
    with H hm hp hc a T q b h ha ht hh hd hb hq hq' G f hG hf S
  have cp := hc q hq hq'
  have comm (P : ℕ → Prop) [DecidablePred P] :
      S.filter P = ((Ico a (a+T)).filter P).filter (fun n => n % q = b % q) := by
    ext n
    simp only [S,mem_filter,and_right_comm]
  constructor
  · rw [comm]
    refine char_bound hq cp b f hf.bd hf.mul _ ?_ (fun n => G (n+h)) _ ?_
    · exact fun n hn => ha.trans (mem_Ico.mp (mem_filter.mp hn).1).1
    · intro F σ hF
      refine window a T h H ha ht (Typical ε H k) G F _ ?_
      exact fun X hx => hm X h hh hd hb hx G hG F σ hF
  · rw [comm]
    refine posChar hq cp b h hh G f hf _ _ ?_
    intro F σ hF
    refine posWindow a T h H ha (by omega) (fun n => Typical ε H k' (n+h)) G F _ ?_
    exact fun X hx => hp X h hh hd hb hx G hG F σ hF

end Ogp
end
