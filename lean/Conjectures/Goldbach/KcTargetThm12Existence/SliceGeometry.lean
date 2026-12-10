import Conjectures.Goldbach.KcTargetThm12Existence.SliceCounts

namespace KcChangedInterval

open Finset
open scoped BigOperators

private theorem card_int_le_width_add_one (S : Finset ℤ) (a b : ℝ) (hab : a ≤ b)
    (h : ∀ x ∈ S, a ≤ (x : ℝ) ∧ (x : ℝ) ≤ b) :
    (S.card : ℝ) ≤ 1 + (b - a) := by
  by_cases hs : S.Nonempty
  · let m := S.min' hs
    let M := S.max' hs
    have hmM : m ≤ M := S.min'_le_max' hs
    have hsub : S ⊆ Icc m M := fun x hx =>
      mem_Icc.mpr ⟨S.min'_le x hx, S.le_max' x hx⟩
    have hcard : ((Icc m M).card : ℝ) = (M : ℝ) + 1 - (m : ℝ) := by
      exact_mod_cast Int.card_Icc_of_le m M (by omega : m ≤ M + 1)
    have h₁ := (h m (S.min'_mem hs)).1
    have h₂ := (h M (S.max'_mem hs)).2
    have h3 : (S.card : ℝ) ≤ ((Icc m M).card : ℝ) := by exact_mod_cast card_le_card hsub
    linarith only [hcard, h₁, h₂, h3]
  · rw [not_nonempty_iff_eq_empty.mp hs, card_empty, Nat.cast_zero]
    linarith only [hab]

private theorem card_positive_int_le (S : Finset ℤ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ x ∈ S, 1 ≤ (x : ℝ) ∧ (x : ℝ) ≤ B) : (S.card : ℝ) ≤ B := by
  by_cases hB' : 1 ≤ B
  · have hcard := card_int_le_width_add_one S 1 B hB' h
    linarith only [hcard]
  · have hempty := eq_empty_iff_forall_notMem.mpr fun x hx => hB' ((h x hx).1.trans (h x hx).2)
    simpa [hempty] using hB

/-- At most two exceptional slices are possible for each first-coordinate key. -/
theorem card_exceptional_pairs_le (S : Finset (ℤ × ℤ)) (ξ₀ : ℤ) (p r : ℕ)
    (hp : ∀ a ∈ S, ∀ b ∈ S, (a.2 - b.2).natAbs < p)
    (hr : ∀ a ∈ S, ∀ b ∈ S, (a.2 - b.2).natAbs < r) :
    (S.filter (fun a => (p : ℤ) ∣ a.2 - ξ₀ ∨ (r : ℤ) ∣ a.2)).card ≤
      2 * (S.image Prod.fst).card := by
  let bad := S.filter (fun a => (p : ℤ) ∣ a.2 - ξ₀ ∨ (r : ℤ) ∣ a.2)
  apply card_le_mul_card_image_of_maps_to (f := Prod.fst) (s := bad)
  · exact fun a ha => mem_image_of_mem Prod.fst (mem_filter.mp ha).1
  · intro key _
    let X := (S.filter fun a => a.1 = key).image Prod.snd
    have hshort (m : ℕ) (hm : ∀ a ∈ S, ∀ b ∈ S, (a.2 - b.2).natAbs < m) :
        ∀ a ∈ X, ∀ b ∈ X, (a - b).natAbs < m := by
      intro a ha b hb
      obtain ⟨a', ha', rfl⟩ := mem_image.mp ha
      obtain ⟨b', hb', rfl⟩ := mem_image.mp hb
      exact hm a' (mem_filter.mp ha').1 b' (mem_filter.mp hb').1
    refine le_trans (card_le_card_of_injOn Prod.snd ?_ ?_)
      (card_exceptional_residues X ξ₀ p r (hshort p hp) (hshort r hr))
    · intro a ha
      obtain ⟨ha, hkey⟩ := mem_filter.mp ha
      obtain ⟨ha, hbad⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_image_of_mem Prod.snd (mem_filter.mpr ⟨ha, hkey⟩), hbad⟩
    · intro a ha b hb hab
      exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab

/-- Bounds for the number of slice keys, and for their exceptional subset. -/
theorem card_slice_keys {Y : ℝ} (hY : 1 ≤ Y) (S : Finset (ℤ × ℤ))
    (ξ₀ : ℤ) (p r : ℕ)
    (hs : ∀ a ∈ S, 1 ≤ (a.1 : ℝ) ∧ (a.1 : ℝ) ≤ 4 * Y ^ (1 / 4 : ℝ))
    (hξ : ∀ a ∈ S, |(a.2 : ℝ)| ≤ 44 * Y ^ (51 / 100 : ℝ))
    (hp : 88 * Y ^ (51 / 100 : ℝ) < (p : ℝ))
    (hr : 88 * Y ^ (51 / 100 : ℝ) < (r : ℝ)) :
    (S.card : ℝ) ≤ 512 * Y ^ (76 / 100 : ℝ) ∧
      ((S.filter (fun a => (p : ℤ) ∣ a.2 - ξ₀ ∨ (r : ℤ) ∣ a.2)).card : ℝ) ≤
        8 * Y ^ (1 / 4 : ℝ) := by
  have hY' : 0 < Y := zero_lt_one.trans_le hY
  have hsp : ((S.image Prod.fst).card : ℝ) ≤ 4 * Y ^ (1 / 4 : ℝ) := by
    refine card_positive_int_le _ _ (by positivity) ?_
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact hs a ha
  have hξp : ((S.image Prod.snd).card : ℝ) ≤ 89 * Y ^ (51 / 100 : ℝ) := by
    have hcard := card_int_le_width_add_one (S.image Prod.snd)
      (-(44 * Y ^ (51 / 100 : ℝ))) (44 * Y ^ (51 / 100 : ℝ)) (by exact (neg_nonpos.mpr (by positivity)).trans (by positivity))
      (fun x hx => by obtain ⟨a, ha, rfl⟩ := mem_image.mp hx; exact abs_le.mp (hξ a ha))
    have hpow := Real.one_le_rpow hY (by norm_num : (0 : ℝ) ≤ 51 / 100)
    linarith only [hcard, hpow]
  have htotal : S.card ≤ (S.image Prod.fst).card * (S.image Prod.snd).card := by
    rw [← card_product]
    exact card_le_card fun a ha => mem_product.mpr
      ⟨mem_image_of_mem Prod.fst ha, mem_image_of_mem Prod.snd ha⟩
  constructor
  · calc
      (S.card : ℝ) ≤ ((S.image Prod.fst).card : ℝ) * ((S.image Prod.snd).card : ℝ) := by
        exact_mod_cast htotal
      _ ≤ (4 * Y ^ (1 / 4 : ℝ)) * (89 * Y ^ (51 / 100 : ℝ)) :=
        mul_le_mul hsp hξp (Nat.cast_nonneg _) (by positivity)
      _ = 356 * Y ^ (76 / 100 : ℝ) := by
        rw [show (4 * Y ^ (1 / 4 : ℝ)) * (89 * Y ^ (51 / 100 : ℝ)) =
          356 * (Y ^ (1 / 4 : ℝ) * Y ^ (51 / 100 : ℝ)) by ring, ← Real.rpow_add hY']
        congr 1
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · have hshort (m : ℕ) (hm : 88 * Y ^ (51 / 100 : ℝ) < (m : ℝ)) :
        ∀ a ∈ S, ∀ b ∈ S, (a.2 - b.2).natAbs < m := by
      intro a ha b hb
      have hdist : |(a.2 : ℝ) - (b.2 : ℝ)| ≤ 88 * Y ^ (51 / 100 : ℝ) := by
        have ha' := abs_le.mp (hξ a ha)
        have hb' := abs_le.mp (hξ b hb)
        rw [abs_le]
        constructor <;> linarith only [ha'.1, ha'.2, hb'.1, hb'.2]
      have hlt : ((a.2 - b.2).natAbs : ℝ) < (m : ℝ) := by
        simpa only [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub] using hdist.trans_lt hm
      exact_mod_cast hlt
    calc
      _ ≤ 2 * ((S.image Prod.fst).card : ℝ) := by
        exact_mod_cast card_exceptional_pairs_le S ξ₀ p r (hshort p hp) (hshort r hr)
      _ ≤ 2 * (4 * Y ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hsp (by norm_num)
      _ = _ := by ring

/-- The product count underlying (C.34): for each pair `(s,e')` the translated
interval for the last integer coordinate contains at most sixteen points. -/
theorem card_candidate_triples (S : Finset (ℤ × ℤ × ℤ)) (Y e : ℝ)
    (hY : 0 ≤ Y) (he : 0 < e) (shift : ℤ → ℤ → ℝ)
    (hs : ∀ a ∈ S, 1 ≤ (a.1 : ℝ) ∧ (a.1 : ℝ) ≤ 4 * Y / e)
    (hep : ∀ a ∈ S, 1 ≤ (a.2.1 : ℝ) ∧ (a.2.1 : ℝ) ≤ 2 * e)
    (hx : ∀ a ∈ S, (1 / 16 : ℝ) ≤ (a.2.2 : ℝ) + shift a.1 a.2.1 ∧
      (a.2.2 : ℝ) + shift a.1 a.2.1 ≤ 16) :
    (S.card : ℝ) ≤ 128 * Y := by
  let key (a : ℤ × ℤ × ℤ) := (a.1, a.2.1)
  let S₁ := S.image Prod.fst
  let S₂ := S.image (fun a => a.2.1)
  have hS₁ : (S₁.card : ℝ) ≤ 4 * Y / e := by
    refine card_positive_int_le _ _ (by positivity) ?_
    intro s hs'
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hs'
    exact hs a ha
  have hS₂ : (S₂.card : ℝ) ≤ 2 * e := by
    refine card_positive_int_le _ _ (by positivity) ?_
    intro s hs'
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hs'
    exact hep a ha
  have hbound : S.card ≤ 16 * (S₁ ×ˢ S₂).card := by
    refine card_le_mul_card_image_of_maps_to (f := key) (s := S) (t := S₁ ×ˢ S₂) ?_ 16 ?_
    · intro a ha
      exact mem_product.mpr ⟨mem_image_of_mem Prod.fst ha, mem_image_of_mem (fun t => t.2.1) ha⟩
    intro k _
    let F := S.filter fun a => key a = k
    let X := F.image fun a => a.2.2
    have hinj : Set.InjOn (fun a : ℤ × ℤ × ℤ => a.2.2) (F : Set (ℤ × ℤ × ℤ)) := by
      intro a ha b hb hab
      have hk : key a = key b := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
      exact Prod.ext (congrArg (fun t : ℤ × ℤ => t.1) hk)
        (Prod.ext (congrArg (fun t : ℤ × ℤ => t.2) hk) hab)
    have hX := card_int_le_width_add_one X (1 / 16 - shift k.1 k.2) (16 - shift k.1 k.2)
      (by linarith) (fun x hx' => by
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hx'
        obtain ⟨ha, heq⟩ := mem_filter.mp ha
        have h := hx a ha
        have h₁ : a.1 = k.1 := congrArg Prod.fst heq
        have h₂ : a.2.1 = k.2 := congrArg Prod.snd heq
        rw [h₁, h₂] at h
        constructor <;> linarith only [h.1, h.2])
    have hXreal : (X.card : ℝ) < 17 := by norm_num at hX; linarith only [hX]
    have hXlt : X.card < 17 := by exact_mod_cast hXreal
    rw [← card_image_of_injOn hinj]
    exact Nat.le_of_lt_succ hXlt
  rw [card_product] at hbound
  calc
    (S.card : ℝ) ≤ 16 * ((S₁.card : ℝ) * (S₂.card : ℝ)) := by exact_mod_cast hbound
    _ ≤ 16 * ((4 * Y / e) * (2 * e)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul hS₁ hS₂ (Nat.cast_nonneg _) (by positivity))
        (by norm_num)
    _ = _ := by field_simp; ring

/-- An injection into the candidate triples transports their bound to the
sum of the interval sizes in (C.34). -/
theorem sum_interval_card_le_of_injection {K : Type*} (keys : Finset K)
    (I : K → Finset ℤ) (candidates : Finset (ℤ × ℤ × ℤ)) (Y : ℝ)
    (f : (Σ _k : K, ℤ) → ℤ × ℤ × ℤ)
    (hmap : Set.MapsTo f (↑(keys.sigma I) : Set (Σ _k : K, ℤ)) candidates)
    (hinj : Set.InjOn f (↑(keys.sigma I) : Set (Σ _k : K, ℤ)))
    (hC : (candidates.card : ℝ) ≤ 128 * Y) :
    (∑ k ∈ keys, ((I k).card : ℝ)) ≤ 128 * Y := by
  have hc : (keys.sigma I).card ≤ candidates.card := card_le_card_of_injOn f hmap hinj
  rw [card_sigma] at hc
  exact (by exact_mod_cast hc : (∑ k ∈ keys, ((I k).card : ℝ)) ≤ (candidates.card : ℝ)).trans hC


end KcChangedInterval
