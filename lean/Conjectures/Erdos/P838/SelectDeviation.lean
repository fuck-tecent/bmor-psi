import Conjectures.Erdos.P838.SelectBase

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Erdos838.Random

def selectedError (p : ℝ) (I : Finset ℕ) (w : ℕ → ℝ) (B : Finset ℕ) : ℝ :=
  (∑ r ∈ B, w r) - p * ∑ r ∈ I, w r

theorem trajectory_deviation_le {p η L : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hη : 0 < η)
    (I : Finset ℕ) (T : ℕ) (Z : ℕ → ℕ → ℝ)
    (hmono : ∀ r ∈ I, ∀ k l, k ≤ l → l ≤ T → Z k r ≤ Z l r)
    (hnonneg : ∀ r ∈ I, ∀ k ≤ T, 0 ≤ Z k r)
    (hL : (∑ r ∈ I, Z T r) ≤ L) :
    mass p I (fun B => ∃ k ≤ T, 2 * (p * η) < |selectedError p I (Z k) B|) ≤
      2 * (⌊L / η⌋₊ + 1 : ℝ) * (p * ∑ r ∈ I, (Z T r) ^ 2) / (p * η) ^ 2 := by
  let D := range (T + 1)
  let total := fun k => ∑ r ∈ I, Z k r
  let bin := fun k => ⌊total k / η⌋₊
  let J := D.image bin
  let bucket := fun j => D.filter fun k => bin k = j
  let K := J ×ˢ (univ : Finset Bool)
  let extreme (a : ℕ × Bool) := if h : (bucket a.1).Nonempty then
    (if a.2 then (bucket a.1).max' h else (bucket a.1).min' h) else 0
  have hBucket (j : ℕ) (hj : j ∈ J) : (bucket j).Nonempty := by
    obtain ⟨k, hk, hkj⟩ := mem_image.mp hj
    exact ⟨k, mem_filter.mpr ⟨hk, hkj⟩⟩
  have hExt (a : ℕ × Bool) (ha : a ∈ K) : extreme a ∈ bucket a.1 := by
    obtain ⟨j,b⟩ := a
    have hn := hBucket j (mem_product.mp ha).1
    cases b
    · simpa [extreme, hn] using (bucket j).min'_mem hn
    · simpa [extreme, hn] using (bucket j).max'_mem hn
  have htotalNonneg (k : ℕ) (hk : k ≤ T) : 0 ≤ total k :=
    sum_nonneg (fun r hr => hnonneg r hr k hk)
  have htotalLe (k : ℕ) (hk : k ≤ T) : total k ≤ L :=
    (sum_le_sum (fun r hr => hmono r hr k T hk le_rfl)).trans hL
  have hJ : J.card ≤ ⌊L / η⌋₊ + 1 := by
    have hsub : J ⊆ range (⌊L / η⌋₊ + 1) := by
      intro j hj
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
      have hkT : k ≤ T := Nat.le_of_lt_succ (mem_range.mp hk)
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
        ((div_le_div_iff_of_pos_right hη).mpr (htotalLe k hkT))))
    simpa using card_le_card hsub
  have binDist (k l : ℕ) (hk : k ≤ T) (hb : bin k = bin l) : total l - total k < η := by
    have hLow := Nat.floor_le (div_nonneg (htotalNonneg k hk) hη.le)
    have hHi := Nat.lt_floor_add_one (total l / η)
    change (bin k : ℝ) ≤ total k / η at hLow
    change total l / η < (bin l : ℝ) + 1 at hHi
    rw [← hb] at hHi
    have hLow' := (le_div_iff₀ hη).mp hLow
    have hHi' := (div_lt_iff₀ hη).mp hHi
    linarith
  have hcontain (B : Finset ℕ) (hB : B ∈ I.powerset)
      (hbad : ∃ k ≤ T, 2 * (p * η) < |selectedError p I (Z k) B|) :
      ∃ a ∈ K, p * η ≤ |selectedError p I (Z (extreme a)) B| := by
    obtain ⟨k, hk, hbad⟩ := hbad
    let j := bin k
    have hkD : k ∈ D := mem_range.mpr (Nat.lt_succ_of_le hk)
    have hj : j ∈ J := mem_image_of_mem _ hkD
    have hk' : k ∈ bucket j := mem_filter.mpr ⟨hkD, rfl⟩
    have hne := hBucket j hj
    let a : ℕ × Bool := (j, false)
    let b : ℕ × Bool := (j, true)
    have ha : a ∈ K := mem_product.mpr ⟨hj, mem_univ _⟩
    have hb : b ∈ K := mem_product.mpr ⟨hj, mem_univ _⟩
    have hA := mem_filter.mp (hExt a ha)
    have hB' := mem_filter.mp (hExt b hb)
    have hα : extreme a ≤ k := by
      simpa [extreme, a, hne] using (bucket j).min'_le k hk'
    have hβ : k ≤ extreme b := by
      simpa [extreme, b, hne] using (bucket j).le_max' k hk'
    have hαT : extreme a ≤ T := Nat.le_of_lt_succ (mem_range.mp hA.1)
    have hβT : extreme b ≤ T := Nat.le_of_lt_succ (mem_range.mp hB'.1)
    have hαdiff : total k - total (extreme a) < η := binDist _ _ hαT hA.2
    have hβdiff : total (extreme b) - total k < η := binDist _ _ hk hB'.2.symm
    have hSel (u v : ℕ) (huv : u ≤ v) (hv : v ≤ T) :
        (∑ r ∈ B, Z u r) ≤ ∑ r ∈ B, Z v r :=
      sum_le_sum (fun r hr => hmono r (mem_powerset.mp hB hr) u v huv hv)
    by_contra hn
    have hlow : |selectedError p I (Z (extreme a)) B| < p * η :=
      lt_of_not_ge (fun h => hn ⟨a, ha, h⟩)
    have hhigh : |selectedError p I (Z (extreme b)) B| < p * η :=
      lt_of_not_ge (fun h => hn ⟨b, hb, h⟩)
    have hleft := (abs_lt.mp hlow).1
    have hright := (abs_lt.mp hhigh).2
    have hd₁ := mul_lt_mul_of_pos_left hαdiff hp
    have hd₂ := mul_lt_mul_of_pos_left hβdiff hp
    have hs₁ := hSel _ _ hα hk
    have hs₂ := hSel _ _ hβ hβT
    dsimp [selectedError, total] at hleft hright hd₁ hd₂ hbad
    exact (not_lt_of_ge (abs_le.mpr ⟨by linarith, by linarith⟩)) hbad
  let V := p * (∑ r ∈ I, (Z T r) ^ 2) / (p * η) ^ 2
  have hV : 0 ≤ V := div_nonneg (mul_nonneg hp.le (sum_nonneg (fun r _ => sq_nonneg _))) (sq_nonneg _)
  have hbound (a : ℕ × Bool) (ha : a ∈ K) :
      mass p I (fun B => p * η ≤ |selectedError p I (Z (extreme a)) B|) ≤ V := by
    have haT : extreme a ≤ T := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (hExt a ha)).1)
    refine (selected_sum_deviation hp.le hp' (mul_pos hp hη) I (Z (extreme a))).trans ?_
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_left _ hp.le
    exact sum_le_sum (fun r hr =>
      pow_le_pow_left₀ (hnonneg r hr (extreme a) haT) (hmono r hr (extreme a) T haT le_rfl) 2)
  have hK : (K.card : ℝ) ≤ 2 * (⌊L / η⌋₊ + 1 : ℝ) := by
    have he : K.card ≤ 2 * (⌊L / η⌋₊ + 1) := by
      rw [card_product, card_univ, Fintype.card_bool, mul_comm]
      exact Nat.mul_le_mul_left 2 hJ
    exact_mod_cast he
  calc
    _ ≤ mass p I (fun B => ∃ a ∈ K, p * η ≤ |selectedError p I (Z (extreme a)) B|) :=
      mass_mono hp.le hp' hcontain
    _ ≤ ∑ a ∈ K, mass p I (fun B => p * η ≤ |selectedError p I (Z (extreme a)) B|) :=
      mass_union_le hp.le hp' _ _
    _ ≤ ∑ _a ∈ K, V := sum_le_sum hbound
    _ = (K.card : ℝ) * V := by simp
    _ ≤ (2 * (⌊L / η⌋₊ + 1 : ℝ)) * V := mul_le_mul_of_nonneg_right hK hV
    _ = _ := by dsimp [V]; ring

theorem trajectory_suffix_deviation_le {p η L : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hη : 0 < η)
    (I : Finset ℕ) (T : ℕ) (Z : ℕ → ℕ → ℝ)
    (hmono : ∀ r ∈ I, ∀ k l, k ≤ l → l ≤ T → Z l r ≤ Z k r)
    (hnonneg : ∀ r ∈ I, ∀ k ≤ T, 0 ≤ Z k r)
    (hL : (∑ r ∈ I, Z 0 r) ≤ L) :
    mass p I (fun B => ∃ k ≤ T, 2 * (p * η) < |selectedError p I (Z k) B|) ≤
      2 * (⌊L / η⌋₊ + 1 : ℝ) * (p * ∑ r ∈ I, (Z 0 r) ^ 2) / (p * η) ^ 2 := by
  have hs := trajectory_deviation_le hp hp' hη I T (fun k => Z (T - k))
    (fun r hr k l hkl _ => hmono r hr (T - l) (T - k) (Nat.sub_le_sub_left hkl T) (Nat.sub_le T k))
    (fun r hr k _ => hnonneg r hr (T - k) (Nat.sub_le T k)) (by simpa using hL)
  simp only [Nat.sub_self] at hs
  refine (mass_mono hp.le hp' (fun B _ hB => ?_)).trans hs
  obtain ⟨k, hk, hbad⟩ := hB
  refine ⟨T - k, Nat.sub_le T k, ?_⟩
  have he : T - (T - k) = k := by omega
  simpa only [he] using hbad

theorem selected_budget_tail_of_bounded {p t cap total : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 0 < t) (hcap : 0 ≤ cap)
    (I : Finset ℕ) (w : ℕ → ℝ) (hw₀ : ∀ r ∈ I, 0 ≤ w r) (hw₁ : ∀ r ∈ I, w r ≤ cap)
    (hTotal : (∑ r ∈ I, w r) ≤ total) :
    mass p I (fun B => p * total + t ≤ ∑ r ∈ B, w r) ≤ p * (cap * total) / t ^ 2 := by
  have hsum : (∑ r ∈ I, (w r) ^ 2) ≤ cap * total := by
    calc
      _ ≤ ∑ r ∈ I, cap * w r := sum_le_sum (fun r hr => by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hw₁ r hr) (hw₀ r hr))
      _ = cap * ∑ r ∈ I, w r := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hTotal hcap

  have hmono :
      mass p I (fun B => p * total + t ≤ ∑ r ∈ B, w r) ≤
      mass p I (fun B => p * (∑ r ∈ I, w r) + t ≤ ∑ r ∈ B, w r) := by
    apply mass_mono hp hp'
    intro B _ hB
    linarith only [mul_le_mul_of_nonneg_left hTotal hp, hB]
  have hfinal : p * (∑ r ∈ I, (w r) ^ 2) / t ^ 2 ≤ p * (cap * total) / t ^ 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hp) (sq_nonneg _)
  exact hmono.trans ((selected_budget_tail hp hp' ht I w).trans hfinal)

end Erdos838.Random
