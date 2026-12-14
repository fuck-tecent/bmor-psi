import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.QuadGreedy

/-!
For a stopped four-element set with decreasing labels a, b, c, t,
reserve some of the labels a, t, t for the third and fourth bins.
The multiplicities count coefficients 1 and 2 in the packing constraint.
-/

noncomputable section
namespace Wang2.Tail.Quad

private theorem reserve_t {t δ : ℝ} (l : ℕ) (hl : l ≤ 4)
    (ht : 0 ≤ t) (he : l ≤ 2 → t ≤ δ) :
    ∃ s u v : Multiset ℝ, t ::ₘ t ::ₘ (0 : Multiset ℝ) = s + u + v ∧
      Cover δ s ∧ u.sum + v.sum = (((l+1)/2 : ℕ) : ℝ)*t ∧
      u.sum + 2*v.sum = (l:ℝ)*t ∧ u.sum = ((l % 2 : ℕ) : ℝ)*t := by
  have h1 (h : l ≤ 2) : Cover δ (t ::ₘ 0) :=
    cover_cons (cover_zero _) (by simpa using he h)
  interval_cases l
  · refine ⟨t ::ₘ t ::ₘ 0, 0, 0, by simp, cover_cons (h1 (by decide)) ?_, ?_⟩
    · simpa using (show 0 ≤ δ by linarith [he (by decide)])
    · norm_num
  · exact ⟨t ::ₘ 0, t ::ₘ 0, 0, by simp, h1 (by decide), by norm_num⟩
  · exact ⟨t ::ₘ 0, 0, t ::ₘ 0, by simp, h1 (by decide), by norm_num⟩
  · exact ⟨0, t ::ₘ 0, t ::ₘ 0, by simp, cover_zero _, by norm_num; constructor <;> ring⟩
  · exact ⟨0, 0, t ::ₘ t ::ₘ 0, by simp, cover_zero _, by norm_num; constructor <;> ring⟩

private theorem reserve_a {a δ : ℝ} {s : Multiset ℝ} (i : ℕ) (hi : i ≤ 2)
    (hs : Cover δ s) (he : i = 0 → a ≤ s.sum + δ) :
    ∃ x u v : Multiset ℝ, a ::ₘ s = x + u + v ∧ Cover δ x ∧
      u.sum + v.sum = (if i = 0 then 0 else a) ∧ u.sum + 2*v.sum = (i:ℝ)*a ∧
      u.sum = (if i = 1 then a else 0) := by
  interval_cases i
  · exact ⟨a ::ₘ s, 0, 0, by simp, cover_cons hs (he rfl), by simp⟩
  · exact ⟨s, a ::ₘ 0, 0, by simp only [add_zero, Multiset.add_cons], hs, by norm_num⟩
  · exact ⟨s, 0, a ::ₘ 0, by simp only [add_zero, Multiset.add_cons], hs, by norm_num⟩

theorem gets {a b c t A : ℝ} (i l : ℕ) (hi : i ≤ 2) (hl : l ≤ 4)
 (hA : 0.02397 ≤ A) (hA' : A ≤ 0.41747) (_ha : t ≤ c) (_hb : c ≤ b) (_hc : b ≤ a)
 (ht : 0.0172 ≤ t) (hd : a+b+c+3*t ≤ 0.58002)
 (hg : i*a + l*t ≤ 0.17745)
 (hr : (if i = 0 then 0 else a) + (((l+1)/2:ℕ):ℝ)*t ≤ 0.16255)
 (hr' : (if i = 1 then a else 0) + ((l % 2:ℕ):ℝ)*t ≤ 0.1649)
 (ht' : l ≤ 2 → (2-(i:ℝ))*a + 2*b + 2*c + (6-(l:ℝ))*t ≤ 0.99984)
 (ha₁ : i = 0 → 2*a + (((l+1)/2:ℕ):ℝ)*t ≤ 0.58002)
 (ha₂ : i = 0 → 4*a + ((l % 2:ℕ):ℝ)*t ≤ 0.99984)
 (hb₁ : a + 2*b + (((l+1)/2:ℕ):ℝ)*t ≤ 0.58002)
 (hb₂ : (2-(i:ℝ))*a + 4*b + ((l % 2:ℕ):ℝ)*t ≤ 0.99984)
 (hc₁ : a + b + 2*c + (((l+1)/2:ℕ):ℝ)*t ≤ 0.58002)
 (hc₂ : (2-(i:ℝ))*a + 2*b + 4*c + ((l % 2:ℕ):ℝ)*t ≤ 0.99984) :
 Sort.fits (t ::ₘ a ::ₘ b ::ₘ c ::ₘ t ::ₘ (0 : Multiset ℝ)) A (0.58002-A) 0.1602 0.17745 := by
  let d₀ := 0.58002 - a - b - c - 2*t
  let d₁ := d₀ + (i*a + l*t - 0.1602)/2
  let δ := min d₀ d₁
  have htδ : l ≤ 2 → t ≤ δ := by
    intro h
    apply le_min
    · dsimp [d₀]; linarith only [hd]
    · dsimp [d₁, d₀]; linarith only [ht' h]
  obtain ⟨s, u, v, hts, hs, huv, hg₁, hu⟩ :=
    reserve_t l hl (by linarith only [ht] : 0 ≤ t) htδ
  have het := congrArg Multiset.sum hts
  simp only [Multiset.sum_add, Multiset.sum_cons, Multiset.sum_zero] at het
  have hec : c ≤ s.sum + δ := by
    rw [show δ = min d₀ d₁ from rfl, min_def]
    split
    · dsimp [d₀]; linarith only [het, huv, hc₁]
    · dsimp [d₁, d₀]; linarith only [het, hg₁, hu, hc₂]
  have heb : b ≤ (c ::ₘ s).sum + δ := by
    rw [Multiset.sum_cons, show δ = min d₀ d₁ from rfl, min_def]
    split
    · dsimp [d₀]; linarith only [het, huv, hb₁]
    · dsimp [d₁, d₀]; linarith only [het, hg₁, hu, hb₂]
  have hea : i = 0 → a ≤ (b ::ₘ c ::ₘ s).sum + δ := by
    intro hi'
    rw [Multiset.sum_cons, Multiset.sum_cons, show δ = min d₀ d₁ from rfl, min_def]
    split
    · dsimp [d₀]; linarith only [het, huv, ha₁ hi']
    · dsimp [d₁, d₀]
      rw [hi', Nat.cast_zero, zero_mul]
      linarith only [het, hg₁, hu, ha₂ hi']
  obtain ⟨z, u', v', haz, hz, huv', hg₂, hu'⟩ :=
    reserve_a i hi (cover_cons (cover_cons hs hec) heb) hea
  have he : t ::ₘ a ::ₘ b ::ₘ c ::ₘ t ::ₘ (0 : Multiset ℝ) =
      z + (u + u') + (v + v') := by
    rw [Multiset.cons_swap t a, Multiset.cons_swap t b, Multiset.cons_swap t c, hts,
      ← Multiset.cons_add, ← Multiset.cons_add, ← Multiset.cons_add,
      ← Multiset.cons_add, ← Multiset.cons_add, ← Multiset.cons_add, haz]
    ac_rfl
  have hsum := congrArg Multiset.sum he
  simp only [Multiset.sum_add, Multiset.sum_cons, Multiset.sum_zero] at hsum
  have h₀ : δ ≤ d₀ := min_le_left _ _
  have h₁ : δ ≤ d₁ := min_le_right _ _
  rw [he]
  refine fits_of_cover _ _ _ _ _ _ _ δ hz (by linarith only [hA]) ?_ ?_ ?_ ?_
  · rw [show δ = min d₀ d₁ from rfl, min_def]
    split
    · dsimp [d₀]; linarith only [hA', hr, huv, huv', hsum]
    · dsimp [d₁, d₀]; linarith only [hA', hr', hu, hu', hg₁, hg₂, hsum]
  · rw [Multiset.sum_add, Multiset.sum_add]
    dsimp [d₀] at h₀
    linarith only [hsum, h₀]
  · rw [Multiset.sum_add, Multiset.sum_add]
    dsimp [d₁, d₀] at h₁
    linarith only [hsum, h₁, hg₁, hg₂]
  · rw [Multiset.sum_add, Multiset.sum_add]
    linarith only [hg, hg₁, hg₂]

end Wang2.Tail.Quad
end
