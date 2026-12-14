import Conjectures.LonelyRunner.CoreForbiddenOverlap.Triple

open Finset
open scoped Classical BigOperators
noncomputable section
namespace CoreOverlap

theorem int_span {α : Type} (s : Finset α) (f : α → ℤ) (d : ℤ)
    (hn : s.Nonempty)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → d ≤ |f i - f j|) :
    ∃ i ∈ s, ∃ j ∈ s, d*((s.card:ℤ)-1) ≤ f i - f j := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    obtain ⟨j,hj,hmin⟩ := s.exists_min_image f hn
    have hc : ((s.erase j).card:ℤ) = (s.card:ℤ) - 1 := by
      have := card_pos.mpr hn
      rw [card_erase_of_mem hj]
      omega
    by_cases h : (s.erase j).Nonempty
    · have hsub := erase_subset j s
      obtain ⟨i,hi,k,hk,hik⟩ := ih (s.erase j) (erase_ssubset hj) h
        (fun a ha b hb => hs a (hsub ha) b (hsub hb))
      have hh := hs k (hsub hk) j hj (mem_erase.mp hk).1
      rw [abs_of_nonneg (sub_nonneg.mpr (hmin _ (hsub hk)))] at hh
      refine ⟨i,hsub hi,j,hj,?_⟩
      rw [hc] at hik
      linarith
    · have hz := Finset.not_nonempty_iff_eq_empty.mp h
      rw [hz, card_empty, Nat.cast_zero] at hc
      exact ⟨j,hj,j,hj,by rw [← hc,mul_zero,sub_self]⟩

theorem width_bound {α : Type} (s : Finset α) (f : α → ℤ) {d w : ℤ}
    (hd : 0 < d) (hw : 0 < w)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → d ≤ |f i - f j|)
    (hf : ∀ i ∈ s, ∀ j ∈ s, 10*(f i - f j) < w) :
    10*d*((s.card:ℤ)-1) < w := by
  by_cases hn : s.Nonempty
  · obtain ⟨i,hi,j,hj,hij⟩ := int_span s f d hn hs
    linarith only [hij,hf i hi j hj]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero]
    linarith

theorem line_width {c e xi xj yi yj u v : ℤ} (hc : 0 < c)
    (hx : 10*|xi-xj| < c) (hy : 10*(yi-yj) < c)
    (hu : c*u = yi - e*xi) (hv : c*v = yj - e*xj) :
    10*(u-v) < |e|+1 := by
  have h₁ : 10 * -(e*(xi-xj)) ≤ |e| * (10*|xi-xj|) := by
    have h := neg_le_abs (e*(xi-xj))
    rw [abs_mul] at h
    linarith only [h]
  have h₂ := mul_le_mul_of_nonneg_left hx.le (abs_nonneg e)
  apply lt_of_mul_lt_mul_left _ hc.le
  linarith only [h₁,h₂,hy,hu,hv]

theorem same_line_gap {e xi xj yi yj : ℤ} (h : xi ≠ xj)
    (he : yi-e*xi = yj-e*xj) : |e| ≤ |yi-yj| := by
  have hx : 1 ≤ |xi-xj| := by rw [abs_eq_max_neg]; omega
  rw [show yi-yj = e*(xi-xj) by linarith, abs_mul]
  simpa using mul_le_mul_of_nonneg_left hx (abs_nonneg e)

theorem many_lines {s : Finset ℕ} {X Y f : ℕ → ℤ} {c e : ℤ}
    (hc : 0 < c) (he : 10 ≤ |e|) (hec : 10*|e| < c)
    (hi : (↑s : Set ℕ).InjOn X)
    (hy : ∀ i ∈ s, ∀ j ∈ s, 10*(Y i - Y j) < c)
    (hf : ∀ i ∈ s, c*f i = Y i - e*X i)
    (hw : ∀ i ∈ s, ∀ j ∈ s, 10*(f i - f j) < |e|+1) :
    20*(s.card:ℤ) ≤ c := by
  let t := s.image f
  let S := fun r => s.filter fun i => f i = r
  have ht : 10*((t.card:ℤ)-1) < |e|+1 := by
    have h := width_bound t id (d:=1) (w:=|e|+1) (by decide) (by omega)
      (by
        intro i _ j _ hij
        simp only [id,abs_eq_max_neg]
        omega) (by
        intro i hi' j hj'
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hi'
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hj'
        exact hw u hu v hv)
    simpa only [mul_one] using h
  have hS (r : ℤ) : 10*|e| * ((S r).card:ℤ) ≤ 2*c := by
    have h := width_bound (S r) Y (d:=|e|) (w:=c) (by omega) hc (by
      intro i hi' j hj' hne
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hi'
      obtain ⟨h₃,h₄⟩ := mem_filter.mp hj'
      apply same_line_gap (fun h => hne (hi h₁ h₃ h))
      rw [← hf i h₁, ← hf j h₃, h₂,h₄])
      (fun i hi' j hj' => hy i (mem_filter.mp hi').1 j (mem_filter.mp hj').1)
    linarith only [h,hec]
  have hsum : 10*|e| * (s.card:ℤ) ≤ (t.card:ℤ)*(2*c) := by
    have hcard : s.card = ∑ r ∈ t, (S r).card := card_eq_sum_card_image f s
    rw [hcard, Nat.cast_sum, Finset.mul_sum]
    have hl := Finset.sum_le_sum (s:=t) (fun r _ => hS r)
    simpa only [sum_const, nsmul_eq_mul] using hl
  have hmul := mul_le_mul_of_nonneg_left
    (show 4*(t.card:ℤ) ≤ |e| by omega) hc.le
  apply le_of_mul_le_mul_left _ (by omega : 0 < |e|)
  linarith only [hsum,hmul]

theorem lattice_count {s : Finset ℕ} {X Y : ℕ → ℤ} {c : ℕ} (hc : 0 < c)
    (hi : (↑s : Set ℕ).InjOn X)
    (hx : ∀ i ∈ s, ∀ j ∈ s, 10*(X i - X j) < (c:ℤ))
    (hy : ∀ i ∈ s, ∀ j ∈ s, 10*(Y i - Y j) < (c:ℤ))
    (ha : ∀ i ∈ s, ∀ j ∈ s, X i - X j = 1 →
      2 ≤ |Y i-Y j| ∧ ∀ k ∈ s, (c:ℤ) ∣ Y k - (Y i-Y j)*X k) :
    s.card ≤ (c+19)/20 := by
  have hc' : 0 < (c:ℤ) := by omega
  by_cases h : ∃ i ∈ s, ∃ j ∈ s, X i - X j = 1
  · obtain ⟨i,hi',j,hj',hij⟩ := h
    let e := Y i - Y j
    obtain ⟨he,hdiv⟩ := ha i hi' j hj' hij
    let f := fun k => (Y k - e*X k)/(c:ℤ)
    have hf (k : ℕ) (hk : k ∈ s) : (c:ℤ)*f k = Y k - e*X k :=
      Int.mul_ediv_cancel' (hdiv k hk)
    have hw (u : ℕ) (hu : u ∈ s) (v : ℕ) (hv : v ∈ s) : 10*(f u - f v) < |e|+1 := by
      have hx' : 10*|X u - X v| < (c:ℤ) := by
        rw [abs_eq_max_neg]
        have := hx u hu v hv
        have := hx v hv u hu
        omega
      exact line_width hc' hx' (hy u hu v hv) (hf u hu) (hf v hv)
    by_cases hl : |e| < 10
    · have hs (u : ℕ) (hu : u ∈ s) (v : ℕ) (hv : v ∈ s) (hne : u ≠ v) :
          2 ≤ |Y u - Y v| := by
        have eq : f u = f v := by
          have h₁ := hw u hu v hv
          have h₂ := hw v hv u hu
          omega
        apply le_trans he
        apply same_line_gap (fun h => hne (hi hu hv h))
        rw [← hf u hu, ← hf v hv, eq]
      have := width_bound s Y (by decide) hc' hs hy
      omega
    · have hle : 10*|e| < (c:ℤ) := by
        unfold e
        rw [abs_eq_max_neg]
        have h₁ := hy i hi' j hj'
        have h₂ := hy j hj' i hi'
        omega
      have := many_lines hc' (le_of_not_gt hl) hle hi hy hf hw
      omega
  · have hs (i : ℕ) (hi' : i ∈ s) (j : ℕ) (hj' : j ∈ s) (hne : i ≠ j) :
        2 ≤ |X i - X j| := by
      have h₁ : X i ≠ X j := fun he => hne (hi hi' hj' he)
      have h₂ : X i - X j ≠ 1 := fun he => h ⟨i, hi', j, hj', he⟩
      have h₃ : X j - X i ≠ 1 := fun he => h ⟨j, hj', i, hi', he⟩
      rw [abs_eq_max_neg]
      omega
    have := width_bound s X (by decide) hc' hs hx
    omega

end CoreOverlap
