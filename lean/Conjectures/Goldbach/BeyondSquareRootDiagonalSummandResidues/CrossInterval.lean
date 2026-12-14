import Mathlib

/- A finite affine image of an integer interval is a full arithmetic
progression even for a negative increment. Intersect by taking the lcm. -/
namespace GBDiag.Bessel

open Finset

private theorem segment_between {N : ℕ} {a x l z r : ℤ} (ha : a ≠ 0)
    (hl : ∃ i ∈ Icc (1 : ℤ) N, x + a * i = l)
    (hr : ∃ i ∈ Icc (1 : ℤ) N, x + a * i = r)
    (hlz : l ≤ z) (hzr : z ≤ r) (hd : a ∣ z - l) :
    ∃ i ∈ Icc (1 : ℤ) N, x + a * i = z := by
  obtain ⟨i, hi, rfl⟩ := hl
  obtain ⟨j, hj, rfl⟩ := hr
  obtain ⟨t, ht⟩ := hd
  have he : x + a * (i + t) = z := by rw [mul_add, ← ht]; ring
  rw [← he] at hlz hzr
  have h₁ := le_of_add_le_add_left hlz
  have h₂ := le_of_add_le_add_left hzr
  rw [mem_Icc] at hi hj
  refine ⟨i + t, mem_Icc.mpr ?_, he⟩
  rcases lt_or_gt_of_ne ha with h|h
  · have h₃ : i + t ≤ i :=
      le_of_mul_le_mul_left (by simpa only [neg_mul, neg_le_neg_iff] using h₁)
        (neg_pos.mpr h)
    have h₄ : j ≤ i + t :=
      le_of_mul_le_mul_left (by simpa only [neg_mul, neg_le_neg_iff] using h₂)
        (neg_pos.mpr h)
    exact ⟨hj.1.trans h₄, h₃.trans hi.2⟩
  · exact ⟨hi.1.trans (le_of_mul_le_mul_left h₁ h), (le_of_mul_le_mul_left h₂ h).trans hj.2⟩

private theorem between_grid {S : Finset ℤ} {d : ℤ} (hd : 0 < d)
    (hdiff : ∀ l ∈ S, ∀ r ∈ S, d ∣ r - l)
    (hfull : ∀ l ∈ S, ∀ r ∈ S, ∀ z, l ≤ z → z ≤ r → d ∣ z - l → z ∈ S)
    (hS : S.Nonempty) :
    ∃ z : ℤ, ∃ n : ℕ, S = (range n).image (fun j : ℕ => z + (j : ℤ) * d) := by
  let l := S.min' hS
  let r := S.max' hS
  have hl : l ∈ S := S.min'_mem hS
  have hr : r ∈ S := S.max'_mem hS
  have grid (z : ℤ) (hz : z ∈ S) : ∃ t : ℕ, z = l + (t : ℤ) * d := by
    obtain ⟨t, ht⟩ := hdiff l hl z hz
    have hle : l ≤ z := S.min'_le _ hz
    have h0 : 0 ≤ t :=
      nonneg_of_mul_nonneg_right (by rw [← ht]; exact sub_nonneg.mpr hle) hd
    refine ⟨t.toNat, ?_⟩
    rw [Int.toNat_of_nonneg h0, mul_comm, ← ht]
    abel
  obtain ⟨u, hu⟩ := grid r hr
  refine ⟨l, u + 1, ?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨t, ht⟩ := grid z hz
    have hz' : z ≤ r := S.le_max' _ hz
    rw [ht, hu] at hz'
    have hle : t ≤ u := by
      exact_mod_cast le_of_mul_le_mul_right (le_of_add_le_add_left hz') hd
    exact mem_image.mpr ⟨t, mem_range.mpr (by omega), ht.symm⟩
  · intro hz
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
    refine hfull _ hl _ hr _ (le_add_of_nonneg_right (by positivity)) ?_ ?_
    · rw [hu]
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp ht)) hd.le) _
    · rw [add_sub_cancel_left]
      exact dvd_mul_left _ _

/-- Counting pairs in the intersection carries multiplicity one. The
offset and length of the resulting progression are allowed to be arbitrary. -/
theorem cross_sum_grid (N : ℕ) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (x y : ℤ) :
    ∃ z : ℤ, ∃ n : ℕ, ∀ f : ℤ → ℝ,
      (∑ s ∈ Icc (1 : ℤ) N, ∑ t ∈ Icc (1 : ℤ) N,
        if x + a * s = y + b * t then f (x + a * s) else 0) =
      ∑ j ∈ range n, f (z + (j : ℤ) * ↑(Nat.lcm a.natAbs b.natAbs)) := by
  let I := Icc (1 : ℤ) N
  let S := (I ×ˢ I).filter (fun p : ℤ × ℤ => x + a * p.1 = y + b * p.2)
  let F := fun p : ℤ × ℤ => x + a * p.1
  let T := S.image F
  let d : ℤ := ↑(Nat.lcm a.natAbs b.natAbs)
  have hinj : Set.InjOn F (S : Set (ℤ × ℤ)) := by
    intro p hp q hq he
    change x + a * p.1 = x + a * q.1 at he
    have h₁ : p.1 = q.1 := mul_left_cancel₀ ha (add_left_cancel he)
    rw [(mem_filter.mp hp).2, (mem_filter.mp hq).2] at he
    exact Prod.ext h₁ (mul_left_cancel₀ hb (add_left_cancel he))
  have hsum (f : ℤ → ℝ) :
      (∑ s ∈ I, ∑ t ∈ I, if x + a * s = y + b * t then f (x + a * s) else 0) =
      ∑ z ∈ T, f z := by
    change _ = ∑ z ∈ S.image F, f z
    rw [sum_image hinj]
    unfold S
    rw [sum_filter, sum_product]
  by_cases hT : T.Nonempty
  · have memT (z : ℤ) : z ∈ T ↔
        (∃ i ∈ I, x + a * i = z) ∧ (∃ j ∈ I, y + b * j = z) := by
      constructor
      · intro hz
        obtain ⟨⟨i,j⟩, hp, e⟩ := mem_image.mp hz
        obtain ⟨hij, he⟩ := mem_filter.mp hp
        exact ⟨⟨i, (mem_product.mp hij).1, e⟩, ⟨j, (mem_product.mp hij).2, he.symm.trans e⟩⟩
      · rintro ⟨⟨i,hi,he⟩, ⟨j,hj,hj'⟩⟩
        exact mem_image.mpr ⟨(i,j), mem_filter.mpr
          ⟨mem_product.mpr ⟨hi,hj⟩, he.trans hj'.symm⟩, he⟩
    have hd : 0 < d := by
      unfold d
      exact_mod_cast (Nat.lcm_pos
        (Int.natAbs_pos.mpr ha) (Int.natAbs_pos.mpr hb))
    have hdiff (l : ℤ) (hl : l ∈ T) (r : ℤ) (hr : r ∈ T) : d ∣ r - l := by
      obtain ⟨⟨i, _, hi⟩, ⟨j, _, hj⟩⟩ := (memT _).mp hl
      obtain ⟨⟨s, _, hs⟩, ⟨t, _, ht⟩⟩ := (memT _).mp hr
      refine Int.natCast_dvd.mpr (Nat.lcm_dvd (Int.natAbs_dvd_natAbs.mpr ?_)
        (Int.natAbs_dvd_natAbs.mpr ?_))
      · exact ⟨s - i, by rw [← hs, ← hi]; ring⟩
      · exact ⟨t - j, by rw [← ht, ← hj]; ring⟩
    have hfull (l : ℤ) (hl : l ∈ T) (r : ℤ) (hr : r ∈ T) (z : ℤ)
        (h₁ : l ≤ z) (h₂ : z ≤ r) (hz : d ∣ z - l) : z ∈ T := by
      obtain ⟨hl₁,hl₂⟩ := (memT _).mp hl
      obtain ⟨hr₁,hr₂⟩ := (memT _).mp hr
      have hd' := Int.natCast_dvd.mp hz
      exact (memT _).mpr
        ⟨segment_between ha hl₁ hr₁ h₁ h₂
          (Int.natAbs_dvd_natAbs.mp ((Nat.dvd_lcm_left _ _).trans hd')),
         segment_between hb hl₂ hr₂ h₁ h₂
          (Int.natAbs_dvd_natAbs.mp ((Nat.dvd_lcm_right _ _).trans hd'))⟩
    obtain ⟨z,n,he⟩ := between_grid hd hdiff hfull hT
    refine ⟨z,n,fun f => (hsum f).trans ?_⟩
    rw [he]
    apply sum_image
    intro i _ j _ hij
    exact Int.ofNat_inj.mp (mul_right_cancel₀ hd.ne' (add_left_cancel hij))
  · refine ⟨0,0,fun f => (hsum f).trans ?_⟩
    rw [not_nonempty_iff_eq_empty.mp hT, sum_empty, range_zero, sum_empty]

end GBDiag.Bessel
