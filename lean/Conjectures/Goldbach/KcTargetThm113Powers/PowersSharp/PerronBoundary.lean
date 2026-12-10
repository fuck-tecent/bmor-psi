import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.LowHeightPerron
import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.ExplicitMajor

open Finset
noncomputable section
namespace GoldbachPowers113.PerronBoundary

private theorem log_ge_relative {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (y-x)/y ≤ Real.log (y/x) := by
  have hy := hx.trans_le hxy
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
  rw [inv_div] at h
  exact (by field_simp : (y-x)/y = 1-x/y).trans_le h

theorem log_distance {x y S : ℝ} (hx : 0 < x) (hy : 0 < y) (hxS : x ≤ S) (hyS : y ≤ S) :
    |y-x| ≤ S * |Real.log (y/x)| := by
  by_cases hxy : x ≤ y
  · have h := (div_le_iff₀ hy).mp (log_ge_relative hx hxy)
    have hl : 0 ≤ Real.log (y/x) := Real.log_nonneg ((one_le_div hx).mpr hxy)
    rw [abs_of_nonneg (sub_nonneg.mpr hxy),abs_of_nonneg hl]
    exact h.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hyS hl)
  · have hyx := le_of_not_ge hxy
    have h := (div_le_iff₀ hx).mp (log_ge_relative hy hyx)
    have hl : 0 ≤ Real.log (x/y) := Real.log_nonneg ((one_le_div hy).mpr hyx)
    rw [show y/x=(x/y)⁻¹ by rw [inv_div],Real.log_inv,abs_neg,abs_of_nonneg hl,
      abs_of_nonpos (sub_nonpos.mpr hyx),neg_sub]
    exact h.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hxS hl)

/-- There are O(H) product values within distance H of either endpoint. -/
def edgeSet (N u v H : ℕ) : Finset ℕ :=
  ((Icc (u-H) (u+H)) ∪ Icc (v-H) (v+H)) ∩ Icc 1 N

theorem edge_card (N u v H : ℕ) : (edgeSet N u v H).card ≤ 4*H+2 := by
  have h := (card_le_card (inter_subset_left (s₂ := Icc 1 N)
    (s₁ := Icc (u-H) (u+H) ∪ Icc (v-H) (v+H)))).trans (card_union_le ..)
  simp only [Nat.card_Icc] at h
  dsimp only [edgeSet]
  omega

/-- A pair of positive factors is uniquely specified by its product and its first factor. -/
theorem pair_count (s r Z : Finset ℕ) (hs : ∀ m ∈ s, 0 < m) (hr : ∀ n ∈ r, 0 < n) :
    (((s ×ˢ r).filter (fun p => p.1*p.2 ∈ Z)).card : ℝ) ≤ ∑ y ∈ Z, (y.divisors.card:ℝ) := by
  classical
  let mapPair (p : ℕ × ℕ) : (y : ℕ) × ℕ := ⟨p.1*p.2,p.1⟩
  have hmap : ∀ p ∈ (s ×ˢ r).filter (fun p => p.1*p.2 ∈ Z),
      mapPair p ∈ Z.sigma (fun y => y.divisors) := by
    rintro ⟨m,n⟩ hp
    obtain ⟨hmn,hZ⟩ := mem_filter.mp hp
    obtain ⟨hm,hn⟩ := mem_product.mp hmn
    exact mem_sigma.mpr ⟨hZ,Nat.mem_divisors.mpr ⟨dvd_mul_right ..,Nat.mul_ne_zero (hs m hm).ne' (hr n hn).ne'⟩⟩
  have hi : Set.InjOn mapPair ↑((s ×ˢ r).filter (fun p => p.1*p.2 ∈ Z)) := by
    rintro ⟨m,n⟩ hp ⟨b,c⟩ _ hh
    have hf := congrArg Sigma.fst hh
    have hsnd := congrArg (fun p : (y : ℕ) × ℕ => p.2) hh
    change m=b at hsnd
    subst b
    change m*n=m*c at hf
    have hmp := hs m (mem_product.mp (mem_filter.mp hp).1).1
    have := Nat.eq_of_mul_eq_mul_left hmp hf
    congr
  have hc := card_le_card_of_injOn mapPair hmap hi
  rw [card_sigma] at hc
  exact_mod_cast hc

/-- The global divisor second moment controls pairs on any sparse set of product values. -/
theorem pair_count_sq (N : ℕ) (s r Z : Finset ℕ) (hs : ∀ m ∈ s, 0 < m) (hr : ∀ n ∈ r, 0 < n)
    (hz : Z ⊆ Icc 1 N) :
    ((((s ×ˢ r).filter (fun p => p.1*p.2 ∈ Z)).card : ℝ))^2 ≤
      Z.card * ∑ y ∈ Icc 1 N, (y.divisors.card:ℝ)^2 := by
  have h := pair_count s r Z hs hr
  apply (pow_le_pow_left₀ (by positivity) h 2).trans
  apply (sq_sum_le_card_mul_sum_sq (s := Z) (f := fun y => (y.divisors.card:ℝ))).trans
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hz (fun _ _ _ => sq_nonneg _)) (Nat.cast_nonneg _)

end GoldbachPowers113.PerronBoundary
