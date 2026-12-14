import Mathlib

-- Adapted from ji-jia, goldbach-proofs 9c332a37d, Q25Reindex.
-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,2,7,14).

namespace Q27
open Finset
open scoped Classical
lemma apShift {q r H : ℕ} [NeZero q] [NeZero (r * q)] (hr : 0 < r)
    (j : ℕ) (b : ℤ) (hb : 0 ≤ b - (r:ℤ) * (H+1)) (w : ℕ → ℝ) :
    let k := (b - (r:ℤ)*(H+1)).toNat
    (∑ t ∈ (Icc 1 H).filter (fun t : ℕ => (t : ZMod q) = j),
       w (b - (r:ℤ)*t).toNat) =
    (∑ n ∈ (Ioc k (k + r*H)).filter
      (fun n : ℕ => (n : ZMod (r*q)) = ((b - (r:ℤ)*j : ℤ) : ZMod (r*q))), w n) := by
  intro k
  have hrz : 0 < (r:ℤ) := by exact_mod_cast hr
  have hmod (t : ℕ) :
      ((b - (r:ℤ)*t : ℤ) : ZMod (r*q)) = ((b - (r:ℤ)*j : ℤ) : ZMod (r*q)) ↔
      (t:ZMod q) = j := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_mul,
      show b - (r:ℤ)*j - (b-(r:ℤ)*t) = (r:ℤ)*((t:ℤ)-j) by ring,
      mul_dvd_mul_iff_left hrz.ne', ← ZMod.intCast_eq_intCast_iff_dvd_sub]
    simp only [Int.cast_natCast, eq_comm]
  have hp (t : ℕ) (ht : t ∈ Icc 1 H) :
      b - (r:ℤ)*(H+1) < b - (r:ℤ)*t ∧ b - (r:ℤ)*t ≤ b - r := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp ht
    have hl' : (1:ℤ) ≤ t := by exact_mod_cast hl
    have hu' : (t:ℤ) ≤ H := by exact_mod_cast hu
    constructor <;> nlinarith
  have hk : (k:ℤ) = b - (r:ℤ)*(H+1) := Int.toNat_of_nonneg hb
  have hkr : ((k+r*H:ℕ):ℤ) = b - r := by push_cast; rw [hk]; ring
  refine Finset.sum_bij (fun t _ => (b - (r:ℤ)*t).toNat) ?_ ?_ ?_ (by intros; rfl)
  · intro t ht
    obtain ⟨ht,hc⟩ := mem_filter.mp ht
    obtain ⟨hl,hu⟩ := hp t ht
    have he := Int.toNat_of_nonneg (hb.trans hl.le)
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [← Int.cast_natCast, he, hmod]
    exact hc
  · intro t ht s hs he
    have ht' := Int.toNat_of_nonneg (hb.trans (hp t (mem_filter.mp ht).1).1.le)
    have hs' := Int.toNat_of_nonneg (hb.trans (hp s (mem_filter.mp hs).1).1.le)
    have hsame : (r:ℤ)*t = (r:ℤ)*s := by omega
    exact_mod_cast (mul_left_cancel₀ hrz.ne' hsame)
  · intro n hn
    obtain ⟨hni,hc⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hni
    rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_mul] at hc
    have hd : (r:ℤ) ∣ b - n := by
      have h1 := (dvd_mul_right (r:ℤ) (q:ℤ)).trans hc
      rw [show b-(n:ℤ) = b-(r:ℤ)*j-n + (r:ℤ)*j by ring]
      exact dvd_add h1 (dvd_mul_right _ _)
    obtain ⟨t, ht⟩ := hd
    have h1 : (r:ℤ) ≤ (r:ℤ)*t := by omega
    have h2 : (r:ℤ)*t < (r:ℤ)*(H+1) := by omega
    have ht1 : 1 ≤ t := (mul_le_mul_iff_right₀ hrz).mp (by simpa using h1)
    have ht2 := (mul_lt_mul_iff_right₀ hrz).mp h2
    have he : b - (r:ℤ)*(t.toNat:ℤ) = n := by rw [Int.toNat_of_nonneg (by omega)]; omega
    refine ⟨t.toNat, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, by rw [he]; simp⟩
    rw [← hmod, he, ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_mul]
    exact hc
end Q27
