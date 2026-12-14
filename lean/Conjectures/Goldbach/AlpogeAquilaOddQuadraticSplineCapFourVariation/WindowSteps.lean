import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.GramEvaluator
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Packed

namespace AquilaSpline
namespace KernelCert

def laneBase : ℤ := 2^256

def splitWindow (x y e : ℤ) (n : ℕ) : ℕ :=
  if e=0 then n else min n (((x % y)/e).toNat+1)

def stepWindowWith (W : ℕ → ℤ → ℕ → ℤ) (p : ℕ) (x y e : ℤ) (n : ℕ) : ℤ :=
  let m := splitWindow x y e n
  let N := x/y+1025
  W p N m + laneBase^m*W p (N-m-1) (n-m)

theorem splitWindow_le (x y e : ℤ) (n : ℕ) : splitWindow x y e n ≤ n := by
  unfold splitWindow
  split <;> simp

theorem splitWindow_iff {x y e : ℤ} (hy : 0 < y) (he : 0 ≤ e) {r n : ℕ} (hr : r < n) :
    r < splitWindow x y e n ↔ (r:ℤ)*e ≤ x % y := by
  have hrem := Int.emod_nonneg x hy.ne'
  rcases he.eq_or_lt with h | h
  · rw [← h]
    simp [splitWindow,hr,hrem]
  · rw [splitWindow,if_neg h.ne',lt_min_iff,show ((r < n) ∧ _) ↔ _ from and_iff_right hr,
      ← Int.le_ediv_iff_mul_le h]
    have hd := Int.ediv_nonneg hrem h.le
    omega

theorem cutCount_lanes {x y e : ℤ} {r n : ℕ} (hy : 0 < y) (he : 0 ≤ e) (hE : 32*e ≤ y)
    (hn : n ≤ 33) (hr : r < n) :
    cutCount (x-(y+e)*r) y =
      min 2049 (x/y+1025-r-(if r < splitWindow x y e n then 0 else 1)).toNat := by
  let R := x % y
  have hR : 0 ≤ R := Int.emod_nonneg _ hy.ne'
  have hR' : R < y := Int.emod_lt_of_pos _ hy
  have hsmall : (r:ℤ)*e ≤ y := by
    have h : (r:ℤ) ≤ 32 := by omega
    exact (mul_le_mul_of_nonneg_right h he).trans hE
  have hIx : x-(y+e)*r = (R-r*e)+y*(x/y-r) := by
    have hz := Int.emod_add_mul_ediv x y
    dsimp [R]
    linear_combination -hz
  unfold cutCount
  rw [hIx,Int.add_mul_ediv_left _ _ hy.ne']
  by_cases hc : r < splitWindow x y e n
  · rw [if_pos hc,Int.ediv_eq_zero_of_lt (sub_nonneg.mpr ((splitWindow_iff hy he hr).mp hc)) (by nlinarith)]
    congr 2
    ring
  · have hh : R < r*e := lt_of_not_ge (mt (splitWindow_iff hy he hr).mpr hc)
    rw [if_neg hc,Int.ediv_eq_neg_one_of_neg_of_le (sub_neg.mpr hh) (by omega)]
    congr 2
    ring

theorem stepWindow_correct (W : ℕ → ℤ → ℕ → ℤ)
    (hW : ∀ p < 6, ∀ N n, n ≤ 33 → W p N n =
      Packed.pack laneBase n (fun r ↦ cumMoment (min 2049 (N-r).toNat) p))
    {p n : ℕ} (hp : p < 6) (hn : n ≤ 33) (x : ℤ) {y e : ℤ} (hy : 0 < y) (he : 0 ≤ e) (hE : 32*e ≤ y) :
    stepWindowWith W p x y e n = Packed.pack laneBase n (fun r ↦ cumMoment (cutCount (x-(y+e)*r) y) p) := by
  let m := splitWindow x y e n
  have hm : m ≤ n := splitWindow_le _ _ _ _
  rw [Packed.pack_split _ n m _ hm]
  unfold stepWindowWith
  change W p (x/y+1025) m+laneBase^m*W p (x/y+1025-m-1) (n-m) = _
  rw [hW p hp _ _ (by omega),hW p hp _ _ (by omega)]
  apply congrArg₂ (·+·)
  · apply Packed.pack_congr
    intro r hr
    rw [cutCount_lanes (n := n) hy he hE hn (hr.trans_le hm),if_pos hr,sub_zero]
  · apply congrArg (laneBase^m*·)
    apply Packed.pack_congr
    intro r hr
    have hi : m+r<n := by omega
    have hh : ¬ m+r<splitWindow x y e n := by
      change ¬ (m+r < m)
      omega
    rw [cutCount_lanes (n := n) hy he hE hn hi,if_neg hh]
    push_cast
    rw [show x/y+1025-m-1-r=x/y+1025-((m:ℤ)+r)-1 by ring]

theorem positiveMoment_bound (k : ℕ) {p : ℕ} (hp : p < 6) : |positiveMoment p k| ≤ (2:ℤ)^120 := by
  interval_cases p
  · exact (centered_bound _ 4722366482869645213696 (by decide)).trans (by decide)
  · exact (centered_bound _ 75557863725914323419136 (by decide)).trans (by decide)
  · exact (centered_bound _ 9671406556917033397649408 (by decide)).trans (by decide)
  · exact (centered_bound _ 4951760157141521099596496896 (by decide)).trans (by decide)
  · exact (centered_bound _ 5070602400912917605986812821504 (by decide)).trans (by decide)
  · exact (centered_bound _ 2596148429267413814265248164610048 (by decide)).trans (by decide)

theorem cumMoment_bound (n : ℕ) {p : ℕ} (hp : p < 6) : |cumMoment n p| ≤ (2:ℤ)^128 := by
  have h₁ := positiveMoment_bound 1024 hp
  have h₂ := positiveMoment_bound (1024-n) hp
  have h₃ := positiveMoment_bound (n-1025) hp
  have h₄ := corrTable_bound 0
  have hc : |corrTable 0*0^p| ≤ 4722366482869645213696 := by
    by_cases h : p=0
    · simpa only [h,pow_zero,mul_one] using h₄
    · simp [zero_pow h]
  unfold cumMoment
  split
  · rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    have h := abs_sub (positiveMoment p 1024) (positiveMoment p (1024-n))
    linarith only [h,h₁,h₂]
  · apply (abs_add_le _ _).trans
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    have h := abs_sub (positiveMoment p 1024) (corrTable 0*0^p)
    linarith only [h,h₁,h₃,hc]

end KernelCert
end AquilaSpline
