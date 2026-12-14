import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.AtomDiagonal
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.GramMoments

namespace AquilaSpline
namespace KernelCert

def cutCount (x y : ℤ) : ℕ := min 2049 (x/y+1025).toNat

theorem cutCount_le (x y : ℤ) : cutCount x y ≤ 2049 := min_le_left _ _

theorem cutCount_mem {x y : ℤ} (hy : 0 < y) {i : ℕ} (hi : i < 2049) :
    i < cutCount x y ↔ ((i:ℤ)-1024)*y ≤ x := by
  rw [← Int.le_ediv_iff_mul_le hy]
  simp only [cutCount,lt_min_iff,hi,true_and]
  omega

theorem offsets_sum {E : Type*} [AddCommMonoid E] (f : ℤ → E) :
    ∑ k ∈ offsets, f k = ∑ i ∈ Finset.range 2049, f ((i:ℤ)-1024) := by
  symm
  refine Finset.sum_bij (fun i _ ↦ (i:ℤ)-1024) ?_ ?_ ?_ ?_
  · intro i hi
    obtain h := Finset.mem_range.mp hi
    apply Finset.mem_Icc.mpr
    omega
  · intro i _ j _ he
    omega
  · intro k hk
    obtain ⟨hh,hl⟩ := Finset.mem_Icc.mp hk
    exact ⟨(k+1024).toNat,Finset.mem_range.mpr (by omega),by omega⟩
  · intro i _
    rfl

theorem cut_power {q : ℕ} (hq : q ≠ 0) (x : ℤ) {y : ℤ} (hy : 0 < y) (f : ℤ → ℤ) :
    (∑ k ∈ offsets, f k*max (x-y*k) 0 ^ q) =
      ∑ i ∈ Finset.range (cutCount x y), f ((i:ℤ)-1024)*(x-y*((i:ℤ)-1024))^q := by
  rw [offsets_sum,← Finset.sum_range_add_sum_Ico
    (fun i : ℕ ↦ f ((i:ℤ)-1024)*max (x-y*((i:ℤ)-1024)) 0 ^ q) (cutCount_le x y)]
  rw [Finset.sum_eq_zero (s := Finset.Ico (cutCount x y) 2049),add_zero]
  · apply Finset.sum_congr rfl
    intro i hi
    obtain hh := Finset.mem_range.mp hi
    have he := (cutCount_mem hy (hh.trans_le (cutCount_le x y))).mp hh
    rw [mul_comm] at he
    rw [max_eq_left (by omega)]
  · intro i hi
    obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hi
    have he := mt (cutCount_mem hy hr).mpr (not_lt.mpr hl)
    rw [mul_comm] at he
    rw [max_eq_right (by omega),zero_pow hq,mul_zero]

def baseMoment (n p : ℕ) : ℤ := ∑ i ∈ Finset.range n, diagonal ((i:ℤ)-1024)*((i:ℤ)-1024)^p

def momentPoly (q : ℕ) (x y : ℤ) (m : ℕ → ℤ) : ℤ :=
  if q=1 then Fit.evalOne x y (fun i ↦ m (1-i)) else Fit.evalFive x y (fun i ↦ m (5-i))

theorem cut_moment_poly {q : ℕ} (hq : q=1 ∨ q=5) (x : ℤ) {y : ℤ} (hy : 0 < y) :
    momentPoly q x y (baseMoment (cutCount x y)) = ∑ k ∈ offsets, diagonal k*max (x-y*k) 0 ^ q := by
  rw [cut_power (by omega : q ≠ 0) _ hy]
  rcases hq with rfl | rfl
  · simp only [momentPoly,ite_true,Fit.evalOne,baseMoment,Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    norm_num
    ring
  · simp only [momentPoly,OfNat.ofNat_ne_one,ite_false,Fit.evalFive,baseMoment,Finset.sum_mul,
      ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    norm_num
    ring

end KernelCert
end AquilaSpline
