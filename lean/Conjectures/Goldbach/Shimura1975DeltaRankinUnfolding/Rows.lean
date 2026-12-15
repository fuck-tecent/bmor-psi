import Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding.Theta
import Conjectures.Goldbach.Shimura1975DeltaRankinUnfolding.Geometry

noncomputable section
namespace DeltaRankin
open Complex DRMeasure
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
open scoped UpperHalfPlane MatrixGroups

def row (r : CosetIdx) := (gamma0CuspRow 1 1 r).val

lemma rpos (r : CosetIdx) : 0 < (row r).1 ∨ (row r).1 = 0 ∧ (row r).2 = 1 :=
  (gamma0CuspRow 1 1 r).property.2.2

lemma rgcd (r : CosetIdx) : Int.gcd (row r).1 (row r).2 = 1 :=
  Int.isCoprime_iff_gcd_eq_one.mp (gamma0CuspRow 1 1 r).property.2.1.symm

def signN (n : ℕ) (b : Bool) : ℤ := if b then (n:ℤ)+1 else -((n:ℤ)+1)
def vec (v : CosetIdx × ℕ × Bool) : ℤ × ℤ :=
  (signN v.2.1 v.2.2 * (row v.1).1, signN v.2.1 v.2.2 * (row v.1).2)

lemma vg (r : CosetIdx) (n : ℕ) (b : Bool) :
    Int.gcd (vec (r,n,b)).1 (vec (r,n,b)).2 = n+1 := by
  simp only [vec, Int.gcd_mul_left, rgcd, mul_one]
  cases b <;> simp [signN]
 <;> omega
lemma vinj : Function.Injective vec := by
  rintro ⟨r,n,b⟩ ⟨q,m,c⟩ h
  have hn := vg r n b
  rw [h,vg] at hn
  obtain rfl : n=m := by omega
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp only [vec] at hx hy
  have hn0 : (n:ℤ)+1 ≠ 0 := by omega
  have hr := rpos r
  have hq := rpos q
  have hb : b = c := by
    cases b <;> cases c <;> try rfl
    all_goals
      simp only [signN, Bool.false_eq_true, ↓reduceIte,neg_mul] at hx hy
      have he : (row r).1 = -(row q).1 := by
        apply mul_left_cancel₀ hn0
        rw [mul_neg]
        omega
      have he' : (row r).2 = -(row q).2 := by
        apply mul_left_cancel₀ hn0
        rw [mul_neg]
        omega
      omega
  subst c
  have hs : signN n b ≠ 0 := by cases b <;> simp [signN] <;> omega
  have he : row r = row q := Prod.ext (mul_left_cancel₀ hs hx) (mul_left_cancel₀ hs hy)
  have hrq := (gamma0_cusp_row_bijective 1 1).1 (Subtype.ext he)
  rw [hrq]

lemma repr (x y : ℤ) (h : Int.gcd x y = 1) :
    ∃ r : CosetIdx, ∃ b : Bool, (if b then x else -x,if b then y else -y) = row r := by
  have hh : x = 0 → y = 1 ∨ y = -1 := by
    intro hx
    simp [hx] at h
    omega
  by_cases hp : 0 < x ∨ x = 0 ∧ y = 1
  · obtain ⟨r,hr⟩ := (gamma0_cusp_row_bijective 1 1).2
      ⟨(x,y),by simp, (Int.isCoprime_iff_gcd_eq_one.mpr h).symm,hp⟩
    exact ⟨r,true,(congrArg Subtype.val hr).symm⟩
  · have hm : 0 < -x ∨ -x = 0 ∧ -y = 1 := by omega
    obtain ⟨r,hr⟩ := (gamma0_cusp_row_bijective 1 1).2
      ⟨(-x,-y),by simp, (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using h :
        Int.gcd (-x) (-y) = 1)).symm,hm⟩
    exact ⟨r,false,(congrArg Subtype.val hr).symm⟩

lemma vsurj (w : ℤ × ℤ) (hw : w ≠ 0) : w ∈ Set.range vec := by
  obtain ⟨x,y⟩ := w
  have hg : 0 < Int.gcd x y := Nat.pos_of_ne_zero (fun h => hw (Prod.ext
    (Int.gcd_eq_zero_iff.mp h).1 (Int.gcd_eq_zero_iff.mp h).2))
  obtain ⟨r,b,hb⟩ := repr _ _ (Int.gcd_div_gcd_div_gcd hg)
  refine ⟨(r, Int.gcd x y - 1, b), ?_⟩
  have h1 := Int.ediv_mul_cancel (Int.gcd_dvd_left x y)
  have h2 := Int.ediv_mul_cancel (Int.gcd_dvd_right x y)
  have he : ((Int.gcd x y - 1 : ℕ) : ℤ)+1 = Int.gcd x y := by omega
  cases b <;> simp [vec,← hb,signN,he, mul_comm (↑(Int.gcd x y) : ℤ), h1,h2]

lemma rim (r : CosetIdx) (z : ℍ) : (r.out⁻¹ • z).im =
    z.im / ‖((row r).1:ℂ)*z + (row r).2‖^2 := by
  have h := gamma0_cusp_representative_smul 1 1 r z
  rw [one_smul] at h
  rw [← h, ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply, normSq_eq_norm_sq]
  rfl

lemma vQ (z : ℍ) (r : CosetIdx) (n : ℕ) (b : Bool) :
    Q z (vec (r,n,b)) = ((n:ℝ)+1)^2 / (r.out⁻¹ • z).im := by
  rw [rim, Q]
  simp only [vec,Int.cast_mul, mul_assoc, ← mul_add, norm_mul, mul_pow]
  have he : ‖(signN n b:ℂ)‖ = (n:ℝ)+1 := by
    rw [Complex.norm_intCast]
    cases b <;> simp only [signN,Bool.false_eq_true,↓reduceIte,Int.cast_neg,Int.cast_add,Int.cast_one,Int.cast_natCast,abs_neg,abs_of_nonneg (by positivity : (0:ℝ)≤n+1)]
  rw [he,div_div_eq_mul_div]
