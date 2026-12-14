import Mathlib
import Conjectures.Goldbach.Ogp14Tight.Estimate
import Conjectures.Goldbach.Ogp14Tight.Tail

open scoped Classical
open Filter Topology Finset FiniteLevel SieveBalance SieveIndex IdealCount Artin
open OAI.NumberTheory.Transcendence Arith Local
open Artin.DivisionAux
noncomputable section
namespace Tight

variable {r : ℕ} {W : WeierstrassCurve ℤ} (P : Fin r → (Curve W).Point)

def wtOrd (d : ℕ) := Real.log d / (d:ℝ)
lemma wpos {d : ℕ} (h : 1 ≤ d) : 0 ≤ wtOrd d :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast h)) (by positivity)

def part (p k : ℕ) := ∑ d ∈ Icc 1 k, wtOrd d * mass P p d
def score (p : ℕ) := part P p (index P p)

lemma score_nonneg (p : ℕ) : 0 ≤ score P p :=
  sum_nonneg fun d h => mul_nonneg (wpos (mem_Icc.mp h).1) (nonneg P p d)

lemma truncate {X Z : ℝ} (hx : 1 ≤ X) (hz : 1 ≤ Z) :
    |total (score P) X - total (fun p => part P p ⌊Z⌋₊) X| ≤
      Real.log (3*X) * upper P X Z := by
  have hx0 := zero_lt_one.trans_le hx
  have hz0 := zero_lt_one.trans_le hz
  have hl := Real.log_nonneg (show 1 ≤ 3*X by linarith)
  unfold upper total
  rw [← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun p hp => ?_)
  unfold score part
  split
  · rename_i h
    have hi : ⌊Z⌋₊ ≤ index P p := (Nat.floor_le_floor h.le).trans_eq (Nat.floor_natCast _)
    have sub : Icc 1 ⌊Z⌋₊ ⊆ Icc 1 (index P p) := Icc_subset_Icc_right hi
    rw [← sum_sdiff_eq_sub sub,abs_of_nonneg (sum_nonneg fun d hd =>
      mul_nonneg (wpos (mem_Icc.mp (mem_sdiff.mp hd).1).1) (nonneg P p d))]
    calc
      _ ≤ ∑ d ∈ Icc 1 (index P p) \ Icc 1 ⌊Z⌋₊, Real.log (3*X) / Z * mass P p d := by
        apply sum_le_sum
        intro d hd
        obtain ⟨hs,ht⟩ := mem_sdiff.mp hd
        obtain ⟨h1,h2⟩ := mem_Icc.mp hs
        have h3 := Nat.lt_of_not_ge (fun e => ht (mem_Icc.mpr ⟨h1,e⟩))
        have hd0 : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from h1)
        apply mul_le_mul_of_nonneg_right _ (nonneg P p d)
        have hzd : Z ≤ (d:ℝ) := (Nat.lt_floor_add_one Z).le.trans (by exact_mod_cast h3)
        exact (div_le_div_of_nonneg_right (Real.log_le_log hd0 ((Nat.cast_le.mpr h2).trans
          (bound_index P hx0.le hp))) hd0.le).trans (div_le_div_of_nonneg_left hl hz0 hzd)
      _ ≤ ∑ d ∈ Icc 1 (index P p), Real.log (3*X) / Z * mass P p d :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset (fun d _ _ =>
          mul_nonneg (by positivity) (nonneg P p d))
      _ = _ := by rw [← mul_sum,mass_sum]; ring
  · rename_i h
    have hi := Nat.le_floor (not_lt.mp h)
    rw [sum_subset (show Icc 1 (index P p) ⊆ Icc 1 ⌊Z⌋₊ from Icc_subset_Icc_right hi)
      (fun d _ hd => by rw [support P p d hd,mul_zero]),sub_self,abs_zero,mul_zero]

variable [(Rational W).IsElliptic]
def mainTerm (Z : ℝ) := ∑ d ∈ Icc 1 ⌊Z⌋₊, wtOrd d * invert (coeff P) d

lemma finite_error {X Z A : ℝ} (hx : 1 ≤ X) (hz : 1 ≤ Z) (hz' : Z ≤ 3*X)
    (ha : 0 < A)
    (h : ∀ n : ℕ, 0 < n → (n:ℝ) ≤ 3*X →
      |total (fun p => mass P p n) X - invert (coeff P) n * li X| ≤ A*(n:ℝ)^2) :
    |total (fun p => part P p ⌊Z⌋₊) X - mainTerm P Z * li X| ≤
      Real.log (3*X) * A * Z^2 := by
  have hz0 := zero_lt_one.trans_le hz
  have hl := Real.log_nonneg (show 1 ≤ 3*X by linarith)
  have he : total (fun p => part P p ⌊Z⌋₊) X =
      ∑ d ∈ Icc 1 ⌊Z⌋₊, wtOrd d * total (fun p => mass P p d) X := by
    unfold total part
    rw [sum_comm]
    simp only [mul_sum]
  rw [he,mainTerm,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans (b := ∑ _d ∈ Icc 1 ⌊Z⌋₊, Real.log (3*X)*A*Z) (sum_le_sum ?_) ?_
  · intro d hd
    obtain ⟨h1,h2⟩ := mem_Icc.mp hd
    have hd0 : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from h1)
    have hdz := (Nat.cast_le.mpr h2).trans (Nat.floor_le hz0.le)
    rw [mul_assoc,← mul_sub,abs_mul,abs_of_nonneg (wpos h1)]
    refine (mul_le_mul_of_nonneg_left (h d h1 (hdz.trans hz')) (wpos h1)).trans ?_
    calc
      _ = Real.log d * A * d := by unfold wtOrd; field_simp
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (Real.log_le_log hd0
        (hdz.trans hz')) ha.le) hdz hd0.le (by positivity)
  · rw [sum_const,nsmul_eq_mul,Nat.card_Icc, Nat.add_sub_cancel]
    refine (mul_le_mul_of_nonneg_right (Nat.floor_le hz0.le) (by positivity :
      0 ≤ Real.log (3*X)*A*Z)).trans_eq ?_
    ring
