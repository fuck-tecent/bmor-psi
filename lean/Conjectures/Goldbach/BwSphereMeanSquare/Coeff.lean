import Conjectures.Goldbach.BwSphereMeanSquare.Series
import Conjectures.Goldbach.BwSphereMeanSquare.Prime.TwistsFourier
import Conjectures.Goldbach.BwSphereMeanSquare.Box.Core
import Conjectures.Goldbach.BwSphereMeanSquare.Scale

namespace Sphere
open Finset SpBW MeasureTheory SpBWA
noncomputable section

def corr (I J : Finset ℕ) (v : ℕ → ℝ) (d : ℤ) : ℝ :=
  ∑ m ∈ I, ∑ n ∈ J, if (m:ℤ) + n = d then v m * v n else 0

def integrand (I J : Finset ℕ) (v : ℕ → ℝ) (d : ℤ) (y x : ℝ) : ℂ :=
  ((∑ m ∈ I, (v m : ℂ) * e (m * (x-y))) * (∑ m ∈ J, (v m : ℂ) * e (m * (x-y)))) * e (-(d:ℝ) * x)

lemma cont (I J : Finset ℕ) (v : ℕ → ℝ) (d : ℤ) (y : ℝ) :
    Continuous (integrand I J v d y) := by
  unfold integrand e
  fun_prop

def pair (v : ℕ → ℝ) (d : ℤ) (y : ℝ) (m n : ℕ) (x : ℝ) :=
  ((v m * v n : ℝ):ℂ) * e (-(((m:ℤ)+n:ℤ):ℝ)*y) * e (((((m:ℤ)+n-d):ℤ):ℝ)*x)

lemma pair_expand (I J : Finset ℕ) (v : ℕ → ℝ) (d : ℤ) (y x : ℝ) :
    integrand I J v d y x = ∑ m ∈ I, ∑ n ∈ J, pair v d y m n x := by
  rw [integrand,sum_mul_sum]
  simp only [sum_mul]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  unfold pair
  push_cast
  have he : (m:ℝ)*(x-y) + n*(x-y) + -(d:ℝ)*x =
      -((m:ℝ)+n)*y + ((m:ℝ)+n-d)*x := by ring
  have h := congrArg e he
  simp only [e_add] at h
  linear_combination (v m:ℂ) * (v n:ℂ) * h

lemma integral_corr (I J : Finset ℕ) (v : ℕ → ℝ) (d : ℤ) (y : ℝ) :
    (∫ x in Set.Icc (0:ℝ) 1, integrand I J v d y x) = (corr I J v d : ℂ) * e (-(d:ℝ)*y) := by
  have hp (m n : ℕ) : Continuous (pair v d y m n) := by unfold pair e; fun_prop
  have hs (m : ℕ) : Continuous (fun x => ∑ n ∈ J, pair v d y m n x) :=
    continuous_finsetSum _ fun n _ => hp m n
  simp_rw [pair_expand]
  rw [integral_finsetSum I (fun m _ => (hs m).integrableOn_Icc),corr,Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [integral_finsetSum J (fun n _ => (hp m n).integrableOn_Icc),Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun n _ => ?_
  unfold pair
  rw [integral_const_mul, SpBWA.Freq.ortho]
  simp only [sub_eq_zero]
  by_cases he : (m:ℤ)+n = d <;> simp [he]

def band (I J : Finset ℕ) (d : ℤ) (q : ℕ) (x : ℝ) : ℂ :=
  ((c q ^ 2 : ℝ):ℂ) * ∑ a ∈ R q, integrand I J (fun _ => 1) d ((a:ℝ)/q) x

lemma cont_band (I J : Finset ℕ) (d : ℤ) (q : ℕ) : Continuous (band I J d q) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ => cont ..)

lemma integral_band (I J : Finset ℕ) (d : ℤ) (q : ℕ) :
    (∫ x in Set.Icc (0:ℝ) 1, band I J d q x) =
    (corr I J (fun _ => 1) d:ℂ) * (((c q ^ 2 : ℝ):ℂ) * ∑ a ∈ R q, e (-(d:ℝ)*((a:ℝ)/q))) := by
  unfold band
  rw [integral_const_mul, integral_finsetSum (R q) (fun a _ =>
    (cont I J (fun _ => 1) d ((a:ℝ)/q)).integrableOn_Icc)]
  simp_rw [integral_corr, ← mul_sum]
  ring

def diff (H : ℝ) (I J : F) (x : ℝ) := (H:ℂ)⁻¹ * (P I x * P J x - M H I J x)
def matchP (m : ℕ) (I J : F) := I.filter (fun p => p ≤ m ∧ m-p ∈ J)
def wt (m p : ℕ) := w p * w (m-p)
def mass (m : ℕ) (T : F) := ∑ p ∈ T, wt m p
lemma wt0 (m p : ℕ) : 0 ≤ wt m p := mul_nonneg (SpBWA.Freq.weight_nonneg _) (SpBWA.Freq.weight_nonneg _)
lemma mass_mono (m : ℕ) {T U : F} (h : T ⊆ U) : mass m T ≤ mass m U :=
  sum_le_sum_of_subset_of_nonneg h (by intros; apply wt0)

lemma expand_diff (H : ℝ) (I J : F) (d : ℤ) (x : ℝ) :
    diff H I J x * e (-((d:ℝ)*x)) = (H:ℂ)⁻¹ * (integrand I J w d 0 x -
      ∑ q ∈ Icc 1 (Q H), band I J d q x) := by
  simp only [diff, M, Block.primeExpand,V,band,integrand,sub_zero,Complex.ofReal_one,
    one_mul,neg_mul]
  rw [mul_assoc,sub_mul,sum_mul (Icc 1 (Q H))]
  congr 2
  apply sum_congr rfl
  intro q _
  rw [mul_assoc,sum_mul (R q)]

lemma corr_eq (m : ℕ) (I J : F) (v : ℕ → ℝ) :
    corr I J v m = ∑ p ∈ matchP m I J, v p * v (m-p) := by
  rw [corr,matchP,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  split
  next h =>
    rw [sum_eq_single_of_mem (m-p) h.2]
    · exact ite_eq_left (by omega)
    · intro q _ hne; exact ite_eq_right (by omega)
  next h =>
    apply sum_eq_zero
    intro q hq
    exact ite_eq_right fun hp => h ⟨by omega,by rwa [show m-p=q by omega]⟩

lemma cf_eq (H : ℝ) (m : ℕ) (I J : F) :
    SpBox.cf (diff H I J) m =
    (((H⁻¹ * (mass m (matchP m I J) - ((matchP m I J).card:ℝ) *
      GoldbachDensity.truncatedSingular m (Q H))) : ℝ) : ℂ) := by
  have hs : Continuous (fun x => ∑ q ∈ Icc 1 (Q H), band I J m q x) :=
    continuous_finsetSum _ fun _ _ => cont_band ..
  unfold SpBox.cf SpBox.μ SpBox.U
  simp_rw [expand_diff]
  rw [integral_const_mul,integral_sub (cont I J w m 0).integrableOn_Icc hs.integrableOn_Icc,
    integral_corr,mul_zero,show e 0 = 1 by simp [e],mul_one,
    integral_finsetSum _ (fun q _ => (cont_band I J m q).integrableOn_Icc)]
  simp_rw [integral_band, ← mul_sum]
  rw [corr_eq,corr_eq]
  simp only [mass,wt,sum_const,nsmul_eq_mul,mul_one,Complex.ofReal_mul,
    Complex.ofReal_sub,Complex.ofReal_inv,← ram_sum]
  rfl
end
end Sphere
