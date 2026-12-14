import Conjectures.Goldbach.Ff17MeanSquare.Pointwise
open Polynomial FqMonicThree.TracePolynomial FqMonicThree.RayApprox FqMonicThree.Jet
open scoped BigOperators Classical
namespace FfBinary
noncomputable section

def series (n : ℕ) (H : F) := pairSeries H (centrePrimes K (n/2)) (n/2)
def gap (n m : ℕ) (H : F) := Reps n m H - (2:ℝ)^m * series n H
def delta (ψ : AddChar K ℂ) (n m : ℕ) (a : V n) :=
  B ψ n n a * B ψ n m a - M ψ n n a * M ψ n m a

theorem lower (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (n m : ℕ) (hm : m ≤ n)
    (A : Finset F) (hA : ∀ H ∈ A, Ok n m H) :
    (2:ℝ)^n * (∑ H ∈ A, gap n m H ^ 2) ≤ ∑ a, ‖delta ψ n m a‖^2 := by
  let u := delta ψ n m
  have hi : Set.InjOn (lowerCoeffs (K:=K) n) ↑A :=
    lowerCoeffs_injOn_of_high fun _ hp _ hq k hk =>
      (aligned (hA _ hp) hm k hk).trans (aligned (hA _ hq) hm k hk).symm
  have eq (H : F) (h : H ∈ A) :
      invT ψ u (lowerCoeffs n H) = (2:ℂ)^n * (gap n m H : ℂ) := by
    have e := congrArg₂ (fun x y : ℂ => x-y) (reps_inv ψ hψ hm (hA H h))
      (main_inv ψ hψ hm (hA H h))
    unfold gap series
    push_cast
    simp only [invT,←Finset.sum_sub_distrib,←mul_sub] at e
    simpa only [u,delta,invT,sub_mul,Finset.sum_sub_distrib,mul_sub] using e
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^n by positivity)
  rw [←energy ψ hψ,←mul_assoc,←sq,Finset.mul_sum]
  calc
    _ = ∑ H ∈ A, ‖invT ψ u (lowerCoeffs n H)‖^2 := by
      apply Finset.sum_congr rfl;intro H hH
      rw [eq H hH,norm_mul,mul_pow,norm_pow,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    _ = ∑ x ∈ A.image (lowerCoeffs n), ‖invT ψ u x‖^2 := by rw [Finset.sum_image hi]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)

def constB := 100 * (1 + Real.exp 4)

theorem combine (n m : ℕ) (hn : 0<n) (hm : m≤n) :
    2*(err n n ^ 2 * ((2:ℝ)^n * (m * (2:ℝ)^m)) +
      err n m ^ 2 * (((2:ℝ)^n)^2 * (((n/2+1:ℕ):ℝ) * Real.exp 4))) ≤
    (2:ℝ)^n * (constB * (n:ℝ)^3 * (2:ℝ)^(m+3*n/2)) := by
  have e (l : ℕ) : err n l ^ 2 = (5*(n:ℝ))^2 * ((2:ℝ)^l * 2^(n-n/2)) := by
    rw [err,mul_pow,Real.sq_sqrt (by positivity)]
  rw [e,e]
  have hm' : (m:ℝ) ≤ n := by exact_mod_cast hm
  have hh : ((n/2+1:ℕ):ℝ) ≤ n := by exact_mod_cast (show n/2+1 ≤ n by omega)
  have hh' : (2:ℝ)^n * 2^(n-n/2) ≤ 2*2^(3*n/2) := by
    rw [←pow_add,←pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ ≤ 2*((5*(n:ℝ))^2 * (2^n * 2^(n-n/2)) * (2^n * (n*2^m)) +
      (5*(n:ℝ))^2 * (2^m * 2^(n-n/2)) * ((2^n)^2 * (n*Real.exp 4))) := by gcongr
    _ = (2:ℝ)^n * (50*(1+Real.exp 4)*(n:ℝ)^3*2^m) * (2^n * 2^(n-n/2)) := by ring
    _ ≤ (2:ℝ)^n * (50*(1+Real.exp 4)*(n:ℝ)^3*2^m) * (2*2^(3*n/2)) :=
      mul_le_mul_of_nonneg_left hh' (by positivity)
    _ = _ := by rw [pow_add];unfold constB;ring

theorem meanSquare (hr : HasMixedRootBound K) (n m : ℕ) (hn : 0<n) (hm : 0<m) (hle : m≤n)
    (A : Finset F) (hA : ∀ H ∈ A, Ok n m H) :
    (∑ H ∈ A, gap n m H ^ 2) ≤ constB * (n:ℝ)^3 * (2:ℝ)^(m+3*n/2) := by
  obtain ⟨ψ,hψ⟩ := exists_nontrivial_baseChar K
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^n by positivity)
  apply (lower ψ hψ n m hle A hA).trans
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun a _ => product_bound ψ hr hψ hle hm a)).trans
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  apply le_trans _ (combine n m hn hle)
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (bEnergy ψ hψ n m hle) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (mEnergy ψ hψ n) (sq_nonneg _))) (by norm_num)

theorem link (n : ℕ) (P : Finset F)
    (hp : ∀ p, p ∈ P ↔ Irreducible p ∧ p.natDegree ≤ n/2) :
    P = centrePrimes K (n/2) := by
  ext p;rw [hp,mem_centrePrimes_iff]
  exact ⟨fun h => ⟨monicK h.1.ne_zero,h⟩,fun h => h.2⟩
end
end FfBinary
