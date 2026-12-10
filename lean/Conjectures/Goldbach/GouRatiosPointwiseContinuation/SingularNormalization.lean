import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.OddEulerProduct
open scoped Topology
open Complex Set Filter ArithmeticFunction
open GouOddCoefficient GouOddEulerProduct
namespace GouSingularNormalization
noncomputable section

def baseR (q p:ℕ) : ℝ := if p.Prime ∧ 2<p ∧ ¬p∣q then 1-1/((p:ℝ)-1)^2 else 1
def sigmaLocal (h p:ℕ) : ℝ := if p∣h then (p:ℝ)/((p:ℝ)-1) else (p:ℝ)*((p:ℝ)-2)/((p:ℝ)-1)^2
def oddLocal (q h p:ℕ) : ℝ := if p.Prime ∧ 2<p ∧ ¬p∣q then sigmaLocal h p else 1
def localFactor (q h p:ℕ) : ℝ := if p.Prime ∧ ¬p∣q then sigmaLocal h p else 1
def Sq (q h:ℕ) : ℝ := ∏'p:ℕ,localFactor q h p
def twoFactor (q h:ℕ) : ℝ := if 2∣q then 1 else if 2∣h then 2 else 0

theorem base_cast (q p:ℕ) : (baseR q p:ℂ)=base q p := by
  unfold baseR base
  split_ifs <;> push_cast <;> rfl

theorem baseR_multipliable (q:ℕ) : Multipliable (baseR q) := by
  have hs:Summable (fun p:ℕ=>4*(p:ℝ)^(-2:ℝ)):=
    (Real.summable_nat_rpow.mpr (by norm_num : (-2:ℝ)< -1)).mul_left 4
  have hn:Summable (fun p=>‖baseR q p-1‖):=by
    apply hs.of_nonneg_of_le (fun _=>norm_nonneg _)
    intro p
    have hh:=base_bound q p
    rw [← base_cast,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real] at hh
    exact hh
  simpa using multipliable_one_add_of_summable hn

theorem constant_cast (q:ℕ) : (((∏'p:ℕ,baseR q p):ℝ):ℂ)=constant q := by
  have hh:HasProd (base q) (((∏'p:ℕ,baseR q p):ℝ):ℂ):=by
    simpa only [Function.comp_def,Complex.ofRealHom_eq_coe,base_cast] using!
      (baseR_multipliable q).hasProd.map Complex.ofRealHom Complex.continuous_ofReal
  exact hh.tprod_eq.symm

theorem local_normalization (q h p:ℕ) (hh:0<h) :
    oddLocal q h p=baseR q p*(if p∈h.primeFactors then ratio q p else 1) := by
  unfold oddLocal baseR ratio
  by_cases hp:p.Prime ∧ 2<p ∧ ¬p∣q
  · simp only [hp.1,hp.2.1,hp.2.2,true_and,not_false_eq_true,ite_true]
    have hpR:(3:ℝ) ≤ p:=by exact_mod_cast hp.2.1
    by_cases hph:p∣h
    · have hmem:p∈h.primeFactors:=Nat.mem_primeFactors.mpr ⟨hp.1,hph,hh.ne'⟩
      simp only [hmem,ite_true,sigmaLocal,hph]
      field_simp [show (p:ℝ)-1≠0 by linarith,show (p:ℝ)-2≠0 by linarith]
      ring
    · have hmem:p∉h.primeFactors:=fun hm=>hph (Nat.dvd_of_mem_primeFactors hm)
      simp only [hmem,ite_false,sigmaLocal,hph,mul_one]
      field_simp [show (p:ℝ)-1≠0 by linarith,show (p:ℝ)-2≠0 by linarith]
      ring
  · simp [hp]

theorem odd_local_hasProd (q h:ℕ) (hh:0<h) :
    HasProd (oddLocal q h) ((∏'p:ℕ,baseR q p)*∏p∈h.primeFactors,ratio q p) := by
  have hg:HasProd (fun p:ℕ=>if p∈h.primeFactors then ratio q p else 1)
      (∏p∈h.primeFactors,ratio q p):=by
    convert hasProd_prod_of_ne_finset_one (s:=h.primeFactors)
      (f:=fun p:ℕ=>if p∈h.primeFactors then ratio q p else 1) (fun p hp=>by simp [hp]) using 1
    · exact Finset.prod_congr rfl (fun p hp=>by simp [hp])
    · infer_instance
  exact ((baseR_multipliable q).hasProd.mul hg).congr_fun (fun p=>local_normalization q h p hh)

theorem local_decomposition (q h p:ℕ) :
    localFactor q h p=oddLocal q h p*(if p=2 then twoFactor q h else 1) := by
  by_cases hp2:p=2
  · subst p
    unfold localFactor oddLocal twoFactor sigmaLocal
    by_cases hq:2∣q <;> by_cases hh:2∣h <;> norm_num [hq,hh]
  · by_cases hp:p.Prime
    · have hgt:2<p:=lt_of_le_of_ne hp.two_le (Ne.symm hp2)
      simp [localFactor,oddLocal,hp,hgt,hp2]
    · simp [localFactor,oddLocal,hp,hp2]

theorem Sq_eq (q h:ℕ) (hh:0<h) : (Sq q h:ℂ)=constant q*coeff q h*(twoFactor q h:ℂ) := by
  have hprod:HasProd (localFactor q h)
      (((∏'p:ℕ,baseR q p)*∏p∈h.primeFactors,ratio q p)*twoFactor q h):=
    ((odd_local_hasProd q h hh).mul (hasProd_ite_eq (2:ℕ) (twoFactor q h))).congr_fun (local_decomposition q h)
  rw [Sq,hprod.tprod_eq]
  push_cast
  rw [constant_cast,coeff,ArithmeticFunction.prodPrimeFactors_apply hh.ne']

end
end GouSingularNormalization
