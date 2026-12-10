import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.OddCoefficient
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.EulerGlobalBound
open scoped Topology
open Complex Set Filter ArithmeticFunction
open GouOddCoefficient GouEulerKernel GouEulerContinuation
namespace GouOddEulerProduct
noncomputable section

def base (q p:ℕ) : ℂ := if p.Prime ∧ 2<p ∧ ¬p∣q then 1-1/((p:ℂ)-1)^2 else 1
def constant (q:ℕ) : ℂ := ∏'p:ℕ,base q p
def oddFactor (q p:ℕ) (z:ℂ) : ℂ := if p=2 then 1 else F q p z
def oddProduct (q:ℕ) (z:ℂ) : ℂ := ∏'p:ℕ,oddFactor q p z

theorem base_bound (q p:ℕ) : ‖base q p-1‖ ≤ 4*(p:ℝ)^(-2:ℝ) := by
  unfold base
  split_ifs with hp
  · have hpR:(3:ℝ) ≤ p:=by exact_mod_cast hp.2.1
    rw [sub_sub_cancel_left,norm_neg,norm_div,norm_one,norm_pow]
    have he:‖(p:ℂ)-1‖=(p:ℝ)-1:=by
      rw [← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    rw [he,Real.rpow_neg (by positivity : 0 ≤ (p:ℝ)),Real.rpow_two]
    apply (div_le_iff₀ (sq_pos_of_pos (by linarith : 0<(p:ℝ)-1))).mpr
    have hp0:0<(p:ℝ)^2:=by positivity
    rw [← div_eq_mul_inv,div_mul_eq_mul_div]
    apply (le_div_iff₀ hp0).mpr
    nlinarith
  · simp only [sub_self,norm_zero]
    positivity

theorem base_multipliable (q:ℕ) : Multipliable (base q) := by
  have hs:Summable (fun p:ℕ=>4*(p:ℝ)^(-2:ℝ)):=
    (Real.summable_nat_rpow.mpr (by norm_num : (-2:ℝ)< -1)).mul_left 4
  have hn:Summable (fun p=>‖base q p-1‖):=hs.of_nonneg_of_le (fun _=>norm_nonneg _) (base_bound q)
  simpa using multipliable_one_add_of_summable hn

theorem odd_multipliable (q:ℕ) {z:ℂ} (hz:0<z.re) : Multipliable (fun p=>oddFactor q p z) := by
  have hs:Summable (fun p:ℕ=>4*((p:ℝ)^(-1-z.re)+(p:ℝ)^(-2:ℝ))):=
    ((Real.summable_nat_rpow.mpr (by linarith : -1-z.re< -1)).add
      (Real.summable_nat_rpow.mpr (by norm_num : (-2:ℝ)< -1))).mul_left 4
  have hn:Summable (fun p=>‖oddFactor q p z-1‖):=by
    apply hs.of_nonneg_of_le (fun _=>norm_nonneg _)
    intro p
    unfold oddFactor
    split_ifs with hp
    · simp only [sub_self,norm_zero]; positivity
    · exact F_bound q p hz le_rfl
  simpa using multipliable_one_add_of_summable hn

theorem local_factor (q p:ℕ) (z:ℂ) :
    oddFactor q p z=base q p*(1+((ratio q p:ℂ)-1)*(p:ℂ)^(-z)) := by
  by_cases hp2:p=2
  · subst p
    simp [oddFactor,base,ratio]
  by_cases hp:p.Prime ∧ ¬p∣q
  · have hgt:2<p:=lt_of_le_of_ne hp.1.two_le (Ne.symm hp2)
    have hp0:(p:ℂ)≠0:=by exact_mod_cast hp.1.ne_zero
    have hp1:(p:ℂ)-1≠0:=by exact_mod_cast (show (p:ℤ)-1≠0 by have hh:=hp.1.two_le; omega)
    have hp2c:(p:ℂ)-2≠0:=by exact_mod_cast (show (p:ℤ)-2≠0 by omega)
    simp only [oddFactor,hp2,ite_false,base,ratio,hp.1,hgt,hp.2,and_self,not_false_eq_true,ite_true,F]
    push_cast
    rw [show (-1:ℂ)-z=(-1)+(-z) by ring,Complex.cpow_add _ _ hp0,Complex.cpow_neg_one]
    field_simp
    ring
  · have hh:¬(p.Prime ∧ 2<p ∧ ¬p∣q):=fun h=>hp ⟨h.1,h.2.2⟩
    simp [oddFactor,hp2,F,hp,base,ratio,hh]

theorem product_identity (q:ℕ) {z:ℂ} (hz:1<z.re) :
    constant q*LSeries (coeff q) z=riemannZeta z*oddProduct q z := by
  have hb:HasProd (fun p:Nat.Primes=>base q p) (constant q):=by
    change HasProd (base q ∘ Subtype.val (p:=(·∈{p:ℕ|p.Prime}))) (constant q)
    rw [hasProd_subtype_iff_mulIndicator]
    convert (base_multipliable q).hasProd using 1 <;> try rfl
    funext p
    by_cases hp:p.Prime <;> simp [Set.mulIndicator_apply,hp,base]
  have hf:HasProd (fun p:Nat.Primes=>oddFactor q p z) (oddProduct q z):=by
    change HasProd ((fun p=>oddFactor q p z) ∘ Subtype.val (p:=(·∈{p:ℕ|p.Prime}))) (oddProduct q z)
    rw [hasProd_subtype_iff_mulIndicator]
    convert (odd_multipliable q (by linarith)).hasProd using 1 <;> try rfl
    funext p
    by_cases hp:p.Prime
    · simp [Set.mulIndicator_apply,hp]
    · have hp2:p≠2:=by intro h; exact hp (h ▸ Nat.prime_two)
      simp [Set.mulIndicator_apply,hp,oddFactor,hp2,F]
  have hleft:=hb.mul (euler_product q hz)
  have hright:HasProd (fun p:Nat.Primes=>(1-(p:ℂ)^(-z))⁻¹*oddFactor q p z)
      (riemannZeta z*oddProduct q z):=(riemannZeta_eulerProduct_hasProd hz).mul hf
  apply hleft.unique
  apply hright.congr_fun
  intro p
  rw [local_factor]
  ring

end
end GouOddEulerProduct
