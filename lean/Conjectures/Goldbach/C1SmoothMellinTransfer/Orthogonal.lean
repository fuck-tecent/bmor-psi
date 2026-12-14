import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Induced

open Finset Filter Topology MeasureTheory Real
open ArithmeticFunction hiding log
open scoped ArithmeticFunction
open scoped Classical
noncomputable section
namespace SmoothCOne

variable {N m q : ℕ} {w : ℝ → ℝ} {H T : ℝ}


open DirichletCharacter
variable [NeZero N]

lemma orth (p q : ℕ) :
    (∑ χ : DirichletCharacter ℂ N, χ (-(p : ZMod N)) * star (χ (q : ZMod N))) =
      if N ∣ p + q ∧ (p*q).Coprime N then (N.totient : ℂ) else 0 := by
  simp only [Nat.coprime_mul_iff_left]
  simp only [← ZMod.isUnit_iff_coprime]
  by_cases hq : IsUnit (q : ZMod N)
  · have hinv : Ring.inverse (q : ZMod N) = (q : ZMod N)⁻¹ := by
      rw [Ring.inverse_of_isUnit hq,← ZMod.inv_coe_unit,hq.unit_spec]
    have he : (q:ZMod N) = -(p:ZMod N) ↔ N ∣ p + q := by
      rw [eq_neg_iff_add_eq_zero,add_comm,← Nat.cast_add,ZMod.natCast_eq_zero_iff]
    have hh : (N ∣ p + q ∧ IsUnit (p:ZMod N) ∧ IsUnit (q:ZMod N)) ↔ (q:ZMod N) = -(p:ZMod N) := by
      refine ⟨fun h => he.mpr h.1,fun h => ⟨he.mp h,?_,hq⟩⟩
      rw [h] at hq
      simpa using hq.neg
    rw [if_congr hh rfl rfl]
    refine Eq.trans ?_ (sum_char_inv_mul_char_eq ℂ hq (-(p:ZMod N)))
    apply Finset.sum_congr rfl
    intro χ _
    rw [MulChar.star_apply',MulChar.inv_apply,hinv,mul_comm]
  · simp [hq,MulChar.map_nonunit]

def pc (a : ℕ → ℝ) (χ : DirichletCharacter ℂ N) (p : ℕ × ℕ) :=
  χ (-1) * (termC a χ p.1 * star (termC a χ p.2))

def pairWt (N : ℕ) (a : ℕ → ℝ) (p : ℕ × ℕ) :=
  if N ∣ p.1+p.2 ∧ (p.1*p.2).Coprime N then a p.1*a p.2 else 0

lemma pc_orth (a : ℕ → ℝ) (p : ℕ × ℕ) :
    (∑ χ : DirichletCharacter ℂ N, pc a χ p) = (N.totient:ℂ)*pairWt N a p := by
  calc
    _ = (∑ χ : DirichletCharacter ℂ N, χ (-(p.1 : ZMod N)) * star (χ (p.2 : ZMod N))) *
        (↑(a p.1*a p.2):ℂ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [pc,termC,termC,star_mul,Complex.star_def,Complex.conj_ofReal,
        Complex.ofReal_mul,← neg_one_mul (p.1:ZMod N),map_mul]
      ring
    _ = _ := by rw [orth,pairWt];split <;> simp only [Complex.ofReal_zero,zero_mul,mul_zero]

omit [NeZero N] in
lemma pc_sum {a : ℕ → ℝ} (ha : Summable a) (χ : DirichletCharacter ℂ N) :
    Summable (pc a χ) := by
  have hc := termC_sum ha χ
  exact (summable_mul_of_summable_norm hc.norm hc.star.norm).mul_left _

omit [NeZero N] in
lemma pc_eval {a : ℕ → ℝ} (ha : Summable a) (χ : DirichletCharacter ℂ N) :
    ∑' p, pc a χ p = χ (-1) * (transC a χ * star (transC a χ)) := by
  have hc := termC_sum ha χ
  rw [transC,tsum_star,tsum_mul_tsum_of_summable_norm hc.norm hc.star.norm,
    ← tsum_mul_left]
  rfl

lemma trans_orth_C {a : ℕ → ℝ} (ha : Summable a) :
    (∑ χ : DirichletCharacter ℂ N, χ (-1) * (transC a χ * star (transC a χ))) =
      (N.totient:ℂ)*(∑' p, pairWt N a p:ℝ) := by
  have hi := Summable.tsum_finsetSum (s:=univ) (f:=pc a (N:=N))
    (fun χ _ => pc_sum ha χ)
  simp_rw [pc_eval ha,pc_orth] at hi
  rw [tsum_mul_left,← Complex.ofReal_tsum] at hi
  exact hi.symm

def parity (χ : DirichletCharacter ℂ N) := (χ (-1 : ZMod N)).re

lemma trans_orth {a : ℕ → ℝ} (ha : Summable a) :
    (∑ χ : DirichletCharacter ℂ N, parity χ * ‖transC a χ‖^2) =
      (N.totient:ℝ)*(∑' p, pairWt N a p) := by
  have h := congrArg Complex.re (trans_orth_C (N:=N) ha)
  simp only [Complex.re_sum,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,mul_zero,sub_zero] at h
  exact h

end SmoothCOne
