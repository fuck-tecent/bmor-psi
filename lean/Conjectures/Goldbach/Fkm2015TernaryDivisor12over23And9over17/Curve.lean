import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.PositiveStages
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.ShiftCore
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.TeichParams

/-!
The two parameter curves in positive coordinates. Both take values on the
large disk of radius p^(1/16). The small disk and its Frobenius image sit
inside it, and the largest degree five stays within the division radius.
-/

noncomputable section
namespace Dwork.FKM
open Birch

abbrev ParamPt (p : ℕ) [Fact p.Prime] := {t : ℂ_[p] // ‖t‖ ≤ (rb p).1}

structure Curve (p : ℕ) [Fact p.Prime] (large : Bool) where
  a : ℂ_[p]
  b : ℂ_[p]
  l : ℂ_[p]
  na : ‖a‖ = 1
  nb : ‖b‖ = 1
  nl : ‖l‖ = 1
  ha : a ^ p = a
  hb : b ^ p = b
  hl : l ^ p = l
  small : large = false → b = 1
  big : large = true → ‖1 - l‖ = 1

namespace Curve

variable {p : ℕ} [Fact p.Prime] {large : Bool}

def ofTeich {a b c : ZMod p} (ha : a ≠ 0) (hc : c ≠ 0) (hab : c ≠ a*b)
    (hb : large = true ↔ b ≠ 0) : Curve p large :=
  let h := teich_props ha hc hab hb
  ⟨teichA a, teichB large b, teichL large a b c, h.1, h.2.1, h.2.2.1, h.2.2.2.1,
   h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2, h.2.2.2.2.2.2.1⟩

private theorem scale_norm {c : ℂ_[p]} (hc : ‖c‖ = 1) {n : ℕ} (hn : n ≤ 5)
    (t : ParamPt p) : ‖c * t.val ^ n‖ ≤ rad p ^ 2 := by
  rw [norm_mul, hc, one_mul, norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) t.property _).trans ?_
  refine (pow_le_pow_right₀ (rb_gt p).le hn).trans ?_
  rw [rb_val, rad, ← Real.rpow_mul_natCast (by positivity : 0 ≤ (p:ℝ)),
    ← Real.rpow_mul_natCast (by positivity : 0 ≤ (p:ℝ))]
  exact Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (by norm_num)

private theorem scale_poly (c : ℂ_[p]) (n : ℕ) :
    ∃ F : Polynomial ℂ_[p], ∀ t : ParamPt p, c * t.val ^ n = F.eval t.val :=
  ⟨Polynomial.C c * Polynomial.X ^ n, fun t => by simp⟩

def par (A : Curve p large) : Params large (Subtype.val : ParamPt p → ℂ_[p]) where
  a t := A.a * t.val ^ (r large)
  b t := A.b * t.val ^ (if large then s large else 0)
  l t := A.l * t.val ^ (if large then 0 else s large)
  ap := scale_poly _ _
  bp := scale_poly _ _
  lp := scale_poly _ _
  ha := scale_norm A.na (by cases large <;> decide)
  hb := scale_norm A.nb (by cases large <;> decide)
  hl := scale_norm A.nl (by cases large <;> decide)
  small h t := by simp [h, A.small h]
  big h := ⟨A.l, A.nl, A.big h, fun t => by simp [h]⟩

def point (z : ℂ_[p]) (hz : ‖z‖ ≤ (rc p).1) : ParamPt p :=
  ⟨z, hz.trans (le_self_pow₀ (rc_gt p).le (Fact.out : p.Prime).ne_zero)⟩

def next (z : ℂ_[p]) (hz : ‖z‖ ≤ (rc p).1) : ParamPt p :=
  ⟨z ^ p, by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hz _⟩

def op (A : Curve p large) (hp : 101 < p) (z : ℂ_[p]) (hz : ‖z‖ ≤ (rc p).1) : EndW p :=
  Shift.T p hp large false false false (A.par.a (point z hz)) (A.par.b (point z hz))
    (A.par.l (point z hz))

lemma a_pow (A : Curve p large) (z : ℂ_[p]) (hz : ‖z‖ ≤ (rc p).1) :
    A.par.a (point z hz) ^ p = A.par.a (next z hz) := by
  simp only [par, point, next, mul_pow, A.ha, ← pow_mul, mul_comm (r large) p]

lemma b_pow (A : Curve p large) (z : ℂ_[p]) (hz : ‖z‖ ≤ (rc p).1) :
    A.par.b (point z hz) ^ p = A.par.b (next z hz) := by
  simp only [par, point, next, mul_pow, A.hb, ← pow_mul, mul_comm (if large then s large else 0) p]

lemma l_pow (A : Curve p large) (z : ℂ_[p]) (hz : ‖z‖ ≤ (rc p).1) :
    A.par.l (point z hz) ^ p = A.par.l (next z hz) := by
  simp only [par, point, next, mul_pow, A.hl, ← pow_mul, mul_comm (if large then 0 else s large) p]

end Curve
end Dwork.FKM
