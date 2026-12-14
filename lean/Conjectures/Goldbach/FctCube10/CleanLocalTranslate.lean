import Conjectures.Goldbach.FctCube10.CleanLocalParity
import Mathlib.Algebra.Polynomial.Eval.Algebra
import Mathlib.Algebra.Polynomial.Eval.Defs
noncomputable section
namespace Cube10Local
open Polynomial
variable {E Γ K : Type*} [Field K] [Field E] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation E Γ) (ι : K →+* E) (θ : E)

def shift : K[X] →+* E[X] := eval₂RingHom (C.comp ι) (X + C θ)

lemma shift_apply (f : K[X]) : shift ι θ f = (f.map ι).comp (X+C θ) := by
  change (eval₂ (C.comp ι) (X+C θ) f) = eval₂ C (X+C θ) (f.map ι)
  rw [eval₂_map]

lemma shift_quad (c d : K) :
    shift ι θ (Quad c d) = Quad (2*θ+ι c) (θ^2+ι c*θ+ι d) := by
  rw [shift_apply]
  simp only [Quad,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,
    Polynomial.map_mul,add_comp,mul_comp,pow_comp,C_comp,X_comp,
    map_add,map_mul,map_pow,map_ofNat]
  ring

theorem quadratic_shift [MulArchimedean Γ] {c d : K} {a b g e l : E}
    {f B : K[X]} (H : Good v a b g e l)
    (hs : (f.map ι).comp (X+C θ) = Quint a b g e l)
    (h : Quad c d ∣ B ^ 2 - f) : squareValue v (θ^2 + ι c * θ + ι d) := by
  have h' := map_dvd (shift ι θ) h
  rw [shift_quad, map_sub, map_pow, shift_apply ι θ f, hs] at h'
  exact quadratic_good v H h'

theorem linear_shift {x y : K} {a b g e l : E} {f : K[X]} (H : Good v a b g e l)
    (hs : (f.map ι).comp (X+C θ) = Quint a b g e l)
    (hy : y^2 = f.eval x) : squareValue v (ι x-θ) := by
  apply linear_square v H (y := ι y)
  have he := congrArg (eval (ι x-θ)) hs
  rw [eval_comp,eval_add,eval_X,eval_C,sub_add_cancel,eval_map,eval₂_at_apply,←hy,map_pow] at he
  simp only [Quint,Shape,eval_mul,eval_add,eval_C,eval_X] at he
  exact he

lemma cast_bound (n : ℕ) : v (n : E) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact v.map_add_le ih v.map_one.le

lemma good_pure (h5 : v (5:E) = 1) (hθ : v θ = 1) :
    Good v (5*θ^4) (10*θ^3) (10*θ^2) (5*θ) 1 := by
  have h10 : v (10:E) ≤ 1 := by simpa using cast_bound v 10
  unfold Good
  simp only [v.map_mul,v.map_pow,h5,hθ,one_pow,mul_one,v.map_one]
  exact ⟨trivial,h10,h10,le_rfl,trivial⟩

lemma shift_pure {k : K} (hθ : θ^5 = ι k) :
    ((X^5-C k).map ι).comp (X+C θ) = Quint (5*θ^4) (10*θ^3) (10*θ^2) (5*θ) 1 := by
  rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,←hθ,
      sub_comp,pow_comp,X_comp,C_comp]
  unfold Quint Shape
  simp only [map_mul,map_pow,map_ofNat,map_one]
  ring

theorem quadratic_pure [MulArchimedean Γ] {c d k : K} {B : K[X]}
    (h5 : v (5:E) = 1) (ht : v θ = 1) (hθ : θ^5 = ι k)
    (h : Quad c d ∣ B ^ 2 - (X^5-C k)) : squareValue v (θ^2 + ι c * θ + ι d) :=
  quadratic_shift v ι θ (good_pure v θ h5 ht) (shift_pure ι θ hθ) h

theorem linear_pure {x y k : K}
    (h5 : v (5:E) = 1) (ht : v θ = 1) (hθ : θ^5 = ι k)
    (hy : y^2 = x^5-k) : squareValue v (ι x-θ) := by
  apply linear_shift v ι θ (y:=y) (good_pure v θ h5 ht) (shift_pure ι θ hθ)
  rw [eval_sub,eval_pow,eval_X,eval_C,hy]

end Cube10Local
