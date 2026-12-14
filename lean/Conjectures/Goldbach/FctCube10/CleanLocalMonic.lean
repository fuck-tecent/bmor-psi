import Conjectures.Goldbach.FctCube10.CleanLocalTranslate
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

noncomputable section
namespace Cube10Local
open Polynomial
variable {E Γ K : Type*} [Field K] [Field E] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation E Γ) (ι : K →+* E) (θ : E)

lemma monic_eq_quad {U : K[X]} (hm : U.Monic) (hd : U.natDegree = 2) :
    U = Quad (U.coeff 1) (U.coeff 0) := by
  have h2 := hm.coeff_natDegree
  rw [hd] at h2
  refine U.as_sum_range_C_mul_X_pow.trans ?_
  rw [hd,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one,
      h2,C_1,one_mul,pow_zero,mul_one,pow_one]
  unfold Quad
  ring

theorem signed_shift [MulArchimedean Γ] {a b g e l : E} {f U V : K[X]}
    (H : Good v a b g e l) (hs : (f.map ι).comp (X+C θ) = Quint a b g e l)
    (hm : U.Monic) (hd : U.natDegree ≤ 2) (h : U ∣ V ^ 2 - f) :
    squareValue v ((-1:E)^U.natDegree * U.eval₂ ι θ) := by
  rcases (show U.natDegree = 0 ∨ U.natDegree = 1 ∨ U.natDegree = 2 by omega) with h0|h1|h2
  · rw [h0,hm.natDegree_eq_zero.mp h0,pow_zero,eval₂_one,one_mul]
    exact ⟨1, by simp⟩
  · have hy := eval_eq_zero_of_dvd_of_eval_eq_zero (x:= -U.coeff 0) h
        (by rw [hm.eq_X_add_C h1,eval_add,eval_X,eval_C]; simp)
    rw [eval_sub,eval_pow,sub_eq_zero] at hy
    rw [h1,hm.eq_X_add_C h1,pow_one,eval₂_add,eval₂_X,eval₂_C,
        show (-1:E) * (θ+ι (U.coeff 0)) = ι (-U.coeff 0)-θ by rw [map_neg]; ring]
    exact linear_shift v ι θ H hs hy
  · rw [monic_eq_quad hm h2] at h
    rw [h2,monic_eq_quad hm h2,neg_one_sq,one_mul]
    simp only [Quad,eval₂_add,eval₂_pow,eval₂_X,eval₂_mul,eval₂_C]
    exact quadratic_shift v ι θ H hs h

theorem signed_pure [MulArchimedean Γ] {k : K} {U V : K[X]}
    (h5 : v (5:E) = 1) (ht : v θ = 1) (hθ : θ^5 = ι k)
    (hm : U.Monic) (hd : U.natDegree ≤ 2) (h : U ∣ V ^ 2 - (X^5-C k)) :
    squareValue v ((-1:E)^U.natDegree * U.eval₂ ι θ) :=
  signed_shift v ι θ (good_pure v θ h5 ht) (shift_pure ι θ hθ) hm hd h

variable [Algebra K E]

lemma algEquiv_mk {f : K[X]} (e : AdjoinRoot f ≃ₐ[K] E) (U : K[X]) :
    e (AdjoinRoot.mk f U) = U.eval₂ (algebraMap K E) (e (AdjoinRoot.root f)) := by
  rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply, aeval_def]

theorem adjoin_shift [MulArchimedean Γ] {a b g i l : E} {f U V : K[X]}
    (e : AdjoinRoot f ≃ₐ[K] E)
    (H : Good v a b g i l)
    (hs : (f.map (algebraMap K E)).comp (X+C (e (AdjoinRoot.root f))) = Quint a b g i l)
    (hm : U.Monic) (hd : U.natDegree ≤ 2) (h : U ∣ V ^ 2 - f) :
    squareValue v ((-1:E)^U.natDegree * e (AdjoinRoot.mk f U)) := by
  rw [algEquiv_mk]
  exact signed_shift v (algebraMap K E) _ H hs hm hd h

theorem adjoin_pure [MulArchimedean Γ] {k : K} {f U V : K[X]}
    (e : AdjoinRoot f ≃ₐ[K] E) (hf : f = X^5-C k)
    (h5 : v (5:E) = 1) (ht : v (e (AdjoinRoot.root f)) = 1)
    (hm : U.Monic) (hd : U.natDegree ≤ 2) (h : U ∣ V ^ 2 - f) :
    squareValue v ((-1:E)^U.natDegree * e (AdjoinRoot.mk f U)) := by
  subst f
  have hθ := AdjoinRoot.aeval_algHom_eq_zero _ e.toAlgHom
  rw [map_sub,map_pow,aeval_X,aeval_C,sub_eq_zero] at hθ
  rw [algEquiv_mk]
  exact signed_pure v (algebraMap K E) _ h5 ht hθ hm hd h


omit [Algebra K E] in
lemma unit_from_power {n : ℕ} {k : K} (hn : n ≠ 0)
    (hk : v (ι k) = 1) (hθ : θ^n = ι k) : v θ = 1 := by
  rw [← pow_eq_one_iff_of_nonneg zero_le hn, ← v.map_pow, hθ, hk]

theorem adjoin_pure_of_unit [MulArchimedean Γ] {k : K} {f U V : K[X]}
    (e : AdjoinRoot f ≃ₐ[K] E) (hf : f = X^5-C k)
    (h5 : v (5:E) = 1) (hk : v (algebraMap K E k) = 1)
    (hm : U.Monic) (hd : U.natDegree ≤ 2) (h : U ∣ V ^ 2 - f) :
    squareValue v ((-1:E)^U.natDegree * e (AdjoinRoot.mk f U)) := by
  apply adjoin_pure v e hf h5 _ hm hd h
  subst f
  have hθ := AdjoinRoot.aeval_algHom_eq_zero _ e.toAlgHom
  rw [map_sub,map_pow,aeval_X,aeval_C,sub_eq_zero] at hθ
  exact unit_from_power v (algebraMap K E) _ (by decide : 5 ≠ 0) hk hθ

end Cube10Local
