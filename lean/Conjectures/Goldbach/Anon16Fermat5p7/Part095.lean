import Conjectures.Goldbach.Anon16Fermat5p7.Part094
import Conjectures.Goldbach.Anon16Fermat5p7.Part018

noncomputable section
namespace Fermat57.Septic
open NumberField Polynomial Module Fermat57.Descent
open scoped NumberField
local instance prime7 : Fact (Irreducible (septic 1)) := ⟨c7_irred⟩

abbrev C7Field := AdjoinRoot (septic 1)
def theta : C7Field := AdjoinRoot.root (septic 1)

theorem theta_eq : 4 * theta^7 + 1 = 0 := by
  have h := AdjoinRoot.eval₂_root (septic 1)
  change (X^7-C (-(1/4):ℚ)).eval₂ (AdjoinRoot.of (septic 1)) theta = 0 at h
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h
  have hn : AdjoinRoot.of (septic 1) (-(1/4):ℚ) = -(1/4:C7Field) := by
    rw [map_neg, map_div₀, map_one, map_ofNat]
  rw [hn] at h
  linear_combination 4 * h

def lambda : C7Field := 1 / (2*theta^4)

theorem lambda_seven : lambda ^ 7 = 2 := by
  have he : theta ^ 7 = -(1/4:C7Field) := by linear_combination theta_eq / 4
  rw [lambda, div_pow, mul_pow, ← pow_mul, Nat.mul_comm 4 7, pow_mul, he]
  norm_num

def beta : 𝓞 C7Field := ⟨lambda, X^7-C 2,monic_X_pow_sub_C _ (by decide), by
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_ofNat, lambda_seven, sub_self]⟩

theorem beta_eq : beta ^ 7 = 2 := by
  apply Subtype.ext
  change (beta : C7Field)^7 = 2
  exact lambda_seven

theorem degree : finrank ℚ C7Field = 7 :=
  finrank_quotient_span_eq_natDegree.trans (natDegree_X_pow_sub_C (-(1/4)))

theorem c7_class_one : NumberField.classNumber C7Field = 1 :=
  class_one beta_eq degree

theorem c7_pid : IsPrincipalIdealRing (𝓞 C7Field) :=
  NumberField.classNumber_eq_one_iff.mp c7_class_one

end Fermat57.Septic
