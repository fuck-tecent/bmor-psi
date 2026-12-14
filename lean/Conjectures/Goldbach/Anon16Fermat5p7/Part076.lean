import Conjectures.Goldbach.Anon16Fermat5p7.Part003
import Conjectures.Goldbach.Anon16Fermat5p7.Part075

namespace Fermat57



def UnramifiedPointReduction : Prop :=
  ∀ x y z a b : ℤ,
    Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 →
    x*y*z ≠ 0 → x^5+y^5=z^7 → ¬ (5:ℤ) ∣ z →
    x+y=a^7 → F57Arithmetic.H x y=b^7 →
    (b:ℚ)/(a:ℚ)^4=1

theorem no_ramified {x y z : ℤ}
    (hg : Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1)
    (hn : x*y*z ≠ 0) (h5 : (5:ℤ) ∣ z) : x^5+y^5 ≠ z^7 := by
  intro he
  have hz : z ≠ 0 := right_ne_zero_of_mul hn
  have hs : x+y ≠ 0 := by
    intro hh
    have h0 : x = -y := by omega
    have h1 : z^7 = 0 := by rw [h0,neg_pow] at he; norm_num at he; linarith
    exact (pow_ne_zero 7 hz) h1
  rcases F57Arithmetic.split hg he with h | ⟨_,a,b,ha,hb⟩
  · exact h.1 h5
  · have ha0 : a ≠ 0 := by
      intro ht
      rw [ht] at ha
      norm_num at ha
      exact hs ha
    have hbQ : H5 (x:ℚ) (y:ℚ) = 5 * (b:ℚ)^7 := by
      rw [H5_cast]
      exact_mod_cast hb
    exact ramified_end F57Half.Overlap.noPointsD (a := (a:ℚ)) (b := (b:ℚ))
      (by exact_mod_cast ha0) (by exact_mod_cast ha) hbQ

theorem from_unramified_point (hC : UnramifiedPointReduction) :
    (by
      classical
      exact
        ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 →
          x*y*z ≠ 0 → x^5 + y^5 ≠ z^7) := by
  intro x y z hg hn he
  rcases F57Arithmetic.split hg he with ⟨h5,a,b,ha,hb⟩ | ⟨h5,_⟩
  · have hz : z ≠ 0 := right_ne_zero_of_mul hn
    have hs : x + y ≠ 0 := by
      intro hh
      have h0 : x = -y := by omega
      have h1 : z ^ 7 = 0 := by rw [h0,neg_pow] at he; norm_num at he; linarith
      exact (pow_ne_zero 7 hz) h1
    have ha0 : a ≠ 0 := by
      intro ht
      rw [ht] at ha
      norm_num at ha
      exact hs ha
    have hbQ : H5 (x:ℚ) (y:ℚ) = (b:ℚ)^7 := by
      rw [H5_cast]
      exact_mod_cast hb
    have hxy : (x:ℚ)*(y:ℚ) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul hn
    exact unramified_one_impossible (a := (a:ℚ)) (b := (b:ℚ))
      (by exact_mod_cast ha0) hxy (by exact_mod_cast ha) hbQ (hC x y z a b hg hn he h5 ha hb)
  · exact no_ramified hg hn h5 he

theorem from_C7_only (hC : C7Affine) :
    (by
      classical
      exact
        ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 →
          x*y*z ≠ 0 → x^5 + y^5 ≠ z^7) :=
  from_curve_classification hC F57Half.Overlap.noPointsD

end Fermat57
