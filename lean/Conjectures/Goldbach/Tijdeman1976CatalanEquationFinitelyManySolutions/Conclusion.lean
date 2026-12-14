import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Uniform
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.ExponentAssembly

namespace TijdemanReduction
open TijdemanApproximation

theorem finite_of_three_logs {K : ℝ} (hK : 1 ≤ K) (hMat : ThreeLogBound K) :
    Solutions.Finite := by
  obtain ⟨N,hN⟩ := uniform_from_three_logs K hK hMat
  apply finite_of_bounded_odd_exponents
  refine ⟨N, ?_⟩
  rintro ⟨x,y,p,q⟩ ⟨⟨⟨hx,hy,_,_,he⟩,hp,hq⟩,hp2,hq2,_⟩
  dsimp only at hx hy he hp hq hp2 hq2 ⊢
  have heq : (x:ℤ)^p = (y:ℤ)^q+1 := by omega
  obtain ⟨a,b,u,v,_,_,hu,hv,hxa,hya,_,hyb,hxb,_⟩ :=
    Catalan.cassels_factorization p q hp hq hp2 hq2 x y (by omega) (by omega) heq
  have hp₀ : (0:ℤ) < p := by exact_mod_cast hp.pos
  have hq₀ : (0:ℤ) < q := by exact_mod_cast hq.pos
  have ha : 0 < a := by
    by_contra! hn
    have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hp₀.le hn) hu.le
    omega
  have hb : 0 < b := by
    by_contra! hn
    have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hq₀.le hn) hv.le
    omega
  lift a to ℕ using ha.le
  lift b to ℕ using hb.le
  let d : ShiftData := {
    p := p, q := q, x := x, y := y, r := p*a, s := q*b
    hp := by have := hp.two_le; omega
    hq := by have := hq.two_le; omega
    hx := hx, hy := hy
    hr := Nat.le_mul_of_pos_right _ (by exact_mod_cast ha)
    hs := Nat.le_mul_of_pos_right _ (by exact_mod_cast hb)
    hpow := by exact_mod_cast heq
    hleft := by
      have hEq : x-1 = p^(q-1)*a^q := by
        exact_mod_cast (show ((x-1:ℕ):ℤ) = (p:ℤ)^(q-1)*(a:ℤ)^q by
          rw [Nat.cast_sub (by omega : 1 ≤ x), Nat.cast_one]; exact hxa)
      rw [hEq, mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hq.pos]
    hright := by
      have hEq : y+1 = q^(p-1)*b^p := by exact_mod_cast hyb
      rw [hEq, mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp.pos]
  }
  exact hN d

end TijdemanReduction
