import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Cassels
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Approximation
import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.RothBound

namespace TijdemanApproximation

theorem fixed_prime_pair_finite (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) :
    {z : ℕ × ℕ | 2 ≤ z.1 ∧ 2 ≤ z.2 ∧ (z.1 : ℤ)^p - (z.2 : ℤ)^q = 1}.Finite := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  let A := p^(q-1)
  let B := q^(p-1)
  have hA : 1 ≤ A := Nat.one_le_pow _ _ hp.pos
  have hB : 2 ≤ B := by
    calc 2 ≤ q^1 := by simpa using hq.two_le
         _ ≤ B := Nat.pow_le_pow_right hq.pos (by omega)
  let α := coefficientRoot p q A B
  have halg : IsAlgebraic ℚ α := coefficientRoot_algebraic hp.pos hq.pos hA (by omega)
  obtain ⟨N,hN⟩ := cubic_denominator_bound (M := (p+q : ℕ)*α) halg
  let M := B * N^p
  apply ((Finset.Iic (M^q + 1) ×ˢ Finset.Iic M).finite_toSet).subset
  rintro ⟨x,y⟩ ⟨hx,hy,h⟩
  dsimp only at hx hy h
  have he : (x : ℤ)^p = (y : ℤ)^q + 1 := by omega
  obtain ⟨a,b,u,v,ha,hb,hu,hv,hxa,hya,_,hyb,hxb,_⟩ :=
    Catalan.cassels_factorization p q hp hq hp2 hq2 x y (by omega) (by omega) he
  have hposp : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hposq : (0 : ℤ) < q := by exact_mod_cast hq.pos
  have ha' : 0 < a := by
    by_contra! hn
    have hs := mul_nonpos_of_nonneg_of_nonpos hposp.le hn
    have ht := mul_nonpos_of_nonpos_of_nonneg hs hu.le
    omega
  have hb' : 0 < b := by
    by_contra! hn
    have hs := mul_nonpos_of_nonneg_of_nonpos hposq.le hn
    have ht := mul_nonpos_of_nonpos_of_nonneg hs hv.le
    omega
  lift a to ℕ using ha'.le
  lift b to ℕ using hb'.le
  have hax : x = A * a^q + 1 := by
    dsimp [A]; exact_mod_cast (show (x:ℤ) = (p:ℤ)^(q-1)*(a:ℤ)^q+1 by omega)
  have hby : y+1 = B*b^p := by dsimp [B]; exact_mod_cast hyb
  have heN : x^p = y^q+1 := by exact_mod_cast he
  obtain ⟨hlt,herr⟩ := cubic_approximation hp3 hq3 (by exact_mod_cast ha')
    (by exact_mod_cast hb') hA hB hax hby heN
  have hbound := hN a b (by exact_mod_cast hb') hlt herr
  have hyM : y ≤ M := by
    have ht := Nat.mul_le_mul_left B (Nat.pow_le_pow_left hbound p)
    dsimp [M]; omega
  have hxM : x ≤ M^q + 1 := by
    have hxP : x ≤ x^p := by
      calc x = x^1 := (pow_one _).symm
           _ ≤ x^p := Nat.pow_le_pow_right (by omega) hp.pos
    have hQ := Nat.pow_le_pow_left hyM q
    omega
  exact Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr hxM, Finset.mem_Iic.mpr hyM⟩


end TijdemanApproximation
