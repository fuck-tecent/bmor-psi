import Conjectures.Goldbach.Anon16Fermat5p11.Part018
import Conjectures.Goldbach.Anon16Fermat5p11.Part017

/-! A denominator-free formulation of the dyadic infinity state in the
genus-two elementary descent. -/
namespace F511Half
open Polynomial

noncomputable def f : ℚ[X] := X^5 + 3025*X^4 + 175*121^2*X^3 + 500*121^3*X^2 +
  625*121^4*X + 3125*11^9

theorem scaled (x : ℚ) : f.eval (121*x) = (11:ℚ)^10 * F511Lucas.F x := by
  simp [f,F511Lucas.F]
  ring

theorem rescale {x y : ℚ} (hx : 0 < x) (hy : y^2 = F511Lucas.F x) :
    0 < 121*x ∧ (11^5*y)^2 = f.eval (121*x) := by
  exact ⟨by positivity, by rw [scaled,mul_pow,hy]; ring⟩

def Shape (m : ℕ) (A : ℚ[X]) : Prop :=
  A.coeff 0 ≠ 0 ∧ ∃ a c d : ℤ, Odd a ∧ Odd c ∧
    (a:ℚ)*A.coeff 1 = A.coeff 0 * c * 2^(2*m) ∧
    (a:ℚ)*A.coeff 2 = A.coeff 0 * d * 2^(4*m)

variable {m : ℕ} {A : ℚ[X]}

theorem Shape.scale (h : Shape m A) {z : ℚ} (hz : z ≠ 0) : Shape m (C z*A) := by
  obtain ⟨h0,a,c,d,ha,hc,h1,h2⟩ := h
  simp only [Shape,coeff_C_mul]
  refine ⟨mul_ne_zero hz h0,a,c,d,ha,hc,?_,?_⟩
  · linear_combination z*h1
  · linear_combination z*h2

theorem Shape.discriminant (h : Shape m A) :
    A.coeff 1 ^ 2 ≠ 4 * A.coeff 0 * A.coeff 2 := by
  obtain ⟨h0,a,c,d,ha,hc,h1,h2⟩ := h
  intro he
  have hc' : (c:ℚ)^2 = 4*a*d := by
    apply mul_left_cancel₀ (show (A.coeff 0)^2*2^(4*m) ≠ 0 by positivity)
    calc
      _ = (A.coeff 0*c*2^(2*m))^2 := by ring
      _ = (a*A.coeff 1)^2 := by rw [←h1]
      _ = 4*a*A.coeff 0*(a*A.coeff 2) := by rw [mul_pow,he]; ring
      _ = _ := by rw [h2]; ring
  have hci : c^2 = 4*a*d := by exact_mod_cast hc'
  have hev : Even (c^2) := ⟨2*a*d,by rw [hci]; ring⟩
  exact (Int.not_even_iff_odd.mpr hc.pow) hev

theorem Shape.not_square (h : Shape m A) (hd : A.natDegree ≤ 2) : ¬IsSquare A := by
  intro hs
  obtain ⟨s,rfl⟩ := (isSquare_iff_exists_sq A).mp hs
  rw [natDegree_pow] at hd
  apply h.discriminant
  have ht : s.natDegree ≤ 1 := by omega
  rw [eq_X_add_C_of_natDegree_le_one ht]
  simp [pow_two,coeff_mul,Finset.Nat.antidiagonal_succ,coeff_X]
  ring

theorem Shape.normalized (h : Shape m A) (hd : A.natDegree ≤ 2) :
    ∃ a b c : ℤ, Odd a ∧ Odd b ∧
      C (a:ℚ)*A = C (A.coeff 0) * (C (a:ℚ)+C ((2^(2*m)*b:ℤ):ℚ)*X+
        C ((2^(4*m)*c:ℤ):ℚ)*X^2) := by
  obtain ⟨h0,a,b,c,ha,hb,h1,h2⟩ := h
  refine ⟨a,b,c,ha,hb,?_⟩
  ext n
  simp only [coeff_C_mul, coeff_add, coeff_C, coeff_X_pow, coeff_X]
  cases n
  · simp
    ring
  · rename_i n
    rcases n with _|n
    · simp
      linear_combination h1
    · rcases n with _|n
      · simp
        linear_combination h2
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < n.succ.succ.succ)]
        simp

end F511Half
