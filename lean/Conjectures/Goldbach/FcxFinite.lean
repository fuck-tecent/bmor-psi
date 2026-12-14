import Conjectures.Goldbach.OaiDec12B02Abc
import Conjectures.Erdos.BealWitt2DegreeAndContactMargin
import Mathlib

namespace FcxProof
def Slopes : Prop := ∀ a b c : ℕ, 2 ≤ a → 2 ≤ b → 2 ≤ c →
    b*c+a*c+a*b < a*b*c →
    1 / ((min a 7 : ℕ) : ℝ) + 1 / ((min b 7 : ℕ) : ℝ) + 1 / ((min c 7 : ℕ) : ℝ) ≤ (41/42 : ℝ)

theorem slopeBound (slope : Slopes) {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (h : b*c+a*c+a*b < a*b*c) :
    1 / (a : ℝ) + 1 / (b : ℝ) + 1 / (c : ℝ) ≤ 41/42 := by
  have h1 (d : ℕ) (hd : 2 ≤ d) : 1 / (d : ℝ) ≤ 1 / ((min d 7 : ℕ) : ℝ) :=
    one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < min d 7))
      (by exact_mod_cast (min_le_left d 7))
  exact (add_le_add (add_le_add (h1 a ha) (h1 b hb)) (h1 c hc)).trans (slope a b c ha hb hc h)

theorem slopes : Slopes := by
  intro a b c ha hb hc h
  have ha' : (0:ℚ) < a := by positivity
  have hb' : (0:ℚ) < b := by positivity
  have hc' : (0:ℚ) < c := by positivity
  have hl : 1/(a:ℚ) + 1/(b:ℚ) + 1/(c:ℚ) < 1 := by
    field_simp
    have hi : (b:ℚ)*c + a*c + a*b < (a:ℚ)*b*c := by exact_mod_cast h
    linarith
  have hh := Conjectures.Erdos.BealWitt2DegreeAndContactMargin.2.1 a b c ha hb hc hl
  dsimp only at hh
  have hr := (Rat.cast_le (K := ℝ)).mpr hh
  push_cast at hr ⊢
  exact hr

theorem estimate {x y z a b c : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (h : a*b+b*c+c*a < a*b*c) (e : x^a + y^b = z^c) :
    (∏ p ∈ (x^a*y^b*z^c).primeFactors, p)^42 < (z^c)^41 := by
  have h' := slopeBound slopes ha hb hc (by rw [mul_comm c a] at h; omega)
  have hs : (x^a*y^b*z^c).primeFactors = (x*y*z).primeFactors := by
    rw [Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_pow x (by omega : a ≠ 0), Nat.primeFactors_pow y (by omega : b ≠ 0),
      Nat.primeFactors_pow z (by omega : c ≠ 0),
      Nat.primeFactors_mul (by positivity) (by positivity), Nat.primeFactors_mul hx.ne' hy.ne']
  rw [hs]
  have hv : (∏ p ∈ (x*y*z).primeFactors, p) ≤ x*y*z :=
    Nat.le_of_dvd (by positivity) (Nat.prod_primeFactors_dvd _)
  apply lt_of_le_of_lt (Nat.pow_le_pow_left hv 42)
  have h1 : 0 < x^a := by positivity
  have h2 : 0 < y^b := by positivity
  have h3 : 1 < z^c := by omega
  have ht : (1:ℝ) < (z:ℝ)^c := by exact_mod_cast h3
  have hxx : (x:ℝ)^a < (z:ℝ)^c := by exact_mod_cast (show x^a < z^c by omega)
  have hyy : (y:ℝ)^b < (z:ℝ)^c := by exact_mod_cast (show y^b < z^c by omega)
  have hx' : Real.log x < 1 / (a:ℝ) * Real.log ((z:ℝ)^c) := by
    rw [one_div, ← div_eq_inv_mul, lt_div_iff₀ (by positivity), mul_comm, ← Real.log_pow]
    exact Real.log_lt_log (by positivity) hxx
  have hy' : Real.log y < 1 / (b:ℝ) * Real.log ((z:ℝ)^c) := by
    rw [one_div, ← div_eq_inv_mul, lt_div_iff₀ (by positivity), mul_comm, ← Real.log_pow]
    exact Real.log_lt_log (by positivity) hyy
  have hz' : Real.log z = 1 / (c:ℝ) * Real.log ((z:ℝ)^c) := by
    rw [Real.log_pow]
    field_simp
  have hbnd := mul_le_mul_of_nonneg_right h' (Real.log_pos ht).le
  have hpow : ((x:ℝ)*y*z)^42 < ((z:ℝ)^c)^41 := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_pow ((z:ℝ)^c), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    push_cast
    linarith only [hx',hy',hz',hbnd]
  exact_mod_cast hpow

end FcxProof
private theorem bealRpow (R C : ℕ) :
    ((C:ℝ) ≤ (R:ℝ)^(1+1/41:ℝ) ↔ C^41 ≤ R^42) := by
  rw [show (1+1/41 : ℝ) = (42:ℝ) * (41:ℝ)⁻¹ by norm_num,
    Real.rpow_mul (by positivity : 0 ≤ (R:ℝ)),
    Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num)]
  norm_cast

private theorem bealPairwise {A B C : ℕ} (h : A.Coprime B) (e : A+B=C) :
    ({A,B,C} : Set ℕ).Pairwise Nat.Coprime := by
  subst C
  have h1 := Nat.coprime_self_add_right.mpr h
  have h2 := Nat.coprime_add_self_right.mpr h.symm
  intro u hu v hv hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;>
    first | exact (hn rfl).elim | exact h | exact h.symm | exact h1 | exact h1.symm |
      exact h2 | exact h2.symm

theorem Conjectures.Goldbach.FcxFinite : (by
  classical
  exact
    let sol := fun (x a y b z c : ℕ) =>
      0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧
      a*b + b*c + c*a < a*b*c ∧ Nat.Coprime x y ∧
      x^a ≤ y^b ∧ x^a + y^b = z^c
    let vals := {t : ℕ × ℕ × ℕ | ∃ x a y b z c : ℕ, sol x a y b z c ∧ t = (x^a,y^b,z^c)}
    vals.Finite) := by
  intro sol vals
  apply (Conjectures.Goldbach.OaiDec12B02Abc (1/41) (by norm_num)).subset
  rintro ⟨A,B,C⟩ ⟨x,a,y,b,z,c,⟨hx,hy,hz,ha,hb,hc,h,hxy,_,e⟩,eq⟩
  obtain ⟨rfl,rfl,rfl⟩ : A = x^a ∧ B = y^b ∧ C = z^c := by simpa using eq
  have hp : Nat.Coprime (x^a) (y^b) := (hxy.pow_left a).pow_right b
  refine ⟨by positivity, by positivity, by positivity, bealPairwise hp e, e, ?_⟩
  rw [← not_le, bealRpow]
  exact (FcxProof.estimate hx hy hz ha hb hc h e).not_ge
