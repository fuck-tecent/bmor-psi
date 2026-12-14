import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.OuterDefs
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauBoxFourier
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauCRT

/-!
Finite Fourier inversion for smoothed boxes. Apply the completed box formula
of Goldbach #2770 to three singleton sets, then sum against the three weights.
The cancellation on the coordinate planes holds before taking absolute values.
-/

noncomputable section
open Finset Dwork.Tau

namespace Dwork.FKM

variable {p : ℕ} [NeZero p]

def dual3 (a : ZMod p) (f g h : ZMod p → ℂ) : ℂ :=
  ∑ r ∈ univ.erase (0 : ZMod p), ∑ s ∈ univ.erase (0 : ZMod p),
    ∑ t ∈ univ.erase (0 : ZMod p), f r * g s * h t * K3 (a*r*s*t)

private def source (a b : ℕ) (x y z : ZMod p) : ℂ :=
  (if x*y*z = (a : ZMod p) then 1 else 0) - (if x*y*z = (b : ZMod p) then 1 else 0)

private lemma source_expansion (a b : ℕ) (f g h : ZMod p → ℝ) :
    (smoothN a f g h : ℂ) - (smoothN b f g h : ℂ) =
      ∑ x, ∑ y, ∑ z, (f x : ℂ) * g y * h z * source a b x y z := by
  simp only [smoothN, source, Complex.ofReal_sum, apply_ite Complex.ofReal,
    Complex.ofReal_zero, Complex.ofReal_mul, mul_sub, mul_ite, mul_one, mul_zero,
    sum_sub_distrib]

private lemma K_diff {a b : ℕ} (hp : p.Prime) (ha : a.Coprime p) (hb : b.Coprime p)
    (r s t : ZMod p) :
    K r s ((a : ZMod p) * t) - K r s ((b : ZMod p) * t) =
      K3 ((a : ZMod p)*r*s*t) - K3 ((b : ZMod p)*r*s*t) := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases he : r = 0 ∨ s = 0
  · rw [K_zero_diff r s t (he.imp_right Or.inl)
      ((ZMod.isUnit_iff_coprime _ _).mpr ha) ((ZMod.isUnit_iff_coprime _ _).mpr hb), sub_self]
    rcases he with hr | hs
    · simp [hr]
    · simp [hs]
  obtain ⟨hr, hs⟩ := not_or.mp he
  rw [K_eq_K3 (isUnit_iff_ne_zero.mpr hr) (isUnit_iff_ne_zero.mpr hs),
    K_eq_K3 (isUnit_iff_ne_zero.mpr hr) (isUnit_iff_ne_zero.mpr hs)]
  congr 2 <;> ring

private lemma erase_zero (F : ZMod p → ℂ) (h : F 0 = 0) :
    (∑ x, F x) = ∑ x ∈ univ.erase (0 : ZMod p), F x := by
  symm
  refine sum_subset (erase_subset _ _) ?_
  exact fun x hx h' => (congrArg F (by simpa using h' : x = 0)).trans h

private lemma singleton_transform {a b : ℕ} (hp : p.Prime)
    (ha : a.Coprime p) (hb : b.Coprime p) (x y z : ZMod p) :
    (p:ℂ)^3 * source a b x y z =
      ∑ r ∈ univ.erase (0 : ZMod p), ∑ s ∈ univ.erase (0 : ZMod p),
        ∑ t ∈ univ.erase (0 : ZMod p),
          phase (-x*r) * phase (-y*s) * phase (-z*t) *
            (K3 ((a:ZMod p)*r*s*t) - K3 ((b:ZMod p)*r*s*t)) := by
  have hs (c : ℕ) : x.val * y.val * z.val % p = c % p ↔ x*y*z = (c : ZMod p) := by
    change x.val * y.val * z.val ≡ c [MOD p] ↔ _
    rw [← ZMod.natCast_eq_natCast_iff]
    simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
  have h := box_fourier_diff {x.val} {y.val} {z.val} ha hb
  simp only [N, coef, sum_singleton, hs, apply_ite Complex.ofReal, Complex.ofReal_one,
    Complex.ofReal_zero, ZMod.natCast_zmod_val, K_diff hp ha hb] at h
  refine h.trans ?_
  refine (erase_zero _ (by simp)).trans (sum_congr rfl fun r _ => ?_)
  refine (erase_zero _ (by simp)).trans (sum_congr rfl fun s _ => ?_)
  exact erase_zero _ (by simp)

private lemma exchange_sums {α β : Type} (S : Finset α) (T : Finset β)
    (F : α → α → α → β → β → β → ℂ) :
    (∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, ∑ r ∈ T, ∑ s ∈ T, ∑ t ∈ T, F x y z r s t) =
    ∑ r ∈ T, ∑ s ∈ T, ∑ t ∈ T, ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, F x y z r s t := by
  simpa only [sum_product] using
    sum_comm (s := S ×ˢ S ×ˢ S) (t := T ×ˢ T ×ˢ T)
      (f := fun u v => F u.1 u.2.1 u.2.2 v.1 v.2.1 v.2.2)

theorem smoothN_diff {a b : ℕ} (hp : p.Prime) (ha : a.Coprime p) (hb : b.Coprime p)
    (f g h : ZMod p → ℝ) :
    (smoothN a f g h : ℂ) - (smoothN b f g h : ℂ) =
      ((p:ℂ)^3)⁻¹ * (dual3 a (smoothCoef f) (smoothCoef g) (smoothCoef h) -
        dual3 b (smoothCoef f) (smoothCoef g) (smoothCoef h)) := by
  have hpn : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [← div_eq_inv_mul, eq_div_iff (pow_ne_zero 3 hpn), mul_comm _ ((p : ℂ)^3), source_expansion]
  simp only [mul_sum, mul_left_comm ((p : ℂ)^3) (_ * _ * _), singleton_transform hp ha hb]
  rw [exchange_sums]
  simp only [dual3, ← sum_sub_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  rw [← mul_sub]
  simp only [smoothCoef, sum_mul]
  simp only [mul_sum]
  simp only [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  ring

end Dwork.FKM
