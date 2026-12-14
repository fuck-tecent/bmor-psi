import Mathlib
import Conjectures.Goldbach.PolynomialTripleCollisions.Columns

-- BLJacSurface
section
namespace BLJacSurface
open Polynomial
open scoped NNReal

variable {K : Type*} [Field K] [Algebra ℚ K]
variable (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    (ht : ∀ a : ℚ, a ≠ 0 → v (algebraMap ℚ K a) = 1)

include hv ht

theorem eval_le_one (x : K) (hx : v x ≤ 1) (p : ℚ[X]) :
    v (aeval x p) ≤ 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact (hv _ _).trans (sup_le hp hq)
  | monomial n c =>
    rw [aeval_monomial, map_mul, map_pow]
    by_cases hc : c = 0
    · simp [hc]
    rw [ht c hc, one_mul]
    exact pow_le_one₀ (v.nonneg x) hx

theorem eval_large (x : K) (hx : 1 < v x) {p : ℚ[X]} (hp : p ≠ 0) :
    v (aeval x p) = v x ^ p.natDegree := by
  let w : Valuation K ℝ≥0 :=
    { toFun := fun a => ⟨v a, v.nonneg a⟩
      map_one' := Subtype.ext (map_one v)
      map_zero' := Subtype.ext (map_zero v)
      map_mul' := fun a b => Subtype.ext (map_mul v a b)
      map_add_le_max' := hv }
  let htr : w.IsTrivialOn ℚ := ⟨fun a ha => Subtype.ext (ht a ha)⟩
  have he := valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X
    (v := w) x (show 1 < w x from hx) hp
  have := congrArg NNReal.toReal he
  rw [NNReal.coe_pow] at this
  exact this

theorem eval_deriv_large (x : K) (hx : 1 < v x) (p : ℚ[X]) :
    v (aeval x (derivative p)) * v x ≤ v (aeval x p) := by
  by_cases hd : p.natDegree = 0
  · rw [derivative_eq_zero.mpr hd, map_zero, map_zero, zero_mul]
    exact v.nonneg _
  have hp : p ≠ 0 := fun he => hd (by simp [he])
  rw [eval_large v hv ht x hx (derivative_ne_zero.mpr hd),
      eval_large v hv ht x hx hp, natDegree_derivative,
      ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hd)]

theorem eval_deriv_unit (x : K) (hx : v x ≤ 1) (g : ℚ[X]) (hg : g ≠ 0)
    (hsmall : v (aeval x g) < 1)
    (hmin : ∀ p : ℚ[X], p ≠ 0 → v (aeval x p) < 1 → g.natDegree ≤ p.natDegree) :
    v (aeval x (derivative g)) = 1 ∧
    ∀ p : ℚ[X], v (aeval x (derivative p)) * v (aeval x g) ≤ v (aeval x p) := by
  have hi := eval_le_one v hv ht x hx
  have hdeg : g.natDegree ≠ 0 := by
    intro hd
    obtain ⟨a,rfl⟩ := natDegree_eq_zero.mp hd
    have ha : a ≠ 0 := fun h => hg (by simp [h])
    rw [aeval_C, ht a ha] at hsmall
    exact lt_irrefl _ hsmall
  have dg : v (aeval x (derivative g)) = 1 := by
    refine le_antisymm (hi _) (le_of_not_gt ?_)
    intro h
    exact (not_le_of_gt (natDegree_derivative_lt hdeg))
      (hmin _ (derivative_ne_zero.mpr hdeg) h)
  refine ⟨dg, ?_⟩
  intro p
  induction hn₀ : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    by_cases hzero : p = 0
    · simp [hzero]
    by_cases h : v (aeval x p) < 1
    · have hmod : p % g = 0 := by
        by_contra hne
        apply (not_le_of_gt (natDegree_mod_lt p hdeg))
        refine hmin _ hne ?_
        rw [show p % g = p + -(g * (p / g)) by
          rw [← sub_eq_add_neg, eq_sub_iff_add_eq, EuclideanDomain.mod_add_div]]
        rw [map_add, map_neg, map_mul]
        apply lt_of_le_of_lt (hv _ _)
        rw [v.map_neg, map_mul]
        exact max_lt h ((mul_le_of_le_one_right (v.nonneg _) (hi _)).trans_lt hsmall)
      have he : p = g * (p / g) := by
        simpa only [hmod, zero_add] using (EuclideanDomain.mod_add_div p g).symm
      have hn : p / g ≠ 0 := fun hz => hzero (he.trans (by rw [hz, mul_zero]))
      have hlt : (p / g).natDegree < p.natDegree := by
        have hdim := congrArg natDegree he
        rw [natDegree_mul hg hn] at hdim
        omega
      have hr := ih _ (hlt.trans_eq hn₀) (p / g) rfl
      rw [he, derivative_mul, map_add, map_mul, map_mul, map_mul, map_mul]
      refine (mul_le_mul_of_nonneg_right (hv _ _) (v.nonneg _)).trans ?_
      rw [map_mul, map_mul, dg, one_mul, show ∀ a b : ℝ, a ⊔ b = max a b from fun _ _ => rfl, max_mul_of_nonneg _ _ (v.nonneg _)]
      apply max_le
      · exact le_of_eq (mul_comm ..)
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hr (v.nonneg _)
    · exact ((mul_le_of_le_one_right (v.nonneg _) hsmall.le).trans (hi _)).trans (le_of_not_gt h)

theorem parameter (x : K) :
    ∃ g : ℚ[X], v (aeval x (derivative g)) = 1 ∧
      ∀ p : ℚ[X], v (aeval x (derivative p)) * v (aeval x g) ≤ v (aeval x p) := by
  classical
  by_cases h : 1 < v x
  · refine ⟨X, by simp, fun p => ?_⟩
    rw [aeval_X]
    exact eval_deriv_large v hv ht x h p
  have hx : v x ≤ 1 := le_of_not_gt h
  by_cases he : ∃ n : ℕ, ∃ g : ℚ[X], g ≠ 0 ∧ v (aeval x g) < 1 ∧ g.natDegree = n
  · obtain ⟨g,hg,hu,hd⟩ := Nat.find_spec he
    refine ⟨g, eval_deriv_unit v hv ht x hx g hg hu ?_⟩
    intro p hp hsmall
    rw [hd]
    exact Nat.find_min' he ⟨p,hp,hsmall,rfl⟩
  · refine ⟨X, by simp, fun p => ?_⟩
    by_cases hp : p = 0
    · simp [hp]
    rw [aeval_X]
    exact ((mul_le_of_le_one_right (v.nonneg _) hx).trans (eval_le_one v hv ht x hx _)).trans
      (le_of_not_gt fun hu => he ⟨p.natDegree,p,hp,hu,rfl⟩)

omit hv ht in
theorem eval_chain (D : Derivation ℚ K K) (x : K) (p : ℚ[X]) :
    D (aeval x p) = aeval x (derivative p) * D x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add, add_mul]
  | monomial n a =>
    rw [aeval_monomial, D.leibniz, D.map_algebraMap, D.leibniz_pow,
      derivative_monomial, aeval_monomial]
    simp only [map_mul, map_natCast, smul_eq_mul, nsmul_eq_mul, mul_zero, add_zero]
    ring

omit hv ht in
theorem parameter_twice (x : K) (g p : ℚ[X])
    (h : ∀ q : ℚ[X], v (aeval x (derivative q)) * v (aeval x g) ≤ v (aeval x q)) :
    v (aeval x (derivative (derivative p))) * v (aeval x g) ^ 2 ≤ v (aeval x p) := by
  rw [pow_two, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (h _) (v.nonneg _)).trans (h _)

def det (D₁ D₂ : Derivation ℚ K K) (x y : K) : K :=
  D₁ x * D₂ y - D₂ x * D₁ y

omit hv ht in
theorem det_chain (D₁ D₂ : Derivation ℚ K K) (x y : K) (gx gy : ℚ[X]) :
    det D₁ D₂ (aeval x gx) (aeval y gy) =
      aeval x (derivative gx) * aeval y (derivative gy) * det D₁ D₂ x y := by
  simp only [det, eval_chain]
  ring

omit hv ht in
theorem det_small (D₁ D₂ : Derivation ℚ K K) (R : ℝ)
    (hR : ∀ x y, v (det D₁ D₂ x y) ≤ R * v x * v y)
    (x y : K) (gx gy : ℚ[X]) (hx : v (aeval x (derivative gx)) = 1)
    (hy : v (aeval y (derivative gy)) = 1) :
    v (det D₁ D₂ x y) ≤ R * v (aeval x gx) * v (aeval y gy) := by
  have h := hR (aeval x gx) (aeval y gy)
  rw [det_chain, map_mul, map_mul, hx, hy, one_mul, one_mul] at h
  exact h

omit hv ht in
theorem cyclic_product {a b c r s t X Y Z A B C R : ℝ}
    (_ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht' : 0 ≤ t)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (_hC : 0 ≤ C) (hR : 0 ≤ R)
    (h₁ : a ≤ R * r * s) (h₂ : b ≤ R * s * t) (h₃ : c ≤ R * t * r)
    (k₁ : X * r ^ 2 ≤ A) (k₂ : Y * s ^ 2 ≤ B) (k₃ : Z * t ^ 2 ≤ C) :
    a * b * c * (X * Y * Z) ≤ R ^ 3 * (A * B * C) := by
  have h₄ := mul_le_mul (mul_le_mul h₁ h₂ hb (by positivity)) h₃ hc (by positivity)
  have h₅ := mul_le_mul (mul_le_mul k₁ k₂ (by positivity) hA) k₃ (by positivity)
    (mul_nonneg hA hB)
  calc
    _ ≤ (R * r * s) * (R * s * t) * (R * t * r) * (X * Y * Z) :=
          mul_le_mul_of_nonneg_right h₄ (by positivity)
    _ = R ^ 3 * (X * r ^ 2 * (Y * s ^ 2) * (Z * t ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₅ (by positivity)

theorem jac_product (D₁ D₂ : Derivation ℚ K K) (R : ℝ) (hR : 0 ≤ R)
    (hdet : ∀ x y, v (det D₁ D₂ x y) ≤ R * v x * v y)
    (x y z : K) (p : ℚ[X]) :
    v (det D₁ D₂ x y * det D₁ D₂ y z * det D₁ D₂ z x) *
      v (aeval x (derivative (derivative p)) * aeval y (derivative (derivative p)) *
        aeval z (derivative (derivative p))) ≤
        R ^ 3 * v (aeval x p * aeval y p * aeval z p) := by
  obtain ⟨gx,hx,hx'⟩ := parameter v hv ht x
  obtain ⟨gy,hy,hy'⟩ := parameter v hv ht y
  obtain ⟨gz,hz,hz'⟩ := parameter v hv ht z
  simp only [map_mul]
  exact cyclic_product (v.nonneg _) (v.nonneg _) (v.nonneg _)
    (v.nonneg _) (v.nonneg _) (v.nonneg _) (v.nonneg _) (v.nonneg _) (v.nonneg _)
    (v.nonneg _) (v.nonneg _) (v.nonneg _) hR
    (det_small v D₁ D₂ R hdet x y gx gy hx hy)
    (det_small v D₁ D₂ R hdet y z gy gz hy hz)
    (det_small v D₁ D₂ R hdet z x gz gx hz hx)
    (parameter_twice v x gx p hx') (parameter_twice v y gy p hy')
    (parameter_twice v z gz p hz')

noncomputable def level (P : ℚ[X]) (x y z : K) : K :=
  aeval x P + aeval y P - aeval z P

noncomputable def cert (D₁ D₂ : Derivation ℚ K K) (P : ℚ[X]) (x y z : K) : K :=
   (det D₁ D₂ x y / aeval z (derivative P)) ^ 3 *
     (aeval x (derivative (derivative (derivative P))) *
      aeval y (derivative (derivative (derivative P))) *
      aeval z (derivative (derivative (derivative P))))

omit hv ht in
theorem level_deriv (D : Derivation ℚ K K) (P : ℚ[X]) (x y z : K)
    (h : D (level P x y z) = 0) :
    aeval z (derivative P) * D z =
      aeval x (derivative P) * D x + aeval y (derivative P) * D y := by
  rw [level, map_sub, map_add, eval_chain, eval_chain, eval_chain] at h
  exact (sub_eq_zero.mp h).symm

omit hv ht in
theorem det_cyclic (D₁ D₂ : Derivation ℚ K K) (P : ℚ[X]) (x y z : K)
    (h₁ : D₁ (level P x y z) = 0) (h₂ : D₂ (level P x y z) = 0) :
    aeval z (derivative P) * det D₁ D₂ y z = -(aeval x (derivative P) * det D₁ D₂ x y) ∧
    aeval z (derivative P) * det D₁ D₂ z x = -(aeval y (derivative P) * det D₁ D₂ x y) := by
  have l₁ := level_deriv D₁ P x y z h₁
  have l₂ := level_deriv D₂ P x y z h₂
  constructor
  · unfold det
    rw [mul_sub, mul_left_comm, mul_left_comm (aeval z _) (D₂ y), l₁, l₂]
    ring
  · unfold det
    rw [mul_sub, ← mul_assoc, ← mul_assoc (aeval z _) (D₂ z), l₁, l₂]
    ring

omit hv ht in
theorem cert_eq (D₁ D₂ : Derivation ℚ K K) (P : ℚ[X]) (x y z : K)
    (hz : aeval z (derivative P) ≠ 0)
    (h₁ : D₁ (level P x y z) = 0) (h₂ : D₂ (level P x y z) = 0) :
    cert D₁ D₂ P x y z *
      (aeval x (derivative P) * aeval y (derivative P) * aeval z (derivative P)) =
      (det D₁ D₂ x y * det D₁ D₂ y z * det D₁ D₂ z x) *
      (aeval x (derivative (derivative (derivative P))) *
       aeval y (derivative (derivative (derivative P))) *
       aeval z (derivative (derivative (derivative P)))) := by
  obtain ⟨l₁,l₂⟩ := det_cyclic D₁ D₂ P x y z h₁ h₂
  unfold cert
  have e₁ := (eq_div_iff hz).mpr ((mul_comm ..).trans l₁)
  have e₂ := (eq_div_iff hz).mpr ((mul_comm ..).trans l₂)
  rw [e₁,e₂]
  field_simp

omit hv ht in
theorem eval_nonzero (x : K) (hx : Transcendental ℚ x) (p : ℚ[X]) (hp : p ≠ 0) :
    aeval x p ≠ 0 :=
  fun h => hp ((transcendental_iff.mp hx) p h)

omit hv ht in
theorem cert_ne_zero (D₁ D₂ : Derivation ℚ K K) (P : ℚ[X]) (hd : 3 ≤ P.natDegree)
    (x y z : K) (hx : Transcendental ℚ x) (hy : Transcendental ℚ y)
    (hz : Transcendental ℚ z) (hne : det D₁ D₂ x y ≠ 0) :
    cert D₁ D₂ P x y z ≠ 0 := by
  have hp : derivative P ≠ 0 := derivative_ne_zero.mpr (by omega)
  have ht₃ : derivative (derivative (derivative P)) ≠ 0 := by
    apply derivative_ne_zero.mpr
    rw [natDegree_derivative, natDegree_derivative]
    omega
  exact mul_ne_zero (pow_ne_zero _ (div_ne_zero hne (eval_nonzero z hz _ hp)))
    (mul_ne_zero (mul_ne_zero (eval_nonzero x hx _ ht₃) (eval_nonzero y hy _ ht₃))
      (eval_nonzero z hz _ ht₃))

theorem bound (D₁ D₂ : Derivation ℚ K K) (P : ℚ[X]) (hd : 3 ≤ P.natDegree)
    (x y z : K) (hx : Transcendental ℚ x) (hy : Transcendental ℚ y)
    (hz : Transcendental ℚ z) (h₁ : D₁ (level P x y z) = 0) (h₂ : D₂ (level P x y z) = 0)
    (R : ℝ) (hR : 0 ≤ R)
    (hdet : ∀ u w, v (det D₁ D₂ u w) ≤ R * v u * v w) :
    v (cert D₁ D₂ P x y z) ≤ R ^ 3 := by
  have hp : derivative P ≠ 0 := derivative_ne_zero.mpr (by omega)
  have hx' := eval_nonzero x hx _ hp
  have hy' := eval_nonzero y hy _ hp
  have hz' := eval_nonzero z hz _ hp
  apply le_of_mul_le_mul_right _ (v.pos (mul_ne_zero (mul_ne_zero hx' hy') hz'))
  rw [← map_mul, cert_eq D₁ D₂ P x y z hz' h₁ h₂, map_mul]
  exact jac_product v hv ht D₁ D₂ R hR hdet x y z _

omit ht in
theorem unit_representative (D₁ D₂ : Derivation ℚ K K) (x : K) (hx : v x ≤ 1) :
    ∃ u : K, v u = 1 ∧ D₁ u = D₁ x ∧ D₂ u = D₂ x := by
  rcases hx.eq_or_lt with he | hl
  · exact ⟨x,he,rfl,rfl⟩
  refine ⟨x + 1, ?_, by simp, by simp⟩
  have h₁ := hv x 1
  rw [map_one, sup_eq_right.mpr hx] at h₁
  refine le_antisymm h₁ (le_of_not_gt ?_)
  intro hs
  have h₂ := hv (x + 1) (-x)
  rw [show x + 1 + -x = 1 by ring, map_one, v.map_neg] at h₂
  exact (not_lt_of_ge h₂) (max_lt hs hl)

omit ht in
theorem det_unit (D₁ D₂ : Derivation ℚ K K) (R : ℝ)
    (hdet : ∀ u w, v u = 1 → v w = 1 → v (det D₁ D₂ u w) ≤ R)
    (x y : K) (hx : v x ≤ 1) (hy : v y ≤ 1) : v (det D₁ D₂ x y) ≤ R := by
  obtain ⟨a,ha,ha₁,ha₂⟩ := unit_representative v hv D₁ D₂ x hx
  obtain ⟨b,hb,hb₁,hb₂⟩ := unit_representative v hv D₁ D₂ y hy
  simpa only [det,ha₁,ha₂,hb₁,hb₂] using hdet a b ha hb

theorem bound_unit (D₁ D₂ : Derivation ℚ K K) (P : ℚ[X]) (hd : 3 ≤ P.natDegree)
    (x y z : K) (hz : Transcendental ℚ z)
    (h₁ : D₁ (level P x y z) = 0) (h₂ : D₂ (level P x y z) = 0)
    (R : ℝ)
    (hdet : ∀ u w, v u = 1 → v w = 1 → v (det D₁ D₂ u w) ≤ R)
    (hx' : v x ≤ 1) (hy' : v y ≤ 1) (hz' : v z ≤ 1)
    (hu : v (aeval x (derivative P)) = 1 ∨ v (aeval y (derivative P)) = 1 ∨
        v (aeval z (derivative P)) = 1) :
    v (cert D₁ D₂ P x y z) ≤ R ^ 3 := by
  have hp : derivative P ≠ 0 := derivative_ne_zero.mpr (by omega)
  have hden := v.pos (eval_nonzero z hz _ hp)
  have hs : v (det D₁ D₂ x y) / v (aeval z (derivative P)) ≤ R := by
    apply (div_le_iff₀ hden).mpr
    obtain ⟨hx,hy⟩ := det_cyclic D₁ D₂ P x y z h₁ h₂
    rcases hu with ex | ey | ez
    · have he := congrArg v hx
      rw [map_mul, v.map_neg, map_mul, ex, one_mul] at he
      rw [← he, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (det_unit v hv D₁ D₂ R hdet y z hy' hz') hden.le
    · have he := congrArg v hy
      rw [map_mul, v.map_neg, map_mul, ey, one_mul] at he
      rw [← he, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (det_unit v hv D₁ D₂ R hdet z x hz' hx') hden.le
    · rw [ez,mul_one]
      exact det_unit v hv D₁ D₂ R hdet x y hx' hy'
  have ht₃ (p : ℚ[X]) :
      v (aeval x p * aeval y p * aeval z p) ≤ 1 := by
    rw [map_mul,map_mul]
    refine (mul_le_of_le_one_right (mul_nonneg (v.nonneg _) (v.nonneg _))
      (eval_le_one v hv ht z hz' p)).trans ?_
    exact (mul_le_of_le_one_right (v.nonneg _) (eval_le_one v hv ht y hy' p)).trans
      (eval_le_one v hv ht x hx' p)
  rw [cert, map_mul, map_pow, map_div₀]
  have hn := div_nonneg (v.nonneg (det D₁ D₂ x y)) hden.le
  exact (mul_le_of_le_one_right (pow_nonneg hn _) (ht₃ _)).trans
    (pow_le_pow_left₀ hn hs _)

end BLJacSurface
end

-- BLJacResidue
section
namespace BLJacSurface

open Polynomial

variable {K : Type*} [Field K] [Algebra ℚ K]
variable (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
    (ht : ∀ a : ℚ, a ≠ 0 → v (algebraMap ℚ K a) = 1)

def boundedRing : Subalgebra ℚ K := {
  carrier := {x | v x ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp, add_mem' := fun ha hb => (hv _ _).trans (sup_le ha hb)
  mul_mem' := by
    intro x y hx hy
    change v (x*y) ≤ 1
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.nonneg y) hx).trans hy
  algebraMap_mem' := by
    intro a
    change v (algebraMap ℚ K a) ≤ 1
    by_cases h : a = 0
    · simp [h]
    exact (ht a h).le
}

def smallIdeal : Ideal (boundedRing v hv ht) := {
  carrier := {x | v x.val < 1}
  zero_mem' := by change v 0 < 1; simp, add_mem' := by
    intro x y hx hy
    change v (x.val + y.val) < 1
    exact lt_of_le_of_lt (hv _ _) (max_lt hx hy)
  smul_mem' := by
    intro r x hx
    change v (r.val * x.val) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (v.nonneg _) r.property) hx
}

private theorem alg_apply {S : Type*} [CommRing S] [Algebra ℚ S]
    (P : ℚ[X]) {u : S} (hu : IsAlgebraic ℚ u) : IsAlgebraic ℚ (aeval u P) := by
  rw [isAlgebraic_iff_isIntegral] at hu ⊢
  induction P using Polynomial.induction_on' with
  | add _ _ h k =>
    rw [map_add]
    exact h.add k
  | monomial n a =>
    rw [aeval_monomial]
    exact (isIntegral_algebraMap).mul (hu.pow n)

include hv ht

theorem residue_deriv (P : ℚ[X]) (hd : 0 < P.natDegree)
    (x y z : K) (hx : v x ≤ 1) (hy : v y ≤ 1) (hz : v z ≤ 1)
    (hn : ∀ W : ℚ[X], W ≠ 0 → v (aeval (level P x y z) W) = 1) :
    v (aeval x (derivative P)) = 1 ∨ v (aeval y (derivative P)) = 1 ∨
        v (aeval z (derivative P)) = 1 := by
  by_contra! h
  let S := boundedRing v hv ht
  let I : Ideal S := smallIdeal v hv ht
  let m : S →ₐ[ℚ] S ⧸ I := Ideal.Quotient.mkₐ ℚ I
  let X₀ : S := ⟨x,hx⟩
  let Y₀ : S := ⟨y,hy⟩
  let Z₀ : S := ⟨z,hz⟩
  have eqv (w : S) (W : ℚ[X]) :
      aeval (m w) W = 0 ↔ v (aeval w.val W) < 1 := by
    rw [aeval_algHom_apply m]
    change Ideal.Quotient.mk I (aeval w W) = 0 ↔ v (aeval (S.val w) W) < 1
    rw [Ideal.Quotient.eq_zero_iff_mem, aeval_algHom_apply S.val]
    rfl
  have alg (w : S) (hu : v (aeval w.val (derivative P)) ≠ 1) :
      IsIntegral ℚ (aeval (m w) P) := by
    apply isAlgebraic_iff_isIntegral.mp
    apply alg_apply
    refine ⟨derivative P,derivative_ne_zero.mpr hd.ne', (eqv w _).mpr ?_⟩
    exact lt_of_le_of_ne (eval_le_one v hv ht w.val w.property _) hu
  let N : S := aeval X₀ P + aeval Y₀ P - aeval Z₀ P
  have ha : IsAlgebraic ℚ (m N) := by
    rw [isAlgebraic_iff_isIntegral]
    simp only [N, map_sub, map_add, ← aeval_algHom_apply m]
    exact ((alg X₀ h.1).add (alg Y₀ h.2.1)).sub (alg Z₀ h.2.2)
  obtain ⟨W,hw,he⟩ := ha
  have he' := (eqv N W).mp he
  have hN : N.val = level P x y z := by
    change S.val N = level P x y z
    simp only [N, map_sub, map_add, ← aeval_algHom_apply S.val]
    rfl
  rw [hN, hn W hw] at he'
  exact lt_irrefl _ he'

theorem bound_residue (D₁ D₂ : Derivation ℚ K K) (P : ℚ[X]) (hd : 3 ≤ P.natDegree)
    (x y z : K) (hz : Transcendental ℚ z)
    (h₁ : D₁ (level P x y z) = 0) (h₂ : D₂ (level P x y z) = 0)
    (R : ℝ) (hdet : ∀ u w, v u = 1 → v w = 1 → v (det D₁ D₂ u w) ≤ R)
    (hx' : v x ≤ 1) (hy' : v y ≤ 1) (hz' : v z ≤ 1)
    (hn : ∀ W : ℚ[X], W ≠ 0 → v (aeval (level P x y z) W) = 1) :
    v (cert D₁ D₂ P x y z) ≤ R ^ 3 :=
  bound_unit v hv ht D₁ D₂ P hd x y z hz h₁ h₂ R hdet hx' hy' hz'
    (residue_deriv v hv ht P (by omega) x y z hx' hy' hz' hn)

end BLJacSurface
end

-- BLTwo
section
noncomputable section
namespace BLTwo
open BLJacSurface BLRowCert BLRowDeriv Polynomial

variable {F H J : Type} [Field F] [Field H] [CharZero F] [CharZero H]
  [Algebra F H] [Algebra ℚ H] [Fintype J] [DecidableEq J]

omit [CharZero H] in
theorem pair (v : AbsoluteValue H ℝ) (d : J → Derivation F H H)
    (e : Fin 2 ≃ J) {u : Prop} {R : ℝ}
    (h : test v d u R) (x y : H)
    (hx : u → v x = 1) (hy : u → v y = 1) :
    v (det ((d (e 0)).restrictScalars ℚ) ((d (e 1)).restrictScalars ℚ) x y)
      ≤ R * v x * v y := by
  by_cases ix : x = 0
  · simp [ix, det]
  by_cases iy : y = 0
  · simp [iy, det]
  let a : J → H := fun i => ![x,y] (e.symm i)
  have hh := h a (by
    intro hu i
    obtain ⟨i, rfl⟩ := e.surjective i
    fin_cases i <;> simp [a,hx hu,hy hu])
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two] at hh
  simp only [Matrix.submatrix_apply,Matrix.of_apply,a,Equiv.symm_apply_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one] at hh
  have h₀ : (d (e 0) x / x * (d (e 1) y / y) - d (e 0) y / y * (d (e 1) x / x)) =
      det ((d (e 0)).restrictScalars ℚ) ((d (e 1)).restrictScalars ℚ) x y / (x*y) := by
    simp only [det, Derivation.restrictScalars_apply]
    field_simp
  rw [h₀,map_div₀,map_mul] at hh
  rw [mul_assoc]
  exact (div_le_iff₀ (mul_pos (v.pos ix) (v.pos iy))).mp hh

omit [CharZero H] in
theorem nonzero {x : Fin 3 → H} {P : ℚ[X]} (hd : 3 ≤ P.natDegree)
    (hx : Transcendental ℚ (x 2))
    (D₁ D₂ : Derivation ℚ H H)
    (h₁ : D₁ (level P (x 0) (x 1) (x 2)) = 0)
    (h₂ : D₂ (level P (x 0) (x 1) (x 2)) = 0)
    (a b : Fin 3) (h : det D₁ D₂ (x a) (x b) ≠ 0) :
    det D₁ D₂ (x 0) (x 1) ≠ 0 := by
  intro he
  obtain ⟨hc,hd'⟩ := det_cyclic D₁ D₂ P _ _ _ h₁ h₂
  have hn := eval_nonzero _ hx _ (derivative_ne_zero.mpr (show P.natDegree ≠ 0 by omega))
  rw [he,mul_zero,neg_zero] at hc hd'
  have h12 := (mul_eq_zero.mp hc).resolve_left hn
  have h20 := (mul_eq_zero.mp hd').resolve_left hn
  have swap (a b : H) : det D₁ D₂ a b = -det D₁ D₂ b a := by unfold det; ring
  have h00 (u : H) : det D₁ D₂ u u = 0 := by unfold det; ring
  apply h
  fin_cases a <;> fin_cases b <;> first
    | exact h00 _
    | exact he
    | exact h12
    | exact h20
    | rw [swap,neg_eq_zero]; first | exact he | exact h12 | exact h20

theorem available [Algebra ℚ F] [IsScalarTower ℚ F H]
    {x : Fin 3 → H} {j : J → Fin 3}
    (hz : IsTranscendenceBasis F (x ∘ j)) (hc : Fintype.card J = 2)
    (P : ℚ[X]) (hd : 3 ≤ P.natDegree)
    (hx : ∀ i, Transcendental ℚ (x i))
    (n : F) (hn : Transcendental ℚ n)
    (he : level P (x 0) (x 1) (x 2) = algebraMap F H n) :
    Available x j hz := by
  let e := (Fintype.equivFinOfCardEq hc).symm
  let d := partialD hz
  let D₁ := (d (e 0)).restrictScalars ℚ
  let D₂ := (d (e 1)).restrictScalars ℚ
  have h₁ : D₁ (level P (x 0) (x 1) (x 2)) = 0 := by
    rw [he]; exact (d _).map_algebraMap _
  have h₂ : D₂ (level P (x 0) (x 1) (x 2)) = 0 := by
    rw [he]; exact (d _).map_algebraMap _
  have hdet : det D₁ D₂ (x 0) (x 1) ≠ 0 := by
    apply nonzero hd (hx 2) D₁ D₂ h₁ h₂ (j (e 0)) (j (e 1))
    change (d (e 0) ((x ∘ j) (e 0)) * d (e 1) ((x ∘ j) (e 1)) -
      d (e 1) ((x ∘ j) (e 0)) * d (e 0) ((x ∘ j) (e 1))) ≠ 0
    unfold d
    rw [partial_apply, partial_apply, partial_apply, partial_apply]
    simp [e.injective.eq_iff]
  refine ⟨0,Fin.elim0,fun ε hε => ⟨3,0,by decide,by simpa using hε,
    _,cert_ne_zero D₁ D₂ P hd _ _ _ (hx 0) (hx 1) (hx 2) hdet,?_⟩⟩
  intro v hv ht u hu hi R hR h
  simp only [charge, Nat.cast_zero, zero_mul, Real.exp_zero, mul_one]
  by_cases h' : u
  · refine bound_residue v hv ht D₁ D₂ P hd _ _ _ (hx 2) h₁ h₂ R ?_
      (hi h' 0) (hi h' 1) (hi h' 2) ?_
    · intro a b ha hb
      simpa only [ha,hb,mul_one] using pair v d e h a b (fun _ => ha) (fun _ => hb)
    · intro W hw
      let i := IsScalarTower.toAlgHom ℚ F H
      rw [he]
      change v (aeval (i n) W) = 1
      rw [aeval_algHom_apply]
      exact hu h' _ (eval_nonzero n hn W hw)
  · exact bound v hv ht D₁ D₂ P hd _ _ _ (hx 0) (hx 1) (hx 2) h₁ h₂ R hR
      (fun a b => pair v d e h a b (fun hu => (h' hu).elim) (fun hu => (h' hu).elim))

end BLTwo
end
end
