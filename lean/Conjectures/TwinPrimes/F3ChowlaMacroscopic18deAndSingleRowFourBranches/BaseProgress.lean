import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Polynomial.RingDivision

/- Task02Progress -/
/- Derivative -/
namespace Chowla02

open Polynomial

theorem derivativePart : ((∀ (a b c : Polynomial (ZMod 3)),
    let F : Polynomial (ZMod 3) := a ^ 3 + Polynomial.X * b ^ 3 + Polynomial.X ^ 2 * c ^ 3
    Polynomial.hasseDeriv 1 F = b ^ 3 - Polynomial.X * c ^ 3 ∧
    F - Polynomial.X * Polynomial.hasseDeriv 1 F = a ^ 3 - Polynomial.X ^ 2 * c ^ 3 ∧
    Polynomial.X * Polynomial.hasseDeriv 1 F - Polynomial.hasseDeriv 1 Polynomial.X * F =
      -(a ^ 3 - Polynomial.X ^ 2 * c ^ 3)) ∧
 (let A : Polynomial (ZMod 3) := Polynomial.X ^ 2 + Polynomial.X + 1
  let g₀ : Polynomial (ZMod 3) := A ^ 3 + Polynomial.X ^ 2
  let g₁ : Polynomial (ZMod 3) := A ^ 3 + Polynomial.X + Polynomial.X ^ 2
  Polynomial.X * Polynomial.hasseDeriv 1 g₀ - Polynomial.hasseDeriv 1 Polynomial.X * g₀ =
    Polynomial.X * Polynomial.hasseDeriv 1 g₁ - Polynomial.hasseDeriv 1 Polynomial.X * g₁ ∧
  Polynomial.X ∣ Polynomial.hasseDeriv 1 g₀ ∧
  ¬ (Polynomial.X ∣ Polynomial.hasseDeriv 1 g₁))) := by
  have dcube (f : Polynomial (ZMod 3)) : derivative (f ^ 3) = 0 := by
    rw [derivative_pow, CharP.cast_eq_zero (ZMod 3) 3, map_zero, zero_mul, zero_mul]
  have htwo : (2 : ZMod 3) = -1 := by decide
  have dx2 : derivative ((X : Polynomial (ZMod 3)) ^ 2) = -X := by
    rw [derivative_sq, derivative_X, mul_one, htwo, map_neg, map_one, neg_one_mul]
  constructor
  · intro a b c F
    simp only [hasseDeriv_one, derivative_X, one_mul]
    have hd : derivative F = b ^ 3 - X * c ^ 3 := by
      simp [F, derivative_mul, dcube, dx2, sub_eq_add_neg]
    have hf : F - X * derivative F = a ^ 3 - X ^ 2 * c ^ 3 := by
      have htwo' : (2 : Polynomial (ZMod 3)) = -1 := by
        simpa only [← one_add_one_eq_two, map_add, map_one, map_neg] using
          congrArg (C : ZMod 3 →+* Polynomial (ZMod 3)) htwo
      calc
        _ = a ^ 3 + 2 * (X ^ 2 * c ^ 3) := by rw [hd]; unfold F; ring
        _ = _ := by rw [htwo', neg_one_mul, sub_eq_add_neg]
    exact ⟨hd, hf, by rw [← hf, neg_sub]⟩
  · intro A g₀ g₁
    simp only [g₀, g₁, hasseDeriv_one, map_add, dcube, dx2, derivative_X, zero_add,
      one_mul]
    exact ⟨by ring, by simp, by simp [X_dvd_iff]⟩

end Chowla02

/- Cubic -/
namespace Chowla02

theorem cubicPart : (∀ (K : Type) [Field K] [Fintype K],
  ringChar K = 3 →
  Function.Bijective (fun x : K => x ^ 3) ∧
  ∀ (A B : K), B ≠ 0 → ∃! t : K, ∀ w : K, A + B * w ^ 3 = B * (w + t) ^ 3) := by
  intro K _ _ hK
  let : CharP K 3 := ringChar.of_eq hK
  have cube : Function.Bijective (fun x : K => x ^ 3) :=
    (frobenius_inj K 3).bijective_of_finite
  refine ⟨cube, ?_⟩
  intro A B hB
  obtain ⟨t, ht⟩ := cube.2 (A / B)
  change t ^ 3 = A / B at ht
  refine ⟨t, ?_, ?_⟩
  · intro w
    have hadd : (w + t) ^ 3 = w ^ 3 + t ^ 3 := map_add (frobenius K 3) w t
    rw [hadd, mul_add, ht, mul_div_cancel₀ A hB, add_comm]
  · intro s hs
    apply cube.1
    change s ^ 3 = t ^ 3
    apply mul_left_cancel₀ hB
    have hz := hs 0
    rw [zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero, add_zero, zero_add] at hz
    rw [ht, mul_div_cancel₀ A hB, hz]

end Chowla02

/- MonicBox -/
namespace Chowla02

noncomputable abbrev boxFintype (N : ℕ) : Fintype (Polynomial.degreeLT (ZMod 3) N) :=
  Fintype.ofEquiv (Fin N → ZMod 3) (Polynomial.degreeLTEquiv (ZMod 3) N).toEquiv.symm

noncomputable def monicBoxEquiv {N : ℕ} {MA : Finset (Polynomial (ZMod 3))}
    (hMA : ∀ x, x ∈ MA ↔ Polynomial.Monic x ∧ x.natDegree = N) :
    MA ≃ Polynomial.degreeLT (ZMod 3) N :=
  (Equiv.subtypeEquivRight hMA).trans (Polynomial.monicEquivDegreeLT N)

theorem monicBoxCard {N : ℕ} {MA : Finset (Polynomial (ZMod 3))}
    (hMA : ∀ x, x ∈ MA ↔ Polynomial.Monic x ∧ x.natDegree = N) : MA.card = 3 ^ N := by
  have h := Fintype.card_congr
    ((monicBoxEquiv hMA).trans (Polynomial.degreeLTEquiv (ZMod 3) N).toEquiv)
  rw [Fintype.card_coe, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
  exact h

theorem monicBoxSum {N : ℕ} {MA : Finset (Polynomial (ZMod 3))}
    [Fintype (Polynomial.degreeLT (ZMod 3) N)]
    (hMA : ∀ x, x ∈ MA ↔ Polynomial.Monic x ∧ x.natDegree = N)
    (w : Polynomial (ZMod 3) → ℂ) :
    ∑ x ∈ MA, w x = ∑ a : Polynomial.degreeLT (ZMod 3) N,
      w (Polynomial.X ^ N + (a : Polynomial (ZMod 3))) := by
  rw [← Finset.sum_coe_sort MA w]
  exact ((monicBoxEquiv hMA).symm.sum_comp (fun x : MA => w x.val)).symm

end Chowla02

/- Wronskian -/
namespace Chowla02

open Polynomial

variable {n d e r : ℕ}
variable {M D F₁ F₂ π h : Polynomial (ZMod 3)} {lam : ZMod 3}

/-- First Hasse Wronskian, in the orientation used in Task 02. -/
noncomputable def W (P F : Polynomial (ZMod 3)) : Polynomial (ZMod 3) :=
  P * hasseDeriv 1 F - hasseDeriv 1 P * F

theorem W_add_cube (P F w : Polynomial (ZMod 3)) :
    W P (F + P * w ^ 3) = W P F := by
  have hw : derivative (w ^ 3) = 0 := by
    rw [derivative_pow, CharP.cast_eq_zero (ZMod 3) 3, map_zero, zero_mul, zero_mul]
  simp only [W, hasseDeriv_one, map_add, derivative_mul, hw]
  ring

/-- Shifting the common input by πw³ leaves both axes unchanged. -/
theorem W_pair_shift (M B X a b π w : Polynomial (ZMod 3)) :
    W (M * π) (M * (X + π * w ^ 3) + a) = W (M * π) (M * X + a) ∧
    W (B * π) (B * (X + π * w ^ 3) + b) = W (B * π) (B * X + b) := by
  constructor
  · rw [show M * (X + π * w ^ 3) + a = M * X + a + M * π * w ^ 3 by ring,
      W_add_cube]
  · rw [show B * (X + π * w ^ 3) + b = B * X + b + B * π * w ^ 3 by ring,
      W_add_cube]

/-- The zero derivative of a constant must be handled separately since
`natDegree 0 = 0`. -/
theorem W_natDegree_le (P F : Polynomial (ZMod 3)) :
    (W P F).natDegree ≤ P.natDegree + F.natDegree - 1 := by
  simp only [W, hasseDeriv_one]
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · by_cases hF : F.natDegree = 0
    · simp [derivative_of_natDegree_zero hF]
    apply natDegree_mul_le.trans
    have := natDegree_derivative_lt hF
    omega
  · by_cases hP : P.natDegree = 0
    · simp [derivative_of_natDegree_zero hP]
    apply natDegree_mul_le.trans
    have := natDegree_derivative_lt hP
    omega

/-- The terms d and e cancel between the two axes. No assumption about
the leading coefficients, or the nonvanishing of either W, is needed. -/
theorem W_pair_natDegree_le (hn : d + e < n) (hD : D.natDegree = d)
    (hM : M.natDegree = e) (hr : π.natDegree = r)
    (hF₁ : F₁.natDegree = n - d) (hF₂ : F₂.natDegree = n - e) (lam : ZMod 3) :
    (W (M * π) F₁).natDegree + (W (C lam * D * π) F₂).natDegree + 2
      ≤ 2 * n + 2 * r := by
  have hP : (M * π).natDegree ≤ e + r := natDegree_mul_le_of_le hM.le hr.le
  have hQ : (C lam * D * π).natDegree ≤ d + r :=
    natDegree_mul_le_of_le ((natDegree_C_mul_le lam D).trans hD.le) hr.le
  have h₁ := W_natDegree_le (M * π) F₁
  have h₂ := W_natDegree_le (C lam * D * π) F₂
  omega

/-- Cancellation of the common variable, before taking derivatives. -/
theorem progression_det (X a b : Polynomial (ZMod 3))
    (hab : M * b = C lam * D * a + h) :
    M * (C lam * D * X + b) - C lam * D * (M * X + a) = h := by
  rw [mul_add, hab]
  ring

/-- The determinant identity with the common π² removed algebraically.
It holds without cancelling nonzero polynomials. -/
theorem W_pair_det (M B π F₁ F₂ : Polynomial (ZMod 3)) :
    M ^ 2 * W (B * π) F₂ - B ^ 2 * W (M * π) F₁ =
      W (M * B * π) (M * F₂ - B * F₁) := by
  simp only [W, hasseDeriv_one, map_sub, derivative_mul]
  ring

/-- If π is coprime to M, B, its derivative and the shift, the two
Wronskians cannot both vanish even modulo π. -/
theorem W_pair_not_both_dvd {B : Polynomial (ZMod 3)}
    (hdet : M * F₂ - B * F₁ = h) (hπ : ¬ IsUnit π)
    (hc : IsCoprime π (M * B * derivative π * h)) :
    ¬ (π ∣ W (M * π) F₁ ∧ π ∣ W (B * π) F₂) := by
  rintro ⟨h₁, h₂⟩
  have hd := dvd_sub (h₂.mul_left (M ^ 2)) (h₁.mul_left (B ^ 2))
  rw [W_pair_det, hdet] at hd
  have hprod : W (M * B * π) h = π * W (M * B) h - M * B * derivative π * h := by
    simp only [W, hasseDeriv_one, derivative_mul]
    ring
  rw [hprod] at hd
  exact hπ (hc.isUnit_of_dvd ((dvd_sub_right (dvd_mul_right π (W (M * B) h))).mp hd))

end Chowla02

/- Arrangement -/
namespace Chowla02

open Polynomial

variable {n d e : ℕ} {D M a_star a_D h : Polynomial (ZMod 3)} {lam : ZMod 3}

/-- A monic polynomial of degree n is determined up to an additive shift
of degree strictly smaller than n. This includes n = 0. -/
theorem monic_degree_iff_sub_lt {u : Polynomial (ZMod 3)} (hu : u.Monic)
    (hdeg : u.natDegree = n) (x : Polynomial (ZMod 3)) :
    (x.Monic ∧ x.natDegree = n) ↔ (x - u).degree < (n : WithBot ℕ) := by
  have du : u.degree = (n : WithBot ℕ) := by rw [degree_eq_natDegree hu.ne_zero, hdeg]
  rw [← du]
  constructor
  · rintro ⟨hx, dx⟩
    apply degree_sub_lt_right _ hu.ne_zero (hx.leadingCoeff.trans hu.leadingCoeff.symm)
    rw [degree_eq_natDegree hx.ne_zero, dx, du]
  · intro lt
    have h₁ := hu.add_of_left lt
    have h₂ := (natDegree_add_eq_left_of_degree_lt lt).trans hdeg
    rw [add_sub_cancel] at h₁ h₂
    exact ⟨h₁, h₂⟩

/-- One monic pair fixes the leading term of the affine shift everywhere. -/
theorem monic_affine_iff {u : Polynomial (ZMod 3)} (hl : lam ≠ 0)
    (hu : u.Monic) (du : u.natDegree = n)
    (hv : (C lam * u + h).Monic) (dv : (C lam * u + h).natDegree = n)
    (x : Polynomial (ZMod 3)) :
    (x.Monic ∧ x.natDegree = n) ↔
      ((C lam * x + h).Monic ∧ (C lam * x + h).natDegree = n) := by
  rw [monic_degree_iff_sub_lt hu du, monic_degree_iff_sub_lt hv dv]
  rw [add_sub_add_right_eq_sub, ← mul_sub, degree_C_mul hl]

/-- Use the member X^(n-d-e) of the averaging box to produce the monic pair. -/
theorem arrangement_monic_iff {MA : Finset (Polynomial (ZMod 3))} (hde : d + e ≤ n)
    (hMA : ∀ x, x ∈ MA ↔ x.Monic ∧ x.natDegree = n - d - e)
    (hl : lam = 1 ∨ lam = -1)
    (hD : D.Monic) (hd : D.natDegree = d) (hM : M.Monic) (he : M.natDegree = e)
    (hab : M * a_D = C lam * D * a_star + h)
    (hbox : ∀ x ∈ MA, (M * x + a_star).Monic ∧ (M * x + a_star).natDegree = n - d ∧
      (C lam * D * x + a_D).Monic ∧ (C lam * D * x + a_D).natDegree = n - e)
    (x : Polynomial (ZMod 3)) :
    (x.Monic ∧ x.natDegree = n) ↔
      ((C lam * x + h).Monic ∧ (C lam * x + h).natDegree = n) := by
  have hl' : lam ≠ 0 := by rcases hl with rfl | rfl <;> decide
  let t : Polynomial (ZMod 3) := X ^ (n - d - e)
  have ht : t ∈ MA := (hMA t).mpr ⟨monic_X_pow _, natDegree_X_pow _⟩
  obtain ⟨h₁, d₁, h₂, d₂⟩ := hbox t ht
  have key : C lam * (D * (M * t + a_star)) + h = M * (C lam * D * t + a_D) := by
    rw [← mul_assoc, ← progression_det t a_star a_D hab, add_sub_cancel]
  apply monic_affine_iff hl' (hD.mul h₁) _ _ _ x
  · rw [hD.natDegree_mul h₁, hd, d₁]
    omega
  · rw [key]
    exact hM.mul h₂
  · rw [key, hM.natDegree_mul h₂, he, d₂]
    omega

/-- Both coprimality statements follow by substituting the determinant
in the same Bézout identity, with no degree restriction on x. -/
theorem arrangement_coprime (hcop : IsCoprime (D * M) h)
    (hab : M * a_D = C lam * D * a_star + h) (x : Polynomial (ZMod 3)) :
    IsCoprime (M * x + a_star) M ∧ IsCoprime (C lam * D * x + a_D) D := by
  obtain ⟨u, v, huv⟩ := hcop
  rw [← progression_det x a_star a_D hab] at huv
  constructor
  · refine ⟨-(v * C lam * D), u * D + v * (C lam * D * x + a_D), ?_⟩
    exact Eq.trans (by ring) huv
  · refine ⟨v * M, u * M - v * C lam * (M * x + a_star), ?_⟩
    exact Eq.trans (by ring) huv

theorem arrangement_common_dvd (hab : M * a_D = C lam * D * a_star + h)
    {x q : Polynomial (ZMod 3)} (h₁ : q ∣ M * x + a_star)
    (h₂ : q ∣ C lam * D * x + a_D) : q ∣ h := by
  rw [← progression_det x a_star a_D hab]
  exact dvd_sub (h₂.mul_left M) (h₁.mul_left (C lam * D))

/-- At each divisor of the shift, the two divisibility events coincide.
This also applies to powers of irreducibles dividing h. -/
theorem arrangement_dvd_iff (hl : lam = 1 ∨ lam = -1)
    (hcop : IsCoprime (D * M) h) (hab : M * a_D = C lam * D * a_star + h)
    {q : Polynomial (ZMod 3)} (hq : q ∣ h) (x : Polynomial (ZMod 3)) :
    q ∣ M * x + a_star ↔ q ∣ C lam * D * x + a_D := by
  have hqM := hcop.of_mul_left_right.symm.of_isCoprime_of_dvd_left hq
  have hqD := hcop.of_mul_left_left.symm.of_isCoprime_of_dvd_left hq
  have hu : IsUnit (C lam) := by
    have hne : lam ≠ 0 := by rcases hl with rfl | rfl <;> decide
    exact (isUnit_iff_ne_zero.mpr hne).map C
  have hqB := (isCoprime_mul_unit_left_right hu q D).mpr hqD
  rw [← progression_det x a_star a_D hab] at hq
  constructor
  · intro h₁
    exact hqM.dvd_of_dvd_mul_left ((dvd_sub_left (h₁.mul_left (C lam * D))).mp hq)
  · intro h₂
    exact hqB.dvd_of_dvd_mul_left ((dvd_sub_right (h₂.mul_left M)).mp hq)

end Chowla02

/- Window -/
namespace Chowla02

open Polynomial

/-- Integer form of the fixed-progression degree budget with a reserved axis. -/
structure Window (n d e r : ℕ) : Prop where
  pos : 1 ≤ r
  budget : 19 * (d + e) + 6 * min d e + 1000 * r ≤ n

namespace Window

variable {η : ℝ} {n d e r : ℕ}

def m (n d e r : ℕ) := (n - d - e - r + 2) / 3
def s (n d e r : ℕ) := n - d - e - m n d e r
def Δ (d e r : ℕ) := 2 * (d + e) + 10 * r
def v (d e r : ℕ) := Δ d e r + r
def a (n d e r : ℕ) := s n d e r + Δ d e r - v d e r

theorem of_region (hr : 1 ≤ r) (hrη : 1000 * (r : ℝ) ≤ η * n)
    (h : 19 * ((d : ℝ) + (e : ℝ)) + 6 * min (d : ℝ) (e : ℝ) ≤ (1 - η) * n) :
    Window n d e r := by
  refine ⟨hr, ?_⟩
  have hb : 19 * ((d : ℝ) + e) + 6 * min (d : ℝ) (e : ℝ) + 1000 * r ≤ (n : ℝ) := by
    linarith
  exact_mod_cast hb

/-- The same r works for every pair (d,e) at a given n. -/
theorem choose_axis (hη : 0 < η) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ r : ℕ, r = ⌊η * n / 1000⌋₊ ∧ 1 ≤ r ∧
        η * n / 2000 ≤ (r : ℝ) ∧ 1000 * (r : ℝ) ≤ η * n ∧
        ∀ d e : ℕ, 19 * ((d : ℝ) + e) + 6 * min (d : ℝ) (e : ℝ) ≤ (1 - η) * n →
          Window n d e r := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2000 / η)
  refine ⟨N, ?_⟩
  intro n hn
  have hlarge : 2000 < η * n := by
    rw [mul_comm]
    exact (div_lt_iff₀ hη).mp (hN.trans_le (Nat.cast_le.mpr hn))
  let r := ⌊η * n / 1000⌋₊
  have hlow : η * n / 1000 < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  have hhigh : (r : ℝ) ≤ η * n / 1000 := Nat.floor_le (by linarith)
  have hr : 1 ≤ r := by
    have h : (1 : ℝ) ≤ r := by linarith
    exact_mod_cast h
  have hrη : 1000 * (r : ℝ) ≤ η * n := by linarith
  exact ⟨r, rfl, hr, by linarith, hrη, fun _ _ => of_region hr hrη⟩

theorem degree_lt (H : Window n d e r) : d + e < n := by
  obtain ⟨hr, hb⟩ := H
  omega

/-- Exact ceiling inequalities. The final strict inequality keeps every
cubic shift below the leading monomial of degree n - d - e. -/
theorem rounding (H : Window n d e r) :
    r < n - d - e ∧ 0 < m n d e r ∧
    n - d - e ≤ 3 * m n d e r + r ∧
    3 * m n d e r + r ≤ n - d - e + 2 ∧
    m n d e r + s n d e r = n - d - e ∧
    r + 3 * (m n d e r - 1) < n - d - e := by
  obtain ⟨hr, hb⟩ := H
  unfold s m
  omega

/-- Degree input to translation invariance of the monic box. -/
theorem shift_degree (H : Window n d e r) {π w : Polynomial (ZMod 3)}
    (hr : π.natDegree = r) (hw : w.degree < ↑(m n d e r)) :
    (π * w ^ 3).degree < ↑(n - d - e) := by
  by_cases hw₀ : w = 0
  · simp [hw₀]
  have hw' := (natDegree_lt_iff_degree_lt hw₀).mpr hw
  have ht := H.rounding.2.2.2.2.2
  apply degree_le_natDegree.trans_lt
  apply WithBot.coe_lt_coe.mpr
  change (π * w ^ 3).natDegree < n - d - e
  apply natDegree_mul_le.trans_lt
  have hp : (w ^ 3).natDegree ≤ 3 * w.natDegree := natDegree_pow_le
  omega

theorem witness (H : Window n d e r) :
    Δ d e r < v d e r ∧
    5 * v d e r + Δ d e r + 4 * min d e < s n d e r ∧
    a n d e r + v d e r = s n d e r + Δ d e r ∧
    4 * v d e r + 2 * Δ d e r + 4 * min d e < a n d e r ∧
    6 * v d e r + 4 * min d e < a n d e r := by
  obtain ⟨hr, hb⟩ := H
  unfold a v Δ s m
  omega

/-- This choice puts the auxiliary parameter d₀ exactly at zero.
The integer formula is twice its definition before dividing by 2. -/
theorem auxiliary_zero (H : Window n d e r) :
    max 0 (6 * (v d e r : ℤ) - a n d e r + 4 * (min d e : ℕ)) = 0 ∧
    0 < (v d e r : ℤ) - Δ d e r ∧
    2 * ((Δ d e r : ℤ) - v d e r) = -2 * (r : ℤ) := by
  have ha := H.witness.2.2.2.2
  have hr := H.pos
  unfold v at *
  omega

theorem width (H : Window n d e r) (hrη : 1000 * (r : ℝ) ≤ η * n)
    (h : 19 * ((d : ℝ) + e) + 6 * min (d : ℝ) (e : ℝ) ≤ (1 - η) * n) :
    η * n / 10 ≤
      ((s n d e r : ℝ) - Δ d e r - 4 * min (d : ℝ) (e : ℝ)) / 5 - Δ d e r := by
  have hs : 2 * n + r ≤ 3 * s n d e r + 2 + 2 * d + 2 * e := by
    obtain ⟨hr, hb⟩ := H
    unfold s m
    omega
  have hs' : 2 * (n : ℝ) + r ≤ 3 * (s n d e r : ℝ) + 2 + 2 * d + 2 * e := by
    exact_mod_cast hs
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast H.pos
  unfold Δ
  push_cast
  linarith

/-- The corrected degree calculation before passing to the actual factors. -/
theorem residual_budget (H : Window n d e r) :
    2 * n + 2 * r - 2 - (a n d e r + v d e r) =
      n - d - e + m n d e r - 8 * r - 2 ∧
    2 * n + 2 * r - 2 - (a n d e r + v d e r) ≤ 4 * m n d e r - 7 * r - 2 := by
  have ht := H.witness.2.2.1
  have hn := H.degree_lt
  have hm := H.rounding.2.2.1
  have hs := H.rounding.2.2.2.2.1
  unfold Δ at ht
  omega

/-- No subtraction is truncated in this version of the residual bound. -/
theorem residual (H : Window n d e r) {u w : ℕ}
    (h : u + w + (a n d e r + v d e r) + 2 ≤ 2 * n + 2 * r) :
    u + w + 7 * r + 2 ≤ 4 * m n d e r := by
  have ht := H.witness.2.2.1
  have hn := H.degree_lt
  have hm := H.rounding.2.2.1
  have hs := H.rounding.2.2.2.2.1
  unfold Δ at ht
  omega

/-- Apply the corrected budget to the actual remaining factors. The two
nonvanishing hypotheses keep zero Wronskians out of this step. -/
theorem residual_factors (H : Window n d e r)
    {M D π F₁ F₂ Z Y U V : Polynomial (ZMod 3)} {lam : ZMod 3}
    (hD : D.natDegree = d) (hM : M.natDegree = e) (hr : π.natDegree = r)
    (hf : F₁.natDegree = n - d) (hg : F₂.natDegree = n - e)
    (hz : Z.natDegree = a n d e r) (hy : Y.natDegree = v d e r)
    (h₁ : W (M * π) F₁ = Z * U) (h₂ : W (C lam * D * π) F₂ = Y * V)
    (h₁₀ : W (M * π) F₁ ≠ 0) (h₂₀ : W (C lam * D * π) F₂ ≠ 0) :
    U.natDegree + V.natDegree + 7 * r + 2 ≤ 4 * m n d e r := by
  have hb := W_pair_natDegree_le H.degree_lt hD hM hr hf hg lam
  rw [h₁] at h₁₀ hb
  rw [h₂] at h₂₀ hb
  rw [natDegree_mul (left_ne_zero_of_mul h₁₀) (right_ne_zero_of_mul h₁₀),
    natDegree_mul (left_ne_zero_of_mul h₂₀) (right_ne_zero_of_mul h₂₀), hz, hy] at hb
  apply H.residual
  omega

end Window

end Chowla02

/- BadAxis -/
namespace Chowla02

open Polynomial Finset

variable {r : ℕ} {I : Finset (Polynomial (ZMod 3))}
variable {p M B F G : Polynomial (ZMod 3)}

/-- Exact divisibility test, before using separability or coprimality. -/
theorem axis_dvd_W :
    p ∣ W (M * p) F ↔ p ∣ M * derivative p * F := by
  have he : W (M * p) F = p * W M F - M * derivative p * F := by
    simp only [W, hasseDeriv_one, derivative_mul]
    ring
  rw [he, dvd_sub_right (dvd_mul_right p (W M F))]

theorem axis_dvd_W_iff (hc : IsCoprime p (M * derivative p)) :
    p ∣ W (M * p) F ↔ p ∣ F :=
  axis_dvd_W.trans hc.dvd_mul_left_iff

theorem axis_dvd_of_W_zero (hc : IsCoprime p (M * derivative p))
    (hw : W (M * p) F = 0) : p ∣ F :=
  (axis_dvd_W_iff hc).mp (hw.symm ▸ dvd_zero p)

/-- Over the finite field the derivative factor is harmless for every
irreducible axis, even one dividing M. -/
theorem axis_dvd_W_iff_mul (hp : Irreducible p) :
    p ∣ W (M * p) F ↔ p ∣ M * F := by
  have hs : IsCoprime p (derivative p) := PerfectField.separable_of_irreducible hp
  rw [axis_dvd_W, mul_right_comm, hs.dvd_mul_right_iff]

/-- Distinct monic irreducibles have a product dividing F whenever each
does, so each member consumes r degrees. -/
theorem axis_card_le (hr : 0 < r) (hF : F ≠ 0)
    (hI : ∀ p ∈ I, p.Monic ∧ Irreducible p ∧ p.natDegree = r)
    (hd : ∀ p ∈ I, p ∣ F) :
    I.card ≤ F.natDegree / r := by
  have hprod : (∏ p ∈ I, p) ∣ F := by
    refine Finset.prod_dvd_of_coprime (fun p hp q hq hpq => ?_) hd
    obtain ⟨hpm, hpi, hpr⟩ := hI p hp
    obtain ⟨hqm, _, hqr⟩ := hI q hq
    apply hpi.coprime_iff_not_dvd.mpr
    intro hdvd
    exact hpq (eq_of_monic_of_dvd_of_natDegree_le hpm hqm hdvd
      (hqr.trans hpr.symm).le).symm
  apply (Nat.le_div_iff_mul_le hr).mpr
  calc
    I.card * r = ∑ _p ∈ I, r := by simp
    _ = ∑ p ∈ I, p.natDegree :=
      sum_congr rfl fun p hp => (hI p hp).2.2.symm
    _ = (∏ p ∈ I, p).natDegree :=
      (natDegree_prod I (fun p => p) (fun p hp => (hI p hp).1.ne_zero)).symm
    _ ≤ F.natDegree := Polynomial.natDegree_le_of_dvd hprod hF

noncomputable def badAxes (I : Finset (Polynomial (ZMod 3))) (M F : Polynomial (ZMod 3)) :
    Finset (Polynomial (ZMod 3)) := by
  classical
  exact I.filter fun p => p ∣ W (M * p) F

theorem mem_badAxes : p ∈ badAxes I M F ↔ p ∈ I ∧ p ∣ W (M * p) F := by
  classical
  exact mem_filter

theorem badAxes_card (hr : 0 < r) (hF : F ≠ 0)
    (hI : ∀ p ∈ I, p.Monic ∧ Irreducible p ∧ p.natDegree = r)
    (hc : ∀ p ∈ I, IsCoprime p (M * derivative p)) :
    (badAxes I M F).card ≤ F.natDegree / r := by
  refine axis_card_le hr hF (fun p hp => hI p (mem_badAxes.mp hp).1) ?_
  intro p hp
  obtain ⟨hi, hw⟩ := mem_badAxes.mp hp
  exact (axis_dvd_W_iff (hc p hi)).mp hw

/-- For axes avoiding the two leading multipliers the union is controlled
by the product F·G alone. This also covers either Wronskian being zero. -/
theorem badAxes_union_card (hr : 0 < r) (hF : F ≠ 0) (hG : G ≠ 0)
    (hI : ∀ p ∈ I, p.Monic ∧ Irreducible p ∧ p.natDegree = r)
    (hc : ∀ p ∈ I, ¬ p ∣ M * B) :
    (badAxes I M F ∪ badAxes I B G).card ≤ (F.natDegree + G.natDegree) / r := by
  rw [← natDegree_mul hF hG]
  refine axis_card_le hr (mul_ne_zero hF hG) ?_ ?_
  · intro p hp
    rcases mem_union.mp hp with hp | hp <;> exact hI p (mem_badAxes.mp hp).1
  intro p hp
  rcases mem_union.mp hp with hp | hp
  · obtain ⟨hi, hw⟩ := mem_badAxes.mp hp
    have hpi := (hI p hi).2.1
    have hpm := (hpi.coprime_iff_not_dvd.mpr (hc p hi)).of_mul_right_left
    exact (hpm.dvd_of_dvd_mul_left ((axis_dvd_W_iff_mul hpi).mp hw)).mul_right G
  · obtain ⟨hi, hw⟩ := mem_badAxes.mp hp
    have hpi := (hI p hi).2.1
    have hpb := (hpi.coprime_iff_not_dvd.mpr (hc p hi)).of_mul_right_right
    exact (hpb.dvd_of_dvd_mul_left ((axis_dvd_W_iff_mul hpi).mp hw)).mul_left F

/-- No multiplier exclusions are needed when their degrees are included.
Only the sum has the bound 2n for an asymmetric pair (d,e). -/
theorem badAxes_union_full_card {n : ℕ} (hr : 0 < r)
    (hMF : M * F ≠ 0) (hBG : B * G ≠ 0)
    (hdeg : (M * F).natDegree + (B * G).natDegree ≤ 2 * n)
    (hI : ∀ p ∈ I, p.Monic ∧ Irreducible p ∧ p.natDegree = r) :
    (badAxes I M F ∪ badAxes I B G).card ≤ 2 * n / r := by
  refine le_trans (axis_card_le hr (mul_ne_zero hMF hBG) ?_ ?_)
    (Nat.div_le_div_right (natDegree_mul_le.trans hdeg))
  · intro p hp
    rcases mem_union.mp hp with hp | hp <;> exact hI p (mem_badAxes.mp hp).1
  intro p hp
  rcases mem_union.mp hp with hp | hp
  · obtain ⟨hi, hw⟩ := mem_badAxes.mp hp
    exact ((axis_dvd_W_iff_mul (hI p hi).2.1).mp hw).mul_right (B * G)
  · obtain ⟨hi, hw⟩ := mem_badAxes.mp hp
    exact ((axis_dvd_W_iff_mul (hI p hi).2.1).mp hw).mul_left (M * F)

/-- In the Task 02 degree pattern no coprimality prefilter is needed. -/
theorem badAxes_progression_card {n d e : ℕ} (hr : 0 < r) (hne : d + e ≤ n)
    (hM : M ≠ 0) (hB : B ≠ 0) (hF : F ≠ 0) (hG : G ≠ 0)
    (hm : M.natDegree = e) (hb : B.natDegree = d)
    (hf : F.natDegree = n - d) (hg : G.natDegree = n - e)
    (hI : ∀ p ∈ I, p.Monic ∧ Irreducible p ∧ p.natDegree = r) :
    (badAxes I M F ∪ badAxes I B G).card ≤ 2 * n / r := by
  apply badAxes_union_full_card hr (mul_ne_zero hM hF) (mul_ne_zero hB hG) _ hI
  rw [natDegree_mul hM hF, natDegree_mul hB hG]
  omega

/-- A family larger than 3n/r admits an axis avoiding both Wronskians
and the target. The conclusion also excludes the zero Wronskian case. -/
theorem exists_good_axis {n : ℕ} {h : Polynomial (ZMod 3)} (hr : 0 < r)
    (hMF : M * F ≠ 0) (hBG : B * G ≠ 0) (hh : h ≠ 0)
    (hdeg : (M * F).natDegree + (B * G).natDegree ≤ 2 * n)
    (ht : h.natDegree ≤ n)
    (hI : ∀ p ∈ I, p.Monic ∧ Irreducible p ∧ p.natDegree = r)
    (hcard : 3 * n / r < I.card) :
    ∃ p ∈ I, ¬ p ∣ h ∧ ¬ p ∣ W (M * p) F ∧ ¬ p ∣ W (B * p) G := by
  classical
  by_contra! hfail
  have hd : ∀ p ∈ I, p ∣ M * F * (B * G) * h := by
    intro p hp
    by_cases ht' : p ∣ h
    · exact ht'.mul_left _
    have hpi := (hI p hp).2.1
    by_cases hw : p ∣ W (M * p) F
    · exact (((axis_dvd_W_iff_mul hpi).mp hw).mul_right (B * G)).mul_right h
    have hw' : p ∣ W (B * p) G := hfail p hp ht' hw
    exact (((axis_dvd_W_iff_mul hpi).mp hw').mul_left (M * F)).mul_right h
  apply hcard.not_ge
  refine le_trans (axis_card_le hr (mul_ne_zero (mul_ne_zero hMF hBG) hh) hI hd)
    (Nat.div_le_div_right ?_)
  rw [natDegree_mul (mul_ne_zero hMF hBG) hh, natDegree_mul hMF hBG]
  omega

end Chowla02

/- Transfer -/
namespace Chowla02

open Finset

/-- A mean square error bound suffices for replacing the constant weight by a cover. -/
theorem cover_error {α : Type*} (S : Finset α) (f A : α → ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hf : ∀ x ∈ S, ‖f x‖ ≤ 1)
    (herr : ∑ x ∈ S, ‖1 - A x‖ ^ 2 ≤ (S.card : ℝ) * ε ^ 2) :
    ‖∑ x ∈ S, (1 - A x) * f x‖ ≤ (S.card : ℝ) * ε := by
  calc
    _ ≤ ∑ x ∈ S, ‖(1 - A x) * f x‖ := norm_sum_le _ _
    _ ≤ ∑ x ∈ S, ‖1 - A x‖ := by
      refine sum_le_sum fun x hx => ?_
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hf x hx)
    _ ≤ _ := by
      apply (sq_le_sq₀ (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)).mp
      calc
        _ ≤ (S.card : ℝ) * ∑ x ∈ S, ‖1 - A x‖ ^ 2 := by
          simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun x => ‖1 - A x‖)
        _ ≤ (S.card : ℝ) * (S.card * ε ^ 2) :=
          mul_le_mul_of_nonneg_left herr (by positivity)
        _ = _ := by ring

/-- Average over an entire family of axes before measuring the error.
Only the weight attached to the current axis must be translation invariant. -/
theorem axis_transfer {α ι β : Type*} (S : Finset α) (I : Finset ι) (B : Finset β)
    (τ : ι → β → α → α) (w : ι → α → ℂ) (f : α → ℂ) {ε δ : ℝ}
    (hB : B.Nonempty) (hε : 0 ≤ ε)
    (hf : ∀ x ∈ S, ‖f x‖ ≤ 1)
    (hperm : ∀ i ∈ I, ∀ b ∈ B, ∀ g : α → ℂ, ∑ x ∈ S, g (τ i b x) = ∑ x ∈ S, g x)
    (hinv : ∀ i ∈ I, ∀ b ∈ B, ∀ x ∈ S, w i (τ i b x) = w i x)
    (herr : ∑ x ∈ S, ‖1 - ∑ i ∈ I, w i x‖ ^ 2 ≤ (S.card : ℝ) * ε ^ 2)
    (hlocal : ∑ i ∈ I, ∑ x ∈ S, ‖w i x‖ * ‖∑ b ∈ B, f (τ i b x)‖ ≤
      (B.card : ℝ) * (S.card * δ)) :
    ‖∑ x ∈ S, f x‖ ≤ (S.card : ℝ) * (ε + δ) := by
  let A x := ∑ i ∈ I, w i x
  have havg : (B.card : ℂ) * (∑ x ∈ S, A x * f x) =
      ∑ i ∈ I, ∑ x ∈ S, w i x * ∑ b ∈ B, f (τ i b x) := by
    unfold A
    simp only [sum_mul]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    simp only [mul_sum]
    rw [sum_comm (s := S) (t := B)]
    calc
      _ = ∑ _b ∈ B, ∑ x ∈ S, w i x * f x := by simp [mul_sum]
      _ = _ := by
        refine sum_congr rfl fun b hb => ?_
        rw [← hperm i hi b hb (fun x => w i x * f x)]
        exact sum_congr rfl fun x hx => by rw [hinv i hi b hb x hx]
  have hweighted : ‖∑ x ∈ S, A x * f x‖ ≤ (S.card : ℝ) * δ := by
    apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (card_pos.mpr hB) : 0 < (B.card : ℝ))).mp
    rw [← Complex.norm_natCast B.card, ← norm_mul, havg, Complex.norm_natCast]
    refine (norm_sum_le _ _).trans (le_trans ?_ hlocal)
    refine sum_le_sum fun i _ => ?_
    simpa only [norm_mul] using
      norm_sum_le S (fun x => w i x * ∑ b ∈ B, f (τ i b x))
  have hsplit : ∑ x ∈ S, f x = (∑ x ∈ S, (1 - A x) * f x) + ∑ x ∈ S, A x * f x := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [hsplit, mul_add]
  exact (norm_add_le _ _).trans (add_le_add (cover_error S f A hε hf herr) hweighted)

end Chowla02

/- Fiber -/
namespace Chowla02
open Polynomial Finset

abbrev R3 := Polynomial (ZMod 3)

def IsMobius3 (mu : R3 → ℤ) : Prop :=
  (∀ f : Polynomial (ZMod 3),
          (f = 0 → mu f = 0) ∧
          (f ≠ 0 →
            (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
            (¬ Squarefree f → mu f = 0)))

theorem mu_bound {mu : R3 → ℤ} (hmu : IsMobius3 mu) (x : R3) : ‖(mu x : ℂ)‖ ≤ 1 := by
  by_cases h : x = 0
  · rw [(hmu x).1 h]; simp
  by_cases hs : Squarefree x
  · rw [((hmu x).2 h).1 hs]; simp
  · rw [((hmu x).2 h).2 hs]; simp

noncomputable def twist (N : ℕ) (mu : R3 → ℤ) (M L a b : R3) (ψ : R3 → ℂ) (x : R3) : ℂ :=
  ψ (x - X ^ N) * (mu (M*x+a) : ℂ) * (mu (L*x+b) : ℂ)

theorem twist_bound {N : ℕ} {mu : R3 → ℤ} {M L a b : R3} {ψ : R3 → ℂ}
    (hmu : IsMobius3 mu) (hψ : ∀ u, ‖ψ u‖ = 1) (x : R3) :
    ‖twist N mu M L a b ψ x‖ ≤ 1 := by
  rw [twist, norm_mul, norm_mul, hψ, one_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (mu_bound hmu _)).trans (mu_bound hmu _)

theorem monic_translate {N : ℕ} {S : Finset R3}
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = N) (u : R3) (hu : u.degree < N)
    (g : R3 → ℂ) : ∑ x ∈ S, g (x + u) = ∑ x ∈ S, g x := by
  have mem (v x : R3) (hv : v.degree < N) (hx : x ∈ S) : x + v ∈ S := by
    obtain ⟨hm, hd⟩ := (hS x).mp hx
    have hlt : v.degree < x.degree := by rwa [degree_eq_natDegree hm.ne_zero, hd]
    exact (hS _).mpr ⟨hm.add_of_left hlt, (natDegree_add_eq_left_of_degree_lt hlt).trans hd⟩
  refine sum_bij (fun x _ => x + u) (fun x hx => mem u x hu hx)
    (fun _ _ _ _ h => add_right_cancel h) ?_ (fun _ _ => rfl)
  intro x hx
  exact ⟨x + -u, mem (-u) x (by simpa using hu) hx, by simp⟩

theorem normalize_box {N : ℕ} {S : Finset R3}
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = N) {f : R3 → ℂ} {A : ℝ}
    (hb : ‖∑ x ∈ S, f x‖ ≤ (S.card : ℝ) * A) :
    ‖((3 : ℂ)^N)⁻¹ * ∑ x ∈ S, f x‖ ≤ A := by
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat]
  apply (inv_mul_le_iff₀ (by positivity : (0 : ℝ) < 3^N)).mpr
  simpa only [monicBoxCard hS, Nat.cast_pow, Nat.cast_ofNat] using hb

theorem trivial_twist_bound {N : ℕ} {S : Finset R3} {mu : R3 → ℤ} {M L a b : R3} {ψ : R3 → ℂ}
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = N)
    (hmu : IsMobius3 mu) (hψ : ∀ u, ‖ψ u‖ = 1) :
    ‖((3 : ℂ)^N)⁻¹ * ∑ x ∈ S, twist N mu M L a b ψ x‖ ≤ 1 := by
  apply normalize_box hS
  refine (norm_sum_le _ _).trans ?_
  simpa only [nsmul_eq_mul] using
    sum_le_card_nsmul S (fun x => ‖twist N mu M L a b ψ x‖) 1
      (fun x _ => twist_bound hmu hψ x)

/-- Coefficients may vary with the axis, but depend on x only via its two Wronskians. -/
noncomputable def weight (M L a b : R3) (ρ : R3 → R3 → R3 → ℂ) (p x : R3) : ℂ :=
  ρ p (W (M*p) (M*x+a)) (W (L*p) (L*x+b))

noncomputable def shortSum (mu : R3 → ℤ) (M L a b : R3) (ψ : R3 → ℂ)
    (B : Finset R3) (p x : R3) : ℂ :=
  ∑ z ∈ B, ψ (p*z^3) * (mu (M*x+a + M*p*z^3) : ℂ) * (mu (L*x+b + L*p*z^3) : ℂ)

theorem shortSum_norm (N : ℕ) (mu : R3 → ℤ) (M L a b : R3) {ψ : R3 → ℂ}
    (hadd : ∀ u v, ψ (u+v) = ψ u * ψ v) (hψ : ∀ u, ‖ψ u‖ = 1)
    (B : Finset R3) (p x : R3) :
    ‖∑ z ∈ B, twist N mu M L a b ψ (x + p*z^3)‖ = ‖shortSum mu M L a b ψ B p x‖ := by
  have heq : ∑ z ∈ B, twist N mu M L a b ψ (x + p*z^3) =
      ψ (x - X^N) * shortSum mu M L a b ψ B p x := by
    rw [shortSum, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [twist, show x + p*z^3 - X^N = x - X^N + p*z^3 by ring, hadd,
      show M*(x+p*z^3)+a = M*x+a + M*p*z^3 by ring,
      show L*(x+p*z^3)+b = L*x+b + L*p*z^3 by ring]
    simp only [mul_assoc]
  rw [heq, norm_mul, hψ, one_mul]

/-- The first estimate only needs the distribution of the Wronskians.
In the second the additive twist is now a function of z alone. -/
def AxisEstimate (N : ℕ) (S : Finset R3) (mu : R3 → ℤ)
    (M L a b : R3) (ψ : R3 → ℂ) (ε : ℝ) : Prop :=
  ∃ (I B : Finset R3) (ρ : R3 → R3 → R3 → ℂ), B.Nonempty ∧
    (∀ p ∈ I, ∀ z ∈ B, (p*z^3).degree < N) ∧
    (∑ x ∈ S, ‖1 - ∑ p ∈ I, weight M L a b ρ p x‖ ^ 2 ≤ (S.card : ℝ) * ε ^ 2) ∧
    (∑ p ∈ I, ∑ x ∈ S, ‖weight M L a b ρ p x‖ * ‖shortSum mu M L a b ψ B p x‖ ≤
      (B.card : ℝ) * (S.card * ε))

theorem twist_of_axes {N : ℕ} {S : Finset R3} {mu : R3 → ℤ} {M L a b : R3} {ψ : R3 → ℂ}
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = N) (hmu : IsMobius3 mu)
    (hadd : ∀ u v, ψ (u+v) = ψ u * ψ v) (hψ : ∀ u, ‖ψ u‖ = 1)
    {ε : ℝ} (hε : 0 ≤ ε) (h : AxisEstimate N S mu M L a b ψ ε) :
    ‖((3 : ℂ)^N)⁻¹ * ∑ x ∈ S, twist N mu M L a b ψ x‖ ≤ ε + ε := by
  obtain ⟨I, B, ρ, hB, hd, he, hs⟩ := h
  apply normalize_box hS
  refine axis_transfer S I B (fun p z x => x + p*z^3) (weight M L a b ρ)
    (twist N mu M L a b ψ) hB hε (fun x _ => twist_bound hmu hψ x) ?_ ?_ he ?_
  · exact fun p hp z hz => monic_translate hS _ (hd p hp z hz)
  · intro p _ z _ x _
    obtain ⟨h₁, h₂⟩ := W_pair_shift M L x a b p z
    simp only [weight, h₁, h₂]
  · simp only [shortSum_norm N mu M L a b hadd hψ]
    exact hs

end Chowla02

/- Parseval -/
namespace Chowla02

open scoped ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G]

private theorem fourier_expand (f : G → ℂ) (χ : AddChar G ℂ) :
    (∑ x : G, χ x * f x) * conj (∑ x : G, χ x * f x) =
      ∑ x : G, ∑ y : G, χ (x - y) * (f x * conj (f y)) := by
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_mul, χ.map_sub_eq_div, div_eq_mul_inv, χ.inv_apply_eq_conj]
  ring

/-- Orthogonality leaves just the diagonal x = y. -/
theorem fourier_parseval_unscaled (f : G → ℂ) :
    ∑ χ : AddChar G ℂ, ‖∑ x : G, χ x * f x‖ ^ 2 =
      (Fintype.card G : ℝ) * ∑ x : G, ‖f x‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp_rw [fourier_expand]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, AddChar.sum_apply_eq_ite, sub_eq_zero]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · intro hx
    exact (hx (Finset.mem_univ x)).elim

theorem fourier_parseval (f : G → ℂ) :
    ∑ χ : AddChar G ℂ, ‖(Fintype.card G : ℂ)⁻¹ * ∑ x : G, χ x * f x‖ ^ 2 =
      (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ‖f x‖ ^ 2 := by
  have hn : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
  rw [← Finset.mul_sum, fourier_parseval_unscaled, sq, mul_assoc,
    inv_mul_cancel_left₀ hn]

theorem fourier_budget (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∑ χ : AddChar G ℂ, ‖(Fintype.card G : ℂ)⁻¹ * ∑ x : G, χ x * f x‖ ^ 2 ≤ 1 := by
  have hn : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [fourier_parseval]
  calc
    _ ≤ (Fintype.card G : ℝ)⁻¹ * ∑ _x : G, (1 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hn.le)
      exact Finset.sum_le_sum fun x _ => pow_le_one₀ (norm_nonneg _) (hf x)
    _ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hn.ne']

theorem fourier_exception_bound (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    {t : ℝ} (ht : 0 < t) (S : Finset (AddChar G ℂ))
    (hS : ∀ χ ∈ S, t ≤ ‖(Fintype.card G : ℂ)⁻¹ * ∑ x : G, χ x * f x‖) :
    (S.card : ℝ) * t ^ 2 ≤ 1 := by
  calc
    _ = ∑ _χ ∈ S, t ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ χ ∈ S, ‖(Fintype.card G : ℂ)⁻¹ * ∑ x : G, χ x * f x‖ ^ 2 :=
      Finset.sum_le_sum fun χ hχ => pow_le_pow_left₀ ht.le (hS χ hχ) 2
    _ ≤ ∑ χ : AddChar G ℂ, ‖(Fintype.card G : ℂ)⁻¹ * ∑ x : G, χ x * f x‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => sq_nonneg _
    _ ≤ 1 := fourier_budget f hf

end Chowla02

/- Most -/
namespace Chowla02

open Polynomial Finset

/-- Only this restriction of the character occurs in the sum. -/
def restrictTwist (N : ℕ) (ψ : R3 → ℂ) (h0 : ψ 0 = 1)
    (hadd : ∀ u v, ψ (u+v) = ψ u * ψ v) : AddChar (degreeLT (ZMod 3) N) ℂ :=
  ⟨fun x => ψ x.val, h0, fun x y => hadd x.val y.val⟩

/-- The masked Möbius product, without any additive twist. -/
noncomputable def bare (N : ℕ) (mu : R3 → ℤ) (M L a b : R3)
    (u : degreeLT (ZMod 3) N) : ℂ :=
  let x := X ^ N + u.val
  (mu (M*x+a) : ℂ) * (mu (L*x+b) : ℂ)

theorem twist_reindex {N : ℕ} {S : Finset R3} [Fintype (degreeLT (ZMod 3) N)]
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = N)
    (mu : R3 → ℤ) (M L a b : R3) (ψ : R3 → ℂ) (h0 : ψ 0 = 1)
    (hadd : ∀ u v, ψ (u+v) = ψ u * ψ v) :
    ((3 : ℂ)^N)⁻¹ * (∑ x ∈ S, twist N mu M L a b ψ x) =
      (Fintype.card (degreeLT (ZMod 3) N) : ℂ)⁻¹ * ∑ u : degreeLT (ZMod 3) N,
        restrictTwist N ψ h0 hadd u * bare N mu M L a b u := by
  have hcard := Fintype.card_congr (monicBoxEquiv hS)
  rw [Fintype.card_coe, monicBoxCard hS] at hcard
  rw [monicBoxSum hS, ← hcard, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  simp only [twist, add_sub_cancel_left, bare, mul_assoc]
  rfl

/-- For fixed affine forms, at most a 3^(-n/2) fraction of the character
group can fail the bound 3^(-n/5). No hypothesis on the shift is used. -/
theorem exponential_outside_exceptional_set
    {n d e : ℕ} (hsize : 19 * (d + e) ≤ n)
    {S : Finset R3} (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = n-d-e)
    {mu : R3 → ℤ} (hmu : IsMobius3 mu) (M L a b : R3) :
    ∃ E : Finset (AddChar (degreeLT (ZMod 3) (n-d-e)) ℂ),
      (E.card : ℝ) * 3 ^ ((n : ℝ) / 2) ≤ (3 : ℝ) ^ (n-d-e) ∧
      ∀ (ψ : R3 → ℂ) (h0 : ψ 0 = 1) (hadd : ∀ u v, ψ (u+v) = ψ u * ψ v),
        restrictTwist (n-d-e) ψ h0 hadd ∉ E →
        ‖((3 : ℂ)^(n-d-e))⁻¹ * ∑ x ∈ S, twist (n-d-e) mu M L a b ψ x‖ ≤
          (3 : ℝ) ^ (-((n : ℝ) / 5)) := by
  classical
  let N := n-d-e
  let G := degreeLT (ZMod 3) N
  let _ := boxFintype N
  let f := bare N mu M L a b
  have hf : ∀ x, ‖f x‖ ≤ 1 := by
    intro x
    simp only [f, bare, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (mu_bound hmu _)).trans (mu_bound hmu _)
  let t := (3 : ℝ) ^ (-((n : ℝ)/5))
  have ht : 0 < t := by unfold t; positivity
  let E := univ.filter (fun χ : AddChar G ℂ =>
    t ≤ ‖(Fintype.card G : ℂ)⁻¹ * ∑ x : G, χ x * f x‖)
  refine ⟨E, ?_, ?_⟩
  · have hE := fourier_exception_bound f hf ht E (fun _ h => (mem_filter.mp h).2)
    have hnum : 9 * n ≤ 10 * (n-d-e) := by omega
    have hnum' : 9 * (n : ℝ) ≤ 10 * ((n-d-e : ℕ) : ℝ) := by exact_mod_cast hnum
    apply (mul_le_mul_iff_left₀ (pow_pos ht 2)).mp
    rw [mul_right_comm]
    refine (mul_le_mul_of_nonneg_right hE (by positivity)).trans ?_
    unfold t
    rw [one_mul, ← Real.rpow_natCast, sq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · intro ψ h0 hadd hgood
    rw [twist_reindex hS mu M L a b ψ h0 hadd]
    apply le_of_not_ge
    exact fun h => hgood (mem_filter.mpr ⟨mem_univ _, h⟩)

end Chowla02

/- AxisRank -/
namespace Chowla02

open Polynomial Module

variable {r k : ℕ} {U : Type*} [AddCommGroup U] [Module (ZMod 3) U]

/-- The lower r coefficients constitute an r-dimensional vector space. -/
theorem axis_finrank (r : ℕ) :
    finrank (ZMod 3) (degreeLT (ZMod 3) r) = r := by
  rw [(degreeLTEquiv (ZMod 3) r).finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- A family of distinct coefficient vectors in one affine fiber embeds
in the kernel by subtraction of a single vector from the family. -/
theorem axis_index_card {α : Type*} (I : Finset α)
    (u : I → degreeLT (ZMod 3) r) (hu : Function.Injective u)
    (H : degreeLT (ZMod 3) r →ₗ[ZMod 3] U) (y : U)
    (hk : k ≤ finrank (ZMod 3) H.range) (hI : ∀ i, H (u i) = y) :
    I.card ≤ 3 ^ (r - k) := by
  classical
  rcases I.eq_empty_or_nonempty with h | ⟨i, hi⟩
  · simp [h]
  let _ := boxFintype r
  let _ : Module.Finite (ZMod 3) (degreeLT (ZMod 3) r) :=
    Module.Finite.equiv (degreeLTEquiv (ZMod 3) r).symm
  let _ : Fintype H.ker := Fintype.ofFinite _
  let v : I → H.ker := fun j =>
    ⟨u j - u ⟨i, hi⟩, LinearMap.mem_ker.mpr (by rw [map_sub, hI, hI, sub_self])⟩
  have hv : Function.Injective v := by
    intro j j' he
    have he' := congrArg Subtype.val he
    exact hu (sub_left_inj.mp he')
  have hr := H.finrank_range_add_finrank_ker
  rw [axis_finrank] at hr
  calc
    I.card = Fintype.card I := (Fintype.card_coe I).symm
    _ ≤ Fintype.card H.ker := Fintype.card_le_of_injective v hv
    _ = 3 ^ finrank (ZMod 3) H.ker := by
      rw [Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card]
    _ ≤ 3 ^ (r - k) := Nat.pow_le_pow_right (by decide) (by omega)

theorem axis_fiber_card (I : Finset (degreeLT (ZMod 3) r))
    (H : degreeLT (ZMod 3) r →ₗ[ZMod 3] U) (y : U)
    (hk : k ≤ finrank (ZMod 3) H.range) (hI : ∀ i ∈ I, H i = y) :
    I.card ≤ 3 ^ (r - k) :=
  axis_index_card I Subtype.val Subtype.val_injective H y hk (fun i => hI i i.property)

/-- The family need not contain every monic polynomial. It may have been
restricted to irreducibles or have had exceptional axes removed. -/
theorem monic_axis_fiber_card (I : Finset (Polynomial (ZMod 3)))
    (hmon : ∀ p ∈ I, p.Monic ∧ p.natDegree = r)
    (H : degreeLT (ZMod 3) r →ₗ[ZMod 3] U) (y : U)
    (hk : k ≤ finrank (ZMod 3) H.range)
    (hI : ∀ p, ∀ hp : p ∈ I, H (monicEquivDegreeLT r ⟨p, hmon p hp⟩) = y) :
    I.card ≤ 3 ^ (r - k) := by
  refine axis_index_card I (fun p => monicEquivDegreeLT r ⟨p.val, hmon p p.property⟩)
    ?_ H y hk (fun p => hI p p.property)
  intro p q he
  have hv := congrArg Subtype.val ((monicEquivDegreeLT r).injective he)
  exact Subtype.ext hv

/-- A homogeneous system on the full polynomials cuts out the fiber
with right hand side -Φ(X^r) on the lower coefficients. -/
theorem monic_axis_system_card (I : Finset (Polynomial (ZMod 3)))
    (hmon : ∀ p ∈ I, p.Monic ∧ p.natDegree = r)
    (Φ : Polynomial (ZMod 3) →ₗ[ZMod 3] U)
    (hk : k ≤ finrank (ZMod 3) (Φ.comp (degreeLT (ZMod 3) r).subtype).range)
    (hI : ∀ p ∈ I, Φ p = 0) :
    I.card ≤ 3 ^ (r - k) := by
  refine monic_axis_fiber_card I hmon _ (-Φ (X ^ r)) hk ?_
  intro p hp
  let u := monicEquivDegreeLT r ⟨p, hmon p hp⟩
  have hu : X ^ r + u.val = p :=
    congrArg Subtype.val ((monicEquivDegreeLT r).symm_apply_apply ⟨p, hmon p hp⟩)
  change Φ u.val = -Φ (X ^ r)
  exact eq_neg_of_add_eq_zero_right (by rw [← map_add, hu, hI p hp])

/-- The filtered, real-valued form used in the spectral estimate. -/
theorem monic_axis_support_card (I : Finset (Polynomial (ZMod 3)))
    (hmon : ∀ p ∈ I, p.Monic ∧ p.natDegree = r)
    (Φ : Polynomial (ZMod 3) →ₗ[ZMod 3] U)
    (hk : k ≤ finrank (ZMod 3) (Φ.comp (degreeLT (ZMod 3) r).subtype).range)
    (P : Polynomial (ZMod 3) → Prop) [DecidablePred P]
    (hs : ∀ p ∈ I, P p → Φ p = 0) :
    ((I.filter P).card : ℝ) ≤ (3 : ℝ) ^ (r - k) := by
  have h := monic_axis_system_card (I.filter P)
    (fun p hp => hmon p (Finset.mem_filter.mp hp).1) Φ hk
    (fun p hp => (Finset.mem_filter.mp hp).elim (hs p))
  exact_mod_cast h

end Chowla02

/- Spectral -/
namespace Chowla02

open scoped Classical

variable {G : Type} [AddCommGroup G] [Fintype G] {ι : Type*}

/-- Normalized Fourier coefficient, with the positive character convention. -/
noncomputable def coeffHat (f : G → ℂ) (χ : AddChar G ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ x : G, χ x * f x

theorem coeffHat_sum (I : Finset ι) (w : ι → G → ℂ) (χ : AddChar G ℂ) :
    coeffHat (fun x => ∑ i ∈ I, w i x) χ = ∑ i ∈ I, coeffHat (w i) χ := by
  simp only [coeffHat, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem coeffHat_sub (f g : G → ℂ) (χ : AddChar G ℂ) :
    coeffHat (fun x => f x - g x) χ = coeffHat f χ - coeffHat g χ := by
  simp only [coeffHat, mul_sub, Finset.sum_sub_distrib]

theorem coeffHat_one_of_ne_zero {χ : AddChar G ℂ} (hχ : χ ≠ 0) :
    coeffHat (fun _ : G => 1) χ = 0 := by
  simp only [coeffHat, mul_one, AddChar.sum_eq_zero_iff_ne_zero.mpr hχ, mul_zero]

/-- A nonvanishing coefficient forces the character to kill each period of f. -/
theorem coeffHat_period {f : G → ℂ} {χ : AddChar G ℂ} (hc : coeffHat f χ ≠ 0)
    {v : G} (hv : ∀ x, f (v + x) = f x) : χ v = 1 := by
  by_contra hne
  have hz : ∑ x : G, χ x * f x = 0 := by
    apply eq_zero_of_mul_eq_self_left hne
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft v) _ _ fun x => ?_
    change χ v * (χ x * f x) = χ (v + x) * f (v + x)
    rw [hv, χ.map_add_eq_mul, mul_assoc]
  exact hc (by rw [coeffHat, hz, mul_zero])

/-- Cauchy–Schwarz restricted to the nonzero summands. -/
theorem sparse_sum_norm_sq (I : Finset ι) (a : ι → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hs : ((I.filter fun i => a i ≠ 0).card : ℝ) ≤ A) :
    ‖∑ i ∈ I, a i‖ ^ 2 ≤ A * ∑ i ∈ I, ‖a i‖ ^ 2 := by
  let J := I.filter fun i => a i ≠ 0
  have he : ∑ i ∈ J, a i = ∑ i ∈ I, a i :=
    Finset.sum_filter_of_ne (fun _ _ hn => hn)
  calc
    _ = ‖∑ i ∈ J, a i‖ ^ 2 := by rw [he]
    _ ≤ (∑ i ∈ J, ‖a i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le J a) 2
    _ ≤ (J.card : ℝ) * ∑ i ∈ J, ‖a i‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ A * ∑ i ∈ I, ‖a i‖ ^ 2 := by
      apply mul_le_mul hs _ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hA
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        sq_nonneg _

/-- Only the high frequencies need the support bound. The low frequencies
can be estimated separately, including a possible constant term. -/
theorem spectral_split (I : Finset ι) (w : ι → G → ℂ) (L : Finset (AddChar G ℂ))
    (g : G → ℂ) {A B : ℝ} (hA : 0 ≤ A)
    (hlo : ∑ χ ∈ L, ‖coeffHat g χ‖ ^ 2 ≤ B)
    (hhi : ∀ χ : AddChar G ℂ, χ ∉ L →
      ((I.filter fun i => coeffHat (w i) χ ≠ 0).card : ℝ) ≤ A)
    (heq : ∀ χ : AddChar G ℂ, χ ∉ L → ‖coeffHat g χ‖ = ‖∑ i ∈ I, coeffHat (w i) χ‖) :
    (Fintype.card G : ℝ)⁻¹ * (∑ x : G, ‖g x‖ ^ 2) ≤
      B + A * ∑ i ∈ I, (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ‖w i x‖ ^ 2 := by
  rw [← fourier_parseval]
  change ∑ χ : AddChar G ℂ, ‖coeffHat g χ‖ ^ 2 ≤ _
  rw [← Finset.sum_add_sum_compl L]
  refine add_le_add hlo ?_
  calc
    _ ≤ ∑ χ ∈ Lᶜ, A * (∑ i ∈ I, ‖coeffHat (w i) χ‖ ^ 2) := by
      refine Finset.sum_le_sum fun χ hχ => ?_
      have he := Finset.mem_compl.mp hχ
      rw [heq χ he]
      exact sparse_sum_norm_sq I (fun i => coeffHat (w i) χ) hA (hhi χ he)
    _ ≤ ∑ χ : AddChar G ℂ, A * (∑ i ∈ I, ‖coeffHat (w i) χ‖ ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
        mul_nonneg hA (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [coeffHat, fourier_parseval]

theorem spectral_sum_bound (I : Finset ι) (w : ι → G → ℂ) (L : Finset (AddChar G ℂ))
    {A B : ℝ} (hA : 0 ≤ A)
    (hlo : ∑ χ ∈ L, ‖∑ i ∈ I, coeffHat (w i) χ‖ ^ 2 ≤ B)
    (hhi : ∀ χ : AddChar G ℂ, χ ∉ L →
      ((I.filter fun i => coeffHat (w i) χ ≠ 0).card : ℝ) ≤ A) :
    (Fintype.card G : ℝ)⁻¹ * (∑ x : G, ‖∑ i ∈ I, w i x‖ ^ 2) ≤
      B + A * ∑ i ∈ I, (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ‖w i x‖ ^ 2 := by
  refine spectral_split I w L _ hA ?_ hhi ?_
  · simpa only [coeffHat_sum] using hlo
  · intro χ _
    rw [coeffHat_sum]

theorem spectral_error_bound (I : Finset ι) (w : ι → G → ℂ) (L : Finset (AddChar G ℂ))
    (hzero : 0 ∈ L) {A B : ℝ} (hA : 0 ≤ A)
    (hlo : ∑ χ ∈ L, ‖coeffHat (fun x => 1 - ∑ i ∈ I, w i x) χ‖ ^ 2 ≤ B)
    (hhi : ∀ χ : AddChar G ℂ, χ ∉ L →
      ((I.filter fun i => coeffHat (w i) χ ≠ 0).card : ℝ) ≤ A) :
    (Fintype.card G : ℝ)⁻¹ * (∑ x : G, ‖1 - ∑ i ∈ I, w i x‖ ^ 2) ≤
      B + A * ∑ i ∈ I, (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ‖w i x‖ ^ 2 := by
  refine spectral_split I w L _ hA hlo hhi ?_
  intro χ hχ
  have hn : χ ≠ 0 := fun h => hχ (h.symm ▸ hzero)
  rw [coeffHat_sub, coeffHat_one_of_ne_zero hn, zero_sub, norm_neg, coeffHat_sum]

end Chowla02

/- Phase -/
namespace Chowla02

open Polynomial Finset

noncomputable abbrev V3 (N : ℕ) := degreeLT (ZMod 3) N

/-- Regard a complex additive character as an F₃-linear functional. -/
noncomputable def lineChar {G : Type} [AddCommGroup G] [Module (ZMod 3) G]
    (χ : AddChar G ℂ) (x : G) : AddChar (ZMod 3) ℂ :=
  ⟨fun a => χ (a • x), by simp, fun a b => by rw [add_smul, χ.map_add_eq_mul]⟩

noncomputable def phase {G : Type} [AddCommGroup G] [Module (ZMod 3) G]
    (χ : AddChar G ℂ) : G →ₗ[ZMod 3] ZMod 3 :=
  let F : G →+ AddChar (ZMod 3) ℂ :=
    { toFun := lineChar χ
      map_zero' := by ext a; simp [lineChar]
      map_add' := by
        intro x y
        ext a
        simp only [lineChar, smul_add, χ.map_add_eq_mul, AddChar.add_apply]
        rfl }
  ((AddChar.zmodAddEquiv (n := 3)).symm.toAddMonoidHom.comp F).toZModLinearMap 3

theorem phase_zero_iff {G : Type} [AddCommGroup G] [Module (ZMod 3) G]
    (χ : AddChar G ℂ) (x : G) : phase χ x = 0 ↔ χ x = 1 := by
  change (AddChar.zmodAddEquiv (n := 3)).symm (lineChar χ x) = 0 ↔ _
  rw [map_eq_zero_iff _ (AddChar.zmodAddEquiv (n := 3)).symm.injective]
  constructor
  · intro h
    have h1 : χ ((1 : ZMod 3) • x) = 1 := congrArg (fun ψ => ψ (1 : ZMod 3)) h
    rwa [one_smul] at h1
  · intro hx
    ext a
    change χ (a • x) = 1
    have hs : a • x = a.val • x := by
      calc
        _ = (a.val : ZMod 3) • x := by rw [ZMod.natCast_zmod_val]
        _ = _ := Nat.cast_smul_eq_nsmul _ _ _
    rw [hs, χ.map_nsmul_eq_pow, hx, one_pow]

/-- Projection onto the first N coefficients. -/
noncomputable def lowPart (N : ℕ) : R3 →ₗ[ZMod 3] V3 N :=
  (degreeLTEquiv (ZMod 3) N).symm.toLinearMap.comp
    (LinearMap.pi fun i : Fin N => lcoeff (ZMod 3) i.val)

theorem lowPart_eq {N : ℕ} {u : R3} (hu : u.degree < N) :
    (lowPart N u).val = u := by
  let p : V3 N := ⟨u, mem_degreeLT.mpr hu⟩
  change ((degreeLTEquiv (ZMod 3) N).symm (degreeLTEquiv (ZMod 3) N p)).val = _
  rw [LinearEquiv.symm_apply_apply]

/-- Column j evaluates the phase on the cubic monomial shift p T^(3j). -/
noncomputable def axisMap {N : ℕ} (m : ℕ) (χ : AddChar (V3 N) ℂ) :
    R3 →ₗ[ZMod 3] (Fin m → ZMod 3) :=
  LinearMap.pi (fun j : Fin m =>
    (phase χ).comp ((lowPart N).comp (LinearMap.mulRight (ZMod 3) (((X : R3)^j.val) ^ 3))))

noncomputable def hankel {N : ℕ} (r m : ℕ) (χ : AddChar (V3 N) ℂ) :
    V3 r →ₗ[ZMod 3] (Fin m → ZMod 3) :=
  (axisMap m χ).comp (degreeLT (ZMod 3) r).subtype

theorem phase_of_invariant {G : Type} [AddCommGroup G] [Module (ZMod 3) G] [Fintype G]
    (χ : AddChar G ℂ) (w : G → ℂ) (t : G) (hinv : ∀ x, w (x + t) = w x)
    (hne : (Fintype.card G : ℂ)⁻¹ * ∑ x : G, χ x * w x ≠ 0) :
    phase χ t = 0 := by
  have hs : ∑ x : G, χ x * w x ≠ 0 := right_ne_zero_of_mul hne
  apply (phase_zero_iff χ t).mpr
  apply mul_left_cancel₀ hs
  rw [mul_one, sum_mul]
  calc
    _ = ∑ x : G, χ (x + t) * w (x + t) := by
      exact sum_congr rfl fun x _ => by rw [χ.map_add_eq_mul, hinv]; ring
    _ = _ := Equiv.sum_comp (Equiv.addRight t) (fun x => χ x * w x)

noncomputable def boxWeight (N : ℕ) (M L a b : R3) (ρ : R3 → R3 → R3 → ℂ)
    (p : R3) (x : V3 N) : ℂ := weight M L a b ρ p (X ^ N + x.val)


theorem boxWeight_translate {N : ℕ}
    (M L a b : R3) (ρ : R3 → R3 → R3 → ℂ) (p z : R3)
    (hdeg : (p*z^3).degree < N) (u : V3 N) :
    boxWeight N M L a b ρ p (u + lowPart N (p*z^3)) = boxWeight N M L a b ρ p u := by
  obtain ⟨h₁, h₂⟩ := W_pair_shift M L (X ^ N + u.val) a b p z
  unfold boxWeight
  rw [Submodule.coe_add, lowPart_eq hdeg, ← add_assoc]
  unfold weight
  rw [h₁, h₂]

theorem axisMap_apply {N m : ℕ} (χ : AddChar (V3 N) ℂ) (p : R3) (j : Fin m) :
    axisMap m χ p j = phase χ (lowPart N (p*((X : R3)^j.val)^3)) := rfl

theorem support_axisMap {N m : ℕ} [Fintype (V3 N)] (χ : AddChar (V3 N) ℂ)
    (M L a b : R3) (ρ : R3 → R3 → R3 → ℂ) (p : R3)
    (hdeg : ∀ z : R3, z.degree < m → (p * z ^ 3).degree < N)
    (hne : (Fintype.card (V3 N) : ℂ)⁻¹ *
      ∑ x : V3 N, χ x * boxWeight N M L a b ρ p x ≠ 0) :
    axisMap m χ p = 0 := by
  funext j
  rw [axisMap_apply, Pi.zero_apply]
  have hz : ((X : R3)^j.val).degree < ↑m := by
    rw [degree_X_pow]
    exact WithBot.coe_lt_coe.mpr j.isLt
  exact phase_of_invariant χ (boxWeight N M L a b ρ p) _
    (boxWeight_translate M L a b ρ p _ (hdeg _ hz)) hne

end Chowla02

/- High -/
namespace Chowla02

open Polynomial Finset
open scoped Classical

variable {N r m k : ℕ} [Fintype (V3 N)]

/-- The zero frequency is always kept, even at the endpoint k = 0. -/
noncomputable def lowFrequencies (N r m k : ℕ) [Fintype (V3 N)] :
    Finset (AddChar (V3 N) ℂ) :=
  univ.filter fun χ => χ = 0 ∨ Module.finrank (ZMod 3) (hankel r m χ).range < k

theorem sparse_axis_support (I : Finset R3)
    (hmon : ∀ p ∈ I, p.Monic ∧ p.natDegree = r)
    (hdeg : ∀ p ∈ I, ∀ z : R3, z.degree < m → (p*z^3).degree < N)
    (M L a b : R3) (ρ : R3 → R3 → R3 → ℂ)
    (χ : AddChar (V3 N) ℂ) (hχ : χ ∉ lowFrequencies N r m k) :
    (I.filter fun p => coeffHat (boxWeight N M L a b ρ p) χ ≠ 0).card ≤ 3^(r-k) := by
  have hk : k ≤ Module.finrank (ZMod 3) (hankel r m χ).range := by
    exact le_of_not_gt (fun h => hχ (mem_filter.mpr ⟨mem_univ _, Or.inr h⟩))
  apply monic_axis_system_card _ (fun p hp => hmon p (mem_filter.mp hp).1) (axisMap m χ) hk
  intro p hp
  obtain ⟨hi, hne⟩ := mem_filter.mp hp
  exact support_axisMap χ M L a b ρ p (hdeg p hi) hne

theorem high_frequency_saving (I : Finset R3)
    (hmon : ∀ p ∈ I, p.Monic ∧ p.natDegree = r)
    (hdeg : ∀ p ∈ I, ∀ z : R3, z.degree < m → (p*z^3).degree < N)
    (M L a b : R3) (ρ : R3 → R3 → R3 → ℂ) (k : ℕ) :
    let w := boxWeight N M L a b ρ
    let err := fun u => 1 - ∑ p ∈ I, w p u
    (Fintype.card (V3 N) : ℝ)⁻¹ * (∑ u : V3 N, ‖err u‖ ^ 2) ≤
      (∑ χ ∈ lowFrequencies N r m k, ‖coeffHat err χ‖ ^ 2) +
        (3 : ℝ)^(r-k) * ∑ p ∈ I, (Fintype.card (V3 N) : ℝ)⁻¹ * ∑ u : V3 N, ‖w p u‖ ^ 2 := by
  intro w err
  refine spectral_error_bound I w (lowFrequencies N r m k)
    (mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩) (by positivity) le_rfl ?_
  intro χ hχ
  exact_mod_cast sparse_axis_support I hmon hdeg M L a b ρ χ hχ

theorem energy_monic (S : Finset R3) (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = N)
    (f : R3 → ℝ) :
    (S.card : ℝ)⁻¹ * ∑ x ∈ S, f x =
      (Fintype.card (V3 N) : ℝ)⁻¹ * ∑ u : V3 N, f (X^N + u.val) := by
  have hcard := Fintype.card_congr (monicBoxEquiv hS)
  rw [Fintype.card_coe] at hcard
  rw [← sum_coe_sort S f]
  congr 1
  · rw [hcard]
  · exact ((monicBoxEquiv hS).symm.sum_comp (fun x : S => f x.val)).symm

/-- Reduction on the actual monic box. The high-frequency loss is uniform in
the shift, the phase and the two affine forms. -/
theorem spectrum_to_cover {S : Finset R3}
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = N)
    (I : Finset R3) (hmon : ∀ p ∈ I, p.Monic ∧ p.natDegree = r)
    (hdeg : ∀ p ∈ I, ∀ z : R3, z.degree < m → (p*z^3).degree < N)
    (M L a b : R3) (ρ : R3 → R3 → R3 → ℂ) (k : ℕ) {ε : ℝ}
    (hspec :
      (∑ χ ∈ lowFrequencies N r m k, ‖coeffHat
        (fun u => 1 - ∑ p ∈ I, boxWeight N M L a b ρ p u) χ‖ ^ 2) +
        (3 : ℝ)^(r-k) * (∑ p ∈ I, (S.card : ℝ)⁻¹ *
          ∑ x ∈ S, ‖weight M L a b ρ p x‖ ^ 2) ≤ ε ^ 2) :
    ∑ x ∈ S, ‖1 - ∑ p ∈ I, weight M L a b ρ p x‖ ^ 2 ≤ (S.card : ℝ) * ε ^ 2 := by
  have hpos : (0 : ℝ) < S.card := by rw [monicBoxCard hS]; positivity
  apply (inv_mul_le_iff₀ hpos).mp
  rw [energy_monic S hS]
  simp_rw [energy_monic S hS] at hspec
  exact (high_frequency_saving I hmon hdeg M L a b ρ k).trans hspec

end Chowla02

/- LowCount -/
namespace Chowla02

/-- Count the characters that are trivial on a nonempty finite set.
The set need not be closed under addition. -/
theorem annihilator_card_mul {G : Type} [AddCommGroup G] [Fintype G]
    (H : Finset G) (S : Finset (AddChar G ℂ)) (hH : H.Nonempty)
    (hS : ∀ χ ∈ S, ∀ x ∈ H, χ x = 1) : S.card * H.card ≤ Fintype.card G := by
  classical
  let f : G → ℂ := fun x => if x ∈ H then 1 else 0
  have hf : ∑ x : G, ‖f x‖ ^ 2 = (H.card : ℝ) := by
    calc
      _ = ∑ x : G, if x ∈ H then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ H <;> simp [f, hx]
      _ = _ := by
        rw [Finset.sum_ite_mem_eq H (fun _ => (1 : ℝ)), Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum (χ : AddChar G ℂ) (hχ : χ ∈ S) :
      ∑ x : G, χ x * f x = (H.card : ℂ) := by
    simp only [f, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_mem_eq H (fun x => χ x)]
    calc
      _ = ∑ _x ∈ H, (1 : ℂ) := Finset.sum_congr rfl (hS χ hχ)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hpos : 0 < (H.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hH)
  have hle : (S.card : ℝ) * H.card * H.card ≤ (Fintype.card G : ℝ) * H.card := by
    calc
      _ = ∑ _χ ∈ S, (H.card : ℝ) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc, sq]
      _ = ∑ χ ∈ S, ‖∑ x : G, χ x * f x‖ ^ 2 := by
        refine Finset.sum_congr rfl fun χ hχ => ?_
        rw [hsum χ hχ, Complex.norm_natCast]
      _ ≤ ∑ χ : AddChar G ℂ, ‖∑ x : G, χ x * f x‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => sq_nonneg _
      _ = _ := by rw [fourier_parseval_unscaled, hf]
  exact_mod_cast (mul_le_mul_iff_left₀ hpos).mp hle

theorem degreeLT_card_three (j : ℕ) [Fintype (Polynomial.degreeLT (ZMod 3) j)] :
    Fintype.card (Polynomial.degreeLT (ZMod 3) j) = 3 ^ j := by
  rw [Fintype.card_congr (Polynomial.degreeLTEquiv (ZMod 3) j).toEquiv,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Multiplication by ρ embeds the L-dimensional box in the N-dimensional
box. Parseval applied to its indicator bounds the size of its annihilator. -/
theorem low_count {N L : ℕ} [Fintype (Polynomial.degreeLT (ZMod 3) N)]
    {ρ : Polynomial (ZMod 3)} (hρ : ρ ≠ 0) (hdeg : ρ.natDegree + L ≤ N)
    (S : Finset (AddChar (Polynomial.degreeLT (ZMod 3) N) ℂ))
    (hS : ∀ χ ∈ S, ∀ x : Polynomial.degreeLT (ZMod 3) N,
      (∃ v : Polynomial (ZMod 3), v.degree < L ∧ x.val = ρ * v) → χ x = 1) :
    S.card ≤ 3 ^ (N - L) := by
  classical
  let _ := boxFintype L
  have hmem (v : Polynomial.degreeLT (ZMod 3) L) :
      ρ * v.val ∈ Polynomial.degreeLT (ZMod 3) N := by
    rw [Polynomial.mem_degreeLT]
    by_cases hv : v.val = 0
    · rw [hv, mul_zero, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe N
    have hvd : v.val.natDegree < L :=
      (Polynomial.natDegree_lt_iff_degree_lt hv).mpr (Polynomial.mem_degreeLT.mp v.property)
    apply (Polynomial.natDegree_lt_iff_degree_lt (mul_ne_zero hρ hv)).mp
    exact Polynomial.natDegree_mul_le.trans_lt (by omega)
  let ι : Polynomial.degreeLT (ZMod 3) L → Polynomial.degreeLT (ZMod 3) N :=
    fun v => ⟨ρ * v.val, hmem v⟩
  have hinj : Function.Injective ι := by
    intro a b h
    exact Subtype.ext (mul_left_cancel₀ hρ (congrArg Subtype.val h))
  let H := Finset.univ.image ι
  have hcard : H.card = 3 ^ L := by
    rw [show H = Finset.univ.image ι by rfl, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, degreeLT_card_three]
  have hne : H.Nonempty := Finset.univ_nonempty.image ι
  have htriv : ∀ χ ∈ S, ∀ x ∈ H, χ x = 1 := by
    intro χ hχ x hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
    exact hS χ hχ _ ⟨v.val, Polynomial.mem_degreeLT.mp v.property, rfl⟩
  have hle := annihilator_card_mul H S hne htriv
  rw [hcard, degreeLT_card_three] at hle
  apply (Nat.mul_le_mul_right_iff (show 0 < 3 ^ L by positivity)).mp
  rw [← pow_add, Nat.sub_add_cancel (show L ≤ N by omega)]
  exact hle

/-- Uniform count when the annihilating polynomial may depend on the
character. Setting k = 6r costs at most 3^(6r+1) possible witnesses. -/
theorem low_count_short {N L k : ℕ} [Fintype (Polynomial.degreeLT (ZMod 3) N)]
    (hdeg : k + L ≤ N) (S : Finset (AddChar (Polynomial.degreeLT (ZMod 3) N) ℂ))
    (hS : ∀ χ ∈ S, ∃ ρ : Polynomial (ZMod 3), ρ ≠ 0 ∧ ρ.natDegree ≤ k ∧
      ∀ x : Polynomial.degreeLT (ZMod 3) N,
        (∃ v : Polynomial (ZMod 3), v.degree < L ∧ x.val = ρ * v) → χ x = 1) :
    S.card ≤ 3 ^ (k + 1 + (N - L)) := by
  classical
  let _ := boxFintype (k + 1)
  let R := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 3) (k + 1))).filter
    fun ρ => ρ.val ≠ 0
  let T (ρ : Polynomial.degreeLT (ZMod 3) (k + 1)) :=
    S.filter fun χ => ∀ x : Polynomial.degreeLT (ZMod 3) N,
      (∃ v : Polynomial (ZMod 3), v.degree < L ∧ x.val = ρ.val * v) → χ x = 1
  have hcov : S ⊆ R.biUnion T := by
    intro χ hχ
    obtain ⟨ρ, hρ, hd, ht⟩ := hS χ hχ
    have hm : ρ ∈ Polynomial.degreeLT (ZMod 3) (k + 1) :=
      Polynomial.mem_degreeLT.mpr ((Polynomial.natDegree_lt_iff_degree_lt hρ).mp
        (Nat.lt_succ_of_le hd))
    exact Finset.mem_biUnion.mpr ⟨⟨ρ, hm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ⟩, Finset.mem_filter.mpr ⟨hχ, ht⟩⟩
  have hc (ρ : Polynomial.degreeLT (ZMod 3) (k + 1)) (hρ : ρ ∈ R) :
      (T ρ).card ≤ 3 ^ (N - L) := by
    have hn : ρ.val ≠ 0 := (Finset.mem_filter.mp hρ).2
    have hd : ρ.val.natDegree < k + 1 :=
      (Polynomial.natDegree_lt_iff_degree_lt hn).mpr (Polynomial.mem_degreeLT.mp ρ.property)
    exact low_count hn (by omega : ρ.val.natDegree + L ≤ N) (T ρ)
      (fun _ hχ => (Finset.mem_filter.mp hχ).2)
  have hR : R.card ≤ 3 ^ (k + 1) := by
    rw [← degreeLT_card_three (k + 1)]
    exact Finset.card_le_univ R
  calc
    _ ≤ (R.biUnion T).card := Finset.card_le_card hcov
    _ ≤ ∑ ρ ∈ R, (T ρ).card := Finset.card_biUnion_le
    _ ≤ ∑ _ρ ∈ R, 3 ^ (N - L) := Finset.sum_le_sum hc
    _ ≤ _ := by
      rw [Finset.sum_const, smul_eq_mul, pow_add]
      exact Nat.mul_le_mul_right _ hR

end Chowla02

/- ShortKernel -/
namespace Chowla02

open Polynomial Module

variable {r d k : ℕ} {U : Type*} [AddCommGroup U] [Module (ZMod 3) U]

/-- Multiplication by a short monomial maps the coefficient box of length
d+1 into the coefficient box of length r, including at the zero vector. -/
noncomputable def shortShift (a : ℕ) (ha : d + a < r) :
    degreeLT (ZMod 3) (d + 1) →ₗ[ZMod 3] degreeLT (ZMod 3) r :=
  LinearMap.codRestrict (degreeLT (ZMod 3) r)
    ((LinearMap.mulRight (ZMod 3) ((X : Polynomial (ZMod 3)) ^ a)).comp
      (degreeLT (ZMod 3) (d + 1)).subtype) (by
        intro p
        apply mem_degreeLT.mpr
        change (p.val * X ^ a).degree < ↑r
        by_cases hp : p.val = 0
        · simp [hp]
        have hdeg : p.val.natDegree < d + 1 :=
          (natDegree_lt_iff_degree_lt hp).mpr (mem_degreeLT.mp p.property)
        apply degree_le_natDegree.trans_lt
        apply WithBot.coe_lt_coe.mpr
        change (p.val * X ^ a).natDegree < r
        apply natDegree_mul_le.trans_lt
        rw [natDegree_X_pow]
        omega)

/-- Each shift costs at most rank(H) independent equations. Coincident
shifts are automatically counted just once. -/
theorem short_common_kernel (Φ : Polynomial (ZMod 3) →ₗ[ZMod 3] U) (A : Finset ℕ)
    (hshift : ∀ a ∈ A, d + a < r)
    (hcost : A.card * finrank (ZMod 3) (Φ.comp (degreeLT (ZMod 3) r).subtype).range ≤ d) :
    ∃ ρ : Polynomial (ZMod 3), ρ ≠ 0 ∧ ρ.natDegree ≤ d ∧
      ∀ a ∈ A, Φ (ρ * X ^ a) = 0 := by
  let H := Φ.comp (degreeLT (ZMod 3) r).subtype
  let _ : Module.Finite (ZMod 3) (degreeLT (ZMod 3) r) :=
    Module.Finite.equiv (degreeLTEquiv (ZMod 3) r).symm
  let _ : Module.Finite (ZMod 3) (degreeLT (ZMod 3) (d + 1)) :=
    Module.Finite.equiv (degreeLTEquiv (ZMod 3) (d + 1)).symm
  let T : degreeLT (ZMod 3) (d + 1) →ₗ[ZMod 3] (A → H.range) :=
    LinearMap.pi fun a : A =>
      H.rangeRestrict.comp (shortShift a.val (hshift a.val a.property))
  have hdim : finrank (ZMod 3) (A → H.range) <
      finrank (ZMod 3) (degreeLT (ZMod 3) (d + 1)) := by
    rw [axis_finrank, Module.finrank_pi_fintype]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
      using Nat.lt_succ_of_le hcost
  obtain ⟨ρ, hρ, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := T) hdim)
  have hp : ρ.val ≠ 0 := fun h => hne (Subtype.ext h)
  refine ⟨ρ.val, hp, Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hp).mpr
    (mem_degreeLT.mp ρ.property)), ?_⟩
  intro a ha
  have he := congrFun (LinearMap.mem_ker.mp hρ) ⟨a, ha⟩
  exact congrArg (fun z : H.range => z.val) he

/-- The two triples of shifts used by the low-rank Hankel argument. -/
theorem six_block_kernel (Φ : Polynomial (ZMod 3) →ₗ[ZMod 3] U)
    (hk : finrank (ZMod 3) (Φ.comp (degreeLT (ZMod 3) r).subtype).range < k)
    (hr : 6 * k + 3 ≤ r) :
    ∃ ρ : Polynomial (ZMod 3), ρ ≠ 0 ∧ ρ.natDegree ≤ 6 * k ∧
      ∀ a ∈ ({0, 1, 2, r - 6 * k - 3, r - 6 * k - 2, r - 6 * k - 1} : Finset ℕ),
        Φ (ρ * X ^ a) = 0 := by
  apply short_common_kernel (r := r)
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    omega
  · exact Nat.mul_le_mul Finset.card_le_six hk.le

/-- Two overlapping intervals, each filled by three residue classes. -/
theorem six_block_cover {m i : ℕ} (hr : 6 * k + 3 ≤ r)
    (hq : r - 6 * k - 3 ≤ 3 * m) (hi : i < 3 * m + (r - 6 * k - 3)) :
    ∃ a ∈ ({0, 1, 2, r - 6 * k - 3, r - 6 * k - 2, r - 6 * k - 1} : Finset ℕ),
      ∃ j : Fin m, i = a + 3 * j.val := by
  by_cases h : i < 3 * m
  · refine ⟨i % 3, ?_, ⟨i / 3, by omega⟩, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    · exact (Nat.mod_add_div i 3).symm
  · let q := r - 6 * k - 3
    refine ⟨q + (i - q) % 3, ?_, ⟨(i - q) / 3, by unfold q; omega⟩, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      unfold q
      omega
    · change i = q + (i - q) % 3 + 3 * ((i - q) / 3)
      rw [add_assoc, Nat.mod_add_div]
      omega

/-- For a cubic Hankel system the six kernel conditions imply vanishing
on the whole space ρ V_L, where L = 3m + r - 6k - 3. -/
theorem short_kernel_box {m : ℕ}
    (ξ : Polynomial (ZMod 3) →ₗ[ZMod 3] U)
    (Φ : Polynomial (ZMod 3) →ₗ[ZMod 3] (Fin m → U))
    (hΦ : ∀ p (j : Fin m), Φ p j = ξ (p * (X ^ j.val) ^ 3))
    (hk : finrank (ZMod 3) (Φ.comp (degreeLT (ZMod 3) r).subtype).range < k)
    (hr : 6 * k + 3 ≤ r) (hq : r - 6 * k - 3 ≤ 3 * m) :
    ∃ ρ : Polynomial (ZMod 3), ρ ≠ 0 ∧ ρ.natDegree ≤ 6 * k ∧
      ∀ v : Polynomial (ZMod 3), v.degree < ↑(3 * m + (r - 6 * k - 3)) →
        ξ (ρ * v) = 0 := by
  obtain ⟨ρ, hρ, hd, hall⟩ := six_block_kernel Φ hk hr
  have hmono (i : ℕ) (hi : i < 3 * m + (r - 6 * k - 3)) :
      ξ (ρ * X ^ i) = 0 := by
    obtain ⟨a, ha, j, rfl⟩ := six_block_cover hr hq hi
    rw [pow_add, ← mul_assoc, Nat.mul_comm 3 j.val, pow_mul, ← hΦ, hall a ha]
    rfl
  refine ⟨ρ, hρ, hd, ?_⟩
  intro v hv
  by_cases hv₀ : v = 0
  · rw [hv₀, mul_zero, map_zero]
  have hv' : v.natDegree < 3 * m + (r - 6 * k - 3) :=
    (natDegree_lt_iff_degree_lt hv₀).mpr hv
  rw [v.as_sum_range_C_mul_X_pow' hv', Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [mul_left_comm, ← smul_eq_C_mul, map_smul, hmono i (Finset.mem_range.mp hi), smul_zero]

end Chowla02

/- Low -/
namespace Chowla02

open Polynomial Finset

variable {N r m k : ℕ}

def dualLength (r m k : ℕ) : ℕ := 3*m + (r-6*k-3)

/-- A low-rank additive frequency annihilates a large polynomial ideal
intersected with the coefficient box, for a multiplier of degree at most 6k. -/
theorem low_annihilator (χ : AddChar (V3 N) ℂ)
    (hr : 6*k+3 ≤ r) (hm : r-6*k-3 ≤ 3*m)
    (hk : Module.finrank (ZMod 3) (hankel r m χ).range < k) :
    ∃ ρ : R3, ρ ≠ 0 ∧ ρ.natDegree ≤ 6*k ∧ ∀ x : V3 N,
      (∃ v : R3, v.degree < dualLength r m k ∧ x.val = ρ*v) → χ x = 1 := by
  obtain ⟨ρ, hρ, hd, he⟩ := short_kernel_box ((phase χ).comp (lowPart N))
    (axisMap m χ) (fun p j => axisMap_apply χ p j) hk hr hm
  refine ⟨ρ, hρ, hd, ?_⟩
  rintro x ⟨v, hv, hx⟩
  apply (phase_zero_iff χ x).mp
  have heq : lowPart N (ρ*v) = x := by
    apply Subtype.ext
    rw [← hx, lowPart_eq (mem_degreeLT.mp x.property)]
  rw [← heq]
  exact he v hv

theorem low_member [Fintype (V3 N)] (hr : 6*k+3 ≤ r) (hm : r-6*k-3 ≤ 3*m)
    (χ : AddChar (V3 N) ℂ) (hχ : χ ∈ lowFrequencies N r m k) :
    ∃ ρ : R3, ρ ≠ 0 ∧ ρ.natDegree ≤ 6*k ∧ ∀ x : V3 N,
      (∃ v : R3, v.degree < dualLength r m k ∧ x.val = ρ*v) → χ x = 1 := by
  classical
  rcases (mem_filter.mp hχ).2 with rfl | h
  · exact ⟨1, one_ne_zero, by simp, fun _ _ => rfl⟩
  · exact low_annihilator χ hr hm h

theorem low_card [Fintype (V3 N)] (hr : 6*k+3 ≤ r) (hm : r-6*k-3 ≤ 3*m)
    (hn : N ≤ 3*m+r) (hu : 3*m+r ≤ N+2) :
    (lowFrequencies N r m k).card ≤ 3 ^ (12*k+4) := by
  have hd : 6*k + dualLength r m k ≤ N := by unfold dualLength; omega
  refine (low_count_short hd _ (low_member hr hm)).trans ?_
  apply Nat.pow_le_pow_right (by decide)
  unfold dualLength
  omega

end Chowla02

/- Quantitative -/
namespace Chowla02

open Finset Polynomial
open scoped Classical

variable {N n d e r m k : ℕ}

theorem cover_from_local_frequency_bounds [Fintype (V3 N)]
    (hr : 6*k+3 ≤ r) (hm : r-6*k-3 ≤ 3*m)
    (hn : N ≤ 3*m+r) (hu : 3*m+r ≤ N+2)
    {S : Finset R3} (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = N)
    (I : Finset R3) (hmon : ∀ p ∈ I, p.Monic ∧ p.natDegree = r)
    (hdeg : ∀ p ∈ I, ∀ z : R3, z.degree < m → (p*z^3).degree < N)
    (M L a b : R3) (ρ : R3 → R3 → R3 → ℂ) {ε α β : ℝ}
    (hα : ∀ χ : AddChar (V3 N) ℂ,
      (∃ q : R3, q ≠ 0 ∧ q.natDegree ≤ 6*k ∧ ∀ x : V3 N,
        (∃ v : R3, v.degree < dualLength r m k ∧ x.val = q*v) → χ x = 1) →
      ‖coeffHat (fun u => 1 - ∑ p ∈ I, boxWeight N M L a b ρ p u) χ‖ ≤ α)
    (hβ : ∑ p ∈ I, (S.card : ℝ)⁻¹ * ∑ x ∈ S, ‖weight M L a b ρ p x‖^2 ≤ β)
    (hsave : (3 : ℝ)^(12*k+4) * α^2 + (3 : ℝ)^(r-k) * β ≤ ε^2) :
    ∑ x ∈ S, ‖1 - ∑ p ∈ I, weight M L a b ρ p x‖ ^ 2 ≤ (S.card : ℝ) * ε ^ 2 := by
  apply spectrum_to_cover hS I hmon hdeg M L a b ρ k
  refine le_trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hβ (by positivity))) hsave
  refine (sum_le_card_nsmul _ _ (α ^ 2) (fun χ hχ => ?_)).trans ?_
  · exact pow_le_pow_left₀ (norm_nonneg _) (hα χ (low_member hr hm χ hχ)) 2
  · rw [nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg α)
    exact_mod_cast low_card (N := N) hr hm hn hu

/-- Apply the spectral criterion within the integer window, with exactly
the length of cubic shifts from the rounding lemma. -/
theorem axis_estimate_from_spectrum
    (H : Window n d e r) (hr : 6*k+3 ≤ r)
    [Fintype (V3 (n-d-e))]
    {S : Finset R3} (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = n-d-e)
    (mu : R3 → ℤ) (M L a b : R3) (ψ : R3 → ℂ)
    (I B : Finset R3) (hmon : ∀ p ∈ I, p.Monic ∧ p.natDegree = r)
    (hB : B.Nonempty) (hshort : ∀ z ∈ B, z.degree < Window.m n d e r)
    (ρ : R3 → R3 → R3 → ℂ) {ε α β : ℝ}
    (hα : ∀ χ : AddChar (V3 (n-d-e)) ℂ,
      (∃ q : R3, q ≠ 0 ∧ q.natDegree ≤ 6*k ∧ ∀ x : V3 (n-d-e),
        (∃ v : R3, v.degree < dualLength r (Window.m n d e r) k ∧ x.val = q*v) → χ x = 1) →
      ‖coeffHat (fun u => 1 - ∑ p ∈ I, boxWeight (n-d-e) M L a b ρ p u) χ‖ ≤ α)
    (hβ : ∑ p ∈ I, (S.card : ℝ)⁻¹ * ∑ x ∈ S, ‖weight M L a b ρ p x‖^2 ≤ β)
    (hsave : (3 : ℝ)^(12*k+4) * α^2 + (3 : ℝ)^(r-k) * β ≤ ε^2)
    (hlocal : ∑ p ∈ I, ∑ x ∈ S, ‖weight M L a b ρ p x‖ * ‖shortSum mu M L a b ψ B p x‖ ≤
      (B.card : ℝ) * (S.card * ε)) :
    AxisEstimate (n-d-e) S mu M L a b ψ ε := by
  have hd (p : R3) (hp : p ∈ I) (z : R3) (hz : z.degree < Window.m n d e r) :
      (p*z^3).degree < ↑(n-d-e) := H.shift_degree (hmon p hp).2 hz
  obtain ⟨_, _, hn, hu, _, _⟩ := H.rounding
  have hbudget := H.budget
  have hm : r - 6*k - 3 ≤ 3 * Window.m n d e r := by omega
  exact ⟨I, B, ρ, hB, fun p hp z hz => hd p hp z (hshort z hz),
    cover_from_local_frequency_bounds hr hm hn hu hS I hmon hd M L a b ρ hα hβ hsave, hlocal⟩

end Chowla02

/- DualFiber -/
namespace Chowla02

open scoped Classical

variable {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

/-- The indicator of an affine zero fiber, multiplied by the target size. -/
noncomputable def normalizedHit (A : G →+ H) (b : H) (x : G) : ℂ :=
  if A x + b = 0 then (Fintype.card H : ℂ) else 0

/-- With the positive character convention the dual equation is
χ + η ∘ A = 0 and the translation factor is η b. -/
theorem coeffHat_hit (A : G →+ H) (b : H) (χ : AddChar G ℂ) :
    coeffHat (normalizedHit A b) χ =
      ∑ η : AddChar H ℂ, if χ + η.compAddMonoidHom A = 0 then η b else 0 := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    _ = (Fintype.card G : ℂ)⁻¹ * ∑ x : G, ∑ η : AddChar H ℂ,
          (χ + η.compAddMonoidHom A) x * η b := by
      unfold coeffHat
      refine congrArg ((Fintype.card G : ℂ)⁻¹ * ·) ?_
      refine Finset.sum_congr rfl fun x _ => ?_
      have he : normalizedHit A b x = ∑ η : AddChar H ℂ, η (A x + b) :=
        (AddChar.sum_apply_eq_ite (A x + b)).symm
      rw [he, Finset.mul_sum]
      refine Finset.sum_congr rfl fun η _ => ?_
      rw [AddChar.add_apply, AddChar.compAddMonoidHom_apply, η.map_add_eq_mul, mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun η _ => ?_
      rw [← Finset.sum_mul, AddChar.sum_eq_ite]
      split
      · rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
      · rw [zero_mul, mul_zero]

/-- Surjectivity gives at most one solution of the dual equation. -/
theorem coeffHat_hit_of_lift (A : G →+ H) (b : H) (χ : AddChar G ℂ)
    (η : AddChar H ℂ) (hA : Function.Surjective A)
    (hlift : χ + η.compAddMonoidHom A = 0) :
    coeffHat (normalizedHit A b) χ = η b := by
  rw [coeffHat_hit, Finset.sum_eq_single η]
  · rw [ite_eq_left hlift]
  · intro θ _ hne
    refine ite_eq_right (fun he => hne ?_)
    exact AddChar.compAddMonoidHom_injective_left A hA (add_left_cancel (he.trans hlift.symm))
  · intro hn
    exact (hn (Finset.mem_univ η)).elim

theorem coeffHat_hit_zero (A : G →+ H) (b : H) (hA : Function.Surjective A) :
    coeffHat (normalizedHit A b) 0 = 1 := by
  have he : (0 : AddChar G ℂ) + (0 : AddChar H ℂ).compAddMonoidHom A = 0 := by
    rw [zero_add]
    exact AddChar.eq_zero_iff.mpr fun _ => rfl
  exact coeffHat_hit_of_lift A b 0 0 hA he

/-- A nontrivial kernel phase forces cancellation even for a nonsurjective A. -/
theorem coeffHat_hit_of_ker (A : G →+ H) (b : H) (χ : AddChar G ℂ)
    {v : G} (hv : A v = 0) (hχ : χ v ≠ 1) :
    coeffHat (normalizedHit A b) χ = 0 := by
  by_contra hn
  apply hχ
  apply coeffHat_period hn
  intro x
  simp only [normalizedHit, map_add, hv, zero_add]

/-- If every target can be reached without changing the phase, the normalized
fiber indicator has the same coefficient as the constant function one. -/
theorem coeffHat_hit_of_phase_surj (A : G →+ H) (b : H) (χ : AddChar G ℂ)
    (hs : ∀ y : H, ∃ x : G, χ x = 1 ∧ A x = y) :
    coeffHat (normalizedHit A b) χ = if χ = 0 then 1 else 0 := by
  by_cases hχ : χ = 0
  · rw [ite_eq_left hχ, hχ]
    exact coeffHat_hit_zero A b (fun y => (hs y).imp fun _ h => h.2)
  rw [ite_eq_right hχ, coeffHat_hit]
  refine Finset.sum_eq_zero fun η _ => ?_
  refine ite_eq_right (fun he => hχ ?_)
  have hη : η = 0 := by
    apply AddChar.eq_zero_iff.mpr
    intro y
    obtain ⟨x, hx, hy⟩ := hs y
    have hh := AddChar.eq_zero_iff.mp he x
    rw [AddChar.add_apply, hx, one_mul, AddChar.compAddMonoidHom_apply, hy] at hh
    exact hh
  have hcomp : η.compAddMonoidHom A = 0 :=
    AddChar.eq_zero_iff.mpr fun x => AddChar.eq_zero_iff.mp hη (A x)
  rwa [hcomp, add_zero] at he

end Chowla02

/- JetVariation -/
namespace Chowla02

open Polynomial

/-- The first Hasse Wronskian is linear in the second entry. -/
noncomputable def Wlinear (p : R3) : R3 →ₗ[ZMod 3] R3 :=
  (LinearMap.mulLeft (ZMod 3) p).comp (hasseDeriv 1) -
    LinearMap.mulLeft (ZMod 3) (hasseDeriv 1 p)

theorem Wlinear_apply (p v : R3) : Wlinear p v = W p v := rfl

theorem W_variation (p M x a v : R3) :
    W (M * p) (M * (x + v) + a) = M ^ 2 * W p v + W (M * p) (M * x + a) := by
  simp only [W, hasseDeriv_one, map_add, derivative_mul]
  ring

theorem W_pair_variation (p M L x a b v : R3) :
    W (M * p) (M * (x + v) + a) - W (M * p) (M * x + a) = M ^ 2 * W p v ∧
    W (L * p) (L * (x + v) + b) - W (L * p) (L * x + b) = L ^ 2 * W p v := by
  rw [W_variation, W_variation p L, add_sub_cancel_right, add_sub_cancel_right]
  exact ⟨rfl, rfl⟩

theorem jet_derivative_cube (u : R3) : derivative (u ^ 3) = 0 := by
  rw [derivative_pow, CharP.cast_eq_zero (ZMod 3) 3, map_zero, zero_mul, zero_mul]

theorem jet_derivative (u w : R3) :
    derivative (X * u ^ 3 - X ^ 2 * w ^ 3) = u ^ 3 + X * w ^ 3 := by
  have hx : derivative ((X : R3) ^ 2) = -X := by
    rw [derivative_sq, derivative_X, mul_one, show (2 : ZMod 3) = -1 by decide,
      map_neg, map_one, neg_one_mul]
  simp only [map_sub, derivative_mul, derivative_X, jet_derivative_cube, hx]
  ring

/-- The perturbation changes both Wronskians through the same pair of cubes. -/
theorem W_jet (p ρ u w : R3) :
    W p (p * ρ ^ 3 * (X * u ^ 3 - X ^ 2 * w ^ 3)) =
      p ^ 2 * ρ ^ 3 * (u ^ 3 + X * w ^ 3) := by
  rw [W, hasseDeriv_one, derivative_mul, derivative_mul,
    jet_derivative_cube, jet_derivative]
  ring

theorem W_jet_variation (p M x a ρ u w : R3) :
    W (M * p) (M * (x + p * ρ ^ 3 * (X * u ^ 3 - X ^ 2 * w ^ 3)) + a) -
      W (M * p) (M * x + a) = M ^ 2 * p ^ 2 * ρ ^ 3 * (u ^ 3 + X * w ^ 3) := by
  rw [W_variation, add_sub_cancel_right, W_jet]
  ring

/-- Differentiation recovers the second cube. Frobenius is injective
over the reduced polynomial ring, so both input coordinates are determined. -/
theorem jet_cubes_injective {u w u' w' : R3}
    (h : u ^ 3 + X * w ^ 3 = u' ^ 3 + X * w' ^ 3) : u = u' ∧ w = w' := by
  have hinj : Function.Injective (fun t : R3 => t ^ 3) := frobenius_inj R3 3
  have hw := congrArg derivative h
  simp only [map_add, jet_derivative_cube, derivative_mul, derivative_X, one_mul,
    mul_zero, add_zero, zero_add] at hw
  rw [hw] at h
  exact ⟨hinj (add_right_cancel h), hinj hw⟩

/-- On a fixed translate the exceptional equation W = 0 has at most one
solution in the pair of perturbation coordinates. -/
theorem W_jet_injective (p M x a ρ : R3) (hp : p ≠ 0) (hM : M ≠ 0) (hρ : ρ ≠ 0) :
    Function.Injective (fun z : R3 × R3 =>
      W (M * p) (M * (x + p * ρ ^ 3 * (X * z.1 ^ 3 - X ^ 2 * z.2 ^ 3)) + a)) := by
  intro z z' he
  have hv := congrArg (fun t => t - W (M * p) (M * x + a)) he
  change W _ _ - _ = W _ _ - _ at hv
  rw [W_jet_variation, W_jet_variation] at hv
  have hne : M ^ 2 * p ^ 2 * ρ ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hM) (pow_ne_zero _ hp)) (pow_ne_zero _ hρ)
  obtain ⟨hu, hw⟩ := jet_cubes_injective (mul_left_cancel₀ hne hv)
  exact Prod.ext hu hw

variable {N L r k ℓ : ℕ} {p ρ u w : R3}

theorem jet_base_degree (hu : u.degree < ℓ) (hw : w.degree < ℓ) :
    (X * u ^ 3 - X ^ 2 * w ^ 3).degree < ↑(3 * ℓ) := by
  have term {t : R3} (ht : t.degree < ℓ) {i : ℕ} (hi : i ≤ 2) :
      (X ^ i * t ^ 3).degree < ↑(3 * ℓ) := by
    by_cases ht₀ : t = 0
    · rw [ht₀, zero_pow (by decide : (3 : ℕ) ≠ 0), mul_zero, degree_zero]
      exact WithBot.bot_lt_coe _
    have ht' : t.natDegree < ℓ := (natDegree_lt_iff_degree_lt ht₀).mpr ht
    apply degree_le_natDegree.trans_lt
    apply WithBot.coe_lt_coe.mpr
    change (X ^ i * t ^ 3).natDegree < 3 * ℓ
    apply natDegree_mul_le.trans_lt
    rw [natDegree_X_pow]
    have hp : (t ^ 3).natDegree ≤ 3 * t.natDegree := natDegree_pow_le
    omega
  apply (degree_sub_le _ _).trans_lt
  exact max_lt (by simpa only [pow_one] using term hu (i := 1) (by decide)) (term hw le_rfl)

theorem jet_mul_degree {f g : R3} {b c : ℕ}
    (hf : f.natDegree + b ≤ c) (hg : g.degree < b) :
    (f * g).degree < c := by
  by_cases hg₀ : g = 0
  · simp [hg₀]
  have hg' : g.natDegree < b := (natDegree_lt_iff_degree_lt hg₀).mpr hg
  apply degree_le_natDegree.trans_lt
  apply WithBot.coe_lt_coe.mpr
  change (f * g).natDegree < c
  exact natDegree_mul_le.trans_lt ((Nat.add_lt_add_left hg' _).trans_le hf)

/-- Before the last multiplication by ρ the direction lies in V_L.
The bound is valid also for the length-zero box. -/
theorem jet_inner_degree (hp : p.natDegree = r) (hρ : ρ.natDegree ≤ 6 * k)
    (hu : u.degree < ℓ) (hw : w.degree < ℓ) (hL : r + 12 * k + 3 * ℓ ≤ L) :
    (p * ρ ^ 2 * (X * u ^ 3 - X ^ 2 * w ^ 3)).degree < ↑L := by
  apply jet_mul_degree _ (jet_base_degree hu hw)
  have hpow := natDegree_pow_le_of_le 2 hρ
  have hdeg := natDegree_mul_le_of_le hp.le hpow
  omega

/-- A direction in the kernel of every frequency trivial on ρ V_L.
The two numerical hypotheses are exactly the degree budgets for V_L and V_N. -/
theorem jet_in_kernel (χ : AddChar (V3 N) ℂ)
    (hχ : ∀ y : V3 N, (∃ v : R3, v.degree < L ∧ y.val = ρ * v) → χ y = 1)
    (hp : p.natDegree = r) (hρ : ρ.natDegree ≤ 6 * k)
    (hu : u.degree < ℓ) (hw : w.degree < ℓ)
    (hL : r + 12 * k + 3 * ℓ ≤ L) (hN : 6 * k + L ≤ N) :
    ∃ y : V3 N, y.val = p * ρ ^ 3 * (X * u ^ 3 - X ^ 2 * w ^ 3) ∧ χ y = 1 := by
  let v := p * ρ ^ 2 * (X * u ^ 3 - X ^ 2 * w ^ 3)
  have hv : v.degree < ↑L := jet_inner_degree hp hρ hu hw hL
  have hy : (ρ * v).degree < ↑N := jet_mul_degree (by omega) hv
  refine ⟨⟨ρ * v, mem_degreeLT.mpr hy⟩, ?_, hχ _ ⟨v, hv, rfl⟩⟩
  change ρ * v = _
  unfold v
  ring

/-- The paper's floor choice of ℓ gives a phase-preserving lift of
each pair of cubes. If the box has length zero, the lift is zero. -/
theorem jet_kernel_lift (χ : AddChar (V3 N) ℂ)
    (hχ : ∀ y : V3 N, (∃ v : R3, v.degree < L ∧ y.val = ρ * v) → χ y = 1)
    (hp : p.natDegree = r) (hρ : ρ.natDegree ≤ 6 * k) (hN : 6 * k + L ≤ N)
    (u w : V3 ((L - r - 12 * k) / 3)) :
    ∃ y : V3 N, χ y = 1 ∧ Wlinear p y.val = p ^ 2 * ρ ^ 3 * (u.val ^ 3 + X * w.val ^ 3) := by
  have hu := mem_degreeLT.mp u.property
  have hw := mem_degreeLT.mp w.property
  by_cases h : r + 12 * k ≤ L
  · obtain ⟨y, hy, hc⟩ := jet_in_kernel χ hχ hp hρ hu hw (by omega) hN
    exact ⟨y, hc, by rw [Wlinear_apply, hy, W_jet]⟩
  · have hz (z : V3 ((L - r - 12 * k) / 3)) : z.val = 0 := by
      by_contra hn
      have ht : z.val.natDegree < (L - r - 12 * k) / 3 :=
        (natDegree_lt_iff_degree_lt hn).mpr (mem_degreeLT.mp z.property)
      omega
    exact ⟨0, by simp, by simp [hz u, hz w]⟩

end Chowla02

/- PairDual -/
namespace Chowla02

open Polynomial
open scoped Classical

variable {N : ℕ} {Z Y : R3}

/-- Canonical residues, including degree zero moduli. -/
noncomputable def residue3 {Z : R3} (hZ : Z.Monic) : R3 →ₗ[ZMod 3] V3 Z.natDegree :=
  LinearMap.codRestrict (degreeLT (ZMod 3) Z.natDegree) (modByMonicHom Z) (by
    intro f
    apply mem_degreeLT.mpr
    rw [← degree_eq_natDegree hZ.ne_zero]
    exact degree_modByMonic_lt f hZ)

theorem residue3_zero (hZ : Z.Monic) (f : R3) : residue3 hZ f = 0 ↔ Z ∣ f := by
  rw [← modByMonic_eq_zero_iff_dvd hZ]
  exact Subtype.ext_iff

noncomputable def witnessWeight (Z Y : R3) (_p C₁ C₂ : R3) : ℂ :=
  if Z ∣ C₁ ∧ Y ∣ C₂ then (3 : ℂ) ^ (Z.natDegree + Y.natDegree) else 0

noncomputable def pairTarget (N : ℕ) (hZ : Z.Monic) (hY : Y.Monic) (p M L a b : R3) :
    V3 Z.natDegree × V3 Y.natDegree :=
  (residue3 hZ (W (M*p) (M*X^N+a)), residue3 hY (W (L*p) (L*X^N+b)))

theorem pair_card [Fintype (V3 Z.natDegree)] [Fintype (V3 Y.natDegree)] :
    Fintype.card (V3 Z.natDegree × V3 Y.natDegree) = 3^(Z.natDegree + Y.natDegree) := by
  rw [Fintype.card_prod, degreeLT_card_three, degreeLT_card_three, pow_add]

noncomputable def witnessMap (N : ℕ) (hZ : Z.Monic) (hY : Y.Monic) (p M L : R3) :
    V3 N →ₗ[ZMod 3] (V3 Z.natDegree × V3 Y.natDegree) :=
  let F := (Wlinear p).comp (degreeLT (ZMod 3) N).subtype
  ((residue3 hZ).comp ((LinearMap.mulLeft (ZMod 3) (M^2)).comp F)).prod
    ((residue3 hY).comp ((LinearMap.mulLeft (ZMod 3) (L^2)).comp F))

theorem witnessMap_apply (hZ : Z.Monic) (hY : Y.Monic) (p M L : R3) (u : V3 N) :
    witnessMap N hZ hY p M L u =
      (residue3 hZ (M^2 * W p u.val), residue3 hY (L^2 * W p u.val)) := by
  rw [← Wlinear_apply]
  rfl

theorem pair_zero_iff (hZ : Z.Monic) (hY : Y.Monic) (p M L a b : R3) (u : V3 N) :
    witnessMap N hZ hY p M L u + pairTarget N hZ hY p M L a b = 0 ↔
      Z ∣ W (M*p) (M * (X^N + u.val) + a) ∧
      Y ∣ W (L*p) (L * (X^N + u.val) + b) := by
  rw [witnessMap_apply, pairTarget, W_variation, W_variation,
    ← residue3_zero hZ, ← residue3_zero hY, map_add, map_add]
  exact Prod.ext_iff

variable [Fintype (V3 Z.natDegree)] [Fintype (V3 Y.natDegree)]

theorem boxWeight_eq_hit (N : ℕ) (hZ : Z.Monic) (hY : Y.Monic) (p M L a b : R3) :
    boxWeight N M L a b (witnessWeight Z Y) p =
      normalizedHit (witnessMap N hZ hY p M L).toAddMonoidHom
        (pairTarget N hZ hY p M L a b) := by
  funext u
  unfold boxWeight weight witnessWeight normalizedHit
  simp only [LinearMap.toAddMonoidHom_coe, pair_zero_iff, pair_card, Nat.cast_pow, Nat.cast_ofNat]

/-- Dual expansion valid also in the overdetermined regime.
The phase depends on the affine offset and leading monomial. -/
theorem coeffHat_witness [Fintype (V3 N)]
    (hZ : Z.Monic) (hY : Y.Monic) (p M L a b : R3) (χ : AddChar (V3 N) ℂ) :
    coeffHat (boxWeight N M L a b (witnessWeight Z Y) p) χ =
      ∑ η : AddChar (V3 Z.natDegree × V3 Y.natDegree) ℂ,
        if χ + η.compAddMonoidHom (witnessMap N hZ hY p M L).toAddMonoidHom = 0
        then η (pairTarget N hZ hY p M L a b) else 0 := by
  rw [boxWeight_eq_hit N hZ hY, coeffHat_hit]

theorem coeffHat_witness_of_surj [Fintype (V3 N)]
    (hZ : Z.Monic) (hY : Y.Monic) (p M L a b : R3) (χ : AddChar (V3 N) ℂ)
    (hs : ∀ t, ∃ u : V3 N, χ u = 1 ∧ witnessMap N hZ hY p M L u = t) :
    coeffHat (boxWeight N M L a b (witnessWeight Z Y) p) χ = if χ = 0 then 1 else 0 := by
  rw [boxWeight_eq_hit N hZ hY]
  exact coeffHat_hit_of_phase_surj _ _ _ hs

end Chowla02

/- Capacity -/
namespace Chowla02
open Polynomial

variable {N m n d e r : ℕ} {Z Y p : R3}

theorem witness_cubic_kernel (hZ : Z.Monic) (hY : Y.Monic) (M L : R3)
    (z : R3) (hz : (p*z^3).degree < N) :
    witnessMap N hZ hY p M L (lowPart N (p*z^3)) = 0 := by
  rw [witnessMap_apply, lowPart_eq hz]
  have he : W p (p * z ^ 3) = 0 := by
    simpa only [zero_add, Wlinear_apply, show W p 0 = 0 from (Wlinear p).map_zero]
      using W_add_cube p 0 z
  rw [he, mul_zero, mul_zero, map_zero, map_zero]
  rfl

/-- Each nonempty fiber contains at least 3^m elements. In particular,
the map cannot be surjective when the sum of the modulus degrees exceeds N-m. -/
theorem witness_capacity (hZ : Z.Monic) (hY : Y.Monic) (hp : p ≠ 0)
    (hd : ∀ z : R3, z.degree < m → (p*z^3).degree < N)
    (M L : R3) (hs : Function.Surjective (witnessMap N hZ hY p M L)) :
    m + (Z.natDegree + Y.natDegree) ≤ N := by
  let _ := boxFintype N
  let _ := boxFintype m
  let _ := boxFintype Z.natDegree
  let _ := boxFintype Y.natDegree
  let A := witnessMap N hZ hY p M L
  obtain ⟨g, hg⟩ := hs.hasRightInverse
  let f (w : V3 m × (V3 Z.natDegree × V3 Y.natDegree)) : V3 N :=
    g w.2 + lowPart N (p*w.1.val^3)
  have hA (z : V3 m) (t : V3 Z.natDegree × V3 Y.natDegree) : A (f (z,t)) = t := by
    change A (g t + lowPart N (p*z.val^3)) = t
    rw [map_add, show A (g t) = t from hg t]
    exact add_eq_left.mpr (witness_cubic_kernel hZ hY M L _ (hd _ (mem_degreeLT.mp z.property)))
  have hf : Function.Injective f := by
    rintro ⟨z,t⟩ ⟨u,s⟩ h
    have he : t = s := (hA z t).symm.trans ((congrArg A h).trans (hA u s))
    subst s
    have he' := congrArg Subtype.val (add_left_cancel (show
        g t + lowPart N (p*z.val^3) = g t + lowPart N (p*u.val^3) from h))
    rw [lowPart_eq (hd _ (mem_degreeLT.mp z.property)),
      lowPart_eq (hd _ (mem_degreeLT.mp u.property))] at he'
    have hzu : z = u := Subtype.ext (frobenius_inj R3 3 (mul_left_cancel₀ hp he'))
    rw [hzu]
  have h := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, degreeLT_card_three, pair_card, degreeLT_card_three, ← pow_add] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (3 : ℕ))).mp h

theorem window_nonsurjective (H : Window n d e r)
    (hZ : Z.Monic) (hY : Y.Monic) (hp : p ≠ 0) (hpr : p.natDegree = r)
    (hz : Z.natDegree = Window.a n d e r) (hy : Y.natDegree = Window.v d e r)
    (M L : R3) :
    ¬ Function.Surjective (witnessMap (n-d-e) hZ hY p M L) := by
  intro hs
  have hc := witness_capacity hZ hY hp (fun _ hx => H.shift_degree hpr hx) M L hs
  have hsum := H.rounding.2.2.2.2.1
  have ht := H.witness.2.2.1
  have hr := H.pos
  unfold Window.Δ at ht
  omega

end Chowla02

/- Mass -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {N n d e m r : ℕ} {Z Y p : R3}

noncomputable def witnessFiber (N : ℕ) [Fintype (V3 N)] (hZ : Z.Monic) (hY : Y.Monic)
    (p M L a b : R3) : Finset (V3 N) :=
  univ.filter fun x => witnessMap N hZ hY p M L x + pairTarget N hZ hY p M L a b = 0

theorem witnessFiber_card [Fintype (V3 N)] (hZ : Z.Monic) (hY : Y.Monic)
    (hp : p ≠ 0) (hd : ∀ z : R3, z.degree < m → (p*z^3).degree < N)
    (M L a b : R3) (hne : (witnessFiber N hZ hY p M L a b).Nonempty) :
    3^m ≤ (witnessFiber N hZ hY p M L a b).card := by
  let _ := boxFintype m
  obtain ⟨x, hx⟩ := hne
  have hker (w : V3 m) : witnessMap N hZ hY p M L (lowPart N (p*w.val^3)) = 0 :=
    witness_cubic_kernel hZ hY M L _ (hd _ (mem_degreeLT.mp w.property))
  let f (w : V3 m) : ↥(witnessFiber N hZ hY p M L a b) :=
    ⟨x + lowPart N (p*w.val^3), mem_filter.mpr ⟨mem_univ _, by
      rw [map_add, hker w, add_zero]
      exact (mem_filter.mp hx).2⟩⟩
  have hf : Function.Injective f := by
    intro z u he
    have he' := congrArg Subtype.val (add_left_cancel (show
        x + lowPart N (p*z.val^3) = x + lowPart N (p*u.val^3) from congrArg Subtype.val he))
    rw [lowPart_eq (hd _ (mem_degreeLT.mp z.property)),
      lowPart_eq (hd _ (mem_degreeLT.mp u.property))] at he'
    exact Subtype.ext (frobenius_inj R3 3 (mul_left_cancel₀ hp he'))
  simpa only [degreeLT_card_three, Fintype.card_coe] using Fintype.card_le_of_injective f hf

theorem witness_zero_frequency [Fintype (V3 N)] (hZ : Z.Monic) (hY : Y.Monic)
    (p M L a b : R3) :
    coeffHat (boxWeight N M L a b (witnessWeight Z Y) p) 0 =
      ((3 : ℂ)^N)⁻¹ * ((witnessFiber N hZ hY p M L a b).card * (3 : ℂ)^(Z.natDegree + Y.natDegree)) := by
  let _ := boxFintype Z.natDegree
  let _ := boxFintype Y.natDegree
  rw [boxWeight_eq_hit N hZ hY, coeffHat, degreeLT_card_three, Nat.cast_pow, Nat.cast_ofNat]
  simp only [AddChar.zero_apply, one_mul, normalizedHit, LinearMap.toAddMonoidHom_coe,
    pair_card, Nat.cast_pow, Nat.cast_ofNat]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

/-- At the window degrees the zero mode vanishes or overshoots the desired
mass by at least 3^Δ. The averaging over pairs cannot be discarded. -/
theorem window_mass_gap (H : Window n d e r) [Fintype (V3 (n-d-e))]
    (hZ : Z.Monic) (hY : Y.Monic) (hp : p ≠ 0) (hpr : p.natDegree = r)
    (hz : Z.natDegree = Window.a n d e r) (hy : Y.natDegree = Window.v d e r)
    (M L a b : R3) :
    let z := coeffHat (boxWeight (n-d-e) M L a b (witnessWeight Z Y) p) 0
    z = 0 ∨ (3 : ℝ) ^ Window.Δ d e r ≤ ‖z‖ := by
  dsimp only
  rw [witness_zero_frequency hZ hY]
  by_cases hne : (witnessFiber (n-d-e) hZ hY p M L a b).Nonempty
  · right
    have hc := witnessFiber_card hZ hY hp (fun _ hx => H.shift_degree hpr hx) M L a b hne
    have ht : n-d-e + Window.Δ d e r =
        Window.m n d e r + (Z.natDegree + Y.natDegree) := by
      have hsum := H.rounding.2.2.2.2.1
      have hw := H.witness.2.2.1
      omega
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat, norm_mul, Complex.norm_natCast,
      norm_pow, Complex.norm_ofNat, le_inv_mul_iff₀ (by positivity), ← pow_add, ht, pow_add]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast hc
  · left
    rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero, zero_mul, mul_zero]

end Chowla02

/- Mixture -/
namespace Chowla02

open Polynomial Finset
open scoped Classical

variable {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

/-- The nonzero dual parameters, without any rank assumption. -/
noncomputable def offZero (A : G →+ H) (b : H) (χ : AddChar G ℂ) : ℂ :=
  ∑ η ∈ (univ : Finset (AddChar H ℂ)).erase 0,
    if χ + η.compAddMonoidHom A = 0 then η b else 0

theorem coeffHat_hit_split (A : G →+ H) (b : H) (χ : AddChar G ℂ) :
    coeffHat (normalizedHit A b) χ =
      coeffHat (fun _ : G => 1) χ + offZero A b χ := by
  have hmain : coeffHat (fun _ : G => 1) χ = if χ = 0 then 1 else 0 := by
    by_cases he : χ = 0
    · subst χ
      have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp [coeffHat, hn]
    · rw [coeffHat_one_of_ne_zero he, ite_eq_right he]
  have hzero : (0 : AddChar H ℂ).compAddMonoidHom A = 0 :=
    AddChar.eq_zero_iff.mpr fun _ => rfl
  rw [coeffHat_hit, ← add_sum_erase _ _ (mem_univ (0 : AddChar H ℂ)), hzero, add_zero,
    AddChar.zero_apply, hmain]
  rfl

theorem coeffHat_scale (c : ℂ) (f : G → ℂ) (χ : AddChar G ℂ) :
    coeffHat (fun x => c * f x) χ = c * coeffHat f χ := by
  unfold coeffHat
  rw [mul_left_comm c, mul_sum _ _ c]
  congr 1
  exact sum_congr rfl fun x _ => mul_left_comm (χ x) c (f x)

abbrev MonicPair3 := {p : R3 // p.Monic} × {p : R3 // p.Monic}

noncomputable def dualRemainder {N : ℕ} (p M L a b : R3) (j : MonicPair3)
    (χ : AddChar (V3 N) ℂ) : ℂ :=
  let _ := boxFintype j.1.val.natDegree
  let _ := boxFintype j.2.val.natDegree
  offZero (witnessMap N j.1.property j.2.property p M L).toAddMonoidHom
    (pairTarget N j.1.property j.2.property p M L a b) χ

noncomputable def pairMixture (J : Finset MonicPair3) (c : R3 → MonicPair3 → ℂ)
    (p C₁ C₂ : R3) : ℂ :=
  ∑ j ∈ J, c p j * witnessWeight j.1.val j.2.val p C₁ C₂

theorem coeffHat_pairMixture {N : ℕ} [Fintype (V3 N)] (J : Finset MonicPair3)
    (c : R3 → MonicPair3 → ℂ) (p M L a b : R3) (χ : AddChar (V3 N) ℂ) :
    coeffHat (boxWeight N M L a b (pairMixture J c) p) χ =
      (∑ j ∈ J, c p j) * coeffHat (fun _ : V3 N => 1) χ +
      ∑ j ∈ J, c p j * dualRemainder p M L a b j χ := by
  let w (j : MonicPair3) := boxWeight N M L a b (witnessWeight j.1.val j.2.val) p
  change coeffHat (fun x => ∑ j ∈ J, c p j * w j x) χ = _
  rw [coeffHat_sum J (fun j x => c p j * w j x), sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  let _ := boxFintype j.1.val.natDegree
  let _ := boxFintype j.2.val.natDegree
  rw [coeffHat_scale, ← mul_add]
  unfold w
  rw [boxWeight_eq_hit N j.1.property j.2.property, coeffHat_hit_split]
  rfl

/-- The error term for the normalized mixture is precisely a sum of
nonzero dual modes. In particular this works when each individual
witness map is non-surjective. -/
theorem mixture_error {N : ℕ} [Fintype (V3 N)] (I : Finset R3) (J : Finset MonicPair3)
    (c : R3 → MonicPair3 → ℂ) (hc : ∑ p ∈ I, ∑ j ∈ J, c p j = 1)
    (M L a b : R3) (χ : AddChar (V3 N) ℂ) :
    coeffHat (fun u => 1 - ∑ p ∈ I, boxWeight N M L a b (pairMixture J c) p u) χ =
      -(∑ p ∈ I, ∑ j ∈ J, c p j * dualRemainder p M L a b j χ) := by
  rw [coeffHat_sub, coeffHat_sum]
  simp_rw [coeffHat_pairMixture]
  rw [sum_add_distrib, ← sum_mul, hc, one_mul]
  ring

end Chowla02

/- TailBound -/
namespace Chowla02
open Finset

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem coeffHat_l1_bound (f : G → ℂ) (χ : AddChar G ℂ) :
    ‖coeffHat f χ‖ ≤ (Fintype.card G : ℝ)⁻¹ * ∑ u : G, ‖f u‖ := by
  rw [coeffHat, norm_mul, norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [norm_mul, χ.norm_apply, one_mul] using norm_sum_le univ (fun u => χ u * f u)

variable {N : ℕ} [Fintype (V3 N)]

/-- Allow an arbitrary truncation of the witness weights, paid for once
in mean absolute value. This includes deleting degenerate Wronskians. -/
theorem mixture_truncate (I : Finset R3) (J : Finset MonicPair3)
    (c : R3 → MonicPair3 → ℂ) (hc : ∑ p ∈ I, ∑ j ∈ J, c p j = 1)
    (M L a b : R3) (ρ : R3 → R3 → R3 → ℂ) (χ : AddChar (V3 N) ℂ)
    {α γ : ℝ}
    (hdual : ‖∑ p ∈ I, ∑ j ∈ J, c p j * dualRemainder p M L a b j χ‖ ≤ α)
    (hcut : (Fintype.card (V3 N) : ℝ)⁻¹ *
      ∑ u : V3 N, ‖(∑ p ∈ I, boxWeight N M L a b (pairMixture J c) p u) -
        ∑ p ∈ I, boxWeight N M L a b ρ p u‖ ≤ γ) :
    ‖coeffHat (fun u => 1 - ∑ p ∈ I, boxWeight N M L a b ρ p u) χ‖ ≤ α + γ := by
  let f (u : V3 N) := ∑ p ∈ I, boxWeight N M L a b (pairMixture J c) p u
  let g (u : V3 N) := ∑ p ∈ I, boxWeight N M L a b ρ p u
  have h₁ : ‖coeffHat (fun u => 1 - f u) χ‖ ≤ α := by
    unfold f
    rw [mixture_error I J c hc, norm_neg]
    exact hdual
  have h₂ := (coeffHat_l1_bound (fun u => f u - g u) χ).trans hcut
  rw [coeffHat_sub] at h₁ h₂ ⊢
  exact (norm_sub_le_norm_sub_add_norm_sub _ (coeffHat f χ) _).trans (add_le_add h₁ h₂)

end Chowla02

/- Assembly -/
namespace Chowla02

/-- The exact frozen statement, copied without changes to any quantifier. -/
def Task02 : Prop :=
((∀ (a b c : Polynomial (ZMod 3)),
    let F : Polynomial (ZMod 3) := a ^ 3 + Polynomial.X * b ^ 3 + Polynomial.X ^ 2 * c ^ 3
    Polynomial.hasseDeriv 1 F = b ^ 3 - Polynomial.X * c ^ 3 ∧
    F - Polynomial.X * Polynomial.hasseDeriv 1 F = a ^ 3 - Polynomial.X ^ 2 * c ^ 3 ∧
    Polynomial.X * Polynomial.hasseDeriv 1 F - Polynomial.hasseDeriv 1 Polynomial.X * F =
      -(a ^ 3 - Polynomial.X ^ 2 * c ^ 3)) ∧
 (let A : Polynomial (ZMod 3) := Polynomial.X ^ 2 + Polynomial.X + 1
  let g₀ : Polynomial (ZMod 3) := A ^ 3 + Polynomial.X ^ 2
  let g₁ : Polynomial (ZMod 3) := A ^ 3 + Polynomial.X + Polynomial.X ^ 2
  Polynomial.X * Polynomial.hasseDeriv 1 g₀ - Polynomial.hasseDeriv 1 Polynomial.X * g₀ =
    Polynomial.X * Polynomial.hasseDeriv 1 g₁ - Polynomial.hasseDeriv 1 Polynomial.X * g₁ ∧
  Polynomial.X ∣ Polynomial.hasseDeriv 1 g₀ ∧
  ¬ (Polynomial.X ∣ Polynomial.hasseDeriv 1 g₁))) ∧
(∀ (K : Type) [Field K] [Fintype K],
  ringChar K = 3 →
  Function.Bijective (fun x : K => x ^ 3) ∧
  ∀ (A B : K), B ≠ 0 → ∃! t : K, ∀ w : K, A + B * w ^ 3 = B * (w + t) ^ 3) ∧
(∀ (η : ℝ), 0 < η → η < 1 →
  ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
    ∀ (n d e : ℕ), 1 ≤ n → d + e ≤ n →
      19 * ((d : ℝ) + (e : ℝ)) + 6 * min (d : ℝ) (e : ℝ) ≤ (1 - η) * (n : ℝ) →
      ∀ (MA : Finset (Polynomial (ZMod 3))),
        (∀ X : Polynomial (ZMod 3), X ∈ MA ↔ Polynomial.Monic X ∧ X.natDegree = n - d - e) →
      ∀ (mu : Polynomial (ZMod 3) → ℤ),
        (∀ f : Polynomial (ZMod 3),
          (f = 0 → mu f = 0) ∧
          (f ≠ 0 →
            (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
            (¬ Squarefree f → mu f = 0))) →
      ∀ (D M a_star a_D h : Polynomial (ZMod 3)) (lam : ZMod 3),
        (lam = 1 ∨ lam = -1) →
        h ≠ 0 →
        Polynomial.Monic D → D.natDegree = d →
        Polynomial.Monic M → M.natDegree = e →
        IsCoprime D M → IsCoprime (D * M) h →
        M * a_D = Polynomial.C lam * D * a_star + h →
        (∀ X ∈ MA, Polynomial.Monic (M * X + a_star) ∧ (M * X + a_star).natDegree = n - d ∧
          Polynomial.Monic (Polynomial.C lam * D * X + a_D) ∧
          (Polynomial.C lam * D * X + a_D).natDegree = n - e) →
      ∀ (ψ : Polynomial (ZMod 3) → ℂ),
        ψ 0 = 1 → (∀ u v : Polynomial (ZMod 3), ψ (u + v) = ψ u * ψ v) →
        (∀ u : Polynomial (ZMod 3), ‖ψ u‖ = 1) →
        ‖((3 : ℂ) ^ (n - d - e))⁻¹ *
          MA.sum (fun X =>
            ψ (X - Polynomial.X ^ (n - d - e)) *
              (mu (M * X + a_star) : ℂ) *
              (mu (Polynomial.C lam * D * X + a_D) : ℂ))‖ ≤
          C * (3 : ℝ) ^ (-(c * (n : ℝ))))

def Correlation : Prop :=
(∀ (η : ℝ), 0 < η → η < 1 →
  ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
    ∀ (n d e : ℕ), 1 ≤ n → d + e ≤ n →
      19 * ((d : ℝ) + (e : ℝ)) + 6 * min (d : ℝ) (e : ℝ) ≤ (1 - η) * (n : ℝ) →
      ∀ (MA : Finset (Polynomial (ZMod 3))),
        (∀ X : Polynomial (ZMod 3), X ∈ MA ↔ Polynomial.Monic X ∧ X.natDegree = n - d - e) →
      ∀ (mu : Polynomial (ZMod 3) → ℤ),
        (∀ f : Polynomial (ZMod 3),
          (f = 0 → mu f = 0) ∧
          (f ≠ 0 →
            (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
            (¬ Squarefree f → mu f = 0))) →
      ∀ (D M a_star a_D h : Polynomial (ZMod 3)) (lam : ZMod 3),
        (lam = 1 ∨ lam = -1) →
        h ≠ 0 →
        Polynomial.Monic D → D.natDegree = d →
        Polynomial.Monic M → M.natDegree = e →
        IsCoprime D M → IsCoprime (D * M) h →
        M * a_D = Polynomial.C lam * D * a_star + h →
        (∀ X ∈ MA, Polynomial.Monic (M * X + a_star) ∧ (M * X + a_star).natDegree = n - d ∧
          Polynomial.Monic (Polynomial.C lam * D * X + a_D) ∧
          (Polynomial.C lam * D * X + a_D).natDegree = n - e) →
      ∀ (ψ : Polynomial (ZMod 3) → ℂ),
        ψ 0 = 1 → (∀ u v : Polynomial (ZMod 3), ψ (u + v) = ψ u * ψ v) →
        (∀ u : Polynomial (ZMod 3), ‖ψ u‖ = 1) →
        ‖((3 : ℂ) ^ (n - d - e))⁻¹ *
          MA.sum (fun X =>
            ψ (X - Polynomial.X ^ (n - d - e)) *
              (mu (M * X + a_star) : ℂ) *
              (mu (Polynomial.C lam * D * X + a_D) : ℂ))‖ ≤
          C * (3 : ℝ) ^ (-(c * (n : ℝ))))

theorem remaining : Task02 ↔ Correlation :=
  ⟨fun h => h.2.2, fun h => ⟨derivativePart, cubicPart, h⟩⟩

/-- Sufficient analytic input, only for large n and within a strict integer window. -/
def LargeAxisBound : Prop :=
(∀ (η : ℝ), 0 < η → η < 1 →
  ∃ (C c : ℝ) (n₀ : ℕ), 0 < C ∧ 0 < c ∧
    ∀ (n d e : ℕ), n₀ ≤ n → Window n d e ⌊η * n / 1000⌋₊ → 1 ≤ n → d + e ≤ n →
      19 * ((d : ℝ) + (e : ℝ)) + 6 * min (d : ℝ) (e : ℝ) ≤ (1 - η) * (n : ℝ) →
      ∀ (MA : Finset (Polynomial (ZMod 3))),
        (∀ X : Polynomial (ZMod 3), X ∈ MA ↔ Polynomial.Monic X ∧ X.natDegree = n - d - e) →
      ∀ (mu : Polynomial (ZMod 3) → ℤ),
        (∀ f : Polynomial (ZMod 3),
          (f = 0 → mu f = 0) ∧
          (f ≠ 0 →
            (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
            (¬ Squarefree f → mu f = 0))) →
      ∀ (D M a_star a_D h : Polynomial (ZMod 3)) (lam : ZMod 3),
        (lam = 1 ∨ lam = -1) →
        h ≠ 0 →
        Polynomial.Monic D → D.natDegree = d →
        Polynomial.Monic M → M.natDegree = e →
        IsCoprime D M → IsCoprime (D * M) h →
        M * a_D = Polynomial.C lam * D * a_star + h →
        (∀ X ∈ MA, Polynomial.Monic (M * X + a_star) ∧ (M * X + a_star).natDegree = n - d ∧
          Polynomial.Monic (Polynomial.C lam * D * X + a_D) ∧
          (Polynomial.C lam * D * X + a_D).natDegree = n - e) →
      ∀ (ψ : Polynomial (ZMod 3) → ℂ),
        ψ 0 = 1 → (∀ u v : Polynomial (ZMod 3), ψ (u + v) = ψ u * ψ v) →
        (∀ u : Polynomial (ZMod 3), ‖ψ u‖ = 1) →
        AxisEstimate (n-d-e) MA mu M (Polynomial.C lam * D) a_star a_D ψ
          (C * (3 : ℝ) ^ (-(c * (n : ℝ)))))

theorem task02_of_large_axes (H : LargeAxisBound) : Task02 := by
  apply remaining.mpr
  intro η hη hη'
  obtain ⟨C, c, n₀, hC, hc, h⟩ := H η hη hη'
  obtain ⟨k, hk⟩ := Window.choose_axis hη
  let K := max n₀ k
  refine ⟨C + C + (3 : ℝ) ^ (c * (K : ℝ)), c, by positivity, hc, ?_⟩
  intro n d e hn hde hregion MA hMA mu hmu D M a b h₀ lam hlam h₀ne hD hd hM he
    hDM hcop hab hbox ψ hψ₀ hadd hψ
  by_cases hKn : K ≤ n
  · obtain ⟨hn₀, hkn⟩ := max_le_iff.mp hKn
    obtain ⟨r, hr, _, _, _, hw⟩ := hk n hkn
    subst r
    have haxis := h n d e hn₀ (hw d e hregion) hn hde hregion MA hMA mu hmu
      D M a b h₀ lam hlam h₀ne hD hd hM he hDM hcop hab hbox ψ hψ₀ hadd hψ
    refine (twist_of_axes hMA hmu hadd hψ (by positivity) haxis).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · refine (trivial_twist_bound (M := M) (L := Polynomial.C lam * D) (a := a) (b := b)
      hMA hmu hψ).trans ?_
    have hnk : (n : ℝ) ≤ K := Nat.cast_le.mpr (le_of_not_ge hKn)
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), ← div_eq_mul_inv]
    apply (one_le_div (by positivity)).mpr
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (mul_le_mul_of_nonneg_left hnk hc.le)).trans (le_add_of_nonneg_left (by positivity))

end Chowla02
