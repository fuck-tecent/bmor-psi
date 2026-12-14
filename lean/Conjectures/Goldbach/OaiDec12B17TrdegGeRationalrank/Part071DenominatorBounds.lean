import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part035Reindex
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part053CoeffsSubring
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part022Barrier
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part032Specialization
import Mathlib.RingTheory.Nilpotent.Exp
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part036PolylogShape
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part039ExponentialBounds
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part056RationalJets

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.ArithmeticArcs.ControlledArcs
section

/-!
# Controlled arithmetic arcs

The arc construction combines local polynomial interpolation with an
archimedean approximation to the exponential graph. The interface records
the rational polynomial, its denominator and height bounds, and the graph
estimate needed in the rank argument.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ArithmeticArcs

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
open MvPolynomial Filter

/-- A helper for using the archimedean condition in jets. -/
lemma exp_of_nil {A : Type*} [Ring A] [TopologicalSpace A] [IsTopologicalRing A]
    [Algebra ℚ A] {x : A} (hx : IsNilpotent x) : NormedSpace.exp x = IsNilpotent.exp x :=
  Grid.exp_of_pow_zero ℚ (pow_nilpotencyClass hx)

/-- Pointwise exponential reparametrization by log-increments. -/
def moved {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]
    {n : ℕ} (x : Coord n → ℂ) (W : Coord n → A) (j : Coord n) : A :=
  x j • NormedSpace.exp ((tatePeriod) • W j)

/-- Archimedean bounds for the exponential graph and the contact equations.

* `T` is an infinitesimal thickening of a point `t`;
* `x` is the point on the arc over `t`;
* `moved x W` is close to the lift along the arc to `T`;
* `graph` asserts near-exactness of the functional identity;
* `marked` and `charge` approximate restrictions from ambient
  to `T`, respectively for coordinates and for contact equations.
-/
structure Near
    {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] [Algebra ℚ A]
    {n w : ℕ}
    (bound err : ℝ) (R : ℕ)
    (stamp : Fin w → (MvPolynomial (Coord n) ℤ)) (g : (MvPolynomial Unit) ℤ)
    (Xbar : Coord n → (MvPolynomial Unit) ℚ) (Q : Fin w → (MvPolynomial Unit) ℚ)
    (x : Coord n → ℂ) (T : A) (W : Coord n → A) : Prop where
  point (j) : ‖x j‖ ≤ 2
  log (j) : ‖Complex.log (x j)‖ ≤ 2
  increment (j) : ‖W j‖ ≤ 1
  norm_Xbar (j) : ‖aeval (fun _ => T) (Xbar j)‖ ≤ bound
  norm_Q (j) : ‖aeval (fun _ => T) (Q j)‖ ≤ bound
  graph (i) :
    ‖((tatePeriod) • W (.inl i) + algebraMap ℂ A (Complex.log (x (.inl i)))) -
      (moved x W (.inr i) - 1)‖ ≤ err
  marked (j) : ‖aeval (fun _ => T) (Xbar j) - moved x W j‖ ≤ err
  charge (j) : ‖aeval (fun _ => T) g ^ R * aeval (fun _ => T) (Q j) -
    aeval (moved x W) (stamp j)‖ ≤ err

variable {I : Type} {c : GrowthScale I} {p n : ℕ} [Fact p.Prime] {z : Fin n → ℂ_[p]}
    {t : ℂ_[p]} {tc : ℂ} {L w : ℕ}

/-- Degree, norm, and denominator bounds for a family of rational polynomials. -/
structure Cost (c : GrowthScale I) (D0 : I → ℕ) (f : I → (MvPolynomial Unit) ℚ) : Prop where
  degree : c.Rate (fun i => ((f i).totalDegree : ℝ)) (1 - c.a / 2)
  norm : c.Rate (fun i => Real.log (1 + ‖f i‖)) (1 - c.a / 2)
  clears : ∀ᶠ i in c.U, ∃ P : (MvPolynomial Unit) ℤ, P.map (Int.castRingHom ℚ) = (D0 i : ℚ) • f i

/-- An approximating arc with rational jet and division polynomials,
coefficient bounds, and archimedean error estimates for the contact equations. -/
structure ControlledArc (R : ℕ) (P : Packet c z t tc L)
    (stamp : I → Fin w → (MvPolynomial (Coord n) ℤ)) where
  base : Calibration.Base P
  D0 : I → ℕ
  denom (i) : base.D i = D0 i ^ (R + 1)
  /-- Its R-th power vanishes through the common t-jet. -/
  g : (MvPolynomial Unit) ℤ
  /-- At the common parameter (so the R-th power gives zero in the low-order jet). -/
  root : aeval (fun _ => tc) g = 0
  g0 : aeval (fun _ => (0 : ℤ)) g ≠ 0
  /-- Truncated coordinates. -/
  Xbar : I → Coord n → (MvPolynomial Unit) ℚ
  /-- Approximate quotients of stamp restrictions by g^R. -/
  Q : I → Fin w → (MvPolynomial Unit) ℚ
  cost_Xbar (j) : Cost c D0 (fun i => Xbar i j)
  cost_Q (j) : Cost c D0 (fun i => Q i j)
  arch {A : Type} [NormedCommRing A] [NormedAlgebra ℂ A] [Algebra ℚ A]
      [CompleteSpace A] [NormOneClass A] (π : A →ₐ[ℂ] ℂ) (hπ : ∀ s, ‖π s‖ ≤ ‖s‖) :
    ∀ᶠ i in c.U, ∀ σ : OAI.NumberTheory.Transcendence.Schanuel.Places.Arch,
      (∀ j, ‖σ (P.b i j)‖ ≤ Real.exp (c.k i ^ (c.a / 100))) →
      ∀ T : A, ‖T‖ ≤ Real.exp (-(c.k i ^ (2 * c.a / 3))) →
      ∃ W : Coord n → A, (∀ j, π (W j) = 0) ∧
        Near (Real.exp (c.k i)) (Real.exp (-(c.k i ^ (1 + c.a / 10))))
          R (stamp i) g (Xbar i) (Q i) (base.arc i σ (π T)) T W

class HasControlledArcs : Prop where
  exists_controlledArc {p n : ℕ} [Fact p.Prime] (z : Fin n → ℂ_[p]) (hz : ∀ j, IsAlgebraic ℚ_[p] (z j))
      (R : ℕ) (hR : 0 < R) (e : ProductFormula.PadicAlgEquiv p) :
    ∃ (j : ℕ) (tc : ℂ), IsAlgebraic ℚ tc ∧
      ∀ {I : Type} (c : GrowthScale I) (L) (P : Packet c (fun i => (p : ℂ_[p]) ^ j * z i) (e tc) tc L)
        {w : ℕ} (stamp : I → Fin w → (MvPolynomial (Coord n) ℤ)),
        (∀ l, c.Sub (fun i => ((stamp i l).totalDegree : ℝ))) →
        (∀ l, c.Sub (fun i => Real.log (1 + ‖stamp i l‖))) →
        (∀ᶠ i in c.U, ∀ l, aeval (P.b i) (stamp i l) = 0) →
        Nonempty (ControlledArc R P stamp)

end OAI.NumberTheory.Transcendence.PadicSchanuel.ArithmeticArcs

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.ArithmeticArcs.DenominatorBounds
section

/-!
# Denominator and height bounds for arithmetic arcs

Factorial divisibility gives per-order bounds for the coefficients of the
division polynomials. We estimate their cost at finite places and assemble the
bounds over all places.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ArithmeticArcs
open Polynomial OAI.NumberTheory.Transcendence.Schanuel.Places Filter
open scoped Mass OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {p R n : ℕ} [Fact p.Prime]

/-! ## Amortized denominators -/

/-- A single factorial (of twice the top order) gives good
per-degree bounds even at the low orders. -/
lemma amortize {J h : ℕ} (h_order : h ≤ J) : h.factorial ^ J ∣ (2 * J).factorial ^ h := by
  rcases Nat.eq_zero_or_pos h with rfl | hp
  · simp
  let m := J / h + 1
  have lo : J ≤ m * h := ((Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)).le
  have hi : m * h ≤ 2 * J := by
    simpa [m, add_mul, two_mul] using add_le_add (Nat.div_mul_le_self J h) h_order
  have t : h.factorial ^ m ∣ (m * h).factorial := by
    simpa using Nat.prod_factorial_dvd_factorial_sum (Finset.range m) (fun _ => h)
  refine (pow_dvd_pow _ lo).trans ?_
  rw [pow_mul]; exact pow_dvd_pow_of_dvd (t.trans (Nat.factorial_dvd_factorial hi)) _

namespace InterpolationContext

/-- Cost per degree at a place. -/
def slope (d : InterpolationContext p R) (J : ℕ) (v : Place) : ℝ :=
  v.a * Real.log (d.bw J) +
    (v.a * Real.log (2 * J).factorial - v.log (2 * J).factorial) / J

lemma fac_fee (m : ℕ) (v : Place) : v.log m.factorial ≤ v.a * Real.log m.factorial := by
  rw [← v.abv_le_exp_iff (Nat.cast_ne_zero.mpr m.factorial_ne_zero)]
  simpa using v.int_le m.factorial

variable (d : InterpolationContext p R)

lemma le_slope (J) (v : Place) : v.a * Real.log (d.bw J) ≤ d.slope J v :=
  le_add_of_nonneg_right <|
    div_nonneg (sub_nonneg.mpr (fac_fee ..)) (Nat.cast_nonneg _)

lemma slope_nn (J v) : 0 ≤ d.slope J v :=
  (mul_nonneg v.a_nonneg (Real.log_nonneg (d.bw_ge J))).trans (d.le_slope ..)

lemma slope_light (J) : Light (d.slope J) :=
  .add (.mul_const .a _) (.div_const (.sub (.mul_const .a _) (.log _)) _)

lemma mean_slope (J) (μ : Law) :
    μ.mean (d.slope J) = Real.log (d.bw J) + Real.log (2 * J).factorial / J := by
  unfold slope
  simp only [mean_add, mean_mul_const, mean_div_const, mean_sub, μ.mean_a, μ.mean_log,
    sub_zero, one_mul]

lemma slope_fin (w : FinitePlace) {J h : ℕ} (hp : 0 < J) (h_order : h ≤ J) {x : ℂ}
    {a : ℤ} (ha : (a : ℂ) = h.factorial * x) :
    (Place.fin w).log x ≤ h * d.slope J (.fin w) := by
  let v := Place.fin w
  by_cases hx : x = 0
  · rw [hx, Place.log_zero]; exact mul_nonneg (Nat.cast_nonneg _) (d.slope_nn ..)
  have hlog : v.log (((2 * J).factorial : ℂ) ^ h * x ^ J) ≤ 0 := by
    obtain ⟨b, hb⟩ := amortize h_order
    rw [← Nat.cast_pow, hb, Nat.cast_mul, Nat.cast_pow, mul_comm _ (b : ℂ),
      mul_assoc, ← mul_pow, ← ha]
    refine (le_max_left _ _).trans (v.max_log_le le_rfl ?_)
    simpa [v] using v.int_le (b * a ^ J)
  have hf : ((2 * J).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [v.log_mul (pow_ne_zero _ hf) (pow_ne_zero _ hx), v.log_pow, v.log_pow] at hlog
  simp only [slope, Place.a_fin, zero_mul, zero_add]
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith

end InterpolationContext

/-! ## Path budget -/

variable {d : InterpolationContext p R} {z : Fin n → ℂ_[p]}

namespace Strip

variable {J : ℕ} (S : Strip d J z)

lemma Xi_fits (v : Place) (j) {h} (h_order : h < J) :
    v.log ((S.Xi j).coeff h) ≤ h * d.slope J v := by
  cases v with
  | fin w =>
    obtain ⟨a, ha⟩ := S.Xi_clears_coeff j h_order
    exact d.slope_fin w S.pos h_order.le (a := a) (by exact_mod_cast ha)
  | arch σ =>
    refine (le_max_left _ _).trans ((Place.arch σ).max_log_le
      (mul_nonneg (Nat.cast_nonneg _) (d.slope_nn ..)) ?_)
    refine le_trans ?_ (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (d.le_slope ..) (Nat.cast_nonneg _)))
    rw [Place.a_arch, one_mul, Real.exp_nat_mul,
      Real.exp_log (one_pos.trans_le (d.bw_ge J)), Place.abv_arch, map_ratCast]
    simpa [← Rat.norm_cast_real] using S.Xi_coeff_le j h_order

variable (tc : ℂ) (b : Coord n → ℂ)

lemma interp_height (μ : Law) (j) :
    μ.h (aeval tc (S.Xi j)) ≤ Real.log J + J * (μ.mean (d.slope J) + μ.h tc) := by
  have hd : (S.Xi j).natDegree < J := by
    by_cases h : S.Xi j = 0
    · simpa [h] using S.pos
    exact (natDegree_lt_iff_degree_lt h).mpr (S.Xi_degree _)
  let r (v : Place) := d.slope J v + max (v.log tc) 0
  have rl : Light r := .add (d.slope_light J) (.max (.log tc) .zero)
  have rn (v) : 0 ≤ r v := add_nonneg (d.slope_nn ..) (le_max_right ..)
  rw [show Real.log J + _ = μ.mean (fun v => v.a * Real.log J + J * r v) by
    rw [mean_add, mean_mul_const, μ.mean_a, one_mul, mean_const_mul]; unfold r; rw [mean_add]; rfl]
  refine μ.h_le (.add (.mul_const .a _) (.const_mul _ rl))
    (fun v => add_nonneg (mul_nonneg v.a_nonneg (Real.log_nonneg (by exact_mod_cast S.pos)))
      (mul_nonneg (Nat.cast_nonneg _) (rn v))) fun v => ?_
  rw [aeval_def, eval₂_eq_sum_range' _ hd]
  refine (v.sum_le (r := J * r v) ?_).trans (by rw [Finset.card_range])
  intro h h_order
  have hj := Finset.mem_range.mp h_order
  refine le_trans ?_ (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) (rn v)))
  unfold r; rw [mul_add]
  exact v.mul_le ((v.abv_le_exp_log _).trans (Real.exp_le_exp.mpr (S.Xi_fits v j hj)))
    (by rw [Real.exp_nat_mul, map_pow]
        exact pow_le_pow_left₀ (v.abv.nonneg _) (v.le_exp_max_log _) _)

/-- Pay for a whole path: its rational-part slope, plus the heights
of pads amortized over the path length. -/
def budget (v : Place) : ℝ :=
  d.slope J v + (∑ j, max (v.log (S.pad tc b j)) 0) / J

lemma le_budget (v) : d.slope J v ≤ S.budget tc b v :=
  le_add_of_nonneg_right (div_nonneg (Finset.sum_nonneg fun _ _ => le_max_right ..)
    (Nat.cast_nonneg _))

lemma budget_nn (v) : 0 ≤ S.budget tc b v :=
  (d.slope_nn ..).trans (S.le_budget ..)

lemma budget_light : Light (S.budget tc b) :=
  .add (d.slope_light J) (.div_const (.sum _ fun _ _ => .max (.log _) .zero) _)

lemma budget_path (v : Place) (j h) :
    v.log ((S.path tc b j).coeff h) ≤ h * S.budget tc b v := by
  rw [path_coeff]
  split
  · exact (S.Xi_fits v j ‹_›).trans
      (mul_le_mul_of_nonneg_left (S.le_budget ..) (Nat.cast_nonneg _))
  split
  · subst h
    rw [budget, mul_add, mul_div_cancel₀ _ (by exact_mod_cast S.pos.ne')]
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (d.slope_nn ..)))
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => le_max_right ..) (Finset.mem_univ j))
    exact le_max_left ..
  rw [Place.log_zero]
  exact mul_nonneg (Nat.cast_nonneg _) (S.budget_nn ..)

lemma mean_budget (μ : Law) :
    μ.mean (S.budget tc b) = μ.mean (d.slope J) + (∑ j, μ.h (S.pad tc b j)) / J := by
  unfold budget; rw [mean_add, mean_div_const, mean_sum]; rfl

end Strip

/-! ## The asymptotic family -/

variable {I : Type}

def target (c : GrowthScale I) : ℝ := 1 - c.a / 2

lemma target_nn (c : GrowthScale I) : 0 ≤ target c := by
  unfold target; linarith only [c.a_lt]

lemma target_lt (c : GrowthScale I) : target c < 1 := by
  unfold target; linarith only [c.a_pos]

variable {c : GrowthScale I} {tc : ℂ} {L w : ℕ}

/-- A family of local arc jets with prescribed growth of lengths and contact equations. -/
structure ArcJetFamily (d : InterpolationContext p R) (P : Packet c z d.t tc L)
    (stamp : I → Fin w → (MvPolynomial (Coord n) ℤ)) where
  tc_ne : tc ≠ 0
  tc_alg : IsAlgebraic ℚ tc
  tc_height : c.Sub (fun i => (P.μ i).h tc)
  tiny (j) : c.PolynomialBounds (fun i => stamp i j) 0
  vanish : ∀ᶠ i in c.U, ∀ j, MvPolynomial.aeval (P.b i) (stamp i j) = 0
  J : I → ℕ
  length : c.HasPowerOrder (fun i => (J i : ℝ)) (target c)
  S (i) : Strip d (J i) z

/-- The logarithm of the factorial preserves the rate bound. -/
lemma rate_fac {m : I → ℕ} {e : ℝ} (hm : c.Rate (fun i => (m i : ℝ)) e)
    (pos : ∀ i, 0 < m i) :
    c.Rate (fun i => Real.log (m i).factorial) e := by
  refine (hm.mul_sub (hm.poly.log (.of_forall fun i => by exact_mod_cast pos i))).of_le ?_
  refine .of_forall fun i => ⟨Real.log_nonneg (by exact_mod_cast (m i).factorial_pos), ?_⟩
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow (m i))

namespace ArcJetFamily

variable {P : Packet c z d.t tc L} {stamp : I → Fin w → (MvPolynomial (Coord n) ℤ)}
    (s : ArcJetFamily d P stamp)

lemma bw_poly : c.Poly (fun i => d.bw (s.J i)) :=
  ((s.length.rate.poly.add (c.poly_const _)).mul (c.poly_const _)).add (c.poly_const _)

lemma slope_rate : c.Sub (fun i => (P.μ i).toLaw.mean (d.slope (s.J i))) := by
  simp only [d.mean_slope]
  refine (s.bw_poly.log (.of_forall fun _ => d.bw_ge _)).add ?_
  have h : c.Rate (fun i => Real.log (2 * s.J i).factorial) (target c) := by
    refine rate_fac ?_ (fun i => Nat.mul_pos (by decide) (s.S i).pos)
    push_cast; exact s.length.rate.const_mul _
  exact (h.div s.length.hi).mono (sub_self _).le

lemma interp_rate (j) : c.Rate (fun i => (P.μ i).h (aeval tc ((s.S i).Xi j))) (target c) :=
  ((s.length.log_sub.mono (target_nn c)).add
    (s.length.rate.mul_sub (s.slope_rate.add s.tc_height))).of_le
      (.of_forall fun i => ⟨Law.h_nonneg .., (s.S i).interp_height ..⟩)

lemma pad_height (j) : c.Rate (fun i => (P.μ i).h ((s.S i).pad tc (P.b i) j)) (target c) := by
  refine (((c.rate_const (Real.log 2) (target_nn c)).add
    (((P.b_height j).mono (target_nn c)).add (s.interp_rate j))).add
      (s.length.rate.mul_sub s.tc_height)).of_le ?_
  refine .of_forall fun i => ⟨Law.h_nonneg .., (Law.h_div ..).trans ?_⟩
  rw [Law.h_pow]
  refine add_le_add ?_ le_rfl
  rw [sub_eq_add_neg]
  exact (Law.h_add ..).trans (by rw [Law.h_neg])

lemma budget_rate :
    c.Sub (fun i => (P.μ i).toLaw.mean ((s.S i).budget tc (P.b i))) := by
  simp only [Strip.mean_budget]
  exact s.slope_rate.add
    (((GrowthScale.rate_sum (s := Finset.univ) (fun j _ => s.pad_height j)).div s.length.hi).mono
      (sub_self _).le)

/-! ## Common denominator -/

def count (stamp : I → Fin w → (MvPolynomial (Coord n) ℤ)) (i : I) : ℕ :=
  1 + ∑ j, (stamp i j).totalDegree

include s in
lemma count_rate : c.Sub (fun i => (count stamp i : ℝ)) := by
  unfold count
  push_cast
  exact (c.sub_const 1).add (GrowthScale.rate_sum fun j _ => (s.tiny j).degree)

/-- A common denominator, before removing p-factors. -/
def rough (i) := d.r.den ^ (s.J i + 1) * (s.J i).factorial ^ count stamp i

lemma rough_pos (i) : 0 < s.rough i :=
  Nat.mul_pos (pow_pos d.r.den_pos _) (pow_pos (Nat.factorial_pos _) _)

lemma rough_rate : c.Rate (fun i => Real.log (s.rough i)) (target c) := by
  unfold rough
  simp only [Nat.cast_mul, Nat.cast_pow, Real.log_mul
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr d.r.den_ne_zero))
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))),
    Real.log_pow, Nat.cast_add, Nat.cast_one]
  exact ((s.length.rate.add_const 1 (target_nn c)).mul_const _).add <|
    s.count_rate.sub_mul (rate_fac s.length.rate fun i => (s.S i).pos)

def D0 (i) := ordCompl[p] (s.rough i)

lemma D0_pos (i) : 0 < s.D0 i := Nat.ordCompl_pos _ (s.rough_pos i).ne'

lemma D0_coprime (i) : Nat.Coprime p (s.D0 i) :=
  Nat.coprime_ordCompl Fact.out (s.rough_pos i).ne'

lemma D0_rate : c.Rate (fun i => Real.log (s.D0 i)) (target c) := by
  refine s.rough_rate.of_le (.of_forall fun i => ?_)
  have hi : (1 : ℝ) ≤ s.D0 i := by exact_mod_cast s.D0_pos i
  exact ⟨Real.log_nonneg hi,
    Real.log_le_log (one_pos.trans_le hi) (Nat.cast_le.mpr (Nat.ordCompl_le ..))⟩

lemma Xi_clear (i j) : Clears (s.D0 i) ((s.S i).Xi j) := by
  refine (((s.S i).Xi_clears j).mono (dvd_mul_of_dvd_right ?_ _)).away ((s.S i).Xi_unit j)
  unfold count; rw [pow_add, pow_one]; exact dvd_mul_right ..

lemma Q_clear_rough (i j) : Clears (s.rough i) ((s.S i).Q (stamp i j)) := by
  refine ((s.S i).Q_clears _).mono (mul_dvd_mul_left _ (pow_dvd_pow _ ?_))
  exact le_add_of_nonneg_of_le (Nat.zero_le _) <|
    Finset.single_le_sum (fun k _ => Nat.zero_le (stamp i k).totalDegree) (Finset.mem_univ j)

/-- Fixed impediments to local arithmetic are overcome by
approximation precision. -/
lemma absorb {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∀ᶠ i in c.U, Real.exp (-c.k i) ≤ x ^ s.J i * y := by
  filter_upwards [((s.length.rate.mul_const (Real.log x)).add_const
    (Real.log y) (target_nn c)).neg.vs c.height_hasPowerOrder.hi (target_lt c)] with i hi
  rw [← Real.le_log_iff_exp_le (by positivity), Real.log_mul (by positivity) hy.ne',
    Real.log_pow]
  exact neg_le.mp hi.le

lemma Q_clear :
    ∀ᶠ i in c.U, ∀ j, Clears (s.D0 i) ((s.S i).Q (stamp i j)) := by
  filter_upwards [P.hits, s.vanish, s.absorb (norm_pos_iff.mpr d.Pk0) d.δ_pos]
    with i hi hv hj
  -- As in Calibration.Envelope (modified)
  obtain ⟨σ, hσ⟩ : (P.bag i 0).Nonempty := by
    have h : 0 < (P.μ i).mass (P.bag i 0) := (c.kpow_pos i _).trans_le (hi 0)
    refine Set.nonempty_iff_ne_empty.mpr fun he => ?_
    simp [he, ProductFormula.Law.mass, mean_zero] at h
  exact fun j => (s.Q_clear_rough i j).away
    ((s.S i).Q_unit (σ := σ.toAlgHom) (hv j) (Real.exp_pos _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (c.k_pos i).le)) hj hσ.2.1)

/-- ArithmeticArcs exported to the strobe. -/
def base : Calibration.Base P where
  t_ne := d.t_ne
  t_lt := d.t_lt
  tc_alg := s.tc_alg
  D i := s.D0 i ^ (R + 1)
  D_pos i := pow_pos (s.D0_pos i) _
  D_coprime i := (s.D0_coprime i).pow_right _
  D_log := by
    simp only [Nat.cast_pow, Real.log_pow]
    exact s.D0_rate.const_mul _
  X i := (s.S i).path tc (P.b i)
  coeff_zero i := (s.S i).path_zero _ _
  eval_tc i := (s.S i).eval _ _ s.tc_ne
  paid := by
    filter_upwards [s.absorb (norm_pos_iff.mpr d.t_ne) one_pos] with i hi
    rw [mul_one] at hi
    exact fun _ σ hσ j => (s.S i).paid (σ := σ.toAlgHom) hσ.1 ((hσ.2.1 j).trans hi)
  budget := ⟨_, s.budget_rate, .of_forall fun i =>
    ⟨(s.S i).budget_light .., fun _ =>
      ⟨(s.S i).budget_nn .., (s.S i).budget_path _ _ _⟩⟩⟩

/-! ## Mass and payload -/

lemma exp_pow_J {A : Type*} [SeminormedRing A] [NormOneClass A] {x : I → A}
    (hx : c.ExpRate x 0) :
    c.ExpRate (fun i => x i ^ s.J i) (target c) :=
  (hx.pow_rate s.length.rate (add_nonneg le_rfl (target_nn c))).mono (zero_add _).le

lemma Z_poly (j) : c.Poly (fun i => (s.S i).Z j) :=
  s.bw_poly.of_bound (.of_forall fun i =>
    (le_add_of_nonneg_right zero_le_one).trans ((s.S i).Z_mass _))

lemma raw_rate (j) : c.ExpRate (fun i => (s.S i).raw (s.J i) j) (target c) :=
  (s.exp_pow_J s.bw_poly.expRate).of_bound
    (.of_forall fun i => (s.S i).raw_mass (s.S i).pos _)

lemma Xi_rate (j) : c.ExpRate (fun i => (s.S i).Xi j) (target c) :=
  (s.exp_pow_J s.bw_poly.expRate).of_bound
    (.of_forall fun i => (s.S i).Xi_mass _)

lemma inv_rate : c.ExpRate (fun i => d.invPoly (s.J i)) (target c) :=
  ((c.expRate_const ‖d.r‖ (target_nn c)).mul
    (s.exp_pow_J (c.expRate_const (‖d.rem‖ + 1) le_rfl))).of_bound
      (.of_forall fun _ => d.invPoly_mass _)

include s in
lemma stamp_rate {A : Type*} [SeminormedCommRing A] [Algebra ℤ A] [NormOneClass A]
    {x : I → Coord n → A} (hx : ∀ j, c.ExpRate (fun i => x i j) (target c)) (j) :
    c.ExpRate (fun i => MvPolynomial.aeval (x i) (stamp i j)) (target c) := by
  refine ((s.tiny j).aeval ?_ hx (target_nn c)
    (add_nonneg le_rfl (target_nn c))).mono (zero_add _).le
  intro a
  simpa using norm_zsmul_le a (1 : A)

def quotient (i j) := (s.S i).Q (stamp i j)

lemma Q_rate (j) : c.ExpRate (fun i => s.quotient i j) (target c) :=
  (s.inv_rate.mul (s.stamp_rate s.Xi_rate j)).of_norm_le (.of_forall fun _ => Mass.cut_le ..)

lemma plot_trim {f : I → ℚ[X]} (hd : ∀ i, (f i).degree < s.J i) (hn : c.ExpRate f (target c)) :
    c.PolynomialBounds (fun i => mv (f i)) (target c) :=
  ⟨s.length.rate.of_le (.of_forall fun i =>
    ⟨Nat.cast_nonneg _, Nat.cast_le.mpr ((mv_degree _).trans
      (natDegree_le_iff_degree_le.mpr (hd i).le))⟩), hn⟩

def Xm (i j) := mv ((s.S i).Xi j)
def Qm (i j) := mv (s.quotient i j)

lemma Xi_plot (j) : c.PolynomialBounds (fun i => s.Xm i j) (target c) :=
  s.plot_trim (fun i => (s.S i).Xi_degree _) (s.Xi_rate j)

lemma Q_plot (j) : c.PolynomialBounds (fun i => s.Qm i j) (target c) :=
  s.plot_trim (fun i => (s.S i).Q_degree _) (s.Q_rate j)

lemma Xi_cost (j) : Cost c s.D0 (fun i => s.Xm i j) :=
  ⟨(s.Xi_plot j).degree, (s.Xi_plot j).size, .of_forall fun i => (s.Xi_clear i j).payload⟩

lemma Q_cost (j) : Cost c s.D0 (fun i => s.Qm i j) :=
  ⟨(s.Q_plot j).degree, (s.Q_plot j).size, s.Q_clear.mono fun _ h => (h j).payload⟩

end ArcJetFamily

end OAI.NumberTheory.Transcendence.PadicSchanuel.ArithmeticArcs

end
end
