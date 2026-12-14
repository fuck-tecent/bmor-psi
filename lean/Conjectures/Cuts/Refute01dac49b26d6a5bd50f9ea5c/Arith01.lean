import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Filter.FilterProduct
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior002
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior013
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior030
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior106
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior003
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior105

-- Section Jac00
section
-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.LogDifferential.Basic
section
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry

variable (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K]

def dlog (x : K) : Ω[K⁄k] := x⁻¹ • KaehlerDifferential.D k K x

def logLattice (O : ValuationSubring K) : Submodule O Ω[K⁄k] :=
  Submodule.span O (Set.range (dlog k))

lemma dlog_mem (O : ValuationSubring K) (x : K) : dlog k x ∈ logLattice k O :=
  Submodule.subset_span ⟨_, rfl⟩

@[simp] lemma dlog_zero : dlog k (0 : K) = 0 := by simp [dlog]
@[simp] lemma dlog_one : dlog k (1 : K) = 0 := by simp [dlog]

lemma self_smul_dlog (x : K) : x • dlog k x = KaehlerDifferential.D k K x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [dlog, smul_smul, mul_inv_cancel₀ hx, one_smul]

lemma dlog_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    dlog k (x * y) = dlog k x + dlog k y := by
  rw [add_comm]
  unfold dlog
  rw [Derivation.leibniz, smul_add, smul_smul, smul_smul]
  rw [show (x * y)⁻¹ * x = y⁻¹ by rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hx, mul_one]]
  rw [mul_inv, mul_assoc, inv_mul_cancel₀ hy, mul_one]

lemma dlog_inv (x : K) : dlog k x⁻¹ = - dlog k x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [eq_neg_iff_add_eq_zero, ← dlog_mul _ (inv_ne_zero hx) hx, inv_mul_cancel₀ hx, dlog_one]

lemma dlog_div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    dlog k (x / y) = dlog k x - dlog k y := by
  rw [div_eq_mul_inv, dlog_mul _ hx (inv_ne_zero hy), dlog_inv, sub_eq_add_neg]

lemma map_dlog (L : Type*) [Field L] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    (x : K) :
    KaehlerDifferential.map k k K L (dlog k x) = dlog k (algebraMap K L x) := by
  unfold dlog
  rw [map_smul, KaehlerDifferential.map_D, ← map_inv₀, IsScalarTower.algebraMap_smul]

lemma span_dlog : Submodule.span K (Set.range (dlog k (K := K))) = ⊤ := by
  apply top_unique
  rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  rw [← self_smul_dlog]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

structure DlogIsometry : Prop where

  restrict (k E : Type) {K : Type} [Field k] [CharZero k] [Field E] [Field K]
    [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    (O : ValuationSubring K) (hk : ∀ x, algebraMap k K x ∈ O)
    (ω : Ω[K⁄k]) (h : ω ∈ logLattice k O)
    (h' : ω ∈ Submodule.span K (Set.range (fun x => dlog k (algebraMap E K x)))) :
    ω ∈ Submodule.span O (Set.range (fun x => dlog k (algebraMap E K x)))

  residue (k : Type) {K κ : Type} [Field k] [CharZero k] [Field K] [Field κ]
    [Algebra k K] (O : ValuationSubring K) (hk : ∀ x, algebraMap k K x ∈ O)
    (red : O →+* κ) [IsLocalHom red]
    (ord : K → κ)
    (hz : ∀ x, x ∈ O → x⁻¹ ∈ O → ord x = 0)
    (hm : ∀ x y : K, x ≠ 0 → y ≠ 0 → ord (x * y) = ord x + ord y)
    {ι : Type} (s : Finset ι) (a : ι → O) (x : ι → K)
    (h : ∑ i ∈ s, a i • dlog k (x i) = 0) :
    ∑ i ∈ s, red (a i) * ord (x i) = 0

end OAI.NumberTheory.Vojta.Geometry
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.Boundary.LogarithmicJacobian
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Boundary
open OAI.NumberTheory.Transcendence.Arith
open Filter

def charge {I : Type} (v : Place ℚ) (y : I → ℚ) : ℝ := by
  classical
  exact match v with
  | .inf _ => 0
  | .fin v => if ∀ i, v.abv (y i) = 1 then 0 else Real.log (v.resPrime.val : ℝ)

def RationalLogJacobianBound : Prop :=
  ∀ (S : Type) (u : Ultrafilter S) (H : S → ℝ), Tendsto H (u : Filter S) atTop →
  ∀ (E : Type) [Field E] [Algebra ℚ E]
    (φ : E →+* Germ (u : Filter S) ℚ) (ev : E → S → ℚ),
    (∀ a, φ a = (ev a : Germ (u : Filter S) ℚ)) →
    (∀ a, ∃ C : ℝ, ∀ᶠ s in (u : Filter S), height (ev a s) ≤ C * H s) →
  ∀ (I : Type) [Fintype I] [DecidableEq I] (x : I → E),
    AlgebraicIndependent ℚ x →
    IntermediateField.adjoin ℚ (Set.range x) = ⊤ →
  ∀ (b : Module.Basis I E Ω[E⁄ℚ]) (A : Type) [Fintype A] [Nonempty A]
    (y : A → I → E) (j : A → E),
    (∀ a, j a = b.det (fun i => dlog ℚ (y a i))) →
    (∀ a, j a ≠ 0) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s in (u : Filter S), ∀ c : Place ℚ → A,
      ∑ᶠ v : Place ℚ, (Real.log (v.abv (ev (j (c v)) s)) -
        charge v (fun i => ev (y (c v) i) s)) ≤ ε * H s

end OAI.NumberTheory.Vojta.Geometry.Boundary
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.Jacobian.IntegerCriterion
section
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian
open OAI.NumberTheory.Transcendence.Arith

def clearedJacobian {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]
    (Z : MvPolynomial I R) (N : I → MvPolynomial I R) : MvPolynomial I R :=
  Matrix.det (Matrix.of fun i j =>
    Z * MvPolynomial.pderiv j (N i) - N i * MvPolynomial.pderiv j Z)

def IntegerJacobianBound : Prop :=
  ∀ (I A : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype A] [DecidableEq A] [Nontrivial A]
    (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ),
    Z ≠ 0 → (∀ a i, N a i ≠ 0) → (∀ a, clearedJacobian Z (N a) ≠ 0) →
    ∀ ε : ℝ, 0 < ε →
    ∃ (P : MvPolynomial I ℤ) (H₀ : ℝ), P ≠ 0 ∧
    ∀ (x : I → ℤ) (y : A → I → ℤ),
      MvPolynomial.eval x P ≠ 0 →
      (∀ i, x i ≠ 0) →
      (∀ a i, y a i ≠ 0) →
      MvPolynomial.eval x Z ≠ 0 →
      (∀ a, MvPolynomial.eval x (clearedJacobian Z (N a)) ≠ 0) →
      (∀ a i, MvPolynomial.eval x (N a i) = MvPolynomial.eval x Z * y a i) →
      ∀ H : ℝ, H₀ ≤ H →
      (∀ i, |(x i : ℝ)| ≤ Real.exp H) →
      (∀ a i, |(y a i : ℝ)| ≤ Real.exp H) →
      ∀ c : Place ℚ → A,
      Gauge.mean (fun v : Place ℚ =>
        Real.log (v.abv (MvPolynomial.eval x (clearedJacobian Z (N (c v))))) -
        Gauge.arch v (∑ i, Real.log |(y (c v) i : ℝ)|)) ≤ ε * H

end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.Boundary.ChartBounds
section
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Boundary

open OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height

def logv (v : Place ℚ) (x : ℚ) : ℝ := Real.log (v.abv x)

lemma logv_mul (v : Place ℚ) {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logv v (x * y) = logv v x + logv v y := by
  unfold logv
  rw [map_mul, Real.log_mul (v.abv.pos hx).ne' (v.abv.pos hy).ne']

lemma logv_zpow (v : Place ℚ) (x : ℚ) (n : ℤ) :
    logv v (x ^ n) = n * logv v x := by
  rw [logv, map_zpow₀, Real.log_zpow, logv]

lemma logv_prod (v : Place ℚ) {ι : Type} (s : Finset ι) {x : ι → ℚ}
    (hx : ∀ i, x i ≠ 0) :
    logv v (∏ i ∈ s, x i) = ∑ i ∈ s, logv v (x i) := by
  unfold logv
  rw [map_prod, Real.log_prod (f := fun i => v.abv (x i)) (fun i _ => (v.abv.pos (hx i)).ne')]

lemma hasMean_logv (x : ℚ) : HasMean (fun v => logv v x) 0 := hasMean_log x

lemma hasMean_pos_logv (x : ℚ) :
    HasMean (fun v => max (logv v x) 0) (height x) := by
  have h := OAI.NumberTheory.ABC.hasMean_height_div x 1
  simp only [div_one, map_one] at h
  refine (congrArg (HasMean · (height x)) (funext fun v => ?_)).mp h
  unfold logv
  rcases le_total (v.abv x) 1 with hx | hx
  · rw [max_eq_right hx, Real.log_one,
      max_eq_right (Real.log_nonpos (v.abv.nonneg _) hx)]
  · rw [max_eq_left hx, max_eq_left (Real.log_nonneg hx)]

lemma hasMean_neg_logv (x : ℚ) :
    HasMean (fun v => max (-(logv v x)) 0) (height x) := by
  simpa only [logv, height_inv, map_inv₀, Real.log_inv] using hasMean_pos_logv x⁻¹

lemma hasMean_abs_logv (x : ℚ) :
    HasMean (fun v => |logv v x|) (2 * height x) := by
  have h (a : ℝ) : |a| = max a 0 + max (-a) 0 := by
    rcases le_total 0 a with ha | ha
    · rw [abs_of_nonneg ha, max_eq_left ha, max_eq_right (neg_nonpos.mpr ha), add_zero]
    · rw [abs_of_nonpos ha, max_eq_right ha, max_eq_left (neg_nonneg.mpr ha), zero_add]
  simp only [h, two_mul]
  exact (hasMean_pos_logv x).add (hasMean_neg_logv x)

lemma isIntegral_iff (x : ℚ) :
    IsIntegral ℤ x ↔ ∀ v : FinPlace ℚ, logv (.fin v) x ≤ 0 := by
  simp only [FinPlace.isIntegral_iff, logv, Place.abv_fin,
    Real.log_nonpos_iff (AbsoluteValue.nonneg _ _)]

lemma exists_int {x : ℚ} (hx : IsIntegral ℤ x) : ∃ z : ℤ, z = x :=
  IsIntegrallyClosed.isIntegral_iff.mp hx

lemma logv_intCast (v : NumberField.InfinitePlace ℚ) (z : ℤ) :
    logv (.inf v) z = Real.log |(z : ℝ)| :=
  congrArg Real.log ((v.map_intCast z).trans (Int.norm_eq_abs _))

lemma logv_inf_nonneg (v : NumberField.InfinitePlace ℚ) {x : ℚ} (hx : IsIntegral ℤ x) :
    0 ≤ logv (.inf v) x := by
  obtain ⟨z, rfl⟩ := exists_int hx
  rw [logv_intCast]
  by_cases hz : z = 0
  · simp [hz]
  · apply Real.log_nonneg
    exact_mod_cast Int.one_le_abs hz

lemma abs_le_exp_height (z : ℤ) :
    |(z : ℝ)| ≤ Real.exp (height (z : ℚ)) := by
  let v := (Classical.ofNonempty : NumberField.InfinitePlace ℚ)
  rw [← Int.norm_eq_abs, ← v.map_intCast]
  change (Place.inf v).abv z ≤ _
  simpa only [Module.finrank_self, Nat.cast_one, one_mul]
    using OAI.NumberTheory.ABC.abv_le_height (.inf v) z

def step (v : FinPlace ℚ) : ℝ := Real.log (v.resPrime.val : ℝ)

lemma step_pos (v : FinPlace ℚ) : 0 < step v :=
  Real.log_pos (by exact_mod_cast v.resPrime.property.one_lt)

def ord (v : FinPlace ℚ) (x : ℚ) : ℤ := - (v.valuation ℚ x).log

lemma logv_fin (v : FinPlace ℚ) (x : ℚ) :
    logv (.fin v) x = -(ord v x * step v) := by
  by_cases hx : x = 0
  · simp [hx, ord, logv]
  have he : v.e = 1 := Nat.eq_one_of_mul_eq_one_right (show v.e * v.f = 1 from
      (Place.fin v).rat_deg)
  rw [logv, Place.abv_fin, v.abv_eq_step hx, Real.log_zpow, FinPlace.step, he]
  simp [ord, step]

private lemma prime_ne_zero (v : FinPlace ℚ) : (v.resPrime.val : ℚ) ≠ 0 := by
  exact_mod_cast v.resPrime.property.ne_zero

lemma logv_prime (v w : FinPlace ℚ) [Decidable (w = v)] :
    logv (.fin v) w.resPrime.val = if w = v then -step v else 0 := by
  rw [logv, Place.abv_fin]
  split_ifs with h
  · subst w
    rw [v.abv_resPrime, Real.log_inv, step]
  · have hw : (w.resPrime.val : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal := by
      rw [v.prime_mem_iff _ w.resPrime.property]
      exact fun he => h (FinPlace.rat_resPrime_injective (Subtype.ext he.symm))
    have : v.abv w.resPrime.val = 1 := by
      simpa using (v.abv_eq_one_iff _).mpr hw
    rw [this, Real.log_one]

lemma exists_prescribed {f : Place ℚ → ℝ} (hf : Light f) (hf0 : ∀ v, 0 ≤ f v)
    (hfq : ∀ v : FinPlace ℚ, ∃ n : ℤ, f (.fin v) = n * step v) :
    ∃ r : ℚ, r ≠ 0 ∧ IsIntegral ℤ r ∧ height r ≤ mean f ∧
      ∀ v : FinPlace ℚ, logv (.fin v) r = - f (.fin v) := by
  classical
  choose n hn using hfq
  have hf' := hf.hasFiniteSupport.comp_of_injective Place.fin_injective
  let t := hf'.toFinset
  let y (w : FinPlace ℚ) : ℚ := (w.resPrime.val : ℚ) ^ n w
  have hy w : y w ≠ 0 := zpow_ne_zero _ (prime_ne_zero w)
  let r := ∏ w ∈ t, y w
  have hr (v : FinPlace ℚ) : logv (.fin v) r = -f (.fin v) := by
    rw [logv_prod _ t hy, Finset.sum_eq_single v]
    · rw [logv_zpow, logv_prime, ite_eq_left rfl, mul_neg, hn]
    · intro w _ hne
      rw [logv_zpow, logv_prime, ite_eq_right hne, mul_zero]
    · intro h
      have h0 : f (.fin v) = 0 := by
        by_contra hn
        exact h (hf'.mem_toFinset.mpr hn)
      rw [logv_zpow, logv_prime, ite_eq_left rfl, mul_neg, ← hn, h0, neg_zero]

  have hi : IsIntegral ℤ r := (isIntegral_iff r).mpr fun v => by
    rw [hr, neg_nonpos]; exact hf0 _
  refine ⟨r, Finset.prod_ne_zero_iff.mpr (fun w _ => hy w), hi,
    (hasMean_neg_logv _).le hf.hasMean (fun v => max_le ?_ (hf0 v)), hr⟩
  cases v with
  | fin v => rw [hr, neg_neg]
  | inf v => exact (neg_nonpos.mpr (logv_inf_nonneg v hi)).trans (hf0 _)

lemma exists_den (x : ℚ) :
    ∃ r : ℚ, r ≠ 0 ∧ IsIntegral ℤ r ∧ height r ≤ height x ∧ IsIntegral ℤ (x * r) ∧
      ∀ v : FinPlace ℚ, logv (.fin v) r = - max (logv (.fin v) x) 0 := by
  rw [← (hasMean_pos_logv x).eq]
  obtain ⟨r, h0, hi, hh, he⟩ := exists_prescribed
    (hasMean_pos_logv x).light (fun v => le_max_right _ _) (by
      intro v
      rcases le_total (logv (.fin v) x) 0 with h | h
      · exact ⟨0, by rw [max_eq_right h, Int.cast_zero, zero_mul]⟩
      · exact ⟨-ord v x, by rw [max_eq_left h, logv_fin, Int.cast_neg, neg_mul]⟩)
  refine ⟨r, h0, hi, hh, ?_, he⟩
  by_cases hx : x = 0
  · rw [hx, zero_mul]; exact isIntegral_zero
  rw [isIntegral_iff]
  intro v
  rw [logv_mul _ hx h0, he, ← sub_eq_add_neg]
  exact sub_nonpos.mpr (le_max_left _ _)

variable {A I : Type} [Fintype I]

lemma light_choice [Finite A] (c : Place ℚ → A)
    {f : A → Place ℚ → ℝ} (hf : ∀ a, Light (f a)) :
    Light fun v => f (c v) v :=
  light_iff_eventually.mpr ((eventually_all.mpr fun a => (hf a).eventually).mono
    (fun v h => h (c v)))

lemma hasMean_sum_abs_logv (y : I → ℚ) :
    HasMean (fun v => ∑ i, |logv v (y i)|) (∑ i, 2 * height (y i)) :=
  hasMean_sum (fun i _ => hasMean_abs_logv (y i))

lemma light_charge {y : I → ℚ} (hy : ∀ i, y i ≠ 0) : Light fun v => charge v y := by
  apply light_iff_eventually.mpr
  filter_upwards [eventually_all.mpr fun i => Place.eventually_one (hy i)] with v hv
  cases v with
  | inf v => rfl
  | fin v => exact ite_eq_left hv

def full (v : Place ℚ) (y : I → ℚ) : ℝ :=
  match v with
  | .inf _ => 0
  | .fin _ => ∑ i, |logv v (y i)|

lemma full_nonneg (v : Place ℚ) (y : I → ℚ) : 0 ≤ full v y := by
  cases v <;> rw [full]
  positivity

lemma full_le (v : Place ℚ) (y : I → ℚ) :
    full v y ≤ ∑ i, |logv v (y i)| := by
  cases v <;> rw [full]
  positivity

lemma light_full (y : I → ℚ) : Light fun v => full v y :=
  light_squeeze light_zero (hasMean_sum_abs_logv y).light
    (fun _ => full_nonneg ..) (fun _ => full_le ..)

lemma mean_full_le [Fintype A] (y : A → I → ℚ) (c : Place ℚ → A) :
    mean (fun v => full v (y (c v))) ≤ ∑ a, ∑ i, 2 * height (y a i) :=
  (light_choice c (fun a => light_full (y a))).hasMean.le
    (hasMean_sum (fun a _ => hasMean_sum_abs_logv (y a)))
    (fun v => (full_le ..).trans
      (Finset.single_le_sum (f := fun a => ∑ i, |logv v (y a i)|)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ (c v))))

open Asymptotics

structure Scale (S : Type) where
  u : Ultrafilter S
  H : S → ℝ
  tends : Tendsto H (u : Filter S) atTop

variable {S : Type}

namespace Scale

abbrev l (μ : Scale S) : Filter S := μ.u

def K (μ : Scale S) := Germ μ.l ℚ

instance (μ : Scale S) : Field μ.K := inferInstanceAs (Field (Germ μ.l ℚ))
instance (μ : Scale S) : CharZero μ.K := inferInstanceAs (CharZero (Germ μ.l ℚ))

def q (μ : Scale S) : (S → ℚ) →+* μ.K := Germ.coeRingHom μ.l

variable {μ : Scale S}

lemma q_surjective (μ : Scale S) : Function.Surjective μ.q := Quotient.mk_surjective

lemma q_eq {x y : S → ℚ} : μ.q x = μ.q y ↔ ∀ᶠ s in μ.l, x s = y s := Germ.coe_eq

lemma q_ne_zero {x : S → ℚ} : μ.q x ≠ 0 ↔ ∀ᶠ s in μ.l, x s ≠ 0 := by
  rw [← map_zero μ.q, Ne, q_eq]
  exact Ultrafilter.eventually_not.symm

lemma q_zpow (μ : Scale S) (x : S → ℚ) (n : ℤ) :
    μ.q (x ^ n) = μ.q x ^ n := by
  cases n with
  | ofNat n => exact map_pow μ.q x n
  | negSucc n => exact congrArg Inv.inv (map_pow μ.q x _)

lemma nonneg (μ : Scale S) : ∀ᶠ s in μ.l, 0 ≤ μ.H s :=
  μ.tends.eventually (eventually_ge_atTop 0)

private lemma eventually_le {f : S → ℝ} {C : ℝ}
    (h : ∀ᶠ s in μ.l, ‖f s‖ ≤ C * ‖μ.H s‖) :
    ∀ᶠ s in μ.l, f s ≤ C * μ.H s := by
  filter_upwards [μ.nonneg, h] with s hs h'
  rw [Real.norm_of_nonneg hs] at h'
  exact (le_abs_self _).trans h'

lemma big_bound {f : S → ℝ} (h : f =O[μ.l] μ.H) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in μ.l, f s ≤ C * μ.H s := by
  obtain ⟨C, hC, h⟩ := h.exists_pos
  exact ⟨C, hC, eventually_le h.bound⟩

lemma little_bound {f : S → ℝ} (h : f =o[μ.l] μ.H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in μ.l, f s ≤ ε * μ.H s := eventually_le (h.bound hε)

abbrev Moderate (μ : Scale S) (x : S → ℚ) : Prop := (fun s => height (x s)) =O[μ.l] μ.H

lemma moderate_of_bound {x : S → ℚ}
    (h : ∃ C : ℝ, ∀ᶠ s in μ.l, height (x s) ≤ C * μ.H s) :
    μ.Moderate x := by
  obtain ⟨C, h⟩ := h
  apply isBigO_iff.mpr
  use C
  filter_upwards [μ.nonneg, h] with s hs h'
  simpa only [Real.norm_of_nonneg (height_nonneg _), Real.norm_of_nonneg hs]

lemma moderate_of_le {x : S → ℚ} {f : S → ℝ}
    (hf : f =O[μ.l] μ.H) (h : ∀ s, height (x s) ≤ f s) : μ.Moderate x :=
  (isBigO_of_le _ (fun s => by
    rw [Real.norm_of_nonneg (height_nonneg _)]
    exact (h s).trans (le_abs_self _))).trans hf

lemma moderate_one : μ.Moderate 1 :=
  moderate_of_bound ⟨0, by simp⟩

lemma Moderate.mul {x y : S → ℚ} (hx : μ.Moderate x) (hy : μ.Moderate y) :
    μ.Moderate (x * y) :=
  moderate_of_le (hx.add hy) (fun s => height_mul_le (x s) (y s))

lemma Moderate.zpow {x : S → ℚ} (hx : μ.Moderate x) (n : ℤ) :
    μ.Moderate (x ^ n) := by
  cases n with
  | ofNat n =>
    exact moderate_of_le (hx.const_mul_left (n : ℝ)) (fun s => (height_pow (x s) n).le)
  | negSucc n =>
    exact moderate_of_le (hx.const_mul_left (n.succ : ℝ))
      (fun s => ((height_inv _).trans (height_pow (x s) n.succ)).le)

end Scale

variable {I A : Type} [Fintype I] [DecidableEq I]

section

variable {K : Type} [Field K] [Algebra ℚ K]

def ld (D : Derivation ℚ K K) (x : K) : K := D x / x

def jac (D : I → Derivation ℚ K K) (y : I → K) : K :=
  Matrix.det (Matrix.of fun i j => ld (D i) (y j))

lemma ne_zero_of_jac {D : I → Derivation ℚ K K} {y : I → K}
    (h : jac D y ≠ 0) (i : I) : y i ≠ 0 := by
  intro he
  apply h
  exact Matrix.det_eq_zero_of_column_eq_zero i (fun j => by simp [he, ld])

end

structure Menu (μ : Scale S) (I A : Type) [Fintype I] [DecidableEq I] where
  D : I → Derivation ℚ μ.K μ.K
  y : A → I → S → ℚ
  j : A → S → ℚ
  jacobian (a) : μ.q (j a) = jac D (fun i => μ.q (y a i))
  j_ne (a) : μ.q (j a) ≠ 0
  moderate (a i) : μ.Moderate (y a i)
  base : A
  generates (a i) : μ.q (y a i) ∈
    IntermediateField.adjoin ℚ (Set.range fun k => μ.q (y base k))

namespace Menu

variable {μ : Scale S} (M : Menu μ I A)

def ground : IntermediateField ℚ μ.K :=
  IntermediateField.adjoin ℚ (Set.range fun k => μ.q (M.y M.base k))

lemma y_mem (a i) : μ.q (M.y a i) ∈ M.ground := M.generates a i

lemma jac_ne (a) : jac M.D (fun i => μ.q (M.y a i)) ≠ 0 := M.jacobian a ▸ M.j_ne a

lemma y_ne (a i) : μ.q (M.y a i) ≠ 0 := ne_zero_of_jac (M.jac_ne a) i

def values (s : S) (a : A) (i : I) : ℚ := M.y a i s

def Integral : Prop := ∀ᶠ s in μ.l, ∀ a i, IsIntegral ℤ (M.y a i s)

def gain (cost : Place ℚ → (I → ℚ) → ℝ)
    (s : S) (c : Place ℚ → A) (v : Place ℚ) : ℝ :=
  logv v (M.j (c v) s) - cost v (M.values s (c v))

def Bound (cost : Place ℚ → (I → ℚ) → ℝ) : Prop :=
  ∀ (c : S → Place ℚ → A) {ε : ℝ}, 0 < ε →
    ∀ᶠ s in μ.l, mean (M.gain cost s (c s)) ≤ ε * μ.H s

variable [Fintype A]

lemma eventually_ne : ∀ᶠ s in μ.l, ∀ a i, M.y a i s ≠ 0 :=
  eventually_all.mpr (fun a =>
    eventually_all.mpr (fun i => Scale.q_ne_zero.mp (M.y_ne a i)))

lemma light_gain_full (s c) : Light (M.gain full s c) :=
  light_choice c fun a => (hasMean_logv (M.j a s)).light.sub (light_full (M.values s a))

lemma light_gain_charge {s : S} (hy : ∀ a i, M.y a i s ≠ 0) (c) :
    Light (M.gain charge s c) :=
  light_choice c fun a => (hasMean_logv (M.j a s)).light.sub
    (light_charge (y := M.values s a) (hy a))

def total (s : S) : ℝ := ∑ a, ∑ i, 2 * height (M.y a i s)

lemma total_big : M.total =O[μ.l] μ.H :=
  .fun_sum (fun a _ => .fun_sum (fun i _ => (M.moderate a i).const_mul_left 2))

lemma height_le_total (s a i) : height (M.y a i s) ≤ M.total s := by
  let f b k := 2 * height (M.y b k s)
  have hf b k : 0 ≤ f b k := mul_nonneg (by norm_num) (height_nonneg _)
  calc
    _ ≤ f a i := le_mul_of_one_le_left (height_nonneg _) (by norm_num)
    _ ≤ ∑ k, f a k := Finset.single_le_sum (fun k _ => hf a k) (Finset.mem_univ i)
    _ ≤ _ := Finset.single_le_sum (f := fun b => ∑ k, f b k)
      (fun b _ => Finset.sum_nonneg (fun k _ => hf b k)) (Finset.mem_univ a)

end Menu

end OAI.NumberTheory.Vojta.Geometry.Boundary
end
end
end
end

-- Section Jac102
section
-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.NumberTheory.ABC.DiscriminantBound
section
noncomputable section

namespace OAI.NumberTheory.ABC

open NumberField OAI.NumberTheory.Transcendence.Arith Module Real

variable {K : Type*} [Field K] [NumberField K]

private def gram (x y : Fin (finrank ℚ K) → K) : Matrix (Fin (finrank ℚ K)) (Fin (finrank ℚ K)) ℚ :=
  Matrix.of fun i j => Algebra.trace ℚ K (x i * y j)

private lemma gram_self_det (x : Fin (finrank ℚ K) → K) :
    (gram x x).det = Algebra.discr ℚ x := rfl

private lemma trace_le {x : K} {A : ℝ} (h : ∀ v : InfinitePlace K, v x ≤ exp A) :
    ‖Algebra.trace ℚ K x‖ ≤ exp (log (finrank ℚ K) + A) := by
  rw [← norm_algebraMap' ℂ, trace_eq_sum_embeddings, exp_add,
    exp_log (by exact_mod_cast Module.finrank_pos)]
  refine (norm_sum_le ..).trans ?_
  exact (Finset.sum_le_sum (fun σ _ => h (InfinitePlace.mk σ.toRingHom))).trans_eq (by
    simp [AlgHom.card])

private lemma gram_det_bound {x y : Fin (finrank ℚ K) → K}
    (hx : ∀ i, IsIntegral ℤ (x i)) (hy : ∀ i, IsIntegral ℤ (y i))
    {A : ℝ} (ha : ∀ i (v : InfinitePlace K), v (x i) ≤ exp A)
    {B : Fin (finrank ℚ K) → ℝ} (hb : ∀ i (v : InfinitePlace K), v (y i) ≤ exp (B i)) :
    ∃ d : ℤ, (d : ℚ) = (gram x y).det ∧
      |(d : ℝ)| ≤ exp ((finrank ℚ K) * (2 * log (finrank ℚ K) + A) + ∑ i, B i) := by
  have hi : IsIntegral ℤ (gram x y).det :=
    IsIntegral.det (fun i j => Algebra.isIntegral_trace ((hx i).mul (hy j)))
  obtain ⟨d, hd⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  change (d : ℚ) = _ at hd
  refine ⟨d, hd, ?_⟩
  obtain ⟨w⟩ : Nonempty (InfinitePlace ℚ) := inferInstance
  have aw (r : ℚ) : Gauge.abv (Place.inf w) r = ‖r‖ := by
    rw [Gauge.abv_place]
    change w r = _
    simpa only [Rat.cast_id] using w.map_ratCast r
  have g := Gauge.abv_det_le (Gauge.isSeminorm_abv (Place.inf w)) (gram x y)
    (fun _ => log (finrank ℚ K) + A) B (by
      intro i j
      rw [aw, add_assoc]
      refine trace_le (fun v => ?_)
      rw [map_mul, exp_add]
      exact mul_le_mul (ha i v) (hb j v) (v.val.nonneg _) (exp_pos _).le)
  rw [aw, ← hd, Gauge.arch_eq (by rfl), Fintype.card_fin, Finset.sum_const] at g
  convert g using 1
  · simp [Int.norm_eq_abs]
  · simp
    ring_nf

private lemma abs_field_discr_le (b : Basis (Fin (finrank ℚ K)) ℚ K)
    (h : ∀ i, IsIntegral ℤ (b i)) :
    |(discr K : ℚ)| ≤ |Algebra.discr ℚ b| := by
  classical
  let e := b.indexEquiv (integralBasis K)
  let c := b.reindex e
  let P := (integralBasis K).toMatrix c
  have key : Algebra.discr ℚ b = P.det ^ 2 * discr K := by
    calc
      _ = Algebra.discr ℚ c := by rw [show c = b.reindex e from rfl, Basis.coe_reindex,
        Algebra.discr_reindex]
      _ = _ := by
        rw [coe_discr, ← Algebra.discr_of_matrix_vecMul]
        unfold P
        rw [Basis.toMatrix_map_vecMul]
  have hi : IsIntegral ℤ P.det := by
    apply IsIntegral.det
    intro i j
    let x : 𝓞 K := ⟨c j, by unfold c; rw [Basis.reindex_apply]; exact h _⟩
    unfold P
    rw [Basis.toMatrix_apply]
    change IsIntegral ℤ ((integralBasis K).repr (algebraMap (𝓞 K) K x) i)
    rw [integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨d, hd⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  change (d : ℚ) = _ at hd
  rw [← hd] at key
  have nd : d ≠ 0 := fun h => Algebra.discr_not_zero_of_basis ℚ b (by simp [key, h])
  rw [key, abs_mul, abs_pow]
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀
    (by exact_mod_cast Int.one_le_abs nd))

variable (b : Basis (Fin (finrank ℚ K)) ℚ K) (h : ∀ i, IsIntegral ℤ (b i)) {A : ℝ}
  (ha : ∀ i (v : InfinitePlace K), v (b i) ≤ exp A)
include h ha

private lemma determinant :
    ∃ D : ℤ, (D : ℚ) = Algebra.discr ℚ b ∧
      |(D : ℝ)| ≤ exp ((finrank ℚ K) * (2 * log (finrank ℚ K) + 2 * A)) := by
  obtain ⟨D, hD, g⟩ := gram_det_bound h h ha (B := fun _ => A) ha
  refine ⟨D, hD.trans (gram_self_det b), ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at g
  convert g using 2
  ring

lemma logRootDiscriminant_le_of_basis : logRootDiscriminant K ≤ 2 * log (finrank ℚ K) + 2 * A := by
  obtain ⟨D, hD, g⟩ := determinant b h ha
  rw [logRootDiscriminant, div_le_iff₀' (by exact_mod_cast Module.finrank_pos),
    log_le_iff_le_exp (abs_pos.mpr (by exact_mod_cast discr_ne_zero K))]
  have hd := abs_field_discr_le b h
  rw [← hD] at hd
  exact le_trans (by exact_mod_cast hd) g

end OAI.NumberTheory.ABC
end
end
end
