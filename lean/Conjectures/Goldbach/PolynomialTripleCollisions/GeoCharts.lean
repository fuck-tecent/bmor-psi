import Conjectures.Goldbach.PolynomialTripleCollisions.AbcObstruction
import Conjectures.Goldbach.PolynomialTripleCollisions.FoundationFields
import Conjectures.Goldbach.PolynomialTripleCollisions.FoundationGauge
import Conjectures.Goldbach.PolynomialTripleCollisions.FoundationHeight
import Conjectures.Goldbach.PolynomialTripleCollisions.FoundationPlaces
import Conjectures.Goldbach.PolynomialTripleCollisions.GeoArithmetic
import Conjectures.Goldbach.PolynomialTripleCollisions.GeoBase
import Mathlib.Algebra.AlgebraicCard

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI math 0a7d702ba75db81ba09de7600adeefcd637588c1.
The original files are identified below. Modified for version 4.36.0 by
combining sections, updating proof steps, and using explicit expressions
and standard instances. See the distributed license for details.
-/

-- Source lean/OAI/NumberTheory/Vojta/Geometry/Boundary/ChartBounds.lean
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

-- Source lean/OAI/NumberTheory/Vojta/Geometry/Boundary/AuxiliaryCoordinates.lean
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Boundary
open OAI.NumberTheory.Transcendence.Arith Filter Asymptotics

variable {S : Type} {μ : Scale S}

variable (μ) in
def noise (a : ℝ) (s : S) : ℕ := ⌊Real.exp a * μ.H s⌋₊ + 1

lemma noise_little (μ : Scale S) (a : ℝ) :
    (fun s => height (noise μ a s : ℚ)) =o[μ.l] μ.H := by
  have hlog : (fun s => Real.log (μ.H s)) =o[μ.l] μ.H :=
    Real.isLittleO_log_id_atTop.comp_tendsto μ.tends
  refine IsBigO.trans_isLittleO (isBigO_iff.mpr ⟨2, ?_⟩) hlog
  filter_upwards [μ.tends.eventually (eventually_ge_atTop (Real.exp a + 1))] with s hs
  have h1 : 1 ≤ μ.H s := (le_add_of_nonneg_left (Real.exp_pos a).le).trans hs
  have h0 : 0 < μ.H s := zero_lt_one.trans_le h1
  have hn : (noise μ a s : ℝ) ≤ μ.H s ^ 2 := by
    rw [noise, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ Real.exp a * μ.H s + μ.H s := add_le_add (Nat.floor_le (by positivity)) h1
      _ ≤ _ := by
        rw [← add_one_mul, sq]
        gcongr
  rw [Real.norm_of_nonneg (height_nonneg _), Real.norm_of_nonneg (Real.log_nonneg h1),
    ← Int.cast_natCast, height_intCast, Int.norm_eq_abs, Int.cast_natCast,
    abs_of_nonneg (Nat.cast_nonneg _), ← Real.log_rpow h0, Real.rpow_two]
  exact Real.log_le_log (by positivity) (max_le (one_le_pow₀ h1) hn)

lemma noise_uncountable (μ : Scale S) :
    ¬ (Set.range fun a => μ.q (fun s => noise μ a s)).Countable := by
  suffices h : Function.Injective (fun a => μ.q (fun s => noise μ a s)) by
    intro hc
    exact Set.not_countable_univ (by simpa using hc.preimage h)
  apply Function.Injective.of_lt_imp_ne
  intro a b hab he
  have he' := Scale.q_eq.mp he
  have hpos : 0 < Real.exp b - Real.exp a := sub_pos.mpr (Real.exp_lt_exp.mpr hab)
  obtain ⟨s, heq, h0, h⟩ := (he'.and (μ.nonneg.and
    ((μ.tends.const_mul_atTop hpos).eventually (eventually_ge_atTop 1)))).exists
  have heq' : ⌊Real.exp a * μ.H s⌋₊ = ⌊Real.exp b * μ.H s⌋₊ :=
    Nat.add_right_cancel (Nat.cast_injective heq)
  have hl := Nat.lt_floor_add_one (Real.exp b * μ.H s)
  rw [← heq'] at hl
  rw [sub_mul] at h
  exact lt_irrefl _ (lt_of_lt_of_le hl
    ((add_le_add (Nat.floor_le (by positivity)) h).trans (add_sub_cancel _ _).le))

section

open Cardinal IntermediateField

variable {E : Type} [Field E]

theorem countable_field_adjoin (F : Type) [Field F] [Countable F] [Algebra F E]
    {s : Set E} (hs : s.Countable) :
    Countable (adjoin F s) :=
  mk_le_aleph0_iff.mp ((cardinalMk_adjoin_le F s).trans
    (sup_le (sup_le mk_le_aleph0 hs.le_aleph0) le_rfl))

theorem exists_indep_in (F : Type) [Field F] [Countable F] [Algebra F E]
    (I : Type) [Countable I] {s : Set E} (hs : ¬ s.Countable) :
    ∃ a : I → E, (∀ i, a i ∈ s) ∧ AlgebraicIndependent F a := by
  obtain ⟨t, sub, ind, span⟩ := exists_basis_subset F s
  have ht : ¬ t.Countable := by
    intro ht
    have := countable_field_adjoin F ht
    exact hs ((Algebraic.countable (adjoin F t) E).mono fun z hz => mem_acl.mp (span hz))
  have lt : ℵ₀ < #t := by
    rwa [← not_le, mk_le_aleph0_iff, Set.countable_coe_iff]
  obtain ⟨e⟩ : Nonempty (I ↪ t) := show #I ≤ #t from mk_le_aleph0.trans lt.le
  exact ⟨_, fun i => sub (e i).prop, ind.comp e e.injective⟩

end

variable {I A J : Type} [Fintype I] [DecidableEq I]

section

variable {K : Type} [Field K] [Algebra ℚ K]

lemma ld_mul (D : Derivation ℚ K K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ld D (x * y) = ld D x + ld D y := by
  unfold ld
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

lemma ld_zpow (D : Derivation ℚ K K) {x : K} (hx : x ≠ 0) (n : ℤ) :
    ld D (x ^ n) = ld D x * n := by
  unfold ld
  rw [D.leibniz_zpow, zsmul_eq_mul, smul_eq_mul, zpow_sub₀ hx, zpow_one]
  field_simp

lemma jac_expand [Fintype J] [DecidableEq J]
    (D : I → Derivation ℚ K K) {E : J → Derivation ℚ K K}
    {y : I → K} {z : J → K} (hy : ∀ i, y i ≠ 0) (hz : ∀ j, z j ≠ 0)
    (hzero : ∀ j i, ld (E j) (y i) = 0)
    (hid : ∀ j k, ld (E j) (z k) = if j = k then 1 else 0)
    (key : I → J) (n : I → ℤ) :
    jac (Sum.elim D E)
        (Sum.elim (fun i => y i * z (key i) ^ n i) z) = jac D y := by
  let A := Matrix.of fun i k => ld (D i) (y k)
  let B := Matrix.of fun i j => ld (D i) (z j)
  let C := Matrix.of fun j i => if j = key i then (n i : K) else 0
  let z' (i) := y i * z (key i) ^ n i
  have hld (δ : Derivation ℚ K K) i :
      ld δ (z' i) = ld δ (y i) + ld δ (z (key i)) * n i := by
    rw [ld_mul _ (hy _) (zpow_ne_zero _ (hz _)), ld_zpow _ (hz _)]
  have he :
      (Matrix.of fun a b => ld (Sum.elim D E a) (Sum.elim z' z b)) =
        Matrix.fromBlocks (A + B * C) B C 1 := by
    ext (i|j) (k|k)
    · simp [hld, Matrix.mul_apply, A, B, C, mul_ite]
    · rfl
    · simp [hld, hzero, hid, C, ite_mul]
    · simp [hid, Matrix.one_apply]
  rw [jac, he, Matrix.det_fromBlocks_one₂₂, add_sub_cancel_right]
  rfl

end

namespace Menu

variable {M : Menu μ I A}

section

variable [DecidableEq J]

structure GoodAux (M : Menu μ I A) (t : J → S → ℚ) (E : J → Derivation ℚ μ.K μ.K) :
    Prop where
  ne (j) : μ.q (t j) ≠ 0
  moderate (j) : μ.Moderate (t j)
  zero (j) {x} : x ∈ M.ground → ld (E j) x = 0
  identity (j k) : ld (E j) (μ.q (t k)) = if j = k then 1 else 0

lemma exists_aux [Finite J] (M : Menu μ I A) (r : J → S → ℚ)
    (hr : ∀ j, μ.Moderate (r j)) (hr0 : ∀ j s, r j s ≠ 0) :
    ∃ (u : J → S → ℚ), ∃ E,
      (∀ j, (fun s => height (u j s)) =o[μ.l] μ.H) ∧
      (∀ j s, IsIntegral ℤ (u j s)) ∧ GoodAux M (r * u) E := by
  let U := Set.range (fun i => μ.q (M.y M.base i)) ∪ Set.range (fun j => μ.q (r j))
  let F := IntermediateField.adjoin ℚ U
  have hF : M.ground ≤ F := IntermediateField.adjoin.mono _ _ _ Set.subset_union_left
  have : Countable F := countable_field_adjoin ℚ
    ((Set.countable_range _).union (Set.countable_range _))
  obtain ⟨x, hx, hi⟩ := exists_indep_in F J (noise_uncountable μ)
  choose a ha using hx
  let u (j) (s) : ℚ := noise μ (a j) s

  have hx0 j : x j ≠ 0 := hi.ne_zero j
  choose d hd using fun j =>
    OAI.NumberTheory.Transcendence.Fields.exists_derivation hi (fun k => if j = k then x k else 0)
  let E j := (d j).restrictScalars ℚ
  have hz j {z} (hz : z ∈ F) : ld (E j) z = 0 := by
    have hdz : E j z = 0 := (d j).map_algebraMap ⟨z, hz⟩
    rw [ld, hdz, zero_div]
  have hu j : (fun s => height (u j s)) =o[μ.l] μ.H := noise_little _ _
  have he j : μ.q ((r * u) j) = μ.q (r j) * x j := by
    rw [← ha j]
    exact map_mul μ.q (r j) (u j)
  have hr' j : μ.q (r j) ≠ 0 := Scale.q_ne_zero.mpr (.of_forall (hr0 j))
  refine ⟨u, E, hu, fun _ _ => isIntegral_natCast _,
    ⟨fun j => ?_, fun j => (hr j).mul (hu j).isBigO, fun j _ h => hz j (hF h), fun j k => ?_⟩⟩
  · rw [he]; exact mul_ne_zero (hr' j) (hx0 j)
  · have hm : μ.q (r k) ∈ F :=
      IntermediateField.subset_adjoin _ _ (Or.inr ⟨k, rfl⟩)
    have hed : E j (x k) = _ := hd j k
    rw [he, ld_mul _ (hr' k) (hx0 k), hz j hm, zero_add, ld, hed]
    split
    · exact div_self (hx0 k)
    · exact zero_div _

end

section

structure Expansion (M : Menu μ I A) (J B : Type) where
  key : A × B → I → J
  n : A × B → I → ℤ
  w : A × B → J → S → ℚ
  w_ne (p j) : μ.q (w p j) ≠ 0
  w_mem (p j) : μ.q (w p j) ∈ M.ground
  w_mod (p j) : μ.Moderate (w p j)

variable {B : Type}

def Expansion.z (e : Expansion M J B) (t : J → S → ℚ) (p : A × B) (j : J) : S → ℚ :=
  e.w p j * t j

def Expansion.coords (e : Expansion M J B) (t : J → S → ℚ) (p : A × B) :
    I ⊕ J → S → ℚ :=
  Sum.elim (fun i => M.y p.1 i * e.z t p (e.key p i) ^ e.n p i) (e.z t p)

end

namespace Expansion

variable {B : Type} (e : Expansion M J B)

lemma coords_left (t p i) :
    μ.q (e.coords t p (.inl i)) =
      μ.q (M.y p.1 i) * μ.q (e.z t p (e.key p i)) ^ e.n p i := by
  rw [coords, Sum.elim_inl, map_mul, Scale.q_zpow]

section

variable [DecidableEq J] {t : J → S → ℚ} {E : J → Derivation ℚ μ.K μ.K}

lemma z_ne (ht : GoodAux M t E) (p j) : μ.q (e.z t p j) ≠ 0 := by
  rw [z, map_mul]
  exact mul_ne_zero (e.w_ne _ _) (ht.ne j)

lemma generates (ht : GoodAux M t E) (b : B) (p k) :
    μ.q (e.coords t p k) ∈ IntermediateField.adjoin ℚ
      (Set.range fun k' => μ.q (e.coords t (M.base, b) k')) := by
  let a := (M.base, b)
  let F := IntermediateField.adjoin ℚ (Set.range fun k' => μ.q (e.coords t a k'))
  have mem k' : μ.q (e.coords t a k') ∈ F := IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  have hz j : μ.q (e.z t a j) ∈ F := mem (.inr j)
  have hF : M.ground ≤ F := by
    rw [ground, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have h := F.div_mem (mem (.inl i)) (zpow_mem (hz (e.key a i)) (e.n a i))
    rw [coords_left, mul_div_cancel_right₀ _ (zpow_ne_zero _ (e.z_ne ht a _))] at h
    exact h

  have ht' j : μ.q (t j) ∈ F := by
    have h := F.div_mem (hz j) (hF (e.w_mem a j))
    rw [z, map_mul, mul_div_cancel_left₀ _ (e.w_ne a j)] at h
    exact h
  have hz' j : μ.q (e.z t p j) ∈ F := by
    rw [z, map_mul]
    exact F.mul_mem (hF (e.w_mem p j)) (ht' j)
  cases k with
  | inr j => exact hz' j
  | inl i =>
    rw [coords_left]
    exact F.mul_mem (hF (M.y_mem _ _)) (zpow_mem (hz' _) _)

def expand [Fintype J] [Nonempty B] (ht : GoodAux M t E) : Menu μ (I ⊕ J) (A × B) where
  D := Sum.elim M.D E
  y := e.coords t
  j p := M.j p.1
  base := (M.base, Classical.ofNonempty)
  generates := e.generates ht _
  moderate p k := by
    have hz j : μ.Moderate (e.z t p j) := (e.w_mod p j).mul (ht.moderate j)
    cases k with
    | inr j => exact hz j
    | inl i => exact (M.moderate _ _).mul ((hz _).zpow _)
  j_ne p := M.j_ne p.1

  jacobian p := by
    let z' j := μ.q (e.z t p j)
    have he : (fun k => μ.q (e.coords t p k)) =
        Sum.elim (fun i => μ.q (M.y p.1 i) * z' (e.key p i) ^ e.n p i) z' := by
      funext k
      cases k with
      | inl i => exact e.coords_left t p i
      | inr => rfl
    rw [M.jacobian, he]
    symm
    apply jac_expand _ (M.y_ne _) (e.z_ne ht p)
    · exact fun j i => ht.zero j (M.y_mem _ i)
    · intro j k
      rw [z, map_mul, ld_mul _ (e.w_ne _ _) (ht.ne _),
        ht.zero j (e.w_mem p k), zero_add, ht.identity]

end

def factor (u : J → S → ℚ) (s : S) (p : A × B) : I ⊕ J → ℚ :=
  Sum.elim (fun i => u (e.key p i) s ^ e.n p i) (fun j => u j s)

lemma coords_mul (r u : J → S → ℚ) (p k s) :
    e.coords (r * u) p k s = e.coords r p k s * e.factor u s p k := by
  cases k with
  | inr j => exact (mul_assoc (e.w p j s) _ _).symm
  | inl i =>
    simp only [coords, factor, Sum.elim_inl, z, Pi.mul_apply, Pi.pow_apply]
    rw [← mul_assoc (e.w _ _ _), mul_zpow, mul_assoc]

variable {u : J → S → ℚ}

lemma factor_integral (hu : ∀ j s, IsIntegral ℤ (u j s)) (hn : ∀ p i, 0 ≤ e.n p i) (s p k) :
    IsIntegral ℤ (e.factor u s p k) := by
  cases k with
  | inr j => exact hu j s
  | inl i =>
    rw [factor, Sum.elim_inl, ← Int.toNat_of_nonneg (hn p i), zpow_natCast]
    exact (hu _ s).pow _

lemma factor_little (hu : ∀ j, (fun s => height (u j s)) =o[μ.l] μ.H) (p k) :
    (fun s => height (e.factor u s p k)) =o[μ.l] μ.H := by
  cases k with
  | inr j => exact hu j
  | inl i =>
    have hz (x : ℚ) (n : ℤ) : height (x ^ n) = n.natAbs * height x := by
      cases n with
      | ofNat n => exact height_pow x n
      | negSucc n => exact (height_inv _).trans (height_pow x n.succ)
    simp only [factor, Sum.elim_inl, hz]
    exact (hu _).const_mul_left _

variable [Fintype J]

lemma full_subadd (r u : J → S → ℚ) (s p v) :
    full v (fun k => e.coords (r * u) p k s) ≤
      full v (fun k => e.coords r p k s) + full v (e.factor u s p) := by
  have h (x y : ℚ) : |logv v (x * y)| ≤ |logv v x| + |logv v y| := by
    by_cases h : x * y = 0
    · simp only [h, logv, map_zero, Real.log_zero, abs_zero]; positivity
    have h := mul_ne_zero_iff.mp h
    rw [logv_mul v h.1 h.2]
    exact abs_add_le _ _
  cases v with
  | inf => simp [full]
  | fin =>
    simp only [full, coords_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun _ _ => h _ _)

open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height

private lemma choose_place {B : Type} [Nonempty B] {P : S → Place ℚ → B → Prop}
    (h : ∀ᶠ s in μ.l, ∀ v, ∃ b, P s v b) :
    ∃ b : S → Place ℚ → B, ∀ᶠ s in μ.l, ∀ v, P s v (b s v) :=
  ⟨fun s v => Classical.epsilon (P s v),
    h.mono (fun _ hs v => Classical.epsilon_spec (hs v))⟩

theorem transfer [Fintype A] [Fintype B] [Nonempty B] [DecidableEq J]
    (integral : Prop)
    (hstep : ∀ M' : Menu μ (I ⊕ J) (A × B), (integral → M'.Integral) → M'.Bound full)
    (r : J → S → ℚ) (hr : ∀ j, μ.Moderate (r j)) (hr0 : ∀ j s, r j s ≠ 0)
    (hi : integral → (∀ p i, 0 ≤ e.n p i) ∧ ∀ p k s, IsIntegral ℤ (e.coords r p k s))
    (c : S → Place ℚ → A) {cost : Place ℚ → (I → ℚ) → ℝ}
    (hc : ∀ᶠ s in μ.l, Light (M.gain cost s (c s))) (δ : ℝ) (hδ : 0 ≤ δ)
    (hloc : ∀ᶠ s in μ.l, ∀ v, ∃ b, full v (fun k => e.coords r (c s v, b) k s) ≤
      cost v (M.values s (c s v)) + δ * full v (M.values s (c s v)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in μ.l, mean (M.gain cost s (c s)) ≤ ε * μ.H s + δ * M.total s := by
  obtain ⟨b, hb⟩ := choose_place hloc
  let c' s v := (c s v, b s v)
  obtain ⟨u, E, hu, hui, ht⟩ := M.exists_aux r hr hr0
  let M' := e.expand ht
  have hbound : M'.Bound full := by
    apply hstep
    intro h
    refine .of_forall fun s p k => ?_
    change IsIntegral ℤ (e.coords (r * u) p k s)
    rw [e.coords_mul]
    exact ((hi h).2 p k s).mul (e.factor_integral hui (hi h).1 s p k)
  have hlittle :
      (fun s => ∑ p, ∑ k, 2 * height (e.factor u s p k)) =o[μ.l] μ.H :=
    .fun_sum fun p _ => .fun_sum fun k _ => (e.factor_little hu p k).const_mul_left _
  filter_upwards [hc, hb, hbound c' (half_pos hε), Scale.little_bound hlittle (half_pos hε)]
    with s hL hb' hM' hsmall

  have hnoise := (mean_full_le (e.factor u s) (c' s)).trans hsmall
  have hfull := mean_full_le (M.values s) (c s)
  have hm := ((M'.light_gain_full s (c' s)).hasMean.add
    (light_choice (c' s) (fun p => light_full (e.factor u s p))).hasMean).add
    ((light_choice (c s) (fun a => light_full (M.values s a))).hasMean.const_mul δ)
  conv_rhs => lhs; rw [← add_halves ε, add_mul]
  refine (hL.hasMean.le hm (fun v => ?_)).trans
    (add_le_add (add_le_add hM' hnoise) (mul_le_mul_of_nonneg_left hfull hδ))
  have h : full v (M'.values s (c' s v)) ≤ cost v (M.values s (c s v)) +
      δ * full v (M.values s (c s v)) + full v (e.factor u s (c' s v)) :=
    (e.full_subadd r u s _ v).trans (add_le_add_left (hb' v) _)
  unfold gain
  rw [show M'.j (c' s v) = M.j (c s v) from rfl]
  linarith only [h]

end Expansion
end Menu
end OAI.NumberTheory.Vojta.Geometry.Boundary
end
end

-- Source lean/OAI/NumberTheory/Vojta/Geometry/Boundary/IntegralBound.lean
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Boundary

open OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open MvPolynomial

variable {I : Type} [Fintype I] [DecidableEq I]

section

variable {K : Type} [Field K] [CharZero K]

def diffMatrix (D : I → Derivation ℚ K K) (y : I → K) : Matrix I I K :=
  Matrix.of fun i j => D i (y j)

variable {D : I → Derivation ℚ K K} {x y : I → K}

lemma det_diffMatrix (h : jac D y ≠ 0) :
    (diffMatrix D y).det = (∏ i, y i) * jac D y := by
  rw [jac, ← Matrix.det_mul_row]
  congr 1
  ext i j
  exact (mul_div_cancel₀ _ (ne_zero_of_jac h j)).symm

lemma det_diffMatrix_ne (h : jac D y ≠ 0) : (diffMatrix D y).det ≠ 0 := by
  rw [det_diffMatrix h]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ne_zero_of_jac h i) h

lemma independent (h : jac D y ≠ 0) : AlgebraicIndependent ℤ y := by
  suffices hy : AlgebraicIndependent ℚ y from hy.restrictScalars (Int.cast_injective)
  rw [OAI.NumberTheory.Transcendence.Fields.ai_iff_li_differential]
  let L := LinearMap.pi fun i => (D i).liftKaehlerDifferential
  apply LinearIndependent.of_comp L
  have he : L ∘ ((KaehlerDifferential.D ℚ K) ∘ y) = (diffMatrix D y).col :=
    funext fun _ => funext fun i => (D i).liftKaehlerDifferential_comp_D _
  rw [he]
  exact Matrix.linearIndependent_cols_of_det_ne_zero (det_diffMatrix_ne h)

omit [DecidableEq I] in

lemma chain_rule (δ : Derivation ℚ K K) (x : I → K) (p : MvPolynomial I ℤ) :
    δ (aeval x p) = ∑ j, aeval x (pderiv j p) * δ (x j) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, map_add, hp, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [Pi.single_apply, apply_ite]

variable {Z : MvPolynomial I ℤ} {N : I → MvPolynomial I ℤ}

omit [DecidableEq I] in
lemma chain_step (δ : Derivation ℚ K K) (z : K) (P : MvPolynomial I ℤ)
    (he : aeval x P = aeval x Z * z) :
    (∑ k, aeval x (Z * pderiv k P - P * pderiv k Z) * δ (x k)) =
      (aeval x Z)^2 * δ z := by
  simp only [map_sub, map_mul, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← chain_rule]
  rw [he, δ.leibniz, smul_eq_mul, smul_eq_mul]
  ring

lemma eval_clearedJac (hx : jac D x ≠ 0) (hy : jac D y ≠ 0)
    (h : ∀ i, aeval x (N i) = aeval x Z * y i) :
    aeval x (Jacobian.clearedJacobian Z N) =
      ((aeval x Z ^ 2) ^ Fintype.card I / (diffMatrix D x).det) * jac D y * ∏ i, y i := by
  let J := (aeval x).mapMatrix (Matrix.of fun i j =>
    Z * pderiv j (N i) - N i * pderiv j Z)
  have he : J * (diffMatrix D x).transpose =
      (aeval x Z ^ 2) • (diffMatrix D y).transpose := by
    ext i j
    rw [Matrix.mul_apply]
    exact chain_step (D j) _ _ (h i)
  have he' := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_transpose,
    det_diffMatrix hy] at he'
  rw [Jacobian.clearedJacobian, AlgHom.map_det, div_mul_eq_mul_div, div_mul_eq_mul_div,
    eq_div_iff (det_diffMatrix_ne hx)]
  exact he'.trans (by ring)

end

namespace Menu

variable {A S : Type} {μ : Scale S} (M : Menu μ I A)

def x : I → μ.K := fun i => μ.q (M.y M.base i)

def specialize (P : MvPolynomial I ℤ) (s : S) : ℚ := aeval (M.values s M.base) P

lemma q_specialize (P : MvPolynomial I ℤ) :
    μ.q (M.specialize P) = aeval M.x P := by
  have he : M.specialize P = aeval (M.y M.base) P := funext fun s =>
    (comp_aeval_apply _ ((Pi.evalRingHom (fun _ => ℚ) s).toIntAlgHom) P).symm
  rw [he]
  exact comp_aeval_apply _ μ.q.toIntAlgHom P

lemma specializes_ne {P : MvPolynomial I ℤ} (h : P ≠ 0) :
    ∀ᶠ s in μ.l, M.specialize P s ≠ 0 := by
  have hi : AlgebraicIndependent ℤ M.x := independent (M.jac_ne M.base)
  rw [← Scale.q_ne_zero, M.q_specialize, ← map_zero (aeval (R := ℤ) M.x)]
  exact fun he => h (hi he)

lemma cast_eval {t : I → ℤ} {s : S} (h : ∀ i, (t i : ℚ) = M.y M.base i s)
    (P : MvPolynomial I ℤ) : (eval t P : ℚ) = M.specialize P s := by
  have he : (fun i => (t i : ℚ)) = M.values s M.base := funext h
  rw [← aeval_eq_eval, specialize, ← he]
  exact comp_aeval_apply _ (algebraMap ℤ ℚ).toIntAlgHom P

open OAI.NumberTheory.Transcendence.Exponential.Displacement (clear_of_rat_adjoin)

lemma presentation [Fintype A] :
    ∃ (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ) (r : S → ℚ),
      Z ≠ 0 ∧ (∀ a i, N a i ≠ 0) ∧ (∀ a, Jacobian.clearedJacobian Z (N a) ≠ 0) ∧
      ∀ᶠ s in μ.l,
        (∀ a i, M.specialize (N a i) s = M.specialize Z s * M.y a i s) ∧
        (∀ a, M.specialize (Jacobian.clearedJacobian Z (N a)) s =
          r s * M.j a s * ∏ i, M.y a i s) := by
  obtain ⟨Z, hZ, N', he⟩ := clear_of_rat_adjoin
    (x := M.x) (z := fun p : A × I => μ.q (M.y p.1 p.2))
    (fun p => M.generates p.1 p.2)
  let N a i := N' (a, i)
  have hN (a i) :
      aeval M.x (N a i) = aeval M.x Z * μ.q (M.y a i) := (he (a, i)).symm
  have hx : jac M.D M.x ≠ 0 := M.jac_ne M.base
  obtain ⟨r, hr⟩ := μ.q_surjective
    ((aeval M.x Z ^ 2) ^ Fintype.card I / (diffMatrix M.D M.x).det)
  have hr0 : μ.q r ≠ 0 := by
    rw [hr]
    exact div_ne_zero (pow_ne_zero _ (pow_ne_zero _ hZ)) (det_diffMatrix_ne hx)
  have hdet (a) :
      aeval M.x (Jacobian.clearedJacobian Z (N a)) = μ.q r * μ.q (M.j a) * ∏ i, μ.q (M.y a i) := by
    rw [hr, M.jacobian]
    exact eval_clearedJac hx (M.jac_ne a) (hN a)
  have nz {P : MvPolynomial I ℤ} (h : aeval M.x P ≠ 0) : P ≠ 0 := by
    rintro rfl
    exact h (map_zero _)
  refine ⟨Z, N, r, nz hZ, fun a i => nz ?_, fun a => nz ?_, eventually_and.mpr ⟨?_, ?_⟩⟩
  · rw [hN]
    exact mul_ne_zero hZ (M.y_ne a i)
  · rw [hdet]
    exact mul_ne_zero (mul_ne_zero hr0 (M.j_ne a))
      (Finset.prod_ne_zero_iff.mpr fun i _ => M.y_ne a i)
  · refine eventually_all.mpr fun a => eventually_all.mpr fun i =>
      (Scale.q_eq (y := M.specialize Z * M.y a i)).mp ?_
    rw [map_mul, M.q_specialize, M.q_specialize, hN]
  · refine eventually_all.mpr fun a => ?_
    have h : μ.q (M.specialize (Jacobian.clearedJacobian Z (N a))) = μ.q (r * M.j a * ∏ i, M.y a i) := by
      rw [map_mul, map_mul, map_prod, M.q_specialize, hdet]
    simpa only [Pi.mul_apply, Finset.prod_apply] using Scale.q_eq.mp h

omit [DecidableEq I] in
lemma local_identity (v : Place ℚ) {z j r : ℚ} {y : I → ℚ} {t : I → ℤ}
    (ht : ∀ i, (t i : ℚ) = y i)
    (hz : z ≠ 0) (he : z = r * j * ∏ i, y i) :
    Real.log (v.abv z) - arch v (∑ i, Real.log |(t i : ℝ)|) =
    logv v r + (logv v j - full v y) := by
  rw [he, mul_ne_zero_iff] at hz
  obtain ⟨hr, hj⟩ := mul_ne_zero_iff.mp hz.1
  have hy i : y i ≠ 0 := Finset.prod_ne_zero_iff.mp hz.2 i (Finset.mem_univ i)
  rw [← logv, he, logv_mul _ hz.1 hz.2, logv_mul _ hr hj, logv_prod _ _ hy]
  cases v with
  | inf v =>
    simp_rw [← ht, logv_intCast]
    rw [full, arch_eq rfl, add_sub_cancel_right, sub_zero]
  | fin v =>
    have hn i : logv (.fin v) (y i) ≤ 0 := (isIntegral_iff _).mp
      (IsIntegrallyClosed.isIntegral_iff.mpr ⟨_, ht i⟩) v
    rw [arch_eq_zero (Place.not_isInf_fin v), sub_zero, full]
    simp only [abs_of_nonpos (hn _), Finset.sum_neg_distrib, sub_neg_eq_add, add_assoc]

theorem bound_integral [Nonempty I] [Fintype A] [Nontrivial A]
    (hInt : Jacobian.IntegerJacobianBound) (hM : M.Integral) : M.Bound full := by
  classical
  intro c ε hε
  obtain ⟨B, hB, hB'⟩ := Scale.big_bound M.total_big
  obtain ⟨Z, N, r, hZ, hN, hd, he⟩ := M.presentation
  obtain ⟨P, H₀, hP, h⟩ := hInt I A Z N hZ hN hd _ (div_pos hε hB)
  have hH₀ : ∀ᶠ s in μ.l, H₀ ≤ B * μ.H s :=
    (μ.tends.const_mul_atTop hB).eventually (eventually_ge_atTop H₀)
  filter_upwards [hM, M.eventually_ne, he, hB', hH₀, M.specializes_ne hP,
    M.specializes_ne hZ, eventually_all.mpr (fun a => M.specializes_ne (hd a))]
    with s hi hy he' htotal hH hP' hZ' hd'
  choose t ht using fun a i => exists_int (hi a i)
  let x := t M.base
  have ht0 a i : t a i ≠ 0 :=
    Int.cast_ne_zero.mp (by rw [ht]; exact hy a i)
  have htH a i : |(t a i : ℝ)| ≤ Real.exp (B * μ.H s) := by
    apply (abs_le_exp_height _).trans
    rw [ht]
    exact Real.exp_le_exp.mpr ((M.height_le_total ..).trans htotal)
  have hcast (Q) : (eval x Q : ℚ) = M.specialize Q s := M.cast_eval (ht M.base) Q
  have nz {Q} (hQ : M.specialize Q s ≠ 0) : eval x Q ≠ 0 := by
    rwa [← hcast, Int.cast_ne_zero] at hQ
  have heval a i : eval x (N a i) = eval x Z * t a i := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul, hcast, hcast, ht, he'.1]
  have loc (v : Place ℚ) :
      Real.log (v.abv (eval x (Jacobian.clearedJacobian Z (N (c s v))))) -
        arch v (∑ i, Real.log |(t (c s v) i : ℝ)|) =
      logv v (r s) + M.gain full s (c s) v := by
    rw [hcast]
    exact local_identity v (ht _) (hd' _) (he'.2 _)
  have est := h x t (nz hP') (ht0 _) ht0 (nz hZ') (fun a => nz (hd' a)) heval
    _ hH (htH _) htH (c s)
  rw [funext loc, ((hasMean_logv _).add (M.light_gain_full _ _).hasMean).eq,
    zero_add, ← mul_assoc, div_mul_cancel₀ _ hB.ne'] at est
  exact est

end Menu

end OAI.NumberTheory.Vojta.Geometry.Boundary
end
end

-- Source lean/OAI/NumberTheory/Vojta/Geometry/Boundary/TruncatedCosts.lean
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Boundary.Menu

open OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height

variable {S I A : Type} [Fintype I] [DecidableEq I] {μ : Scale S} (M : Menu μ I A)

namespace Denominator

variable [DecidableEq A]

def expand : M.Expansion (A × I) (A × I → Bool) where
  key p i := (p.1, i)
  n _ _ := 1
  w p j := if j.1 ≠ p.1 ∧ p.2 j then M.y j.1 j.2 else 1
  w_ne p j := by
    split
    · exact M.y_ne _ _
    · rw [map_one]; exact one_ne_zero
  w_mem p j := by
    split
    · exact M.y_mem _ _
    · rw [map_one]; exact M.ground.one_mem
  w_mod p j := by
    split
    · exact M.moderate _ _
    · exact Scale.moderate_one

variable (r : A × I → S → ℚ)

lemma right (p j s) :
    (expand M).coords r p (.inr j) s =
      if j.1 ≠ p.1 ∧ p.2 j then M.y j.1 j.2 s * r j s else r j s := by
  change ((if j.1 ≠ p.1 ∧ p.2 j then M.y j.1 j.2 else 1) * r j) s = _
  split
  · rfl
  · rw [one_mul]

lemma own (p i s) : (expand M).coords r p (.inr (p.1, i)) s = r (p.1, i) s := by
  simp [right]

lemma left (p i s) :
    (expand M).coords r p (.inl i) s = M.y p.1 i s * r (p.1, i) s := by
  change (M.y p.1 i * (expand M).coords r p (.inr (p.1, i)) ^ (1 : ℤ)) s = _
  rw [zpow_one, Pi.mul_apply, own]

lemma pair (v : Place ℚ) {x d : ℚ} (hx : x ≠ 0) (hd : d ≠ 0)
    (he : logv v d = -max (logv v x) 0) :
    |logv v (x * d)| + |logv v d| = |logv v x| := by
  rw [logv_mul v hx hd, he]
  rcases le_total (logv v x) 0 with h | h
  · rw [max_eq_right h, neg_zero, add_zero, abs_zero, add_zero]
  · rw [max_eq_left h, add_neg_cancel, abs_zero, zero_add, abs_neg]

lemma choice [Fintype A] {s : S} (hy : ∀ a i, M.y a i s ≠ 0) (hr : ∀ j, r j s ≠ 0)
    (he : ∀ j (v : FinPlace ℚ), logv (.fin v) (r j s) =
      -max (logv (.fin v) (M.y j.1 j.2 s)) 0)
    (v : Place ℚ) (a : A) :
    ∃ b, full v (fun k => (expand M).coords r (a, b) k s) = full v (M.values s a) := by
  cases v with
  | inf => exact ⟨default, rfl⟩
  | fin w =>
    let v := Place.fin w
    let b (j : A × I) := decide (0 ≤ logv v (M.y j.1 j.2 s))
    have hz (j : A × I) (hj : j.1 ≠ a) :
        logv v ((expand M).coords r (a, b) (.inr j) s) = 0 := by
      rw [right]
      dsimp only
      by_cases h : 0 ≤ logv v (M.y j.1 j.2 s)
      · rw [ite_eq_left ⟨hj, decide_eq_true h⟩, logv_mul v (hy _ _) (hr _), he, max_eq_left h, add_neg_cancel]
      · rw [ite_eq_right (fun he' => h (of_decide_eq_true he'.2)), he,
          max_eq_right (not_le.mp h).le, neg_zero]

    use b
    rw [full, full, Fintype.sum_sum_type, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [left, own]
      exact pair v (hy _ _) (hr _) (he (a, i) w)
    · intro a' _ ha'
      exact Finset.sum_eq_zero fun i _ => abs_eq_zero.mpr (hz (a', i) ha')

end Denominator

open Denominator in
theorem bound_full [Nonempty I] [Fintype A] [Nontrivial A]
    (hInt : Jacobian.IntegerJacobianBound) : M.Bound full := by
  classical
  intro c ε hε
  choose r hr0 hi hh hnum he using fun (j : A × I) s => exists_den (M.y j.1 j.2 s)
  have hr j : μ.Moderate (r j) :=
    Scale.moderate_of_le (M.moderate j.1 j.2) (hh j)
  have hint p k s : IsIntegral ℤ ((expand M).coords r p k s) := by
    cases k with
    | inl i =>
      rw [left]
      exact hnum (p.1, i) s
    | inr j =>
      rw [right]
      split
      · exact hnum j s
      · exact hi j s
  simpa only [zero_mul, add_zero] using
    (expand M).transfer True (fun M' hi' => M'.bound_integral hInt (hi' trivial)) r hr hr0
      (fun _ => ⟨fun _ _ => zero_le_one, hint⟩) c
      (.of_forall (fun s => M.light_gain_full s _)) 0 le_rfl (by
        filter_upwards [M.eventually_ne] with s hy v
        obtain ⟨b, hb⟩ := choice M r hy (fun j => hr0 j s) (fun j => he j s) v (c s v)
        exact ⟨b, by rw [zero_mul, add_zero, hb]⟩)
      hε

namespace Truncate

variable {N : ℤ}

lemma shift (hN : 0 < N) {d m : ℤ} (hd : |d| ≤ m) :
    ∃ n : Set.Icc (-N) N, (|d + n.val * ⌈(m : ℝ) / N⌉| : ℤ) ≤ (m : ℝ) / N := by
  rcases ((abs_nonneg d).trans hd).eq_or_lt with h | hm
  · subst m
    have hd' : d = 0 := abs_nonpos_iff.mp hd
    exact ⟨⟨0, neg_nonpos.mpr hN.le, hN.le⟩, by simp [hd']⟩
  let k := ⌈(m : ℝ) / N⌉
  have hk : 0 < k := Int.ceil_pos.mpr (by positivity)
  have hmk : m ≤ N * k := by
    have h : (m : ℝ) ≤ N * (k : ℝ) :=
      (div_le_iff₀' (by positivity : 0 < (N : ℝ))).mp (Int.le_ceil _)
    exact_mod_cast h
  refine ⟨⟨-(d / k), neg_le_neg ?_, neg_le.mp ?_⟩, ?_⟩
  · exact Int.ediv_le_of_le_mul hk ((abs_le.mp hd).2.trans hmk)
  · exact Int.le_ediv_of_mul_le hk (by rw [neg_mul]; exact (neg_le_neg hmk).trans (abs_le.mp hd).1)
  · apply le_of_lt
    rw [← Int.lt_ceil]
    change |d + -(d / k) * k| < k
    rw [neg_mul, ← sub_eq_add_neg, ← eq_sub_of_add_eq (Int.emod_add_ediv_mul _ _),
      abs_of_nonneg (Int.emod_nonneg _ hk.ne')]
    exact Int.emod_lt_of_pos _ hk

section

omit [DecidableEq I]

variable (v : FinPlace ℚ) (y : I → ℚ)

def mass : ℤ := ∑ i, |ord v (y i)|

lemma mass_nonneg : 0 ≤ mass v y := Finset.sum_nonneg (fun _ _ => abs_nonneg _)

lemma full_mass : full (.fin v) y = mass v y * step v := by
  simp only [full, logv_fin, abs_neg, abs_mul, abs_of_pos (step_pos v),
    mass, Int.cast_sum, Int.cast_abs, Finset.sum_mul]

def k (N : ℤ) (v : FinPlace ℚ) (y : I → ℚ) : ℤ := ⌈(mass v y : ℝ) / N⌉

def fee (N : ℤ) (v : Place ℚ) (y : I → ℚ) : ℝ :=
  match v with
  | .inf _ => 0
  | .fin v => k N v y * step v

lemma fee_nonneg (hN : 0 < N) (v : Place ℚ) (y : I → ℚ) : 0 ≤ fee N v y := by
  cases v with
  | inf => exact le_rfl
  | fin v =>
    have hm := mass_nonneg v y
    have hk : 0 ≤ k N v y := Int.ceil_nonneg (by positivity)
    rw [fee]
    exact mul_nonneg (by positivity) (step_pos v).le

lemma fee_le_full (hN : 0 < N) (v : Place ℚ) (y : I → ℚ) : fee N v y ≤ full v y := by
  cases v with
  | inf => exact le_rfl
  | fin v =>
    have hm := mass_nonneg v y
    have hk : k N v y ≤ mass v y :=
      Int.ceil_le.mpr (div_le_self (by positivity)
        (by exact_mod_cast (show 1 ≤ N from hN)))
    rw [fee, full_mass]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (step_pos v).le

lemma fee_le_charge_add :
    fee N (.fin v) y ≤ charge (.fin v) y + full (.fin v) y / N := by
  rw [charge]
  split
  · rename_i h
    have hf : full (.fin v) y = 0 := by simp [full, logv, h]
    have hm : mass v y = 0 := by
      simpa [full_mass, (step_pos v).ne'] using hf
    simp [fee, k, hm, hf]
  · rw [fee, full_mass]
    refine (mul_le_mul_of_nonneg_right (Int.ceil_lt_add_one _).le (step_pos v).le).trans ?_
    rw [add_mul, one_mul, div_mul_eq_mul_div, add_comm]; exact le_rfl

lemma exists_shift (hN : 0 < N) {d : ℚ} (hd : d ≠ 0)
    (he : logv (.fin v) d = - fee N (.fin v) y) (i : I) (hi : y i ≠ 0) :
    ∃ n : Set.Icc (-N) N, |logv (.fin v) (y i * d ^ n.val)| ≤ full (.fin v) y / N := by
  have hm : |ord v (y i)| ≤ mass v y :=
    Finset.single_le_sum (f := fun i => |ord v (y i)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  obtain ⟨n, hn⟩ := shift hN hm
  use n
  push_cast at hn
  rw [logv_mul _ hi (zpow_ne_zero _ hd), logv_zpow, he, logv_fin, fee, mul_neg,
    ← mul_assoc, ← neg_add, abs_neg, ← add_mul, abs_mul, abs_of_pos (step_pos v),
    full_mass, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right hn (step_pos v).le

end

def expand (N : ℤ) : M.Expansion Unit (I → Set.Icc (-N) N) where
  key _ _ := ()
  n p i := p.2 i
  w _ _ := 1
  w_ne _ _ := by rw [map_one]; exact one_ne_zero
  w_mem _ _ := by rw [map_one]; exact M.ground.one_mem
  w_mod _ _ := Scale.moderate_one

lemma choice (hN : 0 < N) {r : S → ℚ} {s : S} {a : A} (hy : ∀ i, M.y a i s ≠ 0)
    (hr : r s ≠ 0) (v : Place ℚ)
    (he : ∀ w : FinPlace ℚ, v = .fin w → logv v (r s) = - fee N v (M.values s a)) :
    ∃ b, full v (fun k => (expand M N).coords (fun _ => r) (a, b) k s) ≤
      charge v (M.values s a) + ((Fintype.card I + 1 : ℝ)/N) * full v (M.values s a) := by
  cases v with
  | inf =>
    refine ⟨fun _ => ⟨0, neg_nonpos.mpr hN.le, hN.le⟩, ?_⟩
    simp [full, charge]
  | fin w =>
    let v := Place.fin w
    let y := M.values s a
    choose b hb using fun i => exists_shift w y hN hr (he w rfl) i (hy i)
    use b
    have hb' :
        (∑ i, |logv v (y i * r s ^ (b i).val)|) ≤ Fintype.card I * (full v y / N) := by
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)

    have hd : |logv v (r s)| ≤ charge v y + full v y / N := by
      rw [he w rfl, abs_neg, abs_of_nonneg (fee_nonneg hN ..)]
      exact fee_le_charge_add _ _
    rw [full, Fintype.sum_sum_type]
    simp only [expand, Expansion.coords, Expansion.z, Sum.elim_inl, Sum.elim_inr, one_mul,
      Pi.mul_apply, Pi.pow_apply, Pi.one_apply, Fintype.sum_unique]
    refine (add_le_add hb' hd).trans ?_
    change _ ≤ charge v y + _ * full v y
    exact le_of_eq (by ring)

lemma auxiliary [Fintype A] (hN : 0 < N) (s : S) (c : Place ℚ → A) :
    ∃ d : ℚ, d ≠ 0 ∧ height d ≤ M.total s ∧
      ∀ v : FinPlace ℚ, logv (.fin v) d = - fee N (.fin v) (M.values s (c (.fin v))) := by
  let f v := fee N v (M.values s (c v))
  have hf0 v : 0 ≤ f v := fee_nonneg hN _ _
  have hf v : f v ≤ full v (M.values s (c v)) := fee_le_full hN _ _
  have hL := light_choice c (fun a => light_full (M.values s a))
  have hl : Light f := light_squeeze light_zero hL hf0 hf
  obtain ⟨d, hd, -, hh, he⟩ := exists_prescribed hl hf0
    (fun v => ⟨k N v (M.values s (c (.fin v))), rfl⟩)
  exact ⟨d, hd, (hh.trans (hl.hasMean.le hL.hasMean hf)).trans (mean_full_le _ c), he⟩

end Truncate

open Truncate

theorem bound_charge [Fintype A] [Nontrivial A]
    (hInt : Jacobian.IntegerJacobianBound) : M.Bound charge := by
  intro c ε hε

  obtain ⟨C, hC, htot⟩ := Scale.big_bound M.total_big
  obtain ⟨N, h⟩ := exists_int_gt (((Fintype.card I : ℝ) + 1) * C / (ε / 2))
  have hN' : 0 < (N : ℝ) := lt_trans (by positivity) h
  have hN : 0 < N := by exact_mod_cast hN'
  let δ := ((Fintype.card I : ℝ) + 1) / N
  have hδ : δ * C ≤ ε / 2 := by
    unfold δ
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀' hN').mpr ((div_le_iff₀ (half_pos hε)).mp h.le)
  have hδ0 : 0 ≤ δ := by unfold δ; positivity

  choose r hr0 hh he using fun s => auxiliary M hN s (c s)
  have hr := Scale.moderate_of_le M.total_big hh
  have hL : ∀ᶠ s in μ.l, Light (M.gain charge s (c s)) :=
    M.eventually_ne.mono fun _ hy => M.light_gain_charge hy _
  have : Nonempty (Set.Icc (-N) N) := ⟨⟨0, neg_nonpos.mpr hN.le, hN.le⟩⟩

  have hbound := (expand M N).transfer False (fun M' _ => M'.bound_full hInt)
    (fun _ => r) (fun _ => hr) (fun _ => hr0) False.elim c hL δ hδ0 (by
      filter_upwards [M.eventually_ne] with s hy v
      exact choice M hN (hy _) (hr0 s) v (by rintro w rfl; exact he s w)) (half_pos hε)
  filter_upwards [hbound, htot, μ.nonneg] with s hb hs h0
  have hloss : δ * M.total s ≤ ε / 2 * μ.H s := by
    refine (mul_le_mul_of_nonneg_left hs hδ0).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hδ h0
  exact hb.trans ((add_le_add le_rfl hloss).trans (by rw [← add_mul, add_halves]))

end OAI.NumberTheory.Vojta.Geometry.Boundary.Menu

namespace OAI.NumberTheory.Vojta.Geometry.Boundary

open Filter OAI.NumberTheory.Transcendence.Arith

variable {S E I : Type} {μ : Scale S}
    [Field E] [Algebra ℚ E] [Fintype I] [DecidableEq I]

lemma det_ne (b : Module.Basis I E Ω[E⁄ℚ]) {x : I → E} (hx : AlgebraicIndependent ℚ x) :
    b.det (fun i => dlog ℚ (x i)) ≠ 0 := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  have h : LinearIndependent E (fun i => dlog ℚ (x i)) :=
    (OAI.NumberTheory.Transcendence.Fields.ai_iff_li_differential.mp hx).units_smul
      (fun i => Units.mk0 _ (inv_ne_zero (hx.ne_zero i)))
  rw [b.det_apply, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_col_iff_isUnit]
  exact h.map' b.equivFun.toLinearMap b.equivFun.ker

lemma det_directions (φ : E →+* μ.K) (b : Module.Basis I E Ω[E⁄ℚ]) :
    ∃ D : I → Derivation ℚ μ.K μ.K, ∀ y : I → E,
      φ (b.det (fun i => dlog ℚ (y i))) = jac D (fun i => φ (y i)) := by
  let := φ.toAlgebra
  have : IsScalarTower ℚ E μ.K := .of_algebraMap_eq' (Subsingleton.elim _ _)
  let d i := (b.coord i).compDer (KaehlerDifferential.D ℚ E)
  have h : AlgebraicIndependent E (0 : Empty → μ.K) := algebraicIndependent_empty_type
  choose D hd _ using fun i =>
    OAI.NumberTheory.Transcendence.FieldDerivation.extend_derivation h (d i) 0
  refine ⟨D, fun y => ?_⟩
  rw [b.det_apply, φ.map_det, jac]
  congr 1
  ext i j
  change φ (b.coord i (dlog ℚ (y j))) = D i (φ (y j)) / φ (y j)
  have he : D i (φ (y j)) = φ (b.coord i (KaehlerDifferential.D ℚ E (y j))) :=
    hd i (y j)
  rw [dlog, map_smul, smul_eq_mul, map_mul, map_inv₀, he, div_eq_inv_mul]

lemma Menu.Bound.uniform {A : Type} [Nonempty A] {M : Menu μ I A}
    {cost} (hb : M.Bound cost) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in μ.l, ∀ c, Gauge.mean (M.gain cost s c) ≤ ε * μ.H s := by
  let P s c := Gauge.mean (M.gain cost s c) ≤ ε * μ.H s
  let c s := Classical.epsilon (fun d => ¬ P s d)
  filter_upwards [hb c hε] with s hs d
  by_contra hd
  exact Classical.epsilon_spec (p := fun d => ¬ P s d) ⟨d, hd⟩ hs

omit [Fintype I] [DecidableEq I] in
lemma generated (φ : E →+* μ.K) {x : I → E}
    (hx : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (z : E) :
    φ z ∈ IntermediateField.adjoin ℚ (Set.range fun i => φ (x i)) := by
  let F := IntermediateField.adjoin ℚ (Set.range fun i => φ (x i))
  have h : ⊤ ≤ F.comap φ.toRatAlgHom := by
    rw [← hx, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    change φ (x i) ∈ F
    exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  exact h (show z ∈ (⊤ : IntermediateField ℚ E) from trivial)

theorem rational (hInt : Jacobian.IntegerJacobianBound) : RationalLogJacobianBound := by
  intro S u H hH E _ _ φ ev hφ hmod I _ _ x hx hgen b A _ _ y j hj hj0 ε hε
  have heq : j = _ := funext hj
  subst j
  let μ : Scale S := ⟨u, H, hH⟩
  let f : E →+* μ.K := φ
  have hf z : μ.q (ev z) = f z := (hφ z).symm
  obtain ⟨D, hd⟩ := det_directions f b
  let y' (a : Option A) := a.elim x y
  let M : Menu μ I (Option A) := {
    D := D
    y := fun a i => ev (y' a i)
    j := fun a => ev (b.det (fun i => dlog ℚ (y' a i)))
    jacobian a := by simp only [hf]; exact hd (y' a)
    j_ne a := by
      rw [hf]
      apply (map_ne_zero _).mpr
      cases a with
      | none => exact det_ne b hx
      | some a => exact hj0 a
    moderate _ _ := Scale.moderate_of_bound (hmod _)
    base := none
    generates a i := by simp only [hf]; exact generated f hgen _
  }
  filter_upwards [(M.bound_charge hInt).uniform hε] with s hs c
  have h := hs (fun v => some (c v))
  simp only [Gauge.mean_place, Place.rat_weight, one_mul] at h
  exact h

end OAI.NumberTheory.Vojta.Geometry.Boundary
end
end
