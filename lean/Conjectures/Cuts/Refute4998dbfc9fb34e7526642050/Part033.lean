import Conjectures.Cuts.Refute4998dbfc9fb34e7526642050.Part032

open IntermediateField

namespace Port322
section Source509
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Boundary
open OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def logv (v : Place ℚ) (x : ℚ) : ℝ := Real.log (v.abv x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma logv_mul (v : Place ℚ) {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logv v (x * y) = logv v x + logv v y := by
  unfold logv
  rw [map_mul, Real.log_mul (v.abv.pos hx).ne' (v.abv.pos hy).ne']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma logv_zpow (v : Place ℚ) (x : ℚ) (n : ℤ) :
    logv v (x ^ n) = n * logv v x := by
  rw [logv, map_zpow₀, Real.log_zpow, logv]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma logv_prod (v : Place ℚ) {ι : Type} (s : Finset ι) {x : ι → ℚ}
    (hx : ∀ i, x i ≠ 0) :
    logv v (∏ i ∈ s, x i) = ∑ i ∈ s, logv v (x i) := by
  unfold logv
  rw [map_prod, Real.log_prod (f := fun i => v.abv (x i)) (fun i _ => (v.abv.pos (hx i)).ne')]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma hasMean_logv (x : ℚ) : letI := @placeSystem.{0}; HasMean (fun v => logv v x) 0 :=
  letI := @placeSystem.{0}
  letI := @placeLaws.{0}
  hasMean_log x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma hasMean_pos_logv (x : ℚ) :
    letI := @placeSystem.{0}
    HasMean (fun v => max (logv v x) 0) (height x) := by
  let _s0 := @placeSystem.{0}
  let _w0 := @placeLaws.{0}
  have h := OAI.NumberTheory.ABC.hasMean_height_div x 1
  simp only [div_one, map_one] at h
  refine (congrArg (HasMean · (height x)) (funext fun v => ?_)).mp h
  unfold logv
  rcases le_total (v.abv x) 1 with hx | hx
  · rw [max_eq_right hx, Real.log_one,
      max_eq_right (Real.log_nonpos (v.abv.nonneg _) hx)]
  · rw [max_eq_left hx, max_eq_left (Real.log_nonneg hx)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma hasMean_neg_logv (x : ℚ) :
    letI := @placeSystem.{0}
    HasMean (fun v => max (-(logv v x)) 0) (height x) := by
  let _s0 := @placeSystem.{0}
  let _w0 := @placeLaws.{0}
  simpa only [logv, height_inv, map_inv₀, Real.log_inv] using hasMean_pos_logv x⁻¹
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma hasMean_abs_logv (x : ℚ) :
    letI := @placeSystem.{0}
    HasMean (fun v => |logv v x|) (2 * height x) := by
  let _s0 := @placeSystem.{0}
  let _w0 := @placeLaws.{0}
  have h (a : ℝ) : |a| = max a 0 + max (-a) 0 := by
    rcases le_total 0 a with ha | ha
    · rw [abs_of_nonneg ha, max_eq_left ha, max_eq_right (neg_nonpos.mpr ha), add_zero]
    · rw [abs_of_nonpos ha, max_eq_right ha, max_eq_left (neg_nonneg.mpr ha), zero_add]
  simp only [h, two_mul]
  exact (hasMean_pos_logv x).add (hasMean_neg_logv x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma isIntegral_iff (x : ℚ) :
    IsIntegral ℤ x ↔ ∀ v : FinPlace ℚ, logv (.fin v) x ≤ 0 := by
  simp only [FinPlace.isIntegral_iff, logv, Place.abv_fin,
    Real.log_nonpos_iff (AbsoluteValue.nonneg _ _)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_int {x : ℚ} (hx : IsIntegral ℤ x) : ∃ z : ℤ, z = x :=
  IsIntegrallyClosed.isIntegral_iff.mp hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma logv_intCast (v : NumberField.InfinitePlace ℚ) (z : ℤ) :
    logv (.inf v) z = Real.log |(z : ℝ)| :=
  congrArg Real.log ((v.map_intCast z).trans (Int.norm_eq_abs _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma logv_inf_nonneg (v : NumberField.InfinitePlace ℚ) {x : ℚ} (hx : IsIntegral ℤ x) :
    0 ≤ logv (.inf v) x := by
  obtain ⟨z, rfl⟩ := exists_int hx
  rw [logv_intCast]
  by_cases hz : z = 0
  · simp [hz]
  · apply Real.log_nonneg
    exact_mod_cast Int.one_le_abs hz
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma abs_le_exp_height (z : ℤ) :
    |(z : ℝ)| ≤ Real.exp (height (z : ℚ)) := by
  let v := (Classical.ofNonempty : NumberField.InfinitePlace ℚ)
  rw [← Int.norm_eq_abs, ← v.map_intCast]
  change (Place.inf v).abv z ≤ _
  simpa only [Module.finrank_self, Nat.cast_one, one_mul]
    using OAI.NumberTheory.ABC.abv_le_height (.inf v) z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def step (v : FinPlace ℚ) : ℝ := Real.log (v.resPrime.val : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma step_pos (v : FinPlace ℚ) : 0 < step v :=
  Real.log_pos (by exact_mod_cast v.resPrime.property.one_lt)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ord (v : FinPlace ℚ) (x : ℚ) : ℤ := - (v.valuation ℚ x).log
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma logv_fin (v : FinPlace ℚ) (x : ℚ) :
    logv (.fin v) x = -(ord v x * step v) := by
  by_cases hx : x = 0
  · simp [hx, ord, logv]
  have he : v.e = 1 := Nat.eq_one_of_mul_eq_one_right (show v.e * v.f = 1 from
      (Place.fin v).rat_deg)
  rw [logv, Place.abv_fin, v.abv_eq_step hx, Real.log_zpow, FinPlace.step, he]
  simp [ord, step]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma prime_ne_zero (v : FinPlace ℚ) : (v.resPrime.val : ℚ) ≠ 0 := by
  exact_mod_cast v.resPrime.property.ne_zero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_prescribed {f : Place ℚ → ℝ} (hf : letI := @placeSystem.{0}; Light f) (hf0 : ∀ v, 0 ≤ f v)
    (hfq : ∀ v : FinPlace ℚ, ∃ n : ℤ, f (.fin v) = n * step v) :
    letI := @placeSystem.{0}
    ∃ r : ℚ, r ≠ 0 ∧ IsIntegral ℤ r ∧ height r ≤ mean f ∧
      ∀ v : FinPlace ℚ, logv (.fin v) r = - f (.fin v) := by
  let _s0 := @placeSystem.{0}
  let _w0 := @placeLaws.{0}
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_den (x : ℚ) :
    ∃ r : ℚ, r ≠ 0 ∧ IsIntegral ℤ r ∧ height r ≤ height x ∧ IsIntegral ℤ (x * r) ∧
      ∀ v : FinPlace ℚ, logv (.fin v) r = - max (logv (.fin v) x) 0 := by
  let _s0 := @placeSystem.{0}
  let _w0 := @placeLaws.{0}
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma light_choice [Finite A] (c : Place ℚ → A)
    {f : A → Place ℚ → ℝ} (hf : letI := @placeSystem.{0}; ∀ a, Light (f a)) :
    letI := @placeSystem.{0}
    Light fun v => f (c v) v :=
  letI := @placeSystem.{0}
  letI := @placeLaws.{0}
  light_iff_eventually.mpr ((eventually_all.mpr fun a => (hf a).eventually).mono
    (fun v h => h (c v)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma hasMean_sum_abs_logv (y : I → ℚ) :
    letI := @placeSystem.{0}
    HasMean (fun v => ∑ i, |logv v (y i)|) (∑ i, 2 * height (y i)) :=
  letI := @placeSystem.{0}
  letI := @placeLaws.{0}
  hasMean_sum (fun i _ => hasMean_abs_logv (y i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma light_charge {y : I → ℚ} (hy : ∀ i, y i ≠ 0) : letI := @placeSystem.{0}; Light fun v => charge v y := by
  let _s0 := @placeSystem.{0}
  let _w0 := @placeLaws.{0}
  apply light_iff_eventually.mpr
  filter_upwards [eventually_all.mpr fun i => Place.eventually_one (hy i)] with v hv
  cases v with
  | inf v => rfl
  | fin v => exact ite_eq_left hv
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def full (v : Place ℚ) (y : I → ℚ) : ℝ :=
  match v with
  | .inf _ => 0
  | .fin _ => ∑ i, |logv v (y i)|
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma full_nonneg (v : Place ℚ) (y : I → ℚ) : 0 ≤ full v y := by
  cases v <;> rw [full]
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma full_le (v : Place ℚ) (y : I → ℚ) :
    full v y ≤ ∑ i, |logv v (y i)| := by
  cases v <;> rw [full]
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma light_full (y : I → ℚ) : letI := @placeSystem.{0}; Light fun v => full v y :=
  letI := @placeSystem.{0}
  letI := @placeLaws.{0}
  light_squeeze light_zero (hasMean_sum_abs_logv y).light
    (fun _ => full_nonneg ..) (fun _ => full_le ..)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma mean_full_le [Fintype A] (y : A → I → ℚ) (c : Place ℚ → A) :
    letI := @placeSystem.{0}
    mean (fun v => full v (y (c v))) ≤ ∑ a, ∑ i, 2 * height (y a i) :=
  letI := @placeSystem.{0}
  letI := @placeLaws.{0}
  (light_choice c (fun a => light_full (y a))).hasMean.le
    (hasMean_sum (fun a _ => hasMean_sum_abs_logv (y a)))
    (fun v => (full_le ..).trans
      (Finset.single_le_sum (f := fun a => ∑ i, |logv v (y a i)|)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ (c v))))
open Asymptotics
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Scale (S : Type) where
  u : Ultrafilter S
  H : S → ℝ
  tends : Tendsto H (u : Filter S) atTop
variable {S : Type}
namespace Scale
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev l (μ : Scale S) : Filter S := μ.u
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def K (μ : Scale S) := Germ μ.l ℚ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev scaleField (μ : Scale S) : Field μ.K := inferInstanceAs (Field (Germ μ.l ℚ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma scaleCharZero (μ : Scale S) : letI := @Scale.scaleField; CharZero μ.K := inferInstanceAs (CharZero (Germ μ.l ℚ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def q (μ : Scale S) : letI := @Scale.scaleField; (S → ℚ) →+* μ.K := letI := @Scale.scaleField; Germ.coeRingHom μ.l
variable {μ : Scale S}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma q_surjective (μ : Scale S) : Function.Surjective μ.q := Quotient.mk_surjective
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma q_eq {x y : S → ℚ} : μ.q x = μ.q y ↔ ∀ᶠ s in μ.l, x s = y s := Germ.coe_eq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma q_ne_zero {x : S → ℚ} : letI := @Scale.scaleField; μ.q x ≠ 0 ↔ ∀ᶠ s in μ.l, x s ≠ 0 := by
  let _SK := @Scale.scaleField
  rw [← map_zero μ.q, Ne, q_eq]
  exact Ultrafilter.eventually_not.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma q_zpow (μ : Scale S) (x : S → ℚ) (n : ℤ) :
    letI := @Scale.scaleField
    μ.q (x ^ n) = μ.q x ^ n := by
  let _SK := @Scale.scaleField
  cases n with
  | ofNat n => exact map_pow μ.q x n
  | negSucc n => exact congrArg Inv.inv (map_pow μ.q x _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma nonneg (μ : Scale S) : ∀ᶠ s in μ.l, 0 ≤ μ.H s :=
  μ.tends.eventually (eventually_ge_atTop 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma eventually_le {f : S → ℝ} {C : ℝ}
    (h : ∀ᶠ s in μ.l, ‖f s‖ ≤ C * ‖μ.H s‖) :
    ∀ᶠ s in μ.l, f s ≤ C * μ.H s := by
  filter_upwards [μ.nonneg, h] with s hs h'
  rw [Real.norm_of_nonneg hs] at h'
  exact (le_abs_self _).trans h'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma big_bound {f : S → ℝ} (h : f =O[μ.l] μ.H) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in μ.l, f s ≤ C * μ.H s := by
  obtain ⟨C, hC, h⟩ := h.exists_pos
  exact ⟨C, hC, eventually_le h.bound⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma little_bound {f : S → ℝ} (h : f =o[μ.l] μ.H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in μ.l, f s ≤ ε * μ.H s := eventually_le (h.bound hε)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Moderate (μ : Scale S) (x : S → ℚ) : Prop := (fun s => height (x s)) =O[μ.l] μ.H
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma moderate_of_bound {x : S → ℚ}
    (h : ∃ C : ℝ, ∀ᶠ s in μ.l, height (x s) ≤ C * μ.H s) :
    μ.Moderate x := by
  obtain ⟨C, h⟩ := h
  apply isBigO_iff.mpr
  use C
  filter_upwards [μ.nonneg, h] with s hs h'
  simpa only [Real.norm_of_nonneg (height_nonneg _), Real.norm_of_nonneg hs]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma moderate_of_le {x : S → ℚ} {f : S → ℝ}
    (hf : f =O[μ.l] μ.H) (h : ∀ s, height (x s) ≤ f s) : μ.Moderate x :=
  (isBigO_of_le _ (fun s => by
    rw [Real.norm_of_nonneg (height_nonneg _)]
    exact (h s).trans (le_abs_self _))).trans hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma moderate_one : μ.Moderate 1 :=
  moderate_of_bound ⟨0, by simp [height_one]⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Moderate.mul {x y : S → ℚ} (hx : μ.Moderate x) (hy : μ.Moderate y) :
    μ.Moderate (x * y) :=
  moderate_of_le (hx.add hy) (fun s => height_mul_le (x s) (y s))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ld (D : Derivation ℚ K K) (x : K) : K := D x / x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def jac (D : I → Derivation ℚ K K) (y : I → K) : K :=
  Matrix.det (Matrix.of fun i j => ld (D i) (y j))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ne_zero_of_jac {D : I → Derivation ℚ K K} {y : I → K}
    (h : jac D y ≠ 0) (i : I) : y i ≠ 0 := by
  intro he
  apply h
  exact Matrix.det_eq_zero_of_column_eq_zero i (fun j => by simp [he, ld])
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Menu (μ : Scale S) (I A : Type) [Fintype I] [DecidableEq I] where
  D : letI := @Scale.scaleField; letI := @Scale.scaleCharZero; I → Derivation ℚ μ.K μ.K
  y : A → I → S → ℚ
  j : A → S → ℚ
  jacobian (a) : letI := @Scale.scaleField; letI := @Scale.scaleCharZero; μ.q (j a) = jac D (fun i => μ.q (y a i))
  j_ne (a) : letI := @Scale.scaleField; μ.q (j a) ≠ 0
  moderate (a i) : μ.Moderate (y a i)
  base : A
  generates (a i) : letI := @Scale.scaleField; letI := @Scale.scaleCharZero; μ.q (y a i) ∈
    Erdos322Aux.rootAlias09 ℚ (Set.range fun k => μ.q (y base k))
namespace Menu
variable {μ : Scale S} (M : Menu μ I A)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ground : letI := @Scale.scaleField; letI := @Scale.scaleCharZero; IntermediateField ℚ μ.K :=
  letI := @Scale.scaleField
  letI := @Scale.scaleCharZero
  Erdos322Aux.rootAlias09 ℚ (Set.range fun k => μ.q (M.y M.base k))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma y_mem (a i) : letI := @Scale.scaleField; letI := @Scale.scaleCharZero; μ.q (M.y a i) ∈ M.ground := M.generates a i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma jac_ne (a) : letI := @Scale.scaleField; letI := @Scale.scaleCharZero; jac M.D (fun i => μ.q (M.y a i)) ≠ 0 :=
  letI := @Scale.scaleField
  letI := @Scale.scaleCharZero
  M.jacobian a ▸ M.j_ne a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma y_ne (a i) : letI := @Scale.scaleField; μ.q (M.y a i) ≠ 0 :=
  letI := @Scale.scaleField
  letI := @Scale.scaleCharZero
  ne_zero_of_jac (M.jac_ne a) i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def values (s : S) (a : A) (i : I) : ℚ := M.y a i s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Integral : Prop := ∀ᶠ s in μ.l, ∀ a i, IsIntegral ℤ (M.y a i s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def gain (cost : Place ℚ → (I → ℚ) → ℝ)
    (s : S) (c : Place ℚ → A) (v : Place ℚ) : ℝ :=
  logv v (M.j (c v) s) - cost v (M.values s (c v))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Bound (cost : Place ℚ → (I → ℚ) → ℝ) : Prop :=
  letI := @placeSystem.{0}
  ∀ (c : S → Place ℚ → A) {ε : ℝ}, 0 < ε →
    ∀ᶠ s in μ.l, mean (M.gain cost s (c s)) ≤ ε * μ.H s
variable [Fintype A]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma eventually_ne : ∀ᶠ s in μ.l, ∀ a i, M.y a i s ≠ 0 :=
  letI := @Scale.scaleField
  eventually_all.mpr (fun a =>
    eventually_all.mpr (fun i => Scale.q_ne_zero.mp (M.y_ne a i)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma light_gain_full (s c) : letI := @placeSystem.{0}; Light (M.gain full s c) :=
  letI := @placeSystem.{0}
  letI := @placeLaws.{0}
  light_choice c fun a => (hasMean_logv (M.j a s)).light.sub (light_full (M.values s a))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma light_gain_charge {s : S} (hy : ∀ a i, M.y a i s ≠ 0) (c) :
    letI := @placeSystem.{0}
    Light (M.gain charge s c) :=
  letI := @placeSystem.{0}
  letI := @placeLaws.{0}
  light_choice c fun a => (hasMean_logv (M.j a s)).light.sub
    (light_charge (y := M.values s a) (hy a))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def total (s : S) : ℝ := ∑ a, ∑ i, 2 * height (M.y a i s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma total_big : M.total =O[μ.l] μ.H :=
  .fun_sum (fun a _ => .fun_sum (fun i _ => (M.moderate a i).const_mul_left 2))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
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
end Source509
end Port322
namespace Port322
section Source510
section
noncomputable section
universe u v w
open Set Function Cardinal
namespace IntermediateField
open IntermediateField
variable {F : Type*} {E : Type u} [Field F] [Field E] [Algebra F E]
  {K L M N : IntermediateField F E} {x : E} {s t : Set E}
  {E' : Type*} [Field E'] [Algebra F E']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def adjoinSet (K : IntermediateField F E) (s : Set E) : IntermediateField F E :=
  (adjoin K s).restrictScalars F
section
variable (K s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem adjoinSet_eq : (Port322.IntermediateField.adjoinSet K) s = K ⊔ adjoin F s := by
  rw [adjoinSet, restrictScalars_adjoin, adjoin_union, adjoin_self]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem le_adjoinSet : K ≤ (Port322.IntermediateField.adjoinSet K) s := by rw [adjoinSet_eq]; exact le_sup_left
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem subset_adjoinSet : s ⊆ (Port322.IntermediateField.adjoinSet K) s := subset_adjoin K s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem adjoinSet_empty : (Port322.IntermediateField.adjoinSet K) ∅ = K := by simp [adjoinSet_eq]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem adjoinSet_bot : (Port322.IntermediateField.adjoinSet (⊥ : IntermediateField F E)) s = adjoin F s := by
  simp [adjoinSet_eq]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem adjoinSet_coe (L : IntermediateField F E) :
    (Port322.IntermediateField.adjoinSet K) (L : Set E) = K ⊔ L := by simp [adjoinSet_eq]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_adjoinSet (f : E →ₐ[F] E') :
    ((Port322.IntermediateField.adjoinSet K) s).map f = (Port322.IntermediateField.adjoinSet (K.map f)) (f '' s) := by
  rw [adjoinSet_eq, adjoinSet_eq, Erdos322Aux.rootAlias08, adjoin_map]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem adjoinSet_le_iff : (Port322.IntermediateField.adjoinSet K) s ≤ L ↔ K ≤ L ∧ s ⊆ L := by
  rw [adjoinSet_eq, sup_le_iff, adjoin_le_iff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem adjoinSet_mono (h : K ≤ L) (hst : s ⊆ t) : (Port322.IntermediateField.adjoinSet K) s ≤ (Port322.IntermediateField.adjoinSet L) t :=
  adjoinSet_le_iff.mpr ⟨h.trans (le_adjoinSet ..), hst.trans (subset_adjoinSet ..)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem adjoinSet_union (K : IntermediateField F E) (s t : Set E) :
    (Port322.IntermediateField.adjoinSet K) (s ∪ t) = (Port322.IntermediateField.adjoinSet ((Port322.IntermediateField.adjoinSet K) s)) t := by
  simp only [adjoinSet_eq, adjoin_union, sup_assoc]
section
variable {I J : Type*} {a : I → E} {b : J → E}
variable {F' B : Type*} [Field F'] [Field B] [Algebra F' B] (g : E →+* B) (e : F ≃+* F')
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ai_of_ringHom (f : F →+* F')
    (he : ∀ x, g (algebraMap F E x) = algebraMap F' B (f x))
    (h : AlgebraicIndependent F' (g ∘ a)) : AlgebraicIndependent F a := by
  let := f.toAlgebra
  let := ((algebraMap F' B).comp f).toAlgebra
  have : IsScalarTower F F' B := .of_algebraMap_eq fun _ => rfl
  let j : E →ₐ[F] B := { g with commutes' := he }
  exact (h.restrictScalars (algebraMap F F').injective).of_comp j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ai_ringHom_iff
    (he : ∀ x, g (algebraMap F E x) = algebraMap F' B (e x)) :
    AlgebraicIndependent F' (g ∘ a) ↔ AlgebraicIndependent F a := by
  refine ⟨ai_of_ringHom g e.toRingHom he, fun h => ?_⟩
  let := (g.comp (algebraMap F E)).toAlgebra
  let j : E →ₐ[F] B := { g with commutes' := fun _ => rfl }
  apply ai_of_ringHom (RingHom.id B) e.symm.toRingHom _ (h.map' j.injective)
  intro x
  change algebraMap F' B x = g (algebraMap F E (e.symm x))
  rw [he, RingEquiv.apply_symm_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isAlgebraic_ringHom_iff
    (he : ∀ x, g (algebraMap F E x) = algebraMap F' B (e x)) :
    IsAlgebraic F' (g x) ↔ IsAlgebraic F x := by
  have h := ai_ringHom_iff (a := fun _ : Unit => x) g e he
  rw [algebraicIndependent_singleton_iff (), algebraicIndependent_singleton_iff ()] at h
  exact not_iff_not.mp h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ai_bot : AlgebraicIndependent (⊥ : IntermediateField F E) a ↔
    AlgebraicIndependent F a :=
  ai_ringHom_iff (RingHom.id E) (botEquiv F E).symm.toRingEquiv (fun _ => rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ai_map_iff (f : E →ₐ[F] E') :
    AlgebraicIndependent (K.map f) (f ∘ a) ↔ AlgebraicIndependent K a :=
  ai_ringHom_iff f.toRingHom (K.equivMap f).toRingEquiv (fun _ => rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ai_mono_base (h : AlgebraicIndependent L a) (hKL : K ≤ L) :
    AlgebraicIndependent K a :=
  ai_of_ringHom (RingHom.id E) (Erdos322Aux.rootAlias07 hKL).toRingHom (fun _ => rfl) h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ai_sum_comm : AlgebraicIndependent F (Sum.elim a b) ↔
    AlgebraicIndependent F (Sum.elim b a) :=
  algebraicIndependent_equiv' (Equiv.sumComm ..) (by ext (_ | _) <;> rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ai_sum_iff : AlgebraicIndependent F (Sum.elim a b) ↔
    AlgebraicIndependent F a ∧ AlgebraicIndependent (adjoin F (range a)) b := by
  rw [ai_sum_comm, AlgebraicIndependent.sumElim_iff, algebraicIndependent_adjoin_iff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ai_sum_iff' : AlgebraicIndependent K (Sum.elim a b) ↔
    AlgebraicIndependent K a ∧ AlgebraicIndependent ((Port322.IntermediateField.adjoinSet K) (range a)) b :=
  ai_sum_iff
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def acl (K : IntermediateField F E) : IntermediateField F E :=
  (algebraicClosure K E).restrictScalars F
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_acl : x ∈ (Port322.IntermediateField.acl K) ↔ IsAlgebraic K x :=
  mem_algebraicClosure_iff
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem le_acl (K : IntermediateField F E) : K ≤ (Port322.IntermediateField.acl K) :=
  fun x hx => (algebraicClosure K E).algebraMap_mem ⟨x, hx⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem acl_mono (h : K ≤ L) : (Port322.IntermediateField.acl K) ≤ (Port322.IntermediateField.acl L) :=
  algebraicClosure.le_restrictScalars K (extendScalars h) E
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isAlgebraic_mono_base (hx : IsAlgebraic K x) (h : K ≤ L) : IsAlgebraic L x :=
  mem_acl.mp (acl_mono h (mem_acl.mpr hx))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ai_acl_iff {ι : Type*} {a : ι → E} :
    AlgebraicIndependent (Port322.IntermediateField.acl K) a ↔ AlgebraicIndependent K a :=
  ⟨fun h => ai_mono_base h (Port322.IntermediateField.le_acl K), fun h => h.algebraicClosure⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem acl_acl (K : IntermediateField F E) : (Port322.IntermediateField.acl (Port322.IntermediateField.acl K)) = (Port322.IntermediateField.acl K) := by
  ext x
  rw [mem_acl, mem_acl]
  exact not_iff_not.mp (algebraicIndependent_iff_transcendental.symm.trans <|
    ai_acl_iff.trans algebraicIndependent_iff_transcendental)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem acl_le_acl : (Port322.IntermediateField.acl K) ≤ (Port322.IntermediateField.acl L) ↔ K ≤ (Port322.IntermediateField.acl L) :=
  ⟨le_trans (Port322.IntermediateField.le_acl K), fun h => (Port322.IntermediateField.acl_acl L) ▸ acl_mono h⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_mem_acl (f : E →ₐ[F] E') :
    f x ∈ (Port322.IntermediateField.acl (K.map f)) ↔ x ∈ (Port322.IntermediateField.acl K) :=
  mem_acl.trans ((isAlgebraic_ringHom_iff f.toRingHom (K.equivMap f).toRingEquiv
    (fun _ => rfl)).trans mem_acl.symm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_acl_le (f : E →ₐ[F] E') (K : IntermediateField F E) :
    (Port322.IntermediateField.acl K).map f ≤ (Port322.IntermediateField.acl (K.map f)) :=
  map_le_iff_le_comap.mpr fun _ h => (map_mem_acl f).mpr h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem acl_eq_self (K : IntermediateField F E) [IsAlgClosed K] : (Port322.IntermediateField.acl K) = K := by
  refine le_antisymm ?_ (Port322.IntermediateField.le_acl K)
  rw [acl, eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K E)]
  rintro _ ⟨x, rfl⟩
  exact x.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isAlgebraic_iff_mem [IsAlgClosed K] : IsAlgebraic K x ↔ x ∈ K := by
  rw [← mem_acl, acl_eq_self]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem aclAlgClosed (K : IntermediateField F E) [IsAlgClosed E] : IsAlgClosed (Port322.IntermediateField.acl K) :=
  show IsAlgClosed (algebraicClosure K E) from IsAlgClosure.isAlgClosed K
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isAlgClosed_transfer {A B : Type*} [Field A] [Field B] [IsAlgClosed A] (e : A ≃+* B) :
    IsAlgClosed B := by
  constructor
  intro p
  have := (IsAlgClosed.splits (p.map e.symm.toRingHom)).map e.toRingHom
  simpa [Polynomial.map_map] using this
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isAlgClosed_map (f : E →ₐ[F] E') (K : IntermediateField F E) [IsAlgClosed K] :
    IsAlgClosed (K.map f) :=
  isAlgClosed_transfer (K.equivMap f).toRingEquiv
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_acl (f : E →ₐ[F] E') (K : IntermediateField F E) [IsAlgClosed E] :
    (Port322.IntermediateField.acl K).map f = (Port322.IntermediateField.acl (K.map f)) := by
  have := aclAlgClosed K
  have := isAlgClosed_map f (Port322.IntermediateField.acl K)
  exact le_antisymm (map_acl_le f K)
    ((acl_mono (map_mono f (Port322.IntermediateField.le_acl K))).trans_eq (acl_eq_self _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem acl_bot : (Port322.IntermediateField.acl (⊥ : IntermediateField F E)) = algebraicClosure F E := by
  ext x
  rw [mem_acl, mem_algebraicClosure_iff]
  exact isAlgebraic_ringHom_iff (RingHom.id E) (botEquiv F E).symm.toRingEquiv (fun _ => rfl)
section
variable {ι : Type*} [Nonempty ι] {A : ι → IntermediateField F E} (hA : Directed (· ≤ ·) A)
include hA
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_directed_iSup : x ∈ iSup A ↔ ∃ i, x ∈ A i := by
  rw [← SetLike.mem_coe, coe_iSup_of_directed hA, mem_iUnion]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_of_finite_mem {J : Type*} [Finite J] (a : J → E) (h : ∀ j, a j ∈ iSup A) :
    ∃ i, ∀ j, a j ∈ A i := by
  choose f hf using fun j => (mem_directed_iSup hA).mp (h j)
  obtain ⟨i, hi⟩ := hA.finite_le f
  exact ⟨i, fun j => hi j (hf j)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ai_iSup {J : Type*} {a : J → E} :
    AlgebraicIndependent ↥(iSup A) a ↔ ∀ i, AlgebraicIndependent (A i) a := by
  refine ⟨fun h i => ai_mono_base h (le_iSup ..), fun h => algebraicIndependent_iff.mpr ?_⟩
  intro p hp
  obtain ⟨i, hi⟩ := exists_of_finite_mem hA (fun x : p.coeffs => x.1.1) (fun x => x.1.2)
  let f := (Erdos322Aux.rootAlias07 (le_iSup A i)).toRingHom
  have hm : p ∈ range (MvPolynomial.map f) :=
    MvPolynomial.mem_range_map_iff_coeffs_subset.mpr fun x hx => ⟨⟨x, hi ⟨x, hx⟩⟩, rfl⟩
  obtain ⟨q, rfl⟩ := hm
  rw [(h i).eq_zero_of_aeval_eq_zero q
    ((MvPolynomial.eval₂_map f a (algebraMap _ E) q).symm.trans hp), map_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_acl_iSup : x ∈ (Port322.IntermediateField.acl (iSup A)) ↔ ∃ i, x ∈ (Port322.IntermediateField.acl (A i)) := by
  rw [← not_iff_not, not_exists]
  simp only [mem_acl, ← Transcendental.eq_def, ← algebraicIndependent_iff_transcendental,
    ai_iSup hA]
end
section
variable {ι : Type*} {a : ι → E}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem adjoinSet_finite (K : IntermediateField F E) (a : ι → E) :
    (Port322.IntermediateField.adjoinSet K) (range a) = ⨆ t : Finset ι, (Port322.IntermediateField.adjoinSet K) (a '' t) := by
  let f := fun t : Finset ι => (Port322.IntermediateField.adjoinSet K) (a '' t)
  refine le_antisymm (adjoinSet_le_iff.mpr
    ⟨(le_adjoinSet ..).trans (le_iSup f ∅), ?_⟩)
    (iSup_le fun t => adjoinSet_mono le_rfl (image_subset_range ..))
  rintro _ ⟨i, rfl⟩
  exact le_iSup f {i} (subset_adjoinSet _ _ ⟨i, Finset.mem_singleton_self _, rfl⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_acl_adjoinSet_range : x ∈ (Port322.IntermediateField.acl ((Port322.IntermediateField.adjoinSet K) (range a))) ↔
    ∃ t : Finset ι, x ∈ (Port322.IntermediateField.acl ((Port322.IntermediateField.adjoinSet K) (a '' t))) := by
  rw [adjoinSet_finite]
  exact mem_acl_iSup (Monotone.directed_le fun _ _ h =>
    adjoinSet_mono le_rfl (image_mono h))
end
open AlgebraicIndependent
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def relDegree (K L : IntermediateField F E) : Cardinal.{u} :=
  Algebra.trdeg K (adjoin K (L : Set E))
variable {I : Type u} {a : I → E}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem matroid_indep : (matroid F E).Indep s ↔ AlgebraicIndependent F ((↑) : s → E) :=
  matroid_indep_iff
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem matroid_closure : (matroid F E).closure s = ((Port322.IntermediateField.acl (adjoin F s)) : Set E) := by
  ext
  rw [matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure,
    SetLike.mem_coe, mem_acl, isAlgebraic_adjoin_iff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem matroid_closure' :
    (matroid K E).closure s = ((Port322.IntermediateField.acl ((Port322.IntermediateField.adjoinSet K) s)) : Set E) :=
  matroid_closure
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mk_le_cRk (h : AlgebraicIndependent F a) (hs : ∀ i, a i ∈ s) :
    (Cardinal.mk I) ≤ (matroid F E).cRk s := by
  rw [mk_congr (Equiv.ofInjective a h.injective)]
  exact (matroid_indep.mpr h.coe_range).cardinalMk_le_cRk_of_subset
    (range_subset_iff.mpr hs)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trdeg_eq_cRk (K : IntermediateField F E) :
    Algebra.trdeg F K = (matroid F E).cRk K := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F K
    rw [← hs.cardinalMk_eq_trdeg]
    exact mk_le_cRk (hs.1.map' K.val.injective) fun i => i.1.2
  · apply Matroid.cRk_le_iff.mpr
    intro s hs
    let a : s → K := fun x => ⟨x, hs.subset x.2⟩
    exact (of_comp (x := a) K.val (matroid_indep.mp hs.indep)).cardinalMk_le_trdeg
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trdeg_adjoin_eq_cRk (F : Type*) [Field F] [Algebra F E] (s : Set E) :
    Algebra.trdeg F (adjoin F s) = (matroid F E).cRk s := by
  rw [trdeg_eq_cRk]
  refine le_antisymm ?_ ((matroid F E).cRk_mono (subset_adjoin F s))
  rw [← Matroid.cRk_closure _ s, matroid_closure]
  exact (matroid F E).cRk_mono (le_acl _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem relDegree_eq_cRk (K L : IntermediateField F E) :
    (Port322.IntermediateField.relDegree K) L = (matroid K E).cRk L := by
  rw [relDegree, trdeg_adjoin_eq_cRk]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem relDegree_le (h : L ≤ (Port322.IntermediateField.acl (K ⊔ M))) : (Port322.IntermediateField.relDegree K) L ≤ (Port322.IntermediateField.relDegree K) M := by
  rw [relDegree_eq_cRk, relDegree_eq_cRk, ← Matroid.cRk_closure _ (M : Set E),
    matroid_closure', adjoinSet_coe]
  exact (matroid K E).cRk_mono h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem relDegree_mono (h : L ≤ M) : (Port322.IntermediateField.relDegree K) L ≤ (Port322.IntermediateField.relDegree K) M :=
  relDegree_le (h.trans (le_sup_right.trans (le_acl _)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem relDegree_sup (K L : IntermediateField F E) :
    (Port322.IntermediateField.relDegree K) (K ⊔ L) = (Port322.IntermediateField.relDegree K) L :=
  le_antisymm (relDegree_le (le_acl _)) (relDegree_mono le_sup_right)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem relDegree_acl (K L : IntermediateField F E) :
    (Port322.IntermediateField.relDegree K) (Port322.IntermediateField.acl L) = (Port322.IntermediateField.relDegree K) L :=
  le_antisymm (relDegree_le (acl_mono le_sup_right)) (relDegree_mono (Port322.IntermediateField.le_acl L))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem relDegree_adjoinSet (K : IntermediateField F E) (s : Set E) :
    (Port322.IntermediateField.relDegree K) ((Port322.IntermediateField.adjoinSet K) s) = Algebra.trdeg K (adjoin K s) := by
  rw [relDegree_eq_cRk, trdeg_eq_cRk]; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem relDegree_top (K : IntermediateField F E) :
    (Port322.IntermediateField.relDegree K) ⊤ = Algebra.trdeg K E := by
  rw [relDegree_eq_cRk, ← matroid_cRank_eq, ← Matroid.cRk_ground,
    matroid_e, coe_top]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem relDegree_anti (h : K ≤ (Port322.IntermediateField.acl L)) : (Port322.IntermediateField.relDegree L) M ≤ (Port322.IntermediateField.relDegree K) M := by
  rw [relDegree_eq_cRk, relDegree_eq_cRk]
  exact Matroid.cRk_le_iff.mpr fun _ hs =>
    mk_le_cRk (ai_mono_base (ai_acl_iff.mpr (matroid_indep.mp hs.indep)) h)
      (fun i => hs.subset i.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem acl_relDegree (K L : IntermediateField F E) :
    (Port322.IntermediateField.relDegree (Port322.IntermediateField.acl K)) L = (Port322.IntermediateField.relDegree K) L :=
  le_antisymm (relDegree_anti ((Port322.IntermediateField.le_acl K).trans (le_acl _))) (relDegree_anti le_rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem relDegree_eq_zero : (Port322.IntermediateField.relDegree K) L = 0 ↔ L ≤ (Port322.IntermediateField.acl K) := by
  rw [relDegree, trdeg_eq_zero_iff, isAlgebraic_adjoin_iff_isAlgebraic]
  simp only [← mem_acl]
  exact forall₂_congr fun _ _ => .rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem relDegree_self (K : IntermediateField F E) : (Port322.IntermediateField.relDegree K) K = 0 :=
  relDegree_eq_zero.mpr (Port322.IntermediateField.le_acl K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bot_relDegree (L : IntermediateField F E) :
    relDegree ⊥ L = Algebra.trdeg F L := by
  rw [relDegree_eq_cRk, trdeg_eq_cRk]
  exact le_antisymm
    (Matroid.cRk_le_iff.mpr fun _ hs =>
      mk_le_cRk (ai_bot.mp (matroid_indep.mp hs.indep)) (fun i => hs.subset i.2))
    (Matroid.cRk_le_iff.mpr fun _ hs =>
      mk_le_cRk (ai_bot.mpr (matroid_indep.mp hs.indep)) (fun i => hs.subset i.2))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem relDegree_of_le (h : K ≤ L) :
    (Port322.IntermediateField.relDegree K) L = Algebra.trdeg K (extendScalars h) := by
  rw [relDegree_eq_cRk, trdeg_eq_cRk, coe_extendScalars]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem tower_aux (h : K ≤ L) :
    Algebra.trdeg F K + (Port322.IntermediateField.relDegree K) L = Algebra.trdeg F L := by
  have := (faithfulSMul_iff_algebraMap_injective K (extendScalars h)).mpr
    (algebraMap K (extendScalars h)).injective
  rw [relDegree_of_le h, trdeg_add_eq]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem relDegree_tower (h : K ≤ L) (h' : L ≤ M) :
    (Port322.IntermediateField.relDegree K) L + (Port322.IntermediateField.relDegree L) M = (Port322.IntermediateField.relDegree K) M := by
  rw [relDegree_of_le h, relDegree_of_le (h.trans h')]
  have hr : (Port322.IntermediateField.relDegree (extendScalars h)) (extendScalars (h.trans h')) = (Port322.IntermediateField.relDegree L) M := by
    rw [relDegree_eq_cRk, relDegree_eq_cRk, coe_extendScalars]
    rfl
  rw [← hr]
  exact tower_aux (show extendScalars h ≤ extendScalars (h.trans h') from h')
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem relDegree_add (K L M : IntermediateField F E) :
    (Port322.IntermediateField.relDegree K) L + (Port322.IntermediateField.relDegree (K ⊔ L)) M = (Port322.IntermediateField.relDegree K) (L ⊔ M) := by
  have := relDegree_tower (show K ≤ K ⊔ L from le_sup_left)
    (show K ⊔ L ≤ K ⊔ L ⊔ M from le_sup_left)
  rwa [relDegree_sup, relDegree_sup, sup_assoc, relDegree_sup] at this
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem relDegree_triangle (K L M : IntermediateField F E) :
    (Port322.IntermediateField.relDegree K) (L ⊔ M) ≤ (Port322.IntermediateField.relDegree K) L + (Port322.IntermediateField.relDegree L) M := by
  rw [← relDegree_add]
  exact add_le_add le_rfl (relDegree_anti (le_sup_right.trans (le_acl _)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem relDegree_sup_le (K L M : IntermediateField F E) :
    (Port322.IntermediateField.relDegree K) (L ⊔ M) ≤ (Port322.IntermediateField.relDegree K) L + (Port322.IntermediateField.relDegree K) M := by
  rw [← relDegree_add]
  exact add_le_add le_rfl (relDegree_anti (le_sup_left.trans (le_acl _)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem le_acl_of_relDegree_le (h : (Port322.IntermediateField.relDegree K) (L ⊔ M) ≤ (Port322.IntermediateField.relDegree K) L)
    (fin : (Port322.IntermediateField.relDegree K) L < ℵ₀) : M ≤ (Port322.IntermediateField.acl (K ⊔ L)) := by
  rw [← relDegree_add] at h
  rw [← relDegree_eq_zero]
  refine nonpos_iff_eq_zero.mp ((add_le_add_iff_of_lt_aleph0 fin).mp ?_)
  rwa [zero_add, add_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_ai_of_le_cRk (h : (Cardinal.mk I) ≤ (matroid F E).cRk s) :
    ∃ a : I → E, AlgebraicIndependent F a ∧ ∀ i, a i ∈ s := by
  obtain ⟨t, ht⟩ := (matroid F E).exists_isBasis s
  rw [← ht.cardinalMk_eq_cRk] at h
  obtain ⟨f⟩ := h
  exact ⟨_, (matroid_indep.mp ht.indep).comp f f.injective, fun i => ht.subset (f i).2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trdeg_adjoin_le (F : Type*) [Field F] [Algebra F E] (a : I → E) :
    Algebra.trdeg F (adjoin F (range a)) ≤ (Cardinal.mk I) := by
  rw [trdeg_adjoin_eq_cRk]
  exact ((matroid F E).cRk_le_cardinalMk _).trans mk_range_le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trdeg_adjoin_of_ai (h : AlgebraicIndependent F a) :
    Algebra.trdeg F (adjoin F (range a)) = (Cardinal.mk I) :=
  le_antisymm (trdeg_adjoin_le ..) (by
    rw [trdeg_adjoin_eq_cRk]; exact mk_le_cRk h (mem_range_self))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ai_of_le_trdeg [Finite I] (h : (Cardinal.mk I) ≤ Algebra.trdeg F (adjoin F (range a))) :
    AlgebraicIndependent F a := by
  rw [trdeg_adjoin_eq_cRk] at h
  obtain ⟨b, hb, hb'⟩ := exists_ai_of_le_cRk h
  choose f hf using hb'
  have he : a ∘ f = b := funext hf
  subst b
  have hi := hb.injective.of_comp
  exact (algebraicIndependent_equiv
    (Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩)).mp hb
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem le_relDegree_iff :
    (Cardinal.mk I) ≤ (Port322.IntermediateField.relDegree K) L ↔ ∃ a : I → E, AlgebraicIndependent K a ∧ ∀ i, a i ∈ L := by
  rw [relDegree_eq_cRk]
  exact ⟨exists_ai_of_le_cRk, fun ⟨_, h, hm⟩ => mk_le_cRk h hm⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem relDegree_adjoinSet_le (K : IntermediateField F E) (a : I → E) :
    (Port322.IntermediateField.relDegree K) ((Port322.IntermediateField.adjoinSet K) (range a)) ≤ (Cardinal.mk I) := by
  rw [relDegree_adjoinSet]
  exact trdeg_adjoin_le ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem relDegree_adjoinSet_of_ai (h : AlgebraicIndependent K a) :
    (Port322.IntermediateField.relDegree K) ((Port322.IntermediateField.adjoinSet K) (range a)) = (Cardinal.mk I) := by
  rw [relDegree_adjoinSet]
  exact trdeg_adjoin_of_ai h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ai_of_le_relDegree [Finite I] (h : (Cardinal.mk I) ≤ (Port322.IntermediateField.relDegree K) ((Port322.IntermediateField.adjoinSet K) (range a))) :
    AlgebraicIndependent K a := by
  rw [relDegree_adjoinSet] at h
  exact ai_of_le_trdeg h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mk_le_relDegree (ha : AlgebraicIndependent K a)
    (hr : ∀ i, a i ∈ (Port322.IntermediateField.acl (K ⊔ L))) : (Cardinal.mk I) ≤ (Port322.IntermediateField.relDegree K) L := by
  rw [← relDegree_sup, ← relDegree_acl]
  exact le_relDegree_iff.mpr ⟨a, ha, hr⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem relDegree_le_mk (h : L ≤ (Port322.IntermediateField.acl ((Port322.IntermediateField.adjoinSet K) (range a)))) : (Port322.IntermediateField.relDegree K) L ≤ (Cardinal.mk I) :=
  (relDegree_mono h).trans (by rw [relDegree_acl]; exact relDegree_adjoinSet_le ..)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem relDegree_of_basis (ha : AlgebraicIndependent K a)
    (hr : ∀ i, a i ∈ (Port322.IntermediateField.acl (K ⊔ L)))
    (hs : L ≤ (Port322.IntermediateField.acl ((Port322.IntermediateField.adjoinSet K) (range a)))) : (Port322.IntermediateField.relDegree K) L = (Cardinal.mk I) :=
  le_antisymm (relDegree_le_mk hs) (mk_le_relDegree ha hr)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_basis_subset (F : Type*) [Field F] [Algebra F E] (s : Set E) :
    ∃ t ⊆ s, AlgebraicIndependent F ((↑) : t → E) ∧ s ⊆ (Port322.IntermediateField.acl (adjoin F t)) := by
  obtain ⟨t, h⟩ := (matroid F E).exists_isBasis s
  refine ⟨t, h.subset, matroid_indep.mp h.indep, ?_⟩
  rw [← matroid_closure]
  exact h.subset_closure
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_basis_subset' (K : IntermediateField F E) (s : Set E) :
    ∃ t ⊆ s, AlgebraicIndependent K ((↑) : t → E) ∧ s ⊆ (Port322.IntermediateField.acl ((Port322.IntermediateField.adjoinSet K) t)) :=
  exists_basis_subset K s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_rel_basis (K L : IntermediateField F E) :
    ∃ (I : Type u) (a : I → E), AlgebraicIndependent K a ∧ (∀ i, a i ∈ L) ∧
      L ≤ (Port322.IntermediateField.acl ((Port322.IntermediateField.adjoinSet K) (range a))) ∧ (Port322.IntermediateField.relDegree K) L = (Cardinal.mk I) := by
  obtain ⟨t, ht, hi, hs⟩ := exists_basis_subset' K L
  have he : L ≤ (Port322.IntermediateField.acl ((Port322.IntermediateField.adjoinSet K) (range ((↑) : t → E)))) := by rw [Subtype.range_coe]; exact hs
  exact ⟨t, _, hi, fun x => ht x.2, he, relDegree_of_basis hi
    (fun x => (show L ≤ (Port322.IntermediateField.acl (K ⊔ L)) from le_sup_right.trans (le_acl _)) (ht x.2)) he⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tb_iff {J : Type*} {b : J → E} :
    IsTranscendenceBasis F b ↔ AlgebraicIndependent F b ∧ (Port322.IntermediateField.acl (adjoin F (range b))) = ⊤ := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic,
    ← isAlgebraic_adjoin_iff_top]
  refine and_congr_right fun _ => ?_
  rw [eq_top_iff]
  exact ⟨fun h x _ => mem_acl.mpr (h.1 x), fun h => ⟨fun _ => mem_acl.mp (h trivial)⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_tb_sum {J : Type*} {b : J → E} (h : AlgebraicIndependent F b) :
    ∃ s : Set E, IsTranscendenceBasis F (Sum.elim b ((↑) : s → E)) := by
  obtain ⟨s, _, hi, hs⟩ := exists_basis_subset' (adjoin F (range b)) univ
  refine ⟨s, tb_iff.mpr ⟨ai_sum_iff.mpr ⟨h, hi⟩, ?_⟩⟩
  rw [Set.Sum.elim_range, Subtype.range_coe, adjoin_union, ← adjoinSet_eq]
  exact top_unique hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem relDegree_map {B : Type u} [Field B] [Algebra F B]
    (f : E →ₐ[F] B) (K L : IntermediateField F E) :
    (Port322.IntermediateField.relDegree (K.map f)) (L.map f) = (Port322.IntermediateField.relDegree K) L := by
  obtain ⟨I, a, ha,hm,hs,hr⟩ := exists_rel_basis K L
  rw [hr]
  apply relDegree_of_basis ((ai_map_iff f).mpr ha)
  · intro i
    apply le_acl
    exact (show L.map f ≤ _ from le_sup_right) ⟨a i, hm i, rfl⟩
  rw [range_comp, ← map_adjoinSet]
  exact (map_mono f hs).trans (map_acl_le ..)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ai_replace_finite [Finite I] {b : I → E}
    (ha : AlgebraicIndependent F a)
    (h : ∀ i, IsAlgebraic (adjoin F (range b)) (a i)) :
    AlgebraicIndependent F b := by
  apply ai_of_le_trdeg
  rw [← bot_relDegree]
  apply mk_le_relDegree (ai_bot.mpr ha)
  rw [bot_sup_eq]
  exact fun i => mem_acl.mpr (h i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ai_replace_blocks {b : I → E}
    (ha : AlgebraicIndependent F a)
    (h : ∀ s : Set I, s.Finite → ∃ t, s ⊆ t ∧ t.Finite ∧
      ∀ i ∈ t, IsAlgebraic (adjoin F (b '' t)) (a i)) :
    AlgebraicIndependent F b := by
  refine algebraicIndependent_of_finite_type fun s hs => ?_
  obtain ⟨t, ht, hf, hm⟩ := h s hs
  have := hf.to_subtype
  have hb : AlgebraicIndependent F (fun i : t => b i) :=
    ai_replace_finite (ha.comp ((↑) : t → I) Subtype.val_injective) (by
      rw [← image_eq_range]; exact fun i => hm i i.2)
  exact hb.comp (Set.inclusion ht) (Set.inclusion_injective ht)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ai_replace_singletons {b : I → E}
    (ha : AlgebraicIndependent F a)
    (h : ∀ i, IsAlgebraic F⟮b i⟯ (a i)) :
    AlgebraicIndependent F b :=
  ai_replace_blocks ha fun s hs => ⟨s, subset_rfl, hs, fun i hi =>
    isAlgebraic_mono_base (h i) (adjoin.mono _ _ _ (singleton_subset_iff.mpr (mem_image_of_mem _ hi)))⟩
end IntermediateField
end
end
end Source510
section Source511
noncomputable section
namespace OAI.NumberTheory.Transcendence.FieldDerivation
section
variable {F K E : Type*} [Field F] [Field K] [Field E]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def prolong [Algebra F K] [Algebra K E] (D : Derivation F K K) :
    K →+* TrivSqZeroExt E E where
  toFun x := (algebraMap K E x, algebraMap K E (D x))
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by
    simp only [map_add]
    rfl
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul (algebraMap K E) x y
    · change algebraMap K E (D (x * y)) =
        algebraMap K E x * algebraMap K E (D y) + algebraMap K E (D x) * algebraMap K E y
      simp [Derivation.leibniz, smul_eq_mul, mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private def extract [Algebra F E] (f : E →+* TrivSqZeroExt E E) (fst : ∀ x, (f x).fst = x)
    (zero : ∀ a : F, (f (algebraMap F E a)).snd = 0) : Derivation F E E where
  toFun x := (f x).snd
  map_add' x y := by simp
  map_smul' c x := by simp [Algebra.smul_def, TrivSqZeroExt.snd_mul, fst, zero]
  map_one_eq_zero' := by change (f 1).snd = 0; simp
  leibniz' x y := by
    change (f (x * y)).snd = x • (f y).snd + y • (f x).snd
    simp [TrivSqZeroExt.snd_mul, fst, smul_eq_mul, mul_comm]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem smooth (K E : Type*) [Field K] [Field E] [Algebra K E] [CharZero E] :
    Algebra.FormallySmooth K E := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' K E
  have := hx.isAlgebraic_field
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hx.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem section_of_smooth {A E : Type*} [CommRing A] [Field E] [Algebra A E]
    [Algebra.FormallySmooth A E] (q : A →+* TrivSqZeroExt E E)
    (hq : ∀ a, (q a).fst = algebraMap A E a) :
    ∃ f : E →+* TrivSqZeroExt E E, (∀ a, (f a).fst = a) ∧
      ∀ a : A, f (algebraMap A E a) = q a := by
  let : Algebra A (TrivSqZeroExt E E) := q.toAlgebra
  let π : TrivSqZeroExt E E →ₐ[A] E :=
    { (TrivSqZeroExt.fstHom E E E).toRingHom with commutes' := hq }
  have ep : Function.Surjective π := fun x => ⟨(x, 0), rfl⟩
  have hn : IsNilpotent (RingHom.ker π) := ⟨2, TrivSqZeroExt.kerIdeal_sq E E⟩
  let f := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A E) π ep hn
  exact ⟨f.toRingHom, Algebra.FormallySmooth.liftOfSurjective_apply _ π ep hn, f.commutes⟩
open scoped IntermediateField.algebraAdjoinAdjoin in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem lift_independent {K E : Type*} [Field K] [Field E] [Algebra K E] [CharZero E]
    {ι : Type*} {x : ι → E} (hx : AlgebraicIndependent K x) (v : ι → E)
    (d : K →+* TrivSqZeroExt E E) (hd : ∀ a, (d a).fst = algebraMap K E a) :
    ∃ f : E →+* TrivSqZeroExt E E, (∀ a, (f a).fst = a) ∧
      (∀ a : K, f (algebraMap K E a) = d a) ∧ ∀ i, (f (x i)).snd = v i := by
  let A := Algebra.adjoin K (Set.range x)
  let L := IntermediateField.adjoin K (Set.range x)
  have : Algebra.FormallySmooth A L := .of_isLocalization (nonZeroDivisors A)
  have : Algebra.FormallySmooth L E := smooth L E
  have : Algebra.FormallySmooth A E := .comp A L E
  let y : ι → TrivSqZeroExt E E := fun i => (x i, v i)
  let φ := MvPolynomial.eval₂Hom d y
  have hC (r : K) : φ (MvPolynomial.C r) = d r := MvPolynomial.eval₂Hom_C d y r
  have hX (i : ι) : φ (MvPolynomial.X i) = y i := MvPolynomial.eval₂Hom_X' d y i
  let π := (TrivSqZeroExt.fstHom E E E).toRingHom
  have hh : π.comp φ = (MvPolynomial.aeval x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simpa [hC, π] using hd a
    · intro i
      simp [hX, π, y]
      rfl
  let q : A →+* TrivSqZeroExt E E := φ.comp hx.aevalEquiv.symm.toRingHom
  have eval (p : MvPolynomial ι K) : q (hx.aevalEquiv p) = φ p := by
    change φ (hx.aevalEquiv.symm (hx.aevalEquiv p)) = _
    rw [AlgEquiv.symm_apply_apply]
  have hq (a : A) : (q a).fst = algebraMap A E a := by
    obtain ⟨p, rfl⟩ := hx.aevalEquiv.surjective a
    rw [eval, hx.algebraMap_aevalEquiv]
    exact DFunLike.congr_fun hh p
  obtain ⟨f, hf, hf'⟩ := section_of_smooth q hq
  have hp (p : MvPolynomial ι K) : f (MvPolynomial.aeval x p) = φ p := by
    rw [← hx.algebraMap_aevalEquiv, hf', eval]
  refine ⟨f, hf, ?_, ?_⟩
  · intro a
    simpa [hC] using hp (MvPolynomial.C a)
  · intro i
    simpa [hX, y] using congrArg TrivSqZeroExt.snd (hp (MvPolynomial.X i))
section
variable {F K E : Type*} [Field F] [Field K] [Field E] [Algebra K E] [CharZero E]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem extend_derivation [Algebra F K] [Algebra F E] [IsScalarTower F K E]
    {ι : Type*} {x : ι → E} (h : AlgebraicIndependent K x) (D : Derivation F K K) (v : ι → E) :
    ∃ D' : Derivation F E E, (∀ a, D' (algebraMap K E a) = algebraMap K E (D a)) ∧
      ∀ i, D' (x i) = v i := by
  obtain ⟨f, hf, hc, hi⟩ := lift_independent h v (prolong D) (fun _ => rfl)
  have extend (x : K) : (f (algebraMap K E x)).snd = algebraMap K E (D x) := by rw [hc]; rfl
  have hz (a : F) : (f (algebraMap F E a)).snd = 0 := by
    rw [IsScalarTower.algebraMap_apply F K E, extend, D.map_algebraMap, map_zero]
  exact ⟨extract f hf hz, extend, hi⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem derivation_of_independent {ι : Type*} {x : ι → E}
    (hx : AlgebraicIndependent K x) (v : ι → E) :
    ∃ D : Derivation K E E, ∀ i, D (x i) = v i := by
  obtain ⟨D, _, h⟩ := extend_derivation hx (0 : Derivation K K K) v
  exact ⟨D, h⟩
variable {y : E}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem deriv_zero_of_isAlgebraic (D : Derivation K E E) (h : IsAlgebraic K y) :
    D y = 0 := by
  have : CharZero K := CharZero.of_module E
  have hsep := (minpoly.irreducible h.isIntegral).separable
  have hp := D.map_aeval (minpoly K y) y
  rw [minpoly.aeval, map_zero, smul_eq_mul] at hp
  exact (mul_eq_zero.mp hp.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval ..))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isAlgebraic_iff_deriv_zero : IsAlgebraic K y ↔ ∀ D : Derivation K E E, D y = 0 := by
  refine ⟨fun h D => deriv_zero_of_isAlgebraic D h, fun h => ?_⟩
  by_contra hy
  have hyt : AlgebraicIndependent K (fun _ : Unit => y) :=
    algebraicIndependent_unique_type_iff.mpr hy
  obtain ⟨D, hD⟩ := derivation_of_independent hyt (fun _ => 1)
  exact zero_ne_one ((h D).symm.trans (hD ()))
open IntermediateField
variable {s : Set E} {D D' : Derivation K E E}
omit [CharZero E] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem deriv_zero_adjoin (h : ∀ x ∈ s, D x = 0) (hy : y ∈ adjoin K s) :
    D y = 0 := by
  induction hy using adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap x => exact D.map_algebraMap x
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [D.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  | inv x _ hx => rw [D.leibniz_inv, hx, smul_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem deriv_zero_of_isAlgebraic_adjoin
    (hy : IsAlgebraic (adjoin K s) y) (h : ∀ x ∈ s, D x = 0) : D y = 0 := by
  let d : Derivation (adjoin K s) E E := {
    toFun := D
    map_add' := map_add D
    map_smul' := by
      intro a x
      change D (a.val * x) = a.val * D x
      rw [D.leibniz, deriv_zero_adjoin h a.property, smul_zero, add_zero, smul_eq_mul]
    map_one_eq_zero' := D.map_one_eq_zero
    leibniz' := D.leibniz }
  exact deriv_zero_of_isAlgebraic d hy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem deriv_eq_of_isAlgebraic_adjoin
    (hy : IsAlgebraic (adjoin K s) y) (h : ∀ x ∈ s, D x = D' x) : D y = D' y := by
  rw [← sub_eq_zero, ← Derivation.sub_apply]
  exact deriv_zero_of_isAlgebraic_adjoin hy fun x hx =>
    by rw [Derivation.sub_apply, sub_eq_zero, h x hx]
open scoped IntermediateField.algebraAdjoinAdjoin in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem algebraicIndependent_iff_deriv {ι : Type*} {x : ι → E} :
    AlgebraicIndependent K x ↔
      ∀ v : ι → E, ∃ D : Derivation K E E, ∀ i, D (x i) = v i := by
  refine ⟨derivation_of_independent, fun h => ?_⟩
  classical
  apply algebraicIndependent_of_finite_type' (algebraMap K E).injective
  intro t _ _ i hi halg
  obtain ⟨D, hD⟩ := h fun j => if j ∈ t then 0 else 1
  have hne : D (x i) ≠ 0 := by rw [hD, ite_eq_right hi]; exact one_ne_zero
  let s := x '' t
  have his : IsAlgebraic (adjoin K s) (x i) :=
    halg.extendScalars (IsFractionRing.injective (Algebra.adjoin K s) (adjoin K s))
  apply hne
  apply deriv_zero_of_isAlgebraic_adjoin his
  rintro _ ⟨j, hj, rfl⟩
  rw [hD, ite_eq_left hj]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem deriv_intertwine_of_isAlgebraic_adjoin
    {L : Type*} [Field L] [Algebra K L] {D₂ : Derivation K L L}
    (e : E ≃ₐ[K] L)
    (hy : IsAlgebraic (adjoin K s) y)
    (h : ∀ x ∈ s, e (D x) = D₂ (e x)) : e (D y) = D₂ (e y) := by
  let d : Derivation K E E := {
    toFun x := e.symm (D₂ (e x))
    map_add' := by intros; simp
    map_smul' := by intros; simp
    map_one_eq_zero' := by change e.symm (D₂ (e 1)) = 0; simp
    leibniz' := by
      intro a b
      change e.symm (D₂ (e _)) = a * e.symm (D₂ (e b)) + b * e.symm (D₂ (e a))
      simp [D₂.leibniz, smul_eq_mul] }
  apply e.symm.injective
  rw [e.symm_apply_apply]
  exact deriv_eq_of_isAlgebraic_adjoin (D' := d) hy fun x hx =>
    show D x = e.symm (D₂ (e x)) by rw [← h x hx, e.symm_apply_apply]
end
end OAI.NumberTheory.Transcendence.FieldDerivation
end
end Source511
section Source512
section
noncomputable section
universe u
namespace OAI.NumberTheory.Transcendence.Fields
open IntermediateField Port322.IntermediateField Set KaehlerDifferential Module
variable {F : Type*} {E : Type u} [Field F] [Field E] {ι : Type*}
section Dual
variable {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {x : ι → V}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_linearMap (h : LinearIndependent F x) (y : ι → W) :
    ∃ f : V →ₗ[F] W, ∀ i, f (x i) = y i := by
  obtain ⟨f, hf⟩ := ((Basis.span h).constr F y).exists_extend
  refine ⟨f, fun i => ?_⟩
  have e := (DFunLike.congr_fun hf (Basis.span h i)).trans ((Basis.span h).constr_basis F y i)
  rw [Basis.span_apply] at e
  exact e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem li_iff_dual :
    LinearIndependent F x ↔ ∀ y : ι → F, ∃ f : V →ₗ[F] F, ∀ i, f (x i) = y i := by
  classical
  refine ⟨exists_linearMap, fun h => ?_⟩
  choose f hf using fun i => h (fun j => if i = j then 1 else 0)
  exact .of_pairwise_dual_eq_zero_one x f (fun i j hij => (hf i j).trans (ite_eq_right hij))
    (fun i => (hf i i).trans (ite_eq_left rfl))
end Dual
variable [Algebra F E]
  {s t : Set E} {x : E} {a : ι → E} {K L M : IntermediateField F E}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def dSpan (F : Type*) [Field F] [Algebra F E] (s : Set E) : Submodule E Ω[E⁄F] :=
  Submodule.span E (D F E '' s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dSpan_mono (h : s ⊆ t) : dSpan F s ≤ dSpan F t :=
  Submodule.span_mono (image_mono h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dSpan_le {S : Submodule E Ω[E⁄F]} : dSpan F s ≤ S ↔ ∀ x ∈ s, D F E x ∈ S := by
  rw [dSpan, Submodule.span_le, image_subset_iff]; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem D_mem_dSpan (hx : x ∈ s) : D F E x ∈ dSpan F s :=
  dSpan_le.mp le_rfl x hx
section
variable (F s t a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dSpan_empty : dSpan F (∅ : Set E) = ⊥ := by simp [dSpan]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dSpan_univ : dSpan F (univ : Set E) = ⊤ := by
  simp [dSpan, span_range_derivation]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dSpan_range : dSpan F (range a) = Submodule.span E (range (D F E ∘ a)) := by
  rw [dSpan, range_comp]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dSpan_union : dSpan F (s ∪ t) = dSpan F s ⊔ dSpan F t := by
  simp [dSpan, image_union, Submodule.span_union]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem le_ker_lift {V : Type*} [AddCommGroup V] [Module F V] [Module E V]
    [IsScalarTower F E V] {d : Derivation F E V} :
    dSpan F s ≤ LinearMap.ker d.liftKaehlerDifferential ↔ ∀ x ∈ s, d x = 0 := by
  simp only [dSpan_le, LinearMap.mem_ker, Derivation.liftKaehlerDifferential_comp_D]
variable [CharZero E]
open FieldDerivation in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ai_iff_li_differential :
    AlgebraicIndependent F a ↔ LinearIndependent E (D F E ∘ a) := by
  rw [algebraicIndependent_iff_deriv, li_iff_dual]
  refine forall_congr' fun y => ⟨fun ⟨d, h⟩ => ?_, fun ⟨f, h⟩ => ?_⟩
  · exact ⟨d.liftKaehlerDifferential,
      fun i => (d.liftKaehlerDifferential_comp_D (a i)).trans (h i)⟩
  exact ⟨f.compDer (D F E), h⟩
open FieldDerivation in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_dSpan : D F E x ∈ dSpan F s ↔ x ∈ (Port322.IntermediateField.acl (adjoin F s)) := by
  rw [mem_acl]
  constructor
  · intro hx
    refine isAlgebraic_iff_deriv_zero.mpr fun d => ?_
    have h : ∀ y ∈ s, (d.restrictScalars F) y = 0 := fun y hy =>
      d.map_algebraMap ⟨y, subset_adjoin F s hy⟩
    have := le_ker_lift.mpr h hx
    rw [LinearMap.mem_ker, Derivation.liftKaehlerDifferential_comp_D] at this
    exact this
  · intro hx
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp fun f hf => ?_
    exact deriv_zero_of_isAlgebraic_adjoin (D := f.compDer (D F E)) hx
      (fun _ hy => (Submodule.mem_dualAnnihilator _).mp hf _ (D_mem_dSpan hy))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem D_eq_zero : D F E x = 0 ↔ IsAlgebraic F x := by
  rw [← Submodule.mem_bot E, ← dSpan_empty, mem_dSpan, adjoin_empty, acl_bot,
    mem_algebraicClosure_iff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_dSpan_field : D F E x ∈ dSpan F (K : Set E) ↔ x ∈ (Port322.IntermediateField.acl K) := by
  rw [mem_dSpan, adjoin_self]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dSpan_le_iff : dSpan F s ≤ dSpan F t ↔ s ⊆ (Port322.IntermediateField.acl (adjoin F t)) := by
  rw [dSpan_le]
  simp only [mem_dSpan]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dSpan_field_le : dSpan F (K : Set E) ≤ dSpan F (L : Set E) ↔ K ≤ (Port322.IntermediateField.acl L) := by
  rw [dSpan_le_iff, adjoin_self]; rfl
section
variable (F s K L)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dSpan_adjoin : dSpan F (adjoin F s : Set E) = dSpan F s :=
  le_antisymm (dSpan_le_iff.mpr (le_acl _)) (dSpan_mono (subset_adjoin ..))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dSpan_sup :
    dSpan F (↑(K ⊔ L)) = dSpan F (K : Set E) ⊔ dSpan F (L : Set E) := by
  rw [← dSpan_union, ← dSpan_adjoin F (_ ∪ _), adjoin_union, adjoin_self, adjoin_self]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dSpan_adjoinSet :
    dSpan F ((Port322.IntermediateField.adjoinSet K) s : Set E) = dSpan F (K : Set E) ⊔ dSpan F s := by
  rw [adjoinSet_eq, dSpan_sup, dSpan_adjoin]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dSpan_acl : dSpan F ((Port322.IntermediateField.acl K) : Set E) = dSpan F (K : Set E) :=
  le_antisymm (dSpan_field_le.mpr le_rfl) (dSpan_mono (Port322.IntermediateField.le_acl K))
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dSpan_eq_top : dSpan F s = ⊤ ↔ (Port322.IntermediateField.acl (adjoin F s)) = ⊤ := by
  rw [eq_top_iff, eq_top_iff, ← dSpan_univ, dSpan_le_iff]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tb_iff_li_span :
    IsTranscendenceBasis F a ↔ LinearIndependent E (D F E ∘ a) ∧
      Submodule.span E (range (D F E ∘ a)) = ⊤ := by
  rw [tb_iff, ai_iff_li_differential, ← dSpan_range, dSpan_eq_top]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def kaehlerBasis (ha : IsTranscendenceBasis F a) : Basis ι E Ω[E⁄F] :=
  Basis.mk (tb_iff_li_span.mp ha).1 (tb_iff_li_span.mp ha).2.ge
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kaehlerBasis_apply (ha : IsTranscendenceBasis F a) (i : ι) :
    kaehlerBasis ha i = D F E (a i) :=
  Basis.mk_apply ..
variable (F E) in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rank_kaehler : Module.rank E Ω[E⁄F] = Algebra.trdeg F E := by
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis F E
  rw [← ht.cardinalMk_eq_trdeg]
  exact Cardinal.lift_injective (kaehlerBasis ht).mk_eq_rank.symm
variable (F s) in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rank_dSpan : Module.rank E (dSpan F s) = Algebra.trdeg F (adjoin F s) := by
  rw [trdeg_adjoin_eq_cRk]
  obtain ⟨t, ht⟩ := (AlgebraicIndependent.matroid F E).exists_isBasis s
  have he : dSpan F s = dSpan F (range ((↑) : t → E)) := by
    rw [Subtype.range_coe]
    refine le_antisymm ?_ (dSpan_mono ht.subset)
    rw [dSpan_le_iff, ← matroid_closure]
    exact ht.subset_closure
  rw [he, dSpan_range, ← ht.cardinalMk_eq_cRk]
  exact Cardinal.lift_injective (Basis.span (ai_iff_li_differential.mp
    (matroid_indep.mp ht.indep))).mk_eq_rank.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem relDegree_eq_rank (K L : IntermediateField F E) :
    (Port322.IntermediateField.relDegree K) L = Module.rank E (dSpan K (L : Set E)) :=
  (rank_dSpan ..).symm
section
omit [CharZero E]
variable (K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev dProj : Ω[E⁄F] →ₗ[E] Ω[E⁄K] := KaehlerDifferential.map F K E E
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dProj_D (x : E) : dProj K (D F E x) = D K E x :=
  map_D F K E E x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dProj_surjective : Function.Surjective (dProj K) :=
  KaehlerDifferential.map_surjective F K E
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ker_dProj : LinearMap.ker (dProj K) = dSpan F (K : Set E) := by
  refine le_antisymm ?_ (dSpan_le.mpr fun x hx => ?_)
  · have h : (⊤ : Submodule K Ω[K⁄F]) ≤
        ((dSpan F (K : Set E)).restrictScalars K).comap (KaehlerDifferential.map F F K E) := by
      rw [← span_range_derivation, Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      erw [SetLike.mem_coe, Submodule.mem_comap, KaehlerDifferential.map_D]
      exact D_mem_dSpan (x := (x : E)) (s := (K : Set E)) x.2
    rw [dProj, ← range_mapBaseChange]
    rintro _ ⟨x, rfl⟩
    induction x with
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul x y => rw [mapBaseChange_tmul]; exact Submodule.smul_mem _ _ (@h y trivial)
  rw [LinearMap.mem_ker, dProj_D]
  exact (D K E).map_algebraMap ⟨x, hx⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_dSpan (s : Set E) : (dSpan F s).map (dProj K) = dSpan K s := by
  rw [dSpan, dSpan, Submodule.map_span, image_image]
  simp only [dProj_D]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem comap_dSpan (s : Set E) :
    (dSpan K s).comap (dProj K) = dSpan F s ⊔ dSpan F (K : Set E) := by
  rw [← map_dSpan, Submodule.comap_map_eq, ker_dProj]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem li_dProj_iff {v : ι → Ω[E⁄F]} :
    LinearIndependent E (dProj K ∘ v) ↔ LinearIndependent E v ∧
      Disjoint (Submodule.span E (range v)) (dSpan F (K : Set E)) := by
  rw [← ker_dProj]
  exact ⟨fun h => ⟨h.of_comp _, Submodule.range_ker_disjoint h⟩,
    fun ⟨hi, hd⟩ => hi.map hd⟩
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ai_field_iff :
    AlgebraicIndependent K a ↔ AlgebraicIndependent F a ∧
      Disjoint (dSpan F (range a)) (dSpan F (K : Set E)) := by
  have he : D K E ∘ a = dProj K ∘ (D F E ∘ a) :=
    funext fun i => (dProj_D K (a i)).symm
  rw [ai_iff_li_differential, ai_iff_li_differential, he, li_dProj_iff, dSpan_range]
variable {V : Type*} [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem deriv_ext (ha : IsTranscendenceBasis F a)
    {d d' : Derivation F E V} (h : ∀ i, d (a i) = d' (a i)) : d = d' := by
  have he : d.liftKaehlerDifferential = d'.liftKaehlerDifferential := by
    apply (kaehlerBasis ha).ext
    simpa only [kaehlerBasis_apply, Derivation.liftKaehlerDifferential_comp_D]
  exact Derivation.ext fun x => by
    rw [← d.liftKaehlerDifferential_comp_D x, he, Derivation.liftKaehlerDifferential_comp_D]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_derivation (ha : AlgebraicIndependent F a) (y : ι → V) :
    ∃ d : Derivation F E V, ∀ i, d (a i) = y i := by
  obtain ⟨g, hg⟩ := exists_linearMap (ai_iff_li_differential.mp ha) y
  exact ⟨g.compDer (D F E), hg⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem extend_derivation {A : Type*} [Field A] [Algebra F A] [Algebra A E] [Module A V]
    [IsScalarTower F A E] [IsScalarTower F A V] [IsScalarTower A E V]
    (d : Derivation F A V) :
    ∃ d' : Derivation F E V, d'.compAlgebraMap A = d := by
  have : CharZero A := CharZero.of_module E
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F A
  obtain ⟨d', h⟩ := exists_derivation (hs.1.map' (IsScalarTower.toAlgHom F A E).injective)
    (fun i => d i)
  exact ⟨d', deriv_ext hs h⟩
end OAI.NumberTheory.Transcendence.Fields
end
end
end Source512
section Source515
section
noncomputable section
open Function Set IntermediateField Port322.IntermediateField Cardinal
universe u v
namespace OAI.NumberTheory.Transcendence.Fields
variable {F : Type*} {E : Type u} {D : Type v} [Field F] [Field E] [Field D]
  [Algebra F E] [Algebra F D]
  {I : Type*} {a : I → E} {b : I → D}
  {K : IntermediateField F E}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_adjoin_equiv (ha : AlgebraicIndependent F a)
    (hb : AlgebraicIndependent F b) :
    ∃ e : adjoin F (range a) ≃ₐ[F] adjoin F (range b),
      ∀ i, (e ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩ : D) = b i := by
  refine ⟨ha.aevalEquivField.symm.trans hb.aevalEquivField, fun i => ?_⟩
  let p : MvPolynomial I F := MvPolynomial.X i
  have h : ha.aevalEquivField (algebraMap _ _ p) =
      ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩ :=
    Subtype.ext (by rw [ha.aevalEquivField_algebraMap_apply_coe]; exact MvPolynomial.aeval_X ..)
  rw [← h, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
    hb.aevalEquivField_algebraMap_apply_coe]
  exact MvPolynomial.aeval_X ..
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_algHom_tb [IsAlgClosed D] (ha : IsTranscendenceBasis F a)
    (hb : AlgebraicIndependent F b) :
    ∃ f : E →ₐ[F] D, ∀ i, f (a i) = b i := by
  obtain ⟨e, he⟩ := exists_adjoin_equiv ha.1 hb
  have := ha.isAlgebraic_field
  obtain ⟨f, hf⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := E)
    ((adjoin F (range b)).val.comp e.toAlgHom)
  refine ⟨f, fun i => ?_⟩
  have h := DFunLike.congr_fun hf ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩
  exact h.trans (he i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_equiv_tb [IsAlgClosed E] [IsAlgClosed D] (ha : IsTranscendenceBasis F a)
    (hb : IsTranscendenceBasis F b) :
    ∃ e : E ≃ₐ[F] D, ∀ i, e (a i) = b i := by
  obtain ⟨f, hf⟩ := exists_algHom_tb ha hb.1
  have : IsAlgClosed f.fieldRange := isAlgClosed_transfer f.equivFieldRange.toRingEquiv
  have hr : adjoin F (range b) ≤ f.fieldRange :=
    adjoin_le_iff.mpr (range_subset_iff.mpr fun i => ⟨_, hf i⟩)
  replace hr := acl_mono hr
  rw [(tb_iff.mp hb).2, acl_eq_self] at hr
  have hs : Surjective f := fun y => hr (show y ∈ (⊤ : IntermediateField F D) from trivial)
  exact ⟨AlgEquiv.ofBijective f ⟨f.injective, hs⟩, hf⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem equiv_trdeg [IsAlgClosed E] [IsAlgClosed D]
    (h : Cardinal.lift.{v} (Algebra.trdeg F E) = Cardinal.lift.{u} (Algebra.trdeg F D)) :
    Nonempty (E ≃ₐ[F] D) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F E
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis F D
  rw [← hs.cardinalMk_eq_trdeg, ← ht.cardinalMk_eq_trdeg] at h
  obtain ⟨e⟩ := Cardinal.lift_mk_eq'.mp h
  obtain ⟨f, _⟩ := exists_equiv_tb hs ((isTranscendenceBasis_equiv e).mpr ht)
  exact ⟨f⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem algHom_trdeg [IsAlgClosed D]
    (h : Cardinal.lift.{v} (Algebra.trdeg F E) ≤ Cardinal.lift.{u} (Algebra.trdeg F D)) :
    Nonempty (E →ₐ[F] D) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F E
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis F D
  rw [← hs.cardinalMk_eq_trdeg, ← ht.cardinalMk_eq_trdeg] at h
  obtain ⟨e⟩ := Cardinal.lift_mk_le'.mp h
  obtain ⟨f, _⟩ := exists_algHom_tb hs (ht.1.comp e e.injective)
  exact ⟨f⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem cancel_small {x y z t : Cardinal.{u}} (h₁ : x + y = t) (h₂ : x + z = t)
    (h : x < ℵ₀ ∨ x < t) : y = z := by
  rcases lt_or_ge x ℵ₀ with hf | hi
  · rw [add_comm] at h₁ h₂
    exact (add_le_add_iff_of_lt_aleph0 hf |>.mp (h₁.trans h₂.symm).le).antisymm
      (add_le_add_iff_of_lt_aleph0 hf |>.mp (h₂.trans h₁.symm).le)
  have hx := h.resolve_left hi.not_gt
  have hi' := hi.trans hx.le
  have eq {w : Cardinal} (hw : x + w = t) : w = t :=
    (le_add_self.trans_eq hw).antisymm (not_lt.mp fun hw' =>
      (add_lt_of_lt hi' hx hw').ne hw)
  exact (eq h₁).trans (eq h₂).symm
variable [IsAlgClosed E]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_extend_equiv {B : Type u} [Field B] [Algebra F B] [IsAlgClosed B]
    (f : K →ₐ[F] B)
    (h : Algebra.trdeg F K < ℵ₀ ∨ Algebra.trdeg F K < Algebra.trdeg F E)
    (he : Algebra.trdeg F E = Algebra.trdeg F B) :
    ∃ σ : E ≃ₐ[F] B, ∀ x : K, σ x = f x := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower F K B := .of_algebraMap_eq (fun x => (f.commutes x).symm)
  have hd : Algebra.trdeg K E = Algebra.trdeg K B :=
    cancel_small (trdeg_add_eq F K) ((trdeg_add_eq F K).trans he.symm) h
  obtain ⟨e⟩ : Nonempty (E ≃ₐ[K] B) := equiv_trdeg (by simpa)
  exact ⟨e.restrictScalars F, fun x => e.commutes x⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_extend (f : K →ₐ[F] E)
    (h : Algebra.trdeg F K < ℵ₀ ∨ Algebra.trdeg F K < Algebra.trdeg F E) :
    ∃ σ : E ≃ₐ[F] E, ∀ x : K, σ x = f x :=
  exists_extend_equiv f h rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_extend_adjoin {s : Set E} (h : s.Finite) (f : adjoin F s →ₐ[F] E) :
    ∃ σ : E ≃ₐ[F] E, ∀ x : adjoin F s, σ x = f x := by
  apply exists_extend f
  left
  rw [trdeg_adjoin_eq_cRk]
  exact (Matroid.cRk_le_cardinalMk _ _).trans_lt (mk_lt_aleph0_iff.mpr h.to_subtype)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_auto_ai [Finite I] {a' : I → E}
    (ha : AlgebraicIndependent F a) (ha' : AlgebraicIndependent F a') :
    ∃ σ : E ≃ₐ[F] E, ∀ i, σ (a i) = a' i := by
  obtain ⟨e, he⟩ := exists_adjoin_equiv ha ha'
  obtain ⟨σ, hσ⟩ := exists_extend_adjoin (finite_range a)
    ((adjoin F (range a')).val.comp e.toAlgHom)
  exact ⟨σ, fun i => (hσ ⟨a i, subset_adjoin _ _ (mem_range_self _)⟩).trans (he i)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_auto_transcendental {x y : E} (hx : Transcendental F x)
    (hy : Transcendental F y) :
    ∃ σ : E ≃ₐ[F] E, σ x = y := by
  obtain ⟨σ, hσ⟩ := exists_auto_ai (algebraicIndependent_iff_transcendental.mpr hx)
    (algebraicIndependent_iff_transcendental.mpr hy)
  exact ⟨σ, hσ 0⟩
variable (F)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fixed_iff [CharZero F] (x : E) :
    (∀ σ : E ≃ₐ[F] E, σ x = x) ↔ x ∈ (⊥ : IntermediateField F E) := by
  refine ⟨fun h => ?_, ?_⟩
  · have ha : IsAlgebraic F x := by
      by_contra hx
      have hy : Transcendental F (x + 1) :=
        fun h' => hx (by simpa using h'.sub isAlgebraic_one)
      obtain ⟨σ, hσ⟩ := exists_auto_transcendental hx hy
      have := hσ.symm.trans (h σ)
      simp at this
    have huniq (f : F⟮x⟯ →ₐ[F] E) : f = F⟮x⟯.val := by
      obtain ⟨σ, hσ⟩ := exists_extend_adjoin (finite_singleton x) f
      apply adjoin_algHom_ext
      intro y hy
      obtain rfl : y = x := hy
      exact (hσ ⟨y, mem_adjoin_simple_self _ _⟩).symm.trans (h σ)
    have : Unique (F⟮x⟯ →ₐ[F] E) := ⟨⟨_⟩, huniq⟩
    have he : F⟮x⟯ = ⊥ := by
      rw [← IntermediateField.finrank_eq_one_iff, adjoin.finrank ha.isIntegral,
        ← card_algHom_adjoin_integral (K := E) F ha.isIntegral
          (minpoly.irreducible ha.isIntegral).separable (IsAlgClosed.splits _)]
      exact Nat.card_unique
    exact he ▸ mem_adjoin_simple_self F x
  · rintro ⟨y, rfl⟩ σ
    exact σ.commutes y
variable {F}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fixed_iff_mem [CharZero E] (K : IntermediateField F E) (x : E) :
    (∀ σ : E ≃ₐ[K] E, σ x = x) ↔ x ∈ K := by
  rw [fixed_iff]
  exact ⟨fun ⟨y,hy⟩ => hy ▸ y.2, fun h => ⟨⟨x,h⟩,rfl⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_auto_eqOn (f : E →ₐ[F] E) {s : Set E} (h : s.Finite) :
    ∃ σ : E ≃ₐ[F] E, EqOn σ f s := by
  obtain ⟨σ, hσ⟩ := exists_extend_adjoin h (f.comp (adjoin F s).val)
  exact ⟨σ, fun _ hx => hσ ⟨_, subset_adjoin _ _ hx⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem isAlgebraic_of_countable_orbit [Uncountable E] (x : E)
    (h : (range fun σ : E ≃ₐ[F] E => σ x).Countable) :
    IsAlgebraic F x := by
  by_contra hx
  let s := range fun σ : E ≃ₐ[F] E => σ x
  have hcover : Set.univ ⊆ s ∪ ((· - x) '' s) := by
    intro y _
    by_cases hy : IsAlgebraic F y
    · right
      exact ⟨y + x, exists_auto_transcendental hx
        (fun ha => hx (by simpa using ha.sub hy)), add_sub_cancel_right ..⟩
    · left
      exact exists_auto_transcendental hx hy
  exact not_countable_univ ((h.union (h.image _)).mono hcover)
end OAI.NumberTheory.Transcendence.Fields
end
end
end Source515
section Source532
section
namespace OAI.NumberTheory.Vojta.Geometry
namespace Dlog
variable {K κ : Type} [Field K] [Field κ] {O : ValuationSubring K}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure OrderMap (O : ValuationSubring K) (ord : K → κ) : Prop where
  vanishes : ∀ x, x ∈ O → x⁻¹ ∈ O → ord x = 0
  mul : ∀ x y : K, x ≠ 0 → y ≠ 0 → ord (x * y) = ord x + ord y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma val_eq_one_iff (x : K) (hx : x ≠ 0) :
    O.valuation x = 1 ↔ x ∈ O ∧ x⁻¹ ∈ O := by
  rw [← O.valuation_le_one_iff, ← O.valuation_le_one_iff, map_inv₀]
  have h : 0 < O.valuation x := pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hx)
  rw [inv_le_one₀ h, le_antisymm_iff.symm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private lemma factor {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [CharZero κ] (f : A →+ B) (g : A →+ κ) (h : ∀ a, f a = 0 → g a = 0) :
    ∃ e : B →+ κ, ∀ a, e (f a) = g a := by
  let p := f.toIntLinearMap
  let q := p.ker.liftQ g.toIntLinearMap (fun a ha => h a ha)
  have : Module.Injective ℤ κ := (Module.Baer.of_divisible κ).injective
  obtain ⟨e, he⟩ := Module.Injective.out
    (p.range.subtype ∘ₗ p.quotKerEquivRange.toLinearMap)
    (p.range.subtype_injective.comp p.quotKerEquivRange.injective) q
  refine ⟨e.toAddMonoidHom, fun a => ?_⟩
  exact he (p.ker.mkQ a)
open Additive in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma order_extend {A : Type} [AddCommGroup A] [CharZero κ]
    (f : A →+ Additive Kˣ) (g : A →+ κ)
    (h : ∀ a, O.valuation ((toMul (f a) : Kˣ) : K) = 1 → g a = 0) :
    ∃ ord, OrderMap O ord ∧ ∀ a, ord ↑(toMul (f a)) = g a := by
  classical
  let v := MonoidHom.toAdditive (Units.map O.valuation.toMonoidWithZeroHom.toMonoidHom)
  obtain ⟨e, he⟩ := factor (v.comp f) g (by
    intro a ha
    exact h a (congrArg (fun x => ((toMul x : O.ValueGroupˣ) : O.ValueGroup)) ha))
  let ord (x : K) := if hx : x = 0 then (0 : κ) else e (v (ofMul (Units.mk0 x hx)))
  refine ⟨ord, ⟨?_, ?_⟩, ?_⟩
  · intro x hx hx'
    unfold ord
    split
    · rfl
    · rename_i hx0
      have h0 : v (ofMul (Units.mk0 x hx0)) = 0 :=
        toMul.injective <| Units.ext <| (val_eq_one_iff x hx0).mpr ⟨hx, hx'⟩
      rw [h0, map_zero]
  · intro x y hx hy
    unfold ord
    rw [dite_eq_right (mul_ne_zero hx hy), dite_eq_right hx, dite_eq_right hy,
      Units.mk0_mul, ofMul_mul, map_add, map_add]
  · intro a
    unfold ord
    rw [dite_eq_right (Units.ne_zero _), Units.mk0_val]
    exact he a
open Additive in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma exists_order_one (κ : Type) [Field κ] [CharZero κ] (x : K)
    (hn : ¬ (x ∈ O ∧ x⁻¹ ∈ O)) :
    ∃ ord : K → κ, OrderMap O ord ∧ ord x = 1 := by
  have hx : x ≠ 0 := by
    intro h
    rw [h, inv_zero] at hn
    exact hn ⟨O.zero_mem, O.zero_mem⟩
  let u := Units.mk0 x hx
  let f : ℤ →+ Additive Kˣ :=
    { toFun := fun n => ofMul (u ^ n)
      map_zero' := by simp
      map_add' := by simp [zpow_add] }
  have hpos : 0 < O.valuation x := pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hx)
  have hinj : Function.Injective (fun n : ℤ => O.valuation x ^ n) := by
    rcases lt_or_gt_of_ne (mt ((val_eq_one_iff x hx).mp) hn) with h|h
    · exact (zpow_right_strictAnti₀ hpos h).injective
    · exact (zpow_right_strictMono₀ h).injective
  obtain ⟨ord, hm, ho⟩ := order_extend (O := O) f (Int.castAddHom κ) (by
    intro n hn
    change O.valuation ↑(u ^ n) = 1 at hn
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀] at hn
    have he : n = 0 := hinj (hn.trans (zpow_zero _).symm)
    rw [he, map_zero])
  refine ⟨ord, hm, ?_⟩
  have : ord ↑(u ^ (1 : ℤ)) = (1 : ℤ) := ho 1
  rwa [zpow_one, Int.cast_one] at this
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma residue_char_zero (k : Type) [Field k] [CharZero k] [Algebra k K]
    (hk : ∀ x, algebraMap k K x ∈ O) (red : O →+* κ) : CharZero κ := by
  let f := red.comp ((algebraMap k K).codRestrict O hk)
  constructor
  intro a b h
  exact Nat.cast_injective (R := k) (f.injective (by rwa [map_natCast, map_natCast]))
end Dlog
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma DlogIsometry.unit (h : DlogIsometry) (k : Type) {K : Type}
    [Field k] [CharZero k] [Field K] [Algebra k K]
    (O : ValuationSubring K) (hk : ∀ x, algebraMap k K x ∈ O) (x : K)
    (hx : dlog k x ∈ Submodule.span O (dlog k '' {y : K | y ∈ O ∧ y⁻¹ ∈ O})) :
    x ∈ O ∧ x⁻¹ ∈ O := by
  by_contra hn
  let red := IsLocalRing.residue O
  have := Dlog.residue_char_zero k hk red
  obtain ⟨ord, hm, ho⟩ := Dlog.exists_order_one (IsLocalRing.ResidueField O) x hn
  obtain ⟨t, ht, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun O).mp hx
  have he := h.residue k O hk red ord hm.vanishes hm.mul
    (ι := Option t) Finset.univ (Option.elim · (-1) c) (Option.elim · x Subtype.val) (by
      simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, neg_smul, one_smul,
        hc, neg_add_cancel])
  have hz (i : t) : ord i = 0 :=
    hm.vanishes _ (ht i.property).1 (ht i.property).2
  simp [Fintype.sum_option, hz, ho] at he
end OAI.NumberTheory.Vojta.Geometry
end
end Source532
end Port322
namespace Port322
section Source136
section
namespace OAI.NumberTheory.ABC.Assembly
open Transport
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem assembly : Spec :=
  assemble Polar.signs Polar.polar Decoder.decoder boxTheorems
    (networksExist boxTheorems Expansion.proved)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reduction : Cost.NoTransport → FiniteObstruction :=
  obstruct assembly
end OAI.NumberTheory.ABC.Assembly
end
end Source136
end Port322
namespace Port322
section Source403
section
namespace OAI.NumberTheory.ABC.Cost.UpperPrice
open OAI.NumberTheory.Transcendence.Tensor
variable {F X Y : Type} [Field F]
variable {R : UpperPrice F}
variable {L : Layout Plane X} {M : Layout Plane Y}
variable {T T' : X → F} {U : Y → F} {b c : ℝ}
namespace Cheap
section
variable [Finite X] [Finite Y] (h : R.Cheap L T b)
include h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mono (bc : b ≤ c) : R.Cheap L T c :=
  R.mono' h bc
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem res (hr : L.Res T M U) : R.Cheap M U b :=
  R.res' h hr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tmul (h' : R.Cheap M U c) :
    R.Cheap (L.prod M) (tmul T U) (b+c) :=
  R.tmul' h h'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tpow (n : ℕ) :
    R.Cheap (L.pow n) (tpow T n) (n*b) := by
  simpa [Layout.pow, OAI.NumberTheory.Transcendence.Tensor.tpow] using R.tpi (fun (_ : Fin n) => h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem congr {L' : Layout Plane X}
    (hL : L = L') (hT : ∀ x, T x = T' x) (hb : b = c) :
    R.Cheap L' T' c :=
  hL ▸ funext hT ▸ hb ▸ h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem neg : R.Cheap L (-T) b := by
  apply h.res
  change L.Res T L (fun x => -T x)
  simpa using Layout.res_mul T (L.pure_const (-1))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pull {f : Y → X} (hf : M.Local L f) :
    R.Cheap M (fun y => T (f y)) b :=
  h.res (Layout.res_pull T hf)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem of_pull (f : Y → X) (hf : M.Local L f) (he : ∀ y, U y = T (f y)) :
    R.Cheap M U b :=
  funext he ▸ h.pull hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem of_pull_mul (f : Y → X) (g : Y → F)
    (hf : M.Local L f) (hg : M.Pure g)
    (he : ∀ y, U y = T (f y) * g y) :
    R.Cheap M U b :=
  funext he ▸ h.res (Layout.res_pull_mul T hf hg)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem of_pull_contract {Z : Type} [Fintype Z] (N : Layout Plane Z)
    (f : Y × Z → X) (g : Y × Z → F)
    (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g)
    (he : ∀ y, U y = ∑ z, T (f (y,z)) * g (y,z)) :
    R.Cheap M U b :=
  funext he ▸ h.res (Layout.res_pull_contract T hf hg)
variable {s : Finset Plane}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem add (h' : R.Cheap L T' c) (hs : s.Nonempty) (hL : L.supp ⊆ s) :
    R.Cheap L (T + T') (max b c + Flat.width s * Real.log 2) := by
  have hi : ∀ i, R.Cheap L (![T,T'] i) (max b c) := by
    intro i
    fin_cases i
    · exact h.mono (le_max_left ..)
    · exact h'.mono (le_max_right ..)
  simpa [Fin.sum_univ_two] using R.sum hs hL hi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sub (h' : R.Cheap L T' c) (hs : s.Nonempty) (hL : L.supp ⊆ s) :
    R.Cheap L (T - T') (max b c + Flat.width s * Real.log 2) := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg hs hL
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem of_kernel [Fintype X] [Finite Y] (h : R.Cheap L T b)
    (f : X × Y → F) (hf : (L.prod M).Pure f)
    (he : ∀ y, U y = ∑ x, T x * f (x,y)) :
    R.Cheap M U b :=
  h.res ((L.res_iff M _ _).mpr ⟨f, hf, he⟩)
end Cheap
open NumberField OAI.NumberTheory.ExtendedRiemannHypothesis
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Recovers.upper [Finite X] [Finite Y]
    {w n} {K : Type} [Field K] [NumberField K] {H : ColdPrice K} {red : 𝓞 K →+* F}
    {T : X → 𝓞 K} (h : R.Recovers w n H red L T) (M : Layout Plane Y) (U : Y → 𝓞 K) :
    R.Cheap M (red ∘ U) (H.real M (algebraMap _ K ∘ U)) :=
  h.reduce (H.val_le_real ..)
end OAI.NumberTheory.ABC.Cost.UpperPrice
end
end Source403
section Source404
section
noncomputable section
namespace OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
variable {F : Type} [Field F]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem price_val_wire {v : AbsoluteValue F ℝ} (P : PlanePrice v)
    (a b : Plane) (X : Type) [Finite X] [Nonempty X] :
    P.val (Layout.wire a b X) (wire X F) =
      ↑(dist a b * Real.log (Nat.card X)) := by
  classical
  rw [P.val_wire, Flat.Cap.width_pair]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem price_val_wire_le {v : AbsoluteValue F ℝ} (P : PlanePrice v)
    (a b : Plane) (X : Type) [Finite X] :
    P.val (Layout.wire a b X) (wire X F) ≤
      ↑(dist a b * Real.log (Nat.card X)) := by
  rcases isEmpty_or_nonempty X with h | h
  · rw [show wire X F = 0 from Subsingleton.elim .., P.val_zero]
    exact bot_le
  · exact (price_val_wire ..).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def UpperPrice.ofCold (H : ColdPrice F) : UpperPrice F where
  Cheap L T b := H.val L T ≤ ↑b
  mono' h hb := h.trans (WithBot.coe_le_coe.mpr hb)
  zero L b := by rw [H.val_zero]; exact bot_le
  tmul' h h' := by
    rw [H.val_tmul, WithBot.coe_add]
    exact add_le_add h h'
  res' h hr := (H.val_le_of_res hr).trans h
  sum hs hL _ h := by
    rw [WithBot.coe_add]
    exact H.val_sum_le hs hL h
  tpi h := by
    rw [H.val_tpi, WithBot.coe_sum]
    exact Finset.sum_le_sum fun i _ => h i
  wire := price_val_wire_le H.toPrice
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem UpperPrice.ofCold_cheap (H : ColdPrice F)
    {X : Type} [Finite X] {L : Layout Plane X} {T : X → F} {b : ℝ} :
    (UpperPrice.ofCold H).Cheap L T b ↔ H.val L T ≤ ↑b := Iff.rfl
end OAI.NumberTheory.ABC.Cost
end
end
end Source404
end Port322
namespace Port322
section Source531
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Polynomial
namespace Gauss
open scoped NNReal
section Fractions
variable {A : Type*} [CommRing A] [Nontrivial A]
variable (v : AbsoluteValue A ℝ) (hv : IsNonarchimedean v)
include hv in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def toValuation : Valuation A ℝ≥0 where
  toFun a := ⟨v a, v.nonneg a⟩
  map_zero' := NNReal.eq (map_zero v)
  map_one' := NNReal.eq (map_one v)
  map_mul' a b := NNReal.eq (map_mul v a b)
  map_add_le_max' a b := hv a b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coe_toValuation (a : A) : (toValuation v hv a : ℝ) = v a := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem toValuation_avoids : nonZeroDivisors A ≤ (toValuation v hv).supp.primeCompl :=
  fun _ ha he ↦ nonZeroDivisors.ne_zero ha ((v.eq_zero).mp (congrArg NNReal.toReal he))
variable {L : Type*} [Field L]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ofValuation (w : Valuation L ℝ≥0) : AbsoluteValue L ℝ := {
  toFun x := w x
  map_mul' _ _ := congrArg NNReal.toReal (w.map_mul _ _)
  nonneg' _ := NNReal.coe_nonneg _
  eq_zero' _ := NNReal.coe_eq_zero.trans w.zero_iff
  , add_le' x y := NNReal.coe_le_coe.mpr ((w.map_add x y).trans (max_le le_self_add le_add_self)) }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nonarch_ofValuation (w : Valuation L ℝ≥0) : IsNonarchimedean (ofValuation w) :=
  fun x y ↦ NNReal.coe_le_coe.mpr (w.map_add x y)
variable (L) [Algebra A L] [IsFractionRing A L]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fracAbs : AbsoluteValue L ℝ :=
  ofValuation ((toValuation v hv).extendToLocalization (toValuation_avoids v hv) L)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nonarch_fracAbs : IsNonarchimedean (fracAbs v hv L) := nonarch_ofValuation _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fracAbs_algebraMap (a : A) :
    fracAbs v hv L (algebraMap A L a) = v a :=
  congrArg NNReal.toReal
    ((toValuation v hv).extendToLocalization_apply_map_apply (toValuation_avoids v hv) L a)
end Fractions
section Polynomial
variable {A : Type*} [CommRing A]
variable (v : AbsoluteValue A ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gaussNorm_le_iff {f : A[X]} {r : ℝ} :
    f.gaussNorm v 1 ≤ r ↔ ∀ n, v (f.coeff n) ≤ r := by
  constructor
  · intro h n
    simpa only [one_pow, mul_one] using (f.le_gaussNorm v zero_le_one n).trans h
  · intro h
    obtain ⟨i, hi⟩ := f.exists_eq_gaussNorm v 1
    rw [hi, one_pow, mul_one]
    exact h i
variable (hv : IsNonarchimedean v)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def polyAbs : AbsoluteValue A[X] ℝ :=
  letI := gaussNorm_isAbsoluteValue hv zero_lt_one
  IsAbsoluteValue.toAbsoluteValue (gaussNorm v 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nonarch_polyAbs : IsNonarchimedean (polyAbs v hv) :=
  isNonarchimedean_gaussNorm v hv zero_le_one
end Polynomial
end Gauss
variable {k : Type*} [Field k]
section
variable (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def gaussAbs : AbsoluteValue (RatFunc k) ℝ :=
  Gauss.fracAbs (Gauss.polyAbs v hv) (Gauss.nonarch_polyAbs v hv) (RatFunc k)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nonarch_gaussAbs : IsNonarchimedean (gaussAbs v hv) :=
  Gauss.nonarch_fracAbs _ _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gaussAbs_polynomial (f : k[X]) :
    gaussAbs v hv (algebraMap k[X] (RatFunc k) f) = f.gaussNorm v 1 :=
  Gauss.fracAbs_algebraMap _ _ _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gaussAbs_C (a : k) : gaussAbs v hv (RatFunc.C a) = v a := by
  rw [← RatFunc.algebraMap_C, gaussAbs_polynomial, gaussNorm_C]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gaussAbs_algebraMap (a : k) :
    gaussAbs v hv (algebraMap k (RatFunc k) a) = v a :=
  gaussAbs_C v hv a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gaussAbs_X : gaussAbs v hv RatFunc.X = 1 := by
  rw [← RatFunc.algebraMap_X, gaussAbs_polynomial, ← monomial_one_one_eq_X, gaussNorm_monomial]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem gaussAbs_coe (f : k[X]) : gaussAbs v hv f = f.gaussNorm v 1 :=
  gaussAbs_polynomial v hv f
end
variable {Ω : Type*} [NormedField Ω]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure IsGauss (ι : k →+* Ω) (x : Ω) : Prop where
  norm_eq_one : ‖x‖ = 1
  norm_coeff_le (f : k[X]) (i : ℕ) : ‖ι (f.coeff i)‖ ≤ ‖f.eval₂ ι x‖
namespace Gauss
variable {ι : k →+* Ω} {x : Ω}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pullAbs (ι : k →+* Ω) : AbsoluteValue k ℝ := {
  toFun a := ‖ι a‖
  map_mul' a b := by simp
  nonneg' _ := norm_nonneg _
  eq_zero' a := by simp
  , add_le' a b := by simpa using norm_add_le (ι a) (ι b) }
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pullAbs_apply (a : k) : pullAbs ι a = ‖ι a‖ := rfl
variable [IsUltrametricDist Ω]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nonarch_pullAbs : IsNonarchimedean (pullAbs ι) := by
  intro a b
  simpa only [pullAbs_apply, map_add] using IsUltrametricDist.norm_add_le_max (ι a) (ι b)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_eval_le (hx : ‖x‖ ≤ 1) (f : k[X]) {r : ℝ}
    (h : ∀ i, ‖ι (f.coeff i)‖ ≤ r) : ‖f.eval₂ ι x‖ ≤ r := by
  rw [eval₂_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    ((norm_nonneg _).trans (h 0)) fun i _ ↦ ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans (h i)
end Gauss
namespace IsGauss
variable {ι : k →+* Ω} {x : Ω} (hx : IsGauss ι x)
include hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eval_injective : Function.Injective (eval₂RingHom ι x) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf ↦ ?_
  change f.eval₂ ι x = 0 at hf
  ext i
  have := hx.norm_coeff_le f i
  simpa [hf] using this
omit hx in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem transcendental [Algebra k Ω] (hx : IsGauss (algebraMap k Ω) x) :
    Transcendental k x :=
  transcendental_iff_injective.2 hx.eval_injective
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ne_zero : x ≠ 0 := norm_pos_iff.mp (hx.norm_eq_one.symm ▸ zero_lt_one)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def evalRat : RatFunc k →+* Ω := IsFractionRing.lift hx.eval_injective
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem evalRat_polynomial (f : k[X]) :
    hx.evalRat (algebraMap k[X] (RatFunc k) f) = f.eval₂ ι x :=
  IsFractionRing.lift_algebraMap _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem evalRat_C (a : k) : hx.evalRat (RatFunc.C a) = ι a := by
  rw [← RatFunc.algebraMap_C, evalRat_polynomial, eval₂_C]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem evalRat_X : hx.evalRat RatFunc.X = x := by
  rw [← RatFunc.algebraMap_X, evalRat_polynomial, eval₂_X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem evalRat_algebraMap (a : k) :
    hx.evalRat (algebraMap k (RatFunc k) a) = ι a :=
  hx.evalRat_C a
variable {k' : Type*} [Field k'] {Ω' : Type*} [NormedField Ω']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restrict (j : k' →+* k) : IsGauss (ι.comp j) x := by
  refine ⟨hx.norm_eq_one, fun f i ↦ ?_⟩
  simpa only [coeff_map, eval₂_map, RingHom.comp_apply] using hx.norm_coeff_le (f.map j) i
omit hx in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map_iff (φ : Ω →+* Ω') (h : ∀ a, ‖φ a‖ = ‖a‖) :
    IsGauss (φ.comp ι) (φ x) ↔ IsGauss ι x := by
  constructor <;> rintro ⟨h1, h2⟩ <;> exact
    ⟨by simpa only [h] using h1,
      fun f i ↦ by simpa only [RingHom.comp_apply, ← hom_eval₂, h] using h2 f i⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem map (φ : Ω →+* Ω') (h : ∀ a, ‖φ a‖ = ‖a‖) :
    IsGauss (φ.comp ι) (φ x) :=
  (map_iff φ h).2 hx
variable [IsUltrametricDist Ω]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_eval_le_iff (f : k[X]) {r : ℝ} :
    ‖f.eval₂ ι x‖ ≤ r ↔ ∀ i, ‖ι (f.coeff i)‖ ≤ r :=
  ⟨fun h i ↦ (hx.norm_coeff_le f i).trans h, Gauss.norm_eval_le hx.norm_eq_one.le f⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_eval (f : k[X]) (v : AbsoluteValue k ℝ) (he : ∀ a, ‖ι a‖ = v a) :
    ‖f.eval₂ ι x‖ = f.gaussNorm v 1 :=
  eq_of_forall_ge_iff fun _ ↦ by simp only [hx.norm_eval_le_iff, Gauss.gaussNorm_le_iff, he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_evalRat (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v)
    (he : ∀ a, ‖ι a‖ = v a) (f : RatFunc k) : ‖hx.evalRat f‖ = gaussAbs v hv f := by
  rw [← f.num_div_denom]
  simp only [map_div₀, evalRat_polynomial, gaussAbs_polynomial, norm_div, hx.norm_eval _ v he]
omit hx in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem of_multiples (h : ‖x‖ = 1)
    (hgood : ∀ f : k[X], f ≠ 0 → ∃ g : k[X], g ≠ 0 ∧ f ∣ g ∧
      ∀ i, ‖ι (g.coeff i)‖ ≤ ‖g.eval₂ ι x‖) :
    IsGauss ι x := by
  refine ⟨h, fun f i ↦ ?_⟩
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨_, hne, ⟨g, rfl⟩, hfg⟩ := hgood f hf
  let v := Gauss.polyAbs (Gauss.pullAbs ι) Gauss.nonarch_pullAbs
  have hv (p : k[X]) := (Gauss.gaussNorm_le_iff (Gauss.pullAbs ι) (f := p)).mp le_rfl
  apply le_trans (hv f i)
  apply le_of_mul_le_mul_right _ (v.pos (right_ne_zero_of_mul hne))
  change v f * v g ≤ _
  rw [← map_mul]
  apply le_trans ((Gauss.gaussNorm_le_iff (Gauss.pullAbs ι)).mpr hfg)
  rw [eval₂_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (Gauss.norm_eval_le h.le g (hv g)) (norm_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem extend [Algebra k k'] [Algebra.IsAlgebraic k k']
    (j : k' →+* Ω) (hj : j.comp (algebraMap k k') = ι) : IsGauss j x := by
  subst ι
  apply of_multiples hx.norm_eq_one
  intro f hf
  obtain ⟨g, hg, h⟩ := exists_dvd_map_of_isAlgebraic (R := k) hf
  refine ⟨_, ?_, h, fun i ↦ ?_⟩
  · exact Polynomial.map_ne_zero hg
  · rw [coeff_map, eval₂_map]
    exact hx.norm_coeff_le g i
omit [IsUltrametricDist Ω] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pow {n : ℕ} (hn : 0 < n) : IsGauss ι (x ^ n) := by
  refine ⟨by simp [norm_pow, hx.norm_eq_one], fun f i ↦ ?_⟩
  have h := hx.norm_coeff_le (expand k n f) (i * n)
  rw [coeff_expand hn, ite_eq_left (dvd_mul_left _ _), Nat.mul_div_cancel _ hn] at h
  change ‖ι _‖ ≤ ‖(f.comp (X ^ n)).eval₂ ι x‖ at h
  rwa [eval₂_comp, eval₂_pow, eval₂_X] at h
omit hx in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem of_pow {n : ℕ} (hx : IsGauss ι (x ^ n)) (hn : 0 < n) : IsGauss ι x := by
  have h := hx.norm_eq_one
  rw [norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne'] at h
  apply of_multiples h
  intro f hf
  have ha : IsAlgebraic k (AdjoinRoot.root f) :=
    ⟨f, hf, (AdjoinRoot.aeval_eq f).trans AdjoinRoot.mk_self⟩
  obtain ⟨g, hg, hĝ⟩ := ha.pow n
  refine ⟨expand k n g, (expand_ne_zero hn).2 hg, ?_, fun i ↦ ?_⟩
  · rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
    change (aeval (AdjoinRoot.root f)) (g.comp (X ^ n)) = 0
    rwa [aeval_comp, map_pow, aeval_X]
  · rw [coeff_expand hn]
    split
    · change ‖ι _‖ ≤ ‖(g.comp (X ^ n)).eval₂ ι x‖
      rw [eval₂_comp, eval₂_pow, eval₂_X]
      exact hx.norm_coeff_le _ _
    · simp
omit [IsUltrametricDist Ω] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem inv : IsGauss ι x⁻¹ := by
  refine ⟨by simp [hx.norm_eq_one], fun f i ↦ ?_⟩
  let := invertibleOfNonzero (inv_ne_zero hx.ne_zero)
  rw [← eval₂_reverse_mul_pow, invOf_eq_inv, inv_inv, norm_mul, norm_pow, norm_inv,
    hx.norm_eq_one, inv_one, one_pow, mul_one]
  simpa only [coeff_reverse, revAt_invol] using
    hx.norm_coeff_le f.reverse (revAt f.natDegree i)
end IsGauss
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsGauss.of_evalRat
    (v : AbsoluteValue k ℝ) (hv : IsNonarchimedean v) (j : RatFunc k →+* Ω)
    (hj : ∀ a, ‖j a‖ = gaussAbs v hv a) :
    IsGauss (j.comp RatFunc.C) (j RatFunc.X) := by
  refine ⟨by simp [hj, gaussAbs_X], fun f i ↦ ?_⟩
  have he : eval₂RingHom (j.comp RatFunc.C) (j RatFunc.X) =
      j.comp (algebraMap k[X] (RatFunc k)) := by
    apply ringHom_ext
    · intro a
      simp
    · simp
  change ‖j (RatFunc.C _)‖ ≤ ‖eval₂RingHom _ _ f‖
  rw [he, RingHom.comp_apply, hj, hj, gaussAbs_C, gaussAbs_polynomial]
  exact (Gauss.gaussNorm_le_iff v).mp le_rfl i
namespace Gauss
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coeff_interleave {A : Type*} [CommSemiring A] {n : ℕ} (f : Fin n → A[X])
    (i : Fin n) (m : ℕ) :
    (∑ j, expand A n (f j) * X ^ (j : ℕ)).coeff (m * n + i) = (f i).coeff m := by
  have hn : 0 < n := i.pos
  rw [finsetSum_coeff, Finset.sum_eq_single i]
  · rw [coeff_mul_X_pow, coeff_expand hn, ite_eq_left (dvd_mul_left _ _), Nat.mul_div_cancel _ hn]
  · intro j _ h
    rw [coeff_mul_X_pow']
    split
    case isTrue hj =>
      rw [coeff_expand hn, ite_eq_right]
      rintro ⟨q, hq⟩
      have h' : m * n + (i : ℕ) = q * n + j := by
        rw [Nat.mul_comm q, ← hq, Nat.sub_add_cancel hj]
      have := congrArg (· % n) h'
      simp [Nat.mod_eq_of_lt] at this
      exact h (Fin.ext this.symm)
    case isFalse => rfl
  · simp
end Gauss
namespace IsGauss
variable [IsUltrametricDist Ω] {ι : k →+* Ω} {x : Ω} {n : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_component_polynomial_le
    (hx : IsGauss ι x) (g : Fin n → k[X]) (i : Fin n) :
    ‖(g i).eval₂ ι (x ^ n)‖ ≤ ‖∑ j, (g j).eval₂ ι (x ^ n) * x ^ (j : ℕ)‖ := by
  rw [(hx.pow i.pos).norm_eval_le_iff]
  intro m
  rw [← Gauss.coeff_interleave g]
  refine le_trans (hx.norm_coeff_le _ _) (le_of_eq (congrArg norm ?_))
  rw [eval₂_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eval₂_mul, eval₂_pow, eval₂_X]
  congr 1
  change ((g j).comp (X ^ n)).eval₂ ι x = _
  rw [eval₂_comp, eval₂_pow, eval₂_X]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_component_rat_le
    (hx : IsGauss ι x) (hn : 0 < n) (g : Fin n → RatFunc k) (i : Fin n) :
    ‖(hx.pow hn).evalRat (g i)‖ ≤
      ‖∑ j, (hx.pow hn).evalRat (g j) * x ^ (j : ℕ)‖ := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors k[X]) g
  choose f hf using hb
  have hmul (j : Fin n) :
      b.1.eval₂ ι (x ^ n) * (hx.pow hn).evalRat (g j) = (f j).eval₂ ι (x ^ n) := by
    rw [← (hx.pow hn).evalRat_polynomial, ← (hx.pow hn).evalRat_polynomial,
      hf, Algebra.smul_def, map_mul]
  have hpos : 0 < ‖b.1.eval₂ ι (x ^ n)‖ :=
    norm_pos_iff.mpr ((map_ne_zero_iff _ (hx.pow hn).eval_injective).mpr
      (nonZeroDivisors.ne_zero b.property))
  apply le_of_mul_le_mul_left _ hpos
  rw [← norm_mul, ← norm_mul, hmul, Finset.mul_sum]
  simp_rw [← mul_assoc, hmul]
  exact hx.norm_component_polynomial_le f i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_component_le (hx : IsGauss ι x) (hn : 0 < n) (g : Fin n → Ω)
    (hg : ∀ j, g j ∈ closure (Set.range (hx.pow hn).evalRat)) (i : Fin n) :
    ‖g i‖ ≤ ‖∑ j, g j * x ^ (j : ℕ)‖ := by
  have h : g ∈ closure (Set.univ.pi fun _ ↦ Set.range (hx.pow hn).evalRat) := by
    rw [closure_pi_set]
    exact fun j _ ↦ hg j
  refine closure_minimal
    (t := {g : Fin n → Ω | ‖g i‖ ≤ ‖∑ j, g j * x ^ (j : ℕ)‖})
    ?_ (isClosed_le (continuous_apply i).norm
      (continuous_finsetSum _ fun j _ ↦ (continuous_apply j).mul continuous_const).norm) h
  rintro c hc
  choose u hu using fun j ↦ hc j trivial
  show ‖c i‖ ≤ _
  simp_rw [← hu]
  exact hx.norm_component_rat_le hn u i
end IsGauss
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Gauss.rat_ext {R : Type*} [Semiring R] {j j' : RatFunc k →+* R}
    (h : ∀ a, j (RatFunc.C a) = j' (RatFunc.C a)) (hX : j RatFunc.X = j' RatFunc.X) :
    j = j' := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors k[X])
  apply ringHom_ext
  · simpa using h
  · simpa using hX
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem IsGauss.evalRat_eq (j : RatFunc k →+* Ω)
    (h : IsGauss (j.comp RatFunc.C) (j RatFunc.X)) :
    h.evalRat = j :=
  Gauss.rat_ext h.evalRat_C h.evalRat_X
end OAI.NumberTheory.Transcendence
end
end
end Source531

end Port322
