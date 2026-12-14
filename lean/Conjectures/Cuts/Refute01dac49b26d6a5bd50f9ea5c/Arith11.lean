import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior004
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior011
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior006
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior014
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Arith10
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior001
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior002
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior013
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior031
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior105
import Mathlib.RingTheory.MvPolynomial.Localization
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior012
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior007
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior009
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior111
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Arith01

-- Section Jac91
section
-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.Jacobian.DigitScales
section
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Transcendence.Arith Real Filter MvPolynomial

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

structure Plan (σ α : Type) where
  q : α → MvPolynomial σ ℤ
  K : α → ℝ
  K_nn : ∀ a, 0 ≤ K a

namespace Plan
variable {σ α : Type} (g : Plan σ α)

def price (z : σ → ℤ) (r : ℝ) (a : α) (v : Place ℚ) : ℝ :=
  log (v.abv (eval z (g.q a) : ℚ)) + Gauge.arch v (r * g.K a)

structure Point (u k h : ℝ) (z : σ → ℤ) (r : ℝ) : Prop where
  floor : 1 ≤ u * h
  small : ∀ i, |(z i : ℝ)| ≤ exp (2 * h / k)
  nn : 0 ≤ r
  width : r ≤ h
  bound : ∀ i, |(z i : ℝ)| + 1 ≤ exp r
  width_deg : ∀ a, r * (g.q a).totalDegree ≤ h
  width_budget : ∀ a, r * g.K a ≤ h
  q_ne : ∀ a, eval z (g.q a) ≠ 0
  q_bound : ∀ a, ‖translate z (g.q a)‖ ≤ exp h
  saved : ∃ a : Place ℚ → α,
    (Gauge.mean fun v => g.price z r (a v) v) ≤ -(50 * u) * h

def Covered (s : ℕ) [NeZero s] (E u : ℝ) (pts : Set (σ → ℤ)) : Prop :=
  ∀ sel : Finset (σ → ℤ), (sel : Set (σ → ℤ)) ⊆ pts →
    ∃ᶠ T : ℕ in atTop, ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime,
      let D := T * p ^ (s - 1)
      let zw (z : σ → ℤ) (i : σ) : W p s (ZMod p) := z i
      ∃ Ψ : WP σ s (ZMod p),
        (∀ z ∈ sel, ¬ Low (wt p) (u * D) (shift (zw z) Ψ)) ∧
        ∀ a, ∃ R : WP σ s (ZMod p),
          Deg (wt p) (g.K a * D) R ∧ Deg (energy p) (E * D) R ∧
          ∀ z ∈ sel, Jet (zw z) (2 * u * D)
            (aeval (fun i => X (i, 0)) (g.q a) ^ D * R) Ψ

end Plan

def Obstruction : Prop :=
  ∀ {α : Type} [Fintype α] [Nontrivial α]
    (s : ℕ) [NeZero s] (E u : ℝ), 10^6 ≤ s → 0 ≤ E → 0 < u → u ≤ 1/100 →
    ∀ᶠ k : ℝ in atTop,
      ∀ {σ : Type} [Fintype σ] [Nonempty σ] (g : Plan σ α) (pts : Set (σ → ℤ)),
        g.Covered s E u pts → ∀ᶠ h : ℝ in atTop, ∀ z ∈ pts, ∀ r, ¬ g.Point u k h z r

end OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.Jacobian.IntegerProbes
section
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Transcendence.Arith Real Filter MvPolynomial

open OAI.NumberTheory.Transcendence.PolyAction

variable {σ α : Type}

def J (u : ℝ) (T : ℕ) : ℕ := ⌊2 * u * T⌋₊

namespace Plan

variable (g : Plan σ α)

def L (T j : ℕ) (a : α) : ℕ := ⌈g.K a * T + 2 * j * (g.q a).totalDegree⌉₊ + j

abbrev Row (T j : ℕ) := (a : α) × Mon σ (g.L T j a)

def S [DecidableEq α] (T j : ℕ) (z : σ → ℤ) (a : α) : Matrix (g.Row T j) (Mon σ j) ℤ :=
  Matrix.of fun b m => if b.1 = a then
    coeff m.val (translate z (g.q a ^ (T - 2*j) * monomial b.2.val 1)) else 0

end Plan

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm NNReal

private abbrev scale (h : ℝ) : RingSeminorm (MvPolynomial σ ℤ) :=
  l1 (SeminormedRing.toRingSeminorm ℤ) (fun _ => NNReal.mk (exp (-h)) (exp_pos _).le)

private theorem scale_le_norm {h : ℝ} (hh : 0 ≤ h) (P : MvPolynomial σ ℤ) :
    scale h P ≤ ‖P‖ := by
  rw [norm_eq_l1, ← mul_one (l1 _ 1 P)]
  refine l1_le_of_radiusWeight_le _ fun d _ => ?_
  rw [radiusWeight_const]
  exact pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr (neg_nonpos.mpr hh))

private theorem after_shrink {h : ℝ} (hh : 0 ≤ h) (P : MvPolynomial σ ℤ)
    (hp : constantCoeff P ≠ 0) (hbig : ‖P‖ ≤ exp h) :
    scale h P ≤ 2 * ‖constantCoeff P‖ := by
  classical
  have h0 : 0 ∈ P.support := mem_support_iff.mpr hp
  have hb : 1 ≤ ‖constantCoeff P‖ := by
    rw [Int.norm_eq_abs]
    exact_mod_cast (Int.one_le_abs hp)
  rw [two_mul, scale, l1_apply, ← Finset.add_sum_erase _ _ h0, radiusWeight_zero, mul_one]
  refine add_le_add le_rfl (le_trans ?_ hb)
  calc
    _ ≤ ∑ d ∈ P.support.erase 0, ‖coeff d P‖ * exp (-h) := by
      refine Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left ?_ (norm_nonneg (coeff d P))
      rw [radiusWeight_const]
      exact pow_le_of_le_one (exp_pos _).le (exp_le_one_iff.mpr (neg_nonpos.mpr hh))
        (mt d.degree_eq_zero_iff.mp (Finset.mem_erase.mp hd).1)
    _ ≤ ‖P‖ * exp (-h) := by
      rw [← Finset.sum_mul, norm_eq_sum]
      exact mul_le_mul_of_nonneg_right
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (by intros; positivity))
        (exp_pos _).le
    _ ≤ exp h * exp (-h) := by gcongr
    _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]

private theorem scale_coeff_le {h : ℝ} (hh : 0 ≤ h) {B : ℝ} {j : ℕ} (m : Mon σ j)
    {P : MvPolynomial σ ℤ} (hP : scale h P ≤ exp B) :
    ‖coeff m.val P‖ ≤ exp (B + j * h) := by
  have h1 := le_trans (coeff_weight_le_l1 _ _ m.val P) hP
  rw [radiusWeight_const, NNReal.coe_mk, ← exp_nat_mul] at h1
  refine (mul_le_mul_iff_left₀ (exp_pos _)).mp (h1.trans ?_)
  rw [← exp_add]
  apply exp_le_exp.mpr
  linear_combination h * ((Nat.cast_le (α := ℝ)).mpr m.le)

theorem norm_translate_le {r : ℝ} (hr : 0 ≤ r) {z : σ → ℤ}
    (hz : ∀ i, |(z i : ℝ)| + 1 ≤ exp r) (P : MvPolynomial σ ℤ) :
    ‖translate z P‖ ≤ ‖P‖ * exp (P.totalDegree * r) := by
  rw [exp_nat_mul]
  have hb (i : σ) : ‖C (z i) + X i‖ ≤ exp r := by
    refine (norm_add_le ..).trans ?_
    rw [norm_X, norm_C, Int.norm_eq_abs]
    exact hz i
  exact norm_bind₁_le_pow (one_le_exp hr) hb P

namespace Plan.Point

variable {g : Plan σ α} {u k h r : ℝ} {z : σ → ℤ} (pt : g.Point u k h z r)
include pt

theorem h_nn : 0 ≤ h := pt.nn.trans pt.width

theorem log_le (a : α) : log (eval z (g.q a)) ≤ h := by
  rw [← Real.log_abs, ← Int.norm_eq_abs, ← constantCoeff_translate, constantCoeff_eq]
  have hn := pt.q_ne a
  rw [← constantCoeff_translate, constantCoeff_eq] at hn
  exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr hn)).mpr
    ((norm_coeff_le ..).trans (pt.q_bound a))

private theorem scale_power (b : ℕ) (hb : b ≠ 0) (a : α) :
    scale h ((translate z (g.q a)) ^ b) ≤ exp (b * (1 + log (eval z (g.q a)))) := by
  rw [exp_nat_mul]
  refine (map_pow_le_pow _ _ hb).trans (pow_le_pow_left₀ (apply_nonneg ..) ?_ b)
  have hn := pt.q_ne a
  rw [← constantCoeff_translate] at hn
  refine (after_shrink pt.h_nn _ hn (pt.q_bound a)).trans ?_
  rw [exp_add, ← Real.log_abs, ← Int.norm_eq_abs, ← constantCoeff_translate,
    Real.exp_log (norm_pos_iff.mpr hn)]
  gcongr
  exact (by norm_num : (2 : ℝ) ≤ 1 + 1).trans (Real.add_one_le_exp _)

private theorem scale_monomial {d : ℕ} (i : Mon σ d) :
    scale h (translate z (monomial i.val 1)) ≤ exp (d * r) := by
  refine (scale_le_norm pt.h_nn _).trans ((norm_translate_le pt.nn pt.bound _).trans ?_)
  rw [norm_monomial, norm_one, one_mul]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((totalDegree_monomial_le ..).trans i.le)) pt.nn)

private theorem arch_book {T j : ℕ} (hj : 1 ≤ j) (hjT : (j : ℝ) ≤ 2 * u * T)
    (a : α) :
    let t := log (eval z (g.q a))
    ((T : ℝ) - 2*j) * (1+t) + g.L T j a * r + j*h ≤
      ((T : ℝ) - 3*j) * (t + r * g.K a) + 19*u*T*h := by
  intro t
  have hh := pt.h_nn
  have hr := pt.nn
  have hw := pt.width
  have hK := g.K_nn a
  have hj' : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
  have ht : t ≤ h := pt.log_le a
  unfold L
  rw [Nat.cast_add]
  let B := g.K a * T + 2 * j * (g.q a).totalDegree
  have hB : 0 ≤ B := by unfold B; positivity
  have hceil := (Nat.ceil_lt_add_one hB).le
  unfold B at hceil
  linear_combination
    r * hceil + (j : ℝ) * ht + 3 * (j : ℝ) * pt.width_budget a + 2 * (j : ℝ) * pt.width_deg a +
    hw + h * hj' + (j : ℝ) * hw +
    9 * h * hjT + (T : ℝ) * pt.floor +
    (2 * (Nat.cast_nonneg (α := ℝ) j))

private theorem norm_S [DecidableEq α] {T j : ℕ} (hj : 1 ≤ j)
    (hjT : (j : ℝ) ≤ 2 * u * T) (hjt : 3*j ≤ T)
    (a : α) (b : g.Row T j) (m : Mon σ j) :
    ‖g.S T j z a b m‖ ≤ exp (((T : ℝ) - 3*j) *
      (log (eval z (g.q a)) + r * g.K a) + 19*u*T*h) := by
  rcases b with ⟨a', i⟩
  rw [S, Matrix.of_apply]
  by_cases h' : a' = a
  swap
  · rw [ite_eq_right (by exact h'), norm_zero]
    exact (exp_pos _).le
  subst a'
  rw [ite_eq_left rfl]
  refine le_trans ?_ (exp_le_exp.mpr (pt.arch_book hj hjT a))
  apply scale_coeff_le pt.h_nn m
  rw [map_mul, map_pow, Real.exp_add,
    show (T : ℝ) - 2*j = ((T - 2*j : ℕ) : ℝ) by rw [Nat.cast_sub (by omega)]; push_cast; rfl]
  exact (map_mul_le_mul _ _ _).trans
    (mul_le_mul (pt.scale_power _ (by omega) a) (pt.scale_monomial i)
      (apply_nonneg ..) (exp_pos _).le)

omit pt in
private theorem dvd_S [DecidableEq α] (g : Plan σ α) (T j : ℕ) (z : σ → ℤ)
    (a : α) (b : g.Row T j) (m : Mon σ j) :
    eval z (g.q a) ^ (T - 3*j) ∣ g.S T j z a b m := by
  rw [S, Matrix.of_apply]
  split
  · rw [map_mul, map_pow]
    rw [show T - 3*j = T - 2*j - j by omega]
    simpa only [Finset.prod_singleton, constantCoeff_translate] using
      OAI.NumberTheory.ABC.Residual.dvd_coeff_prod_pow_mul ({()} : Finset Unit) (fun _ => translate z (g.q a))
        (fun _ => T - 2*j) (translate z (monomial b.2.val 1)) m.val m.le
  · exact dvd_zero _

omit pt in
private theorem inf_int (v : Place ℚ) (hv : v.IsInf) (x : ℤ) : v.abv (x : ℚ) = ‖x‖ := by
  cases v with
  | inf w => exact w.map_intCast _
  | fin v => exact (Place.not_isInf_fin _ hv).elim

private theorem cost [DecidableEq α] {T j : ℕ} (hj : 1 ≤ j)
    (hjT : (j : ℝ) ≤ 2 * u * T) (hjt : 3*j ≤ T)
    (a : α) (v : Place ℚ) (b : g.Row T j) (m : Mon σ j) :
    v.abv (g.S T j z a b m : ℚ) ≤ exp (((T : ℝ) - 3*j) * g.price z r a v +
      Gauge.arch v (19*u*T*h)) := by
  by_cases hv : v.IsInf
  · rw [price, inf_int v hv, Gauge.arch_eq (v := v) hv, Gauge.arch_eq (v := v) hv,
      inf_int v hv, Int.norm_eq_abs (eval z _), Real.log_abs]
    exact pt.norm_S hj hjT hjt a b m
  rw [price, Gauge.arch_eq_zero (v := v) hv, Gauge.arch_eq_zero (v := v) hv, add_zero, add_zero,
    show (T : ℝ) - 3*j = ((T - 3*j : ℕ) : ℝ) by rw [Nat.cast_sub hjt]; push_cast; rfl,
    Real.exp_nat_mul]
  obtain ⟨d, hd⟩ := dvd_S g T j z a b m
  rw [hd, Int.cast_mul, Int.cast_pow, map_mul, map_pow]
  exact (mul_le_of_le_one_right (pow_nonneg (v.abv.nonneg _) _)
    ((v.isNonarchimedean hv).apply_intCast_le_one (by simp) (by simp) (by simp))).trans
    (pow_le_pow_left₀ (v.abv.nonneg _) (Real.le_exp_log _) _)

end Plan.Point

theorem light_select [Finite α] {f : α → Place ℚ → ℝ}
    (hf : ∀ a, Gauge.Light (f a)) (a : Place ℚ → α) :
    Gauge.Light (fun v => f (a v) v) := by
  have h (a) : (Function.support (f a)).Finite := hf a
  change (Function.support (fun v => f (a v) v)).Finite
  exact (Set.finite_iUnion h).subset (fun v hv => Set.mem_iUnion.mpr ⟨a v, hv⟩)

theorem J_le {u : ℝ} (hu : 0 ≤ u) (T : ℕ) : (J u T : ℝ) ≤ 2*u*T :=
  Nat.floor_le (by positivity)

theorem three_J_le {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/100) (T : ℕ) :
    (3 : ℝ) * J u T ≤ T/2 := by
  linear_combination
    3 * J_le hu T + 6 * (T : ℝ) * hu' + 44/100 * (Nat.cast_nonneg (α := ℝ) T)

theorem three_J_le_nat {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/100) (T : ℕ) :
    3 * J u T ≤ T := by
  exact_mod_cast (three_J_le hu hu' T).trans (half_le_self (by positivity))

namespace Plan

theorem light_price [Finite α] (g : Plan σ α) (z : σ → ℤ)
    (r : ℝ) (a : Place ℚ → α) :
    Gauge.Light (fun v => g.price z r (a v) v) :=
  light_select (f := g.price z r) (fun _ =>
    ((Gauge.hasMean_log _).add (Gauge.hasMean_arch _)).light) a

namespace Point
variable {g : Plan σ α} {u k h r : ℝ} {z : σ → ℤ} (pt : g.Point u k h z r)
include pt

theorem upper [DecidableEq α] (hu : 0 < u) (hu' : u ≤ 1/100)
    (T : ℕ) (hj : 1 ≤ J u T)
    (a : α) (v : Place ℚ) (b : g.Row T (J u T)) (m : Mon σ (J u T)) :
    v.abv (g.S T (J u T) z a b m : ℚ) ≤ exp (Gauge.arch v (3*(T*h))) := by
  by_cases hv : v.IsInf
  · rw [inf_int v hv, Gauge.arch_eq (v := v) hv]
    refine (pt.norm_S hj (J_le hu.le T) (three_J_le_nat hu.le hu' T) a b m).trans
      (exp_le_exp.mpr ?_)
    have ht : (0 : ℝ) ≤ T - 3 * (J u T : ℝ) := sub_nonneg.mpr
      (by exact_mod_cast three_J_le_nat hu.le hu' T)
    have hh := pt.h_nn
    have hu'' : u ≤ 1/19 := by linarith only [hu']
    linear_combination
      ((T : ℝ)-3*(J u T : ℝ)) * pt.log_le a +
      ((T : ℝ)-3*(J u T : ℝ)) * pt.width_budget a +
      (19 * (T : ℝ) * h) * hu'' +
      6 * h * (Nat.cast_nonneg (α := ℝ) (J u T))
  rw [Gauge.arch_eq_zero (v := v) hv, exp_zero]
  exact (v.isNonarchimedean hv).apply_intCast_le_one (by simp) (by simp) (by simp)

theorem saving [Finite α] [DecidableEq α] (hu : 0 < u) (hu' : u ≤ 1/100)
    (T : ℕ) (hj : 1 ≤ J u T) :
    ∃ f : Place ℚ → ℝ, Gauge.Light f ∧ Gauge.mean f ≤ -u * (T*h) ∧
      ∀ v, ∃ a, ∀ b m,
        v.abv (g.S T (J u T) z a b m : ℚ) ≤ exp (f v) := by
  obtain ⟨a, ha⟩ := pt.saved
  have mean := ((g.light_price z r a).hasMean.const_mul ((T : ℝ) - 3*J u T)).add
    (Gauge.hasMean_arch (19*u*T*h))
  refine ⟨_, mean.light, ?_, fun v =>
    ⟨a v, pt.cost hj (J_le hu.le T) (three_J_le_nat hu.le hu' T) _ _⟩⟩
  rw [mean.eq]
  have ht : (0 : ℝ) ≤ T - 3 * (J u T : ℝ) := sub_nonneg.mpr
    (by exact_mod_cast three_J_le_nat hu.le hu' T)
  have hh := pt.h_nn
  linear_combination
    ((T : ℝ)-3*(J u T : ℝ)) * ha +
    (50*u*h) * three_J_le hu.le hu' T + (5*u*h) * (Nat.cast_nonneg (α := ℝ) T)

end Point
end Plan
end OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.Jacobian.PowerSplitting
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split OAI.NumberTheory.Transcendence.PolyAction MvPolynomial

variable {σ α ι K : Type} {p s : ℕ} [Fact p.Prime] [Field K]

private theorem normalize {Row Col : Type} [Fintype Row] [DecidableEq Col]
    {z : ι → σ → W p s K} {probe : ι → α → Matrix Row Col K}
    {first : α} {target : ι} {wd width degree radius cut : ℝ}
    {G : Matrix Col Row (WP σ s K)} {Φ : WP σ s K}
    (hlow : ¬ Low (wt p) cut (shift (z target) Φ))
    (hdeg : ∀ c r, Deg (wt p) wd (G c r))
    (hagree : ∀ i a c c', Jet (z i) width
      ((G * (probe i first).map (C (σ := σ × Fin s))) c c')
      ((G * (probe i a).map (C (σ := σ × Fin s))) c c'))
    (htar : ∀ c c', Jet (z target) width
      ((G * (probe target first).map (C (σ := σ × Fin s))) c c')
      (if c = c' then Φ else 0))
    (hw : radius + cut ≤ width) (hd : wd + radius ≤ degree) :
    OAI.NumberTheory.ABC.HasCert z probe first target degree radius := by
  unfold Low OnSupp at hlow
  push Not at hlow
  obtain ⟨m, hm, hcut⟩ := hlow
  rw [mem_support_iff] at hm
  change coeff m (shift (z target) Φ) ≠ 0 at hm
  rw [← waeval_invDeriv_self] at hm
  obtain ⟨A, ha, hinv⟩ := exists_jet_inverse (isUnit_iff_ne_zero.mpr hm) radius
  have hw' : radius ≤ width - (Finsupp.weight (wt p)) m :=
    le_sub_iff_add_le.mpr ((add_le_add le_rfl hcut.le).trans hw)
  let H : Matrix Col Row (WP σ s K) := G.map fun g => invDeriv p m g * A
  have product (Y : Matrix Row Col K) (c c' : Col) :
      (H * Y.map (C (σ := σ × Fin s))) c c' =
        invDeriv p m ((G * Y.map (C (σ := σ × Fin s))) c c') * A := by
    rw [Matrix.mul_apply, Matrix.mul_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_comm, mul_comm (G c r), Matrix.map_apply,
      ← smul_eq_C_mul (G c r), map_smul, smul_eq_C_mul, mul_assoc]
    rfl
  refine ⟨H, ?_, ?_, ?_⟩
  · have hd' : wd - (Finsupp.weight (wt p)) m ≤ wd :=
      sub_le_self _ (weight_nonneg (wt_nonneg _) _)
    exact fun c r => ((((hdeg c r).invDeriv m).mono hd').mul ha).mono hd
  · intro i a c c'
    rw [product, product]
    exact (((hagree i a c c').invDeriv m).mono hw').mul_right _
  · intro c c'
    rw [product]
    refine ((((htar c c').invDeriv m).mono hw').mul_right _).trans ?_
    rw [Matrix.one_apply]
    split
    · exact hinv
    · rw [map_zero, zero_mul]; exact Jet.of_eq rfl

private theorem pairing {Alt τ : Type} {J : ℕ} {d cut radius : ℝ}
    [Finite σ] [DecidableEq σ] [Fintype τ]
    {L : τ → ℕ} {z : ι → σ → W p s K} {D bound : ℝ}
    {probe : ι → Alt → Matrix (Σ t, Mon σ (L t)) (Mon σ J) K}
    {first : Alt} {target : ι}
    (x : ι → σ → K)
    (R : ι → Alt → τ → Mixed σ s K)
    (B : τ → Mixed σ s K)
    {Φ : WP σ s K}
    (hprobe : ∀ i ℓ t I m, C (probe i ℓ ⟨t, I⟩ m) =
      coeff m.val (R i ℓ t * ordShift (x i) (monomial I.val 1)))
    (hW : ∀ t, WittDeg p D (B t))
    (hL : ∀ t, (B t).totalDegree + J ≤ L t)
    (hΩ : ∀ i ℓ, Rect (z i) d J (∑ t, R i ℓ t * ordShift (x i) (B t)) (C Φ))
    (hlow : ¬ Low (wt p) cut (shift (z target) Φ))
    (hw : radius + cut ≤ d) (hd : D + radius ≤ bound) :
    OAI.NumberTheory.ABC.HasCert z probe first target bound radius := by
  let V (m : Mon σ J) : Mixed σ s K :=
    ordinary (translate (-x target) (monomial m.val 1))
  have hl (m : Mon σ J) : (V m).totalDegree ≤ J :=
    (totalDegree_ordinary _).trans ((totalDegree_translate_le ..).trans
      ((totalDegree_monomial_le ..).trans m.le))
  let G : Matrix (Mon σ J) (Σ t, Mon σ (L t)) (WP σ s K) :=
    .of fun m r => coeff r.2.val (B r.1 * V m)
  have product (i : ι) (ℓ : Alt) (m k : Mon σ J) :
      Jet (z i) d
        ((G * (probe i ℓ).map (C (σ := σ × Fin s))) m k)
        (coeff k.val (C Φ * ordShift (x i) (V m))) := by
    have hb (t : τ) : (B t * V m).totalDegree ≤ L t :=
      (totalDegree_mul ..).trans ((Nat.add_le_add_left (hl m) _).trans (hL t))
    have he := pairing_coeff (C ∘ x i) (R i ℓ) (fun t => B t * V m) hb k.val
      (fun r => C (probe i ℓ r k)) (fun t I => hprobe i ℓ t I k)
    simp only [map_mul, ← mul_assoc, ← Finset.sum_mul] at he
    exact (Jet.of_eq he).trans ((hΩ i ℓ).mul_right _ k.val k.le)
  refine normalize (G := G) hlow ?_ ?_ ?_ hw hd
  · exact fun m r => (((hW r.1).mul (.ordinary _)) r.2.val).mono (add_zero D).le
  · exact fun i ℓ m k => (product i first m k).trans (product i ℓ m k).symm
  · intro m k
    refine (product target first m k).trans ?_
    unfold V
    rw [← ordinary_translate, translate_translate, add_neg_cancel, translate_zero,
      AlgHom.id_apply, ordinary_monomial, map_one, C_mul_monomial, mul_one,
      coeff_monomial_apply]
    apply Jet.of_eq
    simp only [Mon.val_injective.eq_iff]

variable [NeZero s]

private theorem pair_cast (u : σ → ℤ) (h : MvPolynomial σ ℤ)
    (I m : σ →₀ ℕ) :
    let zw (j : σ) : W p s (ZMod p) := u j
    let x := center zw
    let h' := map (Int.castRingHom (ZMod p)) h
    C (σ := σ × Fin s)
        (Int.castRingHom (ZMod p) (AddMonoidAlgebra.coeff (translate u (h * monomial I 1)) m)) =
      AddMonoidAlgebra.coeff (ordShift x (ordinary h') * ordShift x (monomial I 1)) m := by
  intro zw x h'
  have hx : Int.castRingHom (ZMod p) ∘ u = x := by
    funext j
    simp only [Function.comp_apply, Int.coe_castRingHom, x, center, zw, map_intCast,
      ZMod.pow_card_pow]
  rw [← coeff_map, ← coeff_ordinary, map_translate, hx, ordinary_translate]
  rw [map_mul (map (Int.castRingHom (ZMod p))), map_monomial, map_one,
    map_mul ordinary, ordinary_monomial, map_one, map_mul]

private theorem move_base (q : MvPolynomial σ ℤ) (T : ℕ) :
    (aeval (basePow p s) (map (algebraMap ℤ (ZMod p)) q)) ^ T =
      aeval (fun i => (X (i, 0) : WP σ s (ZMod p))) q ^ (T * p ^ (s - 1)) := by
  rw [mul_comm T, pow_mul, ← iterateFrobenius_def, map_aeval, aeval_map_algebraMap,
    aeval_eq_eval₂Hom]
  rw [show RingHom.comp _ _ = algebraMap ℤ (WP σ s (ZMod p)) from Subsingleton.elim ..]
  rfl

variable [Fintype σ] {T : ℕ} {u E : ℝ}

private theorem encoded {b : ℝ} {j : ℕ} {R : WP σ s (ZMod p)}
    (q : MvPolynomial σ ℤ)
    (hM : Deg (wt p) (b * (T * P p s)) R)
    (hE : Deg (energy p) (E * (T * P p s)) R)
    (hf : Fintype.card σ ≤ T) (hj : 2*j ≤ T) :
    DisplacementEncoded p (2*j) (map (algebraMap ℤ (ZMod p)) (q ^ (T - 2*j)))
      ((E + 2) * (T * P p s)) ⌈b * T + 2*j*q.totalDegree⌉₊
      (C (aeval (fun i => X (i, 0)) q ^ (T * p ^ (s - 1)) * R)) := by
  let n := q.totalDegree
  have hd : (map (algebraMap ℤ (ZMod p)) q).totalDegree ≤ n :=
    Finset.sup_mono (support_map_subset ..)
  have hw : E * (T * P p s) + Fintype.card σ * P p s + P p s * ↑(2*j) ≤
      (E + 2) * (T * P p s) := by
    have := @P_nonneg p s
    linear_combination
      (P p s) * ((Nat.cast_le (α := ℝ)).mpr hf) +
      (P p s) * ((Nat.cast_le (α := ℝ)).mpr hj)
  have h := displacementEncoded_prod (b := fun _ : Unit => T) (n := fun _ => n)
    (M := b*T + T*n) (fun _ => hd)
    (by rw [Fintype.sum_unique, add_sub_cancel_right, mul_assoc]; exact hM) hE hw
  have he : b*T + T*n - ↑((T - 2*j) * n) = b*T + 2*j*n := by
    rw [Nat.cast_mul, Nat.cast_sub hj]; push_cast; ring
  rw [map_pow]
  simpa only [Fintype.prod_unique, Fintype.sum_unique, he, move_base] using h

theorem Plan.certificate [Fintype α] [DecidableEq α] [DecidableEq σ]
    (g : Plan σ α) {z : ι → σ → ℤ} {first : α} {target : ι}
    {degree radius : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1/100) (hf : Fintype.card σ ≤ T)
    (hd : (E + 3) * (T * (p : ℝ) ^ (s - 1)) ≤ degree)
    (hr : radius ≤ u * (T * (p : ℝ) ^ (s - 1))) :
    let D := T * p ^ (s - 1)
    let zw (i : ι) (t : σ) : W p s (ZMod p) := z i t
    ∀ Ψ : WP σ s (ZMod p),
    ¬ Low (wt p) (u * D) (shift (zw target) Ψ) →
    (∀ a, ∃ R : WP σ s (ZMod p),
      Deg (wt p) (g.K a * D) R ∧ Deg (energy p) (E * D) R ∧
      ∀ i, Jet (zw i) (2 * u * D)
        (aeval (fun i => X (i, 0)) (g.q a) ^ D * R) Ψ) →
    OAI.NumberTheory.ABC.HasCert zw (fun i a => (g.S T (J u T) (z i) a).map Int.cast)
      first target degree radius := by
  intro D zw Ψ hlow reps
  have e : (D : ℝ) = T * P p s := by rw [P, ← Nat.cast_pow, ← Nat.cast_mul]
  have hp : 0 < P p s := P_pos
  let j := J u T
  have hdj : 2 * u * D < P p s * (j + 1) := by
    rw [e, ← mul_assoc, mul_comm (P p s)]
    exact mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) hp
  have hj : 2*j ≤ T :=
    (Nat.mul_le_mul_right _ (by decide : 2 ≤ 3)).trans (three_J_le_nat hu hu' T)
  let x (i : ι) := center (zw i)
  let H (a : α) : Mixed σ s (ZMod p) :=
    ordinary (map (algebraMap ℤ (ZMod p)) (g.q a ^ (T - 2*j)))
  have factors (a : α) : ∃ B : Mixed σ s (ZMod p),
      WittDeg p ((E + 2) * D) B ∧
      B.totalDegree + j ≤ g.L T j a ∧
      ∀ i, Rect (zw i) (2 * u * D) j (ordShift (x i) (H a * B)) (C Ψ) := by
    obtain ⟨R, hM, hE, hz⟩ := reps a
    rw [e] at hM hE
    obtain ⟨B, hW, ht, hrect⟩ := encoded (g.q a) hM hE hf hj
    rw [← e] at hW
    refine ⟨B, hW, Nat.add_le_add ht le_rfl, fun i => ?_⟩
    refine (hrect.rect hdj (zw i)).trans ?_
    rw [ordShift_C]
    exact Rect.C (hz i)
  have hr' : radius ≤ u * D := by rw [e]; exact hr
  choose B hw ht hrect using factors
  refine pairing (d := 2 * u * D) x
    (fun i a t => if t = a then ordShift (x i) (H a) else 0)
    B ?_ hw ht ?_ hlow ?_ ?_
  · intro i a t I m
    rw [Matrix.map_apply, S, Matrix.of_apply]
    by_cases h : t = a
    · rw [ite_eq_left h, ite_eq_left h]
      exact pair_cast (z i) (g.q a ^ (T - 2*j)) I.val m.val
    · rw [ite_eq_right h, ite_eq_right h, zero_mul, coeff_zero_apply, Int.cast_zero, map_zero]
  · intro i a
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← map_mul]
    exact hrect a i
  · linear_combination hr'
  · have := hu'.trans (by norm_num : (1 : ℝ)/100 ≤ 1)
    refine le_trans ?_ hd
    change _ ≤ (E + 3) * (T * P p s)
    rw [← e]
    linear_combination hr' + (D : ℝ) * this

end OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.Jacobian.FiniteObstruction
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction

open OAI.NumberTheory.ABC OAI.NumberTheory.Transcendence.PolyAction NumberField Real Filter
open Fintype (card)

variable {σ α : Type} {u E : ℝ}

private theorem compare_L [Finite α] (g : Plan σ α) (hu : 0 < u) :
    ∃ k : ℕ, 0 < k ∧ ∀ (T : ℕ) (a : α),
      g.L T (J u T) a + 1 ≤ k * (J u T + 1) := by
  obtain ⟨M, hM⟩ := Finite.exists_le (fun a => g.K a / (2*u) + 2 * (g.q a).totalDegree + 4)
  obtain ⟨k, hk⟩ := exists_nat_gt (max M 0)
  refine ⟨k, Nat.cast_pos.mp ((le_max_right ..).trans_lt hk), fun T a => ?_⟩
  have hK := g.K_nn a
  have ht : (T : ℝ) ≤ ((J u T : ℝ) + 1) / (2*u) :=
    (le_div_iff₀' (by positivity)).mpr (Nat.lt_floor_add_one _).le
  apply (Nat.cast_le (α := ℝ)).mp
  unfold Plan.L
  push_cast
  have hc := (Nat.ceil_lt_add_one (a := g.K a * T + 2 * J u T * (g.q a).totalDegree)
    (by positivity)).le
  have hm := (hM a).trans ((le_max_left ..).trans hk.le)
  linear_combination
    hc + (g.K a) * ht + ((J u T : ℝ)+1) * hm +
    3 * (Nat.cast_nonneg (α := ℝ) (J u T)) +
    2 * (Nat.cast_nonneg (α := ℝ) (g.q a).totalDegree)

local instance [Nonempty α] (g : Plan σ α) (T j : ℕ) : Nonempty (g.Row T j) :=
  ⟨⟨Classical.ofNonempty, Classical.ofNonempty⟩⟩

variable [Fintype α] [Nontrivial α]

private def Fits [Fintype σ] (g : Plan σ α) (u : ℝ) (n : ℕ) : Prop :=
  ∃ growth : ℕ, ∀ᶠ T : ℕ in atTop, 1 ≤ J u T ∧
    card (g.Row T (J u T)) ≤ T ^ growth ∧
    card (Mon σ (J u T)) ≤ T ^ growth ∧
    log (card (g.Row T (J u T))) ≤ n + log (card (Mon σ (J u T)))

private theorem fits [Fintype σ] (g : Plan σ α) (hu : 0 < u) (hu' : u ≤ 1/100) :
    ∀ᶠ n : ℕ in atTop, Fits g u n := by
  obtain ⟨k, hk, hL⟩ := compare_L g hu
  let C := card α * k ^ card σ
  have hc : 0 < C := by unfold C; positivity
  filter_upwards [eventually_ge_atTop C] with n hn
  refine ⟨card σ + 1, ?_⟩
  filter_upwards [eventually_ge_atTop C,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/(2*u)))] with T hT hTu
  have hj : 1 ≤ J u T := Nat.le_floor (by
    rw [Nat.cast_one]
    exact (div_le_iff₀' (by positivity)).mp hTu)
  have ratio : card (g.Row T (J u T)) ≤ C * card (Mon σ (J u T)) := by
    unfold C
    rw [Fintype.card_sigma, mul_assoc, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun a _ => Rational.Probes.compare_card σ hk (hL T a)
  have col : card (Mon σ (J u T)) ≤ T ^ card σ := by
    have := three_J_le_nat hu.le hu' T
    exact (Mon.card_le ..).trans (Nat.pow_le_pow_left (by omega) _)
  rw [pow_succ']
  refine ⟨hj, ratio.trans (Nat.mul_le_mul hT col),
    col.trans (Nat.le_mul_of_pos_left _ (hc.trans_le hT)), ?_⟩
  refine (log_le_log (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_le.mpr ratio)).trans ?_
  rw [Nat.cast_mul, log_mul (by positivity) ((Nat.cast_pos.mpr Fintype.card_pos).ne')]
  exact add_le_add ((log_le_self (by positivity)).trans (Nat.cast_le.mpr hn)) le_rfl

private theorem gives {b : Scale} (seed : Seed b) [NeZero seed.s]
    (hu : 0 < u) (hu' : u ≤ 1/100)
    (halt : card α ≤ b.S) (hzeta : b.zeta ≤ u)
    (hd : E + 3 ≤ b.Cstar) (hr : b.rho ≤ u)
    (g : Plan seed.Axis α) (fits : Fits g u b.n)
    (pts : Set (seed.Axis → ℤ)) (covers : g.Covered seed.s E u pts)
    (r : Fin b.N → ℝ) (pt : ∀ i, g.Point u seed.k (seed.H i) (seed.z i) (r i))
    (mem : ∀ i, seed.z i ∈ pts) :
    seed.GivesProbes ℚ := by
  classical
  let sel := Finset.univ.image seed.z
  have hs (i) : seed.z i ∈ sel := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have sub : (sel : Set (seed.Axis → ℤ)) ⊆ pts := by
    intro _ hm
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hm
    exact mem i
  obtain ⟨growth, hg⟩ := fits
  refine ⟨growth, ((covers sel sub).and_eventually
    (hg.and (eventually_ge_atTop (card seed.Axis)))).mono ?_⟩
  rintro T ⟨freq, ⟨hj, hrow, hcol, aspect⟩, hT⟩
  have pos (i) : 0 < T * seed.H i :=
    have hk : 0 < seed.k := (exp_pos _).trans_le seed.k_lo
    mul_pos (Nat.cast_pos.mpr (Fintype.card_pos.trans_le hT))
      ((pow_pos hk _).trans_le (seed.H_ge_sq i))
  let first : α := Classical.ofNonempty
  let d : ProbeData ℚ b :=
    { Row := g.Row T (J u T)
      Col := Mon seed.Axis (J u T)
      Alt := α
      first := first
      another := exists_ne _
      halt := halt
      h := fun i => T * seed.H i
      h_pos := pos
      h_sep := by
        intro i j hij
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (seed.H_sep i j hij) (Nat.cast_nonneg _)
      probe := fun i a => (g.S T (J u T) (seed.z i) a).map Int.cast
      upper := fun i a v l m => by
        simpa only [Matrix.map_apply, map_intCast] using (pt i).upper hu hu' T hj a v l m
      saving := fun i => by
        obtain ⟨f, hf, hm, h⟩ := (pt i).saving hu hu' T hj
        refine ⟨f, hf, hm.trans (mul_le_mul_of_nonneg_right
          (neg_le_neg hzeta) (pos i).le), ?_⟩
        simpa only [Matrix.map_apply, map_intCast] using h
      disjoint := by
        intro i a ha l m hn m'
        rw [Matrix.map_apply, Plan.S, Matrix.of_apply] at hn ⊢
        by_cases he : l.1 = first
        · rw [ite_eq_right (he ▸ ha.symm), Int.cast_zero]
        · rw [ite_eq_right he, Int.cast_zero] at hn
          contradiction
      aspect := aspect }
  refine ⟨d, fun _ => rfl, hrow, hcol, freq.mono ?_⟩
  rintro p ⟨hp, Ψ, hlow, reps⟩
  let red : 𝓞 ℚ →+* ZMod p :=
    (Int.castRingHom _).comp Rat.ringOfIntegersEquiv.toRingHom
  refine ⟨hp, red, fun target => ?_⟩
  have hprobe : (fun i a => (d.probe i a).map red) =
      fun i a => (g.S T (J u T) (seed.z i) a).map Int.cast := by
    funext i a l m
    exact map_intCast red _
  rw [hprobe, mul_assoc, mul_assoc]
  refine g.certificate hu.le hu' hT (mul_le_mul_of_nonneg_right hd (by positivity))
    (mul_le_mul_of_nonneg_right hr (by positivity)) Ψ (hlow _ (hs target)) ?_
  intro a
  obtain ⟨R, hM, hE, hz⟩ := reps a
  exact ⟨R, hM, hE, fun i => hz _ (hs i)⟩

private theorem separated {P : ℝ → Prop} (h : ∃ᶠ x in atTop, P x) (a b : ℝ) :
    ∃ H : ℕ → ℝ, (∀ i, a ≤ H i ∧ P (H i)) ∧ ∀ i j, i < j → b * H i ≤ H j := by
  refine exists_seq_of_forall_finset_exists (fun x => a ≤ x ∧ P x) (fun x y => b*x ≤ y)
    (fun s _ => ?_)
  obtain ⟨c, hc⟩ := Finite.exists_le (fun x : s => b*x)
  obtain ⟨x, hx, hle⟩ := (h.and_eventually (eventually_ge_atTop (max a c))).exists
  obtain ⟨ha, hc'⟩ := max_le_iff.mp hle
  exact ⟨x, ⟨ha, hx⟩, fun y hy => (hc ⟨y, hy⟩).trans hc'⟩

theorem obstruction (h : FiniteObstruction) : Obstruction := by
  intro α _ _ s hne E u hs _ hu hu'
  obtain ⟨S, hS, halt, hs', hE, hsize⟩ := ((eventually_ge_atTop ((10 : ℝ)^10)).and
    ((eventually_ge_atTop (card α : ℝ)).and ((eventually_ge_atTop (s : ℝ)).and
    ((eventually_ge_atTop (E+3)).and (eventually_ge_atTop (1/u)))))).exists
  have h1 : 1 ≤ S := le_trans (by norm_num) hS
  filter_upwards [eventually_ge_atTop (exp (S^225))] with k hk
  intro σ _ _ g pts covers
  classical
  let Q := 2 ^ card σ
  have hq : card σ < Q := Nat.lt_two_pow_self
  have h2 : 2 ≤ Q := Nat.succ_le_of_lt (lt_of_le_of_lt Fintype.card_pos hq)
  have hd : ∃ᶠ n in atTop, Q^2 ∣ n := frequently_atTop.mpr fun m =>
    ⟨Q^2 * m, Nat.le_mul_of_pos_left _ (by positivity), dvd_mul_right ..⟩
  obtain ⟨n, hmult, hn, fit⟩ :=
    (hd.and_eventually ((eventually_ge_atTop 1).and (fits g hu hu'))).exists
  let b : Scale := ⟨S, hS, n, hn⟩
  by_contra! freq
  obtain ⟨H, hH, hsep⟩ := separated freq (max (k^2) (k * log (card σ))) b.separation
  choose z mem r pt using fun i => (hH i).2
  let seed : Seed b :=
    { s := s
      s_lo := hs
      s_hi := hs'
      Axis := σ
      Q := Q
      two_le_Q := h2
      power_two := ⟨_, rfl⟩
      card_le_Q := hq.le
      n_mult := hmult
      k := k
      k_lo := hk
      z := fun i => z i
      H := fun i => H i
      H_ge_sq := fun i => (max_le_iff.mp (hH i).1).1
      H_ge_log := fun i => (max_le_iff.mp (hH i).1).2
      H_sep := fun i j hij => hsep i j hij
      small := fun i => (pt i).small }
  let : NeZero seed.s := hne
  apply h b seed ℚ
  refine gives seed hu hu' halt ?_ ?_ ?_ g fit pts covers (fun i => r i)
    (fun i => pt i) (fun i => mem i)
  · exact (one_div_le (a := S) (by positivity) hu).mpr hsize
  · exact hE.trans (le_self_pow₀ h1 (by decide : 2 ≠ 0))
  · exact (one_div_le (a := S ^ 3) (by positivity) hu).mpr
      (hsize.trans (le_self_pow₀ h1 (by decide)))

end OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Rational.Evaluation
section
section

noncomputable section

namespace OAI.NumberTheory.ABC.Rational.Evaluation

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction

variable {σ : Type*} [Finite σ] {d : ℕ}

open scoped Classical in

def evalDet {R : Type*} [CommRing R] (x : Mon σ d → σ → R) : R :=
  (Matrix.of fun i ↦ evalVec d (x i)).det

lemma map_evalDet {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : Mon σ d → σ → R) : f (evalDet x) = evalDet (fun i ↦ f ∘ x i) := by
  classical
  rw [evalDet, evalDet, RingHom.map_det]
  congr 1
  ext i j
  exact map_evalVec f (x i) j

variable {K : Type*} [Field K]

lemma exists_evalDet (S : Set (σ → K))
    (hS : ∀ q : MvPolynomial σ K, q.totalDegree ≤ d → q ≠ 0 → ∃ x ∈ S, eval x q ≠ 0) :
    ∃ x : Mon σ d → σ → K, evalDet x ≠ 0 ∧ ∀ i, x i ∈ S := by
  classical
  have hspan := span_evalVec_of_test S d fun q hdeg h ↦ by
    by_contra hq
    obtain ⟨x, hx, hne⟩ := hS q hdeg hq
    exact hne (h x hx)
  obtain ⟨x, hx, b, hb⟩ := exists_basis_evalVec hspan
  refine ⟨x, ?_, hx⟩
  rw [evalDet, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit]
  exact (funext hb) ▸ b.linearIndependent

lemma avoids_of_evalDet (x : Mon σ d → σ → K) (hx : evalDet x ≠ 0)
    (q : MvPolynomial σ K) (hq : q ≠ 0) (hdeg : q.totalDegree ≤ d) :
    ∃ i, eval (x i) q ≠ 0 := by
  classical
  by_contra! h
  rw [evalDet, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det] at hx
  suffices coeffVec d q = 0 from hq (by rw [← fromCoeffs_coeffVec hdeg, this, map_zero])
  apply Matrix.mulVec_injective_of_isUnit hx
  rw [Matrix.mulVec_zero]
  funext i
  exact (dotProduct_comm (evalVec d (x i)) _).trans
    ((coeffVec_dotProduct _ hdeg).trans (h i))

end OAI.NumberTheory.ABC.Rational.Evaluation
end
end
end
end

-- Section Jac96
section
-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.Jacobian.ExceptionalPolynomial
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction

open OAI.NumberTheory.ABC.Witt Filter MvPolynomial
open scoped nonZeroDivisors

variable {τ : Type}

open OAI.NumberTheory.Transcendence.PolyAction OAI.NumberTheory.ABC.Rational.Evaluation

private theorem exists_integer_block [Finite τ] (S : Set (τ → ℤ)) (d : ℕ)
    (hS : ∀ g : MvPolynomial τ ℤ, g ≠ 0 → ∃ x ∈ S, eval x g ≠ 0) :
    ∃ x : Mon τ d → τ → ℤ, evalDet x ≠ 0 ∧ ∀ j, x j ∈ S := by
  letI : Algebra (MvPolynomial τ ℤ) (MvPolynomial τ ℚ) := MvPolynomial.algebraMvPolynomial
  let S' := (fun x => algebraMap ℤ ℚ ∘ x) '' S
  have h (q : MvPolynomial τ ℚ) (_ : q.totalDegree ≤ d) (hq : q ≠ 0) :
      ∃ x ∈ S', eval x q ≠ 0 := by
    obtain ⟨⟨g, b⟩, he⟩ := IsLocalization.surj (ℤ⁰.map (C (σ := τ))) q
    dsimp only at he
    have hg : g ≠ 0 := by
      intro e
      rw [e, map_zero] at he
      exact mul_ne_zero hq (IsLocalization.map_units _ b).ne_zero he
    obtain ⟨x, hx, hne⟩ := hS g hg
    refine ⟨_, ⟨x, hx, rfl⟩, fun e => hne ?_⟩
    apply (FaithfulSMul.algebraMap_injective ℤ ℚ)
    rw [map_eval, ← algebraMap_def, ← he, map_mul, e, zero_mul, map_zero]
  obtain ⟨y, hd, hy⟩ := exists_evalDet S' h
  choose x hx e using hy
  rw [← funext e, ← map_evalDet] at hd
  exact ⟨x, fun h0 => hd (by rw [h0, map_zero]), hx⟩

private theorem exceptional [Finite τ] {ι : Type} (l : Ultrafilter ι)
    (p : ι → ℕ) [∀ i, Fact (p i).Prime] (hp : Tendsto p l atTop)
    (bad : ι → (τ → ℤ) → Prop) {d : ℕ}
    (h : ∀ᶠ i in l, ∃ q : MvPolynomial τ (ZMod (p i)),
      q ≠ 0 ∧ q.totalDegree ≤ d ∧
      ∀ x, bad i x → eval (Int.castRingHom _ ∘ x) q = 0) :
    ∃ g : MvPolynomial τ ℤ, g ≠ 0 ∧
      ∀ x, eval x g ≠ 0 → ∀ᶠ i in l, ¬ bad i x := by
  simp only [Ultrafilter.eventually_not]
  by_contra! hn
  obtain ⟨x, hd, hx⟩ := exists_integer_block {x | ∀ᶠ i in l, bad i x} d (fun g hg => by
    obtain ⟨x, he, hx⟩ := hn g hg
    exact ⟨x, hx, he⟩)
  have hall : ∀ᶠ i in l, ∀ j, bad i (x j) := eventually_all.mpr hx
  obtain ⟨i, ⟨q, hq, hdeg, hz⟩, hi, hbig⟩ := (h.and (hall.and
    (hp.eventually (eventually_gt_atTop (evalDet x).natAbs)))).exists
  have hdet : evalDet (fun j => Int.castRingHom (ZMod (p i)) ∘ x j) ≠ 0 := by
    rw [← map_evalDet, Int.coe_castRingHom, ne_eq, CharP.intCast_eq_zero_iff _ (p i)]
    intro hdvd
    exact hbig.not_ge (by simpa using Int.natAbs_le_of_dvd_ne_zero hdvd hd)
  obtain ⟨j, hj⟩ := avoids_of_evalDet _ hdet q hq hdeg
  exact hj (hz _ (hi j))

private theorem shift_integer_rename {p s t : ℕ} [Fact p.Prime]
    {R : Type} [CommRing R] (h : s ≤ t) (x : τ → ℤ) (f : WP τ s R) :
    let j := Prod.map (id : τ → τ) (Fin.castLE h)
    shift (fun i => (x i : W p t R)) (rename j f) =
      rename j (shift (fun i => (x i : W p s R)) f) := by
  intro j
  unfold shift waeval
  rw [aeval_rename]; conv_rhs => rw [← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext ⟨i, k⟩
  simp only [map_intCast, Function.comp_apply, j, Prod.map_apply, id_eq]
  rw [← W.slot_trunc, ← W.slot_map, map_add, map_add, map_intCast, map_intCast]
  congr 2
  apply W.ext; intro r
  simp [wx]

variable {u B : ℝ}

private theorem project (τ : Type) [Fintype τ] (hu : 0 < u) (hB : 0 < B) (m : ℕ) :
    ∃ d, ∀ᶠ T : ℕ in atTop, ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      let D := T * p ^ m
      ∀ Ψ : WP τ (m+1) (ZMod p), Ψ ≠ 0 → Deg (wt p) (B * D) Ψ →
      ∃ q : MvPolynomial τ (ZMod p), q ≠ 0 ∧ q.totalDegree ≤ d ∧
        ∀ x : τ → ℤ, Low (wt p) (u * D)
            (shift (fun i => (x i : W p (m+1) (ZMod p))) Ψ) →
          eval (Int.castRingHom _ ∘ x) q = 0 := by
  obtain ⟨A, hA⟩ := exists_nat_gt (B/u + B)
  refine ⟨(OAI.NumberTheory.ABC.Zero.rise (Fintype.card τ))^[m+1] A, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with T hT
  filter_upwards [eventually_ge_atTop T, OAI.NumberTheory.ABC.Zero.projection (m+2) τ A] with p hp proj
  intro _ D Ψ hn hd
  let k := ⌈p/(u*T)⌉₊
  let j := Prod.map (id : τ → τ) (Fin.castLE (Nat.le_succ (m+1)))
  have hpow : rename j (Ψ ^ k) ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective _
      (Function.injective_id.prodMap (Fin.castLE_injective _)))).mpr (pow_ne_zero _ hn)
  have hdeg : k * (B * D) ≤ A * (p : ℝ) ^ (m+1) := by
    have h₁ : k*T ≤ p/u + (p : ℝ) := by
      rw [div_add' _ _ _ hu.ne', le_div_iff₀ hu]
      have h₂ : (k : ℝ) - 1 ≤ p/(u*T) :=
        sub_le_iff_le_add.mpr (Nat.ceil_lt_add_one (by positivity)).le
      rw [le_div_iff₀ (by positivity)] at h₂
      linear_combination h₂ + u * ((Nat.cast_le (α := ℝ)).mpr hp)
    unfold D
    push_cast
    linear_combination (B*(p : ℝ)^m) * h₁ + ((p : ℝ)^(m+1)) * hA.le
  obtain ⟨q, hq, hdegq, hz⟩ := proj _ hpow
    (((hd.pow k).rename (j := j) (v := wt p) (fun _ => le_rfl)).mono hdeg)
  refine ⟨q, hq, hdegq, fun x hx => ?_⟩
  have hbase : (Int.castRingHom (ZMod p) ∘ x) =
      fun i => ((x i : W p (m+2) (ZMod p))).slot 0 := by
    funext
    rw [← W.base_apply, map_intCast]
    rfl
  rw [hbase]
  apply hz
  unfold j
  rw [shift_integer_rename, map_pow]
  refine ((hx.pow k).rename (j := j) (v := wt p) (fun _ => le_rfl)).mono ?_
  have hk : p ≤ k * (u*T) := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  change (p : ℝ) ^ (m+1) ≤ _
  unfold D
  push_cast
  linear_combination ((p : ℝ)^m) * hk

private structure Sample (τ : Type) (m : ℕ) (B : ℝ)
    (P : (T p : ℕ) → [Fact p.Prime] → WP τ (m+1) (ZMod p) → Prop) where
  T : ℕ
  p : ℕ
  [prime : Fact p.Prime]
  Ψ : WP τ (m+1) (ZMod p)
  ne : Ψ ≠ 0
  deg : Deg (wt p) (B * ↑(T * p ^ m)) Ψ
  mem : P T p Ψ

local instance {τ : Type} {m : ℕ} {B : ℝ} {P : (T p : ℕ) → [Fact p.Prime] → WP τ (m+1) (ZMod p) → Prop} (w : Sample τ m B P) : Fact w.p.Prime := w.prime

private theorem curry_ev {ι : Type} {l : Filter ι} {tp : ι → ℕ × ℕ}
    (ht : Tendsto tp l (atTop.curry atTop)) {Q : ℕ → ℕ → Prop}
    (h : ∀ᶠ t in atTop, ∀ᶠ p in atTop, Q t p) :
    ∀ᶠ i in l, Q (tp i).1 (tp i).2 :=
  ht.eventually (p := fun x => Q x.1 x.2) (eventually_curry_iff.mpr h)

private theorem curry_fr {ι : Type} {l : Filter ι} {tp : ι → ℕ × ℕ}
    (ht : Tendsto tp l (atTop.curry atTop)) {Q : ℕ → ℕ → Prop}
    (h : ∃ᶠ i in l, Q (tp i).1 (tp i).2) :
    ∃ᶠ t in atTop, ∃ᶠ p in atTop, Q t p :=
  (frequently_curry_iff (fun x => Q x.1 x.2)).mp (ht.frequently h)

theorem select [Fintype τ] {m : ℕ}
    (hu : 0 < u) (hB : 0 < B)
    (P : (T p : ℕ) → [Fact p.Prime] → WP τ (m+1) (ZMod p) → Prop)
    (h : ∃ᶠ T : ℕ in atTop, ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime,
      let D := T * p ^ m
      ∃ Ψ : WP τ (m+1) (ZMod p), Ψ ≠ 0 ∧ Deg (wt p) (B * D) Ψ ∧ P T p Ψ) :
    ∃ g : MvPolynomial τ ℤ, g ≠ 0 ∧
      ∀ sel : Finset (τ → ℤ), (∀ x ∈ sel, eval x g ≠ 0) →
        ∃ᶠ T : ℕ in atTop, ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime,
          let D := T * p ^ m
          ∃ Ψ : WP τ (m+1) (ZMod p), P T p Ψ ∧ ∀ x ∈ sel,
            ¬ Low (wt p) (u * D) (shift (fun i => (x i : W p (m+1) (ZMod p))) Ψ) := by
  let tp (i : Sample τ m B P) := (i.T, i.p)
  let f := comap tp (atTop.curry atTop)
  have : f.NeBot := by
    apply comap_neBot_iff_frequently.mpr
    rw [frequently_curry_iff]
    refine h.mono fun T hT => hT.mono ?_
    rintro p ⟨hp, Ψ, hn, hd, hP⟩
    exact ⟨⟨T, p, Ψ, hn, hd, hP⟩, rfl⟩
  let l := Ultrafilter.of f
  have ht : Tendsto tp l (atTop.curry atTop) :=
    map_le_iff_le_comap.mpr (Ultrafilter.of_le f)
  have hp : Tendsto (@Sample.p τ m B P) l atTop := by
    intro s hs
    exact curry_ev ht (Q := fun _ p => p ∈ s) (Eventually.of_forall fun _ => hs)
  obtain ⟨d, hd⟩ := project τ hu hB m
  let bad (i : Sample τ m B P) (x : τ → ℤ) :=
    Low (wt i.p) (u * ↑(i.T * i.p ^ m))
      (shift (fun j => (x j : W i.p (m+1) (ZMod i.p))) i.Ψ)
  obtain ⟨g, hg, hx⟩ := exceptional (d := d) l Sample.p hp bad
    ((curry_ev ht hd).mono fun i hi => @hi i.prime i.Ψ i.ne i.deg)
  refine ⟨g, hg, fun sel hs => curry_fr ht ?_⟩
  have hall : ∀ᶠ i in l, ∀ x ∈ sel, ¬ bad i x :=
    (eventually_all_finset sel).mpr fun x he => hx x (hs x he)
  exact hall.frequently.mono fun i hi => ⟨i.prime, i.Ψ, i.mem, hi⟩

end OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
end
end

-- OpenAI math · OAI.NumberTheory.ABC.Rational.SignedDigits
section
section
noncomputable section

namespace OAI.NumberTheory.ABC.Rational.SignedDigits

open MvPolynomial Real OAI.NumberTheory.ABC.Rational.Probes

variable {ι : Type*} (len : ι → ℕ)

abbrev Vars := Option ((i : ι) × Option (Fin (len i)))

def readDigit (i : ι) : MvPolynomial (Vars len) ℤ :=
  X (some ⟨i, none⟩) * Digits.poly none (fun j => some ⟨i, some j⟩)

lemma degree_readDigit (i : ι) : (readDigit len i).totalDegree ≤ 1 + len i :=
  (totalDegree_mul ..).trans (add_le_add (totalDegree_X _).le (Digits.degree ..))

lemma realize (h : ℝ) (m : ι → ℤ) (hm : ∀ i, |(m i : ℝ)| < exp (len i * h)) :
    ∃ z : Vars len → ℤ, (∀ v, |(z v : ℝ)| ≤ exp h + 1) ∧
      ∀ i, eval z (readDigit len i) = m i := by
  have hnat (i) : ((m i).natAbs : ℝ) < exp (len i * h) := by simpa using hm i
  choose c hc using fun i => Digits.write (σ := Vars len) none (fun j => some ⟨i, some j⟩) (hnat i)
  let z : Vars len → ℤ
    | none => Digits.base h
    | some ⟨i, none⟩ => (m i).sign
    | some ⟨i, some j⟩ => (c i j).val
  refine ⟨z, ?_, fun i => ?_⟩
  · rintro (_ | ⟨i, _ | j⟩)
    · simpa [z] using Digits.base_le h
    · refine le_trans (b := 1) ?_ (le_add_of_nonneg_left (exp_pos h).le)
      rcases Int.sign_trichotomy (m i) with hl | hl | hl <;> simp [z, hl]
    · simpa [z] using (Nat.cast_le.mpr (c i j).isLt.le).trans (Digits.base_le h)
  · rw [readDigit, map_mul, eval_X, hc i z rfl (fun _ => rfl)]
    exact Int.sign_mul_natAbs _

end OAI.NumberTheory.ABC.Rational.SignedDigits
end
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.Jacobian.ObstructionBound
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.Transcendence.Arith Real Filter MvPolynomial
open OAI.NumberTheory.ABC.Rational.SignedDigits

variable {σ α τ : Type}

private abbrev Axis (l : σ → ℕ) := Vars l ⊕ σ

private def decode (l : σ → ℕ) (i : σ) : MvPolynomial (Axis l) ℤ :=
  rename Sum.inl (readDigit l i) + X (.inr i)

private def value {l : σ → ℕ} (z : Axis l → ℤ) (i : σ) : ℤ :=
  eval z (decode l i)

private theorem decode_degree (l : σ → ℕ) (i : σ) :
    (decode l i).totalDegree ≤ 1 + l i :=
  (totalDegree_add ..).trans (max_le
    ((totalDegree_rename_le ..).trans (degree_readDigit l i))
    ((totalDegree_X _).le.trans (Nat.le_add_right ..)))

private theorem digits {k : ℕ} (hk : 3 ≤ k) {r : ℝ} (hr : 5 * k ≤ r)
    {x : σ → ℤ} (hx : ∀ i, |(x i : ℝ)| ≤ exp (k * r)) :
    ∃ l : σ → ℕ, (∀ i, 1 + l i ≤ 2*k) ∧
      (∀ i, r * (1 + l i) ≤ log (x i) + 3*r) ∧
      ∃ z : Axis l → ℤ, value z = x ∧ ∀ j, |(z j : ℝ)| + 1 ≤ exp r := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hr' : 0 < r := by linarith only [hk', hr]
  have bounds (i) : 0 ≤ log (x i) ∧ log (x i) ≤ k*r := by
    by_cases h : x i = 0
    · simp only [h, Int.cast_zero, log_zero]; constructor <;> positivity
    rw [← Real.log_abs]
    have h1 : (1 : ℝ) ≤ |(x i : ℝ)| := by exact_mod_cast Int.one_le_abs h
    exact ⟨log_nonneg h1, (Real.log_le_iff_le_exp (by positivity)).mpr (hx i)⟩
  let l (i : σ) := ⌊log (x i) / r⌋₊ + 2
  have hl (i) : 1 + l i ≤ 2*k := by
    have h := Nat.floor_le_of_le ((div_le_iff₀ hr').mpr (bounds i).2)
    unfold l
    omega
  refine ⟨l, hl, fun i => ?_, ?_⟩
  · unfold l
    push_cast
    linear_combination (le_div_iff₀ hr').mp (Nat.floor_le (div_nonneg (bounds i).1 hr'.le))
  have hm (i) : |(x i : ℝ)| < exp (l i * (r-2)) := by
    refine (le_exp_log _).trans_lt (exp_lt_exp.mpr ?_)
    rw [Real.log_abs]
    have h1 : (1 : ℝ) + l i ≤ 2*k := by exact_mod_cast hl i
    unfold l at h1 ⊢
    push_cast at h1 ⊢
    linear_combination
      (div_lt_iff₀ hr').mp (Nat.lt_floor_add_one (log (x i)/r)) + 2*h1 + hr + hk'
  obtain ⟨z, hz, he⟩ := realize l (r-2) x hm
  refine ⟨Sum.elim z 0, funext fun i => ?_, ?_⟩
  · rw [value, decode, map_add, eval_rename, eval_X, Sum.elim_inr, Pi.zero_apply, add_zero]
    exact he i
  rintro (j | j)
  · rw [Sum.elim_inl]
    refine (add_le_add (hz j) le_rfl).trans ?_
    conv_rhs => rw [← sub_add_cancel r 2, Real.exp_add]
    linear_combination
      Real.exp (r-2) * Real.add_one_le_exp 2 +
      2 * Real.one_le_exp (show 0 ≤ r - 2 by linarith only [hk', hr])
  · simp only [Sum.elim_inr, Pi.zero_apply, Int.cast_zero, abs_zero, zero_add]
    exact Real.one_le_exp hr'.le

private theorem eval_plan {l : σ → ℕ} (z : Axis l → ℤ) (q : MvPolynomial σ ℤ) :
    eval z (bind₁ (decode l) q) = eval (value z) q :=
  aeval_bind₁ z (decode l) q

section

variable {p s : ℕ} [Fact p.Prime]

private def F (p s : ℕ) [Fact p.Prime] (l : σ → ℕ) (i : σ) :
    MvPolynomial (Axis l) (W p s (ZMod p)) :=
  MvPolynomial.map (Int.castRingHom _) (decode l i)

private def subst (p s : ℕ) [Fact p.Prime] (l : σ → ℕ) :
    WP σ s (ZMod p) →ₐ[ZMod p] WP (Axis l) s (ZMod p) :=
  waeval fun i => expandW (F p s l i)

private theorem eval_F {l : σ → ℕ} (z : Axis l → ℤ) (i : σ) :
    eval (fun j => (z j : W p s (ZMod p))) (F p s l i) = value z i := by
  simpa only [F, value, Function.comp_def, Int.coe_castRingHom] using
    (map_eval (Int.castRingHom (W p s (ZMod p))) z (decode l i)).symm

private theorem map_subst_var {A : Type} [CommRing A] [Algebra (ZMod p) A]
    {l : σ → ℕ} (Y : Axis l → W p s A) (i : σ) :
    W.map (waeval Y) (expandW (F p s l i)) = aeval Y (decode l i) := by
  rw [map_waeval_expandW, F, eval₂Hom_map_hom, aeval_eq_eval₂Hom]
  rw [show RingHom.comp _ _ = algebraMap ℤ (W p s A) from Subsingleton.elim ..]

private theorem subst_base [NeZero s] (l : σ → ℕ) (q : MvPolynomial σ ℤ) :
    subst p s l (aeval (fun i => X (i, 0)) q) =
      aeval (fun j => X (j, 0)) (bind₁ (decode l) q) := by
  rw [aeval_bind₁]
  induction q using MvPolynomial.induction_on with
  | C z => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | mul_X f i hf =>
    rw [map_mul, map_mul, hf, map_mul]
    congr 1
    rw [aeval_X, aeval_X, subst, waeval_X, ← W.base_apply, base_expandW,
      F, MvPolynomial.map_map, rename_eq_aeval,
      show RingHom.comp _ _ = algebraMap ℤ (ZMod p) from Subsingleton.elim ..,
      aeval_map_algebraMap]
    rfl

private theorem eval_increment {R : Type} [CommRing R] {l : σ → ℕ}
    (z : Axis l → ℤ) (Y : Axis l → R) (hY : ∀ j, Y (.inl j) = 0) (i : σ) :
    aeval (fun j => (z j : R) + Y j) (decode l i) = value z i + Y (.inr i) := by
  have h : aeval (fun j => (z j : R)) (decode l i) = value z i := by
    rw [value]
    exact (comp_aeval_apply _ (Algebra.ofId ℤ R) _).symm
  rw [← h]
  unfold decode
  simp only [map_add, aeval_rename, aeval_X, Function.comp_def, hY, add_zero, add_assoc]

private theorem low_of_subst {l : σ → ℕ} (z : Axis l → ℤ)
    {pr : τ → σ} (hinj : Function.Injective pr)
    {Ψ : WP τ s (ZMod p)} {b : ℝ}
    (h : Low (wt p) b (shift (fun j => (z j : W p s (ZMod p)))
      (subst p s l (rename (Prod.map pr id) Ψ)))) :
    Low (wt p) b (shift (fun i => (value z (pr i) : W p s (ZMod p))) Ψ) := by
  let Y : Axis l → W p s (WP τ s (ZMod p)) :=
    Sum.elim 0 (Function.extend pr wx 0)
  have hY (j) : WLow (wt p) 1 (Y j) := by
    cases j with
    | inl => exact WLow.zero
    | inr i =>
      rw [show Y (.inr i) = Function.extend pr wx 0 i from rfl]
      by_cases he : ∃ a, pr a = i
      · obtain ⟨a, rfl⟩ := he
        rw [hinj.extend_apply]
        exact WLow.wx
      rw [Function.extend_apply' _ _ _ he]
      exact WLow.zero
  have hh := h.waeval_wt hY
  rw [waeval_shift, subst, algHom_waeval] at hh
  simp only [map_subst_var, map_intCast, eval_increment z Y (fun _ => rfl)] at hh
  rw [waeval, aeval_rename] at hh
  simpa only [shift, waeval, Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq,
    Y, Sum.elim_inr, hinj.extend_apply, map_intCast] using hh

variable [Fintype σ] [DecidableEq σ]

private theorem combine {R : WP σ s (ZMod p)} {c : σ → ℝ} {D : ℕ}
    (h : ∀ i, Deg (scaledWt p (Pi.single i (1 : ℝ))) (c i * D) R)
    (w : σ → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Deg (scaledWt p w) ((∑ i, w i * c i) * D) R := by
  intro m hm
  rw [Finset.sum_mul]
  have hh (i : σ) : Finsupp.weight (w i • scaledWt p (Pi.single i (1 : ℝ))) m ≤
      w i * c i * D := by
    rw [mul_assoc]
    exact (h i).scaled (hw i) m hm
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (fun i _ => hh i))
  simp only [Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [scaledWt, Pi.single_apply, ite_mul, mul_ite]

private theorem subst_bounds {m : ℕ} {R : WP σ (m+1) (ZMod p)} {c : σ → ℝ} {D : ℕ}
    {L : ℝ} (l : σ → ℕ)
    (h : ∀ i, Deg (scaledWt p (Pi.single i (1 : ℝ))) (c i * D) R)
    (hc : (∑ i, c i) ≤ L) :
    Deg (wt p) ((∑ i, (1 + (l i : ℝ)) * c i) * D) (subst p (m+1) l R) ∧
    Deg (energy p) ((m * L) * D) (subst p (m+1) l R) := by
  constructor
  · refine (combine h (fun i => 1 + (l i : ℝ)) (by intro; positivity)).waeval_scaled ?_
    intro i
    unfold F
    exact (((Deg.total _).mono (by exact_mod_cast decode_degree l i)).map _).expandW
  · have hd : Deg (wt p) (L * D) R := by
      have hw : scaledWt p (fun _ : σ => 1) = wt (s := m+1) p := by funext; simp [scaledWt]
      refine Deg.mono ?_ (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg D))
      simpa only [hw, one_mul] using combine h (fun _ => 1) (fun _ => zero_le_one)
    have he := hd.to_energy
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, ← mul_assoc] at he
    exact he.waeval_energy (fun _ => WEnergy.expandW _)

end

variable [Fintype σ]

private structure Scheme (σ α : Type) [Fintype σ] where
  q : α → MvPolynomial σ ℤ
  c : α → σ → ℝ
  L : ℝ
  hL : 1 ≤ L
  c_nn : ∀ a i, 0 ≤ c a i
  c_le : ∀ a, ∑ i, c a i ≤ L
  q_le : ∀ a, (q a).totalDegree ≤ L

namespace Scheme

variable {u : ℝ} (s : Scheme σ α)

private def plan (l : σ → ℕ) : Plan (Axis l) α where
  q a := bind₁ (decode l) (s.q a)
  K a := ∑ i, (1 + (l i : ℝ)) * s.c a i
  K_nn a := Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (s.c_nn a i)

private theorem cover [DecidableEq σ] [Fintype τ] {m : ℕ} {δ B : ℝ}
    {pr : τ → σ} {pts : ℕ → Set (σ → ℤ)} (hinj : Function.Injective pr)
    (hu : 0 < u) (hd : 2 * u ≤ δ) (hB : 0 < B)
    (h : ∃ᶠ T : ℕ in atTop, ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime,
      let D := T * p ^ m
      ∃ Ψ : WP τ (m+1) (ZMod p), Ψ ≠ 0 ∧ Deg (wt p) (B * D) Ψ ∧
        Reps (pts p) s.q s.c D δ (rename (Prod.map pr id) Ψ)) :
    ∃ g : MvPolynomial τ ℤ, g ≠ 0 ∧
      ∀ l, (s.plan l).Covered (m+1) (m*s.L) u (value ⁻¹' {x |
        (∀ᶠ p in atTop, p.Prime → x ∈ pts p) ∧ eval (x ∘ pr) g ≠ 0}) := by
  classical
  obtain ⟨g, hg, select⟩ := select hu hB (m := m) (fun T p _ Ψ =>
    Reps (pts p) s.q s.c (T*p^m) δ (rename (Prod.map pr id) Ψ)) h
  refine ⟨g, hg, fun l sel hs => ?_⟩
  have hf := select (sel.image (fun z => value z ∘ pr)) (by
    intro _ hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    exact (hs hz).2)
  have ev : ∀ᶠ p in atTop, ∀ z ∈ sel, p.Prime → value z ∈ pts p :=
    (eventually_all_finset sel).mpr fun _ hz => (hs hz).1
  refine hf.mono fun T hT => (hT.and_eventually ev).mono ?_
  rintro p ⟨⟨hp, Ψ, reps, hlow⟩, hpts⟩
  rw [Nat.add_sub_cancel]
  refine ⟨hp, subst p (m+1) l (rename (Prod.map pr id) Ψ), fun z hz => ?_, fun a => ?_⟩
  · exact mt (low_of_subst z hinj)
      (hlow (value z ∘ pr) (Finset.mem_image_of_mem _ hz))
  · obtain ⟨R, hR, hjet⟩ := reps a
    obtain ⟨hw, he⟩ := subst_bounds l hR (s.c_le a)
    refine ⟨subst p (m+1) l R, hw, he, fun z hz => ?_⟩
    rw [show (s.plan l).q a = bind₁ _ (s.q a) from rfl, ← subst_base, ← map_pow, ← map_mul]
    apply Jet.expandW
    simp only [eval_F]
    exact (hjet (value z) (hpts z hz hp.out)).mono
      (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _))

variable {l : σ → ℕ} {k : ℕ} {r ε : ℝ}

private theorem budget_le (hl : ∀ i, 1 + l i ≤ 2*k) (a : α) :
    (s.plan l).K a ≤ 2 * k * s.L := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (s.c_le a) (by positivity : 0 ≤ 2 * (k : ℝ)))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (by exact_mod_cast hl i) (s.c_nn a i)

private theorem deg_le (hl : ∀ i, 1 + l i ≤ 2*k) (a : α) :
    ((s.plan l).q a).totalDegree ≤ 2 * k * s.L := by
  rw [mul_comm _ s.L]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (s.q_le a) (by positivity : 0 ≤ 2 * (k : ℝ)))
  exact_mod_cast totalDegree_bind₁_le (fun i => (decode_degree l i).trans (hl i)) (s.q a)

private theorem price_le [Finite α] {z : Axis l → ℤ} (hr : 0 ≤ r)
    (hl : ∀ i, r * (1 + l i) ≤ log (value z i) + 3*r)
    (a : Place ℚ → α) :
    (Gauge.mean fun v => (s.plan l).price z r (a v) v) ≤
      (Gauge.mean fun v => charge s.q s.c (value z) (a v) v) + 3*r*s.L := by
  have hc := light_select (f := charge s.q s.c (value z))
    (fun _ => ((Gauge.hasMean_log _).add (Gauge.hasMean_arch _)).light) a
  refine ((s.plan l).light_price z r a).hasMean.le
    (hc.hasMean.add (Gauge.hasMean_arch _)) (fun v => ?_)
  simp only [Plan.price, plan, charge, eval_plan, add_assoc, ← Gauge.arch_add]
  refine add_le_add le_rfl (Gauge.arch_mono _ ?_)
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (s.c_le (a v)) (by positivity : 0 ≤ 3*r)))
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have := s.c_nn (a v) i
  linear_combination (s.c (a v) i) * hl i

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

private theorem charge_ge [Finite α] (hk : 3 ≤ k) (hr : 0 ≤ r)
    (hl : ∀ i, 1 + l i ≤ 2*k)
    (z : Axis l → ℤ)
    (hcost : ∀ i, r * (1 + l i) ≤ log (value z i) + 3*r)
    (hz : ∀ j, |(z j : ℝ)| + 1 ≤ exp r)
    (hne : ∀ a, eval (value z) (s.q a) ≠ 0)
    (norm : ∀ a, ‖(s.plan l).q a‖ ≤ exp r)
    (a : Place ℚ → α) :
    let h := 4 * k * s.L * r
    1 ≤ u*h → ¬ (s.plan l).Point u k h z r →
      -(50*u)*h - 3*r*s.L ≤ Gauge.mean fun v => charge s.q s.c (value z) (a v) v := by
  intro h floor np
  by_contra! hx
  apply np
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (by omega)
  have h1 : r ≤ k * s.L * r := le_mul_of_one_le_left hr (one_le_mul_of_one_le_of_one_le hk' s.hL)
  have hw : r ≤ h := by
    unfold h
    linear_combination 4*h1 + 3*hr
  have gap : 2*k*s.L*r + r ≤ h := by
    unfold h
    linear_combination 2*h1 + hr
  have hw' := (le_add_of_nonneg_right hr).trans gap
  refine ⟨floor, ?_, hr, hw, hz, ?_, ?_, ?_, ?_, a, ?_⟩
  · intro i
    refine ((le_add_of_nonneg_right zero_le_one).trans (hz i)).trans (exp_le_exp.mpr ?_)
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < k)]
    unfold h
    linear_combination 8 * r * (k : ℝ) * s.hL + 7 * (k : ℝ) * hr
  · intro b
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (s.deg_le hl b) hr).trans hw'
  · intro b
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (s.budget_le hl b) hr).trans hw'
  · simpa only [plan, eval_plan] using hne
  · intro b
    refine (norm_translate_le hr hz _).trans ?_
    refine (mul_le_mul_of_nonneg_right (norm b) (exp_pos _).le).trans ?_
    rw [← exp_add, add_comm]
    exact exp_le_exp.mpr ((add_le_add (mul_le_mul_of_nonneg_right (s.deg_le hl b) hr)
      le_rfl).trans gap)
  · exact (s.price_le hr hcost a).trans (le_sub_iff_add_le.mp hx.le)

private theorem finish [Fintype α] [Nontrivial α] (ob : Obstruction)
    {t : ℕ} [NeZero t] (ht : 10^6 ≤ t) {E : ℝ} (hE : 0 ≤ E)
    (hu : 0 < u) (hu' : u ≤ 1/100) (he : 0 < ε) (hes : 200*u*s.L ≤ ε/2)
    (points : Set (σ → ℤ))
    (covered : ∀ l, (s.plan l).Covered t E u (value ⁻¹' points)) :
    ∀ᶠ H in atTop, ∀ x ∈ points,
      (∀ i, |(x i : ℝ)| ≤ exp H) → (∀ a, eval x (s.q a) ≠ 0) →
      ∀ a : Place ℚ → α, -ε * H ≤ Gauge.mean fun v => charge s.q s.c x (a v) v := by
  obtain ⟨k, hk, hek, no⟩ := ((eventually_ge_atTop 3).and (tendsto_natCast_atTop_atTop.eventually
    ((eventually_ge_atTop (3*s.L/(ε/2))).and
      (ob (α := α) t E u ht hE hu hu')))).exists
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hL := s.hL
  let h (r : ℝ) := 4*k*s.L*r
  have th : Tendsto h atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) tendsto_id
  have hf : {l : σ → ℕ | ∀ i, l i ≤ 2*k}.Finite :=
    Set.Finite.pi' (t := fun _ => Set.Iic (2*k)) (fun _ => Set.finite_Iic _)
  have hno : ∀ᶠ r in atTop, ∀ l ∈ {l : σ → ℕ | ∀ i, l i ≤ 2*k},
      (∀ a, ‖(s.plan l).q a‖ ≤ exp r) ∧
      ∀ z ∈ value ⁻¹' points, ∀ b, ¬ (s.plan l).Point u k (h r) z b :=
    (eventually_all_finite hf).mpr fun l _ =>
      (eventually_all.mpr (fun _ => tendsto_exp_atTop.eventually (eventually_ge_atTop _))).and
        (th.eventually (no (s.plan l) _ (covered l)))
  filter_upwards [(tendsto_id.atTop_div_const hk').eventually (hno.and
    ((eventually_ge_atTop (5 * (k : ℝ))).and
      ((th.const_mul_atTop hu).eventually (eventually_ge_atTop 1))))] with H good
  let r := H/k
  obtain ⟨hn, hr, floor⟩ := good
  have eq : H = k*r := (mul_div_cancel₀ H hk'.ne').symm
  rw [eq]
  intro x hx hb hne a
  obtain ⟨l, hl, hcost, z, rfl, hz⟩ := digits hk hr hb
  obtain ⟨norm, np⟩ := hn l (fun i => (Nat.le_add_left ..).trans (hl i))
  have hr' : 0 ≤ r := le_trans (by positivity) hr
  refine le_trans ?_ (s.charge_ge hk hr' hl z hcost hz hne norm a floor (np z hx _))
  rw [div_le_iff₀ (by positivity : 0 < ε/2)] at hek
  linear_combination (k : ℝ) * r * hes + r * hek

end Scheme

theorem arithmeticObstruction (obs : OAI.NumberTheory.ABC.FiniteObstruction) : ArithmeticObstruction := by
  intro σ α τ _ _ _ _ _ pr hinj pts q c hcnn m δ B hm hd hB h ε he
  obtain ⟨L, hL, hc, hq⟩ : ∃ L : ℝ, 1 ≤ L ∧ (∀ a, ∑ i, c a i ≤ L) ∧
      ∀ a, ((q a).totalDegree : ℝ) ≤ L :=
    ((eventually_ge_atTop 1).and
      ((eventually_all.mpr (fun _ => eventually_ge_atTop _)).and
        (eventually_all.mpr (fun _ => eventually_ge_atTop _)))).exists
  let s : Scheme σ α := ⟨q, c, L, hL, hcnn, hc, hq⟩
  obtain ⟨u, hu, hu', hud, hue⟩ :
      ∃ u : ℝ, 0 < u ∧ u ≤ 1/100 ∧ 2*u ≤ δ ∧ 200*u*L ≤ ε/2 := by
    let u := min (1/100) (min (δ/2) (ε/2/(200*L)))
    refine ⟨u, by unfold u; positivity, min_le_left .., ?_, ?_⟩
    · exact (le_div_iff₀' (by norm_num : (0 : ℝ) < 2)).mp
        ((min_le_right ..).trans (min_le_left ..))
    · rw [mul_comm 200, mul_assoc, ← le_div_iff₀ (by positivity : 0 < 200*L)]
      exact (min_le_right ..).trans (min_le_right ..)
  obtain ⟨g, hg, covered⟩ := s.cover (m := m) (pts := pts) hinj hu hud hB h
  refine ⟨g, hg, eventually_atTop.mp ?_⟩
  filter_upwards [s.finish (obstruction obs) hm (E := m*L) (by positivity)
    hu hu' he hue _ covered] with H hh
  exact fun x hp hb hx => hh x ⟨hp, hx⟩ hb

end OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
end
end
end

-- Section Jac99
section
-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.Jacobian.WittRetraction
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ : Type} {p s : ℕ} [Fact p.Prime]

private def jetIdeal (z : σ → W p s (ZMod p)) (b : ℝ) : Ideal (WP σ s (ZMod p)) :=
  { add_mem' {g h} hg hh := by
      change Jet _ _ _ _
      simpa only [add_zero] using Jet.add hg hh
    carrier := {g | Jet z b g 0}
    zero_mem' := Jet.refl _
    smul_mem' r _ hg := by
      change Jet _ _ _ _
      simpa only [smul_eq_mul, mul_zero] using Jet.mul_left hg r }

private lemma jet_test {z : σ → W p s (ZMod p)} {b : ℝ} {F G : (WP σ s (ZMod p))}
    (h : ∀ (T : Type) [CommRing T] [CharP T p] [Algebra (ZMod p) T] (x : σ → W p s T),
      (∀ g₁ g₂ : (WP σ s (ZMod p)), Jet z b g₁ g₂ → waeval x g₁ = waeval x g₂) →
      waeval x F = waeval x G) : Jet z b F G := by
  let T := (WP σ s (ZMod p)) ⧸ jetIdeal z b
  let π : (WP σ s (ZMod p)) →ₐ[(ZMod p)] T := Ideal.Quotient.mkₐ (ZMod p) _
  have hπ {f g} : π f = π g ↔ Jet z b f g :=
    Ideal.Quotient.eq.trans Jet.sub_zero_iff
  apply hπ.mp
  cases subsingleton_or_nontrivial T
  · exact Subsingleton.elim ..
  have := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod p) T) p (Fact.out : p.Prime).ne_zero
  rw [algHom_eq_waeval p π, algHom_eq_waeval p π G]
  exact h T _ fun g₁ g₂ hg => by rw [← algHom_eq_waeval, ← algHom_eq_waeval]; exact hπ.mpr hg

private def wtNat (p : ℕ) (m : σ × Fin s →₀ ℕ) : ℕ :=
  Finsupp.weight (fun i => p ^ i.2.val) m

omit [Fact p.Prime] in
private lemma cast_wtNat (m : σ × Fin s →₀ ℕ) :
    (wtNat p m : ℝ) = Finsupp.weight (wt p) m := by
  unfold wt; simp [wtNat, ← weight_natCast]

private lemma scale {T : Type} [CommRing T] [Algebra (ZMod p) T]
    (m : σ × Fin s →₀ ℕ) (a : T) (y : σ → W p s T) :
    waeval (fun i => W.teich a * y i) (monomial m (1 : (ZMod p))) =
      a ^ wtNat p m * waeval y (monomial m (1 : (ZMod p))) := by
  rw [waeval_monomial, waeval_monomial, map_one, one_mul, one_mul]
  simp only [W.slot_teich_mul, mul_pow, Finset.prod_mul_distrib, Finsupp.prod, ← pow_mul,
    Finset.prod_pow_eq_pow_sum]
  simp [wtNat, Finsupp.weight_apply, Finsupp.sum, mul_comm]

private def cut (f : (WP σ s (ZMod p))) (d : (WP σ s (ZMod p))) (e : σ → W p s (WP σ s (ZMod p))) (b : ℝ) : (WP σ s (ZMod p)) :=
  ∑ m ∈ invSupport p f, if wtNat p m ≤ ⌊b⌋₊ then
    invDeriv p m f * (d ^ (⌊b⌋₊ - wtNat p m) * waeval e (monomial m (1 : (ZMod p))))
    else 0

private lemma deg_cut {v : σ → ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    {f d : (WP σ s (ZMod p))} {e : σ → W p s (WP σ s (ZMod p))} (b : ℝ) {B C : ℝ}
    (hf : Deg (scaledWt p v) B f)
    (hd : Deg (wt p) C d) (he : ∀ i, WDeg (wt p) C (e i)) :
    Deg (scaledWt p v) (B + ⌊b⌋₊ * C) (cut f d e b) := by
  refine Deg.sum fun m _ => ?_
  split
  · rename_i hm
    apply Deg.mul
    · exact (hf.invDeriv_scaled m).mono (sub_le_self _
        (weight_nonneg (scaledWt_nonneg p hv0) m))
    apply Deg.mono_weight (w := wt p) (h := fun i =>
      mul_le_of_le_one_left (wt_nonneg p _) (hv1 i.1))
    have hmono : Deg (scaledWt p (fun _ => C)) (C * wtNat p m) (monomial m (1 : (ZMod p))) :=
      Deg.monomial (by rw [cast_wtNat, ← weight_smul]; exact le_rfl)
    refine ((hd.pow _).mul (hmono.waeval_scaled he)).mono ?_
    rw [Nat.cast_sub hm]
    exact le_of_eq (by ring)
  · exact Deg.zero

private lemma eval_cut (f d : (WP σ s (ZMod p))) (e : σ → W p s (WP σ s (ZMod p))) (b : ℝ) {z : σ → W p s (ZMod p)}
    (he : ∀ i, WLow (wt p) 1 (W.map (shift z) (e i)))
    {T : Type} [CommRing T] [Algebra (ZMod p) T] (x : σ → W p s T)
    (hx : ∀ g₁ g₂ : (WP σ s (ZMod p)), Jet z b g₁ g₂ → waeval x g₁ = waeval x g₂)
    {a : T} (ha : waeval x d * a = 1) :
    waeval x (cut f d e b) =
      waeval x d ^ ⌊b⌋₊ *
        waeval (x + fun i => W.teich a * W.map (waeval x) (e i)) f := by
  rw [cut, map_sum, waeval_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [scale, ← algHom_waeval]
  split
  · rename_i hm
    have h : waeval x d ^ ⌊b⌋₊ * a ^ wtNat p m = waeval x d ^ (⌊b⌋₊ - wtNat p m) := by
      nth_rw 1 [← Nat.sub_add_cancel hm]; rw [pow_add, mul_assoc, ← mul_pow, ha, one_pow, mul_one]
    rw [map_mul, map_mul, map_pow, ← h]; ac_rfl
  · rename_i hm
    have hw : b < Finsupp.weight (wt p) m := by
      rw [← cast_wtNat]
      exact lt_of_not_ge fun h => hm (Nat.le_floor h)
    have hj : Jet z b (waeval e (monomial m (1 : (ZMod p)))) 0 := by
      rw [Jet, sub_zero, algHom_waeval]
      exact ((Low.monomial le_rfl).waeval_wt he).high hw
    rw [hx _ 0 hj, map_zero, mul_zero, mul_zero, mul_zero]

lemma zmap {T S F : Type} [CommRing T] [CommRing S] [FunLike F T S]
    [RingHomClass F T S] (φ : F) (x : σ → T) (g : MvPolynomial σ ℤ) :
    φ (aeval x g) = aeval (fun i => φ (x i)) g := by
  refine (map_aeval x (φ : T →+* S) g).trans ?_
  rw [Subsingleton.elim (RingHom.comp ..) (algebraMap ℤ S)]
  rfl

private lemma expandZ (g : MvPolynomial σ ℤ) :
    expandW (map (algebraMap ℤ (W p s (ZMod p))) g) = aeval wx g := by
  rw [expandW, eval₂Hom_map_hom, aeval_eq_eval₂Hom]
  rw [Subsingleton.elim (RingHom.comp ..) (algebraMap ℤ _)]

private lemma deg_expandZ {g : MvPolynomial σ ℤ} {C : ℝ} (h : Deg 1 C g) :
    WDeg (wt p) C (aeval wx g : W p s (WP σ s (ZMod p))) := by
  rw [← expandZ]
  exact (h.map _).expandW

private lemma low_expandZ {g : MvPolynomial σ ℤ} {z : σ → W p s (ZMod p)}
    (h : aeval z g = 0) :
    WLow (wt p) 1 (W.map (shift z) (aeval wx g : W p s (WP σ s (ZMod p)))) := by
  rw [← expandZ]
  exact WLow.expandW_shift ((eval_map ..).trans h)

variable [NeZero s]

variable (p s) in

def basePoly : MvPolynomial σ ℤ →ₐ[ℤ] (WP σ s (ZMod p)) :=
  aeval fun i => X (i, 0)

private lemma basePoly_def (g : MvPolynomial σ ℤ) :
    basePoly p s g = W.base (p := p) (aeval wx g) := by
  rw [zmap]; simp_rw [base_wx]; rfl

lemma waeval_basePoly {T : Type} [CommRing T] [Algebra (ZMod p) T]
    (x : σ → W p s T) (g : MvPolynomial σ ℤ) :
    waeval x (basePoly p s g) = W.base (aeval x g) := by
  rw [basePoly_def, ← W.base_map, zmap]
  simp

lemma deg_basePoly {g : MvPolynomial σ ℤ} {C : ℝ}
    (h : Deg 1 C g) : Deg (wt p) C (basePoly p s g) := by
  rw [basePoly_def]
  exact (deg_expandZ h).slot_zero

private lemma exists_multiplier {Z : MvPolynomial σ ℤ} {C : ℝ} (h : Deg 1 C Z) :
    ∃ w : W p s (WP σ s (ZMod p)),
      WDeg (wt p) (((s : ℝ) - 1) * C) w ∧ aeval wx Z * w = W.teich (basePoly p s Z ^ s) := by
  let d : W p s (WP σ s (ZMod p)) := W.teich (basePoly p s Z)
  let r := d - aeval wx Z
  refine ⟨∑ i ∈ Finset.range s, d ^ i * r ^ (s - 1 - i), WDeg.sum ?_, ?_⟩
  · intro i hi
    rw [Finset.mem_range] at hi
    have hd : WDeg (wt p) C d := WDeg.teich (deg_basePoly h)
    refine ((hd.pow i).mul ((hd.sub (deg_expandZ h)).pow _)).mono ?_
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    exact le_of_eq (by ring)
  · have hr : r ^ s = 0 := W.pow_s_eq_zero (by simp [r, d, basePoly_def])
    rw [show aeval wx Z = d - r from (sub_sub_cancel ..).symm, mul_comm,
      geom_sum₂_mul, hr, sub_zero, map_pow]

theorem retract {C : ℝ} {Z : MvPolynomial σ ℤ} {E : σ → MvPolynomial σ ℤ}
    (hZ : Deg 1 C Z) (hE : ∀ i, Deg 1 C (E i))
    {f Q G : (WP σ s (ZMod p))}
    (hfg : ∀ (T : Type) [CommRing T] [CharP T p] [Algebra (ZMod p) T] (x y : σ → W p s T),
      IsUnit (W.base (aeval x Z)) → (∀ i, aeval x Z * y i = aeval x (E i)) →
      waeval x Q * waeval (x + y) f = waeval x G)
    (b : ℝ) :
    ∃ R : (WP σ s (ZMod p)),
      (∀ v : σ → ℝ, 0 ≤ v → v ≤ 1 → ∀ B : ℝ, Deg (scaledWt p v) B f →
        Deg (scaledWt p v) (B + ⌊b⌋₊ * (s * C)) R) ∧
      ∀ z : σ → W p s (ZMod p), IsUnit (W.base (aeval z Z)) → (∀ i, aeval z (E i) = 0) →
        Jet z b (Q * R) (basePoly p s Z ^ (s * ⌊b⌋₊) * G) := by
  obtain ⟨w, hw, hzw⟩ := exists_multiplier (p := p) (s := s) hZ
  let d := basePoly p s Z ^ s
  let e := fun i => w * aeval wx (E i)
  refine ⟨cut f d e b, fun v v₀ v₁ B hf =>
    deg_cut v₀ v₁ b hf ((deg_basePoly hZ).pow s) (fun i =>
      (hw.mul (deg_expandZ (hE i))).mono (le_of_eq (by ring))), ?_⟩
  intro z hz hEz
  have he (i) : WLow (wt p) 1 (W.map (shift z) (e i)) := by
    dsimp only [e]
    rw [map_mul, ← zero_add (1 : ℝ)]
    exact (WLow.any (wt_nonneg p)).mul (low_expandZ (hEz i))
  apply jet_test
  intro T _ _ _ x hx
  rw [← waeval_basePoly] at hz
  have hu : IsUnit (waeval x (basePoly p s Z)) := by
    obtain ⟨g, -, hg⟩ := exists_jet_inverse hz b
    exact isUnit_iff_exists_inv.mpr ⟨waeval x g, by rw [← map_mul, hx _ _ hg, map_one]⟩
  have hud : IsUnit (waeval x d) := by unfold d; rw [map_pow]; exact hu.pow _
  rw [waeval_basePoly] at hu
  obtain ⟨a, ha⟩ := hud.exists_right_inv
  rw [map_mul, eval_cut f d e b he x hx ha, pow_mul, map_mul, map_pow _ d,
    mul_left_comm]
  rw [hfg T x _ hu]
  intro i
  have heq : aeval wx Z * e i = W.teich d * aeval wx (E i) := by
    unfold e; rw [← mul_assoc, hzw]
  apply_fun W.map (waeval x) at heq
  simp only [map_mul, zmap, map_waeval_wx, W.map_teich] at heq
  rw [mul_left_comm, heq, ← mul_assoc, ← map_mul, mul_comm a, ha, map_one, one_mul]

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.Jacobian.AmbientBound
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient
open OAI.NumberTheory.Transcendence.Arith MvPolynomial OAI.NumberTheory.ABC.Witt Filter

variable {I A : Type} (Z : MvPolynomial I ℤ) (N : A → I → MvPolynomial I ℤ)

open Sum (inl inr)

private def E : (I ⊕ (A × I)) → MvPolynomial (I ⊕ (A × I)) ℤ
  | .inl _ => 0
  | .inr (a, i) => rename inl (N a i) - rename inl Z * X (inr (a, i))

private def pts (p : ℕ) : Set ((I ⊕ (A × I)) → ℤ) :=
  { ξ | (eval (ξ ∘ inl) Z : ZMod p) ≠ 0 ∧ ∀ i, eval ξ (E Z N i) = 0 }

private def cost [DecidableEq A] (δ : ℝ) (a : A) : (I ⊕ (A × I)) → ℝ :=
  fun i => Sum.elim (fun _ => 0) (fun j => if j.1 = a then 1 else 0) i + δ

private lemma zEval {T : Type} [CommRing T] (x : I → ℤ) (g : MvPolynomial I ℤ) :
    aeval (fun i => (x i : T)) g = ↑(eval x g) := by
  rw [← aeval_eq_eval]
  exact (zmap (Int.castRingHom T) ..).symm

private lemma red_ne {x : ℤ} (hx : x ≠ 0) :
    ∀ᶠ p : ℕ in atTop, (x : ZMod p) ≠ 0 := by
  filter_upwards [eventually_gt_atTop x.natAbs] with p hp h
  apply hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hx) _)
  simpa using Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h)

private lemma eventually_basePoly_ne (s : ℕ) [NeZero s] {g : MvPolynomial I ℤ} (hg : g ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], basePoly p s g ≠ 0 := by
  obtain ⟨x, hx⟩ : ∃ x, eval x g ≠ 0 := by
    by_contra! he
    exact hg (MvPolynomial.funext fun z => by simp [he])
  filter_upwards [red_ne hx] with p hp _ h
  apply_fun waeval (fun i => (x i : W p s (ZMod p))) at h
  rw [map_zero, waeval_basePoly, zEval, map_intCast] at h
  exact hp h

private lemma waeval_rename {p s : ℕ} {T : Type} [CommRing T] [Algebra (ZMod p) T]
    (pr : I → A) (x : A → W p s T) (f : WP I s (ZMod p)) :
    waeval x (rename (Prod.map pr id) f) = waeval (x ∘ pr) f :=
  aeval_rename ..

private lemma rename_basePoly {p s : ℕ} [NeZero s] [Fact p.Prime]
    (pr : I → A) (g : MvPolynomial I ℤ) :
    rename (Prod.map pr id) (basePoly p s g) = basePoly p s (rename pr g) := by
  rw [← waeval_wx (p := p) (rename _ _), waeval_rename,
    ← waeval_wx (p := p) (basePoly p s (rename pr g)),
    waeval_basePoly, waeval_basePoly, aeval_rename]

private def index (a : A) : I ⊕ I → (I ⊕ (A × I)) :=
  Sum.elim inl (fun i => inr (a, i))

variable [DecidableEq I] [DecidableEq A]

private lemma rename_cost {p s : ℕ} {f : WP (I ⊕ I) s (ZMod p)} {δ d : ℝ}
    (hx : Deg (scaledWt p (Sum.elim (fun _ => 1) (fun _ => 0))) (δ * d) f)
    (hy : ∀ i, Deg (scaledWt p (fun j => if j = Sum.inr i then 1 else 0)) ((1 + δ) * d) f)
    (a : A) (i : (I ⊕ (A × I))) :
    Deg (scaledWt p (Pi.single i (1 : ℝ))) (cost δ a i * d)
      (rename (Prod.map (index a) id) f) := by
  rcases i with i | ⟨b, i⟩
  · simp only [cost, Sum.elim_inl, zero_add]
    apply hx.rename
    rintro ⟨j | j, k⟩ <;>
      simp [scaledWt, wt, Pi.single_apply, index]
    split <;> simp
  · by_cases e : b = a
    · subst b
      simp only [cost, Sum.elim_inr, ↓reduceIte]
      apply (hy i).rename
      rintro ⟨j | j, k⟩ <;> simp [scaledWt, wt, Pi.single_apply, index]
    · simp only [cost, Sum.elim_inr, ite_eq_right e, zero_add]
      apply hx.rename
      rintro ⟨j | j, k⟩ <;> simp [scaledWt, wt, index, Ne.symm e]

variable [Fintype I] [Fintype A]

private def other (a : A) : MvPolynomial I ℤ :=
  ∏ b ∈ Finset.univ.erase a, ((fun a => clearedJacobian Z (N a))) b

private def allJ : MvPolynomial I ℤ :=
  ∏ a, ((fun a => clearedJacobian Z (N a))) a

private def q (a : A) : MvPolynomial (I ⊕ (A × I)) ℤ :=
  rename inl (other Z N a * Z ^ ((2 * Fintype.card I)))

private lemma others (a : A) :
    allJ Z N = other Z N a * ((fun a => clearedJacobian Z (N a))) a :=
  (Finset.prod_erase_mul _ _ (Finset.mem_univ a)).symm

section reps
variable {Z N}
variable {m D p : ℕ} [Fact p.Prime] {C δ : ℝ}

private lemma uncorrected
    {F : WP I (((m+1 : ℕ))) (ZMod p)} {a : A} (ha : ChartRep Z (N a) δ D F) :
    ∃ f : (WP (I ⊕ (A × I)) (((m+1 : ℕ))) (ZMod p)),
      (∀ i, Deg (scaledWt p (Pi.single i (1 : ℝ))) (cost δ a i * D) f) ∧
      ∀ (T : Type) [CommRing T] [CharP T p] [Algebra (ZMod p) T] (x y : (I ⊕ (A × I)) → W p (((m+1 : ℕ))) T),
        IsUnit (W.base (aeval x (rename inl Z))) →
        (∀ i, aeval x (rename inl Z) * y i = aeval x (E Z N i)) →
        waeval x (basePoly p (((m+1 : ℕ))) (q Z N a) ^ D) * waeval (x + y) f =
          waeval x (rename (Prod.map inl id) (basePoly p (((m+1 : ℕ))) (allJ Z N) ^ D * F)) := by
  obtain ⟨f, _, hf₁, hf₂, hf⟩ := ha
  refine ⟨_, rename_cost hf₁ hf₂ a, ?_⟩
  intro T _ _ _ x y hu hy
  rw [aeval_rename] at hu hy
  let v := fun i => (x + y) (inr (a, i))
  have hxy : (x + y) ∘ index a = Sum.elim (x ∘ inl) v := by
    funext j
    cases j with
    | inr => rfl
    | inl i =>
      have h0 : y (inl i) = 0 := ((W.isUnit_iff _).mpr hu).mul_left_cancel (by
        rw [hy, E, map_zero, mul_zero])
      exact (show x (inl i) + y (inl i) = x (inl i) by rw [h0, add_zero])
  have he (i) : aeval (x ∘ inl) (N a i) = aeval (x ∘ inl) Z * v i := by
    unfold v
    rw [Pi.add_apply, mul_add, hy, E, map_sub, map_mul, aeval_X,
      aeval_rename, aeval_rename, add_sub_cancel]
  rw [waeval_rename, hxy, waeval_rename, others Z N a]
  simp only [map_mul, map_pow, waeval_basePoly, q, aeval_rename, mul_pow]
  rw [← pow_mul, mul_assoc, hf T _ _ hu he, ← mul_assoc]

private lemma witness
    (hZ : Deg 1 C Z)
    (hJ : Deg 1 C (allJ Z N))
    (hE : ∀ i, Deg 1 C (E Z N i))
    {ρ : ℝ} (hsmall : (⌊ρ * D⌋₊ : ℝ) * ((((m+1 : ℕ))) * C) ≤ δ * D)
    (hZ0 : basePoly p (((m+1 : ℕ))) Z ≠ 0)
    (hJ0 : basePoly p (((m+1 : ℕ))) (allJ Z N) ≠ 0)
    (hpoly : HasChartPoly Z N δ m D p) :
    ∃ Ψ : WP I (((m+1 : ℕ))) (ZMod p), Ψ ≠ 0 ∧
      Deg (wt p) ((δ + C + (Fintype.card I + 1)) * D) Ψ ∧
      JetObstruction.Reps (pts Z N p) (q Z N) (cost (δ + δ)) D ρ
        (rename (Prod.map inl id) Ψ) := by
  obtain ⟨F, hF0, hF, reps⟩ := hpoly
  let b := ρ * D
  let Ψ := basePoly p (((m+1 : ℕ))) Z ^ ((((m+1 : ℕ))) * ⌊b⌋₊) * (basePoly p (((m+1 : ℕ))) (allJ Z N) ^ D * F)
  refine ⟨Ψ, mul_ne_zero (pow_ne_zero _ hZ0) (mul_ne_zero (pow_ne_zero _ hJ0) hF0), ?_, ?_⟩
  · refine (((deg_basePoly hZ).pow _).mul (((deg_basePoly hJ).pow _).mul hF)).mono ?_
    rw [Nat.cast_mul]
    linear_combination hsmall
  intro a
  obtain ⟨f, hf, heq⟩ := uncorrected (reps a)
  obtain ⟨R, hR, hj⟩ := retract (hZ.rename (j := inl) fun _ => le_rfl) hE heq b
  refine ⟨R, fun i => ?_, fun ξ hξ => ?_⟩
  · have h1 : (Pi.single i 1 : (I ⊕ (A × I)) → ℝ) ≤ 1 := by
      intro j; simp only [Pi.one_apply, Pi.single_apply]; split <;> simp
    refine (hR _ (Pi.single_nonneg.mpr zero_le_one) h1 _ (hf i)).mono ?_
    unfold cost
    linear_combination hsmall
  · unfold Ψ
    rw [map_mul, map_pow, rename_basePoly]
    apply hj
    · rw [zEval, map_intCast, eval_rename]
      exact isUnit_iff_ne_zero.mpr hξ.1
    · intro i
      rw [zEval, hξ.2 i, Int.cast_zero]

end reps

private lemma eventually_deg {τ : Type} (g : MvPolynomial τ ℤ) :
    ∀ᶠ C in atTop, Deg 1 C g :=
  (eventually_ge_atTop _).mono fun _ h => (Deg.total g).mono h

private lemma supply [Nonempty I] (hrat : RationalCertificate)
    (hZ : Z ≠ 0) (hJ : ∀ a, ((fun a => clearedJacobian Z (N a))) a ≠ 0)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (m : ℕ) (ρ B : ℝ), 10^6 ≤ m+1 ∧ 0 < ρ ∧ 0 < B ∧
      ∃ᶠ T : ℕ in atTop, ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime,
        let D := T * p ^ m
        ∃ Ψ : WP I (m+1) (ZMod p), Ψ ≠ 0 ∧ Deg (wt p) (B * D) Ψ ∧
          JetObstruction.Reps (pts Z N p) (q Z N) (cost (δ + δ)) D ρ (rename (Prod.map inl id) Ψ) := by
  obtain ⟨m, hm, t, ht, hw⟩ := hrat I A Z N hZ hJ δ hδ (10^6)
  obtain ⟨C, hcZ, hcJ, hcE, hC⟩ := ((eventually_deg Z).and
    ((eventually_deg (allJ Z N)).and ((eventually_all.mpr fun i =>
      eventually_deg (E Z N i)).and (eventually_gt_atTop 0)))).exists
  let s := m + 1
  have hs : 0 < s := Nat.succ_pos _
  let ρ := δ / ((((m+1 : ℕ))) * C)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hsmall (D : ℕ) : (⌊ρ * D⌋₊ : ℝ) * ((((m+1 : ℕ))) * C) ≤ δ * D := by
    have h : 0 < ((((m+1 : ℕ))) : ℝ) * C := by positivity
    exact (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) h.le).trans_eq (by
      rw [mul_right_comm, div_mul_cancel₀ δ h.ne'])
  refine ⟨m, ρ, δ + C + (Fintype.card I + 1), hm.trans (Nat.le_succ _), hρ, by positivity,
    frequently_atTop.mpr fun t' => ?_⟩
  refine ⟨t * (t'+1), (Nat.le_succ t').trans (Nat.le_mul_of_pos_left _ ht), ?_⟩
  have hj : allJ Z N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => hJ a
  have hf : ∃ᶠ p : ℕ in atTop, p.Prime := frequently_atTop.mpr Nat.exists_infinite_primes
  apply (hf.and_eventually ((hw (t * (t'+1)) (dvd_mul_right ..) (by positivity)).and
    ((eventually_basePoly_ne (m+1) hZ).and (eventually_basePoly_ne (m+1) hj)))).mono
  rintro p ⟨hp, hpw, hpz, hpj⟩
  have h : Fact p.Prime := ⟨hp⟩
  exact ⟨h, witness hcZ hcJ hcE (hsmall _) hpz hpj (hpw h)⟩

open JetObstruction Gauge Real

private lemma account
    (ξ : (I ⊕ (A × I)) → ℤ)
    (hz : eval (ξ ∘ inl) Z ≠ 0)
    (hj : ∀ a, eval (ξ ∘ inl) (((fun a => clearedJacobian Z (N a))) a) ≠ 0)
    (c : Place ℚ → A) (δ : ℝ) :
    (∀ a, eval ξ (q Z N a) ≠ 0) ∧
    mean (fun v =>
      log ((v : Place ℚ).abv (eval (ξ ∘ inl) (((fun a => clearedJacobian Z (N a))) (c v)))) -
      arch v (∑ i, log |(ξ (inr (c v, i)) : ℝ)|)) =
    δ * (∑ i, log (ξ i)) - mean (fun v => charge (q Z N) (cost δ) ξ (c v) v) := by
  let r := eval (ξ ∘ inl) (allJ Z N * Z ^ ((2 * Fintype.card I)))
  have hr : r ≠ 0 := by
    unfold r; rw [map_mul, map_pow, allJ, map_prod]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun a _ => hj a) (pow_ne_zero _ hz)
  have hq (a) : eval ξ (q Z N a) * eval (ξ ∘ inl) (((fun a => clearedJacobian Z (N a))) a) = r := by
    unfold q r
    rw [others Z N a, eval_rename, ← map_mul, mul_right_comm]
  have hq0 (a) : eval ξ (q Z N a) ≠ 0 := left_ne_zero_of_mul ((hq a).trans_ne hr)
  refine ⟨hq0, ?_⟩
  have hl (a) : Light (charge (q Z N) (cost δ) ξ a) :=
    (light_log _).add (light_arch _)
  have hc : Light (fun v => charge (q Z N) (cost δ) ξ (c v) v) :=
    light_iff_eventually.mpr
      ((eventually_all.mpr fun a => (hl a).eventually).mono fun v hv => hv (c v))
  have he := (((hasMean_log (r : ℚ)).add (hasMean_arch (δ * ∑ i, log (ξ i)))).sub hc.hasMean).eq
  rw [zero_add] at he
  refine Eq.trans (congrArg _ ?_) he
  funext v
  have hcost (a) : (∑ i, cost δ a i * log (ξ i)) =
      (∑ i, log (ξ (inr (a, i)))) + δ * ∑ i, log (ξ i) := by
    simp only [cost, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, add_left_inj]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp
  simp only [log_abs, abv_place, charge]
  rw [hcost, arch_add, ← hq (c v), Int.cast_mul, map_mul,
    log_mul (v.abv.ne_zero (Int.cast_ne_zero.mpr (hq0 _)))
      (v.abv.ne_zero (Int.cast_ne_zero.mpr (hj _)))]
  abel

theorem bound (hrat : RationalCertificate) (hobs : JetObstruction.ArithmeticObstruction) :
    IntegerJacobianBound := by
  intro I A _ _ _ _ _ _ Z N hZ _ hJ ε hε
  let n : ℝ := Fintype.card (I ⊕ (A × I))
  have hn : 0 < 2 * n + 1 := by unfold n; positivity
  let δ := ε / (2 * n + 1)
  have hδ : 0 < δ := div_pos hε hn
  have he : δ * (2 * n + 1) = ε := div_mul_cancel₀ ε hn.ne'
  obtain ⟨m, ρ, B, hm, hρ, hB, hw⟩ := supply Z N hrat hZ hJ δ hδ
  have hc (a : A) (i : I ⊕ (A × I)) : 0 ≤ cost (δ + δ) a i := by
    apply add_nonneg _ (by positivity)
    cases i
    · exact le_rfl
    · rw [Sum.elim_inr]; split <;> simp
  obtain ⟨g, hg, H₀, hbound⟩ := hobs inl Sum.inl_injective (pts Z N) (q Z N)
    (cost (δ + δ)) hc m ρ B hm hρ hB hw δ hδ
  refine ⟨g, H₀, hg, ?_⟩
  intro x y hxg hx0 hy0 hz hj hxy H hH hx hy c
  let ξ := Sum.elim x (Function.uncurry y)
  have hpts : ∀ᶠ p : ℕ in atTop, p.Prime → ξ ∈ pts Z N p := by
    filter_upwards [red_ne hz] with p hp _
    refine ⟨hp, ?_⟩
    rintro (i | ⟨a, i⟩)
    · rw [E, map_zero]
    · rw [E, map_sub, map_mul, eval_rename, eval_rename, eval_X, sub_eq_zero]
      exact hxy a i
  have hξ (i) : |(ξ i : ℝ)| ≤ exp H := by
    rcases i with i | ⟨a, i⟩
    · exact hx i
    · exact hy a i
  obtain ⟨hq, heq⟩ := account Z N ξ hz hj c (δ + δ)
  have h := hbound H hH ξ hpts hξ hxg hq c
  have hlog (i) : log (ξ i) ≤ H := by
    have h0 : ξ i ≠ 0 := by
      rcases i with i | ⟨a, i⟩
      · exact hx0 i
      · exact hy0 a i
    rw [← log_abs, log_le_iff_le_exp (by positivity)]
    exact hξ i
  have hsum : (∑ i, log (ξ i)) ≤ n * H := by
    simpa [n] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlog i)
  apply heq.trans_le
  linear_combination (δ + δ) * hsum + h + H * he

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Ambient
end
end

-- OpenAI math · OAI.NumberTheory.Vojta.Geometry.Jacobian.IntegerBound
section
namespace OAI.NumberTheory.Vojta.Geometry.Jacobian

theorem integerJacobianBound : IntegerJacobianBound :=
  have twist : RationalCertificate :=
    rationalCertificate implicitWittTransition Count.long_jets
  Ambient.bound twist (JetObstruction.arithmeticObstruction OAI.NumberTheory.ABC.finite_obstruction)

end OAI.NumberTheory.Vojta.Geometry.Jacobian
end
end
