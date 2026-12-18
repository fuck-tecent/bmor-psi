import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Positivity
import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/CRTResidueAverage.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

noncomputable def crtUnitEquiv {I : Type*} [Fintype I] (a : I → ℕ)
    (hc : Pairwise (fun i j => (a i).Coprime (a j))) :
    (ZMod (∏ i, a i))ˣ ≃* (∀ i, (ZMod (a i))ˣ) :=
  (Units.mapEquiv (ZMod.prodEquivPi a hc).toMulEquiv).trans MulEquiv.piUnits

theorem crtUnitEquiv_apply {I : Type*} [Fintype I] (a : I → ℕ)
    (hc : Pairwise (fun i j => (a i).Coprime (a j)))
    (u : (ZMod (∏ i, a i))ˣ) (i : I) :
    crtUnitEquiv a hc u i = Units.map
      ((ZMod.castHom (Finset.dvd_prod_of_mem a (Finset.mem_univ i)) (ZMod (a i))).toMonoidHom) u := by
  apply Units.ext
  change ZMod.prodEquivPi a hc (u : ZMod (∏ i, a i)) i = _
  exact ZMod.prodEquivPi_apply a hc u i


theorem crt_unit_average {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℕ) [∀ i, NeZero (a i)] [NeZero (∏ i, a i)]
    (hc : Pairwise (fun i j => (a i).Coprime (a j)))
    (f : ∀ i, (ZMod (a i))ˣ → ℝ) :
    (Fintype.card (ZMod (∏ i, a i))ˣ : ℝ)⁻¹ *
      (∑ u : (ZMod (∏ i, a i))ˣ, ∏ i, f i (crtUnitEquiv a hc u i)) =
    ∏ i, (Fintype.card (ZMod (a i))ˣ : ℝ)⁻¹ * ∑ u : (ZMod (a i))ˣ, f i u := by
  classical
  have hsum := (crtUnitEquiv a hc).toEquiv.sum_comp (fun u => ∏ i, f i (u i))
  change (∑ u : (ZMod (∏ i, a i))ˣ, ∏ i, f i (crtUnitEquiv a hc u i)) =
    (∑ u : ∀ i, (ZMod (a i))ˣ, ∏ i, f i (u i)) at hsum
  rw [hsum, Fintype.card_congr (crtUnitEquiv a hc).toEquiv, Fintype.card_pi]
  rw [← Fintype.prod_sum]
  simp only [Nat.cast_prod, Finset.prod_mul_distrib, Finset.prod_inv_distrib]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/SquareCongruence.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

def squareFiberEquivOne {G : Type*} [CommGroup G] (r : G) :
    {x : G // x ^ 2 = r ^ 2} ≃ {x : G // x ^ 2 = 1} where
  toFun x := ⟨x / r, by rw [div_pow, x.property, div_self']⟩
  invFun x := ⟨x * r, by rw [mul_pow, x.property, one_mul]⟩
  left_inv x := by ext; exact div_mul_cancel x.val r
  right_inv x := by ext; exact mul_div_cancel_right x.val r

theorem cyclic_square_fiber_card_le {G : Type*} [CommGroup G] [Fintype G]
    [IsCyclic G] (a : G) : Nat.card {x : G // x ^ 2 = a} ≤ 2 := by
  classical
  rw [Nat.card_eq_fintype_card]
  by_cases h : ∃ r : G, r ^ 2 = a
  · obtain ⟨r, rfl⟩ := h
    rw [Fintype.card_congr (squareFiberEquivOne r)]
    simpa only [Fintype.card_subtype] using (IsCyclic.card_pow_eq_one_le (α := G) (by decide : 0 < 2))
  · have hi : IsEmpty {x : G // x ^ 2 = a} := ⟨fun x => h ⟨x, x.property⟩⟩
    rw [Fintype.card_of_isEmpty]
    omega


theorem odd_prime_power_square_fiber_card_le (p n : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (a : (ZMod (p ^ n))ˣ) :
    Nat.card {x : (ZMod (p ^ n))ˣ // x ^ 2 = a} ≤ 2 := by
  let _ : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let _ : IsCyclic (ZMod (p ^ n))ˣ :=
    ZMod.isCyclic_units_of_prime_pow p Fact.out hp2 n
  exact cyclic_square_fiber_card_le a

noncomputable def crtSquareFiberEquiv {I : Type*} [Fintype I]
    (q : I → ℕ) (hc : Pairwise (fun i j => (q i).Coprime (q j)))
    (a : (ZMod (∏ i, q i))ˣ) :
    {x : (ZMod (∏ i, q i))ˣ // x ^ 2 = a} ≃
      ∀ i, {x : (ZMod (q i))ˣ // x ^ 2 = crtUnitEquiv q hc a i} :=
  ((crtUnitEquiv q hc).toEquiv.subtypeEquiv (by
    intro x
    constructor
    · intro hx i
      simpa only [map_pow, Pi.pow_apply, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv] using
        congrArg (fun y => crtUnitEquiv q hc y i) hx
    · intro hx
      apply (crtUnitEquiv q hc).injective
      funext i
      simpa only [map_pow, Pi.pow_apply, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv]
        using hx i)).trans Equiv.subtypePiEquivPi

theorem crt_square_fiber_card {I : Type*} [Fintype I]
    (q : I → ℕ) [∀ i, NeZero (q i)] [NeZero (∏ i, q i)]
    (hc : Pairwise (fun i j => (q i).Coprime (q j))) (a : (ZMod (∏ i, q i))ˣ) :
    Nat.card {x : (ZMod (∏ i, q i))ˣ // x ^ 2 = a} =
      ∏ i, Nat.card {x : (ZMod (q i))ˣ // x ^ 2 = crtUnitEquiv q hc a i} := by
  rw [Nat.card_congr (crtSquareFiberEquiv q hc a)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_pi]

theorem odd_prime_powers_square_fiber_card_le {I : Type*} [Fintype I]
    (p n : I → ℕ) [∀ i, Fact (p i).Prime] [∀ i, NeZero (p i ^ n i)]
    [NeZero (∏ i, p i ^ n i)]
    (hp2 : ∀ i, p i ≠ 2)
    (hc : Pairwise (fun i j => (p i ^ n i).Coprime (p j ^ n j)))
    (a : (ZMod (∏ i, p i ^ n i))ˣ) :
    Nat.card {x : (ZMod (∏ i, p i ^ n i))ˣ // x ^ 2 = a} ≤ 2 ^ Fintype.card I := by
  rw [crt_square_fiber_card (fun i => p i ^ n i) hc a]
  calc
    _ ≤ ∏ _i : I, 2 := Finset.prod_le_prod fun i _ =>
      odd_prime_power_square_fiber_card_le (p i) (n i) (hp2 i) _
    _ = _ := by simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ArithmeticLines.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

def unitLineEquiv {G : Type*} [CommGroup G] (a b : G) :
    {xy : G × G // a * xy.1 = b * xy.2} ≃ G where
  toFun xy := xy.1.2
  invFun y := ⟨(a⁻¹ * b * y, y), by simp [mul_assoc]⟩
  left_inv xy := by
    apply Subtype.ext
    apply Prod.ext
    · change a⁻¹ * b * xy.1.2 = xy.1.1
      rw [mul_assoc, ← xy.property]
      simp
    · rfl
  right_inv _ := rfl

theorem card_unitLine {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] (a b : G) :
    Fintype.card {xy : G × G // a * xy.1 = b * xy.2} = Fintype.card G :=
  Fintype.card_congr (unitLineEquiv a b)

noncomputable def externalLineEquiv {p : ℕ} [Fact p.Prime]
    (a : (ZMod p)ˣ) (b : ZMod p) :
    {xy : ZMod p × (ZMod p)ˣ // (a : ZMod p) * xy.1 = b * xy.2} ≃ (ZMod p)ˣ where
  toFun xy := xy.1.2
  invFun y := ⟨(b / (a : ZMod p) * y, y), by field_simp⟩
  left_inv xy := by
    apply Subtype.ext
    apply Prod.ext
    · change b / (a : ZMod p) * xy.1.2 = xy.1.1
      apply (mul_left_cancel₀ (Units.ne_zero a))
      calc
        (a : ZMod p) * (b / (a : ZMod p) * xy.1.2) = b * xy.1.2 := by field_simp
        _ = _ := xy.property.symm
    · rfl
  right_inv _ := rfl

theorem card_externalLine {p : ℕ} [Fact p.Prime]
    (a : (ZMod p)ˣ) (b : ZMod p) :
    Fintype.card {xy : ZMod p × (ZMod p)ˣ // (a : ZMod p) * xy.1 = b * xy.2} =
      Fintype.card (ZMod p)ˣ :=
  Fintype.card_congr (externalLineEquiv a b)

theorem unitLine_probability {p : ℕ} [Fact p.Prime] (a b : (ZMod p)ˣ) :
    (Fintype.card {xy : (ZMod p)ˣ × (ZMod p)ˣ // a * xy.1 = b * xy.2} : ℝ) /
      (Fintype.card ((ZMod p)ˣ × (ZMod p)ˣ) : ℝ) =
        (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ := by
  rw [card_unitLine, Fintype.card_prod, Nat.cast_mul]
  have hU : (Fintype.card (ZMod p)ˣ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem externalLine_probability {p : ℕ} [Fact p.Prime]
    (a : (ZMod p)ˣ) (b : ZMod p) :
    (Fintype.card {xy : ZMod p × (ZMod p)ˣ // (a : ZMod p) * xy.1 = b * xy.2} : ℝ) /
      (Fintype.card (ZMod p × (ZMod p)ˣ) : ℝ) = (p : ℝ)⁻¹ := by
  rw [card_externalLine, Fintype.card_prod, ZMod.card, Nat.cast_mul]
  have hU : (Fintype.card (ZMod p)ˣ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem independent_lines_no_unit_solution {K : Type*} [Field K]
    (a b c d x y : K) (hdet : a * d - b * c ≠ 0) (hy : y ≠ 0)
    (h₁ : a * x + b * y = 0) (h₂ : c * x + d * y = 0) : False := by
  have he : (a * d - b * c) * y = 0 := by
    linear_combination a * h₂ - c * h₁
  exact hy ((mul_eq_zero.mp he).resolve_left hdet)

theorem line_zero_first_coefficient {K : Type*} [Field K]
    (b x y : K) (hb : b ≠ 0) (hy : y ≠ 0) : ¬ (0 : K) * x + b * y = 0 := by
  simpa only [zero_mul, zero_add] using mul_ne_zero hb hy

theorem dependent_lines_iff {K I : Type*} [Field K]
    (a b : I → K) (i : I) (ha : a i ≠ 0)
    (hdet : ∀ j, a i * b j - b i * a j = 0) (x y : K) :
    (∀ j, a j * x + b j * y = 0) ↔ a i * x + b i * y = 0 := by
  constructor
  · exact fun h => h i
  · intro h j
    have he : a i * (a j * x + b j * y) = 0 := by
      linear_combination a j * h + y * hdet j
    exact (mul_eq_zero.mp he).resolve_left ha

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/InternalLineProbability.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators
open scoped Classical

def lineRankOne {K I : Type*} [CommRing K] (a b : I → K) (i : I) : Prop :=
  ∀ j, a i * b j - b i * a j = 0

def externalLineFeasible {K I : Type*} [CommRing K] (a b : I → K) (i : I) : Prop :=
  a i ≠ 0 ∧ lineRankOne a b i

def unitLineFeasible {K I : Type*} [CommRing K] (a b : I → K) (i : I) : Prop :=
  a i ≠ 0 ∧ b i ≠ 0 ∧ lineRankOne a b i

theorem lineSystem_iff {K I : Type*} [Field K] (a b : I → K) (i : I)
    (hrow : a i ≠ 0 ∨ b i ≠ 0) (x y : K) (hy : y ≠ 0) :
    (∀ j, a j * x + b j * y = 0) ↔
      externalLineFeasible a b i ∧ a i * x + b i * y = 0 := by
  constructor
  · intro h
    have ha : a i ≠ 0 := by
      intro ha
      exact line_zero_first_coefficient (b i) x y
        (hrow.resolve_left (not_not.mpr ha)) hy (ha ▸ h i)
    refine ⟨⟨ha, fun j => ?_⟩, h i⟩
    have he : (a i * b j - b i * a j) * y = 0 := by
      linear_combination a i * h j - a j * h i
    exact (mul_eq_zero.mp he).resolve_right hy
  · rintro ⟨⟨ha, hrank⟩, h⟩
    exact (dependent_lines_iff a b i ha hrank x y).mpr h

theorem unit_lineSystem_iff {K I : Type*} [Field K] (a b : I → K) (i : I)
    (hrow : a i ≠ 0 ∨ b i ≠ 0) (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    (∀ j, a j * x + b j * y = 0) ↔
      unitLineFeasible a b i ∧ a i * x + b i * y = 0 := by
  rw [lineSystem_iff a b i hrow x y hy]
  constructor
  · rintro ⟨⟨ha, hrank⟩, h⟩
    have hb : b i ≠ 0 := by
      intro hb
      have he : a i * x = 0 := by simpa only [hb, zero_mul, add_zero] using h
      exact mul_ne_zero ha hx he
    exact ⟨⟨ha, hb, hrank⟩, h⟩
  · exact fun ⟨⟨ha, _, hrank⟩, h⟩ => ⟨⟨ha, hrank⟩, h⟩

theorem external_lineSystem_probability {I : Type*} {p : ℕ} [Fact p.Prime]
    (a b : I → ZMod p) (i : I) (hrow : a i ≠ 0 ∨ b i ≠ 0) :
    (Fintype.card {z : ZMod p × (ZMod p)ˣ // ∀ j, a j * z.1 + b j * z.2 = 0} : ℝ) /
      Fintype.card (ZMod p × (ZMod p)ˣ) =
      if externalLineFeasible a b i then (p : ℝ)⁻¹ else 0 := by
  classical
  by_cases hg : externalLineFeasible a b i
  · rw [ite_eq_left hg]
    let u : (ZMod p)ˣ := (isUnit_iff_ne_zero.mpr hg.1).unit
    have hu : (u : ZMod p) = a i := IsUnit.unit_spec _
    have he (z : ZMod p × (ZMod p)ˣ) :
        (∀ j, a j * z.1 + b j * z.2 = 0) ↔ (u : ZMod p) * z.1 = (-b i) * z.2 := by
      rw [lineSystem_iff a b i hrow z.1 z.2 (Units.ne_zero z.2), and_iff_right hg, hu]
      constructor <;> intro h <;> linear_combination h
    rw [Fintype.card_congr (Equiv.subtypeEquivRight he)]
    exact externalLine_probability u (-b i)
  · rw [ite_eq_right hg]
    have : IsEmpty {z : ZMod p × (ZMod p)ˣ // ∀ j, a j * z.1 + b j * z.2 = 0} :=
      ⟨fun z => hg ((lineSystem_iff a b i hrow z.1.1 z.1.2
        (Units.ne_zero z.1.2)).mp z.2).1⟩
    simp

theorem unit_lineSystem_probability {I : Type*} {p : ℕ} [Fact p.Prime]
    (a b : I → ZMod p) (i : I) (hrow : a i ≠ 0 ∨ b i ≠ 0) :
    (Fintype.card {z : (ZMod p)ˣ × (ZMod p)ˣ // ∀ j, a j * z.1 + b j * z.2 = 0} : ℝ) /
      Fintype.card ((ZMod p)ˣ × (ZMod p)ˣ) =
      if unitLineFeasible a b i then (Fintype.card (ZMod p)ˣ : ℝ)⁻¹ else 0 := by
  classical
  by_cases hg : unitLineFeasible a b i
  · rw [ite_eq_left hg]
    let u : (ZMod p)ˣ := (isUnit_iff_ne_zero.mpr hg.1).unit
    let v : (ZMod p)ˣ := (isUnit_iff_ne_zero.mpr hg.2.1).unit
    have hu : (u : ZMod p) = a i := IsUnit.unit_spec _
    have hv : (v : ZMod p) = b i := IsUnit.unit_spec _
    have he (z : (ZMod p)ˣ × (ZMod p)ˣ) :
        (∀ j, a j * z.1 + b j * z.2 = 0) ↔ u * z.1 = (-v) * z.2 := by
      rw [unit_lineSystem_iff a b i hrow z.1 z.2 (Units.ne_zero z.1) (Units.ne_zero z.2),
        and_iff_right hg]
      rw [← Units.val_inj]
      simp only [Units.val_mul, Units.val_neg, hu, hv]
      constructor <;> intro h <;> linear_combination h
    rw [Fintype.card_congr (Equiv.subtypeEquivRight he)]
    exact unitLine_probability u (-v)
  · rw [ite_eq_right hg]
    have : IsEmpty {z : (ZMod p)ˣ × (ZMod p)ˣ // ∀ j, a j * z.1 + b j * z.2 = 0} :=
      ⟨fun z => hg ((unit_lineSystem_iff a b i hrow z.1.1 z.1.2
        (Units.ne_zero z.1.1) (Units.ne_zero z.1.2)).mp z.2).1⟩
    simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/WeightedFlagComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators


theorem weighted_flag_comparison_le {X I : Type*} [Fintype X] [Fintype I]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (f g : X → I → Bool) (bad : I → X → Prop) [∀ i x, Decidable (bad i x)]
    (heq : ∀ x, (∀ i, ¬bad i x) → f x = g x)
    (Ψ : X → (I → Bool) → ℂ) (B : ℝ) (hB : 0 ≤ B) (hΨ : ∀ x v, ‖Ψ x v‖ ≤ B) :
    ‖∑ x, (w x : ℂ) * (Ψ x (f x) - Ψ x (g x))‖ ≤
      2 * B * ∑ i, ∑ x, w x * if bad i x then 1 else 0 := by
  classical
  have hpoint (x : X) : ‖Ψ x (f x) - Ψ x (g x)‖ ≤
      2 * B * ∑ i, if bad i x then (1 : ℝ) else 0 := by
    by_cases hx : ∃ i, bad i x
    · obtain ⟨i, hi⟩ := hx
      have hsum : (1 : ℝ) ≤ ∑ j, if bad j x then 1 else 0 := by
        simpa only [hi, ite_true] using
          (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) =>
            (show (0 : ℝ) ≤ if bad j x then 1 else 0 by split <;> norm_num))
            (Finset.mem_univ i))
      have hn : ‖Ψ x (f x) - Ψ x (g x)‖ ≤ 2 * B :=
        (norm_sub_le _ _).trans (by linarith [hΨ x (f x), hΨ x (g x)])
      exact hn.trans (by nlinarith)
    · have hf : f x = g x := heq x (by simpa only [not_exists] using hx)
      rw [hf, sub_self, norm_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  calc
    _ ≤ ∑ x, ‖(w x : ℂ) * (Ψ x (f x) - Ψ x (g x))‖ := norm_sum_le _ _
    _ = ∑ x, w x * ‖Ψ x (f x) - Ψ x (g x)‖ := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw _)]
    _ ≤ ∑ x, w x * (2 * B * ∑ i, if bad i x then (1 : ℝ) else 0) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpoint x) (hw x)
    _ = _ := by
      simp only [Finset.mul_sum]
      simp_rw [show ∀ x i, w x * (2 * B * (if bad i x then (1 : ℝ) else 0)) =
        2 * B * (w x * (if bad i x then 1 else 0)) by intros; ring]
      rw [Finset.sum_comm]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ArithmeticSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem reversal_numerator_coprime (v w HL HR : ℤ)
    (hLR : IsCoprime HL HR) (hv : IsCoprime v HL) (hw : IsCoprime w HR) :
    IsCoprime (v * HR - w * HL) HL ∧ IsCoprime (v * HR - w * HL) HR := by
  constructor
  · exact IsCoprime.sub_mul_right_left_iff.mpr (hv.mul_left hLR.symm)
  · exact IsCoprime.mul_sub_right_left_iff.mpr (hw.mul_left hLR)

theorem reversal_inherited_coprime (v w HL HR s u p : ℤ)
    (hLR : IsCoprime HL HR) (hv : IsCoprime v HL) (hw : IsCoprime w HR)
    (hrel : v * HR - w * HL = s * u * p) :
    IsCoprime p (HL * HR) ∧ IsCoprime u (HL * HR) := by
  obtain ⟨hL, hR⟩ := reversal_numerator_coprime v w HL HR hLR hv hw
  have hboth := hL.mul_right hR
  rw [hrel] at hboth
  exact ⟨hboth.of_mul_left_right, hboth.of_mul_left_left.of_mul_left_right⟩

theorem reversal_square_test (b s u p : ℕ) (hb : b.Prime)
    (hbs : ¬ b ∣ s) (hbu : b ∣ u) (hbu2 : ¬ b ^ 2 ∣ u) :
    (¬ b ^ 2 ∣ s * u * p) ↔ ¬ b ∣ p := by
  obtain ⟨v, rfl⟩ := hbu
  have hbv : ¬ b ∣ v := by
    intro hv
    apply hbu2
    simpa only [pow_two] using mul_dvd_mul_left b hv
  have heq : s * (b * v) * p = b * (s * v * p) := by ring
  rw [heq, pow_two, mul_dvd_mul_iff_left hb.ne_zero]
  simp only [hb.dvd_mul, hbs, hbv, or_self, false_or]

theorem reversal_integral_of_prime_tests (s N : ℤ) (U : Finset ℕ)
    (hprime : ∀ b ∈ U, b.Prime) (hs : s ∣ N)
    (hsu : ∀ b ∈ U, IsCoprime s (b : ℤ))
    (hdiv : ∀ b ∈ U, (b : ℤ) ∣ N) :
    (s * ∏ b ∈ U, (b : ℤ)) ∣ N := by
  classical
  have hpair : (U : Set ℕ).Pairwise (fun b c => IsCoprime (b : ℤ) (c : ℤ)) := by
    intro b hb c hc hbc
    exact Int.isCoprime_iff_gcd_eq_one.mpr (by
      simpa only [Int.gcd_natCast_natCast] using (hprime b hb).coprime_iff_not_dvd.mpr
        (fun h => hbc ((hprime c hc).eq_one_or_self_of_dvd b h |>.resolve_left (hprime b hb).ne_one)))
  have hprod : (∏ b ∈ U, (b : ℤ)) ∣ N := Finset.prod_dvd_of_coprime hpair hdiv
  have hcop : IsCoprime s (∏ b ∈ U, (b : ℤ)) := IsCoprime.prod_right hsu
  exact hcop.mul_dvd hs hprod

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ArithmeticPrecision.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem modEq_cancel_coprime_left (m u a b : ℤ) (hu : IsCoprime u m)
    (h : u * a ≡ u * b [ZMOD m]) : a ≡ b [ZMOD m] := by
  apply Int.modEq_iff_dvd.mpr
  apply hu.symm.dvd_of_dvd_mul_left
  have hd := h.dvd
  rwa [← mul_sub] at hd

theorem reversal_residue_precision (R s u u' N N' p p' : ℤ) (k : ℕ)
    (hs : s ≠ 0) (hsR : s ∣ R) (hu : IsCoprime u R)
    (hN : N = s * u * p) (hN' : N' = s * u' * p')
    (hmod : N ≡ N' [ZMOD R ^ (k + 1)]) (humod : u ≡ u' [ZMOD R ^ k]) :
    p ≡ p' [ZMOD R ^ k] := by
  have hdiv : s * R ^ k ∣ N' - N := by
    apply dvd_trans _ hmod.dvd
    simpa only [pow_succ, mul_comm s] using mul_dvd_mul_left (R ^ k) hsR
  rw [hN', hN, show s * u' * p' - s * u * p = s * (u' * p' - u * p) by ring] at hdiv
  have hproducts : u * p ≡ u' * p' [ZMOD R ^ k] :=
    Int.modEq_iff_dvd.mpr (Int.dvd_of_mul_dvd_mul_left hs hdiv)
  apply modEq_cancel_coprime_left (R ^ k) u p p' hu.pow_right
  exact hproducts.trans (humod.symm.mul_right p')

theorem reversal_chain_residue_precision (R : ℤ) (s u u' v v' : ℕ → ℤ) (k : ℕ)
    (hs : ∀ j, s j ≠ 0) (hsR : ∀ j, s j ∣ R) (hu : ∀ j, IsCoprime (u j) R)
    (hv : ∀ j, v j = s j * u j * v (j + 1))
    (hv' : ∀ j, v' j = s j * u' j * v' (j + 1))
    (hmod : v 0 ≡ v' 0 [ZMOD R ^ (k + 1)])
    (humod : ∀ j, u j ≡ u' j [ZMOD R ^ (k + 1)]) :
    ∀ j ≤ k + 1, v j ≡ v' j [ZMOD R ^ (k + 1 - j)] := by
  intro j
  induction j with
  | zero => intro _; simpa using hmod
  | succ j ih =>
    intro hj
    have hj' : j ≤ k := by omega
    have hexp : k + 1 - j = (k - j) + 1 := by omega
    have hprev := ih (by omega)
    rw [hexp] at hprev
    have hunit : u j ≡ u' j [ZMOD R ^ (k - j)] :=
      (humod j).of_dvd (pow_dvd_pow R (by omega : k - j ≤ k + 1))
    have h := reversal_residue_precision R (s j) (u j) (u' j) (v j) (v' j)
      (v (j + 1)) (v' (j + 1)) (k - j) (hs j) (hsR j) (hu j)
        (hv j) (hv' j) hprev hunit
    simpa only [show k + 1 - (j + 1) = k - j by omega] using h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ResidueQuotient.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem modEq_divide_signed {s a b : ℤ} (M : ℕ) (hs : s ≠ 0)
    (ha : s ∣ a) (hb : s ∣ b)
    (h : a ≡ b [ZMOD (s.natAbs * M : ℕ)]) :
    a / s ≡ b / s [ZMOD M] := by
  apply Int.modEq_iff_dvd.mpr
  apply Int.dvd_of_mul_dvd_mul_left hs
  rw [mul_sub, Int.mul_ediv_cancel' hb, Int.mul_ediv_cancel' ha]
  apply dvd_trans _ h.dvd
  have hsabs : s ∣ (s.natAbs : ℤ) := Int.dvd_natCast.mpr (dvd_refl _)
  simpa only [Nat.cast_mul] using mul_dvd_mul_right hsabs (M : ℤ)

noncomputable def residueQuotient (s : ℤ) (M : ℕ)
    (x : ZMod (s.natAbs * M)) : ZMod M :=
  ((x.val : ℤ) / s : ℤ)

theorem residueQuotient_intCast (s : ℤ) (M : ℕ) [NeZero M]
    (hs : s ≠ 0) (a : ℤ) (ha : s ∣ a) :
    residueQuotient s M (a : ZMod (s.natAbs * M)) = (a / s : ℤ) := by
  have : NeZero (s.natAbs * M) :=
    ⟨mul_ne_zero (Int.natAbs_ne_zero.mpr hs) (NeZero.ne M)⟩
  have hmod : ((a : ZMod (s.natAbs * M)).val : ℤ) ≡ a
      [ZMOD (s.natAbs * M : ℕ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hval : s ∣ ((a : ZMod (s.natAbs * M)).val : ℤ) := by
    have hsabs : s ∣ (s.natAbs : ℤ) := Int.dvd_natCast.mpr (dvd_refl _)
    have hdiv : s ∣ a - ((a : ZMod (s.natAbs * M)).val : ℤ) :=
      dvd_trans (dvd_mul_of_dvd_left hsabs (M : ℤ)) hmod.dvd
    simpa only [sub_sub_cancel] using dvd_sub ha hdiv
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr
    (modEq_divide_signed M hs hval ha hmod)

noncomputable def frequencyQuotient (R M : ℕ) (s : ℤ)
    (hsR : s.natAbs ∣ R) (x : ZMod (R * M)) : ZMod M :=
  residueQuotient s M
    (ZMod.castHom (Nat.mul_dvd_mul hsR (dvd_refl M)) _ x)

theorem frequencyQuotient_intCast (R M : ℕ) [NeZero M] (s : ℤ)
    (hs : s ≠ 0) (hsR : s.natAbs ∣ R) (a : ℤ) (ha : s ∣ a) :
    frequencyQuotient R M s hsR (a : ZMod (R * M)) = (a / s : ℤ) := by
  rw [frequencyQuotient, map_intCast]
  exact residueQuotient_intCast s M hs a ha


theorem frequencyQuotient_reversal (R M : ℕ) [NeZero M] (s : ℤ)
    (hs : s ≠ 0) (hsR : s.natAbs ∣ R) (u p : ℤ)
    (U : (ZMod M)ˣ) (hU : (U : ZMod M) = u) :
    frequencyQuotient R M s hsR (s * u * p : ZMod (R * M)) * ↑U⁻¹ = p := by
  have h := frequencyQuotient_intCast R M s hs hsR (s * u * p)
    (dvd_mul_of_dvd_left (dvd_mul_right s u) p)
  have hdiv : (s * u * p) / s = u * p := by
    rw [Int.mul_assoc, Int.mul_ediv_cancel_left _ hs]
  rw [hdiv] at h
  simp only [Int.cast_mul] at h
  rw [h, ← hU]
  calc
    (U : ZMod M) * p * ↑U⁻¹ = (p : ZMod M) * ((U : ZMod M) * ↑U⁻¹) := by ring
    _ = p := by rw [U.mul_inv, mul_one]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/FrequencyTreeSum.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

abbrev FrequencyTree (A : Type) : ℕ → Type
  | 0 => A
  | n + 1 => A × FrequencyTree A n × FrequencyTree A n

instance frequencyTreeFintype (A : Type) [Fintype A] (n : ℕ) :
    Fintype (FrequencyTree A n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype A)
  | succ n ih => exact @instFintypeProd _ _ _ (@instFintypeProd _ _ ih ih)

abbrev frequencyRoot {A : Type} : (n : ℕ) → FrequencyTree A n → A
  | 0, x => x
  | _ + 1, x => x.1

noncomputable def frequencyTreeWeight {A : Type} (K : A → A → A → ℝ) (W : A → ℝ) :
    (n : ℕ) → FrequencyTree A n → ℝ
  | 0, x => W x
  | n + 1, x => K x.1 (frequencyRoot n x.2.1) (frequencyRoot n x.2.2) *
      frequencyTreeWeight K W n x.2.1 * frequencyTreeWeight K W n x.2.2

theorem frequencyTreeWeight_nonneg {A : Type} (K : A → A → A → ℝ) (W : A → ℝ)
    (hK : ∀ a b c, 0 ≤ K a b c) (hW : ∀ a, 0 ≤ W a)
    (n : ℕ) (x : FrequencyTree A n) : 0 ≤ frequencyTreeWeight K W n x := by
  induction n with
  | zero => exact hW x
  | succ n ih => exact mul_nonneg (mul_nonneg (hK _ _ _) (ih x.2.1)) (ih x.2.2)


theorem frequencyTree_sum_le {A : Type} [Fintype A]
    (K : A → A → A → ℝ) (W : A → ℝ) (C : ℝ)
    (hK : ∀ a b c, 0 ≤ K a b c) (hW : ∀ a, 0 ≤ W a) (hC : 0 ≤ C)
    (hsum : ∀ b c, ∑ a : A, K a b c ≤ C) (n : ℕ) :
    (∑ x : FrequencyTree A n, frequencyTreeWeight K W n x) ≤
      C ^ (2 ^ n - 1) * (∑ a : A, W a) ^ (2 ^ n) := by
  induction n with
  | zero => simp [FrequencyTree, frequencyTreeWeight]
  | succ n ih =>
    have hweight := frequencyTreeWeight_nonneg K W hK hW n
    have hsum0 : 0 ≤ ∑ x : FrequencyTree A n, frequencyTreeWeight K W n x :=
      Finset.sum_nonneg fun x _ => hweight x
    have hbound0 : 0 ≤ C ^ (2 ^ n - 1) * (∑ a : A, W a) ^ (2 ^ n) :=
      mul_nonneg (pow_nonneg hC _) (pow_nonneg (Finset.sum_nonneg fun a _ => hW a) _)
    change (∑ x : A × FrequencyTree A n × FrequencyTree A n,
      K x.1 (frequencyRoot n x.2.1) (frequencyRoot n x.2.2) *
        frequencyTreeWeight K W n x.2.1 * frequencyTreeWeight K W n x.2.2) ≤ _
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    calc
      _ = ∑ x : FrequencyTree A n, ∑ y : FrequencyTree A n,
          (∑ a : A, K a (frequencyRoot n x) (frequencyRoot n y)) *
            frequencyTreeWeight K W n x * frequencyTreeWeight K W n y := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro y _
        simp only [Finset.sum_mul]
      _ ≤ ∑ x : FrequencyTree A n, ∑ y : FrequencyTree A n,
          C * frequencyTreeWeight K W n x * frequencyTreeWeight K W n y := by
        exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hsum _ _) (hweight x)) (hweight y)
      _ = C * ((∑ x : FrequencyTree A n, frequencyTreeWeight K W n x) *
          (∑ y : FrequencyTree A n, frequencyTreeWeight K W n y)) := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul]
        ring
      _ ≤ C * ((C ^ (2 ^ n - 1) * (∑ a : A, W a) ^ (2 ^ n)) *
          (C ^ (2 ^ n - 1) * (∑ a : A, W a) ^ (2 ^ n))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul ih ih hsum0 hbound0) hC
      _ = _ := by
        have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by omega
        have hone : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        have hnodes : 2 ^ (n + 1) - 1 = (2 ^ n - 1) + (2 ^ n - 1) + 1 := by omega
        rw [hnodes, hpow, pow_add, pow_add, pow_add, pow_one]
        ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ArithmeticErrorRates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter Asymptotics

theorem arithmetic_exponent_absorption (a b d C c : ℝ) (n : ℕ)
    (hb : 0 < b) (hab : a < b) (hdb : d < b) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop,
      C * L ^ n + C * L * Real.exp (a * L) - c * Real.exp (b * L) ≤
        -Real.exp (d * L) := by
  have hp := (isLittleO_pow_exp_pos_mul_atTop n hb).const_mul_left C
  have hm : (fun L : ℝ => C * (Real.exp (a * L) * L)) =o[atTop]
      (fun L => Real.exp (b * L)) := by
    simpa only [Real.rpow_one] using (isLittleO_exp_mul_rpow_of_lt 1 hab).const_mul_left C
  have he : (fun L : ℝ => Real.exp (d * L)) =o[atTop] (fun L => Real.exp (b * L)) := by
    simpa only [Real.rpow_zero, mul_one] using isLittleO_exp_mul_rpow_of_lt 0 hdb
  have h := ((hp.add hm).add he).bound hc
  filter_upwards [h] with L hL
  simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hL
  have hle := (le_abs_self _).trans hL
  nlinarith

theorem arithmetic_error_absorption (a b d C c : ℝ) (n : ℕ)
    (hb : 0 < b) (hab : a < b) (hdb : d < b) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop,
      Real.exp (C * L ^ n + C * L * Real.exp (a * L)) *
        Real.exp (-c * Real.exp (b * L)) ≤ Real.exp (-Real.exp (d * L)) := by
  filter_upwards [arithmetic_exponent_absorption a b d C c n hb hab hdb hc] with L hL
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith


theorem bulk_variation_error (C : ℝ) :
    ∀ᶠ L : ℝ in atTop,
      Real.exp (C * L ^ 2 + C * L * Real.exp ((1 / 1000 : ℝ) * L)) *
        Real.exp (-Real.exp ((14 / 10000 : ℝ) * L)) ≤
          Real.exp (-Real.exp ((125 / 100000 : ℝ) * L)) := by
  simpa only [one_mul, neg_mul] using
    arithmetic_error_absorption (1 / 1000) (14 / 10000) (125 / 100000) C 1 2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem symbolic_root_error (C c : ℝ) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop,
      Real.exp (C * L ^ 2 + C * L * Real.exp ((1 / 1000 : ℝ) * L)) *
        Real.exp (-c * Real.exp ((4 / 1000 : ℝ) * L)) ≤
          Real.exp (-Real.exp ((2 / 1000 : ℝ) * L)) :=
  arithmetic_error_absorption (1 / 1000) (4 / 1000) (2 / 1000) C c 2
    (by norm_num) (by norm_num) (by norm_num) hc

theorem bulk_progression_error (C c : ℝ) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop,
      Real.exp (C * L ^ 2 + C * L * Real.exp ((14 / 10000 : ℝ) * L)) *
        Real.exp (-c * Real.exp ((16 / 10000 : ℝ) * L)) ≤
          Real.exp (-Real.exp ((125 / 100000 : ℝ) * L)) :=
  arithmetic_error_absorption (14 / 10000) (16 / 10000) (125 / 100000) C c 2
    (by norm_num) (by norm_num) (by norm_num) hc


theorem internal_prime_error (C c : ℝ) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop,
      Real.exp (C * L ^ 2 + C * L * Real.exp ((1 / 1000 : ℝ) * L)) *
        Real.exp (-c * Real.exp ((1 / 100 : ℝ) * L)) ≤
          Real.exp (-Real.exp ((2 / 1000 : ℝ) * L)) :=
  arithmetic_error_absorption (1 / 1000) (1 / 100) (2 / 1000) C c 2
    (by norm_num) (by norm_num) (by norm_num) hc

theorem giant_variation_error (C : ℝ) :
    ∀ᶠ L : ℝ in atTop,
      Real.exp (C * L ^ 2 + C * L * Real.exp ((12 / 1000 : ℝ) * L)) *
        Real.exp (-Real.exp ((15 / 1000 : ℝ) * L)) ≤
          Real.exp (-Real.exp ((13 / 1000 : ℝ) * L)) := by
  simpa only [one_mul, neg_mul] using
    arithmetic_error_absorption (12 / 1000) (15 / 1000) (13 / 1000) C 1 2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem giant_progression_error (C c : ℝ) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop,
      Real.exp (C * L ^ 2 + C * L * Real.exp ((15 / 1000 : ℝ) * L)) *
        Real.exp (-c * Real.exp ((18 / 1000 : ℝ) * L)) ≤
          Real.exp (-Real.exp ((13 / 1000 : ℝ) * L)) :=
  arithmetic_error_absorption (15 / 1000) (18 / 1000) (13 / 1000) C c 2
    (by norm_num) (by norm_num) (by norm_num) hc

theorem giant_integer_error (C c : ℝ) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop,
      Real.exp (C * L ^ 2 + C * L * Real.exp ((15 / 1000 : ℝ) * L)) *
        Real.exp (-c * Real.exp ((49 / 1000 : ℝ) * L)) ≤
          Real.exp (-Real.exp ((13 / 1000 : ℝ) * L)) :=
  arithmetic_error_absorption (15 / 1000) (49 / 1000) (13 / 1000) C c 2
    (by norm_num) (by norm_num) (by norm_num) hc

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/LcmFrequencySum.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

def gcdFrequencyCoordinates (x : ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (x.1.gcd x.2, x.1 / x.1.gcd x.2, x.2 / x.1.gcd x.2)

theorem gcdFrequencyCoordinates_recover (x : ℕ × ℕ) :
    (gcdFrequencyCoordinates x).1 * (gcdFrequencyCoordinates x).2.1 = x.1 ∧
    (gcdFrequencyCoordinates x).1 * (gcdFrequencyCoordinates x).2.2 = x.2 := by
  exact ⟨Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)⟩

theorem gcdFrequencyCoordinates_injective : Function.Injective gcdFrequencyCoordinates := by
  intro x y h
  obtain ⟨hx₁, hx₂⟩ := gcdFrequencyCoordinates_recover x
  obtain ⟨hy₁, hy₂⟩ := gcdFrequencyCoordinates_recover y
  apply Prod.ext
  · exact hx₁.symm.trans ((congrArg (fun z : ℕ × ℕ × ℕ => z.1 * z.2.1) h).trans hy₁)
  · exact hx₂.symm.trans ((congrArg (fun z : ℕ × ℕ × ℕ => z.1 * z.2.2) h).trans hy₂)

theorem gcdFrequencyCoordinates_lcm (a b : ℕ) (ha : 0 < a) :
    (gcdFrequencyCoordinates (a, b)).1 * (gcdFrequencyCoordinates (a, b)).2.1 *
      (gcdFrequencyCoordinates (a, b)).2.2 = a.lcm b := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  obtain ⟨ha', hb'⟩ := gcdFrequencyCoordinates_recover (a, b)
  apply Nat.eq_of_mul_eq_mul_left hg
  calc
    _ = ((gcdFrequencyCoordinates (a, b)).1 * (gcdFrequencyCoordinates (a, b)).2.1) *
        ((gcdFrequencyCoordinates (a, b)).1 * (gcdFrequencyCoordinates (a, b)).2.2) := by
      dsimp [gcdFrequencyCoordinates]
      ring
    _ = a * b := by rw [ha', hb']
    _ = _ := (Nat.gcd_mul_lcm a b).symm

theorem gcdFrequencyCoordinates_mem {N a b : ℕ}
    (ha : a ∈ Finset.Icc 1 N) (hb : b ∈ Finset.Icc 1 N) :
    gcdFrequencyCoordinates (a, b) ∈
      (Finset.Icc 1 N).product ((Finset.Icc 1 N).product (Finset.Icc 1 N)) := by
  obtain ⟨ha₀, haN⟩ := Finset.mem_Icc.mp ha
  obtain ⟨hb₀, hbN⟩ := Finset.mem_Icc.mp hb
  have hap : 0 < a := ha₀
  have hbp : 0 < b := hb₀
  have hg := Nat.gcd_pos_of_pos_left b hap
  have hga := Nat.le_of_dvd hap (Nat.gcd_dvd_left a b)
  have hgb := Nat.le_of_dvd hbp (Nat.gcd_dvd_right a b)
  apply Finset.mem_product.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨hg, hga.trans haN⟩, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_Icc.mpr ⟨Nat.div_pos hga hg, (Nat.div_le_self _ _).trans haN⟩
  · exact Finset.mem_Icc.mpr ⟨Nat.div_pos hgb hg, (Nat.div_le_self _ _).trans hbN⟩

theorem reciprocal_lcm_sum_le_harmonic_cube (N : ℕ) :
    (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N, ((a.lcm b : ℕ) : ℝ)⁻¹) ≤
      (∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹) ^ 3 := by
  let S := Finset.Icc 1 N
  let w : ℕ × ℕ × ℕ → ℝ := fun z => (z.1 : ℝ)⁻¹ * (z.2.1 : ℝ)⁻¹ * (z.2.2 : ℝ)⁻¹
  have hw (x : ℕ × ℕ) (hx : x ∈ S.product S) :
      ((x.1.lcm x.2 : ℕ) : ℝ)⁻¹ = w (gcdFrequencyCoordinates x) := by
    have ha : 0 < x.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hx).1).1
    rw [← gcdFrequencyCoordinates_lcm x.1 x.2 ha]
    simp only [w, Nat.cast_mul, mul_inv_rev]
    ring
  have hsub : (S.product S).image gcdFrequencyCoordinates ⊆ S.product (S.product S) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact gcdFrequencyCoordinates_mem (Finset.mem_product.mp hx).1 (Finset.mem_product.mp hx).2
  calc
    _ = ∑ x ∈ S.product S, w (gcdFrequencyCoordinates x) := by
      simp only [Finset.product_eq_sprod]
      rw [Finset.sum_product S S (fun x => w (gcdFrequencyCoordinates x))]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      exact hw (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩)
    _ = ∑ z ∈ (S.product S).image gcdFrequencyCoordinates, w z := by
      exact (Finset.sum_image (fun _ _ _ _ h => gcdFrequencyCoordinates_injective h)).symm
    _ ≤ ∑ z ∈ S.product (S.product S), w z :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by dsimp [w]; positivity)
    _ = ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, (a : ℝ)⁻¹ * (b : ℝ)⁻¹ * (c : ℝ)⁻¹ := by
      simp only [Finset.product_eq_sprod]
      rw [Finset.sum_product S (S ×ˢ S) w]
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_product S S (fun z => w (a, z))
    _ = _ := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      dsimp [S]
      ring

theorem reciprocal_lcm_sum_le_log_cube (N : ℕ) :
    (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N, ((a.lcm b : ℕ) : ℝ)⁻¹) ≤
      (1 + Real.log N) ^ 3 := by
  have hH : (∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹) ≤ 1 + Real.log N := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      using harmonic_le_one_add_log N
  exact (reciprocal_lcm_sum_le_harmonic_cube N).trans
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hH 3)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ReducedFrequencySum.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

def reducedFrequency (g s : ℕ) : ℕ := s / s.gcd g

theorem reducedFrequency_mul_gcd (g s : ℕ) : reducedFrequency g s * s.gcd g = s :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left s g)

theorem reducedFrequency_mem {N g s : ℕ} (hs : s ∈ Finset.Icc 1 N) :
    reducedFrequency g s ∈ Finset.Icc 1 N := by
  obtain ⟨hs₀, hsN⟩ := Finset.mem_Icc.mp hs
  have hg := Nat.gcd_pos_of_pos_left g (show 0 < s from hs₀)
  exact Finset.mem_Icc.mpr ⟨Nat.div_pos
    (Nat.le_of_dvd hs₀ (Nat.gcd_dvd_left s g)) hg, (Nat.div_le_self _ _).trans hsN⟩


theorem reducedFrequency_fiber_card_le (N g a : ℕ) (hg : g ≠ 0) :
    ((Finset.Icc 1 N).filter fun s => reducedFrequency g s = a).card ≤ g.divisors.card := by
  apply Finset.card_le_card_of_injOn (fun s => s.gcd g)
  · intro s _
    exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right s g, hg⟩
  · intro s hs t ht heq
    change s.gcd g = t.gcd g at heq
    have hsa := (Finset.mem_filter.mp hs).2
    have hta := (Finset.mem_filter.mp ht).2
    calc
      s = reducedFrequency g s * s.gcd g := (reducedFrequency_mul_gcd g s).symm
      _ = reducedFrequency g t * t.gcd g := by rw [hsa, hta, heq]
      _ = t := reducedFrequency_mul_gcd g t

theorem sum_reducedFrequency_le (N g : ℕ) (hg : g ≠ 0)
    (F : ℕ → ℝ) (hF : ∀ a ∈ Finset.Icc 1 N, 0 ≤ F a) :
    (∑ s ∈ Finset.Icc 1 N, F (reducedFrequency g s)) ≤
      g.divisors.card * ∑ a ∈ Finset.Icc 1 N, F a := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun s hs => reducedFrequency_mem (g := g) hs)
    (fun s => F (reducedFrequency g s))]
  calc
    _ ≤ ∑ a ∈ Finset.Icc 1 N, (g.divisors.card : ℝ) * F a := by
      apply Finset.sum_le_sum
      intro a ha
      have heq : (∑ s ∈ (Finset.Icc 1 N).filter (fun s => reducedFrequency g s = a),
          F (reducedFrequency g s)) =
          (((Finset.Icc 1 N).filter (fun s => reducedFrequency g s = a)).card : ℝ) * F a := by
        calc
          _ = ∑ _s ∈ (Finset.Icc 1 N).filter (fun s => reducedFrequency g s = a), F a :=
            Finset.sum_congr rfl fun _ hs => congrArg F (Finset.mem_filter.mp hs).2
          _ = _ := by simp
      rw [heq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast reducedFrequency_fiber_card_le N g a hg)
        (hF a ha)
    _ = _ := (Finset.mul_sum _ _ _).symm


theorem reducedFrequency_lcm_sum_le (N g h : ℕ) (hg : g ≠ 0) (hh : h ≠ 0) :
    (∑ s ∈ Finset.Icc 1 N, ∑ t ∈ Finset.Icc 1 N,
      (((reducedFrequency g s).lcm (reducedFrequency h t) : ℕ) : ℝ)⁻¹) ≤
      (g.divisors.card : ℝ) * h.divisors.card * (1 + Real.log N) ^ 3 := by
  have hfirst := sum_reducedFrequency_le N g hg
    (fun a => ∑ t ∈ Finset.Icc 1 N, ((a.lcm (reducedFrequency h t) : ℕ) : ℝ)⁻¹)
    (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
  calc
    _ ≤ (g.divisors.card : ℝ) *
        ∑ a ∈ Finset.Icc 1 N, ∑ t ∈ Finset.Icc 1 N,
          ((a.lcm (reducedFrequency h t) : ℕ) : ℝ)⁻¹ := hfirst
    _ ≤ (g.divisors.card : ℝ) *
        ∑ a ∈ Finset.Icc 1 N, (h.divisors.card : ℝ) *
          ∑ b ∈ Finset.Icc 1 N, ((a.lcm b : ℕ) : ℝ)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Finset.sum_le_sum
      intro a _
      exact sum_reducedFrequency_le N h hh
        (fun b => ((a.lcm b : ℕ) : ℝ)⁻¹) (fun _ _ => by positivity)
    _ = (g.divisors.card : ℝ) * h.divisors.card *
        (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N, ((a.lcm b : ℕ) : ℝ)⁻¹) := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (reciprocal_lcm_sum_le_log_cube N)
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/SequentialSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

abbrev SplitSamples (A : Type) : ℕ → Type _
  | 0 => Unit
  | n + 1 => A × SplitSamples A n

instance splitSamplesFintype (A : Type) [Fintype A] (n : ℕ) : Fintype (SplitSamples A n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih => exact @instFintypeProd _ _ _ ih

noncomputable def sequentialSupport {A : Type} (test : List A → A → Prop)
    (past : List A) : (n : ℕ) → SplitSamples A n → ℝ
  | 0, _ => 1
  | n + 1, x => if test past x.1 then sequentialSupport test (x.1 :: past) n x.2 else 0

theorem sequentialSupport_nonneg {A : Type} (test : List A → A → Prop)
    (past : List A) (n : ℕ) (x : SplitSamples A n) :
    0 ≤ sequentialSupport test past n x := by
  induction n generalizing past with
  | zero => exact zero_le_one
  | succ n ih =>
    change 0 ≤ if test past x.1 then sequentialSupport test (x.1 :: past) n x.2 else 0
    split_ifs
    · exact ih _ _
    · exact le_rfl


theorem sequentialSupport_average_le {A : Type} [Fintype A] [Nonempty A]
    (test : List A → A → Prop) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (htest : ∀ past, (Fintype.card A : ℝ)⁻¹ *
      (∑ x : A, if test past x then (1 : ℝ) else 0) ≤ ρ)
    (past : List A) (n : ℕ) :
    (Fintype.card A : ℝ)⁻¹ ^ n *
        (∑ x : SplitSamples A n, sequentialSupport test past n x) ≤ ρ ^ n := by
  induction n generalizing past with
  | zero => simp [sequentialSupport, SplitSamples]
  | succ n ih =>
    change (Fintype.card A : ℝ)⁻¹ ^ (n + 1) *
      (∑ x : A × SplitSamples A n,
        if test past x.1 then sequentialSupport test (x.1 :: past) n x.2 else 0) ≤ _
    rw [Fintype.sum_prod_type, pow_succ]
    have heq : (∑ a : A, ∑ x : SplitSamples A n,
        if test past a then sequentialSupport test (a :: past) n x else 0) =
        ∑ a : A, (if test past a then (1 : ℝ) else 0) *
          (∑ x : SplitSamples A n, sequentialSupport test (a :: past) n x) := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : test past a <;> simp [ha]
    rw [heq]
    calc
      _ = (Fintype.card A : ℝ)⁻¹ *
          ∑ a : A, (if test past a then (1 : ℝ) else 0) *
            ((Fintype.card A : ℝ)⁻¹ ^ n *
              (∑ x : SplitSamples A n, sequentialSupport test (a :: past) n x)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ ≤ (Fintype.card A : ℝ)⁻¹ *
          ∑ a : A, (if test past a then (1 : ℝ) else 0) * ρ ^ n := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
        exact Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (ih (a :: past)) (by split_ifs <;> norm_num)
      _ = ((Fintype.card A : ℝ)⁻¹ *
          ∑ a : A, if test past a then (1 : ℝ) else 0) * ρ ^ n := by
        rw [← Finset.sum_mul, mul_assoc]
      _ ≤ ρ * ρ ^ n := mul_le_mul_of_nonneg_right (htest past) (pow_nonneg hρ n)
      _ = ρ ^ (n + 1) := (pow_succ' ρ n).symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/SequentialProductSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem sequentialSupport_average_le_product {A : Type} [Fintype A] [Nonempty A]
    (test : List A → A → Prop) (ρ : ℕ → ℝ) (hρ : ∀ i, 0 ≤ ρ i)
    (htest : ∀ past, (Fintype.card A : ℝ)⁻¹ *
      (∑ x : A, if test past x then (1 : ℝ) else 0) ≤ ρ past.length)
    (past : List A) (n : ℕ) :
    (Fintype.card A : ℝ)⁻¹ ^ n *
        (∑ x : SplitSamples A n, sequentialSupport test past n x) ≤
      ∏ i ∈ Finset.range n, ρ (past.length + i) := by
  induction n generalizing past with
  | zero => simp [sequentialSupport, SplitSamples]
  | succ n ih =>
    let B := ∏ i ∈ Finset.range n, ρ (past.length + 1 + i)
    have hB : 0 ≤ B := Finset.prod_nonneg fun i _ => hρ _
    have htail (a : A) : (Fintype.card A : ℝ)⁻¹ ^ n *
        (∑ x : SplitSamples A n, sequentialSupport test (a :: past) n x) ≤ B := by
      simpa only [List.length_cons, B] using ih (a :: past)
    change (Fintype.card A : ℝ)⁻¹ ^ (n + 1) *
      (∑ x : A × SplitSamples A n,
        if test past x.1 then sequentialSupport test (x.1 :: past) n x.2 else 0) ≤ _
    rw [Fintype.sum_prod_type, pow_succ]
    have heq : (∑ a : A, ∑ x : SplitSamples A n,
        if test past a then sequentialSupport test (a :: past) n x else 0) =
        ∑ a : A, (if test past a then (1 : ℝ) else 0) *
          (∑ x : SplitSamples A n, sequentialSupport test (a :: past) n x) := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : test past a <;> simp [ha]
    rw [heq]
    calc
      _ = (Fintype.card A : ℝ)⁻¹ *
          ∑ a : A, (if test past a then (1 : ℝ) else 0) *
            ((Fintype.card A : ℝ)⁻¹ ^ n *
              (∑ x : SplitSamples A n, sequentialSupport test (a :: past) n x)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ ≤ (Fintype.card A : ℝ)⁻¹ *
          ∑ a : A, (if test past a then (1 : ℝ) else 0) * B := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
        exact Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (htail a) (by split_ifs <;> norm_num)
      _ = ((Fintype.card A : ℝ)⁻¹ *
          ∑ a : A, if test past a then (1 : ℝ) else 0) * B := by
        rw [← Finset.sum_mul, mul_assoc]
      _ ≤ ρ past.length * B := mul_le_mul_of_nonneg_right (htest past) hB
      _ = _ := by
        rw [Finset.prod_range_succ']
        simp only [Nat.add_zero]
        rw [mul_comm (ρ past.length)]
        dsimp [B]
        congr 1
        apply Finset.prod_congr rfl
        intro i _
        congr 1
        omega

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/CRTLineAverage.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem uniform_equiv_pi_average {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] {X : I → Type*} [∀ i, Fintype (X i)]
    (e : A ≃ ∀ i, X i) (f : ∀ i, X i → ℝ) :
    (Fintype.card A : ℝ)⁻¹ * (∑ a, ∏ i, f i (e a i)) =
      ∏ i, (Fintype.card (X i) : ℝ)⁻¹ * ∑ x, f i x := by
  classical
  rw [e.sum_comp (fun x => ∏ i, f i (x i)), Fintype.card_congr e, Fintype.card_pi]
  rw [← Fintype.prod_sum]
  simp only [Nat.cast_prod, Finset.prod_mul_distrib, Finset.prod_inv_distrib]

noncomputable def crtUnitPairEquiv {I : Type*} [Fintype I] (a : I → ℕ)
    (hc : Pairwise (fun i j => (a i).Coprime (a j))) :
    ((ZMod (∏ i, a i))ˣ × (ZMod (∏ i, a i))ˣ) ≃
      (∀ i, (ZMod (a i))ˣ × (ZMod (a i))ˣ) :=
  ((crtUnitEquiv a hc).toEquiv.prodCongr (crtUnitEquiv a hc).toEquiv).trans
    (Equiv.arrowProdEquivProdArrow I (fun i => (ZMod (a i))ˣ)
      (fun i => (ZMod (a i))ˣ)).symm

noncomputable def crtExternalPairEquiv {I : Type*} [Fintype I] (a : I → ℕ)
    (hc : Pairwise (fun i j => (a i).Coprime (a j))) :
    (ZMod (∏ i, a i) × (ZMod (∏ i, a i))ˣ) ≃
      (∀ i, ZMod (a i) × (ZMod (a i))ˣ) :=
  ((ZMod.prodEquivPi a hc).toEquiv.prodCongr (crtUnitEquiv a hc).toEquiv).trans
    (Equiv.arrowProdEquivProdArrow I (fun i => ZMod (a i))
      (fun i => (ZMod (a i))ˣ)).symm

theorem crtUnitPairEquiv_apply {I : Type*} [Fintype I] (a : I → ℕ)
    (hc : Pairwise (fun i j => (a i).Coprime (a j)))
    (u v : (ZMod (∏ i, a i))ˣ) (i : I) :
    crtUnitPairEquiv a hc (u, v) i = (crtUnitEquiv a hc u i, crtUnitEquiv a hc v i) := rfl

theorem crtExternalPairEquiv_apply {I : Type*} [Fintype I] (a : I → ℕ)
    (hc : Pairwise (fun i j => (a i).Coprime (a j)))
    (u : ZMod (∏ i, a i)) (v : (ZMod (∏ i, a i))ˣ) (i : I) :
    crtExternalPairEquiv a hc (u, v) i = (ZMod.prodEquivPi a hc u i, crtUnitEquiv a hc v i) := rfl

theorem crt_unit_pair_average {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℕ) [∀ i, NeZero (a i)] [NeZero (∏ i, a i)]
    (hc : Pairwise (fun i j => (a i).Coprime (a j)))
    (f : ∀ i, (ZMod (a i))ˣ × (ZMod (a i))ˣ → ℝ) :
    (Fintype.card ((ZMod (∏ i, a i))ˣ × (ZMod (∏ i, a i))ˣ) : ℝ)⁻¹ *
      (∑ z, ∏ i, f i (crtUnitPairEquiv a hc z i)) =
    ∏ i, (Fintype.card ((ZMod (a i))ˣ × (ZMod (a i))ˣ) : ℝ)⁻¹ * ∑ z, f i z :=
  uniform_equiv_pi_average (crtUnitPairEquiv a hc) f

theorem crt_external_pair_average {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℕ) [∀ i, NeZero (a i)] [NeZero (∏ i, a i)]
    (hc : Pairwise (fun i j => (a i).Coprime (a j)))
    (f : ∀ i, ZMod (a i) × (ZMod (a i))ˣ → ℝ) :
    (Fintype.card (ZMod (∏ i, a i) × (ZMod (∏ i, a i))ˣ) : ℝ)⁻¹ *
      (∑ z, ∏ i, f i (crtExternalPairEquiv a hc z i)) =
    ∏ i, (Fintype.card (ZMod (a i) × (ZMod (a i))ˣ) : ℝ)⁻¹ * ∑ z, f i z :=
  uniform_equiv_pi_average (crtExternalPairEquiv a hc) f

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/LeafFrequencyBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem sqrt_cost_sublinear (A B ε : ℝ) (_hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ M : ℝ, ∀ m : ℝ, M ≤ m → A * Real.sqrt m + B ≤ ε * m := by
  refine ⟨max ((2 * A / ε) ^ 2) (2 * max B 0 / ε), fun m hm => ?_⟩
  have hmA : (2 * A / ε) ^ 2 ≤ m := (le_max_left _ _).trans hm
  have hmB : 2 * max B 0 / ε ≤ m := (le_max_right _ _).trans hm
  have hm0 : 0 ≤ m := (sq_nonneg _).trans hmA
  have hr := Real.le_sqrt_of_sq_le hmA
  have hA' : A ≤ ε / 2 * Real.sqrt m := by
    have h := (div_le_iff₀ hε).mp hr
    nlinarith
  have hprod := mul_le_mul_of_nonneg_right hA' (Real.sqrt_nonneg m)
  have hsq := Real.sq_sqrt hm0
  have hB' : B ≤ ε / 2 * m := by
    have h := (div_le_iff₀ hε).mp hmB
    have hmax := le_max_left B 0
    nlinarith
  nlinarith

theorem leaf_frequency_budget (r V : ℕ) (Δ m K : ℝ)
    (hV : (V : ℝ) ≤ Real.exp (Δ + Real.sqrt m)) :
    (2 * (V : ℝ)) ^ (2 * r) * Real.exp (-(r : ℝ) * Δ + K) ≤
      Real.exp ((r : ℝ) * Δ + 2 * r * Real.sqrt m + 2 * r * Real.log 2 + K) := by
  calc
    _ ≤ (2 * Real.exp (Δ + Real.sqrt m)) ^ (2 * r) * Real.exp (-(r : ℝ) * Δ + K) :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith) _) (Real.exp_pos _).le
    _ = _ := by
      nth_rw 1 [show (2 : ℝ) = Real.exp (Real.log 2) by rw [Real.exp_log (by norm_num)]]
      rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      ring


theorem leaf_frequency_budget_sublinear (r : ℕ) (K ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, ∀ m : ℝ, M ≤ m → ∀ Δ : ℝ, ∀ V : ℕ,
      (V : ℝ) ≤ Real.exp (Δ + Real.sqrt m) →
      (2 * (V : ℝ)) ^ (2 * r) * Real.exp (-(r : ℝ) * Δ + K) ≤
        Real.exp ((r : ℝ) * Δ + ε * m) := by
  obtain ⟨M, hM⟩ := sqrt_cost_sublinear (2 * r) (2 * r * Real.log 2 + K) ε
    (by positivity) hε
  refine ⟨M, fun m hm Δ V hV => (leaf_frequency_budget r V Δ m K hV).trans ?_⟩
  apply Real.exp_le_exp.mpr
  have h := hM m hm
  linarith

end Ostmann

end OAI

end
