import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part019Defs
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part000Puiseux
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part002SFT
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part012Arrow
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part023PowBound
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.QExpansion
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part003Domain
import Conjectures.Goldbach.OaiDec12B19Schanuel.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Complex
section

/-!
# Evaluating complex Laurent series

We bridge the two faces of meromorphic germs:
* summation at a point (`HasSumAt`), on a punctured disk (`Represents`) or as
  a germ (`AtZero`), compatible with algebraic operations on `LaurentSeries`;
* the analytic API of `MeromorphicAt`.

A function on the punctured disk admits a representing series iff it is holomorphic
and extends meromorphically over the puncture. The series is then unique, the order
matches, and differentiation may be done termwise.
-/

section
noncomputable section

open HahnSeries Set Filter Topology Metric OAI.NumberTheory.Transcendence

namespace LaurentSeries

/-- Summation at a point. Meaningful for nonzero `z`; at zero returns
the constant coefficient even if there is a pole. -/
def HasSumAt (s : ℂ⸨X⸩) (z w : ℂ) : Prop :=
  HasSum (fun n : ℤ => s.coeff n * z ^ n) w

variable {s t : ℂ⸨X⸩} {z x y : ℂ}

lemma HasSumAt.unique (hs : s.HasSumAt z x) (ht : s.HasSumAt z y) : x = y :=
  HasSum.unique hs ht

lemma HasSumAt.zero : HasSumAt 0 z 0 := by simp [HasSumAt]

lemma HasSumAt.add (hs : s.HasSumAt z x) (ht : t.HasSumAt z y) :
    HasSumAt (s + t) z (x + y) := by
  simpa only [HasSumAt, coeff_add, add_mul] using HasSum.add hs ht

lemma HasSumAt.neg (hs : s.HasSumAt z x) : HasSumAt (-s) z (-x) := by
  simpa only [HasSumAt, coeff_neg, neg_mul] using HasSum.neg hs

lemma HasSumAt.sub (hs : s.HasSumAt z x) (ht : t.HasSumAt z y) :
    HasSumAt (s - t) z (x - y) := by simpa [sub_eq_add_neg] using hs.add ht.neg

lemma HasSumAt.smul (c : ℂ) (hs : s.HasSumAt z x) : HasSumAt (c • s) z (c * x) := by
  simpa only [HasSumAt, coeff_smul, smul_eq_mul, mul_assoc] using HasSum.mul_left c hs

lemma HasSumAt.single (i : ℤ) (c : ℂ) :
    HasSumAt (single i c) z (c * z ^ i) := by
  simpa [HasSumAt, coeff_single] using hasSum_single i
    (f := fun n => (HahnSeries.single i c).coeff n * z ^ n)
    (fun n hn => by simp [hn])

lemma HasSumAt.C (c : ℂ) : HasSumAt (C c) z c := by
  simpa [C_apply] using HasSumAt.single (z := z) 0 c

lemma HasSumAt.one : HasSumAt 1 z 1 := by simpa using HasSumAt.C (z := z) 1

lemma HasSumAt.mul (hs : s.HasSumAt z x) (ht : t.HasSumAt z y) (hz : z ≠ 0) :
    HasSumAt (s*t) z (x*y) := by
  unfold HasSumAt at *
  have h := hs.mul ht (by
    apply Summable.of_norm
    simpa only [norm_mul] using hs.summable.norm.mul_of_nonneg ht.summable.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
  let F (i : ℤ) := Finset.antidiagonal s.isPWO_support t.isPWO_support i
  let g : ((i : ℤ) × F i) → ℤ × ℤ := fun p => p.2
  have inj : Function.Injective g := by
    rintro ⟨i, ij, hi⟩ ⟨j, jk, hj⟩ (rfl : ij = jk)
    obtain rfl := (Finset.mem_antidiagonal.mp hi).2.2
    obtain rfl := (Finset.mem_antidiagonal.mp hj).2.2
    rfl
  refine ((inj.hasSum_iff ?_).mpr h).sigma fun i => ?_
  · intro p hp
    by_cases hs : s.coeff p.1 = 0
    · simp [hs]
    by_cases ht : t.coeff p.2 = 0
    · simp [ht]
    exact (hp ⟨⟨_, p, Finset.mem_antidiagonal.mpr ⟨hs, ht, rfl⟩⟩, rfl⟩).elim
  · rw [coeff_mul, Finset.sum_mul, ← Finset.sum_attach (F i)]
    refine (hasSum_fintype _).congr_fun fun j => ?_
    dsimp [g]
    rw [mul_mul_mul_comm, ← zpow_add₀ hz, (Finset.mem_antidiagonal.mp j.2).2.2]

lemma HasSumAt.pow (hs : s.HasSumAt z x) (hz : z ≠ 0) (n : ℕ) :
    HasSumAt (s ^ n) z (x ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact .one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hs hz

lemma HasSumAt.sum {ι : Type*} (S : Finset ι) {s : ι → ℂ⸨X⸩} {x : ι → ℂ}
    (h : ∀ i ∈ S, HasSumAt (s i) z (x i)) :
    HasSumAt (∑ i ∈ S, s i) z (∑ i ∈ S, x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact .zero
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add <|
      ih fun j hj => h j (Finset.mem_insert_of_mem hj)

open scoped PowerSeries

lemma hasSumAt_coe (p : ℂ⟦X⟧) :
    HasSumAt p z x ↔ HasSum (fun n => PowerSeries.coeff n p * z ^ n) x := by
  unfold HasSumAt
  rw [← (Nat.cast_injective (R := ℤ)).hasSum_iff]
  · simp [Function.comp_def, coeff_coe_powerSeries]
  · intro i hi
    have : i < 0 := lt_of_not_ge fun h => hi ⟨i.toNat, Int.toNat_of_nonneg h⟩
    rw [(hasOrder_coe p).coeff_eq_zero this, zero_mul]

lemma hasSumAt_mapHom {R : Type*} [CommRing R] (φ : R →+* ℂ) (s : R⸨X⸩) :
    HasSumAt (mapHom φ s) z x ↔ HasSum (fun n => φ (s.coeff n) * z ^ n) x := by
  simp only [HasSumAt, coeff_mapHom]

open scoped Polynomial in
lemma HasSumAt.polynomial (p : ℂ[X]) (z : ℂ) :
    HasSumAt (p : ℂ⟦X⟧) z (p.eval z) := by
  rw [hasSumAt_coe]
  have := hasSum_taylorSeries
    (f := fun z => p.eval z)
    (fun w _ => (AnalyticOnNhd.eval_polynomial p w trivial).differentiableAt.differentiableWithinAt)
    (x := 0) (r := ‖z‖+1) (z := z) (by simp)
  simpa only [sub_zero, taylorSeries_zero_polynomial] using this

lemma hasSumAt_expand (e : ℕ+) :
    HasSumAt (expand e s) z x ↔ HasSumAt s (z ^ (e : ℕ)) x := by
  have hi : Function.Injective ((e : ℤ) * ·) :=
    mul_right_injective₀ (by positivity)
  unfold HasSumAt
  rw [← hi.hasSum_iff]
  · simp only [Function.comp_def, coeff_expand_mul, zpow_mul, zpow_natCast]
  · intro i h
    rw [coeff_expand_of_not_dvd, zero_mul]
    exact fun ⟨j, hj⟩ => h ⟨j, hj.symm⟩

lemma hasSumAt_rescale (u : ℂˣ) :
    HasSumAt (rescale u s) z x ↔ HasSumAt s (u * z) x := by
  simp [HasSumAt, coeff_rescale, mul_zpow, mul_assoc, mul_left_comm]

/-- The Laurent expansion on a punctured disk. -/
def Represents (s : ℂ⸨X⸩) (r : ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ ⦃z : ℂ⦄, z ≠ 0 → ‖z‖ < r → HasSumAt s z (f z)

/-- The Laurent expansion as a meromorphic germ at 0. -/
def AtZero (s : ℂ⸨X⸩) (f : ℂ → ℂ) : Prop :=
  ∀ᶠ z in 𝓝[≠] (0:ℂ), HasSumAt s z (f z)

/-- Open punctured disk. -/
def punctured (r : ℝ) : Set ℂ := {z | z ≠ 0 ∧ ‖z‖ < r}

variable {r r' : ℝ} {f g : ℂ → ℂ}

lemma punctured_eq (r) : punctured r = ball 0 r \ {0} := by
  ext z; simp [punctured, and_comm]

lemma isOpen_punctured : IsOpen (punctured r) := by
  rw [punctured_eq]
  exact isOpen_ball.sdiff isClosed_singleton

lemma punctured_mem (hr : 0 < r) : punctured r ∈ 𝓝[≠] (0:ℂ) := by
  rw [punctured_eq]
  exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)) self_mem_nhdsWithin

lemma Represents.atZero (hs : Represents s r f) (hr : 0 < r) : AtZero s f :=
  mem_of_superset (punctured_mem hr) fun _ h => hs h.1 h.2

lemma AtZero.exists_represents (hs : AtZero s f) : ∃ r > 0, Represents s r f := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhdsWithin_iff.mp hs
  exact ⟨r, hr, fun z hz hzr => h ⟨by simpa using hzr, hz⟩⟩

lemma Represents.congr (hs : Represents s r f) (eq : EqOn f g (punctured r)) :
    Represents s r g :=
  fun _ hz h => eq ⟨hz, h⟩ ▸ hs hz h

lemma Represents.mono (hs : Represents s r f) (hr : r' ≤ r) : Represents s r' f :=
  fun _ hz h => hs hz (h.trans_le hr)

lemma AtZero.congr (hs : AtZero s f) (eq : f =ᶠ[𝓝[≠] 0] g) : AtZero s g :=
  (eq.and hs).mono fun _ ⟨e, h⟩ => e ▸ h

lemma Represents.zero : Represents 0 r 0 :=
  fun _ _ _ => .zero

lemma Represents.one : Represents 1 r 1 :=
  fun _ _ _ => .one

lemma Represents.single (i : ℤ) (c : ℂ) :
    Represents (single i c) r (fun z => c * z ^ i) :=
  fun _ _ _ => .single i c

lemma Represents.C (c : ℂ) :
    Represents (C c) r (fun _ => c) :=
  fun _ _ _ => .C c

lemma Represents.neg (hs : Represents s r f) :
    Represents (-s) r (-f) :=
  fun _ hz h => (hs hz h).neg

lemma Represents.add (hs : Represents s r f) (ht : Represents t r g) :
    Represents (s + t) r (f + g) :=
  fun _ hz h => (hs hz h).add (ht hz h)

lemma Represents.sub (hs : Represents s r f) (ht : Represents t r g) :
    Represents (s - t) r (f - g) :=
  fun _ hz h => (hs hz h).sub (ht hz h)

lemma Represents.mul (hs : Represents s r f) (ht : Represents t r g) :
    Represents (s * t) r (f * g) :=
  fun _ hz h => (hs hz h).mul (ht hz h) hz

lemma AtZero.zero : AtZero 0 0 :=
  Eventually.of_forall fun _ => .zero

lemma AtZero.one : AtZero 1 1 :=
  Eventually.of_forall fun _ => .one

lemma AtZero.single (i : ℤ) (c : ℂ) :
    AtZero (single i c) (fun z => c * z ^ i) :=
  Eventually.of_forall fun _ => .single i c

lemma AtZero.C (c : ℂ) :
    AtZero (C c) (fun _ => c) :=
  Eventually.of_forall fun _ => .C c

lemma AtZero.neg (hs : AtZero s f) :
    AtZero (-s) (-f) := by
  unfold AtZero at *
  filter_upwards [hs] with z hs using hs.neg

lemma AtZero.add (hs : AtZero s f) (ht : AtZero t g) :
    AtZero (s + t) (f + g) := by
  unfold AtZero at *
  filter_upwards [hs, ht] with z hs ht using hs.add ht

lemma AtZero.sub (hs : AtZero s f) (ht : AtZero t g) :
    AtZero (s - t) (f - g) := by
  unfold AtZero at *
  filter_upwards [hs, ht] with z hs ht using hs.sub ht

lemma AtZero.mul (hs : AtZero s f) (ht : AtZero t g) :
    AtZero (s * t) (f * g) := by
  unfold AtZero at *
  filter_upwards [self_mem_nhdsWithin, hs, ht] with z hz hs ht using hs.mul ht hz

lemma HasSumAt.part (hs : s.HasSumAt z x) (hz : z ≠ 0) :
    HasSumAt s.powerSeriesPart z (z ^ (-s.order) * x) := by
  have eq : HahnSeries.single (-s.order) 1 * s = (s.powerSeriesPart : ℂ⸨X⸩) := by
    nth_rw 2 [← single_order_mul_powerSeriesPart s]
    rw [← mul_assoc, single_mul_single]
    simp
  simpa [eq] using (HasSumAt.single (-s.order) 1).mul hs hz

lemma hasSumAt_zero (s : ℂ⸨X⸩) : HasSumAt s 0 (s.coeff 0) := by
  simpa [HasSumAt] using hasSum_single (f := fun i => s.coeff i * 0 ^ i) 0
    (fun i h => by rw [zero_zpow _ h, mul_zero])

lemma Represents.normal (hs : Represents s r f) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball 0 r) ∧
      EqOn f (fun z => z ^ s.order * g z) (punctured r) ∧
      g 0 = s.coeff s.order := by
  classical
  let g z := if z = 0 then s.coeff s.order else z ^ (-s.order) * f z
  refine ⟨g, ?_, ?_, ite_eq_left rfl⟩
  · apply analyticOnNhd_ball_of_hasSum (a := fun n => PowerSeries.coeff n s.powerSeriesPart)
    intro z hz
    simp only [sub_zero, ← hasSumAt_coe]
    by_cases h : z = 0
    · subst z
      simp only [g, ite_eq_left]
      have : (s.powerSeriesPart : ℂ⸨X⸩).coeff 0 = s.coeff s.order := by
        rw [show (0:ℤ) = ↑(0:ℕ) from rfl, coeff_coe_powerSeries, powerSeriesPart_coeff]
        simp
      rw [← this]
      exact hasSumAt_zero _
    · simp only [g, ite_eq_right h]
      exact (hs h (by simpa using hz)).part h
  · intro z hz
    simp [g, hz.1, mul_inv_cancel_left₀ (zpow_ne_zero _ hz.1)]

lemma AtZero.normal (hs : AtZero s f) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      f =ᶠ[𝓝[≠] 0] (fun z => z ^ s.order * g z) ∧
      g 0 = s.coeff s.order := by
  obtain ⟨r, hr, h⟩ := hs.exists_represents
  obtain ⟨g, hg, e, h₀⟩ := h.normal
  exact ⟨g, hg _ (mem_ball_self hr), e.eventuallyEq_of_mem (punctured_mem hr), h₀⟩

lemma AtZero.eventuallyEq (hs : AtZero s f) (ht : AtZero s g) :
    f =ᶠ[𝓝[≠] 0] g :=
  (Eventually.and hs ht).mono fun _ h => h.1.unique h.2

lemma AtZero.meromorphicAt (hs : AtZero s f) : MeromorphicAt f 0 := by
  obtain ⟨g, hg, e, -⟩ := hs.normal
  exact (((MeromorphicAt.id _).zpow s.order).mul hg.meromorphicAt).congr e.symm

lemma AtZero.orderTop (hs : AtZero s f) :
    s.orderTop = meromorphicOrderAt f 0 := by
  by_cases h : s = 0
  · subst s
    rw [orderTop_zero]
    exact (meromorphicOrderAt_eq_top_iff.mpr (hs.eventuallyEq .zero)).symm
  obtain ⟨g, hg, e, h₀⟩ := hs.normal
  rw [← order_eq_orderTop_of_ne_zero h]
  symm
  refine (meromorphicOrderAt_eq_int_iff hs.meromorphicAt).mpr
    ⟨g, hg, h₀ ▸ coeff_order_eq_zero.not.mpr h, ?_⟩
  simpa [EventuallyEq, smul_eq_mul] using e

lemma AtZero.unique (hs : AtZero s f) (ht : AtZero t f) : s = t := by
  have := (hs.sub ht).orderTop
  simpa [meromorphicOrderAt_eq_top_iff, sub_eq_zero] using this

lemma Represents.unique (hs : Represents s r f) (ht : Represents t r f) (hr : 0 < r) :
    s = t :=
  (hs.atZero hr).unique (ht.atZero hr)

lemma Represents.analyticOnNhd (hs : Represents s r f) :
    AnalyticOnNhd ℂ f (punctured r) := by
  obtain ⟨g, hg, e, -⟩ := hs.normal
  intro z hz
  refine AnalyticAt.congr ?_ (e.symm.eventuallyEq_of_mem (isOpen_punctured.mem_nhds hz))
  exact (analyticAt_id.zpow hz.1).mul (hg _ (by simpa using hz.2))

lemma Represents.differentiableOn (hs : Represents s r f) :
    DifferentiableOn ℂ f (punctured r) := hs.analyticOnNhd.differentiableOn

lemma Represents.taylor (hf : DifferentiableOn ℂ f (ball 0 r)) :
    Represents (taylorSeries 0 f) r f := by
  intro z _ hz
  rw [hasSumAt_coe]
  simpa using hasSum_taylorSeries hf (z := z) (by simpa using hz)

lemma AtZero.taylor (hf : AnalyticAt ℂ f 0) :
    AtZero (taylorSeries 0 f) f := by
  filter_upwards [(eventually_hasSum_taylorSeries hf).filter_mono nhdsWithin_le_nhds]
    with z hz
  simpa [hasSumAt_coe] using hz

lemma exists_represents (hf : MeromorphicAt f 0)
    (hd : DifferentiableOn ℂ f (punctured r)) :
    ∃ s, Represents s r f := by
  obtain ⟨n, h⟩ := hf
  simp only [sub_zero, smul_eq_mul] at h
  have d : DifferentiableOn ℂ (fun z => z ^ n * f z) (ball 0 r) := by
    intro z hz
    by_cases h₀ : z = 0
    · subst z; exact h.differentiableAt.differentiableWithinAt
    · have hmem : z ∈ punctured r := ⟨h₀, by simpa using hz⟩
      exact ((differentiableAt_id.pow _).mul
        (hd.differentiableAt (isOpen_punctured.mem_nhds hmem))).differentiableWithinAt
  refine ⟨_, ((Represents.single (-(n:ℤ)) 1).mul (.taylor d)).congr ?_⟩
  intro z hz
  simp [inv_mul_cancel_left₀ (pow_ne_zero n hz.1)]

lemma exists_atZero (hf : MeromorphicAt f 0) : ∃ s, AtZero s f := by
  obtain ⟨n, h⟩ := hf
  simp only [sub_zero, smul_eq_mul] at h
  refine ⟨_, ((AtZero.single (-(n:ℤ)) 1).mul (.taylor h)).congr ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp [inv_mul_cancel_left₀ (pow_ne_zero n (show z ≠ 0 from hz))]

lemma AtZero.represents (hs : AtZero s f) (hd : DifferentiableOn ℂ f (punctured r)) :
    Represents s r f := by
  intro z hz hz'
  obtain ⟨t, ht⟩ := LaurentSeries.exists_represents hs.meromorphicAt hd
  rw [hs.unique (ht.atZero ((norm_nonneg z).trans_lt hz'))]
  exact ht hz hz'

lemma AtZero.eventually_ne (hs : AtZero s f) (hn : s ≠ 0) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), f z ≠ 0 :=
  (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hs.meromorphicAt).mp <| by
    rw [← hs.orderTop]
    simpa

lemma AtZero.inv (hs : AtZero s f) : AtZero s⁻¹ f⁻¹ := by
  by_cases hn : s = 0
  · subst s
    rw [inv_zero]
    exact AtZero.zero.congr <| (hs.eventuallyEq .zero).mono fun z hz => by simp [hz]
  obtain ⟨t, ht⟩ := exists_atZero hs.meromorphicAt.inv
  have : t * s = 1 := (ht.mul hs).unique <| AtZero.one.congr <|
    (hs.eventually_ne hn).mono fun z hz => by simp [hz]
  rwa [← eq_inv_of_mul_eq_one_left this]

lemma Represents.inv (hs : Represents s r f) (hne : ∀ z ∈ punctured r, f z ≠ 0) :
    Represents s⁻¹ r f⁻¹ := by
  intro z hz h
  exact (hs.atZero ((norm_nonneg z).trans_lt h)).inv.represents
    (hs.differentiableOn.inv hne) hz h

lemma meromorphicAt_of_moderate
    (hd : ∀ᶠ z in 𝓝[≠] (0:ℂ), DifferentiableAt ℂ f z)
    (n : ℕ) (C : ℝ)
    (h : ∀ᶠ z in 𝓝[≠] (0:ℂ), ‖z‖ ^ n * ‖f z‖ ≤ C) :
    MeromorphicAt f 0 := by
  refine ⟨n+1, ?_⟩
  simp only [sub_zero, smul_eq_mul]
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · exact hd.mono fun _ h => (differentiableAt_id.pow _).mul h
  · unfold ContinuousAt
    simp only [zero_pow (Nat.succ_ne_zero _), zero_mul]
    refine squeeze_zero_norm' (a := fun z => ‖z‖ * C) ?_ ?_
    · apply eventually_nhdsWithin_iff.mp at h
      filter_upwards [h] with z hz
      by_cases e : z = 0
      · simp [e]
      rw [norm_mul, norm_pow, pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (hz e) (norm_nonneg _)
    · simpa using (tendsto_id (x := 𝓝 (0:ℂ))).norm.mul_const C

lemma exists_represents_of_moderate (hr : 0 < r) (hd : DifferentiableOn ℂ f (punctured r))
    (n : ℕ) (C : ℝ) (h : ∀ᶠ z in 𝓝[≠] (0:ℂ), ‖z‖ ^ n * ‖f z‖ ≤ C) :
    ∃ s, Represents s r f := by
  refine exists_represents (meromorphicAt_of_moderate ?_ n C h) hd
  filter_upwards [punctured_mem hr] with _ hz
  exact hd.differentiableAt (isOpen_punctured.mem_nhds hz)

/-- Sum if it exists; zero otherwise. -/
def sumAt (s : ℂ⸨X⸩) (z : ℂ) : ℂ := ∑' n, s.coeff n * z ^ n

lemma HasSumAt.sumAt (hs : HasSumAt s z x) : s.sumAt z = x := HasSum.tsum_eq hs

lemma Represents.canonical (hs : Represents s r f) : Represents s r s.sumAt :=
  hs.congr fun _ h => (hs h.1 h.2).sumAt.symm

lemma AtZero.canonical (hs : AtZero s f) : AtZero s s.sumAt :=
  hs.congr (Eventually.mono hs fun _ h => h.sumAt.symm)

variable {e : ℕ+}

lemma Represents.expand (hs : Represents s (r ^ (e:ℕ)) f) :
    Represents (LaurentSeries.expand e s) r (fun z => f (z ^ (e:ℕ))) := by
  intro z hz h
  rw [hasSumAt_expand]
  apply hs (pow_ne_zero _ hz)
  rw [norm_pow]
  exact pow_lt_pow_left₀ h (norm_nonneg _) e.pos.ne'

lemma Represents.of_expand (hs : Represents (LaurentSeries.expand e s) r f) (hr : 0 ≤ r) :
    Represents s (r ^ (e:ℕ)) s.sumAt := by
  intro z hz h
  obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z e.pos
  have hw : w ≠ 0 := by
    rintro rfl
    exact hz (zero_pow e.pos.ne')
  rw [norm_pow] at h
  have := hs hw (lt_of_pow_lt_pow_left₀ _ hr h)
  rw [hasSumAt_expand] at this
  rwa [this.sumAt]

/-! ### Differentiation -/

lemma coeff_derivative_complex (s : ℂ⸨X⸩) (n : ℤ) :
    (derivative ℂ s).coeff n = (n+1 : ℂ) * s.coeff (n+1) := by
  simp [derivative_apply, hasseDeriv_coeff, zsmul_eq_mul]

lemma derivative_complex_coe (p : ℂ⟦X⟧) :
    derivative ℂ (p : ℂ⸨X⸩) = PowerSeries.derivative p := by
  ext n
  rw [coeff_derivative_complex]
  rcases le_or_gt 0 n with h | h
  · lift n to ℕ using h
    rw [← Nat.cast_succ, coeff_coe_powerSeries, coeff_coe_powerSeries, PowerSeries.coeff_derivative]
    push_cast
    ring
  · rw [(hasOrder_coe _).coeff_eq_zero h]
    rcases lt_or_eq_of_le (show n ≤ -1 by omega) with h | rfl
    · rw [(hasOrder_coe _).coeff_eq_zero (by omega), mul_zero]
    · simp

lemma derivative_complex_shift (i : ℤ) (s : ℂ⸨X⸩) :
    derivative ℂ (single i 1 * s) =
      single (i - 1) (i:ℂ) * s + single i 1 * derivative ℂ s := by
  ext n
  simp only [coeff_add, coeff_derivative_complex, coeff_single_mul]
  rw [show n-(i-1) = n+1-i by omega, show n-i+1 = n+1-i by omega]
  push_cast
  ring

lemma AtZero.derivative (hs : AtZero s f) : AtZero (derivative ℂ s) (deriv f) := by
  obtain ⟨g, hg, e, -⟩ := hs.normal
  generalize s.order = i at e
  have tg := AtZero.taylor hg
  have eq := hs.unique (((AtZero.single i 1).mul tg).congr (by simpa [EventuallyEq] using e.symm))
  rw [eq, derivative_complex_shift, derivative_complex_coe, ← taylorSeries_deriv]
  refine (((AtZero.single _ _).mul tg).add
    ((AtZero.single i 1).mul (.taylor hg.deriv))).congr ?_
  filter_upwards [eventually_eventually_nhdsWithin.mpr e, self_mem_nhdsWithin,
    hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with z dz hz hg
  have d := (hasDerivAt_zpow i z (Or.inl hz)).mul hg.differentiableAt.hasDerivAt
  rw [isClosed_singleton.isOpen_compl.nhdsWithin_eq hz] at dz
  simpa using (d.congr_of_eventuallyEq dz).deriv.symm

lemma Represents.derivative (hs : Represents s r f) :
    Represents (derivative ℂ s) r (deriv f) := by
  intro z hz h
  exact (hs.atZero ((norm_nonneg z).trans_lt h)).derivative.represents
    (fun w hw => (hs.analyticOnNhd w hw).deriv.differentiableAt.differentiableWithinAt) hz h

/-! ### Convergent meromorphic germs -/

/-- Convergence in some punctured neighborhood. -/
def Converges (s : ℂ⸨X⸩) : Prop := AtZero s s.sumAt

lemma AtZero.converges (hs : AtZero s f) : Converges s := hs.canonical

lemma Converges.atZero (hs : Converges s) : AtZero s s.sumAt := hs

lemma Converges.derivative (hs : Converges s) : Converges (derivative ℂ s) :=
  hs.atZero.derivative.converges

/-- Subfield of convergent Laurent series. -/
def convergentField : Subfield ℂ⸨X⸩ := {
  carrier := {s | s.Converges}
  zero_mem' := AtZero.zero.converges
  one_mem' := AtZero.one.converges
  , add_mem' {_ _} hs ht := (AtZero.add hs ht).converges
  neg_mem' {_} hs := (AtZero.neg hs).converges
  mul_mem' {_ _} hs ht := (AtZero.mul hs ht).converges
  inv_mem' {_} hs := (AtZero.inv hs).converges }

lemma mem_convergentField : s ∈ convergentField ↔ s.Converges := Iff.rfl

/-- Primitive for Euler derivative, skipping constant coefficient. -/
def eulerPrim (s : ℂ⸨X⸩) : ℂ⸨X⸩ :=
  ⟨fun n => s.coeff n / n, s.isPWO_support.mono <| by
    intro i hi
    exact fun h => hi (by change s.coeff i / i = 0; rw [h, zero_div])⟩

lemma coeff_eulerPrim (s : ℂ⸨X⸩) (n : ℤ) :
    s.eulerPrim.coeff n = s.coeff n / n := rfl

lemma eulerPrim_eqn (s : ℂ⸨X⸩) :
    single (1:ℤ) 1 * derivative ℂ s.eulerPrim = s - single 0 (s.coeff 0) := by
  ext n
  rw [coeff_single_mul, coeff_derivative_complex, coeff_eulerPrim, sub_add_cancel,
    coeff_sub, coeff_single]
  push_cast
  by_cases hn : n = 0
  · subst n; simp
  · have : (n:ℂ) ≠ 0 := by exact_mod_cast hn
    simp [hn]
    field_simp

lemma Converges.eulerPrim (hs : Converges s) : Converges s.eulerPrim := by
  unfold Converges AtZero HasSumAt at *
  filter_upwards [hs] with z hz
  apply Summable.hasSum
  refine hz.summable.norm.of_norm_bounded fun n => ?_
  rw [coeff_eulerPrim, div_mul_eq_mul_div, norm_div]
  by_cases hn : n = 0
  · subst n; simp
  · refine div_le_self (norm_nonneg _) ?_
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hn

lemma HasSumAt.of_norm_le (hs : HasSumAt s z x) {w : ℂ} (hw : ‖w‖ ≤ ‖z‖) :
    HasSumAt s w (s.sumAt w) := by
  by_cases hz : w = 0
  · subst w; rw [(hasSumAt_zero s).sumAt]; exact hasSumAt_zero _
  have hz' : z ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr hz).trans_le hw)
  let p := s.powerSeriesPart
  have tsum : Summable (fun n => PowerSeries.coeff n p * w ^ n) := by
    refine ((hasSumAt_coe p).mp (hs.part hz')).summable.norm.of_norm_bounded fun n => ?_
    simp only [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw _) (norm_nonneg _)
  have h := (HasSumAt.single s.order 1).mul ((hasSumAt_coe _).mpr tsum.hasSum) hz
  dsimp [p] at h
  rw [single_order_mul_powerSeriesPart] at h
  rwa [h.sumAt]

lemma HasSumAt.represents (hs : HasSumAt s z x) : Represents s ‖z‖ s.sumAt :=
  fun _ _ h => hs.of_norm_le h.le

lemma HasSumAt.converges (hs : HasSumAt s z x) (hz : z ≠ 0) : Converges s :=
  (hs.represents.atZero (norm_pos_iff.mpr hz)).converges

end LaurentSeries

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.AV.Basic
section

/-!
# `AGp S`: commutative algebraic groups

Shared across papers 2, 3 and 4. We specify group structures and
homomorphisms as natural operations on points. These come from unique
scheme morphisms by Yoneda + affine covers.

* `G.alg : SFT S`, `G.pt s` for `s : S.pt R`. For `x : G.pt s`, use
  `x.val` and `x.property`. Construct such points with `G.mkPt`.
* `G.map φ h` for `φ : R →+* R'`, `h : s.map φ = s'`. Use explicit
  types `(φ : R →+* R')` if coercions.
* Use `f : G ⟶ H`, `f.pt s`, `f.naturality`. Preadditive.
* `G.End` abbrev for `G ⟶ G`, ring instance via `CategoryTheory.End G`.
* `Presentation` is a constructor for `AGp S`.
* Defeq `G.pt s` with `G.alg.pt s`, at default (not instances)
  transparency; explicit conversion via `G.rawEquiv` if desired.
-/

section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

variable {S : Scheme.{0}} {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R'']
variable {s : S.pt R} {s' : S.pt R'} {s'' : S.pt R''}

def AGp.transferPt (X : SFT S) (φ : R →+* R') (h : s.map φ = s')
    (x : X.pt s) : X.pt s' :=
  ⟨x.val.map φ, by rw [Scheme.pt.pt_map, x.property, h]⟩

/-- Commutative group scheme separated finite type over `S`. -/
structure AGp (S : Scheme.{0}) where
  alg : SFT S
  grp {R : Type} [CommRing R] (s : S.pt R) : AddCommGroup (alg.pt s)
  naturality {R R' : Type} [CommRing R] [CommRing R']
      {s : S.pt R} {s' : S.pt R'} (φ : R →+* R') (h : s.map φ = s')
      (x y : alg.pt s) :
    letI := grp s
    letI := grp s'
    AGp.transferPt alg φ h (x + y) =
      AGp.transferPt alg φ h x + AGp.transferPt alg φ h y

namespace AGp

/-- Points over the base point `s`. Defeq `G.alg.pt s`. -/
def pt (G : AGp S) (s : S.pt R) := G.alg.pt s

variable {G H K : AGp S}

instance : AddCommGroup (G.pt s) := G.grp s

def rawEquiv (G : AGp S) (s : S.pt R) : G.pt s ≃ G.alg.pt s where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl

def pt.val (x : G.pt s) : G.alg.X.pt R := (G.rawEquiv s x).val

@[simp] lemma rawEquiv_val (x : G.pt s) : (G.rawEquiv s x).val = x.val := rfl

@[simp] lemma val_symm_rawEquiv (x : G.alg.pt s) :
    ((G.rawEquiv s).symm x).val = x.val := rfl

@[simp] lemma pt.property (x : G.pt s) : G.alg.π.pt x.val = s :=
  (G.rawEquiv s x).property

def mkPt (G : AGp S) (x : G.alg.X.pt R) (h : G.alg.π.pt x = s) : G.pt s :=
  (G.rawEquiv s).symm ⟨x,h⟩

@[simp] lemma val_mkPt (x : G.alg.X.pt R) (h : G.alg.π.pt x = s) :
    (G.mkPt x h).val = x := rfl

@[simp] lemma mkPt_val (x : G.pt s) : G.mkPt x.val x.property = x := rfl

lemma pt.ext {x y : G.pt s} (h : x.val = y.val) : x = y := Subtype.ext h

def map (G : AGp S) (φ : R →+* R') (h : s.map φ = s') : G.pt s →+ G.pt s' :=
  .mk' (transferPt G.alg φ h) (G.naturality φ h)

lemma val_map (φ : R →+* R') (h : s.map φ = s') (x : G.pt s) :
    (G.map φ h x).val = x.val.map φ := rfl

@[simp] lemma map_id (x : G.pt s) :
    G.map (.id R) s.map_id x = x :=
  pt.ext x.val.map_id

@[simp] lemma map_map (φ : R →+* R') (h : s.map φ = s')
    (ψ : R' →+* R'') (h' : s'.map ψ = s'') (x : G.pt s) :
    G.map ψ h' (G.map φ h x) =
      G.map (ψ.comp φ) (by rw [← s.map_map, h, h']) x :=
  pt.ext (x.val.map_map φ ψ)

lemma map_congr {φ ψ : R →+* R'} {h : s.map φ = s'} {h' : s.map ψ = s'}
    (w : φ = ψ) : G.map φ h = G.map ψ h' := by
  subst ψ; rfl

/-- Base change along a ring isomorphism, as an additive equivalence. -/
def mapEquiv (G : AGp S) (e : R ≃+* R') (h : s.map (e : R →+* R') = s') :
    G.pt s ≃+ G.pt s' where
  __ := G.map (e : R →+* R') h
  invFun := G.map (e.symm : R' →+* R) (by rw [← h]; simp)
  left_inv x := by simp
  right_inv x := by simp

@[simp] lemma mapEquiv_apply (e : R ≃+* R') (h : s.map (e : R →+* R') = s')
    (x : G.pt s) : G.mapEquiv e h x = G.map (e : R →+* R') h x := rfl

@[simp] lemma symm_mapEquiv (e : R ≃+* R') (h : s.map (e : R →+* R') = s') :
    (G.mapEquiv e h).symm = G.mapEquiv e.symm (by rw [← h]; simp) := rfl

/-- Homomorphisms, defined as natural transformations of point functors
which respect addition. Use the symbol `G ⟶ H`. -/
structure Hom (G H : AGp S) where
  pt {R : Type} [CommRing R] (s : S.pt R) : G.pt s →+ H.pt s
  naturality {R R' : Type} [CommRing R] [CommRing R']
      {s : S.pt R} {s' : S.pt R'} (φ : R →+* R') (h : s.map φ = s')
      (x : G.pt s) :
    pt s' (G.map φ h x) = H.map φ h (pt s x)

instance : Category (AGp S) where
  Hom := Hom
  id G := ⟨fun _ => .id _, fun _ _ _ => rfl⟩
  comp f g := ⟨fun s => (g.pt s).comp (f.pt s), fun φ h x => by simp [f.naturality, g.naturality]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

lemma Hom.ext {f g : G ⟶ H}
    (h : ∀ {R : Type} [CommRing R] (s : S.pt R) (x : G.pt s), f.pt s x = g.pt s x) :
    f = g := by
  cases f; cases g
  congr
  funext _ _ s
  exact AddMonoidHom.ext (h s)

@[simp] alias projsch1965p0 := Hom.naturality

@[simp] lemma id_pt : (𝟙 G : G ⟶ G).pt s = .id _ := rfl

@[simp] lemma comp_pt (f : G ⟶ H) (g : H ⟶ K) :
    (f ≫ g).pt s = (g.pt s).comp (f.pt s) := rfl

lemma congr_pt {f g : G ⟶ H} (w : f = g) (x : G.pt s) :
    f.pt s x = g.pt s x := by subst g; rfl

instance : Preadditive (AGp S) := {
  homGroup A B :=
    letI : Add (A ⟶ B) :=
      ⟨fun f g => ⟨fun s => f.pt s + g.pt s, by intros; simp⟩⟩
    letI : Zero (A ⟶ B) :=
      ⟨⟨fun _ => 0, by intros; simp⟩⟩
    letI : Neg (A ⟶ B) :=
      ⟨fun f => ⟨fun s => -f.pt s, by intros; simp⟩⟩
    letI : Sub (A ⟶ B) :=
      ⟨fun f g => ⟨fun s => f.pt s - g.pt s, by intros; simp⟩⟩
    letI : SMul ℕ (A ⟶ B) :=
      ⟨fun n f => ⟨fun s => n • f.pt s, by intros; simp⟩⟩
    letI : SMul ℤ (A ⟶ B) :=
      ⟨fun n f => ⟨fun s => n • f.pt s, by intros; simp⟩⟩
    let eval : (A ⟶ B) → (R : Type) → [CommRing R] → (s : S.pt R) → (A.pt s →+ B.pt s) :=
      fun f _ _ => f.pt
    Function.Injective.addCommGroup eval (fun _ _ h => Hom.ext fun {_} _ s x =>
      congrArg (fun g => g _ s x) h) rfl
      (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  , add_comp _ _ _ f g h := Hom.ext fun s x =>
    map_add (h.pt s) (f.pt s x) (g.pt s x)
  comp_add _ _ _ _ _ _ := rfl }

@[simp] lemma zero_pt : (0 : G ⟶ H).pt s = 0 := rfl

@[simp] lemma add_pt (f g : G ⟶ H) : (f + g).pt s = f.pt s + g.pt s := rfl

@[simp] lemma neg_pt (f : G ⟶ H) : (-f).pt s = -f.pt s := rfl

@[simp] lemma sub_pt (f g : G ⟶ H) : (f - g).pt s = f.pt s - g.pt s := rfl

@[simp] lemma nsmul_pt (n : ℕ) (f : G ⟶ H) : (n • f).pt s = n • f.pt s := rfl

@[simp] lemma zsmul_pt (n : ℤ) (f : G ⟶ H) : (n • f).pt s = n • f.pt s := rfl

def evalHom (G H : AGp S) (s : S.pt R) : (G ⟶ H) →+ G.pt s →+ H.pt s where
  toFun f := f.pt s
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma evalHom_apply (f : G ⟶ H) :
    evalHom G H s f = f.pt s := rfl

@[simp] lemma sum_pt {ι : Type*} (t : Finset ι) (f : ι → (G ⟶ H)) :
    (∑ i ∈ t, f i).pt s = ∑ i ∈ t, (f i).pt s :=
  map_sum (evalHom G H s) _ _

/-- Use `G.End` for the endomorphism ring; product is composition. -/
abbrev End (G : AGp S) := G ⟶ G

instance endRing : Ring (End G) where
  one := 𝟙 G
  mul f g := g ≫ f
  mul_assoc f g h := (Category.assoc h g f).symm
  one_mul f := Category.comp_id f
  mul_one f := Category.id_comp f
  zero_mul f := Limits.comp_zero
  mul_zero f := Limits.zero_comp
  left_distrib f g h := Preadditive.add_comp _ _ _ g h f
  right_distrib f g h := Preadditive.comp_add _ _ _ h f g


lemma end_one : (1 : G.End) = 𝟙 G := rfl

lemma end_mul (f g : G.End) : f * g = g ≫ f := rfl

@[simp] lemma one_pt : (1 : G.End).pt s = .id _ := rfl

@[simp] lemma mul_pt (f g : G.End) :
    (f * g).pt s = (f.pt s).comp (g.pt s) := rfl

lemma end_natCast (n : ℕ) : (n : G.End) = n • 𝟙 G := by rw [← end_one, nsmul_one]

lemma end_intCast (n : ℤ) : (n : G.End) = n • 𝟙 G := by rw [← end_one, zsmul_one]

@[simp] lemma natCast_pt (n : ℕ) : (n : G.End).pt s = n • AddMonoidHom.id _ := by
  rw [end_natCast, nsmul_pt, id_pt]

@[simp] lemma intCast_pt (n : ℤ) : (n : G.End).pt s = n • AddMonoidHom.id _ := by
  rw [end_intCast, zsmul_pt, id_pt]

@[simp] lemma hom_inv_pt (e : G ≅ H) (x : G.pt s) :
    e.inv.pt s (e.hom.pt s x) = x := congr_pt e.hom_inv_id _

@[simp] lemma inv_hom_pt (e : G ≅ H) (x : H.pt s) :
    e.hom.pt s (e.inv.pt s x) = x := congr_pt e.inv_hom_id _

/-- An isomorphism induces pointwise group isomorphisms. -/
def ptEquiv (e : G ≅ H) (s : S.pt R) : G.pt s ≃+ H.pt s where
  __ := e.hom.pt s
  invFun := e.inv.pt s
  left_inv := hom_inv_pt e
  right_inv := inv_hom_pt e

@[simp] lemma ptEquiv_apply (e : G ≅ H) (x : G.pt s) :
    ptEquiv e s x = e.hom.pt s x := rfl

@[simp] lemma ptEquiv_symm (e : G ≅ H) :
    (ptEquiv e s).symm = ptEquiv e.symm s := rfl

lemma bijective_pt (f : G ⟶ H) [IsIso f] (s : S.pt R) : Function.Bijective (f.pt s) :=
  (ptEquiv (asIso f) s).bijective

def isoMk (e : ∀ {R : Type} [CommRing R] (s : S.pt R), G.pt s ≃+ H.pt s)
    (he : ∀ {R R' : Type} [CommRing R] [CommRing R']
      {s : S.pt R} {s' : S.pt R'} (φ : R →+* R') (h : s.map φ = s') (x : G.pt s),
      e s' (G.map φ h x) = H.map φ h (e s x)) : G ≅ H where
  hom := ⟨fun s => (e s).toAddMonoidHom, he⟩
  inv :=
    { pt := fun s => (e s).symm.toAddMonoidHom
      naturality := fun {R R' _ _ s s'} φ h y =>
        (e s').injective (by simp [he]) }
  hom_inv_id := Hom.ext fun s => (e s).symm_apply_apply
  inv_hom_id := Hom.ext fun s => (e s).apply_symm_apply

@[simp] lemma isoMk_hom_pt (e : ∀ {R : Type} [CommRing R] (s : S.pt R), G.pt s ≃+ H.pt s)
    (he) : (isoMk e he).hom.pt s = (e s).toAddMonoidHom := rfl

@[simp] lemma isoMk_inv_pt (e : ∀ {R : Type} [CommRing R] (s : S.pt R), G.pt s ≃+ H.pt s)
    (he) : (isoMk e he).inv.pt s = (e s).symm.toAddMonoidHom := rfl

lemma isIso_of_bijective_pt (f : G ⟶ H)
    (h : ∀ {R : Type} [CommRing R] (s : S.pt R), Function.Bijective (f.pt s)) : IsIso f :=
  (isoMk (fun s => .ofBijective _ (h s)) f.naturality).isIso_hom

section OverRing

variable {k : Type} [CommRing k] {A B : AGp (Sp k)} {p : (Sp k).pt R} {p' : (Sp k).pt R'}

abbrev ratPt (A : AGp (Sp k)) := A.pt (Sp.pt (.id k))

/-- Map a rational point to an R-valued point. -/
def ratMap (A : AGp (Sp k)) (p : (Sp k).pt R) : A.ratPt →+ A.pt p :=
  A.map p.toRingHom (by simp)

lemma val_ratMap (p : (Sp k).pt R) (x : A.ratPt) :
    (A.ratMap p x).val = x.val.map p.toRingHom := rfl

lemma ratMap_sp (ι : k →+* R) :
    A.ratMap (Sp.pt ι) = A.map ι (by simp) :=
  map_congr (Sp.toRingHom_pt ι)

@[simp] lemma ratMap_id (x : A.ratPt) : A.ratMap (Sp.pt (.id k)) x = x := by
  rw [ratMap_sp, map_id]

@[simp] lemma map_ratMap (φ : R →+* R') (h : p.map φ = p') (x : A.ratPt) :
    A.map φ h (A.ratMap p x) = A.ratMap p' x := by
  subst p'
  apply pt.ext
  simp [val_map, val_ratMap]

@[simp] lemma pt_ratMap (p : (Sp k).pt R) (f : A ⟶ B) (x : A.ratPt) :
    f.pt p (A.ratMap p x) = B.ratMap p (f.pt _ x) :=
  f.naturality _ _ _

end OverRing

/-- Builder: giving natural coordinates for points of `X` which already
have additive structures. -/
structure Presentation (X : SFT S) where
  fiber {R : Type} [CommRing R] (s : S.pt R) : Type
  [grp {R : Type} [CommRing R] (s : S.pt R) : AddCommGroup (fiber s)]
  coord {R : Type} [CommRing R] (s : S.pt R) : X.pt s ≃ fiber s
  act {R R' : Type} [CommRing R] [CommRing R']
    {s : S.pt R} {s' : S.pt R'} (φ : R →+* R') (h : s.map φ = s') :
    fiber s →+ fiber s'
  naturality {R R' : Type} [CommRing R] [CommRing R']
    {s : S.pt R} {s' : S.pt R'} (φ : R →+* R') (h : s.map φ = s') (x : X.pt s) :
    coord s' (transferPt X φ h x) = act φ h (coord s x)

namespace Presentation

instance fieldsch1965p1 : OAI.schProjectionType (@grp) := @grp

variable {X : SFT S} (P : Presentation X)

/-- Transfer the group structure. -/
def obj : AGp S where
  alg := X
  grp s := (P.coord s).addCommGroup
  naturality := by
    intro R R' _ _ s s' φ h x y
    apply (P.coord s').injective
    rw [P.naturality]
    change P.act φ h (P.coord s ((P.coord s).symm _)) =
      P.coord s' ((P.coord s').symm _)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, map_add]
    exact congrArg₂ (· + ·) (P.naturality φ h x).symm (P.naturality φ h y).symm

/-- Definitionally, this additive equivalence is `P.coord s` endowed
with the extra structure. -/
def equiv (s : S.pt R) : P.obj.pt s ≃+ P.fiber s :=
  (P.coord s).addEquiv

lemma equiv_map (φ : R →+* R') (h : s.map φ = s') (x : P.obj.pt s) :
    P.equiv s' (P.obj.map φ h x) = P.act φ h (P.equiv s x) :=
  P.naturality _ _ _

lemma map_symm_equiv (φ : R →+* R') (h : s.map φ = s') (x : P.fiber s) :
    P.obj.map φ h ((P.equiv s).symm x) = (P.equiv s').symm (P.act φ h x) := by
  apply (P.equiv s').injective
  simp [P.equiv_map]

end Presentation

end AGp
end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveExpansion
section

/-!
# Laurent q-expansions

For functions on the upper half-plane we use Laurent expansions near infinity,
in q_N(z)=exp(2πiz/N), N a positive integer.
This generalizes Mathlib's q-expansions (power series).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

open UpperHalfPlane LaurentSeries Function Filter Topology

variable {N : ℕ} {f g : ℍ → ℂ} {s t : ℂ⸨X⸩}

def q (N : ℕ) (z : ℍ) : ℂ :=
  Periodic.qParam N z

def HasExpansion (N : ℕ) (f : ℍ → ℂ) (s : ℂ⸨X⸩) : Prop :=
  ∀ᶠ z in atImInfty, HasSumAt s (q N z) (f z)

def Expands (N : ℕ) (f : ℍ → ℂ) : Prop := ∃ s, HasExpansion N f s

def expansion (N : ℕ) (f : ℍ → ℂ) : ℂ⸨X⸩ :=
  Classical.epsilon (HasExpansion N f)

lemma HasExpansion.expands (hs : HasExpansion N f s) : Expands N f := ⟨_, hs⟩

lemma Expands.has (hf : Expands N f) : HasExpansion N f (expansion N f) :=
  Classical.epsilon_spec hf

lemma level_pos (N : ℕ) [NeZero N] : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)

lemma q_ne (N : ℕ) (z : ℍ) : q N z ≠ 0 := Periodic.qParam_ne_zero _

lemma q_mem (N : ℕ) [NeZero N] (z : ℍ) : q N z ∈ punctured 1 :=
  ⟨q_ne N z, norm_qParam_lt_one ..⟩

lemma q_mul_pow (N d : ℕ) [NeZero d] (z : ℍ) : q (N * d) z ^ d = q N z := by
  unfold q Periodic.qParam
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  rw [div_mul_eq_div_div, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne d))]

lemma q_pow (N : ℕ) [NeZero N] (z : ℍ) : q N z ^ N = q 1 z := by
  simpa using q_mul_pow 1 N z

lemma tendsto_q (N : ℕ) [NeZero N] : Tendsto (q N) atImInfty (𝓝[≠] 0) :=
  (Periodic.qParam_tendsto (level_pos N)).comp tendsto_coe_atImInfty

lemma tendsto_q_zero (N : ℕ) [NeZero N] : Tendsto (q N) atImInfty (𝓝 0) :=
  (tendsto_q N).mono_right nhdsWithin_le_nhds

lemma transfer_disk [NeZero N] {P : ℂ → ℂ → Prop}
    (h : ∀ᶠ z in atImInfty, P (q N z) (f z)) :
    ∀ᶠ x in 𝓝[≠] (0 : ℂ), P x (cuspFunction N f x) := by
  have hp := level_pos N
  have ht := tendsto_comap_im_ofComplex.comp (Periodic.invQParam_tendsto hp)
  filter_upwards [ht.eventually h, punctured_mem zero_lt_one] with x h' hx
  dsimp only [comp_apply] at h'
  have eq : q N (ofComplex (Periodic.invQParam N x)) = x := by
    unfold q
    rw [ofComplex_apply_of_im_pos (Periodic.im_invQParam_pos_of_norm_lt_one hp hx.2 hx.1)]
    exact Periodic.qParam_right_inv hp.ne' hx.1
  rw [cuspFunction, Periodic.cuspFunction_eq_of_nonzero _ _ hx.1]
  rwa [eq] at h'

namespace HasExpansion

lemma atZero [NeZero N] (hs : HasExpansion N f s) : AtZero s (cuspFunction N f) :=
  transfer_disk hs

lemma unique [NeZero N] (hs : HasExpansion N f s) (ht : HasExpansion N f t) : s = t :=
  hs.atZero.unique ht.atZero

lemma eq [NeZero N] (hs : HasExpansion N f s) : expansion N f = s :=
  hs.expands.has.unique hs

lemma eventuallyEq (hs : HasExpansion N f s) (ht : HasExpansion N g s) :
    f =ᶠ[atImInfty] g :=
  (Eventually.and hs ht).mono fun _ h => h.1.unique h.2

lemma congr (hs : HasExpansion N f s) (h : f =ᶠ[atImInfty] g) : HasExpansion N g s :=
  (h.and hs).mono fun _ hz => hz.1 ▸ hz.2

lemma ofDisk [NeZero N] {p : ℂ → ℂ} (hp : AtZero s p) : HasExpansion N (p ∘ q N) s :=
  (tendsto_q N).eventually hp

lemma ofDisk_taylor [NeZero N] {p : ℂ → ℂ} (hp : AnalyticAt ℂ p 0) :
    HasExpansion N (p ∘ q N) (taylorSeries 0 p) :=
  ofDisk (.taylor hp)

lemma zero : HasExpansion N 0 0 :=
  Eventually.of_forall fun _ => .zero

lemma one : HasExpansion N 1 1 :=
  Eventually.of_forall fun _ => .one

lemma C (c : ℂ) : HasExpansion N (fun _ => c) (HahnSeries.C c) :=
  Eventually.of_forall fun _ => .C c

lemma single (i : ℤ) : HasExpansion N (fun z => q N z ^ i) (HahnSeries.single i 1) :=
  Eventually.of_forall fun z => by
    simpa using HasSumAt.single (z := q N z) i 1

lemma add (hs : HasExpansion N f s) (ht : HasExpansion N g t) :
    HasExpansion N (f + g) (s + t) :=
  (Eventually.and hs ht).mono fun _ h => h.1.add h.2

lemma neg (hs : HasExpansion N f s) : HasExpansion N (-f) (-s) :=
  Eventually.mono hs fun _ h => h.neg

lemma sub (hs : HasExpansion N f s) (ht : HasExpansion N g t) :
    HasExpansion N (f - g) (s - t) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact hs.add ht.neg

lemma mul (hs : HasExpansion N f s) (ht : HasExpansion N g t) :
    HasExpansion N (f * g) (s * t) :=
  (Eventually.and hs ht).mono fun z h => h.1.mul h.2 (q_ne N z)

lemma smul (c : ℂ) (hs : HasExpansion N f s) : HasExpansion N (c • f) (c • s) :=
  Eventually.mono hs fun _ h => h.smul c

lemma pow (hs : HasExpansion N f s) (n : ℕ) : HasExpansion N (f ^ n) (s ^ n) :=
  Eventually.mono hs fun z h => h.pow (q_ne N z) n

lemma expand (hs : HasExpansion N f s) (d : ℕ+) :
    HasExpansion (N * d) f (LaurentSeries.expand d s) :=
  Eventually.mono hs fun z h => by
    rw [hasSumAt_expand, q_mul_pow]; exact h

variable [NeZero N]

lemma comp_q (hs : HasExpansion N f s) : cuspFunction N f ∘ q N =ᶠ[atImInfty] f :=
  (ofDisk hs.atZero).eventuallyEq hs

lemma eventually_ne (hs : HasExpansion N f s) (hs₀ : s ≠ 0) :
    ∀ᶠ z in atImInfty, f z ≠ 0 := by
  filter_upwards [hs.comp_q, (tendsto_q N).eventually (hs.atZero.eventually_ne hs₀)]
  rintro z hz h
  exact hz ▸ h

lemma inv (hs : HasExpansion N f s) : HasExpansion N f⁻¹ s⁻¹ :=
  (ofDisk hs.atZero.inv).congr hs.comp_q.inv

lemma div (hs : HasExpansion N f s) (ht : HasExpansion N g t) :
    HasExpansion N (f / g) (s / t) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact hs.mul ht.inv

lemma zpow (hs : HasExpansion N f s) (n : ℤ) : HasExpansion N (f ^ n) (s ^ n) := by
  cases n with
  | ofNat n => simpa using hs.pow n
  | negSucc n => simpa using (hs.pow (n+1)).inv

lemma tendsto_iff (hs : HasExpansion N f s) {L : Filter ℂ} :
    Tendsto f atImInfty L ↔ Tendsto (cuspFunction N f) (𝓝[≠] 0) L :=
  ⟨fun h S hS => transfer_disk (P := fun _ y => y ∈ S) (h hS),
    fun h => (h.comp (tendsto_q N)).congr' hs.comp_q⟩

lemma bounded_iff (hs : HasExpansion N f s) :
    IsBoundedAtImInfty f ↔ 0 ≤ s.orderTop := by
  rw [hs.atZero.orderTop]
  constructor
  · intro h
    by_contra! hneg
    have ht := tendsto_norm_atTop_iff_cobounded.mpr
      (hs.tendsto_iff.mpr (tendsto_cobounded_of_meromorphicOrderAt_neg hneg))
    obtain ⟨B, hB⟩ := (Asymptotics.isBigO_one_iff ℝ).mp h
    change ∀ᶠ z in atImInfty, ‖f z‖ ≤ B at hB
    obtain ⟨_, h₁, h₂⟩ := (hB.and (ht.eventually (eventually_gt_atTop B))).exists
    exact h₂.not_ge h₁
  · intro h
    obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hs.atZero.meromorphicAt h
    exact (hs.tendsto_iff.mpr hc).isBigO_one ℝ

lemma zero_iff (hs : HasExpansion N f s) :
    IsZeroAtImInfty f ↔ 0 < s.orderTop := by
  change Tendsto _ _ _ ↔ _
  rw [hs.tendsto_iff, hs.atZero.orderTop,
    tendsto_zero_iff_meromorphicOrderAt_pos hs.atZero.meromorphicAt]

lemma q_one : HasExpansion N (q 1) (HahnSeries.single (N : ℤ) 1) := by
  simpa [q_pow] using single (N := N) N

end HasExpansion

lemma orderTop_pow (s : ℂ⸨X⸩) (n : ℕ) : (s ^ n).orderTop = n • s.orderTop := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, HahnSeries.orderTop_mul, ih, succ_nsmul]

private lemma order_shift (a b : WithTop ℤ) (hb : 0 < b) :
    ∃ n : ℕ, 0 ≤ a + n • b := by
  induction a with
  | top => exact ⟨0, by simp⟩
  | coe a =>
    induction b with
    | top => exact ⟨1, by simp⟩
    | coe b =>
      obtain ⟨n, hn⟩ := Archimedean.arch (-a) (WithTop.coe_pos.mp hb)
      exact ⟨n, by exact_mod_cast (neg_le_iff_add_nonneg'.mp hn)⟩

namespace Expands

lemma mul (hf : Expands N f) (hg : Expands N g) : Expands N (f * g) :=
  (hf.has.mul hg.has).expands

lemma add (hf : Expands N f) (hg : Expands N g) : Expands N (f + g) :=
  (hf.has.add hg.has).expands

lemma sub (hf : Expands N f) (hg : Expands N g) : Expands N (f - g) :=
  (hf.has.sub hg.has).expands

lemma neg (hf : Expands N f) : Expands N (-f) :=
  hf.has.neg.expands

lemma pow (hf : Expands N f) (n : ℕ) : Expands N (f ^ n) :=
  (hf.has.pow n).expands

lemma smul (hf : Expands N f) (c : ℂ) : Expands N (c • f) :=
  (hf.has.smul c).expands

lemma congr (hf : Expands N f) (h : f =ᶠ[atImInfty] g) : Expands N g :=
  (hf.has.congr h).expands

variable [NeZero N]

lemma inv (hf : Expands N f) : Expands N f⁻¹ :=
  hf.has.inv.expands

lemma div (hf : Expands N f) (hg : Expands N g) : Expands N (f / g) :=
  (hf.has.div hg.has).expands

lemma mul_pow (hf : Expands N f) (hg : Expands N g) (hg₀ : IsZeroAtImInfty g) :
    ∃ n : ℕ, IsBoundedAtImInfty (f * g ^ n) := by
  obtain ⟨n, hn⟩ := order_shift (expansion N f).orderTop _ (hg.has.zero_iff.mp hg₀)
  use n
  rwa [(hf.has.mul (hg.has.pow n)).bounded_iff, HahnSeries.orderTop_mul, orderTop_pow]

end Expands

/-- At worst exponential growth at infinity. -/
def Slow (f : ℍ → ℂ) : Prop := ∃ n : ℕ, IsBoundedAtImInfty (f * q 1 ^ n)

lemma Expands.slow [NeZero N] (hf : Expands N f) : Slow f :=
  hf.mul_pow HasExpansion.q_one.expands (tendsto_q_zero 1)

def Period (N : ℕ) (f : ℍ → ℂ) : Prop :=
  Periodic (f ∘ ofComplex) ((N : ℝ) : ℂ)

variable [NeZero N]
open scoped Manifold
set_option maxHeartbeats 1200000 in
lemma cusp_diff (hp : Period N f) (hd : MDiff f) :
    DifferentiableOn ℂ (cuspFunction N f) (punctured 1) := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  rw [← Periodic.qParam_right_inv (level_pos N).ne' hz.1]
  refine Periodic.differentiableAt_cuspFunction (level_pos N).ne' hp ?_
  exact UpperHalfPlane.mdifferentiableAt_iff.mp (hd ⟨_, Periodic.im_invQParam_pos_of_norm_lt_one
    (level_pos N) hz.2 hz.1⟩)

lemma HasExpansion.hasSum (hs : HasExpansion N f s) (hp : Period N f) (hd : MDiff f)
    (z : ℍ) : HasSumAt s (q N z) (f z) := by
  rw [← eq_cuspFunction z (level_pos N).ne' hp]
  exact hs.atZero.represents (cusp_diff hp hd) (q_ne N z) (q_mem N z).2

lemma Slow.expands (hf : Slow f) (hp : Period N f) (hd : MDiff f) : Expands N f := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨C, hC⟩ := (Asymptotics.isBigO_one_iff ℝ).mp hn
  have h : ∀ᶠ z in atImInfty, ‖q N z‖ ^ (N * n) * ‖f z‖ ≤ C := by
    change ∀ᶠ z in atImInfty, ‖f z * q 1 z ^ n‖ ≤ C at hC
    filter_upwards [hC] with z hz
    rwa [← norm_pow, pow_mul, q_pow, mul_comm, ← norm_mul]
  obtain ⟨s, hs⟩ := exists_represents_of_moderate zero_lt_one (cusp_diff hp hd) _ _
    (transfer_disk (P := fun x y => ‖x‖ ^ (N * n) * ‖y‖ ≤ C) h)
  refine ⟨s, Eventually.of_forall fun z => ?_⟩
  rw [← eq_cuspFunction z (level_pos N).ne' hp]
  exact hs (q_ne N z) (q_mem N z).2

lemma hasExpansion_qExpansion (hp : Period N f) (hd : MDiff f) (hb : IsBoundedAtImInfty f) :
    HasExpansion N f (qExpansion N f) :=
  Eventually.of_forall fun z => (hasSumAt_coe _).mpr
    (hasSum_qExpansion (level_pos N) hp hd hb z)

lemma hasExpansion_one (hp : Period 1 f) (hd : MDiff f) (hb : IsBoundedAtImInfty f) :
    HasExpansion 1 f (qExpansion 1 f) := by
  simpa using hasExpansion_qExpansion hp hd hb

lemma HasExpansion.expand_one (hs : HasExpansion 1 f s) (N : ℕ) [NeZero N] :
    HasExpansion N f (LaurentSeries.expand ⟨N, NeZero.pos N⟩ s) := by
  simpa using hs.expand ⟨N, NeZero.pos N⟩

lemma HasExpansion.expand_coeff (hs : HasExpansion 1 f s) (N : ℕ) [NeZero N] (i : ℤ) :
    (expansion N f).coeff (N * i) = s.coeff i := by
  rw [(hs.expand_one N).eq]
  exact coeff_expand_mul ⟨N, NeZero.pos N⟩ _ _

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Model
section

/-!
# Modular curve models: interface

Used in the construction involving modular L-values.

We use a model of the compactified curve X₁(M), M ≥ 5, over ℚ with the cusp
at ∞ rational and with a rational q-expansion principle there. Over the
uncompactified curve we also use an elliptic curve with a rational section.
It has periods `Mz,1` (not `z,1`) and section given by `z`. Informally:
the base curve with its analytic uniformization is the curve classifying
embeddings of μ_M; our family is the quotient by the marked subgroup,
with a section from the duality pairing.

Instead of moduli descriptions or canonicity we use explicit analytic
properties throughout, and construct everything needed, including the
compactification and the rational structure, from scratch. `Model` collects
data and basic properties. There will be further data (regular functions
for dlog symbols). Existence statements and further properties (one-forms /
cusp forms identification) are separate.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter Topology
open UpperHalfPlane CongruenceSubgroup MatrixGroups
open scoped ComplexConjugate

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

open OAI.NumberTheory.Transcendence.Analytic

abbrev Qc : (Sp ℚ).pt ℂ := Sp.pt (algebraMap ℚ ℂ)

def ChartAt {X Y : Type*} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
    (f : X → Y) (x : X) : Prop :=
  ∃ e : Chart X Y, x ∈ e.source ∧ ⇑e = f

/-- Compact and open curve and uniformization. -/
structure CurveModel (M : ℕ) where
  hM : 5 ≤ M

  X : SchFT ℚ
  Y : SchFT ℚ
  inc : Y ⟶ X
  [smooth_X : Smooth X.π]
  dim_X (x) : X.π.rdim x = 1
  [projective_X : IsProjective X.π]
  [affine_Y : IsAffine Y.X]
  [open_inc : IsOpenImmersion inc.hom]

  u : ℍ → Y.pt Qc
  chart_u (z : ℍ) : ChartAt (u ∘ ofComplex) (z : ℂ)
  surj_u : Function.Surjective u
  u_eq_iff {z w} :
    u z = u w ↔ ∃ γ ∈ Gamma1 M, γ • z = w
  u_conj (z) : (u z).val.map (conj : ℂ →+* ℂ) = (u (J • z)).val

  /-- Cusp parametrization. The positive integer width is characterized
  implicitly by `disk_q` and the local biholomorphism. -/
  disk : SL(2, ℤ) → ℂ → X.pt Qc
  width : SL(2, ℤ) → ℕ
  width_one : width 1 = 1
  width_pos (γ) : 0 < width γ
  width_dvd (γ) : width γ ∣ M
  /-- Period condition (as in slashed modular form q-expansions).
  No negative sign needed, by the lower bound on M. -/
  width_mem (γ) : γ * ModularGroup.T ^ width γ * γ⁻¹ ∈ Gamma1 M
  disk_q (γ : SL(2, ℤ)) (z : ℍ) :
    disk γ (Function.Periodic.qParam (width γ) z) = inc.pt (u (γ • z))
  chart_disk (γ) : ChartAt (disk γ) 0
  cusps : (Set.range (inc.pt : _ → X.pt Qc))ᶜ = Set.range (fun γ => disk γ 0)
  finite_cusps : (Set.range (fun γ => disk γ 0)).Finite

  /-- The rationality condition: regular functions have rational Taylor
  coefficients in the disk at ∞; in particular ∞ is rational. -/
  rational {r : X.X.Raw} :
    X.X.RegAt (disk 1 0).val.support r →
    ∀ n : ℕ, ∃ a : ℚ, (a : ℂ) = iteratedDeriv n (fun q => (disk 1 q).val.eval r) 0

  diamondX (γ : Gamma0 M) : X ⟶ X
  diamondY (γ : Gamma0 M) : Y ⟶ Y
  diamond_inc (γ) : diamondY γ ≫ inc = inc ≫ diamondX γ
  diamond_u (γ) (z) : (diamondY γ).pt (u z) = u (γ.val • z)

instance fieldsch19177p0 : OAI.schProjectionType (@CurveModel.smooth_X) := @CurveModel.smooth_X
instance fieldsch19177p1 : OAI.schProjectionType (@CurveModel.projective_X) := @CurveModel.projective_X
instance fieldsch19177p2 : OAI.schProjectionType (@CurveModel.affine_Y) := @CurveModel.affine_Y
instance fieldsch19177open : OAI.schProjectionType (@CurveModel.open_inc) := @CurveModel.open_inc

abbrev totalSpace (Y : SchFT ℚ) (E : AGp Y.X) : SchFT ℚ :=
  ⟨E.alg.X, E.alg.π ≫ Y.π⟩

def totalPt {Y : SchFT ℚ} {E : AGp Y.X} (y : Y.pt Qc) (x : E.pt y.val) :
    (totalSpace Y E).pt Qc :=
  ⟨x.val, by change (E.alg.π ≫ Y.π).pt _ = _; rw [Scheme.pt.pt_comp, x.property, y.property]⟩

/-- Adding the family, exponential and marked sections. -/
structure Model (M : ℕ) extends CurveModel M where
  E : AGp Y.X
  [smooth_E : Smooth E.alg.π]
  dim_E (x) : E.alg.π.rdim x = 1
  [projective_E : IsProjective E.alg.π]

  exp (z : ℍ) : ℂ →+ E.pt (u z).val
  surj_exp (z) : Function.Surjective (exp z)
  ker_exp {z t} :
    exp z t = 0 ↔ ∃ a b : ℤ, t = (a : ℂ) * (M * (z : ℂ)) + b
  chart_total (z : ℍ) (t : ℂ) :
    ChartAt (fun p : ℂ × ℂ => totalPt (u (ofComplex p.1)) (exp (ofComplex p.1) p.2))
      ((z : ℂ), t)
  exp_smul {γ : SL(2, ℤ)} (h : γ ∈ Gamma1 M) (z) (t) :
    (exp (γ • z) (t / denom γ z)).val = (exp z t).val
  exp_conj (z t) :
    (exp z t).val.map (conj : ℂ →+* ℂ) = (exp (J • z) (-conj t)).val

  P (b : ZMod M) : Y.X ⟶ E.alg.X
  P_π (b) : P b ≫ E.alg.π = 𝟙 _
  P_u (b) (z : ℍ) : (P b).pt (u z).val = (exp z (b.val * (z : ℂ))).val

  diamondE (γ : Gamma0 M) : E.alg.X ⟶ E.alg.X
  diamond_π (γ) : diamondE γ ≫ E.alg.π = E.alg.π ≫ (diamondY γ).hom
  diamond_exp (γ) (z t) :
    (diamondE γ).pt (exp z t).val = (exp (γ.val • z) (t / denom γ.val z)).val

instance fieldsch19177p3 : OAI.schProjectionType (@Model.smooth_E) := @Model.smooth_E
instance fieldsch19177p4 : OAI.schProjectionType (@Model.projective_E) := @Model.projective_E

/-- Availability (without the dlog data). -/
class Models : Prop where
  exists_model (M : ℕ) (hM : 5 ≤ M) : Nonempty (Model M)

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Elliptic.HPlot
section

/-!
# Local charts and upper half plane plots

Analytic support for the geometry of modular curve models.
-/

section
noncomputable section

open Filter Topology UpperHalfPlane MatrixGroups OAI.NumberTheory.Transcendence.Analytic

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

/-! ## `ChartAt` API -/

namespace ChartAt

variable {X Y Z W : Type*} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  [TopologicalSpace Z] [Plots Z] [TopologicalSpace W] [Plots W] {x : X} {z : Z} {f : X → Y}

lemma regAt (h : ChartAt f x) {k : Reg} : RegAt k f x := by
  obtain ⟨e, he, rfl⟩ := h
  exact (e.regAt he).mono k.le_hol

lemma continuousAt (h : ChartAt f x) : ContinuousAt f x :=
  (h.regAt (k := .hol)).continuousAt

lemma map_nhds (h : ChartAt f x) : Filter.map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨e, he, rfl⟩ := h
  exact e.map_nhds_eq he

lemma exists_inverse (h : ChartAt f x) : ∃ g : Y → X, RegAt .hol g (f x) ∧
    (∀ᶠ t in 𝓝 x, g (f t) = t) ∧ (∀ᶠ t in 𝓝 (f x), f (g t) = t) := by
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨e.symm, e.symm_regAt (e.map_source he), e.eventually_left_inv he,
    e.eventually_right_inv (e.map_source he)⟩

lemma of_inverse (g : Y → X) (hf : RegAt .hol f x) (hg : RegAt .hol g (f x))
    (hl : ∀ᶠ t in 𝓝 x, g (f t) = t) (hr : ∀ᶠ t in 𝓝 (f x), f (g t) = t) :
    ChartAt f x := by
  obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp (hl.and hf.eventually)
  obtain ⟨V, hV, hv, hy⟩ := mem_nhds_iff.mp (hr.and hg.eventually)
  have hc : ContinuousOn f U := fun _ ht => (hU ht).2.continuousAt.continuousWithinAt
  have hd : ContinuousOn g V := fun _ ht => (hV ht).2.continuousAt.continuousWithinAt
  let e : PartialEquiv X Y := {
    toFun := f, invFun := g, source := U ∩ f ⁻¹' V, target := V ∩ g ⁻¹' U
    map_source' := fun t ht =>
      ⟨ht.2, show g (f t) ∈ U by rw [(hU ht.1).1]; exact ht.1⟩
    map_target' := fun t ht =>
      ⟨ht.2, show f (g t) ∈ V by rw [(hV ht.1).1]; exact ht.1⟩
    left_inv' := fun _ ht => (hU ht.1).1
    right_inv' := fun _ ht => (hV ht.1).1
  }
  exact ⟨RegChart.ofPartialEquiv e (hc.isOpen_inter_preimage ho hv)
    (hd.isOpen_inter_preimage hv ho) (fun _ ht => (hU ht.1).2) (fun _ ht => (hV ht.1).2),
    ⟨hx, hy⟩, rfl⟩

lemma congr (h : ChartAt f x) {f' : X → Y} (he : f =ᶠ[𝓝 x] f') : ChartAt f' x := by
  obtain ⟨g, hg, hl, hr⟩ := h.exists_inverse
  apply of_inverse g (h.regAt.congr he) (he.self_of_nhds ▸ hg)
  · filter_upwards [hl, he] with t ht ht'
    rwa [← ht']
  · rw [← he.self_of_nhds]
    have lt : Tendsto g (𝓝 (f x)) (𝓝 x) := by simpa [hl.self_of_nhds] using hg.continuousAt.tendsto
    filter_upwards [hr, lt.eventually he] with t ht ht'
    exact ht'.symm.trans ht

lemma id : ChartAt id x :=
  ⟨RegChart.refl .., Set.mem_univ _, rfl⟩

lemma comp {g : Y → Z} (hg : ChartAt g (f x)) (hf : ChartAt f x) :
    ChartAt (g ∘ f) x := by
  obtain ⟨e, he, rfl⟩ := hf
  obtain ⟨d, hd, rfl⟩ := hg
  refine ⟨e.trans d, ?_, rfl⟩
  rw [RegChart.trans_source]
  exact ⟨he, hd⟩

lemma prod {g : Z → W} (hf : ChartAt f x) (hg : ChartAt g z) :
    ChartAt (Prod.map f g) (x, z) := by
  obtain ⟨e, he, rfl⟩ := hf
  obtain ⟨d, hd, rfl⟩ := hg
  exact ⟨e.prod d, ⟨he, hd⟩, rfl⟩

lemma regAt_comp_iff (h : ChartAt f x) {g : Y → Z} {k : Reg} :
    RegAt k (g ∘ f) x ↔ RegAt k g (f x) := by
  rcases h with ⟨e, he, rfl⟩

  exact e.regAt_comp_iff k.le_hol he

end ChartAt

/-! ## Upper half plane -/

instance : Plots ℍ := Plots.induced (fun z : ℍ => (z : ℂ))

variable {k : Reg} {X : Type*} [TopologicalSpace X] [Plots X]

lemma regAt_upper_coe {z : ℍ} : RegAt k (fun w : ℍ => (w : ℂ)) z :=
  regAt_induced _ continuous_coe

lemma regAt_upper_iff {f : X → ℍ} {x : X} :
    RegAt k f x ↔ RegAt k (fun t => (f t : ℂ)) x :=
  regAt_induced_iff _ isEmbedding_coe.isInducing

lemma regAt_ofComplex {z : ℂ} (hz : 0 < z.im) : RegAt k ofComplex z :=
  regAt_upper_iff.mpr (regAt_id.congr (eventuallyEq_coe_comp_ofComplex hz).symm)

lemma chart_upper_coe (z : ℍ) : ChartAt (fun w : ℍ => (w : ℂ)) z :=
  .of_inverse ofComplex regAt_upper_coe (regAt_ofComplex z.im_pos)
    (.of_forall ofComplex_apply) (eventuallyEq_coe_comp_ofComplex z.im_pos)

lemma chart_ofComplex {z : ℂ} (hz : 0 < z.im) : ChartAt ofComplex z :=
  .of_inverse (fun w => w) (regAt_ofComplex hz) regAt_upper_coe
    (eventuallyEq_coe_comp_ofComplex hz) (.of_forall ofComplex_apply)

lemma regAt_upper_domain {f : ℍ → X} {z : ℍ} :
    RegAt k f z ↔ RegAt k (f ∘ ofComplex) (z : ℂ) := by
  rw [(chart_ofComplex z.im_pos).regAt_comp_iff, ofComplex_apply]

lemma pureDim_upper : PureDim ℍ 1 := by
  intro z
  obtain ⟨e, he, -⟩ := chart_upper_coe z
  exact (e.hasDim_iff he).mp (pureDim_complex _)

instance : CManifold ℍ := pureDim_upper.cManifold

lemma holAt_upper_iff {f : ℍ → ℂ} {z : ℍ} :
    HolAt f z ↔ AnalyticAt ℂ (f ∘ ofComplex) (z : ℂ) :=
  regAt_upper_domain.trans holAt_iff

open scoped Manifold

lemma mdiff_iff_holAt {f : ℍ → ℂ} :
    MDiff f ↔ ∀ z, HolAt f z := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  simp only [holAt_upper_iff]
  exact ⟨fun h z => h.analyticAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos),
    fun h z hz => (h ⟨z, hz⟩).differentiableAt.differentiableWithinAt⟩

lemma regAt_upper {f : ℍ → ℂ} (hf : MDiff f) (z : ℍ) :
    RegAt k f z :=
  (mdiff_iff_holAt.mp hf z).mono k.le_hol

lemma regAt_denom (g : GL (Fin 2) ℝ) (z : ℍ) :
    RegAt k (fun w : ℍ => denom g w) z :=
  regAt_upper (mdifferentiable_denom g) z

lemma regAt_smul_GL {g : GL (Fin 2) ℝ} (hg : 0 < g.val.det) (z : ℍ) :
    RegAt k (fun w => g • w) z := by
  rw [regAt_upper_iff]
  exact regAt_upper (mdifferentiable_coe.comp (mdifferentiable_smul hg)) z

lemma regAt_smul_SL (γ : SL(2, ℤ)) (z : ℍ) :
    RegAt k (fun w => γ • w) z :=
  regAt_smul_GL (g := γ) (by
    change 0 < (γ : SL(2, ℝ)).val.det; rw [(γ : SL(2, ℝ)).property]; exact one_pos) z

lemma chart_smul_SL (γ : SL(2, ℤ)) (z : ℍ) :
    ChartAt (fun w => γ • w) z :=
  .of_inverse (fun w => γ⁻¹ • w) (regAt_smul_SL γ z) (regAt_smul_SL _ _)
    (.of_forall (inv_smul_smul γ)) (.of_forall (smul_inv_smul γ))

/-! ## Uniformization in these coordinates -/

variable {M : ℕ}

lemma CurveModel.chart_u_upper (C : CurveModel M) (z : ℍ) : ChartAt C.u z :=
  ((C.chart_u z).comp (chart_upper_coe z)).congr (.of_forall (fun _ => by simp))

lemma Model.chart_exp_upper (S : Model M) (z : ℍ) (t : ℂ) :
    ChartAt (fun p : ℍ × ℂ => totalPt (S.u p.1) (S.exp p.1 p.2)) (z, t) := by
  refine ((S.chart_total z t).comp (f := Prod.map (fun w : ℍ => (w : ℂ)) id) (x := (z,t))
    ((chart_upper_coe z).prod .id)).congr (.of_forall ?_)
  rintro ⟨a,b⟩
  change totalPt _ (S.exp (ofComplex (a : ℂ)) b) = _
  rw [ofComplex_apply]

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic

end
end
end

-- OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveDisks
section

/-!
# Uniformization and disks

Let H be a finite index neat subgroup of SL₂(ℤ) (e.g. contained in
Γ₁(M), M≥5, or Γ(M), M≥3).
On any compact smooth curve with an open ℍ / H and finite frontier,
disk parameters for cusps.

The cusp q-disk of the correct width is a chart on the punctured disk
near 0 by elementary fundamental domain calculations. It has no cluster
points in the open as q → 0. So by connectedness it tends to a limit;
this gives the extension over 0. Being injective, it is again a chart.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

open Filter Topology Set UpperHalfPlane CongruenceSubgroup MatrixGroups
open OAI.NumberTheory.Transcendence.Analytic

/-! ## Curve charts -/

variable {X : Type*} [TopologicalSpace X] [Plots X]

lemma chart_to_complex {x : X} (h : HasDim x 1) :
    ∃ e : Chart X ℂ, x ∈ e.source := by
  obtain ⟨e, he⟩ := h
  let l : Cn 1 ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique _ _ _
  refine ⟨e.trans (Chart.ofCLE l), ?_⟩
  rw [RegChart.trans_source]
  exact ⟨he, trivial⟩

/-- A locally injective holomorphic map of curves is locally an isomorphism. -/
lemma chartAt_of_univalent_complex {z : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z)
    {s : Set ℂ} (hs : s ∈ 𝓝 z) (hi : InjOn f s) :
    ChartAt f z := by
  let g := Function.invFunOn f s
  have left : LeftInvOn g f s := hi.leftInvOn_invFunOn
  have nonconst (w : ℂ) (hw : s ∈ 𝓝 w) :
      ¬ ∀ᶠ y in 𝓝 w, f y = f w := by
    intro h
    obtain ⟨y, ⟨hy,e⟩,ne⟩ := (((eventually_mem_set.mpr hw).and h).filter_mono
      (nhdsWithin_le_nhds (s := {w}ᶜ)) |>.and (eventually_mem_nhdsWithin)).exists
    exact ne (hi hy (mem_of_mem_nhds hw) e)
  have map (w : ℂ) (hw : s ∈ 𝓝 w) (ha : AnalyticAt ℂ f w) :
      map f (𝓝 w) = 𝓝 (f w) :=
    le_antisymm ha.continuousAt
      (ha.eventually_constant_or_nhds_le_map_nhds.resolve_left (nonconst w hw))
  have d : ∀ᶠ w in 𝓝[≠] z, deriv f w ≠ 0 := by
    refine hf.deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
    intro h
    obtain ⟨u,hu,op,hz⟩ := mem_nhds_iff.mp (hf.eventually_analyticAt.and h)
    have ho := op.isOpen_inter_preimage_of_deriv_eq_zero
      (fun w hw => (hu hw).1.differentiableAt.differentiableWithinAt)
      (fun w hw => (hu hw).2) {f z}
    exact nonconst z hs ((ho.eventually_mem ⟨hz,rfl⟩).mono fun _ hw => hw.2)
  have rg : ∀ᶠ y in 𝓝 (f z), f (g y) = y := by
    rw [←map z hs hf, eventually_map]
    filter_upwards [hs] with w hw
    rw [left hw]
  have cg (w : ℂ) (hw : s ∈ 𝓝 w) (ha : AnalyticAt ℂ f w) : ContinuousAt g (f w) := by
    rw [ContinuousAt, ← map w hw ha, tendsto_map'_iff, left (mem_of_mem_nhds hw)]
    exact tendsto_id.congr' (by filter_upwards [hw] with y hy; exact (left hy).symm)
  have dg : ∀ᶠ y in 𝓝[≠] (f z), DifferentiableAt ℂ g y := by
    rw [eventually_nhdsWithin_iff]
    have eh := rg.eventually_nhds
    rw [←map z hs hf, eventually_map] at eh ⊢
    filter_upwards [eh, eventually_mem_nhds_iff.mpr hs, hf.eventually_analyticAt,
      eventually_nhdsWithin_iff.mp d] with w hw hu ha hn hne
    have hd := hn (show w ≠ z from ne_of_apply_ne f hne)
    refine (HasDerivAt.of_local_left_inverse (cg w hu ha) ?_ hd hw).differentiableAt
    rw [left (mem_of_mem_nhds hu)]
    exact ha.differentiableAt.hasDerivAt
  have ag := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt dg
    (cg z hs hf)
  exact .of_inverse g (holAt_iff.mpr hf) (holAt_iff.mpr ag)
    (by filter_upwards [hs] with y hy; exact left hy) rg

lemma chartAt_of_univalent {z : ℂ} {f : ℂ → X}
    (hf : ContinuousAt f z)
    (ha : ∀ᶠ w in 𝓝[≠] z, HolAt f w)
    {s : Set ℂ} (hs : s ∈ 𝓝 z) (hi : InjOn f s) (hd : HasDim (f z) 1) :
    ChartAt f z := by
  obtain ⟨e, he⟩ := chart_to_complex hd
  have hem := hf.eventually (e.open_source.eventually_mem he)
  have ae : AnalyticAt ℂ (e ∘ f) z := by
    refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      ((e.continuousAt he).comp hf)
    filter_upwards [ha, hem.filter_mono nhdsWithin_le_nhds] with w haw hew
    exact (holAt_iff.mp ((e.regAt hew).comp haw)).differentiableAt
  have u : s ∩ f ⁻¹' e.source ∈ 𝓝 z := inter_mem hs hem
  have c := chartAt_of_univalent_complex ae u
    (fun _ hx _ hy eq => hi hx.1 hy.1 (e.injOn hx.2 hy.2 eq))
  have d : ChartAt e.symm ((e ∘ f) z) := ⟨e.symm,e.map_source he,rfl⟩
  exact (d.comp c).congr <| hem.mono fun w hw => e.left_inv hw

variable {M : ℕ}
variable {H : Subgroup (SL(2, ℤ))}

/-- Traces of elements of absolute trace ≤2 are 2. -/
def IsNeat (H : Subgroup (SL(2, ℤ))) : Prop :=
  ∀ g ∈ H, -2 ≤ g.val.trace → g.val.trace ≤ 2 → g.val.trace = 2

lemma IsNeat.gamma1 (hM : 5 ≤ M) (le : H ≤ Gamma1 M) : IsNeat H := by
  intro g hg h₁ h₂
  have hd : (M : ℤ) ∣ 2 - g.val.trace := by
    obtain ⟨ha,hb,-⟩ := (Gamma1_mem M g).mp (le hg)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    simp [Matrix.trace_fin_two, ha, hb]
    ring
  by_contra hne
  have := Int.le_of_dvd (show 0 < 2 - g.val.trace by omega) hd
  omega

lemma IsNeat.gamma (hM : 3 ≤ M) (le : H ≤ Gamma M) : IsNeat H := by
  intro g hg h₁ h₂
  have hd : (M : ℤ) * M ∣ 2 - g.val.trace := by
    have := g.property
    rw [Matrix.det_fin_two] at this
    rw [Matrix.trace_fin_two, show 2 - _ = (g 0 0 - 1) * (g 1 1 - 1) - g 0 1 * g 1 0 by
      linear_combination -this]
    obtain ⟨ha,hb,hc,hd⟩ := Gamma_mem.mp (le hg)
    refine dvd_sub (mul_dvd_mul ?_ ?_) (mul_dvd_mul ?_ ?_)
    all_goals rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp [*]
  by_contra hne
  have := Int.le_of_dvd (show 0 < 2 - g.val.trace by omega) hd
  nlinarith

-- Adapted from Rankin.gamma1_free.
open ModularGroup Rankin in
lemma IsNeat.free (h : IsNeat H) {g : (SL(2, ℤ))} (hg : g ∈ H)
    {z : ℍ} (hz : g • z = z) : g = 1 := by
  let j := denom g z
  have ji : j.im = g 1 0 * z.im := by simp [j, denom_apply]
  have jr : j.re = g 1 0 * z.re + g 1 1 := by simp [j, denom_apply]
  have jn : Complex.normSq j = 1 := by
    have := ModularGroup.im_smul_eq_div_normSq g z
    rw [hz, eq_div_iff (Complex.normSq_pos.mpr (denom_ne_zero g z)).ne'] at this
    exact mul_left_cancel₀ z.im_ne_zero (this.trans (mul_one _).symm)
  let t := g 0 0 + g 1 1
  have hf := Rankin.sl_mul_denom g z
  rw [hz] at hf
  have ht : (t : ℝ) = 2*j.re := by
    have hi : z.re * j.im + z.im * j.re = g 0 0 * z.im := by
      simpa using congrArg Complex.im hf
    rw [ji,jr] at hi
    rw [jr, show t = g 0 0 + g 1 1 from rfl, Int.cast_add]
    apply mul_left_cancel₀ z.im_ne_zero
    linear_combination -hi
  rw [Complex.normSq_apply] at jn
  have ht2 : t = 2 := by
    have h1 : -2 ≤ t := by exact_mod_cast show (-2 : ℝ) ≤ t from by nlinarith only [jn,ht]
    have h2 : t ≤ 2 := by exact_mod_cast show (t : ℝ) ≤ 2 from by nlinarith only [jn,ht]
    simpa [Matrix.trace_fin_two] using h g hg
      (by simpa [Matrix.trace_fin_two] using h1) (by simpa [Matrix.trace_fin_two] using h2)
  rw [ht2, Int.cast_ofNat] at ht
  have hc' : j.im = 0 := by rw [show j.re = 1 by linarith] at jn; nlinarith
  have c : g 1 0 = 0 := by simpa [ji,z.im_ne_zero] using hc'
  rw [jr,c] at ht
  have d : g 1 1 = 1 := by
    exact_mod_cast show (g 1 1 : ℝ) = 1 from by push_cast at ht; linarith
  have a : g 0 0 = 1 := by unfold t at ht2; omega
  have b : g 0 1 = 0 := by simpa [denom_apply, c,d,a] using hf.symm
  ext i k
  fin_cases i <;> fin_cases k <;> assumption

def Fibers (H : Subgroup (SL(2, ℤ))) (f : ℍ → X) : Prop :=
  ∀ z w, f z = f w ↔ ∃ γ ∈ H, γ • z = w

open scoped Rankin in
lemma Fibers.chart {f : ℍ → X} (h : Fibers H f) (small : IsNeat H) (z : ℍ)
    (hf : HolAt f z) (hd : HasDim (f z) 1) : ChartAt f z := by
  obtain ⟨u, hu, free⟩ := ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self (SL(2, ℤ)) z
  have inj : InjOn f u := by
    intro x hx y hy eq
    obtain ⟨γ,hγ,e⟩ := (h x y).mp eq
    have ne : γ = 1 := small.free hγ (free γ ⟨y, ⟨x,hx,e⟩,hy⟩)
    simpa [ne] using e
  have o := chart_ofComplex z.im_pos
  have af : HolAt (f ∘ ofComplex) (z : ℂ) := regAt_upper_domain.mp hf
  obtain ⟨d,hd',ed⟩ := o
  rw [←ed] at af
  have eq : d (z : ℂ) = z := by rw [ed, ofComplex_apply]
  have u' := inter_mem (d.open_source.mem_nhds hd')
    ((d.continuousAt hd') (show u ∈ 𝓝 (d (z : ℂ)) by rwa [eq]))
  have c := chartAt_of_univalent af.continuousAt
    (af.eventually.filter_mono nhdsWithin_le_nhds) u'
    (fun _ hx _ hy e => d.injOn hx.1 hy.1 (inj hx.2 hy.2 e)) (by simpa [eq] using hd)
  rw [ed] at c
  exact (c.comp (chart_upper_coe z)).congr <| .of_forall fun w => by simp

/-! ## Cusp width and horoballs -/

open ModularGroup

def stepGroup (H : Subgroup (SL(2, ℤ))) (γ : (SL(2, ℤ))) : AddSubgroup ℤ := {
  carrier := {n | γ * T ^ n * γ⁻¹ ∈ H}
  zero_mem' := by simp only [mem_ofPred, zpow_zero, mul_one, mul_inv_cancel, Subgroup.one_mem]
  , add_mem' := by
    intro i j hi hj
    simp only [mem_ofPred] at *
    rw [zpow_add, show γ * (T ^ i * T ^ j) * γ⁻¹ =
      γ * T ^ i * γ⁻¹ * (γ * T ^ j * γ⁻¹) by group]
    exact H.mul_mem hi hj
  neg_mem' := by
    intro i hi
    simp only [mem_ofPred] at *
    rw [zpow_neg, show γ * (T ^ i)⁻¹ * γ⁻¹ = (γ * T ^ i * γ⁻¹)⁻¹ by group]
    exact H.inv_mem hi }

def width (H : Subgroup (SL(2, ℤ))) (γ : (SL(2, ℤ))) : ℕ :=
  addOrderOf ((1 : ℤ) : ℤ ⧸ stepGroup H γ)

lemma width_dvd_iff (H : Subgroup (SL(2, ℤ))) (γ : (SL(2, ℤ))) (n : ℤ) :
    (width H γ : ℤ) ∣ n ↔ γ * T ^ n * γ⁻¹ ∈ H := by
  rw [width, addOrderOf_dvd_iff_zsmul_eq_zero, ← QuotientAddGroup.mk_zsmul,
    QuotientAddGroup.eq_zero_iff, zsmul_eq_mul, mul_one, Int.cast_id]
  rfl

lemma width_one (M : ℕ) : width (Gamma1 M) 1 = 1 := by
  apply Nat.eq_one_of_dvd_one
  have : (width (Gamma1 M) 1 : ℤ) ∣ 1 := by
    rw [width_dvd_iff, zpow_one, one_mul, inv_one, mul_one]
    apply (Gamma1_mem M T).mpr
    change ((1 : ℤ) : ZMod M) = 1 ∧ ((1 : ℤ) : ZMod M) = 1 ∧ ((0 : ℤ) : ZMod M) = 0
    simp
  exact_mod_cast this

lemma width_dvd (M : ℕ) (le : Gamma M ≤ H) (γ : (SL(2, ℤ))) : width H γ ∣ M := by
  rw [← Int.natCast_dvd_natCast, width_dvd_iff]
  apply le
  exact (Gamma_normal M).conj_mem _ (by
    simpa using ModularGroup_T_pow_mem_Gamma M M dvd_rfl) γ

lemma width_mem (H : Subgroup (SL(2, ℤ))) (γ : (SL(2, ℤ))) : γ * T ^ width H γ * γ⁻¹ ∈ H := by
  rw [← zpow_natCast, ← width_dvd_iff]

lemma width_pos (H : Subgroup (SL(2, ℤ))) [H.FiniteIndex] (γ : (SL(2, ℤ))) : 0 < width H γ := by
  obtain ⟨n, hn, -, e⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.FiniteIndex.index_ne_zero (H := H)) (γ * T * γ⁻¹)
  refine Nat.pos_of_dvd_of_pos ?_ hn
  rw [← Int.natCast_dvd_natCast, width_dvd_iff, zpow_natCast]
  rwa [← conj_pow]

lemma width_Gamma (M : ℕ) (γ : (SL(2, ℤ))) : width (Gamma M) γ = M := by
  refine Nat.dvd_antisymm (width_dvd M le_rfl γ) ?_
  have h := (Gamma_normal M).conj_mem _ (width_mem (Gamma M) γ) γ⁻¹
  rw [inv_inv, mul_assoc γ, inv_mul_cancel_left, mul_assoc,
    inv_mul_cancel, mul_one, Gamma_mem, ← zpow_natCast, coe_T_zpow] at h
  rw [← ZMod.natCast_eq_zero_iff]
  simpa using h.2.1

lemma im_le_inv (z : ℍ) (g : (SL(2, ℤ))) (h : g 1 0 ≠ 0) : (g • z).im ≤ 1 / z.im := by
  rw [ModularGroup.im_smul_eq_div_normSq,
    div_le_div_iff₀ (normSq_denom_pos _ z.im_ne_zero) z.im_pos, one_mul]
  refine le_trans ?_ (c_mul_im_sq_le_normSq_denom _ _)
  have : 1 ≤ (g 1 0 : ℝ) ^ 2 := by
    exact_mod_cast Int.add_one_le_iff.mpr (sq_pos_of_ne_zero h)
  rw [mul_pow, ←pow_two]
  simpa using le_mul_of_one_le_left (sq_nonneg z.im) this

lemma im_le_max (z : ℍ) (g : (SL(2, ℤ))) : (g • z).im ≤ max z.im (1 / z.im) := by
  by_cases h : g 1 0 = 0
  · obtain ⟨n,e⟩ := exists_eq_T_zpow_of_c_eq_zero h
    rw [e, im_T_zpow_smul]
    exact le_max_left ..
  exact le_max_of_le_right (im_le_inv z g h)

lemma translate_high (small : IsNeat H) (γ g : (SL(2, ℤ)))
    (hg : γ * g * γ⁻¹ ∈ H) (z : ℍ)
    (hz : 1 < z.im) (hz' : 1 < (g • z).im) : ∃ n : ℤ, g = T ^ n := by
  have hc : g 1 0 = 0 := by
    by_contra h
    exact hz'.not_ge ((im_le_inv z g h).trans (div_le_one_of_le₀ hz.le z.im_pos.le))
  have had : g 0 0 * g 1 1 = 1 := by
    simpa only [Matrix.det_fin_two, hc, mul_zero, sub_zero] using g.property
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp had with ⟨ha,hd⟩ | ⟨ha,hd⟩
  · refine ⟨g 0 1, Subtype.ext ?_⟩
    rw [coe_T_zpow]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha,hd,hc]
  have tr (x y : (SL(2, ℤ))) : (x*y).val.trace = (y*x).val.trace := Matrix.trace_mul_comm ..
  have e : (γ*g*γ⁻¹).val.trace = g.val.trace := by rw [tr, inv_mul_cancel_left]
  rw [Matrix.trace_fin_two (A := g.val),ha,hd] at e
  have := small _ hg (by omega) (by omega)
  omega

/-! ## The punctured disk parameter -/

open Function

variable {n : ℕ} [NeZero n]

lemma param_eq {z w : ℂ} :
    Periodic.qParam n z = Periodic.qParam n w ↔ ∃ k : ℤ, z = w + k * n := by
  rw [Periodic.qParam, Periodic.qParam, Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun k => ?_
  push_cast
  have : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp

lemma q_fiber (z w : ℍ) : q n w = q n z ↔
    ∃ l : ℤ, (n : ℤ) ∣ l ∧ w = T ^ l • z := by
  rw [q,q,param_eq]
  constructor
  · rintro ⟨k,e⟩
    refine ⟨k*n,dvd_mul_left ..,?_⟩
    ext
    rw [coe_T_zpow_smul_eq, e]
    push_cast
    rfl
  · rintro ⟨_, ⟨k,rfl⟩, rfl⟩
    rw [coe_T_zpow_smul_eq]
    exact ⟨k, by push_cast; ring⟩

lemma chart_q (z : ℍ) : ChartAt (q n) z := by
  have c : ChartAt (Periodic.qParam n) (z : ℂ) := by
    refine chartAt_of_univalent_complex
      (Periodic.differentiable_qParam.analyticAt _)
      (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1/2)) ?_
    intro x hx y hy e
    obtain ⟨k,hk⟩ := param_eq.mp e
    have : dist x y < 1 := lt_of_le_of_lt (dist_triangle_right x y z)
      (by linarith [Metric.mem_ball.mp hx, Metric.mem_ball.mp hy])
    rw [dist_eq_norm, hk, add_sub_cancel_left, norm_mul, Complex.norm_intCast,
      Complex.norm_natCast] at this
    by_cases h : k = 0
    · simpa [h] using hk
    refine (this.not_ge (one_le_mul_of_one_le_of_one_le ?_ ?_)).elim
    · exact_mod_cast Int.add_one_le_iff.mpr (abs_pos.mpr h)
    · exact_mod_cast Nat.add_one_le_iff.mpr (NeZero.pos n)
  exact c.comp (chart_upper_coe z)

lemma map_q : map (q n) atImInfty = 𝓝[≠] 0 := by
  apply le_antisymm (tendsto_q n)
  intro s h
  exact transfer_disk (N := n) (f := 0) (P := fun x _ => x ∈ s) h

/-! ## Limits -/

omit [Plots X] in
lemma limit_of_finite_cluster [CompactSpace X] [T2Space X] (l : Filter X) [NeBot l]
    (h : ∀ u ∈ l, ∃ t ∈ l, IsPreconnected t ∧ t ⊆ u)
    {s : Set X} (hs : s.Finite) (hs' : ∀ x, ClusterPt x l → x ∈ s) :
    ∃ x ∈ s, l ≤ 𝓝 x := by
  obtain ⟨x,hx⟩ := exists_clusterPt_of_compactSpace l
  refine ⟨x,hs' x hx, fun u hu => ?_⟩
  have a : (s \ {x})ᶜ ∈ 𝓝 x := (hs.sdiff.isClosed.isOpen_compl).mem_nhds (by simp)
  obtain ⟨w, hw, closed, sub⟩ := exists_mem_nhds_isClosed_subset (inter_mem hu a)
  have hxw : x ∈ interior w := mem_interior_iff_mem_nhds.mpr hw
  have avoid : ∀ᶠ y in l, y ∉ w \ interior w := by
    rw [←not_frequently]
    intro freq
    obtain ⟨y,hy,cy⟩ :=
      (closed.sdiff isOpen_interior).isCompact.exists_clusterPt_of_frequently freq
    exact (sub hy.1).2 ⟨hs' y cy,fun e => hy.2 ((show y = x from e) ▸ hxw)⟩
  obtain ⟨t,ht,conn,sub'⟩ := h _ avoid
  have st : t ⊆ interior w :=
    conn.subset_of_closure_inter_subset isOpen_interior
      ((hx.frequently (isOpen_interior.eventually_mem hxw)).and_eventually
        (eventually_mem_set.mpr ht) |>.exists |>.imp (fun _ e => ⟨e.2,e.1⟩))
      (fun _ hy => by
        by_contra ne; exact sub' hy.2 ⟨closure_minimal interior_subset closed hy.1,ne⟩)
  exact mem_of_superset ht fun _ hy => (sub (interior_subset (st hy))).1

/-! ## Cusp disks -/

structure Uniform (H : Subgroup (SL(2, ℤ))) (u : ℍ → X) : Prop where
  small : IsNeat H
  dim : PureDim X 1
  chart : ∀ z, ChartAt u z
  fibers : Fibers H u
  finite : (closure (range u) \ range u).Finite

namespace Uniform
variable [CompactSpace X] [T2Space X] {u : ℍ → X} (h : Uniform H u)

include h
lemma limit (γ : (SL(2, ℤ))) :
    ∃ x ∉ range u, Tendsto (fun z => u (γ • z)) atImInfty (𝓝 x) := by
  let f := fun z => u (γ • z)
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun z =>
    ((h.chart _).comp (chart_smul_SL γ z)).continuousAt
  refine (limit_of_finite_cluster (map f atImInfty) ?_ h.finite ?_).imp (fun _ hx => ⟨hx.1.2,hx.2⟩)
  · intro s hs
    obtain ⟨a,ha⟩ := (atImInfty_mem _).mp (mem_map.mp hs)
    let t := {z : ℍ | max a 1 ≤ z.im}
    refine ⟨f '' t, image_mem_map ((atImInfty_mem _).mpr ⟨_,fun _ h => h⟩),
      IsPreconnected.image ?_ f cf.continuousOn,
      image_subset_iff.mpr fun _ hz => ha _ ((le_max_left ..).trans hz)⟩
    apply isEmbedding_coe.isInducing.isPreconnected_image.mp
    have eq : UpperHalfPlane.coe '' t = {z | max a 1 ≤ z.im} :=
      le_antisymm (image_subset_iff.mpr fun _ h => h)
        fun z hz => ⟨⟨z,(zero_lt_one.trans_le (le_max_right ..)).trans_le hz⟩,hz,rfl⟩
    exact eq.symm ▸ (convex_halfSpace_im_ge _).isPreconnected
  · intro x hx
    refine ⟨?_, ?_⟩
    · apply mem_closure_iff_nhds.mpr
      intro s hs
      obtain ⟨z,hz⟩ := (frequently_map.mp (hx.frequently (eventually_mem_set.mpr hs))).exists
      exact ⟨_,hz,_,rfl⟩
    rintro ⟨z,rfl⟩
    obtain ⟨b,hb⟩ := exists_gt (max z.im (1 / z.im))
    let t := {w : ℍ | max w.im (1 / w.im) < b}
    have ht : ∀ᶠ y in 𝓝 (u z), y ∈ u '' t := by
      rw [← (h.chart z).map_nhds]
      exact image_mem_map ((isOpen_lt (continuous_im.max
        (continuous_const.div continuous_im im_ne_zero)) continuous_const).mem_nhds hb)
    have high : ∀ᶠ w : ℍ in atImInfty, b ≤ w.im :=
      (atImInfty_mem _).mpr ⟨_, fun _ h => h⟩
    obtain ⟨w,⟨v,hv,e⟩,hw⟩ :=
      ((frequently_map.mp (hx.frequently ht)).and_eventually high).exists
    obtain ⟨g,-,eq⟩ := (h.fibers _ _).mp e
    have := im_le_max v (γ⁻¹ * g)
    rw [mul_smul, eq, inv_smul_smul] at this
    exact not_lt_of_ge (hw.trans this) hv

open Classical in
def disk (γ : (SL(2, ℤ))) (a : ℂ) : X :=
  if a = 0 then (h.limit γ).choose else
  u (γ • invFun (q (width H γ)) a)

lemma disk_zero_not (γ : (SL(2, ℤ))) : h.disk γ 0 ∉ range u := by
  rw [disk, ite_eq_left rfl]
  exact (h.limit γ).choose_spec.1

variable [H.FiniteIndex]

lemma disk_q (γ : (SL(2, ℤ))) (z : ℍ) : h.disk γ (q (width H γ) z) = u (γ • z) := by
  have : NeZero (width H γ) := ⟨(width_pos H γ).ne'⟩
  rw [disk, ite_eq_right (q_ne _ _)]
  symm
  obtain ⟨l,d,e⟩ := (q_fiber z _).mp (invFun_eq (f := q (width H γ)) ⟨z,rfl⟩)
  rw [h.fibers]
  exact ⟨_, (width_dvd_iff H γ l).mp d, by rw [e, mul_smul, inv_smul_smul, mul_smul]⟩

omit [H.FiniteIndex] in
lemma tendsto_disk_zero (γ : (SL(2, ℤ))) :
    Tendsto (fun z => u (γ • z)) atImInfty (𝓝 (h.disk γ 0)) := by
  rw [disk, ite_eq_left rfl]
  exact (h.limit γ).choose_spec.2

lemma continuousAt_disk_zero (γ : (SL(2, ℤ))) : ContinuousAt (h.disk γ) 0 := by
  have : NeZero (width H γ) := ⟨(width_pos H γ).ne'⟩
  rw [← continuousWithinAt_compl_self, ContinuousWithinAt, ← map_q (n := width H γ),
    tendsto_map'_iff, show h.disk γ ∘ q (width H γ) = _ from funext (h.disk_q γ)]
  exact h.tendsto_disk_zero γ

lemma disk_inj (γ : (SL(2, ℤ))) :
    InjOn (h.disk γ) (insert 0 (q (width H γ) '' {z | 1 < z.im})) := by
  have : NeZero (width H γ) := ⟨(width_pos H γ).ne'⟩
  rintro a (rfl|⟨z,hz,rfl⟩) b (rfl|⟨w,hw,rfl⟩) e
  · rfl
  · rw [h.disk_q] at e
    exact (h.disk_zero_not _ ⟨_,e.symm⟩).elim
  · rw [h.disk_q] at e
    exact (h.disk_zero_not _ ⟨_,e⟩).elim
  · rw [h.disk_q,h.disk_q,h.fibers] at e
    obtain ⟨g,hg,eq⟩ := e
    let g' := γ⁻¹ * g * γ
    have ge : g' • z = w := by rw [mul_smul,mul_smul,eq,inv_smul_smul]
    have gm : γ * g' * γ⁻¹ ∈ H := by
      rwa [show γ * g' * γ⁻¹ = g by dsimp only [g']; group]
    obtain ⟨l,el⟩ := translate_high h.small γ g' gm z hz (ge.symm ▸ hw)
    rw [el] at ge gm
    exact ((q_fiber z w).mpr ⟨l,(width_dvd_iff H γ l).mpr gm,ge.symm⟩).symm

lemma chart_disk (γ : (SL(2, ℤ))) : ChartAt (h.disk γ) 0 := by
  have : NeZero (width H γ) := ⟨(width_pos H γ).ne'⟩
  refine chartAt_of_univalent (h.continuousAt_disk_zero γ) ?_ ?_
    (h.disk_inj γ) (h.dim _)
  · rw [← map_q (n := width H γ), eventually_map]
    refine .of_forall fun z => (chart_q z).regAt_comp_iff.mp ?_
    rw [show h.disk γ ∘ q (width H γ) = _ from funext (h.disk_q γ)]
    exact ((h.chart _).comp (chart_smul_SL γ z)).regAt
  · rw [insert_mem_nhds_iff, ← map_q (n := width H γ)]
    exact image_mem_map ((atImInfty_mem _).mpr ⟨2,fun _ hz => lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) hz⟩)

omit [H.FiniteIndex] in
private lemma cusp_of_fd (γ : (SL(2, ℤ))) (x : X) (hx : x ∉ range u)
    (hcl : x ∈ closure ((fun z => u (γ • z)) '' fd)) :
    x = h.disk γ 0 := by
  let f := fun z => u (γ • z)
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun z =>
    ((h.chart _).comp (chart_smul_SL γ z)).continuousAt
  by_contra ne
  obtain ⟨v,vm,vc,vs⟩ := exists_mem_nhds_isClosed_subset
    ((isOpen_ne_fun continuous_id continuous_const).mem_nhds (Ne.symm ne))
  obtain ⟨a,ha⟩ := (atImInfty_mem _).mp (h.tendsto_disk_zero γ vm)
  have sub : closure (f '' fd) ⊆ v ∪ f '' truncatedFundamentalDomain a := by
    refine closure_minimal ?_
      (vc.union ((isCompact_truncatedFundamentalDomain a).image cf).isClosed)
    rintro _ ⟨z,hz,rfl⟩
    rcases le_total a z.im with high | low
    · exact Or.inl (ha _ high)
    · exact Or.inr ⟨z,⟨hz,low⟩,rfl⟩
  rcases sub hcl with xv | ⟨z,-,e⟩
  · exact vs xv rfl
  · exact hx ⟨_,e⟩

lemma cusps : closure (range u) \ range u = range (fun γ => h.disk γ 0) := by
  apply le_antisymm
  · intro x hx
    let f (r : (SL(2, ℤ)) ⧸ H) := (fun z => u (r.out⁻¹ • z)) '' fd
    have cover : range u ⊆ ⋃ r, f r := by
      rintro _ ⟨z,rfl⟩
      obtain ⟨g,hg⟩ := exists_smul_mem_fd z
      let r : (SL(2, ℤ)) ⧸ H := g
      refine mem_iUnion.mpr ⟨r,_,hg,?_⟩
      symm
      exact (h.fibers _ _).mpr
        ⟨r.out⁻¹ * g, QuotientGroup.eq.mp (Quotient.out_eq r), mul_smul ..⟩
    have cl := closure_mono cover hx.1
    rw [closure_iUnion_of_finite] at cl
    obtain ⟨r,hr⟩ := mem_iUnion.mp cl
    exact ⟨_,(h.cusp_of_fd _ x hx.2 hr).symm⟩
  · rintro _ ⟨γ,rfl⟩
    refine ⟨?_,h.disk_zero_not γ⟩
    exact isClosed_closure.mem_of_tendsto (h.tendsto_disk_zero γ)
      (.of_forall fun _ => subset_closure (mem_range_self _))

lemma cusps' (dense : DenseRange u) : (range u)ᶜ = range (fun γ => h.disk γ 0) := by
  simp [← h.cusps, dense.closure_range, Set.sdiff_eq]

/-- Continuous extension of a diamond map compatible with uniformization. -/
lemma extend (dense : DenseRange u) (g : (SL(2, ℤ))) (compat : ∀ z w, u z = u w → u (g • z) = u (g • w)) :
    ∃ a : X → X, Continuous a ∧ ∀ z, a (u z) = u (g • z) := by
  have ex (x : X) : ∃ y, (∀ z, u z = x → y = u (g • z)) ∧
      (x ∉ range u → ∃ γ, x = h.disk γ 0 ∧ y = h.disk (g * γ) 0) := by
    by_cases hx : x ∈ range u
    · obtain ⟨z,rfl⟩ := hx
      exact ⟨_, fun w hw => compat z w hw.symm, fun h => (h ⟨z,rfl⟩).elim⟩
    · obtain ⟨γ,e⟩ := show x ∈ range (fun γ => h.disk γ 0) by rwa [← h.cusps' dense]
      exact ⟨_, fun z hz => (hx ⟨z,hz⟩).elim, fun _ => ⟨γ,e.symm,rfl⟩⟩
  choose a ai ab using ex
  have au (z : ℍ) : a (u z) = u (g • z) := ai _ _ rfl
  refine ⟨a,continuous_iff_continuousAt.mpr (fun x => ?_), au⟩
  by_cases hx : x ∈ range u
  · obtain ⟨z,rfl⟩ := hx
    rw [ContinuousAt, ← (h.chart z).map_nhds, tendsto_map'_iff, au,
      show a ∘ u = _ from funext au]
    exact ((h.chart _).comp (chart_smul_SL g z)).continuousAt
  · obtain ⟨γ,rfl,e⟩ := ab x hx
    have : NeZero (width H γ) := ⟨(width_pos H γ).ne'⟩
    rw [ContinuousAt, ← (h.chart_disk γ).map_nhds, tendsto_map'_iff]
    change ContinuousAt (a ∘ h.disk γ) 0
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt,
      ← map_q (n := width H γ), tendsto_map'_iff, comp_apply, e]
    exact (h.tendsto_disk_zero (g * γ)).congr
      (fun z => by simp only [mul_smul, comp_apply, h.disk_q, au])

end Uniform

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

end
end
end
