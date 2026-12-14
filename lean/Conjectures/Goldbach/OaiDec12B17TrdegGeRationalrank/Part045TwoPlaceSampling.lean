import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Projections
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part018Plurisubharmonic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part034VolumeLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part048SumTransfer
import Mathlib.Topology.Algebra.Order.Field
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part032LaurentCost

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.ExpectedBounds
section

/-!
# Expected upper bounds

The sample space has a normalized positive expectation on
logarithmically bounded functions. On samples and phases, an additive
system of expected upper bounds extends the bounds on the sample
marginal. These bounds suffice for the later selection argument.

The construction follows the cone argument in the complex product-formula
extension.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

open OAI.NumberTheory.Transcendence.Schanuel Places Filter

/-- The marginal law on samples. -/
structure ExpectationSpace (Ω : Type*) where
  loc : Ω → Place
  mean : (Ω → ℝ) →ₗ[ℝ] ℝ
  logBounded_one : LogBoundedOn loc (fun _ => 1)
  const_mean (c : ℝ) : mean (fun _ => c) = c
  nonneg {f} : LogBoundedOn loc f → (∀ x, 0 ≤ f x) → 0 ≤ mean f

variable {Ω : Type*}

open Classical

/-- Failure indicator: 0 when the test passes, 1 when it fails. -/
def failureIndicator (P : Prop) : ℝ := if P then 0 else 1

lemma failureIndicator_nonneg (P : Prop) : 0 ≤ failureIndicator P := by unfold failureIndicator; split <;> simp

lemma failureIndicator_le (P : Prop) : failureIndicator P ≤ 1 := by unfold failureIndicator; split <;> simp

lemma failureIndicator_and (P Q : Prop) : failureIndicator (P ∧ Q) ≤ failureIndicator P + failureIndicator Q := by
  by_cases p : P <;> by_cases q : Q <;> simp [failureIndicator, *]

lemma failureIndicator_anti {P Q : Prop} (h : P → Q) : failureIndicator Q ≤ failureIndicator P := by
  by_cases p : P
  · simp [failureIndicator, p, h p]
  rw [show failureIndicator P = 1 from ite_eq_right p]
  exact failureIndicator_le _

lemma failureIndicator_not (P : Prop) : failureIndicator (¬ P) = 1 - failureIndicator P := by
  by_cases p : P <;> simp [failureIndicator, p]

lemma failureIndicator_not_mem {α : Type*} (s : Set α) (x : α) :
    failureIndicator (x ∉ s) = s.indicator (fun _ => 1) x := by
  by_cases hx : x ∈ s <;> simp [failureIndicator, hx]

namespace ExpectationSpace
variable (p : ExpectationSpace Ω)

abbrev LogBounded : (Ω → ℝ) → Prop := LogBoundedOn p.loc

lemma logBounded_const (c : ℝ) : p.LogBounded (fun _ => c) := by
  simpa only [mul_one] using p.logBounded_one.const_mul c

lemma mono {f g} (hf : p.LogBounded f) (hg : p.LogBounded g) (h : ∀ x, f x ≤ g x) :
    p.mean f ≤ p.mean g := by
  rw [← sub_nonneg, ← mean_sub]
  exact p.nonneg (hg.sub hf) (fun x => sub_nonneg.mpr (h x))

lemma logBounded_failureIndicator (R : Ω → Prop) : p.LogBounded (fun x => failureIndicator (R x)) :=
  p.logBounded_one.mono (fun _ => failureIndicator_nonneg _) (fun _ => failureIndicator_le _)

/-- Probability of failure. -/
def failureProbability (R : Ω → Prop) : ℝ := p.mean (fun x => failureIndicator (R x))

lemma failureProbability_antitone {R S : Ω → Prop} (h : ∀ x, R x → S x) : p.failureProbability S ≤ p.failureProbability R :=
  p.mono (p.logBounded_failureIndicator _) (p.logBounded_failureIndicator _) (fun x => failureIndicator_anti (h x))

lemma failureProbability_true : p.failureProbability (fun _ => True) = 0 := by simp [failureProbability, failureIndicator, p.const_mean]

lemma failureProbability_not (R : Ω → Prop) : p.failureProbability (fun x => ¬ R x) = 1 - p.failureProbability R := by
  simp only [failureProbability, failureIndicator_not, mean_sub, p.const_mean]

lemma failureProbability_and_le_add (R S : Ω → Prop) :
    p.failureProbability (fun x => R x ∧ S x) ≤ p.failureProbability R + p.failureProbability S := by
  rw [failureProbability, failureProbability, failureProbability, ← mean_add]
  exact p.mono (p.logBounded_failureIndicator _) ((p.logBounded_failureIndicator R).add (p.logBounded_failureIndicator S)) (fun _ => failureIndicator_and ..)

lemma overlap (R S : Ω → Prop) (h : p.failureProbability S < p.failureProbability (fun x => ¬ R x)) :
    ∃ x, R x ∧ S x := by
  by_contra! ne
  exact h.not_ge (p.failureProbability_antitone (fun x s r => ne x r s))

end ExpectationSpace

/-- Additive expected upper bounds extending the expectation on samples. -/
structure ExpectedBounds (p : ExpectationSpace Ω) (Z : Type*) where
  bound : (Ω → Z → ℝ) → ℝ → Prop
  add {f g c d} : bound f c → bound g d → bound (fun x z => f x z + g x z) (c+d)
  mono {f g c d} : bound f c → (∀ x z, g x z ≤ f x z) → c ≤ d → bound g d
  marginal {f} : p.LogBounded f → bound (fun x _ => f x) (p.mean f)
  sound {f c} : bound f c → (∀ x z, 0 ≤ f x z) → 0 ≤ c

namespace ExpectedBounds

variable {p : ExpectationSpace Ω} {Z : Type*} (b : ExpectedBounds p Z)
  {f : Ω → Z → ℝ} {c : ℝ}

lemma const (r : ℝ) : b.bound (fun _ _ => r) r := by
  simpa only [p.const_mean] using b.marginal (p.logBounded_const r)

lemma mul_nat (h : b.bound f c) (n : ℕ) :
    b.bound (fun x z => n * f x z) (n * c) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    exact b.const _
  | succ n ih =>
    simp only [Nat.cast_succ, add_mul, one_mul]
    exact b.add ih h

lemma lower (h : b.bound f c) {g} (hg : p.LogBounded g) (hgf : ∀ x z, g x ≤ f x z) :
    p.mean g ≤ c := by
  rw [← sub_nonneg, sub_eq_add_neg, ← mean_neg]
  exact b.sound (b.add h (b.marginal hg.neg)) (fun x z => sub_nonneg.mpr (hgf x z))

/-- The test has expected failure indicator at most `c`. -/
def HasFailureBound (R : Ω → Z → Prop) (c : ℝ) : Prop :=
  b.bound (fun x z => failureIndicator (R x z)) c

lemma hasFailureBound (R : Ω → Prop) : b.HasFailureBound (fun x _ => R x) (p.failureProbability R) :=
  b.marginal (p.logBounded_failureIndicator _)

lemma hasFailureBound_true : b.HasFailureBound (fun _ _ => True) 0 := by
  rw [← p.failureProbability_true]
  exact b.hasFailureBound _

namespace HasFailureBound

variable {b} {R S : Ω → Z → Prop} {d : ℝ}

lemma mono (h : b.HasFailureBound R c) (hle : c ≤ d) : b.HasFailureBound R d :=
  b.mono h (fun _ _ => le_rfl) hle

lemma and (h : b.HasFailureBound R c) (k : b.HasFailureBound S d) :
    b.HasFailureBound (fun x z => R x z ∧ S x z) (c+d) :=
  b.mono (b.add h k) (fun _ _ => failureIndicator_and ..) le_rfl

/-- If failure is cheap then it is rare that no phase works. -/
lemma failureProbability (h : b.HasFailureBound R c) : p.failureProbability (fun x => ∃ z, R x z) ≤ c :=
  b.lower h (p.logBounded_failureIndicator _) (fun _ z => failureIndicator_anti fun h => ⟨z, h⟩)

end HasFailureBound

/-- Take bounds that hold eventually (up to arbitrarily small slack). -/
def settle (bs : ℝ → ExpectedBounds p Z) : ExpectedBounds p Z where
  bound f c := ∀ δ : ℝ, 0 < δ → ∀ᶠ h in atTop, (bs h).bound f (c + δ)
  add hf hg δ hd := by
    filter_upwards [hf _ (half_pos hd), hg _ (half_pos hd)] with h ff gg
    exact (bs h).mono ((bs h).add ff gg) (fun _ _ => le_rfl)
      (by rw [add_add_add_comm, add_halves])
  mono hf hfg le δ hd :=
    (hf δ hd).mono (fun h hbound => (bs h).mono hbound hfg (by gcongr))
  marginal hf _ hd :=
    .of_forall fun h => (bs h).mono ((bs h).marginal hf) (fun _ _ => le_rfl)
      (le_add_of_nonneg_right hd.le)
  sound hf hn := by
    apply le_of_forall_pos_le_add
    intro δ hd
    obtain ⟨h, hbound⟩ := (hf δ hd).exists
    exact (bs h).sound hbound hn

/-- Take bounds that can be scaled up arbitrarily with bounded loss.
This trick lets us rescale nonnegative-cost tests. -/
def cone : ExpectedBounds p Z where
  bound f c := ∃ d : ℝ, ∀ r : ℝ, 0 ≤ r → b.bound (fun x z => r * f x z) (r * c + d)
  add hf hg := by
    obtain ⟨d, hd⟩ := hf
    obtain ⟨e, he⟩ := hg
    refine ⟨d+e, fun r hr => ?_⟩
    simp only [mul_add]
    rw [add_add_add_comm]
    exact b.add (hd r hr) (he r hr)
  mono hf hfg le := by
    obtain ⟨d, hd⟩ := hf
    exact ⟨d, fun r hr => b.mono (hd r hr)
      (fun x z => mul_le_mul_of_nonneg_left (hfg x z) hr)
      (add_le_add (mul_le_mul_of_nonneg_left le hr) le_rfl)⟩
  marginal hf :=
    ⟨0, fun r _ => by rw [add_zero, ← mean_const_mul]; exact b.marginal (hf.const_mul r)⟩
  sound {f c} hf hn := by
    obtain ⟨d, hd⟩ := hf
    by_contra! neg
    obtain ⟨r, hr⟩ := exists_gt (max 0 (d / -c))
    have ⟨hr0, hr1⟩ := max_lt_iff.mp hr
    have e := b.sound (hd r hr0.le) (fun x z => mul_nonneg hr0.le (hn x z))
    rw [div_lt_iff₀ (neg_pos.mpr neg)] at hr1
    linarith only [e, hr1]

lemma cone_scale (h : b.bound f c) (hn : ∀ x z, 0 ≤ f x z)
    {a : ℝ} (ha : 0 ≤ a) :
    b.cone.bound (fun x z => a * f x z) (a*c) := by
  refine ⟨c, fun r hr => ?_⟩
  simp only [← mul_assoc]
  apply b.mono (b.mul_nat h ⌈r*a⌉₊)
  · exact fun x z => mul_le_mul_of_nonneg_right (Nat.le_ceil _) (hn x z)
  · simpa only [add_mul, one_mul] using
      mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (mul_nonneg hr ha)).le (b.sound h hn)

end ExpectedBounds
end OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.BoundOptimization
section

/-!
# Optimizing expected upper bounds

Close the offered bounds under addition. To estimate a truncated
deviation, take the comparison radius to infinity while controlling the
large values by logarithmic integrability.

Adapts the truncation argument in the complex volume comparison.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

open OAI.NumberTheory.Transcendence.Schanuel Places Filter Topology

variable {Ω Z : Type*}

/-- Counterexample upper bounds consistent with the marginal expectation. -/
structure BoundOffers (p : ExpectationSpace Ω) (Z : Type*) where
  offers : (Ω → Z → ℝ) → ℝ → Prop
  add {f g c d} : offers f c → offers g d → offers (fun x z => f x z + g x z) (c+d)
  sound {f c} : offers f c → ∀ {l}, p.LogBounded l → (∀ x z, l x ≤ f x z) → p.mean l ≤ c

variable {p : ExpectationSpace Ω}

namespace BoundOffers

variable (q : BoundOffers p Z)

def OfferedOrZero (f : Ω → Z → ℝ) (c : ℝ) : Prop :=
  (f = (fun _ _ => 0) ∧ c = 0) ∨ q.offers f c

private lemma plus {f g c d} (hf : q.OfferedOrZero f c) (hg : q.OfferedOrZero g d) :
    q.OfferedOrZero (fun x z => f x z + g x z) (c+d) := by
  rcases hf with (⟨rfl, rfl⟩|hf)
  · simpa only [zero_add] using hg
  rcases hg with (⟨rfl, rfl⟩|hg)
  · exact .inr (by simpa only [add_zero] using hf)
  exact .inr (q.add hf hg)

variable [Nonempty Z]

def bounds : ExpectedBounds p Z where
  bound g d := ∃ f c, q.OfferedOrZero f c ∧
    ∃ l, p.LogBounded l ∧ (∀ x z, g x z ≤ f x z + l x) ∧ c + p.mean l ≤ d
  add ha hb := by
    obtain ⟨f, c, hf, l, hl, hle, h⟩ := ha
    obtain ⟨g, d, hg, k, hk, hle', h'⟩ := hb
    refine ⟨_, _, q.plus hf hg, _, hl.add hk, fun x z => ?_, ?_⟩
    · rw [add_add_add_comm (f x z)]
      exact add_le_add (hle x z) (hle' x z)
    rw [mean_add, add_add_add_comm]
    exact add_le_add h h'
  mono ha hg hd := by
    obtain ⟨f, c, hf, l, hl, hle, h⟩ := ha
    exact ⟨f, c, hf, l, hl, fun x z => (hg x z).trans (hle x z), h.trans hd⟩
  marginal hf :=
    ⟨_, _, .inl ⟨rfl, rfl⟩, _, hf, fun _ _ => (zero_add _).ge, (zero_add _).le⟩
  sound ha hn := by
    obtain ⟨f, c, hf, l, hl, hle, h⟩ := ha
    apply le_trans _ h
    rcases hf with (⟨rfl, rfl⟩|hf)
    · rw [zero_add]
      exact p.nonneg hl (fun x => ((hn x Classical.ofNonempty).trans (hle ..)).trans_eq
        (zero_add _))
    have := q.sound hf hl.neg fun x z => by
      linarith only [hle x z, hn x z]
    rw [mean_neg] at this
    linarith only [this]

lemma bound_of_offer {f c} (h : q.offers f c) : q.bounds.bound f c :=
  ⟨_, _, .inr h, _, .zero, fun _ _ => (add_zero _).ge, by rw [mean_zero, add_zero]⟩

end BoundOffers

namespace ExpectedBounds

variable (b : ℝ → ExpectedBounds p Z)

/--
Suppose we have cold benchmark C(h) above and tending to target z, and warm
value W (prelimit V(h)). If
* V(h) ≤ C(h) + A with A light and nonnegative,
* shortfall C(h) - V(h) costs at most D(h),
* W ≤ V(h), and, on light-tail cutoffs, V(h) ≤ W + e eventually
  where e ≥ 0,

then, for M ≥ 0, min M |W - z| costs at most lim D + 2 E A + e in the limiting bound system.

In particular we don't exchange limits and finitely additive means.
-/
lemma truncate
    (C : ℝ → ℝ) (z : ℝ) (hc : Tendsto C atTop (𝓝 z)) (hz : ∀ h, z ≤ C h)
    (V : ℝ → Ω → Z → ℝ) (W : Ω → Z → ℝ)
    (hw : ∀ h x y, W x y ≤ V h x y)
    (A B : Ω → ℝ)
    (ha : p.LogBounded A) (hb : p.LogBounded B)
    (ha0 : ∀ x, 0 ≤ A x) (hb0 : ∀ x, 0 ≤ B x)
    (hu : ∀ h x y, V h x y ≤ C h + A x)
    (D : ℝ → ℝ) (d : ℝ) (hd : Tendsto D atTop (𝓝 d))
    (hl : ∀ h, (b h).bound (fun x y => C h - V h x y) (D h))
    {e : ℝ} (herr : 0 ≤ e)
    (he : ∀ K, 0 < K → ∀ᶠ h in atTop, ∀ x y, B x ≤ K → V h x y ≤ W x y + e)
    {M : ℝ} (hm : 0 ≤ M) :
    (settle b).bound (fun x y => min M |W x y - z|) (d + 2 * p.mean A + e) := by
  have hz' (x y) : W x y ≤ z + A x :=
    ge_of_tendsto' (hc.add_const _) (fun h => (hw h x y).trans (hu h x y))
  intro δ hδ
  obtain ⟨K, hK⟩ := exists_gt (max 0 (M * p.mean B / (δ/2)))
  obtain ⟨kp, kt⟩ := max_lt_iff.mp hK
  rw [div_lt_iff₀' (half_pos hδ), ← div_lt_iff₀ kp] at kt
  filter_upwards [hd.eventually (ge_mem_nhds (lt_add_of_pos_right d (half_pos hδ))), he K kp]
    with h hD he'
  have hD : D h ≤ d + δ/2 := hD
  apply (b h).mono ((b h).add (hl h) ((b h).marginal
    (((ha.const_mul 2).add (p.logBounded_const e)).add ((hb.const_mul M).div_const K))))
  · intro x y
    rcases le_total (B x) K with hg|ht
    · have hw' : |W x y - z| ≤ z - W x y + 2 * A x := by
        rw [abs_le]
        constructor
        · linear_combination 2 * ha0 x
        · linear_combination 2 * hz' x y
      apply (min_le_right ..).trans
      have ht := div_nonneg (mul_nonneg hm (hb0 x)) kp.le
      linear_combination hw' + hz h + he' x y hg + ht
    · have hg := (le_div_iff₀ kp).mpr (mul_le_mul_of_nonneg_left ht hm)
      apply (min_le_left ..).trans
      linear_combination hu h x y + ha0 x + herr + hg
  rw [mean_add, mean_add, mean_const_mul, p.const_mean, mean_div_const, mean_const_mul]
  linarith only [hD, kt]

/-- A truncated absolute deviation bound controls the failure probability. -/
lemma hasFailureBound_abs_sub_le (b₀ : ExpectedBounds p Z) (F : Ω → Z → ℝ) {M d : ℝ} (hm : 0 < M)
    (h : b₀.bound (fun x y => min M |F x y|) d) :
    b₀.cone.HasFailureBound (fun x y => |F x y| ≤ M) (d/M) := by
  rw [div_eq_inv_mul]
  refine b₀.cone.mono (b₀.cone_scale h (fun _ _ => le_min hm.le (abs_nonneg _))
    (inv_pos.mpr hm).le) (fun x y => ?_) le_rfl
  rw [failureIndicator]
  split
  · exact mul_nonneg (inv_pos.mpr hm).le (le_min hm.le (abs_nonneg _))
  · rename_i hn
    rw [min_eq_left (le_of_not_ge hn), inv_mul_cancel₀ hm.ne']

end ExpectedBounds
end OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.SampleSelection
section

/-!
# Choosing samples and phases

Each request has a phase space and a system of expected upper bounds.
An ultrafilter refinement gives a sample and phases satisfying each fixed
test whose failure bound is negligible compared with the packet mass.
A mandatory condition on samples can be imposed under the same bound.

Adapts the archimedean calibration selection argument.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

open OAI.NumberTheory.Transcendence.Schanuel.Calibration Filter Classical

variable {A : Type}

structure SelectionProblem (U : Ultrafilter A) (S Q : Type) where
  m : A → ℝ
  pos (a) : 0 < m a
  Ω : A → ℕ → Type 1
  Z : Q → A → ℕ → Type
  [phase (q a b) : Nonempty (Z q a b)]
  expectationSpace (a b) : ExpectationSpace (Ω a b)
  bounds (q a b) : ExpectedBounds (expectationSpace a b) (Z q a b)
  packet (a b) : S → Ω a b → Prop
  must (a b) : Ω a b → Prop
  mass : ∀ᶠ a in U, ∀ b s, m a ≤ (expectationSpace a b).failureProbability (fun x => ¬ packet a b s x)
  low : ∀ᶠ a in U, ∀ᶠ b in cloud, (expectationSpace a b).failureProbability (must a b) ≤ (1/4) * m a

instance fieldbpd82p0 : OAI.projectionType (@SelectionProblem.phase) := @SelectionProblem.phase

namespace SelectionProblem

variable {U : Ultrafilter A} {S Q : Type} (d : SelectionProblem U S Q)

abbrev Request (q : Q) := ∀ a b, d.Ω a b → d.Z q a b → Prop

def HasSmallFailure (q : Q) (R : d.Request q) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ a in U, ∀ᶠ b in cloud,
    (d.bounds q a b).HasFailureBound (R a b) (ε * d.m a)

structure Selection where
  I : Type
  V : Ultrafilter I
  a : I → A
  tends : Tendsto a V U
  x (i : I) (b : ℕ) (s : S) : d.Ω (a i) b
  z (q : Q) (i : I) (b : ℕ) (s : S) : d.Z q (a i) b
  mem (i b s) : d.packet (a i) b s (x i b s)
  required (i s) : ∀ᶠ b in cloud, d.must (a i) b (x i b s)
  pass (q : Q) (R : d.Request q) : d.HasSmallFailure q R →
    ∀ᶠ i in V, ∀ s, ∀ᶠ b in cloud, R (a i) b (x i b s) (z q i b s)

namespace HasSmallFailure
variable {q : Q}

lemma trivial : d.HasSmallFailure q (fun _ _ _ _ => True) :=
  fun _ h => .of_forall fun a => .of_forall fun b =>
    (d.bounds q a b).hasFailureBound_true.mono (mul_nonneg h.le (d.pos _).le)

variable {d}

lemma and {R R' : d.Request q} (h : d.HasSmallFailure q R) (k : d.HasSmallFailure q R') :
    d.HasSmallFailure q (fun a b x z => R a b x z ∧ R' a b x z) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with a h₁ h₂
  filter_upwards [h₁, h₂] with b ha hb
  exact (ha.and hb).mono (by rw [← add_mul, add_halves])

end HasSmallFailure

private abbrev ScaledFamily := ∀ q, {R : d.Request q // d.HasSmallFailure q R}

private abbrev Choice (a : A) (b : ℕ) (s : S) :=
  {x : d.Ω a b // d.packet a b s x} × (∀ q, d.Z q a b)

private abbrev Picks (a : A) :=
  {v : ∀ s b, d.Choice a b s //
    ∀ s, ∀ᶠ b in cloud, d.must a b (v s b).1}

private def passes (w : Finset Q) (r : d.ScaledFamily) {a : A} (v : d.Picks a) : Prop :=
  ∀ s, ∀ᶠ b in cloud, ∀ q ∈ w, (r q).val a b (v.1 s b).1 ((v.1 s b).2 q)

private lemma risk_batch (r : d.ScaledFamily) (w : Finset Q) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ a in U, ∀ᶠ b in cloud,
      (d.expectationSpace a b).failureProbability (fun x => ∀ q ∈ w, ∃ z, (r q).val a b x z) ≤ ε * d.m a := by
  induction w using Finset.induction_on generalizing ε with
  | empty =>
    refine .of_forall fun a => .of_forall fun b => ?_
    simpa [ExpectationSpace.failureProbability_true] using mul_nonneg hε.le (d.pos a).le
  | @insert q w _ ih =>
    filter_upwards [(r q).property _ (half_pos hε), ih _ (half_pos hε)] with a h k
    filter_upwards [h, k] with b hrequest kk
    simp only [Finset.forall_mem_insert]
    exact ((d.expectationSpace a b).failureProbability_and_le_add _ _).trans
      ((add_le_add hrequest.failureProbability kk).trans (by rw [← add_mul, add_halves]))

private lemma feasible (w : Finset Q) (r : d.ScaledFamily) :
    ∀ᶠ a in U, ∃ v : d.Picks a, d.passes w r v := by
  filter_upwards [d.mass, d.low, risk_batch d r w (1/4) (by norm_num)]
    with a mass lo risk
  have : ∀ b s, Nonempty (d.Choice a b s) := by
    intro b s
    obtain ⟨x, hx, _⟩ := (d.expectationSpace a b).overlap (d.packet a b s) (fun _ => True)
      (by rw [ExpectationSpace.failureProbability_true]; exact (d.pos a).trans_le (mass b s))
    exact ⟨⟨x, hx⟩, fun q => Classical.ofNonempty⟩
  have per (s) : ∃ v : ∀ b, d.Choice a b s,
      ∀ᶠ b in cloud,
        d.must a b (v b).1 ∧ ∀ q ∈ w, (r q).val a b (v b).1 ((v b).2 q) := by
    let R := fun b (c : d.Choice a b s) =>
      d.must a b c.1 ∧ ∀ q ∈ w, (r q).val a b c.1 (c.2 q)
    refine ⟨fun b => Classical.epsilon (R b), ?_⟩
    filter_upwards [lo, risk] with b hlo hr
    obtain ⟨x, hx, hm, he⟩ := (d.expectationSpace a b).overlap (d.packet a b s)
      (fun x => d.must a b x ∧ ∀ q ∈ w, ∃ z, (r q).val a b x z)
      ((((d.expectationSpace a b).failureProbability_and_le_add _ _).trans (add_le_add hlo hr)).trans_lt
        (by linarith only [mass b s, d.pos a]))
    exact Classical.epsilon_spec (p := R b) ⟨⟨⟨x, hx⟩, fun q => Classical.epsilon ((r q).val a b x)⟩, hm,
      fun q hq => Classical.epsilon_spec (he q hq)⟩
  choose v hv using per
  exact ⟨⟨v, fun s => (hv s).mono fun _ h => h.1⟩, fun s => (hv s).mono fun _ h => h.2⟩

theorem nonempty_selection [∀ a b, Small.{0} (d.Ω a b)] : Nonempty d.Selection := by
  let T := (a : A) × d.Picks a
  let I := Shrink.{0} T
  let e : I ≃ T := (equivShrink _).symm
  let a (i : I) := (e i).1
  let v (i : I) : d.Picks (a i) := (e i).2
  let empty : d.ScaledFamily := fun _ => ⟨_, HasSmallFailure.trivial d⟩
  have basis : IsBasis (fun req : Set A × Finset Q × d.ScaledFamily => req.1 ∈ U)
      (fun req => {i | a i ∈ req.1 ∧ d.passes req.2.1 req.2.2 (v i)}) := by
    refine ⟨⟨(_, ∅, empty), univ_mem⟩, ?_⟩
    rintro ⟨s, w, r⟩ ⟨t, w', r'⟩ hs ht
    refine ⟨(s ∩ t, w ∪ w', fun q => ⟨_, (r q).property.and (r' q).property⟩),
      inter_mem hs ht, ?_⟩
    rintro i ⟨⟨hi, hi'⟩, h⟩
    exact ⟨⟨hi, fun l => (h l).mono fun _ hb q hq =>
      (hb q (Finset.mem_union.mpr (.inl hq))).1⟩,
      hi', fun l => (h l).mono fun _ hb q hq =>
      (hb q (Finset.mem_union.mpr (.inr hq))).2⟩
  have : basis.filter.NeBot := by
    rw [basis.hasBasis.neBot_iff]
    rintro ⟨s, w, r⟩ hs
    have h : ∀ᶠ a in U, a ∈ s := hs
    obtain ⟨c, hc, p, hp⟩ := (h.and (feasible d w r)).exists
    obtain ⟨i, hi⟩ := e.surjective ⟨c, p⟩
    refine ⟨i, ?_⟩
    change (e i).1 ∈ s ∧ d.passes w r (e i).2
    rw [hi]
    exact ⟨hc, hp⟩
  let V := Ultrafilter.of basis.filter
  have event (s : Set A) (hs : s ∈ U) (w : Finset Q) (r : d.ScaledFamily) :
      ∀ᶠ i in V, a i ∈ s ∧ d.passes w r (v i) :=
    Ultrafilter.of_le _ (basis.hasBasis.mem_of_mem (i := (s,w,r)) hs)
  refine ⟨{
    I, V, a
    tends := fun s hs => (event s hs ∅ empty).mono fun _ h => h.1
    x i b s := ((v i).1 s b).1
    z q i b s := ((v i).1 s b).2 q
    mem i b s := ((v i).1 s b).1.2
    required i := (v i).2
    pass := ?_ }⟩
  intro q R h
  filter_upwards [event _ univ_mem {q} (Function.update empty q ⟨R, h⟩)] with i hi s
  filter_upwards [hi.2 s] with b hb
  have ok := hb q (Finset.mem_singleton_self q)
  rw [Function.update_self] at ok
  exact ok

namespace Selection

variable {d}

lemma reliable (w : d.Selection) (q : Q)
    (r : ∀ a b, d.Ω a b → Prop)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ a in U, ∀ᶠ b in cloud,
      (d.expectationSpace a b).failureProbability (r a b) ≤ ε * d.m a) :
    ∀ᶠ i in w.V, ∀ s, ∀ᶠ b in cloud, r (w.a i) b (w.x i b s) :=
  w.pass q (fun a b x _ => r a b x) fun ε hε =>
    (h ε hε).mono fun a ha => ha.mono fun b hb =>
      ((d.bounds q a b).hasFailureBound _).mono hb

lemma reflect (w : d.Selection) (P : A → Prop)
    (h : ∀ᶠ i in w.V, P (w.a i)) : ∀ᶠ a in U, P a := by
  by_contra g
  have e : ∀ᶠ a in U, ¬ P a := Ultrafilter.eventually_not.mpr g
  obtain ⟨_, hp, hn⟩ := (h.and (w.tends.eventually e)).exists
  exact hn hp

end Selection
end SelectionProblem
end OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.RowOperations
section

/-!
# Height and dimension bounds for row operations

The height bounds treat global product-formula costs and costs at a
single place. The validity estimates track these costs together with
dimension and error under row, column and block operations.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

open OAI.NumberTheory.Transcendence.Schanuel
open Presentation Places Matrix Classical Function
open scoped Kronecker

/-- Evaluate a height bound globally or at one place. -/
inductive HeightScope
  | all (μ : Law)
  | here (v : Place)

local instance (priority := 2000) (m : Bool → PortLayout) :
    Fintype (PortLayout.sigma m).port := (PortLayout.sigma m).fintype

variable {J X Y Z Q : Type} [Fintype J] [Fintype X] [Fintype Y] [Fintype Z] [Fintype Q]
  {μ : Law} {v : Place} {d e c : ℝ}

/-- A Laurent matrix satisfies the height bound for the chosen scope. -/
def HasHeightBound (u : HeightScope) (c : ℝ) (A : Matrix X Y (Laurent J)) : Prop :=
  match u with
  | .all μ => Laurent.Paid μ c A
  | .here v => 0 ≤ c ∧ Laurent.Pays v c A

namespace HasHeightBound

variable {u : HeightScope} {A : Matrix X Y (Laurent J)} {b : ℝ}

lemma all [DecidableEq Y] : HasHeightBound (.all μ) c A ↔ Laurent.Paid μ c A := by
  unfold HasHeightBound
  dsimp only
  apply Iff.of_eq
  congr!

lemma here [DecidableEq Y] : HasHeightBound (.here v) c A ↔ 0 ≤ c ∧ Laurent.Pays v c A := by
  unfold HasHeightBound
  dsimp only
  apply Iff.of_eq
  congr!

lemma nonneg (h : HasHeightBound u c A) : 0 ≤ c := by
  cases u
  · exact Laurent.Paid.nonneg h
  · exact h.1

lemma mono (h : HasHeightBound u c A) (hle : c ≤ b) : HasHeightBound u b A := by
  cases u
  · exact Laurent.Paid.mono h hle
  · exact ⟨h.1.trans hle, h.2.mono hle⟩

lemma neg (h : HasHeightBound u c A) : HasHeightBound u c (-A) := by
  cases u
  · exact Laurent.Paid.neg h
  · exact ⟨h.1, h.2.neg⟩

lemma add {B : Matrix X Y (Laurent J)} (h : HasHeightBound u c A) (k : HasHeightBound u b B) :
    HasHeightBound u (1+(c+b)) (A+B) := by
  cases u
  · exact Laurent.Paid.add h k
  · rename_i v
    have ha : v.a ≤ 1 := by cases v <;> simp
    exact ⟨add_nonneg zero_le_one (add_nonneg h.1 k.1),
      ((h.2.mono (le_add_of_nonneg_right k.1)).add
        (k.2.mono (le_add_of_nonneg_left h.1))).mono (add_le_add_left ha _)⟩

lemma sub {B : Matrix X Y (Laurent J)} (h : HasHeightBound u c A) (k : HasHeightBound u b B) :
    HasHeightBound u (1+(c+b)) (A-B) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

lemma mul {B : Matrix Y Z (Laurent J)} (h : HasHeightBound u c A) (k : HasHeightBound u b B) :
    HasHeightBound u (c+b) (A*B) := by
  cases u
  · exact Laurent.Paid.mul h k
  · exact ⟨add_nonneg h.1 k.1, h.2.mul k.2⟩

lemma kronecker {B : Matrix Z Q (Laurent J)} (h : HasHeightBound u c A) (k : HasHeightBound u b B) :
    HasHeightBound u (c+b) (A ⊗ₖ B) := by
  cases u
  · rw [all]
    exact Laurent.Paid.kronecker h k
  · rw [here]
    exact ⟨add_nonneg h.1 k.1, h.2.kronecker k.2⟩

lemma submatrix (h : HasHeightBound u c A) {f : Z → X} {g : Q → Y}
    (hf : Injective f) (hg : Injective g) :
    HasHeightBound u c (A.submatrix f g) := by
  cases u
  · exact Laurent.Paid.submatrix h hf hg
  · exact ⟨h.1, h.2.submatrix hf hg⟩

lemma one [DecidableEq Y] : HasHeightBound u 0 (1 : Matrix Y Y (Laurent J)) := by
  cases u
  · exact all.mpr Laurent.Paid.one
  · exact here.mpr ⟨le_rfl, Laurent.Pays.one⟩

lemma zero : HasHeightBound u 0 (0 : Matrix X Y (Laurent J)) := by
  cases u
  · exact Laurent.Paid.zero
  · exact ⟨le_rfl, Laurent.Pays.zero⟩

lemma shift (h : HasHeightBound u c A) (a : J → ℤ) :
    HasHeightBound u c ((AddMonoidAlgebra.single a 1 : Laurent J) • A) := by
  cases u
  · exact Laurent.Paid.shift h a
  · exact ⟨h.1, h.2.shift a⟩

lemma pad {B : Matrix X Q (Laurent J)} {f : Y → Q} (h : HasHeightBound u c A)
    (hf : Injective f) (hy : ∀ x y, B x (f y) = A x y)
    (hz : ∀ x z, z ∉ Set.range f → B x z = 0) : HasHeightBound u c B := by
  have e : A * (1 : Matrix Q Q (Laurent J)).submatrix f id = B := by
    apply Matrix.ext; intro x z
    rw [Matrix.mul_apply]
    simp only [Matrix.submatrix_apply, Matrix.one_apply, id]
    by_cases hr : z ∈ Set.range f
    · obtain ⟨y,rfl⟩ := hr
      simp [hf.eq_iff, hy]
    · simp [show ∀ y, f y ≠ z from fun y h => hr ⟨y,h⟩, hz x z hr]
  simpa only [add_zero, e] using h.mul (one.submatrix hf injective_id)

lemma rows {B : Matrix Z Y (Laurent J)} (h : HasHeightBound u c A) (k : HasHeightBound u b B) :
    HasHeightBound u (1+(c+b)) (fromRows A B) := by
  let I := (1 : Matrix (X ⊕ Z) (X ⊕ Z) (Laurent J))
  rw [show fromRows A B =
      I.submatrix id Sum.inl * A + I.submatrix id Sum.inr * B from by
    apply Matrix.ext; intro i j; cases i <;> simp [I,Matrix.mul_apply,Matrix.one_apply]]
  simpa only [zero_add] using
    ((one.submatrix injective_id Sum.inl_injective).mul h).add
      ((one.submatrix injective_id Sum.inr_injective).mul k)

lemma cols {B : Matrix X Z (Laurent J)} (h : HasHeightBound u c A) (k : HasHeightBound u b B) :
    HasHeightBound u (1+(c+b)) (fromCols A B) := by
  let I := (1 : Matrix (Y ⊕ Z) (Y ⊕ Z) (Laurent J))
  rw [show fromCols A B =
      A * I.submatrix Sum.inl id + B * I.submatrix Sum.inr id from by
    apply Matrix.ext; intro i j; cases j <;> simp [I,Matrix.mul_apply,Matrix.one_apply]]
  simpa only [add_zero] using
    (h.mul (one.submatrix Sum.inl_injective injective_id)).add
      (k.mul (one.submatrix Sum.inr_injective injective_id))

lemma blocks {B : Matrix Z Q (Laurent J)} (h : HasHeightBound u c A) (k : HasHeightBound u b B) :
    HasHeightBound u (1+(c+b)) (fromBlocks A 0 0 B) := by
  rw [show fromBlocks A 0 0 B = fromRows (fromCols A 0) (fromCols 0 B) by
    ext (i|i) (j|j) <;> rfl]
  apply rows
  · exact h.pad Sum.inl_injective (fun _ _ => rfl) (by rintro _ (j|j) hj; exact (hj ⟨_,rfl⟩).elim; rfl)
  · exact k.pad Sum.inr_injective (fun _ _ => rfl) (by rintro _ (j|j) hj; rfl; exact (hj ⟨_,rfl⟩).elim)

lemma split {R : Bool → Type} [∀ i, Fintype (R i)]
    (M : Matrix (Sigma R) Y (Laurent J)) (h : ∀ i, HasHeightBound u c (M.submatrix (Sigma.mk i) id)) :
    HasHeightBound u (1+(c+c)) M := by
  let f : Sigma R → R false ⊕ R true
    | ⟨false,x⟩ => .inl x
    | ⟨true,x⟩ => .inr x
  have hf : Injective f := by
    rintro ⟨_|_,x⟩ ⟨_|_,y⟩ <;> simp [f]
  have k := ((h false).rows (h true)).submatrix hf injective_id
  convert k using 1
  ext ⟨_|_,_⟩ _ <;> rfl

lemma sigma {R : Bool → Type} [∀ i, Fintype (R i)]
    (g : ∀ i, Row J (R i)) (h : ∀ i, HasHeightBound u c (g i).mat) :
    HasHeightBound u (1+(c+c)) (Row.sigma g).mat :=
  split _ fun i =>
    (h i).pad (PortLayout.tag_injective (fun i => (g i).portLayout) i)
      (Row.sigma_mat_tag g i)
      (Row.sigma_mat_eq_zero g i)

end HasHeightBound

/-! ## Validity -/

namespace Row

lemma Valid.mono {r : Row J X} (h : r.Valid μ d e c)
    {d' e' c'} (hd : d ≤ d') (he : e ≤ e') (hc : c ≤ c') : r.Valid μ d' e' c' :=
  ⟨h.one.trans hd, h.rad.trans he, r.hasRoom_mono h.room hd, h.paid.mono hc,
    fun σ z => (h.small σ z).mono he hd⟩

lemma Valid.e0 {r : Row J X} (h : r.Valid μ d e c) : 0 ≤ e :=
  r.portLayout.rad_nonneg.trans h.rad

lemma Valid.c0 {r : Row J X} (h : r.Valid μ d e c) : 0 ≤ c := h.paid.nonneg

lemma Valid.rows {r : Row J X} (h : r.Valid μ d e c) (f : Y → X) (hf : Injective f) :
    (r.rows f hf).Valid μ d e c :=
  ⟨h.one, h.rad, r.hasRoom_rows f hf h.room, h.paid.submatrix hf injective_id,
    fun σ z => (h.small σ z).rows f hf⟩

lemma Valid.push {r : Row J X} (h : r.Valid μ d e c)
    (M : Matrix Y X (Laurent J)) (hM : Onto M)
    {b} (hm : HasHeightBound (.all μ) b M) :
    (r.push M hM).Valid μ d e (b+c) :=
  ⟨h.one, h.rad, r.hasRoom_push M hM h.room, hm.mul h.paid,
   fun σ z => by rw [r.eval_push _ _ σ z]; exact (h.small σ z).push _ _⟩

lemma valid_port (r : Row J X)
    (hp : HasHeightBound (.all μ) c r.mat) :
    r.Valid μ (Fintype.card r.portLayout.port) r.portLayout.rad c :=
  ⟨by exact_mod_cast Fintype.card_pos, le_rfl, r.hasRoom_port, hp,
    fun _ _ => (ModeTests.RowTest.ofPort (r.eval _ _)).mono r.portLayout.rad_nonneg le_rfl⟩

/-- Overhead factor on d for binary combination when at most n sites. -/
def overhead (n : ℕ) : ℝ := 2 + 2^(2*n)

lemma overhead_two (n : ℕ) : 2 ≤ overhead n :=
  ModeTests.RowTest.overhead_two n

omit [Fintype J] in
lemma sites_sigma {R : Bool → Type} (rs : ∀ i, Row J (R i))
    {n : ℕ} (hn : ∀ i, (rs i).portLayout.sites.card ≤ n) :
    (sigma rs).portLayout.sites.card ≤ 2*n := by
  apply (Finset.card_le_card (PortLayout.sites_sigma_subset (fun i => (rs i).portLayout))).trans
  apply Finset.card_biUnion_le.trans
  apply (Finset.sum_le_sum (fun i _ => hn i)).trans
  simp [two_mul]

lemma valid_sigma {R : Bool → Type} [∀ i, Fintype (R i)] (rs : ∀ i, Row J (R i))
    (h : ∀ i, (rs i).Valid μ d e c)
    {n : ℕ} (hn : ∀ i, (rs i).portLayout.sites.card ≤ n) :
    (sigma rs).Valid μ (overhead n * d) (5*e) (1+(c+c)) := by
  have d0 := zero_le_one.trans (h true).one
  have e0 := (h true).e0
  refine ⟨one_le_mul_of_one_le_of_one_le (one_le_two.trans (overhead_two n)) (h true).one,
    ?_, ?_, HasHeightBound.sigma (u := .all μ) rs (fun i => (h i).paid), ?_⟩
  · exact (PortLayout.rad_sigma_le _ (fun i => (h i).rad)).trans (by linarith)
  · apply (sigma rs).hasRoom_mono (hasRoom_sigma_bool rs d0 (fun i => (h i).room))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ one_le_two (sites_sigma rs hn)).trans
      (le_add_of_nonneg_left zero_le_two)) d0
  · intro σ z
    rw [eval_sigma]
    apply (Gen.Small.sigma (fun i => (h i).small σ z) e (fun i => (h i).rad)).mono
    · have l := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
      simp only [Fintype.card_bool, Nat.cast_ofNat]
      nlinarith
    · simpa [two_mul] using mul_le_mul_of_nonneg_right (overhead_two n) d0

lemma Valid.cash {r : Row J X} (h : r.Valid μ d e c) : HasHeightBound (.all μ) c r.mat :=
  h.paid

lemma Valid.card {r : Row J X} (h : r.Valid μ d e c) :
    (Fintype.card X : ℝ) ≤ d :=
  (h.small (.id ℂ) 1).card

lemma Valid.prod {r : Row J X} {s : Row J Y} {d' e' c'}
    (h : r.Valid μ d e c) (k : s.Valid μ d' e' c') :
    (r.prod s).Valid μ (d*d') (e+e') (c+c') :=
  ⟨one_le_mul_of_one_le_of_one_le h.one k.one,
    (PortLayout.rad_prod_le ..).trans (max_le (h.rad.trans (le_add_of_nonneg_right k.e0))
      (k.rad.trans (le_add_of_nonneg_left h.e0))),
    r.hasRoom_prod _ h.room k.room, h.cash.kronecker k.cash,
    fun σ z => by rw [eval_prod]; exact (h.small σ z).prod (k.small σ z)⟩

end Row
end OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.FiniteRowEstimates
section

/-!
# Finite row-test estimates

For fixed radii and a fixed step size, derive expected shortfall bounds
for Laurent rows from tensor-product additivity and bounds for single
rows. The comparison applies separately at the archimedean and p-adic
places with the same target volume. Rescaling by the dimension budget
absorbs the logarithmic step-size loss.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

open OAI.NumberTheory.Transcendence.Schanuel Places Filter Topology Real Classical

variable {Ω Z : Type*} {p : ExpectationSpace Ω}

def loss (t g d e c : ℝ) : ℝ :=
  3 * (t*c) + 4*g + t^2/g * log d + 100 * (2*e + t)

def gapCost (t g N d c : ℝ) : ℝ :=
  t*c + 4*g*(log d - log N) + t^2/g*log d

/-- Side-neutral data for the finite estimate.
`fee` is the reference (cold) per-dimension fee; `warm` the thermal
per-dimension fee; `total` the thermal **total** volume. -/
structure RowCostModel (J : Type) [Fintype J] (μ : Law) (t : ℝ) (p : ExpectationSpace Ω) (Z : Type*) where
  fee {X : Type} [Fintype X] (r : Row J X) (h : ℝ) : ℝ
  warm {X : Type} [Fintype X] (r : Row J X) (h : ℝ) (x : Ω) (y : Z) : ℝ
  total {X : Type} [Fintype X] (r : Row J X) (x : Ω) (y : Z) : ℝ
  empty {X : Type} [Fintype X] [IsEmpty X] (r : Row J X) (x y) : total r x y = 0
  tpos : 0 < t
  anti {X : Type} [Fintype X] [Nonempty X] (r : Row J X) : Antitone (fee r)
  bdd {X : Type} [Fintype X] [Nonempty X] (r : Row J X) : BddBelow (Set.range (fee r))
  fee_prod {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (r : Row J X) (s : Row J Y) (h) :
    fee (r.prod s) h = fee r h + fee s h
  warm_prod {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (r : Row J X) (s : Row J Y) (h x y) :
    warm (r.prod s) h x y = warm r h x y + warm s h x y
  marginal {B : Place → ℝ} :
    Light B → (∀ v, 0 ≤ B v) → p.mean (fun x => B (p.loc x)) ≤ μ.mean B
  upper {X : Type} [Fintype X] [Nonempty X] (r : Row J X) (h x y)
    {a : ℝ} (ha : 0 ≤ a) (hpay : Laurent.Pays (p.loc x) a r.mat) :
    warm r h x y ≤ fee r h + t*a
  lower {X : Type} [Fintype X] [Nonempty X] {r : Row J X} {d e c g}
    (hr : r.Valid μ d e c) (hg : 0 < g) (h : ℝ)
    {f : Ω → ℝ} (hf : p.LogBounded f) (hw : ∀ x y, warm r h x y ≤ f x) :
    2 * fee r (h+2*g) - fee r h - gapCost t g (Fintype.card X) d c ≤ p.mean f
  total_le {X : Type} [Fintype X] [Nonempty X] (r : Row J X) (h x y) :
    total r x y ≤ Fintype.card X * warm r h x y
  uniform {X : Type} [Fintype X] [Nonempty X] {r : Row J X} {d e c}
    (hr : r.Valid μ d e c) :
    ∃ B : Ω → ℝ, p.LogBounded B ∧ (∀ x, 0 ≤ B x) ∧ ∀ K, 0 < K →
      ∀ᶠ h in atTop, ∀ x y, B x ≤ K →
        Fintype.card X * warm r h x y ≤ total r x y + 100*d*(e+r.portLayout.rad+t)

namespace RowCostModel
variable {J : Type} [Fintype J] {μ : Law} {t : ℝ} (m : RowCostModel J μ t p Z)
  {X : Type} [Fintype X] {d e c g : ℝ}

/-- Cold volume, total. -/
def target (r : Row J X) : ℝ :=
  Fintype.card X * ⨅ h, m.fee r h

lemma target_le [Nonempty X] (r : Row J X) (h : ℝ) :
    m.target r ≤ Fintype.card X * m.fee r h :=
  mul_le_mul_of_nonneg_left (ciInf_le (m.bdd r) h) (Nat.cast_nonneg _)

lemma tendsto_fee [Nonempty X] (r : Row J X) :
    Tendsto (m.fee r) atTop (𝓝 (⨅ h, m.fee r h)) :=
  tendsto_atTop_ciInf (m.anti r) (m.bdd r)

lemma tendsto_target [Nonempty X] (r : Row J X) :
    Tendsto (fun h => Fintype.card X * m.fee r h) atTop (𝓝 (m.target r)) :=
  (m.tendsto_fee r).const_mul _

def gap (r : Row J X) (g d c h : ℝ) : ℝ :=
  2 * (m.fee r h - m.fee r (h+2*g)) + gapCost t g (Fintype.card X) d c

/-- Expected shortfall per dimension for a single row. -/
def offers (hg : 0 < g) (h : ℝ) : BoundOffers p Z where
  offers f a :=
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (r : Row J X) (d e c : ℝ),
      r.Valid μ d e c ∧
      f = (fun x y => m.fee r h - m.warm r h x y) ∧ a = m.gap r g d c h
  add hf hf' := by
    obtain ⟨X, _, _, r, d, e, c, hr, rfl, rfl⟩ := hf
    obtain ⟨Y, _, _, s, d', e', c', hs, rfl, rfl⟩ := hf'
    refine ⟨_, _, inferInstance, _, _, _, _, hr.prod hs, ?_, ?_⟩
    · funext x y
      rw [m.fee_prod, m.warm_prod]
      ring
    · have hX : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      have hY : 0 < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      unfold gap gapCost
      rw [m.fee_prod, m.fee_prod, Fintype.card_prod, Nat.cast_mul,
        Real.log_mul (hX.trans_le hr.card).ne' (hY.trans_le hs.card).ne',
        Real.log_mul hX.ne' hY.ne']
      ring
  sound hf := by
    obtain ⟨X, _, _, r, d, e, c, hr, rfl, rfl⟩ := hf
    intro l hl hle
    have low := m.lower hr hg h ((p.logBounded_const (m.fee r h)).sub hl)
      (fun x y => by linarith only [hle x y])
    rw [mean_sub, p.const_mean] at low
    unfold gap
    linarith only [low]

variable [Nonempty Z]

/-- Expected bounds for joint row tests. -/
def bounds (hg : 0 < g) : ExpectedBounds p Z :=
  (ExpectedBounds.settle (fun h => (m.offers hg h).bounds)).cone

/-- Cost of total shortfall, using that dimension is a natural number. -/
lemma bound_of_offer [Nonempty X] {r : Row J X} (hr : r.Valid μ d e c)
    (hg : 0 < g) (h) :
    (m.offers hg h).bounds.bound
      (fun x y => Fintype.card X * m.fee r h - Fintype.card X * m.warm r h x y)
      (Fintype.card X * m.gap r g d c h) := by
  simp only [← mul_sub]
  exact ExpectedBounds.mul_nat _ ((m.offers hg h).bound_of_offer
    ⟨_, _, inferInstance, _, _, _, _, hr, rfl, rfl⟩) _

omit [Nonempty Z] in
private lemma upper_scaled [Nonempty X] {r : Row J X} (hr : r.Valid μ d e c) :
    ∃ A : Ω → ℝ, p.LogBounded A ∧ (∀ x, 0 ≤ A x) ∧ p.mean A ≤ d * (t*c) ∧
      ∀ h x y, Fintype.card X * m.warm r h x y ≤
        Fintype.card X * m.fee r h + A x := by
  obtain ⟨B, hb, hnn, hc, hp⟩ := hr.paid
  have ht := m.tpos.le
  have hd := zero_le_one.trans hr.one
  refine ⟨_, ((hb.comp p.loc).const_mul t).const_mul d,
    fun _ => mul_nonneg hd (mul_nonneg ht (hnn _)), ?_, ?_⟩
  · rw [mean_const_mul, mean_const_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((m.marginal hb hnn).trans hc) ht) hd
  · intro h x y
    apply (mul_le_mul_of_nonneg_left (m.upper r h x y (hnn _) (hp _)) (Nat.cast_nonneg _)).trans
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hr.card (mul_nonneg ht (hnn _)))

private lemma absorb {N M R : ℝ} (ht : 0 < t) (hg : 0 < g) (hd : 1 ≤ d)
    (hN : 0 < N) (hx : N ≤ d) (hc : 0 ≤ c) (hR : R ≤ e)
    (hM : M ≤ d * (t*c)) :
    N * gapCost t g N d c + 2 * M + 100*d*(e+R+t) ≤ d * loss t g d e c := by
  have hd0 := hN.trans_le hx
  have hlog : N * (log d - log N) ≤ d := by
    rw [← le_div_iff₀' hN, ← Real.log_div hd0.ne' hN.ne']
    exact Real.log_le_self (div_nonneg hd0.le hN.le)
  have := Real.log_nonneg hd
  unfold gapCost loss
  linear_combination 4*g*hlog + (t*c + t^2/g*log d)*hx + 2*hM + 100*d*hR

private lemma deviation {r : Row J X} (hr : r.Valid μ d e c)
    (hg : 0 < g) {M : ℝ} (hm : 0 ≤ M) :
    (ExpectedBounds.settle (fun h => (m.offers hg h).bounds)).bound
      (fun x y => min M |m.total r x y - m.target r|) (d * loss t g d e c) := by
  have ht := m.tpos
  have hd := zero_lt_one.trans_le hr.one
  have hr0 := r.portLayout.rad_nonneg
  have he := hr.e0
  have hc := hr.c0
  have := Real.log_nonneg hr.one
  cases isEmpty_or_nonempty X
  · refine ExpectedBounds.mono _ (ExpectedBounds.const _ 0) (fun x y => ?_) (by unfold loss; positivity)
    simp [target, m.empty]
  · obtain ⟨A, ha, ha0, hp, hu⟩ := m.upper_scaled hr
    obtain ⟨B, hb, hb0, unif⟩ := m.uniform hr
    have hg' : Tendsto (m.gap r g d c) atTop (𝓝 (gapCost t g (Fintype.card X) d c)) := by
      unfold gap
      simpa only [Function.comp_apply, id_eq, sub_self, mul_zero, zero_add] using
        (((m.tendsto_fee r).sub ((m.tendsto_fee r).comp
          (tendsto_atTop_add_const_right _ (2*g) tendsto_id))).const_mul
          (2:ℝ)).add_const (gapCost t g (Fintype.card X) d c)
    refine ExpectedBounds.mono _ (ExpectedBounds.truncate _ _ _ (m.tendsto_target r) (m.target_le r)
      _ (m.total r) (m.total_le r) A B ha hb ha0 hb0 hu _ _ (hg'.const_mul _)
      (m.bound_of_offer hr hg) ?_ unif hm) (fun _ _ => le_rfl)
      (absorb ht hg hr.one (Nat.cast_pos.mpr Fintype.card_pos) hr.card hc hr.rad hp)
    positivity

/-- Bound the probability that a row test exceeds the tolerance. -/
lemma hasFailureBound {r : Row J X} (hr : r.Valid μ d e c) (hg : 0 < g)
    {ε : ℝ} (hε : 0 < ε) :
    (m.bounds hg).HasFailureBound (fun x y => |m.total r x y - m.target r| ≤ ε * d)
      (loss t g d e c / ε) := by
  have hd := zero_lt_one.trans_le hr.one
  have hm := mul_pos hε hd
  refine ExpectedBounds.HasFailureBound.mono (ExpectedBounds.hasFailureBound_abs_sub_le _ _ hm (m.deviation hr hg hm.le)) ?_
  rw [mul_comm d, mul_div_mul_right _ _ hd.ne']

end RowCostModel
end OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.TwoPlaceSampling
section

/-!
# Matched archimedean and p-adic samples

At fixed charges and corresponding phase radii, record expected bounds
at both places and pointwise bounds for specialization. A common
target volume relates the two systems of estimates.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

open Tensor.Flat PeriodRelations OAI.NumberTheory.Transcendence.Schanuel ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue Presentation Places PlaceComparison Classical

variable {p : ℕ} [Fact p.Prime] [HasFullValueGroup] {u : LocalPriceExtension p} {μ : ProductFormula.Law p} {v : Profile}
  {t T : ℝ} {J X : Type}

abbrev expectationSpace {a : Law} (b : JointMean a v t) : ExpectationSpace (Sample v t) where
  loc x := .arch x.σ
  mean := b.arch
  logBounded_one := SampleLogBounded.const _
  const_mean := b.const
  nonneg := b.nonneg

abbrev padicExpectationSpace (b : PadicJointMean μ u v T) : ExpectationSpace (PadicSample u v T) where
  loc x := ProductFormula.padicPlace x.σ
  mean := b.paid
  logBounded_one := PadicSampleLogBounded.const _
  const_mean := b.const
  nonneg := b.nonneg

structure ComplexPhase (w : J → ℝ) where
  val : J → ℂˣ
  radius (k) : ‖(val k : ℂ)‖ = Real.exp (w k)

structure PadicPhase (u : LocalPriceExtension p) (w : J → ℝ) where
  val : J → ℂˣ
  radius (k) : ν (val k : ℂ) = Real.exp (w k)
  realize (k) : (∃ z : ℂ_[p], ‖z‖ = Real.exp (w k)) → (val k : ℂ) ∈ Set.range u.ι

instance (w : J → ℝ) : Nonempty (ComplexPhase w) :=
  ⟨fun k => Units.mk0 (Real.exp (w k)) (by exact_mod_cast Real.exp_ne_zero (w k)),
   fun k => by simp⟩

instance (w : J → ℝ) : Nonempty (PadicPhase u w) := by
  have : ∀ k, ∃ z : ℂ, ν z = Real.exp (w k) ∧
      ((∃ x : ℂ_[p], ‖x‖ = Real.exp (w k)) → z ∈ Set.range u.ι) := by
    intro k
    by_cases h : ∃ x : ℂ_[p], ‖x‖ = Real.exp (w k)
    · obtain ⟨x, hx⟩ := h
      exact ⟨u.ι x, (u.norm _).trans hx, fun _ => ⟨_, rfl⟩⟩
    · obtain ⟨z, hz⟩ := HasFullValueGroup.surj (w k)
      exact ⟨z, hz, fun g => (h g).elim⟩
  choose z hz hre using this
  have hn (k) : z k ≠ 0 := by
    intro e
    simpa [e] using (hz k).symm
  exact ⟨fun k => Units.mk0 (z k) (hn k), hz, hre⟩

variable [Fintype J] [Fintype X]

def reading (r : Row J X) (x : Sample v t) (z : J → ℂˣ) : ℝ :=
  (r.eval x.σ.toAlgHom.toRingHom z).total ⟨_,x.P,.east⟩

def readingₚ (r : Row J X) (x : PadicSample u v T) (z : J → ℂˣ) : ℝ :=
  let g := r.eval x.π z
  Fintype.card X * ⨅ h : ℝ,
    (Real.log (if _ : Nonempty X then
      x.P.ρ (g.portLayout.scene (Side.east.hub h) X) (vec g.mat)
    else 0) - h * Real.log (Fintype.card X))

structure TwoPlaceBounds (b : JointMean μ.toLaw v t) (bp : PadicJointMean μ u v T)
    (w wp : J → ℝ) (g : ℝ) where
  target {X : Type} [Fintype X] (r : Row J X) : ℝ
  arch : ExpectedBounds (expectationSpace b) (ComplexPhase w)
  paid : ExpectedBounds (padicExpectationSpace bp) (PadicPhase u wp)
  arch_failureBound {X : Type} [Fintype X] {r : Row J X} {d e c}
    (hr : r.Valid μ.toLaw d e c) {ε : ℝ} (hε : 0 < ε) :
    arch.HasFailureBound (fun x z => |reading r x z.val - target r| ≤ ε*d) (loss t g d e c / ε)
  padic_failureBound {X : Type} [Fintype X] {r : Row J X} {d e c}
    (hr : r.Valid μ.toLaw d e c) {ε : ℝ} (hε : 0 < ε) :
    paid.HasFailureBound (fun x z => |readingₚ r x z.val - target r| ≤ ε*d) (loss T g d e c / ε)
  upperₚ {X : Type} [Fintype X] (r : Row J X)
    (x : PadicSample u v T) (z : J → ℂˣ) (hz : ∀ k, ν (z k : ℂ) = Real.exp (wp k))
    {a : ℝ} (ha : 0 ≤ a) (hp : Laurent.Pays (ProductFormula.padicPlace x.σ) a r.mat) :
    readingₚ r x z ≤ target r + (T*a) * Fintype.card X

def HasTwoPlaceBounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [HasFullValueGroup] (u : LocalPriceExtension p) (v : Profile) (μ : ProductFormula.Law p),
    v.Tight → Score.Conic v → PlaceComparison.HasLocalCouplings u v μ →
    ∀ (J : Type) [Fintype J] (t T : ℝ)
      (b : JointMean μ.toLaw v t) (bp : PadicJointMean μ u v T)
      (w wp : J → ℝ) (g : ℝ),
      (∀ k, t * w k = T * wp k) → 0 < g → Nonempty (TwoPlaceBounds b bp w wp g)

end OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

end
end
