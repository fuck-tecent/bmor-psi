import Mathlib.Analysis.Real.Cardinality
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part018Plurisubharmonic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part034VolumeLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part037Gram
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part042Complement
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part048SumTransfer
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part052Basic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part053NormalRegister
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part054Completeness
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part055StepArrow
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part056Square
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part058DiskProducts
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part063MatrixAction
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part069Blocks
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part075Cost
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part082Distance
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part086UniformLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part087Support
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part090System
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part097RecordBounds
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part098Horizontal
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part101Comparison
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part102Sample
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part103Amplification
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part105Existence
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part106Invariance
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part111Synchronization
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part112Equivariance
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part116Basic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part117Bounds

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Calibration.Existence
section

section

namespace OAI.NumberTheory.Transcendence.Schanuel.Calibration

open Places Pairing

def CalibrationExists : Prop :=
  ∃ good : Law → Prop, Adjustable good ∧
  ∀ p : Plan, (∀ n, good (p.μ n)) →
  ∃ (f : SelectedScales p) (E : StateFamily f),
    f.Focus ∧
    (∀ i s, Nonempty (E i s).Kit) ∧
    ∀ w : Waist p, ∃ H : ClosedPairs f w E, H.Detect

end OAI.NumberTheory.Transcendence.Schanuel.Calibration

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Calibration.Embeddings
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Calibration.Draw

open Filter Places Tensor Tensor.Flat

abbrev Pool (p : Plan) (v : Profile) :=
  ∀ n b, JointMean (p.μ n) v (p.t n b)

abbrev Cost (p : Plan) (v : Profile) :=
  ∀ n b, Sample v (p.t n b) → ℝ

abbrev Collection (p : Plan) (v : Profile) (n : ℕ) :=
  ∀ s : p.P, ∀ b, {x : Sample v (p.t n b) // x.σ ∈ p.packet n s}

variable {p : Plan} {v : Profile}

structure Test (B : Pool p v) (c : Cost p v) : Prop where
  light : ∀ᶠ n in p.U, ∀ᶠ b in cloud, SampleLogBounded (c n b) ∧ ∀ x, 0 ≤ c n b x
  bound : p.Budget (fun n b => (B n b).arch (c n b))

def Pass (c : Cost p v) {n : ℕ} (xs : Collection p v n) : Prop :=
  ∀ s, ∀ᶠ b in cloud, c n b (xs s b) < 1 / p.h n ^ 6

/-- A drawing which passes each test eventually. -/
structure SelectedPlaces (B : Pool p v) where
  I : Type
  V : Ultrafilter I
  n : I → ℕ
  tends : Tendsto n V p.U
  xs : ∀ i, Collection p v (n i)
  passed (c : Cost p v) : Test B c → ∀ᶠ i in V, Pass c (xs i)

section

variable {B : Pool p v} {c d : Cost p v}

lemma Test.add (hc : Test B c) (hd : Test B d) :
    Test B (fun n b x => c n b x + d n b x) where
  light := by
    filter_upwards [hc.light, hd.light] with n cn dn
    filter_upwards [cn, dn] with b cb db
    exact ⟨cb.1.add db.1, fun x => add_nonneg (cb.2 x) (db.2 x)⟩
  bound := by
    simp only [mean_add]
    exact hc.bound.add hd.bound

lemma Test.join (hc : Test B c) (hd : Test B d) :
    ∃ e, Test B e ∧ ∀ᶠ n in p.U, ∀ xs : Collection p v n, Pass e xs → Pass c xs ∧ Pass d xs := by
  refine ⟨_, hc.add hd, ?_⟩
  filter_upwards [hc.light, hd.light] with n cn dn xs h
  constructor
  · intro s
    filter_upwards [dn, h s] with b db hb
    exact lt_of_le_of_lt (le_add_of_nonneg_right (db.2 _)) hb
  · intro s
    filter_upwards [cn, h s] with b cb hb
    exact lt_of_le_of_lt (le_add_of_nonneg_left (cb.2 _)) hb

private lemma spot (B : Pool p v) (n : ℕ) (s : p.P) (b : ℕ)
    {f : Sample v (p.t n b) → ℝ}
    (hf : SampleLogBounded f) (hn : ∀ x, 0 ≤ f x)
    (hb : (B n b).arch f ≤ p.h n ^ 4 / p.K n) :
    ∃ x : {x : Sample v (p.t n b) // x.σ ∈ p.packet n s}, f x < 1 / p.h n ^ 6 := by
  by_contra! bad
  let χ := (p.packet n s).indicator (fun _ => (1 : ℝ))
  have h6 := pow_pos (p.h_pos n) 6
  apply lt_irrefl (p.h n ^ 16 / p.K n)
  calc
    _ ≤ (p.μ n).mass (p.packet n s) := p.mass_h n s
    _ = (B n b).arch (fun x => χ x.σ) := ((B n b).project χ).symm
    _ ≤ (B n b).arch (fun x => f x * p.h n ^ 6) := by
      apply (B n b).mono (((ArchLogBounded.const 1).indicator _).comp _) (hf.mul_const _)
      intro x
      by_cases h : x.σ ∈ p.packet n s
      · rw [Set.indicator_of_mem h]
        exact (div_le_iff₀ h6).mp (bad ⟨x,h⟩)
      · rw [Set.indicator_of_notMem h]
        exact mul_nonneg (hn x) h6.le
    _ ≤ p.h n ^ 4 / p.K n * p.h n ^ 6 := by
      rw [mean_mul_const]
      exact mul_le_mul_of_nonneg_right hb h6.le
    _ < _ := by
      rw [div_mul_eq_mul_div, ← pow_add]
      exact div_lt_div_of_pos_right (pow_lt_pow_right₀ (p.one_lt_h n) (by decide)) (p.K_pos n)

lemma Test.feasible (hc : Test B c) :
    ∀ᶠ n in p.U, ∃ xs : Collection p v n, Pass c xs := by
  filter_upwards [hc.light, hc.bound.weak] with n hn he
  have per (s : p.P) :
      ∃ x : ∀ b, {x : Sample v (p.t n b) // x.σ ∈ p.packet n s},
        ∀ᶠ b in cloud, c n b (x b) < 1 / p.h n ^ 6 := by
    have : ∀ b, Nonempty {x : Sample v (p.t n b) // x.σ ∈ p.packet n s} := by
      intro b
      refine (spot B n s b (SampleLogBounded.const 0) (fun _ => le_rfl) ?_).nonempty
      rw [JointMean.const]
      exact div_nonneg (pow_pos (p.h_pos n) _).le (p.K_pos n).le
    refine ⟨fun b => Classical.epsilon (fun x => c n b x < 1 / p.h n ^ 6), ?_⟩
    filter_upwards [hn, he] with b h g
    exact Classical.epsilon_spec (spot B n s b h.1 h.2 g)
  choose xs h using per
  exact ⟨xs,h⟩

/-- Selection with a designated mandatory test. -/
lemma winners (hc : Test B c) : ∃ W : SelectedPlaces B, ∀ i, Pass c (W.xs i) := by
  let D := (n : ℕ) × {xs : Collection p v n // Pass c xs}
  let I := Shrink.{0} D
  let q : I ≃ D := (equivShrink _).symm
  let n (i : I) := (q i).1
  let xs (i : I) : Collection p v (n i) := (q i).2.1
  have basis : IsBasis
      (fun r : Set ℕ × Cost p v => r.1 ∈ p.U ∧ Test B r.2)
      (fun r => {i | n i ∈ r.1 ∧ Pass r.2 (xs i)}) := by
    refine ⟨⟨(_,c), univ_mem, hc⟩, ?_⟩
    rintro ⟨S,d⟩ ⟨T,e⟩ ⟨hS,hd⟩ ⟨hT,he⟩
    obtain ⟨g,hg,h⟩ := hd.join he
    refine ⟨((S ∩ T) ∩ _, g), ⟨inter_mem (inter_mem hS hT) h, hg⟩, ?_⟩
    rintro i ⟨⟨⟨s,t⟩,a⟩,pass⟩
    obtain ⟨p₁,p₂⟩ := a (xs i) pass
    exact ⟨⟨s,p₁⟩, ⟨t,p₂⟩⟩
  have : basis.filter.NeBot := by
    rw [basis.hasBasis.neBot_iff]
    rintro ⟨S,d⟩ ⟨hS,hd⟩
    obtain ⟨g,hg,h⟩ := hc.join hd
    have hs : ∀ᶠ n in p.U, n ∈ S := hS
    obtain ⟨n₀,⟨hn,h₀⟩,ys,pass⟩ := ((hs.and h).and hg.feasible).exists
    obtain ⟨pc,pd⟩ := h₀ ys pass
    obtain ⟨i,hi⟩ := q.surjective ⟨n₀,ys,pc⟩
    refine ⟨i, ?_⟩
    change (q i).1 ∈ S ∧ Pass d (q i).2.1
    rw [hi]
    exact ⟨hn,pd⟩
  let V := Ultrafilter.of basis.filter
  have event (S : Set ℕ) (hS : S ∈ p.U) (d : Cost p v) (hd : Test B d) :
      ∀ᶠ i in V, n i ∈ S ∧ Pass d (xs i) :=
    Ultrafilter.of_le _ (basis.hasBasis.mem_of_mem (i := (S,d)) ⟨hS,hd⟩)
  have tend : Tendsto n V p.U :=
    fun S hS => (event S hS c hc).mono fun _ h => h.1
  exact ⟨⟨I, V, n, tend, xs, fun d hd => (event _ univ_mem d hd).mono fun _ h => h.2⟩,
    fun i => (q i).2.2⟩

end

namespace SelectedPlaces

variable {B : Pool p v} (W : SelectedPlaces B)

/-- The resulting SelectedScales. -/
def foam : SelectedScales p where
  I := W.I
  V := W.V
  n := W.n
  tendsto := W.tends
  σ i s b := (W.xs i s b).1.σ
  mem i s b := (W.xs i s b).2
  price i s b := (W.xs i s b).1.P

lemma focus : W.foam.Focus := by
  intro c hc cheap
  let f : Cost p v := fun n b x => p.t n b * c n b (.arch x.σ)
  have test : Test B f := by
    constructor
    · exact hc.mono fun n hn => hn.mono fun b hb =>
        ⟨(hb.1.comp _).const_mul _, fun x => mul_nonneg (p.t_pos n b).le (hb.2 _)⟩
    · refine cheap.budget.mono (hc.mono fun n hn => hn.mono fun b hb => ?_)
      unfold f
      rw [mean_const_mul, (B n b).project (fun σ => c n b (.arch σ)), Law.mean_apply]
      apply mul_le_mul_of_nonneg_left _ (p.t_pos n b).le
      exact le_add_of_nonneg_right ((p.μ n).fin_nonneg hb.1.fin (fun _ => hb.2 _))
  exact (W.passed f test).mono fun _ h s => (h s).mono fun _ hb => hb.le

end SelectedPlaces

end OAI.NumberTheory.Transcendence.Schanuel.Calibration.Draw

namespace OAI.NumberTheory.Transcendence.Schanuel.Calibration.Draw

open Filter Places Tensor Tensor.Flat ModeTests

/-! ## Score row tests

We use the adèlic concentration estimate in `VolumeComparison.DeviationBound` at
step size `1 / K`, since the size regime `Fits` permits it.
The deviation of the scored row value from its frozen target,
divided by the dimension bound, clipped, will be a test cost.
-/

variable {p : Plan} {v : Profile}

private lemma budget_scale {x : ℕ → ℕ → ℝ}
    (hx : p.Bounded (fun n b => x n b * p.K n)) : p.Budget x := by
  obtain ⟨a,ha,h⟩ := hx.witness
  refine ⟨a, h.mono fun n hn => hn.mono fun b hb => (le_div_iff₀ (p.K_pos n)).mpr ?_⟩
  exact hb.trans (le_mul_of_one_le_right (zero_le_one.trans ha) (one_le_pow₀ (p.one_lt_h n).le))

private lemma budget_step : p.Budget (fun n _ => 1 / p.K n) :=
  budget_scale ⟨1, .of_forall fun n => .of_forall fun _ =>
    (div_mul_cancel₀ _ (p.K_pos n).ne').le⟩

private lemma budget_gap {d : ℕ → ℕ → ℝ} (hd : p.Fits d) :
    p.Budget (fun n b => p.t n b ^ 2 * Real.log (d n b) / (1 / p.K n)) :=
  budget_scale (hd.bounded.mono (.of_forall fun n => .of_forall fun b => by
    rw [one_div, div_inv_eq_mul]
    exact le_of_eq (by ring)))

section

variable {X : Type} [Fintype X]

private def refScore (v : Profile) (t : ℝ) (r : RowTest X) : ℝ :=
  r.g.coldTotal v .east (fun j => t * r.score j)

variable {t : ℝ}

private def value (r : RowTest X) (x : Sample v t) : ℝ :=
  (r.eval x.σ).total ⟨t, x.P, .east⟩

private def dev (r : RowTest X) (d : ℝ) (x : Sample v t) : ℝ :=
  min d |value r x - refScore v t r| / d

variable {r : RowTest X} {d e c : ℝ}

private lemma dev_unit (hd : 0 < d) (x : Sample v t) :
    dev r d x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (le_min hd.le (abs_nonneg _)) hd.le, (div_le_one hd).mpr (min_le_left ..)⟩

private lemma abs_le_of_dev (hd : 0 < d) {h : ℝ} (hh : 1 < h)
    {x : Sample v t} (hx : dev r d x < 1 / h ^ 6) :
    |value r x - refScore v t r| ≤ d / h ^ 6 := by
  rw [dev, div_lt_iff₀ hd, div_mul_eq_mul_div, one_mul, min_lt_iff] at hx
  refine (hx.resolve_left (not_lt_of_ge ?_)).le
  exact div_le_self hd.le (one_le_pow₀ hh.le)

private lemma compare_dev (hd : 0 < d) {h : ℝ} (hh : 2 ≤ h)
    {x y : Sample v t} (hx : dev r d x < 1 / h ^ 6) (hy : dev r d y < 1 / h ^ 6) :
    |value r x - value r y| ≤ d / h ^ 4 := by
  have h₁ : 1 < h := one_lt_two.trans_le hh
  refine (abs_sub_le _ (refScore v t r) _).trans ?_
  rw [abs_sub_comm _ (value r y)]
  refine (add_le_add (abs_le_of_dev hd h₁ hx) (abs_le_of_dev hd h₁ hy)).trans ?_
  have h₀ : 0 < h := zero_lt_one.trans h₁
  rw [show h ^ 6 = h ^ 2 * h ^ 4 by ring, ← add_div, ← div_div]
  apply div_le_div_of_nonneg_right _ (pow_pos h₀ _).le
  rw [← mul_two, div_le_iff₀ (pow_pos h₀ _)]
  exact mul_le_mul_of_nonneg_left (hh.trans (le_self_pow₀ h₁.le (by decide))) hd.le

private lemma mean_dev [VolumeComparison.DeviationBound] (ht : v.Tight) (hc : PeriodRelations.Score.Conic v) {μ : Places.Law}
    (b : JointMean μ v t) (hv : r.Valid μ d e c) {g : ℝ} (hg : 0 < g) :
    b.arch (dev r d) ≤ 1000000 *
      (t*c + g + t^2 * Real.log d/g + t + r.g.portLayout.rad + e) := by
  have hd := zero_lt_one.trans_le hv.one
  unfold dev
  rw [mean_div_const, div_le_iff₀ hd]
  refine (VolumeComparison.DeviationBound.compare ht hc b .east r hv.one hg (.of_at hv.score)
    hv.room hv.paid hv.small d).trans_eq ?_
  unfold VolumeComparison.error
  rw [mul_right_comm]

end

lemma SelectedPlaces.matched [VolumeComparison.DeviationBound] (ht : v.Tight) (hc : PeriodRelations.Score.Conic v)
    {B : Pool p v} (W : SelectedPlaces B) :
    Matched W.foam := by
  intro X _ r d e c hd he cheap valid
  let f : Cost p v := fun n b => dev (r n b) (d n b)
  have test : Test B f := by
    constructor
    · refine valid.mono fun n hn => hn.mono fun b hv => ?_
      have bounds (x) : f n b x ∈ Set.Icc (0:ℝ) 1 := dev_unit (zero_lt_one.trans_le hv.one) x
      exact ⟨SampleLogBounded.bdd 1 (fun x => (abs_of_nonneg (bounds x).1).trans_le (bounds x).2),
        fun x => (bounds x).1⟩
    · have tcost : p.Budget p.t := .tiny (.of_forall p.t_small)
      have rad := he.mono (valid.mono fun _ hn => hn.mono fun _ hv => hv.rad)
      refine ((((cheap.budget.add budget_step).add (budget_gap hd)).add tcost
        |>.add rad |>.add he).const_mul (by positivity : (0:ℝ) ≤ 1000000)).mono ?_
      exact valid.mono fun n hn => hn.mono fun b hv =>
        mean_dev ht hc (B n b) hv (one_div_pos.mpr (p.K_pos n))
  filter_upwards [W.passed f test, W.tends.eventually valid,
    W.tends.eventually (p.h_grows.eventually (eventually_ge_atTop 2))]
    with i pass ok big s s'
  filter_upwards [pass s, pass s', ok] with b hx hy hv
  exact compare_dev (zero_lt_one.trans_le hv.one) big hx hy

end OAI.NumberTheory.Transcendence.Schanuel.Calibration.Draw

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Specialization.Bounds
section

/-!
# Growth of the digit depth

The depth `reserve k` is the ceiling of `k * (log k) ^ (1 / 4)`. It eventually exceeds every
fixed multiple of `k`, and its ratio to `k * √(log k)` tends to zero. Both bounds hold along
the selected scales, independently of the degree cutoff.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization

open Calibration Filter Topology

def reserve (k : ℝ) : ℕ :=
  ⌈k * √√(Real.log k)⌉₊

private lemma tendsto_cushion :
    Tendsto (fun k => √√(Real.log k)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)

lemma deep (c : ℝ) : ∀ᶠ k in atTop, c * k ≤ reserve k := by
  filter_upwards [eventually_ge_atTop 0, tendsto_cushion.eventually (eventually_ge_atTop c)]
    with k hk h
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left h hk).trans (Nat.le_ceil _)

lemma shallow :
    Tendsto (fun k : ℝ => (reserve k : ℝ) / (k * √(Real.log k))) atTop (𝓝 0) := by
  have hc : Tendsto (fun k => k * √√(Real.log k)) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀ tendsto_cushion
  refine ((tendsto_nat_ceil_div_atTop.comp hc).div_atTop tendsto_cushion).congr ?_
  intro k
  rw [Function.comp_apply, div_div, mul_assoc, ← sq,
    Real.sq_sqrt (Real.sqrt_nonneg _)]
  rfl

variable {p : Plan} (f : SelectedScales p) (A : f.I → p.P → StateSpace) (v : p.P)

abbrev mantle : DigitScale f.I where
  toScaledFamily := (f.venue A).batch v
  K := ramp f
  two_le _ := p.two_le_K _
  weight_eq _ := rfl
  N i := reserve ((ramp f).height i)
  deep c := f.K_grows.eventually (deep c)

lemma mantle_shallow :
    let M := mantle f A v
    Tendsto (fun i => (M.N i : ℝ) / (M.k i * √(M.r i))) M.U (𝓝 0) :=
  shallow.comp f.K_grows

end OAI.NumberTheory.Transcendence.Schanuel.Specialization

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.BackwardExtension.Sequence
section

/-!
# Descending sequences for elliptic returns

The sequence starts at the marked state and decreases in unit steps. Conjugate steps are
transverse and resolved, and each step has the activity of the initial interval.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth
open scoped Alphabet

namespace BackwardExtension

open EllipticReturn Return Register FullRegister Signs

section
variable {ι : Type} {M : DigitScale ι} [StateSpace.Facts] [Microstates.Ready]

/-- Input scalar witnesses. -/
structure Seed (L : ι → ℕ) (a b : FullRegister M Unit) : Prop where
  le_N : L ≤ M.N
  short : M.eval (fun i => (L i : ℝ)) ≤ 3
  fits : Fits M.U (Eligible M (L + M.N) (pair a b))
  low : lowBits (M.N - L) (b ⊔ a) = LimitState.anchor _ _ 0
  meet : b ⊓ a = marker M Unit
  flip : conj b = a
  tightA : Tight a
  tightB : Tight b
  maxwellA : Maxwell M a
  maxwellB : Maxwell M b
  liftableA : Liftable a
  liftableB : Liftable b
  pos : Pos (marker M Unit) b
  cost : b.length = (marker M Unit).length + 1

/-- A descending sequence below the marked state, with prescribed meets and joins against
its conjugate. -/
structure DescendingSequence (b : FullRegister M Unit) where
  p : ℕ → FullRegister M Unit
  zero : p 0 = marker M Unit
  anti : Antitone p
  tight : ∀ j, Tight (p j)
  maxwell : ∀ j, Maxwell M (p j)
  liftable : ∀ j, Liftable (p j)
  pos : ∀ j, Pos (p (j+1)) (p j)
  cost : ∀ j, (p j).length - (p (j+1)).length = 1
  normal : ∀ j, LimitState.Normal (p 0) (p j)
  transverse : ∀ j, p j ⊔ conj (p j) = p 0
  resolved : ∀ j, Resolved (p j ⊓ conj (p j)) (p 0)
  active_eq (j : ℕ) {z : MovingFlags.UltraGerm M.U ℂ} : M.K.log.Sub z →
      active (p (j+1)) (p j) z = active (marker M Unit) b z

end

/-- The scalar hypotheses yield a descending sequence. -/
class SequenceExistence : Prop where
  exists_sequence [StateSpace.Facts] [Microstates.Ready] {ι : Type} (M : DigitScale ι)
      [∀ i, (M.arena i).Buffered] (hlit : Lit M)
      {L} {a b : FullRegister M Unit} (hs : Seed L a b) :
    Nonempty (DescendingSequence b)

end BackwardExtension
end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.GridData.Basic
section

/-!
# Grid interpolation

Given a transmission at each scale and the specified growth condition on `N`,
the grid theorem produces an active filtration for every `0 < β < 1`.
The lower bound `(1 - β) / 3` is independent of the scales.
-/

section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Filter Topology

structure GridData (A : StateSpace) (k : ℝ) where
  index : Type
  thermalScale : Presentation.ThermalScale index
  temp : thermalScale.temp = thermalScale.eps
  E : ThermalSystem thermalScale
  kit : E.Kit
  P : Pattern thermalScale
  k_eq : P.k = k
  B : Broadcast
  T : Transmission E P B A

/-- An active filtration exists for each admissible parameter. -/
def GridData.FiltrationExists : Prop :=
  ∀ [StateSpace.Facts] {ι : Type} (M : DigitScale ι),
    Tendsto (fun i => (M.N i : ℝ) / (M.k i * √(M.r i))) M.U (𝓝 0) →
    (∀ i, Nonempty (GridData (M.arena i) (M.k i))) →
    ∀ β : ℝ, 0 < β → β < 1 →
    Nonempty (MovingFlags.ActiveFiltration M β ((1 - β) / 3))

end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Specialization.Simultaneous
section

/-!
# Simultaneous choice of exponent and radius

For finitely many active filtrations, the union of the exceptional sets of exponents is
countable. Choose an exponent outside this union in the prescribed interval, then a radius
large enough for every filtration.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization

open Calibration MovingFlags Filter

variable [StateSpace.Facts] {p : Plan}

lemma simultaneous [MeasurementExistence] (f : SelectedScales p) (A : f.I → p.P → StateSpace)
    {β δ : ℝ} (lo : 1 - p.a < β) (hi : β < 1)
    (h : ∀ v, Nonempty (ActiveFiltration (mantle f A v) β δ)) (N : ℕ) :
    ∃ (w : Waist p) (R : ℕ), Nonempty
      (∀ v, Measurement ((f.venue A).batch v) (ramp f) (special f w) N R δ) := by
  choose bad count fire using fun v => MeasurementExistence.measure (h v).some hi N
  have hc : ¬ Set.Ioo (1 - p.a) β ⊆ ⋃ v, bad v := fun sub =>
    lo.not_ge (Cardinal.Real.Ioo_countable_iff.mp ((Set.countable_iUnion count).mono sub))
  obtain ⟨x, ⟨hxl, hxu⟩, hx⟩ := Set.not_subset.mp hc
  let w : Waist p := ⟨x, hxl, hxu.trans hi⟩
  have hR : ∀ᶠ R in atTop, ∀ v : p.P,
      Nonempty (Measurement ((f.venue A).batch v) (ramp f) (special f w) N R δ) :=
    eventually_all.mpr fun v =>
      fire v x w.β_pos hxu (fun hb => hx (Set.mem_iUnion_of_mem v hb))
  obtain ⟨R, hR⟩ := hR.exists
  exact ⟨w, R, ⟨fun v => (hR v).some⟩⟩

end OAI.NumberTheory.Transcendence.Schanuel.Specialization

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Shear.Estimate
section

/-!
# Thermal estimate for a shear

A diagonal change of weights transfers the midpoint bound to sampled volumes.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Presentation
open scoped Classical

namespace Shear

open Spectrum Real

private def dial (r : Tune) := keys (fun x => r.row x / r.t)

private lemma dial_surj (r : Tune) : Surj (dial r) :=
  Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨_, keys_mul_neg _⟩

private lemma dial_det (r : Tune) :
    r.t * log ‖(dial r).det‖ = ∑ x, r.row x := by
  rw [dial, det_keys, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le, log_exp,
    ← Finset.sum_div, mul_div_cancel₀ _ r.good.t_pos.ne']

private lemma sampleBound (mp : ExteriorCost.MidpointBound) : SampleBound := by
  intro r v ht hc p c h
  obtain ⟨d,hd,rfl⟩ := r.half_coupling c h
  let c₀ := p.σ.symm d
  let z₀ := p.σ.symm ↑(exp r.decayExponent)
  let g := r.shearPacket c₀ z₀
  let f := g.galois p.σ
  have mat : f.mat = (r.shearPacket d (exp r.decayExponent)).mat := by
    apply Matrix.ext
    rintro x ⟨y,b⟩
    exact (r.map_shearPacket p.σ c₀ z₀ x y b).trans
      (congrArg₂ (fun c z => (r.shearPacket c z).mat x (y,b))
        (AlgEquiv.apply_symm_apply p.σ _) (AlgEquiv.apply_symm_apply p.σ _))
  let F := f.thaw r.t r.col
  have push : r.shearPacket (r.echo * d) (exp (-r.s/r.t)) =
      F.push (dial r) (dial_surj r) := by
    have matrix : (r.shearPacket (r.echo * d) (exp (-r.s/r.t))).mat = dial r * F.mat := by
      apply Matrix.ext
      rintro x ⟨y,b⟩
      rw [r.weightSum_shearPacket, Tune.weightSum, dial, keys, Matrix.diagonal_mul, Gen.thaw_mat, mat, add_div, exp_add, Complex.ofReal_mul]

      ring
    exact Gen.mk.injEq .. |>.mpr ⟨rfl, heq_of_eq matrix⟩
  rw [push, Gen.vol_push]
  have hu := g.sample_upper ht (r.col_score c₀ z₀) p r.side
  have hl := r.switch_bound mp ht hc c₀ z₀
  have hd' : r.t * Spectrum.depth f.mat / Fintype.card (PairWord r.n) ≤ 3*r.tail := by
    rw [mat]
    exact r.surcharge d hd
  dsimp only
  rw [dial_det]
  linarith

end Shear

open Shear Circuit

theorem GHZ.PlaceSystem.motor_flame {ι : Type} {W : Env ι}
    [Sound] [HasCellAction] [Stabilize.{1,1}] [Disk.HasSystem] [Disk.AtHeat W] [HasInterchange]
    (T : GHZ.PlaceSystem W) (mp : ExteriorCost.MidpointBound) :
    T.motor.TwoTempBound ThermalSystem.peak where
  one_le := ThermalSystem.one_le_peak
  bound := by
    intro te P u v hu hv a ha p q i j hp _ d h g x hg
    have e : T.embed x = Stable.pure (Lantern.beam P T u v) := by
      dsimp only [x, Pattern.ghz]
      rw [T.embed_pack, T.embed_ghz, T.embed_ghz, ← Stable.pure_pack]
      rfl
    rw [← T.dist_embed, T.embed_run, e, ← Stable.pure_run, Stable.dist_pure]
    exact Lantern.flame P T (sampleBound mp) te ⟨p,q,i,j,hp⟩ hu hv ha d
      (fun b => Matrix.ext fun r s => hg b r s)

end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.GridData.Interpolation
section

/-!
# Constructing an active filtration

The scalar witnesses and elliptic calibration use the same transmission.
Disk interpolation along the cylinder gives the activity estimate at each step.
-/

section
open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.GridData

open Filter Topology Growth MovingFlags
open scoped Alphabet

variable {ι : Type} {M : DigitScale ι}

/-! ## Pointwise resources -/

theorem resources [MatrixAction.Realization] (lights : EllipticReturn.UniformCalibration) (fuse : Cylinder.UniformRule.ExistsRule)
    (pieces : ∀ i, Nonempty (GridData (M.arena i) (M.k i))) :
    Nonempty (ScalarTest M) ∧
    (∃ tail : ∀ i, (M.arena i).Buffered, @Lit _ M tail) ∧
    Cylinder.Sturdy M.toScaledFamily M.k := by
  obtain ⟨R, lantern⟩ := lights
  obtain ⟨p, rule, cylinder⟩ := fuse
  have point {A : StateSpace} {k : ℝ} (h : Nonempty (GridData A k)) :
      ∃ _ : MatrixAction A k ThermalSystem.peak,
      ∃ tail : A.Buffered, @EllipticReturn.HasCalibration R A k tail ∧ p A k := by
    obtain ⟨⟨_, _, temp, E, kit, _, rfl, _, T⟩⟩ := h
    -- Supply MatrixAction using kit gauge, flame etc.
    obtain ⟨theater⟩ :=
      MatrixAction.Realization.actionFamily temp E.flame E.unitCtrl E.dialLaw inferInstance T
    -- Equip this transmission with compatible tail structures.
    let := T.bufferedB
    let := T.bufferedA
    let := T.buffered_tr
    -- Use kit palette; both rules, on the same arenas.
    exact ⟨theater, T.bufferedA, lantern T E.pal E.tailed, cylinder T E.pal E.tailed⟩
  choose play tail lit rule_ok using fun i => point (pieces i)
  exact ⟨⟨⟨ThermalSystem.peak, play⟩⟩, ⟨tail, R, .of_forall lit⟩, p, rule, rule_ok⟩

/-! ## The high band -/

/-- Bit count to add to N when restricting to the high half. -/
private theorem width_choice (M : DigitScale ι) :
    ∃ L : ι → ℕ, L ≤ M.N ∧ M.eval (fun i => (L i : ℝ)) ≤ 3 ∧
      ∀ᶠ i in M.U, M.k i ≤ 2 ^ L i := by
  refine ⟨fun i => min (WeightCut.mid M 1 i) (M.N i), fun i => min_le_right .., ?_, ?_⟩
  · calc
      _ ≤ M.eval (fun i => (WeightCut.mid M 1 i * Real.log 2) * 3) := by
        refine M.eval_mono (.of_forall fun i => ?_)
        rw [mul_assoc]
        exact (Nat.cast_le.mpr (min_le_left ..)).trans
          (le_mul_of_one_le_right (by positivity) (by
            linarith [Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)]))
      _ = 3 := by rw [Scale.eval_mul_const, WeightCut.eval_mid, Nat.cast_one, one_mul, map_ofNat]
  · filter_upwards [WeightCut.outer_le M 1, M.K.grows.eventually (WeightCut.power_lower 1)]
      with i hi hk
    have h : WeightCut.mid M 1 i ≤ M.N i := le_trans (Nat.le_add_right ..) hi
    rw [min_eq_left h, WeightCut.mid, WeightCut.radius, mul_one]
    rw [one_mul] at hk
    exact hk

/-! ## Building the ladder -/

variable [StateSpace.Facts] [Microstates.Ready]

theorem ladder [ScalarTest.Bounds] [ScalarTest.Lift] [BackwardExtension.SequenceExistence]
    (quad : EllipticReturn.SeedReturn) (W : ScalarTest M)
    [∀ i, (M.arena i).Buffered] (lit : Lit M)
    (hN : Tendsto (fun i => (M.N i : ℝ) / (M.k i * √(M.r i))) M.U (𝓝 0)) :
    Nonempty (BackwardExtension.DescendingSequence (W.fullTest true)) := by
  obtain ⟨L, small, short, deep⟩ := width_choice M
  have seed : BackwardExtension.Seed L (W.fullTest false) (W.fullTest true) := {
    le_N := small
    short := short
    fits := quad M hN small deep W
    low := W.low_fullTest small deep
    meet := W.fullTest_inf
    flip := W.fullTest_conj true
    tightA := W.fullTest_tight false
    tightB := W.fullTest_tight true
    maxwellA := W.fullTest_maxwell false
    maxwellB := W.fullTest_maxwell true
    liftableA := W.fullTest_liftable false
    liftableB := W.fullTest_liftable true
    pos := W.fullTest_pos
    cost := W.fullTest_length true
  }
  exact BackwardExtension.SequenceExistence.exists_sequence M lit seed

/-! ## Interpolation -/

theorem interpolate (cube : Cylinder.VeroneseInterpolation) (machinery : Interpolation.HorizontalExtension)
    (rule : Cylinder.Sturdy M.toScaledFamily M.k)
    {a : FullRegister M Unit} (stairs : BackwardExtension.DescendingSequence a)
    {I : Type} [Fintype I] [DecidableEq I] (b : HorizontalDisc M.U I) :
    Disc (fun z =>
      Register.push (b.see z).val (Register.lineup fun i => stairs.p (b.degree i))) := by
  let d := Finset.univ.sup b.degree
  let x : Fin (d+1) → FullRegister M Unit := fun i => stairs.p i.val
  have anti : Antitone x := fun _ _ h => stairs.anti h
  have tight : ∀ i, FullRegister.Tight (x i) := fun _ => stairs.tight _
  have maxwell : ∀ i, Register.Maxwell M (x i) := fun _ => stairs.maxwell _
  -- Positive steps → string interpolation
  have string : Interpolation.VeroneseDisk x := cube x rule anti stairs.zero.le tight maxwell
    (fun i => stairs.pos i.val)
    (by
      rw [← stairs.zero]
      exact (stairs.resolved d).sub inf_le_left (stairs.anti (Nat.zero_le d)) le_rfl)
  -- String → horizontal interpolation
  have flow : Interpolation.Flow x := machinery x (Nat.succ_ne_zero _) anti tight maxwell
    (fun _ => stairs.liftable _)
    (fun i j => (stairs.normal i).symm.trans (stairs.normal j)) string
  simp_rw [HorizontalDisc.see, linearGerm_val]
  exact flow (g := fun i z => (b.spin i z).val) (fun i => ⟨b.degree i, Nat.lt_succ_of_le
    (Finset.le_sup (f := b.degree) (Finset.mem_univ i))⟩) b.tiny

/-! ## The signal -/

theorem reserve [ScalarTest.Bounds] (W : ScalarTest M) (stairs : BackwardExtension.DescendingSequence (W.fullTest true))
    {β : ℝ} (lo : 0 < β) (hi : β < 1) (j : ℕ) :
    algebraMap ℝ _ ((1 - β) / 3) ≤
      Signs.active (stairs.p (j+1)) (stairs.p j) ((M.K.pow β lo).shade 1) := by
  rw [stairs.active_eq j (LogScale.shade_sub (IntermediateScale.pow M.K lo hi) one_pos), LogScale.shade]
  refine W.fullTest_edge true lo hi (.of_forall fun i => ?_)
  rw [neg_one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact ⟨le_rfl, Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (Real.rpow_nonneg (M.k_pos i).le β))⟩

omit [StateSpace.Facts] in
theorem FiltrationExists.of_estimates
    [DigitScale.Facts]
    [MatrixAction.Realization] [ScalarTest.Bounds] [ScalarTest.Lift]
    (lights : EllipticReturn.UniformCalibration) (quad : EllipticReturn.SeedReturn) [BackwardExtension.SequenceExistence]
    (fuse : Cylinder.UniformRule.ExistsRule) (cube : Cylinder.VeroneseInterpolation) (machinery : Interpolation.HorizontalExtension) :
    FiltrationExists := by
  intro _ ι M hN pieces
  obtain ⟨⟨W⟩, ⟨_, lit⟩, rule⟩ := resources lights fuse pieces
  obtain ⟨stairs⟩ := ladder quad W lit hN
  intro β _ hi
  exact ⟨{
    p := stairs.p
    zero := stairs.zero
    anti := stairs.anti
    band j := (stairs.tight j).band
    cost := stairs.cost
    maxwell := stairs.maxwell
    tight := stairs.tight
    transverse := stairs.transverse
    resolved := stairs.resolved
    active lo j := reserve W stairs lo hi j
    disc b := interpolate cube machinery rule stairs b
  }⟩

end OAI.NumberTheory.Transcendence.Schanuel.GridData

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Specialization.Existence
section

/-!
# Existence of a measurement system

Calibration and active filtrations give simultaneous measurements at a common exponent. Path
calibration gives the boundary relation for each admissible initial profile. Inverting the
block permutations returns the measurements to the reference coordinates. See §§M4 and K of
the Schanuel manuscript.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization

open Calibration Pairing MovingFlags

section
variable [StateSpace.Facts] {p : Plan} {f : SelectedScales p} {E : StateFamily f}
variable {B : f.I → p.P → Broadcast} {A : f.I → p.P → StateSpace}

omit [StateSpace.Facts] in
private lemma relay [TransmissionLaw] (E : StateFamily f) :
    ∃ B A, Nonempty (Calibration.Relay f E B A) := by
  choose B A h using fun i v => TransmissionLaw.exists_tr (E i v) (p.pattern (f.n i))
  exact ⟨B, A, ⟨fun i v => (h i v).some⟩⟩

variable [∀ i v, (E i v).Kit]

private lemma signals (grid : GridData.FiltrationExists) (T : Calibration.Relay f E B A)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (v : p.P) :
    Nonempty (ActiveFiltration (mantle f A v) β ((1 - β)/3)) :=
  grid _ (mantle_shallow f A v)
    (fun i => ⟨⟨ℕ, p.sky _, rfl, E i v, inferInstance, p.pattern _, rfl, B i v, T i v⟩⟩)
    β hβ.1 hβ.2

open PathTransport Circuit Holonomy DiskDiagram
variable [Recenter.Laws]
variable {T : Calibration.Relay f E B A}
variable {w : Waist p} {H : ClosedPairs f w E}
variable (M : Medium f w E H B A T)
variable {N R : ℕ} {δ : ℝ}
variable (F : ∀ v, Measurement ((f.venue A).batch v) (ramp f) (special f w) N R δ)

private abbrev prepared : MeasurementSystem p N δ :=
  ⟨f, A, R, w, F, M.toSampleRelation⟩

private lemma prime [Swap.RecoveryCriterion] [PathCalibration.Calibration] [PathProfiles.Synchronization] :
    (prepared M F).Prime := by
  intro P I _ _ X d hd U hU
  obtain ⟨x, hx, L, tall⟩ := PathProfiles.Synchronization.synchronize (P := P) d T F hd
  have admissiblePair :=
    (PathCalibration.Calibration.calibrate (fun i v => (E i v).tailed) tall w (fitsBand p R) hU).admissiblePair H
  -- Return the geometric album entries.

  let Xlab (n : ℕ) := ComplexDigits (band p R n) (Ix d I)
  let W := (prepared M F).wire (Ix d I)
  let e (v : p.P) (i : f.I) : Xlab (f.n i) ≃+ Xlab (f.n i) :=
    returning _ (U v i)
  let y : W.Family Phase := fun v i q =>
    run (e v i).toEquiv (x i v (X.nominal w (f.n i) q) X.site)
  refine M.hear_band W y _ ?_ ?_ ?_
  · -- Positive caps
    exact ⟨1, fun v i q => (hx.cap _ _ _ _).run (e v i)⟩
  · -- Hatching of recordings; action lifted to the blocks.
    refine H.of_eventually admissiblePair (Filter.Eventually.of_forall fun i v θ => ?_)
    exact (T i v).readout_record_run Xlab (hx.cap _ _ _ _) (e v i)
  · -- Showing displayed profiles
    exact fun v q => (hx.represents v (X.tendsto_nominal f w q)).run (e v)

end

theorem exists_measurementSystem
    (cal : Calibration.CalibrationExists) [TransmissionLaw] [Recenter.Laws]
    (grid : GridData.FiltrationExists) [MeasurementExistence] [Correspondence]
    [PathProfiles.Synchronization] [PathCalibration.Calibration] [Swap.RecoveryCriterion] :
    SystemExistence := by
  intro _
  obtain ⟨good, adj, sup⟩ := cal
  refine ⟨good, adj, fun β hβ => ⟨(1 - β)/3, by linarith only [hβ.2], ?_⟩⟩
  intro p lo hg N
  obtain ⟨f, E, -, kit, detect⟩ := sup p hg

  let : ∀ i v, (E i v).Kit := fun i v => (kit i v).some
  obtain ⟨B, A, ⟨T⟩⟩ := relay E
  obtain ⟨w, R, ⟨F⟩⟩ := simultaneous f A lo hβ.2 (signals grid T hβ) N
  obtain ⟨H, h⟩ := detect w
  obtain ⟨M⟩ := Correspondence.supplies h T
  exact ⟨_, prime M F⟩

end OAI.NumberTheory.Transcendence.Schanuel.Specialization

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Calibration.Construction
section

/-!
# Proof of the CalibrationExists Calibration Theorem

We have the following ingredients.

* Thermal baths at each coordinate, with fixed global profile.
* GHZ-selection test: condition on a single sample, passing with
  high probability; if samples pass then templates exist on their cloud.
* Draw: refined-ultrafilter selection on the baths to pass a mandatory
  test uniformly (if within budget), and to additionally realize height
  focus + volume matching.
* Thermal motor and universal calibration for the selected systems.

For the mandatory test just use template-selection.
This yields foams as needed, and we're left with compiling the
thermal ingredients and equipping engines.
-/

namespace OAI.NumberTheory.Transcendence.Schanuel.Calibration.CalibrationExists

open Filter Topology Places Tensor Tensor.Flat GHZ Draw

/-! ## Selecting with templates -/

section

variable {p : Plan} {v : Profile} (S : Selection v)

noncomputable def penalty : Cost p v :=
  fun n b x => 1 - (S.good (p.t n b)).indicator (fun _ => 1) x

lemma test_penalty (h : ∀ n, Source v (p.μ n)) (B : Pool p v) :
    Test B (penalty S) := by
  constructor
  · refine .of_forall fun n => .of_forall fun b => ⟨?_, ?_⟩
    · exact (SampleLogBounded.const 1).sub ((SampleLogBounded.const 1).indicator _)
    · intro x
      by_cases hx : x ∈ S.good (p.t n b)
      · rw [penalty, Set.indicator_of_mem hx, sub_self]
      · rw [penalty, Set.indicator_of_notMem hx, sub_zero]
        exact zero_le_one
  · refine ⟨1, .of_forall fun n => ?_⟩
    have hδ := div_pos (mul_pos zero_lt_one (pow_pos (p.h_pos n) 3)) (p.K_pos n)
    have ht : Tendsto (p.t n) cloud (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨p.t_small n, .of_forall (p.t_pos n)⟩
    filter_upwards [ht.eventually (S.mass (h n) hδ)] with b hb
    unfold penalty
    rw [mean_sub, JointMean.const]
    exact sub_le_comm.mp (hb _)

lemma passed_penalty {n} (xs : Collection p v n) (pass : Pass (penalty S) xs) (s : p.P) :
    ∀ᶠ b in cloud, (xs s b : Sample _ _) ∈ S.good (p.t n b) := by
  filter_upwards [pass s] with b hb
  by_contra h
  rw [penalty, Set.indicator_of_notMem h, sub_zero] at hb
  exact hb.not_ge (div_le_self zero_le_one (one_le_pow₀ (p.one_lt_h n).le))

lemma select [VolumeComparison.DeviationBound] (ht : v.Tight) (hc : PeriodRelations.Score.Conic v)
    (hsel : Select) (h : ∀ n, Source v (p.μ n)) :
    ∃ f : SelectedScales p, f.Focus ∧ ModeTests.Matched f ∧ ∀ i s, Ready (f.env i s) := by
  obtain ⟨S⟩ := hsel v ht hc
  let B : Pool p v := fun n b => (h n _ (p.t_pos _ _)).some
  obtain ⟨W, hW⟩ := winners (test_penalty S h B)
  exact ⟨W.foam, W.focus, W.matched ht hc, fun i s =>
    S.ready _ rfl (fun b => (W.xs i s b).val) (fun _ => rfl) (passed_penalty _ _ (hW i) s)⟩

end

/-! ## Equipping motors -/

open Presentation Circuit

section

variable [Presentation.Sound] [HasCellAction] [Stabilize.{1,1}] [Disk.HasSystem]
variable {ι : Type} {W : Env ι} [Disk.AtHeat W]

lemma tight_fix (T : PlaceSystem W) : Leakage.TightFix T.motor where
  run_tight g hf _ := T.rigidity g hf

lemma equipped [Presentation.HasInterchange] (mp : ExteriorCost.MidpointBound) (T : PlaceSystem W) :
    Nonempty T.motor.Kit := by
  let : T.motor.Buffered := T.buffered
  obtain ⟨P, hP⟩ := T.exists_rowMaps
  exact ⟨{
    gauge := T.motor_gauge
    tightFix := tight_fix T
    unitCtrl := T.motor_unitCtrl
    dialLaw := T.motor_dialLaw
    flame := T.motor_flame mp
    pal := P
    tailed := hP
  }⟩

end

/-! ## Assembling -/

open Pairing

theorem of_estimates :
    Presentation.Sound → Presentation.HasInterchange → HasCellAction → Stabilize.{1,1} → Disk.HasSystem →
    ExteriorCost.MidpointBound → VolumeComparison.DeviationBound → Select → Places.HasConicProfile → ClosedPairs.Universal →
    CalibrationExists := by
  intro _ _ _ _ _ mp _ hsel heat hu
  obtain ⟨v, ht, hc, adj⟩ := heat
  refine ⟨Source v, adj, ?_⟩
  intro p h
  obtain ⟨f, hf, hm, r⟩ := select ht hc hsel h
  let T : ∀ i s, PlaceSystem (f.env i s) := fun i s =>
    Classical.choice (show Nonempty _ from r i s)
  exact ⟨f, canonical f T, hf, fun i s => equipped mp (T i s), hu p f hf hm T⟩

end OAI.NumberTheory.Transcendence.Schanuel.Calibration.CalibrationExists

end

-- OAI.NumberTheory.Transcendence.Schanuel.BackwardExtension.Restriction
section

/-!
# Restriction to high bits

Split the width into a low and a high part. If the low part vanishes, restriction
preserves the directed distance and reflects normality on the initial interval.
-/

noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth
open scoped Alphabet

namespace BackwardExtension

open Register Growth.LimitState

variable {ι α : Type}

structure BitSplit (M : DigitScale ι) where
  L : ι → ℕ
  le_N : L ≤ M.N
  short : M.eval (fun i => (L i : ℝ)) ≤ 3

namespace BitSplit

variable {M : DigitScale ι} (C : BitSplit M)

def high := C.L + M.N

def low := M.N - C.L

lemma width_eq : M.width = C.low + C.high := by
  rw [low,high,← add_assoc]
  ext i; simp only [Pi.sub_apply,Pi.add_apply,DigitScale.width,Nat.sub_add_cancel (C.le_N i)]

lemma high_le : C.high ≤ M.width := by rw [C.width_eq]; exact le_add_self

lemma N_le : M.N ≤ C.high := le_add_self

lemma L_le : C.L ≤ C.high := le_self_add

lemma low_le : C.low ≤ M.width := by rw [C.width_eq]; exact le_self_add

lemma finite (α : Type) [Finite α] :
    ∃ c : ℝ, M.mass (fun i => ComplexDigits (C.L i) α) ≤ algebraMap ℝ _ c := by
  rw [bus_mass]
  refine ⟨Nat.card α * (2 * Real.log 2) * 3,?_⟩
  rw [map_mul _ _ 3,map_ofNat _ 3]
  apply mul_le_mul_of_nonneg_left C.short
  simpa only [map_zero] using (algebraMap_strictMono (RealGerm M.U)).monotone
    (show 0 ≤ Nat.card α * (2 * Real.log 2) by positivity)

variable [StateSpace.Facts] [Finite α]

/-- Interval above marker whose low grade is still cold. -/
structure Cold (j : FullRegister M α) : Prop where
  band : j.Band 0 1
  marker_le : FullRegister.marker M α ≤ j
  lowBits_eq : lowBits C.low j = anchor _ _ 0

lemma Cold.gain {j : FullRegister M α} (h : C.Cold j) :
    (highBits C.high j).length - (highBits C.high (anchor _ _ 0 : FullRegister M α)).length =
      j.length - (anchor _ _ 0 : FullRegister M α).length := by
  rw [length_sub_highBits_iff C.width_eq h.band.lower,h.lowBits_eq,lowBits_anchor C.low_le]

variable [DigitScale.Facts]

lemma marker_high :
    highBits C.high (FullRegister.marker M α) = step _ _ _ C.L := by
  rw [FullRegister.marker, highBits_step C.high_le]
  congr 1
  ext i; simp only [high, Pi.sub_apply, Pi.add_apply,DigitScale.width]
  have : C.L i ≤ M.N i := C.le_N i
  omega

lemma split_marker_high :
    relabel (bitsChart α (show C.high = C.L + M.N from rfl))
      (highBits C.high (FullRegister.marker M α)) =
      pack (anchor _ _ 0) (anchor _ _ 1) := by
  rw [marker_high]
  exact step_split ..

lemma high_marker_normal :
    Normal (anchor _ _ 1) (highBits C.high (FullRegister.marker M α)) := by
  rw [marker_high]
  have e : C.high = C.L + M.N := rfl
  obtain ⟨_,hc⟩ := C.finite α
  apply normal_reflect
    (normal_of_mass (lowBits C.L _) (lowBits C.L _) hc) _ _
    (fun _ _ => by rw [←lowBits_shift C.L_le]; exact D_lowBits C.L_le _ _)
    (fun _ _ => by rw [←lowBits_shift C.L_le]; exact D_lowBits C.L_le _ _)
  · apply Eq.ge
    rw [Signs.low_high_iff e (band_step ..).upper,
      highBits_above e (band_step ..) le_rfl, highBits_anchor C.N_le]
  · rw [LimitState.le_def.mp (band_step ..).upper]
    exact D_nonneg ..

lemma Cold.here {j : FullRegister M α} (h : C.Cold j) :
    Here (FullRegister.marker M α) j := by
  refine ⟨h.band, ?_⟩
  have m := (FullRegister.band_marker M α).lower
  exact normal_reflect
    ((C.high_marker_normal).symm.middle (highBits_mono C.high_le h.marker_le)
      (h.band.highBits C.high_le).upper)
    ((intervalContraction_highBits C.high_le).D_eq (h.gain C) ⟨m,h.marker_le⟩ ⟨h.band.lower,le_rfl⟩).ge
    ((intervalContraction_highBits C.high_le).D_eq (h.gain C) ⟨h.band.lower,le_rfl⟩ ⟨m,h.marker_le⟩).ge
    (fun _ _ => by rw [← highBits_shift C.high_le]; exact D_highBits C.high_le _ _)
    (fun _ _ => by rw [← highBits_shift C.high_le]; exact D_highBits C.high_le _ _)

end BitSplit

open Signs

lemma starts_resolved [StateSpace.Facts] [DigitScale.Facts] {M : DigitScale ι} [Finite α]
    {x : FullRegister M α} (hx : x.Band 0 1) (h : FullRegister.marker M α ≤ x) :
    Resolved (FullRegister.marker M α) x := by
  refine ⟨0, ?_⟩
  have e : M.width = M.N+M.N := rfl
  have w : M.width = cut M 0 + M.N := by
    ext; simp only [cut,DigitScale.width,Pi.add_apply,zero_mul,Nat.ceil_zero,add_zero,
      min_eq_right (Nat.le_add_right _ _)]
  exact (low_high_iff w h).mpr ((highBits_above e (FullRegister.band_marker ..) le_rfl).trans
    (highBits_above e hx h).symm)

end BackwardExtension
end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.BackwardExtension.Projection
section

/-!
# Comparing return projections

On pairs of normal states, the return defines a nonexpansive projection. Restriction to
the high bits compares this projection with the projection on the restricted states.
-/

noncomputable section

open OAI.Analysis OAI.Analysis.DirectedMetric

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth
open scoped Alphabet

namespace BackwardExtension

open Return Register Growth.LimitState

variable {ι α : Type} [StateSpace.Facts] [Finite α]
variable {M : DigitScale ι} {s : RotationTree ι GaussianGL → Prop} {n : ι → ℕ}

section packet
variable {B : ScaledFamily ι} {a : Register B n α}

def packet (u : NormalState a × NormalState a) := pair u.1.node u.2.node

lemma packet_here (u : NormalState a × NormalState a) : Here (pair a a) (packet u) :=
  u.1.here.pair u.2.here

lemma packet_pairDefect (u v : NormalState a × NormalState a) :
    algebraMap ℝ _ ((NormalState.orderedDistance a).pairDefect u v) = D (packet u) (packet v) := by
  rw [packet,packet,OrderedDistance.pairDefect,map_add,NormalState.orderedDistance_D_real,NormalState.orderedDistance_D_real,D_pair]

lemma packet_le {u v : NormalState a × NormalState a} : packet u ≤ packet v ↔ u ≤ v := pair_le_pair

lemma packet_inj : Function.Injective (packet (a := a)) := fun _ _ eq =>
  le_antisymm (packet_le.mp eq.le) (packet_le.mp eq.ge)

end packet

/-- A projection base which splits over two copies of the normal state space. -/
structure ProjectionBase (s : RotationTree ι GaussianGL → Prop) (a : Register M.toScaledFamily n α) where
  base : Register M.toScaledFamily n (α⊕α)
  seat : Seat s base
  split : ∃ x y : Register M.toScaledFamily n α, pair x y = base
  normal : Normal base (pair a a)
  charged : Charged s

namespace ProjectionBase

def hot (hs : Charged s) :
    ProjectionBase s (anchor M.toScaledFamily _ 1 : Register _ n α) where
  base := anchor _ _ 1
  seat := seat_hot _
  split := ⟨_,_,pair_anchor _⟩
  normal := by rw [pair_anchor]; exact Normal.refl _
  charged := hs

variable {a : Register M.toScaledFamily n α} (b : ProjectionBase s a)

lemma here (u : NormalState a × NormalState a) : Here b.base (packet u) :=
  ⟨(packet_here u).band,b.normal.trans (packet_here u).normal⟩

def fitted (u : NormalState a × NormalState a) :=
  fit s b.base u.1.node u.2.node

variable [Return.Facts]

lemma pair_fitted (u : NormalState a × NormalState a) :
    pair (b.fitted u).1 (b.fitted u).2 = press s b.base (packet u) :=
  (projectionLaws M).pair_fit b.charged b.seat b.split (b.here u)

lemma fitted_here (u : NormalState a × NormalState a) :
    Here a (b.fitted u).1 ∧ Here a (b.fitted u).2 := by
  rw [← here_pair,pair_fitted]
  have h := (projectionLaws M).here_press b.seat (b.here u)
  exact ⟨h.band,b.normal.symm.trans h.normal⟩

def projectPair (u : NormalState a × NormalState a) : NormalState a × NormalState a :=
  (⟨_,(b.fitted_here u).1⟩,⟨_,(b.fitted_here u).2⟩)

lemma packet_projectPair (u : NormalState a × NormalState a) :
    packet (b.projectPair u) = press s b.base (packet u) :=
  b.pair_fitted u

def projection : PairProjection (NormalState.orderedDistance a) where
  run := b.projectPair
  idem u := by
    apply packet_inj
    rw [packet_projectPair,packet_projectPair]
    exact press_idem M b.seat (b.here u)
  nonexp u v := by
    rw [← (algebraMap_strictMono (RealGerm M.U)).le_iff_le, packet_pairDefect, packet_pairDefect,
      packet_projectPair, packet_projectPair]
    exact (projectionLaws M).D_press b.seat (b.here u) (b.here v)

lemma packet_run (u : NormalState a × NormalState a) :
    packet (b.projection.run u) = press s b.base (packet u) :=
  b.pair_fitted u

lemma fixed_iff {u : NormalState a × NormalState a} :
    b.projection.run u = u ↔ MetricFixed s (packet u) := by
  rw [← packet_inj.eq_iff,packet_run]
  exact press_eq_iff M b.seat (b.here u)

end ProjectionBase

abbrev HighState (M : DigitScale ι) (n : ι → ℕ) (α : Type) [Finite α] :=
  NormalState (anchor M.toScaledFamily _ 1 : Register _ n α)

abbrev MarkerState (M : DigitScale ι) (α : Type) [Finite α] :=
  NormalState (FullRegister.marker M α)

namespace BitSplit

variable (C : BitSplit M) [DigitScale.Facts]

def κ (x : MarkerState M α) : HighState M C.high α :=
  ⟨highBits C.high x.node, x.band.highBits C.high_le,
    C.high_marker_normal.trans (x.normal.highBits C.high_le)⟩

lemma packet_κ (u : MarkerState M α × MarkerState M α) :
    packet (Prod.map C.κ C.κ u) = highBits C.high (packet u) :=
  (highBits_pair C.high_le ..).symm

lemma D_κ (x y : MarkerState M α) :
    (NormalState.orderedDistance _).D (C.κ x) (C.κ y) ≤ (NormalState.orderedDistance _).D x y := by
  rw [← (algebraMap_strictMono (RealGerm M.U)).le_iff_le,
    NormalState.orderedDistance_D_real, NormalState.orderedDistance_D_real]
  exact D_highBits C.high_le ..

variable {C}

def Cold.top {j : FullRegister M α} (h : C.Cold j) : MarkerState M α := ⟨j,h.here C⟩

lemma Cold.exact_κ {j : FullRegister M α} (h : C.Cold j)
    {x y : MarkerState M α} (hx : x ≤ h.top) (hy : y ≤ h.top) :
    (NormalState.orderedDistance _).D (C.κ x) (C.κ y) = (NormalState.orderedDistance _).D x y := by
  rw [← (algebraMap_strictMono (RealGerm M.U)).injective.eq_iff,
    NormalState.orderedDistance_D_real, NormalState.orderedDistance_D_real]
  exact (intervalContraction_highBits C.high_le).D_eq (h.gain C) ⟨x.band.lower,hx⟩ ⟨y.band.lower,hy⟩

lemma Cold.inf_κ {j : FullRegister M α} (h : C.Cold j)
    {x y : MarkerState M α} (hx : x ≤ h.top) (hy : y ≤ h.top) :
    C.κ (x ⊓ y) = C.κ x ⊓ C.κ y :=
  NormalState.ext ((intervalContraction_highBits C.high_le).inf (h.gain C)
    ⟨x.band.lower,hx⟩ ⟨y.band.lower,hy⟩)

variable (C)

lemma compare_κ [Return.Facts] (b : ProjectionBase s (FullRegister.marker M α)) (u : MarkerState M α × MarkerState M α) :
    Prod.map C.κ C.κ (b.projection.run u) ≤
      (ProjectionBase.hot b.charged).projection.run (Prod.map C.κ C.κ u) := by
  rw [← packet_le,packet_κ,ProjectionBase.packet_run,ProjectionBase.packet_run,packet_κ]
  refine (projectionLaws M).highBits_press C.high_le b.seat (seat_hot _) ?_ (b.here u)
  refine Normal.trans ?_ (b.normal.symm.highBits C.high_le)
  change Normal (anchor _ _ 1) _
  rw [highBits_pair C.high_le, ← pair_anchor]
  exact C.high_marker_normal.pair C.high_marker_normal

end BitSplit

open Filter Topology

lemma NormalState.sqLim {B : ScaledFamily ι} {a : Register B n α} {u : ℕ → NormalState a} {v}
    (h : Tendsto u atTop (𝓝 v)) :
    SqLim (fun i => (u i).node) v.node :=
  .of_D (fun _ => NormalState.band _) v.band (NormalState.tendsto.mp h)

/-! ## Projection at the initial pair -/

namespace Seed

variable [Microstates.Ready]
variable {L : ι → ℕ} {a b : FullRegister M Unit} (h : Seed L a b)

def bitSplit : BitSplit M where
  L := L
  short := h.short
  le_N := h.le_N

def eligible : RotationTree ι GaussianGL → Prop :=
  Eligible M h.bitSplit.high (pair a b)

include h

lemma geA : FullRegister.marker M Unit ≤ a := h.meet ▸ inf_le_right
lemma geB : FullRegister.marker M Unit ≤ b := h.meet ▸ inf_le_left

lemma fits' : EllipticReturn.Fits M.U h.eligible := h.fits

lemma fast : MetricFixed h.eligible (pair a b) := fast_seed M h.bitSplit.high _

lemma fast_high :
    MetricFixed h.eligible (pair (highBits h.bitSplit.high a) (highBits h.bitSplit.high b)) :=
  highBits_pair h.bitSplit.high_le a b ▸ fast_seed_high M h.bitSplit.high (pair a b)

lemma charged : Charged h.eligible :=
  charged_eligible h.bitSplit.high_le (imaginaryInvariant_maxwell h.maxwellA) (imaginaryInvariant_maxwell h.maxwellB)

lemma modest : Modest M h.eligible := modest_eligible M h.bitSplit.high _

variable [DigitScale.Facts]

lemma cold : h.bitSplit.Cold (b ⊔ a) :=
  ⟨h.tightB.band.sup h.tightA.band,h.geB.trans le_sup_left,h.low⟩

lemma custA : RegisterBounds a where
  tight := h.tightA
  maxwell := h.maxwellA
  liftable := h.liftableA
  here := ⟨h.tightA.band,(h.cold.here h.bitSplit).normal.middle h.geA le_sup_right⟩

lemma custB : RegisterBounds b where
  tight := h.tightB
  maxwell := h.maxwellB
  liftable := h.liftableB
  here := ⟨h.tightB.band,(h.cold.here h.bitSplit).normal.middle h.geB le_sup_left⟩

def projectionBase : ProjectionBase h.eligible (FullRegister.marker M Unit) where
  base := pair a b
  seat := ⟨(h.custA.here.pair h.custB.here).band,h.fast⟩
  split := ⟨_,_,rfl⟩
  normal := (h.custA.here.pair h.custB.here).normal.symm
  charged := h.charged

variable [Return.Facts] [Return.BoundsStable]

def comparison : ProjectionComparison h.projectionBase.projection
    (ProjectionBase.hot (M := M) (n := h.bitSplit.high) (α := Unit) h.charged).projection where
  κ := h.bitSplit.κ
  nonexp := h.bitSplit.D_κ
  compare := h.bitSplit.compare_κ h.projectionBase
  top := h.cold.top
  exact_below := h.cold.exact_κ
  inf_below := h.cold.inf_κ
  keep x := RegisterBounds x.node
  keep_inf hx hy := hx.inf hy
  stop {q m} hq hm := by
    obtain ⟨t,hq,keep,maps,closed⟩ := regBounds_stop h.charged h.modest h.fast h.custA h.custB hq hm
    refine ⟨NormalState.node ⁻¹' t,hq, fun _ hx => keep _ hx,?_,fun _ hx => maps _ hx⟩
    rw [← isSeqClosed_iff_isClosed]
    intro x y hx hy
    exact closed _ _ hx y.here (NormalState.sqLim hy)

end Seed
end BackwardExtension
end OAI.NumberTheory.Transcendence.Schanuel

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Signs.Vertical
section

/-!
# Vertical propagation

We have a square of plates on the full bus, each row an edge for
which highBits is exact. Columns are fast, and after highBits admissiblePair.
Then activity and positivity propagate from the second row to
the first.

For the shear move the high bits in the two rows are again
admissiblePair. Displacement agreement transfers activity. For positivity
use the EllipticTest disk lemma to compare a disk on the second
component to a prescribed one on the first.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Signs

open Register MovingFlags Growth LimitState Filter
open scoped Alphabet

variable {ι : Type}
variable [StateSpace.Facts] [DigitScale.Facts] {M : DigitScale ι}

open Return Schanuel.BackwardExtension

/-- Hypotheses on a horizontal edge for vertical propagation. -/
structure Edge (m : ι → ℕ) (a x : FullRegister M Unit) : Prop where
  lower : FullRegister.Tight a
  upper : FullRegister.Tight x
  base : Maxwell M a
  peak : Maxwell M x
  le : a ≤ x
  keeps :
    length (highBits m x) - length (highBits m a) = length x - length a

variable {m : ι → ℕ} {a b x y : FullRegister M Unit}

namespace Edge

theorem between (e : Edge m a x) {z : (UltraGerm M.U ℂ)} (hz : M.K.log.Sub z) :
    graph a x z ∈ Set.Icc (pair a a) (pair x x) :=
  graph_between e.lower.band e.upper.band e.base e.peak e.le hz

omit [DigitScale.Facts] in
theorem keeps_pair (e : Edge m a x) (hm : m ≤ M.width) :
    length (highBits m (pair x x)) - length (highBits m (pair a a)) =
      length (pair x x) - length (pair a a) := by
  rw [highBits_pair hm, highBits_pair hm]
  simp only [length_pair]
  linear_combination 2 * e.keeps

theorem high_displacement (e : Edge m a x) (hm : m ≤ M.width)
    {z : (UltraGerm M.U ℂ)} (hz : M.K.log.Sub z) :
    D (highBits m (graph a x z)) (highBits m (graph a x 0)) = active a x z := by
  refine ((discContraction_highBits hm).D_eq (e.keeps_pair hm)
    (e.between hz) (e.between M.K.log.good_zero)).trans ?_
  rw [graph_zero e.lower.band e.upper.band, D_graph_pair e.lower.band e.upper.band hz]

end Edge

section

variable [∀ i, (M.arena i).Buffered] {s : RotationTree ι GaussianGL → Prop}

/-- Hypotheses on two rows. High oil only needed at left endpoint. -/
structure Square (s : RotationTree ι GaussianGL → Prop) (m : ι → ℕ)
    (a x b y : FullRegister M Unit) : Prop where
  first : Edge m a x
  second : Edge m b y
  fast_left : MetricFixed s (pair a b)
  fast_right : MetricFixed s (pair x y)
  admissiblePair : AdmissiblePair s (highBits m a) (highBits m b)

namespace Square

variable (g : Square s m a x b y)
variable [Return.Facts] (hs : Modest M s)

include g hs in
theorem graph_fast {z : (UltraGerm M.U ℂ)} (hz : M.K.log.Sub z) :
    MetricFixed s (pair (graph a x z) (graph b y z)) :=
  (stage M).fast_push hs (gl_rise hz)
    (FullRegister.padded_pair.mpr ⟨g.first.lower.padded, g.first.upper.padded⟩)
    (FullRegister.padded_pair.mpr ⟨g.second.lower.padded, g.second.upper.padded⟩)
    ((projectionLaws M).fast_pair g.fast_left g.fast_right)

variable (hm : m ≤ M.width)

omit [DigitScale.Facts] in
include g hm in
theorem pair_admissiblePair : AdmissiblePair s (highBits m (pair a a)) (highBits m (pair b b)) := by
  rw [highBits_pair hm, highBits_pair hm]
  exact g.admissiblePair.pair g.admissiblePair

include hs hm g in
/-- Horizontal GL makes the pair fast. Hence at high bits it is firm, hence admissiblePair. -/
theorem high_oiled {z : (UltraGerm M.U ℂ)} (hz : M.K.log.Sub z) :
    AdmissiblePair s (highBits m (graph a x z)) (highBits m (graph b y z)) := by
  have base := g.pair_admissiblePair hm
  have l₁ := highBits_mono hm (g.first.between hz).1
  have l₂ := highBits_mono hm (g.second.between hz).1
  have b₁ := band_graph g.first.lower.band g.first.upper.band z
  have b₂ := band_graph g.second.lower.band g.second.upper.band z
  exact base.above hm (g.graph_fast hs hz) b₁ b₂ l₁ l₂

include hs hm g in
/-- Vertical propagation of activity. -/
theorem active_eq (bal : Balance M s) {z : (UltraGerm M.U ℂ)} (hz : M.K.log.Sub z) :
    active a x z = active b y z := by
  rw [← g.first.high_displacement hm hz, ← g.second.high_displacement hm hz]
  exact bal.match_D (g.high_oiled hs hm hz) (g.high_oiled hs hm M.K.log.good_zero)

end Square

section
variable (hc : Charged s) (hl : Lit M) (hf : EllipticReturn.Fits M.U s)

omit [DigitScale.Facts] in
include hc hl hf in
/-- Across an admissiblePair relation, a hasContinuousRep family above a admissibleState point makes
a disc if its partner family does. -/
theorem disc_vertical {α : Type} [Finite α]
    {u v : (ι → ClosedUnitDisc) → Register M.toScaledFamily m α}
    (hu : HasContinuousRep u) (hv : Disc v)
    (h : ∀ z, AdmissiblePair s (u z) (v z))
    {l : Register M.toScaledFamily m α} (base : AdmissibleState l) (hb : ∀ z, l ≤ u z) :
    Disc u := by
  have d := hu.disc_discExtension
  refine d.congr fun z => ?_
  have b := d.lower_of_rim (fun ζ => (hb _).trans_eq (hu.discExtension_rim ζ).symm) z
  have s₁ : EllipticTest s (discExtension u z) (v z) := by
    apply EllipticTest.disc d hv
    · intro ζ
      rw [hu.discExtension_rim]
      exact (h _).fast
    · intro ζ
      rw [hu.discExtension_rim]
      exact (h _).left.finance
    · exact fun ζ => (h _).right.finance
  have s₂ := EllipticTest.of_fast (h z).fast (h z).left.finance (h z).right.finance
  have right := (h z).right.here
  exact (s₁.inj s₂ hc hl hf (base.above b (d.band z).upper).here right (h z).left.here right).mpr rfl

end

namespace Square

variable (g : Square s m a x b y) [Return.Facts] (hs : Modest M s) (hm : m ≤ M.width)
variable (hc : Charged s) (hl : Lit M) (hf : EllipticReturn.Fits M.U s)
include hc hl hf g hs hm

theorem disc {z : (ι → ClosedUnitDisc) → (UltraGerm M.U ℂ)}
    (hz : ∀ w, M.K.log.Sub (z w))
    (u : HasContinuousRep (fun w => graph a x (z w)))
    (v : Disc (fun w => graph b y (z w))) :
    Disc (fun w => graph a x (z w)) := by
  apply ((discContraction_highBits hm).disc_iff (g.first.keeps_pair hm) u (fun w => g.first.between (hz w))).mp
  exact disc_vertical hc hl hf (u.highBits hm)
    ((discContraction_highBits hm).disc (g.second.keeps_pair hm) v (fun w => g.second.between (hz w)))
    (fun w => g.high_oiled hs hm (hz w)) (g.pair_admissiblePair hm).left
    (fun w => highBits_mono hm (g.first.between (hz w)).1)

/-- Vertical propagation of positive sign. -/
theorem pos (p : Pos b y) : Pos a x := by
  intro f hd hw
  exact g.disc hs hm hc hl hf (small_slope M hw)
    (clouded_graph g.first.lower.band g.first.upper.band f (fun i => (hd i).continuousOn_ball))
    (p f hd hw)

/-- Vertical propagation of negative sign. -/
theorem minus (p : Minus b y) : Minus a x := by
  intro f hd hw
  exact g.disc hs hm hc hl hf (small_star_slope M hw)
    (clouded_graph g.first.lower.band g.first.upper.band (fun i z => star (f i z))
      (fun i => (hd i).continuousOn_ball.star)) (p f hd hw)

end Square

end

end OAI.NumberTheory.Transcendence.Schanuel.Signs

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.BackwardExtension.Existence
section

/-!
# Existence of a descending sequence

The diamond identity relates positive and conjugate steps. Backward extension and
vertical propagation give a sequence preserving activity and resolution at every step.
-/

noncomputable section

open OAI.Analysis OAI.Analysis.DirectedMetric

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth
open scoped Alphabet

/-! ## Backward extension on the high bits

Joint projection and elliptic calibration define fixed edges. Equality of the directed
distances is needed only on these edges. -/

namespace BackwardExtension

open Growth.LimitState Register Return Filter Topology

variable {ι α : Type} [StateSpace.Facts] [Finite α]
variable {M : DigitScale ι} [∀ i, (M.arena i).Buffered]
variable {n : ι → ℕ} {s : RotationTree ι GaussianGL → Prop}

lemma AdmissiblePair.ellipticTest {x y : Register M.toScaledFamily n α} (h : AdmissiblePair s x y) :
    EllipticTest s x y :=
  .of_fast h.fast h.left.finance h.right.finance

lemma balance (hc : Charged s) (hl : Lit M) (hf : EllipticReturn.Fits M.U s) :
    Balance M s := by
  intro n α _ x y h
  exact h.ellipticTest.norm hc hl hf h.left.here h.right.here

lemma AdmissibleState.tendsto {x : ℕ → HighState M n α} {y}
    (hx : ∀ i, AdmissibleState (x i).node) (h : Tendsto x atTop (𝓝 y)) :
    AdmissibleState y.node :=
  ⟨y.here, finance_of_sqLim (.const _) (NormalState.sqLim h) (fun i => (hx i).finance)⟩

section
variable [Return.Facts]

lemma admissiblePair_run (hc : Charged s) {x y : HighState M n α} (hx : AdmissibleState x.node) (hy : AdmissibleState y.node) :
    let z := (ProjectionBase.hot hc).projection.run (x, y)
    AdmissiblePair s z.1.node z.2.node := by
  intro z
  have hs : AdmissibleState (pair z.1.node z.2.node) := by
    change AdmissibleState (packet z)
    rw [show z = _ from rfl, ProjectionBase.packet_run]
    exact ⟨(projectionLaws M).here_press (seat_hot _) (hx.pair hy).here,
      finance_hot_press M (hx.pair hy).here (hx.pair hy).finance⟩
  obtain ⟨h₁, h₂⟩ := admissibleState_pair.mp hs
  exact ⟨h₁, h₂, (ProjectionBase.hot hc).fixed_iff.mp ((ProjectionBase.hot hc).projection.idem _)⟩

def fixedEdges (hc : Charged s) (hl : Lit M) (hf : EllipticReturn.Fits M.U s) :
    FixedEdges (ProjectionBase.hot (M := M) (n := n) (α := α) hc).projection where
  edge x := AdmissiblePair s x.1.node x.2.node
  fixed hx := (ProjectionBase.hot hc).fixed_iff.mpr hx.fast
  edge_inf hx hy := hx.inf hy
  edge_above {x y} hx le hy :=
    ⟨hx.left.above le.1 y.1.band.upper, hx.right.above le.2 y.2.band.upper,
      (ProjectionBase.hot hc).fixed_iff.mp hy⟩
  balance hx hy := by
    rw [← (algebraMap_strictMono (RealGerm M.U)).injective.eq_iff,
      NormalState.orderedDistance_D_real, NormalState.orderedDistance_D_real]
    exact Balance.match_D (balance hc hl hf) hx hy
  cal := {x | AdmissibleState x.1.node ∧ AdmissibleState x.2.node ∧ EllipticTest s x.1.node x.2.node}
  closed := by
    rw [← isSeqClosed_iff_isClosed]
    intro x y hx h
    rw [nhds_prod_eq] at h
    exact ⟨AdmissibleState.tendsto (fun i => (hx i).1) h.fst, AdmissibleState.tendsto (fun i => (hx i).2.1) h.snd,
      EllipticTest.lim (fun i => (hx i).2.2) (NormalState.sqLim h.fst) (NormalState.sqLim h.snd)⟩
  calibrated h := ⟨h.left, h.right, h.ellipticTest⟩
  inj {x y} hx hy eq := NormalState.ext <| (hx.2.2.inj hy.2.2 hc hl hf
    x.1.here x.2.here y.1.here y.2.here).mpr (congrArg NormalState.node eq)
  swing {x y} hx hy :=
    let p := admissiblePair_run hc hx.1 hy.left
    let q := admissiblePair_run hc hx.2.1 hy.right
    let z := hx.2.2.ladder hy.ellipticTest hc x.1.here x.2.here y.1.here y.2.here
    ⟨p, q, ⟨p.left, q.left, z.1⟩, p.right, q.right, z.2⟩

end

variable [DigitScale.Facts]

lemma BitSplit.admissibleState_marker (C : BitSplit M) :
    AdmissibleState (highBits C.high (FullRegister.marker M α)) := by
  refine ⟨⟨(FullRegister.band_marker M α).highBits C.high_le, C.high_marker_normal⟩, ?_⟩
  have e := qIso_bitsChart M α (show C.high = C.L+M.N from rfl)
  rw [← finance_relabel_iff e, C.split_marker_high, relabel_anchor e,
    ← pack_anchor, finance_pack_iff]
  exact ⟨finance_of_mass (C.finite α) _ _, .refl _⟩

namespace Seed

variable [Microstates.Ready]
variable {L : ι → ℕ} {a b : FullRegister M Unit} (h : Seed L a b)

/-- The full edge relation. -/
structure FixedPair (x y : FullRegister M Unit) : Prop where
  left : RegisterBounds x
  right : RegisterBounds y
  cold : x ≤ b ⊔ a
  cold' : y ≤ b ⊔ a
  fast : MetricFixed h.eligible (pair x y)
  high : AdmissiblePair h.eligible (highBits h.bitSplit.high x) (highBits h.bitSplit.high y)

lemma fixedPair : h.FixedPair a b where
  left := h.custA
  right := h.custB
  cold := le_sup_right
  cold' := le_sup_left
  fast := h.fast
  high :=
    ⟨h.bitSplit.admissibleState_marker.above (highBits_mono h.bitSplit.high_le h.geA)
        (h.custA.band.highBits h.bitSplit.high_le).upper,
      h.bitSplit.admissibleState_marker.above (highBits_mono h.bitSplit.high_le h.geB)
        (h.custB.band.highBits h.bitSplit.high_le).upper,
      h.fast_high⟩

variable (hl : Lit M) [Return.Facts] [BoundsStable]

lemma fixedPair_iff (x y : MarkerState M Unit) :
    h.FixedPair x.node y.node ↔
      h.comparison.AdmissibleEdge (fixedEdges h.charged hl h.fits') (x, y) :=
  let e := h.projectionBase.fixed_iff (u := (x, y))
  ⟨fun l => ⟨⟨l.cold, l.cold'⟩, l.left, l.right, e.mpr l.fast, l.high⟩,
    fun l => ⟨l.first, l.second, l.le.1, l.le.2, e.mp l.fixed, l.high⟩⟩

variable {h}
include hl

lemma FixedPair.next {x y} (l : h.FixedPair x y) :
    ∃ z ≤ x, h.FixedPair z (x ⊓ y) := by
  have : CAT.UL.Free M.U := ⟨M.N, M.N_tendsto⟩
  obtain ⟨z, zx, l'⟩ := ProjectionComparison.meet ((h.fixedPair_iff hl ⟨_, l.left.here⟩ ⟨_, l.right.here⟩).mp l)
  exact ⟨z.node, zx, (h.fixedPair_iff ..).mpr l'⟩

end Seed
end BackwardExtension

/-! ## Signs and ascent -/

namespace BackwardExtension

open Growth.LimitState Register FullRegister Return Signs

variable {ι : Type} [StateSpace.Facts] {M : DigitScale ι}

structure StepBounds (x : FullRegister M Unit) : Prop where
  tight : Tight x
  maxwell : Maxwell M x

/-- Positive step, measured against the seed step μ → b. -/
structure PositiveStep (b x y : FullRegister M Unit) : Prop where
  lower : StepBounds x
  upper : StepBounds y
  le : x ≤ y
  pos : Pos x y
  cost : y.length - x.length = 1
  resolved : Resolved x y
  active_eq {z : MovingFlags.UltraGerm M.U ℂ} : M.K.log.Sub z →
    active x y z = active (marker M Unit) b z

def ConjugateStep (b x y : FullRegister M Unit) : Prop := PositiveStep b (conj x) (conj y)

variable {b x y x' y' : FullRegister M Unit}

lemma stepBounds [Microstates.Ready] (h : RegisterBounds x) : StepBounds x := ⟨h.tight, h.maxwell⟩

lemma ConjugateStep.le (h : ConjugateStep b x y) : x ≤ y :=
  conj_le_conj.mp (PositiveStep.le h)

lemma PositiveStep.across (h : PositiveStep b x y) : ConjugateStep b (conj x) (conj y) := by
  rwa [ConjugateStep, conj_conj, conj_conj]

variable [DigitScale.Facts]

lemma StepBounds.inf (hx : StepBounds x) (hy : StepBounds y) : StepBounds (x ⊓ y) :=
  ⟨hx.tight.inf hy.tight, hx.maxwell.inf hy.maxwell⟩

lemma StepBounds.from_conj (h : StepBounds (conj x)) : StepBounds x := by
  rw [← conj_conj x]
  exact ⟨h.tight.conj, h.maxwell.conj⟩

lemma PositiveStep.swap {t : FullRegister M Unit} (hx : PositiveStep b x t) (hy : ConjugateStep b y t) :
    x ⊔ y = t ∧ PositiveStep b (x ⊓ y) y := by
  have ly := hy.le
  unfold ConjugateStep at hy
  have ry := hy.lower.from_conj
  obtain ⟨eq, res⟩ := corner hx.lower.tight ry.tight hx.upper.tight
    hx.lower.maxwell ry.maxwell hx.upper.maxwell hx.le ly hx.pos
    (by simpa only [conj_conj] using hy.pos.conj)
    hx.resolved (by simpa only [conj_conj] using hy.resolved.conj)
    (by
      refine ⟨1, ?_⟩
      rw [map_one, ← D_conj, D_of_le hy.le, hy.cost])
  exact ⟨eq, {
    lower := hx.lower.inf ry
    upper := ry
    le := inf_le_right
    pos := hx.pos.swap hx.lower.tight.band hx.upper.tight.band ry.tight.band ry.maxwell ly
    cost := by
      have val := valuation x y
      rw [eq] at val
      linarith [hx.cost]
    resolved := res.sub le_rfl inf_le_right ly
    active_eq hz := by
      rw [active_swap hx.lower.tight.band ry.tight.band hx.lower.maxwell ry.maxwell hz, eq]
      exact hx.active_eq hz
  }⟩

lemma diamond (b : FullRegister M Unit) : Diamond (PositiveStep b) (ConjugateStep b) where
  pos h := h.le
  neg h := h.le
  cross hx hy := by
    obtain ⟨eq, u⟩ := hx.swap hy
    refine ⟨eq, u, ?_⟩
    rw [ConjugateStep, inf_comm, conj_inf]
    exact (PositiveStep.swap hy hx.across).2

open Relation

lemma resolved_path (p : ReflTransGen (PositiveStep b) x y) : Resolved x y := by
  induction p with
  | refl => exact .refl _
  | tail p h ih => exact ih.trans h.resolved ((diamond b).close.pos p) h.le

omit [DigitScale.Facts] in
lemma conjugate_path (p : ReflTransGen (PositiveStep b) x y) :
    ReflTransGen (ConjugateStep b) (conj x) (conj y) := by
  induction p with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail h.across

lemma rectangle (p : ReflTransGen (PositiveStep b) x y) (real : conj y = y) :
    x ⊔ conj x = y ∧ Resolved (x ⊓ conj x) y := by
  have q := conjugate_path p
  have r := (resolved_path p).conj
  rw [real] at q r
  obtain ⟨eq, s, _⟩ := (diamond b).close.cross p q
  exact ⟨eq, (resolved_path s).trans r inf_le_right ((diamond b).close.neg q)⟩

variable [Microstates.Ready]

/-- Restrict both endpoints of a step to states satisfying the register bounds. -/
structure BoundedStep (R : FullRegister M Unit → FullRegister M Unit → Prop) (x y : FullRegister M Unit) : Prop where
  lower : RegisterBounds x
  upper : RegisterBounds y
  step : R x y

lemma boundedStep_diamond [BoundsStable] (b : FullRegister M Unit) :
    Diamond (BoundedStep (PositiveStep b)) (BoundedStep (ConjugateStep b)) where
  pos h := h.step.le
  neg h := h.step.le
  cross hx hy :=
    let ⟨e, u, v⟩ := (diamond b).cross hx.step hy.step
    let c := hx.lower.inf hy.lower
    ⟨e, ⟨c, hy.lower, u⟩, c, hx.lower, v⟩

namespace Seed

variable {L : ι → ℕ} {a : FullRegister M Unit} (h : Seed L a b)

include h

omit [DigitScale.Facts] in
lemma base_meet : a ⊓ b = marker M Unit := (inf_comm ..).trans h.meet

lemma start [BoundsStable] :
    BoundedStep (PositiveStep b) (a ⊓ b) b ∧ BoundedStep (ConjugateStep b) (a ⊓ b) a := by
  rw [h.base_meet]
  have c : RegisterBounds (marker M Unit) := h.base_meet ▸ h.custA.inf h.custB
  have r : PositiveStep b (marker M Unit) b :=
    ⟨stepBounds c, stepBounds h.custB, h.geB, h.pos, by rw [h.cost, add_sub_cancel_left],
      starts_resolved h.custB.band h.geB, fun _ => rfl⟩
  have s := r.across
  rw [conj_marker, h.flip] at s
  exact ⟨⟨c, h.custB, r⟩, c, h.custA, s⟩

lemma horizontal (hx : RegisterBounds x) (hy : RegisterBounds y) (l : x ≤ y) (g : y ≤ b ⊔ a) :
    Edge h.bitSplit.high x y where
  lower := hx.tight
  upper := hy.tight
  base := hx.maxwell
  peak := hy.maxwell
  le := l
  keeps := (intervalContraction_highBits h.bitSplit.high_le).length_sub (h.cold.gain h.bitSplit)
    ⟨hy.band.lower, g⟩ ⟨hx.band.lower, l.trans g⟩

variable [∀ i, (M.arena i).Buffered] [Return.Facts] (hl : Lit M)
include hl

lemma positiveStep_of_fixedPair (l : h.FixedPair x y) (u : h.FixedPair x' y') (le : x ≤ x')
    (v : PositiveStep b y y') : PositiveStep b x x' := by
  have bal : Balance M h.eligible := balance h.charged hl h.fits'
  have g : Square h.eligible h.bitSplit.high x x' y y' :=
    ⟨h.horizontal l.left u.left le u.cold, h.horizontal l.right u.right v.le u.cold',
      l.fast, u.fast, l.high⟩
  exact {
    lower := stepBounds l.left
    upper := stepBounds u.left
    le := le
    cost := by
      rw [← g.first.keeps, bal.length u.high, bal.length l.high, g.second.keeps]
      exact v.cost
    resolved := (bal.resolved h.bitSplit.N_le h.bitSplit.high_le l.high u.high le v.le).mpr v.resolved
    pos := g.pos h.modest h.bitSplit.high_le h.charged hl h.fits' v.pos
    active_eq hz := (g.active_eq h.modest h.bitSplit.high_le bal hz).trans (v.active_eq hz)
  }

lemma nonempty_descendingSequence [BoundsStable] : Nonempty (DescendingSequence b) := by
  obtain ⟨p, zero, g⟩ := (boundedStep_diamond b).weave h.FixedPair (fun l => l.next hl)
    (fun l u le v => ⟨l.left, u.left, h.positiveStep_of_fixedPair hl l u le v.step⟩)
    h.fixedPair h.start.2 h.start.1
  rw [h.base_meet] at zero
  have path (j) : ReflTransGen (PositiveStep b) (p j) (p 0) := by
    induction j with
    | zero => exact .refl
    | succ j ih => exact ih.head (g j).step
  have rect (j) := rectangle (path j) (by rw [zero, conj_marker])
  exact ⟨{
    p := p
    zero := zero
    anti := antitone_nat_of_succ_le fun j => (g j).step.le
    tight j := (g j).upper.tight
    maxwell j := (g j).upper.maxwell
    liftable j := (g j).upper.liftable
    pos j := (g j).step.pos
    cost j := (g j).step.cost
    normal j := by rw [zero]; exact (g j).upper.here.normal
    transverse j := (rect j).1
    resolved j := (rect j).2
    active_eq j := (g j).step.active_eq
  }⟩

end Seed
end BackwardExtension

theorem BackwardExtension.SequenceExistence.of_estimates [DigitScale.Facts] [Return.Facts] [Return.BoundsStable] :
    BackwardExtension.SequenceExistence where
  exists_sequence := by
    intro _ _ ι M _ hl L a b h
    exact h.nonempty_descendingSequence hl

end OAI.NumberTheory.Transcendence.Schanuel

end
end
