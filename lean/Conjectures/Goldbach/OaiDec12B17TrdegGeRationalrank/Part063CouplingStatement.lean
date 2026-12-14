import Conjectures.Goldbach.OaiDec12B19Schanuel.Part034VolumeLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part048SumTransfer
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part015ReflectionProof
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part016CalibrationGrid
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part032LaurentCost
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part051ArchimedeanReference

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.CalibrationTolerances
section

/-!
# Tolerances for two-place calibration

At archimedean charge `t`, the p-adic charge is `t * h`, where
`h = K ^ a`. The required p-adic packet mass determines the tolerance
for the common comparison. The one-sided comparison also uses
an adelic tolerance and a supplementary p-adic tolerance.

Each bound holds eventually for any fixed positive error parameter.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.CalibrationProblem

open OAI.NumberTheory.Transcendence.Schanuel
open Filter OAI.NumberTheory.Transcendence.Schanuel.Calibration
open scoped Topology

variable {p : ℕ} [Fact p.Prime] (j : CalibrationProblem p)

def T (n b : ℕ) : ℝ := j.plan.t n b * j.plan.h n

def massFloor (n : ℕ) : ℝ := j.plan.K n ^ (1000 * j.d.a - 1)

def common (ε : ℝ) (n b : ℕ) : ℝ := ε * j.massFloor n / j.T n b

def arc (ε : ℝ) (n b : ℕ) : ℝ := ε / j.plan.t n b

def loc (ε : ℝ) (n b : ℕ) : ℝ := ε / j.T n b

lemma T_pos (n b) : 0 < j.T n b := mul_pos (j.plan.t_pos ..) (j.plan.h_pos _)

lemma t_le_T (n b) : j.plan.t n b ≤ j.T n b :=
  le_mul_of_one_le_right (j.plan.t_pos ..).le (j.plan.one_lt_h _).le

lemma T_small (n) : Tendsto (j.T n) cloud (𝓝 0) := by
  unfold T
  simpa only [zero_mul] using (j.plan.t_small n).mul_const (j.plan.h n)

lemma massFloor_pos (n) : 0 < j.massFloor n :=
  Real.rpow_pos_of_pos (j.plan.K_pos n) _

lemma massFloor_le_one (n) : j.massFloor n ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (j.plan.one_lt_K n).le
    (by linarith only [j.d.a_lt])

/-- Slack in packet mass; recording just a fraction. -/
lemma massFloor_bound (n) : j.plan.h n ^ 6 / j.plan.K n ≤ j.massFloor n := by
  rw [massFloor, Real.rpow_sub (j.plan.K_pos n), Real.rpow_one]
  apply div_le_div_of_nonneg_right _ (j.plan.K_pos n).le
  rw [Plan.h, ← Real.rpow_mul_natCast (j.plan.K_pos n).le, j.plan_a]
  exact Real.rpow_le_rpow_of_exponent_le (j.plan.one_lt_K n).le
    (by push_cast; linarith only [j.d.a_pos])

variable {ε δ : ℝ}

lemma common_le_loc (h : 0 ≤ ε) (n b) : j.common ε n b ≤ j.loc ε n b :=
  div_le_div_of_nonneg_right (mul_le_of_le_one_right h (j.massFloor_le_one n))
    (j.T_pos ..).le

lemma loc_le_arc (h : 0 ≤ ε) (n b) : j.loc ε n b ≤ j.arc ε n b :=
  div_le_div_of_nonneg_left h (j.plan.t_pos ..) (j.t_le_T n b)

lemma common_le_arc (h : 0 ≤ ε) (n b) : j.common ε n b ≤ j.arc ε n b :=
  (j.common_le_loc h n b).trans (j.loc_le_arc h n b)

lemma common_pos (h : 0 < ε) (n b) : 0 < j.common ε n b :=
  div_pos (mul_pos h (j.massFloor_pos n)) (j.T_pos ..)

lemma common_mono (h : ε ≤ δ) (n b) : j.common ε n b ≤ j.common δ n b :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (j.massFloor_pos n).le)
    (j.T_pos ..).le

lemma common_add (ε δ : ℝ) (n b) :
    j.common (ε + δ) n b = j.common ε n b + j.common δ n b :=
  by unfold common; rw [add_mul, add_div]

lemma common_halves (ε : ℝ) (n b) :
    j.common (ε / 2) n b + j.common (ε / 2) n b = j.common ε n b := by
  rw [← common_add, add_halves]

lemma eventually_common (h : 0 < ε) (n) (C : ℝ) :
    ∀ᶠ b in cloud, C ≤ j.common ε n b := by
  have hm := mul_pos h (j.massFloor_pos n)
  have lim := (j.T_small n).const_mul C
  rw [mul_zero] at lim
  filter_upwards [lim.eventually (ge_mem_nhds hm)] with b hb
  exact (le_div_iff₀ (j.T_pos ..)).mpr hb

lemma loc_pos (h : 0 < ε) (n b) : 0 < j.loc ε n b :=
  div_pos h (j.T_pos ..)

lemma loc_mono (h : ε ≤ δ) (n b) : j.loc ε n b ≤ j.loc δ n b :=
  div_le_div_of_nonneg_right h (j.T_pos ..).le

lemma loc_add (ε δ : ℝ) (n b) :
    j.loc (ε + δ) n b = j.loc ε n b + j.loc δ n b := add_div ..

lemma loc_halves (ε : ℝ) (n b) :
    j.loc (ε / 2) n b + j.loc (ε / 2) n b = j.loc ε n b := by
  rw [← loc_add, add_halves]

lemma eventually_loc (h : 0 < ε) (n) (C : ℝ) :
    ∀ᶠ b in cloud, C ≤ j.loc ε n b := by
  exact (j.eventually_common h n C).mono fun _ hb => hb.trans (j.common_le_loc h.le ..)

lemma arc_pos (h : 0 < ε) (n b) : 0 < j.arc ε n b :=
  div_pos h (j.plan.t_pos ..)

lemma arc_mono (h : ε ≤ δ) (n b) : j.arc ε n b ≤ j.arc δ n b :=
  div_le_div_of_nonneg_right h (j.plan.t_pos ..).le

lemma arc_add (ε δ : ℝ) (n b) :
    j.arc (ε + δ) n b = j.arc ε n b + j.arc δ n b := add_div ..

lemma arc_halves (ε : ℝ) (n b) :
    j.arc (ε / 2) n b + j.arc (ε / 2) n b = j.arc ε n b := by
  rw [← arc_add, add_halves]

lemma eventually_arc (h : 0 < ε) (n) (C : ℝ) :
    ∀ᶠ b in cloud, C ≤ j.arc ε n b := by
  exact (j.eventually_common h n C).mono fun _ hb => hb.trans (j.common_le_arc h.le ..)

lemma common_thirds (h : 0 < ε) (n) (C : ℝ) :
    ∀ᶠ b in cloud, C + (j.common (ε/3) n b + j.common (ε/3) n b) ≤ j.common ε n b := by
  filter_upwards [j.eventually_common (show 0 < ε/3 by positivity) n C] with b hb
  apply (add_le_add_left hb _).trans_eq
  rw [← common_add, ← common_add, show ε/3 + (ε/3 + ε/3) = ε by ring]

lemma arc_thirds (h : 0 < ε) (n) (C : ℝ) :
    ∀ᶠ b in cloud, C + (j.arc (ε/3) n b + j.arc (ε/3) n b) ≤ j.arc ε n b := by
  filter_upwards [j.eventually_arc (show 0 < ε/3 by positivity) n C] with b hb
  apply (add_le_add_left hb _).trans_eq
  rw [← arc_add, ← arc_add, show ε/3 + (ε/3 + ε/3) = ε by ring]

lemma loc_thirds (h : 0 < ε) (n) (C : ℝ) :
    ∀ᶠ b in cloud, C + (j.loc (ε/3) n b + j.loc (ε/3) n b) ≤ j.loc ε n b := by
  filter_upwards [j.eventually_loc (show 0 < ε/3 by positivity) n C] with b hb
  apply (add_le_add_left hb _).trans_eq
  rw [← loc_add, ← loc_add, show ε/3 + (ε/3 + ε/3) = ε by ring]

variable {c : ℕ → ℕ → ℝ}

/-- `Budget` is (upper) little-o of the packet even after amplification. -/
lemma budget_mul (hc : j.plan.Budget c) (h : 0 < ε) :
    ∀ᶠ n in j.plan.U, ∀ᶠ b in cloud, c n b * j.plan.h n ≤ ε * j.massFloor n := by
  filter_upwards [hc.weak, j.plan.h_grows.eventually (eventually_ge_atTop (1/ε))]
    with n hn he
  filter_upwards [hn] with b hb
  apply (mul_le_mul_of_nonneg_right hb (j.plan.h_pos n).le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (j.massFloor_bound n) h.le)
  rw [div_mul_eq_mul_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (j.plan.K_pos n).le
  have h1 : 1 ≤ ε * j.plan.h n := (div_le_iff₀' h).mp he
  simpa only [one_mul, pow_succ, mul_comm, mul_left_comm, mul_assoc] using
    mul_le_mul_of_nonneg_right h1 (pow_nonneg (j.plan.h_pos n).le 5)

lemma budget_small (hc : j.plan.Budget c) (h : 0 < ε) :
    ∀ᶠ n in j.plan.U, ∀ᶠ b in cloud, c n b ≤ ε * j.massFloor n := by
  filter_upwards [j.budget_mul hc h] with n hn
  filter_upwards [hn] with b hb
  by_cases hx : 0 ≤ c n b
  · exact (le_mul_of_one_le_right hx (j.plan.one_lt_h n).le).trans hb
  exact (le_of_not_ge hx).trans (mul_nonneg h.le (j.massFloor_pos n).le)

lemma cheap_common (hc : j.plan.Cheap c) (h : 0 < ε) :
    ∀ᶠ n in j.plan.U, ∀ᶠ b in cloud, c n b ≤ j.common ε n b := by
  filter_upwards [j.budget_mul hc.budget h] with n hn
  filter_upwards [hn] with b hb
  rw [common, le_div_iff₀ (j.T_pos ..), T, ← mul_assoc, mul_comm (c n b)]
  exact hb

end OAI.NumberTheory.Transcendence.PadicSchanuel.CalibrationProblem

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.CoupledComparison
section

/-!
# Coupled archimedean and p-adic comparisons

For each selected p-adic packet, choose local embeddings, phases, and
prices. Common comparisons estimate the difference of the two normalized
volumes. One-sided comparisons allow tests and phases to depend on the
p-adic sample. The avoidance conditions control both classes of tests.

The eventual estimates are for each fixed test.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

open OAI.NumberTheory.Transcendence.Schanuel
open OAI.NumberTheory.Transcendence.Schanuel.Calibration Presentation Filter ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue Classical

variable {p : ℕ} [Fact p.Prime] [HasFullValueGroup]

/-- Selected p-adic place, volume and phases. -/
structure PadicSelection (_u : LocalPriceExtension p) (j : CalibrationProblem p) (f : SelectedScales j.plan) (J : Type) where
  σ (i : f.I) (b : ℕ) : ProductFormula.PadicAlgEquiv p
  price (i : f.I) (b : ℕ) : NonarchimedeanPrice ℂ (j.T (f.n i) b)
  y (i : f.I) (b : ℕ) : J → ℂˣ

/-- Data exposed by p-adic choices, for adaptive tests. -/
abbrev Token (p : ℕ) [Fact p.Prime] (J : Type) := ProductFormula.PadicAlgEquiv p × (J → ℂˣ)

abbrev arch (j : CalibrationProblem p) (f : SelectedScales j.plan) (i : f.I) (b : ℕ) : ℂ →+* ℂ :=
  (f.σ i () b).toAlgHom.toRingHom

abbrev bell (j : CalibrationProblem p) (f : SelectedScales j.plan) (i : f.I) (b : ℕ) : VolumeData :=
  ⟨_, f.price i () b, .east⟩

namespace PadicSelection
variable {J : Type} {u : LocalPriceExtension p} {j : CalibrationProblem p} {f : SelectedScales j.plan} (l : PadicSelection u j f J)

abbrev token (i : f.I) (b : ℕ) : Token p J := ⟨l.σ i b, l.y i b⟩

abbrev place (i : f.I) (b : ℕ) : Places.Place := ProductFormula.padicPlace (l.σ i b)

abbrev π (i : f.I) (b : ℕ) : ℂ →+* ℂ := u.emb (l.σ i b)

/-- Total thermal volume on the p-adic side, presenting its definition here
to keep this interface self-contained. -/
def value (i : f.I) (b : ℕ) {X : Type} [Fintype X] (g : Gen X) : ℝ :=
  Fintype.card X * ⨅ h : ℝ,
    (Real.log (if _ : Nonempty X then
      (l.price i b).ρ (g.portLayout.scene (Side.east.hub h) X) (vec g.mat)
    else 0) - h * Real.log (Fintype.card X))

variable [Fintype J]

/-- Coupling agreement at archimedean log-radii `w` and phases `z`. -/
structure AgreesWith (w : ℕ → ℕ → J → ℝ) (z : f.I → ℕ → J → ℂˣ) : Prop where
  radius (i b k) : ν (l.y i b k : ℂ) = Real.exp (w (f.n i) b k / j.plan.h (f.n i))
  realize (i b k) :
    (∃ x : ℂ_[p], ‖x‖ = Real.exp (w (f.n i) b k / j.plan.h (f.n i))) →
    (l.y i b k : ℂ) ∈ Set.range u.ι
  ease (r : ℕ → ℕ → Set (ProductFormula.PadicAlgEquiv p)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      (j.μ (f.n i)).mass (r (f.n i) b) ≤ ε * j.massFloor (f.n i)) →
    ∀ᶠ i in f.V, ∀ᶠ b in cloud, l.σ i b ∉ r (f.n i) b
  archEase (r : ℕ → ℕ → Token p J → Set Places.Arch) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      (j.plan.μ (f.n i)).mass (r (f.n i) b (l.token i b)) ≤ ε) →
    ∀ᶠ i in f.V, ∀ᶠ b in cloud, f.σ i () b ∉ r (f.n i) b (l.token i b)
  same (X : ℕ → ℕ → Type) [∀ n b, Fintype (X n b)]
    (r : ∀ n b, Row J (X n b)) {d : ℕ → ℕ → ℝ} (hd : j.plan.Fits d)
    (h : ∀ ε, 0 < ε → ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      let n := f.n i
      (r n b).Valid (j.plan.μ n) (d n b) (ε * j.massFloor n) (j.common ε n b))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      let t := r (f.n i) b
      |l.value i b (t.eval (l.π i b) (l.y i b)) -
       (t.eval (arch j f i b) (z i b)).total (bell j f i b)| ≤ ε * d (f.n i) b
  arc (X : ℕ → ℕ → Token p J → Type) [∀ n b τ, Fintype (X n b τ)]
    (r : ∀ n b τ, Row J (X n b τ)) {d : ℕ → ℕ → ℝ} (hd : j.plan.Fits d)
    (h : ∀ ε, 0 < ε → ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      let n := f.n i
      let t := r n b (l.token i b)
      t.Valid (j.plan.μ n) (d n b) (ε * j.massFloor n) (j.arc ε n b) ∧
      Laurent.Pays (l.place i b) (j.loc ε n b) t.mat)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in f.V, ∀ᶠ b in cloud, ∀ y' : J → ℂˣ,
      (∀ k, ν (y' k : ℂ) = Real.exp (w (f.n i) b k / j.plan.h (f.n i))) →
      let t := r (f.n i) b (l.token i b)
      l.value i b (t.eval (l.π i b) y') ≤
        (t.eval (arch j f i b) (z i b)).total (bell j f i b) + ε * d (f.n i) b

end PadicSelection

/-- Coupled selections with a common archimedean sample. -/
def HasCoupledSelection (u : LocalPriceExtension p) (j : CalibrationProblem p) (f : SelectedScales j.plan) (J : Type) [Fintype J] : Prop :=
  ∀ w : ℕ → ℕ → J → ℝ, ∃ z : f.I → ℕ → J → ℂˣ,
    (∀ i b k, ‖(z i b k : ℂ)‖ = Real.exp (w (f.n i) b k)) ∧
    ∀ s : j.P, ∃ l : PadicSelection u j f J,
      (∀ i b, l.σ i b ∈ j.packet (f.n i) s) ∧ l.AgreesWith w z

end OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.LocalMarkovBounds
section

/-!
# Markov bounds at individual places

Markov inequalities bound the mass of an exceptional set where a
nonnegative test exceeds a threshold. Use these bounds to enforce the
avoidance conditions in the coupled selections.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

open OAI.NumberTheory.Transcendence.Schanuel Places Filter OAI.NumberTheory.Transcendence.Schanuel.Calibration

variable {p : ℕ} [Fact p.Prime]

section

variable {B : Place → ℝ} (h : Light B) (hn : ∀ v, 0 ≤ B v)
include h hn

lemma arch_le_mean (μ : Law) : μ.arch (fun σ => B (.arch σ)) ≤ μ.mean B :=
  le_add_of_nonneg_right (μ.fin_nonneg h.fin (fun _ => hn _))

lemma paid_le_mean (μ : ProductFormula.Law p) :
    μ.paid (fun σ => B (ProductFormula.padicPlace σ)) ≤ μ.toLaw.mean B :=
  (le_add_of_nonneg_right (μ.unpaid_nonneg (h.comp ProductFormula.awayPlace) (fun _ => hn _))).trans
    (le_add_of_nonneg_left (μ.arch_nonneg h.arch (fun _ => hn _)))

variable {t : ℝ}

lemma markov_arch (μ : Law) (s : Set Arch) (hs : ∀ σ ∈ s, t ≤ B (.arch σ)) :
    t * μ.mass s ≤ μ.mean B := by
  rw [Law.mass, ← mean_const_mul]
  apply le_trans _ (arch_le_mean h hn μ)
  apply μ.arch_mono (((ArchLogBounded.const _).indicator _).const_mul _) h.arch
  intro σ
  by_cases g : σ ∈ s
  · rw [Set.indicator_of_mem g, mul_one]
    exact hs σ g
  rw [Set.indicator_of_notMem g, mul_zero]
  exact hn _

lemma markov_paid (μ : ProductFormula.Law p) (s : Set (ProductFormula.PadicAlgEquiv p))
    (hs : ∀ σ ∈ s, t ≤ B (ProductFormula.padicPlace σ)) :
    t * μ.mass s ≤ μ.toLaw.mean B := by
  rw [ProductFormula.Law.mass, ← mean_const_mul]
  apply le_trans _ (paid_le_mean h hn μ)
  apply μ.paid_mono (((ProductFormula.PadicLogBounded.const _).indicator _).const_mul _) (h.comp _)
  intro σ
  by_cases g : σ ∈ s
  · rw [Set.indicator_of_mem g, mul_one]
    exact hs σ g
  rw [Set.indicator_of_notMem g, mul_zero]
  exact hn _

end

/-- With unrestricted archimedean mass, focus follows already from avoidance. -/
lemma focus {a : Plan} {f : SelectedScales a} (hf : ComplexPoints.AvoidsSmallExceptions f) : f.Focus := by
  intro c hc hd
  let r := fun n b => {σ | ¬ a.t n b * c n b (.arch σ) ≤ 1 / a.h n ^ 6}
  refine (hf r ?_).mono fun _ hi s => (hi s).mono fun _ hb => not_not.mp hb
  intro ε hε
  filter_upwards [hc, hd.budget.le_inv,
    a.h_grows.eventually (eventually_ge_atTop (1/ε))] with n hn bound he
  filter_upwards [hn, bound] with b hb hlow
  have hm := markov_arch (t := 1 / a.h n ^ 6) (hb.1.const_mul (a.t n b))
    (fun _ => mul_nonneg (a.t_pos ..).le (hb.2 _)) (a.μ n) (r n b)
    (fun _ hs => le_of_not_ge hs)
  rw [mean_const_mul] at hm
  have pos : 0 < a.h n ^ 6 := pow_pos (a.h_pos n) _
  have h0 := hm.trans hlow
  rw [div_mul_eq_mul_div, one_mul, show a.h n ^ 12 = a.h n ^ 6 * a.h n ^ 6 from
    pow_add (a.h n) 6 6, ← div_div,
    div_le_div_iff_of_pos_right pos] at h0
  apply h0.trans
  rw [div_le_iff₀ pos, ← div_le_iff₀' hε]
  exact he.trans (le_self_pow₀ (a.one_lt_h n).le (by decide))

namespace PadicSelection.AgreesWith

open ThermalPrice
variable [HasFullValueGroup] {J : Type} {u : LocalPriceExtension p} {j : CalibrationProblem p} {f : SelectedScales j.plan}
  {l : PadicSelection u j f J} [Fintype J] {w : ℕ → ℕ → J → ℝ} {z : f.I → ℕ → J → ℂˣ}
  (e : l.AgreesWith w z)
include e

lemma choose_same (P : ℕ → ℕ → Place → ℝ → Prop)
    (h : ∀ δ, 0 < δ → ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      let n := f.n i
      MatrixHeight.MeanMajorant (j.plan.μ n) (j.common δ n b) (P n b))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      ∃ x ≤ j.loc ε (f.n i) b, 0 ≤ x ∧ P (f.n i) b (l.place i b) x := by
  let r := fun n b => {σ : ProductFormula.PadicAlgEquiv p | ¬ ∃ x ≤ j.loc ε n b, 0 ≤ x ∧ P n b (ProductFormula.padicPlace σ) x}
  refine (e.ease r ?_).mono fun _ hi => hi.mono fun _ hb => not_not.mp hb
  intro δ hδ
  filter_upwards [h _ (mul_pos hε hδ)] with i hi
  let n := f.n i
  filter_upwards [hi] with b hb
  obtain ⟨B, hB, hn, hc, hp⟩ := hb
  have m : j.loc ε n b * (j.μ n).mass (r n b) ≤ (j.plan.μ n).mean B :=
    markov_paid hB hn _ _ fun _ hs =>
      le_of_not_ge fun hle => hs ⟨_, hle, hn _, hp _⟩
  apply le_of_mul_le_mul_left _ (j.loc_pos hε n b)
  apply (m.trans hc).trans_eq
  change j.common (ε * δ) n b = j.loc ε n b * (δ * j.massFloor n)
  unfold CalibrationProblem.loc CalibrationProblem.common
  ring

lemma choose_arc (P : ℕ → ℕ → Token p J → Place → ℝ → Prop)
    (h : ∀ δ, 0 < δ → ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      let n := f.n i
      MatrixHeight.MeanMajorant (j.plan.μ n) (j.arc δ n b) (P n b (l.token i b)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      ∃ x ≤ j.arc ε (f.n i) b, 0 ≤ x ∧ P (f.n i) b (l.token i b) (.arch (f.σ i () b)) x := by
  let r := fun n b τ => {σ | ¬ ∃ x ≤ j.arc ε n b, 0 ≤ x ∧ P n b τ (.arch σ) x}
  refine (e.archEase r ?_).mono fun _ hi => hi.mono fun _ hb => not_not.mp hb
  intro δ hδ
  filter_upwards [h _ (mul_pos hε hδ)] with i hi
  let n := f.n i
  filter_upwards [hi] with b hb
  obtain ⟨B, hB, hn, hc, hp⟩ := hb
  have m : j.arc ε n b * (j.plan.μ n).mass (r n b (l.token i b)) ≤ (j.plan.μ n).mean B :=
    markov_arch hB hn _ _ fun _ hs =>
      le_of_not_ge fun hle => hs ⟨_, hle, hn _, hp _⟩
  apply le_of_mul_le_mul_left _ (j.arc_pos hε n b)
  apply (m.trans hc).trans_eq
  change j.arc (ε * δ) n b = j.arc ε n b * δ
  unfold CalibrationProblem.arc
  ring

lemma local_same {X Y : ℕ → ℕ → Type}
    [∀ n b, Fintype (X n b)] [∀ n b, Fintype (Y n b)] [∀ n b, DecidableEq (Y n b)]
    (A : ∀ n b, Matrix (X n b) (Y n b) (Laurent J))
    (h : ∀ δ, 0 < δ → ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      let n := f.n i
      Laurent.Paid (j.plan.μ n) (j.common δ n b) (A n b))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      Laurent.Pays (l.place i b) (j.loc ε (f.n i) b) (A (f.n i) b) :=
  (e.choose_same (fun n b v c => Laurent.Pays v c (A n b)) h hε).mono fun _ hi =>
    hi.mono fun _ ⟨_, hb, _, hp⟩ => hp.mono hb

lemma local_arc {X Y : ℕ → ℕ → Token p J → Type}
    [∀ n b τ, Fintype (X n b τ)] [∀ n b τ, Fintype (Y n b τ)]
    [∀ n b τ, DecidableEq (Y n b τ)]
    (A : ∀ n b τ, Matrix (X n b τ) (Y n b τ) (Laurent J))
    (h : ∀ δ, 0 < δ → ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      let n := f.n i
      Laurent.Paid (j.plan.μ n) (j.arc δ n b) (A n b (l.token i b)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      Laurent.Pays (.arch (f.σ i () b)) (j.arc ε (f.n i) b) (A (f.n i) b (l.token i b)) :=
  (e.choose_arc (fun n b τ v c => Laurent.Pays v c (A n b τ)) h hε).mono fun _ hi =>
    hi.mono fun _ ⟨_, hb, _, hp⟩ => hp.mono hb

end PadicSelection.AgreesWith
end OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.CouplingStatement
section

/-!
# Coupled selections for p-adic Schanuel

A calibration problem satisfying the product-formula and comparison
hypotheses admits archimedean selections and compatible p-adic selections.
The conclusion includes control of comparison tests, phase avoidance and
compatibility with the archimedean templates.
-/

section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

open Tensor.Flat PeriodRelations OAI.NumberTheory.Transcendence.Schanuel ThermalPrice

def CoupledSelections : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [HasFullValueGroup] (u : LocalPriceExtension p) (v : Profile),
    v.Tight → Score.Conic v →
    ∀ j : CalibrationProblem p, (∀ n, PlaceComparison.HasLocalCouplings u v (j.μ n)) →
    ∀ J : Type, ∀ [Fintype J],
      ∃ f : OAI.NumberTheory.Transcendence.Schanuel.Calibration.SelectedScales j.plan,
        f.Focus ∧ ComplexPoints.AvoidsSmallExceptions f ∧ (∀ i s, GHZ.Ready (f.env i s)) ∧
        HasCoupledSelection u j f J

end OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

end
end
