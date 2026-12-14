import Conjectures.Goldbach.OaiDec12B19Schanuel.Part034VolumeLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part102Sample
import Mathlib.Algebra.Order.Round
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part059PresentationEstimates
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part063CouplingStatement
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part076LaurentApproximations

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison.ScalarShifts
section

/-!
# Scalar units with prescribed scaled logarithms

Rounding the prescribed shift gives a unit with uniformly bounded logarithmic error at either place.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel
open MetricComparison AddMonoidAlgebra
open OAI.NumberTheory.Transcendence.Schanuel Filter OAI.NumberTheory.Transcendence.Schanuel.Calibration ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue

variable {p : ℕ} [Fact p.Prime]

namespace CalibrationProblem
variable (j : CalibrationProblem p) (x : ℝ) (n b : ℕ)

/-- Score exponent for shift x. -/
def ticks : ℤ := round (x / j.plan.t n b)

/-- Shift actually realized. -/
def tipped : ℝ := j.plan.t n b * (j.ticks x n b : ℝ)

lemma tipped_close :
    |j.tipped x n b - x| ≤ j.plan.t n b / 2 := by
  have ht := j.plan.t_pos n b
  rw [tipped, abs_sub_comm]
  have h := mul_le_mul_of_nonneg_left (abs_sub_round (x / j.plan.t n b)) (abs_nonneg (j.plan.t n b))
  rw [← abs_mul, mul_sub, mul_div_cancel₀ _ ht.ne', abs_of_pos ht, mul_one_div] at h
  exact h

def rewardExp : Key → ℤ := Pi.single Key.score (j.ticks x n b)

def reward : (Laurent Key)ˣ :=
  (AddMonoidAlgebra.of _ _).toHomUnits (Multiplicative.ofAdd (j.rewardExp x n b))

lemma reward_val :
    (j.reward x n b : Laurent Key) = single (j.rewardExp x n b) 1 := rfl

lemma reward_inv_val :
    ((j.reward x n b)⁻¹ : (Laurent Key)ˣ).val = single (-(j.rewardExp x n b)) 1 := rfl

lemma eval_reward (σ : ℂ →+* ℂ) (z : Key → ℂˣ) :
    Laurent.eval σ z (j.reward x n b) = (z .score ^ j.ticks x n b : ℂˣ) := by
  rw [reward_val, Laurent.eval_single, rewardExp, Laurent.powz_single, map_one, one_mul]

end CalibrationProblem

namespace MetricComparison

variable {j : CalibrationProblem p} {f : SelectedScales j.plan} {w : Waist j.plan}

namespace ArchimedeanPhases

variable (s : ArchimedeanPhases j f w) (x : ℝ) (i : f.I) (b : ℕ)

def rewardArch : ℂˣ := s.z i b .score ^ j.ticks x (f.n i) b

lemma eval_reward (σ : ℂ →+* ℂ) :
    Laurent.eval σ (s.z i b) (j.reward x (f.n i) b) = s.rewardArch x i b :=
  j.eval_reward ..

lemma log_reward :
    j.plan.t (f.n i) b * Real.log ‖(s.rewardArch x i b : ℂ)‖ =
      j.tipped x (f.n i) b := by
  simp [rewardArch, s.radius, s.score, CalibrationProblem.tipped, Real.log_zpow]

end ArchimedeanPhases

namespace PairedEvaluations

variable [HasFullValueGroup] {u : LocalPriceExtension p} {s : ArchimedeanPhases j f w}
variable (d : PairedEvaluations u s) (x : ℝ) (i : f.I) (b : ℕ)

def rewardLoc : ℂˣ := d.lamp.y i b .score ^ j.ticks x (f.n i) b

lemma eval_reward (a : Bool) (σ : ℂ →+* ℂ) :
    Laurent.eval σ (d.point a i b) (j.reward x (f.n i) b) = d.rewardLoc x i b := by
  rw [j.eval_reward, d.point_score]; rfl

lemma log_reward :
    j.T (f.n i) b * Real.log (ν (d.rewardLoc x i b : ℂ)) =
      j.tipped x (f.n i) b := by
  simp [rewardLoc, d.echo.radius, s.score, CalibrationProblem.tipped, CalibrationProblem.T, Real.log_zpow]
  rw [mul_mul_mul_comm, mul_inv_cancel₀ (j.plan.h_pos _).ne', mul_one]

end PairedEvaluations
end MetricComparison

end OAI.NumberTheory.Transcendence.PadicSchanuel

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison.UniformCost
section

/-!
# Common cost bounds for Laurent operators

A prescribed approximant can satisfy the cost bounds at both places using the common-stage average and the avoidance condition.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison
open OAI.NumberTheory.Transcendence.Schanuel Filter OAI.NumberTheory.Transcendence.Schanuel.Calibration ThermalPrice

variable {p : ℕ} [Fact p.Prime]
variable {j : CalibrationProblem p} {f : SelectedScales j.plan} {w : Waist j.plan}
variable {X : Rack}

abbrev FixedLaurentProgram (X : Rack) :=
  ∀ n b, Matrix (X n b) (X n b) (Laurent Key)

def FixedLaurentProgram.HasUniformCost (j : CalibrationProblem p) (f : SelectedScales j.plan) (A : FixedLaurentProgram X) : Prop :=
  ∀ ε, 0 < ε → ∀ᶠ i in f.V, ∀ᶠ b in cloud,
    Laurent.Paid (j.plan.μ (f.n i)) (j.common ε (f.n i) b) (A (f.n i) b)

abbrev FixedLaurentProgram.recipe (A : FixedLaurentProgram X) (p : ℕ) [Fact p.Prime] (a : Bool) : Recipe p a X :=
  fun n b _ => A n b

section Gate

variable {Y : Type} [Fintype Y] [DecidableEq Y]

def seedMap : Pairing.PolyGate Y →* (Matrix Y Y (Laurent Key))ˣ :=
  Units.map (Laurent.poly Key.seed).mapMatrix.toMonoidHom

lemma ArchimedeanPhases.run_seed (s : ArchimedeanPhases j f w) (i : f.I) (b : ℕ) (g : Pairing.PolyGate Y) :
    Laurent.run (Sampling.arch j f i b) (s.z i b) (seedMap g).val =
      MatrixHeight.run (f.σ i () b) (Phase.z (w.S (f.n i)) (s.θ i b)) g.val :=
  s.run_poly ..

lemma PairedEvaluations.run_seed [HasFullValueGroup] {u : LocalPriceExtension p} {s : ArchimedeanPhases j f w} (d : PairedEvaluations u s)
    (i : f.I) (b : ℕ) (g : Pairing.PolyGate Y) (a : Bool) :
    Laurent.run (d.lamp.π i b) (d.point a i b) (seedMap g).val =
      Laurent.run (d.lamp.π i b) (d.lamp.y i b) (seedMap g).val := by
  ext
  change Laurent.eval _ _ (Laurent.poly Key.seed _) = Laurent.eval _ _ (Laurent.poly Key.seed _)
  rw [Laurent.eval_poly, Laurent.eval_poly, d.point_seed]

def fixedSeedProgram (g : Pairing.Program X) : FixedLaurentProgram X :=
  fun n b => (seedMap (g n b)).val

lemma common_seed (f : SelectedScales j.plan) {g : Pairing.Program X} (h : Pairing.Usable w X g) :
    FixedLaurentProgram.HasUniformCost j f (fixedSeedProgram g) := by
  obtain ⟨_,_,_,cheap,pay⟩ := h
  intro ε hε
  filter_upwards [f.eventually (j.cheap_common cheap hε),f.eventually pay] with i hi pi
  filter_upwards [hi,pi] with b hb pb
  exact (Laurent.Paid.poly pb.1 _).mono hb

end Gate

namespace PairedEvaluations

variable [HasFullValueGroup] {u : LocalPriceExtension p} {s : ArchimedeanPhases j f w}
variable (d : PairedEvaluations u s)

lemma legal_common (a : Bool) {A : FixedLaurentProgram X} (h : A.HasUniformCost j f) :
    d.Legal (A.recipe p a) where
  paid ε hε := (h ε hε).mono fun _ hi => hi.mono fun _ hb =>
    hb.mono (j.common_le_fee _ hε.le ..)
  pays _ hε := d.echo.local_same A h hε

lemma legal_seed (a : Bool) {g : Pairing.Program X} (h : Pairing.Usable w X g) :
    d.Legal ((fixedSeedProgram g).recipe p a) :=
  d.legal_common a (common_seed f h)

lemma allowed_common {g : PairedOperator f X} (A : FixedLaurentProgram X) (h : A.HasUniformCost j f)
    (ha : (HeightScale.arch f).Models (fun i b =>
      Laurent.run (Sampling.arch j f i b) (s.z i b) (A (f.n i) b)) g.panelArch)
    (a : Bool)
    (hl : (HeightScale.loc j f).Models (fun i b =>
      Laurent.run (d.lamp.π i b) (d.point a i b) (A (f.n i) b)) g.panelLoc) :
    d.Allowed a g :=
  ⟨_, d.legal_common a h, ha, hl⟩

end PairedEvaluations
end OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry.PresentationBudget
section

/-!
# Cost bounds for arithmetic presentations

The size allowance is proportional to dimension. The tensor cost is small
on the scale set by the common calibration estimate. Avoidance bounds the
local cost.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry

open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.Calibration Presentation Sampling ThermalPrice MetricComparison Matrix Filter

variable {p : ℕ} [Fact p.Prime]

/-- A family of presentations indexed over n and b. -/
abbrev Bundle (X : Rack) := ∀ n b, ArithmeticPresentation Key (X n b)

abbrev rackSum (X Y : Rack) : Rack := fun n => (X n).sum (Y n)

/-- Validity with room controlled using `B` as the unit of bulk. -/
def Funded (j : CalibrationProblem p) (f : SelectedScales j.plan) (B X : Rack) (t : Bundle X) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∃ N : ℕ,
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      (t (f.n i) b).OK (j.plan.μ (f.n i)) N (C * B.dim (f.n i) b)
        (ε * j.massFloor (f.n i)) (j.common ε (f.n i) b)

variable {j : CalibrationProblem p} {f : SelectedScales j.plan} {B X Y : Rack}

namespace Funded

variable {t : Bundle X}

lemma sum {r : Bundle Y} (ht : Funded j f B X t) (hr : Funded j f B Y r) :
    Funded j f B (rackSum X Y) (fun n b => (t n b).sum (r n b)) := by
  obtain ⟨D,hD,N,ht⟩ := ht
  obtain ⟨E,_,M,hr⟩ := hr
  refine ⟨Row.overhead (max N M) * max D E, one_le_mul_of_one_le_of_one_le
    (one_le_two.trans (Row.overhead_two _)) (hD.trans (le_max_left ..)), 2 * max N M, ?_⟩
  intro ε hε
  have hp : 0 < ε/5 := by positivity
  filter_upwards [ht _ hp, hr _ hp] with i hi ki
  filter_upwards [hi, ki, j.common_thirds hε (f.n i) 1] with b hb kb bound
  have hd := (B.dim_pos (f.n i) b).le
  have hc := j.common_mono (show ε/5 ≤ ε/3 by linarith only [hε]) (f.n i) b
  exact ((hb.mono (le_max_left N M)
    (mul_le_mul_of_nonneg_right (le_max_left D E) hd) le_rfl hc).sum
    (kb.mono (le_max_right ..) (mul_le_mul_of_nonneg_right (le_max_right ..) hd) le_rfl hc)).mono
      le_rfl (mul_assoc ..).symm.le (le_of_eq (by ring)) bound

lemma fiber {q : Bundle (rackSum X Y)} (h : Funded j f B (rackSum X Y) q) :
    Funded j f B Y (fun n b => (q n b).fiber) := by
  obtain ⟨C,hC,N,h⟩ := h
  exact ⟨C,hC,N,fun ε hε => (h ε hε).mono fun _ hi => hi.mono fun _ hb => hb.fiber⟩

lemma push (ht : Funded j f B X t)
    (M : ∀ n b, Matrix (Y n b) (X n b) (Laurent Key)) (hm : ∀ n b, Onto (M n b))
    (hc : ∀ ε, 0 < ε → ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      HasHeightBound (.all (j.plan.μ (f.n i))) (j.common ε (f.n i) b) (M (f.n i) b)) :
    Funded j f B Y (fun n b => (t n b).push (M n b) (hm n b)) := by
  obtain ⟨C,hC,N,h⟩ := ht
  refine ⟨C,hC,N,fun ε hε => ?_⟩
  have hp : 0 < ε/3 := by positivity
  filter_upwards [h _ hp, hc _ hp] with i hi ki
  filter_upwards [hi, ki, j.common_thirds hε (f.n i) 1] with b hb kb bound
  exact (hb.push (hm _ _) kb).mono le_rfl le_rfl
    (mul_le_mul_of_nonneg_right (by linarith only [hε]) (j.massFloor_pos _).le)
    ((add_assoc ..).le.trans bound)

lemma gate (ht : Funded j f B X t) (M : FixedLaurentProgram X) (hm : ∀ n b, Onto (M n b))
    (hc : M.HasUniformCost j f) :
    Funded j f B X (fun n b => (t n b).push (M n b) (hm n b)) :=
  ht.push M hm fun ε hε => (hc ε hε).mono fun _ hi => hi.mono fun _ hb => HasHeightBound.all.mpr hb

lemma join {r : Bundle X} (ht : Funded j f B X t) (hr : Funded j f B X r) :
    Funded j f B X (fun n b => (t n b).merge (r n b) 1) :=
  (ht.sum hr).push (fun _ _ => fromCols 1 1) (fun _ _ => ArithmeticPresentation.onto_cols _)
    fun _ hε => .of_forall fun i =>
      (j.eventually_common hε (f.n i) _).mono fun _ hb =>
        (HasHeightBound.one.cols HasHeightBound.one).mono hb

lemma meet {r : Bundle X} (ht : Funded j f B X t) (hr : Funded j f B X r) :
    Funded j f B X (fun n b => (t n b).meet (r n b)) :=
  ((ht.sum hr).push (Y := rackSum X X) (fun _ _ => shear _ _) (fun _ _ => shear_onto _ _)
    fun _ hε => .of_forall fun i =>
      (j.eventually_common hε (f.n i) _).mono fun _ hb =>
        (shear_heightBound _ _).mono hb).fiber

lemma localCash [HasFullValueGroup] {u : LocalPriceExtension p} {w : Waist j.plan} {s : ArchimedeanPhases j f w} (d : PairedEvaluations u s)
    (ht : Funded j f B X t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      HasHeightBound (.here (d.lamp.place i b)) (j.loc ε (f.n i) b) (t (f.n i) b).rows.mat := by
  classical
  obtain ⟨_,_,_,h⟩ := ht
  filter_upwards [d.echo.local_same (fun n b => (t n b).rows.mat)
    (fun _ hδ => (h _ hδ).mono fun _ hi => hi.mono fun _ hb =>
      HasHeightBound.all.mp hb.valid.cash) hε] with i hi
  filter_upwards [hi] with b hb
  exact HasHeightBound.here.mpr ⟨(j.loc_pos hε ..).le,hb⟩

end Funded

/-! ## Pulses -/

section
variable {A : Type} [Fintype A] [Nonempty A] [DecidableEq A] (L : Tensor.Layout ℝ A)

abbrev pulse : Row Key A where
  portLayout := (Gen.pulse L).portLayout
  mat := (1 : Matrix A A (Laurent Key))
  surj := Onto.one

lemma pulse_eval (σ : ℂ →+* ℂ) (z : Key → ℂˣ) :
    (pulse L).eval σ z = Gen.pulse L := by
  simp only [Row.eval, pulse, Gen.pulse, Laurent.run_one]

lemma pulse_valid (μ) :
    (pulse L).Valid μ (Fintype.card A) (Gen.pulse L).portLayout.rad 0 :=
  (pulse L).valid_port (HasHeightBound.one (Y := A))

end

lemma funded_pulse (j : CalibrationProblem p) (f : SelectedScales j.plan) {L : Pairing.LayoutFamily X}
    (h : Pairing.BoundedLayout j.plan X L) :
    Funded j f X X (fun n b => ArithmeticPresentation.leaf (pulse (L n b))) := by
  obtain ⟨C,hC⟩ := h.count
  obtain ⟨N,hN⟩ := exists_nat_ge C
  refine ⟨1,le_rfl,N,fun ε hε => ?_⟩
  filter_upwards [f.eventually hC, f.eventually (j.budget_small h.rad hε)] with i hi ki
  filter_upwards [hi, ki] with b hb kb
  rw [one_mul]
  exact ArithmeticPresentation.ok_leaf ((pulse_valid _ _).mono le_rfl kb (j.common_pos hε ..).le)
    (Nat.cast_le.mp (hb.trans hN))

end OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry.MergeCosts
section

/-!
# Comparing the costs of merged presentations

We compare normalized totals across places after merging two bounded-cost
presentations with a permitted recipe. The bound uses the costs of the two
presentations and the recipe, with an eventual error estimate.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry

open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.Calibration Presentation Sampling ThermalPrice MetricComparison Matrix Filter

variable {p : ℕ} [Fact p.Prime]

/-- Arch value X, local value Y: agreement for same; arch dominates for arc. -/
def Favor (a : Bool) (X Y e : ℝ) : Prop :=
  Y ≤ X + e ∧ (a = false → X ≤ Y + e)

section
variable {a : Bool} {x y x' y' e : ℝ}

lemma Favor.sub (h : Favor a x y (e/2)) (k : Favor false x' y' (e/2)) :
    Favor a (x - x') (y - y') e := by
  constructor
  · linarith only [h.1,k.2 rfl]
  · intro ha
    linarith only [h.2 ha,k.1]

private lemma favor_of_same (h : |y - x| ≤ e) : Favor false x y e := by
  obtain ⟨_,_⟩ := abs_le.mp h
  exact ⟨by linarith, fun _ => by linarith⟩

private lemma Favor.scale {D C : ℝ} (hd : 0 < D) (hc : 0 < C)
    (h : Favor a x y (e / C * (C * D))) :
    Favor a (x / D) (y / D) e := by
  rw [← mul_assoc, div_mul_cancel₀ _ hc.ne'] at h
  constructor
  · rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
    exact h.1
  · intro ha
    rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
    exact h.2 ha

end

local instance (priority := 2000) (m : Bool → PortLayout) :
    Fintype (PortLayout.sigma m).port := (PortLayout.sigma m).fintype

private lemma fee_thirds (j : CalibrationProblem p) (a : Bool) {ε : ℝ} (h : 0 < ε) (n) (C : ℝ) :
    ∀ᶠ b in cloud, C + (j.fee a (ε/3) n b + j.fee a (ε/3) n b) ≤ j.fee a ε n b := by
  cases a
  · exact j.common_thirds h n C
  · exact j.arc_thirds h n C

private lemma cost {c b u v : ℝ} (hc : c ≤ u) (hb : b ≤ u) (h : 2 + (u+u) ≤ v) :
    1 + (1 + (b + 0)) + c ≤ v := by
  linarith

variable [HasFullValueGroup] {u : LocalPriceExtension p} {j : CalibrationProblem p} {f : SelectedScales j.plan} {w : Waist j.plan}
  {s : ArchimedeanPhases j f w} {d : PairedEvaluations u s} {a : Bool} {X : Rack}

/-- Funded operands, legal recipe: valid merged slip with local cash. -/
private lemma finance {t r : Bundle X}
    (ht : Funded j f X X t) (hr : Funded j f X X r) {A : Recipe p a X} (h : d.Legal A) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in f.V, ∀ᶠ b in cloud,
        let v := ((t (f.n i) b).merge (r (f.n i) b) (d.batch A i b)).rows
        v.Valid (j.plan.μ (f.n i)) (C * X.dim (f.n i) b) (ε * j.massFloor (f.n i))
            (j.fee a ε (f.n i) b) ∧
          HasHeightBound (.here (d.lamp.place i b)) (j.loc ε (f.n i) b) v.mat := by
  obtain ⟨C,hC,_,hc⟩ := ht.sum hr
  refine ⟨C,hC,fun ε hε => ?_⟩
  have hp : 0 < ε/3 := by positivity
  filter_upwards [hc _ hp,(ht.sum hr).localCash d hp,h.paid _ hp,h.pays _ hp] with i hi li ai pi
  filter_upwards [hi,li,ai,pi,fee_thirds j a hε (f.n i) 2,j.loc_thirds hε (f.n i) 2] with
    b hb lb ab pb fc lc
  constructor
  · exact (hb.push (ArithmeticPresentation.onto_cols _) ((HasHeightBound.all.mpr ab).cols HasHeightBound.one)).valid.mono le_rfl
      (mul_le_mul_of_nonneg_right (by linarith only [hε]) (j.massFloor_pos _).le)
      (cost (j.common_le_fee _ hp.le ..) le_rfl fc)
  · exact (ArithmeticPresentation.push_heightBound (t := (t (f.n i) b).sum (r (f.n i) b)) lb (ArithmeticPresentation.onto_cols _)
      ((HasHeightBound.here.mpr ⟨(j.loc_pos hp ..).le,pb⟩).cols HasHeightBound.one)).mono
      (cost le_rfl le_rfl lc)

private lemma compareRow (Y : ℕ → ℕ → Input p a → Type) [finiteY : ∀ n b τ, Fintype (Y n b τ)]
    (r : ∀ n b τ, Row Key (Y n b τ)) {D} (hd : j.plan.Fits D)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      let v := r (f.n i) b (d.input a i b)
      v.Valid (j.plan.μ (f.n i)) (D (f.n i) b) (ε * j.massFloor (f.n i))
          (j.fee a ε (f.n i) b) ∧
        HasHeightBound (.here (d.lamp.place i b)) (j.loc ε (f.n i) b) v.mat)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in f.V, ∀ᶠ b in cloud,
      let v := r (f.n i) b (d.input a i b)
      Favor a ((v.eval (arch j f i b) (s.z i b)).total (bell j f i b))
        (d.lamp.value i b (v.eval (d.lamp.π i b) (d.point a i b))) (ε * D (f.n i) b) := by
  cases a
  · dsimp only [PairedEvaluations.input, CalibrationProblem.fee, PairedEvaluations.point] at h ⊢
    filter_upwards [@d.echo.same (fun n b => Y n b ()) (fun n b => finiteY n b ())
      (fun n b => r n b ()) D hd
      (fun δ hδ => (h δ hδ).mono fun _ hi => hi.mono fun _ hb => hb.1) ε hε] with i hi
    exact hi.mono fun _ hb => favor_of_same hb
  · classical
    filter_upwards [@d.echo.arc Y finiteY r D hd
      (fun δ hδ => (h δ hδ).mono fun _ hi => hi.mono fun _ hb =>
        ⟨hb.1,(HasHeightBound.here.mp hb.2).2⟩) ε hε] with i hi
    exact hi.mono fun _ hb => ⟨hb _ (d.radius_point true i _), by simp⟩

section
variable (s)

abbrev evalA (i : f.I) (b : ℕ) (t : Bundle X) : PP (X (f.n i) b) :=
  (t (f.n i) b).eval (arch j f i b) (s.z i b)

-- s implicit for evalP
variable {s} (d)

abbrev evalP (a : Bool) (i : f.I) (b : ℕ) (t : Bundle X) : PP (X (f.n i) b) :=
  (t (f.n i) b).eval (d.lamp.π i b) (d.point a i b)

end

/-- Final merger comparison: generator totals. -/
lemma score {t r : Bundle X} (ht : Funded j f X X t) (hr : Funded j f X X r)
    (hx : j.plan.Sized X) {A : Recipe p a X} (h : d.Legal A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in f.V, ∀ᶠ b in cloud, Favor a
      (((evalA s i b t).merge (evalA s i b r) (d.runArch A i b)).gen.total (bell j f i b) /
        X.dim (f.n i) b)
      (d.lamp.value i b
        ((evalP d a i b t).merge (evalP d a i b r) (d.runLoc A i b)).gen / X.dim (f.n i) b) ε := by
  obtain ⟨C,hC,hvalid⟩ := finance ht hr h
  have hc := zero_lt_one.trans_le hC
  let v := fun n b τ => (t n b).merge (r n b) (A n b τ)
  have hp := compareRow (fun n b τ => (v n b τ).K ⊕ X n b) (fun n b τ => (v n b τ).rows)
    ((Plan.Fits.const C).mul hx.fits) hvalid (div_pos hε hc)
  filter_upwards [hp] with i hi
  filter_upwards [hi] with b hb
  apply Favor.scale (X.dim_pos ..) hc
  have ha := congrArg (fun q : PP (X (f.n i) b) => q.gen.total (bell j f i b))
    (ArithmeticPresentation.eval_merge (Sampling.arch j f i b) (s.z i b)
      (t (f.n i) b) (r (f.n i) b) (d.batch A i b))
  have hl := congrArg (fun q : PP (X (f.n i) b) => d.lamp.value i b q.gen)
    (ArithmeticPresentation.eval_merge (d.lamp.π i b) (d.point a i b)
      (t (f.n i) b) (r (f.n i) b) (d.batch A i b))
  dsimp only at ha hl
  unfold evalA evalP PairedEvaluations.runArch PairedEvaluations.runLoc
  rw [← ha, ← hl]
  exact hb

lemma legalZero (d : PairedEvaluations u s) (X : Rack) : d.Legal (0 : Recipe p false X) where
  paid _ hε := .of_forall fun _ => .of_forall fun _ =>
    Laurent.Paid.zero.mono (j.fee_pos _ hε ..).le
  pays _ hε := .of_forall fun _ => .of_forall fun _ =>
    Laurent.Pays.zero.mono (j.loc_pos hε ..).le

lemma runZero (d : PairedEvaluations u s) (X : Rack) :
    d.runArch (0 : Recipe p false X) = 0 ∧ d.runLoc (0 : Recipe p false X) = 0 :=
  ⟨funext fun _ => funext fun _ => Laurent.run_zero ..,
   funext fun _ => funext fun _ => Laurent.run_zero ..⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry.CompatiblePairs
section

/-!
# Compatible archimedean and local lattice presentations

A common arithmetic presentation, with a bound on its cost, realizes the two
families of lattices. Compatibility is closed under the lattice operations
and permitted linear maps.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry

open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.Calibration Presentation Sampling ThermalPrice MetricComparison Matrix Filter

variable {p : ℕ} [Fact p.Prime]
variable [HasFullValueGroup] {u : LocalPriceExtension p} {j : CalibrationProblem p} {f : SelectedScales j.plan} {w : Waist j.plan}
  {s : ArchimedeanPhases j f w} {d : PairedEvaluations u s} {a : Bool} {X : Rack}

open ShiftedLattice Topology

/-- Local environments. -/
abbrev localEnvironment (d : PairedEvaluations u s) (i : f.I) : ValuedEnvironment ℕ where
  U := cloud
  eps := j.T (f.n i)
  eps_pos := j.T_pos _
  eps_zero := j.T_small _
  t := j.T (f.n i)
  t_le _ := le_rfl
  price := d.lamp.price i
  side _ := .east

variable [Sound] [ValuedLatticeLaws]

abbrev ArchimedeanLattices (j : CalibrationProblem p) (f : SelectedScales j.plan) (X : Rack) :=
  ∀ i : f.I, Floor (f.env i ()) (X (f.n i))
abbrev LocalLattices (d : PairedEvaluations u s) (X : Rack) :=
  ∀ i : f.I, ValuedRegisterLattice (localEnvironment d i) (X (f.n i))

/-- Compatibility, phase-independent at seed level. -/
def Compat (d : PairedEvaluations u s) (x : ArchimedeanLattices j f X) (y : LocalLattices d X) : Prop :=
  ∃ t : Bundle X, Funded j f X X t ∧
  ∀ᶠ i in f.V, ∃ v w,
    x i = Rep.lat v ∧ y i = ValuedPresentation.lat w ∧
    (∀ b, evalA s i b t = v.pp b) ∧
    ∀ a b, evalP d a i b t = w.pp b

variable {x x' : ArchimedeanLattices j f X} {y y' : LocalLattices d X}

lemma Compat.sup (h : Compat d x y) (k : Compat d x' y') :
    Compat d (fun i => x i ⊔ x' i) (fun i => y i ⊔ y' i) := by
  obtain ⟨t,ft,tStep⟩ := h
  obtain ⟨r,fr,rStep⟩ := k
  refine ⟨_,ft.join fr,?_⟩
  filter_upwards [tStep,rStep] with i hi ki
  obtain ⟨v,w,vx,wy,vt,wt⟩ := hi
  obtain ⟨v',w',vx',wy',vr,wr⟩ := ki
  rw [vx,wy,vx',wy', ← Lat.merge_one, ← ValuedLattice.merge_one, ← Rep.merge_lat, ← ValuedPresentation.merge_lat]
  refine ⟨_,_,rfl,rfl,fun b => ?_,fun a b => ?_⟩
  · unfold evalA at *
    rw [ArithmeticPresentation.eval_merge, vt, vr, Laurent.run_one]
    rfl
  · unfold evalP at *
    rw [ArithmeticPresentation.eval_merge, wt, wr, Laurent.run_one]
    rfl

lemma Compat.inf (h : Compat d x y) (k : Compat d x' y') :
    Compat d (fun i => x i ⊓ x' i) (fun i => y i ⊓ y' i) := by
  obtain ⟨t,ft,tStep⟩ := h
  obtain ⟨r,fr,rStep⟩ := k
  refine ⟨_,ft.meet fr,?_⟩
  filter_upwards [tStep,rStep] with i hi ki
  obtain ⟨v,w,vx,wy,vt,wt⟩ := hi
  obtain ⟨v',w',vx',wy',vr,wr⟩ := ki
  rw [vx,wy,vx',wy', ← PhA.meet, ← PhP.meet]
  refine ⟨_,_,rfl,rfl,fun b => ?_,fun a b => ?_⟩
  · unfold evalA at *
    rw [ArithmeticPresentation.eval_meet, vt, vr]

  · unfold evalP at *
    rw [ArithmeticPresentation.eval_meet, wt, wr]


lemma Compat.gate (h : Compat d x y) (M : FixedLaurentProgram X) (hm : ∀ n b, Onto (M n b))
    (hc : M.HasUniformCost j f)
    (ha : ∀ᶠ i in f.V,
      (x i).push _ _ (fun b => (hm (f.n i) b).run (arch j f i b) (s.z i b)) = x' i)
    (hp : ∀ i, (y i).push _ _
      (fun b => (hm (f.n i) b).run (d.lamp.π i b) (d.point false i b)) = y' i)
    (same : ∀ a i b, Laurent.run (d.lamp.π i b) (d.point a i b) (M (f.n i) b) =
      Laurent.run (d.lamp.π i b) (d.point false i b) (M (f.n i) b)) :
    Compat d x' y' := by
  obtain ⟨t,ft,tStep⟩ := h
  refine ⟨_,ft.gate M hm hc,?_⟩
  filter_upwards [tStep,ha] with i hi ai
  obtain ⟨v,w,vx,wy,vt,wt⟩ := hi
  rw [← ai, ← hp, vx, wy, ← Rep.push_lat, ← ValuedPresentation.push_lat]
  refine ⟨_,_,rfl,rfl,fun b => ?_,fun a b => ?_⟩
  · unfold evalA at *
    rw [ArithmeticPresentation.eval_push, vt]

  · unfold evalP at *
    simp only [ArithmeticPresentation.eval_push, wt, same a]


omit [HasFullValueGroup] [Sound] [ValuedLatticeLaws] in
private lemma tipped_limit (j : CalibrationProblem p) (t : ℝ) (n) :
    Tendsto (j.tipped t n) cloud (𝓝 t) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  exact squeeze_zero (fun _ => abs_nonneg _) (j.tipped_close t n)
    (by simpa only [zero_div] using (j.plan.t_small n).div_const 2)

lemma Compat.shift (h : Compat d x y) (t : ℝ) :
    Compat d (fun i => shift (x i) t) (fun i => shift (y i) t) := by
  have hm : ∀ n b, Onto ((j.reward t n b).val • (1 : Matrix (X n b) (X n b) (Laurent Key))) := by
    intro n b
    exact Onto.of_inverse ((j.reward t n b)⁻¹.val • 1) (by simp [smul_smul])
  apply h.gate _ hm
  · intro ε hε
    refine .of_forall fun i => .of_forall fun b => ?_
    simp only [CalibrationProblem.reward_val]
    exact (Laurent.Paid.one.shift _).mono (j.common_pos hε ..).le
  · refine .of_forall fun i => PhA.scalar _ (s.rewardArch t i) ?_ (fun b => ?_) _
    · change Tendsto (fun b => j.plan.t _ b * _) _ _
      simpa only [s.log_reward] using tipped_limit j t (f.n i)
    · rw [Laurent.run_smul, s.eval_reward, Laurent.run_one]
  · refine fun i => PhP.scalar _ (d.rewardLoc t i) ?_ (fun b => ?_) _
    · change Tendsto (fun b => j.T _ b * _) _ _
      simpa only [d.log_reward] using tipped_limit j t (f.n i)
    · rw [Laurent.run_smul, d.eval_reward, Laurent.run_one]
  · intros
    simp only [Laurent.run_smul, d.eval_reward, Laurent.run_one]

omit [Sound] [ValuedLatticeLaws] in
lemma compat_origin (d : PairedEvaluations u s) (X : Rack) :
    Compat d (X := X) (fun _ => origin _ _) (fun _ => originₚ _ _) := by
  refine ⟨_,funded_pulse j f
    (.atom (fun _ _ => 0) (by simpa using Plan.Budget.zero)),?_⟩
  refine .of_forall fun i => ⟨Rep.origin .., ValuedPresentation.origin .., rfl,rfl,
    fun b => ?_,fun a b => ?_⟩
  · simp only [evalA, ArithmeticPresentation.eval_leaf, pulse_eval, ← Gen.wire_pulse]

  · simp only [evalP, ArithmeticPresentation.eval_leaf, pulse_eval, ← Gen.wire_pulse]


lemma Compat.clip (h : Compat d x y) (R : ℝ) :
    Compat d (fun i => clip (x i) (origin ..) R) (fun i => clip (y i) (originₚ ..) R) :=
  (h.inf ((compat_origin ..).shift R)).sup ((compat_origin ..).shift (-R))

end OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry.ExpressionPresentations
section

/-!
# Lattice presentations of expressions

We construct, for each archimedean expression, a compatible family of
nonarchimedean lattices and a uniform strip bound.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry

open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.Calibration Presentation Sampling ThermalPrice MetricComparison Matrix Filter

variable {p : ℕ} [Fact p.Prime]
variable [HasFullValueGroup] {u : LocalPriceExtension p} {j : CalibrationProblem p} {f : SelectedScales j.plan} {w : Waist j.plan}
  {s : ArchimedeanPhases j f w} {d : PairedEvaluations u s} {a : Bool} {X : Rack}

open ShiftedLattice Circuit Pairing

/-- No problem changing the mild-growth scale by a constant. -/
private lemma mildP (d : PairedEvaluations u s) (i : f.I) {r : ℕ → ℝ}
    (h : (f.env i ()).Mild (fun b => r b / j.plan.t (f.n i) b)) :
    (localEnvironment d i).Mild (fun b => r b / j.T (f.n i) b) := by
  intro a ha c hc
  have hH := j.plan.h_pos (f.n i)
  have hp := div_pos (mul_pos hc hH) (Real.rpow_pos_of_pos hH a)
  filter_upwards [h a ha _ hp] with b hb
  rw [CalibrationProblem.T, Real.mul_rpow (j.plan.t_pos ..).le hH.le, ← div_div,
    ← mul_div_assoc, div_le_iff₀ hH, mul_right_comm]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hH _)).mp hb

variable [Sound] [HasCellAction] (d)

private lemma input (o : Atom f w X) :
    ∃ y, Compat d (X := X) (fun i => (o.input i ()).val) y := by
  classical
  let play (i : f.I) := Plays f X o.lay i () (o.input i ())
  let rep (i) (h : play i) : ValuedPresentation (localEnvironment d i) (X (f.n i)).bulk (X (f.n i)) :=
    ValuedPresentation.ofGen (W := localEnvironment d i) (d := (X (f.n i)).bulk) (X (f.n i)) (fun b => Gen.pulse (o.lay (f.n i) b))
      (ValuedPresentation.origin (localEnvironment d i) (X (f.n i))).dim (mildP d i h.mild)
  refine ⟨(fun i => if h : play i then (rep i h).lat else originₚ ..),
    _, funded_pulse j f o.snug, ?_⟩
  filter_upwards [o.plays] with i hi
  exact ⟨_,rep i (hi ()), (hi ()).lat.symm, dite_eq_left (hi ()), fun b => by
    simp only [evalA, ArithmeticPresentation.eval_leaf, pulse_eval], fun a b => by
    simp only [evalP, ArithmeticPresentation.eval_leaf, pulse_eval]; rfl⟩

omit [HasFullValueGroup] in
lemma runVal {ι : Type} {W : Env ι} {A : ThermalReg W.thermalScale} (g : (GateSystem.Gate A A)) (x : Presentation.Cell W A) :
    (run g x).val = x.val.push _ g.mat g.surj := by
  rw [Presentation.Cell.run_val, MatrixIso.act, Lat.rescale_self]

variable [ValuedLatticeLaws]

private lemma atom (o : Atom f w X) :
    ∃ y, Compat d (X := X) (fun i => (o.val i () (s.θ i)).val) y := by
  obtain ⟨y,h⟩ := input d o
  have hm n b : Onto (fixedSeedProgram o.gate n b) :=
    Onto.of_inverse _ (seedMap (o.gate n b)).val_inv
  refine ⟨_,h.gate _ hm (common_seed f o.binds.1) ?_ (fun _ => rfl)
    (fun _ _ _ => d.run_seed ..)⟩
  filter_upwards [o.binds.2] with i hi
  rw [Atom.val, runVal]
  exact Lat.push_congr _ ((hi () (s.θ i)).mono fun _ hb => (s.run_seed ..).trans hb.symm)

private lemma term (t : Term (Atom f w X)) :
    ∃ y, Compat d (X := X)
      (fun i => (t.read (fun o : Atom f w X => o.val i () (s.θ i))).val) y := by
  induction t with
  | leaf o r =>
    obtain ⟨y,h⟩ := atom d o
    exact ⟨_,h.shift r⟩
  | sup _ _ ih ik =>
    obtain ⟨_,h⟩ := ih
    obtain ⟨_,k⟩ := ik
    exact ⟨_,h.sup k⟩
  | inf _ _ ih ik =>
    obtain ⟨_,h⟩ := ih
    obtain ⟨_,k⟩ := ik
    exact ⟨_,h.inf k⟩

def archimedeanPresentation (s : ArchimedeanPhases j f w) (x : Expr f w X) : ArchimedeanLattices j f X :=
  fun i => (x.sample i () (s.θ i)).val

omit [HasFullValueGroup] [ValuedLatticeLaws] in
lemma archimedeanPresentation_strip (s : ArchimedeanPhases j f w) (x : Expr f w X) (i) :
    Strip (archimedeanPresentation s x i) (origin ..) x.width :=
  x.strip_sample i () (s.θ i)

lemma compile (x : Expr f w X) :
    ∃ y, Compat d (archimedeanPresentation s x) y ∧ ∀ i, Strip (y i) (originₚ ..) x.width := by
  obtain ⟨y,h : Compat d (archimedeanPresentation s x) _⟩ := term d x.term
  have k := h.clip x.width
  rw [show (fun i => clip (archimedeanPresentation s x i) (origin ..) x.width) = archimedeanPresentation s x from
    funext fun i => (archimedeanPresentation_strip s x i).clip_eq] at k
  exact ⟨_,k,fun _ => clip_strip _ _ x.sealed.1⟩

def localPresentation (x : Expr f w X) : LocalLattices d X := (compile d x).choose

lemma presentations_compatible (x : Expr f w X) :
    Compat d (archimedeanPresentation s x) (localPresentation d x) := (compile d x).choose_spec.1

lemma localPresentation_strip (x : Expr f w X) (i) :
    Strip (localPresentation d x i) (originₚ ..) x.width := (compile d x).choose_spec.2 i

end OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry

end
end
