import Conjectures.Erdos.Oai14Beal.RatePart01
import Conjectures.Erdos.Oai14Beal.CalibrationPart01
import Conjectures.Erdos.Oai14Beal.CalibrationPart02
import Conjectures.Erdos.Oai14Beal.ProfilePart01
import Conjectures.Erdos.Oai14Beal.Rate
import Conjectures.Erdos.Oai14Beal.SectorTapPart01
import Conjectures.Erdos.Oai14Beal.WidthPart01
import Conjectures.Erdos.Oai14Beal.WindowPricePart01
import Mathlib.Data.Multiset.Fintype
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.LinearCombination

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/Calibration/State.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Calibration
open WindowPrice Spectral
open Real NumberField
open scoped Kronecker Classical BigOperators

variable {K : Type} [Field K] [NumberField K]

structure State (s : Input K) (q : ℕ) (A : Type) where
  P : Packet K q (A × Letter s.m)

  B : Matrix A A (𝓞 K)

  d : A → ℝ

  old : A → Multiset (Slot K)

  κ : ℝ
  κ_pos : 0 < κ

  top : ℝ

variable {s : Input K}

def currentSlots (s : Input K) (D : Band) (i : Letter s.m) : Multiset (Slot K) :=
  (Finset.univ.filter (fun τ => i = .inl (.inl (s.slot τ)))).val.map fun τ => ⟨τ, D⟩

namespace State

variable {q : ℕ} {A : Type} (S : State s q A)

def band : Band := s.band.scale S.κ S.κ_pos

def oldSlots (j : A × Letter s.m) : Multiset (Slot K) :=
  S.old j.1

def newSlots (j : A × Letter s.m) : Multiset (Slot K) :=
  currentSlots s S.band j.2

variable [Fintype A]

def denom : ℝ := S.P.angle.ω * q * Fintype.card A

def oldMarks : Test K S.P.env :=
  S.P.markers S.oldSlots S.top

def newMarks : Test K S.P.env :=
  S.P.markers S.newSlots S.top

def marks : Test K S.P.env :=
  S.oldMarks + S.newMarks

def taps (a : Act K s.m) : Test K S.P.env :=
  S.P.taps (S.B ⊗ₖ a.mat) (fun j => S.d j.1 + a.h j.2)

def reserve (a : Act K s.m) (m : ℕ) (H : ℝ) : Test K S.P.env :=
  S.P.taps (S.B ⊗ₖ a.mat) (fun _ => H) m

def resCost (a : Act K s.m) (m : ℕ) (H : ℝ) : ℝ :=
  𝔼 x : A, ∑ i, (H - (S.d x + a.h i)) * (Module.finrank ℚ K * log m)

def h : ℝ := 𝔼 x : A, (Multiset.card (S.old x) : ℝ)

def width : ℝ :=
  𝔼 x : A, (S.P.leaf (x, .inl (.inr 0))).width

def budget : ℝ :=
  2 * s.band.len * S.top *
    (Fintype.card (Letter s.m) * S.h + Module.finrank ℚ K)

def b : ℝ :=
  2 * Module.finrank ℚ K * S.width - 2 * s.band.len * S.h

structure Regular (g : Rate) (ε : ℝ) : Prop where
  d_bounds (x : A) : S.d x ∈ Set.Icc 0 (g.r 12000)
  top : S.top = g.r 200000
  q_lo : g.n 10000000 ≤ q
  q_hi : q ≤ g.n 100000000
  eta : S.P.angle.η = g.r (-1000000000)
  width_le (i) : (S.P.leaf i).width ≤ g.r 510000
  width_flat (x : A) (i j : Coord s.m) :
    (S.P.leaf (x, .inl i)).width = (S.P.leaf (x, .inl j)).width
  shaped (i) : (S.P.leaf i).Shaped ε
  count (x : A) : Multiset.card (S.old x) ≤ g.n 12000
  len (x : A) (z : Slot K) : z ∈ S.old x → z.band.len = s.band.len
  freq (x : A) (z : Slot K) : z ∈ S.old x →
    z.band.lo / S.κ ∈ Set.Icc (exp (g.r 49000)) (exp (g.r 70000))

end State

end OAI.NumberTheory.Beal.Calibration

end
end
end

/- OAI/NumberTheory/Beal/Calibration/StateIdentities.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Calibration
open WindowPrice Spectral
open Real NumberField
open scoped Kronecker Classical BigOperators

variable {K : Type} [Field K] [NumberField K]

theorem sum_currentSlots (s : Input K) (D : Band)
    {M : Type*} [AddCommMonoid M] (f : Letter s.m → Slot K → M) :
    ∑ i, ((currentSlots s D i).map (f i)).sum =
      ∑ τ : Gal(K/ℚ), f (.inl (.inl (s.slot τ))) ⟨τ,D⟩ := by
  simp only [currentSlots, Multiset.map_map]
  change ∑ i, ∑ τ ∈ Finset.univ.filter (fun τ => i = Sum.inl (.inl (s.slot τ))),
    f i ⟨τ,D⟩ = _
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

namespace State

variable {s : Input K} {q : ℕ} {A : Type} [Fintype A] (S : State s q A)

theorem denom_pos [Nonempty A] (hq : 0 < q) : 0 < S.denom :=
  mul_pos (mul_pos S.P.angle.omega_pos (by positivity)) (by positivity)

theorem newMarks_eq_sum :
    S.newMarks = ∑ x : A, ∑ τ : Gal(K/ℚ),
      S.P.marker (x, .inl (.inl (s.slot τ))) ⟨τ,S.band⟩ S.top := by
  unfold newMarks Packet.markers
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ =>
    sum_currentSlots s S.band (fun i z => S.P.marker (x,i) z S.top)

end State
end OAI.NumberTheory.Beal.Calibration

end
end
end

/- OAI/NumberTheory/Beal/Calibration/TaperDefinitions.lean -/
section
section

namespace OAI.NumberTheory.Beal.Calibration
open Spectral WindowPrice NumberField Filter
open scoped BigOperators

variable {K : Type} [Field K] [NumberField K]

def Taper (s : Input K)
    (cost : ∀ {X : Type} [Finite X] [Nonempty X] {e : Cone.Env X}, Test K e → ℝ) : Prop :=
  ∃ m : ℕ, m ≠ 0 ∧
  ∀ᶠ g : Rate in atTop, ∀ D : ℕ, D ≠ 0 → m ∣ D →
    ∀ {q : ℕ} {A : Type} [Fintype A] [Nonempty A] (S : State s q A)
      {ε U t : ℝ}, ε ≤ 1 → S.Regular g ε →
      (∃ n : ℕ, (D : 𝓞 K) ∣ S.P.stage.δ ^ n) →
      0 ≤ t → t ≤ U → U ≤ g.r 12000 →
      let a := Act.pure s U t
      let H := g.r 500000
      cost (S.oldMarks + S.taps a + S.reserve a (D^2) H) / S.denom
        - S.resCost a (D^2) H
        + (2:ℝ) * Module.finrank ℚ K * s.band.len * (S.top - (𝔼 x, S.d x) - t)
        - g.r (-10000)
      ≤ cost (S.marks + S.taps a) / S.denom

end OAI.NumberTheory.Beal.Calibration

end
end

/- OAI/NumberTheory/Beal/Calibration/Calibrated.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Calibration
open WindowPrice Spectral
open NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {s : Input K}

namespace State

variable {q : ℕ} {A : Type} [Fintype A] (S : State s q A)

def cost (C : TestPrice K) (T : Test K S.P.env) : ℝ :=
  C.cost T / S.denom

theorem cost_aff (T : Test K S.P.env) : TestPrice.Aff (fun C => S.cost C T) :=
  (TestPrice.Aff.cost T).div_const _

def pureTest (U t : ℝ) : Test K S.P.env :=
  S.marks + S.taps (.pure s U t)

def mixTest (U t : ℝ) (v : FinPlace K) : Test K S.P.env :=
  S.marks + S.taps (.mix s U t v)

structure Good (C : TestPrice K) (U t : ℝ) (small : Finset (FinPlace K))
    (g : Rate) (ε : ℝ) (m : ℕ) : Prop extends S.Regular g ε where
  pure :
    S.cost C (S.pureTest U (t - s.band.width)) ≤
      S.cost C (S.pureTest U t) -
        s.band.width * (2 * S.b - Module.finrank ℚ K * (s.j + 2 * s.band.len)) + ε
  mixed (v) : v ∈ small →
    S.cost C (S.mixTest U t v) ≤
      S.cost C (S.pureTest U t) +
        Module.finrank ℚ K * (2 * s.band.len * t + (s.flag v).w * s.S v) + ε
  pureBare :
    S.cost C (S.taps (.pure s U t)) ≤
      S.cost C (S.pureTest U t) - S.budget + g.r 40000
  mixedBare (v) : v ∈ small →
    S.cost C (S.taps (.mix s U t v)) ≤
      S.cost C (S.pureTest U t) - S.budget + g.r 40000
  sharp :
    S.cost C (S.oldMarks + S.taps .idle) +
        S.resCost .idle m (g.r 500000) ≤
      S.cost C (S.oldMarks + S.taps .idle + S.reserve .idle m (g.r 500000)) + ε

end State

def Calibrated (s : Input K) (C : TestPrice K) : Prop :=
  ∀ (U t : ℝ), s.band.width < t → t < U →
  (∀ v, (s.flag v).w / 2 < t) →
  (∀ v, t + (s.flag v).w / 2 < U) →
  ∀ (small : Finset (FinPlace K)) (M : ℕ), 0 < M →
  ∀ᶠ r : Rate in atTop, ∀ᶠ g : Rate in atTop,
    ∃ (q : ℕ) (A : Type) (_ : Fintype A) (_ : Nonempty A)
      (S : State s q A) (m : ℕ),
      0 < m ∧ M ∣ m ∧ S.Good C U t small g (r.r (-500)) m

end OAI.NumberTheory.Beal.Calibration

end
end
end

/- OAI/NumberTheory/Beal/Calibration/StateBounds.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Calibration.State
open WindowPrice Spectral
open Real NumberField
open scoped Kronecker Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type}
variable [Fintype A] (S : State s q A)

theorem oldMarks_eq_sum :
    S.oldMarks =
      ∑ x : A, ∑ z : S.old x, ∑ i : Letter s.m, S.P.marker (x,i) z S.top := by
  unfold oldMarks Packet.markers
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => congrArg Multiset.sum
    (Multiset.map_univ (S.old x) (fun z => S.P.marker (x,i) z S.top)).symm

theorem oldMarks_pure : S.oldMarks.Pure := S.P.markers_pure _ _
theorem newMarks_pure : S.newMarks.Pure := S.P.markers_pure _ _
theorem marks_pure : S.marks.Pure := (Test.all_add ..).mpr ⟨S.oldMarks_pure,S.newMarks_pure⟩

theorem taps_taps (a : Act K s.m) : (S.taps a).Taps := S.P.taps_taps _ _ _
theorem reserve_taps (a : Act K s.m) (m : ℕ) (H : ℝ) :
    (S.reserve a m H).Taps := S.P.taps_taps _ _ _

theorem sum_eq_denom (f : A → ℝ) :
    (∑ x, S.P.angle.ω * q * f x) = S.denom * 𝔼 x, f x := by
  rw [← Finset.mul_sum, ← Fintype.card_mul_expect, ← mul_assoc]
  rfl

theorem h_nonneg : 0 ≤ S.h :=
  Finset.expect_nonneg fun _ _ => Nat.cast_nonneg _

theorem width_nonneg : 0 ≤ S.width := Finset.expect_nonneg fun _ _ => Leaf.width_nonneg _

namespace Regular

variable {S} {g : Rate} {ε : ℝ} (hr : S.Regular g ε)
include hr

omit [Fintype A] in
theorem q_pos : 0 < q := (g.n_pos _).trans_le hr.q_lo
omit [Fintype A] in
theorem top_pos : 0 < S.top := hr.top ▸ g.r_pos _
theorem denom_pos [Nonempty A] : 0 < S.denom := S.denom_pos hr.q_pos

theorem h_le [Nonempty A] : S.h ≤ g.r 12000 := by
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  exact (Nat.cast_le.mpr (hr.count x)).trans_eq (g.cast_n _)

theorem avg_width_le [Nonempty A] : S.width ≤ g.r 510000 :=
  Finset.expect_le Finset.univ_nonempty fun _ _ => hr.width_le _

end Regular

end OAI.NumberTheory.Beal.Calibration.State

end
end
end

/- OAI/NumberTheory/Beal/Calibration/TreeMove.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Calibration.Tree

open Real NumberField
open scoped BigOperators Classical Kronecker

variable {K : Type} [Field K] [NumberField K]

open Spectral Filter
variable {m : ℕ}

def inc : Letter m → ℕ := Sum.elim (fun _ => 2) (fun _ => 1)

def shift (D : ℕ) (i : Letter m) : ℝ := 2 * (inc i * log D)

theorem shift_eq (D : ℕ) (i : Letter m) :
    shift D i = 4 * log D + Act.logScale (-2 * log D) i := by
  cases i <;> simp only [shift, inc, Act.logScale, Sum.elim_inl, Sum.elim_inr] <;>
    push_cast <;> ring

structure Move (s : Input K) (D : ℕ) where
  act : Act K s.m
  vol : act.Vol (-2 * log D)
  mark : Bool
  t : ℝ
  unit : IsUnit act.mat
  cover : mark = true → ∀ i j, act.mat⁻¹ (.inl i) j ≠ 0 → t ≤ act.h j

namespace Move

variable {s : Input K} {D : ℕ}
variable (a : Move s D) (b : Band)

def active (τ : Gal(K/ℚ)) : Finset (Letter s.m) :=
  if a.mark then {.inl (.inl (s.slot τ))} else ∅

def frame : Frame K (Letter s.m) Gal(K/ℚ) where
  mat := a.act.mat
  h := a.act.h
  scale := shift D
  len σ i := 4 * log D + a.vol.len σ i
  lo := a.vol.lo
  rank := a.vol.rank
  reb τ :=
    { slot := ⟨τ,b⟩
      active := a.active τ
      f := fun _ => a.t
      F := a.act.mat⁻¹
      C := 1
      D := 1 }

theorem sound : (a.frame b).Sound where
  unit := a.unit
  diag := a.vol.diag
  tri := a.vol.tri
  total := by
    intro σ
    simp only [frame, shift_eq, Finset.sum_add_distrib, a.vol.total]
  rebate := by
    intro τ
    simp only [frame]
    constructor <;> dsimp
    · exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp a.unit)
    · exact one_mul _
    · simp [Matrix.one_apply]
    · simp [Matrix.one_apply]
    · intro i hi
      by_cases h : a.mark
      · simp [active, h] at hi
        subst i; apply a.cover h
      · simp [active, h] at hi
  norm_sq := by
    intro σ i
    simp only [frame, shift_eq, mul_add, exp_add]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (a.vol.norm_sq σ i) (exp_pos _).le)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem slots (i : Letter s.m) :
    (a.frame b).slots i = if a.mark then currentSlots s b i else 0 := by
  by_cases h : a.mark
  · simp only [Frame.slots, frame, active, h, ite_true, Finset.mem_singleton, currentSlots]
    rw [← Finset.sum_filter]
    refine Eq.trans ?_ (Multiset.sum_map_singleton _)
    rw [Multiset.map_map]
    rfl
  · simp [Frame.slots, frame, active, h]

section Galois
variable [IsGalois ℚ K]

theorem count :
    (∑ i, ((a.frame b).slots i).card) =
      if a.mark then Module.finrank ℚ K else 0 := by
  simp only [Frame.card_slots]
  rw [Finset.sum_comm]
  have : Fintype.card Gal(K/ℚ) = Module.finrank ℚ K :=
    (Nat.card_eq_fintype_card.symm.trans (IsGalois.card_aut_eq_finrank _ _))
  by_cases h : a.mark <;> simp [frame, active, h, this]

theorem sum_row (top : ℝ) :
    (∑ i, (a.frame b).row top i) =
      Module.finrank ℚ K * (4 * log D) * (∑ i, a.act.h i) + a.vol.pred
        + (if a.mark then 2 * b.len * (top - a.t) * Module.finrank ℚ K else 0) := by
  simp only [Frame.row, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum, Act.Vol.pred, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [frame, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Embeddings.card]
    ring
  · change (∑ i, ∑ j, if i ∈ ((a.frame b).reb j).active then
        2 * b.len * (top - a.t) else 0) = _
    simp only [Frame.active_const, ← Finset.mul_sum, ← Nat.cast_sum, a.count]
    split <;> simp

theorem sum_slope :
    (∑ i, (a.frame b).slope i) =
      Module.finrank ℚ K * (∑ i : Letter s.m, shift D i)
        - (if a.mark then 2 * b.len * Module.finrank ℚ K else 0) := by
  rw [← Fintype.card_mul_expect, Frame.mean_slope _ (a.sound b) b.len (fun _ => rfl),
    mul_sub, mul_left_comm _ (Module.finrank ℚ K : ℝ), mul_left_comm _ (2 * b.len)]
  simp only [Fintype.card_mul_expect, ← Nat.cast_sum, a.count]
  simp [frame, mul_ite]

end Galois

structure Small (g : Rate) : Prop where
  h (i) : |a.act.h i| ≤ g.r 1
  len (σ i) : |4 * log D + a.vol.len σ i| ≤ g.r 1
  rebate : |a.t| ≤ g.r 1

theorem small_eventually : ∀ᶠ g in atTop, a.Small g := by
  filter_upwards [eventually_all.mpr (fun i => Rate.big_r |a.act.h i|),
    eventually_all.mpr (fun σ => eventually_all.mpr (fun i =>
      Rate.big_r |4 * log D + a.vol.len σ i|)), Rate.big_r |a.t|] with g h l r
  exact ⟨h,l,r⟩

def idle (s : Input K) (D : ℕ) : Move s D where
  act := .idle
  vol := Act.idleVol _
  mark := false
  t := 0
  unit := Act.idle_unit
  cover := by simp

def neg {U t : ℝ} {T : Trans s} (v : (Act.neg s U t T).Vol (-2 * log D)) :
    Move s D where
  act := .neg s U t T
  vol := v
  mark := false
  t := 0
  unit := Act.neg_unit ..
  cover := by simp

def pure {U t : ℝ} (htu : t ≤ U) (v : (Act.pure s U t).Vol (-2 * log D)) :
    Move s D where
  act := .pure s U t
  vol := v
  mark := true
  t := t
  unit := Act.pure_unit ..
  cover := by
    rintro _ i ((j|j)|j) h
    · exact htu
    · exact le_rfl
    · exfalso; apply h
      have hh := congrArg (fun M => M (Sum.inl i) (Sum.inr j))
        (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (Act.pure_unit s U t)))
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, Act.pure, Act.xOnly, Matrix.one_apply] using hh

def mix {U t : ℝ} {v : OAI.NumberTheory.Transcendence.Arith.FinPlace K}
    (ht : 0 ≤ t - (s.flag v).w / 2) (htu : t + (s.flag v).w / 2 ≤ U)
    (V : (Act.mix s U t v).Vol (-2 * log D)) : Move s D where
  act := .mix s U t v
  vol := V
  mark := true
  t := 0
  unit := Act.mix_unit ..
  cover := fun _ _ j _ => (Act.mix_h_mem s v ht htu j).1

end Move

end OAI.NumberTheory.Beal.Calibration.Tree

end
end
end

/- OAI/NumberTheory/Beal/Calibration/Polar.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Calibration
open Matrix NumberField Real
open Spectral OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K]
open WindowPrice

def State.resNet {s : Input K} {q : ℕ} {A : Type} [Fintype A]
    (S : State s q A) (C : TestPrice K) (a : Act K s.m) (m : ℕ) (H : ℝ) : ℝ :=
  S.cost C (S.oldMarks + S.taps a + S.reserve a m H) - S.resCost a m H

def Polar (s : Input K) (C : TestPrice K) : Prop :=
  ∀ {q : ℕ} [NeZero q] {A : Type} [Fintype A] [Nonempty A]
    (S : State s q A) (U t : ℝ) (T : Trans s) (m M : ℕ) (H : ℝ),
    0 ≤ t → t ≤ U → (∀ x, S.d x + U ≤ H) → M ≠ 0 → m * T.N ∣ M →
    2 * S.resNet C .idle M H + (U-t) * 2 * Module.finrank ℚ K * log T.N ≤
      S.resNet C (.pure s U t) m H + S.cost C (S.oldMarks + S.taps (.neg s U t T))

end OAI.NumberTheory.Beal.Calibration

end
end
end

/- OAI/NumberTheory/Beal/Calibration/MarkerBounds.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal
open WindowPrice Spectral
open Real NumberField
open scoped Classical BigOperators

theorem WindowPrice.psi_mono_Ioo : MonotoneOn psi (Set.Ioo 0 1) := by
  have h (x : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
      HasDerivAt psi (-log x / (1-x)^2 / 2) x := by
    have hx0 := hx.1
    have h1 : 0 < 1 - x := sub_pos.mpr hx.2
    have X := hasDerivAt_id' x
    have Y := X.const_sub 1
    convert! (((Y.log h1.ne').const_sub (1 - eulerMascheroniConstant)).sub
      ((X.mul (X.log hx0.ne')).div Y h1.ne')).div_const 2 using 1
    simp only [Pi.mul_apply]
    field_simp
    ring
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo _ _)
    (f' := fun x => -log x / (1-x)^2 / 2)
  · exact fun x hx => (h x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (h x (interior_subset hx)).hasDerivWithinAt
  · intro x hx
    obtain ⟨a,b⟩ := interior_subset hx
    exact div_nonneg (div_nonneg (neg_nonneg.mpr (log_nonpos a.le b.le))
      (sq_nonneg _)) (by norm_num)

theorem Spectral.theta_eq_psi (D : Band) :
    theta D = psi (D.lo / D.hi) - log (2 * π * exp 1) / 2 := by
  unfold theta psi
  dsimp only
  set q := D.hi / D.lo
  have h : 1 < q := (one_lt_div D.pos).mpr D.lt
  have p : 0 < q := zero_lt_one.trans h
  have p' := sub_pos.mpr h
  rw [← show q⁻¹ = D.lo / D.hi from inv_div ..]
  rw [show 1-q⁻¹ = (q-1)/q by field_simp, log_div p'.ne' p.ne', log_inv]
  field_simp
  ring

theorem WindowPrice.psi_le_of_len {D E : Band} (h : D.len ≤ E.len) :
    psi (E.lo / E.hi) ≤ psi (D.lo / D.hi) := by
  have m (I : Band) : I.lo / I.hi ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨div_pos I.pos I.hi_pos, (div_lt_one I.hi_pos).mpr I.lt⟩
  apply psi_mono_Ioo (m E) (m D)
  simpa only [Band.exp_len, one_div, inv_div] using
    one_div_le_one_div_of_le (exp_pos _) (exp_le_exp.mpr h)

namespace Angle
variable (a : Angle) (D : Band)

theorem leaf_width_crude : (a.leaf D).width ≤ 3 / D.lo := by
  calc
    _ ≤ 1 / (a.leaf D).lo := sub_le_self _ (one_div_nonneg.mpr (a.leaf D).hi_pos.le)
    _ ≤ _ := by
      rw [div_le_div_iff₀ (a.leaf D).pos D.pos, leaf_lo, ← mul_assoc]
      gcongr
      · exact D.pos.le
      · linarith [a.small]

theorem leaf_width_sub :
    (a.leaf D).width - 2 * D.width ∈ Set.Icc 0 (6 * a.η / D.lo) := by
  have d := D.pos
  have e := D.hi_pos
  have ha := a.pos
  have hm : 0 < 1-a.η := by linarith [a.small]
  rw [show (a.leaf D).width - 2 * D.width =
      2/(1-a.η) * a.η / D.lo + 2/(1+a.η) * a.η / D.hi by
        rw [Band.width, Band.width, leaf_lo, leaf_hi]; field_simp; ring]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ 3 * a.η / D.lo + 3 * a.η / D.lo := by
      gcongr
      · rw [div_le_iff₀ hm]; linarith [a.small]
      · rw [div_le_iff₀ (by positivity)]; linarith
      · exact D.lt.le
    _ = _ := by ring

end Angle

namespace Calibration.State.Regular

variable {K : Type} [Field K] [NumberField K] {s : Input K} {q : ℕ} {A : Type}
  [Fintype A] {S : State s q A} {g : Rate} {ε : ℝ}
  (hr : S.Regular g ε)
include hr

private theorem fee_marker (i : A × Letter s.m) (z : Slot K) (hlen : z.band.len = s.band.len) :
    S.κ * (S.P.marker i z S.top).fee ≤
      S.P.angle.ω * q *
        (2 * (S.κ * (S.P.angle.leaf z.band).width) *
          ((S.P.leaf i).width + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε))) := by
  let D := S.P.angle.leaf z.band
  have hpsi : psi (D.lo / D.hi) ≤ psi (s.band.lo / s.band.hi) :=
    psi_le_of_len (hlen.ge.trans (S.P.angle.leaf_len_ge z.band))
  rw [theta_eq_psi]
  have hk := S.κ_pos
  have hw := S.P.angle.omega_pos
  have hd := D.width_pos
  refine (mul_le_mul_of_nonneg_left (S.P.fee_marker_le i z S.top (hr.shaped i)) hk.le).trans ?_
  linear_combination (S.κ * 2 * S.P.angle.ω * q * D.width) * hpsi

variable [Nonempty A]

theorem fee_old_le :
    S.κ * S.oldMarks.fee / S.denom ≤
      S.h * (Fintype.card (Letter s.m) *
        (2 * (3 / exp (g.r 49000)) *
          max 0 (g.r 510000 + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε)))) := by
  rw [div_le_iff₀' hr.denom_pos, h, Finset.expect_mul, ← S.sum_eq_denom, S.oldMarks_eq_sum]
  let M := max 0 (g.r 510000 + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε))
  let c := 2 * (3 / exp (g.r 49000)) * M
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  calc
    _ ≤ ∑ _ : S.old x, ∑ _ : Letter s.m, S.P.angle.ω * q * c := by
      refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun i _ =>
        (hr.fee_marker (x,i) z (hr.len x z Multiset.coe_mem)).trans ?_
      have hw := S.P.angle.omega_pos
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hk := S.κ_pos
      have hd := (S.P.angle.leaf z.1.band).width_pos
      apply mul_le_mul_of_nonneg _ _ (by positivity) (le_max_left ..)
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine (mul_le_mul_of_nonneg_left (S.P.angle.leaf_width_crude _) hk.le).trans ?_
        rw [← mul_div_assoc, mul_comm S.κ, ← div_div_eq_mul_div]
        exact div_le_div_of_nonneg_left (by norm_num) (exp_pos _)
          (hr.freq x z Multiset.coe_mem).1
      · exact le_max_of_le_right (add_le_add (hr.width_le _) le_rfl)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Multiset.card_coe, nsmul_eq_mul]
      rw [mul_left_comm _ (S.P.angle.ω * _), mul_left_comm _ (S.P.angle.ω * _)]

theorem fee_new_le [IsGalois ℚ K] :
    S.κ * S.newMarks.fee / S.denom ≤
      Module.finrank ℚ K *
        (2 * (S.P.angle.leaf s.band).width *
          (S.width + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε))) := by
  set C := OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε
  rw [div_le_iff₀' hr.denom_pos, width,
    ← Finset.expect_const (s := (Finset.univ : Finset A)) Finset.univ_nonempty C,
    ← Finset.expect_add_distrib, Finset.mul_expect, Finset.mul_expect,
    ← S.sum_eq_denom, S.newMarks_eq_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [mul_left_comm (S.P.angle.ω * _), ← IsGalois.card_aut_eq_finrank,
    Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun τ _ => (hr.fee_marker _ _ (s.band.len_scale _ S.κ_pos)).trans ?_
  rw [hr.width_flat x _ (.inr 0)]
  dsimp only
  rw [band, S.P.angle.leaf_scale, Band.width_scale, mul_div_cancel₀ _ S.κ_pos.ne']

end Calibration.State.Regular
end OAI.NumberTheory.Beal

end
end
end

/- OAI/NumberTheory/Beal/Calibration/Primed.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Calibration

open WindowPrice Spectral Matrix NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Kronecker Classical BigOperators

variable {K : Type} [Field K] [NumberField K]

section Forms

variable (s : Input K) {M : Type*} [AddCommGroup M]

def cipherVal [Module (𝓞 K) M] (x : Coord s.m → M) (i : XCoord s.m) : M :=
  x (.inl i) - ∑ j, s.L i j • x (.inr j)

def flagVal (v : FinPlace K) (x : Coord s.m → M) (i : Fin 2) : M :=
  ∑ j, (s.flag v).mat i j • x (.inr j)

theorem cipher_mulVec (x : Coord s.m → 𝓞 K) :
    cipher s *ᵥ x = Sum.elim (cipherVal s x) (fun i => x (.inr i)) := by
  rw [cipher, fromBlocks_mulVec, one_mulVec, one_mulVec, zero_mulVec, zero_add, neg_mulVec,
    ← sub_eq_add_neg]
  rfl

theorem cipherFlag_mulVec (v : FinPlace K) (x : Coord s.m → 𝓞 K) :
    cipherFlag s v *ᵥ x = Sum.elim (cipherVal s x) (flagVal s v x) := by
  rw [cipherFlag, fromBlocks_mulVec, one_mulVec, zero_mulVec, zero_add, neg_mulVec,
    ← sub_eq_add_neg]
  refine congrArg (Sum.elim (cipherVal s x)) (funext fun i => ?_)
  simp [mulVec, dotProduct, flagVal]

end Forms

namespace State

variable {s : Input K} {q : ℕ} {A : Type} [Fintype A] (S : State s q A)

def primed (j : A × Fin q) (x : S.P.Assign) (i : Letter s.m) : 𝓞 K :=
  ∑ x', S.B j.1 x' * S.P.out (x', i) j.2 x

def X (j : A × Fin q) (x : S.P.Assign) (i : Coord s.m) : 𝓞 K :=
  S.primed j x (.inl i)

def Z (j : A × Fin q) (x : S.P.Assign) (i : Coord s.m) : 𝓞 K :=
  S.primed j x (.inr i)

def resp (a : Act K s.m) (j : A × Fin q) (x : S.P.Assign) : Letter s.m → 𝓞 K :=
  a.mat *ᵥ S.primed j x

def ask (f : S.P.Assign → 𝓞 K) (h : ℝ) (m : ℕ := 0) : Test K S.P.env :=
  Test.tap ⟨S.P.angle.cut, f, S.P.typed _, m⟩ h

theorem ask_taps (f : S.P.Assign → 𝓞 K) (h : ℝ) (m : ℕ) : (S.ask f h m).Taps := by
  simp [ask, Test.Taps]

@[simp] theorem scale_ask (f : S.P.Assign → 𝓞 K) (h : ℝ) (m : ℕ) (b : ℝ) :
    (S.ask f h m).scale b = S.ask f (b*h) m := Test.scale_run ..

theorem row_eq_resp (a : Act K s.m) (j : A × Fin q) (x : S.P.Assign) (i : Letter s.m) :
    S.P.row ((S.B ⊗ₖ a.mat) (j.1,i)) j.2 x = S.resp a j x i := by
  rw [Packet.row, Fintype.sum_prod_type_right]
  simp only [kroneckerMap_apply, resp, mulVec, dotProduct, primed, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x' _ => by
    rw [mul_comm (S.B _ _), mul_assoc]

theorem packet_taps_eq (a : Act K s.m) (h : A × Letter s.m → ℝ) (m : ℕ) :
    S.P.taps (S.B ⊗ₖ a.mat) h m =
      ∑ j : A × Fin q, ∑ i, S.ask (fun x => S.resp a j x i) (h (j.1,i)) m := by
  rw [Packet.taps, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold Packet.tap
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [← S.row_eq_resp]
  rfl

theorem taps_eq (a : Act K s.m) :
    S.taps a = ∑ j : A × Fin q, ∑ i, S.ask (fun x => S.resp a j x i) (S.d j.1 + a.h i) :=
  S.packet_taps_eq ..

theorem reserve_eq (a : Act K s.m) (m : ℕ) (H : ℝ) :
    S.reserve a m H = ∑ j : A × Fin q, ∑ i, S.ask (fun x => S.resp a j x i) H m :=
  S.packet_taps_eq ..

section
variable (j : A × Fin q) (x : S.P.Assign)

theorem resp_idle : S.resp .idle j x = S.primed j x := one_mulVec _

theorem resp_xOnly (M : Matrix (Coord s.m) (Coord s.m) (𝓞 K))
    (h : Coord s.m → ℝ) :
    S.resp (.xOnly M h) j x = Sum.elim (M *ᵥ S.X j x) (S.Z j x) := by
  simp only [resp, Act.xOnly, fromBlocks_mulVec, zero_mulVec, one_mulVec, add_zero, zero_add]
  rfl

theorem resp_pure (U t : ℝ) :
    S.resp (.pure s U t) j x =
      Sum.elim
        (Sum.elim (cipherVal s (S.X j x)) (fun i => S.X j x (.inr i)))
        (S.Z j x) := by
  rw [Act.pure, resp_xOnly, cipher_mulVec]

theorem resp_mix (U t : ℝ) (v : FinPlace K) :
    S.resp (.mix s U t v) j x =
      Sum.elim
        (Sum.elim
          (cipherVal s (S.X j x + S.Z j x))
          (flagVal s v (S.X j x + S.Z j x)))
        (S.Z j x) := by
  simp only [resp, Act.mix, fromBlocks_mulVec, zero_mulVec, one_mulVec, zero_add]
  rw [← mulVec_add, cipherFlag_mulVec]
  rfl

end

theorem sum_j_denom (f : A → ℝ) :
    (∑ j : A × Fin q, S.P.angle.ω * f j.1) = S.denom * 𝔼 x, f x := by
  rw [← S.sum_eq_denom, Fintype.sum_prod_type]
  simp [mul_assoc, mul_left_comm S.P.angle.ω]

theorem sum_j_const [Nonempty A] (c : ℝ) :
    (∑ _ : A × Fin q, S.P.angle.ω * c) = S.denom * c := by
  simpa only [Finset.expect_const Finset.univ_nonempty] using S.sum_j_denom (fun _ => c)

theorem denom_mul_resCost (a : Act K s.m) (m : ℕ) (H : ℝ) :
    S.denom * S.resCost a m H =
      ∑ j : A × Fin q, ∑ i,
        S.P.angle.ω * ((H - (S.d j.1 + a.h i)) * (Module.finrank ℚ K * Real.log m)) := by
  rw [resCost, ← sum_j_denom]
  simp only [Finset.mul_sum]

end State
end OAI.NumberTheory.Beal.Calibration

end
end
end

/- OAI/NumberTheory/Beal/Calibration/TreeDefinitions.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Calibration.Tree

open Real NumberField
open scoped BigOperators Classical Kronecker

variable {K : Type} [Field K] [NumberField K]

open Spectral WindowPrice

structure Bounds (s : Input K) (D : ℕ) (g : Rate) : Prop where
  letters : (Fintype.card (Letter s.m) : ℝ) ≤ g.r 1
  degree : (Module.finrank ℚ K : ℝ) ≤ g.r 1
  band_lo : |log s.band.lo| ≤ g.r 1
  band_hi : |log s.band.hi| ≤ g.r 1
  band_len : s.band.len ≤ g.r 1
  step : log D ≤ g.r 1

structure Run (s : Input K) (C : TestPrice K) (D : ℕ) (g : Rate) (ε : ℝ) where
  fam : Width.Family K
  good : fam.Good C.cost g D ε
  one : 1 < D
  log_one : 1 ≤ log D
  bounds : Bounds s D g
  width : Width.API C.cost
  sweep : SweepUpper K g C.cost

structure Node (K : Type) [Field K] [NumberField K] (A J : Type) where
  f : Frame K A J
  ix : A → ℕ

variable {s : Input K} {C : TestPrice K} {D : ℕ} {g : Rate} {ε : ℝ}

variable {A J : Type}

def Node.erase (x : Node K A J) : Node K A Empty := ⟨x.f.erase, x.ix⟩

def freq (g : Rate) (l : ℕ) : ℝ :=
  exp ((g.r 10000 - l) * g.r 50000)

def band (s : Input K) (g : Rate) (l : ℕ) : Band :=
  s.band.scale (freq g l) (exp_pos _)

def mgf (g : Rate) [Fintype A] (h : A → ℝ) : ℝ :=
  𝔼 i, exp (g.r (-5200) * ((𝔼 j, h j) - h i))

namespace Run

variable (r : Run s C D g ε)

def root : Node K Unit Empty where
  ix _ := g.n 500000
  f := .root (g.r 11000) (2 * (r.fam.leaf (g.n 500000)).width)

variable (l : ℕ)
variable [Fintype A] [DecidableEq A] [Fintype J]
variable (x : Node K A J)

def data : SweepData K r.fam.q A J where
  P := r.fam.packet x.ix
  B := x.f.mat
  h := x.f.h
  top := g.r 200000
  slots := x.f.slots
  reb := x.f.reb
  len := x.f.len
  lo := x.f.lo
  rank := x.f.rank
  base := (𝔼 a, x.f.h a) - g.r 6000

def denom (A : Type) [Fintype A] : ℝ :=
  r.fam.angle.ω * r.fam.q * Fintype.card A

def price : ℝ := C.cost (r.data x).test / r.denom A

def gap : ℝ := r.price x - x.f.pred (g.r 200000)

structure Valid : Prop where
  level : l ≤ g.n 10000
  sound : x.f.Sound
  ix (a) : x.ix a ∈ Set.Icc (g.n 500000) (g.n 500000 + 2 * l)
  scale (a) : x.f.scale a = 2 * (r.fam.leaf (x.ix a)).width
  tags : ∃ tag : J → ℕ, (∀ j, tag j < l ∧ (x.f.reb j).slot.band = band s g (tag j)) ∧
    Function.Injective (fun j => (tag j, (x.f.reb j).slot.σ))
  len (σ a) : |x.f.len σ a - 2 * (r.fam.leaf (g.n 500000)).width| ≤ l * g.r 1
  h (a) : |x.f.h a - g.r 11000| ≤ l * g.r 1
  rebate (j a) : |(x.f.reb j).f a - g.r 11000| ≤ l * g.r 1
  moment : mgf g x.f.h ≤ exp (l * g.r (-10100))

def snap : State s r.fam.q A where
  P := r.fam.packet (fun i => x.ix i.1 + inc i.2)
  B := x.f.mat
  d := x.f.h
  old := x.f.slots
  κ := freq g l
  κ_pos := exp_pos _
  top := g.r 200000

def child (a : Move s D) : Node K (A × Letter s.m) (J ⊕ Gal(K/ℚ)) where
  ix i := x.ix i.1 + inc i.2
  f := x.f.tensor (a.frame (r.snap l x).band)

def refPrice : ℝ :=
  Fintype.card (Letter s.m) * r.price x +
  (𝔼 j, x.f.h j) * Module.finrank ℚ K * (∑ i : Letter s.m, shift D i)

def heights : Set ℝ :=
  {y | ∃ (A J : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Nonempty A) (_ : Fintype J)
      (x : Node K A J), r.Valid l x ∧ y = r.gap x}

structure Chosen : Prop extends r.Valid l x where
  room : l < g.n 10000
  next (y : ℝ) : y ∈ r.heights (l+1) → y ≤ r.gap x + g.r (-2000)

end Run

variable [Fintype A] {q : ℕ} (S : State s q A)

def Move.test (a : Move s D) : Test K S.P.env :=
  (if a.mark then S.marks else S.oldMarks) + S.taps a.act

def Move.charge (a : Move s D) : ℝ :=
  S.b * (∑ i, a.act.h i) + a.vol.pred +
  if a.mark then 2 * Module.finrank ℚ K * s.band.len * (S.top - (𝔼 x, S.d x) - a.t)
  else 0

structure Sharp (C : TestPrice K) (D : ℕ) (g : Rate) (ε base : ℝ) : Prop extends S.Regular g ε where
  dvd_pow : ∃ n : ℕ, (D : 𝓞 K) ∣ S.P.stage.δ ^ n
  lower : base - g.r (-1500) ≤ S.resNet C .idle (D^2) (g.r 500000)
  upper (a : Move s D) (ha : a.Small g) :
    S.cost C (a.test S) ≤ base + a.charge S + g.r (-1500)
  bare (a : Move s D) (ha : a.Small g) (hm : a.mark = true) :
    S.cost C (S.taps a.act) ≤ base + a.charge S - S.budget + g.r 30000

end OAI.NumberTheory.Beal.Calibration.Tree

end
end
end

/- OAI/NumberTheory/Beal/Calibration/Fee.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Calibration.State

open WindowPrice Spectral
open Real NumberField Filter

variable {K : Type} [Field K] [NumberField K] (s : Input K)

theorem eventually_old_fee :
    ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
      (S : State s q A) {ε : ℝ}, S.Regular g ε → ε ≤ 1 →
        S.κ * S.oldMarks.fee / S.denom ≤ g.r (-10000000) := by
  filter_upwards [Rate.big_n (Fintype.card (Letter s.m)),
    Rate.big_r (OAI.NumberTheory.ABC.logRootDiscriminant K), Rate.big_r (theta s.band)] with
    g hcard hdisc htheta q A _ _ S ε hr hε
  refine hr.fee_old_le.trans ?_
  exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.zero g) (h_nonneg S)) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 12000) (Eq.refl true)) (Regular.h_le hr))) (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.natNN g (Fintype.card (Letter s.m))) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.viaN (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true))) (Rate.Ladder.Helper.nToLe (Fintype.card (Letter s.m)) (g.n 1) hcard))) (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.lit g 2) (Rate.Ladder.Fits.div (Rate.Ladder.Fits.lit g 3) (Rate.Ladder.Fits.exp (Rate.Ladder.Fits.home g (Int.ofNat 49000) (Eq.refl true))))) (Rate.Ladder.Fits.max (Rate.Ladder.Fits.zero g) (Rate.Ladder.Fits.add (Rate.Ladder.Fits.home g (Int.ofNat 510000) (Eq.refl true)) (Rate.Ladder.Fits.add (Rate.Ladder.Fits.add (Rate.Ladder.Fits.div (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true)) hdisc) (Rate.Ladder.Fits.lit g 2)) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true)) htheta)) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.one g) hε))))))) (Rate.Ladder.Fits.home g (Int.negSucc 9999999) (Eq.refl true)) (Eq.refl true)

theorem eventually_fee [IsGalois ℚ K] :
    ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
      (S : State s q A) {ε : ℝ}, S.Regular g ε → ε ≤ 1 →
        S.κ * S.marks.fee / S.denom ≤
          4 * Module.finrank ℚ K * s.band.width *
            (S.width + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε)) +
            g.r (-9000000) := by
  filter_upwards [eventually_old_fee s, Rate.big_n (Module.finrank ℚ K),
    Rate.small s.band.pos, Rate.big_r (OAI.NumberTheory.ABC.logRootDiscriminant K), Rate.big_r (theta s.band)] with
    g hold hrank hlo hdisc htheta q A _ _ S ε hr hε
  rw [marks, map_add, mul_add, add_div]
  refine (add_le_add (hold S hr hε) hr.fee_new_le).trans ?_
  have err : g.r (-10000000) +
      Module.finrank ℚ K *
        (2 * ((S.P.angle.leaf s.band).width - 2 * s.band.width) *
          (S.width + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.band + ε))) ≤
      g.r (-9000000) := by
    exact Rate.Ladder.Fits.le (Rate.Ladder.Fits.add (Rate.Ladder.Fits.home g (Int.negSucc 9999999) (Eq.refl true)) (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.natNN g (Module.finrank ℚ K)) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.viaN (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true))) (Rate.Ladder.Helper.nToLe (Module.finrank ℚ K) (g.n 1) hrank))) (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.lit g 2) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.above (Rate.Ladder.Fits.zero g) (Angle.leaf_width_sub S.P.angle s.band).1) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.div (Rate.Ladder.Fits.mul (Rate.Ladder.Fits.lit g 6) (Rate.Ladder.Fits.inter (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.negSucc 999999999) (Eq.refl true)) (Rate.Ladder.Helper.eqToLe S.P.angle.η (g.r (-1000000000)) hr.eta)) (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.negSucc 999999999) (Eq.refl true)) (Rate.Ladder.Helper.eqToGe S.P.angle.η (g.r (-1000000000)) hr.eta)))) (Rate.Ladder.Fits.above (Rate.Ladder.Fits.home g (Int.negSucc 0) (Eq.refl true)) hlo)) (Angle.leaf_width_sub S.P.angle s.band).2))) (Rate.Ladder.Fits.add (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 510000) (Eq.refl true)) (Regular.avg_width_le hr)) (Rate.Ladder.Fits.add (Rate.Ladder.Fits.add (Rate.Ladder.Fits.div (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true)) hdisc) (Rate.Ladder.Fits.lit g 2)) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.home g (Int.ofNat 1) (Eq.refl true)) htheta)) (Rate.Ladder.Fits.below (Rate.Ladder.Fits.one g) hε)))))) (Rate.Ladder.Fits.home g (Int.negSucc 8999999) (Eq.refl true)) (Eq.refl true)
  linear_combination err

end OAI.NumberTheory.Beal.Calibration.State

end
end
end

/- OAI/NumberTheory/Beal/Calibration/TreeClose.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Calibration.Tree
open Real NumberField Module Spectral WindowPrice
open scoped BigOperators Classical

variable {K : Type} [Field K] [NumberField K]
variable {s : Input K} {C : TestPrice K} {D : ℕ} {g : Rate} {ε : ℝ}
variable {A : Type}

open Filter OAI.NumberTheory.Transcendence.Arith

def Selection (s : Input K) (C : TestPrice K) : Prop :=
  ∀ (D : ℕ), 1 < D → 1 ≤ log D → ∀ (ε : ℝ), 0 < ε →
    ∀ᶠ g : Rate in atTop, ∃ (q : ℕ) (A : Type) (_ : Fintype A) (_ : Nonempty A)
      (S : State s q A) (base : ℝ), Sharp S C D g ε base

variable {U t : ℝ}

private def gap (s : Input K) (t : ℝ) (v : FinPlace K) : ℝ :=
  finrank ℚ K * (2 * s.band.len * t + (s.flag v).w * s.S v)

section Algebra

variable {q : ℕ} [Fintype A] {S : State s q A} {base : ℝ}

private def markers (S : State s q A) (t : ℝ) : ℝ :=
  2 * finrank ℚ K * s.band.len * (S.top - (𝔼 x, S.d x) - t)

private def target (S : State s q A) (U t : ℝ) : ℝ :=
  S.b * (Fintype.card (XCoord s.m) * U + 2 * t) +
  (U-t) * finrank ℚ K * s.j + markers S t

private theorem lower [Nonempty A] (h : Sharp S C D g ε base)
    (pol : Polar s C) (T : Trans s) (m : ℕ)
    (hD : (D^2) ≠ 0) (hdvd : m * T.N ∣ D^2)
    (ht : 0 ≤ t) (htu : t ≤ U) (hU : g.r 12000 + U ≤ g.r 500000)
    (htaper :
      S.resNet C (.pure s U t) m (g.r 500000) + markers S t - g.r (-10000) ≤
        S.cost C (S.pureTest U t))
    (V : (Act.neg s U t T).Vol (-2 * log D))
    (hp : V.pred ≤ (U-t) * finrank ℚ K * (2 * log T.N - s.j) + ε / 7)
    (hm : (Move.neg V).Small g)
    (he : g.r (-1500) ≤ ε / 7) :
    base + target S U t ≤ S.cost C (S.pureTest U t) + 5 * (ε / 7) := by
  have : NeZero q := ⟨((g.n_pos _).trans_le h.q_lo).ne'⟩
  have hpol := pol S U t T m (D^2) (g.r 500000) ht htu
    (fun a => (add_le_add_left (h.d_bounds a).2 U).trans hU) hD hdvd
  have hn := h.upper _ hm
  simp only [Move.test, Move.charge, Move.neg, Bool.false_eq_true, ite_false, Act.neg_h,
    Finset.sum_neg_distrib, Act.pure_h_sum] at hn
  have e : g.r (-10000) ≤ g.r (-1500) := g.r_strictMono.monotone (by decide)
  unfold target
  linear_combination 2*h.lower + hpol + hn + hp + htaper + 4*he + e

private theorem pure_charge (htu : t ≤ U)
    (V : (Act.pure s U t).Vol (-2 * log D))
    (hp : V.pred = (U-t) * finrank ℚ K * s.j) :
    (Move.pure htu V).charge S = target S U t := by
  rw [target, markers]
  simp only [Move.charge, Move.pure, ite_true, Act.pure_h_sum, hp]

private theorem minus (h : Sharp S C D g ε base)
    (hl : base + target S U t ≤ S.cost C (S.pureTest U t) + 5 * (ε / 7))
    (he : g.r (-1500) ≤ ε / 7)
    (w : ℝ) (ht : t - w ≤ U)
    (V : (Act.pure s U (t - w)).Vol (-2 * log D))
    (hp : V.pred = (U-(t-w)) * finrank ℚ K * s.j)
    (hm : (Move.pure ht V).Small g) :
    S.cost C (S.pureTest U (t - w)) ≤
      S.cost C (S.pureTest U t) -
        w * (2 * S.b - finrank ℚ K * (s.j + 2 * s.band.len)) + ε := by
  have hh := h.upper _ hm
  rw [pure_charge _ V hp] at hh
  change S.cost C (S.pureTest U (t - w)) ≤ _ at hh
  unfold target markers at hh hl
  linear_combination hh + hl + 2*he + (g.r_pos (-1500)).le

private theorem pureBare (h : Sharp S C D g ε base)
    (hl : base + target S U t ≤ S.cost C (S.pureTest U t) + 5 * (ε / 7))
    (htu : t ≤ U)
    (V : (Act.pure s U t).Vol (-2 * log D))
    (hp : V.pred = (U-t) * finrank ℚ K * s.j)
    (hm : (Move.pure htu V).Small g)
    (hg : g.r 30000 + 5 * (ε / 7) ≤ g.r 40000) :
    S.cost C (S.taps (.pure s U t)) ≤
      S.cost C (S.pureTest U t) - S.budget + g.r 40000 := by
  have hh := h.bare _ hm rfl
  rw [pure_charge _ V hp] at hh
  change S.cost C (S.taps (.pure s U t)) ≤ _ at hh
  linear_combination hh + hl + hg

private theorem idle (h : Sharp S C D g ε base)
    (he : g.r (-1500) ≤ ε / 7)
    (hm : (Move.idle s D).Small g) :
    S.cost C (S.oldMarks + S.taps .idle) +
        S.resCost .idle (D^2) (g.r 500000) ≤
      S.cost C (S.oldMarks + S.taps .idle + S.reserve .idle (D^2) (g.r 500000)) + ε := by
  have hl := h.lower
  have hh := h.upper _ hm
  have hid : (Move.idle s D).charge S = 0 := by
    simp only [Move.charge, Move.idle, Bool.false_eq_true, ite_false, Act.idle_pred]
    simp [Act.idle]
  rw [hid] at hh
  change S.cost C (S.oldMarks + S.taps .idle) ≤ _ at hh
  unfold State.resNet at hl
  linear_combination hh + hl + 7*he + 5*(g.r_pos (-1500)).le

private theorem mixed (h : Sharp S C D g ε base)
    (hl : base + target S U t ≤ S.cost C (S.pureTest U t) + 5 * (ε / 7))
    (he : g.r (-1500) ≤ ε / 7)
    (v : FinPlace K)
    (ht : 0 ≤ t - (s.flag v).w / 2) (htu : t + (s.flag v).w / 2 ≤ U)
    (V : (Act.mix s U t v).Vol (-2 * log D))
    (hp : V.pred ≤ (U-t) * finrank ℚ K * s.j +
      finrank ℚ K * (s.flag v).w * s.S v + ε / 7)
    (hm : (Move.mix ht htu V).Small g)
    (hg : g.r 30000 + (gap s t v + 6 * (ε / 7)) ≤ g.r 40000) :
    S.cost C (S.mixTest U t v) ≤ S.cost C (S.pureTest U t) + gap s t v + ε ∧
    S.cost C (S.taps (.mix s U t v)) ≤ S.cost C (S.pureTest U t) - S.budget + g.r 40000 := by
  have hv : (Move.mix ht htu V).charge S ≤ target S U t + gap s t v + ε / 7 := by
    unfold target markers gap
    simp only [Move.charge, Move.mix, Act.mix_h_sum, ite_true]
    linear_combination hp
  constructor
  · have hh := h.upper _ hm
    change S.cost C (S.mixTest U t v) ≤ _ at hh
    linear_combination hh + hv + hl + he
  · have hh := h.bare _ hm rfl
    change S.cost C (S.taps (.mix s U t v)) ≤ _ at hh
    linear_combination hh + hv + hl + hg

end Algebra

private theorem absorb {i j : ℤ} (x : ℝ) (hi : 1 ≤ i) (hij : i < j) :
    ∀ᶠ g : Rate in atTop, g.r i + x ≤ g.r j := by
  filter_upwards [Rate.big_r x, Rate.big_r 2] with g hx h2
  calc g.r i + x
    _ ≤ g.r i + g.r i := add_le_add le_rfl (hx.trans (g.r_strictMono.monotone hi))
    _ = g.r i * 2 := (mul_two _).symm
    _ ≤ g.r i * g.r 1 := mul_le_mul_of_nonneg_left h2 (g.r_pos _).le
    _ ≤ g.r j := by rw [← g.r_add]; exact g.r_strictMono.monotone (by omega)

private theorem multiple {P : ℕ → Prop} {m : ℕ} (hm : 0 < m) (h : ∀ᶠ d in atTop, P d) :
    ∃ D : ℕ, m ∣ D ∧ 1 < D ∧ 1 ≤ log D ∧ P D := by
  have hl : Tendsto (fun d : ℕ => log d) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨d,hd⟩ := eventually_atTop.mp
    ((eventually_gt_atTop 1).and ((hl.eventually (eventually_ge_atTop 1)).and h))
  exact ⟨m*d, dvd_mul_right .., hd (m*d) (Nat.le_mul_of_pos_left _ hm)⟩

theorem calibration_of_selection (sel : Selection s C) (mv : MovesAPI s) (pol : Polar s C)
    (tap : Taper s C.cost) : Calibrated s C := by
  intro U t hwt htu hv hva small M hM
  have ht : 0 ≤ t := (s.band.width_pos.trans hwt).le
  have hw := (sub_le_self t s.band.width_pos.le).trans htu.le
  have h₁ := fun v => sub_nonneg.mpr (hv v).le
  have h₂ := fun v => (hva v).le
  refine .of_forall fun r => ?_
  let ε := r.r (-500)
  have hε : 0 < ε := r.r_pos _
  have hε' : ε ≤ 1 := r.r_zero ▸ r.r_strictMono.monotone (by decide)
  have he : 0 < ε / 7 := by positivity

  obtain ⟨T,hT⟩ := mv.neg U t _ ht htu.le he
  obtain ⟨p,hp,htap⟩ := tap
  obtain ⟨D,hD,hD1,hDl,hMix⟩ := multiple
      (Nat.mul_pos hM (Nat.mul_pos (pow_pos (Nat.pos_of_ne_zero hp) 2) T.pos))
      (eventually_all.mpr (fun v : ↥small => mv.mix U t v _ (h₁ v) (h₂ v) he))
  choose V hV using hMix
  obtain ⟨N,hN⟩ := hT (-2 * log D)
  obtain ⟨P,hP⟩ := mv.pure U t ht htu.le (-2 * log D)
  obtain ⟨B,hB⟩ := mv.pure U _ (sub_nonneg.mpr hwt.le) hw (-2 * log D)

  filter_upwards [sel D hD1 hDl ε hε, htap, Rate.small he, Rate.big_r U,
    absorb U (by decide : (1:ℤ) ≤ 12000) (by decide : (12000:ℤ) < 500000),
    (Move.idle s D).small_eventually, (Move.neg N).small_eventually,
    (Move.pure htu.le P).small_eventually, (Move.pure hw B).small_eventually,
    absorb (i := 30000) (j := 40000) (5 * (ε / 7)) (by decide) (by decide),
    eventually_all.mpr (fun v : ↥small =>
      ((Move.mix (h₁ v) (h₂ v) (V v)).small_eventually).and
       (absorb (i := 30000) (j := 40000) (gap s t v + 6 * (ε / 7)) (by decide) (by decide)))]
    with g hs htap' he' hU hU' i n p' b hb m
  have herr : g.r (-1500) ≤ ε / 7 := (g.r_strictMono.monotone (by decide)).trans he'
  have hpos : 0 < D^2 := pow_pos (Nat.zero_lt_one.trans hD1) _
  have hdvd : p^2 * T.N ∣ D := (dvd_mul_left ..).trans hD
  have hdvdp : p ∣ D := dvd_trans (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _) hdvd
  obtain ⟨q,A,f,ne,S,base,h⟩ := hs
  refine ⟨q,A,f,ne,S,D^2,hpos,dvd_pow ((dvd_mul_right ..).trans hD) (by decide),?_⟩

  have hδ : ∃ n : ℕ, (p : 𝓞 K) ∣ S.P.stage.δ ^ n := by
    obtain ⟨k,hk⟩ := h.dvd_pow
    exact ⟨k,(Nat.cast_dvd_cast hdvdp).trans hk⟩
  have hl := lower h pol T (p^2) hpos.ne' (dvd_pow hdvd (by decide)) ht htu.le hU'
    (htap' p hp dvd_rfl S hε' h.toRegular hδ ht htu.le
      (hU.trans (g.r_strictMono.monotone (by decide))))
    N hN n herr
  have hm := fun v : ↥small =>
    mixed h hl herr v (h₁ v) (h₂ v) (V v) (hV v) (m v).1 (m v).2
  exact ⟨h.toRegular, minus h hl herr _ hw B hB b, fun v hv => (hm ⟨v,hv⟩).1,
    pureBare h hl htu.le P hP p' hb, fun v hv => (hm ⟨v,hv⟩).2, idle h herr i⟩

end OAI.NumberTheory.Beal.Calibration.Tree

end
end
end

/- OAI/NumberTheory/Beal/Calibration/TreePrice.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Calibration.Tree
open Real NumberField Module Spectral WindowPrice
open scoped BigOperators Classical

variable {K : Type} [Field K] [NumberField K]
variable {s : Input K} {C : TestPrice K} {D : ℕ} {g : Rate} {ε : ℝ}
variable {A J : Type} {l : ℕ}

namespace Run

variable (r : Run s C D g ε)

lemma q_pos : 0 < r.fam.q := lt_of_lt_of_le (g.n_pos _) r.good.q_lo

lemma denom_pos (A : Type) [Fintype A] [Nonempty A] : 0 < r.denom A :=
  mul_pos (mul_pos r.fam.angle.omega_pos (Nat.cast_pos.mpr r.q_pos)) (by positivity)

lemma width_add (n k : ℕ) :
    (r.fam.leaf (n + k)).width = (r.fam.leaf n).width + k * log D := by
  rw [r.good.width_eq, r.good.width_eq n, Nat.cast_add]; ring

lemma root_gap : -g.r (-10000) ≤ r.gap r.root := by
  rw [gap, le_sub_iff_add_le, price, le_div_iff₀ (r.denom_pos Unit)]
  have hx := r.good.launch (g.n 500000)
    (g.n_strictMono.monotone (by decide)) (g.r 11000) (g.r_pos _).le
    (g.r_strictMono.monotone (by decide))
  have hs : (r.data r.root).slots = 0 := by
    funext a
    simp [data, Frame.slots]
  rw [SweepData.test, hs, Packet.markers_zero, zero_add]
  refine Eq.trans_le ?_ hx
  simp only [root, Frame.pred_root, denom, Fintype.card_unit, Nat.cast_one]
  ring

variable [Fintype A] [DecidableEq A] [Fintype J]

section Widen

variable (x : Node K A J)

private def basic (w : A → ℕ) : ℝ :=
  let P := r.fam.packet w
  C.cost (P.markers x.f.slots (g.r 200000) + P.taps x.f.mat x.f.h) / r.denom A

private def net (w : A → ℕ) : ℝ :=
  let P := r.fam.packet w
  C.cost (P.markers x.f.slots (g.r 200000) + P.taps x.f.mat x.f.h +
      P.taps x.f.mat (fun _ => g.r 500000) (D^2)) / r.denom A -
    (𝔼 a, (g.r 500000 - x.f.h a) * (finrank ℚ K * log (D^2 : ℕ)))

private lemma div_transfer {a b c d : ℝ} (hd : 0 < d) (h : a + d * c ≤ b) :
    a / d + c ≤ b / d := by
  simpa only [add_div, mul_div_cancel_left₀ _ hd.ne'] using
    (div_le_div_of_nonneg_right h hd.le)

variable [Nonempty A]

private lemma step (w : A → ℕ) (hx : x.f.Sound)
    (hh : ∀ i, x.f.h i ≤ g.r 500000) :
    r.basic x w + ((𝔼 i, x.f.h i) * finrank ℚ K * (2 * log D) - g.r (-10000)) ≤
      r.net x (fun i => w i + 1) := by
  have h := div_transfer (r.denom_pos A)
    (r.good.step w _ hx.unit x.f.slots (g.r 200000) (g.r_strictMono.monotone (by decide)) _ hh)
  rw [net, le_sub_iff_add_le, ← Finset.expect_mul, Finset.expect_sub_distrib,
    Fintype.expect_const]
  refine Eq.trans_le ?_ h
  rw [basic, Nat.cast_pow, log_pow]
  ring

private lemma div_transfer' {a b c d : ℝ} (hd : 0 < d) (h : a ≤ b + d * c) :
    a / d - c ≤ b / d := by
  rw [sub_le_iff_le_add]
  simpa only [add_div, mul_div_cancel_left₀ _ hd.ne'] using
    (div_le_div_of_nonneg_right h hd.le)

private lemma net_le_basic (w : A → ℕ) (hh : ∀ i, x.f.h i ≤ g.r 500000) :
    r.net x w ≤ r.basic x w := by
  have hD : D ≠ 0 := (Nat.zero_lt_one.trans r.one).ne'
  rw [net, basic]
  apply div_transfer' (r.denom_pos A)
  rw [denom, mul_assoc (_ * _) (Fintype.card A : ℝ), Fintype.card_mul_expect]
  exact r.width.reserve _ _ _ _ _ hh _ (pow_ne_zero _ hD)

private lemma net_lower (hx : x.f.Sound) (hh : ∀ i, x.f.h i ≤ g.r 500000)
    (i : Letter s.m) :
    r.price x + ((𝔼 a, x.f.h a) * finrank ℚ K * shift D i - 2 * g.r (-10000)) ≤
      r.net x (fun a => x.ix a + inc i) := by
  change r.basic x x.ix + _ ≤ _
  have h₁ := r.step x x.ix hx hh
  cases i with
  | inl _ =>
    refine le_trans ?_ (r.step x (fun a => x.ix a + 1) hx hh)
    simp only [shift, inc, Sum.elim_inl, Nat.cast_ofNat]
    linear_combination h₁.trans (r.net_le_basic x _ hh)
  | inr _ =>
    refine le_trans ?_ h₁
    simp only [shift, inc, Sum.elim_inr, Nat.cast_one]
    linear_combination g.r_pos (-10000)

lemma idle_lower (l : ℕ) (hx : x.f.Sound) (hh : ∀ i, x.f.h i ≤ g.r 500000) :
    r.refPrice x - Fintype.card (Letter s.m) * (2 * g.r (-10000)) ≤
      (r.snap l x).resNet C .idle (D^2) (g.r 500000) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => r.net_lower x hx hh i)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rw [← Finset.mul_sum] at h
  rw [refPrice, add_sub_assoc]
  refine h.trans (le_of_eq ?_)
  rw [State.resNet, State.cost, State.taps, State.oldMarks, State.reserve, State.resCost,
    Act.idle]
  simp only [add_zero]
  unfold State.oldSlots
  rw [r.width.slice_reserve, Finset.sum_div, Finset.expect_sum_comm,
    ← Finset.sum_sub_distrib]
  rfl

end Widen

variable {r} {x : Node K A J}

omit [Fintype J] in
lemma Valid.band_of_label (hx : r.Valid l x) (j : J) :
    ∃ t < l, (x.f.reb j).slot.band = band s g t := by
  obtain ⟨_,h,_⟩ := hx.tags
  exact ⟨_, h j⟩

omit [Fintype J] in
lemma Valid.band_len (hx : r.Valid l x) (j : J) :
    (x.f.reb j).slot.band.len = s.band.len := by
  obtain ⟨t, _, h⟩ := hx.band_of_label j
  rw [h]
  exact Band.len_scale ..

variable [Nonempty A]

private lemma slope_b (hx : r.Valid l x) :
    (𝔼 i, x.f.slope i) = (r.snap l x).b - finrank ℚ K * (4 * log D) := by
  rw [x.f.mean_slope hx.sound _ hx.band_len, State.b, State.width, State.h]
  simp only [snap, Width.Family.packet_leaf, inc, Sum.elim_inl, r.width_add,
    Finset.expect_add_distrib, Fintype.expect_const, hx.scale, ← Finset.mul_expect,
    Nat.cast_ofNat]
  ring

variable (a : Move s D)

private theorem pred_bridge [IsGalois ℚ K] (hx : r.Valid l x) :
    Fintype.card (Letter s.m) *
      ((r.child l x a).f.pred (g.r 200000) + r.gap x) =
    r.refPrice x + a.charge (r.snap l x) := by
  rw [gap, ← add_sub_assoc, add_sub_right_comm, mul_add]
  change _ * ((x.f.tensor (a.frame (r.snap l x).band)).pred _ - x.f.pred _) + _ = _
  rw [Frame.pred_tensor, slope_b hx, a.sum_row, a.sum_slope]
  rw [refPrice, Move.charge, State.band, Band.len_scale]
  simp only [Move.frame, snap]
  split <;> ring

variable (r l x)

omit [Nonempty A] [DecidableEq A] in
private lemma price_scale_aux (z : ℝ) :
    z / r.denom A = Fintype.card (Letter s.m) * (z / r.denom (A × Letter s.m)) := by
  rw [denom, denom, Fintype.card_prod, Nat.cast_mul, ← mul_assoc,
    ← div_div _ _ (Fintype.card (Letter s.m) : ℝ), mul_div_cancel₀ _ (by positivity)]

omit [Nonempty A] in
private lemma price_child :
    (r.snap l x).cost C (a.test (r.snap l x)) =
      Fintype.card (Letter s.m) * r.price (r.child l x a) := by
  let S := r.snap l x
  have slots : (r.data (r.child l x a)).slots =
      if a.mark then S.oldSlots + S.newSlots else S.oldSlots := by
    funext i
    change (x.f.tensor (a.frame S.band)).slots i = _
    rw [Frame.slots_tensor, Move.slots]
    split
    · rfl
    · rw [add_zero]; rfl
  have test : (r.data (r.child l x a)).test = a.test S := by
    rw [SweepData.test, Move.test, slots]
    split
    · rw [Packet.markers_add]; rfl
    · rfl
  rw [State.cost, price, test]
  exact r.price_scale_aux _

omit [Nonempty A] in
private lemma price_child_erase :
    (r.snap l x).cost C ((r.snap l x).taps a.act) =
      Fintype.card (Letter s.m) * r.price (r.child l x a).erase := by
  have hs : (r.data (r.child l x a).erase).slots = 0 := by
    funext i; exact Frame.slots_erase (r.child l x a).f i
  rw [State.cost, price, SweepData.test, hs, Packet.markers_zero, zero_add]
  exact r.price_scale_aux _

private theorem child_count [IsGalois ℚ K] (hm : a.mark = true) :
    Fintype.card (Letter s.m) *
      (𝔼 i, (((r.child l x a).f.slots i).card : ℝ)) =
    Fintype.card (Letter s.m) * (r.snap l x).h + finrank ℚ K := by
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.mul_expect]
  simp only [Fintype.card_mul_expect]
  simp only [child, Frame.slots_tensor, Multiset.card_add, Nat.cast_add, Finset.sum_add_distrib,
    ← Nat.cast_sum, a.count, hm, ite_true, Finset.expect_add_distrib, Fintype.expect_const]
  simp only [Nat.cast_mul, Nat.cast_id, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    ← Finset.mul_expect]
  rfl

variable {r l x}
variable [IsGalois ℚ K]

theorem upper_exact (hx : r.Chosen l x)
    (hy : r.Valid (l+1) (r.child l x a)) :
    (r.snap l x).cost C (a.test (r.snap l x)) ≤
      r.refPrice x + a.charge (r.snap l x) +
        Fintype.card (Letter s.m) * g.r (-2000) := by
  rw [price_child, ← pred_bridge a hx.toValid, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := hx.next _ ⟨_,_, inferInstance, inferInstance, inferInstance, inferInstance, _, hy, rfl⟩
  rw [gap, sub_le_iff_le_add'] at h
  rw [add_assoc]
  exact h

theorem bare_exact (hx : r.Chosen l x) (hm : a.mark = true)
    (hy : r.Valid (l+1) (r.child l x a))
    (hy' : r.Valid (l+1) (r.child l x a).erase)
    (hreb : ∀ j i, ((r.child l x a).f.reb j).f i ≤ g.r 12000) :
    (r.snap l x).cost C ((r.snap l x).taps a.act) ≤
      r.refPrice x + a.charge (r.snap l x) - (r.snap l x).budget +
        (Fintype.card (Letter s.m) * g.r (-2000) +
         2 * s.band.len * g.r 12000 *
           (Fintype.card (Letter s.m) * (r.snap l x).h + finrank ℚ K)) := by
  let y := r.child l x a
  have h : r.gap y.erase ≤ _ :=
    hx.next _ ⟨_,_, inferInstance, inferInstance, inferInstance, inferInstance, y.erase, hy', rfl⟩
  rw [gap, sub_le_iff_le_add'] at h
  have hp := y.f.pred_erase (g.r 200000) _ _ s.band.len_pos.le hy.band_len hreb
  rw [price_child_erase, ← pred_bridge a hx.toValid, State.budget, ← child_count l r x a hm]
  refine le_trans (mul_le_mul_of_nonneg_left (h.trans (add_le_add hp le_rfl)) (by positivity)) ?_
  apply le_of_eq
  rw [show (r.snap l x).top = g.r 200000 from rfl]
  ring

end Run
end OAI.NumberTheory.Beal.Calibration.Tree

end
end
end

/- OAI/NumberTheory/Beal/Calibration/TreeValidity.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Calibration.Tree
open Real NumberField Module Spectral WindowPrice
open scoped BigOperators Classical

variable {K : Type} [Field K] [NumberField K]
variable {s : Input K} {C : TestPrice K} {D : ℕ} {g : Rate} {ε : ℝ}
variable {A J : Type} {l : ℕ}

section Moment

variable {A' : Type} [Fintype A] [Nonempty A] [Fintype A'] [Nonempty A']

private theorem mgf_product (f : A → ℝ) (h : A' → ℝ) :
    mgf g (fun i : A × A' => f i.1 + h i.2) = mgf g f * mgf g h := by
  unfold mgf
  simp only [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_add_distrib,
    Fintype.expect_const]
  simp only [add_sub_add_comm (𝔼 i, f i), mul_add, exp_add]
  simp only [← Finset.mul_expect, ← Finset.expect_mul]

lemma step_sum {i j k : ℤ} (hi : i < k) (hj : j < k) :
    g.r i + g.r j < g.r k := by
  calc g.r i + g.r j
    _ ≤ g.r (k-1) + g.r (k-1) :=
      (add_le_add) (g.r_strictMono.monotone (by omega)) (g.r_strictMono.monotone (by omega))
    _ < g.r k := by
      rw [← mul_two, show g.r k = g.r (k-1) * g.r 1 by rw [← g.r_add, sub_add_cancel]]
      exact (mul_lt_mul_of_pos_left (lt_trans (by norm_num) g.big) (g.r_pos _))

private theorem mgf_point {x y : ℝ} (hx : |x| ≤ g.r 1) (hy : |y| ≤ g.r 1) :
    exp (g.r (-5200) * (x-y)) ≤ g.r (-10100) + 1 + g.r (-5200) * (x-y) := by
  have h : |g.r (-5200) * (x-y)| ≤ g.r (-5200 + 2) := by
    rw [abs_mul, abs_of_pos (g.r_pos _), g.r_add (-5200) 2]
    apply mul_le_mul_of_nonneg_left _ (g.r_pos _).le
    exact (abs_sub x y).trans ((add_le_add hx hy).trans (step_sum (by decide) (by decide)).le)
  have hh := (abs_le.mp (abs_exp_sub_one_sub_id_le
    (h.trans (g.r_zero ▸ g.r_strictMono.monotone (by decide))))).2
  rw [← sq_abs] at hh
  have h2 := hh.trans (pow_le_pow_left₀ (abs_nonneg _) h 2)
  rw [g.r_pow] at h2
  rw [add_right_comm, ← sub_le_iff_le_add, ← sub_le_iff_le_add]
  exact h2.trans (g.r_strictMono.monotone (by decide))

private theorem mgf_small (f : A → ℝ) (h : ∀ i, |f i| ≤ g.r 1) :
    mgf g f ≤ exp (g.r (-10100)) := by
  have ha : |𝔼 i, f i| ≤ g.r 1 := (Finset.abs_expect_le ..).trans
    (Finset.expect_le Finset.univ_nonempty (fun i _ => h i))
  refine le_trans (Finset.expect_le_expect (fun i _ => mgf_point ha (h i))) ?_
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, Finset.expect_sub_distrib,
    Fintype.expect_const, Fintype.expect_const, sub_self, mul_zero, add_zero]
  exact add_one_le_exp _

omit [Nonempty A] in
theorem mgf_tail {f : A → ℝ} (hl : (l:ℝ) ≤ g.r 10000)
    (h : mgf g f ≤ exp (l * g.r (-10100))) :
    (𝔼 i, max ((𝔼 j, f j) - g.r 6000 - f i) 0) ≤ g.r (-9000000) := by
  apply le_of_mul_le_mul_left _ (g.r_pos (-5200))
  have hpt (x y : ℝ) : g.r (-5200) * max (x - g.r 6000 - y) 0 ≤
      exp (-g.r 800) * exp (g.r (-5200) * (x - y)) := by
    rw [← exp_add, mul_max_of_nonneg _ _ (g.r_pos _).le, mul_zero, sub_right_comm,
      mul_sub, ← g.r_add, neg_add_eq_sub (a := g.r 800)]
    refine max_le ?_ (exp_pos _).le
    exact le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp _)
  rw [Finset.mul_expect]
  refine le_trans (Finset.expect_le_expect (fun i _ => hpt _ _)) ?_
  rw [← Finset.mul_expect]
  refine le_trans (mul_le_mul_of_nonneg_left h (exp_pos _).le) ?_
  rw [← exp_add, ← g.r_add, ← le_log_iff_exp_le (g.r_pos _), g.log_r, neg_add_eq_sub]
  rw [sub_le_iff_le_add', ← sub_le_iff_le_add, sub_eq_add_neg, ← neg_mul]
  have hlog := (log_le_sub_one_of_pos (g.r_pos 1)).trans (sub_le_self _ zero_le_one)
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right hl (g.r_pos _).le)
     ((mul_le_mul_of_nonneg_left hlog (by norm_num)).trans (mul_le_mul_of_nonneg_right
      ((by norm_num : _ ≤ (10:ℝ)^30).trans g.big.le) (g.r_pos 1).le))) ?_
  rw [← g.r_add, ← g.r_add]
  exact (step_sum (by decide) (by decide)).le

end Moment

namespace Run

theorem valid_root (r : Run s C D g ε) : r.Valid 0 r.root where
  level := Nat.zero_le _
  sound := Frame.sound_root ..
  ix _ := ⟨le_rfl, le_rfl⟩
  scale _ := rfl
  tags := ⟨Empty.elim, fun j => Empty.elim j, fun {j} => Empty.elim j⟩
  len _ _ := by simp [root, Frame.root]
  h _ := by simp [root, Frame.root]
  rebate j := Empty.elim j
  moment := by simp [mgf, root, Frame.root]

private theorem deviation {x y b : ℝ} (hx : |x - b| ≤ l * g.r 1)
    (hy : |y| ≤ g.r 1) : |x + y - b| ≤ (↑(l+1 : ℕ) : ℝ) * g.r 1 := by
  rw [Nat.cast_add_one, add_mul, one_mul, add_sub_right_comm]
  exact (abs_add_le ..).trans (add_le_add hx hy)

lemma ix_step {n : ℕ} (hn : n ∈ Set.Icc (g.n 500000) (g.n 500000 + 2 * l))
    {m : ℕ} (i : Letter m) :
    n + inc i ∈ Set.Icc (g.n 500000) (g.n 500000 + 2 * (l+1)) := by
  have : inc i ≤ 2 := by cases i <;> simp [inc]
  rw [Set.mem_Icc] at hn ⊢
  omega

variable {r : Run s C D g ε} {x : Node K A J}
variable [Fintype A] [DecidableEq A]

theorem Valid.erase (hx : r.Valid l x) : r.Valid l x.erase := {
  hx with
  sound := x.f.sound_erase hx.sound
  tags := ⟨Empty.elim, fun j => Empty.elim j, fun {j} => Empty.elim j⟩
  rebate := fun j => Empty.elim j }

theorem Valid.child [Fintype J] [Nonempty A] (hx : r.Valid l x)
    (hl : l < g.n 10000) {a : Move s D} (ha : a.Small g) :
    r.Valid (l+1) (r.child l x a) where
  level := hl
  sound := Frame.sound_tensor hx.sound (a.sound _)
  ix i := ix_step (hx.ix i.1) i.2
  scale i := by
    change x.f.scale i.1 + shift D i.2 = 2 * (r.fam.leaf (x.ix i.1 + inc i.2)).width
    rw [hx.scale, r.width_add, mul_add]
    rfl
  len σ i := deviation (hx.len σ i.1) (ha.len σ i.2)
  h i := deviation (hx.h i.1) (ha.h i.2)
  rebate := by
    rintro (j|j) i
    · exact deviation (hx.rebate j i.1) (ha.h i.2)
    · exact deviation (hx.h i.1) ha.rebate
  moment := by
    change mgf g (fun i : A × Letter s.m => x.f.h i.1 + a.act.h i.2) ≤ _
    rw [mgf_product, Nat.cast_add_one, add_mul, one_mul, exp_add]
    exact mul_le_mul hx.moment (mgf_small _ ha.h)
      (Finset.expect_nonneg (fun _ _ => (exp_pos _).le)) (exp_pos _).le
  tags := by
    obtain ⟨tag,hb,hi⟩ := hx.tags
    refine ⟨Sum.elim tag (fun _ => l), ?_, ?_⟩
    · rintro (j|j)
      · exact ⟨(hb j).1.trans (Nat.lt_succ_self _), (hb j).2⟩
      · exact ⟨Nat.lt_succ_self _, rfl⟩
    · rintro (j|j) (k|k) h
      · exact congrArg Sum.inl (hi h)
      · exact ((hb j).1.ne (congrArg Prod.fst h)).elim
      · exact ((hb k).1.ne (congrArg Prod.fst h.symm)).elim
      · exact congrArg Sum.inr (congrArg Prod.snd h)

end Run
end OAI.NumberTheory.Beal.Calibration.Tree

end
end
end

/- OAI/NumberTheory/Beal/Calibration/TreeSelect.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Calibration.Tree
open Real NumberField Module Spectral WindowPrice
open scoped BigOperators Classical

variable {K : Type} [Field K] [NumberField K]
variable {s : Input K} {C : TestPrice K} {D : ℕ} {g : Rate} {ε : ℝ}
variable {A J : Type} {l : ℕ}

namespace Run

section Estimates

variable {i j k : ℤ} {x y : ℝ}

private lemma r_mul (hx : x ≤ g.r i) (hy : y ≤ g.r j)
    (h : 0 ≤ y := by
      first
      | exact (Rate.r_pos _ _).le
      | exact mul_nonneg (by norm_num) (Rate.r_pos _ _).le
      | positivity) : x * y ≤ g.r (i+j) :=
  (mul_le_mul hx hy h (g.r_pos _).le).trans_eq (g.r_add ..).symm

private lemma r_two : 2 ≤ g.r 1 :=
  (show (2:ℝ) ≤ 10^30 by norm_num).trans g.big.le

private lemma grow (hx : x ≤ g.r i) (h : i ≤ k := by decide) : x ≤ g.r k :=
  hx.trans (g.r_strictMono.monotone h)

private lemma r_add (hx : x ≤ g.r i) (hy : y ≤ g.r j)
    (hi : i < k := by decide) (hj : j < k := by decide) : x + y ≤ g.r k :=
  (add_le_add hx hy).trans (step_sum hi hj).le

private lemma level_r (hl : l ≤ g.n 10000) : (l:ℝ) ≤ g.r 10000 :=
  (Nat.cast_le.mpr hl).trans_eq (g.cast_n _)

private lemma depth (hl : l ≤ g.n 10000) (h : |x - g.r 11000| ≤ l * g.r 1) :
    x ∈ Set.Icc (g.r 6000) (g.r 12000) := by
  have he := r_mul (level_r hl) (le_refl (g.r 1))
  obtain ⟨hx,hy⟩ := abs_sub_le_iff.mp (h.trans he)
  constructor
  · exact le_of_add_le_add_right
      ((step_sum (by decide) (by decide)).le.trans (sub_le_iff_le_add'.mp hy))
  · exact (sub_le_iff_le_add.mp hx).trans (step_sum (by decide) (by decide)).le

private lemma length (hl : l ≤ g.n 10000) (h : |x - 2*y| ≤ l * g.r 1)
    (hy : y ∈ Set.Icc (g.r 490000) (g.r 510000)) :
    x ∈ Set.Icc 0 (g.r 600000) := by
  have he := r_mul (level_r hl) (le_refl (g.r 1))
  obtain ⟨hx,hx'⟩ := abs_sub_le_iff.mp (h.trans he)
  have hp := (g.r_pos _).le.trans hy.1
  constructor
  · have hlow : g.r (10000+1) ≤ y := (g.r_strictMono.monotone (by decide)).trans hy.1
    linear_combination hx' + hlow + hp
  · exact (sub_le_iff_le_add.mp hx).trans (r_add le_rfl (r_mul r_two hy.2))

variable (r : Run s C D g ε)

private lemma width_bounds {n : ℕ} (hl : l ≤ g.n 10000)
    (hn : n ∈ Set.Icc (g.n 500000) (g.n 500000 + 2 * l)) :
    (r.fam.leaf n).width ∈ Set.Icc (g.r 490000) (g.r 510000) := by
  rw [r.good.width_eq]
  constructor
  · have hn' : g.r 500000 ≤ n := (g.cast_n 500000).symm.trans_le (Nat.cast_le.mpr hn.1)
    apply le_add_of_nonneg_of_le (Leaf.width_nonneg _)
    exact ((g.r_strictMono.monotone (by decide)).trans hn').trans
      (le_mul_of_one_le_right (by positivity) r.log_one)
  · have hn' : (n:ℝ) ≤ g.r 501000 := by
      refine (Nat.cast_le.mpr hn.2).trans ?_
      rw [Nat.cast_add, g.cast_n, Nat.cast_mul, Nat.cast_ofNat]
      exact r_add le_rfl (r_mul r_two (level_r hl))
    exact r_add r.good.width_zero (r_mul hn' r.bounds.step (zero_le_one.trans r.log_one))

private lemma log_lo :
    log (band s g l).lo = (g.r 10000 - l) * g.r 50000 + log s.band.lo := by
  change log (freq g l * s.band.lo) = _
  rw [freq, log_mul (exp_pos _).ne' s.band.pos.ne', log_exp]

private lemma log_hi :
    log (band s g l).hi = (g.r 10000 - l) * g.r 50000 + log s.band.hi := by
  change log (freq g l * s.band.hi) = _
  rw [freq, log_mul (exp_pos _).ne' s.band.hi_pos.ne', log_exp]

include r

private lemma band_lo (hl : l ≤ g.n 10000) :
    exp (-g.r 70000) ≤ (band s g l).lo := by
  rw [← le_log_iff_exp_le (band s g l).pos, log_lo]
  apply le_add_of_nonneg_of_le
  · exact mul_nonneg (sub_nonneg.mpr (level_r hl)) (g.r_pos _).le
  · exact (abs_le.mp (grow r.bounds.band_lo)).1

private lemma band_hi : (band s g l).hi ≤ exp (g.r 70000) := by
  rw [← log_le_iff_le_exp (band s g l).hi_pos, log_hi]
  exact r_add (r_mul (sub_le_self _ (by positivity)) le_rfl) (abs_le.mp r.bounds.band_hi).2

omit r in
private lemma separation {t : ℕ} (ht : t < l) :
    (g.r 10000 - l) * g.r 50000 + g.r 50000 ≤ (g.r 10000 - t) * g.r 50000 := by
  have h : (t:ℝ) + 1 ≤ l := by exact_mod_cast ht
  have := g.r_pos 50000
  linear_combination (g.r 50000) * h

private lemma band_apart {t : ℕ} (ht : t < l) :
    (band s g l).hi ≤ (band s g t).lo := by
  rw [← log_le_log_iff (band s g l).hi_pos (band s g t).pos, log_hi, log_lo]
  have h : s.band.len ≤ g.r 50000 := grow r.bounds.band_len
  rw [s.band.len_eq] at h
  linear_combination h + separation (g := g) ht

private lemma freq_bounds {t : ℕ} (ht : t < l) (hl : l ≤ g.n 10000) :
    (band s g t).lo / freq g l ∈ Set.Icc (exp (g.r 49000)) (exp (g.r 70000)) := by
  constructor
  · rw [freq, le_div_iff₀ (exp_pos _), ← exp_add,
      ← le_log_iff_exp_le (band s g t).pos, log_lo]
    have h := step_sum (g := g) (by decide : (49000:ℤ) < 50000) (by decide : (1:ℤ) < 50000)
    linear_combination separation (g := g) ht + h.le + (abs_le.mp r.bounds.band_lo).1
  · have hp : 1 ≤ freq g l :=
      one_le_exp (mul_nonneg (sub_nonneg.mpr (level_r hl)) (g.r_pos _).le)
    exact (div_le_self (band s g t).pos.le hp).trans ((band s g t).lt.le.trans (r.band_hi))

end Estimates

variable {r : Run s C D g ε} {x : Node K A J}
variable [Fintype A] [DecidableEq A] [Fintype J] [IsGalois ℚ K]

private lemma Valid.count (hx : r.Valid l x) : Fintype.card J ≤ g.n 12000 := by
  obtain ⟨tag,h,hi⟩ := hx.tags
  let f : J → Fin l × Gal(K/ℚ) := fun j => (⟨tag j, (h j).1⟩, (x.f.reb j).slot.σ)
  have hf : Function.Injective f := fun _ _ e =>
    hi (congrArg (fun p : Fin l × Gal(K/ℚ) => ((p.1:ℕ),p.2)) e)
  apply (Fintype.card_le_of_injective f hf).trans
  rw [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank, ← Nat.cast_le (α := ℝ), Nat.cast_mul, g.cast_n]
  exact grow (r_mul (level_r hx.level) r.bounds.degree)

variable [Nonempty A]

private theorem Valid.data_valid (hx : r.Valid l x) : (r.data x).Valid g where
  q_pos := r.q_pos
  angle := r.good.eta_eq
  tame i := r.good.tame _
  width i := r.width_bounds hx.level (hx.ix i)
  base := by
    change (𝔼 i, x.f.h i) - g.r 6000 ∈ _
    constructor
    · exact sub_nonneg.mpr (Finset.le_expect Finset.univ_nonempty
        (fun i _ => (depth hx.level (hx.h i)).1))
    · exact (sub_le_self _ (g.r_pos _).le).trans (Finset.expect_le Finset.univ_nonempty
        (fun i _ => (depth hx.level (hx.h i)).2))
  depth i := (depth hx.level (hx.h i)).2
  top := rfl
  slots _ := rfl
  rebate := hx.sound.rebate
  freq_lo j := by
    obtain ⟨t,ht,h⟩ := hx.band_of_label j
    simp only [data, h]
    exact r.band_lo (ht.le.trans hx.level)
  freq_hi j := by
    obtain ⟨t,_,h⟩ := hx.band_of_label j
    simp only [data, h]
    exact r.band_hi
  apart j k hjk := by
    obtain ⟨tag,h,hi⟩ := hx.tags
    simp only [data, (h j).2, (h k).2]
    rcases lt_trichotomy (tag j) (tag k) with h | h | h
    · exact .inr (.inr (r.band_apart h))
    · exact .inl ⟨congrArg _ h, fun e => hjk (hi (Prod.ext h e))⟩
    · exact .inr (.inl (r.band_apart h))
  count := hx.count
  diag := hx.sound.diag
  tri := hx.sound.tri
  norm_sq σ i := by
    simp only [data, Width.Family.packet_leaf, ← hx.scale]
    exact hx.sound.norm_sq σ i
  total σ := by
    simp only [data, Width.Family.packet_leaf, ← hx.scale]
    exact hx.sound.total σ
  len σ i := length hx.level (hx.len σ i)
    (r.width_bounds hx.level ⟨le_rfl, Nat.le_add_right _ _⟩)
  mean := by simp [data]
  tail := mgf_tail (level_r hx.level) hx.moment

private theorem Valid.gap_le (hx : r.Valid l x) : r.gap x ≤ g.r 7500 := by
  rw [gap, sub_le_iff_le_add', price, denom, mul_comm r.fam.angle.ω]
  exact r.sweep _ hx.data_valid

omit [Nonempty A] in
private theorem Chosen.regular (hx : r.Chosen l x) : (r.snap l x).Regular g ε where
  d_bounds i := by
    have ⟨h,h'⟩ := depth hx.level (hx.h i)
    exact ⟨(g.r_pos _).le.trans h,h'⟩
  top := rfl
  q_lo := r.good.q_lo
  q_hi := r.good.q_hi
  eta := r.good.eta_eq
  width_le i := (r.width_bounds hx.room (ix_step (hx.ix i.1) i.2)).2
  width_flat _ _ _ := rfl
  shaped i := r.good.shaped _
  count i := (x.f.card_slots_le i).trans hx.toValid.count
  len i z hz := by
    obtain ⟨j,rfl⟩ := x.f.of_mem_slots hz
    exact hx.toValid.band_len j
  freq i z hz := by
    obtain ⟨j,rfl⟩ := x.f.of_mem_slots hz
    obtain ⟨t,ht,h⟩ := hx.toValid.band_of_label j
    rw [h]
    exact r.freq_bounds ht hx.level

private theorem Chosen.sharp (hx : r.Chosen l x) :
    Sharp (r.snap l x) C D g ε (r.refPrice x) where
  toRegular := hx.regular
  dvd_pow := r.good.dvd_pow
  lower := by
    refine le_trans ?_ (r.idle_lower x l hx.sound (fun i => grow (depth hx.level (hx.h i)).2))
    exact sub_le_sub_left (grow (r_mul r.bounds.letters (r_mul r_two le_rfl))) _
  upper a ha := by
    refine (upper_exact a hx (hx.toValid.child hx.room ha)).trans ?_
    exact add_le_add le_rfl (grow (r_mul r.bounds.letters le_rfl))
  bare a ha hm := by
    have hy := hx.toValid.child hx.room ha
    refine (bare_exact a hx hm hy hy.erase
      (fun j i => (depth hy.level (hy.rebate j i)).2)).trans ?_
    have hh : (r.snap l x).h ≤ g.r 12000 :=
      Finset.expect_le Finset.univ_nonempty
        (fun i _ => (Nat.cast_le.mpr (hx.regular.count i)).trans_eq (g.cast_n _))
    have hh0 : 0 ≤ (r.snap l x).h := Finset.expect_nonneg (fun _ _ => Nat.cast_nonneg _)
    exact add_le_add le_rfl (r_add (r_mul r.bounds.letters le_rfl)
      (r_mul (r_mul (r_mul r_two r.bounds.band_len s.band.len_pos.le) le_rfl)
        (r_add (k := 13000) (r_mul r.bounds.letters hh) r.bounds.degree)))

private theorem bottleneck (s : ℕ → Set ℝ) (b τ : ℝ) (n : ℕ)
    (h₀ : ∃ x ∈ s 0, b ≤ x)
    (hn : ∀ x ∈ s n, x < b + n * τ) :
    ∃ l < n, ∃ x ∈ s l, ∀ y ∈ s (l+1), y ≤ x + τ := by
  by_contra! h
  have go (l : ℕ) (hl : l ≤ n) : ∃ x ∈ s l, b + l * τ ≤ x := by
    induction l with
    | zero => simpa using h₀
    | succ l ih =>
      obtain ⟨x,hx,hx'⟩ := ih (Nat.le_of_succ_le hl)
      obtain ⟨y,hy,hy'⟩ := h l hl x hx
      refine ⟨y,hy,le_trans ?_ hy'.le⟩
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact add_le_add hx' le_rfl
  obtain ⟨x,hx,hx'⟩ := go n le_rfl
  exact (hn x hx).not_ge hx'

private theorem exists_sharp (r : Run s C D g ε) :
    ∃ (q : ℕ) (A : Type) (_ : Fintype A) (_ : Nonempty A)
      (S : State s q A) (base : ℝ), Sharp S C D g ε base := by
  have h₀ : ∃ y ∈ r.heights 0, -g.r (-10000) ≤ y :=
    ⟨r.gap r.root, ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,_,
      r.valid_root,rfl⟩, r.root_gap⟩
  have hn : ∀ y ∈ r.heights (g.n 10000),
      y < -g.r (-10000) + g.n 10000 * g.r (-2000) := by
    rintro _ ⟨A,J,f,d,ne,fj,x,hx,rfl⟩
    refine hx.gap_le.trans_lt ?_
    rw [g.cast_n, ← g.r_add, neg_add_eq_sub, lt_sub_iff_add_lt]
    exact step_sum (by decide) (by decide)
  obtain ⟨l,hl,_,⟨A,J,f,d,ne,fj,x,hx,rfl⟩,h⟩ := bottleneck _ _ _ _ h₀ hn
  have hc : r.Chosen l x := ⟨hx,hl,h⟩
  exact ⟨_,A,f,ne,_,_,hc.sharp⟩

end Run

open Filter

private theorem eventual_bounds (s : Input K) (D : ℕ) : ∀ᶠ g in atTop, Bounds s D g := by
  filter_upwards [Rate.big_r (Fintype.card (Letter s.m)), Rate.big_r (finrank ℚ K),
    Rate.big_r |log s.band.lo|, Rate.big_r |log s.band.hi|,
    Rate.big_r s.band.len, Rate.big_r (log D)] with g a b c d e f
  exact ⟨a,b,c,d,e,f⟩

theorem selection [IsGalois ℚ K] (s : Input K)
    (width : Width.API C.cost)
    (sweep : ∀ᶠ g in atTop, SweepUpper K g C.cost) :
    Selection s C := by
  intro D hD hL ε hε
  filter_upwards [eventual_bounds s D, sweep, width.eventual D hD ε hε]
    with g b sw f
  obtain ⟨F,hF⟩ := f
  exact Run.exists_sharp ⟨F,hF,hD,hL,b,width,sw⟩

theorem calibrate [IsGalois ℚ K] (s : Input K) (C : TestPrice K)
    (width : Width.API C.cost)
    (sweep : ∀ᶠ g in atTop, SweepUpper K g C.cost)
    (moves : MovesAPI s)
    (polar : Polar s C)
    (taper : Taper s C.cost) :
    Calibrated s C :=
  calibration_of_selection (selection s width sweep) moves polar taper

end OAI.NumberTheory.Beal.Calibration.Tree

end
end
end

/- OAI/NumberTheory/Beal/Calibration/PrimedEval.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Calibration.State

open WindowPrice ProbeCalculus Spectral Matrix NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {s : Input K} {q : ℕ} {A : Type} [Fintype A] {S : State s q A}
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {x : W.Val (fun _ => S.P.Assign)} {m : ℕ} {a : Act K s.m} {H : ℝ}

theorem sees_ask {f : S.P.Assign → 𝓞 K} :
    W.Sees ((S.ask f H m).read L) x ↔ W.Assigns (fun _ => S.P.env) x ∧
      W.HasTapMod S.P.angle.cut H m (fun i w => f (x i w)) := by
  rw [ask, Test.read_tap]
  exact World.sees_tapMod (S.P.typed f)

theorem sees_taps :
    W.Sees ((S.taps a).read L) x ↔ W.Assigns (fun _ => S.P.env) x ∧
      ∀ j i, W.HasTapMod S.P.angle.cut (S.d j.1 + a.h i) 0
        (fun n w => S.resp a j (x n w) i) := by
  rw [taps_eq, Test.read_sum, World.sees_finset_sup, and_congr_right_iff]
  intro hx
  simp only [Finset.mem_univ, forall_true_left, Test.read_sum, World.sees_finset_sup,
    sees_ask, hx, true_and]

theorem sees_reserve :
    W.Sees ((S.reserve a m H).read L) x ↔ W.Assigns (fun _ => S.P.env) x ∧
      ∀ j i, W.HasTapMod S.P.angle.cut H m (fun n w => S.resp a j (x n w) i) := by
  rw [reserve_eq, Test.read_sum, World.sees_finset_sup, and_congr_right_iff]
  intro hx
  simp only [Finset.mem_univ, forall_true_left, Test.read_sum, World.sees_finset_sup,
    sees_ask, hx, true_and]

end OAI.NumberTheory.Beal.Calibration.State

end
end
end
