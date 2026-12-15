import Mathlib
import Conjectures.Goldbach.BealFourBox.B000
import Conjectures.Goldbach.BealFourBox.B001
import Conjectures.Goldbach.BealFourBox.N000
import Conjectures.Goldbach.BealFourBox.W000

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.Calibration.Move
section
section
noncomputable section
open Matrix NumberField Real
open scoped BigOperators
namespace OAI.NumberTheory.Beal.Calibration
abbrev XCoord (m : ℕ) := Fin m ⊕ Fin 2
abbrev Coord (m : ℕ) := XCoord m ⊕ Fin 2
abbrev Letter (m : ℕ) := Coord m ⊕ Coord m
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
structure Act (K : Type) [Field K] (m : ℕ) where
  mat : Matrix (Letter m) (Letter m) (𝓞 K)
  h : Letter m → ℝ
namespace Act
def logScale (w : ℝ) : Letter m → ℝ := Sum.elim (fun _ => 0) (fun _ => w)
structure Vol (a : Act K m) (w : ℝ) where
  len : (K →+* ℂ) → Letter m → ℝ
  lo : (K →+* ℂ) → Matrix (Letter m) (Letter m) ℂ
  rank : Letter m → ℕ
  diag : ∀ σ i, lo σ i i = 1
  tri : ∀ σ i j, lo σ i j ≠ 0 → i = j ∨ rank j < rank i ∧ a.h i ≤ a.h j
  norm_sq : ∀ σ i,
    ∑ j, ‖(lo σ * a.mat.map (fun x => σ x)) i j‖^2 * exp (2 * logScale w j)
      ≤ exp (2 * len σ i)
  total : ∀ σ, ∑ i, len σ i = ∑ j : Letter m, logScale w j
def Vol.pred {a : Act K m} {w : ℝ} (v : a.Vol w) : ℝ :=
  ∑ i, a.h i * ∑ σ, v.len σ i
def idle : Act K m where
  mat := 1
  h _ := 0
def xOnly (M : Matrix (Coord m) (Coord m) (𝓞 K)) (h : Coord m → ℝ) : Act K m where
  mat := .fromBlocks M 0 0 1
  h := Sum.elim h (fun _ => 0)
end Act
open Spectral OAI.NumberTheory.Transcendence.Arith
variable (s : Input K)
def cipher : Matrix (Coord s.m) (Coord s.m) (𝓞 K) :=
  .fromBlocks 1 (-s.L) 0 1
def cipherFlag (v : FinPlace K) : Matrix (Coord s.m) (Coord s.m) (𝓞 K) :=
  .fromBlocks 1 (-s.L) 0 ((s.flag v).mat.map fun z => (z : 𝓞 K))
def pureH (U t : ℝ) : Coord s.m → ℝ :=
  Sum.elim (fun _ => U) (fun _ => t)
def flagH (U t : ℝ) (v : FinPlace K) : Coord s.m → ℝ :=
  Sum.elim (fun _ => U) ![t + (s.flag v).w / 2, t - (s.flag v).w / 2]
def Act.pure (U t : ℝ) : Act K s.m :=
  .xOnly (cipher s) (pureH s U t)
def Act.mix (U t : ℝ) (v : FinPlace K) : Act K s.m where
  mat := .fromBlocks (cipherFlag s v) (cipherFlag s v) 0 1
  h := Sum.elim (flagH s U t v) (fun _ => 0)
end OAI.NumberTheory.Beal.Calibration
end
end
end

-- OAI.NumberTheory.Beal.Calibration.State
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

-- OAI.NumberTheory.Beal.Calibration.StateIdentities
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

-- OAI.NumberTheory.Beal.Calibration.Calibrated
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

-- OAI.NumberTheory.Beal.Calibration.StateBounds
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

-- OAI.NumberTheory.Beal.Calibration.Primed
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
