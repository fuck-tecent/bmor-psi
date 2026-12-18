import Conjectures.Erdos.Oai14Beal.CalibrationPart03
import Conjectures.Erdos.Oai14Beal.SpectralBoundPart01
import Conjectures.Erdos.P364.SpectralData

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, specialize the EMW inequality and prove step-one bounds.
-/

/- QMove.lean -/
section
section
section
noncomputable section

open Matrix NumberField Real
open scoped BigOperators

namespace OAI.NumberTheory.Beal.QCalibration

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

variable (s : QInput K)

def cipher : Matrix (Coord s.m) (Coord s.m) (𝓞 K) :=
  .fromBlocks 1 (-s.L) 0 1

def cipherFlag (v : FinPlace K) : Matrix (Coord s.m) (Coord s.m) (𝓞 K) :=
  .fromBlocks 1 (-s.L) 0 (s.flag v).mat

def pureH (U t : ℝ) : Coord s.m → ℝ :=
  Sum.elim (fun _ => U) (fun _ => t)

def flagH (U t : ℝ) (v : FinPlace K) : Coord s.m → ℝ :=
  Sum.elim (fun _ => U) ![t + (s.flag v).w / 2, t - (s.flag v).w / 2]

def Act.pure (U t : ℝ) : Act K s.m :=
  .xOnly (cipher s) (pureH s U t)

def Act.mix (U t : ℝ) (v : FinPlace K) : Act K s.m where
  mat := .fromBlocks (cipherFlag s v) (cipherFlag s v) 0 1
  h := Sum.elim (flagH s U t v) (fun _ => 0)

end OAI.NumberTheory.Beal.QCalibration

end
end
end

 
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.QCalibration
open Matrix NumberField Real
open Spectral OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K] {m : ℕ}

structure Trans (s : QInput K) where
  N : ℕ
  pos : 0 < N
  A : Matrix (Fin 2) (XCoord s.m) (𝓞 K)
  mat : Matrix (Coord s.m) (Coord s.m) (𝓞 K)
  unit : IsUnit mat
  row : ∀ (i : Fin 2),
    mat (.inr i) = (N : 𝓞 K) • (cipher s) (.inr i)
      + ∑ j : XCoord s.m, A i j • (cipher s) (.inl j)

def Act.neg (s : QInput K) (U t : ℝ) (T : Trans s) : Act K s.m :=
  .xOnly T.mat (pureH s (-U) (-t))

open Filter Module

structure MovesAPI (s : QInput K) : Prop where
  pure : ∀ U t, 0 ≤ t → t ≤ U →
    ∀ w, ∃ V : (Act.pure s U t).Vol w, V.pred = (U-t) * finrank ℚ K * s.j
  mix : ∀ U t v ε,
    0 ≤ t - (s.flag v).w/2 → t + (s.flag v).w/2 ≤ U → 0 < ε →
    ∀ᶠ D : ℕ in atTop, ∃ V : (Act.mix s U t v).Vol (-2 * log D),
      V.pred ≤ (U-t) * finrank ℚ K * s.j + finrank ℚ K * (s.flag v).w * s.S v + ε
  neg : ∀ U t ε,
    0 ≤ t → t ≤ U → 0 < ε →
    ∃ T : Trans s, ∀ w, ∃ V : (Act.neg s U t T).Vol w,
      V.pred ≤ (U-t) * finrank ℚ K * (2 * log T.N - s.j) + ε

variable (s : QInput K) (U t : ℝ) (v : FinPlace K) (T : Trans s)

lemma cipher_det : (cipher s).det = 1 := by
  rw [cipher, det_fromBlocks_zero₂₁, det_one, det_one, mul_one]

lemma cipherFlag_det : (cipherFlag s v).det = 1 := by
  rw [cipherFlag, det_fromBlocks_zero₂₁, det_one, one_mul]
  exact (s.flag v).det

lemma cipher_unit : IsUnit (cipher s) := by rw [isUnit_iff_isUnit_det, cipher_det]; exact isUnit_one

lemma cipherFlag_unit : IsUnit (cipherFlag s v) := by
  rw [isUnit_iff_isUnit_det, cipherFlag_det]
  exact isUnit_one

namespace Act

omit [NumberField K] in
lemma idle_unit : IsUnit (idle : Act K m).mat := isUnit_one

omit [NumberField K] in
lemma xOnly_unit {M : Matrix (Coord m) (Coord m) (𝓞 K)} (hM : IsUnit M) (h : Coord m → ℝ) :
    IsUnit (xOnly M h).mat := by
  rw [isUnit_iff_isUnit_det]
  rw [xOnly]
  dsimp
  rw [det_fromBlocks_zero₂₁,det_one,mul_one,← isUnit_iff_isUnit_det]
  exact hM

lemma pure_unit : IsUnit (Act.pure s U t).mat := xOnly_unit (cipher_unit s) _

lemma neg_unit : IsUnit (Act.neg s U t T).mat := xOnly_unit T.unit _

lemma mix_unit : IsUnit (Act.mix s U t v).mat := by
  rw [isUnit_iff_isUnit_det, mix]
  dsimp
  rw [det_fromBlocks_zero₂₁, det_one, cipherFlag_det,mul_one]
  exact isUnit_one

lemma pure_h_sum :
    ∑ i, (Act.pure s U t).h i = Fintype.card (XCoord s.m) * U + 2 * t := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [Act.pure, xOnly, pureH]

lemma mix_h_sum :
    ∑ i, (Act.mix s U t v).h i = Fintype.card (XCoord s.m) * U + 2 * t := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_two]
  simp [Act.mix, flagH]
  ring

lemma neg_h (i : Letter s.m) :
    (Act.neg s U t T).h i = -(Act.pure s U t).h i := by
  rcases i with ((i|i)|i)
  · rfl
  · rfl
  · exact (neg_zero).symm

lemma pure_h_mem {t U : ℝ} (ht : 0 ≤ t) (htu : t ≤ U) (i : Letter s.m) :
    (Act.pure s U t).h i ∈ Set.Icc 0 U := by
  rcases i with ((i|i)|i)
  · exact ⟨ht.trans htu, le_rfl⟩
  · exact ⟨ht, htu⟩
  · exact ⟨le_rfl, ht.trans htu⟩

lemma mix_h_mem {t U : ℝ} (ht : 0 ≤ t - (s.flag v).w/2) (htu : t + (s.flag v).w/2 ≤ U)
    (i : Letter s.m) :
    (Act.mix s U t v).h i ∈ Set.Icc 0 U := by
  have hh : t - (s.flag v).w/2 ≤ t + (s.flag v).w/2 := by
    linarith only [(s.flag v).w_nonneg]
  have hu := ht.trans (hh.trans htu)
  rcases i with ((i|i)|i)
  · exact ⟨hu, le_rfl⟩
  · fin_cases i
    · exact ⟨ht.trans hh, htu⟩
    · exact ⟨ht, hh.trans htu⟩
  · exact ⟨le_rfl, hu⟩

lemma neg_h_mem {t U : ℝ} (ht : 0 ≤ t) (htu : t ≤ U) (i : Letter s.m) :
    (Act.neg s U t T).h i ∈ Set.Icc (-U) 0 := by
  rw [neg_h]
  have ⟨h,h'⟩ := pure_h_mem s ht htu i
  exact ⟨neg_le_neg h', neg_nonpos.mpr h⟩

def idleVol (w : ℝ) : (idle : Act K m).Vol w where
  len _ := logScale w
  rank _ := 0
  lo _ := 1
  diag _ _ := Matrix.one_apply_eq _
  tri _ i j h := Or.inl (by simpa [Matrix.one_apply] using h)
  norm_sq σ i := by
    rw [idle]
    dsimp
    rw [one_mul, Matrix.map_one _ (by simp) (by simp)]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp
    · intro j _ h
      simp [Ne.symm h]
  total _ := rfl

lemma idle_pred (w : ℝ) : (idleVol (K := K) (m := m) w).pred = 0 := by
  unfold Vol.pred
  change ∑ i : Letter m, 0 * _ = _
  simp

end Act

end OAI.NumberTheory.Beal.QCalibration

end
end
end
end

/- QState.lean -/
section
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.QCalibration
open scoped Classical
open WindowPrice Spectral
open Real NumberField
open scoped Kronecker Classical BigOperators

variable {K : Type} [Field K] [NumberField K]

structure State (s : QInput K) (q : ℕ) (A : Type) where
  P : Packet K q (A × Letter s.m)

  B : Matrix A A (𝓞 K)

  d : A → ℝ

  old : A → Multiset (Slot K)

  κ : ℝ
  κ_pos : 0 < κ

  top : ℝ

variable {s : QInput K}

def currentSlots (s : QInput K) (D : Band) (i : Letter s.m) : Multiset (Slot K) :=
  (Finset.univ.filter (fun τ => i = .inl (.inl (s.slot τ)))).val.map fun τ => ⟨τ.val, D⟩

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
    (Fintype.card (Letter s.m) * S.h + s.k)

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

end OAI.NumberTheory.Beal.QCalibration

end
end
end

 
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.QCalibration
open scoped Classical
open WindowPrice Spectral
open Real NumberField
open scoped Kronecker Classical BigOperators

variable {K : Type} [Field K] [NumberField K]

theorem sum_currentSlots (s : QInput K) (D : Band)
    {M : Type*} [AddCommMonoid M] (f : Letter s.m → Slot K → M) :
    ∑ i, ((currentSlots s D i).map (f i)).sum =
      ∑ τ : s.B.H, f (.inl (.inl (s.slot τ))) ⟨τ.val,D⟩ := by
  simp only [currentSlots, Multiset.map_map]
  change ∑ i, ∑ τ ∈ Finset.univ.filter (fun τ => i = Sum.inl (.inl (s.slot τ))),
    f i ⟨τ.val,D⟩ = _
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

namespace State

variable {s : QInput K} {q : ℕ} {A : Type} [Fintype A] (S : State s q A)

theorem denom_pos [Nonempty A] (hq : 0 < q) : 0 < S.denom :=
  mul_pos (mul_pos S.P.angle.omega_pos (by positivity)) (by positivity)

theorem newMarks_eq_sum :
    S.newMarks = ∑ x : A, ∑ τ : s.B.H,
      S.P.marker (x, .inl (.inl (s.slot τ))) ⟨τ.val,S.band⟩ S.top := by
  unfold newMarks Packet.markers
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ =>
    sum_currentSlots s S.band (fun i z => S.P.marker (x,i) z S.top)

end State
end OAI.NumberTheory.Beal.QCalibration

end
end
end

 
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.QCalibration
open scoped Classical
open WindowPrice Spectral
open NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {s : QInput K}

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
    S.cost C (S.pureTest U (t - s.Δ)) ≤
      S.cost C (S.pureTest U t) -
        s.Δ * (2 * S.b - (Module.finrank ℚ K * s.j + 2 * s.k * s.band.len)) + ε
  mixed (v) : v ∈ small →
    S.cost C (S.mixTest U t v) ≤
      S.cost C (S.pureTest U t) +
        (2 * s.k * s.band.len * t + Module.finrank ℚ K * (s.flag v).w * s.S v) + ε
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

def Calibrated (s : QInput K) (C : TestPrice K) : Prop :=
  ∀ (U t : ℝ), s.Δ < t → t < U →
  (∀ v, (s.flag v).w / 2 < t) →
  (∀ v, t + (s.flag v).w / 2 < U) →
  ∀ (small : Finset (FinPlace K)) (M : ℕ), 0 < M →
  ∀ᶠ r : Rate in atTop, ∀ᶠ g : Rate in atTop,
    ∃ (q : ℕ) (A : Type) (_ : Fintype A) (_ : Nonempty A)
      (S : State s q A) (m : ℕ),
      0 < m ∧ M ∣ m ∧ S.Good C U t small g (r.r (-500)) m

end OAI.NumberTheory.Beal.QCalibration

end
end
end

 
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.QCalibration.State
open scoped Classical
open WindowPrice Spectral
open Real NumberField
open scoped Kronecker Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {s : QInput K} {q : ℕ} {A : Type}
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

end OAI.NumberTheory.Beal.QCalibration.State

end
end
end

 
section
section

namespace OAI.NumberTheory.Beal.QCalibration
open Spectral WindowPrice NumberField Filter
open scoped BigOperators

variable {K : Type} [Field K] [NumberField K]

def Taper (s : QInput K)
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
        + (2:ℝ) * s.k * s.band.len * (S.top - (𝔼 x, S.d x) - t)
        - g.r (-10000)
      ≤ cost (S.marks + S.taps a) / S.denom

end OAI.NumberTheory.Beal.QCalibration

end
end

 
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.QCalibration
open Matrix NumberField Real
open Spectral OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K]
open WindowPrice

def State.resNet {s : QInput K} {q : ℕ} {A : Type} [Fintype A]
    (S : State s q A) (C : TestPrice K) (a : Act K s.m) (m : ℕ) (H : ℝ) : ℝ :=
  S.cost C (S.oldMarks + S.taps a + S.reserve a m H) - S.resCost a m H

def Polar (s : QInput K) (C : TestPrice K) : Prop :=
  ∀ {q : ℕ} [NeZero q] {A : Type} [Fintype A] [Nonempty A]
    (S : State s q A) (U t : ℝ) (T : Trans s) (m M : ℕ) (H : ℝ),
    0 ≤ t → t ≤ U → (∀ x, S.d x + U ≤ H) → M ≠ 0 → m * T.N ∣ M →
    2 * S.resNet C .idle M H + (U-t) * 2 * Module.finrank ℚ K * log T.N ≤
      S.resNet C (.pure s U t) m H + S.cost C (S.oldMarks + S.taps (.neg s U t T))

end OAI.NumberTheory.Beal.QCalibration

end
end
end

 
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.QCalibration

open scoped Classical
open WindowPrice Spectral Matrix NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Kronecker Classical BigOperators

variable {K : Type} [Field K] [NumberField K]

section Forms

variable (s : QInput K) {M : Type*} [AddCommGroup M]

def cipherVal [Module (𝓞 K) M] (x : Coord s.m → M) (i : XCoord s.m) : M :=
  x (.inl i) - ∑ j, s.L i j • x (.inr j)

def flagVal [Module (𝓞 K) M] (v : FinPlace K) (x : Coord s.m → M) (i : Fin 2) : M :=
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

variable {s : QInput K} {q : ℕ} {A : Type} [Fintype A] (S : State s q A)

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
end OAI.NumberTheory.Beal.QCalibration

end
end
end

 
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.QCalibration.State

open WindowPrice ProbeCalculus Spectral Matrix NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {s : QInput K} {q : ℕ} {A : Type} [Fintype A] {S : State s q A}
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

end OAI.NumberTheory.Beal.QCalibration.State

end
end
end
end

/- QTest.lean -/
section
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.QNeutralSubstitution

open NumberField OAI.NumberTheory.Transcendence.Arith Cone WindowPrice

structure Signals (K : Type) [Field K] [NumberField K] {X : Type} (A : Env X)
    (J : Type) where
  cut : Cut
  y : J → X → Fin 2 → 𝓞 K
  typed : ∀ j, A.Typed cut.I (y j)
  t : J → ℝ

namespace Signals

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J : Type} (Y : Signals K A J) (s : QInput K)

def Large : Prop :=
  (∀ j, s.Δ ≤ Y.t j) ∧ (∀ j v, (s.flag v).w / 2 ≤ Y.t j)

def arg (j : J) (i : Fin 2) : Tap K A where
  cut := Y.cut
  x a := Y.y j a i
  typed := (Y.typed j).post (fun v => v i)
  m := 0

def flagArg (F : QFlag K) (j : J) (i : Fin 2) : Tap K A where
  cut := Y.cut
  x a := ∑ k, (F.mat i k : 𝓞 K) * Y.y j a k
  typed := (Y.typed j).post (fun v => ∑ k, (F.mat i k : 𝓞 K) * v k)
  m := 0

variable [Fintype J]

def taps (d : ℝ) : Test K A :=
  ∑ j, ∑ i, Test.tap (Y.arg j i) (Y.t j - d)

def flagTaps (F : QFlag K) : Test K A :=
  ∑ j, ∑ i, Test.tap (Y.flagArg F j i)
    (Y.t j + if i = 0 then F.w / 2 else -(F.w / 2))

lemma only_taps (d : ℝ) : (Y.taps d).Taps := by simp [Test.Taps, taps]

lemma flag_only_taps (F : QFlag K) : (Y.flagTaps F).Taps := by simp [Test.Taps, flagTaps]

end Signals
end OAI.NumberTheory.Beal.QNeutralSubstitution

end
end
end

 
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.QCalibration.State

open WindowPrice Spectral NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {s : QInput K} {q : ℕ} {A : Type}
  [Fintype A] (S : State s q A)

def signals (t : ℝ) : QNeutralSubstitution.Signals K S.P.env (A × Fin q) where
  cut := S.P.angle.cut
  y j x i := S.X j x (.inr i)
  typed _ := S.P.typed _
  t j := S.d j.1 + t

def lockTest (U : ℝ) : Test K S.P.env :=
  (∑ j : A × Fin q, ∑ i, S.ask (fun x => cipherVal s (S.X j x) i) (S.d j.1 + U)) +
  (∑ j : A × Fin q, ∑ i, S.ask (fun x => S.Z j x i) (S.d j.1))

def neutralTest (U : ℝ) : Test K S.P.env :=
  S.marks + S.lockTest U

def flagTest (U t : ℝ) (v : FinPlace K) : Test K S.P.env :=
  S.neutralTest U + (S.signals t).flagTaps (s.flag v)

def archive : Test K S.P.env :=
  S.oldMarks + S.taps .idle

def archivePlus (m : ℕ) (H : ℝ) : Test K S.P.env :=
  S.archive + S.reserve .idle m H

theorem neutralTest_add (U t c : ℝ) :
    S.neutralTest U + (S.signals t).taps c = S.pureTest U (t-c) := by
  rw [neutralTest, pureTest, add_assoc]
  congr 1
  rw [lockTest, add_right_comm, taps_eq]
  rw [QNeutralSubstitution.Signals.taps, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs =>
    rw [Fintype.sum_sum_type]
    lhs; rw [Fintype.sum_sum_type]
  simp only [resp_pure]
  simp only [Act.pure, Act.xOnly, pureH, Sum.elim_inl, Sum.elim_inr, add_zero,
    ← add_sub_assoc]
  rfl

theorem flagTaps_eq (U t : ℝ) (v : FinPlace K) :
    (S.signals t).flagTaps (s.flag v) =
      ∑ j : A × Fin q, ∑ i, S.ask (fun x => flagVal s v (S.X j x) i)
        (S.d j.1 + flagH s U t v (.inr i)) := by
  unfold QNeutralSubstitution.Signals.flagTaps
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [flagVal, zsmul_eq_mul]
  refine congrArg (Test.tap _) ?_
  fin_cases i <;> simp [signals, flagH] <;> ring

theorem lockTest_taps (U : ℝ) : (S.lockTest U).Taps := by
  simp [lockTest, ask, Test.Taps]

theorem neutralTest_pure (U : ℝ) : (S.neutralTest U).Pure :=
  (Test.all_add ..).mpr ⟨S.marks_pure, (S.lockTest_taps U).pure⟩

theorem fee_neutralTest (U : ℝ) : (S.neutralTest U).fee = S.marks.fee := by
  rw [neutralTest, map_add, (S.lockTest_taps U).fee, add_zero]

theorem archive_pure : S.archive.Pure :=
  (Test.all_add ..).mpr ⟨S.oldMarks_pure, (S.taps_taps _).pure⟩

theorem archivePlus_pure (m : ℕ) (H : ℝ) : (S.archivePlus m H).Pure :=
  (Test.all_add ..).mpr ⟨S.archive_pure, (S.reserve_taps _ _ _).pure⟩

theorem fee_archivePlus (m : ℕ) (H : ℝ) : (S.archivePlus m H).fee = S.oldMarks.fee := by
  rw [archivePlus, archive, map_add, map_add, (S.taps_taps _).fee,
    (S.reserve_taps _ _ _).fee, add_zero, add_zero]

section Splice

open Cone

def splice (x y : S.P.Assign) : S.P.Assign
  | (a, .inl i) => x (a,.inl i)
  | (a, .inr i) => y (a,.inr i)

omit [Fintype A] in
@[simp] theorem splice_splice (x y : S.P.Assign) :
    S.splice (S.splice x y) (S.splice y x) = x := by
  funext ⟨a, i⟩
  cases i <;> rfl

def swapZ : Equiv.Perm (S.P.Assign × S.P.Assign) where
  toFun p := (S.splice p.1 p.2, S.splice p.2 p.1)
  invFun p := (S.splice p.1 p.2, S.splice p.2 p.1)
  left_inv p := by simp
  right_inv p := by simp

theorem splice_rel {I : Sector} {x x' y y' : S.P.Assign}
    (hx : S.P.env.rel I x x') (hy : S.P.env.rel I y y') :
    S.P.env.rel I (S.splice x y) (S.splice x' y') := by
  rintro ⟨a, i|i⟩
  · exact hx (a,.inl i)
  · exact hy (a,.inr i)

theorem swapZ_isIso :
    (S.P.env.prod S.P.env).IsIso (S.P.env.prod S.P.env) S.swapZ := by
  rw [Env.isIso_iff]
  constructor <;> exact fun _ _ _ h => ⟨S.splice_rel h.1 h.2, S.splice_rel h.2 h.1⟩

@[simp] theorem X_splice (j : A × Fin q) (x y : S.P.Assign) :
    S.X j (S.splice x y) = S.X j x := rfl

@[simp] theorem Z_splice (j : A × Fin q) (x y : S.P.Assign) :
    S.Z j (S.splice x y) = S.Z j y := rfl

end Splice

end OAI.NumberTheory.Beal.QCalibration.State

end
end
end

namespace OAI.NumberTheory.Beal.QInput
open Spectral Function
variable {K : Type} [Field K] [NumberField K] (s : QInput K)
theorem finite_δ : HasFiniteSupport s.δ := finite_delta _

theorem finite_w : HasFiniteSupport (fun v ↦ (s.flag v).w) :=
  s.finite.subset fun _ hv hn ↦ hv hn.1

theorem finite_psi : HasFiniteSupport (fun v ↦ (s.flag v).psi s.band) :=
  s.finite.subset fun _ hv hn ↦ hv (hn.psi_eq_zero s.band)

theorem exists_bound_w : ∃ t, ∀ v, (s.flag v).w ≤ t := by
  obtain ⟨t, ht⟩ := ((s.finite.image (fun v ↦ (s.flag v).w)).insert 0).bddAbove
  refine ⟨t, fun v ↦ ht ?_⟩
  by_cases hv : (s.flag v).Null
  · exact Or.inl hv.1
  · exact Or.inr ⟨v, hv, rfl⟩


end OAI.NumberTheory.Beal.QInput
end

/- QRule.lean -/
section
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.QNeutralSubstitution

open NumberField OAI.NumberTheory.Transcendence.Arith Cone WindowPrice ProbeCalculus Filter

variable {K : Type} [Field K] [NumberField K]

def Supply (s : QInput K) {X J : Type} [Finite X] [Nonempty X] [Fintype J]
    {A : Env X} (Y : Signals K A J) (T : Test K A) {κ : ℝ} (hk : 0 < κ)
    (δ : ℝ) (v : FinPlace K) : Prop :=
  ∀ (a : ℝ), 0 < a → a ≤ 1 →
  ∀ (L : ScaledModel v κ) (W : World L.series) (x : W.Val (fun _ => X)),
    W.Sees (((T + Y.taps 0).scale a).read L) x →
    ∀ j (τ : s.B.H), L.Feeds W Y.cut ⟨τ.val, s.band.scale κ hk⟩ (a * (Y.t j + δ))
      (fun i w => ∑ k, s.L (s.slot τ) k * Y.y j (x i w) k)

def Rule (P : PriceSystem K) (s : QInput K) : Prop :=
  ∀ {X J : Type} [Finite X] [Nonempty X] [Fintype J] {A : Env X}
    (Y : Signals K A J) (T : Test K A),
  Y.Large s → T.Pure →
  ∀ {κ : ℝ} (hk : 0 < κ) {δ : ℝ}, 0 < δ → (∀ᶠ v in cofinite, Supply s Y T hk δ v) →
  ∀ (S H : Finset (FinPlace K)), (∀ v, (s.flag v).w ≠ 0 → v ∈ S) → Disjoint S H →
    ∑ v ∈ S, v.place.weight *
      (P.C.cost (T + Y.taps 0) - (P.W v κ).cost (T + Y.flagTaps (s.flag v))) +
    ∑ v ∈ H, v.place.weight *
      (P.C.cost (T + Y.taps 0) - (P.W v κ).cost (T + Y.taps 0)) ≤
    P.C.cost (T + Y.taps s.Δ) - P.C.cost (T + Y.taps 0) + κ * T.fee

end OAI.NumberTheory.Beal.QNeutralSubstitution

end
end
end
end
