import Conjectures.Erdos.Oai14Beal.Rate
import Conjectures.Erdos.Oai14Beal.WindowPricePart01
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/

/- OAI/NumberTheory/Beal/Calibration/SweepDefinitions.lean -/
section
section
noncomputable section

open NumberField Real Matrix
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration
open WindowPrice

structure Rebate (K : Type) [Field K] [CharZero K] (A : Type) where
  slot : Slot K
  active : Finset A
  f : A → ℝ
  F : Matrix A A (𝓞 K)
  C : Matrix A A (𝓞 K)
  D : Matrix A A (𝓞 K)

variable {K : Type} [Field K] [NumberField K]
variable {q : ℕ} {A : Type} {J : Type}
variable [Fintype A] [DecidableEq A] [Fintype J]

structure Rebate.Valid (r : Rebate K A) (B : Matrix A A (𝓞 K)) (h : A → ℝ) : Prop where
  factor : r.F * B = r.C
  inv : r.D * r.C = 1
  active_C : ∀ a ∈ r.active, ∀ b, r.C a b ≠ 0 → b ∈ r.active
  active_D : ∀ a ∈ r.active, ∀ b, r.D a b ≠ 0 → b ∈ r.active
  tri : ∀ a ∈ r.active, ∀ b, r.F a b ≠ 0 → r.f a ≤ h b

structure SweepData (K : Type) [Field K] [NumberField K] (q : ℕ) (A J : Type) where
  P : Packet K q A
  B : Matrix A A (𝓞 K)
  h : A → ℝ
  top : ℝ
  slots : A → Multiset (Slot K)
  reb : J → Rebate K A
  len : (K →+* ℂ) → A → ℝ
  lo : (K →+* ℂ) → Matrix A A ℂ
  rank : A → ℕ

  base : ℝ

namespace SweepData

variable (s : SweepData K q A J)

def test : Test K s.P.env :=
  s.P.markers s.slots s.top + s.P.taps s.B s.h

def pred : ℝ :=
  𝔼 a, (s.h a * (∑ σ, s.len σ a) +
    ∑ j, if a ∈ (s.reb j).active then
      2 * (s.reb j).slot.band.len * (s.top - (s.reb j).f a)
    else 0)

structure Valid (g : Rate) : Prop where
  q_pos : 0 < q
  angle : s.P.angle.η = g.r (-1_000_000_000)
  tame : ∀ a, s.P.stage.Tame (s.P.leaf a) (g.r 10)
  width : ∀ a, (s.P.leaf a).width ∈ Set.Icc (g.r 490000) (g.r 510000)
  base : s.base ∈ Set.Icc 0 (g.r 12000)
  depth : ∀ a, s.h a ≤ g.r 12000
  top : s.top = g.r 200000
  slots : ∀ a, s.slots a =
    ∑ j, if a ∈ (s.reb j).active then {(s.reb j).slot} else 0
  rebate : ∀ j, (s.reb j).Valid s.B s.h
  freq_lo : ∀ j, exp (-(g.r 70000)) ≤ (s.reb j).slot.band.lo
  freq_hi : ∀ j, (s.reb j).slot.band.hi ≤ exp (g.r 70000)
  apart : ∀ j k, j ≠ k →
    ((s.reb j).slot.band = (s.reb k).slot.band ∧ (s.reb j).slot.σ ≠ (s.reb k).slot.σ) ∨
    (s.reb j).slot.band.hi ≤ (s.reb k).slot.band.lo ∨
    (s.reb k).slot.band.hi ≤ (s.reb j).slot.band.lo
  count : Fintype.card J ≤ g.n 12000
  diag : ∀ σ a, s.lo σ a a = 1
  tri : ∀ σ a b, s.lo σ a b ≠ 0 → a = b ∨ s.rank b < s.rank a ∧ s.h a ≤ s.h b
  norm_sq : ∀ σ a,
    ∑ b, ‖(s.lo σ * s.B.map (fun x => σ x)) a b‖ ^ 2 *
      exp (2 * (2 * (s.P.leaf b).width)) ≤ exp (2 * s.len σ a)
  total : ∀ σ, ∑ a, s.len σ a = ∑ a, 2 * (s.P.leaf a).width
  len : ∀ σ a, s.len σ a ∈ Set.Icc 0 (g.r 600000)
  mean : (𝔼 a, s.h a) ≤ s.base + g.r 6000
  tail : (𝔼 a, max (s.base - s.h a) 0) ≤ g.r (-9_000_000)

end SweepData

def SweepUpper (K : Type) [Field K] [NumberField K] (g : Rate)
    (cost : ∀ {X : Type} [Finite X] [Nonempty X] {e : Cone.Env X}, Test K e → ℝ) : Prop :=
  ∀ {q : ℕ} {A J : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype J]
    (s : SweepData K q A J), s.Valid g →
      cost s.test / (q * s.P.angle.ω * Fintype.card A) ≤ s.pred + g.r 7500

end OAI.NumberTheory.Beal.Calibration

end
end
end

/- OAI/NumberTheory/Beal/Calibration/SweepSetup.lean -/
section
section
noncomputable section

open NumberField Real Module Matrix
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration
open WindowPrice

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}

namespace SweepData
variable (s : SweepData K q A J)

def labels [DecidableEq A] [Fintype J] (a : A) : Finset J :=
  Finset.univ.filter (fun j => a ∈ (s.reb j).active)

section
variable [DecidableEq A] [Fintype J]

theorem mem_labels {a : A} {j : J} :
    j ∈ s.labels a ↔ a ∈ (s.reb j).active := by simp [labels]

end

def depth (a : A) : ℝ := max s.base (s.h a)

def level (a : A) (j : J) : ℝ := max s.base ((s.reb j).f a)

def vol (a : A) : ℝ := ∑ σ, s.len σ a

def band (j : J) : Band := (s.reb j).slot.band

theorem base_le_depth (a : A) : s.base ≤ s.depth a := le_max_left ..

theorem base_le_level (a : A) (j : J) : s.base ≤ s.level a j := le_max_left ..

variable [Fintype A]

def leafCost : ℝ :=
  2 * s.base * s.P.angle.ω * ∑ a, log (Fintype.card (s.P.leaf a).α)

def entropy (c e : ℝ) : ℝ :=
  q * (s.P.angle.ω * ∑ a, (s.depth a - s.base) * (s.vol a + c)) +
  q * Fintype.card A * e

variable [DecidableEq A] [Fintype J]

def markerCost : ℝ :=
  2 * q * s.P.angle.ω * ∑ a, ∑ j ∈ s.labels a,
    (s.P.angle.leaf (s.band j)).len * (s.top - s.base)

def reward (H : ℝ) : ℝ :=
  q * s.P.angle.ω * ∑ a, ∑ j ∈ s.labels a, 2 * (s.band j).len * (H - s.base)

def padding (H : ℝ) : ℝ :=
  q * s.P.angle.ω * ∑ a, ∑ j ∈ s.labels a, 2 * (s.band j).len * (H - s.level a j)

namespace Valid
variable {g : Rate} {s : SweepData K q A J} (hs : s.Valid g)
include hs

theorem base_nonneg : 0 ≤ s.base := hs.base.1

theorem depth_le (a : A) : s.depth a ≤ g.r 12000 :=
  max_le hs.base.2 (hs.depth a)

theorem slots_eq (a : A) :
    s.slots a = ∑ j ∈ s.labels a, {(s.reb j).slot} := by
  rw [hs.slots, labels, Finset.sum_filter]

theorem markers_eq (t : ℝ) :
    s.P.markers s.slots t = ∑ a, ∑ j ∈ s.labels a, s.P.marker a (s.reb j).slot t := by
  unfold Packet.markers
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hs.slots_eq]
  classical
  induction s.labels a using Finset.induction_on with
  | empty => simp
  | @insert j u hj ih => simp [Finset.sum_insert hj, ih]

theorem level_le_depth (a b : A) (j : J) (ha : j ∈ s.labels a)
    (hne : (s.reb j).F a b ≠ 0) : s.level a j ≤ s.depth b :=
  max_le_max_left _ ((hs.rebate j).tri a ((s.mem_labels).mp ha) b hne)

theorem level_le (a : A) (j : J) (ha : j ∈ s.labels a) :
    s.level a j ≤ g.r 12000 := by
  have h := (hs.rebate j).inv
  rw [mul_eq_one_comm, ← (hs.rebate j).factor, mul_assoc] at h
  have hex : ∃ b, (s.reb j).F a b ≠ 0 := by
    by_contra! hf
    simpa [Matrix.mul_apply, hf] using Matrix.ext_iff.mpr h a a
  obtain ⟨b, hb⟩ := hex
  exact (hs.level_le_depth a b j ha hb).trans (hs.depth_le b)

end Valid
end SweepData
end OAI.NumberTheory.Beal.Calibration

end
end
end

/- OAI/NumberTheory/Beal/Calibration/TreeFrame.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Calibration.Tree

open Real NumberField
open scoped BigOperators Classical Kronecker

variable {K : Type} [Field K] [NumberField K]

variable {A A' J J' : Type}

structure Frame (K : Type) [Field K] [NumberField K] (A J : Type) where
  mat : Matrix A A (𝓞 K)
  h : A → ℝ

  scale : A → ℝ
  len : (K →+* ℂ) → A → ℝ
  lo : (K →+* ℂ) → Matrix A A ℂ
  rank : A → ℕ
  reb : J → Rebate K A

namespace Frame

variable [Fintype A] [Fintype A'] [DecidableEq A] [DecidableEq A']
variable (x : Frame K A J) (y : Frame K A' J')

structure Sound : Prop where
  unit : IsUnit x.mat
  diag : ∀ σ a, x.lo σ a a = 1
  tri : ∀ σ a b, x.lo σ a b ≠ 0 → a = b ∨ x.rank b < x.rank a ∧ x.h a ≤ x.h b
  norm_sq : ∀ σ a,
    ∑ b, ‖(x.lo σ * x.mat.map (fun w => σ w)) a b‖ ^ 2 * exp (2 * x.scale b) ≤
      exp (2 * x.len σ a)
  total : ∀ σ, ∑ a, x.len σ a = ∑ a, x.scale a
  rebate : ∀ j, (x.reb j).Valid x.mat x.h

def passive (z : Slot K) : Rebate K A where
  slot := z
  active := .univ
  f := x.h
  F := 1
  C := x.mat
  D := x.mat⁻¹

def tensorReb (l : Rebate K A) (r : Rebate K A') : Rebate K (A × A') where
  slot := l.slot 
  active := l.active ×ˢ r.active
  f a := l.f a.1 + r.f a.2
  F := l.F ⊗ₖ r.F
  C := l.C ⊗ₖ r.C
  D := l.D ⊗ₖ r.D

def tensor : Frame K (A × A') (J ⊕ J') where
  mat := x.mat ⊗ₖ y.mat
  h a := x.h a.1 + y.h a.2
  scale a := x.scale a.1 + y.scale a.2
  len σ a := x.len σ a.1 + y.len σ a.2
  lo σ := x.lo σ ⊗ₖ y.lo σ
  rank a := x.rank a.1 + y.rank a.2
  reb := Sum.elim
    (fun j => tensorReb (x.reb j) (y.passive (x.reb j).slot))
    (fun j => tensorReb (x.passive (y.reb j).slot) (y.reb j))

variable {x y}

private theorem valid_passive (hx : x.Sound) (z : Slot K) :
    (x.passive z).Valid x.mat x.h where
  factor := one_mul _
  inv := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hx.unit)
  active_C := fun _ _ _ _ => Finset.mem_univ _
  active_D := fun _ _ _ _ => Finset.mem_univ _
  tri := by
    intro a _ b h
    have : a = b := by simpa [passive, Matrix.one_apply] using h
    cases this; exact le_rfl

private theorem valid_tensorReb {l : Rebate K A} {r : Rebate K A'}
    (hl : l.Valid x.mat x.h) (hr : r.Valid y.mat y.h) :
    (tensorReb l r).Valid (x.tensor y).mat (x.tensor y).h := by
  constructor
  · simp only [tensor, tensorReb, ← Matrix.mul_kronecker_mul, hl.factor, hr.factor]
  · simp only [tensorReb, ← Matrix.mul_kronecker_mul, hl.inv, hr.inv,
      Matrix.one_kronecker_one]
  all_goals
    rintro ⟨a,a'⟩ ha ⟨b,b'⟩ hab
    simp only [tensorReb, Matrix.kronecker_apply, mul_ne_zero_iff] at hab
    obtain ⟨ha₁,ha₂⟩ := Finset.mem_product.mp ha
  · exact Finset.mem_product.mpr ⟨hl.active_C _ ha₁ _ hab.1, hr.active_C _ ha₂ _ hab.2⟩
  · exact Finset.mem_product.mpr ⟨hl.active_D _ ha₁ _ hab.1, hr.active_D _ ha₂ _ hab.2⟩
  · exact add_le_add (hl.tri _ ha₁ _ hab.1) (hr.tri _ ha₂ _ hab.2)

theorem sound_tensor (hx : x.Sound) (hy : y.Sound) : (x.tensor y).Sound where
  unit := by
    simp only [tensor]
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_kronecker]
    exact (((Matrix.isUnit_iff_isUnit_det _).mp hx.unit).pow _).mul
      (((Matrix.isUnit_iff_isUnit_det _).mp hy.unit).pow _)
  diag := by
    rintro σ ⟨a,a'⟩
    simp only [tensor, Matrix.kronecker_apply, hx.diag, hy.diag, mul_one]
  tri := by
    rintro σ ⟨a,a'⟩ ⟨b,b'⟩ h
    simp only [tensor, Matrix.kronecker_apply, mul_ne_zero_iff] at h ⊢
    rcases hx.tri _ _ _ h.1 with rfl | ⟨hlt,hle⟩ <;>
      rcases hy.tri _ _ _ h.2 with rfl | ⟨hlt',hle'⟩
    · exact .inl rfl
    · exact .inr ⟨by omega, add_le_add le_rfl hle'⟩
    · exact .inr ⟨by omega, add_le_add hle le_rfl⟩
    · exact .inr ⟨by omega, add_le_add hle hle'⟩
  total := by
    intro σ
    simp only [tensor, Fintype.sum_prod_type, Finset.sum_add_distrib, hy.total,
      Finset.sum_const, ← Finset.smul_sum, hx.total]
  rebate := by
    rintro (j|j)
    · exact valid_tensorReb (hx.rebate j) (valid_passive hy _)
    · exact valid_tensorReb (valid_passive hx _) (hy.rebate j)
  norm_sq := by
    rintro σ ⟨a,a'⟩
    have hmap :
        (x.mat ⊗ₖ y.mat).map (fun w => σ w) =
        x.mat.map (fun w => σ w) ⊗ₖ y.mat.map (fun w => σ w) := by
      ext ⟨i,i'⟩ ⟨j,j'⟩
      simp
    simp only [tensor, hmap, ← Matrix.mul_kronecker_mul, Fintype.sum_prod_type,
      Matrix.kronecker_apply, norm_mul, mul_pow, mul_add, exp_add]
    refine le_trans (le_of_eq ?_) (mul_le_mul (hx.norm_sq σ a) (hy.norm_sq σ a')
      (by positivity) (exp_pos _).le)
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

variable (x y)
variable [Fintype J] [Fintype J']

def slots (a : A) : Multiset (Slot K) :=
  ∑ j, if a ∈ (x.reb j).active then {(x.reb j).slot} else 0

theorem slots_tensor (a : A × A') :
    (x.tensor y).slots a = x.slots a.1 + y.slots a.2 := by
  simp only [slots, tensor, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    tensorReb, passive, Finset.mem_product, Finset.mem_univ, and_true, true_and]

omit [Fintype A] in
theorem card_slots (a : A) :
    (x.slots a).card = ∑ j, if a ∈ (x.reb j).active then 1 else 0 := by
  simp [slots, Multiset.card_sum, apply_ite]

omit [Fintype A] in
theorem card_slots_le (a : A) :
    (x.slots a).card ≤ Fintype.card J := by
  rw [x.card_slots, Finset.sum_boole, Nat.cast_id]
  exact Finset.card_filter_le ..

omit [Fintype A] in
theorem of_mem_slots {a : A} {z : Slot K} (hz : z ∈ x.slots a) :
    ∃ j, z = (x.reb j).slot := by
  obtain ⟨j,_,h⟩ := Multiset.mem_sum.mp hz
  split at h
  · exact ⟨j, Multiset.mem_singleton.mp h⟩
  · simp at h

def row (top : ℝ) (a : A) : ℝ :=
  x.h a * (∑ σ, x.len σ a) +
  ∑ j, if a ∈ (x.reb j).active then
    2 * (x.reb j).slot.band.len * (top - (x.reb j).f a) else 0

def slope (a : A) : ℝ :=
  (∑ σ, x.len σ a) -
  ∑ j, if a ∈ (x.reb j).active then 2 * (x.reb j).slot.band.len else 0

def pred (top : ℝ) : ℝ := 𝔼 a, x.row top a

theorem row_tensor (top : ℝ) (a : A × A') :
    (x.tensor y).row top a = x.row top a.1 + y.row top a.2 +
      (x.slope a.1 * y.h a.2 + x.h a.1 * y.slope a.2) := by
  simp only [row, slope, tensor, Fintype.sum_sum_type, Finset.sum_add_distrib,
    Sum.elim_inl, Sum.elim_inr, tensorReb, passive,
    Finset.mem_product, Finset.mem_univ, and_true, true_and]
  have l (p : Prop) [Decidable p] (b f : ℝ) :
      (if p then b * (top - (f + y.h a.2)) else (0 : ℝ)) =
      (if p then b * (top - f) else 0) - (if p then b else 0) * y.h a.2 := by
    split <;> ring
  have r (p : Prop) [Decidable p] (b f : ℝ) :
      (if p then b * (top - (x.h a.1 + f)) else (0 : ℝ)) =
      (if p then b * (top - f) else 0) - (if p then b else 0) * x.h a.1 := by
    split <;> ring
  simp only [l, r, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

theorem pred_tensor [Nonempty A] (top : ℝ) :
    Fintype.card A' * ((x.tensor y).pred top - x.pred top) =
      (∑ i, y.row top i)
      + (𝔼 a, x.slope a) * (∑ i, y.h i)
      + (𝔼 a, x.h a) * (∑ i, y.slope i) := by
  unfold pred
  rw [← Finset.univ_product_univ, Finset.expect_product, mul_sub, Finset.mul_expect]
  simp only [Fintype.card_mul_expect]
  simp only [row_tensor, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, Finset.expect_add_distrib]
  rw [Fintype.expect_const]
  simp only [← Finset.mul_expect, ← Finset.expect_mul]
  ring

omit [Fintype A] in
theorem active_const (a : A) (c : ℝ) :
    (∑ j, if a ∈ (x.reb j).active then c else 0) = c * (x.slots a).card := by
  rw [x.card_slots, Nat.cast_sum, Finset.mul_sum]
  simp [mul_ite]

theorem mean_slope (hx : x.Sound) (B : ℝ)
    (hb : ∀ j, (x.reb j).slot.band.len = B) :
    (𝔼 a, x.slope a) = Module.finrank ℚ K * (𝔼 a, x.scale a)
      - 2 * B * (𝔼 a, ((x.slots a).card : ℝ)) := by
  simp only [slope, hb, x.active_const, Finset.expect_sub_distrib, ← Finset.mul_expect]
  apply congrArg (· - _)
  rw [Finset.expect_sum_comm]
  have hm (σ) : (𝔼 a, x.len σ a) = 𝔼 a, x.scale a := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, hx.total]
  simp only [hm, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Embeddings.card]

def erase : Frame K A Empty :=
  { x with reb := Empty.elim }

omit [Fintype A] [Fintype J] in
@[simp] theorem slots_erase (a : A) : x.erase.slots a = 0 := by simp [slots]

omit [Fintype J] in
theorem sound_erase (hx : x.Sound) : x.erase.Sound where
  unit := hx.unit
  diag := hx.diag
  tri := hx.tri
  total := hx.total
  norm_sq := hx.norm_sq
  rebate := fun j => Empty.elim j

theorem pred_erase (top B H : ℝ) (hB : 0 ≤ B)
    (hb : ∀ j, (x.reb j).slot.band.len = B)
    (hh : ∀ j a, (x.reb j).f a ≤ H) :
    x.erase.pred top ≤ x.pred top -
      2 * B * (top - H) * (𝔼 a, ((x.slots a).card : ℝ)) := by
  rw [le_sub_iff_add_le, Finset.mul_expect]
  unfold pred
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro a _
  rw [← x.active_const, row, row]
  simp only [Fintype.sum_empty, add_zero, erase]
  apply add_le_add le_rfl
  refine Finset.sum_le_sum ?_
  intro j _
  rw [hb]
  split
  · exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hh _ _) _) (by positivity)
  · exact le_rfl

def root (H w : ℝ) : Frame K Unit Empty where
  mat := 1
  h _ := H
  scale _ := w
  len _ _ := w
  lo _ := 1
  rank _ := 0
  reb := Empty.elim

theorem sound_root (H w : ℝ) : (root (K := K) H w).Sound where
  unit := isUnit_one
  diag _ _ := Matrix.one_apply_eq _
  tri _ _ _ _ := .inl (Subsingleton.elim ..)
  total _ := rfl
  norm_sq σ a := by
    cases a
    simp [root]
  rebate := fun j => Empty.elim j

theorem pred_root (top H w : ℝ) :
    (root (K := K) H w).pred top = H * (Module.finrank ℚ K * w) := by
  simp [pred, row, root, Embeddings.card]

end Frame

end OAI.NumberTheory.Beal.Calibration.Tree

end
end
end

/- OAI/NumberTheory/Beal/Calibration/TaperRamp.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Calibration.Taper

variable {q : ℕ}

def ramp (H : ℝ) (i : Fin q) : ℝ := H - H / q * i.val

def top₁ (a : Angle) (H : ℝ) (i : Fin q) : ℝ :=
  (1-a.η) / 2 * (H + ramp H i)

def top₂ (a : Angle) (H : ℝ) (i : Fin q) : ℝ :=
  (1-a.η) / 2 * ramp H i

def charge (a : Angle) (D : Band) (e H M : ℝ) (i : Fin q) : ℝ :=
  e * 2 * (a.leaf D).len * max (ramp H i - M) 0

def rebate (a : Angle) (D : Band) (e H d : ℝ) (i : Fin q) : ℝ :=
  e * D.len * (top₁ a H i + top₂ a H i - 2 * d)

def waste (a : Angle) (D : Band) (e H M : ℝ) (q : ℕ) : ℝ :=
  e * (D.len * (H / q / 2 + M^2 / H + 2 * a.η * H) + 6 * a.η * H)

variable {H : ℝ}

theorem ramp_nonneg (h : 0 < H) (i : Fin q) : 0 ≤ ramp H i := by
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (Fin.pos i)
  rw [ramp, sub_nonneg]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr i.isLt.le)
    (div_pos h hq).le).trans_eq (div_mul_cancel₀ H hq.ne')

theorem ramp_le (h : 0 < H) (i : Fin q) : ramp H i ≤ H := sub_le_self _ (by positivity)

theorem tops (a : Angle) (h : 0 < H) (i : Fin q) :
    0 ≤ top₂ a H i ∧ top₂ a H i ≤ top₁ a H i ∧ top₁ a H i ≤ H := by
  have hl := ramp_nonneg h i
  have hm : 0 ≤ 1 - a.η := by linarith [a.small]
  unfold top₁ top₂
  refine ⟨by positivity, mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h.le)
    (by positivity), ?_⟩
  linear_combination (ramp_le h i) / 2 + (H + ramp H i) * a.pos.le / 2

variable {i j k : Fin q}

theorem tops_feed (a : Angle) (h : 0 < H) (hk : i.val + j.val = k.val) :
    top₁ a H k ≤ (1-a.η) / 2 * (ramp H i + ramp H j) ∧
    top₂ a H k ≤ (1-a.η) / 2 * min (ramp H i) (ramp H j) := by
  have eq : ramp H i + ramp H j = H + ramp H k := by
    simp only [ramp, ← hk, Nat.cast_add]
    ring
  rw [top₁, eq]
  exact ⟨le_rfl, mul_le_mul_of_nonneg_left
    (le_min (by linarith [ramp_le h j]) (by linarith [ramp_le h i])) (by linarith [a.small])⟩

theorem tops_wrap (a : Angle) (hk : i.val + j.val = k.val + q) :
    top₂ a H k ≤ (1-a.η) / 2 * (ramp H i + ramp H j) := by
  have pq : 0 < (q : ℝ) := Nat.cast_pos.mpr (Fin.pos i)
  have eq : ramp H i + ramp H j = ramp H k := by
    have hk' : (i.val : ℝ) + j.val = (k.val : ℝ) + q := by exact_mod_cast hk
    unfold ramp
    linear_combination -(H / q) * hk' - div_mul_cancel₀ H pq.ne'
  rw [top₂, eq]

private def quad (H M z : ℝ) : ℝ :=
  z * (H-z) / 2 + max (M-z) 0 ^ 2

private theorem quad_step (M z : ℝ) {u : ℝ} (hu : 0 < u) :
    z - H / 2 + 2 * max (M-z) 0 ≤
      u/2 + (quad H M (z-u) - quad H M z) / u := by
  rw [← sub_le_iff_le_add', le_div_iff₀ hu]
  unfold quad
  rcases le_total (M-z) 0 with hx|hx
  · rw [max_eq_right hx]
    linear_combination sq_nonneg (max (M-(z-u)) 0)
  · rw [max_eq_left hx, max_eq_left (by linarith)]
    linear_combination sq_nonneg u

private theorem ramp_sum (h : 0 < H) (hq : 0 < q) {M : ℝ} (hM : 0 ≤ M) :
    ∑ i : Fin q, (ramp H i - H / 2 + 2 * max (M - ramp H i) 0) ≤
      q * (H / q / 2 + M^2 / H) := by
  let u := H / q
  let f (k : ℕ) := quad H M (H - u * k)
  have hu : 0 < u := by unfold u; positivity
  have hends : f q - f 0 ≤ M^2 := by
    have huq : u * q = H := div_mul_cancel₀ _ (by positivity)
    simp only [f, huq, sub_self, Nat.cast_zero, mul_zero, sub_zero, quad, zero_mul,
      zero_div, zero_add, max_eq_left hM]
    exact sub_le_self _ (sq_nonneg _)
  calc
    _ ≤ ∑ i : Fin q, (u/2 + (f (i.val + 1) - f i.val) / u) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hstep : f (i.val + 1) = quad H M (ramp H i - u) := by
        rw [show ramp H i = H - u * i.val from rfl, sub_sub]
        simp only [f, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      rw [hstep]
      exact quad_step M (ramp H i) hu
    _ = q * (u/2) + (f q - f 0) / u := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun k => f (k+1) - f k),
        Finset.sum_range_sub]
    _ ≤ q * (u/2) + M^2 / u := by gcongr
    _ = _ := by unfold u; rw [div_div_eq_mul_div]; ring

theorem ramp_account (a : Angle) (D : Band) (h : 0 < H) (hq : 0 < q) {M e : ℝ}
    (hM : 0 ≤ M) (he : 0 ≤ e) (d : ℝ) :
    ∑ i : Fin q, (charge a D e H M i - rebate a D e H d i) ≤
      q * (waste a D e H M q - 2 * e * D.len * (M - d)) := by
  have hη := a.pos
  have hD := D.len_pos
  let C := e * (D.len * (2 * a.η * H) + 6 * a.η * H) - 2 * e * D.len * (M-d)
  calc
    _ ≤ ∑ i : Fin q, (e * D.len * (ramp H i - H/2 + 2 * max (M-ramp H i) 0) + C) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have ht : max (ramp H i - M) 0 = ramp H i - M + max (M-ramp H i) 0 := by
        rw [add_max, sub_add_sub_cancel, sub_self, add_zero, max_comm]
      have hu : max (ramp H i - M) 0 ≤ H :=
        max_le ((sub_le_self _ hM).trans (ramp_le h i)) h.le
      have hv : 0 ≤ max (ramp H i - M) 0 := le_max_right ..
      have hr : top₁ a H i + top₂ a H i ≥ ramp H i + H/2 - 2 * a.η * H := by
        unfold top₁ top₂
        linear_combination a.η * (ramp_le h i) + a.η * h.le / 2
      unfold charge rebate C
      linear_combination
        (2 * e * max (ramp H i - M) 0) * (a.leaf_len_le D)
        + (2 * e * D.len) * ht + (6 * e * a.η) * hu + (e * D.len) * hr
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      unfold C waste
      linear_combination (e * D.len) * (ramp_sum h hq hM)

end OAI.NumberTheory.Beal.Calibration.Taper

end
end
end

/- OAI/NumberTheory/Beal/Calibration/SweepBookkeeping.lean -/
section
section
noncomputable section

open NumberField Real Module Matrix
open scoped BigOperators

namespace OAI.NumberTheory.Beal.Calibration
open WindowPrice

variable {K : Type} [Field K] [NumberField K] {q : ℕ} {A J : Type}

namespace SweepData
variable [Fintype A] [DecidableEq A] [Fintype J]
variable {s : SweepData K q A J} {g : Rate}

private def leafTerm (s : SweepData K q A J) (a : A) : ℝ :=
  s.base * s.vol a

private def bandTerm (s : SweepData K q A J) (a : A) : ℝ :=
  ∑ j ∈ s.labels a, 2 * (s.band j).len * (s.top - (s.reb j).f a)

private def markerTerm (s : SweepData K q A J) (a : A) : ℝ :=
  2 * ∑ j ∈ s.labels a, (s.P.angle.leaf (s.band j)).len * (s.top - s.base)

private def padTerm (s : SweepData K q A J) (H : ℝ) (a : A) : ℝ :=
  ∑ j ∈ s.labels a, 2 * (s.band j).len * (H - s.level a j)

private def rewardTerm (s : SweepData K q A J) (H : ℝ) (a : A) : ℝ :=
  ∑ j ∈ s.labels a, 2 * (s.band j).len * (H - s.base)

private theorem pred_split :
    s.pred = (𝔼 a, s.h a * s.vol a) + 𝔼 a, s.bandTerm a := by
  rw [pred, ← Finset.expect_add_distrib]
  simp only [vol, bandTerm, band, labels, Finset.sum_filter]

private theorem leafCost_eq (hs : s.Valid g) :
    s.leafCost = q * s.P.angle.ω * ∑ a, s.leafTerm a := by
  unfold leafCost leafTerm vol
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [hs.total, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Embeddings.card]
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr hs.q_pos
  have he : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  simp only [← Finset.mul_sum, Leaf.width, ← Finset.sum_div]
  field_simp

omit [Fintype A] in
private theorem band_bound
    (ht : s.base ≤ s.top)
    (hL : ∀ D : Band, (s.P.angle.leaf D).len ≤ D.len + 4 * s.P.angle.η)
    (H : ℝ) (a : A) :
    s.markerTerm a + s.padTerm H a - s.rewardTerm H a ≤
      s.bandTerm a + Fintype.card J * (8 * s.P.angle.η * (s.top - s.base)) := by
  unfold markerTerm padTerm rewardTerm bandTerm
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (s.labels a).card_le_univ)
    (mul_nonneg (mul_nonneg (by norm_num) s.P.angle.pos.le) (sub_nonneg.mpr ht))))
  rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hw := mul_le_mul_of_nonneg_right (hL (s.band j)) (sub_nonneg.mpr ht)
  have hf := mul_le_mul_of_nonneg_left
    (show (s.reb j).f a ≤ s.level a j from le_max_right ..) (s.band j).len_pos.le
  linear_combination 2 * hw + 2 * hf

private theorem vol_bound (hs : s.Valid g) (a : A) :
    s.vol a ≤ finrank ℚ K * g.r 600000 := by
  unfold vol
  refine (Finset.sum_le_sum fun σ _ => (hs.len σ a).2).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul, le_refl]

omit [Fintype A] [DecidableEq A] [Fintype J] in
private theorem depth_id (s : SweepData K q A J) (a : A) :
    s.depth a = s.h a + max (s.base - s.h a) 0 := by
  unfold depth
  rw [add_max, add_sub_cancel, add_zero]

private theorem leaf_bound (hs : s.Valid g) (a : A) (c : ℝ) :
    s.leafTerm a + (s.depth a - s.base) * (s.vol a + c) ≤
      (s.h a * s.vol a + max (s.base - s.h a) 0 * (finrank ℚ K * g.r 600000)) +
        (s.depth a - s.base) * c := by
  have h := mul_le_mul_of_nonneg_left (vol_bound hs a) (le_max_right (s.base - s.h a) 0)
  rw [leafTerm, depth_id]
  linear_combination h

variable [Nonempty A]

private theorem depth_mean (hs : s.Valid g) :
    (𝔼 a, (s.depth a - s.base)) ≤ g.r 6000 + g.r (-9_000_000) := by
  simp only [depth_id, Finset.expect_sub_distrib, Finset.expect_add_distrib,
    Finset.expect_const Finset.univ_nonempty]
  linear_combination hs.mean + hs.tail

private theorem cost_norm (hs : s.Valid g) (H c e : ℝ) :
    (s.leafCost + s.markerCost + s.entropy c e + s.padding H - s.reward H) /
        (q * s.P.angle.ω * Fintype.card A) =
      ((𝔼 a, (s.leafTerm a + (s.depth a - s.base) * (s.vol a + c))) +
        (𝔼 a, (s.markerTerm a + s.padTerm H a - s.rewardTerm H a))) +
      e / s.P.angle.ω := by
  rw [leafCost_eq hs]
  unfold markerCost markerTerm entropy padding padTerm reward rewardTerm
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr hs.q_pos
  have hω := s.P.angle.omega_pos
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  suffices ∀ q w n l m c p r : ℝ, 0 < q → 0 < w → 0 < n →
      (q*w*l + 2*q*w*m + (q*(w*c) + q*n*e) + q*w*p - q*w*r)/(q*w*n) =
        (l+c)/n + (2*m+p-r)/n + e/w from
    this _ _ _ _ _ _ _ _ hq hω (by positivity)
  intros
  field_simp
  ring

theorem dither_testPrice (hs : s.Valid g)
    (ht : s.base ≤ s.top)
    (hL : ∀ D : Band, (s.P.angle.leaf D).len ≤ D.len + 4 * s.P.angle.η)
    {c e H cost : ℝ} (hc : 0 ≤ c)
    (hd : cost + s.reward H ≤ s.leafCost + s.markerCost + s.entropy c e + s.padding H) :
    cost / (q * s.P.angle.ω * Fintype.card A) ≤
      s.pred +
      (g.r (-9_000_000) * (finrank ℚ K * g.r 600000) +
        (g.r 6000 + g.r (-9_000_000)) * c +
        Fintype.card J * (8 * s.P.angle.η * (s.top - s.base)) +
        e / s.P.angle.ω) := by
  have hω := s.P.angle.omega_pos
  refine (div_le_div_of_nonneg_right (le_sub_iff_add_le.mpr hd) (by positivity)).trans ?_
  rw [cost_norm hs, pred_split]
  refine le_trans (add_le_add (add_le_add
    (Finset.expect_le_expect (fun a _ => leaf_bound hs a c))
    (Finset.expect_le_expect (fun a _ => band_bound ht hL H a))) le_rfl) ?_
  rw [Finset.expect_add_distrib, Finset.expect_add_distrib,
    ← Finset.expect_mul, ← Finset.expect_mul]
  rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
  have hr600 := g.r_pos 600000
  grw [hs.tail, depth_mean hs]
  exact le_of_eq (by abel)

end SweepData
end OAI.NumberTheory.Beal.Calibration

end
end
end
