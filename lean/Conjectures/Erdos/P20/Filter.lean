import Conjectures.Erdos.P20.Compare
import Conjectures.Erdos.P20.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-
SPDX-License-Identifier: Apache-2.0
See https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: selected the indicated source lemmas and grouped them, narrowed
dependencies, and ported to 4.36. The planar spectrum is constructed here
from the arithmetic tensor geometry theorem, not from the circuit route.
-/

-- OAI.Combinatorics.Sunflower.Binary
section
namespace OAI
namespace Combinatorics
namespace Sunflower
namespace Binary

abbrev Word (b : ℕ) := Fin b → ZMod 2
abbrev Direction (b : ℕ) := {p : Word b // p ≠ 0}

@[simp] theorem card_word (b : ℕ) : Fintype.card (Word b) = 2 ^ b := by
  simp [Word, ZMod.card]

@[simp] theorem card_direction (b : ℕ) : Fintype.card (Direction b) = 2 ^ b - 1 := by
  classical
  rw [show Fintype.card (Direction b) = _ from Fintype.card_subtype_compl (· = (0 : Word b))]
  simp

instance {b : ℕ} : Nonempty (Direction (b + 1)) :=
  ⟨⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0)⟩⟩

private theorem has_pivot {b : ℕ} (p : Direction b) : ∃ i, p.val i = 1 := by
  by_contra! h
  exact p.property (funext fun i =>
    (show ∀ a : ZMod 2, a ≠ 1 → a = 0 by decide) _ (h i))

noncomputable def pivot {b : ℕ} (p : Direction b) : Fin b :=
  Classical.choose (has_pivot p)

@[simp] theorem pivot_bit {b : ℕ} (p : Direction b) : p.val (pivot p) = 1 :=
  Classical.choose_spec (has_pivot p)

noncomputable def pairName {b : ℕ} (p : Direction (b + 1)) (x : Word (b + 1)) : Word b :=
  fun i => x ((pivot p).succAbove i) + x (pivot p) * p.val ((pivot p).succAbove i)

theorem pairName_eq_iff {b : ℕ} (p : Direction (b + 1)) (x y : Word (b + 1)) :
    pairName p x = pairName p y ↔ x = y ∨ p.val = x + y := by
  constructor
  · intro he
    have hn (i) : x i + x (pivot p) * p.val i = y i + y (pivot p) * p.val i := by
      rcases (pivot p).eq_self_or_eq_succAbove i with rfl | ⟨j, rfl⟩
      · rw [pivot_bit]
        exact (show ∀ a b : ZMod 2, a + a * 1 = b + b * 1 by decide) _ _
      · exact congrFun he j
    by_cases hs : x (pivot p) = y (pivot p)
    · exact Or.inl (funext fun i => add_right_cancel ((hs ▸ hn i) : _))
    · exact Or.inr (funext fun i =>
        (show ∀ a b c d e : ZMod 2, a ≠ b → c + a * e = d + b * e → e = c + d by decide)
          _ _ _ _ _ hs (hn i))
  · rintro (rfl | he)
    · rfl
    · have hp : 1 = x (pivot p) + y (pivot p) := (pivot_bit p).symm.trans (congrFun he _)
      funext i
      simp only [pairName, he, Pi.add_apply]
      exact (show ∀ a b c d : ZMod 2, 1 = a + b →
        c + a * (c + d) = d + b * (c + d) by decide) _ _ _ _ hp

@[simp] theorem word_add_self {b : ℕ} (x : Word b) : x + x = 0 :=
  funext fun i => (show ∀ a : ZMod 2, a + a = 0 by decide) (x i)

@[simp] theorem word_add_cancel_right {b : ℕ} (x y : Word b) : x + y + y = x := by
  rw [add_assoc, word_add_self, add_zero]

def difference {b : ℕ} (x y : Word b) (h : x ≠ y) : Direction b :=
  ⟨x + y, fun hz => h (funext fun i =>
    (show ∀ a b : ZMod 2, a + b = 0 → a = b by decide) _ _ (congrFun hz i))⟩

@[simp] theorem difference_val {b : ℕ} (x y : Word b) (h : x ≠ y) :
    (difference x y h).val = x + y := rfl

theorem pairName_eq_iff_direction {b : ℕ} (p : Direction (b + 1)) (x y : Word (b + 1))
    (h : x ≠ y) : pairName p x = pairName p y ↔ p = difference x y h := by
  rw [pairName_eq_iff, or_iff_right h, Subtype.ext_iff]
  rfl

theorem matchingSum {b : ℕ} {M : Type*} [AddCommMonoid M] (x y : Word (b + 1))
    (f : Direction (b + 1) → M) :
    (∑ p, if pairName p x = pairName p y then f p else 0) =
      if h : x = y then ∑ p, f p else f (difference x y h) := by
  classical
  by_cases h : x = y
  · simp [h]
  · simp [h, pairName_eq_iff_direction _ _ _ h]

end Binary
end Sunflower
end Combinatorics
end OAI
end

-- OAI.Combinatorics.Sunflower.CorrectionSpec
section
open scoped Classical BigOperators
open OAI.LinearAlgebra.SpectralBooks.SiteTensor

namespace OAI
namespace Combinatorics
namespace Sunflower

noncomputable section

open Binary Control

variable {I : Type*} [Fintype I]

def CorrectionMaps (P T : Finset I) (b : ℕ) (U V : Raw.{0} I ℂ) : Prop :=
  ∃ M : Map (fun _ : I => Word (b+1)) U.Leg
      (V.mul (Raw.maskDiagonal ℂ (P ∪ T) (Direction (b+1)))).Leg,
    ∀ x y (c : I → Word (b+1)), (∀ i ∈ P, c i = x) → (∀ i ∈ T, c i = y) →
      ∀ o, eval M c U.coeff o = V.coeff (fun i => (o i).1) *
        ∑ p : Direction (b+1), if p.val = x + y then
          (if (fun i => (o i).2) = (fun _ _ => p) then 1 else 0) else 0

end

end Sunflower
end Combinatorics
end OAI
end

-- OAI.Combinatorics.Sunflower.Filter
section
open scoped Classical BigOperators
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

namespace OAI
namespace Combinatorics
namespace Sunflower

noncomputable section

open Binary Control

variable {I : Type*} [Fintype I]

def EqualityMaps (P T : Finset I) (A : Type) (R Q : Raw.{0} I ℂ) : Prop :=
  ∃ M : Map (fun _ : I => A) R.Leg Q.Leg, ∀ x y (c : I → A),
    (∀ i ∈ P, c i = x) → (∀ i ∈ T, c i = y) → ∀ o,
      eval M c R.coeff o = if x = y then Q.coeff o else 0

private def readDir {K : Finset I} {b : ℕ} (i : I)
    (a : MaskLeg K (Direction (b+1)) i) : Direction (b+1) :=
  if h : i ∈ K then a h else Classical.choice inferInstance

private def matchMap (K : Finset I) {b : ℕ} {R Q : Raw.{0} I ℂ}
    (V : Raw.{0} I ℂ) (M : Map (fun _ : I => Word b) R.Leg Q.Leg) :
    let D := Raw.maskDiagonal ℂ K (Direction (b+1))
    Map (fun _ : I => Word (b+1)) (R.mul (V.mul D)).Leg (Q.mul (V.mul D)).Leg :=
  fun i c o a => M i (pairName (readDir i o.2.2) c) o.1 a.1 *
    (if a.2 = o.2 then 1 else 0)

set_option maxHeartbeats 1600000 in
private theorem matchMap_eval {P T : Finset I} {b : ℕ} {R Q : Raw.{0} I ℂ}
    (V : Raw.{0} I ℂ) (M : Map (fun _ : I => Word b) R.Leg Q.Leg)
    (hM : ∀ x y (c : I → Word b), (∀ i ∈ P, c i = x) → (∀ i ∈ T, c i = y) → ∀ o,
      eval M c R.coeff o = if x = y then Q.coeff o else 0)
    (x y : Word (b+1)) (c : I → Word (b+1))
    (hcP : ∀ i ∈ P, c i = x) (hcT : ∀ i ∈ T, c i = y) :
    let K := P ∪ T
    let D := Raw.maskDiagonal ℂ K (Direction (b+1))
    ∀ o : ∀ i, (Q.mul (V.mul D)).Leg i,
      eval (matchMap K V M) c (R.mul (V.mul D)).coeff o =
        Q.coeff (fun i => (o i).1) * V.coeff (fun i => (o i).2.1) *
        ∑ p : Direction (b+1), if pairName p x = pairName p y then
          (if (fun i => (o i).2.2) = (fun _ _ => p) then 1 else 0) else 0 := by
  classical
  intro K D o
  let dir (i : I) := readDir (K := K) i (o i).2.2
  let names (i : I) := pairName (dir i) (c i)
  let N := pre (fun i w => pairName (dir i) w) M
  have h :
      eval (matchMap K V M) c (R.mul (V.mul D)).coeff o =
        eval M names R.coeff (fun i => (o i).1) *
          (V.coeff (fun i => (o i).2.1) * D.coeff (fun i => (o i).2.2)) := by
    calc
      _ = eval (prodMap N idMap) c (R.mul (V.mul D)).coeff o := by
        apply eval_congr_at
        intros
        rfl
      _ = _ := by
        change eval (prodMap N idMap) c
          (fun a => R.coeff (fun i => (a i).1) * (V.mul D).coeff (fun i => (a i).2)) o = _
        erw [eval_prodMap N idMap c R.coeff (V.mul D).coeff o, eval_idMap]
        rfl
  rw [h]
  dsimp only [D, Raw.maskDiagonal, Crossing.basisTensor]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : (fun i => (o i).2.2) = (fun _ _ => p)
  · have hd (i) (hi : i ∈ K) : dir i = p := by
      simp [dir, readDir, hi, congrFun hp i]
    have hP (i) (hi : i ∈ P) : names i = pairName p x := by
      simp [names, hd i (Finset.mem_union_left T hi), hcP i hi]
    have hT (i) (hi : i ∈ T) : names i = pairName p y := by
      simp [names, hd i (Finset.mem_union_right P hi), hcT i hi]
    rw [hM _ _ names hP hT]
    by_cases hxy : pairName p x = pairName p y <;> simp [hp, hxy]
  · by_cases hn : pairName p x = pairName p y
    all_goals simp only [hn, ↓reduceIte]
    all_goals repeat' split
    all_goals first | contradiction | simp
    exact Or.inr (ite_eq_right hp)

theorem equalityMaps_one (P T : Finset I) :
    EqualityMaps P T (Word 0) (Raw.one I ℂ) (Raw.one I ℂ) := by
  refine ⟨idMap, fun x y c _ _ o => ?_⟩
  simp [Subsingleton.elim x y]

theorem filter_step_maps (j : I) {P T : Finset I} {b : ℕ} {R Q U V : Raw.{0} I ℂ}
    (hM : EqualityMaps P T (Word b) R Q) (hC : CorrectionMaps P T b U V) :
    let D := Raw.maskDiagonal ℂ (P ∪ T) (Direction (b+1))
    EqualityMaps P T (Word (b+1)) ((R.mul (V.mul D)).add (Q.mul U)) (Q.mul (V.mul D)) := by
  classical
  intro D
  obtain ⟨M, hM⟩ := hM
  obtain ⟨C, hC⟩ := hC
  let L := matchMap (P ∪ T) V M
  let N := prodMap (idMap (A := Q.Leg)) C
  refine ⟨diffMap j L N, fun x y c hcP hcT o => ?_⟩
  erw [eval_diffMap j L N c (R.mul (V.mul D)).coeff (Q.mul U).coeff o]
  rw [show eval L c (R.mul (V.mul D)).coeff o = _ from
    matchMap_eval V M (fun a d e h1 h2 z => by
      have h := hM a d e h1 h2 z
      by_cases h' : a = d <;> simpa [h'] using h) x y c hcP hcT o]
  change _ - eval (prodMap (idMap (A := Q.Leg)) C) c
    (fun a => Q.coeff (fun i => (a i).1) * U.coeff (fun i => (a i).2)) o = _
  erw [eval_prodMap (idMap (A := Q.Leg)) C c Q.coeff U.coeff o, eval_idMap, hC x y c hcP hcT]
  by_cases he : x = y
  · subst y
    have hn (p : Direction (b+1)) : p.val ≠ 0 := p.property
    simp only [word_add_self, hn, ↓reduceIte, Finset.sum_const_zero, mul_zero, sub_zero]
    dsimp only [Raw.mul, D, Raw.maskDiagonal, Crossing.basisTensor]
    rw [← mul_assoc]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    split
    · exact ite_eq_left ‹_›
    · exact ite_eq_right ‹_›

  · simp only [pairName_eq_iff, he, false_or, ite_false]
    ring

end
end Sunflower
end Combinatorics
end OAI
end

-- OAI.Combinatorics.Sunflower.Prices
section
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

namespace OAI
namespace Combinatorics
namespace Sunflower

noncomputable section

variable {I F : Type*} [Fintype I] [Nonempty I] [Field F]
variable (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I F → _ → Prop))

theorem rawLogPrice_maskDiagonal_card (c : ℝ) (S : Finset I) (hS : S.Nonempty)
    (α : Type) [Fintype α] [Nonempty α] :
    rawLogPrice φ c (Raw.maskDiagonal F S α) =
      maskDiagonalPrice φ c S * Real.logb 2 (Fintype.card α) := by
  classical
  have he := ofRaw_maskDiagonal_equiv (K := F) S hS (Fintype.equivFin α)
  calc
    _ = rawLogPrice φ c (Raw.maskDiagonal F S (Fin (Fintype.card α))) :=
      congrArg (fun z ↦ c * Real.logb 2 (φ.val z : ℝ)) he
    _ = _ := rawLogPrice_maskDiagonal φ c S hS Fintype.card_pos

theorem spectralValue_maskDiagonal_card (S : Finset I) (hS : S.Nonempty)
    (α : Type) [Fintype α] [Nonempty α] :
    (φ.val (ofRaw (Raw.maskDiagonal F S α)) : ℝ) =
      (Fintype.card α : ℝ) ^ maskDiagonalPrice φ 1 S := by
  classical
  have hp : 0 < (φ.val (ofRaw (Raw.maskDiagonal F S α)) : ℝ) := by
    exact_mod_cast zero_lt_one.trans_le
      (one_le_raw_spectralValue φ _ (Raw.maskDiagonal_ne_zero S hS α))
  have hc : 0 < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2)).injOn hp
    (Real.rpow_pos_of_pos hc _)
  change Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal F S α)) : ℝ) =
    Real.logb 2 ((Fintype.card α : ℝ) ^ maskDiagonalPrice φ 1 S)
  rw [Real.logb_rpow_eq_mul_logb_of_pos hc]
  simpa only [rawLogPrice, one_mul] using rawLogPrice_maskDiagonal_card φ 1 S hS α

@[simp] theorem maskDiagonalPrice_univ (c : ℝ) :
    maskDiagonalPrice φ c (Finset.univ : Finset I) = c := by
  have hv := map_natCast (normalizedSpectrum.toRingHom φ) 2
  change φ.val (2 : TensorClass.{0} I F) = 2 at hv
  simp [maskDiagonalPrice, rawLogPrice, ofRaw_maskDiagonal_univ, hv]

theorem maskDiagonalPrice_le_one (S : Finset I) : maskDiagonalPrice φ 1 S ≤ 1 := by
  classical
  simpa only [maskDiagonalPrice_univ] using
    maskDiagonalPrice_mono φ (zero_le_one : (0 : ℝ) ≤ 1) (Finset.subset_univ S)

abbrev spectralValue (X : Raw.{0} I F) : ℝ := (φ.val (ofRaw X) : ℝ)

theorem spectralValue_pos {X : Raw.{0} I F} (h : X.coeff ≠ 0) : 0 < spectralValue φ X := by
  exact_mod_cast zero_lt_one.trans_le (one_le_raw_spectralValue φ X h)

@[simp] theorem spectralValue_mul (X Y : Raw.{0} I F) :
    spectralValue φ (X.mul Y) = spectralValue φ X * spectralValue φ Y := by
  simp only [spectralValue, ofRaw_mul, φ.property.2.2.2.1, NNReal.coe_mul]

@[simp] theorem spectralValue_add (X Y : Raw.{0} I F) :
    spectralValue φ (X.add Y) = spectralValue φ X + spectralValue φ Y := by
  simp only [spectralValue, ofRaw_add, φ.property.2.2.1, NNReal.coe_add]

theorem logb_spectralValue_div {U V : Raw.{0} I F} (hU : U.coeff ≠ 0)
    (hV : V.coeff ≠ 0) :
    Real.logb 2 (spectralValue φ U / spectralValue φ V) =
      rawLogPrice φ 1 U - rawLogPrice φ 1 V := by
  rw [Real.logb_div (spectralValue_pos φ hU).ne' (spectralValue_pos φ hV).ne']
  simp only [rawLogPrice, spectralValue, one_mul]

theorem spectralRatio_div_maskDiagonal_le {U V : Raw.{0} I F} (hU : U.coeff ≠ 0)
    (hV : V.coeff ≠ 0) (S : Finset I) (hS : S.Nonempty)
    (α : Type) [Fintype α] [Nonempty α] {c : ℝ}
    (hc : rawLogPrice φ 1 U - rawLogPrice φ 1 V ≤ c) :
    spectralValue φ U / (spectralValue φ V * spectralValue φ (Raw.maskDiagonal F S α)) ≤
      (2 : ℝ) ^ (c - maskDiagonalPrice φ 1 S * Real.logb 2 (Fintype.card α)) := by
  classical
  have hD := spectralValue_pos φ (Raw.maskDiagonal_ne_zero (K := F) S hS α)
  rw [← div_div]
  apply (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
    (div_pos (div_pos (spectralValue_pos φ hU) (spectralValue_pos φ hV)) hD)).mp
  rw [Real.logb_div (div_pos (spectralValue_pos φ hU) (spectralValue_pos φ hV)).ne' hD.ne',
    logb_spectralValue_div φ hU hV]
  have hprice := rawLogPrice_maskDiagonal_card φ 1 S hS α
  simp only [rawLogPrice, one_mul] at hprice
  rw [show Real.logb 2 (spectralValue φ (Raw.maskDiagonal F S α)) = _ from hprice]
  exact sub_le_sub_right hc _

theorem spectralRatio_filter_step (R Q U V D : Raw.{0} I F)
    (hQ : Q.coeff ≠ 0) (hV : V.coeff ≠ 0) (hD : D.coeff ≠ 0) :
    spectralValue φ ((R.mul (V.mul D)).add (Q.mul U)) /
        spectralValue φ (Q.mul (V.mul D)) =
      spectralValue φ R / spectralValue φ Q +
        spectralValue φ U / (spectralValue φ V * spectralValue φ D) := by
  simp only [spectralValue_add, spectralValue_mul]
  field_simp [(spectralValue_pos φ hQ).ne', (spectralValue_pos φ hV).ne',
    (spectralValue_pos φ hD).ne']

end
end Sunflower
end Combinatorics
end OAI
end

-- OAI.Combinatorics.Sunflower.Summability
section
namespace OAI
namespace Combinatorics
namespace Sunflower

theorem filterRatio_bounded_of_affine {f : ℕ → ℝ} {A d : ℝ} (hd : 0 < d)
    (hstep : ∀ b : ℕ, f (b + 1) ≤ f b + (2 : ℝ) ^ (A - d * (b : ℝ))) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ b, f b ≤ M := by
  let q := (2 : ℝ) ^ (-d)
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hd)
  have hq₀ : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  let reserve := (2 : ℝ) ^ A / (1 - q)
  have hr : reserve * (1 - q) = (2 : ℝ) ^ A := by
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hq.ne')
  have hr₀ : 0 ≤ reserve := div_nonneg (Real.rpow_nonneg (by norm_num) _) (sub_nonneg.mpr hq.le)
  have budget (b : ℕ) : f b + reserve * q ^ b ≤ f 0 + reserve := by
    induction b with
    | zero => simp
    | succ b ih =>
      have h := hstep b
      rw [show A - d * (b : ℝ) = A + -d * (b : ℝ) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_mul_natCast (by norm_num)] at h
      change f (b + 1) ≤ f b + (2 : ℝ) ^ A * q ^ b at h
      rw [← hr] at h
      rw [pow_succ]
      linarith only [h, ih]
  refine ⟨max 1 (f 0 + reserve), le_max_left .., fun b => ?_⟩
  exact (le_add_of_nonneg_right (mul_nonneg hr₀ (pow_nonneg hq₀ _))).trans
    ((budget b).trans (le_max_right ..))

theorem matchingIndex_log_lower (b : ℕ) :
    (b : ℝ) ≤ Real.logb 2 ((2 ^ (b + 1) - 1 : ℕ) : ℝ) := by
  have h : 2 ^ b ≤ 2 ^ (b + 1) - 1 := by
    have hp : 0 < 2 ^ b := pow_pos (by decide) _
    rw [pow_succ]
    omega
  have h' : (2 : ℝ) ^ b ≤ ((2 ^ (b + 1) - 1 : ℕ) : ℝ) := by exact_mod_cast h
  have hp : 0 < ((2 ^ (b + 1) - 1 : ℕ) : ℝ) := (pow_pos (by norm_num) _).trans_le h'
  apply (Real.le_logb_iff_rpow_le (by norm_num) hp).2
  simpa using h'

theorem filterIncrement_le_of_cost (b : ℕ) {u v θ d B : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hθ : 0 ≤ θ)
    (hc : Real.logb 2 u - Real.logb 2 v ≤ (θ - d) * ((b : ℝ) + 1) + B) :
    u / (v * ((2 ^ (b + 1) - 1 : ℕ) : ℝ) ^ θ) ≤
      (2 : ℝ) ^ ((B + θ - d) - d * (b : ℝ)) := by
  have hl : 0 < ((2 ^ (b + 1) - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega : b + 1 ≠ 0))
  have hpow := Real.rpow_pos_of_pos hl θ
  apply (Real.logb_le_iff_le_rpow (by norm_num) (div_pos hu (mul_pos hv hpow))).1
  rw [Real.logb_div hu.ne' (mul_pos hv hpow).ne', Real.logb_mul hv.ne' hpow.ne',
    Real.logb_rpow_eq_mul_logb_of_pos hl]
  linarith only [hc, mul_le_mul_of_nonneg_left (matchingIndex_log_lower b) hθ]

theorem exists_broadcastParameter {θ g : ℝ} (hg : 0 < g) :
    ∃ h : ℕ, 1 ≤ h ∧ (12 / (h : ℝ)) * θ < g / 2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (24 * θ / g)
  refine ⟨n + 1, by omega, ?_⟩
  have hn' : 24 * θ < (n : ℝ) * g := (div_lt_iff₀ hg).mp hn
  rw [div_mul_eq_mul_div]
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (↑(n + 1) : ℝ))).mpr
  push_cast
  linarith

end Sunflower
end Combinatorics
end OAI
end

-- OAI.Combinatorics.Sunflower.Alphabet
section
namespace OAI
namespace Combinatorics
namespace Sunflower

variable {I α β : Type*}

def wordEmbedding (e : α ↪ β) : (I → α) ↪ (I → β) where
  toFun w c := e (w c)
  inj' _ _ h := funext fun c => e.injective (congrFun h c)

theorem admissible_relabel_iff {ι : Type*} (e : α ↪ β) {f : ι → α} :
    Admissible (fun i => e (f i)) ↔ Admissible f := by
  constructor
  · rintro (h | h)
    · exact Or.inl fun i j => e.injective (h i j)
    · exact Or.inr fun _ _ he => h (congrArg e he)
  · rintro (h | h)
    · exact Or.inl fun i j => congrArg e (h i j)
    · exact Or.inr (e.injective.comp h)

theorem wordFree_map_iff {r : ℕ} (e : α ↪ β) (W : Finset (I → α)) :
    WordFree r (W.map (wordEmbedding e)) ↔ WordFree r W := by
  constructor
  · intro h w hw hadm i j
    apply (wordEmbedding e).injective
    apply h (fun t => wordEmbedding e (w t))
    · exact fun t => Finset.mem_map.mpr ⟨_, hw t, rfl⟩
    · exact fun c => (admissible_relabel_iff e).mpr (hadm c)
  · intro h w hw hadm i j
    choose v hv heq using fun t => Finset.mem_map.mp (hw t)
    have hword : WordAdmissible v := by
      intro c
      apply (admissible_relabel_iff e).mp
      change Admissible (fun i => wordEmbedding e (v i) c)
      simpa only [heq] using hadm c
    rw [← heq i, ← heq j, h v hv hword i j]

def Binary.alphabetEmbedding (n : ℕ) : Fin n ↪ Binary.Word n where
  toFun x i := if x = i then 1 else 0
  inj' x y h := by
    by_contra hne
    exact hne (show y = x by simpa using congrFun h x).symm

theorem exists_binary_word_family {r n : ℕ} {W : Finset (I → Fin n)} (h : WordFree r W) :
    ∃ B : Finset (I → Binary.Word n), B.card = W.card ∧ WordFree r B :=
  ⟨_, Finset.card_map _, (wordFree_map_iff (Binary.alphabetEmbedding n) W).mpr h⟩

end Sunflower
end Combinatorics
end OAI
end

-- OAI.Combinatorics.Sunflower.FilterBound
section
open scoped Classical BigOperators
open OAI.LinearAlgebra.SpectralBooks OAI.LinearAlgebra.SpectralBooks.SiteTensor

namespace OAI
namespace Combinatorics
namespace Sunflower

noncomputable section

open Binary Control

variable {I : Type*} [Fintype I] [Nonempty I]

private theorem coeff_ne_zero_of_value_pos
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop))
    {X : Raw.{0} I ℂ} (hX : 0 < spectralValue φ X) : X.coeff ≠ 0 := by
  intro h
  simp [spectralValue, (ofRaw_eq_zero_iff X).mpr h, φ.property.1] at hX

omit [Nonempty I] in

theorem EqualityMaps.precompose {P T : Finset I} {R Q : Raw.{0} I ℂ}
    {A B : Type} (e : B ↪ A) (h : EqualityMaps P T A R Q) :
    EqualityMaps P T B R Q := by
  obtain ⟨M, hM⟩ := h
  refine ⟨pre (fun _ => e) M, ?_⟩
  intro x y c hc₁ hc₂ o
  rw [eval_pre, hM (e x) (e y) (fun i => e (c i))
    (fun i hi => congrArg e (hc₁ i hi)) (fun i hi => congrArg e (hc₂ i hi))]
  simp

private theorem bounded_filter_induction
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop))
    (P T : Finset I) (hK : (P ∪ T).Nonempty) {d B : ℝ} (hd : 0 < d)
    (hbase : EqualityMaps P T (Word 0) (Raw.one I ℂ) (Raw.one I ℂ))
    (hstep : ∀ (b : ℕ) (R Q : Raw.{0} I ℂ), EqualityMaps P T (Word b) R Q →
      ∃ U V : Raw.{0} I ℂ, U.coeff ≠ 0 ∧ V.coeff ≠ 0 ∧
        rawLogPrice φ 1 U - rawLogPrice φ 1 V ≤
          (maskDiagonalPrice φ 1 (P ∪ T) - d) * ((b : ℝ) + 1) + B ∧
        let D := Raw.maskDiagonal ℂ (P ∪ T) (Direction (b + 1))
        EqualityMaps P T (Word (b + 1))
          ((R.mul (V.mul D)).add (Q.mul U)) (Q.mul (V.mul D))) :
    ∃ C : ℝ, ∀ n : ℕ, ∃ R Q : Raw.{0} I ℂ, R.coeff ≠ 0 ∧ Q.coeff ≠ 0 ∧
      rawLogPrice φ 1 R - rawLogPrice φ 1 Q ≤ C ∧ EqualityMaps P T (Fin n) R Q := by
  classical
  let θ := maskDiagonalPrice φ 1 (P ∪ T)
  let f : ℕ → ℝ := Nat.rec 1 (fun b f => f + (2 : ℝ) ^ ((B + θ - d) - d * (b : ℝ)))
  have hf (b : ℕ) : f (b + 1) = f b + (2 : ℝ) ^ ((B + θ - d) - d * (b : ℝ)) := rfl
  obtain ⟨M, hM, hbound⟩ := filterRatio_bounded_of_affine hd (fun b => (hf b).le)
  have hlevels (b : ℕ) : ∃ R Q : Raw.{0} I ℂ, R.coeff ≠ 0 ∧ Q.coeff ≠ 0 ∧
      spectralValue φ R / spectralValue φ Q ≤ f b ∧ EqualityMaps P T (Word b) R Q := by
    induction b with
    | zero =>
      have hn : (Raw.one.{0} I ℂ).coeff ≠ 0 := by
        exact fun he => one_ne_zero (congrFun he (fun _ => PUnit.unit))
      refine ⟨_, _, hn, hn, ?_, hbase⟩
      simp [f, (spectralValue_pos φ hn).ne']
    | succ b ih =>
      obtain ⟨R, Q, hR, hQ, hratio, hmaps⟩ := ih
      obtain ⟨U, V, hU, hV, hc, hnext⟩ := hstep b R Q hmaps
      let D := Raw.maskDiagonal ℂ (P ∪ T) (Direction (b+1))
      have hD : D.coeff ≠ 0 := Raw.maskDiagonal_ne_zero _ hK _
      have hvalD : spectralValue φ D = ((2 ^ (b+1) - 1 : ℕ) : ℝ) ^ θ := by
        simpa [D, θ] using spectralValue_maskDiagonal_card φ (P ∪ T) hK (Direction (b+1))
      have hinc := filterIncrement_le_of_cost b (d := d) (B := B) (spectralValue_pos φ hU)
        (spectralValue_pos φ hV) (maskDiagonalPrice_nonneg φ zero_le_one (P ∪ T))
        (by simpa [rawLogPrice, spectralValue] using hc)
      have hR' : 0 < spectralValue φ ((R.mul (V.mul D)).add (Q.mul U)) := by
        simp only [spectralValue_add, spectralValue_mul]
        exact add_pos (mul_pos (spectralValue_pos φ hR)
          (mul_pos (spectralValue_pos φ hV) (spectralValue_pos φ hD)))
          (mul_pos (spectralValue_pos φ hQ) (spectralValue_pos φ hU))
      have hQ' : 0 < spectralValue φ (Q.mul (V.mul D)) := by
        simp only [spectralValue_mul]
        exact mul_pos (spectralValue_pos φ hQ)
          (mul_pos (spectralValue_pos φ hV) (spectralValue_pos φ hD))
      refine ⟨_, _, coeff_ne_zero_of_value_pos φ hR', coeff_ne_zero_of_value_pos φ hQ', ?_, hnext⟩
      rw [spectralRatio_filter_step φ R Q U V D hQ hV hD, hvalD, hf]
      exact add_le_add hratio hinc
  refine ⟨Real.logb 2 M, fun n => ?_⟩
  obtain ⟨R, Q, hR, hQ, hratio, hmaps⟩ := hlevels n
  refine ⟨R, Q, hR, hQ, ?_, hmaps.precompose (alphabetEmbedding n)⟩
  have hposR := spectralValue_pos φ hR
  have hposQ := spectralValue_pos φ hQ
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (div_pos hposR hposQ) (hratio.trans (hbound n))
  simpa [rawLogPrice, spectralValue, Real.logb_div hposR.ne' hposQ.ne'] using hl

theorem exists_equality_filter_of_corrections
    (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop))
    (P T : Finset I) (hK : (P ∪ T).Nonempty) {d B : ℝ} (hd : 0 < d)
    (hcorr : ∀ b : ℕ, ∃ U V : Raw.{0} I ℂ, U.coeff ≠ 0 ∧ V.coeff ≠ 0 ∧
      rawLogPrice φ 1 U - rawLogPrice φ 1 V ≤
        (maskDiagonalPrice φ 1 (P ∪ T) - d) * ((b : ℝ) + 1) + B ∧
      CorrectionMaps P T b U V) :
    ∃ C : ℝ, ∀ n : ℕ, ∃ R Q : Raw.{0} I ℂ, R.coeff ≠ 0 ∧ Q.coeff ≠ 0 ∧
      rawLogPrice φ 1 R - rawLogPrice φ 1 Q ≤ C ∧ EqualityMaps P T (Fin n) R Q := by
  apply bounded_filter_induction φ P T hK hd (B := B)
  · exact equalityMaps_one P T
  · intro b R Q hmaps
    obtain ⟨U, V, hU, hV, hc, hC⟩ := hcorr b
    exact ⟨U, V, hU, hV, hc, filter_step_maps (Classical.choice inferInstance) hmaps hC⟩

end
end Sunflower
end Combinatorics
end OAI
end
