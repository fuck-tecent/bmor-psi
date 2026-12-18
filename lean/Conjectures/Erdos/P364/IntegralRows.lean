import Conjectures.Erdos.P364.Fields
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.NumberField.Units.Basic

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, specialize the EMW inequality and prove step-one bounds.
-/

/- Balance.lean -/
section
namespace BealWork.Cover
open NumberField
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
variable {s i z : K} {n : ℕ}

def traceArg (r : K) := 2*(1-r^2)/(1+r^2)

lemma Point.trace_eq (h : Point i n z) : traceArg (cayley i z) = z+z⁻¹ := by
  have hp := h.add_one_ne
  have hz := h.ne
  have he : 1+cayley i z ^ 2 = 4*z/(z+1)^2 := by
    unfold cayley
    rw [div_pow,mul_pow,h.imag_sq]
    field_simp
    ring
  rw [traceArg,he]
  unfold cayley
  rw [div_pow,mul_pow,h.imag_sq]
  field_simp
  ring

def tracePoly {A : Type*} [CommRing A] (u : A) : ℕ → A
  | 0 => 2
  | 1 => u
  | j+2 => u*tracePoly u (j+1)-tracePoly u j

omit [CharZero K] [CharZero L] in
lemma tracePoly_map (f : K →+* L) (u : K) :
    ∀ j, f (tracePoly u j) = tracePoly (f u) j
  | 0 => by simp [tracePoly,map_ofNat]
  | 1 => by simp [tracePoly]
  | j+2 => by rw [tracePoly,tracePoly,map_sub,map_mul,tracePoly_map f u (j+1),tracePoly_map f u j]

omit [CharZero K] in
lemma tracePoly_value (hz : z ≠ 0) : ∀ j, tracePoly (z+z⁻¹) j = z^j+(z⁻¹)^j
  | 0 => by simp [tracePoly]; ring
  | 1 => by simp [tracePoly]
  | j+2 => by
    rw [tracePoly,tracePoly_value hz (j+1),tracePoly_value hz j,
      pow_succ _ (j+1),pow_succ _ (j+1),pow_succ _ j,pow_succ _ j]
    generalize z^j = x
    generalize z⁻¹^j = y
    field_simp
    ring

def scalar (z : K) (m : ℕ) := z^m+(z⁻¹)^(m+1)
def rowX (r : K) (m : ℕ) := tracePoly (traceArg r) m + tracePoly (traceArg r) (m+1)
def rowY (s r : K) (m : ℕ) := rowX r m*((s+r)/2)

omit [CharZero K] [CharZero L] in
lemma rowX_map (f : K →+* L) (r : K) (m : ℕ) :
    f (rowX r m) = rowX (f r) m := by
  simp only [rowX,traceArg,tracePoly_map,map_ofNat,map_add,map_sub,map_div₀,map_one,map_mul,map_pow]

omit [CharZero K] [CharZero L] in
lemma rowY_map (f : K →+* L) (s r : K) (m : ℕ) :
    f (rowY s r m) = rowY (f s) (f r) m := by
  rw [rowY,rowY,map_mul,rowX_map,map_div₀,map_add,map_ofNat]

lemma Point.rowX_eq (h : Point i n z) (m : ℕ) :
    rowX (cayley i z) m = scalar z m*(z+1) := by
  rw [rowX,h.trace_eq,tracePoly_value h.ne,tracePoly_value h.ne,scalar,
    pow_succ z,pow_succ z⁻¹]
  generalize z^m = x
  generalize z⁻¹^m = y
  field_simp [h.ne]
  ring

lemma Point.rowY_eq (h : Point i n z) (s : K) (m : ℕ) :
    rowY s (cayley i z) m = scalar z m*(phase s i*z+phase s (-i)) := by
  rw [rowY,h.rowX_eq,← h.chart_eq,chart]
  field_simp [h.add_one_ne]

lemma Point.scalar_int (h : Point i n z) (m : ℕ) : IsIntegral ℤ (scalar z m) :=
  (h.int.pow _).add (h.inv_int.pow _)

lemma Point.rowX_int (h : Point i n z) (m : ℕ) : IsIntegral ℤ (rowX (cayley i z) m) := by
  rw [h.rowX_eq]
  exact (h.scalar_int m).mul (h.int.add isIntegral_one)

lemma Point.rowY_int (h : Point i n z) (a : Axis s i) (m : ℕ) :
    IsIntegral ℤ (rowY s (cayley i z) m) := by
  rw [h.rowY_eq]
  exact (h.scalar_int m).mul ((a.phase_int.mul h.int).add a.phase_bar_int)

variable {u v w : Ω}

theorem integral_descent (a : Axis u v) (h : Point v n w) (m : ℕ) :
    IsIntegral ℤ (rowX (coordEntry u v w) m) ∧
    IsIntegral ℤ (rowY (realEntry u v w) (coordEntry u v w) m) := by
  let f := algebraMap (pointField u v w) Ω
  constructor
  · apply (isIntegral_algebraMap_iff (B := Ω)).mp
    rw [rowX_map]
    exact h.rowX_int m
  · apply (isIntegral_algebraMap_iff (B := Ω)).mp
    rw [rowY_map]
    exact h.rowY_int a m

end
end BealWork.Cover
end

/- BalanceLimit.lean -/
section
namespace BealWork.Cover
open Filter Topology BealWork.Triples Real
noncomputable section

variable {i t : ℂ} {n : ℕ}

def scaleSq (n m : ℕ) := (modulus n ^ m)^2 * (modulus n ^ 2 + 1)
def rowEnergy (t : ℂ) (m : ℕ) := ‖scalar t m‖^2 * (‖t‖^2 + 1)
def ratioSq (n : ℕ) (t : ℂ) (m : ℕ) := rowEnergy t m / scaleSq n m

lemma scaleSq_pos (n m : ℕ) : 0 < scaleSq n m := by
  have := modulus_pos (n:ℝ)
  unfold scaleSq
  positivity

lemma scalar_inv (ht : t ≠ 0) (m : ℕ) : scalar t⁻¹ m = t * scalar t m := by
  rw [scalar,scalar,inv_inv,pow_succ,pow_succ]
  generalize t^m = x
  generalize t⁻¹^m = y
  field_simp
  ring

lemma energy_inv (ht : t ≠ 0) (m : ℕ) : rowEnergy t⁻¹ m = rowEnergy t m := by
  have hp := norm_pos_iff.mpr ht
  rw [rowEnergy,rowEnergy,scalar_inv ht,norm_mul,norm_inv]
  field_simp
  ring

lemma Point.scalar_ne (h : Point i n t) (m : ℕ) : scalar t m ≠ 0 := by
  intro e
  have he := eq_neg_of_add_eq_zero_left e
  have hv : ‖t‖^m = (‖t‖⁻¹)^(m+1) := by
    rw [← norm_pow,he,norm_neg,norm_pow,norm_inv]
  have hp := norm_pos_iff.mpr h.ne
  have hx : ‖t‖^(m+(m+1)) = 1 := by
    rw [pow_add,hv,inv_pow,inv_mul_cancel₀ (by positivity)]
  exact h.norm_ne ((pow_left_inj₀ hp.le zero_le_one (by omega : m+(m+1) ≠ 0)).mp
    (hx.trans (one_pow _).symm))

lemma Point.rowX_ne (h : Point i n t) (m : ℕ) : rowX (cayley i t) m ≠ 0 := by
  rw [h.rowX_eq]
  exact mul_ne_zero (h.scalar_ne m) h.add_one_ne

lemma Point.rowEnergy_pos (h : Point i n t) (m : ℕ) : 0 < rowEnergy t m := by
  have := norm_pos_iff.mpr (h.scalar_ne m)
  unfold rowEnergy
  positivity

lemma scalar_factor (ht : t ≠ 0) (m : ℕ) :
    scalar t m = t^m * (1 + t⁻¹ * (t⁻¹ ^ 2)^m) := by
  rw [scalar,pow_succ,← pow_mul,mul_comm 2 m,pow_mul]
  generalize he : t⁻¹^m = y
  have hc : t^m*y = 1 := by
    subst y
    rw [inv_pow,mul_inv_cancel₀ (pow_ne_zero _ ht)]
  linear_combination -(t⁻¹*y)*hc

lemma ratioSq_major (ht : ‖t‖ = modulus n) (m : ℕ) :
    ratioSq n t m = ‖1 + t⁻¹ * (t⁻¹ ^ 2)^m‖ ^ 2 := by
  have hp := modulus_pos (n:ℝ)
  have hn : t ≠ 0 := norm_pos_iff.mp (ht.symm ▸ hp)
  rw [ratioSq,rowEnergy,scalar_factor hn,norm_mul,norm_pow,ht,scaleSq]
  field_simp

lemma ratioSq_tendsto_major (ht : ‖t‖ = modulus n) (hn : 1 < n) :
    Tendsto (ratioSq n t) atTop (𝓝 1) := by
  have hp : 1 < modulus n := modulus_gt (by exact_mod_cast hn)
  have hm : ‖t⁻¹ ^ 2‖ < 1 := by
    rw [norm_pow,norm_inv,ht]
    exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp) (by decide)
  have hc := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hm
  have hl := ((tendsto_const_nhds (x := (1:ℂ))).add (hc.const_mul t⁻¹)).norm.pow 2
  simp only [mul_zero,add_zero,norm_one,one_pow] at hl
  simpa only [funext (ratioSq_major ht)] using hl

theorem Point.ratioSq_tendsto (h : Point i n t) :
    Tendsto (ratioSq n t) atTop (𝓝 1) := by
  rcases h.norm_or_inv with he|he
  · exact ratioSq_tendsto_major he h.large
  have he' : ‖t⁻¹‖ = modulus n := by rw [norm_inv,he,inv_inv]
  have hi := ratioSq_tendsto_major he' h.large
  exact hi.congr fun m => by rw [ratioSq,ratioSq,energy_inv h.ne]

theorem Point.log_balanced (h : Point i n t) :
    Tendsto (fun m => log (rowEnergy t m)/2 - log (scaleSq n m)/2) atTop (𝓝 0) := by
  have hl := (h.ratioSq_tendsto.log (by norm_num)).div_const 2
  simp only [log_one,zero_div] at hl
  refine hl.congr fun m => ?_
  rw [ratioSq,log_div (h.rowEnergy_pos m).ne' (scaleSq_pos _ _).ne',sub_div]

lemma scale_inv_zero (hn : 1 < n) :
    Tendsto (fun m => (scaleSq n m)⁻¹) atTop (𝓝 0) := by
  have hp : 1 < modulus n := modulus_gt (by exact_mod_cast hn)
  have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ (modulus n)⁻¹)
    (inv_lt_one_of_one_lt₀ hp)
  simpa only [scaleSq,mul_inv,← inv_pow,zero_pow (by decide : 2 ≠ 0),zero_mul] using
    (h0.pow 2).mul_const ((modulus n ^ 2 + 1)⁻¹)

end
end BealWork.Cover
end

/- Rank.lean -/
section
namespace BealWork.Cover
open NumberField
noncomputable section

variable {s i z : Ω} {n : ℕ}
variable (a : Axis s i) (h : Point i n z) (m : ℕ)

def reprX (s i z : Ω) (m : ℕ) := rowX (coordEntry s i z) m
def reprY (s i z : Ω) (m : ℕ) := rowY (realEntry s i z) (coordEntry s i z) m

def integralPair (a : Axis s i) (h : Point i n z) (m : ℕ) :
    𝓞 (pointField s i z) × 𝓞 (pointField s i z) :=
  (⟨reprX s i z m,(integral_descent a h m).1⟩,⟨reprY s i z m,(integral_descent a h m).2⟩)

variable (σ : pointField s i z →+* ℂ) (τ : GroupE s i z)
include h in
lemma embeddedX :
    σ (τ (reprX s i z m)) = scalar (ratio h σ τ) m * (ratio h σ τ + 1) := by
  change through σ τ (rowX (coordEntry s i z) m) = _
  rw [rowX_map,show through σ τ (coordEntry s i z) = _ from ratio_eq h σ τ]
  exact (ratio_point h σ τ).rowX_eq m

include h in
lemma embeddedY :
    σ (τ (reprY s i z m)) = scalar (ratio h σ τ) m *
      (phase (σ (realEntry s i z)) Complex.I * ratio h σ τ +
        phase (σ (realEntry s i z)) (-Complex.I)) := by
  change through σ τ (rowY (realEntry s i z) (coordEntry s i z) m) = _
  have hs : through σ τ (realEntry s i z) = σ (realEntry s i z) := congrArg σ (real_fixed τ)
  rw [rowY_map,hs,show through σ τ (coordEntry s i z) = _ from ratio_eq h σ τ]
  exact (ratio_point h σ τ).rowY_eq _ m

include h in
lemma reprX_ne (s : Ω) : reprX s i z m ≠ 0 := by
  let φ : pointField s i z →+* ℂ := Classical.arbitrary _
  have hv := embeddedX h m φ 1
  intro e
  have hp := ratio_point h φ 1
  exact mul_ne_zero (hp.scalar_ne m) hp.add_one_ne (hv.symm.trans (by rw [e,map_zero,map_zero]))

lemma reprY_eq (s i z : Ω) (m : ℕ) :
    reprY s i z m = reprX s i z m * ((realEntry s i z + coordEntry s i z)/2) := rfl

include a h in
lemma conjugate_det_ne {τ υ : GroupE s i z} (hne : τ ≠ υ) :
    τ (reprX s i z m) * υ (reprY s i z m) - τ (reprY s i z m) * υ (reprX s i z m) ≠ 0 := by
  have ht := (map_ne_zero_iff τ τ.injective).mpr (reprX_ne h m s)
  have hu := (map_ne_zero_iff υ υ.injective).mpr (reprX_ne h m s)
  have hr : υ (coordEntry s i z) ≠ τ (coordEntry s i z) := (relative_inj a h).ne hne.symm
  rw [reprY_eq,map_mul,map_mul,map_div₀,map_div₀,map_add,map_add,real_fixed,real_fixed,
    map_ofNat,map_ofNat]
  convert div_ne_zero (mul_ne_zero (mul_ne_zero ht hu) (sub_ne_zero.mpr hr))
    (by norm_num : (2:pointField s i z) ≠ 0) using 1
  ring

include a h in
theorem conjugate_rank : ∃ τ υ : GroupE s i z,
    τ (reprX s i z m) * υ (reprY s i z m) - τ (reprY s i z m) * υ (reprX s i z m) ≠ 0 := by
  let _ := Fintype.ofFinite (GroupE s i z)
  have : Nontrivial (GroupE s i z) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [← Nat.card_eq_fintype_card,degree_card a h]; exact degree_ge_two a h)
  obtain ⟨τ,υ,hne⟩ := exists_pair_ne (GroupE s i z)
  exact ⟨τ,υ,conjugate_det_ne a h m hne⟩

include a in
theorem embedded_energy :
    energy (σ (realEntry s i z)) (σ (τ (reprX s i z m))) (σ (τ (reprY s i z m))) =
      rowEnergy (ratio h σ τ) m := by
  rw [embeddedX h,embeddedY h,energy_scaled (complex_axis a σ)]
  rfl

end
end BealWork.Cover
end

/- TargetHeight.lean -/
section
namespace BealWork.Cover
open NumberField Real
open scoped ComplexConjugate
noncomputable section

variable {K : Type*} [Field K] [NumberField K]

lemma unit_emb_sum {x : 𝓞 K} (hx : IsUnit x) :
    ∑ σ : K →+* ℂ, log ‖σ (x:K)‖ = 0 := by
  have hn : (x:K) ≠ 0 := Units.coe_ne_zero hx.unit
  have hp : ∏ σ : K →+* ℂ, ‖σ (x:K)‖ = 1 := by
    rw [Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun σ => ‖σ (x:K)‖)
      (fun σ => ‖σ (x:K)‖) (by intro σ; rfl),← norm_prod,← Algebra.norm_eq_prod_embeddings]
    have hnorm : |Algebra.norm ℚ (x:K)| = 1 := NumberField.Units.norm K hx.unit
    rw [eq_ratCast,← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs,← Rat.cast_abs,hnorm,Rat.cast_one]
  rw [← Real.log_prod (fun σ _ => norm_ne_zero_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr hn)),hp,Real.log_one]

lemma map_form {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (s : A) (b : BasisRow A) :
    f (b.form s) = (b.map f).form (f s) := by simp [BasisRow.map,BasisRow.form]

lemma flag_emb_sum {s : K} (hs : s^2 = 3) (j : ℕ) :
    ∑ σ : K →+* ℂ, log ‖(flag (σ s) j).form (σ s)‖ = 0 := by
  let r : 𝓞 K := ⟨s,int_sqrt hs⟩
  have hr : r ^ 2 = 3 := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap,RingOfIntegers.coe_eq_algebraMap,map_pow,map_ofNat]
    exact hs
  rw [← unit_emb_sum (flag_form_unit hr j)]
  apply Finset.sum_congr rfl
  intro σ _
  let f := σ.comp (algebraMap (𝓞 K) K)
  change _ = log ‖f ((flag r j).form r)‖
  rw [map_form,map_flag]
  rfl

lemma real_flag {s : ℂ} (hs : s^2 = 3) (j : ℕ) :
    conj (flag s j).x = (flag s j).x ∧ conj (flag s j).y = (flag s j).y := by
  have he := map_flag s (starRingEnd ℂ) j
  rw [real_square hs] at he
  exact ⟨congrArg BasisRow.x he,congrArg BasisRow.y he⟩

def flagEnergy (s : ℂ) (j : ℕ) := energy s (flag s j).x (flag s j).y

lemma flag_energy {s : ℂ} (hs : s^2 = 3) (j : ℕ) :
    flagEnergy s j = 2 * ‖(flag s j).form s‖ := by
  exact energy_reals hs (real_flag hs j).1 (real_flag hs j).2

lemma flag_energy_pos {s : ℂ} (hs : s^2 = 3) (j : ℕ) :
    0 < flagEnergy s j := by
  rw [flag_energy hs]
  exact mul_pos (by norm_num) (norm_pos_iff.mpr (flag_form_unit hs j).ne_zero)

theorem flag_height_sum {s : K} (hs : s^2 = 3) (j : ℕ) :
    ∑ σ : K →+* ℂ, log (flagEnergy (σ s) j) / 2 =
      (Fintype.card (K →+* ℂ):ℝ) * (log 2 / 2) := by
  have he (σ : K →+* ℂ) : (σ s)^2 = 3 := by rw [← map_pow,hs,map_ofNat]
  have hv (σ : K →+* ℂ) : log (flagEnergy (σ s) j) =
      log 2 + log ‖(flag (σ s) j).form (σ s)‖ := by
    rw [flag_energy (he σ),Real.log_mul (by norm_num)
      (norm_ne_zero_iff.mpr (flag_form_unit (he σ) j).ne_zero)]
  simp_rw [hv]
  rw [← Finset.sum_div,Finset.sum_add_distrib,flag_emb_sum hs,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,add_zero,mul_div_assoc]

end
end BealWork.Cover
end
