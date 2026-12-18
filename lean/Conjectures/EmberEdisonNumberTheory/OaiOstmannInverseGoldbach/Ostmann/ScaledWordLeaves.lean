import Mathlib.Analysis.Complex.ExponentialBounds
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicRepeatedMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingOuterSlices
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteTopSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FixedPivotTopSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteMatchedWindow
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicInitialAmplitude
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteReconstructedCoprimality
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ConstituentAmplitudeEnergy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteCoordinatePrior
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingGiantSupportedTransfer
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CopiedAmplitudeFubini
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothGiantLiveSupport
import Mathlib.Logic.Equiv.Set
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuartetTreeData
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.AdaptivePivotCoefficients

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeShellIndex.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators Classical

theorem prime_shell_log_bounds (u : ℝ) (p : ℕ) (hp : p.Prime)
    (hlo : u < Real.log (Real.log (p : ℝ)))
    (hhi : Real.log (Real.log (p : ℝ)) ≤ u + 1) :
    Real.exp u < Real.log (p : ℝ) ∧
      Real.log (p : ℝ) ≤ Real.exp 1 * Real.exp u := by
  have hlog : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  constructor
  · simpa only [Real.exp_log hlog] using Real.exp_lt_exp.mpr hlo
  · have h := Real.exp_le_exp.mpr hhi
    simpa only [Real.exp_log hlog, Real.exp_add, mul_comm] using h

theorem prime_shell_index_bounds (u : ℝ) (hu : 12 ≤ Real.exp u)
    (p : ℕ) (hp : p.Prime)
    (hlo : u < Real.log (Real.log (p : ℝ)))
    (hhi : Real.log (Real.log (p : ℝ)) ≤ u + 1) :
    (⌊Real.exp u⌋₊ : ℝ) ≤ primeLogIndex p ∧
      (primeLogIndex p : ℝ) ≤ 3 * ⌊Real.exp u⌋₊ := by
  obtain ⟨hl, hh⟩ := prime_shell_log_bounds u p hp hlo hhi
  have hf := Nat.floor_le (Real.exp_pos u).le
  have hceil : ⌊Real.exp u⌋₊ < ⌈Real.log (p : ℝ)⌉₊ :=
    Nat.lt_ceil.mpr (hf.trans_lt hl)
  have hlow : ⌊Real.exp u⌋₊ ≤ primeLogIndex p := by
    unfold primeLogIndex
    omega
  have hfloor : (12 : ℝ) ≤ ⌊Real.exp u⌋₊ := by
    exact_mod_cast (Nat.le_floor hu : 12 ≤ ⌊Real.exp u⌋₊)
  have hnext := Nat.lt_floor_add_one (Real.exp u)
  have he : Real.exp 1 ≤ (11 : ℝ) / 4 := by linarith [Real.exp_one_lt_d9]
  have hupper := mul_le_mul_of_nonneg_right he (Real.exp_pos u).le
  have hind := (primeLogIndex_bounds p hp).1
  constructor
  · exact_mod_cast hlow
  · nlinarith

theorem shell_floor_scale (u : ℝ) (hu : 2 ≤ Real.exp u) :
    Real.exp u / 2 ≤ (⌊Real.exp u⌋₊ : ℝ) ∧
      (⌊Real.exp u⌋₊ : ℝ) ≤ Real.exp u := by
  have hlo : (1 : ℝ) ≤ ⌊Real.exp u⌋₊ := by
    have hone : (1 : ℝ) ≤ Real.exp u := by linarith
    exact_mod_cast (Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ Real.exp u from by simpa only [Nat.cast_one] using hone) :
      1 ≤ ⌊Real.exp u⌋₊)
  have hi := Nat.lt_floor_add_one (Real.exp u)
  exact ⟨by linarith, Nat.floor_le (Real.exp_pos u).le⟩

theorem PublishedProgressionInput.rich_shell_word_priors
    (P0 : PublishedProgressionInput) (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℝ in atTop, ∀ (P : Finset ℕ) (F : ℕ → ℂ),
      (∀ p ∈ P, p.Prime) →
      (∀ p ∈ P, u < Real.log (Real.log (p : ℝ)) ∧
        Real.log (Real.log (p : ℝ)) ≤ u + 1) →
      (∀ p ∈ P, ‖F p‖ ≤ 1) → c ≤ ∑ p ∈ P, (p : ℝ)⁻¹ →
      δ * (∑ p ∈ P, (p : ℝ)⁻¹) ≤ ∑ p ∈ P, (p : ℝ)⁻¹ * (F p).re →
      ∀ T : ℝ, C * Real.exp u ≤ T → ∃ (n : ℕ) (w : List ℕ),
        w.length = n ∧
        (∀ h ∈ w,
          δ * c / (32 * Real.exp u) ≤ finiteCellMass P primeLogIndex (fun p => (p : ℝ)⁻¹) h ∧
          (∑ p : P, primeCellWordPrior P h p) = 1 ∧
          δ / 2 ≤ (∑ p : P, (primeCellWordPrior P h p : ℂ) * F p).re) ∧
        |(w.sum : ℝ) - T| < 64 / (δ * c) ∧
        (n : ℝ) * Real.exp u ≤ 256 / (δ * c) * T := by
  obtain ⟨C, hC, hwords⟩ := P0.rich_prime_word_priors c δ hc hδ
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp hwords
  refine ⟨C, hC, ?_⟩
  have hlarge : ∀ᶠ u : ℝ in atTop, max 12 (B₀ + 1) ≤ Real.exp u :=
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hlarge] with u hu P F hP hshell hF hmass hbias T hT
  have hu12 : 12 ≤ Real.exp u := (le_max_left _ _).trans hu
  have hscale := shell_floor_scale u (by linarith)
  have hB₀' : B₀ ≤ (⌊Real.exp u⌋₊ : ℝ) := by
    have h := (le_max_right 12 (B₀ + 1)).trans hu
    have h' := Nat.lt_floor_add_one (Real.exp u)
    linarith
  have hCT : C * (⌊Real.exp u⌋₊ : ℝ) ≤ T :=
    (mul_le_mul_of_nonneg_left hscale.2 hC.le).trans hT
  obtain ⟨n, w, hw, hcells, herr, hn⟩ := hB₀ _ hB₀' P F hP
    (fun p hp => prime_shell_index_bounds u hu12 p (hP p hp) (hshell p hp).1 (hshell p hp).2)
    hF hmass hbias T hCT
  refine ⟨n, w, hw, ?_, herr, ?_⟩
  · intro h hh
    obtain ⟨hm, hprob, hb⟩ := hcells h hh
    refine ⟨?_, hprob, hb⟩
    apply le_trans _ hm
    exact div_le_div_of_nonneg_left (mul_nonneg hδ.le hc.le)
      (by nlinarith [Real.exp_pos u]) (by nlinarith [hscale.2])
  · have h := mul_le_mul_of_nonneg_left hscale.1 (Nat.cast_nonneg n)
    calc
      (n : ℝ) * Real.exp u = 2 * ((n : ℝ) * (Real.exp u / 2)) := by ring
      _ ≤ 2 * ((n : ℝ) * (⌊Real.exp u⌋₊ : ℝ)) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ ≤ 2 * (128 / (δ * c) * T) := mul_le_mul_of_nonneg_left hn (by norm_num)
      _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TopWordBinScale.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped BigOperators

noncomputable def wordLogBin {m : ℕ} (τ : ℝ) (ℓ : Fin (m + 1) → ℝ) :
    Fin (⌊4 * τ⌋₊ + 1) :=
  ⟨min ⌊∑ i, ℓ i⌋₊ ⌊4 * τ⌋₊, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

theorem wordLogBin_val {m : ℕ} (τ : ℝ) (ℓ : Fin (m + 1) → ℝ)
    (h : (∑ i, ℓ i) ≤ 4 * τ) :
    (wordLogBin τ ℓ).val = ⌊∑ i, ℓ i⌋₊ := by
  exact Nat.min_eq_left (Nat.floor_mono h)

theorem wordLogBin_count (τ : ℝ) (hτ : 1 ≤ τ) :
    Real.log (Fintype.card (Fin (⌊4 * τ⌋₊ + 1))) ≤ Real.log 5 + Real.log τ := by
  have hτpos : 0 < τ := by linarith
  have hfloor := Nat.floor_le (show 0 ≤ 4 * τ by positivity)
  have hcount : ((⌊4 * τ⌋₊ + 1 : ℕ) : ℝ) ≤ 5 * τ := by
    push_cast
    linarith
  have hc : (0 : ℝ) < (⌊4 * τ⌋₊ + 1 : ℕ) := by positivity
  simpa only [Fintype.card_fin, Real.log_mul (by norm_num : (5 : ℝ) ≠ 0) hτpos.ne']
    using Real.log_le_log hc hcount

theorem top_word_bin_bounds (m : ℕ) (ℓ : Fin (m + 1) → ℝ) (b τ : ℝ)
    (hτ : 2 ≤ τ) (hbulk : ∀ i : Fin m, 0 ≤ ℓ i.castSucc ∧ ℓ i.castSucc ≤ b)
    (hsize : (m : ℝ) * b ≤ τ)
    (htop : τ ≤ ℓ (Fin.last m) ∧ ℓ (Fin.last m) ≤ 3 * τ) :
    τ / 2 ≤ (⌊∑ i, ℓ i⌋₊ : ℝ) ∧ (⌊∑ i, ℓ i⌋₊ : ℝ) ≤ 4 * τ := by
  have hb0 : 0 ≤ ∑ i : Fin m, ℓ i.castSucc :=
    Finset.sum_nonneg (fun i _ => (hbulk i).1)
  have hb1 : (∑ i : Fin m, ℓ i.castSucc) ≤ (m : ℝ) * b := by
    calc
      _ ≤ ∑ _i : Fin m, b := Finset.sum_le_sum (fun i _ => (hbulk i).2)
      _ = _ := by simp
  have hs : τ ≤ ∑ i, ℓ i ∧ (∑ i, ℓ i) ≤ 4 * τ := by
    rw [Fin.sum_univ_castSucc]
    constructor <;> linarith [htop.1, htop.2]
  have hfloor := Nat.floor_le (show 0 ≤ ∑ i, ℓ i by linarith [hs.1])
  have hnext := Nat.lt_floor_add_one (∑ i, ℓ i)
  exact ⟨by linarith [hs.1], hfloor.trans hs.2⟩

theorem eventual_bulk_word_small (α z : ℝ) (hα : 0 < α) (hz : 0 ≤ z) :
    ∀ᶠ L : ℝ in atTop, ∀ (m : ℕ) (V U τ : ℝ),
      (m : ℝ) ≤ z * L → V + α * L ≤ U → Real.exp U ≤ τ →
      (m : ℝ) * Real.exp V ≤ τ := by
  have hb := ((isLittleO_pow_exp_pos_mul_atTop 1 hα).const_mul_left z).bound
    (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hb, eventually_ge_atTop (0 : ℝ)] with L hbound hL m V U τ hm hVU hτ
  have hze : z * L ≤ Real.exp (α * L) := by
    simpa only [pow_one, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hz hL),
      abs_of_pos (Real.exp_pos _), one_mul] using hbound
  calc
    (m : ℝ) * Real.exp V ≤ (z * L) * Real.exp V :=
      mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
    _ ≤ Real.exp (α * L) * Real.exp V :=
      mul_le_mul_of_nonneg_right hze (Real.exp_pos _).le
    _ = Real.exp (V + α * L) := by rw [Real.exp_add]; ring
    _ ≤ Real.exp U := Real.exp_le_exp.mpr hVU
    _ ≤ τ := hτ

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/WordProductWindow.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem wordCopy_log_product (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) {k m : ℕ}
    (z : ((Fin k → P) × (Fin m → P)) × ((Fin k → P) × (Fin m → P))) :
    Real.log (∏ i, (wordCopyEquiv P k m z i : ℝ)) =
      (∑ i, Real.log (z.1.1 i : ℝ)) + (∑ i, Real.log (z.1.2 i : ℝ)) +
        (∑ i, Real.log (z.2.1 i : ℝ)) + (∑ i, Real.log (z.2.2 i : ℝ)) := by
  rw [Real.log_prod (fun i _ => by exact_mod_cast (hP _ (wordCopyEquiv P k m z i).property).ne_zero)]
  let f : P → ℝ := fun p => Real.log (p : ℝ)
  change (∑ i, f (Fin.append (Fin.append z.1.1 z.1.2)
    (Fin.append z.2.1 z.2.2) i)) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  dsimp [f]
  ring

theorem harmonic_word_log_error (P : Finset ℕ) {n : ℕ} (Q : Fin n → Finset ℕ)
    (x : Fin n → P) (hx : productPrior (fun i => primeSubsetPrior P (Q i)) x ≠ 0)
    (T e : Fin n → ℝ)
    (he : ∀ i p, p ∈ Q i → |Real.log (p : ℝ) - T i| ≤ e i) :
    |(∑ i, Real.log (x i : ℝ)) - ∑ i, T i| ≤ ∑ i, e i := by
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  exact he i _ (primeSubsetPrior_support P (Q i) (x i)
    ((Finset.prod_ne_zero_iff.mp hx) i (Finset.mem_univ i)))


theorem word_event_log_product (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {B : Type*} {k m : ℕ} (Q : Fin k → Finset ℕ) (R : Fin m → Finset ℕ)
    (bin : (Fin k → P) → B) (b : B) (J W : ℝ) (T e : Fin m → ℝ)
    (hbin : ∀ w, productPrior (fun i => primeSubsetPrior P (Q i)) w ≠ 0 →
      bin w = b → |(∑ i, Real.log (w i : ℝ)) - J| ≤ W)
    (hcells : ∀ i p, p ∈ R i → |Real.log (p : ℝ) - T i| ≤ e i)
    (x : Fin ((k + m) + (k + m)) → P)
    (hx : x ∈ wordCharacterEvent (fun i => primeSubsetPrior P (Q i))
      (fun j => primeSubsetPrior P (R j)) bin b) :
    |Real.log (∏ i, (x i : ℝ)) - (2 * J + 2 * ∑ i, T i)| ≤
      2 * W + 2 * ∑ i, e i := by
  let z := (wordCopyEquiv P k m).symm x
  have hz : wordCopyEquiv P k m z = x := Equiv.apply_symm_apply _ _
  obtain ⟨_, hb, hw⟩ := Finset.mem_filter.mp hx
  change (bin z.1.1 = b ∧ bin z.2.1 = b) at hb
  rw [← hz, wordCopyPrior] at hw
  have h₁ := (mul_ne_zero_iff.mp hw).1
  have h₂ := (mul_ne_zero_iff.mp hw).2
  have hc₁ := harmonic_word_log_error P R z.1.2 (mul_ne_zero_iff.mp h₁).2 T e hcells
  have hc₂ := harmonic_word_log_error P R z.2.2 (mul_ne_zero_iff.mp h₂).2 T e hcells
  have hb₁ := hbin z.1.1 (mul_ne_zero_iff.mp h₁).1 hb.1
  have hb₂ := hbin z.2.1 (mul_ne_zero_iff.mp h₂).1 hb.2
  rw [← hz, wordCopy_log_product P hP]
  have h := abs_add_le
    (((∑ i, Real.log (z.1.1 i : ℝ)) - J) + ((∑ i, Real.log (z.1.2 i : ℝ)) - ∑ i, T i))
    (((∑ i, Real.log (z.2.1 i : ℝ)) - J) + ((∑ i, Real.log (z.2.2 i : ℝ)) - ∑ i, T i))
  have h₁' := abs_add_le ((∑ i, Real.log (z.1.1 i : ℝ)) - J)
    ((∑ i, Real.log (z.1.2 i : ℝ)) - ∑ i, T i)
  have h₂' := abs_add_le ((∑ i, Real.log (z.2.1 i : ℝ)) - J)
    ((∑ i, Real.log (z.2.2 i : ℝ)) - ∑ i, T i)
  have heq : (∑ i, Real.log (z.1.1 i : ℝ)) + (∑ i, Real.log (z.1.2 i : ℝ)) +
      (∑ i, Real.log (z.2.1 i : ℝ)) + (∑ i, Real.log (z.2.2 i : ℝ)) -
      (2 * J + 2 * ∑ i, T i) =
      (((∑ i, Real.log (z.1.1 i : ℝ)) - J) + ((∑ i, Real.log (z.1.2 i : ℝ)) - ∑ i, T i)) +
      (((∑ i, Real.log (z.2.1 i : ℝ)) - J) + ((∑ i, Real.log (z.2.2 i : ℝ)) - ∑ i, T i)) := by ring
  rw [heq]
  linarith

theorem product_window_of_log_error (M X D E : ℝ) (hM : 0 < M) (hX : 0 < X)
    (hlog : |Real.log M - (Real.log X + D)| ≤ E) :
    X * Real.exp (D - E) ≤ M ∧ M ≤ X * Real.exp (D + E) := by
  obtain ⟨hl, hu⟩ := abs_le.mp hlog
  constructor
  · have h := Real.exp_le_exp.mpr (show Real.log X + (D - E) ≤ Real.log M by linarith)
    simpa only [Real.exp_add, Real.exp_log hX, Real.exp_log hM] using h
  · have h := Real.exp_le_exp.mpr (show Real.log M ≤ Real.log X + (D + E) by linarith)
    simpa only [Real.exp_add, Real.exp_log hX, Real.exp_log hM] using h

theorem wordLogBin_log_error {m : ℕ} (τ : ℝ) (ℓ : Fin (m + 1) → ℝ)
    (hlo : 0 ≤ ∑ i, ℓ i) (hhi : (∑ i, ℓ i) ≤ 4 * τ) :
    |(∑ i, ℓ i) - (wordLogBin τ ℓ).val| ≤ 1 := by
  rw [wordLogBin_val τ ℓ hhi]
  have h₁ := Nat.floor_le hlo
  have h₂ := Nat.lt_floor_add_one (∑ i, ℓ i)
  apply abs_le.mpr
  constructor <;> linarith

theorem word_event_product_window (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {B : Type*} {k m : ℕ} (Q : Fin k → Finset ℕ) (R : Fin m → Finset ℕ)
    (bin : (Fin k → P) → B) (b : B) (J W : ℝ) (T e : Fin m → ℝ)
    (hbin : ∀ w, productPrior (fun i => primeSubsetPrior P (Q i)) w ≠ 0 →
      bin w = b → |(∑ i, Real.log (w i : ℝ)) - J| ≤ W)
    (hcells : ∀ i p, p ∈ R i → |Real.log (p : ℝ) - T i| ≤ e i)
    (X D E : ℝ) (hX : 0 < X)
    (hcenter : |2 * J + 2 * (∑ i, T i) - (Real.log X + D)| ≤ E)
    (x : Fin ((k + m) + (k + m)) → P)
    (hx : x ∈ wordCharacterEvent (fun i => primeSubsetPrior P (Q i))
      (fun j => primeSubsetPrior P (R j)) bin b) :
    X * Real.exp (D - (2 * W + 2 * (∑ i, e i) + E)) ≤ ∏ i, (x i : ℝ) ∧
      (∏ i, (x i : ℝ)) ≤ X * Real.exp (D + (2 * W + 2 * (∑ i, e i) + E)) := by
  have hw := word_event_log_product P hP Q R bin b J W T e hbin hcells x hx
  apply product_window_of_log_error _ X D _
    (Finset.prod_pos (fun i _ => by exact_mod_cast (hP _ (x i).property).pos)) hX
  have hh := (abs_add_le (Real.log (∏ i, (x i : ℝ)) - (2 * J + 2 * ∑ i, T i))
    (2 * J + 2 * (∑ i, T i) - (Real.log X + D))).trans (add_le_add hw hcenter)
  simpa only [sub_add_sub_cancel] using hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialWordRanges.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

theorem floor_log_eq_iff_integer_range (M j : ℕ) (hM : 0 < M) :
    ⌊Real.log (M : ℝ)⌋₊ = j ↔
      (M : ℝ) ∈ Set.Icc (⌈Real.exp (j : ℝ)⌉₊ : ℝ)
        (⌈Real.exp ((j : ℝ) + 1)⌉₊ - 1 : ℕ) := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hlog : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  rw [Nat.floor_eq_iff hlog]
  have hlo : (j : ℝ) ≤ Real.log (M : ℝ) ↔ ⌈Real.exp (j : ℝ)⌉₊ ≤ M := by
    rw [Nat.ceil_le]
    rw [← Real.exp_le_exp, Real.exp_log hm]
  have hhi : Real.log (M : ℝ) < (j : ℝ) + 1 ↔
      M ≤ ⌈Real.exp ((j : ℝ) + 1)⌉₊ - 1 := by
    rw [Real.log_lt_iff_lt_exp hm, ← Nat.lt_ceil]
    have hc : 0 < ⌈Real.exp ((j : ℝ) + 1)⌉₊ := by
      exact Nat.ceil_pos.mpr (Real.exp_pos _)
    omega
  simpa only [Set.mem_Icc, Nat.cast_le] using and_congr hlo hhi

noncomputable def initialWordBinRange {C : Type*} (role : Bool × Option C → CopyScheduleRole)
    (b : Bool) (j : ℕ) : ScheduleAtomRange role 0 where
  atoms := [⟨(b, none), trivial⟩]
  lower := ⌈Real.exp (j : ℝ)⌉₊
  upper := (⌈Real.exp ((j : ℝ) + 1)⌉₊ - 1 : ℕ)

theorem initialWordBinRange_holds {C : Type*}
    (role : Bool × Option C → CopyScheduleRole) (k : ℕ) (s : C → ℕ)
    (b : Bool) (j : ℕ)
    (x : (Σ a : Bool × Option C, Fin (initialWordSize k s a.2)) → ℕ)
    (hx : 0 < ∏ i : Fin k, x ⟨(b, none), i⟩) :
    (initialWordBinRange role b j).Holds (fun a => ∏ i, x ⟨a.val, i⟩) ↔
      ⌊Real.log ((∏ i : Fin k, x ⟨(b, none), i⟩ : ℕ) : ℝ)⌋₊ = j := by
  simp only [initialWordBinRange, ScheduleAtomRange.Holds, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]
  change ((∏ i : Fin k, x ⟨(b, none), i⟩ : ℕ) : ℝ) ∈
    Set.Icc (⌈Real.exp (j : ℝ)⌉₊ : ℝ) (⌈Real.exp ((j : ℝ) + 1)⌉₊ - 1 : ℕ) ↔ _
  exact (floor_log_eq_iff_integer_range _ j hx).symm

theorem wordLogBin_eq_iff_integer_range {m : ℕ} (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (τ : ℝ) (w : Fin (m + 1) → P)
    (b : Fin (⌊4 * τ⌋₊ + 1))
    (hhi : (∑ i, Real.log (w i : ℝ)) ≤ 4 * τ) :
    wordLogBin τ (fun i => Real.log (w i : ℝ)) = b ↔
      ((∏ i, (w i : ℕ) : ℕ) : ℝ) ∈
        Set.Icc (⌈Real.exp (b.val : ℝ)⌉₊ : ℝ)
          (⌈Real.exp ((b.val : ℝ) + 1)⌉₊ - 1 : ℕ) := by
  rw [Fin.ext_iff, wordLogBin_val τ _ hhi]
  have hp : 0 < ∏ i, (w i : ℕ) := Finset.prod_pos (fun i _ => (hP _ (w i).property).pos)
  have he : Real.log ((∏ i, (w i : ℕ) : ℕ) : ℝ) = ∑ i, Real.log (w i : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod (fun i _ => by
      exact_mod_cast (hP _ (w i).property).ne_zero)]
  rw [← he]
  exact floor_log_eq_iff_integer_range _ _ hp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialWordBinIdentification.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def initialWordBinRanges {C : Type*}
    (role : Bool × Option C → CopyScheduleRole) (j : ℕ) :
    List (ScheduleAtomRange role 0) :=
  [initialWordBinRange role true j, initialWordBinRange role false j]

theorem initialWordBinRange_ordered {C : Type*}
    (role : Bool × Option C → CopyScheduleRole) (k m : ℕ) (s : C → ℕ)
    (cell : (Σ c, Fin (s c)) ≃ Fin m) (j : ℕ)
    (y : Fin ((k + m) + (k + m)) → ℕ) (b : Bool) :
    (initialWordBinRange role b j).Holds
      (fun a => ∏ i, y (initialWordTupleEquiv k m s cell ⟨a.val, i⟩)) ↔
    ((∏ i : Fin k, (if b then ((wordCopyEquiv ℕ k m).symm y).1.1 i
      else ((wordCopyEquiv ℕ k m).symm y).2.1 i) : ℕ) : ℝ) ∈
      Set.Icc (⌈Real.exp (j : ℝ)⌉₊ : ℝ) (⌈Real.exp ((j : ℝ) + 1)⌉₊ - 1 : ℕ) := by
  simp only [initialWordBinRange, ScheduleAtomRange.Holds, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]
  cases b with
  | false =>
      simp only [Bool.false_eq_true, ite_false]
      have hp : (∏ i : Fin k, y (initialWordTupleEquiv k m s cell ⟨(false, none), i⟩)) =
          ∏ i, ((wordCopyEquiv ℕ k m).symm y).2.1 i :=
        Finset.prod_congr rfl (fun i _ => (initialWordTuple_negative_word k m s cell y i).symm)
      exact Iff.of_eq (congrArg (fun n : ℕ => (n : ℝ) ∈
        Set.Icc (⌈Real.exp (j : ℝ)⌉₊ : ℝ) (⌈Real.exp ((j : ℝ) + 1)⌉₊ - 1 : ℕ)) hp)
  | true =>
      simp only [ite_true]
      have hp : (∏ i : Fin k, y (initialWordTupleEquiv k m s cell ⟨(true, none), i⟩)) =
          ∏ i, ((wordCopyEquiv ℕ k m).symm y).1.1 i :=
        Finset.prod_congr rfl (fun i _ => (initialWordTuple_positive_word k m s cell y i).symm)
      exact Iff.of_eq (congrArg (fun n : ℕ => (n : ℝ) ∈
        Set.Icc (⌈Real.exp (j : ℝ)⌉₊ : ℝ) (⌈Real.exp ((j : ℝ) + 1)⌉₊ - 1 : ℕ)) hp)

theorem initialWordBinRanges_ordered {C : Type*}
    (role : Bool × Option C → CopyScheduleRole) (k m : ℕ) (s : C → ℕ)
    (cell : (Σ c, Fin (s c)) ≃ Fin m) (j : ℕ)
    (y : Fin ((k + m) + (k + m)) → ℕ) :
    (∀ r ∈ initialWordBinRanges role j,
      r.Holds (fun a => ∏ i, y (initialWordTupleEquiv k m s cell ⟨a.val, i⟩))) ↔
    (((∏ i, ((wordCopyEquiv ℕ k m).symm y).1.1 i : ℕ) : ℝ) ∈
        Set.Icc (⌈Real.exp (j : ℝ)⌉₊ : ℝ) (⌈Real.exp ((j : ℝ) + 1)⌉₊ - 1 : ℕ) ∧
      ((∏ i, ((wordCopyEquiv ℕ k m).symm y).2.1 i : ℕ) : ℝ) ∈
        Set.Icc (⌈Real.exp (j : ℝ)⌉₊ : ℝ) (⌈Real.exp ((j : ℝ) + 1)⌉₊ - 1 : ℕ)) := by
  simp only [initialWordBinRanges, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, initialWordBinRange_ordered, ite_true,
    Bool.false_eq_true, ite_false]

theorem initialWordBinRanges_iff_bin {C : Type*}
    (role : Bool × Option C → CopyScheduleRole) (a m : ℕ) (s : C → ℕ)
    (cell : (Σ c, Fin (s c)) ≃ Fin m)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (τ : ℝ)
    (b : Fin (⌊4 * τ⌋₊ + 1)) (y : Fin (((a + 1) + m) + ((a + 1) + m)) → P)
    (hpos : (∑ i, Real.log (((wordCopyEquiv P (a + 1) m).symm y).1.1 i : ℝ)) ≤ 4 * τ)
    (hneg : (∑ i, Real.log (((wordCopyEquiv P (a + 1) m).symm y).2.1 i : ℝ)) ≤ 4 * τ) :
    (∀ r ∈ initialWordBinRanges role b.val,
      r.Holds (fun atom => ∏ i, (y (initialWordTupleEquiv (a + 1) m s cell ⟨atom.val, i⟩) : ℕ))) ↔
    (wordLogBin τ (fun i => Real.log (((wordCopyEquiv P (a + 1) m).symm y).1.1 i : ℝ)) = b ∧
      wordLogBin τ (fun i => Real.log (((wordCopyEquiv P (a + 1) m).symm y).2.1 i : ℝ)) = b) := by
  have hmap := wordCopyEquiv_map (fun p : P => (p : ℕ))
    ((wordCopyEquiv P (a + 1) m).symm y)
  rw [Equiv.apply_symm_apply] at hmap
  have hi := congrArg (wordCopyEquiv ℕ (a + 1) m).symm hmap
  rw [Equiv.symm_apply_apply] at hi
  refine (initialWordBinRanges_ordered role (a + 1) m s cell b.val
    (fun i => (y i : ℕ))).trans ?_
  have hp : (∏ i, ((wordCopyEquiv ℕ (a + 1) m).symm (fun j => (y j : ℕ))).1.1 i) =
      ∏ i, (((wordCopyEquiv P (a + 1) m).symm y).1.1 i : ℕ) :=
    Finset.prod_congr rfl (fun i _ => (congrFun (congrArg (fun z => z.1.1) hi) i).symm)
  have hn : (∏ i, ((wordCopyEquiv ℕ (a + 1) m).symm (fun j => (y j : ℕ))).2.1 i) =
      ∏ i, (((wordCopyEquiv P (a + 1) m).symm y).2.1 i : ℕ) :=
    Finset.prod_congr rfl (fun i _ => (congrFun (congrArg (fun z => z.2.1) hi) i).symm)
  rw [hp, hn]
  exact and_congr (wordLogBin_eq_iff_integer_range P hP τ _ b hpos).symm
    (wordLogBin_eq_iff_integer_range P hP τ _ b hneg).symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialGroupedWordAmplitude.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical SchwartzMap FourierTransform

theorem initial_grouped_word_expectation {C : Type*} [Fintype C]
    (role : Bool × Option C → CopyScheduleRole) (a m : ℕ) (s : C → ℕ)
    (cell : (Σ c, Fin (s c)) ≃ Fin m) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (Q : Fin (a + 1) → Finset ℕ) (R : Fin m → Finset ℕ)
    (χ : ∀ p : ℕ, DirichletCharacter ℂ p) (t : ∀ p : ℕ, ZMod p)
    (ψ : 𝓢(ℝ, ℂ)) (X τ : ℝ) (N : ℕ) (b : Fin (⌊4 * τ⌋₊ + 1))
    (hbin : ∀ y : Fin (((a + 1) + m) + ((a + 1) + m)) → P,
      productPrior (fun i => primeSubsetPrior P
        (Fin.append (Fin.append Q R) (Fin.append Q R) i)) y ≠ 0 →
      (∑ i, Real.log (((wordCopyEquiv P (a + 1) m).symm y).1.1 i : ℝ)) ≤ 4 * τ ∧
      (∑ i, Real.log (((wordCopyEquiv P (a + 1) m).symm y).2.1 i : ℝ)) ≤ 4 * τ) :
    (∑ x : (Σ v : Bool × Option C, Fin (initialWordSize (a + 1) s v.2)) → P,
      ((∏ i, primeSubsetPrior P
        (Fin.append (Fin.append Q R) (Fin.append Q R)
          (initialWordTupleEquiv (a + 1) m s cell i)) (x i) : ℝ) : ℂ) *
      if Pairwise (fun i j => (x i : ℕ).Coprime (x j : ℕ)) ∧
          (∀ r ∈ initialWordBinRanges role b.val,
            r.Holds (fun v => ∏ i, (x ⟨v.val, i⟩ : ℕ))) then
        sampledTupleAmplitude P hP
          (fun i => wordCopyCharacter (a + 1) m χ (initialWordTupleEquiv (a + 1) m s cell i))
          t ψ X N x else 0) =
    wordGraphAmplitude P hP (fun i => primeSubsetPrior P (Q i))
      (fun j => primeSubsetPrior P (R j)) χ t ψ X N
      (fun w => wordLogBin τ (fun i => Real.log (w i : ℝ))) b := by
  refine (initial_prime_expectation_reindex (initialWordTupleEquiv (a + 1) m s cell)
    P hP (Fin.append (Fin.append Q R) (Fin.append Q R))
    (wordCopyCharacter (a + 1) m χ) t ψ X N
    (fun x => ∀ r ∈ initialWordBinRanges role b.val,
      r.Holds (fun v => ∏ i, (x ⟨v.val, i⟩ : ℕ)))).trans ?_
  rw [wordGraphAmplitude_univ, wordCopyPrimePrior]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hz : productPrior (fun i => primeSubsetPrior P
      (Fin.append (Fin.append Q R) (Fin.append Q R) i)) y = 0
  · simp only [hz, Complex.ofReal_zero, zero_mul]
  · obtain ⟨hp, hn⟩ := hbin y hz
    have hr := initialWordBinRanges_iff_bin role a m s cell P hP τ b y hp hn
    apply congrArg (fun z : ℂ => (productPrior (fun i => primeSubsetPrior P
      (Fin.append (Fin.append Q R) (Fin.append Q R) i)) y : ℂ) * z)
    have hg : (Function.Injective y ∧
        ∀ r ∈ initialWordBinRanges role b.val,
          r.Holds (fun v => ∏ i, (y (initialWordTupleEquiv (a + 1) m s cell ⟨v.val, i⟩) : ℕ))) ↔
        (Function.Injective y ∧
          wordLogBin τ (fun i => Real.log (((wordCopyEquiv P (a + 1) m).symm y).1.1 i : ℝ)) = b ∧
          wordLogBin τ (fun i => Real.log (((wordCopyEquiv P (a + 1) m).symm y).2.1 i : ℝ)) = b) :=
      and_congr_right (fun _ => hr)
    by_cases h : Function.Injective y ∧
        wordLogBin τ (fun i => Real.log (((wordCopyEquiv P (a + 1) m).symm y).1.1 i : ℝ)) = b ∧
        wordLogBin τ (fun i => Real.log (((wordCopyEquiv P (a + 1) m).symm y).2.1 i : ℝ)) = b
    · have h' := hg.mpr h
      exact (ite_eq_left h').trans (ite_eq_left h).symm
    · have h' : ¬ (Function.Injective y ∧
          ∀ r ∈ initialWordBinRanges role b.val,
            r.Holds (fun v => ∏ i, (y (initialWordTupleEquiv (a + 1) m s cell ⟨v.val, i⟩) : ℕ))) :=
        fun hh => h (hg.mp hh)
      exact (ite_eq_right h').trans (ite_eq_right h).symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialScheduleWordAmplitude.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical SchwartzMap FourierTransform

theorem initial_schedule_word_amplitude {C : Type*} [Fintype C]
    (role : Bool × Option C → CopyScheduleRole) (a m : ℕ) (s : C → ℕ)
    (cell : (Σ c, Fin (s c)) ≃ Fin m) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (Q : Fin (a + 1) → Finset ℕ) (R : Fin m → Finset ℕ)
    (χ : ∀ p : ℕ, DirichletCharacter ℂ p) (hχ : ∀ p ∈ P, χ p ≠ 1)
    (pivot : ℕ → (Σ v : Bool × Option C, Fin (initialWordSize (a + 1) s v.2)))
    (center : ∀ p : ℕ, ZMod p) (ψ : 𝓢(ℝ, ℂ)) (X τ lo hi : ℝ) (hX : 0 < X)
    (heven : ∀ v : ℝ, 𝓕 ψ (-v) = 𝓕 ψ v) (N : ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (b : Fin (⌊4 * τ⌋₊ + 1)) (hranges : ranges 0 = initialWordBinRanges role b.val)
    (hbin : ∀ y : Fin (((a + 1) + m) + ((a + 1) + m)) → P,
      productPrior (fun i => primeSubsetPrior P
        (Fin.append (Fin.append Q R) (Fin.append Q R) i)) y ≠ 0 →
      (∑ i, Real.log (((wordCopyEquiv P (a + 1) m).symm y).1.1 i : ℝ)) ≤ 4 * τ ∧
      (∑ i, Real.log (((wordCopyEquiv P (a + 1) m).symm y).2.1 i : ℝ)) ≤ 4 * τ)
    (hwindow : ∀ x : (Σ v : Bool × Option C, Fin (initialWordSize (a + 1) s v.2)) → P,
      (∏ i, primeSubsetPrior P
        (Fin.append (Fin.append Q R) (Fin.append Q R)
          (initialWordTupleEquiv (a + 1) m s cell i)) (x i)) ≠ 0 →
      (∀ r ∈ ranges 0, r.Holds (fun v => ∏ i, (x ⟨v.val, i⟩ : ℕ))) →
      ((∏ i, (x i : ℕ) : ℕ) : ℝ) / X ∈ Set.Icc lo hi) :
    constituentPrimeGuardedAmplitude role (fun v => initialWordSize (a + 1) s v.2)
      (fun i => wordCopyCharacter (a + 1) m χ (initialWordTupleEquiv (a + 1) m s cell i))
      (fun i => primeGaussMultiplier
        (wordCopyCharacter (a + 1) m χ (initialWordTupleEquiv (a + 1) m s cell i)))
      pivot 0 P hP
      (fun i => Fin.append (Fin.append Q R) (Fin.append Q R)
        (initialWordTupleEquiv (a + 1) m s cell i))
      childBound pivotBound ranges (scheduleFourierLeaf role ψ X lo hi)
      (fun v : Finset.Icc (-(N : ℤ)) (N : ℤ) => (v : ℤ)) center =
    wordGraphAmplitude P hP (fun i => primeSubsetPrior P (Q i))
      (fun j => primeSubsetPrior P (R j)) χ center ψ X N
      (fun w => wordLogBin τ (fun i => Real.log (w i : ℝ))) b := by
  let : Nonempty (Σ v : Bool × Option C, Fin (initialWordSize (a + 1) s v.2)) :=
    ⟨⟨(true, none), ⟨0, Nat.succ_pos a⟩⟩⟩
  have ht := initial_guarded_expectation role (fun v => initialWordSize (a + 1) s v.2)
    (fun i => wordCopyCharacter (a + 1) m χ (initialWordTupleEquiv (a + 1) m s cell i))
    P hP (fun i => Fin.append (Fin.append Q R) (Fin.append Q R)
      (initialWordTupleEquiv (a + 1) m s cell i))
    (fun i p hp => wordCopyCharacter_ne_one χ p (hχ p hp) _)
    pivot center ψ X lo hi hX heven N childBound pivotBound ranges hwindow
  rw [hranges] at ht
  have hu := initial_grouped_word_expectation role a m s cell P hP Q R χ center
    ψ X τ N b hbin
  refine ht.trans (Eq.trans ?_ hu)
  exact finite_enumeration_sum _ _ _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/InitialScheduleRangeAmplitude.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical SchwartzMap FourierTransform

theorem initial_schedule_word_amplitude_of_range_equiv {C : Type*} [Fintype C]
    (role : Bool × Option C → CopyScheduleRole) (a m : ℕ) (s : C → ℕ)
    (cell : (Σ c, Fin (s c)) ≃ Fin m) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (Q : Fin (a + 1) → Finset ℕ) (R : Fin m → Finset ℕ)
    (χ : ∀ p : ℕ, DirichletCharacter ℂ p) (hχ : ∀ p ∈ P, χ p ≠ 1)
    (pivot : ℕ → (Σ v : Bool × Option C, Fin (initialWordSize (a + 1) s v.2)))
    (center : ∀ p : ℕ, ZMod p) (ψ : 𝓢(ℝ, ℂ)) (X τ lo hi : ℝ) (hX : 0 < X)
    (heven : ∀ v : ℝ, 𝓕 ψ (-v) = 𝓕 ψ v) (N : ℕ)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (b : Fin (⌊4 * τ⌋₊ + 1))
    (hranges : ∀ x : (Σ v : Bool × Option C, Fin (initialWordSize (a + 1) s v.2)) → P,
      (∏ i, primeSubsetPrior P
        (Fin.append (Fin.append Q R) (Fin.append Q R)
          (initialWordTupleEquiv (a + 1) m s cell i)) (x i)) ≠ 0 →
      ((∀ r ∈ ranges 0, r.Holds (fun v => ∏ i, (x ⟨v.val, i⟩ : ℕ))) ↔
        ∀ r ∈ initialWordBinRanges role b.val,
          r.Holds (fun v => ∏ i, (x ⟨v.val, i⟩ : ℕ))))
    (hbin : ∀ y : Fin (((a + 1) + m) + ((a + 1) + m)) → P,
      productPrior (fun i => primeSubsetPrior P
        (Fin.append (Fin.append Q R) (Fin.append Q R) i)) y ≠ 0 →
      (∑ i, Real.log (((wordCopyEquiv P (a + 1) m).symm y).1.1 i : ℝ)) ≤ 4 * τ ∧
      (∑ i, Real.log (((wordCopyEquiv P (a + 1) m).symm y).2.1 i : ℝ)) ≤ 4 * τ)
    (hwindow : ∀ x : (Σ v : Bool × Option C, Fin (initialWordSize (a + 1) s v.2)) → P,
      (∏ i, primeSubsetPrior P
        (Fin.append (Fin.append Q R) (Fin.append Q R)
          (initialWordTupleEquiv (a + 1) m s cell i)) (x i)) ≠ 0 →
      (∀ r ∈ ranges 0, r.Holds (fun v => ∏ i, (x ⟨v.val, i⟩ : ℕ))) →
      ((∏ i, (x i : ℕ) : ℕ) : ℝ) / X ∈ Set.Icc lo hi) :
    constituentPrimeGuardedAmplitude role (fun v => initialWordSize (a + 1) s v.2)
      (fun i => wordCopyCharacter (a + 1) m χ (initialWordTupleEquiv (a + 1) m s cell i))
      (fun i => primeGaussMultiplier
        (wordCopyCharacter (a + 1) m χ (initialWordTupleEquiv (a + 1) m s cell i)))
      pivot 0 P hP
      (fun i => Fin.append (Fin.append Q R) (Fin.append Q R)
        (initialWordTupleEquiv (a + 1) m s cell i))
      childBound pivotBound ranges (scheduleFourierLeaf role ψ X lo hi)
      (fun v : Finset.Icc (-(N : ℤ)) (N : ℤ) => (v : ℤ)) center =
    wordGraphAmplitude P hP (fun i => primeSubsetPrior P (Q i))
      (fun j => primeSubsetPrior P (R j)) χ center ψ X N
      (fun w => wordLogBin τ (fun i => Real.log (w i : ℝ))) b := by
  let : Nonempty (Σ v : Bool × Option C, Fin (initialWordSize (a + 1) s v.2)) :=
    ⟨⟨(true, none), ⟨0, Nat.succ_pos a⟩⟩⟩
  have ht := initial_guarded_expectation role (fun v => initialWordSize (a + 1) s v.2)
    (fun i => wordCopyCharacter (a + 1) m χ (initialWordTupleEquiv (a + 1) m s cell i))
    P hP (fun i => Fin.append (Fin.append Q R) (Fin.append Q R)
      (initialWordTupleEquiv (a + 1) m s cell i))
    (fun i p hp => wordCopyCharacter_ne_one χ p (hχ p hp) _)
    pivot center ψ X lo hi hX heven N childBound pivotBound ranges hwindow
  have hu := initial_grouped_word_expectation role a m s cell P hP Q R χ center
    ψ X τ N b hbin
  refine ht.trans (Eq.trans ?_ hu)
  rw [finite_enumeration_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hz : (∏ i, primeSubsetPrior P
      (Fin.append (Fin.append Q R) (Fin.append Q R)
        (initialWordTupleEquiv (a + 1) m s cell i)) (x i)) = 0
  · simp only [hz, Complex.ofReal_zero, zero_mul]
  · simp only [hranges x hz]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ConstituentEnergyRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators SchwartzMap FourierTransform

theorem history_energy_rate (S : Finset ℤ) (n : ℕ) (F m d C K H : ℝ)
    (hF : 0 ≤ F) (hm : 0 ≤ m) (hS : (S.card : ℝ) ≤ Real.exp (F * m))
    (hH : C + 2 * K ≤ H * m) :
    (Fintype.card (FrequencyTree S n) : ℝ) ^ 2 *
        Real.exp (-(2 ^ n : ℕ) * (d * m) + (2 ^ n : ℕ) * (C + 2 * K)) ≤
      Real.exp ((4 * F - d + H) * (2 ^ n : ℕ) * m) := by
  have hk : 2 * (2 ^ (n + 1) - 1) ≤ 4 * 2 ^ n := by
    rw [pow_succ]
    omega
  have hkr : ((2 * (2 ^ (n + 1) - 1) : ℕ) : ℝ) ≤ 4 * (2 ^ n : ℕ) := by
    exact_mod_cast hk
  have hc := mul_le_mul_of_nonneg_right hkr (mul_nonneg hF hm)
  have hb := mul_le_mul_of_nonneg_left hH (show (0 : ℝ) ≤ (2 ^ n : ℕ) by positivity)
  have hcount : (Fintype.card (FrequencyTree S n) : ℝ) ^ 2 ≤
      Real.exp (((2 * (2 ^ (n + 1) - 1) : ℕ) : ℝ) * F * m) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using frequency_history_pair_card_bound S n F m hS
  calc
    _ ≤ Real.exp (((2 * (2 ^ (n + 1) - 1) : ℕ) : ℝ) * F * m) *
        Real.exp (-(2 ^ n : ℕ) * (d * m) + (2 ^ n : ℕ) * (C + 2 * K)) :=
      mul_le_mul_of_nonneg_right hcount
        (Real.exp_pos _).le
    _ = Real.exp (((2 * (2 ^ (n + 1) - 1) : ℕ) : ℝ) * F * m -
        (2 ^ n : ℕ) * (d * m) + (2 ^ n : ℕ) * (C + 2 * K)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      calc
        _ = (((2 * (2 ^ (n + 1) - 1) : ℕ) : ℝ) * (F * m)) +
            (2 ^ n : ℕ) * (-(d * m) + (C + 2 * K)) := by ring
        _ ≤ 4 * (2 ^ n : ℕ) * (F * m) + (2 ^ n : ℕ) * (-(d * m) + H * m) := by
          linarith
        _ = _ := by ring

theorem constituent_final_energy_rate {I : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (size : I → ℕ)
    (χ : (Σ i, Fin (size i)) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (κ : (Σ i, Fin (size i)) → ℕ → ℂ) (hκ : ∀ i p, ‖κ i p‖ ≤ 1)
    (pivot : ℕ → (Σ i, Fin (size i))) (n : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (Q : (Σ i, Fin (size i)) → Finset ℕ) (hQP : ∀ i, Q i ⊆ P)
    (hQ : ∀ i, (∑ p ∈ Q i, (p : ℝ)⁻¹) ≠ 0)
    (childBound pivotBound : ℕ → ℕ) (ranges : (j : ℕ) → List (ScheduleAtomRange role j))
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi d C K F H m : ℝ) (hX : 0 < X)
    (hlo : Real.exp (d * m - C) ≤ lo)
    (hψ : SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ : 𝓢(ℝ, ℂ)) ≤ Real.exp K)
    (S : Finset ℤ) (hF : 0 ≤ F) (hm : 0 ≤ m)
    (hS : (S.card : ℝ) ≤ Real.exp (F * m)) (hH : C + 2 * K ≤ H * m)
    (center : ∀ p : ℕ, ZMod p) :
    (∑ q : SurvivingConstituent role size n → P,
      (∏ i, primeSubsetPrior P (Q (copyScheduleOrigin n i.val)) (q i)) *
        ‖constituentPrimeCoefficient role size χ κ pivot n P hP childBound pivotBound ranges
          (scheduleFourierLeaf role ψ X lo hi) (frequencyTreeMap (fun v : S => (v : ℤ)) n) center q‖ ^ 2) ≤
      Real.exp ((4 * F - d + H) * (2 ^ n : ℕ) * m) := by
  exact (constituentPrimeCoefficient_mean_energy role size χ κ hκ pivot n P hP Q hQP hQ
    childBound pivotBound ranges ψ X lo hi (d * m) C K hX hlo hψ
    (frequencyTreeMap (fun v : S => (v : ℤ)) n) center).trans
    (history_energy_rate S n F m d C K H hF hm hS hH)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledFullFinalPermutation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

def scheduleHSurvivorEquiv {I : Type*} (role : I → CopyScheduleRole) (n : ℕ) :
    CopyScheduleH role n ≃
      {q : CopyScheduleAtoms role n // (copyScheduleRole role n q.val).copiedAt n = true} where
  toFun q := ⟨⟨q.val, q.property.1⟩, q.property.2⟩
  invFun q := ⟨q.val.val, q.val.property, q.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def scheduledFullFinalPerm {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word})
    (e : FinalParityReassignments n m) : Equiv.Perm (CopyScheduleAtoms role (n + 1)) :=
  ((scheduleHSurvivorEquiv role (n + 1)).permCongr
    (scheduledFinalPerm role n m word e)).subtypeCongr (Equiv.refl _)

theorem scheduledFullFinalPerm_active {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word})
    (e : FinalParityReassignments n m) (h : CopyScheduleH role (n + 1)) :
    scheduledFullFinalPerm role n m word e ⟨h.val, h.property.1⟩ =
      ⟨(scheduledFinalPerm role n m word e h).val,
        (scheduledFinalPerm role n m word e h).property.1⟩ := by
  have hh := Equiv.Perm.subtypeCongr.left_apply_subtype
    ((scheduleHSurvivorEquiv role (n + 1)).permCongr
      (scheduledFinalPerm role n m word e)) (Equiv.refl _)
    (scheduleHSurvivorEquiv role (n + 1) h)
  exact hh

theorem scheduledFullFinalPerm_inactive {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word})
    (e : FinalParityReassignments n m) (q : CopyScheduleAtoms role (n + 1))
    (hq : (copyScheduleRole role (n + 1) q.val).copiedAt (n + 1) ≠ true) :
    scheduledFullFinalPerm role n m word e q = q := by
  unfold scheduledFullFinalPerm
  simp only [Equiv.Perm.subtypeCongr.apply, dite_eq_right hq, Equiv.refl_apply]

theorem scheduledFullFinalPerm_origin {I : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word})
    (e : FinalParityReassignments n m) (q : CopyScheduleAtoms role (n + 1)) :
    copyScheduleOrigin (n + 1) (scheduledFullFinalPerm role n m word e q).val =
      copyScheduleOrigin (n + 1) q.val := by
  by_cases hq : (copyScheduleRole role (n + 1) q.val).copiedAt (n + 1) = true
  · have he := scheduledFullFinalPerm_active role n m word e ⟨q.val, q.property, hq⟩
    rw [he]
    exact scheduledFinalPerm_origin role n m word e _
  · rw [scheduledFullFinalPerm_inactive role n m word e q hq]

theorem scheduledFullFinalPerm_product_prior {I A : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (word : Fin m ≃ {i : I // role i = .word}) (e : FinalParityReassignments n m)
    (μ : I → A → ℝ) (x : CopyScheduleAtoms role (n + 1) → A) :
    (∏ i, μ (copyScheduleOrigin (n + 1) i.val)
      (x (scheduledFullFinalPerm role n m word e i))) =
    ∏ i, μ (copyScheduleOrigin (n + 1) i.val) (x i) := by
  calc
    _ = ∏ i, μ (copyScheduleOrigin (n + 1)
        (scheduledFullFinalPerm role n m word e i).val)
        (x (scheduledFullFinalPerm role n m word e i)) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [scheduledFullFinalPerm_origin]
    _ = _ := Equiv.prod_comp (scheduledFullFinalPerm role n m word e)
      (fun i => μ (copyScheduleOrigin (n + 1) i.val) (x i))

noncomputable def scheduledFullSamplePerm {I A : Type*} (role : I → CopyScheduleRole)
    (n m : ℕ) (word : Fin m ≃ {i : I // role i = .word})
    (e : FinalParityReassignments n m) :
    (CopyScheduleAtoms role (n + 1) → A) ≃ (CopyScheduleAtoms role (n + 1) → A) :=
  Equiv.arrowCongr (scheduledFullFinalPerm role n m word e).symm (Equiv.refl A)

theorem scheduledFullSamplePerm_mean {I A : Type*} [Fintype I] [Fintype A]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (word : Fin m ≃ {i : I // role i = .word}) (e : FinalParityReassignments n m)
    (μ : I → A → ℝ) (F : (CopyScheduleAtoms role (n + 1) → A) → ℂ) :
    (∑ x, ((∏ i, μ (copyScheduleOrigin (n + 1) i.val) (x i) : ℝ) : ℂ) *
      F (scheduledFullSamplePerm role n m word e x)) =
    ∑ x, ((∏ i, μ (copyScheduleOrigin (n + 1) i.val) (x i) : ℝ) : ℂ) * F x := by
  have h := (scheduledFullSamplePerm (A := A) role n m word e).sum_comp
    (fun x => ((∏ i, μ (copyScheduleOrigin (n + 1) i.val) (x i) : ℝ) : ℂ) * F x)
  refine Eq.trans ?_ h
  ·
    apply Finset.sum_congr rfl
    intro x _
    congr 1
    exact congrArg (fun r : ℝ => (r : ℂ))
      (scheduledFullFinalPerm_product_prior role n m word e μ x).symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledFinalComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical SchwartzMap FourierTransform

noncomputable def scheduledPrimePrior {I A : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n : ℕ) (μ : I → A → ℝ)
    (x : CopyScheduleAtoms role n → A) : ℝ :=
  ∏ i, μ (copyScheduleOrigin n i.val) (x i)

theorem scheduledPrimePrior_preserved {I A : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (word : Fin m ≃ {i : I // role i = .word}) (e : FinalParityReassignments n m)
    (μ : I → A → ℝ) (x : CopyScheduleAtoms role (n + 1) → A) :
    scheduledPrimePrior role (n + 1) μ (scheduledFullSamplePerm role n m word e x) =
      scheduledPrimePrior role (n + 1) μ x :=
  scheduledFullFinalPerm_product_prior role n m word e μ x

theorem scheduledFullSamplePerm_energy {I A : Type*} [Fintype I] [Fintype A]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (word : Fin m ≃ {i : I // role i = .word}) (e : FinalParityReassignments n m)
    (μ : I → A → ℝ) (F : (CopyScheduleAtoms role (n + 1) → A) → ℂ) :
    (∑ x, scheduledPrimePrior role (n + 1) μ x *
      ‖F (scheduledFullSamplePerm role n m word e x)‖ ^ 2) =
      ∑ x, scheduledPrimePrior role (n + 1) μ x * ‖F x‖ ^ 2 := by
  have h := (scheduledFullSamplePerm (A := A) role n m word e).sum_comp
    (fun x => scheduledPrimePrior role (n + 1) μ x * ‖F x‖ ^ 2)
  simpa only [scheduledPrimePrior_preserved] using h

theorem scheduledPrimePrior_mass {I A : Type*} [Fintype I] [Fintype A]
    (role : I → CopyScheduleRole) (n : ℕ) (μ : I → A → ℝ)
    (hμ : ∀ i, ∑ a, μ i a = 1) :
    (∑ x, scheduledPrimePrior role n μ x) = 1 := by
  simp only [scheduledPrimePrior, ← Fintype.prod_sum, hμ, Finset.prod_const_one]


theorem scheduled_full_final_comparison {I A : Type*} [Fintype I] [Fintype A]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (word : Fin m ≃ {i : I // role i = .word})
    (μ : I → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a) (hμmass : ∀ i, ∑ a, μ i a = 1)
    (F : (CopyScheduleAtoms role (n + 1) → A) → ℂ) (B E : ℝ) (hE : 0 ≤ E)
    (henergy : ∑ x, scheduledPrimePrior role (n + 1) μ x * ‖F x‖ ^ 2 ≤ B)
    (hpair : ∀ e f : FinalParityReassignments n m, e ≠ f →
      ‖∑ x, (scheduledPrimePrior role (n + 1) μ x : ℂ) *
        (F (scheduledFullSamplePerm role n m word e x) *
          star (F (scheduledFullSamplePerm role n m word f x)))‖ ≤ E) :
    ‖∑ x, (scheduledPrimePrior role (n + 1) μ x : ℂ) * F x‖ ^ 2 ≤
      B / (((Nat.factorial (2 ^ n)) ^ 2) ^ m : ℕ) + E := by
  have h := final_permutation_comparison n m (scheduledPrimePrior role (n + 1) μ)
    (fun x => Finset.prod_nonneg (fun i _ => hμ _ _)) 1 B E
    (scheduledPrimePrior_mass role (n + 1) μ hμmass).le hE
    (fun e x => F (scheduledFullSamplePerm role n m word e x))
    (∑ x, (scheduledPrimePrior role (n + 1) μ x : ℂ) * F x)
    (fun e => scheduledFullSamplePerm_mean role n m word e μ F) (fun e f => ?_)
  · simpa only [one_mul] using h
  by_cases hef : e = f
  · subst f
    simp only [ite_true, Complex.star_def]
    rw [diagonal_pair_eq_energy (scheduledPrimePrior role (n + 1) μ)
      (fun x => Finset.prod_nonneg (fun i _ => hμ _ _)),
      scheduledFullSamplePerm_energy]
    exact henergy
  · simpa only [hef, ite_false] using hpair e f hef


theorem scheduled_root_final_comparison {I A R : Type*}
    [Fintype I] [Fintype A] [Fintype R]
    (role : I → CopyScheduleRole) (n m : ℕ)
    (word : Fin m ≃ {i : I // role i = .word})
    (μ : I → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a) (hμmass : ∀ i, ∑ a, μ i a = 1)
    (F : R → (CopyScheduleAtoms role (n + 1) → A) → ℂ) (B E : ℝ) (hE : 0 ≤ E)
    (henergy : ∑ s, ∑ x, scheduledPrimePrior role (n + 1) μ x * ‖F s x‖ ^ 2 ≤ B)
    (hpair : ∀ e f : FinalParityReassignments n m, e ≠ f →
      ‖∑ s, ∑ x, (scheduledPrimePrior role (n + 1) μ x : ℂ) *
        (F s (scheduledFullSamplePerm role n m word e x) *
          star (F s (scheduledFullSamplePerm role n m word f x)))‖ ≤ E) :
    ‖∑ s, ∑ x, (scheduledPrimePrior role (n + 1) μ x : ℂ) * F s x‖ ^ 2 ≤
      (Fintype.card R : ℝ) * (B / (((Nat.factorial (2 ^ n)) ^ 2) ^ m : ℕ) + E) := by
  let ν : R × (CopyScheduleAtoms role (n + 1) → A) → ℝ :=
    fun x => scheduledPrimePrior role (n + 1) μ x.2
  have hν (x) : 0 ≤ ν x := Finset.prod_nonneg (fun i _ => hμ _ _)
  have hmass : ∑ x, ν x = (Fintype.card R : ℝ) := by
    simp only [ν, Fintype.sum_prod_type, scheduledPrimePrior_mass role (n + 1) μ hμmass,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hmean (e : FinalParityReassignments n m) :
      (∑ x : R × (CopyScheduleAtoms role (n + 1) → A), (ν x : ℂ) *
        F x.1 (scheduledFullSamplePerm role n m word e x.2)) =
        ∑ s, ∑ x, (scheduledPrimePrior role (n + 1) μ x : ℂ) * F s x := by
    simp only [ν, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro s _
    exact scheduledFullSamplePerm_mean role n m word e μ (F s)
  apply final_permutation_comparison n m ν hν (Fintype.card R) B E hmass.le hE
    (fun e x => F x.1 (scheduledFullSamplePerm role n m word e x.2)) _ hmean
  intro e f
  by_cases hef : e = f
  · subst f
    simp only [ite_true, Complex.star_def]
    rw [diagonal_pair_eq_energy ν hν]
    simp only [ν, Fintype.sum_prod_type]
    simp_rw [scheduledFullSamplePerm_energy]
    exact henergy
  · simpa only [hef, ite_false, ν, Fintype.sum_prod_type] using hpair e f hef

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledWordLeafCoordinates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

def treeLeafCopyPath : (n : ℕ) → TreeLeafIndex n → Fin n → Bool
  | 0, _ => fun j => Fin.elim0 j
  | n + 1, .inl t => Fin.snoc (treeLeafCopyPath n t) true
  | n + 1, .inr t => Fin.snoc (treeLeafCopyPath n t) false

theorem treeLeafCopyPath_injective (n : ℕ) : Function.Injective (treeLeafCopyPath n) := by
  induction n with
  | zero =>
    intro x y _
    exact @Subsingleton.elim Unit _ x y
  | succ n ih =>
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        apply congrArg Sum.inl
        apply ih
        funext j
        simpa only [treeLeafCopyPath, Fin.snoc_castSucc] using congrFun h j.castSucc
      | inr y =>
        have hh := congrFun h (Fin.last n)
        simp only [treeLeafCopyPath, Fin.snoc_last] at hh
        cases hh
    | inr x =>
      cases y with
      | inl y =>
        have hh := congrFun h (Fin.last n)
        simp only [treeLeafCopyPath, Fin.snoc_last] at hh
        cases hh
      | inr y =>
        apply congrArg Sum.inr
        apply ih
        funext j
        simpa only [treeLeafCopyPath, Fin.snoc_castSucc] using congrFun h j.castSucc

noncomputable def wordLeafSlot {I : Type*} (role : I → CopyScheduleRole)
    (i : I) (hi : role i = .word) (n : ℕ) : TreeLeafIndex n ↪ CopyScheduleAtoms role n where
  toFun t := ⟨copySchedulePath n (treeLeafCopyPath n t) i,
    copyScheduleSurvives_path role i hi n _⟩
  inj' := by
    intro x y h
    apply treeLeafCopyPath_injective n
    exact congrArg Prod.fst (copySchedulePath_injective n
      (a₁ := (treeLeafCopyPath n x, i)) (a₂ := (treeLeafCopyPath n y, i))
      (congrArg Subtype.val h))

theorem wordLeafSlot_origin {I : Type*} (role : I → CopyScheduleRole)
    (i : I) (hi : role i = .word) (n : ℕ) (t : TreeLeafIndex n) :
    copyScheduleOrigin n (wordLeafSlot role i hi n t).val = i :=
  copyScheduleOrigin_path n _ i

theorem wordLeafSlot_role {I : Type*} (role : I → CopyScheduleRole)
    (i : I) (hi : role i = .word) (n : ℕ) (t : TreeLeafIndex n) :
    copyScheduleRole role n (wordLeafSlot role i hi n t).val = .word :=
  copyScheduleRole_path role i hi n _

theorem wordLeafSlot_left {I : Type*} (role : I → CopyScheduleRole)
    (i : I) (hi : role i = .word) (n : ℕ) (t : TreeLeafIndex n) :
    (wordLeafSlot role i hi (n + 1) (.inl t)).val =
      .inl (true, (wordLeafSlot role i hi n t).val) := by
  exact copySchedulePath_snoc _ _ _

theorem wordLeafSlot_right {I : Type*} (role : I → CopyScheduleRole)
    (i : I) (hi : role i = .word) (n : ℕ) (t : TreeLeafIndex n) :
    (wordLeafSlot role i hi (n + 1) (.inr t)).val =
      .inl (false, (wordLeafSlot role i hi n t).val) := by
  exact copySchedulePath_snoc _ _ _


theorem reverseCopyLabelMap_wordLeaf {I A : Type*} (role : I → CopyScheduleRole)
    (i : I) (hi : role i = .word) (n : ℕ) (b : Bool) (p : A)
    (x : CopyScheduleAtoms role (n + 1) → A) (t : TreeLeafIndex n) :
    reverseCopyLabelMap role n b p x (wordLeafSlot role i hi n t) =
      x (wordLeafSlot role i hi (n + 1) (if b then .inl t else .inr t)) := by
  have hc : (copyScheduleRole role n (wordLeafSlot role i hi n t).val).copiedAt n = true := by
    rw [wordLeafSlot_role]
    rfl
  rw [reverseCopyLabelMap, dite_eq_left hc]
  congr 1
  apply Subtype.ext
  cases b
  · exact (wordLeafSlot_right role i hi n t).symm
  · exact (wordLeafSlot_left role i hi n t).symm

abbrev WordLeafOutside {I : Type*} (role : I → CopyScheduleRole)
    (i : I) (hi : role i = .word) (n : ℕ) :=
  {v : CopyScheduleAtoms role n // v ∉ Set.range (wordLeafSlot role i hi n)}

noncomputable def wordLeafPartition {I : Type*} (role : I → CopyScheduleRole)
    (i : I) (hi : role i = .word) (n : ℕ) :
    TreeLeafIndex n ⊕ WordLeafOutside role i hi n ≃ CopyScheduleAtoms role n :=
  (Equiv.sumCongr (Equiv.ofInjective _ (wordLeafSlot role i hi n).injective)
    (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range (wordLeafSlot role i hi n)))

theorem wordLeafPartition_leaf {I : Type*} (role : I → CopyScheduleRole)
    (i : I) (hi : role i = .word) (n : ℕ) (t : TreeLeafIndex n) :
    wordLeafPartition role i hi n (.inl t) = wordLeafSlot role i hi n t := rfl

theorem wordLeafPartition_outside {I : Type*} (role : I → CopyScheduleRole)
    (i : I) (hi : role i = .word) (n : ℕ) (v : WordLeafOutside role i hi n) :
    wordLeafPartition role i hi n (.inr v) = v.val := rfl

noncomputable def wordLeafAssignment {I A : Type*} (role : I → CopyScheduleRole)
    (i : I) (hi : role i = .word) (n : ℕ)
    (y : WordLeafOutside role i hi n → A) (x : TreeLeafIndex n → A) :
    CopyScheduleAtoms role n → A :=
  fun v => Sum.elim x y ((wordLeafPartition role i hi n).symm v)

@[simp] theorem wordLeafAssignment_leaf {I A : Type*} (role : I → CopyScheduleRole)
    (i : I) (hi : role i = .word) (n : ℕ)
    (y : WordLeafOutside role i hi n → A) (x : TreeLeafIndex n → A) (t : TreeLeafIndex n) :
    wordLeafAssignment role i hi n y x (wordLeafSlot role i hi n t) = x t := by
  change Sum.elim x y ((wordLeafPartition role i hi n).symm
    (wordLeafPartition role i hi n (.inl t))) = _
  rw [Equiv.symm_apply_apply]
  rfl

@[simp] theorem wordLeafAssignment_outside {I A : Type*} (role : I → CopyScheduleRole)
    (i : I) (hi : role i = .word) (n : ℕ)
    (y : WordLeafOutside role i hi n → A) (x : TreeLeafIndex n → A)
    (v : WordLeafOutside role i hi n) : wordLeafAssignment role i hi n y x v.val = y v := by
  change Sum.elim x y ((wordLeafPartition role i hi n).symm
    (wordLeafPartition role i hi n (.inr v))) = _
  rw [Equiv.symm_apply_apply]
  rfl

noncomputable def wordLeafAssignmentEquiv {I A : Type*} (role : I → CopyScheduleRole)
    (i : I) (hi : role i = .word) (n : ℕ) :
    ((WordLeafOutside role i hi n → A) × (TreeLeafIndex n → A)) ≃
      (CopyScheduleAtoms role n → A) where
  toFun z := wordLeafAssignment role i hi n z.1 z.2
  invFun q := (fun v => q v.val, fun t => q (wordLeafSlot role i hi n t))
  left_inv z := by
    apply Prod.ext <;> funext v <;> simp
  right_inv q := by
    funext v
    obtain ⟨z, rfl⟩ := (wordLeafPartition role i hi n).surjective v
    cases z with
    | inl t => exact wordLeafAssignment_leaf role i hi n _ _ t
    | inr v => exact wordLeafAssignment_outside role i hi n _ _ v

theorem scheduledPrimePrior_wordLeaf {I A : Type*} [Fintype I]
    (role : I → CopyScheduleRole) (i : I) (hi : role i = .word) (n : ℕ)
    (μ : I → A → ℝ) (y : WordLeafOutside role i hi n → A) (x : TreeLeafIndex n → A) :
    scheduledPrimePrior role n μ (wordLeafAssignment role i hi n y x) =
      (∏ v : WordLeafOutside role i hi n, μ (copyScheduleOrigin n v.val.val) (y v)) *
        ∏ t, μ i (x t) := by
  unfold scheduledPrimePrior
  rw [← (wordLeafPartition role i hi n).prod_comp]
  rw [Fintype.prod_sum_type]
  simp only [wordLeafPartition_leaf, wordLeafPartition_outside,
    wordLeafAssignment_leaf, wordLeafAssignment_outside, wordLeafSlot_origin]
  exact mul_comm _ _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledWordLeafPrior.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

theorem scheduled_wordLeaf_sum {I A : Type*} [Fintype I] [Fintype A]
    (role : I → CopyScheduleRole) (i : I) (hi : role i = .word) (n : ℕ)
    (μ : I → A → ℝ) (F : (CopyScheduleAtoms role n → A) → ℝ) :
    (∑ q, scheduledPrimePrior role n μ q * F q) =
      ∑ y : WordLeafOutside role i hi n → A,
        (∏ v : WordLeafOutside role i hi n, μ (copyScheduleOrigin n v.val.val) (y v)) *
          ∑ x : TreeLeafIndex n → A, (∏ t, μ i (x t)) *
            F (wordLeafAssignment role i hi n y x) := by
  rw [← (wordLeafAssignmentEquiv (A := A) role i hi n).sum_comp
    (fun q => scheduledPrimePrior role n μ q * F q)]
  simp only [Fintype.sum_prod_type, wordLeafAssignmentEquiv]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  change scheduledPrimePrior role n μ (wordLeafAssignment role i hi n y x) *
    F (wordLeafAssignment role i hi n y x) = _
  rw [scheduledPrimePrior_wordLeaf]
  ring


theorem scheduled_wordLeaf_sum_le {I A D : Type*}
    [Fintype I] [Fintype A] [Fintype D]
    (role : I → CopyScheduleRole) (i : I) (hi : role i = .word) (n : ℕ)
    (μ : I → A → ℝ) (hμ : ∀ j a, 0 ≤ μ j a) (hmass : ∀ j, ∑ a, μ j a = 1)
    (F : D → (CopyScheduleAtoms role n → A) → ℝ) (B : ℝ)
    (hsection : ∀ y : WordLeafOutside role i hi n → A,
      (∑ d, ∑ x : TreeLeafIndex n → A, (∏ t, μ i (x t)) *
        F d (wordLeafAssignment role i hi n y x)) ≤ B) :
    (∑ d, ∑ q, scheduledPrimePrior role n μ q * F d q) ≤ B := by
  have hm : (∑ y : WordLeafOutside role i hi n → A,
      ∏ v : WordLeafOutside role i hi n, μ (copyScheduleOrigin n v.val.val) (y v)) = 1 := by
    rw [← Fintype.prod_sum]
    simp only [hmass, Finset.prod_const_one]
  simp_rw [scheduled_wordLeaf_sum role i hi n μ]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  calc
    _ ≤ ∑ y : WordLeafOutside role i hi n → A,
        (∏ v : WordLeafOutside role i hi n, μ (copyScheduleOrigin n v.val.val) (y v)) * B := by
      apply Finset.sum_le_sum
      intro y _
      exact mul_le_mul_of_nonneg_left (hsection y)
        (Finset.prod_nonneg (fun v _ => hμ _ _))
    _ = B := by rw [← Finset.sum_mul, hm, one_mul]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScheduledWordLeafProducts.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

noncomputable def wordLeafHSlot {I : Type*} (role : I → CopyScheduleRole)
    (i : I) (hi : role i = .word) (n : ℕ) : TreeLeafIndex n ↪ CopyScheduleH role n where
  toFun t := ⟨(wordLeafSlot role i hi n t).val, (wordLeafSlot role i hi n t).property, by
    rw [wordLeafSlot_role]
    rfl⟩
  inj' := by
    intro a b h
    apply (wordLeafSlot role i hi n).injective
    have hv : (wordLeafSlot role i hi n a).val = (wordLeafSlot role i hi n b).val :=
      congrArg (fun z : CopyScheduleH role n => z.val) h
    exact Subtype.ext hv

abbrev WordLeafHOutside {I : Type*} (role : I → CopyScheduleRole)
    (i : I) (hi : role i = .word) (n : ℕ) :=
  {h : CopyScheduleH role n // h ∉ Set.range (wordLeafHSlot role i hi n)}

noncomputable def wordLeafHPartition {I : Type*} (role : I → CopyScheduleRole)
    (i : I) (hi : role i = .word) (n : ℕ) :
    TreeLeafIndex n ⊕ WordLeafHOutside role i hi n ≃ CopyScheduleH role n :=
  (Equiv.sumCongr (Equiv.ofInjective _ (wordLeafHSlot role i hi n).injective)
    (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range (wordLeafHSlot role i hi n)))

theorem copied_wordLeafHSlot {I : Type*} (role : I → CopyScheduleRole)
    (i : I) (hi : role i = .word) (n : ℕ) (b : Bool) (t : TreeLeafIndex n) :
    (⟨.inl (b, (wordLeafHSlot role i hi n t).val),
      (wordLeafHSlot role i hi n t).property⟩ : CopyScheduleAtoms role (n + 1)) =
      wordLeafSlot role i hi (n + 1) (if b then .inl t else .inr t) := by
  apply Subtype.ext
  cases b
  · exact (wordLeafSlot_right role i hi n t).symm
  · exact (wordLeafSlot_left role i hi n t).symm


noncomputable def copiedWordLeafOutside {I : Type*} (role : I → CopyScheduleRole)
    (i : I) (hi : role i = .word) (n : ℕ) (b : Bool)
    (h : WordLeafHOutside role i hi n) : WordLeafOutside role i hi (n + 1) :=
  ⟨⟨.inl (b, h.val.val), h.val.property⟩, by
    rintro ⟨t, ht⟩
    apply h.property
    cases t with
    | inl t =>
      have he : Sum.inl (true, (wordLeafSlot role i hi n t).val) =
          (Sum.inl (b, h.val.val) : CopyScheduleVertex I (n + 1)) :=
        (wordLeafSlot_left role i hi n t).symm.trans (congrArg Subtype.val ht)
      exact ⟨t, Subtype.ext (congrArg Prod.snd (Sum.inl.inj he))⟩
    | inr t =>
      have he : Sum.inl (false, (wordLeafSlot role i hi n t).val) =
          (Sum.inl (b, h.val.val) : CopyScheduleVertex I (n + 1)) :=
        (wordLeafSlot_right role i hi n t).symm.trans (congrArg Subtype.val ht)
      exact ⟨t, Subtype.ext (congrArg Prod.snd (Sum.inl.inj he))⟩⟩


theorem wordLeaf_H_product {I M : Type*} [Fintype I] [CommMonoid M]
    (role : I → CopyScheduleRole) (i : I) (hi : role i = .word) (n : ℕ) (b : Bool)
    (y : WordLeafOutside role i hi (n + 1) → M) (x : TreeLeafIndex (n + 1) → M) :
    (∏ h : CopyScheduleH role n,
      wordLeafAssignment role i hi (n + 1) y x ⟨.inl (b, h.val), h.property⟩) =
      (∏ h : WordLeafHOutside role i hi n, y (copiedWordLeafOutside role i hi n b h)) *
        ∏ t : TreeLeafIndex n, x (if b then .inl t else .inr t) := by
  rw [← (wordLeafHPartition role i hi n).prod_comp]
  rw [Fintype.prod_sum_type]
  have hleft :
      (∏ t : TreeLeafIndex n, wordLeafAssignment role i hi (n + 1) y x
        ⟨.inl (b, (wordLeafHPartition role i hi n (.inl t)).val),
          (wordLeafHPartition role i hi n (.inl t)).property⟩) =
        ∏ t : TreeLeafIndex n, x (if b then .inl t else .inr t) := by
    apply Finset.prod_congr rfl
    intro t _
    change wordLeafAssignment role i hi (n + 1) y x
      ⟨.inl (b, (wordLeafHSlot role i hi n t).val),
        (wordLeafHSlot role i hi n t).property⟩ = _
    rw [copied_wordLeafHSlot, wordLeafAssignment_leaf]
  have hright :
      (∏ h : WordLeafHOutside role i hi n, wordLeafAssignment role i hi (n + 1) y x
        ⟨.inl (b, (wordLeafHPartition role i hi n (.inr h)).val),
          (wordLeafHPartition role i hi n (.inr h)).property⟩) =
        ∏ h : WordLeafHOutside role i hi n, y (copiedWordLeafOutside role i hi n b h) := by
    apply Finset.prod_congr rfl
    intro h _
    exact wordLeafAssignment_outside role i hi (n + 1) y x
      (copiedWordLeafOutside role i hi n b h)
  rw [hleft, hright, mul_comm]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SelectedWordReversal.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem reverseCopyLabelMap_wordOutside_independent {I A : Type*}
    (role : I → CopyScheduleRole) (i : I) (hi : role i = .word) (n : ℕ) (b : Bool) (P : A)
    (y : WordLeafOutside role i hi (n + 1) → A)
    (x x' : TreeLeafIndex (n + 1) → A) (v : WordLeafOutside role i hi n) :
    reverseCopyLabelMap role n b P (wordLeafAssignment role i hi (n + 1) y x) v.val =
      reverseCopyLabelMap role n b P (wordLeafAssignment role i hi (n + 1) y x') v.val := by
  by_cases hc : (copyScheduleRole role n v.val.val).copiedAt n = true
  · let h : CopyScheduleH role n := ⟨v.val.val, v.val.property, hc⟩
    have hh : h ∉ Set.range (wordLeafHSlot role i hi n) := by
      rintro ⟨t, ht⟩
      apply v.property
      exact ⟨t, Subtype.ext (congrArg (fun h : CopyScheduleH role n => h.val) ht)⟩
    let z := copiedWordLeafOutside role i hi n b ⟨h, hh⟩
    rw [reverseCopyLabelMap, dite_eq_left hc, reverseCopyLabelMap, dite_eq_left hc]
    exact (wordLeafAssignment_outside role i hi (n + 1) y x z).trans
      (wordLeafAssignment_outside role i hi (n + 1) y x' z).symm
  · by_cases he : (copyScheduleRole role n v.val.val).erasedAt n = true
    · rw [reverseCopyLabelMap, dite_eq_right hc, dite_eq_left he,
        reverseCopyLabelMap, dite_eq_right hc, dite_eq_left he]
    · let z : WordLeafOutside role i hi (n + 1) :=
        ⟨⟨.inr v.val.val, v.val.property, Bool.eq_false_iff.mpr hc, Bool.eq_false_iff.mpr he⟩, by
          rintro ⟨t, ht⟩
          have hv := congrArg (fun a : CopyScheduleAtoms role (n + 1) => a.val) ht
          cases t with
          | inl t => rw [wordLeafSlot_left] at hv; cases hv
          | inr t => rw [wordLeafSlot_right] at hv; cases hv⟩
      rw [reverseCopyLabelMap, dite_eq_right hc, dite_eq_right he,
        reverseCopyLabelMap, dite_eq_right hc, dite_eq_right he]
      exact (wordLeafAssignment_outside role i hi (n + 1) y x z).trans
        (wordLeafAssignment_outside role i hi (n + 1) y x' z).symm

noncomputable def reversedWordOutside {I : Type*} (role : I → CopyScheduleRole)
    (i : I) (hi : role i = .word) (n : ℕ) (b : Bool) (P : ℕ)
    (y : WordLeafOutside role i hi (n + 1) → ℕ) : WordLeafOutside role i hi n → ℕ :=
  fun v => reverseCopyLabelMap role n b P
    (wordLeafAssignment role i hi (n + 1) y (fun _ => 1)) v.val


theorem reverseCopyLabelMap_wordLeaf_assignment {I : Type*}
    (role : I → CopyScheduleRole) (i : I) (hi : role i = .word) (n : ℕ) (b : Bool) (P : ℕ)
    (y : WordLeafOutside role i hi (n + 1) → ℕ) (x : TreeLeafIndex (n + 1) → ℕ) :
    reverseCopyLabelMap role n b P (wordLeafAssignment role i hi (n + 1) y x) =
      wordLeafAssignment role i hi n (reversedWordOutside role i hi n b P y)
        (fun t => x (if b then .inl t else .inr t)) := by
  funext v
  obtain ⟨z, rfl⟩ := (wordLeafPartition role i hi n).surjective v
  cases z with
  | inl t =>
    rw [wordLeafPartition_leaf, reverseCopyLabelMap_wordLeaf,
      wordLeafAssignment_leaf, wordLeafAssignment_leaf]
  | inr v =>
    rw [wordLeafPartition_outside, wordLeafAssignment_outside]
    exact reverseCopyLabelMap_wordOutside_independent role i hi n b P y x (fun _ => 1) v

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/ScaledWordLeaves.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

noncomputable def wordLeafScale {I A : Type*} [Mul A]
    (role : I → CopyScheduleRole) (i : I) (hi : role i = .word) (n : ℕ)
    (base : CopyScheduleAtoms role n → A) (x : TreeLeafIndex n → A) :
    CopyScheduleAtoms role n → A :=
  wordLeafAssignment role i hi n (fun v => base v.val)
    (fun t => base (wordLeafSlot role i hi n t) * x t)

theorem wordLeaf_reconstruct {I A : Type*}
    (role : I → CopyScheduleRole) (i : I) (hi : role i = .word) (n : ℕ)
    (base : CopyScheduleAtoms role n → A) :
    wordLeafAssignment role i hi n (fun v => base v.val)
      (fun t => base (wordLeafSlot role i hi n t)) = base := by
  funext v
  obtain ⟨v, rfl⟩ := (wordLeafPartition role i hi n).surjective v
  cases v with
  | inl t => exact wordLeafAssignment_leaf role i hi n _ _ t
  | inr v => exact wordLeafAssignment_outside role i hi n _ _ v

theorem wordLeafScale_leaf {I A : Type*} [Mul A]
    (role : I → CopyScheduleRole) (i : I) (hi : role i = .word) (n : ℕ)
    (base : CopyScheduleAtoms role n → A) (x : TreeLeafIndex n → A) (t : TreeLeafIndex n) :
    wordLeafScale role i hi n base x (wordLeafSlot role i hi n t) =
      base (wordLeafSlot role i hi n t) * x t :=
  wordLeafAssignment_leaf role i hi n _ _ t

theorem wordLeafScale_outside {I A : Type*} [Mul A]
    (role : I → CopyScheduleRole) (i : I) (hi : role i = .word) (n : ℕ)
    (base : CopyScheduleAtoms role n → A) (x : TreeLeafIndex n → A)
    (v : WordLeafOutside role i hi n) :
    wordLeafScale role i hi n base x v.val = base v.val :=
  wordLeafAssignment_outside role i hi n _ _ v

theorem reverseCopyLabelMap_wordLeafScale {I A : Type*} [Mul A]
    (role : I → CopyScheduleRole) (i : I) (hi : role i = .word) (n : ℕ)
    (b : Bool) (P : A) (base : CopyScheduleAtoms role (n + 1) → A)
    (x : TreeLeafIndex (n + 1) → A) :
    reverseCopyLabelMap role n b P (wordLeafScale role i hi (n + 1) base x) =
      wordLeafScale role i hi n (reverseCopyLabelMap role n b P base)
        (fun t => x (if b then .inl t else .inr t)) := by
  funext v
  obtain ⟨v, rfl⟩ := (wordLeafPartition role i hi n).surjective v
  cases v with
  | inl t =>
    rw [wordLeafPartition_leaf, reverseCopyLabelMap_wordLeaf, wordLeafScale_leaf,
      wordLeafScale_leaf, reverseCopyLabelMap_wordLeaf]
  | inr v =>
    rw [wordLeafPartition_outside, wordLeafScale_outside]
    unfold wordLeafScale
    rw [reverseCopyLabelMap_wordOutside_independent role i hi n b P
      (fun v => base v.val) _ (fun t => base (wordLeafSlot role i hi (n + 1) t)) v,
      wordLeaf_reconstruct]

def descendLeafValues {A : Type*} : (h n : ℕ) → (Fin h → Bool) →
    (TreeLeafIndex (n + h) → A) → TreeLeafIndex n → A
  | 0, _, _, x => x
  | h + 1, n, path, x => descendLeafValues h n (Fin.tail path)
      (fun t => x (if path 0 then .inl t else .inr t))

theorem descendAtomValues_wordLeafScale {I A : Type*} [Mul A]
    (role : I → CopyScheduleRole) (i : I) (hi : role i = .word)
    (h n d : ℕ) (path : Fin h → Bool) (p : ℕ → A)
    (base : CopyScheduleAtoms role (n + h) → A) (x : TreeLeafIndex (n + h) → A) :
    descendAtomValues role h n d path p (wordLeafScale role i hi (n + h) base x) =
      wordLeafScale role i hi n (descendAtomValues role h n d path p base)
        (descendLeafValues h n path x) := by
  induction h generalizing d with
  | zero => rfl
  | succ h ih =>
    change descendAtomValues role h n (d + 1) (Fin.tail path) p
      (reverseCopyLabelMap role (n + h) (path 0) (p d)
        (wordLeafScale role i hi (n + h + 1) base x)) = _
    rw [reverseCopyLabelMap_wordLeafScale, ih]
    rfl

theorem wordLeafScale_H_product {I A : Type*} [Fintype I] [CommMonoid A]
    (role : I → CopyScheduleRole) (i : I) (hi : role i = .word) (n : ℕ) (b : Bool)
    (base : CopyScheduleAtoms role (n + 1) → A) (x : TreeLeafIndex (n + 1) → A) :
    (∏ h : CopyScheduleH role n,
      wordLeafScale role i hi (n + 1) base x ⟨.inl (b, h.val), h.property⟩) =
      (∏ h : CopyScheduleH role n, base ⟨.inl (b, h.val), h.property⟩) *
        ∏ t : TreeLeafIndex n, x (if b then .inl t else .inr t) := by
  have hbase := wordLeaf_H_product role i hi n b
    (fun v => base v.val) (fun t => base (wordLeafSlot role i hi (n + 1) t))
  rw [wordLeaf_reconstruct] at hbase
  unfold wordLeafScale
  rw [wordLeaf_H_product, Finset.prod_mul_distrib, hbase]
  simp only [mul_assoc]


theorem descendAtomValues_H_product {I A : Type*} [Fintype I] [CommMonoid A]
    (role : I → CopyScheduleRole) (i : I) (hi : role i = .word)
    (h n d : ℕ) (path : Fin h → Bool) (p : ℕ → A) (b : Bool)
    (base : CopyScheduleAtoms role (n + 1 + h) → A)
    (x : TreeLeafIndex (n + 1 + h) → A) :
    (∏ a : CopyScheduleH role n,
      descendAtomValues role h (n + 1) d path p
        (wordLeafScale role i hi (n + 1 + h) base x) ⟨.inl (b, a.val), a.property⟩) =
      (∏ a : CopyScheduleH role n,
        descendAtomValues role h (n + 1) d path p base ⟨.inl (b, a.val), a.property⟩) *
          ∏ t : TreeLeafIndex n, descendLeafValues h (n + 1) path x
            (if b then .inl t else .inr t) := by
  rw [descendAtomValues_wordLeafScale]
  exact wordLeafScale_H_product role i hi n b _ _

end Ostmann

end OAI

end
