import Conjectures.Goldbach.PcSphericalMeanSquare.BaseChenProgressionsNThirtieth3
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseChenProgressionsNThirtieth1
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseChenProgressionsNThirtieth2

namespace SphMS
/-!
# Jurkat–Richert Iterated Error Integrals `fHat`

Formalizes the recursive finite-support construction `fHat n s`, nonnegativity, compact support
(`s ≥ n + 2 → fHat n s = 0`), continuity and antitonicity on `[1, ∞)`, tail-integral
representations, and Lyapunov comparison bounds against `h_bjs`.
-/

namespace BuchstabSwitching

open MeasureTheory intervalIntegral Set Filter
open scoped Topology

section JurkatRichertFHat

/-- Jurkat–Richert iterated error integrals `fHat n s`:
- `fHat 0 s = 0`
- `fHat 1 s = (3 - s) / s` on `[1, 3]` and `0` otherwise
- `fHat (n + 2) s` (for `s ≥ 1`): `(1 / s) ∫_{max 2 s}^{n + 4} fHat (n + 1) (t - 1) dt` when
  `n + 2` is even, and `(1 / s) ∫_{max 3 s}^{n + 4} fHat (n + 1) (t - 1) dt` when `n + 2` is odd.
Notice that `fHat n s = 0` for all `s ≥ n + 2` (`n ≥ 1`), so the improper tail integral `∫_s^∞`
reduces exactly to a finite `intervalIntegral`. -/
noncomputable def fHat : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, s => if s < 1 then 0 else if s ≤ 3 then (3 - s) / s else 0
  | n + 2, s =>
    if s < 1 then 0
    else if (n + 2) % 2 = 0 then
      (1 / s) * ∫ t in (max 2 s)..((n : ℝ) + 4), fHat (n + 1) (t - 1)
    else
      (1 / s) * ∫ t in (max 3 s)..((n : ℝ) + 4), fHat (n + 1) (t - 1)

@[simp]
theorem fHat_zero (s : ℝ) : fHat 0 s = 0 := rfl

theorem fHat_one_of_Icc {s : ℝ} (hs1 : 1 ≤ s) (hs3 : s ≤ 3) :
    fHat 1 s = (3 - s) / s := by
  have hnot : ¬ s < 1 := not_lt.mpr hs1
  simp [fHat, hnot, hs3]

theorem fHat_one_of_ge_three {s : ℝ} (hs3 : 3 ≤ s) : fHat 1 s = 0 := by
  rcases eq_or_lt_of_le hs3 with rfl | hlt
  · rw [fHat_one_of_Icc (by norm_num) (le_refl 3)]
    norm_num
  · have hnot1 : ¬ s < 1 := by linarith
    have hnot3 : ¬ s ≤ 3 := not_le.mpr hlt
    simp [fHat, hnot1, hnot3]

theorem fHat_support : ∀ (n : ℕ), 1 ≤ n → ∀ {s : ℝ}, (n : ℝ) + 2 ≤ s → fHat n s = 0 := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n with _ | m
    · intro s hs
      exact fHat_one_of_ge_three (by norm_num at hs ⊢; exact hs)
    · intro s hs
      have hs4 : (m : ℝ) + 4 ≤ s := by push_cast at hs; linarith
      have hs1 : ¬ s < 1 := by linarith
      have hm1 : 1 ≤ m + 1 := by omega
      have hzero : ∀ t, (m : ℝ) + 4 ≤ t → fHat (m + 1) (t - 1) = 0 := fun t ht =>
        ih hm1 (by push_cast; linarith)
      simp only [fHat, hs1, ↓reduceIte]
      split_ifs with hev
      · have hmax : max 2 s = s := max_eq_right (by linarith)
        rw [hmax]
        have hEq : EqOn (fun t => fHat (m + 1) (t - 1)) (fun _ => 0) (uIcc s ((m : ℝ) + 4)) := by
          intro t ht
          rw [uIcc_of_ge hs4] at ht
          exact hzero t ht.1
        rw [integral_congr hEq, intervalIntegral.integral_zero, mul_zero]
      · have hmax : max 3 s = s := max_eq_right (by linarith)
        rw [hmax]
        have hEq : EqOn (fun t => fHat (m + 1) (t - 1)) (fun _ => 0) (uIcc s ((m : ℝ) + 4)) := by
          intro t ht
          rw [uIcc_of_ge hs4] at ht
          exact hzero t ht.1
        rw [integral_congr hEq, intervalIntegral.integral_zero, mul_zero]

theorem fHat_nonneg : ∀ (n : ℕ) (s : ℝ), 0 ≤ fHat n s := by
  intro n
  induction n with
  | zero => intro s; simp
  | succ n ih =>
    rcases n with _ | m
    · intro s
      unfold fHat
      split_ifs with h1 h3
      · exact le_refl 0
      · exact div_nonneg (by linarith) (by linarith)
      · exact le_refl 0
    · intro s
      by_cases hs1 : s < 1
      · simp [fHat, hs1]
      · have hs1' : 1 ≤ s := le_of_not_gt hs1
        have hs_pos : 0 ≤ 1 / s := by positivity
        by_cases hs4 : (m : ℝ) + 4 ≤ s
        · rw [fHat_support (m + 2) (by omega) (by push_cast; linarith)]
        · have hs4' : s ≤ (m : ℝ) + 4 := (not_le.mp hs4).le
          simp only [fHat, hs1, ↓reduceIte]
          split_ifs with hev
          · refine mul_nonneg hs_pos ?_
            refine intervalIntegral.integral_nonneg (max_le (by linarith) hs4') ?_
            intro t _; exact ih (t - 1)
          · refine mul_nonneg hs_pos ?_
            refine intervalIntegral.integral_nonneg (max_le (by linarith) hs4') ?_
            intro t _; exact ih (t - 1)

theorem fHat_continuousOn_and_antitone :
    ∀ (n : ℕ), 1 ≤ n →
      ContinuousOn (fHat n) (Set.Ici 1) ∧ AntitoneOn (fHat n) (Set.Ici 1) := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n with _ | m
    · constructor
      · let g1 : ℝ → ℝ := fun s => (3 - s) / s
        have h13 : ContinuousOn (fHat 1) (Set.Icc 1 3) := by
          have hg : ContinuousOn g1 (Set.Icc 1 3) :=
            (continuousOn_const.sub continuousOn_id).div continuousOn_id fun s hs => by linarith [hs.1]
          exact hg.congr fun s hs => fHat_one_of_Icc hs.1 hs.2
        have h3inf : ContinuousOn (fHat 1) (Set.Ici 3) :=
          continuousOn_const.congr fun s hs => fHat_one_of_ge_three (Set.mem_Ici.mp hs)
        have hcov : Set.Ici (1 : ℝ) = Set.Icc 1 3 ∪ Set.Ici 3 := by
          ext s; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc]
          constructor
          · intro hs1
            rcases le_or_gt s 3 with hs3 | hs3
            · exact Or.inl ⟨hs1, hs3⟩
            · exact Or.inr hs3.le
          · rintro (⟨hs1, _⟩ | hs3)
            · exact hs1
            · linarith
        rw [hcov]
        exact h13.union_of_isClosed h3inf isClosed_Icc isClosed_Ici
      · intro a ha b hb hab
        have ha1 : 1 ≤ a := Set.mem_Ici.mp ha
        have hb1 : 1 ≤ b := Set.mem_Ici.mp hb
        by_cases ha3 : a ≤ 3
        · rw [fHat_one_of_Icc ha1 ha3]
          by_cases hb3 : b ≤ 3
          · rw [fHat_one_of_Icc hb1 hb3]
            have ha0 : 0 < a := by linarith
            have hb0 : 0 < b := by linarith
            rw [div_le_div_iff₀ hb0 ha0]
            nlinarith
          · rw [fHat_one_of_ge_three (le_of_not_ge hb3)]
            exact div_nonneg (by linarith) (by linarith)
        · rw [fHat_one_of_ge_three (le_of_not_ge ha3), fHat_one_of_ge_three (by linarith)]
    · have ih' := @ih (by omega)
      have hcont_prev : ContinuousOn (fun t => fHat (m + 1) (t - 1)) (Set.Ici 2) := by
        refine ih'.1.comp (continuousOn_id.sub continuousOn_const) fun t ht => ?_
        simp only [Set.mem_Ici] at ht ⊢; linarith
      have hint_prev : ∀ a b : ℝ, 2 ≤ a → 2 ≤ b →
          IntervalIntegrable (fun t => fHat (m + 1) (t - 1)) volume a b := by
        intro a b ha hb
        refine ContinuousOn.intervalIntegrable ?_
        refine hcont_prev.mono fun t ht => ?_
        rw [Set.mem_uIcc] at ht
        rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [Set.mem_Ici] <;> linarith
      have hprim_cont : ContinuousOn (fun u => ∫ t in u..((m : ℝ) + 4), fHat (m + 1) (t - 1))
          (Set.Ici 2) := by
        intro u hu
        have hu2 : 2 ≤ u := Set.mem_Ici.mp hu
        let M : ℝ := max (u + 1) ((m : ℝ) + 4)
        have h2M : 2 ≤ M := le_trans (by linarith) (le_max_left (u + 1) ((m : ℝ) + 4))
        have hIcc : ContinuousOn (fun v => ∫ t in (2 : ℝ)..v, fHat (m + 1) (t - 1)) (Set.Icc 2 M) := by
          simpa [uIcc_of_le h2M] using
            intervalIntegral.continuousOn_primitive_interval' (hint_prev 2 M (le_refl 2) h2M) left_mem_uIcc
        have hEq : EqOn (fun v => ∫ t in v..((m : ℝ) + 4), fHat (m + 1) (t - 1))
            (fun v => (∫ t in (2 : ℝ)..((m : ℝ) + 4), fHat (m + 1) (t - 1)) -
              ∫ t in (2 : ℝ)..v, fHat (m + 1) (t - 1)) (Set.Icc 2 M) := by
          intro v hv
          have hadd := integral_add_adjacent_intervals
            (hint_prev 2 v (le_refl 2) hv.1)
            (hint_prev v ((m : ℝ) + 4) hv.1 (by linarith))
          linarith
        have hcont_Icc : ContinuousOn (fun v => ∫ t in v..((m : ℝ) + 4), fHat (m + 1) (t - 1))
            (Set.Icc 2 M) := (continuousOn_const.sub hIcc).congr hEq
        have hu_lt_M : u < M := lt_of_lt_of_le (by linarith) (le_max_left (u + 1) ((m : ℝ) + 4))
        have hnhds : Set.Icc (2 : ℝ) M ∈ 𝓝[Set.Ici 2] u := by
          rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
          refine ⟨Set.Iio M, Iio_mem_nhds hu_lt_M, ?_⟩
          intro x ⟨hxM, hx2⟩
          exact ⟨hx2, hxM.le⟩
        exact (hcont_Icc u ⟨hu2, hu_lt_M.le⟩).mono_of_mem_nhdsWithin hnhds
      constructor
      · by_cases hev : (m + 2) % 2 = 0
        · let f2 : ℝ → ℝ := fun s => (1 / s) * ∫ t in (max 2 s)..((m : ℝ) + 4), fHat (m + 1) (t - 1)
          have hf2 : ContinuousOn f2 (Set.Ici 1) :=
            ((continuousOn_const (c := (1 : ℝ))).div continuousOn_id fun s hs => by
                show s ≠ 0; linarith [Set.mem_Ici.mp hs]).mul
              (hprim_cont.comp ((continuous_const.max continuous_id).continuousOn) fun s _ => by
                show max (2 : ℝ) s ∈ Set.Ici 2; exact le_max_left 2 s)
          refine hf2.congr (fun s hs => ?_)
          have hnot : ¬ s < 1 := not_lt.mpr (Set.mem_Ici.mp hs)
          dsimp only [f2]
          conv_lhs => rw [fHat]
          split_ifs
          rfl
        · let f3 : ℝ → ℝ := fun s => (1 / s) * ∫ t in (max 3 s)..((m : ℝ) + 4), fHat (m + 1) (t - 1)
          have hf3 : ContinuousOn f3 (Set.Ici 1) :=
            ((continuousOn_const (c := (1 : ℝ))).div continuousOn_id fun s hs => by
                show s ≠ 0; linarith [Set.mem_Ici.mp hs]).mul
              (hprim_cont.comp ((continuous_const.max continuous_id).continuousOn) fun s _ => by
                show max (3 : ℝ) s ∈ Set.Ici 2
                simp only [Set.mem_Ici]; linarith [le_max_left (3 : ℝ) s])
          refine hf3.congr (fun s hs => ?_)
          have hnot : ¬ s < 1 := not_lt.mpr (Set.mem_Ici.mp hs)
          dsimp only [f3]
          conv_lhs => rw [fHat]
          split_ifs
          rfl
      · intro a ha b hb hab
        have ha1 : 1 ≤ a := Set.mem_Ici.mp ha
        have hb1 : 1 ≤ b := Set.mem_Ici.mp hb
        have ha_not : ¬ a < 1 := not_lt.mpr ha1
        have hb_not : ¬ b < 1 := not_lt.mpr hb1
        have hanti_tail : ∀ u v, 2 ≤ u → u ≤ v →
            0 ≤ ∫ t in v..((m : ℝ) + 4), fHat (m + 1) (t - 1) ∧
            ∫ t in v..((m : ℝ) + 4), fHat (m + 1) (t - 1) ≤
              ∫ t in u..((m : ℝ) + 4), fHat (m + 1) (t - 1) := by
          intro u v hu huv
          have hzero : ∀ t, (m : ℝ) + 4 ≤ t → fHat (m + 1) (t - 1) = 0 := fun t ht =>
            fHat_support (m + 1) (by omega) (by push_cast; linarith)
          have hnonneg_v : 0 ≤ ∫ t in v..((m : ℝ) + 4), fHat (m + 1) (t - 1) := by
            by_cases hv4 : (m : ℝ) + 4 ≤ v
            · have hEq : EqOn (fun t => fHat (m + 1) (t - 1)) (fun _ => 0) (uIcc v ((m : ℝ) + 4)) := by
                intro t ht
                rw [uIcc_of_ge hv4] at ht
                exact hzero t ht.1
              rw [integral_congr hEq, intervalIntegral.integral_zero]
            · refine intervalIntegral.integral_nonneg (not_le.mp hv4).le ?_
              intro t _; exact fHat_nonneg (m + 1) (t - 1)
          have hdiff : (∫ t in u..((m : ℝ) + 4), fHat (m + 1) (t - 1)) -
              (∫ t in v..((m : ℝ) + 4), fHat (m + 1) (t - 1)) =
              ∫ t in u..v, fHat (m + 1) (t - 1) := by
            have hadd := integral_add_adjacent_intervals
              (hint_prev u v hu (by linarith))
              (hint_prev v ((m : ℝ) + 4) (by linarith) (by linarith))
            linarith
          have hnonneg_uv : 0 ≤ ∫ t in u..v, fHat (m + 1) (t - 1) := by
            refine intervalIntegral.integral_nonneg huv ?_
            intro t _; exact fHat_nonneg (m + 1) (t - 1)
          exact ⟨hnonneg_v, by linarith⟩
        simp only [fHat, ha_not, hb_not, ↓reduceIte]
        split_ifs with hev
        · obtain ⟨hnn, hle⟩ := hanti_tail (max 2 a) (max 2 b) (le_max_left _ _) (max_le_max (le_refl 2) hab)
          refine mul_le_mul ?_ hle hnn (by positivity)
          exact one_div_le_one_div_of_le (by linarith) hab
        · obtain ⟨hnn, hle⟩ := hanti_tail (max 3 a) (max 3 b) (by linarith [le_max_left (3 : ℝ) a])
            (max_le_max (le_refl 3) hab)
          refine mul_le_mul ?_ hle hnn (by positivity)
          exact one_div_le_one_div_of_le (by linarith) hab

theorem fHat_continuousOn (n : ℕ) (hn : 1 ≤ n) : ContinuousOn (fHat n) (Set.Ici 1) :=
  (fHat_continuousOn_and_antitone n hn).1

theorem fHat_antitone (n : ℕ) (hn : 1 ≤ n) : AntitoneOn (fHat n) (Set.Ici 1) :=
  (fHat_continuousOn_and_antitone n hn).2

/-- Tail-integral representation of `fHat (n + 1)` with arbitrary finite cutoff `M ≥ n + 3`. -/
theorem fHat_tail_integral (n : ℕ) (hn : 1 ≤ n) {s M : ℝ} (hM : (n : ℝ) + 3 ≤ M) :
    (Even (n + 1) → 2 ≤ s → fHat (n + 1) s = (1 / s) * ∫ t in s..M, fHat n (t - 1)) ∧
    (Odd (n + 1) → 3 ≤ s → fHat (n + 1) s = (1 / s) * ∫ t in s..M, fHat n (t - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm_eq : ∀ u, 2 ≤ u →
      ∫ t in u..((m : ℝ) + 4), fHat (m + 1) (t - 1) = ∫ t in u..M, fHat (m + 1) (t - 1) := by
    intro u hu
    have hcont : ContinuousOn (fun t => fHat (m + 1) (t - 1)) (Set.Ici 2) :=
      (fHat_continuousOn (m + 1) (by omega)).comp (continuousOn_id.sub continuousOn_const) fun t ht => by
        simp only [Set.mem_Ici] at ht ⊢; linarith
    have hi1 : IntervalIntegrable (fun t => fHat (m + 1) (t - 1)) volume u ((m : ℝ) + 4) :=
      (hcont.mono fun t ht => by
        rw [Set.mem_uIcc] at ht
        rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [Set.mem_Ici] <;> linarith).intervalIntegrable
    have hi2 : IntervalIntegrable (fun t => fHat (m + 1) (t - 1)) volume ((m : ℝ) + 4) M :=
      (hcont.mono fun t ht => by
        rw [Set.mem_uIcc] at ht
        rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [Set.mem_Ici] <;> linarith).intervalIntegrable
    have hzero : ∫ t in ((m : ℝ) + 4)..M, fHat (m + 1) (t - 1) = 0 := by
      have hEq : EqOn (fun t => fHat (m + 1) (t - 1)) (fun _ => 0) (uIcc ((m : ℝ) + 4) M) := by
        intro t ht
        rw [uIcc_of_le (by push_cast at hM; linarith)] at ht
        exact fHat_support (m + 1) (by omega) (by push_cast; linarith [ht.1])
      rw [integral_congr hEq, intervalIntegral.integral_zero]
    have hadd := integral_add_adjacent_intervals hi1 hi2
    linarith
  constructor
  · intro hev hs2
    have hnot : ¬ s < 1 := by linarith
    have hmod : (m + 2) % 2 = 0 := Nat.even_iff.mp (by simpa [Nat.add_assoc] using hev)
    simp only [fHat, hnot, ↓reduceIte, hmod, max_eq_right hs2]
    congr 1
    exact hm_eq s hs2
  · intro hodd hs3
    have hnot : ¬ s < 1 := by linarith
    have hmod : (m + 2) % 2 ≠ 0 := by
      intro h0
      exact Nat.not_even_iff_odd.mpr (by simpa [Nat.add_assoc] using hodd) (Nat.even_iff.mpr h0)
    simp only [fHat, hnot, ↓reduceIte, hmod, max_eq_right hs3]
    congr 1
    exact hm_eq s (by linarith)

/-- Base comparison of `fHat 1` with `h_bjs` on `[1, ∞)`. -/
theorem fHat_one_le_h_bjs {s : ℝ} (hs : 1 ≤ s) :
    fHat 1 s ≤ (2 * Real.exp 2) * h_bjs s := by
  by_cases hs3 : s ≤ 3
  · rw [fHat_one_of_Icc hs hs3]
    have hle : (3 - s) / s ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    by_cases hs2 : s ≤ 2
    · rw [h_bjs_of_le_two hs2]
      calc (3 - s) / s ≤ 2 := hle
        _ = (2 * Real.exp 2) * Real.exp (-2) := by
          rw [mul_assoc, ← Real.exp_add]
          norm_num
    · have hs2' : 2 ≤ s := le_of_not_ge hs2
      rw [h_bjs_of_two_to_three hs2' hs3]
      have hhalf : (3 - s) / s ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      have hexp : 1 / 2 ≤ (2 * Real.exp 2) * Real.exp (-s) := by
        have h1 : Real.exp (-1) ≤ Real.exp (2 - s) := Real.exp_le_exp.mpr (by linarith)
        have h2 : 1 / 4 ≤ Real.exp (-1) := by
          rw [Real.exp_neg, ← one_div]
          have : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
          exact one_div_le_one_div_of_le (Real.exp_pos 1) this
        calc (1 / 2 : ℝ) = 2 * (1 / 4) := by norm_num
          _ ≤ 2 * Real.exp (-1) := by linarith
          _ ≤ 2 * Real.exp (2 - s) := by linarith
          _ = (2 * Real.exp 2) * Real.exp (-s) := by
            rw [mul_assoc, ← Real.exp_add]; ring_nf
      exact hhalf.trans hexp
  · rw [fHat_one_of_ge_three (le_of_not_ge hs3)]
    exact mul_nonneg (by positivity) (h_bjs_nonneg s)

/-- Uniform Lyapunov comparison: `fHat n s ≤ 3 ^ (n - 1) * (2 * Real.exp 2) * h_bjs s`
for all `n ≥ 1` and `s ≥ 1`. -/
theorem fHat_le_h_bjs :
    ∀ (n : ℕ), 1 ≤ n → ∀ {s : ℝ}, 1 ≤ s →
      fHat n s ≤ (3 : ℝ) ^ (n - 1) * (2 * Real.exp 2) * h_bjs s := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n with _ | m
    · intro s hs
      simpa using fHat_one_le_h_bjs hs
    · intro s hs1
      have ih' := @ih (by omega)
      set C : ℝ := (3 : ℝ) ^ m * (2 * Real.exp 2)
      have hC_pos : 0 ≤ C := by positivity
      have hnot : ¬ s < 1 := not_lt.mpr hs1
      have hpow : (3 : ℝ) ^ (m + 1) * (2 * Real.exp 2) = 3 * C := by
        dsimp [C]; ring
      have hcont : Continuous (fun t => h_bjs (t - 1)) :=
        h_bjs_continuous.comp (continuous_id.sub continuous_const)
      have hf_cont : ContinuousOn (fun t => fHat (m + 1) (t - 1)) (Set.Ici 2) :=
        (fHat_continuousOn (m + 1) (by omega)).comp (continuousOn_id.sub continuousOn_const) fun t ht => by
          simp only [Set.mem_Ici] at ht ⊢; linarith
      have hstep_int : ∀ u : ℝ, 2 ≤ u → u ≤ (m : ℝ) + 4 →
          (1 / u) * ∫ t in u..((m : ℝ) + 4), fHat (m + 1) (t - 1) ≤ C * h_bjs u := by
        intro u hu2 hu4
        have hi1 : IntervalIntegrable (fun t => fHat (m + 1) (t - 1)) volume u ((m : ℝ) + 4) :=
          (hf_cont.mono fun t ht => by
            rw [Set.mem_uIcc] at ht
            rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [Set.mem_Ici] <;> linarith).intervalIntegrable
        have hi2 : IntervalIntegrable (fun t => C * h_bjs (t - 1)) volume u ((m : ℝ) + 4) :=
          (continuous_const.mul hcont).intervalIntegrable _ _
        have hI : ∫ t in u..((m : ℝ) + 4), fHat (m + 1) (t - 1) ≤
            C * ∫ t in u..((m : ℝ) + 4), h_bjs (t - 1) := by
          rw [← intervalIntegral.integral_const_mul]
          refine integral_mono_on hu4 hi1 hi2 fun t ht => ih' (by linarith [ht.1])
        have hinv := inv_mul_intervalIntegral_h_bjs_le hu2 hu4
        have hu0 : 0 ≤ 1 / u := by positivity
        calc (1 / u) * ∫ t in u..((m : ℝ) + 4), fHat (m + 1) (t - 1)
            ≤ C * ((1 / u) * ∫ t in u..((m : ℝ) + 4), h_bjs (t - 1)) := by
              have := mul_le_mul_of_nonneg_left hI hu0
              linarith
          _ ≤ C * h_bjs u := mul_le_mul_of_nonneg_left hinv hC_pos
      by_cases hs4 : (m : ℝ) + 4 ≤ s
      · rw [fHat_support (m + 2) (by omega) (by push_cast; linarith)]
        exact mul_nonneg (by positivity) (h_bjs_nonneg s)
      · have hs4' : s ≤ (m : ℝ) + 4 := (not_le.mp hs4).le
        by_cases hev : Even (m + 2)
        · have hmod : (m + 2) % 2 = 0 := Nat.even_iff.mp hev
          by_cases hs2 : 2 ≤ s
          · have htail := (fHat_tail_integral (m + 1) (by omega) (s := s) (M := (m : ℝ) + 4)
              (by push_cast; linarith)).1 hev hs2
            rw [htail]
            have h1 := hstep_int s hs2 hs4'
            calc (1 / s) * ∫ t in s..((m : ℝ) + 4), fHat (m + 1) (t - 1)
                ≤ C * h_bjs s := h1
              _ ≤ 3 * C * h_bjs s := by nlinarith [h_bjs_nonneg s]
              _ = (3 : ℝ) ^ (m + 1) * (2 * Real.exp 2) * h_bjs s := by rw [hpow]
          · have hs2' : s ≤ 2 := le_of_not_ge hs2
            simp only [fHat, hnot, ↓reduceIte, hmod, max_eq_left hs2']
            have h2 := hstep_int 2 (le_refl 2) (by linarith)
            have hs0 : 0 < s := by linarith
            have h2s : 2 / s ≤ 3 := by rw [div_le_iff₀ hs0]; linarith
            have hanti : h_bjs 2 ≤ h_bjs s := h_bjs_antitone hs2'
            calc (1 / s) * ∫ t in (2 : ℝ)..((m : ℝ) + 4), fHat (m + 1) (t - 1)
                = (2 / s) * ((1 / 2) * ∫ t in (2 : ℝ)..((m : ℝ) + 4), fHat (m + 1) (t - 1)) := by ring
              _ ≤ (2 / s) * (C * h_bjs 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
              _ ≤ 3 * (C * h_bjs s) := mul_le_mul h2s (mul_le_mul_of_nonneg_left hanti hC_pos)
                  (mul_nonneg hC_pos (h_bjs_nonneg 2)) (by norm_num)
              _ = (3 : ℝ) ^ (m + 1) * (2 * Real.exp 2) * h_bjs s := by rw [hpow]; ring
        · have hodd : Odd (m + 2) := Nat.not_even_iff_odd.mp hev
          have hmod : (m + 2) % 2 ≠ 0 := by
            intro h0; exact hev (Nat.even_iff.mpr h0)
          by_cases hs3 : 3 ≤ s
          · have htail := (fHat_tail_integral (m + 1) (by omega) (s := s) (M := (m : ℝ) + 4)
              (by push_cast; linarith)).2 hodd hs3
            rw [htail]
            have h1 := hstep_int s (by linarith) hs4'
            calc (1 / s) * ∫ t in s..((m : ℝ) + 4), fHat (m + 1) (t - 1)
                ≤ C * h_bjs s := h1
              _ ≤ 3 * C * h_bjs s := by nlinarith [h_bjs_nonneg s]
              _ = (3 : ℝ) ^ (m + 1) * (2 * Real.exp 2) * h_bjs s := by rw [hpow]
          · have hs3' : s ≤ 3 := le_of_not_ge hs3
            simp only [fHat, hnot, ↓reduceIte, hmod, max_eq_left hs3']
            have h3 := hstep_int 3 (by norm_num) (by linarith)
            have hs0 : 0 < s := by linarith
            have h3s : 3 / s ≤ 3 := div_le_self (by norm_num) hs1
            have hanti : h_bjs 3 ≤ h_bjs s := h_bjs_antitone hs3'
            calc (1 / s) * ∫ t in (3 : ℝ)..((m : ℝ) + 4), fHat (m + 1) (t - 1)
                = (3 / s) * ((1 / 3) * ∫ t in (3 : ℝ)..((m : ℝ) + 4), fHat (m + 1) (t - 1)) := by ring
              _ ≤ (3 / s) * (C * h_bjs 3) := mul_le_mul_of_nonneg_left h3 (by positivity)
              _ ≤ 3 * (C * h_bjs s) := mul_le_mul h3s (mul_le_mul_of_nonneg_left hanti hC_pos)
                  (mul_nonneg hC_pos (h_bjs_nonneg 3)) (by norm_num)
              _ = (3 : ℝ) ^ (m + 1) * (2 * Real.exp 2) * h_bjs s := by rw [hpow]; ring

end JurkatRichertFHat

end BuchstabSwitching
end SphMS

namespace SphMS
/-!
# Quadrature Second-Derivative Bounds for Linear Sieve Integrands

Formalizes the first and second derivatives and uniform second-derivative bounds for:
- `innerQuadIntegrand t = log (t - 1) / t` (`|d²/dt²| ≤ 13 / 10` on `[2, 4]`),
- `outerQuadIntegrand t = (1 / t) ∫_2^(t-1) (log (u - 1) / u) du` (`|d²/dt²| ≤ 3 / 10` on `[3, 5]`).
-/

namespace BuchstabSwitching

open MeasureTheory intervalIntegral Set Filter
open scoped Topology

section QuadratureBounds

/-- Inner integrand `g(t) = log (t - 1) / t` used in `F(s)` on `[3, 5]` and `f(s)` on `[2, 6]`. -/
noncomputable def innerQuadIntegrand (t : ℝ) : ℝ := Real.log (t - 1) / t

/-- First derivative of `innerQuadIntegrand` on `(1, ∞)`. -/
noncomputable def innerQuadIntegrand_deriv (t : ℝ) : ℝ :=
  1 / (t * (t - 1)) - Real.log (t - 1) / t ^ 2

/-- Second derivative of `innerQuadIntegrand` on `(1, ∞)`. -/
noncomputable def innerQuadIntegrand_secondDeriv (t : ℝ) : ℝ :=
  2 * Real.log (t - 1) / t ^ 3 - (3 * t - 2) / (t ^ 2 * (t - 1) ^ 2)

theorem hasDerivAt_innerQuadIntegrand {t : ℝ} (ht : 1 < t) :
    HasDerivAt innerQuadIntegrand (innerQuadIntegrand_deriv t) t := by
  have ht0 : t ≠ 0 := by linarith
  have ht1 : t - 1 ≠ 0 := by linarith
  have hlog : HasDerivAt (fun x : ℝ => Real.log (x - 1)) (t - 1)⁻¹ t := by
    have hsub : HasDerivAt (fun x : ℝ => x - 1) 1 t := by
      simpa using (hasDerivAt_id t).sub_const (1 : ℝ)
    simpa using hsub.log ht1
  have hdiv := hlog.div (hasDerivAt_id t) ht0
  convert hdiv using 1
  · rfl
  · unfold innerQuadIntegrand_deriv
    simp only [id_eq]
    field_simp

theorem hasDerivAt_innerQuadIntegrand_deriv {t : ℝ} (ht : 1 < t) :
    HasDerivAt innerQuadIntegrand_deriv (innerQuadIntegrand_secondDeriv t) t := by
  have ht0 : t ≠ 0 := by linarith
  have ht1 : t - 1 ≠ 0 := by linarith
  have hterm1 : HasDerivAt (fun x : ℝ => 1 / (x * (x - 1))) (-(2 * t - 1) / (t ^ 2 * (t - 1) ^ 2)) t := by
    have hden : HasDerivAt (fun x : ℝ => x * (x - 1)) (2 * t - 1) t := by
      have hsub : HasDerivAt (fun x : ℝ => x - 1) 1 t := by
        simpa using (hasDerivAt_id t).sub_const (1 : ℝ)
      have hm := (hasDerivAt_id t).mul hsub
      convert hm using 1
      · rfl
      · simp only [id_eq]; ring
    have hinv := hden.inv (mul_ne_zero ht0 ht1)
    convert hinv using 1
    · ext x; simp [one_div]
    · field_simp
  have hterm2 : HasDerivAt (fun x : ℝ => Real.log (x - 1) / x ^ 2)
      (1 / (t ^ 2 * (t - 1)) - 2 * Real.log (t - 1) / t ^ 3) t := by
    have hlog : HasDerivAt (fun x : ℝ => Real.log (x - 1)) (t - 1)⁻¹ t := by
      have hsub : HasDerivAt (fun x : ℝ => x - 1) 1 t := by
        simpa using (hasDerivAt_id t).sub_const (1 : ℝ)
      simpa using hsub.log ht1
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
      convert (hasDerivAt_id t).pow 2 using 1
      · rfl
      · simp
    have hdiv := hlog.div hsq (pow_ne_zero 2 ht0)
    convert hdiv using 1
    field_simp
  have hsub := hterm1.sub hterm2
  convert hsub using 1
  · rfl
  · unfold innerQuadIntegrand_secondDeriv
    field_simp
    ring

theorem innerQuadIntegrand_nonneg {t : ℝ} (h2 : 2 ≤ t) : 0 ≤ innerQuadIntegrand t := by
  unfold innerQuadIntegrand
  exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)

theorem innerQuadIntegrand_le_half {t : ℝ} (h2 : 2 ≤ t) (_h4 : t ≤ 4) :
    innerQuadIntegrand t ≤ 1 / 2 := by
  unfold innerQuadIntegrand
  have ht0 : 0 < t := by linarith
  have hlog : Real.log (t - 1) ≤ t - 2 := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < t - 1)
    linarith
  rw [div_le_iff₀ ht0]
  linarith

theorem innerQuadIntegrand_deriv_pos {t : ℝ} (h2 : 2 ≤ t) (h4 : t ≤ 4) :
    0 < innerQuadIntegrand_deriv t := by
  unfold innerQuadIntegrand_deriv
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t - 1 := by linarith
  let w : ℝ → ℝ := fun x => x / (x - 1) - Real.log (x - 1)
  have hw_deriv : ∀ x ∈ uIcc t 4, HasDerivAt w (-(1 / (x - 1) ^ 2 + 1 / (x - 1))) x := by
    intro x hx
    rw [uIcc_of_le h4] at hx
    have hx1 : x - 1 ≠ 0 := by linarith [hx.1]
    have hsub : HasDerivAt (fun y : ℝ => y - 1) 1 x := by
      simpa using (hasDerivAt_id x).sub_const (1 : ℝ)
    have hq : HasDerivAt (fun y : ℝ => y / (y - 1)) (-1 / (x - 1) ^ 2) x := by
      convert (hasDerivAt_id x).div hsub hx1 using 1
      · rfl
      · simp only [id_eq]; field_simp; ring
    have hl : HasDerivAt (fun y : ℝ => Real.log (y - 1)) (1 / (x - 1)) x := by
      simpa [one_div] using hsub.log hx1
    convert hq.sub hl using 1
    ring
  have hw_anti : w 4 ≤ w t := by
    have hint : IntervalIntegrable (fun x => -(1 / (x - 1) ^ 2 + 1 / (x - 1))) volume t 4 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le h4]
      refine ContinuousOn.neg ?_
      refine ContinuousOn.add ?_ ?_
      · exact continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2) fun x hx =>
          pow_ne_zero 2 (by show x - 1 ≠ 0; linarith [hx.1])
      · exact continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun x hx =>
          by show x - 1 ≠ 0; linarith [hx.1]
    have hFTC := integral_eq_sub_of_hasDerivAt hw_deriv hint
    have hnonneg : 0 ≤ ∫ x in t..4, (1 / (x - 1) ^ 2 + 1 / (x - 1)) := by
      refine intervalIntegral.integral_nonneg h4 fun x hx => ?_
      have hx1 : 0 < x - 1 := by linarith [hx.1]
      positivity
    rw [intervalIntegral.integral_neg] at hFTC
    linarith
  have hw4 : 0 < w 4 := by
    dsimp [w]
    have hlog3 : Real.log 3 < 4 / 3 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have hexp : (27 : ℝ) < Real.exp 4 := by
        have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hpow : (2.7 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
          pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
        rw [← Real.exp_nat_mul] at hpow
        norm_num at hpow
        linarith
      have hpow3 : (3 : ℝ) ^ 3 < (Real.exp (4 / 3 : ℝ)) ^ 3 := by
        rw [← Real.exp_nat_mul]
        norm_num
        exact hexp
      nlinarith [Real.exp_pos (4 / 3 : ℝ), pow_pos (Real.exp_pos (4 / 3 : ℝ)) 2]
    norm_num
    linarith
  have hwt : 0 < w t := lt_of_lt_of_le hw4 hw_anti
  dsimp [w] at hwt
  have hdiff : t / (t - 1) - Real.log (t - 1) > 0 := hwt
  have hmul : 0 < (t / (t - 1) - Real.log (t - 1)) / t ^ 2 :=
    div_pos hdiff (pow_pos ht0 2)
  convert hmul using 1
  field_simp

theorem innerQuadIntegrand_deriv_le_half {t : ℝ} (h2 : 2 ≤ t) (_h4 : t ≤ 4) :
    innerQuadIntegrand_deriv t ≤ 1 / 2 := by
  unfold innerQuadIntegrand_deriv
  have hlog : 0 ≤ Real.log (t - 1) / t ^ 2 :=
    div_nonneg (Real.log_nonneg (by linarith)) (sq_nonneg t)
  have h1 : 1 / (t * (t - 1)) ≤ 1 / 2 := by
    rw [one_div_le_one_div (by nlinarith) (by norm_num)]
    nlinarith
  linarith

theorem innerQuadIntegrand_strictMonoOn :
    StrictMonoOn innerQuadIntegrand (Set.Icc 2 4) := by
  intro a ha b hb hab
  have hderiv : ∀ t ∈ uIcc a b, HasDerivAt innerQuadIntegrand (innerQuadIntegrand_deriv t) t := by
    intro t ht
    rw [uIcc_of_le hab.le] at ht
    exact hasDerivAt_innerQuadIntegrand (by linarith [ha.1, ht.1])
  have hcont_d : ContinuousOn innerQuadIntegrand_deriv (Set.Icc a b) := by
    refine ContinuousOn.sub ?_ ?_
    · exact continuousOn_const.div (continuousOn_id.mul (continuousOn_id.sub continuousOn_const))
        fun t ht => mul_ne_zero (by linarith [ha.1, ht.1]) (by show t - 1 ≠ 0; linarith [ha.1, ht.1])
    · exact (ContinuousOn.log (continuousOn_id.sub continuousOn_const) fun t ht =>
        by show t - 1 ≠ 0; linarith [ha.1, ht.1]).div (continuousOn_id.pow 2) fun t ht =>
          pow_ne_zero 2 (by linarith [ha.1, ht.1])
  have hint : IntervalIntegrable innerQuadIntegrand_deriv volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab.le]
    exact hcont_d
  have hFTC := integral_eq_sub_of_hasDerivAt hderiv hint
  have hpos : 0 < ∫ t in a..b, innerQuadIntegrand_deriv t := by
    refine integral_pos hab hcont_d ?_ ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    · intro t ht
      exact (innerQuadIntegrand_deriv_pos (by linarith [ha.1, ht.1]) (by linarith [hb.2, ht.2])).le
    · exact innerQuadIntegrand_deriv_pos (by linarith [ha.1]) (by linarith [hb.2])
  linarith

/-- Second-derivative bound `|d²/dt² (log (t - 1) / t)| ≤ 13 / 10` on `[2, 4]`
(in fact `≤ 1`) for the trapezoid rule error in `linear_sieve.py`. -/
theorem abs_innerQuadIntegrand_secondDeriv_le {t : ℝ} (h2 : 2 ≤ t) (_h4 : t ≤ 4) :
    |innerQuadIntegrand_secondDeriv t| ≤ 13 / 10 := by
  unfold innerQuadIntegrand_secondDeriv
  set A : ℝ := 2 * Real.log (t - 1) / t ^ 3
  set B : ℝ := (3 * t - 2) / (t ^ 2 * (t - 1) ^ 2)
  have hA0 : 0 ≤ A := div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) (by positivity)
  have hA_le : A ≤ 1 / 2 := by
    have hlog : Real.log (t - 1) ≤ t - 2 := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < t - 1)
      linarith
    have hpow : (8 : ℝ) ≤ t ^ 3 := by
      have h23 : (2 : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
      norm_num at h23
      exact h23
    have hnum : 2 * Real.log (t - 1) ≤ 4 := by linarith
    calc A = 2 * Real.log (t - 1) / t ^ 3 := rfl
      _ ≤ 4 / 8 := div_le_div₀ (by norm_num) hnum (by norm_num) hpow
      _ = 1 / 2 := by norm_num
  have hB0 : 0 ≤ B := div_nonneg (by linarith) (by positivity)
  have hB_le : B ≤ 1 := by
    have ht1 : 0 < t - 1 := by linarith
    have hden_pos : 0 < t ^ 2 * (t - 1) ^ 2 := by positivity
    rw [div_le_one hden_pos]
    have hu : 0 ≤ t - 2 := by linarith
    have hid : t ^ 2 * (t - 1) ^ 2 - (3 * t - 2) =
        9 * (t - 2) + 13 * (t - 2) ^ 2 + 6 * (t - 2) ^ 3 + (t - 2) ^ 4 := by ring
    nlinarith [sq_nonneg (t - 2), pow_nonneg hu 3, pow_nonneg hu 4]
  rw [abs_le]
  constructor <;> linarith

theorem abs_second_deriv_log_sub_one_div_le {t : ℝ} (h2 : 2 ≤ t) (h4 : t ≤ 4) :
    |deriv (deriv (fun u : ℝ => Real.log (u - 1) / u)) t| ≤ 13 / 10 := by
  have h1 : ∀ᶠ u in 𝓝 t, deriv (fun x : ℝ => Real.log (x - 1) / x) u = innerQuadIntegrand_deriv u := by
    filter_upwards [Ioi_mem_nhds (by linarith : (1 : ℝ) < t)] with u hu
    exact (hasDerivAt_innerQuadIntegrand hu).deriv
  rw [Filter.EventuallyEq.deriv_eq h1, (hasDerivAt_innerQuadIntegrand_deriv (by linarith)).deriv]
  exact abs_innerQuadIntegrand_secondDeriv_le h2 h4

/-- Outer integrand `(1 / t) ∫_2^(t-1) (log (u - 1) / u) du` on `[3, 5]` in `linear_sieve.py`. -/
noncomputable def outerQuadIntegrand (t : ℝ) : ℝ :=
  (1 / t) * ∫ u in (2 : ℝ)..(t - 1), innerQuadIntegrand u

/-- First derivative of `outerQuadIntegrand` for `t > 2`. -/
noncomputable def outerQuadIntegrand_deriv (t : ℝ) : ℝ :=
  innerQuadIntegrand (t - 1) / t - (∫ u in (2 : ℝ)..(t - 1), innerQuadIntegrand u) / t ^ 2

/-- Second derivative of `outerQuadIntegrand` for `t > 2`. -/
noncomputable def outerQuadIntegrand_secondDeriv (t : ℝ) : ℝ :=
  innerQuadIntegrand_deriv (t - 1) / t - 2 * innerQuadIntegrand (t - 1) / t ^ 2 +
    2 * (∫ u in (2 : ℝ)..(t - 1), innerQuadIntegrand u) / t ^ 3

private theorem innerQuadIntegrand_continuousOn :
    ContinuousOn innerQuadIntegrand (Set.Ioi 1) := by
  refine ContinuousOn.div ?_ continuousOn_id fun u hu => by linarith [Set.mem_Ioi.mp hu]
  exact ContinuousOn.log (continuousOn_id.sub continuousOn_const) fun u hu => by
    linarith [Set.mem_Ioi.mp hu]

private theorem hasDerivAt_innerQuad_primitive {t : ℝ} (ht : 2 < t) :
    HasDerivAt (fun x : ℝ => ∫ u in (2 : ℝ)..(x - 1), innerQuadIntegrand u)
      (innerQuadIntegrand (t - 1)) t := by
  have ht1 : 1 < t - 1 := by linarith
  have hi : IntervalIntegrable innerQuadIntegrand volume 2 (t - 1) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine innerQuadIntegrand_continuousOn.mono fun u hu => ?_
    rw [Set.mem_uIcc] at hu
    rcases hu with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp only [Set.mem_Ioi] <;> linarith
  have hca : ContinuousAt innerQuadIntegrand (t - 1) :=
    innerQuadIntegrand_continuousOn.continuousAt (Ioi_mem_nhds ht1)
  have hmeas : StronglyMeasurableAtFilter innerQuadIntegrand (𝓝 (t - 1)) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi innerQuadIntegrand_continuousOn (t - 1) ht1
  have hI := intervalIntegral.integral_hasDerivAt_right hi hmeas hca
  have hsub : HasDerivAt (fun x : ℝ => x - 1) 1 t := by
    simpa using (hasDerivAt_id t).sub_const (1 : ℝ)
  convert hI.comp t hsub using 1
  · rfl
  · ring

theorem hasDerivAt_outerQuadIntegrand {t : ℝ} (ht : 2 < t) :
    HasDerivAt outerQuadIntegrand (outerQuadIntegrand_deriv t) t := by
  have ht0 : t ≠ 0 := by linarith
  have h1t : HasDerivAt (fun x : ℝ => 1 / x) (-1 / t ^ 2) t := by
    convert (hasDerivAt_id t).inv ht0 using 1
    · ext x; simp [one_div]
    · simp only [id_eq]
  have hI := hasDerivAt_innerQuad_primitive ht
  have hmul := h1t.mul hI
  convert hmul using 1
  · rfl
  · unfold outerQuadIntegrand_deriv
    ring

theorem hasDerivAt_outerQuadIntegrand_deriv {t : ℝ} (ht : 2 < t) :
    HasDerivAt outerQuadIntegrand_deriv (outerQuadIntegrand_secondDeriv t) t := by
  have ht0 : t ≠ 0 := by linarith
  have hsub : HasDerivAt (fun x : ℝ => x - 1) 1 t := by
    simpa using (hasDerivAt_id t).sub_const (1 : ℝ)
  have hg : HasDerivAt (fun x : ℝ => innerQuadIntegrand (x - 1))
      (innerQuadIntegrand_deriv (t - 1)) t := by
    convert (hasDerivAt_innerQuadIntegrand (by linarith : 1 < t - 1)).comp t hsub using 1
    · rfl
    · ring
  have hterm1 : HasDerivAt (fun x : ℝ => innerQuadIntegrand (x - 1) / x)
      ((innerQuadIntegrand_deriv (t - 1) * t - innerQuadIntegrand (t - 1)) / t ^ 2) t := by
    convert hg.div (hasDerivAt_id t) ht0 using 1
    · rfl
    · simp only [id_eq]; ring
  have hI := hasDerivAt_innerQuad_primitive ht
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
    convert (hasDerivAt_id t).pow 2 using 1
    · rfl
    · simp only [id_eq]; ring
  have hterm2 : HasDerivAt (fun x : ℝ => (∫ u in (2 : ℝ)..(x - 1), innerQuadIntegrand u) / x ^ 2)
      ((innerQuadIntegrand (t - 1) * t ^ 2 -
        (∫ u in (2 : ℝ)..(t - 1), innerQuadIntegrand u) * (2 * t)) / (t ^ 2) ^ 2) t :=
    hI.div hsq (pow_ne_zero 2 ht0)
  have hdiff := hterm1.sub hterm2
  convert hdiff using 1
  · rfl
  · unfold outerQuadIntegrand_secondDeriv
    field_simp
    ring

/-- Outer integrand second-derivative bound `≤ 3 / 10` (in fact `≤ 1 / 6`) on `[3, 5]`
used in `linear_sieve.py`. -/
theorem abs_outerQuadIntegrand_secondDeriv_le {t : ℝ} (h3 : 3 ≤ t) (h5 : t ≤ 5) :
    |outerQuadIntegrand_secondDeriv t| ≤ 3 / 10 := by
  unfold outerQuadIntegrand_secondDeriv
  set Ival : ℝ := ∫ u in (2 : ℝ)..(t - 1), innerQuadIntegrand u
  set A : ℝ := innerQuadIntegrand_deriv (t - 1) / t
  set B : ℝ := 2 * innerQuadIntegrand (t - 1) / t ^ 2 - 2 * Ival / t ^ 3
  have ht1_2 : 2 ≤ t - 1 := by linarith
  have ht1_4 : t - 1 ≤ 4 := by linarith
  have ht0 : 0 < t := by linarith
  have hA0 : 0 ≤ A :=
    div_nonneg (innerQuadIntegrand_deriv_pos ht1_2 ht1_4).le ht0.le
  have hA_le : A ≤ 1 / 6 := by
    have h1 := innerQuadIntegrand_deriv_le_half ht1_2 ht1_4
    calc A = innerQuadIntegrand_deriv (t - 1) / t := rfl
      _ ≤ (1 / 2) / 3 := div_le_div₀ (by norm_num) h1 (by norm_num) h3
      _ = 1 / 6 := by norm_num
  have hI_nonneg : 0 ≤ Ival := by
    refine intervalIntegral.integral_nonneg ht1_2 fun u hu => ?_
    exact innerQuadIntegrand_nonneg (by linarith [hu.1])
  have hI_le : Ival ≤ t * innerQuadIntegrand (t - 1) := by
    have hi : IntervalIntegrable innerQuadIntegrand volume 2 (t - 1) := by
      refine ContinuousOn.intervalIntegrable ?_
      refine innerQuadIntegrand_continuousOn.mono fun u hu => ?_
      rw [uIcc_of_le ht1_2] at hu
      simp only [Set.mem_Ioi]; linarith [hu.1]
    have hmono : Ival ≤ (t - 3) * innerQuadIntegrand (t - 1) := by
      have hc : (t - 3) * innerQuadIntegrand (t - 1) =
          ∫ _ in (2 : ℝ)..(t - 1), innerQuadIntegrand (t - 1) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [hc]
      refine integral_mono_on ht1_2 hi intervalIntegrable_const fun u hu => ?_
      exact innerQuadIntegrand_strictMonoOn.monotoneOn ⟨hu.1, hu.2.trans ht1_4⟩ ⟨ht1_2, ht1_4⟩ hu.2
    have hnn := innerQuadIntegrand_nonneg ht1_2
    nlinarith
  have hB0 : 0 ≤ B := by
    dsimp [B]
    have h1 : 2 * Ival / t ^ 3 ≤ 2 * (t * innerQuadIntegrand (t - 1)) / t ^ 3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hI_le (by norm_num)) (by positivity)
    have h2 : 2 * (t * innerQuadIntegrand (t - 1)) / t ^ 3 = 2 * innerQuadIntegrand (t - 1) / t ^ 2 := by
      field_simp
    linarith
  have hB_le : B ≤ 1 / 9 := by
    have h1 : 2 * innerQuadIntegrand (t - 1) / t ^ 2 ≤ 2 * (1 / 2) / 3 ^ 2 := by
      refine div_le_div₀ (by norm_num) ?_ (by norm_num) (by nlinarith)
      linarith [innerQuadIntegrand_le_half ht1_2 ht1_4]
    have h2 : 0 ≤ 2 * Ival / t ^ 3 := div_nonneg (mul_nonneg (by norm_num) hI_nonneg) (by positivity)
    dsimp [B]
    linarith
  have heq : innerQuadIntegrand_deriv (t - 1) / t - 2 * innerQuadIntegrand (t - 1) / t ^ 2 +
      2 * Ival / t ^ 3 = A - B := by
    dsimp [A, B]; ring
  rw [heq, abs_le]
  constructor <;> linarith

theorem abs_second_deriv_outerQuadIntegrand_le {t : ℝ} (h3 : 3 ≤ t) (h5 : t ≤ 5) :
    |deriv (deriv outerQuadIntegrand) t| ≤ 3 / 10 := by
  have h1 : ∀ᶠ x in 𝓝 t, deriv outerQuadIntegrand x = outerQuadIntegrand_deriv x := by
    filter_upwards [Ioi_mem_nhds (by linarith : (2 : ℝ) < t)] with x hx
    exact (hasDerivAt_outerQuadIntegrand hx).deriv
  rw [Filter.EventuallyEq.deriv_eq h1, (hasDerivAt_outerQuadIntegrand_deriv (by linarith)).deriv]
  exact abs_outerQuadIntegrand_secondDeriv_le h3 h5

end QuadratureBounds

end BuchstabSwitching
end SphMS

namespace SphMS
/-!
# BJS Lemma 11 Recursive Error Envelopes and Prefix Prime Lower Bounds

Defines `E_bjs_seq`, `E_bjs`, proves support, nonnegativity, and antitonicity on `[1, ∞)`,
defines the depth-dependent prime lower bound `u_bjs n D z`, and proves `T_sum_prefix_min_gt`.
-/

namespace BuchstabSwitching

open MeasureTheory intervalIntegral Set Filter

noncomputable section

/-! ### 3. Exact BJS Lemma 11 Recursive Error Envelope `E_bjs` and Inductive `T_sum` Bound -/

/-- Depth-dependent BJS Lemma 11 recursive error envelope `E_bjs_seq K_seq n s`. -/
def E_bjs_seq (K_seq : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, s => if 1 ≤ s ∧ s < 3 then (3 / s) * (K_seq 1 - 1) else 0
  | n + 2, s =>
    let K := K_seq (n + 2)
    if s < 1 then 0
    else if (n + 2) % 2 = 0 then
      let u := max 2 s
      (K - 1) * (fHat (n + 1) (u - 1) + E_bjs_seq K_seq (n + 1) (u - 1)) +
        (K / u) * (∫ t in u..((n : ℝ) + 5), E_bjs_seq K_seq (n + 1) (t - 1)) +
        ((K - 1) / u) * ∫ t in u..((n : ℝ) + 5), fHat (n + 1) (t - 1)
    else if s < 3 then
      (3 * K * (K - 1) / s) * (fHat (n + 1) 2 + E_bjs_seq K_seq (n + 1) 2) +
        (K ^ 2 / s) * (∫ t in (3 : ℝ)..((n : ℝ) + 5), E_bjs_seq K_seq (n + 1) (t - 1)) +
        ((K ^ 2 - 1) / s) * ∫ t in (3 : ℝ)..((n : ℝ) + 5), fHat (n + 1) (t - 1)
    else
      (K - 1) * (fHat (n + 1) (s - 1) + E_bjs_seq K_seq (n + 1) (s - 1)) +
        (K / s) * (∫ t in s..((n : ℝ) + 5), E_bjs_seq K_seq (n + 1) (t - 1)) +
        ((K - 1) / s) * ∫ t in s..((n : ℝ) + 5), fHat (n + 1) (t - 1)

/-- Constant-`K` BJS Lemma 11 recursive error envelope `E_bjs K n s`. -/
def E_bjs (K : ℝ) : ℕ → ℝ → ℝ := E_bjs_seq (fun _ => K)

@[simp]
theorem E_bjs_seq_zero (K_seq : ℕ → ℝ) (s : ℝ) : E_bjs_seq K_seq 0 s = 0 := rfl

@[simp]
theorem E_bjs_zero (K : ℝ) (s : ℝ) : E_bjs K 0 s = 0 := rfl

theorem E_bjs_seq_one_of_Ico (K_seq : ℕ → ℝ) {s : ℝ} (hs1 : 1 ≤ s) (hs3 : s < 3) :
    E_bjs_seq K_seq 1 s = (3 / s) * (K_seq 1 - 1) := by
  simp [E_bjs_seq, hs1, hs3]

theorem E_bjs_seq_one_of_ge_three (K_seq : ℕ → ℝ) {s : ℝ} (hs3 : 3 ≤ s) :
    E_bjs_seq K_seq 1 s = 0 := by
  have hnot : ¬ s < 3 := not_lt.mpr hs3
  simp [E_bjs_seq, hnot]

theorem E_bjs_one_of_Ico (K : ℝ) {s : ℝ} (hs1 : 1 ≤ s) (hs3 : s < 3) :
    E_bjs K 1 s = (3 / s) * (K - 1) :=
  E_bjs_seq_one_of_Ico (fun _ => K) hs1 hs3

theorem E_bjs_one_of_ge_three (K : ℝ) {s : ℝ} (hs3 : 3 ≤ s) :
    E_bjs K 1 s = 0 :=
  E_bjs_seq_one_of_ge_three (fun _ => K) hs3

theorem E_bjs_seq_even_of_ge_two (K_seq : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) (hev : Even n)
    {s : ℝ} (hs2 : 2 ≤ s) :
    E_bjs_seq K_seq n s =
      (K_seq n - 1) * (fHat (n - 1) (s - 1) + E_bjs_seq K_seq (n - 1) (s - 1)) +
        (K_seq n / s) * (∫ t in s..((n : ℝ) + 3), E_bjs_seq K_seq (n - 1) (t - 1)) +
        ((K_seq n - 1) / s) * ∫ t in s..((n : ℝ) + 3), fHat (n - 1) (t - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hnot1 : ¬ s < 1 := by linarith
  have hmod : (m + 2) % 2 = 0 := Nat.even_iff.mp hev
  have hmax : max 2 s = s := max_eq_right hs2
  have hcast : ((m + 2 : ℕ) : ℝ) + 3 = (m : ℝ) + 5 := by push_cast; ring
  have hsub : m + 2 - 1 = m + 1 := by omega
  simp only [E_bjs_seq, hnot1, ↓reduceIte, hmod, hmax, hcast, hsub]

theorem E_bjs_seq_odd_of_ge_three (K_seq : ℕ → ℝ) {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    {s : ℝ} (hs3 : 3 ≤ s) :
    E_bjs_seq K_seq n s =
      (K_seq n - 1) * (fHat (n - 1) (s - 1) + E_bjs_seq K_seq (n - 1) (s - 1)) +
        (K_seq n / s) * (∫ t in s..((n : ℝ) + 3), E_bjs_seq K_seq (n - 1) (t - 1)) +
        ((K_seq n - 1) / s) * ∫ t in s..((n : ℝ) + 3), fHat (n - 1) (t - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hnot1 : ¬ s < 1 := by linarith
  have hnot3 : ¬ s < 3 := not_lt.mpr hs3
  have hmod : (m + 2) % 2 ≠ 0 := by
    intro h0; exact Nat.not_even_iff_odd.mpr hodd (Nat.even_iff.mpr h0)
  have hcast : ((m + 2 : ℕ) : ℝ) + 3 = (m : ℝ) + 5 := by push_cast; ring
  have hsub : m + 2 - 1 = m + 1 := by omega
  simp only [E_bjs_seq, hnot1, ↓reduceIte, hmod, hnot3, hcast, hsub]

theorem E_bjs_seq_odd_of_Ico (K_seq : ℕ → ℝ) {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    {s : ℝ} (hs1 : 1 ≤ s) (hs3 : s < 3) :
    E_bjs_seq K_seq n s =
      (3 * K_seq n * (K_seq n - 1) / s) * (fHat (n - 1) 2 + E_bjs_seq K_seq (n - 1) 2) +
        (K_seq n ^ 2 / s) * (∫ t in (3 : ℝ)..((n : ℝ) + 3), E_bjs_seq K_seq (n - 1) (t - 1)) +
        ((K_seq n ^ 2 - 1) / s) * ∫ t in (3 : ℝ)..((n : ℝ) + 3), fHat (n - 1) (t - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hnot1 : ¬ s < 1 := not_lt.mpr hs1
  have hmod : (m + 2) % 2 ≠ 0 := by
    intro h0; exact Nat.not_even_iff_odd.mpr hodd (Nat.even_iff.mpr h0)
  have hcast : ((m + 2 : ℕ) : ℝ) + 3 = (m : ℝ) + 5 := by push_cast; ring
  have hsub : m + 2 - 1 = m + 1 := by omega
  simp only [E_bjs_seq, hnot1, ↓reduceIte, hmod, hs3, hcast, hsub]

theorem E_bjs_seq_support (K_seq : ℕ → ℝ) :
    ∀ (n : ℕ), 1 ≤ n → ∀ {s : ℝ}, (n : ℝ) + 2 ≤ s → E_bjs_seq K_seq n s = 0 := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n with _ | m
    · intro s hs
      exact E_bjs_seq_one_of_ge_three K_seq (by norm_num at hs ⊢; exact hs)
    · intro s hs
      have hm1 : 1 ≤ m + 1 := by omega
      have hs4 : (m : ℝ) + 4 ≤ s := by push_cast at hs; linarith
      have hnot1 : ¬ s < 1 := by linarith
      have hf_pt : fHat (m + 1) (s - 1) = 0 :=
        fHat_support (m + 1) hm1 (by push_cast; linarith)
      have hE_pt : E_bjs_seq K_seq (m + 1) (s - 1) = 0 :=
        ih hm1 (by push_cast; linarith)
      have hf_int : ∫ t in s..((m : ℝ) + 5), fHat (m + 1) (t - 1) = 0 := by
        have hEq : EqOn (fun t => fHat (m + 1) (t - 1)) (fun _ => 0) (uIcc s ((m : ℝ) + 5)) := by
          intro t ht
          rcases le_or_gt s ((m : ℝ) + 5) with hs5 | hs5
          · rw [uIcc_of_le hs5] at ht
            exact fHat_support (m + 1) hm1 (by push_cast; linarith [ht.1])
          · rw [uIcc_of_ge hs5.le] at ht
            exact fHat_support (m + 1) hm1 (by push_cast; linarith [ht.1])
        rw [integral_congr hEq, intervalIntegral.integral_zero]
      have hE_int : ∫ t in s..((m : ℝ) + 5), E_bjs_seq K_seq (m + 1) (t - 1) = 0 := by
        have hEq : EqOn (fun t => E_bjs_seq K_seq (m + 1) (t - 1)) (fun _ => 0)
            (uIcc s ((m : ℝ) + 5)) := by
          intro t ht
          rcases le_or_gt s ((m : ℝ) + 5) with hs5 | hs5
          · rw [uIcc_of_le hs5] at ht
            exact ih hm1 (by push_cast; linarith [ht.1])
          · rw [uIcc_of_ge hs5.le] at ht
            exact ih hm1 (by push_cast; linarith [ht.1])
        rw [integral_congr hEq, intervalIntegral.integral_zero]
      have hcast : ((m + 2 : ℕ) : ℝ) + 3 = (m : ℝ) + 5 := by push_cast; ring
      have hsub : m + 2 - 1 = m + 1 := by omega
      by_cases hev : Even (m + 2)
      · rw [E_bjs_seq_even_of_ge_two K_seq (by omega) hev (by linarith)]
        rw [hcast, hsub, hf_pt, hE_pt, hf_int, hE_int]
        ring
      · have hodd : Odd (m + 2) := Nat.not_even_iff_odd.mp hev
        have hm3 : 3 ≤ m + 2 := by obtain ⟨k, hk⟩ := hodd; omega
        rw [E_bjs_seq_odd_of_ge_three K_seq hm3 hodd (by linarith)]
        rw [hcast, hsub, hf_pt, hE_pt, hf_int, hE_int]
        ring

theorem E_bjs_support (K : ℝ) {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : (n : ℝ) + 2 ≤ s) :
    E_bjs K n s = 0 :=
  E_bjs_seq_support (fun _ => K) n hn hs

theorem E_bjs_seq_nonneg {K_seq : ℕ → ℝ} :
    ∀ (n : ℕ), (∀ m, 1 ≤ m → m ≤ n → 1 ≤ K_seq m) → ∀ (s : ℝ), 0 ≤ E_bjs_seq K_seq n s := by
  intro n
  induction n with
  | zero => intro _ s; simp
  | succ n ih =>
    rcases n with _ | m
    · intro hK s
      unfold E_bjs_seq
      split_ifs with h
      · exact mul_nonneg (div_nonneg (by norm_num) (by linarith [h.1])) (by linarith [hK 1 le_rfl le_rfl])
      · exact le_rfl
    · intro hK s
      have ih' := ih (fun j hj1 hjm => hK j hj1 (Nat.le_succ_of_le hjm))
      by_cases hs1 : s < 1
      · simp [E_bjs_seq, hs1]
      · have hs1' : 1 ≤ s := le_of_not_gt hs1
        have hs0 : 0 < s := by linarith
        by_cases hs4 : (m : ℝ) + 4 ≤ s
        · rw [E_bjs_seq_support K_seq (m + 2) (by omega) (by push_cast; linarith)]
        · have hs5 : s ≤ (m : ℝ) + 5 := by linarith
          have hK_top : 1 ≤ K_seq (m + 2) := hK (m + 2) (by omega) le_rfl
          have hK_nn : 0 ≤ K_seq (m + 2) - 1 := by linarith
          have hK_pos : 0 ≤ K_seq (m + 2) := by linarith
          have hK2_nn : 0 ≤ K_seq (m + 2) ^ 2 - 1 := by nlinarith
          simp only [E_bjs_seq, hs1, ↓reduceIte]
          split_ifs with hev hs3
          · have hu5 : max 2 s ≤ (m : ℝ) + 5 := max_le (by linarith) hs5
            have hI_E : 0 ≤ ∫ t in (max 2 s)..((m : ℝ) + 5), E_bjs_seq K_seq (m + 1) (t - 1) :=
              intervalIntegral.integral_nonneg hu5 fun t _ => ih' (t - 1)
            have hI_f : 0 ≤ ∫ t in (max 2 s)..((m : ℝ) + 5), fHat (m + 1) (t - 1) :=
              intervalIntegral.integral_nonneg hu5 fun t _ => fHat_nonneg (m + 1) (t - 1)
            have hpt : 0 ≤ fHat (m + 1) (max 2 s - 1) + E_bjs_seq K_seq (m + 1) (max 2 s - 1) :=
              (add_nonneg (fHat_nonneg _ _) (ih' _))
            have hu0 : 0 < max 2 s := by linarith [le_max_left (2 : ℝ) s]
            exact add_nonneg
              (add_nonneg (mul_nonneg hK_nn hpt) (mul_nonneg (div_nonneg hK_pos hu0.le) hI_E))
              (mul_nonneg (div_nonneg hK_nn hu0.le) hI_f)
          · have h35 : (3 : ℝ) ≤ (m : ℝ) + 5 := by linarith
            have hI_E : 0 ≤ ∫ t in (3 : ℝ)..((m : ℝ) + 5), E_bjs_seq K_seq (m + 1) (t - 1) :=
              intervalIntegral.integral_nonneg h35 fun t _ => ih' (t - 1)
            have hI_f : 0 ≤ ∫ t in (3 : ℝ)..((m : ℝ) + 5), fHat (m + 1) (t - 1) :=
              intervalIntegral.integral_nonneg h35 fun t _ => fHat_nonneg (m + 1) (t - 1)
            have hpt : 0 ≤ fHat (m + 1) 2 + E_bjs_seq K_seq (m + 1) 2 :=
              (add_nonneg (fHat_nonneg _ _) (ih' _))
            exact add_nonneg
              (add_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by positivity) hK_nn) hs0.le) hpt)
                (mul_nonneg (div_nonneg (sq_nonneg _) hs0.le) hI_E))
              (mul_nonneg (div_nonneg hK2_nn hs0.le) hI_f)
          · have hI_E : 0 ≤ ∫ t in s..((m : ℝ) + 5), E_bjs_seq K_seq (m + 1) (t - 1) :=
              intervalIntegral.integral_nonneg hs5 fun t _ => ih' (t - 1)
            have hI_f : 0 ≤ ∫ t in s..((m : ℝ) + 5), fHat (m + 1) (t - 1) :=
              intervalIntegral.integral_nonneg hs5 fun t _ => fHat_nonneg (m + 1) (t - 1)
            have hpt : 0 ≤ fHat (m + 1) (s - 1) + E_bjs_seq K_seq (m + 1) (s - 1) :=
              (add_nonneg (fHat_nonneg _ _) (ih' _))
            exact add_nonneg
              (add_nonneg (mul_nonneg hK_nn hpt) (mul_nonneg (div_nonneg hK_pos hs0.le) hI_E))
              (mul_nonneg (div_nonneg hK_nn hs0.le) hI_f)

theorem E_bjs_nonneg {K : ℝ} (hK : 1 ≤ K) (n : ℕ) (s : ℝ) : 0 ≤ E_bjs K n s :=
  E_bjs_seq_nonneg n (fun _ _ _ => hK) s

theorem E_bjs_seq_antitone {K_seq : ℕ → ℝ} :
    ∀ (n : ℕ), 1 ≤ n → (∀ m, 1 ≤ m → m ≤ n → 1 ≤ K_seq m) →
      AntitoneOn (E_bjs_seq K_seq n) (Set.Ici 1) := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n with _ | m
    · intro hK a ha b hb hab
      have ha1 : 1 ≤ a := Set.mem_Ici.mp ha
      have hb1 : 1 ≤ b := Set.mem_Ici.mp hb
      by_cases ha3 : a < 3
      · rw [E_bjs_seq_one_of_Ico K_seq ha1 ha3]
        by_cases hb3 : b < 3
        · rw [E_bjs_seq_one_of_Ico K_seq hb1 hb3]
          refine mul_le_mul_of_nonneg_right ?_ (by linarith [hK 1 le_rfl le_rfl])
          exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hab
        · rw [E_bjs_seq_one_of_ge_three K_seq (le_of_not_gt hb3)]
          exact mul_nonneg (by positivity) (by linarith [hK 1 le_rfl le_rfl])
      · rw [E_bjs_seq_one_of_ge_three K_seq (le_of_not_gt ha3),
          E_bjs_seq_one_of_ge_three K_seq (le_trans (le_of_not_gt ha3) hab)]
    · intro hK
      have hK_prev : ∀ j, 1 ≤ j → j ≤ m + 1 → 1 ≤ K_seq j := fun j hj1 hjm =>
        hK j hj1 (Nat.le_succ_of_le hjm)
      have ih' := ih (by omega) hK_prev
      have hm1 : 1 ≤ m + 1 := by omega
      have hf_anti := fHat_antitone (m + 1) hm1
      have hE_int : ∀ u v, 2 ≤ u → u ≤ v →
          IntervalIntegrable (fun t => E_bjs_seq K_seq (m + 1) (t - 1)) volume u v := by
        intro u v hu huv
        refine AntitoneOn.intervalIntegrable ?_
        rw [uIcc_of_le huv]
        intro x hx y hy hxy
        exact ih' (by simp only [Set.mem_Ici]; linarith [hx.1])
          (by simp only [Set.mem_Ici]; linarith [hy.1]) (by linarith)
      have hf_int : ∀ u v, 2 ≤ u → u ≤ v →
          IntervalIntegrable (fun t => fHat (m + 1) (t - 1)) volume u v := by
        intro u v hu huv
        refine AntitoneOn.intervalIntegrable ?_
        rw [uIcc_of_le huv]
        intro x hx y hy hxy
        exact hf_anti (by simp only [Set.mem_Ici]; linarith [hx.1])
          (by simp only [Set.mem_Ici]; linarith [hy.1]) (by linarith)
      have htail_anti : ∀ (φ : ℝ → ℝ),
          (∀ t, 0 ≤ φ t) → (∀ t, (m : ℝ) + 4 ≤ t → φ (t - 1) = 0) →
          (∀ u v, 2 ≤ u → u ≤ v → IntervalIntegrable (fun t => φ (t - 1)) volume u v) →
          ∀ u v, 2 ≤ u → u ≤ v →
            0 ≤ ∫ t in v..((m : ℝ) + 5), φ (t - 1) ∧
            ∫ t in v..((m : ℝ) + 5), φ (t - 1) ≤ ∫ t in u..((m : ℝ) + 5), φ (t - 1) := by
        intro φ hnn hsupp hint u v hu huv
        have hnn_v : 0 ≤ ∫ t in v..((m : ℝ) + 5), φ (t - 1) := by
          rcases le_or_gt ((m : ℝ) + 5) v with hv5 | hv5
          · have hEq : EqOn (fun t => φ (t - 1)) (fun _ => 0) (uIcc v ((m : ℝ) + 5)) := by
              intro t ht
              rw [uIcc_of_ge hv5] at ht
              exact hsupp t (by linarith [ht.1])
            rw [integral_congr hEq, intervalIntegral.integral_zero]
          · exact intervalIntegral.integral_nonneg hv5.le fun t _ => hnn (t - 1)
        have hle_uv : ∫ t in v..((m : ℝ) + 5), φ (t - 1) ≤ ∫ t in u..((m : ℝ) + 5), φ (t - 1) := by
          rcases le_or_gt ((m : ℝ) + 5) v with hv5 | hv5
          · have hzero : ∫ t in v..((m : ℝ) + 5), φ (t - 1) = 0 := by
              have hEq : EqOn (fun t => φ (t - 1)) (fun _ => 0) (uIcc v ((m : ℝ) + 5)) := by
                intro t ht; rw [uIcc_of_ge hv5] at ht; exact hsupp t (by linarith [ht.1])
              rw [integral_congr hEq, intervalIntegral.integral_zero]
            rw [hzero]
            rcases le_or_gt ((m : ℝ) + 5) u with hu5 | hu5
            · have hEq : EqOn (fun t => φ (t - 1)) (fun _ => 0) (uIcc u ((m : ℝ) + 5)) := by
                intro t ht; rw [uIcc_of_ge hu5] at ht; exact hsupp t (by linarith [ht.1])
              rw [integral_congr hEq, intervalIntegral.integral_zero]
            · exact intervalIntegral.integral_nonneg hu5.le fun t _ => hnn (t - 1)
          · have hadd := integral_add_adjacent_intervals
              (hint u v hu huv) (hint v ((m : ℝ) + 5) (hu.trans huv) hv5.le)
            have hnn_uv : 0 ≤ ∫ t in u..v, φ (t - 1) :=
              intervalIntegral.integral_nonneg huv fun t _ => hnn (t - 1)
            linarith
        exact ⟨hnn_v, hle_uv⟩
      have hE_tail := htail_anti (E_bjs_seq K_seq (m + 1)) (E_bjs_seq_nonneg (m + 1) hK_prev)
        (fun t ht => E_bjs_seq_support K_seq (m + 1) hm1 (by push_cast; linarith)) hE_int
      have hf_tail := htail_anti (fHat (m + 1)) (fHat_nonneg (m + 1))
        (fun t ht => fHat_support (m + 1) hm1 (by push_cast; linarith)) hf_int
      intro a ha b hb hab
      have ha1 : 1 ≤ a := Set.mem_Ici.mp ha
      have hb1 : 1 ≤ b := Set.mem_Ici.mp hb
      have ha_not : ¬ a < 1 := not_lt.mpr ha1
      have hb_not : ¬ b < 1 := not_lt.mpr hb1
      set K := K_seq (m + 2)
      have hK1 : 1 ≤ K := hK (m + 2) (by omega) le_rfl
      have hK_nn : 0 ≤ K - 1 := by linarith
      have hK0 : 0 ≤ K := by linarith
      simp only [E_bjs_seq, ha_not, hb_not, ↓reduceIte]
      split_ifs with hev hb3 ha3 ha3
      · have hua : 2 ≤ max 2 a := le_max_left _ _
        have huv : max 2 a ≤ max 2 b := max_le_max le_rfl hab
        have h1 : fHat (m + 1) (max 2 b - 1) ≤ fHat (m + 1) (max 2 a - 1) :=
          hf_anti (by simp only [Set.mem_Ici]; linarith) (by simp only [Set.mem_Ici]; linarith) (by linarith)
        have h2 : E_bjs_seq K_seq (m + 1) (max 2 b - 1) ≤ E_bjs_seq K_seq (m + 1) (max 2 a - 1) :=
          ih' (by simp only [Set.mem_Ici]; linarith) (by simp only [Set.mem_Ici]; linarith) (by linarith)
        obtain ⟨hE_nn, hE_le⟩ := hE_tail (max 2 a) (max 2 b) hua huv
        obtain ⟨hf_nn, hf_le⟩ := hf_tail (max 2 a) (max 2 b) hua huv
        have hdivE : K / max 2 b ≤ K / max 2 a := div_le_div_of_nonneg_left hK0 (by linarith) huv
        have hdivf : (K - 1) / max 2 b ≤ (K - 1) / max 2 a := div_le_div_of_nonneg_left hK_nn (by linarith) huv
        have t1 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hK_nn
        have t2 := mul_le_mul hdivE hE_le hE_nn (by positivity)
        have t3 := mul_le_mul hdivf hf_le hf_nn (by positivity)
        dsimp only [K] at t1 t2 t3
        linarith [t1, t2, t3]
      · have hI_E_nn : 0 ≤ ∫ t in (3 : ℝ)..((m : ℝ) + 5), E_bjs_seq K_seq (m + 1) (t - 1) :=
          (hE_tail 3 3 (by norm_num) le_rfl).1
        have hI_f_nn : 0 ≤ ∫ t in (3 : ℝ)..((m : ℝ) + 5), fHat (m + 1) (t - 1) :=
          (hf_tail 3 3 (by norm_num) le_rfl).1
        have hpt_nn : 0 ≤ fHat (m + 1) 2 + E_bjs_seq K_seq (m + 1) 2 :=
          (add_nonneg (fHat_nonneg _ _) (E_bjs_seq_nonneg (m + 1) hK_prev _))
        have hd1 : 3 * K * (K - 1) / b ≤ 3 * K * (K - 1) / a :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) hab
        have hd2 : K ^ 2 / b ≤ K ^ 2 / a :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) hab
        have hd3 : (K ^ 2 - 1) / b ≤ (K ^ 2 - 1) / a :=
          div_le_div_of_nonneg_left (by nlinarith) (by linarith) hab
        have t1 := mul_le_mul_of_nonneg_right hd1 hpt_nn
        have t2 := mul_le_mul_of_nonneg_right hd2 hI_E_nn
        have t3 := mul_le_mul_of_nonneg_right hd3 hI_f_nn
        dsimp only [K] at t1 t2 t3
        linarith [t1, t2, t3]
      · exfalso; exact ha3 (lt_of_le_of_lt hab hb3)
      · have hb3' : 3 ≤ b := le_of_not_gt hb3
        have h1 : fHat (m + 1) (b - 1) ≤ fHat (m + 1) 2 :=
          hf_anti (by simp only [Set.mem_Ici]; norm_num) (by simp only [Set.mem_Ici]; linarith) (by linarith)
        have h2 : E_bjs_seq K_seq (m + 1) (b - 1) ≤ E_bjs_seq K_seq (m + 1) 2 :=
          ih' (by simp only [Set.mem_Ici]; norm_num) (by simp only [Set.mem_Ici]; linarith) (by linarith)
        have hcoeff1 : K - 1 ≤ 3 * K * (K - 1) / a := by
          have h3a : 1 ≤ 3 / a := (one_le_div (by linarith)).mpr ha3.le
          calc K - 1 = 1 * 1 * (K - 1) := by ring
            _ ≤ (3 / a) * K * (K - 1) := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul h3a hK1 (by norm_num) (by positivity)) hK_nn
            _ = 3 * K * (K - 1) / a := by ring
        have hpt_nn : 0 ≤ fHat (m + 1) (b - 1) + E_bjs_seq K_seq (m + 1) (b - 1) :=
          (add_nonneg (fHat_nonneg _ _) (E_bjs_seq_nonneg (m + 1) hK_prev _))
        have t1 := mul_le_mul hcoeff1 (add_le_add h1 h2) hpt_nn (by positivity)
        obtain ⟨hE_nn, hE_le⟩ := hE_tail 3 b (by norm_num) hb3'
        obtain ⟨hf_nn, hf_le⟩ := hf_tail 3 b (by norm_num) hb3'
        have hcoeff2 : K / b ≤ K ^ 2 / a := by
          have hba : K / b ≤ K / a := div_le_div_of_nonneg_left hK0 (by linarith) hab
          have hKK : K ≤ K ^ 2 := by nlinarith
          exact hba.trans (div_le_div_of_nonneg_right hKK (by linarith))
        have hcoeff3 : (K - 1) / b ≤ (K ^ 2 - 1) / a := by
          have hba : (K - 1) / b ≤ (K - 1) / a := div_le_div_of_nonneg_left hK_nn (by linarith) hab
          have hKK : K - 1 ≤ K ^ 2 - 1 := by nlinarith
          exact hba.trans (div_le_div_of_nonneg_right hKK (by linarith))
        have t2 := mul_le_mul hcoeff2 hE_le hE_nn (by positivity)
        have hK2a_nn : 0 ≤ (K ^ 2 - 1) / a := div_nonneg (by nlinarith) (by linarith)
        have t3 := mul_le_mul hcoeff3 hf_le hf_nn hK2a_nn
        dsimp only [K] at t1 t2 t3
        linarith [t1, t2, t3]
      · have ha3' : 3 ≤ a := le_of_not_gt ha3
        have h1 : fHat (m + 1) (b - 1) ≤ fHat (m + 1) (a - 1) :=
          hf_anti (by simp only [Set.mem_Ici]; linarith) (by simp only [Set.mem_Ici]; linarith) (by linarith)
        have h2 : E_bjs_seq K_seq (m + 1) (b - 1) ≤ E_bjs_seq K_seq (m + 1) (a - 1) :=
          ih' (by simp only [Set.mem_Ici]; linarith) (by simp only [Set.mem_Ici]; linarith) (by linarith)
        obtain ⟨hE_nn, hE_le⟩ := hE_tail a b (by linarith) hab
        obtain ⟨hf_nn, hf_le⟩ := hf_tail a b (by linarith) hab
        have hdivE : K / b ≤ K / a := div_le_div_of_nonneg_left hK0 (by linarith) hab
        have hdivf : (K - 1) / b ≤ (K - 1) / a := div_le_div_of_nonneg_left hK_nn (by linarith) hab
        have t1 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hK_nn
        have t2 := mul_le_mul hdivE hE_le hE_nn (by positivity)
        have t3 := mul_le_mul hdivf hf_le hf_nn (by positivity)
        dsimp only [K] at t1 t2 t3
        linarith [t1, t2, t3]

theorem E_bjs_antitone {K : ℝ} (hK : 1 ≤ K) {n : ℕ} (hn : 1 ≤ n) :
    AntitoneOn (E_bjs K n) (Set.Ici 1) :=
  E_bjs_seq_antitone n hn (fun _ _ _ => hK)

/-- Depth-dependent prime lower bound `u_bjs n D z`:
`(D / z)^{3^{-k}}` for `n = 2k` (`k ≥ 1`) and `D^{3^{-(k+1)}}` for `n = 2k + 1` (`k ≥ 0`). -/
def u_bjs (n : ℕ) (D z : ℝ) : ℝ :=
  if n % 2 = 0 then (D / z) ^ ((1 / 3 : ℝ) ^ (n / 2))
  else D ^ ((1 / 3 : ℝ) ^ ((n + 1) / 2))

lemma rpow_one_third_lt_of_lt_cube {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (h : x < y ^ 3) : x ^ (1 / 3 : ℝ) < y := by
  have hpow : x ^ (1 / 3 : ℝ) < (y ^ 3) ^ (1 / 3 : ℝ) :=
    Real.rpow_lt_rpow hx.le h (by norm_num)
  have heq : (y ^ 3) ^ (1 / 3 : ℝ) = y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
    norm_num
  linarith

private lemma rpow_one_third_le_of_le_cube {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ≤ y ^ 3) : x ^ (1 / 3 : ℝ) ≤ y := by
  have hpow : x ^ (1 / 3 : ℝ) ≤ (y ^ 3) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow hx h (by norm_num)
  have heq : (y ^ 3) ^ (1 / 3 : ℝ) = y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
    norm_num
  linarith

lemma lt_rpow_one_third_of_cube_lt {x y : ℝ} (hy : 0 ≤ y)
    (h : y ^ 3 < x) : y < x ^ (1 / 3 : ℝ) := by
  have hpow : (y ^ 3) ^ (1 / 3 : ℝ) < x ^ (1 / 3 : ℝ) :=
    Real.rpow_lt_rpow (pow_nonneg hy 3) h (by norm_num)
  have heq : (y ^ 3) ^ (1 / 3 : ℝ) = y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
    norm_num
  linarith

/-- Every `n`-tuple `S` contributing to `T_sum g n D P` (with `p < z` for `p ∈ P`) satisfies
`u_bjs n D z ≤ S.min'`. -/
theorem T_sum_prefix_min_gt {n : ℕ} (hn : 1 ≤ n) {D z : ℝ} (hz : 1 < z)
    (hDz : z ≤ D) {P : Finset ℕ} (hP_pos : ∀ p ∈ P, 1 ≤ p) (hP_ltz : ∀ p ∈ P, (p : ℝ) < z)
    {S : Finset ℕ} (hS : S ∈ (P.powersetCard n).filter (riTermPred D)) (hSne : S.Nonempty) :
    u_bjs n D z ≤ (S.min' hSne : ℝ) := by
  have hmem := Finset.mem_filter.mp hS
  rcases Finset.mem_powersetCard.mp hmem.1 with ⟨hSP, hScard⟩
  have hD_gt1 : 1 < D := lt_of_lt_of_le hz hDz
  have hD_pos : 0 < D := by linarith
  have hz_pos : 0 < z := by linarith
  set L := descPrimes S
  have hlen : L.length = n := by dsimp [L, descPrimes]; rw [Finset.length_sort, hScard]
  have hL_gt : L.SortedGT := S.sortedGT_sort
  have hL_pos : ∀ i (hi : i < n), (0 : ℝ) < (L.getD i 0 : ℝ) := by
    intro i hi
    have hiL : i < L.length := by rw [hlen]; exact hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL]
    have hmemS : L[i] ∈ S := (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hiL)
    exact_mod_cast hP_pos L[i] (hSP hmemS)
  have hL_dec : ∀ i (hi : i + 1 < n), (L.getD (i + 1) 0 : ℝ) < (L.getD i 0 : ℝ) := by
    intro i hi
    have hiL : i < L.length := by rw [hlen]; omega
    have hi1L : i + 1 < L.length := by rw [hlen]; exact hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL,
      List.getElem?_eq_getElem hi1L]
    exact Nat.cast_lt.mpr (hL_gt.getElem_lt_getElem_iff.mpr (Nat.lt_succ_self i))
  have hfor := (riTermCond_iff_forall D 1 L (by omega)).mp hmem.2
  have hmin_eq : (S.min' hSne : ℝ) = (L.getD (n - 1) 0 : ℝ) := by
    have hL_ne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlast : S.min' hSne = L.getLast hL_ne := by
      apply le_antisymm
      · exact Finset.min'_le _ _ ((Finset.mem_sort (· ≥ ·)).mp (List.getLast_mem hL_ne))
      · refine Finset.le_min' _ _ _ fun q hq => ?_
        have hqL : q ∈ L := (Finset.mem_sort (· ≥ ·)).mpr hq
        rcases List.mem_iff_getElem.mp hqL with ⟨i, hi, rfl⟩
        rw [List.getLast_eq_getElem hL_ne]
        by_cases hil : i = L.length - 1
        · subst hil; exact le_rfl
        · exact (hL_gt.getElem_lt_getElem_iff.mpr (by omega)).le
    have hiL : n - 1 < L.length := by rw [hlen]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL]
    congr 1
    rw [hlast, List.getLast_eq_getElem hL_ne]
    congr 1; omega
  rw [hmin_eq]
  let Ppref : ℕ → ℝ := fun r => ∏ j ∈ Finset.range r, (L.getD j 0 : ℝ)
  have hPpref_pos : ∀ r ≤ n, 0 < Ppref r := fun r hr => by
    refine Finset.prod_pos fun j hj => ?_
    exact hL_pos j (lt_of_lt_of_le (Finset.mem_range.mp hj) hr)
  have hlast_ineq : D ≤ Ppref (n - 1) * (L.getD (n - 1) 0 : ℝ) ^ 3 := by
    have h2 := hfor.2
    rw [one_mul, hlen] at h2
    have hsplit : ∏ j ∈ Finset.range n, (L.getD j 0 : ℝ) =
        Ppref (n - 1) * (L.getD (n - 1) 0 : ℝ) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, Finset.prod_range_succ]
    rw [hsplit] at h2
    linarith
  by_cases hn_even : n % 2 = 0
  · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k ∧ 1 ≤ k := ⟨n / 2, by omega, by omega⟩
    have hu_eq : u_bjs n D z = (D / z) ^ ((1 / 3 : ℝ) ^ k) := by
      simp [u_bjs, hk.1]
    rw [hu_eq]
    have hstep_pref : ∀ j, 1 ≤ j → j ≤ k →
        Ppref (2 * j - 1) < D ^ (1 - (1 / 3 : ℝ) ^ (j - 1)) * z ^ ((1 / 3 : ℝ) ^ (j - 1)) := by
      intro j hj1 hjk
      induction j, hj1 using Nat.le_induction with
      | base =>
        have h0 : (L.getD 0 0 : ℝ) < z := by
          have h0L : 0 < L.length := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0L]
          exact hP_ltz _ (hSP ((Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem h0L)))
        simpa [Ppref] using h0
      | succ j hj1 ih =>
        have ih' := ih (Nat.le_of_succ_le hjk)
        have h2j_lt : 2 * j - 1 < L.length - 1 := by omega
        have h2j_par : (2 * j - 1) % 2 = (L.length - 1) % 2 := by rw [hlen]; omega
        have hcond := hfor.1 (2 * j - 1) h2j_lt h2j_par
        rw [one_mul] at hcond
        have hpref_split : ∏ r ∈ Finset.range (2 * j - 1 + 1), (L.getD r 0 : ℝ) =
            Ppref (2 * j - 1) * (L.getD (2 * j - 1) 0 : ℝ) := by
          rw [Finset.prod_range_succ]
        rw [hpref_split] at hcond
        have hcube_cond : Ppref (2 * j - 1) * (L.getD (2 * j - 1) 0 : ℝ) ^ 3 < D := by linarith
        have hdec : (L.getD (2 * j) 0 : ℝ) < (L.getD (2 * j - 1) 0 : ℝ) := by
          have := hL_dec (2 * j - 1) (by omega)
          rwa [show 2 * j - 1 + 1 = 2 * j by omega] at this
        have h2j1_eq : 2 * (j + 1) - 1 = (2 * j - 1) + 2 := by omega
        have hP_next : Ppref (2 * (j + 1) - 1) =
            Ppref (2 * j - 1) * (L.getD (2 * j - 1) 0 : ℝ) * (L.getD (2 * j) 0 : ℝ) := by
          rw [h2j1_eq, show (2 * j - 1) + 2 = ((2 * j - 1) + 1) + 1 by ring]
          simp only [Ppref, Finset.prod_range_succ]
          rw [show 2 * j - 1 + 1 = 2 * j by omega]
        have hP_lt : Ppref (2 * (j + 1) - 1) ^ 3 <
            Ppref (2 * j - 1) * (Ppref (2 * j - 1) * (L.getD (2 * j - 1) 0 : ℝ) ^ 3) ^ 2 := by
          have hmul : Ppref (2 * (j + 1) - 1) <
              Ppref (2 * j - 1) * (L.getD (2 * j - 1) 0 : ℝ) ^ 2 := by
            rw [hP_next]
            have h1 : 0 < Ppref (2 * j - 1) * (L.getD (2 * j - 1) 0 : ℝ) :=
              mul_pos (hPpref_pos _ (by omega)) (hL_pos _ (by omega))
            nlinarith
          have hpow := pow_lt_pow_left₀ hmul (hPpref_pos _ (by omega)).le (by norm_num : 3 ≠ 0)
          calc Ppref (2 * (j + 1) - 1) ^ 3
              < (Ppref (2 * j - 1) * (L.getD (2 * j - 1) 0 : ℝ) ^ 2) ^ 3 := hpow
            _ = Ppref (2 * j - 1) * (Ppref (2 * j - 1) * (L.getD (2 * j - 1) 0 : ℝ) ^ 3) ^ 2 := by ring
        have hP_pow : Ppref (2 * (j + 1) - 1) ^ 3 <
            (D ^ (1 - (1 / 3 : ℝ) ^ (j - 1)) * z ^ ((1 / 3 : ℝ) ^ (j - 1))) * D ^ 2 := by
          have hsq : (Ppref (2 * j - 1) * (L.getD (2 * j - 1) 0 : ℝ) ^ 3) ^ 2 < D ^ 2 :=
            pow_lt_pow_left₀ hcube_cond (by positivity) (by norm_num)
          exact hP_lt.trans (mul_lt_mul' ih'.le hsq (by positivity) (by positivity))
        have hrhs_eq : (D ^ (1 - (1 / 3 : ℝ) ^ (j - 1)) * z ^ ((1 / 3 : ℝ) ^ (j - 1))) * D ^ 2 =
            (D ^ (1 - (1 / 3 : ℝ) ^ j) * z ^ ((1 / 3 : ℝ) ^ j)) ^ 3 := by
          rw [mul_pow, ← Real.rpow_natCast D 2,
            ← Real.rpow_natCast (D ^ _), ← Real.rpow_natCast (z ^ _),
            ← Real.rpow_mul hD_pos.le, ← Real.rpow_mul hz_pos.le]
          have heqD : D ^ (1 - (1 / 3 : ℝ) ^ (j - 1)) * D ^ ((2 : ℕ) : ℝ) =
              D ^ ((1 - (1 / 3 : ℝ) ^ j) * ((3 : ℕ) : ℝ)) := by
            rw [← Real.rpow_add hD_pos]
            congr 1
            have hj1' : j = (j - 1) + 1 := (Nat.sub_add_cancel hj1).symm
            conv_rhs => rw [hj1', pow_succ]
            push_cast; ring
          have heqz : z ^ ((1 / 3 : ℝ) ^ (j - 1)) = z ^ (((1 / 3 : ℝ) ^ j) * ((3 : ℕ) : ℝ)) := by
            congr 1
            have hj1' : j = (j - 1) + 1 := (Nat.sub_add_cancel hj1).symm
            conv_rhs => rw [hj1', pow_succ]
            push_cast; ring
          rw [← heqz]
          calc D ^ (1 - (1 / 3 : ℝ) ^ (j - 1)) * z ^ ((1 / 3 : ℝ) ^ (j - 1)) * D ^ ((2 : ℕ) : ℝ)
              = (D ^ (1 - (1 / 3 : ℝ) ^ (j - 1)) * D ^ ((2 : ℕ) : ℝ)) * z ^ ((1 / 3 : ℝ) ^ (j - 1)) := by ring
            _ = D ^ ((1 - (1 / 3 : ℝ) ^ j) * ((3 : ℕ) : ℝ)) * z ^ ((1 / 3 : ℝ) ^ (j - 1)) := by rw [heqD]
        rw [hrhs_eq] at hP_pow
        have hbase_nn : 0 ≤ D ^ (1 - (1 / 3 : ℝ) ^ j) * z ^ ((1 / 3 : ℝ) ^ j) := by positivity
        exact lt_of_pow_lt_pow_left₀ 3 hbase_nn hP_pow
    have hpref_k := hstep_pref k hk.2 le_rfl
    have hn1_eq : n - 1 = 2 * k - 1 := by omega
    rw [← hn1_eq] at hpref_k
    have hcube_gt : (D / z) ^ ((1 / 3 : ℝ) ^ (k - 1)) < (L.getD (n - 1) 0 : ℝ) ^ 3 := by
      have h1 : D / (D ^ (1 - (1 / 3 : ℝ) ^ (k - 1)) * z ^ ((1 / 3 : ℝ) ^ (k - 1))) =
          (D / z) ^ ((1 / 3 : ℝ) ^ (k - 1)) := by
        rw [Real.div_rpow hD_pos.le hz_pos.le]
        have hD_split : D = D ^ (1 - (1 / 3 : ℝ) ^ (k - 1)) * D ^ ((1 / 3 : ℝ) ^ (k - 1)) := by
          rw [← Real.rpow_add hD_pos]
          simp
        conv_lhs => lhs; rw [hD_split]
        have hne : D ^ (1 - (1 / 3 : ℝ) ^ (k - 1)) ≠ 0 := (Real.rpow_pos_of_pos hD_pos _).ne'
        field_simp [hne]
      have h2 : D / (D ^ (1 - (1 / 3 : ℝ) ^ (k - 1)) * z ^ ((1 / 3 : ℝ) ^ (k - 1))) <
          D / Ppref (n - 1) :=
        div_lt_div_of_pos_left hD_pos (hPpref_pos _ (by omega)) hpref_k
      have h3 : D / Ppref (n - 1) ≤ (L.getD (n - 1) 0 : ℝ) ^ 3 :=
        (div_le_iff₀ (hPpref_pos _ (by omega))).mpr (by linarith)
      linarith
    have hrhs_pow := rpow_one_third_lt_of_lt_cube (Real.rpow_pos_of_pos (div_pos hD_pos hz_pos) _)
      (hL_pos (n - 1) (by omega)).le hcube_gt
    have heq_exp : ((D / z) ^ ((1 / 3 : ℝ) ^ (k - 1))) ^ (1 / 3 : ℝ) =
        (D / z) ^ ((1 / 3 : ℝ) ^ k) := by
      rw [← Real.rpow_mul (div_pos hD_pos hz_pos).le]
      congr 1
      have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk.2).symm
      conv_rhs => rw [hk1, pow_succ]
    rw [← heq_exp]
    exact hrhs_pow.le
  · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    have hdiv_eq : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have hu_eq : u_bjs n D z = D ^ ((1 / 3 : ℝ) ^ (k + 1)) := by
      simp [u_bjs, hk, hdiv_eq]
    rw [hu_eq]
    have hstep_pref : ∀ j, j ≤ k →
        Ppref (2 * j) ≤ D ^ (1 - (1 / 3 : ℝ) ^ j) := by
      intro j hjk
      induction j with
      | zero =>
        simp [Ppref]
      | succ j ih =>
        have ih' := ih (Nat.le_of_succ_le hjk)
        have h2j_lt : 2 * j < L.length - 1 := by omega
        have h2j_par : (2 * j) % 2 = (L.length - 1) % 2 := by rw [hlen]; omega
        have hcond := hfor.1 (2 * j) h2j_lt h2j_par
        rw [one_mul] at hcond
        have hpref_split : ∏ r ∈ Finset.range (2 * j + 1), (L.getD r 0 : ℝ) =
            Ppref (2 * j) * (L.getD (2 * j) 0 : ℝ) := by
          rw [Finset.prod_range_succ]
        rw [hpref_split] at hcond
        have hcube_cond : Ppref (2 * j) * (L.getD (2 * j) 0 : ℝ) ^ 3 < D := by linarith
        have hdec : (L.getD (2 * j + 1) 0 : ℝ) < (L.getD (2 * j) 0 : ℝ) :=
          hL_dec (2 * j) (by omega)
        have hP_next : Ppref (2 * (j + 1)) =
            Ppref (2 * j) * (L.getD (2 * j) 0 : ℝ) * (L.getD (2 * j + 1) 0 : ℝ) := by
          rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring]
          simp only [Ppref, Finset.prod_range_succ]
        have hP_lt : Ppref (2 * (j + 1)) ^ 3 <
            Ppref (2 * j) * (Ppref (2 * j) * (L.getD (2 * j) 0 : ℝ) ^ 3) ^ 2 := by
          have hmul : Ppref (2 * (j + 1)) < Ppref (2 * j) * (L.getD (2 * j) 0 : ℝ) ^ 2 := by
            rw [hP_next]
            have h1 : 0 < Ppref (2 * j) * (L.getD (2 * j) 0 : ℝ) :=
              mul_pos (hPpref_pos _ (by omega)) (hL_pos _ (by omega))
            nlinarith
          have hpow := pow_lt_pow_left₀ hmul (hPpref_pos _ (by omega)).le (by norm_num : 3 ≠ 0)
          calc Ppref (2 * (j + 1)) ^ 3
              < (Ppref (2 * j) * (L.getD (2 * j) 0 : ℝ) ^ 2) ^ 3 := hpow
            _ = Ppref (2 * j) * (Ppref (2 * j) * (L.getD (2 * j) 0 : ℝ) ^ 3) ^ 2 := by ring
        have hP_pow : Ppref (2 * (j + 1)) ^ 3 < D ^ (1 - (1 / 3 : ℝ) ^ j) * D ^ 2 := by
          have hsq : (Ppref (2 * j) * (L.getD (2 * j) 0 : ℝ) ^ 3) ^ 2 < D ^ 2 :=
            pow_lt_pow_left₀ hcube_cond (by positivity) (by norm_num)
          exact hP_lt.trans (mul_lt_mul' ih' hsq (by positivity) (by positivity))
        have hrhs_eq : D ^ (1 - (1 / 3 : ℝ) ^ j) * D ^ 2 =
            (D ^ (1 - (1 / 3 : ℝ) ^ (j + 1))) ^ 3 := by
          rw [← Real.rpow_natCast D 2, ← Real.rpow_natCast (D ^ _), ← Real.rpow_add hD_pos,
            ← Real.rpow_mul hD_pos.le]
          congr 1
          rw [pow_succ]
          push_cast; ring
        rw [hrhs_eq] at hP_pow
        exact (lt_of_pow_lt_pow_left₀ 3 (Real.rpow_nonneg hD_pos.le _) hP_pow).le
    have hpref_k := hstep_pref k le_rfl
    have hn1_eq : n - 1 = 2 * k := by omega
    rw [← hn1_eq] at hpref_k
    have hcube_ge : D ^ ((1 / 3 : ℝ) ^ k) ≤ (L.getD (n - 1) 0 : ℝ) ^ 3 := by
      have h1 : D / D ^ (1 - (1 / 3 : ℝ) ^ k) = D ^ ((1 / 3 : ℝ) ^ k) := by
        have hD_split : D = D ^ (1 - (1 / 3 : ℝ) ^ k) * D ^ ((1 / 3 : ℝ) ^ k) := by
          rw [← Real.rpow_add hD_pos]; simp
        conv_lhs => lhs; rw [hD_split]
        have hne : D ^ (1 - (1 / 3 : ℝ) ^ k) ≠ 0 := (Real.rpow_pos_of_pos hD_pos _).ne'
        field_simp [hne]
      have h2 : D / D ^ (1 - (1 / 3 : ℝ) ^ k) ≤ D / Ppref (n - 1) :=
        div_le_div_of_nonneg_left hD_pos.le (hPpref_pos _ (by omega)) hpref_k
      have h3 : D / Ppref (n - 1) ≤ (L.getD (n - 1) 0 : ℝ) ^ 3 :=
        (div_le_iff₀ (hPpref_pos _ (by omega))).mpr (by linarith)
      linarith
    have hrhs_pow := rpow_one_third_le_of_le_cube (Real.rpow_pos_of_pos hD_pos _).le
      (hL_pos (n - 1) (by omega)).le hcube_ge
    have heq_exp : (D ^ ((1 / 3 : ℝ) ^ k)) ^ (1 / 3 : ℝ) = D ^ ((1 / 3 : ℝ) ^ (k + 1)) := by
      rw [← Real.rpow_mul hD_pos.le, pow_succ]
    rwa [← heq_exp]

end

end BuchstabSwitching
end SphMS

namespace SphMS
/-!
# Inductive BJS Lemma 11 `T_sum` Bound

Proves `T_sum_le_fHat_add_E_bjs_seq` (depth-dependent `K_seq`),
`T_sum_le_fHat_add_E_bjs_of_lower_bound`, and `T_sum_le_fHat_add_E_bjs`.
-/

namespace BuchstabSwitching

open MeasureTheory intervalIntegral Set Filter

noncomputable section

private lemma T_sum_filter_lt_eq_self {g : ℕ → ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hodd : Odd n) {D : ℝ} (_hD : 0 < D) {P : Finset ℕ} (_hP : ∀ p ∈ P, 1 ≤ p) :
    T_sum g n D P = T_sum g n D (P.filter (fun p : ℕ => (p : ℝ) < D ^ (1 / 3 : ℝ))) := by
  let z' : ℝ := D ^ (1 / 3 : ℝ)
  let P' : Finset ℕ := P.filter (fun p : ℕ => (p : ℝ) < z')
  have hS_sub : ∀ S ∈ (P.powersetCard n).filter (riTermPred D), ∀ p ∈ S, (p : ℝ) < z' := by
    intro S hS p hp
    have hmem := Finset.mem_filter.mp hS
    rcases Finset.mem_powersetCard.mp hmem.1 with ⟨hSP, hScard⟩
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let L := descPrimes S
    have hlen : L.length = n := by dsimp [L, descPrimes]; rw [Finset.length_sort, hScard]
    have hfor := (riTermCond_iff_forall D 1 L (by omega)).mp hmem.2
    have h0_lt : 0 < L.length - 1 := by omega
    have h0_par : 0 % 2 = (L.length - 1) % 2 := by
      rw [hlen]; obtain ⟨k, hk⟩ := hodd; omega
    have hcond := hfor.1 0 h0_lt h0_par
    rw [one_mul, Finset.prod_range_one] at hcond
    have h0L : 0 < L.length := by omega
    have hmax_eq : L.getD 0 0 = S.max' hSne := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0L]
      apply le_antisymm
      · exact Finset.le_max' S _ ((Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem h0L))
      · refine Finset.max'_le S _ _ fun q hq => ?_
        rcases List.mem_iff_getElem.mp ((Finset.mem_sort (· ≥ ·)).mpr hq) with ⟨i, hi, rfl⟩
        by_cases hi0 : i = 0
        · subst hi0; exact le_rfl
        · exact (S.sortedGT_sort.getElem_lt_getElem_iff.mpr (by omega)).le
    have hmax3 : (S.max' hSne : ℝ) ^ 3 < D := by
      rw [← hmax_eq]
      linarith
    have hp_le_max : (p : ℝ) ≤ (S.max' hSne : ℝ) := Nat.cast_le.mpr (Finset.le_max' S p hp)
    have hp3 : (p : ℝ) ^ 3 < D :=
      lt_of_le_of_lt (pow_le_pow_left₀ (Nat.cast_nonneg _) hp_le_max 3) hmax3
    exact lt_rpow_one_third_of_cube_lt (Nat.cast_nonneg _) hp3
  have hfilt_eq : (P.powersetCard n).filter (riTermPred D) =
      (P'.powersetCard n).filter (riTermPred D) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hSP, hScard⟩, hri⟩
      have hSmem : S ∈ (P.powersetCard n).filter (riTermPred D) :=
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hSP, hScard⟩, hri⟩
      exact ⟨⟨fun p hp => Finset.mem_filter.mpr ⟨hSP hp, hS_sub S hSmem p hp⟩, hScard⟩, hri⟩
    · rintro ⟨⟨hSP', hScard⟩, hri⟩
      exact ⟨⟨fun p hp => (Finset.mem_filter.mp (hSP' hp)).1, hScard⟩, hri⟩
  rw [T_sum, T_sum, hfilt_eq]
  refine Finset.sum_congr rfl fun S hS => ?_
  split_ifs with hSne
  · congr 2
    have hSmem : S ∈ (P.powersetCard n).filter (riTermPred D) := by
      rwa [hfilt_eq]
    have hmin_lt : (S.min' hSne : ℝ) < z' := hS_sub S hSmem (S.min' hSne) (Finset.min'_mem S hSne)
    ext q
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hqP, hqmin⟩ => ⟨⟨hqP, lt_trans (Nat.cast_lt.mpr hqmin) hmin_lt⟩, hqmin⟩,
      fun ⟨⟨hqP, _⟩, hqmin⟩ => ⟨hqP, hqmin⟩⟩
  · rfl

/-- **Main BJS Lemma 11 Inductive Bound (Depth-Dependent `K_seq`)**:
For `n ≥ 1`, `1 < z`, `z^2 ≤ D` (if `n` even) or `z ≤ D` (if `n` odd), if every step `m ≤ n`
satisfies `1 ≤ K_seq m` and `AllLevelsMertensCondFrom g P u (K_seq m)` for some `1 ≤ u ≤ u_bjs n D z`,
then `T_sum g n D P ≤ sieveV g P * (fHat n s + E_bjs_seq K_seq n s)` where `s = log D / log z`. -/
theorem T_sum_le_fHat_add_E_bjs_seq :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ {g : ℕ → ℝ} {P : Finset ℕ} {z D u : ℝ} {K_seq : ℕ → ℝ},
        1 < z →
        (if n % 2 = 0 then z ^ 2 ≤ D else z ≤ D) →
        (∀ p ∈ P, 2 ≤ p ∧ (p : ℝ) < z) →
        (∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1) →
        1 ≤ u → u ≤ u_bjs n D z →
        (∀ m, 1 ≤ m → m ≤ n → 1 ≤ K_seq m ∧ AllLevelsMertensCondFrom g P u (K_seq m)) →
        T_sum g n D P ≤
          sieveV g P * (fHat n (Real.log D / Real.log z) + E_bjs_seq K_seq n (Real.log D / Real.log z)) := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · omega
    rcases m with _ | m'
    · -- Base case `n = 1`
      intro g P z D u K_seq hz hDz hP hg hu_ge hu_le hK_seq
      norm_num at hDz
      set s : ℝ := Real.log D / Real.log z
      have hlogz_pos : 0 < Real.log z := Real.log_pos hz
      have hD_gt1 : 1 < D := lt_of_lt_of_le hz hDz
      have hlogD_pos : 0 < Real.log D := Real.log_pos hD_gt1
      have hs_ge1 : 1 ≤ s := (one_le_div hlogz_pos).mpr (Real.log_le_log (by linarith) hDz)
      have hVP_nn : 0 ≤ sieveV g P := sieveV_nonneg fun p hp => (hg p hp).2
      have hK1 : 1 ≤ K_seq 1 := (hK_seq 1 le_rfl le_rfl).1
      have hCond1 : AllLevelsMertensCondFrom g P u (K_seq 1) := (hK_seq 1 le_rfl le_rfl).2
      rcases lt_or_ge s 3 with hs3 | hs3
      · have hD_lt_z3 : D < z ^ 3 := by
          have hlog_lt : Real.log D < 3 * Real.log z := by
            have := (div_lt_iff₀ hlogz_pos).mp hs3
            linarith
          have hlog_z3 : Real.log (z ^ 3) = 3 * Real.log z := by rw [Real.log_pow]; norm_num
          rw [← hlog_z3] at hlog_lt
          exact (Real.log_lt_log_iff (by linarith) (by positivity)).mp hlog_lt
        set w : ℝ := D ^ (1 / 3 : ℝ)
        have hw_gt1 : 1 < w := Real.one_lt_rpow hD_gt1 (by norm_num)
        have hw_ltz : w < z := rpow_one_third_lt_of_lt_cube (by linarith) (by positivity) hD_lt_z3
        have hw_ge_u : u ≤ w := by simpa [u_bjs, w, one_div] using hu_le
        have hT1_eq : T_sum g 1 D P =
            sieveV g (P.filter (fun p : ℕ => (p : ℝ) < w)) - sieveV g P := by
          rw [T_sum_one]
          have hfilt : P.filter (fun p : ℕ => D ≤ (p : ℝ) ^ 3) =
              P.filter (fun p : ℕ => w ≤ (p : ℝ)) := by
            ext p
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hpP, hDp⟩
              refine ⟨hpP, ?_⟩
              have h1 := Real.rpow_le_rpow (by linarith) hDp (by norm_num : (0 : ℝ) ≤ 1 / 3)
              have h2 : ((p : ℝ) ^ 3) ^ (1 / 3 : ℝ) = (p : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
              linarith
            · rintro ⟨hpP, hwp⟩
              refine ⟨hpP, ?_⟩
              have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ w) hwp 3
              have h2 : w ^ 3 = D := by
                dsimp [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
              linarith
          rw [hfilt, sum_filter_ge_mul_sieveV_eq]
        have hcond := hCond1 hw_gt1 hw_ge_u hw_ltz.le
        have hfilt_z : P.filter (fun p : ℕ => (p : ℝ) < z) = P := by
          ext p; simp only [Finset.mem_filter]
          exact ⟨fun h => h.1, fun hp => ⟨hp, (hP p hp).2⟩⟩
        rw [hfilt_z] at hcond
        have hlogw : Real.log w = (1 / 3 : ℝ) * Real.log D := by
          dsimp [w]; rw [Real.log_rpow (by linarith)]
        have hratio : Real.log z / Real.log w = 3 / s := by
          rw [hlogw]
          dsimp [s]
          have hlogD_ne : Real.log D ≠ 0 := hlogD_pos.ne'
          have hlogz_ne : Real.log z ≠ 0 := hlogz_pos.ne'
          field_simp [hlogD_ne, hlogz_ne]
        rw [hratio] at hcond
        rw [fHat_one_of_Icc hs_ge1 hs3.le, E_bjs_seq_one_of_Ico K_seq hs_ge1 hs3]
        have hcalc : sieveV g P * ((3 - s) / s + 3 / s * (K_seq 1 - 1)) =
            K_seq 1 * (3 / s) * sieveV g P - sieveV g P := by
          have hs_ne : s ≠ 0 := (by linarith : 0 < s).ne'
          field_simp [hs_ne]; ring
        linarith
      · have hz3_le_D : z ^ 3 ≤ D := by
          have hle : 3 * Real.log z ≤ Real.log D := (le_div_iff₀ hlogz_pos).mp hs3
          have hlog_z3 : Real.log (z ^ 3) = 3 * Real.log z := by rw [Real.log_pow]; norm_num
          rw [← hlog_z3] at hle
          exact (Real.log_le_log_iff (by positivity) (by linarith)).mp hle
        have hT_zero : T_sum g 1 D P = 0 := by
          rw [T_sum_one]
          have hemp : P.filter (fun p : ℕ => D ≤ (p : ℝ) ^ 3) = ∅ := by
            ext p
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hpP hDp
            have hp_lt : (p : ℝ) ^ 3 < z ^ 3 :=
              pow_lt_pow_left₀ (hP p hpP).2 (Nat.cast_nonneg _) (by norm_num)
            linarith
          rw [hemp, Finset.sum_empty]
        rw [hT_zero, fHat_one_of_ge_three hs3, E_bjs_seq_one_of_ge_three K_seq hs3, add_zero, mul_zero]
    · -- Inductive step `n = m' + 2 ≥ 2`
      intro g P z D u K_seq hz hDz hP hg hu_ge hu_le hK_seq
      set n : ℕ := m' + 2
      have hn2 : 2 ≤ n := by omega
      set m : ℕ := m' + 1
      have hm1 : 1 ≤ m := by omega
      have hmn : m < n := by omega
      set s : ℝ := Real.log D / Real.log z
      have hlogz_pos : 0 < Real.log z := Real.log_pos hz
      have hP_pos : ∀ p ∈ P, 1 ≤ p := fun p hp => by have := (hP p hp).1; omega
      have hP_ltz : ∀ p ∈ P, (p : ℝ) < z := fun p hp => (hP p hp).2
      have hVP_nn : 0 ≤ sieveV g P := sieveV_nonneg fun p hp => (hg p hp).2
      have hstep_ge : ∀ (z₀ : ℝ) (P₀ : Finset ℕ),
          1 < z₀ → z₀ ^ 2 ≤ D → (Odd n → z₀ ^ 3 ≤ D) →
          (∀ p ∈ P₀, 2 ≤ p ∧ (p : ℝ) < z₀) →
          (∀ p ∈ P₀, 0 ≤ g p ∧ g p ≤ 1) →
          u ≤ u_bjs n D z₀ →
          (∀ j, 1 ≤ j → j ≤ n → 1 ≤ K_seq j ∧ AllLevelsMertensCondFrom g P₀ u (K_seq j)) →
          T_sum g n D P₀ ≤
            sieveV g P₀ * (fHat n (Real.log D / Real.log z₀) +
              E_bjs_seq K_seq n (Real.log D / Real.log z₀)) := by
        intro z₀ P₀ hz₀ hz₀2 hz₀3 hP₀ hg₀ hu_le₀ hK_seq₀
        set s₀ : ℝ := Real.log D / Real.log z₀
        have hlogz₀_pos : 0 < Real.log z₀ := Real.log_pos hz₀
        have hD_gt_z₀ : z₀ ≤ D := by nlinarith
        have hD_gt1 : 1 < D := lt_of_lt_of_le hz₀ hD_gt_z₀
        have hD_pos : 0 < D := by linarith
        have hlogD_pos : 0 < Real.log D := Real.log_pos hD_gt1
        have hs₀_ge2 : 2 ≤ s₀ := by
          rw [show s₀ = Real.log D / Real.log z₀ from rfl, le_div_iff₀ hlogz₀_pos]
          have h1 := Real.log_le_log (by positivity) hz₀2
          rw [Real.log_pow] at h1; push_cast at h1; linarith
        have hs₀_pos : 0 < s₀ := by linarith
        have hP₀_pos : ∀ p ∈ P₀, 1 ≤ p := fun p hp => by have := (hP₀ p hp).1; omega
        have hP₀_ltz : ∀ p ∈ P₀, (p : ℝ) < z₀ := fun p hp => (hP₀ p hp).2
        have hT_rec : T_sum g n D P₀ =
            ∑ p ∈ P₀.filter (fun p : ℕ => u ≤ (p : ℝ)),
              g p * T_sum g m (D / (p : ℝ)) (P₀.filter (· < p)) := by
          have hrec_full : T_sum g n D P₀ =
              ∑ p ∈ P₀, g p * T_sum g m (D / (p : ℝ)) (P₀.filter (· < p)) := by
            by_cases hn_ev : n % 2 = 0
            · have hm_odd : m % 2 = 1 := by omega
              exact T_sum_recursion_even_step g m hm1 hm_odd D P₀ hP₀_pos
            · have hn_odd : Odd n := Nat.odd_iff.mpr (by omega)
              have hm_ev : m % 2 = 0 := by omega
              rw [T_sum_recursion_odd_step g m hm1 hm_ev D P₀ hP₀_pos]
              have hfilt : P₀.filter (fun p : ℕ => (p : ℝ) ^ 3 < D) = P₀ := by
                ext p; simp only [Finset.mem_filter]
                exact ⟨fun h => h.1, fun hp => ⟨hp, lt_of_lt_of_le
                  (pow_lt_pow_left₀ (hP₀_ltz p hp) (Nat.cast_nonneg _) (by norm_num)) (hz₀3 hn_odd)⟩⟩
              rw [hfilt]
          rw [hrec_full, Finset.sum_filter]
          refine Finset.sum_congr rfl fun p hp => ?_
          split_ifs with hup
          · rfl
          · have hpu : (p : ℝ) < u := lt_of_not_ge hup
            have hT_zero : T_sum g m (D / (p : ℝ)) (P₀.filter (· < p)) = 0 := by
              rw [T_sum]
              refine Finset.sum_eq_zero fun S' hS' => ?_
              exfalso
              have hmem' := Finset.mem_filter.mp hS'
              rcases Finset.mem_powersetCard.mp hmem'.1 with ⟨hS'sub, hS'card⟩
              have hS'ne : S'.Nonempty := Finset.card_pos.mp (by rw [hS'card]; omega)
              have hp_gt : ∀ q ∈ S', q < p := fun q hq => (Finset.mem_filter.mp (hS'sub hq)).2
              have hp_nmem : p ∉ S' := fun h => Nat.lt_irrefl p (hp_gt p h)
              have hS'P : S' ⊆ P₀ := fun q hq => (Finset.mem_filter.mp (hS'sub hq)).1
              have hcond_ins : if S'.card % 2 = 0 then (p : ℝ) ^ 3 < D else True := by
                split_ifs with hpar
                · have hodd_n : Odd n := by rw [Nat.odd_iff]; omega
                  exact lt_of_lt_of_le
                    (pow_lt_pow_left₀ (hP₀_ltz p hp) (Nat.cast_nonneg _) (by norm_num)) (hz₀3 hodd_n)
              have hri : riTermPred D (insert p S') :=
                (riTermPred_insert (hP₀_pos p hp) hp_gt hS'ne).mpr ⟨hcond_ins, hmem'.2⟩
              have hmem_ins : insert p S' ∈ (P₀.powersetCard n).filter (riTermPred D) :=
                Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨hp, hS'P⟩,
                  by rw [Finset.card_insert_of_notMem hp_nmem, hS'card]⟩, hri⟩
              have hmin_gt := T_sum_prefix_min_gt (by omega : 1 ≤ n) hz₀ hD_gt_z₀ hP₀_pos hP₀_ltz
                hmem_ins (Finset.insert_nonempty p S')
              have hmin_le : ((insert p S').min' (Finset.insert_nonempty p S') : ℝ) ≤ (p : ℝ) :=
                Nat.cast_le.mpr (Finset.min'_le _ _ (Finset.mem_insert_self p S'))
              linarith
            rw [hT_zero, mul_zero]
        have hterm_le : ∀ p ∈ P₀.filter (fun p : ℕ => u ≤ (p : ℝ)),
            g p * T_sum g m (D / (p : ℝ)) (P₀.filter (· < p)) ≤
              g p * sieveV g (P₀.filter (· < p)) *
                (fHat m (Real.log (D / (p : ℝ)) / Real.log (p : ℝ)) +
                  E_bjs_seq K_seq m (Real.log (D / (p : ℝ)) / Real.log (p : ℝ))) := by
          intro p hp
          have hpP : p ∈ P₀ := (Finset.mem_filter.mp hp).1
          have hup : u ≤ (p : ℝ) := (Finset.mem_filter.mp hp).2
          have hp2 : 2 ≤ p := (hP₀ p hpP).1
          have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
          have hp_ltz : (p : ℝ) < z₀ := hP₀_ltz p hpP
          have hDp_cond : if m % 2 = 0 then (p : ℝ) ^ 2 ≤ D / (p : ℝ) else (p : ℝ) ≤ D / (p : ℝ) := by
            split_ifs with hm_ev
            · have hn_odd : Odd n := by rw [Nat.odd_iff]; omega
              have h3 : (p : ℝ) ^ 3 ≤ D :=
                (pow_le_pow_left₀ (Nat.cast_nonneg _) hp_ltz.le 3).trans (hz₀3 hn_odd)
              rw [le_div_iff₀ (by linarith)]; linarith
            · have h2 : (p : ℝ) ^ 2 ≤ D :=
                (pow_le_pow_left₀ (Nat.cast_nonneg _) hp_ltz.le 2).trans hz₀2
              rw [le_div_iff₀ (by linarith)]; linarith
          have hu_le_m : u ≤ u_bjs m (D / (p : ℝ)) (p : ℝ) := by
            refine hu_le₀.trans ?_
            by_cases hm_ev : m % 2 = 0
            · have hn_odd : n % 2 = 1 := by omega
              have hn_eq : (n + 1) / 2 = m / 2 + 1 := by omega
              simp only [u_bjs, hm_ev, hn_odd, one_ne_zero, ↓reduceIte]
              have hp3_le_D : (p : ℝ) ^ 3 ≤ D :=
                (pow_le_pow_left₀ (Nat.cast_nonneg _) hp_ltz.le 3).trans (hz₀3 (Nat.odd_iff.mpr hn_odd))
              have hbase : D ^ (1 / 3 : ℝ) ≤ (D / (p : ℝ)) / (p : ℝ) := by
                have hp2_pos : 0 < (p : ℝ) ^ 2 := by positivity
                rw [div_div, ← sq, le_div_iff₀ hp2_pos]
                have hpow : (p : ℝ) ^ 2 ≤ D ^ (2 / 3 : ℝ) := by
                  have h1 := Real.rpow_le_rpow (by positivity) hp3_le_D (by norm_num : (0 : ℝ) ≤ 2 / 3)
                  have h2 : ((p : ℝ) ^ 3) ^ (2 / 3 : ℝ) = (p : ℝ) ^ 2 := by
                    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_natCast]
                    norm_num
                  linarith
                calc D ^ (1 / 3 : ℝ) * (p : ℝ) ^ 2
                    ≤ D ^ (1 / 3 : ℝ) * D ^ (2 / 3 : ℝ) := mul_le_mul_of_nonneg_left hpow (by positivity)
                  _ = D := by rw [← Real.rpow_add hD_pos]; norm_num
              have hle_rpow := Real.rpow_le_rpow (by positivity) hbase (by positivity : 0 ≤ (1 / 3 : ℝ) ^ (m / 2))
              have hlhs : (D ^ (1 / 3 : ℝ)) ^ ((1 / 3 : ℝ) ^ (m / 2)) = D ^ ((1 / 3 : ℝ) ^ ((n + 1) / 2)) := by
                rw [← Real.rpow_mul hD_pos.le, hn_eq, pow_succ']
              linarith
            · have hn_ev : n % 2 = 0 := by omega
              have hdiv_eq : (m + 1) / 2 = n / 2 := by omega
              simp only [u_bjs, hm_ev, hn_ev, ↓reduceIte, hdiv_eq]
              have hbase : D / z₀ ≤ D / (p : ℝ) := div_le_div_of_nonneg_left hD_pos.le (by linarith) hp_ltz.le
              exact Real.rpow_le_rpow (by positivity) hbase (by positivity)
          have hIH := ih m hmn hm1 (g := g) (P := P₀.filter (· < p)) (z := (p : ℝ)) (D := D / (p : ℝ))
            (u := u) (K_seq := K_seq) hp_gt1 hDp_cond
            (fun q hq => ⟨(hP₀ q (Finset.filter_subset _ P₀ hq)).1,
              Nat.cast_lt.mpr (Finset.mem_filter.mp hq).2⟩)
            (fun q hq => hg₀ q (Finset.filter_subset _ P₀ hq))
            hu_ge hu_le_m
            (fun j hj1 hjm => ⟨(hK_seq₀ j hj1 (by omega)).1,
              (hK_seq₀ j hj1 (by omega)).2.filter_nat_lt (hK_seq₀ j hj1 (by omega)).1
                (fun q hq => (hg₀ q hq).2) p⟩)
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hIH (hg₀ p hpP).1
        have hsum_le : T_sum g n D P₀ ≤
            ∑ p ∈ P₀.filter (fun p : ℕ => u ≤ (p : ℝ)),
              g p * sieveV g (P₀.filter (· < p)) *
                (fHat m (Real.log (D / (p : ℝ)) / Real.log (p : ℝ)) +
                  E_bjs_seq K_seq m (Real.log (D / (p : ℝ)) / Real.log (p : ℝ))) := by
          rw [hT_rec]
          exact Finset.sum_le_sum hterm_le
        have hK_m : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ K_seq j := fun j hj1 hjm => (hK_seq₀ j hj1 (by omega)).1
        have hK_n₀ : 1 ≤ K_seq n := (hK_seq₀ n (by omega) le_rfl).1
        have hCond_n₀ : AllLevelsMertensCondFrom g P₀ u (K_seq n) := (hK_seq₀ n (by omega) le_rfl).2
        set φ : ℝ → ℝ := fun x => fHat m x + E_bjs_seq K_seq m x
        have hφ_nn : ∀ t, 1 ≤ t → 0 ≤ φ t := fun t _ =>
          (add_nonneg (fHat_nonneg m t) (E_bjs_seq_nonneg m hK_m t))
        have hφ_anti : AntitoneOn φ (Set.Ici 1) :=
          (fHat_antitone m hm1).add (E_bjs_seq_antitone m hm1 hK_m)
        have hφ_supp : ∀ t, (n : ℝ) + 3 ≤ t → φ (t - 1) = 0 := fun t ht => by
          have hm2 : (m : ℝ) + 2 ≤ t - 1 := by
            have hnm : (n : ℝ) = (m : ℝ) + 1 := by exact_mod_cast (by omega : n = m + 1)
            linarith
          simp [φ, fHat_support m hm1 hm2, E_bjs_seq_support K_seq m hm1 hm2]
        have hs₀M : s₀ ≤ (n : ℝ) + 3 ∨ (n : ℝ) + 3 < s₀ := le_or_gt s₀ ((n : ℝ) + 3)
        rcases hs₀M with hs₀_le | hs₀_gt
        · have habel := abel_summation_bjs hz₀ hz₀2 hK_n₀ hu_ge hs₀_le
            (fun p hp => (hP₀ p hp).1) hP₀_ltz hg₀ hCond_n₀ hφ_nn hφ_anti hφ_supp
          have hE_int : IntervalIntegrable (fun t => E_bjs_seq K_seq m (t - 1)) volume s₀ ((n : ℝ) + 3) := by
            refine AntitoneOn.intervalIntegrable ?_
            rw [uIcc_of_le hs₀_le]
            intro x hx y hy hxy
            exact (E_bjs_seq_antitone m hm1 hK_m)
              (by simp only [Set.mem_Ici]; linarith [hs₀_ge2, hx.1])
              (by simp only [Set.mem_Ici]; linarith [hs₀_ge2, hy.1]) (by linarith)
          have hf_int : IntervalIntegrable (fun t => fHat m (t - 1)) volume s₀ ((n : ℝ) + 3) := by
            refine AntitoneOn.intervalIntegrable ?_
            rw [uIcc_of_le hs₀_le]
            intro x hx y hy hxy
            exact (fHat_antitone m hm1)
              (by simp only [Set.mem_Ici]; linarith [hs₀_ge2, hx.1])
              (by simp only [Set.mem_Ici]; linarith [hs₀_ge2, hy.1]) (by linarith)
          have hI_split : ∫ t in s₀..((n : ℝ) + 3), φ (t - 1) =
              (∫ t in s₀..((n : ℝ) + 3), fHat m (t - 1)) +
              (∫ t in s₀..((n : ℝ) + 3), E_bjs_seq K_seq m (t - 1)) :=
            intervalIntegral.integral_add hf_int hE_int
          have hf_tail : (1 / s₀) * ∫ t in s₀..((n : ℝ) + 3), fHat m (t - 1) = fHat n s₀ := by
            have hm3 : (m : ℝ) + 3 ≤ (n : ℝ) + 3 := by
              have hnm : (n : ℝ) = (m : ℝ) + 1 := by exact_mod_cast (by omega : n = m + 1)
              linarith
            have htail := fHat_tail_integral m hm1 (s := s₀) (M := (n : ℝ) + 3) hm3
            have hnm_eq : m + 1 = n := by omega
            rw [hnm_eq] at htail
            by_cases hn_ev : Even n
            · exact (htail.1 hn_ev hs₀_ge2).symm
            · have hn_odd : Odd n := Nat.not_even_iff_odd.mp hn_ev
              have hs₀_ge3 : 3 ≤ s₀ := by
                rw [show s₀ = Real.log D / Real.log z₀ from rfl, le_div_iff₀ hlogz₀_pos]
                have h1 := Real.log_le_log (by positivity) (hz₀3 hn_odd)
                rw [Real.log_pow] at h1; push_cast at h1; linarith
              exact (htail.2 hn_odd hs₀_ge3).symm
          have hE_eq : E_bjs_seq K_seq n s₀ =
              (K_seq n - 1) * (fHat m (s₀ - 1) + E_bjs_seq K_seq m (s₀ - 1)) +
                (K_seq n / s₀) * (∫ t in s₀..((n : ℝ) + 3), E_bjs_seq K_seq m (t - 1)) +
                ((K_seq n - 1) / s₀) * ∫ t in s₀..((n : ℝ) + 3), fHat m (t - 1) := by
            have hmn_sub : n - 1 = m := by omega
            by_cases hn_ev : Even n
            · simpa [hmn_sub] using E_bjs_seq_even_of_ge_two K_seq hn2 hn_ev hs₀_ge2
            · have hn_odd : Odd n := Nat.not_even_iff_odd.mp hn_ev
              have hn3 : 3 ≤ n := by obtain ⟨k, hk⟩ := hn_odd; omega
              have hs₀_ge3 : 3 ≤ s₀ := by
                rw [show s₀ = Real.log D / Real.log z₀ from rfl, le_div_iff₀ hlogz₀_pos]
                have h1 := Real.log_le_log (by positivity) (hz₀3 hn_odd)
                rw [Real.log_pow] at h1; push_cast at h1; linarith
              simpa [hmn_sub] using E_bjs_seq_odd_of_ge_three K_seq hn3 hn_odd hs₀_ge3
          have hbracket_eq : (K_seq n - 1) * φ (s₀ - 1) +
              (K_seq n / s₀) * ∫ t in s₀..((n : ℝ) + 3), φ (t - 1) =
              fHat n s₀ + E_bjs_seq K_seq n s₀ := by
            rw [hI_split, hE_eq]
            dsimp [φ]
            have h1 : (K_seq n / s₀) * ∫ t in s₀..((n : ℝ) + 3), fHat m (t - 1) =
                (1 / s₀) * (∫ t in s₀..((n : ℝ) + 3), fHat m (t - 1)) +
                ((K_seq n - 1) / s₀) * ∫ t in s₀..((n : ℝ) + 3), fHat m (t - 1) := by
              have hs₀_ne : s₀ ≠ 0 := hs₀_pos.ne'
              field_simp [hs₀_ne]; ring
            linarith [hf_tail]
          have hVP₀_nn : 0 ≤ sieveV g P₀ := sieveV_nonneg fun p hp => (hg₀ p hp).2
          calc T_sum g n D P₀
              ≤ ∑ p ∈ P₀.filter (fun p : ℕ => u ≤ (p : ℝ)),
                  g p * sieveV g (P₀.filter (· < p)) *
                    φ (Real.log (D / (p : ℝ)) / Real.log (p : ℝ)) := hsum_le
            _ ≤ sieveV g P₀ * ((K_seq n - 1) * φ (s₀ - 1) +
                  (K_seq n / s₀) * ∫ t in s₀..((n : ℝ) + 3), φ (t - 1)) := habel
            _ = sieveV g P₀ * (fHat n s₀ + E_bjs_seq K_seq n s₀) := by rw [hbracket_eq]
        · have hsum_zero :
              ∑ p ∈ P₀.filter (fun p : ℕ => u ≤ (p : ℝ)),
                g p * sieveV g (P₀.filter (· < p)) *
                  φ (Real.log (D / (p : ℝ)) / Real.log (p : ℝ)) = 0 := by
            refine Finset.sum_eq_zero fun p hp => ?_
            have hpP : p ∈ P₀ := (Finset.mem_filter.mp hp).1
            have hp2 : 2 ≤ p := (hP₀ p hpP).1
            have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
            have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
            have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
            have hlogp_lt : Real.log (p : ℝ) < Real.log z₀ := Real.log_lt_log hp_pos (hP₀_ltz p hpP)
            have hs_lt : s₀ < Real.log D / Real.log (p : ℝ) :=
              div_lt_div_of_pos_left hlogD_pos hlogp_pos hlogp_lt
            have hsub : Real.log (D / (p : ℝ)) / Real.log (p : ℝ) =
                Real.log D / Real.log (p : ℝ) - 1 := by
              rw [Real.log_div (by linarith : D ≠ 0) hp_pos.ne', sub_div, div_self hlogp_pos.ne']
            have hge_supp : (n : ℝ) + 3 ≤ Real.log (D / (p : ℝ)) / Real.log (p : ℝ) + 1 := by
              linarith
            have hzero := hφ_supp (Real.log (D / (p : ℝ)) / Real.log (p : ℝ) + 1) hge_supp
            simp only [add_sub_cancel_right] at hzero
            rw [hzero, mul_zero]
          have hT_le0 : T_sum g n D P₀ ≤ 0 := by linarith [hsum_le, hsum_zero]
          have hVP₀_nn : 0 ≤ sieveV g P₀ := sieveV_nonneg fun p hp => (hg₀ p hp).2
          have hK_n_all : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ K_seq j := fun j hj1 hjn => (hK_seq₀ j hj1 hjn).1
          have hrhs_nn : 0 ≤ sieveV g P₀ * (fHat n s₀ + E_bjs_seq K_seq n s₀) :=
            mul_nonneg hVP₀_nn (add_nonneg (fHat_nonneg n s₀) (E_bjs_seq_nonneg n hK_n_all s₀))
          linarith
      -- Dispatch on parity of `n` and whether `s ≥ 3` or `1 ≤ s < 3`
      by_cases hn_ev : n % 2 = 0
      · simp only [hn_ev, ↓reduceIte] at hDz
        exact hstep_ge z P hz hDz (fun hodd => absurd (Nat.even_iff.mpr hn_ev) (Nat.not_even_iff_odd.mpr hodd))
          hP hg hu_le hK_seq
      · have hn_odd : Odd n := Nat.odd_iff.mpr (by omega)
        have hn3 : 3 ≤ n := by obtain ⟨k, hk⟩ := hn_odd; omega
        simp only [hn_ev, ↓reduceIte] at hDz
        have hD_gt1 : 1 < D := lt_of_lt_of_le hz hDz
        have hlogD_pos : 0 < Real.log D := Real.log_pos hD_gt1
        have hs_ge1 : 1 ≤ s := (one_le_div hlogz_pos).mpr (Real.log_le_log (by linarith) hDz)
        rcases le_or_gt 3 s with hs3 | hs3
        · have hz3 : z ^ 3 ≤ D := by
            have hle : 3 * Real.log z ≤ Real.log D := (le_div_iff₀ hlogz_pos).mp hs3
            have hlog_z3 : Real.log (z ^ 3) = 3 * Real.log z := by rw [Real.log_pow]; norm_num
            rw [← hlog_z3] at hle
            exact (Real.log_le_log_iff (by positivity) (by linarith)).mp hle
          have hz2 : z ^ 2 ≤ D := by nlinarith
          exact hstep_ge z P hz hz2 (fun _ => hz3) hP hg hu_le hK_seq
        · -- `1 ≤ s < 3` and `n ≥ 3` odd: reduce to `z' = D ^ (1/3)` where `s' = 3`
          set z' : ℝ := D ^ (1 / 3 : ℝ)
          set P' : Finset ℕ := P.filter (fun p : ℕ => (p : ℝ) < z')
          have hz'_gt1 : 1 < z' := Real.one_lt_rpow hD_gt1 (by norm_num)
          have hz'3 : z' ^ 3 = D := by
            dsimp [z']; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
          have hz'2 : z' ^ 2 ≤ D := by
            have h1 : z' ^ 2 ≤ z' ^ 3 := pow_le_pow_right₀ hz'_gt1.le (by norm_num)
            linarith
          have hz'_lt_z : z' < z := by
            have hD_lt_z3 : D < z ^ 3 := by
              have hlt : Real.log D < 3 * Real.log z := (div_lt_iff₀ hlogz_pos).mp hs3
              have hlog_z3 : Real.log (z ^ 3) = 3 * Real.log z := by rw [Real.log_pow]; norm_num
              rw [← hlog_z3] at hlt
              exact (Real.log_lt_log_iff (by linarith) (by positivity)).mp hlt
            exact rpow_one_third_lt_of_lt_cube (by linarith) (by positivity) hD_lt_z3
          have hu_le' : u ≤ u_bjs n D z' := by
            simpa [u_bjs, hn_ev] using hu_le
          have hK_seq' : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ K_seq j ∧ AllLevelsMertensCondFrom g P' u (K_seq j) :=
            fun j hj1 hjn => ⟨(hK_seq j hj1 hjn).1,
              (hK_seq j hj1 hjn).2.filter_lt (hK_seq j hj1 hjn).1 (fun q hq => (hg q hq).2) z'⟩
          have h3 := hstep_ge z' P' hz'_gt1 hz'2 (fun _ => hz'3.le)
            (fun p hp => ⟨(hP p (Finset.filter_subset _ P hp)).1, (Finset.mem_filter.mp hp).2⟩)
            (fun p hp => hg p (Finset.filter_subset _ P hp)) hu_le' hK_seq'
          have hlogz' : Real.log z' = (1 / 3 : ℝ) * Real.log D := by
            dsimp [z']; rw [Real.log_rpow (by linarith)]
          have hs'_eq : Real.log D / Real.log z' = 3 := by
            rw [hlogz']
            have hlogD_ne : Real.log D ≠ 0 := hlogD_pos.ne'
            field_simp [hlogD_ne]
          rw [hs'_eq] at h3
          have hT_eq : T_sum g n D P = T_sum g n D P' :=
            T_sum_filter_lt_eq_self hn2 hn_odd (by linarith) hP_pos
          have hu_le_z' : u ≤ z' := by
            refine hu_le.trans ?_
            simp only [u_bjs, hn_ev, ↓reduceIte]
            have hexp_le : (1 / 3 : ℝ) ^ ((n + 1) / 2) ≤ 1 / 3 := by
              have hexp1 : 1 ≤ (n + 1) / 2 := by omega
              calc (1 / 3 : ℝ) ^ ((n + 1) / 2) ≤ (1 / 3 : ℝ) ^ 1 :=
                    pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp1
                _ = 1 / 3 := pow_one _
            exact Real.rpow_le_rpow_of_exponent_le hD_gt1.le hexp_le
          have hK_n : 1 ≤ K_seq n := (hK_seq n (by omega) le_rfl).1
          have hCond_n : AllLevelsMertensCondFrom g P u (K_seq n) := (hK_seq n (by omega) le_rfl).2
          have hV_ratio : sieveV g P' ≤ (3 * K_seq n / s) * sieveV g P := by
            have hcond := hCond_n hz'_gt1 hu_le_z' hz'_lt_z.le
            have hfilt_z : P.filter (fun p : ℕ => (p : ℝ) < z) = P := by
              ext p; simp only [Finset.mem_filter]
              exact ⟨fun h => h.1, fun hp => ⟨hp, hP_ltz p hp⟩⟩
            rw [hfilt_z] at hcond
            have hratio_eq : Real.log z / Real.log z' = 3 / s := by
              rw [hlogz']
              dsimp [s]
              have hlogD_ne : Real.log D ≠ 0 := hlogD_pos.ne'
              have hlogz_ne : Real.log z ≠ 0 := hlogz_pos.ne'
              field_simp [hlogD_ne, hlogz_ne]
            rw [hratio_eq] at hcond
            exact hcond.trans_eq (by ring)
          have hK_n_all : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ K_seq j := fun j hj1 hjn => (hK_seq j hj1 hjn).1
          have hbr_nn : 0 ≤ fHat n 3 + E_bjs_seq K_seq n 3 :=
            (add_nonneg (fHat_nonneg n 3) (E_bjs_seq_nonneg n hK_n_all 3))
          have hf_s_eq : (3 / s) * fHat n 3 = fHat n s := by
            have hnot1 : ¬ s < 1 := by linarith
            have hmod : (m' + 2) % 2 ≠ 0 := by
              intro h0; exact Nat.not_even_iff_odd.mpr hn_odd (Nat.even_iff.mpr h0)
            have hmax3 : max 3 s = 3 := max_eq_left hs3.le
            have hs_def : fHat n s = (1 / s) * ∫ t in (3 : ℝ)..((m' : ℝ) + 4), fHat (m' + 1) (t - 1) := by
              rw [show n = m' + 2 from rfl, fHat]
              simp only [hnot1, ↓reduceIte, hmod, hmax3]
            have h3_def : fHat n 3 = (1 / 3) * ∫ t in (3 : ℝ)..((m' : ℝ) + 4), fHat (m' + 1) (t - 1) := by
              rw [show n = m' + 2 from rfl, fHat]
              have hnot31 : ¬ (3 : ℝ) < 1 := by norm_num
              simp only [hnot31, ↓reduceIte, hmod, max_self]
            rw [hs_def, h3_def]
            have hs_ne : s ≠ 0 := (by linarith : 0 < s).ne'
            field_simp [hs_ne]
          have hE3_eq := E_bjs_seq_odd_of_ge_three K_seq hn3 hn_odd (le_refl 3)
          have hEs_eq := E_bjs_seq_odd_of_Ico K_seq hn3 hn_odd hs_ge1 hs3
          have hf3_eq : fHat n 3 = (1 / 3) * ∫ t in (3 : ℝ)..((n : ℝ) + 3), fHat (n - 1) (t - 1) := by
            have hm3 : (m : ℝ) + 3 ≤ (n : ℝ) + 3 := by
              have hnm : (n : ℝ) = (m : ℝ) + 1 := by exact_mod_cast (by omega : n = m + 1)
              linarith
            have htail := (fHat_tail_integral m hm1 (s := 3) (M := (n : ℝ) + 3) hm3).2
              (by simpa [show m + 1 = n by omega] using hn_odd) le_rfl
            simpa [show m + 1 = n by omega, show n - 1 = m by omega] using htail
          have hid : (3 * K_seq n / s) * (fHat n 3 + E_bjs_seq K_seq n 3) =
              fHat n s + E_bjs_seq K_seq n s := by
            rw [hE3_eq, hEs_eq, ← hf_s_eq]
            have hs_ne : s ≠ 0 := (by linarith : 0 < s).ne'
            have hsub : (3 * (K_seq n - 1) / s) * fHat n 3 +
                (3 * K_seq n / s) * (((K_seq n - 1) / 3) * (∫ t in (3 : ℝ)..((n : ℝ) + 3), fHat (n - 1) (t - 1))) =
                ((K_seq n ^ 2 - 1) / s) * ∫ t in (3 : ℝ)..((n : ℝ) + 3), fHat (n - 1) (t - 1) := by
              rw [hf3_eq]
              field_simp [hs_ne]
              ring
            calc (3 * K_seq n / s) * (fHat n 3 + ((K_seq n - 1) * (fHat (n - 1) (3 - 1) + E_bjs_seq K_seq (n - 1) (3 - 1)) +
                    K_seq n / 3 * (∫ t in (3 : ℝ)..((n : ℝ) + 3), E_bjs_seq K_seq (n - 1) (t - 1)) +
                    (K_seq n - 1) / 3 * (∫ t in (3 : ℝ)..((n : ℝ) + 3), fHat (n - 1) (t - 1))))
                = (3 / s) * fHat n 3 +
                    ((3 * (K_seq n - 1) / s) * fHat n 3 +
                      (3 * K_seq n / s) * (((K_seq n - 1) / 3) * (∫ t in (3 : ℝ)..((n : ℝ) + 3), fHat (n - 1) (t - 1)))) +
                    (3 * K_seq n * (K_seq n - 1) / s) * (fHat (n - 1) 2 + E_bjs_seq K_seq (n - 1) 2) +
                    (K_seq n ^ 2 / s) * (∫ t in (3 : ℝ)..((n : ℝ) + 3), E_bjs_seq K_seq (n - 1) (t - 1)) := by
                    norm_num; field_simp [hs_ne]; ring
              _ = (3 / s) * fHat n 3 +
                    ((3 * K_seq n * (K_seq n - 1) / s) * (fHat (n - 1) 2 + E_bjs_seq K_seq (n - 1) 2) +
                      K_seq n ^ 2 / s * (∫ t in (3 : ℝ)..((n : ℝ) + 3), E_bjs_seq K_seq (n - 1) (t - 1)) +
                      (K_seq n ^ 2 - 1) / s * (∫ t in (3 : ℝ)..((n : ℝ) + 3), fHat (n - 1) (t - 1))) := by
                    rw [hsub]; ring
          calc T_sum g n D P = T_sum g n D P' := hT_eq
            _ ≤ sieveV g P' * (fHat n 3 + E_bjs_seq K_seq n 3) := h3
            _ ≤ ((3 * K_seq n / s) * sieveV g P) * (fHat n 3 + E_bjs_seq K_seq n 3) :=
                mul_le_mul_of_nonneg_right hV_ratio hbr_nn
            _ = sieveV g P * ((3 * K_seq n / s) * (fHat n 3 + E_bjs_seq K_seq n 3)) := by ring
            _ = sieveV g P * (fHat n s + E_bjs_seq K_seq n s) := by rw [hid]

/-- Constant-`K` BJS Lemma 11 bound using the depth-dependent lower threshold `1 ≤ u ≤ u_bjs n D z`. -/
theorem T_sum_le_fHat_add_E_bjs_of_lower_bound {g : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    {P : Finset ℕ} {z D u K : ℝ} (hz : 1 < z)
    (hDz : if n % 2 = 0 then z ^ 2 ≤ D else z ≤ D)
    (hP : ∀ p ∈ P, 2 ≤ p ∧ (p : ℝ) < z) (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1)
    (hK : 1 ≤ K) (hu_ge : 1 ≤ u) (hu_le : u ≤ u_bjs n D z)
    (hCond : AllLevelsMertensCondFrom g P u K) :
    T_sum g n D P ≤ sieveV g P * (fHat n (Real.log D / Real.log z) + E_bjs K n (Real.log D / Real.log z)) :=
  T_sum_le_fHat_add_E_bjs_seq n hn hz hDz hP hg hu_ge hu_le (fun _ _ _ => ⟨hK, hCond⟩)

private lemma u_bjs_gt_one {n : ℕ} (_hn : 1 ≤ n) {D z : ℝ} (hz : 1 < z)
    (hDz : if n % 2 = 0 then z ^ 2 ≤ D else z ≤ D) : 1 < u_bjs n D z := by
  by_cases hev : n % 2 = 0
  · simp only [hev, ↓reduceIte] at hDz
    simp only [u_bjs, hev, ↓reduceIte]
    have hDz1 : 1 < D / z := (one_lt_div (by linarith)).mpr (by nlinarith)
    exact Real.one_lt_rpow hDz1 (by positivity)
  · simp only [hev, ↓reduceIte] at hDz
    simp only [u_bjs, hev, ↓reduceIte]
    exact Real.one_lt_rpow (lt_of_lt_of_le hz hDz) (by positivity)

/-- Uniform `AllLevelsMertensCond` version of the BJS Lemma 11 bound `T_sum_le_fHat_add_E_bjs`. -/
theorem T_sum_le_fHat_add_E_bjs {g : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    {P : Finset ℕ} {z D K : ℝ} (hz : 1 < z)
    (hDz : if n % 2 = 0 then z ^ 2 ≤ D else z ≤ D)
    (hP : ∀ p ∈ P, 2 ≤ p ∧ (p : ℝ) < z) (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1)
    (hK : 1 ≤ K) (hCond : AllLevelsMertensCond g P K) :
    T_sum g n D P ≤ sieveV g P * (fHat n (Real.log D / Real.log z) + E_bjs K n (Real.log D / Real.log z)) :=
  T_sum_le_fHat_add_E_bjs_of_lower_bound hn hz hDz hP hg hK le_rfl
    (u_bjs_gt_one hn hz hDz).le (hCond.to_from 1)

end

end BuchstabSwitching
end SphMS
