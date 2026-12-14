import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- WideBlocks -/
section SourceWideBlocks

-- Adapted from Goldbach.PowerSavingTypeIAuxBlocks and ModelCountAux5,
-- A. D. Droll et al., goldbach-frontier b9a1090, Apache 2.0.
-- Here a separation scale works on one sixth of a block instead of one half.
namespace WangWide
open Finset
noncomputable section

def torusDist (t : ℝ) : ℝ := |t - (round t : ℤ)|

def geomMajorant (length : ℕ) (y : ℝ) : ℝ :=
  if torusDist y = 0 then length else min (length : ℝ) (1 / (2 * torusDist y))

private lemma harm_le (m : ℕ) : ∑ j ∈ Icc 1 m, ((j : ℝ))⁻¹ ≤ 1 + Real.log m := by
  have h := harmonic_le_one_add_log m
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  exact h

theorem geomMajorant_nonneg (length : ℕ) (y : ℝ) : 0 ≤ geomMajorant length y := by
  unfold geomMajorant
  split
  · positivity
  · exact le_min (Nat.cast_nonneg _) (by unfold torusDist; positivity)

theorem geomMajorant_le_length (length : ℕ) (y : ℝ) :
    geomMajorant length y ≤ (length : ℝ) := by
  unfold geomMajorant
  split
  · exact le_rfl
  · exact min_le_left _ _

/-- In a block of at most one sixth of the scale, the rounded scaled residuals are distinct.
The residual is the phase minus its nearest integer. -/
private theorem block_bound {t length : ℕ} (ht : 6 ≤ t) (α : ℝ)
    (hsep : ∀ h : ℕ, 1 ≤ h → h ≤ t / 6 → ∀ b : ℤ,
      1 / (2 * (t : ℝ)) ≤ |(h : ℝ) * α - b|) (offset : ℕ) :
    (∑ k ∈ Icc 1 (t / 6), geomMajorant length (((offset + k : ℕ) : ℝ) * α)) ≤
      4 * (t : ℝ) * (1 + Real.log t) + (if offset = 0 then 0 else 2 * (length : ℝ)) := by
  have htR : 0 < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  let phase (k : ℕ) : ℝ := ((offset + k : ℕ) : ℝ) * α
  let scaled (k : ℕ) : ℝ := 2 * (t : ℝ) * (phase k - (round (phase k) : ℤ))
  let bin (k : ℕ) : ℤ := round (scaled k)
  let key (k : ℕ) : ℕ × Bool := ((bin k).natAbs, decide (0 ≤ bin k))
  have hscaled (k : ℕ) : |scaled k| = 2 * (t : ℝ) * torusDist (phase k) := by
    dsimp [scaled, torusDist]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (t : ℝ))]
  have hbin (k : ℕ) : (bin k : ℝ) - 1 / 2 ≤ scaled k ∧ scaled k < (bin k : ℝ) + 1 / 2 :=
    round_eq_iff.mp rfl
  have habsBin (k : ℕ) : ((bin k).natAbs : ℝ) ≤ |scaled k| + 1 / 2 := by
    have hh := abs_sub_abs_le_abs_sub ((bin k : ℤ) : ℝ) (scaled k)
    rw [abs_sub_comm ((bin k : ℤ) : ℝ)] at hh
    have hr := abs_sub_round (scaled k)
    change |scaled k - (bin k : ℝ)| ≤ 1 / 2 at hr
    have hcast : ((bin k).natAbs : ℝ) = |(bin k : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [hcast]
    linarith only [hh, hr]
  have hbin_le (k : ℕ) : (bin k).natAbs ≤ t := by
    by_contra! hh
    have hlarge : (t : ℝ) + 1 ≤ ((bin k).natAbs : ℝ) := by
      exact_mod_cast (show t + 1 ≤ (bin k).natAbs by omega)
    have hsmall : |scaled k| ≤ (t : ℝ) := by
      rw [hscaled]
      have h := mul_le_mul_of_nonneg_left (abs_sub_round (phase k)) (by positivity : 0 ≤ 2 * (t : ℝ))
      change 2 * (t : ℝ) * torusDist (phase k) ≤ 2 * (t : ℝ) * (1 / 2) at h
      linarith only [h]
    linarith only [habsBin k, hsmall, hlarge]
  have hscaled_sep {a b : ℕ} (ha : a ∈ Icc 1 (t / 6)) (hb : b ∈ Icc 1 (t / 6)) (hab : a < b) :
      1 ≤ |scaled b - scaled a| := by
    let m : ℤ := round (phase b) - round (phase a)
    have hdiff : scaled b - scaled a = 2 * (t : ℝ) * (((b - a : ℕ) : ℝ) * α - m) := by
      dsimp [scaled, phase, m]
      rw [Nat.cast_sub hab.le]
      push_cast
      ring
    have hh := hsep (b - a) (by omega) (by have := (mem_Icc.mp hb).2; omega) m
    rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < 2 * (t : ℝ))]
    simpa only [mul_comm (2 * (t : ℝ))] using (div_le_iff₀ (by positivity : 0 < 2 * (t : ℝ))).mp hh
  have hbin_inj : Set.InjOn bin (↑(Icc 1 (t / 6)) : Set ℕ) := by
    intro a ha b hb he
    change a ∈ Icc 1 (t / 6) at ha
    change b ∈ Icc 1 (t / 6) at hb
    have ha' := hbin a
    have hb' := hbin b
    rw [he] at ha'
    have hdiff : |scaled b - scaled a| < 1 := by
      rw [abs_lt]
      exact ⟨by linarith only [ha', hb'], by linarith only [ha', hb']⟩
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact False.elim ((not_lt_of_ge (hscaled_sep ha hb hab)) hdiff)
    · rfl
    · rw [abs_sub_comm] at hdiff
      exact False.elim ((not_lt_of_ge (hscaled_sep hb ha hba)) hdiff)
  have hkey_inj : Set.InjOn key (↑(Icc 1 (t / 6)) : Set ℕ) := by
    intro a ha b hb he
    apply hbin_inj ha hb
    have hn : (bin a).natAbs = (bin b).natAbs := congrArg Prod.fst he
    have hs : decide (0 ≤ bin a) = decide (0 ≤ bin b) := congrArg Prod.snd he
    by_cases ha' : 0 ≤ bin a <;> by_cases hb' : 0 ≤ bin b
    · omega
    · simp [ha', hb'] at hs
    · simp [ha', hb'] at hs
    · omega
  let cap : ℝ := if offset = 0 then 0 else length
  let envelope (j : ℕ) : ℝ := if j = 0 then cap else (2 * (t : ℝ)) * (j : ℝ)⁻¹
  have hcap : 0 ≤ cap := by dsimp [cap]; split <;> positivity
  have henv (j : ℕ) : 0 ≤ envelope j := by dsimp [envelope]; split <;> positivity
  have hmajor (k : ℕ) (hk : k ∈ Icc 1 (t / 6)) :
      geomMajorant length (phase k) ≤ envelope (key k).1 := by
    change geomMajorant length (phase k) ≤ envelope (bin k).natAbs
    by_cases hk0 : bin k = 0
    · have ho : offset ≠ 0 := by
        intro he
        have hk' := mem_Icc.mp hk
        have hnear := hsep k hk'.1 hk'.2 (round (phase k))
        have harg : (k : ℝ) * α = phase k := by simp [phase, he]
        rw [harg] at hnear
        change 1 / (2 * (t : ℝ)) ≤ torusDist (phase k) at hnear
        rw [div_le_iff₀ (by positivity)] at hnear
        have hlarge : 1 ≤ |scaled k| := by rw [hscaled, mul_comm]; exact hnear
        have hsmall := abs_sub_round (scaled k)
        change |scaled k - (bin k : ℝ)| ≤ 1 / 2 at hsmall
        rw [hk0, Int.cast_zero, sub_zero] at hsmall
        linarith only [hlarge, hsmall]
      simpa [envelope, hk0, cap, ho] using geomMajorant_le_length length (phase k)
    · have hn : 0 < (bin k).natAbs := Int.natAbs_pos.mpr hk0
      have hnR : (1 : ℝ) ≤ ((bin k).natAbs : ℝ) := by exact_mod_cast hn
      have hd : ((bin k).natAbs : ℝ) ≤ 4 * (t : ℝ) * torusDist (phase k) := by
        have hh := habsBin k
        rw [hscaled] at hh
        linarith only [hh, hnR]
      have hd0 : 0 < torusDist (phase k) := by
        by_contra! hzero
        have hnon := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4 * (t : ℝ)) hzero
        linarith only [hnR, hd, hnon]
      rw [geomMajorant, ite_eq_right hd0.ne']
      dsimp [envelope]
      rw [ite_eq_right hn.ne']
      apply (min_le_right _ _).trans
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hd]
  have hsubset : (Icc 1 (t / 6)).image key ⊆ Icc 0 t ×ˢ (univ : Finset Bool) := by
    intro p hp
    obtain ⟨k, _, rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, hbin_le k⟩, mem_univ _⟩
  have hsplit : Icc 0 t = insert 0 (Icc 1 t) := by
    ext j
    simp only [mem_Icc, mem_insert]
    omega
  have heval : (∑ p ∈ Icc 0 t ×ˢ (univ : Finset Bool), envelope p.1) =
      2 * (cap + (2 * (t : ℝ)) * ∑ j ∈ Icc 1 t, ((j : ℝ))⁻¹) := by
    rw [sum_product]
    simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
    rw [← mul_sum, hsplit, sum_insert (by simp)]
    have he : (∑ j ∈ Icc 1 t, envelope j) = (2 * (t : ℝ)) * ∑ j ∈ Icc 1 t, ((j : ℝ))⁻¹ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      simp [envelope, (show j ≠ 0 by have := (mem_Icc.mp hj).1; omega)]
    rw [he]
    simp [envelope]
  calc
    _ ≤ ∑ k ∈ Icc 1 (t / 6), envelope (key k).1 := sum_le_sum hmajor
    _ = ∑ p ∈ (Icc 1 (t / 6)).image key, envelope p.1 :=
      (sum_image (f := fun p : ℕ × Bool => envelope p.1) hkey_inj).symm
    _ ≤ ∑ p ∈ Icc 0 t ×ˢ (univ : Finset Bool), envelope p.1 :=
      sum_le_sum_of_subset_of_nonneg hsubset (fun p _ _ => henv p.1)
    _ = 2 * (cap + (2 * (t : ℝ)) * ∑ j ∈ Icc 1 t, ((j : ℝ))⁻¹) := heval
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (harm_le t)
        (show 0 ≤ 2 * (t : ℝ) by positivity)
      by_cases ho : offset = 0 <;> simp only [cap, ho, ite_true, ite_false] <;> linarith only [hh]

private theorem sum_full_blocks (f : ℕ → ℝ) (length blocks : ℕ) :
    (∑ k ∈ Icc 1 (blocks * length), f k) =
      ∑ q ∈ range blocks, ∑ j ∈ Icc 1 length, f (q * length + j) := by
  induction blocks with
  | zero => simp
  | succ blocks ih =>
    rw [sum_range_succ, ← ih, Nat.succ_mul]
    simp_rw [← Ico_add_one_right_eq_Icc]
    rw [← sum_Ico_consecutive f (show 1 ≤ blocks * length + 1 by omega)
      (show blocks * length + 1 ≤ blocks * length + length + 1 by omega)]
    have he := sum_Ico_add f 1 (length + 1) (blocks * length)
    have hlo : 1 + blocks * length = blocks * length + 1 := Nat.add_comm _ _
    have hhi : length + 1 + blocks * length = blocks * length + length + 1 := by omega
    rw [hlo, hhi] at he
    rw [he]

theorem sum_blocks {t : ℕ} (length count : ℕ) (α : ℝ) (ht : 6 ≤ t)
    (hsep : ∀ h : ℕ, 1 ≤ h → h ≤ t / 6 → ∀ b : ℤ,
      1 / (2 * (t : ℝ)) ≤ |(h : ℝ) * α - b|) :
    (∑ k ∈ Icc 1 count, geomMajorant length ((k : ℝ) * α)) ≤
    48 * ((t : ℝ) * (1 + Real.log t) + (count : ℝ) * (1 + Real.log t) +
      (count : ℝ) * length / t) := by
  let block := t / 6
  let n := count / block
  let f := fun k : ℕ => geomMajorant length ((k : ℝ) * α)
  let H := 1 + Real.log (t : ℝ)
  have hblock : 0 < block := by dsimp [block]; omega
  have hcover : count ≤ (n + 1) * block := by
    have h1 := Nat.mod_lt count hblock
    have h2 := Nat.mod_add_div count block
    rw [add_mul, one_mul, mul_comm n]
    change count ≤ block * (count / block) + block
    omega
  have htR : 0 < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have hthree : t ≤ 12 * block := by dsimp [block]; omega
  have hnR : (n : ℝ) * (t : ℝ) ≤ 12 * (count : ℝ) := by
    have hh : n * t ≤ 12 * count := calc
      _ ≤ n * (12 * block) := Nat.mul_le_mul_left _ hthree
      _ = 12 * (n * block) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self count block)
    exact_mod_cast hh
  have hlog : 0 ≤ H := add_nonneg zero_le_one (Real.log_natCast_nonneg _)
  have hsum (q : ℕ) : (∑ j ∈ Icc 1 block, f (q * block + j)) ≤
      4 * (t : ℝ) * H + (if q = 0 then 0 else 2 * (length : ℝ)) := by
    have he := block_bound (length := length) ht α
      hsep (q * block)
    simpa [f, block, H, hblock.ne'] using he
  change (∑ k ∈ Icc 1 count, f k) ≤
    48 * ((t : ℝ) * H + (count : ℝ) * H + (count : ℝ) * length / t)
  calc
    _ ≤ ∑ k ∈ Icc 1 ((n + 1) * block), f k := by
      refine sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hcover) (fun _ _ _ => ?_)
      apply geomMajorant_nonneg
    _ = ∑ q ∈ range (n + 1), ∑ j ∈ Icc 1 block, f (q * block + j) := sum_full_blocks f block _
    _ ≤ ∑ q ∈ range (n + 1),
          (4 * (t : ℝ) * H + if q = 0 then 0 else 2 * (length : ℝ)) := sum_le_sum (fun q _ => hsum q)
    _ = 4 * (t : ℝ) * H + (n : ℝ) * (4 * (t : ℝ) * H + 2 * (length : ℝ)) := by
      rw [sum_range_succ']
      simp [sum_const, nsmul_eq_mul, add_comm]
      ring
    _ ≤ _ := by
      have h1 := mul_le_mul_of_nonneg_right hnR hlog
      have h2 : (n : ℝ) * (length : ℝ) ≤ 12 * ((count : ℝ) * length / t) := by
        calc
          _ ≤ (12 * (count : ℝ) / t) * (length : ℝ) :=
            mul_le_mul_of_nonneg_right ((le_div_iff₀ htR).mpr hnR) (Nat.cast_nonneg _)
          _ = _ := by ring
      have h3 : 0 ≤ (count : ℝ) * length / t := by positivity
      nlinarith only [h1, h2, h3, mul_nonneg htR.le hlog]

end
end WangWide

end SourceWideBlocks
