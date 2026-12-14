import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Spectral
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.FixedBasic

/-!
Combine certified lower bounds for the gain at distinct positive zeta ordinates.
Open intervals on a coarse dyadic grid allow disjointness to be checked by
a single natural number comparison, even when the intervals touch.
-/

namespace CesOsc

/-- A common time, an ordered interval, and a lower bound on the total gain.
The interval must be ordered even when the witnessing finite set is empty. -/
def Tally (T lo hi score : ℕ) : Prop :=
  lo ≤ hi ∧ ∃ F : Finset ℝ,
    (∀ v ∈ F, 0 < v ∧ riemannZeta (rho v) = 0 ∧
      (lo : ℝ) / 2^20 < v ∧ v < (hi : ℝ) / 2^20) ∧
    (score : ℝ) / 10^12 ≤ ∑ v ∈ F, gain v ((T : ℝ) / 2^64)

namespace Tally

theorem merge {T lo a b hi s t : ℕ} (h : Tally T lo a s) (g : Tally T b hi t)
    (hle : a ≤ b) : Tally T lo hi (s + t) := by
  classical
  obtain ⟨hlo, F, hF, hscore⟩ := h
  obtain ⟨hhi, G, hG, gscore⟩ := g
  have mono : Monotone (fun n : ℕ => (n : ℝ) / 2^20) := by
    intro x y hxy
    exact div_le_div_of_nonneg_right (by exact_mod_cast hxy) (by positivity)
  have disj : Disjoint F G := by
    apply Finset.disjoint_left.mpr
    intro v hvF hvG
    exact ((hF v hvF).2.2.2.trans_le (mono hle)).not_ge (hG v hvG).2.2.1.le
  refine ⟨hlo.trans (hle.trans hhi), F ∪ G, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨hp, hz, hl, hr⟩ := hF v hv
      exact ⟨hp, hz, hl, hr.trans_le (mono (hle.trans hhi))⟩
    · obtain ⟨hp, hz, hl, hr⟩ := hG v hv
      exact ⟨hp, hz, (mono (hlo.trans hle)).trans_lt hl, hr⟩
  · rw [Finset.sum_union disj, Nat.cast_add, add_div]
    exact add_le_add hscore gscore

theorem false_of_score {T lo hi score : ℕ} (hRH : RiemannHypothesis)
    (ha : Positive (A (-1))) (ht : Tally T lo hi score) (hs : 43095713000 ≤ score) : False := by
  obtain ⟨_, F, hF, hl⟩ := ht
  have hu := sum_gain_lt hRH ha F (fun v hv => ⟨(hF v hv).1, (hF v hv).2.1⟩)
    ((T : ℝ) / 2^64)
  have hscore : (43095713000 : ℝ) ≤ score := by exact_mod_cast hs
  linarith only [hu, hl, hscore]

open Fixed

set_option maxRecDepth 4096 in
private theorem coarse_bounds {k m : ℕ} {v : ℝ} (hk : 512 ≤ k) (hm : 11 * S k ≤ m)
    (hclose : |v - (m : ℝ) / S k| ≤ 2^344 / (S k : ℝ)) :
    0 < v ∧ (((m >>> (k - 20)) - 1 : ℕ) : ℝ) / 2^20 < v ∧
      v < (((m >>> (k - 20)) + 2 : ℕ) : ℝ) / 2^20 := by
  have hr : (2 : ℝ)^344 / S k < 1 / 2^20 := by
    rw [div_lt_div_iff₀ (cast_S_pos k) (by positivity), one_mul, ← pow_add,
      S, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  obtain ⟨hv₁, hv₂⟩ := abs_lt.mp (hclose.trans_lt hr)
  have hheight : 11 ≤ (m : ℝ) / S k := by
    rw [le_div_iff₀ (cast_S_pos k)]
    exact_mod_cast hm
  have hv : 0 < v := by linarith only [hheight, hv₁]
  let q := m >>> (k - 20)
  have hden : (S k : ℝ) = (S (k - 20) : ℝ) * 2^20 := by
    unfold S
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Nat.sub_add_cancel (by omega)]
  have hfloor : 0 ≤ (m : ℝ) / S k - (q : ℝ) / 2^20 ∧
      (m : ℝ) / S k - (q : ℝ) / 2^20 < 1 / 2^20 := by
    rw [hden, div_mul_eq_div_div, ← sub_div]
    obtain ⟨h₁, h₂⟩ := floor_bounds (k - 20) m
    exact ⟨div_nonneg h₁ (by positivity), div_lt_div_of_pos_right h₂ (by positivity)⟩
  refine ⟨hv, ?_, ?_⟩
  · change (((q - 1 : ℕ) : ℝ) / 2^20) < v
    by_cases hq : 1 ≤ q
    · rw [Nat.cast_sub hq, Nat.cast_one]
      linarith only [hfloor.1, hv₁]
    · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, zero_div]
      exact hv
  · change v < (((q + 2 : ℕ) : ℝ) / 2^20)
    rw [Nat.cast_add, Nat.cast_ofNat]
    linarith only [hfloor.2, hv₂]

theorem single_of_close {k T m L : ℕ} {v : ℝ} (hk : 512 ≤ k) (hm : 11 * Fixed.S k ≤ m)
    (hclose : |v - (m : ℝ) / Fixed.S k| ≤ 2^344 / (Fixed.S k : ℝ))
    (hz : riemannZeta (rho v) = 0) (hl : (L : ℝ) / 10^12 ≤ gain v ((T : ℝ) / 2^64)) :
    Tally T ((m >>> (k - 20)) - 1) ((m >>> (k - 20)) + 2) L := by
  obtain ⟨hp, h₁, h₂⟩ := coarse_bounds hk hm hclose
  refine ⟨le_trans (Nat.sub_le _ 1) (Nat.le_add_right _ 2), {v}, ?_, ?_⟩
  · intro u hu
    rw [Finset.mem_singleton.mp hu]
    exact ⟨hp, hz, h₁, h₂⟩
  · rwa [Finset.sum_singleton]

end Tally
end CesOsc
