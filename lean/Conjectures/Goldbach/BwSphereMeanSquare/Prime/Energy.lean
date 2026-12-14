import Conjectures.Goldbach.BwSphereMeanSquare.Prime.EnergySieve
import Conjectures.Goldbach.BwSphereMeanSquare.Prime.EnergyRam

namespace SpBWA.EnergyPrime
open SpBW Finset EnergySieve
open SpBWA.SieveFoundation
open CentralSelberg
noncomputable section

def corr (I : Finset ℕ) (d : ℤ) := ∑ m ∈ I, ∑ n ∈ I, if (m:ℤ) - n = d then w m * w n else 0

theorem abs_eq (I : Finset ℕ) (d : ℤ) : corr I d = corr I d.natAbs := by
  rcases le_total 0 d with h|h
  · rw [Int.natAbs_of_nonneg h]
  unfold corr
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro n _
  simp only [show (n:ℤ)-m = d ↔ (m:ℤ)-n = d.natAbs by omega, mul_comm]

theorem weight {T : ℕ} (ht : 16 ≤ T) (n : ℕ) (hn : n ≤ T^2) :
    0 ≤ w n ∧ w n ≤ 2 * Real.log T := by
  have ht' : 1 ≤ (T:ℝ) := by exact_mod_cast (show 1 ≤ T by omega)
  unfold w
  split
  · rename_i hp
    refine ⟨Real.log_nonneg (by exact_mod_cast hp.one_le),?_⟩
    have h := Real.log_le_log (show 0 < (n:ℝ) by exact_mod_cast hp.pos)
      (show (n:ℝ) ≤ (T:ℝ)^2 by exact_mod_cast hn)
    simpa [Real.log_pow] using h
  · exact ⟨le_rfl,by linarith [Real.log_nonneg ht']⟩

theorem bound (T U : ℕ) (ht : 16 ≤ T)
    (I : Finset ℕ) (hI : I ⊆ Ico U (U+T)) (hI' : ∀ m ∈ I, m ≤ T^2) (d : ℕ) :
    corr I d ≤ ((pairs d U T).card:ℝ) * (2 * Real.log T)^2 := by
  unfold corr
  rw [sum_comm]
  calc
    _ ≤ ∑ n ∈ I, if n.Prime ∧ (n+d).Prime then (2 * Real.log T)^2 else 0 := by
      apply sum_le_sum
      intro n hn
      by_cases h : n+d ∈ I
      · rw [sum_eq_single_of_mem (n+d) h]
        · rw [ite_eq_left (by omega : ((n+d:ℕ):ℤ) - n = d)]
          by_cases hp : n.Prime ∧ (n+d).Prime
          · rw [ite_eq_left hp, pow_two]
            have h1 := weight ht _ (hI' _ hn)
            have h2 := weight ht _ (hI' _ h)
            exact mul_le_mul h2.2 h1.2 h1.1 (h2.1.trans h2.2)
          · rw [ite_eq_right hp]
            push Not at hp
            by_cases hnp : n.Prime
            · simp [w,hp hnp]
            · simp [w,hnp]
        · intro m _ hm
          rw [ite_eq_right (by omega : (m:ℤ) - n ≠ d)]
      · rw [sum_eq_zero]
        · split <;> positivity
        · intro m hm
          rw [ite_eq_right (show (m:ℤ) - n ≠ d from fun e => h (by rw [show n+d = m by omega]; exact hm))]
    _ ≤ _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hI))) (sq_nonneg _)
end
end SpBWA.EnergyPrime

namespace SpBWA
open SpBW Finset EnergyRam
open SpBWA.SieveFoundation
open CentralSelberg

set_option maxHeartbeats 1200000 in
theorem energyBounds (C : ℝ) (hc : 4 ≤ C) :
    ∃ L X₀ : ℝ, 0 < L ∧ 16 ≤ X₀ ∧ ∀ X H : ℝ, X₀ ≤ X → Real.sqrt X ≤ H → H ≤ C * X →
      ∀ I : Finset ℕ, OK C X H I → ∀ d : ℤ,
        (∑ m ∈ I, ∑ n ∈ I, if (m:ℤ) - n = d then w m * w n else 0) ≤ H * L * (if d = 0 then Real.log X else D d) ∧
        ‖∑ q ∈ Icc 1 (Q H), ((c q ^ 2 : ℝ):ℂ) * ∑ a ∈ R q, e (-(d:ℝ) * ((a:ℝ)/q))‖ ≤ L * (if d = 0 then Real.log X else D d) := by
  obtain ⟨N,hN,hS⟩ := EnergySieve.bound
  let L := 80000*C + 3 * Real.exp 1 + constRam
  have hc0 : 0 < C := by linarith
  have hc1 : 1 ≤ C := by linarith
  have kr := constRam_pos
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L,max 16 (max ((N:ℝ)^2) (2*C^2)), hL, le_max_left .., ?_⟩
  intro X H hx hs hh I hI d
  obtain ⟨hx16,hx'⟩ := max_le_iff.mp hx
  obtain ⟨hxN,hxC⟩ := max_le_iff.mp hx'
  have hx0 : 0 < X := by linarith
  have hlog : 1 ≤ Real.log X := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^4) (show (2:ℝ)^4 ≤ X by linarith)
    rw [Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_gt_d9]
  have hhn : (N:ℝ) ≤ H := (Real.le_sqrt (Nat.cast_nonneg _) hx0.le).mpr hxN |>.trans hs
  have hh1 : 1 ≤ H := by linarith [show (16:ℝ) ≤ N by exact_mod_cast hN]
  have hh0 : 0 < H := by linarith
  let T := ⌈C*H⌉₊
  have hCH : C * H ≤ T := Nat.le_ceil _
  have hHT := (le_mul_of_one_le_left hh0.le hc1).trans hCH
  have hNT : N ≤ T := by exact_mod_cast hhn.trans hHT
  have h16 : 16 ≤ T := hN.trans hNT
  have hT : (T:ℝ) ≤ 2 * C * H := by
    have hhT : (T:ℝ) < C * H + 1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith [one_le_mul_of_one_le_of_one_le hc1 hh1]
  have hTX : (T:ℝ) ≤ X^2 := calc
    _ ≤ 2 * C * H := hT
    _ ≤ 2 * C * (C*X) := by gcongr
    _ = 2*C^2*X := by ring
    _ ≤ X^2 := by rw [sq X]; gcongr
  have hlogT : Real.log T ≤ 2 * Real.log X := by
    simpa [Real.log_pow] using Real.log_le_log (hh0.trans_le hHT) hTX
  have hXT : C * X ≤ (T:ℝ)^2 := calc
    _ ≤ C * H^2 := by gcongr; exact (Real.sqrt_le_iff.mp hs).2
    _ ≤ (C * H)^2 := by rw [mul_pow]; gcongr; nlinarith
    _ ≤ _ := by gcongr
  have hD : d ≠ 0 → D d = singular d.natAbs := by
    intro hd
    rw [D, ite_eq_right hd]
    rfl
  constructor
  · obtain ⟨i,j,rfl,hi,hij,hj,hcard⟩ := hI
    have hcard' : (Icc i j).card ≤ T := by exact_mod_cast hcard.trans hCH
    have hsub : Icc i j ⊆ Ico i (i+T) := by
      rw [Nat.card_Icc] at hcard'
      intro m hm
      obtain ⟨_,_⟩ := mem_Icc.mp hm
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    have hsub' : ∀ m ∈ Icc i j, m ≤ T^2 := by
      intro m hm
      exact (mem_Icc.mp hm).2.trans (by exact_mod_cast hj.trans hXT)
    let v := if d = 0 then Real.log X else D d
    have hv : 1 ≤ v := by
      by_cases hd : d = 0
      · simpa [v,hd] using hlog
      · simpa [v,hd,hD hd] using singular_one_le d.natAbs
    have hv' : (if d.natAbs = 0 then Real.log T else singular d.natAbs) ≤ 2 * v := by
      by_cases hd : d = 0
      · simpa [v,hd] using hlogT
      · rw [ite_eq_right (by omega : d.natAbs ≠ 0),← hD hd]
        simp only [v,ite_eq_right hd] at hv ⊢
        linarith
    change EnergyPrime.corr _ d ≤ H * L * v
    rw [EnergyPrime.abs_eq]
    apply (EnergyPrime.bound T i h16 _ hsub hsub' d.natAbs).trans
    calc
      _ = 4 * (((EnergySieve.pairs d.natAbs i T).card:ℝ) * Real.log T ^ 2) := by ring
      _ ≤ 4 * (5000 * T * (if d.natAbs = 0 then Real.log T else singular d.natAbs)) :=
        mul_le_mul_of_nonneg_left (hS T hNT i d.natAbs) (by norm_num)
      _ ≤ 4 * (5000 * T * (2*v)) := by gcongr
      _ ≤ 4 * (5000 * (2*C*H) * (2*v)) := by
        have hv0 : 0 < v := by linarith
        gcongr
      _ = H * (80000*C) * v := by ring
      _ ≤ _ := by
        have : 0 < v := by linarith
        gcongr
        unfold L
        linarith [Real.exp_pos 1]
  · by_cases hd : d = 0
    · subst d
      rw [ite_eq_left rfl]
      have hp : 0 < Q H := Nat.floor_pos.mpr (Real.one_le_rpow hh1 (by norm_num))
      have hq : (Q H : ℝ) ≤ H :=
        (Nat.floor_le (show 0 ≤ H^((1:ℝ)/4) by positivity)).trans (Real.rpow_le_self_of_one_le hh1 (by norm_num))
      have hl := (Real.log_le_log (Nat.cast_pos.mpr hp) (hq.trans hHT)).trans hlogT
      apply (EnergyRam.zero (Q H) hp).trans
      calc
        _ ≤ Real.exp 1 * (3 * Real.log X) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        _ = 3 * Real.exp 1 * Real.log X := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [L];linarith) (by linarith)
    · rw [ite_eq_right hd]
      apply (EnergyRam.nonzero d hd (Q H)).trans
      rw [hD hd]
      exact mul_le_mul_of_nonneg_right (by dsimp [L]; linarith [Real.exp_pos 1])
        (zero_le_one.trans (singular_one_le d.natAbs))
end SpBWA
