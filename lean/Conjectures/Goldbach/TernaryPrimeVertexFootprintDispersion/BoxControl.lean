import Conjectures.Goldbach.TernaryPrimeVertexFootprintDispersion.Defs
import Conjectures.Goldbach.TernaryPrimeVertexFootprintDispersion.UniformProgressionIntervals

namespace TernaryFootprint

open Real Finset Filter KcDeviation KcFirstPrimePlace
open scoped BigOperators Classical

noncomputable section

lemma footprint_series_eq (n : ℕ) : series n = singularSeriesS n := rfl

lemma footprint_series_nonneg (n : ℕ) : 0 ≤ series n := by
  rw [footprint_series_eq]
  exact le_trans (by norm_num) (singularSeriesS_ge_one n)

/-- The physical two-prime window is one closed integer interval. -/
lemma footprint_window_Icc (X n : ℕ) (hX : 1 ≤ X)
    (hnlo : 2 * X + 2 ≤ n) (hnhi : n + 2 ≤ 4 * X) :
    W X n = Finset.Icc (max (X + 1) (n - 2 * X)) (min (2 * X) (n - X - 1)) := by
  ext a
  simp only [W, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
  omega

/-- Prime-only weights give the literal frozen filtered sum, without a Mangoldt identification. -/
lemma footprint_R_sharp (X n : ℕ) (hX : 1 ≤ X)
    (hnlo : 2 * X + 2 ≤ n) (hnhi : n + 2 ≤ 4 * X) :
    let lo : ℕ := max (X + 1) (n - 2 * X)
    let hi : ℕ := min (2 * X) (n - X - 1)
    R X n = ∑ t ∈ Finset.range (n + 1),
      if (lo : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ (hi : ℝ)
      then primeWeight t * primeWeight (n - t) else 0 := by
  classical
  intro lo hi
  have hW := footprint_window_Icc X n hX hnlo hnhi
  have hsum : R X n = ∑ t ∈ W X n, primeWeight t * primeWeight (n - t) := by
    unfold R
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t ht
    by_cases hp : t.Prime <;> by_cases hq : (n - t).Prime <;>
      simp [primeWeight, hp, hq]
  rw [hsum, hW]
  have hset : (Finset.range (n + 1)).filter
      (fun t : ℕ => (lo : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ (hi : ℝ)) =
        Finset.Icc lo hi := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Nat.cast_le, Finset.mem_Icc]
    dsimp [lo, hi]
    omega
  rw [← Finset.sum_filter, hset]

lemma footprint_window_card (X n : ℕ) (hX : 1 ≤ X)
    (hnlo : 2 * X + 2 ≤ n) (hnhi : n + 2 ≤ 4 * X) :
    let lo : ℕ := max (X + 1) (n - 2 * X)
    let hi : ℕ := min (2 * X) (n - X - 1)
    lo ≤ hi ∧ hi ≤ n ∧
      ((W X n).card : ℝ) = (hi : ℝ) - (lo : ℝ) + 1 := by
  intro lo hi
  have hlh : lo ≤ hi := by dsimp [lo, hi]; omega
  have hhn : hi ≤ n := by dsimp [hi]; omega
  refine ⟨hlh, hhn, ?_⟩
  rw [footprint_window_Icc X n hX hnlo hnhi, Nat.card_Icc]
  change ((hi + 1 - lo : ℕ) : ℝ) = (hi : ℝ) - (lo : ℝ) + 1
  rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  ring

lemma footprint_theta_pos {H : ℕ} (hH : 1 ≤ H) : 0 < theta H := by
  exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < H by omega)) _

lemma footprint_theta_le_one {H : ℕ} (hH : 1 ≤ H) : theta H ≤ 1 := by
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hH) (by norm_num)

lemma footprint_theta_scale {H : ℕ} (hH : 1 ≤ H) :
    Real.sqrt (H : ℝ) * (1 / theta H) ^ 8 = (H : ℝ) ^ ((3 : ℝ) / 4) := by
  have hHpos : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hi : 1 / theta H = (H : ℝ) ^ ((1 : ℝ) / 32) := by
    unfold theta
    rw [show -(1 : ℝ) / 32 = -((1 : ℝ) / 32) by ring,
      Real.rpow_neg hHpos.le]
    simp
  calc Real.sqrt (H : ℝ) * (1 / theta H) ^ 8
      = (H : ℝ) ^ ((1 : ℝ) / 2) * ((H : ℝ) ^ ((1 : ℝ) / 32)) ^ 8 := by
          rw [Real.sqrt_eq_rpow, hi]
    _ = (H : ℝ) ^ ((1 : ℝ) / 2 + ((1 : ℝ) / 32) * (8 : ℝ)) := by
      rw [← Real.rpow_mul_natCast hHpos.le, ← Real.rpow_add hHpos]
      norm_num
    _ = (H : ℝ) ^ ((3 : ℝ) / 4) := by congr 1 <;> norm_num

lemma footprint_X_theta {X H : ℕ} (hH : 1 ≤ H) (hHX : H ≤ X) :
    1 ≤ (X : ℝ) * theta H := by
  have hHpos : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have htheta := footprint_theta_pos hH
  have he : (H : ℝ) * theta H = (H : ℝ) ^ ((31 : ℝ) / 32) := by
    unfold theta
    calc (H : ℝ) * (H : ℝ) ^ (-(1 : ℝ) / 32)
        = (H : ℝ) ^ (1 : ℝ) * (H : ℝ) ^ (-(1 : ℝ) / 32) := by rw [Real.rpow_one]
      _ = (H : ℝ) ^ ((31 : ℝ) / 32) := by
        rw [← Real.rpow_add hHpos]
        congr 1 <;> norm_num
  have h1 : 1 ≤ (H : ℝ) * theta H := by
    rw [he]
    exact Real.one_le_rpow (by exact_mod_cast hH) (by norm_num)
  exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hHX) htheta.le)

lemma footprint_log_theta {X H : ℕ} (hH : 1 ≤ H) (hHX : H ≤ X) :
    Real.log (2 / theta H) ≤ Real.log (3 * (X : ℝ)) := by
  have hHpos : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hXpos : 0 < (X : ℝ) := hHpos.trans_le (by exact_mod_cast hHX)
  have htheta := footprint_theta_pos hH
  have hLH : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast hH)
  have hLHX : Real.log (H : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log hHpos (by exact_mod_cast hHX)
  rw [Real.log_div (by norm_num) htheta.ne', theta, Real.log_rpow hHpos]
  have hle : Real.log 2 - (-(1 : ℝ) / 32) * Real.log (H : ℝ) ≤
      Real.log 2 + Real.log (X : ℝ) := by linarith
  refine hle.trans ?_
  rw [← Real.log_mul (by norm_num) hXpos.ne']
  exact Real.log_le_log (by positivity) (by nlinarith)

lemma footprint_log_six {X : ℕ} (hX : 1 ≤ X) :
    Real.log (6 * (X : ℝ)) ≤ 2 * Real.log (3 * (X : ℝ)) := by
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hle : 6 * (X : ℝ) ≤ (3 * (X : ℝ)) ^ 2 := by nlinarith
  have hlog := Real.log_le_log (by positivity : 0 < 6 * (X : ℝ)) hle
  simpa only [Real.log_pow, Nat.cast_ofNat] using hlog

set_option maxHeartbeats 1600000 in
/-- Physical prime-footprint control from the uniform finite-grid moment input. -/
theorem box_control : BoxControl := by
  classical
  obtain ⟨N0, C0, hN0, hC0, hcontrol⟩ :=
    TernaryFootprintUniform.uniform_progression_intervals
  let X0 : ℕ := max 1073741824 ⌈N0⌉₊
  let C : ℝ := max (8 * C0) 97
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  refine ⟨C, X0, hC, ?_, ?_⟩
  · exact (by norm_num : 16 ≤ (1073741824 : ℕ)).trans (le_max_left _ _)
  intro X H M hX0 hRange
  rcases hRange with ⟨hHXpow, hXHpow, hMlow, hMhigh, hModd⟩
  have hXhuge : 1073741824 ≤ X := (le_max_left _ _).trans hX0
  have hX16 : 16 ≤ X := (by norm_num : 16 ≤ (1073741824 : ℕ)).trans hXhuge
  have hX1 : 1 ≤ X := by omega
  have hH2 : 2 ≤ H := by
    by_contra hnot
    have hle : H + 1 ≤ 2 := by omega
    have hp : (H + 1) ^ 30 ≤ 1073741824 := by
      calc (H + 1) ^ 30 ≤ 2 ^ 30 := Nat.pow_le_pow_left hle 30
        _ = 1073741824 := by norm_num
    exact (not_lt_of_ge hXhuge) (hXHpow.trans_le hp)
  have hH1 : 1 ≤ H := by omega
  have hHp : 1 ≤ H ^ 29 := one_le_pow₀ hH1
  have hHpow : H ≤ H ^ 30 := by
    exact (one_mul H).symm.le.trans
      ((Nat.mul_le_mul_right H hHp).trans_eq (pow_succ H 29).symm)
  have hHX : H ≤ X := hHpow.trans hHXpow
  have hHR : (1 : ℝ) ≤ H := by exact_mod_cast hH1
  have hHpos : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hXR : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hXpos : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hNge : N0 ≤ 2 * (X : ℝ) := by
    have hc : N0 ≤ (⌈N0⌉₊ : ℝ) := Nat.le_ceil _
    have hx : (⌈N0⌉₊ : ℝ) ≤ (X : ℝ) := by exact_mod_cast ((le_max_right _ _).trans hX0)
    linarith only [hc, hx, hXpos]
  have hthetap : 0 < theta H := footprint_theta_pos hH1
  have htheta1 : theta H ≤ 1 := footprint_theta_le_one hH1
  have hthetalow : (2 * (X : ℝ)) ^ (-(1 : ℝ) / 10) ≤ theta H := by
    have h1 := Real.rpow_le_rpow_of_nonpos hHpos
      (show (H : ℝ) ≤ 2 * (X : ℝ) by exact_mod_cast (show H ≤ 2 * X by omega))
      (by norm_num : -(1 : ℝ) / 10 ≤ 0)
    have h2 := Real.rpow_le_rpow_of_exponent_le hHR
      (show -(1 : ℝ) / 10 ≤ -(1 : ℝ) / 32 by norm_num)
    exact h1.trans h2
  let aa : ℤ := (M : ℤ) - 2 * (H : ℤ)
  have hwin : ∀ k ∈ Finset.range H,
      2 * (X : ℝ) ≤ ((aa + (1 : ℤ) * (k : ℤ) : ℤ) : ℝ) ∧
      ((aa + (1 : ℤ) * (k : ℤ) : ℤ) : ℝ) ≤ 2 * (2 * (X : ℝ)) := by
    intro k hk
    have hkH : (k : ℝ) ≤ H := by exact_mod_cast (Finset.mem_range.mp hk).le
    have hmlo : 5 * (X : ℝ) + 4 * H ≤ 2 * M := by exact_mod_cast hMlow
    have hmhi : 2 * (M : ℝ) ≤ 7 * X := by exact_mod_cast hMhigh
    dsimp [aa]
    push_cast
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hH0 : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
    constructor <;> linarith only [hmlo, hmhi, hkH, hk0, hH0, hXpos]
  obtain ⟨badK, hbadK, hgoodK⟩ := hcontrol (2 * (X : ℝ)) (theta H) aa 1 H
    hNge hthetalow htheta1 (by norm_num) hH2 hwin
  let bad : Finset ℕ := (P H).filter (fun p => 2 * H - p ∈ badK)
  have hbadcardNat : bad.card ≤ badK.card := by
    apply Finset.card_le_card_of_injOn (fun p : ℕ => 2 * H - p)
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
    · intro p hp q hq heq
      have hpI := (Finset.mem_filter.mp ((Finset.mem_filter.mp hp).1)).1
      have hqI := (Finset.mem_filter.mp ((Finset.mem_filter.mp hq).1)).1
      have hpbound := (Finset.mem_Ioc.mp hpI).2
      have hqbound := (Finset.mem_Ioc.mp hqI).2
      change 2 * H - p = 2 * H - q at heq
      exact (tsub_right_inj hpbound hqbound).mp heq
  have hlog0 : 0 ≤ Real.log (3 * (X : ℝ)) :=
    Real.log_nonneg (by linarith only [hXR])
  have hbadcount : (bad.card : ℝ) ≤
      8 * C0 * (H : ℝ) ^ ((3 : ℝ) / 4) * Real.log (3 * (X : ℝ)) ^ 9 := by
    have hc : (bad.card : ℝ) ≤ (badK.card : ℝ) := by exact_mod_cast hbadcardNat
    refine hc.trans (hbadK.trans ?_)
    change C0 * Real.sqrt (H : ℝ) * (1 / theta H) ^ 8 *
      Real.log (2 / theta H) ^ 6 * Real.log (3 * (2 * (X : ℝ))) ^ 3 ≤ _
    calc C0 * Real.sqrt (H : ℝ) * (1 / theta H) ^ 8 *
        Real.log (2 / theta H) ^ 6 * Real.log (3 * (2 * (X : ℝ))) ^ 3
        = C0 * (Real.sqrt (H : ℝ) * (1 / theta H) ^ 8) *
          Real.log (2 / theta H) ^ 6 * Real.log (6 * (X : ℝ)) ^ 3 := by ring
      _ = C0 * (H : ℝ) ^ ((3 : ℝ) / 4) *
          Real.log (2 / theta H) ^ 6 * Real.log (6 * (X : ℝ)) ^ 3 := by
            rw [footprint_theta_scale hH1]
      _ ≤ C0 * (H : ℝ) ^ ((3 : ℝ) / 4) *
          Real.log (3 * (X : ℝ)) ^ 6 * (2 * Real.log (3 * (X : ℝ))) ^ 3 := by
        have hLtheta0 : 0 ≤ Real.log (2 / theta H) :=
          Real.log_nonneg ((le_div_iff₀ hthetap).2 (by linarith only [htheta1]))
        have hL60 : 0 ≤ Real.log (6 * (X : ℝ)) :=
          Real.log_nonneg (by linarith only [hXR])
        have hpTheta := pow_le_pow_left₀ hLtheta0 (footprint_log_theta hH1 hHX) 6
        have hpSix := pow_le_pow_left₀ hL60 (footprint_log_six hX1) 3
        have hbase0 : 0 ≤ C0 * (H : ℝ) ^ ((3 : ℝ) / 4) :=
          mul_nonneg hC0.le (Real.rpow_nonneg (Nat.cast_nonneg H) _)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hpTheta hbase0) hpSix
          (pow_nonneg hL60 _) (mul_nonneg hbase0 (pow_nonneg hlog0 _))
      _ = 8 * C0 * (H : ℝ) ^ ((3 : ℝ) / 4) * Real.log (3 * (X : ℝ)) ^ 9 := by ring
  refine ⟨bad, ?_, ?_⟩
  · exact hbadcount.trans (by
      apply mul_le_mul_of_nonneg_right
      · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      · exact pow_nonneg hlog0 _)
  intro p hp hpnot
  obtain ⟨hpI, hpOdd, hpPrime⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpH, hp2H⟩ := Finset.mem_Ioc.mp hpI
  have hpM : p ≤ M := by omega
  let k : ℕ := 2 * H - p
  have hk : k ∈ Finset.range H := by simp only [Finset.mem_range]; dsimp [k]; omega
  have hknot : k ∉ badK := by
    intro hkbad
    exact hpnot (Finset.mem_filter.mpr ⟨hp, hkbad⟩)
  have hnEq : aa + (1 : ℤ) * (k : ℤ) = (M - p : ℕ) := by dsimp [aa, k]; omega
  have hnNatLo : 2 * X + 2 ≤ M - p := by omega
  have hnNatHi : M - p + 2 ≤ 4 * X := by omega
  have hnRhi : ((M - p : ℕ) : ℝ) ≤ 4 * X := by exact_mod_cast (by omega : M - p ≤ 4 * X)
  have hnEven : Even (M - p) := by
    obtain ⟨m0, hm0⟩ := hModd
    obtain ⟨p0, hp0⟩ := hpOdd
    exact ⟨m0 - p0, by omega⟩
  have hngood := hgoodK k hk hknot
  rw [hnEq] at hngood
  have hnEvenZ : Even ((M - p : ℕ) : ℤ) := by exact_mod_cast hnEven
  let lo : ℕ := max (X + 1) (M - p - 2 * X)
  let hi : ℕ := min (2 * X) (M - p - X - 1)
  have hcardW := footprint_window_card X (M - p) hX1 hnNatLo hnNatHi
  change lo ≤ hi ∧ hi ≤ M - p ∧ ((W X (M - p)).card : ℝ) =
    (hi : ℝ) - (lo : ℝ) + 1 at hcardW
  have hsharp := hngood hnEvenZ (lo : ℝ) (hi : ℝ) true true
    (Nat.cast_nonneg _) (by exact_mod_cast hcardW.1) (by exact_mod_cast hcardW.2.1)
  simp only [Int.toNat_natCast, Int.cast_natCast, ite_true] at hsharp
  have hR := footprint_R_sharp X (M - p) hX1 hnNatLo hnNatHi
  change R X (M - p) = ∑ t ∈ Finset.range (M - p + 1),
    if (lo : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ (hi : ℝ)
    then primeWeight t * primeWeight (M - p - t) else 0 at hR
  rw [← hR, ← footprint_series_eq] at hsharp
  have hS : 0 ≤ series (M - p) := footprint_series_nonneg _
  have hXt : 1 ≤ (X : ℝ) * theta H := footprint_X_theta hH1 hHX
  have hSsmall : series (M - p) ≤ (X : ℝ) * series (M - p) * theta H := by
    calc series (M - p) = 1 * series (M - p) := (one_mul _).symm
      _ ≤ ((X : ℝ) * theta H) * series (M - p) :=
        mul_le_mul_of_nonneg_right hXt hS
      _ = (X : ℝ) * series (M - p) * theta H := by ring
  have htri : |R X (M - p) - ((W X (M - p)).card : ℝ) * series (M - p)| ≤
      |R X (M - p) - ((hi : ℝ) - (lo : ℝ)) * series (M - p)| + series (M - p) := by
    rw [hcardW.2.2]
    calc _ = |(R X (M - p) - ((hi : ℝ) - (lo : ℝ)) * series (M - p)) - series (M - p)| := by congr 1; ring
      _ ≤ _ := (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hS])
  have h97 : |R X (M - p) - ((W X (M - p)).card : ℝ) * series (M - p)| ≤
      97 * (X : ℝ) * series (M - p) * theta H := by
    have hscaled : |R X (M - p) - ((hi : ℝ) - (lo : ℝ)) * series (M - p)| ≤
        96 * (X : ℝ) * series (M - p) * theta H := by
      calc _ ≤ 24 * ((M - p : ℕ) : ℝ) * series (M - p) * theta H := hsharp
        _ ≤ 24 * (4 * (X : ℝ)) * series (M - p) * theta H := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hnRhi (by norm_num : (0 : ℝ) ≤ 24)) hS)
            hthetap.le
        _ = 96 * (X : ℝ) * series (M - p) * theta H := by ring
    calc _ ≤ |R X (M - p) - ((hi : ℝ) - (lo : ℝ)) * series (M - p)| +
          series (M - p) := htri
      _ ≤ 96 * (X : ℝ) * series (M - p) * theta H +
          (X : ℝ) * series (M - p) * theta H := by exact add_le_add hscaled hSsmall
      _ = 97 * (X : ℝ) * series (M - p) * theta H := by ring
  exact h97.trans (by
    apply mul_le_mul_of_nonneg_right
    · apply mul_le_mul_of_nonneg_right
      · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
      · exact hS
    · exact hthetap.le)

end
end TernaryFootprint
