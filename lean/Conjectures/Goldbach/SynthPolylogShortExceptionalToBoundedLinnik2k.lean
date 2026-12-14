import Mathlib
import Mathlib.Combinatorics.Colex

private theorem eventual_count (a C : ℝ) (K : ℕ) (ha : 0 < a) (_hC : 0 < C)
    (hK : 1 ≤ K) :
    ∀ᶠ t : ℝ in Filter.atTop,
      1 ≤ a * t ∧
      C * t ^ (K - 1) < ((Nat.floor (a * t)).choose K : ℝ) := by
  have hp : 0 < (a / 2) ^ K := pow_pos (by positivity) _
  have hf : 0 < (K.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos K
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
    Filter.eventually_ge_atTop ((2 * (K : ℝ) + 2) / a),
    Filter.eventually_gt_atTop (C * K.factorial / (a / 2) ^ K)] with t ht ht₁ ht₂
  have hat : 2 * (K : ℝ) + 2 ≤ a * t := by
    simpa [mul_comm] using (div_le_iff₀ ha).mp ht₁
  have hfloor := Nat.lt_floor_add_one (a * t)
  have hdiff : a / 2 * t ≤ ((Nat.floor (a * t) + 1 - K : ℕ) : ℝ) := by
    have hc : ((Nat.floor (a * t) + 1 - K : ℕ) : ℝ) =
        (Nat.floor (a * t) : ℝ) + 1 - K := by
      rw [Nat.cast_sub, Nat.cast_add, Nat.cast_one]
      exact_mod_cast (show K ≤ Nat.floor (a * t) + 1 by
        have hk : (K : ℝ) < (Nat.floor (a * t) : ℝ) + 1 := by linarith
        exact_mod_cast hk.le)
    rw [hc]
    nlinarith
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ a / 2 * t) hdiff K
  have hb := Nat.pow_le_choose (α := ℝ) K (Nat.floor (a * t))
  have hstrict : C * t ^ (K - 1) < (a / 2 * t) ^ K / K.factorial := by
    apply (lt_div_iff₀ hf).mpr
    have ht₃ : C * K.factorial < (a / 2) ^ K * t := by
      simpa [mul_comm] using (div_lt_iff₀ hp).mp ht₂
    have hz : 0 < t ^ (K - 1) := pow_pos ht _
    have hm := mul_lt_mul_of_pos_right ht₃ hz
    have htp : t ^ K = t ^ (K - 1) * t := by
      conv_lhs => rw [show K = (K - 1) + 1 by omega]
      rw [pow_succ]
    rw [mul_pow, htp]
    nlinarith [hm]
  exact ⟨by linarith, hstrict.trans_le ((div_le_div_of_nonneg_right hpow hf.le).trans hb)⟩

private theorem binary_family (N L H K : ℕ) (hH : H ≤ N)
    (hpow : 2 ^ (L + 1) ≤ H) (_hK : 1 ≤ K) (hN : 2 ∣ N) :
    ∃ F : Finset ℕ,
      F.card = L.choose K ∧
      (∀ m ∈ F, N - H < m ∧ m ≤ N ∧ 2 ∣ m) ∧
      (∀ m ∈ F, ∃ T : Finset ℕ, T.card = K ∧
        (∀ v ∈ T, 1 ≤ v ∧ 2 ^ v ≤ H) ∧ m + (∑ v ∈ T, 2 ^ v) = N)
      := by
  classical
  let A := (Finset.Icc 1 L).powersetCard K
  let s : Finset ℕ → ℕ := fun T => ∑ v ∈ T, 2 ^ v
  have hs : ∀ T ∈ A, s T < H := by
    intro T hT
    have hsub := (Finset.mem_powersetCard.mp hT).1
    have hzero : 0 ∉ T := by
      intro hz
      have := Finset.mem_Icc.mp (hsub hz)
      omega
    have hlt : s (insert 0 T) < 2 ^ (L + 1) := by
      apply Nat.geomSum_lt (by omega)
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · omega
      · have := Finset.mem_Icc.mp (hsub hi)
        omega
    have heq : s (insert 0 T) = 1 + s T := by simp [s, hzero]
    omega
  have hinj : Set.InjOn (fun T => N - s T) (↑A : Set (Finset ℕ)) := by
    intro T hT U hU heq
    apply Finset.geomSum_injective (by omega : 2 ≤ 2)
    change s T = s U
    change N - s T = N - s U at heq
    have := hs T hT
    have := hs U hU
    omega
  refine ⟨A.image (fun T => N - s T), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard]
    simp [Nat.card_Icc]
  · intro m hm
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hm
    have hsum := hs T hT
    refine ⟨by omega, Nat.sub_le _ _, ?_⟩
    have hd : 2 ∣ s T := by
      apply Finset.dvd_sum
      intro v hv
      have hv₁ := (Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hT).1 hv)).1
      exact dvd_pow_self 2 (by omega : v ≠ 0)
    exact Nat.dvd_sub hN hd
  · intro m hm
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hm
    refine ⟨T, (Finset.mem_powersetCard.mp hT).2, ?_, ?_⟩
    · intro v hv
      have hv' := Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hT).1 hv)
      refine ⟨hv'.1, (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : v ≤ L + 1)).trans hpow⟩
    · have := hs T hT
      exact Nat.sub_add_cancel (by omega)

private theorem eventual_size (θ C : ℝ) (K : ℕ) (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hC : 0 < C) (hK : 1 ≤ K) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∃ L : ℕ, C * (Real.log (N : ℝ)) ^ (K - 1) < (L.choose K : ℝ) ∧
        2 ^ (L + 1) ≤ Nat.floor ((N : ℝ) ^ θ) ∧ Nat.floor ((N : ℝ) ^ θ) ≤ N := by
  let a : ℝ := θ / (2 * Real.log 2)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < a := by dsimp [a]; positivity
  have heq : a * (2 * Real.log 2) = θ := by
    dsimp [a]
    exact div_mul_cancel₀ _ (by positivity)
  have ht : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventual_count a C K ha hC hK),
    Filter.eventually_ge_atTop (2 : ℕ)] with N hcount hN
  refine ⟨Nat.floor (a * Real.log (N : ℝ)), hcount.2, ?_, ?_⟩
  · apply Nat.le_floor
    have hNp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hf := Nat.floor_le (by positivity : 0 ≤ a * Real.log (N : ℝ))
    have hb : ((Nat.floor (a * Real.log (N : ℝ)) + 1 : ℕ) : ℝ) * Real.log 2 ≤
        θ * Real.log (N : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      nlinarith [hcount.1, heq]
    have hb' : ((2 ^ (Nat.floor (a * Real.log (N : ℝ)) + 1) : ℕ) : ℝ) ≤ (N : ℝ) ^ θ := by
      push_cast
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.rpow_def_of_pos hNp]
      apply Real.exp_le_exp.mpr
      nlinarith [hb]
    exact hb'
  · apply Nat.floor_le_of_le
    calc
      (N : ℝ) ^ θ ≤ (N : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) hθ₁.le
      _ = N := Real.rpow_one _
theorem Conjectures.Goldbach.SynthPolylogShortExceptionalToBoundedLinnik2k : (letI := Classical.propDecidable;
∀ (θ C : ℝ) (K : ℕ),
  0 < θ → θ < 1 → 0 < C → 1 ≤ K →
  (∃ (N₁ : ℕ), 16 ≤ N₁ ∧
    ∀ (N : ℕ), N₁ ≤ N → 2 ∣ N →
      let H : ℕ := Nat.floor ((N : ℝ) ^ θ);
      (((Finset.Ioc (N - H) N).filter (fun m : ℕ =>
        2 ∣ m ∧ ¬ ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = m)).card : ℝ) ≤
        C * ((Real.log (N : ℝ)) ^ (K - 1))) →
  ∃ (N₀ : ℕ), 16 ≤ N₀ ∧
    ∀ (N : ℕ), N₀ ≤ N → 2 ∣ N →
      ∃ (p₁ p₂ : ℕ) (T : Finset ℕ),
        Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ T.card = K ∧
        (∀ v ∈ T, 1 ≤ v ∧ ((2 ^ v : ℕ) : ℝ) ≤ (N : ℝ) ^ θ) ∧
        p₁ + p₂ + (∑ v ∈ T, 2 ^ v) = N) := by
  classical
  intro θ C K hθ hθ₁ hC hK hex
  obtain ⟨N₁, hN₁, hbad⟩ := hex
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (eventual_size θ C K hθ hθ₁ hC hK)
  refine ⟨max N₁ N₂, hN₁.trans (le_max_left _ _), ?_⟩
  intro N hN hNe
  have hN₁' : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN₂' : N₂ ≤ N := (le_max_right _ _).trans hN
  obtain ⟨L, hcount, hpow, hH⟩ := hN₂ N hN₂'
  let H := Nat.floor ((N : ℝ) ^ θ)
  obtain ⟨F, hcard, hmem, hrep⟩ := binary_family N L H K hH hpow hK hNe
  let E := (Finset.Ioc (N - H) N).filter (fun m : ℕ =>
    2 ∣ m ∧ ¬ ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = m)
  have hbound : (E.card : ℝ) ≤ C * (Real.log (N : ℝ)) ^ (K - 1) := by
    convert hbad N hN₁' hNe using 1
    congr 2
    ext m
    simp only [E, H, Finset.mem_filter]
  have hgood : ∃ m ∈ F, ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = m := by
    by_contra hn
    push Not at hn
    have hsub : F ⊆ E := by
      intro m hm
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Ioc.mpr ⟨(hmem m hm).1, (hmem m hm).2.1⟩,
        (hmem m hm).2.2, ?_⟩
      rintro ⟨p, q, hp, hq, heq⟩
      exact hn m hm p q hp hq heq
    have hh : (F.card : ℝ) ≤ (E.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    rw [hcard] at hh
    linarith
  obtain ⟨m, hm, p₁, p₂, hp₁, hp₂, hpq⟩ := hgood
  obtain ⟨T, hTK, hTv, hsum⟩ := hrep m hm
  refine ⟨p₁, p₂, T, hp₁, hp₂, hTK, ?_, ?_⟩
  · intro v hv
    refine ⟨(hTv v hv).1, ?_⟩
    have hle : ((2 ^ v : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast (hTv v hv).2
    exact hle.trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) θ))
  · omega
