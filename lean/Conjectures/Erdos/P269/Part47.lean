import Conjectures.Erdos.P269.Part46
noncomputable section
/- Inlined local module DependentTripleFocalObservations. -/
section



/-! The observed own indices are exactly the labelled short telescopes on each candidate. -/

namespace Erdos269Proof.DependentTriple

open scoped Classical

noncomputable def focalObservedIndices {P : Finset ℕ} (F : Finset ℤ) (labels : Finset (P × ℤ))
    (center : ℤ → P → ℤ) (u : P → ℤ) (p : P) : Finset ℤ :=
  F.biUnion (fun n => (labels.filter (fun x => x.1 = p)).biUnion (fun x =>
    (shortTelescopePositions (u p)).image (fun s => center n p + x.2 + s)))

theorem mem_focalObservedIndices {P : Finset ℕ} {F : Finset ℤ} {labels : Finset (P × ℤ)}
    {center : ℤ → P → ℤ} {u : P → ℤ} {p : P} {j : ℤ} :
    j ∈ focalObservedIndices F labels center u p ↔
      ∃ n ∈ F, ∃ x ∈ labels, x.1 = p ∧ ∃ s ∈ shortTelescopePositions (u p), center n p + x.2 + s = j := by
  simp only [focalObservedIndices, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image, and_assoc]

theorem focalObservedIndices_clocks_in_window {P : Finset ℕ} {F : Finset ℤ} {H : ℕ}
    {center : ℤ → P → ℤ} {u : P → ℤ} {l₀ L low high N δ U : ℝ}
    (hL : 0 ≤ L) (hperiod : ∀ p : P, 0 ≤ Real.log (p : ℕ) ∧ Real.log (p : ℕ) ≤ L)
    (htime : ∀ n ∈ F, low*N ≤ (n : ℝ)*l₀ ∧ (n : ℝ)*l₀ ≤ high*N)
    (hphase : ∀ n ∈ F, ∀ p, |(n : ℝ)*l₀ - (center n p : ℝ)*Real.log (p : ℕ)| ≤ δ)
    (hu : ∀ p, |(u p : ℝ)| ≤ U) (hsize : ((H : ℝ)+U)*L + δ ≤ N) :
    ∀ p : P, ∀ j ∈ focalObservedIndices F (clockOffsetRoster P H) center u p,
      (low-1)*N ≤ (j : ℝ)*Real.log (p : ℕ) ∧ (j : ℝ)*Real.log (p : ℕ) ≤ (high+1)*N := by
  intro p j hj
  obtain ⟨n, hn, x, hx, hxp, s, hs, rfl⟩ := mem_focalObservedIndices.mp hj
  have hX := mem_clockOffsetRoster.mp hx
  have hu₀ := abs_le.mp (hu p)
  have hU : 0 ≤ U := (abs_nonneg _).trans (hu p)
  obtain ⟨hs₀, hs₁⟩ := Finset.mem_Icc.mp hs
  have hsmin : min (0 : ℤ) (u p) ≤ s := by omega
  have hs₀R : min (0 : ℝ) (u p : ℝ) ≤ (s : ℝ) := by exact_mod_cast hsmin
  have hs₁R : (s : ℝ) ≤ max 0 (u p : ℝ) := by exact_mod_cast hs₁
  have hS : |(s : ℝ)| ≤ U := abs_le.mpr ⟨(le_min (neg_nonpos.mpr hU) hu₀.1).trans hs₀R, hs₁R.trans (max_le hU hu₀.2)⟩
  have hTotal : |(((x.2 + s : ℤ) : ℝ) * Real.log (p : ℕ))| ≤ ((H : ℝ)+U)*L := by
    rw [Int.cast_add, abs_mul, abs_of_nonneg (hperiod p).1]
    exact mul_le_mul ((abs_add_le ..).trans (add_le_add hX hS)) (hperiod p).2
      (hperiod p).1 (by positivity)
  have ht := htime n hn
  have hp := abs_le.mp (hphase n hn p)
  have hbound := abs_le.mp hTotal
  push_cast at hbound ⊢
  exact ⟨by linarith only [hsize, ht.1, hp.2, hbound.1], by linarith only [hsize, ht.2, hp.1, hbound.2]⟩

theorem exists_integer_candidate_centers {P : Finset ℕ} (D n₀ : ℤ) (hD : D ≠ 0)
    (center : ℕ → P → ℤ) : ∃ actual : ℤ → P → ℤ,
      ∀ j, actual (residueReferenceIndex D n₀ hD j) = center j := by
  let e := residueReferenceIndex D n₀ hD
  refine ⟨fun i => center (Function.invFun e i), ?_⟩
  intro j
  exact congrArg center (Function.leftInverse_invFun e.injective j)

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleIsolatedPacket. -/
section



/-! Selecting common actual buffers around an isolated pair. -/

namespace Erdos269Proof.DependentTriple

open scoped Classical

theorem exists_isolated_clock_packet {P : Finset ℕ} {I : Type*}
    (hP : ∀ p ∈ P, p.Prime) (p q : P) {c κ ε A middle : ℝ} {H D : ℕ}
    (hsep : PrimeLogSeparation (fun k : P => (k : ℕ)) c κ) (hD : 2 ≤ D)
    (hε : 0 ≤ ε) (hmiddle : ε < middle)
    (hmargin : middle + ε < bareClockGap c κ (D * H + 1) / (D : ℝ))
    (hA : middle ≤ A) (hsmall : 2 * ε < 1 / (((clockOffsetRoster P H).card : ℝ) + 1))
    (offset : P → ℤ) (hcap : ∀ p, |offset p| ≤ (1 : ℤ))
    (hoff : ∀ k, offset k = 0 ↔ k = p ∨ k = q)
    (reference : I → ℝ) (center : I → P → ℤ) (hc : ∀ i p, (H : ℤ) < center i p)
    (hphase : ∀ i a, |clockCopyOffset (center i) (reference i) a - rationalClockOffset D offset a| ≤ ε)
    (hcover : ∀ i a, |clockCopyOffset (center i) (reference i) a| ≤ A + 1 → a ∈ clockOffsetRoster P H) :
    ∃ left right : ℝ, ∃ leftLabels rightLabels : List (P × ℤ),
      -A - 1 ≤ left ∧ left < -A ∧ A ≤ right ∧ right < A + 1 ∧
      (∀ i, clockWordAtCutoffs P (reference i) left (-middle) =
        leftLabels.map (fun a => primeClockDigit P (clockCopyEvent (center i) a))) ∧
      (∀ i, clockWordAtCutoffs P (reference i) middle right =
        rightLabels.map (fun a => primeClockDigit P (clockCopyEvent (center i) a))) ∧
      ∀ i a, clockCopyOffset (center i) (reference i) a ∈ Set.Ico (-middle) middle ↔
        a = (p, 0) ∨ a = (q, 0) := by
  let phase := rationalClockOffset D offset
  obtain ⟨left, hleft₀, hleft₁, hleftAway⟩ := exists_clock_endpoint (clockOffsetRoster P H) phase (-A - 1) hsmall
  obtain ⟨right, hright₀, hright₁, hrightAway⟩ := exists_clock_endpoint (clockOffsetRoster P H) phase A hsmall
  have hleft : left < -A := by linarith only [hleft₁]
  have hl : left ≤ -middle := by linarith only [hleft, hA]
  have hr : middle ≤ right := hA.trans hright₀
  have hD₀ : 0 < D := by omega
  have hmiddle₀ := hε.trans_lt hmiddle
  have hgap : 2 * ε < bareClockGap c κ (D * H + 1) / (D : ℝ) := by linarith only [hmargin, hmiddle]
  have hcap' (k : P) : |(offset k : ℝ)| ≤ 1 := by exact_mod_cast hcap k
  have hp0 : (p, (0 : ℤ)) ∈ clockOffsetRoster P H := by simp [mem_clockOffsetRoster]
  have hphase0 : phase (p, 0) = 0 := by
    have hz := (hoff p).mpr (Or.inl rfl)
    simp [phase, rationalClockOffset, scaledOffsetLabel, bareClockOffset, hz]
  have hcenterAway (a : P × ℤ) (ha : a ∈ clockOffsetRoster P H) :
      ε < |phase a - (-middle)| ∧ ε < |phase a - middle| := by
    by_cases hz : (scaledOffsetLabel D offset a).2 = 0
    · have he : phase a = 0 := by
        dsimp [phase, rationalClockOffset, bareClockOffset]
        rw [hz, Int.cast_zero, zero_mul, zero_div]
      simpa only [he, zero_sub, abs_neg, abs_of_pos hmiddle₀, and_self] using hmiddle
    · have hne : a ≠ (p, 0) := by
        intro hh
        apply hz
        rw [hh]
        simp [scaledOffsetLabel, (hoff p).mpr (Or.inl rfl)]
      have hh := rationalClockOffset_abs_sub_ge hsep hD₀ offset hcap' ha hp0 hne (Or.inl hz)
      change bareClockGap c κ (D * H + 1) / (D : ℝ) ≤ |phase a - phase (p, 0)| at hh
      rw [hphase0, sub_zero] at hh
      constructor
      · have hb := abs_sub_le (phase a) (-middle) 0
        simp only [sub_zero, abs_neg, abs_of_pos hmiddle₀] at hb
        linarith only [hh, hb, hmargin]
      · have hb := abs_sub_le (phase a) middle 0
        simp only [sub_zero, abs_of_pos hmiddle₀] at hb
        linarith only [hh, hb, hmargin]
  have hcoverage (i : I) (a : P × ℤ) (ha : clockCopyOffset (center i) (reference i) a ∈ Set.Ico left right) :
      a ∈ clockOffsetRoster P H := hcover i a (abs_le.mpr ⟨by linarith only [hleft₀, ha.1], by linarith only [hright₁, ha.2]⟩)
  refine ⟨left, right, shiftedBareClockWord P H phase left (-middle), shiftedBareClockWord P H phase middle right,
    hleft₀, hleft, hright₀, hright₁, ?_, ?_, ?_⟩
  · intro i
    refine clockWordAtCutoffs_eq_shifted_bare hP p.property phase hl hleftAway (fun a ha => (hcenterAway a ha).1)
      ?_ (center i) (hc i) (hphase i) ?_
    · intro a ha b hb ha' _ hne
      have houter : middle ≤ |-(phase a)| := le_abs_self (-phase a) |>.trans' (by linarith only [ha'.2])
      have houter' : middle ≤ |phase a| := by simpa only [abs_neg] using houter
      exact isolated_bare_pair_separation hsep hD₀ hmiddle₀ hgap offset hcap' ha hb hne houter'
    · intro a ha
      exact hcoverage i a ⟨ha.1, ha.2.trans_le (by linarith only [hmiddle₀, hr])⟩
  · intro i
    refine clockWordAtCutoffs_eq_shifted_bare hP p.property phase hr (fun a ha => (hcenterAway a ha).2) hrightAway
      ?_ (center i) (hc i) (hphase i) ?_
    · intro a ha b hb ha' _ hne
      exact isolated_bare_pair_separation hsep hD₀ hmiddle₀ hgap offset hcap' ha hb hne (ha'.1.trans (le_abs_self _))
    · intro a ha
      exact hcoverage i a ⟨(by linarith only [hl, hmiddle₀, ha.1]), ha.2⟩
  · intro i
    apply isolated_center_membership hsep hD hmiddle hmargin offset hcap hoff (center i) (hphase i)
    intro a ha
    exact hcoverage i a ⟨hl.trans ha.1, ha.2.trans_le hr⟩

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleBufferSchedule. -/
section



/-! Logarithmic buffer heights and their uniform separation margins. -/

namespace Erdos269Proof.DependentTriple

open Filter

theorem eventually_clock_buffer_parameters (P : Finset ℕ) {c κ B J ℓ C phase D₀ : ℝ} {m : ℕ}
    (hc : 0 < c) (hκ : 0 ≤ κ) (hB : 0 < B) (hJ : 0 < J) (hℓ : 0 < ℓ) (hspan : B < J * ℓ)
    (hC : 0 < C) (hphase : 0 ≤ phase) (hm : 0 < m) (hDκ : κ < D₀) (hD₁ : 1 < D₀) :
    ∀ᶠ N : ℝ in atTop,
      let A := B * Real.log N
      let H := ⌈J * Real.log N⌉₊
      let ε := C * (Real.log N)^(-D₀)
      let middle := 2 * ε
      0 < H ∧ 0 < ε ∧ ε < middle ∧ middle ≤ A ∧
      A + 1 + ε + phase ≤ (H : ℝ) * ℓ ∧
      middle + ε < bareClockGap c κ (m * H + 1) / (m : ℝ) ∧
      2 * ε < 1 / (((clockOffsetRoster P H).card : ℝ) + 1) := by
  let Hcap := 2 * ((m : ℝ) * (J + 1) + 1)
  let rosterCap := (P.card : ℝ) * (2 * J + 3) + 1
  let gap := c * Hcap^(-κ) / (m : ℝ)
  have hHcap : 0 < Hcap := by positivity
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hgap : 0 < gap := by positivity
  have h₁ := Real.tendsto_log_atTop.eventually (eventually_const_mul_rpow_lt (A := C)
    (show -D₀ < 0 by linarith) (show (0 : ℝ) < 1 by norm_num))
  have h₂ := Real.tendsto_log_atTop.eventually (eventually_const_mul_rpow_lt (A := 3 * C)
    (show -D₀ < -κ by linarith) hgap)
  have h₃ := Real.tendsto_log_atTop.eventually (eventually_const_mul_rpow_lt (A := 2 * C * rosterCap)
    (show 1 - D₀ < 0 by linarith) (show (0 : ℝ) < 1 by norm_num))
  have h₄ := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max (max 1 (2 / B)) ((2 + phase) / (J * ℓ - B))))
  filter_upwards [h₁, h₂, h₃, h₄] with N h₁ h₂ h₃ h₄
  let L := Real.log N
  let A := B * L
  let H := ⌈J * L⌉₊
  let ε := C * L^(-D₀)
  let middle := 2 * ε
  have hL : 1 ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans h₄)
  have hL₀ := zero_lt_one.trans_le hL
  have hH : 0 < H := Nat.ceil_pos.mpr (mul_pos hJ hL₀)
  have hH_R : (H : ℝ) < J * L + 1 := Nat.ceil_lt_add_one (by positivity)
  have hHcap' : (H : ℝ) ≤ (J + 1) * L := by nlinarith only [hH_R, hL]
  have hε : 0 < ε := by positivity
  have hε' : ε ≤ 1 := by simpa only [Real.rpow_zero, one_mul] using h₁.le
  refine ⟨hH, hε, by change ε < 2 * ε; linarith only [hε], ?_, ?_, ?_, ?_⟩
  · have hA₀ := (le_max_right 1 (2 / B)).trans ((le_max_left _ _).trans h₄)
    have hA₁ := (div_le_iff₀ hB).mp hA₀
    change 2 * ε ≤ B * L
    nlinarith only [hA₁, hε']
  · have hz := (div_le_iff₀ (sub_pos.mpr hspan)).mp ((le_max_right _ _).trans h₄)
    have hb : J * L * ℓ ≤ (H : ℝ) * ℓ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hℓ.le
    change B * L + 1 + ε + phase ≤ (H : ℝ) * ℓ
    nlinarith only [hz, hb, hε']
  · have hdim : (2 * ((m * H + 1 : ℕ) : ℝ)) ≤ Hcap * L := by
      push_cast
      dsimp [Hcap]
      nlinarith only [hL, mul_le_mul_of_nonneg_left hHcap' hmR.le]
    have hb : gap * L^(-κ) ≤ bareClockGap c κ (m * H + 1) / (m : ℝ) := by
      change c * Hcap^(-κ) / (m : ℝ) * L^(-κ) ≤ c * (2 * ((m * H + 1 : ℕ) : ℝ))^(-κ) / (m : ℝ)
      have heq : c * Hcap^(-κ) / (m : ℝ) * L^(-κ) = c * (Hcap * L)^(-κ) / (m : ℝ) := by
        rw [Real.mul_rpow hHcap.le hL₀.le]
        ring
      rw [heq]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 2 * ((m * H + 1 : ℕ) : ℝ)) hdim (neg_nonpos.mpr hκ)) hc.le) hmR.le
    apply lt_of_lt_of_le _ hb
    change 3 * C * L^(-D₀) < gap * L^(-κ) at h₂
    change 2 * (C * L^(-D₀)) + C * L^(-D₀) < _
    linarith only [h₂]
  · have hroster : ((clockOffsetRoster P H).card : ℝ) + 1 ≤ rosterCap * L := by
      rw [clockOffsetRoster_card]
      push_cast
      have hbase : 2 * (H : ℝ) + 1 ≤ (2 * J + 3) * L := by nlinarith only [hHcap', hL]
      have hh := mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg P.card : (0 : ℝ) ≤ P.card)
      dsimp [rosterCap]
      nlinarith only [hh, hL]
    have hcalc : 2 * ε * (rosterCap * L) = (2 * C * rosterCap) * L^(1 - D₀) := by
      dsimp [ε]
      have he : 1 - D₀ = -D₀ + 1 := by ring
      rw [he, Real.rpow_add hL₀, Real.rpow_one]
      ring
    apply (lt_div_iff₀ (by positivity : 0 < ((clockOffsetRoster P H).card : ℝ) + 1)).mpr
    calc
      _ ≤ 2 * ε * (rosterCap * L) := mul_le_mul_of_nonneg_left hroster (by positivity)
      _ = _ := hcalc
      _ < 1 := by simpa only [Real.rpow_zero, one_mul] using h₃

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleFocalBuffers. -/
section



/-! A common actual buffer roster, with the same construction for both possible central rosters. -/

namespace Erdos269Proof.DependentTriple

open scoped Classical

structure FocalClockBuffers (P : Finset ℕ) {I : Type*} (reference : I → ℝ)
    (center : I → P → ℤ) (offset : P → ℤ) (H : ℕ) (A middle : ℝ) where
  left : ℝ
  right : ℝ
  leftLabels : List (P × ℤ)
  rightLabels : List (P × ℤ)
  leftRange : -A - 1 ≤ left ∧ left < -A
  rightRange : A ≤ right ∧ right < A + 1
  labelsInRoster : ∀ a ∈ leftLabels ++ rightLabels, a ∈ clockOffsetRoster P H
  leftActual : ∀ i, clockWordAtCutoffs P (reference i) left (-middle) =
    leftLabels.map (fun a => primeClockDigit P (clockCopyEvent (center i) a))
  rightActual : ∀ i, clockWordAtCutoffs P (reference i) middle right =
    rightLabels.map (fun a => primeClockDigit P (clockCopyEvent (center i) a))
  centerActual : ∀ i a, clockCopyOffset (center i) (reference i) a ∈ Set.Ico (-middle) middle ↔
    a.2 = 0 ∧ offset a.1 = 0

theorem exists_focal_clock_buffers {P : Finset ℕ} {I : Type*}
    (hP : ∀ p ∈ P, p.Prime) (p : P) {c κ ε A middle : ℝ} {H D : ℕ}
    (hsep : PrimeLogSeparation (fun k : P => (k : ℕ)) c κ) (hD : 0 < D)
    (hε : 0 ≤ ε) (hmiddle : ε < middle)
    (hmargin : middle + ε < bareClockGap c κ (D * H + 1) / (D : ℝ))
    (hA : middle ≤ A) (hsmall : 2 * ε < 1 / (((clockOffsetRoster P H).card : ℝ) + 1))
    (offset : P → ℤ) (hp : offset p = 0)
    (hcap : ∀ p, |offset p| ≤ (1 : ℤ)) (hcapD : ∀ p, |offset p| < (D : ℤ))
    (reference : I → ℝ) (center : I → P → ℤ) (hc : ∀ i p, (H : ℤ) < center i p)
    (hphase : ∀ i a, |clockCopyOffset (center i) (reference i) a - rationalClockOffset D offset a| ≤ ε)
    (hcover : ∀ i a, |clockCopyOffset (center i) (reference i) a| ≤ A + 1 → a ∈ clockOffsetRoster P H) :
    Nonempty (FocalClockBuffers P reference center offset H A middle) := by
  let phase := rationalClockOffset D offset
  let gap := bareClockGap c κ (D * H + 1) / (D : ℝ)
  obtain ⟨left, hleft₀, hleft₁, hleftAway⟩ := exists_clock_endpoint (clockOffsetRoster P H) phase (-A - 1) hsmall
  obtain ⟨right, hright₀, hright₁, hrightAway⟩ := exists_clock_endpoint (clockOffsetRoster P H) phase A hsmall
  have hleft : left < -A := by linarith only [hleft₁]
  have hl : left ≤ -middle := by linarith only [hleft, hA]
  have hr : middle ≤ right := hA.trans hright₀
  have hm := hε.trans_lt hmiddle
  have hgap : 2 * ε < gap := by linarith only [hmargin, hmiddle]
  have hcap' (k : P) : |(offset k : ℝ)| ≤ 1 := by exact_mod_cast hcap k
  have hp0 : (p, (0 : ℤ)) ∈ clockOffsetRoster P H := by simp [mem_clockOffsetRoster]
  have hz (a : P × ℤ) (ha : (scaledOffsetLabel D offset a).2 = 0) : phase a = 0 := by
    simp [phase, rationalClockOffset, bareClockOffset, ha]
  have hpz : (scaledOffsetLabel D offset (p, 0)).2 = 0 := by simp [scaledOffsetLabel, hp]
  have haway (a : P × ℤ) (ha : a ∈ clockOffsetRoster P H)
      (hnz : (scaledOffsetLabel D offset a).2 ≠ 0) : gap ≤ |phase a| := by
    have hne : a ≠ (p, 0) := fun he => hnz (he ▸ hpz)
    have h := rationalClockOffset_abs_sub_ge hsep hD offset hcap' ha hp0 hne (Or.inl hnz)
    change gap ≤ |phase a - phase (p, 0)| at h
    rwa [hz (p, 0) hpz, sub_zero] at h
  have hcenterAway (a : P × ℤ) (ha : a ∈ clockOffsetRoster P H) :
      ε < |phase a - (-middle)| ∧ ε < |phase a - middle| := by
    by_cases he : (scaledOffsetLabel D offset a).2 = 0
    · simpa only [hz a he, zero_sub, abs_neg, abs_of_pos hm, and_self] using hmiddle
    · have hlow := haway a ha he
      have hleft := abs_sub_le (phase a) (-middle) 0
      have hright := abs_sub_le (phase a) middle 0
      simp only [sub_zero, abs_neg, abs_of_pos hm] at hleft hright
      constructor <;> linarith only [hlow, hleft, hright, hmargin]
  have hcoverage (i : I) (a : P × ℤ) (ha : clockCopyOffset (center i) (reference i) a ∈ Set.Ico left right) :
      a ∈ clockOffsetRoster P H := hcover i a (abs_le.mpr ⟨by linarith only [hleft₀, ha.1], by linarith only [hright₁, ha.2]⟩)
  let leftLabels := shiftedBareClockWord P H phase left (-middle)
  let rightLabels := shiftedBareClockWord P H phase middle right
  have hlabels (a : P × ℤ) {x y : ℝ} (ha : a ∈ shiftedBareClockWord P H phase x y) :
      a ∈ clockOffsetRoster P H := by
    rw [shiftedBareClockWord, mem_clockSort, Finset.mem_filter] at ha
    exact ha.1
  refine ⟨⟨left, right, leftLabels, rightLabels, ⟨hleft₀, hleft⟩, ⟨hright₀, hright₁⟩,
    fun a ha => (List.mem_append.mp ha).elim (hlabels a) (hlabels a), ?_, ?_, ?_⟩⟩
  · intro i
    refine clockWordAtCutoffs_eq_shifted_bare hP p.property phase hl hleftAway (fun a ha => (hcenterAway a ha).1)
      ?_ (center i) (hc i) (hphase i) ?_
    · intro a ha b hb ha' _ hne
      have habs : middle ≤ |phase a| := by
        rw [← abs_neg (phase a)]
        exact (by linarith only [ha'.2] : middle ≤ -(phase a)).trans (le_abs_self _)
      exact isolated_bare_pair_separation hsep hD hm hgap offset hcap' ha hb hne habs
    · intro a ha
      exact hcoverage i a ⟨ha.1, ha.2.trans_le (by linarith only [hm, hr])⟩
  · intro i
    refine clockWordAtCutoffs_eq_shifted_bare hP p.property phase hr (fun a ha => (hcenterAway a ha).2) hrightAway
      ?_ (center i) (hc i) (hphase i) ?_
    · intro a ha b hb ha' _ hne
      exact isolated_bare_pair_separation hsep hD hm hgap offset hcap' ha hb hne (ha'.1.trans (le_abs_self _))
    · intro a ha
      exact hcoverage i a ⟨by linarith only [hl, hm, ha.1], ha.2⟩
  · intro i a
    rw [← scaled_offset_zero_iff hD (hcapD a.1)]
    change _ ↔ (scaledOffsetLabel D offset a).2 = 0
    constructor
    · intro ha
      by_contra hne
      have hmem := hcoverage i a ⟨hl.trans ha.1, ha.2.trans_le hr⟩
      have hlow := haway a hmem hne
      have habs := abs_le.mpr ⟨ha.1, ha.2.le⟩
      have htriangle := abs_sub_le (phase a) (clockCopyOffset (center i) (reference i) a) 0
      simp only [sub_zero, abs_sub_comm (phase a)] at htriangle
      linarith only [hlow, habs, htriangle, hphase i a, hmargin]
    · intro ha
      have hb := hphase i a
      change |clockCopyOffset (center i) (reference i) a - phase a| ≤ ε at hb
      rw [hz a ha, sub_zero] at hb
      exact ⟨by linarith only [(abs_le.mp hb).1, hmiddle], (abs_le.mp hb).2.trans_lt hmiddle⟩

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleComparison. -/
section


/-! Finite endgame for the two possible chronological comparisons. -/

namespace Erdos269Proof.DependentTriple

structure ClockShifts where
  base : ℝ
  short : ℝ
  auxiliary : ℝ
  grouped : ℝ
  represented : ℝ

def ClockShifts.digit (x : ClockShifts) (f : ℝ → ℝ) (i : FourCopies) : ℝ :=
  f (packetTime x.base x.short x.auxiliary x.grouped x.represented i)

def ClockShifts.groupedDifference (x : ClockShifts) (f : ℝ → ℝ) : ℝ :=
  delta x.grouped (delta x.represented f) x.base

def ClockShifts.fullDifference (x : ClockShifts) (f : ℝ → ℝ) : ℝ :=
  delta x.short (delta x.auxiliary (delta x.grouped (delta x.represented f))) x.base

theorem ClockShifts.sum_digit_eq (x : ClockShifts) (f : ℝ → ℝ) :
    (∑ i : FourCopies, (copyWeight i : ℝ) * x.digit f i) = x.fullDifference f :=
  packet_weighted_digit f x.base x.short x.auxiliary x.grouped x.represented

structure ExactPacketBuffers (P : Finset ℕ) (b : ℤ) where
  start : FourCopies → ℕ
  precentral : FourCopies → ℕ
  postcentral : FourCopies → ℕ
  finish : FourCopies → ℕ
  left : List (ℝ × (FourCopies → ℝ))
  right : List (ℝ × (FourCopies → ℝ))
  leftSteps : ∀ i, PrefixClockSteps (P : Set ℕ) (start i) (left.map (fun e => (e.1, e.2 i))) (precentral i)
  rightSteps : ∀ i, PrefixClockSteps (P : Set ℕ) (postcentral i) (right.map (fun e => (e.1, e.2 i))) (finish i)
  leftZero : ∀ e ∈ left, (∑ i, (copyWeight i : ℝ) * e.2 i) = 0
  rightZero : ∀ e ∈ right, (∑ i, (copyWeight i : ℝ) * e.2 i) = 0
  leftContract : |(b : ℝ) * (∑ i, (copyWeight i : ℝ) * prefixState (P : Set ℕ) (precentral i))| <
    |(left.map Prod.fst).prod|
  rightContract : |(b : ℝ) * (∑ i, (copyWeight i : ℝ) * prefixState (P : Set ℕ) (finish i))| <
    |(right.map Prod.fst).prod|

theorem ExactPacketBuffers.pair_contradiction {P : Finset ℕ} {p q : P} {a b : ℤ}
    (hp : (p : ℕ).Prime) (hq : (q : ℕ).Prime) (hb : b ≠ 0)
    (hseries : (b : ℝ) * Erdos269.series (P : Set ℕ) = a)
    (buffers : ExactPacketBuffers P b) (x y : ClockShifts)
    (hsteps : ∀ i, PrefixClockSteps (P : Set ℕ) (buffers.precentral i)
      (pairCentralWord (p : ℕ) (q : ℕ) (x.digit (fun t => smoothLogCount P t) i)
        (y.digit (fun t => smoothLogCount P t) i) i) (buffers.postcentral i))
    (hx : x.fullDifference (fun t => smoothLogCount P t) = 0)
    (hy : y.fullDifference (fun t => smoothLogCount P t) = 0)
    (hcorrection : x.groupedDifference (fun t => smoothLogCount P t) ≠
      y.groupedDifference (fun t => smoothLogCount P t)) : False := by
  let f := fun t => (smoothLogCount P t : ℝ)
  let center := fun i => pairCentralWord (p : ℕ) (q : ℕ) (x.digit f i) (y.digit f i) i
  let reference := fun i => clockDigitSum [((p : ℕ), x.digit f i), ((q : ℕ), y.digit f i)]
  have href : (∑ i, (copyWeight i : ℝ) * reference i) = 0 :=
    fixed_pair_reference_zero ((x.sum_digit_eq f).trans hx) ((y.sum_digit_eq f).trans hy)
  have hprod (i : FourCopies) : ((center i).map Prod.fst).prod = (p : ℕ) * ((q : ℕ) : ℝ) := by
    unfold center pairCentralWord
    split <;> simp [mul_comm]
  have hz := zero_buffers_force_correction_zero hp p.property hb hseries
    buffers.start buffers.precentral buffers.postcentral buffers.finish buffers.left buffers.right
    center reference buffers.leftSteps hsteps buffers.rightSteps buffers.leftZero buffers.rightZero
    buffers.leftContract buffers.rightContract href hprod
  have he := pair_central_packet_correction ((p : ℕ) : ℝ) ((q : ℕ) : ℝ)
    (x₁ := x.base) (u₁ := x.short) (g₁ := x.auxiliary) (e₁ := x.grouped) (d₁ := x.represented)
    (x₂ := y.base) (u₂ := y.short) (g₂ := y.auxiliary) (e₂ := y.grouped) (d₂ := y.represented) f
  change (∑ i, (copyWeight i : ℝ) * (clockDigitSum (center i) - reference i)) =
    -((((p : ℕ) : ℝ) - 1) * (((q : ℕ) : ℝ) - 1) * (x.groupedDifference f - y.groupedDifference f)) at he
  rw [he, neg_eq_zero] at hz
  have hp' : (1 : ℝ) < (p : ℕ) := by exact_mod_cast hp.one_lt
  have hq' : (1 : ℝ) < (q : ℕ) := by exact_mod_cast hq.one_lt
  exact (mul_ne_zero (mul_ne_zero (sub_pos.mpr hp').ne' (sub_pos.mpr hq').ne')
    (sub_ne_zero.mpr hcorrection)) hz

theorem ExactPacketBuffers.triple_contradiction {P : Finset ℕ} {p q r : P} {a b : ℤ}
    (hp : (p : ℕ).Prime) (hb : b ≠ 0) (hseries : (b : ℝ) * Erdos269.series (P : Set ℕ) = a)
    (buffers : ExactPacketBuffers P b) (x y z : ClockShifts)
    (hsteps : ∀ i, PrefixClockSteps (P : Set ℕ) (buffers.precentral i)
      (tripleCentralWord (p : ℕ) (q : ℕ) (r : ℕ) (x.digit (fun t => smoothLogCount P t) i)
        (y.digit (fun t => smoothLogCount P t) i) (z.digit (fun t => smoothLogCount P t) i) i)
      (buffers.postcentral i))
    (hx : x.fullDifference (fun t => smoothLogCount P t) = 0)
    (hy : y.fullDifference (fun t => smoothLogCount P t) = 0)
    (hz : z.fullDifference (fun t => smoothLogCount P t) = 0)
    (hcorrection : let f := fun t => (smoothLogCount P t : ℝ)
      let pR := ((p : ℕ) : ℝ)
      let qR := ((q : ℕ) : ℝ)
      let rR := ((r : ℕ) : ℝ)
      (pR - 1) * (qR * rR - 1) * (x.groupedDifference f - z.groupedDifference f) -
        (qR - 1) * (pR * rR - 1) * (y.groupedDifference f - z.groupedDifference f) ≠ 0) : False := by
  let f := fun t => (smoothLogCount P t : ℝ)
  let pR := ((p : ℕ) : ℝ)
  let qR := ((q : ℕ) : ℝ)
  let rR := ((r : ℕ) : ℝ)
  let center := fun i => tripleCentralWord pR qR rR (x.digit f i) (y.digit f i) (z.digit f i) i
  let reference := fun i => clockDigitSum [(pR, x.digit f i), (rR, z.digit f i), (qR, y.digit f i)]
  have href : (∑ i, (copyWeight i : ℝ) * reference i) = 0 :=
    fixed_triple_reference_zero ((x.sum_digit_eq f).trans hx) ((y.sum_digit_eq f).trans hy)
      ((z.sum_digit_eq f).trans hz)
  have hprod (i : FourCopies) : ((center i).map Prod.fst).prod = pR * qR * rR := by
    unfold center tripleCentralWord
    split <;> simp <;> ring
  have hc := zero_buffers_force_correction_zero hp p.property hb hseries
    buffers.start buffers.precentral buffers.postcentral buffers.finish buffers.left buffers.right
    center reference buffers.leftSteps hsteps buffers.rightSteps buffers.leftZero buffers.rightZero
    buffers.leftContract buffers.rightContract href hprod
  have he := triple_central_packet_correction pR qR rR
    (x₁ := x.base) (u₁ := x.short) (g₁ := x.auxiliary) (e₁ := x.grouped) (d₁ := x.represented)
    (x₂ := y.base) (u₂ := y.short) (g₂ := y.auxiliary) (e₂ := y.grouped) (d₂ := y.represented)
    (x₃ := z.base) (u₃ := z.short) (g₃ := z.auxiliary) (e₃ := z.grouped) (d₃ := z.represented) f
  change (∑ i, (copyWeight i : ℝ) * (clockDigitSum (center i) - reference i)) =
    -((pR - 1) * (qR * rR - 1) * (x.groupedDifference f - z.groupedDifference f) -
      (qR - 1) * (pR * rR - 1) * (y.groupedDifference f - z.groupedDifference f)) at he
  rw [he, neg_eq_zero] at hc
  exact hcorrection hc

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleFocalWords. -/
section



/-! The actual focal prefixes carry the corresponding shifted strict-count digits. -/

namespace Erdos269Proof.DependentTriple

noncomputable def rowClockShifts {P : Finset ℕ} (base u g e d : P → ℤ) (p : P) : ClockShifts :=
  let l := Real.log (p : ℕ)
  ⟨(base p : ℝ) * l, (u p : ℝ) * l, (g p : ℝ) * l, (e p : ℝ) * l, (d p : ℝ) * l⟩

theorem rowClockShifts_digit_zero {P : Finset ℕ} (base u g e d : P → ℤ) (p : P)
    (hz : let l := Real.log (p : ℕ)
      delta ((u p : ℝ) * l) (delta ((g p : ℝ) * l)
        (delta ((e p : ℝ) * l) (delta ((d p : ℝ) * l) (count P)))) ((base p : ℝ) * l) = 0) :
    (rowClockShifts base u g e d p).fullDifference (fun t => smoothLogCount P t) = 0 := by
  rw [← ClockShifts.sum_digit_eq]
  exact clock_count_packet_digit_zero P hz

theorem rowClockShifts_actual_digit {P : Finset ℕ} (base u g e d : P → ℤ) (p : P) (i : FourCopies)
    (hpos : 0 ≤ copyClock (base p) (u p) (g p) (e p) (d p) i) :
    primeClockDigit P (clockCopyEvent (fun q => copyClock (base q) (u q) (g q) (e q) (d q) i) (p, 0)) =
      (((p : ℕ) : ℝ), (rowClockShifts base u g e d p).digit (fun t => smoothLogCount P t) i) := by
  refine Prod.ext ?_ ?_
  · rfl
  · simpa [rowClockShifts, ClockShifts.digit] using
      clockCopyDigit_packet_time base u g e d i (p, 0) (by simpa only [add_zero] using hpos)

theorem actual_pair_focal_steps {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (p q : P)
    (base u g e d : P → ℤ) (reference : FourCopies → ℝ) {left right : ℝ} (horder : left ≤ right)
    (hpos : ∀ i p, 0 < copyClock (base p) (u p) (g p) (e p) (d p) i)
    (hmem : ∀ i a, clockCopyOffset (fun j => copyClock (base j) (u j) (g j) (e j) (d j) i)
      (reference i) a ∈ Set.Ico left right ↔ a = (p, 0) ∨ a = (q, 0))
    (hforward : ∀ i, let center := fun j => copyClock (base j) (u j) (g j) (e j) (d j) i
      if i.1 = false ∧ i.2.1 = false then
        clockCopyOffset center (reference i) (q, 0) < clockCopyOffset center (reference i) (p, 0)
      else clockCopyOffset center (reference i) (p, 0) < clockCopyOffset center (reference i) (q, 0)) :
    ∀ i, PrefixClockSteps (P : Set ℕ) (smoothLogCount P (reference i + left))
      (pairCentralWord (p : ℕ) (q : ℕ) ((rowClockShifts base u g e d p).digit (fun t => smoothLogCount P t) i)
        ((rowClockShifts base u g e d q).digit (fun t => smoothLogCount P t) i) i)
      (smoothLogCount P (reference i + right)) := by
  intro i
  have hstep : PrefixClockSteps (P : Set ℕ) (smoothLogCount P (reference i + left))
      (clockWordAtCutoffs P (reference i) left right) (smoothLogCount P (reference i + right)) :=
    actualClockWord_between_steps hP p.property (smoothLogCount_mono P (add_le_add_right horder _))
  have hd (a : P) := rowClockShifts_actual_digit base u g e d a i (hpos i a).le
  have hi := hforward i
  by_cases h : i.1 = false ∧ i.2.1 = false
  · rw [clockWordAtCutoffs_eq_pair hP q p _ _ _ _ horder (fun a => (hmem i a).trans or_comm)
      (hpos i q) (hpos i p) (by simpa only [ite_eq_left h] using hi), hd q, hd p] at hstep
    simpa only [pairCentralWord, ite_eq_left h] using hstep
  · rw [clockWordAtCutoffs_eq_pair hP p q _ _ _ _ horder (hmem i)
      (hpos i p) (hpos i q) (by simpa only [ite_eq_right h] using hi), hd p, hd q] at hstep
    simpa only [pairCentralWord, ite_eq_right h] using hstep

theorem actual_triple_focal_steps {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (p q r : P)
    (base u g e d : P → ℤ) (reference : FourCopies → ℝ) {left right : ℝ} (horder : left ≤ right)
    (hpos : ∀ i p, 0 < copyClock (base p) (u p) (g p) (e p) (d p) i)
    (hmem : ∀ i a, clockCopyOffset (fun j => copyClock (base j) (u j) (g j) (e j) (d j) i)
      (reference i) a ∈ Set.Ico left right ↔ a = (p, 0) ∨ a = (r, 0) ∨ a = (q, 0))
    (hforward : ∀ i, let off := clockCopyOffset (fun j => copyClock (base j) (u j) (g j) (e j) (d j) i) (reference i)
      if i.1 = false ∧ i.2.1 = false then off (q, 0) < off (r, 0) ∧ off (r, 0) < off (p, 0)
      else off (p, 0) < off (r, 0) ∧ off (r, 0) < off (q, 0)) :
    ∀ i, PrefixClockSteps (P : Set ℕ) (smoothLogCount P (reference i + left))
      (tripleCentralWord (p : ℕ) (q : ℕ) (r : ℕ) ((rowClockShifts base u g e d p).digit (fun t => smoothLogCount P t) i)
        ((rowClockShifts base u g e d q).digit (fun t => smoothLogCount P t) i)
        ((rowClockShifts base u g e d r).digit (fun t => smoothLogCount P t) i) i)
      (smoothLogCount P (reference i + right)) := by
  intro i
  have hstep : PrefixClockSteps (P : Set ℕ) (smoothLogCount P (reference i + left))
      (clockWordAtCutoffs P (reference i) left right) (smoothLogCount P (reference i + right)) :=
    actualClockWord_between_steps hP p.property (smoothLogCount_mono P (add_le_add_right horder _))
  have hd (a : P) := rowClockShifts_actual_digit base u g e d a i (hpos i a).le
  have hi := hforward i
  by_cases h : i.1 = false ∧ i.2.1 = false
  · change (if _ then _ else _) at hi
    rw [ite_eq_left h] at hi
    have hm (a : P × ℤ) := (hmem i a).trans
      (by tauto : (a = (p, 0) ∨ a = (r, 0) ∨ a = (q, 0)) ↔ (a = (q, 0) ∨ a = (r, 0) ∨ a = (p, 0)))
    rw [clockWordAtCutoffs_eq_ordered_triple hP q p r _ _ _ _ horder hm
      (hpos i q) (hpos i p) (hpos i r) hi.1 hi.2, hd q, hd r, hd p] at hstep
    simpa only [tripleCentralWord, ite_eq_left h] using hstep
  · change (if _ then _ else _) at hi
    rw [ite_eq_right h] at hi
    rw [clockWordAtCutoffs_eq_ordered_triple hP p q r _ _ _ _ horder (hmem i)
      (hpos i p) (hpos i q) (hpos i r) hi.1 hi.2, hd p, hd r, hd q] at hstep
    simpa only [tripleCentralWord, ite_eq_right h] using hstep

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleContraction. -/
section




/-! Uniform contraction for the sixteen actual copies on a logarithmic buffer. -/

namespace Erdos269Proof.DependentTriple

open Filter

theorem sum_abs_copyWeight : (∑ i : FourCopies, |(copyWeight i : ℝ)|) = 16 := by
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, copyWeight, copySign]

theorem eventually_exact_packet_buffer_contract {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime)
    (hcard : 2 ≤ P.card) {p : ℕ} (hpP : p ∈ P) (b : ℤ) {B D K : ℝ}
    (hK : 0 < K) (hB : (P.card : ℝ) + 1 < (P.card : ℝ) * B) :
    ∀ᶠ Y : ℝ in atTop, ∀ start finish : FourCopies → ℝ,
      (∀ i, 0 < start i) → (∀ i, 0 < finish i) → (∀ i, finish i ≤ K * Y) →
      (∀ i, B * Real.log Y - D ≤ finish i - start i) →
      ∀ word : List (ℝ × (FourCopies → ℝ)),
        (∀ i, PrefixClockSteps (P : Set ℕ) (smoothLogCount P (start i))
          (word.map fun e => (e.1, e.2 i)) (smoothLogCount P (finish i))) →
        |(b : ℝ) * (∑ i, (copyWeight i : ℝ) * prefixState (P : Set ℕ) (smoothLogCount P (finish i)))| <
          |(word.map Prod.fst).prod| := by
  obtain ⟨C, hC, hgrowth⟩ := prefixState_strict_cutoff_growth hP hcard
  let M := |(b : ℝ)| * (16 * C) * (1 + K)^P.card
  filter_upwards [eventually_forcing_buffer_multiplier_power hP hpP (D := D) hB,
    eventually_ge_atTop (1 : ℝ), eventually_gt_atTop M] with Y hmul hY hlarge
  intro start finish hs ht htime hgap word hword
  let i₀ : FourCopies := (false, false, false, false)
  have hprod : Y ^ (P.card + 1) ≤ (word.map Prod.fst).prod := by
    have h := hmul (start i₀) (finish i₀) (hs i₀) (ht i₀) (hgap i₀) _ (hword i₀)
    simpa only [List.map_map, Function.comp_def] using h
  have hstate := forcing_copy_state_bound copyWeight finish hC.le hgrowth
    (fun i => ⟨(ht i).le, htime i⟩)
  rw [sum_abs_copyWeight] at hstate
  have hineq : (1 + K * Y)^P.card ≤ (1 + K)^P.card * Y^P.card := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    linarith [hY]
  have hfinal : |(b : ℝ) * (∑ i, (copyWeight i : ℝ) *
      prefixState (P : Set ℕ) (smoothLogCount P (finish i)))| ≤ M * Y^P.card := by
    rw [abs_mul]
    change |(b : ℝ)| * |forcingCopySum copyWeight (fun i =>
      prefixState (P : Set ℕ) (smoothLogCount P (finish i)))| ≤ _
    calc
      _ ≤ |(b : ℝ)| * ((16 * C) * (1 + K * Y)^P.card) :=
        mul_le_mul_of_nonneg_left hstate (abs_nonneg _)
      _ ≤ |(b : ℝ)| * ((16 * C) * ((1 + K)^P.card * Y^P.card)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hineq (by positivity)) (abs_nonneg _)
      _ = _ := by dsimp [M]; ring
  exact hfinal.trans_lt ((mul_lt_mul_of_pos_right hlarge (pow_pos (zero_lt_one.trans_le hY) _)).trans_le
    (by rw [← pow_succ']; exact hprod.trans (le_abs_self _)))

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleMatchedBuffers. -/
section



/-! Building the exact rational-state buffers from their clock labels. -/

namespace Erdos269Proof.DependentTriple

open Filter

theorem eventually_exact_packet_buffers {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime) (hcard : 2 ≤ P.card) {p : ℕ} (hpP : p ∈ P)
    (b : ℤ) {B D K : ℝ} (hK : 0 < K) (hB : (P.card : ℝ) + 1 < (P.card : ℝ) * B) :
    ∀ᶠ Y : ℝ in atTop, ∀ base u g e d : P → ℤ, ∀ reference : FourCopies → ℝ,
      ∀ left pre post right : ℝ, left ≤ pre → post ≤ right →
      (∀ i, 0 < reference i + left) → (∀ i, 0 < reference i + pre) →
      (∀ i, 0 < reference i + post) → (∀ i, 0 < reference i + right) →
      (∀ i, reference i + pre ≤ K * Y) → (∀ i, reference i + right ≤ K * Y) →
      B * Real.log Y - D ≤ pre - left → B * Real.log Y - D ≤ right - post →
      ∀ leftLabels rightLabels : List (P × ℤ),
      (∀ a ∈ leftLabels ++ rightLabels, ∀ i,
        0 ≤ copyClock (base a.1) (u a.1) (g a.1) (e a.1) (d a.1) i + a.2) →
      (∀ i, clockWordAtCutoffs P (reference i) left pre = leftLabels.map (fun a => primeClockDigit P
        (clockCopyEvent (fun q => copyClock (base q) (u q) (g q) (e q) (d q) i) a))) →
      (∀ i, clockWordAtCutoffs P (reference i) post right = rightLabels.map (fun a => primeClockDigit P
        (clockCopyEvent (fun q => copyClock (base q) (u q) (g q) (e q) (d q) i) a))) →
      (∀ a ∈ leftLabels ++ rightLabels, let l := Real.log (a.1 : ℕ)
        delta ((u a.1 : ℝ) * l) (delta ((g a.1 : ℝ) * l)
          (delta ((e a.1 : ℝ) * l) (delta ((d a.1 : ℝ) * l) (count P))))
          (((base a.1 + a.2 : ℤ) : ℝ) * l) = 0) →
      ∃ buffers : ExactPacketBuffers P b,
        buffers.precentral = (fun i => smoothLogCount P (reference i + pre)) ∧
        buffers.postcentral = (fun i => smoothLogCount P (reference i + post)) := by
  filter_upwards [eventually_exact_packet_buffer_contract hP hcard hpP b (D := D) hK hB] with Y hcontract
  intro base u g e d reference left pre post right hleft hright hl hp hpost hr hpreR hrightR hlengthL hlengthR
    leftLabels rightLabels hpos hwordL hwordR hdigit
  obtain ⟨wl, _, hzl, hsl⟩ := matched_clock_packet_word_zero hP hpP base u g e d reference hleft
    leftLabels (fun a ha => hpos a (List.mem_append.mpr (Or.inl ha))) hwordL
    (fun a ha => hdigit a (List.mem_append.mpr (Or.inl ha)))
  obtain ⟨wr, _, hzr, hsr⟩ := matched_clock_packet_word_zero hP hpP base u g e d reference hright
    rightLabels (fun a ha => hpos a (List.mem_append.mpr (Or.inr ha))) hwordR
    (fun a ha => hdigit a (List.mem_append.mpr (Or.inr ha)))
  have hlc := hcontract (fun i => reference i + left) (fun i => reference i + pre) hl hp hpreR
    (fun _ => by linarith only [hlengthL]) wl hsl
  have hrc := hcontract (fun i => reference i + post) (fun i => reference i + right) hpost hr hrightR
    (fun _ => by linarith only [hlengthR]) wr hsr
  exact ⟨⟨_, _, _, _, wl, wr, hsl, hsr, hzl, hzr, hlc, hrc⟩, rfl, rfl⟩

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleFocalAssembly. -/
section





/-! The common roster suffices for the zero-digit selection and exact initial segment contraction. -/

namespace Erdos269Proof.DependentTriple

open Filter

theorem exists_focal_clock_buffers_of_centers {P : Finset ℕ} {I : Type*}
    (hP : ∀ p ∈ P, p.Prime) (p : P) {c κ ε A middle ℓ phase : ℝ} {H D : ℕ}
    (hsep : PrimeLogSeparation (fun k : P => (k : ℕ)) c κ) (hD : 0 < D)
    (hε : 0 ≤ ε) (hmiddle : ε < middle)
    (hmargin : middle + ε < bareClockGap c κ (D * H + 1) / (D : ℝ))
    (hA : middle ≤ A) (hsmall : 2 * ε < 1 / (((clockOffsetRoster P H).card : ℝ) + 1))
    (hℓ : 0 < ℓ) (hperiod : ∀ p : P, ℓ ≤ Real.log (p : ℕ))
    (hspan : A + 1 + ε + phase ≤ (H : ℝ) * ℓ)
    (offset : P → ℤ) (hp : offset p = 0)
    (hcap : ∀ p, |offset p| ≤ (1 : ℤ)) (hcapD : ∀ p, |offset p| < (D : ℤ))
    (hoffset : ∀ p, |((offset p : ℝ) / (D : ℝ)) * Real.log (p : ℕ)| ≤ phase)
    (reference : I → ℝ) (center : I → P → ℤ) (hc : ∀ i p, (H : ℤ) < center i p)
    (hphase : ∀ i p, |(center i p : ℝ) * Real.log (p : ℕ) - reference i -
      ((offset p : ℝ) / (D : ℝ)) * Real.log (p : ℕ)| ≤ ε) :
    Nonempty (FocalClockBuffers P reference center offset H A middle) := by
  apply exists_focal_clock_buffers hP p hsep hD hε hmiddle hmargin hA hsmall offset hp hcap hcapD reference center hc
  · intro i a
    rw [rationalClockOffset_eq hD, ← sub_sub, clockCopyOffset_sub_bare]
    exact hphase i a.1
  · intro i a ha
    apply clockCopyOffset_in_roster hℓ hperiod (by linarith only [hspan]) (a := a) (ε := ε + phase) ?_ ha
    intro q
    let x := (center i q : ℝ) * Real.log (q : ℕ) - reference i
    let v := ((offset q : ℝ) / (D : ℝ)) * Real.log (q : ℕ)
    have htri : |x| ≤ |x-v| + |v| := by simpa only [sub_zero] using abs_sub_le x v (0 : ℝ)
    exact htri.trans (add_le_add (hphase i q) (hoffset q))

theorem eventually_focal_packet_buffers {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime) (hcard : 2 ≤ P.card) (p : P)
    (b : ℤ) {B D K : ℝ} (hK : 0 < K) (hB : (P.card : ℝ) + 1 < (P.card : ℝ) * B) :
    ∀ᶠ Y : ℝ in atTop, ∀ base u g e d offset : P → ℤ, ∀ reference : FourCopies → ℝ,
      ∀ {H : ℕ} {A middle : ℝ}, 0 ≤ middle → middle ≤ A → B * Real.log Y - D ≤ A - middle →
      (∀ i, A + 1 < reference i ∧ reference i + A + 1 ≤ K * Y) →
      (∀ i p, (H : ℤ) < copyClock (base p) (u p) (g p) (e p) (d p) i) →
      FocalClockBuffers P reference (fun i p => copyClock (base p) (u p) (g p) (e p) (d p) i) offset H A middle →
      (∀ a ∈ clockOffsetRoster P H, let l := Real.log (a.1 : ℕ)
        delta ((u a.1 : ℝ) * l) (delta ((g a.1 : ℝ) * l)
          (delta ((e a.1 : ℝ) * l) (delta ((d a.1 : ℝ) * l) (count P))))
          (((base a.1 + a.2 : ℤ) : ℝ) * l) = 0) →
      ∃ buffers : ExactPacketBuffers P b,
        buffers.precentral = (fun i => smoothLogCount P (reference i + (-middle))) ∧
        buffers.postcentral = (fun i => smoothLogCount P (reference i + middle)) := by
  filter_upwards [eventually_exact_packet_buffers hP hcard p.property b (D := D) hK hB] with Y hY
  intro base u g e d offset reference H A middle hm hA hlength href hpos geometry hdigit
  have hleft := geometry.leftRange
  have hright := geometry.rightRange
  have hl : geometry.left ≤ -middle := by linarith only [hA, hleft.2]
  have hr : middle ≤ geometry.right := hA.trans hright.1
  apply hY base u g e d reference geometry.left (-middle) middle geometry.right hl hr
    (fun i => by linarith only [(href i).1, hleft.1])
    (fun i => by linarith only [(href i).1, hA])
    (fun i => by linarith only [(href i).1, hA, hm])
    (fun i => by linarith only [(href i).1, hA, hm, hright.1])
    (fun i => by linarith only [(href i).2, hA, hm])
    (fun i => by linarith only [(href i).2, hright.2])
    (by linarith only [hlength, hleft.2])
    (by linarith only [hlength, hright.1])
    geometry.leftLabels geometry.rightLabels
    (fun a ha i => (clockCopyExponent_pos_of_mem (hpos i) (geometry.labelsInRoster a ha)).le)
    geometry.leftActual geometry.rightActual
    (fun a ha => hdigit a (geometry.labelsInRoster a ha))

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleFocalSelection. -/
section


/-! A single surviving base supplies all digits in the dependent-triple comparison. -/

namespace Erdos269Proof.DependentTriple

open Filter

noncomputable def focalRowTime {P : Finset ℕ} (base u g e d : P → ℤ) (i : FourCopies) (p : P) : ℝ :=
  (copyClock (base p) (u p) (g p) (e p) (d p) i : ℝ) * Real.log (p : ℕ)

inductive FocalComparison {P : Finset ℕ} (base u g e d offset : P → ℤ) : Prop
  | pair (p q : P)
      (hrows : ∀ j, offset j = 0 ↔ j = p ∨ j = q)
      (horder : ∀ i, if i.1 = false ∧ i.2.1 = false then
        focalRowTime base u g e d i q < focalRowTime base u g e d i p
        else focalRowTime base u g e d i p < focalRowTime base u g e d i q)
      (hcorrection : (rowClockShifts base u g e d p).groupedDifference (fun t => smoothLogCount P t) ≠
        (rowClockShifts base u g e d q).groupedDifference (fun t => smoothLogCount P t))
  | triple (p q r : P)
      (hrows : ∀ j, offset j = 0 ↔ j = p ∨ j = r ∨ j = q)
      (horder : ∀ i, let t := focalRowTime base u g e d i
        if i.1 = false ∧ i.2.1 = false then t q < t r ∧ t r < t p else t p < t r ∧ t r < t q)
      (hcorrection : let f := fun t => (smoothLogCount P t : ℝ)
        let x := (rowClockShifts base u g e d p).groupedDifference f
        let y := (rowClockShifts base u g e d q).groupedDifference f
        let z := (rowClockShifts base u g e d r).groupedDifference f
        let pR := ((p : ℕ) : ℝ)
        let qR := ((q : ℕ) : ℝ)
        let rR := ((r : ℕ) : ℝ)
        (pR - 1) * (qR * rR - 1) * (x - z) - (qR - 1) * (pR * rR - 1) * (y - z) ≠ 0)

theorem FocalComparison.contradiction {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {a b : ℤ}
    (hb : b ≠ 0) (hseries : (b : ℝ) * Erdos269.series (P : Set ℕ) = a)
    {base u g e d offset : P → ℤ} (hcomparison : FocalComparison base u g e d offset)
    {reference : FourCopies → ℝ} {H : ℕ} {A middle : ℝ} (hm : 0 ≤ middle)
    (geometry : FocalClockBuffers P reference (fun i p => copyClock (base p) (u p) (g p) (e p) (d p) i)
      offset H A middle)
    (hpos : ∀ i p, 0 < copyClock (base p) (u p) (g p) (e p) (d p) i)
    (buffers : ExactPacketBuffers P b)
    (hpre : buffers.precentral = (fun i => smoothLogCount P (reference i + (-middle))))
    (hpost : buffers.postcentral = (fun i => smoothLogCount P (reference i + middle)))
    (hzero : ∀ p, (rowClockShifts base u g e d p).fullDifference (fun t => smoothLogCount P t) = 0) : False := by
  have hcut : -middle ≤ middle := by linarith only [hm]
  have hoff (i : FourCopies) (j : P) :
      clockCopyOffset (fun p => copyClock (base p) (u p) (g p) (e p) (d p) i) (reference i) (j, 0) =
        focalRowTime base u g e d i j - reference i := by
    simp only [clockCopyOffset, focalRowTime, add_zero]
  have hlabel (x : P × ℤ) (p : P) : x.2 = 0 ∧ x.1 = p ↔ x = (p, 0) := by
    constructor
    · rintro ⟨h₂, h₁⟩
      exact Prod.ext h₁ h₂
    · rintro rfl
      exact ⟨rfl, rfl⟩
  rcases hcomparison with ⟨p, q, hrows, horder, hc⟩ | ⟨p, q, r, hrows, horder, hc⟩
  · apply buffers.pair_contradiction (p := p) (q := q) (hP p p.property) (hP q q.property) hb hseries
      (rowClockShifts base u g e d p) (rowClockShifts base u g e d q)
      ?_ (hzero p) (hzero q) hc
    rw [hpre, hpost]
    apply actual_pair_focal_steps hP p q base u g e d reference hcut hpos
    · intro i x
      rw [geometry.centerActual, hrows, and_or_left, hlabel, hlabel]
    · intro i
      simp only [hoff, sub_lt_sub_iff_right]
      exact horder i
  · apply buffers.triple_contradiction (p := p) (q := q) (r := r) (hP p p.property) hb hseries
      (rowClockShifts base u g e d p) (rowClockShifts base u g e d q) (rowClockShifts base u g e d r)
      ?_ (hzero p) (hzero q) (hzero r) hc
    rw [hpre, hpost]
    apply actual_triple_focal_steps hP p q r base u g e d reference hcut hpos
    · intro i x
      rw [geometry.centerActual, hrows, and_or_left, and_or_left, hlabel, hlabel, hlabel]
    · intro i
      simp only [hoff, sub_lt_sub_iff_right]
      exact horder i

theorem eventually_focal_selection_contradiction {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime) (hcard : 2 ≤ P.card) (p : P) {a b : ℤ}
    (hb : b ≠ 0) (hseries : (b : ℝ) * Erdos269.series (P : Set ℕ) = a)
    {B D K : ℝ} (hK : 0 < K) (hB : (P.card : ℝ) + 1 < (P.card : ℝ) * B) :
    ∀ᶠ Y : ℝ in atTop, ∀ {H : ℕ} {A middle l₀ δ : ℝ}, 0 ≤ middle → middle ≤ A →
      B * Real.log Y - D ≤ A - middle → 0 < l₀ →
      ∀ (F polynomialBad : Finset ℤ) (center : ℤ → P → ℤ) (u g e d offset : P → ℤ) (bad : P → Finset ℤ),
      (∀ n ∈ F, ∀ p : P, |(n : ℝ) * l₀ - (center n p : ℝ) * Real.log (p : ℕ)| ≤ δ) →
      (∀ n ∈ F, ∀ x ∈ clockOffsetRoster P H, ∀ s ∈ shortTelescopePositions (u x.1),
        let l := Real.log (x.1 : ℕ)
        let j := center n x.1 + x.2 + s
        delta ((g x.1 : ℝ) * l) (delta ((e x.1 : ℝ) * l)
          (delta ((d x.1 : ℝ) * l) (count (P.erase (x.1 : ℕ))))) ((j : ℝ) * l) ≠ 0 → j ∈ bad x.1) →
      polynomialBad.card + (∑ x ∈ clockOffsetRoster P H,
        (u x.1).natAbs * ((bad x.1).card * (⌈2 * δ / l₀⌉₊ + 1))) < F.card →
      (∀ n ∈ F, n ∉ polynomialBad → ∃ reference : FourCopies → ℝ,
        (∀ i, A + 1 < reference i ∧ reference i + A + 1 ≤ K * Y) ∧
        (∀ i p, (H : ℤ) < copyClock (center n p) (u p) (g p) (e p) (d p) i) ∧
        Nonempty (FocalClockBuffers P reference
          (fun i p => copyClock (center n p) (u p) (g p) (e p) (d p) i) offset H A middle) ∧
        FocalComparison (center n) u g e d offset) → False := by
  filter_upwards [eventually_focal_packet_buffers hP hcard p b (D := D) hK hB] with Y hY
  intro H A middle l₀ δ hm hA hlength hl₀ F polynomialBad center u g e d offset bad hphase hbad hsize hcomparison
  obtain ⟨n, hnF, hnBad, hzero⟩ := exists_zero_digit_base hP F polynomialBad (clockOffsetRoster P H)
    center u g e d bad hl₀ hphase hbad hsize
  obtain ⟨reference, href, hpos, ⟨geometry⟩, hcomp⟩ := hcomparison n hnF hnBad
  obtain ⟨buffers, hpre, hpost⟩ := hY (center n) u g e d offset reference hm hA hlength href hpos geometry hzero
  apply hcomp.contradiction hP hb hseries hm geometry (fun i p => lt_of_le_of_lt (by positivity) (hpos i p)) buffers hpre hpost
  intro p
  apply rowClockShifts_digit_zero
  simpa only [add_zero] using hzero (p, 0) (by simp [mem_clockOffsetRoster])

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleFocalEndgame. -/
section



/-! One finite comparison uses the surviving progression index and all of its actual labels. -/

namespace Erdos269Proof.DependentTriple

open Filter

theorem eventually_indexed_focal_contradiction {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime) (hcard : 2 ≤ P.card) (p : P) {a b : ℤ}
    (hb : b ≠ 0) (hseries : (b : ℝ) * Erdos269.series (P : Set ℕ) = a)
    {B D K : ℝ} (hK : 0 < K) (hB : (P.card : ℝ) + 1 < (P.card : ℝ) * B)
    {J U₀ L₀ ν η A₀ C E : ℝ} (hJ : 0 < J) (hU₀ : 0 ≤ U₀) (hν : 0 < ν) (hη : 0 < η)
    (hA₀ : 0 ≤ A₀) (hC : 0 < C) {l₀ δ : ℝ} (hl₀ : 0 < l₀) :
    ∀ᶠ N : ℝ in atTop, ∀ {H : ℕ} {A middle : ℝ}, H ≤ ⌈J*Real.log N⌉₊ →
      0 ≤ middle → middle ≤ A → B * Real.log N - D ≤ A - middle →
      ∀ (D₀ n₀ : ℤ) (hD₀ : D₀ ≠ 0) (F polynomialBad : Finset ℕ)
      (center : ℕ → P → ℤ) (u g e d offset : P → ℤ) (bad : P → Finset ℤ),
      C*N/(Real.log N)^E ≤ F.card → (polynomialBad.card : ℝ) ≤ A₀*N^(1-η) →
      (∀ p, ((u p).natAbs : ℝ) ≤ U₀*(Real.log N)^L₀) → (∀ p, ((bad p).card : ℝ) ≤ 8*N^(1-ν)) →
      (∀ j ∈ F, ∀ p : P,
        |(residueReferenceIndex D₀ n₀ hD₀ j : ℝ)*l₀ - (center j p : ℝ)*Real.log (p : ℕ)| ≤ δ) →
      (∀ j ∈ F, ∀ x ∈ clockOffsetRoster P H, ∀ s ∈ shortTelescopePositions (u x.1),
        let l := Real.log (x.1 : ℕ)
        let k := center j x.1 + x.2 + s
        delta ((g x.1 : ℝ)*l) (delta ((e x.1 : ℝ)*l) (delta ((d x.1 : ℝ)*l)
          (count (P.erase (x.1 : ℕ))))) ((k : ℝ)*l) ≠ 0 → k ∈ bad x.1) →
      (∀ j ∈ F, j ∉ polynomialBad → ∃ reference : FourCopies → ℝ,
        (∀ i, A + 1 < reference i ∧ reference i + A + 1 ≤ K*N) ∧
        (∀ i p, (H : ℤ) < copyClock (center j p) (u p) (g p) (e p) (d p) i) ∧
        Nonempty (FocalClockBuffers P reference
          (fun i p => copyClock (center j p) (u p) (g p) (e p) (d p) i) offset H A middle) ∧
        FocalComparison (center j) u g e d offset) → False := by
  let U := ⌈2*δ/l₀⌉₊ + 1
  have hbudget := eventually_focal_roster_budget P hJ hU₀ hν hη hA₀ hC U (L₀ := L₀) (E := E)
  have hselection := eventually_focal_selection_contradiction hP hcard p hb hseries (D := D) hK hB
  filter_upwards [hbudget, hselection] with N hbudget hselection
  intro H A middle hH hm hA hlength D₀ n₀ hD₀ F polynomialBad center u g e d offset bad
    hpop hpoly hu hbad hphase hexceptions hcomparison
  let index := residueReferenceIndex D₀ n₀ hD₀
  let actualF := F.map index
  let actualBad := polynomialBad.map index
  obtain ⟨actualCenter, hcenter⟩ := exists_integer_candidate_centers D₀ n₀ hD₀ center
  have hpop' : C*N/(Real.log N)^E ≤ (actualF.card : ℝ) := by simpa [actualF] using hpop
  have hpoly' : (actualBad.card : ℝ) ≤ A₀*N^(1-η) := by simpa [actualBad] using hpoly
  have hsize := hbudget actualF actualBad u bad hpop' hpoly' hu hbad hH
  refine hselection hm hA hlength hl₀ actualF actualBad actualCenter u g e d offset bad ?_ ?_ hsize ?_
  · intro n hn q
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hn
    rw [hcenter j]
    exact hphase j hj q
  · intro n hn x hx s hs
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hn
    rw [hcenter j]
    exact hexceptions j hj x hx s hs
  · intro n hn hnot
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hn
    rw [hcenter j]
    exact hcomparison j hj (fun h => hnot (Finset.mem_map.mpr ⟨j, h, rfl⟩))

theorem not_eventually_false_on_convergents {α : ℝ} (hα : Irrational α)
    (h : ∀ᶠ N : ℝ in atTop, ∀ s : ConvergentScale α, (s.denominator : ℝ) = N → False) : False := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  obtain ⟨s, hs⟩ := exists_convergentScale hα ⌈N⌉₊
  have hs' : (⌈N⌉₊ : ℝ) ≤ s.denominator := by exact_mod_cast hs.le
  exact hN (s.denominator : ℝ) ((Nat.le_ceil N).trans hs') s rfl

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleFocalGeometry. -/
section



/-! The reciprocal relation gives actual matched clock buffers in both central cases. -/

namespace Erdos269Proof.DependentTriple

open scoped Classical

theorem focal_copy_time_windows {P : Finset ℕ} (p : P) (base u g e d : P → ℤ)
    {low high K L δ A T N : ℝ} {H : ℕ} (hN : 0 < N) (hK : 0 ≤ K)
    (hperiod : ∀ p : P, 0 < Real.log (p : ℕ) ∧ Real.log (p : ℕ) ≤ L)
    (hbase : low*N ≤ T ∧ T ≤ high*N)
    (hphase : ∀ q : P, |(base q : ℝ)*Real.log (q : ℕ) - T| ≤ δ)
    (hshift : ∀ q : P, let l := Real.log (q : ℕ)
      |(u q : ℝ)*l| ≤ K*N ∧ |(g q : ℝ)*l| ≤ K*N ∧ |(e q : ℝ)*l| ≤ K*N ∧ |(d q : ℝ)*l| ≤ K*N)
    (hlow : 4*K+1 < low) (hA : A+1+δ ≤ N) (hH : (H : ℝ)*L+δ ≤ N) :
    let reference := fun i : FourCopies =>
      (copyClock (base p) (u p) (g p) (e p) (d p) i : ℝ)*Real.log (p : ℕ)
    (∀ i, A+1 < reference i ∧ reference i+A+1 ≤ (high+4*K+1)*N) ∧
    (∀ i q, (H : ℤ) < copyClock (base q) (u q) (g q) (e q) (d q) i) ∧
    ∀ q, let x := (base q : ℝ)*Real.log (q : ℕ)
      let r := (d q : ℝ)*Real.log (q : ℕ)
      let s := (e q : ℝ)*Real.log (q : ℕ)
      x ∈ Set.Icc 0 ((high+4*K+1)*N) ∧ x+r ∈ Set.Icc 0 ((high+4*K+1)*N) ∧
      x+s ∈ Set.Icc 0 ((high+4*K+1)*N) ∧ x+r+s ∈ Set.Icc 0 ((high+4*K+1)*N) := by
  intro reference
  have hlowN := mul_lt_mul_of_pos_right hlow hN
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hphase p)
  have hδN : δ ≤ N := by
    have hHpos : 0 ≤ (H : ℝ)*L := mul_nonneg (Nat.cast_nonneg _) (((hperiod p).1.le).trans (hperiod p).2)
    linarith only [hH, hHpos]
  have hKN : 0 ≤ K*N := by positivity
  have htimes (q : P) (i : FourCopies) :
      low*N - δ - 4*K*N ≤ (copyClock (base q) (u q) (g q) (e q) (d q) i : ℝ)*Real.log (q : ℕ) ∧
      (copyClock (base q) (u q) (g q) (e q) (d q) i : ℝ)*Real.log (q : ℕ) ≤ high*N + δ + 4*K*N := by
    let l := Real.log (q : ℕ)
    rw [copyClock_time]
    have h := packetTime_phase_bound ((base q : ℝ)*l) ((u q : ℝ)*l) ((g q : ℝ)*l)
      ((e q : ℝ)*l) ((d q : ℝ)*l) T i
    have hsh := hshift q
    have hb : |(base q : ℝ)*l-T| + |(u q : ℝ)*l| + |(g q : ℝ)*l| + |(e q : ℝ)*l| + |(d q : ℝ)*l| ≤
        δ+4*K*N := by linarith only [hphase q, hsh.1, hsh.2.1, hsh.2.2.1, hsh.2.2.2]
    have hcap := abs_le.mp (h.trans hb)
    exact ⟨by linarith only [hbase.1, hcap.1], by linarith only [hbase.2, hcap.2]⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have h := htimes p i
    change _ ≤ reference i ∧ reference i ≤ _ at h
    exact ⟨by linarith only [h.1, hA, hlowN], by linarith only [h.2, hA]⟩
  · intro i q
    by_contra! hc
    have hcR : (copyClock (base q) (u q) (g q) (e q) (d q) i : ℝ) ≤ H := by exact_mod_cast hc
    have hp := mul_le_mul_of_nonneg_right hcR (hperiod q).1.le
    have hmax := mul_le_mul_of_nonneg_left (hperiod q).2 (Nat.cast_nonneg H : (0 : ℝ) ≤ H)
    linarith only [hp, hmax, (htimes q i).1, hH, hlowN]
  · intro q
    let l := Real.log (q : ℕ)
    let x := (base q : ℝ)*l
    let r := (d q : ℝ)*l
    let s := (e q : ℝ)*l
    have hx := abs_le.mp (hphase q)
    have hr := abs_le.mp (hshift q).2.2.2
    have hs := abs_le.mp (hshift q).2.2.1
    change x ∈ _ ∧ x+r ∈ _ ∧ x+s ∈ _ ∧ x+r+s ∈ _
    exact ⟨⟨by linarith only [hbase.1,hx.1,hδN,hKN,hlowN], by linarith only [hbase.2,hx.2,hδN,hKN]⟩,
      ⟨by linarith only [hbase.1,hx.1,hr.1,hδN,hKN,hlowN], by linarith only [hbase.2,hx.2,hr.2,hδN,hKN]⟩,
      ⟨by linarith only [hbase.1,hx.1,hs.1,hδN,hKN,hlowN], by linarith only [hbase.2,hx.2,hs.2,hδN,hKN]⟩,
      ⟨by linarith only [hbase.1,hx.1,hr.1,hs.1,hδN,hKN,hlowN], by linarith only [hbase.2,hx.2,hr.2,hs.2,hδN,hKN]⟩⟩

theorem focal_buffers_of_reciprocal_clocks {P : Finset ℕ}
    (hP : ∀ j ∈ P, j.Prime) (p q r : P) (hpr : p ≠ r) (hqr : q ≠ r)
    (hrows : ∀ j : P, j = p ∨ j = q ∨ j = r)
    (base u g e d : P → ℤ) {a b D v : ℤ} (hD : 0 < D) (hv : |v| ≤ 1) (hvD : |v| < D)
    (hrel : (a : ℝ)/Real.log (p : ℕ) + (b : ℝ)/Real.log (q : ℕ) +
      (D : ℝ)/Real.log (r : ℕ) = 0)
    (hbase : a*base p + b*base q + D*base r = -v)
    (hu : a*u p + b*u q + D*u r = 0) (hg : a*g p + b*g q + D*g r = 0)
    (he : a*e p + b*e q + D*e r = 0) (hd : a*d p + b*d q + D*d r = 0)
    {c κ ε A middle ℓ phase : ℝ} {H : ℕ}
    (hsep : PrimeLogSeparation (fun k : P => (k : ℕ)) c κ)
    (hε : 0 ≤ ε) (hmiddle : ε < middle)
    (hmargin : middle + ε < bareClockGap c κ (D.toNat * H + 1) / (D.toNat : ℝ))
    (hA : middle ≤ A) (hsmall : 2 * ε < 1 / (((clockOffsetRoster P H).card : ℝ) + 1))
    (hℓ : 0 < ℓ) (hperiod : ∀ p : P, ℓ ≤ Real.log (p : ℕ))
    (hspan : A + 1 + ε + phase ≤ (H : ℝ) * ℓ)
    (hoff : |(v : ℝ)/(D : ℝ) * Real.log (r : ℕ)| ≤ phase)
    (hlarge : ∀ i : FourCopies, ∀ j : P, (H : ℤ) < copyClock (base j) (u j) (g j) (e j) (d j) i)
    (hspread : ∀ i : FourCopies,
      let l₁ := Real.log (p : ℕ)
      let l₂ := Real.log (q : ℕ)
      let l₃ := Real.log (r : ℕ)
      let θ := -(a : ℝ)*l₃/((D : ℝ)*l₁)
      let x := (copyClock (base p) (u p) (g p) (e p) (d p) i : ℝ)*l₁
      let y := (copyClock (base q) (u q) (g q) (e q) (d q) i : ℝ)*l₂
      (1 + |1-θ|) * |y-x| ≤ ε) :
    let reference := fun i : FourCopies =>
      (copyClock (base p) (u p) (g p) (e p) (d p) i : ℝ) * Real.log (p : ℕ)
    let center := fun i j => copyClock (base j) (u j) (g j) (e j) (d j) i
    let offset := fun j : P => if j = r then -v else 0
    Nonempty (FocalClockBuffers P reference center offset H A middle) := by
  intro reference center offset
  have hD₀ : 0 < D.toNat := by omega
  have hDZ : (D.toNat : ℤ) = D := Int.natCast_toNat_eq_self.mpr hD.le
  have hDR : (D.toNat : ℝ) = (D : ℝ) := by exact_mod_cast hDZ
  have hphase₀ : 0 ≤ phase := (abs_nonneg _).trans hoff
  have hr₁ : Real.log (p : ℕ) ≠ 0 := (hℓ.trans_le (hperiod p)).ne'
  have hr₂ : Real.log (q : ℕ) ≠ 0 := (hℓ.trans_le (hperiod q)).ne'
  have hr₃ : Real.log (r : ℕ) ≠ 0 := (hℓ.trans_le (hperiod r)).ne'
  have hcap (j : P) : |offset j| ≤ 1 ∧ |offset j| < (D.toNat : ℤ) := by
    rw [hDZ]
    by_cases hj : j = r
    · simpa only [offset, ite_eq_left hj, abs_neg] using And.intro hv hvD
    · simpa only [offset, ite_eq_right hj, abs_zero] using And.intro (by decide : (0 : ℤ) ≤ 1) hD
  have hoff' (j : P) : |((offset j : ℝ)/(D.toNat : ℝ))*Real.log (j : ℕ)| ≤ phase := by
    rw [hDR]
    by_cases hj : j = r
    · subst j
      simpa only [offset, ite_true, Int.cast_neg, neg_div, neg_mul, abs_neg] using hoff
    · simpa only [offset, ite_eq_right hj, Int.cast_zero, zero_div, zero_mul, abs_zero] using hphase₀
  apply exists_focal_clock_buffers_of_centers hP p hsep hD₀ hε hmiddle hmargin hA hsmall
    hℓ hperiod hspan offset (by simp [offset, hpr]) (fun j => (hcap j).1) (fun j => (hcap j).2)
    hoff' reference center hlarge
  intro i j
  have hi := hspread i
  have hi' : |(center i q : ℝ)*Real.log (q : ℕ) - reference i| ≤ ε := by
    change (1 + |1 - (-(a : ℝ)*Real.log (r : ℕ) / ((D : ℝ)*Real.log (p : ℕ)))|) *
      |(center i q : ℝ)*Real.log (q : ℕ) - reference i| ≤ ε at hi
    exact (le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg _))).trans hi
  rcases hrows j with hj | hj | hj
  · subst j
    simpa only [reference, center, offset, ite_eq_right hpr, Int.cast_zero, zero_div, zero_mul, sub_self,
      sub_zero, abs_zero] using hε
  · subst j
    simpa only [offset, ite_eq_right hqr, Int.cast_zero, zero_div, zero_mul, sub_zero] using hi'
  · subst j
    have hindex := copied_reciprocal_relation hbase hu hg he hd i
    have h := reciprocal_clock_center_phase hr₁ hr₂ hr₃ hD.ne' hrel hindex
    change |(center i r : ℝ)*Real.log (r : ℕ) - reference i - (-(v : ℝ)/(D : ℝ))*Real.log (r : ℕ)| =
      |1 - (-(a : ℝ)*Real.log (r : ℕ) / ((D : ℝ)*Real.log (p : ℕ)))| *
      |(center i q : ℝ)*Real.log (q : ℕ) - reference i| at h
    rw [hDR]
    simp only [offset, ite_true, Int.cast_neg]
    rw [h]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)) (abs_nonneg _)).trans hi

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleModelBounds. -/
section


/-! Lower bounds and slope control for the exact grouped cubic model. -/

namespace Erdos269Proof.DependentTriple

theorem grouped_product_close {r s r₀ s₀ A B ε η : ℝ}
    (hr : |r - r₀| ≤ ε) (hs : |s - s₀| ≤ η) (hA : |r₀| ≤ A) (hB : |s| ≤ B) :
    |r * s - r₀ * s₀| ≤ ε * B + A * η := by
  have heq : r * s - r₀ * s₀ = (r - r₀) * s + r₀ * (s - s₀) := by ring
  rw [heq]
  refine (abs_add_le ..).trans ?_
  simp only [abs_mul]
  exact add_le_add (mul_le_mul hr hB (abs_nonneg _) ((abs_nonneg _).trans hr))
    (mul_le_mul hA hs (abs_nonneg _) ((abs_nonneg _).trans hA))

theorem affine_cubic_model_bounds
    {l₁ l₂ c₃ c₂ r₁ r₂ r₃ s₁ s₂ s₃ w₁ w₂ w₃ θ η P ε : ℝ}
    (hl₂ : 0 < l₂) (hc₃ : 0 < c₃) (hP : 0 < P)
    (hweights : w₁ + w₂ + w₃ = 0)
    (h₁ : |r₁ * s₁ - P| ≤ ε) (h₂ : |r₂ * s₂ - P| ≤ ε) (h₃ : |r₃ * s₃ - P| ≤ ε)
    (hstable : (|w₂| + |(1 - θ) * w₃|) * ε ≤ |w₂ + (1 - θ) * w₃| * P / 2)
    (hcoef : w₂ + (1 - θ) * w₃ ≠ 0) :
    let f := fun t : ℝ => c₃ * t^3 + c₂ * t^2
    let Q := |w₂ + (1 - θ) * w₃|
    ∃ scale α' ξ : ℝ, 3 * c₃ * l₂ * Q * P ≤ |scale| ∧
      |α' - l₁ / l₂| ≤ (2 * |l₁ / l₂| * (|w₁| + |w₂| + |w₃|) / Q) * (ε / P) ∧
      ∀ n m : ℝ,
        w₁ * delta r₁ (delta s₁ f) (n * l₁) +
          w₂ * delta r₂ (delta s₂ f) (m * l₂) +
          w₃ * delta r₃ (delta s₃ f) (θ * (n * l₁) + (1 - θ) * (m * l₂) + η) =
        scale * (α' * n - m - ξ) := by
  intro f Q
  let V₁ := w₁ * (r₁ * s₁) + θ * w₃ * (r₃ * s₃)
  let V₂ := w₂ * (r₂ * s₂) + (1 - θ) * w₃ * (r₃ * s₃)
  let A₁ := 6 * c₃ * V₁
  let A₂ := 6 * c₃ * V₂
  let B := w₁ * (r₁ * s₁) * (3 * c₃ * (r₁ + s₁) + 2 * c₂) +
       w₂ * (r₂ * s₂) * (3 * c₃ * (r₂ + s₂) + 2 * c₂) +
       w₃ * (r₃ * s₃) * (3 * c₃ * (r₃ + s₃) + 2 * c₂ + 6 * c₃ * η)
  have hQ : 0 < Q := abs_pos.mpr hcoef
  obtain ⟨hsum, hdiff⟩ := effective_weights_stable hweights h₁ h₂ h₃ (θ := θ)
  have htriangle := abs_sub_le ((w₂ + (1 - θ) * w₃) * P) V₂ 0
  simp only [sub_zero, abs_mul, abs_of_pos hP, abs_sub_comm ((w₂ + (1 - θ) * w₃) * P)] at htriangle
  change Q * P ≤ |V₂ - (w₂ + (1 - θ) * w₃) * P| + |V₂| at htriangle
  have hv₂ : Q * P / 2 ≤ |V₂| := by
    have hv := hdiff.trans hstable
    change |V₂ - (w₂ + (1 - θ) * w₃) * P| ≤ Q * P / 2 at hv
    linarith only [htriangle, hv]
  have hV₂ : 0 < |V₂| := (div_pos (mul_pos hQ hP) (by norm_num : (0 : ℝ) < 2)).trans_le hv₂
  have hA₂ : A₂ ≠ 0 := mul_ne_zero (by positivity : 6 * c₃ ≠ 0) (abs_pos.mp hV₂)
  obtain ⟨scale, α', ξ, hscale, _, hα, hformula⟩ := weighted_affine_rotation (l₁ := l₁)
    (A₁ := A₁) (b := B) hl₂.ne' hA₂
  refine ⟨scale, α', ξ, ?_, ?_, ?_⟩
  · rw [hscale, abs_mul, abs_neg, abs_of_pos hl₂]
    dsimp [A₂]
    rw [abs_mul, abs_of_pos (show 0 < 6 * c₃ by positivity)]
    have haux := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv₂ (show 0 ≤ 6 * c₃ by positivity)) hl₂.le
    convert haux using 1
    ring
  · rw [hα]
    have heq : |A₁ + A₂| / |A₂| = |V₁ + V₂| / |V₂| := by
      have H : A₁ + A₂ = (6 * c₃) * (V₁ + V₂) := by dsimp [A₁, A₂]; ring
      have H₂ : |A₂| = |6 * c₃| * |V₂| := abs_mul _ _
      rw [H, H₂, abs_mul (6 * c₃)]
      have hc : |6 * c₃| ≠ 0 := abs_ne_zero.mpr (by positivity)
      field_simp
    rw [mul_div_assoc, heq]
    calc
      _ ≤ |l₁ / l₂| * (((|w₁| + |w₂| + |w₃|) * ε) / (Q * P / 2)) :=
        mul_le_mul_of_nonneg_left (div_le_div₀ ((abs_nonneg _).trans hsum) hsum (by positivity) hv₂) (abs_nonneg _)
      _ = _ := by field_simp
  · intro n m
    have hh := weighted_grouped_cubic_affine c₃ c₂ r₁ r₂ r₃ s₁ s₂ s₃ w₁ w₂ w₃ θ η (n * l₁) (m * l₂)
    dsimp only [f]
    rw [hh, ← hformula n m]
    dsimp [A₁, A₂, B, V₁, V₂]
    ring

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleFocalCorrection. -/
section




/-! A residue restriction preserves cubic sparsity, and the cubic cut dominates the actual error. -/

namespace Erdos269Proof.DependentTriple

open Filter
open scoped Classical

theorem eventually_grouped_cubic_model
    {l₁ l₂ c₃ c₂ w₁ w₂ w₃ θ b R T C : ℝ} (hl₂ : 0 < l₂) (hc₃ : 0 < c₃)
    (hweights : w₁ + w₂ + w₃ = 0) (hweight : w₂ + (1 - θ) * w₃ ≠ 0)
    (hR : 0 < R) (hT : 0 < T) (hC : 0 < C) (hb : b < 1 / 9) :
    ∃ Cr Cp : ℝ, 0 < Cr ∧
      ∀ᶠ N : ℝ in atTop, ∀ r s : Fin 3 → ℝ, ∀ η : ℝ,
        R * N^(1 - 10*b) ≤ r 0 → T * N ≤ s 0 → |r 0| ≤ C * N^(1 - b) →
        (∀ i, |s i| ≤ C * N) → (∀ i, |r i - r 0| ≤ C * N^(-b)) →
        (∀ i, |s i - s 0| ≤ C * N^(-1 : ℝ)) →
        let f := fun t : ℝ => c₃ * t^3 + c₂ * t^2
        ∃ scale α' ξ : ℝ, Cr * N^(2 - 10*b) ≤ |scale| ∧ |α' - l₁ / l₂| ≤ Cp * N^(-1 + 9*b) ∧
          ∀ n m : ℝ,
            w₁ * delta (r 0) (delta (s 0) f) (n * l₁) +
              w₂ * delta (r 1) (delta (s 1) f) (m * l₂) +
              w₃ * delta (r 2) (delta (s 2) f) (θ * (n * l₁) + (1 - θ) * (m * l₂) + η) =
            scale * (α' * n - m - ξ) := by
  let Q := |w₂ + (1 - θ) * w₃|
  have hQ : 0 < Q := abs_pos.mpr hweight
  let E := 2 * C^2
  let L := R * T
  let Cα := 2 * |l₁ / l₂| * (|w₁| + |w₂| + |w₃|) / Q
  have hL : 0 < L := mul_pos hR hT
  have hCα : 0 ≤ Cα := by positivity
  refine ⟨3 * c₃ * l₂ * Q * L, Cα * (E / L), by positivity, ?_⟩
  have hmargin := eventually_const_mul_rpow_lt (A := (|w₂| + |(1 - θ) * w₃|) * E) (B := Q * L / 2)
    (show 1 - b < 2 - 10*b by linarith only [hb]) (by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hmargin] with N hN hmargin
  intro r s η hr hs hr' hs' hgapR hgapT
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  let P := r 0 * s 0
  let ε := E * N^(1 - b)
  have hP : L * N^(2 - 10*b) ≤ P := calc
    _ = (R * N^(1 - 10*b)) * (T * N) := by
      rw [show 2 - 10*b = (1 - 10*b) + 1 by ring, Real.rpow_add hN₀, Real.rpow_one]
      dsimp [L]
      ring
    _ ≤ _ := mul_le_mul hr hs (by positivity) ((by positivity : 0 ≤ R * N^(1 - 10*b)).trans hr)
  have hP₀ : 0 < P := (by positivity : 0 < L * N^(2 - 10*b)).trans_le hP
  have hprod (i : Fin 3) : |r i * s i - P| ≤ ε := calc
    _ ≤ (C * N^(-b)) * (C * N) + (C * N^(1-b)) * (C * N^(-1 : ℝ)) :=
      grouped_product_close (hgapR i) (hgapT i) hr' (hs' i)
    _ ≤ ε := by
      have h₁ : N^(-b) * N = N^(1-b) := calc
        _ = N^(-b) * N^(1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hN₀]; congr 1 <;> ring
      have h₂ : N^(1-b) * N^(-1 : ℝ) ≤ N^(1-b) := mul_le_of_le_one_right (Real.rpow_nonneg hN₀.le _)
        (Real.rpow_le_one_of_one_le_of_nonpos hN (by norm_num))
      have h := mul_le_mul_of_nonneg_left h₂ (sq_nonneg C)
      dsimp [ε, E]
      linear_combination C^2 * h₁ + h
  have hstable : (|w₂| + |(1 - θ) * w₃|) * ε ≤ Q * P / 2 := calc
    _ = ((|w₂| + |(1 - θ) * w₃|) * E) * N^(1-b) := by dsimp [ε]; ring
    _ ≤ (Q * L / 2) * N^(2 - 10*b) := hmargin.le
    _ = Q * (L * N^(2 - 10*b)) / 2 := by ring
    _ ≤ _ := by gcongr
  obtain ⟨scale, α', ξ, hscl, hα, hmodel⟩ := affine_cubic_model_bounds (c₂ := c₂) (η := η)
    hl₂ hc₃ hP₀ hweights (hprod 0) (hprod 1) (hprod 2) hstable hweight
  refine ⟨scale, α', ξ, ?_, ?_, hmodel⟩
  · calc
      _ = (3 * c₃ * l₂ * Q) * (L * N^(2 - 10*b)) := by ring
      _ ≤ (3 * c₃ * l₂ * Q) * P := mul_le_mul_of_nonneg_left hP (by positivity)
      _ ≤ _ := hscl
  · rw [mul_assoc]
    have hα₁ : |α' - l₁ / l₂| ≤ Cα * (ε / P) := hα
    refine hα₁.trans (mul_le_mul_of_nonneg_left ?_ hCα)
    calc
      ε / P ≤ E * N^(1-b) / (L * N^(2 - 10*b)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hP
      _ = (E / L) * N^(-1 + 9*b) := by
        have hpow : N^(-1+9*b) = N^(1-b) / N^(2-10*b) := by
          rw [show -1+9*b = (1-b)-(2-10*b) by ring]
          exact Real.rpow_sub hN₀ (1-b) (2-10*b)
        rw [hpow]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ac_rfl

theorem eventually_residue_cubic_deletion {α c σ b Cr Cp : ℝ} {κ : ℕ}
    (htype : RotationFiniteType α κ c) (hκ : 0 < κ) (hσ : 0 < σ) (hCr : 0 < Cr)
    (hsmall₁ : -σ/2 + 10*b < -σ/4)
    (hsmall₂ : -1 + 9*b + σ/(4*(κ : ℝ)) < -σ/4) :
    ∀ᶠ N : ℝ in atTop, ∀ M : ℕ, ∀ F : Finset ℕ, F ⊆ Finset.range M →
      ∀ D n₀ m₀ : ℤ, 0 < D → ∀ m : ℕ → ℤ, ∀ α' ξ scale : ℝ, Cr * N^(2 - 10*b) ≤ |scale| →
      |α - α'| ≤ Cp * N^(-1 + 9*b) →
      ((F.filter (fun j : ℕ => |scale * ((((n₀ + D * (j : ℤ)) : ℤ) : ℝ) * α' -
        ((m₀ + D * m j : ℤ) : ℝ) - ξ)| ≤ N^(2 - σ/2))).card : ℝ) ≤
        2 * (M : ℝ) / N^(σ/(4*(κ : ℝ))) + 1 := by
  filter_upwards [eventually_perturbed_cubic_deletion htype hκ hσ hCr hsmall₁ hsmall₂] with N hN
  intro M F hF D n₀ m₀ hD m α' ξ scale hscale hperturb
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast (show (1 : ℤ) ≤ D by omega)
  have hDR : (0 : ℝ) < D := zero_lt_one.trans_le hD'
  let ξ' := ((m₀ : ℝ) + ξ - (n₀ : ℝ) * α') / (D : ℝ)
  have hscale' : Cr * N^(2 - 10*b) ≤ |scale * (D : ℝ)| := by
    rw [abs_mul, abs_of_pos hDR]
    exact hscale.trans (le_mul_of_one_le_right (abs_nonneg _) hD')
  have heq (j : ℕ) : scale * ((((n₀ + D * (j : ℤ)) : ℤ) : ℝ) * α' -
        ((m₀ + D * m j : ℤ) : ℝ) - ξ) = (scale * (D : ℝ)) * ((j : ℝ) * α' - m j - ξ') := by
    push_cast
    dsimp [ξ']
    field_simp <;> ring
  simp_rw [heq]
  exact hN M F hF m α' ξ' (scale * D) hscale' hperturb

theorem eventually_large_cubic_implies_actual_correction_ne_zero {P : Finset ℕ}
    (hP : ∀ k ∈ P, k.Prime) (p q : P) (hpq : p ≠ q) (hcard : P.card = 3) {c κ K : ℝ} (hc : 0 < c)
    (hsep : PrimeLogSeparation (fun n : P => (n : ℕ)) c κ) (hK : 0 < K)
    (weights : Fin 3 → ℝ) :
    let σ := rotationPowerSaving (max 1 ⌈κ⌉₊)
    let model := fun v : ℝ => strictSmoothLeading P * v^3 + strictSmoothSecond P * v^2
    ∀ᶠ N : ℝ in atTop, ∀ x d e : Fin 3 → ℝ,
      (∀ i, x i ∈ Set.Icc (0 : ℝ) (K * N) ∧ x i + d i ∈ Set.Icc (0 : ℝ) (K * N) ∧
        x i + e i ∈ Set.Icc (0 : ℝ) (K * N) ∧ x i + d i + e i ∈ Set.Icc (0 : ℝ) (K * N)) →
      N^(2 - σ/2) < |∑ i, weights i * delta (d i) (delta (e i) model) (x i)| →
      (∑ i, weights i * delta (d i) (delta (e i) (fun v => (smoothLogCount P v : ℝ))) (x i)) ≠ 0 := by
  intro σ model
  have hκ : 0 < (max 1 ⌈κ⌉₊ : ℕ) := zero_lt_one.trans_le (le_max_left _ _)
  have ⟨hσ, hσ'⟩ := rotationPowerSaving_bounds hκ
  obtain ⟨E, hE, hbound⟩ := grouped_strict_count_error hP p q hpq hcard hc hsep
  let C := E * (1 + K)^(2 - σ)
  have hC : 0 ≤ C := by positivity
  have hmargin := eventually_const_mul_rpow_lt (A := (∑ i, |weights i|) * C) (B := 1)
    (show 2 - σ < 2 - σ/2 by linarith only [hσ]) (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hmargin] with N hN hmargin
  intro x d e hrange hmain
  have hscale : E * (1 + K * N)^(2 - σ) ≤ C * N^(2 - σ) := calc
    _ ≤ E * ((1 + K) * N)^(2 - σ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by nlinarith only [hN]) (by linarith only [hσ'])) hE
    _ = _ := by
      rw [Real.mul_rpow (by positivity : 0 ≤ 1 + K) (zero_le_one.trans hN)]
      ring
  apply weighted_correction_ne_zero (Finset.univ : Finset (Fin 3))
    (model := fun i => delta (d i) (delta (e i) model) (x i)) (error := fun _ => C * N^(2 - σ))
  · intro i _
    have h := hrange i
    have hb := hbound (x i) (d i) (e i) (K*N) h.1 h.2.1 h.2.2.1 h.2.2.2
    have he : delta (d i) (delta (e i) model) (x i) =
        d i * e i * (6 * strictSmoothLeading P * x i + 3 * strictSmoothLeading P * (d i + e i) +
          2 * strictSmoothSecond P) := delta_cubic _ _ _ _ _
    rw [he]
    exact hb.trans hscale
  · simp only [← Finset.sum_mul, ← mul_assoc]
    exact (by simpa only [one_mul] using hmargin : (∑ i, |weights i|) * C * N^(2 - σ) < N^(2 - σ/2)).trans hmain

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleFocalModelSelection. -/
section



/-! The cubic correction survives outside one power-small set of progression indices. -/

namespace Erdos269Proof.DependentTriple

open Filter
open scoped Classical

theorem eventually_focal_model_selection {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (p q : P) (hpq : p ≠ q) (hcard : P.card = 3)
    {c κ : ℝ} (hc : 0 < c) (hsep : PrimeLogSeparation (fun p : P => (p : ℕ)) c κ)
    {rotationConstant : ℝ}
    (htype : RotationFiniteType (Real.log (p : ℕ)/Real.log (q : ℕ)) (max 1 ⌈κ⌉₊) rotationConstant)
    {β R T C M₁ timeCap θ v : ℝ} (hR : 0 < R) (hT : 0 < T) (hC : 0 < C)
    (hM₁ : 0 < M₁) (hTime : 0 < timeCap) (hβ : β < 1/9)
    (weights : Fin 3 → ℝ) (hweights : weights 0 + weights 1 + weights 2 = 0)
    (hweight : weights 1 + (1-θ)*weights 2 ≠ 0)
    (hsmall₁ : let σ := rotationPowerSaving (max 1 ⌈κ⌉₊); -σ/2 + 10*β < -σ/4)
    (hsmall₂ : let k := max 1 ⌈κ⌉₊; let σ := rotationPowerSaving k;
      -1 + 9*β + σ/(4*(k : ℝ)) < -σ/4) :
    let l₁ := Real.log (p : ℕ)
    let l₂ := Real.log (q : ℕ)
    let η := rotationPowerSaving (max 1 ⌈κ⌉₊) / (4 * ((max 1 ⌈κ⌉₊ : ℕ) : ℝ))
    ∀ᶠ N : ℝ in atTop, ∀ M : ℕ, (M : ℝ) ≤ M₁*N → ∀ F : Finset ℕ, F ⊆ Finset.range M →
      ∀ D n₀ m₀ : ℤ, ∀ hD : 0 < D, ∀ m : ℕ → ℤ, ∀ x : ℕ → Fin 3 → ℝ, ∀ r s : Fin 3 → ℝ,
      R*N^(1-10*β) ≤ r 0 → T*N ≤ s 0 → |r 0| ≤ C*N^(1-β) →
      (∀ i, |s i| ≤ C*N) → (∀ i, |r i - r 0| ≤ C*N^(-β)) → (∀ i, |s i - s 0| ≤ C*N^(-1 : ℝ)) →
      (∀ j ∈ F, x j 0 = (residueReferenceIndex D n₀ hD.ne' j : ℝ)*l₁ ∧
        x j 1 = ((m₀ + D*m j : ℤ) : ℝ)*l₂ ∧ x j 2 = θ*x j 0 + (1-θ)*x j 1 + v) →
      (∀ j ∈ F, ∀ i, x j i ∈ Set.Icc 0 (timeCap*N) ∧ x j i + r i ∈ Set.Icc 0 (timeCap*N) ∧
        x j i + s i ∈ Set.Icc 0 (timeCap*N) ∧ x j i + r i + s i ∈ Set.Icc 0 (timeCap*N)) →
      ∃ bad : Finset ℕ, (bad.card : ℝ) ≤ (2*M₁+1)*N^(1-η) ∧
        ∀ j ∈ F, j ∉ bad →
          (∑ i, weights i * delta (s i) (delta (r i) (fun t => (smoothLogCount P t : ℝ))) (x j i)) ≠ 0 := by
  intro l₁ l₂ η
  let k : ℕ := max 1 ⌈κ⌉₊
  let σ := rotationPowerSaving k
  have hk : 0 < k := zero_lt_one.trans_le (le_max_left _ _)
  have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hσ := rotationPowerSaving_bounds hk
  have hl₂ : 0 < l₂ := Real.log_pos (by exact_mod_cast (hP q q.property).one_lt)
  have hη₁ : η ≤ 1 := by
    change σ / (4*(k : ℝ)) ≤ 1
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hσ.2, hk₁]
  obtain ⟨Cr,Cp,hCr,hmodel⟩ := eventually_grouped_cubic_model (l₁ := l₁) (c₂ := strictSmoothSecond P)
    hl₂ (strictSmoothLeading_pos hP) hweights hweight hR hT hC hβ
  have hdelete := eventually_residue_cubic_deletion htype hk hσ.1 hCr (Cp := Cp) hsmall₁ hsmall₂
  have hactual := eventually_large_cubic_implies_actual_correction_ne_zero hP p q hpq hcard hc hsep hTime weights
  filter_upwards [hmodel,hdelete,hactual,eventually_ge_atTop (1 : ℝ)] with N hmodel hdelete hactual hN
  intro M hM F hF D n₀ m₀ hD m x r s hr hs hrCap hsCap hrGap hsGap hx htime
  obtain ⟨scale,α',ξ,hscale,hα,hformula⟩ := hmodel r s v hr hs hrCap hsCap hrGap hsGap
  let bad := F.filter (fun j : ℕ => |scale * ((((n₀+D*(j : ℤ)) : ℤ) : ℝ)*α' - ((m₀+D*m j : ℤ) : ℝ) - ξ)| ≤ N^(2-σ/2))
  have hcardBad : (bad.card : ℝ) ≤ 2*(M : ℝ)/N^η+1 := hdelete M F hF D n₀ m₀ hD m α' ξ scale hscale
    (by simpa only [abs_sub_comm] using hα)
  have hN₀ := zero_lt_one.trans_le hN
  have hNη : 0 < N^η := Real.rpow_pos_of_pos hN₀ _
  have hmain : 2*(M : ℝ)/N^η+1 ≤ (2*M₁+1)*N^(1-η) := calc
    _ ≤ 2*(M₁*N)/N^η+1 := add_le_add_left (div_le_div_of_nonneg_right (by linarith only [hM]) hNη.le) _
    _ = 2*M₁*N^(1-η)+1 := by rw [Real.rpow_sub hN₀,Real.rpow_one]; ring
    _ ≤ _ := by linarith only [Real.one_le_rpow hN (sub_nonneg.mpr hη₁)]
  refine ⟨bad,hcardBad.trans hmain,?_⟩
  intro j hj hnot
  have hlarge : N^(2-σ/2) < |scale * ((((n₀+D*(j : ℤ)) : ℤ) : ℝ)*α' - ((m₀+D*m j : ℤ) : ℝ) - ξ)| := by
    exact lt_of_not_ge (fun h => hnot (Finset.mem_filter.mpr ⟨hj,h⟩))
  have heq := hformula (residueReferenceIndex D n₀ hD.ne' j : ℝ) (((m₀+D*m j : ℤ) : ℝ))
  have hxj := hx j hj
  rw [← hxj.1, ← hxj.2.1, ← hxj.2.2] at heq
  have hactual' := hactual (x j) r s (htime j hj) (by
    simp only [Fin.sum_univ_three]
    rw [heq]
    change N^(2-σ/2) < |scale * (α' * (((n₀+D*(j : ℤ)) : ℤ) : ℝ) - ((m₀+D*m j : ℤ) : ℝ) - ξ)|
    simpa only [mul_comm α'] using hlarge)
  have hcomm (i : Fin 3) : delta (r i) (delta (s i) (fun t => (smoothLogCount P t : ℝ))) =
      delta (s i) (delta (r i) (fun t => (smoothLogCount P t : ℝ))) := funext (delta_comm _ _ _)
  simpa only [hcomm] using hactual'

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleAuxiliarySchedule. -/
section




/-! The broad return has an inverse-logarithmic gap at every sufficiently large convergent. -/

namespace Erdos269Proof.DependentTriple

open Filter

theorem eventually_auxiliary_return {α β D : ℝ} (hD : 0 < D) :
    ∀ᶠ N : ℝ in atTop, ∀ s : ConvergentScale α, (s.denominator : ℝ) = N →
      ∃ n m k : ℤ, |(n : ℝ)| ≤ N / 2 ∧
        (Real.log N)^(-(2 * D + 10)) < |(n : ℝ) * α - m| ∧
        |(n : ℝ) * α - m| < 1 / ⌈(Real.log N)^D⌉₊ ∧
        |(n : ℝ) * β - k| < 1 / ⌈(Real.log N)^D⌉₊ := by
  have hlog : ∀ᶠ N : ℝ in atTop, 128 ≤ Real.log N :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  have hlarge := eventually_polylog_deletion_lt_population (A := 3) (C := 1 / 32)
    (ν := 1) (p := 0) (q := 2 * D) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [hlog, hlarge, eventually_gt_atTop (1 : ℝ)] with N hlog hlarge hN
  intro s hs
  let M := ⌊N / 2⌋₊
  let L := Real.log N
  let Q := ⌈L^D⌉₊
  let K := ⌊N / (16 * L^(2 * D))⌋₊
  let δ := L^(-(2 * D + 10))
  let η := 1 / (2 * N)
  have hN₀ : 0 < N := zero_lt_one.trans hN
  have hL : 0 < L := Real.log_pos hN
  have hLp : 1 ≤ L := (by norm_num : (1 : ℝ) ≤ 128).trans hlog
  have hQ : 0 < Q := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hL _)
  have hQR : (Q : ℝ) ≤ 2 * L^D := by
    have h := Nat.ceil_lt_add_one (Real.rpow_nonneg hL.le D)
    change (Q : ℝ) < L^D + 1 at h
    linarith only [h, Real.one_le_rpow hLp hD.le]
  have hK : (K : ℝ) ≤ N / (16 * L^(2 * D)) := Nat.floor_le (by positivity)
  have hM : (M : ℝ) ≤ N/2 := Nat.floor_le (by positivity)
  have hM' : N/2 ≤ (M : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hL₂ : L^(2 * D) = (L^D)^2 := by rw [mul_comm (2 : ℝ) D, Real.rpow_mul hL.le, Real.rpow_two]
  have hsize : Q * Q * K ≤ M + 1 := by
    have h : (Q : ℝ) * (Q : ℝ) * (K : ℝ) ≤ (M : ℝ) + 1 := calc
      _ ≤ (2 * L^D) * (2 * L^D) * (N / (16 * L^(2 * D))) := by gcongr
      _ = N/4 := by
        rw [hL₂]
        have he : L^D ≠ 0 := (Real.rpow_pos_of_pos hL _).ne'
        field_simp
        ring
      _ ≤ _ := by linarith only [hN₀, hM']
    exact_mod_cast h
  have hη : 0 < η := by positivity
  have hδ : 0 < δ := Real.rpow_pos_of_pos hL _
  have hsmall : 4 * N * δ ≤ N / (32 * L^(2 * D)) := by
    have hLp' : (128 : ℝ) ≤ L^(10 : ℝ) := by
      calc
        _ ≤ L^1 := by rwa [Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hLp (by norm_num)
    have hdelta : δ = 1 / (L^(2 * D) * L^(10 : ℝ)) := by
      dsimp [δ]
      rw [Real.rpow_neg hL.le, Real.rpow_add hL, one_div]
    rw [hdelta]
    have hNpos := Real.rpow_pos_of_pos hL (2 * D)
    have heq : 4 * N * (1 / (L^(2 * D) * L^(10 : ℝ))) =
        (4 * N / L^(2 * D)) / L^(10 : ℝ) := by ring
    rw [heq]
    calc
      _ ≤ (4 * N / L^(2 * D)) / 128 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hLp'
      _ = _ := by ring
  have hlarge' : 3 ≤ N / (32 * L^(2 * D)) := by
    have heq : 1 / 32 * N / L^(2 * D) = N / (32 * L^(2 * D)) := by ring
    rw [← heq]
    exact (by simpa only [sub_self, Real.rpow_zero, mul_one] using hlarge : (3 : ℝ) < _).le
  have hcount : ⌈2 * δ / η⌉₊ + 1 < K := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ 2 * δ / η by positivity)
    have heq : 2 * δ / η = 4 * N * δ := by dsimp [η]; field_simp; ring
    rw [heq] at hceil
    have hcast : (↑(⌈2 * δ / η⌉₊ + 2) : ℝ) ≤ N / (16 * L^(2 * D)) := by
      push_cast
      have he' : (N / (32 * L^(2 * D))) * 2 = N / (16 * L^(2 * D)) := by ring
      rw [← he', heq]
      linarith only [hceil, hsmall, hlarge']
    have hfloor : ⌈2 * δ / η⌉₊ + 2 ≤ K := Nat.le_floor hcast
    omega
  obtain ⟨n, m, k, hn, hgap, hα, hβ⟩ := auxiliary_return_with_target_gap (α := α) (β := β)
    hQ hQ hη hsize hcount (by
      intro x y hx hxcap _
      have hcap : |(x : ℝ)| < (s.denominator : ℝ) := by
        rw [hs]
        exact (hxcap.trans hM).trans_lt (by linarith only [hN₀])
      have hcapZ : |x| < (s.denominator : ℤ) := by exact_mod_cast hcap
      have hh := s.pair_bound (v := y) (Or.inl hx) hcapZ
      rw [hs] at hh
      exact hh.le)
  have hn' : |(n : ℝ)| ≤ M := by exact_mod_cast hn
  exact ⟨n, m, k, hn'.trans hM, hgap, hα, hβ⟩

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleShortReturn. -/
section



/-! A backward simultaneous return with a quantitative target gap. -/

namespace Erdos269Proof.DependentTriple

theorem short_backward_return {α β c : ℝ} {κ Q : ℕ} (htype : RotationFiniteType α κ c)
    (hQ : 0 < Q) (hα : 1 / (Q : ℝ) < α) (hβ : 1 / (Q : ℝ) < β) :
    ∃ n m k : ℤ, n < 0 ∧ m < 0 ∧ k < 0 ∧ |n| ≤ (Q : ℤ)^2 ∧
      c / ((Q : ℝ)^2)^κ ≤ |(n : ℝ) * α - m| ∧
      |(n : ℝ) * α - m| < 1 / (Q : ℝ) ∧ |(n : ℝ) * β - k| < 1 / (Q : ℝ) := by
  let ratio : Bool → ℝ := fun i => if i then α else β
  obtain ⟨n, hn, hnQ, z, hz⟩ := simultaneous_dirichlet_rectangular (fun _ : Bool => Q) (fun _ => hQ) ratio
  have hcap : n ≤ Q^2 := by simpa [Fintype.prod_bool, pow_two] using hnQ
  have hα' : |(n : ℝ) * α - z true| < 1 / (Q : ℝ) := by simpa [ratio] using hz true
  have hβ' : |(n : ℝ) * β - z false| < 1 / (Q : ℝ) := by simpa [ratio] using hz false
  have hQ₀ : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpositive (y : ℝ) (h : 1 / (Q : ℝ) < y) (w : ℤ) (hw : |(n : ℝ) * y - w| < 1 / (Q : ℝ)) : 0 < w := by
    have hy : 0 < y := (div_pos one_pos hQ₀).trans h
    have hmul := le_mul_of_one_le_left hy.le hnR
    exact_mod_cast (show (0 : ℝ) < w by linarith [(abs_lt.mp hw).2])
  have hzα := hpositive α hα (z true) hα'
  have hzβ := hpositive β hβ (z false) hβ'
  have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
  refine ⟨-(n : ℤ), -z true, -z false, neg_neg_of_pos hnZ, neg_neg_of_pos hzα, neg_neg_of_pos hzβ, ?_, ?_, ?_, ?_⟩
  · rw [abs_neg, abs_of_pos hnZ]
    exact_mod_cast hcap
  · have hcapR : (n : ℝ) ≤ (Q : ℝ)^2 := by exact_mod_cast hcap
    have hm := htype.2 n hn (z true)
    have hpow : (n : ℝ)^κ ≤ ((Q : ℝ)^2)^κ := pow_le_pow_left₀ (Nat.cast_nonneg _) hcapR _
    have hlt := hm.trans (mul_le_mul_of_nonneg_left hpow (abs_nonneg _))
    have he := (div_le_iff₀ (by positivity : 0 < ((Q : ℝ)^2)^κ)).mpr hlt
    simpa only [Int.cast_neg, Int.cast_natCast, neg_mul, neg_sub_neg, abs_sub_comm] using he
  · simpa only [Int.cast_neg, Int.cast_natCast, neg_mul, neg_sub_neg, abs_sub_comm] using hα'
  · simpa only [Int.cast_neg, Int.cast_natCast, neg_mul, neg_sub_neg, abs_sub_comm] using hβ'

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleFocalReturns. -/
section




/-! Common size and phase bounds for the short and broad auxiliary clock steps. -/

namespace Erdos269Proof.DependentTriple

open Filter

theorem grouped_convergent_return (l : Fin 3 → ℝ) (hl : ∀ i, 0 < l i)
    {a b c : ℤ} (hc : c ≠ 0) (hrel : (a : ℝ) / l 0 + (b : ℝ) / l 1 + (c : ℝ) / l 2 = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ConvergentScale (l 0 / l 1), ∃ v : Fin 3 → ℤ,
      a * v 0 + b * v 1 + c * v 2 = 0 ∧
      (v 0 : ℝ) * l 0 = ((c : ℝ)^2 * l 0) * (s.denominator : ℝ) ∧
      ∀ i, |(v i : ℝ) * l i - (v 0 : ℝ) * l 0| ≤ C / (s.denominator : ℝ) := by
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  let K := (c : ℝ)^2 * l 1
  have hK : 0 < K := mul_pos (sq_pos_of_ne_zero hcR) (hl 1)
  let A := -(b : ℝ) * l 2 / ((c : ℝ) * l 1)
  refine ⟨(1 + |A|) * K, mul_pos (by positivity) hK, ?_⟩
  intro s
  let v : Fin 3 → ℤ := ![c^2 * s.denominator, c^2 * s.numerator, -c * (a * s.denominator + b * s.numerator)]
  have hN : 0 < (s.denominator : ℝ) := by
    exact_mod_cast s.previousPositive.trans_le s.denominatorsOrdered
  have hz : a * v 0 + b * v 1 + c * v 2 = 0 :=
    grouped_return_integer_relation a b c s.denominator s.numerator
  refine ⟨v, hz, ?_, ?_⟩
  · change ((c^2 * s.denominator : ℤ) : ℝ) * l 0 = _
    push_cast
    ring
  · have h₁ : |(v 1 : ℝ) * l 1 - (v 0 : ℝ) * l 0| ≤ K / (s.denominator : ℝ) :=
      (grouped_return_first_gap (hl 1) rfl s c hc).le
    have h₂ : (v 2 : ℝ) * l 2 - (v 0 : ℝ) * l 0 = A * ((v 1 : ℝ) * l 1 - (v 0 : ℝ) * l 0) :=
      return_third_gap (hl 0).ne' (hl 1).ne' (hl 2).ne' hc hrel hz
    have hmain : K / (s.denominator : ℝ) ≤ (1 + |A|) * K / (s.denominator : ℝ) :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_left hK.le (le_add_of_nonneg_right (abs_nonneg _))) hN.le
    intro i
    fin_cases i
    · change |(v 0 : ℝ) * l 0 - (v 0 : ℝ) * l 0| ≤ _
      rw [sub_self, abs_zero]
      positivity
    · exact h₁.trans hmain
    · change |(v 2 : ℝ) * l 2 - (v 0 : ℝ) * l 0| ≤ _
      rw [h₂, abs_mul]
      calc
        _ ≤ |A| * (K / (s.denominator : ℝ)) := mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)
        _ ≤ _ := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only []) hK.le) hN.le

theorem eventually_short_return_bounds {α β c D : ℝ} {κ : ℕ}
    (htype : RotationFiniteType α κ c) (hα : 0 < α) (hβ : 0 < β) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℝ in atTop, ∃ n m k : ℤ,
      n < 0 ∧ m < 0 ∧ k < 0 ∧
      |(n : ℝ)| ≤ C * (Real.log N)^(2*D) ∧ |(m : ℝ)| ≤ C * (Real.log N)^(2*D) ∧
      |(k : ℝ)| ≤ C * (Real.log N)^(2*D) ∧
      (c / (4 : ℝ)^κ) * (Real.log N)^(-(2*D*(κ : ℝ))) ≤ |(n : ℝ) * α - m| ∧
      |(n : ℝ) * α - m| ≤ (Real.log N)^(-D) ∧ |(n : ℝ) * β - k| ≤ (Real.log N)^(-D) := by
  let C := 4 * (1 + α + β) + 1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  have hcmpα := Real.tendsto_log_atTop.eventually (eventually_const_mul_rpow_lt (A := 1) (B := α)
    (show -D < 0 by linarith only [hD]) hα)
  have hcmpβ := Real.tendsto_log_atTop.eventually (eventually_const_mul_rpow_lt (A := 1) (B := β)
    (show -D < 0 by linarith only [hD]) hβ)
  filter_upwards [hcmpα, hcmpβ, Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with N hA hB hL
  let L := Real.log N
  let Q := ⌈L^D⌉₊
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hQ : 0 < Q := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hL₀ _)
  have hQ₀ : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hLpow : 1 ≤ L^D := Real.one_le_rpow hL hD.le
  have hQlower : L^D ≤ (Q : ℝ) := Nat.le_ceil _
  have hQupper : (Q : ℝ) ≤ 2 * L^D := by
    have h := Nat.ceil_lt_add_one (Real.rpow_nonneg hL₀.le D)
    change (Q : ℝ) < L^D + 1 at h
    linarith only [h, hLpow]
  have hQinv : 1 / (Q : ℝ) ≤ L^(-D) := by
    rw [Real.rpow_neg hL₀.le, ← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (Real.rpow_pos_of_pos hL₀ _) hQlower
  have hA' : L^(-D) < α := by simpa only [one_mul, Real.rpow_zero, mul_one] using hA
  have hB' : L^(-D) < β := by simpa only [one_mul, Real.rpow_zero, mul_one] using hB
  obtain ⟨n, m, k, hn, hm, hk, hnQ, hgap, hgapA, hgapB⟩ :=
    short_backward_return htype hQ (hQinv.trans_lt hA') (hQinv.trans_lt hB')
  have hLsq : (L^D)^2 = L^(2*D) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL₀.le]; congr 1 <;> ring
  have hQsq : (Q : ℝ)^2 ≤ 4 * L^(2*D) := calc
    _ ≤ (2 * L^D)^2 := pow_le_pow_left₀ hQ₀.le hQupper 2
    _ = _ := by rw [mul_pow, hLsq]; norm_num
  have hnR : |(n : ℝ)| ≤ 4 * L^(2*D) := (by exact_mod_cast hnQ : |(n : ℝ)| ≤ (Q : ℝ)^2).trans hQsq
  have hQone : 1 / (Q : ℝ) ≤ 1 := (div_le_iff₀ hQ₀).mpr (by simpa only [one_mul] using (by exact_mod_cast hQ : (1 : ℝ) ≤ Q))
  have hL2D : 1 ≤ L^(2*D) := Real.one_le_rpow hL (by positivity)
  have hbound {γ : ℝ} {v : ℤ} (hγ : 0 ≤ γ) (hγ' : γ ≤ α + β)
      (hgap : |(n : ℝ) * γ - v| < 1 / (Q : ℝ)) : |(v : ℝ)| ≤ C * L^(2*D) := by
    have htri := abs_sub_le (v : ℝ) ((n : ℝ) * γ) 0
    rw [sub_zero, sub_zero, abs_sub_comm (v : ℝ), abs_mul, abs_of_nonneg hγ] at htri
    have hmul := mul_le_mul hnR hγ' hγ (by positivity : 0 ≤ 4 * L^(2*D))
    have hgap' := hgap.le.trans hQone
    dsimp [C]
    nlinarith only [htri, hmul, hgap', hL2D]
  refine ⟨n, m, k, hn, hm, hk, hnR.trans (mul_le_mul_of_nonneg_right ?_ (by positivity)),
    hbound hα.le (by linarith only [hβ]) hgapA, hbound hβ.le (by linarith only [hα]) hgapB,
    ?_, hgapA.le.trans hQinv, hgapB.le.trans hQinv⟩
  · dsimp [C]
    linarith only [hα, hβ]
  · have hpow := pow_le_pow_left₀ (sq_nonneg (Q : ℝ)) hQsq κ
    have hcalc : c / (4 * L^(2*D))^κ = (c / (4 : ℝ)^κ) * L^(-(2*D*(κ : ℝ))) := by
      rw [mul_pow, ← Real.rpow_natCast (L^(2*D)), ← Real.rpow_mul hL₀.le, Real.rpow_neg hL₀.le]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [← hcalc]
    exact (div_le_div_of_nonneg_left htype.1.le (by positivity) hpow).trans hgap

theorem opposite_return_orientation {s g : ℝ} (hs : s ≠ 0) (hg : g ≠ 0) :
    ∃ ε τ : ℤ, |ε| = 1 ∧ |τ| = 1 ∧ (ε : ℝ) * s = -|s| ∧ (ε : ℝ) * (τ : ℝ) * g = -|g| := by
  rcases lt_or_gt_of_ne hs with hs | hs <;> rcases lt_or_gt_of_ne hg with hg | hg
  · exact ⟨1, 1, by norm_num, by norm_num, by simp [abs_of_neg hs], by simp [abs_of_neg hg]⟩
  · exact ⟨1, -1, by norm_num, by norm_num, by simp [abs_of_neg hs], by simp [abs_of_pos hg]⟩
  · exact ⟨-1, -1, by norm_num, by norm_num, by simp [abs_of_pos hs], by simp [abs_of_neg hg]⟩
  · exact ⟨-1, 1, by norm_num, by norm_num, by simp [abs_of_pos hs], by simp [abs_of_pos hg]⟩

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleFocalAuxiliary. -/
section



/-! The two auxiliary returns have a common logarithmic margin and opposite-signed base arc. -/

namespace Erdos269Proof.DependentTriple

open Filter
open scoped Topology

theorem clock_pair_gap_eq_ratio_gap {n m : ℤ} {l₁ l₂ : ℝ} (hl₂ : 0 < l₂) :
    |(n : ℝ)*l₁ - (m : ℝ)*l₂| = |(n : ℝ)*(l₁/l₂) - m| * l₂ := by
  have heq : (n : ℝ)*l₁ - (m : ℝ)*l₂ = ((n : ℝ)*(l₁/l₂) - m) * l₂ := by
    field_simp
  rw [heq, abs_mul, abs_of_pos hl₂]

theorem eventually_broad_return_bounds {α β D : ℝ} (hα : 0 < α) (hβ : 0 < β) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℝ in atTop, ∀ s : ConvergentScale α, (s.denominator : ℝ) = N →
      ∃ n m k : ℤ, |(n : ℝ)| ≤ C*N ∧ |(m : ℝ)| ≤ C*N ∧ |(k : ℝ)| ≤ C*N ∧
      (Real.log N)^(-(2*D+10)) < |(n : ℝ)*α - m| ∧
      |(n : ℝ)*α - m| ≤ (Real.log N)^(-D) ∧ |(n : ℝ)*β - k| ≤ (Real.log N)^(-D) := by
  let C := α+β+1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  have hlog := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))
  filter_upwards [eventually_auxiliary_return (α := α) (β := β) hD, hlog, eventually_ge_atTop (1 : ℝ)]
    with N hret hlog hN
  intro s hs
  obtain ⟨n, m, k, hn, hgap, hα', hβ'⟩ := hret s hs
  let L := Real.log N
  have hL := zero_lt_one.trans_le hlog
  have hU : 1 / (⌈L^D⌉₊ : ℝ) ≤ L^(-D) := by
    rw [Real.rpow_neg hL.le, ← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (Real.rpow_pos_of_pos hL _) (Nat.le_ceil _)
  have hU₁ : L^(-D) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hlog (neg_nonpos.mpr hD.le)
  have hN₀ : 0 ≤ N := zero_le_one.trans hN
  have hC : 1 ≤ C := by dsimp [C]; linarith only [hα, hβ]
  have hB {γ : ℝ} {z : ℤ} (hγ : 0 ≤ γ) (hle : γ ≤ α+β)
      (hgap : |(n : ℝ)*γ - z| ≤ 1) : |(z : ℝ)| ≤ C*N := by
    have htri := abs_sub_le (z : ℝ) ((n : ℝ)*γ) 0
    rw [sub_zero, sub_zero, abs_sub_comm (z : ℝ), abs_mul, abs_of_nonneg hγ] at htri
    have ht := mul_le_mul (show |(n : ℝ)| ≤ N by linarith only [hn,hN]) hle hγ hN₀
    dsimp [C]
    linarith only [htri, ht, hgap, hN]
  refine ⟨n,m,k, (show |(n : ℝ)| ≤ N by linarith only [hn,hN]).trans (le_mul_of_one_le_left hN₀ hC),
    hB hα.le (by linarith only [hβ]) (hα'.le.trans (hU.trans hU₁)),
    hB hβ.le (by linarith only [hα]) (hβ'.le.trans (hU.trans hU₁)), hgap, hα'.le.trans hU, hβ'.le.trans hU⟩

theorem common_auxiliary_margin {l c D L : ℝ} {κ : ℕ}
    (hl : 0 < l) (hc : 0 < c) (hL : 1 ≤ L) {u g : ℝ}
    (hu : (c / (4 : ℝ)^κ) * L^(-(2*D*(κ : ℝ))) ≤ |u|)
    (hg : L^(-(2*D+10)) ≤ |g|) :
    let A := l * min (c/(4 : ℝ)^κ) 1
    let K := max (2*D*(κ : ℝ)) (2*D+10)
    let w := l * min |u| |g|
    0 < A ∧ A*L^(-K) ≤ w ∧ 0 < w := by
  intro A K w
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hc₀ : 0 < c/(4 : ℝ)^κ := by positivity
  have hA : 0 < A := mul_pos hl (lt_min hc₀ zero_lt_one)
  have hku : -K ≤ -(2*D*(κ : ℝ)) := neg_le_neg (le_max_left _ _)
  have hkg : -K ≤ -(2*D+10) := neg_le_neg (le_max_right _ _)
  have hb (x y : ℝ) (hx : min (c/(4 : ℝ)^κ) 1 ≤ x) (hxy : -K ≤ y) (hx' : 0 ≤ x) :
      min (c/(4 : ℝ)^κ) 1 * L^(-K) ≤ x*L^y :=
    mul_le_mul hx (Real.rpow_le_rpow_of_exponent_le hL hxy) (by positivity) hx'
  have hb₁ := (hb _ _ (min_le_left _ _) hku hc₀.le).trans hu
  have hb₂' : min (c/(4 : ℝ)^κ) 1 * L^(-K) ≤ L^(-(2*D+10)) := by
    simpa only [one_mul] using hb 1 _ (min_le_right _ _) hkg zero_le_one
  have hb₂ := hb₂'.trans hg
  have hw : A*L^(-K) ≤ w := by
    have h := mul_le_mul_of_nonneg_left (le_min hb₁ hb₂) hl.le
    dsimp [A,w]
    simpa only [mul_assoc] using h
  exact ⟨hA, hw, (mul_pos hA (Real.rpow_pos_of_pos hL₀ _)).trans_le hw⟩

theorem eventually_oriented_auxiliary_returns (l : Fin 3 → ℝ) (hl : ∀ i, 0 < l i)
    {a b D : ℤ} (hrel : (a : ℝ)/l 0 + (b : ℝ)/l 1 + (D : ℝ)/l 2 = 0)
    {c J : ℝ} {κ : ℕ} (htype : RotationFiniteType (l 0/l 1) κ c) (hJ : 0 < J) :
    ∃ U G A C K : ℝ, 0 < U ∧ 0 < G ∧ 0 < A ∧ 0 < C ∧
      ∀ᶠ N : ℝ in atTop, ∀ s : ConvergentScale (l 0/l 1), (s.denominator : ℝ) = N →
      ∃ u g : Fin 3 → ℤ, ∃ ε : ℤ, ∃ w : ℝ,
        |ε| = 1 ∧ 0 < w ∧ A*(Real.log N)^(-K) ≤ w ∧ w ≤ C*(Real.log N)^(-J) ∧
        (∀ i, u i < 0 ∧ |(u i : ℝ)| ≤ U*(Real.log N)^(2*J) ∧ |(g i : ℝ)| ≤ G*N) ∧
        a*u 0 + b*u 1 + D*u 2 = 0 ∧ a*g 0 + b*g 1 + D*g 2 = 0 ∧
        (∀ i, |(u i : ℝ)*l i - (u 0 : ℝ)*l 0| ≤ C*(Real.log N)^(-J)) ∧
        (∀ i, |(g i : ℝ)*l i - (g 0 : ℝ)*l 0| ≤ C*(Real.log N)^(-J)) ∧
        (ε : ℝ)*((u 0 : ℝ)*l 0 - (u 1 : ℝ)*l 1) ≤ -w ∧
        (ε : ℝ)*((g 0 : ℝ)*l 0 - (g 1 : ℝ)*l 1) ≤ -w := by
  let α := l 0/l 1
  let β := l 0/l 2
  have hα : 0 < α := div_pos (hl 0) (hl 1)
  have hβ : 0 < β := div_pos (hl 0) (hl 2)
  obtain ⟨U, hU, hshort⟩ := eventually_short_return_bounds htype hα hβ hJ
  obtain ⟨G, hG, hlong⟩ := eventually_broad_return_bounds hα hβ hJ
  let A := l 1 * min (c/(4 : ℝ)^κ) 1
  let C := l 1 + l 2
  let K := max (2*J*(κ : ℝ)) (2*J+10)
  have hA : 0 < A := mul_pos (hl 1) (lt_min (by have := htype.1; positivity) zero_lt_one)
  have hC : 0 < C := add_pos (hl 1) (hl 2)
  have hC₁ : l 1 ≤ C := le_add_of_nonneg_right (hl 2).le
  have hC₂ : l 2 ≤ C := le_add_of_nonneg_left (hl 1).le
  refine ⟨U,G,A,C,K,hU,hG,hA,hC,?_⟩
  have hvanish : Tendsto (fun N : ℝ => C*(Real.log N)^(-J)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop hJ).comp Real.tendsto_log_atTop : Tendsto _ _ (𝓝 (0 : ℝ)))
  have hreturn := eventually_small_return_obeys_relation (hl 0).ne' (hl 1).ne' (hl 2).ne' hrel hvanish
  have hlog := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hshort, hlong, hreturn, hlog] with N hshort hlong hreturn hlog
  intro s hs
  obtain ⟨n,m,k,hn,hm,hk,hnU,hmU,hkU,hUgap,hU₁,hU₂⟩ := hshort
  obtain ⟨n',m',k',hnG,hmG,hkG,hGgap,hG₁,hG₂⟩ := hlong s hs
  let L := Real.log N
  have hL := zero_lt_one.trans_le hlog
  let X := (n : ℝ)*l 0 - (m : ℝ)*l 1
  let Y := (n' : ℝ)*l 0 - (m' : ℝ)*l 1
  let w := l 1 * min |(n : ℝ)*α - m| |(n' : ℝ)*α - m'|
  obtain ⟨_, hw, hw₀⟩ := common_auxiliary_margin (hl 1) htype.1 hlog hUgap hGgap.le
  have hW : A*L^(-K) ≤ w := hw
  have hW₀ : 0 < w := hw₀
  have hX : |X| = |(n : ℝ)*α - m| * l 1 := clock_pair_gap_eq_ratio_gap (hl 1)
  have hY : |Y| = |(n' : ℝ)*α - m'| * l 1 := clock_pair_gap_eq_ratio_gap (hl 1)
  have hwX : w ≤ |X| := by
    rw [hX, mul_comm _ (l 1)]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (hl 1).le
  have hwY : w ≤ |Y| := by
    rw [hY, mul_comm _ (l 1)]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (hl 1).le
  have hWcap : w ≤ C*L^(-J) := calc
    _ ≤ |X| := hwX
    _ = _ * l 1 := hX
    _ ≤ L^(-J) * C := mul_le_mul hU₁ hC₁ (hl 1).le (by positivity)
    _ = _ := mul_comm _ _
  obtain ⟨ε, τ, hε, hτ, hsignX, hsignY⟩ := opposite_return_orientation
    (abs_pos.mp (hW₀.trans_le hwX)) (abs_pos.mp (hW₀.trans_le hwY))
  let u : Fin 3 → ℤ := ![n,m,k]
  let g₀ : Fin 3 → ℤ := ![n',m',k']
  let g : Fin 3 → ℤ := fun i => τ*g₀ i
  have hτR : |(τ : ℝ)| = 1 := by exact_mod_cast hτ
  have hspread (n m k : ℤ) (h₁ : |(n : ℝ)*α - m| ≤ L^(-J)) (h₂ : |(n : ℝ)*β - k| ≤ L^(-J)) :
      |(m : ℝ)*l 1 - (n : ℝ)*l 0| ≤ C*L^(-J) ∧ |(k : ℝ)*l 2 - (n : ℝ)*l 0| ≤ C*L^(-J) := by
    constructor
    · rw [abs_sub_comm, clock_pair_gap_eq_ratio_gap (hl 1), mul_comm]
      exact mul_le_mul hC₁ h₁ (abs_nonneg _) hC.le
    · rw [abs_sub_comm, clock_pair_gap_eq_ratio_gap (hl 2), mul_comm]
      exact mul_le_mul hC₂ h₂ (abs_nonneg _) hC.le
  have hUall := hspread n m k hU₁ hU₂
  have hGall := hspread n' m' k' hG₁ hG₂
  have hrelU : a*u 0 + b*u 1 + D*u 2 = 0 := hreturn n m k hUall.1 hUall.2
  have hrelG₀ : a*g₀ 0 + b*g₀ 1 + D*g₀ 2 = 0 := hreturn n' m' k' hGall.1 hGall.2
  have hrelG : a*g 0 + b*g 1 + D*g 2 = 0 := by dsimp only [g]; linear_combination τ*hrelG₀
  have hbound (i : Fin 3) : u i < 0 ∧ |(u i : ℝ)| ≤ U*L^(2*J) ∧ |(g₀ i : ℝ)| ≤ G*N := by
    fin_cases i
    · exact ⟨hn,hnU,hnG⟩
    · exact ⟨hm,hmU,hmG⟩
    · exact ⟨hk,hkU,hkG⟩
  have hU' (i : Fin 3) : |(u i : ℝ)*l i - (u 0 : ℝ)*l 0| ≤ C*L^(-J) := by
    fin_cases i
    · change |(u 0 : ℝ)*l 0 - (u 0 : ℝ)*l 0| ≤ _
      simp only [sub_self, abs_zero]; positivity
    · exact hUall.1
    · exact hUall.2
  have hG' (i : Fin 3) : |(g₀ i : ℝ)*l i - (g₀ 0 : ℝ)*l 0| ≤ C*L^(-J) := by
    fin_cases i
    · change |(g₀ 0 : ℝ)*l 0 - (g₀ 0 : ℝ)*l 0| ≤ _
      simp only [sub_self, abs_zero]; positivity
    · exact hGall.1
    · exact hGall.2
  have hGdif (i j : Fin 3) : (g i : ℝ)*l i - (g j : ℝ)*l j =
      (τ : ℝ)*((g₀ i : ℝ)*l i - (g₀ j : ℝ)*l j) := by
    simp only [g, Int.cast_mul]
    ring
  refine ⟨u,g,ε,w,hε,hW₀,hW,hWcap,?_,hrelU,hrelG,hU',?_,?_,?_⟩
  · intro i
    have h := hbound i
    exact ⟨h.1,h.2.1,by simpa only [g,Int.cast_mul,abs_mul,hτR,one_mul] using h.2.2⟩
  · intro i
    rw [hGdif,abs_mul,hτR,one_mul]
    exact hG' i
  · change (ε : ℝ)*X ≤ -w
    rw [hsignX]
    exact neg_le_neg hwX
  · rw [hGdif, ← mul_assoc]
    change (ε : ℝ)*(τ : ℝ)*Y ≤ -w
    rw [hsignY]
    exact neg_le_neg hwY

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleLongReturn. -/
section



/-! Finding an anchored represented return with large positive reference height. -/

namespace Erdos269Proof.DependentTriple

theorem represented_return_of_cluster (l : Fin 3 → ℝ) (hl : ∀ i, 0 < l i)
    {M Q W K H : ℕ} (hQ : 2 ≤ Q) (hW : 0 < W) (hK : 2 * H + 1 < K)
    (hsize : Q^2 * W^3 * K ≤ (M + 1)^4)
    (hsep : ∀ (i : Fin 3) (x y : ℤ), |(x : ℝ)| ≤ M →
      |(y : ℝ)| ≤ M * l (i + 1) / l (i + 2) + 2 / (W : ℝ) →
      x ≠ 0 → 2 * l (i + 2) / (W : ℝ) ≤ |(x : ℝ) * l (i + 1) + (y : ℝ) * l (i + 2)|) :
    ∃ E B C : Fin 3 → ℤ,
      (H : ℤ) < E 0 ∧ E 0 ≤ M ∧
      (∀ i : Fin 2, |(E 0 : ℝ) * l 0 - (E i.succ : ℝ) * l i.succ| < l i.succ / Q) ∧
      (∀ i, |B i| ≤ (M : ℤ)) ∧
      ∀ i, |(E i : ℝ) * l i - (B i : ℝ) * l (i + 1) - (C i : ℝ) * l (i + 2)| < l (i + 2) / W := by
  classical
  obtain ⟨F, hF, a, _, hdata⟩ := three_representation_cluster l hl
    (by omega : 0 < Q) hW (by omega : 0 < K) hsize
  choose E B C h using hdata
  let ref := fun x : Fin (M + 1) × (Fin 3 → Fin (M + 1)) => ((x.1 : ℕ) : ℤ)
  have hbound (x : Fin (M + 1)) : (x : ℕ) ≤ M := by have := x.isLt; omega
  have hcoeff (x y : Fin (M + 1)) : |((x : ℕ) : ℝ) - ((y : ℕ) : ℝ)| ≤ (M : ℝ) := by
    have hx : ((x : ℕ) : ℝ) ≤ M := by exact_mod_cast hbound x
    have hy : ((y : ℕ) : ℝ) ≤ M := by exact_mod_cast hbound y
    have hx0 := Nat.cast_nonneg (α := ℝ) (x : ℕ)
    have hy0 := Nat.cast_nonneg (α := ℝ) (y : ℕ)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hinj : Set.InjOn ref (F : Set _) := by
    intro x hx y hy heq
    have hphase₀ : E x hx 0 = E y hy 0 := by
      change (((x.1 : ℕ) : ℤ)) = ((y.1 : ℕ) : ℤ) at heq
      rw [(h x hx).1, (h y hy).1, heq]
    have hclock : E x hx = E y hy := by
      funext i
      refine Fin.cases hphase₀ (fun j => ?_) i
      let period := l j.succ
      have hperiod : 0 < period := hl j.succ
      have hx' := (h x hx).2.1 j
      have hy' := (h y hy).2.1 j
      rw [hphase₀] at hx'
      have ht : |((E x hx j.succ : ℝ) - (E y hy j.succ : ℝ)) * period| < 2 * (period / Q) := by
        have hdiff : ((E x hx j.succ : ℝ) - (E y hy j.succ : ℝ)) * period =
            ((E y hy 0 : ℝ) * l 0 - (E y hy j.succ : ℝ) * period) -
            ((E y hy 0 : ℝ) * l 0 - (E x hx j.succ : ℝ) * period) := by ring
        rw [hdiff]
        exact (abs_sub _ _).trans_lt (by linarith [add_lt_add hy' hx'])
      have hQ' : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
      have hh : 2 * (period / Q) ≤ period := by
        have hQ₀ : (0 : ℝ) < Q := by linarith
        rw [← mul_div_assoc]
        exact (div_le_iff₀ hQ₀).mpr (by nlinarith)
      rw [abs_mul, abs_of_pos hperiod] at ht
      have hR : |(E x hx j.succ : ℝ) - (E y hy j.succ : ℝ)| < 1 := by
        apply (mul_lt_mul_iff_right₀ hperiod).mp
        rw [mul_comm period |(E x hx j.succ : ℝ) - (E y hy j.succ : ℝ)|, mul_one]
        exact ht.trans_le hh
      have hZ : |E x hx j.succ - E y hy j.succ| < (1 : ℤ) := by exact_mod_cast hR
      have := abs_lt.mp hZ
      omega
    have hrepr (i : Fin 3) : B x hx i = B y hy i := by
      by_contra hne
      let ΔB := B x hx i - B y hy i
      let ΔC := C x hx i - C y hy i
      have hb : |(ΔB : ℝ)| ≤ M := by
        dsimp [ΔB]
        rw [(h x hx).2.2.1, (h y hy).2.2.1]
        push_cast
        have hsame : (((x.2 i : ℕ) : ℝ) - ((a.2 i : ℕ) : ℝ)) -
            (((y.2 i : ℕ) : ℝ) - ((a.2 i : ℕ) : ℝ)) =
            ((x.2 i : ℕ) : ℝ) - ((y.2 i : ℕ) : ℝ) := by ring
        rw [hsame]
        exact hcoeff (x.2 i) (y.2 i)
      have hBT : |(ΔB : ℝ) * l (i + 1) + (ΔC : ℝ) * l (i + 2)| <
          2 * l (i + 2) / (W : ℝ) := by
        have hx' := (h x hx).2.2.2 i
        have hy' := (h y hy).2.2.2 i
        rw [hclock] at hx'
        have he : (ΔB : ℝ) * l (i + 1) + (ΔC : ℝ) * l (i + 2) =
            ((E y hy i : ℝ) * l i - (B y hy i : ℝ) * l (i + 1) - (C y hy i : ℝ) * l (i + 2)) -
              ((E y hy i : ℝ) * l i - (B x hx i : ℝ) * l (i + 1) - (C x hx i : ℝ) * l (i + 2)) := by
          dsimp [ΔB, ΔC]
          push_cast
          ring
        rw [he]
        exact (abs_sub _ _).trans_lt ((add_lt_add hy' hx').trans_eq (by ring))
      have hc : |(ΔC : ℝ)| ≤ M * l (i + 1) / l (i + 2) + 2 / (W : ℝ) := by
        have hh : |(ΔC : ℝ) * l (i + 2)| ≤ M * l (i + 1) + 2 * l (i + 2) / (W : ℝ) := calc
          _ = |((ΔB : ℝ) * l (i + 1) + (ΔC : ℝ) * l (i + 2)) - (ΔB : ℝ) * l (i + 1)| := by
            rw [add_sub_cancel_left]
          _ ≤ |(ΔB : ℝ) * l (i + 1) + (ΔC : ℝ) * l (i + 2)| + |(ΔB : ℝ) * l (i + 1)| := abs_sub ..
          _ ≤ _ := by
            rw [abs_mul, abs_of_pos (hl (i + 1))]
            have hmul := mul_le_mul_of_nonneg_right hb (hl (i + 1)).le
            linarith
        rw [abs_mul, abs_of_pos (hl (i + 2))] at hh
        have hh' := (le_div_iff₀ (hl (i + 2))).mpr hh
        convert hh' using 1
        have hℓ := (hl (i + 2)).ne'
        field_simp
      exact (not_lt_of_ge (hsep i ΔB ΔC hb hc (sub_ne_zero.mpr hne))) hBT
    apply Prod.ext
    · have hfirst : ((x.1 : ℕ) : ℤ) = ((y.1 : ℕ) : ℤ) := heq
      exact Fin.ext (by exact_mod_cast hfirst)
    · funext i
      apply Fin.ext
      have hB' := hrepr i
      rw [(h x hx).2.2.1, (h y hy).2.2.1] at hB'
      omega
  have hlarge : ∃ x, ∃ hx : x ∈ F, (H : ℤ) < |E x hx 0| := by
    by_contra! hsmall
    have hsub : F.image ref ⊆ Finset.Icc (ref a - H) (ref a + H) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have ht := abs_le.mp (hsmall x hx)
      rw [(h x hx).1] at ht
      exact Finset.mem_Icc.mpr (by dsimp [ref]; omega)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Int.card_Icc] at hcard
    omega
  obtain ⟨x, hx, hxH⟩ := hlarge
  have hcap : |E x hx 0| ≤ (M : ℤ) := by
    rw [(h x hx).1]
    exact_mod_cast hcoeff x.1 a.1
  have hcapB (i : Fin 3) : |B x hx i| ≤ (M : ℤ) := by
    rw [(h x hx).2.2.1]
    exact_mod_cast hcoeff (x.2 i) (a.2 i)
  by_cases hs : 0 ≤ E x hx 0
  · rw [abs_of_nonneg hs] at hxH hcap
    exact ⟨E x hx, B x hx, C x hx, hxH, hcap, (h x hx).2.1, hcapB, (h x hx).2.2.2⟩
  · rw [abs_of_neg (lt_of_not_ge hs)] at hxH hcap
    refine ⟨-E x hx, -B x hx, -C x hx, hxH, hcap, ?_, ?_, ?_⟩
    · intro i
      simpa only [Pi.neg_apply, Int.cast_neg, neg_mul, neg_sub_neg, abs_sub_comm] using (h x hx).2.1 i
    · intro i
      simpa only [Pi.neg_apply, abs_neg] using hcapB i
    · intro i
      simp only [Pi.neg_apply, Int.cast_neg, neg_mul, neg_sub_neg]
      have he : (B x hx i : ℝ) * l (i + 1) - (E x hx i : ℝ) * l i - -((C x hx i : ℝ) * l (i + 2)) =
          -((E x hx i : ℝ) * l i - (B x hx i : ℝ) * l (i + 1) - (C x hx i : ℝ) * l (i + 2)) := by ring
      rw [he, abs_neg]
      exact (h x hx).2.2.2 i

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleReturnSchedule. -/
section



/-! The sizes for the represented long return on the convergent scale. -/

namespace Erdos269Proof.DependentTriple

open Filter

theorem eventually_represented_return_sizes {b : ℝ} (hb : 0 < b) (hb' : b < 1 / 20) :
    ∀ᶠ N : ℝ in atTop,
      let M := ⌊N^(1 - b)⌋₊
      let Q := ⌈N^b⌉₊
      let W := ⌈N^(1 + b)⌉₊
      let K := ⌊N^(1 - 9 * b) / 64⌋₊
      let H := ⌊N^(1 - 10 * b)⌋₊
      2 ≤ Q ∧ 0 < W ∧ 2 * H + 1 < K ∧ Q^2 * W^3 * K ≤ (M + 1)^4 := by
  have hsep := eventually_const_mul_rpow_lt (A := 4) (B := 1 / 64)
    (show 1 - 10 * b < 1 - 9 * b by linarith) (by norm_num)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hsep] with N hN hcoef
  let M := ⌊N^(1 - b)⌋₊
  let Q := ⌈N^b⌉₊
  let W := ⌈N^(1 + b)⌉₊
  let K := ⌊N^(1 - 9 * b) / 64⌋₊
  let H := ⌊N^(1 - 10 * b)⌋₊
  have hN₀ := zero_lt_one.trans hN
  have hpos (e : ℝ) : 0 < N^e := Real.rpow_pos_of_pos hN₀ _
  have hlarge (e : ℝ) (he : 0 ≤ e) : 1 ≤ N^e := Real.one_le_rpow hN.le he
  have hQ' : 1 < Q := (Nat.lt_ceil).mpr (by rw [Nat.cast_one]; exact Real.one_lt_rpow hN hb)
  have hW' : 0 < W := Nat.ceil_pos.mpr (hpos _)
  have hHR : (H : ℝ) ≤ N^(1 - 10 * b) := Nat.floor_le (hpos _).le
  have hH : 2 * H + 1 < K := by
    have hcast : ((2 * H + 2 : ℕ) : ℝ) ≤ N^(1 - 9 * b) / 64 := by
      have hℓ := hlarge (1 - 10 * b) (by linarith)
      push_cast
      have heq : (1 / 64 : ℝ) * N^(1 - 9 * b) = N^(1 - 9 * b) / 64 := by ring
      rw [heq] at hcoef
      linarith only [hcoef, hℓ, hHR]
    have hfloor : 2 * H + 2 ≤ K := Nat.le_floor hcast
    omega
  have hQ : (Q : ℝ) ≤ 2 * N^b := by
    have h := Nat.ceil_lt_add_one (hpos b).le
    change (Q : ℝ) < N^b + 1 at h
    linarith only [h, hlarge b hb.le]
  have hW : (W : ℝ) ≤ 2 * N^(1 + b) := by
    have h := Nat.ceil_lt_add_one (hpos (1 + b)).le
    change (W : ℝ) < N^(1 + b) + 1 at h
    linarith only [h, hlarge (1 + b) (by linarith)]
  have hK : (K : ℝ) ≤ N^(1 - 9 * b) / 64 := Nat.floor_le (by positivity)
  have hMR : N^(1 - b) ≤ (M : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hp : (Q : ℝ)^2 * (W : ℝ)^3 * (K : ℝ) ≤ ((M : ℝ) + 1)^4 := calc
    _ ≤ (2 * N^b)^2 * (2 * N^(1 + b))^3 * (N^(1 - 9 * b) / 64) := by gcongr
    _ = (1/2 : ℝ) * (N^(1 - b))^4 := by
      rw [mul_pow, mul_pow]
      have h₂ : (N^b)^2 = N^(b * 2) := by rw [Real.rpow_mul hN₀.le, Real.rpow_two]
      have h₃ : (N^(1 + b))^3 = N^((1 + b) * 3) := by
        rw [Real.rpow_mul hN₀.le]
        exact (Real.rpow_natCast _ 3).symm
      have h₄ : (N^(1 - b))^4 = N^((1 - b) * 4) := by
        rw [Real.rpow_mul hN₀.le]
        exact (Real.rpow_natCast _ 4).symm
      rw [h₂, h₃, h₄]
      have heq : N^(b * 2) * N^((1 + b) * 3) * N^(1 - 9 * b) = N^((1 - b) * 4) := by
        rw [← Real.rpow_add hN₀, ← Real.rpow_add hN₀]
        congr 1
        ring
      rw [← heq]
      ring
    _ ≤ (N^(1 - b))^4 := by nlinarith only [pow_nonneg (hpos (1 - b)).le 4]
    _ ≤ _ := pow_le_pow_left₀ (hpos (1 - b)).le hMR _
  exact ⟨hQ', hW', hH, by exact_mod_cast hp⟩

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleReturnConstruction. -/
section



/-! The represented long return exists at each sufficiently large convergent. -/

namespace Erdos269Proof.DependentTriple

open Filter

theorem eventually_represented_return (l : Fin 3 → ℝ) (hl : ∀ i, 0 < l i)
    {lref α b : ℝ} {D : ℤ} (hD : D ≠ 0) (href : 0 < lref) (r s : Fin 3 → ℤ)
    (haff : ∀ i, (D : ℝ) * (lref / l i) = (r i : ℝ) + (s i : ℝ) * α)
    (hnozero : ∀ (i : Fin 3) (x y : ℤ), x ≠ 0 → (x : ℝ) * l (i + 1) + (y : ℝ) * l (i + 2) ≠ 0)
    (hb : 0 < b) (hb' : b < 1 / 20) :
    ∀ᶠ N : ℝ in atTop, ∀ σ : ConvergentScale α, (σ.denominator : ℝ) = N →
      let M := ⌊N^(1 - b)⌋₊
      let Q := ⌈N^b⌉₊
      let W := ⌈N^(1 + b)⌉₊
      let H := ⌊N^(1 - 10 * b)⌋₊
      ∃ E B C : Fin 3 → ℤ, (H : ℤ) < E 0 ∧ E 0 ≤ M ∧
        (∀ i : Fin 2, |(E 0 : ℝ) * l 0 - (E i.succ : ℝ) * l i.succ| < l i.succ / Q) ∧
        (∀ i, |B i| ≤ (M : ℤ)) ∧
        ∀ i, |(E i : ℝ) * l i - (B i : ℝ) * l (i + 1) - (C i : ℝ) * l (i + 2)| < l (i + 2) / W := by
  let coeff (i : Fin 3) := |(s (i + 2) : ℝ)| + (l (i + 1) / l (i + 2) + 2) * |(s (i + 1) : ℝ)|
  let factor (i : Fin 3) := |(D : ℝ) * lref / (l (i + 1) * l (i + 2))|
  have hfactor (i : Fin 3) : 0 < factor i := abs_pos.mpr (div_ne_zero
    (mul_ne_zero (by exact_mod_cast hD) href.ne') (mul_ne_zero (hl (i + 1)).ne' (hl (i + 2)).ne'))
  have hheight : ∀ᶠ N : ℝ in atTop, ∀ i, coeff i * N^(1 - b) < N := by
    apply eventually_all.mpr
    intro i
    simpa only [Real.rpow_one, one_mul] using eventually_const_mul_rpow_lt (A := coeff i)
      (show 1 - b < 1 by linarith) (show (0 : ℝ) < 1 by norm_num)
  have hgap : ∀ᶠ N : ℝ in atTop, ∀ i,
      2 * l (i + 2) * N^(-(1 + b)) < (1 / (2 * factor i)) * N^(-1 : ℝ) := by
    apply eventually_all.mpr
    intro i
    exact eventually_const_mul_rpow_lt (show -(1 + b) < -1 by linarith)
      (div_pos one_pos (mul_pos (by norm_num) (hfactor i)))
  filter_upwards [eventually_represented_return_sizes hb hb', hheight, hgap, eventually_gt_atTop (1 : ℝ)]
    with N hsize hheight hgap hN
  intro σ hNσ
  dsimp only at hsize ⊢
  obtain ⟨hQ, hW, hK, hcard⟩ := hsize
  apply represented_return_of_cluster l hl hQ hW hK hcard
  intro i x y hx hy hxn
  let M := ⌊N^(1 - b)⌋₊
  let W := ⌈N^(1 + b)⌉₊
  have hN₀ : 0 < N := zero_lt_one.trans hN
  have hW₁ : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hM : (M : ℝ) ≤ N^(1 - b) := Nat.floor_le (Real.rpow_nonneg hN₀.le _)
  have hNp : 1 ≤ N^(1 - b) := Real.one_le_rpow hN.le (by linarith)
  have hxy : |(y : ℝ)| ≤ (l (i + 1) / l (i + 2) + 2) * N^(1 - b) := calc
    _ ≤ (M : ℝ) * l (i + 1) / l (i + 2) + 2 / (W : ℝ) := hy
    _ ≤ N^(1 - b) * (l (i + 1) / l (i + 2)) + 2 * N^(1 - b) := by
      rw [mul_div_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_right hM (div_nonneg (hl _).le (hl _).le))
        ((div_le_self (by norm_num) hW₁).trans (by nlinarith only [hNp]))
    _ = _ := by ring
  have hcoeff : |((x * s (i + 2) + y * s (i + 1) : ℤ) : ℝ)| < N := calc
    _ ≤ |(x : ℝ)| * |(s (i + 2) : ℝ)| + |(y : ℝ)| * |(s (i + 1) : ℝ)| := by
      simp only [Int.cast_add, Int.cast_mul, ← abs_mul]
      exact abs_add_le ..
    _ ≤ N^(1 - b) * |(s (i + 2) : ℝ)| +
        ((l (i + 1) / l (i + 2) + 2) * N^(1 - b)) * |(s (i + 1) : ℝ)| :=
      (add_le_add) (mul_le_mul_of_nonneg_right (hx.trans hM) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hxy (abs_nonneg _))
    _ = coeff i * N^(1 - b) := by dsimp [coeff]; ring
    _ < N := hheight i
  have hs : |x * s (i + 2) + y * s (i + 1)| < (σ.denominator : ℤ) := by
    rw [← hNσ] at hcoeff
    exact_mod_cast hcoeff
  have hpair := pair_form_separation σ (hl (i + 1)).ne' (hl (i + 2)).ne' href.ne' hD
    (haff (i + 1)) (haff (i + 2)) hs (hnozero i x y hxn)
  rw [hNσ] at hpair
  have hrel : (1 / (2 * N)) / factor i = (1 / (2 * factor i)) * N^(-1 : ℝ) := by
    rw [Real.rpow_neg_one]
    ring
  change (1 / (2 * N)) / factor i < _ at hpair
  rw [hrel] at hpair
  have hq : N^(1 + b) ≤ (W : ℝ) := Nat.le_ceil _
  have hq₀ : 0 < N^(1 + b) := Real.rpow_pos_of_pos hN₀ _
  calc
    _ ≤ 2 * l (i + 2) / N^(1 + b) :=
      div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (hl (i + 2)).le) hq₀ hq
    _ = 2 * l (i + 2) * N^(-(1 + b)) := by rw [Real.rpow_neg hN₀.le, div_eq_mul_inv]
    _ ≤ _ := ((hgap i).trans hpair).le

end Erdos269Proof.DependentTriple

end

/- Inlined local module DependentTripleFocalRepresented. -/
section



/-! Polynomial bounds on every coefficient of the represented return. -/

namespace Erdos269Proof.DependentTriple

open Filter

theorem eventually_prime_represented_return (p : Fin 3 → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    {a b c : ℤ} (hc : c ≠ 0)
    (hrel : (a : ℝ)/Real.log (p 0) + (b : ℝ)/Real.log (p 1) + (c : ℝ)/Real.log (p 2) = 0)
    {b₀ : ℝ} (hb : 0 < b₀) (hb' : b₀ < 1/20) :
    let l := fun i : Fin 3 => Real.log (p i)
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℝ in atTop, ∀ s : ConvergentScale (l 0 / l 1), (s.denominator : ℝ) = N →
      ∃ E B C : Fin 3 → ℤ,
        l 0 * N^(1-10*b₀) ≤ (E 0 : ℝ)*l 0 ∧
        (∀ i, |(E i : ℝ)*l i| ≤ K*N^(1-b₀)) ∧
        (∀ i, |(E i : ℝ)*l i - (E 0 : ℝ)*l 0| ≤ K*N^(-b₀)) ∧
        (∀ i, |(B i : ℝ)| ≤ K*N^(1-b₀) ∧ |(C i : ℝ)| ≤ K*N^(1-b₀)) ∧
        ∀ i, |(E i : ℝ)*l i - (B i : ℝ)*l (i+1) - (C i : ℝ)*l (i+2)| ≤ K*N^(-1-b₀) := by
  intro l
  have hl (i : Fin 3) : 0 < l i := Real.log_pos (by exact_mod_cast (hp i).one_lt)
  let L := 1 + ∑ i : Fin 3, (l i + 1/l i)
  have hL₁ : 1 ≤ L := le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => by positivity))
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hlogs (i : Fin 3) : l i ≤ L ∧ 1/l i ≤ L := by
    have h := Finset.single_le_sum (f := fun j => l j + 1/l j)
      (fun j (_ : j ∈ Finset.univ) => by positivity) (Finset.mem_univ i)
    have hpinv : 0 < 1/l i := one_div_pos.mpr (hl i)
    dsimp [L]
    constructor <;> linarith only [h, hl i, hpinv]
  obtain ⟨r, t, haff⟩ := reciprocal_affine_clock_ratios l hl hrel
  have hnonzero (i : Fin 3) (x y : ℤ) (hx : x ≠ 0) :
      (x : ℝ)*l (i+1) + (y : ℝ)*l (i+2) ≠ 0 := by
    intro h
    have hne : i+1 ≠ i+2 := by fin_cases i <;> decide
    exact hx (pair_log_coefficients_zero (hp (i+1)) (hp (i+2)) (hinj.ne hne) h).1
  let K := 4*L^2
  have hK : 0 < K := by positivity
  have hKL : 2*L ≤ K := by nlinarith [mul_le_mul_of_nonneg_left hL₁ hL.le]
  have hLK : L ≤ K := (by linarith only [hL] : L ≤ 2*L).trans hKL
  have hK₁ : 1 ≤ K := hL₁.trans hLK
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_represented_return l hl hc (hl 0) r t haff hnonzero hb hb',
    eventually_ge_atTop (1 : ℝ)] with N hreturn hN
  intro s hs
  obtain ⟨E, B, C, hE₁, hE₂, hgap, hB, hR⟩ := hreturn s hs
  let M := ⌊N^(1-b₀)⌋₊
  let Q := ⌈N^b₀⌉₊
  let W := ⌈N^(1+b₀)⌉₊
  have hN₀ := zero_lt_one.trans_le hN
  have hEpos : 0 < E 0 := lt_of_le_of_lt (by positivity : (0 : ℤ) ≤ (⌊N^(1-10*b₀)⌋₊ : ℕ)) hE₁
  have hElo : N^(1-10*b₀) ≤ (E 0 : ℝ) :=
    (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast (show (⌊N^(1-10*b₀)⌋₊ : ℤ) + 1 ≤ E 0 by omega))
  have hEhi : (E 0 : ℝ) ≤ N^(1-b₀) :=
    (by exact_mod_cast hE₂ : (E 0 : ℝ) ≤ M).trans (Nat.floor_le (by positivity))
  have hQ : N^b₀ ≤ (Q : ℝ) := Nat.le_ceil _
  have hW : N^(1+b₀) ≤ (W : ℝ) := Nat.le_ceil _
  have hbound (x t : ℝ) (m : ℕ) (hx : 0 ≤ x) (hx' : x ≤ L) (hm : N^t ≤ (m : ℝ)) :
      x / (m : ℝ) ≤ L * N^(-t) := calc
    _ ≤ L / (m : ℝ) := div_le_div_of_nonneg_right hx' ((by positivity : 0 ≤ N^t).trans hm)
    _ ≤ L / N^t := div_le_div_of_nonneg_left hL.le (by positivity) hm
    _ = _ := by rw [Real.rpow_neg hN₀.le, div_eq_mul_inv]
  have hGap (i : Fin 3) : |(E i : ℝ)*l i - (E 0 : ℝ)*l 0| ≤ L*N^(-b₀) := by
    have h₂ (j : Fin 2) := (hgap j).le.trans (hbound (l j.succ) b₀ Q (hl _).le (hlogs _).1 hQ)
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [sub_self, abs_zero]; positivity
    · simpa only [abs_sub_comm] using h₂ j
  have hResidual (i : Fin 3) : |(E i : ℝ)*l i - (B i : ℝ)*l (i+1) - (C i : ℝ)*l (i+2)| ≤ L*N^(-1-b₀) := by
    have he := (hR i).le.trans (hbound (l (i+2)) (1+b₀) W (hl _).le (hlogs _).1 hW)
    simpa only [show -(1+b₀) = -1-b₀ by ring] using he
  have hEref : |(E 0 : ℝ)*l 0| ≤ L*N^(1-b₀) := by
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul hEhi (hlogs 0).1 (hl 0).le (by positivity)).trans_eq (mul_comm _ _)
  have hEall (i : Fin 3) : |(E i : ℝ)*l i| ≤ 2*L*N^(1-b₀) := by
    have h := abs_sub_le ((E i : ℝ)*l i) ((E 0 : ℝ)*l 0) 0
    simp only [sub_zero] at h
    have hpow := Real.rpow_le_rpow_of_exponent_le hN (by linarith : -b₀ ≤ 1-b₀)
    linarith only [h, (hGap i).trans (mul_le_mul_of_nonneg_left hpow hL.le), hEref]
  have hB' (i : Fin 3) : |(B i : ℝ)| ≤ N^(1-b₀) :=
    (by exact_mod_cast hB i : |(B i : ℝ)| ≤ M).trans (Nat.floor_le (by positivity))
  have hC (i : Fin 3) : |(C i : ℝ)| ≤ K*N^(1-b₀) := by
    let X := (E i : ℝ)*l i - (B i : ℝ)*l (i+1)
    have ht := abs_sub ((E i : ℝ)*l i) ((B i : ℝ)*l (i+1))
    have hz := abs_sub_le ((C i : ℝ)*l (i+2)) X 0
    rw [sub_zero, sub_zero, abs_sub_comm ((C i : ℝ)*l (i+2)), abs_mul, abs_of_pos (hl _)] at hz
    change |(C i : ℝ)| * l (i+2) ≤ |X - (C i : ℝ)*l (i+2)| + |X| at hz
    rw [abs_mul (B i : ℝ) (l (i+1)), abs_of_pos (hl (i+1))] at ht
    have hBterm := mul_le_mul (hB' i) (hlogs (i+1)).1 (hl _).le (by positivity : 0 ≤ N^(1-b₀))
    have hpow := Real.rpow_le_rpow_of_exponent_le hN (by linarith : -1-b₀ ≤ 1-b₀)
    have hRes := (hResidual i).trans (mul_le_mul_of_nonneg_left hpow hL.le)
    have hCt : |(C i : ℝ)| * l (i+2) ≤ 4*L*N^(1-b₀) := by
      dsimp [X] at hz
      linarith only [hz, ht, hBterm, hRes, hEall i]
    calc
      _ ≤ (4*L*N^(1-b₀))/l (i+2) := (le_div_iff₀ (hl _)).mpr hCt
      _ ≤ _ := by
        rw [div_eq_mul_one_div]
        exact (mul_le_mul_of_nonneg_left (hlogs (i+2)).2 (by positivity)).trans_eq (by dsimp [K]; ring)
  refine ⟨E, B, C, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [mul_comm (l 0)] using mul_le_mul_of_nonneg_right hElo (hl 0).le
  · exact fun i => (hEall i).trans (mul_le_mul_of_nonneg_right hKL (by positivity))
  · exact fun i => (hGap i).trans (mul_le_mul_of_nonneg_right hLK (by positivity))
  · exact fun i => ⟨(hB' i).trans (le_mul_of_one_le_left (by positivity) hK₁), hC i⟩
  · exact fun i => (hResidual i).trans (mul_le_mul_of_nonneg_right hLK (by positivity))

end Erdos269Proof.DependentTriple

end
