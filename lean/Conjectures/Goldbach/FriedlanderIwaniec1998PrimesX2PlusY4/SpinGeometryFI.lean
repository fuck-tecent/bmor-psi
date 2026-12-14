import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.MiddleDispersionFI

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

/-! The lower bound on the cross product in `superGoodOffPos` can be smaller
than the upper-divisor threshold. We discard a narrow band of lattice lines
once for all small complementary divisors. -/

noncomputable def SpinTailBandFI (x : ℝ) (N : ℕ) : ℕ :=
  ⌊(N : ℝ) / Real.log x ^ 150⌋₊

noncomputable def SpinTailSmallFI (x : ℝ) :=
  Finset.Icc 1 ⌊Real.log x ^ 200000⌋₊

noncomputable def SpinTailCoreFI (x δ : ℝ) (D N : ℕ) :=
  (superGoodOffPos x δ D N).filter fun i =>
    SpinTailBandFI x N < (gCross i.1 i.2).natAbs

private lemma SpinTailThresholdScaleFI {N : ℕ} (hn : 1 ≤ (N : ℝ)) :
    (largeDThreshold N : ℝ) ≤ 4 * (N : ℝ) ^ (3 / 4 : ℝ) := by
  have hs := Real.one_le_sqrt.mpr hn
  have hc : (⌈Real.sqrt (N : ℝ)⌉₊ : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
    linarith only [hs, Nat.ceil_lt_add_one (Real.sqrt_nonneg (N : ℝ))]
  unfold largeDThreshold
  refine (Nat.floor_le (by positivity)).trans ?_
  refine (Real.rpow_le_rpow (by positivity) hc (by norm_num : (0 : ℝ) ≤ 101 / 100)).trans ?_
  refine (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 2 * Real.sqrt (N : ℝ))
    (by norm_num : (101 : ℝ) / 100 ≤ 3 / 2)).trans ?_
  rw [Real.mul_rpow (by norm_num) (by positivity), Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * (3 / 2) = 3 / 4 by norm_num]
  exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (3 : ℝ) / 2 ≤ 2)).trans_eq
      (by norm_num : (2 : ℝ) ^ (2 : ℝ) = 4)) (by positivity)

private lemma SpinTailBandLeFI {x : ℝ} (hL : 1 ≤ Real.log x) (N : ℕ) :
    SpinTailBandFI x N ≤ N := by
  apply Nat.floor_le_of_le
  exact div_le_self (by positivity) (one_le_pow₀ hL)

set_option maxHeartbeats 650000 in
lemma SpinTailBandProductFI {x : ℝ} {N u : ℕ} (hl : 16 ≤ Real.log x)
    (hbig : Real.log x ^ 804000 ≤ (N : ℝ)) (hu : u ∈ SpinTailSmallFI x) :
    (max (max 1 ⌊Real.log x ^ 8500⌋₊) (largeDThreshold N) + 1) * u ≤ SpinTailBandFI x N := by
  set L := Real.log x
  have h1 : 1 ≤ L := by linarith
  have h0 : 0 < L := by linarith
  have hn := (one_le_pow₀ h1).trans hbig
  have hq : L ^ 201000 ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hbig (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((804000 : ℕ) : ℝ) * (1 / 4) = ((201000 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at h
  have ht := SpinTailThresholdScaleFI hn
  have h3 := Real.one_le_rpow hn (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have hp : (⌊L ^ 8500⌋₊ : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
    refine (Nat.floor_le (by positivity)).trans ?_
    exact (pow_le_pow_right₀ h1 (by decide : 8500 ≤ (201000 : ℕ))).trans
      (hq.trans (Real.rpow_le_rpow_of_exponent_le hn (by norm_num)))
  have hb : ((max (max 1 ⌊L ^ 8500⌋₊) (largeDThreshold N) + 1 : ℕ) : ℝ) ≤
      5 * (N : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_max, Nat.cast_max, Nat.cast_one, ← le_sub_iff_add_le]
    exact max_le (max_le (by linarith) (by linarith)) (by linarith)
  have hu' : (u : ℝ) ≤ L ^ 200000 :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp hu).2).trans (Nat.floor_le (by positivity))
  apply Nat.le_floor
  rw [Nat.cast_mul, le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hb hu' (by positivity) (by positivity))
    (by positivity)).trans ?_
  calc
    _ = (N : ℝ) ^ (3 / 4 : ℝ) * (5 * (L ^ 200000 * L ^ 150)) := by ring
    _ ≤ (N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine le_trans ?_ hq
      rw [← pow_add, show (201000 : ℕ) = 850 + (200000 + 150) by decide, pow_add L 850]
      exact mul_le_mul_of_nonneg_right ((by linarith : 5 ≤ L).trans
        (le_self_pow₀ h1 (by decide))) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by linarith : 0 < (N : ℝ)),
      show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]

theorem SpinTailRangeFI {x : ℝ} {N : ℕ} (hl : 16 ≤ Real.log x)
    (hbig : Real.log x ^ 804000 ≤ (N : ℝ)) :
    SpinTailSmallFI x ⊆ Finset.Icc 1 (N / (largeDThreshold N + 1)) := by
  intro u hu
  refine Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hu).1, ?_⟩
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos _), Nat.mul_comm]
  exact (Nat.mul_le_mul_right u (Nat.succ_le_succ (le_max_right _ _))).trans
    ((SpinTailBandProductFI hl hbig hu).trans (SpinTailBandLeFI (by linarith) N))

theorem SpinTailThresholdFI {x : ℝ} {N u n : ℕ} (hl : 16 ≤ Real.log x)
    (hbig : Real.log x ^ 804000 ≤ (N : ℝ)) (hu : u ∈ SpinTailSmallFI x)
    (hn : SpinTailBandFI x N < n) :
    (1 < n / u ∧ ⌊Real.log x ^ 8500⌋₊ < n / u) ∧ largeDThreshold N < n / u := by
  have h := (Nat.le_div_iff_mul_le (show 0 < u from (Finset.mem_Icc.mp hu).1)).mpr
    ((SpinTailBandProductFI hl hbig hu).trans hn.le)
  exact ⟨max_lt_iff.mp (max_lt_iff.mp (Nat.lt_of_succ_le h)).1,
    (max_lt_iff.mp (Nat.lt_of_succ_le h)).2⟩

private lemma SpinTailBandCardFI {x δ : ℝ} {D N : ℕ} (hl : 16 ≤ Real.log x)
    (hbig : Real.log x ^ 804000 ≤ (N : ℝ))
    (hd : 1 ≤ D) (hdn : D ≤ N) (hn : N ≤ 2 * D) :
    (((superGoodOffPos x δ D N \ SpinTailCoreFI x δ D N).card : ℝ)) ≤
      270 * (N : ℝ) * ((N : ℝ) / Real.log x ^ 150) := by
  let S := superGoodOffPos x δ D N \ SpinTailCoreFI x δ D N
  let B := SpinTailBandFI x N
  have h1 : 1 ≤ Real.log x := by linarith
  have hB : 1 ≤ B := by
    apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ (by positivity), one_mul]
    exact (pow_le_pow_right₀ h1 (by decide : (150 : ℕ) ≤ 804000)).trans hbig
  have hmaps : ∀ i ∈ S, gCross i.1 i.2 ∈ Finset.Icc (-(B : ℤ)) (B : ℤ) := by
    intro i hi
    obtain ⟨hs, he⟩ := Finset.mem_sdiff.mp hi
    have h : (gCross i.1 i.2).natAbs ≤ B :=
      le_of_not_gt fun h => he (Finset.mem_filter.mpr ⟨hs, h⟩)
    exact Finset.mem_Icc.mpr (abs_le.mp (by rw [← Int.natCast_natAbs]; exact_mod_cast h))
  change (S.card : ℝ) ≤ _
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
  calc
    _ ≤ ∑ _c ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), 90 * (N : ℝ) := by
      refine Finset.sum_le_sum fun c _ => ?_
      refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (card_gCross_eq_le hd hdn hn c)
      intro i hi
      obtain ⟨hi', hi''⟩ := Finset.mem_filter.mp hi
      have hg := (Finset.mem_sdiff.mp hi').1
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).1, hi''⟩
    _ ≤ 270 * (N : ℝ) * (B : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, Int.card_Icc,
        show ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2 * B + 1 by omega]
      push_cast
      have hb : (1 : ℝ) ≤ B := by exact_mod_cast hB
      linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) N)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity)

lemma SpinTailCoefFI {x : ℝ} {D N k M₀ M₁ : ℕ}
    (hx : 0 < x) (hl : 16 ≤ Real.log x) (hd : 1 ≤ D) (hdn : D ≤ N) (hn : N ≤ 2 * D)
    (hm : N * M₁ ≤ ⌊x⌋₊) {α : ℕ → ℝ} (ha : ∀ n, |α n| ≤ 1)
    {i : GaussianInt × GaussianInt} (hi : i ∈ midBoxFI D N) :
    |midCoefFI x k M₀ M₁ α i| ≤ midScaleFI x N * (200 * Real.log x) := by
  obtain ⟨hz, hy⟩ := Finset.mem_product.mp hi
  obtain ⟨ha', h16, _⟩ := mid_smoothing_params hl
  have hl' : 0 < Real.log x := by linarith
  have hs := mid_rad_scale hx (hd.trans hdn) hm
  have hlog : Real.log (2 / (1 / (Real.log x) ^ 44)) ≤ 50 * Real.log x := by
    rw [div_div_eq_mul_div, div_one, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9, Real.log_le_sub_one_of_pos hl']
  unfold midCoefFI
  rw [abs_mul, abs_mul]
  refine (mul_le_mul (mul_le_mul (ha _) (ha _) (abs_nonneg _) zero_le_one)
    (abs_archMain_le_of_mem_gBoxAll ha' (h16.trans (by norm_num)) hd hn hz hy)
    (abs_nonneg _) (by norm_num)).trans ?_
  calc
    _ = Real.sqrt (2 * (M₁ : ℝ)) / Real.sqrt N *
        (2 * Real.log (2 / (1 / (Real.log x) ^ 44))) := by ring
    _ ≤ Real.sqrt (2 * (M₁ : ℝ)) / Real.sqrt N * (2 * (50 * Real.log x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (by norm_num)) (by positivity)
    _ ≤ _ := (mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq (by ring)

noncomputable def SpinTailMassFI (x : ℝ) (i : GaussianInt × GaussianInt) : ℝ :=
  2 * Real.log x ^ 2 * ((gCross i.1 i.2).natAbs.divisors.card : ℝ) ^ 2

lemma SpinTailMassNonnegFI (x : ℝ) (i : GaussianInt × GaussianInt) :
    0 ≤ SpinTailMassFI x i := by unfold SpinTailMassFI; positivity

set_option maxHeartbeats 650000 in
lemma SpinTailBandSumFI {x δ : ℝ} {D N k M₀ M₁ : ℕ}
    (hx : 0 < x) (hl : 10 ^ 16 ≤ Real.log x) (hbig : Real.log x ^ 804000 ≤ (N : ℝ))
    (hd : 1 ≤ D) (hdn : D ≤ N) (hn : N ≤ 2 * D) (hm : N * M₁ ≤ ⌊x⌋₊)
    {α : ℕ → ℝ} (ha : ∀ n, |α n| ≤ 1) :
    ∑ i ∈ superGoodOffPos x δ D N \ SpinTailCoreFI x δ D N,
      |midCoefFI x k M₀ M₁ α i * SpinTailMassFI x i| ≤ 1 / 128 * midBudgetFI x N := by
  set L := Real.log x
  have hl' : 16 ≤ L := by linarith
  have h1 : 1 ≤ L := by linarith
  have h0 : 0 < L := by linarith
  have hn' : (0 : ℝ) < N := by exact_mod_cast hd.trans hdn
  have hs : 0 ≤ midScaleFI x N := by unfold midScaleFI; positivity
  let S := superGoodOffPos x δ D N \ SpinTailCoreFI x δ D N
  calc
    _ ≤ ∑ _i ∈ S, midScaleFI x N * (200 * L) * (2 * L ^ 2 * (L ^ 40) ^ 2) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hg := (Finset.mem_sdiff.mp hi).1
      have ht : ((gCross i.1 i.2).natAbs.divisors.card : ℝ) ≤ L ^ 40 :=
        (Nat.cast_le.mpr (Finset.mem_filter.mp hg).2.1).trans (Nat.floor_le (by positivity))
      rw [abs_mul, abs_of_nonneg (SpinTailMassNonnegFI x i)]
      exact mul_le_mul (SpinTailCoefFI hx hl' hd hdn hn hm ha
        (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).1)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht 2) (by positivity))
        (SpinTailMassNonnegFI x i) (by positivity)
    _ ≤ 270 * (N : ℝ) * (N / L ^ 150) *
        (midScaleFI x N * (200 * L) * (2 * L ^ 2 * (L ^ 40) ^ 2)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (SpinTailBandCardFI hl' hbig hd hdn hn) (by positivity)
    _ = ((N : ℝ) * Real.sqrt x) * (108000 / L ^ 67) := by
      unfold midScaleFI
      field_simp
      ring
    _ ≤ ((N : ℝ) * Real.sqrt x) * (1 / (128 * 576 * L ^ 42)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,
        show L ^ 67 = L ^ 25 * L ^ 42 by rw [← pow_add], ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((by linarith only [hl] :
        (108000 : ℝ) * (128 * 576) ≤ L).trans (le_self_pow₀ h1 (by decide))) (by positivity)
    _ = _ := by unfold midBudgetFI; ring

lemma SpinTailEventualSizeFI {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in Filter.atTop, 16 ≤ x ∧ 10 ^ 16 ≤ Real.log x ∧
      Real.log x ^ 804000 ≤ (⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ : ℝ) := by
  have ha : (0 : ℝ) < 1 / 4 + δ := by positivity
  have ho := isLittleO_log_rpow_rpow_atTop ((804000 : ℕ) : ℝ) ha
  filter_upwards [Filter.eventually_ge_atTop 16,
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (10 ^ 16)),
    (tendsto_rpow_atTop ha).eventually (Filter.eventually_ge_atTop 2),
    ho.bound (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx hl hx2 hb
  refine ⟨hx, hl, ?_⟩
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ Real.log x) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), Real.rpow_natCast] at hb
  linarith only [hb, hx2, Nat.lt_floor_add_one (x ^ ((1 : ℝ) / 4 + δ))]

/-- The same exceptional set pays for every small complementary divisor.
The mass already allows both the original and the extended kernel. -/
theorem SpinTailBudgetFI (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 40) :
    ∃ X : ℝ, 16 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      ∀ (D N M₀ M₁ k : ℕ) (α : ℕ → ℝ),
        ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ D →
        D ≤ N → N ≤ 2 * D → N ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ →
        1 ≤ M₀ → M₀ ≤ M₁ → M₁ ≤ 2 * M₀ → N * M₁ ≤ ⌊x⌋₊ →
        x / (2 * (Real.log x) ^ 8) ≤ (D : ℝ) * M₀ →
        k ≤ twoAdicCutoffK x → (∀ n, |α n| ≤ 1) →
        ∑ i ∈ midBoxFI D N \ SpinTailCoreFI x δ D N,
          |midCoefFI x k M₀ M₁ α i * SpinTailMassFI x i| ≤ 1 / 64 * midBudgetFI x N := by
  obtain ⟨X, hX, hoff⟩ := sum_off_superGood_tau_sq_le δ hδ hδ'
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.1 (SpinTailEventualSizeFI hδ)
  refine ⟨max X Y, hX.trans (le_max_left _ _), ?_⟩
  intro x hx D N M₀ M₁ k α hd hdn hn hn' hm₀ hm₁ hm₂ hm hlo hk ha
  obtain ⟨hxX, hxY⟩ := max_le_iff.mp hx
  obtain ⟨hx16, hl, hbig⟩ := hY x hxY
  have h0 : 0 < x := by linarith
  have hd' : 1 ≤ D := le_trans (Nat.le_floor
    (by rw [Nat.cast_one]; exact Real.one_le_rpow (by linarith) (by positivity))) hd
  have hoff' := hoff x hxX D N M₀ M₁ k α (SpinTailMassFI x)
    hd hdn hn hn' hm₀ hm₁ hm₂ hm hlo hk ha
    (fun i hi => by simp [SpinTailMassFI, hi])
    (fun i _ => (abs_of_nonneg (SpinTailMassNonnegFI x i)).le)
  have hs := SpinTailBandSumFI (δ := δ) (k := k) (M₀ := M₀) h0 hl
    (hbig.trans (Nat.cast_le.mpr (hd.trans hdn))) hd' hdn hn hm ha
  have hsub : superGoodOffPos x δ D N ⊆ midBoxFI D N :=
    fun _ hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
  have hc : SpinTailCoreFI x δ D N ⊆ superGoodOffPos x δ D N := Finset.filter_subset _ _
  rw [Finset.sum_sdiff_eq_sub (hc.trans hsub)]
  rw [Finset.sum_sdiff_eq_sub hsub] at hoff'
  rw [Finset.sum_sdiff_eq_sub hc] at hs
  unfold midCoefFI midBudgetFI at *
  linarith only [hoff', hs]

noncomputable def SpinTailBoxFI (D N E : ℕ) :=
  ((gBoxAll D N).filter (SpinLowFI E)) ×ˢ ((gBoxAll D N).filter (SpinLowFI E))

/-- The size tests are gone. Membership in the divisor set makes the
zero-determinant term vanish even on the full product. -/
noncomputable def SpinTailLocalFI (x : ℝ) (u : ℕ) (a b : GaussianInt) : ℝ :=
  let n := (gCross a b).natAbs
  let d := n / u
  if u ∈ n.divisors ∧ d ∈ (qClean a b).divisors then
    (∏ p ∈ oddPrimesLe (P0Clean x) \ d.primeFactors, localF2NonJac (P0Clean x) a b p) *
      jacWeight d
  else 0

noncomputable def SpinTailPhaseFI (x : ℝ) (N u E : ℕ) (a b : GaussianInt) : ℝ :=
  if hu : 0 < u then
    (SpinCellWeightFI x N u E hu (SpinIndexFI (SpinModulusFI u E) a b) : ℝ) *
      (gSpin a : ℝ) * (gSpin b : ℝ)
  else 0

noncomputable def SpinTailKernelFI (x : ℝ) (N u E : ℕ) (a b : GaussianInt) : ℝ :=
  SpinTailLocalFI x u a b * SpinTailPhaseFI x N u E a b

private lemma SpinTailValuationFI {n : ℕ} (hn : n ≠ 0) {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime) :
    ∏ p ∈ P, (padicValNat p n + 1) ≤ n.divisors.card := by
  have hc : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.card_divisors hn
  rw [hc]
  calc
    _ = ∏ p ∈ P, (n.factorization p + 1) := by
      refine Finset.prod_congr rfl fun p h => ?_
      rw [Nat.factorization_def n (hp p h), ← Nat.padicValNat_def]
    _ = ∏ p ∈ P ∩ n.primeFactors, (n.factorization p + 1) := by
      symm
      refine Finset.prod_subset Finset.inter_subset_left fun p h he => ?_
      have hnd : ¬p ∣ n := fun hd =>
        he (Finset.mem_inter.mpr ⟨h, Nat.mem_primeFactors.mpr ⟨hp p h, hd, hn⟩⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hnd, zero_add]
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right
      (fun _ _ _ => Nat.succ_pos _)

lemma SpinTailLocalBoundFI {x : ℝ} {a b : GaussianInt} (ha : IsPrimitive a)
    (hb : IsPrimitive b) (u : ℕ) :
    |SpinTailLocalFI x u a b| ≤ ((gCross a b).natAbs.divisors.card : ℝ) := by
  unfold SpinTailLocalFI
  dsimp only
  split
  · rename_i h
    let d := (gCross a b).natAbs / u
    let S := oddPrimesLe (P0Clean x) \ d.primeFactors
    have hp (p : ℕ) (hs : p ∈ S) := mem_oddPrimesLe_iff.mp (Finset.mem_sdiff.mp hs).1
    have ht : |∏ p ∈ S, localF2NonJac (P0Clean x) a b p| ≤
        ((gCross a b).natAbs.divisors.card : ℝ) := by
      rw [Finset.abs_prod]
      refine (Finset.prod_le_prod₀ (fun p _ => abs_nonneg _) (fun p hs =>
        abs_localF2NonJac_le_padicVal_add_one (hp p hs).1 (hp p hs).2.1 (hp p hs).2.2 ha hb)).trans ?_
      exact_mod_cast SpinTailValuationFI (Nat.mem_divisors.mp h.1).2 (P := S)
        (fun p hs => (hp p hs).1)
    have hw : |jacWeight d| ≤ 1 := by
      unfold jacWeight
      rw [Finset.abs_prod]
      apply Finset.prod_le_one₀ (fun p _ => abs_nonneg _)
      intro p hs
      have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hs).pos
      rw [abs_le]
      constructor <;> linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) h1,
        (by positivity : (0 : ℝ) ≤ 1 / p)]
    rw [abs_mul]
    exact (mul_le_mul ht hw (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  · rw [abs_zero]; positivity

lemma SpinTailPhaseBoundFI (x : ℝ) (N u E : ℕ) (a b : GaussianInt) :
    |SpinTailPhaseFI x N u E a b| ≤ 1 := by
  have hg (z : GaussianInt) : |(gSpin z : ℝ)| ≤ 1 := by
    unfold gSpin
    rcases jacobiSym.trichotomy z.im z.re.natAbs with h | h | h <;> rw [h] <;> norm_num
  unfold SpinTailPhaseFI
  split
  · rename_i hu
    rw [abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul (SpinCellWeightBoundFI x N u E hu _) (hg a)
      (abs_nonneg _) zero_le_one) (hg b) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  · norm_num

private lemma SpinTailDivisorSumFI (n : ℕ) (U : Finset ℕ) (f : ℕ → ℝ)
    (hs : ∀ u, u ∉ n.divisors → f u = 0)
    (hb : ∀ u, |f u| ≤ (n.divisors.card : ℝ)) :
    ∑ u ∈ U, |f u| ≤ (n.divisors.card : ℝ) ^ 2 := by
  calc
    _ = ∑ u ∈ U ∩ n.divisors, |f u| := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun u hu he => ?_
      rw [hs u (fun h => he (Finset.mem_inter.mpr ⟨hu, h⟩)), abs_zero]
    _ ≤ ∑ _u ∈ n.divisors, (n.divisors.card : ℝ) := by
      refine (Finset.sum_le_sum (fun u _ => hb u)).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun _ _ _ => Nat.cast_nonneg _)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, sq]

lemma SpinTailKernelSumFI {x : ℝ} {D N : ℕ} (E : ℕ) {i : GaussianInt × GaussianInt}
    (hi : i ∈ midBoxFI D N) (U : Finset ℕ) :
    ∑ u ∈ U, |SpinTailKernelFI x N u E i.1 i.2| ≤
      ((gCross i.1 i.2).natAbs.divisors.card : ℝ) ^ 2 := by
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hi
  refine SpinTailDivisorSumFI _ U _ ?_ ?_
  · intro u hu
    simp [SpinTailKernelFI, SpinTailLocalFI, hu]
  · intro u
    rw [SpinTailKernelFI, abs_mul]
    exact (mul_le_mul (SpinTailLocalBoundFI (mem_gBoxAll_iff.mp ha).1
      (mem_gBoxAll_iff.mp hb).1 u) (SpinTailPhaseBoundFI x N u E _ _)
      (abs_nonneg _) (by positivity)).trans_eq (mul_one _)

lemma SpinTailOriginalSumFI {x δ : ℝ} {D N : ℕ} {i : GaussianInt × GaussianInt}
    (hi : i ∈ superGoodOffPos x δ D N) (U : Finset ℕ) :
    ∑ u ∈ U, |spinSummandFI x N u i.1 i.2| ≤
      ((gCross i.1 i.2).natAbs.divisors.card : ℝ) ^ 2 := by
  have hcut := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2.1
  have hc := Int.natAbs_ne_zero.mpr (abs_pos.mp (lt_of_le_of_lt (Int.natCast_nonneg _) hcut))
  refine SpinTailDivisorSumFI _ U _ ?_ (spinSummandBoundFI hi)
  intro u hu
  have hnd : ¬ u ∣ (gCross i.1 i.2).natAbs :=
    fun hd => hu (Nat.mem_divisors.mpr ⟨hd, hc⟩)
  simp [spinSummandFI, hnd]

theorem SpinTailKernelEqFI {x δ : ℝ} {D N u E : ℕ} {i : GaussianInt × GaussianInt}
    (hl : 16 ≤ Real.log x) (hbig : Real.log x ^ 804000 ≤ (N : ℝ))
    (hi : i ∈ SpinTailCoreFI x δ D N) (hu : u ∈ SpinTailSmallFI x)
    (ha : SpinLowFI E i.1) (hb : SpinLowFI E i.2) :
    spinSummandFI x N u i.1 i.2 = SpinTailKernelFI x N u E i.1 i.2 := by
  obtain ⟨hg, hband⟩ := Finset.mem_filter.mp hi
  have hc : (gCross i.1 i.2).natAbs ≠ 0 := (Nat.zero_le _ |>.trans_lt hband).ne'
  have ht := SpinTailThresholdFI hl hbig hu hband
  have hu' : 0 < u := (Finset.mem_Icc.mp hu).1
  let n := (gCross i.1 i.2).natAbs
  have he : (u ∈ n.divisors ∧ n / u ∈ (qClean i.1 i.2).divisors) ↔
      (u ∣ n ∧ n / u ∈ upperDivisorsFI x N i.1 i.2) :=
    ⟨fun h => ⟨(Nat.mem_divisors.mp h.1).1, Finset.mem_filter.mpr ⟨h.2, ht⟩⟩,
      fun h => ⟨Nat.mem_divisors.mpr ⟨h.1, hc⟩, (Finset.mem_filter.mp h.2).1⟩⟩
  unfold SpinTailKernelFI SpinTailLocalFI
  dsimp only
  by_cases h : u ∣ n ∧ n / u ∈ upperDivisorsFI x N i.1 i.2
  · obtain ⟨ha', hb'⟩ := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).1
    have hp := (mem_gBoxAll_iff.mp ha').1
    have hq := (mem_gBoxAll_iff.mp hb').1
    obtain ⟨hn, hm⟩ := upperDivisorsFI_nonzero h.2 hq
    obtain ⟨s⟩ := reducedSpinPair_nonempty hp hq hn hm
    have hgle := s.g_le hg
    rw [s.hg] at hgle
    have hcell : SpinCellFI x N u E (SpinIndexFI (SpinModulusFI u E) i.1 i.2) i.1 i.2 :=
      ⟨⟨hp, hq, h.1, h.2, hgle⟩, ha, hb, rfl⟩
    rw [ite_eq_left (he.mpr h)]
    unfold spinSummandFI SpinTailPhaseFI
    dsimp only
    rw [ite_eq_left h.1, dite_eq_left hu', hcell.Separate hu', Int.cast_mul, Int.cast_mul]
  · have heq : spinSummandFI x N u i.1 i.2 = complementaryJacobiFI x N u i.1 i.2 :=
      (complementaryJacobiFI_eq_spin hg u).symm
    rw [ite_eq_right (mt he.mp h), zero_mul, heq]
    exact ite_eq_right h

private noncomputable def SpinTailDiffFI (x δ : ℝ) (D N E u : ℕ) (i : GaussianInt × GaussianInt) : ℝ :=
  (if i ∈ SpinLowPairsFI x δ D N E then spinSummandFI x N u i.1 i.2 else 0) -
  (if i ∈ SpinTailBoxFI D N E then SpinTailKernelFI x N u E i.1 i.2 else 0)

private lemma SpinTailDiffZeroFI {x δ : ℝ} {D N u E : ℕ} {i : GaussianInt × GaussianInt}
    (hl : 16 ≤ Real.log x) (hbig : Real.log x ^ 804000 ≤ (N : ℝ))
    (hi : i ∈ SpinTailCoreFI x δ D N) (hu : u ∈ SpinTailSmallFI x) :
    SpinTailDiffFI x δ D N E u i = 0 := by
  have hg := (Finset.mem_filter.mp hi).1
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).1
  unfold SpinTailDiffFI
  simp only [SpinLowPairsFI, SpinTailBoxFI, Finset.mem_filter, hg, Finset.mem_product, ha, hb,
    true_and]
  split
  · rename_i h
    exact sub_eq_zero.mpr (SpinTailKernelEqFI hl hbig hi hu h.1 h.2)
  · exact sub_self _

private lemma SpinTailDiffBoundFI {x δ : ℝ} {D N E : ℕ} {i : GaussianInt × GaussianInt}
    (hl : 16 ≤ Real.log x) (hi : i ∈ midBoxFI D N) (U : Finset ℕ) :
    ∑ u ∈ U, |SpinTailDiffFI x δ D N E u i| ≤ SpinTailMassFI x i := by
  let T : ℝ := ((gCross i.1 i.2).natAbs.divisors.card : ℝ) ^ 2
  have hf : ∑ u ∈ U, |if i ∈ SpinLowPairsFI x δ D N E then
      spinSummandFI x N u i.1 i.2 else 0| ≤ T := by
    by_cases h : i ∈ SpinLowPairsFI x δ D N E
    · simp only [ite_eq_left h]
      exact SpinTailOriginalSumFI (Finset.mem_filter.mp h).1 U
    · simp only [ite_eq_right h, abs_zero, Finset.sum_const_zero]
      unfold T
      positivity
  have hg : ∑ u ∈ U, |if i ∈ SpinTailBoxFI D N E then
      SpinTailKernelFI x N u E i.1 i.2 else 0| ≤ T := by
    by_cases h : i ∈ SpinTailBoxFI D N E
    · simp only [ite_eq_left h]
      exact SpinTailKernelSumFI E hi U
    · simp only [ite_eq_right h, abs_zero, Finset.sum_const_zero]
      unfold T
      positivity
  unfold SpinTailDiffFI
  refine (Finset.sum_le_sum (fun u _ => abs_sub _ _)).trans ?_
  rw [Finset.sum_add_distrib]
  refine (add_le_add hf hg).trans ?_
  rw [← two_mul]
  have h1 : 1 ≤ Real.log x := by linarith
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ h1))
    (by unfold T; positivity)

noncomputable def SpinTailOldSumFI (x δ : ℝ) (D N M₀ M₁ k E : ℕ) (α : ℕ → ℝ) (u : ℕ) :=
  ∑ i ∈ SpinLowPairsFI x δ D N E,
    midCoefFI x k M₀ M₁ α i * spinSummandFI x N u i.1 i.2

noncomputable def SpinTailNewSumFI (x : ℝ) (D N M₀ M₁ k E : ℕ) (α : ℕ → ℝ) (u : ℕ) :=
  ∑ i ∈ SpinTailBoxFI D N E,
    midCoefFI x k M₀ M₁ α i * SpinTailKernelFI x N u E i.1 i.2

private lemma SpinTailDiffSumFI (x δ : ℝ) (D N M₀ M₁ k E : ℕ) (α : ℕ → ℝ) (u : ℕ) :
    SpinTailOldSumFI x δ D N M₀ M₁ k E α u - SpinTailNewSumFI x D N M₀ M₁ k E α u =
      ∑ i ∈ midBoxFI D N, midCoefFI x k M₀ M₁ α i * SpinTailDiffFI x δ D N E u i := by
  have ho : SpinLowPairsFI x δ D N E ⊆ midBoxFI D N := by
    intro i hi
    have hg := (Finset.mem_filter.mp hi).1
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).1
  have hn : SpinTailBoxFI D N E ⊆ midBoxFI D N := by
    intro i hi
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hi
    exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp hb).1⟩
  unfold SpinTailDiffFI SpinTailOldSumFI SpinTailNewSumFI
  simp only [mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr ho, Finset.inter_eq_right.mpr hn]

theorem SpinTailComparisonFI {x δ : ℝ} {D N : ℕ} (M₀ M₁ k E : ℕ) (α : ℕ → ℝ)
    (hl : 16 ≤ Real.log x) (hbig : Real.log x ^ 804000 ≤ (N : ℝ))
    {U : Finset ℕ} (hu : U ⊆ SpinTailSmallFI x) :
    ∑ u ∈ U, |SpinTailOldSumFI x δ D N M₀ M₁ k E α u - SpinTailNewSumFI x D N M₀ M₁ k E α u| ≤
      ∑ i ∈ midBoxFI D N \ SpinTailCoreFI x δ D N,
        |midCoefFI x k M₀ M₁ α i * SpinTailMassFI x i| := by
  let A := midCoefFI x k M₀ M₁ α
  let F := SpinTailDiffFI x δ D N E
  let S := midBoxFI D N \ SpinTailCoreFI x δ D N
  calc
    _ ≤ ∑ u ∈ U, ∑ i ∈ midBoxFI D N, |A i * F u i| := by
      refine Finset.sum_le_sum fun u _ => ?_
      rw [SpinTailDiffSumFI]
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ S, ∑ u ∈ U, |A i * F u i| := by
      rw [Finset.sum_comm]
      symm
      apply Finset.sum_subset Finset.sdiff_subset
      intro i hi he
      have hc : i ∈ SpinTailCoreFI x δ D N :=
        Classical.byContradiction fun h => he (Finset.mem_sdiff.mpr ⟨hi, h⟩)
      apply Finset.sum_eq_zero
      intro u h
      have hz : F u i = 0 := SpinTailDiffZeroFI hl hbig hc (hu h)
      rw [hz, mul_zero, abs_zero]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i hi => ?_
      simp only [abs_mul, ← Finset.mul_sum]
      rw [abs_of_nonneg (SpinTailMassNonnegFI x i)]
      exact mul_le_mul_of_nonneg_left (SpinTailDiffBoundFI hl (Finset.mem_sdiff.mp hi).1 U)
        (abs_nonneg _)

/-- Loss in simultaneously dropping the super-good restriction and all
three size tests. Uniform in the low-coordinate cutoff and every subrange. -/
theorem SpinTailErrorFI (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 40) :
    ∃ X : ℝ, 16 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      ∀ (D N M₀ M₁ k : ℕ) (α : ℕ → ℝ),
        ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ D →
        D ≤ N → N ≤ 2 * D → N ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ →
        1 ≤ M₀ → M₀ ≤ M₁ → M₁ ≤ 2 * M₀ → N * M₁ ≤ ⌊x⌋₊ →
        x / (2 * (Real.log x) ^ 8) ≤ (D : ℝ) * M₀ →
        k ≤ twoAdicCutoffK x → (∀ n, |α n| ≤ 1) →
        ∀ (E : ℕ) (U : Finset ℕ), U ⊆ SpinTailSmallFI x →
          ∑ u ∈ U, |SpinTailOldSumFI x δ D N M₀ M₁ k E α u -
            SpinTailNewSumFI x D N M₀ M₁ k E α u| ≤ 1 / 64 * midBudgetFI x N := by
  obtain ⟨X, hX, herr⟩ := SpinTailBudgetFI δ hδ hδ'
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.1 (SpinTailEventualSizeFI hδ)
  refine ⟨max X Y, hX.trans (le_max_left _ _), ?_⟩
  intro x hx D N M₀ M₁ k α hd hdn hn hn' hm₀ hm₁ hm₂ hm hlo hk ha E U hu
  obtain ⟨hxX, hxY⟩ := max_le_iff.mp hx
  obtain ⟨_, hl, hbig⟩ := hY x hxY
  have he := herr x hxX D N M₀ M₁ k α hd hdn hn hn' hm₀ hm₁ hm₂ hm hlo hk ha
  exact (SpinTailComparisonFI M₀ M₁ k E α (by linarith only [hl])
    (hbig.trans (Nat.cast_le.mpr (hd.trans hdn))) hu).trans he

private lemma SpinTailCellSumFI (x : ℝ) (N u E : ℕ) (hu : 0 < u)
    (α : ℕ → ℝ) (a b : GaussianInt) (W : ℝ) :
    α a.norm.toNat * α b.norm.toNat * W * SpinTailKernelFI x N u E a b =
      ∑ j ∈ SpinClassesFI u E hu, (SpinCellWeightFI x N u E hu j : ℝ) *
        ((if decide (0 ≤ gCross a b) = j.1 then W * SpinTailLocalFI x u a b else 0) *
          SpinSingleWeightFI j.2.1 α a * SpinSingleWeightFI j.2.2 α b) := by
  have : NeZero (SpinModulusFI u E) := ⟨by unfold SpinModulusFI; positivity⟩
  let j := SpinIndexFI (SpinModulusFI u E) a b
  rw [Finset.sum_eq_single_of_mem j (by unfold SpinClassesFI; exact Finset.mem_univ _)]
  · unfold SpinTailKernelFI SpinTailPhaseFI SpinSingleWeightFI
    rw [dite_eq_left hu, ite_eq_left (show decide (0 ≤ gCross a b) = j.1 from rfl),
      ite_eq_left (show SpinPointFI _ a = j.2.1 from rfl),
      ite_eq_left (show SpinPointFI _ b = j.2.2 from rfl)]
    unfold j
    ring
  · rintro ⟨σ, k, l⟩ _ hne
    unfold SpinSingleWeightFI
    dsimp only
    split_ifs with hs ha hb
    · exact (hne (Prod.ext hs.symm (Prod.ext ha.symm hb.symm))).elim
    all_goals simp

/-- Rectangular form for the two one-point spin estimates. -/
theorem SpinTailSeparatedFI (x : ℝ) (D N M₀ M₁ k E : ℕ) (α : ℕ → ℝ) (u : ℕ) (hu : 0 < u) :
    SpinTailNewSumFI x D N M₀ M₁ k E α u =
      ∑ j ∈ SpinClassesFI u E hu, (SpinCellWeightFI x N u E hu j : ℝ) *
        ∑ a ∈ (gBoxAll D N).filter (SpinLowFI E), ∑ b ∈ (gBoxAll D N).filter (SpinLowFI E),
          (if decide (0 ≤ gCross a b) = j.1 then
            archMain k (1 / Real.log x ^ 44) M₀ M₁ a b * SpinTailLocalFI x u a b else 0) *
          SpinSingleWeightFI j.2.1 α a * SpinSingleWeightFI j.2.2 α b := by
  unfold SpinTailNewSumFI SpinTailBoxFI midCoefFI
  simp_rw [SpinTailCellSumFI x N u E hu α]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, Finset.sum_product]

noncomputable def SpinTailMixedFI (x δ : ℝ) (D N M₀ M₁ k E : ℕ) (α : ℕ → ℝ) :=
  (∑ u ∈ SpinTailSmallFI x, SpinTailNewSumFI x D N M₀ M₁ k E α u) +
    ∑ u ∈ Finset.Icc 1 (N / (largeDThreshold N + 1)) \ SpinTailSmallFI x,
      SpinTailOldSumFI x δ D N M₀ M₁ k E α u

lemma SpinTailMixedErrorFI {x δ : ℝ} {D N : ℕ} (M₀ M₁ k E : ℕ) (α : ℕ → ℝ)
    (hl : 16 ≤ Real.log x) (hbig : Real.log x ^ 804000 ≤ (N : ℝ)) :
    |(∑ u ∈ Finset.Icc 1 (N / (largeDThreshold N + 1)),
        SpinTailOldSumFI x δ D N M₀ M₁ k E α u) - SpinTailMixedFI x δ D N M₀ M₁ k E α| ≤
      ∑ u ∈ SpinTailSmallFI x, |SpinTailOldSumFI x δ D N M₀ M₁ k E α u -
        SpinTailNewSumFI x D N M₀ M₁ k E α u| := by
  unfold SpinTailMixedFI
  rw [Finset.sum_sdiff_eq_sub (SpinTailRangeFI hl hbig)]
  refine le_trans (le_of_eq (congrArg abs ?_)) (Finset.abs_sum_le_sum_abs _ _)
  rw [Finset.sum_sub_distrib]
  ring

/-- Exactly the remaining estimate after paying the uniform tail cost. -/
def SpinTailRemainingFI : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 40 →
    ∃ X : ℝ, 16 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      ∀ (D N M₀ M₁ k : ℕ) (α : ℕ → ℝ),
        ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ D →
        D ≤ N → N ≤ 2 * D → N ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ →
        1 ≤ M₀ → M₀ ≤ M₁ → M₁ ≤ 2 * M₀ → N * M₁ ≤ ⌊x⌋₊ →
        x / (2 * (Real.log x) ^ 8) ≤ (D : ℝ) * M₀ →
        k ≤ twoAdicCutoffK x →
        PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D N α →
        |SpinTailMixedFI x δ D N M₀ M₁ k (spinCutoffFI x) α| ≤ 11 / 64 * midBudgetFI x N

theorem SpinTailLowReductionFI (h : SpinTailRemainingFI) : LowSpinDispersionBoundFI := by
  intro δ hδ hδ'
  obtain ⟨X, hX, hmain⟩ := h δ hδ hδ'
  obtain ⟨Y, _, herr⟩ := SpinTailErrorFI δ hδ hδ'
  obtain ⟨Z, hZ⟩ := Filter.eventually_atTop.1 (SpinTailEventualSizeFI hδ)
  refine ⟨max X (max Y Z), hX.trans (le_max_left _ _), ?_⟩
  intro x hx D N M₀ M₁ k α hd hdn hn hn' hm₀ hm₁ hm₂ hm hlo hk ha
  obtain ⟨hxX, hYZ⟩ := max_le_iff.mp hx
  obtain ⟨hxY, hxZ⟩ := max_le_iff.mp hYZ
  obtain ⟨_, hl, hbig⟩ := hZ x hxZ
  have hmixed := hmain x hxX D N M₀ M₁ k α hd hdn hn hn' hm₀ hm₁ hm₂ hm hlo hk ha
  have he := herr x hxY D N M₀ M₁ k α hd hdn hn hn' hm₀ hm₁ hm₂ hm hlo hk ha.bound
    (spinCutoffFI x) (SpinTailSmallFI x) (Finset.Subset.refl _)
  have ht := (SpinTailMixedErrorFI (δ := δ) (D := D) M₀ M₁ k (spinCutoffFI x) α
    (by linarith only [hl]) (hbig.trans (Nat.cast_le.mpr (hd.trans hdn)))).trans he
  let a := ∑ u ∈ Finset.Icc 1 (N / (largeDThreshold N + 1)),
    SpinTailOldSumFI x δ D N M₀ M₁ k (spinCutoffFI x) α u
  let b := SpinTailMixedFI x δ D N M₀ M₁ k (spinCutoffFI x) α
  change |a| ≤ 3 / 16 * midBudgetFI x N
  calc
    _ = |a - b + b| := by rw [sub_add_cancel]
    _ ≤ |a - b| + |b| := abs_add_le _ _
    _ ≤ _ := (add_le_add ht hmixed).trans_eq (by ring)

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped Classical
open Real (pi)
open MeasureTheory

/-- Restricting the norm from above only moves the upper endpoint of the prime interval. -/
noncomputable def PrimeFactoredCoeff.SpinPrefixFI {Y D N : ℕ} {α : ℕ → ℝ}
    (h : PrimeFactoredCoeff Y D N α) (m : ℕ) :
    PrimeFactoredCoeff Y D N (fun n => if n ≤ m then α n else 0) where
  supp n hn := h.supp n (by intro he; simp [he] at hn)
  bound n := by split; exact h.bound n; norm_num
  base := h.base
  base_spec := h.base_spec
  c := h.c
  c_bound := h.c_bound
  L := h.L
  L_gt_Y := h.L_gt_Y
  L_gt_fac := h.L_gt_fac
  R d := min (h.R d) (m / d)
  R_le d hd := (Nat.mul_le_mul_left d (min_le_left _ _)).trans (h.R_le d hd)
  eq_sum n := by
    conv_lhs => rhs; rw [← Finset.sum_const_zero (s := h.base) (M := ℝ)]
    rw [h.eq_sum, ← Finset.sum_ite_irrel (n ≤ m) h.base]
    refine Finset.sum_congr rfl fun d hd => ?_
    by_cases he : d ∣ n
    · have hi : n / d ≤ m / d ↔ n ≤ m := by
        rw [Nat.le_div_iff_mul_le (h.base_spec d hd).1, Nat.div_mul_cancel he]
      simp only [le_min_iff, hi]
      by_cases hn : n ≤ m <;> simp [hn]
    · simp [he]

/-- Layer cake on a finite box, with an estimate uniform in the threshold. -/
private lemma SpinLayersFI {ι : Type*} (S : Finset ι) (f g : ι → ℝ)
    {M B : ℝ} (hM : 0 ≤ M) (hf : ∀ w ∈ S, f w ∈ Set.Icc 0 M)
    (hg : ∀ t : ℝ, 0 < t → |∑ w ∈ S.filter (fun w => t ≤ f w), g w| ≤ B) :
    |∑ w ∈ S, g w * f w| ≤ B * M := by
  let F (w : ι) : ℝ → ℝ := {t : ℝ | t ≤ f w}.indicator (fun _ => g w)
  have hi : ∀ w ∈ S, IntervalIntegrable (F w) volume 0 M := by
    intro w _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hM]
    exact (integrableOn_const (measure_Ioc_lt_top (μ := volume)).ne (C := g w)).indicator
      measurableSet_Iic
  have he : (∑ w ∈ S, g w * f w) = ∫ t in (0 : ℝ)..M, ∑ w ∈ S, F w t := by
    rw [intervalIntegral.integral_finsetSum hi]
    refine Finset.sum_congr rfl fun w hw => ?_
    unfold F
    rw [intervalIntegral.integral_indicator (hf w hw), intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_comm]
  rw [he, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) ?_).trans_eq
    (by rw [sub_zero, abs_of_nonneg hM])
  intro t ht
  rw [Set.uIoc_of_le hM] at ht
  simpa only [Finset.sum_filter, F, Set.indicator, Set.mem_ofPred_eq, Real.norm_eq_abs] using
    hg t ht.1

private lemma SpinIntervalFI {ι : Type*} {S : Finset ι} {p : ι → Prop}
    [DecidablePred p] (a : ι → ℝ)
    (hp : ∀ u ∈ S, ∀ w ∈ S, ∀ v ∈ S, p u → p v → a u ≤ a w → a w ≤ a v → p w) :
    ∃ l r : ℝ, S.filter p = S.filter (fun w => l ≤ a w ∧ a w ≤ r) := by
  by_cases hn : (S.filter p).Nonempty
  · obtain ⟨u,hu,hmin⟩ := Finset.exists_min_image _ a hn
    obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image _ a hn
    refine ⟨a u,a v,?_⟩
    ext w
    constructor
    · intro hw
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, hmin w hw, hmax w hw⟩
    · intro hw
      obtain ⟨hw, h₁, h₂⟩ := Finset.mem_filter.mp hw
      obtain ⟨hu, hpu⟩ := Finset.mem_filter.mp hu
      obtain ⟨hv, hpv⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hw, hp u hu w hw v hv hpu hpv h₁ h₂⟩
  · refine ⟨1,0,?_⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    exact (Finset.eq_empty_of_forall_notMem fun w hw =>
      (not_le.mpr zero_lt_one) ((Finset.mem_filter.mp hw).2.1.trans
        (Finset.mem_filter.mp hw).2.2)).symm

private noncomputable def SpinRadiusFI (w : GaussianInt) : ℝ :=
  1 / Real.sqrt (Real.sqrt (w.norm : ℝ))

private lemma SpinBoxPosFI {D N : ℕ} (hd : 1 ≤ D) {w : GaussianInt}
    (hw : w ∈ gBoxAll D N) : (D : ℝ) ≤ w.norm ∧ 0 < (w.norm : ℝ) := by
  have h : (D : ℝ) ≤ w.norm := by exact_mod_cast (mem_gBoxAll_iff.mp hw).2.2.1
  exact ⟨h, lt_of_lt_of_le (by positivity) h⟩

private lemma SpinRadialFI {D N Y : ℕ} {W : GaussianInt → ℝ} {B : ℝ}
    (hd : 1 ≤ D) (hB : 0 ≤ B)
    (h : ∀ β : ℕ → ℝ, PrimeFactoredCoeff Y D N β →
      ∀ l r : ℝ, |spinSectorSumFI D N β W l r| ≤ B)
    {α : ℕ → ℝ} (ha : PrimeFactoredCoeff Y D N α) (l r : ℝ) :
    |∑ w ∈ (gBoxAll D N).filter (fun w => l ≤ Complex.arg (gToComplex w) ∧
        Complex.arg (gToComplex w) ≤ r),
        α w.norm.toNat * (gSpin w : ℝ) * W w * SpinRadiusFI w| ≤
      B * (1 / Real.sqrt (Real.sqrt (D : ℝ))) := by
  let S := (gBoxAll D N).filter (fun w => l ≤ Complex.arg (gToComplex w) ∧
      Complex.arg (gToComplex w) ≤ r)
  have hpos (w : GaussianInt) (hw : w ∈ S) :=
    SpinBoxPosFI hd (Finset.mem_filter.mp hw).1
  refine SpinLayersFI S SpinRadiusFI _ (by positivity) (fun w hw => ⟨by
    unfold SpinRadiusFI; positivity, one_div_le_one_div_of_le (by positivity)
      (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (hpos w hw).1))⟩) ?_
  intro t _
  let T := S.filter (fun w => t ≤ SpinRadiusFI w)
  by_cases hn : T.Nonempty
  · obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image T (fun z => z.norm.toNat) hn
    have he : T = S.filter (fun w => w.norm.toNat ≤ v.norm.toNat) := by
      ext w
      constructor
      · intro hw
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,hmax w hw⟩
      · intro hw
        obtain ⟨hw,he⟩ := Finset.mem_filter.mp hw
        have hp := (hpos w hw).2
        have hvp := gnorm_nonneg v
        have hle : (w.norm : ℝ) ≤ v.norm := by exact_mod_cast (by omega : w.norm ≤ v.norm)
        exact Finset.mem_filter.mpr ⟨hw, (Finset.mem_filter.mp hv).2.trans
          (one_div_le_one_div_of_le (by positivity)
            (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hle)))⟩
    rw [show S.filter (fun w => t ≤ SpinRadiusFI w) = _ from he]
    refine le_trans (le_of_eq (congrArg abs ?_)) (h _ (ha.SpinPrefixFI v.norm.toNat) l r)
    unfold S spinSectorSumFI
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> grind
  · rw [show S.filter (fun w => t ≤ SpinRadiusFI w) = ∅ from
      Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty, abs_zero]
    exact hB

noncomputable def SpinArgAtFI (φ : ℝ) (z : GaussianInt) : ℝ :=
  φ + Complex.arg (gToComplex z)

private lemma SpinCrossSignFI (φ : ℝ) {z w : GaussianInt} (hz : z ≠ 0) (hw : w ≠ 0) :
    0 ≤ gCross z w ↔ 0 ≤ Real.sin (SpinArgAtFI φ w - SpinArgAtFI φ z) := by
  have he : (gCross z w : ℝ) = ‖gToComplex z‖ * ‖gToComplex w‖ *
      Real.sin (SpinArgAtFI φ w - SpinArgAtFI φ z) := by
    unfold SpinArgAtFI gCross
    rw [add_sub_add_left_eq_sub, Real.sin_sub]
    push_cast
    change (gToComplex z).re * (gToComplex w).im -
      (gToComplex z).im * (gToComplex w).re = _
    rw [← Complex.norm_mul_cos_arg (gToComplex z), ← Complex.norm_mul_sin_arg (gToComplex z),
      ← Complex.norm_mul_cos_arg (gToComplex w), ← Complex.norm_mul_sin_arg (gToComplex w)]
    ring
  have hp := mul_pos (norm_pos_iff.mpr (gToComplex_ne_zero hz))
    (norm_pos_iff.mpr (gToComplex_ne_zero hw))
  have hi : 0 ≤ gCross z w ↔ (0 : ℝ) ≤ (gCross z w : ℝ) := by norm_cast
  rw [hi, he, mul_nonneg_iff_of_pos_left hp]

private lemma SpinSinMonoFI {a b θ : ℝ} (ha : 0 ≤ a) (hb : b ≤ pi / 2) (hab : a ≤ b)
    (hc : 0 < Real.cos θ) (hs : 0 < Real.sin θ) :
    Real.sin (a - θ) ≤ Real.sin (b - θ) := by
  rw [Real.sin_sub, Real.sin_sub]
  exact sub_le_sub (mul_le_mul_of_nonneg_right
    (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hb hab) hc.le)
    (mul_le_mul_of_nonneg_right (Real.cos_le_cos_of_nonneg_of_le_pi ha
      (by linarith [Real.pi_pos]) hab) hs.le)

private lemma SpinAngularWindowFI {δ t y : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (ht : 0 < t) (hlo : -pi ≤ y) (hhi : y ≤ 2 * pi) :
    t ≤ polarAngWeight δ y ↔
      Real.arcsin δ ≤ y ∧ y < pi / 2 ∧ t ≤ 1 / Real.sqrt (Real.sin y) := by
  by_cases hp : 0 ≤ y
  · rw [polarAngWeight_eq_on_Icc hd hd' hp hhi]
    split_ifs <;> grind
  · have hn := Real.sin_nonpos_of_nonpos_of_neg_pi_le (le_of_not_ge hp) hlo
    have hq : ¬ δ ≤ Real.sin y := by linarith
    have hr : ¬ Real.arcsin δ ≤ y := by linarith [Real.arcsin_pos.mpr hd]
    simp [polarAngWeight, hq, hr, ht.not_ge]

private lemma SpinAngularBetweenFI {δ t a b c θ : ℝ} {σ : Bool}
    (hd : 0 < δ) (hd' : δ ≤ 1) (ht : 0 < t)
    (hc : 0 < Real.cos θ) (hs : 0 < Real.sin θ)
    (ha : -pi ≤ a) (hc' : c ≤ 2 * pi) (hab : a ≤ b) (hbc : b ≤ c)
    (h₁ : t ≤ polarAngWeight δ a) (h₂ : t ≤ polarAngWeight δ c)
    (s₁ : decide (0 ≤ Real.sin (a - θ)) = σ)
    (s₂ : decide (0 ≤ Real.sin (c - θ)) = σ) :
    t ≤ polarAngWeight δ b ∧ decide (0 ≤ Real.sin (b - θ)) = σ := by
  obtain ⟨ha',_,_⟩ := (SpinAngularWindowFI hd hd' ht ha (hab.trans (hbc.trans hc'))).mp h₁
  obtain ⟨_,hc'',hct⟩ := (SpinAngularWindowFI hd hd' ht ((ha.trans hab).trans hbc) hc').mp h₂
  have hp := (Real.arcsin_pos.mpr hd).trans_le ha'
  have hbp := hp.trans_le hab
  have hb := hbc.trans_lt hc''
  constructor
  · apply (SpinAngularWindowFI hd hd' ht (ha.trans hab) (hbc.trans hc')).mpr
    refine ⟨ha'.trans hab,hb,hct.trans (one_div_le_one_div_of_le ?_ ?_)⟩
    · exact Real.sqrt_pos.mpr (Real.sin_pos_of_pos_of_lt_pi hbp (by linarith [Real.pi_pos]))
    · exact Real.sqrt_le_sqrt (Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos]) hc''.le hbc)
  · have h₃ := SpinSinMonoFI hp.le hb.le hab hc hs
    have h₄ := SpinSinMonoFI hbp.le hc''.le hbc hc hs
    cases σ <;> simp at s₁ s₂ ⊢ <;> linarith

private lemma SpinWrapBetweenFI {δ t a b c θ : ℝ} {σ : Bool}
    (hd : 0 < δ) (hd' : δ ≤ 1) (ht : 0 < t)
    (hc : 0 < Real.cos θ) (hs : 0 < Real.sin θ)
    (ha : -pi ≤ a) (hc' : c ≤ 3 * pi) (hab : a ≤ b) (hbc : b ≤ c)
    (hw : a ≤ 2 * pi ↔ c ≤ 2 * pi)
    (h₁ : t ≤ polarAngWeight δ a) (h₂ : t ≤ polarAngWeight δ c)
    (s₁ : decide (0 ≤ Real.sin (a - θ)) = σ)
    (s₂ : decide (0 ≤ Real.sin (c - θ)) = σ) :
    t ≤ polarAngWeight δ b ∧ decide (0 ≤ Real.sin (b - θ)) = σ := by
  by_cases hl : c ≤ 2 * pi
  · exact SpinAngularBetweenFI hd hd' ht hc hs ha hl hab hbc h₁ h₂ s₁ s₂
  have ha' := mt hw.mp hl
  have he (u : ℝ) : polarAngWeight δ (u - 2 * pi) = polarAngWeight δ u := by
    unfold polarAngWeight
    rw [Real.cos_sub_two_pi, Real.sin_sub_two_pi]
  have hf (u : ℝ) : Real.sin (u - 2 * pi - θ) = Real.sin (u - θ) := by
    rw [sub_right_comm, Real.sin_sub_two_pi]
  have h := SpinAngularBetweenFI (a := a - 2 * pi) (b := b - 2 * pi)
    (c := c - 2 * pi) (σ := σ) hd hd' ht hc hs
    (show -pi ≤ a - 2 * pi by linarith [Real.pi_pos])
    (show c - 2 * pi ≤ 2 * pi by linarith [Real.pi_pos])
    (sub_le_sub_right hab (2 * pi)) (sub_le_sub_right hbc (2 * pi))
    (by rw [he]; exact h₁) (by rw [he]; exact h₂)
    (by rw [hf]; exact s₁) (by rw [hf]; exact s₂)
  rwa [he, hf] at h

/-- On each side of the angular wrap, a positive superlevel of the polar
weight with either determinant sign is exactly one closed sector on the box. -/
theorem SpinArchSectorFI {D N : ℕ} {δ φ t : ℝ} {z : GaussianInt}
    (hz : z ∈ gBoxAll D N) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hφ : φ ∈ Set.Ioc 0 (2 * pi)) (ht : 0 < t)
    (hact : polarAngWeight δ (SpinArgAtFI φ z) ≠ 0) (σ τ : Bool) :
    ∃ l r : ℝ, ((((gBoxAll D N).filter (fun w => decide (0 ≤ gCross z w) = σ)).filter
      (fun w => t ≤ polarAngWeight δ (SpinArgAtFI φ w))).filter
        (fun w => decide (SpinArgAtFI φ w ≤ 2 * pi) = τ)) =
      (gBoxAll D N).filter (fun w => l ≤ Complex.arg (gToComplex w) ∧
        Complex.arg (gToComplex w) ≤ r) := by
  have hzc : 0 < Real.cos (SpinArgAtFI φ z) ∧ δ ≤ Real.sin (SpinArgAtFI φ z) := by
    unfold polarAngWeight at hact
    split at hact
    · assumption
    · contradiction
  have he (w : GaussianInt) (hw : w ∈ gBoxAll D N) :
      decide (0 ≤ gCross z w) =
        decide (0 ≤ Real.sin (SpinArgAtFI φ w - SpinArgAtFI φ z)) :=
    decide_eq_decide.mpr (SpinCrossSignFI φ
      (ne_zero_of_odd_norm (mem_gBoxAll_iff.mp hz).2.1)
      (ne_zero_of_odd_norm (mem_gBoxAll_iff.mp hw).2.1))
  rw [Finset.filter_filter, Finset.filter_filter]
  apply SpinIntervalFI (fun w => Complex.arg (gToComplex w))
  intro u hu w hw v hv h₁ h₂ h₃ h₄
  obtain ⟨su,au,tu⟩ := h₁
  obtain ⟨sv,av,tv⟩ := h₂
  have huw : SpinArgAtFI φ u ≤ SpinArgAtFI φ w := add_le_add_right h₃ _
  have hwv : SpinArgAtFI φ w ≤ SpinArgAtFI φ v := add_le_add_right h₄ _
  have hw' : SpinArgAtFI φ u ≤ 2 * pi ↔ SpinArgAtFI φ v ≤ 2 * pi :=
    decide_eq_decide.mp (tu.trans tv.symm)
  have hu' : -pi ≤ SpinArgAtFI φ u := by
    unfold SpinArgAtFI
    linarith [hφ.1, Complex.neg_pi_lt_arg (gToComplex u)]
  have hv' : SpinArgAtFI φ v ≤ 3 * pi := by
    unfold SpinArgAtFI
    linarith [hφ.2, Complex.arg_le_pi (gToComplex v)]
  obtain ⟨aw,sw⟩ := SpinWrapBetweenFI hd hd' ht hzc.1 (hd.trans_le hzc.2)
    hu' hv' huw hwv hw' au av ((he u hu).symm.trans su) ((he v hv).symm.trans sv)
  exact ⟨(he w hw).trans sw,aw, (decide_eq_decide.mpr
    ⟨fun h => huw.trans h, fun h => hwv.trans (hw'.mp h)⟩).trans tu⟩

private lemma SpinAngularSumFI {D N Y : ℕ} {W : GaussianInt → ℝ} {B δ φ : ℝ}
    {z : GaussianInt} (hz : z ∈ gBoxAll D N)
    (hd : 1 ≤ D) (hB : 0 ≤ B) (hp : 0 < δ) (hp' : δ ≤ 1) (hφ : φ ∈ Set.Ioc 0 (2 * pi))
    (h : ∀ β : ℕ → ℝ, PrimeFactoredCoeff Y D N β →
      ∀ l r : ℝ, |spinSectorSumFI D N β W l r| ≤ B)
    {α : ℕ → ℝ} (ha : PrimeFactoredCoeff Y D N α) (σ : Bool)
    (hact : polarAngWeight δ (SpinArgAtFI φ z) ≠ 0) :
    |∑ w ∈ (gBoxAll D N).filter (fun w => decide (0 ≤ gCross z w) = σ),
        α w.norm.toNat * (gSpin w : ℝ) * W w * SpinRadiusFI w *
          polarAngWeight δ (SpinArgAtFI φ w)| ≤
      2 * (B * (1 / Real.sqrt (Real.sqrt (D : ℝ)))) * (1 / Real.sqrt δ) := by
  let S := (gBoxAll D N).filter (fun w => decide (0 ≤ gCross z w) = σ)
  let g (w : GaussianInt) := α w.norm.toNat * (gSpin w : ℝ) * W w * SpinRadiusFI w
  refine SpinLayersFI S (fun w => polarAngWeight δ (SpinArgAtFI φ w)) g
    (by positivity) (fun w _ => ⟨polarAngWeight_nonneg _ _, polarAngWeight_le hp _⟩) ?_
  intro t ht
  let T := S.filter (fun w => t ≤ polarAngWeight δ (SpinArgAtFI φ w))
  let P (w : GaussianInt) := SpinArgAtFI φ w ≤ 2 * pi
  have he (τ : Bool) :
      |∑ w ∈ T.filter (fun w => decide (P w) = τ), g w| ≤
        B * (1 / Real.sqrt (Real.sqrt (D : ℝ))) := by
    obtain ⟨l,r,hs⟩ := SpinArchSectorFI hz hp hp' hφ ht hact σ τ
    unfold P T S
    rw [hs]
    exact SpinRadialFI hd hB h ha l r
  rw [← Finset.sum_filter_add_sum_filter_not T P]
  conv_rhs => rw [two_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [decide_eq_true_eq] using he true
  · simpa only [decide_eq_false_iff_not] using he false

private lemma SpinPolarIntFI {δ : ℝ} (hd : 0 < δ) (z w : GaussianInt) :
    IntervalIntegrable (fun φ => polarAngWeight δ (SpinArgAtFI φ z) *
      polarAngWeight δ (SpinArgAtFI φ w)) volume 0 (2 * pi) := by
  have meas (v : GaussianInt) : Measurable (fun φ => polarAngWeight δ (SpinArgAtFI φ v)) := by
    unfold polarAngWeight SpinArgAtFI
    apply Measurable.ite
    · have a : Measurable (fun φ => Real.cos (φ + Complex.arg (gToComplex v))) := by fun_prop
      have b : Measurable (fun φ => Real.sin (φ + Complex.arg (gToComplex v))) := by fun_prop
      exact (measurableSet_lt (show Measurable (fun _ : ℝ => (0 : ℝ)) from measurable_const) a).inter (measurableSet_le (show Measurable (fun _ : ℝ => δ) from measurable_const) b)
    · fun_prop
    · exact measurable_const
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
  refine (integrableOn_const (C := (1 / Real.sqrt δ) * (1 / Real.sqrt δ))
    measure_Ioc_lt_top.ne).mono' ((meas z).mul (meas w)).aestronglyMeasurable ?_
  filter_upwards with φ
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (polarAngWeight_nonneg _ _)
    (polarAngWeight_nonneg _ _))]
  exact mul_le_mul (polarAngWeight_le hd _) (polarAngWeight_le hd _)
    (polarAngWeight_nonneg _ _) (by positivity)

/-- Exact integral of the two-sector estimates. The radial truncations cost
the maximum radial weight, independently of the number of distinct norms. -/
theorem SpinPolarRowFI {D N Y : ℕ} {W : GaussianInt → ℝ} {B δ : ℝ}
    {z : GaussianInt} (hz : z ∈ gBoxAll D N)
    (hd : 1 ≤ D) (hB : 0 ≤ B) (hp : 0 < δ) (hp' : δ ≤ 1)
    (h : ∀ β : ℕ → ℝ, PrimeFactoredCoeff Y D N β →
      ∀ l r : ℝ, |spinSectorSumFI D N β W l r| ≤ B)
    {α : ℕ → ℝ} (ha : PrimeFactoredCoeff Y D N α) (σ : Bool) :
    |∑ w ∈ (gBoxAll D N).filter (fun w => decide (0 ≤ gCross z w) = σ),
      α w.norm.toNat * (gSpin w : ℝ) * W w * polarDispKernel δ z w| ≤
        4 * pi * B / Real.sqrt (D : ℝ) / δ := by
  let S := (gBoxAll D N).filter (fun w => decide (0 ≤ gCross z w) = σ)
  let A (w : GaussianInt) := α w.norm.toNat * (gSpin w : ℝ) * W w
  let F (w : GaussianInt) (φ : ℝ) := (A w * SpinRadiusFI z * SpinRadiusFI w) *
    (polarAngWeight δ (SpinArgAtFI φ z) * polarAngWeight δ (SpinArgAtFI φ w))
  have hi (w : GaussianInt) (_ : w ∈ S) : IntervalIntegrable (F w) volume 0 (2 * pi) :=
    (SpinPolarIntFI hp z w).const_mul _
  have he : (∑ w ∈ S, A w * polarDispKernel δ z w) =
      ∫ φ in (0 : ℝ)..(2 * pi), ∑ w ∈ S, F w φ := by
    rw [intervalIntegral.integral_finsetSum hi]
    refine Finset.sum_congr rfl fun w _ => ?_
    unfold F SpinArgAtFI SpinRadiusFI polarDispKernel
    rw [intervalIntegral.integral_const_mul, Real.sqrt_mul (Real.sqrt_nonneg _)]
    ring
  change |∑ w ∈ S, A w * polarDispKernel δ z w| ≤ _
  rw [he, ← Real.norm_eq_abs]
  let R := 1 / Real.sqrt (Real.sqrt (D : ℝ))
  let T := 1 / Real.sqrt δ
  have hr : 0 ≤ R := by unfold R; positivity
  have ht : 0 ≤ T := by unfold T; positivity
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := (R * T) * (2 * (B * R) * T)) ?_).trans_eq ?_
  · intro φ hφ
    rw [Set.uIoc_of_le (by positivity)] at hφ
    have hs : (∑ w ∈ S, F w φ) = (SpinRadiusFI z * polarAngWeight δ (SpinArgAtFI φ z)) *
        ∑ w ∈ S, A w * SpinRadiusFI w * polarAngWeight δ (SpinArgAtFI φ w) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      unfold F
      ring
    rw [hs, Real.norm_eq_abs]
    by_cases ha' : polarAngWeight δ (SpinArgAtFI φ z) = 0
    · rw [ha', mul_zero, zero_mul, abs_zero]
      positivity
    rw [abs_mul, abs_of_nonneg (mul_nonneg (show 0 ≤ SpinRadiusFI z by
      unfold SpinRadiusFI; positivity) (polarAngWeight_nonneg _ _))]
    refine mul_le_mul ?_ (SpinAngularSumFI hz hd hB hp hp' hφ h ha σ ha')
      (abs_nonneg _) (by positivity)
    exact mul_le_mul (one_div_le_one_div_of_le (by positivity)
      (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (SpinBoxPosFI hd hz).1)))
      (polarAngWeight_le hp _) (polarAngWeight_nonneg _ _) hr
  · unfold R T
    rw [sub_zero, abs_of_nonneg (by positivity)]
    have hd' : 0 < (D : ℝ) := by positivity
    field_simp
    rw [Real.sq_sqrt hp.le, Real.sq_sqrt (Real.sqrt_nonneg _)]
    ring

lemma SpinArchModulusFI {x A : ℝ} {k Q : ℕ} (hl : 2 ≤ Real.log x)
    (hk : k ≤ twoAdicCutoffK x) (hq : (Q : ℝ) ≤ (Real.log x) ^ A) :
    ((8 * 4 ^ k * Q : ℕ) : ℝ) ≤ (Real.log x) ^ (53 + A) := by
  let L := Real.log x
  have hp : 0 < L := by unfold L; linarith
  have hl' : 1 ≤ L := by unfold L; linarith
  have ht := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hll := Real.log_nonneg hl'
  have hc : (k : ℝ) ≤ 24 * Real.log L / Real.log 2 + 1 :=
    (Nat.cast_le.mpr hk).trans (Nat.ceil_lt_add_one (by positivity)).le
  have hh : (2 : ℝ) ^ k ≤ 2 * L ^ 24 := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    have hq' := (le_div_iff₀ ht).mp (show (k : ℝ) - 1 ≤
      24 * Real.log L / Real.log 2 by linarith)
    linarith only [hq']
  push_cast
  rw [Real.rpow_add hp, show (53 : ℝ) = ((53 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine mul_le_mul ?_ hq (by positivity) (by positivity)
  change (8 : ℝ) * 4 ^ k ≤ L ^ 53
  calc
    _ = 8 * ((2 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm k, pow_mul]; norm_num
    _ ≤ 8 * (2 * L ^ 24) ^ 2 := by gcongr
    _ = 2 ^ 5 * L ^ 48 := by ring
    _ ≤ L ^ 5 * L ^ 48 := by gcongr
    _ = L ^ 53 := by ring

lemma SpinMidPeriodicFI {k M₀ M₁ Q : ℕ} {W : GaussianInt → ℝ}
    (z : GaussianInt) (hw : SpinPeriodicFI Q W) :
    SpinPeriodicFI (8 * 4 ^ k * Q) (fun w => W w * midArchFI k M₀ M₁ z w) := by
  intro v w hr hi sr si
  have hd : (Q : ℤ) ∣ ((8 * 4 ^ k * Q : ℕ) : ℤ) := by
    exact_mod_cast dvd_mul_left Q (8 * 4 ^ k)
  have he : ((8 * 4 ^ k : ℕ) : ℤ) ∣ ((8 * 4 ^ k * Q : ℕ) : ℤ) := by
    exact_mod_cast dvd_mul_right (8 * 4 ^ k) Q
  have h₁ := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hr.of_dvd he)
  have h₂ := (ZMod.intCast_eq_intCast_iff _ _ _).mpr (hi.of_dvd he)
  dsimp only [midArchFI]
  rw [hw v w (hr.of_dvd hd) (hi.of_dvd hd) sr si, ← validWMod2Mod_eq_card,
    ← validWMod2Mod_eq_card k z w, gModNatToPair_gModMk, gModNatToPair_gModMk,
    h₁, h₂]

lemma SpinMidBoundFI {k M₀ M₁ D N : ℕ} {z : GaussianInt} (hz : z ∈ gBoxAll D N)
    (w : GaussianInt) : |midArchFI k M₀ M₁ z w| ≤ Real.sqrt (2 * (M₁ : ℝ)) := by
  have hc : ((validWMod2 k 3 z w).card : ℝ) / (8 * (4 ^ k : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast card_validWMod2_le k (mem_gBoxAll_iff.mp hz).2.1
  have hr := radIntegral_nonneg M₀ M₁
  unfold midArchFI
  rw [abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_right (by positivity) hc).trans
    ((half_le_self hr).trans (radIntegral_le _ _))

private lemma SpinArchScaleFI {x : ℝ} {D N M : ℕ} (hx : 0 < x)
    (hd : 1 ≤ D) (hdn : D ≤ N) (hn : N ≤ 2 * D) (hm : N * M ≤ ⌊x⌋₊) :
    Real.sqrt (2 * (M : ℝ)) / Real.sqrt (D : ℝ) * N ≤ 4 * Real.sqrt x := by
  have hn' := hd.trans hdn
  have hnp : 0 < (N : ℝ) := by positivity
  have hsc := mid_rad_scale hx hn' hm
  have hs : Real.sqrt (N : ℝ) ≤ 2 * Real.sqrt (D : ℝ) := by
    calc
      _ ≤ Real.sqrt (4 * (D : ℝ)) := Real.sqrt_le_sqrt
        (by exact_mod_cast (by omega : N ≤ 4 * D))
      _ = _ := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
  calc
    _ ≤ 2 * (Real.sqrt (2 * (M : ℝ)) / Real.sqrt (N : ℝ)) * N := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      exact (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ Real.sqrt (2 * (M : ℝ)))).trans_eq
        (by ring)
    _ ≤ 2 * (2 * midScaleFI x N) * N := by gcongr
    _ = _ := by unfold midScaleFI; field_simp; ring

/-- Fixed row with the full archimedean and two-adic main term. No angular,
radial or boundary error is incurred. -/
theorem SpinArchRowLogFI (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x → 2 ≤ Real.log x →
      ∀ (D N M₀ M₁ k Q : ℕ) (α : ℕ → ℝ) (W : GaussianInt → ℝ) (M : ℝ)
        (z : GaussianInt) (σ : Bool),
        2 ≤ D → D ≤ N → N ≤ 2 * D → x ^ ((1 : ℝ) / 5) ≤ (D : ℝ) → (N : ℝ) ≤ x →
        N * M₁ ≤ ⌊x⌋₊ → k ≤ twoAdicCutoffK x →
        1 ≤ Q → (Q : ℝ) ≤ (Real.log x) ^ A →
        PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D N α →
        z ∈ gBoxAll D N → 0 ≤ M → (∀ w ∈ gBoxAll D N, |W w| ≤ M) → SpinPeriodicFI Q W →
        |∑ w ∈ (gBoxAll D N).filter (fun w => decide (0 ≤ gCross z w) = σ ∧
            0 < z.re * w.re + z.im * w.im),
          α w.norm.toNat * (gSpin w : ℝ) * W w *
            archMain k (1 / (Real.log x) ^ 44) M₀ M₁ z w| ≤
          C * M * Real.sqrt x / (Real.log x) ^ B := by
  obtain ⟨C,hc,h⟩ := primeFactored_gBoxAll_spin_weighted_sector_log_le
    (53 + A) (44 + B) (by positivity) (by positivity)
  refine ⟨16 * pi * C, by positivity, ?_⟩
  intro x hx hl D N M₀ M₁ k Q α W M z σ hd hdn hn hx0 hx1 hm hk hq hq' ha hz hM hw hp
  let L := Real.log x
  have hL : 0 < L := by unfold L; linarith
  have hδ : 0 < 1 / L ^ 44 := by positivity
  have hδ' : 1 / L ^ 44 ≤ 1 := one_div_le_one_div_of_le one_pos
    (one_le_pow₀ (by unfold L; linarith)) |>.trans_eq (one_div_one)
  let V (w : GaussianInt) := W w * midArchFI k M₀ M₁ z w
  let R := Real.sqrt (2 * (M₁ : ℝ))
  have hr : 0 ≤ R := by unfold R; positivity
  have hV (w : GaussianInt) (hw' : w ∈ gBoxAll D N) : |V w| ≤ M * R := by
    rw [show V w = _ from rfl, abs_mul]
    exact mul_le_mul (hw w hw') (SpinMidBoundFI hz w) (abs_nonneg _) hM
  have hsec := fun β hb l r => h x hx D N (8 * 4 ^ k * Q) β V (M * R) l r
    hd hdn hx0 hx1 (by change 0 < 8 * 4 ^ k * Q; positivity) (SpinArchModulusFI hl hk hq')
    hb (by positivity) hV (SpinMidPeriodicFI z hp)
  have hd1 : 1 ≤ D := by omega
  have he := SpinPolarRowFI hz hd1 (by positivity) hδ hδ' hsec ha σ
  refine le_trans (le_of_eq (congrArg abs ?_)) (he.trans ?_)
  · rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w hw' => ?_
    rw [archMain_mid_eq]
    by_cases hs : decide (0 ≤ gCross z w) = σ
    · by_cases hdot : 0 < z.re * w.re + z.im * w.im
      · simp only [hs, hdot, and_self, ↓reduceIte, V, L]
        ring
      · have hz' := ne_zero_of_odd_norm (mem_gBoxAll_iff.mp hz).2.1
        have hn' := ne_zero_of_odd_norm (mem_gBoxAll_iff.mp hw').2.1
        have he' := polarDispKernel_eq_zero_of_dot_nonpos hδ hδ' hz' hn' (le_of_not_gt hdot)
        rw [ite_eq_right (fun h => hdot h.2), ite_eq_left hs, he', mul_zero]
    · simp [hs]
  · have hsc := SpinArchScaleFI (by linarith : 0 < x) hd1 hdn hn hm
    calc
      _ = 4 * pi * C * M * (R / Real.sqrt (D : ℝ) * N) / L ^ B := by
        rw [Real.rpow_add hL, show (44 : ℝ) = ((44 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp
      _ ≤ 4 * pi * C * M * (4 * Real.sqrt x) / L ^ B :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsc (by positivity)) (by positivity)
      _ = _ := by unfold L; ring

/-- On the low box the cell coefficient can be inserted as a bounded
periodic weight, after fixing the sign of the determinant. -/
noncomputable def SpinArchWeightFI (x : ℝ) (N u E : ℕ) (hu : 0 < u)
    (z : GaussianInt) (σ : Bool) (V : GaussianInt → ℝ) (w : GaussianInt) : ℝ :=
  let q := SpinModulusFI u E
  if SpinLowFI E w then
    (SpinCellWeightFI x N u E hu (σ, SpinPointFI q z, SpinPointFI q w) : ℝ) * V w
  else 0

lemma SpinArchWeightPeriodicFI {x : ℝ} {N u E Q : ℕ} {hu : 0 < u}
    {z : GaussianInt} {σ : Bool} {V : GaussianInt → ℝ} (hv : SpinPeriodicFI Q V) :
    SpinPeriodicFI (SpinModulusFI u E * Q) (SpinArchWeightFI x N u E hu z σ V) := by
  intro v w hr hi sr si
  let q := SpinModulusFI u E
  have hq : (q : ℤ) ∣ ((q * Q : ℕ) : ℤ) := by exact_mod_cast dvd_mul_right q Q
  have hQ : (Q : ℤ) ∣ ((q * Q : ℕ) : ℤ) := by exact_mod_cast dvd_mul_left Q q
  have h2 : ((2 ^ (E + 1) : ℕ) : ℤ) ∣ ((q * Q : ℕ) : ℤ) := by
    refine dvd_trans ?_ hq
    have hd : 2 ^ (E + 1) ∣ q := by
      rw [pow_succ]
      exact mul_dvd_mul (dvd_mul_left _ _) (by decide : 2 ∣ 8)
    exact_mod_cast hd
  have he : SpinLowFI E v ↔ SpinLowFI E w := by
    unfold SpinLowFI
    rw [← Int.natCast_dvd, ← Int.natCast_dvd, (hr.of_dvd h2).dvd_iff]
  have hp : SpinPointFI q v = SpinPointFI q w :=
    Prod.ext (decide_eq_decide.mpr sr) (Prod.ext
      ((ZMod.intCast_eq_intCast_iff _ _ _).mpr (hr.of_dvd hq))
      ((ZMod.intCast_eq_intCast_iff _ _ _).mpr (hi.of_dvd hq)))
  simp only [SpinArchWeightFI, he, hp, hv v w (hr.of_dvd hQ) (hi.of_dvd hQ) sr si, q] at *

lemma SpinArchWeightBoundFI {x M : ℝ} {N u E : ℕ} {hu : 0 < u}
    {z w : GaussianInt} {σ : Bool} {V : GaussianInt → ℝ} (h : |V w| ≤ M) :
    |SpinArchWeightFI x N u E hu z σ V w| ≤ M := by
  unfold SpinArchWeightFI
  dsimp only
  split
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (SpinCellWeightBoundFI _ _ _ _ _ _)).trans h
  · rw [abs_zero]
    exact (abs_nonneg _).trans h

lemma SpinArchSmallModFI {x A : ℝ} {u Q : ℕ} (hl : 2 ≤ Real.log x)
    (hu : (u : ℝ) ≤ Real.log x ^ 200000) (hq : (Q : ℝ) ≤ (Real.log x) ^ A) :
    ((SpinModulusFI u (spinCutoffFI x) * Q : ℕ) : ℝ) ≤ (Real.log x) ^ (200129 + A) := by
  let L := Real.log x
  have hp : 0 < L := by unfold L; linarith
  have h125 := one_le_pow₀ (show 1 ≤ L by unfold L; linarith) (n := 125)
  have hc : ((2 ^ spinCutoffFI x : ℕ) : ℝ) ≤ 2 * L ^ 125 := by
    have hn : 0 < ⌈L ^ 125⌉₊ := Nat.ceil_pos.mpr (by positivity)
    exact (Nat.cast_le.mpr (Nat.pow_log_le_self 2 hn.ne')).trans
      ((Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith))
  rw [SpinModulusFI, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
    Real.rpow_add hp, show (200129 : ℝ) = ((200129 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine mul_le_mul ?_ hq (by positivity) (by positivity)
  calc
    _ ≤ L ^ 200000 * (2 * L ^ 125) * 8 := by gcongr
    _ = L ^ 200000 * L ^ 125 * 2 ^ 4 := by ring
    _ ≤ L ^ 200000 * L ^ 125 * L ^ 4 := by gcongr
    _ = L ^ 200129 := by rw [← pow_add, ← pow_add]

/-- The phase on the enlarged box, with the sign still taken from the pair. -/
noncomputable def SpinArchPhaseFI (x : ℝ) (N u E : ℕ) (a b : GaussianInt) : ℝ :=
  if hu : 0 < u then
    (SpinCellWeightFI x N u E hu (SpinIndexFI (SpinModulusFI u E) a b) : ℝ) *
      (gSpin a : ℝ) * (gSpin b : ℝ)
  else 0

noncomputable def SpinArchBoxFI (D N E : ℕ) :=
  ((gBoxAll D N).filter (SpinLowFI E)) ×ˢ ((gBoxAll D N).filter (SpinLowFI E))

noncomputable def SpinArchFormFI (x : ℝ) (D N M₀ M₁ k u E : ℕ) (α : ℕ → ℝ)
    (V : GaussianInt → GaussianInt → ℝ) :=
  ∑ i ∈ SpinArchBoxFI D N E,
    midCoefFI x k M₀ M₁ α i * (V i.1 i.2 * SpinArchPhaseFI x N u E i.1 i.2)

private noncomputable def SpinArchRowFI (x : ℝ) (D N M₀ M₁ k u E : ℕ) (hu : 0 < u)
    (α : ℕ → ℝ) (V : GaussianInt → GaussianInt → ℝ) (z : GaussianInt) (σ : Bool) :=
  ∑ w ∈ (gBoxAll D N).filter (fun w => decide (0 ≤ gCross z w) = σ ∧
      0 < z.re * w.re + z.im * w.im),
    α w.norm.toNat * (gSpin w : ℝ) * SpinArchWeightFI x N u E hu z σ (V z) w *
      archMain k (1 / (Real.log x) ^ 44) M₀ M₁ z w

private lemma SpinArchFormRowsFI {x : ℝ} (hl : 2 ≤ Real.log x)
    (D N M₀ M₁ k u E : ℕ) (hu : 0 < u) (α : ℕ → ℝ) (V : GaussianInt → GaussianInt → ℝ) :
    SpinArchFormFI x D N M₀ M₁ k u E α V =
      ∑ z ∈ (gBoxAll D N).filter (SpinLowFI E), α z.norm.toNat * (gSpin z : ℝ) *
        (SpinArchRowFI x D N M₀ M₁ k u E hu α V z true +
          SpinArchRowFI x D N M₀ M₁ k u E hu α V z false) := by
  have hL : 0 < Real.log x := by linarith
  have hp : 0 < 1 / (Real.log x) ^ 44 := by positivity
  have hp' : 1 / (Real.log x) ^ 44 ≤ 1 :=
    (div_le_one (by positivity)).mpr (one_le_pow₀ (by linarith))
  rw [SpinArchFormFI, SpinArchBoxFI, Finset.sum_product]
  refine Finset.sum_congr rfl fun z hz => ?_
  unfold SpinArchRowFI
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  by_cases hd : 0 < z.re * w.re + z.im * w.im
  · simp only [SpinArchPhaseFI, dite_eq_left hu, SpinArchWeightFI, SpinIndexFI, midCoefFI, hd,
      and_true]
    cases hs : decide (0 ≤ gCross z w) <;> by_cases hw' : SpinLowFI E w <;>
      simp [hw'] <;> ring
  · have hz' := ne_zero_of_odd_norm (mem_gBoxAll_iff.mp (Finset.mem_filter.mp hz).1).2.1
    have hw' := ne_zero_of_odd_norm (mem_gBoxAll_iff.mp hw).2.1
    have hzero := polarDispKernel_eq_zero_of_dot_nonpos hp hp' hz' hw' (le_of_not_gt hd)
    simp only [midCoefFI, archMain_mid_eq, hzero, mul_zero, zero_mul, hd, and_false,
      ↓reduceIte, zero_add, ite_self]

private lemma SpinArchSpinAbsFI {D N : ℕ} {z : GaussianInt} (hz : z ∈ gBoxAll D N) :
    |(gSpin z : ℝ)| = 1 := by
  have hs : (gSpin z : ℝ) ^ 2 = 1 := by
    exact_mod_cast gSpin_sq_eq_one (mem_gBoxAll_iff.mp hz).1
  rw [← Real.sqrt_sq_eq_abs, hs, Real.sqrt_one]

/-- One arbitrary periodic local factor. Its period may depend on the
outer point. The spin class sum costs just the two determinant signs. -/
theorem SpinArchFormLogFI (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x → 2 ≤ Real.log x →
      ∀ (D N M₀ M₁ k u : ℕ) (α : ℕ → ℝ) (V : GaussianInt → GaussianInt → ℝ) (M : ℝ),
        2 ≤ D → D ≤ N → N ≤ 2 * D → x ^ ((1 : ℝ) / 5) ≤ (D : ℝ) → (N : ℝ) ≤ x →
        N * M₁ ≤ ⌊x⌋₊ → k ≤ twoAdicCutoffK x →
        1 ≤ u → (u : ℝ) ≤ (Real.log x) ^ 200000 →
        PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D N α →
        0 ≤ M → (∀ z ∈ gBoxAll D N, ∀ w ∈ gBoxAll D N, |V z w| ≤ M) →
        (∀ z ∈ gBoxAll D N, ∃ Q : ℕ, 1 ≤ Q ∧ (Q : ℝ) ≤ (Real.log x) ^ A ∧
          SpinPeriodicFI Q (V z)) →
        |SpinArchFormFI x D N M₀ M₁ k u (spinCutoffFI x) α V| ≤
          C * M * N * Real.sqrt x / (Real.log x) ^ B := by
  obtain ⟨C,hc,h⟩ := SpinArchRowLogFI (200129 + A) B (by positivity) hB
  refine ⟨32 * C, by positivity, ?_⟩
  intro x hx hl D N M₀ M₁ k u α V M hd hdn hn hx0 hx1 hm hk hu hu' ha hM hw hp
  let E := spinCutoffFI x
  let S := (gBoxAll D N).filter (SpinLowFI E)
  have hL : 0 < Real.log x := by linarith
  have hcard : (S.card : ℝ) ≤ 16 * N := by
    exact_mod_cast (Finset.card_filter_le _ _).trans
      (card_gBoxAll_le (D₀ := D) (D₁ := N) (by omega))
  let T := C * M * Real.sqrt x / (Real.log x) ^ B
  have ht : 0 ≤ T := by unfold T; positivity
  rw [SpinArchFormRowsFI hl D N M₀ M₁ k u _ hu]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans
    (b := ∑ _z ∈ S, (T + T)) (Finset.sum_le_sum fun z hz => ?_) ?_)
  · have hz' := (Finset.mem_filter.mp hz).1
    obtain ⟨Q,hq,hq',hw'⟩ := hp z hz'
    have hm' : 1 ≤ SpinModulusFI u E * Q := by
      change 0 < u * 2 ^ E * 8 * Q
      positivity
    have hs (σ : Bool) : |SpinArchRowFI x D N M₀ M₁ k u E hu α V z σ| ≤ T :=
      h x hx hl D N M₀ M₁ k (SpinModulusFI u E * Q) α
        (SpinArchWeightFI x N u E hu z σ (V z)) M z σ hd hdn hn hx0 hx1 hm hk hm'
        (SpinArchSmallModFI hl hu' hq') ha hz' hM
        (fun w hw'' => SpinArchWeightBoundFI (hw z hz' w hw''))
        (SpinArchWeightPeriodicFI hw')
    rw [abs_mul, abs_mul, SpinArchSpinAbsFI hz', mul_one]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ha.bound _)).trans
      ((abs_add_le _ _).trans (add_le_add (hs true) (hs false)))
  · rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ T + T)).trans_eq ?_
    unfold T
    ring

/-- Bookkeeping for any finite nested expansion of the local factor. -/
inductive SpinArchCostFI (x A : ℝ) (D N : ℕ) :
    (GaussianInt → GaussianInt → ℝ) → ℝ → Prop where
  | Single {V : GaussianInt → GaussianInt → ℝ} {M : ℝ}
      (hM : 0 ≤ M) (hV : ∀ z ∈ gBoxAll D N, ∀ w ∈ gBoxAll D N, |V z w| ≤ M)
      (hp : ∀ z ∈ gBoxAll D N, ∃ Q : ℕ, 1 ≤ Q ∧ (Q : ℝ) ≤ (Real.log x) ^ A ∧
        SpinPeriodicFI Q (V z)) : SpinArchCostFI x A D N V M
  | Sum {I : Finset ℕ} {V : ℕ → GaussianInt → GaussianInt → ℝ} {M : ℕ → ℝ} {B : ℝ}
      (h : ∀ i ∈ I, SpinArchCostFI x A D N (V i) (M i)) (hb : ∑ i ∈ I, M i ≤ B) :
      SpinArchCostFI x A D N (fun z w => ∑ i ∈ I, V i z w) B

lemma SpinArchCostFI.SumUniform {x A B M : ℝ} {D N : ℕ} {I : Finset ℕ}
    {V : ℕ → GaussianInt → GaussianInt → ℝ}
    (h : ∀ i ∈ I, SpinArchCostFI x A D N (V i) M) (hb : I.card * M ≤ B) :
    SpinArchCostFI x A D N (fun z w => ∑ i ∈ I, V i z w) B :=
  .Sum (M := fun _ => M) h (by simpa using hb)

lemma SpinArchFormSumFI {x : ℝ} {D N M₀ M₁ k u E : ℕ} {α : ℕ → ℝ}
    (I : Finset ℕ) (V : ℕ → GaussianInt → GaussianInt → ℝ) :
    SpinArchFormFI x D N M₀ M₁ k u E α (fun z w => ∑ i ∈ I, V i z w) =
      ∑ i ∈ I, SpinArchFormFI x D N M₀ M₁ k u E α (V i) := by
  unfold SpinArchFormFI
  rw [Finset.sum_comm (s := I)]
  simp only [Finset.sum_mul, Finset.mul_sum]

lemma SpinArchFormCostFI {x A T : ℝ} {D N M₀ M₁ k u E : ℕ} {α : ℕ → ℝ}
    (ht : 0 ≤ T)
    (h : ∀ (V : GaussianInt → GaussianInt → ℝ) (M : ℝ),
      0 ≤ M → (∀ z ∈ gBoxAll D N, ∀ w ∈ gBoxAll D N, |V z w| ≤ M) →
      (∀ z ∈ gBoxAll D N, ∃ Q : ℕ, 1 ≤ Q ∧ (Q : ℝ) ≤ (Real.log x) ^ A ∧
        SpinPeriodicFI Q (V z)) →
      |SpinArchFormFI x D N M₀ M₁ k u E α V| ≤ T * M)
    {V : GaussianInt → GaussianInt → ℝ} {M : ℝ} (hv : SpinArchCostFI x A D N V M) :
    |SpinArchFormFI x D N M₀ M₁ k u E α V| ≤ T * M := by
  induction hv with
  | Single hm hw hp => exact h _ _ hm hw hp
  | Sum hi hb ih =>
    rw [SpinArchFormSumFI]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ih).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hb ht

noncomputable def SpinArchSmallFI (x : ℝ) : Finset ℕ :=
  Finset.Icc 1 ⌊Real.log x ^ 200000⌋₊

/-- Arbitrary saving after the entire small complementary divisor sum.
The same exponent A can majorize both the local moduli and the total
cost per complementary divisor. -/
theorem SpinArchSmallLogFI (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 16 ≤ x → 2 ≤ Real.log x →
      ∀ (D N M₀ M₁ k : ℕ) (α : ℕ → ℝ) (V : ℕ → GaussianInt → GaussianInt → ℝ),
        2 ≤ D → D ≤ N → N ≤ 2 * D → x ^ ((1 : ℝ) / 5) ≤ (D : ℝ) → (N : ℝ) ≤ x →
        N * M₁ ≤ ⌊x⌋₊ → k ≤ twoAdicCutoffK x →
        PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D N α →
        (∀ u ∈ SpinArchSmallFI x, SpinArchCostFI x A D N (V u) ((Real.log x) ^ A)) →
        |∑ u ∈ SpinArchSmallFI x,
          SpinArchFormFI x D N M₀ M₁ k u (spinCutoffFI x) α (V u)| ≤
          C * N * Real.sqrt x / (Real.log x) ^ B := by
  obtain ⟨C,hc,h⟩ := SpinArchFormLogFI A (200000 + A + B) hA (by positivity)
  refine ⟨C,hc,?_⟩
  intro x hx hl D N M₀ M₁ k α V hd hdn hn hx0 hx1 hm hk ha hv
  let L := Real.log x
  have hp : 0 < L := by unfold L; linarith
  let T := C * N * Real.sqrt x / L ^ (200000 + A + B)
  have ht : 0 ≤ T := by unfold T; positivity
  have hcard : ((SpinArchSmallFI x).card : ℝ) ≤ L ^ 200000 := by
    rw [SpinArchSmallFI, Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.floor_le (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    (le_trans (b := ∑ _u ∈ SpinArchSmallFI x, T * L ^ A) (Finset.sum_le_sum fun u hu => ?_) ?_)
  · obtain ⟨hu₁,hu₂⟩ := Finset.mem_Icc.mp hu
    have hle : (u : ℝ) ≤ L ^ 200000 := (Nat.cast_le.mpr hu₂).trans (Nat.floor_le (by positivity))
    refine SpinArchFormCostFI ht ?_ (hv u hu)
    intro W M hM hw hw'
    refine (h x hx hl D N M₀ M₁ k u α W M hd hdn hn hx0 hx1 hm hk hu₁ hle ha hM hw hw').trans_eq ?_
    unfold T L
    ring
  · rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ T * L ^ A)).trans_eq ?_
    unfold T
    rw [Real.rpow_add hp (200000 + A), Real.rpow_add hp 200000,
      show (200000 : ℝ) = ((200000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
    rfl

private lemma SpinArchSizesFI {x δ : ℝ} {D N : ℕ} (hδ : 0 < δ)
    (hx : 16 ≤ x) (hx' : 2 ≤ x ^ ((1 : ℝ) / 20))
    (hd : ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ D)
    (hn : N ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊) :
    2 ≤ D ∧ x ^ ((1 : ℝ) / 5) ≤ (D : ℝ) ∧ (N : ℝ) ≤ x := by
  have hx1 : 1 ≤ x := by linarith
  have hd' : 2 ≤ x ^ ((1 : ℝ) / 5) := hx'.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
  have hq : x ^ ((1 : ℝ) / 5) ≤ (D : ℝ) := by
    have h : 2 * x ^ ((1 : ℝ) / 5) ≤ x ^ ((1 : ℝ) / 4 + δ) := by
      refine (mul_le_mul_of_nonneg_right hx' (by positivity : 0 ≤ x ^ ((1 : ℝ) / 5))).trans ?_
      rw [← Real.rpow_add (by linarith : 0 < x)]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have ht : x ^ ((1 : ℝ) / 4 + δ) < (D : ℝ) + 1 :=
      (Nat.lt_floor_add_one _).trans_le (by gcongr)
    linarith
  exact ⟨by exact_mod_cast hd'.trans hq, hq, (Nat.cast_le.mpr hn).trans
    ((Nat.floor_le (by positivity)).trans (Real.rpow_le_self_of_one_le hx1 (by linarith)))⟩

open Filter in
/-- A budget with an arbitrary positive constant, uniform in the original
dyadic ranges. The scalar allows a global Euler factor. -/
theorem SpinArchSmallBudgetFI (A ε : ℝ) (hA : 0 < A) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ (δ : ℝ) (D N M₀ M₁ k : ℕ) (α : ℕ → ℝ) (c : ℝ)
      (V : ℕ → GaussianInt → GaussianInt → ℝ),
      0 < δ → ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ D → D ≤ N → N ≤ 2 * D →
      N ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ → N * M₁ ≤ ⌊x⌋₊ → k ≤ twoAdicCutoffK x →
      PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D N α →
      |c| ≤ 1 →
      (∀ u ∈ SpinArchSmallFI x, SpinArchCostFI x A D N (V u) ((Real.log x) ^ A)) →
      |c * ∑ u ∈ SpinArchSmallFI x,
        SpinArchFormFI x D N M₀ M₁ k u (spinCutoffFI x) α (V u)| ≤
        ε * ((N : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42)) := by
  obtain ⟨C,hc,h⟩ := SpinArchSmallLogFI A 43 hA (by norm_num)
  filter_upwards [eventually_ge_atTop (16 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (576 * C / ε)),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).eventually
      (eventually_ge_atTop (2 : ℝ))] with x hx hl ht hx'
  intro δ D N M₀ M₁ k α c V hδ hd hdn hn hn' hm hk ha hcc hv
  obtain ⟨hd2,hx0,hx1⟩ := SpinArchSizesFI hδ hx hx' hd hn'
  have hL : 0 < Real.log x := by linarith
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) hcc).trans
    ((h x hx hl D N M₀ M₁ k α V hd2 hdn hn hx0 hx1 hm hk ha hv).trans ?_)
  rw [show (43 : ℝ) = ((43 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hC : C ≤ Real.log x * ε / 576 := by linarith [(div_le_iff₀ he).mp ht]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg N)) (Real.sqrt_nonneg x))
      (by positivity : 0 ≤ Real.log x ^ 43)).trans_eq ?_
  field_simp

private lemma SpinArchDivCardFI (n : ℕ) : (n.divisors.card : ℝ) ≤ n := by
  have h : n.divisors ⊆ Finset.Icc 1 n := by
    intro d hd
    obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp hd
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn),
      Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd⟩
  exact_mod_cast (Finset.card_le_card h).trans_eq (by rw [Nat.card_Icc, Nat.add_sub_cancel])

private lemma SpinArchCostStepFI {x : ℝ} {D N n m : ℕ} {I : Finset ℕ}
    {V : ℕ → GaussianInt → GaussianInt → ℝ} (hl : 2 ≤ Real.log x)
    (hi : I ⊆ Finset.Icc 1 ⌊Real.log x ^ 800⌋₊) (he : 800 + n ≤ m)
    (h : ∀ i ∈ I, SpinArchCostFI x 203801 D N (V i) (Real.log x ^ n)) :
    SpinArchCostFI x 203801 D N (fun z w => ∑ i ∈ I, V i z w) (Real.log x ^ m) := by
  have hp : 0 < Real.log x := by linarith
  have hc : (I.card : ℝ) ≤ Real.log x ^ 800 := by
    have ht := Finset.card_le_card hi
    rw [Nat.card_Icc, Nat.add_sub_cancel] at ht
    exact (Nat.cast_le.mpr ht).trans (Nat.floor_le (by positivity))
  refine .SumUniform h ((mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_)
  rw [← pow_add]
  exact pow_le_pow_right₀ (by linarith) he

/-- The four indices of the local expansion may have dependent last range.
This only needs the individual periodicity and divisor majorant of each term. -/
theorem SpinArchFourCostFI {x : ℝ} {D N : ℕ} {S H R : Finset ℕ} {T : ℕ → Finset ℕ}
    (hl : 2 ≤ Real.log x)
    (hs : S ⊆ Finset.Icc 1 (P0Clean x ^ 4))
    (hh : H ⊆ Finset.Icc 1 ⌊Real.log x ^ 600⌋₊)
    (hr : R ⊆ Finset.Icc 1 ⌊Real.log x ^ 800⌋₊)
    (ht : ∀ r ∈ R, T r ⊆ Finset.Icc 1 (P0Clean x ^ 4))
    (V : ℕ → ℕ → ℕ → ℕ → GaussianInt → GaussianInt → ℝ)
    (hv : ∀ s ∈ S, ∀ h ∈ H, ∀ r ∈ R, ∀ t ∈ T r, ∀ a : GaussianInt, IsPrimitive a →
      ∀ b, |V s h r t a b| ≤ ((r.divisors.card : ℝ) / r) * (t.divisors.card : ℝ) ^ 5)
    (hp : ∀ s ∈ S, ∀ h ∈ H, ∀ r ∈ R, ∀ t ∈ T r, ∀ a : GaussianInt, IsPrimitive a →
      ∃ Q : ℕ, 1 ≤ Q ∧ (Q : ℝ) ≤ Real.log x ^ 203801 ∧ SpinPeriodicFI Q (V s h r t a)) :
    SpinArchCostFI x 203801 D N (fun z w => ∑ s ∈ S, ∑ h ∈ H, ∑ r ∈ R,
      ∑ t ∈ T r, V s h r t z w) (Real.log x ^ (203801 : ℝ)) := by
  let L := Real.log x
  have hL : 1 ≤ L := by unfold L; linarith
  have hL' : 0 < L := by linarith
  have hP : (P0Clean x : ℝ) ≤ L ^ 100 := by
    unfold P0Clean
    rw [← pow_mul]
    exact Nat.floor_le (by positivity)
  have hP4 : ((P0Clean x ^ 4 : ℕ) : ℝ) ≤ L ^ 400 := by
    rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hP 4).trans_eq (by rw [← pow_mul])
  have hsub : Finset.Icc 1 (P0Clean x ^ 4) ⊆ Finset.Icc 1 ⌊L ^ 800⌋₊ :=
    Finset.Icc_subset_Icc le_rfl (Nat.le_floor (hP4.trans (pow_le_pow_right₀ hL (by decide))))
  have hsub' : H ⊆ Finset.Icc 1 ⌊L ^ 800⌋₊ := hh.trans
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_mono (pow_le_pow_right₀ hL (by decide))))
  have he (y : ℝ) : y ^ (203801 : ℝ) = y ^ (203801 : ℕ) := by
    exact_mod_cast Real.rpow_natCast y 203801
  rw [he]
  refine SpinArchCostStepFI (n := 4400) hl (hs.trans hsub) (by decide) fun s hs' => ?_
  refine SpinArchCostStepFI (n := 3600) hl hsub' (by decide) fun h hh' => ?_
  refine SpinArchCostStepFI (n := 2800) hl hr (by decide) fun r hr' => ?_
  refine SpinArchCostStepFI (n := 2000) hl ((ht r hr').trans hsub) (by decide) fun t ht' => ?_
  refine .Single (by unfold L at hL'; positivity) ?_ ?_
  · intro a ha b _
    have ht1 := (Nat.cast_le.mpr (Finset.mem_Icc.mp (ht r hr' ht')).2).trans hP4
    have hr1 := (Finset.mem_Icc.mp (hr hr')).1
    refine (hv s hs' h hh' r hr' t ht' a (mem_gBoxAll_iff.mp ha).1 b).trans ?_
    refine (mul_le_of_le_one_left (by positivity)
      ((div_le_one (by positivity)).mpr (SpinArchDivCardFI r))).trans ?_
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) ((SpinArchDivCardFI t).trans ht1) 5).trans_eq
      (by rw [← pow_mul])
  · intro a ha
    rw [he]
    exact hp s hs' h hh' r hr' t ht' a (mem_gBoxAll_iff.mp ha).1

lemma SpinArchSeparateFI {x c : ℝ} {D N M₀ M₁ k u E : ℕ} {α β : ℕ → ℝ}
    {W V : GaussianInt → GaussianInt → ℝ}
    (h : ∀ a b : GaussianInt, α a.norm.toNat * α b.norm.toNat * W a b =
      c * β a.norm.toNat * β b.norm.toNat * V a b) :
    SpinArchFormFI x D N M₀ M₁ k u E α W = c * SpinArchFormFI x D N M₀ M₁ k u E β V := by
  unfold SpinArchFormFI
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold midCoefFI
  linear_combination archMain k (1 / Real.log x ^ 44) M₀ M₁ i.1 i.2 *
    SpinArchPhaseFI x N u E i.1 i.2 * h i.1 i.2

open Filter in
/-- Direct interface to a separated local approximation. -/
theorem SpinArchLocalBudgetFI (A ε : ℝ) (hA : 0 < A) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ (δ : ℝ) (D N M₀ M₁ k : ℕ) (α β : ℕ → ℝ) (c : ℝ)
      (W V : ℕ → GaussianInt → GaussianInt → ℝ),
      0 < δ → ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ D → D ≤ N → N ≤ 2 * D →
      N ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ → N * M₁ ≤ ⌊x⌋₊ → k ≤ twoAdicCutoffK x →
      PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D N β →
      |c| ≤ 1 →
      (∀ u ∈ SpinArchSmallFI x, ∀ a b : GaussianInt,
        α a.norm.toNat * α b.norm.toNat * W u a b =
          c * β a.norm.toNat * β b.norm.toNat * V u a b) →
      (∀ u ∈ SpinArchSmallFI x, SpinArchCostFI x A D N (V u) ((Real.log x) ^ A)) →
      |∑ u ∈ SpinArchSmallFI x, SpinArchFormFI x D N M₀ M₁ k u (spinCutoffFI x) α (W u)| ≤
        ε * ((N : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42)) := by
  filter_upwards [SpinArchSmallBudgetFI A ε hA he] with x hx
  intro δ D N M₀ M₁ k α β c W V hδ hd hdn hn hn' hm hk hb hc hw hv
  refine le_trans (le_of_eq (congrArg abs ?_))
    (hx δ D N M₀ M₁ k β c V hδ hd hdn hn hn' hm hk hb hc hv)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun u hu => SpinArchSeparateFI (hw u hu)

/-- Original small-u sum, before extending the summation domain. -/
noncomputable def SpinArchOriginalFI (x δ : ℝ) (D N M₀ M₁ k : ℕ) (α : ℕ → ℝ) :=
  ∑ u ∈ SpinArchSmallFI x, ∑ i ∈ SpinLowPairsFI x δ D N (spinCutoffFI x),
    midCoefFI x k M₀ M₁ α i * spinSummandFI x N u i.1 i.2

/-- An exact signed remainder. U is the local factor on the extended box
before the arithmetic approximation, and W its periodic approximation. -/
theorem SpinArchRemainderFI (x δ : ℝ) (D N M₀ M₁ k : ℕ) (α : ℕ → ℝ)
    (U W : ℕ → GaussianInt → GaussianInt → ℝ) :
    SpinArchOriginalFI x δ D N M₀ M₁ k α =
      (∑ u ∈ SpinArchSmallFI x, SpinArchFormFI x D N M₀ M₁ k u (spinCutoffFI x) α (W u)) +
      (∑ u ∈ SpinArchSmallFI x, ((∑ i ∈ SpinLowPairsFI x δ D N (spinCutoffFI x),
        midCoefFI x k M₀ M₁ α i * spinSummandFI x N u i.1 i.2) -
        SpinArchFormFI x D N M₀ M₁ k u (spinCutoffFI x) α (U u))) +
      (∑ u ∈ SpinArchSmallFI x, SpinArchFormFI x D N M₀ M₁ k u (spinCutoffFI x) α
        (fun z w => U u z w - W u z w)) := by
  unfold SpinArchOriginalFI SpinArchFormFI
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
  ring

open Filter in
theorem SpinArchOriginalBudgetFI (A ε : ℝ) (hA : 0 < A) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ (δ : ℝ) (D N M₀ M₁ k : ℕ) (α β : ℕ → ℝ) (c : ℝ)
      (U W V : ℕ → GaussianInt → GaussianInt → ℝ),
      0 < δ → ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ D → D ≤ N → N ≤ 2 * D →
      N ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ → N * M₁ ≤ ⌊x⌋₊ → k ≤ twoAdicCutoffK x →
      PrimeFactoredCoeff ⌊Real.exp ((Real.log x) ^ ((2 : ℝ) / 3))⌋₊ D N β →
      |c| ≤ 1 →
      (∀ u ∈ SpinArchSmallFI x, ∀ a b : GaussianInt,
        α a.norm.toNat * α b.norm.toNat * W u a b =
          c * β a.norm.toNat * β b.norm.toNat * V u a b) →
      (∀ u ∈ SpinArchSmallFI x, SpinArchCostFI x A D N (V u) ((Real.log x) ^ A)) →
      |SpinArchOriginalFI x δ D N M₀ M₁ k α| ≤
        ε * ((N : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42)) +
        |∑ u ∈ SpinArchSmallFI x, ((∑ i ∈ SpinLowPairsFI x δ D N (spinCutoffFI x),
          midCoefFI x k M₀ M₁ α i * spinSummandFI x N u i.1 i.2) -
          SpinArchFormFI x D N M₀ M₁ k u (spinCutoffFI x) α (U u))| +
        |∑ u ∈ SpinArchSmallFI x, SpinArchFormFI x D N M₀ M₁ k u (spinCutoffFI x) α
          (fun z w => U u z w - W u z w)| := by
  filter_upwards [SpinArchLocalBudgetFI A ε hA he] with x hx
  intro δ D N M₀ M₁ k α β c U W V hδ hd hdn hn hn' hm hk hb hc hw hv
  rw [SpinArchRemainderFI x δ D N M₀ M₁ k α U W]
  exact (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans (add_le_add_left
    (hx δ D N M₀ M₁ k α β c W V hδ hd hdn hn hn' hm hk hb hc hw hv) _)) _)

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical
noncomputable section

private lemma spin_budget_absorb {x : ℝ} {N : ℕ} (hL : 10 ^ 16 ≤ Real.log x)
    (hn : 1 ≤ N) :
    midScaleFI x N * (N : ℝ) ^ 2 * (10 ^ 8 / (Real.log x) ^ 50) ≤
      1 / 128 * midBudgetFI x N := by
  have h1 : 1 ≤ Real.log x := by linarith
  have h8 := hL.trans (le_self_pow₀ h1 (by decide : (8 : ℕ) ≠ 0))
  have hn' : (0 : ℝ) < N := by positivity
  calc _ = ((N : ℝ) * Real.sqrt x) * (10 ^ 8 / (Real.log x) ^ 50) := by
        unfold midScaleFI
        field_simp
    _ ≤ ((N : ℝ) * Real.sqrt x) * (1 / (128 * 576 * (Real.log x) ^ 42)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right
        (show (10 : ℝ) ^ 8 * (128 * 576) ≤ (Real.log x) ^ 8 by linarith) (show 0 ≤ (Real.log x) ^ 42 by positivity)]
    _ = _ := by unfold midBudgetFI; ring

private lemma spin_arch_le {x : ℝ} {D N k M₀ M₁ : ℕ}
    (hx : 0 < x) (hL : 16 ≤ Real.log x) (hd : 1 ≤ D) (hdn : D ≤ N) (hn : N ≤ 2 * D)
    (hm : N * M₁ ≤ ⌊x⌋₊) {i : GaussianInt × GaussianInt} (hi : i ∈ midBoxFI D N) :
    |archMain k (1 / (Real.log x) ^ 44) M₀ M₁ i.1 i.2| ≤
      midScaleFI x N * (188 * Real.log x) := by
  obtain ⟨hz,hy⟩ := Finset.mem_product.mp hi
  obtain ⟨hd', h16,_⟩ := mid_smoothing_params hL
  have hl : 0 < Real.log x := by linarith
  have hs := mid_rad_scale hx (hd.trans hdn) hm
  have hlog : Real.log (2 / (1 / (Real.log x) ^ 44)) ≤ 47 * Real.log x := by
    rw [div_div_eq_mul_div, div_one, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9, Real.log_le_sub_one_of_pos hl]
  refine (abs_archMain_le_of_mem_gBoxAll hd' (h16.trans (by norm_num)) hd hn hz hy).trans ?_
  calc _ = Real.sqrt (2 * (M₁ : ℝ)) / Real.sqrt N *
            (2 * Real.log (2 / (1 / (Real.log x) ^ 44))) := by ring
    _ ≤ Real.sqrt (2 * (M₁ : ℝ)) / Real.sqrt N * (2 * (47 * Real.log x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (by norm_num)) (by positivity)
    _ ≤ _ := (mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq (by ring)

private lemma spin_alpha_bound {α : ℕ → ℝ} (ha : ∀ n, |α n| ≤ 1)
    (i : GaussianInt × GaussianInt) :
    |α i.1.norm.toNat * α i.2.norm.toNat| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ha _)).trans (ha _)

private lemma spinCoefFI_tighter {x : ℝ} {D N k M₀ M₁ : ℕ}
    (hx : 0 < x) (hL : 16 ≤ Real.log x) (hd : 1 ≤ D) (hdn : D ≤ N) (hn : N ≤ 2 * D)
    (hm : N * M₁ ≤ ⌊x⌋₊) {α : ℕ → ℝ} (ha : ∀ n, |α n| ≤ 1)
    {i : GaussianInt × GaussianInt} (hi : i ∈ midBoxFI D N) :
    ‖(midCoefFI x k M₀ M₁ α i : ℂ)‖ ≤ midScaleFI x N * (188 * Real.log x) := by
  rw [Complex.norm_real, Real.norm_eq_abs, midCoefFI, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (spin_alpha_bound ha i)).trans (spin_arch_le hx hL hd hdn hn hm hi)


lemma spinCoefFI_bound {x : ℝ} {D N k M₀ M₁ : ℕ}
    (hx : 0 < x) (hL : 16 ≤ Real.log x) (hd : 1 ≤ D) (hdn : D ≤ N) (hn : N ≤ 2 * D)
    (hm : N * M₁ ≤ ⌊x⌋₊) {α : ℕ → ℝ} (ha : ∀ n, |α n| ≤ 1)
    {i : GaussianInt × GaussianInt} (hi : i ∈ midBoxFI D N) :
    ‖(midCoefFI x k M₀ M₁ α i : ℂ)‖ ≤ midScaleFI x N * (200 * Real.log x) := by
  have hl : 0 < Real.log x := by linarith
  have hs : 0 ≤ midScaleFI x N := by unfold midScaleFI; positivity
  exact (spinCoefFI_tighter hx hL hd hdn hn hm ha hi).trans
    (mul_le_mul_of_nonneg_left (by linarith) hs)

lemma spinSmoothCoefFI_bound {x : ℝ} {D N k M₀ M₁ : ℕ}
    (hx : 0 < x) (hL : 16 ≤ Real.log x) (hd : 1 ≤ D) (hdn : D ≤ N) (hn : N ≤ 2 * D)
    (hm : N * M₁ ≤ ⌊x⌋₊) {α : ℕ → ℝ} (ha : ∀ n, |α n| ≤ 1)
    {i : GaussianInt × GaussianInt} (hi : i ∈ midBoxFI D N) :
    ‖(midSmoothCoefFI x k M₀ M₁ α i : ℂ)‖ ≤ midScaleFI x N * (200 * Real.log x) := by
  have hl : 1 ≤ Real.log x := by linarith
  have hs : 0 ≤ midScaleFI x N := by unfold midScaleFI; positivity
  have hh := spinCoefFI_tighter (k := k) (M₀ := M₀) hx hL hd hdn hn hm ha hi
  have he : ‖(midCoefFI x k M₀ M₁ α i : ℂ) - (midSmoothCoefFI x k M₀ M₁ α i : ℂ)‖ ≤
      midScaleFI x N * (2400 / (Real.log x) ^ 76) := by
    obtain ⟨hz, hy⟩ := Finset.mem_product.mp hi
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      midCoefFI, midSmoothCoefFI, ← mul_sub, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (spin_alpha_bound ha i)).trans
      (mid_arch_error hx hL hd hdn hn hm hz hy)
  refine (norm_le_norm_add_norm_sub' _ (midCoefFI x k M₀ M₁ α i : ℂ)).trans ?_
  rw [norm_sub_rev]
  refine (add_le_add hh he).trans ?_
  rw [← mul_add]
  have h76 := hL.trans (le_self_pow₀ hl (by decide : (76 : ℕ) ≠ 0))
  apply mul_le_mul_of_nonneg_left _ hs
  linarith only [hL, div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2400)
    (by norm_num : (0 : ℝ) < 16) h76]

lemma spin_general_smooth_sum {x : ℝ} {D N k M₀ M₁ : ℕ}
    (hx : 0 < x) (hL : 10 ^ 16 ≤ Real.log x) (hd : 1 ≤ D) (hdn : D ≤ N) (hn : N ≤ 2 * D)
    (hm : N * M₁ ≤ ⌊x⌋₊) 
    (W : GaussianInt × GaussianInt → ℂ)
    (hw : ∑ i ∈ midBoxFI D N, ‖W i‖ ≤ 10000 * (N : ℝ) ^ 2 * (Real.log x) ^ 6) {α : ℕ → ℝ} (ha : ∀ n, |α n| ≤ 1) :
    ‖(∑ i ∈ midBoxFI D N, (midCoefFI x k M₀ M₁ α i : ℂ) * W i) -
      ∑ i ∈ midBoxFI D N, (midSmoothCoefFI x k M₀ M₁ α i : ℂ) * W i‖ ≤
      1 / 128 * midBudgetFI x N := by
  have hl : 16 ≤ Real.log x := by linarith
  have h1 : 1 ≤ Real.log x := by linarith
  have hs : 0 ≤ midScaleFI x N := by unfold midScaleFI; positivity
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun i =>
    midScaleFI x N * (2400 / (Real.log x) ^ 76) * ‖W i‖) ?_).trans ?_)
  · intro i hi
    obtain ⟨hz, hy⟩ := Finset.mem_product.mp hi
    rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      midCoefFI, midSmoothCoefFI, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _) (spin_alpha_bound ha i)).trans
      (mid_arch_error hx hl hd hdn hn hm hz hy)) (norm_nonneg _)
  · rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left hw
      (by positivity)).trans (le_trans ?_ (spin_budget_absorb hL (hd.trans hdn)))
    calc _ = midScaleFI x N * (N : ℝ) ^ 2 * (24000000 / (Real.log x) ^ 70) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div₀ (by norm_num) (by norm_num)
        (by positivity) (pow_le_pow_right₀ h1 (by decide))) (by positivity)


theorem spinSmoothTransferFI (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 40) :
    ∃ X : ℝ, 16 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      ∀ (D N M₀ M₁ k : ℕ) (α : ℕ → ℝ),
        ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ D →
        D ≤ N → N ≤ 2 * D → N ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ →
        1 ≤ M₀ → M₀ ≤ M₁ → M₁ ≤ 2 * M₀ → N * M₁ ≤ ⌊x⌋₊ →
        x / (2 * (Real.log x) ^ 8) ≤ (D : ℝ) * M₀ →
        k ≤ twoAdicCutoffK x → (∀ n, |α n| ≤ 1) →
        ∀ W : GaussianInt × GaussianInt → ℂ,
          (∀ i ∈ midBoxFI D N, gCross i.1 i.2 = 0 → W i = 0) →
          (∀ i ∈ midBoxFI D N, gCross i.1 i.2 ≠ 0 →
            ‖W i‖ ≤ 2 * (Real.log x) ^ 2 * ((gCross i.1 i.2).natAbs.divisors.card : ℝ) ^ 2) →
          ‖(∑ i ∈ superGoodOffPos x δ D N, (midCoefFI x k M₀ M₁ α i : ℂ) * W i) -
            ∑ i ∈ midBoxFI D N, (midSmoothCoefFI x k M₀ M₁ α i : ℂ) * W i‖ ≤
            1 / 64 * midBudgetFI x N := by
  obtain ⟨X, hX, ho⟩ := sum_off_superGood_tau_sq_le δ hδ hδ'
  obtain ⟨Y,hY⟩ := Filter.eventually_atTop.1
    (Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (10 ^ 16)))
  refine ⟨max X Y, hX.trans (le_max_left _ _), ?_⟩
  intro x hx D N M₀ M₁ k α hd hdn hn hnx hm₀ hmm hm₁ hm hsz hk ha W hw₀ hw
  have hxX := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := le_trans (by norm_num) (hX.trans hxX)
  have hx0 : 0 < x := by linarith
  have hL := hY x ((le_max_right _ _).trans hx)
  have hl : 16 ≤ Real.log x := by linarith
  have hd1 : 1 ≤ D := (Nat.le_floor (by rw [Nat.cast_one]
                                        exact Real.one_le_rpow hx1 (by positivity))).trans hd
  have hn1 := hd1.trans hdn
  have hn1' : (1 : ℝ) ≤ N := by exact_mod_cast hn1
  have hnx' : (N : ℝ) ≤ x := (Nat.cast_le.mpr
    ((Nat.le_mul_of_pos_right N (hm₀.trans hmm)).trans hm)).trans (Nat.floor_le hx0.le)
  let w (i : GaussianInt × GaussianInt) := if i ∈ midBoxFI D N then ‖W i‖ else 0
  have ho' := ho x hxX D N M₀ M₁ k α w hd hdn hn hnx hm₀ hmm hm₁ hm hsz hk ha
    (by
      intro i hi
      unfold w
      split
      · rw [hw₀ i ‹_› hi, norm_zero]
      · rfl)
    (by
      intro i hi
      unfold w
      split
      · rw [abs_of_nonneg (norm_nonneg _)]; exact hw _ ‹_› hi
      · rw [abs_zero]; positivity)
  have hmass : ∑ i ∈ midBoxFI D N, ‖W i‖ ≤ 10000 * (N : ℝ) ^ 2 * (Real.log x) ^ 6 := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun i => gCross i.1 i.2 = 0)]
    rw [Finset.sum_eq_zero (fun i hi => by
      obtain ⟨hb,hc⟩ := Finset.mem_filter.mp hi
      rw [hw₀ i hb hc, norm_zero]), zero_add]
    refine (Finset.sum_le_sum fun i hi => hw i (Finset.mem_filter.mp hi).1
      (Finset.mem_filter.mp hi).2).trans ?_
    rw [← Finset.mul_sum]
    have hh := sum_nonzero_gCross_divisors_pow_le 2 hd1 hdn hn
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < N) hnx'
    have h4 : (Real.log (N : ℝ) + 1) ^ (2 ^ (2 : ℕ)) ≤ (2 * Real.log x) ^ 4 :=
      pow_le_pow_left₀ (by linarith [Real.log_nonneg hn1']) (by linarith) 4
    refine (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left h4 (by positivity)))
      (by positivity)).trans ?_
    nlinarith only [show 0 ≤ (N : ℝ) ^ 2 * (Real.log x) ^ 6 by positivity]
  have hsm := spin_general_smooth_sum (k := k) (M₀ := M₀) hx0 hL hd1 hdn hn hm W hmass ha
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add ?_ hsm).trans
    (le_of_eq (show 1 / 128 * midBudgetFI x N + 1 / 128 * midBudgetFI x N =
      1 / 64 * midBudgetFI x N by ring)))
  have hsub : superGoodOffPos x δ D N ⊆ midBoxFI D N :=
    fun _ hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).1
  rw [norm_sub_rev, ← Finset.sum_sdiff_eq_sub hsub]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans ho')
  intro i hi
  have hb := (Finset.mem_sdiff.mp hi).1
  unfold w
  split
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_norm]
    exact le_rfl
  · contradiction

end
end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
open scoped Classical
noncomputable section

abbrev SpinWindowIndexFI := (ℤ × ℤ) × (ℤ × ℤ)

private def windowAxisFI (x : ℝ) : Finset ℤ :=
  Finset.Icc (-⌈(Real.log x) ^ 900⌉) ⌈(Real.log x) ^ 900⌉

def spinWindowCellsFI (x : ℝ) : Finset SpinWindowIndexFI :=
  let B := windowAxisFI x ×ˢ windowAxisFI x
  B ×ˢ B

private def windowStepFI (x : ℝ) (D : ℕ) := Real.sqrt D / (Real.log x) ^ 900

private def windowIndexFI (x : ℝ) (D : ℕ) (z : GaussianInt) : ℤ × ℤ :=
  (⌊(z.re : ℝ) / windowStepFI x D⌋, ⌊(z.im : ℝ) / windowStepFI x D⌋)

def spinWindowLeftFI (x : ℝ) (D : ℕ) (i : SpinWindowIndexFI) (z : GaussianInt) : ℝ :=
  if windowIndexFI x D z = i.1 then 1 else 0

def spinWindowRightFI (x : ℝ) (D : ℕ) (i : SpinWindowIndexFI) (y : GaussianInt) : ℝ :=
  if windowIndexFI x D y = i.2 then 1 else 0

def spinWindowExactFI (T : ℕ) (σ : Bool) (z y : GaussianInt) (r : ℕ) : ℝ :=
  if decide (0 ≤ gCross z y) = σ ∧ T * r ≤ (gCross z y).natAbs then 1 else 0

private def windowInFI (D : ℕ) (z : GaussianInt) : Prop :=
  |(z.re : ℝ)| ≤ Real.sqrt D ∧ |(z.im : ℝ)| ≤ Real.sqrt D

private def windowMeetsFI (x : ℝ) (D T : ℕ) (σ : Bool) (i : SpinWindowIndexFI) (r : ℕ) : Prop :=
  ∃ z y : GaussianInt, windowInFI D z ∧ windowInFI D y ∧
    windowIndexFI x D z = i.1 ∧ windowIndexFI x D y = i.2 ∧ spinWindowExactFI T σ z y r = 1

def spinWindowModFI (x : ℝ) (D T : ℕ) (σ : Bool) (i : SpinWindowIndexFI) (r : ℕ) : ℝ :=
  if windowMeetsFI x D T σ i r then 1 else 0

def spinWindowApproxFI (x : ℝ) (D T : ℕ) (σ : Bool) (z y : GaussianInt) (r : ℕ) : ℝ :=
  ∑ i ∈ spinWindowCellsFI x,
    spinWindowLeftFI x D i z * spinWindowRightFI x D i y * spinWindowModFI x D T σ i r

lemma spinWindowLeftBoundFI (x : ℝ) (D : ℕ) (i : SpinWindowIndexFI) (z : GaussianInt) :
    |spinWindowLeftFI x D i z| ≤ 1 := by unfold spinWindowLeftFI; split <;> simp

lemma spinWindowRightBoundFI (x : ℝ) (D : ℕ) (i : SpinWindowIndexFI) (z : GaussianInt) :
    |spinWindowRightFI x D i z| ≤ 1 := by unfold spinWindowRightFI; split <;> simp

lemma spinWindowModBoundFI (x : ℝ) (D T : ℕ) (σ : Bool) (i : SpinWindowIndexFI) (r : ℕ) :
    |spinWindowModFI x D T σ i r| ≤ 1 := by unfold spinWindowModFI; split <;> simp

private lemma windowLookupFI (x : ℝ) (D T : ℕ) (σ : Bool) (z y : GaussianInt) (r : ℕ) :
    spinWindowApproxFI x D T σ z y r =
      if (windowIndexFI x D z, windowIndexFI x D y) ∈ spinWindowCellsFI x then
        spinWindowModFI x D T σ (windowIndexFI x D z, windowIndexFI x D y) r else 0 := by
  unfold spinWindowApproxFI
  rw [← Finset.sum_ite_eq _ _ (fun i => spinWindowModFI x D T σ i r)]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hz : windowIndexFI x D z = i.1 <;> by_cases hy : windowIndexFI x D y = i.2 <;>
    simp only [spinWindowLeftFI, spinWindowRightFI, hz, hy, ↓reduceIte,
      one_mul, zero_mul, mul_zero] <;> simp_all [Prod.ext_iff]

lemma spinWindowApproxBoundFI (x : ℝ) (D T : ℕ) (σ : Bool) (z y : GaussianInt) (r : ℕ) :
    |spinWindowApproxFI x D T σ z y r| ≤ 1 := by
  rw [windowLookupFI]
  split
  · exact spinWindowModBoundFI _ _ _ _ _ _
  · simp

theorem spinWindowCardFI {x : ℝ} (hx : 2 ≤ Real.log x) :
    ((spinWindowCellsFI x).card : ℝ) ≤ (Real.log x) ^ 4000 := by
  let m := (Real.log x) ^ 900
  have hh : 1 ≤ Real.log x := by linarith
  have hm : 1 ≤ m := one_le_pow₀ hh
  have hc := Int.le_ceil m
  have hp : 0 ≤ ⌈m⌉ := by exact_mod_cast (show (0 : ℝ) ≤ ⌈m⌉ by linarith)
  have ha : ((windowAxisFI x).card : ℝ) ≤ (Real.log x) ^ 1000 := by
    unfold windowAxisFI
    rw [Int.card_Icc]
    change (((⌈m⌉ + 1 - -⌈m⌉).toNat : ℕ) : ℝ) ≤ _
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    calc
      _ ≤ 5 * m := by linarith [Int.ceil_lt_add_one m]
      _ ≤ Real.log x ^ 3 * m :=
        mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_left₀ (by norm_num) hx 3]) (by linarith)
      _ ≤ _ := by unfold m; rw [← pow_add]; exact pow_le_pow_right₀ hh (by decide)
  unfold spinWindowCellsFI
  simp only [Finset.card_product, Nat.cast_mul]
  calc
    _ ≤ ((Real.log x) ^ 1000 * (Real.log x) ^ 1000) *
        ((Real.log x) ^ 1000 * (Real.log x) ^ 1000) := by gcongr
    _ = _ := by rw [← pow_add, ← pow_add]

private lemma windowBoundsFI {D₀ D : ℕ} {z : GaussianInt} (hz : z ∈ gBoxAll D₀ D) :
    windowInFI D z := by
  have h := (mem_gBoxAll_iff.mp hz).2.2.2
  rw [gnorm_eq] at h
  have h' : (z.re : ℝ) ^ 2 + (z.im : ℝ) ^ 2 ≤ D := by exact_mod_cast h
  constructor <;> rw [Real.le_sqrt (by positivity) (by positivity), sq_abs] <;> nlinarith

set_option maxRecDepth 8192 in
private lemma windowAxisMemFI {x v : ℝ} {D : ℕ} (hx : 2 ≤ Real.log x)
    (hD : 1 ≤ D) (hv : |v| ≤ Real.sqrt D) :
    ⌊v / windowStepFI x D⌋ ∈ windowAxisFI x := by
  have hs : 0 < windowStepFI x D := by unfold windowStepFI; positivity
  have h : |v / windowStepFI x D| ≤ (Real.log x) ^ 900 := by
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
    unfold windowStepFI
    rwa [mul_div_cancel₀ _ (by positivity)]
  obtain ⟨lo, hi⟩ := abs_le.mp (h.trans (Int.le_ceil _))
  refine Finset.mem_Icc.mpr ⟨Int.le_floor.mpr ?_, ?_⟩
  · rw [Int.cast_neg]; exact lo
  · exact_mod_cast (Int.floor_le _).trans hi

private lemma windowMemFI {x : ℝ} {D : ℕ} {z y : GaussianInt} (hx : 2 ≤ Real.log x)
    (hD : 1 ≤ D) (hz : windowInFI D z) (hy : windowInFI D y) :
    (windowIndexFI x D z, windowIndexFI x D y) ∈ spinWindowCellsFI x :=
  Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨windowAxisMemFI hx hD hz.1,
    windowAxisMemFI hx hD hz.2⟩, Finset.mem_product.mpr ⟨windowAxisMemFI hx hD hy.1,
    windowAxisMemFI hx hD hy.2⟩⟩
private lemma windowCloseFI {a b h : ℝ} (hh : 0 < h) (he : ⌊a / h⌋ = ⌊b / h⌋) :
    |a - b| ≤ h := by
  have ha := Int.floor_le (a / h)
  have hb := Int.floor_le (b / h)
  have ha' := Int.lt_floor_add_one (a / h)
  have hb' := Int.lt_floor_add_one (b / h)
  rw [he] at ha ha'
  rw [← div_le_one hh, ← abs_of_pos hh, ← abs_div, sub_div, abs_le]
  constructor <;> linarith

private lemma windowProductFI {a b a' b' h d : ℝ}
    (ha : |a - a'| ≤ h) (hb : |b - b'| ≤ h) (ha' : |a'| ≤ d) (hb' : |b| ≤ d) :
    |a * b - a' * b'| ≤ 2 * h * d := by
  rw [show a * b - a' * b' = (a - a') * b + (b - b') * a' by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, two_mul, add_mul]
  exact add_le_add (mul_le_mul ha hb' (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hb ha' (abs_nonneg _) ((abs_nonneg _).trans hb))

set_option maxRecDepth 16384 in
private lemma windowCrossFI {x : ℝ} {D : ℕ} {z y a b : GaussianInt}
    (hx : 2 ≤ Real.log x) (hD : 1 ≤ D)
    (ha : windowInFI D a) (hy : windowInFI D y)
    (hez : windowIndexFI x D a = windowIndexFI x D z)
    (hey : windowIndexFI x D b = windowIndexFI x D y) :
    |(gCross z y : ℝ) - (gCross a b : ℝ)| ≤ 4 * D / (Real.log x) ^ 900 := by
  have hs : 0 < windowStepFI x D := by unfold windowStepFI; positivity
  have hz₁ := windowCloseFI hs (congrArg Prod.fst hez.symm)
  have hz₂ := windowCloseFI hs (congrArg Prod.snd hez.symm)
  have hy₁ := windowCloseFI hs (congrArg Prod.fst hey.symm)
  have hy₂ := windowCloseFI hs (congrArg Prod.snd hey.symm)
  have h₁ := windowProductFI hz₁ hy₂ ha.1 hy.2
  have h₂ := windowProductFI hz₂ hy₁ ha.2 hy.1
  unfold gCross
  push_cast
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  unfold windowStepFI
  rw [show (4 : ℝ) * D = 4 * (Real.sqrt D) ^ 2 by rw [Real.sq_sqrt (by positivity)]]
  ring

private def windowSignFI (σ : Bool) (n : ℤ) : ℤ := if σ then n else -n

private lemma windowExactIffFI {T r : ℕ} {σ : Bool} {z y : GaussianInt}
    (hT : 1 ≤ T) (hr : 1 ≤ r) :
    spinWindowExactFI T σ z y r = 1 ↔ (↑(T * r) : ℤ) ≤ windowSignFI σ (gCross z y) := by
  have hp : 0 < T * r := Nat.mul_pos hT hr
  cases σ <;> simp [spinWindowExactFI, windowSignFI] <;> omega

private lemma windowSignedCloseFI {m n : ℤ} {E : ℝ} (σ : Bool)
    (h : |(m : ℝ) - (n : ℝ)| ≤ E) :
    (windowSignFI σ n : ℝ) - windowSignFI σ m ≤ E := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  cases σ <;> simp [windowSignFI] <;> linarith

private lemma windowGapFI {T r : ℕ} {σ : Bool} {c : ℤ} {E : ℝ}
    (hr : 1 ≤ r) (hd : r ∣ c.natAbs)
    (h₁ : windowSignFI σ c < (↑(T * r) : ℤ))
    (h₂ : (↑(T * r) : ℝ) - windowSignFI σ c ≤ E) :
    ∃ k ∈ Finset.Icc 1 ⌊E / r⌋₊, c = windowSignFI σ (↑(T * r) - ↑(r * k)) := by
  have hd' : (r : ℤ) ∣ windowSignFI σ c := by
    cases σ <;> simp [windowSignFI, Int.natCast_dvd, hd]
  have hd'' : (r : ℤ) ∣ (↑(T * r) : ℤ) - windowSignFI σ c :=
    dvd_sub (by rw [Nat.cast_mul]; exact dvd_mul_left _ _) hd'
  obtain ⟨k, hk⟩ := hd''
  have hpos : 0 < k := pos_of_mul_pos_right (hk ▸ sub_pos.mpr h₁) (by positivity : (0:ℤ) ≤ r)
  lift k to ℕ using hpos.le
  have hk' : ((↑(T * r) : ℤ) : ℝ) - (windowSignFI σ c : ℝ) = (r : ℝ) * k := by
    exact_mod_cast hk
  rw [Int.cast_natCast] at hk'
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  refine ⟨k, Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor ?_⟩, ?_⟩
  · rw [le_div_iff₀ hr', mul_comm, ← hk']
    exact h₂
  · rw [Nat.cast_mul r k, ← hk, sub_sub_cancel]
    cases σ <;> simp [windowSignFI]

private def windowErrorFI (x : ℝ) (D T : ℕ) (σ : Bool) (zz : GaussianInt × GaussianInt)
    (r : ℕ) : ℝ :=
  |spinWindowApproxFI x D T σ zz.1 zz.2 r - spinWindowExactFI T σ zz.1 zz.2 r|

private lemma windowErrorLeFI (x : ℝ) (D T : ℕ) (σ : Bool) (zz : GaussianInt × GaussianInt)
    (r : ℕ) : windowErrorFI x D T σ zz r ≤ 1 := by
  unfold windowErrorFI
  rw [windowLookupFI]
  unfold spinWindowModFI spinWindowExactFI
  split_ifs <;> norm_num

set_option maxRecDepth 16384 in
private lemma windowBoundaryFI {x : ℝ} {D₀ D T r : ℕ} {σ : Bool} {zz : GaussianInt × GaussianInt}
    (hx : 2 ≤ Real.log x) (hD : 1 ≤ D) (hT : 1 ≤ T) (hr : 1 ≤ r)
    (hz : zz ∈ gBoxAll D₀ D ×ˢ gBoxAll D₀ D) (hd : r ∣ (gCross zz.1 zz.2).natAbs)
    (hne : windowErrorFI x D T σ zz r ≠ 0) :
    ∃ k ∈ Finset.Icc 1 ⌊4 * (D : ℝ) / (Real.log x) ^ 900 / r⌋₊,
      gCross zz.1 zz.2 = windowSignFI σ (↑(T * r) - ↑(r * k)) := by
  obtain ⟨hz, hy⟩ := Finset.mem_product.mp hz
  have hz' := windowBoundsFI hz
  have hy' := windowBoundsFI hy
  unfold windowErrorFI at hne
  rw [windowLookupFI, ite_eq_left (windowMemFI hx hD hz' hy')] at hne
  have hn : spinWindowExactFI T σ zz.1 zz.2 r ≠ 1 := by
    intro he
    have h : windowMeetsFI x D T σ
        (windowIndexFI x D zz.1, windowIndexFI x D zz.2) r :=
      ⟨zz.1, zz.2, hz', hy', rfl, rfl, he⟩
    simp [spinWindowModFI, h, he] at hne
  have hm : windowMeetsFI x D T σ (windowIndexFI x D zz.1, windowIndexFI x D zz.2) r := by
    by_contra h
    have he : spinWindowExactFI T σ zz.1 zz.2 r = 0 := by
      unfold spinWindowExactFI at hn ⊢
      split <;> simp_all
    simp [spinWindowModFI, h, he] at hne
  obtain ⟨a, b, ha, _, hea, heb, he⟩ := hm
  have hs := (windowExactIffFI hT hr).mp he
  have hs' : (↑(T * r) : ℝ) ≤ windowSignFI σ (gCross a b) := by exact_mod_cast hs
  refine windowGapFI hr hd (lt_of_not_ge (mt (windowExactIffFI hT hr).mpr hn)) ?_
  exact (sub_le_sub hs' le_rfl).trans (windowSignedCloseFI σ
    (windowCrossFI hx hD ha hy' hea heb))

set_option maxRecDepth 16384 in
private lemma windowRowFI {x : ℝ} {D₀ D T r : ℕ} {σ : Bool} {S : Finset (GaussianInt × GaussianInt)}
    (hx : 2 ≤ Real.log x) (h0 : 1 ≤ D₀) (h01 : D₀ ≤ D) (h12 : D ≤ 2 * D₀)
    (hT : 1 ≤ T) (hr : 1 ≤ r) (hS : S ⊆ gBoxAll D₀ D ×ˢ gBoxAll D₀ D)
    (hd : ∀ zz ∈ S, r ∣ (gCross zz.1 zz.2).natAbs) :
    ∑ zz ∈ S, windowErrorFI x D T σ zz r ≤
      (4 * D / (Real.log x) ^ 900 * (90 * (D : ℝ))) * (1 / r) := by
  let E := 4 * (D : ℝ) / (Real.log x) ^ 900
  let I := Finset.Icc 1 ⌊E / r⌋₊
  let c (k : ℕ) := windowSignFI σ (↑(T * r) - ↑(r * k))
  let f (zz : GaussianInt × GaussianInt) (k : ℕ) : ℝ :=
    if gCross zz.1 zz.2 = c k then 1 else 0
  have hf (zz) (k) : 0 ≤ f zz k := by unfold f; split <;> simp
  have hpt (zz) (hz : zz ∈ S) :
      windowErrorFI x D T σ zz r ≤ ∑ k ∈ I, f zz k := by
    by_cases he : windowErrorFI x D T σ zz r = 0
    · rw [he]; exact Finset.sum_nonneg fun k _ => hf zz k
    obtain ⟨k, hk, hck⟩ := windowBoundaryFI hx (h0.trans h01) hT hr (hS hz) (hd zz hz) he
    refine (windowErrorLeFI _ _ _ _ _ _).trans ?_
    have hk' : f zz k = 1 := ite_eq_left hck
    exact hk'.ge.trans (Finset.single_le_sum (fun j _ => hf zz j) (show k ∈ I from hk))
  have hcol (k : ℕ) : ∑ zz ∈ S, f zz k ≤ 90 * D := by
    apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg hS (fun zz _ _ => hf zz k))
    unfold f
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact card_gCross_eq_le h0 h01 h12 (c k)
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun k (_ : k ∈ I) => hcol k)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc : (I.card : ℝ) ≤ E / r := by
    unfold I
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    apply Nat.floor_le
    unfold E
    positivity
  refine (mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ 90 * D)).trans_eq ?_
  unfold E
  ring

private lemma windowNumericalFI {x : ℝ} {D : ℕ}
    (hx : 2 ≤ Real.log x) (hD : 1 ≤ D) (hDx : (D : ℝ) ≤ x) :
    (4 * D / (Real.log x) ^ 900 * (90 * (D : ℝ))) * (Real.log D + 1) ≤
      (D : ℝ) ^ 2 / (Real.log x) ^ 850 := by
  have hu : 1 ≤ Real.log x := by linarith
  have hp : 0 < Real.log x := by linarith
  have hd : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  have h : 360 * (Real.log D + 1) ≤ (Real.log x) ^ 50 := by
    have h10 : (720 : ℝ) ≤ (Real.log x) ^ 10 :=
      (by norm_num : (720 : ℝ) ≤ 2 ^ 10).trans (pow_le_pow_left₀ (by norm_num) hx 10)
    calc
      _ ≤ 720 * Real.log x := by linarith [Real.log_le_log hd hDx]
      _ ≤ (Real.log x) ^ 10 * Real.log x := mul_le_mul_of_nonneg_right h10 hp.le
      _ ≤ _ := by rw [← pow_succ]; exact pow_le_pow_right₀ hu (by decide)
  calc
    _ = (D : ℝ) ^ 2 / (Real.log x) ^ 900 * (360 * (Real.log D + 1)) := by ring
    _ ≤ (D : ℝ) ^ 2 / (Real.log x) ^ 900 * (Real.log x) ^ 50 :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      rw [show 900 = 850 + 50 by decide, pow_add]
      field_simp

set_option maxRecDepth 16384 in
/-- Simultaneous control of all thresholds in a family of complementary divisor sums.
The sign is fixed, and each point pair may have its own divisor subset. -/
theorem spinWindowErrorFI {x : ℝ} {D₀ D T : ℕ} {S : Finset (GaussianInt × GaussianInt)}
    (hx : 2 ≤ Real.log x) (h0 : 1 ≤ D₀) (h01 : D₀ ≤ D) (h12 : D ≤ 2 * D₀)
    (hDx : (D : ℝ) ≤ x) (hT : 1 ≤ T) (σ : Bool) (hS : S ⊆ gBoxAll D₀ D ×ˢ gBoxAll D₀ D)
    (A : GaussianInt × GaussianInt → Finset ℕ)
    (hA : ∀ zz ∈ S, ∀ r ∈ A zz, 1 ≤ r ∧ r ≤ D ∧ r ∣ (gCross zz.1 zz.2).natAbs) :
    (∑ zz ∈ S, ∑ r ∈ A zz, |spinWindowApproxFI x D T σ zz.1 zz.2 r -
      spinWindowExactFI T σ zz.1 zz.2 r|) ≤ (D : ℝ) ^ 2 / (Real.log x) ^ 850 := by
  let B := 4 * D / (Real.log x) ^ 900 * (90 * (D : ℝ))
  let f (zz : GaussianInt × GaussianInt) (r : ℕ) := windowErrorFI x D T σ zz r
  have hD := h0.trans h01
  have heq : (∑ zz ∈ S, ∑ r ∈ A zz, f zz r) =
      ∑ r ∈ Finset.Icc 1 D, ∑ zz ∈ S with r ∈ A zz, f zz r := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun zz hz => ?_
    rw [← Finset.sum_filter]
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun hr => ⟨⟨(hA zz hz r hr).1, (hA zz hz r hr).2.1⟩, hr⟩, And.right⟩
  change (∑ zz ∈ S, ∑ r ∈ A zz, f zz r) ≤ _
  rw [heq]
  refine le_trans (b := ∑ r ∈ Finset.Icc 1 D, B * (1 / r)) ?_ ?_
  · apply Finset.sum_le_sum
    intro r hr
    exact windowRowFI hx h0 h01 h12 hT (Finset.mem_Icc.mp hr).1
      (fun zz hz => hS (Finset.mem_filter.mp hz).1)
      (fun zz hz => (hA zz (Finset.mem_filter.mp hz).1 r (Finset.mem_filter.mp hz).2).2.2)
  · rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (harmonic_sum_Icc_le hD) (show 0 ≤ B by unfold B; positivity)).trans
      (windowNumericalFI hx hD hDx)

lemma spinWindowCleanIffFI {t H : ℕ} {z y : GaussianInt} (ht : 1 ≤ t) (hH : 1 ≤ H)
    (hq : (gCross z y).natAbs = t * qClean z y) (σ : Bool) (r : ℕ) :
    spinWindowExactFI (t * H) σ z y r = 1 ↔
      decide (0 ≤ gCross z y) = σ ∧ r ≤ qClean z y / H := by
  have hiff : t * H * r ≤ (gCross z y).natAbs ↔ r ≤ qClean z y / H := by
    rw [hq, Nat.mul_assoc, Nat.mul_le_mul_left_iff ht, Nat.le_div_iff_mul_le hH, Nat.mul_comm H r]
  simp [spinWindowExactFI, hiff]

set_option maxRecDepth 16384 in
theorem spinWindowWeightedErrorFI {x : ℝ} {D₀ D T : ℕ} {S : Finset (GaussianInt × GaussianInt)}
    (hx : 2 ≤ Real.log x) (h0 : 1 ≤ D₀) (h01 : D₀ ≤ D) (h12 : D ≤ 2 * D₀)
    (hDx : (D : ℝ) ≤ x) (hT : 1 ≤ T) (σ : Bool) (hS : S ⊆ gBoxAll D₀ D ×ˢ gBoxAll D₀ D)
    (A : GaussianInt × GaussianInt → Finset ℕ)
    (hA : ∀ zz ∈ S, ∀ r ∈ A zz, 1 ≤ r ∧ r ≤ D ∧ r ∣ (gCross zz.1 zz.2).natAbs)
    (W : GaussianInt × GaussianInt → ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hW : ∀ zz ∈ S, ∀ r ∈ A zz, |W zz r| ≤ B) :
    |(∑ zz ∈ S, ∑ r ∈ A zz, W zz r * spinWindowExactFI T σ zz.1 zz.2 r) -
      (∑ zz ∈ S, ∑ r ∈ A zz, W zz r * spinWindowApproxFI x D T σ zz.1 zz.2 r)| ≤
      B * ((D : ℝ) ^ 2 / (Real.log x) ^ 850) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (spinWindowErrorFI hx h0 h01 h12 hDx hT σ hS A hA) hB)
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun zz hz => ?_)
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => ?_)
  rw [← mul_sub, abs_mul, abs_sub_comm]
  exact mul_le_mul_of_nonneg_right (hW zz hz r hr) (abs_nonneg _)



end
end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
