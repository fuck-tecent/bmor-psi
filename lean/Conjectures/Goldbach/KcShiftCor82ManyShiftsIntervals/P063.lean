import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P013
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P040
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P044
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P017
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P010

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.F.Perron.
Source SHA256 7033d4c4ed23b2253cbf9b24c22a384cc9733af0e3302d98abc00589c5fac90c; Git blob e17c6a1688723a80ed1588645f0e7d7e7373028f.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-! The Perron step of Corollary 6.2 (paper p. 35 to 36): `PerronStmt`.
The truncated Perron formula on `Re s = 0` (KcCor28.perronKernel, via `perron_weighted`) with
the half-integer endpoints `⌈u a⌉ - 1/2`, `⌊v a⌋ + 1/2` and the height `T = L^Z`,
`Z = 2C + E + 4`; Theorem 2.3 with the weight `h` applied to `ν(m) m^(it)` and `β_n n^(it)`
(condition (d*) from KcShiftLem22); the error of the truncation is counted in progressions
(PerronErr), with `∑_{a ∈ A} 1/a ≤ V` and `V⁻¹ #A ≤ exp (4 k lam k)` (Struct). -/

namespace KcShiftTII.F

open Finset Complex

/-- The asymptotic conditions on `L = log x`. -/
theorem ev_bounds (Z P δ θ₂ ζ C₂ K : ℝ) (hZ : 0 ≤ Z) (hδ : 0 < δ) (hθ0 : 0 < θ₂)
    (hθζ : θ₂ < ζ) (hθ1 : θ₂ < 1) (_hK : 0 ≤ K) :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → 98 ≤ L ∧ C₂ ≤ L ∧ (Z + 4) * Real.log L ≤ L ∧
      2 * L ^ θ₂ ≤ L ^ ζ ∧ 6 * L ^ (P + 1) * Real.exp (K * L ^ θ₂) ≤ Real.exp (δ * L) := by
  have h1 : ∀ᶠ L : ℝ in Filter.atTop, 98 ≤ L := Filter.eventually_ge_atTop 98
  have h2 : ∀ᶠ L : ℝ in Filter.atTop, C₂ ≤ L := Filter.eventually_ge_atTop C₂
  have h3 : ∀ᶠ L : ℝ in Filter.atTop, (Z + 4) * Real.log L ≤ L := by
    have hb := Real.isLittleO_log_id_atTop.bound (c := 1 / (Z + 4)) (by positivity)
    filter_upwards [hb, Filter.eventually_ge_atTop 1] with L hL hL1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL1), id,
      abs_of_pos (by linarith)] at hL
    have h' : (Z + 4) * Real.log L ≤ (Z + 4) * (1 / (Z + 4) * L) :=
      mul_le_mul_of_nonneg_left hL (by positivity)
    have e : (Z + 4) * (1 / (Z + 4) * L) = L := by field_simp
    linarith
  have h4 : ∀ᶠ L : ℝ in Filter.atTop, 2 * L ^ θ₂ ≤ L ^ ζ := by
    have hb := (tendsto_rpow_atTop (sub_pos.mpr hθζ)).eventually_ge_atTop 2
    filter_upwards [hb, Filter.eventually_gt_atTop 0] with L hL hL0
    have e : L ^ ζ = L ^ (ζ - θ₂) * L ^ θ₂ := by rw [← Real.rpow_add hL0]; ring_nf
    rw [e]; exact mul_le_mul_of_nonneg_right hL (by positivity)
  have h5 : ∀ᶠ L : ℝ in Filter.atTop, K * L ^ θ₂ ≤ δ / 2 * L := by
    have hb := (tendsto_rpow_atTop (sub_pos.mpr hθ1)).eventually_ge_atTop (2 * K / δ)
    filter_upwards [hb, Filter.eventually_gt_atTop 0] with L hL hL0
    have e : L ^ (1 - θ₂) * L ^ θ₂ = L := by
      rw [← Real.rpow_add hL0]; simp
    have hp : 0 ≤ L ^ θ₂ := by positivity
    calc K * L ^ θ₂ = δ / 2 * (2 * K / δ * L ^ θ₂) := by field_simp
      _ ≤ δ / 2 * (L ^ (1 - θ₂) * L ^ θ₂) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right hL hp
      _ = δ / 2 * L := by rw [e]
  have h6 : ∀ᶠ L : ℝ in Filter.atTop, 6 * L ^ (P + 1) ≤ Real.exp (δ / 2 * L) := by
    have hb := (isLittleO_rpow_exp_pos_mul_atTop (P + 1) (half_pos hδ)).bound
      (c := 1 / 6) (by norm_num)
    filter_upwards [hb, Filter.eventually_gt_atTop 0] with L hL hL0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL0 _),
      abs_of_pos (Real.exp_pos _)] at hL
    linarith
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp (h1.and (h2.and (h3.and (h4.and (h5.and h6)))))
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hL₀ L hL
  refine ⟨a1, a2, a3, a4, ?_⟩
  calc 6 * L ^ (P + 1) * Real.exp (K * L ^ θ₂) ≤
        Real.exp (δ / 2 * L) * Real.exp (δ / 2 * L) :=
        mul_le_mul a6 (Real.exp_le_exp.mpr a5) (by positivity) (by positivity)
    _ = Real.exp (δ * L) := by rw [← Real.exp_add]; ring_nf

theorem half_ne_sub (y n : ℕ) : (y : ℝ) ≠ (n : ℝ) - 1 / 2 := by
  intro h
  have h2 : (2 * y + 1 : ℝ) = 2 * n := by linarith
  have h3 : (2 * y + 1 : ℕ) = 2 * n := by exact_mod_cast h2
  omega

theorem half_ne_add (y n : ℕ) : (y : ℝ) ≠ (n : ℝ) + 1 / 2 := by
  intro h
  have h2 : (2 * y : ℝ) = 2 * n + 1 := by linarith
  have h3 : (2 * y : ℕ) = 2 * n + 1 := by exact_mod_cast h2
  omega

/-- The half-integer endpoints. -/
theorem interval_iff (u v : ℝ) (hv : 0 ≤ v) (y : ℕ) :
    ((⌈u⌉₊ : ℝ) - 1 / 2 < y ∧ (y : ℝ) < (⌊v⌋₊ : ℝ) + 1 / 2) ↔ (u ≤ y ∧ (y : ℝ) ≤ v) := by
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have h3 : ⌈u⌉₊ ≤ y := by
        by_contra hc
        push Not at hc
        have h4 : ((y + 1 : ℕ) : ℝ) ≤ ⌈u⌉₊ := by exact_mod_cast hc
        push_cast at h4; linarith
      exact Nat.ceil_le.mp h3
    · have h3 : y ≤ ⌊v⌋₊ := by
        by_contra hc
        push Not at hc
        have h4 : ((⌊v⌋₊ + 1 : ℕ) : ℝ) ≤ y := by exact_mod_cast hc
        push_cast at h4; linarith
      exact (Nat.le_floor_iff hv).mp h3
  · rintro ⟨h1, h2⟩
    have b1 : (⌈u⌉₊ : ℝ) ≤ y := by exact_mod_cast Nat.ceil_le.mpr h1
    have b2 : (y : ℝ) ≤ ⌊v⌋₊ := by exact_mod_cast Nat.le_floor h2
    constructor <;> linarith

/-- The sum of Corollary 6.2 as a sum over triples with the interval condition. -/
theorem lhs_eq (a b M₂ : ℕ) (P : ℕ → Prop) [DecidablePred P] (A : Finset ℕ) (ν β c : ℕ → ℂ)
    (V : ℂ) (N : ℤ) (u v : ℕ → ℝ) (hv : ∀ a', 0 ≤ v a') :
    ∑ m ∈ Finset.Ioc a b, ν m * ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter P,
        β n * V * ∑ a' ∈ A.filter (fun a' => 0 < ((m * n : ℕ) : ℤ) - N ∧
            a' ∣ (((m * n : ℕ) : ℤ) - N).toNat ∧ u a' ≤ ((m * n : ℕ) : ℝ) ∧
            ((m * n : ℕ) : ℝ) ≤ v a'),
          c ((((m * n : ℕ) : ℤ) - N).toNat / a') =
    ∑ i ∈ (Finset.Ioc a b ×ˢ (Finset.Ioc M₂ (2 * M₂)).filter P) ×ˢ A,
      if (⌈u i.2⌉₊ : ℝ) - 1 / 2 < ((i.1.1 * i.1.2 : ℕ) : ℝ) ∧
          ((i.1.1 * i.1.2 : ℕ) : ℝ) < (⌊v i.2⌋₊ : ℝ) + 1 / 2
      then ν i.1.1 * (β i.1.2 * V * (if 0 < ((i.1.1 * i.1.2 : ℕ) : ℤ) - N ∧
          i.2 ∣ (((i.1.1 * i.1.2 : ℕ) : ℤ) - N).toNat
        then c ((((i.1.1 * i.1.2 : ℕ) : ℤ) - N).toNat / i.2) else 0)) else 0 := by
  rw [Finset.sum_product, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_filter]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a' _
  have hiff := interval_iff (u a') (v a') (hv a') (m * n)
  by_cases hA : u a' ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ v a'
  · rw [if_pos (hiff.mpr hA)]
    by_cases hB : 0 < ((m * n : ℕ) : ℤ) - N ∧ a' ∣ (((m * n : ℕ) : ℤ) - N).toNat
    · rw [if_pos ⟨hB.1, hB.2, hA.1, hA.2⟩, if_pos hB]
    · rw [if_neg (fun h => hB ⟨h.1, h.2.1⟩), if_neg hB]
  · rw [if_neg (fun h => hA (hiff.mp h)), if_neg (fun h => hA ⟨h.2.2.1, h.2.2.2⟩)]
    ring

/-- The weighted twisted sum as the bilinear sum of Theorem 2.3. -/
theorem hB_eq (a b M₂ : ℕ) (P : ℕ → Prop) [DecidablePred P] (A : Finset ℕ)
    (ν β c h : ℕ → ℂ) (V : ℂ) (N : ℤ) (t : ℝ) :
    ∑ i ∈ (Finset.Ioc a b ×ˢ (Finset.Ioc M₂ (2 * M₂)).filter P) ×ˢ A,
      h i.2 * (ν i.1.1 * (β i.1.2 * V * (if 0 < ((i.1.1 * i.1.2 : ℕ) : ℤ) - N ∧
          i.2 ∣ (((i.1.1 * i.1.2 : ℕ) : ℤ) - N).toNat
        then c ((((i.1.1 * i.1.2 : ℕ) : ℤ) - N).toNat / i.2) else 0))) *
        ((i.1.1 * i.1.2 : ℕ) : ℂ) ^ (I * (t : ℂ)) =
    ∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc M₂ (2 * M₂),
      (if a < m ∧ m ≤ b then ν m * (m : ℂ) ^ (I * (t : ℂ)) else 0) *
      (if P n then β n * (n : ℂ) ^ (I * (t : ℂ)) else 0) *
      (if 0 < ((m * n : ℕ) : ℤ) - N then
        V * ∑ a' ∈ A.filter (fun a' => a' ∣ (((m * n : ℕ) : ℤ) - N).toNat),
          h a' * c ((((m * n : ℕ) : ℤ) - N).toNat / a') else 0) := by
  rw [Finset.sum_product, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mem_Ioc] at hm
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  rw [if_pos hm]
  by_cases hP : P n
  · rw [if_pos hP, if_pos hP]
    by_cases hU : 0 < ((m * n : ℕ) : ℤ) - N
    · rw [if_pos hU, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a' _
      dsimp only
      rw [show ((m * n : ℕ) : ℂ) ^ (I * (t : ℂ)) = (m : ℂ) ^ (I * (t : ℂ)) * (n : ℂ) ^ (I * (t : ℂ)) by
        rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]]
      by_cases hd : a' ∣ (((m * n : ℕ) : ℤ) - N).toNat
      · rw [if_pos ⟨hU, hd⟩, if_pos hd]; ring
      · rw [if_neg (fun h' => hd h'.2), if_neg hd]; ring
    · rw [if_neg hU, mul_zero]
      apply Finset.sum_eq_zero
      intro a' _
      rw [if_neg (fun h' => hU h'.1)]; ring
  · rw [if_neg hP, if_neg hP]; ring

open Classical in
/-- `V⁻¹ ∑_{a ∈ A} 1/a ≤ 1`. -/
theorem inv_V_sum_le {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (h : Adm k lam) :
    ‖(1 / (Vmass x N k lam : ℂ))‖ * ∑ a' ∈ Aset x N k lam, (1 : ℝ) / (a' : ℝ) ≤ 1 := by
  rcases (Aset x N k lam).eq_empty_or_nonempty with hA | hA
  · rw [hA, Finset.sum_empty, mul_zero]; exact zero_le_one
  have hmem : ∀ a' ∈ Aset x N k lam, 1 ≤ a' ∧ InA x N k lam a' := by
    intro a' ha'
    have h1 := Finset.mem_filter.mp ha'
    exact ⟨(Finset.mem_Icc.mp h1.1).1, h1.2⟩
  have hS := sum_inv_le_V h (Aset x N k lam) (fun a' ha' => (hmem a' ha').2)
  have hpos : 0 < ∑ a' ∈ Aset x N k lam, (1 : ℝ) / (a' : ℝ) := by
    apply Finset.sum_pos _ hA
    intro a' ha'
    have : (1 : ℝ) ≤ a' := by exact_mod_cast (hmem a' ha').1
    positivity
  have hV : 0 < Vmass x N k lam := lt_of_lt_of_le hpos hS
  rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hV, one_div,
    inv_mul_le_iff₀ hV]
  linarith

open Classical in
/-- `V⁻¹ #A ≤ exp (4 k lam k)`. -/
theorem inv_V_card_le {x : ℝ} {N : ℤ} {k : ℕ} {lam : ℕ → ℝ} (h : Adm k lam) :
    ‖(1 / (Vmass x N k lam : ℂ))‖ * ((Aset x N k lam).card : ℝ) ≤
      Real.exp (4 * (k : ℝ) * lam k) := by
  rcases (Aset x N k lam).eq_empty_or_nonempty with hA | hA
  · rw [hA, Finset.card_empty, Nat.cast_zero, mul_zero]; positivity
  have hmem : ∀ a' ∈ Aset x N k lam, 1 ≤ a' ∧ InA x N k lam a' := by
    intro a' ha'
    have h1 := Finset.mem_filter.mp ha'
    exact ⟨(Finset.mem_Icc.mp h1.1).1, h1.2⟩
  obtain ⟨a₀, ha₀⟩ := hA
  have hS := sum_inv_le_V h {a₀} (fun a' ha' => by
    rw [Finset.mem_singleton] at ha'; rw [ha']; exact (hmem a₀ ha₀).2)
  rw [Finset.sum_singleton] at hS
  have ha₀1 : (1 : ℝ) ≤ a₀ := by exact_mod_cast (hmem a₀ ha₀).1
  have hV : 0 < Vmass x N k lam := lt_of_lt_of_le (by positivity) hS
  have hVinv : 1 / Vmass x N k lam ≤ a₀ := by
    rw [div_le_iff₀ hV]
    rw [div_le_iff₀ (by linarith)] at hS
    linarith
  have hE : (a₀ : ℝ) ≤ Real.exp (2 * (k : ℝ) * lam k) := le_exp_top h (hmem a₀ ha₀).2
  have hcard : ((Aset x N k lam).card : ℝ) ≤ Real.exp (2 * (k : ℝ) * lam k) := by
    have hsub : Aset x N k lam ⊆ Finset.Icc 1 ⌊Real.exp (2 * (k : ℝ) * lam k)⌋₊ := by
      intro a' ha'
      rw [Finset.mem_Icc]
      refine ⟨(hmem a' ha').1, Nat.le_floor (le_exp_top h (hmem a' ha').2)⟩
    have h1 := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
    calc ((Aset x N k lam).card : ℝ) ≤ (⌊Real.exp (2 * (k : ℝ) * lam k)⌋₊ : ℝ) := by
          exact_mod_cast h1
      _ ≤ _ := Nat.floor_le (by positivity)
  rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hV]
  calc 1 / Vmass x N k lam * ((Aset x N k lam).card : ℝ) ≤
        Real.exp (2 * (k : ℝ) * lam k) * Real.exp (2 * (k : ℝ) * lam k) :=
        mul_le_mul (le_trans hVinv hE) hcard (by positivity) (by positivity)
    _ = Real.exp (4 * (k : ℝ) * lam k) := by rw [← Real.exp_add]; ring_nf

theorem norm_nu_le (p : Prop) [Decidable p] (m : ℕ) :
    ‖(if p then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0)‖ ≤ 1 := by
  split_ifs
  · rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  · simp

theorem norm_natCpow_le (m : ℕ) (hm : 0 < m) (t : ℝ) : ‖(m : ℂ) ^ (I * (t : ℂ))‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hm]
  simp

open Classical in
set_option maxHeartbeats 8000000 in
/-- The Perron step: Theorem 2.3 with weights implies Corollary 6.2. -/
theorem perronStmt_holds : PerronStmt := by
  intro hT23 θ₂ ζ ι ϱ δ C E ζβ k hP N hN
  obtain ⟨C₀, hC₀, x₀, hx₀, hmain⟩ := hT23 θ₂ ζ ι ϱ δ C E ζβ k hP N hN
  obtain ⟨hθ0, hθ1, hθζ, hζ1, hζh, hι, hϱ1, hϱ2, hδ, hδ2, hC, hE, hζβ, hF, hk, hιk⟩ := hP
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have htpar : 0 < tpar C E ζ ζβ ι ϱ k := by
    unfold tpar
    have h1 : 0 < (1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - Fpar C E ζ ζβ) := by linarith
    have h2 := lt_min one_pos h1
    linarith
  have hA₀ : 0 < A0par C E ζ ζβ ι ϱ k := by unfold A0par; linarith
  have hA₁ : 0 < A1par C E ζ ζβ ι ϱ k := by unfold A1par; linarith
  have hB₀ : 0 < B0par δ C E ζ ζβ ι ϱ k := by
    unfold B0par
    have h0 : 0 < 2 * (k : ℝ) * ι := by positivity
    have h1 : 0 < 12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 3) := by
      linarith
    exact lt_of_lt_of_le h1 (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨C₂, hC₂, x₁, hx₁, h22⟩ := Conjectures.Goldbach.KcShiftLem22RoughMoebiusCharacter δ
    (A0par C E ζ ζβ ι ϱ k) (A1par C E ζ ζβ ι ϱ k + 1) ζ hδ hA₀ (by linarith) (by linarith) hζ1 N hN
  obtain ⟨L₀, hL₀⟩ := ev_bounds (2 * C + E + 4) (C + E / 2) δ θ₂ ζ C₂ (4 * (k : ℝ))
    (by positivity) hδ hθ0 hθζ (by linarith) (by positivity)
  refine ⟨(2 * C + E + 4 + 4) * C₀ + 1, by positivity, max (max x₀ x₁) (Real.exp L₀),
    le_trans hx₀ (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro x hx lam hfam M₁ M₂ hR a b ha hb u v huv β hβ hβs c hc
  have hxx₀ : x₀ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxx₁ : x₁ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp L₀ ≤ x := le_trans (le_max_right _ _) hx
  have hx3 : 3 ≤ x := le_trans hx₀ hxx₀
  have hxpos : 0 < x := by linarith
  have hLL₀ : L₀ ≤ Real.log x := by
    rw [← Real.log_exp L₀]; exact Real.log_le_log (Real.exp_pos _) hxe
  obtain ⟨e98, eC₂, eZ, eθ, eexp⟩ := hL₀ (Real.log x) hLL₀
  have hfam' := hfam
  obtain ⟨hlam1, hlamk, hlam7⟩ := hfam'
  obtain ⟨hM₁δ, hM₂δ, hX1, hX2, -, -, -, -⟩ := hR
  set L := Real.log x with hLdef
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlogL : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hL0]
    have := Real.exp_one_lt_d9
    linarith
  have hexpL : Real.exp L = x := Real.exp_log hxpos
  have hxδ : 1 ≤ x ^ δ := Real.one_le_rpow (by linarith) hδ.le
  have hM₁r : (1 : ℝ) ≤ M₁ := le_trans hxδ hM₁δ
  have hM₂r : (1 : ℝ) ≤ M₂ := le_trans hxδ hM₂δ
  have hM₁1 : 1 ≤ M₁ := by exact_mod_cast hM₁r
  have hM₂1 : 1 ≤ M₂ := by exact_mod_cast hM₂r
  have hM₁x : (M₁ : ℝ) ≤ x := by nlinarith
  have hB₀L : B0par δ C E ζ ζβ ι ϱ k ≤ B0par δ C E ζ ζβ ι ϱ k * Real.log L :=
    le_mul_of_one_le_right hB₀.le hlogL
  have hadm : Adm k lam := ⟨by linarith, hlam7⟩
  have hcop : ∀ a' ∈ Aset x N k lam, ∀ m : ℕ, (m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ)) →
      Nat.Coprime m a' := by
    intro a' ha' m hm
    rcases hm with h1 | h1
    · rw [h1]; exact Nat.coprime_one_left a'
    · have hA : InA x N k lam a' := (Finset.mem_filter.mp ha').2
      apply coprime_of_rough hadm hA
      have : Real.exp (2 * lam k) ≤ Real.exp (L ^ ζ) := Real.exp_le_exp.mpr (by linarith)
      linarith
  set Z : ℝ := 2 * C + E + 4 with hZ
  have hZ4 : 4 ≤ Z := by rw [hZ]; linarith
  set T : ℝ := L ^ Z with hT
  set ℓ : ℝ := L + 10 with hℓ
  set Λ₀ : ℝ := 2 + Real.log (max 1 (T * ℓ)) with hΛ₀
  have hTL : L ≤ T := by
    rw [hT]
    calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ Z := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hT4 : 4 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hℓ0 : 0 < ℓ := by rw [hℓ]; linarith
  have hTℓ1 : 1 ≤ T * ℓ := by nlinarith
  have hmaxTℓ : max 1 (T * ℓ) = T * ℓ := max_eq_right hTℓ1
  have hlogT : Real.log T = Z * Real.log L := Real.log_rpow hL0 Z
  have hlogℓ : Real.log ℓ ≤ 1 + Real.log L := by
    have h2L : ℓ ≤ 2 * L := by rw [hℓ]; linarith
    have := Real.log_le_log hℓ0 h2L
    rw [Real.log_mul (by norm_num) hL0.ne'] at this
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    linarith
  have hΛ₀le : Λ₀ ≤ (Z + 4) * Real.log L := by
    rw [hΛ₀, hmaxTℓ, Real.log_mul hT0.ne' hℓ0.ne', hlogT]
    nlinarith
  have hΛ₀L : Λ₀ ≤ L := le_trans hΛ₀le eZ
  have hΛ₀0 : 0 ≤ Λ₀ := by
    rw [hΛ₀]
    have := Real.log_nonneg (le_max_left 1 (T * ℓ))
    linarith
  have hTx3 : T ≤ x ^ 3 := by
    rw [hT, Real.rpow_def_of_pos hL0, ← hexpL, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have : Z * Real.log L ≤ L := le_trans (by nlinarith) eZ
    push_cast; nlinarith
  have hsqrtT : Real.sqrt T = L ^ (Z / 2) := by
    rw [Real.sqrt_eq_rpow, hT, ← Real.rpow_mul hL0.le]; ring_nf
  -- the endpoints
  have hv0 : ∀ y, 0 ≤ v y := fun y => le_trans (huv y).1.le (huv y).2.1
  have hα : ∀ y, 0 < (⌈u y⌉₊ : ℝ) - 1 / 2 := by
    intro y
    have h1 : 1 ≤ ⌈u y⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (huv y).1).ne'
    have h2 : (1 : ℝ) ≤ ⌈u y⌉₊ := by exact_mod_cast h1
    linarith
  have hβ0 : ∀ y, 0 < (⌊v y⌋₊ : ℝ) + 1 / 2 := fun y => by positivity
  have hαβ : ∀ y, (⌈u y⌉₊ : ℝ) - 1 / 2 ≤ (⌊v y⌋₊ : ℝ) + 1 / 2 := by
    intro y
    have h1 : ⌈u y⌉₊ ≤ ⌈v y⌉₊ := Nat.ceil_mono (huv y).2.1
    have h2 := Nat.ceil_le_floor_add_one (v y)
    have h3 : (⌈u y⌉₊ : ℝ) ≤ (⌊v y⌋₊ : ℝ) + 1 := by exact_mod_cast le_trans h1 h2
    linarith
  have hℓαβ : ∀ y, Real.log ((⌊v y⌋₊ : ℝ) + 1 / 2) - Real.log ((⌈u y⌉₊ : ℝ) - 1 / 2) ≤ ℓ := by
    intro y
    have hfl : (⌊v y⌋₊ : ℝ) ≤ 5 * x := le_trans (Nat.floor_le (hv0 y)) (huv y).2.2
    have h1 : Real.log ((⌊v y⌋₊ : ℝ) + 1 / 2) ≤ Real.log (6 * x) :=
      Real.log_le_log (hβ0 y) (by linarith)
    rw [Real.log_mul (by norm_num) hxpos.ne'] at h1
    have h6 : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num); linarith
    have hc1 : (1 : ℝ) ≤ ⌈u y⌉₊ := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (huv y).1).ne'
    have h2 : Real.log (1 / 2) ≤ Real.log ((⌈u y⌉₊ : ℝ) - 1 / 2) :=
      Real.log_le_log (by norm_num) (by linarith)
    have h3 : Real.log (1 / 2) = - Real.log 2 := by
      rw [one_div, Real.log_inv]
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    rw [hℓ]
    linarith
  -- the data of the sums
  set ν : ℕ → ℂ := fun m => if m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ) then
    ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0 with hν
  set Vc : ℂ := 1 / (Vmass x N k lam : ℂ) with hVc
  set F : (ℕ × ℕ) × ℕ → ℂ := fun i => ν i.1.1 * (β i.1.2 * Vc *
    (if 0 < ((i.1.1 * i.1.2 : ℕ) : ℤ) - N ∧ i.2 ∣ (((i.1.1 * i.1.2 : ℕ) : ℤ) - N).toNat
      then c ((((i.1.1 * i.1.2 : ℕ) : ℤ) - N).toNat / i.2) else 0)) with hFdef
  set s := (Finset.Ioc a b ×ˢ (Finset.Ioc M₂ (2 * M₂)).filter
    (fun n => Nat.Coprime n N.natAbs)) ×ˢ Aset x N k lam with hs
  set B : ℝ := C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) with hBdef
  have hLC : 1 ≤ L ^ C := Real.one_le_rpow hL1 hC.le
  have hS1 : 1 ≤ Sbound k lam := by
    unfold Sbound
    have h1 : 0 ≤ ∑ i ∈ Finset.Icc 1 k, lam i := by
      apply Finset.sum_nonneg
      intro i hi
      rw [Finset.mem_Icc] at hi
      exact (lam_pos hadm i hi.1 hi.2).le
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h3 : 0 ≤ (∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 := div_nonneg h1 h2.le
    linarith
  have hB0 : 0 ≤ B := by
    rw [hBdef]
    have := Real.rpow_nonneg hL0.le (-(E / 2))
    have : (0 : ℝ) ≤ (M₁ : ℝ) * M₂ := by positivity
    have : 0 ≤ Sbound k lam := by linarith
    positivity
  -- Step 1: the sum as a sum over triples
  have hLHS := lhs_eq a b M₂ (fun n => Nat.Coprime n N.natAbs) (Aset x N k lam) ν β c Vc N u v hv0
  refine le_trans (le_of_eq (congrArg norm hLHS)) ?_
  -- Step 2: Theorem 2.3 at every height
  have hB : ∀ t : ℝ, |t| ≤ T → ∀ h : ℕ → ℂ, (∀ y, ‖h y‖ ≤ 1) →
      ‖∑ i ∈ s, h i.2 * F i * ((i.1.1 * i.1.2 : ℕ) : ℂ) ^ (I * (t : ℂ))‖ ≤ B := by
    intro t ht h hh
    have htx : |t| ≤ x ^ 3 := le_trans ht hTx3
    refine le_trans (le_of_eq (congrArg norm (hB_eq a b M₂ (fun n => Nat.Coprime n N.natAbs)
      (Aset x N k lam) ν β c h Vc N t))) ?_
    have hcoef : Coeffs x N C ζ ζβ a b M₂ (2 * M₂)
        (fun m => if a < m ∧ m ≤ b then ν m * (m : ℂ) ^ (I * (t : ℂ)) else 0)
        (fun n => if Nat.Coprime n N.natAbs then β n * (n : ℂ) ^ (I * (t : ℂ)) else 0) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro m
        dsimp only
        split_ifs with hm
        · rw [norm_mul, norm_natCpow_le m (by omega) t, mul_one]
          have : ‖ν m‖ ≤ 1 := by simp only [hν]; exact norm_nu_le _ m
          linarith
        · rw [norm_zero]; linarith
      · intro n
        dsimp only
        split_ifs with hn
        · by_cases hn0 : n = 0
          · rw [hβs n (fun h' => absurd h'.1 (by omega)), zero_mul, norm_zero]; linarith
          · rw [norm_mul, norm_natCpow_le n (by omega) t, mul_one]; exact hβ n
        · rw [norm_zero]; linarith
      · intro m hm
        dsimp only
        split_ifs with h1
        · have : ν m = 0 := by
            simp only [hν]; rw [if_neg (fun h2 => hm ⟨h1.1, h1.2, h2⟩)]
          rw [this, zero_mul]
        · rfl
      · intro n hn
        dsimp only
        split_ifs with h1
        · rw [hβs n hn, zero_mul]
        · rfl
    have hcond : CondMStar x N (A0par C E ζ ζβ ι ϱ k) (A1par C E ζ ζβ ι ϱ k) M₁
        (fun m => if a < m ∧ m ≤ b then ν m * (m : ℂ) ^ (I * (t : ℂ)) else 0) := by
      intro q _ ξ hq t' ht' u' v' hu' hv'
      have key := h22 x hxx₁ M₁ hM₁δ hM₁x (max u' a) (min v' b) (le_max_of_le_left hu')
        (min_le_of_left_le hv') 0 le_rfl zero_le_one t htx q ξ hq t' ht'
      rw [← hLdef] at key
      refine le_trans (le_of_eq (congrArg norm ?_)) (le_trans key ?_)
      · have hset : Finset.Ioc (max u' a) (min v' b) =
            (Finset.Ioc u' v').filter (fun m => a < m ∧ m ≤ b) := by
          ext m; simp only [Finset.mem_Ioc, Finset.mem_filter, max_lt_iff, le_min_iff]; omega
        rw [hset, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro m hm
        rw [Finset.mem_Ioc] at hm
        dsimp only
        by_cases hab : a < m ∧ m ≤ b
        · rw [if_pos hab, if_pos hab]
          have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
          rw [Real.rpow_zero, Complex.ofReal_one, mul_one]
          have hexp : (-((0 : ℝ) : ℂ) + I * ((t + t' : ℝ) : ℂ)) =
              I * (t : ℂ) + I * (t' : ℂ) := by push_cast; ring
          rw [hexp, Complex.cpow_add _ _ hm0]
          simp only [hν]
          ring
        · rw [if_neg hab, if_neg hab]; ring
      · rw [show -(A1par C E ζ ζβ ι ϱ k + 1) = -A1par C E ζ ζβ ι ϱ k + -1 by ring,
          Real.rpow_add hL0, Real.rpow_neg_one]
        have hp : 0 ≤ (M₁ : ℝ) * L ^ (-A1par C E ζ ζβ ι ϱ k) := by positivity
        have hc2 : C₂ * L⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one hL0]; exact eC₂
        calc C₂ * (M₁ : ℝ) * (L ^ (-A1par C E ζ ζβ ι ϱ k) * L⁻¹) =
            (C₂ * L⁻¹) * ((M₁ : ℝ) * L ^ (-A1par C E ζ ζβ ι ϱ k)) := by ring
          _ ≤ 1 * ((M₁ : ℝ) * L ^ (-A1par C E ζ ζβ ι ϱ k)) :=
            mul_le_mul_of_nonneg_right hc2 hp
          _ = _ := one_mul _
    exact hmain x hxx₀ lam M₁ M₂ a b M₂ (2 * M₂) _ _
      ⟨hfam, ⟨hM₁δ, hM₂δ, hX1, hX2, ha, hb, le_rfl, le_rfl⟩, hcoef⟩ hcond h hh c hc
  have hmem : ∀ i ∈ s, a < i.1.1 ∧ i.1.1 ≤ b ∧ M₂ < i.1.2 ∧ i.1.2 ≤ 2 * M₂ := by
    rintro ⟨⟨m, n⟩, a'⟩ hi
    simp only [hs, Finset.mem_product, Finset.mem_Ioc, Finset.mem_filter] at hi
    exact ⟨hi.1.1.1, hi.1.1.2, hi.1.2.1.1, hi.1.2.1.2⟩
  have hvpos : ∀ i ∈ s, 0 < (fun i : (ℕ × ℕ) × ℕ => i.1.1 * i.1.2) i := by
    intro i hi
    obtain ⟨h1, -, h3, -⟩ := hmem i hi
    exact Nat.mul_pos (by omega) (by omega)
  have hPW := perron_weighted s (fun i => i.1.1 * i.1.2) (fun i => i.2) F
    (fun y => (⌈u y⌉₊ : ℝ) - 1 / 2) (fun y => (⌊v y⌋₊ : ℝ) + 1 / 2) hα hαβ ℓ hℓ0 hℓαβ
    hvpos (fun i _ => half_ne_sub _ _) (fun i _ => half_ne_add _ _) T B hT0 hB
  refine le_trans hPW ?_
  -- Step 3: the error of the truncation
  have hF : ∀ i ∈ s, ‖F i‖ ≤ if Nat.Coprime i.1.1 i.2 ∧
      (i.2 : ℤ) ∣ ((i.1.1 * i.1.2 : ℕ) : ℤ) - N then L ^ C * ‖Vc‖ else 0 := by
    rintro ⟨⟨m, n⟩, a'⟩ hi
    simp only [hs, Finset.mem_product, Finset.mem_Ioc, Finset.mem_filter] at hi
    obtain ⟨⟨⟨hm1, hm2⟩, ⟨hn1, hn2⟩, hnP⟩, ha'⟩ := hi
    simp only [hFdef]
    have hW0 : 0 ≤ L ^ C * ‖Vc‖ := by positivity
    by_cases hνm : m = 1 ∨ Real.exp (L ^ ζ) < (m.minFac : ℝ)
    · by_cases hQ : 0 < ((m * n : ℕ) : ℤ) - N ∧ a' ∣ (((m * n : ℕ) : ℤ) - N).toNat
      · have hdv : (a' : ℤ) ∣ ((m * n : ℕ) : ℤ) - N := by
          have e := Int.toNat_of_nonneg hQ.1.le
          rw [← e]; exact Int.natCast_dvd_natCast.mpr hQ.2
        rw [if_pos hQ, if_pos ⟨hcop a' ha' m hνm, hdv⟩, norm_mul, norm_mul, norm_mul]
        have h1 : ‖ν m‖ ≤ 1 := by simp only [hν]; exact norm_nu_le _ m
        have h2 := hβ n
        have h3 := hc ((((m * n : ℕ) : ℤ) - N).toNat / a')
        have h4 : 0 ≤ ‖Vc‖ := norm_nonneg _
        calc ‖ν m‖ * (‖β n‖ * ‖Vc‖ * ‖c ((((m * n : ℕ) : ℤ) - N).toNat / a')‖) ≤
            1 * (L ^ C * ‖Vc‖ * 1) := by
              apply mul_le_mul h1 _ (by positivity) zero_le_one
              apply mul_le_mul (mul_le_mul_of_nonneg_right h2 h4) h3 (norm_nonneg _)
              positivity
          _ = L ^ C * ‖Vc‖ := by ring
      · rw [if_neg hQ, mul_zero, mul_zero, norm_zero]
        split_ifs
        · exact hW0
        · exact le_rfl
    · have : ν m = 0 := by simp only [hν]; rw [if_neg hνm]
      rw [this, zero_mul, norm_zero]
      split_ifs
      · exact hW0
      · exact le_rfl
  have hApos : ∀ a' ∈ Aset x N k lam, 0 < a' := by
    intro a' ha'
    have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp ha').1
    omega
  have hErr := err_total M₁ M₂ a b hM₁1 ha hb N
    ((Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs)) (Aset x N k lam)
    (Finset.filter_subset _ _) hApos F (L ^ C * ‖Vc‖) (by positivity) hF T Λ₀ hT4 hΛ₀0
    (fun y => (⌈u y⌉₊ : ℝ) - 1 / 2) (fun y => (⌊v y⌋₊ : ℝ) + 1 / 2) hα hβ0
  refine le_trans (add_le_add le_rfl hErr) ?_
  -- Step 4: the arithmetic
  have hsum : ∑ a' ∈ Aset x N k lam, (((M₁ : ℝ) * M₂) *
      (1 / Real.sqrt T + 48 * Λ₀ * (1 / Real.sqrt T)) / a' + M₁ * (1 / Real.sqrt T + 2 * Λ₀)) =
      ((M₁ : ℝ) * M₂) * (1 / Real.sqrt T + 48 * Λ₀ * (1 / Real.sqrt T)) *
        ∑ a' ∈ Aset x N k lam, (1 : ℝ) / a' +
      ((Aset x N k lam).card : ℝ) * (M₁ * (1 / Real.sqrt T + 2 * Λ₀)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro a' _; ring
  rw [hsum]
  have hW1 := inv_V_sum_le (x := x) (N := N) hadm
  have hW2 := inv_V_card_le (x := x) (N := N) hadm
  have hsTpos : 0 < L ^ (Z / 2) := Real.rpow_pos_of_pos hL0 _
  have hsT1 : 1 ≤ L ^ (Z / 2) := Real.one_le_rpow hL1 (by positivity)
  set K1 : ℝ := 1 / Real.sqrt T + 48 * Λ₀ * (1 / Real.sqrt T) with hK1
  set K2 : ℝ := 1 / Real.sqrt T + 2 * Λ₀ with hK2
  have hK1le : K1 ≤ 49 * L / L ^ (Z / 2) := by
    rw [hK1, hsqrtT]
    have : 1 + 48 * Λ₀ ≤ 49 * L := by linarith
    calc 1 / L ^ (Z / 2) + 48 * Λ₀ * (1 / L ^ (Z / 2)) = (1 + 48 * Λ₀) / L ^ (Z / 2) := by ring
      _ ≤ 49 * L / L ^ (Z / 2) := by gcongr
  have hK2le : K2 ≤ 3 * L := by
    rw [hK2, hsqrtT]
    have : 1 / L ^ (Z / 2) ≤ 1 := by rw [div_le_one hsTpos]; exact hsT1
    linarith
  have hK1pos : 0 ≤ K1 := by rw [hK1]; positivity
  have hK2pos : 0 ≤ K2 := by rw [hK2]; positivity
  set X : ℝ := (M₁ : ℝ) * M₂ with hX
  have hX0 : 0 ≤ X := by positivity
  have hM₁0 : (0 : ℝ) ≤ M₁ := by positivity
  set R : ℝ := L ^ (-(E / 2)) with hRdef
  have hR0 : 0 < R := Real.rpow_pos_of_pos hL0 _
  have hLC0 : 0 ≤ L ^ C := by positivity
  have hE1 : L ^ C * ‖Vc‖ * (X * K1 * ∑ a' ∈ Aset x N k lam, (1 : ℝ) / a' +
      ((Aset x N k lam).card : ℝ) * (M₁ * K2)) ≤
      L ^ C * (X * K1 * 1) + L ^ C * (Real.exp (4 * (k : ℝ) * lam k) * (M₁ * K2)) := by
    have e : L ^ C * ‖Vc‖ * (X * K1 * ∑ a' ∈ Aset x N k lam, (1 : ℝ) / a' +
        ((Aset x N k lam).card : ℝ) * (M₁ * K2)) =
        L ^ C * (X * K1 * (‖Vc‖ * ∑ a' ∈ Aset x N k lam, (1 : ℝ) / a')) +
        L ^ C * ((‖Vc‖ * ((Aset x N k lam).card : ℝ)) * (M₁ * K2)) := by ring
    rw [e]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW1 (mul_nonneg hX0 hK1pos)) hLC0)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW2 (mul_nonneg hM₁0 hK2pos)) hLC0)
  have hpow1 : L ^ C * L * L = R * L ^ (Z / 2) := by
    rw [hRdef, ← Real.rpow_add hL0]
    have e1 : L ^ C * L * L = L ^ (C + 1 + 1) := by
      rw [Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
    rw [e1]; congr 1; rw [hZ]; ring
  have hq : L ^ C * L / L ^ (Z / 2) = R / L := by
    rw [div_eq_div_iff hsTpos.ne' hL0.ne']; linarith [hpow1]
  have hT1 : L ^ C * (X * K1 * 1) ≤ X * R / 2 := by
    calc L ^ C * (X * K1 * 1) ≤ L ^ C * (X * (49 * L / L ^ (Z / 2))) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK1le hX0) hLC0
      _ = 49 * X * (L ^ C * L / L ^ (Z / 2)) := by ring
      _ = 49 * X * (R / L) := by rw [hq]
      _ = X * R * (49 / L) := by ring
      _ ≤ X * R * (1 / 2) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hX0 hR0.le)
          rw [div_le_iff₀ hL0]; linarith
      _ = X * R / 2 := by ring
  have hexpk : Real.exp (4 * (k : ℝ) * lam k) ≤ Real.exp (4 * (k : ℝ) * L ^ θ₂) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlamk (by positivity))
  have hM₁exp : (M₁ : ℝ) * Real.exp (δ * L) ≤ X := by
    have h1 : x ^ δ = Real.exp (δ * L) := by rw [Real.rpow_def_of_pos hxpos, mul_comm]
    rw [hX, ← h1]
    exact mul_le_mul_of_nonneg_left hM₂δ hM₁0
  have hq2 : 6 * (L ^ C * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂) ≤ Real.exp (δ * L) * R := by
    have e1 : L ^ (C + E / 2 + 1) = (L ^ C * L) * L ^ (E / 2) := by
      rw [show C + E / 2 + 1 = (C + 1) + E / 2 by ring, Real.rpow_add hL0, Real.rpow_add hL0,
        Real.rpow_one]
    have e2 : L ^ (E / 2) * R = 1 := by
      rw [hRdef, ← Real.rpow_add hL0, add_neg_cancel, Real.rpow_zero]
    have h3 := mul_le_mul_of_nonneg_right eexp hR0.le
    rw [e1] at h3
    calc 6 * (L ^ C * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂) =
        6 * (L ^ C * L * L ^ (E / 2)) * Real.exp (4 * (k : ℝ) * L ^ θ₂) * R := by
          rw [show 6 * (L ^ C * L * L ^ (E / 2)) * Real.exp (4 * (k : ℝ) * L ^ θ₂) * R =
            6 * (L ^ C * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂) * (L ^ (E / 2) * R) by ring, e2,
            mul_one]
      _ ≤ Real.exp (δ * L) * R := h3
  have hT2 : L ^ C * (Real.exp (4 * (k : ℝ) * lam k) * (M₁ * K2)) ≤ X * R / 2 := by
    calc L ^ C * (Real.exp (4 * (k : ℝ) * lam k) * (M₁ * K2)) ≤
        L ^ C * (Real.exp (4 * (k : ℝ) * L ^ θ₂) * (M₁ * (3 * L))) := by
          apply mul_le_mul_of_nonneg_left _ hLC0
          exact mul_le_mul hexpk (mul_le_mul_of_nonneg_left hK2le hM₁0) (by positivity)
            (by positivity)
      _ = (6 * (L ^ C * L) * Real.exp (4 * (k : ℝ) * L ^ θ₂)) * M₁ / 2 := by ring
      _ ≤ (Real.exp (δ * L) * R) * M₁ / 2 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact mul_le_mul_of_nonneg_right hq2 hM₁0
      _ = ((M₁ : ℝ) * Real.exp (δ * L)) * R / 2 := by ring
      _ ≤ X * R / 2 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact mul_le_mul_of_nonneg_right hM₁exp hR0.le
  have hΛ1 : 1 + Real.log (max 1 (T * ℓ)) ≤ (Z + 4) * Real.log L := by
    rw [hΛ₀] at hΛ₀le; linarith
  have hSL : 1 ≤ Sbound k lam * Real.log L := by nlinarith
  have hXR : X * R ≤ Sbound k lam * X * R * Real.log L := by
    have h0 : 0 ≤ X * R := mul_nonneg hX0 hR0.le
    nlinarith
  calc (1 + Real.log (max 1 (T * ℓ))) * B + L ^ C * ‖Vc‖ * (X * K1 * ∑ a' ∈ Aset x N k lam,
        (1 : ℝ) / a' + ((Aset x N k lam).card : ℝ) * (M₁ * K2)) ≤
      (Z + 4) * Real.log L * B + (X * R / 2 + X * R / 2) :=
        (add_le_add (mul_le_mul_of_nonneg_right hΛ1 hB0) (le_trans hE1 (add_le_add hT1 hT2)))
    _ ≤ ((Z + 4) * C₀ + 1) * Sbound k lam * X * R * Real.log L := by
        rw [hBdef]
        linarith

end KcShiftTII.F

end SourcePart001

