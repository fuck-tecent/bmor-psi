import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionSeamSepFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIJacobiDualFI

/-!
# Type II Dispersion Seam Parametric Master Assembly (`TypeIIDispersionSeamParamFI`)

Combines all seam components for arbitrary valid parameters `(p, K_bad, G_bad, E_bad, B_sq, T_bad,
Δ_cut, R_small, R_hi, B_u, M, D₀, D₀_p, J, N, W, T_ξ, B_max)` into a single parametric bound
`seam_master_parametric_bound` on
`∑ d ∈ oddSqfDyadicDiv D T_τ, ∑ t < d, ‖∑ ab ∈ boxPrimOdd L, ...‖^2`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical
open Complex Real

/-- For any `k : ℕ`, `δ > 0`, and `C : ℝ`, there exists `L₀ : ℕ` such that for all `L ≥ L₀`,
`C * (Real.log (L : ℝ) + 2) ^ k ≤ (L : ℝ) ^ δ`. -/
lemma exists_threshold_log_pow_le_rpow (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → C * (Real.log (L : ℝ) + 2) ^ k ≤ (L : ℝ) ^ δ := by
  have hlittle := isLittleO_log_rpow_atTop (show (0 : ℝ) < δ / ((k : ℝ) + 1) by positivity)
  have h1 := hlittle.bound (show (0 : ℝ) < 1 / (max 1 |C| + 2) by positivity)
  rw [Filter.eventually_atTop] at h1
  obtain ⟨X₀, hX₀⟩ := h1
  set M_cap : ℝ := max (max X₀ 10) ((2 * (max 1 |C| + 2)) ^ (((k : ℝ) + 1) / δ))
  refine ⟨Nat.ceil M_cap + 10, fun L hL => ?_⟩
  have hL_ge : M_cap ≤ (L : ℝ) := by
    have h1' : M_cap ≤ (Nat.ceil M_cap : ℝ) := Nat.le_ceil M_cap
    have h2' : (Nat.ceil M_cap : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : Nat.ceil M_cap ≤ L)
    linarith
  have hL_ge10 : (10 : ℝ) ≤ (L : ℝ) := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hL_ge
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have hlog_ge2 : (2 : ℝ) ≤ Real.log (L : ℝ) := by
    have he2 : Real.exp 2 ≤ (10 : ℝ) := by
      have h1' : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have h2' : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    rw [Real.le_log_iff_exp_le hL_pos]; linarith
  have hlog_nn : 0 ≤ Real.log (L : ℝ) := by linarith
  have hbase := hX₀ (L : ℝ) ((le_trans (le_max_left _ _) (le_max_left _ _)).trans hL_ge)
  rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (Real.rpow_nonneg hL_pos.le _)] at hbase
  have hlog2_le : Real.log (L : ℝ) + 2 ≤ 2 * Real.log (L : ℝ) := by linarith
  have hpow1 : (Real.log (L : ℝ) + 2) ^ k ≤ (2 * (1 / (max 1 |C| + 2)) * (L : ℝ) ^ (δ / ((k : ℝ) + 1))) ^ k := by
    refine pow_le_pow_left₀ (by linarith) ?_ k
    calc Real.log (L : ℝ) + 2 ≤ 2 * Real.log (L : ℝ) := hlog2_le
      _ ≤ 2 * (1 / (max 1 |C| + 2) * (L : ℝ) ^ (δ / ((k : ℝ) + 1))) := by linarith
      _ = 2 * (1 / (max 1 |C| + 2)) * (L : ℝ) ^ (δ / ((k : ℝ) + 1)) := by ring
  have hfac_le1 : 2 * (1 / (max 1 |C| + 2)) ≤ 1 := by
    have hd : (0 : ℝ) < max 1 |C| + 2 := by positivity
    rw [mul_one_div, div_le_one hd]
    linarith [le_max_left (1 : ℝ) |C|]
  have hpow2 : (Real.log (L : ℝ) + 2) ^ k ≤ ((L : ℝ) ^ (δ / ((k : ℝ) + 1))) ^ k := by
    refine hpow1.trans ?_
    rw [mul_pow]
    have h1k : (2 * (1 / (max 1 |C| + 2))) ^ k ≤ 1 := pow_le_one₀ (by positivity) hfac_le1
    have hnn : 0 ≤ ((L : ℝ) ^ (δ / ((k : ℝ) + 1))) ^ k := pow_nonneg (Real.rpow_nonneg hL_pos.le _) k
    nlinarith
  have hC_le : C ≤ (L : ℝ) ^ (δ / ((k : ℝ) + 1)) := by
    have hL_ge_pow : (2 * (max 1 |C| + 2)) ^ (((k : ℝ) + 1) / δ) ≤ (L : ℝ) :=
      (le_max_right _ _).trans hL_ge
    have h1' := Real.rpow_le_rpow (by positivity) hL_ge_pow (show (0 : ℝ) ≤ δ / ((k : ℝ) + 1) by positivity)
    rw [← Real.rpow_mul (by positivity)] at h1'
    have hexp : (((k : ℝ) + 1) / δ) * (δ / ((k : ℝ) + 1)) = 1 := by field_simp
    rw [hexp, Real.rpow_one] at h1'
    have hC1 : C ≤ |C| := le_abs_self C
    have hC2 : |C| ≤ max 1 |C| := le_max_right 1 |C|
    have hC3 : (1 : ℝ) ≤ max 1 |C| := le_max_left 1 |C|
    linarith
  calc C * (Real.log (L : ℝ) + 2) ^ k
      ≤ (L : ℝ) ^ (δ / ((k : ℝ) + 1)) * ((L : ℝ) ^ (δ / ((k : ℝ) + 1))) ^ k := by
        by_cases hC0 : 0 ≤ C
        · exact mul_le_mul hC_le hpow2 (pow_nonneg (by linarith) k) (Real.rpow_nonneg hL_pos.le _)
        · have hneg : C * (Real.log (L : ℝ) + 2) ^ k ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC0) (pow_nonneg (by linarith) k)
          have hpos : 0 ≤ (L : ℝ) ^ (δ / ((k : ℝ) + 1)) * ((L : ℝ) ^ (δ / ((k : ℝ) + 1))) ^ k :=
            mul_nonneg (Real.rpow_nonneg hL_pos.le _) (pow_nonneg (Real.rpow_nonneg hL_pos.le _) k)
          linarith
    _ = (L : ℝ) ^ (δ / ((k : ℝ) + 1)) * (L : ℝ) ^ ((k : ℝ) * (δ / ((k : ℝ) + 1))) := by
        rw [← Real.rpow_natCast ((L : ℝ) ^ (δ / ((k : ℝ) + 1))) k, ← Real.rpow_mul hL_pos.le,
          mul_comm (δ / ((k : ℝ) + 1)) (k : ℝ)]
    _ = (L : ℝ) ^ (δ / ((k : ℝ) + 1) + (k : ℝ) * (δ / ((k : ℝ) + 1))) := (Real.rpow_add hL_pos _ _).symm
    _ = (L : ℝ) ^ δ := by congr 1; field_simp; ring

/-- For any `a > 0`, `exp(-(a * (Real.log L)^2)) ≤ L^(-10)` for all large `L`. -/
lemma exists_threshold_exp_neg_sq_log_le {a : ℝ} (ha : 0 < a) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → Real.exp (-(a * (Real.log (L : ℝ)) ^ 2)) ≤ (L : ℝ) ^ (-10 : ℝ) := by
  refine ⟨Nat.ceil (Real.exp (10 / a)) + 3, fun L hL => ?_⟩
  have hL_ge : Real.exp (10 / a) ≤ (L : ℝ) := by
    have h1 : Real.exp (10 / a) ≤ (Nat.ceil (Real.exp (10 / a)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp (10 / a)) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : Nat.ceil (Real.exp (10 / a)) ≤ L)
    linarith
  have hL_pos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hL_ge
  have hlog_ge : 10 / a ≤ Real.log (L : ℝ) := (Real.le_log_iff_exp_le hL_pos).mpr hL_ge
  have hlog_nn : 0 ≤ Real.log (L : ℝ) := le_trans (by positivity) hlog_ge
  rw [Real.rpow_def_of_pos hL_pos]
  apply Real.exp_le_exp.mpr
  have ha_mul : 10 ≤ a * Real.log (L : ℝ) := by
    have := (div_le_iff₀ ha).mp hlog_ge; linarith
  nlinarith

/-- On any `t₀ ∈ Finset.range (p^2)`, a 4-way Cauchy-Schwarz split of `B_t t₀` by
`(z.1 % 4, 0 < z.1) ∈ {1, 3} × {true, false}`. -/
private lemma four_way_mod4_sign_split {L D T_τ p t₀ : ℕ} (α : ℤ × ℤ → ℂ) :
    let B_t := ((boxPrimOdd L).filter (fun ab => ¬ (p : ℤ) ∣ ab.1)).filter (fun ab => InCongLattice (p ^ 2) t₀ ab)
    let slices : Finset (ℤ × Bool) := ({(1 : ℤ), 3} : Finset ℤ) ×ˢ ({true, false} : Finset Bool)
    (∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d), ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ B_t, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) ≤
      4 * ∑ cs ∈ slices,
        ∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d), ∑ t ∈ Finset.range d,
          ‖∑ ab ∈ B_t.filter (fun ab => ab.1 % 4 = cs.1 ∧ (0 < ab.1) = (cs.2 = true)),
              if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 := by
  intro B_t slices
  have hslices_card : slices.card = 4 := by decide
  have hbiu : B_t = slices.biUnion (fun cs => B_t.filter (fun ab => ab.1 % 4 = cs.1 ∧ (0 < ab.1) = (cs.2 = true))) := by
    ext ab
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hab
      have hodd : Odd ab.1.natAbs := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hab).1).1).2.2
      have hmod : ab.1 % 4 = 1 ∨ ab.1 % 4 = 3 := by
        have h2 : ab.1.natAbs % 2 = 1 := Nat.odd_iff.mp hodd
        omega
      refine ⟨(ab.1 % 4, decide (0 < ab.1)), ?_, hab, rfl, by simp⟩
      simp only [slices, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hmod, by cases decide (0 < ab.1) <;> simp⟩
    · rintro ⟨_, _, hab, _⟩; exact hab
  have hdisj : Set.PairwiseDisjoint (slices : Set (ℤ × Bool))
      (fun cs => B_t.filter (fun ab => ab.1 % 4 = cs.1 ∧ (0 < ab.1) = (cs.2 = true))) := by
    intro cs₁ _ cs₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ab h1 h2
    have hm1 := (Finset.mem_filter.mp h1).2
    have hm2 := (Finset.mem_filter.mp h2).2
    apply hne
    apply Prod.ext
    · exact hm1.1.symm.trans hm2.1
    · have hb : (cs₁.2 = true) ↔ (cs₂.2 = true) := eq_iff_iff.mp (hm1.2.symm.trans hm2.2)
      exact Bool.eq_iff_iff.mpr hb
  have hpt : ∀ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d), ∀ t ∈ Finset.range d,
      ‖∑ ab ∈ B_t, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 ≤
        4 * ∑ cs ∈ slices,
          ‖∑ ab ∈ B_t.filter (fun ab => ab.1 % 4 = cs.1 ∧ (0 < ab.1) = (cs.2 = true)),
              if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 := by
    intro d _ t _
    conv_lhs => rw [hbiu]
    rw [Finset.sum_biUnion hdisj]
    have hcs := sq_sum_le_card_mul_sum_sq (s := slices)
      (f := fun cs => ‖∑ ab ∈ B_t.filter (fun ab => ab.1 % 4 = cs.1 ∧ (0 < ab.1) = (cs.2 = true)),
        if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖)
    have hnorm : ‖∑ cs ∈ slices, ∑ ab ∈ B_t.filter (fun ab => ab.1 % 4 = cs.1 ∧ (0 < ab.1) = (cs.2 = true)),
        if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 ≤
        (∑ cs ∈ slices, ‖∑ ab ∈ B_t.filter (fun ab => ab.1 % 4 = cs.1 ∧ (0 < ab.1) = (cs.2 = true)),
        if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    rw [hslices_card] at hcs
    norm_num at hcs
    exact hnorm.trans hcs
  calc (∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d), ∑ t ∈ Finset.range d, _)
      ≤ ∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d), ∑ t ∈ Finset.range d,
          4 * ∑ cs ∈ slices,
            ‖∑ ab ∈ B_t.filter (fun ab => ab.1 % 4 = cs.1 ∧ (0 < ab.1) = (cs.2 = true)),
                if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 :=
        Finset.sum_le_sum (fun d hd => Finset.sum_le_sum (fun t ht => hpt d hd t ht))
    _ = 4 * ∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d), ∑ t ∈ Finset.range d,
          ∑ cs ∈ slices,
            ‖∑ ab ∈ B_t.filter (fun ab => ab.1 % 4 = cs.1 ∧ (0 < ab.1) = (cs.2 = true)),
                if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 := by
        simp_rw [← Finset.mul_sum]
    _ = _ := by
        apply congrArg (4 * ·)
        trans (∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d), ∑ cs ∈ slices, ∑ t ∈ Finset.range d,
            ‖∑ ab ∈ B_t.filter (fun ab => ab.1 % 4 = cs.1 ∧ (0 < ab.1) = (cs.2 = true)),
                if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2)
        · exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        · exact Finset.sum_comm

/-- Disjointness of `B_t t₀` across `t₀ ∈ Finset.range (p^2)`. -/
private lemma seam_Bt_pairwiseDisjoint {L p : ℕ} (hp : p.Prime) :
    Set.PairwiseDisjoint (Finset.range (p ^ 2) : Set ℕ)
      (fun t₀ => ((boxPrimOdd L).filter (fun ab => ¬ (p : ℤ) ∣ ab.1)).filter (fun ab => InCongLattice (p ^ 2) t₀ ab)) := by
  intro t₁ ht₁ t₂ ht₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro ab h1 h2
  have hnd := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
  have hL1 := (Finset.mem_filter.mp h1).2
  have hL2 := (Finset.mem_filter.mp h2).2
  obtain ⟨t_u, _, huniq⟩ := existsUnique_t0_mod_prime_sq hp hnd
  have eq1 : t₁ = t_u := huniq t₁ ⟨ht₁, hL1⟩
  have eq2 : t₂ = t_u := huniq t₂ ⟨ht₂, hL2⟩
  exact hne (eq1.trans eq2.symm)

/-- Universal `10`-th divisor moment bound over any subset `goodT0 ⊆ Finset.range (p^2)`. -/
private lemma seam_good_t0_tau10_bound {L p : ℕ} (hL : 1 ≤ L) (hp : p.Prime) (hp2L : p ^ 2 ≤ L)
    {goodT0 : Finset ℕ} (hgood : goodT0 ⊆ Finset.range (p ^ 2)) :
    let B_t : ℕ → Finset (ℤ × ℤ) := fun t₀ =>
      ((boxPrimOdd L).filter (fun ab => ¬ (p : ℤ) ∣ ab.1)).filter (fun ab => InCongLattice (p ^ 2) t₀ ab)
    2 * ((p ^ 2 : ℕ) : ℝ) *
      (∑ t₀ ∈ goodT0, ∑ z ∈ (B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0),
        ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) ^ 10) ≤
      28343520 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 1024 := by
  intro B_t
  have hBt_disj := seam_Bt_pairwiseDisjoint (L := L) hp
  have hpair_disj : Set.PairwiseDisjoint (goodT0 : Set ℕ)
      (fun t₀ => (B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0)) := by
    intro t₁ ht₁ t₂ ht₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have h1 := (Finset.mem_product.mp (Finset.mem_filter.mp hz1).1).1
    have h2 := (Finset.mem_product.mp (Finset.mem_filter.mp hz2).1).1
    exact Finset.disjoint_left.mp (hBt_disj (hgood ht₁) (hgood ht₂) hne) h1 h2
  have hsub_all : goodT0.biUnion (fun t₀ => (B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0)) ⊆
      (boxPrimOdd L ×ˢ boxPrimOdd L).filter (fun z => z2Det z.1 z.2 ≠ 0 ∧ ((p ^ 2 : ℕ) : ℤ) ∣ z2Det z.1 z.2 ∧
        (z2Det z.1 z.2).natAbs ≤ 2 * L ^ 2) := by
    refine Finset.biUnion_subset.mpr (fun t₀ _ z hz => ?_)
    rcases Finset.mem_filter.mp hz with ⟨hpr, hne⟩
    rcases Finset.mem_product.mp hpr with ⟨hz1, hz2⟩
    have h1B := (Finset.mem_filter.mp (Finset.mem_filter.mp hz1).1).1
    have h2B := (Finset.mem_filter.mp (Finset.mem_filter.mp hz2).1).1
    have hL1 := (Finset.mem_filter.mp hz1).2
    have hL2 := (Finset.mem_filter.mp hz2).2
    have hp2_dvd : ((p ^ 2 : ℕ) : ℤ) ∣ z2Det z.1 z.2 := by
      unfold InCongLattice at hL1 hL2; unfold z2Det
      have hid : z.1.1 * z.2.2 - z.1.2 * z.2.1 =
          z.1.1 * (z.2.2 - (t₀ : ℤ) * z.2.1) - z.2.1 * (z.1.2 - (t₀ : ℤ) * z.1.1) := by ring
      rw [hid]; exact dvd_sub (dvd_mul_of_dvd_right hL2 _) (dvd_mul_of_dvd_right hL1 _)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1B, h2B⟩, hne, hp2_dvd,
      z2Det_natAbs_le_of_mem_boxPrimOdd h1B h2B⟩
  have hsum_le : (∑ t₀ ∈ goodT0, ∑ z ∈ (B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0),
        ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) ^ 10) ≤
      ∑ z ∈ (boxPrimOdd L ×ˢ boxPrimOdd L).filter (fun z => z2Det z.1 z.2 ≠ 0 ∧ ((p ^ 2 : ℕ) : ℤ) ∣ z2Det z.1 z.2 ∧
        (z2Det z.1 z.2).natAbs ≤ 2 * L ^ 2),
        ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) ^ 10 := by
    rw [← Finset.sum_biUnion hpair_disj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub_all (fun _ _ _ => pow_nonneg (Nat.cast_nonneg _) 10)
  have hp2_posN : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
  have hp2_le_2L2 : p ^ 2 ≤ 2 * L ^ 2 := by nlinarith
  have hpow10 := sum_pairs_dvd_divisors_pow_le (L := L) (q := p ^ 2) (M_cap := 2 * L ^ 2) 10
    hL hp2_posN hp2_le_2L2 (Finset.Subset.refl (boxPrimOdd L))
  have htau_p2 : ((p ^ 2).divisors.card : ℝ) = 3 := by
    have h1 : (p ^ 2).divisors = {1, p, p ^ 2} := by
      ext d; rw [Nat.mem_divisors, Nat.dvd_prime_pow hp]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨i, hi, rfl⟩, _⟩; interval_cases i <;> simp
      · rintro (rfl | rfl | rfl)
        · exact ⟨⟨0, by omega, by simp⟩, by omega⟩
        · exact ⟨⟨1, by omega, by simp⟩, by omega⟩
        · exact ⟨⟨2, by omega, by simp⟩, by omega⟩
    have hne1 : (1 : ℕ) ≠ p := hp.ne_one.symm
    have hne2 : (1 : ℕ) ≠ p ^ 2 := ne_of_lt (one_lt_pow₀ hp.one_lt (by norm_num))
    have hne3 : p ≠ p ^ 2 := ne_of_lt (lt_self_pow₀ hp.one_lt (by norm_num))
    have hc : (p ^ 2).divisors.card = 3 := by
      rw [h1, Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne3]
    exact_mod_cast hc
  have hdiv_posN : 1 ≤ 2 * L ^ 2 / p ^ 2 := Nat.div_pos hp2_le_2L2 hp2_posN
  have hdiv_le : ((2 * L ^ 2 / p ^ 2 : ℕ) : ℝ) ≤ 2 * (L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ) := by
    rw [le_div_iff₀ (show (0 : ℝ) < ((p ^ 2 : ℕ) : ℝ) by exact_mod_cast hp2_posN)]
    exact_mod_cast Nat.div_mul_le_self (2 * L ^ 2) (p ^ 2)
  have hlog_le : Real.log ((2 * L ^ 2 / p ^ 2 : ℕ) : ℝ) + 1 ≤ Real.log (2 * (L : ℝ) ^ 2) + 1 := by
    have hpos_q : (0 : ℝ) < ((2 * L ^ 2 / p ^ 2 : ℕ) : ℝ) := by exact_mod_cast hdiv_posN
    have hle_q : ((2 * L ^ 2 / p ^ 2 : ℕ) : ℝ) ≤ 2 * (L : ℝ) ^ 2 := by
      exact_mod_cast Nat.div_le_self (2 * L ^ 2) (p ^ 2)
    linarith [Real.log_le_log hpos_q hle_q]
  have hlog_nn : 0 ≤ Real.log ((2 * L ^ 2 / p ^ 2 : ℕ) : ℝ) + 1 := by
    have hge1 : (1 : ℝ) ≤ ((2 * L ^ 2 / p ^ 2 : ℕ) : ℝ) := by exact_mod_cast hdiv_posN
    linarith [Real.log_nonneg hge1]
  have hpow_log : (Real.log ((2 * L ^ 2 / p ^ 2 : ℕ) : ℝ) + 1) ^ 1024 ≤ (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 1024 :=
    pow_le_pow_left₀ hlog_nn hlog_le 1024
  have hstep := hsum_le.trans hpow10
  rw [htau_p2] at hstep
  have h3pow : (3 : ℝ) ^ 10 = 59049 := by norm_num
  rw [h3pow] at hstep
  have hp2_pos : (0 : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by exact_mod_cast hp2_posN
  have hmul_div : ((2 * L ^ 2 / p ^ 2 : ℕ) : ℝ) * (Real.log ((2 * L ^ 2 / p ^ 2 : ℕ) : ℝ) + 1) ^ 1024 ≤
      (2 * (L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 1024 :=
    mul_le_mul hdiv_le hpow_log (pow_nonneg hlog_nn 1024) (div_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) hp2_pos.le)
  set X1024 : ℝ := (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 1024
  have halg : 2 * ((p ^ 2 : ℕ) : ℝ) * (120 * (L : ℝ) ^ 2 * 59049 * (2 * (L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ))) =
      28343520 * (L : ℝ) ^ 4 := by
    field_simp [hp2_pos.ne']; ring
  calc 2 * ((p ^ 2 : ℕ) : ℝ) * (∑ t₀ ∈ goodT0, ∑ z ∈ (B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0),
          ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) ^ 10)
      ≤ 2 * ((p ^ 2 : ℕ) : ℝ) *
          (120 * (L : ℝ) ^ 2 * 59049 * (((2 * L ^ 2 / p ^ 2 : ℕ) : ℝ) *
            (Real.log ((2 * L ^ 2 / p ^ 2 : ℕ) : ℝ) + 1) ^ 1024)) :=
        mul_le_mul_of_nonneg_left hstep (mul_nonneg zero_le_two hp2_pos.le)
    _ ≤ 2 * ((p ^ 2 : ℕ) : ℝ) *
          (120 * (L : ℝ) ^ 2 * 59049 * ((2 * (L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) * X1024)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmul_div
          (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by norm_num)))
          (mul_nonneg zero_le_two hp2_pos.le)
    _ = (2 * ((p ^ 2 : ℕ) : ℝ) * (120 * (L : ℝ) ^ 2 * 59049 * (2 * (L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)))) * X1024 := by
        rw [← mul_assoc (120 * (L : ℝ) ^ 2 * 59049), ← mul_assoc (2 * ((p ^ 2 : ℕ) : ℝ))]
    _ = 28343520 * (L : ℝ) ^ 4 * X1024 := by rw [halg]

set_option maxHeartbeats 600000 in
/-- Single `(c₄, s_pos)` slice bound summed over `t₀ ∈ goodT0`. -/
private lemma seam_good_t0_single_slice_bound {C_hb ε : ℝ} (hC_hb : 0 < C_hb) (hε : 0 < ε)
    (hPrimal : ∀ {M' R' T_τ' D₀' : ℕ}, 1 ≤ M' → 1 ≤ R' → 1 ≤ D₀' → D₀' ≤ 2 * R' →
      ∀ (α : ℤ × ℤ → ℂ),
        let Dset := oddSqfDyadicDiv R' T_τ'
        let L_f := 2 * M' + 2
        let K : ℝ := ((M' : ℝ) * (2 * (R' : ℝ))) ^ ε
        let M_qls : ℝ := (D₀' : ℝ) +
          4 * C_hb * K * (4 * (D₀' : ℝ) * (M' : ℝ) +
            ((Nat.log 2 M' + 1 : ℕ) : ℝ) * Real.sqrt (M' : ℝ) * (2 * (R' : ℝ)))
        let B_tot : ℝ :=
          8 * (T_τ' : ℝ) * ((2 / (D₀' : ℝ)) * ((L_f : ℝ) + 12 * (R' : ℝ)) ^ 2 +
              48 * (R' : ℝ) * ((L_f : ℝ) + 12 * (R' : ℝ))) +
          4 * ((L_f : ℝ) + (D₀' : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ' : ℝ) / (R' : ℝ)) * M_qls
        (∑ r ∈ Dset, ∑ t ∈ Finset.range r,
            ‖∑ ab ∈ Finset.Icc (-(M' : ℤ)) (M' : ℤ) ×ˢ Finset.Icc (-(M' : ℤ)) (M' : ℤ),
                if (r : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 r : ℂ) else 0‖ ^ 2) ≤
          B_tot * ∑ ab ∈ Finset.Icc (-(M' : ℤ)) (M' : ℤ) ×ˢ Finset.Icc (-(M' : ℤ)) (M' : ℤ), ‖α ab‖ ^ 2)
    {L D T_τ p K_bad G_bad E_bad B_sq T_bad Δ_cut R_small R_hi B_u M D₀ J N : ℕ}
    {W T_ξ B_max : ℝ}
    (hL : 1 ≤ L) (hD1 : 1 ≤ D) (hD2L : 2 * D ≤ 2 * L ^ 2)
    (hp : p.Prime) (hp_odd : Odd p) (hp2L : p ^ 2 ≤ L)
    (hK : 2 ≤ K_bad) (hKp : 2 * K_bad ≤ p) (hKL : 3 * K_bad * p ≤ L)
    (hG : 1 ≤ G_bad) (hE : 1 ≤ E_bad) (hBsq : 1 ≤ B_sq) (hT : 1 ≤ T_bad)
    (hRsmall : 1 ≤ R_small) (hBu : 1 ≤ B_u)
    (hΔ_ge : p ^ 2 ≤ G_bad * Δ_cut) (hΔ_le : G_bad * Δ_cut ≤ 2 * L ^ 2)
    (hW : 1 ≤ W)
    (hΔ_cond : (E_bad : ℝ) * (p : ℝ) ^ 2 * (D : ℝ) * W * (R_small : ℝ) ≤ (Δ_cut : ℝ))
    (hRhi_cond : 2 * (L : ℝ) ^ 2 * W ≤ (p : ℝ) ^ 2 * (D : ℝ) * (R_hi : ℝ))
    (hM_ge : 4 * K_bad * L / p + 2 ≤ M)
    (hD₀ : 1 ≤ D₀) (hD₀_le : (D₀ + 1) * (G_bad * B_sq ^ 4 * B_u) ≤ R_small)
    (hJ : 9 * (2 * M + 1) * M ^ 2 < 2 ^ J)
    (hTξ : 1 ≤ T_ξ) (hBmax_nn : 0 ≤ B_max)
    (hBmax : ∀ R : ℕ, R_small / (2 * (G_bad * B_sq ^ 4 * B_u)) ≤ R → R ≤ R_hi → 1 ≤ R →
      let L_f := 2 * M + 2
      let K : ℝ := ((M : ℝ) * (2 * (R : ℝ))) ^ ε
      let M_qls : ℝ := (D₀ : ℝ) +
        4 * C_hb * K * (4 * (D₀ : ℝ) * (M : ℝ) +
          ((Nat.log 2 M + 1 : ℕ) : ℝ) * Real.sqrt (M : ℝ) * (2 * (R : ℝ)))
      8 * (T_bad : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R : ℝ)) ^ 2 +
          48 * (R : ℝ) * ((L_f : ℝ) + 12 * (R : ℝ))) +
      4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_bad : ℝ) / (R : ℝ)) * M_qls ≤ B_max)
    {goodT0 : Finset ℕ} (hgood_sub : goodT0 ⊆ Finset.range (p ^ 2))
    (hgood_t0_cond : ∀ t₀ ∈ goodT0, ((p / K_bad : ℕ) : ℤ) ^ 2 ≤ z2NormSq (seamBasis p t₀ hp.one_le).1)
    {α : ℤ × ℤ → ℂ} (hα : ∀ z, ‖α z‖ ≤ 1)
    (c₄ : ℤ) (s_pos : Bool) :
    let B_t : ℕ → Finset (ℤ × ℤ) := fun t₀ =>
      ((boxPrimOdd L).filter (fun ab => ¬ (p : ℤ) ∣ ab.1)).filter (fun ab => InCongLattice (p ^ 2) t₀ ab)
    let E_bad_pairs : ℝ :=
      2400 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / Real.sqrt (G_bad : ℝ) +
      4400 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 4 / (T_bad : ℝ) +
      720 * (L : ℝ) ^ 2 * ((G_bad : ℝ) * (Δ_cut : ℝ)) * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 +
      4400 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / Real.sqrt (E_bad : ℝ) +
      4000 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / Real.sqrt (B_sq : ℝ) +
      2000 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / Real.sqrt (p : ℝ)
    let E_10 : ℝ :=
      28343520 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 1024
    2 * ((p ^ 2 : ℕ) : ℝ) * ∑ t₀ ∈ goodT0,
      ∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d), ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ (B_t t₀).filter (fun ab => ab.1 % 4 = c₄ ∧ (0 < ab.1) = (s_pos = true)),
            if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 ≤
      72 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 * ((D : ℝ) * W + 2 * (L : ℝ) ^ 2 * Real.exp (-(Real.log W ^ 2))) +
      2 * E_bad_pairs +
      648 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 6 * Real.exp (-(Real.log W ^ 2)) +
      2 * Real.sqrt (E_bad_pairs + 240 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 3200 * (L : ℝ) ^ 4 / (B_u : ℝ)) *
        Real.sqrt E_10 +
      8 * ((p ^ 2 : ℕ) : ℝ) ^ 2 * (G_bad : ℝ) ^ 4 * (B_sq : ℝ) ^ 4 * ((Nat.log 2 E_bad + 1 : ℕ) : ℝ) *
        (Real.log (B_u : ℝ) + 2) *
        (48384 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ) * B_max * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) +
         6272 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) ^ 2 * (R_hi : ℝ) *
           (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N)) := by
  intro B_t E_bad_pairs E_10
  have hp1 : 1 ≤ p := hp.one_le
  have hp2_posN : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
  have hp2_pos : (0 : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by exact_mod_cast hp2_posN
  set S_of : ℕ → Finset (ℤ × ℤ) := fun t₀ =>
    (B_t t₀).filter (fun ab => ab.1 % 4 = c₄ ∧ (0 < ab.1) = (s_pos = true))
  have hS_sub_Bt : ∀ t₀, S_of t₀ ⊆ B_t t₀ := fun t₀ => Finset.filter_subset _ _
  have hS_sub_box : ∀ t₀, S_of t₀ ⊆ boxPrimOdd L := fun t₀ z hz =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp (hS_sub_Bt t₀ hz)).1).1
  have hsum_Bt_card : (∑ t₀ ∈ goodT0, ((B_t t₀).card : ℝ)) ≤ 9 * (L : ℝ) ^ 2 := by
    have h1 : (∑ t₀ ∈ goodT0, (B_t t₀).card) ≤ (boxPrimOdd L).card := by
      calc (∑ t₀ ∈ goodT0, (B_t t₀).card)
          ≤ ∑ t₀ ∈ Finset.range (p ^ 2), (B_t t₀).card := Finset.sum_le_sum_of_subset hgood_sub
        _ = ((Finset.range (p ^ 2)).biUnion B_t).card :=
            (Finset.card_biUnion (seam_Bt_pairwiseDisjoint (L := L) hp)).symm
        _ ≤ (boxPrimOdd L).card := Finset.card_le_card (Finset.biUnion_subset.mpr (fun t₀ _ z hz =>
            (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1))
    rw [← Nat.cast_sum]
    exact (Nat.cast_le.mpr h1).trans (card_boxPrimOdd_le hL)
  have hE10_bound := seam_good_t0_tau10_bound hL hp hp2L hgood_sub
  -- Per-`t₀` bound via Gaussian upper + good/bad swap + diff + single-`t₀` QLS!
  have hpt_t0 : ∀ t₀ ∈ goodT0,
      (∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d), ∑ t ∈ Finset.range d,
          ‖∑ ab ∈ S_of t₀, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) ≤
        4 * ((B_t t₀).card : ℝ) * ((D : ℝ) * W + 2 * (L : ℝ) ^ 2 * Real.exp (-(Real.log W ^ 2))) +
        2 * (∑ z ∈ (B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0 ∧
              ¬ IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z.1 z.2),
            ((z2Det z.1 z.2).natAbs.divisors.card : ℝ)) +
        2 * (∑ z ∈ (B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0),
            ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) * Real.exp (-(Real.log W ^ 2))) +
        2 * (∑ z ∈ (B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0 ∧
              (¬ IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z.1 z.2 ∨
                seamUCoord p t₀ hp1 z.1 = 0 ∨ seamUCoord p t₀ hp1 z.2 = 0 ∨
                B_u < Nat.gcd (seamUCoord p t₀ hp1 z.1).natAbs (seamUCoord p t₀ hp1 z.2).natAbs)),
            ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) ^ 5) +
        2 * (2 * (G_bad : ℝ) ^ 4 * (B_sq : ℝ) ^ 4 * ((Nat.log 2 E_bad + 1 : ℕ) : ℝ) *
          (Real.log (B_u : ℝ) + 2) *
          (48384 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ) * B_max * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) +
           6272 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) ^ 2 * (R_hi : ℝ) *
             (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N))) := by
    intro t₀ ht₀
    have hg1 := seam_good_t0_gaussian_upper (T_τ := T_τ) (p := p) hL hD1 hD2L hW (hS_sub_box t₀) hα
    have hcard_S : ((S_of t₀).card : ℝ) ≤ ((B_t t₀).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (hS_sub_Bt t₀))
    have hdiag_le : 4 * ((S_of t₀).card : ℝ) * ((D : ℝ) * W + 2 * (L : ℝ) ^ 2 * Real.exp (-(Real.log W ^ 2))) ≤
        4 * ((B_t t₀).card : ℝ) * ((D : ℝ) * W + 2 * (L : ℝ) ^ 2 * Real.exp (-(Real.log W ^ 2))) := by
      have hnn : 0 ≤ (D : ℝ) * W + 2 * (L : ℝ) ^ 2 * Real.exp (-(Real.log W ^ 2)) :=
        (add_nonneg) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
          (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (Real.exp_nonneg _))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard_S (by norm_num)) hnn
    set OffAll : ℂ := ∑ z ∈ (S_of t₀ ×ˢ S_of t₀).filter (fun z => z2Det z.1 z.2 ≠ 0),
      α z.1 * starRingEnd ℂ (α z.2) *
        ∑ d ∈ (oddSqf (2 * L ^ 2)).filter (fun d => ¬ p ∣ d ∧ (d : ℤ) ∣ z2Det z.1 z.2),
          ((Real.exp (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) * (jacobiSym (z.1.1 * z.2.1) d : ℂ)
    set OffBad : ℂ := ∑ z ∈ ((S_of t₀ ×ˢ S_of t₀).filter (fun z => z2Det z.1 z.2 ≠ 0)).filter
        (fun z => ¬ IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z.1 z.2),
      α z.1 * starRingEnd ℂ (α z.2) *
        ∑ d ∈ (oddSqf (2 * L ^ 2)).filter (fun d => ¬ p ∣ d ∧ (d : ℤ) ∣ z2Det z.1 z.2),
          ((Real.exp (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) * (jacobiSym (z.1.1 * z.2.1) d : ℂ)
    set OffGood : ℂ := ∑ z ∈ ((S_of t₀ ×ˢ S_of t₀).filter (fun z => z2Det z.1 z.2 ≠ 0)).filter
        (fun z => IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z.1 z.2),
      α z.1 * starRingEnd ℂ (α z.2) *
        ∑ d ∈ (oddSqf (2 * L ^ 2)).filter (fun d => ¬ p ∣ d ∧ (d : ℤ) ∣ z2Det z.1 z.2),
          ((Real.exp (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) * (jacobiSym (z.1.1 * z.2.1) d : ℂ)
    set GSw := seamGoodSwapSum D p G_bad E_bad B_sq T_bad Δ_cut R_small R_hi (S_of t₀) α
    set MSep := seamMainSepSum D p G_bad E_bad B_sq T_bad R_small R_hi B_u t₀ hp1 (S_of t₀) α
    have htri : ‖OffAll‖ ≤ ‖OffBad‖ + ‖OffGood - GSw‖ + ‖GSw - MSep‖ + ‖MSep‖ := by
      have hdecomp : OffAll = OffBad + (OffGood - GSw) + (GSw - MSep) + MSep := by
        have h1 : OffAll = OffGood + OffBad := (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        rw [h1]; ring
      rw [hdecomp]
      have h1 := norm_add_le (OffBad + (OffGood - GSw) + (GSw - MSep)) MSep
      have h2 := norm_add_le (OffBad + (OffGood - GSw)) (GSw - MSep)
      have h3 := norm_add_le OffBad (OffGood - GSw)
      linarith
    have hOffBad_le : ‖OffBad‖ ≤ ∑ z ∈ (B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0 ∧
          ¬ IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z.1 z.2),
        ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) := by
      refine (norm_sum_le _ _).trans ?_
      have hsub : ((S_of t₀ ×ˢ S_of t₀).filter (fun z => z2Det z.1 z.2 ≠ 0)).filter
            (fun z => ¬ IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z.1 z.2) ⊆
          (B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0 ∧
            ¬ IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z.1 z.2) := by
        intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hz1, hng⟩
        rcases Finset.mem_filter.mp hz1 with ⟨hpr, hne⟩
        rcases Finset.mem_product.mp hpr with ⟨ha, hb⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hS_sub_Bt t₀ ha, hS_sub_Bt t₀ hb⟩, hne, hng⟩
      refine (Finset.sum_le_sum (fun z hz => ?_)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _))
      have hne : z2Det z.1 z.2 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
      have hα12 : ‖α z.1 * starRingEnd ℂ (α z.2)‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_conj]
        exact (mul_le_mul (hα z.1) (hα z.2) (norm_nonneg _) zero_le_one).trans (by norm_num)
      rw [norm_mul]
      have hd_le : ‖∑ d ∈ (oddSqf (2 * L ^ 2)).filter (fun d => ¬ p ∣ d ∧ (d : ℤ) ∣ z2Det z.1 z.2),
          ((Real.exp (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) * (jacobiSym (z.1.1 * z.2.1) d : ℂ)‖ ≤
          ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) := by
        refine (norm_sum_le _ _).trans ?_
        have hsub_d : (oddSqf (2 * L ^ 2)).filter (fun d => ¬ p ∣ d ∧ (d : ℤ) ∣ z2Det z.1 z.2) ⊆
            (z2Det z.1 z.2).natAbs.divisors := fun d hd =>
          Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp (Finset.mem_filter.mp hd).2.2, Int.natAbs_ne_zero.mpr hne⟩
        refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) (fun d _ => ?_)).trans
          (by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast Finset.card_le_card hsub_d)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Complex.norm_intCast]
        have he1 : Real.exp (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
        have hj1 : |(jacobiSym (z.1.1 * z.2.1) d : ℝ)| ≤ 1 := by
          rcases jacobiSym.trichotomy (z.1.1 * z.2.1) d with h | h | h <;> (rw [h]; norm_num)
        exact (mul_le_mul he1 hj1 (abs_nonneg _) zero_le_one).trans (by norm_num)
      exact (mul_le_mul hα12 hd_le (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    have hSwap_le : ‖OffGood - GSw‖ ≤ ∑ z ∈ (B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0),
        ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) * Real.exp (-(Real.log W ^ 2)) := by
      have hdom : ((S_of t₀ ×ˢ S_of t₀).filter (fun z => z2Det z.1 z.2 ≠ 0)).filter
            (fun z => IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z.1 z.2) =
          (S_of t₀ ×ˢ S_of t₀).filter (fun z => IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z.1 z.2) := by
        ext z; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, _⟩, hg⟩ => ⟨h1, hg⟩, fun ⟨h1, hg⟩ => ⟨⟨h1, hg.1⟩, hg⟩⟩
      have hsub_diff : OffGood - GSw =
          ∑ z ∈ (S_of t₀ ×ˢ S_of t₀).filter (fun z => IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z.1 z.2),
            α z.1 * starRingEnd ℂ (α z.2) *
              ((∑ d ∈ (oddSqf (2 * L ^ 2)).filter (fun d => ¬ p ∣ d ∧ (d : ℤ) ∣ z2Det z.1 z.2),
                  ((Real.exp (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) * (jacobiSym (z.1.1 * z.2.1) d : ℂ)) -
                let g := Nat.gcd z.1.1.natAbs z.2.1.natAbs
                let e := (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs.factorization 2
                seamFSwap D p B_sq T_bad R_small R_hi g e z.1 z.2) := by
        dsimp only [OffGood, GSw]; unfold seamGoodSwapSum
        rw [hdom, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      rw [hsub_diff]
      refine (norm_sum_le _ _).trans ?_
      have hsub : (S_of t₀ ×ˢ S_of t₀).filter (fun z => IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z.1 z.2) ⊆
          (B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0) := by
        intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hpr, hg⟩
        rcases Finset.mem_product.mp hpr with ⟨ha, hb⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hS_sub_Bt t₀ ha, hS_sub_Bt t₀ hb⟩, hg.1⟩
      refine (Finset.sum_le_sum (fun z hz => ?_)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _)))
      rcases Finset.mem_filter.mp hz with ⟨hpr, hgood⟩
      rcases Finset.mem_product.mp hpr with ⟨h1S, h2S⟩
      have h1f := Finset.mem_filter.mp h1S
      have h2f := Finset.mem_filter.mp h2S
      have h1L := (Finset.mem_filter.mp h1f.1).2
      have h2L := (Finset.mem_filter.mp h2f.1).2
      have h1p := Finset.mem_filter.mp (Finset.mem_filter.mp h1f.1).1
      have h2p := Finset.mem_filter.mp (Finset.mem_filter.mp h2f.1).1
      have hmod4 : z.1.1 % 4 = z.2.1 % 4 := h1f.2.1.trans h2f.2.1.symm
      have hsw := seam_good_pair_swap_bound hL hD1 hp hp_odd hBsq hW hRsmall hΔ_cond hRhi_cond
        h1p.1 h2p.1 h1p.2 h2p.2 h1L h2L hmod4 hgood
      have hα12 : ‖α z.1 * starRingEnd ℂ (α z.2)‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_conj]
        exact (mul_le_mul (hα z.1) (hα z.2) (norm_nonneg _) zero_le_one).trans (by norm_num)
      rw [norm_mul]
      have hsw' : ‖(∑ d ∈ (oddSqf (2 * L ^ 2)).filter (fun d => ¬ p ∣ d ∧ (d : ℤ) ∣ z2Det z.1 z.2),
            ((Real.exp (-(Real.log ((d : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) * (jacobiSym (z.1.1 * z.2.1) d : ℂ)) -
          let g := Nat.gcd z.1.1.natAbs z.2.1.natAbs
          let e := (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs.factorization 2
          seamFSwap D p B_sq T_bad R_small R_hi g e z.1 z.2‖ ≤
          ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) * Real.exp (-(Real.log W ^ 2)) := by
        have heq_f : (let g := Nat.gcd z.1.1.natAbs z.2.1.natAbs
            let e := (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs.factorization 2
            seamFSwap D p B_sq T_bad R_small R_hi g e z.1 z.2) =
            (let g := Nat.gcd z.1.1.natAbs z.2.1.natAbs
             let z₁' : GaussianInt := ⟨z.1.1 / (g : ℤ), z.1.2⟩
             let z₂' : GaussianInt := ⟨z.2.1 / (g : ℤ), z.2.2⟩
             let Δ' := gImDet z₁' z₂'
             let e := Δ'.natAbs.factorization 2
             let q_odd := Δ'.natAbs / (2 ^ e * p ^ 2)
             (seamSpinFac g e z.1 z.2 : ℂ) *
               ∑ h ∈ g.divisors, (ArithmeticFunction.moebius h : ℂ) *
                 ∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
                   ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℂ) *
                     ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧ r.divisors.card ≤ T_bad),
                       if (Nat.lcm (k ^ 2) h * m' ^ 2 * r_sf) ∣ q_odd then
                         ((Real.exp (-(Real.log (((q_odd / (m' ^ 2 * r_sf) : ℕ) : ℝ) / (D : ℝ)) ^ 2)) : ℝ) : ℂ) *
                         (jacobiSym (z₁'.re * z₂'.re) r_sf : ℂ)
                       else 0) := by
          unfold seamFSwap seamFSwapGen; dsimp only
          apply congrArg (_ * ·)
          refine Finset.sum_congr rfl (fun h _ => congr_arg _ (Finset.sum_congr rfl (fun m' _ =>
            Finset.sum_congr rfl (fun k _ => congr_arg _ (Finset.sum_congr
              (by ext r; simp only [Finset.mem_filter, and_true]) (fun _ _ => rfl))))))
        rw [heq_f]; exact hsw
      exact (mul_le_mul hα12 hsw' (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    have hDiff_le : ‖GSw - MSep‖ ≤
        ∑ z ∈ (B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0 ∧
            (¬ IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z.1 z.2 ∨
              seamUCoord p t₀ hp1 z.1 = 0 ∨ seamUCoord p t₀ hp1 z.2 = 0 ∨
              B_u < Nat.gcd (seamUCoord p t₀ hp1 z.1).natAbs (seamUCoord p t₀ hp1 z.2).natAbs)),
          ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) ^ 5 := by
      have h1 := seam_goodSwap_sub_mainSep_norm_le (L := L) (D := D) (G_bad := G_bad) (E_bad := E_bad)
        (B_sq := B_sq) (T_bad := T_bad) (Δ_cut := Δ_cut) (R_small := R_small) (R_hi := R_hi) (B_u := B_u)
        (t₀ := t₀) hp hp_odd (hS_sub_Bt t₀) hα
      refine h1.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg (Nat.cast_nonneg _) 5))
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hpr, hcond⟩
      rcases Finset.mem_product.mp hpr with ⟨ha, hb⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hS_sub_Bt t₀ ha, hS_sub_Bt t₀ hb⟩, hcond⟩
    have hMSep_le := seam_main_sep_single_t0_qls_bound (E_bad := E_bad) (N := N) hC_hb hε hPrimal hL hD1 hp hK hKp hKL
      hG hBsq hT hRsmall hBu hM_ge hD₀ hD₀_le hJ hTξ hBmax_nn hBmax (hgood_t0_cond t₀ ht₀)
      (Finset.Subset.refl (S_of t₀)) hα
    linarith
  have hsum_all := Finset.sum_le_sum hpt_t0
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_all
  have h1_diag : 2 * ((p ^ 2 : ℕ) : ℝ) * (4 * (∑ t₀ ∈ goodT0, ((B_t t₀).card : ℝ)) *
        ((D : ℝ) * W + 2 * (L : ℝ) ^ 2 * Real.exp (-(Real.log W ^ 2)))) ≤
      72 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 * ((D : ℝ) * W + 2 * (L : ℝ) ^ 2 * Real.exp (-(Real.log W ^ 2))) := by
    have hnn : 0 ≤ (D : ℝ) * W + 2 * (L : ℝ) ^ 2 * Real.exp (-(Real.log W ^ 2)) :=
      (add_nonneg) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
        (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (Real.exp_nonneg _))
    calc 2 * ((p ^ 2 : ℕ) : ℝ) * (4 * (∑ t₀ ∈ goodT0, ((B_t t₀).card : ℝ)) *
            ((D : ℝ) * W + 2 * (L : ℝ) ^ 2 * Real.exp (-(Real.log W ^ 2))))
        ≤ 2 * ((p ^ 2 : ℕ) : ℝ) * (4 * (9 * (L : ℝ) ^ 2) *
            ((D : ℝ) * W + 2 * (L : ℝ) ^ 2 * Real.exp (-(Real.log W ^ 2)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum_Bt_card (by norm_num)) hnn) (mul_nonneg zero_le_two hp2_pos.le)
      _ = _ := by ring
  have h2_bad : 2 * ((p ^ 2 : ℕ) : ℝ) * (2 * ∑ t₀ ∈ goodT0,
        ∑ z ∈ (B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0 ∧
            ¬ IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z.1 z.2),
          ((z2Det z.1 z.2).natAbs.divisors.card : ℝ)) ≤ 2 * E_bad_pairs := by
    have hb := seam_good_t0_bad_pairs_bound hL hp hp_odd hp2L hG hE hBsq hT hΔ_ge hΔ_le
    have hsub_t0 : (∑ t₀ ∈ goodT0, ∑ z ∈ (B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0 ∧
            ¬ IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z.1 z.2),
          ((z2Det z.1 z.2).natAbs.divisors.card : ℝ)) ≤
        ∑ t₀ ∈ Finset.range (p ^ 2), ∑ z ∈ (B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0 ∧
            ¬ IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z.1 z.2),
          ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hgood_sub (fun _ _ _ =>
        Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
    have h2 := (mul_le_mul_of_nonneg_left hsub_t0 (mul_nonneg zero_le_two hp2_pos.le)).trans hb
    calc 2 * ((p ^ 2 : ℕ) : ℝ) * (2 * ∑ t₀ ∈ goodT0,
          ∑ z ∈ (B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0 ∧
              ¬ IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z.1 z.2),
            ((z2Det z.1 z.2).natAbs.divisors.card : ℝ))
        = 2 * (2 * ((p ^ 2 : ℕ) : ℝ) * ∑ t₀ ∈ goodT0,
          ∑ z ∈ (B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0 ∧
              ¬ IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z.1 z.2),
            ((z2Det z.1 z.2).natAbs.divisors.card : ℝ)) := by ring
      _ ≤ 2 * E_bad_pairs := mul_le_mul_of_nonneg_left h2 zero_le_two
  have h3_exp : 2 * ((p ^ 2 : ℕ) : ℝ) * (2 * ∑ t₀ ∈ goodT0,
        ∑ z ∈ (B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0),
          ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) * Real.exp (-(Real.log W ^ 2))) ≤
      648 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 6 * Real.exp (-(Real.log W ^ 2)) := by
    have hper : ∀ t₀ ∈ goodT0,
        (∑ z ∈ (B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0),
          ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) * Real.exp (-(Real.log W ^ 2))) ≤
        ((B_t t₀).card : ℝ) * ((boxPrimOdd L).card : ℝ) * (2 * (L : ℝ) ^ 2) * Real.exp (-(Real.log W ^ 2)) := by
      intro t₀ _
      have hterm : ∀ z ∈ (B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0),
          ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) * Real.exp (-(Real.log W ^ 2)) ≤
            (2 * (L : ℝ) ^ 2) * Real.exp (-(Real.log W ^ 2)) := by
        intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hpr, hne⟩
        rcases Finset.mem_product.mp hpr with ⟨hz1, hz2⟩
        have h1B := (Finset.mem_filter.mp (Finset.mem_filter.mp hz1).1).1
        have h2B := (Finset.mem_filter.mp (Finset.mem_filter.mp hz2).1).1
        have hΔ_le' : (z2Det z.1 z.2).natAbs ≤ 2 * L ^ 2 := z2Det_natAbs_le_of_mem_boxPrimOdd h1B h2B
        have hdiv_le' : (z2Det z.1 z.2).natAbs.divisors.card ≤ (z2Det z.1 z.2).natAbs := by
          have hsub : (z2Det z.1 z.2).natAbs.divisors ⊆ Finset.Icc 1 (z2Det z.1 z.2).natAbs := fun d hd =>
            Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Int.natAbs_pos.mpr hne),
              Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Nat.mem_divisors.mp hd).1⟩
          have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc; omega
        have hR : ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) ≤ 2 * (L : ℝ) ^ 2 := by
          exact_mod_cast hdiv_le'.trans hΔ_le'
        exact mul_le_mul_of_nonneg_right hR (Real.exp_nonneg _)
      have hcard : (((B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0)).card : ℝ) ≤
          ((B_t t₀).card : ℝ) * ((boxPrimOdd L).card : ℝ) := by
        have hc1 : ((B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0)).card ≤ (B_t t₀).card * (B_t t₀).card :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Finset.card_product])
        have hc2 : (B_t t₀).card ≤ (boxPrimOdd L).card :=
          Finset.card_le_card (fun z hz => (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1)
        exact_mod_cast hc1.trans (Nat.mul_le_mul_left _ hc2)
      calc (∑ z ∈ (B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0), _)
          ≤ ∑ _z ∈ (B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0),
              (2 * (L : ℝ) ^ 2) * Real.exp (-(Real.log W ^ 2)) := Finset.sum_le_sum hterm
        _ = (((B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0)).card : ℝ) *
              ((2 * (L : ℝ) ^ 2) * Real.exp (-(Real.log W ^ 2))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (((B_t t₀).card : ℝ) * ((boxPrimOdd L).card : ℝ)) *
              ((2 * (L : ℝ) ^ 2) * Real.exp (-(Real.log W ^ 2))) :=
            mul_le_mul_of_nonneg_right hcard (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (Real.exp_nonneg _))
        _ = _ := by ring
    have hbox_c := card_boxPrimOdd_le hL
    have hprod_c : (∑ t₀ ∈ goodT0, ((B_t t₀).card : ℝ)) * ((boxPrimOdd L).card : ℝ) ≤ (9 * (L : ℝ) ^ 2) * (9 * (L : ℝ) ^ 2) :=
      mul_le_mul hsum_Bt_card hbox_c (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
    calc 2 * ((p ^ 2 : ℕ) : ℝ) * (2 * ∑ t₀ ∈ goodT0, _)
        ≤ 2 * ((p ^ 2 : ℕ) : ℝ) * (2 * ∑ t₀ ∈ goodT0,
            ((B_t t₀).card : ℝ) * ((boxPrimOdd L).card : ℝ) * (2 * (L : ℝ) ^ 2) * Real.exp (-(Real.log W ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper) zero_le_two)
            (mul_nonneg zero_le_two hp2_pos.le)
      _ = 4 * ((p ^ 2 : ℕ) : ℝ) * ((∑ t₀ ∈ goodT0, ((B_t t₀).card : ℝ)) * ((boxPrimOdd L).card : ℝ)) *
            ((2 * (L : ℝ) ^ 2) * Real.exp (-(Real.log W ^ 2))) := by
          simp_rw [← Finset.sum_mul]; ring
      _ ≤ 4 * ((p ^ 2 : ℕ) : ℝ) * ((9 * (L : ℝ) ^ 2) * (9 * (L : ℝ) ^ 2)) *
            ((2 * (L : ℝ) ^ 2) * Real.exp (-(Real.log W ^ 2))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hprod_c (mul_nonneg (by norm_num) hp2_pos.le))
            (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (Real.exp_nonneg _))
      _ = _ := by ring
  have h4_cs : 2 * ((p ^ 2 : ℕ) : ℝ) * (2 * ∑ t₀ ∈ goodT0,
        ∑ z ∈ (B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0 ∧
            (¬ IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z.1 z.2 ∨
              seamUCoord p t₀ hp1 z.1 = 0 ∨ seamUCoord p t₀ hp1 z.2 = 0 ∨
              B_u < Nat.gcd (seamUCoord p t₀ hp1 z.1).natAbs (seamUCoord p t₀ hp1 z.2).natAbs)),
          ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) ^ 5) ≤
      2 * Real.sqrt (E_bad_pairs + 240 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 3200 * (L : ℝ) ^ 4 / (B_u : ℝ)) *
        Real.sqrt E_10 := by
    set BadSet : ℕ → Finset ((ℤ × ℤ) × (ℤ × ℤ)) := fun t₀ =>
      (B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0 ∧
        (¬ IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z.1 z.2 ∨
          seamUCoord p t₀ hp1 z.1 = 0 ∨ seamUCoord p t₀ hp1 z.2 = 0 ∨
          B_u < Nat.gcd (seamUCoord p t₀ hp1 z.1).natAbs (seamUCoord p t₀ hp1 z.2).natAbs))
    set U_tot := goodT0.sigma BadSet
    have hsig : (∑ t₀ ∈ goodT0, ∑ z ∈ BadSet t₀, ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) ^ 5) =
        ∑ x ∈ U_tot, ((z2Det x.2.1 x.2.2).natAbs.divisors.card : ℝ) ^ 5 :=
      (Finset.sum_sigma goodT0 BadSet (fun x => ((z2Det x.2.1 x.2.2).natAbs.divisors.card : ℝ) ^ 5)).symm
    have hcs1 : (∑ x ∈ U_tot, ((z2Det x.2.1 x.2.2).natAbs.divisors.card : ℝ) ^ 5) ^ 2 ≤
        (U_tot.card : ℝ) * (∑ x ∈ U_tot, ((z2Det x.2.1 x.2.2).natAbs.divisors.card : ℝ) ^ 10) := by
      have h := sq_sum_le_card_mul_sum_sq (s := U_tot)
        (f := fun x => ((z2Det x.2.1 x.2.2).natAbs.divisors.card : ℝ) ^ 5)
      simpa only [← pow_mul] using h
    have hU_card : 2 * ((p ^ 2 : ℕ) : ℝ) * (U_tot.card : ℝ) ≤
        E_bad_pairs + 240 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 3200 * (L : ℝ) ^ 4 / (B_u : ℝ) := by
      have hc_sig : (U_tot.card : ℝ) = ∑ t₀ ∈ goodT0, ((BadSet t₀).card : ℝ) := by
        rw [Finset.card_sigma, Nat.cast_sum]
      rw [hc_sig]
      have hper_c : ∀ t₀ ∈ goodT0, ((BadSet t₀).card : ℝ) ≤
          (∑ z ∈ (B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0 ∧
              ¬ IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z.1 z.2),
            ((z2Det z.1 z.2).natAbs.divisors.card : ℝ)) +
          (120 * (L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ) +
            1600 * (L : ℝ) ^ 4 / (((p ^ 2 : ℕ) : ℝ) ^ 2 * (B_u : ℝ))) := by
        intro t₀ ht₀
        set A₁ := (B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0 ∧
          ¬ IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z.1 z.2)
        set A₂ := (B_t t₀ ×ˢ B_t t₀).filter (fun z => seamUCoord p t₀ hp1 z.1 = 0 ∨
          seamUCoord p t₀ hp1 z.2 = 0 ∨
          B_u < Nat.gcd (seamUCoord p t₀ hp1 z.1).natAbs (seamUCoord p t₀ hp1 z.2).natAbs)
        have hsub_u : BadSet t₀ ⊆ A₁ ∪ A₂ := by
          intro z hz
          rcases Finset.mem_filter.mp hz with ⟨hpr, hne, hdisj⟩
          rcases hdisj with hng | hu
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpr, hne, hng⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpr, hu⟩)
        have hc1 : ((BadSet t₀).card : ℝ) ≤ (A₁.card : ℝ) + (A₂.card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
        have hA1 : (A₁.card : ℝ) ≤ ∑ z ∈ A₁, ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) := by
          have hge1 : ∀ z ∈ A₁, (1 : ℝ) ≤ ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) := fun z hz => by
            have hne := (Finset.mem_filter.mp hz).2.1
            have hmem : 1 ∈ (z2Det z.1 z.2).natAbs.divisors := Nat.one_mem_divisors.mpr (Int.natAbs_ne_zero.mpr hne)
            exact_mod_cast Finset.card_pos.mpr ⟨1, hmem⟩
          exact (show (A₁.card : ℝ) = ∑ _ ∈ A₁, (1 : ℝ) by rw [Finset.sum_const, nsmul_eq_mul, mul_one]).le.trans
            (Finset.sum_le_sum hge1)
        have hBt_sub : B_t t₀ ⊆ (boxPrimOdd L).filter (fun z => InCongLattice (p ^ 2) t₀ z) := fun z hz =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1, (Finset.mem_filter.mp hz).2⟩
        have hA2 := card_good_t0_bad_u_pairs_le hL hp1 hK hKp hKL hBu (hgood_t0_cond t₀ ht₀) hBt_sub
        linarith
      have hsum_c := Finset.sum_le_sum hper_c
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_c
      have hgood_card : (goodT0.card : ℝ) ≤ ((p ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hgood_sub).trans (by rw [Finset.card_range])
      have hb := seam_good_t0_bad_pairs_bound hL hp hp_odd hp2L hG hE hBsq hT hΔ_ge hΔ_le
      have hA1_sum : 2 * ((p ^ 2 : ℕ) : ℝ) * (∑ t₀ ∈ goodT0,
            ∑ z ∈ (B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0 ∧
                ¬ IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z.1 z.2),
              ((z2Det z.1 z.2).natAbs.divisors.card : ℝ)) ≤ E_bad_pairs :=
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hgood_sub
          (fun _ _ _ => Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)))
          (mul_nonneg zero_le_two hp2_pos.le)).trans hb
      have hA2_nn : 0 ≤ 120 * (L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ) +
          1600 * (L : ℝ) ^ 4 / (((p ^ 2 : ℕ) : ℝ) ^ 2 * (B_u : ℝ)) := by positivity
      have hA2_sum : 2 * ((p ^ 2 : ℕ) : ℝ) * ((goodT0.card : ℝ) *
            (120 * (L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ) +
              1600 * (L : ℝ) ^ 4 / (((p ^ 2 : ℕ) : ℝ) ^ 2 * (B_u : ℝ)))) ≤
          240 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 3200 * (L : ℝ) ^ 4 / (B_u : ℝ) := by
        calc _ ≤ 2 * ((p ^ 2 : ℕ) : ℝ) * (((p ^ 2 : ℕ) : ℝ) *
              (120 * (L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ) +
                1600 * (L : ℝ) ^ 4 / (((p ^ 2 : ℕ) : ℝ) ^ 2 * (B_u : ℝ)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgood_card hA2_nn)
                (mul_nonneg zero_le_two hp2_pos.le)
          _ = 240 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 3200 * (L : ℝ) ^ 4 / (B_u : ℝ) := by
              field_simp [hp2_pos.ne']; ring
      have hmul_sum := mul_le_mul_of_nonneg_left hsum_c (mul_nonneg zero_le_two hp2_pos.le)
      rw [mul_add] at hmul_sum
      linarith
    have hU_10 : 2 * ((p ^ 2 : ℕ) : ℝ) * (∑ x ∈ U_tot, ((z2Det x.2.1 x.2.2).natAbs.divisors.card : ℝ) ^ 10) ≤ E_10 := by
      rw [Finset.sum_sigma]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun t₀ _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => by
          rcases Finset.mem_filter.mp hz with ⟨hpr, hne, _⟩
          exact Finset.mem_filter.mpr ⟨hpr, hne⟩)
          (fun _ _ _ => pow_nonneg (Nat.cast_nonneg _) 10))) (mul_nonneg zero_le_two hp2_pos.le)).trans hE10_bound
    have hLHS_nn : 0 ≤ E_bad_pairs + 240 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 3200 * (L : ℝ) ^ 4 / (B_u : ℝ) :=
      le_trans (mul_nonneg (mul_nonneg zero_le_two hp2_pos.le) (Nat.cast_nonneg _)) hU_card
    have hprod : (2 * ((p ^ 2 : ℕ) : ℝ) * ∑ x ∈ U_tot, ((z2Det x.2.1 x.2.2).natAbs.divisors.card : ℝ) ^ 5) ^ 2 ≤
        (E_bad_pairs + 240 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 3200 * (L : ℝ) ^ 4 / (B_u : ℝ)) * E_10 := by
      calc (2 * ((p ^ 2 : ℕ) : ℝ) * ∑ x ∈ U_tot, ((z2Det x.2.1 x.2.2).natAbs.divisors.card : ℝ) ^ 5) ^ 2
          = (2 * ((p ^ 2 : ℕ) : ℝ)) ^ 2 * (∑ x ∈ U_tot, ((z2Det x.2.1 x.2.2).natAbs.divisors.card : ℝ) ^ 5) ^ 2 := by ring
        _ ≤ (2 * ((p ^ 2 : ℕ) : ℝ)) ^ 2 * ((U_tot.card : ℝ) *
              (∑ x ∈ U_tot, ((z2Det x.2.1 x.2.2).natAbs.divisors.card : ℝ) ^ 10)) :=
            mul_le_mul_of_nonneg_left hcs1 (sq_nonneg _)
        _ = (2 * ((p ^ 2 : ℕ) : ℝ) * (U_tot.card : ℝ)) *
              (2 * ((p ^ 2 : ℕ) : ℝ) * ∑ x ∈ U_tot, ((z2Det x.2.1 x.2.2).natAbs.divisors.card : ℝ) ^ 10) := by ring
        _ ≤ (E_bad_pairs + 240 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 3200 * (L : ℝ) ^ 4 / (B_u : ℝ)) * E_10 :=
            mul_le_mul hU_card hU_10
              (mul_nonneg (mul_nonneg zero_le_two hp2_pos.le)
                (Finset.sum_nonneg (fun _ _ => pow_nonneg (Nat.cast_nonneg _) 10)))
              hLHS_nn
    have hsq_le := Real.le_sqrt_of_sq_le hprod
    rw [Real.sqrt_mul hLHS_nn] at hsq_le
    rw [hsig]; linarith
  have h5_qls : 2 * ((p ^ 2 : ℕ) : ℝ) * (2 * ((goodT0.card : ℝ) *
        (2 * (G_bad : ℝ) ^ 4 * (B_sq : ℝ) ^ 4 * ((Nat.log 2 E_bad + 1 : ℕ) : ℝ) *
          (Real.log (B_u : ℝ) + 2) *
          (48384 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ) * B_max * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) +
           6272 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) ^ 2 * (R_hi : ℝ) *
             (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N))))) ≤
      8 * ((p ^ 2 : ℕ) : ℝ) ^ 2 * (G_bad : ℝ) ^ 4 * (B_sq : ℝ) ^ 4 * ((Nat.log 2 E_bad + 1 : ℕ) : ℝ) *
        (Real.log (B_u : ℝ) + 2) *
        (48384 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ) * B_max * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) +
         6272 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) ^ 2 * (R_hi : ℝ) *
           (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N)) := by
    have hgc : (goodT0.card : ℝ) ≤ ((p ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast (Finset.card_le_card hgood_sub).trans (by rw [Finset.card_range])
    have hlogBu_nn : 0 ≤ Real.log (B_u : ℝ) + 2 := by
      have : (1 : ℝ) ≤ (B_u : ℝ) := by exact_mod_cast hBu
      linarith [Real.log_nonneg this]
    have herr_nn : 0 ≤ 4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N :=
      (add_nonneg) (mul_nonneg (by norm_num) (Real.exp_nonneg _))
        (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))
    have hinner_nn : 0 ≤ 2 * (G_bad : ℝ) ^ 4 * (B_sq : ℝ) ^ 4 * ((Nat.log 2 E_bad + 1 : ℕ) : ℝ) *
        (Real.log (B_u : ℝ) + 2) *
        (48384 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ) * B_max * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) +
         6272 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) ^ 2 * (R_hi : ℝ) *
           (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N)) := by
      refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (pow_nonneg (Nat.cast_nonneg _) 4))
        (pow_nonneg (Nat.cast_nonneg _) 4)) (Nat.cast_nonneg _)) hlogBu_nn) ?_
      refine add_nonneg ?_ ?_
      · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
          hBmax_nn) (div_nonneg (sq_nonneg _) hp2_pos.le)
      · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
          (sq_nonneg _)) (Nat.cast_nonneg _)) herr_nn
    calc 2 * ((p ^ 2 : ℕ) : ℝ) * (2 * ((goodT0.card : ℝ) * _))
        ≤ 2 * ((p ^ 2 : ℕ) : ℝ) * (2 * (((p ^ 2 : ℕ) : ℝ) * _)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgc hinner_nn) zero_le_two)
            (mul_nonneg zero_le_two hp2_pos.le)
      _ = _ := by ring
  have hmul_all := mul_le_mul_of_nonneg_left hsum_all (mul_nonneg zero_le_two hp2_pos.le)
  rw [mul_add, mul_add, mul_add, mul_add] at hmul_all
  have h1_diag' : 2 * ((p ^ 2 : ℕ) : ℝ) * (∑ t₀ ∈ goodT0, 4 * ((B_t t₀).card : ℝ) *
        ((D : ℝ) * W + 2 * (L : ℝ) ^ 2 * Real.exp (-(Real.log W ^ 2)))) ≤
      72 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 * ((D : ℝ) * W + 2 * (L : ℝ) ^ 2 * Real.exp (-(Real.log W ^ 2))) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]; exact h1_diag
  have h2_bad' : 2 * ((p ^ 2 : ℕ) : ℝ) * (∑ t₀ ∈ goodT0, 2 *
        ∑ z ∈ (B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0 ∧
            ¬ IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z.1 z.2),
          ((z2Det z.1 z.2).natAbs.divisors.card : ℝ)) ≤ 2 * E_bad_pairs := by
    rw [← Finset.mul_sum]; exact h2_bad
  have h3_exp' : 2 * ((p ^ 2 : ℕ) : ℝ) * (∑ t₀ ∈ goodT0, 2 *
        ∑ z ∈ (B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0),
          ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) * Real.exp (-(Real.log W ^ 2))) ≤
      648 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 6 * Real.exp (-(Real.log W ^ 2)) := by
    rw [← Finset.mul_sum]; exact h3_exp
  have h4_cs' : 2 * ((p ^ 2 : ℕ) : ℝ) * (∑ t₀ ∈ goodT0, 2 *
        ∑ z ∈ (B_t t₀ ×ˢ B_t t₀).filter (fun z => z2Det z.1 z.2 ≠ 0 ∧
            (¬ IsGoodSeamPair p G_bad E_bad B_sq T_bad Δ_cut z.1 z.2 ∨
              seamUCoord p t₀ hp1 z.1 = 0 ∨ seamUCoord p t₀ hp1 z.2 = 0 ∨
              B_u < Nat.gcd (seamUCoord p t₀ hp1 z.1).natAbs (seamUCoord p t₀ hp1 z.2).natAbs)),
          ((z2Det z.1 z.2).natAbs.divisors.card : ℝ) ^ 5) ≤
      2 * Real.sqrt (E_bad_pairs + 240 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 3200 * (L : ℝ) ^ 4 / (B_u : ℝ)) *
        Real.sqrt E_10 := by
    rw [← Finset.mul_sum]; exact h4_cs
  have h5_qls' : 2 * ((p ^ 2 : ℕ) : ℝ) * (∑ _t₀ ∈ goodT0, 2 *
        (2 * (G_bad : ℝ) ^ 4 * (B_sq : ℝ) ^ 4 * ((Nat.log 2 E_bad + 1 : ℕ) : ℝ) *
          (Real.log (B_u : ℝ) + 2) *
          (48384 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ) * B_max * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) +
           6272 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) ^ 2 * (R_hi : ℝ) *
             (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N)))) ≤
      8 * ((p ^ 2 : ℕ) : ℝ) ^ 2 * (G_bad : ℝ) ^ 4 * (B_sq : ℝ) ^ 4 * ((Nat.log 2 E_bad + 1 : ℕ) : ℝ) *
        (Real.log (B_u : ℝ) + 2) *
        (48384 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ) * B_max * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) +
         6272 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) ^ 2 * (R_hi : ℝ) *
           (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N)) := by
    rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; exact h5_qls
  exact hmul_all.trans (add_le_add (add_le_add (add_le_add (add_le_add h1_diag' h2_bad') h3_exp') h4_cs') h5_qls')

set_option maxHeartbeats 600000 in
/-- Parametric master bound for the Seam `L2` Jacobi line sum! Combines:
1. `p ∣ d` (`seam_p_dvd_d_bound`),
2. `p ∣ a` (`seam_p_dvd_a_bound`),
3. bad `t₀` (`seam_bad_t0_bound`),
4. good `t₀` 4-way `(c₄, s_pos)` split -> `seam_good_t0_single_slice_bound`. -/
theorem seam_master_parametric_bound {C_hb ε : ℝ} (hC_hb : 0 < C_hb) (hε : 0 < ε)
    (hPrimal : ∀ {M' R' T_τ' D₀' : ℕ}, 1 ≤ M' → 1 ≤ R' → 1 ≤ D₀' → D₀' ≤ 2 * R' →
      ∀ (α : ℤ × ℤ → ℂ),
        let Dset := oddSqfDyadicDiv R' T_τ'
        let L_f := 2 * M' + 2
        let K : ℝ := ((M' : ℝ) * (2 * (R' : ℝ))) ^ ε
        let M_qls : ℝ := (D₀' : ℝ) +
          4 * C_hb * K * (4 * (D₀' : ℝ) * (M' : ℝ) +
            ((Nat.log 2 M' + 1 : ℕ) : ℝ) * Real.sqrt (M' : ℝ) * (2 * (R' : ℝ)))
        let B_tot : ℝ :=
          8 * (T_τ' : ℝ) * ((2 / (D₀' : ℝ)) * ((L_f : ℝ) + 12 * (R' : ℝ)) ^ 2 +
              48 * (R' : ℝ) * ((L_f : ℝ) + 12 * (R' : ℝ))) +
          4 * ((L_f : ℝ) + (D₀' : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ' : ℝ) / (R' : ℝ)) * M_qls
        (∑ r ∈ Dset, ∑ t ∈ Finset.range r,
            ‖∑ ab ∈ Finset.Icc (-(M' : ℤ)) (M' : ℤ) ×ˢ Finset.Icc (-(M' : ℤ)) (M' : ℤ),
                if (r : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 r : ℂ) else 0‖ ^ 2) ≤
          B_tot * ∑ ab ∈ Finset.Icc (-(M' : ℤ)) (M' : ℤ) ×ˢ Finset.Icc (-(M' : ℤ)) (M' : ℤ), ‖α ab‖ ^ 2)
    {L D T_τ p K_bad G_bad E_bad B_sq T_bad Δ_cut R_small R_hi B_u M D₀ D₀_p J N : ℕ}
    {W T_ξ B_max : ℝ}
    (hL : 1 ≤ L) (hD : p ≤ D) (hD2L : 2 * D ≤ 2 * L ^ 2)
    (hp : p.Prime) (hp_odd : Odd p) (hp2L : p ^ 2 ≤ L)
    (hK : 2 ≤ K_bad) (hKp : 2 * K_bad ≤ p) (hKL : 3 * K_bad * p ≤ L)
    (hG : 1 ≤ G_bad) (hE : 1 ≤ E_bad) (hBsq : 1 ≤ B_sq) (hT : 1 ≤ T_bad)
    (hRsmall : 1 ≤ R_small) (hBu : 1 ≤ B_u)
    (hΔ_ge : p ^ 2 ≤ G_bad * Δ_cut) (hΔ_le : G_bad * Δ_cut ≤ 2 * L ^ 2)
    (hW : 1 ≤ W)
    (hΔ_cond : (E_bad : ℝ) * (p : ℝ) ^ 2 * (D : ℝ) * W * (R_small : ℝ) ≤ (Δ_cut : ℝ))
    (hRhi_cond : 2 * (L : ℝ) ^ 2 * W ≤ (p : ℝ) ^ 2 * (D : ℝ) * (R_hi : ℝ))
    (hM_ge : 4 * K_bad * L / p + 2 ≤ M)
    (hD₀ : 1 ≤ D₀) (hD₀_le : (D₀ + 1) * (G_bad * B_sq ^ 4 * B_u) ≤ R_small)
    (hD₀p : 1 ≤ D₀_p) (hD₀p_le : D₀_p ≤ 2 * (D / p))
    (hJ : 9 * (2 * M + 1) * M ^ 2 < 2 ^ J)
    (hTξ : 1 ≤ T_ξ) (hBmax_nn : 0 ≤ B_max)
    (hBmax : ∀ R : ℕ, R_small / (2 * (G_bad * B_sq ^ 4 * B_u)) ≤ R → R ≤ R_hi → 1 ≤ R →
      let L_f := 2 * M + 2
      let K : ℝ := ((M : ℝ) * (2 * (R : ℝ))) ^ ε
      let M_qls : ℝ := (D₀ : ℝ) +
        4 * C_hb * K * (4 * (D₀ : ℝ) * (M : ℝ) +
          ((Nat.log 2 M + 1 : ℕ) : ℝ) * Real.sqrt (M : ℝ) * (2 * (R : ℝ)))
      8 * (T_bad : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R : ℝ)) ^ 2 +
          48 * (R : ℝ) * ((L_f : ℝ) + 12 * (R : ℝ))) +
      4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_bad : ℝ) / (R : ℝ)) * M_qls ≤ B_max)
    {α : ℤ × ℤ → ℂ} (hα : ∀ z, ‖α z‖ ≤ 1) :
    let D' := D / p
    let L_f := 2 * L + 2
    let B_dyad := fun (D1 : ℕ) =>
      let K : ℝ := ((L : ℝ) * (2 * (D1 : ℝ))) ^ ε
      let M_qls : ℝ := (D₀_p : ℝ) +
        4 * C_hb * K * (4 * (D₀_p : ℝ) * (L : ℝ) +
          ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ) * (2 * (D1 : ℝ)))
      8 * (T_τ : ℝ) * ((2 / (D₀_p : ℝ)) * ((L_f : ℝ) + 12 * (D1 : ℝ)) ^ 2 +
          48 * (D1 : ℝ) * ((L_f : ℝ) + 12 * (D1 : ℝ))) +
      4 * ((L_f : ℝ) + (D₀_p : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ : ℝ) / (D1 : ℝ)) * M_qls
    let E_bad_pairs : ℝ :=
      2400 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / Real.sqrt (G_bad : ℝ) +
      4400 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 4 / (T_bad : ℝ) +
      720 * (L : ℝ) ^ 2 * ((G_bad : ℝ) * (Δ_cut : ℝ)) * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 +
      4400 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / Real.sqrt (E_bad : ℝ) +
      4000 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / Real.sqrt (B_sq : ℝ) +
      2000 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / Real.sqrt (p : ℝ)
    let E_10 : ℝ :=
      28343520 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 1024
    (∑ d ∈ oddSqfDyadicDiv D T_τ, ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ boxPrimOdd L,
            if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) ≤
      (B_dyad D' + B_dyad (2 * D')) * (9 * (L : ℝ) ^ 2) +
      2 * (48 * (D : ℝ) * (L : ℝ) ^ 2 / (p : ℝ) +
        132 * Real.sqrt 2 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / (p : ℝ)) +
      (3600 * (D : ℝ) * (p : ℝ) ^ 2 * (L : ℝ) ^ 2 / (K_bad : ℝ) ^ 2 +
        27000 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / (K_bad : ℝ)) +
      1152 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 * ((D : ℝ) * W + 2 * (L : ℝ) ^ 2 * Real.exp (-(Real.log W ^ 2))) +
      32 * E_bad_pairs +
      10368 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 6 * Real.exp (-(Real.log W ^ 2)) +
      32 * Real.sqrt (E_bad_pairs + 240 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 3200 * (L : ℝ) ^ 4 / (B_u : ℝ)) *
        Real.sqrt E_10 +
      128 * ((p ^ 2 : ℕ) : ℝ) ^ 2 * (G_bad : ℝ) ^ 4 * (B_sq : ℝ) ^ 4 * ((Nat.log 2 E_bad + 1 : ℕ) : ℝ) *
        (Real.log (B_u : ℝ) + 2) *
        (48384 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ) * B_max * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) +
         6272 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) ^ 2 * (R_hi : ℝ) *
           (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N)) := by
  intro D' L_f B_dyad E_bad_pairs E_10
  have hp1 : 1 ≤ p := hp.one_le
  have hD1 : 1 ≤ D := le_trans hp1 hD
  have hpL : p ≤ L := le_trans (by nlinarith : p ≤ p ^ 2) hp2L
  have hKp' : K_bad ≤ p := by omega
  set α' : ℤ × ℤ → ℂ := fun z => if z ∈ boxPrimOdd L then α z else 0
  have hα'_supp : ∀ z, z ∉ boxPrimOdd L → α' z = 0 := fun z hz => by dsimp only [α']; exact if_neg hz
  have hα'_le : ∀ z, ‖α' z‖ ≤ 1 := fun z => by dsimp only [α']; split_ifs; exact hα z; simp
  set boxL : Finset (ℤ × ℤ) := Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)
  have hbox_sub : boxPrimOdd L ⊆ boxL := Finset.filter_subset _ _
  have hsplit_d : (∑ d ∈ oddSqfDyadicDiv D T_τ, ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ boxPrimOdd L, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) =
      (∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => p ∣ d), ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ boxL, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α' ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) +
      (∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d), ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ boxPrimOdd L, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not (oddSqfDyadicDiv D T_τ) (fun d => p ∣ d)]
    apply congrArg (· + _)
    refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun t _ => ?_))
    apply congrArg (fun x : ℂ => ‖x‖ ^ 2)
    rw [← Finset.sum_subset hbox_sub]
    · exact Finset.sum_congr rfl (fun ab hab => by dsimp only [α']; rw [if_pos hab])
    · intro ab _ hnot; dsimp only [α']; rw [if_neg hnot]; simp
  rw [hsplit_d]
  have hpart_pd : (∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => p ∣ d), ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ boxL, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α' ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) ≤
      (B_dyad D' + B_dyad (2 * D')) * (9 * (L : ℝ) ^ 2) := by
    have h1 := seam_p_dvd_d_bound (T_τ := T_τ) hC_hb hε hPrimal hL hD hp hp_odd hD₀p hD₀p_le α'
    have hsum_α' : (∑ ab ∈ boxL, ‖α' ab‖ ^ 2) ≤ 9 * (L : ℝ) ^ 2 := by
      calc (∑ ab ∈ boxL, ‖α' ab‖ ^ 2)
          ≤ ∑ _ab ∈ boxL, (1 : ℝ) := Finset.sum_le_sum (fun ab _ => by
            have := hα'_le ab; nlinarith [norm_nonneg (α' ab)])
        _ = (boxL.card : ℝ) := by simp
        _ ≤ 9 * (L : ℝ) ^ 2 := by
            have hc : boxL.card = (2 * L + 1) ^ 2 := by
              rw [Finset.card_product, Int.card_Icc, sq]
              have hsub : (L : ℤ) + 1 - -(L : ℤ) = ((2 * L + 1 : ℕ) : ℤ) := by push_cast; ring
              rw [hsub, Int.toNat_natCast]
            rw [hc]; push_cast
            have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
            nlinarith
    have hBdyad_nn : ∀ D1 : ℕ, 0 ≤ B_dyad D1 := fun D1 => by
      dsimp only [B_dyad]
      have hK_nn : 0 ≤ ((L : ℝ) * (2 * (D1 : ℝ))) ^ ε :=
        Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg zero_le_two (Nat.cast_nonneg _))) _
      have hM_nn : 0 ≤ (D₀_p : ℝ) + 4 * C_hb * ((L : ℝ) * (2 * (D1 : ℝ))) ^ ε *
          (4 * (D₀_p : ℝ) * (L : ℝ) + ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ) * (2 * (D1 : ℝ))) :=
        (add_nonneg) (Nat.cast_nonneg _)
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC_hb.le) hK_nn)
            (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
                (mul_nonneg zero_le_two (Nat.cast_nonneg _)))))
      have hLf_nn : 0 ≤ (L_f : ℝ) := Nat.cast_nonneg _
      have hLf12_nn : 0 ≤ (L_f : ℝ) + 12 * (D1 : ℝ) :=
        (add_nonneg) hLf_nn (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      refine add_nonneg ?_ ?_
      · exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
          (add_nonneg (mul_nonneg (div_nonneg zero_le_two (Nat.cast_nonneg _)) (sq_nonneg _))
            (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hLf12_nn))
      · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
          (add_nonneg hLf_nn (div_nonneg (pow_nonneg (Nat.cast_nonneg _) 6)
            (mul_nonneg (by norm_num) hLf_nn))))
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hM_nn
    exact h1.trans (mul_le_mul_of_nonneg_left hsum_α' (add_nonneg (hBdyad_nn _) (hBdyad_nn _)))
  set B_t : ℕ → Finset (ℤ × ℤ) := fun t₀ =>
    ((boxPrimOdd L).filter (fun ab => ¬ (p : ℤ) ∣ ab.1)).filter (fun ab => InCongLattice (p ^ 2) t₀ ab)
  set badT0 : Finset ℕ := (Finset.range (p ^ 2)).filter
    (fun t₀ => ∃ v : ℤ × ℤ, v ≠ (0, 0) ∧ InCongLattice (p ^ 2) t₀ v ∧ z2NormSq v < ((p / K_bad : ℕ) : ℤ) ^ 2)
  set goodT0 : Finset ℕ := (Finset.range (p ^ 2)).filter
    (fun t₀ => ¬ ∃ v : ℤ × ℤ, v ≠ (0, 0) ∧ InCongLattice (p ^ 2) t₀ v ∧ z2NormSq v < ((p / K_bad : ℕ) : ℤ) ^ 2)
  have henlarge : (∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d), ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ boxPrimOdd L, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) ≤
      2 * (48 * (D : ℝ) * (L : ℝ) ^ 2 / (p : ℝ) +
        132 * Real.sqrt 2 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / (p : ℝ)) +
      (3600 * (D : ℝ) * (p : ℝ) ^ 2 * (L : ℝ) ^ 2 / (K_bad : ℝ) ^ 2 +
        27000 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / (K_bad : ℝ)) +
      2 * ((p ^ 2 : ℕ) : ℝ) * ∑ t₀ ∈ goodT0,
        ∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d), ∑ t ∈ Finset.range d,
          ‖∑ ab ∈ B_t t₀, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 := by
    have hsum_en : (∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d), ∑ t ∈ Finset.range d,
          ‖∑ ab ∈ boxPrimOdd L, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) ≤
        2 * (∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d), ∑ t ∈ Finset.range d,
          ‖∑ ab ∈ (boxPrimOdd L).filter (fun ab => (p : ℤ) ∣ ab.1),
              if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) +
        2 * ((p ^ 2 : ℕ) : ℝ) * ∑ t₀ ∈ Finset.range (p ^ 2),
          ∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d), ∑ t ∈ Finset.range d,
            ‖∑ ab ∈ B_t t₀, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 := by
      calc _ ≤ ∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d),
              (2 * (∑ t ∈ Finset.range d,
                ‖∑ ab ∈ (boxPrimOdd L).filter (fun ab => (p : ℤ) ∣ ab.1),
                    if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) +
               2 * ((p ^ 2 : ℕ) : ℝ) * ∑ t₀ ∈ Finset.range (p ^ 2), ∑ t ∈ Finset.range d,
                ‖∑ ab ∈ B_t t₀, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) :=
            Finset.sum_le_sum (fun d _ => enlarging_moduli_single_d_le hp (boxPrimOdd L) α)
        _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    have hpa : (∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d), ∑ t ∈ Finset.range d,
          ‖∑ ab ∈ (boxPrimOdd L).filter (fun ab => (p : ℤ) ∣ ab.1),
              if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) ≤
        48 * (D : ℝ) * (L : ℝ) ^ 2 / (p : ℝ) +
        132 * Real.sqrt 2 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / (p : ℝ) := by
      have h1 := seam_p_dvd_a_bound (T_τ := T_τ) hL hD1 hp1 hpL hα'_supp hα'_le
      refine le_trans ?_ h1
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ =>
        Finset.sum_nonneg (fun _ _ => sq_nonneg _))).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun t _ => ?_))
      apply congrArg (fun x : ℂ => ‖x‖ ^ 2)
      rw [← Finset.sum_subset (Finset.filter_subset_filter _ hbox_sub)]
      · exact Finset.sum_congr rfl (fun ab hab => by dsimp only [α']; rw [if_pos (Finset.mem_filter.mp hab).1])
      · intro ab hab hnot
        have hnb : ab ∉ boxPrimOdd L := fun hm => hnot (Finset.mem_filter.mpr ⟨hm, (Finset.mem_filter.mp hab).2⟩)
        dsimp only [α']; rw [if_neg hnb]; simp
    have hsplit_t0 : (∑ t₀ ∈ Finset.range (p ^ 2),
          ∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d), ∑ t ∈ Finset.range d,
            ‖∑ ab ∈ B_t t₀, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) =
        (∑ t₀ ∈ badT0, ∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d), ∑ t ∈ Finset.range d,
            ‖∑ ab ∈ B_t t₀, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) +
        (∑ t₀ ∈ goodT0, ∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d), ∑ t ∈ Finset.range d,
            ‖∑ ab ∈ B_t t₀, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hbad : 2 * ((p ^ 2 : ℕ) : ℝ) * (∑ t₀ ∈ badT0,
          ∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d), ∑ t ∈ Finset.range d,
            ‖∑ ab ∈ B_t t₀, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) ≤
        3600 * (D : ℝ) * (p : ℝ) ^ 2 * (L : ℝ) ^ 2 / (K_bad : ℝ) ^ 2 +
        27000 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / (K_bad : ℝ) := by
      have h1 := seam_bad_t0_bound (T_τ := T_τ) hL hD1 hp hp2L hK hKp' hα'_supp hα'_le
      refine le_trans ?_ h1
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun t₀ _ => ?_)) (by positivity)
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ =>
        Finset.sum_nonneg (fun _ _ => sq_nonneg _))).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun t _ => ?_))
      apply congrArg (fun x : ℂ => ‖x‖ ^ 2)
      have hsub_t : B_t t₀ ⊆ (boxL.filter (fun ab => ¬ (p : ℤ) ∣ ab.1)).filter (fun ab => InCongLattice (p ^ 2) t₀ ab) :=
        Finset.filter_subset_filter _ (Finset.filter_subset_filter _ hbox_sub)
      rw [← Finset.sum_subset hsub_t]
      · exact Finset.sum_congr rfl (fun ab hab => by
          dsimp only [α']; rw [if_pos (Finset.mem_filter.mp (Finset.mem_filter.mp hab).1).1])
      · intro ab hab hnot
        have hnb : ab ∉ boxPrimOdd L := fun hm =>
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm, (Finset.mem_filter.mp (Finset.mem_filter.mp hab).1).2⟩,
            (Finset.mem_filter.mp hab).2⟩)
        dsimp only [α']; rw [if_neg hnb]; simp
    rw [hsplit_t0, mul_add] at hsum_en
    linarith
  set slices : Finset (ℤ × Bool) := ({(1 : ℤ), 3} : Finset ℤ) ×ˢ ({true, false} : Finset Bool)
  have hslices_card : slices.card = 4 := by decide
  have hgood_t0_cond : ∀ t₀ ∈ goodT0, ((p / K_bad : ℕ) : ℤ) ^ 2 ≤ z2NormSq (seamBasis p t₀ hp1).1 := by
    intro t₀ ht₀
    have hnot := (Finset.mem_filter.mp ht₀).2
    have hb := seamBasis_spec p t₀ hp1
    have hv1_ne : (seamBasis p t₀ hp1).1 ≠ (0, 0) := by
      intro h0; have := hb.2.2.2.1; rw [h0] at this; unfold z2NormSq at this; simp at this
    by_contra hlt
    exact hnot ⟨(seamBasis p t₀ hp1).1, hv1_ne, hb.1, not_le.mp hlt⟩
  have hgood_tot : 2 * ((p ^ 2 : ℕ) : ℝ) * ∑ t₀ ∈ goodT0,
        ∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d), ∑ t ∈ Finset.range d,
          ‖∑ ab ∈ B_t t₀, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 ≤
      1152 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 * ((D : ℝ) * W + 2 * (L : ℝ) ^ 2 * Real.exp (-(Real.log W ^ 2))) +
      32 * E_bad_pairs +
      10368 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 6 * Real.exp (-(Real.log W ^ 2)) +
      32 * Real.sqrt (E_bad_pairs + 240 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 3200 * (L : ℝ) ^ 4 / (B_u : ℝ)) *
        Real.sqrt E_10 +
      128 * ((p ^ 2 : ℕ) : ℝ) ^ 2 * (G_bad : ℝ) ^ 4 * (B_sq : ℝ) ^ 4 * ((Nat.log 2 E_bad + 1 : ℕ) : ℝ) *
        (Real.log (B_u : ℝ) + 2) *
        (48384 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ) * B_max * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) +
         6272 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) ^ 2 * (R_hi : ℝ) *
           (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N)) := by
    have h4w : (∑ t₀ ∈ goodT0, ∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d), ∑ t ∈ Finset.range d,
          ‖∑ ab ∈ B_t t₀, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) ≤
        4 * ∑ cs ∈ slices, ∑ t₀ ∈ goodT0,
          ∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d), ∑ t ∈ Finset.range d,
            ‖∑ ab ∈ (B_t t₀).filter (fun ab => ab.1 % 4 = cs.1 ∧ (0 < ab.1) = (cs.2 = true)),
                if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 := by
      calc _ ≤ ∑ t₀ ∈ goodT0, 4 * ∑ cs ∈ slices,
              ∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d), ∑ t ∈ Finset.range d,
                ‖∑ ab ∈ (B_t t₀).filter (fun ab => ab.1 % 4 = cs.1 ∧ (0 < ab.1) = (cs.2 = true)),
                    if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 :=
            Finset.sum_le_sum (fun t₀ _ => four_way_mod4_sign_split (D := D) (T_τ := T_τ) (p := p) (t₀ := t₀) α)
        _ = 4 * ∑ cs ∈ slices, ∑ t₀ ∈ goodT0, _ := by rw [← Finset.mul_sum, Finset.sum_comm]
    have h4w' : 2 * ((p ^ 2 : ℕ) : ℝ) * (∑ t₀ ∈ goodT0,
          ∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d), ∑ t ∈ Finset.range d,
            ‖∑ ab ∈ B_t t₀, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) ≤
        4 * ∑ cs ∈ slices, (2 * ((p ^ 2 : ℕ) : ℝ) * ∑ t₀ ∈ goodT0,
          ∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d), ∑ t ∈ Finset.range d,
            ‖∑ ab ∈ (B_t t₀).filter (fun ab => ab.1 % 4 = cs.1 ∧ (0 < ab.1) = (cs.2 = true)),
                if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) := by
      calc 2 * ((p ^ 2 : ℕ) : ℝ) * (∑ t₀ ∈ goodT0,
            ∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d), ∑ t ∈ Finset.range d,
              ‖∑ ab ∈ B_t t₀, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2)
          ≤ 2 * ((p ^ 2 : ℕ) : ℝ) * (4 * ∑ cs ∈ slices, ∑ t₀ ∈ goodT0,
              ∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d), ∑ t ∈ Finset.range d,
                ‖∑ ab ∈ (B_t t₀).filter (fun ab => ab.1 % 4 = cs.1 ∧ (0 < ab.1) = (cs.2 = true)),
                    if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h4w (mul_nonneg zero_le_two (Nat.cast_nonneg _))
        _ = 4 * (2 * ((p ^ 2 : ℕ) : ℝ) * ∑ cs ∈ slices, ∑ t₀ ∈ goodT0,
              ∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d), ∑ t ∈ Finset.range d,
                ‖∑ ab ∈ (B_t t₀).filter (fun ab => ab.1 % 4 = cs.1 ∧ (0 < ab.1) = (cs.2 = true)),
                    if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) := by ring
        _ = 4 * ∑ cs ∈ slices, (2 * ((p ^ 2 : ℕ) : ℝ) * ∑ t₀ ∈ goodT0,
              ∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d), ∑ t ∈ Finset.range d,
                ‖∑ ab ∈ (B_t t₀).filter (fun ab => ab.1 % 4 = cs.1 ∧ (0 < ab.1) = (cs.2 = true)),
                    if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) := by
            rw [Finset.mul_sum]
    have hper_cs : ∀ cs ∈ slices,
        2 * ((p ^ 2 : ℕ) : ℝ) * ∑ t₀ ∈ goodT0,
          ∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d), ∑ t ∈ Finset.range d,
            ‖∑ ab ∈ (B_t t₀).filter (fun ab => ab.1 % 4 = cs.1 ∧ (0 < ab.1) = (cs.2 = true)),
                if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2 ≤
          72 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 * ((D : ℝ) * W + 2 * (L : ℝ) ^ 2 * Real.exp (-(Real.log W ^ 2))) +
          2 * E_bad_pairs +
          648 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 6 * Real.exp (-(Real.log W ^ 2)) +
          2 * Real.sqrt (E_bad_pairs + 240 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 3200 * (L : ℝ) ^ 4 / (B_u : ℝ)) *
            Real.sqrt E_10 +
          8 * ((p ^ 2 : ℕ) : ℝ) ^ 2 * (G_bad : ℝ) ^ 4 * (B_sq : ℝ) ^ 4 * ((Nat.log 2 E_bad + 1 : ℕ) : ℝ) *
            (Real.log (B_u : ℝ) + 2) *
            (48384 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ) * B_max * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) +
             6272 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) ^ 2 * (R_hi : ℝ) *
               (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N)) := fun cs _ =>
      seam_good_t0_single_slice_bound (T_τ := T_τ) (N := N) hC_hb hε hPrimal hL hD1 hD2L hp hp_odd hp2L
        hK hKp hKL hG hE hBsq hT hRsmall hBu hΔ_ge hΔ_le hW hΔ_cond hRhi_cond hM_ge hD₀ hD₀_le hJ hTξ
        hBmax_nn hBmax (Finset.filter_subset _ _) hgood_t0_cond hα cs.1 cs.2
    have hsum_cs := Finset.sum_le_sum hper_cs
    rw [Finset.sum_const, hslices_card, nsmul_eq_mul, show ((4 : ℕ) : ℝ) = 4 by norm_num] at hsum_cs
    have hstep := h4w'.trans (mul_le_mul_of_nonneg_left hsum_cs (by norm_num))
    refine hstep.trans (le_of_eq ?_)
    set A1 : ℝ := ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 * ((D : ℝ) * W + 2 * (L : ℝ) ^ 2 * Real.exp (-(Real.log W ^ 2)))
    set A3 : ℝ := ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 6 * Real.exp (-(Real.log W ^ 2))
    set A4 : ℝ := Real.sqrt (E_bad_pairs + 240 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 3200 * (L : ℝ) ^ 4 / (B_u : ℝ)) *
      Real.sqrt E_10
    set A5 : ℝ := ((p ^ 2 : ℕ) : ℝ) ^ 2 * (G_bad : ℝ) ^ 4 * (B_sq : ℝ) ^ 4 * ((Nat.log 2 E_bad + 1 : ℕ) : ℝ) *
      (Real.log (B_u : ℝ) + 2) *
      (48384 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ) * B_max * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) +
       6272 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) ^ 2 * (R_hi : ℝ) *
         (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N))
    ring
  have hcomb : (∑ d ∈ (oddSqfDyadicDiv D T_τ).filter (fun d => ¬ p ∣ d), ∑ t ∈ Finset.range d,
        ‖∑ ab ∈ boxPrimOdd L, if (d : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 d : ℂ) else 0‖ ^ 2) ≤
      2 * (48 * (D : ℝ) * (L : ℝ) ^ 2 / (p : ℝ) +
        132 * Real.sqrt 2 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / (p : ℝ)) +
      (3600 * (D : ℝ) * (p : ℝ) ^ 2 * (L : ℝ) ^ 2 / (K_bad : ℝ) ^ 2 +
        27000 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / (K_bad : ℝ)) +
      (1152 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 * ((D : ℝ) * W + 2 * (L : ℝ) ^ 2 * Real.exp (-(Real.log W ^ 2))) +
       32 * E_bad_pairs +
       10368 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 6 * Real.exp (-(Real.log W ^ 2)) +
       32 * Real.sqrt (E_bad_pairs + 240 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 3200 * (L : ℝ) ^ 4 / (B_u : ℝ)) *
         Real.sqrt E_10 +
       128 * ((p ^ 2 : ℕ) : ℝ) ^ 2 * (G_bad : ℝ) ^ 4 * (B_sq : ℝ) ^ 4 * ((Nat.log 2 E_bad + 1 : ℕ) : ℝ) *
         (Real.log (B_u : ℝ) + 2) *
         (48384 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ) * B_max * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) +
          6272 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) ^ 2 * (R_hi : ℝ) *
            (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N))) :=
    henlarge.trans (add_le_add le_rfl hgood_tot)
  exact (add_le_add hpart_pd hcomb).trans (le_of_eq (by
    set T0 : ℝ := (B_dyad D' + B_dyad (2 * D')) * (9 * (L : ℝ) ^ 2)
    set T1 : ℝ := 2 * (48 * (D : ℝ) * (L : ℝ) ^ 2 / (p : ℝ) +
      132 * Real.sqrt 2 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / (p : ℝ))
    set T2 : ℝ := 3600 * (D : ℝ) * (p : ℝ) ^ 2 * (L : ℝ) ^ 2 / (K_bad : ℝ) ^ 2 +
      27000 * (L : ℝ) ^ 4 * (Real.log (2 * (L : ℝ) ^ 2) + 1) ^ 2 / (K_bad : ℝ)
    set T3 : ℝ := 1152 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 * ((D : ℝ) * W + 2 * (L : ℝ) ^ 2 * Real.exp (-(Real.log W ^ 2)))
    set T4 : ℝ := 32 * E_bad_pairs
    set T5 : ℝ := 10368 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 6 * Real.exp (-(Real.log W ^ 2))
    set T6 : ℝ := 32 * Real.sqrt (E_bad_pairs + 240 * ((p ^ 2 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 3200 * (L : ℝ) ^ 4 / (B_u : ℝ)) *
      Real.sqrt E_10
    set T7 : ℝ := 128 * ((p ^ 2 : ℕ) : ℝ) ^ 2 * (G_bad : ℝ) ^ 4 * (B_sq : ℝ) ^ 4 * ((Nat.log 2 E_bad + 1 : ℕ) : ℝ) *
      (Real.log (B_u : ℝ) + 2) *
      (48384 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ) * B_max * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) +
       6272 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) ^ 2 * (R_hi : ℝ) *
         (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N))
    ring))

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
