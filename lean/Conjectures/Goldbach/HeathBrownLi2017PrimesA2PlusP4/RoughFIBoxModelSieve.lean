import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIBoxModel

/-!
# Sieve Upper Bounds for `boxModel`: Selberg Strip and Term 4B

Proves the two sieve upper bounds needed to compare `boxRoughCount X z₀` with `boxModel X z₀`
via Harman's two-step Buchstab identity:
1. `boxModel_strip_upper_bound`: Selberg `Λ²` strip bound on `[X^(1/2 - δ), √X]`:
   `≤ 50000000 * δ * (boxRoughMainTerm X z₀ / Real.log X)`.
2. `boxModel_term4B_upper_bound`: Part 4B semiprime bound (`p * q > X^(1/2 - δ)` for `0 < δ ≤ 1/10000`):
   `≤ (20 / 1000) * sieveProd (Nat.sqrt X + 1) * boxRoughMainTerm X z₀`.
-/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators

section BoxModelStripBound

set_option maxHeartbeats 600000 in
/-- Selberg `Λ²` upper bound on `[X^(1/2 - δ), √X]` for `boxModel X z₀`, uniform in `z₀`. -/
theorem boxModel_strip_upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ (1 : ℝ) / 100 →
      ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → ∀ z₀ : ℕ,
        (∑ p ∈ (Finset.Icc (Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2 - δ))) (Nat.sqrt X)).filter Nat.Prime,
          ∑ m ∈ roughSet (X / p) p, boxModel X z₀ (p * m)) ≤
        C * δ * (boxRoughMainTerm X z₀ / Real.log (X : ℝ)) := by
  obtain ⟨X_pow, hX_pow, htypeI_pow⟩ := boxModel_typeI_power_bound
  refine ⟨50000000, by norm_num, fun δ hδ_pos hδ_le => ?_⟩
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      (257 : ℝ) ≤ x ^ ((1 : ℝ) / 1000) ∧
      2 * x ^ ((1 : ℝ) / 2000) ≤ x ^ ((1 : ℝ) / 1000) ∧
      (5 : ℝ) ≤ x ^ ((1 : ℝ) / 2 - δ) ∧
      x ^ ((2 : ℝ) / 1000) + 1 < x ^ ((1 : ℝ) / 2 - δ) ∧
      x ^ ((1 : ℝ) / 4) + 1 ≤ x ^ ((1 : ℝ) / 2 - δ) ∧
      1 / (x ^ ((1 : ℝ) / 2 - δ) - 1) ≤ δ * Real.log x ∧
      1 / Real.log x ≤ δ ∧
      x ^ ((502 : ℝ) / 1000) + 1 ≤ x ^ ((51 : ℝ) / 100) ∧
      Real.log x / δ ≤ x ^ ((8 : ℝ) / 1000) := by
    have h1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).eventually_ge_atTop 257
    have h2 : ∀ᶠ x : ℝ in Filter.atTop, 2 * x ^ ((1 : ℝ) / 2000) ≤ x ^ ((1 : ℝ) / 1000) := by
      filter_upwards [(tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2000)).eventually_ge_atTop 2,
        Filter.eventually_gt_atTop (0 : ℝ)] with x hx hx0
      have hmul : x ^ ((1 : ℝ) / 2000) * x ^ ((1 : ℝ) / 2000) = x ^ ((1 : ℝ) / 1000) := by
        rw [← Real.rpow_add hx0]; norm_num
      nlinarith [Real.rpow_nonneg hx0.le ((1 : ℝ) / 2000)]
    have h3 := (tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 / 2 - δ)).eventually_ge_atTop 5
    have h4 : ∀ᶠ x : ℝ in Filter.atTop, x ^ ((2 : ℝ) / 1000) + 1 < x ^ ((1 : ℝ) / 2 - δ) := by
      filter_upwards [(tendsto_rpow_atTop (by linarith : (0 : ℝ) < (1 / 2 - δ) - 2 / 1000)).eventually_gt_atTop 2,
        Filter.eventually_gt_atTop (1 : ℝ)] with x hx hx1
      have hmul : x ^ ((2 : ℝ) / 1000) * x ^ ((1 : ℝ) / 2 - δ - (2 : ℝ) / 1000) = x ^ ((1 : ℝ) / 2 - δ) := by
        rw [← Real.rpow_add (by linarith)]; ring_nf
      have hge1 : 1 ≤ x ^ ((2 : ℝ) / 1000) := Real.one_le_rpow hx1.le (by norm_num)
      nlinarith
    have h5 : ∀ᶠ x : ℝ in Filter.atTop, x ^ ((1 : ℝ) / 4) + 1 ≤ x ^ ((1 : ℝ) / 2 - δ) := by
      filter_upwards [(tendsto_rpow_atTop (by linarith : (0 : ℝ) < (1 / 2 - δ) - 1 / 4)).eventually_ge_atTop 2,
        Filter.eventually_gt_atTop (1 : ℝ)] with x hx hx1
      have hmul : x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 2 - δ - (1 : ℝ) / 4) = x ^ ((1 : ℝ) / 2 - δ) := by
        rw [← Real.rpow_add (by linarith)]; ring_nf
      have hge1 : 1 ≤ x ^ ((1 : ℝ) / 4) := Real.one_le_rpow hx1.le (by norm_num)
      nlinarith
    have h6 : ∀ᶠ x : ℝ in Filter.atTop, 1 / (x ^ ((1 : ℝ) / 2 - δ) - 1) ≤ δ * Real.log x := by
      filter_upwards [(tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 / 2 - δ)).eventually_ge_atTop 2,
        Real.tendsto_log_atTop.eventually_ge_atTop (1 / δ)] with x hx hlog
      have h1 : 1 / (x ^ ((1 : ℝ) / 2 - δ) - 1) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      have h2 : 1 ≤ δ * Real.log x := by
        rw [div_le_iff₀ hδ_pos] at hlog; linarith
      linarith
    have h7 : ∀ᶠ x : ℝ in Filter.atTop, 1 / Real.log x ≤ δ := by
      filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (1 / δ),
        Real.tendsto_log_atTop.eventually_gt_atTop 0] with x hlog hlog0
      rw [div_le_iff₀ hlog0]; rw [div_le_iff₀ hδ_pos] at hlog; linarith
    have h8 : ∀ᶠ x : ℝ in Filter.atTop, x ^ ((502 : ℝ) / 1000) + 1 ≤ x ^ ((51 : ℝ) / 100) := by
      filter_upwards [(tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 8 / 1000)).eventually_ge_atTop 2,
        Filter.eventually_gt_atTop (1 : ℝ)] with x hx hx1
      have hmul : x ^ ((502 : ℝ) / 1000) * x ^ ((8 : ℝ) / 1000) = x ^ ((51 : ℝ) / 100) := by
        rw [← Real.rpow_add (by linarith)]; norm_num
      have hge1 : 1 ≤ x ^ ((502 : ℝ) / 1000) := Real.one_le_rpow hx1.le (by norm_num)
      nlinarith
    have h9 : ∀ᶠ x : ℝ in Filter.atTop, Real.log x / δ ≤ x ^ ((8 : ℝ) / 1000) := by
      have ht := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 8 / 1000)
      have hbd := ht.bound hδ_pos
      filter_upwards [hbd, Filter.eventually_gt_atTop (1 : ℝ)] with x hx hx1
      rw [Real.norm_of_nonneg (Real.log_nonneg hx1.le),
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
      rw [div_le_iff₀ hδ_pos]; linarith
    filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9] with x a b c d e f g h i
    exact ⟨a, b, c, d, e, f, g, h, i⟩
  rcases Filter.eventually_atTop.mp hev with ⟨X_r, hXr⟩
  refine ⟨max X_pow (Nat.ceil X_r + 1), hX_pow.trans (le_max_left _ _), fun X hX z₀ => ?_⟩
  have hX_ge_pow : X_pow ≤ X := le_trans (le_max_left _ _) hX
  have hX100 : 100000 ≤ X := hX_pow.trans hX_ge_pow
  have hXrX : X_r ≤ (X : ℝ) := (Nat.le_ceil X_r).trans (by
    have : Nat.ceil X_r + 1 ≤ X := le_trans (le_max_right _ _) hX
    exact_mod_cast (by omega : Nat.ceil X_r ≤ X))
  rcases hXr (X : ℝ) hXrX with ⟨hDs_r, h2_2000, hA_5, hDs2_A, hP2_A, hinvA, hinvLog, h502_51, hlog_dom⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_gt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos hX_gt1
  set D_s := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 1000))
  set A := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2 - δ))
  set B := Nat.sqrt X
  set D_ext := Nat.floor ((X : ℝ) ^ ((51 : ℝ) / 100))
  set P_strip := (Finset.Icc A B).filter Nat.Prime
  set M_raw : ℝ := boxRoughMainTerm X z₀
  have hM_raw_nn : 0 ≤ M_raw := boxRoughMainTerm_nonneg X z₀
  have hDs_ge : 256 ≤ D_s := by have : 257 ≤ D_s := Nat.le_floor hDs_r; omega
  have hDs_pos : 1 ≤ D_s := by omega
  have hA_ge4 : 4 ≤ A := by have : 5 ≤ A := Nat.le_floor hA_5; omega
  have hA_gt : (X : ℝ) ^ ((1 : ℝ) / 2 - δ) - 1 < (A : ℝ) := Nat.sub_one_lt_floor _
  have hA_le : (A : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - δ) := Nat.floor_le (by positivity)
  have hDs_le : (D_s : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 1000) := Nat.floor_le (by positivity)
  have hDs2_le : (D_s ^ 2 : ℝ) ≤ (X : ℝ) ^ ((2 : ℝ) / 1000) := by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg D_s) hDs_le 2
    have hr : ((X : ℝ) ^ ((1 : ℝ) / 1000)) ^ 2 = (X : ℝ) ^ ((2 : ℝ) / 1000) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
    linarith
  have hDs2_lt_A_nat : D_s ^ 2 < A := by
    have hlt : ((D_s ^ 2 : ℕ) : ℝ) < (A : ℝ) := by push_cast at hDs2_le ⊢; linarith
    exact_mod_cast hlt
  have hDs_lt_A : D_s < A := lt_of_le_of_lt (by nlinarith : D_s ≤ D_s ^ 2) hDs2_lt_A_nat
  have hB_le : (B : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) := by
    have hsq : (B : ℝ) * (B : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.sqrt_le X
    have hr : ((X : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (X : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
    nlinarith [Real.rpow_nonneg hX_pos.le ((1 : ℝ) / 2), Nat.cast_nonneg (α := ℝ) B]
  have hAB : A ≤ B := by
    have hle : (A : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) :=
      hA_le.trans (Real.rpow_le_rpow_of_exponent_le hX_gt1.le (by linarith))
    have hsq : (A : ℝ) ^ 2 ≤ (X : ℝ) := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg A) hle 2
      have hr : ((X : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (X : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
      linarith
    exact Nat.le_sqrt.mpr (by exact_mod_cast (by nlinarith : (A : ℝ) * (A : ℝ) ≤ (X : ℝ)))
  have hBDs2_le_Dext : B * D_s ^ 2 ≤ D_ext := by
    have hmul : ((B * D_s ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) ^ ((502 : ℝ) / 1000) := by
      push_cast
      calc (B : ℝ) * (D_s : ℝ) ^ 2
          ≤ (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((2 : ℝ) / 1000) :=
            mul_le_mul hB_le hDs2_le (by positivity) (by positivity)
        _ = (X : ℝ) ^ ((502 : ℝ) / 1000) := by rw [← Real.rpow_add hX_pos]; norm_num
    exact Nat.le_floor (by linarith)
  set E : ℕ → ℝ := fun q =>
    |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => q ∣ n), boxModel X z₀ n) -
      ((rho q : ℝ) / (q : ℝ)) * M_raw|
  have hsplit : (∑ p ∈ P_strip, ∑ m ∈ roughSet (X / p) p, boxModel X z₀ (p * m)) ≤
      (∑ p ∈ P_strip, ((rho p : ℝ) / (p : ℝ))) * M_raw * (1 / selbergSumG D_s) +
      ∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
        ∑ p ∈ P_strip, E (p * Nat.lcm d₁ d₂) := by
    have hper_p : ∀ p ∈ P_strip,
        (∑ m ∈ roughSet (X / p) p, boxModel X z₀ (p * m)) ≤
        ∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
          selbergLam D_s d₁ * selbergLam D_s d₂ *
            (∑ n ∈ (Finset.Icc 2 X).filter (fun n => p * Nat.lcm d₁ d₂ ∣ n), boxModel X z₀ n) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpI, hp_pr⟩
      rcases Finset.mem_Icc.mp hpI with ⟨hpA, _⟩
      have hrough_sq : ∀ m ∈ roughSet (X / p) p,
          boxModel X z₀ (p * m) =
          boxModel X z₀ (p * m) *
            (∑ d ∈ (selbergSupport D_s).filter (fun d => d ∣ m), selbergLam D_s d) ^ 2 := by
        intro m hm
        rcases mem_roughSet_iff.mp hm with ⟨_, hno_small⟩
        have hfilt : (selbergSupport D_s).filter (fun d => d ∣ m) = {1} := by
          ext d; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hdS, hdm⟩
            have hd_m := mem_selbergSupport_iff.mp hdS
            by_contra hd_ne1
            have hq_pr : Nat.Prime d.minFac := Nat.minFac_prime (by omega)
            have hq_dvd : d.minFac ∣ d := Nat.minFac_dvd d
            have hq_le : d.minFac ≤ d := Nat.le_of_dvd (by omega) hq_dvd
            exact hno_small d.minFac hq_pr (by omega) (dvd_trans hq_dvd hdm)
          · rintro rfl; exact ⟨one_mem_selbergSupport hDs_pos, one_dvd m⟩
        rw [hfilt, Finset.sum_singleton, selbergLam_one hDs_pos, one_pow, mul_one]
      set Np := (Finset.Icc 2 X).filter (fun n => p ∣ n)
      have h1 : (∑ m ∈ roughSet (X / p) p, boxModel X z₀ (p * m)) ≤
          ∑ n ∈ Np, boxModel X z₀ n *
            (∑ d ∈ (selbergSupport D_s).filter (fun d => d ∣ n / p), selbergLam D_s d) ^ 2 := by
        rw [Finset.sum_congr rfl hrough_sq]
        have hinj : Set.InjOn (fun m => p * m) (↑(roughSet (X / p) p) : Set ℕ) :=
          fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp_pr.pos h
        have hsub : (roughSet (X / p) p).image (fun m => p * m) ⊆ Np := by
          intro n hn
          rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
          rcases mem_roughSet_iff.mp hm with ⟨hmI, _⟩
          rcases Finset.mem_Icc.mp hmI with ⟨hm1, hmXp⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨by nlinarith [hp_pr.two_le], (Nat.mul_le_mul_left p hmXp).trans (Nat.mul_div_le X p)⟩,
            dvd_mul_right p m⟩
        have himg : (∑ m ∈ roughSet (X / p) p, boxModel X z₀ (p * m) *
              (∑ d ∈ (selbergSupport D_s).filter (fun d => d ∣ m), selbergLam D_s d) ^ 2) =
            ∑ n ∈ (roughSet (X / p) p).image (fun m => p * m), boxModel X z₀ n *
              (∑ d ∈ (selbergSupport D_s).filter (fun d => d ∣ n / p), selbergLam D_s d) ^ 2 := by
          rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
          apply Finset.sum_congr rfl; intro m _
          rw [Nat.mul_div_cancel_left m hp_pr.pos]
        rw [himg]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun n _ _ => mul_nonneg (boxModel_nonneg X z₀ n) (sq_nonneg _))
      have h2 : (∑ n ∈ Np, boxModel X z₀ n *
            (∑ d ∈ (selbergSupport D_s).filter (fun d => d ∣ n / p), selbergLam D_s d) ^ 2) =
          ∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
            selbergLam D_s d₁ * selbergLam D_s d₂ *
              (∑ n ∈ (Finset.Icc 2 X).filter (fun n => p * Nat.lcm d₁ d₂ ∣ n), boxModel X z₀ n) := by
        have hexp : ∀ n ∈ Np, boxModel X z₀ n *
              (∑ d ∈ (selbergSupport D_s).filter (fun d => d ∣ n / p), selbergLam D_s d) ^ 2 =
            ∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
              if p * Nat.lcm d₁ d₂ ∣ n then
                selbergLam D_s d₁ * selbergLam D_s d₂ * boxModel X z₀ n
              else 0 := by
          intro n hn
          have hpn : p ∣ n := (Finset.mem_filter.mp hn).2
          rw [Finset.sum_filter, sq, Finset.sum_mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro d₁ _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro d₂ _
          have hiff : d₁ ∣ n / p ∧ d₂ ∣ n / p ↔ p * Nat.lcm d₁ d₂ ∣ n := by
            rw [← Nat.lcm_dvd_iff]
            constructor
            · rintro ⟨q, hq⟩; refine ⟨q, ?_⟩
              calc n = p * (n / p) := (Nat.mul_div_cancel' hpn).symm
                _ = p * (Nat.lcm d₁ d₂ * q) := by rw [hq]
                _ = p * Nat.lcm d₁ d₂ * q := by ring
            · rintro ⟨q, hq⟩; refine ⟨q, ?_⟩
              exact Nat.eq_of_mul_eq_mul_left hp_pr.pos (by rw [Nat.mul_div_cancel' hpn, hq]; ring)
          by_cases h1 : d₁ ∣ n / p
          · by_cases h2 : d₂ ∣ n / p
            · simp only [h1, h2, hiff.mp ⟨h1, h2⟩, ↓reduceIte]; ring
            · have hneg : ¬ (p * Nat.lcm d₁ d₂ ∣ n) := fun h => h2 (hiff.mpr h).2
              simp only [h1, h2, hneg, ↓reduceIte, mul_zero]
          · have hneg : ¬ (p * Nat.lcm d₁ d₂ ∣ n) := fun h => h1 (hiff.mpr h).1
            simp only [h1, hneg, ↓reduceIte, zero_mul, mul_zero]
        rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro d₁ _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro d₂ _
        rw [← Finset.sum_filter, ← Finset.mul_sum]
        congr 1; apply Finset.sum_congr _ (fun _ _ => rfl)
        ext n; simp only [Np, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hn, _⟩, h⟩; exact ⟨hn, h⟩
        · rintro ⟨hn, h⟩; exact ⟨⟨hn, dvd_trans (dvd_mul_right p _) h⟩, h⟩
      exact h1.trans (le_of_eq h2)
    have hsplit_p : ∀ p ∈ P_strip,
        (∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
          selbergLam D_s d₁ * selbergLam D_s d₂ *
            (∑ n ∈ (Finset.Icc 2 X).filter (fun n => p * Nat.lcm d₁ d₂ ∣ n), boxModel X z₀ n)) ≤
        ((rho p : ℝ) / (p : ℝ)) * M_raw * (1 / selbergSumG D_s) +
        ∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s, E (p * Nat.lcm d₁ d₂) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpI, hp_pr⟩
      rcases Finset.mem_Icc.mp hpI with ⟨hpA, _⟩
      have hpt : ∀ d₁ ∈ selbergSupport D_s, ∀ d₂ ∈ selbergSupport D_s,
          selbergLam D_s d₁ * selbergLam D_s d₂ *
            (∑ n ∈ (Finset.Icc 2 X).filter (fun n => p * Nat.lcm d₁ d₂ ∣ n), boxModel X z₀ n) ≤
          selbergLam D_s d₁ * selbergLam D_s d₂ *
            (((rho p : ℝ) / (p : ℝ)) * M_raw * selbergH (Nat.lcm d₁ d₂)) +
          E (p * Nat.lcm d₁ d₂) := by
        intro d₁ hd₁ d₂ hd₂
        have hd1_m := mem_selbergSupport_iff.mp hd₁
        have hd2_m := mem_selbergSupport_iff.mp hd₂
        set e := Nat.lcm d₁ d₂
        have hcop_pe : Nat.Coprime p e := by
          have hp1 : Nat.Coprime p d₁ := hp_pr.coprime_iff_not_dvd.mpr (fun hdvd => by
            have := Nat.le_of_dvd (by omega) hdvd; omega)
          have hp2 : Nat.Coprime p d₂ := hp_pr.coprime_iff_not_dvd.mpr (fun hdvd => by
            have := Nat.le_of_dvd (by omega) hdvd; omega)
          exact (hp1.mul_right hp2).coprime_dvd_right (Nat.lcm_dvd_mul d₁ d₂)
        have hrho_pe : (rho (p * e) : ℝ) / ((p * e : ℕ) : ℝ) =
            ((rho p : ℝ) / (p : ℝ)) * selbergH e := by
          unfold selbergH; rw [rho_mul_of_coprime hcop_pe, Nat.cast_mul, Nat.cast_mul]; ring
        have hlam_abs : |selbergLam D_s d₁ * selbergLam D_s d₂| ≤ 1 := by
          rw [abs_mul]
          have h1 := abs_selbergLam_le_one hDs_pos hd₁
          have h2 := abs_selbergLam_le_one hDs_pos hd₂
          nlinarith [abs_nonneg (selbergLam D_s d₁), abs_nonneg (selbergLam D_s d₂)]
        set lam := selbergLam D_s d₁ * selbergLam D_s d₂
        have h1 : lam * ((∑ n ∈ (Finset.Icc 2 X).filter (fun n => p * e ∣ n), boxModel X z₀ n) -
              ((rho (p * e) : ℝ) / ((p * e : ℕ) : ℝ)) * M_raw) ≤ E (p * e) := by
          calc _ ≤ |lam * ((∑ n ∈ (Finset.Icc 2 X).filter (fun n => p * e ∣ n), boxModel X z₀ n) -
                    ((rho (p * e) : ℝ) / ((p * e : ℕ) : ℝ)) * M_raw)| := le_abs_self _
            _ = |lam| * E (p * e) := abs_mul _ _
            _ ≤ 1 * E (p * e) := mul_le_mul_of_nonneg_right hlam_abs (abs_nonneg _)
            _ = E (p * e) := one_mul _
        rw [hrho_pe] at h1; linarith
      have hsum := Finset.sum_le_sum (fun d₁ hd₁ => Finset.sum_le_sum (fun d₂ hd₂ => hpt d₁ hd₁ d₂ hd₂))
      simp_rw [Finset.sum_add_distrib] at hsum
      have hmain_eq : (∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
            selbergLam D_s d₁ * selbergLam D_s d₂ *
              (((rho p : ℝ) / (p : ℝ)) * M_raw * selbergH (Nat.lcm d₁ d₂))) =
          ((rho p : ℝ) / (p : ℝ)) * M_raw * (1 / selbergSumG D_s) := by
        have hfac : (∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
              selbergLam D_s d₁ * selbergLam D_s d₂ *
                (((rho p : ℝ) / (p : ℝ)) * M_raw * selbergH (Nat.lcm d₁ d₂))) =
            (((rho p : ℝ) / (p : ℝ)) * M_raw) *
            (∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
              selbergLam D_s d₁ * selbergLam D_s d₂ * selbergH (Nat.lcm d₁ d₂)) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d₁ _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d₂ _; ring
        rw [hfac, selberg_quadratic_form_eq_inv hDs_pos]
      rw [hmain_eq] at hsum; exact hsum
    have htot := (Finset.sum_le_sum hper_p).trans (Finset.sum_le_sum hsplit_p)
    rw [Finset.sum_add_distrib] at htot
    have h1 : (∑ p ∈ P_strip, ((rho p : ℝ) / (p : ℝ)) * M_raw * (1 / selbergSumG D_s)) =
        (∑ p ∈ P_strip, ((rho p : ℝ) / (p : ℝ))) * M_raw * (1 / selbergSumG D_s) := by
      rw [Finset.sum_mul, Finset.sum_mul]
    have h2 : (∑ p ∈ P_strip, ∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
          E (p * Nat.lcm d₁ d₂)) =
        ∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
          ∑ p ∈ P_strip, E (p * Nat.lcm d₁ d₂) := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro d₁ _; exact Finset.sum_comm
    rw [h1, h2] at htot; exact htot
  have hstrip_sum : (∑ p ∈ P_strip, ((rho p : ℝ) / (p : ℝ))) ≤ 192 * δ := by
    have hsr := strip_rho_div_p_le hA_ge4 hAB
    have hlogA_ge : (1 : ℝ) / 4 * Real.log (X : ℝ) ≤ Real.log (A : ℝ) := by
      have hge : (X : ℝ) ^ ((1 : ℝ) / 4) ≤ (A : ℝ) := by linarith
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hX_pos _) hge
      rw [Real.log_rpow hX_pos] at h1; linarith
    have hlogA_pos : 0 < Real.log (A : ℝ) := by linarith
    have hlogB_le : Real.log (B : ℝ) ≤ (1 : ℝ) / 2 * Real.log (X : ℝ) := by
      have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < B)) hB_le
      rw [Real.log_rpow hX_pos] at h1; linarith
    have hlogA_lo2 : ((1 : ℝ) / 2 - δ) * Real.log (X : ℝ) - 1 / ((X : ℝ) ^ ((1 : ℝ) / 2 - δ) - 1) ≤
        Real.log (A : ℝ) := by
      have hx_pos : 0 < (X : ℝ) ^ ((1 : ℝ) / 2 - δ) - 1 := by linarith
      have h1 := Real.log_le_log hx_pos hA_gt.le
      have h2 : Real.log ((X : ℝ) ^ ((1 : ℝ) / 2 - δ)) - Real.log ((X : ℝ) ^ ((1 : ℝ) / 2 - δ) - 1) ≤
          1 / ((X : ℝ) ^ ((1 : ℝ) / 2 - δ) - 1) := by
        rw [← Real.log_div (Real.rpow_pos_of_pos hX_pos _).ne' hx_pos.ne']
        have h3 := Real.log_le_sub_one_of_pos (div_pos (Real.rpow_pos_of_pos hX_pos ((1 : ℝ) / 2 - δ)) hx_pos)
        have h4 : (X : ℝ) ^ ((1 : ℝ) / 2 - δ) / ((X : ℝ) ^ ((1 : ℝ) / 2 - δ) - 1) - 1 =
            1 / ((X : ℝ) ^ ((1 : ℝ) / 2 - δ) - 1) := by rw [div_sub_one hx_pos.ne']; ring
        linarith
      rw [Real.log_rpow hX_pos] at h2; linarith
    have hinvA_le : 1 / (A : ℝ) ≤ δ * Real.log (X : ℝ) := by
      have h1 : 1 / (A : ℝ) ≤ 1 / ((X : ℝ) ^ ((1 : ℝ) / 2 - δ) - 1) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) hA_gt.le
      linarith
    have h12_div : 12 / Real.log (A : ℝ) ≤ 48 / Real.log (X : ℝ) := by
      rw [div_le_div_iff₀ hlogA_pos hlogX_pos]; linarith
    have h12_delta : 12 / Real.log (A : ℝ) ≤ 48 * δ := by
      calc 12 / Real.log (A : ℝ) ≤ 48 / Real.log (X : ℝ) := h12_div
        _ = 48 * (1 / Real.log (X : ℝ)) := by ring
        _ ≤ 48 * δ := mul_le_mul_of_nonneg_left hinvLog (by norm_num)
    have hbr : 1 / (A : ℝ) + Real.log (B : ℝ) - Real.log (A : ℝ) ≤ 3 * δ * Real.log (X : ℝ) := by linarith
    have hbr_nn : 0 ≤ 1 / (A : ℝ) + Real.log (B : ℝ) - Real.log (A : ℝ) := by
      have : Real.log (A : ℝ) ≤ Real.log (B : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < A)) (by exact_mod_cast hAB)
      have : (0 : ℝ) ≤ 1 / (A : ℝ) := by positivity
      linarith
    have hterm2 : (12 / Real.log (A : ℝ)) * (1 / (A : ℝ) + Real.log (B : ℝ) - Real.log (A : ℝ)) ≤
        144 * δ := by
      calc _ ≤ (48 / Real.log (X : ℝ)) * (3 * δ * Real.log (X : ℝ)) :=
            mul_le_mul h12_div hbr hbr_nn (by positivity)
        _ = 144 * δ := by field_simp [hlogX_pos.ne']; ring
    linarith
  have hMain : (∑ p ∈ P_strip, ((rho p : ℝ) / (p : ℝ))) * M_raw * (1 / selbergSumG D_s) ≤
      49920000 * δ * (M_raw / Real.log (X : ℝ)) := by
    have hG_ge : Real.log (X : ℝ) / 260000 ≤ selbergSumG D_s := by
      have hDs_ge_pow : (X : ℝ) ^ ((1 : ℝ) / 2000) ≤ (D_s : ℝ) := by
        have hfl := (Nat.sub_one_lt_floor ((X : ℝ) ^ ((1 : ℝ) / 1000))).le
        dsimp only [D_s]; linarith
      have hlogDs : Real.log (X : ℝ) / 2000 ≤ Real.log (D_s : ℝ) := by
        have := Real.log_le_log (Real.rpow_pos_of_pos hX_pos _) hDs_ge_pow
        rw [Real.log_rpow hX_pos] at this; linarith
      linarith [selbergSumG_lower hDs_ge]
    have hG_pos : 0 < selbergSumG D_s := by linarith
    have hinvG : 1 / selbergSumG D_s ≤ 260000 / Real.log (X : ℝ) := by
      rw [div_le_div_iff₀ hG_pos hlogX_pos]; linarith
    calc _ ≤ (192 * δ) * M_raw * (260000 / Real.log (X : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hstrip_sum hM_raw_nn) hinvG
            (div_nonneg zero_le_one hG_pos.le) (by positivity)
      _ = 49920000 * δ * (M_raw / Real.log (X : ℝ)) := by ring
  have hErr : (∑ d₁ ∈ selbergSupport D_s, ∑ d₂ ∈ selbergSupport D_s,
        ∑ p ∈ P_strip, E (p * Nat.lcm d₁ d₂)) ≤ δ * (M_raw / Real.log (X : ℝ)) := by
    have hDext_pos : 1 ≤ D_ext := by
      calc 1 ≤ 4 * 256 ^ 2 := by norm_num
        _ ≤ B * D_s ^ 2 := Nat.mul_le_mul (hA_ge4.trans hAB) (Nat.pow_le_pow_left hDs_ge 2)
        _ ≤ D_ext := hBDs2_le_Dext
    have hDext_le_74 : D_ext ≤ Nat.floor ((X : ℝ) ^ ((74 : ℝ) / 100)) :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX_gt1.le (by norm_num))
    have hTI_raw : (∑ q ∈ oddSqfModuli D_ext, E q) ≤ (X : ℝ) ^ (-(1 : ℝ) / 100) * M_raw :=
      htypeI_pow X hX_ge_pow z₀ D_ext hDext_pos hDext_le_74
    have hper_d1d2 : ∀ d₁ ∈ selbergSupport D_s, ∀ d₂ ∈ selbergSupport D_s,
        (∑ p ∈ P_strip, E (p * Nat.lcm d₁ d₂)) ≤ (X : ℝ) ^ (-(1 : ℝ) / 100) * M_raw := by
      intro d₁ hd₁ d₂ hd₂
      have hd1_m := mem_selbergSupport_iff.mp hd₁
      have hd2_m := mem_selbergSupport_iff.mp hd₂
      set e := Nat.lcm d₁ d₂
      have he_pos : 1 ≤ e := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
      have he_le : e ≤ D_s ^ 2 := by
        have : e ≤ d₁ * d₂ := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) (Nat.lcm_dvd_mul d₁ d₂)
        nlinarith [hd1_m.2.1, hd2_m.2.1]
      have he_odd : Odd e := by
        have hodd_mul : Odd (d₁ * d₂) := hd1_m.2.2.1.mul hd2_m.2.2.1
        rcases Nat.even_or_odd e with ⟨r, hr⟩ | ho
        · exfalso
          have h2m : 2 ∣ d₁ * d₂ := dvd_trans ⟨r, by omega⟩ (Nat.lcm_dvd_mul d₁ d₂)
          rcases hodd_mul with ⟨t, ht⟩; rcases h2m with ⟨c, hc⟩; omega
        · exact ho
      have he_sqf : Squarefree e := by
        set g := Nat.gcd d₁ d₂
        have hg_dvd2 : g ∣ d₂ := Nat.gcd_dvd_right d₁ d₂
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d₂ (by omega)
        have hmul_e : d₁ * (d₂ / g) = e := by
          have hgl := Nat.gcd_mul_lcm d₁ d₂
          exact Nat.eq_of_mul_eq_mul_left hg_pos (by
            calc g * (d₁ * (d₂ / g)) = d₁ * (g * (d₂ / g)) := by ring
              _ = d₁ * d₂ := by rw [Nat.mul_div_cancel' hg_dvd2]
              _ = g * e := hgl.symm)
        have hcop_dq : Nat.Coprime d₁ (d₂ / g) := by
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hne
          set r := (Nat.gcd d₁ (d₂ / g)).minFac
          have hr_pr : Nat.Prime r := Nat.minFac_prime hne
          have hr_g : r ∣ Nat.gcd d₁ (d₂ / g) := Nat.minFac_dvd _
          have hr_d1 : r ∣ d₁ := dvd_trans hr_g (Nat.gcd_dvd_left _ _)
          have hr_d2g : r ∣ d₂ / g := dvd_trans hr_g (Nat.gcd_dvd_right _ _)
          have hr_d2 : r ∣ d₂ := dvd_trans hr_d2g (Nat.div_dvd_of_dvd hg_dvd2)
          have hr2_d2 : r * r ∣ d₂ := by
            rw [← Nat.mul_div_cancel' hg_dvd2]
            exact mul_dvd_mul (Nat.dvd_gcd hr_d1 hr_d2) hr_d2g
          exact Nat.squarefree_iff_prime_squarefree.mp hd2_m.2.2.2.1 r hr_pr hr2_d2
        rw [← hmul_e]
        exact (Nat.squarefree_mul hcop_dq).mpr
          ⟨hd1_m.2.2.2.1, hd2_m.2.2.2.1.squarefree_of_dvd (Nat.div_dvd_of_dvd hg_dvd2)⟩
      have hinj : Set.InjOn (fun p => p * e) (↑P_strip : Set ℕ) :=
        fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right he_pos h
      have hsub : P_strip.image (fun p => p * e) ⊆ oddSqfModuli D_ext := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        rcases Finset.mem_filter.mp hp with ⟨hpI, hp_pr⟩
        rcases Finset.mem_Icc.mp hpI with ⟨hpA, hpB⟩
        have hp_odd : Odd p := by
          rcases hp_pr.eq_two_or_odd with rfl | hmod2
          · omega
          · exact Nat.odd_iff.mpr hmod2
        have hcop_pe : Nat.Coprime p e :=
          hp_pr.coprime_iff_not_dvd.mpr (fun hdvd => by
            have := Nat.le_of_dvd he_pos hdvd; omega)
        simp only [oddSqfModuli, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨Nat.mul_pos hp_pr.pos he_pos, ?_⟩, hp_odd.mul he_odd,
          (Nat.squarefree_mul hcop_pe).mpr ⟨hp_pr.squarefree, he_sqf⟩⟩
        exact (Nat.mul_le_mul hpB he_le).trans hBDs2_le_Dext
      calc _ = ∑ q ∈ P_strip.image (fun p => p * e), E q :=
            (Finset.sum_image (fun x hx y hy h => hinj hx hy h)).symm
        _ ≤ ∑ q ∈ oddSqfModuli D_ext, E q :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
        _ ≤ _ := hTI_raw
    have hcard_S : ((selbergSupport D_s).card : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 1000) := by
      have hsub : selbergSupport D_s ⊆ Finset.Icc 1 D_s := fun d hd =>
        Finset.mem_Icc.mpr ⟨(mem_selbergSupport_iff.mp hd).1, (mem_selbergSupport_iff.mp hd).2.1⟩
      have hle : (selbergSupport D_s).card ≤ D_s := by
        calc (selbergSupport D_s).card ≤ (Finset.Icc 1 D_s).card := Finset.card_le_card hsub
          _ = D_s := by rw [Nat.card_Icc]; omega
      exact (by exact_mod_cast hle : ((selbergSupport D_s).card : ℝ) ≤ (D_s : ℝ)).trans hDs_le
    have hpow_le : (X : ℝ) ^ (-(8 : ℝ) / 1000) ≤ δ / Real.log (X : ℝ) := by
      rw [show (-(8 : ℝ) / 1000) = -((8 : ℝ) / 1000) by ring, Real.rpow_neg hX_pos.le,
        inv_eq_one_div, div_le_div_iff₀ (by positivity) hlogX_pos]
      rw [div_le_iff₀ hδ_pos] at hlog_dom
      linarith
    calc _ ≤ ∑ _d₁ ∈ selbergSupport D_s, ∑ _d₂ ∈ selbergSupport D_s,
            (X : ℝ) ^ (-(1 : ℝ) / 100) * M_raw :=
          Finset.sum_le_sum (fun d₁ hd₁ => Finset.sum_le_sum (fun d₂ hd₂ => hper_d1d2 d₁ hd₁ d₂ hd₂))
      _ = (((selbergSupport D_s).card : ℝ) * ((selbergSupport D_s).card : ℝ) *
            (X : ℝ) ^ (-(1 : ℝ) / 100)) * M_raw := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ((X : ℝ) ^ ((1 : ℝ) / 1000) * (X : ℝ) ^ ((1 : ℝ) / 1000) *
            (X : ℝ) ^ (-(1 : ℝ) / 100)) * M_raw :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul hcard_S hcard_S (Nat.cast_nonneg _) (by positivity)) (by positivity))
            hM_raw_nn
      _ = (X : ℝ) ^ (-(8 : ℝ) / 1000) * M_raw := by
          rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]; congr 2; norm_num
      _ ≤ (δ / Real.log (X : ℝ)) * M_raw := mul_le_mul_of_nonneg_right hpow_le hM_raw_nn
      _ = δ * (M_raw / Real.log (X : ℝ)) := by ring
  have hnn : 0 ≤ δ * (M_raw / Real.log (X : ℝ)) := by positivity
  linarith

end BoxModelStripBound

section BoxModelTerm4B

set_option maxHeartbeats 600000 in
/-- Part 4B upper bound on `boxModel X z₀` for `0 < δ ≤ 1 / 10000`, uniform in `z₀`:
`T4B(boxModel X z₀) ≤ (20 / 1000) * sieveProd (Nat.sqrt X + 1) * boxRoughMainTerm X z₀`. -/
theorem boxModel_term4B_upper_bound (δ : ℝ) (hδ : 0 < δ) (hδ_le : δ ≤ (1 : ℝ) / 10000) :
    ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → ∀ z₀ : ℕ,
      let z₁ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 100))
      let z₂ := Nat.floor ((X : ℝ) ^ ((2505 : ℝ) / 10000))
      let z_strip := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2 - δ))
      (∑ p ∈ (Finset.Icc z₁ (z₂ - 1)).filter Nat.Prime,
        ∑ q ∈ ((Finset.Icc (max 2 (min p (z₂ / p))) (p - 1)).filter Nat.Prime).filter
            (fun q => z_strip < p * q),
          ∑ m ∈ roughSet ((X / p) / q) q, boxModel X z₀ (p * (q * m))) ≤
      ((20 : ℝ) / 1000) * sieveProd (Nat.sqrt X + 1) * boxRoughMainTerm X z₀ := by
  rcases rosser_err_between_bounds with ⟨y₀, hy₀_big, hrosser_all⟩
  rcases sieveProd_ratio_bounds with ⟨C_r, hCr_pos, hratio_all⟩
  rcases sieveProd_global_bounds with ⟨c₁, _, hc₁_pos, _, hsieve_glob⟩
  rcases sum_rho_div_p_asymptotic with ⟨C_m, hCm_pos, hmert⟩
  rcases eventually_rpow_three_quarters_lt_boxP1_pow4 with ⟨X₁, hX₁, hpow4_gt⟩
  rcases boxModel_typeI_power_bound with ⟨X₂, hX₂, htypeI_pow⟩
  set K_const : ℝ := max 16 (max (4 * ((oddPrimesList y₀).prod : ℝ))
    (max ((y₀ : ℝ) + 16) (max (1001 * C_r + 1) (100000 * C_m + 1))))
  rcases eventually_mul_log_add_one_pow_le_rpow K_const 0
      (by norm_num : (0 : ℝ) < (1 : ℝ) / 100000) with ⟨X₃, hX₃, hK_ev⟩
  have hev_sieve : ∀ᶠ x : ℝ in Filter.atTop,
      (2000 : ℝ) * Real.log x / c₁ ≤ x ^ ((1 : ℝ) / 100) := by
    have ht := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)
    have hbd := ht.bound (show (0 : ℝ) < c₁ / 2000 by positivity)
    filter_upwards [hbd, Filter.eventually_gt_atTop (1 : ℝ)] with x hx hx1
    rw [Real.norm_of_nonneg (Real.log_nonneg hx1.le),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
    rw [div_le_iff₀ hc₁_pos]; linarith
  rcases Filter.eventually_atTop.mp hev_sieve with ⟨X_r, hXr⟩
  refine ⟨max X₁ (max X₂ (max X₃ (Nat.ceil X_r + 1))), le_trans hX₁ (le_max_left _ _), fun X hX z₀ => ?_⟩
  have hX_ge1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX_ge2 : X₂ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX_ge3 : X₃ ≤ X :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hX
  have hX_ge4 : X_r ≤ (X : ℝ) := (Nat.le_ceil X_r).trans (by
    have h4 : Nat.ceil X_r + 1 ≤ X :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hX
    exact_mod_cast (by omega : Nat.ceil X_r ≤ X))
  have hX100 : 100000 ≤ X := le_trans hX₁ hX_ge1
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1_r : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlog_ge10 : 10 ≤ Real.log (X : ℝ) := log_X_ge_ten hX100
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith only [hlog_ge10]
  have hK : K_const ≤ (X : ℝ) ^ ((1 : ℝ) / 100000) := by simpa using hK_ev X hX_ge3
  dsimp only
  set z₁ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 100))
  set z₂ := Nat.floor ((X : ℝ) ^ ((2505 : ℝ) / 10000))
  set z_strip := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2 - δ))
  set p_lo := Nat.floor ((X : ℝ) ^ ((24994 : ℝ) / 100000))
  set z_s := Nat.floor ((X : ℝ) ^ ((24 : ℝ) / 100))
  set D_B := Nat.floor ((X : ℝ) ^ ((4996 : ℝ) / 10000))
  set P₀ := (oddPrimesList y₀).prod
  set f_B := boxModel X z₀
  set M_B := boxRoughMainTerm X z₀
  have hM_nn : 0 ≤ M_B := boxRoughMainTerm_nonneg X z₀
  rcases term4B_scale_bounds hX100 hy₀_big hδ hδ_le hCr_pos hCm_pos hK with
    ⟨hy₀_zs, hzs_plo, hzs_sqrt, hp_sq, hz₂_zs, hexp_Cr, htail_Cm, hplo_rpow, hsqrt_rpow, hper_p_D⟩
  have hzs_ge5 : 5 ≤ z_s := by omega
  have hstep1 := term4B_le_sum_siftSet (X := X) (z₁ := z₁) (z₂ := z₂) (z_strip := z_strip)
    (p_lo := p_lo) (z_s := z_s) (f := f_B) (by omega) hp_sq hz₂_zs (boxModel_nonneg X z₀)
  set P_4B := (Finset.Icc p_lo (z₂ - 1)).filter Nat.Prime
  have hper_p : ∀ p ∈ P_4B,
      (∑ m ∈ siftSet (X / p) z_s, f_B (p * m)) ≤
      ((846 : ℝ) / 100) * ((rho p : ℝ) / (p : ℝ)) *
        sieveProd (Nat.sqrt X + 1) * M_B +
      shiftedTypeIErr X p (D_B / p) f_B M_B := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpIcc, hpp⟩
    rcases Finset.mem_Icc.mp hpIcc with ⟨hp_lo_le, hp_hi⟩
    have hp3 : 3 ≤ p := by omega
    have hzs_le_p : z_s ≤ p := le_trans hzs_plo hp_lo_le
    rcases hper_p_D p hp_lo_le hp_hi with ⟨hP₀_Dp, hzs_D', hD'_cub, hD'_rpow⟩
    have hfp0 : f_B p = 0 := by
      have hp_le_fl : p ≤ Nat.floor ((X : ℝ) ^ ((3 : ℝ) / 4)) := by
        have hp_le_z₂ : p ≤ z₂ := by omega
        exact le_trans hp_le_z₂
          (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX_ge1_r (by norm_num)))
      exact boxModel_eq_zero_of_lt_boxP1_pow4 (lt_of_le_of_lt hp_le_fl (hpow4_gt X hX_ge1))
    have hsh := (two_stage_rosser_shifted_bounds (X := X) (p := p) (y₀ := y₀) (z' := z_s)
      (D_p := D_B / p) hpp hp3 (by omega) hy₀_zs hzs_le_p hP₀_Dp f_B
      (boxModel_nonneg X z₀) (fun _ hn => boxModel_eq_zero_of_even hn) hfp0 M_B).2
    set D' := (D_B / p) / P₀
    have hD'1 : 1 ≤ D' := by omega
    have hrosser := (hrosser_all z_s hy₀_zs D' hD'1).1 (by omega)
    have hratio := (hratio_all z_s (Nat.sqrt X + 1) hzs_ge5 hzs_sqrt).2
    have hrm := rosser_mertens_factor_le (X := X) (y₀ := y₀) (z_s := z_s) (D' := D')
      (by omega) hzs_ge5 hy₀_zs hzs_sqrt hzs_D' hD'_cub hrosser hratio
    have hlog_D'_lo : ((2490 : ℝ) / 10000) * Real.log (X : ℝ) ≤ Real.log (D' : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hD'_rpow
      rwa [Real.log_rpow hX_pos] at h1
    have hlog_sqrt_hi : Real.log ((Nat.sqrt X + 1 : ℕ) : ℝ) ≤ ((5005 : ℝ) / 10000) * Real.log (X : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hsqrt_rpow
      rwa [Real.log_rpow hX_pos] at h1
    have hlog_ratio_le :
        Real.log ((Nat.sqrt X + 1 : ℕ) : ℝ) / Real.log (D' : ℝ) ≤ (5005 : ℝ) / 2490 := by
      have hlogD_pos : 0 < Real.log (D' : ℝ) := by linarith only [hlog_D'_lo, hlog_pos]
      rw [div_le_div_iff₀ hlogD_pos (by norm_num)]
      have hm1 := mul_le_mul_of_nonneg_right hlog_sqrt_hi (by norm_num : (0 : ℝ) ≤ 2490)
      have hm2 := mul_le_mul_of_nonneg_left hlog_D'_lo (by norm_num : (0 : ℝ) ≤ 5005)
      linarith only [hm1, hm2]
    have hcoeff_846 :
        ((21 : ℝ) / 5) * Real.exp (C_r * (z_s : ℝ) ^ (-(7 : ℝ) / 32)) *
          (Real.log ((Nat.sqrt X + 1 : ℕ) : ℝ) / Real.log (D' : ℝ)) ≤
        (846 : ℝ) / 100 := by
      have hlog_nn : 0 ≤ Real.log ((Nat.sqrt X + 1 : ℕ) : ℝ) / Real.log (D' : ℝ) :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Nat.sqrt X + 1)))
          (Real.log_nonneg (by exact_mod_cast hD'1))
      have hm1 := mul_le_mul hexp_Cr hlog_ratio_le hlog_nn (by norm_num)
      have hm2 := mul_le_mul_of_nonneg_left hm1 (by norm_num : (0 : ℝ) ≤ 21 / 5)
      rw [← mul_assoc] at hm2
      have hnum : ((21 : ℝ) / 5) * (((1001 : ℝ) / 1000) * ((5005 : ℝ) / 2490)) ≤ (846 : ℝ) / 100 := by
        norm_num
      exact le_trans hm2 hnum
    have hrm_846 :
        sieveProd y₀ * rosserSum true D' (oddPrimesListBetween y₀ z_s) ≤
        ((846 : ℝ) / 100) * sieveProd (Nat.sqrt X + 1) :=
      le_trans hrm (mul_le_mul_of_nonneg_right hcoeff_846 (sieveProd_pos _).le)
    have hmain_p := mul_le_mul_of_nonneg_left hrm_846
      (mul_nonneg hM_nn (by positivity) : 0 ≤ M_B * ((rho p : ℝ) / (p : ℝ)))
    have hassoc1 :
        M_B * ((rho p : ℝ) / (p : ℝ)) * sieveProd y₀ *
          rosserSum true D' (oddPrimesListBetween y₀ z_s) =
        (M_B * ((rho p : ℝ) / (p : ℝ))) *
          (sieveProd y₀ * rosserSum true D' (oddPrimesListBetween y₀ z_s)) := by ring
    have hassoc2 :
        (M_B * ((rho p : ℝ) / (p : ℝ))) *
          (((846 : ℝ) / 100) * sieveProd (Nat.sqrt X + 1)) =
        ((846 : ℝ) / 100) * ((rho p : ℝ) / (p : ℝ)) *
          sieveProd (Nat.sqrt X + 1) * M_B := by ring
    linarith only [hsh, hmain_p, hassoc1, hassoc2]
  have hsum_P4B :
      (∑ p ∈ P_4B, ∑ m ∈ siftSet (X / p) z_s, f_B (p * m)) ≤
      ((846 : ℝ) / 100) * (∑ p ∈ P_4B, (rho p : ℝ) / (p : ℝ)) *
        sieveProd (Nat.sqrt X + 1) * M_B +
      (∑ p ∈ P_4B, shiftedTypeIErr X p (D_B / p) f_B M_B) := by
    calc (∑ p ∈ P_4B, ∑ m ∈ siftSet (X / p) z_s, f_B (p * m))
        ≤ ∑ p ∈ P_4B,
            (((846 : ℝ) / 100) * ((rho p : ℝ) / (p : ℝ)) *
              sieveProd (Nat.sqrt X + 1) * M_B +
             shiftedTypeIErr X p (D_B / p) f_B M_B) := Finset.sum_le_sum hper_p
      _ = (∑ p ∈ P_4B, ((rho p : ℝ) / (p : ℝ)) *
            (((846 : ℝ) / 100) * sieveProd (Nat.sqrt X + 1) * M_B)) +
          (∑ p ∈ P_4B, shiftedTypeIErr X p (D_B / p) f_B M_B) := by
          rw [Finset.sum_add_distrib]
          congr 1; apply Finset.sum_congr rfl; intro p _; ring
      _ = _ := by rw [← Finset.sum_mul]; ring
  have hprime_sum_le : (∑ p ∈ P_4B, (rho p : ℝ) / (p : ℝ)) ≤ (23 : ℝ) / 10000 := by
    by_cases hplo_z₂ : p_lo ≤ z₂
    · have hplo5 : 5 ≤ p_lo := le_trans hzs_ge5 hzs_plo
      have hm := (abs_le.mp (hmert p_lo z₂ hplo5 hplo_z₂)).2
      have hlog_plo_lo : ((24993 : ℝ) / 100000) * Real.log (X : ℝ) ≤ Real.log (p_lo : ℝ) := by
        have h1 := Real.log_le_log (by positivity) hplo_rpow
        rwa [Real.log_rpow hX_pos] at h1
      have hlog_z₂_hi : Real.log (z₂ : ℝ) ≤ ((25050 : ℝ) / 100000) * Real.log (X : ℝ) := by
        have hz₂_pos : (0 : ℝ) < (z₂ : ℝ) := by exact_mod_cast (by omega : 0 < z₂)
        have h1 := Real.log_le_log hz₂_pos (Nat.floor_le (by positivity))
        rw [Real.log_rpow hX_pos] at h1; linarith only [h1]
      have hlog_plo_pos : 0 < Real.log (p_lo : ℝ) := by linarith only [hlog_plo_lo, hlog_pos]
      have hlog_z₂_pos : 0 < Real.log (z₂ : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < z₂))
      have hratio_log : Real.log (z₂ : ℝ) / Real.log (p_lo : ℝ) ≤ (25050 : ℝ) / 24993 := by
        rw [div_le_div_iff₀ hlog_plo_pos (by norm_num)]
        have hm1 := mul_le_mul_of_nonneg_right hlog_z₂_hi (by norm_num : (0 : ℝ) ≤ 24993)
        have hm2 := mul_le_mul_of_nonneg_left hlog_plo_lo (by norm_num : (0 : ℝ) ≤ 25050)
        linarith only [hm1, hm2]
      have hlog_log :
          Real.log (Real.log (z₂ : ℝ) / Real.log (p_lo : ℝ)) ≤ (229 : ℝ) / 100000 := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hlog_z₂_pos hlog_plo_pos)
        have hnum : (25050 : ℝ) / 24993 - 1 ≤ (229 : ℝ) / 100000 := by norm_num
        linarith only [h1, hratio_log, hnum]
      have hnum2 : (229 : ℝ) / 100000 + (1 : ℝ) / 100000 = (23 : ℝ) / 10000 := by norm_num
      have htail_Cm' : C_m * (p_lo : ℝ) ^ (-(7 : ℝ) / 32) ≤ (1 : ℝ) / 100000 := htail_Cm
      dsimp only [P_4B]; linarith only [hm, hlog_log, htail_Cm', hnum2]
    · have hempty : P_4B = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1 with ⟨h1, h2⟩; omega
      rw [hempty, Finset.sum_empty]; norm_num
  have hP4B_odd : ∀ p ∈ P_4B, Nat.Prime p ∧ 3 ≤ p := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hI, hpp⟩
    exact ⟨hpp, by have := (Finset.mem_Icc.mp hI).1; omega⟩
  have hDB_pos : 1 ≤ D_B := Nat.le_floor (Real.one_le_rpow hX_ge1_r (by norm_num))
  have hDB_le74 : D_B ≤ Nat.floor ((X : ℝ) ^ ((74 : ℝ) / 100)) :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX_ge1_r (by norm_num))
  have hsieve_lo : c₁ / Real.log (X : ℝ) ≤ sieveProd (Nat.sqrt X + 1) := by
    have hsq5 : 5 ≤ Nat.sqrt X + 1 := by
      have : 100 ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by omega); omega
    have hgl := (hsieve_glob (Nat.sqrt X + 1) hsq5).1
    have hsq_le_X : ((Nat.sqrt X + 1 : ℕ) : ℝ) ≤ (X : ℝ) := by
      have : Nat.sqrt X + 1 ≤ X := by
        have h1 : Nat.sqrt X ≤ X := Nat.sqrt_le_self X
        have h2 : Nat.sqrt X * Nat.sqrt X ≤ X := Nat.sqrt_le X
        nlinarith [show 100 ≤ Nat.sqrt X from Nat.le_sqrt.mpr (by omega)]
      exact_mod_cast this
    have hlog_sq_le : Real.log ((Nat.sqrt X + 1 : ℕ) : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by positivity) hsq_le_X
    have hlog_sq_pos : 0 < Real.log ((Nat.sqrt X + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < Nat.sqrt X + 1))
    exact (div_le_div_of_nonneg_left hc₁_pos.le hlog_sq_pos hlog_sq_le).trans hgl
  have hpow_le_sieve : (X : ℝ) ^ (-(1 : ℝ) / 100) ≤ ((5 : ℝ) / 10000) * sieveProd (Nat.sqrt X + 1) := by
    have h1 := hXr (X : ℝ) hX_ge4
    have h2 : (X : ℝ) ^ (-(1 : ℝ) / 100) ≤ ((5 : ℝ) / 10000) * (c₁ / Real.log (X : ℝ)) := by
      rw [show (-(1 : ℝ) / 100) = -((1 : ℝ) / 100) by ring, Real.rpow_neg hX_pos.le,
        inv_eq_one_div, show ((5 : ℝ) / 10000) * (c₁ / Real.log (X : ℝ)) =
          c₁ / (2000 * Real.log (X : ℝ)) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      rw [div_le_iff₀ hc₁_pos] at h1
      linarith
    exact h2.trans (mul_le_mul_of_nonneg_left hsieve_lo (by norm_num))
  have herr_sum :
      (∑ p ∈ P_4B, shiftedTypeIErr X p (D_B / p) f_B M_B) ≤
      ((5 : ℝ) / 10000) * sieveProd (Nat.sqrt X + 1) * M_B := by
    calc (∑ p ∈ P_4B, shiftedTypeIErr X p (D_B / p) f_B M_B)
        ≤ ∑ q ∈ oddSqfModuli D_B,
            |(∑ n ∈ (Finset.Icc 2 X).filter (fun n => q ∣ n), f_B n) -
              ((rho q : ℝ) / (q : ℝ)) * M_B| :=
          sum_shiftedTypeIErr_le_typeI P_4B hP4B_odd f_B M_B
      _ ≤ (X : ℝ) ^ (-(1 : ℝ) / 100) * M_B := htypeI_pow X hX_ge2 z₀ D_B hDB_pos hDB_le74
      _ ≤ (((5 : ℝ) / 10000) * sieveProd (Nat.sqrt X + 1)) * M_B :=
          mul_le_mul_of_nonneg_right hpow_le_sieve hM_nn
  have hmain_195 :
      ((846 : ℝ) / 100) * (∑ p ∈ P_4B, (rho p : ℝ) / (p : ℝ)) *
        sieveProd (Nat.sqrt X + 1) * M_B ≤
      ((195 : ℝ) / 10000) * sieveProd (Nat.sqrt X + 1) * M_B := by
    have hT_nn : 0 ≤ sieveProd (Nat.sqrt X + 1) * M_B :=
      mul_nonneg (sieveProd_pos _).le hM_nn
    have hc : ((846 : ℝ) / 100) * (∑ p ∈ P_4B, (rho p : ℝ) / (p : ℝ)) ≤ (195 : ℝ) / 10000 := by
      have hm := mul_le_mul_of_nonneg_left hprime_sum_le (by norm_num : (0 : ℝ) ≤ 846 / 100)
      have hnum : ((846 : ℝ) / 100) * ((23 : ℝ) / 10000) ≤ (195 : ℝ) / 10000 := by norm_num
      linarith only [hm, hnum]
    have hm2 := mul_le_mul_of_nonneg_right hc hT_nn
    have heq1 : ((846 : ℝ) / 100) * (∑ p ∈ P_4B, (rho p : ℝ) / (p : ℝ)) *
        (sieveProd (Nat.sqrt X + 1) * M_B) =
        ((846 : ℝ) / 100) * (∑ p ∈ P_4B, (rho p : ℝ) / (p : ℝ)) *
          sieveProd (Nat.sqrt X + 1) * M_B := by ring
    have heq2 : ((195 : ℝ) / 10000) * (sieveProd (Nat.sqrt X + 1) * M_B) =
        ((195 : ℝ) / 10000) * sieveProd (Nat.sqrt X + 1) * M_B := by ring
    linarith only [hm2, heq1, heq2]
  have htot_20 :
      ((195 : ℝ) / 10000) * sieveProd (Nat.sqrt X + 1) * M_B +
      ((5 : ℝ) / 10000) * sieveProd (Nat.sqrt X + 1) * M_B =
      ((20 : ℝ) / 1000) * sieveProd (Nat.sqrt X + 1) * M_B := by ring
  linarith only [hstep1, hsum_P4B, hmain_195, herr_sum, htot_20]

end BoxModelTerm4B

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
