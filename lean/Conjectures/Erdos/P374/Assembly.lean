import Conjectures.Erdos.P374.BadSets

/-!
CLEAN-ROOM PROOF COMPONENT FOR ERDOS PROBLEM 374 (MAIN ASSEMBLY PARAMETERIZED OVER RH AND GRH).

ATTRIBUTION (CC BY 4.0):
MATHEMATICAL FRAMEWORK ADAPTED FROM FEDIR YUDIN,
SQUARE PRODUCTS OF FACTORIALS AND A CONJECTURE OF ERDOS AND GRAHAM,
ARXIV:2610.01899V1 (SUBMITTED 1 OCT 2026),
LICENSED UNDER CREATIVE COMMONS ATTRIBUTION 4.0 INTERNATIONAL (CC BY 4.0),
HTTPS://CREATIVECOMMONS.ORG/LICENSES/BY/4.0/ .
-/

namespace Conjectures.Erdos.P374Aux

open Finset Real Filter
open scoped BigOperators Classical

private lemma mem_filter_any {α : Type*} {p : α → Prop} {d : DecidablePred p} {s : Finset α} {x : α}
    (hx : x ∈ s) (hp : p x) : x ∈ @Finset.filter α p d s :=
  (@Finset.mem_filter α p d s x).mpr ⟨hx, hp⟩

private lemma theta_half_nat (k : ℕ) :
    Chebyshev.theta ((k : ℝ) / 2) = Chebyshev.theta ((k / 2 : ℕ) : ℝ) := by
  rw [Chebyshev.theta, Chebyshev.theta, Nat.floor_natCast]
  congr 1; congr 1; congr 1
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · have : (2 : ℝ) * ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.mul_div_le k 2
    linarith only [this]
  · have : (k : ℝ) < 2 * (((k / 2 : ℕ) : ℝ) + 1) := by
      exact_mod_cast (show k < 2 * (k / 2 + 1) by omega)
    linarith only [this]

private lemma prime_free_length_lt_W {Cθ κ α : ℝ} {X_dy X_pi X_me Z₀ X n ℓ₁ : ℕ}
    (hCθ1 : 1 ≤ Cθ)
    (herr : ∀ x : ℝ, 2 ≤ x → |Chebyshev.theta x - x| ≤ Cθ * Real.sqrt x * (Real.log x) ^ 2)
    (hb : LargeXBounds Cθ κ α X_dy X_pi X_me Z₀ X)
    (hn_gt : (X : ℝ) / 10 < (n : ℝ)) (hn_le : n ≤ X)
    (hpf : ∀ q : ℕ, q.Prime → n - ℓ₁ < q → q ≤ n → False) :
    (ℓ₁ : ℝ) < 5 * Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by have := hb.hX20; positivity
  let W : ℝ := 5 * Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2
  have hW_lt_n2 : W ≤ (n : ℝ) / 2 := by
    have hss : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hXpos.le
    have hcl := hb.hC_log2
    rw [← Real.sqrt_eq_rpow] at hcl
    have h1 := (mul_le_mul_of_nonneg_left hcl.le (Real.sqrt_nonneg (X : ℝ))).trans_eq hss
    have heq : Real.sqrt (X : ℝ) * (200 * Cθ * (Real.log (X : ℝ)) ^ 2) = 40 * W := by
      dsimp only [W]; ring
    linarith only [h1, heq, hn_gt]
  by_contra hge
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) < (n : ℝ) := by linarith only [hn_gt, hb.hX20_big]
    exact_mod_cast this.le
  have hW_n : 5 * Cθ * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ W := by
    dsimp only [W]
    have hnr : (n : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hn_le
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    gcongr
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by linarith only [hn_gt, hb.hX20_big]
  obtain ⟨q, hqp, hqlo, hqhi⟩ :=
    exists_prime_in_short_interval (by linarith only [hCθ1]) herr hn4 hW_n hW_lt_n2
  have hq_nat_hi : q ≤ n := by exact_mod_cast hqhi
  have hq_nat_lo : n - ℓ₁ < q := by
    have h1 : (n : ℝ) - (ℓ₁ : ℝ) < (q : ℝ) := by linarith only [hqlo, not_lt.mp hge]
    by_cases hle : ℓ₁ ≤ n
    · have : ((n - ℓ₁ : ℕ) : ℝ) = (n : ℝ) - (ℓ₁ : ℝ) := Nat.cast_sub hle
      exact_mod_cast (this.symm ▸ h1)
    · have := hqp.pos; omega
  exact hpf q hqp hq_nat_lo hq_nat_hi

private lemma h2000_rpow_bound {Cθ κ α : ℝ} {X_dy X_pi X_me Z₀ X : ℕ}
    (hb : LargeXBounds Cθ κ α X_dy X_pi X_me Z₀ X) :
    2000 * Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 4 ≤ (X : ℝ) ^ (1 - α) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by have := hb.hX20; positivity
  have hsp : (X : ℝ) ^ (1 / 2 - α) * (X : ℝ) ^ (1 / 2 : ℝ) = (X : ℝ) ^ (1 - α) := by
    rw [← Real.rpow_add hXpos]; ring_nf
  have h1 := (mul_le_mul_of_nonneg_right hb.hC_log4.le
    (Real.rpow_nonneg hXpos.le (1 / 2 : ℝ))).trans_eq hsp
  rw [← Real.sqrt_eq_rpow] at h1
  linarith only [h1]

private lemma ell2_coarse_and_half {Cθ κ α : ℝ} {X_dy X_pi X_me Z₀ X m ℓ₁ ℓ₂ : ℕ}
    (hCθ1 : 1 ≤ Cθ) (hX_dy100 : 100 ≤ X_dy)
    (herr : ∀ x : ℝ, 2 ≤ x → |Chebyshev.theta x - x| ≤ Cθ * Real.sqrt x * (Real.log x) ^ 2)
    (hdy : ∀ y : ℝ, (X_dy : ℝ) ≤ y → y / 4 ≤ Chebyshev.theta y - Chebyshev.theta (y / 2))
    (hb : LargeXBounds Cθ κ α X_dy X_pi X_me Z₀ X)
    (hℓ₂m : ℓ₂ < m) (hmX : m ≤ X)
    (hℓ₁W : (ℓ₁ : ℝ) < 5 * Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2)
    (hth_B2 : ∀ y : ℕ, y ≤ ℓ₂ → y ≤ m - m / 2 →
      Chebyshev.theta (m : ℝ) - Chebyshev.theta ((m - y : ℕ) : ℝ) ≤
        (ℓ₁ : ℝ) * Real.log (X : ℝ)) :
    let Mthr : ℝ := max (2 * (X_dy : ℝ)) (20 * Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3)
    (Mthr < (m : ℝ) → ℓ₂ < m - m / 2) ∧ (ℓ₂ : ℝ) ≤ Mthr := by
  intro Mthr
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hb.hlog8]
  have hhalf_fn : Mthr < (m : ℝ) → ℓ₂ < m - m / 2 := by
    intro hmbig
    by_contra hge
    have hth := hth_B2 (m - m / 2) (by omega) le_rfl
    rw [show m - (m - m / 2) = m / 2 by omega] at hth
    have hdy_m := hdy (m : ℝ) (by
      have h1 : 2 * (X_dy : ℝ) ≤ Mthr := le_max_left _ _
      linarith only [h1, hmbig, Nat.cast_nonneg (α := ℝ) X_dy])
    rw [theta_half_nat] at hdy_m
    have h20 : 4 * (ℓ₁ : ℝ) * Real.log (X : ℝ) <
        20 * Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 := by
      have hmul := mul_lt_mul_of_pos_right hℓ₁W (show 0 < 4 * Real.log (X : ℝ) by positivity)
      linarith only [hmul]
    have hmr : 20 * Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 ≤ Mthr := le_max_right _ _
    linarith only [hth, hdy_m, h20, hmr, hmbig]
  refine ⟨hhalf_fn, ?_⟩
  by_cases hmbig : (m : ℝ) ≤ Mthr
  · exact (Nat.cast_le.mpr hℓ₂m.le).trans hmbig
  · have hgt : Mthr < (m : ℝ) := lt_of_not_ge hmbig
    have hhalf := hhalf_fn hgt
    have hth := hth_B2 ℓ₂ le_rfl hhalf.le
    have hml : 2 * (X_dy : ℝ) ≤ Mthr := le_max_left _ _
    have hdy100r : (100 : ℝ) ≤ (X_dy : ℝ) := by exact_mod_cast hX_dy100
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by linarith only [hml, hgt, hdy100r]
    have hml2 : (2 : ℝ) ≤ ((m - ℓ₂ : ℕ) : ℝ) := by
      have h1 : ((m / 2 : ℕ) : ℝ) + 1 ≤ ((m - ℓ₂ : ℕ) : ℝ) := by exact_mod_cast (show m / 2 < m - ℓ₂ by omega)
      have h2 : (m : ℝ) < 2 * (((m / 2 : ℕ) : ℝ) + 1) := by
        exact_mod_cast (show m < 2 * (m / 2 + 1) by omega)
      linarith only [h1, h2, hml, hgt, hdy100r]
    have hm_le_X : (m : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hmX
    have hsub_r : ((m - ℓ₂ : ℕ) : ℝ) = (m : ℝ) - (ℓ₂ : ℝ) := Nat.cast_sub hℓ₂m.le
    have he1 := (abs_le.mp (herr (m : ℝ) hm2)).1
    have he2 := (abs_le.mp (herr ((m - ℓ₂ : ℕ) : ℝ) hml2)).2
    have herr_mono : ∀ t : ℝ, 2 ≤ t → t ≤ (X : ℝ) →
        Cθ * Real.sqrt t * (Real.log t) ^ 2 ≤
          Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := fun t ht2 htX => by
      have : 0 ≤ Real.log t := Real.log_nonneg (by linarith only [ht2])
      have hC0 : 0 ≤ Cθ := by linarith only [hCθ1]
      gcongr
    have hle1 := herr_mono (m : ℝ) hm2 hm_le_X
    have hle2 := herr_mono ((m - ℓ₂ : ℕ) : ℝ) hml2
      (by linarith only [hsub_r, hm_le_X, Nat.cast_nonneg (α := ℝ) ℓ₂])
    have hℓ₁_log : (ℓ₁ : ℝ) * Real.log (X : ℝ) ≤
        5 * Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 := by
      have := mul_le_mul_of_nonneg_right hℓ₁W.le hlogX_pos.le
      linarith only [this]
    have hbase_nn : 0 ≤ Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by positivity
    have hlog_ge1 : Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤
        Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 := by
      nlinarith only [hbase_nn, hb.hlog8]
    have hmr : 20 * Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 ≤ Mthr := le_max_right _ _
    linarith only [hth, he1, he2, hle1, hle2, hsub_r, hℓ₁_log, hlog_ge1, hmr, hbase_nn]

private lemma c_lt_p_of_coarse {Cθ κ α : ℝ} {X_dy X_pi X_me Z₀ X p c ℓ₁ ℓ₂ : ℕ}
    (hCθ1 : 1 ≤ Cθ) (_hα_pos : 0 < α) (hα_le : α ≤ 1 / 200)
    (hb : LargeXBounds Cθ κ α X_dy X_pi X_me Z₀ X)
    (hp_gt : (X : ℝ) ^ (1 - α) / 5 < (p : ℝ))
    (hℓ₁W : (ℓ₁ : ℝ) < 5 * Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2)
    (hℓ₂_c : (ℓ₂ : ℝ) ≤ max (2 * (X_dy : ℝ))
      (20 * Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3))
    (hc_of_ell : (c : ℝ) ≤ max (X_dy : ℝ) (4 * ((ℓ₁ : ℝ) + (ℓ₂ : ℝ)) * Real.log (X : ℝ))) :
    c < p := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by have := hb.hX20; positivity
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by have := hb.hX20; exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hb.hlog8]
  have h2000 := h2000_rpow_bound hb
  have hbase3_nn : 0 ≤ Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 := by positivity
  have h3le4 : Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 ≤
      Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 4 := by
    nlinarith only [hbase3_nn, hb.hlog8]
  have h1 : (X_dy : ℝ) < (p : ℝ) := by linarith only [hb.h20_dy, hp_gt]
  have hW_l : 4 * (5 * Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2) * Real.log (X : ℝ) ≤
      (X : ℝ) ^ (1 - α) / 100 := by
    have heq : 4 * (5 * Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2) * Real.log (X : ℝ) =
        20 * (Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3) := by ring
    linarith only [heq, h3le4, h2000]
  have hA : 4 * (2 * (X_dy : ℝ)) * Real.log (X : ℝ) ≤ (X : ℝ) ^ (1 - α) / 10 := by
    have h8l : 4 * (X : ℝ) ^ (3 * α) * Real.log (X : ℝ) ≤ (X : ℝ) ^ (4 * α) := by
      have hnn : 0 ≤ 4 * (Real.log (X : ℝ)) ^ 4 := by positivity
      have hexp : 4 * ((Real.log (X : ℝ)) ^ 3 + (X : ℝ) ^ (3 * α)) * Real.log (X : ℝ) =
          4 * (Real.log (X : ℝ)) ^ 4 + 4 * (X : ℝ) ^ (3 * α) * Real.log (X : ℝ) := by ring
      linarith only [hb.h4l_4a, hnn, hexp]
    have hlog_a : 4 * Real.log (X : ℝ) ≤ (X : ℝ) ^ α := by
      have hsp : (X : ℝ) ^ α * (X : ℝ) ^ (3 * α) = (X : ℝ) ^ (4 * α) := by
        rw [← Real.rpow_add hXpos]; ring_nf
      have hpos3 : 0 < (X : ℝ) ^ (3 * α) := Real.rpow_pos_of_pos hXpos _
      nlinarith only [h8l, hsp, hpos3]
    have h100 : (100 : ℝ) ≤ (X : ℝ) ^ (78 / 100 : ℝ) := by
      have h3_5 : (3 : ℝ) ^ 5 ≤ ((X : ℝ) ^ (8 / 100 : ℝ)) ^ 5 :=
        pow_le_pow_left₀ (by norm_num) hb.h3_8 5
      have hrhs : ((X : ℝ) ^ (8 / 100 : ℝ)) ^ 5 = (X : ℝ) ^ (40 / 100 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
      have hle : (X : ℝ) ^ (40 / 100 : ℝ) ≤ (X : ℝ) ^ (78 / 100 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
      norm_num at h3_5
      linarith only [h3_5, hrhs, hle]
    have h5a_le : (X : ℝ) ^ (5 * α) ≤ (X : ℝ) ^ (1 - α) / 100 := by
      have h3 : (X : ℝ) ^ (5 * α) ≤ (X : ℝ) ^ (8 / 100 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hα_le])
      have h5 : (X : ℝ) ^ (86 / 100 : ℝ) ≤ (X : ℝ) ^ (1 - α) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hα_le])
      have hsp : (X : ℝ) ^ (78 / 100 : ℝ) * (X : ℝ) ^ (8 / 100 : ℝ) =
          (X : ℝ) ^ (86 / 100 : ℝ) := by rw [← Real.rpow_add hXpos]; norm_num
      have hm := (mul_le_mul_of_nonneg_right h100
        (Real.rpow_nonneg hXpos.le (8 / 100 : ℝ))).trans_eq hsp
      linarith only [h3, h5, hm]
    have hsp : (X : ℝ) ^ α * (X : ℝ) ^ (4 * α) = (X : ℝ) ^ (5 * α) := by
      rw [← Real.rpow_add hXpos]; ring_nf
    have hdy_le := hb.hdy_4a
    calc 4 * (2 * (X_dy : ℝ)) * Real.log (X : ℝ)
        = 2 * (4 * Real.log (X : ℝ)) * (X_dy : ℝ) := by ring
      _ ≤ 2 * (X : ℝ) ^ α * (X : ℝ) ^ (4 * α) := by gcongr
      _ = 2 * (X : ℝ) ^ (5 * α) := by rw [mul_assoc, hsp]
      _ ≤ (X : ℝ) ^ (1 - α) / 10 := by linarith only [h5a_le, Real.rpow_nonneg hXpos.le (1 - α)]
  have hB : 4 * (20 * Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3) * Real.log (X : ℝ) ≤
      (X : ℝ) ^ (1 - α) / 10 := by
    have heq : 4 * (20 * Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3) * Real.log (X : ℝ) =
        80 * Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 4 := by ring
    linarith only [heq, h2000, hbase3_nn, h3le4]
  have hM_l : 4 * (ℓ₂ : ℝ) * Real.log (X : ℝ) ≤ (X : ℝ) ^ (1 - α) / 10 := by
    rcases max_cases (2 * (X_dy : ℝ))
      (20 * Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3) with ⟨heq, _⟩ | ⟨heq, _⟩
    · rw [heq] at hℓ₂_c
      have := mul_le_mul_of_nonneg_right hℓ₂_c (show 0 ≤ 4 * Real.log (X : ℝ) by positivity)
      linarith only [this, hA]
    · rw [heq] at hℓ₂_c
      have := mul_le_mul_of_nonneg_right hℓ₂_c (show 0 ≤ 4 * Real.log (X : ℝ) by positivity)
      linarith only [this, hB]
  have hℓ₁_l : 4 * (ℓ₁ : ℝ) * Real.log (X : ℝ) ≤ (X : ℝ) ^ (1 - α) / 100 := by
    have := mul_le_mul_of_nonneg_right hℓ₁W.le (show 0 ≤ 4 * Real.log (X : ℝ) by positivity)
    linarith only [this, hW_l]
  have h2 : 4 * ((ℓ₁ : ℝ) + (ℓ₂ : ℝ)) * Real.log (X : ℝ) < (p : ℝ) := by
    have hpos : 0 < (X : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hXpos _
    linarith only [hℓ₁_l, hM_l, hp_gt, hpos]
  exact_mod_cast (hc_of_ell.trans_lt (max_lt h1 h2))

private lemma exclude_k4_k5 {Cθ κ α : ℝ} {X_dy X_pi X_me Z₀ X a p ℓ₁ m ℓ₂ c : ℕ}
    (hCθ1 : 1 ≤ Cθ) (hX_dy100 : 100 ≤ X_dy) (hα_pos : 0 < α) (hα_le : α ≤ 1 / 200)
    (herr : ∀ x : ℝ, 2 ≤ x → |Chebyshev.theta x - x| ≤ Cθ * Real.sqrt x * (Real.log x) ^ 2)
    (hdy : ∀ y : ℝ, (X_dy : ℝ) ≤ y → y / 4 ≤ Chebyshev.theta y - Chebyshev.theta (y / 2))
    (hb : LargeXBounds Cθ κ α X_dy X_pi X_me Z₀ X)
    (ha : a ∈ apool α X) (hp : p ∈ ppool X a)
    (hnot_sm : a * p ∉ badSmooth α X) (hnot_7a : a * p ∉ bad7a α X)
    (hnot_7b : a * p ∉ bad7b α X) (hnot_9 : a * p ∉ bad9 α X)
    (hℓ₁1 : 1 ≤ ℓ₁) (hℓ₂1 : 1 ≤ ℓ₂) (hℓ₁n : ℓ₁ < a * p) (hℓ₂m : ℓ₂ < m)
    (hcm : c < m - ℓ₂) (hmn : m < a * p - ℓ₁)
    (hsq45 : IsSquare ((a * p).descFactorial ℓ₁ * m.descFactorial ℓ₂ * c.factorial)) : False := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by have := hb.hX20; positivity
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hb.hlog8]
  obtain ⟨ha2, ha_good, hpp, hp_gt, _, _, hn_gt, hn_le, hvp⟩ := pair_props hb ha hp
  have ha_r_le : (a : ℝ) ≤ (X : ℝ) ^ α / 2 := by
    have := ha; rw [apool, Finset.mem_filter] at this; exact this.2.2.2
  have hnC : a * p ∈ cand0 α X :=
    Finset.mem_image.mpr ⟨⟨a, p⟩, Finset.mem_sigma.mpr ⟨ha, hp⟩, rfl⟩
  have hsq45' : IsSquare ((a * p).descFactorial ℓ₁ * (m.descFactorial ℓ₂ * c.factorial)) := by
    rwa [← mul_assoc]
  have hRpos : 0 < m.descFactorial ℓ₂ * c.factorial :=
    Nat.mul_pos (descFactorial_pos hℓ₂m.le) (Nat.factorial_pos c)
  have hpf := top_block_prime_free (show 2 ≤ a * p by nlinarith only [ha2, hpp.two_le])
    hℓ₁1 hℓ₁n hRpos
    (fun q hq hlo hd => by
      rcases hq.dvd_mul.mp hd with hd1 | hd2
      · exact not_dvd_descFactorial_of_lt hq hℓ₂m.le (by omega) hd1
      · exact not_dvd_factorial_of_lt hq (by omega) hd2)
    hsq45'
  have hℓ₁W := prime_free_length_lt_W hCθ1 herr hb hn_gt hn_le hpf
  have h2000 := h2000_rpow_bound hb
  have hℓ₁_lt_p : ℓ₁ ≤ p := by
    have hnn : 0 ≤ 5 * Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by positivity
    have hl2 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hb.hlog8]
    have hle : 5 * Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤
        5 * Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 4 := by nlinarith only [hnn, hl2]
    exact_mod_cast (show (ℓ₁ : ℝ) ≤ (p : ℝ) by linarith only [hℓ₁W, hle, h2000, hp_gt])
  have hth_B2 : ∀ y : ℕ, y ≤ ℓ₂ → y ≤ m - m / 2 →
      Chebyshev.theta (m : ℝ) - Chebyshev.theta ((m - y : ℕ) : ℝ) ≤
        (ℓ₁ : ℝ) * Real.log (X : ℝ) := by
    intro y hy1 hy2
    have hd : ∀ q : ℕ, q.Prime → m - y < q → q ≤ m → q ∣ (a * p).descFactorial ℓ₁ := by
      intro q hq hlo hhi
      by_contra hndvd
      have hv1 : ((a * p).descFactorial ℓ₁).factorization q = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hndvd
      have hv2 : (m.descFactorial ℓ₂).factorization q = 1 :=
        factorization_descFactorial_eq_one_of_half_lt hq hℓ₂m.le (by omega) (by omega) hhi
      have hv3 : c.factorial.factorization q = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (not_dvd_factorial_of_lt hq (by omega))
      have htot_ne : (a * p).descFactorial ℓ₁ * m.descFactorial ℓ₂ * c.factorial ≠ 0 :=
        mul_ne_zero (mul_ne_zero (descFactorial_pos hℓ₁n.le).ne' (descFactorial_pos hℓ₂m.le).ne')
          (Nat.factorial_ne_zero c)
      have hv : ((a * p).descFactorial ℓ₁ * m.descFactorial ℓ₂ * c.factorial).factorization q = 1 := by
        rw [Nat.factorization_mul (mul_ne_zero (descFactorial_pos hℓ₁n.le).ne'
          (descFactorial_pos hℓ₂m.le).ne') (Nat.factorial_ne_zero c),
          Nat.factorization_mul (descFactorial_pos hℓ₁n.le).ne' (descFactorial_pos hℓ₂m.le).ne',
          Finsupp.add_apply, Finsupp.add_apply, hv1, hv2, hv3, zero_add, add_zero]
      rcases hsq45 with ⟨w, hw⟩
      have hw_ne : w ≠ 0 := fun h => by rw [h, mul_zero] at hw; exact htot_ne hw
      have hev : Even (((a * p).descFactorial ℓ₁ * m.descFactorial ℓ₂ * c.factorial).factorization q) := by
        rw [hw, Nat.factorization_mul hw_ne hw_ne, Finsupp.add_apply]
        exact ⟨w.factorization q, rfl⟩
      rw [hv] at hev; exact Nat.not_even_one hev
    have h1 := theta_sub_le_log_of_primes_dvd (Nat.sub_le m y) (descFactorial_pos hℓ₁n.le) hd
    have hle : ((a * p).descFactorial ℓ₁ : ℝ) ≤ (X : ℝ) ^ ℓ₁ := by
      exact_mod_cast (descFactorial_le_pow (a * p) ℓ₁).trans (Nat.pow_le_pow_left hn_le ℓ₁)
    calc _ ≤ Real.log ((a * p).descFactorial ℓ₁ : ℝ) := h1
      _ ≤ Real.log ((X : ℝ) ^ ℓ₁) :=
          Real.log_le_log (Nat.cast_pos.mpr (descFactorial_pos hℓ₁n.le)) hle
      _ = (ℓ₁ : ℝ) * Real.log (X : ℝ) := Real.log_pow _ _
  obtain ⟨hℓ₂_half_fn, hℓ₂_coarse⟩ :=
    ell2_coarse_and_half hCθ1 hX_dy100 herr hdy hb hℓ₂m (by omega) hℓ₁W hth_B2
  have hc_of_ell : (c : ℝ) ≤ max (X_dy : ℝ) (4 * ((ℓ₁ : ℝ) + (ℓ₂ : ℝ)) * Real.log (X : ℝ)) := by
    apply bound_c_of_theta_dyadic hdy
    rw [theta_half_nat]
    have hDpos : 0 < (a * p).descFactorial ℓ₁ * m.descFactorial ℓ₂ :=
      Nat.mul_pos (descFactorial_pos hℓ₁n.le) (descFactorial_pos hℓ₂m.le)
    have h1 := theta_sub_le_log_of_primes_dvd (Nat.div_le_self c 2) hDpos
      (primes_half_c_dvd_of_isSquare hDpos hsq45)
    have hle : (((a * p).descFactorial ℓ₁ * m.descFactorial ℓ₂ : ℕ) : ℝ) ≤ (X : ℝ) ^ (ℓ₁ + ℓ₂) := by
      rw [pow_add]
      exact_mod_cast Nat.mul_le_mul
        ((descFactorial_le_pow (a * p) ℓ₁).trans (Nat.pow_le_pow_left hn_le ℓ₁))
        ((descFactorial_le_pow m ℓ₂).trans (Nat.pow_le_pow_left (by omega) ℓ₂))
    calc _ ≤ Real.log (((a * p).descFactorial ℓ₁ * m.descFactorial ℓ₂ : ℕ) : ℝ) := h1
      _ ≤ Real.log ((X : ℝ) ^ (ℓ₁ + ℓ₂)) := Real.log_le_log (Nat.cast_pos.mpr hDpos) hle
      _ = ((ℓ₁ : ℝ) + (ℓ₂ : ℝ)) * Real.log (X : ℝ) := by rw [Real.log_pow]; push_cast; ring
  have hc_lt_p := c_lt_p_of_coarse hCθ1 hα_pos hα_le hb hp_gt hℓ₁W hℓ₂_coarse hc_of_ell
  -- Locate unique multiple m - j = t * p
  have hp_dvd_B2 : p ∣ m.descFactorial ℓ₂ := by
    by_contra hndvd
    apply contra_of_top_prime hpp hℓ₁1 hℓ₁n hℓ₁_lt_p hvp hRpos _ hsq45'
    intro hd
    rcases hpp.dvd_mul.mp hd with hd1 | hd2
    · exact hndvd hd1
    · exact not_dvd_factorial_of_lt hpp hc_lt_p hd2
  rw [Nat.descFactorial_eq_prod_range] at hp_dvd_B2
  rcases prime_dvd_finset_prod' hpp hp_dvd_B2 with ⟨j, hj_mem, t, hmj_raw⟩
  have hj : j < ℓ₂ := Finset.mem_range.mp hj_mem
  have hmj : m - j = t * p := by linarith only [hmj_raw]
  have ht1 : 1 ≤ t := by rcases t with _ | t' <;> [simp at hmj; omega]; omega
  have hta : t < a := Nat.lt_of_mul_lt_mul_right (by omega : t * p < a * p)
  have hMthr_lt_p : max (2 * (X_dy : ℝ)) (20 * Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3) <
      (p : ℝ) := by
    apply max_lt
    · linarith only [hb.h20_dy, hp_gt]
    · have hnn : 0 ≤ 20 * Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 := by positivity
      have hle : 20 * Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 ≤
          20 * Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 4 := by nlinarith only [hnn, hb.hlog8]
      linarith only [hle, h2000, hp_gt]
  have hℓ₂_half : ℓ₂ < m - m / 2 :=
    hℓ₂_half_fn (hMthr_lt_p.trans_le (Nat.cast_le.mpr (by have hsub_le : m - j ≤ m := Nat.sub_le m j; nlinarith only [ht1, hmj, hsub_le] : p ≤ m)))
  -- Step 7a: ℓ₁ < (log X)^3
  have hℓ₁_log3 : (ℓ₁ : ℝ) < (Real.log (X : ℝ)) ^ 3 := by
    have hex : ∃ q : ℕ, q.Prime ∧ ((a * p : ℕ) : ℝ) - (Real.log (X : ℝ)) ^ 3 < (q : ℝ) ∧
        (q : ℝ) ≤ ((a * p : ℕ) : ℝ) := by
      by_contra hall; push Not at hall
      exact hnot_7a (Finset.mem_filter.mpr
        ⟨hnC, fun q hq ⟨h1, h2⟩ => not_lt.mpr h2 (hall q hq h1)⟩)
    rcases hex with ⟨q, hqp, hqlo, hqhi⟩
    by_contra hge
    have hq_nat_lo : a * p - ℓ₁ < q := by
      have : ((a * p - ℓ₁ : ℕ) : ℝ) = ((a * p : ℕ) : ℝ) - (ℓ₁ : ℝ) := Nat.cast_sub hℓ₁n.le
      exact_mod_cast (by linarith only [this, hqlo, not_lt.mp hge] : ((a * p - ℓ₁ : ℕ) : ℝ) < (q : ℝ))
    exact hpf q hqp hq_nat_lo (by exact_mod_cast hqhi)
  have hth_m_log4 : Chebyshev.theta (m : ℝ) - Chebyshev.theta ((m - ℓ₂ : ℕ) : ℝ) ≤
      (Real.log (X : ℝ)) ^ 4 := by
    have h1 := hth_B2 ℓ₂ le_rfl hℓ₂_half.le
    have h2 := mul_le_mul_of_nonneg_right hℓ₁_log3.le hlogX_pos.le
    have heq : (Real.log (X : ℝ)) ^ 3 * Real.log (X : ℝ) = (Real.log (X : ℝ)) ^ 4 := by ring
    linarith only [h1, h2, heq]
  -- Step 7b: ℓ₂ < H₂ = floor(X^(3*α))
  let H₂ : ℕ := ⌊(X : ℝ) ^ (3 * α)⌋₊
  have hH₂_lo : (X : ℝ) ^ (3 * α) / 2 ≤ (H₂ : ℝ) := by
    have := Nat.lt_floor_add_one ((X : ℝ) ^ (3 * α)); linarith only [this, hb.h2_3a]
  have hH₂_hi : (H₂ : ℝ) ≤ (X : ℝ) ^ (3 * α) := Nat.floor_le (Real.rpow_nonneg hXpos.le _)
  have hℓ₂_lt_H₂ : ℓ₂ < H₂ := by
    by_contra hge
    have hℓ₂_ge : (H₂ : ℝ) ≤ (ℓ₂ : ℝ) := Nat.cast_le.mpr (not_lt.mp hge)
    have ht_le_H₂6 : (t : ℝ) ≤ (H₂ : ℝ) / 6 := by
      have hta_r : (t : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr hta.le
      linarith only [hta_r, ha_r_le, hb.h12_a3a, hH₂_lo]
    have hlog4_lt : (Real.log (X : ℝ)) ^ 4 < ((H₂ : ℝ) / 3) / 4 := by
      linarith only [hb.hl4_3a, hH₂_lo]
    have hsub_r : ((m - ℓ₂ : ℕ) : ℝ) = (m : ℝ) - (ℓ₂ : ℝ) := Nat.cast_sub hℓ₂m.le
    have htp_eq : ((t * p : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) := by
      rw [← hmj, Nat.cast_sub (by omega)]
    apply hnot_7b
    refine Finset.mem_biUnion.mpr ⟨a, ha,
      Finset.mem_biUnion.mpr ⟨t, Finset.mem_Ico.mpr ⟨ht1, hta⟩,
        Finset.mem_image.mpr ⟨p, ?_, rfl⟩⟩⟩
    by_cases hside : (H₂ : ℝ) / 2 ≤ ((t * p : ℕ) : ℝ) - ((m - ℓ₂ : ℕ) : ℝ)
    · apply Finset.mem_union_left
      rw [badPL, Finset.mem_filter]
      refine ⟨hp, fun y hy => ?_⟩
      have h1 := Chebyshev.theta_mono (show ((m - ℓ₂ : ℕ) : ℝ) ≤ y by linarith only [hy.1, hside])
      have h2 := Chebyshev.theta_mono (show y + (H₂ : ℝ) / 3 ≤ (m : ℝ) by
        linarith only [hy.2, ht_le_H₂6, htp_eq, Nat.cast_nonneg (α := ℝ) j])
      linarith only [h1, h2, hth_m_log4, hlog4_lt]
    · apply Finset.mem_union_right
      rw [badPR, Finset.mem_filter]
      refine ⟨hp, fun y hy => ?_⟩
      have h1 := Chebyshev.theta_mono (show ((m - ℓ₂ : ℕ) : ℝ) ≤ y by
        have hjl : (j : ℝ) ≤ (ℓ₂ : ℝ) := Nat.cast_le.mpr hj.le
        linarith only [hy.1, htp_eq, hsub_r, hjl])
      have h2 := Chebyshev.theta_mono (show y + (H₂ : ℝ) / 3 ≤ (m : ℝ) by
        linarith only [hy.2, ht_le_H₂6, hside, hℓ₂_ge, hsub_r])
      linarith only [h1, h2, hth_m_log4, hlog4_lt]
  have hℓ₂_r : (ℓ₂ : ℝ) ≤ (X : ℝ) ^ (3 * α) := (Nat.cast_le.mpr hℓ₂_lt_H₂.le).trans hH₂_hi
  have hc_le_4a : (c : ℝ) ≤ (X : ℝ) ^ (4 * α) := by
    apply hc_of_ell.trans (max_le hb.hdy_4a _)
    have hsum : (ℓ₁ : ℝ) + (ℓ₂ : ℝ) ≤ (Real.log (X : ℝ)) ^ 3 + (X : ℝ) ^ (3 * α) :=
      by linarith only [hℓ₁_log3, hℓ₂_r]
    have hmul := mul_le_mul_of_nonneg_right hsum (show 0 ≤ 4 * Real.log (X : ℝ) by positivity)
    linarith only [hmul, hb.h4l_4a]
  -- Step 7c: ℓ₁ = 1 via Yudin transfer
  have hℓ₁_eq1 : ℓ₁ = 1 := by
    have hex_q : ∃ q ∈ (sqfreePart (a * p - 1)).primeFactors, (X : ℝ) ^ (5 * α) < (q : ℝ) := by
      by_contra hall; push Not at hall
      exfalso; apply hnot_sm
      unfold badSmooth
      apply mem_filter_any
      · exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (by omega) hpp.pos, hn_le⟩
      · exact ⟨hn_gt, hall⟩
    rcases hex_q with ⟨q, hq_mem, hq_gt⟩
    have hqp := Nat.prime_of_mem_primeFactors hq_mem
    have hq_odd : Odd ((a * p - 1).factorization q) := by
      have hge := (hqp.dvd_iff_one_le_factorization (sqfreePart_ne_zero _)).mp
        (Nat.dvd_of_mem_primeFactors hq_mem)
      rw [sqfreePart_factorization] at hge
      by_contra hno
      simp only [hno, and_false, ↓reduceIte] at hge; omega
    have hℓ₁q : ℓ₁ < q := by exact_mod_cast (hℓ₁_log3.trans (hb.hl3_5a.trans hq_gt))
    have hcq : c < q := by exact_mod_cast (hc_le_4a.trans_lt (hb.h4lt5.trans hq_gt))
    have haℓq : a * ℓ₂ ≤ q := by
      have hsp : (X : ℝ) ^ α * (X : ℝ) ^ (3 * α) = (X : ℝ) ^ (4 * α) := by
        rw [← Real.rpow_add hXpos]; ring_nf
      have hprod : ((a * ℓ₂ : ℕ) : ℝ) ≤ (X : ℝ) ^ (4 * α) := by
        push_cast
        exact (mul_le_mul (by linarith only [ha_r_le, Real.rpow_nonneg hXpos.le α]) hℓ₂_r
          (Nat.cast_nonneg _) (Real.rpow_nonneg hXpos.le α)).trans_eq hsp
      exact_mod_cast (hprod.trans (hb.h4lt5.trans hq_gt).le)
    exact yudin_transfer_ell1_eq_one rfl hmj ht1 hta hℓ₁1 hℓ₁n hℓ₂1 hℓ₂m hj
      hqp hq_odd hℓ₁q hcq haℓq hsq45
  subst ℓ₁
  -- Step 10 (ℓ₂ = 1) vs Step 9 (2 ≤ ℓ₂ < H₂)
  by_cases hℓ₂_eq1 : ℓ₂ = 1
  · subst ℓ₂
    have hj0 : j = 0 := by omega
    subst j
    rw [Nat.sub_zero] at hmj
    exact exclude_ell1_ell2_eq_one ha_good hpp.pos ht1 hta rfl hmj hsq45
  · apply hnot_9
    have hm_sq : IsSquare (a * t * c.factorial *
        ((Finset.range ℓ₂).erase j).prod (fun i => m - i)) := by
      rw [Nat.descFactorial_one, descFactorial_mul_factor_erase hj, hmj] at hsq45
      have hre : a * p * (t * p * ((Finset.range ℓ₂).erase j).prod (fun i => m - i)) *
          c.factorial =
          (a * t * c.factorial * ((Finset.range ℓ₂).erase j).prod (fun i => m - i)) * p ^ 2 := by
        ring
      rw [hre] at hsq45
      exact isSquare_cancel_sq hpp.pos hsq45
    refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_Icc.mpr ⟨by omega,
      Nat.le_floor (by linarith only [ha_r_le, Real.rpow_nonneg hXpos.le α])⟩,
      Finset.mem_biUnion.mpr ⟨t, Finset.mem_Icc.mpr ⟨ht1,
        Nat.le_floor (by
          have : (t : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr hta.le
          linarith only [this, ha_r_le, Real.rpow_nonneg hXpos.le α])⟩,
        Finset.mem_biUnion.mpr ⟨ℓ₂, Finset.mem_Icc.mpr ⟨by omega, hℓ₂_lt_H₂.le⟩,
          Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (hj.trans hℓ₂_lt_H₂),
            Finset.mem_biUnion.mpr ⟨c, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hc_le_4a)),
              ?_⟩⟩⟩⟩⟩
    simp only [hj, ↓reduceIte]
    refine Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hℓ₂m, hm_sq⟩, ?_⟩
    rw [hmj, Nat.mul_div_cancel_left p (by omega)]

/-- Clean-room proof of Erdos Problem 374 (`|D_6 cap {1..n}| >> n`) parameterized
explicitly over `RiemannHypothesis` and Dirichlet `GRHProp`. -/
theorem erdos_p374_of_rh_grh (hRH : RiemannHypothesis) (hGRH : GRHProp) :
    (
    letI := Classical.propDecidable;
    let F (m : ℕ) : ℕ :=
      sInf {k : ℕ | 2 ≤ k ∧ ∃ A : Finset ℕ, A.card = k ∧ m ∈ A ∧ (∀ x ∈ A, 1 ≤ x ∧ x ≤ m) ∧
        IsSquare (A.prod Nat.factorial)};
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop,
      c * (n : ℝ) ≤ (Set.ncard {m : ℕ | m ≤ n ∧ F m = 6} : ℝ)
    ) := by
  dsimp only
  let F (m : ℕ) : ℕ :=
    sInf {k : ℕ | 2 ≤ k ∧ ∃ A : Finset ℕ, A.card = k ∧ m ∈ A ∧ (∀ x ∈ A, 1 ≤ x ∧ x ≤ m) ∧
      IsSquare (A.prod Nat.factorial)}
  obtain ⟨Cθ, hCθ1, herr⟩ := theta_rh_error hGRH
  obtain ⟨X_dy, hX_dy100, hdy⟩ := theta_dyadic_lower hGRH
  obtain ⟨X_pi, hX_pi100, hpi⟩ := prime_count_tenth_lower hGRH
  obtain ⟨X_me, _, hme⟩ := mertens_interval_lower hGRH
  obtain ⟨κ, hκ_pos, Z₀, hR_dens⟩ := goodA_density
    ⟨X_dy, fun c hc => hdy (c : ℝ) (by exact_mod_cast hc)⟩
  obtain ⟨α, hα_pos, hα_le, hα_rankin⟩ :=
    exists_small_alpha hκ_pos (show (0 : ℝ) < 20 * Real.exp 10 by positivity)
  refine ⟨κ * α / 16, by positivity, ?_⟩
  filter_upwards [eventually_largeXBounds hCθ1 hκ_pos hα_pos hα_le X_dy X_pi X_me Z₀] with X hb
  have hXpos : (0 : ℝ) < (X : ℝ) := by have := hb.hX20; positivity
  have hC0 := cand0_card_lower hκ_pos hα_pos hα_le hX_pi100 hpi
    (fun Z hZ => by convert hR_dens Z hZ) hb
  have hBS := badSmooth_card_upper hα_pos hα_le hα_rankin hb
  have hB7a := bad7a_card_upper hRH hb
  have hB7b := bad7b_card_upper hRH hα_pos hα_le hb
  have hB9 := bad9_card_upper hα_pos hα_le hme hb
  let AllBad := badSmooth α X ∪ bad7a α X ∪ bad7b α X ∪ bad9 α X
  let Good := cand0 α X \ AllBad
  have hGood_card : (κ * α / 16) * (X : ℝ) ≤ (Good.card : ℝ) := by
    have hnat : (cand0 α X).card ≤ Good.card + (badSmooth α X).card + (bad7a α X).card +
        (bad7b α X).card + (bad9 α X).card := by
      have h1 : Good.card + (cand0 α X ∩ AllBad).card = (cand0 α X).card :=
        Finset.card_sdiff_add_card_inter _ _
      have h2 : (cand0 α X ∩ AllBad).card ≤
          (badSmooth α X ∪ bad7a α X ∪ bad7b α X ∪ bad9 α X).card :=
        Finset.card_le_card Finset.inter_subset_right
      have h3 := Finset.card_union_le (badSmooth α X ∪ bad7a α X ∪ bad7b α X) (bad9 α X)
      have h4 := Finset.card_union_le (badSmooth α X ∪ bad7a α X) (bad7b α X)
      have h5 := Finset.card_union_le (badSmooth α X) (bad7a α X)
      omega
    have hr : ((cand0 α X).card : ℝ) ≤ (Good.card : ℝ) + ((badSmooth α X).card : ℝ) +
        ((bad7a α X).card : ℝ) + ((bad7b α X).card : ℝ) + ((bad9 α X).card : ℝ) := by
      exact_mod_cast hnat
    linarith only [hr, hC0, hBS, hB7a, hB7b, hB9, show 0 < κ * α * (X : ℝ) by positivity]
  have hGood_F6 : ∀ n ∈ Good, n ≤ X ∧ F n = 6 := by
    intro n hnG
    rw [Finset.mem_sdiff] at hnG
    have hnot_sm : n ∉ badSmooth α X := fun h => hnG.2 (by simp [AllBad, h])
    have hnot_7a : n ∉ bad7a α X := fun h => hnG.2 (by simp [AllBad, h])
    have hnot_7b : n ∉ bad7b α X := fun h => hnG.2 (by simp [AllBad, h])
    have hnot_9 : n ∉ bad9 α X := fun h => hnG.2 (by simp [AllBad, h])
    rcases Finset.mem_image.mp hnG.1 with ⟨⟨a, p⟩, hap, rfl⟩
    rw [Finset.mem_sigma] at hap
    obtain ⟨ha2, _, hpp, hp_gt, hap_lt, hpn_lt, hn_gt, hn_le, hvp⟩ := pair_props hb hap.1 hap.2
    refine ⟨hn_le, ?_⟩
    have h6 : 6 ∈ {k : ℕ | 2 ≤ k ∧ ∃ A : Finset ℕ, A.card = k ∧ a * p ∈ A ∧
        (∀ x ∈ A, 1 ≤ x ∧ x ≤ a * p) ∧ IsSquare (A.prod Nat.factorial)} :=
      ⟨by omega, exists_six_chain rfl ha2 hap_lt hpn_lt⟩
    apply le_antisymm (Nat.sInf_le h6)
    apply le_csInf ⟨6, h6⟩
    intro k hk
    by_contra hk_lt6
    rcases hk.2 with ⟨A, hAcard, hAmem, hAbound, hAsq⟩
    have h2000 := h2000_rpow_bound hb
    have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hb.hlog8]
    rcases chain_classification hk.1 (by omega) A hAcard hAmem hAbound hAsq with
      ⟨ℓ₁, hℓ₁1, hℓ₁n, hsq2⟩ |
      ⟨ℓ₁, c, hℓ₁1, hℓ₁n, _, hcn, hsq3⟩ |
      ⟨ℓ₁, m, ℓ₂, c, hℓ₁1, hℓ₂1, hℓ₁n, hℓ₂m, hcm, hmn, hsq45⟩
    · have hsq2' : IsSquare ((a * p).descFactorial ℓ₁ * 1) := by rwa [mul_one]
      have hpf := top_block_prime_free (by nlinarith only [ha2, hpp.two_le]) hℓ₁1 hℓ₁n one_pos
        (fun q hq _ hd => absurd (Nat.le_of_dvd one_pos hd) (by linarith [hq.two_le])) hsq2'
      have hℓ₁W := prime_free_length_lt_W hCθ1 herr hb hn_gt hn_le hpf
      have hℓ₁p : ℓ₁ ≤ p := by
        have hnn : 0 ≤ 5 * Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by positivity
        have hl2 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hb.hlog8]
        have hle : 5 * Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤
            5 * Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 4 := by nlinarith only [hnn, hl2]
        exact_mod_cast (show (ℓ₁ : ℝ) ≤ (p : ℝ) by linarith only [hℓ₁W, hle, h2000, hp_gt])
      exact contra_of_top_prime hpp hℓ₁1 hℓ₁n hℓ₁p hvp one_pos
        (fun hd => absurd (Nat.le_of_dvd one_pos hd) (by linarith [hpp.two_le])) hsq2'
    · have hpf := top_block_prime_free (by nlinarith only [ha2, hpp.two_le]) hℓ₁1 hℓ₁n
        (Nat.factorial_pos c) (fun q hq hlo => not_dvd_factorial_of_lt hq (by omega)) hsq3
      have hℓ₁W := prime_free_length_lt_W hCθ1 herr hb hn_gt hn_le hpf
      have hℓ₁p : ℓ₁ ≤ p := by
        have hnn : 0 ≤ 5 * Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by positivity
        have hl2 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by nlinarith only [hb.hlog8]
        have hle : 5 * Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤
            5 * Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 4 := by nlinarith only [hnn, hl2]
        exact_mod_cast (show (ℓ₁ : ℝ) ≤ (p : ℝ) by linarith only [hℓ₁W, hle, h2000, hp_gt])
      have hc_bd : (c : ℝ) ≤ max (X_dy : ℝ) (4 * (ℓ₁ : ℝ) * Real.log (X : ℝ)) := by
        apply bound_c_of_theta_dyadic hdy
        rw [theta_half_nat]
        have h1 := theta_sub_le_log_of_primes_dvd (Nat.div_le_self c 2) (descFactorial_pos hℓ₁n.le)
          (primes_half_c_dvd_of_isSquare (descFactorial_pos hℓ₁n.le) hsq3)
        have hle : ((a * p).descFactorial ℓ₁ : ℝ) ≤ (X : ℝ) ^ ℓ₁ := by
          exact_mod_cast (descFactorial_le_pow (a * p) ℓ₁).trans (Nat.pow_le_pow_left hn_le ℓ₁)
        calc _ ≤ Real.log ((a * p).descFactorial ℓ₁ : ℝ) := h1
          _ ≤ Real.log ((X : ℝ) ^ ℓ₁) :=
              Real.log_le_log (Nat.cast_pos.mpr (descFactorial_pos hℓ₁n.le)) hle
          _ = (ℓ₁ : ℝ) * Real.log (X : ℝ) := Real.log_pow _ _
      have hc_lt_p : c < p := by
        have h1 : (X_dy : ℝ) < (p : ℝ) := by linarith only [hb.h20_dy, hp_gt]
        have h2 : 4 * (ℓ₁ : ℝ) * Real.log (X : ℝ) < (p : ℝ) := by
          have hm := mul_le_mul_of_nonneg_right hℓ₁W.le (show 0 ≤ 4 * Real.log (X : ℝ) by positivity)
          have hnn : 0 ≤ 20 * Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 := by positivity
          have hle : 20 * Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 ≤
              20 * Cθ * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 4 := by
            nlinarith only [hnn, hb.hlog8]
          linarith only [hm, hle, h2000, hp_gt]
        exact_mod_cast (hc_bd.trans_lt (max_lt h1 h2))
      exact contra_of_top_prime hpp hℓ₁1 hℓ₁n hℓ₁p hvp (Nat.factorial_pos c)
        (not_dvd_factorial_of_lt hpp hc_lt_p) hsq3
    · exact exclude_k4_k5 hCθ1 hX_dy100 hα_pos hα_le herr hdy hb hap.1 hap.2
        hnot_sm hnot_7a hnot_7b hnot_9 hℓ₁1 hℓ₂1 hℓ₁n hℓ₂m hcm hmn hsq45
  have hncard : (Good.card : ℝ) ≤ (Set.ncard {m : ℕ | m ≤ X ∧ F m = 6} : ℝ) := by
    have hfin : ({m : ℕ | m ≤ X ∧ F m = 6} : Set ℕ).Finite :=
      (Set.finite_le_nat X).subset (fun _ h => h.1)
    have hle := Set.ncard_le_ncard (fun m hm => hGood_F6 m (Finset.mem_coe.mp hm)) hfin
    rw [Set.ncard_coe_finset] at hle
    exact_mod_cast hle
  exact hGood_card.trans hncard

end Conjectures.Erdos.P374Aux
