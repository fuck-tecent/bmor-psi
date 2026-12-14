import Mathlib
import Conjectures.Goldbach.Mahler1933SUnitEquationFiniteness.SlabEstimates

/- Adapted from laoshucike, SquarefullRadicalSingleLog3 (8300ef3e), and
   Miyamoto-Renya/ABC-RESEARCH (799aa19f), Apache License 2.0.
   Split into modules and renamed the helper namespace. -/

namespace Mahler1933RadicalAux

open Nat Finset BigOperators Matrix

set_option maxHeartbeats 800000 in
lemma single_log3_squarefull_ordered_bound {a b c : ℕ}
    (ha : 1 ≤ a) (hb : a ≤ b) (hcop : a.Coprime b) (habc : a + b = c) :
    let W₀ : ℝ := Real.exp 40000
    let W : ℝ := max (Real.log ((sqfullRad130 (a * b * c) : ℝ) + 2)) W₀
    let L_R : ℝ := Real.log ((rad130 (a * b * c) : ℝ) + 2)
    Real.log (c : ℝ) ≤
      Real.exp (40000 * (W * Real.log (Real.log W) / Real.log W)) * L_R ^ (3 : ℕ) := by
  classical
  intro W₀ W L_R
  have hb1 : 1 ≤ b := le_trans ha hb
  have hc2 : 2 ≤ c := by omega
  have hLR_ge1 : 1 ≤ L_R := by
    have h3 : Real.exp 1 ≤ (rad130 (a * b * c) : ℝ) + 2 := by
      have h1 : (1 : ℝ) ≤ (rad130 (a * b * c) : ℝ) := by exact_mod_cast rad130_pos _
      linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  have hLR_rad : Real.log (rad130 (a * b * c) : ℝ) ≤ L_R :=
    Real.log_le_log (by exact_mod_cast rad130_pos _) (by linarith)
  have hW_ge_W0 : Real.exp 40000 ≤ W := le_max_right _ _
  have hW_sq : Real.log (sqfullRad130 (a * b * c) : ℝ) ≤ W :=
    le_trans (Real.log_le_log (by exact_mod_cast sqfullRad130_pos _) (by linarith)) (le_max_left _ _)
  by_contra hgt; push Not at hgt
  let H : ℝ := Real.log (c : ℝ)
  let m : ℕ := ⌊Real.log W / 2⌋₊
  obtain ⟨hW_pos, hW_100, hlogW, hlog2W, hm_20000, hm_hi, hm_lo, h2m_bd, h4096_bd, h64M_bd⟩ :=
    w_growth_estimates_130 hW_ge_W0 rfl
  let S_sc : ℝ := W * Real.log (Real.log W) / Real.log W
  have hH_gt_exp : Real.exp (40000 * S_sc) < H := by
    have hLR3_ge1 : (1 : ℝ) ≤ L_R ^ (3 : ℕ) := one_le_pow₀ hLR_ge1
    have h1 : Real.exp (40000 * S_sc) ≤ Real.exp (40000 * S_sc) * L_R ^ (3 : ℕ) :=
      le_mul_of_one_le_right (Real.exp_pos _).le hLR3_ge1
    exact lt_of_le_of_lt h1 hgt
  let d : ℕ := ⌊H / (3 * W)⌋₊
  let X : ℕ := d / 2
  obtain ⟨hH_10, hd_108, hX_106, hd_lo, hd_hi, hX_lo, hX_hi, hlog_div_ge, hlogH_le_2⟩ :=
    d_and_X_scale_130 hW_100 hlogW hlog2W hH_gt_exp rfl rfl
  have hexp_ge_10000W : 10000 * W ≤ Real.exp (40000 * S_sc) := by
    have hlog10k : Real.log 10000 ≤ 10 := by
      have h3 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h10k : (10000 : ℝ) ≤ (2.7 : ℝ) ^ (10 : ℕ) := by norm_num
      have hpow : (2.7 : ℝ) ^ (10 : ℕ) ≤ Real.exp 10 := by
        calc (2.7 : ℝ) ^ (10 : ℕ) ≤ (Real.exp 1) ^ (10 : ℕ) := pow_le_pow_left₀ (by norm_num) h3 10
          _ = Real.exp (((10 : ℕ) : ℝ) * 1) := (Real.exp_nat_mul 1 10).symm
          _ = Real.exp 10 := by norm_num
      have hle : (10000 : ℝ) ≤ Real.exp 10 := le_trans h10k hpow
      have := Real.log_le_log (by norm_num) hle; rwa [Real.log_exp] at this
    have hW_div_logW : Real.log W ≤ W / Real.log W := by
      have hs := log_le_sqrt_self_130 hW_pos
      rw [le_div_iff₀ (by linarith)]
      have hsq : Real.sqrt W * Real.sqrt W = W := Real.mul_self_sqrt hW_pos.le
      nlinarith [Real.sqrt_nonneg W]
    have hS_ge_10logW : 10 * Real.log W ≤ S_sc := by
      dsimp only [S_sc]
      have h1 : 10 * (W / Real.log W) ≤ W * Real.log (Real.log W) / Real.log W := by
        rw [← mul_div_assoc, div_le_div_iff_of_pos_right (by linarith)]
        nlinarith only [hW_pos, hlog2W]
      nlinarith only [h1, hW_div_logW]
    have hlog_le : Real.log (10000 * W) ≤ 40000 * S_sc := by
      rw [Real.log_mul (by norm_num) hW_pos.ne']
      linarith
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 10000 * W)]
    exact Real.exp_le_exp.mpr hlog_le
  have hLR_small : L_R ≤ H / 10 := by
    have hLR_le_3 : L_R ≤ L_R ^ (3 : ℕ) := by
      have hsq : L_R ≤ L_R ^ (2 : ℕ) := by nlinarith only [hLR_ge1]
      nlinarith only [hLR_ge1, hsq]
    have h10_le_exp : 10 ≤ Real.exp (40000 * S_sc) := by linarith only [hexp_ge_10000W, hW_100]
    have h1 : 10 * L_R ≤ Real.exp (40000 * S_sc) * L_R ^ (3 : ℕ) :=
      mul_le_mul h10_le_exp hLR_le_3 (by linarith) (Real.exp_pos _).le
    linarith only [h1, hgt]
  have hH_ge_2W : 2 * W ≤ H := by
    linarith only [hexp_ge_10000W, hH_gt_exp, hW_pos]
  have hab_cop_c : (a * b).Coprime c := by
    have ha_c : a.Coprime c := by
      rw [Nat.coprime_iff_gcd_eq_one]
      apply Nat.eq_one_of_dvd_one
      rw [← hcop.gcd_eq_one]
      refine Nat.dvd_gcd (Nat.gcd_dvd_left a c) ?_
      have h1 : a.gcd c ∣ a := Nat.gcd_dvd_left a c
      have h2 : a.gcd c ∣ a + b := habc ▸ Nat.gcd_dvd_right a c
      exact (Nat.dvd_add_right h1).mp h2
    have hb_c : b.Coprime c := by
      rw [Nat.coprime_iff_gcd_eq_one]
      apply Nat.eq_one_of_dvd_one
      rw [← hcop.symm.gcd_eq_one]
      refine Nat.dvd_gcd (Nat.gcd_dvd_left b c) ?_
      have h1 : b.gcd c ∣ b := Nat.gcd_dvd_left b c
      have h2 : b.gcd c ∣ b + a := (add_comm a b ▸ habc) ▸ Nat.gcd_dvd_right b c
      exact (Nat.dvd_add_right h1).mp h2
    exact ha_c.mul_left hb_c
  obtain ⟨Q₀, hQ0_pos, hQ0_dvd, hcop_Q0, hQ0_lo, hQ0_hi⟩ :=
    composite_modulus_Q0_bounds hc2 (by omega : 2 ≤ d) hab_cop_c hW_sq hLR_rad hLR_small hd_lo hd_hi
  obtain ⟨α, e_vec, a_sf, b_sf, A, hα_prime, hα_dvd, ha_sf_pos, hb_sf_pos, hab_sf_le,
      hA_pos, _hA_ge_abs, hA_lo, hA_hi, hprod_sq, hprod_ab_le, hz_rat⟩ :=
    ab_factorization_setup ha hb hcop habc hH_10 hW_sq (by linarith : 1 ≤ W) hLR_rad hLR_small hH_ge_2W
  let s : ℕ := (sqfullPrimes130 (a * b)).card
  have hs_ub : (s : ℝ) ≤ 4 * W / Real.log W := by
    have hsq_ab : Real.log ((∏ p ∈ sqfullPrimes130 (a * b), p : ℕ) : ℝ) ≤ W := by
      change Real.log (sqfullRad130 (a * b) : ℝ) ≤ W
      have hdvd_sq : sqfullRad130 (a * b) ≤ sqfullRad130 (a * b * c) :=
        Nat.le_of_dvd (sqfullRad130_pos _)
          (sqfullRad130_dvd_of_dvd (by positivity) (dvd_mul_right (a * b) c))
      exact le_trans (Real.log_le_log (by exact_mod_cast sqfullRad130_pos _) (by exact_mod_cast hdvd_sq)) hW_sq
    exact card_primes_le_four_W_div_logW
      (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1) hsq_ab hW_100
  have hα_cop_Q0 : ∀ k : Fin s, Nat.Coprime (α k) Q₀ :=
    fun k => hcop_Q0.coprime_dvd_left (hα_dvd k)
  let G : ℝ := min (Real.log (A : ℝ) / 4) (Real.log (Q₀ : ℝ) / 2)
  let M_ρ : ℕ := ⌊(Q₀ : ℝ) * Real.exp (-G)⌋₊
  let J : ℕ := ⌊Real.sqrt (A : ℝ) / (2 * ((32 * (8 * m) ^ 2 : ℕ) : ℝ))⌋₊
  obtain ⟨hG_ge, hMρ_pos, hMρ_lt, hMρ_ub, hJ_pos, hJ_sqrt, h2MfJ_lt_A, h16mJ_le_A, hfejer_imply⟩ :=
    pigeonhole_and_fejer_bounds_130 hW_100 hlogW hlog2W hm_20000 hm_hi hm_lo h4096_bd h64M_bd
      hX_106 hX_lo hX_hi hlog_div_ge hlogH_le_2 hH_10 hQ0_pos hQ0_lo hA_pos hA_lo hA_hi
      hs_ub rfl rfl rfl
  let f_vec : ℕ → Fin s → ℤ := fun j k => ⌊(j : ℝ) * (e_vec k : ℝ) / (A : ℝ) + 1 / 2⌋
  let num_j : ℕ → ℕ := fun j => ∏ k : Fin s, (α k) ^ (f_vec j k).toNat
  let den_j : ℕ → ℕ := fun j => ∏ k : Fin s, (α k) ^ (-f_vec j k).toNat
  obtain ⟨H_set, ρ_of, hH_ne, hH_sub, hρ_sub, hH_pig, hH_box, hH_cong⟩ :=
    exists_pigeonhole_Q_unit_fiber (by omega : 1 ≤ m) hJ_pos hMρ_pos hMρ_lt α hα_cop_Q0 e_vec hA_pos
  have hH_card_pos : 1 ≤ H_set.card := Finset.card_pos.mpr hH_ne
  have hH_card_le_J : H_set.card ≤ J := by
    have hsub_Icc : H_set ⊆ Finset.Icc 1 J := fun j hj => Finset.mem_Icc.mpr (hH_sub j hj)
    have hcard_le := Finset.card_le_card hsub_Icc
    simpa [Nat.card_Icc] using hcard_le
  have hN_big := hfejer_imply H_set.card hH_card_pos hH_card_le_J hH_pig
  obtain ⟨q, hq_mem, hq_hit⟩ :=
    exists_prime_hit_all_buckets_130 (by omega : 2 ≤ 8 * m) hA_pos hX_106 H_set hH_ne hH_sub
      h2MfJ_lt_A hN_big
  rcases Finset.mem_filter.mp hq_mem with ⟨hq_Icc, hq_prime⟩
  rcases Finset.mem_Icc.mp hq_Icc with ⟨hq_lo, hq_hi⟩
  have hq2 : 2 ≤ q := hq_prime.two_le
  have h32q_ge_d1 : d + 1 ≤ 32 * q := by omega
  have hq_le_d : q ≤ d := by omega
  obtain ⟨j_star, j_sel, v, hj_star_mem, hj_sel_mem, hv_mod, hv_bound, hv_approx⟩ :=
    arc_buckets_to_slab_vectors (by omega : 2 ≤ m) hq2 hA_pos h16mJ_le_A H_set hH_sub hq_hit
  let g : ℕ := Nat.gcd (ρ_of j_star) Q₀
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right _ hQ0_pos
  have hg_dvd_Q0 : g ∣ Q₀ := Nat.gcd_dvd_right _ _
  have hg_dvd_ρs : g ∣ ρ_of j_star := Nat.gcd_dvd_left _ _
  let Q : ℕ := Q₀ / g
  let ρ_star : ℕ := ρ_of j_star / g
  let ρ : Fin m → ℕ := fun i => ρ_of (j_sel i) / g
  have hgQ_eq : g * Q = Q₀ := Nat.mul_div_cancel' hg_dvd_Q0
  have hgρs_eq : g * ρ_star = ρ_of j_star := Nat.mul_div_cancel' hg_dvd_ρs
  have hQ_dvd_Q0 : Q ∣ Q₀ := ⟨g, by rw [mul_comm]; exact hgQ_eq.symm⟩
  have hρ_star_cop : Nat.Coprime ρ_star Q := Nat.coprime_div_gcd_div_gcd hg_pos
  have hρ_star_pos : 1 ≤ ρ_star := by
    have h1 := (hρ_sub j_star hj_star_mem).1
    rcases Nat.eq_zero_or_pos ρ_star with h0 | hpos
    · rw [h0, mul_zero] at hgρs_eq; linarith only [h1, hgρs_eq]
    · exact hpos
  have hnum_cop_Q0 : ∀ j : ℕ, Nat.Coprime (num_j j) Q₀ :=
    fun j => Nat.Coprime.prod_left fun k _ => (hα_cop_Q0 k).pow_left _
  have hden_cop_Q0 : ∀ j : ℕ, Nat.Coprime (den_j j) Q₀ :=
    fun j => Nat.Coprime.prod_left fun k _ => (hα_cop_Q0 k).pow_left _
  have hg_dvd_ρi : ∀ i : Fin m, g ∣ ρ_of (j_sel i) := by
    intro i
    have hcong_i := hH_cong (j_sel i) (hj_sel_mem i) j_star hj_star_mem
    have hg_z_Q0 : (g : ℤ) ∣ (Q₀ : ℤ) := Int.ofNat_dvd.mpr hg_dvd_Q0
    have hg_z_diff : (g : ℤ) ∣ ((ρ_of (j_sel i) * num_j (j_sel i) * den_j j_star : ℕ) : ℤ) -
        ((ρ_of j_star * num_j j_star * den_j (j_sel i) : ℕ) : ℤ) := dvd_trans hg_z_Q0 hcong_i
    have hg_z_2 : (g : ℤ) ∣ ((ρ_of j_star * num_j j_star * den_j (j_sel i) : ℕ) : ℤ) := by
      refine Int.ofNat_dvd.mpr ?_
      rw [mul_assoc]
      exact dvd_mul_of_dvd_left hg_dvd_ρs _
    have hg_z_1 : (g : ℤ) ∣ ((ρ_of (j_sel i) * num_j (j_sel i) * den_j j_star : ℕ) : ℤ) := by
      have := dvd_add hg_z_diff hg_z_2
      rwa [sub_add_cancel] at this
    have hg_nat_1 : g ∣ ρ_of (j_sel i) * (num_j (j_sel i) * den_j j_star) := by
      rw [← mul_assoc]; exact Int.ofNat_dvd.mp hg_z_1
    have hcop_g : g.Coprime (num_j (j_sel i) * den_j j_star) :=
      ((hnum_cop_Q0 (j_sel i)).coprime_dvd_right hg_dvd_Q0).symm.mul_right
        ((hden_cop_Q0 j_star).coprime_dvd_right hg_dvd_Q0).symm
    exact hcop_g.dvd_of_dvd_mul_right hg_nat_1
  have hgρi_eq : ∀ i : Fin m, g * ρ i = ρ_of (j_sel i) :=
    fun i => Nat.mul_div_cancel' (hg_dvd_ρi i)
  have hρ_pos : ∀ i : Fin m, 1 ≤ ρ i := by
    intro i
    have h1 := (hρ_sub (j_sel i) (hj_sel_mem i)).1
    have heq := hgρi_eq i
    rcases Nat.eq_zero_or_pos (ρ i) with h0 | hpos
    · rw [h0, mul_zero] at heq; linarith only [h1, heq]
    · exact hpos
  have hg_rpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
  have hQ_expG : Real.exp G ≤ (Q : ℝ) := by
    have hg_le_Mρ : (g : ℝ) ≤ (M_ρ : ℝ) := by
      have h1 : g ≤ ρ_of j_star := Nat.le_of_dvd (hρ_sub j_star hj_star_mem).1 hg_dvd_ρs
      have h2 := (hρ_sub j_star hj_star_mem).2
      exact_mod_cast le_trans h1 h2
    have h1 : (g : ℝ) ≤ (g : ℝ) * (Q : ℝ) * Real.exp (-G) := by
      have hgQ_r : (g : ℝ) * (Q : ℝ) = (Q₀ : ℝ) := by exact_mod_cast hgQ_eq
      rw [hgQ_r]; exact le_trans hg_le_Mρ hMρ_ub
    have h2 : (g : ℝ) * Real.exp G ≤ (g : ℝ) * (Q : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos G).le
      rw [mul_assoc _ (Real.exp (-G)), ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
      exact hmul
    exact le_of_mul_le_mul_left h2 hg_rpos
  have hQ_ge2 : 2 ≤ Q := by
    have hE_pos : 0 < W / (m : ℝ) := div_pos hW_pos (by exact_mod_cast (by omega : 0 < m))
    have hG_ge1 : 1 ≤ G := by
      have hm_le_W : (m : ℝ) ≤ W := by linarith [log_le_half_self_130 hW_pos]
      have hE_ge1 : 1 ≤ W / (m : ℝ) := (one_le_div (by exact_mod_cast (by omega : 0 < m))).mpr hm_le_W
      linarith
    have h2_le_Q : (2 : ℝ) ≤ (Q : ℝ) :=
      le_trans (by linarith [Real.add_one_le_exp G]) hQ_expG
    exact_mod_cast h2_le_Q
  have hQ_rpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hG_le_logQ : G ≤ Real.log (Q : ℝ) := by
    have h1 := Real.log_le_log (Real.exp_pos G) hQ_expG
    rwa [Real.log_exp] at h1
  let t : ℝ := Real.log (Q : ℝ) - G
  have ht_nn : 0 ≤ t := by dsimp only [t]; linarith
  have hρ_le_exp : ∀ n : ℕ, (g : ℝ) * (n : ℝ) ≤ (M_ρ : ℝ) → (n : ℝ) ≤ Real.exp t := by
    intro n hn
    have h1 : (g : ℝ) * (n : ℝ) ≤ (g : ℝ) * (Q : ℝ) * Real.exp (-G) := by
      have hgQ_r : (g : ℝ) * (Q : ℝ) = (Q₀ : ℝ) := by exact_mod_cast hgQ_eq
      rw [hgQ_r]; exact le_trans hn hMρ_ub
    have h2 : (n : ℝ) ≤ (Q : ℝ) * Real.exp (-G) := by
      have h1' : (g : ℝ) * (n : ℝ) ≤ (g : ℝ) * ((Q : ℝ) * Real.exp (-G)) := by linarith
      exact le_of_mul_le_mul_left h1' hg_rpos
    have hexp_t : (Q : ℝ) * Real.exp (-G) = Real.exp t := by
      dsimp only [t]; rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hQ_rpos]
    linarith
  have hρ_star_le : (ρ_star : ℝ) ≤ Real.exp t :=
    hρ_le_exp ρ_star (by exact_mod_cast (hgρs_eq.le.trans (hρ_sub j_star hj_star_mem).2))
  have hρ_le : ∀ i : Fin m, (ρ i : ℝ) ≤ Real.exp t := fun i =>
    hρ_le_exp (ρ i) (by exact_mod_cast ((hgρi_eq i).le.trans (hρ_sub (j_sel i) (hj_sel_mem i)).2))
  have ht_ub : t ≤ 5 * W := by
    have hQ_le_Q0 : (Q : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast Nat.le_of_dvd hQ0_pos hQ_dvd_Q0
    have hlogQ_le : Real.log (Q : ℝ) ≤ Real.log (Q₀ : ℝ) := Real.log_le_log hQ_rpos hQ_le_Q0
    have hG_nn : 0 ≤ G := by
      have hE_pos : 0 < W / (m : ℝ) := div_pos hW_pos (by exact_mod_cast (by omega : 0 < m))
      linarith
    dsimp only [t]; linarith
  let z : ℚ := -(a : ℚ) / (b : ℚ)
  have hz0 : z ≠ 0 := div_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega)))
    (Nat.cast_ne_zero.mpr (by omega))
  have hz1 : z ≠ 1 := by
    intro h1
    have hb_qpos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr (by omega)
    have ha_qpos : (0 : ℚ) < (a : ℚ) := Nat.cast_pos.mpr (by omega)
    have hneg : z < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr ha_qpos) hb_qpos
    linarith
  have hQq_dvd_c : Q ^ q ∣ c :=
    dvd_trans (pow_dvd_pow_of_dvd hQ_dvd_Q0 q)
      (dvd_trans (Nat.pow_dvd_pow Q₀ hq_le_d) hQ0_dvd)
  let c_quot : ℕ := c / Q ^ q
  let z_num : ℤ := -(c_quot : ℤ)
  have hz_cop : Nat.Coprime b Q :=
    (hcop_Q0.coprime_dvd_left (dvd_mul_left b a)).coprime_dvd_right hQ_dvd_Q0
  have hz_cong : z - 1 = (z_num : ℚ) * (Q : ℚ) ^ q / (b : ℚ) := by
    have hc_eq : c_quot * Q ^ q = c := Nat.div_mul_cancel hQq_dvd_c
    have hc_q : (c_quot : ℚ) * (Q : ℚ) ^ q = (c : ℚ) := by exact_mod_cast hc_eq
    have habc_q : (a : ℚ) + (b : ℚ) = (c : ℚ) := by exact_mod_cast habc
    have hb_qne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hz_num_q : (z_num : ℚ) = -(c_quot : ℚ) := by dsimp only [z_num]; push_cast; rfl
    dsimp only [z]
    rw [hz_num_q]
    field_simp [hb_qne]
    linarith only [hc_q, habc_q]
  let g_vec : Fin m → Fin s → ℤ := fun i k => f_vec (j_sel i) k - f_vec j_star k
  let w : Fin m → ℚ := fun i => ∏ k : Fin s, ((α k : ℚ) ^ (g_vec i k))
  have hw0 : ∀ i : Fin m, w i ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (Nat.cast_ne_zero.mpr (hα_prime k).ne_zero)
  let w_num : Fin m → ℤ := fun i => ((num_j (j_sel i) * den_j j_star : ℕ) : ℤ)
  let w_den : Fin m → ℕ := fun i => den_j (j_sel i) * num_j j_star
  have hw_den_pos : ∀ i : Fin m, 1 ≤ w_den i := fun i =>
    Nat.mul_pos (Finset.prod_pos fun k _ => pow_pos (hα_prime k).pos _)
      (Finset.prod_pos fun k _ => pow_pos (hα_prime k).pos _)
  have hw_cop : ∀ i : Fin m, Nat.Coprime (w_den i) Q := fun i =>
    ((hden_cop_Q0 (j_sel i)).mul_left (hnum_cop_Q0 j_star)).coprime_dvd_right hQ_dvd_Q0
  have hnum_den_rat : ∀ j : ℕ, (∏ k : Fin s, ((α k : ℚ) ^ (f_vec j k))) =
      (num_j j : ℚ) / (den_j j : ℚ) := by
    intro j
    have hterm : ∀ k : Fin s, ((α k : ℚ) ^ (f_vec j k)) =
        ((α k : ℚ) ^ (f_vec j k).toNat) / ((α k : ℚ) ^ (-f_vec j k).toNat) := by
      intro k
      have hα_ne : (α k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hα_prime k).ne_zero
      have hexp : f_vec j k = ((f_vec j k).toNat : ℤ) - ((-f_vec j k).toNat : ℤ) := by omega
      conv_lhs => rw [hexp, zpow_sub₀ hα_ne, zpow_natCast, zpow_natCast]
    simp_rw [hterm, div_eq_mul_inv]
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    have h1 : (∏ k : Fin s, ((α k : ℚ) ^ (f_vec j k).toNat)) = (num_j j : ℚ) := by
      dsimp only [num_j]; push_cast; rfl
    have h2 : (∏ k : Fin s, ((α k : ℚ) ^ (-f_vec j k).toNat)) = (den_j j : ℚ) := by
      dsimp only [den_j]; push_cast; rfl
    rw [h1, h2, ← div_eq_mul_inv]
  have hw_eq : ∀ i : Fin m, w i = (w_num i : ℚ) / (w_den i : ℚ) := by
    intro i
    have hsplit : w i = (∏ k : Fin s, ((α k : ℚ) ^ (f_vec (j_sel i) k))) /
        (∏ k : Fin s, ((α k : ℚ) ^ (f_vec j_star k))) := by
      dsimp only [w, g_vec]
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      exact zpow_sub₀ (Nat.cast_ne_zero.mpr (hα_prime k).ne_zero) _ _
    rw [hsplit, hnum_den_rat (j_sel i), hnum_den_rat j_star]
    dsimp only [w_num, w_den]
    push_cast
    have hd1 : (den_j (j_sel i) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Finset.prod_pos fun k _ => pow_pos (hα_prime k).pos _).ne'
    have hd2 : (den_j j_star : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Finset.prod_pos fun k _ => pow_pos (hα_prime k).pos _).ne'
    have hn2 : (num_j j_star : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Finset.prod_pos fun k _ => pow_pos (hα_prime k).pos _).ne'
    field_simp [hd1, hd2, hn2]
  have hQ_dvd_cong : ∀ i : Fin m,
      (Q : ℤ) ∣ ((ρ i : ℤ) * w_num i - (ρ_star : ℤ) * (w_den i : ℤ)) := by
    intro i
    have hcong := hH_cong (j_sel i) (hj_sel_mem i) j_star hj_star_mem
    obtain ⟨k_int, hk_eq⟩ := hcong
    refine ⟨k_int, ?_⟩
    have hg_ne0 : (g : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
    apply mul_left_cancel₀ hg_ne0
    have hgQ_z : (g : ℤ) * (Q : ℤ) = (Q₀ : ℤ) := by exact_mod_cast hgQ_eq
    have hgρs_z : (g : ℤ) * (ρ_star : ℤ) = (ρ_of j_star : ℤ) := by exact_mod_cast hgρs_eq
    have hgρi_z : (g : ℤ) * (ρ i : ℤ) = (ρ_of (j_sel i) : ℤ) := by exact_mod_cast hgρi_eq i
    have hlhs : (g : ℤ) * ((ρ i : ℤ) * w_num i - (ρ_star : ℤ) * (w_den i : ℤ)) =
        ((ρ_of (j_sel i) * num_j (j_sel i) * den_j j_star : ℕ) : ℤ) -
          ((ρ_of j_star * num_j j_star * den_j (j_sel i) : ℕ) : ℤ) := by
      dsimp only [w_num, w_den]; push_cast
      calc (g : ℤ) * ((ρ i : ℤ) * ((num_j (j_sel i) : ℤ) * (den_j j_star : ℤ)) -
              (ρ_star : ℤ) * ((den_j (j_sel i) : ℤ) * (num_j j_star : ℤ)))
          = ((g : ℤ) * (ρ i : ℤ)) * (num_j (j_sel i) : ℤ) * (den_j j_star : ℤ) -
              ((g : ℤ) * (ρ_star : ℤ)) * (num_j j_star : ℤ) * (den_j (j_sel i) : ℤ) := by ring
        _ = (ρ_of (j_sel i) : ℤ) * (num_j (j_sel i) : ℤ) * (den_j j_star : ℤ) -
              (ρ_of j_star : ℤ) * (num_j j_star : ℤ) * (den_j (j_sel i) : ℤ) := by
            rw [hgρi_z, hgρs_z]
    rw [hlhs, hk_eq, ← hgQ_z]; ring
  let f_num : Fin m → ℤ := fun i => (hQ_dvd_cong i).choose
  have hf_cong : ∀ i : Fin m,
      (ρ i : ℚ) * w i - (ρ_star : ℚ) = (f_num i : ℚ) * (Q : ℚ) / (w_den i : ℚ) := by
    intro i
    have hdiv_eq : (ρ i : ℤ) * w_num i - (ρ_star : ℤ) * (w_den i : ℤ) = (Q : ℤ) * f_num i :=
      (hQ_dvd_cong i).choose_spec
    have hdiv_q : (ρ i : ℚ) * (w_num i : ℚ) - (ρ_star : ℚ) * (w_den i : ℚ) =
        (Q : ℚ) * (f_num i : ℚ) := by exact_mod_cast hdiv_eq
    have hwd_ne : (w_den i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hw_den_pos i; omega)
    rw [hw_eq i]
    field_simp [hwd_ne]
    linarith [hdiv_q]
  have hbox_close : ∀ i : Fin m, ∀ k : Fin s,
      |((f_vec (j_sel i) k : ℝ) - (j_sel i : ℝ) * (e_vec k : ℝ) / (A : ℝ)) -
        ((f_vec j_star k : ℝ) - (j_star : ℝ) * (e_vec k : ℝ) / (A : ℝ))| ≤ 1 / (m : ℝ) :=
    fun i k => hH_box (j_sel i) (hj_sel_mem i) j_star hj_star_mem k
  let K : ℕ := (m + 1) * q + q
  let X_max : ℕ := 4 + ⌈(K : ℝ) / Real.sqrt (A : ℝ)⌉₊
  let B_max : ℝ := (c : ℝ) ^ 16 *
    Real.exp (2 * ((K / m + 1 : ℕ) : ℝ) * W + 2 * (X_max : ℝ) * L_R)
  obtain ⟨b_val, γ_num, hγ_ne, hB_ge1, hlogB_ub, hb_eq, hb_bound⟩ :=
    slab_denominator_clearing_and_height ha hb habc (by omega : 2 ≤ m) hq2 hA_pos
      ha_sf_pos hb_sf_pos hab_sf_le hW_sq hW_pos.le hLR_rad (by linarith)
      α hα_prime e_vec hprod_sq hprod_ab_le hz_rat
      j_star j_sel v (hH_sub j_star hj_star_mem) (fun i => hH_sub (j_sel i) (hj_sel_mem i))
      hJ_sqrt hv_approx f_vec hbox_close
  have haK_pos : 1 ≤ a ^ K := one_le_pow₀ ha
  have haK_cop_Q : Nat.Coprime (a ^ K) Q :=
    ((hcop_Q0.coprime_dvd_left (dvd_mul_right a b)).coprime_dvd_right hQ_dvd_Q0).pow_left K
  have hdet_ineq := slab_height_determinant_inequality
    (by omega : 2 ≤ m) hq_prime hQ_ge2 v hv_mod hv_bound
    z hz0 hz1 z_num b hb1 hz_cop hz_cong
    w hw0 w_num w_den hw_den_pos hw_cop hw_eq
    ρ_star ρ hρ_star_pos hρ_pos hρ_star_cop f_num hf_cong
    t B_max ht_nn hB_ge1 hρ_star_le hρ_le
    b_val γ_num (a ^ K) hγ_ne haK_pos haK_cop_Q hb_eq hb_bound
  dsimp only at hdet_ineq
  set E : ℝ := W / (m : ℝ)
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hq_rpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hD_rpos : (0 : ℝ) < (((m + 1) * q : ℕ) : ℝ) :=
    by exact_mod_cast (Nat.mul_pos (by omega) (by omega))
  have hE_pos : 0 < E := div_pos hW_pos hm_rpos
  have hE_ge1 : 1 ≤ E := by
    dsimp only [E]
    rw [one_le_div hm_rpos]
    linarith [log_le_half_self_130 hW_pos]
  have hlhs_eq : (Real.log (Q : ℝ) - t) / 2 = G / 2 := by dsimp only [t]; ring
  have hKm1_le_3q : K / m + 1 ≤ 3 * q := by
    have h2m : 2 ≤ m := le_trans (by norm_num) hm_20000
    have hK_le : K ≤ m * (2 * q) := by
      dsimp only [K]
      calc (m + 1) * q + q = m * q + 2 * q := by ring
        _ ≤ m * q + m * q := Nat.add_le_add_left (Nat.mul_le_mul_right q h2m) _
        _ = m * (2 * q) := by ring
    have hdiv : K / m ≤ 2 * q := Nat.div_le_of_le_mul hK_le
    have h1_le_q : 1 ≤ q := le_trans (by norm_num) hq2
    calc K / m + 1 ≤ 2 * q + q := Nat.add_le_add hdiv h1_le_q
      _ = 3 * q := by ring
  have hsf_term_le : 2 * (X_max : ℝ) * L_R / (((m + 1) * q : ℕ) : ℝ) ≤ 2 * E :=
    squarefree_slab_term_le (by omega) hq2 hA_pos (by omega : X ≤ 16 * q)
      hW_pos hLR_ge1 hE_ge1 rfl rfl hexp_ge_10000W hgt hX_lo hA_lo
  have hlogB_div_D : Real.log B_max / (((m + 1) * q : ℕ) : ℝ) ≤ 1544 * E := by
    have hH_le_96qW : H ≤ 96 * (q : ℝ) * W := by
      have h32q_r : (d : ℝ) + 1 ≤ 32 * (q : ℝ) := by exact_mod_cast h32q_ge_d1
      nlinarith only [hd_hi, h32q_r, hW_pos]
    have hKm1_r : ((K / m + 1 : ℕ) : ℝ) ≤ 3 * (q : ℝ) := by exact_mod_cast hKm1_le_3q
    have hpart1 : (16 * H + 2 * ((K / m + 1 : ℕ) : ℝ) * W) / (((m + 1) * q : ℕ) : ℝ) ≤ 1542 * E := by
      have hnum_le : 16 * H + 2 * ((K / m + 1 : ℕ) : ℝ) * W ≤ 1542 * (q : ℝ) * W := by
        nlinarith only [hH_le_96qW, hKm1_r, hW_pos]
      have hmq_le_D : (m : ℝ) * (q : ℝ) ≤ (((m + 1) * q : ℕ) : ℝ) := by
        push_cast; linarith only [hq_rpos]
      rw [div_le_iff₀ hD_rpos]
      have h1542 : 1542 * E * ((m : ℝ) * (q : ℝ)) = 1542 * (q : ℝ) * W := by
        dsimp only [E]; field_simp [hm_rpos.ne']
      have hmul : 1542 * E * ((m : ℝ) * (q : ℝ)) ≤ 1542 * E * (((m + 1) * q : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hmq_le_D (by positivity)
      linarith only [hnum_le, h1542, hmul]
    have hdiv_ub : Real.log B_max / (((m + 1) * q : ℕ) : ℝ) ≤
        (16 * H + 2 * ((K / m + 1 : ℕ) : ℝ) * W) / (((m + 1) * q : ℕ) : ℝ) +
        2 * (X_max : ℝ) * L_R / (((m + 1) * q : ℕ) : ℝ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hlogB_ub hD_rpos.le
    linarith only [hdiv_ub, hpart1, hsf_term_le]
  have ht_div_m1 : t / ((m : ℝ) + 1) ≤ 5 * E := by
    rw [div_le_iff₀ (by positivity)]
    have hmE : 5 * E * (m : ℝ) = 5 * W := by dsimp only [E]; field_simp [hm_rpos.ne']
    nlinarith only [ht_ub, hmE, hE_pos]
  linarith only [hdet_ineq, hlhs_eq, hG_ge, hlogB_div_D, ht_div_m1, h2m_bd, hE_pos]


end Mahler1933RadicalAux

theorem Mahler1933RadicalAux.height_bound : (by
  classical
  exact
    let log₂ (x : ℝ) := Real.log (max 3 (Real.log x))
    let log₃ (x : ℝ) := Real.log (max 3 (log₂ x))
    ∃ C : ℝ, 0 < C ∧ ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a.Coprime b → a+b=c →
      let m := a*b*c
      let R : ℕ := m.primeFactors.prod id
      let S : ℕ := (m.primeFactors.filter (fun p => 2 ≤ m.factorization p)).prod id
      Real.log (c : ℝ) ≤ Real.exp (C * Real.log ((S : ℝ)+2) *
        (log₃ ((S : ℝ)+2) / log₂ ((S : ℝ)+2))) * (Real.log ((R : ℝ)+2))^3) := by
  classical
  dsimp only
  let W₀ : ℝ := Real.exp 40000
  have hW0_pos : 0 < W₀ := Real.exp_pos 40000
  have hlog3_gt1 : 1 < Real.log 3 := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h1 := Real.log_lt_log (Real.exp_pos 1) he3
    rwa [Real.log_exp] at h1
  let C : ℝ := 40000 * 40000 * W₀
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, ?_⟩
  intro a b c ha hb hcop habc
  let m_prod := a * b * c
  let R : ℕ := m_prod.primeFactors.prod id
  let S : ℕ := (m_prod.primeFactors.filter (fun p => 2 ≤ m_prod.factorization p)).prod id
  let log₂ : ℝ → ℝ := fun x => Real.log (max 3 (Real.log x))
  let log₃ : ℝ → ℝ := fun x => Real.log (max 3 (log₂ x))
  let W : ℝ := max (Real.log ((S : ℝ) + 2)) W₀
  have hR_eq : R = Mahler1933RadicalAux.rad130 (a * b * c) := rfl
  have hS_eq : S = Mahler1933RadicalAux.sqfullRad130 (a * b * c) := rfl
  have hord_bound : Real.log (c : ℝ) ≤
      Real.exp (40000 * (W * Real.log (Real.log W) / Real.log W)) *
        (Real.log ((R : ℝ) + 2)) ^ (3 : ℕ) := by
    rcases le_total a b with hab | hba
    · exact Mahler1933RadicalAux.single_log3_squarefull_ordered_bound ha hab hcop habc
    · have hmul_comm : b * a * c = a * b * c := by ring
      have hb_ord := Mahler1933RadicalAux.single_log3_squarefull_ordered_bound
        hb hba hcop.symm (by omega : b + a = c)
      dsimp only at hb_ord
      rwa [hmul_comm] at hb_ord
  have hS_pos_nat : 1 ≤ S := by
    rw [hS_eq]; exact Mahler1933RadicalAux.sqfullRad130_pos _
  have hS2_ge3 : (3 : ℝ) ≤ (S : ℝ) + 2 := by
    have : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS_pos_nat
    linarith
  have hlogS2_ge1 : 1 ≤ Real.log ((S : ℝ) + 2) := by
    have h1 := Real.log_le_log (by norm_num) hS2_ge3
    linarith
  have hlog2S_pos : 0 < log₂ ((S : ℝ) + 2) := by
    dsimp only [log₂]
    have : Real.log 3 ≤ Real.log (max 3 (Real.log ((S : ℝ) + 2))) :=
      Real.log_le_log (by norm_num) (le_max_left 3 _)
    linarith
  have hlog3S_ge1 : 1 ≤ log₃ ((S : ℝ) + 2) := by
    dsimp only [log₃]
    have : Real.log 3 ≤ Real.log (max 3 (log₂ ((S : ℝ) + 2))) :=
      Real.log_le_log (by norm_num) (le_max_left 3 _)
    linarith
  have hLR_nn : 0 ≤ Real.log ((R : ℝ) + 2) :=
    Real.log_nonneg (by
      have : (1 : ℝ) ≤ (R : ℝ) := by
        rw [hR_eq]; exact_mod_cast Mahler1933RadicalAux.rad130_pos _
      linarith)
  refine le_trans hord_bound (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (pow_nonneg hLR_nn 3))
  rcases le_or_gt (Real.log ((S : ℝ) + 2)) W₀ with hsmall | hlarge
  · have hW_eq : W = W₀ := max_eq_right hsmall
    have hlogW0 : Real.log W₀ = 40000 := Real.log_exp 40000
    have hlhs_le : 40000 * (W * Real.log (Real.log W) / Real.log W) ≤ 40000 * W₀ := by
      rw [hW_eq, hlogW0]
      have hlog40k : Real.log 40000 ≤ 40000 :=
        le_trans (Mahler1933RadicalAux.log_le_half_self_130 (by norm_num)) (by norm_num)
      have hcancel : 40000 * (W₀ * Real.log 40000 / 40000) = W₀ * Real.log 40000 := by ring
      rw [hcancel]
      nlinarith only [hlog40k, hW0_pos]
    have hW0_ge3 : (3 : ℝ) ≤ W₀ := by linarith [Real.add_one_le_exp 40000]
    have hlog2S_ub : log₂ ((S : ℝ) + 2) ≤ 40000 := by
      dsimp only [log₂]
      rw [← hlogW0]
      exact Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_left 3 _))
        (max_le hW0_ge3 hsmall)
    have hrhs_lb : (1 : ℝ) / 40000 ≤ Real.log ((S : ℝ) + 2) * (log₃ ((S : ℝ) + 2) / log₂ ((S : ℝ) + 2)) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by norm_num) hlog2S_pos]
      have hprod_ge : 1 ≤ Real.log ((S : ℝ) + 2) * log₃ ((S : ℝ) + 2) := by
        nlinarith only [hlogS2_ge1, hlog3S_ge1]
      nlinarith only [hprod_ge, hlog2S_ub, hlog2S_pos]
    have h40k_eq : 40000 * W₀ = C * ((1 : ℝ) / 40000) := by dsimp only [C]; ring
    calc 40000 * (W * Real.log (Real.log W) / Real.log W)
        ≤ 40000 * W₀ := hlhs_le
      _ = C * ((1 : ℝ) / 40000) := h40k_eq
      _ ≤ C * (Real.log ((S : ℝ) + 2) * (log₃ ((S : ℝ) + 2) / log₂ ((S : ℝ) + 2))) :=
          mul_le_mul_of_nonneg_left hrhs_lb hC_pos.le
      _ = C * Real.log ((S : ℝ) + 2) * (log₃ ((S : ℝ) + 2) / log₂ ((S : ℝ) + 2)) := by ring
  · have hW_eq : W = Real.log ((S : ℝ) + 2) := max_eq_left hlarge.le
    have hW0_ge3 : (3 : ℝ) ≤ W₀ := by linarith [Real.add_one_le_exp 40000]
    have hlog2S_eq : log₂ ((S : ℝ) + 2) = Real.log W := by
      dsimp only [log₂]
      rw [hW_eq, max_eq_right (le_trans hW0_ge3 hlarge.le)]
    have hlogW_ge : 40000 ≤ Real.log W := by
      have h1 := Real.log_le_log hW0_pos (le_max_right (Real.log ((S : ℝ) + 2)) W₀)
      rwa [Real.log_exp] at h1
    have hlog3S_eq : log₃ ((S : ℝ) + 2) = Real.log (Real.log W) := by
      dsimp only [log₃]
      rw [hlog2S_eq, max_eq_right (by linarith : (3 : ℝ) ≤ Real.log W)]
    change 40000 * (W * Real.log (Real.log W) / Real.log W) ≤
      C * Real.log ((S : ℝ) + 2) * (log₃ ((S : ℝ) + 2) / log₂ ((S : ℝ) + 2))
    rw [← hW_eq, hlog2S_eq, hlog3S_eq]
    have h40k_le_C : 40000 ≤ C := by
      dsimp only [C]
      have hW0_ge1 : 1 ≤ W₀ := by linarith [Real.add_one_le_exp 40000]
      nlinarith
    have hfrac_nn : 0 ≤ W * Real.log (Real.log W) / Real.log W := by
      have hW_pos : 0 < W := lt_of_lt_of_le hW0_pos (le_max_right _ _)
      have hlog2W_nn : 0 ≤ Real.log (Real.log W) := Real.log_nonneg (by linarith)
      exact div_nonneg (mul_nonneg hW_pos.le hlog2W_nn) (by linarith)
    have hrew : C * W * (Real.log (Real.log W) / Real.log W) =
        C * (W * Real.log (Real.log W) / Real.log W) := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right h40k_le_C hfrac_nn
