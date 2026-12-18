import Conjectures.Erdos.Beal16PastenSimplexDeterminant.PrimeSelect
import Conjectures.Erdos.Beal16PastenSimplexDeterminant.Height
import Conjectures.Erdos.Beal16PastenSimplexDeterminant.Determinant

/- SPDX-License-Identifier: Apache-2.0
Adapted from shuxuanxu, Conjectures.Goldbach.Mahler1933SUnitEquationFiniteness
(HeightBound, SlabEstimates, 19f5d0f17), based on laoshucike 8300ef3e and
Miyamoto-Renya/ABC-RESEARCH 799aa19f. Adaptations for OurGoldbachProofs
Manuscript 16: variable boxes, dyadic selection, signed heights and sharp constants. -/

open Pasten16
open Mahler1933RadicalAux Nat Finset BigOperators Matrix

set_option maxHeartbeats 4000000 in
theorem Conjectures.Erdos.Beal16PastenSimplexDeterminant : ((∀ d : ℕ, 1000 ≤ d →
  let P : Finset ℕ := (Finset.Ioc (d / 2) d).filter Nat.Prime
  0 < P.card ∧
  (Finset.univ.sum fun t : Fin d =>
    ‖((P.card : ℂ)⁻¹ *
      P.sum fun r =>
        Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (t.val : ℂ) / (d : ℂ)))‖ ^ 4)
    ≤ (10 : ℝ) ^ 28) →
∀ (a b c Q₀ d m k : ℕ) (g : Fin k → ℕ) (E : Fin k → ℤ) (b_box : Fin k → ℕ) (G : ℝ),
  1 ≤ a → 1 ≤ b → a + b = c → Nat.Coprime a b →
  2 ≤ Q₀ → 1000 ≤ d → 2 ≤ m →
  (∀ ℓ : Fin k, 2 ≤ g ℓ ∧ Nat.Coprime Q₀ (g ℓ) ∧ 1 ≤ b_box ℓ) →
  let U_pos : ℕ :=
    (Finset.univ.filter (fun ℓ : Fin k => 0 < E ℓ)).prod (fun ℓ => (g ℓ) ^ (E ℓ).natAbs)
  let U_neg : ℕ :=
    (Finset.univ.filter (fun ℓ : Fin k => E ℓ < 0)).prod (fun ℓ => (g ℓ) ^ (E ℓ).natAbs)
  ((Q₀ ^ d ∣ a ∧ U_pos = b ∧ U_neg = c) ∨
   (Q₀ ^ d ∣ b ∧ U_pos = a ∧ U_neg = c) ∨
   (Q₀ ^ d ∣ c ∧ U_pos = a ∧ U_neg = b)) →
  let B_box : ℝ := ((Finset.univ.prod b_box : ℕ) : ℝ)
  let Δ : ℝ := Finset.univ.sum (fun ℓ : Fin k => Real.log (g ℓ : ℝ) / (b_box ℓ : ℝ))
  0 < G → G ≤ Real.log (Q₀ : ℝ) →
  (10 : ℝ) ^ 54 * (m : ℝ) ^ 9 < (d : ℝ) * Real.exp (-G) / (6 * B_box) →
  ∃ (q Q : ℕ) (t h_S : ℝ),
    Nat.Prime q ∧ d / 2 < q ∧ q ≤ d ∧
    Q ∣ Q₀ ∧ 1 ≤ Q ∧ 0 ≤ t ∧ G + t = Real.log (Q : ℝ) ∧
    h_S ≤ (5 / 2 + 3 / (m : ℝ)) * Real.log (c : ℝ) +
      (((m + 2) * q : ℕ) : ℝ) * Δ ∧
    let D : ℕ := (m + 1) * q
    let B₀ : ℕ := (D - 1) / 2
    let σ : ℝ := 1 - ((m * B₀ : ℕ) : ℝ) / (((m + 1) * D : ℕ) : ℝ)
    σ * G ≤ h_S / (D : ℝ) + t / ((m + 1 : ℕ) : ℝ) +
      5 * ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m) := by
  classical
  intro selberg a b c Q₀ d m s α e_vec bins G ha hb habc _hcop hQ0 hd hm hα U_pos U_neg casesABC B_box Δ hG hGQ hbig
  have hα_pos : ∀ k, 0 < α k := fun k => lt_of_lt_of_le (by decide : 0 < 2) (hα k).1
  have hα_cop_Q0 : ∀ k, Nat.Coprime (α k) Q₀ := fun k => (hα k).2.1.symm
  have hbins : ∀ k, 1 ≤ bins k := fun k => (hα k).2.2
  have hp_eq : (∏ k, α k ^ (e_vec k).toNat) = U_pos := signs α e_vec
  have hn_eq : (∏ k, α k ^ (-e_vec k).toNat) = U_neg := by
    simpa only [neg_pos,Int.natAbs_neg,U_neg] using signs α (fun k => -e_vec k)
  have hp0 : 0 < U_pos := hp_eq ▸ Finset.prod_pos fun k _ => pow_pos (hα_pos k) _
  have hn0 : 0 < U_neg := hn_eq ▸ Finset.prod_pos fun k _ => pow_pos (hα_pos k) _
  have hQ0_pos : 0 < Q₀ := by omega
  obtain ⟨sign,part,hsign,hpart,hdiv,hrel,hple,hnle⟩ : ∃ (sign : ℤ) (part : ℕ),
      |sign| = 1 ∧ 0 < part ∧ Q₀^d ∣ part ∧ sign * (U_pos:ℤ) - U_neg = -(part:ℤ) ∧
      U_pos ≤ c ∧ U_neg ≤ c := by
    rcases casesABC with ⟨hh,he,hf⟩ | ⟨hh,he,hf⟩ | ⟨hh,he,hf⟩
    · exact ⟨1,a,by norm_num,ha,hh,by rw [one_mul]; omega,by omega,by omega⟩
    · exact ⟨1,b,by norm_num,hb,hh,by rw [one_mul]; omega,by omega,by omega⟩
    · exact ⟨-1,c,by norm_num,by omega,hh,by rw [neg_one_mul]; omega,by omega,by omega⟩
  let P := (Finset.Ioc (d / 2) d).filter Nat.Prime
  obtain ⟨hP,hmom⟩ := selberg d hd
  have hmpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hDelt : 0 ≤ Δ := Finset.sum_nonneg fun k _ => div_nonneg
    (Real.log_nonneg (by exact_mod_cast hα_pos k)) (Nat.cast_nonneg _)
  have hc : 1 ≤ (c:ℝ) := by exact_mod_cast (show 1 ≤ c by omega)
  have hlogc := Real.log_nonneg hc
  by_cases easy : m ≤ 4 ∨ G ≤ 5 * ((m+1:ℕ):ℝ) * (2:ℝ)^m
  · obtain ⟨prime,hprime⟩ := Finset.card_pos.mp hP
    obtain ⟨hmem,hpr⟩ := Finset.mem_filter.mp hprime
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ioc.mp hmem
    let rate : ℝ := 5/2+3/(m:ℝ)
    let cost := rate*Real.log c + (((m+2)*prime:ℕ):ℝ)*Δ
    have ht := sub_nonneg.mpr hGQ
    refine ⟨prime,Q₀,Real.log Q₀-G,cost,hpr,hlo,hhi,dvd_refl _,by omega,ht,by ring,le_rfl,?_⟩
    intro D B₀ σ
    have hp : 0 < prime := hpr.pos
    have hd' : (0:ℝ) < D := by unfold D; positivity
    have hcost : 0 ≤ cost := by unfold cost rate; positivity
    rcases easy with hsmall|hsmall
    · have hpartc : Q₀^d ≤ c := by
        rcases casesABC with ⟨hh,_,_⟩ | ⟨hh,_,_⟩ | ⟨hh,_,_⟩
        · exact (Nat.le_of_dvd ha hh).trans (by omega)
        · exact (Nat.le_of_dvd hb hh).trans (by omega)
        · exact Nat.le_of_dvd (by omega) hh
      have hheight := Real.log_le_log (Nat.cast_pos.mpr (pow_pos hQ0_pos d))
        (Nat.cast_le.mpr hpartc)
      rw [Nat.cast_pow,Real.log_pow] at hheight
      have hbase : (prime:ℝ)*G ≤ Real.log c := (mul_le_mul (Nat.cast_le.mpr hhi) hGQ hG.le (Nat.cast_nonneg _)).trans hheight
      have hpr4 : 4 ≤ prime := by omega
      have hcoef : σ * (D:ℝ) ≤ rate*prime := by
        have hhalf : D ≤ 2*B₀+2 := by unfold B₀; omega
        have hr : (D:ℝ) ≤ 2*B₀+2 := by exact_mod_cast hhalf
        have hx : (4:ℝ) ≤ prime := by exact_mod_cast hpr4
        unfold σ; unfold rate; push_cast
        unfold D at hr ⊢
        push_cast at hr ⊢
        interval_cases m <;> field_simp <;> norm_num at hr ⊢ <;> linarith only [hr,hx]
      have hgoal : σ * G ≤ cost / (D:ℝ) := by
        rw [le_div_iff₀ hd']
        unfold cost
        linarith only [mul_le_mul_of_nonneg_right hcoef hG.le,
          mul_le_mul_of_nonneg_left hbase (show 0 ≤ rate by unfold rate; positivity),
          show 0 ≤ (((m+2)*prime:ℕ):ℝ)*Δ by positivity]
      exact hgoal.trans ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
    · have hsig : σ ≤ 1 := sub_le_self _ (by positivity)
      exact (mul_le_of_le_one_left hG.le hsig).trans (hsmall.trans (le_add_of_nonneg_left (by positivity)))
  push Not at easy
  have hm5 : 5 ≤ m := easy.1
  let A := d
  let J := d/(64*m)
  let M_ρ := ⌊(Q₀:ℝ) * Real.exp (-G)⌋₊
  have hA_pos : 1 ≤ A := by unfold A; omega
  have hMρ_ub : (M_ρ:ℝ) ≤ (Q₀:ℝ) * Real.exp (-G) := Nat.floor_le (by positivity)
  have hMρ_lt : M_ρ < Q₀ := by
    have hlt := mul_lt_of_lt_one_right (show (0:ℝ) < Q₀ by positivity) (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hG))
    exact_mod_cast hMρ_ub.trans_lt hlt
  have hMρ_pos : 1 ≤ M_ρ := by
    apply Nat.le_floor
    rw [Nat.cast_one, Real.exp_neg,← div_eq_mul_inv,one_le_div (Real.exp_pos _)]
    exact (Real.exp_le_exp.mpr hGQ).trans_eq (Real.exp_log (by positivity))
  have hBnat : 1 ≤ ∏ k, bins k := by
    change 0 < ∏ k, bins k
    exact Finset.prod_pos fun k _ => hbins k
  have hB : 1 ≤ B_box := by unfold B_box; exact_mod_cast hBnat
  have hBpos : 0 < B_box := by linarith
  have hmain := (lt_div_iff₀ (by positivity)).mp hbig
  have hdlarge : 64*m ≤ d := by
    have hmp : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hmle : (m:ℝ) ≤ (m:ℝ)^9 := le_self_pow₀ hmp (by decide)
    have hle := mul_le_of_le_one_right (Nat.cast_nonneg d) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hG.le))
    have hmB := le_mul_of_one_le_right (show 0 ≤ (m:ℝ)^9 by positivity) hB
    have hh : 64*(m:ℝ) ≤ d := by linarith only [hmle,hmain,hmB,hle,hmpos]
    exact_mod_cast hh
  have hJ_pos : 1 ≤ J := (Nat.le_div_iff_mul_le (by positivity : 0 < 64*m)).mpr (by simpa using hdlarge)
  have hJsmall : 64*m*J ≤ d := Nat.mul_div_le _ _
  have h16mJ_le_A : 16*m*J ≤ A := by unfold A; nlinarith
  let f_vec : ℕ → Fin s → ℤ := fun j k => ⌊(j : ℝ) * (e_vec k : ℝ) / (A : ℝ) + 1 / 2⌋
  let num_j : ℕ → ℕ := fun j => ∏ k : Fin s, (α k) ^ (f_vec j k).toNat
  let den_j : ℕ → ℕ := fun j => ∏ k : Fin s, (α k) ^ (-f_vec j k).toNat
  obtain ⟨H_set, ρ_of, hH_ne, hH_sub, hρ_sub, hH_pig, hH_box, hH_cong⟩ :=
    chooseFiber bins hbins hJ_pos hMρ_pos hMρ_lt α hα_cop_Q0 e_vec hA_pos
  have hN : (10:ℝ)^51 * (m:ℝ)^8 < (H_set.card:ℝ) := by
    have hJlo : d ≤ 128*m*J := by
      have hh : d < (J+1)*(64*m) := (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self J)
      nlinarith
    have hJr : (d:ℝ) ≤ 128*m*(J:ℝ) := by exact_mod_cast hJlo
    have hMlo : (Q₀:ℝ)*Real.exp (-G) ≤ 2*(M_ρ:ℝ) := by
      have hl : (1:ℝ) ≤ M_ρ := by exact_mod_cast hMρ_pos
      have hu : (Q₀:ℝ)*Real.exp (-G) < (M_ρ:ℝ)+1 := Nat.lt_floor_add_one _
      linarith
    change (J:ℝ)*M_ρ ≤ (Q₀:ℝ)*B_box*H_set.card at hH_pig
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 256*(m:ℝ)*Q₀*B_box by positivity)
    linarith only [mul_lt_mul_of_pos_right hmain (show (0:ℝ)<Q₀ by positivity),
      mul_le_mul hJr hMlo (by positivity) (by positivity),
      mul_le_mul_of_nonneg_left hH_pig (show 0 ≤ 256*(m:ℝ) by positivity),
      show 0 < (m:ℝ)^9*Q₀*B_box by positivity]
  obtain ⟨q,hq_mem,hq_hit⟩ := primeHit (by omega : 1 ≤ d) hm5 P H_set hP
    (fun point hh => by have := Nat.mul_le_mul_left (64*m) (hH_sub point hh).2; nlinarith) hmom hN
  obtain ⟨hq_Ioc,hq_prime⟩ := Finset.mem_filter.mp hq_mem
  obtain ⟨hq_lo,hq_le_d⟩ := Finset.mem_Ioc.mp hq_Ioc
  have hq2 := hq_prime.two_le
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
    have hgt : (1:ℝ) < Q := (Real.one_lt_exp_iff.mpr hG).trans_le hQ_expG
    exact_mod_cast hgt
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
  let g_vec : Fin m → Fin s → ℤ := fun i k => f_vec (j_sel i) k - f_vec j_star k
  let w : Fin m → ℚ := fun i => ∏ k : Fin s, ((α k : ℚ) ^ (g_vec i k))
  have hw0 : ∀ i : Fin m, w i ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (Nat.cast_ne_zero.mpr (hα_pos k).ne')
  let w_num : Fin m → ℤ := fun i => ((num_j (j_sel i) * den_j j_star : ℕ) : ℤ)
  let w_den : Fin m → ℕ := fun i => den_j (j_sel i) * num_j j_star
  have hw_den_pos : ∀ i : Fin m, 1 ≤ w_den i := fun i =>
    Nat.mul_pos (Finset.prod_pos fun k _ => pow_pos (hα_pos k) _)
      (Finset.prod_pos fun k _ => pow_pos (hα_pos k) _)
  have hw_cop : ∀ i : Fin m, Nat.Coprime (w_den i) Q := fun i =>
    ((hden_cop_Q0 (j_sel i)).mul_left (hnum_cop_Q0 j_star)).coprime_dvd_right hQ_dvd_Q0
  have hnum_den_rat : ∀ j : ℕ, (∏ k : Fin s, ((α k : ℚ) ^ (f_vec j k))) =
      (num_j j : ℚ) / (den_j j : ℚ) := by
    intro j
    have hterm : ∀ k : Fin s, ((α k : ℚ) ^ (f_vec j k)) =
        ((α k : ℚ) ^ (f_vec j k).toNat) / ((α k : ℚ) ^ (-f_vec j k).toNat) := by
      intro k
      have hα_ne : (α k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hα_pos k).ne'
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
      exact zpow_sub₀ (Nat.cast_ne_zero.mpr (hα_pos k).ne') _ _
    rw [hsplit, hnum_den_rat (j_sel i), hnum_den_rat j_star]
    dsimp only [w_num, w_den]
    push_cast
    have hd1 : (den_j (j_sel i) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Finset.prod_pos fun k _ => pow_pos (hα_pos k) _).ne'
    have hd2 : (den_j j_star : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Finset.prod_pos fun k _ => pow_pos (hα_pos k) _).ne'
    have hn2 : (num_j j_star : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Finset.prod_pos fun k _ => pow_pos (hα_pos k) _).ne'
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
  let K := (m+1)*q+q
  let budget := (5/2 + 3/(m:ℝ))*Real.log c + (K:ℝ)*Δ
  obtain ⟨b_val,γ_num,hγ_ne,hB_ge1,hb_eq,hb_bound⟩ := clearHeight hm hq2 α hα_pos bins hbins e_vec sign hsign
    U_pos U_neg hp_eq hn_eq hple hnle j_star j_sel v hv_approx f_vec H_set hj_star_mem hj_sel_mem hH_box
  have hdivq : Q^q ∣ part := dvd_trans (pow_dvd_pow_of_dvd hQ_dvd_Q0 q) (dvd_trans (Nat.pow_dvd_pow Q₀ hq_le_d) hdiv)
  let z := (sign:ℚ)*((U_pos:ℚ)/U_neg)
  let z_num : ℤ := -((part / Q^q : ℕ):ℤ)
  have hrelq : (sign:ℚ)*U_pos - U_neg = -(part:ℚ) := by exact_mod_cast hrel
  have hsn : sign ≠ 0 := by intro he; rw [he, abs_zero] at hsign; omega
  have hz0 : z ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hsn) (by positivity)
  have hz1 : z ≠ 1 := by
    unfold z; rw [← mul_div_assoc, Ne, div_eq_iff (by positivity)]; intro hh
    linarith [show (0:ℚ) < part by positivity]
  have hz_cop : U_neg.Coprime Q := by
    rw [← hn_eq]; exact (Nat.Coprime.prod_left fun idx _ => (hα_cop_Q0 idx).pow_left _).coprime_dvd_right hQ_dvd_Q0
  have hz_cong : z-1 = (z_num:ℚ)*(Q:ℚ)^q / U_neg := by
    have hh : ((part / Q^q : ℕ):ℚ)*(Q:ℚ)^q = (part:ℚ) := by exact_mod_cast Nat.div_mul_cancel hdivq
    unfold z z_num; rw [Int.cast_neg, Int.cast_natCast]; field_simp; linarith only [hh,hrelq]
  have hcopp : U_pos.Coprime Q := by
    rw [← hp_eq]; exact (Nat.Coprime.prod_left fun idx _ => (hα_cop_Q0 idx).pow_left _).coprime_dvd_right hQ_dvd_Q0
  have hdet := sharpDeterminant hm5 (by omega : 4 ≤ q) hm hq_prime hQ_ge2 v hv_mod hv_bound
    z hz0 hz1 z_num U_neg hn0 hz_cop hz_cong
    w hw0 w_num w_den hw_den_pos hw_cop hw_eq
    ρ_star ρ hρ_star_pos hρ_pos hρ_star_cop f_num hf_cong
    t (Real.exp budget) ht_nn hB_ge1 hρ_star_le hρ_le
    b_val γ_num (U_pos^K) hγ_ne (pow_pos hp0 _) (hcopp.pow_left K) hb_eq hb_bound
  refine ⟨q,Q,t,budget,hq_prime,hq_lo,hq_le_d,hQ_dvd_Q0,by omega,ht_nn,by unfold t; ring,?_,?_⟩
  · unfold budget; rw [show K = (m+2)*q by unfold K;ring]
  · dsimp only at hdet ⊢
    rw [Real.log_exp,show Real.log Q - t = G by unfold t;ring] at hdet
    simpa only [Nat.cast_add,Nat.cast_one] using hdet
