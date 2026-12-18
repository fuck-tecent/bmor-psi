import Conjectures.Goldbach.Mahler1933SUnitEquationFiniteness.SlabEstimates

/- SPDX-License-Identifier: Apache-2.0
Adapted from shuxuanxu, Conjectures.Goldbach.Mahler1933SUnitEquationFiniteness
(SlabEstimates, 19f5d0f17), based on laoshucike 8300ef3e and
Miyamoto-Renya/ABC-RESEARCH 799aa19f. Adaptations for OurGoldbachProofs
Manuscript 16: variable boxes, dyadic selection, signed heights and sharp constants. -/

namespace Pasten16
open Mahler1933RadicalAux Nat Finset BigOperators Matrix


lemma signs {s : ℕ} (α : Fin s → ℕ) (e_vec : Fin s → ℤ) :
    (∏ k : Fin s, (α k) ^ (e_vec k).toNat) =
      (Finset.univ.filter (fun idx : Fin s => 0 < e_vec idx)).prod (fun idx => α idx ^ (e_vec idx).natAbs) := by
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun idx _ => ?_
  split <;> rename_i hh
  · rw [show (e_vec idx).toNat = (e_vec idx).natAbs by omega]
  · rw [show (e_vec idx).toNat = 0 by omega, pow_zero]

lemma cost {s c : ℕ} (α : Fin s → ℕ) (hα : ∀ k, 0 < α k) (ex : Fin s → ℕ)
    (hc : (∏ k, α k ^ ex k) ≤ c) :
    ∑ k, (ex k : ℝ)*Real.log (α k) ≤ Real.log c := by
  have hp : 0 < ∏ k, α k ^ ex k := Finset.prod_pos fun idx _ => pow_pos (hα idx) _
  have hh := Real.log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hc)
  rw [Nat.cast_prod,Real.log_prod (fun idx _ => Nat.cast_ne_zero.mpr (pow_pos (hα idx) _).ne')] at hh
  simpa only [Nat.cast_pow,Real.log_pow] using hh

set_option maxHeartbeats 1800000 in
lemma clearHeight {s m q A c : ℕ} (hm : 2 ≤ m) (hq : 2 ≤ q)
    (α : Fin s → ℕ) (hα : ∀ idx, 0 < α idx) (bins : Fin s → ℕ) (_hb : ∀ idx, 1 ≤ bins idx)
    (e_vec : Fin s → ℤ) (sign : ℤ) (hsign : |sign| = 1)
    (pos neg : ℕ) (hpos : (∏ k, α k ^ (e_vec k).toNat) = pos)
    (hneg : (∏ k, α k ^ (-e_vec k).toNat) = neg)
    (hp : pos ≤ c) (hn : neg ≤ c)
    (j_star : ℕ) (j_sel : Fin m → ℕ) (v : Fin m → ℤ)
    (hv_approx : ∀ i : Fin m,
      |((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ) - (v i : ℝ) / ((m * q : ℕ) : ℝ)| ≤
        1 / (8 * ((m * q : ℕ) : ℝ)))
    (f_vec : ℕ → Fin s → ℤ) (fiber : Finset ℕ) (hstar : j_star ∈ fiber)
    (hsel : ∀ idx, j_sel idx ∈ fiber)
    (hbox : ∀ one ∈ fiber, ∀ two ∈ fiber, ∀ k : Fin s,
      |((f_vec one k : ℝ) - (one : ℝ) * (e_vec k : ℝ) / (A : ℝ)) -
        ((f_vec two k : ℝ) - (two : ℝ) * (e_vec k : ℝ) / (A : ℝ))| ≤ 1 / (bins k : ℝ)) :
    let K := (m+1)*q+q
    let g_vec : Fin m → Fin s → ℤ := fun i k => f_vec (j_sel i) k - f_vec j_star k
    let w : Fin m → ℚ := fun i => ∏ k : Fin s, ((α k : ℚ) ^ (g_vec i k))
    let budget := (5/2 + 3/(m:ℝ))*Real.log c + (K:ℝ)*∑ k, Real.log (α k) / bins k
    ∃ (b_val : ℤ × (Fin m → ℕ) → ℤ) (γ_num : ℤ), γ_num ≠ 0 ∧ 1 ≤ Real.exp budget ∧
      (∀ xy ∈ slabS m q v, (b_val xy : ℚ) = ((γ_num : ℚ) / ((pos ^ K : ℕ) : ℚ)) *
          ((sign:ℚ) * ((pos:ℚ)/neg)) ^ (xy.1 + (K : ℤ)).toNat * ∏ i : Fin m, (w i) ^ (xy.2 i)) ∧
      (∀ xy ∈ slabS m q v, |(b_val xy : ℝ)| ≤ Real.exp budget) := by
  classical
  intro K g_vec w budget
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmq_pos : (0 : ℝ) < ((m * q : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 0 < m * q)
  have hα_qne : ∀ k : Fin s, (α k : ℚ) ≠ 0 := fun k => Nat.cast_ne_zero.mpr (hα k).ne'
  have hpos0 : 0 < pos := hpos ▸ Finset.prod_pos fun k _ => pow_pos (hα k) _
  have hneg0 : 0 < neg := hneg ▸ Finset.prod_pos fun k _ => pow_pos (hα k) _
  let residual := fun point k => (f_vec point k : ℝ) - (point : ℝ) * (e_vec k : ℝ) / A
  choose best hbest hmin using fun k => fiber.exists_min_image (fun point => residual point k) ⟨_,hstar⟩
  let low := fun k => residual (best k) k - residual j_star k
  have hlow (k) : low k ≤ 0 := sub_nonpos.mpr (hmin k _ hstar)
  let rate : ℝ := 5/2 + 3/(m:ℝ)
  have hr : 1/4 ≤ rate := by unfold rate; linarith [show 0 ≤ 3/(m:ℝ) by positivity]
  let debit := fun k => (1/4:ℝ)*(e_vec k).toNat + (rate-1/4)*(-e_vec k).toNat - (K:ℝ)*low k
  let cap_k := fun k => ⌊debit k⌋₊
  let n_exp : ℤ × (Fin m → ℕ) → Fin s → ℤ := fun xy k =>
    xy.1 * e_vec k + ∑ i : Fin m, (xy.2 i : ℤ) * g_vec i k
  let amount := fun xy k => ((cap_k k : ℤ) + n_exp xy k).toNat
  let M_sq := ∏ k, α k ^ cap_k k
  let b_val := fun xy : ℤ × (Fin m → ℕ) => sign ^ (xy.1 + (K : ℤ)).toNat * ∏ k, (α k : ℤ) ^ amount xy k
  let γ_num : ℤ := (M_sq:ℤ) * (neg:ℤ)^K
  have hbound (xy) (hxy : xy ∈ slabS m q v) : ∃ price : ℝ, 0 ≤ price ∧ price ≤ rate ∧
      ∀ k, 0 ≤ (cap_k k : ℤ) + n_exp xy k ∧
      (amount xy k : ℝ) ≤ price*(e_vec k).toNat + (rate-price)*(-e_vec k).toNat + (K:ℝ)/bins k := by
    have hmem := hxy
    simp only [slabS, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, mem_simplexFin] at hmem
    rcases hmem with ⟨⟨_, hy_lt⟩, hslab_lo, hslab_hi⟩
    have hy_sum_le : ∑ i : Fin m, xy.2 i ≤ K := by omega
    have hK_le_2mq : K ≤ 2 * (m * q) := by dsimp only [K]; nlinarith
    have hslab_lo_r : 0 ≤ ((m * q : ℕ) : ℝ) * (xy.1 : ℝ) +
        ∑ i : Fin m, (v i : ℝ) * (xy.2 i : ℝ) := by exact_mod_cast hslab_lo
    have hslab_hi_r : ((m * q : ℕ) : ℝ) * (xy.1 : ℝ) +
        ∑ i : Fin m, (v i : ℝ) * (xy.2 i : ℝ) ≤ (K : ℝ) + ((m * q : ℕ) : ℝ) := by
      have h1 : ((m * q : ℕ) : ℤ) * xy.1 + ∑ i : Fin m, v i * (xy.2 i : ℤ) ≤
          (K : ℤ) + ((m * q : ℕ) : ℤ) := le_of_lt hslab_hi
      exact_mod_cast h1
    set S_main : ℝ := (xy.1 : ℝ) + ∑ i : Fin m, (xy.2 i : ℝ) * ((v i : ℝ) / ((m * q : ℕ) : ℝ))
    set S_err1 : ℝ := ∑ i : Fin m, (xy.2 i : ℝ) *
      (((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ) - (v i : ℝ) / ((m * q : ℕ) : ℝ))
    have hS_main : 0 ≤ S_main ∧ S_main ≤ 2 + 3/(m:ℝ) := by
      have hrew : S_main =
          (((m * q : ℕ) : ℝ) * (xy.1 : ℝ) + ∑ i : Fin m, (v i : ℝ) * (xy.2 i : ℝ)) /
            ((m * q : ℕ) : ℝ) := by
        dsimp only [S_main]
        rw [add_div, mul_div_cancel_left₀ _ hmq_pos.ne', Finset.sum_div]
        congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hrew]
      refine ⟨div_nonneg hslab_lo_r hmq_pos.le, (div_le_iff₀ hmq_pos).mpr (hslab_hi_r.trans ?_)⟩
      dsimp only [K]; push_cast; field_simp; linarith
    have hS_err1_abs : |S_err1| ≤ 1/4 := by
      have hK_r : (K : ℝ) ≤ 2 * ((m * q : ℕ) : ℝ) := by exact_mod_cast hK_le_2mq
      calc |S_err1| ≤ ∑ i : Fin m,
              |(xy.2 i : ℝ) * (((j_sel i : ℝ) - (j_star : ℝ)) / (A : ℝ) - (v i : ℝ) / ((m * q : ℕ) : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin m, (xy.2 i : ℝ) * (1 / (8 * ((m * q : ℕ) : ℝ))) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            exact mul_le_mul_of_nonneg_left (hv_approx i) (Nat.cast_nonneg _)
        _ = (∑ i : Fin m, (xy.2 i : ℝ)) * (1 / (8 * ((m * q : ℕ) : ℝ))) := (Finset.sum_mul _ _ _).symm
        _ ≤ (K : ℝ) * (1 / (8 * ((m * q : ℕ) : ℝ))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [← Nat.cast_sum]; exact_mod_cast hy_sum_le
        _ ≤ (2 * ((m * q : ℕ) : ℝ)) * (1 / (8 * ((m * q : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right hK_r (by positivity)
        _ ≤ 1/4 := by
            have hsimp : (2 * ((m * q : ℕ) : ℝ)) * (1 / (8 * ((m * q : ℕ) : ℝ))) = 1 / 4 := by
              field_simp [hmq_pos.ne']; ring
            linarith
    let price := S_main + S_err1 + 1/4
    have hprice : 0 ≤ price ∧ price ≤ rate := by
      rw [abs_le] at hS_err1_abs
      unfold price rate; constructor <;> linarith
    refine ⟨price,hprice.1,hprice.2,fun k => ?_⟩
    set S_err2 : ℝ := ∑ i : Fin m, (xy.2 i : ℝ) *
      (((f_vec (j_sel i) k : ℝ) - (j_sel i : ℝ) * (e_vec k : ℝ) / (A : ℝ)) -
        ((f_vec j_star k : ℝ) - (j_star : ℝ) * (e_vec k : ℝ) / (A : ℝ)))
    have hn_decomp : (n_exp xy k : ℝ) = S_main * (e_vec k : ℝ) + S_err1 * (e_vec k : ℝ) + S_err2 := by
      dsimp only [n_exp, g_vec, S_main, S_err1, S_err2]
      push_cast
      rw [add_mul, Finset.sum_mul, Finset.sum_mul, add_assoc, add_assoc,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hres (idx) : low k ≤ residual (j_sel idx) k - residual j_star k ∧
        residual (j_sel idx) k - residual j_star k ≤ low k + 1/(bins k:ℝ) := by
      have hl := hmin k _ (hsel idx)
      have hu : residual (j_sel idx) k - residual (best k) k ≤ 1/(bins k:ℝ) :=
        (abs_le.mp (hbox _ (hsel idx) _ (hbest k) k)).2
      unfold low; constructor <;> linarith
    have hcap : (∑ i, (xy.2 i:ℝ)) ≤ (K:ℝ) := by exact_mod_cast hy_sum_le
    have hu0 : 0 ≤ low k + 1/(bins k:ℝ) := by
      have hh : residual j_star k - residual (best k) k ≤ 1/(bins k:ℝ) :=
        (abs_le.mp (hbox _ hstar _ (hbest k) k)).2
      unfold low; linarith
    have hslo : (K:ℝ)*low k ≤ S_err2 := by
      refine (mul_le_mul_of_nonpos_right hcap (hlow k)).trans ?_
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hres i).1 (Nat.cast_nonneg _)
    have hshi : S_err2 ≤ (K:ℝ)*(low k + 1/(bins k:ℝ)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hcap hu0)
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hres i).2 (Nat.cast_nonneg _)
    have hex : (e_vec k : ℝ) = ((e_vec k).toNat:ℝ) - ((-e_vec k).toNat:ℝ) := by
      exact_mod_cast (show e_vec k = ((e_vec k).toNat:ℤ) - ((-e_vec k).toNat:ℤ) by omega)
    rw [hex] at hn_decomp
    have hmain : (n_exp xy k:ℝ) + debit k = price*(e_vec k).toNat + (rate-price)*(-e_vec k).toNat + (S_err2 - (K:ℝ)*low k) := by
      rw [hn_decomp]; unfold price debit; ring
    have hnn : 0 ≤ (n_exp xy k:ℝ) + debit k := by
      rw [hmain]; have := hprice.1; have := sub_nonneg.mpr hprice.2; have := sub_nonneg.mpr hslo; positivity
    have hfloor := Nat.lt_floor_add_one (debit k)
    have hnn' : (-1:ℝ) < (cap_k k:ℝ) + (n_exp xy k:ℝ) := by unfold cap_k; linarith
    have hnn'' : (-1:ℤ) < (cap_k k:ℤ) + n_exp xy k := by exact_mod_cast hnn'
    have hnnz : 0 ≤ (cap_k k:ℤ) + n_exp xy k := by omega
    refine ⟨hnnz,?_⟩
    have hcaple : (cap_k k:ℝ) ≤ debit k := Nat.floor_le (by
      unfold debit; exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hlow k)).trans
        (add_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hr) (Nat.cast_nonneg _)))))
    have ham : (amount xy k:ℝ) = (cap_k k:ℝ) + (n_exp xy k:ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnnz
    rw [ham,div_eq_mul_inv]; rw [div_eq_mul_inv] at hshi
    linarith only [hmain,hshi,hcaple]
  have hlog (k) : 0 ≤ Real.log (α k) := Real.log_nonneg (by exact_mod_cast hα k)
  refine ⟨b_val,γ_num,?_,?_,?_,?_⟩
  · have hM : 0 < M_sq := Finset.prod_pos fun k _ => pow_pos (hα k) _
    unfold γ_num; positivity
  · apply Real.one_le_exp
    have hc := Real.log_nonneg (show (1:ℝ) ≤ c by exact_mod_cast hpos0.trans_le hp)
    exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun k _ => div_nonneg (hlog k) (Nat.cast_nonneg _)))
  · intro xy hxy
    obtain ⟨_,_,_,hn_bound⟩ := hbound xy hxy
    have hxK_nn := (slabS_coord_bounds hxy).1
    have hbase : (pos:ℚ)/neg = ∏ k, (α k : ℚ) ^ (e_vec k) := by
      rw [← hpos, ← hneg]; push_cast; rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← zpow_natCast,← zpow_natCast,← zpow_sub₀ (hα_qne k)]
      congr 1; omega
    have hz_pow : ((pos:ℚ)/neg) ^ (xy.1 + (K : ℤ)).toNat =
        (((pos ^ K : ℕ) : ℚ) / ((neg : ℚ) ^ K)) * ∏ k, ((α k : ℚ) ^ (xy.1 * e_vec k)) := by
      rw [← zpow_natCast,Int.toNat_of_nonneg hxK_nn, zpow_add₀ (by positivity), zpow_natCast, div_pow, Nat.cast_pow, mul_comm]
      congr 1
      rw [hbase, ← Finset.prod_zpow]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← m_zpow_mul, mul_comm]
    have hw_pow : (∏ i : Fin m, (w i) ^ (xy.2 i)) =
        ∏ k : Fin s, ((α k : ℚ) ^ (∑ i : Fin m, (xy.2 i : ℤ) * g_vec i k)) := by
      have hstep1 : ∀ i : Fin m, (w i) ^ (xy.2 i) =
          ∏ k : Fin s, ((α k : ℚ) ^ ((xy.2 i : ℤ) * g_vec i k)) := by
        intro i
        dsimp only [w]
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [← zpow_natCast, ← m_zpow_mul, mul_comm]
      simp_rw [hstep1]
      rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun k _ =>
        finset_prod_zpow_eq_zpow_sum_130 Finset.univ (hα_qne k) _
    have hM_comb : (M_sq : ℚ) *
          (∏ k : Fin s, ((α k : ℚ) ^ (xy.1 * e_vec k))) *
          (∏ k : Fin s, ((α k : ℚ) ^ (∑ i : Fin m, (xy.2 i : ℤ) * g_vec i k))) =
        ∏ k : Fin s, ((α k : ℚ) ^ ((cap_k k : ℤ) + n_exp xy k).toNat) := by
      dsimp only [M_sq]
      push_cast
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      have hcap_nn : 0 ≤ (cap_k k : ℤ) + n_exp xy k := by
        exact (hn_bound k).1
      rw [← zpow_natCast ((α k : ℚ)) (cap_k k), ← zpow_add₀ (hα_qne k), ← zpow_add₀ (hα_qne k),
          ← zpow_natCast]
      congr 1
      have htoNat : ((((cap_k k : ℤ) + n_exp xy k).toNat : ℕ) : ℤ) = (cap_k k : ℤ) + n_exp xy k :=
        Int.toNat_of_nonneg hcap_nn
      rw [htoNat]; dsimp only [n_exp]; ring
    unfold b_val γ_num amount
    rw [Int.cast_mul, Int.cast_pow,Int.cast_prod]
    simp_rw [Int.cast_pow,Int.cast_natCast]
    rw [← hM_comb, mul_pow, hz_pow, hw_pow]
    push_cast
    field_simp
  · intro xy hxy
    obtain ⟨price,hpr,hpa,hterms⟩ := hbound xy hxy
    have hval : |(b_val xy:ℝ)| = ∏ k, (α k:ℝ) ^ amount xy k := by
      unfold b_val; push_cast; rw [abs_mul,abs_pow,← Int.cast_abs,hsign,Int.cast_one,one_pow,one_mul,abs_of_nonneg]
      exact Finset.prod_nonneg fun _ _ => by positivity
    rw [hval,← Real.log_le_log_iff (Finset.prod_pos fun k _ => pow_pos (Nat.cast_pos.mpr (hα k)) _) (Real.exp_pos _),Real.log_exp,
      Real.log_prod (fun k _ => pow_ne_zero _ (Nat.cast_ne_zero.mpr (hα k).ne'))]
    simp_rw [Real.log_pow]
    have hterm (k) : (amount xy k:ℝ)*Real.log (α k) ≤ price*((e_vec k).toNat*Real.log (α k)) +
        (rate-price)*((-e_vec k).toNat*Real.log (α k)) + (K:ℝ)*(Real.log (α k)/bins k) :=
      (mul_le_mul_of_nonneg_right (hterms k).2 (hlog k)).trans_eq (by ring)
    refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum]
    have hh := mul_le_mul_of_nonneg_left (cost α hα _ (hpos.le.trans hp)) hpr
    have hh' := mul_le_mul_of_nonneg_left (cost α hα _ (hneg.le.trans hn)) (sub_nonneg.mpr hpa)
    change _ ≤ rate * Real.log c + _
    linarith only [hh,hh']

end Pasten16
