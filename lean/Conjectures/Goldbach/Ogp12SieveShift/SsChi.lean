import Conjectures.Goldbach.Ogp12SieveShift.SsLocal
import Conjectures.Goldbach.Ogp12FiWeighted.TypeIEuler

namespace Conjectures.Goldbach.Ogp12SieveShift_aux

open Finset Filter Topology Ogp12ErdosTotal_aux
noncomputable section

open Ogp12FiWeighted_aux (firstTerms firstTerms_range abel_limit dirWeight_abel
  abel_extract dirWeight_eq)

lemma ssChi_four : chiFourModelConstant = Real.pi / 4 := by
  have h (K : ℕ) : (∑ k ∈ range (2*K), (-1 : ℝ)^k / (2*k + 1)) =
      ∑ k ∈ range K, chiFourModelTerm k := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ,
        pow_succ, pow_mul]
      norm_num [chiFourModelTerm]
      ring
  have ht : Tendsto (fun K : ℕ => 2*K) atTop atTop :=
    tendsto_atTop_mono (f := fun K => K) (fun n => by omega) tendsto_id
  exact tendsto_nhds_unique chiFourModelTerm_summable.tendsto_sum_tsum_nat
    ((Real.tendsto_sum_pi_div_four.comp ht).congr h)

lemma ssChi_lim : Tendsto (firstTerms chiFourHarmonicTerm) atTop (𝓝 (Real.pi / 4)) := by
  rw [← ssChi_four, tendsto_iff_dist_tendsto_zero]
  have ht : Tendsto (fun n : ℕ => (n : ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) (fun _ => by linarith) tendsto_natCast_atTop_atTop
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (ht.const_div_atTop 16)
  rw [Real.dist_eq, firstTerms, show Icc 1 n = Ioc 0 n by ext k; simp; omega]
  exact chiFourHarmonicSum_error n

def ssTerm (s : ℝ) (n : ℕ) := (chiFour n : ℝ) / (n : ℝ)^s

def ssL (s : ℝ) := ∑' n, ssTerm s n

lemma ssTerm_sum {s : ℝ} (hs : 1 < s) : Summable (fun n => ‖ssTerm s n‖) := by
  refine (Real.summable_one_div_nat_rpow.mpr hs).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro n
  rw [Real.norm_eq_abs, ssTerm, abs_div, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact div_le_div_of_nonneg_right (by simpa only [Real.norm_eq_abs] using norm_chiFour_le_one n)
    (by positivity)

lemma ssTerm_mul (s : ℝ) (a b : ℕ) : ssTerm s (a*b) = ssTerm s a * ssTerm s b := by
  rw [ssTerm, chiFour_map_mul, Int.cast_mul, Nat.cast_mul,
    Real.mul_rpow (by positivity) (by positivity), ssTerm, ssTerm]
  ring

lemma ssTerm_one (s : ℝ) : ssTerm s 1 = 1 := by
  simp [ssTerm, show chiFour 1 = 1 by decide]

lemma ssTerm_zero (s : ℝ) : ssTerm s 0 = 0 := by simp [ssTerm]

lemma ssL_lim : Tendsto ssL (𝓝[>] 1) (𝓝 (Real.pi/4)) := by
  refine abel_extract (abel_limit ssChi_lim dirWeight_abel) fun s hs =>
    (((ssTerm_sum hs).of_norm.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1))).congr' ?_
  refine Eventually.of_forall fun N => ?_
  simp only [Function.comp_apply, ← firstTerms_range (ssTerm_zero s)]
  refine sum_congr rfl fun n hn => ?_
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hn).1
  dsimp only
  rw [dirWeight_eq (mem_Icc.mp hn).1, chiFourHarmonicTerm, ssTerm]
  field_simp

lemma ssL_prod {s : ℝ} (hs : 1 < s) :
    Tendsto (fun N : ℕ => ∏ p ∈ Nat.primesBelow (N+1), (1-ssTerm s p)⁻¹)
      atTop (𝓝 (ssL s)) := by
  have ht := EulerProduct.eulerProduct (ssTerm_one s) (fun {_ _} _ => ssTerm_mul s _ _)
    (ssTerm_sum hs) (ssTerm_zero s)
  refine (ht.comp (tendsto_add_atTop_nat 1)).congr' (Eventually.of_forall fun N => ?_)
  refine prod_congr rfl fun p hp => ?_
  have hp' : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Nat.one_lt_of_mem_primesBelow hp)
  have hlt : ‖ssTerm s p‖ < 1 := by
    rw [Real.norm_eq_abs, ssTerm, abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ (p:ℝ)^s),
      div_lt_iff₀ (by positivity), one_mul, ← Real.norm_eq_abs]
    exact (norm_chiFour_le_one p).trans_lt (Real.one_lt_rpow hp' (by linarith))
  refine Eq.trans ?_ (tsum_geometric_of_norm_lt_one hlt)
  refine tsum_congr fun n => ?_
  induction n with
  | zero => simp [ssTerm_one]
  | succ n ih => rw [pow_succ, ssTerm_mul, ih, pow_succ]

open Ogp12FiWeighted_aux (movingFactor movingFactor_prime movingFactor_pos
  movingLog_limit abel_extract rootEuler_limit zetaEuler_limit rootF rootDeleted)

def ssAdj (s : ℝ) (p : ℕ) := movingFactor s p * (1 - ssTerm s p)⁻¹

lemma ssAdj_pos {s : ℝ} (hs : 1 ≤ s) {p : ℕ} (hp : p.Prime) :
    0 < ssAdj s p := by
  have h1 : 1 < (p : ℝ)^s := Real.one_lt_rpow (Nat.one_lt_cast.mpr hp.one_lt) (by linarith)
  refine mul_pos (movingFactor_pos hp hs) (inv_pos.mpr (sub_pos.mpr ?_))
  change (ZMod.χ₄ p : ℝ) / (p:ℝ)^s < 1
  rw [div_lt_iff₀ (by linarith : 0 < (p:ℝ)^s), one_mul]
  exact (ssChi p).2.trans_lt h1

lemma ssAdj_eq {s : ℝ} (hs : 1 ≤ s) {p : ℕ} (hp : p.Prime) :
    ssAdj s p = 1 - (ZMod.χ₄ p : ℝ) / (((p : ℝ)^s-1)*((p : ℝ)^s-ZMod.χ₄ p)) := by
  have h1 : 1 < (p : ℝ)^s := Real.one_lt_rpow (Nat.one_lt_cast.mpr hp.one_lt) (by linarith)
  have h2 : 0 < (p : ℝ)^s - 1 := by linarith
  have h3 : 0 < (p : ℝ)^s - ZMod.χ₄ p := by linarith [(ssChi p).2]
  have h4 : 0 < (p : ℝ)^s := by linarith
  rw [ssAdj, movingFactor_prime hp hs, show ssTerm s p = (ZMod.χ₄ p : ℝ) / (p:ℝ)^s by rfl,
    show 1 - (ZMod.χ₄ p : ℝ) / (p:ℝ)^s = ((p:ℝ)^s-ZMod.χ₄ p)/(p:ℝ)^s by field_simp]
  field_simp
  ring

lemma ssAdj_at_one {p : ℕ} (hp : p.Prime) :
    ssAdj 1 p = (1 - ssH0 p) / (1 - 1 / (p : ℝ)) := by
  have h1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.one_lt
  have h2 : 0 < (p : ℝ) - 1 := by linarith
  have h3 : 0 < (p : ℝ) - ZMod.χ₄ p := by linarith [(ssChi p).2]
  rw [ssAdj_eq le_rfl hp, Real.rpow_one, ssH0,
    show 1 - 1 / (p:ℝ) = ((p:ℝ)-1)/p by field_simp]
  field_simp
  ring

set_option maxHeartbeats 800000 in
lemma ssAdj_log {s : ℝ} (hs : 1 ≤ s) {p : ℕ} (hp : p.Prime) :
    |Real.log (ssAdj s p)| ≤ 8 * (1 / (p : ℝ)^2) := by
  by_cases he : p = 2
  · subst p
    rw [ssAdj_eq hs hp]
    norm_num [ZMod.χ₄_nat_eq_if_mod_four]
  have hx : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
  have ht : (p:ℝ) ≤ (p:ℝ)^s := Real.self_le_rpow_of_one_le (by linarith) hs
  have h1 : 0 < (p : ℝ)^s-1 := by linarith
  have h2 : 0 < (p : ℝ)^s-ZMod.χ₄ p := by linarith [(ssChi p).2]
  have hb : |ssAdj s p - 1| ≤ 4 * (1/(p:ℝ)^2) := by
    rw [ssAdj_eq hs hp, sub_right_comm, sub_self, zero_sub, abs_neg, abs_div,
      abs_of_pos (mul_pos h1 h2)]
    calc
      _ ≤ 1 / (((p:ℝ)/2)*((p:ℝ)/2)) := by
        have hχ : |(ZMod.χ₄ p : ℝ)| ≤ 1 := abs_le.mpr (ssChi p)
        gcongr <;> linarith [(ssChi p).2]
      _ = _ := by field_simp; norm_num
  have hk : 4 * (1/(p:ℝ)^2) ≤ 1/2 := by field_simp; nlinarith
  have ha : 1/2 ≤ ssAdj s p := by linarith [(abs_le.mp hb).1]
  have hg := ssAdj_pos hs hp
  rw [abs_le]
  constructor
  · refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hg)
    rw [← one_div, le_sub_comm, div_le_iff₀ hg]
    have := mul_le_mul_of_nonneg_left ha (show 0 ≤ 8 * (1 / (p:ℝ)^2) by positivity)
    linarith [(abs_le.mp hb).1]
  · exact (Real.log_le_sub_one_of_pos hg).trans ((abs_le.mp hb).2.trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))

def ssAL (p : ℕ) : ℝ := if p.Prime then Real.log (ssAdj 1 p) else 0

lemma ssAL_sum : Summable ssAL := by
  refine ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left 8
      ).of_norm_bounded_eventually_nat ?_
  refine Eventually.of_forall fun p => ?_
  rw [Real.norm_eq_abs, ssAL]
  split
  next hp => exact ssAdj_log le_rfl hp
  next => rw [abs_zero]; positivity

lemma ssAdj_cont {p : ℕ} (hp : p.Prime) : ContinuousAt (fun s => Real.log (ssAdj s p)) 1 := by
  have h1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.one_lt
  have h0 : (0 : ℝ) < p := by linarith
  refine ContinuousAt.log (f := fun s => ssAdj s p) ?_ (ssAdj_pos le_rfl hp).ne'
  unfold ssAdj
  refine ContinuousAt.mul (f := fun s => movingFactor s p)
    (g := fun s => (1 - ssTerm s p)⁻¹) ?_ ?_
  · have hd : 1 - 1 / (p:ℝ)^(1:ℝ) ≠ 0 := by
      rw [Real.rpow_one]
      exact (sub_pos.mpr ((div_lt_iff₀ h0).mpr (by linarith))).ne'
    unfold movingFactor Ogp12FiWeighted_aux.rootEuler
    refine ContinuousAt.div (f := fun s : ℝ => 1 - Ogp12FiWeighted_aux.roots p / (p : ℝ)^s)
      (g := fun s : ℝ => 1 - 1 / (p : ℝ)^s) ?_ ?_ hd <;> fun_prop (disch := positivity)
  · refine ContinuousAt.inv₀ (f := fun s => 1 - ssTerm s p) ?_ ?_
    · unfold ssTerm
      fun_prop (disch := positivity)
    · change 1 - (ZMod.χ₄ p : ℝ) / (p : ℝ)^(1:ℝ) ≠ 0
      rw [Real.rpow_one]
      exact (sub_pos.mpr ((div_lt_iff₀ h0).mpr (by linarith [(ssChi p).2]))).ne'

lemma ssAdj_joint : Tendsto (fun r : ℝ × ℕ =>
    ∏ p ∈ Nat.primesBelow (r.2 + 1), ssAdj r.1 p)
    ((𝓝[>] 1) ×ˢ atTop) (𝓝 (Real.exp (∑' p, ssAL p))) := by
  let F := fun (r : ℝ × ℕ) (p : ℕ) => if p ∈ Nat.primesBelow (r.2 + 1)
      then Real.log (ssAdj r.1 p) else 0
  have hf : Tendsto (@Prod.fst ℝ ℕ) ((𝓝[>] 1) ×ˢ atTop) (𝓝[>] 1) := tendsto_fst
  have hg : Tendsto (@Prod.snd ℝ ℕ) ((𝓝[>] 1) ×ˢ atTop) atTop := tendsto_snd
  have hv : ∀ᶠ r : ℝ × ℕ in (𝓝[>] 1) ×ˢ atTop, 1 < r.1 := hf.eventually self_mem_nhdsWithin
  have hb := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left 8
  have ht : Tendsto (fun r => ∑' p, F r p) ((𝓝[>] 1) ×ˢ atTop) (𝓝 (∑' p, ssAL p)) := by
    refine tendsto_tsum_of_dominated_convergence hb (fun p => ?_) ?_
    · by_cases hp : p.Prime
      · rw [ssAL, ite_eq_left hp]
        refine ((ssAdj_cont hp).continuousWithinAt.tendsto.comp hf).congr' ?_
        filter_upwards [hg.eventually (eventually_ge_atTop p)] with r hr
        have hp' : p ∈ Nat.primesBelow (r.2+1) := by
          rw [Nat.primesBelow_eq_filter_range]
          exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hr), hp⟩
        exact (ite_eq_left hp').symm
      · simp [F, ssAL, hp, Nat.primesBelow_eq_filter_range]
    · filter_upwards [hv] with r hr
      intro p
      unfold F
      split
      next h =>
        rw [Real.norm_eq_abs]
        exact ssAdj_log hr.le (Nat.prime_of_mem_primesBelow h)
      next => rw [norm_zero]; positivity
  refine ht.rexp.congr' ?_
  filter_upwards [hv] with r hr
  rw [tsum_eq_sum (s := Nat.primesBelow (r.2 + 1)) (fun p hp => by simp [F, hp]), Real.exp_sum]
  refine prod_congr rfl fun p hp => ?_
  rw [show F r p = Real.log (ssAdj r.1 p) from ite_eq_left hp]
  exact Real.exp_log (ssAdj_pos hr.le (Nat.prime_of_mem_primesBelow hp))

def ssProdL (s : ℝ) :=
  rootF 1 s * rootDeleted 1 s * (∑' n : ℕ, 1 / (n:ℝ)^s)

lemma ssProdL_prod {s : ℝ} (hs : 1 < s) :
    Tendsto (fun N => ∏ p ∈ Nat.primesBelow (N+1), movingFactor s p)
      atTop (𝓝 (ssProdL s)) := by
  refine ((rootEuler_limit (by decide : 0 < 1) hs).mul (zetaEuler_limit hs)).congr ?_
  intro N
  simp only [movingFactor, div_eq_mul_inv, prod_mul_distrib]

lemma ssAL_value : Real.exp (∑' p, ssAL p) = psi 1 * (Real.pi / 4) := by
  have hf : Tendsto ssProdL (𝓝[>] 1) (𝓝 (psi 1)) :=
    abel_extract movingLog_limit fun _ hs => ssProdL_prod hs
  have ht : Tendsto (fun s => ssProdL s * ssL s) (𝓝[>] 1)
      (𝓝 (Real.exp (∑' p, ssAL p))) := by
    refine abel_extract ssAdj_joint fun s hs => ((ssProdL_prod hs).mul (ssL_prod hs)).congr ?_
    intro N
    simp only [ssAdj, prod_mul_distrib]
  exact tendsto_nhds_unique ht (hf.mul ssL_lim)

def ssHprod (N : ℕ) := ∏ p ∈ Nat.primesLE N, (1 - ssH0 p) / (1 - 1 / (p : ℝ))

lemma ssHprod_lim : Tendsto ssHprod atTop (𝓝 (psi 1 * (Real.pi / 4))) := by
  rw [← ssAL_value]
  refine (ssAL_sum.tendsto_sum_tsum_nat.rexp.comp (tendsto_add_atTop_nat 1)).congr ?_
  intro N
  simp only [Function.comp_apply, Real.exp_sum, ssHprod, Nat.primesLE_eq_filter_range, prod_filter]
  refine prod_congr rfl fun p _ => ?_
  by_cases hp : p.Prime
  · rw [ssAL, ite_eq_left hp, Real.exp_log (ssAdj_pos le_rfl hp), ssAdj_at_one hp, ite_eq_left hp]
  · simp [ssAL, hp]

end
end Conjectures.Goldbach.Ogp12SieveShift_aux
