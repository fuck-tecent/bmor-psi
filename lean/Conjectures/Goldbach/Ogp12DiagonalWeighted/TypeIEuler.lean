import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIDirichlet

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Filter Finset Topology
noncomputable section

def movingFactor (a b : ℕ) (s : ℝ) (p : ℕ) : ℝ := rootEuler a b s p / (1 - 1 / (p : ℝ) ^ s)

def movingLog (a b : ℕ) (s : ℝ) (p : ℕ) : ℝ := if p.Prime then Real.log (movingFactor a b s p) else 0

lemma movingFactor_one (a b p : ℕ) : movingFactor a b 1 p = factor a b p := by
  simp [movingFactor, rootEuler, factor]

lemma movingFactor_prime {a b p : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hp : p.Prime) {s : ℝ} (hs : 1 ≤ s) :
    movingFactor a b s p =
      if p ∣ b then 1 + 1 / ((p : ℝ) ^ s - 1) else 1 - (quadChar a b p : ℝ) / ((p : ℝ) ^ s - 1) := by
  have hx : 1 < (p : ℝ) ^ s := Real.one_lt_rpow (Nat.one_lt_cast.mpr hp.one_lt) (by linarith)
  have ht : 0 < (p : ℝ) ^ s - 1 := by linarith
  have hx' : 0 < (p : ℝ) ^ s := by linarith
  have hr := roots_eq ha hb hab hp
  rw [movingFactor, rootEuler, show 1 - 1 / (p : ℝ) ^ s = ((p : ℝ) ^ s - 1) / (p : ℝ) ^ s by field_simp]
  split_ifs with hpb
  · rw [ite_eq_left hpb] at hr
    have hr' : (roots a b p : ℝ) = 0 := by exact_mod_cast hr
    rw [hr']; field_simp; ring
  · rw [ite_eq_right hpb] at hr
    have hr' : (roots a b p : ℝ) = (quadChar a b p : ℝ) + 1 := by exact_mod_cast hr
    rw [hr']; field_simp; ring

lemma movingFactor_bounds {a b p : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hp : p.Prime) {s : ℝ} (hs : 1 ≤ s) :
    1 / 2 ≤ movingFactor a b s p ∧ movingFactor a b s p ≤ 2 := by
  rw [movingFactor_prime ha hb hab hp hs]
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h2s : (2 : ℝ) ≤ (p : ℝ) ^ s := h2.trans (Real.self_le_rpow_of_one_le (by linarith) hs)
  have hpos : 0 < (p : ℝ) ^ s - 1 := by linarith
  split_ifs with hpb
  · have h1 : 1 / ((p : ℝ) ^ s - 1) ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have h0 : 0 ≤ 1 / ((p : ℝ) ^ s - 1) := by positivity
    constructor <;> linarith
  · by_cases he : p = 2
    · subst p
      have hq0 : quadChar a b 2 = 0 := quadChar_eq_zero_of_not_coprime (fun hc => by
        have h24 : 2 ∣ 4 * a * b := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) a) b
        have := Nat.dvd_gcd (dvd_refl 2) h24
        rw [hc] at this
        omega)
      rw [hq0]; norm_num
    · have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
      have h3s : (3 : ℝ) ≤ (p : ℝ) ^ s := h3.trans (Real.self_le_rpow_of_one_le (by linarith) hs)
      rcases quadChar_values a b p with hq | hq | hq <;> rw [hq] <;> push_cast <;>
        constructor <;> field_simp <;> linarith

lemma movingFactor_pos {a b p : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hp : p.Prime) {s : ℝ} (hs : 1 ≤ s) : 0 < movingFactor a b s p :=
  lt_of_lt_of_le (by norm_num) (movingFactor_bounds ha hb hab hp hs).1

lemma abs_movingLog_le_one {a b p : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {s : ℝ} (hs : 1 ≤ s) : |movingLog a b s p| ≤ 1 := by
  by_cases hp : p.Prime
  · rw [movingLog, ite_eq_left hp]
    obtain ⟨hlo, hhi⟩ := movingFactor_bounds ha hb hab hp hs
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    rw [abs_le]
    constructor
    · have h1 : -Real.log 2 ≤ Real.log (movingFactor a b s p) := by
        rw [← Real.log_inv, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
        exact Real.log_le_log (by norm_num) hlo
      linarith
    · exact (Real.log_le_log (by positivity) hhi).trans hlog2
  · simp [movingLog, hp]

set_option maxHeartbeats 500000 in
lemma movingLog_remainder {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {s : ℝ} (hs : 1 ≤ s) {p : ℕ} (hp4 : 4 ≤ p) (hpb : b < p) :
    |movingLog a b s p + dirWeight s p * signedRecip a b p| ≤ 6 * (1 / (p : ℝ) ^ 2) := by
  by_cases hp : p.Prime
  · rw [movingLog, signedRecip, ite_eq_left hp, ite_eq_left hp, dirWeight_eq hp.pos]
    have h0 : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    rw [show (p : ℝ) / (p : ℝ) ^ s * ((quadChar a b p : ℝ) / p) = (quadChar a b p : ℝ) / (p : ℝ) ^ s by
      field_simp]
    have hnd : ¬ p ∣ b := Nat.not_dvd_of_pos_of_lt hb hpb
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
    have hle := Real.self_le_rpow_of_one_le (show 1 ≤ (p : ℝ) by linarith) hs
    refine le_trans (b := 6 * (1 / ((p : ℝ) ^ s) ^ 2)) ?_ (by gcongr)
    have h1 : 0 < (p : ℝ) ^ s - 1 := by linarith
    have h2 : 0 < (p : ℝ) ^ s - 2 := by linarith
    have hmf : movingFactor a b s p = 1 - (quadChar a b p : ℝ) / ((p : ℝ) ^ s - 1) := by
      rw [movingFactor_prime ha hb hab hp hs, ite_eq_right hnd]
    rw [abs_le]
    constructor
    · refine le_trans ?_ (add_le_add_left (Real.one_sub_inv_le_log_of_pos (movingFactor_pos ha hb hab hp hs)) _)
      rw [hmf]
      rcases quadChar_values a b p with hq | hq | hq <;> rw [hq] <;> push_cast
      · simp; positivity
      · rw [show 1 - 1 / ((p : ℝ) ^ s - 1) = ((p : ℝ) ^ s - 2) / ((p : ℝ) ^ s - 1) by field_simp; ring]
        field_simp; nlinarith
      · rw [show 1 - -1 / ((p : ℝ) ^ s - 1) = (p : ℝ) ^ s / ((p : ℝ) ^ s - 1) by field_simp; ring]
        field_simp; nlinarith
    · refine le_trans (add_le_add_left (Real.log_le_sub_one_of_pos (movingFactor_pos ha hb hab hp hs)) _) ?_
      rw [hmf]
      rcases quadChar_values a b p with hq | hq | hq <;> rw [hq] <;> push_cast <;> field_simp <;> nlinarith
  · simp [movingLog, signedRecip, hp]

lemma movingLog_error {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {s : ℝ} (hs : 1 < s) (p : ℕ) :
    |movingLog a b s p - dirWeight s p * logFactor a b p| ≤
      (if p < max 4 (b + 1) then (2 : ℝ) else 0) + 12 * (1 / (p : ℝ) ^ 2) := by
  by_cases hp : p = 0
  · simp [hp, movingLog, logFactor, Nat.not_prime_zero]
  have hd := dirWeight_abel.1 s hs p (Nat.pos_of_ne_zero hp)
  by_cases hlt : p < max 4 (b + 1)
  · rw [ite_eq_left hlt]
    have h1 := abs_movingLog_le_one ha hb hab hs.le (p := p)
    have h2 : |logFactor a b p| ≤ 1 := by
      have := abs_movingLog_le_one ha hb hab le_rfl (p := p)
      simpa [movingLog, movingFactor_one, logFactor] using this
    have h3 : |dirWeight s p * logFactor a b p| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hd.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hd.2.1).trans h2
    have hsub := (abs_sub _ _).trans (add_le_add h1 h3)
    linarith [show (0 : ℝ) ≤ 12 * (1 / (p : ℝ) ^ 2) by positivity]
  · rw [ite_eq_right hlt, zero_add]
    have hp4 : 4 ≤ p := (le_max_left 4 (b + 1)).trans (le_of_not_gt hlt)
    have hpb : b < p := Nat.lt_of_succ_le ((le_max_right 4 (b + 1)).trans (le_of_not_gt hlt))
    have ht := movingLog_remainder ha hb hab le_rfl hp4 hpb (s := 1)
    simp only [movingLog, movingFactor_one, dirWeight, sub_self, mul_zero, Real.exp_zero, one_mul] at ht
    have h1 : |dirWeight s p * (logFactor a b p + signedRecip a b p)| ≤ 6 * (1 / (p : ℝ) ^ 2) := by
      rw [abs_mul, abs_of_nonneg hd.1]; exact (mul_le_of_le_one_left (abs_nonneg _) hd.2.1).trans ht
    refine le_trans (le_of_eq (congrArg abs ?_)) ((abs_sub _ _).trans
      ((add_le_add (movingLog_remainder ha hb hab hs.le hp4 hpb) h1).trans_eq (by ring)))
    ring

lemma movingLog_cont {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (p : ℕ) :
    ContinuousAt (fun s => movingLog a b s p) 1 := by
  by_cases hp : p.Prime
  · have h1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.one_lt
    have h0 : (0 : ℝ) < p := by linarith
    simp only [movingLog, ite_eq_left hp]
    apply ContinuousAt.log _ (by rw [movingFactor_one]; exact (factor_pos ha hb hab hp).ne')
    have hd : 1 - 1 / (p : ℝ) ^ (1 : ℝ) ≠ 0 := by
      rw [Real.rpow_one]; exact (sub_pos.mpr ((div_lt_iff₀ h0).mpr (by linarith))).ne'
    unfold movingFactor rootEuler
    refine ContinuousAt.div (f := fun s : ℝ => 1 - roots a b p / (p : ℝ) ^ s)
      (g := fun s : ℝ => 1 - 1 / (p : ℝ) ^ s) ?_ ?_ hd <;> fun_prop (disch := positivity)
  · simp [movingLog, hp, continuousAt_const]

set_option maxHeartbeats 800000 in
theorem movingLog_limit {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    Tendsto (fun r : ℝ × ℕ =>
      ∏ p ∈ Nat.primesBelow (r.2 + 1), movingFactor a b r.1 p)
      ((𝓝[>] 1) ×ˢ atTop) (𝓝 (psi a b 1)) := by
  let F := fun (r : ℝ × ℕ) (p : ℕ) => if p ∈ Icc 1 r.2 then
    movingLog a b r.1 p - dirWeight r.1 p * logFactor a b p else 0
  have hfst : Tendsto (@Prod.fst ℝ ℕ) ((𝓝[>] 1) ×ˢ atTop) (𝓝[>] 1) := tendsto_fst
  have hsnd : Tendsto (@Prod.snd ℝ ℕ) ((𝓝[>] 1) ×ˢ atTop) atTop := tendsto_snd
  have hv : ∀ᶠ r : ℝ × ℕ in (𝓝[>] 1) ×ˢ atTop, 1 < r.1 := hfst.eventually self_mem_nhdsWithin
  have hb_fin : Summable (fun p : ℕ => if p < max 4 (b + 1) then (2 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := range (max 4 (b + 1))) fun p hp =>
      ite_eq_right (by simpa [mem_range] using hp)
  have hb_dom := hb_fin.add ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left 12)
  have ht : Tendsto (fun r => ∑' p, F r p) ((𝓝[>] 1) ×ˢ atTop) (𝓝 0) := by
    rw [← tsum_zero (β := ℕ) (α := ℝ)]
    refine tendsto_tsum_of_dominated_convergence hb_dom (fun p => ?_) ?_
    · by_cases hp : p = 0
      · simp [F, hp]
      have he : movingLog a b 1 p - 1 * logFactor a b p = 0 := by simp [movingLog, movingFactor_one, logFactor]
      rw [← he]
      refine (((movingLog_cont ha hb hab p).continuousWithinAt.tendsto.comp hfst).sub
        (((dirWeight_abel.2 p (Nat.pos_of_ne_zero hp)).comp hfst).mul_const (logFactor a b p))).congr' ?_
      filter_upwards [hsnd.eventually (eventually_ge_atTop p)] with r hr
      exact (ite_eq_left (mem_Icc.mpr ⟨Nat.pos_of_ne_zero hp, hr⟩)).symm
    · filter_upwards [hv] with r hr
      intro p
      unfold F; split
      · rw [Real.norm_eq_abs]; exact movingLog_error ha hb hab hr p
      · rw [norm_zero]; split_ifs <;> positivity
  obtain ⟨L, hlim⟩ := logFactor_limit ha hb hab
  have h0 : logFactor a b 0 = 0 := by simp [logFactor, Nat.not_prime_zero]
  have hl := abel_limit (f := logFactor a b) (hlim.congr (fun N => (firstTerms_range h0 N).symm)) dirWeight_abel
  have he (s : ℝ) (hs : 1 ≤ s) (N : ℕ) :
      Real.exp (firstTerms (movingLog a b s) N) = ∏ p ∈ Nat.primesBelow (N + 1), movingFactor a b s p := by
    rw [firstTerms_range (by simp [movingLog, Nat.not_prime_zero]), Real.exp_sum, Nat.primesBelow_eq_filter_range, prod_filter]
    refine prod_congr rfl fun p _ => ?_
    by_cases hp : p.Prime
    · simp [movingLog, hp, Real.exp_log (movingFactor_pos ha hb hab hp hs)]
    · simp [movingLog, hp]
  have hpsi : Real.exp L = psi a b 1 := by
    refine tendsto_nhds_unique hlim.rexp ((psi_one ha hb hab).2.congr fun N => ?_)
    rw [← firstTerms_range h0, trunc, ← prime_range, ← Nat.primesBelow_eq_filter_range]
    have hm : movingLog a b 1 = logFactor a b := by funext p; simp [movingLog, movingFactor_one, logFactor]
    simpa only [hm, movingFactor_one] using (he 1 le_rfl N).symm
  rw [← hpsi, ← zero_add L]
  refine (ht.add hl).rexp.congr' ?_
  filter_upwards [hv] with r hr
  rw [tsum_eq_sum (s := Icc 1 r.2) (fun p hp => by simp only [F, ite_eq_right hp])]
  refine Eq.trans (congrArg Real.exp ?_) (he _ hr.le _)
  rw [firstTerms, firstTerms, ← sum_add_distrib]
  exact sum_congr rfl fun p hp => by simp only [F, ite_eq_left hp, sub_add_cancel]

lemma rootDeleted_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (q : ℕ) :
    0 < rootDeleted a b q 1 := by
  refine prod_pos fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  have h1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp'.one_lt
  have hd : 0 < 1 - 1 / (p : ℝ) := sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < (p : ℝ))).mpr
    (by linarith))
  have ht := factor_pos ha hb hab hp'
  rw [factor, lt_div_iff₀ hd, zero_mul] at ht
  simpa [rootEuler] using ht

lemma rootDeleted_cont (a b q : ℕ) : ContinuousAt (rootDeleted a b q) 1 := by
  unfold rootDeleted
  refine tendsto_finsetProd _ fun p hp => ?_
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
  change ContinuousAt (fun s => rootEuler a b s p) 1
  unfold rootEuler; fun_prop (disch := positivity)

theorem rootF_residue {a b q : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hq : 0 < q) :
    Tendsto (fun s : ℝ => rootF a b q s / (s - 1)) (𝓝[>] 1) (𝓝 (psi a b 1 / rootDeleted a b q 1)) := by
  have he : Tendsto (fun s : ℝ => rootF a b q s * rootDeleted a b q s * (∑' n : ℕ, 1 / (n : ℝ) ^ s))
      (𝓝[>] 1) (𝓝 (psi a b 1)) := by
    refine abel_extract (movingLog_limit ha hb hab) fun s hs => ((rootEuler_limit ha hb hab hq hs).mul
      (zetaEuler_limit hs)).congr' ?_
    exact Eventually.of_forall fun N => by simp only [movingFactor, div_eq_mul_inv, prod_mul_distrib]
  have hd : Tendsto (rootDeleted a b q) (𝓝[>] 1) (𝓝 (rootDeleted a b q 1)) :=
    (rootDeleted_cont a b q).continuousWithinAt.tendsto
  have hZ := tendsto_sub_mul_tsum_nat_rpow
  have ht := (he.div (hd.mul hZ) (by simpa using (rootDeleted_pos ha hb hab q).ne'))
  rw [mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [hd.eventually_ne (rootDeleted_pos ha hb hab q).ne', hZ.eventually_ne one_ne_zero] with s hq' hs
  have hz := (mul_ne_zero_iff.mp hs).2
  change rootF a b q s * rootDeleted a b q s * (∑' n : ℕ, 1 / (n : ℝ) ^ s) /
    (rootDeleted a b q s * ((s - 1) * (∑' n : ℕ, 1 / (n : ℝ) ^ s))) = _
  field_simp

theorem rootValue_zero {a b q : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hq : 0 < q) :
    rootValue a b q 0 = 0 := by
  have ht : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝 0) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (1 : ℝ)) (𝓝 1)).sub_const 1
  have he := (rootF_residue ha hb hab hq).mul ht
  rw [mul_zero] at he
  refine tendsto_nhds_unique (rootF_value ha hb hab hq) (he.congr' ?_)
  filter_upwards [show ∀ᶠ s : ℝ in 𝓝[>] 1, 1 < s from self_mem_nhdsWithin] with s hs
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr hs.ne')

theorem rootValue_one {a b q : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hq : 0 < q) :
    -rootValue a b q 1 = psi a b 1 / rootDeleted a b q 1 := by
  have he := (rootF_slope ha hb hab hq).neg
  simp only [rootValue_zero ha hb hab hq, zero_sub, neg_div, neg_neg] at he
  exact tendsto_nhds_unique he (rootF_residue ha hb hab hq)

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
