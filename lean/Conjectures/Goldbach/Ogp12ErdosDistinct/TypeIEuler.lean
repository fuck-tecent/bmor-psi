import Conjectures.Goldbach.Ogp12ErdosDistinct.TypeIDirichlet

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Filter Finset Topology
noncomputable section

def movingFactor (s : ℝ) (p : ℕ) := rootEuler s p / (1 - 1 / (p : ℝ) ^ s)

def movingLog (s : ℝ) (p : ℕ) := if p.Prime then Real.log (movingFactor s p) else 0

lemma movingFactor_one (p : ℕ) : movingFactor 1 p = factor p := by
  simp [movingFactor, rootEuler, factor]

lemma movingFactor_prime {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 1 ≤ s) :
    movingFactor s p = 1 - (ZMod.χ₄ p : ℝ) / ((p : ℝ) ^ s - 1) := by
  have hx : 1 < (p : ℝ) ^ s := Real.one_lt_rpow (Nat.one_lt_cast.mpr hp.one_lt) (by linarith)
  have hr : (roots p : ℝ) = (ZMod.χ₄ p : ℝ) + 1 := by exact_mod_cast roots_eq hp
  have ht : 0 < (p : ℝ) ^ s - 1 := by linarith
  have hx' : 0 < (p : ℝ) ^ s := by linarith
  rw [movingFactor, rootEuler, hr, show 1 - 1 / (p : ℝ) ^ s = ((p : ℝ) ^ s - 1) / (p : ℝ) ^ s by
    field_simp]
  field_simp
  ring

lemma movingFactor_pos {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 1 ≤ s) :
    0 < movingFactor s p := by
  rw [movingFactor_prime hp hs]
  by_cases he : p = 2
  · subst p; norm_num [ZMod.χ₄_nat_eq_if_mod_four]
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
  have hle : (3 : ℝ) ≤ (p : ℝ) ^ s := h3.trans (Real.self_le_rpow_of_one_le (by linarith) hs)
  have hpos : 0 < (p : ℝ) ^ s - 1 := by linarith
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> push_cast <;> field_simp <;> linarith

set_option maxHeartbeats 500000 in
lemma movingLog_remainder {s : ℝ} (hs : 1 ≤ s) (p : ℕ) :
    |movingLog s p + dirWeight s p * signedRecip p| ≤ 6 * (1 / (p : ℝ) ^ 2) := by
  by_cases hp : p.Prime
  · rw [movingLog, signedRecip, ite_eq_left hp, ite_eq_left hp, dirWeight_eq hp.pos]
    have h0 : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    rw [show (p : ℝ) / (p : ℝ) ^ s * ((ZMod.χ₄ p : ℝ) / p) = (ZMod.χ₄ p : ℝ) / (p : ℝ) ^ s by
      field_simp]
    by_cases he : p = 2
    · rw [movingFactor_prime hp hs]; subst p; norm_num [ZMod.χ₄_nat_eq_if_mod_four]
    have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
    have hle := Real.self_le_rpow_of_one_le (show 1 ≤ (p : ℝ) by linarith) hs
    refine le_trans (b := 6 * (1 / ((p : ℝ) ^ s) ^ 2)) ?_ (by gcongr)
    have h1 : 0 < (p : ℝ) ^ s - 1 := by linarith
    have h2 : 0 < (p : ℝ) ^ s - 2 := by linarith
    rw [abs_le]
    constructor
    · refine le_trans ?_ (add_le_add_left (Real.one_sub_inv_le_log_of_pos (movingFactor_pos hp hs)) _)
      rw [movingFactor_prime hp hs, ZMod.χ₄_nat_eq_if_mod_four]
      split_ifs <;> push_cast
      · simp; positivity
      · rw [show 1 - 1 / ((p : ℝ) ^ s - 1) = ((p : ℝ) ^ s - 2) / ((p : ℝ) ^ s - 1) by field_simp; ring]
        field_simp; nlinarith
      · rw [show 1 - -1 / ((p : ℝ) ^ s - 1) = (p : ℝ) ^ s / ((p : ℝ) ^ s - 1) by field_simp; ring]
        field_simp; nlinarith
    · refine le_trans (add_le_add_left (Real.log_le_sub_one_of_pos (movingFactor_pos hp hs)) _) ?_
      rw [movingFactor_prime hp hs, ZMod.χ₄_nat_eq_if_mod_four]
      split_ifs <;> push_cast <;> field_simp <;> nlinarith
  · simp [movingLog, signedRecip, hp]

lemma movingLog_error {s : ℝ} (hs : 1 < s) (p : ℕ) :
    |movingLog s p - dirWeight s p * logFactor p| ≤ 12 * (1 / (p : ℝ) ^ 2) := by
  by_cases hp : p = 0
  · simp [hp, movingLog, logFactor, Nat.not_prime_zero]
  have hd := dirWeight_abel.1 s hs p (Nat.pos_of_ne_zero hp)
  have ht := movingLog_remainder le_rfl p (s := 1)
  simp only [movingLog, movingFactor_one, dirWeight, sub_self, mul_zero, Real.exp_zero, one_mul] at ht
  have h1 : |dirWeight s p * (logFactor p + signedRecip p)| ≤ 6 * (1 / (p : ℝ) ^ 2) := by
    rw [abs_mul, abs_of_nonneg hd.1]; exact (mul_le_of_le_one_left (abs_nonneg _) hd.2.1).trans ht
  refine le_trans (le_of_eq (congrArg abs ?_)) ((abs_sub _ _).trans
    ((add_le_add (movingLog_remainder hs.le p) h1).trans_eq (by ring)))
  ring

lemma movingLog_cont (p : ℕ) : ContinuousAt (fun s => movingLog s p) 1 := by
  by_cases hp : p.Prime
  · have h1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.one_lt
    have h0 : (0 : ℝ) < p := by linarith
    simp only [movingLog, ite_eq_left hp]
    apply ContinuousAt.log _ (by rw [movingFactor_one]; exact (factor_pos hp).ne')
    have hd : 1 - 1 / (p : ℝ) ^ (1 : ℝ) ≠ 0 := by
      rw [Real.rpow_one]; exact (sub_pos.mpr ((div_lt_iff₀ h0).mpr (by linarith))).ne'
    unfold movingFactor rootEuler
    refine ContinuousAt.div (f := fun s : ℝ => 1 - roots p / (p : ℝ) ^ s)
      (g := fun s : ℝ => 1 - 1 / (p : ℝ) ^ s) ?_ ?_ hd <;> fun_prop (disch := positivity)
  · simp [movingLog, hp, continuousAt_const]

set_option maxHeartbeats 800000 in
theorem movingLog_limit : Tendsto (fun r : ℝ × ℕ =>
    ∏ p ∈ Nat.primesBelow (r.2 + 1), movingFactor r.1 p)
    ((𝓝[>] 1) ×ˢ atTop) (𝓝 (psi 1)) := by
  let F := fun (r : ℝ × ℕ) (p : ℕ) => if p ∈ Icc 1 r.2 then
    movingLog r.1 p - dirWeight r.1 p * logFactor p else 0
  have hfst : Tendsto (@Prod.fst ℝ ℕ) ((𝓝[>] 1) ×ˢ atTop) (𝓝[>] 1) := tendsto_fst
  have hsnd : Tendsto (@Prod.snd ℝ ℕ) ((𝓝[>] 1) ×ˢ atTop) atTop := tendsto_snd
  have hv : ∀ᶠ r : ℝ × ℕ in (𝓝[>] 1) ×ˢ atTop, 1 < r.1 := hfst.eventually self_mem_nhdsWithin
  have hb := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left 12
  have ht : Tendsto (fun r => ∑' p, F r p) ((𝓝[>] 1) ×ˢ atTop) (𝓝 0) := by
    rw [← tsum_zero (β := ℕ) (α := ℝ)]
    refine tendsto_tsum_of_dominated_convergence hb (fun p => ?_) ?_
    · by_cases hp : p = 0
      · simp [F, hp]
      have he : movingLog 1 p - 1 * logFactor p = 0 := by simp [movingLog, movingFactor_one, logFactor]
      rw [← he]
      refine (((movingLog_cont p).continuousWithinAt.tendsto.comp hfst).sub
        (((dirWeight_abel.2 p (Nat.pos_of_ne_zero hp)).comp hfst).mul_const (logFactor p))).congr' ?_
      filter_upwards [hsnd.eventually (eventually_ge_atTop p)] with r hr
      exact (ite_eq_left (mem_Icc.mpr ⟨Nat.pos_of_ne_zero hp, hr⟩)).symm
    · filter_upwards [hv] with r hr
      intro p
      unfold F; split
      · rw [Real.norm_eq_abs]; exact movingLog_error hr p
      · rw [norm_zero]; positivity
  obtain ⟨b, hlim⟩ := logFactor_limit
  have h0 : logFactor 0 = 0 := by simp [logFactor, Nat.not_prime_zero]
  have hl := abel_limit (f := logFactor) (hlim.congr (fun N => (firstTerms_range h0 N).symm)) dirWeight_abel
  have he (s : ℝ) (hs : 1 ≤ s) (N : ℕ) :
      Real.exp (firstTerms (movingLog s) N) = ∏ p ∈ Nat.primesBelow (N + 1), movingFactor s p := by
    rw [firstTerms_range (by simp [movingLog, Nat.not_prime_zero]), Real.exp_sum, Nat.primesBelow_eq_filter_range, prod_filter]
    refine prod_congr rfl fun p _ => ?_
    by_cases hp : p.Prime
    · simp [movingLog, hp, Real.exp_log (movingFactor_pos hp hs)]
    · simp [movingLog, hp]
  have hpsi : Real.exp b = psi 1 := by
    refine tendsto_nhds_unique hlim.rexp (psi_one.2.congr fun N => ?_)
    rw [← firstTerms_range h0, trunc, ← prime_range, ← Nat.primesBelow_eq_filter_range]
    have hm : movingLog 1 = logFactor := by funext p; simp [movingLog, movingFactor_one, logFactor]
    simpa only [hm, movingFactor_one] using (he 1 le_rfl N).symm
  rw [← hpsi, ← zero_add b]
  refine (ht.add hl).rexp.congr' ?_
  filter_upwards [hv] with r hr
  rw [tsum_eq_sum (s := Icc 1 r.2) (fun p hp => by simp only [F, ite_eq_right hp])]
  refine Eq.trans (congrArg Real.exp ?_) (he _ hr.le _)
  rw [firstTerms, firstTerms, ← sum_add_distrib]
  exact sum_congr rfl fun p hp => by simp only [F, ite_eq_left hp, sub_add_cancel]

lemma rootDeleted_pos (q : ℕ) : 0 < rootDeleted q 1 := by
  refine prod_pos fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  have h1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp'.one_lt
  have hd : 0 < 1 - 1 / (p : ℝ) := sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < (p : ℝ))).mpr
    (by linarith))
  have ht := factor_pos hp'
  rw [factor, lt_div_iff₀ hd, zero_mul] at ht
  simpa [rootEuler] using ht

lemma rootDeleted_cont (q : ℕ) : ContinuousAt (rootDeleted q) 1 := by
  unfold rootDeleted
  refine tendsto_finsetProd _ fun p hp => ?_
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
  change ContinuousAt (fun s => rootEuler s p) 1
  unfold rootEuler; fun_prop (disch := positivity)

theorem rootF_residue {q : ℕ} (hq : 0 < q) :
    Tendsto (fun s : ℝ => rootF q s / (s - 1)) (𝓝[>] 1) (𝓝 (psi 1 / rootDeleted q 1)) := by
  have he : Tendsto (fun s : ℝ => rootF q s * rootDeleted q s * (∑' n : ℕ, 1 / (n : ℝ) ^ s))
      (𝓝[>] 1) (𝓝 (psi 1)) := by
    refine abel_extract movingLog_limit fun s hs => ((rootEuler_limit hq hs).mul
      (zetaEuler_limit hs)).congr' ?_
    exact Eventually.of_forall fun N => by simp only [movingFactor, div_eq_mul_inv, prod_mul_distrib]
  have hd : Tendsto (rootDeleted q) (𝓝[>] 1) (𝓝 (rootDeleted q 1)) :=
    (rootDeleted_cont q).continuousWithinAt.tendsto
  have hZ := tendsto_sub_mul_tsum_nat_rpow
  have ht := (he.div (hd.mul hZ) (by simpa using (rootDeleted_pos q).ne'))
  rw [mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [hd.eventually_ne (rootDeleted_pos q).ne', hZ.eventually_ne one_ne_zero] with s hq' hs
  have hz := (mul_ne_zero_iff.mp hs).2
  change rootF q s * rootDeleted q s * (∑' n : ℕ, 1 / (n : ℝ) ^ s) /
    (rootDeleted q s * ((s - 1) * (∑' n : ℕ, 1 / (n : ℝ) ^ s))) = _
  field_simp

theorem rootValue_zero {q : ℕ} (hq : 0 < q) : rootValue q 0 = 0 := by
  have ht : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝 0) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (1 : ℝ)) (𝓝 1)).sub_const 1
  have he := (rootF_residue hq).mul ht
  rw [mul_zero] at he
  refine tendsto_nhds_unique (rootF_value hq) (he.congr' ?_)
  filter_upwards [show ∀ᶠ s : ℝ in 𝓝[>] 1, 1 < s from self_mem_nhdsWithin] with s hs
  exact div_mul_cancel₀ _ (sub_ne_zero.mpr hs.ne')

theorem rootValue_one {q : ℕ} (hq : 0 < q) : -rootValue q 1 = psi 1 / rootDeleted q 1 := by
  have he := (rootF_slope hq).neg
  simp only [rootValue_zero hq, zero_sub, neg_div, neg_neg] at he
  exact tendsto_nhds_unique he (rootF_residue hq)

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
