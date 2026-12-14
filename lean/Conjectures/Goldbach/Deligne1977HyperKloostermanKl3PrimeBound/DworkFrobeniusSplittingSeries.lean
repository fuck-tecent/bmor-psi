import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.DworkFrobeniusRadiiOperators

/- Adapted from Google DeepMind formal-papers under Apache-2.0.
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/DworkFrobeniusOp.lean
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE
-/

noncomputable section

namespace Dwork

open Filter Topology
open scoped BigOperators NNReal

section SplittingCoeff

def dworkThetaCoeff (p : ℕ) [Fact p.Prime] (s : ℤˣ) (k : ℕ) : ℂ_[p] :=
  (if s = 1 then (artinHasseCoeff p k : ℂ_[p]) else (artinHasseInvCoeff p k : ℂ_[p])) *
    (dworkGamma p) ^ k

def dworkThetaSigned (p : ℕ) [Fact p.Prime] (s : ℤˣ) (y : ℂ_[p]) : ℂ_[p] :=
  if s = 1 then dworkTheta p y else dworkThetaInv p y

@[simp] lemma dworkThetaCoeff_zero (p : ℕ) [Fact p.Prime] (s : ℤˣ) :
    dworkThetaCoeff p s 0 = 1 := by simp [dworkThetaCoeff]

@[simp] lemma dworkThetaSigned_one (p : ℕ) [Fact p.Prime] (y : ℂ_[p]) :
    dworkThetaSigned p 1 y = dworkTheta p y := rfl

@[simp] lemma dworkThetaSigned_neg_one (p : ℕ) [Fact p.Prime] (y : ℂ_[p]) :
    dworkThetaSigned p (-1) y = dworkThetaInv p y := by simp [dworkThetaSigned]

lemma norm_dworkThetaCoeff_le (p : ℕ) [Fact p.Prime] (s : ℤˣ) (k : ℕ) :
    ‖dworkThetaCoeff p s k‖ ≤ (p : ℝ) ^ (-(k : ℝ) / ((p : ℝ) - 1)) := by
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  rw [dworkThetaCoeff, norm_mul, norm_pow, norm_dworkGamma, ← Real.rpow_natCast,
    ← Real.rpow_mul hp.le]
  have h1 : ‖if s = 1 then (artinHasseCoeff p k : ℂ_[p]) else (artinHasseInvCoeff p k : ℂ_[p])‖ ≤
      1 := by
    split_ifs
    · exact norm_artinHasseCoeff_le_one k
    · exact norm_artinHasseInvCoeff_le_one k
  refine (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hp.le _)).trans_eq ?_
  rw [one_mul]; congr 1; ring

private lemma mul_dworkThetaCoeff_eq (p : ℕ) [Fact p.Prime] (s : ℤˣ) (k : ℕ) :
    (k : ℂ_[p]) * dworkThetaCoeff p s k =
      ((s : ℤ) : ℂ_[p]) *
        ∑ ij ∈ Finset.antidiagonal k,
          (if ij.1 ≠ 0 ∧ p ^ Nat.log p ij.1 = ij.1 then (dworkGamma p) ^ ij.1 else 0) *
            dworkThetaCoeff p s ij.2 := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hps : ∀ (f : PowerSeries ℚ) (c : ℚ),
      PowerSeries.X * PowerSeries.derivative f = (c • primePowIndicator p) * f →
      ((k : ℂ_[p]) * ((PowerSeries.coeff k f : ℚ) : ℂ_[p])) * (dworkGamma p) ^ k =
        (c : ℂ_[p]) * ∑ ij ∈ Finset.antidiagonal k,
          (if ij.1 ≠ 0 ∧ p ^ Nat.log p ij.1 = ij.1 then (dworkGamma p) ^ ij.1 else 0) *
            (((PowerSeries.coeff ij.2 f : ℚ) : ℂ_[p]) * (dworkGamma p) ^ ij.2) := by
    intro f c hf
    have hcoeff : (k : ℚ) * PowerSeries.coeff k f =
        c * PowerSeries.coeff k (primePowIndicator p * f) := by
      have h := congr_arg (PowerSeries.coeff k) hf
      rw [smul_mul_assoc, map_smul, smul_eq_mul] at h
      cases k with
      | zero => simp only [Nat.cast_zero, zero_mul, PowerSeries.coeff_zero_X_mul] at h ⊢; exact h
      | succ k =>
          rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative] at h
          push_cast; linear_combination h
    have hcast := congr_arg (fun q : ℚ => (q : ℂ_[p]) * (dworkGamma p) ^ k) hcoeff
    simp only [Rat.cast_mul, Rat.cast_natCast, PowerSeries.coeff_mul, Rat.cast_sum,
      Finset.sum_mul, Finset.mul_sum] at hcast
    rw [hcast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij hij => ?_
    have hsum := Finset.mem_antidiagonal.mp hij
    rw [coeff_primePowIndicator]
    split_ifs
    · rw [Rat.cast_one, one_mul, ← hsum, pow_add]; ring
    · simp
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa [dworkThetaCoeff, mul_assoc] using
      hps (artinHasseSeries p) 1 (by simpa using X_mul_derivative_artinHasseSeries hp)
  · have hne : (-1 : ℤˣ) ≠ 1 := by decide
    simpa [dworkThetaCoeff, hne, mul_assoc] using
      hps (artinHasseInvSeries p) (-1)
        (by simpa [neg_smul] using X_mul_derivative_artinHasseInvSeries hp)

end SplittingCoeff

section SplittingSeries

variable {p : ℕ} [Fact p.Prime]

def dworkThetaSeries {n : ℕ} {ρ : ℝ} (hρ : ρ < 1 / ((p : ℝ) - 1)) (s : ℤˣ) :
    DworkSpace p n ρ :=
  DworkSpace.ofFun (fun v => ∏ j : Fin n, dworkThetaCoeff p s (v j)) <| by
    have hp : p.Prime := Fact.out
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    set δ : ℝ := 1 / ((p : ℝ) - 1) - ρ
    have hlt : (p : ℝ) ^ (-δ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr (sub_pos.mpr hρ))
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hp_pos.le _) hlt)) ε hε
    set S : Finset (Fin n → ℕ) := Fintype.piFinset fun _ : Fin n => Finset.range N
    filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (dworkWeight p n ρ v).2.le)]
    have hge : N ≤ ∑ j : Fin n, v j := by
      by_contra hltN
      apply hv; rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro j; rw [Finset.mem_range]
      exact lt_of_le_of_lt (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
        (lt_of_not_ge hltN)
    have hbd : ‖∏ j : Fin n, dworkThetaCoeff p s (v j)‖ * (dworkWeight p n ρ v).1 ≤
        ((p : ℝ) ^ (-δ)) ^ (∑ j : Fin n, v j) := by
      rw [norm_prod, dworkWeight_val, Finset.mul_sum, Real.rpow_sum_of_pos hp_pos,
        ← Finset.prod_mul_distrib]
      calc ∏ j : Fin n, ‖dworkThetaCoeff p s (v j)‖ * (p : ℝ) ^ (ρ * (v j : ℝ))
          ≤ ∏ j : Fin n, (p : ℝ) ^ (-(v j : ℝ) / ((p : ℝ) - 1)) * (p : ℝ) ^ (ρ * (v j : ℝ)) :=
            Finset.prod_le_prod₀ (fun j _ => mul_nonneg (norm_nonneg _)
              (Real.rpow_nonneg hp_pos.le _))
              (fun j _ => mul_le_mul_of_nonneg_right (norm_dworkThetaCoeff_le p s (v j))
                (Real.rpow_nonneg hp_pos.le _))
        _ = ∏ j : Fin n, ((p : ℝ) ^ (-δ)) ^ (v j) := Finset.prod_congr rfl fun j _ => by
            rw [← Real.rpow_add hp_pos, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
            congr 1; simp only [δ]; ring
        _ = ((p : ℝ) ^ (-δ)) ^ (∑ j : Fin n, v j) := by rw [Finset.prod_pow_eq_pow_sum]
    have hval := hN _ hge
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (pow_nonneg (Real.rpow_nonneg hp_pos.le _) _)] at hval
    exact hbd.trans_lt hval

@[simp] lemma coeff_dworkThetaSeries {n : ℕ} {ρ : ℝ} (hρ : ρ < 1 / ((p : ℝ) - 1)) (s : ℤˣ)
    (v : Fin n → ℕ) :
    (dworkThetaSeries hρ s).coeff v = ∏ j : Fin n, dworkThetaCoeff p s (v j) := rfl

lemma dworkThetaSeries_mul_neg {n : ℕ} {ρ : ℝ} (hρ : ρ < 1 / ((p : ℝ) - 1)) (s : ℤˣ) :
    (dworkThetaSeries hρ s : DworkSpace p n ρ) * dworkThetaSeries hρ (-s) = 1 := by
  apply DworkSpace.ext; intro v; rw [DworkSpace.coeff_mul, DworkSpace.coeff_one]
  have h1 : ∀ k : ℕ, (∑ a ∈ Finset.Iic k, dworkThetaCoeff p s a * dworkThetaCoeff p (-s) (k - a)) =
      if k = 0 then 1 else 0 := fun k => by
    have hanti : (∑ a ∈ Finset.Iic k, dworkThetaCoeff p s a * dworkThetaCoeff p (-s) (k - a)) =
        ∑ ij ∈ Finset.antidiagonal k, dworkThetaCoeff p s ij.1 * dworkThetaCoeff p (-s) ij.2 :=
      Finset.sum_nbij' (fun a => (a, k - a)) Prod.fst
        (fun a ha => Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le (Finset.mem_Iic.mp ha)))
        (fun ij hij => Finset.mem_Iic.mpr (by have := Finset.mem_antidiagonal.mp hij; omega))
        (fun _ _ => rfl)
        (fun ij hij => Prod.ext rfl (by have := Finset.mem_antidiagonal.mp hij; dsimp; omega))
        (fun _ _ => rfl)
    rw [hanti]
    have hprod : (∑ ij ∈ Finset.antidiagonal k,
        dworkThetaCoeff p s ij.1 * dworkThetaCoeff p (-s) ij.2) =
        ((PowerSeries.coeff k (artinHasseSeries p * artinHasseInvSeries p) : ℚ) : ℂ_[p]) *
          (dworkGamma p) ^ k := by
      rw [PowerSeries.coeff_mul, Rat.cast_sum, Finset.sum_mul]
      have hne : (-1 : ℤˣ) ≠ 1 := by decide
      rcases Int.units_eq_one_or s with rfl | rfl
      · refine Finset.sum_congr rfl fun ij hij => ?_
        have hadd := Finset.mem_antidiagonal.mp hij
        simp only [dworkThetaCoeff, ↓reduceIte, hne, Rat.cast_mul, coeff_artinHasseSeries,
          coeff_artinHasseInvSeries]
        rw [← hadd, pow_add]; ring
      · refine Finset.sum_nbij' Prod.swap Prod.swap
          (fun ij hij => Finset.mem_antidiagonal.mpr
            (by rw [add_comm]; exact Finset.mem_antidiagonal.mp hij))
          (fun ij hij => Finset.mem_antidiagonal.mpr
            (by rw [add_comm]; exact Finset.mem_antidiagonal.mp hij))
          (fun _ _ => rfl) (fun _ _ => rfl) fun ij hij => ?_
        have hadd := Finset.mem_antidiagonal.mp hij
        simp only [dworkThetaCoeff, neg_neg, ↓reduceIte, hne, Rat.cast_mul,
          coeff_artinHasseSeries, coeff_artinHasseInvSeries, Prod.fst_swap, Prod.snd_swap]
        rw [← hadd, pow_add]; ring
    rw [hprod, artinHasseSeries_mul_inv, PowerSeries.coeff_one]
    split_ifs with hk0
    · subst hk0; simp
    · simp
  have hpi : ∑ u ∈ multiIic v, (∏ j : Fin n, dworkThetaCoeff p s (u j)) *
      (∏ j : Fin n, dworkThetaCoeff p (-s) ((v - u) j)) =
      ∏ j : Fin n, ∑ a ∈ Finset.Iic (v j),
        dworkThetaCoeff p s a * dworkThetaCoeff p (-s) (v j - a) := by
    rw [Finset.prod_univ_sum]
    simp_rw [← Finset.prod_mul_distrib]
    have hset : multiIic v = Fintype.piFinset (fun j => Finset.Iic (v j)) := by
      ext u
      simp only [mem_multiIic, Fintype.mem_piFinset, Finset.mem_Iic]
      exact Iff.rfl
    exact Finset.sum_congr hset fun u _ => rfl
  simp_rw [coeff_dworkThetaSeries]
  rw [hpi]; simp_rw [h1]
  by_cases hv : v = 0
  · subst hv; simp
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hv)]
    have hex : ∃ j, v j ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr fun h => absurd h hj)

lemma eval_dworkThetaSeries {n : ℕ} {ρ : ℝ} (hρ : ρ < 1 / ((p : ℝ) - 1)) (s : ℤˣ)
    (x : Fin n → ℂ_[p]) (hx : ∀ l, ‖x l‖ ≤ (p : ℝ) ^ ρ) :
    DworkSpace.eval x hx (dworkThetaSeries hρ s) = ∏ j : Fin n, dworkThetaSigned p s (x j) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h1d : ∀ y : ℂ_[p], ‖y‖ ≤ (p : ℝ) ^ ρ →
      (∑' k : ℕ, dworkThetaCoeff p s k * y ^ k) = dworkThetaSigned p s y := fun y hy => by
    have hterm : ∀ k : ℕ, dworkThetaCoeff p s k * y ^ k =
        (if s = 1 then (artinHasseCoeff p k : ℂ_[p]) else (artinHasseInvCoeff p k : ℂ_[p])) *
          (dworkGamma p * y) ^ k := fun k => by rw [dworkThetaCoeff, mul_pow, mul_assoc]
    simp_rw [hterm]
    rcases Int.units_eq_one_or s with rfl | rfl
    · rw [dworkThetaSigned_one, dworkTheta_def]; simp
    · rw [dworkThetaSigned_neg_one]
      have hne : (-1 : ℤˣ) ≠ 1 := by decide
      simp only [hne, ↓reduceIte]; rfl
  have h1d_norm : ∀ y : ℂ_[p], ‖y‖ ≤ (p : ℝ) ^ ρ →
      Summable (fun k : ℕ => ‖dworkThetaCoeff p s k * y ^ k‖) := fun y hy => by
    set δ : ℝ := 1 / ((p : ℝ) - 1) - ρ
    have hlt : (p : ℝ) ^ (-δ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr (sub_pos.mpr hρ))
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (summable_geometric_of_lt_one (Real.rpow_nonneg hp_pos.le _) hlt)
    rw [norm_mul, norm_pow]
    calc ‖dworkThetaCoeff p s k‖ * ‖y‖ ^ k
        ≤ (p : ℝ) ^ (-(k : ℝ) / ((p : ℝ) - 1)) * ((p : ℝ) ^ ρ) ^ k :=
          mul_le_mul (norm_dworkThetaCoeff_le p s k)
            (pow_le_pow_left₀ (norm_nonneg y) hy k) (pow_nonneg (norm_nonneg y) k)
            (Real.rpow_nonneg hp_pos.le _)
      _ = ((p : ℝ) ^ (-δ)) ^ k := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, ← Real.rpow_add hp_pos,
            ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
          congr 1; simp only [δ]; ring
  have hmain : ∀ (m : ℕ) (y : Fin m → ℂ_[p]) (_hy : ∀ l, ‖y l‖ ≤ (p : ℝ) ^ ρ),
      Summable (fun v : Fin m → ℕ => ‖∏ j : Fin m, dworkThetaCoeff p s (v j) * y j ^ v j‖) ∧
      (∑' v : Fin m → ℕ, ∏ j : Fin m, dworkThetaCoeff p s (v j) * y j ^ v j) =
        ∏ j : Fin m, dworkThetaSigned p s (y j) := by
    intro m; induction m with
    | zero =>
        intro y _
        refine ⟨Summable.of_finite, ?_⟩
        rw [tsum_eq_single (0 : Fin 0 → ℕ) (fun v hv => absurd (Subsingleton.elim v 0) hv)]
        simp
    | succ m ih =>
        intro y hy
        let e : ℕ × (Fin m → ℕ) ≃ (Fin (m + 1) → ℕ) :=
          { toFun := fun kw => Fin.cons kw.1 kw.2
            invFun := fun v => (v 0, fun j => v j.succ)
            left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl)
            right_inv := fun _ => funext fun j => Fin.cases rfl (fun _ => rfl) j }
        have hterm : ∀ kw : ℕ × (Fin m → ℕ),
            (∏ j : Fin (m + 1), dworkThetaCoeff p s (e kw j) * y j ^ e kw j) =
            (dworkThetaCoeff p s kw.1 * y 0 ^ kw.1) *
              (∏ j : Fin m, dworkThetaCoeff p s (kw.2 j) * y j.succ ^ kw.2 j) := fun kw => by
          rw [Fin.prod_univ_succ]; rfl
        have h1 := h1d_norm (y 0) (hy 0)
        have h2 := ih (fun j => y j.succ) (fun j => hy j.succ)
        constructor
        · rw [← e.summable_iff]
          exact (h1.mul_norm h2.1).congr fun kw => by dsimp only [Function.comp_apply]; rw [hterm]
        · rw [← e.tsum_eq]
          simp_rw [hterm]
          rw [← tsum_mul_tsum_of_summable_norm h1 h2.1, h1d (y 0) (hy 0), h2.2,
            Fin.prod_univ_succ]
  change ∑' v : Fin n → ℕ, (∏ j, dworkThetaCoeff p s (v j)) * ∏ j, x j ^ v j = _
  simp_rw [← Finset.prod_mul_distrib]
  exact (hmain n x hx).2

private lemma coeff_etaElem_eq {n : ℕ} {ρ : ℝ} (hρ : ρ < (p : ℝ) / ((p : ℝ) - 1))
    (j : Fin n) (v : Fin n → ℕ) :
    (DworkSpace.etaElem hρ j).coeff v =
      if v = Pi.single j (v j) ∧ v j ≠ 0 ∧ p ^ Nat.log p (v j) = v j then
        dworkEtaCoeff p (Nat.log p (v j))
      else 0 := by
  have hp : p.Prime := Fact.out
  have heta : DworkSpace.etaElem hρ j =
      ∑' k : ℕ, (DworkSpace.monomial (Pi.single j (p ^ k)) (dworkEtaCoeff p k) :
        DworkSpace p n ρ) := rfl
  rw [heta, ← DworkSpace.coordCLM_apply v,
    ContinuousLinearMap.map_tsum (DworkSpace.coordCLM v) (DworkSpace.summable_etaTerm hρ j)]
  split_ifs with h
  · obtain ⟨hs, _, hlog⟩ := h
    rw [tsum_eq_single (Nat.log p (v j))]
    · rw [DworkSpace.coordCLM_apply, hlog, ← hs, DworkSpace.coeff_monomial_same]
    · intro k hk
      have hne : v ≠ Pi.single j (p ^ k) := fun heq => hk <| by
        have := congr_fun heq j; simp only [Pi.single_eq_same] at this
        rw [this, Nat.log_pow hp.one_lt]
      simp [DworkSpace.coeff_monomial_ne hne]
  · have h0 : ∀ k : ℕ, DworkSpace.coordCLM v
        (DworkSpace.monomial (Pi.single j (p ^ k)) (dworkEtaCoeff p k) :
          DworkSpace p n ρ) = 0 := fun k => by
      have hne : v ≠ Pi.single j (p ^ k) := fun heq => h <| by
        have hvj : v j = p ^ k := by simpa using congr_fun heq j
        exact ⟨by rw [heq, Pi.single_eq_same], hvj ▸ (pow_pos hp.pos k).ne',
          by rw [hvj, Nat.log_pow hp.one_lt]⟩
      simp [DworkSpace.coeff_monomial_ne hne]
    simp_rw [h0]; exact tsum_zero

private lemma coeff_etaElem_sub_p_frob {n : ℕ} {ρ : ℝ} (hρ : ρ < 1 / ((p : ℝ) - 1))
    (j : Fin n) (v : Fin n → ℕ) :
    (DworkSpace.etaElem (rho_lt_p_div_sub_one hρ) j -
      (p : ℂ_[p]) • dworkFrob p (Fact.out : p.Prime).pos
        (DworkSpace.etaElem (p_mul_rho_lt_p_div_sub_one hρ) j)).coeff v =
      if v = Pi.single j (v j) ∧ v j ≠ 0 ∧ p ^ Nat.log p (v j) = v j then
        (dworkGamma p) ^ (v j)
      else 0 := by
  have hp : p.Prime := Fact.out
  rw [DworkSpace.coeff_sub, DworkSpace.coeff_smul, coeff_etaElem_eq, coeff_dworkFrob]
  by_cases hs : v = Pi.single j (v j)
  · by_cases hpow : v j ≠ 0 ∧ p ^ Nat.log p (v j) = v j
    · obtain ⟨hne0, hlog⟩ := hpow
      have hcond : v = Pi.single j (v j) ∧ v j ≠ 0 ∧ p ^ Nat.log p (v j) = v j := ⟨hs, hne0, hlog⟩
      rw [ite_eq_left_iff.mpr (fun h => absurd hcond h),
        ite_eq_left_iff.mpr (fun h => absurd hcond h)]
      cases hL : Nat.log p (v j) with
      | zero =>
          have hv1 : v j = 1 := by rw [← hlog, hL, pow_zero]
          have hnd : ¬ ∀ l, p ∣ v l := fun h => by
            have := h j; rw [hv1] at this
            exact absurd (Nat.le_of_dvd one_pos this) (by have := hp.one_lt; omega)
          rw [ite_eq_right_iff.mpr (fun h => absurd h hnd), mul_zero, sub_zero,
            dworkEtaCoeff_zero, hv1, pow_one]
      | succ k =>
          have hvk : v j = p ^ (k + 1) := by rw [← hlog, hL]
          have hdiv : ∀ l, p ∣ v l := fun l => by
            by_cases hlj : l = j
            · subst hlj; rw [hvk]; exact dvd_pow_self p (Nat.succ_ne_zero k)
            · rw [hs, Pi.single_eq_of_ne hlj]; exact dvd_zero p
          rw [ite_eq_left_iff.mpr (fun h => absurd hdiv h), coeff_etaElem_eq]
          have hq : (fun l => v l / p) = Pi.single j (p ^ k) := funext fun l => by
            by_cases hlj : l = j
            · subst hlj; rw [hvk, pow_succ', Nat.mul_div_cancel_left _ hp.pos, Pi.single_eq_same]
            · rw [hs, Pi.single_eq_of_ne hlj, Nat.zero_div, Pi.single_eq_of_ne hlj]
          have hqj : v j / p = p ^ k := by simpa using congr_fun hq j
          have hqcond : (fun l => v l / p) = Pi.single j (v j / p) ∧
              v j / p ≠ 0 ∧ p ^ Nat.log p (v j / p) = v j / p :=
            ⟨by rw [hq, hqj], hqj ▸ (pow_pos hp.pos k).ne', by rw [hqj, Nat.log_pow hp.one_lt]⟩
          rw [ite_eq_left_iff.mpr (fun h => absurd hqcond h), hqj, Nat.log_pow hp.one_lt,
            dworkEtaCoeff_sub k, hvk]
    · have hnot : ¬ (v = Pi.single j (v j) ∧ v j ≠ 0 ∧ p ^ Nat.log p (v j) = v j) :=
        fun h => hpow h.2
      rw [ite_eq_right_iff.mpr (fun h => absurd h hnot),
        ite_eq_right_iff.mpr (fun h => absurd h hnot)]
      split_ifs with hdiv
      · rw [coeff_etaElem_eq]; split_ifs with hq
        · exfalso; apply hpow
          have h1 : v j = p * (v j / p) := (Nat.mul_div_cancel' (hdiv j)).symm
          have h2 : p ^ (Nat.log p (v j / p) + 1) = v j := by rw [pow_succ', hq.2.2, ← h1]
          exact ⟨h2 ▸ (pow_pos hp.pos _).ne', by rw [← h2, Nat.log_pow hp.one_lt]⟩
        · simp
      · simp
  · have hnot : ¬ (v = Pi.single j (v j) ∧ v j ≠ 0 ∧ p ^ Nat.log p (v j) = v j) :=
      fun h => hs h.1
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnot),
      ite_eq_right_iff.mpr (fun h => absurd h hnot)]
    split_ifs with hdiv
    · rw [coeff_etaElem_eq]; split_ifs with hq
      · exfalso; apply hs; ext l
        by_cases hlj : l = j
        · subst hlj; simp
        · have hql := congr_fun hq.1 l
          simp only [Pi.single_eq_of_ne hlj] at hql
          rw [← Nat.mul_div_cancel' (hdiv l), hql, mul_zero, Pi.single_eq_of_ne hlj]
      · simp
    · simp

lemma eulerOp_dworkThetaSeries {n : ℕ} {ρ : ℝ} (hρ : ρ < 1 / ((p : ℝ) - 1)) (s : ℤˣ)
    (j : Fin n) :
    DworkSpace.eulerOp j (dworkThetaSeries hρ s) =
      (((s : ℤ) : ℂ_[p]) •
        (DworkSpace.etaElem (rho_lt_p_div_sub_one hρ) j -
          (p : ℂ_[p]) • dworkFrob p (Fact.out : p.Prime).pos
            (DworkSpace.etaElem (p_mul_rho_lt_p_div_sub_one hρ) j))) *
        dworkThetaSeries hρ s := by
  apply DworkSpace.ext; intro v
  rw [DworkSpace.coeff_eulerOp, DworkSpace.coeff_mul, coeff_dworkThetaSeries]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ← mul_assoc,
    mul_dworkThetaCoeff_eq p s (v j), mul_assoc, Finset.sum_mul]
  symm
  rw [← Finset.sum_filter_of_ne (p := fun u : Fin n → ℕ => u = Pi.single j (u j))]
  · rw [show ∑ u ∈ (multiIic v).filter (fun u => u = Pi.single j (u j)),
        ((((s : ℤ) : ℂ_[p]) • (DworkSpace.etaElem (rho_lt_p_div_sub_one hρ) j -
          (p : ℂ_[p]) • dworkFrob p (Fact.out : p.Prime).pos
            (DworkSpace.etaElem (p_mul_rho_lt_p_div_sub_one hρ) j))).coeff u *
          (dworkThetaSeries hρ s).coeff (v - u)) =
      ((s : ℤ) : ℂ_[p]) * ∑ u ∈ (multiIic v).filter (fun u => u = Pi.single j (u j)),
        ((DworkSpace.etaElem (rho_lt_p_div_sub_one hρ) j -
          (p : ℂ_[p]) • dworkFrob p (Fact.out : p.Prime).pos
            (DworkSpace.etaElem (p_mul_rho_lt_p_div_sub_one hρ) j)).coeff u *
          (dworkThetaSeries hρ s).coeff (v - u)) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by
        rw [DworkSpace.coeff_smul, mul_assoc]]
    congr 1
    refine Finset.sum_nbij' (fun u => (u j, v j - u j)) (fun ij => Pi.single j ij.1)
      ?_ ?_ ?_ ?_ ?_
    · intro u hu; simp only [Finset.mem_filter, mem_multiIic] at hu
      exact Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le (hu.1 j))
    · intro ij hij; have hadd := Finset.mem_antidiagonal.mp hij
      simp only [Finset.mem_filter, mem_multiIic]
      refine ⟨fun i => ?_, by ext l; by_cases hlj : l = j <;> simp [hlj]⟩
      by_cases hij' : i = j
      · subst hij'; simp; omega
      · simp [Pi.single_eq_of_ne hij']
    · intro u hu; exact (Finset.mem_filter.mp hu).2.symm
    · intro ij hij; have hadd := Finset.mem_antidiagonal.mp hij
      ext <;> simp; omega
    · intro u hu
      have hus : u = Pi.single j (u j) := (Finset.mem_filter.mp hu).2
      rw [coeff_etaElem_sub_p_frob hρ, coeff_dworkThetaSeries,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hprod_eq : ∏ l ∈ Finset.univ.erase j, dworkThetaCoeff p s ((v - u) l) =
          ∏ l ∈ Finset.univ.erase j, dworkThetaCoeff p s (v l) :=
        Finset.prod_congr rfl fun l hl => by
          have hlj : l ≠ j := Finset.ne_of_mem_erase hl
          have hul : u l = 0 := by rw [hus, Pi.single_eq_of_ne hlj]
          simp [Pi.sub_apply, hul]
      rw [hprod_eq, Pi.sub_apply, ← mul_assoc]
      congr 2
      by_cases hp2 : u j ≠ 0 ∧ p ^ Nat.log p (u j) = u j
      · have hp1 : u = Pi.single j (u j) ∧ u j ≠ 0 ∧ p ^ Nat.log p (u j) = u j := ⟨hus, hp2⟩
        rw [ite_eq_left_iff.mpr (fun h => absurd hp1 h),
          ite_eq_left_iff.mpr (fun h => absurd hp2 h)]
      · have hp1 : ¬ (u = Pi.single j (u j) ∧ u j ≠ 0 ∧ p ^ Nat.log p (u j) = u j) :=
          fun h => hp2 h.2
        rw [ite_eq_right_iff.mpr (fun h => absurd h hp1),
          ite_eq_right_iff.mpr (fun h => absurd h hp2)]
  · intro u _ hne; by_contra hns; apply hne
    rw [DworkSpace.coeff_smul, coeff_etaElem_sub_p_frob hρ,
      ite_eq_right_iff.mpr (fun h => absurd h.1 hns), mul_zero, zero_mul]

end SplittingSeries

end Dwork

end
