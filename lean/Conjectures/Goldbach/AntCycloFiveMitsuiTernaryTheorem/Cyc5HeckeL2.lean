import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5HeckeL1

/-!
# Analytic Continuation of Hecke L-Functions to `Re(s) > 3/4` and Convexity Bounds

This module constructs the analytic continuation `hecke_LFunction q χ m k1 k2 s` of the
3-parameter Hecke L-series `hecke_LSeries q χ m k1 k2 s` to `Re(s) > 3/4` via Abel summation
against the weighted primary-ball lattice count `hecke_weighted_primaryBall_count`:

* Section 1: Character-weighted primary-ball sums `hecke_ballSum`, main-term vanishing for
  non-principal characters (`χ ≠ 1` or `(m, k1, k2) ≠ (0, 0, 0)`), and the `O((1 + |m| + |k1| + |k2|)
  * (q X^(3/4) + q^4))` remainder estimate `hecke_ballSum_approx`.
* Section 2: Integral continuation `hecke_LFunction` to `Re(s) > 3/4`, holomorphicity (for
  non-principal `(χ, m, k1, k2)` and for the pole-subtracted / `(s - 1)`-multiplied principal
  function), and agreement `hecke_LFunction_eq_LSeries` on `Re(s) > 1`.
* Section 3: Uniform polynomial bounds on `Re(s) ≥ σ₀` (`3/4 < σ₀`), derivative bounds,
  logarithmic bound `‖hecke_LFunction q χ 0 0 0 1‖ ≤ C_log * (1 + log q)` for `χ ≠ 1`,
  analytic continuation of the character-lifting Euler-factor identity to `Re(s) > 3/4`,
  and real-valuedness for real quadratic unit-trivial characters.
-/

namespace Cyc5Mitsui

open Complex Real Finset MeasureTheory

/-! ### Section 1: Character-Weighted Primary-Ball Sums and Main-Term Vanishing -/

lemma hecke_grossen_eq_charEval_mul_heckePsi (q : ℕ) (χ : hecke_Char q) (m k1 k2 : ℤ) (x : Cyc5) :
    hecke_grossen q χ m k1 k2 x =
      hecke_charEval χ x * heckePsi (hecke_tau χ m k2) (hecke_a1 χ k1 k2) k2 x := by
  by_cases hx : x = 0
  · subst hx
    rw [hecke_grossen, if_pos rfl, heckePsi, heckePsiC, map_zero, if_pos (Or.inl rfl), mul_zero]
  · have h1 : emb1 x ≠ 0 := emb1_ne_zero hx
    have h2 : emb2 x ≠ 0 := emb2_ne_zero hx
    unfold hecke_grossen heckePsi heckePsiC hecke_logRatio hecke_unit1 hecke_unit2
    rw [if_neg hx, if_neg (not_or.mpr ⟨h1, h2⟩)]
    ring

private lemma hecke_integral_exp_period_zero {L : ℝ} (hL : 0 < L) {n : ℤ} (hn : n ≠ 0) :
    (∫ t in (0 : ℝ)..L, Complex.exp (↑(2 * Real.pi * (n : ℝ) / L * t) * Complex.I)) = 0 := by
  let c : ℂ := ((2 * Real.pi * (n : ℝ) / L : ℝ) : ℂ) * Complex.I
  have hc : c ≠ 0 := by
    have hr : (2 * Real.pi * (n : ℝ) / L : ℝ) ≠ 0 := by
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hn') hL.ne'
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr) Complex.I_ne_zero
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt (fun u : ℝ => Complex.exp (c * (u : ℂ)) / c)
        (Complex.exp (↑(2 * Real.pi * (n : ℝ) / L * t) * Complex.I)) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => c * (u : ℂ)) c t := by
      have := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      simpa using this
    have h2 : HasDerivAt (fun u : ℝ => Complex.exp (c * (u : ℂ)) / c)
        (Complex.exp (c * (t : ℂ)) * c / c) t := (h1.cexp).div_const c
    refine h2.congr_deriv ?_
    rw [mul_div_cancel_right₀ _ hc]
    congr 1; dsimp only [c]; push_cast; ring
  have hint : IntervalIntegrable
      (fun t : ℝ => Complex.exp (↑(2 * Real.pi * (n : ℝ) / L * t) * Complex.I)) volume 0 L :=
    (Continuous.intervalIntegrable (by fun_prop) 0 L)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hL_val : c * (L : ℂ) = ((n : ℂ) * (2 * Real.pi * Complex.I)) := by
    dsimp only [c]
    have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    push_cast; field_simp [hLc]
  rw [hL_val, Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    sub_self]

lemma hecke_primaryIntegral_principal_eq_zero (q : ℕ) {m k1 k2 : ℤ}
    (hne : ¬(m = 0 ∧ k1 = 0 ∧ k2 = 0)) (X : ℝ) :
    heckePrimaryIntegral X (hecke_tau (1 : hecke_Char q) m k2)
      (hecke_a1 (1 : hecke_Char q) k1 k2) k2 = 0 := by
  unfold heckePrimaryIntegral
  by_cases hk2 : k2 ≠ 0
  · have h3 : (∫ t2 in (0 : ℝ)..(2 * Real.pi), Complex.exp (↑((k2 : ℝ) * t2) * Complex.I)) = 0 := by
      have h := hecke_integral_exp_period_zero (L := 2 * Real.pi) (by positivity) hk2
      have heq : ∀ t2 : ℝ, 2 * Real.pi * (k2 : ℝ) / (2 * Real.pi) * t2 = (k2 : ℝ) * t2 := fun t2 => by
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        field_simp [hpi]
      simpa only [heq] using h
    rw [h3, mul_zero]
  · push Not at hk2
    subst hk2
    by_cases hk1 : k1 ≠ 0
    · have ha1 : hecke_a1 (1 : hecke_Char q) k1 0 = 10 * k1 := by
        simp [hecke_a1, hecke_c, hecke_torsionShift_principal]
      have h2 : (∫ t1 in (0 : ℝ)..(2 * Real.pi / 10),
          Complex.exp (↑(((hecke_a1 (1 : hecke_Char q) k1 0 : ℤ) : ℝ) * t1) * Complex.I)) = 0 := by
        rw [ha1]
        have h := hecke_integral_exp_period_zero (L := 2 * Real.pi / 10) (by positivity) hk1
        have heq : ∀ t1 : ℝ,
            2 * Real.pi * (k1 : ℝ) / (2 * Real.pi / 10) * t1 = ((10 * k1 : ℤ) : ℝ) * t1 := fun t1 => by
          have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
          push_cast; field_simp [hpi]
        simpa only [heq] using h
      rw [h2, mul_zero, zero_mul]
    · push Not at hk1
      subst hk1
      have hm : m ≠ 0 := fun hm0 => hne ⟨hm0, rfl, rfl⟩
      have htau : hecke_tau (1 : hecke_Char q) m 0 = (m : ℝ) * Real.pi / Real.log phi := by
        simp [hecke_tau, hecke_alpha_principal_zero]
      have h1 : (∫ v in (0 : ℝ)..(2 * Real.log phi),
          Complex.exp (↑(hecke_tau (1 : hecke_Char q) m 0 * v) * Complex.I)) = 0 := by
        rw [htau]
        have hlog : 0 < 2 * Real.log phi := by linarith [Real.log_pos phi_gt_one]
        have h := hecke_integral_exp_period_zero (L := 2 * Real.log phi) hlog hm
        have heq : ∀ v : ℝ,
            2 * Real.pi * (m : ℝ) / (2 * Real.log phi) * v =
              (m : ℝ) * Real.pi / Real.log phi * v := fun v => by
          have hl : Real.log phi ≠ 0 := (Real.log_pos phi_gt_one).ne'
          field_simp [hl]
        simpa only [heq] using h
      rw [h1, mul_zero, zero_mul, zero_mul]

/-- Character-weighted sum of `hecke_grossen q χ m k1 k2` over primary elements of norm `≤ ⌊X⌋₊`. -/
noncomputable def hecke_ballSum (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ) (X : ℝ) : ℂ :=
  ∑ x ∈ cPrimaryBall ⌊X⌋₊, hecke_grossen q χ m k1 k2 x

open scoped Classical in
/-- Residue / main-term coefficient at `s = 1`: positive for `(1, 0, 0, 0)`, zero otherwise. -/
noncomputable def hecke_mainCoeff (q : ℕ) (χ : hecke_Char q) (m k1 k2 : ℤ) : ℂ :=
  if χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0 then
    (((cTotientNat q : ℝ) / (q : ℝ) ^ 4 * cyc5Rho : ℝ) : ℂ)
  else 0

lemma hecke_mainCoeff_principal (q : ℕ) :
    hecke_mainCoeff q 1 0 0 0 = (((cTotientNat q : ℝ) / (q : ℝ) ^ 4 * cyc5Rho : ℝ) : ℂ) := by
  simp [hecke_mainCoeff]

lemma hecke_mainCoeff_eq_zero {q : ℕ} {χ : hecke_Char q} {m k1 k2 : ℤ}
    (hne : ¬(χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0)) :
    hecke_mainCoeff q χ m k1 k2 = 0 := by
  simp [hecke_mainCoeff, hne]

lemma hecke_mainCoeff_principal_re_pos (q : ℕ) [NeZero q] :
    0 < (hecke_mainCoeff q 1 0 0 0).re := by
  rw [hecke_mainCoeff_principal, Complex.ofReal_re]
  have hq : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have htot : 0 < (cTotientNat q : ℝ) := by
    exact_mod_cast hecke_cTotientNat_pos (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  exact mul_pos (div_pos htot (pow_pos hq 4)) cyc5Rho_pos

lemma hecke_ballSum_eq_sum_coeff (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ) (N : ℕ) :
    hecke_ballSum q χ m k1 k2 (N : ℝ) = ∑ n ∈ Finset.Icc 1 N, hecke_coeff q χ m k1 k2 n := by
  unfold hecke_ballSum hecke_coeff
  rw [Nat.floor_natCast]
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 N : Set ℕ) hecke_normSlice := by
    intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxa hxb
    exact hab ((mem_hecke_normSlice.mp hxa).2.symm.trans (mem_hecke_normSlice.mp hxb).2)
  have hbi : cPrimaryBall N = (Finset.Icc 1 N).biUnion hecke_normSlice := by
    ext x
    rw [mem_cPrimaryBall, Finset.mem_biUnion]
    constructor
    · rintro ⟨hp, hle⟩
      exact ⟨cyc5Norm x, Finset.mem_Icc.mpr ⟨cyc5Norm_pos hp.1, hle⟩,
        mem_hecke_normSlice.mpr ⟨hp, rfl⟩⟩
    · rintro ⟨n, hn, hx⟩
      have hx' := mem_hecke_normSlice.mp hx
      exact ⟨hx'.1, hx'.2.le.trans (Finset.mem_Icc.mp hn).2⟩
  rw [hbi, Finset.sum_biUnion hdisj]

/-- Uniform remainder bound for `hecke_ballSum q χ m k1 k2 X - hecke_mainCoeff * X`. -/
theorem hecke_ballSum_approx :
    ∃ C_sum : ℝ, 0 < C_sum ∧
      ∀ (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ) (X : ℝ), 1 ≤ X →
        ‖hecke_ballSum q χ m k1 k2 X - hecke_mainCoeff q χ m k1 k2 * (X : ℂ)‖ ≤
          C_sum * (1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)|) *
            ((q : ℝ) * X ^ (3 / 4 : ℝ) + (q : ℝ) ^ 4) := by
  obtain ⟨C_lat, hC_lat, hlat⟩ := hecke_weighted_primaryBall_count
  let C_param : ℝ := 11 + Real.pi / Real.log phi
  have hC_param : 0 < C_param := by
    have := Real.log_pos phi_gt_one
    have := Real.pi_pos
    dsimp only [C_param]; positivity
  refine ⟨C_lat * C_param, mul_pos hC_lat hC_param, fun q _ χ m k1 k2 X hX => ?_⟩
  have hq_pos : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  -- Partition cPrimaryBall ⌊X⌋₊ into residue classes mod q indexed by hecke_completeRep q
  letI : DecidablePred (fun r : Cyc5 => IsCoprime r (q : Cyc5)) := Classical.decPred _
  letI : ∀ r : Cyc5, DecidablePred (fun x : Cyc5 => (q : Cyc5) ∣ (x - r)) :=
    fun _ => Classical.decPred _
  have hpart :
      hecke_ballSum q χ m k1 k2 X =
        ∑ r ∈ hecke_completeRep q,
          hecke_charEval χ r *
            ∑ x ∈ (cPrimaryBall ⌊X⌋₊).filter (fun x => (q : Cyc5) ∣ (x - r)),
              heckePsi (hecke_tau χ m k2) (hecke_a1 χ k1 k2) k2 x := by
    unfold hecke_ballSum
    have hdisj : Set.PairwiseDisjoint (hecke_completeRep q : Set Cyc5)
        (fun r => (cPrimaryBall ⌊X⌋₊).filter (fun x => (q : Cyc5) ∣ (x - r))) := by
      intro r1 hr1 r2 hr2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 : (q : Cyc5) ∣ (x - r1) := (Finset.mem_filter.mp hx1).2
      have h2 : (q : Cyc5) ∣ (x - r2) := (Finset.mem_filter.mp hx2).2
      have hr12 : (q : Cyc5) ∣ (r1 - r2) := by
        have : r1 - r2 = (x - r2) - (x - r1) := by ring
        rw [this]; exact dvd_sub h2 h1
      have hmod := (hecke_toMod_eq_iff q r1 r2).mpr hr12
      have hinj : ∀ a ∈ hecke_completeRep q, ∀ b ∈ hecke_completeRep q,
          hecke_toMod q a = hecke_toMod q b → a = b := by
        intro a ha b hb hab
        simp only [hecke_completeRep, Finset.mem_image, Finset.mem_product, Finset.mem_range] at ha hb
        rcases ha with ⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, ⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩, rfl⟩
        rcases hb with ⟨⟨⟨⟨b0, b1⟩, b2⟩, b3⟩, ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, rfl⟩
        have hc0 : (a0 : ZMod q) = (b0 : ZMod q) := by simpa [hecke_toMod] using congrArg hecke_Mod.c0 hab
        have hc1 : (a1 : ZMod q) = (b1 : ZMod q) := by simpa [hecke_toMod] using congrArg hecke_Mod.c1 hab
        have hc2 : (a2 : ZMod q) = (b2 : ZMod q) := by simpa [hecke_toMod] using congrArg hecke_Mod.c2 hab
        have hc3 : (a3 : ZMod q) = (b3 : ZMod q) := by simpa [hecke_toMod] using congrArg hecke_Mod.c3 hab
        have e0 : a0 = b0 := by
          have := congrArg ZMod.val hc0
          rwa [ZMod.val_natCast_of_lt ha0, ZMod.val_natCast_of_lt hb0] at this
        have e1 : a1 = b1 := by
          have := congrArg ZMod.val hc1
          rwa [ZMod.val_natCast_of_lt ha1, ZMod.val_natCast_of_lt hb1] at this
        have e2 : a2 = b2 := by
          have := congrArg ZMod.val hc2
          rwa [ZMod.val_natCast_of_lt ha2, ZMod.val_natCast_of_lt hb2] at this
        have e3 : a3 = b3 := by
          have := congrArg ZMod.val hc3
          rwa [ZMod.val_natCast_of_lt ha3, ZMod.val_natCast_of_lt hb3] at this
        subst e0 e1 e2 e3; rfl
      exact hne (hinj r1 hr1 r2 hr2 hmod)
    have hbi : cPrimaryBall ⌊X⌋₊ =
        (hecke_completeRep q).biUnion
          (fun r => (cPrimaryBall ⌊X⌋₊).filter (fun x => (q : Cyc5) ∣ (x - r))) := by
      ext x
      rw [Finset.mem_biUnion]
      constructor
      · intro hx
        have hq0 : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq_pos
        let n0 : ℕ := (Int.emod x.c0 (q : ℤ)).toNat
        let n1 : ℕ := (Int.emod x.c1 (q : ℤ)).toNat
        let n2 : ℕ := (Int.emod x.c2 (q : ℤ)).toNat
        let n3 : ℕ := (Int.emod x.c3 (q : ℤ)).toNat
        have hmod_lt : ∀ a : ℤ, (Int.emod a (q : ℤ)).toNat < q ∧
            ((Int.emod a (q : ℤ)).toNat : ℤ) = Int.emod a (q : ℤ) := by
          intro a
          have hnn := Int.emod_nonneg a hq0.ne'
          have hlt := Int.emod_lt_of_pos a hq0
          refine ⟨(Int.toNat_lt hnn).mpr hlt, Int.toNat_of_nonneg hnn⟩
        let r : Cyc5 := ⟨(n0 : ℤ), (n1 : ℤ), (n2 : ℤ), (n3 : ℤ)⟩
        have hr_mem : r ∈ hecke_completeRep q := by
          simp only [hecke_completeRep, Finset.mem_image, Finset.mem_product, Finset.mem_range]
          exact ⟨(((n0, n1), n2), n3), ⟨⟨⟨(hmod_lt x.c0).1, (hmod_lt x.c1).1⟩, (hmod_lt x.c2).1⟩,
            (hmod_lt x.c3).1⟩, rfl⟩
        have hdvd : (q : Cyc5) ∣ (x - r) := by
          rw [natCast_dvd_iff]
          have hsub : ∀ a : ℤ, a - ((Int.emod a (q : ℤ)).toNat : ℤ) = (q : ℤ) * Int.ediv a (q : ℤ) := by
            intro a
            rw [(hmod_lt a).2]
            have h := Int.mul_ediv_add_emod a (q : ℤ)
            change (q : ℤ) * Int.ediv a (q : ℤ) + Int.emod a (q : ℤ) = a at h
            linarith
          exact ⟨⟨Int.ediv x.c0 (q : ℤ), hsub x.c0⟩, ⟨Int.ediv x.c1 (q : ℤ), hsub x.c1⟩,
            ⟨Int.ediv x.c2 (q : ℤ), hsub x.c2⟩, ⟨Int.ediv x.c3 (q : ℤ), hsub x.c3⟩⟩
        exact ⟨r, hr_mem, Finset.mem_filter.mpr ⟨hx, hdvd⟩⟩
      · rintro ⟨_, _, hx⟩
        exact (Finset.mem_filter.mp hx).1
    conv_lhs => rw [hbi, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hdvd : (q : Cyc5) ∣ (x - r) := (Finset.mem_filter.mp hx).2
    rw [hecke_grossen_eq_charEval_mul_heckePsi, hecke_charEval_eq_of_dvd χ hdvd]
  -- Evaluate the main term ∑ r ∈ hecke_completeRep q, χ(r) * (1/q^4) * heckePrimaryIntegral
  have hmain :
      ∑ r ∈ hecke_completeRep q,
          hecke_charEval χ r * ((1 / ((q : ℝ) ^ 4 : ℂ)) *
            heckePrimaryIntegral X (hecke_tau χ m k2) (hecke_a1 χ k1 k2) k2) =
        hecke_mainCoeff q χ m k1 k2 * (X : ℂ) := by
    rw [← Finset.sum_mul, hecke_sum_completeRep_charEval q χ]
    by_cases hχ : χ = 1
    · subst hχ
      rw [if_pos rfl]
      by_cases hp : m = 0 ∧ k1 = 0 ∧ k2 = 0
      · rcases hp with ⟨rfl, rfl, rfl⟩
        rw [hecke_tau_principal_zero, hecke_a1_principal_zero, heckePrimaryIntegral_zero_params,
          hecke_mainCoeff_principal]
        push_cast; ring
      · rw [hecke_primaryIntegral_principal_eq_zero q hp X, mul_zero, mul_zero,
          hecke_mainCoeff_eq_zero (fun h => hp h.2), zero_mul]
    · rw [if_neg hχ, zero_mul, hecke_mainCoeff_eq_zero (fun h => hχ h.1), zero_mul]
  rw [hpart, ← hmain, ← Finset.sum_sub_distrib]
  have hsub_eq :
      ∑ r ∈ hecke_completeRep q,
          (hecke_charEval χ r *
            (∑ x ∈ (cPrimaryBall ⌊X⌋₊).filter (fun x => (q : Cyc5) ∣ (x - r)),
              heckePsi (hecke_tau χ m k2) (hecke_a1 χ k1 k2) k2 x) -
          hecke_charEval χ r * ((1 / ((q : ℝ) ^ 4 : ℂ)) *
            heckePrimaryIntegral X (hecke_tau χ m k2) (hecke_a1 χ k1 k2) k2)) =
      ∑ r ∈ hecke_completeRep q,
          hecke_charEval χ r *
            ((∑ x ∈ (cPrimaryBall ⌊X⌋₊).filter (fun x => (q : Cyc5) ∣ (x - r)),
              heckePsi (hecke_tau χ m k2) (hecke_a1 χ k1 k2) k2 x) -
            (1 / ((q : ℝ) ^ 4 : ℂ)) *
              heckePrimaryIntegral X (hecke_tau χ m k2) (hecke_a1 χ k1 k2) k2) :=
    Finset.sum_congr rfl fun r _ => by ring
  rw [hsub_eq]
  -- Parameter bound: 1 + |τ| + |a1| + |k2| ≤ C_param * (1 + |m| + |k1| + |k2|)
  have hparam_le :
      1 + |hecke_tau χ m k2| + |(hecke_a1 χ k1 k2 : ℝ)| + |(k2 : ℝ)| ≤
        C_param * (1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)|) := by
    have htau := hecke_abs_tau_le χ m k2
    rw [mul_div_assoc] at htau
    have ha1_z := hecke_abs_a1_le χ k1 k2
    have ha1 : |(hecke_a1 χ k1 k2 : ℝ)| ≤ 10 * |(k1 : ℝ)| + 9 := by
      exact_mod_cast ha1_z
    have hratio : 0 < Real.pi / Real.log phi := div_pos Real.pi_pos (Real.log_pos phi_gt_one)
    dsimp only [C_param]
    nlinarith [abs_nonneg (m : ℝ), abs_nonneg (k1 : ℝ), abs_nonneg (k2 : ℝ)]
  -- Bound norm by summing over hecke_completeRep q (card = q^4)
  have hq4_eq : ((hecke_completeRep q).card : ℝ) * (X ^ (3 / 4 : ℝ) / (q : ℝ) ^ 3 + 1) =
      (q : ℝ) * X ^ (3 / 4 : ℝ) + (q : ℝ) ^ 4 := by
    rw [hecke_card_completeRep q, Nat.cast_pow]
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
    field_simp [hq_ne]
  calc ‖∑ r ∈ hecke_completeRep q,
          hecke_charEval χ r *
            ((∑ x ∈ (cPrimaryBall ⌊X⌋₊).filter (fun x => (q : Cyc5) ∣ (x - r)),
              heckePsi (hecke_tau χ m k2) (hecke_a1 χ k1 k2) k2 x) -
            (1 / ((q : ℝ) ^ 4 : ℂ)) *
              heckePrimaryIntegral X (hecke_tau χ m k2) (hecke_a1 χ k1 k2) k2)‖
      ≤ ∑ r ∈ hecke_completeRep q,
          ‖hecke_charEval χ r *
            ((∑ x ∈ (cPrimaryBall ⌊X⌋₊).filter (fun x => (q : Cyc5) ∣ (x - r)),
              heckePsi (hecke_tau χ m k2) (hecke_a1 χ k1 k2) k2 x) -
            (1 / ((q : ℝ) ^ 4 : ℂ)) *
              heckePrimaryIntegral X (hecke_tau χ m k2) (hecke_a1 χ k1 k2) k2)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _r ∈ hecke_completeRep q,
          C_lat * (1 + |hecke_tau χ m k2| + |(hecke_a1 χ k1 k2 : ℝ)| + |(k2 : ℝ)|) *
            (X ^ (3 / 4 : ℝ) / (q : ℝ) ^ 3 + 1) := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [norm_mul]
        have h1 := hecke_norm_charEval_le_one χ r
        have h2 := hlat q hq_pos r (hecke_tau χ m k2) (hecke_a1 χ k1 k2) k2 X hX
        calc ‖hecke_charEval χ r‖ * ‖_‖
            ≤ 1 * (C_lat * (1 + |hecke_tau χ m k2| + |(hecke_a1 χ k1 k2 : ℝ)| + |(k2 : ℝ)|) *
                (X ^ (3 / 4 : ℝ) / (q : ℝ) ^ 3 + 1)) :=
              mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
          _ = _ := one_mul _
    _ = ((hecke_completeRep q).card : ℝ) *
          (C_lat * (1 + |hecke_tau χ m k2| + |(hecke_a1 χ k1 k2 : ℝ)| + |(k2 : ℝ)|) *
            (X ^ (3 / 4 : ℝ) / (q : ℝ) ^ 3 + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = C_lat * (1 + |hecke_tau χ m k2| + |(hecke_a1 χ k1 k2 : ℝ)| + |(k2 : ℝ)|) *
          (((hecke_completeRep q).card : ℝ) * (X ^ (3 / 4 : ℝ) / (q : ℝ) ^ 3 + 1)) := by ring
    _ = C_lat * (1 + |hecke_tau χ m k2| + |(hecke_a1 χ k1 k2 : ℝ)| + |(k2 : ℝ)|) *
          ((q : ℝ) * X ^ (3 / 4 : ℝ) + (q : ℝ) ^ 4) := by rw [hq4_eq]
    _ ≤ C_lat * (C_param * (1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)|)) *
          ((q : ℝ) * X ^ (3 / 4 : ℝ) + (q : ℝ) ^ 4) := by
        have hnn : 0 ≤ (q : ℝ) * X ^ (3 / 4 : ℝ) + (q : ℝ) ^ 4 := by positivity
        gcongr
    _ = C_lat * C_param * (1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)|) *
          ((q : ℝ) * X ^ (3 / 4 : ℝ) + (q : ℝ) ^ 4) := by ring

/-- Fixed universal constant `C_sum > 0` for `hecke_ballSum_approx`. -/
noncomputable def hecke_Csum : ℝ := Classical.choose hecke_ballSum_approx

lemma hecke_Csum_pos : 0 < hecke_Csum := (Classical.choose_spec hecke_ballSum_approx).1

lemma hecke_ballSum_approx_spec (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ)
    {X : ℝ} (hX : 1 ≤ X) :
    ‖hecke_ballSum q χ m k1 k2 X - hecke_mainCoeff q χ m k1 k2 * (X : ℂ)‖ ≤
      hecke_Csum * (1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)|) *
        ((q : ℝ) * X ^ (3 / 4 : ℝ) + (q : ℝ) ^ 4) :=
  (Classical.choose_spec hecke_ballSum_approx).2 q χ m k1 k2 X hX

/-! ### Section 2: Analytic Continuation `hecke_LFunction` to `Re(s) > 3/4` -/

/-- Remainder function `S(t) - M * t` in the Abel-summation integral. -/
noncomputable def hecke_remainder (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ) (t : ℝ) : ℂ :=
  hecke_ballSum q χ m k1 k2 t - hecke_mainCoeff q χ m k1 k2 * (t : ℂ)

/-- Holomorphic integral part `∫_{t > 1} (S(t) - M t) t^(-(s+1)) dt` on `Re(s) > 3/4`. -/
noncomputable def hecke_LIntegral (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi (1 : ℝ), hecke_remainder q χ m k1 k2 t * (t : ℂ) ^ (-(s + 1))

/-- Analytic continuation of `hecke_LSeries q χ m k1 k2` to `Re(s) > 3/4`. -/
noncomputable def hecke_LFunction (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ) (s : ℂ) : ℂ :=
  hecke_mainCoeff q χ m k1 k2 * (s / (s - 1)) + s * hecke_LIntegral q χ m k1 k2 s

/-- Holomorphic completion of `hecke_LFunction q 1 0 0 0 s - hecke_mainCoeff / (s - 1)` on `Re(s) > 3/4`. -/
noncomputable def hecke_LFunction_reg (q : ℕ) [NeZero q] (s : ℂ) : ℂ :=
  hecke_mainCoeff q 1 0 0 0 + s * hecke_LIntegral q 1 0 0 0 s

/-- Holomorphic completion of `(s - 1) * hecke_LFunction q 1 0 0 0 s` on `Re(s) > 3/4`. -/
noncomputable def hecke_LFunction_mul_sub_one (q : ℕ) [NeZero q] (s : ℂ) : ℂ :=
  hecke_mainCoeff q 1 0 0 0 * s + (s - 1) * s * hecke_LIntegral q 1 0 0 0 s

lemma hecke_LFunction_eq_mul_LIntegral {q : ℕ} [NeZero q] {χ : hecke_Char q} {m k1 k2 : ℤ}
    (hne : ¬(χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0)) (s : ℂ) :
    hecke_LFunction q χ m k1 k2 s = s * hecke_LIntegral q χ m k1 k2 s := by
  unfold hecke_LFunction
  rw [hecke_mainCoeff_eq_zero hne, zero_mul, zero_add]

lemma hecke_LFunction_sub_pole_eq_reg (q : ℕ) [NeZero q] {s : ℂ} (hs : s ≠ 1) :
    hecke_LFunction q 1 0 0 0 s - hecke_mainCoeff q 1 0 0 0 / (s - 1) =
      hecke_LFunction_reg q s := by
  unfold hecke_LFunction hecke_LFunction_reg
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  field_simp [hs1]; ring

lemma hecke_mul_sub_one_LFunction_eq (q : ℕ) [NeZero q] {s : ℂ} (hs : s ≠ 1) :
    (s - 1) * hecke_LFunction q 1 0 0 0 s = hecke_LFunction_mul_sub_one q s := by
  unfold hecke_LFunction hecke_LFunction_mul_sub_one
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  field_simp [hs1]

lemma hecke_LFunction_mul_sub_one_at_one (q : ℕ) [NeZero q] :
    hecke_LFunction_mul_sub_one q 1 = hecke_mainCoeff q 1 0 0 0 := by
  simp [hecke_LFunction_mul_sub_one]

private lemma hecke_norm_ofReal_cpow_of_pos {t : ℝ} (ht : 0 < t) (z : ℂ) :
    ‖(t : ℂ) ^ z‖ = t ^ z.re := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]

private lemma hecke_log_le_div_rpow {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : 1 ≤ t) :
    Real.log t ≤ t ^ δ / δ := by
  have ht0 : 0 < t := by linarith
  have h1 : Real.log (t ^ δ) ≤ t ^ δ - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht0 δ)
  rw [Real.log_rpow ht0] at h1
  have h2 : δ * Real.log t ≤ t ^ δ := by linarith
  exact (le_div_iff₀' hδ).mpr h2

private lemma hecke_measurable_remainder (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ) :
    Measurable (hecke_remainder q χ m k1 k2) := by
  unfold hecke_remainder hecke_ballSum
  have h1 : Measurable (fun t : ℝ => ∑ x ∈ cPrimaryBall ⌊t⌋₊, hecke_grossen q χ m k1 k2 x) :=
    (measurable_of_countable (fun N : ℕ => ∑ x ∈ cPrimaryBall N, hecke_grossen q χ m k1 k2 x)).comp
      Nat.measurable_floor
  have h2 : Measurable (fun t : ℝ => hecke_mainCoeff q χ m k1 k2 * (t : ℂ)) :=
    measurable_const.mul Complex.continuous_ofReal.measurable
  exact h1.sub h2

private lemma hecke_aestronglyMeasurable_cpow_Ioi (z : ℂ) {a : ℝ} (ha : 0 < a) :
    AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ z) (volume.restrict (Set.Ioi a)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  intro t ht
  have ht0 : (0 : ℝ) < t := lt_trans ha ht
  exact ((continuousAt_cpow_const (Or.inl (by simpa using ht0))).comp
    Complex.continuous_ofReal.continuousAt).continuousWithinAt

private lemma hecke_aestronglyMeasurable_integrand (q : ℕ) [NeZero q] (χ : hecke_Char q)
    (m k1 k2 : ℤ) (s : ℂ) :
    AEStronglyMeasurable (fun t : ℝ => hecke_remainder q χ m k1 k2 t * (t : ℂ) ^ (-(s + 1)))
      (volume.restrict (Set.Ioi (1 : ℝ))) :=
  (hecke_measurable_remainder q χ m k1 k2).aestronglyMeasurable.mul
    (hecke_aestronglyMeasurable_cpow_Ioi (-(s + 1)) zero_lt_one)

lemma hecke_LIntegral_integrableOn (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ)
    {s : ℂ} (hs : 3 / 4 < s.re) :
    IntegrableOn (fun t : ℝ => hecke_remainder q χ m k1 k2 t * (t : ℂ) ^ (-(s + 1)))
      (Set.Ioi (1 : ℝ)) := by
  let M : ℝ := hecke_Csum * (1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)|)
  have hdom_int : IntegrableOn (fun t : ℝ =>
      M * ((q : ℝ) * t ^ (-(s.re + 1 / 4)) + (q : ℝ) ^ 4 * t ^ (-(s.re + 1))))
      (Set.Ioi (1 : ℝ)) := by
    have h1 : IntegrableOn (fun t : ℝ => t ^ (-(s.re + 1 / 4))) (Set.Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    have h2 : IntegrableOn (fun t : ℝ => t ^ (-(s.re + 1))) (Set.Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    exact ((h1.const_mul (q : ℝ)).add (h2.const_mul ((q : ℝ) ^ 4))).const_mul M
  refine hdom_int.mono' (hecke_aestronglyMeasurable_integrand q χ m k1 k2 s) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
  have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
  rw [norm_mul, hecke_norm_ofReal_cpow_of_pos ht0]
  have hre : (-(s + 1)).re = -(s.re + 1) := by simp
  rw [hre]
  have hrem := hecke_ballSum_approx_spec q χ m k1 k2 ht1
  have hpow : t ^ (3 / 4 : ℝ) * t ^ (-(s.re + 1)) = t ^ (-(s.re + 1 / 4)) := by
    rw [← Real.rpow_add ht0]; congr 1; ring
  calc ‖hecke_remainder q χ m k1 k2 t‖ * t ^ (-(s.re + 1))
      ≤ M * ((q : ℝ) * t ^ (3 / 4 : ℝ) + (q : ℝ) ^ 4) * t ^ (-(s.re + 1)) :=
        mul_le_mul_of_nonneg_right hrem (Real.rpow_nonneg ht0.le _)
    _ = M * ((q : ℝ) * (t ^ (3 / 4 : ℝ) * t ^ (-(s.re + 1))) + (q : ℝ) ^ 4 * t ^ (-(s.re + 1))) := by
        ring
    _ = M * ((q : ℝ) * t ^ (-(s.re + 1 / 4)) + (q : ℝ) ^ 4 * t ^ (-(s.re + 1))) := by rw [hpow]

/-- Exact derivative formula for `hecke_LIntegral` on `Re(s) > 3/4`. -/
theorem hecke_LIntegral_hasDerivAt (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ)
    {s₀ : ℂ} (hs₀ : 3 / 4 < s₀.re) :
    HasDerivAt (hecke_LIntegral q χ m k1 k2)
      (∫ t in Set.Ioi (1 : ℝ),
        -(Real.log t : ℂ) * hecke_remainder q χ m k1 k2 t * (t : ℂ) ^ (-(s₀ + 1))) s₀ := by
  let ε : ℝ := (s₀.re - 3 / 4) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let σ₁ : ℝ := (s₀.re + 3 / 4) / 2
  have hσ₁ : 3 / 4 < σ₁ := by dsimp [σ₁]; linarith
  let δ : ℝ := (σ₁ - 3 / 4) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let M : ℝ := hecke_Csum * (1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)|)
  let bound : ℝ → ℝ := fun t =>
    (M / δ) * ((q : ℝ) * t ^ (-(σ₁ - δ + 1 / 4)) + (q : ℝ) ^ 4 * t ^ (-(σ₁ - δ + 1)))
  have hbound_int : IntegrableOn bound (Set.Ioi (1 : ℝ)) := by
    have h1 : IntegrableOn (fun t : ℝ => t ^ (-(σ₁ - δ + 1 / 4))) (Set.Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by dsimp [δ]; linarith) zero_lt_one
    have h2 : IntegrableOn (fun t : ℝ => t ^ (-(σ₁ - δ + 1))) (Set.Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by dsimp [δ]; linarith) zero_lt_one
    exact ((h1.const_mul (q : ℝ)).add (h2.const_mul ((q : ℝ) ^ 4))).const_mul (M / δ)
  have hF'_meas : AEStronglyMeasurable
      (fun t : ℝ => -(Real.log t : ℂ) * hecke_remainder q χ m k1 k2 t * (t : ℂ) ^ (-(s₀ + 1)))
      (volume.restrict (Set.Ioi (1 : ℝ))) := by
    have hlog : Measurable (fun t : ℝ => -(Real.log t : ℂ)) :=
      (Complex.continuous_ofReal.measurable.comp Real.measurable_log).neg
    have hrem := hecke_measurable_remainder q χ m k1 k2
    exact (hlog.mul hrem).aestronglyMeasurable.mul
      (hecke_aestronglyMeasurable_cpow_Ioi (-(s₀ + 1)) zero_lt_one)
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Set.Ioi (1 : ℝ)))
    (F := fun z t => hecke_remainder q χ m k1 k2 t * (t : ℂ) ^ (-(z + 1)))
    (F' := fun z t => -(Real.log t : ℂ) * hecke_remainder q χ m k1 k2 t * (t : ℂ) ^ (-(z + 1)))
    (bound := bound)
    (Metric.ball_mem_nhds s₀ hε)
    (Filter.Eventually.of_forall fun z => hecke_aestronglyMeasurable_integrand q χ m k1 k2 z)
    (hecke_LIntegral_integrableOn q χ m k1 k2 hs₀)
    hF'_meas
    ?_ hbound_int ?_
  · exact hmain.2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
    have hz_re : σ₁ ≤ z.re := by
      have hdist : ‖z - s₀‖ < ε := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
      have hre : |z.re - s₀.re| ≤ ‖z - s₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - s₀)
      have := (abs_le.mp (hre.trans hdist.le)).1
      dsimp [σ₁, ε] at *; linarith
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg ht1), hecke_norm_ofReal_cpow_of_pos ht0]
    have hre_exp : (-(z + 1)).re = -(z.re + 1) := by simp
    rw [hre_exp]
    have hlog_le := hecke_log_le_div_rpow hδ ht1
    have hrem := hecke_ballSum_approx_spec q χ m k1 k2 ht1
    have hrpow_le : t ^ (-(z.re + 1)) ≤ t ^ (-(σ₁ + 1)) :=
      Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
    have hp1 : t ^ δ * t ^ (3 / 4 : ℝ) * t ^ (-(σ₁ + 1)) = t ^ (-(σ₁ - δ + 1 / 4)) := by
      rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 1; ring
    have hp2 : t ^ δ * t ^ (-(σ₁ + 1)) = t ^ (-(σ₁ - δ + 1)) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    have hMnn : 0 ≤ M := mul_nonneg hecke_Csum_pos.le (by positivity)
    calc Real.log t * ‖hecke_remainder q χ m k1 k2 t‖ * t ^ (-(z.re + 1))
        ≤ (t ^ δ / δ) * (M * ((q : ℝ) * t ^ (3 / 4 : ℝ) + (q : ℝ) ^ 4)) * t ^ (-(σ₁ + 1)) :=
          mul_le_mul (mul_le_mul hlog_le hrem (norm_nonneg _) (by positivity))
            hrpow_le (Real.rpow_nonneg ht0.le _)
            (mul_nonneg (by positivity) (mul_nonneg hMnn (by positivity)))
      _ = (M / δ) * ((q : ℝ) * (t ^ δ * t ^ (3 / 4 : ℝ) * t ^ (-(σ₁ + 1))) +
            (q : ℝ) ^ 4 * (t ^ δ * t ^ (-(σ₁ + 1)))) := by ring
      _ = bound t := by dsimp only [bound]; rw [hp1, hp2]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z _
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    have hlin : HasDerivAt (fun w : ℂ => -(w + 1)) (-1) z := by
      have := ((hasDerivAt_id z).add_const (1 : ℂ)).neg
      exact this.congr_deriv (by ring)
    have hcp := (hlin.const_cpow (Or.inl htc)).const_mul (hecke_remainder q χ m k1 k2 t)
    have hlog : Complex.log (t : ℂ) = (Real.log t : ℂ) := (Complex.ofReal_log ht0.le).symm
    rw [hlog] at hcp
    refine hcp.congr_deriv ?_
    ring

lemma hecke_LIntegral_differentiableOn (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ) :
    DifferentiableOn ℂ (hecke_LIntegral q χ m k1 k2) {s : ℂ | 3 / 4 < s.re} :=
  fun _ hs => (hecke_LIntegral_hasDerivAt q χ m k1 k2 hs).differentiableAt.differentiableWithinAt

/-- Non-principal Hecke L-functions are holomorphic on `Re(s) > 3/4`. -/
theorem hecke_LFunction_differentiableOn (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ)
    (hne : ¬(χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0)) :
    DifferentiableOn ℂ (hecke_LFunction q χ m k1 k2) {s : ℂ | 3 / 4 < s.re} := by
  intro s hs
  have heq : hecke_LFunction q χ m k1 k2 = fun z => z * hecke_LIntegral q χ m k1 k2 z :=
    funext (hecke_LFunction_eq_mul_LIntegral hne)
  rw [heq]
  exact ((hasDerivAt_id s).mul (hecke_LIntegral_hasDerivAt q χ m k1 k2 hs)).differentiableAt.differentiableWithinAt

/-- The pole-subtracted principal Hecke L-function is holomorphic on `Re(s) > 3/4`. -/
theorem hecke_LFunction_reg_differentiableOn (q : ℕ) [NeZero q] :
    DifferentiableOn ℂ (hecke_LFunction_reg q) {s : ℂ | 3 / 4 < s.re} := by
  intro s hs
  unfold hecke_LFunction_reg
  exact ((hasDerivAt_const s (hecke_mainCoeff q 1 0 0 0)).add
    ((hasDerivAt_id s).mul (hecke_LIntegral_hasDerivAt q 1 0 0 0 hs))).differentiableAt.differentiableWithinAt

/-- `(s - 1) * L_q(s, 1, 0, 0, 0)` (holomorphically completed at `s = 1`) is holomorphic on `Re(s) > 3/4`. -/
theorem hecke_LFunction_mul_sub_one_differentiableOn (q : ℕ) [NeZero q] :
    DifferentiableOn ℂ (hecke_LFunction_mul_sub_one q) {s : ℂ | 3 / 4 < s.re} := by
  intro s hs
  unfold hecke_LFunction_mul_sub_one
  have h1 : HasDerivAt (fun z : ℂ => hecke_mainCoeff q 1 0 0 0 * z) (hecke_mainCoeff q 1 0 0 0) s := by
    simpa using (hasDerivAt_id s).const_mul (hecke_mainCoeff q 1 0 0 0)
  have h2 : HasDerivAt (fun z : ℂ => (z - 1) * z) ((1 : ℂ) * s + (s - 1) * 1) s :=
    ((hasDerivAt_id s).sub_const (1 : ℂ)).mul (hasDerivAt_id s)
  exact (h1.add (h2.mul (hecke_LIntegral_hasDerivAt q 1 0 0 0 hs))).differentiableAt.differentiableWithinAt

private lemma hecke_hasDerivAt_ofReal_cpow {t : ℝ} (ht : 0 < t) (p : ℂ) :
    HasDerivAt (fun u : ℝ => (u : ℂ) ^ p) (p * (t : ℂ) ^ (p - 1)) t := by
  have h1 : HasDerivAt (fun z : ℂ => z ^ p) (p * (t : ℂ) ^ (p - 1) * 1) (t : ℂ) :=
    (hasDerivAt_id (t : ℂ)).cpow_const (Or.inl (by simpa using ht))
  exact (h1.congr_deriv (mul_one _)).comp_ofReal

/-- Exact Abel-summation identity on `[1, N]` for `N ≥ 1`. -/
private lemma hecke_abel_finite (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ)
    {s : ℂ} (hs : 1 < s.re) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, hecke_coeff q χ m k1 k2 n * (n : ℂ) ^ (-s) =
      hecke_mainCoeff q χ m k1 k2 * (s / (s - 1)) +
      hecke_remainder q χ m k1 k2 (N : ℝ) * (N : ℂ) ^ (-s) -
      hecke_mainCoeff q χ m k1 k2 / (s - 1) * (N : ℂ) ^ (1 - s) +
      s * ∫ t in (1 : ℝ)..(N : ℝ), hecke_remainder q χ m k1 k2 t * (t : ℂ) ^ (-(s + 1)) := by
  have hs0 : s ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hs; linarith
  have hs1 : s - 1 ≠ 0 := by
    intro h0
    have : s = 1 := sub_eq_zero.mp h0
    rw [this, Complex.one_re] at hs; linarith
  have hraw :
      ∑ n ∈ Finset.Icc 1 N, hecke_coeff q χ m k1 k2 n * (n : ℂ) ^ (-s) =
        hecke_ballSum q χ m k1 k2 (N : ℝ) * (N : ℂ) ^ (-s) +
        s * ∫ t in (1 : ℝ)..(N : ℝ), hecke_ballSum q χ m k1 k2 t * (t : ℂ) ^ (-(s + 1)) := by
    have hstep : ∀ k : ℕ, 1 ≤ k →
        s * (∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ),
          hecke_ballSum q χ m k1 k2 t * (t : ℂ) ^ (-(s + 1))) =
        hecke_ballSum q χ m k1 k2 (k : ℝ) * ((k : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s)) := by
      intro k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      have hcongr : ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ),
            hecke_ballSum q χ m k1 k2 t * (t : ℂ) ^ (-(s + 1)) =
          ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ),
            hecke_ballSum q χ m k1 k2 (k : ℝ) * (t : ℂ) ^ (-(s + 1)) := by
        refine intervalIntegral.integral_congr_ae ?_
        have hae : ∀ᵐ t : ℝ ∂volume, t ≠ ((k + 1 : ℕ) : ℝ) := by
          rw [ae_iff]; simp
        filter_upwards [hae] with t ht_ne ht_mem
        rw [Set.uIoc_of_le hk_le] at ht_mem
        have ht_lt : t < ((k + 1 : ℕ) : ℝ) := lt_of_le_of_ne ht_mem.2 ht_ne
        have hfl : ⌊t⌋₊ = k := (Nat.floor_eq_iff (lt_trans hk_pos ht_mem.1).le).mpr
          ⟨le_of_lt ht_mem.1, by exact_mod_cast ht_lt⟩
        simp only [hecke_ballSum, hfl, Nat.floor_natCast]
      rw [hcongr, intervalIntegral.integral_const_mul]
      have hpow_int : ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), (t : ℂ) ^ (-(s + 1)) =
          ((k : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s)) / s := by
        have hderiv : ∀ t ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ),
            HasDerivAt (fun u : ℝ => -(u : ℂ) ^ (-s) / s) ((t : ℂ) ^ (-(s + 1))) t := by
          intro t ht
          rw [Set.uIcc_of_le hk_le] at ht
          have ht0 : (0 : ℝ) < t := lt_of_lt_of_le hk_pos ht.1
          have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) ^ (-s))
              ((-s) * (t : ℂ) ^ (-s - 1)) t :=
            hecke_hasDerivAt_ofReal_cpow ht0 (-s)
          have h2 := (h1.neg).div_const s
          refine h2.congr_deriv ?_
          have hexp : -s - 1 = -(s + 1) := by ring
          rw [hexp]; field_simp [hs0]
        have hint : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) volume
            (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
          refine ContinuousOn.intervalIntegrable ?_
          intro t ht
          rw [Set.uIcc_of_le hk_le] at ht
          have ht0 : (0 : ℝ) < t := lt_of_lt_of_le hk_pos ht.1
          exact ((continuousAt_cpow_const (Or.inl (by simpa using ht0))).comp
            Complex.continuous_ofReal.continuousAt).continuousWithinAt
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
        push_cast; ring
      rw [hpow_int]
      field_simp [hs0]
    induction N, hN using Nat.le_induction with
    | base =>
      rw [hecke_ballSum_eq_sum_coeff]
      simp only [Nat.cast_one, intervalIntegral.integral_same, mul_zero, add_zero,
        Finset.Icc_self, Finset.sum_singleton, Complex.one_cpow, mul_one]
    | succ M hM ih =>
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hM_le : (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ M
      have hint_all : ∀ a b : ℝ, 1 ≤ a → a ≤ b →
          IntervalIntegrable (fun t : ℝ => hecke_ballSum q χ m k1 k2 t * (t : ℂ) ^ (-(s + 1)))
            volume a b := by
        intro a b ha hab
        have hmeas : AEStronglyMeasurable
            (fun t : ℝ => hecke_ballSum q χ m k1 k2 t * (t : ℂ) ^ (-(s + 1)))
            (volume.restrict (Set.Ioc a b)) := by
          have hm1 : Measurable (fun t : ℝ => hecke_ballSum q χ m k1 k2 t) :=
            (measurable_of_countable (fun K : ℕ => ∑ x ∈ cPrimaryBall K, hecke_grossen q χ m k1 k2 x)).comp
              Nat.measurable_floor
          have hm2 : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (-(s + 1)))
              (volume.restrict (Set.Ioc a b)) :=
            (hecke_aestronglyMeasurable_cpow_Ioi (-(s + 1)) (lt_of_lt_of_le zero_lt_one ha)).mono_measure
              (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl)
          exact hm1.aestronglyMeasurable.mul hm2
        rw [intervalIntegrable_iff]
        refine MeasureTheory.IntegrableOn.mono_set (t := Set.Ioc a b) ?_ (by rw [Set.uIoc_of_le hab])
        refine MeasureTheory.Integrable.mono'
          (integrableOn_const (C := ((cPrimaryBall ⌊b⌋₊).card : ℝ) * 1) (hs := measure_Ioc_lt_top.ne))
          hmeas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have ht1 : (1 : ℝ) ≤ t := le_trans ha ht.1.le
        have ht0 : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one ht1
        rw [norm_mul, hecke_norm_ofReal_cpow_of_pos ht0]
        have hre : (-(s + 1)).re = -(s.re + 1) := by simp
        rw [hre]
        have hb1 : ‖hecke_ballSum q χ m k1 k2 t‖ ≤ ((cPrimaryBall ⌊b⌋₊).card : ℝ) := by
          calc ‖∑ x ∈ cPrimaryBall ⌊t⌋₊, hecke_grossen q χ m k1 k2 x‖
              ≤ ∑ x ∈ cPrimaryBall ⌊t⌋₊, ‖hecke_grossen q χ m k1 k2 x‖ := norm_sum_le _ _
            _ ≤ ∑ _x ∈ cPrimaryBall ⌊t⌋₊, (1 : ℝ) :=
                Finset.sum_le_sum fun x _ => hecke_grossen_norm_le_one q χ m k1 k2 x
            _ = ((cPrimaryBall ⌊t⌋₊).card : ℝ) := by simp
            _ ≤ ((cPrimaryBall ⌊b⌋₊).card : ℝ) := by
                exact_mod_cast Finset.card_le_card (by
                  intro x hx
                  rw [mem_cPrimaryBall] at hx ⊢
                  exact ⟨hx.1, hx.2.trans (Nat.floor_mono ht.2)⟩)
        have hb2 : t ^ (-(s.re + 1)) ≤ 1 := by
          simpa using Real.rpow_le_rpow_of_exponent_le ht1 (by linarith : -(s.re + 1) ≤ 0)
        exact mul_le_mul hb1 hb2 (Real.rpow_nonneg ht0.le _) (Nat.cast_nonneg _)
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hint_all 1 (M : ℝ) le_rfl hM1) (hint_all (M : ℝ) ((M + 1 : ℕ) : ℝ) hM1 hM_le),
        mul_add, hstep M hM]
      have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
      rw [hIcc, Finset.sum_insert hnot, ih]
      have hdiff : hecke_ballSum q χ m k1 k2 ((M + 1 : ℕ) : ℝ) -
          hecke_ballSum q χ m k1 k2 (M : ℝ) = hecke_coeff q χ m k1 k2 (M + 1) := by
        rw [hecke_ballSum_eq_sum_coeff, hecke_ballSum_eq_sum_coeff, hIcc, Finset.sum_insert hnot]
        ring
      linear_combination (hdiff.symm) * ((M + 1 : ℕ) : ℂ) ^ (-s)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hmain_int : s * (∫ t in (1 : ℝ)..(N : ℝ), (t : ℂ) * (t : ℂ) ^ (-(s + 1))) =
      s / (s - 1) - s / (s - 1) * ((N : ℂ) ^ (1 - s)) := by
    have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) (N : ℝ),
        HasDerivAt (fun u : ℝ => (u : ℂ) ^ (1 - s) / (1 - s))
          ((t : ℂ) * (t : ℂ) ^ (-(s + 1))) t := by
      intro t ht
      rw [Set.uIcc_of_le hN1] at ht
      have ht0 : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one ht.1
      have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) ^ (1 - s)) ((1 - s) * (t : ℂ) ^ (1 - s - 1)) t :=
        hecke_hasDerivAt_ofReal_cpow ht0 (1 - s)
      have h2 := h1.div_const (1 - s)
      refine h2.congr_deriv ?_
      have h1s : (1 : ℂ) - s ≠ 0 := by intro h0; exact hs1 (by linear_combination -h0)
      rw [mul_div_cancel_left₀ _ h1s]
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
      have hmul : (t : ℂ) * (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (1 + -(s + 1)) := by
        rw [Complex.cpow_add _ _ htc, Complex.cpow_one]
      rw [hmul]; congr 1; ring
    have hint : IntervalIntegrable (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-(s + 1))) volume 1 (N : ℝ) := by
      refine ContinuousOn.intervalIntegrable ?_
      intro t ht
      rw [Set.uIcc_of_le hN1] at ht
      have ht0 : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one ht.1
      exact Complex.continuous_ofReal.continuousAt.continuousWithinAt.mul
        (((continuousAt_cpow_const (Or.inl (by simpa using ht0))).comp
          Complex.continuous_ofReal.continuousAt).continuousWithinAt)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Complex.ofReal_one,
      Complex.one_cpow, Complex.ofReal_natCast]
    have h1s : (1 : ℂ) - s ≠ 0 := by intro h0; exact hs1 (by linear_combination -h0)
    field_simp [hs1, h1s]; ring
  have hN1s : (N : ℂ) * (N : ℂ) ^ (-s) = (N : ℂ) ^ (1 - s) := by
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    rw [show (1 : ℂ) - s = 1 + (-s) by ring, Complex.cpow_add _ _ hNc, Complex.cpow_one]
  have hint_rem : IntervalIntegrable
      (fun t : ℝ => hecke_remainder q χ m k1 k2 t * (t : ℂ) ^ (-(s + 1))) volume 1 (N : ℝ) := by
    rw [intervalIntegrable_iff]
    refine (hecke_LIntegral_integrableOn q χ m k1 k2 (by linarith : 3 / 4 < s.re)).mono_set ?_
    rw [Set.uIoc_of_le hN1]
    exact fun _ ht => ht.1
  have hint_main : IntervalIntegrable
      (fun t : ℝ => hecke_mainCoeff q χ m k1 k2 * ((t : ℂ) * (t : ℂ) ^ (-(s + 1)))) volume 1 (N : ℝ) := by
    refine ContinuousOn.intervalIntegrable ?_
    intro t ht
    rw [Set.uIcc_of_le hN1] at ht
    have ht0 : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one ht.1
    exact continuousWithinAt_const.mul
      (Complex.continuous_ofReal.continuousAt.continuousWithinAt.mul
        (((continuousAt_cpow_const (Or.inl (by simpa using ht0))).comp
          Complex.continuous_ofReal.continuousAt).continuousWithinAt))
  have hsplit : (∫ t in (1 : ℝ)..(N : ℝ), hecke_ballSum q χ m k1 k2 t * (t : ℂ) ^ (-(s + 1))) =
      (∫ t in (1 : ℝ)..(N : ℝ), hecke_remainder q χ m k1 k2 t * (t : ℂ) ^ (-(s + 1))) +
      hecke_mainCoeff q χ m k1 k2 * (∫ t in (1 : ℝ)..(N : ℝ), (t : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hint_rem hint_main]
    refine intervalIntegral.integral_congr fun t _ => ?_
    unfold hecke_remainder; ring
  rw [hraw, hsplit, mul_add]
  have hcomm : s * (hecke_mainCoeff q χ m k1 k2 * ∫ t in (1 : ℝ)..(N : ℝ), (t : ℂ) * (t : ℂ) ^ (-(s + 1))) =
      hecke_mainCoeff q χ m k1 k2 * (s * ∫ t in (1 : ℝ)..(N : ℝ), (t : ℂ) * (t : ℂ) ^ (-(s + 1))) := by ring
  rw [hcomm, hmain_int]
  unfold hecke_remainder
  rw [Complex.ofReal_natCast]
  have hkey : hecke_mainCoeff q χ m k1 k2 * (N : ℂ) * (N : ℂ) ^ (-s) +
      hecke_mainCoeff q χ m k1 k2 * (s / (s - 1) - s / (s - 1) * (N : ℂ) ^ (1 - s)) =
      hecke_mainCoeff q χ m k1 k2 * (s / (s - 1)) -
      hecke_mainCoeff q χ m k1 k2 / (s - 1) * (N : ℂ) ^ (1 - s) := by
    rw [mul_assoc (hecke_mainCoeff q χ m k1 k2), hN1s]
    field_simp [hs1]; ring
  linear_combination hkey

/-- Analytic continuation agrees with the Dirichlet series on `Re(s) > 1`. -/
theorem hecke_LFunction_eq_LSeries (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ)
    {s : ℂ} (hs : 1 < s.re) :
    hecke_LFunction q χ m k1 k2 s = hecke_LSeries q χ m k1 k2 s := by
  have hsum := hecke_LSeries_summable q χ m k1 k2 hs
  have h1 : Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, hecke_coeff q χ m k1 k2 n * (n : ℂ) ^ (-s))
      Filter.atTop (nhds (hecke_LSeries q χ m k1 k2 s)) := by
    have ht := hsum.hasSum.tendsto_sum_nat
    have hshift : Filter.Tendsto
        (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), hecke_coeff q χ m k1 k2 n * (n : ℂ) ^ (-s))
        Filter.atTop (nhds (hecke_LSeries q χ m k1 k2 s)) :=
      ht.comp (Filter.tendsto_add_atTop_nat 1)
    refine hshift.congr fun N => ?_
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos N), hecke_coeff_zero, zero_mul, zero_add]
    rfl
  -- Show RHS of hecke_abel_finite tends to hecke_LFunction q χ m k1 k2 s
  have hrem_tendsto : Filter.Tendsto
      (fun N : ℕ => hecke_remainder q χ m k1 k2 (N : ℝ) * (N : ℂ) ^ (-s))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let M : ℝ := hecke_Csum * (1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)|)
    have ht1 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (3 / 4 - s.re)) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < -(3 / 4 - s.re))).comp tendsto_natCast_atTop_atTop
        |>.congr (fun N => by simp)
    have ht2 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-s.re)) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < s.re)).comp tendsto_natCast_atTop_atTop
    have hdom : Filter.Tendsto
        (fun N : ℕ => M * ((q : ℝ) * (N : ℝ) ^ (3 / 4 - s.re) + (q : ℝ) ^ 4 * (N : ℝ) ^ (-s.re)))
        Filter.atTop (nhds 0) := by
      simpa using ((ht1.const_mul (q : ℝ)).add (ht2.const_mul ((q : ℝ) ^ 4))).const_mul M
    refine squeeze_zero_norm' (a := fun N : ℕ => M * ((q : ℝ) * (N : ℝ) ^ (3 / 4 - s.re) + (q : ℝ) ^ 4 * (N : ℝ) ^ (-s.re))) ?_ hdom
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN0 : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
    rw [norm_norm, norm_mul, hecke_norm_natCast_cpow N hN s]
    have hrem := hecke_ballSum_approx_spec q χ m k1 k2 hN1
    have hp : (N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (-s.re) = (N : ℝ) ^ (3 / 4 - s.re) := by
      rw [← Real.rpow_add hN0, sub_eq_add_neg]
    calc ‖hecke_remainder q χ m k1 k2 (N : ℝ)‖ * (N : ℝ) ^ (-s.re)
        ≤ M * ((q : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) + (q : ℝ) ^ 4) * (N : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right hrem (Real.rpow_nonneg hN0.le _)
      _ = M * ((q : ℝ) * ((N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (-s.re)) +
            (q : ℝ) ^ 4 * (N : ℝ) ^ (-s.re)) := by ring
      _ = M * ((q : ℝ) * (N : ℝ) ^ (3 / 4 - s.re) + (q : ℝ) ^ 4 * (N : ℝ) ^ (-s.re)) := by rw [hp]
  have hpow_tendsto : Filter.Tendsto
      (fun N : ℕ => hecke_mainCoeff q χ m k1 k2 / (s - 1) * (N : ℂ) ^ (1 - s))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have ht : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (1 - s.re)) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < -(1 - s.re))).comp tendsto_natCast_atTop_atTop
        |>.congr (fun N => by simp)
    have hdom : Filter.Tendsto
        (fun N : ℕ => ‖hecke_mainCoeff q χ m k1 k2 / (s - 1)‖ * (N : ℝ) ^ (1 - s.re))
        Filter.atTop (nhds 0) := by
      simpa using ht.const_mul ‖hecke_mainCoeff q χ m k1 k2 / (s - 1)‖
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    rw [norm_norm, norm_mul, ← Complex.ofReal_natCast, hecke_norm_ofReal_cpow_of_pos hN0]
    have hre : (1 - s).re = 1 - s.re := by simp
    rw [hre]
  have hint_tendsto : Filter.Tendsto
      (fun N : ℕ => ∫ t in (1 : ℝ)..(N : ℝ), hecke_remainder q χ m k1 k2 t * (t : ℂ) ^ (-(s + 1)))
      Filter.atTop (nhds (hecke_LIntegral q χ m k1 k2 s)) :=
    intervalIntegral_tendsto_integral_Ioi 1
      (hecke_LIntegral_integrableOn q χ m k1 k2 (by linarith : 3 / 4 < s.re))
      tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, hecke_coeff q χ m k1 k2 n * (n : ℂ) ^ (-s))
      Filter.atTop (nhds (hecke_LFunction q χ m k1 k2 s)) := by
    have hcomb : Filter.Tendsto
        (fun N : ℕ => hecke_mainCoeff q χ m k1 k2 * (s / (s - 1)) +
          hecke_remainder q χ m k1 k2 (N : ℝ) * (N : ℂ) ^ (-s) -
          hecke_mainCoeff q χ m k1 k2 / (s - 1) * (N : ℂ) ^ (1 - s) +
          s * ∫ t in (1 : ℝ)..(N : ℝ), hecke_remainder q χ m k1 k2 t * (t : ℂ) ^ (-(s + 1)))
        Filter.atTop (nhds (hecke_LFunction q χ m k1 k2 s)) := by
      unfold hecke_LFunction
      have h := (((tendsto_const_nhds (x := hecke_mainCoeff q χ m k1 k2 * (s / (s - 1)))).add
        hrem_tendsto).sub hpow_tendsto).add (hint_tendsto.const_mul s)
      simpa using h
    refine hcomb.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact (hecke_abel_finite q χ m k1 k2 hs hN).symm
  exact tendsto_nhds_unique h2 h1

/-! ### Section 3: Uniform Bounds, Derivative Bounds, Log Bound at `s = 1`, Lifting, Real-Valuedness -/

/-- Direct bound on `hecke_LIntegral` on `Re(s) ≥ σ₀ > 3/4`. -/
lemma hecke_LIntegral_bound (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ)
    {σ₀ : ℝ} (hσ₀ : 3 / 4 < σ₀) {s : ℂ} (hs : σ₀ ≤ s.re) :
    ‖hecke_LIntegral q χ m k1 k2 s‖ ≤
      hecke_Csum * (1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)|) *
        ((q : ℝ) / (σ₀ - 3 / 4) + (q : ℝ) ^ 4 / σ₀) := by
  let M : ℝ := hecke_Csum * (1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)|)
  have h1_int : IntegrableOn (fun t : ℝ => t ^ (-(σ₀ + 1 / 4))) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have h2_int : IntegrableOn (fun t : ℝ => t ^ (-(σ₀ + 1))) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hdom_int : IntegrableOn (fun t : ℝ =>
      M * ((q : ℝ) * t ^ (-(σ₀ + 1 / 4)) + (q : ℝ) ^ 4 * t ^ (-(σ₀ + 1)))) (Set.Ioi (1 : ℝ)) :=
    ((h1_int.const_mul (q : ℝ)).add (h2_int.const_mul ((q : ℝ) ^ 4))).const_mul M
  have hle : ‖hecke_LIntegral q χ m k1 k2 s‖ ≤
      ∫ t in Set.Ioi (1 : ℝ), M * ((q : ℝ) * t ^ (-(σ₀ + 1 / 4)) + (q : ℝ) ^ 4 * t ^ (-(σ₀ + 1))) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine MeasureTheory.setIntegral_mono_on
      (hecke_LIntegral_integrableOn q χ m k1 k2 (by linarith)).norm hdom_int measurableSet_Ioi ?_
    intro t ht
    have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
    rw [norm_mul, hecke_norm_ofReal_cpow_of_pos ht0]
    have hre : (-(s + 1)).re = -(s.re + 1) := by simp
    rw [hre]
    have hrem := hecke_ballSum_approx_spec q χ m k1 k2 ht1
    have hrpow_le : t ^ (-(s.re + 1)) ≤ t ^ (-(σ₀ + 1)) :=
      Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
    have hpow : t ^ (3 / 4 : ℝ) * t ^ (-(σ₀ + 1)) = t ^ (-(σ₀ + 1 / 4)) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    calc ‖hecke_remainder q χ m k1 k2 t‖ * t ^ (-(s.re + 1))
        ≤ M * ((q : ℝ) * t ^ (3 / 4 : ℝ) + (q : ℝ) ^ 4) * t ^ (-(σ₀ + 1)) :=
          mul_le_mul hrem hrpow_le (Real.rpow_nonneg ht0.le _)
            (mul_nonneg (mul_nonneg hecke_Csum_pos.le (by positivity)) (by positivity))
      _ = M * ((q : ℝ) * (t ^ (3 / 4 : ℝ) * t ^ (-(σ₀ + 1))) + (q : ℝ) ^ 4 * t ^ (-(σ₀ + 1))) := by ring
      _ = M * ((q : ℝ) * t ^ (-(σ₀ + 1 / 4)) + (q : ℝ) ^ 4 * t ^ (-(σ₀ + 1))) := by rw [hpow]
  refine hle.trans_eq ?_
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add (h1_int.const_mul (q : ℝ)) (h2_int.const_mul ((q : ℝ) ^ 4)),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith : -(σ₀ + 1 / 4) < -1) zero_lt_one,
    integral_Ioi_rpow_of_lt (by linarith : -(σ₀ + 1) < -1) zero_lt_one,
    Real.one_rpow, Real.one_rpow]
  have h1 : -1 / (-(σ₀ + 1 / 4) + 1) = 1 / (σ₀ - 3 / 4) := by
    have hneg : -(σ₀ + 1 / 4) + 1 = -(σ₀ - 3 / 4) := by ring
    rw [hneg, neg_div_neg_eq]
  have h2 : -1 / (-(σ₀ + 1) + 1) = 1 / σ₀ := by
    have hneg : -(σ₀ + 1) + 1 = -σ₀ := by ring
    rw [hneg, neg_div_neg_eq]
  rw [h1, h2]; ring

/-- Direct bound on `deriv (hecke_LIntegral)` on `Re(s) ≥ σ₀ > 3/4`. -/
lemma hecke_deriv_LIntegral_bound (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ)
    {σ₀ : ℝ} (hσ₀ : 3 / 4 < σ₀) {s : ℂ} (hs : σ₀ ≤ s.re) :
    ‖deriv (hecke_LIntegral q χ m k1 k2) s‖ ≤
      hecke_Csum * (1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)|) *
        (4 / (σ₀ - 3 / 4) ^ 2) * ((q : ℝ) + (q : ℝ) ^ 4) := by
  rw [(hecke_LIntegral_hasDerivAt q χ m k1 k2 (by linarith)).deriv]
  let δ : ℝ := (σ₀ - 3 / 4) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let M : ℝ := hecke_Csum * (1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)|)
  have h1_int : IntegrableOn (fun t : ℝ => t ^ (-(σ₀ - δ + 1 / 4))) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by dsimp [δ]; linarith) zero_lt_one
  have h2_int : IntegrableOn (fun t : ℝ => t ^ (-(σ₀ - δ + 1))) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by dsimp [δ]; linarith) zero_lt_one
  have hdom_int : IntegrableOn (fun t : ℝ =>
      (M / δ) * ((q : ℝ) * t ^ (-(σ₀ - δ + 1 / 4)) + (q : ℝ) ^ 4 * t ^ (-(σ₀ - δ + 1))))
      (Set.Ioi (1 : ℝ)) :=
    ((h1_int.const_mul (q : ℝ)).add (h2_int.const_mul ((q : ℝ) ^ 4))).const_mul (M / δ)
  have hF'_meas : AEStronglyMeasurable
      (fun t : ℝ => -(Real.log t : ℂ) * hecke_remainder q χ m k1 k2 t * (t : ℂ) ^ (-(s + 1)))
      (volume.restrict (Set.Ioi (1 : ℝ))) := by
    have hlog : Measurable (fun t : ℝ => -(Real.log t : ℂ)) :=
      (Complex.continuous_ofReal.measurable.comp Real.measurable_log).neg
    have hrem := hecke_measurable_remainder q χ m k1 k2
    exact (hlog.mul hrem).aestronglyMeasurable.mul
      (hecke_aestronglyMeasurable_cpow_Ioi (-(s + 1)) zero_lt_one)
  have hpt : ∀ t ∈ Set.Ioi (1 : ℝ),
      ‖-(Real.log t : ℂ) * hecke_remainder q χ m k1 k2 t * (t : ℂ) ^ (-(s + 1))‖ ≤
        (M / δ) * ((q : ℝ) * t ^ (-(σ₀ - δ + 1 / 4)) + (q : ℝ) ^ 4 * t ^ (-(σ₀ - δ + 1))) := by
    intro t ht
    have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg ht1), hecke_norm_ofReal_cpow_of_pos ht0]
    have hre : (-(s + 1)).re = -(s.re + 1) := by simp
    rw [hre]
    have hlog_le := hecke_log_le_div_rpow hδ ht1
    have hrem := hecke_ballSum_approx_spec q χ m k1 k2 ht1
    have hrpow_le : t ^ (-(s.re + 1)) ≤ t ^ (-(σ₀ + 1)) :=
      Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
    have hp1 : t ^ δ * t ^ (3 / 4 : ℝ) * t ^ (-(σ₀ + 1)) = t ^ (-(σ₀ - δ + 1 / 4)) := by
      rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 1; ring
    have hp2 : t ^ δ * t ^ (-(σ₀ + 1)) = t ^ (-(σ₀ - δ + 1)) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    have hMnn : 0 ≤ M := mul_nonneg hecke_Csum_pos.le (by positivity)
    calc Real.log t * ‖hecke_remainder q χ m k1 k2 t‖ * t ^ (-(s.re + 1))
        ≤ (t ^ δ / δ) * (M * ((q : ℝ) * t ^ (3 / 4 : ℝ) + (q : ℝ) ^ 4)) * t ^ (-(σ₀ + 1)) :=
          mul_le_mul (mul_le_mul hlog_le hrem (norm_nonneg _) (by positivity))
            hrpow_le (Real.rpow_nonneg ht0.le _)
            (mul_nonneg (by positivity) (mul_nonneg hMnn (by positivity)))
      _ = (M / δ) * ((q : ℝ) * (t ^ δ * t ^ (3 / 4 : ℝ) * t ^ (-(σ₀ + 1))) +
            (q : ℝ) ^ 4 * (t ^ δ * t ^ (-(σ₀ + 1)))) := by ring
      _ = _ := by rw [hp1, hp2]
  have hf_int : IntegrableOn
      (fun t : ℝ => -(Real.log t : ℂ) * hecke_remainder q χ m k1 k2 t * (t : ℂ) ^ (-(s + 1)))
      (Set.Ioi (1 : ℝ)) :=
    hdom_int.mono' hF'_meas (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hpt t ht)
  have hle : ‖∫ t in Set.Ioi (1 : ℝ),
        -(Real.log t : ℂ) * hecke_remainder q χ m k1 k2 t * (t : ℂ) ^ (-(s + 1))‖ ≤
      ∫ t in Set.Ioi (1 : ℝ),
        (M / δ) * ((q : ℝ) * t ^ (-(σ₀ - δ + 1 / 4)) + (q : ℝ) ^ 4 * t ^ (-(σ₀ - δ + 1))) :=
    (norm_integral_le_integral_norm _).trans
      (MeasureTheory.setIntegral_mono_on hf_int.norm hdom_int measurableSet_Ioi hpt)
  refine hle.trans ?_
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add (h1_int.const_mul (q : ℝ)) (h2_int.const_mul ((q : ℝ) ^ 4)),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    integral_Ioi_rpow_of_lt (by dsimp [δ]; linarith : -(σ₀ - δ + 1 / 4) < -1) zero_lt_one,
    integral_Ioi_rpow_of_lt (by dsimp [δ]; linarith : -(σ₀ - δ + 1) < -1) zero_lt_one,
    Real.one_rpow, Real.one_rpow]
  have h1 : -1 / (-(σ₀ - δ + 1 / 4) + 1) = 1 / δ := by
    have : δ ≠ 0 := hδ.ne'
    have : -(σ₀ - δ + 1 / 4) + 1 = -δ := by dsimp [δ]; ring
    rw [this]; field_simp
  have h2 : -1 / (-(σ₀ - δ + 1) + 1) ≤ 1 / δ := by
    have : -(σ₀ - δ + 1) + 1 = -(σ₀ - δ) := by ring
    rw [this, neg_div_neg_eq]
    exact one_div_le_one_div_of_le hδ (by dsimp [δ]; linarith)
  have hMnn : 0 ≤ M / δ := div_nonneg (mul_nonneg hecke_Csum_pos.le (by positivity)) hδ.le
  calc (M / δ) * ((q : ℝ) * (-1 / (-(σ₀ - δ + 1 / 4) + 1)) +
          (q : ℝ) ^ 4 * (-1 / (-(σ₀ - δ + 1) + 1)))
      ≤ (M / δ) * ((q : ℝ) * (1 / δ) + (q : ℝ) ^ 4 * (1 / δ)) := by
        rw [h1]; gcongr
    _ = M * (4 / (σ₀ - 3 / 4) ^ 2) * ((q : ℝ) + (q : ℝ) ^ 4) := by
        have hne : σ₀ - 3 / 4 ≠ 0 := by linarith
        dsimp only [δ]; field_simp [hne]; ring

/-- Uniform polynomial convexity bound on `Re(s) ≥ 7/8` for non-principal Hecke L-functions. -/
theorem hecke_LFunction_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ) (s : ℂ),
        ¬(χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0) → 7 / 8 ≤ s.re →
        ‖hecke_LFunction q χ m k1 k2 s‖ ≤
          C * (q : ℝ) ^ 4 * (1 + ‖s‖ + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)|) ^ 2 := by
  have hCs := hecke_Csum_pos
  refine ⟨10 * hecke_Csum, by positivity, fun q _ χ m k1 k2 s hne hs => ?_⟩
  rw [hecke_LFunction_eq_mul_LIntegral hne, norm_mul]
  have hI := hecke_LIntegral_bound q χ m k1 k2 (σ₀ := 7 / 8) (by norm_num) hs
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq_le : (q : ℝ) ≤ (q : ℝ) ^ 4 := by
    have := pow_le_pow_right₀ hq1 (by norm_num : 1 ≤ 4); simpa using this
  have hq_comb : (q : ℝ) / (7 / 8 - 3 / 4) + (q : ℝ) ^ 4 / (7 / 8) ≤ 10 * (q : ℝ) ^ 4 := by
    have h18 : (7 / 8 - 3 / 4 : ℝ) = 1 / 8 := by norm_num
    rw [h18]; linarith
  have h1 : ‖hecke_LIntegral q χ m k1 k2 s‖ ≤
      10 * hecke_Csum * (q : ℝ) ^ 4 * (1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)|) := by
    calc ‖hecke_LIntegral q χ m k1 k2 s‖
        ≤ hecke_Csum * (1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)|) * (10 * (q : ℝ) ^ 4) :=
          hI.trans (mul_le_mul_of_nonneg_left hq_comb (mul_nonneg hCs.le (by positivity)))
      _ = 10 * hecke_Csum * (q : ℝ) ^ 4 * (1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)|) := by ring
  let P : ℝ := 1 + ‖s‖ + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)|
  have hsP : ‖s‖ ≤ P := by dsimp [P]; linarith [abs_nonneg (m : ℝ), abs_nonneg (k1 : ℝ), abs_nonneg (k2 : ℝ)]
  have hmP : 1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)| ≤ P := by dsimp [P]; linarith [norm_nonneg s]
  calc ‖s‖ * ‖hecke_LIntegral q χ m k1 k2 s‖
      ≤ P * (10 * hecke_Csum * (q : ℝ) ^ 4 * P) :=
        mul_le_mul hsP (h1.trans (mul_le_mul_of_nonneg_left hmP (by positivity)))
          (norm_nonneg _) (by dsimp [P]; positivity)
    _ = 10 * hecke_Csum * (q : ℝ) ^ 4 * P ^ 2 := by ring

/-- Uniform polynomial bound on `deriv (hecke_LFunction)` on `Re(s) ≥ 7/8` for non-principal characters. -/
theorem hecke_LFunction_deriv_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ) (s : ℂ),
        ¬(χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0) → 7 / 8 ≤ s.re →
        ‖deriv (hecke_LFunction q χ m k1 k2) s‖ ≤
          C * (q : ℝ) ^ 4 * (1 + ‖s‖ + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)|) ^ 2 := by
  have hCs := hecke_Csum_pos
  refine ⟨600 * hecke_Csum, by positivity, fun q _ χ m k1 k2 s hne hs => ?_⟩
  have heq : hecke_LFunction q χ m k1 k2 = fun z => z * hecke_LIntegral q χ m k1 k2 z :=
    funext (hecke_LFunction_eq_mul_LIntegral hne)
  rw [heq]
  have hdI := hecke_LIntegral_hasDerivAt q χ m k1 k2 (by linarith : 3 / 4 < s.re)
  have hprod : deriv (fun z => z * hecke_LIntegral q χ m k1 k2 z) s =
      hecke_LIntegral q χ m k1 k2 s + s * deriv (hecke_LIntegral q χ m k1 k2) s := by
    have h := ((hasDerivAt_id' s).fun_mul hdI.differentiableAt.hasDerivAt).deriv
    simpa using h
  rw [hprod]
  have hI := hecke_LIntegral_bound q χ m k1 k2 (σ₀ := 7 / 8) (by norm_num) hs
  have hdI_b := hecke_deriv_LIntegral_bound q χ m k1 k2 (σ₀ := 7 / 8) (by norm_num) hs
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq_le : (q : ℝ) ≤ (q : ℝ) ^ 4 := by
    have := pow_le_pow_right₀ hq1 (by norm_num : 1 ≤ 4); simpa using this
  have hq_comb : (q : ℝ) / (7 / 8 - 3 / 4) + (q : ℝ) ^ 4 / (7 / 8) ≤ 10 * (q : ℝ) ^ 4 := by
    have h18 : (7 / 8 - 3 / 4 : ℝ) = 1 / 8 := by norm_num
    rw [h18]; linarith
  have hI' : ‖hecke_LIntegral q χ m k1 k2 s‖ ≤
      10 * hecke_Csum * (q : ℝ) ^ 4 * (1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)|) := by
    calc ‖hecke_LIntegral q χ m k1 k2 s‖
        ≤ hecke_Csum * (1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)|) * (10 * (q : ℝ) ^ 4) :=
          hI.trans (mul_le_mul_of_nonneg_left hq_comb (mul_nonneg hCs.le (by positivity)))
      _ = _ := by ring
  have hdI' : ‖deriv (hecke_LIntegral q χ m k1 k2) s‖ ≤
      512 * hecke_Csum * (q : ℝ) ^ 4 * (1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)|) := by
    have h4 : (4 : ℝ) / (7 / 8 - 3 / 4) ^ 2 = 256 := by norm_num
    rw [h4] at hdI_b
    calc ‖deriv (hecke_LIntegral q χ m k1 k2) s‖
        ≤ hecke_Csum * (1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)|) * 256 * (2 * (q : ℝ) ^ 4) :=
          hdI_b.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      _ = _ := by ring
  let P : ℝ := 1 + ‖s‖ + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)|
  have hP1 : 1 ≤ P := by dsimp [P]; linarith [norm_nonneg s, abs_nonneg (m : ℝ), abs_nonneg (k1 : ℝ), abs_nonneg (k2 : ℝ)]
  have hsP : ‖s‖ ≤ P := by dsimp [P]; linarith [abs_nonneg (m : ℝ), abs_nonneg (k1 : ℝ), abs_nonneg (k2 : ℝ)]
  have hmP : 1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)| ≤ P := by dsimp [P]; linarith [norm_nonneg s]
  calc ‖hecke_LIntegral q χ m k1 k2 s + s * deriv (hecke_LIntegral q χ m k1 k2) s‖
      ≤ ‖hecke_LIntegral q χ m k1 k2 s‖ + ‖s‖ * ‖deriv (hecke_LIntegral q χ m k1 k2) s‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_mul])
    _ ≤ 10 * hecke_Csum * (q : ℝ) ^ 4 * P + P * (512 * hecke_Csum * (q : ℝ) ^ 4 * P) := by
        have h1 := hI'.trans (mul_le_mul_of_nonneg_left hmP (by positivity))
        have h2 := mul_le_mul hsP (hdI'.trans (mul_le_mul_of_nonneg_left hmP (by positivity)))
          (norm_nonneg _) (by positivity)
        linarith
    _ ≤ 10 * hecke_Csum * (q : ℝ) ^ 4 * P ^ 2 + 512 * hecke_Csum * (q : ℝ) ^ 4 * P ^ 2 := by
        have hPsq : P ≤ P ^ 2 := by nlinarith
        have hnn : 0 ≤ 10 * hecke_Csum * (q : ℝ) ^ 4 := by positivity
        nlinarith
    _ ≤ 600 * hecke_Csum * (q : ℝ) ^ 4 * P ^ 2 := by
        have : 0 ≤ hecke_Csum * (q : ℝ) ^ 4 * P ^ 2 := by positivity
        linarith

/-- Uniform polynomial bound on `hecke_LFunction_reg q s` (the pole-subtracted principal L-function) on `Re(s) ≥ 7/8`. -/
theorem hecke_LFunction_reg_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) [NeZero q] (s : ℂ), 7 / 8 ≤ s.re →
        ‖hecke_LFunction_reg q s‖ ≤ C * (q : ℝ) ^ 4 * (1 + ‖s‖) := by
  have hCs := hecke_Csum_pos
  have hrho := cyc5Rho_pos
  refine ⟨cyc5Rho + 10 * hecke_Csum, by linarith, fun q _ s hs => ?_⟩
  unfold hecke_LFunction_reg
  have hI := hecke_LIntegral_bound q 1 0 0 0 (σ₀ := 7 / 8) (by norm_num) hs
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq_le : (q : ℝ) ≤ (q : ℝ) ^ 4 := by
    have := pow_le_pow_right₀ hq1 (by norm_num : 1 ≤ 4); simpa using this
  have hq4_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ 4 := by nlinarith
  have hmc : ‖hecke_mainCoeff q 1 0 0 0‖ ≤ cyc5Rho := by
    rw [hecke_mainCoeff_principal, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have htot_le : (cTotientNat q : ℝ) ≤ (q : ℝ) ^ 4 := by
      exact_mod_cast hecke_cTotientNat_le q
    have hdiv : (cTotientNat q : ℝ) / (q : ℝ) ^ 4 ≤ 1 :=
      (div_le_one (by positivity)).mpr htot_le
    nlinarith
  have hI' : ‖hecke_LIntegral q 1 0 0 0 s‖ ≤ 10 * hecke_Csum * (q : ℝ) ^ 4 := by
    simp only [Int.cast_zero, abs_zero, add_zero, mul_one] at hI
    exact hI.trans (by
      have h18 : (7 / 8 - 3 / 4 : ℝ) = 1 / 8 := by norm_num
      have hcomb : (q : ℝ) / (7 / 8 - 3 / 4) + (q : ℝ) ^ 4 / (7 / 8) ≤ 10 * (q : ℝ) ^ 4 := by
        rw [h18]; linarith
      calc hecke_Csum * ((q : ℝ) / (7 / 8 - 3 / 4) + (q : ℝ) ^ 4 / (7 / 8))
          ≤ hecke_Csum * (10 * (q : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hcomb hCs.le
        _ = 10 * hecke_Csum * (q : ℝ) ^ 4 := by ring)
  calc ‖hecke_mainCoeff q 1 0 0 0 + s * hecke_LIntegral q 1 0 0 0 s‖
      ≤ ‖hecke_mainCoeff q 1 0 0 0‖ + ‖s‖ * ‖hecke_LIntegral q 1 0 0 0 s‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_mul])
    _ ≤ cyc5Rho + ‖s‖ * (10 * hecke_Csum * (q : ℝ) ^ 4) := by
        gcongr
    _ ≤ cyc5Rho * (q : ℝ) ^ 4 * (1 + ‖s‖) + 10 * hecke_Csum * (q : ℝ) ^ 4 * (1 + ‖s‖) := by
        have h1 : cyc5Rho ≤ cyc5Rho * (q : ℝ) ^ 4 * (1 + ‖s‖) := by
          have : 1 ≤ (q : ℝ) ^ 4 * (1 + ‖s‖) := by nlinarith [norm_nonneg s]
          nlinarith
        have h2 : ‖s‖ * (10 * hecke_Csum * (q : ℝ) ^ 4) ≤ 10 * hecke_Csum * (q : ℝ) ^ 4 * (1 + ‖s‖) := by
          have : 0 ≤ 10 * hecke_Csum * (q : ℝ) ^ 4 := by positivity
          nlinarith
        linarith
    _ = (cyc5Rho + 10 * hecke_Csum) * (q : ℝ) ^ 4 * (1 + ‖s‖) := by ring

/-- Logarithmic upper bound `‖hecke_LFunction q χ 0 0 0 1‖ ≤ C_log * (1 + log q)` for `χ ≠ 1`. -/
theorem hecke_LFunction_one_log_bound :
    ∃ C_log : ℝ, 0 < C_log ∧
      ∀ (q : ℕ) [NeZero q] (χ : hecke_Char q), χ ≠ 1 →
        ‖hecke_LFunction q χ 0 0 0 1‖ ≤ C_log * (1 + Real.log (q : ℝ)) := by
  obtain ⟨C_ball, hC_ball, hball⟩ := card_cPrimaryBall_le
  have hCs := hecke_Csum_pos
  refine ⟨16 * C_ball + 5 * hecke_Csum, by positivity, fun q _ χ hχ => ?_⟩
  have hne : ¬(χ = 1 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0) := fun h => hχ h.1
  rw [hecke_LFunction_eq_mul_LIntegral hne, one_mul]
  unfold hecke_LIntegral
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq0 : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le zero_lt_one hq1
  let X0 : ℝ := (q : ℝ) ^ (16 : ℕ)
  have hX0_ge1 : (1 : ℝ) ≤ X0 := one_le_pow₀ hq1
  have hX0_pos : (0 : ℝ) < X0 := lt_of_lt_of_le zero_lt_one hX0_ge1
  have hint_full := hecke_LIntegral_integrableOn q χ 0 0 0 (s := (1 : ℂ)) (by norm_num)
  -- Split Ioi 1 = Ioc 1 X0 ∪ Ioi X0
  have hdisj : Disjoint (Set.Ioc (1 : ℝ) X0) (Set.Ioi X0) := Set.Ioc_disjoint_Ioi le_rfl
  have hunion : Set.Ioi (1 : ℝ) = Set.Ioc 1 X0 ∪ Set.Ioi X0 := (Set.Ioc_union_Ioi_eq_Ioi hX0_ge1).symm
  have hint_1 : IntegrableOn (fun t : ℝ => hecke_remainder q χ 0 0 0 t * (t : ℂ) ^ (-(1 + 1 : ℂ)))
      (Set.Ioc 1 X0) := hint_full.mono_set (fun _ ht => ht.1)
  have hint_2 : IntegrableOn (fun t : ℝ => hecke_remainder q χ 0 0 0 t * (t : ℂ) ^ (-(1 + 1 : ℂ)))
      (Set.Ioi X0) := hint_full.mono_set (fun _ ht => lt_of_le_of_lt hX0_ge1 ht)
  rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hint_1 hint_2]
  -- Bound the first piece ∫_{Ioc 1 X0} ‖S(t)‖ * t^(-2) dt ≤ C_ball * ∫_1^{X0} t^(-1) dt = 16 * C_ball * log q
  have hpiece1 : ‖∫ t in Set.Ioc (1 : ℝ) X0, hecke_remainder q χ 0 0 0 t * (t : ℂ) ^ (-(1 + 1 : ℂ))‖ ≤
      16 * C_ball * Real.log (q : ℝ) := by
    have hdom1 : IntegrableOn (fun t : ℝ => C_ball * t⁻¹) (Set.Ioc 1 X0) := by
      have hcont : ContinuousOn (fun t : ℝ => C_ball * t⁻¹) (Set.Icc 1 X0) :=
        continuousOn_const.mul (continuousOn_inv₀.mono fun t ht => (lt_of_lt_of_le zero_lt_one ht.1).ne')
      exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hle1 : ‖∫ t in Set.Ioc (1 : ℝ) X0, hecke_remainder q χ 0 0 0 t * (t : ℂ) ^ (-(1 + 1 : ℂ))‖ ≤
        ∫ t in Set.Ioc (1 : ℝ) X0, C_ball * t⁻¹ := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine MeasureTheory.setIntegral_mono_on hint_1.norm hdom1 measurableSet_Ioc fun t ht => ?_
      have ht1 : (1 : ℝ) ≤ t := le_of_lt ht.1
      have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht.1
      rw [norm_mul, hecke_norm_ofReal_cpow_of_pos ht0]
      have hre : (-(1 + 1 : ℂ)).re = -2 := by norm_num
      rw [hre]
      have hrem_eq : hecke_remainder q χ 0 0 0 t = hecke_ballSum q χ 0 0 0 t := by
        unfold hecke_remainder; rw [hecke_mainCoeff_eq_zero hne, zero_mul, sub_zero]
      rw [hrem_eq]
      have hS_le : ‖hecke_ballSum q χ 0 0 0 t‖ ≤ C_ball * t := by
        calc ‖∑ x ∈ cPrimaryBall ⌊t⌋₊, hecke_grossen q χ 0 0 0 x‖
            ≤ ∑ x ∈ cPrimaryBall ⌊t⌋₊, ‖hecke_grossen q χ 0 0 0 x‖ := norm_sum_le _ _
          _ ≤ ∑ _x ∈ cPrimaryBall ⌊t⌋₊, (1 : ℝ) :=
              Finset.sum_le_sum fun x _ => hecke_grossen_norm_le_one q χ 0 0 0 x
          _ = ((cPrimaryBall ⌊t⌋₊).card : ℝ) := by simp
          _ ≤ C_ball * (⌊t⌋₊ : ℝ) := hball ⌊t⌋₊
          _ ≤ C_ball * t := mul_le_mul_of_nonneg_left (Nat.floor_le ht0.le) hC_ball.le
      have ht2 : t * t ^ (-2 : ℝ) = t⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]
        field_simp [ht0.ne']
      calc ‖hecke_ballSum q χ 0 0 0 t‖ * t ^ (-2 : ℝ)
          ≤ (C_ball * t) * t ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_right hS_le (Real.rpow_nonneg ht0.le _)
        _ = C_ball * (t * t ^ (-2 : ℝ)) := by ring
        _ = C_ball * t⁻¹ := by rw [ht2]
    refine hle1.trans_eq ?_
    rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le hX0_ge1,
      integral_inv_of_pos zero_lt_one hX0_pos, div_one]
    dsimp only [X0]; rw [Real.log_pow]; ring
  -- Bound the tail ∫_{Ioi X0} ‖S(t)‖ * t^(-2) dt ≤ 5 * hecke_Csum
  have hpiece2 : ‖∫ t in Set.Ioi X0, hecke_remainder q χ 0 0 0 t * (t : ℂ) ^ (-(1 + 1 : ℂ))‖ ≤
      5 * hecke_Csum := by
    have h1_int : IntegrableOn (fun t : ℝ => t ^ (-(5 / 4 : ℝ))) (Set.Ioi X0) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hX0_pos
    have h2_int : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ioi X0) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hX0_pos
    have hdom2 : IntegrableOn (fun t : ℝ =>
        hecke_Csum * ((q : ℝ) * t ^ (-(5 / 4 : ℝ)) + (q : ℝ) ^ 4 * t ^ (-2 : ℝ))) (Set.Ioi X0) :=
      ((h1_int.const_mul (q : ℝ)).add (h2_int.const_mul ((q : ℝ) ^ 4))).const_mul hecke_Csum
    have hle2 : ‖∫ t in Set.Ioi X0, hecke_remainder q χ 0 0 0 t * (t : ℂ) ^ (-(1 + 1 : ℂ))‖ ≤
        ∫ t in Set.Ioi X0, hecke_Csum * ((q : ℝ) * t ^ (-(5 / 4 : ℝ)) + (q : ℝ) ^ 4 * t ^ (-2 : ℝ)) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine MeasureTheory.setIntegral_mono_on hint_2.norm hdom2 measurableSet_Ioi fun t ht => ?_
      have ht1 : (1 : ℝ) ≤ t := le_trans hX0_ge1 (le_of_lt ht)
      have ht0 : (0 : ℝ) < t := lt_of_lt_of_le zero_lt_one ht1
      rw [norm_mul, hecke_norm_ofReal_cpow_of_pos ht0]
      have hre : (-(1 + 1 : ℂ)).re = -2 := by norm_num
      rw [hre]
      have hrem := hecke_ballSum_approx_spec q χ 0 0 0 ht1
      simp only [Int.cast_zero, abs_zero, add_zero, mul_one] at hrem
      have hp : t ^ (3 / 4 : ℝ) * t ^ (-2 : ℝ) = t ^ (-(5 / 4 : ℝ)) := by
        rw [← Real.rpow_add ht0]; congr 1; norm_num
      calc ‖hecke_remainder q χ 0 0 0 t‖ * t ^ (-2 : ℝ)
          ≤ hecke_Csum * ((q : ℝ) * t ^ (3 / 4 : ℝ) + (q : ℝ) ^ 4) * t ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_right hrem (Real.rpow_nonneg ht0.le _)
        _ = hecke_Csum * ((q : ℝ) * (t ^ (3 / 4 : ℝ) * t ^ (-2 : ℝ)) + (q : ℝ) ^ 4 * t ^ (-2 : ℝ)) := by ring
        _ = _ := by rw [hp]
    refine hle2.trans ?_
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_add (h1_int.const_mul (q : ℝ)) (h2_int.const_mul ((q : ℝ) ^ 4)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num : -(5 / 4 : ℝ) < -1) hX0_pos,
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hX0_pos]
    have hX1 : X0 ^ (-(5 / 4 : ℝ) + 1) = (q : ℝ) ^ (-4 : ℝ) := by
      dsimp only [X0]
      rw [← Real.rpow_natCast (q : ℝ) 16, ← Real.rpow_mul hq0.le]
      congr 1; norm_num
    have hX2 : X0 ^ ((-2 : ℝ) + 1) = (q : ℝ) ^ (-16 : ℝ) := by
      dsimp only [X0]
      rw [← Real.rpow_natCast (q : ℝ) 16, ← Real.rpow_mul hq0.le]
      congr 1; norm_num
    rw [hX1, hX2]
    have hterm1 : (q : ℝ) * (-(q : ℝ) ^ (-4 : ℝ) / (-(5 / 4 : ℝ) + 1)) ≤ 4 := by
      have h1 : (q : ℝ) * (-(q : ℝ) ^ (-4 : ℝ) / (-(5 / 4 : ℝ) + 1)) = 4 * (q : ℝ) ^ (-3 : ℝ) := by
        have hqpow : (q : ℝ) * (q : ℝ) ^ (-4 : ℝ) = (q : ℝ) ^ (-3 : ℝ) := by
          calc (q : ℝ) * (q : ℝ) ^ (-4 : ℝ)
              = (q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ (-4 : ℝ) := by rw [Real.rpow_one]
            _ = (q : ℝ) ^ ((1 : ℝ) + (-4 : ℝ)) := (Real.rpow_add hq0 _ _).symm
            _ = (q : ℝ) ^ (-3 : ℝ) := by norm_num
        calc (q : ℝ) * (-(q : ℝ) ^ (-4 : ℝ) / (-(5 / 4 : ℝ) + 1))
            = 4 * ((q : ℝ) * (q : ℝ) ^ (-4 : ℝ)) := by ring
          _ = 4 * (q : ℝ) ^ (-3 : ℝ) := by rw [hqpow]
      rw [h1]
      have hle : (q : ℝ) ^ (-3 : ℝ) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num : (-3 : ℝ) ≤ 0)
      linarith
    have hterm2 : (q : ℝ) ^ 4 * (-(q : ℝ) ^ (-16 : ℝ) / ((-2 : ℝ) + 1)) ≤ 1 := by
      have h2 : (q : ℝ) ^ 4 * (-(q : ℝ) ^ (-16 : ℝ) / ((-2 : ℝ) + 1)) = (q : ℝ) ^ (-12 : ℝ) := by
        have hqpow : (q : ℝ) ^ 4 * (q : ℝ) ^ (-16 : ℝ) = (q : ℝ) ^ (-12 : ℝ) := by
          rw [← Real.rpow_natCast (q : ℝ) 4, ← Real.rpow_add hq0]; congr 1; norm_num
        calc (q : ℝ) ^ 4 * (-(q : ℝ) ^ (-16 : ℝ) / ((-2 : ℝ) + 1))
            = (q : ℝ) ^ 4 * (q : ℝ) ^ (-16 : ℝ) := by ring
          _ = (q : ℝ) ^ (-12 : ℝ) := hqpow
      rw [h2]
      simpa using Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num : (-12 : ℝ) ≤ 0)
    calc hecke_Csum * ((q : ℝ) * (-(q : ℝ) ^ (-4 : ℝ) / (-(5 / 4 : ℝ) + 1)) +
            (q : ℝ) ^ 4 * (-(q : ℝ) ^ (-16 : ℝ) / ((-2 : ℝ) + 1)))
        ≤ hecke_Csum * (4 + 1) := mul_le_mul_of_nonneg_left (by linarith) hecke_Csum_pos.le
      _ = 5 * hecke_Csum := by ring
  have hlog_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1
  calc ‖(∫ t in Set.Ioc (1 : ℝ) X0, _) + ∫ t in Set.Ioi X0, _‖
      ≤ ‖∫ t in Set.Ioc (1 : ℝ) X0, _‖ + ‖∫ t in Set.Ioi X0, _‖ := norm_add_le _ _
    _ ≤ 16 * C_ball * Real.log (q : ℝ) + 5 * hecke_Csum := add_le_add hpiece1 hpiece2
    _ ≤ (16 * C_ball + 5 * hecke_Csum) * (1 + Real.log (q : ℝ)) := by nlinarith [hC_ball, hCs, hlog_nn]

open scoped Classical in
/-- Analytic continuation of the character-lifting Euler-factor identity to all of `Re(s) > 3/4`
for non-principal unit-trivial characters `χ ≠ 1`. -/
theorem hecke_LFunction_lift_eq (q1 q2 : ℕ) [NeZero q1] [NeZero q2] (χ : hecke_Char q1)
    (hχ : χ ≠ 1) (hneg : hecke_charEval χ negZeta = 1) (hphi : hecke_charEval χ Cyc5.phiUnit = 1)
    {s : ℂ} (hs : 3 / 4 < s.re) :
    hecke_LFunction (q1 * q2) (hecke_liftChar q1 q2 χ) 0 0 0 s =
      hecke_LFunction q1 χ 0 0 0 s *
        ∏ p ∈ (cPrimeDivisors (q2 : Cyc5)).filter (fun p => ¬ p ∣ (q1 : Cyc5)),
          (1 - hecke_charEval χ p * (cyc5Norm p : ℂ) ^ (-s)) := by
  let U : Set ℂ := {z : ℂ | 3 / 4 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_prec : IsPreconnected U := (convex_halfSpace_re_gt (3 / 4 : ℝ)).isPreconnected
  have hχ' : hecke_liftChar q1 q2 χ ≠ 1 := hecke_liftChar_ne_one q1 q2 hχ
  let D := (cPrimeDivisors (q2 : Cyc5)).filter (fun p => ¬ p ∣ (q1 : Cyc5))
  let f : ℂ → ℂ := hecke_LFunction (q1 * q2) (hecke_liftChar q1 q2 χ) 0 0 0
  let g : ℂ → ℂ := fun z => hecke_LFunction q1 χ 0 0 0 z *
    ∏ p ∈ D, (1 - hecke_charEval χ p * (cyc5Norm p : ℂ) ^ (-z))
  have hf_an : AnalyticOnNhd ℂ f U :=
    (hecke_LFunction_differentiableOn (q1 * q2) (hecke_liftChar q1 q2 χ) 0 0 0
      (fun h => hχ' h.1)).analyticOnNhd hU_open
  have hprod_diff : DifferentiableOn ℂ
      (fun z : ℂ => ∏ p ∈ D, (1 - hecke_charEval χ p * (cyc5Norm p : ℂ) ^ (-z))) U := by
    intro z _
    have hd : DifferentiableAt ℂ
        (fun w : ℂ => ∏ p ∈ D, (1 - hecke_charEval χ p * (cyc5Norm p : ℂ) ^ (-w))) z := by
      have hfac : ∀ p ∈ D, DifferentiableAt ℂ
          (fun w : ℂ => 1 - hecke_charEval χ p * (cyc5Norm p : ℂ) ^ (-w)) z := by
        intro p hp
        have hq2_ne : (q2 : Cyc5) ≠ 0 := by
          intro h0
          have := congrArg Cyc5.c0 h0
          simp only [Cyc5.natCast_c0, Cyc5.zero_c0] at this
          exact NeZero.ne q2 (by exact_mod_cast this)
        have hdiv := (mem_cPrimeDivisors hq2_ne).mp (Finset.mem_filter.mp hp).1
        have hp0 : (cyc5Norm p : ℂ) ≠ 0 := by exact_mod_cast (cyc5Norm_pos hdiv.1.1).ne'
        have hcp : HasDerivAt (fun w : ℂ => (cyc5Norm p : ℂ) ^ (-w))
            ((cyc5Norm p : ℂ) ^ (-z) * Complex.log (cyc5Norm p : ℂ) * (-1)) z :=
          (hasDerivAt_neg z).const_cpow (Or.inl hp0)
        exact ((hasDerivAt_const z (1 : ℂ)).sub (hcp.const_mul (hecke_charEval χ p))).differentiableAt
      revert hfac
      induction D using Finset.induction_on with
      | empty => intro _; simpa using differentiableAt_const (1 : ℂ)
      | @insert a S ha ih =>
        intro hfac
        simp_rw [Finset.prod_insert ha]
        exact (hfac a (Finset.mem_insert_self a S)).mul
          (ih fun p hp => hfac p (Finset.mem_insert_of_mem hp))
    exact hd.differentiableWithinAt
  have hg_an : AnalyticOnNhd ℂ g U :=
    ((hecke_LFunction_differentiableOn q1 χ 0 0 0 (fun h => hχ h.1)).mul hprod_diff).analyticOnNhd hU_open
  have h2_mem : (2 : ℂ) ∈ U := by dsimp [U]; norm_num
  have hev : f =ᶠ[nhds (2 : ℂ)] g := by
    have hopen1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen1.mem_nhds (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    dsimp only [f, g, D]
    rw [hecke_LFunction_eq_LSeries (q1 * q2) (hecke_liftChar q1 q2 χ) 0 0 0 hz,
      hecke_LFunction_eq_LSeries q1 χ 0 0 0 hz]
    exact hecke_LSeries_lift_eq q1 q2 χ hneg hphi hz
  exact hf_an.eqOn_of_preconnected_of_eventuallyEq hg_an hU_prec h2_mem hev hs

/-- Real-valuedness of `hecke_LFunction q χ 0 0 0 (σ : ℂ)` for real quadratic unit-trivial `χ`
and real `σ > 3/4` (with `σ ≠ 1` if `χ = 1`). -/
theorem hecke_LFunction_im_eq_zero {q : ℕ} [NeZero q] (χ : hecke_Char q)
    (hsq : χ ^ 2 = 1) (hneg : hecke_charEval χ negZeta = 1)
    (hphi : hecke_charEval χ Cyc5.phiUnit = 1) {σ : ℝ} (hσ : 3 / 4 < σ) :
    (hecke_LFunction q χ 0 0 0 (σ : ℂ)).im = 0 := by
  unfold hecke_LFunction
  have hmc_im : (hecke_mainCoeff q χ 0 0 0 * ((σ : ℂ) / ((σ : ℂ) - 1))).im = 0 := by
    by_cases hχ : χ = 1
    · subst hχ
      rw [hecke_mainCoeff_principal, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_im]
    · rw [hecke_mainCoeff_eq_zero (fun h => hχ h.1), zero_mul, Complex.zero_im]
  have hint_im : (hecke_LIntegral q χ 0 0 0 (σ : ℂ)).im = 0 := by
    unfold hecke_LIntegral
    have hint := hecke_LIntegral_integrableOn q χ 0 0 0 (s := (σ : ℂ)) (by simpa using hσ)
    have hcomm := Complex.imCLM.integral_comp_comm hint
    simp only [Complex.imCLM_apply] at hcomm
    rw [← hcomm]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
    have hcp : (t : ℂ) ^ (-((σ : ℂ) + 1)) = ((t ^ (-(σ + 1)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_neg,
        Complex.ofReal_cpow ht0.le]
    rw [hcp, Complex.mul_im, Complex.ofReal_im, mul_zero, zero_add]
    have hrem_im : (hecke_remainder q χ 0 0 0 t).im = 0 := by
      unfold hecke_remainder hecke_ballSum
      rw [Complex.sub_im, Complex.im_sum]
      have hs1 : ∑ x ∈ cPrimaryBall ⌊t⌋₊, (hecke_grossen q χ 0 0 0 x).im = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxp := (mem_cPrimaryBall.mp hx).1
        rw [hecke_grossen_unit_trivial χ hneg hphi hxp.1]
        exact hecke_charEval_im_eq_zero_of_sq_eq_one hsq x
      have hs2 : (hecke_mainCoeff q χ 0 0 0 * (t : ℂ)).im = 0 := by
        by_cases hχ : χ = 1
        · subst hχ
          rw [hecke_mainCoeff_principal, ← Complex.ofReal_mul, Complex.ofReal_im]
        · rw [hecke_mainCoeff_eq_zero (fun h => hχ h.1), zero_mul, Complex.zero_im]
      rw [hs1, hs2, sub_self]
    rw [hrem_im, zero_mul]
  rw [Complex.add_im, hmc_im, zero_add, Complex.mul_im, Complex.ofReal_im, hint_im]
  ring

end Cyc5Mitsui

