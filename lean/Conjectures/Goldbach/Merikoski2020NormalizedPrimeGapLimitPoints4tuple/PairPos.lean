import Mathlib
import Conjectures.Goldbach.Merikoski2020NormalizedPrimeGapLimitPoints4tuple.PairMain
import Conjectures.Goldbach.ChenProgressionsNThirtieth.BjsBridge
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Mertens
import Conjectures.Goldbach.ChenProgressionsNThirtieth.SieveDirectAux

open Finset BigOperators

namespace Merikoski4

/-!
Lower bound on `T_pos_Lambda` using the BJS linear lower sieve (`SieveDirect.lower_explicit_with_X`)
with empty small-prime pre-sieve `Q = ∅`, `P_sift = {p < X^{11/50} : p prime, p ∤ W', p ≠ q1}`,
and `q1 ∈ Q1Set = {q1 ∈ (X^{1/25}, X^{9/200}] : q1 prime, q1 ∤ W'}`.
-/

/-- Primes `q1 ∈ (X^{1/25}, X^{9/200}]` not dividing `W'`. -/
noncomputable def Q1Set (X W' : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor ((X : ℝ) ^ ((9 : ℝ) / 200)))).filter
    (fun q1 => q1.Prime ∧ (X : ℝ) ^ ((1 : ℝ) / 25) < (q1 : ℝ) ∧ ¬ q1 ∣ W')

/-- Sifting primes `p < X^{11/50}` not dividing `W'` and distinct from `q1`. -/
noncomputable def P_sift (X W' q1 : ℕ) : Finset ℕ :=
  (Finset.range (Nat.ceil ((X : ℝ) ^ ((11 : ℝ) / 50)))).filter
    (fun p => p.Prime ∧ ¬ p ∣ W' ∧ p ≠ q1)

/-! ### Elementary product and logarithm inequalities -/

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 := (hf a (Finset.mem_insert_self a t)).1
    have ha1 := (hf a (Finset.mem_insert_self a t)).2
    have iht := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_nn : 0 ≤ ∑ i ∈ t, f i := Finset.sum_nonneg fun i hi => (hf i (Finset.mem_insert_of_mem hi)).1
    have hmul := mul_le_mul_of_nonneg_left iht (by linarith : 0 ≤ 1 - f a)
    nlinarith

private lemma log_gt_of_pow32_lt {c y : ℝ} (hc0 : 0 ≤ c) (hc32 : c < 32) (hy : (1 / (1 - c / 32)) ^ 32 < y) :
    c < Real.log y := by
  have h1 : 0 < 1 - c / 32 := by linarith
  have hexp_le : Real.exp (c / 32) ≤ 1 / (1 - c / 32) := by
    have h := Real.add_one_le_exp (-(c / 32))
    have hinv : 1 - c / 32 ≤ (Real.exp (c / 32))⁻¹ := by rw [← Real.exp_neg]; linarith
    have hm := mul_le_mul_of_nonneg_left hinv (Real.exp_pos (c / 32)).le
    rw [mul_inv_cancel₀ (Real.exp_pos (c / 32)).ne'] at hm
    exact (le_div_iff₀ h1).mpr (by linarith)
  have hpow : Real.exp c ≤ (1 / (1 - c / 32)) ^ 32 := by
    have h := pow_le_pow_left₀ (Real.exp_pos (c / 32)).le hexp_le 32
    rw [← Real.exp_nat_mul] at h
    have hc_eq : ((32 : ℕ) : ℝ) * (c / 32) = c := by push_cast; ring
    rw [hc_eq] at h; exact h
  have hlt : Real.exp c < y := lt_of_le_of_lt hpow hy
  have hlog := Real.log_lt_log (Real.exp_pos c) hlt
  rwa [Real.log_exp] at hlog

private lemma u_f_eq_log_sub_one {s : ℝ} (hs2 : 2 ≤ s) (hs3 : s ≤ 3) :
    BjsBridge.u_f s = Real.log (s - 1) := by
  have h := BjsBridge.u_f_integral_eq (a := 2) le_rfl hs2
  rw [BjsBridge.u_f_le_two le_rfl, sub_zero] at h
  have hcongr : ∫ t in (2 : ℝ)..s, BjsBridge.u_F (t - 1) / (t - 1) = ∫ t in (2 : ℝ)..s, (t - 1)⁻¹ := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hs2] at ht
    rw [BjsBridge.u_F_on_zero_three (by linarith [ht.1]) (by linarith [ht.2]), one_div]
  rw [hcongr] at h
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) s, HasDerivAt (fun x : ℝ => Real.log (x - 1)) (t - 1)⁻¹ t := fun t ht => by
    rw [Set.uIcc_of_le hs2] at ht
    have hne : t - 1 ≠ 0 := by linarith [ht.1]
    have hd := ((hasDerivAt_id' t).sub_const 1).log hne
    simpa [one_div] using hd
  have hint : IntervalIntegrable (fun t : ℝ => (t - 1)⁻¹) MeasureTheory.volume (2 : ℝ) s := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hs2]
    exact (continuousOn_id.sub continuousOn_const).inv₀ fun t ht => by
      show t - 1 ≠ 0; linarith [ht.1]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one, sub_zero] at hftc
  linarith

/-! ### All-levels Mertens condition for `P_sift` -/

lemma exists_mertens_u0_for_P_sift {ε : ℝ} (hε : 0 < ε) :
    ∃ u₀ : ℝ, Real.exp 10.1 ≤ u₀ ∧
      ∀ (X W' q1 : ℕ), (∀ p : ℕ, p.Prime → (p : ℝ) < u₀ → p ∣ W') →
        BuchstabSwitching.AllLevelsMertensCond ChenCore.chenG (P_sift X W' q1) (1 + ε) := by
  set δ : ℝ := Real.log (1 + ε)
  have hδ : 0 < δ := Real.log_pos (by linarith)
  set C' : ℝ := ChenMertens.mertensC + 1
  have hC' : 0 < C' := by linarith [ChenMertens.mertensC_pos]
  set u₀ : ℝ := max (Real.exp 10.1) (max (4.0004 / δ) (Real.exp (4 * C' / δ)))
  have hu_exp : Real.exp 10.1 ≤ u₀ := le_max_left _ _
  have hu_div : 4.0004 / δ ≤ u₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hu_log_exp : Real.exp (4 * C' / δ) ≤ u₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hu_pos : 0 < u₀ := lt_of_lt_of_le (Real.exp_pos 10.1) hu_exp
  have hu_gt2 : 2 < u₀ := by
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : Real.exp 1 ≤ Real.exp 10.1 := Real.exp_le_exp.mpr (by norm_num)
    linarith
  have hlog_u₀_ge : 4 * C' / δ ≤ Real.log u₀ :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hu_log_exp)
  have hlog_u₀_pos : 0 < Real.log u₀ := Real.log_pos (by linarith)
  set E_bd : ℝ := C' / Real.log u₀
  have hE_bd_nn : 0 ≤ E_bd := div_nonneg hC'.le hlog_u₀_pos.le
  have h2u_le : 2.0002 / u₀ ≤ δ / 2 := by
    rw [div_le_iff₀ hu_pos]
    have h1 : (4.0004 / δ) * (δ / 2) = 2.0002 := by field_simp [hδ.ne']; ring
    nlinarith
  have hE_le : E_bd ≤ δ / 4 := by
    dsimp only [E_bd]; rw [div_le_iff₀ hlog_u₀_pos]
    have h1 : (4 * C' / δ) * (δ / 4) = C' := by field_simp [hδ.ne']
    nlinarith
  have hK_le : Real.exp (2.0002 / u₀ + E_bd + E_bd) ≤ 1 + ε :=
    (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log (by linarith))
  have hK_ge1 : 1 ≤ Real.exp (2.0002 / u₀ + E_bd + E_bd) := Real.one_le_exp (by positivity)
  refine ⟨u₀, hu_exp, fun X W' q1 hW_u0 => ?_⟩
  set P' := P_sift X W' q1
  have hP'_prop : ∀ p ∈ P', p.Prime ∧ u₀ ≤ (p : ℝ) ∧ ¬ p ∣ W' := fun p hp => by
    rcases Finset.mem_filter.mp hp with ⟨_, hpp, hndvd, _⟩
    refine ⟨hpp, ?_, hndvd⟩
    by_contra hlt; push Not at hlt
    exact hndvd (hW_u0 p hpp hlt)
  have hE_mono : ∀ x : ℝ, u₀ ≤ x → C' / Real.log x ≤ E_bd := fun x hx =>
    div_le_div_of_nonneg_left hC'.le hlog_u₀_pos (Real.log_le_log hu_pos hx)
  have hfrom_raw := BuchstabSwitching.allLevelsMertensCondFrom_of_large_u
    ChenMertens.chen_mertensSumBounds hu_exp hE_mono hE_mono hK_ge1 (N := W') P' hP'_prop
  have hg_raw_le : ∀ p ∈ P', (1 : ℝ) / ((p : ℝ) - 1) ≤ 1 := fun p hp => by
    have hp2 : (2 : ℝ) < (p : ℝ) := lt_of_lt_of_le hu_gt2 (hP'_prop p hp).2.1
    rw [div_le_one (by linarith)]; linarith
  have hfrom_eps := hfrom_raw.mono_K hg_raw_le hK_le
  have hfrom_chenG : BuchstabSwitching.AllLevelsMertensCondFrom ChenCore.chenG P' u₀ (1 + ε) := by
    intro w z₁ hw huw hwz
    have hVeq : ∀ x : ℝ,
        BuchstabSwitching.sieveV ChenCore.chenG (P'.filter (fun p : ℕ => (p : ℝ) < x)) =
        BuchstabSwitching.sieveV (fun p : ℕ => 1 / ((p : ℝ) - 1))
          (P'.filter (fun p : ℕ => (p : ℝ) < x)) := fun x =>
      Finset.prod_congr rfl fun p hp => by
        have hp2 : 2 < p := by
          have : (2 : ℝ) < (p : ℝ) := lt_of_lt_of_le hu_gt2 (hP'_prop p (Finset.filter_subset _ P' hp)).2.1
          exact_mod_cast this
        simp [ChenCore.chenG, hp2]
    rw [hVeq w, hVeq z₁]
    exact hfrom_eps hw huw hwz
  refine BjsBridge.allLevelsMertensCond_of_from_and_ge ?_ (fun p hp => (hP'_prop p hp).2.1) (by linarith) hfrom_chenG
  intro p hp
  have hp2 : 2 < p := by
    have : (2 : ℝ) < (p : ℝ) := lt_of_lt_of_le hu_gt2 (hP'_prop p hp).2.1
    exact_mod_cast this
  have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
  simp only [ChenCore.chenG, hp2, ↓reduceIte]
  rw [div_le_one (by linarith)]; linarith

/-! ### Euler product lower bound for `P_sift` -/

lemma eulerProd_P_sift_lower :
    ∃ X_V : ℕ, 100 ≤ X_V ∧ ∀ (X W' D q1 : ℕ), X_V ≤ X → 1 ≤ W' → 20000 ≤ D →
      (W' : ℝ) < (X : ℝ) ^ ((11 : ℝ) / 50) →
      (∀ p : ℕ, p.Prime → p ≤ D → p ∣ W') →
      (1 - 1 / (1000 : ℝ)) * ((W' : ℝ) / (W'.totient : ℝ)) *
          (Real.exp (-Real.eulerMascheroniConstant) / ((11 / 50 : ℝ) * Real.log (X : ℝ))) ≤
        BuchstabSwitching.eulerProd ChenCore.chenG (P_sift X W' q1) := by
  have hlim := ChenMertens.mertens_third_asymptotic
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨Z0, hZ0⟩ := hlim (Real.exp (-Real.eulerMascheroniConstant) / 2000) (by positivity)
  set Z1 : ℝ := max 2 Z0
  set X_V : ℕ := max 100 (Nat.ceil (Z1 ^ ((50 : ℝ) / 11)))
  refine ⟨X_V, le_max_left _ _, fun X W' D q1 hX hW1 hD hWlt hWlo => ?_⟩
  have hX100 : 100 ≤ X := (le_max_left _ _).trans hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  set z : ℝ := (X : ℝ) ^ ((11 : ℝ) / 50)
  have hz_ge_Z1 : Z1 ≤ z := by
    have h1 : Z1 ^ ((50 : ℝ) / 11) ≤ (X : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hX)
    have hZ1_nn : 0 ≤ Z1 := le_trans (by norm_num) (le_max_left 2 Z0)
    calc Z1 = (Z1 ^ ((50 : ℝ) / 11)) ^ ((11 : ℝ) / 50) := by
          rw [← Real.rpow_mul hZ1_nn]; norm_num
      _ ≤ z := Real.rpow_le_rpow (Real.rpow_nonneg hZ1_nn _) h1 (by norm_num)
  have hz_ge2 : 2 ≤ z := (le_max_left 2 Z0).trans hz_ge_Z1
  have hlogz : Real.log z = (11 / 50 : ℝ) * Real.log (X : ℝ) := Real.log_rpow hXpos _
  have hlogz_pos : 0 < Real.log z := by rw [hlogz]; positivity
  set Pall : Finset ℕ := (Finset.range (Nat.ceil z)).filter Nat.Prime
  have hmert : (1 - 1 / (2000 : ℝ)) * Real.exp (-Real.eulerMascheroniConstant) ≤
      Real.log z * ∏ p ∈ Pall, (1 - 1 / (p : ℝ)) := by
    have hd := hZ0 z ((le_max_right 2 Z0).trans hz_ge_Z1)
    rw [Real.dist_eq, abs_lt] at hd
    linarith [hd.1]
  -- Split `eulerProd chenG (P_sift) = (∏ (1 - 1/(p-1)^2)) * (∏ (1 - 1/p))`
  set P' := P_sift X W' q1
  have hP'_gtD : ∀ p ∈ P', D < p := fun p hp => by
    rcases Finset.mem_filter.mp hp with ⟨_, hpp, hndvd, _⟩
    by_contra hle; push Not at hle; exact hndvd (hWlo p hpp hle)
  have hsplit : BuchstabSwitching.eulerProd ChenCore.chenG P' =
      (∏ p ∈ P', (1 - 1 / ((p : ℝ) - 1) ^ 2)) * (∏ p ∈ P', (1 - 1 / (p : ℝ))) := by
    unfold BuchstabSwitching.eulerProd
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpD := hP'_gtD p hp
    have hp2 : 2 < p := by omega
    have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    simp only [ChenCore.chenG, hp2, ↓reduceIte]
    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]; ring
  -- Factor 1: `∏_{p ∈ P'} (1 - 1/(p-1)^2) ≥ 1 - 1/10000`
  have hfac1 : (1 - 1 / (10000 : ℝ)) ≤ ∏ p ∈ P', (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
    have h1 := one_sub_sum_le_prod_one_sub P' (fun p => 1 / ((p : ℝ) - 1) ^ 2) fun p hp => by
      have hpD : (20000 : ℝ) < (p : ℝ) := by exact_mod_cast lt_of_le_of_lt hD (hP'_gtD p hp)
      exact ⟨by positivity, by rw [div_le_one (sq_pos_of_pos (by linarith : (0 : ℝ) < (p : ℝ) - 1))]; nlinarith⟩
    have hsub_img : P'.image (fun p => p - 1) ⊆ Finset.Icc D (Nat.ceil z) := by
      intro m hm; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
      have hpD := hP'_gtD p hp
      have hpz : p < Nat.ceil z := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hinj : Set.InjOn (fun p : ℕ => p - 1) (P' : Set ℕ) := by
      intro p1 hp1 p2 hp2 heq
      have h1 := hP'_gtD p1 (Finset.mem_coe.mp hp1)
      have h2 := hP'_gtD p2 (Finset.mem_coe.mp hp2)
      dsimp only at heq; omega
    have hsum_le : (∑ p ∈ P', (1 : ℝ) / ((p : ℝ) - 1) ^ 2) ≤ 1 / ((D : ℝ) - 1) := by
      have hrew : (∑ p ∈ P', (1 : ℝ) / ((p : ℝ) - 1) ^ 2) =
          ∑ m ∈ P'.image (fun p : ℕ => p - 1), (1 : ℝ) / (m : ℝ) ^ 2 := by
        rw [Finset.sum_image (f := fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ 2) hinj]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hp1 : 1 ≤ p := by have := hP'_gtD p hp; omega
        rw [Nat.cast_sub hp1, Nat.cast_one]
      rw [hrew]
      have hle_Icc := Finset.sum_le_sum_of_subset_of_nonneg hsub_img
        (f := fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ 2) fun _ _ _ => by positivity
      refine hle_Icc.trans ?_
      by_cases hDc : D ≤ Nat.ceil z
      · have hpt : ∀ m ∈ Finset.Icc D (Nat.ceil z), (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) := fun m hm => by
          have hmR : (20000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hD.trans (Finset.mem_Icc.mp hm).1
          rw [show 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) = 1 / ((m : ℝ) * ((m : ℝ) - 1)) by
            field_simp [show (m : ℝ) ≠ 0 by linarith, show (m : ℝ) - 1 ≠ 0 by linarith]; ring]
          exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
        have htele : ∀ k : ℕ, D ≤ k →
            (∑ m ∈ Finset.Icc D k, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ))) = 1 / ((D : ℝ) - 1) - 1 / (k : ℝ) := fun k hk => by
          induction k, hk using Nat.le_induction with
          | base => simp
          | succ n hn ih =>
            rw [show Finset.Icc D (n + 1) = insert (n + 1) (Finset.Icc D n) by ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
                Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
            push_cast; ring
        have hsum_t := (Finset.sum_le_sum hpt).trans_eq (htele (Nat.ceil z) hDc)
        have : (0 : ℝ) ≤ 1 / ((Nat.ceil z : ℕ) : ℝ) := by positivity
        linarith
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
        have hDR : (20000 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
        exact div_nonneg zero_le_one (by linarith)
    have hDinv : 1 / ((D : ℝ) - 1) ≤ 1 / (10000 : ℝ) := by
      have hDR : (20000 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  -- Factor 2: `∏_{p ∈ P'} (1 - 1/p) ≥ (W' / φ(W')) * ∏_{p ∈ Pall} (1 - 1/p)`
  have hfac2 : ((W' : ℝ) / (W'.totient : ℝ)) * (∏ p ∈ Pall, (1 - 1 / (p : ℝ))) ≤
      ∏ p ∈ P', (1 - 1 / (p : ℝ)) := by
    have hP'_sub : P' ⊆ Pall := fun p hp => by
      rcases Finset.mem_filter.mp hp with ⟨hr, hpp, _, _⟩
      exact Finset.mem_filter.mpr ⟨hr, hpp⟩
    have hunion : P' ∪ (Pall \ P') = Pall := Finset.union_sdiff_of_subset hP'_sub
    have hprod_all : (∏ p ∈ Pall, (1 - 1 / (p : ℝ))) =
        (∏ p ∈ P', (1 - 1 / (p : ℝ))) * (∏ p ∈ Pall \ P', (1 - 1 / (p : ℝ))) := by
      conv_lhs => rw [← hunion]
      exact Finset.prod_union Finset.disjoint_sdiff
    have hWpf_sub : W'.primeFactors ⊆ Pall \ P' := fun p hp => by
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpW := Nat.dvd_of_mem_primeFactors hp
      have hp_lt : (p : ℝ) < z := lt_of_le_of_lt (by exact_mod_cast Nat.le_of_dvd hW1 hpW) hWlt
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr hp_lt), hpp⟩, ?_⟩
      intro hmem; exact (Finset.mem_filter.mp hmem).2.2.1 hpW
    have hB_pos : 0 < ∏ p ∈ Pall \ P', (1 - 1 / (p : ℝ)) := Finset.prod_pos fun p hp => by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.two_le
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    have hB_le : (∏ p ∈ Pall \ P', (1 - 1 / (p : ℝ))) ≤ (W'.totient : ℝ) / (W' : ℝ) := by
      have hsub_le : (∏ p ∈ Pall \ P', (1 - 1 / (p : ℝ))) ≤ ∏ p ∈ W'.primeFactors, (1 - 1 / (p : ℝ)) := by
        conv_lhs => rw [← Finset.union_sdiff_of_subset hWpf_sub]
        rw [Finset.prod_union Finset.disjoint_sdiff]
        have hrest_le : (∏ p ∈ (Pall \ P') \ W'.primeFactors, (1 - 1 / (p : ℝ))) ≤ 1 := by
          calc (∏ p ∈ (Pall \ P') \ W'.primeFactors, (1 - 1 / (p : ℝ)))
              ≤ ∏ _p ∈ (Pall \ P') \ W'.primeFactors, (1 : ℝ) :=
                TZPS.prod_le_prod_nonneg (fun p hp => by
                  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
                    exact_mod_cast (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1).2.two_le
                  have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
                  linarith) (fun p _ => by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity])
            _ = 1 := Finset.prod_const_one
        exact mul_le_of_le_one_right (Finset.prod_nonneg fun p hp => by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
          linarith) hrest_le
      have htot_prod : (∏ p ∈ W'.primeFactors, (1 - 1 / (p : ℝ))) = (W'.totient : ℝ) / (W' : ℝ) := by
        have htot_q := Nat.totient_eq_mul_prod_factors W'
        have htot_r : (W'.totient : ℝ) = (W' : ℝ) * ∏ p ∈ W'.primeFactors, (1 - (p : ℝ)⁻¹) := by
          have hq := congrArg (Rat.cast (K := ℝ)) htot_q
          push_cast at hq; exact hq
        rw [htot_r, mul_div_cancel_left₀ _ (by exact_mod_cast (show W' ≠ 0 by omega))]
        exact Finset.prod_congr rfl fun p _ => by rw [one_div]
      exact hsub_le.trans_eq htot_prod
    have hP'_nn : 0 ≤ ∏ p ∈ P', (1 - 1 / (p : ℝ)) := Finset.prod_nonneg fun p hp => by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.1.two_le
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    have hphi_pos : (0 : ℝ) < (W'.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW1
    have hW_pos : (0 : ℝ) < (W' : ℝ) := by exact_mod_cast hW1
    have hmul : (∏ p ∈ Pall, (1 - 1 / (p : ℝ))) ≤ (∏ p ∈ P', (1 - 1 / (p : ℝ))) * ((W'.totient : ℝ) / (W' : ℝ)) := by
      rw [hprod_all]; exact mul_le_mul_of_nonneg_left hB_le hP'_nn
    have hdiv := (div_le_iff₀ (div_pos hphi_pos hW_pos)).mpr hmul
    refine le_trans ?_ hdiv
    exact le_of_eq (by field_simp [hphi_pos.ne', hW_pos.ne'])
  have hfac2_lb : (1 - 1 / (2000 : ℝ)) * ((W' : ℝ) / (W'.totient : ℝ)) *
      (Real.exp (-Real.eulerMascheroniConstant) / ((11 / 50 : ℝ) * Real.log (X : ℝ))) ≤
      ∏ p ∈ P', (1 - 1 / (p : ℝ)) := by
    have hPall_lb : (1 - 1 / (2000 : ℝ)) * (Real.exp (-Real.eulerMascheroniConstant) / ((11 / 50 : ℝ) * Real.log (X : ℝ))) ≤
        ∏ p ∈ Pall, (1 - 1 / (p : ℝ)) := by
      rw [← hlogz, mul_div_assoc', div_le_iff₀ hlogz_pos, mul_comm _ (Real.log z)]; exact hmert
    have hm := mul_le_mul_of_nonneg_left hPall_lb (by positivity : 0 ≤ (W' : ℝ) / (W'.totient : ℝ))
    have hre : (1 - 1 / (2000 : ℝ)) * ((W' : ℝ) / (W'.totient : ℝ)) *
        (Real.exp (-Real.eulerMascheroniConstant) / ((11 / 50 : ℝ) * Real.log (X : ℝ))) ≤
        ((W' : ℝ) / (W'.totient : ℝ)) * ∏ p ∈ Pall, (1 - 1 / (p : ℝ)) := by
      linarith only [hm, show (W' : ℝ) / (W'.totient : ℝ) * ((1 - 1 / (2000 : ℝ)) *
        (Real.exp (-Real.eulerMascheroniConstant) / ((11 / 50 : ℝ) * Real.log (X : ℝ)))) =
        (1 - 1 / (2000 : ℝ)) * ((W' : ℝ) / (W'.totient : ℝ)) *
          (Real.exp (-Real.eulerMascheroniConstant) / ((11 / 50 : ℝ) * Real.log (X : ℝ))) by ring]
    exact hre.trans hfac2
  rw [hsplit]
  have hprod := mul_le_mul hfac1 hfac2_lb (by positivity) (by positivity)
  have hcoef : (1 - 1 / (1000 : ℝ)) ≤ (1 - 1 / (10000 : ℝ)) * (1 - 1 / (2000 : ℝ)) := by norm_num
  have hscale_nn : 0 ≤ ((W' : ℝ) / (W'.totient : ℝ)) *
      (Real.exp (-Real.eulerMascheroniConstant) / ((11 / 50 : ℝ) * Real.log (X : ℝ))) := by positivity
  have hm := mul_le_mul_of_nonneg_right hcoef hscale_nn
  linarith only [hprod, hm,
    show (1 - 1 / (10000 : ℝ)) * ((1 - 1 / (2000 : ℝ)) * ((W' : ℝ) / (W'.totient : ℝ)) *
      (Real.exp (-Real.eulerMascheroniConstant) / ((11 / 50 : ℝ) * Real.log (X : ℝ)))) =
      (1 - 1 / (10000 : ℝ)) * (1 - 1 / (2000 : ℝ)) * (((W' : ℝ) / (W'.totient : ℝ)) *
      (Real.exp (-Real.eulerMascheroniConstant) / ((11 / 50 : ℝ) * Real.log (X : ℝ)))) by ring,
    show (1 - 1 / (1000 : ℝ)) * ((W' : ℝ) / (W'.totient : ℝ)) *
      (Real.exp (-Real.eulerMascheroniConstant) / ((11 / 50 : ℝ) * Real.log (X : ℝ))) =
      (1 - 1 / (1000 : ℝ)) * (((W' : ℝ) / (W'.totient : ℝ)) *
      (Real.exp (-Real.eulerMascheroniConstant) / ((11 / 50 : ℝ) * Real.log (X : ℝ)))) by ring]

/-! ### Reciprocal sum over `Q1Set` -/

lemma sum_inv_totient_Q1Set_ge :
    ∃ X_Q1 : ℕ, 100 ≤ X_Q1 ∧ ∀ (X W' : ℕ), X_Q1 ≤ X → 1 ≤ W' →
      (W' : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100) →
      (117 / 1000 : ℝ) ≤ ∑ q1 ∈ Q1Set X W', (1 : ℝ) / (q1.totient : ℝ) := by
  have hlog98 : (1175 / 10000 : ℝ) < Real.log ((9 : ℝ) / 8) :=
    log_gt_of_pow32_lt (by norm_num) (by norm_num) (by norm_num)
  set C := ChenMertens.mertensC
  have hC_pos : 0 < C := ChenMertens.mertensC_pos
  set L0 : ℝ := max 100 (10 ^ 5 * C)
  set X_Q1 : ℕ := max 100 (Nat.ceil (Real.exp L0))
  refine ⟨X_Q1, le_max_left _ _, fun X W' hX hW1 hWle => ?_⟩
  have hX100 : 100 ≤ X := (le_max_left _ _).trans hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogX_ge : L0 ≤ Real.log (X : ℝ) :=
    (Real.log_exp L0).symm.trans_le (Real.log_le_log (Real.exp_pos _)
      ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hX)))
  have hlogX_100 : (100 : ℝ) ≤ Real.log (X : ℝ) := (le_max_left 100 _).trans hlogX_ge
  set z0 : ℝ := (X : ℝ) ^ ((1 : ℝ) / 25)
  set z1 : ℝ := (X : ℝ) ^ ((9 : ℝ) / 200)
  have hlogz0 : Real.log z0 = (1 / 25 : ℝ) * Real.log (X : ℝ) := Real.log_rpow hXpos _
  have hlogz1 : Real.log z1 = (9 / 200 : ℝ) * Real.log (X : ℝ) := Real.log_rpow hXpos _
  have hz0_ge2 : 2 ≤ z0 := by
    have h4 : (4 : ℝ) ≤ Real.log z0 := by rw [hlogz0]; linarith
    have he := Real.exp_le_exp.mpr h4
    rw [Real.exp_log (Real.rpow_pos_of_pos hXpos _)] at he
    have h2 : (2 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    linarith
  have hz0_le_z1 : z0 ≤ z1 := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ X by omega)) (by norm_num)
  have hz1_ge2 : 2 ≤ z1 := hz0_ge2.trans hz0_le_z1
  have hm0 := ChenMertens.mertens_reciprocal_sum_explicit hz0_ge2
  have hm1 := ChenMertens.mertens_reciprocal_sum_explicit hz1_ge2
  have hlog_ratio : Real.log (Real.log z1) - Real.log (Real.log z0) = Real.log ((9 : ℝ) / 8) := by
    rw [← Real.log_div (by rw [hlogz1]; linarith) (by rw [hlogz0]; linarith), hlogz1, hlogz0]
    congr 1; field_simp [show Real.log (X : ℝ) ≠ 0 by linarith]; norm_num
  have herr0 : C / Real.log z0 ≤ 1 / (4000 : ℝ) := by
    rw [hlogz0, div_le_iff₀ (by linarith)]
    have hC_le : 10 ^ 5 * C ≤ Real.log (X : ℝ) := (le_max_right 100 _).trans hlogX_ge
    linarith
  have herr1 : C / Real.log z1 ≤ 1 / (4000 : ℝ) := by
    rw [hlogz1, div_le_iff₀ (by linarith)]
    have hC_le : 10 ^ 5 * C ≤ Real.log (X : ℝ) := (le_max_right 100 _).trans hlogX_ge
    linarith
  have hdiff_ge : (117 / 1000 : ℝ) ≤ ChenMertens.primeRecipSum z1 - ChenMertens.primeRecipSum z0 := by
    rw [abs_le] at hm0 hm1
    linarith
  have hdiff_eq : ChenMertens.primeRecipSum z1 - ChenMertens.primeRecipSum z0 =
      ∑ q1 ∈ Q1Set X W', (1 : ℝ) / (q1 : ℝ) := by
    unfold ChenMertens.primeRecipSum
    have hsub : (Finset.range (Nat.floor z0 + 1)).filter Nat.Prime ⊆ (Finset.range (Nat.floor z1 + 1)).filter Nat.Prime :=
      Finset.filter_subset_filter _ (Finset.range_mono (Nat.add_le_add_right (Nat.floor_mono hz0_le_z1) 1))
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext q1; simp only [Q1Set, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    have hWlt_z0 : (W' : ℝ) < z0 :=
      lt_of_le_of_lt hWle (Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (show 1 < X by omega)) (by norm_num))
    constructor
    · rintro ⟨⟨h1, hp⟩, hnot⟩
      have hgt : Nat.floor z0 < q1 := by
        by_contra hle; push Not at hle; exact hnot ⟨by omega, hp⟩
      have hq1_gt : z0 < (q1 : ℝ) := (Nat.floor_lt (by linarith)).mp hgt
      have hndvd : ¬ q1 ∣ W' := fun hd => by
        have : (q1 : ℝ) ≤ (W' : ℝ) := by exact_mod_cast Nat.le_of_dvd hW1 hd
        linarith
      exact ⟨⟨hp.one_le, by dsimp only [z1] at h1; omega⟩, hp, hq1_gt, hndvd⟩
    · rintro ⟨⟨_, hle⟩, hp, hq1_gt, _⟩
      refine ⟨⟨by dsimp only [z1]; omega, hp⟩, fun ⟨h0, _⟩ => ?_⟩
      have : (q1 : ℝ) ≤ z0 := (Nat.le_floor_iff (by linarith)).mp (by omega)
      linarith
  have htot_ge : (∑ q1 ∈ Q1Set X W', (1 : ℝ) / (q1 : ℝ)) ≤ ∑ q1 ∈ Q1Set X W', (1 : ℝ) / (q1.totient : ℝ) :=
    Finset.sum_le_sum fun q1 hq1 => by
      have hpp := (Finset.mem_filter.mp hq1).2.1
      exact one_div_le_one_div_of_le (by exact_mod_cast Nat.totient_pos.mpr hpp.pos) (by exact_mod_cast Nat.totient_le q1)
  linarith

/-! ### Main lower bound on `T_pos_Lambda` -/

set_option maxHeartbeats 1200000 in
lemma T_pos_Lambda_lower_bound :
    ∃ (X_pos0 : ℕ) (u0_pos : ℝ), 10 ^ 6 ≤ X_pos0 ∧ Real.exp 10.1 ≤ u0_pos ∧
    ∀ {K R zStar Wbad W' D X v0 : ℕ} {h : Fin K → ℕ} {i j : Fin K},
      i ≠ j → 1 ≤ Wbad → 1 ≤ R → X_pos0 ≤ X → h i ≤ X → h j ≤ X →
      1 ≤ W' → 2 ∣ W' → W' ∣ Wz zStar Wbad → 20000 ≤ D →
      (W' : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 100) →
      (∀ p : ℕ, p.Prime → p ≤ D → p ∣ W') →
      (∀ p : ℕ, p.Prime → (p : ℝ) < u0_pos → p ∣ W') →
      Real.log (X : ℝ) / ((D : ℝ) * Real.log (D : ℝ)) ≤ 1 / 2 →
      10 ^ 10 * (K * K + 1) ≤ zStar →
      (10 ^ 9 : ℝ) * Real.log (R : ℝ) ≤ (zStar : ℝ) →
      100 * (K + 1) * (Nat.log 2 X + 1) ≤ zStar →
      Nat.Coprime (v0 + h i) W' →
      (∀ u v : Fin K, u ≠ v → ∀ p : ℕ, p.Prime → p ∣ Int.natAbs ((h u : ℤ) - (h v : ℤ)) → p ∣ W') →
      ∀ {C_grh : ℝ}, 0 < C_grh →
      (∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
        |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
          (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
          C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2) →
      ∀ (y : (Fin K → ℕ) → ℝ),
      (∀ r, r ∉ TZPS.TupleBox K R (Wz zStar Wbad) → y r = 0) →
      (∀ r, 0 ≤ y r) →
      (∀ r c : Fin K → ℕ, (∀ ℓ, 1 ≤ c ℓ) → y (fun ℓ => r ℓ * c ℓ) ≤ y r) →
      0 ≤ Q2Gen R (Wz zStar Wbad) ({i, j} : Finset (Fin K)) 1 (TZPS.lambdaOfY K R (Wz zStar Wbad) y) →
      ∀ {B : ℝ}, 0 ≤ B →
      (∀ d ∈ TZPS.TupleBox K R (Wz zStar Wbad), |TZPS.lambdaOfY K R (Wz zStar Wbad) y d| ≤ B) →
      (33 / 1000 : ℝ) * ((W' : ℝ) / (W'.totient : ℝ)) *
          ((X : ℝ) / ((W'.totient : ℝ) * Real.log (X : ℝ))) *
          Q2Gen R (Wz zStar Wbad) ({i, j} : Finset (Fin K)) 1 (TZPS.lambdaOfY K R (Wz zStar Wbad) y) -
        ((X : ℝ) / (W'.totient : ℝ)) *
          (4096 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) ^ 2 / (zStar : ℝ)) *
          D2_pair R (Wz zStar Wbad) i j y -
        (Real.log (X : ℝ) + 1) * (X : ℝ) ^ ((1 : ℝ) / 2 - 2 / (10 ^ 7 : ℝ)) *
          ((TZPS.TupleBox K R (Wz zStar Wbad)).card : ℝ) ^ 2 * B ^ 2 *
          (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (X : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2) ≤
      ∑ q1 ∈ Q1Set X W',
        ∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧ q1 ∣ n + h j ∧
            ∀ p ∈ P_sift X W' q1, ¬ p ∣ (n + h j) / q1),
          ArithmeticFunction.vonMangoldt (n + h i) *
            wPair R (Wz zStar Wbad) h i j (TZPS.lambdaOfY K R (Wz zStar Wbad) y) n := by
  set ε : ℝ := min (1 / 74) ((1 / 10000 : ℝ) / (SieveDirect.bjsLyapBound + 1))
  have hε0 : 0 < ε := lt_min (by norm_num) (by have := SieveDirect.bjsLyapBound_nonneg; positivity)
  have hε74 : ε ≤ 1 / 74 := min_le_left _ _
  have hε_lyap : ε * SieveDirect.bjsLyapBound ≤ 1 / (10000 : ℝ) := by
    have hb := SieveDirect.bjsLyapBound_nonneg
    have h1 := mul_le_mul_of_nonneg_right (min_le_right _ _ : ε ≤ (1 / 10000 : ℝ) / (SieveDirect.bjsLyapBound + 1)) hb
    have h2 : (1 / 10000 : ℝ) / (SieveDirect.bjsLyapBound + 1) * SieveDirect.bjsLyapBound ≤ 1 / (10000 : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
    exact h1.trans h2
  obtain ⟨u0_pos, hu0_exp, hMert⟩ := exists_mertens_u0_for_P_sift hε0
  obtain ⟨X_V, _, hV_lb⟩ := eulerProd_P_sift_lower
  obtain ⟨X_Q1, _, hQ1_lb⟩ := sum_inv_totient_Q1Set_ge
  refine ⟨max (10 ^ 6) (max X_V X_Q1), u0_pos, le_max_left _ _, hu0_exp, ?_⟩
  intro K R zStar Wbad W' D X v0 h i j hij hWb hR hX hhi hhj hW1 hW2 hW'_dvd hD hWle hWlo hWu0 hlog_sm hz hzR hPqX hv0_cop hdiff
    C_grh hC_grh hgrh y hy_supp hy_nn hy_dec hQpair_nn B hB_nn hB
  set W := Wz zStar Wbad
  set lam := TZPS.lambdaOfY K R W y
  set Qpair := Q2Gen R W ({i, j} : Finset (Fin K)) 1 lam
  have hX6 : 10 ^ 6 ≤ X := (le_max_left _ _).trans hX
  have hXV : X_V ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hXQ1 : X_Q1 ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hX
  have hX3 : 3 ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hXgt1 : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos hXgt1
  set z : ℝ := (X : ℝ) ^ ((11 : ℝ) / 50)
  have hz1 : 1 < z := Real.one_lt_rpow hXgt1 (by norm_num)
  have hlogz : Real.log z = (11 / 50 : ℝ) * Real.log (X : ℝ) := Real.log_rpow hXpos _
  have hWlt_z : (W' : ℝ) < z :=
    lt_of_le_of_lt hWle (Real.rpow_lt_rpow_of_exponent_lt hXgt1 (by norm_num))
  set ErrP := 1024 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) / (zStar : ℝ) * D2_pair R W i j y
  set ErrG := ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
    (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (X : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2)
  have hD2_nn : 0 ≤ D2_pair R W i j y := by
    rw [← D2Gen_pair hij]; exact Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  have hErrP_nn : 0 ≤ ErrP := by dsimp only [ErrP]; positivity
  have hErrG_nn : 0 ≤ ErrG := by dsimp only [ErrG]; positivity
  -- Constant lower bound for `log (9099 / 4400 - 1)`
  have hlog_s_lo : (655 / 10000 : ℝ) < Real.log ((4699 : ℝ) / 4400) :=
    log_gt_of_pow32_lt (by norm_num) (by norm_num) (by norm_num)
  -- Per-`q1` lower bound via `SieveDirect.lower_explicit_with_X` with `Q = ∅`
  have hper_q1 : ∀ q1 ∈ Q1Set X W',
      (283 / 1000 : ℝ) * ((W' : ℝ) / (W'.totient : ℝ)) *
          ((X : ℝ) / ((W'.totient : ℝ) * Real.log (X : ℝ))) * Qpair * ((1 : ℝ) / (q1.totient : ℝ)) -
        ((X : ℝ) / (W'.totient : ℝ)) * ErrP * (2 * (Real.log (X : ℝ) + 1)) * ((1 : ℝ) / (q1.totient : ℝ)) -
        (X : ℝ) ^ ((1 : ℝ) / 2 - 2 / (10 ^ 7 : ℝ)) * ErrG * ((1 : ℝ) / (q1 : ℝ)) ≤
      ∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧ q1 ∣ n + h j ∧
          ∀ p ∈ P_sift X W' q1, ¬ p ∣ (n + h j) / q1),
        ArithmeticFunction.vonMangoldt (n + h i) * wPair R W h i j lam n := fun q1 hq1 => by
    obtain ⟨hq1_I, hq1_pr, hq1_lo, hq1_ndvd⟩ := Finset.mem_filter.mp hq1
    have hq1_hi : (q1 : ℝ) ≤ (X : ℝ) ^ ((9 : ℝ) / 200) :=
      (Nat.le_floor_iff (Real.rpow_nonneg hXpos.le _)).mp (Finset.mem_Icc.mp hq1_I).2
    have hq1_pos : (0 : ℝ) < (q1 : ℝ) := by exact_mod_cast hq1_pr.pos
    have hq1_copW' : Nat.Coprime q1 W' := hq1_pr.coprime_iff_not_dvd.mpr hq1_ndvd
    set P' := P_sift X W' q1
    set D' : ℝ := (X : ℝ) ^ ((1 : ℝ) / 2 - 2 / (10 ^ 7 : ℝ)) / (q1 : ℝ)
    have hD'_pos : 0 < D' := div_pos (Real.rpow_pos_of_pos hXpos _) hq1_pos
    have hlogq1_hi : Real.log (q1 : ℝ) ≤ (9 / 200 : ℝ) * Real.log (X : ℝ) := by
      have h1 := Real.log_le_log hq1_pos hq1_hi
      rwa [Real.log_rpow hXpos] at h1
    have hlogq1_lo : (1 / 25 : ℝ) * Real.log (X : ℝ) ≤ Real.log (q1 : ℝ) := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hXpos _) hq1_lo.le
      rwa [Real.log_rpow hXpos] at h1
    have hlogD' : Real.log D' = ((1 : ℝ) / 2 - 2 / (10 ^ 7 : ℝ)) * Real.log (X : ℝ) - Real.log (q1 : ℝ) := by
      dsimp only [D']; rw [Real.log_div (Real.rpow_pos_of_pos hXpos _).ne' hq1_pos.ne', Real.log_rpow hXpos]
    set s : ℝ := Real.log D' / Real.log z
    have hs_lo : (9099 : ℝ) / 4400 ≤ s := by
      dsimp only [s]; rw [hlogD', hlogz, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    have hs_hi : s ≤ 23 / 11 := by
      dsimp only [s]; rw [hlogD', hlogz, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hDz2 : z ^ 2 ≤ D' := by
      rw [← Real.log_le_log_iff (by positivity) hD'_pos, Real.log_pow]; push_cast
      have h2s : 2 ≤ s := by linarith
      have := (le_div_iff₀ (Real.log_pos hz1)).mp h2s
      linarith
    -- Build index set `I_q1` via bijection `n ↦ (n + h j) / q1`
    set Nset := (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧ q1 ∣ n + h j)
    let fdiv : ℕ → ℕ := fun n => (n + h j) / q1
    have hfdiv_inj : Set.InjOn fdiv (Nset : Set ℕ) := by
      intro n1 hn1 n2 hn2 heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hn1)).2.2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hn2)).2.2
      have hmul : q1 * fdiv n1 = q1 * fdiv n2 := congrArg (q1 * ·) heq
      dsimp only [fdiv] at hmul
      rw [Nat.mul_div_cancel' h1, Nat.mul_div_cancel' h2] at hmul
      omega
    set I_q1 : Finset ℕ := Nset.image fdiv
    let a_q1 : ℕ → ℝ := fun m =>
      ArithmeticFunction.vonMangoldt ((q1 * m - h j) + h i) * wPair R W h i j lam (q1 * m - h j)
    have ha_on_N : ∀ n ∈ Nset, a_q1 (fdiv n) = ArithmeticFunction.vonMangoldt (n + h i) * wPair R W h i j lam n := fun n hn => by
      have hd := (Finset.mem_filter.mp hn).2.2
      dsimp only [a_q1, fdiv]
      rw [Nat.mul_div_cancel' hd, Nat.add_sub_cancel]
    have ha_nn : ∀ m ∈ I_q1, 0 ≤ a_q1 m := fun m hm => by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
      rw [ha_on_N n hn]; exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (wPair_nonneg h i j lam n)
    set X_e : ℝ := ((X : ℝ) / ((W'.totient : ℝ) * (q1.totient : ℝ))) * Qpair
    have hX_e_nn : 0 ≤ X_e := by dsimp only [X_e]; positivity
    have hprime_P' : ∀ p ∈ (∅ : Finset ℕ) ∪ P', p.Prime := fun p hp => by
      simp only [Finset.empty_union] at hp; exact (Finset.mem_filter.mp hp).2.1
    have hP'_lt : ∀ p ∈ P', (p : ℝ) < z := fun p hp =>
      Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
    have hg : ∀ p ∈ P', 0 ≤ ChenCore.chenG p ∧ ChenCore.chenG p ≤ 1 := fun p hp => by
      have hpp := (Finset.mem_filter.mp hp).2.1
      have hnd := (Finset.mem_filter.mp hp).2.2.1
      have hpD : D < p := by by_contra hle; push Not at hle; exact hnd (hWlo p hpp hle)
      have hp2 : 2 < p := by omega
      have hp2R : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
      simp only [ChenCore.chenG, hp2, ↓reduceIte]
      exact ⟨one_div_nonneg.mpr (by linarith), by rw [div_le_one (by linarith)]; linarith⟩
    have hlb := SieveDirect.lower_explicit_with_X (I := I_q1) (Q := ∅) (P' := P') (Finset.disjoint_empty_left P')
      a_q1 ChenCore.chenG hX_e_nn hz1 hDz2 hε0 hε74 ha_nn hprime_P'
      (by simp [BuchstabSwitching.eulerProd]) hP'_lt hg (hMert X W' q1 hWu0)
    dsimp only at hlb
    simp only [Finset.empty_union] at hlb
    -- Identify `sieveCount I_q1 a_q1 P'` with the target `n`-sum
    have hsc_eq : BuchstabSwitching.sieveCount I_q1 a_q1 P' =
        ∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧ q1 ∣ n + h j ∧
            ∀ p ∈ P', ¬ p ∣ (n + h j) / q1),
          ArithmeticFunction.vonMangoldt (n + h i) * wPair R W h i j lam n := by
      unfold BuchstabSwitching.sieveCount
      have hfilt : I_q1.filter (fun m => ∀ p ∈ P', ¬ p ∣ m) =
          (Nset.filter (fun n => ∀ p ∈ P', ¬ p ∣ fdiv n)).image fdiv := by
        ext m; simp only [I_q1, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨n, hn, rfl⟩, hall⟩; exact ⟨n, ⟨hn, hall⟩, rfl⟩
        · rintro ⟨n, ⟨hn, hall⟩, rfl⟩; exact ⟨⟨n, hn, rfl⟩, hall⟩
      rw [hfilt, Finset.sum_image (hfdiv_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
      have hset_eq : Nset.filter (fun n => ∀ p ∈ P', ¬ p ∣ fdiv n) =
          (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧ q1 ∣ n + h j ∧ ∀ p ∈ P', ¬ p ∣ (n + h j) / q1) := by
        ext n; simp only [Nset, fdiv, Finset.mem_filter]; tauto
      rw [hset_eq]
      refine Finset.sum_congr rfl fun n hn => ha_on_N n (by
        rcases Finset.mem_filter.mp hn with ⟨hI, hW, hq, _⟩; exact Finset.mem_filter.mpr ⟨hI, hW, hq⟩)
    rw [hsc_eq] at hlb
    -- Bound the main term from below
    have hV_q1 := hV_lb X W' D q1 hXV hW1 hD hWlt_z hWlo
    have hbuch_eq : BuchstabSwitching.buchstabf BuchstabSwitching.cBuchstab s * Real.exp (-Real.eulerMascheroniConstant) =
        2 * Real.log (s - 1) / s := by
      rw [BjsBridge.buchstabf_cBuchstab_mul_exp_neg_gamma (by linarith : s ≠ 0),
          u_f_eq_log_sub_one (by linarith) (by linarith)]
    -- Bound `riRemX`
    have hrem_bd : SieveDirect.riRemX I_q1 a_q1 (BuchstabSwitching.gProd ChenCore.chenG) X_e ∅ P' (BuchstabSwitching.DMinus D') ≤
        ((X : ℝ) / (W'.totient : ℝ)) * ErrP * (2 * (Real.log (X : ℝ) + 1)) * ((1 : ℝ) / (q1.totient : ℝ)) +
        (X : ℝ) ^ ((1 : ℝ) / 2 - 2 / (10 ^ 7 : ℝ)) * ErrG * ((1 : ℝ) / (q1 : ℝ)) := by
      unfold SieveDirect.riRemX
      rw [Finset.powerset_empty, Finset.sum_singleton]
      simp only [Finset.empty_union]
      -- Each `T ∈ P'.powerset.filter (DMinus D')` maps injectively to `m = ∏ p ∈ T, p ∈ CoordSqf ⌊D'⌋₊ W'`
      set domT := P'.powerset.filter (BuchstabSwitching.DMinus D')
      have hterm_T : ∀ T ∈ domT,
          |BuchstabSwitching.sieveDivMass I_q1 a_q1 (∏ p ∈ T, p) -
            BuchstabSwitching.gProd ChenCore.chenG (∏ p ∈ T, p) * X_e| ≤
          ((X : ℝ) / ((W'.totient : ℝ) * (q1.totient : ℝ))) * ErrP * ((1 : ℝ) / ((∏ p ∈ T, p).totient : ℝ)) + ErrG := fun T hT => by
        have hT_sub : T ⊆ P' := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
        have hT_pr : ∀ p ∈ T, p.Prime := fun p hp => (Finset.mem_filter.mp (hT_sub hp)).2.1
        set m := ∏ p ∈ T, p
        have hm_pos : 1 ≤ m := Finset.prod_pos fun p hp => (hT_pr p hp).pos
        have hm_copW' : Nat.Coprime m W' :=
          Nat.Coprime.prod_left fun p hp => (hT_pr p hp).coprime_iff_not_dvd.mpr (Finset.mem_filter.mp (hT_sub hp)).2.2.1
        have hm_copq1 : Nat.Coprime m q1 :=
          Nat.Coprime.prod_left fun p hp => (Nat.coprime_primes (hT_pr p hp) hq1_pr).mpr (Finset.mem_filter.mp (hT_sub hp)).2.2.2
        have hqm_pos : 1 ≤ q1 * m := Nat.mul_pos hq1_pr.pos hm_pos
        have hqm_copW' : Nat.Coprime (q1 * m) W' := hq1_copW'.mul_left hm_copW'
        have hm_lt_D' : (m : ℝ) < D' := by
          have hb := BuchstabSwitching.riRemMinus_modulus_bounds (Finset.disjoint_empty_left P')
            hprime_P' (lt_of_lt_of_le hz1 (by nlinarith : z ≤ D')) (fun p hp => lt_of_lt_of_le (hP'_lt p hp) (by nlinarith : z ≤ D'))
            (Finset.mem_powerset.mpr (Finset.Subset.refl ∅)) hT
          simpa [m, Nat.cast_prod] using hb.2.2
        have hqm_le_X : q1 * m ≤ X := by
          have h1 : ((q1 * m : ℕ) : ℝ) < (X : ℝ) ^ ((1 : ℝ) / 2 - 2 / (10 ^ 7 : ℝ)) := by
            push_cast; have := (lt_div_iff₀ hq1_pos).mp hm_lt_D'; linarith
          have h2 : (X : ℝ) ^ ((1 : ℝ) / 2 - 2 / (10 ^ 7 : ℝ)) ≤ (X : ℝ) := by
            simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num : (1 : ℝ) / 2 - 2 / (10 ^ 7 : ℝ) ≤ 1)
          have h3 : ((q1 * m : ℕ) : ℝ) ≤ (X : ℝ) := le_of_lt (lt_of_lt_of_le h1 h2)
          exact_mod_cast h3
        -- Rewrite `sieveDivMass I_q1 a_q1 m` as the `n`-sum with `q1 * m ∣ n + h j`
        have hdm_eq : BuchstabSwitching.sieveDivMass I_q1 a_q1 m =
            ∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧ (q1 * m) ∣ n + h j),
              ArithmeticFunction.vonMangoldt (n + h i) * wPair R W h i j lam n := by
          unfold BuchstabSwitching.sieveDivMass
          have hfilt : I_q1.filter (fun k => m ∣ k) = (Nset.filter (fun n => m ∣ fdiv n)).image fdiv := by
            ext k; simp only [I_q1, Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨n, hn, rfl⟩, hmk⟩; exact ⟨n, ⟨hn, hmk⟩, rfl⟩
            · rintro ⟨n, ⟨hn, hmk⟩, rfl⟩; exact ⟨⟨n, hn, rfl⟩, hmk⟩
          rw [hfilt, Finset.sum_image (hfdiv_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
          have hset_eq : Nset.filter (fun n => m ∣ fdiv n) =
              (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧ (q1 * m) ∣ n + h j) := by
            ext n; simp only [Nset, fdiv, Finset.mem_filter]
            constructor
            · rintro ⟨⟨hI, hW, hqn⟩, hmd⟩
              refine ⟨hI, hW, ?_⟩
              obtain ⟨c, hc⟩ := hmd
              exact ⟨c, by rw [mul_assoc, ← hc, Nat.mul_div_cancel' hqn]⟩
            · rintro ⟨hI, hW, hqmn⟩
              have hqn : q1 ∣ n + h j := (dvd_mul_right q1 m).trans hqmn
              refine ⟨⟨hI, hW, hqn⟩, ?_⟩
              obtain ⟨c, hc⟩ := hqmn
              exact ⟨c, by apply mul_left_cancel₀ hq1_pr.ne_zero; rw [Nat.mul_div_cancel' hqn, hc, mul_assoc]⟩
          rw [hset_eq]
          refine Finset.sum_congr rfl fun n hn => ha_on_N n (by
            rcases Finset.mem_filter.mp hn with ⟨hI, hW, hqmn⟩
            exact Finset.mem_filter.mpr ⟨hI, hW, (dvd_mul_right q1 m).trans hqmn⟩)
        -- Rewrite `gProd chenG m * X_e`
        have hgprod_eq : BuchstabSwitching.gProd ChenCore.chenG m = 1 / (m.totient : ℝ) := by
          unfold BuchstabSwitching.gProd
          rw [SieveDirect.primeFactors_prod_of_prime_sd hT_pr]
          have htot_m : m.totient = ∏ p ∈ T, (p - 1) := by
            have hpw : (T : Set ℕ).Pairwise fun p q => Nat.Coprime p q := fun p hp q hq hne =>
              (Nat.coprime_primes (hT_pr p hp) (hT_pr q hq)).mpr hne
            dsimp only [m]
            rw [finset_totient_prod_of_pairwise_coprime T (fun p => p) hpw]
            exact Finset.prod_congr rfl fun p hp => Nat.totient_prime (hT_pr p hp)
          rw [htot_m, Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
          refine Finset.prod_congr rfl fun p hp => ?_
          have hpD : D < p := by
            by_contra hle; push Not at hle; exact (Finset.mem_filter.mp (hT_sub hp)).2.2.1 (hWlo p (hT_pr p hp) hle)
          have hp2 : 2 < p := by omega
          simp only [ChenCore.chenG, hp2, ↓reduceIte, one_div, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
        have hmain_eq : BuchstabSwitching.gProd ChenCore.chenG m * X_e =
            ((X : ℝ) / ((W'.totient : ℝ) * ((q1 * m).totient : ℝ))) * Qpair := by
          rw [hgprod_eq, Nat.totient_mul hm_copq1.symm, Nat.cast_mul]; dsimp only [X_e]; ring
        rw [hdm_eq, hmain_eq]
        have hgrh_qm := wij_sum_vonMangoldt_mod_approx hij hX3 hhi hW1 hW'_dvd hqm_pos hqm_copW' hv0_cop hdiff hC_grh hgrh lam hB_nn hB
        have hgrh_le : ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
              (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * ((q1 * m : ℕ) : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2) ≤
            ErrG := by
          dsimp only [ErrG]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hlog_le : Real.log (6 * (W' : ℝ) * ((q1 * m : ℕ) : ℝ) * (R : ℝ) ^ 2 * (X : ℝ)) ≤
              Real.log (6 * (W' : ℝ) * (X : ℝ) * (R : ℝ) ^ 2 * (X : ℝ)) := by
            refine Real.log_le_log (by positivity) ?_
            have h1 : ((q1 * m : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hqm_le_X
            have hfac : 0 ≤ 6 * (W' : ℝ) * ((R : ℝ) ^ 2 * (X : ℝ)) := by positivity
            nlinarith only [mul_le_mul_of_nonneg_right h1 hfac]
          have hlog_nn : 0 ≤ Real.log (6 * (W' : ℝ) * ((q1 * m : ℕ) : ℝ) * (R : ℝ) ^ 2 * (X : ℝ)) := by
            have h1W : (1 : ℝ) ≤ (W' : ℝ) := by exact_mod_cast hW1
            have h1q : (1 : ℝ) ≤ ((q1 * m : ℕ) : ℝ) := by exact_mod_cast hqm_pos
            have h1R : (1 : ℝ) ≤ (R : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hR)
            have hp1 := one_le_mul_of_one_le_of_one_le h1W h1q
            have hp2 := one_le_mul_of_one_le_of_one_le hp1 h1R
            exact Real.log_nonneg (by nlinarith)
          have hsq := pow_le_pow_left₀ hlog_nn hlog_le 2
          linarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * C_grh * Real.sqrt (3 * (X : ℝ)))]
        have hPq_le : ((q1 * m).primeFactors.filter (fun p => zStar < p)).card ≤ Nat.log 2 X + 1 := by
          have hsub := Finset.card_le_card (Finset.filter_subset (fun p => zStar < p) (q1 * m).primeFactors)
          have hpow : 2 ^ (q1 * m).primeFactors.card ≤ q1 * m := by
            calc 2 ^ (q1 * m).primeFactors.card = ∏ _p ∈ (q1 * m).primeFactors, 2 := by simp
              _ ≤ ∏ p ∈ (q1 * m).primeFactors, p := Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
              _ ≤ q1 * m := Nat.le_of_dvd hqm_pos (Nat.prod_primeFactors_dvd (q1 * m))
          have hlog2 := Nat.le_log_of_pow_le (by decide) (hpow.trans hqm_le_X)
          omega
        have hQdiff := Q2Gen_cop_diff_le hWb hR hz hzR hqm_pos
          ((Nat.mul_le_mul_left (100 * (K + 1)) hPq_le).trans hPqX) ({i, j} : Finset (Fin K)) y hy_supp hy_nn hy_dec
        rw [D2Gen_pair hij] at hQdiff
        have hQdiff_le : |Q2Gen R W ({i, j} : Finset (Fin K)) (q1 * m) lam - Qpair| ≤ ErrP := by
          refine hQdiff.trans ?_; dsimp only [ErrP]
          have hcle : (((q1 * m).primeFactors.filter (fun p => zStar < p)).card : ℝ) ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) := by exact_mod_cast hPq_le
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcle (by positivity)) (Nat.cast_nonneg zStar)) hD2_nn
        have htri := abs_sub_le
          (∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W' = v0 % W' ∧ (q1 * m) ∣ n + h j),
            ArithmeticFunction.vonMangoldt (n + h i) * wPair R W h i j lam n)
          (((X : ℝ) / ((W'.totient : ℝ) * ((q1 * m).totient : ℝ))) * Q2Gen R W ({i, j} : Finset (Fin K)) (q1 * m) lam)
          (((X : ℝ) / ((W'.totient : ℝ) * ((q1 * m).totient : ℝ))) * Qpair)
        have h2 : |((X : ℝ) / ((W'.totient : ℝ) * ((q1 * m).totient : ℝ))) * Q2Gen R W ({i, j} : Finset (Fin K)) (q1 * m) lam -
            ((X : ℝ) / ((W'.totient : ℝ) * ((q1 * m).totient : ℝ))) * Qpair| ≤
            ((X : ℝ) / ((W'.totient : ℝ) * (q1.totient : ℝ))) * ErrP * ((1 : ℝ) / (m.totient : ℝ)) := by
          rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
          have hm := mul_le_mul_of_nonneg_left hQdiff_le (by positivity : 0 ≤ (X : ℝ) / ((W'.totient : ℝ) * ((q1 * m).totient : ℝ)))
          refine hm.trans_eq ?_; rw [Nat.totient_mul hm_copq1.symm, Nat.cast_mul]; ring
        linarith
      -- Sum `hterm_T` over `T ∈ domT` via injective map `T ↦ ∏ p ∈ T, p` into `CoordSqf ⌊D'⌋₊ W'`
      have hsum_T := (Finset.sum_le_sum hterm_T).trans_eq (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul])
      have hinj_T : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) (domT : Set (Finset ℕ)) := by
        intro T1 hT1 T2 hT2 heq
        have h1 : ∀ p ∈ T1, p.Prime := fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hT1)).1 hp)).2.1
        have h2 : ∀ p ∈ T2, p.Prime := fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hT2)).1 hp)).2.1
        rw [← SieveDirect.primeFactors_prod_of_prime_sd h1, ← SieveDirect.primeFactors_prod_of_prime_sd h2]
        exact congrArg Nat.primeFactors heq
      have hsub_C : domT.image (fun T => ∏ p ∈ T, p) ⊆ TZPS.CoordSqf (Nat.floor D') W' := by
        intro m hm; obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hm
        have hT_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
        have hT_pr : ∀ p ∈ T, p.Prime := fun p hp => (Finset.mem_filter.mp (hT_sub hp)).2.1
        have hb := BuchstabSwitching.riRemMinus_modulus_bounds (Finset.disjoint_empty_left P')
          hprime_P' (lt_of_lt_of_le hz1 (by nlinarith : z ≤ D')) (fun p hp => lt_of_lt_of_le (hP'_lt p hp) (by nlinarith : z ≤ D'))
          (Finset.mem_powerset.mpr (Finset.Subset.refl ∅)) hT
        have hm_lt : ((∏ p ∈ T, p : ℕ) : ℝ) < D' := by simpa using hb.2.2
        have hm_sqf : Squarefree (∏ p ∈ T, p) := by
          have hpw : (T : Set ℕ).Pairwise fun p q => Nat.Coprime p q := fun p hp q hq hne =>
            (Nat.coprime_primes (hT_pr p hp) (hT_pr q hq)).mpr hne
          rw [← finset_lcm_eq_prod_of_pairwise_coprime T (fun p => p) hpw]
          exact squarefree_finset_lcm_M T (fun p => p) fun p hp => (hT_pr p hp).squarefree
        exact TZPS.mem_CoordSqf_iff.mpr ⟨Finset.prod_pos fun p hp => (hT_pr p hp).pos,
          Nat.le_floor hm_lt.le, hm_sqf,
          Nat.Coprime.prod_left fun p hp => (hT_pr p hp).coprime_iff_not_dvd.mpr (Finset.mem_filter.mp (hT_sub hp)).2.2.1⟩
      have hfl_le_X : Nat.floor D' ≤ X := by
        have hD'_le : D' ≤ (X : ℝ) := by
          dsimp only [D']
          have h1 : (X : ℝ) ^ ((1 : ℝ) / 2 - 2 / (10 ^ 7 : ℝ)) ≤ (X : ℝ) := by
            simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num : (1 : ℝ) / 2 - 2 / (10 ^ 7 : ℝ) ≤ 1)
          have hq1_ge1 : (1 : ℝ) ≤ (q1 : ℝ) := by exact_mod_cast hq1_pr.one_le
          exact (div_le_self (Real.rpow_nonneg hXpos.le _) hq1_ge1).trans h1
        exact Nat.floor_le_of_le (by exact_mod_cast hD'_le)
      have hsub_CX : domT.image (fun T => ∏ p ∈ T, p) ⊆ TZPS.CoordSqf X W' :=
        hsub_C.trans fun m hm => by
          obtain ⟨h1, h2, h3, h4⟩ := TZPS.mem_CoordSqf_iff.mp hm
          exact TZPS.mem_CoordSqf_iff.mpr ⟨h1, h2.trans hfl_le_X, h3, h4⟩
      have hsum_inv_le : (∑ T ∈ domT, (1 : ℝ) / ((∏ p ∈ T, p).totient : ℝ)) ≤ 2 * (Real.log (X : ℝ) + 1) := by
        rw [← Finset.sum_image (f := fun m : ℕ => (1 : ℝ) / (m.totient : ℝ)) hinj_T]
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_CX
          (f := fun m : ℕ => (1 : ℝ) / (m.totient : ℝ)) fun _ _ _ => by positivity
        have h2 : (∑ x ∈ TZPS.CoordSqf X W', (1 : ℝ) / (x.totient : ℝ)) ≤ 2 * (Real.log (X : ℝ) + 1) := by
          have hpt_x : ∀ x ∈ TZPS.CoordSqf X W', (1 : ℝ) / (x.totient : ℝ) ≤ 2 * ((1 : ℝ) / (x : ℝ)) := fun x hx => by
            obtain ⟨hx1, hxX, _, hcopx⟩ := TZPS.mem_CoordSqf_iff.mp hx
            have hrough : ∀ p ∈ x.primeFactors, D < p := fun p hp => by
              by_contra hle
              exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one
                (hcopx.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (hWlo p (Nat.prime_of_mem_primeFactors hp) (by omega)))
            have hr := self_div_totient_le_exp hx1 hxX (by omega : 2 ≤ D) hrough
            have he2 : Real.exp (Real.log (X : ℝ) / ((D : ℝ) * Real.log (D : ℝ))) ≤ 2 := by
              have hle := Real.exp_le_exp.mpr hlog_sm
              have he12 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
                have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
                have hinv : 1 / 2 ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by rw [← Real.exp_neg]; linarith
                have hm := mul_le_mul_of_nonneg_left hinv (Real.exp_pos (1 / 2 : ℝ)).le
                rw [mul_inv_cancel₀ (Real.exp_pos (1 / 2 : ℝ)).ne'] at hm; linarith
              exact hle.trans he12
            have hrat2 := hr.trans he2
            have hphi_pos : (0 : ℝ) < (x.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hx1
            have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
            rw [mul_one_div, div_le_div_iff₀ hphi_pos hx_pos, one_mul]
            exact (div_le_iff₀ hphi_pos).mp hrat2
          have hsub_I : TZPS.CoordSqf X W' ⊆ Finset.Icc 1 X := fun x hx => by
            obtain ⟨h1, h2, _, _⟩ := TZPS.mem_CoordSqf_iff.mp hx; exact Finset.mem_Icc.mpr ⟨h1, h2⟩
          calc (∑ x ∈ TZPS.CoordSqf X W', (1 : ℝ) / (x.totient : ℝ))
              ≤ ∑ x ∈ TZPS.CoordSqf X W', 2 * ((1 : ℝ) / (x : ℝ)) := Finset.sum_le_sum hpt_x
            _ = 2 * ∑ x ∈ TZPS.CoordSqf X W', (1 : ℝ) / (x : ℝ) := (Finset.mul_sum _ _ _).symm
            _ ≤ 2 * ∑ x ∈ Finset.Icc 1 X, (1 : ℝ) / (x : ℝ) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub_I fun _ _ _ => by positivity) (by norm_num)
            _ ≤ 2 * (Real.log (X : ℝ) + 1) := mul_le_mul_of_nonneg_left (harmonic_le_log_add_one (by omega : 1 ≤ X)) (by norm_num)
        exact h1.trans h2
      have hcard_le_D' : (domT.card : ℝ) ≤ D' := by
        have h1 : domT.card = (domT.image (fun T => ∏ p ∈ T, p)).card := (Finset.card_image_of_injOn hinj_T).symm
        have hsub_I : domT.image (fun T => ∏ p ∈ T, p) ⊆ Finset.Icc 1 (Nat.floor D') := fun m hm => by
          obtain ⟨h1, h2, _, _⟩ := TZPS.mem_CoordSqf_iff.mp (hsub_C hm); exact Finset.mem_Icc.mpr ⟨h1, h2⟩
        have h2 : domT.card ≤ Nat.floor D' := by
          rw [h1]; have := Finset.card_le_card hsub_I; rw [Nat.card_Icc] at this; omega
        exact (by exact_mod_cast h2 : (domT.card : ℝ) ≤ (Nat.floor D' : ℝ)).trans (Nat.floor_le hD'_pos.le)
      have hm1 := mul_le_mul_of_nonneg_left hsum_inv_le (by positivity : 0 ≤ ((X : ℝ) / ((W'.totient : ℝ) * (q1.totient : ℝ))) * ErrP)
      have hm2 := mul_le_mul_of_nonneg_right hcard_le_D' hErrG_nn
      linarith only [hsum_T, hm1, hm2,
        show ((X : ℝ) / ((W'.totient : ℝ) * (q1.totient : ℝ))) * ErrP * (2 * (Real.log (X : ℝ) + 1)) =
          ((X : ℝ) / (W'.totient : ℝ)) * ErrP * (2 * (Real.log (X : ℝ) + 1)) * ((1 : ℝ) / (q1.totient : ℝ)) by ring,
        show D' * ErrG = (X : ℝ) ^ ((1 : ℝ) / 2 - 2 / (10 ^ 7 : ℝ)) * ErrG * ((1 : ℝ) / (q1 : ℝ)) by dsimp only [D']; ring]
    -- Combine main term and remainder in `hlb`
    -- Fix the `hmain_coef` cleanly directly here:
    have hbf_net : (283 / 1000 : ℝ) * ((W' : ℝ) / (W'.totient : ℝ)) *
        ((X : ℝ) / ((W'.totient : ℝ) * Real.log (X : ℝ))) * Qpair * ((1 : ℝ) / (q1.totient : ℝ)) ≤
        (BuchstabSwitching.buchstabf BuchstabSwitching.cBuchstab s -
          ε * BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq ε * Real.exp 2 * BuchstabSwitching.h_bjs s) *
          X_e * BuchstabSwitching.eulerProd ChenCore.chenG P' := by
      have hC2_le := SieveDirect.C2_bjs_le_lyapBound hε0 hε74
      have hh_le := SieveDirect.exp_two_mul_h_bjs_le_one (by linarith : 0 ≤ s)
      have hC2_nn : 0 ≤ BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq ε :=
        tsum_nonneg fun _ => BuchstabSwitching.tauBJS_nonneg hε0.le (fun m hm => (BuchstabSwitching.validDecaySeq_const.1 m hm).1.le) _
      have herr_bjs : ε * BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq ε * Real.exp 2 * BuchstabSwitching.h_bjs s ≤
          1 / (10000 : ℝ) := by
        have h1 : ε * BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq ε * (Real.exp 2 * BuchstabSwitching.h_bjs s) ≤
            ε * BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq ε := by
          simpa [mul_one] using mul_le_mul_of_nonneg_left hh_le (mul_nonneg hε0.le hC2_nn)
        have h2 : ε * BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq ε ≤ ε * SieveDirect.bjsLyapBound :=
          mul_le_mul_of_nonneg_left hC2_le hε0.le
        linarith only [h1, h2, hε_lyap,
          show ε * BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq ε * Real.exp 2 * BuchstabSwitching.h_bjs s =
            ε * BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq ε * (Real.exp 2 * BuchstabSwitching.h_bjs s) by ring]
      have hbf_ge : (2 * (655 / 10000 : ℝ) / (23 / 11 : ℝ)) ≤
          BuchstabSwitching.buchstabf BuchstabSwitching.cBuchstab s * Real.exp (-Real.eulerMascheroniConstant) := by
        rw [hbuch_eq]
        have hlog_ge : (655 / 10000 : ℝ) ≤ Real.log (s - 1) :=
          hlog_s_lo.le.trans (Real.log_le_log (by norm_num) (by linarith))
        exact div_le_div₀ (by positivity) (by linarith) (by linarith) hs_hi
      have hexp_neg_le1 : Real.exp (-Real.eulerMascheroniConstant) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [Real.one_half_lt_eulerMascheroniConstant])
      have herr_mul : (ε * BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq ε * Real.exp 2 * BuchstabSwitching.h_bjs s) *
          Real.exp (-Real.eulerMascheroniConstant) ≤ 1 / (10000 : ℝ) := by
        have hnn : 0 ≤ ε * BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq ε * Real.exp 2 * BuchstabSwitching.h_bjs s := by
          have := BuchstabSwitching.h_bjs_nonneg s; positivity
        have h1 := mul_le_mul_of_nonneg_left hexp_neg_le1 hnn
        rw [mul_one] at h1; exact h1.trans herr_bjs
      have hsub_ge : (2 * (655 / 10000 : ℝ) / (23 / 11 : ℝ)) - 1 / (10000 : ℝ) ≤
          (BuchstabSwitching.buchstabf BuchstabSwitching.cBuchstab s -
            ε * BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq ε * Real.exp 2 * BuchstabSwitching.h_bjs s) *
            Real.exp (-Real.eulerMascheroniConstant) := by
        rw [sub_mul]; linarith only [hbf_ge, herr_mul]
      have hbr_pos : 0 ≤ BuchstabSwitching.buchstabf BuchstabSwitching.cBuchstab s -
          ε * BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq ε * Real.exp 2 * BuchstabSwitching.h_bjs s :=
        nonneg_of_mul_nonneg_left (by linarith only [hsub_ge]) (Real.exp_pos (-Real.eulerMascheroniConstant))
      have hstep1 := mul_le_mul_of_nonneg_left hV_q1 (mul_nonneg hbr_pos hX_e_nn)
      have hcoef_num : (283 / 1000 : ℝ) * (11 / 50 : ℝ) ≤
          (BuchstabSwitching.buchstabf BuchstabSwitching.cBuchstab s -
            ε * BuchstabSwitching.C2_bjs BuchstabSwitching.constDecaySeq ε * Real.exp 2 * BuchstabSwitching.h_bjs s) *
            Real.exp (-Real.eulerMascheroniConstant) * (1 - 1 / (1000 : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_right hsub_ge (by norm_num : (0 : ℝ) ≤ 1 - 1 / (1000 : ℝ))
        linarith only [hm]
      have hscale_nn : 0 ≤ ((W' : ℝ) / (W'.totient : ℝ)) *
          ((X : ℝ) / ((W'.totient : ℝ) * ((11 / 50 : ℝ) * Real.log (X : ℝ)))) * Qpair * ((1 : ℝ) / (q1.totient : ℝ)) := by
        positivity
      have hstep2 := mul_le_mul_of_nonneg_right hcoef_num hscale_nn
      refine le_trans ?_ ((hstep2.trans_eq ?_).trans hstep1)
      · have hre : (283 / 1000 : ℝ) * (11 / 50 : ℝ) *
            (((W' : ℝ) / (W'.totient : ℝ)) * ((X : ℝ) / ((W'.totient : ℝ) * ((11 / 50 : ℝ) * Real.log (X : ℝ)))) *
              Qpair * ((1 : ℝ) / (q1.totient : ℝ))) =
            (283 / 1000 : ℝ) * ((W' : ℝ) / (W'.totient : ℝ)) *
              ((X : ℝ) / ((W'.totient : ℝ) * Real.log (X : ℝ))) * Qpair * ((1 : ℝ) / (q1.totient : ℝ)) := by
          field_simp
        exact le_of_eq hre.symm
      · dsimp only [X_e]; ring
    linarith only [hlb, hbf_net, hrem_bd]
  -- Sum `hper_q1` over `q1 ∈ Q1Set X W'`
  have hsum := Finset.sum_le_sum hper_q1
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hQ1_ge := hQ1_lb X W' hXQ1 hW1 hWle
  have hQ1_le : (∑ q1 ∈ Q1Set X W', (1 : ℝ) / (q1.totient : ℝ)) ≤ 2 * (Real.log (X : ℝ) + 1) := by
    have hpt : ∀ q1 ∈ Q1Set X W', (1 : ℝ) / (q1.totient : ℝ) ≤ 2 * ((1 : ℝ) / (q1 : ℝ)) := fun q1 hq1 => by
      have hpp := (Finset.mem_filter.mp hq1).2.1
      rw [Nat.totient_prime hpp, Nat.cast_sub hpp.one_le, Nat.cast_one]
      have h2 : (2 : ℝ) ≤ (q1 : ℝ) := by exact_mod_cast hpp.two_le
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have hsub : Q1Set X W' ⊆ Finset.Icc 1 X := fun q1 hq1 => by
      have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hq1).1
      have hle : Nat.floor ((X : ℝ) ^ ((9 : ℝ) / 200)) ≤ X :=
        Nat.floor_le_of_le (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num : (9 : ℝ) / 200 ≤ 1))
      exact Finset.mem_Icc.mpr ⟨hI.1, hI.2.trans hle⟩
    calc (∑ q1 ∈ Q1Set X W', (1 : ℝ) / (q1.totient : ℝ))
        ≤ ∑ q1 ∈ Q1Set X W', 2 * ((1 : ℝ) / (q1 : ℝ)) := Finset.sum_le_sum hpt
      _ = 2 * ∑ q1 ∈ Q1Set X W', (1 : ℝ) / (q1 : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ∑ q1 ∈ Finset.Icc 1 X, (1 : ℝ) / (q1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)
      _ ≤ 2 * (Real.log (X : ℝ) + 1) := mul_le_mul_of_nonneg_left (harmonic_le_log_add_one (by omega : 1 ≤ X)) (by norm_num)
  have hQ1_inv_le : (∑ q1 ∈ Q1Set X W', (1 : ℝ) / (q1 : ℝ)) ≤ Real.log (X : ℝ) + 1 := by
    have hsub : Q1Set X W' ⊆ Finset.Icc 1 X := fun q1 hq1 => by
      have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hq1).1
      have hle : Nat.floor ((X : ℝ) ^ ((9 : ℝ) / 200)) ≤ X :=
        Nat.floor_le_of_le (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hXgt1.le (by norm_num : (9 : ℝ) / 200 ≤ 1))
      exact Finset.mem_Icc.mpr ⟨hI.1, hI.2.trans hle⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans (harmonic_le_log_add_one (by omega : 1 ≤ X))
  -- Combine main term (`283/1000 * 117/1000 = 0.033111 > 33/1000`) and both errors
  have hm_main : (33 / 1000 : ℝ) * ((W' : ℝ) / (W'.totient : ℝ)) *
        ((X : ℝ) / ((W'.totient : ℝ) * Real.log (X : ℝ))) * Qpair ≤
      (283 / 1000 : ℝ) * ((W' : ℝ) / (W'.totient : ℝ)) *
        ((X : ℝ) / ((W'.totient : ℝ) * Real.log (X : ℝ))) * Qpair *
        (∑ q1 ∈ Q1Set X W', (1 : ℝ) / (q1.totient : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hQ1_ge
      (by positivity : 0 ≤ (283 / 1000 : ℝ) * ((W' : ℝ) / (W'.totient : ℝ)) *
        ((X : ℝ) / ((W'.totient : ℝ) * Real.log (X : ℝ))) * Qpair)
    have hnum : (33 / 1000 : ℝ) ≤ (283 / 1000 : ℝ) * (117 / 1000 : ℝ) := by norm_num
    have h2 := mul_le_mul_of_nonneg_right hnum
      (by positivity : 0 ≤ ((W' : ℝ) / (W'.totient : ℝ)) * ((X : ℝ) / ((W'.totient : ℝ) * Real.log (X : ℝ))) * Qpair)
    linarith only [h1, h2,
      show (283 / 1000 : ℝ) * ((W' : ℝ) / (W'.totient : ℝ)) * ((X : ℝ) / ((W'.totient : ℝ) * Real.log (X : ℝ))) * Qpair * (117 / 1000 : ℝ) =
        (283 / 1000 : ℝ) * (117 / 1000 : ℝ) * (((W' : ℝ) / (W'.totient : ℝ)) * ((X : ℝ) / ((W'.totient : ℝ) * Real.log (X : ℝ))) * Qpair) by ring,
      show (33 / 1000 : ℝ) * ((W' : ℝ) / (W'.totient : ℝ)) * ((X : ℝ) / ((W'.totient : ℝ) * Real.log (X : ℝ))) * Qpair =
        (33 / 1000 : ℝ) * (((W' : ℝ) / (W'.totient : ℝ)) * ((X : ℝ) / ((W'.totient : ℝ) * Real.log (X : ℝ))) * Qpair) by ring]
  have hm_err1 : ((X : ℝ) / (W'.totient : ℝ)) * ErrP * (2 * (Real.log (X : ℝ) + 1)) *
        (∑ q1 ∈ Q1Set X W', (1 : ℝ) / (q1.totient : ℝ)) ≤
      ((X : ℝ) / (W'.totient : ℝ)) *
        (4096 * ((K * K + 1 : ℕ) : ℝ) * ((Nat.log 2 X + 1 : ℕ) : ℝ) * (Real.log (X : ℝ) + 1) ^ 2 / (zStar : ℝ)) *
        D2_pair R W i j y := by
    have h1 := mul_le_mul_of_nonneg_left hQ1_le (by positivity : 0 ≤ ((X : ℝ) / (W'.totient : ℝ)) * ErrP * (2 * (Real.log (X : ℝ) + 1)))
    refine h1.trans_eq ?_; dsimp only [ErrP]; ring
  have hm_err2 : (X : ℝ) ^ ((1 : ℝ) / 2 - 2 / (10 ^ 7 : ℝ)) * ErrG * (∑ q1 ∈ Q1Set X W', (1 : ℝ) / (q1 : ℝ)) ≤
      (Real.log (X : ℝ) + 1) * (X : ℝ) ^ ((1 : ℝ) / 2 - 2 / (10 ^ 7 : ℝ)) *
        ((TZPS.TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
        (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W' : ℝ) * (X : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hQ1_inv_le (by positivity : 0 ≤ (X : ℝ) ^ ((1 : ℝ) / 2 - 2 / (10 ^ 7 : ℝ)) * ErrG)
    refine h1.trans_eq ?_; dsimp only [ErrG]; ring
  linarith only [hsum, hm_main, hm_err1, hm_err2]

end Merikoski4
