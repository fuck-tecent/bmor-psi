import Conjectures.Tfc.Route253.Galerkin

open MeasureTheory Real Set Filter Topology
open scoped ENNReal Polynomial

theorem Conjectures.Tfc.Route253 : (by
    classical
    exact
    let I := Set.Icc (-1 : ℝ) 1;
    let Field := ContinuousMap I ℝ;
    let μ := ((MeasureTheory.volume : MeasureTheory.Measure ℝ).comap (Subtype.val : I → ℝ)).withDensity
      (fun t => ENNReal.ofReal ((2/Real.pi)*Real.sqrt (1-(t.val)^2)));
    let v := fun t : I => (1+t.val)/2;
    let U := fun (l : ℕ) (t : I) => (Polynomial.Chebyshev.U ℝ (l : ℤ)).eval t.val;
    let cf := fun (W : I → ℝ) (l : ℕ) => ∫ t, W t*U l t ∂μ;
    let w := Function.invFun (fun s : ℝ => s+s^5);
    let src := fun (t : I) (s : ℝ) =>
      let z := v t*s;
      let b := if v t = 1 then 3 else min 3 ((12/25)*v t/(1-v t));
      let c := max (-b) (min b z);
      let y := w c;
      if v t = 0 then 0 else 5/(v t)^2*(y^3+3*y^2/(1+5*y^4)*(z-c));
    let ns := fun (W : Field) t => src t (W t);
    let graph := fun (k : ℕ) (c : Fin k → ℝ) (W : Field) =>
      (∀ i : Fin k, cf W i = c i) ∧ (∀ j : ℕ, k ≤ j → ((j:ℝ)+1)*cf W j = cf (ns W) j);
    let field := fun (k : ℕ) (c : Fin k → ℝ) => Classical.epsilon (graph k c);
    let residual := fun (k : ℕ) (c : Fin k → ℝ) (i : Fin k) =>
      cf (ns (field k c)) i/((i:ℝ)+1)-c i;
    let y := fun t : I => (1+8*v t)/12;
    let W := fun t : I => y t+(v t)^4*(y t)^5;
    ∀ c : Fin 7 → ℝ, (∀ i : Fin 7, |c i-cf W i| ≤ 1/10000) →
      graph 7 c (field 7 c) ∧ residual 7 c 0 < -1/250 ∧
      (∑ i : Fin 7, ((i:ℝ)+1)*(c i)^2) < 7/25 ∧ 2/5 < c 0) := by
  classical
  dsimp only
  intro c hc
  have hEx : ∃ W : Route253Helpers.FieldT,
      (∀ i : Fin 7, Route253Helpers.cfFun W i = c i) ∧
      (∀ j : ℕ, 7 ≤ j → ((j : ℝ) + 1) * Route253Helpers.cfFun W j =
        Route253Helpers.cfFun (Route253Helpers.nsFun W) j) :=
    Route253Helpers.exists_graph c
  set Wstar : Route253Helpers.FieldT :=
    Classical.epsilon (fun W : Route253Helpers.FieldT =>
      (∀ i : Fin 7, Route253Helpers.cfFun W i = c i) ∧
      (∀ j : ℕ, 7 ≤ j → ((j : ℝ) + 1) * Route253Helpers.cfFun W j =
        Route253Helpers.cfFun (Route253Helpers.nsFun W) j))
  have hG : (∀ i : Fin 7, Route253Helpers.cfFun Wstar i = c i) ∧
      (∀ j : ℕ, 7 ≤ j → ((j : ℝ) + 1) * Route253Helpers.cfFun Wstar j =
        Route253Helpers.cfFun (Route253Helpers.nsFun Wstar) j) :=
    Classical.epsilon_spec hEx
  have hc' : ∀ i : Fin 7, |c i - Route253Helpers.cfFun Route253Helpers.WTrial i| ≤ 1 / 10000 := hc
  -- 1. Bound c 0 > 2/5
  have hc0 : (2 / 5 : ℝ) < c 0 := by
    have h0 := hc' 0
    simp only [Fin.val_zero] at h0
    have hw0 : Route253Helpers.cfFun Route253Helpers.WTrial 0 = 1533413 / 3538944 := by
      rw [Route253Helpers.cf_WTrial 0, dif_pos (by decide)]; rfl
    rw [hw0, abs_le] at h0
    linarith
  -- 2. Bound projected action ∑_{i < 7} (i + 1) * (c i)^2 < 7/25
  have hact : (∑ i : Fin 7, ((i : ℝ) + 1) * (c i) ^ 2) < 7 / 25 := by
    have hci_le : ∀ i : Fin 7, |c i| ≤ |Route253Helpers.cfFun Route253Helpers.WTrial i| + 1 / 10000 := by
      intro i
      have h1 := hc' i
      have h2 := abs_sub_abs_le_abs_sub (c i) (Route253Helpers.cfFun Route253Helpers.WTrial i)
      linarith
    have hsq_le : ∀ i : Fin 7, (c i) ^ 2 ≤
        (Route253Helpers.wCoeff ⟨i.val, by omega⟩ + 1 / 10000) ^ 2 := by
      intro i
      have hcf : Route253Helpers.cfFun Route253Helpers.WTrial i =
          Route253Helpers.wCoeff ⟨i.val, by omega⟩ := by
        rw [Route253Helpers.cf_WTrial i.val, dif_pos (by omega)]
      have hw_nn : 0 ≤ Route253Helpers.wCoeff ⟨i.val, by omega⟩ := by
        fin_cases i <;> simp [Route253Helpers.wCoeff] <;> norm_num
      have h1 := hci_le i
      rw [hcf, abs_of_nonneg hw_nn] at h1
      rw [← sq_abs (c i)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hsum_le : (∑ i : Fin 7, ((i : ℝ) + 1) * (c i) ^ 2) ≤
        ∑ i : Fin 7, ((i : ℝ) + 1) * (Route253Helpers.wCoeff ⟨i.val, by omega⟩ + 1 / 10000) ^ 2 := by
      refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hsq_le i) (by positivity))
    refine lt_of_le_of_lt hsum_le ?_
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    simp only [Fin.val_zero, Fin.val_succ, Nat.reduceAdd, Route253Helpers.wCoeff]
    norm_num
  -- 3. Bound residual 7 c 0 < -1/250 via Parseval on Wstar - WTrial
  have hres : Route253Helpers.cfFun (Route253Helpers.nsFun Wstar) 0 / ((0 : ℝ) + 1) - c 0 < -1 / 250 := by
    let D : Route253Helpers.FieldT := Wstar - Route253Helpers.WTrial
    have hP := Route253Helpers.parseval_field D
    have hcfD : ∀ l : ℕ, Route253Helpers.cfFun D l =
        Route253Helpers.cfFun Wstar l - Route253Helpers.cfFun Route253Helpers.WTrial l :=
      fun l => Route253Helpers.cf_sub Wstar.continuous Route253Helpers.WTrial.continuous l
    -- Bound ∑_{l < 7} (cf D l)^2 <= 7 / 10^8
    have hlow_sq : ∑ l ∈ Finset.range 7, (Route253Helpers.cfFun D l) ^ 2 ≤ 7 / 10 ^ 8 := by
      rw [← Fin.sum_univ_eq_sum_range]
      calc
        ∑ i : Fin 7, (Route253Helpers.cfFun D i.val) ^ 2
          ≤ ∑ _ : Fin 7, (1 / 10000 : ℝ) ^ 2 := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            rw [hcfD i.val, hG.1 i, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hc' i) 2
        _ = 7 / 10 ^ 8 := by norm_num
    -- Bound tail ∑_{l ≥ 7} (cf D l)^2 using contraction L = 6!
    -- Wait: for j ≥ 7, cf (ns WTrial) j = 0, so
    --   cf Wstar j = cf (ns Wstar - ns WTrial) j / (j + 1)
    --   cf D j = cf Wstar j - cf WTrial j
    --   (cf D j)^2 ≤ (1 + ε) * (cf Wstar j)^2 + (1 + 1/ε) * (cf WTrial j)^2
    -- Use ε = 1/3 (so 1 + ε = 4/3, 1 + 1/ε = 4):
    --   (cf D j)^2 ≤ (4/3) * (cf (ns Wstar - ns WTrial) j)^2 / 64 + 4 * (cf WTrial j)^2
    --   Note (4/3) * (36 / 64) = 48 / 64 = 3 / 4 < 1!!
    have htail_bd : ∀ M : ℕ, 7 ≤ M →
        ∑ j ∈ Finset.Ico 7 M, (Route253Helpers.cfFun D j) ^ 2 ≤
          (3 / 4 : ℝ) * (∫ t, (D t) ^ 2 ∂Route253Helpers.mu) + 4 / 10 ^ 7 := by
      intro M hM
      have hterm : ∑ j ∈ Finset.Ico 7 M, (Route253Helpers.cfFun D j) ^ 2 ≤
          (1 / 48 : ℝ) * (∑ j ∈ Finset.range M,
            (Route253Helpers.cfFun (fun t => Route253Helpers.nsFun Wstar t -
              Route253Helpers.nsFun Route253Helpers.WTrial t) j) ^ 2) +
          4 * (∑ j ∈ Finset.Ico 7 10, (Route253Helpers.cfFun Route253Helpers.WTrial j) ^ 2) := by
        have hstep1 : ∑ j ∈ Finset.Ico 7 M, (Route253Helpers.cfFun D j) ^ 2 ≤
            ∑ j ∈ Finset.Ico 7 M,
              ((4 / 3 : ℝ) * (Route253Helpers.cfFun Wstar j) ^ 2 +
                4 * (Route253Helpers.cfFun Route253Helpers.WTrial j) ^ 2) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          rw [hcfD j]
          nlinarith [sq_nonneg (Route253Helpers.cfFun Wstar j + 3 * Route253Helpers.cfFun Route253Helpers.WTrial j)]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hstep1
        have hp1 : (4 / 3 : ℝ) * ∑ j ∈ Finset.Ico 7 M, (Route253Helpers.cfFun Wstar j) ^ 2 ≤
            (1 / 48 : ℝ) * ∑ j ∈ Finset.range M,
              (Route253Helpers.cfFun (fun t => Route253Helpers.nsFun Wstar t -
                Route253Helpers.nsFun Route253Helpers.WTrial t) j) ^ 2 := by
          have hsub : Finset.Ico 7 M ⊆ Finset.range M := by
            intro j hj; exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
          have h1 : ∑ j ∈ Finset.Ico 7 M, (Route253Helpers.cfFun Wstar j) ^ 2 ≤
              (1 / 64 : ℝ) * ∑ j ∈ Finset.Ico 7 M,
                (Route253Helpers.cfFun (fun t => Route253Helpers.nsFun Wstar t -
                  Route253Helpers.nsFun Route253Helpers.WTrial t) j) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum (fun j hj => ?_)
            have hj7 : 7 ≤ j := (Finset.mem_Ico.mp hj).1
            have hns0 : Route253Helpers.cfFun (Route253Helpers.nsFun Route253Helpers.WTrial) j = 0 := by
              rw [Route253Helpers.cf_ns_WTrial j, dif_neg (by omega)]
            have hsub_cf : Route253Helpers.cfFun (fun t => Route253Helpers.nsFun Wstar t -
                Route253Helpers.nsFun Route253Helpers.WTrial t) j = ((j : ℝ) + 1) * Route253Helpers.cfFun Wstar j := by
              rw [Route253Helpers.cf_sub (Route253Helpers.continuous_ns Wstar)
                (Route253Helpers.continuous_ns Route253Helpers.WTrial) j, hns0, sub_zero, hG.2 j hj7]
            rw [hsub_cf, mul_pow]
            have h64 : (64 : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by
              have : (8 : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast (by omega : 8 ≤ j + 1)
              nlinarith
            nlinarith [sq_nonneg (Route253Helpers.cfFun Wstar j)]
          have h2 : ∑ j ∈ Finset.Ico 7 M,
                (Route253Helpers.cfFun (fun t => Route253Helpers.nsFun Wstar t -
                  Route253Helpers.nsFun Route253Helpers.WTrial t) j) ^ 2 ≤
              ∑ j ∈ Finset.range M,
                (Route253Helpers.cfFun (fun t => Route253Helpers.nsFun Wstar t -
                  Route253Helpers.nsFun Route253Helpers.WTrial t) j) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
          linarith
        have hp2 : ∑ j ∈ Finset.Ico 7 M, (Route253Helpers.cfFun Route253Helpers.WTrial j) ^ 2 ≤
            ∑ j ∈ Finset.Ico 7 10, (Route253Helpers.cfFun Route253Helpers.WTrial j) ^ 2 := by
          have hzero : ∀ j, 10 ≤ j → (Route253Helpers.cfFun Route253Helpers.WTrial j) ^ 2 = 0 := by
            intro j hj
            rw [Route253Helpers.cf_WTrial j, dif_neg (by omega), zero_pow two_ne_zero]
          have hsub : Finset.Ico 7 M ∩ Finset.Ico 7 10 ⊆ Finset.Ico 7 10 := Finset.inter_subset_right
          have heq : ∑ j ∈ Finset.Ico 7 M, (Route253Helpers.cfFun Route253Helpers.WTrial j) ^ 2 =
              ∑ j ∈ Finset.Ico 7 M ∩ Finset.Ico 7 10, (Route253Helpers.cfFun Route253Helpers.WTrial j) ^ 2 := by
            symm
            refine Finset.sum_subset Finset.inter_subset_left (fun j hj hnot => ?_)
            have hj7 : 7 ≤ j := (Finset.mem_Ico.mp hj).1
            have hj10 : 10 ≤ j := by
              by_contra hlt; push Not at hlt
              exact hnot (Finset.mem_inter.mpr ⟨hj, Finset.mem_Ico.mpr ⟨hj7, hlt⟩⟩)
            exact hzero j hj10
          rw [heq]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
        linarith
      have hbes := Route253Helpers.bessel_cf
        (fun t => Route253Helpers.nsFun Wstar t - Route253Helpers.nsFun Route253Helpers.WTrial t)
        ((Route253Helpers.continuous_ns Wstar).sub (Route253Helpers.continuous_ns Route253Helpers.WTrial)) M
      have hlip : ∫ t, (Route253Helpers.nsFun Wstar t - Route253Helpers.nsFun Route253Helpers.WTrial t) ^ 2 ∂Route253Helpers.mu ≤
          36 * ∫ t, (D t) ^ 2 ∂Route253Helpers.mu := by
        rw [← integral_const_mul]
        refine integral_mono
          (Route253Helpers.integrable_mu_of_continuous (((Route253Helpers.continuous_ns _).sub (Route253Helpers.continuous_ns _)).pow 2))
          (Route253Helpers.integrable_mu_of_continuous (continuous_const.mul (D.continuous.pow 2)))
          (fun t => ?_)
        have h := Route253Helpers.src_lip t (Wstar t) (Route253Helpers.WTrial t)
        have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
        rw [sq_abs, mul_pow, sq_abs] at hsq
        change (Route253Helpers.srcFun t (Wstar t) - Route253Helpers.srcFun t (Route253Helpers.WTrial t)) ^ 2 ≤
          36 * (Wstar t - Route253Helpers.WTrial t) ^ 2
        linarith
      have hw_tail : 4 * (∑ j ∈ Finset.Ico 7 10, (Route253Helpers.cfFun Route253Helpers.WTrial j) ^ 2) ≤
          4 / 10 ^ 7 := by
        have hIco : Finset.Ico 7 10 = {7, 8, 9} := by decide
        rw [hIco]
        have hsum3 : ∑ j ∈ ({7, 8, 9} : Finset ℕ), (Route253Helpers.cfFun Route253Helpers.WTrial j) ^ 2 =
            (Route253Helpers.cfFun Route253Helpers.WTrial 7) ^ 2 +
            (Route253Helpers.cfFun Route253Helpers.WTrial 8) ^ 2 +
            (Route253Helpers.cfFun Route253Helpers.WTrial 9) ^ 2 := by
          simp [Finset.sum_insert, Finset.sum_singleton]; ring
        rw [hsum3, Route253Helpers.cf_WTrial 7, Route253Helpers.cf_WTrial 8, Route253Helpers.cf_WTrial 9,
          dif_pos (by decide), dif_pos (by decide), dif_pos (by decide)]
        simp only [Route253Helpers.wCoeff, Fin.val_mk]
        norm_num
      linarith
    -- Combine low + tail to get ∫ D^2 dμ ≤ 2 / 10^6!
    have hD2_le : ∫ t, (D t) ^ 2 ∂Route253Helpers.mu ≤ 2 / 10 ^ 6 := by
      have hpart : ∀ M : ℕ, ∑ l ∈ Finset.range M, (Route253Helpers.cfFun D l) ^ 2 ≤
          7 / 10 ^ 8 + (3 / 4 : ℝ) * (∫ t, (D t) ^ 2 ∂Route253Helpers.mu) + 4 / 10 ^ 7 := by
        intro M
        by_cases hM : 7 ≤ M
        · have hsp : Finset.range M = Finset.range 7 ∪ Finset.Ico 7 M := by
            ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
          have hdisj : Disjoint (Finset.range 7) (Finset.Ico 7 M) := by
            rw [Finset.disjoint_left]
            intro j hj1 hj2; simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
          rw [hsp, Finset.sum_union hdisj]
          linarith [hlow_sq, htail_bd M hM]
        · have hsub : Finset.range M ⊆ Finset.range 7 := by
            intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
          have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun l _ _ => sq_nonneg (Route253Helpers.cfFun D l))
          have h2 : 0 ≤ ∫ t, (D t) ^ 2 ∂Route253Helpers.mu := integral_nonneg (fun _ => sq_nonneg _)
          linarith [hlow_sq]
      have htsum : ∑' l : ℕ, (Route253Helpers.cfFun D l) ^ 2 ≤
          7 / 10 ^ 8 + (3 / 4 : ℝ) * (∫ t, (D t) ^ 2 ∂Route253Helpers.mu) + 4 / 10 ^ 7 :=
        hP.1.tsum_le_of_sum_range_le hpart
      rw [hP.2] at htsum
      linarith
    -- Now bound |cf (ns Wstar) 0 - cf (ns WTrial) 0| ≤ 6 * √(2 / 10^6) < 1 / 100!
    have hns0_err : |Route253Helpers.cfFun (Route253Helpers.nsFun Wstar) 0 -
        Route253Helpers.cfFun (Route253Helpers.nsFun Route253Helpers.WTrial) 0| ≤ 1 / 100 := by
      have hsub := Route253Helpers.cf_sub (Route253Helpers.continuous_ns Wstar)
        (Route253Helpers.continuous_ns Route253Helpers.WTrial) 0
      rw [← hsub]
      have hbes1 := Route253Helpers.bessel_cf
        (fun t => Route253Helpers.nsFun Wstar t - Route253Helpers.nsFun Route253Helpers.WTrial t)
        ((Route253Helpers.continuous_ns Wstar).sub (Route253Helpers.continuous_ns Route253Helpers.WTrial)) 1
      simp only [Finset.sum_range_one] at hbes1
      have hlip : ∫ t, (Route253Helpers.nsFun Wstar t - Route253Helpers.nsFun Route253Helpers.WTrial t) ^ 2 ∂Route253Helpers.mu ≤
          36 * ∫ t, (D t) ^ 2 ∂Route253Helpers.mu := by
        rw [← integral_const_mul]
        refine integral_mono
          (Route253Helpers.integrable_mu_of_continuous (((Route253Helpers.continuous_ns _).sub (Route253Helpers.continuous_ns _)).pow 2))
          (Route253Helpers.integrable_mu_of_continuous (continuous_const.mul (D.continuous.pow 2)))
          (fun t => ?_)
        have h := Route253Helpers.src_lip t (Wstar t) (Route253Helpers.WTrial t)
        have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
        rw [sq_abs, mul_pow, sq_abs] at hsq
        change (Route253Helpers.srcFun t (Wstar t) - Route253Helpers.srcFun t (Route253Helpers.WTrial t)) ^ 2 ≤
          36 * (Wstar t - Route253Helpers.WTrial t) ^ 2
        linarith
      have hsq_bd : (Route253Helpers.cfFun (fun t => Route253Helpers.nsFun Wstar t -
          Route253Helpers.nsFun Route253Helpers.WTrial t) 0) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
        linarith [show (36 : ℝ) * (2 / 10 ^ 6) ≤ (1 / 100 : ℝ) ^ 2 by norm_num]
      rw [← sq_abs] at hsq_bd
      nlinarith [abs_nonneg (Route253Helpers.cfFun (fun t => Route253Helpers.nsFun Wstar t -
          Route253Helpers.nsFun Route253Helpers.WTrial t) 0)]
    have hnsW0 : Route253Helpers.cfFun (Route253Helpers.nsFun Route253Helpers.WTrial) 0 = 335 / 864 := by
      rw [Route253Helpers.cf_ns_WTrial 0, dif_pos (by decide)]; rfl
    have hW0 : Route253Helpers.cfFun Route253Helpers.WTrial 0 = 1533413 / 3538944 := by
      rw [Route253Helpers.cf_WTrial 0, dif_pos (by decide)]; rfl
    have h0 := hc' 0
    simp only [Fin.val_zero] at h0
    rw [hW0, abs_le] at h0
    rw [hnsW0, abs_le] at hns0_err
    have hdiv1 : Route253Helpers.cfFun (Route253Helpers.nsFun Wstar) 0 / ((0 : ℝ) + 1) =
        Route253Helpers.cfFun (Route253Helpers.nsFun Wstar) 0 := by ring
    rw [hdiv1]
    linarith
  exact ⟨hG, hres, hact, hc0⟩
