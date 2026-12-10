import Conjectures.Goldbach.GuthMaynardDirichletPolyLargeValues.TraceS1S2A

namespace GMProof
noncomputable section
open Complex MeasureTheory Finset Filter Topology Metric
open scoped BigOperators FourierTransform Matrix


-- Part 3: Main theorem trace_s1_s2_bound

set_option maxHeartbeats 1200000 in
theorem trace_s1_s2_bound :
    ∀ η : ℝ, 0 < η → η ≤ (1 : ℝ) / 100 → ∃ C : ℝ, 0 < C ∧
      ∀ (N R : ℕ) (σ : ℝ) (b : ℕ → ℂ) (t : Fin R → ℝ),
        2 ≤ N → (7 : ℝ) / 10 ≤ σ → σ ≤ (4 : ℝ) / 5 →
        (∀ n ∈ Finset.Icc (N + 1) (2 * N), ‖b n‖ ≤ 1) →
        let T : ℝ := (N : ℝ) ^ ((6 : ℝ) / 5)
        InIcc T t → IsSep (T ^ η) t →
        (∀ i : Fin R, (N : ℝ) ^ σ ≤ ‖posDirPoly N b (t i)‖) →
        let M_max : ℕ := Nat.ceil (T ^ (1 + η) / (N : ℝ)) + 2
        ((R : ℝ) ^ 3) * (N : ℝ) ^ (6 * σ - 3) ≤
          C * (N : ℝ) ^ (10 * η) *
            ((N : ℝ) ^ 3 + (R : ℝ) ^ 2 * (N : ℝ) ^ 2 + ‖gmS3Trunc N M_max t‖) := by
  intro η hη hη_le
  -- Set up constants depending ONLY on η
  obtain ⟨C_LM, hCLM, hLM⟩ := lindelof_mellin_bound η η hη hη
  let j₀ : ℕ := Nat.ceil (10 / η)
  have hj₀_ge : 10 ≤ (j₀ : ℝ) * η := by
    have h1 : 10 / η ≤ (j₀ : ℝ) := Nat.le_ceil (10 / η)
    exact (div_le_iff₀ hη).mp h1
  obtain ⟨C_z, hCz, hHz_dec⟩ := ts_gmHhat_zero_decay j₀
  obtain ⟨C_x3, hCx3, hHx3_dec⟩ := ts_gmHhat_xi_decay 3
  let j₁ : ℕ := Nat.ceil (12 / η) + 2
  have hj₁_ge : 12 ≤ ((j₁ - 2 : ℕ) : ℝ) * η := by
    have h1 : 12 / η ≤ (Nat.ceil (12 / η) : ℝ) := Nat.le_ceil (12 / η)
    have h2 : j₁ - 2 = Nat.ceil (12 / η) := by dsimp [j₁]; omega
    rw [h2]
    exact (div_le_iff₀ hη).mp h1
  obtain ⟨C_xj, hCxj, hHxj_dec⟩ := ts_gmHhat_xi_decay j₁
  -- Combined constant
  let C_q0 : ℝ := 4 * C_x3
  let C_I0 : ℝ := 216 * C_q0 + 32 * C_z
  let C_S1 : ℝ := 4 * C_q0 + 160 * C_z
  let C_S2_off : ℝ := 200 * C_z
  let C_S2_diag : ℝ := 2 * C_LM ^ 2 * (2 : ℝ) ^ (2 * η)
  let C_tail1 : ℝ := C_xj * (2 : ℝ) ^ j₁ * 4
  let C_S3_tail : ℝ := 24 * (25 + 5 * C_tail1 + C_tail1 ^ 2) * C_tail1
  let C : ℝ := max (4 * (C_I0 + 3 * C_S1 + 3 * C_S2_off + 3 * C_S2_diag + C_S3_tail) + 220) 1
  refine ⟨C, by positivity, ?_⟩
  intro N R σ b t hN hσ1 hσ2 hb T hI hS hV M_max
  by_cases hR0 : R = 0
  · subst hR0
    simp only [Nat.cast_zero, zero_pow (by norm_num : 3 ≠ 0), zero_mul]
    positivity
  have hR1 : 1 ≤ R := Nat.pos_of_ne_zero hR0
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hT_ge2 : (2 : ℝ) ≤ T := by
    dsimp [T]
    have h1 : (N : ℝ) ^ (1 : ℝ) ≤ (N : ℝ) ^ ((6 : ℝ) / 5) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    rw [Real.rpow_one] at h1
    linarith
  have hT_pos : 0 < T := by linarith
  have hT_eta_ge1 : (1 : ℝ) ≤ T ^ η := Real.one_le_rpow (by linarith) hη.le
  have hR_le_2T : (R : ℝ) ≤ 2 * T := by
    have hcard := card_le_of_isSep_inIcc hT_pos.le (by positivity : 0 < T ^ η) hI hS
    have hdiv : T / T ^ η ≤ T := div_le_self hT_pos.le hT_eta_ge1
    linarith
  have hN10eta_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (10 * η) := Real.one_le_rpow hN1 (by positivity)
  -- Step 1: Matrix A of size R × (3 * N) and Hermitian H = A * Aᴴ
  let A : Matrix (Fin R) (Fin (3 * N)) ℂ := fun i k =>
    ((gmBump (((k.1 + 1 : ℕ) : ℝ) / (N : ℝ))) : ℂ) *
      Complex.exp ((t i : ℂ) * Complex.I * (Real.log ((k.1 + 1 : ℕ) : ℝ) : ℂ))
  let v : Fin (3 * N) → ℂ := fun k =>
    if N + 1 ≤ k.1 + 1 ∧ k.1 + 1 ≤ 2 * N then b (k.1 + 1) else 0
  have hAv : ∀ i : Fin R, (A *ᵥ v) i = posDirPoly N b (t i) := by
    intro i
    rw [Matrix.mulVec, dotProduct]
    unfold posDirPoly
    have hfilt : Finset.sum Finset.univ (fun k : Fin (3 * N) => A i k * v k) =
        Finset.sum (Finset.univ.filter (fun k : Fin (3 * N) => N + 1 ≤ k.1 + 1 ∧ k.1 + 1 ≤ 2 * N))
          (fun k => A i k * b (k.1 + 1)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => by dsimp [v]; split_ifs <;> simp
    rw [hfilt]
    refine Finset.sum_bij (fun k _ => k.1 + 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter] at hk
      exact Finset.mem_Icc.mpr hk.2
    · intro k₁ _ k₂ _ heq
      exact Fin.ext (by omega)
    · intro n hn
      rw [Finset.mem_Icc] at hn
      refine ⟨⟨n - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp; omega, by dsimp; omega⟩⟩, by dsimp; omega⟩
    · intro k hk
      rw [Finset.mem_filter] at hk
      have hmem : (((k.1 + 1 : ℕ) : ℝ) / (N : ℝ)) ∈ Set.Icc (1 : ℝ) 2 :=
        ⟨(one_le_div hN_pos).mpr (by exact_mod_cast (by omega : N ≤ k.1 + 1)),
         (div_le_iff₀ hN_pos).mpr (by exact_mod_cast (by omega : k.1 + 1 ≤ 2 * N))⟩
      have hn_pos : (0 : ℝ) < ((k.1 + 1 : ℕ) : ℝ) := by positivity
      have hn_ne : ((k.1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hlog : Complex.log ((k.1 + 1 : ℕ) : ℂ) = (Real.log ((k.1 + 1 : ℕ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
      dsimp [A]
      rw [gmBump_one_of_mem_Icc hmem, Complex.ofReal_one, one_mul, Complex.cpow_def_of_ne_zero hn_ne,
        hlog]
      ring
  have hl2v_le : Finset.sum Finset.univ (fun k : Fin (3 * N) => ‖v k‖ ^ 2) ≤ (N : ℝ) := by
    have hfilt : Finset.sum Finset.univ (fun k : Fin (3 * N) => ‖v k‖ ^ 2) =
        Finset.sum (Finset.univ.filter (fun k : Fin (3 * N) => N + 1 ≤ k.1 + 1 ∧ k.1 + 1 ≤ 2 * N))
          (fun k => ‖b (k.1 + 1)‖ ^ 2) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => by dsimp [v]; split_ifs <;> simp
    rw [hfilt]
    have hbij : Finset.sum (Finset.univ.filter (fun k : Fin (3 * N) => N + 1 ≤ k.1 + 1 ∧ k.1 + 1 ≤ 2 * N))
        (fun k => ‖b (k.1 + 1)‖ ^ 2) =
        Finset.sum (Finset.Icc (N + 1) (2 * N)) (fun n => ‖b n‖ ^ 2) := by
      refine Finset.sum_bij (fun k _ => k.1 + 1) ?_ ?_ ?_ ?_
      · intro k hk; exact Finset.mem_Icc.mpr (Finset.mem_filter.mp hk).2
      · intro k₁ _ k₂ _ heq; exact Fin.ext (by omega)
      · intro n hn
        rw [Finset.mem_Icc] at hn
        exact ⟨⟨n - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp; omega, by dsimp; omega⟩⟩, by dsimp; omega⟩
      · intro k _; rfl
    rw [hbij]
    exact dirEnergy_le_of_norm_le_one N b hb
  have hl2u_ge : (R : ℝ) * (N : ℝ) ^ (2 * σ) ≤
      Finset.sum Finset.univ (fun i : Fin R => ‖(A *ᵥ v) i‖ ^ 2) := by
    calc (R : ℝ) * (N : ℝ) ^ (2 * σ)
        = Finset.sum Finset.univ (fun _ : Fin R => ((N : ℝ) ^ σ) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Real.rpow_two, ← Real.rpow_mul hN_pos.le, show σ * 2 = 2 * σ by ring]
      _ ≤ Finset.sum Finset.univ (fun i : Fin R => ‖(A *ᵥ v) i‖ ^ 2) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [hAv i]
            exact pow_le_pow_left₀ (by positivity) (hV i) 2
  let H : Matrix (Fin R) (Fin R) ℂ := A * Aᴴ
  have hH_entry : ∀ i j : Fin R, H i j = gmSmoothW N (t i - t j) := by
    intro i j
    dsimp [H]
    rw [Matrix.mul_apply]
    unfold gmSmoothW
    refine Finset.sum_bij (fun k _ => k.1 + 1) ?_ ?_ ?_ ?_
    · intro k _; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k₁ _ k₂ _ heq; exact Fin.ext (by omega)
    · intro n hn
      rw [Finset.mem_Icc] at hn
      exact ⟨⟨n - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro k _
      rw [Matrix.conjTranspose_apply]
      dsimp only [A]
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
      have hconj : starRingEnd ℂ ((t j : ℂ) * Complex.I * (Real.log ((k.1 + 1 : ℕ) : ℝ) : ℂ)) =
          -((t j : ℂ) * Complex.I * (Real.log ((k.1 + 1 : ℕ) : ℝ) : ℂ)) :=
        ts_conj_mul_I_ofReal (t j) (Real.log ((k.1 + 1 : ℕ) : ℝ))
      rw [hconj]
      have hexp : Complex.exp ((t i : ℂ) * Complex.I * (Real.log ((k.1 + 1 : ℕ) : ℝ) : ℂ)) *
          Complex.exp (-((t j : ℂ) * Complex.I * (Real.log ((k.1 + 1 : ℕ) : ℝ) : ℂ))) =
          Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I * (Real.log ((k.1 + 1 : ℕ) : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc ((gmBump (((k.1 + 1 : ℕ) : ℝ) / (N : ℝ)) : ℂ) *
            Complex.exp ((t i : ℂ) * Complex.I * (Real.log ((k.1 + 1 : ℕ) : ℝ) : ℂ))) *
            ((gmBump (((k.1 + 1 : ℕ) : ℝ) / (N : ℝ)) : ℂ) *
              Complex.exp (-((t j : ℂ) * Complex.I * (Real.log ((k.1 + 1 : ℕ) : ℝ) : ℂ))))
          = (((gmBump (((k.1 + 1 : ℕ) : ℝ) / (N : ℝ)) : ℂ) *
              (gmBump (((k.1 + 1 : ℕ) : ℝ) / (N : ℝ)) : ℂ))) *
            (Complex.exp ((t i : ℂ) * Complex.I * (Real.log ((k.1 + 1 : ℕ) : ℝ) : ℂ)) *
              Complex.exp (-((t j : ℂ) * Complex.I * (Real.log ((k.1 + 1 : ℕ) : ℝ) : ℂ)))) := by ring
        _ = ((gmBump (((k.1 + 1 : ℕ) : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
            Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I * (Real.log ((k.1 + 1 : ℕ) : ℝ) : ℂ)) := by
            rw [hexp]; push_cast; ring
  have htr_ineq : ((R : ℝ) ^ 3) * (N : ℝ) ^ (6 * σ - 3) ≤
      4 * (((H ^ 3).trace).re - ((H.trace).re) ^ 3 / (R : ℝ) ^ 2) +
      8 * (((H.trace).re) / (R : ℝ)) ^ 3 := by
    have hbase := ts_matrix_trace_bound hR1 A v
    dsimp only at hbase
    have hpow_l2u : ((R : ℝ) * (N : ℝ) ^ (2 * σ)) ^ 3 ≤
        (Finset.sum Finset.univ (fun i : Fin R => ‖(A *ᵥ v) i‖ ^ 2)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hl2u_ge 3
    have hpow_l2v : (Finset.sum Finset.univ (fun k : Fin (3 * N) => ‖v k‖ ^ 2)) ^ 3 ≤ (N : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hl2v_le 3
    have hrhs_nn : 0 ≤ 4 * (((H ^ 3).trace).re - ((H.trace).re) ^ 3 / (R : ℝ) ^ 2) +
        8 * (((H.trace).re) / (R : ℝ)) ^ 3 := by
      have hnonneg : 0 ≤ (Finset.sum Finset.univ (fun i : Fin R => ‖(A *ᵥ v) i‖ ^ 2)) ^ 3 :=
        pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) 3
      by_cases hv0 : Finset.sum Finset.univ (fun k : Fin (3 * N) => ‖v k‖ ^ 2) = 0
      · exfalso
        rw [hv0, zero_pow (by norm_num : 3 ≠ 0), zero_mul] at hbase
        have hpos : 0 < ((R : ℝ) * (N : ℝ) ^ (2 * σ)) ^ 3 := by positivity
        linarith
      · have hv_pos : 0 < (Finset.sum Finset.univ (fun k : Fin (3 * N) => ‖v k‖ ^ 2)) ^ 3 :=
          pow_pos (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hv0)) 3
        exact nonneg_of_mul_nonneg_right (le_trans hnonneg hbase) hv_pos
    have hmul : (N : ℝ) ^ 3 * (((R : ℝ) ^ 3) * (N : ℝ) ^ (6 * σ - 3)) ≤
        (N : ℝ) ^ 3 * (4 * (((H ^ 3).trace).re - ((H.trace).re) ^ 3 / (R : ℝ) ^ 2) +
          8 * (((H.trace).re) / (R : ℝ)) ^ 3) := by
      have hLHS_eq : (N : ℝ) ^ 3 * (((R : ℝ) ^ 3) * (N : ℝ) ^ (6 * σ - 3)) =
          ((R : ℝ) * (N : ℝ) ^ (2 * σ)) ^ 3 := by
        rw [mul_pow, ← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_natCast ((N : ℝ) ^ (2 * σ)) 3,
          ← Real.rpow_mul hN_pos.le]
        simp only [Nat.cast_ofNat]
        have : (N : ℝ) ^ (3 : ℝ) * ((R : ℝ) ^ 3 * (N : ℝ) ^ (6 * σ - 3)) =
            (R : ℝ) ^ 3 * ((N : ℝ) ^ (3 : ℝ) * (N : ℝ) ^ (6 * σ - 3)) := by ring
        rw [this, ← Real.rpow_add hN_pos]
        congr 2; ring
      rw [hLHS_eq]
      exact hpow_l2u.trans (hbase.trans (mul_le_mul_of_nonneg_right hpow_l2v hrhs_nn))
    exact le_of_mul_le_mul_left hmul (pow_pos hN_pos 3)
  -- Step 2: Evaluate H.trace and (H^3).trace in terms of gmSmoothW
  have htrH_eq : H.trace = (R : ℂ) * gmSmoothW N 0 := by
    rw [Matrix.trace]
    have hdiag : ∀ i : Fin R, H i i = gmSmoothW N 0 := fun i => by rw [hH_entry i i, sub_self]
    simp_rw [Matrix.diag_apply, hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hW0_real : gmSmoothW N 0 = ((gmSmoothW N 0).re : ℂ) := by
    unfold gmSmoothW
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
      Complex.ofReal_re, ← Complex.ofReal_sum]
  have htrH_re : (H.trace).re = (R : ℝ) * (gmSmoothW N 0).re := by
    rw [htrH_eq]
    simp
  have htrH_div : (H.trace).re / (R : ℝ) = (gmSmoothW N 0).re := by
    rw [htrH_re, mul_div_cancel_left₀ _ hR_pos.ne']
  have hW0_nn : 0 ≤ (gmSmoothW N 0).re := by
    unfold gmSmoothW
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun n _ => ?_
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, Complex.ofReal_re]
    exact sq_nonneg _
  have hW0_le : (gmSmoothW N 0).re ≤ 3 * (N : ℝ) :=
    le_trans (Complex.re_le_norm _) (ts_gmSmoothW_norm_le N 0)
  have hterm_diag3 : 8 * (((H.trace).re) / (R : ℝ)) ^ 3 ≤ 216 * (N : ℝ) ^ 3 := by
    rw [htrH_div]
    have h1 := pow_le_pow_left₀ hW0_nn hW0_le 3
    linarith [show (3 * (N : ℝ)) ^ 3 = 27 * (N : ℝ) ^ 3 by ring]
  have htrH_cube_div : ((H.trace).re) ^ 3 / (R : ℝ) ^ 2 = ((R : ℂ) * (gmSmoothW N 0) ^ 3).re := by
    rw [htrH_re]
    have h1 : ((R : ℝ) * (gmSmoothW N 0).re) ^ 3 / (R : ℝ) ^ 2 =
        (R : ℝ) * ((gmSmoothW N 0).re) ^ 3 := by
      field_simp [hR_pos.ne']
    rw [h1]
    conv_rhs => rw [hW0_real]
    simp [← Complex.ofReal_pow]
  have htrH3_eq' : (H ^ 3).trace =
      Finset.sum Finset.univ (fun i : Fin R =>
        Finset.sum Finset.univ (fun j : Fin R =>
          Finset.sum Finset.univ (fun k : Fin R =>
            gmSmoothW N (t i - t j) * gmSmoothW N (t j - t k) * gmSmoothW N (t k - t i)))) := by
    rw [pow_three, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hH_entry i j, hH_entry j k, hH_entry k i]
    ring
  -- Step 3: Split gmSmoothW N τ = exp(i τ log N) * (P τ + Q τ)
  let P : ℝ → ℂ := fun τ => (N : ℂ) * gmHhat τ 0
  let Q : ℝ → ℂ := fun τ => (N : ℂ) * ∑' m : ℤ, if m ≠ 0 then gmHhat τ ((m : ℝ) * (N : ℝ)) else 0
  have hW_decomp : ∀ τ : ℝ, gmSmoothW N τ =
      Complex.exp ((τ : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ)) * (P τ + Q τ) := by
    intro τ
    obtain ⟨hpois, hsumm⟩ := ts_gmSmoothW_poisson hN τ
    have hpeel : (∑' m : ℤ, gmHhat τ ((m : ℝ) * (N : ℝ))) =
        gmHhat τ 0 + ∑' m : ℤ, if m ≠ 0 then gmHhat τ ((m : ℝ) * (N : ℝ)) else 0 := by
      have h1 : (fun m : ℤ => gmHhat τ ((m : ℝ) * (N : ℝ))) =
          (fun m : ℤ => (if m = 0 then gmHhat τ 0 else 0) +
            (if m ≠ 0 then gmHhat τ ((m : ℝ) * (N : ℝ)) else 0)) := by
        ext m; by_cases hm : m = 0 <;> simp [hm]
      have hs1 : Summable (fun m : ℤ => if m = 0 then gmHhat τ 0 else (0 : ℂ)) :=
        summable_of_ne_finset_zero (s := {0}) (fun m hm => by
          have : m ≠ 0 := by simpa using hm
          simp [this])
      have hs2 : Summable (fun m : ℤ => if m ≠ 0 then gmHhat τ ((m : ℝ) * (N : ℝ)) else 0) :=
        hsumm.indicator {m : ℤ | m ≠ 0} |> fun h => h.congr fun m => by
          by_cases hm : m ≠ 0 <;> simp [Set.indicator, hm]
      conv_lhs => rw [h1]
      rw [hs1.tsum_add hs2]
      congr 1
      rw [tsum_eq_single (0 : ℤ) (fun m hm => by simp [hm])]
      simp
    rw [hpois, hpeel]
    dsimp [P, Q]
    ring
  have hQ_eq_diff : ∀ τ : ℝ, ‖Q τ‖ =
      ‖gmSmoothW N τ - ((N : ℂ) * Complex.exp ((τ : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ))) *
        gmHhat τ 0‖ := by
    intro τ
    have h1 : gmSmoothW N τ - ((N : ℂ) * Complex.exp ((τ : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ))) *
        gmHhat τ 0 = Complex.exp ((τ : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ)) * Q τ := by
      rw [hW_decomp τ]; dsimp [P]; ring
    conv_rhs => rw [h1, norm_mul, Complex.norm_exp]
    have hre : ((τ : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ)).re = 0 :=
      ts_re_mul_I_ofReal τ (Real.log (N : ℝ))
    rw [hre, Real.exp_zero, one_mul]
  -- Bounds on P and Q
  have hP_le : ∀ τ : ℝ, ‖P τ‖ ≤ 2 * (N : ℝ) := fun τ => by
    dsimp [P]; rw [norm_mul, Complex.norm_natCast]
    linarith [mul_le_mul_of_nonneg_left (ts_gmHhat_norm_le_two τ 0) hN_pos.le]
  have hQ_triv : ∀ τ : ℝ, ‖Q τ‖ ≤ 5 * (N : ℝ) := fun τ => by
    rw [hQ_eq_diff τ]
    have h1 := norm_sub_le (gmSmoothW N τ)
      (((N : ℂ) * Complex.exp ((τ : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ))) * gmHhat τ 0)
    have h2 : ‖((N : ℂ) * Complex.exp ((τ : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ))) * gmHhat τ 0‖ ≤
        2 * (N : ℝ) := by
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_exp]
      have hre : ((τ : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ)).re = 0 :=
      ts_re_mul_I_ofReal τ (Real.log (N : ℝ))
      rw [hre, Real.exp_zero, mul_one]
      linarith [mul_le_mul_of_nonneg_left (ts_gmHhat_norm_le_two τ 0) hN_pos.le]
    linarith [ts_gmSmoothW_norm_le N τ]
  have hP_off : ∀ i j : Fin R, i ≠ j → ‖P (t i - t j)‖ ≤ C_z * (N : ℝ) / T ^ (10 : ℝ) := by
    intro i j hij
    have hsep := hS i j hij
    have hne : t i - t j ≠ 0 := by
      intro h; rw [h, abs_zero] at hsep; linarith
    dsimp [P]
    rw [norm_mul, Complex.norm_natCast]
    have hdec := hHz_dec (t i - t j) hne
    have hpow : T ^ (10 : ℝ) ≤ |t i - t j| ^ j₀ := by
      calc T ^ (10 : ℝ) ≤ T ^ ((j₀ : ℝ) * η) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hj₀_ge
        _ = (T ^ η) ^ (j₀ : ℝ) := by rw [← Real.rpow_mul hT_pos.le]; congr 1; ring
        _ = (T ^ η) ^ j₀ := Real.rpow_natCast _ _
        _ ≤ |t i - t j| ^ j₀ := pow_le_pow_left₀ (by positivity) hsep j₀
    have hle : C_z / |t i - t j| ^ j₀ ≤ C_z / T ^ (10 : ℝ) :=
      div_le_div_of_nonneg_left hCz.le (by positivity) hpow
    calc (N : ℝ) * ‖gmHhat (t i - t j) 0‖
        ≤ (N : ℝ) * (C_z / |t i - t j| ^ j₀) := mul_le_mul_of_nonneg_left hdec hN_pos.le
      _ ≤ (N : ℝ) * (C_z / T ^ (10 : ℝ)) := mul_le_mul_of_nonneg_left hle hN_pos.le
      _ = C_z * (N : ℝ) / T ^ (10 : ℝ) := by ring
  have hQ0_le : ‖Q 0‖ ≤ C_q0 / (N : ℝ) ^ 2 := by
    dsimp [Q]
    rw [norm_mul, Complex.norm_natCast]
    have hsumm := (ts_gmSmoothW_poisson hN 0).2
    have hs_ind : Summable (fun m : ℤ => if m ≠ 0 then gmHhat 0 ((m : ℝ) * (N : ℝ)) else 0) :=
      hsumm.indicator {m : ℤ | m ≠ 0} |> fun h => h.congr fun m => by
        by_cases hm : m ≠ 0 <;> simp [Set.indicator, hm]
    have hdom_summ : Summable (fun m : ℤ => if m ≠ 0 then (C_x3 / (N : ℝ) ^ 3) * (1 / ((m : ℝ) ^ 2)) else 0) := by
      have h1 : Summable (fun m : ℤ => if m ≠ 0 then (1 : ℝ) / ((m : ℝ) ^ 2) else 0) := by
        have hb := Real.summable_abs_int_rpow one_lt_two
        refine hb.congr fun m => ?_
        by_cases hm : m = 0
        · subst hm; simp
        · simp only [hm, ne_eq, not_false_eq_true, ↓reduceIte]
          rw [Real.rpow_neg (abs_nonneg _), Real.rpow_two, sq_abs, one_div]
      refine (h1.mul_left (C_x3 / (N : ℝ) ^ 3)).congr fun m => by split_ifs <;> ring
    have hterm_bd : ∀ m : ℤ,
        ‖if m ≠ 0 then gmHhat 0 ((m : ℝ) * (N : ℝ)) else 0‖ ≤
          if m ≠ 0 then (C_x3 / (N : ℝ) ^ 3) * (1 / ((m : ℝ) ^ 2)) else 0 := by
      intro m
      by_cases hm : m = 0
      · simp [hm]
      · simp only [hm, ne_eq, not_false_eq_true, ↓reduceIte]
        have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
        have h1 := hHx3_dec 0 ((m : ℝ) * (N : ℝ)) (mul_ne_zero hmR hN_pos.ne')
        simp only [abs_zero, add_zero, one_pow, mul_one, abs_mul, abs_of_pos hN_pos, mul_pow] at h1
        have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
        have hsq_le : (m : ℝ) ^ 2 ≤ |(m : ℝ)| ^ 3 := by
          rw [← sq_abs]
          nlinarith [sq_nonneg |(m : ℝ)|]
        have hden : (m : ℝ) ^ 2 * (N : ℝ) ^ 3 ≤ |(m : ℝ)| ^ 3 * (N : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right hsq_le (by positivity)
        calc ‖gmHhat 0 ((m : ℝ) * (N : ℝ))‖
            ≤ C_x3 / (|(m : ℝ)| ^ 3 * (N : ℝ) ^ 3) := h1
          _ ≤ C_x3 / ((m : ℝ) ^ 2 * (N : ℝ) ^ 3) :=
              div_le_div_of_nonneg_left hCx3.le (by positivity) hden
          _ = (C_x3 / (N : ℝ) ^ 3) * (1 / (m : ℝ) ^ 2) := by ring
    have htsum_bd : ‖∑' m : ℤ, if m ≠ 0 then gmHhat 0 ((m : ℝ) * (N : ℝ)) else 0‖ ≤
        (C_x3 / (N : ℝ) ^ 3) * 4 := by
      calc ‖∑' m : ℤ, if m ≠ 0 then gmHhat 0 ((m : ℝ) * (N : ℝ)) else 0‖
          ≤ ∑' m : ℤ, ‖if m ≠ 0 then gmHhat 0 ((m : ℝ) * (N : ℝ)) else 0‖ :=
            norm_tsum_le_tsum_norm hs_ind.norm
        _ ≤ ∑' m : ℤ, (if m ≠ 0 then (C_x3 / (N : ℝ) ^ 3) * (1 / ((m : ℝ) ^ 2)) else 0) :=
            hs_ind.norm.tsum_le_tsum hterm_bd hdom_summ
        _ = (C_x3 / (N : ℝ) ^ 3) * ∑' m : ℤ, if m ≠ 0 then (1 : ℝ) / ((m : ℝ) ^ 2) else 0 := by
            rw [← tsum_mul_left]; congr 1; ext m; split_ifs <;> ring
        _ ≤ (C_x3 / (N : ℝ) ^ 3) * 4 :=
            mul_le_mul_of_nonneg_left ts_tsum_inv_int_sq_le (by positivity)
    calc (N : ℝ) * ‖∑' m : ℤ, if m ≠ 0 then gmHhat 0 ((m : ℝ) * (N : ℝ)) else 0‖
        ≤ (N : ℝ) * ((C_x3 / (N : ℝ) ^ 3) * 4) := mul_le_mul_of_nonneg_left htsum_bd hN_pos.le
      _ = C_q0 / (N : ℝ) ^ 2 := by dsimp [C_q0]; field_simp [hN_pos.ne']
  -- Step 4: Expand (H^3).trace into I0 + 3*S1 + 3*S2 + S3_full (phase factors cancel!)
  have hphase_cancel : ∀ i j k : Fin R,
      gmSmoothW N (t i - t j) * gmSmoothW N (t j - t k) * gmSmoothW N (t k - t i) =
      (P (t i - t j) + Q (t i - t j)) * (P (t j - t k) + Q (t j - t k)) *
        (P (t k - t i) + Q (t k - t i)) := by
    intro i j k
    rw [hW_decomp (t i - t j), hW_decomp (t j - t k), hW_decomp (t k - t i)]
    have hexp :
        Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ)) *
        Complex.exp (((t j - t k : ℝ) : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ)) *
        Complex.exp (((t k - t i : ℝ) : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      have : ((t i - t j : ℝ) : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ) +
          ((t j - t k : ℝ) : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ) +
          ((t k - t i : ℝ) : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ) = 0 := by push_cast; ring
      rw [this, Complex.exp_zero]
    calc (Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ)) *
            (P (t i - t j) + Q (t i - t j))) *
          (Complex.exp (((t j - t k : ℝ) : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ)) *
            (P (t j - t k) + Q (t j - t k))) *
          (Complex.exp (((t k - t i : ℝ) : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ)) *
            (P (t k - t i) + Q (t k - t i)))
        = (Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ)) *
            Complex.exp (((t j - t k : ℝ) : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ)) *
            Complex.exp (((t k - t i : ℝ) : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ))) *
          ((P (t i - t j) + Q (t i - t j)) * (P (t j - t k) + Q (t j - t k)) *
            (P (t k - t i) + Q (t k - t i))) := by ring
      _ = _ := by rw [hexp, one_mul]
  let I0 : ℂ := Finset.sum Finset.univ (fun i : Fin R =>
    Finset.sum Finset.univ (fun j : Fin R =>
      Finset.sum Finset.univ (fun k : Fin R =>
        P (t i - t j) * P (t j - t k) * P (t k - t i))))
  let S1p : ℂ := Finset.sum Finset.univ (fun i : Fin R =>
    Finset.sum Finset.univ (fun j : Fin R =>
      Finset.sum Finset.univ (fun k : Fin R =>
        P (t i - t j) * P (t j - t k) * Q (t k - t i))))
  let S2p : ℂ := Finset.sum Finset.univ (fun i : Fin R =>
    Finset.sum Finset.univ (fun j : Fin R =>
      Finset.sum Finset.univ (fun k : Fin R =>
        Q (t i - t j) * Q (t j - t k) * P (t k - t i))))
  let S3f : ℂ := Finset.sum Finset.univ (fun i : Fin R =>
    Finset.sum Finset.univ (fun j : Fin R =>
      Finset.sum Finset.univ (fun k : Fin R =>
        Q (t i - t j) * Q (t j - t k) * Q (t k - t i))))
  have htrH3_split : (H ^ 3).trace = I0 + 3 * S1p + 3 * S2p + S3f := by
    rw [htrH3_eq']
    simp_rw [hphase_cancel]
    have hcyc : ∀ F : Fin R → Fin R → Fin R → ℂ,
        Finset.sum Finset.univ (fun i : Fin R => Finset.sum Finset.univ (fun j : Fin R =>
          Finset.sum Finset.univ (fun k : Fin R => F j k i))) =
        Finset.sum Finset.univ (fun i : Fin R => Finset.sum Finset.univ (fun j : Fin R =>
          Finset.sum Finset.univ (fun k : Fin R => F i j k))) := by
      intro F
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
    have hS1_b : Finset.sum Finset.univ (fun i : Fin R => Finset.sum Finset.univ (fun j : Fin R =>
        Finset.sum Finset.univ (fun k : Fin R => Q (t i - t j) * P (t j - t k) * P (t k - t i)))) = S1p := by
      have h1 := hcyc (fun a b c => P (t a - t b) * P (t b - t c) * Q (t c - t a))
      dsimp [S1p]
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring
    have hS1_a : Finset.sum Finset.univ (fun i : Fin R => Finset.sum Finset.univ (fun j : Fin R =>
        Finset.sum Finset.univ (fun k : Fin R => P (t i - t j) * Q (t j - t k) * P (t k - t i)))) = S1p := by
      have h1 := hcyc (fun a b c => Q (t a - t b) * P (t b - t c) * P (t c - t a))
      rw [hS1_b] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring
    have hS2_b : Finset.sum Finset.univ (fun i : Fin R => Finset.sum Finset.univ (fun j : Fin R =>
        Finset.sum Finset.univ (fun k : Fin R => P (t i - t j) * Q (t j - t k) * Q (t k - t i)))) = S2p := by
      have h1 := hcyc (fun a b c => Q (t a - t b) * Q (t b - t c) * P (t c - t a))
      dsimp [S2p]
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring
    have hS2_a : Finset.sum Finset.univ (fun i : Fin R => Finset.sum Finset.univ (fun j : Fin R =>
        Finset.sum Finset.univ (fun k : Fin R => Q (t i - t j) * P (t j - t k) * Q (t k - t i)))) = S2p := by
      have h1 := hcyc (fun a b c => P (t a - t b) * Q (t b - t c) * Q (t c - t a))
      rw [hS2_b] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring
    have hexpand : ∀ i j k : Fin R,
        (P (t i - t j) + Q (t i - t j)) * (P (t j - t k) + Q (t j - t k)) *
          (P (t k - t i) + Q (t k - t i)) =
        ((((((P (t i - t j) * P (t j - t k) * P (t k - t i) +
              P (t i - t j) * P (t j - t k) * Q (t k - t i)) +
              P (t i - t j) * Q (t j - t k) * P (t k - t i)) +
              Q (t i - t j) * P (t j - t k) * P (t k - t i)) +
              Q (t i - t j) * Q (t j - t k) * P (t k - t i)) +
              Q (t i - t j) * P (t j - t k) * Q (t k - t i)) +
              P (t i - t j) * Q (t j - t k) * Q (t k - t i)) +
              Q (t i - t j) * Q (t j - t k) * Q (t k - t i) := fun i j k => by ring
    simp_rw [hexpand, Finset.sum_add_distrib]
    rw [hS1_a, hS1_b, hS2_a, hS2_b]
    dsimp [I0, S1p, S2p, S3f]
    ring
  -- Helper power inequality: R^3 / T^10 ≤ 8
  have hR3_T10 : (R : ℝ) ^ 3 / T ^ (10 : ℝ) ≤ 8 := by
    have h1 : (R : ℝ) ^ 3 ≤ 8 * T ^ 3 := by
      have := pow_le_pow_left₀ hR_pos.le hR_le_2T 3
      linarith [show (2 * T) ^ 3 = 8 * T ^ 3 by ring]
    have hT3 : T ^ 3 ≤ T ^ (10 : ℝ) := by
      rw [← Real.rpow_natCast T 3]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  -- Step 5: Bound ‖I0 - R * gmSmoothW N 0 ^ 3‖ ≤ C_I0 * N^3
  have hI0_bd : ‖I0 - (R : ℂ) * (gmSmoothW N 0) ^ 3‖ ≤ C_I0 * (N : ℝ) ^ 3 := by
    have hdiag_split : I0 = (R : ℂ) * P 0 ^ 3 +
        Finset.sum Finset.univ (fun i : Fin R =>
          Finset.sum Finset.univ (fun j : Fin R =>
            Finset.sum Finset.univ (fun k : Fin R =>
              if i = j ∧ j = k then 0 else P (t i - t j) * P (t j - t k) * P (t k - t i)))) := by
      dsimp [I0]
      have hterm : ∀ i j k : Fin R,
          P (t i - t j) * P (t j - t k) * P (t k - t i) =
            (if i = j ∧ j = k then P 0 ^ 3 else 0) +
            (if i = j ∧ j = k then 0 else P (t i - t j) * P (t j - t k) * P (t k - t i)) := by
        intro i j k
        by_cases h : i = j ∧ j = k
        · rcases h with ⟨rfl, rfl⟩; simp only [sub_self, true_and, ↓reduceIte, add_zero]; ring
        · rw [ite_eq_right_iff.mpr (fun hc => absurd hc h),
            ite_eq_right_iff.mpr (fun hc => absurd hc h), zero_add]
      have hstep : Finset.sum Finset.univ (fun i : Fin R =>
          Finset.sum Finset.univ (fun j : Fin R =>
            Finset.sum Finset.univ (fun k : Fin R =>
              P (t i - t j) * P (t j - t k) * P (t k - t i)))) =
          Finset.sum Finset.univ (fun i : Fin R =>
            Finset.sum Finset.univ (fun j : Fin R =>
              Finset.sum Finset.univ (fun k : Fin R =>
                (if i = j ∧ j = k then P 0 ^ 3 else 0) +
                (if i = j ∧ j = k then 0 else P (t i - t j) * P (t j - t k) * P (t k - t i))))) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => hterm i j k
      rw [hstep]
      simp_rw [Finset.sum_add_distrib]
      congr 1
      have hsum_d : Finset.sum Finset.univ (fun i : Fin R =>
          Finset.sum Finset.univ (fun j : Fin R =>
            Finset.sum Finset.univ (fun k : Fin R => if i = j ∧ j = k then P 0 ^ 3 else 0))) =
          Finset.sum Finset.univ (fun _ : Fin R => P 0 ^ 3) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hki; simp [hki.symm]
          · intro h; exact absurd (Finset.mem_univ i) h
        · intro j _ hji
          exact Finset.sum_eq_zero fun k _ => by simp [hji.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hsum_d, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hdiag_diff : ‖(R : ℂ) * P 0 ^ 3 - (R : ℂ) * (gmSmoothW N 0) ^ 3‖ ≤ 216 * C_q0 * (N : ℝ) ^ 3 := by
      have hW0 : gmSmoothW N 0 = P 0 + Q 0 := by
        have := hW_decomp 0; simpa using this
      have hfac : (R : ℂ) * P 0 ^ 3 - (R : ℂ) * (gmSmoothW N 0) ^ 3 =
          -(R : ℂ) * Q 0 * (P 0 ^ 2 + P 0 * gmSmoothW N 0 + gmSmoothW N 0 ^ 2) := by
        rw [hW0]; ring
      rw [hfac, norm_mul, norm_mul, norm_neg, Complex.norm_natCast]
      have hP0 := hP_le 0
      have hW0' := ts_gmSmoothW_norm_le N 0
      have hmid : ‖P 0 ^ 2 + P 0 * gmSmoothW N 0 + gmSmoothW N 0 ^ 2‖ ≤ 27 * (N : ℝ) ^ 2 := by
        calc ‖P 0 ^ 2 + P 0 * gmSmoothW N 0 + gmSmoothW N 0 ^ 2‖
            ≤ ‖P 0 ^ 2 + P 0 * gmSmoothW N 0‖ + ‖gmSmoothW N 0 ^ 2‖ := norm_add_le _ _
          _ ≤ ‖P 0 ^ 2‖ + ‖P 0 * gmSmoothW N 0‖ + ‖gmSmoothW N 0 ^ 2‖ := by
              linarith [norm_add_le (P 0 ^ 2) (P 0 * gmSmoothW N 0)]
          _ = ‖P 0‖ ^ 2 + ‖P 0‖ * ‖gmSmoothW N 0‖ + ‖gmSmoothW N 0‖ ^ 2 := by
              rw [norm_pow, norm_mul (P 0), norm_pow]
          _ ≤ (2 * (N : ℝ)) ^ 2 + (2 * (N : ℝ)) * (3 * (N : ℝ)) + (3 * (N : ℝ)) ^ 2 := by
              nlinarith [norm_nonneg (P 0), norm_nonneg (gmSmoothW N 0)]
          _ ≤ 27 * (N : ℝ) ^ 2 := by nlinarith
      have hR_le_N3 : (R : ℝ) ≤ 8 * (N : ℝ) ^ 3 := by
        have hT_le : T ≤ (N : ℝ) ^ 3 := by
          dsimp [T]
          rw [← Real.rpow_natCast (N : ℝ) 3]
          exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        linarith
      calc (R : ℝ) * ‖Q 0‖ * ‖P 0 ^ 2 + P 0 * gmSmoothW N 0 + gmSmoothW N 0 ^ 2‖
          ≤ (R : ℝ) * (C_q0 / (N : ℝ) ^ 2) * (27 * (N : ℝ) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hQ0_le hR_pos.le) hmid (norm_nonneg _) (by positivity)
        _ = 27 * C_q0 * (R : ℝ) := by field_simp [hN_pos.ne']
        _ ≤ 27 * C_q0 * (8 * (N : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hR_le_N3 (by positivity)
        _ = 216 * C_q0 * (N : ℝ) ^ 3 := by ring
    have hoff_bd : ‖Finset.sum Finset.univ (fun i : Fin R =>
        Finset.sum Finset.univ (fun j : Fin R =>
          Finset.sum Finset.univ (fun k : Fin R =>
            if i = j ∧ j = k then 0 else P (t i - t j) * P (t j - t k) * P (t k - t i))))‖ ≤
        32 * C_z * (N : ℝ) ^ 3 := by
      have hterm_bd : ∀ i j k : Fin R,
          ‖if i = j ∧ j = k then 0 else P (t i - t j) * P (t j - t k) * P (t k - t i)‖ ≤
            4 * C_z * (N : ℝ) ^ 3 / T ^ (10 : ℝ) := by
        intro i j k
        by_cases h : i = j ∧ j = k
        · simp [h]; positivity
        · simp only [h, ↓reduceIte, norm_mul]
          by_cases hij : i ≠ j
          · calc ‖P (t i - t j)‖ * ‖P (t j - t k)‖ * ‖P (t k - t i)‖
                ≤ (C_z * (N : ℝ) / T ^ (10 : ℝ)) * (2 * (N : ℝ)) * (2 * (N : ℝ)) :=
                  mul_le_mul (mul_le_mul (hP_off i j hij) (hP_le _) (norm_nonneg _) (by positivity))
                    (hP_le _) (norm_nonneg _) (by positivity)
              _ = 4 * C_z * (N : ℝ) ^ 3 / T ^ (10 : ℝ) := by ring
          · have hjk : j ≠ k := by
              intro hjk'; exact h ⟨not_ne_iff.mp hij, hjk'⟩
            calc ‖P (t i - t j)‖ * ‖P (t j - t k)‖ * ‖P (t k - t i)‖
                ≤ (2 * (N : ℝ)) * (C_z * (N : ℝ) / T ^ (10 : ℝ)) * (2 * (N : ℝ)) :=
                  mul_le_mul (mul_le_mul (hP_le _) (hP_off j k hjk) (norm_nonneg _) (by positivity))
                    (hP_le _) (norm_nonneg _) (by positivity)
              _ = 4 * C_z * (N : ℝ) ^ 3 / T ^ (10 : ℝ) := by ring
      calc _ ≤ Finset.sum Finset.univ (fun i : Fin R =>
              Finset.sum Finset.univ (fun j : Fin R =>
                Finset.sum Finset.univ (fun k : Fin R =>
                  ‖if i = j ∧ j = k then 0 else P (t i - t j) * P (t j - t k) * P (t k - t i)‖))) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _))
        _ ≤ Finset.sum Finset.univ (fun _ : Fin R =>
              Finset.sum Finset.univ (fun _ : Fin R =>
                Finset.sum Finset.univ (fun _ : Fin R => 4 * C_z * (N : ℝ) ^ 3 / T ^ (10 : ℝ)))) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              Finset.sum_le_sum fun k _ => hterm_bd i j k
        _ = 4 * C_z * (N : ℝ) ^ 3 * ((R : ℝ) ^ 3 / T ^ (10 : ℝ)) := by
            simp [nsmul_eq_mul]; ring
        _ ≤ 4 * C_z * (N : ℝ) ^ 3 * 8 := mul_le_mul_of_nonneg_left hR3_T10 (by positivity)
        _ = 32 * C_z * (N : ℝ) ^ 3 := by ring
    rw [hdiag_split]
    have hrearr : (R : ℂ) * P 0 ^ 3 +
        Finset.sum Finset.univ (fun i : Fin R =>
          Finset.sum Finset.univ (fun j : Fin R =>
            Finset.sum Finset.univ (fun k : Fin R =>
              if i = j ∧ j = k then 0 else P (t i - t j) * P (t j - t k) * P (t k - t i)))) -
        (R : ℂ) * (gmSmoothW N 0) ^ 3 =
        ((R : ℂ) * P 0 ^ 3 - (R : ℂ) * (gmSmoothW N 0) ^ 3) +
        Finset.sum Finset.univ (fun i : Fin R =>
          Finset.sum Finset.univ (fun j : Fin R =>
            Finset.sum Finset.univ (fun k : Fin R =>
              if i = j ∧ j = k then 0 else P (t i - t j) * P (t j - t k) * P (t k - t i)))) := by ring
    rw [hrearr]
    calc ‖_‖ ≤ ‖(R : ℂ) * P 0 ^ 3 - (R : ℂ) * (gmSmoothW N 0) ^ 3‖ +
            ‖Finset.sum Finset.univ (fun i : Fin R =>
              Finset.sum Finset.univ (fun j : Fin R =>
                Finset.sum Finset.univ (fun k : Fin R =>
                  if i = j ∧ j = k then 0 else P (t i - t j) * P (t j - t k) * P (t k - t i))))‖ :=
          norm_add_le _ _
      _ ≤ 216 * C_q0 * (N : ℝ) ^ 3 + 32 * C_z * (N : ℝ) ^ 3 := by linarith
      _ = C_I0 * (N : ℝ) ^ 3 := by dsimp [C_I0]; ring
  -- Step 6: Bound ‖S1p‖ ≤ C_S1 * N^3
  have hS1_bd : ‖S1p‖ ≤ C_S1 * (N : ℝ) ^ 3 := by
    have hterm_bd : ∀ i j k : Fin R,
        ‖P (t i - t j) * P (t j - t k) * Q (t k - t i)‖ ≤
          (if i = j ∧ j = k then 4 * C_q0 else 0) + 10 * C_z * (N : ℝ) ^ 3 / T ^ (10 : ℝ) := by
      intro i j k
      by_cases h : i = j ∧ j = k
      · rcases h with ⟨rfl, rfl⟩
        simp only [true_and, ↓reduceIte, sub_self, norm_mul]
        have h1 : ‖P 0‖ * ‖P 0‖ * ‖Q 0‖ ≤ (2 * (N : ℝ)) * (2 * (N : ℝ)) * (C_q0 / (N : ℝ) ^ 2) :=
          mul_le_mul (mul_le_mul (hP_le 0) (hP_le 0) (norm_nonneg _) (by positivity))
            hQ0_le (norm_nonneg _) (by positivity)
        have h2 : (2 * (N : ℝ)) * (2 * (N : ℝ)) * (C_q0 / (N : ℝ) ^ 2) = 4 * C_q0 := by
          field_simp [hN_pos.ne']; ring
        have hnn : 0 ≤ 10 * C_z * (N : ℝ) ^ 3 / T ^ (10 : ℝ) := by positivity
        linarith
      · simp only [h, ↓reduceIte, zero_add, norm_mul]
        by_cases hij : i ≠ j
        · calc ‖P (t i - t j)‖ * ‖P (t j - t k)‖ * ‖Q (t k - t i)‖
              ≤ (C_z * (N : ℝ) / T ^ (10 : ℝ)) * (2 * (N : ℝ)) * (5 * (N : ℝ)) :=
                mul_le_mul (mul_le_mul (hP_off i j hij) (hP_le _) (norm_nonneg _) (by positivity))
                  (hQ_triv _) (norm_nonneg _) (by positivity)
            _ = 10 * C_z * (N : ℝ) ^ 3 / T ^ (10 : ℝ) := by ring
        · have hjk : j ≠ k := fun hjk' => h ⟨not_ne_iff.mp hij, hjk'⟩
          calc ‖P (t i - t j)‖ * ‖P (t j - t k)‖ * ‖Q (t k - t i)‖
              ≤ (2 * (N : ℝ)) * (C_z * (N : ℝ) / T ^ (10 : ℝ)) * (5 * (N : ℝ)) :=
                mul_le_mul (mul_le_mul (hP_le _) (hP_off j k hjk) (norm_nonneg _) (by positivity))
                  (hQ_triv _) (norm_nonneg _) (by positivity)
            _ = 10 * C_z * (N : ℝ) ^ 3 / T ^ (10 : ℝ) := by ring
    have hR_le_N3 : (R : ℝ) ≤ (N : ℝ) ^ 3 := by
      have hT_le : T ≤ (N : ℝ) ^ 2 := by
        dsimp [T]
        rw [← Real.rpow_natCast (N : ℝ) 2]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      have h2N2 : 2 * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by nlinarith
      linarith
    calc ‖S1p‖ ≤ Finset.sum Finset.univ (fun i : Fin R =>
            Finset.sum Finset.univ (fun j : Fin R =>
              Finset.sum Finset.univ (fun k : Fin R =>
                ‖P (t i - t j) * P (t j - t k) * Q (t k - t i)‖))) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _))
      _ ≤ Finset.sum Finset.univ (fun i : Fin R =>
            Finset.sum Finset.univ (fun j : Fin R =>
              Finset.sum Finset.univ (fun k : Fin R =>
                (if i = j ∧ j = k then 4 * C_q0 else 0) + 10 * C_z * (N : ℝ) ^ 3 / T ^ (10 : ℝ)))) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum fun k _ => hterm_bd i j k
      _ = (R : ℝ) * (4 * C_q0) + 10 * C_z * (N : ℝ) ^ 3 * ((R : ℝ) ^ 3 / T ^ (10 : ℝ)) := by
          simp_rw [Finset.sum_add_distrib]
          congr 1
          · have hsum_d : Finset.sum Finset.univ (fun i : Fin R =>
                Finset.sum Finset.univ (fun j : Fin R =>
                  Finset.sum Finset.univ (fun k : Fin R => if i = j ∧ j = k then 4 * C_q0 else 0))) =
                Finset.sum Finset.univ (fun _ : Fin R => 4 * C_q0) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_eq_single i]
              · rw [Finset.sum_eq_single i]
                · simp
                · intro k _ hki; simp [hki.symm]
                · intro h; exact absurd (Finset.mem_univ i) h
              · intro j _ hji; exact Finset.sum_eq_zero fun k _ => by simp [hji.symm]
              · intro h; exact absurd (Finset.mem_univ i) h
            rw [hsum_d, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          · simp [nsmul_eq_mul]; ring
      _ ≤ (N : ℝ) ^ 3 * (4 * C_q0) + 10 * C_z * (N : ℝ) ^ 3 * 8 := by
          have ha : (R : ℝ) * (4 * C_q0) ≤ (N : ℝ) ^ 3 * (4 * C_q0) :=
            mul_le_mul_of_nonneg_right hR_le_N3 (by positivity)
          have hb : 10 * C_z * (N : ℝ) ^ 3 * ((R : ℝ) ^ 3 / T ^ (10 : ℝ)) ≤
              10 * C_z * (N : ℝ) ^ 3 * 8 :=
            mul_le_mul_of_nonneg_left hR3_T10 (by positivity)
          linarith
      _ ≤ C_S1 * (N : ℝ) ^ 3 := by dsimp [C_S1]; nlinarith [hCz, pow_pos hN_pos 3]
  -- Step 7: Bound ‖S2p‖ ≤ C_S2_off * N^3 + C_S2_diag * N^(10 η) * R^2 * N^2
  have hS2_bd : ‖S2p‖ ≤ C_S2_off * (N : ℝ) ^ 3 +
      C_S2_diag * (N : ℝ) ^ (10 * η) * ((R : ℝ) ^ 2 * (N : ℝ) ^ 2) := by
    have hQ_lm : ∀ i j : Fin R, ‖Q (t i - t j)‖ ≤
        C_LM * (2 : ℝ) ^ η * (N : ℝ) ^ ((1 : ℝ) / 2 + 5 * η) := by
      intro i j
      rw [hQ_eq_diff (t i - t j)]
      have h1 := hLM N (t i - t j) hN
      have hτ_le : |t i - t j| ≤ T :=
        abs_le.mpr ⟨by linarith [(hI i).1, (hI j).2], by linarith [(hI i).2, (hI j).1]⟩
      have h1τ : 1 + |t i - t j| ≤ 2 * T := by linarith
      have hpow : (1 + |t i - t j|) ^ η ≤ (2 : ℝ) ^ η * (N : ℝ) ^ ((6 : ℝ) / 5 * η) := by
        calc (1 + |t i - t j|) ^ η ≤ (2 * T) ^ η := Real.rpow_le_rpow (by positivity) h1τ hη.le
          _ = (2 : ℝ) ^ η * T ^ η := Real.mul_rpow (by norm_num) hT_pos.le
          _ = (2 : ℝ) ^ η * (N : ℝ) ^ ((6 : ℝ) / 5 * η) := by
              dsimp [T]; rw [← Real.rpow_mul hN_pos.le]
      calc ‖gmSmoothW N (t i - t j) -
              ((N : ℂ) * Complex.exp (((t i - t j : ℝ) : ℂ) * Complex.I * (Real.log (N : ℝ) : ℂ))) *
                gmHhat (t i - t j) 0‖
          ≤ C_LM * (N : ℝ) ^ ((1 : ℝ) / 2 + η) * (1 + |t i - t j|) ^ η := h1
        _ ≤ C_LM * (N : ℝ) ^ ((1 : ℝ) / 2 + η) * ((2 : ℝ) ^ η * (N : ℝ) ^ ((6 : ℝ) / 5 * η)) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = C_LM * (2 : ℝ) ^ η * ((N : ℝ) ^ ((1 : ℝ) / 2 + η) * (N : ℝ) ^ ((6 : ℝ) / 5 * η)) := by ring
        _ = C_LM * (2 : ℝ) ^ η * (N : ℝ) ^ ((1 : ℝ) / 2 + (11 : ℝ) / 5 * η) := by
            rw [← Real.rpow_add hN_pos]; congr 2; ring
        _ ≤ C_LM * (2 : ℝ) ^ η * (N : ℝ) ^ ((1 : ℝ) / 2 + 5 * η) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) (by positivity)
    have hterm_bd : ∀ i j k : Fin R,
        ‖Q (t i - t j) * Q (t j - t k) * P (t k - t i)‖ ≤
          (if k = i then C_S2_diag * (N : ℝ) ^ (10 * η) * (N : ℝ) ^ 2 else 0) +
          25 * C_z * (N : ℝ) ^ 3 / T ^ (10 : ℝ) := by
      intro i j k
      by_cases hki : k = i
      · subst hki
        simp only [↓reduceIte, sub_self, norm_mul]
        have h1 := hQ_lm k j
        have h2 := hQ_lm j k
        have hP0 := hP_le 0
        have hprod : (C_LM * (2 : ℝ) ^ η * (N : ℝ) ^ ((1 : ℝ) / 2 + 5 * η)) *
            (C_LM * (2 : ℝ) ^ η * (N : ℝ) ^ ((1 : ℝ) / 2 + 5 * η)) * (2 * (N : ℝ)) =
            C_S2_diag * (N : ℝ) ^ (10 * η) * (N : ℝ) ^ 2 := by
          have h2pow : (2 : ℝ) ^ η * (2 : ℝ) ^ η = (2 : ℝ) ^ (2 * η) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
          have hNpow : (N : ℝ) ^ ((1 : ℝ) / 2 + 5 * η) * (N : ℝ) ^ ((1 : ℝ) / 2 + 5 * η) * (N : ℝ) =
              (N : ℝ) ^ (10 * η) * (N : ℝ) ^ 2 := by
            rw [← Real.rpow_add hN_pos, show ((1 : ℝ) / 2 + 5 * η) + ((1 : ℝ) / 2 + 5 * η) =
              10 * η + 1 by ring, Real.rpow_add hN_pos, Real.rpow_one]; ring
          dsimp [C_S2_diag]
          calc (C_LM * (2 : ℝ) ^ η * (N : ℝ) ^ ((1 : ℝ) / 2 + 5 * η)) *
                (C_LM * (2 : ℝ) ^ η * (N : ℝ) ^ ((1 : ℝ) / 2 + 5 * η)) * (2 * (N : ℝ))
              = 2 * C_LM ^ 2 * ((2 : ℝ) ^ η * (2 : ℝ) ^ η) *
                  ((N : ℝ) ^ ((1 : ℝ) / 2 + 5 * η) * (N : ℝ) ^ ((1 : ℝ) / 2 + 5 * η) * (N : ℝ)) := by ring
            _ = 2 * C_LM ^ 2 * (2 : ℝ) ^ (2 * η) * ((N : ℝ) ^ (10 * η) * (N : ℝ) ^ 2) := by
                rw [h2pow, hNpow]
            _ = _ := by ring
        have hmul : ‖Q (t k - t j)‖ * ‖Q (t j - t k)‖ * ‖P 0‖ ≤
            C_S2_diag * (N : ℝ) ^ (10 * η) * (N : ℝ) ^ 2 := by
          rw [← hprod]
          exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
            hP0 (norm_nonneg _) (by positivity)
        have hnn : 0 ≤ 25 * C_z * (N : ℝ) ^ 3 / T ^ (10 : ℝ) := by positivity
        linarith
      · simp only [hki, ↓reduceIte, zero_add, norm_mul]
        calc ‖Q (t i - t j)‖ * ‖Q (t j - t k)‖ * ‖P (t k - t i)‖
            ≤ (5 * (N : ℝ)) * (5 * (N : ℝ)) * (C_z * (N : ℝ) / T ^ (10 : ℝ)) :=
              mul_le_mul (mul_le_mul (hQ_triv _) (hQ_triv _) (norm_nonneg _) (by positivity))
                (hP_off k i hki) (norm_nonneg _) (by positivity)
          _ = 25 * C_z * (N : ℝ) ^ 3 / T ^ (10 : ℝ) := by ring
    calc ‖S2p‖ ≤ Finset.sum Finset.univ (fun i : Fin R =>
            Finset.sum Finset.univ (fun j : Fin R =>
              Finset.sum Finset.univ (fun k : Fin R =>
                ‖Q (t i - t j) * Q (t j - t k) * P (t k - t i)‖))) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _))
      _ ≤ Finset.sum Finset.univ (fun i : Fin R =>
            Finset.sum Finset.univ (fun j : Fin R =>
              Finset.sum Finset.univ (fun k : Fin R =>
                (if k = i then C_S2_diag * (N : ℝ) ^ (10 * η) * (N : ℝ) ^ 2 else 0) +
                25 * C_z * (N : ℝ) ^ 3 / T ^ (10 : ℝ)))) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum fun k _ => hterm_bd i j k
      _ = C_S2_diag * (N : ℝ) ^ (10 * η) * ((R : ℝ) ^ 2 * (N : ℝ) ^ 2) +
          25 * C_z * (N : ℝ) ^ 3 * ((R : ℝ) ^ 3 / T ^ (10 : ℝ)) := by
          simp_rw [Finset.sum_add_distrib]
          congr 1
          · have h1 : Finset.sum Finset.univ (fun i : Fin R =>
                Finset.sum Finset.univ (fun _ : Fin R =>
                  Finset.sum Finset.univ (fun k : Fin R =>
                    if k = i then C_S2_diag * (N : ℝ) ^ (10 * η) * (N : ℝ) ^ 2 else 0))) =
                Finset.sum Finset.univ (fun _ : Fin R =>
                  Finset.sum Finset.univ (fun _ : Fin R =>
                    C_S2_diag * (N : ℝ) ^ (10 * η) * (N : ℝ) ^ 2)) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun _ _ => ?_
              rw [Finset.sum_eq_single i]
              · simp
              · intro k _ hki; simp [hki]
              · intro h; exact absurd (Finset.mem_univ i) h
            rw [h1]; simp [nsmul_eq_mul]; ring
          · simp [nsmul_eq_mul]; ring
      _ ≤ C_S2_diag * (N : ℝ) ^ (10 * η) * ((R : ℝ) ^ 2 * (N : ℝ) ^ 2) +
          25 * C_z * (N : ℝ) ^ 3 * 8 := by
          have hb := mul_le_mul_of_nonneg_left hR3_T10 (by positivity : 0 ≤ 25 * C_z * (N : ℝ) ^ 3)
          linarith
      _ = C_S2_off * (N : ℝ) ^ 3 + C_S2_diag * (N : ℝ) ^ (10 * η) * ((R : ℝ) ^ 2 * (N : ℝ) ^ 2) := by
          dsimp [C_S2_off]; ring
  -- Step 8: Truncate S3f to gmS3Trunc N M_max t
  let S_box : Finset ℤ := Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)
  let Q_tr : ℝ → ℂ := fun τ =>
    (N : ℂ) * Finset.sum S_box (fun m => if m ≠ 0 then gmHhat τ ((m : ℝ) * (N : ℝ)) else 0)
  let Q_tl : ℝ → ℂ := fun τ =>
    (N : ℂ) * ∑' m : ℤ, if m ∉ S_box then gmHhat τ ((m : ℝ) * (N : ℝ)) else 0
  have hQ_split : ∀ τ : ℝ, Q τ = Q_tr τ + Q_tl τ := by
    intro τ
    have hsumm := (ts_gmSmoothW_poisson hN τ).2
    have h0_in : (0 : ℤ) ∈ S_box := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hsum_in : Summable (fun m : ℤ => if m ∈ S_box then
        (if m ≠ 0 then gmHhat τ ((m : ℝ) * (N : ℝ)) else 0) else 0) :=
      summable_of_ne_finset_zero (s := S_box) (fun m hm => by simp [hm])
    have hsum_out : Summable (fun m : ℤ => if m ∉ S_box then gmHhat τ ((m : ℝ) * (N : ℝ)) else 0) :=
      hsumm.indicator {m : ℤ | m ∉ S_box} |> fun h => h.congr fun m => by
        by_cases hm : m ∉ S_box <;> simp [Set.indicator, hm]
    have hpt : (fun m : ℤ => if m ≠ 0 then gmHhat τ ((m : ℝ) * (N : ℝ)) else 0) =
        (fun m : ℤ => (if m ∈ S_box then (if m ≠ 0 then gmHhat τ ((m : ℝ) * (N : ℝ)) else 0) else 0) +
          (if m ∉ S_box then gmHhat τ ((m : ℝ) * (N : ℝ)) else 0)) := by
      ext m
      by_cases hm : m ∈ S_box
      · simp [hm]
      · have hne0 : m ≠ 0 := fun h => hm (h ▸ h0_in)
        simp [hm, hne0]
    dsimp [Q, Q_tr, Q_tl]
    rw [← mul_add]
    congr 1
    rw [hpt, hsum_in.tsum_add hsum_out]
    congr 1
    rw [tsum_eq_sum (s := S_box) (fun m hm => by simp [hm])]
    exact Finset.sum_congr rfl fun m hm => by simp [hm]
  have hQtl_bd : ∀ τ : ℝ, |τ| ≤ T → ‖Q_tl τ‖ ≤ C_tail1 * (N : ℝ) / T ^ (10 : ℝ) := by
    intro τ hτ
    dsimp [Q_tl]
    rw [norm_mul, Complex.norm_natCast]
    have hsumm := (ts_gmSmoothW_poisson hN τ).2
    have hsum_out : Summable (fun m : ℤ => if m ∉ S_box then gmHhat τ ((m : ℝ) * (N : ℝ)) else 0) :=
      hsumm.indicator {m : ℤ | m ∉ S_box} |> fun h => h.congr fun m => by
        by_cases hm : m ∉ S_box <;> simp [Set.indicator, hm]
    have hdom_summ : Summable (fun m : ℤ =>
        if m ≠ 0 then (C_xj * (2 : ℝ) ^ j₁ / T ^ (10 : ℝ)) * (1 / ((m : ℝ) ^ 2)) else 0) := by
      have h1 : Summable (fun m : ℤ => if m ≠ 0 then (1 : ℝ) / ((m : ℝ) ^ 2) else 0) := by
        have hb := Real.summable_abs_int_rpow one_lt_two
        refine hb.congr fun m => ?_
        by_cases hm : m = 0
        · subst hm; simp
        · simp only [hm, ne_eq, not_false_eq_true, ↓reduceIte]
          rw [Real.rpow_neg (abs_nonneg _), Real.rpow_two, sq_abs, one_div]
      refine (h1.mul_left (C_xj * (2 : ℝ) ^ j₁ / T ^ (10 : ℝ))).congr fun m => by split_ifs <;> ring
    have h0_in : (0 : ℤ) ∈ S_box := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hterm_bd : ∀ m : ℤ,
        ‖if m ∉ S_box then gmHhat τ ((m : ℝ) * (N : ℝ)) else 0‖ ≤
          if m ≠ 0 then (C_xj * (2 : ℝ) ^ j₁ / T ^ (10 : ℝ)) * (1 / ((m : ℝ) ^ 2)) else 0 := by
      intro m
      by_cases hm : m ∈ S_box
      · simp only [hm, not_true_eq_false, ↓reduceIte, norm_zero]
        split_ifs <;> positivity
      · have hne0 : m ≠ 0 := fun h => hm (h ▸ h0_in)
        simp only [hm, not_false_eq_true, ↓reduceIte, hne0, ne_eq]
        have hm_gt : (M_max : ℝ) < |(m : ℝ)| := by
          have : ¬ (-(M_max : ℤ) ≤ m ∧ m ≤ (M_max : ℤ)) := by simpa [S_box, Finset.mem_Icc] using hm
          have habs_int : (M_max : ℤ) < |m| := by
            rcases lt_or_ge m (-(M_max : ℤ)) with h1 | h1
            · rw [abs_of_neg (by omega)]; omega
            · have h2 : (M_max : ℤ) < m := by omega
              rw [abs_of_pos (by omega)]; exact h2
          exact_mod_cast habs_int
        have hM_ge : T ^ (1 + η) / (N : ℝ) ≤ (M_max : ℝ) := by
          dsimp [M_max]
          have h1 : T ^ (1 + η) / (N : ℝ) ≤ (Nat.ceil (T ^ (1 + η) / (N : ℝ)) : ℝ) := Nat.le_ceil _
          push_cast; linarith
        have hmN_gt : T ^ (1 + η) < |(m : ℝ)| * (N : ℝ) := by
          have h1 : T ^ (1 + η) / (N : ℝ) < |(m : ℝ)| := lt_of_le_of_lt hM_ge hm_gt
          exact (div_lt_iff₀ hN_pos).mp h1
        have hmN_ne : (m : ℝ) * (N : ℝ) ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hne0) hN_pos.ne'
        have hdec := hHxj_dec τ ((m : ℝ) * (N : ℝ)) hmN_ne
        rw [abs_mul, abs_of_pos hN_pos] at hdec
        have h1τ : 1 + |τ| ≤ 2 * T := by linarith
        have hj1_split : j₁ = (j₁ - 2) + 2 := by dsimp [j₁]; omega
        have hnum_le : (1 + |τ|) ^ j₁ ≤ (2 : ℝ) ^ j₁ * T ^ j₁ := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1τ j₁
        have hden_ge : (T ^ (1 + η)) ^ (j₁ - 2) * ((m : ℝ) ^ 2 * (N : ℝ) ^ 2) ≤
            (|(m : ℝ)| * (N : ℝ)) ^ j₁ := by
          conv_rhs => rw [hj1_split, pow_add]
          have h1 : (T ^ (1 + η)) ^ (j₁ - 2) ≤ (|(m : ℝ)| * (N : ℝ)) ^ (j₁ - 2) :=
            pow_le_pow_left₀ (by positivity) hmN_gt.le (j₁ - 2)
          have h2 : (|(m : ℝ)| * (N : ℝ)) ^ 2 = (m : ℝ) ^ 2 * (N : ℝ) ^ 2 := by
            rw [mul_pow, sq_abs]
          rw [h2]
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
        have hT_cancel : T ^ j₁ / ((T ^ (1 + η)) ^ (j₁ - 2) * (N : ℝ) ^ 2) ≤ 1 / T ^ (10 : ℝ) := by
          have hT_pow1 : (T ^ (1 + η)) ^ (j₁ - 2) = T ^ ((j₁ - 2 : ℕ) : ℝ) * T ^ (((j₁ - 2 : ℕ) : ℝ) * η) := by
            rw [← Real.rpow_natCast (T ^ (1 + η)), ← Real.rpow_mul hT_pos.le,
              show (1 + η) * ((j₁ - 2 : ℕ) : ℝ) = ((j₁ - 2 : ℕ) : ℝ) + ((j₁ - 2 : ℕ) : ℝ) * η by ring,
              Real.rpow_add hT_pos]
          have hT_pow2 : T ^ j₁ = T ^ ((j₁ - 2 : ℕ) : ℝ) * T ^ (2 : ℝ) := by
            conv_lhs => rw [hj1_split]
            rw [pow_add, Real.rpow_natCast, Real.rpow_two]
          have hT12 : T ^ (12 : ℝ) ≤ T ^ (((j₁ - 2 : ℕ) : ℝ) * η) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hj₁_ge
          have hN2_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
          have hT10_eq : T ^ (2 : ℝ) * T ^ (10 : ℝ) = T ^ (12 : ℝ) := by
            rw [← Real.rpow_add hT_pos]; congr 1; norm_num
          rw [hT_pow1, hT_pow2, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          calc T ^ ((j₁ - 2 : ℕ) : ℝ) * T ^ (2 : ℝ) * T ^ (10 : ℝ)
              = T ^ ((j₁ - 2 : ℕ) : ℝ) * T ^ (12 : ℝ) * 1 := by rw [← hT10_eq]; ring
            _ ≤ T ^ ((j₁ - 2 : ℕ) : ℝ) * T ^ (((j₁ - 2 : ℕ) : ℝ) * η) * (N : ℝ) ^ 2 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hT12 (by positivity)) hN2_ge1 zero_le_one (by positivity)
        calc ‖gmHhat τ ((m : ℝ) * (N : ℝ))‖
            ≤ C_xj * (1 + |τ|) ^ j₁ / (|(m : ℝ)| * (N : ℝ)) ^ j₁ := hdec
          _ ≤ C_xj * ((2 : ℝ) ^ j₁ * T ^ j₁) / ((T ^ (1 + η)) ^ (j₁ - 2) * ((m : ℝ) ^ 2 * (N : ℝ) ^ 2)) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum_le hCxj.le) (by positivity) hden_ge
          _ = C_xj * (2 : ℝ) ^ j₁ * (T ^ j₁ / ((T ^ (1 + η)) ^ (j₁ - 2) * (N : ℝ) ^ 2)) * (1 / (m : ℝ) ^ 2) := by
              ring
          _ ≤ C_xj * (2 : ℝ) ^ j₁ * (1 / T ^ (10 : ℝ)) * (1 / (m : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT_cancel (by positivity)) (by positivity)
          _ = (C_xj * (2 : ℝ) ^ j₁ / T ^ (10 : ℝ)) * (1 / (m : ℝ) ^ 2) := by ring
    have htsum_bd : ‖∑' m : ℤ, if m ∉ S_box then gmHhat τ ((m : ℝ) * (N : ℝ)) else 0‖ ≤
        C_tail1 / T ^ (10 : ℝ) := by
      calc _ ≤ ∑' m : ℤ, ‖if m ∉ S_box then gmHhat τ ((m : ℝ) * (N : ℝ)) else 0‖ :=
            norm_tsum_le_tsum_norm hsum_out.norm
        _ ≤ ∑' m : ℤ, (if m ≠ 0 then (C_xj * (2 : ℝ) ^ j₁ / T ^ (10 : ℝ)) * (1 / ((m : ℝ) ^ 2)) else 0) :=
            hsum_out.norm.tsum_le_tsum hterm_bd hdom_summ
        _ = (C_xj * (2 : ℝ) ^ j₁ / T ^ (10 : ℝ)) * ∑' m : ℤ, if m ≠ 0 then (1 : ℝ) / ((m : ℝ) ^ 2) else 0 := by
            rw [← tsum_mul_left]; congr 1; ext m; split_ifs <;> ring
        _ ≤ (C_xj * (2 : ℝ) ^ j₁ / T ^ (10 : ℝ)) * 4 :=
            mul_le_mul_of_nonneg_left ts_tsum_inv_int_sq_le (by positivity)
        _ = C_tail1 / T ^ (10 : ℝ) := by dsimp [C_tail1]; ring
    calc (N : ℝ) * ‖∑' m : ℤ, if m ∉ S_box then gmHhat τ ((m : ℝ) * (N : ℝ)) else 0‖
        ≤ (N : ℝ) * (C_tail1 / T ^ (10 : ℝ)) := mul_le_mul_of_nonneg_left htsum_bd hN_pos.le
      _ = C_tail1 * (N : ℝ) / T ^ (10 : ℝ) := by ring
  have hS3_tr_eq :
      Finset.sum Finset.univ (fun i : Fin R =>
        Finset.sum Finset.univ (fun j : Fin R =>
          Finset.sum Finset.univ (fun k : Fin R =>
            Q_tr (t i - t j) * Q_tr (t j - t k) * Q_tr (t k - t i)))) =
      gmS3Trunc N M_max t := by
    dsimp [Q_tr, S_box, gmS3Trunc, gmIm]
    have hprod : ∀ i j k : Fin R,
        ((N : ℂ) * Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ))
          (fun m₁ => if m₁ ≠ 0 then gmHhat (t i - t j) ((m₁ : ℝ) * (N : ℝ)) else 0)) *
        ((N : ℂ) * Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ))
          (fun m₂ => if m₂ ≠ 0 then gmHhat (t j - t k) ((m₂ : ℝ) * (N : ℝ)) else 0)) *
        ((N : ℂ) * Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ))
          (fun m₃ => if m₃ ≠ 0 then gmHhat (t k - t i) ((m₃ : ℝ) * (N : ℝ)) else 0)) =
        Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)) (fun m₁ =>
          Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)) (fun m₂ =>
            Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)) (fun m₃ =>
              if m₁ ≠ 0 ∧ m₂ ≠ 0 ∧ m₃ ≠ 0 then
                ((N : ℂ) ^ 3) * (gmHhat (t i - t j) ((m₁ : ℝ) * (N : ℝ)) *
                  gmHhat (t j - t k) ((m₂ : ℝ) * (N : ℝ)) *
                  gmHhat (t k - t i) ((m₃ : ℝ) * (N : ℝ)))
              else 0))) := by
      intro i j k
      have hpull :
          ((N : ℂ) * Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ))
            (fun m₁ => if m₁ ≠ 0 then gmHhat (t i - t j) ((m₁ : ℝ) * (N : ℝ)) else 0)) *
          ((N : ℂ) * Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ))
            (fun m₂ => if m₂ ≠ 0 then gmHhat (t j - t k) ((m₂ : ℝ) * (N : ℝ)) else 0)) *
          ((N : ℂ) * Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ))
            (fun m₃ => if m₃ ≠ 0 then gmHhat (t k - t i) ((m₃ : ℝ) * (N : ℝ)) else 0)) =
          ((N : ℂ) ^ 3) *
            ((Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ))
              (fun m₁ => if m₁ ≠ 0 then gmHhat (t i - t j) ((m₁ : ℝ) * (N : ℝ)) else 0)) *
             (Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ))
              (fun m₂ => if m₂ ≠ 0 then gmHhat (t j - t k) ((m₂ : ℝ) * (N : ℝ)) else 0)) *
             (Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ))
              (fun m₃ => if m₃ ≠ 0 then gmHhat (t k - t i) ((m₃ : ℝ) * (N : ℝ)) else 0))) := by ring
      rw [hpull]
      calc ((N : ℂ) ^ 3) *
            ((Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ))
              (fun m₁ => if m₁ ≠ 0 then gmHhat (t i - t j) ((m₁ : ℝ) * (N : ℝ)) else 0)) *
             (Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ))
              (fun m₂ => if m₂ ≠ 0 then gmHhat (t j - t k) ((m₂ : ℝ) * (N : ℝ)) else 0)) *
             (Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ))
              (fun m₃ => if m₃ ≠ 0 then gmHhat (t k - t i) ((m₃ : ℝ) * (N : ℝ)) else 0)))
          = Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)) (fun m₁ =>
              ((N : ℂ) ^ 3) * (((if m₁ ≠ 0 then gmHhat (t i - t j) ((m₁ : ℝ) * (N : ℝ)) else 0) *
                Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ))
                  (fun m₂ => if m₂ ≠ 0 then gmHhat (t j - t k) ((m₂ : ℝ) * (N : ℝ)) else 0)) *
                Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ))
                  (fun m₃ => if m₃ ≠ 0 then gmHhat (t k - t i) ((m₃ : ℝ) * (N : ℝ)) else 0))) := by
            rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        _ = Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)) (fun m₁ =>
              Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)) (fun m₂ =>
                ((N : ℂ) ^ 3) * (((if m₁ ≠ 0 then gmHhat (t i - t j) ((m₁ : ℝ) * (N : ℝ)) else 0) *
                  (if m₂ ≠ 0 then gmHhat (t j - t k) ((m₂ : ℝ) * (N : ℝ)) else 0)) *
                  Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ))
                    (fun m₃ => if m₃ ≠ 0 then gmHhat (t k - t i) ((m₃ : ℝ) * (N : ℝ)) else 0)))) := by
            refine Finset.sum_congr rfl fun m₁ _ => ?_
            rw [Finset.mul_sum (a := if m₁ ≠ 0 then gmHhat (t i - t j) ((m₁ : ℝ) * (N : ℝ)) else 0),
              Finset.sum_mul, Finset.mul_sum]
        _ = _ := by
            refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m₃ _ => ?_
            by_cases h1 : m₁ ≠ 0 <;> by_cases h2 : m₂ ≠ 0 <;> by_cases h3 : m₃ ≠ 0 <;> simp [h1, h2, h3]
    simp_rw [hprod]
    -- Swap the 3 Fin R sums inside the 3 Finset.Icc sums
    have hswap3 : ∀ (f : Fin R → Fin R → Fin R → ℤ → ℤ → ℤ → ℂ),
        Finset.sum Finset.univ (fun i => Finset.sum Finset.univ (fun j => Finset.sum Finset.univ (fun k =>
          Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)) (fun m₁ =>
            Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)) (fun m₂ =>
              Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)) (fun m₃ => f i j k m₁ m₂ m₃)))))) =
        Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)) (fun m₁ =>
          Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)) (fun m₂ =>
            Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)) (fun m₃ =>
              Finset.sum Finset.univ (fun i => Finset.sum Finset.univ (fun j =>
                Finset.sum Finset.univ (fun k => f i j k m₁ m₂ m₃)))))) := by
      intro f
      have hs1 : ∀ (A : Finset (Fin R)) (B : Finset ℤ) (g : Fin R → ℤ → ℂ),
          Finset.sum A (fun i => Finset.sum B (fun m => g i m)) =
          Finset.sum B (fun m => Finset.sum A (fun i => g i m)) := fun _ _ _ => Finset.sum_comm
      calc _ = Finset.sum Finset.univ (fun i => Finset.sum Finset.univ (fun j =>
              Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)) (fun m₁ =>
                Finset.sum Finset.univ (fun k =>
                  Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)) (fun m₂ =>
                    Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)) (fun m₃ => f i j k m₁ m₂ m₃)))))) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = Finset.sum Finset.univ (fun i =>
              Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)) (fun m₁ =>
                Finset.sum Finset.univ (fun j => Finset.sum Finset.univ (fun k =>
                  Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)) (fun m₂ =>
                    Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)) (fun m₃ => f i j k m₁ m₂ m₃)))))) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)) (fun m₁ =>
              Finset.sum Finset.univ (fun i => Finset.sum Finset.univ (fun j => Finset.sum Finset.univ (fun k =>
                Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)) (fun m₂ =>
                  Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)) (fun m₃ => f i j k m₁ m₂ m₃)))))) :=
            Finset.sum_comm
        _ = Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)) (fun m₁ =>
              Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)) (fun m₂ =>
                Finset.sum Finset.univ (fun i => Finset.sum Finset.univ (fun j => Finset.sum Finset.univ (fun k =>
                  Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)) (fun m₃ => f i j k m₁ m₂ m₃)))))) := by
            refine Finset.sum_congr rfl fun m₁ _ => ?_
            calc _ = Finset.sum Finset.univ (fun i => Finset.sum Finset.univ (fun j =>
                    Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)) (fun m₂ =>
                      Finset.sum Finset.univ (fun k =>
                        Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)) (fun m₃ => f i j k m₁ m₂ m₃))))) :=
                  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
              _ = Finset.sum Finset.univ (fun i =>
                    Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)) (fun m₂ =>
                      Finset.sum Finset.univ (fun j => Finset.sum Finset.univ (fun k =>
                        Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)) (fun m₃ => f i j k m₁ m₂ m₃))))) :=
                  Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = _ := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
            calc _ = Finset.sum Finset.univ (fun i => Finset.sum Finset.univ (fun j =>
                    Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)) (fun m₃ =>
                      Finset.sum Finset.univ (fun k => f i j k m₁ m₂ m₃)))) :=
                  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
              _ = Finset.sum Finset.univ (fun i =>
                    Finset.sum (Finset.Icc (-(M_max : ℤ)) (M_max : ℤ)) (fun m₃ =>
                      Finset.sum Finset.univ (fun j => Finset.sum Finset.univ (fun k => f i j k m₁ m₂ m₃)))) :=
                  Finset.sum_congr rfl fun i _ => Finset.sum_comm
              _ = _ := Finset.sum_comm
    rw [hswap3]
    refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ =>
      Finset.sum_congr rfl fun m₃ _ => ?_
    by_cases h : m₁ ≠ 0 ∧ m₂ ≠ 0 ∧ m₃ ≠ 0
    · simp_rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
    · simp_rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)]
      simp
  have hS3_diff : ‖S3f - gmS3Trunc N M_max t‖ ≤ C_S3_tail * (N : ℝ) ^ 3 := by
    rw [← hS3_tr_eq]
    dsimp [S3f]
    simp_rw [← Finset.sum_sub_distrib]
    have hterm_bd : ∀ i j k : Fin R,
        ‖Q (t i - t j) * Q (t j - t k) * Q (t k - t i) -
          Q_tr (t i - t j) * Q_tr (t j - t k) * Q_tr (t k - t i)‖ ≤
          3 * (25 + 5 * C_tail1 + C_tail1 ^ 2) * C_tail1 * (N : ℝ) ^ 3 / T ^ (10 : ℝ) := by
      intro i j k
      have hτ1 : |t i - t j| ≤ T :=
        abs_le.mpr ⟨by linarith [(hI i).1, (hI j).2], by linarith [(hI i).2, (hI j).1]⟩
      have hτ2 : |t j - t k| ≤ T :=
        abs_le.mpr ⟨by linarith [(hI j).1, (hI k).2], by linarith [(hI j).2, (hI k).1]⟩
      have hτ3 : |t k - t i| ≤ T :=
        abs_le.mpr ⟨by linarith [(hI k).1, (hI i).2], by linarith [(hI k).2, (hI i).1]⟩
      have hT10_ge1 : (1 : ℝ) ≤ T ^ (10 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have hQtr_le : ∀ τ : ℝ, |τ| ≤ T → ‖Q_tr τ‖ ≤ (5 + C_tail1) * (N : ℝ) := fun τ hτ => by
        have h1 : Q_tr τ = Q τ - Q_tl τ := by linear_combination -(hQ_split τ)
        rw [h1]
        have htl := hQtl_bd τ hτ
        have htl' : C_tail1 * (N : ℝ) / T ^ (10 : ℝ) ≤ C_tail1 * (N : ℝ) :=
          div_le_self (by positivity) hT10_ge1
        calc ‖Q τ - Q_tl τ‖ ≤ ‖Q τ‖ + ‖Q_tl τ‖ := norm_sub_le _ _
          _ ≤ 5 * (N : ℝ) + C_tail1 * (N : ℝ) := by linarith [hQ_triv τ]
          _ = (5 + C_tail1) * (N : ℝ) := by ring
      have htele : Q (t i - t j) * Q (t j - t k) * Q (t k - t i) -
          Q_tr (t i - t j) * Q_tr (t j - t k) * Q_tr (t k - t i) =
          Q_tl (t i - t j) * Q (t j - t k) * Q (t k - t i) +
          Q_tr (t i - t j) * Q_tl (t j - t k) * Q (t k - t i) +
          Q_tr (t i - t j) * Q_tr (t j - t k) * Q_tl (t k - t i) := by
        rw [hQ_split (t i - t j), hQ_split (t j - t k), hQ_split (t k - t i)]; ring
      rw [htele]
      have h1 : ‖Q_tl (t i - t j) * Q (t j - t k) * Q (t k - t i)‖ ≤
          25 * C_tail1 * (N : ℝ) ^ 3 / T ^ (10 : ℝ) := by
        rw [norm_mul, norm_mul]
        calc _ ≤ (C_tail1 * (N : ℝ) / T ^ (10 : ℝ)) * (5 * (N : ℝ)) * (5 * (N : ℝ)) :=
              mul_le_mul (mul_le_mul (hQtl_bd _ hτ1) (hQ_triv _) (norm_nonneg _) (by positivity))
                (hQ_triv _) (norm_nonneg _) (by positivity)
          _ = 25 * C_tail1 * (N : ℝ) ^ 3 / T ^ (10 : ℝ) := by ring
      have h2 : ‖Q_tr (t i - t j) * Q_tl (t j - t k) * Q (t k - t i)‖ ≤
          (25 + 5 * C_tail1) * C_tail1 * (N : ℝ) ^ 3 / T ^ (10 : ℝ) := by
        rw [norm_mul, norm_mul]
        calc _ ≤ ((5 + C_tail1) * (N : ℝ)) * (C_tail1 * (N : ℝ) / T ^ (10 : ℝ)) * (5 * (N : ℝ)) :=
              mul_le_mul (mul_le_mul (hQtr_le _ hτ1) (hQtl_bd _ hτ2) (norm_nonneg _) (by positivity))
                (hQ_triv _) (norm_nonneg _) (by positivity)
          _ = (25 + 5 * C_tail1) * C_tail1 * (N : ℝ) ^ 3 / T ^ (10 : ℝ) := by ring
      have h3 : ‖Q_tr (t i - t j) * Q_tr (t j - t k) * Q_tl (t k - t i)‖ ≤
          (25 + 10 * C_tail1 + C_tail1 ^ 2) * C_tail1 * (N : ℝ) ^ 3 / T ^ (10 : ℝ) := by
        rw [norm_mul, norm_mul]
        calc _ ≤ ((5 + C_tail1) * (N : ℝ)) * ((5 + C_tail1) * (N : ℝ)) *
                (C_tail1 * (N : ℝ) / T ^ (10 : ℝ)) :=
              mul_le_mul (mul_le_mul (hQtr_le _ hτ1) (hQtr_le _ hτ2) (norm_nonneg _) (by positivity))
                (hQtl_bd _ hτ3) (norm_nonneg _) (by positivity)
          _ = (25 + 10 * C_tail1 + C_tail1 ^ 2) * C_tail1 * (N : ℝ) ^ 3 / T ^ (10 : ℝ) := by ring
      have htri1 := norm_add_le
        (Q_tl (t i - t j) * Q (t j - t k) * Q (t k - t i))
        (Q_tr (t i - t j) * Q_tl (t j - t k) * Q (t k - t i))
      have htri2 := norm_add_le
        (Q_tl (t i - t j) * Q (t j - t k) * Q (t k - t i) +
          Q_tr (t i - t j) * Q_tl (t j - t k) * Q (t k - t i))
        (Q_tr (t i - t j) * Q_tr (t j - t k) * Q_tl (t k - t i))
      have hcoef : (25 + (25 + 5 * C_tail1) + (25 + 10 * C_tail1 + C_tail1 ^ 2)) ≤
          3 * (25 + 5 * C_tail1 + C_tail1 ^ 2) := by nlinarith
      have hcomb := mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ C_tail1 * (N : ℝ) ^ 3 / T ^ (10 : ℝ))
      have hsum_eq : 25 * C_tail1 * (N : ℝ) ^ 3 / T ^ (10 : ℝ) +
          (25 + 5 * C_tail1) * C_tail1 * (N : ℝ) ^ 3 / T ^ (10 : ℝ) +
          (25 + 10 * C_tail1 + C_tail1 ^ 2) * C_tail1 * (N : ℝ) ^ 3 / T ^ (10 : ℝ) =
          (25 + (25 + 5 * C_tail1) + (25 + 10 * C_tail1 + C_tail1 ^ 2)) *
            (C_tail1 * (N : ℝ) ^ 3 / T ^ (10 : ℝ)) := by ring
      have hrhs_eq : 3 * (25 + 5 * C_tail1 + C_tail1 ^ 2) *
          (C_tail1 * (N : ℝ) ^ 3 / T ^ (10 : ℝ)) =
          3 * (25 + 5 * C_tail1 + C_tail1 ^ 2) * C_tail1 * (N : ℝ) ^ 3 / T ^ (10 : ℝ) := by ring
      linarith
    calc _ ≤ Finset.sum Finset.univ (fun i : Fin R =>
            Finset.sum Finset.univ (fun j : Fin R =>
              Finset.sum Finset.univ (fun k : Fin R =>
                ‖Q (t i - t j) * Q (t j - t k) * Q (t k - t i) -
                  Q_tr (t i - t j) * Q_tr (t j - t k) * Q_tr (t k - t i)‖))) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _))
      _ ≤ Finset.sum Finset.univ (fun _ : Fin R =>
            Finset.sum Finset.univ (fun _ : Fin R =>
              Finset.sum Finset.univ (fun _ : Fin R =>
                3 * (25 + 5 * C_tail1 + C_tail1 ^ 2) * C_tail1 * (N : ℝ) ^ 3 / T ^ (10 : ℝ)))) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum fun k _ => hterm_bd i j k
      _ = 3 * (25 + 5 * C_tail1 + C_tail1 ^ 2) * C_tail1 * (N : ℝ) ^ 3 *
            ((R : ℝ) ^ 3 / T ^ (10 : ℝ)) := by simp [nsmul_eq_mul]; ring
      _ ≤ 3 * (25 + 5 * C_tail1 + C_tail1 ^ 2) * C_tail1 * (N : ℝ) ^ 3 * 8 :=
          mul_le_mul_of_nonneg_left hR3_T10 (by positivity)
      _ = C_S3_tail * (N : ℝ) ^ 3 := by dsimp [C_S3_tail]; ring
  -- Step 9: Combine all pieces!
  have hdiff_bd : ((H ^ 3).trace).re - ((H.trace).re) ^ 3 / (R : ℝ) ^ 2 ≤
      (C_I0 + 3 * C_S1 + 3 * C_S2_off + C_S3_tail) * (N : ℝ) ^ 3 +
      (3 * C_S2_diag) * (N : ℝ) ^ (10 * η) * ((R : ℝ) ^ 2 * (N : ℝ) ^ 2) +
      ‖gmS3Trunc N M_max t‖ := by
    rw [htrH_cube_div, ← Complex.sub_re]
    have hle_norm : ((H ^ 3).trace - (R : ℂ) * gmSmoothW N 0 ^ 3).re ≤
        ‖(H ^ 3).trace - (R : ℂ) * gmSmoothW N 0 ^ 3‖ := Complex.re_le_norm _
    have hsplit_diff : (H ^ 3).trace - (R : ℂ) * gmSmoothW N 0 ^ 3 =
        (I0 - (R : ℂ) * gmSmoothW N 0 ^ 3) + 3 * S1p + 3 * S2p +
        (S3f - gmS3Trunc N M_max t) + gmS3Trunc N M_max t := by
      rw [htrH3_split]; ring
    rw [hsplit_diff] at hle_norm ⊢
    have htri : ‖(I0 - (R : ℂ) * gmSmoothW N 0 ^ 3) + 3 * S1p + 3 * S2p +
          (S3f - gmS3Trunc N M_max t) + gmS3Trunc N M_max t‖ ≤
        ‖I0 - (R : ℂ) * gmSmoothW N 0 ^ 3‖ + 3 * ‖S1p‖ + 3 * ‖S2p‖ +
        ‖S3f - gmS3Trunc N M_max t‖ + ‖gmS3Trunc N M_max t‖ := by
      have h1 := norm_add_le ((I0 - (R : ℂ) * gmSmoothW N 0 ^ 3) + 3 * S1p + 3 * S2p +
        (S3f - gmS3Trunc N M_max t)) (gmS3Trunc N M_max t)
      have h2 := norm_add_le ((I0 - (R : ℂ) * gmSmoothW N 0 ^ 3) + 3 * S1p + 3 * S2p)
        (S3f - gmS3Trunc N M_max t)
      have h3 := norm_add_le ((I0 - (R : ℂ) * gmSmoothW N 0 ^ 3) + 3 * S1p) (3 * S2p)
      have h4 := norm_add_le (I0 - (R : ℂ) * gmSmoothW N 0 ^ 3) (3 * S1p)
      rw [norm_mul, Complex.norm_ofNat] at h3 h4
      linarith
    linarith
  have hC_ge : 4 * (C_I0 + 3 * C_S1 + 3 * C_S2_off + 3 * C_S2_diag + C_S3_tail) + 220 ≤ C :=
    le_max_left _ _
  have hS3_le : ‖gmS3Trunc N M_max t‖ ≤ (N : ℝ) ^ (10 * η) * ‖gmS3Trunc N M_max t‖ := by
    nlinarith [norm_nonneg (gmS3Trunc N M_max t)]
  have hN3_le : (N : ℝ) ^ 3 ≤ (N : ℝ) ^ (10 * η) * (N : ℝ) ^ 3 := by
    nlinarith [pow_pos hN_pos 3]
  have hC_ge4 : 4 ≤ C := by
    have : 0 ≤ 4 * (C_I0 + 3 * C_S1 + 3 * C_S2_off + 3 * C_S2_diag + C_S3_tail) := by positivity
    linarith
  have hterm1 : (4 * (C_I0 + 3 * C_S1 + 3 * C_S2_off + C_S3_tail) + 216) * (N : ℝ) ^ 3 ≤
      C * (N : ℝ) ^ (10 * η) * (N : ℝ) ^ 3 := by
    have ha : 4 * (C_I0 + 3 * C_S1 + 3 * C_S2_off + C_S3_tail) + 216 ≤ C := by
      have : 0 ≤ 12 * C_S2_diag := by positivity
      linarith
    have hb := mul_le_mul ha hN3_le (by positivity) (by positivity)
    linarith
  have hterm2 : (4 * (3 * C_S2_diag)) * (N : ℝ) ^ (10 * η) * ((R : ℝ) ^ 2 * (N : ℝ) ^ 2) ≤
      C * (N : ℝ) ^ (10 * η) * ((R : ℝ) ^ 2 * (N : ℝ) ^ 2) := by
    have ha : 4 * (3 * C_S2_diag) ≤ C := by
      have : 0 ≤ 4 * (C_I0 + 3 * C_S1 + 3 * C_S2_off + C_S3_tail) + 220 := by positivity
      linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity)) (by positivity)
  have hterm3 : 4 * ‖gmS3Trunc N M_max t‖ ≤ C * (N : ℝ) ^ (10 * η) * ‖gmS3Trunc N M_max t‖ := by
    have hb := mul_le_mul hC_ge4 hS3_le (norm_nonneg _) (by positivity)
    linarith
  linarith


end
end GMProof
