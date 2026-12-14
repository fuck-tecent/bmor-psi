import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.SieveAsymptoticPart1
namespace Conjectures.Goldbach.Maynard11over21
open Finset Filter
open scoped BigOperators Classical
noncomputable section
lemma h5SieveAsymptotic_sep_prod2_Icc_le
    (B₀ : ℕ) (a : ℤ) (A c₂ : ℝ) (hA : 0 < A) (hc2 : 0 < c₂) :
    let C_K : ℕ := ⌈2 * A + (2 : ℝ) ^ (4 * B₀ + 4) + 300⌉₊
    ∃ C_err : ℝ, 0 < C_err ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ A_sc B_sc C_box : ℝ) (L U : ℕ) (f : ℕ → ℕ → ℂ),
        x₀ ≤ x → 1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) →
        1 ≤ A_sc → x ^ ((1 : ℝ) / 10) ≤ B_sc → A_sc * B_sc ≤ c₂ * x →
        1 ≤ L → 0 ≤ C_box →
        (∀ u ∈ dyadicIoc A_sc, ∀ v ∈ dyadicIoc B_sc, ‖f u v‖ ≤ ((u * v).divisors.card : ℝ) ^ B₀) →
        (∀ (A₁ A₂ B₁ B₂ : ℕ),
          ⌊A_sc⌋₊ < A₁ → A₂ ≤ ⌊2 * A_sc⌋₊ →
          ⌊B_sc⌋₊ < B₁ → B₂ ≤ ⌊2 * B_sc⌋₊ →
          ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖∑ u ∈ Finset.Icc A₁ A₂, ∑ v ∈ Finset.Icc B₁ B₂, f u v * apWeightC a (q₁ * q₂) (u * v)‖ ≤
            C_box * x / (Real.log x) ^ (A + (2 * C_K : ℝ))) →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ u ∈ dyadicIoc A_sc, ∑ v ∈ dyadicIoc B_sc,
              if u * v ∈ Finset.Icc L U then f u v * apWeightC a (q₁ * q₂) (u * v) else 0‖ ≤
          (C_err + C_box) * x / (Real.log x) ^ A := by
  intro C_K
  obtain ⟨C_err, hCerrPos, x₁, hx1_16, hSep⟩ := separation_monomial_apC (r := 2) B₀ 64 a A c₂ hA hc2
  have hEv : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ C_K ≤ x ^ ((1 : ℝ) / 10) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (C_K : ℝ) (by norm_num : (0 : ℝ) < 1 / 10)).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [ho, eventually_ge_atTop (16 : ℝ)] with x hx hx16
    have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
    simpa only [Real.norm_eq_abs, Real.rpow_natCast, abs_of_nonneg (pow_nonneg hlogPos.le C_K),
      abs_of_nonneg (Real.rpow_nonneg (by linarith only [hx16] : 0 ≤ x) _), one_mul] using hx
  obtain ⟨x₂, hx₂⟩ := eventually_atTop.mp hEv
  refine ⟨C_err, hCerrPos, max x₁ x₂, hx1_16.trans (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ A_sc B_sc C_box L U f hx hQ1 hQ2 hQ34 hA1 hB10 hProd hL1 hCboxNn hBd hBox
  have hx1 : x₁ ≤ x := (le_max_left _ _).trans hx
  have hx16 : 16 ≤ x := hx1_16.trans hx1
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hB1 : 1 ≤ B_sc := (Real.one_le_rpow (by linarith only [hx16]) (by norm_num)).trans hB10
  let N : Fin 2 → ℝ := ![A_sc, B_sc]
  let cUp : MonomialConstraint 2 := ⟨![1, 1], (U : ℝ), false, 1, by norm_num⟩
  let cLo : MonomialConstraint 2 := ⟨![-1, -1], ((L : ℝ))⁻¹, false, 1, by norm_num⟩
  let constraints : List (MonomialConstraint 2) := [cUp, cLo]
  let α : (Fin 2 → ℕ) → ℂ := fun n => f (n 0) (n 1)
  have hN1 : ∀ i : Fin 2, 1 ≤ N i := fun i => by fin_cases i <;> assumption
  have hNprod : (∏ i : Fin 2, N i) ≤ c₂ * x := by simpa [N, Fin.prod_univ_two] using hProd
  have hWsum : (constraints.map MonomialConstraint.sepWidth).sum ≤ 64 := by
    have h1 : cUp.sepWidth ≤ 32 := by dsimp [MonomialConstraint.sepWidth, cUp]; simp [Fin.sum_univ_two]; norm_num
    have h2 : cLo.sepWidth ≤ 32 := by dsimp [MonomialConstraint.sepWidth, cLo]; simp [Fin.sum_univ_two]; norm_num
    dsimp [constraints]; simp; omega
  have hPivot : ∀ c ∈ constraints, (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ N c.pivot := by
    intro c hc
    have hKle : (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ B_sc :=
      (Nat.floor_le (by positivity)).trans ((hx₂ x ((le_max_right _ _).trans hx)).trans hB10)
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact hKle
    · rcases List.mem_singleton.mp hc' with rfl; exact hKle
  have hαBd : ∀ n ∈ dyadicBox N, ‖α n‖ ≤ ((∏ i : Fin 2, n i).divisors.card : ℝ) ^ B₀ := fun n hn => by
    simpa [α, Fin.prod_univ_two] using hBd (n 0) (Fintype.mem_piFinset.mp hn 0) (n 1) (Fintype.mem_piFinset.mp hn 1)
  have hHoldsIff : ∀ n ∈ dyadicBox N, (∀ c ∈ constraints, c.holds n) ↔ n 0 * n 1 ∈ Finset.Icc L U := by
    intro n hn
    have h0pos : (0 : ℝ) < (n 0 : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 0)).1; exact_mod_cast (show 0 < n 0 by omega)
    have h1pos : (0 : ℝ) < (n 1 : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 1)).1; exact_mod_cast (show 0 < n 1 by omega)
    have hUp : cUp.holds n ↔ n 0 * n 1 ≤ U := by
      dsimp [MonomialConstraint.holds, cUp]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.rpow_one]
      exact_mod_cast Iff.rfl
    have hLo : cLo.holds n ↔ L ≤ n 0 * n 1 := by
      dsimp [MonomialConstraint.holds, cLo]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.rpow_neg_one, ← mul_inv]
      rw [inv_le_inv₀ (mul_pos h0pos h1pos) (by exact_mod_cast hL1)]
      exact_mod_cast Iff.rfl
    simp only [constraints, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Finset.mem_Icc, hUp, hLo]
    exact and_comm
  have hSumBox : ∀ q : ℕ,
      (∑ u ∈ dyadicIoc A_sc, ∑ v ∈ dyadicIoc B_sc,
        if u * v ∈ Finset.Icc L U then f u v * apWeightC a q (u * v) else 0) =
      ∑ n ∈ (dyadicBox N).filter (fun n => ∀ c ∈ constraints, c.holds n),
        α n * apWeightC a q (∏ i : Fin 2, n i) := fun q => by
    rw [Finset.sum_filter]
    let e : ℕ × ℕ ≃ (Fin 2 → ℕ) :=
      { toFun := fun t => ![t.1, t.2], invFun := fun n => (n 0, n 1),
        left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun n => by ext i; fin_cases i <;> rfl }
    have hEqProd : (∑ u ∈ dyadicIoc A_sc, ∑ v ∈ dyadicIoc B_sc,
        if u * v ∈ Finset.Icc L U then f u v * apWeightC a q (u * v) else 0) =
        ∑ t ∈ dyadicIoc A_sc ×ˢ dyadicIoc B_sc,
          if t.1 * t.2 ∈ Finset.Icc L U then f t.1 t.2 * apWeightC a q (t.1 * t.2) else 0 := by rw [Finset.sum_product]
    rw [hEqProd]
    refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
    · intro t ht; obtain ⟨hu, hv⟩ := Finset.mem_product.mp ht
      exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
    · intro n hn; exact ⟨e.symm n, Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hn 0, Fintype.mem_piFinset.mp hn 1⟩, e.apply_symm_apply n⟩
    · intro t ht
      have hmem : e.toFun t ∈ dyadicBox N := by
        obtain ⟨hu, hv⟩ := Finset.mem_product.mp ht; exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
      have hiff := hHoldsIff (e.toFun t) hmem
      simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.prod_univ_two, α] at hiff ⊢
      simp only [hiff]
  have hSepRes := hSep x Q₁ Q₂ N constraints α hx1 hQ1 hQ2 hQ34 hN1 hNprod hWsum hPivot hαBd
  simp_rw [hSumBox]
  refine hSepRes.trans ?_
  let K : ℕ := ⌊(Real.log x) ^ C_K⌋₊
  have hK1' : 1 ≤ K := Nat.le_floor (one_le_pow₀ (by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]))
  have hEachJ : ∀ j ∈ (Fintype.piFinset fun _ : Fin 2 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin 2, n i)‖) ≤
      C_box * x / (Real.log x) ^ (A + (2 * C_K : ℝ)) := by
    intro j hj
    have hjG := (Finset.mem_filter.mp hj).1
    let lo : Fin 2 → ℕ := fun i => ⌊N i⌋₊ + j i * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K + 1
    let hi : Fin 2 → ℕ := fun i => ⌊N i⌋₊ + (j i + 1) * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K
    have hIocEq : ∀ i : Fin 2, subIoc ⌊N i⌋₊ ⌊2 * N i⌋₊ K (j i) = Finset.Icc (lo i) (hi i) := fun i => by
      ext u; simp only [subIoc, lo, hi, Finset.mem_Ioc, Finset.mem_Icc]; omega
    have hHiLe : ∀ i : Fin 2, hi i ≤ ⌊2 * N i⌋₊ := fun i => by
      have hji : j i < K := Finset.mem_range.mp (Fintype.mem_piFinset.mp hjG i)
      have h1 : (j i + 1) * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K ≤ ⌊2 * N i⌋₊ - ⌊N i⌋₊ :=
        (Nat.div_le_div_right (Nat.mul_le_mul_right _ hji)).trans_eq (Nat.mul_div_cancel_left _ (by omega))
      have h2 : ⌊N i⌋₊ ≤ ⌊2 * N i⌋₊ := Nat.floor_mono (by linarith [hN1 i])
      dsimp [hi]; omega
    have hSubEq : ∀ q : ℕ,
        (∑ n ∈ subBox N K j, α n * apWeightC a q (∏ i : Fin 2, n i)) =
        ∑ u ∈ Finset.Icc (lo 0) (hi 0), ∑ v ∈ Finset.Icc (lo 1) (hi 1), f u v * apWeightC a q (u * v) := fun q => by
      let e : ℕ × ℕ ≃ (Fin 2 → ℕ) :=
        { toFun := fun t => ![t.1, t.2], invFun := fun n => (n 0, n 1),
          left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun n => by ext i; fin_cases i <;> rfl }
      symm
      rw [show (∑ u ∈ Finset.Icc (lo 0) (hi 0), ∑ v ∈ Finset.Icc (lo 1) (hi 1), f u v * apWeightC a q (u * v)) =
          ∑ t ∈ Finset.Icc (lo 0) (hi 0) ×ˢ Finset.Icc (lo 1) (hi 1), f t.1 t.2 * apWeightC a q (t.1 * t.2) by rw [Finset.sum_product]]
      refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
      · intro t ht; obtain ⟨hu, hv⟩ := Finset.mem_product.mp ht
        exact Fintype.mem_piFinset.mpr fun i => by rw [hIocEq i]; fin_cases i <;> assumption
      · intro n hn
        exact ⟨e.symm n, Finset.mem_product.mpr ⟨by simpa [e, hIocEq 0] using Fintype.mem_piFinset.mp hn 0,
          by simpa [e, hIocEq 1] using Fintype.mem_piFinset.mp hn 1⟩, e.apply_symm_apply n⟩
      · intro t _; simp [e, α, Fin.prod_univ_two]
    simp_rw [hSubEq]
    exact hBox (lo 0) (hi 0) (lo 1) (hi 1)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 0)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 1)
  have hCardG : (((Fintype.piFinset fun _ : Fin 2 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card : ℝ) ≤ (Real.log x) ^ (2 * C_K) := by
    have hc : ((Fintype.piFinset fun _ : Fin 2 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card ≤ K ^ 2 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Fintype.card_piFinset])
    calc _ ≤ (K : ℝ) ^ 2 := by exact_mod_cast hc
      _ ≤ ((Real.log x) ^ C_K) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg K) (Nat.floor_le (by positivity)) 2
      _ = (Real.log x) ^ (2 * C_K) := by rw [← pow_mul, mul_comm]
  have hSumGood :
      (∑ j ∈ (Fintype.piFinset fun _ : Fin 2 => Finset.range K).filter
          (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin 2, n i)‖) ≤
      C_box * x / (Real.log x) ^ A := by
    calc _ ≤ ∑ _j ∈ (Fintype.piFinset fun _ : Fin 2 => Finset.range K).filter
            (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
            (C_box * x / (Real.log x) ^ (A + (2 * C_K : ℝ))) := Finset.sum_le_sum hEachJ
      _ = (((Fintype.piFinset fun _ : Fin 2 => Finset.range K).filter
            (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card : ℝ) *
          (C_box * x / (Real.log x) ^ (A + (2 * C_K : ℝ))) := by simp
      _ ≤ (Real.log x) ^ (2 * C_K) * (C_box * x / (Real.log x) ^ (A + (2 * C_K : ℝ))) :=
        mul_le_mul_of_nonneg_right hCardG (by positivity)
      _ = C_box * x / (Real.log x) ^ A := by
        rw [Real.rpow_add hlogPos, show (2 : ℝ) * (C_K : ℝ) = ((2 * C_K : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
        field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', (pow_pos hlogPos (2 * C_K)).ne']
  linarith only [hSumGood, show C_err * x / (Real.log x) ^ A + C_box * x / (Real.log x) ^ A =
    (C_err + C_box) * x / (Real.log x) ^ A by ring]



lemma h5SieveAsymptotic_sep_prod3_le
    (B₀ : ℕ) (a : ℤ) (A c₂ : ℝ) (hA : 0 < A) (hc2 : 0 < c₂) :
    let C_K : ℕ := ⌈2 * A + (2 : ℝ) ^ (4 * B₀ + 6) + 300⌉₊
    ∃ C_err : ℝ, 0 < C_err ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ A_sc B_sc C_sc C_box y_lo : ℝ) (L U : ℕ) (checkY dropFirst : Bool) (f : ℕ → ℕ → ℕ → ℂ),
        x₀ ≤ x → 1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) →
        1 ≤ A_sc → 1 ≤ B_sc → x ^ ((1 : ℝ) / 10) ≤ C_sc → A_sc * B_sc * C_sc ≤ c₂ * x →
        1 ≤ L → 0 ≤ C_box →
        (checkY = true → 0 < y_lo ∧ x ^ ((1 : ℝ) / 300) ≤ max A_sc B_sc) →
        (∀ u ∈ dyadicIoc A_sc, ∀ v ∈ dyadicIoc B_sc, ∀ w ∈ dyadicIoc C_sc,
          ‖f u v w‖ ≤ ((u * v * w).divisors.card : ℝ) ^ B₀) →
        (∀ (A₁ A₂ B₁ B₂ C₁ C₂ : ℕ),
          ⌊A_sc⌋₊ < A₁ → A₂ ≤ ⌊2 * A_sc⌋₊ →
          ⌊B_sc⌋₊ < B₁ → B₂ ≤ ⌊2 * B_sc⌋₊ →
          ⌊C_sc⌋₊ < C₁ → C₂ ≤ ⌊2 * C_sc⌋₊ →
          ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖∑ u ∈ Finset.Icc A₁ A₂, ∑ v ∈ Finset.Icc B₁ B₂, ∑ w ∈ Finset.Icc C₁ C₂,
                f u v w * apWeightC a (q₁ * q₂) (u * v * w)‖ ≤
            C_box * x / (Real.log x) ^ (A + (3 * C_K : ℝ))) →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ u ∈ dyadicIoc A_sc, ∑ v ∈ dyadicIoc B_sc, ∑ w ∈ dyadicIoc C_sc,
              if (if checkY then y_lo < (u : ℝ) * (v : ℝ) else True) ∧
                 (if dropFirst then v * w else u * v * w) ∈ Finset.Icc L U
              then f u v w * apWeightC a (q₁ * q₂) (u * v * w) else 0‖ ≤
          (C_err + C_box) * x / (Real.log x) ^ A := by
  intro C_K
  obtain ⟨C_err, hCerrPos, x₁, hx1_16, hSep⟩ := separation_monomial_apC (r := 3) B₀ 120 a A c₂ hA hc2
  have hEv : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ C_K ≤ x ^ ((1 : ℝ) / 300) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (C_K : ℝ) (by norm_num : (0 : ℝ) < 1 / 300)).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [ho, eventually_ge_atTop (16 : ℝ)] with x hx hx16
    have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
    simpa only [Real.norm_eq_abs, Real.rpow_natCast, abs_of_nonneg (pow_nonneg hlogPos.le C_K),
      abs_of_nonneg (Real.rpow_nonneg (by linarith only [hx16] : 0 ≤ x) _), one_mul] using hx
  obtain ⟨x₂, hx₂⟩ := eventually_atTop.mp hEv
  refine ⟨C_err, hCerrPos, max x₁ x₂, hx1_16.trans (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ A_sc B_sc C_sc C_box y_lo L U checkY dropFirst f hx hQ1 hQ2 hQ34 hA1 hB1 hC10 hProd hL1 hCboxNn hCheckY hBd hBox
  have hx1 : x₁ ≤ x := (le_max_left _ _).trans hx
  have hx16 : 16 ≤ x := hx1_16.trans hx1
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hC1 : 1 ≤ C_sc := (Real.one_le_rpow (by linarith only [hx16]) (by norm_num)).trans hC10
  have hKle300 : (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ x ^ ((1 : ℝ) / 300) :=
    (Nat.floor_le (by positivity)).trans (hx₂ x ((le_max_right _ _).trans hx))
  have hKleC : (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ C_sc :=
    hKle300.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num)).trans hC10)
  let N : Fin 3 → ℝ := ![A_sc, B_sc, C_sc]
  let cUp : MonomialConstraint 3 := ⟨if dropFirst then ![0, 1, 1] else ![1, 1, 1], (U : ℝ), false, 2, by split_ifs <;> norm_num⟩
  let cLo : MonomialConstraint 3 := ⟨if dropFirst then ![0, -1, -1] else ![-1, -1, -1], ((L : ℝ))⁻¹, false, 2, by split_ifs <;> norm_num⟩
  let pivY : Fin 3 := if B_sc ≤ A_sc then 0 else 1
  let cY : MonomialConstraint 3 := ⟨![-1, -1, 0], y_lo⁻¹, true, pivY, by dsimp [pivY]; split_ifs <;> norm_num⟩
  let constraints : List (MonomialConstraint 3) := if checkY then [cY, cUp, cLo] else [cUp, cLo]
  let α : (Fin 3 → ℕ) → ℂ := fun n => f (n 0) (n 1) (n 2)
  have hN1 : ∀ i : Fin 3, 1 ≤ N i := fun i => by fin_cases i <;> assumption
  have hNprod : (∏ i : Fin 3, N i) ≤ c₂ * x := by simpa [N, Fin.prod_univ_three] using hProd
  have hWsum : (constraints.map MonomialConstraint.sepWidth).sum ≤ 120 := by
    have h1 : cUp.sepWidth ≤ 42 := by dsimp [MonomialConstraint.sepWidth, cUp]; split_ifs <;> (simp [Fin.sum_univ_three]; norm_num)
    have h2 : cLo.sepWidth ≤ 42 := by dsimp [MonomialConstraint.sepWidth, cLo]; split_ifs <;> (simp [Fin.sum_univ_three]; norm_num)
    have h3 : cY.sepWidth ≤ 32 := by
      dsimp [MonomialConstraint.sepWidth, cY, pivY]
      split_ifs <;> (simp [Fin.sum_univ_three]; norm_num)
    dsimp [constraints]; split_ifs <;> (simp; omega)
  have hPivot : ∀ c ∈ constraints, (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ N c.pivot := by
    intro c hc
    cases checkY
    · simp only [constraints, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> exact hKleC
    · obtain ⟨_, hMax300⟩ := hCheckY rfl
      simp only [constraints, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · dsimp [cY, pivY, N]; split_ifs with hBA
        · exact hKle300.trans ((max_eq_left hBA) ▸ hMax300)
        · exact hKle300.trans ((max_eq_right (le_of_not_ge hBA)) ▸ hMax300)
      · exact hKleC
      · exact hKleC
  have hαBd : ∀ n ∈ dyadicBox N, ‖α n‖ ≤ ((∏ i : Fin 3, n i).divisors.card : ℝ) ^ B₀ := fun n hn => by
    simpa [α, Fin.prod_univ_three] using hBd (n 0) (Fintype.mem_piFinset.mp hn 0)
      (n 1) (Fintype.mem_piFinset.mp hn 1) (n 2) (Fintype.mem_piFinset.mp hn 2)
  have hHoldsIff : ∀ n ∈ dyadicBox N, (∀ c ∈ constraints, c.holds n) ↔
      ((if checkY then y_lo < (n 0 : ℝ) * (n 1 : ℝ) else True) ∧
       (if dropFirst then n 1 * n 2 else n 0 * n 1 * n 2) ∈ Finset.Icc L U) := by
    intro n hn
    have h0pos : (0 : ℝ) < (n 0 : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 0)).1; exact_mod_cast (show 0 < n 0 by omega)
    have h1pos : (0 : ℝ) < (n 1 : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 1)).1; exact_mod_cast (show 0 < n 1 by omega)
    have h2pos : (0 : ℝ) < (n 2 : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 2)).1; exact_mod_cast (show 0 < n 2 by omega)
    have hUp : cUp.holds n ↔ (if dropFirst then n 1 * n 2 else n 0 * n 1 * n 2) ≤ U := by
      cases dropFirst
      · dsimp [MonomialConstraint.holds, cUp]
        simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.rpow_one]
        exact_mod_cast Iff.rfl
      · dsimp [MonomialConstraint.holds, cUp]
        simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.rpow_zero, Real.rpow_one, one_mul]
        exact_mod_cast Iff.rfl
    have hLo : cLo.holds n ↔ L ≤ (if dropFirst then n 1 * n 2 else n 0 * n 1 * n 2) := by
      cases dropFirst
      · dsimp [MonomialConstraint.holds, cLo]
        simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.rpow_neg_one, ← mul_inv]
        rw [inv_le_inv₀ (mul_pos (mul_pos h0pos h1pos) h2pos) (by exact_mod_cast hL1)]
        exact_mod_cast Iff.rfl
      · dsimp [MonomialConstraint.holds, cLo]
        simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.rpow_zero, Real.rpow_neg_one, one_mul, ← mul_inv]
        rw [inv_le_inv₀ (mul_pos h1pos h2pos) (by exact_mod_cast hL1)]
        exact_mod_cast Iff.rfl
    cases checkY
    · simp only [constraints, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, true_and, Finset.mem_Icc, hUp, hLo]
      exact and_comm
    · obtain ⟨hyPos, _⟩ := hCheckY rfl
      have hY : cY.holds n ↔ y_lo < (n 0 : ℝ) * (n 1 : ℝ) := by
        dsimp [MonomialConstraint.holds, cY]
        simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Real.rpow_neg_one, Real.rpow_zero, mul_one, ← mul_inv]
        exact inv_lt_inv₀ (mul_pos h0pos h1pos) hyPos
      simp only [constraints, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Finset.mem_Icc, hY, hUp, hLo]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h3, h2⟩
  have hSumBox : ∀ q : ℕ,
      (∑ u ∈ dyadicIoc A_sc, ∑ v ∈ dyadicIoc B_sc, ∑ w ∈ dyadicIoc C_sc,
        if (if checkY then y_lo < (u : ℝ) * (v : ℝ) else True) ∧
           (if dropFirst then v * w else u * v * w) ∈ Finset.Icc L U
        then f u v w * apWeightC a q (u * v * w) else 0) =
      ∑ n ∈ (dyadicBox N).filter (fun n => ∀ c ∈ constraints, c.holds n),
        α n * apWeightC a q (∏ i : Fin 3, n i) := fun q => by
    rw [Finset.sum_filter]
    let e : (ℕ × ℕ) × ℕ ≃ (Fin 3 → ℕ) :=
      { toFun := fun t => ![t.1.1, t.1.2, t.2], invFun := fun n => ((n 0, n 1), n 2),
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl, right_inv := fun n => by ext i; fin_cases i <;> rfl }
    have hEqProd : (∑ u ∈ dyadicIoc A_sc, ∑ v ∈ dyadicIoc B_sc, ∑ w ∈ dyadicIoc C_sc,
        if (if checkY then y_lo < (u : ℝ) * (v : ℝ) else True) ∧
           (if dropFirst then v * w else u * v * w) ∈ Finset.Icc L U
        then f u v w * apWeightC a q (u * v * w) else 0) =
        ∑ t ∈ (dyadicIoc A_sc ×ˢ dyadicIoc B_sc) ×ˢ dyadicIoc C_sc,
          if (if checkY then y_lo < (t.1.1 : ℝ) * (t.1.2 : ℝ) else True) ∧
             (if dropFirst then t.1.2 * t.2 else t.1.1 * t.1.2 * t.2) ∈ Finset.Icc L U
          then f t.1.1 t.1.2 t.2 * apWeightC a q (t.1.1 * t.1.2 * t.2) else 0 := by
      rw [Finset.sum_product, Finset.sum_product]
    rw [hEqProd]
    refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
    · intro t ht; obtain ⟨huv, hw⟩ := Finset.mem_product.mp ht; obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
      exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
    · intro n hn
      exact ⟨e.symm n, Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mp hn 0, Fintype.mem_piFinset.mp hn 1⟩, Fintype.mem_piFinset.mp hn 2⟩, e.apply_symm_apply n⟩
    · intro t ht
      have hmem : e.toFun t ∈ dyadicBox N := by
        obtain ⟨huv, hw⟩ := Finset.mem_product.mp ht; obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
        exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
      have hiff := hHoldsIff (e.toFun t) hmem
      simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.prod_univ_three, α] at hiff ⊢
      simp only [hiff]
  have hSepRes := hSep x Q₁ Q₂ N constraints α hx1 hQ1 hQ2 hQ34 hN1 hNprod hWsum hPivot hαBd
  simp_rw [hSumBox]
  refine hSepRes.trans ?_
  let K : ℕ := ⌊(Real.log x) ^ C_K⌋₊
  have hK1' : 1 ≤ K := Nat.le_floor (one_le_pow₀ (by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]))
  have hEachJ : ∀ j ∈ (Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin 3, n i)‖) ≤
      C_box * x / (Real.log x) ^ (A + (3 * C_K : ℝ)) := by
    intro j hj
    have hjG := (Finset.mem_filter.mp hj).1
    let lo : Fin 3 → ℕ := fun i => ⌊N i⌋₊ + j i * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K + 1
    let hi : Fin 3 → ℕ := fun i => ⌊N i⌋₊ + (j i + 1) * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K
    have hIocEq : ∀ i : Fin 3, subIoc ⌊N i⌋₊ ⌊2 * N i⌋₊ K (j i) = Finset.Icc (lo i) (hi i) := fun i => by
      ext u; simp only [subIoc, lo, hi, Finset.mem_Ioc, Finset.mem_Icc]; omega
    have hHiLe : ∀ i : Fin 3, hi i ≤ ⌊2 * N i⌋₊ := fun i => by
      have hji : j i < K := Finset.mem_range.mp (Fintype.mem_piFinset.mp hjG i)
      have h1 : (j i + 1) * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K ≤ ⌊2 * N i⌋₊ - ⌊N i⌋₊ :=
        (Nat.div_le_div_right (Nat.mul_le_mul_right _ hji)).trans_eq (Nat.mul_div_cancel_left _ (by omega))
      have h2 : ⌊N i⌋₊ ≤ ⌊2 * N i⌋₊ := Nat.floor_mono (by linarith [hN1 i])
      dsimp [hi]; omega
    have hSubEq : ∀ q : ℕ,
        (∑ n ∈ subBox N K j, α n * apWeightC a q (∏ i : Fin 3, n i)) =
        ∑ u ∈ Finset.Icc (lo 0) (hi 0), ∑ v ∈ Finset.Icc (lo 1) (hi 1), ∑ w ∈ Finset.Icc (lo 2) (hi 2),
          f u v w * apWeightC a q (u * v * w) := fun q => by
      let e : (ℕ × ℕ) × ℕ ≃ (Fin 3 → ℕ) :=
        { toFun := fun t => ![t.1.1, t.1.2, t.2], invFun := fun n => ((n 0, n 1), n 2),
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl, right_inv := fun n => by ext i; fin_cases i <;> rfl }
      symm
      rw [show (∑ u ∈ Finset.Icc (lo 0) (hi 0), ∑ v ∈ Finset.Icc (lo 1) (hi 1), ∑ w ∈ Finset.Icc (lo 2) (hi 2),
          f u v w * apWeightC a q (u * v * w)) =
          ∑ t ∈ (Finset.Icc (lo 0) (hi 0) ×ˢ Finset.Icc (lo 1) (hi 1)) ×ˢ Finset.Icc (lo 2) (hi 2),
            f t.1.1 t.1.2 t.2 * apWeightC a q (t.1.1 * t.1.2 * t.2) by rw [Finset.sum_product, Finset.sum_product]]
      refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
      · intro t ht; obtain ⟨huv, hw⟩ := Finset.mem_product.mp ht; obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
        exact Fintype.mem_piFinset.mpr fun i => by rw [hIocEq i]; fin_cases i <;> assumption
      · intro n hn
        refine ⟨e.symm n, Finset.mem_product.mpr ⟨Finset.mem_product.mpr ?_, ?_⟩, e.apply_symm_apply n⟩
        · exact ⟨by simpa [e, hIocEq 0] using Fintype.mem_piFinset.mp hn 0,
                 by simpa [e, hIocEq 1] using Fintype.mem_piFinset.mp hn 1⟩
        · simpa [e, hIocEq 2] using Fintype.mem_piFinset.mp hn 2
      · intro t _; simp [e, α, Fin.prod_univ_three]
    simp_rw [hSubEq]
    exact hBox (lo 0) (hi 0) (lo 1) (hi 1) (lo 2) (hi 2)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 0)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 1)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 2)
  have hCardG : (((Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card : ℝ) ≤ (Real.log x) ^ (3 * C_K) := by
    have hc : ((Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card ≤ K ^ 3 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Fintype.card_piFinset])
    calc _ ≤ (K : ℝ) ^ 3 := by exact_mod_cast hc
      _ ≤ ((Real.log x) ^ C_K) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg K) (Nat.floor_le (by positivity)) 3
      _ = (Real.log x) ^ (3 * C_K) := by rw [← pow_mul, mul_comm]
  have hSumGood :
      (∑ j ∈ (Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
          (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin 3, n i)‖) ≤
      C_box * x / (Real.log x) ^ A := by
    calc _ ≤ ∑ _j ∈ (Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
            (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
            (C_box * x / (Real.log x) ^ (A + (3 * C_K : ℝ))) := Finset.sum_le_sum hEachJ
      _ = (((Fintype.piFinset fun _ : Fin 3 => Finset.range K).filter
            (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card : ℝ) *
          (C_box * x / (Real.log x) ^ (A + (3 * C_K : ℝ))) := by simp
      _ ≤ (Real.log x) ^ (3 * C_K) * (C_box * x / (Real.log x) ^ (A + (3 * C_K : ℝ))) :=
        mul_le_mul_of_nonneg_right hCardG (by positivity)
      _ = C_box * x / (Real.log x) ^ A := by
        rw [Real.rpow_add hlogPos, show (3 : ℝ) * (C_K : ℝ) = ((3 * C_K : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
        field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', (pow_pos hlogPos (3 * C_K)).ne']
  linarith only [hSumGood, show C_err * x / (Real.log x) ^ A + C_box * x / (Real.log x) ^ A =
    (C_err + C_box) * x / (Real.log x) ^ A by ring]



lemma h5SieveAsymptotic_sep_prod4_le
    (B₀ : ℕ) (a : ℤ) (A c₂ : ℝ) (hA : 0 < A) (hc2 : 0 < c₂) :
    let C_K : ℕ := ⌈2 * A + (2 : ℝ) ^ (4 * B₀ + 8) + 300⌉₊
    ∃ C_err : ℝ, 0 < C_err ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ A_sc B_sc C_sc D_sc C_box y_lo : ℝ) (L U : ℕ) (checkY tail2 : Bool) (f : ℕ → ℕ → ℕ → ℕ → ℂ),
        x₀ ≤ x → 1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) →
        1 ≤ A_sc → 1 ≤ B_sc → 1 ≤ C_sc → x ^ ((1 : ℝ) / 10) ≤ D_sc → A_sc * B_sc * C_sc * D_sc ≤ c₂ * x →
        1 ≤ L → 0 ≤ C_box →
        (checkY = true → 0 < y_lo ∧ x ^ ((1 : ℝ) / 300) ≤ max B_sc C_sc) →
        (∀ u ∈ dyadicIoc A_sc, ∀ v ∈ dyadicIoc B_sc, ∀ w ∈ dyadicIoc C_sc, ∀ z ∈ dyadicIoc D_sc,
          ‖f u v w z‖ ≤ ((u * v * w * z).divisors.card : ℝ) ^ B₀) →
        (∀ (A₁ A₂ B₁ B₂ C₁ C₂ D₁ D₂ : ℕ),
          ⌊A_sc⌋₊ < A₁ → A₂ ≤ ⌊2 * A_sc⌋₊ →
          ⌊B_sc⌋₊ < B₁ → B₂ ≤ ⌊2 * B_sc⌋₊ →
          ⌊C_sc⌋₊ < C₁ → C₂ ≤ ⌊2 * C_sc⌋₊ →
          ⌊D_sc⌋₊ < D₁ → D₂ ≤ ⌊2 * D_sc⌋₊ →
          ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
            ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
              ‖∑ u ∈ Finset.Icc A₁ A₂, ∑ v ∈ Finset.Icc B₁ B₂, ∑ w ∈ Finset.Icc C₁ C₂, ∑ z ∈ Finset.Icc D₁ D₂,
                f u v w z * apWeightC a (q₁ * q₂) (u * v * w * z)‖ ≤
            C_box * x / (Real.log x) ^ (A + (4 * C_K : ℝ))) →
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ u ∈ dyadicIoc A_sc, ∑ v ∈ dyadicIoc B_sc, ∑ w ∈ dyadicIoc C_sc, ∑ z ∈ dyadicIoc D_sc,
              if (if checkY then y_lo < (v : ℝ) * (w : ℝ) else True) ∧
                 (if tail2 then w * z else v * w * z) ∈ Finset.Icc L U
              then f u v w z * apWeightC a (q₁ * q₂) (u * v * w * z) else 0‖ ≤
          (C_err + C_box) * x / (Real.log x) ^ A := by
  intro C_K
  obtain ⟨C_err, hCerrPos, x₁, hx1_16, hSep⟩ := separation_monomial_apC (r := 4) B₀ 150 a A c₂ hA hc2
  have hEv : ∀ᶠ x : ℝ in atTop, (Real.log x) ^ C_K ≤ x ^ ((1 : ℝ) / 300) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (C_K : ℝ) (by norm_num : (0 : ℝ) < 1 / 300)).bound (by norm_num : (0 : ℝ) < 1)
    filter_upwards [ho, eventually_ge_atTop (16 : ℝ)] with x hx hx16
    have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
    simpa only [Real.norm_eq_abs, Real.rpow_natCast, abs_of_nonneg (pow_nonneg hlogPos.le C_K),
      abs_of_nonneg (Real.rpow_nonneg (by linarith only [hx16] : 0 ≤ x) _), one_mul] using hx
  obtain ⟨x₂, hx₂⟩ := eventually_atTop.mp hEv
  refine ⟨C_err, hCerrPos, max x₁ x₂, hx1_16.trans (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ A_sc B_sc C_sc D_sc C_box y_lo L U checkY tail2 f hx hQ1 hQ2 hQ34 hA1 hB1 hC1 hD10 hProd hL1 hCboxNn hCheckY hBd hBox
  have hx1 : x₁ ≤ x := (le_max_left _ _).trans hx
  have hx16 : 16 ≤ x := hx1_16.trans hx1
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hD1 : 1 ≤ D_sc := (Real.one_le_rpow (by linarith only [hx16]) (by norm_num)).trans hD10
  have hKle300 : (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ x ^ ((1 : ℝ) / 300) :=
    (Nat.floor_le (by positivity)).trans (hx₂ x ((le_max_right _ _).trans hx))
  have hKleD : (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ D_sc :=
    hKle300.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by norm_num)).trans hD10)
  let N : Fin 4 → ℝ := ![A_sc, B_sc, C_sc, D_sc]
  let cUp : MonomialConstraint 4 := ⟨if tail2 then ![0, 0, 1, 1] else ![0, 1, 1, 1], (U : ℝ), false, 3, by split_ifs <;> norm_num⟩
  let cLo : MonomialConstraint 4 := ⟨if tail2 then ![0, 0, -1, -1] else ![0, -1, -1, -1], ((L : ℝ))⁻¹, false, 3, by split_ifs <;> norm_num⟩
  let pivY : Fin 4 := if C_sc ≤ B_sc then 1 else 2
  let cY : MonomialConstraint 4 := ⟨![0, -1, -1, 0], y_lo⁻¹, true, pivY, by dsimp [pivY]; split_ifs <;> norm_num⟩
  let constraints : List (MonomialConstraint 4) := if checkY then [cY, cUp, cLo] else [cUp, cLo]
  let α : (Fin 4 → ℕ) → ℂ := fun n => f (n 0) (n 1) (n 2) (n 3)
  have hN1 : ∀ i : Fin 4, 1 ≤ N i := fun i => by fin_cases i <;> assumption
  have hNprod : (∏ i : Fin 4, N i) ≤ c₂ * x := by simpa [N, Fin.prod_univ_four] using hProd
  have hWsum : (constraints.map MonomialConstraint.sepWidth).sum ≤ 150 := by
    have h1 : cUp.sepWidth ≤ 56 := by dsimp [MonomialConstraint.sepWidth, cUp]; split_ifs <;> (simp [Fin.sum_univ_four]; norm_num)
    have h2 : cLo.sepWidth ≤ 56 := by dsimp [MonomialConstraint.sepWidth, cLo]; split_ifs <;> (simp [Fin.sum_univ_four]; norm_num)
    have h3 : cY.sepWidth ≤ 32 := by
      dsimp [MonomialConstraint.sepWidth, cY, pivY]
      split_ifs <;> (simp [Fin.sum_univ_four]; norm_num)
    dsimp [constraints]; split_ifs <;> (simp; omega)
  have hPivot : ∀ c ∈ constraints, (⌊(Real.log x) ^ C_K⌋₊ : ℝ) ≤ N c.pivot := by
    intro c hc
    cases checkY
    · simp only [constraints, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> exact hKleD
    · obtain ⟨_, hMax300⟩ := hCheckY rfl
      simp only [constraints, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · dsimp [cY, pivY, N]; split_ifs with hCB
        · exact hKle300.trans ((max_eq_left hCB) ▸ hMax300)
        · exact hKle300.trans ((max_eq_right (le_of_not_ge hCB)) ▸ hMax300)
      · exact hKleD
      · exact hKleD
  have hαBd : ∀ n ∈ dyadicBox N, ‖α n‖ ≤ ((∏ i : Fin 4, n i).divisors.card : ℝ) ^ B₀ := fun n hn => by
    simpa [α, Fin.prod_univ_four] using hBd (n 0) (Fintype.mem_piFinset.mp hn 0)
      (n 1) (Fintype.mem_piFinset.mp hn 1) (n 2) (Fintype.mem_piFinset.mp hn 2) (n 3) (Fintype.mem_piFinset.mp hn 3)
  have hHoldsIff : ∀ n ∈ dyadicBox N, (∀ c ∈ constraints, c.holds n) ↔
      ((if checkY then y_lo < (n 1 : ℝ) * (n 2 : ℝ) else True) ∧
       (if tail2 then n 2 * n 3 else n 1 * n 2 * n 3) ∈ Finset.Icc L U) := by
    intro n hn
    have h0pos : (0 : ℝ) < (n 0 : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 0)).1; exact_mod_cast (show 0 < n 0 by omega)
    have h1pos : (0 : ℝ) < (n 1 : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 1)).1; exact_mod_cast (show 0 < n 1 by omega)
    have h2pos : (0 : ℝ) < (n 2 : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 2)).1; exact_mod_cast (show 0 < n 2 by omega)
    have h3pos : (0 : ℝ) < (n 3 : ℝ) := by have := (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hn 3)).1; exact_mod_cast (show 0 < n 3 by omega)
    have hUp : cUp.holds n ↔ (if tail2 then n 2 * n 3 else n 1 * n 2 * n 3) ≤ U := by
      cases tail2
      · dsimp [MonomialConstraint.holds, cUp]
        simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Real.rpow_zero, Real.rpow_one, one_mul]
        exact_mod_cast Iff.rfl
      · dsimp [MonomialConstraint.holds, cUp]
        simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Real.rpow_zero, Real.rpow_one, one_mul]
        exact_mod_cast Iff.rfl
    have hLo : cLo.holds n ↔ L ≤ (if tail2 then n 2 * n 3 else n 1 * n 2 * n 3) := by
      cases tail2
      · dsimp [MonomialConstraint.holds, cLo]
        simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Real.rpow_zero, Real.rpow_neg_one, one_mul, ← mul_inv]
        rw [inv_le_inv₀ (mul_pos (mul_pos h1pos h2pos) h3pos) (by exact_mod_cast hL1)]
        exact_mod_cast Iff.rfl
      · dsimp [MonomialConstraint.holds, cLo]
        simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Real.rpow_zero, Real.rpow_neg_one, one_mul, ← mul_inv]
        rw [inv_le_inv₀ (mul_pos h2pos h3pos) (by exact_mod_cast hL1)]
        exact_mod_cast Iff.rfl
    cases checkY
    · simp only [constraints, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, true_and, Finset.mem_Icc, hUp, hLo]
      exact and_comm
    · obtain ⟨hyPos, _⟩ := hCheckY rfl
      have hY : cY.holds n ↔ y_lo < (n 1 : ℝ) * (n 2 : ℝ) := by
        dsimp [MonomialConstraint.holds, cY]
        simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Real.rpow_neg_one, Real.rpow_zero, one_mul, mul_one, ← mul_inv]
        exact inv_lt_inv₀ (mul_pos h1pos h2pos) hyPos
      simp only [constraints, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, Finset.mem_Icc, hY, hUp, hLo]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h3, h2⟩
  have hSumBox : ∀ q : ℕ,
      (∑ u ∈ dyadicIoc A_sc, ∑ v ∈ dyadicIoc B_sc, ∑ w ∈ dyadicIoc C_sc, ∑ z ∈ dyadicIoc D_sc,
        if (if checkY then y_lo < (v : ℝ) * (w : ℝ) else True) ∧
           (if tail2 then w * z else v * w * z) ∈ Finset.Icc L U
        then f u v w z * apWeightC a q (u * v * w * z) else 0) =
      ∑ n ∈ (dyadicBox N).filter (fun n => ∀ c ∈ constraints, c.holds n),
        α n * apWeightC a q (∏ i : Fin 4, n i) := fun q => by
    rw [Finset.sum_filter]
    let e : ((ℕ × ℕ) × ℕ) × ℕ ≃ (Fin 4 → ℕ) :=
      { toFun := fun t => ![t.1.1.1, t.1.1.2, t.1.2, t.2], invFun := fun n => (((n 0, n 1), n 2), n 3),
        left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl, right_inv := fun n => by ext i; fin_cases i <;> rfl }
    have hEqProd : (∑ u ∈ dyadicIoc A_sc, ∑ v ∈ dyadicIoc B_sc, ∑ w ∈ dyadicIoc C_sc, ∑ z ∈ dyadicIoc D_sc,
        if (if checkY then y_lo < (v : ℝ) * (w : ℝ) else True) ∧
           (if tail2 then w * z else v * w * z) ∈ Finset.Icc L U
        then f u v w z * apWeightC a q (u * v * w * z) else 0) =
        ∑ t ∈ ((dyadicIoc A_sc ×ˢ dyadicIoc B_sc) ×ˢ dyadicIoc C_sc) ×ˢ dyadicIoc D_sc,
          if (if checkY then y_lo < (t.1.1.2 : ℝ) * (t.1.2 : ℝ) else True) ∧
             (if tail2 then t.1.2 * t.2 else t.1.1.2 * t.1.2 * t.2) ∈ Finset.Icc L U
          then f t.1.1.1 t.1.1.2 t.1.2 t.2 * apWeightC a q (t.1.1.1 * t.1.1.2 * t.1.2 * t.2) else 0 := by
      rw [Finset.sum_product, Finset.sum_product, Finset.sum_product]
    rw [hEqProd]
    refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
    · intro t ht
      obtain ⟨h123, hz⟩ := Finset.mem_product.mp ht
      obtain ⟨h12, hw⟩ := Finset.mem_product.mp h123
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp h12
      exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
    · intro n hn
      exact ⟨e.symm n, Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Fintype.mem_piFinset.mp hn 0, Fintype.mem_piFinset.mp hn 1⟩, Fintype.mem_piFinset.mp hn 2⟩,
        Fintype.mem_piFinset.mp hn 3⟩, e.apply_symm_apply n⟩
    · intro t ht
      have hmem : e.toFun t ∈ dyadicBox N := by
        obtain ⟨h123, hz⟩ := Finset.mem_product.mp ht
        obtain ⟨h12, hw⟩ := Finset.mem_product.mp h123
        obtain ⟨hu, hv⟩ := Finset.mem_product.mp h12
        exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
      have hiff := hHoldsIff (e.toFun t) hmem
      simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.prod_univ_four, α] at hiff ⊢
      simp only [hiff]
  have hSepRes := hSep x Q₁ Q₂ N constraints α hx1 hQ1 hQ2 hQ34 hN1 hNprod hWsum hPivot hαBd
  simp_rw [hSumBox]
  refine hSepRes.trans ?_
  let K : ℕ := ⌊(Real.log x) ^ C_K⌋₊
  have hK1' : 1 ≤ K := Nat.le_floor (one_le_pow₀ (by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]))
  have hEachJ : ∀ j ∈ (Fintype.piFinset fun _ : Fin 4 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin 4, n i)‖) ≤
      C_box * x / (Real.log x) ^ (A + (4 * C_K : ℝ)) := by
    intro j hj
    have hjG := (Finset.mem_filter.mp hj).1
    let lo : Fin 4 → ℕ := fun i => ⌊N i⌋₊ + j i * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K + 1
    let hi : Fin 4 → ℕ := fun i => ⌊N i⌋₊ + (j i + 1) * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K
    have hIocEq : ∀ i : Fin 4, subIoc ⌊N i⌋₊ ⌊2 * N i⌋₊ K (j i) = Finset.Icc (lo i) (hi i) := fun i => by
      ext u; simp only [subIoc, lo, hi, Finset.mem_Ioc, Finset.mem_Icc]; omega
    have hHiLe : ∀ i : Fin 4, hi i ≤ ⌊2 * N i⌋₊ := fun i => by
      have hji : j i < K := Finset.mem_range.mp (Fintype.mem_piFinset.mp hjG i)
      have h1 : (j i + 1) * (⌊2 * N i⌋₊ - ⌊N i⌋₊) / K ≤ ⌊2 * N i⌋₊ - ⌊N i⌋₊ :=
        (Nat.div_le_div_right (Nat.mul_le_mul_right _ hji)).trans_eq (Nat.mul_div_cancel_left _ (by omega))
      have h2 : ⌊N i⌋₊ ≤ ⌊2 * N i⌋₊ := Nat.floor_mono (by linarith [hN1 i])
      dsimp [hi]; omega
    have hSubEq : ∀ q : ℕ,
        (∑ n ∈ subBox N K j, α n * apWeightC a q (∏ i : Fin 4, n i)) =
        ∑ u ∈ Finset.Icc (lo 0) (hi 0), ∑ v ∈ Finset.Icc (lo 1) (hi 1),
          ∑ w ∈ Finset.Icc (lo 2) (hi 2), ∑ z ∈ Finset.Icc (lo 3) (hi 3),
            f u v w z * apWeightC a q (u * v * w * z) := fun q => by
      let e : ((ℕ × ℕ) × ℕ) × ℕ ≃ (Fin 4 → ℕ) :=
        { toFun := fun t => ![t.1.1.1, t.1.1.2, t.1.2, t.2], invFun := fun n => (((n 0, n 1), n 2), n 3),
          left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl, right_inv := fun n => by ext i; fin_cases i <;> rfl }
      symm
      rw [show (∑ u ∈ Finset.Icc (lo 0) (hi 0), ∑ v ∈ Finset.Icc (lo 1) (hi 1),
          ∑ w ∈ Finset.Icc (lo 2) (hi 2), ∑ z ∈ Finset.Icc (lo 3) (hi 3), f u v w z * apWeightC a q (u * v * w * z)) =
          ∑ t ∈ ((Finset.Icc (lo 0) (hi 0) ×ˢ Finset.Icc (lo 1) (hi 1)) ×ˢ Finset.Icc (lo 2) (hi 2)) ×ˢ Finset.Icc (lo 3) (hi 3),
            f t.1.1.1 t.1.1.2 t.1.2 t.2 * apWeightC a q (t.1.1.1 * t.1.1.2 * t.1.2 * t.2) by
        rw [Finset.sum_product, Finset.sum_product, Finset.sum_product]]
      refine Finset.sum_nbij e.toFun ?_ (fun _ _ _ _ h => e.injective h) ?_ ?_
      · intro t ht
        obtain ⟨h123, hz⟩ := Finset.mem_product.mp ht
        obtain ⟨h12, hw⟩ := Finset.mem_product.mp h123
        obtain ⟨hu, hv⟩ := Finset.mem_product.mp h12
        exact Fintype.mem_piFinset.mpr fun i => by rw [hIocEq i]; fin_cases i <;> assumption
      · intro n hn
        refine ⟨e.symm n, Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ?_, ?_⟩, ?_⟩, e.apply_symm_apply n⟩
        · exact ⟨by simpa [e, hIocEq 0] using Fintype.mem_piFinset.mp hn 0,
                 by simpa [e, hIocEq 1] using Fintype.mem_piFinset.mp hn 1⟩
        · simpa [e, hIocEq 2] using Fintype.mem_piFinset.mp hn 2
        · simpa [e, hIocEq 3] using Fintype.mem_piFinset.mp hn 3
      · intro t _; simp [e, α, Fin.prod_univ_four]
    simp_rw [hSubEq]
    exact hBox (lo 0) (hi 0) (lo 1) (hi 1) (lo 2) (hi 2) (lo 3) (hi 3)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 0)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 1)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 2)
      (Nat.lt_succ_of_le (Nat.le_add_right _ _)) (hHiLe 3)
  have hCardG : (((Fintype.piFinset fun _ : Fin 4 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card : ℝ) ≤ (Real.log x) ^ (4 * C_K) := by
    have hc : ((Fintype.piFinset fun _ : Fin 4 => Finset.range K).filter
        (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card ≤ K ^ 4 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp [Fintype.card_piFinset])
    calc _ ≤ (K : ℝ) ^ 4 := by exact_mod_cast hc
      _ ≤ ((Real.log x) ^ C_K) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg K) (Nat.floor_le (by positivity)) 4
      _ = (Real.log x) ^ (4 * C_K) := by rw [← pow_mul, mul_comm]
  have hSumGood :
      (∑ j ∈ (Fintype.piFinset fun _ : Fin 4 => Finset.range K).filter
          (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ n ∈ subBox N K j, α n * apWeightC a (q₁ * q₂) (∏ i : Fin 4, n i)‖) ≤
      C_box * x / (Real.log x) ^ A := by
    calc _ ≤ ∑ _j ∈ (Fintype.piFinset fun _ : Fin 4 => Finset.range K).filter
            (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n),
            (C_box * x / (Real.log x) ^ (A + (4 * C_K : ℝ))) := Finset.sum_le_sum hEachJ
      _ = (((Fintype.piFinset fun _ : Fin 4 => Finset.range K).filter
            (fun j => ∀ n ∈ subBox N K j, ∀ c ∈ constraints, c.holds n)).card : ℝ) *
          (C_box * x / (Real.log x) ^ (A + (4 * C_K : ℝ))) := by simp
      _ ≤ (Real.log x) ^ (4 * C_K) * (C_box * x / (Real.log x) ^ (A + (4 * C_K : ℝ))) :=
        mul_le_mul_of_nonneg_right hCardG (by positivity)
      _ = C_box * x / (Real.log x) ^ A := by
        rw [Real.rpow_add hlogPos, show (4 : ℝ) * (C_K : ℝ) = ((4 * C_K : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
        field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', (pow_pos hlogPos (4 * C_K)).ne']
  linarith only [hSumGood, show C_err * x / (Real.log x) ^ A + C_box * x / (Real.log x) ^ A =
    (C_err + C_box) * x / (Real.log x) ^ A by ring]



lemma h5SieveAsymptotic_sieveAsymptotic_prod_le_prod_nn {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

lemma h5SieveAsymptotic_sieveAsymptotic_sum_swap_2_2 {α β γ δ : Type*} (S₁ : Finset α) (S₂ : Finset β)
    (I : Finset γ) (J : Finset δ) (F : α → β → γ → δ → ℝ) :
    (∑ a ∈ S₁, ∑ b ∈ S₂, ∑ i ∈ I, ∑ j ∈ J, F a b i j) =
    ∑ i ∈ I, ∑ j ∈ J, ∑ a ∈ S₁, ∑ b ∈ S₂, F a b i j := by
  calc
    (∑ a ∈ S₁, ∑ b ∈ S₂, ∑ i ∈ I, ∑ j ∈ J, F a b i j)
        = ∑ a ∈ S₁, ∑ i ∈ I, ∑ b ∈ S₂, ∑ j ∈ J, F a b i j :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i ∈ I, ∑ a ∈ S₁, ∑ b ∈ S₂, ∑ j ∈ J, F a b i j := Finset.sum_comm
    _ = ∑ i ∈ I, ∑ a ∈ S₁, ∑ j ∈ J, ∑ b ∈ S₂, F a b i j :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i ∈ I, ∑ j ∈ J, ∑ a ∈ S₁, ∑ b ∈ S₂, F a b i j :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma h5SieveAsymptotic_sieveAsymptotic_sum_swap_2_3 {α β γ δ ι : Type*} (S₁ : Finset α) (S₂ : Finset β)
    (I : Finset γ) (J : Finset δ) (T : Finset ι) (F : α → β → γ → δ → ι → ℝ) :
    (∑ a ∈ S₁, ∑ b ∈ S₂, ∑ i ∈ I, ∑ j ∈ J, ∑ t ∈ T, F a b i j t) =
    ∑ i ∈ I, ∑ j ∈ J, ∑ t ∈ T, ∑ a ∈ S₁, ∑ b ∈ S₂, F a b i j t := by
  calc
    (∑ a ∈ S₁, ∑ b ∈ S₂, ∑ i ∈ I, ∑ j ∈ J, ∑ t ∈ T, F a b i j t)
        = ∑ a ∈ S₁, ∑ i ∈ I, ∑ b ∈ S₂, ∑ j ∈ J, ∑ t ∈ T, F a b i j t :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i ∈ I, ∑ a ∈ S₁, ∑ b ∈ S₂, ∑ j ∈ J, ∑ t ∈ T, F a b i j t := Finset.sum_comm
    _ = ∑ i ∈ I, ∑ j ∈ J, ∑ t ∈ T, ∑ a ∈ S₁, ∑ b ∈ S₂, F a b i j t :=
          Finset.sum_congr rfl fun i _ => h5SieveAsymptotic_sieveAsymptotic_sum_swap_2_2 S₁ S₂ J T (fun a b j t => F a b i j t)


lemma h5SieveAsymptotic_nat_log2_add_one_le_three_log {x : ℝ} {N : ℕ} (hx16 : 16 ≤ x) (hN : N ≤ ⌊x⌋₊) :
    ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 3 * Real.log x := by
  have hxPos : 0 < x := by linarith only [hx16]
  have hLogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  by_cases hN0 : N = 0
  · subst hN0; simp; linarith only [hLogGe2]
  · have hPow : (2 : ℝ) ^ (Nat.log 2 N) ≤ x :=
      ((by exact_mod_cast Nat.pow_log_le_self 2 hN0 : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ))).trans
        ((Nat.cast_le.mpr hN).trans (Nat.floor_le hxPos.le))
    have hLog := Real.log_le_log (by positivity) hPow
    rw [Real.log_pow] at hLog
    have hLog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    push_cast
    nlinarith only [hLog, hLog2, hLogGe2, Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]

lemma h5SieveAsymptotic_nat_log2_add_one_le_four_log {x : ℝ} {N : ℕ} (hx16 : 16 ≤ x) (hN : (N : ℝ) ≤ 8 * x) :
    ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 4 * Real.log x := by
  have hLogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  by_cases hN0 : N = 0
  · subst hN0; simp; linarith only [hLogGe2]
  · have hPow : (2 : ℝ) ^ (Nat.log 2 N) ≤ 8 * x :=
      ((by exact_mod_cast Nat.pow_log_le_self 2 hN0 : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ))).trans hN
    have h8x : (8 * x : ℝ) ≤ x ^ 2 := by nlinarith only [hx16]
    have hLog := Real.log_le_log (by positivity) (hPow.trans h8x)
    rw [Real.log_pow, Real.log_pow] at hLog
    push_cast at hLog
    have hLog2 : (2 : ℝ) / 3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h1 : (Nat.log 2 N : ℝ) ≤ 3 * Real.log x := by
      nlinarith only [hLog, hLog2, Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
    push_cast; linarith only [h1, hLogGe2]


lemma h5SieveAsymptotic_Ioc_one_subset_biUnion_dyadicIoc (N : ℕ) :
    Finset.Ioc 1 N ⊆ (Finset.range (Nat.log 2 N + 1)).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)) := by
  rw [← Ioc_pow2_eq_biUnion_dyadicIoc (by norm_num : (0 : ℝ) ≤ 1) (Nat.log 2 N + 1)]
  intro u hu
  obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hu
  have hfl1 : ⌊(1 : ℝ)⌋₊ = 1 := by norm_num
  have hNlt : N ≤ ⌊(2 : ℝ) ^ (Nat.log 2 N + 1) * 1⌋₊ := by
    rw [mul_one]
    exact Nat.le_floor (by exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N).le)
  exact Finset.mem_Ioc.mpr ⟨hfl1 ▸ h1, h2.trans hNlt⟩



lemma h5SieveAsymptotic_buchstabAlpha_restrict_props
    {x z₁ y₁ B₀ : ℝ} {C_SW_d C_SW : ℝ → ℝ} (hB0 : 1 ≤ B₀) (_hx16 : 16 ≤ x)
    (hCSWdPos : ∀ A', 0 < C_SW_d A') (hCSWle : ∀ A', C_SW_d A' ≤ C_SW A')
    (hSWd : ∀ (N P' : ℝ), 3 ≤ N → x ^ ((1 : ℝ) / 300) ≤ N → N ≤ 2 * x →
      SiegelWalfiszSubintervalAt 1 C_SW_d N
        (fun d => if IsRoughGt (z0Param x) d ∧ IsRoughGe P' d then (buchstabAlpha (z0Param x) z₁ d : ℂ) else 0)) :
    let α_d : ℕ → ℂ := fun d => if d ∈ Finset.Icc 1 ⌊y₁⌋₊ then (buchstabAlpha (z0Param x) z₁ d : ℂ) else 0
    DivisorBounded B₀ α_d ∧
    RoughSupported (z0Param x) α_d ∧
    (∀ (D P' : ℝ), x ^ ((1 : ℝ) / 300) ≤ D → 3 ≤ D → D ≤ 2 * x →
      SiegelWalfiszSubintervalAt B₀ C_SW D (fun d => if IsRoughGe P' d then α_d d else 0)) := by
  intro α_d
  refine ⟨?_, ?_, ?_⟩
  · intro d hd1
    have hdDiv1 : (1 : ℝ) ≤ (d.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd d, by omega⟩⟩
    dsimp [α_d]; split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs]
      exact (abs_buchstabAlpha_le_one _ _ d).trans (Real.one_le_rpow hdDiv1 (by linarith only [hB0]))
    · rw [norm_zero]; positivity
  · intro d hne
    dsimp [α_d] at hne
    split_ifs at hne with hI
    · dsimp [buchstabAlpha] at hne
      split_ifs at hne with hcond
      · intro p hp hpd
        exact (hcond.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩)).1
      · simp at hne
    · exact (hne rfl).elim
  · intro D P' hD300 hD3 hD2x
    have h1 := siegelWalfiszSubinterval_restrict_Icc (hSWd D P' hD3 hD300 hD2x) 1 ⌊y₁⌋₊
    have h2 := siegelWalfiszSubinterval_mono_B0 hB0 (fun A' _ => (hCSWdPos A').le) (by linarith only [hD3]) h1
    have hFunEq : (fun d : ℕ => if IsRoughGe P' d then α_d d else 0) =
        (fun d : ℕ => if d ∈ Finset.Icc 1 ⌊y₁⌋₊ then
          (if IsRoughGt (z0Param x) d ∧ IsRoughGe P' d then (buchstabAlpha (z0Param x) z₁ d : ℂ) else 0) else 0) := by
      funext d; dsimp [α_d]
      by_cases hI : d ∈ Finset.Icc 1 ⌊y₁⌋₊
      · by_cases hP' : IsRoughGe P' d
        · by_cases hZ0 : IsRoughGt (z0Param x) d
          · simp [hI, hP', hZ0]
          · simp only [hI, hP', hZ0, false_and, ↓reduceIte]
            have hZero : buchstabAlpha (z0Param x) z₁ d = 0 := by
              dsimp [buchstabAlpha]; split_ifs with hc
              · exfalso; apply hZ0; intro p hp hpd
                exact (hc.2 p (Nat.mem_primeFactors.mpr ⟨hp, hpd, by have := hc.1; omega⟩)).1
              · rfl
            simp [hZero]
        · simp [hI, hP']
      · simp [hI]
    rw [hFunEq]
    intro A' hA' L' U' hL' hU' d q hd hq b hcop
    exact (h2 A' hA' L' U' hL' hU' d q hd hq b hcop).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCSWle A') (by linarith only [hD3])) (by positivity))
        (Real.rpow_nonneg (Real.log_nonneg (by linarith only [hD3])) A'))



lemma h5SieveAsymptotic_prime_restrict_props
    {x B₀ : ℝ} {L_p U_p : ℕ} {C_SW_p C_SW : ℝ → ℝ} (hB0 : 1 ≤ B₀)
    (hCSWpPos : ∀ A', 0 < C_SW_p A') (hCSWle : ∀ A', C_SW_p A' ≤ C_SW A')
    (hSWp : ∀ (N : ℝ), 3 ≤ N → x ^ ((1 : ℝ) / 300) ≤ N → N ≤ 2 * x →
      SiegelWalfiszSubintervalAt 1 C_SW_p N (fun n => if n.Prime ∧ z0Param x < (n : ℝ) then (1 : ℂ) else 0)) :
    let π_p : ℕ → ℂ := fun p => if p ∈ Finset.Icc L_p U_p then (if p.Prime ∧ z0Param x < (p : ℝ) then (1 : ℂ) else 0) else 0
    DivisorBounded B₀ π_p ∧
    RoughSupported (z0Param x) π_p ∧
    (∀ P : ℝ, x ^ ((1 : ℝ) / 300) ≤ P → 3 ≤ P → P ≤ 2 * x → SiegelWalfiszSubintervalAt B₀ C_SW P π_p) := by
  intro π_p
  refine ⟨?_, ?_, ?_⟩
  · intro p hp1
    have hd1 : (1 : ℝ) ≤ (p.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd p, by omega⟩⟩
    dsimp [π_p]; split_ifs
    · rw [norm_one]; exact Real.one_le_rpow hd1 (by linarith only [hB0])
    · rw [norm_zero]; positivity
    · rw [norm_zero]; positivity
  · intro p hne
    dsimp [π_p] at hne
    split_ifs at hne with hI hPr
    · intro q hq hqp; rw [(Nat.prime_dvd_prime_iff_eq hq hPr.1).mp hqp]; exact hPr.2
    · exact (hne rfl).elim
    · exact (hne rfl).elim
  · intro P hP300 hP3 hP2x
    have h1 := siegelWalfiszSubinterval_restrict_Icc (hSWp P hP3 hP300 hP2x) L_p U_p
    have h2 := siegelWalfiszSubinterval_mono_B0 hB0 (fun A' _ => (hCSWpPos A').le) (by linarith only [hP3]) h1
    intro A' hA' L' U' hL' hU' d q hd hq b hcop
    exact (h2 A' hA' L' U' hL' hU' d q hd hq b hcop).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCSWle A') (by linarith only [hP3])) (by positivity))
        (Real.rpow_nonneg (Real.log_nonneg (by linarith only [hP3])) A'))



lemma h5SieveAsymptotic_one1_restrict_props {x B₀ : ℝ} {C_SW : ℝ → ℝ} (hB0 : 1 ≤ B₀)
    (hCSWPos : ∀ A', 0 < C_SW A') :
    let one1 : ℕ → ℂ := fun u => if u = 1 then (1 : ℂ) else 0
    DivisorBounded B₀ one1 ∧
    RoughSupported (z0Param x) one1 ∧
    (∀ (E : ℝ), x ^ ((1 : ℝ) / 300) ≤ E → 3 ≤ E → E ≤ 2 * x →
      SiegelWalfiszSubintervalAt B₀ C_SW E one1) ∧
    (∀ (D P' : ℝ), x ^ ((1 : ℝ) / 300) ≤ D → 3 ≤ D → D ≤ 2 * x →
      SiegelWalfiszSubintervalAt B₀ C_SW D (fun d => if IsRoughGe P' d then one1 d else 0)) := by
  intro one1
  have hDiv : DivisorBounded B₀ one1 := fun u hu => by
    have hd1 : (1 : ℝ) ≤ (u.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd u, by omega⟩⟩
    dsimp [one1]; split_ifs
    · rw [norm_one]; exact Real.one_le_rpow hd1 (by linarith only [hB0])
    · rw [norm_zero]; positivity
  have hRough : RoughSupported (z0Param x) one1 := fun u hu => by
    have hu1 : u = 1 := by by_contra h; exact hu (by simp only [one1, h, ↓reduceIte])
    subst hu1; intro q hq hq1; exact absurd (Nat.eq_one_of_dvd_one hq1) hq.ne_one
  have hSW : ∀ (E : ℝ), x ^ ((1 : ℝ) / 300) ≤ E → 3 ≤ E → E ≤ 2 * x →
      SiegelWalfiszSubintervalAt B₀ C_SW E one1 := fun E _ hE3 _ => by
    intro A' _ L' U' hL' _ d q _ _ b _
    have hZero : (∑ n ∈ (Finset.Icc L' U').filter (fun n => Nat.Coprime n d), one1 n * apWeightC b q n) = 0 :=
      Finset.sum_eq_zero fun n hn => by
        have h1 : 1 < n := by
          have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
          have : 3 ≤ ⌊E⌋₊ := Nat.le_floor hE3; omega
        simp [one1, show n ≠ 1 by omega]
    rw [hZero, norm_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg (hCSWPos A').le (by linarith only [hE3])) (by positivity))
      (Real.rpow_nonneg (Real.log_nonneg (by linarith only [hE3])) A')
  refine ⟨hDiv, hRough, hSW, fun D P' hD300 hD3 hD2x => ?_⟩
  have hEq : (fun d => if IsRoughGe P' d then one1 d else 0) = one1 := by
    funext d; dsimp [one1]; by_cases hd1 : d = 1
    · subst hd1
      have hR : IsRoughGe P' 1 := fun p hp hp1 => absurd (Nat.eq_one_of_dvd_one hp1) hp.ne_one
      simp [hR]
    · simp [hd1]
  rw [hEq]; exact hSW D hD300 hD3 hD2x


private lemma sieveAsymptotic_vterm_r0_part1_rewrite
    {a : ℤ} {x y₁ z₁ : ℝ} {L U q : ℕ}
    (hY1pos : 0 < y₁) (hZ1nn : 0 ≤ z₁) (hLgeX4 : x / 4 ≤ (L : ℝ)) (hz1Lt : z₁ < x / 4) :
    let k_P : ℕ := Nat.log 2 ⌊z₁⌋₊ + 1
    let k_N : ℕ := Nat.log 2 U + 1
    let π₁ : ℕ → ℂ := fun p =>
      if p ∈ Finset.Icc (⌊y₁⌋₊ + 1) ⌊z₁⌋₊ then (if p.Prime ∧ z0Param x < (p : ℝ) then 1 else 0) else 0
    let ν : ℕ → ℂ := fun n => if n ∈ Finset.Icc 1 U then 1 else 0
    (∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
      ∑ n ∈ Finset.Icc 1 U,
        if y₁ < (p : ℝ) ∧ IsRoughGe (p : ℝ) n ∧ p * n ∈ Finset.Icc L U then apWeightC a q (p * n) else 0) =
    ∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N,
      ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
        if p * n ∈ Finset.Icc L U then (if IsRoughGe (p : ℝ) n then π₁ p * ν n else 0) * apWeightC a q (p * n) else 0 := by
  intro k_P k_N π₁ ν
  have hSw1 :
      (∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N,
        ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
          if p * n ∈ Finset.Icc L U then (if IsRoughGe (p : ℝ) n then π₁ p * ν n else 0) * apWeightC a q (p * n) else 0) =
      ∑ p ∈ (Finset.range k_P).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
        ∑ n ∈ (Finset.range k_N).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
          if p * n ∈ Finset.Icc L U then (if IsRoughGe (p : ℝ) n then π₁ p * ν n else 0) * apWeightC a q (p * n) else 0 := by
    calc _ = ∑ jP ∈ Finset.range k_P, ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1),
              ∑ n ∈ (Finset.range k_N).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
                if p * n ∈ Finset.Icc L U then (if IsRoughGe (p : ℝ) n then π₁ p * ν n else 0) * apWeightC a q (p * n) else 0 := by
          refine Finset.sum_congr rfl fun jP _ => ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ =>
            (Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by norm_num : (0 : ℝ) ≤ 1) k_N)).symm
      _ = _ := (Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by norm_num : (0 : ℝ) ≤ 1) k_P)).symm
  rw [hSw1]
  have hSubP : (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)) ⊆
      (Finset.range k_P).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)) :=
    fun p hp => h5SieveAsymptotic_Ioc_one_subset_biUnion_dyadicIoc ⌊z₁⌋₊
      (Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hp).2.1.one_lt, (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩)
  have hSubN : Finset.Ioc 1 U ⊆ (Finset.range k_N).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)) :=
    h5SieveAsymptotic_Ioc_one_subset_biUnion_dyadicIoc U
  rw [← Finset.sum_subset hSubP]
  · refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hpI, hpPr, hpZ0⟩ := Finset.mem_filter.mp hp
    have hNoN1 : (if y₁ < (p : ℝ) ∧ IsRoughGe (p : ℝ) 1 ∧ p * 1 ∈ Finset.Icc L U then apWeightC a q (p * 1) else 0) = 0 := by
      split_ifs with hc
      · exfalso
        have hpLe : (p : ℝ) ≤ z₁ := (Nat.cast_le.mpr (Finset.mem_Icc.mp hpI).2).trans (Nat.floor_le hZ1nn)
        have hLleP : x / 4 ≤ (p : ℝ) := hLgeX4.trans (by exact_mod_cast (show L ≤ p by simpa using (Finset.mem_Icc.mp hc.2.2).1))
        linarith only [hpLe, hLleP, hz1Lt]
      · rfl
    by_cases hU0 : U = 0
    · subst hU0; simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty]
      refine (Finset.sum_eq_zero fun n _ => ?_).symm
      have hNotI : n ∉ Finset.Icc 1 0 := by simp
      split_ifs <;> simp only [ν, hNotI, ↓reduceIte, mul_zero, zero_mul]
    · have hIcc1 : Finset.Icc 1 U = insert 1 (Finset.Ioc 1 U) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
      rw [hIcc1, Finset.sum_insert (by simp), hNoN1, zero_add]
      rw [← Finset.sum_subset hSubN]
      · refine Finset.sum_congr rfl fun n hn => ?_
        have hnI : n ∈ Finset.Icc 1 U := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hn).1; omega, (Finset.mem_Ioc.mp hn).2⟩
        have hyIff : y₁ < (p : ℝ) ↔ ⌊y₁⌋₊ + 1 ≤ p := by
          constructor
          · intro h; exact Nat.succ_le_of_lt ((Nat.floor_lt hY1pos.le).mpr h)
          · intro h; exact (Nat.floor_lt hY1pos.le).mp (by omega)
        by_cases hpy : y₁ < (p : ℝ)
        · have hpIn : p ∈ Finset.Icc (⌊y₁⌋₊ + 1) ⌊z₁⌋₊ := Finset.mem_Icc.mpr ⟨hyIff.mp hpy, (Finset.mem_Icc.mp hpI).2⟩
          simp only [π₁, ν, hpy, true_and, hpIn, hpPr, hpZ0, and_self, hnI, ↓reduceIte, mul_one]
          by_cases hR : IsRoughGe (p : ℝ) n <;> by_cases hLU : p * n ∈ Finset.Icc L U <;>
            simp only [hR, hLU, and_self, and_false, false_and, ↓reduceIte, one_mul, zero_mul]
        · have hpNot : p ∉ Finset.Icc (⌊y₁⌋₊ + 1) ⌊z₁⌋₊ := fun hm => hpy (hyIff.mpr (Finset.mem_Icc.mp hm).1)
          simp only [π₁, hpy, false_and, hpNot, ↓reduceIte, zero_mul, ite_self]
      · intro n hn hnNot
        have hnGt1 : 1 < n := by
          obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hn
          have hfl : 1 ≤ ⌊(2 : ℝ) ^ j * 1⌋₊ := Nat.le_floor (by rw [mul_one]; exact one_le_pow₀ (by norm_num))
          exact lt_of_le_of_lt hfl (Finset.mem_Ioc.mp hj).1
        have hnNotI : n ∉ Finset.Icc 1 U := fun hm => hnNot (Finset.mem_Ioc.mpr ⟨hnGt1, (Finset.mem_Icc.mp hm).2⟩)
        split_ifs <;> simp only [ν, hnNotI, ↓reduceIte, mul_zero, zero_mul]
  · intro p _ hpNot
    refine Finset.sum_eq_zero fun n _ => ?_
    have hπ0 : π₁ p = 0 := by
      dsimp [π₁]; split_ifs with hI hPr
      · exfalso; apply hpNot
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hI).1; omega,
          (Finset.mem_Icc.mp hI).2⟩, hPr⟩
      · rfl
      · rfl
    split_ifs <;> simp [hπ0]


private lemma sieveAsymptotic_vterm_r0_part1_le
    (hGRH : ExploreCentralWindowType2.GrhHyp)
    (hFouvry : PropFouvryHyp) (hSmallDiv : PropSmallDivisorHyp)
    {a : ℤ} (ha : a ≠ 0) {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ : ℝ) (L U : ℕ),
        x₀ ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        ⌊x / 2⌋₊ ≤ L → U ≤ ⌊2 * x⌋₊ →
        let y₁ := y1Param x ε Q₁ Q₂
        let z₁ := z1Param x ε
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
              ∑ n ∈ Finset.Icc 1 U,
                if y₁ < (p : ℝ) ∧ IsRoughGe (p : ℝ) n ∧ p * n ∈ Finset.Icc L U
                then apWeightC a (q₁ * q₂) (p * n) else 0‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  obtain ⟨C_SW_p, hCSWpPos, hSWp⟩ := siegelWalfiszSubinterval_prime hGRH (by norm_num : (0 : ℝ) < 1 / 300)
  have hCSW : ∀ A', 1 < A' → 0 < C_SW_p A' := fun A' _ => hCSWpPos A'
  let A_dy : ℝ := A + 3
  have hAdyPos : 0 < A_dy := by dsimp [A_dy]; linarith only [hA]
  obtain ⟨C_s2, hCs2Pos, x_s2, hxs2_16, hSep2⟩ := h5SieveAsymptotic_sep_prod2_Icc_le 1 a A_dy 2 hAdyPos (by norm_num)
  let C_K2 : ℕ := ⌈2 * A_dy + (2 : ℝ) ^ (4 * 1 + 4) + 300⌉₊
  let A_vb : ℝ := A_dy + (2 * C_K2 : ℝ)
  have hAvbPos : 0 < A_vb := by dsimp [A_vb]; positivity
  obtain ⟨C_vb, hCvbPos, hVb⟩ := vBounds_of_smallTypeII hFouvry hSmallDiv ha hε hAvbPos le_rfl
    (by norm_num : (0 : ℝ) < 1 / 128) (by norm_num : (1 : ℝ) / 128 ≤ 1) hCSW
  have hEv : ∀ᶠ x : ℝ in atTop,
      (8 : ℝ) ≤ x ^ (5 * ε₁) ∧ (4 : ℝ) ≤ x ^ ((1 : ℝ) / 300) ∧ (64 : ℝ) ≤ x ^ ((1 : ℝ) / 2) := by
    have h1 := (tendsto_rpow_atTop (show 0 < 5 * ε₁ by positivity)).eventually_ge_atTop (8 : ℝ)
    have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 300)).eventually_ge_atTop (4 : ℝ)
    have h3 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop (64 : ℝ)
    filter_upwards [h1, h2, h3] with x h1 h2 h3; exact ⟨h1, h2, h3⟩
  obtain ⟨x_ev, hxEv⟩ := eventually_atTop.mp hEv
  let x₀ : ℝ := max x_s2 (max 16 x_ev)
  refine ⟨12 * (C_s2 + C_vb), by positivity, x₀, (le_max_left 16 x_ev).trans (le_max_right _ _), ?_⟩
  intro x Q₁ Q₂ L U hx0 hReg hQlo hLlo hUhi y₁ z₁
  have hxS2 : x_s2 ≤ x := (le_max_left _ _).trans hx0
  have hx16 : 16 ≤ x := (le_max_left 16 x_ev).trans ((le_max_right _ _).trans hx0)
  obtain ⟨h8eps, h4_300, h64_half⟩ := hxEv x ((le_max_right 16 x_ev).trans ((le_max_right _ _).trans hx0))
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hQ1 := hReg.1
  have hQ2 := hReg.2.1
  have hQ34 : Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) :=
    (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε]))
  obtain ⟨hY1_100, _, hY1z1, _⟩ := y1Param_bounds_of_region hε hx16 hReg hQlo
  have hY1pos : 0 < y₁ := lt_of_lt_of_le (by positivity) hY1_100
  have hY1ge1 : 1 ≤ y₁ := (Real.one_le_rpow (by linarith only [hx16]) (by norm_num)).trans hY1_100
  have hZ1ge1 : 1 ≤ z₁ := hY1ge1.trans hY1z1
  have hLgeX4 : x / 4 ≤ (L : ℝ) := by
    have h1 : x / 2 - 1 < (⌊x / 2⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (x / 2)]
    have h2 : (⌊x / 2⌋₊ : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hLlo
    linarith only [h1, h2, hx16]
  have hL1 : 1 ≤ L := by have : 1 ≤ ⌊x / 2⌋₊ := Nat.le_floor (by norm_num; linarith only [hx16]); omega
  have hUle2X : (U : ℝ) ≤ 2 * x := (Nat.cast_le.mpr hUhi).trans (Nat.floor_le (by linarith only [hxPos]))
  have hZ1leX : z₁ ≤ x := (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16])
    (show (1 : ℝ) / 7 + 5 * ε₁ ≤ 1 by linarith only [hε1Le])).trans_eq (Real.rpow_one x)
  have hz1Lt : z₁ < x / 4 := by
    have h1 : 4 * z₁ < x := by
      calc 4 * z₁ ≤ x ^ ((1 : ℝ) / 300) * x ^ ((1 : ℝ) / 7 + 5 * ε₁) :=
            mul_le_mul_of_nonneg_right h4_300 (by positivity)
        _ = x ^ ((1 : ℝ) / 300 + 1 / 7 + 5 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
        _ < x ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith only [hx16]) (by linarith only [hε1Le])
        _ = x := Real.rpow_one x
    linarith only [h1]
  let one1 : ℕ → ℂ := fun u => if u = 1 then (1 : ℂ) else 0
  obtain ⟨hDivOne, hRoughOne, hSWOne, hSWOneP'⟩ := h5SieveAsymptotic_one1_restrict_props (x := x) (B₀ := 1) le_rfl hCSWpPos
  let ν : ℕ → ℂ := fun n => if n ∈ Finset.Icc 1 U then 1 else 0
  have hDivν : DivisorBounded 1 ν := fun n hn => by
    have hd1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩⟩
    dsimp [ν]; split_ifs <;> simp [hd1]
  let π₁ : ℕ → ℂ := fun p =>
    if p ∈ Finset.Icc (⌊y₁⌋₊ + 1) ⌊z₁⌋₊ then (if p.Prime ∧ z0Param x < (p : ℝ) then 1 else 0) else 0
  obtain ⟨hDivπ1, hRoughπ1, hSWπ1⟩ := h5SieveAsymptotic_prime_restrict_props (L_p := ⌊y₁⌋₊ + 1) (U_p := ⌊z₁⌋₊)
    (C_SW := C_SW_p) le_rfl hCSWpPos (fun _ => le_rfl) (fun N hN3 hN300 hN2x => hSWp x N hx16 hN3 hN300 hN2x)
  let k_P : ℕ := Nat.log 2 ⌊z₁⌋₊ + 1
  let k_N : ℕ := Nat.log 2 U + 1
  have hkPle : (k_P : ℝ) ≤ 3 * Real.log x := h5SieveAsymptotic_nat_log2_add_one_le_three_log hx16 (Nat.floor_mono hZ1leX)
  have hkNle : (k_N : ℝ) ≤ 4 * Real.log x := h5SieveAsymptotic_nat_log2_add_one_le_four_log hx16 (by linarith only [hUle2X, hxPos])
  have hEach1 : ∀ jP ∈ Finset.range k_P, ∀ jN ∈ Finset.range k_N,
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
            if p * n ∈ Finset.Icc L U then (if IsRoughGe (p : ℝ) n then π₁ p * ν n else 0) * apWeightC a (q₁ * q₂) (p * n) else 0‖) ≤
      (C_s2 + C_vb) * x / (Real.log x) ^ A_dy := by
    intro jP _ jN _
    let P : ℝ := (2 : ℝ) ^ jP * 1
    let N : ℝ := (2 : ℝ) ^ jN * 1
    have hP1 : 1 ≤ P := by dsimp [P]; rw [mul_one]; exact one_le_pow₀ (by norm_num)
    have hN1 : 1 ≤ N := by dsimp [N]; rw [mul_one]; exact one_le_pow₀ (by norm_num)
    by_cases hNonzero : ∃ p ∈ dyadicIoc P, ∃ n ∈ dyadicIoc N, p * n ∈ Finset.Icc L U ∧ π₁ p ≠ 0
    · obtain ⟨p₀, hp0, n₀, hn0, hp0n0, hπ0ne⟩ := hNonzero
      have hp0In : p₀ ∈ Finset.Icc (⌊y₁⌋₊ + 1) ⌊z₁⌋₊ := by by_contra h; exact hπ0ne (by simp only [π₁, h, ↓reduceIte])
      have hp0GtP : P < (p₀ : ℝ) := by
        have : (⌊P⌋₊ : ℝ) + 1 ≤ (p₀ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hp0).1
        linarith [Nat.lt_floor_add_one P]
      have hn0GtN : N < (n₀ : ℝ) := by
        have : (⌊N⌋₊ : ℝ) + 1 ≤ (n₀ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn0).1
        linarith [Nat.lt_floor_add_one N]
      have hp0Le2P : (p₀ : ℝ) ≤ 2 * P := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hp0).2).trans (Nat.floor_le (by linarith only [hP1]))
      have hn0Le2N : (n₀ : ℝ) ≤ 2 * N := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn0).2).trans (Nat.floor_le (by linarith only [hN1]))
      have hp0LeZ1 : (p₀ : ℝ) ≤ z₁ := (Nat.cast_le.mpr (Finset.mem_Icc.mp hp0In).2).trans (Nat.floor_le (by positivity))
      have hPleZ1 : P ≤ z₁ := (hp0GtP.trans_le hp0LeZ1).le
      have hY1lt2P : y₁ < 2 * P := by
        have h1 : y₁ < (p₀ : ℝ) := (Nat.floor_lt hY1pos.le).mp (by have := (Finset.mem_Icc.mp hp0In).1; omega)
        linarith only [h1, hp0Le2P]
      have hPNhi : P * N ≤ 2 * x := by
        have h1 : P * N < (p₀ : ℝ) * (n₀ : ℝ) := mul_lt_mul'' hp0GtP hn0GtN (by linarith only [hP1]) (by linarith only [hN1])
        have h2 : (p₀ : ℝ) * (n₀ : ℝ) ≤ (U : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hp0n0).2
        linarith only [h1, h2, hUle2X]
      have hPNlo : x / 16 ≤ P * N := by
        have h1 : (L : ℝ) ≤ (p₀ : ℝ) * (n₀ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hp0n0).1
        have h2 : (p₀ : ℝ) * (n₀ : ℝ) ≤ 4 * (P * N) := by nlinarith only [hp0Le2P, hn0Le2N, hP1, hN1]
        linarith only [hLgeX4, h1, h2]
      have hN10 : x ^ ((1 : ℝ) / 10) ≤ N := by
        have h1 : x ^ ((1 : ℝ) / 10) * P ≤ N * P := by
          calc x ^ ((1 : ℝ) / 10) * P ≤ x ^ ((1 : ℝ) / 10) * z₁ := mul_le_mul_of_nonneg_left hPleZ1 (by positivity)
            _ = x ^ ((1 : ℝ) / 10 + 1 / 7 + 5 * ε₁) := by dsimp [z₁, z1Param]; rw [← Real.rpow_add hxPos]; congr 1; ring
            _ ≤ x / 16 := by
              rw [le_div_iff₀ (by norm_num)]
              have h16 : (16 : ℝ) ≤ x ^ ((1 : ℝ) / 2) := by linarith only [h64_half]
              calc x ^ ((1 : ℝ) / 10 + 1 / 7 + 5 * ε₁) * 16 ≤ x ^ ((1 : ℝ) / 10 + 1 / 7 + 5 * ε₁) * x ^ ((1 : ℝ) / 2) :=
                    mul_le_mul_of_nonneg_left h16 (by positivity)
                _ = x ^ ((1 : ℝ) / 10 + 1 / 7 + 5 * ε₁ + 1 / 2) := by rw [← Real.rpow_add hxPos]
                _ ≤ x := by
                    simpa only [Real.rpow_one] using
                      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16])
                        (show (1 : ℝ) / 10 + 1 / 7 + 5 * ε₁ + 1 / 2 ≤ 1 by linarith only [hε1Le]))
            _ ≤ N * P := by linarith only [hPNlo]
        exact le_of_mul_le_mul_right h1 (by linarith only [hP1])
      have hDEP : x ^ (1 - 25 * ε₁) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ ((1 : ℝ) / 2) * ((1 : ℝ) / 2) * P := by
        have h1 : x ^ (1 - 25 * ε₁) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ y₁ / 8 := by
          dsimp [y₁, y1Param]
          rw [div_div, mul_comm _ 8, ← div_div]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          rw [le_div_iff₀ (by norm_num)]
          calc x ^ (1 - 25 * ε₁) * 8 ≤ x ^ (1 - 25 * ε₁) * x ^ (5 * ε₁) := mul_le_mul_of_nonneg_left h8eps (by positivity)
            _ = x ^ (1 - 20 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
        linarith only [h1, hY1lt2P]
      have hSep := hSep2 x Q₁ Q₂ P N C_vb L U (fun p n => if IsRoughGe (p : ℝ) n then π₁ p * ν n else 0)
        hxS2 hQ1 hQ2 hQ34 hP1 hN10 (by linarith only [hPNhi]) hL1 hCvbPos.le
      refine hSep ?_ ?_
      · intro p hp n hn
        have hpn1 : 1 ≤ p * n := Nat.mul_pos (by have := (Finset.mem_Ioc.mp hp).1; omega) (by have := (Finset.mem_Ioc.mp hn).1; omega)
        have hd1 : (1 : ℝ) ≤ ((p * n).divisors.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩⟩
        split_ifs
        · rw [norm_mul]; dsimp [π₁, ν]
          have h1 : ‖(if p ∈ Finset.Icc (⌊y₁⌋₊ + 1) ⌊z₁⌋₊ then if p.Prime ∧ z0Param x < (p : ℝ) then (1 : ℂ) else 0 else 0)‖ ≤ 1 := by
            split_ifs <;> simp
          have h2 : ‖(if n ∈ Finset.Icc 1 U then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
          calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
            _ ≤ ((p * n).divisors.card : ℝ) ^ 1 := by rw [pow_one]; exact hd1
        · rw [norm_zero]; exact pow_nonneg (Nat.cast_nonneg _) _
      · intro P₁ P₂ N₁ N₂ hP1_lt hP2le hN1_lt hN2le
        have hBoxEq : ∀ q : ℕ,
            (∑ p ∈ Finset.Icc P₁ P₂, ∑ n ∈ Finset.Icc N₁ N₂,
              (if IsRoughGe (p : ℝ) n then π₁ p * ν n else 0) * apWeightC a q (p * n)) =
            ∑ d ∈ Finset.Icc 1 1, ∑ e ∈ Finset.Icc 1 1, ∑ p ∈ Finset.Icc P₁ P₂,
              ∑ m ∈ Finset.Icc 1 1, ∑ n ∈ Finset.Icc N₁ N₂,
                if (if true then IsRoughGt (p : ℝ) d else IsRoughGe (p : ℝ) d) ∧ IsRoughGe (p : ℝ) n
                then one1 d * one1 e * π₁ p * one1 m * ν n * apWeightC a q (d * e * p * m * n) else 0 := fun q => by
          simp only [Finset.Icc_self, Finset.sum_singleton, ↓reduceIte, one1, one_mul, mul_one]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun n _ => ?_
          have hR1 : IsRoughGt (p : ℝ) 1 := fun r hr hr1 => absurd (Nat.eq_one_of_dvd_one hr1) hr.ne_one
          simp only [hR1, true_and]; split_ifs <;> ring
        simp_rw [hBoxEq]
        exact hVb x ((1 : ℝ) / 2) ((1 : ℝ) / 2) P ((1 : ℝ) / 2) N Q₁ Q₂ 1 1 1 1 P₁ P₂ 1 1 N₁ N₂
          one1 one1 π₁ one1 ν true hx16 hReg hQlo le_rfl le_rfl hP1 le_rfl (by linarith only [hN1])
          (by linarith only [hZ1ge1]) (by linarith only [hZ1ge1]) hPleZ1 hDEP
          (by linarith only [hPNlo, show ((1 : ℝ) / 2) * ((1 : ℝ) / 2) * P * ((1 : ℝ) / 2) * N = P * N / 8 by ring])
          (by linarith only [hPNhi, hxPos, show ((1 : ℝ) / 2) * ((1 : ℝ) / 2) * P * ((1 : ℝ) / 2) * N = P * N / 8 by ring])
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP1_lt hP2le
          (by norm_num) (by norm_num) hN1_lt hN2le
          hDivOne hDivOne hDivπ1 hDivOne hDivν hRoughOne hRoughOne hRoughπ1
          (fun P' => hSWOneP' ((1 : ℝ) / 2) P') (hSWOne ((1 : ℝ) / 2)) (hSWπ1 P)
    · push Not at hNonzero
      have hZ : ∀ q : ℕ, (∑ p ∈ dyadicIoc P, ∑ n ∈ dyadicIoc N,
          if p * n ∈ Finset.Icc L U then (if IsRoughGe (p : ℝ) n then π₁ p * ν n else 0) * apWeightC a q (p * n) else 0) = 0 :=
        fun q => Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun n hn => by
          by_cases hLU : p * n ∈ Finset.Icc L U
          · simp [hLU, hNonzero p hp n hn hLU]
          · simp [hLU]
      dsimp only [P, N] at hZ
      calc _ = ∑ _q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
                ∑ _q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs), (0 : ℝ) :=
            Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => by rw [hZ (q₁ * q₂), norm_zero]
        _ = 0 := by simp
        _ ≤ _ := by positivity
  simp_rw [sieveAsymptotic_vterm_r0_part1_rewrite hY1pos (by positivity) hLgeX4 hz1Lt]
  have hTri : ∀ q₁ q₂ : ℕ,
      ‖∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N,
        ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
          if p * n ∈ Finset.Icc L U then (if IsRoughGe (p : ℝ) n then π₁ p * ν n else 0) * apWeightC a (q₁ * q₂) (p * n) else 0‖ ≤
      ∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N,
        ‖∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
          if p * n ∈ Finset.Icc L U then (if IsRoughGe (p : ℝ) n then π₁ p * ν n else 0) * apWeightC a (q₁ * q₂) (p * n) else 0‖ :=
    fun _ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
  have hSw := h5SieveAsymptotic_sieveAsymptotic_sum_swap_2_2
    ((dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs))
    ((dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs))
    (Finset.range k_P) (Finset.range k_N)
    (fun q₁ q₂ jP jN =>
      ‖∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
        if p * n ∈ Finset.Icc L U then (if IsRoughGe (p : ℝ) n then π₁ p * ν n else 0) * apWeightC a (q₁ * q₂) (p * n) else 0‖)
  calc _ ≤ ∑ jP ∈ Finset.range k_P, ∑ _jN ∈ Finset.range k_N, ((C_s2 + C_vb) * x / (Real.log x) ^ A_dy) :=
        ((Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => hTri q₁ q₂).trans_eq hSw).trans
          (Finset.sum_le_sum fun jP hjP => Finset.sum_le_sum fun jN hjN => hEach1 jP hjP jN hjN)
    _ = (k_P : ℝ) * (k_N : ℝ) * ((C_s2 + C_vb) * x / (Real.log x) ^ A_dy) := by simp [mul_assoc]
    _ ≤ (3 * Real.log x) * (4 * Real.log x) * ((C_s2 + C_vb) * x / (Real.log x) ^ A_dy) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hkPle hkNle (Nat.cast_nonneg _) (by positivity)) (by positivity)
    _ = 12 * (C_s2 + C_vb) * x * ((Real.log x) ^ 2 / (Real.log x) ^ (A + 3)) := by dsimp [A_dy]; ring
    _ ≤ 12 * (C_s2 + C_vb) * x * (1 / (Real.log x) ^ A) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hlogPos A), one_mul,
          ← Real.rpow_two (Real.log x), ← Real.rpow_add hlogPos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogGe2]) (by linarith only [hA])
    _ = 12 * (C_s2 + C_vb) * x / (Real.log x) ^ A := by ring


private lemma sieveAsymptotic_vterm_r0_part2_rewrite
    {a : ℤ} {x y₁ z₁ : ℝ} {L U q : ℕ}
    (hY1pos : 0 < y₁) (hZ1nn : 0 ≤ z₁) (hLgeX4 : x / 4 ≤ (L : ℝ)) (hProdLt : y₁ * z₁ < x / 4) :
    let k_D : ℕ := Nat.log 2 ⌊y₁⌋₊ + 1
    let k_P : ℕ := Nat.log 2 ⌊z₁⌋₊ + 1
    let k_N : ℕ := Nat.log 2 U + 1
    let α_d : ℕ → ℂ := fun d => if d ∈ Finset.Icc 1 ⌊y₁⌋₊ then (buchstabAlpha (z0Param x) z₁ d : ℂ) else 0
    let π_p : ℕ → ℂ := fun p => if p ∈ Finset.Icc 1 ⌊z₁⌋₊ then (if p.Prime ∧ z0Param x < (p : ℝ) then 1 else 0) else 0
    let ν : ℕ → ℂ := fun n => if n ∈ Finset.Icc 1 U then 1 else 0
    (∑ d ∈ Finset.Ioc 1 ⌊y₁⌋₊,
      ∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
        ∑ n ∈ Finset.Icc 1 U,
          if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L U
          then (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a q (d * p * n) else 0) =
    ∑ jD ∈ Finset.range k_D, ∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N,
      ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
        if (if true then y₁ < (d : ℝ) * (p : ℝ) else True) ∧ d * p * n ∈ Finset.Icc L U
        then (if IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n then α_d d * π_p p * ν n else 0) * apWeightC a q (d * p * n)
        else 0 := by
  intro k_D k_P k_N α_d π_p ν
  have hSwap :
      (∑ jD ∈ Finset.range k_D, ∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N,
        ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
          if (if true then y₁ < (d : ℝ) * (p : ℝ) else True) ∧ d * p * n ∈ Finset.Icc L U
          then (if IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n then α_d d * π_p p * ν n else 0) * apWeightC a q (d * p * n) else 0) =
      ∑ d ∈ (Finset.range k_D).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
        ∑ p ∈ (Finset.range k_P).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
          ∑ n ∈ (Finset.range k_N).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
            if (if true then y₁ < (d : ℝ) * (p : ℝ) else True) ∧ d * p * n ∈ Finset.Icc L U
            then (if IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n then α_d d * π_p p * ν n else 0) * apWeightC a q (d * p * n) else 0 := by
    have h1 : ∀ jD jP : ℕ,
        (∑ jN ∈ Finset.range k_N, ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1),
          ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
            if (if true then y₁ < (d : ℝ) * (p : ℝ) else True) ∧ d * p * n ∈ Finset.Icc L U
            then (if IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n then α_d d * π_p p * ν n else 0) * apWeightC a q (d * p * n) else 0) =
        ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1),
          ∑ n ∈ (Finset.range k_N).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
            if (if true then y₁ < (d : ℝ) * (p : ℝ) else True) ∧ d * p * n ∈ Finset.Icc L U
            then (if IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n then α_d d * π_p p * ν n else 0) * apWeightC a q (d * p * n) else 0 := fun jD jP => by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => ?_
      exact (Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by norm_num : (0 : ℝ) ≤ 1) k_N)).symm
    have h2 : ∀ jD : ℕ,
        (∑ jP ∈ Finset.range k_P, ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1),
          ∑ n ∈ (Finset.range k_N).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
            if (if true then y₁ < (d : ℝ) * (p : ℝ) else True) ∧ d * p * n ∈ Finset.Icc L U
            then (if IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n then α_d d * π_p p * ν n else 0) * apWeightC a q (d * p * n) else 0) =
        ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1),
          ∑ p ∈ (Finset.range k_P).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
            ∑ n ∈ (Finset.range k_N).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
              if (if true then y₁ < (d : ℝ) * (p : ℝ) else True) ∧ d * p * n ∈ Finset.Icc L U
              then (if IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n then α_d d * π_p p * ν n else 0) * apWeightC a q (d * p * n) else 0 := fun jD => by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
      exact (Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by norm_num : (0 : ℝ) ≤ 1) k_P)).symm
    calc _ = ∑ jD ∈ Finset.range k_D, ∑ jP ∈ Finset.range k_P,
              ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1),
                ∑ n ∈ (Finset.range k_N).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
                  if (if true then y₁ < (d : ℝ) * (p : ℝ) else True) ∧ d * p * n ∈ Finset.Icc L U
                  then (if IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n then α_d d * π_p p * ν n else 0) * apWeightC a q (d * p * n) else 0 :=
          Finset.sum_congr rfl fun jD _ => Finset.sum_congr rfl fun jP _ => h1 jD jP
      _ = ∑ jD ∈ Finset.range k_D, ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1),
            ∑ p ∈ (Finset.range k_P).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
              ∑ n ∈ (Finset.range k_N).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)),
                if (if true then y₁ < (d : ℝ) * (p : ℝ) else True) ∧ d * p * n ∈ Finset.Icc L U
                then (if IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n then α_d d * π_p p * ν n else 0) * apWeightC a q (d * p * n) else 0 :=
          Finset.sum_congr rfl fun jD _ => h2 jD
      _ = _ := (Finset.sum_biUnion (pairwiseDisjoint_dyadicIoc_pow2 (by norm_num : (0 : ℝ) ≤ 1) k_D)).symm
  rw [hSwap]
  have hSubD := h5SieveAsymptotic_Ioc_one_subset_biUnion_dyadicIoc ⌊y₁⌋₊
  have hSubP : (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)) ⊆
      (Finset.range k_P).biUnion (fun j => dyadicIoc ((2 : ℝ) ^ j * 1)) :=
    fun p hp => h5SieveAsymptotic_Ioc_one_subset_biUnion_dyadicIoc ⌊z₁⌋₊
      (Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hp).2.1.one_lt, (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩)
  have hSubN := h5SieveAsymptotic_Ioc_one_subset_biUnion_dyadicIoc U
  rw [← Finset.sum_subset hSubD]
  · refine Finset.sum_congr rfl fun d hd => ?_
    have hdI : d ∈ Finset.Icc 1 ⌊y₁⌋₊ := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hd).1; omega, (Finset.mem_Ioc.mp hd).2⟩
    rw [← Finset.sum_subset hSubP]
    · refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨hpI, hpPr, hpZ0⟩ := Finset.mem_filter.mp hp
      have hNoN1 : (if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) 1 ∧ d * p * 1 ∈ Finset.Icc L U
          then (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a q (d * p * 1) else 0) = 0 := by
        split_ifs with hc
        · exfalso
          have hdLe : (d : ℝ) ≤ y₁ := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hd).2).trans (Nat.floor_le hY1pos.le)
          have hpLe : (p : ℝ) ≤ z₁ := (Nat.cast_le.mpr (Finset.mem_Icc.mp hpI).2).trans (Nat.floor_le hZ1nn)
          have hLleDP : x / 4 ≤ (d : ℝ) * (p : ℝ) :=
            hLgeX4.trans (by exact_mod_cast (show L ≤ d * p by simpa using (Finset.mem_Icc.mp hc.2.2.2).1))
          have h2 := mul_le_mul hdLe hpLe (Nat.cast_nonneg _) hY1pos.le
          linarith only [h2, hLleDP, hProdLt]
        · rfl
      by_cases hU0 : U = 0
      · subst hU0; simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty]
        refine (Finset.sum_eq_zero fun n _ => ?_).symm
        have hNotI : n ∉ Finset.Icc 1 0 := by simp
        split_ifs <;> simp only [ν, hNotI, ↓reduceIte, mul_zero, zero_mul]
      · have hIcc1 : Finset.Icc 1 U = insert 1 (Finset.Ioc 1 U) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
        rw [hIcc1, Finset.sum_insert (by simp), hNoN1, zero_add, ← Finset.sum_subset hSubN]
        · refine Finset.sum_congr rfl fun n hn => ?_
          have hnI : n ∈ Finset.Icc 1 U := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hn).1; omega, (Finset.mem_Ioc.mp hn).2⟩
          simp only [α_d, π_p, ν, hdI, hpI, hpPr, hpZ0, and_self, hnI, ↓reduceIte, mul_one]
          by_cases hAll : y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L U
          · simp only [hAll.1, hAll.2.1, hAll.2.2.1, hAll.2.2.2, and_self, ↓reduceIte]
          · simp only [hAll, ↓reduceIte]
            split_ifs with hA hB
            · exact (hAll ⟨hA.1, hB.1, hB.2, hA.2⟩).elim
            · simp
            · rfl
        · intro n hn hnNot
          have hnGt1 : 1 < n := by
            obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hn
            have hfl : 1 ≤ ⌊(2 : ℝ) ^ j * 1⌋₊ := Nat.le_floor (by rw [mul_one]; exact one_le_pow₀ (by norm_num))
            exact lt_of_le_of_lt hfl (Finset.mem_Ioc.mp hj).1
          have hnNotI : n ∉ Finset.Icc 1 U := fun hm => hnNot (Finset.mem_Ioc.mpr ⟨hnGt1, (Finset.mem_Icc.mp hm).2⟩)
          split_ifs <;> simp only [ν, hnNotI, ↓reduceIte, mul_zero, zero_mul]
    · intro p _ hpNot
      refine Finset.sum_eq_zero fun n _ => ?_
      have hπ0 : π_p p = 0 := by
        dsimp [π_p]; split_ifs with hI hPr
        · exact (hpNot (Finset.mem_filter.mpr ⟨hI, hPr⟩)).elim
        · rfl
        · rfl
      split_ifs <;> simp [hπ0]
  · intro d hd hdNot
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun n _ => ?_
    have hdGt1 : 1 < d := by
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hd
      have hfl : 1 ≤ ⌊(2 : ℝ) ^ j * 1⌋₊ := Nat.le_floor (by rw [mul_one]; exact one_le_pow₀ (by norm_num))
      exact lt_of_le_of_lt hfl (Finset.mem_Ioc.mp hj).1
    have hdNotI : d ∉ Finset.Icc 1 ⌊y₁⌋₊ := fun hm => hdNot (Finset.mem_Ioc.mpr ⟨hdGt1, (Finset.mem_Icc.mp hm).2⟩)
    split_ifs <;> simp only [α_d, hdNotI, ↓reduceIte, zero_mul]


private lemma sieveAsymptotic_vterm_r0_part2_le
    (hGRH : ExploreCentralWindowType2.GrhHyp)
    (hFouvry : PropFouvryHyp) (hSmallDiv : PropSmallDivisorHyp)
    {a : ℤ} (ha : a ≠ 0) {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ : ℝ) (L U : ℕ),
        x₀ ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        ⌊x / 2⌋₊ ≤ L → U ≤ ⌊2 * x⌋₊ →
        let y₁ := y1Param x ε Q₁ Q₂
        let z₁ := z1Param x ε
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ d ∈ Finset.Ioc 1 ⌊y₁⌋₊,
              ∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
                ∑ n ∈ Finset.Icc 1 U,
                  if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L U
                  then (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a (q₁ * q₂) (d * p * n) else 0‖ ≤
          C * x / (Real.log x) ^ A := by
  let ε₁ : ℝ := internalEps ε
  obtain ⟨hε1Pos, hε1Le, _⟩ := internalEps_props hε
  obtain ⟨C_SW_d, hCSWdPos, hSWd⟩ := siegelWalfiszSubinterval_buchstabAlpha_all_P' hGRH (by norm_num : (0 : ℝ) < 1 / 300)
  obtain ⟨C_SW_p, hCSWpPos, hSWp⟩ := siegelWalfiszSubinterval_prime hGRH (by norm_num : (0 : ℝ) < 1 / 300)
  let C_SW : ℝ → ℝ := fun A' => max (C_SW_d A') (C_SW_p A')
  have hCSWPos : ∀ A', 0 < C_SW A' := fun A' => lt_of_lt_of_le (hCSWdPos A') (le_max_left _ _)
  have hCSW : ∀ A', 1 < A' → 0 < C_SW A' := fun A' _ => hCSWPos A'
  let A_dy : ℝ := A + 3
  have hAdyPos : 0 < A_dy := by dsimp [A_dy]; linarith only [hA]
  obtain ⟨C_s3, hCs3Pos, x_s3, hxs3_16, hSep3⟩ := h5SieveAsymptotic_sep_prod3_le 1 a A_dy 2 hAdyPos (by norm_num)
  let C_K3 : ℕ := ⌈2 * A_dy + (2 : ℝ) ^ (4 * 1 + 6) + 300⌉₊
  let A_vb : ℝ := A_dy + (3 * C_K3 : ℝ)
  have hAvbPos : 0 < A_vb := by dsimp [A_vb]; positivity
  obtain ⟨C_vb, hCvbPos, hVb⟩ := vBounds_of_smallTypeII hFouvry hSmallDiv ha hε hAvbPos le_rfl
    (by norm_num : (0 : ℝ) < 1 / 128) (by norm_num : (1 : ℝ) / 128 ≤ 1) hCSW
  have hEv : ∀ᶠ x : ℝ in atTop,
      (8 : ℝ) ≤ x ^ (5 * ε₁) ∧ (4 : ℝ) ≤ x ^ ((1 : ℝ) / 300) ∧ (64 : ℝ) ≤ x ^ ((1 : ℝ) / 2) := by
    have h1 := (tendsto_rpow_atTop (show 0 < 5 * ε₁ by positivity)).eventually_ge_atTop (8 : ℝ)
    have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 300)).eventually_ge_atTop (4 : ℝ)
    have h3 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop (64 : ℝ)
    filter_upwards [h1, h2, h3] with x h1 h2 h3; exact ⟨h1, h2, h3⟩
  obtain ⟨x_ev, hxEv⟩ := eventually_atTop.mp hEv
  let x₀ : ℝ := max x_s3 (max 16 x_ev)
  refine ⟨36 * (C_s3 + C_vb), by positivity, x₀, (le_max_left 16 x_ev).trans (le_max_right _ _), ?_⟩
  intro x Q₁ Q₂ L U hx0 hReg hQlo hLlo hUhi y₁ z₁
  have hxS3 : x_s3 ≤ x := (le_max_left _ _).trans hx0
  have hx16 : 16 ≤ x := (le_max_left 16 x_ev).trans ((le_max_right _ _).trans hx0)
  obtain ⟨h8eps, h4_300, h64_half⟩ := hxEv x ((le_max_right 16 x_ev).trans ((le_max_right _ _).trans hx0))
  have hxPos : 0 < x := by linarith only [hx16]
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hlogGe2 : 2 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hx16
    have h16 : Real.log 16 = 4 * Real.log 2 := by rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; ring
    linarith [Real.log_two_gt_d9]
  have hQ1 := hReg.1
  have hQ2 := hReg.2.1
  have hQ34 : Q₁ * Q₂ ≤ x ^ ((3 : ℝ) / 4) :=
    (maynardModuliRegion_smallTypeII_bounds hx16 hReg).1.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) (by linarith only [hε]))
  obtain ⟨hY1_100, hY1_16, hY1z1, _⟩ := y1Param_bounds_of_region hε hx16 hReg hQlo
  have hY1pos : 0 < y₁ := lt_of_lt_of_le (by positivity) hY1_100
  have hY1ge1 : 1 ≤ y₁ := (Real.one_le_rpow (by linarith only [hx16]) (by norm_num)).trans hY1_100
  have hZ1ge1 : 1 ≤ z₁ := hY1ge1.trans hY1z1
  have hLgeX4 : x / 4 ≤ (L : ℝ) := by
    have h1 : x / 2 - 1 < (⌊x / 2⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (x / 2)]
    have h2 : (⌊x / 2⌋₊ : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hLlo
    linarith only [h1, h2, hx16]
  have hL1 : 1 ≤ L := by have : 1 ≤ ⌊x / 2⌋₊ := Nat.le_floor (by norm_num; linarith only [hx16]); omega
  have hUle2X : (U : ℝ) ≤ 2 * x := (Nat.cast_le.mpr hUhi).trans (Nat.floor_le (by linarith only [hxPos]))
  have hY1leX : y₁ ≤ x := hY1_16.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16])
    (by linarith only [hε1Pos])).trans_eq (Real.rpow_one x))
  have hZ1leX : z₁ ≤ x := (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16])
    (show (1 : ℝ) / 7 + 5 * ε₁ ≤ 1 by linarith only [hε1Le])).trans_eq (Real.rpow_one x)
  have hProdLt : y₁ * z₁ < x / 4 := by
    have h1 : 4 * (y₁ * z₁) < x := by
      calc 4 * (y₁ * z₁) ≤ x ^ ((1 : ℝ) / 300) * (x ^ ((1 : ℝ) / 16 - (305 : ℝ) / 16 * ε₁) * z₁) :=
            mul_le_mul h4_300 (mul_le_mul_of_nonneg_right hY1_16 (by positivity)) (by positivity) (by positivity)
        _ = x ^ ((1 : ℝ) / 300 + (1 / 16 - 305 / 16 * ε₁) + (1 / 7 + 5 * ε₁)) := by
            dsimp [z₁, z1Param]; rw [← Real.rpow_add hxPos, ← Real.rpow_add hxPos]; congr 1; ring
        _ < x ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by linarith only [hx16]) (by linarith only [hε1Pos])
        _ = x := Real.rpow_one x
    linarith only [h1]
  let one1 : ℕ → ℂ := fun u => if u = 1 then (1 : ℂ) else 0
  obtain ⟨hDivOne, hRoughOne, hSWOne, _⟩ := h5SieveAsymptotic_one1_restrict_props (x := x) (B₀ := 1) le_rfl hCSWPos
  let ν : ℕ → ℂ := fun n => if n ∈ Finset.Icc 1 U then 1 else 0
  have hDivν : DivisorBounded 1 ν := fun n hn => by
    have hd1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩⟩
    dsimp [ν]; split_ifs <;> simp [hd1]
  let α_d : ℕ → ℂ := fun d => if d ∈ Finset.Icc 1 ⌊y₁⌋₊ then (buchstabAlpha (z0Param x) z₁ d : ℂ) else 0
  let π_p : ℕ → ℂ := fun p => if p ∈ Finset.Icc 1 ⌊z₁⌋₊ then (if p.Prime ∧ z0Param x < (p : ℝ) then 1 else 0) else 0
  obtain ⟨hDivα, hRoughα, hSWα⟩ := h5SieveAsymptotic_buchstabAlpha_restrict_props (z₁ := z₁) (y₁ := y₁) (C_SW := C_SW)
    le_rfl hx16 hCSWdPos (fun A' => le_max_left _ _) (fun N P' hN3 hN300 hN2x => hSWd x N z₁ P' hx16 hN3 hN300 hN2x)
  obtain ⟨hDivπ, hRoughπ, hSWπ⟩ := h5SieveAsymptotic_prime_restrict_props (L_p := 1) (U_p := ⌊z₁⌋₊) (C_SW := C_SW)
    le_rfl hCSWpPos (fun A' => le_max_right _ _) (fun N hN3 hN300 hN2x => hSWp x N hx16 hN3 hN300 hN2x)
  let k_D : ℕ := Nat.log 2 ⌊y₁⌋₊ + 1
  let k_P : ℕ := Nat.log 2 ⌊z₁⌋₊ + 1
  let k_N : ℕ := Nat.log 2 U + 1
  have hkDle : (k_D : ℝ) ≤ 3 * Real.log x := h5SieveAsymptotic_nat_log2_add_one_le_three_log hx16 (Nat.floor_mono hY1leX)
  have hkPle : (k_P : ℝ) ≤ 3 * Real.log x := h5SieveAsymptotic_nat_log2_add_one_le_three_log hx16 (Nat.floor_mono hZ1leX)
  have hkNle : (k_N : ℝ) ≤ 4 * Real.log x := h5SieveAsymptotic_nat_log2_add_one_le_four_log hx16 (by linarith only [hUle2X, hxPos])
  have hEach2 : ∀ jD ∈ Finset.range k_D, ∀ jP ∈ Finset.range k_P, ∀ jN ∈ Finset.range k_N,
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          ‖∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
            if (if true then y₁ < (d : ℝ) * (p : ℝ) else True) ∧ d * p * n ∈ Finset.Icc L U
            then (if IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n then α_d d * π_p p * ν n else 0) * apWeightC a (q₁ * q₂) (d * p * n)
            else 0‖) ≤
      (C_s3 + C_vb) * x / (Real.log x) ^ A_dy := by
    intro jD _ jP _ jN _
    let D : ℝ := (2 : ℝ) ^ jD * 1
    let P : ℝ := (2 : ℝ) ^ jP * 1
    let N : ℝ := (2 : ℝ) ^ jN * 1
    have hD1 : 1 ≤ D := by dsimp [D]; rw [mul_one]; exact one_le_pow₀ (by norm_num)
    have hP1 : 1 ≤ P := by dsimp [P]; rw [mul_one]; exact one_le_pow₀ (by norm_num)
    have hN1 : 1 ≤ N := by dsimp [N]; rw [mul_one]; exact one_le_pow₀ (by norm_num)
    by_cases hNonzero : ∃ d ∈ dyadicIoc D, ∃ p ∈ dyadicIoc P, ∃ n ∈ dyadicIoc N,
        y₁ < (d : ℝ) * (p : ℝ) ∧ d * p * n ∈ Finset.Icc L U ∧ α_d d ≠ 0 ∧ π_p p ≠ 0
    · obtain ⟨d₀, hd0, p₀, hp0, n₀, hn0, hd0p0, hd0p0n0, hαNe, hπNe⟩ := hNonzero
      have hd0In : d₀ ∈ Finset.Icc 1 ⌊y₁⌋₊ := by by_contra h; exact hαNe (by simp only [α_d, h, ↓reduceIte])
      have hp0In : p₀ ∈ Finset.Icc 1 ⌊z₁⌋₊ := by by_contra h; exact hπNe (by simp only [π_p, h, ↓reduceIte])
      have hd0Gt : D < (d₀ : ℝ) := by
        have : (⌊D⌋₊ : ℝ) + 1 ≤ (d₀ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hd0).1
        linarith [Nat.lt_floor_add_one D]
      have hp0Gt : P < (p₀ : ℝ) := by
        have : (⌊P⌋₊ : ℝ) + 1 ≤ (p₀ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hp0).1
        linarith [Nat.lt_floor_add_one P]
      have hn0Gt : N < (n₀ : ℝ) := by
        have : (⌊N⌋₊ : ℝ) + 1 ≤ (n₀ : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn0).1
        linarith [Nat.lt_floor_add_one N]
      have hd0Le2 : (d₀ : ℝ) ≤ 2 * D := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hd0).2).trans (Nat.floor_le (by linarith only [hD1]))
      have hp0Le2 : (p₀ : ℝ) ≤ 2 * P := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hp0).2).trans (Nat.floor_le (by linarith only [hP1]))
      have hn0Le2 : (n₀ : ℝ) ≤ 2 * N := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn0).2).trans (Nat.floor_le (by linarith only [hN1]))
      have hDleY1 : D ≤ y₁ := (hd0Gt.trans_le ((Nat.cast_le.mpr (Finset.mem_Icc.mp hd0In).2).trans (Nat.floor_le hY1pos.le))).le
      have hDleZ1 : D ≤ z₁ := hDleY1.trans hY1z1
      have hPleZ1 : P ≤ z₁ := (hp0Gt.trans_le ((Nat.cast_le.mpr (Finset.mem_Icc.mp hp0In).2).trans (Nat.floor_le (by positivity)))).le
      have hY1lt4DP : y₁ < 4 * (D * P) := by
        have h1 := mul_le_mul hd0Le2 hp0Le2 (Nat.cast_nonneg _) (by linarith only [hD1])
        linarith only [hd0p0, h1, show (2 * D) * (2 * P) = 4 * (D * P) by ring]
      have hMaxDP : x ^ ((1 : ℝ) / 300) ≤ max D P := by
        have hSq : (x ^ ((1 : ℝ) / 300)) ^ 2 ≤ (max D P) ^ 2 := by
          have h1 : (x ^ ((1 : ℝ) / 300)) ^ 2 * 4 ≤ y₁ := by
            calc (x ^ ((1 : ℝ) / 300)) ^ 2 * 4 ≤ (x ^ ((1 : ℝ) / 300)) ^ 2 * x ^ ((1 : ℝ) / 300) :=
                  mul_le_mul_of_nonneg_left h4_300 (by positivity)
              _ = x ^ ((1 : ℝ) / 100) := by
                  rw [sq, ← Real.rpow_add hxPos, ← Real.rpow_add hxPos]; norm_num
              _ ≤ y₁ := hY1_100
          have h2 : D * P ≤ (max D P) ^ 2 := by
            rw [sq]; exact mul_le_mul (le_max_left D P) (le_max_right D P) (by linarith only [hP1]) (by linarith only [hD1, le_max_left D P])
          linarith only [h1, hY1lt4DP, h2]
        exact le_of_pow_le_pow_left₀ (by norm_num) (by linarith only [hD1, le_max_left D P]) hSq
      have hDPNhi : D * P * N ≤ 2 * x := by
        have h1 : D * P * N < (d₀ : ℝ) * (p₀ : ℝ) * (n₀ : ℝ) :=
          mul_lt_mul'' (mul_lt_mul'' hd0Gt hp0Gt (by linarith only [hD1]) (by linarith only [hP1])) hn0Gt (by positivity) (by linarith only [hN1])
        have h2 : (d₀ : ℝ) * (p₀ : ℝ) * (n₀ : ℝ) ≤ (U : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd0p0n0).2
        linarith only [h1, h2, hUle2X]
      have hDPNlo : x / 32 ≤ D * P * N := by
        have h1 : (L : ℝ) ≤ (d₀ : ℝ) * (p₀ : ℝ) * (n₀ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd0p0n0).1
        have h2 : (d₀ : ℝ) * (p₀ : ℝ) * (n₀ : ℝ) ≤ 8 * (D * P * N) := by
          have h12 := mul_le_mul hd0Le2 hp0Le2 (Nat.cast_nonneg _) (by linarith only [hD1])
          have h123 := mul_le_mul h12 hn0Le2 (Nat.cast_nonneg _) (by positivity)
          linarith only [h123, show (2 * D) * (2 * P) * (2 * N) = 8 * (D * P * N) by ring]
        linarith only [hLgeX4, h1, h2]
      have hN10 : x ^ ((1 : ℝ) / 10) ≤ N := by
        have h1 : x ^ ((1 : ℝ) / 10) * (D * P) ≤ N * (D * P) := by
          have hDPle : D * P ≤ x ^ ((1 : ℝ) / 16 - (305 : ℝ) / 16 * ε₁) * z₁ :=
            mul_le_mul (hDleY1.trans hY1_16) hPleZ1 (by linarith only [hP1]) (by positivity)
          calc x ^ ((1 : ℝ) / 10) * (D * P) ≤ x ^ ((1 : ℝ) / 10) * (x ^ ((1 : ℝ) / 16 - (305 : ℝ) / 16 * ε₁) * z₁) :=
                mul_le_mul_of_nonneg_left hDPle (by positivity)
            _ = x ^ ((1 : ℝ) / 10 + (1 / 16 - 305 / 16 * ε₁) + (1 / 7 + 5 * ε₁)) := by
                dsimp [z₁, z1Param]; rw [← Real.rpow_add hxPos, ← Real.rpow_add hxPos]; congr 1; ring
            _ ≤ x / 32 := by
              rw [le_div_iff₀ (by norm_num)]
              have h32 : (32 : ℝ) ≤ x ^ ((1 : ℝ) / 2) := by linarith only [h64_half]
              calc _ ≤ x ^ ((1 : ℝ) / 10 + (1 / 16 - 305 / 16 * ε₁) + (1 / 7 + 5 * ε₁)) * x ^ ((1 : ℝ) / 2) :=
                    mul_le_mul_of_nonneg_left h32 (by positivity)
                _ = x ^ ((1 : ℝ) / 10 + (1 / 16 - 305 / 16 * ε₁) + (1 / 7 + 5 * ε₁) + 1 / 2) := by
                    rw [← Real.rpow_add hxPos]
                _ ≤ x := by
                    simpa only [Real.rpow_one] using
                      (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16])
                        (show (1 : ℝ) / 10 + (1 / 16 - 305 / 16 * ε₁) + (1 / 7 + 5 * ε₁) + 1 / 2 ≤ 1 by linarith only [hε1Pos]))
            _ ≤ N * (D * P) := by linarith only [hDPNlo]
        exact le_of_mul_le_mul_right h1 (by nlinarith only [hD1, hP1])
      have hDEP : x ^ (1 - 25 * ε₁) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ D * ((1 : ℝ) / 2) * P := by
        have h1 : x ^ (1 - 25 * ε₁) / (Q₁ * Q₂) ^ ((15 : ℝ) / 8) ≤ y₁ / 8 := by
          dsimp [y₁, y1Param]
          rw [div_div, mul_comm _ 8, ← div_div]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          rw [le_div_iff₀ (by norm_num)]
          calc x ^ (1 - 25 * ε₁) * 8 ≤ x ^ (1 - 25 * ε₁) * x ^ (5 * ε₁) := mul_le_mul_of_nonneg_left h8eps (by positivity)
            _ = x ^ (1 - 20 * ε₁) := by rw [← Real.rpow_add hxPos]; congr 1; ring
        linarith only [h1, hY1lt4DP]
      have hSep := hSep3 x Q₁ Q₂ D P N C_vb y₁ L U true false
        (fun d p n => if IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n then α_d d * π_p p * ν n else 0)
        hxS3 hQ1 hQ2 hQ34 hD1 hP1 hN10 (by linarith only [hDPNhi]) hL1 hCvbPos.le (fun _ => ⟨hY1pos, hMaxDP⟩)
      have hEqBool : ∀ q : ℕ,
          (∑ d ∈ dyadicIoc D, ∑ p ∈ dyadicIoc P, ∑ n ∈ dyadicIoc N,
            if (if true then y₁ < (d : ℝ) * (p : ℝ) else True) ∧ d * p * n ∈ Finset.Icc L U
            then (if IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n then α_d d * π_p p * ν n else 0) * apWeightC a q (d * p * n) else 0) =
          ∑ d ∈ dyadicIoc D, ∑ p ∈ dyadicIoc P, ∑ n ∈ dyadicIoc N,
            if (if true then y₁ < (d : ℝ) * (p : ℝ) else True) ∧ (if false then p * n else d * p * n) ∈ Finset.Icc L U
            then (if IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n then α_d d * π_p p * ν n else 0) * apWeightC a q (d * p * n) else 0 :=
        fun _ => by simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [D, P, N] at hEqBool hSep
      rw [Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => congrArg norm (hEqBool (q₁ * q₂))]
      refine hSep ?_ ?_
      · intro d hd p hp n hn
        have hdpn1 : 1 ≤ d * p * n := Nat.mul_pos (Nat.mul_pos (by have := (Finset.mem_Ioc.mp hd).1; omega)
          (by have := (Finset.mem_Ioc.mp hp).1; omega)) (by have := (Finset.mem_Ioc.mp hn).1; omega)
        have hd1 : (1 : ℝ) ≤ ((d * p * n).divisors.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩⟩
        split_ifs
        · rw [norm_mul, norm_mul]
          have h1 : ‖α_d d‖ ≤ 1 := by
            dsimp [α_d]; split_ifs
            · simpa [Complex.norm_real] using abs_buchstabAlpha_le_one _ _ d
            · simp
          have h2 : ‖π_p p‖ ≤ 1 := by dsimp [π_p]; split_ifs <;> simp
          have h3 : ‖ν n‖ ≤ 1 := by dsimp [ν]; split_ifs <;> simp
          calc _ ≤ (1 * 1) * 1 := mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one) h3 (norm_nonneg _) (by norm_num)
            _ = 1 := by norm_num
            _ ≤ ((d * p * n).divisors.card : ℝ) ^ 1 := by rw [pow_one]; exact hd1
        · rw [norm_zero]; exact pow_nonneg (Nat.cast_nonneg _) _
      · intro D₁ D₂ P₁ P₂ N₁ N₂ hD1_lt hD2le hP1_lt hP2le hN1_lt hN2le
        have hBoxEq : ∀ q : ℕ,
            (∑ d ∈ Finset.Icc D₁ D₂, ∑ p ∈ Finset.Icc P₁ P₂, ∑ n ∈ Finset.Icc N₁ N₂,
              (if IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n then α_d d * π_p p * ν n else 0) * apWeightC a q (d * p * n)) =
            ∑ d ∈ Finset.Icc D₁ D₂, ∑ e ∈ Finset.Icc 1 1, ∑ p ∈ Finset.Icc P₁ P₂,
              ∑ m ∈ Finset.Icc 1 1, ∑ n ∈ Finset.Icc N₁ N₂,
                if (if true then IsRoughGt (p : ℝ) d else IsRoughGe (p : ℝ) d) ∧ IsRoughGe (p : ℝ) n
                then α_d d * one1 e * π_p p * one1 m * ν n * apWeightC a q (d * e * p * m * n) else 0 := fun q => by
          simp only [Finset.Icc_self, Finset.sum_singleton, ↓reduceIte, one1, mul_one]
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun n _ => ?_
          split_ifs <;> ring
        simp_rw [hBoxEq]
        exact hVb x D ((1 : ℝ) / 2) P ((1 : ℝ) / 2) N Q₁ Q₂ D₁ D₂ 1 1 P₁ P₂ 1 1 N₁ N₂
          α_d one1 π_p one1 ν true hx16 hReg hQlo (by linarith only [hD1]) le_rfl hP1 le_rfl (by linarith only [hN1])
          hDleZ1 (by linarith only [hZ1ge1]) hPleZ1 hDEP
          (by linarith only [hDPNlo, show D * ((1 : ℝ) / 2) * P * ((1 : ℝ) / 2) * N = D * P * N / 4 by ring])
          (by linarith only [hDPNhi, hxPos, show D * ((1 : ℝ) / 2) * P * ((1 : ℝ) / 2) * N = D * P * N / 4 by ring])
          hD1_lt hD2le (by norm_num) (by norm_num) hP1_lt hP2le (by norm_num) (by norm_num) hN1_lt hN2le
          hDivα hDivOne hDivπ hDivOne hDivν hRoughα hRoughOne hRoughπ (fun P' => hSWα D P') (hSWOne ((1 : ℝ) / 2)) (hSWπ P)
    · push Not at hNonzero
      have hZ : ∀ q : ℕ, (∑ d ∈ dyadicIoc D, ∑ p ∈ dyadicIoc P, ∑ n ∈ dyadicIoc N,
          if (if true then y₁ < (d : ℝ) * (p : ℝ) else True) ∧ d * p * n ∈ Finset.Icc L U
          then (if IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n then α_d d * π_p p * ν n else 0) * apWeightC a q (d * p * n) else 0) = 0 :=
        fun q => Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun n hn => by
          by_cases h1 : y₁ < (d : ℝ) * (p : ℝ)
          · by_cases h2 : d * p * n ∈ Finset.Icc L U
            · by_cases hα : α_d d = 0
              · simp [h1, h2, hα]
              · have hπ : π_p p = 0 := hNonzero d hd p hp n hn h1 h2 hα
                simp [h1, h2, hπ]
            · simp [h1, h2]
          · simp [h1]
      dsimp only [D, P, N] at hZ
      calc _ = ∑ _q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
                ∑ _q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs), (0 : ℝ) :=
            Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => by rw [hZ (q₁ * q₂), norm_zero]
        _ = 0 := by simp
        _ ≤ _ := by positivity
  simp_rw [sieveAsymptotic_vterm_r0_part2_rewrite hY1pos (by positivity) hLgeX4 hProdLt]
  have hTri : ∀ q₁ q₂ : ℕ,
      ‖∑ jD ∈ Finset.range k_D, ∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N,
        ∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
          if (if true then y₁ < (d : ℝ) * (p : ℝ) else True) ∧ d * p * n ∈ Finset.Icc L U
          then (if IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n then α_d d * π_p p * ν n else 0) * apWeightC a (q₁ * q₂) (d * p * n) else 0‖ ≤
      ∑ jD ∈ Finset.range k_D, ∑ jP ∈ Finset.range k_P, ∑ jN ∈ Finset.range k_N,
        ‖∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
          if (if true then y₁ < (d : ℝ) * (p : ℝ) else True) ∧ d * p * n ∈ Finset.Icc L U
          then (if IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n then α_d d * π_p p * ν n else 0) * apWeightC a (q₁ * q₂) (d * p * n) else 0‖ :=
    fun _ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _))
  have hSw := h5SieveAsymptotic_sieveAsymptotic_sum_swap_2_3
    ((dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs))
    ((dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs))
    (Finset.range k_D) (Finset.range k_P) (Finset.range k_N)
    (fun q₁ q₂ jD jP jN =>
      ‖∑ d ∈ dyadicIoc ((2 : ℝ) ^ jD * 1), ∑ p ∈ dyadicIoc ((2 : ℝ) ^ jP * 1), ∑ n ∈ dyadicIoc ((2 : ℝ) ^ jN * 1),
        if (if true then y₁ < (d : ℝ) * (p : ℝ) else True) ∧ d * p * n ∈ Finset.Icc L U
        then (if IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n then α_d d * π_p p * ν n else 0) * apWeightC a (q₁ * q₂) (d * p * n) else 0‖)
  calc _ ≤ ∑ jD ∈ Finset.range k_D, ∑ jP ∈ Finset.range k_P, ∑ _jN ∈ Finset.range k_N, ((C_s3 + C_vb) * x / (Real.log x) ^ A_dy) :=
        ((Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => hTri q₁ q₂).trans_eq hSw).trans
          (Finset.sum_le_sum fun jD hjD => Finset.sum_le_sum fun jP hjP => Finset.sum_le_sum fun jN hjN => hEach2 jD hjD jP hjP jN hjN)
    _ = (k_D : ℝ) * (k_P : ℝ) * (k_N : ℝ) * ((C_s3 + C_vb) * x / (Real.log x) ^ A_dy) := by simp [mul_assoc]
    _ ≤ (3 * Real.log x) * (3 * Real.log x) * (4 * Real.log x) * ((C_s3 + C_vb) * x / (Real.log x) ^ A_dy) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hkDle hkPle (Nat.cast_nonneg _) (by positivity)) hkNle (Nat.cast_nonneg _) (by positivity)) (by positivity)
    _ = 36 * (C_s3 + C_vb) * x * ((Real.log x) ^ 3 / (Real.log x) ^ (A + 3)) := by dsimp [A_dy]; ring
    _ ≤ 36 * (C_s3 + C_vb) * x * (1 / (Real.log x) ^ A) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hlogPos A), one_mul,
          ← Real.rpow_natCast (Real.log x) 3, ← Real.rpow_add hlogPos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogGe2]) (by push_cast; linarith only [hA])
    _ = 36 * (C_s3 + C_vb) * x / (Real.log x) ^ A := by ring



lemma h5SieveAsymptotic_sieveAsymptotic_vterm_r0_le
    (hGRH : ExploreCentralWindowType2.GrhHyp)
    (hFouvry : PropFouvryHyp) (hSmallDiv : PropSmallDivisorHyp)
    {a : ℤ} (ha : a ≠ 0) {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q₁ Q₂ : ℝ) (L U : ℕ),
        x₀ ≤ x →
        MaynardModuliRegion x ε Q₁ Q₂ →
        x ^ ((1 : ℝ) / 2 - internalEps ε / 2) ≤ Q₁ * Q₂ →
        ⌊x / 2⌋₊ ≤ L → U ≤ ⌊2 * x⌋₊ →
        let y₁ := y1Param x ε Q₁ Q₂
        let z₁ := z1Param x ε
        ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊,
              ∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
                ∑ n ∈ Finset.Icc 1 U,
                  if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L U
                  then (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a (q₁ * q₂) (d * p * n) else 0‖ ≤
          C * x / (Real.log x) ^ A := by
  obtain ⟨C₁, hC1Pos, x₁, hx1_16, hP1⟩ := sieveAsymptotic_vterm_r0_part1_le hGRH hFouvry hSmallDiv ha hε hA
  obtain ⟨C₂, hC2Pos, x₂, hx2_16, hP2⟩ := sieveAsymptotic_vterm_r0_part2_le hGRH hFouvry hSmallDiv ha hε hA
  refine ⟨C₁ + C₂, by positivity, max x₁ x₂, hx1_16.trans (le_max_left _ _), ?_⟩
  intro x Q₁ Q₂ L U hx0 hReg hQlo hLlo hUhi y₁ z₁
  have hx1 : x₁ ≤ x := (le_max_left _ _).trans hx0
  have hx2 : x₂ ≤ x := (le_max_right _ _).trans hx0
  have hx16 : 16 ≤ x := hx1_16.trans hx1
  obtain ⟨hY1_100, _, _, _⟩ := y1Param_bounds_of_region hε hx16 hReg hQlo
  have hY1ge1 : 1 ≤ y₁ := (Real.one_le_rpow (by linarith only [hx16]) (by norm_num)).trans hY1_100
  have hSplitD : Finset.Icc 1 ⌊y₁⌋₊ = insert 1 (Finset.Ioc 1 ⌊y₁⌋₊) := by
    have hfl1 : 1 ≤ ⌊y₁⌋₊ := Nat.le_floor hY1ge1
    ext d; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
  have hTriD : ∀ q : ℕ,
      ‖∑ d ∈ Finset.Icc 1 ⌊y₁⌋₊,
        ∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
          ∑ n ∈ Finset.Icc 1 U,
            if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L U
            then (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a q (d * p * n) else 0‖ ≤
      ‖∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
        ∑ n ∈ Finset.Icc 1 U,
          if y₁ < (p : ℝ) ∧ IsRoughGe (p : ℝ) n ∧ p * n ∈ Finset.Icc L U then apWeightC a q (p * n) else 0‖ +
      ‖∑ d ∈ Finset.Ioc 1 ⌊y₁⌋₊,
        ∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
          ∑ n ∈ Finset.Icc 1 U,
            if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L U
            then (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a q (d * p * n) else 0‖ := fun q => by
    rw [hSplitD, Finset.sum_insert (show 1 ∉ Finset.Ioc 1 ⌊y₁⌋₊ by simp)]
    refine (norm_add_le _ _).trans (add_le_add (le_of_eq (congrArg norm ?_)) le_rfl)
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun n _ => ?_
    have hba1 : buchstabAlpha (z0Param x) z₁ 1 = 1 := by simp [buchstabAlpha]
    have hR1 : IsRoughGt (p : ℝ) 1 := fun r hr hr1 => absurd (Nat.eq_one_of_dvd_one hr1) hr.ne_one
    simp only [Nat.cast_one, one_mul, hR1, true_and, hba1, Complex.ofReal_one]
  calc
    _ ≤ (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
              ∑ n ∈ Finset.Icc 1 U,
                if y₁ < (p : ℝ) ∧ IsRoughGe (p : ℝ) n ∧ p * n ∈ Finset.Icc L U then apWeightC a (q₁ * q₂) (p * n) else 0‖) +
        (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
          ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
            ‖∑ d ∈ Finset.Ioc 1 ⌊y₁⌋₊,
              ∑ p ∈ (Finset.Icc 1 ⌊z₁⌋₊).filter (fun p : ℕ => p.Prime ∧ z0Param x < (p : ℝ)),
                ∑ n ∈ Finset.Icc 1 U,
                  if y₁ < (d : ℝ) * (p : ℝ) ∧ IsRoughGt (p : ℝ) d ∧ IsRoughGe (p : ℝ) n ∧ d * p * n ∈ Finset.Icc L U
                  then (buchstabAlpha (z0Param x) z₁ d : ℂ) * apWeightC a (q₁ * q₂) (d * p * n) else 0‖) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => hTriD (q₁ * q₂)
    _ ≤ C₁ * x / (Real.log x) ^ A + C₂ * x / (Real.log x) ^ A := add_le_add (hP1 x Q₁ Q₂ L U hx1 hReg hQlo hLlo hUhi) (hP2 x Q₁ Q₂ L U hx2 hReg hQlo hLlo hUhi)

    _ = (C₁ + C₂) * x / (Real.log x) ^ A := by ring


end
end Conjectures.Goldbach.Maynard11over21
