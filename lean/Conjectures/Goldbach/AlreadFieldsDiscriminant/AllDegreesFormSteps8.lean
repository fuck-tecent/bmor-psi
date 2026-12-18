import Conjectures.Goldbach.AlreadFieldsDiscriminant.ShearFamilies
import Conjectures.Goldbach.AlreadFieldsDiscriminant.AllDegreesFormSteps

/-!
数域 abc 不等式，判别式项与次数项的分离。
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
移植至 4.36.0，沿用有理数证明中的公共结构，改写记号和实例，并补充中文说明。
原文件位于 Arithmetic/project-13/src 下，各节前的编号对应原路径。
-/

/- P.M14314 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF NumberField
variable {A : SmMask} {n : ℕ} {L : LiftData A n}
/-- 由线性关系推出幂非负。 -/
private theorem lamNonneg_4 (hN : L.FieldEqSubmatrixCond) : 0 ≤ L.κ₁ ∧ L.κ₁ ≤ (L.S.lam : ℝ) ^ 2 / 2 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.arithAllDegreesFormLe.1
  have hl : 0 ≤ (L.S.lam : ℝ) ^ 2 := by positivity
  have hk := hN.lam.2.2
  have h1 : (L.S.lam : ℝ) ^ 2 / L.U ≤ (L.S.lam : ℝ) ^ 2 / 100 :=
    div_le_div_of_nonneg_left hl (by norm_num) hU
  unfold LiftData.κ₁
  exact ⟨add_nonneg L.S.hValueNonneg_3 (by positivity), by linarith⟩
/-- 由多项式不等式推出乘积非负。 -/
private theorem topNonneg (hN : L.FieldEqSubmatrixCond) :
    0 ≤ L.h ∧ n * L.κ₁ * (3 * L.x + 1) ≤ L.h ∧ 2 * (n * L.κ₁ * (2 * L.J) + L.h) ≤ L.top := by
  obtain ⟨hk0Aux, hk1Aux⟩ := lamNonneg_4 hN
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.arithAllDegreesFormLe.1
  have hn : (10 : ℝ) * n ≤ L.U := by exact_mod_cast hN.arithAllDegreesFormLe.2.2
  have hx : (L.U : ℝ) ≤ L.x := hN.size.2.2.2
  have hH : 1 ≤ L.H := hN.size.2.2.1
  have extAux : (1 : ℝ) ≤ L.U := by linarith
  have hl : 0 ≤ (L.S.lam : ℝ) ^ 2 := by positivity
  have hNormLeExp : (0 : ℝ) < (L.U : ℝ) ^ 3 := by positivity
  have hxJ : (L.U : ℝ) ^ 4 * L.x ≤ L.J :=
    calc (L.U : ℝ) ^ 4 * L.x ≤ (L.U : ℝ) ^ 36 * (L.H + L.x) :=
          mul_le_mul (pow_le_pow_right₀ extAux (by norm_num)) (by linarith) (by linarith)
            (by positivity)
      _ ≤ L.J := hN.size.1
  have hJA : 0 ≤ L.J := le_trans (mul_nonneg (by positivity) (by linarith)) hxJ
  have hx0 : 0 ≤ L.x := by linarith
  have listHeightLog : 0 ≤ L.h := by
    unfold LiftData.h
    exact div_nonneg (mul_nonneg hl hJA) (by positivity)
  refine ⟨listHeightLog, ?_, ?_⟩
  · unfold LiftData.h
    rw [le_div_iff₀ hNormLeExp]
    calc n * L.κ₁ * (3 * L.x + 1) * (L.U : ℝ) ^ 3
        ≤ (L.U / 10) * ((L.S.lam : ℝ) ^ 2 / 2) * (4 * L.x) * (L.U : ℝ) ^ 3 := by
          gcongr <;> linarith
      _ = (L.S.lam : ℝ) ^ 2 * ((L.U : ℝ) ^ 4 * L.x) / 5 := by ring
      _ ≤ (L.S.lam : ℝ) ^ 2 * ((L.U : ℝ) ^ 4 * L.x) :=
          div_le_self (mul_nonneg hl (mul_nonneg (by positivity) hx0)) (by norm_num)
      _ ≤ (L.S.lam : ℝ) ^ 2 * L.J := mul_le_mul_of_nonneg_left hxJ hl
  · have hh1Core : L.h ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
      unfold LiftData.h
      exact div_le_self (by positivity) (one_le_pow₀ extAux)
    have h2 : n * L.κ₁ * (2 * L.J) ≤ L.U * (L.S.lam : ℝ) ^ 2 * L.J / 10 :=
      calc n * L.κ₁ * (2 * L.J) ≤ (L.U / 10) * ((L.S.lam : ℝ) ^ 2 / 2) * (2 * L.J) := by
            gcongr
            linarith
        _ = L.U * (L.S.lam : ℝ) ^ 2 * L.J / 10 := by ring
    have h3 : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J * (4 / 5 * L.U - 2) :=
      mul_nonneg (mul_nonneg hl hJA) (by linarith)
    unfold LiftData.top
    nlinarith
/-- 由线性关系推出对数至少为一。 -/
private theorem oneLeFinInf {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ LiftData.finInf z ∧ Real.log (LiftData.finInf z) ≤ z / 2 ∧
      z / 2 ≤ Real.log (LiftData.finInf z) + 1 ∧ 0 ≤ Real.log (LiftData.finInf z) ∧
      (LiftData.finInf z : ℝ) ≤ Real.exp (z / 2) := by
  have hy : (1 : ℝ) ≤ Real.exp (z / 2) := Real.one_le_exp (by linarith)
  have hu : 1 ≤ LiftData.finInf z := Nat.le_floor (by simpa using hy)
  have hu' : (1 : ℝ) ≤ LiftData.finInf z := by exact_mod_cast hu
  have hle : (LiftData.finInf z : ℝ) ≤ Real.exp (z / 2) := Nat.floor_le (Real.exp_pos _).le
  have hlt : Real.exp (z / 2) < LiftData.finInf z + 1 := Nat.lt_floor_add_one _
  refine ⟨hu, ?_, ?_, Real.log_nonneg hu', hle⟩
  · calc Real.log (LiftData.finInf z) ≤ Real.log (Real.exp (z / 2)) :=
          Real.log_le_log (by linarith) hle
      _ = z / 2 := Real.log_exp _
  · have h2 : Real.exp (z / 2) ≤ 2 * LiftData.finInf z := by linarith
    have h3 := Real.log_le_log (Real.exp_pos _) h2
    rw [Real.log_exp, Real.log_mul (by norm_num) (by positivity)] at h3
    linarith [Real.log_two_lt_d9]
/-- 改写后证明MatrixCond_2。 -/
private theorem unfoldLinearIndependentUniqueIffGt (P : A.prodMes) : MatrixCond_2 P (fun _ _ : Unit => (1 : A.psIdl)) := by
  unfold MatrixCond_2 OrthonormalCond
  rw [linearIndependent_unique_iff]
  intro h
  have := congrFun h ()
  simp at this
/-- 由线性关系推出L.SrLam。 -/
private theorem logAux_31 (hN : L.FieldEqSubmatrixCond) {𝒜 σ : Type} [Fintype 𝒜] [Fintype σ]
    (z : 𝒜 → ℝ) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) (hcard : Fintype.card 𝒜 ≤ L.N)
    (hbig : ∀ α, L.x ≤ z α) (ha : ∀ q, a q ≤ 1) (hσ : Fintype.card σ ≤ 2) (hD : 2 * D ≤ L.top)
    (hc : c ≤ L.U) : L.SrLam z a D c := by
  have hn : (10 : ℝ) * n ≤ L.U := by exact_mod_cast hN.arithAllDegreesFormLe.2.2
  have hσ' : (Fintype.card σ : ℝ) ≤ 2 := by exact_mod_cast hσ
  refine ⟨hcard, hbig, ?_, hD, hc⟩
  calc ∑ q, (a q : ℝ) ≤ ∑ _q : σ × Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun q _ => by exact_mod_cast ha q
    _ = Fintype.card σ * n := by simp [Fintype.card_prod]
    _ ≤ 2 * n := by gcongr
    _ ≤ L.U := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
/-- 化简后证明至多为一。 -/
private theorem oneBound_200 {j : Fin n} (q : Bool × Fin n) : arithAllDegreesForm_4 j q ≤ 1 := by
  unfold arithAllDegreesForm_4
  split_ifs <;> simp
/-- 由多项式不等式推出乘积的上界。 -/
private theorem addLeTop_2 {κ x z l h N top J j : ℝ} (hk : 0 ≤ κ) (hj : 0 ≤ j) (hAddLeN : j + 1 ≤ N)
    (hx : 0 ≤ x) (hl₁ : l ≤ z / 2) (hl₂ : z / 2 ≤ l + 1) (hz : 0 ≤ z) (hzJ : z ≤ 2 * J)
    (hh : N * κ * (3 * x + 1) ≤ h) (htop : 2 * (N * κ * (2 * J) + h) ≤ top) :
    (j + 1) * κ * (z / 2 + 3 * x) + j * κ * (z - l) + κ * l ≤ (j + 1) * κ * z + h ∧
      2 * ((j + 1) * κ * (z / 2 + 3 * x) + j * κ * (z - l) + κ * l) ≤ top := by
  have ht : -j ≤ (1 - j) * (z / 2 - l) := by
    nlinarith [mul_nonneg hj (show 0 ≤ 1 - (z / 2 - l) by linarith)]
  have h4 : κ * ((j + 1) * (3 * x + 1)) ≤ N * κ * (3 * x + 1) := by
    have := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hAddLeN (by linarith : (0 : ℝ) ≤ 3 * x + 1)) hk
    linarith
  have h5 := mul_le_mul_of_nonneg_left (show -j - 3 * x * (j + 1) ≤
    (1 - j) * (z / 2 - l) - 3 * x * (j + 1) by linarith) hk
  have h6Aux : (j + 1) * κ * z ≤ N * κ * (2 * J) := by
    have := mul_le_mul hAddLeN hzJ hz (by linarith)
    nlinarith
  constructor <;> nlinarith
/-- 逐点验证L.Lift。 -/
private theorem liftGtCond (cardFinset_3 : BaseLiftCond) (hclosedAux : BddDeg) (hN : L.FieldEqSubmatrixCond) {𝒜 : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] (realAux_2 hLeSupOfLeLeftEq : 𝒜 → ℝ) (w : 𝒜 → A.psIdl) (j : Fin n) (D D' : ℝ) (c c' : ℕ)
    (hD : 0 ≤ D) (hD' : 0 ≤ D') (hok : L.SrLam (Sum.elim realAux_2 hLeSupOfLeLeftEq) (inlInr_5 (Pi.single ((), j) 1)
      fun q : Unit × Fin n => if (q.2 : ℕ) + 1 = j then 1 else 0) (D + D') (c + c'))
    (hX : L.Lift realAux_2 (fun _ : Unit => w) (Pi.single ((), j) 1) D c)
    (hY : L.Lift hLeSupOfLeLeftEq (fun _ : Unit => w) (fun q => if (q.2 : ℕ) + 1 = j then 1 else 0) D' c') :
    L.Lift (Sum.elim realAux_2 hLeSupOfLeLeftEq) (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0)) (arithAllDegreesForm_4 j)
      (D + D') (c + c' + 1) := by
  have hS := hclosedAux L hN realAux_2 hLeSupOfLeLeftEq (fun _ : Unit => w) (fun _ : Unit => w) _ _ D D' c c' hD hD' hok hX hY
  have h1 := (((cardFinset_3 L hN).2 (Sum.elim realAux_2 hLeSupOfLeLeftEq) _).2 _ _ _ hS).2.1
    (fun b : Bool => cond b (Sum.inr ()) (Sum.inl ()))
    (by intro a b h; cases a <;> cases b <;> simp_all)
    (by rintro ⟨(⟨⟩ | ⟨⟩), k⟩ h; exacts [(h ⟨false, rfl⟩).elim, (h ⟨true, rfl⟩).elim])
  convert h1 using 1
  · funext b l
    cases b <;> cases l <;> rfl
  · funext ⟨b, k⟩
    cases b <;> simp [inlInr_5, arithAllDegreesForm_4, Pi.single_apply]
/-- 分情形证明L.Lift。 -/
private theorem liftGtElim (cardFinset_3 : BaseLiftCond) (cardCond_66 : CardCond_9) (hN : L.FieldEqSubmatrixCond)
    {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (realAux_2 hLeSupOfLeLeftEq : 𝒜 → ℝ) (w : 𝒜 → A.psIdl) (i₀ : 𝒜)
    (hw : w i₀ = 1) (j : Fin n) (u : ℕ) (D : ℝ) (c : ℕ) (hok : L.SrLam (Sum.elim realAux_2 hLeSupOfLeLeftEq)
      (fun q : (Unit ⊕ Unit) × Fin n =>
        arithAllDegreesForm_4 j (Sum.elim (fun _ => false) (fun _ => true) q.1, q.2)) D c)
    (hX : (u : ℝ) * Real.exp (3 * L.x) ≤ Real.exp (realAux_2 i₀))
    (hY : Real.exp (3 * L.x) ≤ Real.exp (hLeSupOfLeLeftEq i₀))
    (h : L.Lift (Sum.elim realAux_2 hLeSupOfLeLeftEq)
      (fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => (u : A.psIdl) * w l)) (arithAllDegreesForm_4 j) D c) :
    L.Lift (Sum.elim realAux_2 hLeSupOfLeLeftEq) (fun _ : Unit => Sum.elim w fun l => (u : A.psIdl) * w l)
      (fun q => arithAllDegreesForm_4 j (false, q.2)) D (c + 1) := by
  have h1 := (((cardFinset_3 L hN).2 (Sum.elim realAux_2 hLeSupOfLeLeftEq) _).2 _ _ _ h).2.1
    (Sum.elim (fun _ => false) (fun _ => true) : Unit ⊕ Unit → Bool)
    (by rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> simp_all)
    (by rintro ⟨b, k⟩ h; cases b; exacts [(h ⟨.inl (), rfl⟩).elim, (h ⟨.inr (), rfl⟩).elim])
  have e1 : ((fun b => cond b (Sum.elim (0 : 𝒜 → A.psIdl) w) (Sum.elim w fun l => (u : A.psIdl) * w l)) ∘
      (Sum.elim (fun _ => false) (fun _ => true) : Unit ⊕ Unit → Bool)) =
      Sum.elim (fun _ : Unit => Sum.elim w fun l => (u : A.psIdl) * w l)
        (fun _ : Unit => Sum.elim (0 : 𝒜 → A.psIdl) w) := by
    funext q
    rcases q with ⟨⟩ | ⟨⟩ <;> rfl
  rw [e1] at h1
  have hdetAux : (Matrix.of fun β β' : Unit => natDeg (fun _ : Unit => Sum.elim (0 : 𝒜 → A.psIdl) w) β
      (Sum.elim (Pi.single i₀ (-(u : ℤ))) (Pi.single i₀ 1))).det = 1 := by
    rw [Matrix.det_unique]
    simp [natDeg, Fintype.sum_sum_type, Pi.single_apply, hw]
  refine cardCond_66 L hN (Sum.elim realAux_2 hLeSupOfLeLeftEq) (fun _ : Unit => Sum.elim w fun l => (u : A.psIdl) * w l)
    (fun _ : Unit => Sum.elim 0 w) (fun q : (Unit ⊕ Unit) × Fin n =>
      arithAllDegreesForm_4 j (Sum.elim (fun _ => false) (fun _ => true) q.1, q.2))
    (fun _ => Sum.elim (Pi.single i₀ (-(u : ℤ))) (Pi.single i₀ 1))
    D c hok ?_ ?_ (by rw [hdetAux]; exact one_ne_zero) ?_ ?_ h1
  · simpa using le_trans (by norm_num) hN.arithAllDegreesFormLe.1
  · intro α β
    simp [natDeg, Fintype.sum_sum_type, Pi.single_apply, hw]
  · rw [hdetAux]
    simp only [normFinrank, intHt, map_one, Int.cast_one, abs_one, max_self, Real.log_one, zero_div]
    positivity
  · rintro - (l | l) <;> by_cases hl : l = i₀
    · subst hl
      simpa using hX
    · simp [hl, (Real.exp_pos _).le]
    · subst hl
      simpa using hY
    · simp [hl, (Real.exp_pos _).le]
/-- 逐点验证CardCondCond_9。 -/
theorem leTransSize : CardCondCond_9 := by
  intro cardFinset_3 hclosedAux coreAux_99 cardCond_66 lamAux_120 A n L hN z j c c' hN2 hz hzJ hcc hX hY
  have hx : (100 : ℝ) ≤ L.x := le_trans (by exact_mod_cast hN.arithAllDegreesFormLe.1) hN.size.2.2.2
  have hz0Aux : 0 ≤ z := by linarith
  obtain ⟨hu1, hLam_19, hLam_26, hValueNonneg_92, maxAux_112⟩ := oneLeFinInf hz0Aux
  generalize LiftData.finInf z = u at hY hu1 hLam_19 hLam_26 hValueNonneg_92 maxAux_112
  obtain ⟨hk0Aux, -⟩ := lamNonneg_4 hN
  obtain ⟨listHeightLog, hh1Core, hh2Core⟩ := topNonneg hN
  have hcard : Fintype.card (Unit ⊕ Unit) ≤ L.N := by simpa using hN2
  have hjn : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  obtain ⟨hmainA, htop⟩ := addLeTop_2 hk0Aux hj0 hjn (by linarith) hLam_19 hLam_26 hz0Aux hzJ hh1Core hh2Core
  have hD0 : 0 ≤ (((j : ℕ) : ℝ) + 1) * L.κ₁ * (z / 2 + 3 * L.x) := by positivity
  have hValueNonneg_52 : 0 ≤ ((j : ℕ) : ℝ) * L.κ₁ * (z - Real.log u) :=
    mul_nonneg (mul_nonneg hj0 hk0Aux) (by linarith)
  have hlk : 0 ≤ L.κ₁ * Real.log u := mul_nonneg hk0Aux hValueNonneg_92
  have log161 : L.Lift (fun _ : Unit => z - Real.log u) (fun _ _ : Unit => (1 : A.psIdl))
      (fun q => if (q.2 : ℕ) + 1 = j then 1 else 0) (((j : ℕ) : ℝ) * L.κ₁ * (z - Real.log u))
      c' := by
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · have h0 := ((cardFinset_3 L hN).2 (fun _ : Unit => z - Real.log u)
        (fun _ _ : Unit => (1 : A.psIdl))).1 unfoldLinearIndependentUniqueIffGt
      have ha : (fun q : Unit × Fin n => if (q.2 : ℕ) + 1 = j then (1 : ℝ≥0) else 0) = 0 := by
        funext q
        simp [hj]
      rw [ha]
      refine (((cardFinset_3 L hN).2 _ _).2 0 0 0 h0).1 _ c' ?_ (Nat.zero_le _)
      simp only [hj]
      push_cast
      nlinarith
    · obtain ⟨i, hi⟩ : ∃ i : Fin n, (i : ℕ) + 1 = j := ⟨⟨j - 1, by omega⟩, by simp; omega⟩
      have h1 := hY i hi
      convert h1 using 1
      · funext ⟨_, k⟩
        rw [← hi]
        simp [Pi.single_apply, Fin.ext_iff]
      · rw [← hi]
        push_cast
        ring
  have hbig : ∀ α, L.x ≤ Sum.elim (fun _ : Unit => z / 2 + 3 * L.x)
      (fun _ : Unit => z - Real.log u) α := by
    rintro (_ | _) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> linarith
  have hB := liftGtCond cardFinset_3 hclosedAux hN _ _ (fun _ : Unit => (1 : A.psIdl)) j _ _ c c' hD0 hValueNonneg_52
    (logAux_31 hN _ _ _ _ hcard hbig (by
      rintro ⟨(_ | _), k⟩ <;> simp only [inlInr_5, Pi.single_apply] <;> split_ifs <;> simp)
      (by simp) (by linarith) (by omega)) hX log161
  have depAux_133 := coreAux_99 L hN _ _ (fun _ : Unit => (1 : A.psIdl)) j u _ (c + c' + 1)
    (logAux_31 hN _ _ _ _ hcard hbig oneBound_200 (by simp) (by linarith) (by omega))
    (fun _ => by linarith) (by omega) (by linarith) hB
  have isLtAux_6 := liftGtElim cardFinset_3 cardCond_66 hN _ _ (fun _ : Unit => (1 : A.psIdl)) () rfl j u _
    (c + c' + 1 + 1) (logAux_31 hN _ _ _ _ hcard hbig (fun q => oneBound_200 _) (by simp)
      (by linarith) (by omega))
    (calc (u : ℝ) * Real.exp (3 * L.x) ≤ Real.exp (z / 2) * Real.exp (3 * L.x) := by gcongr
      _ = Real.exp (z / 2 + 3 * L.x) := (Real.exp_add _ _).symm)
    (Real.exp_le_exp.2 (by linarith)) depAux_133
  have hAsIdealIff := lamAux_120 L hN (fun _ : Unit => z) _ (fun _ : Unit => (1 : A.psIdl)) _ u _
    (c + c' + 1 + 1 + 1)
    (logAux_31 hN _ _ _ _ hcard hbig (fun q => oneBound_200 _) (by simp) (by linarith) (by omega))
    (by omega) (fun _ => ⟨by linarith, by linarith⟩) isLtAux_6
  have hfin := (((cardFinset_3 L hN).2 _ _).2 _ _ _ hAsIdealIff).1 (((j : ℕ) + 1) * L.κ₁ * z) (c + c' + 5)
    (by push_cast; linarith) (by omega)
  convert hfin using 1
  funext ⟨_, k⟩
  simp [arithAllDegreesForm_4, Pi.single_apply]
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open Arithmetic.E.UFRep (SmLiftH)
open Arithmetic.G (InrD mat2)
namespace DepMatrixDepCond
variable {A : SmMask} {n : ℕ} (K : RealDep A n)
/-- 化简后证明K.row为一。 -/
theorem rowEqOne (b : Bool) : K.row b ∅ = 1 := by
  cases b <;> simp [RealDep.row, K.hMonEqOne]
/-- 化简后证明K.mvPIffEval恒等式。 -/
theorem emptyEq_6 {σ : Type} [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] (α γ : σ) :
    K.mvPIffEval σ α (γ, ∅) = if γ = α then 1 else 0 := by
  simp only [RealDep.mvPIffEval]
  split_ifs <;> simp [rowEqOne]
/-- 改写后证明natDeg恒等式。 -/
theorem rowEq_9 {σ : Type} [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] (α : σ) (v : σ × K.C → ℤ) :
    natDeg (K.mvPIffEval σ) α v = ∑ I, K.row (IntMetricSpaceMulActionDepClass.int α) I * (v (α, I) : A.psIdl) := by
  simp only [natDeg, RealDep.mvPIffEval, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single α (fun γ _ h => by simp [h]) (by simp)]
  simp
/-- 化简后证明natDeg恒等式。 -/
theorem emptyEq_5 {σ : Type} [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] {α : σ}
    (h : IntMetricSpaceMulActionDepClass.int α = true) (v : σ × K.C → ℤ) : natDeg (K.mvPIffEval σ) α v = v (α, ∅) := by
  simp [rowEq_9, RealDep.row, h]
/-- 改写后证明natDeg恒等式。 -/
theorem matrixEqTop_4 {R 𝒜 σ B : Type} [CommRing R] [Fintype 𝒜] [Fintype B] [DecidableEq σ]
    (top bot : B → σ) (e : B → R) (w : σ → 𝒜 → R) (α : σ) (v : 𝒜 → ℤ) :
    natDeg (matrixAux_31 top bot e w) α v = natDeg w α v + ∑ β with top β = α, e β * natDeg w (bot β) v := by
  simp only [natDeg, matrixAux_31, add_mul, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
/-- 化简后证明topBot_2恒等式。 -/
theorem topBotEq_2 {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ)
    (c : B → Finset (Fin r) → ℤ) (v : σ × Finset (Fin r) → ℤ) {l : σ × Finset (Fin r)}
    (h : ∀ β, top β ≠ l.1) : topBot_2 top bot c v l = v l := by
  simp [topBot_2, h]
/-- 逐点验证topBot_2恒等式。 -/
theorem topBotEq {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (h : ∀ β β', top β ≠ bot β') (c c' : B → Finset (Fin r) → ℤ) (v : σ × Finset (Fin r) → ℤ) :
    topBot_2 top bot c' (topBot_2 top bot c v) = topBot_2 top bot (c + c') v := by
  funext l
  simp only [topBot_2, h, ite_false, Finset.sum_const_zero, add_zero]
  simp only [← Finset.sum_filter, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring
/-- 逐点验证topBot_2恒等式。 -/
theorem topBotEqV {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ)
    (v : σ × Finset (Fin r) → ℤ) : topBot_2 top bot 0 v = v := by
  funext l
  simp [topBot_2]
/-- 逐点验证ValFinty。 -/
theorem topBotTop {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (h : ∀ β β', top β ≠ bot β') (c : B → Finset (Fin r) → ℤ) : ValFinty (topBot_2 top bot c) := by
  refine ⟨fun v v' => ?_, fun u => ⟨topBot_2 top bot (-c) u, ?_⟩⟩
  · funext l
    simp only [topBot_2, ← Finset.sum_filter, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  · rw [topBotEq h, neg_add_cancel, topBotEqV]
/-- 改写后证明top不等。 -/
theorem topNeBot {σ B : Type} [IntMetricSpaceMulActionDepClass σ] {top bot : B → σ}
    (hk : ∀ β, IntMetricSpaceMulActionDepClass.int (top β) = false ∧ IntMetricSpaceMulActionDepClass.int (bot β) = true)
    (β β' : B) : top β ≠ bot β' := fun e => by
  have h := (hk β).1
  rw [e, (hk β').2] at h
  exact Bool.noConfusion h
variable {σ : Type} [Fintype σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] {B : Type} [Fintype B]
/-- 整理多项式得natDeg恒等式。 -/
theorem topBotEqTop {top bot : B → σ}
    (hk : ∀ β, IntMetricSpaceMulActionDepClass.int (top β) = false ∧ IntMetricSpaceMulActionDepClass.int (bot β) = true) (c : B → K.C → ℤ) (α : σ)
    (v : σ × K.C → ℤ) : natDeg (K.mvPIffEval σ) α (topBot_2 top bot c v) =
      natDeg (K.mvPIffEval σ) α v + ∑ β with top β = α, K.val (c β) * (v (bot β, ∅) : A.psIdl) := by
  rw [rowEq_9, rowEq_9]
  simp only [topBot_2, ← Finset.sum_filter, Int.cast_add, Int.cast_sum, Int.cast_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β hβ => ?_
  obtain rfl := (Finset.mem_filter.1 hβ).2
  simp only [RealDep.val, Finset.sum_mul, RealDep.row, (hk β).1]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [Bool.false_eq_true, ite_false]
  ring
/-- 整理多项式得TopBotCond。 -/
theorem topBotGtAdd {top bot : B → σ}
    (hk : ∀ β, IntMetricSpaceMulActionDepClass.int (top β) = false ∧ IntMetricSpaceMulActionDepClass.int (bot β) = true) (c : B → K.C → ℤ)
    (e : B → A.psIdl) : TopBotCond (topBot_2 top bot c) (matrixAux_31 top bot e (K.mvPIffEval σ))
      (matrixAux_31 top bot (fun β => e β + K.val (c β)) (K.mvPIffEval σ)) := by
  refine ⟨topBotTop (topNeBot hk) c, fun α v => ?_⟩
  have hb : ∀ (β : B) (u : σ × K.C → ℤ), natDeg (K.mvPIffEval σ) (bot β) u = u (bot β, ∅) :=
    fun β u => emptyEq_5 K (hk β).2 u
  have hs : ∀ β, topBot_2 top bot c v (bot β, ∅) = v (bot β, ∅) := fun β =>
    topBotEq_2 top bot c v fun β' => topNeBot hk β' β
  rw [matrixEqTop_4, matrixEqTop_4, topBotEqTop K hk]
  simp only [hb, hs, add_mul, Finset.sum_add_distrib]
  ring
omit [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] in
/-- 化简后证明MatrixCond_2。 -/
theorem matrixCond_37 {𝒜 : Type} (P : A.prodMes) (w : σ → 𝒜 → A.psIdl)
    (h : ∀ g : σ → APF.ResGeo.PFC P.1,
      (∀ l, ∑ α, g α * (P.2 (w α l)).coeff 0 = 0) → ∀ α, g α = 0) :
    MatrixCond_2 P w := by
  refine Fintype.linearIndependent_iff.2 fun g hg => h g fun l => ?_
  simpa using congrFun hg l
/-- 改写后证明MatrixCond_2。 -/
theorem topBot_4 {σ : Type} [Finite σ] [DecidableEq σ] [IntMetricSpaceMulActionDepClass σ] {top bot : B → σ}
    (hk : ∀ β, IntMetricSpaceMulActionDepClass.int (top β) = false ∧ IntMetricSpaceMulActionDepClass.int (bot β) = true) (e : B → A.psIdl) (P : A.prodMes) :
    MatrixCond_2 P (matrixAux_31 top bot e (K.mvPIffEval σ)) := by
  have hbot : ∀ (β : B) (γ : σ), IntMetricSpaceMulActionDepClass.int γ = false → bot β ≠ γ := fun β γ hγ e' => by
    have h := (hk β).2
    rw [e', hγ] at h
    exact Bool.noConfusion h
  have htop : ∀ (β : B) (γ : σ), IntMetricSpaceMulActionDepClass.int γ = true → top β ≠ γ := fun β γ hγ e' => by
    have h := (hk β).1
    rw [e', hγ] at h
    exact Bool.noConfusion h
  have := Fintype.ofFinite σ
  refine matrixCond_37 P _ fun g hg => ?_
  have h1 : ∀ γ, IntMetricSpaceMulActionDepClass.int γ = false → g γ = 0 := by
    intro γ hγ
    have := hg (γ, ∅)
    simp only [matrixAux_31, emptyEq_6, fun β => (hbot β γ hγ).symm, ite_false,
      mul_zero] at this
    rw [Finset.sum_eq_single γ (fun α _ hα => by simp [Ne.symm hα]) (by simp)] at this
    simpa using this
  intro γ
  cases hγ : IntMetricSpaceMulActionDepClass.int γ
  · exact h1 γ hγ
  have := hg (γ, ∅)
  rw [Finset.sum_eq_single γ] at this
  · simpa [matrixAux_31, emptyEq_6, htop _ γ hγ] using this
  · intro α _ hα
    cases hα' : IntMetricSpaceMulActionDepClass.int α
    · simp [h1 α hα']
    · simp [matrixAux_31, emptyEq_6, Ne.symm hα, htop _ α hα']
  · simp
/-- 分情形证明frame。 -/
theorem frameMatrixCond : FrameInjectiveIntBotData K σ where
  frame P := by
    refine matrixCond_37 P _ fun g hg γ => ?_
    have := hg (γ, ∅)
    rw [Finset.sum_eq_single γ (fun α _ hα => by simp [emptyEq_6, Ne.symm hα]) (by simp)] at this
    simpa [emptyEq_6] using this
  comp {τ} _ _ _ f hf hk := by
    refine ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend (Prod.map f id) u 0,
      Function.extend_comp (hf.prodMap Function.injective_id) u 0⟩⟩, fun β v => ?_⟩
    change natDeg (K.mvPIffEval σ) (f β) v = _
    rw [rowEq_9, rowEq_9, hk]
    rfl
  add α γ u hNeA hk := by
    refine ⟨⟨fun v v' => ?_, fun w => ⟨powNeZero (updateTop α γ (-u)) w, ?_⟩⟩, fun β v => ?_⟩
    · funext l
      simp only [powNeZero, updateTop, Function.update_apply, Pi.add_apply]
      split_ifs <;> ring
    · funext ⟨a, I⟩
      by_cases h1 : a = α
      · subst h1
        simp [powNeZero, updateTop, Function.update_apply, hNeA.symm]
      · simp [powNeZero, updateTop, Function.update_apply, h1]
    · simp only [matrixEqTop_4, rowEq_9]
      by_cases hβ : β = α
      · subst hβ
        simp only [hk, Finset.filter_true, Finset.univ_unique, PUnit.default_eq_unit,
          Finset.mul_sum, Finset.sum_const, Finset.card_singleton, one_smul, powNeZero, updateTop,
          Function.update_self, Int.cast_add, Int.cast_mul, mul_add, Finset.sum_add_distrib,
          (add_right_inj)]
        refine Finset.sum_congr rfl fun I _ => ?_
        ring
      · simp [powNeZero, updateTop, hβ, Ne.symm hβ]
  mvPDvdEval top bot c hsep := by
    refine ⟨fun v => ?_, topBotTop (fun β β' => hsep.2 β β') c, fun hk e => topBotGtAdd K hk c e⟩
    rw [topBotEq (fun β β' => hsep.2 β β'), add_neg_cancel, topBotEqV]
variable {ι : Type} [Finite ι] [DecidableEq ι] (dep : ι → ℕ)
/-- 逐点验证matrixDep_4恒等式。 -/
theorem matrixDepEqMatrix (z : ι → K.C → ℤ) : matrixDep_4 K dep z = matrixAux_31 (fun β : InrD dep => ((β, false) : mat2 dep))
    (fun β => (β, true)) (fun β => K.val (z (Arithmetic.G.InrD.submatId β))) (K.mvPIffEval (mat2 dep)) := by
  funext x l
  rcases x with ⟨β, b⟩
  cases b <;> simp [matrixDep_4, Arithmetic.G.rkE, matrixAux_31]
/-- 化简后证明和式恒等式。 -/
theorem addNeRat (c c' : K.C → ℤ) : K.val (c + c') = K.val c + K.val c' := by
  simp [RealDep.val, add_mul, Finset.sum_add_distrib]
end DepMatrixDepCond
open DepMatrixDepCond in
/-- 逐点验证DepCondCond_25。 -/
theorem depInt : DepCondCond_25 := by
  intro A n K
  refine ⟨fun σ _ _ _ => frameMatrixCond K, fun {ι} _ _ dep z z' => ?_⟩
  have hk : ∀ β : InrD dep, IntMetricSpaceMulActionDepClass.int (((β, false) : mat2 dep)) = false ∧
      IntMetricSpaceMulActionDepClass.int (((β, true) : mat2 dep)) = true := fun _ => ⟨rfl, rfl⟩
  have hsep := topNeBot hk
  refine ⟨?_, ?_, fun v => ?_, ?_, fun P => ?_, matrixDepEqMatrix K dep z⟩
  · funext x l
    rcases x with ⟨β, b⟩
    cases b <;> simp [matrixDep_4, Arithmetic.G.rkE, RealDep.val]
  · funext v l
    simp [matrixDep_3, topBot_2]
  · simp only [matrixDep_3]
    rw [topBotEq hsep]
    have h0 : ((fun β : InrD dep => z (Arithmetic.G.InrD.submatId β)) + fun β => (-z) (Arithmetic.G.InrD.submatId β)) = 0 := by
      funext β I
      simp
    rw [h0, topBotEqV]
  · have he : (fun β : InrD dep => K.val ((z' + z) (Arithmetic.G.InrD.submatId β))) =
        fun β => K.val (z' (Arithmetic.G.InrD.submatId β)) + K.val (z (Arithmetic.G.InrD.submatId β)) := by
      funext β
      rw [Pi.add_apply, addNeRat]
    rw [matrixDepEqMatrix, matrixDepEqMatrix, he]
    exact topBotGtAdd K hk _ _
  · rw [matrixDepEqMatrix]
    exact topBot_4 K hk _ P
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
end

/- P.M90249 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
/-- 用归纳法证明LinearIndependent。 -/
private theorem linearIndependentAux_3 {K ι : Type} [Field K] [Finite ι]
    (c : ι → ℕ) (v : ι → ι → K) (hd : ∀ i, v i i = 1)
    (ho : ∀ i i', i' ≠ i → v i' i ≠ 0 → c i' < c i) : LinearIndependent K v := by
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro g hg
  suffices h : ∀ m i, c i = m → g i = 0 from fun i => h _ i rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i hi
    have hs := congrFun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs
    rw [Finset.sum_eq_single i (fun i' _ hNeA => ?_) (by simp)] at hs
    · simpa [hd] using hs
    · by_cases hvAux : v i' i = 0
      · simp [hvAux]
      · rw [ih (c i') (hi ▸ ho i i' hNeA hvAux) i' rfl, zero_mul]
/-- 用反证法证明MatrixCond_2。 -/
private theorem phaseGt {A : SmMask} {r : ℕ} (s : Fin r → A.psIdl) (T : Finset (Fin r))
    (P : A.prodMes) : MatrixCond_2 P fun I I' : {I // I ⊆ T} => phaseAux s I.1 I'.1 := by
  refine linearIndependentAux_3 (fun I => I.1.card) _ (fun I => ?_)
    (fun I I' hNeA hvAux => ?_)
  · simp [Matrix.of_apply, phaseAux]
  · have hsub : I'.1 ⊆ I.1 := by
      by_contra h
      exact hvAux (by simp only [Matrix.of_apply, phaseAux, h, ↓reduceIte, map_zero,
        WittVector.zero_coeff])
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun h => hNeA (Subtype.ext h)⟩)
/-- 组合各分量定义toFunSubset。 -/
private def toFunSubset (r : ℕ) : Unit ≃ {I : Finset (Fin r) // I ⊆ ∅} where
  toFun _ := ⟨∅, Finset.Subset.refl _⟩
  invFun _ := ()
  left_inv _ := rfl
  right_inv I := Subtype.ext (Finset.subset_empty.mp I.2).symm
/-- 定义insertAux_6的取值规则。 -/
private def insertAux_6 {r : ℕ} (a : Fin r) (T : Finset (Fin r)) :
    {I // I ⊆ T} ⊕ {I // I ⊆ T} → {I // I ⊆ insert a T}
  | .inl I => ⟨I.1, I.2.trans (Finset.subset_insert a T)⟩
  | .inr I => ⟨insert a I.1, Finset.insert_subset_insert a I.2⟩
/-- 分情形证明Function.Bijective。 -/
private theorem bijectiveInsert {r : ℕ} {a : Fin r} {T : Finset (Fin r)} (ha : a ∉ T) :
    Function.Bijective (insertAux_6 a T) := by
  have hI : ∀ I : {I // I ⊆ T}, a ∉ I.1 := fun I h => ha (I.2 h)
  constructor
  · rintro (I | I) (J | J) h <;> simp only [insertAux_6, Subtype.mk.injEq] at h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (hI I (by rw [h]; exact Finset.mem_insert_self _ _)).elim
    · exact (hI J (by rw [← h]; exact Finset.mem_insert_self _ _)).elim
    · exact congrArg Sum.inr (Subtype.ext (by
        rw [← Finset.erase_insert (hI I), h, Finset.erase_insert (hI J)]))
  · intro K
    by_cases hK : a ∈ K.1
    · exact ⟨.inr ⟨K.1.erase a, Finset.subset_insert_iff.mp K.2⟩,
        Subtype.ext (Finset.insert_erase hK)⟩
    · exact ⟨.inl ⟨K.1, (Finset.subset_insert_iff_of_notMem hK).mp K.2⟩, rfl⟩
/-- 由Equiv.ofBijective构造zModElim。 -/
private def zModElim {r : ℕ} {a : Fin r} {T : Finset (Fin r)} (ha : a ∉ T) :
    {I // I ⊆ T} ⊕ {I // I ⊆ T} ≃ {I // I ⊆ insert a T} :=
  Equiv.ofBijective _ (bijectiveInsert ha)
/-- 分情形证明phaseAux恒等式。 -/
private theorem phaseEq_3 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) {a : Fin r}
    {I J : Finset (Fin r)} (hI : a ∉ I) (hJA : a ∉ J) :
    phaseAux s I (insert a J) = s a * phaseAux s I J := by
  unfold phaseAux
  by_cases h : I ⊆ J
  · have h' : I ⊆ insert a J := (Finset.subset_insert_iff_of_notMem hI).mpr h
    simp only [h, h', ↓reduceIte, Finset.insert_sdiff_of_notMem _ hI]
    exact Finset.prod_insert fun h'' => hJA (Finset.mem_sdiff.mp h'').1
  · have h' : ¬I ⊆ insert a J := mt (Finset.subset_insert_iff_of_notMem hI).mp h
    simp only [h, h', ↓reduceIte, mul_zero]
/-- 化简后证明phaseAux恒等式。 -/
private theorem phaseEq_4 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) {a : Fin r}
    {I J : Finset (Fin r)} (hI : a ∉ I) (hJA : a ∉ J) :
    phaseAux s (insert a I) (insert a J) = phaseAux s I J := by
  simp only [phaseAux, Finset.insert_subset_insert_iff hI, Finset.insert_sdiff_insert,
    Finset.sdiff_insert_of_notMem hJA]
/-- 化简后证明phaseAux为零。 -/
private theorem phaseEqZero_2 {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) {a : Fin r}
    {I J : Finset (Fin r)} (hJA : a ∉ J) : phaseAux s (insert a I) J = 0 := by
  have h : ¬insert a I ⊆ J := fun h => hJA (h (Finset.mem_insert_self a I))
  simp only [phaseAux, h, ↓reduceIte]
/-- 化简后证明phaseAux恒等式。 -/
private theorem phaseEqInl {R : Type} [CommRing R] {r : ℕ} (s : Fin r → R) {a : Fin r}
    {T : Finset (Fin r)} (ha : a ∉ T) (β l : {I // I ⊆ T} ⊕ {I // I ⊆ T}) :
    phaseAux s (zModElim ha β).1 (zModElim ha l).1 = matrixAux_31 Sum.inl Sum.inr (fun _ => s a)
      (inlInr_4 (fun I I' : {I // I ⊆ T} => phaseAux s I.1 I'.1)
        fun I I' : {I // I ⊆ T} => phaseAux s I.1 I'.1) β l := by
  have hI : ∀ I : {I // I ⊆ T}, a ∉ I.1 := fun I h => ha (I.2 h)
  simp only [zModElim, Equiv.ofBijective_apply, matrixAux_31]
  rcases β with I | I <;> rcases l with J | J <;>
    simp [insertAux_6, inlInr_4, phaseEq_3 s (hI I) (hI J),
      phaseEq_4 s (hI I) (hI J), phaseEqZero_2 s (hI J)]
/-- 逐点验证L.CosDist。 -/
private theorem unfoldInjective (hB : BaseLiftCond) {A : SmMask} {n : ℕ} {L : LiftData A n}
    (hU : L.FieldEqSubmatrixCond) {𝒜 σ 𝒜' σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] (e : 𝒜 ≃ 𝒜') (f : σ ≃ σ')
    {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.psIdl} {o : σ → ℕ} {D : ℝ} {c : ℕ} (h : L.CosDist z w o D c)
    {z' : 𝒜' → ℝ} {w' : σ' → 𝒜' → A.psIdl} {o' : σ' → ℕ} (hz : ∀ l, z' (e l) = z l)
    (hw : ∀ α l, w' (f α) (e l) = w α l) (ho : ∀ α, o' (f α) = o α) :
    L.CosDist z' w' o' D c := by
  classical
  unfold LiftData.CosDist at h ⊢
  have h1 := (((hB L hU).2 z w).2 _ _ c h).2.1 f.symm f.symm.injective
    fun q hq => (hq (f.symm.surjective q.1)).elim
  have h2 := (((hB L hU).2 z (w ∘ f.symm)).2 _ _ c h1).2.2 e z' w' e.injective (funext hz)
    fun α v => (Fintype.sum_equiv e _ _ fun l => ?_).symm
  · have ha' : cardIffValuationEq (n := n) o' = fun q => cardIffValuationEq o (f.symm q.1, q.2) :=
      funext fun q => by simp only [cardIffValuationEq, ← ho, f.apply_symm_apply]
    rw [ha']
    exact h2
  · have := hw (f.symm α) l
    rw [f.apply_symm_apply] at this
    simp [this]
/-- 由多项式不等式推出幂的上界。 -/
private theorem powBd35 (t j : ℕ) :
    (t + 1) ^ (j + 1) + (t + 1) ^ j ≤ (t + 1 + 1) ^ (j + 1) := by
  have h := Nat.pow_le_pow_left (Nat.le_succ (t + 1)) j
  rw [pow_succ, pow_succ]
  nlinarith
/-- 由多项式不等式推出幂的上界。 -/
private theorem factorialBoundPolyEqLe (c₀ t k : ℕ) :
    (c₀ + 3) * (t + 1) ^ (k + 1) - 3 + ((c₀ + 3) * (t + 1) ^ k - 3) + 2 + 1 ≤
      (c₀ + 3) * (t + 1 + 1) ^ (k + 1) - 3 := by
  have h := Nat.mul_le_mul_left (c₀ + 3) (powBd35 t k)
  have h1 := Nat.one_le_pow k (t + 1) (by omega)
  have h2 : 3 ≤ (c₀ + 3) * (t + 1) ^ k := by nlinarith
  have h3 : 3 ≤ (c₀ + 3) * (t + 1) ^ (k + 1) := by
    have := Nat.one_le_pow (k + 1) (t + 1) (by omega)
    nlinarith
  rw [mul_add] at h
  generalize (c₀ + 3) * (t + 1) ^ (k + 1) = X at h h3 ⊢
  generalize (c₀ + 3) * (t + 1) ^ k = Y at h h2 ⊢
  generalize (c₀ + 3) * (t + 1 + 1) ^ (k + 1) = Z at h ⊢
  omega
/-- 用归纳法证明和式的上界。 -/
private theorem powersetLeCard {r : ℕ} (T : Finset (Fin r)) (j : ℕ) :
    (∑ I ∈ T.powerset, if I.card ≤ j then 1 else 0 : ℕ) ≤ (T.card + 1) ^ j := by
  induction T using Finset.induction_on generalizing j with
  | empty =>
    simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, zero_le,
      ↓reduceIte, zero_add, one_pow, le_refl]
  | insert a T ha ih =>
    rw [Finset.sum_powerset_insert ha, Finset.card_insert_of_notMem ha]
    have hc : (∑ I ∈ T.powerset, if (insert a I).card ≤ j then 1 else 0 : ℕ) =
        ∑ I ∈ T.powerset, if I.card + 1 ≤ j then 1 else 0 :=
      Finset.sum_congr rfl fun I hI => by
        rw [Finset.card_insert_of_notMem fun h => ha (Finset.mem_powerset.mp hI h)]
    rw [hc]
    cases j with
    | zero =>
      have h0 : (∑ I ∈ T.powerset, if I.card + 1 ≤ 0 then 1 else 0 : ℕ) = 0 :=
        Finset.sum_eq_zero fun I _ => by simp
      have h1 := ih 0
      rw [pow_zero] at h1 ⊢
      omega
    | succ j =>
      have h0 : (∑ I ∈ T.powerset, if I.card + 1 ≤ j + 1 then 1 else 0 : ℕ) =
          ∑ I ∈ T.powerset, if I.card ≤ j then 1 else 0 :=
        Finset.sum_congr rfl fun I _ => by simp only [Nat.add_le_add_iff_right]
      have h1 := ih (j + 1)
      have h2 := ih j
      have h3 := powBd35 T.card j
      omega
/-- 由整数约束推出和式的上界。 -/
private theorem cardLePow_24 {r n : ℕ} (S : Finset (Fin r)) (j : ℕ) (hS : S.card ≤ r)
    (hj : j ≤ n) : ∑ I : {I // I ⊆ S}, (j - I.1.card) ≤ n * (r + 1) ^ n := by
  have h1 : ∀ I : {I // I ⊆ S}, j - I.1.card ≤ j * (if I.1.card ≤ j then 1 else 0) :=
    fun I => by split_ifs with h <;> omega
  calc ∑ I : {I // I ⊆ S}, (j - I.1.card)
      ≤ ∑ I : {I // I ⊆ S}, j * (if I.1.card ≤ j then 1 else 0) :=
        Finset.sum_le_sum fun I _ => h1 I
    _ = j * ∑ I ∈ S.powerset, (if I.card ≤ j then 1 else 0) := by
        rw [← Finset.mul_sum, Finset.sum_subtype S.powerset fun _ => Finset.mem_powerset]
    _ ≤ j * (S.card + 1) ^ j := Nat.mul_le_mul_left _ (powersetLeCard S j)
    _ ≤ n * (r + 1) ^ n := Nat.mul_le_mul hj
        ((Nat.pow_le_pow_left (by omega) j).trans (Nat.pow_le_pow_right (by omega) hj))
/-- 改写后证明基数恒等式。 -/
private theorem cardEq_194 {r : ℕ} (S : Finset (Fin r)) :
    Fintype.card {I // I ⊆ S} = 2 ^ S.card := by
  rw [Fintype.card_of_subtype S.powerset fun _ => Finset.mem_powerset, Finset.card_powerset]
/-- 由多项式不等式推出乘积的上界。 -/
private theorem finsuppLeCard {n c₀ P U : ℕ} (hn : 0 < n) (hP : 1 ≤ P)
    (h : 100 * n ^ 2 * (c₀ + 1) * P ≤ U) : 8 * (n * P) + 12 + 2 * ((c₀ + 3) * P) ≤ U := by
  have hn2 : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
  have h1 : n * P ≤ n ^ 2 * (c₀ + 1) * P := by
    have : n ≤ n ^ 2 * (c₀ + 1) := hn2.trans (Nat.le_mul_of_pos_right _ (by omega))
    exact Nat.mul_le_mul_right _ this
  have h2 : (c₀ + 1) * P ≤ n ^ 2 * (c₀ + 1) * P := by
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have h3 : 1 ≤ (c₀ + 1) * P := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h4 : (c₀ + 3) * P ≤ 3 * ((c₀ + 1) * P) := by nlinarith
  rw [mul_assoc, mul_assoc] at h
  rw [mul_assoc] at h1 h2
  omega
/-- 逐步推得和式的上界。 -/
private theorem addBound_228 {A : SmMask} {n : ℕ} {L : LiftData A n} (hU : L.FieldEqSubmatrixCond) {H T : ℝ}
    {G : NumberFieldRLeIndicatorEqData A.F n (L.U ^ 13) H T} {c₀ : ℕ} (hF : SignVec L G c₀) : G.r + 1 ≤ L.U := by
  have h := hF.count.2
  have hn : n ≠ 0 := (hU.arithAllDegreesFormLe.2.1).ne'
  have h1 : G.r + 1 ≤ (G.r + 1) ^ n := Nat.le_self_pow hn _
  have h2 : 1 ≤ 100 * n ^ 2 * (c₀ + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc G.r + 1 ≤ (G.r + 1) ^ n := h1
    _ ≤ 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n := Nat.le_mul_of_pos_left _ h2
    _ ≤ L.U := h
/-- 由多项式不等式推出L.x的上界。 -/
private theorem smallBound {A : SmMask} {n : ℕ} {L : LiftData A n} (hU : L.FieldEqSubmatrixCond) {H T : ℝ}
    {G : NumberFieldRLeIndicatorEqData A.F n (L.U ^ 13) H T} {c₀ : ℕ} (hF : SignVec L G c₀) {m : ℕ} (hm : m ≤ G.r) :
    L.x ≤ L.J - (G.ℓ + 4 * L.x) * m ∧ L.J - (G.ℓ + 4 * L.x) * m ≤ L.J := by
  have hSigma : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.arithAllDegreesFormLe.1
  have hxU : (L.U : ℝ) ≤ L.x := hU.size.2.2.2
  have hx0 : 0 ≤ L.x := by linarith
  have hH : 1 ≤ L.H := hU.size.2.2.1
  have pointsAux_13 : (L.U : ℝ) ^ 2 ≤ (L.U : ℝ) ^ 36 :=
    pow_le_pow_right₀ (by linarith) (by norm_num)
  have hUx : (L.U : ℝ) ^ 36 * L.x ≤ L.J := by
    have := hU.size.1
    have : 0 ≤ (L.U : ℝ) ^ 36 * L.H := by positivity
    nlinarith
  have hxJ : 4 * L.U * L.x ≤ 3 / 4 * L.J := by
    have h1 : (L.U : ℝ) ^ 2 * L.x ≤ (L.U : ℝ) ^ 36 * L.x := mul_le_mul_of_nonneg_right pointsAux_13 hx0
    have h2 : 100 * L.U * L.x ≤ (L.U : ℝ) ^ 2 * L.x := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSigma (by linarith)) hx0
    nlinarith
  have hℓ := G.weight
  have hSizeEq := hF.size.1
  have hm' : (m : ℝ) ≤ G.r := by exact_mod_cast hm
  have hr : (G.r : ℝ) + 1 ≤ L.U := by exact_mod_cast addBound_228 hU hF
  have h1 : G.ℓ * m ≤ G.ℓ * G.r := mul_le_mul_of_nonneg_left hm' hℓ.1
  have h2 : L.x * m ≤ L.x * G.r := mul_le_mul_of_nonneg_left hm' hx0
  have h3 : L.x * (G.r + 1) ≤ L.x * L.U := mul_le_mul_of_nonneg_left hr hx0
  have h4 : 0 ≤ (G.ℓ + 4 * L.x) * m := mul_nonneg (by linarith) (Nat.cast_nonneg m)
  constructor <;> nlinarith
/-- 整理多项式得L.x的上界。 -/
private theorem submEqBound {A : SmMask} {n : ℕ} {L : LiftData A n} (hU : L.FieldEqSubmatrixCond) {H T : ℝ}
    {G : NumberFieldRLeIndicatorEqData A.F n (L.U ^ 13) H T} {c₀ : ℕ} (hF : SignVec L G c₀) {i : ℕ}
    {I : Finset (Fin G.r)} (h : i + I.card ≤ G.r) :
    L.x ≤ smE (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I ∧
      smE (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I ≤ L.J := by
  have e : smE (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I =
      L.J - (G.ℓ + 4 * L.x) * ((i + I.card : ℕ) : ℝ) := by
    unfold smE
    push_cast
    ring
  rw [e]
  exact smallBound hU hF h
/-- 改写后证明和式非负。 -/
private theorem weightedOrderBound {ι : Type} [Fintype ι] (o : ι → ℕ) (z : ι → ℝ) (J : ℝ)
    (h0 : ∀ l, 0 ≤ z l) (hJA : ∀ l, z l ≤ J) :
    0 ≤ ∑ l, (o l : ℝ) * z l ∧ ∑ l, (o l : ℝ) * z l ≤ J * ((∑ l, o l : ℕ) : ℝ) := by
  refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _) (h0 l), ?_⟩
  rw [Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ => by
    rw [mul_comm J]
    exact mul_le_mul_of_nonneg_left (hJA l) (Nat.cast_nonneg _)
/-- 由多项式不等式推出幂的上界。 -/
private theorem lamBound_60 {κ lam J U D M c : ℝ} (hκ : κ ≤ 2 / 5 * lam ^ 2) (hJA : 0 ≤ J)
    (hU : 0 < U) (hD0 : 0 ≤ D) (hD : D ≤ J * (2 * M)) (hc : c ≤ U) (hM : 8 / 5 * M + 2 ≤ U) :
    2 * (κ * D + c * (lam ^ 2 * J / U)) ≤ U * lam ^ 2 * J := by
  have hΛ : 0 ≤ lam ^ 2 * J := mul_nonneg (sq_nonneg _) hJA
  have h1 : κ * D ≤ 2 / 5 * lam ^ 2 * (J * (2 * M)) :=
    mul_le_mul hκ hD hD0 (by positivity)
  have h2 : c * (lam ^ 2 * J / U) ≤ lam ^ 2 * J := by
    rw [← mul_div_assoc, div_le_iff₀ hU]
    nlinarith
  have h3 := mul_le_mul_of_nonneg_right hM hΛ
  nlinarith
/-- 用归纳法证明该结论。 -/
theorem sizeCastNonneg : CardCondHeightTransferCond_4 := by
  intro hB hO hM hSp hSB A n L hU H T G c₀ hF S
  have hx0 : 0 ≤ L.x := by linarith [hU.size.2.2.2, (show (0 : ℝ) ≤ L.U from Nat.cast_nonneg _)]
  have hJ0Aux : 0 ≤ L.J := by
    have := (smallBound hU hF (Nat.zero_le G.r)).1
    rw [Nat.cast_zero, mul_zero, sub_zero] at this
    linarith
  induction S using Finset.induction_on with
  | empty =>
    intro i j hi hj
    have hi' : i ≤ G.r := by simpa using hi
    have h1 := hF.base.2 i hi' j hj
    have hc : (c₀ + 3) * ((∅ : Finset (Fin G.r)).card + 1) ^ j - 3 = c₀ := by simp
    have hD : ∑ I : {I // I ⊆ (∅ : Finset (Fin G.r))}, ((j - I.1.card : ℕ) : ℝ) *
        smE (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I.1 =
        j * (L.J - (G.ℓ + 4 * L.x) * i) := by
      rw [← (toFunSubset G.r).sum_comp]
      simp [toFunSubset, smE]
    rw [hc, hD]
    exact unfoldInjective hB hU (toFunSubset G.r) (toFunSubset G.r) h1
      (fun _ => by simp [toFunSubset, smE])
      (fun _ _ => by simp [toFunSubset, phaseAux]) fun _ => by simp [toFunSubset]
  | insert a S ha ih =>
    intro i j hi hj
    have hct : (insert a S).card = S.card + 1 := Finset.card_insert_of_notMem ha
    rw [hct] at hi ⊢
    rcases j with _ | k
    · have h0 := hSB L hU
        (fun I : {I // I ⊆ insert a S} => smE (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) I.1)
        (fun I I' : {I // I ⊆ insert a S} => phaseAux G.s I.1 I'.1) 0 0 0
      have h1 := (h0.2 (h0.1 fun P => phaseGt G.s _ P)).1 0
        ((c₀ + 3) * (S.card + 1 + 1) ^ 0 - 3) le_rfl (Nat.zero_le _)
      simp only [Nat.zero_sub, Nat.cast_zero, zero_mul, Finset.sum_const_zero]
      exact h1
    · have hX := ih i (k + 1) (by omega) hj
      have hY := ih (i + 1) k (by omega) (by omega)
      set realAux_2 := fun I : {I // I ⊆ S} =>
        smE (L.J - (G.ℓ + 4 * L.x) * (i : ℕ)) (G.ℓ + 4 * L.x) I.1 with maxNonnegative_9
      set hLeSupOfLeLeftEq := fun I : {I // I ⊆ S} =>
        smE (L.J - (G.ℓ + 4 * L.x) * ((i + 1 : ℕ) : ℝ)) (G.ℓ + 4 * L.x) I.1 with hMap_293
      set hAsIdealEq := fun I I' : {I // I ⊆ S} => phaseAux G.s I.1 I'.1 with hwS
      set hImMono := fun I : {I // I ⊆ S} => k + 1 - I.1.card with hPrimrecSuccEqZero_7
      set hRatFuncEq := fun I : {I // I ⊆ S} => k - I.1.card with hAboveEqAboveBound
      set hElimEq_18 := ∑ I : {I // I ⊆ S}, ((k + 1 - I.1.card : ℕ) : ℝ) * realAux_2 I with hDX
      set IdealBind := ∑ I : {I // I ⊆ S}, ((k - I.1.card : ℕ) : ℝ) * hLeSupOfLeLeftEq I with hPowEqLtTwoPowSelf_2
      set mvPBd4 := (c₀ + 3) * (S.card + 1) ^ (k + 1) - 3 with hcXCore
      set ratFunc_6 := (c₀ + 3) * (S.card + 1) ^ k - 3 with hcY
      have hP1 : 1 ≤ (G.r + 1) ^ n := Nat.one_le_pow _ _ (by omega)
      have hN := finsuppLeCard hU.arithAllDegreesFormLe.2.1 hP1 hF.count.2
      have hSumMemSupport : ∑ I, hImMono I ≤ n * (G.r + 1) ^ n := cardLePow_24 S (k + 1) (by omega) hj
      have hsY : ∑ I, hRatFuncEq I ≤ n * (G.r + 1) ^ n := cardLePow_24 S k (by omega) (by omega)
      have hNLeAdd : n ≤ n * (G.r + 1) ^ n := Nat.le_mul_of_pos_right _ hP1
      have hpX : (S.card + 1) ^ (k + 1) ≤ (G.r + 1) ^ n :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hj)
      have hSubLeMul : (S.card + 1) ^ k ≤ (G.r + 1) ^ n :=
        (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have hPowEq_734 : mvPBd4 ≤ (c₀ + 3) * (G.r + 1) ^ n :=
        (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ hpX)
      have hRatFuncEq_4 : ratFunc_6 ≤ (c₀ + 3) * (G.r + 1) ^ n :=
        (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ hSubLeMul)
      have hcard : Fintype.card {I // I ⊆ S} ≤ 2 ^ G.r := by
        rw [cardEq_194]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hNBound_5 := hF.count.1
      have hRealEq_12 : ∀ I, L.x ≤ realAux_2 I ∧ realAux_2 I ≤ L.J := fun I =>
        submEqBound hU hF (by have := Finset.card_le_card I.2; omega)
      have hPowerset : ∀ I, L.x ≤ hLeSupOfLeLeftEq I ∧ hLeSupOfLeLeftEq I ≤ L.J := fun I =>
        submEqBound hU hF (by have := Finset.card_le_card I.2; omega)
      have hSumEq_66 : 0 ≤ hElimEq_18 ∧ hElimEq_18 ≤ L.J * ((∑ I, hImMono I : ℕ) : ℝ) :=
        weightedOrderBound hImMono realAux_2 L.J (fun I => hx0.trans (hRealEq_12 I).1) fun I => (hRealEq_12 I).2
      have hSumEq_88 : 0 ≤ IdealBind ∧ IdealBind ≤ L.J * ((∑ I, hRatFuncEq I : ℕ) : ℝ) :=
        weightedOrderBound hRatFuncEq hLeSupOfLeLeftEq L.J (fun I => hx0.trans (hPowerset I).1) fun I => (hPowerset I).2
      have hSumEqBy_10 : ((∑ I, hImMono I : ℕ) : ℝ) + ((∑ I, hRatFuncEq I : ℕ) : ℝ) ≤ 2 * (n * (G.r + 1) ^ n : ℕ) := by
        have : ∑ I, hImMono I + ∑ I, hRatFuncEq I ≤ 2 * (n * (G.r + 1) ^ n) := by omega
        exact_mod_cast this
      have hD : hElimEq_18 + IdealBind ≤ L.J * (2 * (n * (G.r + 1) ^ n : ℕ)) := by nlinarith
      have unitAux_4 : (8 * (n * (G.r + 1) ^ n) + 12 : ℕ) ≤ (L.U : ℝ) := by
        exact_mod_cast (show 8 * (n * (G.r + 1) ^ n) + 12 ≤ L.U by omega)
      have hU0Aux : (0 : ℝ) < L.U := by exact_mod_cast (show 0 < L.U by omega)
      push_cast at unitAux_4
      have epAux_3 : L.SrLam (Sum.elim realAux_2 hLeSupOfLeLeftEq) (cardIffValuationEq (Sum.elim hImMono hRatFuncEq))
          (L.S.κ * (hElimEq_18 + IdealBind) + ((mvPBd4 + ratFunc_6 + 1 : ℕ) : ℝ) * L.logA) (mvPBd4 + ratFunc_6) := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [Fintype.card_sum]
          omega
        · rintro (I | I)
          · exact (hRealEq_12 I).1
          · exact (hPowerset I).1
        · have h := (hO L.S (Sum.elim hImMono hRatFuncEq) (by rintro (I | I) <;> simp [hPrimrecSuccEqZero_7, hAboveEqAboveBound] <;> omega)).2.1
          rw [Fintype.sum_sum_type] at h
          refine h.trans ?_
          exact_mod_cast (show ∑ I, hImMono I + ∑ I, hRatFuncEq I ≤ L.U by omega)
        · unfold LiftData.logA LiftData.top
          have hc : ((mvPBd4 + ratFunc_6 + 1 : ℕ) : ℝ) ≤ L.U := by
            exact_mod_cast (show mvPBd4 + ratFunc_6 + 1 ≤ L.U by omega)
          exact lamBound_60 hU.lam.2.2 hJ0Aux hU0Aux (add_nonneg hSumEq_66.1 hSumEq_88.1) hD hc
            (by push_cast; linarith)
        · omega
      have hclosedAux := ((hSB L hU realAux_2 hAsIdealEq hImMono hElimEq_18 mvPBd4).2 hX).2.2.2.2.2 hLeSupOfLeLeftEq hAsIdealEq hRatFuncEq IdealBind ratFunc_6 epAux_3 hY
      have invLeInv : L.ParTest (Sum.elim realAux_2 hLeSupOfLeLeftEq) (Sum.elim hImMono hRatFuncEq) (hElimEq_18 + IdealBind) (mvPBd4 + ratFunc_6 + 2) := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Fintype.card_sum]
          omega
        · rintro (I | I)
          · exact (hRealEq_12 I).1
          · exact (hPowerset I).1
        · rintro (I | I) <;> simp [hPrimrecSuccEqZero_7, hAboveEqAboveBound] <;> omega
        · rw [Fintype.sum_sum_type]
          simp only [Sum.elim_inl, Sum.elim_inr]
          omega
        · rw [abs_of_nonneg (add_nonneg hSumEq_66.1 hSumEq_88.1)]
          have := mul_le_mul_of_nonneg_right
            (show (8 * (n * (G.r + 1) ^ n : ℕ) : ℝ) ≤ L.U by push_cast; linarith) hJ0Aux
          push_cast at hD this
          nlinarith
        · omega
      have hPl : InjectiveElimCond (Sum.inl : {I // I ⊆ S} → _) Sum.inr (Sum.elim hImMono hRatFuncEq) :=
        ⟨by rw [Sum.elim_inl_inr]; exact Function.injective_id,
          fun β => by simp only [Sum.elim_inl, Sum.elim_inr, hPrimrecSuccEqZero_7, hAboveEqAboveBound]; omega⟩
      have hZAux : L.MatAlg (Sum.elim realAux_2 hLeSupOfLeLeftEq) (inlInr_4 hAsIdealEq hAsIdealEq) Sum.inl Sum.inr (G.ℓ + 2 * L.x) :=
        hM L hU realAux_2 hLeSupOfLeLeftEq hAsIdealEq hAsIdealEq id id (G.ℓ + 2 * L.x) (by omega) fun N hN b =>
          ⟨fun l => if l = b then N else 0, fun l => by
            by_cases hl : l = b
            · subst hl
              simp only [↓reduceIte]
              calc |(N : ℝ)| * Real.exp (hLeSupOfLeLeftEq l + 2 * L.x)
                  ≤ Real.exp (G.ℓ + 2 * L.x) * Real.exp (hLeSupOfLeLeftEq l + 2 * L.x) :=
                    mul_le_mul_of_nonneg_right hN (Real.exp_pos _).le
                _ = Real.exp (realAux_2 l) := by
                    rw [← Real.exp_add]
                    congr 1
                    simp only [maxNonnegative_9, hMap_293, smE]
                    push_cast
                    ring
            · simp [hl, (Real.exp_pos _).le], fun α => by simp [natDeg, hwS, mul_comm]⟩
      have hlh : localHeight (G.s a) ≤ G.ℓ := by
        unfold localHeight
        rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
        exact max_le (Real.one_le_exp G.weight.1) (G.normLeHeight a)
      have hOneEq_12 : G.ℓ + 2 * L.x ≤ 2 * L.J := by
        have hr1 : (1 : ℝ) ≤ G.r := by exact_mod_cast Fin.pos a
        have h1 : G.ℓ ≤ G.ℓ * G.r := le_mul_of_one_le_right G.weight.1 hr1
        have h2 := (smallBound hU hF (le_refl G.r)).1
        have h3 : G.ℓ + 4 * L.x ≤ (G.ℓ + 4 * L.x) * G.r :=
          le_mul_of_one_le_right (by linarith [G.weight.1]) hr1
        linarith [G.weight.2, hF.size.1]
      have hElimEq_46 := hSp L hU (Sum.elim realAux_2 hLeSupOfLeLeftEq) (inlInr_4 hAsIdealEq hAsIdealEq) (Sum.elim hImMono hRatFuncEq) Sum.inl Sum.inr
        (G.s a) (G.ℓ + 2 * L.x) (hElimEq_18 + IdealBind) (mvPBd4 + ratFunc_6 + 2) invLeInv hPl hZAux (by linarith) hOneEq_12
        (fun v hvAux => G.off a v (by exact_mod_cast hvAux)) hclosedAux
      have hmono := ((hSB L hU _ _ _ _ _).2 hElimEq_46).1 (hElimEq_18 + IdealBind)
        ((c₀ + 3) * (S.card + 1 + 1) ^ (k + 1) - 3) le_rfl (factorialBoundPolyEqLe c₀ S.card k)
      have hI : ∀ I : {I // I ⊆ S}, (insert a I.1).card = I.1.card + 1 := fun I =>
        Finset.card_insert_of_notMem fun h => ha (I.2 h)
      have hz : ∀ l, smE (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) (zModElim ha l).1 =
          Sum.elim realAux_2 hLeSupOfLeLeftEq l := by
        rintro (I | I)
        · rfl
        · simp only [zModElim, Equiv.ofBijective_apply, insertAux_6, Sum.elim_inr, hMap_293,
            smE, hI]
          push_cast
          ring
      have ho : ∀ β, k + 1 - (zModElim ha β).1.card = Sum.elim hImMono hRatFuncEq β := by
        rintro (I | I)
        · rfl
        · simp only [zModElim, Equiv.ofBijective_apply, insertAux_6, Sum.elim_inr, hAboveEqAboveBound, hI]
          omega
      have hbalanced : ∑ K : {I // I ⊆ insert a S}, ((k + 1 - K.1.card : ℕ) : ℝ) *
          smE (L.J - (G.ℓ + 4 * L.x) * i) (G.ℓ + 4 * L.x) K.1 = hElimEq_18 + IdealBind := by
        rw [← (zModElim ha).sum_comp]
        simp_rw [ho, hz]
        rw [Fintype.sum_sum_type]
        rfl
      rw [hbalanced]
      exact unfoldInjective hB hU (zModElim ha) (zModElim ha) hmono hz
        (fun β l => phaseEqInl G.s ha β l) ho
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M53184 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21 ZModCond)
open Arithmetic.E.UFRep (dep3)
open Arithmetic.G (InrD mat2)
namespace DepStdCond
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
set_option maxRecDepth 4096 in
/-- 由线性关系推出和式的上界。 -/
theorem addBound_196 {K : RealDep A n} (hK : K.LamLowDepData) : K.realAux_2 + K.S.memOfValuationLeOne ≤ K.L := by
  have h1 := hK.logDetEqMax.2.2.1
  have h2 := hK.powBoundAux_20 hK.valuePos_3.le (show 13 < 60 by norm_num)
  have h3 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.valuePos_3.le (hK.powBd2 60).le
  change _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith
set_option maxRecDepth 4096 in
/-- 由线性关系推出乘积的上界。 -/
theorem mulBoundAux_128 {K : RealDep A n} (hK : K.LamLowDepData) : 2 * K.realAux_2 ≤ K.L := by
  have h1 := hK.logDetEqMax.2.2.1
  have h2 := hK.powBoundAux_20 hK.valuePos_3.le (show 13 < 60 by norm_num)
  have h3 := hK.logDetEqMax.2.1
  have h4 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.valuePos_3.le (hK.powBd2 60).le
  change _ ≤ K.J / (K.Q : ℝ) ^ 13
  linarith
/-- 由div_le_self推出K.L的上界。 -/
theorem divLeSelfValuePosLe {K : RealDep A n} (hK : K.LamLowDepData) : K.L ≤ K.J :=
  div_le_self hK.valuePos_3.le (hK.oneLeLam 13)
/-- 由整数约束推出K.S.SmH。 -/
theorem lowEq_8 {K : RealDep A n} (hK : K.LamLowDepData) (matE5 : LowMidMonoBotData K) {c : ℕ} (y : A.M.F)
    (hy : K.SubmCond_8 (K.Q ^ 43) y) (hc : c ≤ 100) : K.S.SmH (((K.Q ^ c : ℕ) : ℝ≥0) • y) := by
  refine matE5.low _ _ (matE5.smul (K.Q ^ c) _ y hy) ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by have := hK.hLe_4; omega) (by omega)
/-- 分情形证明SgSm。 -/
theorem logBound_235 (liouvilleAux_17 : StdLogCond) {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
    (hK : K.LamLowDepData) (matE5 : MonoAndAllPData K.S) (pderivGt : RangeInclusionDepDepData K dep τ) (R : DepSmDep K dep τ) (x : DepMatrixCarrier K dep) :
    K.S.EvalGtNcard K.μ fun P => (x.2 : ℕ) + 1 ≤ rangeInc K τ (G.InrD.submatId x.1) → ∀ m : ℕ,
      m * Real.log (P.1 : ℕ) + logLeRk2 K dep (zModGtSub K dep x.1 x.2) + K.realAux_2 ≤
        logLeRk2 K dep (zModGtSub K dep x.1 ((x.2 : ℕ) + 1)) → m * Real.log (P.1 : ℕ) ≤ K.J →
      SgSm (X := A.X P.1) R.Z ((A.natNeEval2 P.1).isUnitIffEval ((m : ℝ≥0) • R.yp))
        (powNeZero (updateTop (zModGtSub K dep x.1 ((x.2 : ℕ) + 1)) (zModGtSub K dep x.1 x.2)
          (((P.1 : ℕ) : ℤ) ^ m)))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.tiA 59) := by
  by_cases hx : (x.2 : ℕ) + 1 ≤ rangeInc K τ (G.InrD.submatId x.1)
  · have hi1 : (x.2 : ℕ) + 1 ≤ K.Q ^ 13 + 1 := hx.trans (pderivGt.ringHomMembership_2 (G.InrD.submatId x.1)).2.1
    have hi0Aux : (x.2 : ℕ) ≤ K.Q ^ 13 + 1 := (Nat.le_succ _).trans hi1
    have hNeA : zModGtSub K dep x.1 ((x.2 : ℕ) + 1) ≠ zModGtSub K dep x.1 x.2 := by
      intro h
      have := (pderivGt.inlInjEqEq _ _ _ _ hi1 hi0Aux h).2
      omega
    have hSubalgebraMemArith : IntMetricSpaceMulActionDepClass.int (zModGtSub K dep x.1 ((x.2 : ℕ) + 1)) = IntMetricSpaceMulActionDepClass.int (zModGtSub K dep x.1 x.2) :=
      (pderivGt.kind.1 _ _).trans (pderivGt.kind.1 _ _).symm
    have hMatBd : logLeRk2 K dep (zModGtSub K dep x.1 x.2) + 2 * K.realAux_2 ≤
        logLeRk2 K dep (zModGtSub K dep x.1 ((x.2 : ℕ) + 1)) := by
      rw [pderivGt.hDepEqAdd _ _ hi0Aux, pderivGt.hDepEqAdd _ _ hi1]
      have := mulBoundAux_128 hK
      push_cast
      linarith
    have e1 : (fun j => depAux_5 K dep τ (zModGtSub K dep x.1 ((x.2 : ℕ) + 1), j)) =
        dep3 (G.InrD.matDep x.1) ((x.2 : ℕ) + 1) :=
      funext fun j => pderivGt.hDepEq_2 _ _ j hx
    have e0 : (fun j => depAux_5 K dep τ (zModGtSub K dep x.1 x.2, j)) = dep3 (G.InrD.matDep x.1) x.2 :=
      funext fun j => pderivGt.hDepEq_2 _ _ j (Nat.le_of_succ_le hx)
    have hint : SubMem (fun j => depAux_5 K dep τ (zModGtSub K dep x.1 ((x.2 : ℕ) + 1), j))
        (fun j => depAux_5 K dep τ (zModGtSub K dep x.1 x.2, j)) := by
      rw [e1, e0]
      exact pderivGt.lamBound_6 x.1 x.2
    exact matE5.mono (liouvilleAux_17 K hK R.Z (logLeRk2 K dep) _ _ (depAux_5 K dep τ) R.yp R.hElimGt
      (fun δ => (pderivGt.size δ).2) pderivGt.card.1 hNeA hSubalgebraMemArith hMatBd R.toPDet.1 R.toPDet.2 hint) le_rfl
      fun P _ h _ => h
  · exact matE5.mono (matE5.of_forall (q := fun _ => True) fun _ _ => trivial) hK.valueNonneg_10
      fun _ _ _ h => absurd h hx
end DepStdCond
open DepStdCond in
set_option maxRecDepth 4096 in
/-- 由多项式不等式推出该结论。 -/
theorem varArithDep_2 : HeightTransferDepCondCond := by
  intro finishAux transfer liouvilleAux arithCond liouvilleAux_17 A n ι _ _ K dep τ hN hS R rkBd7 M hFinrankBoundBound hM hMb
  have matE5 := finishAux K.S
  have pderivGt := liouvilleAux K dep τ hN hS
  have mk := arithCond K hN
  have hμ := hN.valueNonneg_10
  have hAlgNeZero := hN.lamBinEntropy_2.1
  have hMemFilterDistinct := hN.leMulOfOneLeLeftMulLeMulOfNonnegLe
  have stepsAux := matE5.all (Finset.univ : Finset (DepMatrixCarrier K dep)) K.μ _
    fun x _ => logBound_235 liouvilleAux_17 hN matE5 pderivGt R x
  have hMatrixEqEq_2 := matE5.all (Finset.range K.j₀) (K.S.lamBinEntropy_2 + K.S.lamBinEntropy_2)
    (fun l P => A.B.scalarIm P.1 (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.U l) (R.h l • R.U l) ≤ K.S.η ∧
      A.B.scalarIm P.1 (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.h l • R.U l) (R.U l) ≤ K.S.η)
    fun l hl => by
      have hU := (R.exMatDiagonal.2.2 l (Finset.mem_range.1 hl).le).1
      have hSubmEq_20 := (mk.mv (R.h l) (R.U l) hU.1).2.2.1 _ hU
      have hQ : 0 < K.Q := by have := hN.hLe_4; omega
      have hU' := mk.low _ _ hU (Nat.pow_le_pow_right hQ (by norm_num))
      have hLowEq_7 := mk.low _ _ hSubmEq_20 (Nat.pow_le_pow_right hQ (by norm_num))
      exact matE5.and
        (matE5.mono (transfer K.S _ _ (lowEq_8 hN mk _ hU le_rfl) hLowEq_7).2.2 le_rfl
          fun _ _ h => h.1)
        (matE5.mono (transfer K.S _ _ (lowEq_8 hN mk _ hSubmEq_20 le_rfl) hU').2.2 le_rfl
          fun _ _ h => h.1)
  have hy₀ : K.S.SmH (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) := by
    have h0 := (R.exMatDiagonal.2.2 0 (Nat.zero_le _)).1
    rw [R.exMatDiagonal.1] at h0
    exact lowEq_8 hN mk _ h0 (by norm_num)
  have argumentAux_3 := matE5.all rkBd7.toFinset K.S.lamBinEntropy_2
    (fun ω P => A.B.scalarIm P.1 (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η)
    fun ω _ => matE5.mono (transfer K.S _ _ hy₀
      (mk.low 1 _ (R.depAux_16 ω).1 (hN.oneLePow 200))).2.2 le_rfl fun _ _ h => h.1
  have hLevelEq := matE5.depth M (K.Q * K.J) hM hMb
  have frobFp := matE5.and (matE5.and (matE5.and stepsAux hMatrixEqEq_2) argumentAux_3) hLevelEq
  have hPowEqBy_17 := hN.powBd2 15
  have hU : ((Finset.univ : Finset (DepMatrixCarrier K dep)).card : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    rw [Finset.card_univ]; exact_mod_cast pderivGt.card.2.1
  have hQ1Aux : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    simpa using hN.relLe (show 1 ≤ 15 by norm_num)
  have hQ2Aux : 2 * (K.Q : ℝ) ^ 2 ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by linarith [hN.powBd2 2]) (hN.powLeF (show 2 < 15 by norm_num))
  have hC : (rkBd7.toFinset.card : ℝ) ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by exact_mod_cast (List.toFinset_card_le rkBd7).trans hFinrankBoundBound) hQ1Aux
  have hR : ((Finset.range K.j₀).card : ℝ) ≤ (K.Q : ℝ) ^ 2 := by
    rw [Finset.card_range]; exact_mod_cast hN.depth.2.2
  have realAux_73 : (K.Q : ℝ) * K.J ≤ K.μ :=
    (mul_le_mul_of_nonneg_right (by simpa using hN.relLe (show 1 ≤ 20 by norm_num))
      hN.valuePos_3.le).trans hN.powBoundAux_83
  have t1 := mul_le_mul_of_nonneg_right hU hμ
  have t2 := mul_le_mul hC hMemFilterDistinct hAlgNeZero hPowEqBy_17.le
  have t3A : ((Finset.range K.j₀).card : ℝ) * (K.S.lamBinEntropy_2 + K.S.lamBinEntropy_2) ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    calc ((Finset.range K.j₀).card : ℝ) * (K.S.lamBinEntropy_2 + K.S.lamBinEntropy_2)
        ≤ (K.Q : ℝ) ^ 2 * (K.μ + K.μ) :=
          mul_le_mul hR (by linarith) (by linarith) (hN.powBd2 2).le
      _ = 2 * (K.Q : ℝ) ^ 2 * K.μ := by ring
      _ ≤ (K.Q : ℝ) ^ 15 * K.μ := mul_le_mul_of_nonneg_right hQ2Aux hμ
  have univPiFinset : 2 * ((K.Q : ℝ) * K.J) ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    calc 2 * ((K.Q : ℝ) * K.J) ≤ 2 * K.μ := by linarith
      _ ≤ (K.Q : ℝ) ^ 15 * K.μ :=
        mul_le_mul_of_nonneg_right (le_trans (by linarith [hN.leTransOnePosLe]) hQ1Aux) hμ
  have hmarkedCore := mul_le_mul_of_nonneg_right (hN.powLeF (show 15 < 60 by norm_num)) hμ
  obtain ⟨P, hP, ⟨⟨hPs, hSubringGtMvPoly⟩, hPc⟩, hNatDegreeLeN⟩ := matE5.cardAux_4 frobFp (hN.xLtCard (by nlinarith))
  have hlq : Real.log (P.1 : ℕ) ≤ K.S.memOfValuationLeOne := (K.S.hP P hP).2
  have hLqNonneg : 0 < Real.log (P.1 : ℕ) := Real.log_pos (by exact_mod_cast P.1.2.one_lt)
  have hIntermediateFieldMembership := addBound_196 hN
  have fieldRangeAux_3 := divLeSelfValuePosLe hN
  have hzJ := hN.logDetEqMax.2.2.1
  have hzs := hN.logDetEqMax.1
  have hpos : 0 ≤ (K.L - K.realAux_2) / Real.log (P.1 : ℕ) := div_nonneg (by linarith) hLqNonneg.le
  have hhi : (⌊(K.L - K.realAux_2) / Real.log (P.1 : ℕ)⌋₊ : ℝ) * Real.log (P.1 : ℕ) ≤ K.L - K.realAux_2 :=
    (le_div_iff₀ hLqNonneg).1 (Nat.floor_le hpos)
  have hlo : K.L - K.realAux_2 <
      ((⌊(K.L - K.realAux_2) / Real.log (P.1 : ℕ)⌋₊ : ℝ) + 1) * Real.log (P.1 : ℕ) :=
    (div_lt_iff₀ hLqNonneg).1 (Nat.lt_floor_add_one _)
  have hmpos : 0 < ⌊(K.L - K.realAux_2) / Real.log (P.1 : ℕ)⌋₊ :=
    Nat.floor_pos.2 ((one_le_div hLqNonneg).2 (by linarith))
  refine ⟨P.1, ⌊(K.L - K.realAux_2) / Real.log (P.1 : ℕ)⌋₊,
    ⟨(hN.subA P hP).2, hmpos, by linarith, hhi, fun β i hi => ?_,
      fun l hl => hSubringGtMvPoly l (Finset.mem_range.2 hl)⟩, hNatDegreeLeN,
    fun ω hω => hPc ω (List.mem_toFinset.2 hω)⟩
  have hi1 : i < K.Q ^ 13 + 1 := Nat.lt_of_succ_le (hi.trans (pderivGt.ringHomMembership_2 (G.InrD.submatId β)).2.1)
  have hMatBd : (⌊(K.L - K.realAux_2) / Real.log (P.1 : ℕ)⌋₊ : ℝ) * Real.log (P.1 : ℕ) +
      logLeRk2 K dep (zModGtSub K dep β i) + K.realAux_2 ≤ logLeRk2 K dep (zModGtSub K dep β (i + 1)) := by
    rw [pderivGt.hDepEqAdd β i hi1.le, pderivGt.hDepEqAdd β (i + 1) hi1]
    push_cast
    linarith
  exact hPs ⟨β, ⟨i, hi1⟩⟩ (Finset.mem_univ _) hi _ hMatBd (by linarith)
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA
open Arithmetic.E (sm16)
open Arithmetic.G (InrD mat2)
namespace DepPrimesCond
variable {A : SmMask} {n : ℕ} {ι : Type}
/-- 由定义得powNeZero恒等式。 -/
theorem depAux_92 {σ τ ρ C : Type} (φ : (σ → ℤ) → τ → ℤ)
    (ψ : (τ → ℤ) → ρ → ℤ) :
    powNeZero (C := C) (ψ ∘ φ) = powNeZero ψ ∘ powNeZero φ := rfl
/-- 由定义得powNeZero恒等式。 -/
theorem depAux_90 {σ C : Type} : powNeZero (C := C) (id : (σ → ℤ) → σ → ℤ) = id := rfl
section
variable (K : RealDep A n) (dep : ι → ℕ)
/-- 定义depAux_54的取值规则。 -/
def depAux_54 (u : ℤ) (c : InrD dep → ℕ) (v : toLexA K dep → ℤ) : toLexA K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ c x.1 then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (zModGtSub K dep x.1 k)
    else v (.inl x)
  | .inr x => v (.inr x)
variable {K dep}
/-- 逐点验证depAux_54恒等式。 -/
theorem depEqId (u : ℤ) : depAux_54 K dep u 0 = id := by
  funext v x
  cases x with
  | inl x => simp [depAux_54]
  | inr x => rfl
/-- 逐点验证depAux_54恒等式。 -/
theorem depEq_54 (τ : ι → ℝ≥0) (u : ℤ) :
    depAux_54 K dep u (fun β => rangeInc K τ (G.InrD.submatId β)) = depAux_8 K dep τ u := by
  funext v x
  cases x <;> rfl
/-- 用外延性验证和式恒等式。 -/
theorem depEqInl_3 (β : InrD dep) {i : ℕ} (h : i < K.Q ^ 13 + 1) :
    zModGtSub K dep β (i + 1) = .inl (β, ⟨i, h⟩) := by
  change Sum.inl (β, Fin.ofNat _ i) = _
  congr
  exact Fin.ext (by simp [Nat.mod_eq_of_lt h])
/-- 由整数约束推出depAux_54恒等式。 -/
theorem depEqRange_2 (u : ℤ) (c : InrD dep → ℕ) (v : toLexA K dep → ℤ)
    (β : InrD dep) {i : ℕ} (hi : i ≤ c β) (hQ : i ≤ K.Q ^ 13 + 1) :
    depAux_54 K dep u c v (zModGtSub K dep β i) =
      ∑ k ∈ Finset.range (i + 1), u ^ (i - k) * v (zModGtSub K dep β k) := by
  cases i with
  | zero => simp [depAux_54, zModGtSub]
  | succ j =>
    rw [depEqInl_3 β (by omega)]
    simp only [depAux_54]
    simp only [hi, ↓reduceIte]
/-- 分情形证明和式恒等式。 -/
theorem depEqUpdateTop [DecidableEq ι] (u : ℤ) (c : InrD dep → ℕ) (β : InrD dep)
    (hc : c β < K.Q ^ 13 + 1) :
    depAux_54 K dep u (c + Pi.single β 1) =
      updateTop (zModGtSub K dep β (c β + 1)) (zModGtSub K dep β (c β)) u ∘ depAux_54 K dep u c := by
  funext v x
  have hr := depEqInl_3 (K := K) β hc
  simp only [Function.comp_apply, updateTop]
  by_cases hx : x = zModGtSub K dep β (c β + 1)
  · subst hx
    rw [Function.update_self, depEqRange_2 u c v β le_rfl hc.le, hr]
    simp only [depAux_54, Pi.add_apply, Pi.single_eq_same, le_refl, ↓reduceIte,
      show ¬ (c β + 1 ≤ c β) from by omega]
    rw [Finset.sum_range_succ, Finset.mul_sum, add_comm, Nat.sub_self, pow_zero, one_mul, ← hr]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ c β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show c β + 1 - k = (c β - k) + 1 by omega, pow_succ']
    ring
  · rw [Function.update_of_ne hx]
    cases x with
    | inr x => rfl
    | inl x =>
      obtain ⟨β', i'⟩ := x
      have hcondCore : ((i' : ℕ) + 1 ≤ (c + Pi.single β 1 : InrD dep → ℕ) β') ↔
          ((i' : ℕ) + 1 ≤ c β') := by
        by_cases hb : β' = β
        · subst hb
          have hNeA : (i' : ℕ) ≠ c β' := by
            intro he
            apply hx
            rw [hr]
            congr
            exact Fin.ext he
          simp only [Pi.add_apply, Pi.single_eq_same]
          omega
        · simp [hb]
      simp only [depAux_54]
      by_cases h1 : (i' : ℕ) + 1 ≤ c β'
      · simp only [h1, hcondCore.mpr h1, ↓reduceIte]
      · have h2 := mt hcondCore.mp h1
        simp only [h1, h2, ↓reduceIte]
end
/-- 用归纳法证明SgSm。 -/
theorem sumEqDep [Fintype ι] [DecidableEq ι] (depAux_138 : PrimesLocCond) {K : RealDep A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (bGt : RangeInclusionDepDepData K dep τ) {q : Nat.Primes}
    (Z : toLexA K dep × K.C → sm16) (pt : A.X q) (u : ℤ)
    {p δ : ℝ} (hZImpl : ∀ α, Loc (Z α))
    (hstepA : ∀ (β : InrD dep) (i : ℕ), i + 1 ≤ rangeInc K τ (G.InrD.submatId β) →
      SgSm Z pt (powNeZero (updateTop (zModGtSub K dep β (i + 1)) (zModGtSub K dep β i) u)) p δ) :
    ∀ (N : ℕ) (c : InrD dep → ℕ), (∀ β, c β ≤ rangeInc K τ (G.InrD.submatId β)) → ∑ β, c β = N →
      SgSm Z pt (powNeZero (depAux_54 K dep u c)) (N * p) (N * δ) := by
  obtain ⟨hidAux, -, hcomp, -⟩ := depAux_138 Z pt hZImpl
  intro N
  induction N with
  | zero =>
    intro c _ hsum
    have hc : c = 0 := funext fun β => (Finset.sum_eq_zero_iff.mp hsum) β (Finset.mem_univ β)
    subst hc
    simpa [depEqId, depAux_90] using hidAux
  | succ N ih =>
    intro c hle hsum
    obtain ⟨β, hβ⟩ : ∃ β, c β ≠ 0 := by
      by_contra hallAux
      push Not at hallAux
      simp [hallAux] at hsum
    set c₀ := Function.update c β (c β - 1) with hc₀
    have hsplit : c = c₀ + Pi.single β 1 := by
      funext β'
      by_cases hb : β' = β
      · subst hb; simp [c₀]; omega
      · simp [c₀, hb]
    have hInfinitePlaceEqLog : ∑ β', c₀ β' = N := by
      have := hsum
      rw [hsplit] at this
      simpa [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single'] using this
    have hTopEqBy : ∀ β', c₀ β' ≤ rangeInc K τ (G.InrD.submatId β') := by
      intro β'
      by_cases hb : β' = β
      · subst hb; simp only [c₀, Function.update_self]; exact (Nat.sub_le _ _).trans (hle _)
      · simp only [c₀, Function.update_of_ne hb]; exact hle β'
    have hAddEq_53 : c₀ β + 1 = c β := by simp [c₀]; omega
    have htop : c₀ β + 1 ≤ rangeInc K τ (G.InrD.submatId β) := hAddEq_53 ▸ hle β
    have hQ : c₀ β < K.Q ^ 13 + 1 := by
      have := (bGt.ringHomMembership_2 (G.InrD.submatId β)).2.1
      omega
    have algMap147 := hcomp _ _ _ _ _ _ (ih c₀ hTopEqBy hInfinitePlaceEqLog) (hstepA β (c₀ β) htop)
    rw [← depAux_92, ← depEqUpdateTop u c₀ β hQ, ← hsplit] at algMap147
    convert algMap147 using 1 <;> push_cast <;> ring
end DepPrimesCond
open DepPrimesCond in
/-- 逐步推得DepCondCond_10。 -/
theorem depHshape : DepCondCond_10 := by
  intro hLtAux_13 depAux_138 A n ι _ _ K dep τ hPreEq hshapeCore q Z pt u p δ hZImpl hp hδ hstepA
  have bGt := hLtAux_13 K dep τ hPreEq hshapeCore
  obtain ⟨-, hmono, -, -⟩ := depAux_138 Z pt hZImpl
  have hN : ∑ β : InrD dep, rangeInc K τ (G.InrD.submatId β) ≤ K.Q ^ 15 :=
    calc ∑ β : InrD dep, rangeInc K τ (G.InrD.submatId β) ≤ ∑ _β : InrD dep, (K.Q ^ 13 + 1) :=
          Finset.sum_le_sum fun β _ => (bGt.ringHomMembership_2 _).2.1
      _ = Fintype.card (DepMatrixCarrier K dep) := by simp [DepMatrixCarrier, Fintype.card_prod]
      _ ≤ K.Q ^ 15 := bGt.card.2.1
  have hN' : ((∑ β : InrD dep, rangeInc K τ (G.InrD.submatId β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    exact_mod_cast hN
  have algMap147 := sumEqDep depAux_138 bGt Z pt u hZImpl (fun β i hi => hstepA β i hi) _
    (fun β => rangeInc K τ (G.InrD.submatId β)) (fun _ => le_rfl) rfl
  rw [depEq_54] at algMap147
  exact hmono _ _ _ _ _ algMap147 (mul_le_mul_of_nonneg_right hN' hp)
    (mul_le_mul_of_nonneg_right hN' hδ)
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21)
open Arithmetic.E.UFRep (eNNRealId)
open Arithmetic.G (InrD mat2)
namespace DepPrimesCond_4
variable {A : SmMask} {q : Nat.Primes}
/-- 改写后证明距离的上界。 -/
theorem distBound_95 (m : ℕ) (y y' : A.M.F) :
    dist ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y')) ≤ m * dist y y' := by
  refine ((A.natNeEval2 q).intgIdL _ _).1.trans ?_
  rw [L2F.eqNeSimpEq, L2F.eqNeSimpEq, RMA.distE, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (L2F.distBd2 (A.natNeEval2 q).totalRank_eq_one y y') (Nat.cast_nonneg m)
/-- 改写后证明距离的上界。 -/
theorem distBound_99 (g : APF.Ultralimits.sgEquiv) (m : ℕ) (y : A.M.F) :
    dist (g • (A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) ≤ m * dist (g • y) y := by
  have h : g • (A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y) = (A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • (g • y)) :=
    (A.placeEq q g ((m : ℝ≥0) • y) y ((A.natNeEval2 q).isUnitIffEval y)).1.symm.trans
      (congrArg (A.natNeEval2 q).isUnitIffEval (A.toGsGeo.sgAbsEq g (m : ℝ≥0) y))
  rw [h]
  exact distBound_95 m (g • y) y
end DepPrimesCond_4
open DepPrimesCond_4 in
set_option maxRecDepth 4096 in
/-- 由多项式不等式推出DepCondCond_9。 -/
theorem depLoc : DepCondCond_9 := by
  intro liouvilleAux liouvilleAux_4 liouvilleAux_2 liouvilleAux_5 liouvilleAux_3 liouvilleAux_13 liouvilleAux_14 A n ι _ _ K dep τ hK hS R q m hG
  have hDepEq_6 := liouvilleAux K dep τ hK hS
  have fderivAux_19 := liouvilleAux_4 K dep τ hK hS
  have hloc : ∀ α, Loc (R.Z α) := R.hElimGt.1
  have hbig : ∀ α, K.realAux_2 ≤ logLeRk2 K dep α := fun α => (hDepEq_6.size α).2
  have hfam : K.S.GradedFam R.Z ((10 : ℕ) * K.π) :=
    ((liouvilleAux_5 K hK).2 R.Z (logLeRk2 K dep) R.hElimGt hDepEq_6.card.1).1 hbig 10 (by norm_num)
  have hc : (1 : ℕ) + 1 ≤ K.Q ^ 59 := by
    have h := hK.powBoundAux_13 (i := 0) (j := 59) (by norm_num)
    rw [pow_zero, mul_one] at h
    linarith
  have hLeRflEq_3 : 1 ≤ K.tiA 60 := hK.oneBound_7 le_rfl
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨?_, ?_, ?_⟩
  ·
    have hL := liouvilleAux_14 K dep τ hK hS q R.Z ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • R.yp)) (((q : ℕ) : ℤ) ^ m)
      (K.π / (K.Q : ℝ) ^ 20) (m * K.tiA 59) hloc (div_nonneg hK.arithmeticOrder.1.le (hK.powBd2 20).le)
      (mul_nonneg hm (hK.valPos4 59).le) hG.step
    have hB := (liouvilleAux_13 R.Z ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • R.yp)) hloc).2.2.2 _ _ _ (R.mvPEqEval q m) hL
    have h5 := liouvilleAux_3 K hK R.Z (K.mvPIffEval _) (aevalEqCoeff K dep τ) (depAux_5 K dep τ) R.y₀ R.yp (K.tiA 60) (K.tiA 60)
      100 100 1 1 hfam R.depAux_9 R.toPDet.2 (by norm_num) (by norm_num) hc
    have hdist : dist R.yp R.y₀ ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.tiA 60 + K.tiA 60 + 1) := by
      rw [dist_comm]
      linarith [(abs_le.1 h5.1).2, fderivAux_19.topE]
    have hd : dist ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • R.yp)) (R.mvPEqEval q m) ≤
        m * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.tiA 60 + K.tiA 60 + 1)) :=
      (distBound_95 m R.yp R.y₀).trans (mul_le_mul_of_nonneg_left hdist hm)
    have e1 : (K.Q : ℝ) ^ 15 * (m * K.tiA 59) = m * K.tiA 44 := by
      rw [mul_left_comm, hK.powEq_4 (a := 15) (i := 44) (j := 59) (by norm_num)]
    have hQ2Aux : 100 ≤ (K.Q : ℝ) ^ 2 := by
      have h := hK.powLeF (i := 0) (j := 2) (by norm_num)
      rwa [pow_zero, mul_one] at h
    have hunit : K.tiA 44 + 2 * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.tiA 60 + K.tiA 60 + 1)) ≤
        2 * (K.Q : ℝ) ^ 2 * K.lam := by
      have hLogEq_13 : K.tiA 44 ≤ K.lam :=
        (hK.powLeLeOneInvPosLe (i := 0) (j := 44) (by norm_num)).trans_eq RealDep.LamLowDepData.lamEq_3
      have relIndexAux_2 : K.tiA 60 ≤ K.lam :=
        (hK.powLeLeOneInvPosLe (i := 0) (j := 60) (by norm_num)).trans_eq RealDep.LamLowDepData.lamEq_3
      have hQl : 100 * K.lam ≤ (K.Q : ℝ) ^ 2 * K.lam := mul_le_mul_of_nonneg_right hQ2Aux hK.lamStrictBd.le
      linarith [hK.lamBound_3]
    have hp : (K.Q : ℝ) ^ 15 * (K.π / (K.Q : ℝ) ^ 20) ≤ K.π / 4 := by
      rw [hK.powEq_15 K.π (a := 15) (i := 5) (j := 20) (by norm_num)]
      have h := hK.powLeF (i := 0) (j := 5) (by norm_num)
      rw [pow_zero, mul_one] at h
      exact div_le_div_of_nonneg_left hK.arithmeticOrder.1.le (by norm_num) (by linarith)
    refine (liouvilleAux_13 R.Z (R.mvPEqEval q m) hloc).2.1 _ _ _ _ _ hB hp ?_
    rw [e1]
    have hmuCore := mul_le_mul_of_nonneg_left hunit hm
    nlinarith [hd, hmuCore]
  ·
    intro g hoff
    have hElimEq_7 : LocMes (R.Z ∘ Prod.map Sum.inl id) (K.filterAux_4 (logLeRk2 K dep ∘ Sum.inl)) 0 :=
      Arithmetic.E.arithElimInr.1 R.Z _ 0 R.hElimGt
        ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
    have hFamEq_2 : K.S.GradedFam (R.Z ∘ Prod.map Sum.inl id) ((10 : ℕ) * K.π) :=
      ((liouvilleAux_5 K hK).2 _ (logLeRk2 K dep ∘ Sum.inl) hElimEq_7 hDepEq_6.card.2.1).1 (fun α => hbig _) 10
        (by norm_num)
    have hpullCore : TopBotCond id (K.mvPIffEval (DepMatrixCarrier K dep)) (K.mvPIffEval (DepMatrixCarrier K dep)) :=
      ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
    have hoff' : saMvP (submAux_21 g (R.Z ∘ Prod.map Sum.inl id)) (eNNRealId id (R.Z ∘ Prod.map Sum.inl id))
        ((1 : ℕ) * K.π) := by
      rw [Nat.cast_one, one_mul]
      exact hoff
    have h2 := (liouvilleAux_2 K hK (R.Z ∘ Prod.map Sum.inl id) (K.mvPIffEval (DepMatrixCarrier K dep))).carry
      (R.Z ∘ Prod.map Sum.inl id) id (K.mvPIffEval (DepMatrixCarrier K dep)) g (rangeInclusionDep K dep τ) R.y₀ (K.tiA 60) 99 1 1
      (fun α => hloc _) hoff' hpullCore R.inlDep
    have h3 := liouvilleAux_3 K hK (R.Z ∘ Prod.map Sum.inl id) (K.mvPIffEval (DepMatrixCarrier K dep)) (rangeInclusionDep K dep τ) (rangeInclusionDep K dep τ)
      (g • R.y₀) R.y₀ (K.tiA 60) (K.tiA 60) 99 100 1 1 hFamEq_2 h2 R.inlDep (by norm_num) (by norm_num) hc
    have hy : dist (g • R.y₀) R.y₀ ≤ 3 * K.tiA 60 := by
      linarith [(abs_le.1 h3.1).2, h3.2.2.2.2]
    exact (distBound_99 g m R.y₀).trans (mul_le_mul_of_nonneg_left hy hm)
  ·
    have h4 := liouvilleAux_3 K hK R.Z (K.mvPIffEval _) (aevalEqCoeff K dep τ) (aevalEqCoeff K dep τ) R.y₀ R.y₀ (K.tiA 60) (K.tiA 60)
      100 100 1 1 hfam R.depAux_9 R.depAux_9 (by norm_num) (by norm_num) hc
    have hN : 0 ≤ radius R.y₀.negShift := by
      have h := dist_nonneg (x := (A.natNeEval2 q).isUnitIffEval R.y₀) (y := L2Pt.o)
      rwa [GeoPlace.dist5] at h
    have hlu : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hK.logDetEqMax.1]
    unfold LogDistCond DepSmDep.mvPEqEval
    rw [GeoPlace.dist5, L2F.eqNeSimpEq, val3, NNReal.coe_natCast]
    calc Real.log (q : ℕ) * (m * radius R.y₀.negShift) = (m * Real.log (q : ℕ)) * radius R.y₀.negShift := by ring
      _ ≤ K.L * radius R.y₀.negShift := mul_le_mul_of_nonneg_right hlu hN
      _ ≤ K.L * (valLtOne K.S (aevalEqCoeff K dep τ) 0 + K.tiA 60) :=
          mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h4.2.2.1).2]) hK.valuePos_8.le
      _ = K.L * valLtOne K.S (aevalEqCoeff K dep τ) 0 + K.tiA 73 * K.J := by rw [mul_add, RealDep.LamLowDepData.mulEqAdd_2]
      _ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J := by
          have hLamEq_6 : K.tiA 73 ≤ K.lam :=
            (hK.powLeLeOneInvPosLe (i := 0) (j := 73) (by norm_num)).trans_eq RealDep.LamLowDepData.lamEq_3
          have h8Aux := hK.powLeF (i := 0) (j := 8) (by norm_num)
          rw [pow_zero, mul_one] at h8Aux
          have hLamEqDivEqMulInv : K.tiA 73 * K.J ≤ (K.Q : ℝ) ^ 8 * K.lam / 2 * K.J :=
            mul_le_mul_of_nonneg_right (by nlinarith [hK.lamStrictBd]) hK.valuePos_3.le
          linarith [fderivAux_19.all]
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
end

/- P.M49240 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 saMvP submAux_21 ZModCond)
open Arithmetic.E.UFRep (eNNRealId)
/-- 改写后证明radius恒等式。 -/
private theorem isoEqEq3 {K : Type} [Field K] (W : GsGeo K) (g : APF.Ultralimits.sgEquiv) (z : W.M.F) :
    radius (W.actFil g z).negShift = radius z.negShift := by
  have e : (W.actFil g z).negShift = W.actFil g z.negShift := by rw [L2F.negShift, W.sgMatEq]; rfl
  rw [e, RMA.radius, RMA.radius, ← (W.isoAux2 g).dist_eq z.negShift 0, W.exFilter]
/-- 逐步推得距离的上界。 -/
private theorem distLeMul_52 {K : Type} [Field K] (W : GsGeo K) (g : APF.Ultralimits.sgEquiv) (z : W.M.F) :
    dist z (W.actFil g z) ≤ 2 * radius z.negShift := by
  have e : dist z (W.actFil g z) = dist z.negShift (W.actFil g z.negShift) := by
    rw [← L2F.dist17 z (W.actFil g z) (-z.mom1)]
    rfl
  have e0 : dist 0 (W.actFil g z.negShift) = radius z.negShift := by
    rw [← W.exFilter g, (W.isoAux2 g).dist_eq, dist_comm]
    rfl
  rw [e]
  calc dist z.negShift (W.actFil g z.negShift) ≤ dist z.negShift 0 + dist 0 (W.actFil g z.negShift) := dist_triangle _ _ _
    _ = 2 * radius z.negShift := by rw [e0, two_mul]; rfl
/-- 改写后证明radius恒等式。 -/
private theorem resEq_32 {A : SmMask} (P : A.prodMes) (y : A.M.F) :
    radius (A.reduceFil P y).negShift = radius y.negShift := by
  change radius ((A.reduceFil P y).shift (-(A.reduceFil P y).mom1)) = radius (y.shift (-y.mom1))
  rw [SmMask.resE2, ← SmMask.res9, SmMask.res3]
/-- 以求和定义zMod_39。 -/
private def zMod_39 {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ) (ψ : (𝒜 → ℤ) → 𝒜 → ℤ) :
    (𝒜 → ZMod q) →+ (𝒜 → ZMod q) where
  toFun u β := ∑ α, u α * (ψ (Pi.single α 1) β : ZMod q)
  map_zero' := by
    funext β
    simp
  map_add' u u' := by
    funext β
    simp [add_mul, Finset.sum_add_distrib]
/-- 分情形证明zMod_39恒等式。 -/
private theorem zModEq_169 {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ)
    {ψ : (𝒜 → ℤ) → 𝒜 → ℤ} (hψ : ∀ v v', ψ (v + v') = ψ v + ψ v') (v : 𝒜 → ℤ) :
    zMod_39 q ψ (fun α => (v α : ZMod q)) = fun β => (ψ v β : ZMod q) := by
  let f : (𝒜 → ℤ) →+ (𝒜 → ℤ) := AddMonoidHom.mk' ψ hψ
  have hvAux : ψ v = ∑ α, v α • ψ (Pi.single α 1) := by
    change f v = ∑ α, v α • f (Pi.single α 1)
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← map_zsmul]
    congr 1
    funext β
    by_cases hb : β = α <;> simp [hb]
  funext β
  rw [hvAux]
  simp [zMod_39, Finset.sum_apply]
/-- 逐点验证Function.Surjective。 -/
private theorem surjectiveZMod {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (q : ℕ)
    {ψ : (𝒜 → ℤ) → 𝒜 → ℤ} (hψ : ValFinty ψ) : Function.Surjective (zMod_39 q ψ) := by
  intro u
  choose k hk using fun α => ZMod.intCast_surjective (n := q) (u α)
  obtain ⟨v, hvAux⟩ := hψ.2 k
  refine ⟨fun α => (v α : ZMod q), ?_⟩
  rw [zModEq_169 q hψ.1, hvAux]
  exact funext hk
/-- 逐点验证该结论。 -/
theorem arithRep : HeightTransferCond_10 := by
  intro hM hT hEvalGtElim A n S 𝒜 _ _ F
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, resAux_22, hVarArithVar, hVarArithVar_2, -⟩ :=
    Arithmetic.E.arithElimInr
  refine ⟨?rep, ?mono, ?box, ?comp, ?move, ?sym⟩
  case rep =>
    intro σ _ _ w a y e p m h
    obtain ⟨B, hB, hw⟩ := h
    refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
    obtain ⟨hfr, hd⟩ := hw P hP logHt8
    exact ⟨S.mvPEqEval w a P E, fun g hg => (hEvalGtElim S P w E hP hfr hE.1).fix a g hg, hd E hE⟩
  case mono =>
    intro y e p m e' p' m' h he hp hm
    exact (hM S).mono h hm fun P _ hq E hE => by
      obtain ⟨x, hx, hd⟩ := hq E ⟨hE.1, hE.2.trans hp⟩
      exact ⟨x, hx, hd.trans he⟩
  case box =>
    intro y y' e e' p m m' h h' hy hy'
    obtain ⟨-, -, hC⟩ := hT S y y' hy hy'
    refine (hM S).mono ((hM S).and ((hM S).and h h') hC) le_rfl fun P _ hq E hE => ?_
    obtain ⟨⟨hq, hq'⟩, -, ht, -⟩ := hq
    obtain ⟨u, hu, d1⟩ := hq E hE
    obtain ⟨u', hu', d2⟩ := hq' E hE
    refine ⟨(APF.RMA.box (u) (u')), fun g hg => ?_, ?_⟩
    · change (A.rkBd P).actFil g ((APF.RMA.box (u) (u'))) = (APF.RMA.box (u) (u'))
      rw [GsGeo.sgAbsEq2]
      exact congrArg₂ (fun v w : (A.rkBd P).M.F => APF.RMA.box v w) (hu g hg) (hu' g hg)
    · have powInj := RMA.distBd (A.reduceFil P y) (A.reduceFil P y') u u'
      have triA := dist_triangle (A.reduceFil P ((APF.RMA.box (y) (y')))) ((APF.RMA.box (A.reduceFil P y) (A.reduceFil P y'))) ((APF.RMA.box (u) (u')))
      linarith
  case comp =>
    intro y e p m φ hφ hL h
    refine (hM S).mono h le_rfl fun P _ hq E hE => ?_
    obtain ⟨u, hu, d1⟩ := hq E hE
    refine ⟨L2F.comp φ hφ u, fun g hg => ?_, ?_⟩
    · have e0 := Arithmetic.E.UnivFilterH.WinWt.MatAlg.pushNegEq
        (⟨((A.rkBd P).act.hom g).app Unit, OrderHomClass.mono _⟩ :
          (A.rkBd P).M.Sub Unit →o (A.rkBd P).M.Sub Unit) ((A.rkBd P).rank_act g Unit)
        (((A.rkBd P).act.hom g).app Unit).map_top' hφ hL.continuous u
      exact e0.trans (congrArg (L2F.comp φ hφ) (hu g hg))
    · have e1 : A.reduceFil P (L2F.comp φ hφ y) = L2F.comp φ hφ (A.reduceFil P y) :=
        Arithmetic.E.UnivFilterH.WinWt.MatAlg.pushNegEq (A.polyE P) (A.rank_red P) (A.redEqTop2 P) hφ
          hL.continuous y
      rw [e1]
      refine ((L2F.lipschitzWith4 hφ hL).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul]
      exact d1
  case move =>
    intro φ ψ g y e p p' m hloc hoff hψ hψφ h
    refine (hM S).mono h le_rfl fun P _ hq E hE => ?_
    have hgECore := resAux_22 _ (submAux_21 g F) (eNNRealId φ F) _ p p' (hVarArithVar _ F E p hE hloc g) hoff
    have hEImpl := hVarArithVar_2 _ (eNNRealId φ F) (fun α => moveVar g (E α)) (p + p') F (zMod_39 _ ψ) hgECore
      (surjectiveZMod _ hψ) fun ω => by
        rw [zModEq_169 _ hψ.1]
        exact funext fun β => by
          rw [show (fun α => eNNRealId φ F α ω) = φ fun α => F α ω from rfl, hψφ]
    obtain ⟨x, hx, hd⟩ := hq _ hEImpl
    refine ⟨g⁻¹ • x, fun h hh => ?_, ?_⟩
    · have hk : (g * h * g⁻¹) • x = x := by
        refine hx _ fun β => ?_
        funext ω
        change zMod_39 _ ψ (fun α => moveVar g (E α) ((g * h * g⁻¹).1.symm ω)) β =
          zMod_39 _ ψ (fun α => moveVar g (E α) ω) β
        refine congrArg (fun v => zMod_39 _ ψ v β) (funext fun α => ?_)
        exact congrFun ((Arithmetic.E.UFRep.locEq_19 g h (E α)).trans (congrArg (moveVar g) (hh α))) ω
      rw [← mul_smul, show h * g⁻¹ = g⁻¹ * (g * h * g⁻¹) by group, mul_smul, hk]
    · rw [show A.reduceFil P (g⁻¹ • y) = g⁻¹ • A.reduceFil P y from SmMask.res5 P g⁻¹ y, dist_smul]
      exact hd
  case sym =>
    intro I g y e p m m' h hf
    refine (hM S).mono ((hM S).and h hf) le_rfl fun P _ ⟨hq, E, hE, hI⟩ => ?_
    obtain ⟨u, hu, hd⟩ := hq E hE
    have hr : A.reduceFil P (g • y) = g • A.reduceFil P y := SmMask.res5 P g y
    have hd' : dist (g • A.reduceFil P y) (g • u) ≤ e := by rwa [dist_smul]
    refine ⟨_, fun ω α => moveVar g (E α) ω, g • u, hI, fun h hh => ?_, fun g' _ => ?_, hr ▸ hd'⟩
    · have hk : ∀ α, moveVar (g⁻¹ * h * g) (E α) = E α := fun α => by
        funext ω
        have e1 := congrFun (congrFun hh (g.1 ω)) α
        have hω : (g⁻¹ * h * g).1.symm ω = g.1.symm (h.1.symm (g.1 ω)) := by
          rw [Equiv.symm_apply_eq]
          simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
        change E α ((g⁻¹ * h * g).1.symm ω) = E α ω
        rw [hω]
        simpa [moveVar] using e1
      rw [← mul_smul, show h * g = g * (g⁻¹ * h * g) by group, mul_smul, hu _ hk]
    · have hz := distLeMul_52 (A.rkBd P) g' (g • A.reduceFil P y)
      rw [show (A.rkBd P).actFil g' (g • A.reduceFil P y) = g' • g • A.reduceFil P y from rfl] at hz
      have hc : radius (g • A.reduceFil P y).negShift = radius y.negShift :=
        (isoEqEq3 (A.rkBd P) g (A.reduceFil P y)).trans (resEq_32 P y)
      have h1 := dist_triangle4 (g • u) (g • A.reduceFil P y) (g' • g • A.reduceFil P y) (g' • g • u)
      have h2 : dist (g' • g • A.reduceFil P y) (g' • g • u) ≤ e := by rwa [dist_smul]
      rw [dist_comm] at hd'
      linarith
end Arithmetic.AllDegreesForm.BigOperatorsLam
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
open APF APF.Ultralimits RMA CAT0
open APF.ResGeo (pairV SameLaw)
namespace SubmLocCond_4
variable {Γ : Type}
/-- 整理多项式得SameLaw。 -/
theorem allInjEq {E₁ E₂ E₃ E₄ : MSS → Γ} (h : Indep (pairV E₄ E₃) (pairV E₂ E₁))
    (indepAux_50 : Indep E₄ E₃) (h₂₁ : Indep E₂ E₁)
    (l : SameLaw E₃ E₁) : SameLaw (pairV (pairV E₄ E₃) (pairV E₂ E₁))
        (pairV (pairV E₄ E₁) (pairV E₂ E₃)) := by
  have all : ∀ a b c d : Γ, eventProb (fun ω => (E₄ ω = a ∧ E₃ ω = b) ∧ E₂ ω = c ∧ E₁ ω = d) =
      eventProb (fun ω => E₄ ω = a) * eventProb (fun ω => E₁ ω = b) *
               (eventProb (fun ω => E₂ ω = c) * eventProb fun ω => E₁ ω = d) := fun a b c d => by
    have e := h.2.2 (a, b) (c, d)
    simp only [Prod.mk.injEq] at e
    rw [e, indepAux_50.2.2, h₂₁.2.2, l b]
  rintro ⟨⟨a, b⟩, c, d⟩
  simp only [Prod.mk.injEq]
  refine (all a b c d).trans (Eq.trans ?_
      ((all a d c b).symm.trans (ResGeo.ExpDep.propextSmEq fun ω => by tauto)))
  ring
/-- 逐点验证moveVar恒等式。 -/
theorem eIdL (g : APF.Ultralimits.sgEquiv) (E : MSS → Γ) : moveVar g⁻¹ (moveVar g E) = E :=
  funext fun ω => congrArg E (g.1.symm_apply_apply ω)
end SubmLocCond_4
open SubmLocCond_4
/-- 逐点验证该结论。 -/
theorem locFix : HeightTransferCond_19 := by
  intro K _ W Γ E x δ loc fix cardBd
  have statement_eq_proof_type : ∀ a b : sgEquiv, moveVar a E = moveVar b E → a • x = b • x := fun a b e => by
    have := fix (b⁻¹ * a) ((congrArg (moveVar b⁻¹) e).trans (eIdL b E))
    rwa [mul_smul, inv_smul_eq_iff] at this
  have mat15 : ∀ a b : sgEquiv, Indep (moveVar a E) (moveVar b E) → dist (b • x) (a • x) ≤ δ := fun a b h => by
    have h' := h.locA b⁻¹
    rw [eIdL] at h'
    have := cardBd (b⁻¹ * a) h'
    rwa [← dist_smul b, mul_smul, smul_inv_smul] at this
  refine ⟨fun h => ?_, fun g g' h₂₁ h => ?_⟩
  · obtain ⟨I, hE, hh⟩ := ResGeo.ExpDep.exDependsOn loc (loc.locA h)
    obtain ⟨g, I', disjointSpan, elimNeZero⟩ := ResGeo.exDisjoint I ∅
    rw [Finset.union_empty] at disjointSpan
    have hg := elimNeZero.dependsOn4 (Finset.disjoint_empty_left _) (Z := E) (by rwa [Finset.empty_union])
    rw [Finset.empty_union] at hg
    have d₁ := cardBd g (ResGeo.indepA hg hE disjointSpan)
    have d₂ := mat15 g h (ResGeo.indepA hg hh disjointSpan)
    linarith [dist_triangle_right x (h • x) (g • x)]
  · have h' : Indep (pairV (moveVar (g' * g) E) (moveVar g' E)) (pairV (moveVar g E) E) := h
    have hDistEqMono : dist x (g' • x) ≤ δ :=
      cardBd g' (h'.mono (ResGeo.ExpDep.smInj2 _ _)
          (ResGeo.ExpDep.smInj2 _ _))
    have hDistEqMatrix : dist (g • x) ((g' * g) • x) ≤ δ :=
      mat15 _ g (h'.mono (ResGeo.ExpDep.smInj _ _)
          (ResGeo.ExpDep.smInj _ _))
    obtain ⟨γ, hγ⟩ := ResGeo.conj' (h'.1.evalEqZero h'.2.1)
        (((loc.locA (g' * g)).evalEqZero loc).evalEqZero ((loc.locA g).evalEqZero (loc.locA g')))
      (allInjEq h' (h₂₁.locA g') h₂₁ (ResGeo.ExpDep.locA6 loc g'))
    have e₄ : γ • (g' * g) • x = (g' * g) • x :=
      (mul_smul γ _ x).symm.trans (statement_eq_proof_type _ _ (funext fun ω => congrArg (·.1.1) (congrFun hγ ω)))
    have e₃ : γ • g' • x = x :=
      (mul_smul γ _ x).symm.trans (fix _ (funext fun ω => congrArg (·.1.2) (congrFun hγ ω)))
    have e₂ : γ • g • x = g • x := (mul_smul γ _ x).symm.trans
        (statement_eq_proof_type _ _ (funext fun ω => congrArg (·.2.1) (congrFun hγ ω)))
    have e₁ : γ • x = g' • x := statement_eq_proof_type _ _ (funext fun ω => congrArg (·.2.2) (congrFun hγ ω))
    have box : ∀ (a : sgEquiv) (y z : W.M.F), a • ((APF.RMA.box (y) (z))) = (APF.RMA.box (a • y) (a • z)) := W.sgAbsEq2
    have diag : dist ((APF.RMA.box (g' • x) (g • x))) ((APF.RMA.box (x) ((g' * g) • x))) =
        dist ((APF.RMA.box (x) (g • x))) ((APF.RMA.box (g' • x) ((g' * g) • x))) := by
      rw [← dist_smul γ ((APF.RMA.box (x) (g • x))), box, box, e₁, e₂, e₃, e₄]
    have left : ∀ z : W.M.F, dist ((APF.RMA.box (x) (z))) ((APF.RMA.box (g' • x) (z))) ≤ δ := fun z =>
      (distBd _ _ _ _).trans (by rwa [dist_self, add_zero])
    have right : ∀ y : W.M.F, dist ((APF.RMA.box (y) (g • x))) ((APF.RMA.box (y) ((g' * g) • x))) ^ 2 ≤ δ ^ 2 := fun y =>
      pow_le_pow_left₀ dist_nonneg ((distBd _ _ _ _).trans (by rwa [dist_self, zero_add])) 2
    have δ0 : 0 ≤ δ := dist_nonneg.trans hDistEqMono
    have q := distBd4 ((APF.RMA.box (x) (g • x))) ((APF.RMA.box (g' • x) (g • x))) ((APF.RMA.box (x) ((g' * g) • x))) ((APF.RMA.box (g' • x) ((g' * g) • x)))
    have prod := mul_le_mul (left (g • x)) (left ((g' * g) • x)) dist_nonneg δ0
    rw [box, ← mul_smul]
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    rw [diag] at q
    linarith [right x, right (g' • x)]
end Arithmetic.AllDegreesForm.BigOperatorsLam
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
open APF APF.Ultralimits RMA
namespace RenamingInvSmulEqIff
/-- 由valStrictBd推出S.SmH。 -/
theorem transLe_2 {A : SmMask} {n : ℕ} (S : SubRead A n) {y : A.M.F} (hy : S.SmH y) (g : APF.Ultralimits.sgEquiv) :
    S.SmH (g • y) :=
  ⟨hy.1.valStrictBd g, TransIsLtOne.mapTopBot hy.2.1 g, (A.actAbsEq g hy.1).trans_le hy.2.2⟩
end RenamingInvSmulEqIff
open RenamingInvSmulEqIff in
/-- 分情形证明该结论。 -/
theorem subgroupEquivArith : HeightTransferCond_27 := by
  classical
  intro hM hT num5 A n S I y δ e m finrankLog_3 withTopAux_4
  have hK := hM S
  have algMap147 : ∀ (P : A.prodMes) (k : APF.Ultralimits.sgEquiv), A.reduceFil P (k • y) = k • A.reduceFil P y := fun P k => A.res5 P k y
  refine ⟨?_, fun hAddLeFoldl h => ?_⟩
  · obtain ⟨B1A, hB1, h1⟩ := withTopAux_4
    obtain ⟨N₀, hN₀⟩ := Arithmetic.E.UnivFilterH.WinWt.TranscendentalEval.val6 S.W (fun P J => P ∉ B1A →
        ∃ (Γ : Type) (V : MSS → Γ) (w : (A.rkBd P).M.F), DependsOn V (J : Set MAI) ∧
        Indep V (ResGeo.smSz I) ∧
        (∀ h : APF.Ultralimits.sgEquiv, moveVar h V = V → h • w = w) ∧ (∀ g : APF.Ultralimits.sgEquiv, Indep (moveVar g V) V → dist w (g • w) ≤ δ) ∧
        dist (A.reduceFil P y) w ≤ e)
      (fun P J J' hJA hq hP => by
        obtain ⟨Γ, V, w, hE, hrestA⟩ := hq hP
        exact ⟨Γ, V, w, Arithmetic.E.UnivFilterH.WinWt.TranscendentalEval.dependsOnAux_10 hE hJA, hrestA⟩)
      (fun P hP => by
        by_cases logHt8 : P ∈ B1A
        · exact ⟨∅, fun h => absurd logHt8 h⟩
        · obtain ⟨Γ, V, w, overIndep_2, hrestA⟩ := h1 P hP logHt8
          obtain ⟨J, hJA⟩ := overIndep_2.1
          exact ⟨J, fun _ => ⟨Γ, V, w, hJA, overIndep_2, hrestA⟩⟩)
    obtain ⟨g, K', hK', hEx⟩ := ResGeo.exDisjoint ((I ∪ N₀) \ I) (I ∪ (I ∪ N₀))
    have hd1Core : Disjoint I ((I ∪ N₀) \ I ∪ K') := Finset.disjoint_left.2 fun x hxI hx => by
      rcases Finset.mem_union.1 hx with h | h
      · exact (Finset.mem_sdiff.1 h).2 hxI
      · exact Finset.disjoint_left.1 hK' h (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))
    have hd2Core : Disjoint K' ((I ∪ N₀) \ I) :=
      Finset.disjoint_left.2 fun x hx hx' =>
        Finset.disjoint_left.1 hK' hx (Finset.mem_union_left _ hx')
    have hsub : I ∪ N₀ ⊆ I ∪ ((I ∪ N₀) \ I) := fun x hx => by
      simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
    have oneInfty2 : Arithmetic.E.UnivFilterH.DisjointRenamingCond I g := ⟨(I ∪ N₀) \ I ∪ K', hd1Core, (ResGeo.EquivPermH.renaming hEx).1⟩
    refine ⟨g, oneInfty2, ?_⟩
    obtain ⟨-, -, hTr⟩ := hT S y (g • y) finrankLog_3 (transLe_2 S finrankLog_3 g)
    have hSubmFinrankBound : S.EvalGtNcard m fun P => ∃ (Γ : Type) (V : MSS → Γ) (w : (A.rkBd P).M.F),
        DependsOn V (N₀ : Set MAI) ∧ Indep V (ResGeo.smSz I) ∧
        (∀ h : APF.Ultralimits.sgEquiv, moveVar h V = V → h • w = w) ∧
        (∀ g : APF.Ultralimits.sgEquiv, Indep (moveVar g V) V → dist w (g • w) ≤ δ) ∧ dist (A.reduceFil P y) w ≤ e :=
      ⟨B1A, hB1, fun P hP logHt8 => hN₀ P hP logHt8⟩
    refine hK.mono (hK.and hSubmFinrankBound hTr) le_rfl fun Q _ hQ => ?_
    obtain ⟨⟨Γ, V, w, primesAux_23, overIndep_2, hfix, homMove, hdist⟩, -, h2b, -⟩ := hQ
    rw [algMap147 Q g] at h2b
    have hDependsOnEq_6 : DependsOn V ((I ∪ ((I ∪ N₀) \ I) : Finset MAI) : Set MAI) :=
      Arithmetic.E.UnivFilterH.WinWt.TranscendentalEval.dependsOnAux_10 primesAux_23 (Finset.subset_union_right.trans hsub)
    have hGDivisibility := Arithmetic.E.UnivFilterH.WinWt.Indep.disjointMonoRight V I ((I ∪ N₀) \ I) K' g hd1Core hd2Core hDependsOnEq_6 hEx overIndep_2
    refine ⟨Γ × Γ, ResGeo.pairV (moveVar g V) V, (APF.RMA.box (w) (g • w)), hGDivisibility.2, fun h hh => ?_,
      fun g' => (num5 (A.rkBd Q) V w δ overIndep_2.1 hfix homMove).2 g g' hGDivisibility.1, ?_⟩
    · have hA : moveVar h (moveVar g V) = moveVar g V := congrArg (fun F : MSS → Γ × Γ => fun ω => (F ω).1) hh
      have hB : moveVar h V = V := congrArg (fun F : MSS → Γ × Γ => fun ω => (F ω).2) hh
      have hw : h • w = w := hfix h hB
      have hEvalEqZero : h • g • w = g • w := by
        have hc := hfix (g⁻¹ * h * g) (by
          change moveVar g⁻¹ (moveVar h (moveVar g V)) = V
          rw [hA]; exact funext fun ω => congrArg V (g.1.symm_apply_apply ω))
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at hc
        exact hc
      calc h • ((APF.RMA.box (w) (g • w))) = (APF.RMA.box (h • w) (h • (g • w))) := GsGeo.sgAbsEq2 (A.rkBd Q) h w (g • w)
        _ = (APF.RMA.box (w) (g • w)) := by rw [hw, hEvalEqZero]
    · have prodMulDistribHprod := RMA.distBd (A.reduceFil Q y) (g • A.reduceFil Q y) w (g • w)
      have b1A := dist_smul g (A.reduceFil Q y) w
      have triA := dist_triangle (A.reduceFil Q ((APF.RMA.box (y) (g • y)))) ((APF.RMA.box (A.reduceFil Q y) (g • A.reduceFil Q y))) ((APF.RMA.box (w) (g • w)))
      linarith
  ·
    obtain ⟨-, -, hTr⟩ := hT S y (h • y) finrankLog_3 (transLe_2 S finrankLog_3 h)
    obtain ⟨P, hPW, ⟨Γ, V, x, overIndep_2, hfix, homMove, hdist⟩, -, -, distAux_13, -⟩ :=
      hK.cardAux_4 (hK.and withTopAux_4 hTr) hAddLeFoldl
    rw [algMap147 P h] at distAux_13
    have hx := (num5 (A.rkBd P) V x δ overIndep_2.1 hfix homMove).1 h
    have a1 := dist_triangle4 (A.reduceFil P y) x (h • x) (h • A.reduceFil P y)
    have b1A := dist_smul h x (A.reduceFil P y)
    have b2A := dist_comm x (A.reduceFil P y)
    linarith
end Arithmetic.AllDegreesForm.BigOperatorsLam
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
open APF APF.Ultralimits RMA
namespace SubgroupEquivCond
/-- 改写后证明APF.RMA.box恒等式。 -/
private theorem negAddRevEq {L : Type*} [CRL L] (u v : L2F L) :
    (APF.RMA.box (u.negShift) (v.negShift)) = ((APF.RMA.box (u) (v))).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2, RMA.boxMidEqL,
    L2F.natAbsE, L2F.addE, neg_add_rev]
/-- 由线性关系推出RMA.radius的上界。 -/
private theorem mulBoundAux_113 {A : SmMask} (g : APF.Ultralimits.sgEquiv) (y : A.M.F) :
    RMA.radius ((APF.RMA.box (y) (g • y))).negShift ≤ 2 * RMA.radius y.negShift := by
  have hg : dist (g • y).negShift 0 = dist y.negShift 0 := by
    change dist (A.toGsGeo.actFil g y).negShift 0 = _
    rw [L2F.negShift, L2F.negShift, A.toGsGeo.sgMatEq]
    change dist (A.toGsGeo.actFil g (y.shift (-y.mom1))) 0 = _
    calc _ = dist (A.toGsGeo.actFil g (y.shift (-y.mom1))) (A.toGsGeo.actFil g 0) := by
          rw [A.toGsGeo.exFilter]
      _ = _ := (A.toGsGeo.isoAux2 g).dist_eq _ _
  have hb := RMA.distBd y.negShift (g • y).negShift 0 0
  rw [RMA.boxEqTop] at hb
  unfold RMA.radius
  rw [← negAddRevEq]
  linarith
/-- 整理多项式得幂恒等式。 -/
private theorem powEq_200 (δ : ℝ) (j : ℕ) :
    2 * (√2 * δ) / √2 ^ j = 2 * (2 * δ / √2 ^ (j + 1)) := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : √2 ≠ 0 := by positivity
  have hq : √2 ^ j ≠ 0 := by positivity
  have e : 2 * δ / (√2 ^ j * √2) = √2 * δ / √2 ^ j := by
    rw [div_eq_div_iff (by positivity) hq]
    linear_combination (-(δ * √2 ^ j)) * hs
  rw [pow_succ, e]
  ring
end SubgroupEquivCond
open SubgroupEquivCond in
/-- 用归纳法证明该结论。 -/
theorem haBGt : HeightTransferCond_20 := by
  intro hT num5 A n S I Φ j₀ h a₀ a₁ a' μ hΦ ha₀ ha₁ ha' hμ j
  have c0 : 0 ≤ S.c₀ := S.bGt.nonneg
  have submAux_243 : 0 ≤ S.lamBinEnt := by unfold SubRead.lamBinEnt; positivity
  have dDvdT : 0 ≤ S.algIndepEqZero := Real.sqrt_nonneg _
  induction j with
  | zero =>
    intro y ρ D δ e m hy hρ hD hsym hδ he hm
    obtain ⟨xEqZero, ly, algebraMapEq_8⟩ := hy
    simp only [pow_zero, one_mul] at hρ hD
    push_cast at hm
    have low : S.SmH y := ⟨xEqZero, ly.mono hρ, by linarith⟩
    have homMove := (num5 S I y δ e m low hsym).2 (by linarith)
    have hε : 0 ≤ 2 * δ + 2 * e + S.algIndepEqZero := by linarith
    have hle := hΦ.le y _ low hε fun l => homMove (h l)
    have k1A : a₁ * (2 * δ + 2 * e + S.algIndepEqZero) ≤ a₁ * (2 * δ + 2 * (e + S.algIndepEqZero)) :=
      mul_le_mul_of_nonneg_left (by linarith) ha₁
    simp only [pow_zero, div_one, Nat.cast_zero, zero_mul, add_zero]
    linarith
  | succ j ih =>
    intro y ρ D δ e m hy hρ hD hsym hδ he hm
    obtain ⟨xEqZero, ly, algebraMapEq_8⟩ := hy
    have D0Aux : 0 ≤ A.D y := A.valNonneg4 xEqZero
    have hRStrictBound : ρ ≤ S.ratFuncSubmodule := le_trans (Nat.le_mul_of_pos_left ρ (by positivity)) hρ
    have algebraMapAux_151 : 2 ^ j * (2 * ρ) ≤ S.ratFuncSubmodule := by rw [← mul_assoc, ← pow_succ]; exact hρ
    have hpj : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have hD2Core : 2 ^ j * ((2 * D + S.lamBinEnt) + S.lamBinEnt) ≤ S.TrdegOverCondition := by
      have e2 : (2 : ℝ) ^ j * ((2 * D + S.lamBinEnt) + S.lamBinEnt) = 2 ^ (j + 1) * (D + S.lamBinEnt) := by ring
      rw [e2]; exact hD
    have hMaxBound_2 : D + S.lamBinEnt ≤ S.TrdegOverCondition := by nlinarith
    have low : S.SmH y := ⟨xEqZero, ly.mono hRStrictBound, by linarith⟩
    obtain ⟨⟨g, hoff, hIsSymmEqMatrix⟩, -⟩ := num5 S I y δ e m low hsym
    have fg : A.IsFinGenerated (g • y) := xEqZero.valStrictBd g
    have logAbs : BinFm.IntStep (g • y) ρ := Ultralimits.TransIsLtOne.mapTopBot ly g
    have Dg : A.D (g • y) = A.D y := A.actAbsEq g xEqZero
    have hMonoEq_8 : S.SmH (g • y) := ⟨fg, logAbs.mono hRStrictBound, by rw [Dg]; exact low.2.2⟩
    obtain ⟨hDz, -⟩ := hT S y (g • y) low hMonoEq_8
    have hb := hΦ.box y (g • y) low hMonoEq_8
    have hi := hΦ.inv g y hoff low
    have mvPolyAux_15 : BinFm.IntStep ((APF.RMA.box (y) (g • y))) (2 * ρ) := by rw [two_mul]; exact ly.box logAbs
    have SizedSubringUnivDescPochhammerClass : A.D ((APF.RMA.box (y) (g • y))) ≤ 2 * D + S.lamBinEnt := by linarith
    have heAux : 0 ≤ 2 * e + S.algIndepEqZero := by linarith
    have hLe_2 : 0 ≤ √2 * δ := mul_nonneg (Real.sqrt_nonneg 2) hδ
    push_cast at hm ⊢
    have hm' : m + S.lamBinEntropy_2 + ((j : ℝ) + 1) * S.lamBinEntropy_2 < S.card := by linarith
    have IH := ih ((APF.RMA.box (y) (g • y))) (2 * ρ) (2 * D + S.lamBinEnt) (√2 * δ) (2 * e + S.algIndepEqZero) (m + S.lamBinEntropy_2)
      ⟨xEqZero.box fg, mvPolyAux_15, SizedSubringUnivDescPochhammerClass⟩ algebraMapAux_151 hD2Core hIsSymmEqMatrix hLe_2 heAux hm'
    rw [powEq_200] at IH
    set q := 2 * δ / √2 ^ (j + 1)
    set Y := RMA.radius y.negShift
    have hY : 0 ≤ Y := RMA.valNN _
    have hc : 0 ≤ a₀ + j * a' := add_nonneg ha₀ (mul_nonneg (Nat.cast_nonneg j) ha')
    have k1A : (a₀ + j * a') * RMA.radius ((APF.RMA.box (y) (g • y))).negShift ≤ (a₀ + j * a') * (2 * Y) :=
      mul_le_mul_of_nonneg_left (mulBoundAux_113 g y) hc
    have k2A : 0 ≤ a' * Y := mul_nonneg ha' hY
    nlinarith
end Arithmetic.AllDegreesForm.BigOperatorsLam
end
end
end
