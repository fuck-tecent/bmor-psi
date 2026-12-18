import Conjectures.Goldbach.AlreadFourTerm.Abc.WittCoordinates
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M65319 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
structure UltrafilterFilterAtTopExpNonnegData where
  𝒰 : Ultrafilter ℕ
  le : (𝒰 : Filter ℕ) ≤ atTop
  u : ℕ → ℝ
  tendstoGtHyperfilter : Tendsto u 𝒰 atTop
def expAux_19 (u ϑ : ℝ) : ℚ := if 0 ≤ ϑ then ⌈Real.exp (ϑ * u)⌉ else (⌈Real.exp (-ϑ * u)⌉ : ℚ)⁻¹
namespace WordFromColsTheory
theorem expStrictBound_14 (x : ℝ) : (0 : ℚ) < ⌈Real.exp x⌉ := by exact_mod_cast Int.ceil_pos.2 (Real.exp_pos x)
theorem expPos_2 (u ϑ : ℝ) : 0 < expAux_19 u ϑ := by
  unfold expAux_19
  split_ifs
  exacts [expStrictBound_14 _, inv_pos.2 (expStrictBound_14 _)]
theorem logBound_392 {x : ℝ} (hx : 0 ≤ x) : |Real.log (⌈Real.exp x⌉ : ℤ) - x| ≤ Real.log 2 := by
  have h₁ : Real.exp x ≤ (⌈Real.exp x⌉ : ℤ) := Int.le_ceil _
  have h₂ : ((⌈Real.exp x⌉ : ℤ) : ℝ) ≤ 2 * Real.exp x := by
    linarith [Int.ceil_lt_add_one (Real.exp x), Real.one_le_exp hx]
  have h₃ := Real.log_le_log (Real.exp_pos x) h₁
  have h₄ := Real.log_le_log ((Real.exp_pos x).trans_le h₁) h₂
  rw [Real.log_mul two_ne_zero (Real.exp_pos x).ne'] at h₄
  rw [Real.log_exp] at h₃ h₄
  rw [abs_of_nonneg (sub_nonneg.2 h₃)]
  linarith
theorem logBound_138 {u : ℝ} (hu : 0 ≤ u) (ϑ : ℝ) : |Real.log (expAux_19 u ϑ) - ϑ * u| ≤ Real.log 2 := by
  unfold expAux_19
  split_ifs with h
  · simpa using logBound_392 (mul_nonneg h hu)
  · have := logBound_392 (mul_nonneg (neg_nonneg.2 (not_le.1 h).le) hu)
    rw [Rat.cast_inv, Real.log_inv, Rat.cast_intCast, ← abs_neg]
    convert this using 2
    ring
variable {σ : UltrafilterFilterAtTopExpNonnegData}
theorem lamBd2 (σ : UltrafilterFilterAtTopExpNonnegData) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 0 < σ.u J := σ.tendstoGtHyperfilter.eventually_gt_atTop 0
theorem cLeMul (σ : UltrafilterFilterAtTopExpNonnegData) (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), C ≤ ε * σ.u J :=
  (σ.tendstoGtHyperfilter.const_mul_atTop hε).eventually_ge_atTop C
def FilterCond_4 (σ : UltrafilterFilterAtTopExpNonnegData) (f g : ℕ → ℝ) : Prop := ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + ε * σ.u J
section FilterCond_4
variable {f g h : ℕ → ℝ} {a b : ℝ}
theorem FilterCond_4.aAux {K : ℝ} (hK : 0 < K) (H : ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + K * (ε * σ.u J)) :
    FilterCond_4 σ f g := fun ε hε => (H (ε / K) (div_pos hε hK)).mono fun J hJA => by
  rwa [← mul_assoc, mul_div_cancel₀ _ hK.ne'] at hJA
theorem FilterCond_4.trans (h₁ : FilterCond_4 σ f g) (h₂ : FilterCond_4 σ g h) : FilterCond_4 σ f h :=
  .aAux two_pos fun ε hε => by
    filter_upwards [h₁ ε hε, h₂ ε hε] with J h₁ h₂
    linarith
theorem FilterCond_4.addBd22 (H : FilterCond_4 σ f g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J / σ.u J ≤ g J / σ.u J + ε := by
  filter_upwards [H ε hε, lamBd2 σ] with J hJA pos
  rwa [div_add' _ _ _ pos.ne', div_le_div_iff_of_pos_right pos]
theorem FilterCond_4.limBd (H : FilterCond_4 σ f g) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a))
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 b)) : a ≤ b :=
  le_of_forall_pos_le_add fun ε hε => le_of_tendsto_of_tendsto hf (hg.add_const ε) (H.addBd22 hε)
theorem tendstoGt_20 (h₁ : FilterCond_4 σ f g) (h₂ : FilterCond_4 σ g h) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a))
    (hh : Tendsto (fun J => h J / σ.u J) σ.𝒰 (𝓝 b)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 (ultralimit σ.𝒰 fun J => g J / σ.u J)) := by
  refine tendstoTendstoGt σ.𝒰 (C := |a| + |b| + 2) ?_
  filter_upwards [h₁.addBd22 one_pos, h₂.addBd22 one_pos, hf.eventually (lt_mem_nhds (sub_one_lt a)),
    hh.eventually (gt_mem_nhds (lt_add_one b))] with J h₁ h₂ h₃ h₄
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]
theorem tendstoGt_13 (h₁ : FilterCond_4 σ f g) (h₂ : FilterCond_4 σ g f) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a) := by
  have hg := tendstoGt_20 h₁ h₂ hf hf
  rwa [le_antisymm (h₁.limBd hf hg) (h₂.limBd hg hf)]
theorem tendstoGtMul_2 (σ : UltrafilterFilterAtTopExpNonnegData) (a : ℝ) : Tendsto (fun J => a * σ.u J / σ.u J) σ.𝒰 (𝓝 a) :=
  tendsto_const_nhds.congr' ((lamBd2 σ).mono fun _ hJA => (mul_div_cancel_right₀ _ hJA.ne').symm)
theorem tendstoGtLog_9 (σ : UltrafilterFilterAtTopExpNonnegData) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (expAux_19 (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) := by
  refine tendstoGt_13 (fun ε hε => ?_) (fun ε hε => ?_) (tendstoGtMul_2 σ ϑ) <;>
  filter_upwards [lamBd2 σ, cLeMul σ (Real.log 2) hε] with J pos hJA <;>
  linarith [abs_le.1 (logBound_138 pos.le ϑ)]
end FilterCond_4
def SmSmH2 (σ : UltrafilterFilterAtTopExpNonnegData) (m : ℕ → ℕ) : Prop := ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J
section SmSmH2
variable {m m' : ℕ → ℕ}
theorem kGt (σ : UltrafilterFilterAtTopExpNonnegData) (k : ℕ) : SmSmH2 σ fun _ => k :=
  ⟨1, cLeMul σ _ one_pos⟩
theorem SmSmH2.add (h : SmSmH2 σ m) (h' : SmSmH2 σ m') : SmSmH2 σ fun J => m J + m' J := by
  obtain ⟨c, h⟩ := h
  obtain ⟨c', h'⟩ := h'
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [h, h'] with J h h'
  have : ((m J : ℝ) + m' J) ^ 3 ≤ 4 * ((m J : ℝ) ^ 3 + (m' J : ℝ) ^ 3) := by
    nlinarith [mul_nonneg (add_nonneg (Nat.cast_nonneg (α := ℝ) (m J)) (Nat.cast_nonneg (m' J)))
      (sq_nonneg ((m J : ℝ) - m' J))]
  push_cast
  linarith
theorem SmSmH2.mprA {κ : Type} (s : Finset κ) {m : κ → ℕ → ℕ} (h : ∀ i, SmSmH2 σ (m i)) :
    SmSmH2 σ fun J => ∑ i ∈ s, m i J := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using kGt σ 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih
theorem mulLePow_70 {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, ∀ m : ℕ, m * lamBinEnt m ≤ δ * (m : ℝ) ^ 3 + C := by
  have lim : Tendsto (fun m : ℕ => Real.log (2 * m) / m) atTop (𝓝 0) := by
    have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)).const_mul 2
    rw [mul_zero] at h
    refine h.congr fun m => ?_
    simp only [Function.comp, id]
    rw [mul_div_assoc', mul_div_mul_left _ _ two_ne_zero]
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((lim.eventually (gt_mem_nhds hδ)).and (eventually_gt_atTop 0))
  refine ⟨k * lamBinEnt k, fun m => ?_⟩
  rcases le_total k m with h | h
  · have pos : (0 : ℝ) < m := by exact_mod_cast (hk m h).2
    have := mul_le_mul_of_nonneg_left ((div_lt_iff₀ pos).1 (hk m h).1).le (mul_pos pos pos).le
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (valNonneg22 k)
    rw [lamBinEnt]
    nlinarith
  · have : (m : ℝ) * lamBinEnt m ≤ k * lamBinEnt k :=
      mul_le_mul (by exact_mod_cast h) (monotone4 h) (valNonneg22 m) (Nat.cast_nonneg k)
    have : 0 ≤ δ * (m : ℝ) ^ 3 := by positivity
    linarith
theorem SmSmH2.filterCondGtZero (h : SmSmH2 σ m) : FilterCond_4 σ (fun J => m J * lamBinEnt (m J)) fun _ => 0 := by
  obtain ⟨c, h⟩ := h
  refine .aAux (K := |c| + 1) (by positivity) fun ε hε => ?_
  obtain ⟨C, hC⟩ := mulLePow_70 hε
  filter_upwards [h, lamBd2 σ, cLeMul σ C hε] with J hJA pos hMulEqMulLeMulOfNonnegRight
  have := mul_le_mul_of_nonneg_left (hJA.trans (mul_le_mul_of_nonneg_right (le_abs_self c) pos.le)) hε.le
  linarith [hC (m J)]
theorem SmSmH2.logBd25 (h : SmSmH2 σ m) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), lamBinEnt (m J) ≤ ε * σ.u J := by
  filter_upwards [h.filterCondGtZero ε hε] with J hJA
  refine le_trans ?_ (hJA.trans_eq (zero_add _))
  rcases (m J).eq_zero_or_pos with e | pos
  · simp [e, lamBinEnt]
  · exact le_mul_of_one_le_left (valNonneg22 _) (by exact_mod_cast pos)
theorem SmSmH2.expBd9 (h : SmSmH2 σ m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ≤ Real.exp (ε * σ.u J) := by
  filter_upwards [h.logBd25 hε, lamBd2 σ] with J hJA pos
  rcases (m J).eq_zero_or_pos with e | hm
  · rw [e, Nat.cast_zero]
    positivity
  · have hm : (1 : ℝ) ≤ m J := by exact_mod_cast hm
    rw [← Real.log_le_iff_le_exp (by linarith)]
    refine le_trans ((Real.log_le_log (y := 2 * m J) (by linarith) (by linarith)).trans ?_) hJA
    exact le_mul_of_one_le_left (Real.log_nonneg (by linarith)) hm
end SmSmH2
def FilterExpCond_4 (σ : UltrafilterFilterAtTopExpNonnegData) (a : ℝ) (c : ℕ → ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), |(c J : ℝ)| ≤ Real.exp ((a + ε) * σ.u J)
def FilterExpCond (σ : UltrafilterFilterAtTopExpNonnegData) (a : ℝ) {ι κ : ℕ → Type} (g : ∀ J, Matrix (κ J) (ι J) ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLog2 (g J) (Real.exp ((a + ε) * σ.u J))
section FilterExpCond
variable {ι ι' κ κ' μ : ℕ → Type} {a b : ℝ} {c c' : ℕ → ℚ} {g g' : ∀ J, Matrix (κ J) (ι J) ℚ}
theorem cLeExp (σ : UltrafilterFilterAtTopExpNonnegData) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), C ≤ Real.exp (ε * σ.u J) :=
  (cLeMul σ C hε).mono fun J hJA => by linarith [Real.add_one_le_exp (ε * σ.u J)]
theorem expEq_92 (a b ε u : ℝ) :
    Real.exp ((a + ε / 2) * u) * Real.exp ((b + ε / 2) * u) = Real.exp ((a + b + ε) * u) := by
  rw [← Real.exp_add]
  ring_nf
theorem xGt (σ : UltrafilterFilterAtTopExpNonnegData) (x : ℚ) : FilterExpCond_4 σ 0 fun _ => x := fun ε hε => by
  simpa using cLeExp σ _ hε
theorem FilterExpCond_4.mul (h : FilterExpCond_4 σ a c) (h' : FilterExpCond_4 σ b c') : FilterExpCond_4 σ (a + b) fun J => c J * c' J := fun ε hε => by
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with J h h'
  rw [Rat.cast_mul, abs_mul, ← expEq_92]
  gcongr
theorem filterUpwardsLog_2 (pos : ∀ J, 0 < c J) (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), Real.log (c J) ≤ a * σ.u J + Real.log 2) :
    FilterExpCond_4 σ a c := fun ε hε => by
  filter_upwards [h, cLeMul σ (Real.log 2) hε] with J h hJA
  have : (0 : ℝ) < c J := by exact_mod_cast pos J
  rw [abs_of_pos this, ← Real.log_le_iff_le_exp this]
  linarith
theorem expGt_9 (σ : UltrafilterFilterAtTopExpNonnegData) (ϑ : ℝ) : FilterExpCond_4 σ ϑ fun J => expAux_19 (σ.u J) ϑ :=
  filterUpwardsLog_2 (fun _ => expPos_2 _ _) <| (lamBd2 σ).mono fun J hJA => by
    linarith [(abs_le.1 (logBound_138 hJA.le ϑ)).2]
theorem expGt_7 (σ : UltrafilterFilterAtTopExpNonnegData) (ϑ : ℝ) : FilterExpCond_4 σ (-ϑ) fun J => (expAux_19 (σ.u J) ϑ)⁻¹ :=
  filterUpwardsLog_2 (fun _ => inv_pos.2 (expPos_2 _ _)) <| (lamBd2 σ).mono fun J hJA => by
    rw [Rat.cast_inv, Real.log_inv]
    linarith [(abs_le.1 (logBound_138 hJA.le ϑ)).1]
theorem FilterExpCond.mono (h : FilterExpCond σ a g) (le : a ≤ b) : FilterExpCond σ b g := fun ε hε => by
  filter_upwards [h ε hε, lamBd2 σ] with J h pos k i
  exact (h k i).trans (by gcongr)
theorem filterUpwardsLamBound (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLog2 (g J) (Real.exp (a * σ.u J))) : FilterExpCond σ a g :=
  fun ε hε => by
    filter_upwards [h, lamBd2 σ] with J h pos k i
    exact (h k i).trans (by gcongr; linarith)
theorem filterUpwardsZeroAdd {C : ℝ} (h : ∀ J k i, |(g J k i : ℝ)| ≤ C) : FilterExpCond σ 0 g := fun ε hε => by
  filter_upwards [cLeExp σ C hε] with J hJA k i
  rw [zero_add]
  exact (h J k i).trans hJA
theorem matrixGt_19 : FilterExpCond σ a fun J => (0 : Matrix (κ J) (ι J) ℚ) :=
  fun _ _ => .of_forall fun _ _ _ => by simp [Real.exp_nonneg]
theorem selGt_2 (f : ∀ J, κ J → ι J) : FilterExpCond σ 0 fun J => selA ℚ (f J) :=
  filterUpwardsZeroAdd (C := 1) fun J k i => by unfold selA; split_ifs <;> simp
theorem pGt {ρ ρ' : Type} [Finite ρ] [Finite ρ'] (p : Matrix ρ' ρ ℚ) : FilterExpCond σ 0 fun _ => p := by
  obtain ⟨C, hC⟩ := Finite.bddAbove_range fun q : ρ' × ρ => |(p q.1 q.2 : ℝ)|
  exact filterUpwardsZeroAdd fun _ k i => hC ⟨(k, i), rfl⟩
theorem FilterExpCond.transposeGt (h : FilterExpCond σ a g) : FilterExpCond σ a fun J => (g J).transpose :=
  fun ε hε => (h ε hε).mono fun _ hJA k i => hJA i k
theorem FilterExpCond.smul (hc : FilterExpCond_4 σ a c) (h : FilterExpCond σ b g) : FilterExpCond σ (a + b) fun J => c J • g J := fun ε hε => by
  filter_upwards [hc _ (half_pos hε), h _ (half_pos hε)] with J hc h k i
  rw [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul, ← expEq_92]
  exact mul_le_mul hc (h k i) (abs_nonneg _) (Real.exp_nonneg _)
theorem FilterExpCond.add (h : FilterExpCond σ a g) (h' : FilterExpCond σ a g') : FilterExpCond σ a fun J => g J + g' J := fun ε hε => by
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε), cLeExp σ 2 (half_pos hε)] with J h h' two k i
  have e := expEq_92 a 0 ε (σ.u J)
  rw [add_zero, zero_add] at e
  rw [Matrix.add_apply, Rat.cast_add, ← e]
  have := mul_le_mul_of_nonneg_left two (Real.exp_nonneg ((a + ε / 2) * σ.u J))
  linarith [abs_add_le (g J k i : ℝ) (g' J k i), h k i, h' k i]
theorem FilterExpCond.mul [∀ J, Fintype (κ J)] (cardGt2 : SmSmH2 σ fun J => Fintype.card (κ J)) {s : ∀ J, Matrix (μ J) (κ J) ℚ}
    (hs : FilterExpCond σ a s) (h : FilterExpCond σ b g) : FilterExpCond σ (a + b) fun J => s J * g J := fun ε hε => by
  have hε' := half_pos (half_pos hε)
  filter_upwards [hs _ hε', h _ hε', cardGt2.expBd9 (half_pos hε)] with J hs h hm k i
  have e := expEq_92 (a + b) 0 ε (σ.u J)
  rw [add_zero, zero_add] at e
  rw [Matrix.mul_apply, Rat.cast_sum, ← e, mul_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (Real.exp ((a + b + ε / 2) * σ.u J)) fun j _ => ?_).trans ?_
  · rw [Rat.cast_mul, abs_mul, ← expEq_92]
    exact mul_le_mul (hs k j) (h j i) (abs_nonneg _) (Real.exp_nonneg _)
  · rw [nsmul_eq_mul, Finset.card_univ]
    gcongr
theorem FilterExpCond.matrixGt_21 {g' : ∀ J, Matrix (κ J) (ι' J) ℚ} (h : FilterExpCond σ a g) (h' : FilterExpCond σ a g') :
    FilterExpCond σ a fun J => Matrix.fromCols (g J) (g' J) := fun ε hε => by
  filter_upwards [h ε hε, h' ε hε] with J h h' k i
  cases i
  exacts [h _ _, h' _ _]
theorem FilterExpCond.matGt2 {I : Type} [Finite I] {ι : I → ℕ → Type} {g : ∀ i J, Matrix (κ J) (ι i J) ℚ}
    (h : ∀ i, FilterExpCond σ a (g i)) : FilterExpCond σ a fun J => Matrix.of fun k (p : Σ i, ι i J) => g p.1 J k p.2 :=
  fun ε hε => (eventually_all.2 fun i => h i ε hε).mono fun _ hJA k p => hJA p.1 k p.2
end FilterExpCond
end WordFromColsTheory
end APF
end
end
/- P.M43336 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace WordFromColsTheory
open AGG SMS.Sub Matrix
structure smSMon (A : AGG) (σ : UltrafilterFilterAtTopExpNonnegData) where
  ι : ℕ → Type
  [fin : ∀ J, Fintype (ι J)]
  S : ∀ J, A.M.Sub (ι J)
  word : ∀ J, A.StepGen (S J)
  cardGt2 : SmSmH2 σ fun J => Fintype.card (ι J)
private abbrev fieldProjectionType43336 {T : Sort*} (_ : T) := T
instance fieldProjection43336Aux1Part0 : fieldProjectionType43336 @smSMon.fin := @smSMon.fin
variable {A : AGG} {σ : UltrafilterFilterAtTopExpNonnegData} {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ]
namespace smSMon
abbrev matrixSymplecticGroup (X : smSMon A σ) (ρ : Type) : Type := ∀ J, Matrix ρ (X.ι J) ℚ
theorem cardGt_14 (X Y : smSMon A σ) : SmSmH2 σ fun J => Fintype.card (X.ι J ⊕ Y.ι J) := by
  simpa only [Fintype.card_sum] using X.cardGt2.add Y.cardGt2
theorem cardGt_17 (X : κ → smSMon A σ) : SmSmH2 σ fun J => Fintype.card (Σ i, (X i).ι J) := by
  simpa only [Fintype.card_sigma] using SmSmH2.mprA Finset.univ fun i => (X i).cardGt2
abbrev top (A : AGG) (σ : UltrafilterFilterAtTopExpNonnegData) (ρ : Type) [Fintype ρ] : smSMon A σ :=
  ⟨fun _ => ρ, fun _ => ⊤, fun _ => sub24, kGt σ _⟩
abbrev xGtCols (X Y : smSMon A σ) : smSMon A σ :=
  ⟨fun J => X.ι J ⊕ Y.ι J, fun J => dirSp (X.S J) (Y.S J), fun J => smsSubmodules (X.word J) (Y.word J), cardGt_14 X Y⟩
abbrev matGt2 (X : κ → smSMon A σ) : smSMon A σ :=
  ⟨fun J => Σ i, (X i).ι J, fun J => ⨅ i, ((X i).S J).comap (selA ℚ (Sigma.mk i)),
    fun J => smsSub fun i => comapSmSub _ ((X i).word J), cardGt_17 X⟩
theorem matrixGtIff {X : κ → smSMon A σ} {J : ℕ} {x} :
    x ∈ ((matGt2 X).S J).1 ↔ ∀ i, (fun a => x ⟨i, a⟩) ∈ ((X i).S J).1 := by
  dsimp only
  rw [← Finset.inf_univ_eq_iInf]
  refine (infIff (M := A.M.toSMS)).trans (forall_congr' fun i => ?_)
  rw [imp_iff_right (Finset.mem_univ i)]
  exact comapSmIff2
end smSMon
def detNeZero2 {X : κ → smSMon A σ} (t : ∀ i, (X i).matrixSymplecticGroup ρ) : (smSMon.matGt2 X).matrixSymplecticGroup ρ := fun J => of fun j p => t p.1 J j p.2
omit [Fintype ρ] in
theorem arithmeticActionEq_91 {ι : κ → Type} [∀ i, Fintype (ι i)] (t : ∀ i, Matrix ρ (ι i) ℚ) (x : (Σ i, ι i) → A.M.W) :
    arAct A.M.W (of fun j (p : Σ i, ι i) => t p.1 j p.2) x = ∑ i, arAct A.M.W (t i) fun a => x ⟨i, a⟩ := by
  funext j
  simp only [arEqSum, Finset.sum_apply, Fintype.sum_sigma, of_apply]
omit [Fintype ρ] in
theorem arithmeticActionEq_127 {X : κ → smSMon A σ} (t : ∀ i, (X i).matrixSymplecticGroup ρ) (J : ℕ) (x : (Σ i, (X i).ι J) → A.M.W) :
    arAct A.M.W (detNeZero2 t J) x = ∑ i, arAct A.M.W (t i J) fun a => x ⟨i, a⟩ := arithmeticActionEq_91 (fun i => t i J) x
open Classical in
def matrixAux_241 (σ : UltrafilterFilterAtTopExpNonnegData) (ρ : Type) (φ : ℝ) (J : ℕ) : Matrix ρ ρ ℚ := expAux_19 (σ.u J) (-φ) • 1
open Classical in
omit [Fintype ρ] in
theorem matrixEq_384 (φ : ℝ) (J : ℕ) (k j : ρ) : matrixAux_241 σ ρ φ J k j = if k = j then expAux_19 (σ.u J) (-φ) else 0 := by
  simp [matrixAux_241, Matrix.one_apply]
theorem arithmeticActionEq_34 (φ : ℝ) (J : ℕ) (x : ρ → A.M.W) : arAct A.M.W (matrixAux_241 σ ρ φ J) x = expAux_19 (σ.u J) (-φ) • x := by
  classical
  rw [matrixAux_241, actE, arEqEval]
def MatrixFilterCond (a : ℝ) (X' : smSMon A σ) (t' : X'.matrixSymplecticGroup ρ) (X : smSMon A σ) (t : X.matrixSymplecticGroup ρ) : Prop :=
  ∃ g : ∀ J, Matrix (X.ι J) (X'.ι J) ℚ, FilterExpCond σ a g ∧ ∀ᶠ J in (σ.𝒰 : Filter ℕ), ∀ x ∈ (X'.S J).1,
    arAct A.M.W (g J) x ∈ (X.S J).1 ∧ arAct A.M.W (t' J) x = arAct A.M.W (t J) (arAct A.M.W (g J) x)
section Calculus
omit [Fintype ρ] [Fintype ρ']
variable {a b : ℝ} {X X' X'' Y : smSMon A σ} {t : X.matrixSymplecticGroup ρ} {t' : X'.matrixSymplecticGroup ρ} {t'' : X''.matrixSymplecticGroup ρ} {s : Y.matrixSymplecticGroup ρ}
theorem MatrixFilterCond.ofForall (f : ∀ J, X.ι J → X'.ι J) (h : ∀ J, ∀ x ∈ (X'.S J).1,
    x ∘ f J ∈ (X.S J).1 ∧ arAct A.M.W (t' J) x = arAct A.M.W (t J) (x ∘ f J)) : MatrixFilterCond 0 X' t' X t :=
  ⟨_, selGt_2 f, .of_forall fun J x hx => by simpa only [arAct7] using h J x hx⟩
theorem MatrixFilterCond.ofeqA {t t' : X.matrixSymplecticGroup ρ} (h : ∀ J, t' J = t J) : MatrixFilterCond 0 X t' X t :=
  .ofForall (fun _ => id) fun J _ hx => ⟨hx, by rw [h]; rfl⟩
theorem MatrixFilterCond.reflA (X : smSMon A σ) (t : X.matrixSymplecticGroup ρ) : MatrixFilterCond 0 X t X t := .ofeqA fun _ => rfl
theorem MatrixFilterCond.mono (h : MatrixFilterCond a X' t' X t) (le : a ≤ b) : MatrixFilterCond b X' t' X t :=
  h.imp fun _ hg => ⟨hg.1.mono le, hg.2⟩
theorem MatrixFilterCond.trans' (h' : MatrixFilterCond a X'' t'' X' t') (h : MatrixFilterCond b X' t' X t) : MatrixFilterCond (a + b) X'' t'' X t := by
  obtain ⟨g', n', h'⟩ := h'
  obtain ⟨g, n, h⟩ := h
  refine ⟨fun J => g J * g' J, add_comm b a ▸ n.mul X'.cardGt2 n', ?_⟩
  filter_upwards [h', h] with J h' h x hx
  obtain ⟨m', e'⟩ := h' x hx
  rw [arActE, e']
  exact h _ m'
theorem MatrixFilterCond.trans (h' : MatrixFilterCond a X'' t'' X' t') (h : MatrixFilterCond 0 X' t' X t) : MatrixFilterCond a X'' t'' X t :=
  (add_zero) a ▸ h'.trans' h
theorem MatrixFilterCond.aevalIff : MatrixFilterCond a X' (fun _ => 0) X t :=
  ⟨fun _ => 0, matrixGt_19, .of_forall fun J x _ => by simp⟩
theorem MatrixFilterCond.add {t₁ t₂ : X'.matrixSymplecticGroup ρ} (h₁ : MatrixFilterCond a X' t₁ X t) (h₂ : MatrixFilterCond a X' t₂ X t) :
    MatrixFilterCond a X' (fun J => t₁ J + t₂ J) X t := by
  obtain ⟨g₁, n₁, h₁⟩ := h₁
  obtain ⟨g₂, n₂, h₂⟩ := h₂
  refine ⟨_, n₁.add n₂, ?_⟩
  filter_upwards [h₁, h₂] with J h₁ h₂ x hx
  rw [arAct5, arAct5, map_add, (h₁ x hx).2, (h₂ x hx).2]
  exact ⟨add_mem (h₁ x hx).1 (h₂ x hx).1, rfl⟩
theorem MatrixFilterCond.mprA {I : Type} (s : Finset I) {t' : I → X'.matrixSymplecticGroup ρ} (h : ∀ i, MatrixFilterCond a X' (t' i) X t) :
    MatrixFilterCond a X' (fun J => ∑ i ∈ s, t' i J) X t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using MatrixFilterCond.aevalIff
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih
theorem MatrixFilterCond.squareAlt {t t' : X.matrixSymplecticGroup ρ} {c : ℕ → ℚ} (hc : FilterExpCond_4 σ a c) (h : ∀ J, t' J = c J • t J) :
    MatrixFilterCond a X t' X t := by
  refine ⟨_, add_zero a ▸ (selGt_2 fun _ => id).smul hc, .of_forall fun J x hx => ?_⟩
  rw [h, actE, actE, arAct7, map_smul]
  exact ⟨(X.S J).1.smul_mem _ hx, rfl⟩
theorem MatrixFilterCond.mul [Fintype ρ] (h : MatrixFilterCond a X' t' X t) (p : ℕ → Matrix ρ' ρ ℚ) :
    MatrixFilterCond a X' (fun J => p J * t' J) X fun J => p J * t J :=
  h.imp fun _ hg => ⟨hg.1, hg.2.mono fun J hJA x hx => ⟨(hJA x hx).1, by rw [arActE, arActE, (hJA x hx).2]⟩⟩
theorem MatrixFilterCond.smul (h : MatrixFilterCond a X' t' X t) (c : ℕ → ℚ) : MatrixFilterCond a X' (fun J => c J • t' J) X fun J => c J • t J :=
  h.imp fun _ hg => ⟨hg.1, hg.2.mono fun J hJA x hx => ⟨(hJA x hx).1, by rw [actE, actE, (hJA x hx).2]⟩⟩
theorem MatrixFilterCond.xGtCols (h' : MatrixFilterCond a X' t' X t) (h'' : MatrixFilterCond a X'' t'' X t) :
    MatrixFilterCond a (X'.xGtCols X'') (fun J => fromCols (t' J) (t'' J)) X t := by
  obtain ⟨g', n', h'⟩ := h'
  obtain ⟨g'', n'', h''⟩ := h''
  refine ⟨_, n'.matrixGt_21 n'', ?_⟩
  filter_upwards [h', h''] with J h' h'' x hx
  obtain ⟨hx', hx''⟩ := dirIffInl.1 hx
  rw [arAct6, arAct6, map_add, (h' _ hx').2, (h'' _ hx'').2]
  exact ⟨add_mem (h' _ hx').1 (h'' _ hx'').1, rfl⟩
theorem MatrixFilterCond.matGt2 {X' : κ → smSMon A σ} {t' : ∀ i, (X' i).matrixSymplecticGroup ρ} (h : ∀ i, MatrixFilterCond a (X' i) (t' i) X t) :
    MatrixFilterCond a (smSMon.matGt2 X') (detNeZero2 t') X t := by
  choose g n h using h
  refine ⟨_, FilterExpCond.matGt2 n, ?_⟩
  filter_upwards [eventually_all.2 h] with J h x hx
  rw [arithmeticActionEq_127, arithmeticActionEq_91 fun i => g i J, map_sum]
  exact ⟨sum_mem fun i _ => (h i _ (smSMon.matrixGtIff.1 hx i)).1,
    Finset.sum_congr rfl fun i _ => (h i _ (smSMon.matrixGtIff.1 hx i)).2⟩
theorem MatrixFilterCond.fromColsGt (X Y : smSMon A σ) (t : X.matrixSymplecticGroup ρ) (s : Y.matrixSymplecticGroup ρ) :
    MatrixFilterCond 0 X t (X.xGtCols Y) fun J => fromCols (t J) (s J) := by
  classical
  refine ⟨_, (selGt_2 fun J => (Sum.inl : X.ι J → X.ι J ⊕ Y.ι J)).transposeGt, .of_forall fun J x hx => ?_⟩
  have e : arAct A.M.W (selA ℚ (Sum.inl : X.ι J → X.ι J ⊕ Y.ι J))ᵀ x = Sum.elim x 0 := by
    ext (i | i) <;> simp [arEqSum, selA]
  rw [e, arAct6]
  exact ⟨⟨hx, (Y.S J).1.zero_mem⟩, ((congrArg _ (map_zero _)).trans (add_zero _)).symm⟩
theorem MatrixFilterCond.fromColsGt_2 (X Y : smSMon A σ) (t : X.matrixSymplecticGroup ρ) (s : Y.matrixSymplecticGroup ρ) :
    MatrixFilterCond 0 Y s (X.xGtCols Y) fun J => fromCols (t J) (s J) := by
  classical
  refine ⟨_, (selGt_2 fun J => (Sum.inr : Y.ι J → X.ι J ⊕ Y.ι J)).transposeGt, .of_forall fun J x hx => ?_⟩
  have e : arAct A.M.W (selA ℚ (Sum.inr : Y.ι J → X.ι J ⊕ Y.ι J))ᵀ x = Sum.elim (0 : X.ι J → A.M.W) x := by
    ext (i | i) <;> simp [arEqSum, selA]
  rw [e, arAct6]
  exact ⟨⟨(X.S J).1.zero_mem, hx⟩, ((congrArg (· + _) (map_zero _)).trans (zero_add _)).symm⟩
theorem MatrixFilterCond.mvPId12 (X : κ → smSMon A σ) (t : ∀ i, (X i).matrixSymplecticGroup ρ) (i : κ) : MatrixFilterCond 0 (X i) (t i) (smSMon.matGt2 X) (detNeZero2 t) := by
  classical
  refine ⟨_, (selGt_2 fun J => Sigma.mk (β := fun i => (X i).ι J) i).transposeGt, .of_forall fun J x hx => ?_⟩
  have e : ∀ i', (fun a => arAct A.M.W (selA ℚ (Sigma.mk (β := fun i => (X i).ι J) i))ᵀ x ⟨i', a⟩) =
      Pi.single (M := fun i => (X i).ι J → A.M.W) i x i' := fun i' => by
    funext a
    by_cases h : i' = i
    · subst h
      simp [arEqSum, selA]
    · simp [arEqSum, selA, h]
  rw [arithmeticActionEq_127, smSMon.matrixGtIff]
  simp only [e]
  refine ⟨fun i' => ?_, ?_⟩
  · by_cases h : i' = i
    · subst h
      rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h]
      exact zero_mem _
  · rw [Finset.sum_eq_single i (fun i' _ h => by rw [Pi.single_eq_of_ne h, map_zero]) (by simp), Pi.single_eq_same]
end Calculus
end WordFromColsTheory
end APF
end
end
/- P.M38995 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace CSys
variable {T : CSys} {A B n : T.Sub Unit}
theorem relDistinct_21 (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) : T.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(T.fin A hA).1, (T.fin B hB).2⟩) (T.relBd2 A _ B)
theorem aEqB_25 (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) (h : A ≤ B)
    (hvAux : T.toLatSys.logIdx B ≤ T.toLatSys.logIdx A) : A = B := by
  have le : (⟨A, hA⟩ : T.L Unit) ≤ ⟨B, hB⟩ := h
  exact congrArg Subtype.val (le.eq_or_lt.resolve_right fun lt => (T.strictGtInt Unit lt).not_ge hvAux)
theorem aLeB3 (hfin : T.rel A B ≠ ∞) (h : ∀ ε > 0, (T.rel A B).toReal ≤ ε) : A ≤ B := by
  refine T.strict ((ENNReal.toReal_eq_zero_iff _).1 ?_ |>.resolve_right hfin)
  exact le_antisymm (le_of_forall_pos_le_add fun ε hε => by simpa using h ε hε) ENNReal.toReal_nonneg
theorem relEq_78 (hn : n ∈ T.L Unit) {ε : ℝ} (hε : 0 ≤ ε) : (T.rel (T.scale (-ε) n) n).toReal = ε := by
  have hC := T.L_le_C _ hn
  have le : n ≤ T.scale (-ε) n := (sId hC).ge.trans (subNonnegLe (by linarith) hC)
  have := comapNeEqInt (hSTendstoMem (-ε) hn) hn
  rw [comapNe, T.rel_eq_zero_of_le le, intE6 _ hn] at this
  simpa using this
theorem aLeN (hn : n ∈ T.L Unit) (h : ∀ ε > 0, A ≤ T.scale (-ε) n) : A ≤ n := by
  have key : ∀ ε > 0, T.rel A n ≤ T.rel (T.scale (-ε) n) n := fun ε hε =>
    (T.relBd2 A _ n).trans (by rw [T.rel_eq_zero_of_le (h ε hε), zero_add])
  have fin := fun ε => relDistinct_21 (hSTendstoMem (-ε) hn) hn
  exact aLeB3 (ne_top_of_le_ne_top (fin 1) (key 1 one_pos)) fun ε hε =>
    (ENNReal.toReal_mono (fin ε) (key ε hε)).trans (relEq_78 hn hε.le).le
theorem BddDegA.rkEqSm {φ : ℝ} (h : T.BddDegA n φ) (hn : n ∈ T.C Unit) (t : ℝ) : T.BddDegA (T.scale t n) (φ + |t|) := by
  have ho := fun s => T.scaleC s _ (lubMem (T := T))
  constructor
  · refine (subNonnegLe (show t + φ ≤ _ by linarith [le_abs_self t]) lubMem).trans ?_
    rw [singleEqMul _ _ lubMem]
    exact (monotoneA t (ho _) hn).2 h.1
  · refine le_trans ?_ (subNonnegLe (show _ ≤ t + -φ by linarith [neg_abs_le t]) lubMem)
    rw [singleEqMul _ _ lubMem]
    exact (monotoneA t hn (ho _)).2 h.2
end CSys
namespace GeoPlace
variable {𝔏 : Type} [CRL 𝔏] (v : GeoPlace 𝔏) {y : L2F 𝔏} {R φ δ : ℝ}
theorem grpOverBound_3 (hy : y.LowS R) {n : v.T.Sub Unit} (hn : n ∈ v.T.L Unit)
    (h : ∀ β, v.T.scale (-β) (v.realize (y.step β)) ≤ n) : (v.realizeFiltration y).pt.1 ≤ n := by
  refine CSys.aLeB3 (CSys.relDistinct_21 (v.realizeFiltration y).pt.2 hn) fun δ hδ => ?_
  have le : (v.realizeFiltration (y.discretize δ 0 hδ)).pt.1 ≤ n := by
    refine (v.isLUB_realizeFilt _ (hy.rangeInlBound_2 hδ)).2 ?_
    rintro _ ⟨β, rfl⟩
    exact ((CSys.monotoneA _ (v.pure _).1 (v.pure _).1).2 (v.realize.mono (L2F.stepBoundAux_7 y hδ β))).trans (h β)
  have h₁ : v.T.rel (v.realizeFiltration y).pt.1 n ≤ v.T.rel (v.realizeFiltration y).pt.1 (v.realizeFiltration (y.discretize δ 0 hδ)).pt.1 :=
    (v.T.relBd2 _ _ n).trans (by rw [v.T.rel_eq_zero_of_le le, add_zero])
  have h₂ := v.lipschitzWith5.dist_le_mul y (y.discretize δ 0 hδ)
  have h₃ := L2F.distLeMul (θ := 0) hδ y
  rw [v.totalRank_eq_one, Real.sqrt_one, mul_one] at h₃
  rw [NNReal.coe_one, one_mul] at h₂
  exact (ENNReal.toReal_mono (CSys.relDistinct_21 (v.realizeFiltration y).pt.2 (v.realizeFiltration _).pt.2) h₁).trans
    ((CSys.relLeDist2 _ _).trans (h₂.trans h₃))
theorem distSubSelf (y y' : L2F 𝔏) {n} (h0 : v.intE n = 0) :
    |v.b y n - v.b y' n| ≤ 2 * dist y y' * dist n L2Pt.o := by
  have h := (v.intgIdL y y').2.2.2.2 n L2Pt.o h0 v.intEqZero
  rw [v.valEqZero16, v.valEqZero16, sub_self, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (L2F.distBound_103 v.totalRank_eq_one y y') dist_nonneg)
theorem distH0 (y : L2F 𝔏) {n n'} (h0 : v.intE n = 0) (h0Aux : v.intE n' = 0) :
    |v.b y n - v.b y n'| ≤ 2 * radius y * dist n n' := by
  have zero : ∀ n, v.b 0 n = 0 := fun n => by simpa using v.natAbsEqMul 0 0 0 n
  have h := (v.intgIdL y 0).2.2.2.2 n n' h0 h0Aux
  rw [zero, zero, sub_zero, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (L2F.distBound_103 v.totalRank_eq_one y 0) dist_nonneg)
theorem grpOverEqZero_3 (n : v.T.toLatSys.X) : v.T.limTop2 (v.realize ⊥) n.pt.1 = 0 := by
  rw [v.subEqBot, CSys.subEqZero2 n.pt.2]
theorem grpOverEqZero_4 {n : v.T.toLatSys.X} (h0 : v.intE n = 0) : v.T.limTop2 (v.realize ⊤) n.pt.1 = 0 := by
  have := CSys.card6 (ι := Unit) n.pt.2
  rw [CSys.nId] at this
  have htop : v.realize ⊤ = v.T.o :=
    CSys.ClCmp.subE2 (T := v.T) (𝔏 := 𝔏) ⟨v.totalRank_eq_one, v.realize, v.pure, v.rank_realize⟩
  rw [htop, this]
  exact mul_eq_zero_of_right _ h0
theorem grpOverClosed {n : v.T.toLatSys.X} (hb : v.T.BddDegA n.pt.1 φ) {S S' : 𝔏} (h : S ≤ S') :
    |v.T.limTop2 (v.realize S') n.pt.1 - v.T.limTop2 (v.realize S) n.pt.1| ≤ φ * (val S' - val S) := by
  rw [← v.rank_realize, ← v.rank_realize]
  exact CSys.subLeMul_2 (v.pure S) (v.pure S') (v.realize.mono h) n.pt.2 hb
theorem iocGrpOver (hy : y.LowS R) (hδ : 0 < δ) (hφ : 0 ≤ φ) {n : v.T.toLatSys.X} (h0 : v.intE n = 0)
    (hb : v.T.BddDegA n.pt.1 φ) {C : ℤ → 𝔏} (low : ∀ i : ℤ, y.step ((i + 1 : ℤ) * δ) ≤ C i)
    (high : ∀ i : ℤ, C i ≤ y.step (i * δ)) {K : ℕ} (hK : R + δ ≤ K * δ) :
    |v.b y n - δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.limTop2 (v.realize (C i)) n.pt.1| ≤
      δ * (2 * dist n L2Pt.o + φ) := by
  have h₁ := v.distSubSelf y (y.discretize δ 0 hδ) h0
  have h₂ := L2F.distLeMul (θ := 0) hδ y
  rw [v.totalRank_eq_one, Real.sqrt_one, mul_one] at h₂
  rw [v.grpOver2 _ (hy.rangeInlBound_2 hδ) n h0, hy.inlBoundEqIoc hδ (fun S => v.T.limTop2 (v.realize S) n.pt.1)
    (v.grpOverEqZero_3 n) (v.grpOverEqZero_4 h0) hK] at h₁
  have h₃ : |∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.limTop2 (v.realize (y.step (i * δ))) n.pt.1 -
      ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, v.T.limTop2 (v.realize (C i)) n.pt.1| ≤ φ := by
    have rangeEqSub := iocEqAdd (fun i => val (y.step (i * δ))) (-K) (2 * K)
    rw [show -(K : ℤ) + (2 * K : ℕ) = K by push_cast; ring] at rangeEqSub
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, φ * (val (y.step (i * δ)) - val (y.step ((i + 1 : ℤ) * δ))) :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ =>
            (v.grpOverClosed hb (high i)).trans <|
              mul_le_mul_of_nonneg_left (sub_le_sub_left (RLat.strictMonotoneLe (low i)) _) hφ
      _ ≤ φ := by
          rw [← Finset.mul_sum, rangeEqSub]
          refine mul_le_of_le_one_right hφ ?_
          linarith [CRL.leTopNonnegLe (y.step ((-K + 1 : ℤ) * δ)), CRL.padicNonneg (y.step ((K + 1 : ℤ) * δ)),
            v.totalRank_eq_one]
  have h₄ := mul_le_mul_of_nonneg_left h₃ hδ.le
  rw [← abs_of_pos hδ, ← abs_mul, abs_of_pos hδ, mul_sub] at h₄
  have h₅ := mul_le_mul_of_nonneg_right h₂ (dist_nonneg (x := n) (y := L2Pt.o))
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₄).trans ?_)
  linarith
end GeoPlace
end APF
end
end
/- P.M46329 -/
section
open Set
open scoped NNReal
noncomputable section
namespace APF.GeoPlace.InfSupAssocOfLeSupMemTheory
open CSys CSys.ClCmp
variable {𝔏 : Type} [CRL 𝔏] (v : GeoPlace 𝔏) {z z' : L2F 𝔏}
theorem mvPNeIsHom (S : 𝔏) : v.realize S ∈ v.T.C Unit := (v.pure S).1
theorem subMonoLe (S : 𝔏) : v.realize S ≤ v.T.o := nId v.T.o ▸ (v.pure S).2.1
theorem realizeFiltration_mem (z : L2F 𝔏) : (v.realizeFiltration z).pt.1 ∈ v.T.C Unit := v.T.L_le_C _ (v.realizeFiltration z).pt.2
theorem grpOverBound_10 (hz : (range z.step).Finite) (c : ℝ) : v.realize (z.step c) ≤ v.T.scale c (v.realizeFiltration z).pt.1 := by
  have le := (monotoneA c (v.T.scaleC _ _ (mvPNeIsHom v _)) (realizeFiltration_mem v z)).2 ((v.isLUB_realizeFilt z hz).1 (mem_range_self c))
  rwa [← CSys.singleEqMul _ _ (mvPNeIsHom v _), add_neg_cancel, sId (mvPNeIsHom v _)] at le
theorem grpOverBound_3 (hz : (range z.step).Finite) (c M₀ : ℝ) :
    ∃ M ≥ M₀, (v.realizeFiltration z).pt.1 ≤ v.T.scale (-M) (v.realize (z.step c)) ⊔ v.T.scale (-c) v.T.o := by
  have hs := L2F.stepA2 hz
  obtain ⟨R, -, -, top⟩ := hs.filterLePow
  refine ⟨max M₀ R, le_max_left _ _, (v.isLUB_realizeFilt z hz).2 (forall_mem_range.2 fun β => ?_)⟩
  rcases le_total β c with h₁ | h₁
  · exact (((monotoneA _ (mvPNeIsHom v _) CSys.lubMem).2 (subMonoLe v _)).trans
      (subNonnegLe (neg_le_neg h₁) CSys.lubMem)).trans le_sup_right
  rcases le_total β R with h₂ | h₂
  · exact (((monotoneA _ (mvPNeIsHom v _) (mvPNeIsHom v _)).2 (v.realize.monotone (hs.anti h₁))).trans
      (subNonnegLe (neg_le_neg (h₂.trans (le_max_right _ _))) (mvPNeIsHom v _))).trans le_sup_left
  · rw [top β h₂, v.subEqBot, subEqBot4]
    exact bot_le
theorem grpOverBound_11 (hz : (range z.step).Finite) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    v.T.o ⊓ v.T.scale c (v.realizeFiltration z).pt.1 ≤ v.T.subA φ (v.realize (z.step (c - φ))) := by
  obtain ⟨M, hM, le⟩ := grpOverBound_3 v hz (c - φ) c
  set S := v.realize (z.step (c - φ))
  have hS : S ∈ v.T.C Unit := mvPNeIsHom v _
  have ho : v.T.o ∈ v.T.C Unit := CSys.lubMem
  have exMatFull := (monotoneA c (realizeFiltration_mem v z) ((v.T.C Unit).sup_mem (v.T.scaleC _ _ hS) (v.T.scaleC _ _ ho))).2 le
  rw [supMemHSEq _ (v.T.scaleC _ _ hS) (v.T.scaleC _ _ ho), ← CSys.singleEqMul _ _ hS, ← CSys.singleEqMul _ _ ho,
    show c + -M = -(M - c) by ring, show c + -(c - φ) = φ by ring] at exMatFull
  have pure := pureNonnegEq (v.pure (z.step (c - φ))) (sub_nonneg.2 hM)
  rw [neg_zero, sId ho, sId hS] at pure
  refine (inf_le_inf_left _ exMatFull).trans_eq ?_
  rw [← inf_sup_assoc_of_le _ (v.T.scale_le φ hφ _ ho), inf_comm, pure, subA, nId]
theorem relLeDist_4 (hz : (range z.step).Finite) (hz' : (range z'.step).Finite) (c : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    (v.T.rel (v.realize (z.step c)) (v.T.subA φ (v.realize (z'.step (c - φ))))).toReal ≤ dist (v.realizeFiltration z) (v.realizeFiltration z') := by
  refine le_trans (ENNReal.toReal_mono (v.T.toLatSys.relNe (v.realizeFiltration z).pt (v.realizeFiltration z').pt) ?_) (relLeDist2 _ _)
  calc v.T.rel (v.realize (z.step c)) (v.T.subA φ (v.realize (z'.step (c - φ))))
      ≤ v.T.rel (v.realize (z.step c)) (v.realize (z.step c) ⊓ v.T.scale c (v.realizeFiltration z').pt.1) :=
        v.T.relBd _ ((inf_le_inf_right _ (subMonoLe v _)).trans (grpOverBound_11 v hz' c hφ))
    _ = v.T.rel (v.realize (z.step c)) (v.T.scale c (v.realizeFiltration z').pt.1) := v.T.rel_inf _ _
    _ ≤ v.T.rel (v.T.scale c (v.realizeFiltration z).pt.1) (v.T.scale c (v.realizeFiltration z').pt.1) := v.T.relBd3 (grpOverBound_10 v hz c) _
    _ = v.T.rel (v.realizeFiltration z).pt.1 (v.realizeFiltration z').pt.1 := relEqReal c (realizeFiltration_mem v z) (realizeFiltration_mem v z')
end APF.GeoPlace.InfSupAssocOfLeSupMemTheory
end
end
/- P.M06565 -/
section
open scoped BigOperators ENNReal
noncomputable section
namespace APF
namespace FromSum
open AGG SMS.Sub Matrix
variable {A : AGG} (d : ArakDeg A) {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
  {S₀ : A.M.Sub ι} {S' : A.M.Sub ι'} {t : Matrix Unit ι ℚ} {U U' : A.M.Sub Unit}
theorem matEqRel [DecidableEq ι] (ℓ : Nat.Primes) (X X' : A.M.Sub ι) :
    A.localReal ℓ (fromCols (1 : Matrix ι ι ℤ) 1) (dirSp X X') =
      (A.pl ℓ).T.rel (A.realize ℓ (X ⊔ X')) (A.realize ℓ X ⊔ A.realize ℓ X') := by
  have cast : matZ ℚ (fromCols (1 : Matrix ι ι ℤ) (1 : Matrix ι ι ℤ)) = fromCols 1 1 := by
    ext k (i | i) <;> simp [Matrix.one_apply]
  rw [localReal, cast, A.realize_directSum, directSumSubmsId, directSumSubmsId, SMS.Sub.matEqS, SMS.Sub.matEqS, SMS.Sub.matEqS,
    SMS.Sub.matEqS]
theorem fromColsBound_3 [DecidableEq ι] [DecidableEq κ] (ℓ : Nat.Primes) (s : Matrix κ ι ℤ) {X X' : A.M.Sub ι}
    (h : ratIm s (X ⊓ X') = ratIm s X ⊓ ratIm s X') :
    A.localReal ℓ s X + A.localReal ℓ s X' + A.localReal ℓ (fromCols (1 : Matrix κ κ ℤ) 1) (dirSp (ratIm s X) (ratIm s X')) ≤
      A.localReal ℓ s (X ⊔ X') + A.localReal ℓ s (X ⊓ X') + A.localReal ℓ (fromCols (1 : Matrix ι ι ℤ) 1) (dirSp X X') := by
  set T := (A.pl ℓ).T.toMSys
  have cNePow := T.rel5 (A.map_realize_le ℓ s X) (A.map_realize_le ℓ s X')
  have meet : T.rel (A.realize ℓ (ratIm s X) ⊓ A.realize ℓ (ratIm s X')) ((A.realize ℓ X).map s ⊓ (A.realize ℓ X').map s) ≤
      A.localReal ℓ s (X ⊓ X') := by
    rw [← comapMatEq, ← h, localReal, comapMatEq ℓ X X']
    exact T.relBd _ (leInfInfLeLeftLe _ _ _)
  have join : T.rel (A.realize ℓ (ratIm s X ⊔ ratIm s X')) (A.realize ℓ (ratIm s X) ⊔ A.realize ℓ (ratIm s X')) +
      T.rel (A.realize ℓ (ratIm s X) ⊔ A.realize ℓ (ratIm s X')) ((A.realize ℓ X).map s ⊔ (A.realize ℓ X').map s) ≤
      A.localReal ℓ s (X ⊔ X') + T.rel (A.realize ℓ (X ⊔ X')) (A.realize ℓ X ⊔ A.realize ℓ X') := by
    rw [← T.rel_add (sup_le_sup (A.map_realize_le ℓ s X) (A.map_realize_le ℓ s X'))
      (sup_le ((A.realize ℓ).mono le_sup_left) ((A.realize ℓ).mono le_sup_right)), ← SMS.Sub.subSubmodules, ← SMS.Sub.subSubmodules]
    exact (T.relBd2 _ ((A.realize ℓ (X ⊔ X')).map s) _).trans (add_le_add_right (T.relBd5 _ _ _) _)
  rw [matEqRel, matEqRel, show A.localReal ℓ s X + A.localReal ℓ s X' = _ from cNePow, add_right_comm,
    (add_right_comm) (A.localReal _ _ _)]
  exact add_le_add ((add_comm _ _).trans_le join) meet
include d in
theorem primesBound_2 [DecidableEq ι] [DecidableEq κ] (s : Matrix κ ι ℤ) {X X' : A.M.Sub ι} (hX : A.StepGen X)
    (hX' : A.StepGen X') (h : ratIm s (X ⊓ X') = ratIm s X ⊓ ratIm s X') :
    A.globalDefect s X + A.globalDefect s X' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.locJoinDefect ℓ (ratIm s X) (ratIm s X') ≤
      A.globalDefect s (X ⊔ X') + A.globalDefect s (X ⊓ X') + ∑' ℓ : Nat.Primes, Real.log ℓ * A.locJoinDefect ℓ X X' := by
  have sum : A.globalReal s X + A.globalReal s X' + A.globalReal (fromCols (1 : Matrix κ κ ℤ) 1) (dirSp (ratIm s X) (ratIm s X')) ≤
      A.globalReal s (X ⊔ X') + A.globalReal s (X ⊓ X') + A.globalReal (fromCols (1 : Matrix ι ι ℤ) 1) (dirSp X X') := by
    simp only [globalReal, ← tsum_add, ← mul_add]
    exact tsum_le_tsum fun ℓ => mul_le_mul_right (fromColsBound_3 ℓ s h) _
  have f₁ := d.summable s X hX
  have f₂ := d.summable s X' hX'
  have f₃ := d.summable (fromCols (1 : Matrix κ κ ℤ) 1) _
    (smsSubmodules (sub16 (matZ ℚ s) hX) (sub16 (matZ ℚ s) hX'))
  have f₄ := d.summable s _ (smsSup hX hX')
  have f₅ := d.summable s _ (smsInf hX hX')
  have f₆ := d.summable (fromCols (1 : Matrix ι ι ℤ) 1) _ (smsSubmodules hX hX')
  have := ENNReal.toReal_mono (by finiteness) sum
  rw [ENNReal.toReal_add (by finiteness) f₃, ENNReal.toReal_add f₁ f₂, ENNReal.toReal_add (by finiteness) f₆,
    ENNReal.toReal_add f₄ f₅, ← primesReal f₁, ← primesReal f₂, ← primesReal f₃, ← primesReal f₄, ← primesReal f₅, ← primesReal f₆] at this
  simpa only [mat86, globalDefect] using this
theorem isUnitNeEq (t : Matrix κ ι ℚ) (X : A.M.Sub ι) : ratIm (mat195 t) X = X.map t := by
  rw [ratIm, matEqMat, smulSmulEq (IsUnit.mk0 _ (by exact_mod_cast (valPos34 t).ne'))]
theorem degEq_11 (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (U : A.M.Sub Unit) :
    d.suppGtLog S₀ t U + d.deg U = d.deg (S₀ ⊓ U.comap t) - d.deg (S₀ ⊓ SMS.Sub.comap t ⊥) +
      A.globalDefect (mat195 t) (S₀ ⊓ U.comap t) - FMS.rank U * Real.log (denMat t) := by
  have hkerAux : restrictedKernel (mat195 t) (S₀ ⊓ U.comap t) = S₀ ⊓ SMS.Sub.comap t ⊥ := by
    rw [restrictedKernel, matEqMat, comapSm6 (IsUnit.mk0 _ (by exact_mod_cast (valPos34 t).ne')), inf_assoc,
      ← SMS.Sub.comapSmId3, inf_bot_eq]
  rw [ArakDeg.suppGtLog, ArakDeg.ratDefect, ArakDeg.intDefect, hkerAux, isUnitNeEq, comapEqU ht]
  ring
theorem degBoundAux_3 (h₀ : A.StepGen S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.StepGen U) (hU' : A.StepGen U') :
    (d.suppGtLog S₀ t U + d.deg U) + (d.suppGtLog S₀ t U' + d.deg U') + ∑' ℓ : Nat.Primes, Real.log ℓ * A.locJoinDefect ℓ U U' -
      4 * Fintype.card ι ≤ (d.suppGtLog S₀ t (U ⊔ U') + d.deg (U ⊔ U')) + (d.suppGtLog S₀ t (U ⊓ U') + d.deg (U ⊓ U')) := by
  classical
  have meet : S₀ ⊓ (U ⊓ U').comap t = (S₀ ⊓ U.comap t) ⊓ (S₀ ⊓ U'.comap t) := by
    rw [SMS.Sub.comapSmId3, inf_inf_distrib_left]
  have join : S₀ ⊓ (U ⊔ U').comap t = (S₀ ⊓ U.comap t) ⊔ (S₀ ⊓ U'.comap t) := by
    have hle : (S₀ ⊓ U.comap t) ⊔ (S₀ ⊓ U'.comap t) ≤ S₀ := sup_le inf_le_left inf_le_left
    have hK : SMS.Sub.comap t ⊥ ⊓ S₀ ≤ (S₀ ⊓ U.comap t) ⊔ (S₀ ⊓ U'.comap t) :=
      le_sup_of_le_left (le_inf inf_le_right (inf_le_of_left_le (monotoneSetoid t bot_le)))
    conv_lhs => rw [← comapEqU ht U, ← comapEqU ht U', ← SMS.Sub.subSubmodules, SMS.Sub.algEqI, inf_comm,
      sup_inf_assoc_of_le _ hle, sup_eq_left.2 hK]
  have cNePow := primesBound_2 d (mat195 t) (comapSubm10 (t := t) h₀ hU) (comapSubm10 (t := t) h₀ hU')
    (by rw [← meet, isUnitNeEq, isUnitNeEq, isUnitNeEq, comapEqU ht, comapEqU ht, comapEqU ht])
  have sup := d.degBd (comapSubm10 (t := t) h₀ hU) (comapSubm10 (t := t) h₀ hU')
  have logAbs := congrArg (· * Real.log (denMat t)) (FMS.rankinf U U')
  rw [isUnitNeEq, isUnitNeEq, comapEqU ht, comapEqU ht] at cNePow
  simp only [degEq_11 d ht, meet, join]
  linarith
end FromSum
end APF
end
end
/- P.M22145 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace ArakDeg
open AGG
variable {A : AGG} (d : ArakDeg A) {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  {S : A.M.Sub ι} {S' : A.M.Sub ι'}
theorem triA (hS : A.StepGen S) (hS' : A.StepGen S') {t₁ : Matrix κ ι ℚ} {t₂ : Matrix κ' ι' ℚ} (t₃ : Matrix κ ι' ℚ)
    (h₁ : (S.map t₁ : A.M.Sub κ) = ⊤) (h₂ : (S'.map t₂ : A.M.Sub κ') = ⊤) :
    d.ratDefect S t₁ + d.ratDefect S' t₂ - lamBinEnt (Fintype.card ι + Fintype.card ι') ≤
      d.ratDefect (dirSp S S') (Matrix.fromBlocks t₁ t₃ 0 t₂) :=
  FromSum.triA d hS hS' t₃ h₁ h₂
variable {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ} {U U' : A.M.Sub Unit}
theorem suppGtLog_bot (h₀ : A.StepGen S₀) : d.suppGtLog S₀ t ⊥ = 0 :=
  d.valEqZero62 (FromSum.smsSub6 h₀ t) (le_bot_iff.1 (SMS.Sub.comapSmIff3.2 inf_le_right))
theorem topEq_25 : d.suppGtLog S₀ t ⊤ = d.ratDefect S₀ t := by
  rw [suppGtLog, SMS.Sub.subEqTop2, inf_top_eq]
theorem degBoundAux_3 (h₀ : A.StepGen S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) (hU : A.StepGen U) (hU' : A.StepGen U') :
    (d.suppGtLog S₀ t U + d.deg U) + (d.suppGtLog S₀ t U' + d.deg U') + ∑' ℓ : Nat.Primes, Real.log ℓ * A.locJoinDefect ℓ U U' -
      4 * Fintype.card ι ≤ (d.suppGtLog S₀ t (U ⊔ U') + d.deg (U ⊔ U')) + (d.suppGtLog S₀ t (U ⊓ U') + d.deg (U ⊓ U')) :=
  FromSum.degBoundAux_3 d h₀ ht hU hU'
theorem oneLeLog4 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : A.M.F) (R : ℕ) (x : ℚ), A.IsFinGenerated z → BinFm.IntStep z R → 1 ≤ |x| →
    d.ratDefect (sub37 z R) (mat110 x R) ≤ z.mom1 * Real.log |(x : ℝ)| + C * R ^ 2 * Real.log (2 * R) :=
  ⟨160, by norm_num, fun _ _ _ hfin hz hx => FromSum.oneLeLog4 d hfin hz hx⟩
end ArakDeg
end APF
end
end
/- P.M52287 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace WordFromColsTheory
open AGG SMS.Sub Matrix
variable {A : AGG} {σ : UltrafilterFilterAtTopExpNonnegData} {ρ ρ' : Type} [Fintype ρ] [Fintype ρ'] (d : ArakDeg A)
  {a : ℝ} {X X' : smSMon A σ} {t : X.matrixSymplecticGroup ρ} {t' : X'.matrixSymplecticGroup ρ}
def intE (X : smSMon A σ) (t : X.matrixSymplecticGroup ρ) (J : ℕ) : ℝ := d.ratDefect (X.S J) (t J)
def PowModel (X : smSMon A σ) (t : X.matrixSymplecticGroup ρ) : Prop :=
  ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((X.S J).map (t J) : A.M.Sub ρ) = ⊤
theorem MatrixFilterCond.smMem2 (h : MatrixFilterCond a X' t' X t) (full : PowModel X' t') : PowModel X t := by
  obtain ⟨g, -, h⟩ := h
  filter_upwards [h, full] with J h full
  refine top_le_iff.1 (full ▸ ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, (h x hx).1, (h x hx).2.symm⟩
theorem subEqCard (A : AGG) (ρ : Type) [Fintype ρ] : FMS.rank (⊤ : A.M.Sub ρ) = Fintype.card ρ := by
  rw [FMS.rankmass, A.mass, mul_one]
theorem MatrixFilterCond.integralEqGt_2 (h : MatrixFilterCond a X' t' X t) (full : PowModel X' t') :
    FilterCond_4 σ (intE d X' t') fun J => intE d X t J + Fintype.card ρ * a * σ.u J := by
  have algebraicNumbersIffAdjoin := h.smMem2 full
  obtain ⟨g, n, h⟩ := h
  refine .aAux (K := Fintype.card ρ + 3) (by positivity) fun ε hε => ?_
  filter_upwards [h, full, algebraicNumbersIffAdjoin, n ε hε, (X.cardGt2.add X'.cardGt2).logBd25 hε] with J h full algebraicNumbersIffAdjoin n lamBinEnt
  have := d.optionLeftEqZero (X.word J) (X'.word J) (Real.exp_pos _) n (t := t J) (t' := t' J)
    (comapSmIff3.2 fun x hx => (h x hx).1)
    (fun x hx => by rw [SMS.Sub.sysActIff, SMS.Sub.subIff3, arAct8, arActE, (h x hx).2, sub_self])
    (full.trans algebraicNumbersIffAdjoin.symm)
  rw [algebraicNumbersIffAdjoin, subEqCard, Real.log_exp] at this
  unfold intE
  linarith
theorem MatrixFilterCond.limBd (h : MatrixFilterCond a X' t' X t) (full : PowModel X' t') {x' x : ℝ}
    (h' : Tendsto (fun J => intE d X' t' J / σ.u J) σ.𝒰 (𝓝 x'))
    (h'' : Tendsto (fun J => intE d X t J / σ.u J) σ.𝒰 (𝓝 x)) : x' ≤ x + Fintype.card ρ * a :=
  (h.integralEqGt_2 d full).limBd h' (by simpa only [add_div] using h''.add (tendstoGtMul_2 σ _))
theorem MatrixFilterCond.integralEq_7 (h : MatrixFilterCond 0 X' t' X t) (full : PowModel X' t') : FilterCond_4 σ (intE d X' t') (intE d X t) := by
  simpa only [mul_zero, zero_mul, add_zero] using h.integralEqGt_2 d full
theorem integralEqGt {s : X'.matrixSymplecticGroup ρ'} (w : X'.matrixSymplecticGroup ρ) (full : PowModel X t) (algebraicNumbersIffAdjoin : PowModel X' s) :
    FilterCond_4 σ (fun J => intE d X t J + intE d X' s J) (intE d (X.xGtCols X') fun J => fromBlocks (t J) (w J) 0 (s J)) := by
  intro ε hε
  filter_upwards [full, algebraicNumbersIffAdjoin, (X.cardGt2.add X'.cardGt2).logBd25 hε] with J full algebraicNumbersIffAdjoin lamBinEnt
  have := d.triA (X.word J) (X'.word J) (w J) full algebraicNumbersIffAdjoin
  unfold intE
  linarith
theorem submodSystemSubEq {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : ι ≃ ι') {S : A.M.Sub ι} {S' : A.M.Sub ι'}
    (hS : A.StepGen S) {t : Matrix ρ ι ℚ} {t' : Matrix ρ ι' ℚ} (hm : ∀ x, x ∈ S'.1 ↔ x ∘ e ∈ S.1)
    (ht : ∀ k i, t' k (e i) = t k i) : d.ratDefect S' t' = d.ratDefect S t := by
  have key : ∀ z : ι → A.M.W, arAct A.M.W (reindexMat ℚ e) z = fun k => z (e.symm k) :=
    arAct10 e.symm _ (fun k => by simp [reindexMat]) fun k i h => by simp [reindexMat, ← Equiv.eq_symm_apply, h]
  have h₁ : S' = reindexSp e S := aEqB fun x => (hm x).trans
    ⟨fun h => ⟨_, h, by simp [key]⟩, by rintro ⟨z, hz, rfl⟩; simpa [key, Function.comp_def] using hz⟩
  have h₂ : t' = t.submatrix (Equiv.refl ρ).symm e.symm := by
    ext k i
    simp [← ht]
  rw [h₁, h₂, d.submatId6 e (Equiv.refl ρ) hS]
theorem fullTop (φ : ℝ) : PowModel (smSMon.top A σ ρ) (matrixAux_241 σ ρ φ) := .of_forall fun J => by
  classical
  rw [matrixAux_241, smulSmulEq (expPos_2 _ _).ne'.isUnit, SMS.Sub.matEqS]
theorem tendstoGtIntegralEq_2 (φ : ℝ) :
    Tendsto (fun J => intE d (smSMon.top A σ ρ) (matrixAux_241 σ ρ φ) J / σ.u J) σ.𝒰 (𝓝 (Fintype.card ρ * -φ)) := by
  classical
  refine ((tendstoGtLog_9 σ (-φ)).const_mul _).congr fun J => ?_
  have pos := expPos_2 (σ.u J) (-φ)
  rw [intE, matrixAux_241, d.add31 sub24 _ pos.ne', d.matEqZero11 sub24, SMS.Sub.matEqS, subEqCard, zero_add,
    ← Rat.cast_abs, abs_of_pos pos, mul_div_assoc]
omit [Fintype ρ] in
theorem MatrixFilterCond.belowMax (t : X.matrixSymplecticGroup ρ) (ϑ sumSubtypeAddSumSubtype : ℝ) :
    MatrixFilterCond (sumSubtypeAddSumSubtype - ϑ) X (fun J => expAux_19 (σ.u J) sumSubtypeAddSumSubtype • t J) X fun J => expAux_19 (σ.u J) ϑ • t J :=
  .squareAlt ((expGt_9 σ sumSubtypeAddSumSubtype).mul (expGt_7 σ ϑ)) fun J => by
    rw [smul_smul, inv_mul_cancel_right₀ (expPos_2 _ _).ne']
theorem topMatrix_2 (φ φ' : ℝ) : MatrixFilterCond (φ - φ') (smSMon.top A σ ρ) (matrixAux_241 σ ρ φ') (smSMon.top A σ ρ) (matrixAux_241 σ ρ φ) := by
  classical
  exact (MatrixFilterCond.belowMax (X := smSMon.top A σ ρ) (fun _ => 1) (-φ) (-φ')).mono (by linarith)
theorem FilterExpCond.topMatrix {c : ℝ} (h : FilterExpCond σ c t) : MatrixFilterCond 0 X t (smSMon.top A σ ρ) (matrixAux_241 σ ρ (-c)) := by
  refine ⟨_, (h.smul (expGt_7 σ (- -c))).mono (by linarith), .of_forall fun J x _ => ⟨xMemSub _, ?_⟩⟩
  rw [arithmeticActionEq_34, actE, smul_smul, mul_inv_cancel₀ (expPos_2 _ _).ne', one_smul]
theorem tendstoGtIntegralEq_3 {φ φ' : ℝ} (h : MatrixFilterCond 0 (smSMon.top A σ ρ) (matrixAux_241 σ ρ φ) X t)
    (h' : MatrixFilterCond 0 X t (smSMon.top A σ ρ) (matrixAux_241 σ ρ φ')) :
    Tendsto (fun J => intE d X t J / σ.u J) σ.𝒰 (𝓝 (ultralimit σ.𝒰 fun J => intE d X t J / σ.u J)) :=
  tendstoGt_20 (h.integralEq_7 d (fullTop φ)) (h'.integralEq_7 d (h.smMem2 (fullTop φ)))
    (tendstoGtIntegralEq_2 d φ) (tendstoGtIntegralEq_2 d φ')
end WordFromColsTheory
end APF
end
end
/- P.M74341 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace WordFromColsTheory
open AGG SMS.Sub Matrix
variable {A : AGG} {σ : UltrafilterFilterAtTopExpNonnegData} {ρ ρ' κ κ' : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] [Fintype κ'] {a : ℝ}
section monotoneL
variable {X X' : smSMon A σ} {t : X.matrixSymplecticGroup Unit} {t' : X'.matrixSymplecticGroup Unit}
def single2 (v : ρ → ℤ) (t : X.matrixSymplecticGroup Unit) : X.matrixSymplecticGroup ρ := fun J => of fun j i => v j * t J () i
omit [Fintype ρ] in
theorem singleEqEqMul (v : ρ → ℤ) (t : X.matrixSymplecticGroup Unit) : single2 v t = fun J => (of fun j (_ : Unit) => (v j : ℚ)) * t J := by
  ext J j i
  simp [single2, Matrix.mul_apply]
omit [Fintype ρ] in
theorem MatrixFilterCond.single2 (h : MatrixFilterCond a X' t' X t) (v : ρ → ℤ) : MatrixFilterCond a X' (single2 v t') X (single2 v t) := by
  simpa only [singleEqEqMul] using h.mul fun _ => of fun j (_ : Unit) => (v j : ℚ)
theorem FilterExpCond.single2 (h : FilterExpCond σ a t) (v : ρ → ℤ) : FilterExpCond σ a (single2 v t) := by
  simpa only [singleEqEqMul, zero_add] using (pGt (of fun j (_ : Unit) => (v j : ℚ))).mul (kGt σ _) h
theorem topSingleEq (v : ρ → ℤ) (φ : ℝ) :
    MatrixFilterCond 0 (smSMon.top A σ Unit) (single2 (X := smSMon.top A σ Unit) v (matrixAux_241 σ Unit φ)) (smSMon.top A σ ρ) (matrixAux_241 σ ρ φ) := by
  refine ⟨_, pGt (of fun j (_ : Unit) => (v j : ℚ)), .of_forall fun J x _ => ⟨xMemSub _, ?_⟩⟩
  rw [singleEqEqMul, arActE, arithmeticActionEq_34, arithmeticActionEq_34, map_smul]
theorem topMatrix_5 [DecidableEq ρ] {φ : ℝ} {s : X.matrixSymplecticGroup ρ} (h : ∀ j, MatrixFilterCond a (smSMon.top A σ Unit)
    (single2 (X := smSMon.top A σ Unit) (fun k => (1 : Matrix ρ ρ ℤ) k j) (matrixAux_241 σ Unit φ)) X s) :
    MatrixFilterCond a (smSMon.top A σ ρ) (matrixAux_241 σ ρ φ) X s := by
  let col (j : ρ) := single2 (X := smSMon.top A σ Unit) (fun k => (1 : Matrix ρ ρ ℤ) k j) (matrixAux_241 σ Unit φ)
  have one : ∀ j, MatrixFilterCond 0 (smSMon.top A σ ρ) (fun J => col j J * selA ℚ fun _ : Unit => j) (smSMon.top A σ Unit) (col j) :=
    fun j => .ofForall (fun _ _ => j) fun J x _ => ⟨xMemSub _, by rw [arActE, arAct7]⟩
  have sum := MatrixFilterCond.mprA Finset.univ fun j => (one j).trans' (h j)
  rw [zero_add] at sum
  convert sum using 2 with J
  ext k i
  simp [col, single2, matrixAux_241, selA, Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, eq_comm]
end monotoneL
variable {X : κ → smSMon A σ} {X' : κ' → smSMon A σ} {t : ∀ i, (X i).matrixSymplecticGroup Unit} {t' : ∀ i, (X' i).matrixSymplecticGroup Unit}
def evalEqZero_3 (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).matrixSymplecticGroup Unit) : (smSMon.matGt2 X).matrixSymplecticGroup ρ := detNeZero2 fun i => single2 (v · i) (t i)
abbrev matrixGtTop (ρ : Type) [Fintype ρ] (X : κ → smSMon A σ) : smSMon A σ := (smSMon.matGt2 X).xGtCols (smSMon.top A σ ρ)
def subA (φ : ℝ) (v : Matrix ρ κ ℤ) (t : ∀ i, (X i).matrixSymplecticGroup Unit) : (matrixGtTop ρ X).matrixSymplecticGroup ρ :=
  fun J => fromCols (evalEqZero_3 v t J) (matrixAux_241 σ ρ φ J)
theorem inlIff_6 {J : ℕ} {x} :
    x ∈ ((matrixGtTop ρ X).S J).1 ↔ ∀ i, (fun b => x (.inl ⟨i, b⟩)) ∈ ((X i).S J).1 :=
  (and_iff_left (xMemSub _)).trans smSMon.matrixGtIff
theorem matrixGt_43 (φ : ℝ) (v : Matrix ρ κ ℤ) : MatrixFilterCond 0 (smSMon.matGt2 X) (evalEqZero_3 v t) (matrixGtTop ρ X) (subA φ v t) :=
  .fromColsGt _ (smSMon.top A σ ρ) _ _
theorem topMatrix_4 (φ : ℝ) (v : Matrix ρ κ ℤ) : MatrixFilterCond 0 (smSMon.top A σ ρ) (matrixAux_241 σ ρ φ) (matrixGtTop ρ X) (subA φ v t) :=
  .fromColsGt_2 _ (smSMon.top A σ ρ) _ _
theorem singleEq_46 (φ : ℝ) (v : Matrix ρ κ ℤ) (i : κ) :
    MatrixFilterCond 0 (X i) (single2 (v · i) (t i)) (matrixGtTop ρ X) (subA φ v t) :=
  (MatrixFilterCond.mvPId12 X (fun i => single2 (v · i) (t i)) i).trans (matrixGt_43 φ v)
theorem fullAux_3 (φ : ℝ) (v : Matrix ρ κ ℤ) : PowModel (matrixGtTop ρ X) (subA φ v t) := (topMatrix_4 φ v).smMem2 (fullTop φ)
theorem matGt10 {φ : ℝ} {v : Matrix ρ κ ℤ} {Y : smSMon A σ} {s : Y.matrixSymplecticGroup ρ}
    (h : ∀ i, MatrixFilterCond a (X i) (single2 (v · i) (t i)) Y s) (h' : MatrixFilterCond a (smSMon.top A σ ρ) (matrixAux_241 σ ρ φ) Y s) :
    MatrixFilterCond a (matrixGtTop ρ X) (subA φ v t) Y s :=
  (MatrixFilterCond.matGt2 h).xGtCols h'
theorem topMatrix_3 {φ c : ℝ} (v : Matrix ρ κ ℤ) (h : ∀ i, FilterExpCond σ c (t i)) (hc : -c ≤ φ) :
    MatrixFilterCond 0 (matrixGtTop ρ X) (subA φ v t) (smSMon.top A σ ρ) (matrixAux_241 σ ρ (-c)) :=
  matGt10 (fun i => ((h i).single2 _).topMatrix) ((topMatrix_2 _ _).mono (by linarith))
theorem matrixGtTopMatrix {φ φ' : ℝ} (v : Matrix ρ κ ℤ) (q : Matrix κ κ' ℤ)
    (h : ∀ i i', q i i' ≠ 0 → MatrixFilterCond a (X' i') (t' i') (X i) (t i)) (hφ : φ - φ' ≤ a) :
    MatrixFilterCond a (matrixGtTop ρ X') (subA φ' (v * q) t') (matrixGtTop ρ X) (subA φ v t) := by
  refine matGt10 (fun i' => ?_) (((topMatrix_2 φ φ').mono hφ).trans (topMatrix_4 φ v))
  have term : ∀ i, MatrixFilterCond a (X' i') (fun J => (q i i' : ℚ) • single2 (v · i) (t' i') J) (matrixGtTop ρ X) (subA φ v t) := by
    intro i
    by_cases hq : q i i' = 0
    · simpa only [hq, Int.cast_zero, zero_smul] using MatrixFilterCond.aevalIff
    · have := (MatrixFilterCond.squareAlt (xGt σ (q i i')) fun _ => rfl).trans' ((h i i' hq).single2 (v · i))
      rw [zero_add] at this
      exact this.trans (singleEq_46 φ v i)
  convert MatrixFilterCond.mprA Finset.univ term using 2 with J
  ext j k
  simp [single2, Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul, mul_left_comm, mul_assoc]
theorem fromColsGtInl [DecidableEq ρ] {X : κ ⊕ ρ → smSMon A σ} {t : ∀ i, (X i).matrixSymplecticGroup Unit} {φ φ' : ℝ} (hφ : φ ≤ φ')
    (v : Matrix ρ κ ℤ) (h : ∀ j, MatrixFilterCond 0 (X (.inr j)) (t (.inr j)) (smSMon.top A σ Unit) (matrixAux_241 σ Unit φ))
    (h' : ∀ j, MatrixFilterCond 0 (smSMon.top A σ Unit) (matrixAux_241 σ Unit φ) (X (.inr j)) (t (.inr j))) :
    MatrixFilterCond 0 (matrixGtTop ρ X) (subA φ' (fromCols v 1) t) (matrixGtTop ρ fun i => X (.inl i)) (subA φ v fun i => t (.inl i)) ∧
    MatrixFilterCond 0 (matrixGtTop ρ fun i => X (.inl i)) (subA φ v fun i => t (.inl i)) (matrixGtTop ρ X) (subA φ' (fromCols v 1) t) := by
  refine ⟨matGt10 ?_ (((topMatrix_2 φ φ').mono (by linarith)).trans (topMatrix_4 φ v)),
    matGt10 (fun i => singleEq_46 φ' (fromCols v 1) (.inl i))
      (topMatrix_5 fun j => ((h' j).single2 _).trans (singleEq_46 φ' (fromCols v 1) (.inr j)))⟩
  rintro (i | j)
  · exact singleEq_46 (X := fun i => X (.inl i)) (t := fun i => t (.inl i)) φ v i
  · exact (((h j).single2 _).trans (topSingleEq _ φ)).trans (topMatrix_4 φ v)
theorem filterCondIntegralEq (d : ArakDeg A) [DecidableEq ρ] (φ : ℝ) {p p' : Matrix ρ ρ ℤ} (hp : p * p' = 1)
    (det : p.det = 1) (v : Matrix ρ κ ℤ) :
    FilterCond_4 σ (intE d (matrixGtTop ρ X) (subA φ (p * v) t)) (intE d (matrixGtTop ρ X) (subA φ v t)) := by
  have le : MatrixFilterCond 0 (matrixGtTop ρ X) (subA φ (p * v) t) (matrixGtTop ρ X) fun J => matZ ℚ p * subA φ v t J := by
    refine matGt10 (fun i => .trans (.ofeqA fun J => ?_) ((singleEq_46 φ v i).mul fun _ => matZ ℚ p))
      (.trans ⟨_, pGt (matZ ℚ p'), .of_forall fun J x _ => ⟨xMemSub _, ?_⟩⟩
        ((topMatrix_4 φ v).mul fun _ => matZ ℚ p))
    · ext j k
      simp [single2, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    · have : matZ ℚ p * matZ ℚ p' = 1 := by
        rw [matZ, matZ, ← Matrix.map_mul_intCast, hp, Matrix.map_one _ Int.cast_zero Int.cast_one]
      rw [arActE, arithmeticActionEq_34, arithmeticActionEq_34, map_smul, arAct4, this, arEqEval]
  have isUnitSubring : (matZ ℚ p).det = 1 := by rw [← Int.cast_det, det, Int.cast_one]
  refine (le.integralEq_7 d (fullAux_3 φ _)).trans fun ε hε => ?_
  filter_upwards [fullAux_3 (t := t) φ v, cLeMul σ 0 hε] with J full hJA
  rw [intE, d.mulEqLog ((matrixGtTop ρ X).word J) full (isUnitSubring ▸ one_ne_zero), isUnitSubring]
  simpa [intE] using hJA
theorem integralEqEq_16 (d : ArakDeg A) {X : κ ⊕ κ' → smSMon A σ} (t : ∀ i, (X i).matrixSymplecticGroup Unit) (φ : ℝ)
    (v : Matrix ρ κ ℤ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (J : ℕ) :
    intE d (matrixGtTop (ρ ⊕ ρ') X) (subA φ (fromBlocks v w 0 v') t) J =
      intE d ((matrixGtTop ρ fun i => X (.inl i)).xGtCols (matrixGtTop ρ' fun i => X (.inr i))) (fun J =>
        fromBlocks (subA φ v (fun i => t (.inl i)) J) (fromCols (evalEqZero_3 w (fun i => t (.inr i)) J) 0) 0
          (subA φ v' (fun i => t (.inr i)) J)) J := by
  classical
  refine submodSystemSubEq d ((Equiv.sumSumSumComm _ _ _ _).trans
    ((Equiv.sumSigmaDistrib fun i => (X i).ι J).symm.sumCongr (Equiv.refl _))) (smSMon.word _ J) (fun x => ?_) ?_
  · refine inlIff_6.trans (Sum.forall.trans (dirIffInl.trans ?_).symm)
    exact and_congr (inlIff_6 (X := fun i => X (.inl i))) (inlIff_6 (X := fun i => X (.inr i)))
  · rintro (k | k) ((⟨i, b⟩ | j) | (⟨i, b⟩ | j)) <;>
      simp [subA, evalEqZero_3, detNeZero2, single2, matrixEq_384]
end WordFromColsTheory
end APF
end
end
/- P.M12190 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
theorem valuePos_42 (u ϑ : ℝ) : 0 < expAux_19 u ϑ := WordFromColsTheory.expPos_2 u ϑ
theorem logBound_154 {u : ℝ} (hu : 0 ≤ u) (ϑ : ℝ) : |Real.log (expAux_19 u ϑ) - ϑ * u| ≤ Real.log 2 :=
  WordFromColsTheory.logBound_138 hu ϑ
structure SubMatrixWordWordData (A : AGG) (σ : UltrafilterFilterAtTopExpNonnegData) where
  m : ℕ → ℕ
  S : ∀ J, A.M.Sub (Fin (m J))
  t : ∀ J, Matrix Unit (Fin (m J)) ℚ
  word : ∀ J, A.StepGen (S J)
  rank : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J
  norm : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLog2 (t J) (Real.exp (c * σ.u J))
namespace SubMatrixWordWordData
open AGG WordFromColsTheory
variable {A : AGG} {σ : UltrafilterFilterAtTopExpNonnegData}
def Le (l' l : SubMatrixWordWordData A σ) : Prop := ∃ g : ∀ J, Matrix (Fin (l.m J)) (Fin (l'.m J)) ℚ,
  (∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLog2 (g J) (Real.exp (ε * σ.u J))) ∧
  ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((l'.S J).map (g J) : A.M.Sub _) ≤ l.S J ∧
    l'.S J ≤ SMS.Sub.comap (l'.t J - l.t J * g J) ⊥
private theorem cardGt2 (l : SubMatrixWordWordData A σ) : WordFromColsTheory.SmSmH2 σ fun J => Fintype.card (Fin (l.m J)) := by
  simpa only [Fintype.card_fin, WordFromColsTheory.SmSmH2] using l.rank
private abbrev eval2 (l : SubMatrixWordWordData A σ) : smSMon A σ := ⟨fun J => Fin (l.m J), l.S, l.word, l.cardGt2⟩
private theorem aevalEqIff_2 {l' l : SubMatrixWordWordData A σ} : Le l' l ↔ MatrixFilterCond 0 l'.eval2 l'.t l.eval2 l.t := by
  refine exists_congr fun g => and_congr (by simp only [FilterExpCond, zero_add]) (eventually_congr (.of_forall fun J => ?_))
  rw [SMS.Sub.comapSmIff]
  simp only [SMS.Sub.xMem4, SMS.Sub.sysActIff, SMS.Sub.subIff3, arAct8, arActE, sub_eq_zero]
  exact ⟨fun h x hx => ⟨h.1 x hx, h.2 x hx⟩, fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩⟩
private theorem existsNormImp (l : SubMatrixWordWordData A σ) : ∃ c, FilterExpCond σ c l.t := l.norm.imp fun _ => filterUpwardsLamBound
theorem Le.reflA (l : SubMatrixWordWordData A σ) : Le l l := aevalEqIff_2.2 (.reflA _ _)
theorem Le.trans {l₁ l₂ l₃ : SubMatrixWordWordData A σ} (h : Le l₁ l₂) (h' : Le l₂ l₃) : Le l₁ l₃ :=
  aevalEqIff_2.2 ((aevalEqIff_2.1 h).trans (aevalEqIff_2.1 h'))
instance : Preorder (SubMatrixWordWordData A σ) where
  le := Le
  le_refl := Le.reflA
  le_trans _ _ _ := Le.trans
theorem existsFilterSubmatrix {ι : ℕ → Type} [∀ J, Fintype (ι J)] {t : ∀ J, Matrix Unit (ι J) ℚ}
    (h : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLog2 (t J) (Real.exp (c * σ.u J))) :
    ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
      StepLog2 ((t J).submatrix id (Fintype.equivFin (ι J)).symm) (Real.exp (c * σ.u J)) :=
  h.imp fun _ hc => hc.mono fun _ hJA k _ => hJA k _
def srMap {ι : ℕ → Type} [∀ J, Fintype (ι J)] (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (word : ∀ J, A.StepGen (S J))
    (rank : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card (ι J) : ℝ) ^ 3 ≤ c * σ.u J)
    (norm : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLog2 (t J) (Real.exp (c * σ.u J))) : SubMatrixWordWordData A σ :=
  ⟨fun J => Fintype.card (ι J), fun J => reindexSp (Fintype.equivFin (ι J)) (S J),
    fun J => (t J).submatrix id (Fintype.equivFin (ι J)).symm, fun J => sub16 _ (word J), rank, existsFilterSubmatrix norm⟩
theorem filterLeMul2 (σ : UltrafilterFilterAtTopExpNonnegData) :
    ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card Unit : ℝ) ^ 3 ≤ c * σ.u J := kGt σ _
theorem existsFilterMatrix (σ : UltrafilterFilterAtTopExpNonnegData) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    StepLog2 (1 : Matrix Unit Unit ℚ) (Real.exp (c * σ.u J)) := ⟨0, .of_forall fun _ _ _ => by simp⟩
def midFldGt (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.StepGen (S J)) : SubMatrixWordWordData A σ :=
  srMap (ι := fun _ => Unit) S (fun _ => 1) h (filterLeMul2 σ) (existsFilterMatrix σ)
def o : SubMatrixWordWordData A σ := midFldGt (fun _ => ⊤) fun _ => sub24
theorem existsFilterExp (ϑ : ℝ) (l : SubMatrixWordWordData A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    StepLog2 (expAux_19 (σ.u J) ϑ • l.t J) (Real.exp (c * σ.u J)) :=
  let ⟨_, h⟩ := l.existsNormImp
  ⟨_, h.smul (expGt_9 σ ϑ) 1 one_pos⟩
def mvPPoly2 (ϑ : ℝ) (l : SubMatrixWordWordData A σ) : SubMatrixWordWordData A σ :=
  ⟨l.m, l.S, fun J => expAux_19 (σ.u J) ϑ • l.t J, l.word, l.rank, existsFilterExp ϑ l⟩
def valStrictBd (g : ℕ → renamingGroup MAI) (l : SubMatrixWordWordData A σ) : SubMatrixWordWordData A σ :=
  ⟨l.m, fun J => (A.act.hom (g J)).app _ (l.S J), l.t, fun J => actApp _ (l.word J), l.rank, l.norm⟩
def WordCond (l : SubMatrixWordWordData A σ) : Prop := ∃ φ, mvPPoly2 (-φ) o ≤ l
private theorem aevalEqTop_2 (φ : ℝ) :
    MatrixFilterCond 0 (mvPPoly2 (-φ) (o : SubMatrixWordWordData A σ)).eval2 (mvPPoly2 (-φ) o).t (smSMon.top A σ Unit) (matrixAux_241 σ Unit φ) :=
  .ofForall (fun _ => Fintype.equivFin Unit) fun J x _ => ⟨SMS.Sub.xMemSub _, by
    rw [arithmeticActionEq_34]
    exact (actE _ _ x).trans (congrArg _ ((arAct18 _ _ _ x).trans (arEqEval _)))⟩
private theorem topAevalEq (φ : ℝ) :
    MatrixFilterCond 0 (smSMon.top A σ Unit) (matrixAux_241 σ Unit φ) (mvPPoly2 (-φ) (o : SubMatrixWordWordData A σ)).eval2 (mvPPoly2 (-φ) o).t :=
  .ofForall (fun _ => (Fintype.equivFin Unit).symm) fun J x _ =>
    ⟨⟨x, SMS.Sub.xMemSub _, arAct10 (R := ℚ) (Fintype.equivFin Unit).symm _
      (fun k => ite_eq_left (Equiv.apply_symm_apply _ k)) (fun _ _ h => (h rfl).elim) x⟩, by
      rw [arithmeticActionEq_34]
      refine ((actE _ _ _).trans (congrArg _ ((arAct18 _ _ _ _).trans ?_))).symm
      exact arEqEval (R := ℚ) x⟩
section Family
variable {ρ κ : Type} [Fintype ρ] [Fintype κ]
open Classical in
def sub87 (ρ : Type) [Fintype ρ] (l : κ → SubMatrixWordWordData A σ) (J : ℕ) : A.M.Sub ((Σ i, Fin ((l i).m J)) ⊕ ρ) :=
  dirSp (⨅ i, ((l i).S J).comap fun (a : Fin ((l i).m J)) (p : Σ i, Fin ((l i).m J)) =>
    if p = ⟨i, a⟩ then (1 : ℚ) else 0) ⊤
open Classical in
def matrixAux_418 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) (J : ℕ) :
    Matrix ρ ((Σ i, Fin ((l i).m J)) ⊕ ρ) ℚ :=
  Matrix.fromCols (fun j p => v j p.1 * (l p.1).t J () p.2) (expAux_19 (σ.u J) (-φ) • 1)
variable (d : ArakDeg A)
def r (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) : ℝ :=
  Fintype.card ρ * φ + ultralimit σ.𝒰 fun J => d.ratDefect (sub87 ρ l J) (matrixAux_418 φ v l J) / σ.u J
theorem wordAux_4 (l : κ → SubMatrixWordWordData A σ) (J : ℕ) : A.StepGen (sub87 ρ l J) :=
  smsSubmodules (smsSub fun i => comapSmSub _ ((l i).word J)) sub24
private abbrev integralEqAevalEq (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) : ℕ → ℝ :=
  intE d (matrixGtTop ρ fun i => (l i).eval2) (subA φ v fun i => (l i).t)
private theorem matrixEq_554 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) (J : ℕ) :
    d.ratDefect (sub87 ρ l J) (matrixAux_418 φ v l J) = integralEqAevalEq d φ v l J := by
  have : sub87 ρ l J = (matrixGtTop ρ fun i => (l i).eval2).S J := by
    refine congrArg (dirSp · ⊤) (iInf_congr fun i => congrArg (SMS.Sub.comap · _) ?_)
    ext a p
    simp [selA]
  rw [this]
  rfl
private theorem tendstoGtCard_2 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) :
    Tendsto (fun J => integralEqAevalEq d φ v l J / σ.u J) σ.𝒰 (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  choose c hc using fun i => (l i).existsNormImp
  obtain ⟨C, hC⟩ := Finite.bddAbove_range c
  simp only [r, add_sub_cancel_left, matrixEq_554]
  exact tendstoGtIntegralEq_3 d (topMatrix_4 φ v) (topMatrix_3 (c := max C (-φ)) v
    (fun i => (hc i).mono ((hC ⟨i, rfl⟩).trans (le_max_left _ _))) (neg_le.1 (le_max_right _ _)))
private theorem heightBound_7 {κ' : Type} [Fintype κ'] {a φ φ' : ℝ} {v : Matrix ρ κ ℤ} {l : κ → SubMatrixWordWordData A σ}
    {v' : Matrix ρ κ' ℤ} {l' : κ' → SubMatrixWordWordData A σ} (h : MatrixFilterCond a (matrixGtTop ρ fun i => (l' i).eval2) (subA φ' v' fun i => (l' i).t)
      (matrixGtTop ρ fun i => (l i).eval2) (subA φ v fun i => (l i).t)) :
    r d φ' v' l' ≤ r d φ v l + Fintype.card ρ * (φ' - φ + a) := by
  linarith [h.limBd d (fullAux_3 φ' v') (tendstoGtCard_2 d φ' v' l') (tendstoGtCard_2 d φ v l)]
theorem tendstoGtMatrix_9 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) :
    Tendsto (fun J => d.ratDefect (sub87 ρ l J) (matrixAux_418 φ v l J) / σ.u J) σ.𝒰
      (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  simpa only [matrixEq_554] using tendstoGtCard_2 d φ v l
theorem actAppGt (g : ℕ → renamingGroup MAI) (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) :
    r d φ v (fun i => valStrictBd g (l i)) = r d φ v l := by
  have sub : ∀ J, sub87 ρ (fun i => valStrictBd g (l i)) J = (A.act.hom (g J)).app _ (sub87 ρ l J) := fun J => by
    rw [sub87, sub87, SMS.Hom.app9, SMS.Hom.appEqTop, ← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf]
    refine congrArg (dirSp · ⊤) (((A.act.hom (g J)).appEqInf _ _).trans ?_).symm
    exact Finset.inf_congr rfl fun i _ => (A.act.hom (g J)).app_comap _ _
  refine congrArg (_ + ultralimit σ.𝒰 ·) (funext fun J => congrArg (· / _) ?_)
  rw [sub]
  exact d.actEq_9 (g J) (wordAux_4 l J) _
end Family
theorem tendstoGtMul {m : ℕ → ℕ} (h : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J) :
    Tendsto (fun J => m J * lamBinEnt (m J) / σ.u J) σ.𝒰 (𝓝 0) := by
  refine tendstoGt_13 (f := fun _ => 0) (fun ε hε => ?_) (SmSmH2.filterCondGtZero h) (by simp)
  filter_upwards [cLeMul σ 0 hε] with J hJA using add_nonneg (mul_nonneg (Nat.cast_nonneg _) (valNonneg22 _)) hJA
private theorem aevalEq_293 (ϑ : ℝ) (l : SubMatrixWordWordData A σ) : MatrixFilterCond ϑ (mvPPoly2 ϑ l).eval2 (mvPPoly2 ϑ l).t l.eval2 l.t :=
  .squareAlt (X := l.eval2) (expGt_9 σ ϑ) fun _ => rfl
private theorem aevalEq_413 (ϑ : ℝ) (l : SubMatrixWordWordData A σ) : MatrixFilterCond (-ϑ) l.eval2 l.t (mvPPoly2 ϑ l).eval2 (mvPPoly2 ϑ l).t :=
  .squareAlt (X := l.eval2) (expGt_7 σ ϑ) fun _ => (inv_smul_smul₀ (valuePos_42 _ _).ne' _).symm
variable (d : ArakDeg A)
theorem monotone6 (ϑ : ℝ) : Monotone (mvPPoly2 ϑ : SubMatrixWordWordData A σ → SubMatrixWordWordData A σ) :=
  fun _ _ h => aevalEqIff_2.2 ((aevalEqIff_2.1 h).smul _)
theorem addBd27 (ϑ sumSubtypeAddSumSubtype : ℝ) (l : SubMatrixWordWordData A σ) : mvPPoly2 sumSubtypeAddSumSubtype (mvPPoly2 ϑ l) ≤ mvPPoly2 (ϑ + sumSubtypeAddSumSubtype) l ∧ mvPPoly2 (ϑ + sumSubtypeAddSumSubtype) l ≤ mvPPoly2 sumSubtypeAddSumSubtype (mvPPoly2 ϑ l) :=
  ⟨aevalEqIff_2.2 ((((aevalEq_293 sumSubtypeAddSumSubtype _).trans' (aevalEq_293 ϑ l)).trans' (aevalEq_413 (ϑ + sumSubtypeAddSumSubtype) l)).mono (by linarith)),
    aevalEqIff_2.2 ((((aevalEq_293 (ϑ + sumSubtypeAddSumSubtype) l).trans' (aevalEq_413 ϑ l)).trans' (aevalEq_413 sumSubtypeAddSumSubtype _)).mono (by linarith))⟩
theorem lBd (l : SubMatrixWordWordData A σ) : mvPPoly2 0 l ≤ l := aevalEqIff_2.2 (aevalEq_293 0 l)
theorem lBd2 (ϑ : ℝ) (h : 0 ≤ ϑ) (l : SubMatrixWordWordData A σ) : l ≤ mvPPoly2 ϑ l := aevalEqIff_2.2 ((aevalEq_413 ϑ l).mono (neg_nonpos.2 h))
private theorem valueEqZero_546 {φ : ℝ} {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {l : κ → SubMatrixWordWordData A σ}
    (h : ∀ i, FilterExpCond σ (-φ) (l i).t) : r d φ v l = 0 := by
  have lim := tendstoGtCard_2 d φ v l
  have h₁ := (topMatrix_4 φ v).limBd d (fullTop φ) (tendstoGtIntegralEq_2 d φ) lim
  have h₂ := (topMatrix_3 (X := fun i => (l i).eval2) v h (neg_neg φ).le).limBd d (fullAux_3 φ v) lim
    (tendstoGtIntegralEq_2 d _)
  linarith
theorem valEqZero86 (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] [IsEmpty κ] (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) :
    r d φ v l = 0 := valueEqZero_546 d v isEmptyElim
theorem matEqCard3 (φ φ' : ℝ) (h : φ ≤ φ') {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (l : κ → SubMatrixWordWordData A σ) : r d φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => mvPPoly2 (-φ) o) =
      r d φ v l + Fintype.card ρ * (φ' - φ) := by
  obtain ⟨h₁, h₂⟩ := fromColsGtInl (X := fun i => (Sum.elim l (fun _ => mvPPoly2 (-φ) o) i).eval2)
    (t := fun i => (Sum.elim l (fun _ => mvPPoly2 (-φ) o) i).t) h v (fun _ => aevalEqTop_2 φ) fun _ => topAevalEq φ
  linarith [heightBound_7 d (l := l) h₁, heightBound_7 d (l' := l) h₂]
theorem subE32 (φ ϑ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ) :
    r d (φ - ϑ) v (fun i => mvPPoly2 ϑ (l i)) = r d φ v l := by
  classical
  have diag : ∀ {i i' : κ}, (1 : Matrix κ κ ℤ) i i' ≠ 0 → i = i' :=
    fun h => by_contra fun ne => h (Matrix.one_apply_ne ne)
  have h₁ := heightBound_7 d (l := l) (l' := fun i => mvPPoly2 ϑ (l i)) (matrixGtTopMatrix (a := ϑ) (φ := φ) (φ' := φ - ϑ) v 1
    (fun i i' h => by obtain rfl := diag h; exact aevalEq_293 ϑ (l i)) (by linarith))
  have h₂ := heightBound_7 d (l := fun i => mvPPoly2 ϑ (l i)) (l' := l) (matrixGtTopMatrix (a := -ϑ) (φ := φ - ϑ) (φ' := φ) v 1
    (fun i i' h => by obtain rfl := diag h; exact aevalEq_413 ϑ (l i)) (by linarith))
  rw [Matrix.mul_one] at h₁ h₂
  linarith
theorem matEqAdd7 (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ)
    (l : κ → SubMatrixWordWordData A σ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → SubMatrixWordWordData A σ) :
    r d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') = r d φ v l + r d φ v' l' := by
  have add : ∀ J, integralEqAevalEq d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') J = integralEqAevalEq d φ v l J + integralEqAevalEq d φ v' l' J := by
    intro J
    refine (integralEqEq_16 d _ φ v 0 v' J).trans (.trans (congrArg (d.ratDefect _) ?_)
      (d.matEqAdd5 (smSMon.word _ J) (smSMon.word _ J) _ _))
    refine congrArg (Matrix.fromBlocks _ · 0 _) ?_
    ext j (p | k)
    exacts [mul_eq_zero_of_left Int.cast_zero _, rfl]
  have lim := tendstoGtCard_2 d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l')
  simp only [add, add_div, Fintype.card_sum, Nat.cast_add] at lim
  linarith [tendsto_nhds_unique lim ((tendstoGtCard_2 d φ v l).add (tendstoGtCard_2 d φ v' l'))]
theorem mulBd37 (φ : ℝ) {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ'] (v : Matrix ρ κ ℤ) (l : κ → SubMatrixWordWordData A σ)
    (q : Matrix κ κ' ℤ) (l' : κ' → SubMatrixWordWordData A σ) (h : ∀ i i', q i i' ≠ 0 → l' i' ≤ l i) :
    r d φ (v * q) l' ≤ r d φ v l := by
  simpa using heightBound_7 d (matrixGtTopMatrix (φ := φ) (φ' := φ) v q (fun i i' hq => aevalEqIff_2.1 (h i i' hq)) (sub_self φ).le)
theorem addLeMat3 (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ)
    (l : κ → SubMatrixWordWordData A σ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → SubMatrixWordWordData A σ) :
    r d φ v l + r d φ v' l' ≤ r d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l') := by
  have triA : FilterCond_4 σ (fun J => integralEqAevalEq d φ v l J + integralEqAevalEq d φ v' l' J)
      (integralEqAevalEq d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l')) := by
    rw [integralEqAevalEq, integralEqAevalEq, integralEqAevalEq, funext (integralEqEq_16 d _ φ v w v')]
    exact integralEqGt d _ (fullAux_3 φ v) (fullAux_3 φ v')
  have := triA.limBd (by simpa only [add_div] using (tendstoGtCard_2 d φ v l).add (tendstoGtCard_2 d φ v' l'))
    (tendstoGtCard_2 d φ _ _)
  rw [Fintype.card_sum, Nat.cast_add] at this
  linarith
theorem mulBd36 (φ : ℝ) {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ)
    (l : κ → SubMatrixWordWordData A σ) : r d φ (p * v) l ≤ r d φ v l := by
  classical
  let none : Empty → SubMatrixWordWordData A σ := Empty.elim
  have diag : ∀ {i i' : κ}, (1 : Matrix κ κ ℤ) i i' ≠ 0 → l i' ≤ l i :=
    fun h => (by_contra fun ne => h (Matrix.one_apply_ne ne) : _ = _) ▸ le_rfl
  have h₁ := addLeMat3 d φ (0 : Matrix ρ Empty ℤ) none v (p * v) l
  have h₂ := mulBd37 d φ (Matrix.fromRows v (p * v)) l (Matrix.fromCols (0 : Matrix κ Empty ℤ) 1) (Sum.elim none l)
    (by rintro i (⟨⟨⟩⟩ | i') h; exact diag h)
  have h₃ := (filterCondIntegralEq d φ (p := Matrix.fromBlocks 1 0 p 1) (p' := Matrix.fromBlocks 1 0 (-p) 1)
    (by simp [Matrix.fromBlocks_multiply]) (by simp) (Matrix.fromRows v 0)).limBd
    (tendstoGtCard_2 d φ _ l) (tendstoGtCard_2 d φ _ l)
  have h₄ := mulBd37 d φ (Matrix.fromBlocks v 0 0 (0 : Matrix ρ' Empty ℤ)) (Sum.elim l none)
    (Matrix.fromRows 1 (0 : Matrix Empty κ ℤ)) l (by rintro (i | ⟨⟨⟩⟩) i' h; exact diag h)
  have h₅ := matEqAdd7 d φ v l (0 : Matrix ρ' Empty ℤ) none
  rw [valEqZero86 d φ _ none] at h₁ h₅
  simp only [Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_mul_fromRows, Matrix.mul_zero, Matrix.mul_one,
    Matrix.one_mul, add_zero] at h₂ h₃ h₄
  linarith
theorem tendstoGtBot (l : SubMatrixWordWordData A σ) :
    Tendsto (fun φ => r d φ (fun _ _ : Unit => (1 : ℤ)) fun _ => l) atBot (𝓝 0) := by
  obtain ⟨c, hc⟩ := l.existsNormImp
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (-c)] with φ hφ using (valueEqZero_546 d _ fun _ => hc.mono (le_neg.1 hφ)).symm
def liEqInl (σ : UltrafilterFilterAtTopExpNonnegData) : PreShift (SubMatrixWordWordData A σ) where
  o := o
  sh := mvPPoly2
  monotone6 := monotone6
  addBd27 := addBd27
  lBd := lBd
  lBd2 := lBd2
  r φ := fun v l => r d φ v l
  valEqZero86 := valEqZero86 d
  matEqCard3 := matEqCard3 d
  subE32 := subE32 d
  matEqAdd7 := matEqAdd7 d
  mulBd37 := mulBd37 d
  mulBd36 := mulBd36 d
  addLeMat3 := addLeMat3 d
  tendstoGtBot := tendstoGtBot d
variable {d} (R : (liEqInl d σ).Real)
theorem subEqApp : ∃ a : R.C.Action (ℕ → renamingGroup MAI), ∀ g l, a.app g (R.U l) = R.U (valStrictBd g l) := by
  refine R.subEqApp valStrictBd (fun l => .of_eq ?_) (fun g h l => .of_eq ?_) (fun g => .of_eq ?_) (fun _ _ _ => .rfl)
    fun g φ => actAppGt d g φ
  · simp only [valStrictBd, Pi.one_apply, A.act.one]
  · simp only [valStrictBd, Pi.mul_apply, A.act.mul]
    rfl
  · simp only [liEqInl, valStrictBd, o, midFldGt, srMap]
    congr
    exact funext fun J => ((A.act.hom (g J)).app_map _ _).trans (congrArg _ (A.act.hom (g J)).appEqTop)
private theorem WordCond.topBound_14 {l : SubMatrixWordWordData A σ} (h : l.WordCond) :
    ∃ φ, mvPPoly2 (-φ) o ≤ l ∧ MatrixFilterCond 0 (smSMon.top A σ Unit) (matrixAux_241 σ Unit φ) l.eval2 l.t :=
  h.imp fun φ hφ => ⟨hφ, (topAevalEq φ).trans (aevalEqIff_2.1 hφ)⟩
theorem WordCond.subEqTop_9 {l : SubMatrixWordWordData A σ} (h : l.WordCond) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((l.S J).map (l.t J) : A.M.Sub Unit) = ⊤ :=
  let ⟨φ, _, hφ⟩ := h.topBound_14
  hφ.smMem2 (fullTop φ)
theorem WordCond.U {l : SubMatrixWordWordData A σ} (h : l.WordCond) : R.U l ∈ R.C.L Unit ∧
    (∃ φ, R.C.scale φ R.C.o ≤ R.U l ∧ R.U l ≤ R.C.scale (-φ) R.C.o) ∧
    Tendsto (fun J => d.ratDefect (l.S J) (l.t J) / σ.u J) σ.𝒰 (𝓝 (R.C.toLatSys.logIdx (R.U l))) := by
  obtain ⟨φ, hφ, floor⟩ := h.topBound_14
  obtain ⟨c, hc⟩ := l.existsNormImp
  have hMemEq : R.C.o ∈ R.C.C Unit := R.unitA ▸ R.mem _
  have hWord_2 : ∀ ψ, R.U (mvPPoly2 (-ψ) o) = R.C.scale ψ R.C.o := fun ψ => by
    rw [← R.unitA]
    exact (R.hEq6 (-ψ) o).trans (by rw [neg_neg]; rfl)
  have low : R.C.scale φ R.C.o ≤ R.U l := hWord_2 φ ▸ R.mono hφ
  have high : R.U l ≤ R.C.scale (-c) R.C.o :=
    hWord_2 (-c) ▸ R.mono (aevalEqIff_2.2 ((hc.topMatrix (X := l.eval2)).trans (topAevalEq (-c))))
  have shift13 : R.C.subA φ (R.U l) = R.U l := by rwa [CSys.subA, CSys.nId, sup_eq_left]
  refine ⟨shift13 ▸ R.C.sup_scale_mem_L φ _ (R.mem l), ⟨max φ c, (CSys.subNonnegLe (le_max_left _ _) hMemEq).trans low,
    high.trans (CSys.subNonnegLe (neg_le_neg (le_max_right _ _)) hMemEq)⟩, ?_⟩
  let v : Matrix Unit Unit ℤ := 1
  have span : SMS.Sub.isUnitGtElim v (fun _ => R.U l) = R.U l := by
    rw [SMS.Sub.isUnitGtElim, Finset.univ_unique, Finset.sup_singleton]
    exact SMS.Sub.matEqS (R.U l)
  have one : ∀ J, single2 (X := l.eval2) (v · ()) l.t J = l.t J := fun J => by
    ext
    simp [single2, v]
  have up := (MatrixFilterCond.ofeqA fun J => (one J).symm).trans
    (singleEq_46 (X := fun _ => l.eval2) (t := fun _ => l.t) φ v ())
  have down := matGt10 (X := fun _ => l.eval2) (t := fun _ => l.t) (v := v) (fun _ => .ofeqA one) floor
  rw [← shift13, ← span, R.value]
  exact tendstoGt_13 (down.integralEq_7 d (fullAux_3 φ v)) (up.integralEq_7 d (floor.smMem2 (fullTop φ)))
    (tendstoGtCard_2 d φ v fun _ => l)
end SubMatrixWordWordData
end APF
end
end
/- P.M14304 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
theorem UltrafilterFilterAtTopExpNonnegData.atTopA (σ : UltrafilterFilterAtTopExpNonnegData) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 0 < σ.u J :=
  σ.tendstoGtHyperfilter.eventually_gt_atTop 0
namespace SubMatrixWordWordData
open AGG
variable {A : AGG} {σ : UltrafilterFilterAtTopExpNonnegData}
section Perm
variable {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
theorem iffSub {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (reindexSp e S).1 ↔ x ∘ e ∈ S.1 := by
  have key : ∀ z : ι → A.M.W, APF.arAct A.M.W (reindexMat ℚ e) z = z ∘ e.symm := fun z => by
    funext k
    classical
    simp [arEqSum, reindexMat, ← Equiv.eq_symm_apply]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [key]
    simpa [Function.comp_def] using hz
  · intro h
    exact ⟨x ∘ e, h, by rw [key]; funext k; simp⟩
theorem submodSystemSubEq (d : ArakDeg A) (e : ι ≃ ι') {S : A.M.Sub ι} {S' : A.M.Sub ι'} (hS : A.StepGen S)
    {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} (hm : ∀ x, x ∈ S'.1 ↔ x ∘ e ∈ S.1) (ht : ∀ k i, t' k (e i) = t k i) :
    d.ratDefect S' t' = d.ratDefect S t := by
  have h₁ : S' = reindexSp e S := SMS.Sub.ext fun x => (hm x).trans iffSub.symm
  have h₂ : t' = t.submatrix (Equiv.refl κ).symm e.symm := by
    ext k i
    simp [← ht]
  rw [h₁, h₂, d.submatId6 e (Equiv.refl κ) hS]
def NullH (g : Matrix ι ι' ℚ) (S' : A.M.Sub ι') (t' : Matrix Unit ι' ℚ) (S : A.M.Sub ι)
    (t : Matrix Unit ι ℚ) : Prop :=
  ∀ x ∈ S'.1, APF.arAct A.M.W g x ∈ S.1 ∧ APF.arAct A.M.W t' x = APF.arAct A.M.W t (APF.arAct A.M.W g x)
variable {S' : A.M.Sub ι'} {t' : Matrix Unit ι' ℚ} {S : A.M.Sub ι} {t : Matrix Unit ι ℚ}
theorem nullCondIffSub {g : Matrix ι ι' ℚ} : NullH g S' t' S t ↔
    (S'.map g : A.M.Sub ι) ≤ S ∧ S' ≤ SMS.Sub.comap (t' - t * g) ⊥ := by
  rw [SMS.Sub.comapSmIff]
  simp only [NullH, SMS.Sub.xMem4, SMS.Sub.sysActIff, SMS.Sub.subIff3, arAct8, arActE, sub_eq_zero]
  exact ⟨fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩, fun h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩
theorem nullCondIff_2 (e : ι' ≃ κ') {g : Matrix ι κ' ℚ} :
    NullH g (reindexSp e S') (t'.submatrix id e.symm) S t ↔ NullH (g.submatrix id e) S' t' S t := by
  simp only [NullH, iffSub, arAct18, Function.comp_id, Equiv.symm_symm]
  refine ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · have e' : (x ∘ e.symm) ∘ e = x := by funext i; simp
    simpa only [e'] using h (x ∘ e.symm) (by rwa [e'])
  · have e' : (x ∘ e) ∘ e.symm = x := by funext i; simp
    simpa only [e'] using h (x ∘ e) hx
theorem nullCondIff_3 (e : ι ≃ κ) {g : Matrix κ ι' ℚ} :
    NullH g S' t' (reindexSp e S) (t.submatrix id e.symm) ↔ NullH (g.submatrix e id) S' t' S t := by
  simp only [NullH, iffSub, arAct18, Function.comp_id, Equiv.symm_symm]
  rfl
end Perm
section BelowA
variable {ι ι' κ κ' : ℕ → Type}
def MatDer (σ : UltrafilterFilterAtTopExpNonnegData) (g : ∀ J, Matrix (ι J) (ι' J) ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), StepLog2 (g J) (Real.exp (ε * σ.u J))
theorem filterUpwardsAtTop {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : ∀ J k i, |g J k i| ≤ 1) : MatDer σ g := by
  intro ε hε
  filter_upwards [σ.atTopA] with J hJA k i
  exact le_trans (by exact_mod_cast h J k i) (Real.one_le_exp (by positivity))
theorem selGt (f : ∀ J, ι J → ι' J) : MatDer σ fun J => selA ℚ (f J) :=
  filterUpwardsAtTop fun J k i => by unfold selA; split_ifs <;> simp
theorem matrixGt_11 : MatDer σ fun J => (0 : Matrix (ι J) (ι' J) ℚ) := filterUpwardsAtTop fun J k i => by simp
theorem MatDer.exAlgClos {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : MatDer σ g) : MatDer σ fun J => -g J :=
  fun ε hε => (h ε hε).mono fun J hJA k i => by simpa using hJA k i
theorem MatDer.matrixGt_20 {g : ∀ J, Matrix (ι J) (ι' J) ℚ} {g' : ∀ J, Matrix (κ J) (ι' J) ℚ} (h : MatDer σ g)
    (h' : MatDer σ g') : MatDer σ fun J => Matrix.fromRows (g J) (g' J) := by
  intro ε hε
  filter_upwards [h ε hε, h' ε hε] with J hJA hJ' k i
  cases k with
  | inl k => exact hJA k i
  | inr k => exact hJ' k i
theorem MatDer.submatrixGt {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : MatDer σ g) (f : ∀ J, κ J → ι J)
    (f' : ∀ J, κ' J → ι' J) : MatDer σ fun J => (g J).submatrix (f J) (f' J) :=
  fun ε hε => (h ε hε).mono fun _ hJA _ _ => hJA _ _
variable [∀ J, Fintype (ι J)] [∀ J, Fintype (ι' J)] [∀ J, Fintype (κ J)] [∀ J, Fintype (κ' J)]
def BelowA (σ : UltrafilterFilterAtTopExpNonnegData) (S' : ∀ J, A.M.Sub (ι' J)) (t' : ∀ J, Matrix Unit (ι' J) ℚ) (S : ∀ J, A.M.Sub (ι J))
    (t : ∀ J, Matrix Unit (ι J) ℚ) : Prop :=
  ∃ g : ∀ J, Matrix (ι J) (ι' J) ℚ, MatDer σ g ∧ ∀ᶠ J in (σ.𝒰 : Filter ℕ), NullH (g J) (S' J) (t' J) (S J) (t J)
theorem belowIff_5 {l' l : SubMatrixWordWordData A σ} : l' ≤ l ↔ BelowA σ l'.S l'.t l.S l.t := by
  simp only [BelowA, nullCondIffSub]
  rfl
variable {S' : ∀ J, A.M.Sub (ι' J)} {t' : ∀ J, Matrix Unit (ι' J) ℚ} {S : ∀ J, A.M.Sub (ι J)}
  {t : ∀ J, Matrix Unit (ι J) ℚ}
theorem belowIff_6 (e : ∀ J, ι' J ≃ κ' J) :
    BelowA σ (fun J => reindexSp (e J) (S' J)) (fun J => (t' J).submatrix id (e J).symm) S t ↔ BelowA σ S' t' S t := by
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨_, hg.submatrixGt (fun _ => id) fun J => e J, h.mono fun J => (nullCondIff_2 (e J)).1⟩
  · rintro ⟨g, hg, h⟩
    refine ⟨_, hg.submatrixGt (fun _ => id) fun J => (e J).symm, h.mono fun J hJA => (nullCondIff_2 (e J)).2 ?_⟩
    simpa using hJA
theorem belowIff_9 (e : ∀ J, ι J ≃ κ J) :
    BelowA σ S' t' (fun J => reindexSp (e J) (S J)) (fun J => (t J).submatrix id (e J).symm) ↔ BelowA σ S' t' S t := by
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨_, hg.submatrixGt (fun J => e J) fun _ => id, h.mono fun J => (nullCondIff_3 (e J)).1⟩
  · rintro ⟨g, hg, h⟩
    refine ⟨_, hg.submatrixGt (fun J => (e J).symm) fun _ => id, h.mono fun J hJA => (nullCondIff_3 (e J)).2 ?_⟩
    simpa using hJA
theorem belowIff_3 {w r n} {l : SubMatrixWordWordData A σ} : srMap S t w r n ≤ l ↔ BelowA σ S t l.S l.t :=
  belowIff_5.trans (belowIff_6 _)
theorem belowIff_7 {w r n} {l : SubMatrixWordWordData A σ} : l ≤ srMap S t w r n ↔ BelowA σ l.S l.t S t :=
  belowIff_5.trans (belowIff_9 _)
theorem belowIff_4 {w r n w' r' n'} : (srMap S' t' w' r' n' : SubMatrixWordWordData A σ) ≤ srMap S t w r n ↔ BelowA σ S' t' S t :=
  belowIff_3.trans (belowIff_9 _)
theorem belowIff {φ : ℝ} {l : SubMatrixWordWordData A σ} : mvPPoly2 (-φ) o ≤ l ↔
    BelowA σ (fun _ => (⊤ : A.M.Sub Unit)) (fun J => expAux_19 (σ.u J) (-φ) • 1) l.S l.t :=
  belowIff_5.trans (belowIff_6 (S' := fun _ => (⊤ : A.M.Sub Unit))
    (t' := fun J => expAux_19 (σ.u J) (-φ) • 1) fun _ => Fintype.equivFin Unit)
theorem belowIff_2 {φ : ℝ} {w r n} : mvPPoly2 (-φ) o ≤ (srMap S t w r n : SubMatrixWordWordData A σ) ↔
    BelowA σ (fun _ => (⊤ : A.M.Sub Unit)) (fun J => expAux_19 (σ.u J) (-φ) • 1) S t :=
  belowIff.trans (belowIff_9 _)
theorem equivFinEquivEq (d : ArakDeg A) {w r n} (J : ℕ) :
    d.ratDefect ((srMap S t w r n : SubMatrixWordWordData A σ).S J) ((srMap S t w r n : SubMatrixWordWordData A σ).t J) = d.ratDefect (S J) (t J) :=
  d.submatId6 (Fintype.equivFin (ι J)) (Equiv.refl Unit) (w J) (t J)
end BelowA
section Window
variable {κ : Type} [Fintype κ]
theorem inlIff4 (l : κ → SubMatrixWordWordData A σ) (J : ℕ) (x) :
    x ∈ (sub87 Unit l J).1 ↔ ∀ i, (fun a => x (.inl ⟨i, a⟩)) ∈ ((l i).S J).1 := by
  classical
  rw [sub87, SMS.Sub.dirIffInl, ← Finset.inf_univ_eq_iInf, and_iff_left (SMS.Sub.xMemSub _)]
  refine (SMS.Sub.infIff (M := A.M.toSMS)).trans ?_
  refine forall_congr' fun i => ?_
  rw [imp_iff_right (Finset.mem_univ i)]
  refine SMS.Sub.sysActIff.trans ?_
  congr! 1
  funext a
  simp [APF.arAct]
variable {d : ArakDeg A} (R : (liEqInl d σ).Real)
theorem tendstoGtMatrix_20 (φ : ℝ) (l : κ → SubMatrixWordWordData A σ) {ι : ℕ → Type} [∀ J, Fintype (ι J)]
    (e : ∀ J, (Σ i, Fin ((l i).m J)) ≃ ι J) (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (hS : ∀ J x, x ∈ (S J).1 ↔ ∀ i, (fun a => x (e J ⟨i, a⟩)) ∈ ((l i).S J).1)
    (ht : ∀ J i a, t J () (e J ⟨i, a⟩) = (l i).t J () a) :
    Tendsto (fun J => d.ratDefect (dirSp (S J) ⊤) (Matrix.fromCols (t J) (expAux_19 (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) /
      σ.u J) σ.𝒰 (𝓝 (R.C.toLatSys.logIdx (R.C.subA φ (Finset.univ.sup fun i => R.U (l i))))) := by
  have span : SMS.Sub.isUnitGtElim (Matrix.of fun (_ : Unit) (_ : κ) => (1 : ℤ)) (fun i => R.U (l i)) =
      Finset.univ.sup fun i => R.U (l i) :=
    Finset.sup_congr rfl fun i _ => SMS.Sub.matEqS (R.U (l i)) ▸ congrArg (SMS.Sub.map · _) (by ext; simp)
  rw [← span, R.value]
  refine (tendstoGtMatrix_9 d φ _ l).congr fun J => ?_
  congr 1
  refine (submodSystemSubEq d ((e J).sumCongr (Equiv.refl Unit)) (wordAux_4 l J) (fun x => ?_) ?_).symm
  · rw [inlIff4, SMS.Sub.dirIffInl, and_iff_left (SMS.Sub.xMemSub _), hS]
    rfl
  · rintro ⟨⟩ (⟨i, a⟩ | ⟨⟩) <;> simp [matrixAux_418, ht, Matrix.fromCols]
theorem tendstoGtMatrix_6 (φ : ℝ) {ι : ℕ → Type} [∀ J, Fintype (ι J)] {S : ∀ J, A.M.Sub (ι J)}
    {t : ∀ J, Matrix Unit (ι J) ℚ} {w r n} :
    Tendsto (fun J => d.ratDefect (dirSp (S J) ⊤) (Matrix.fromCols (t J) (expAux_19 (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) /
      σ.u J) σ.𝒰 (𝓝 (R.C.toLatSys.logIdx (R.C.subA φ (R.U (srMap S t w r n))))) := by
  have h := tendstoGtMatrix_20 R φ (fun _ : Unit => srMap S t w r n)
    (fun J => (Equiv.uniqueSigma _).trans (Fintype.equivFin (ι J)).symm) S t (fun J x => ?_) fun J i a => rfl
  · simpa using h
  · refine Iff.trans ?_ Unique.forall_iff.symm
    refine Iff.trans ?_ iffSub.symm
    congr! 1
    funext i
    exact congrArg x ((Fintype.equivFin (ι J)).symm_apply_apply i).symm
theorem tendstoGtMatrix_11 (φ : ℝ) (l l' : SubMatrixWordWordData A σ) :
    Tendsto (fun J => d.ratDefect (dirSp (dirSp (l.S J) (l'.S J)) ⊤) (Matrix.fromCols (Matrix.fromCols (l.t J) (l'.t J))
      (expAux_19 (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) / σ.u J) σ.𝒰
      (𝓝 (R.C.toLatSys.logIdx (R.C.subA φ (R.U l ⊔ R.U l')))) := by
  let e : ∀ J, (Σ b : Bool, Fin ((cond b l l').m J)) ≃ Fin (l.m J) ⊕ Fin (l'.m J) := fun J =>
    { toFun := fun p => match p with
        | ⟨true, a⟩ => .inl a
        | ⟨false, a⟩ => .inr a
      invFun := Sum.elim (fun a => ⟨true, a⟩) fun a => ⟨false, a⟩
      left_inv := by rintro ⟨_ | _, a⟩ <;> rfl
      right_inv := by rintro (a | a) <;> rfl }
  have h := tendstoGtMatrix_20 R φ (fun b => cond b l l') e (fun J => dirSp (l.S J) (l'.S J))
    (fun J => Matrix.fromCols (l.t J) (l'.t J)) (fun J x => ?_) (by rintro J (_ | _) a <;> rfl)
  · simpa using h
  · rw [Bool.forall_bool, and_comm]
    rfl
end Window
end SubMatrixWordWordData
end APF
end
end
