import Mathlib

/-! 通过有限样本空间的划分描述信息量，并用出错概率估计熵的变化。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M63189 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace ContDifferentiable
variable {Ω α β:Type*} [Fintype Ω]
open Classical in
/-- 取筛选基数占总体的比值 -/
def degMinpoly (p:Ω → Prop):ℝ := (Finset.univ.filter p).card/Fintype.card Ω
open Classical in
/-- 用有限和定义H -/
def H (Y:Ω → α):ℝ := ∑ a ∈ Finset.univ.image Y, Real.negMulLog (degMinpoly fun ω => Y ω = a)
/-- 用差定义negLog2 -/
def negLog2 (Y:Ω → α) (Z:Ω → β):ℝ := H (fun ω => (Y ω, Z ω))-H Z
section hGGIndepHspanHsize
/-- 展开得0≤degMinpoly p -/
private theorem valNonneg62 (p:Ω → Prop):0 ≤ degMinpoly p := by
  unfold degMinpoly; positivity
/-- 展开得degMinpoly p≤degMinpoly q -/
private theorem mesSmLe {p q:Ω → Prop} (h: ∀ ω, p ω → q ω):degMinpoly p ≤ degMinpoly q := by
  classical
  unfold degMinpoly
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card fun ω hω => ?_)) (Nat.cast_nonneg _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
  exact h ω hω
/-- 展开得degMinpoly p≤1 -/
private theorem oneBd153 (p:Ω → Prop):degMinpoly p ≤ 1 := by
  unfold degMinpoly
  exact div_le_one_of_le₀ (Nat.cast_le.2 (Finset.card_le_univ _)) (Nat.cast_nonneg _)
/-- 用基数控制0:ℝ -/
private theorem cardBd12 (ω:Ω):(0:ℝ) < Fintype.card Ω :=
  Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨ω⟩)
/-- 化简证展开得0<degMinpoly p -/
private theorem valuePos_22P982 {p:Ω → Prop} {ω:Ω} (h:p ω):0 < degMinpoly p := by
  unfold degMinpoly
  refine div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨ω, ?_⟩)) (cardBd12 ω)
  simpa using h
/-- 按定义证degMinpoly为正 -/
private theorem valPosLt (Y:Ω → α) (ω:Ω):0 < degMinpoly fun ω' => Y ω' = Y ω :=
  valuePos_22P982 (ω := ω) rfl
/-- 将degMinpoly值化为1-degMinpoly p -/
private theorem subE129 [Nonempty Ω] (p:Ω → Prop):degMinpoly (fun ω => ¬ p ω) = 1-degMinpoly p := by
  classical
  have hN := (cardBd12 (Classical.arbitrary Ω)).ne'
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ:Finset Ω)) p
  rw [Finset.card_univ] at h
  unfold degMinpoly
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hN, ← h, Nat.cast_add, add_comm]
  congr
/-- 将有限和化为degMinpoly p -/
private theorem sum27 (Y:Ω → α) (p:Ω → Prop) {s:Finset α} (hs: ∀ ω, Y ω ∈ s) :
    ∑ a ∈ s, degMinpoly (fun ω => Y ω = a ∧ p ω) = degMinpoly p := by
  classical
  unfold degMinpoly
  rw [← Finset.sum_div, Finset.card_eq_sum_card_fiberwise (f := Y) (t := s) fun ω _ => hs ω, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 2
  ext ω
  simp [and_comm]
/-- 化简证有限和不超过一 -/
private theorem sumLeOne10 (Y:Ω → α) {s:Finset α} (hs: ∀ ω, Y ω ∈ s) :
    ∑ a ∈ s, degMinpoly (fun ω => Y ω = a) ≤ 1 := by
  have h := sum27 Y (fun _ => True) hs
  simp only [and_true] at h
  exact h ▸ oneBd153 _
/-- 逐项，将商展开为有限和 -/
private theorem cardEqSum_3P982 (Y:Ω → α) (g:α → ℝ) {s:Finset α} (hs: ∀ ω, Y ω ∈ s) :
    (∑ ω, g (Y ω))/Fintype.card Ω = ∑ a ∈ s, degMinpoly (fun ω => Y ω = a)*g a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := Y) (t := s) fun ω _ => hs ω, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => g a) fun ω hω => by rw [(Finset.mem_filter.1 hω).2],
    Finset.sum_const, nsmul_eq_mul, degMinpoly, div_mul_eq_mul_div]
/-- 把商化为和 -/
private theorem cardEqAdd10 (p:Ω → Prop) [DecidablePred p] (x y:ℝ) :
    (∑ ω, if p ω then x else y)/Fintype.card Ω = degMinpoly p*x+degMinpoly (fun ω => ¬ p ω)*y := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, add_div, degMinpoly, degMinpoly,
    div_mul_eq_mul_div, div_mul_eq_mul_div]
  congr
/-- 改写证平均值化简为c -/
private theorem cardEqC [Nonempty Ω] (c:ℝ):(∑ _ω:Ω, c)/Fintype.card Ω = c := by
  have hN := (cardBd12 (Classical.arbitrary Ω)).ne'
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hN]
/-- 逐项比较两侧和式 -/
private theorem cardBd15 {f g:Ω → ℝ} (h: ∀ ω, f ω ≤ g ω) :
    (∑ ω, f ω)/Fintype.card Ω ≤ (∑ ω, g ω)/Fintype.card Ω :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (Nat.cast_nonneg _)
/-- 逐项，将H写成对数平均值 -/
private theorem log83 (Y:Ω → α) :
    H Y = (∑ ω, -Real.log (degMinpoly fun ω' => Y ω' = Y ω))/Fintype.card Ω := by
  classical
  rw [cardEqSum_3P982 Y (fun a => -Real.log (degMinpoly fun ω' => Y ω' = a)) (s := Finset.univ.image Y)
    fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω), H]
  refine Finset.sum_congr (by congr) fun a _ => ?_
  rw [Real.negMulLog, neg_mul, mul_neg]
/-- 化简得H Y=0 -/
private theorem valEqZero634 [IsEmpty Ω] (Y:Ω → α):H Y = 0 := by
  simp [log83]
/-- 化简得negLog2 Y Z=0 -/
private theorem valEqZero842 [IsEmpty Ω] (Y:Ω → α) (Z:Ω → β):negLog2 Y Z = 0 := by
  simp [negLog2, valEqZero634]
/-- 改写得H Y≤H Z -/
private theorem logBdLe {Y:Ω → α} {Z:Ω → β} (h: ∀ ω ω', Z ω = Z ω' → Y ω = Y ω'):H Y ≤ H Z := by
  rw [log83, log83]
  exact cardBd15 fun ω => neg_le_neg (Real.log_le_log (valPosLt Z ω) (mesSmLe fun ω' => h ω' ω))
/-- 用基数控制H Y -/
private theorem logBd192 (Y:Ω → α) (q:α → ℝ) (hq: ∀ ω, 0 < q (Y ω)) (s:Finset α) (hs: ∀ ω, Y ω ∈ s)
    (h0: ∀ a ∈ s, 0 ≤ q a) (h1: ∑ a ∈ s, q a ≤ 1) :
    H Y ≤ (∑ ω, -Real.log (q (Y ω)))/Fintype.card Ω := by
  rcases isEmpty_or_nonempty Ω with mvPowerSeriesPderiv | mvPowerSeriesPderiv
  · simp [valEqZero634]
  have hptAux: ∀ ω, -Real.log (degMinpoly fun ω' => Y ω' = Y ω) ≤
      -Real.log (q (Y ω))+q (Y ω)/(degMinpoly fun ω' => Y ω' = Y ω)-1 := fun ω => by
    have h := Real.log_le_sub_one_of_pos (div_pos (hq ω) (valPosLt Y ω))
    rw [Real.log_div (hq ω).ne' (valPosLt Y ω).ne'] at h
    linarith
  have infPlace41:(∑ ω, q (Y ω)/degMinpoly fun ω' => Y ω' = Y ω)/Fintype.card Ω ≤ 1 := by
    rw [cardEqSum_3P982 Y (fun a => q a/degMinpoly fun ω' => Y ω' = a) hs]
    refine le_trans (Finset.sum_le_sum fun a ha => ?_) h1
    rw [mul_div_assoc', mul_comm, mul_div_assoc]
    exact mul_le_of_le_one_right (h0 a ha) (div_self_le_one _)
  have h := cardBd15 hptAux
  rw [← log83, Finset.sum_sub_distrib, Finset.sum_add_distrib, sub_div, add_div, cardEqC] at h
  linarith
/-- 用基数控制negLog2 Y Z -/
private theorem logBd407 (Y:Ω → α) (Z:Ω → β) (r:α → β → ℝ) (hr: ∀ ω, 0 < r (Y ω) (Z ω))
    (s:β → Finset α) (hs: ∀ ω, Y ω ∈ s (Z ω)) (h0: ∀ a b, 0 ≤ r a b) (h1: ∀ b, ∑ a ∈ s b, r a b ≤ 1) :
    negLog2 Y Z ≤ (∑ ω, -Real.log (r (Y ω) (Z ω)))/Fintype.card Ω := by
  classical
  have hZImpl: ∀ ω, Z ω ∈ Finset.univ.image Z := fun ω => Finset.mem_image_of_mem Z (Finset.mem_univ ω)
  let e:(Σ _:β, α) ↪ α × β := ⟨fun x => (x.2, x.1), by rintro ⟨b, a⟩ ⟨b', a'⟩ ⟨⟩; rfl⟩
  have h := logBd192 (fun ω => (Y ω, Z ω)) (fun x => degMinpoly (fun ω => Z ω = x.2)*r x.1 x.2)
    (fun ω => mul_pos (valPosLt Z ω) (hr ω)) (((Finset.univ.image Z).sigma s).map e)
    (fun ω => Finset.mem_map.2 ⟨⟨Z ω, Y ω⟩, Finset.mem_sigma.2 ⟨hZImpl ω, hs ω⟩, rfl⟩)
    (fun x _ => mul_nonneg (valNonneg62 _) (h0 _ _)) (by
      rw [Finset.sum_map, Finset.sum_sigma]
      refine le_trans (Finset.sum_le_sum fun b _ => ?_) (sumLeOne10 Z hZImpl)
      change ∑ a ∈ s b, degMinpoly (fun ω => Z ω = b)*r a b ≤ _
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (valNonneg62 _) (h1 b))
  have hsplit: ∀ ω, -Real.log (degMinpoly (fun ω' => Z ω' = Z ω)*r (Y ω) (Z ω)) =
      -Real.log (degMinpoly fun ω' => Z ω' = Z ω) + -Real.log (r (Y ω) (Z ω)) := fun ω => by
    rw [Real.log_mul (valPosLt Z ω).ne' (hr ω).ne', neg_add]
  simp only [hsplit] at h
  rw [Finset.sum_add_distrib, add_div, ← log83] at h
  rw [negLog2]
  linarith
/-- 分类时用对数控制negLog2 Y Z -/
private theorem binBd8 (Y:Ω → α) (Z:Ω → β) (f:β → α) (s:Finset α) (hs: ∀ ω, Y ω ∈ s) :
    negLog2 Y Z ≤ Real.binEntropy (degMinpoly fun ω => Y ω ≠ f (Z ω)) +
      (degMinpoly fun ω => Y ω ≠ f (Z ω))*Real.log s.card := by
  classical
  rcases isEmpty_or_nonempty Ω with mvPowerSeriesPderiv | mvPowerSeriesPderiv
  · simp [valEqZero842, degMinpoly]
  have hk:(0:ℝ) < s.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨_, hs (Classical.arbitrary Ω)⟩)
  set ε := degMinpoly fun ω => Y ω ≠ f (Z ω) with hε
  have hε0:0 ≤ ε := valNonneg62 _
  have hSubMemPow:ε ≤ 1 := oneBd153 _
  have hright:degMinpoly (fun ω => ¬ Y ω ≠ f (Z ω)) = 1-ε := subE129 _
  have h := logBd407 Y Z (fun a b => if a ≠ f b then ε/s.card else 1-ε)
    (fun ω => by
      split_ifs with hω
      · exact div_pos (valuePos_22P982 (ω := ω) hω) hk
      · exact hright ▸ valuePos_22P982 (ω := ω) hω)
    (fun _ => s) hs (fun a b => by split_ifs; exacts [div_nonneg hε0 hk.le, sub_nonneg.2 hSubMemPow])
    (fun b => by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have hFilter23:((s.filter fun a => a ≠ f b).card:ℝ) ≤ s.card :=
        Nat.cast_le.2 (Finset.card_filter_le _ _)
      have hFilterEqBy_8:((s.filter fun a => ¬ a ≠ f b).card:ℝ) ≤ 1 := by
        refine Nat.cast_le_one.2 (Finset.card_le_one.2 fun a ha a' ha' => ?_)
        rw [not_not.1 (Finset.mem_filter.1 ha).2, not_not.1 (Finset.mem_filter.1 ha').2]
      have h₁ := mul_le_mul_of_nonneg_right hFilter23 (div_nonneg hε0 hk.le)
      have h₂ := mul_le_mul_of_nonneg_right hFilterEqBy_8 (sub_nonneg.2 hSubMemPow)
      rw [mul_div_cancel₀ _ hk.ne'] at h₁
      linarith)
  simp only [apply_ite fun x => -Real.log x] at h
  rw [cardEqAdd10, hright, ← hε] at h
  have diffExp:ε * -Real.log (ε/s.card) = ε * -Real.log ε+ε*Real.log s.card := by
    rcases hε0.eq_or_lt with h0 | h0
    · simp [← h0]
    · rw [Real.log_div h0.ne' hk.ne']; ring
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  linarith
/-- 化简得H Y≤Real.log s.card -/
private theorem logBd307 (Y:Ω → α) {s:Finset α} (hs: ∀ ω, Y ω ∈ s):H Y ≤ Real.log s.card := by
  rcases isEmpty_or_nonempty Ω with mvPowerSeriesPderiv | mvPowerSeriesPderiv
  · simpa only [valEqZero634] using Real.log_natCast_nonneg s.card
  have hk:(0:ℝ) < s.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨_, hs (Classical.arbitrary Ω)⟩)
  have h := logBd192 Y (fun _ => (s.card:ℝ)⁻¹) (fun _ => inv_pos.2 hk) s hs (fun _ _ => (inv_pos.2 hk).le)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hk.ne'])
  rwa [cardEqC, Real.log_inv, neg_neg] at h
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {Θ:ι → Type*} [∀ i, Fintype (Θ i)]
end hGGIndepHspanHsize
/-- 改写得negLog2 Y Z≤H Y -/
theorem univImLe (Y:Ω → α) (Z:Ω → β):negLog2 Y Z ≤ H Y := by
  classical
  have hY: ∀ ω, Y ω ∈ Finset.univ.image Y := fun ω => Finset.mem_image_of_mem Y (Finset.mem_univ ω)
  rw [log83]
  exact logBd407 Y Z (fun a _ => degMinpoly fun ω => Y ω = a) (valPosLt Y) (fun _ => Finset.univ.image Y) hY
    (fun _ _ => valNonneg62 _) fun _ => sumLeOne10 Y hY
/-- 用基数控制negLog2 Y Z -/
theorem binBd [Fintype α] (Y:Ω → α) (Z:Ω → β) (f:β → α) :
    negLog2 Y Z ≤ Real.binEntropy (degMinpoly fun ω => Y ω ≠ f (Z ω)) +
      (degMinpoly fun ω => Y ω ≠ f (Z ω))*Real.log (Fintype.card α) :=
  binBd8 Y Z f Finset.univ fun _ => Finset.mem_univ _
variable {γ:Type*}
/-- 推出0≤degMinpoly p -/
theorem valNonneg6 (p:Ω → Prop):0 ≤ degMinpoly p := valNonneg62 p
/-- 推出degMinpoly p≤1 -/
theorem oneBd8 (p:Ω → Prop):degMinpoly p ≤ 1 := oneBd153 p
/-- 改写得0≤H Y -/
theorem valNonneg20 (Y:Ω → α):0 ≤ H Y := by
  rw [log83]
  exact div_nonneg (Finset.sum_nonneg fun ω _ => neg_nonneg.2 (Real.log_nonpos (valNonneg6 _) (oneBd8 _)))
    (Nat.cast_nonneg _)
/-- 比较H在Y和Z处 -/
theorem leAntisymmLe {Y:Ω → α} {Z:Ω → β} (h: ∀ ω ω', Z ω = Z ω' → Y ω = Y ω'):H Y ≤ H Z :=
  logBdLe h
/-- 双向比较得H Y=H Z -/
theorem leUnfoldEq {Y:Ω → α} {Z:Ω → β} (h: ∀ ω ω', Z ω = Z ω' ↔ Y ω = Y ω'):H Y = H Z :=
  le_antisymm (leAntisymmLe fun ω ω' => (h ω ω').1) (leAntisymmLe fun ω ω' => (h ω ω').2)
/-- 逐项得H (Y∘e)=H Y -/
theorem unfoldCongrEq {Ω':Type*} [Fintype Ω'] (e:Ω' ≃ Ω) (Y:Ω → α):H (Y ∘ e) = H Y := by
  classical
  have hpr: ∀ p:Ω → Prop, degMinpoly (fun ω' => p (e ω')) = degMinpoly p := fun p => by
    unfold degMinpoly
    rw [Fintype.card_congr e]
    congr 2
    exact Finset.card_equiv e fun ω' => by simp
  rw [log83, log83, Fintype.card_congr e, ← e.sum_comp]
  congr 1
  exact Finset.sum_congr rfl fun ω' _ => by rw [← hpr fun ω => Y ω = Y (e ω')]; rfl
/-- 用基数控制H Y -/
theorem logBd3 [Fintype α] (Y:Ω → α):H Y ≤ Real.log (Fintype.card α) :=
  logBd307 Y fun _ => Finset.mem_univ _
/-- 将H写成对数平均值 -/
theorem log25 (Y:Ω → α) :
    H Y = (∑ ω, -Real.log (degMinpoly fun ω' => Y ω' = Y ω))/Fintype.card Ω := log83 Y
/-- 推出H Y=Real.log (Fintype.card α) -/
theorem logE4 [Fintype α] [Nonempty Ω] {Y:Ω → α} (h: ∀ a, degMinpoly (fun ω => Y ω = a) = 1/Fintype.card α) :
    H Y = Real.log (Fintype.card α) := by
  rw [log83]
  simp only [h, one_div, Real.log_inv, neg_neg]
  exact cardEqC _
/-- 用H Y+H Z控制H -/
theorem addBd24 (Y:Ω → α) (Z:Ω → β):H (fun ω => (Y ω, Z ω)) ≤ H Y+H Z := by
  have := univImLe Y Z
  rw [negLog2] at this; linarith
/-- 逐项，把联合H分解为两项和 -/
theorem add173 {Y:Ω → α} {Z:Ω → β} (h: ∀ a b, degMinpoly (fun ω => Y ω = a ∧ Z ω = b) =
    degMinpoly (fun ω => Y ω = a)*degMinpoly fun ω => Z ω = b):H (fun ω => (Y ω, Z ω)) = H Y+H Z := by
  rw [log83, log83 Y, log83 Z, ← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [Prod.mk.injEq]
  rw [h, Real.log_mul (valPosLt Y ω).ne' (valPosLt Z ω).ne', neg_add]
/-- 用对数控制negLog2 Y Z -/
theorem binBd4 (Y:Ω → α) (Z:Ω → β) (f:β → α) (s:Finset α) (hs: ∀ ω, Y ω ∈ s) :
    negLog2 Y Z ≤ Real.binEntropy (degMinpoly fun ω => Y ω ≠ f (Z ω)) +
      (degMinpoly fun ω => Y ω ≠ f (Z ω))*Real.log s.card := binBd8 Y Z f s hs
end ContDifferentiable
end APF
end
end

/- P.M99147 -/
section
open scoped BigOperators
noncomputable section
namespace APF.ContDifferentiable
variable {Ω α β:Type*} [Fintype Ω]
/-- 逐点得degMinpoly p=degMinpoly q -/
private theorem propextSmEq {p q:Ω → Prop} (h: ∀ ω, p ω ↔ q ω):degMinpoly p = degMinpoly q :=
  congrArg degMinpoly (funext fun ω => propext (h ω))
/-- 化简得0<degMinpoly p -/
private theorem valuePos_22P979 {p:Ω → Prop} {ω:Ω} (h:p ω):0 < degMinpoly p :=
  div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨ω, by simpa using h⟩))
    (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨ω⟩))
/-- 化简得degMinpoly p=0 -/
private theorem valEqZero213 {p:Ω → Prop} (h: ∀ ω, ¬p ω):degMinpoly p = 0 := by
  simp [degMinpoly, h]
/-- 逐项，将商展开为有限和 -/
private theorem cardEqSum_3P979 (Y:Ω → α) (g:α → ℝ) {s:Finset α} (hs: ∀ ω, Y ω ∈ s) :
    (∑ ω, g (Y ω))/Fintype.card Ω = ∑ a ∈ s, degMinpoly (fun ω => Y ω = a)*g a := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := Y) (t := s) fun ω _ => hs ω, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => g a) fun ω hω => by rw [(Finset.mem_filter.1 hω).2],
    Finset.sum_const, nsmul_eq_mul, degMinpoly, div_mul_eq_mul_div]
/-- 化简证有限和为一 -/
private theorem iccEqW [Nonempty Ω] (Y:Ω → α) {s:Finset α} (hs: ∀ ω, Y ω ∈ s) :
    ∑ a ∈ s, degMinpoly (fun ω => Y ω = a) = 1 := by
  simpa using (cardEqSum_3P979 Y (fun _ => 1) hs).symm
/-- 反证证p对差的封闭性 -/
private theorem pId8 {p q:ℝ} (hp:0 ≤ p) (hq:0 ≤ q) (h:0 < p → 0 < q) :
    p*(Real.log q-Real.log p) ≤ q-p ∧ (p*(Real.log q-Real.log p) = q-p → p = q) := by
  rcases hp.eq_or_lt with rfl | hp
  · exact ⟨by simpa using hq, fun e => by simpa using e⟩
  have ratio := div_pos (h hp) hp
  have e:q-p = p*(q/p-1) := by field_simp
  rw [← Real.log_div (h hp).ne' hp.ne', e]
  refine ⟨mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ratio) hp.le, fun eq => ?_⟩
  by_contra ne
  have ne':q/p ≠ 1 := fun one => ne ((div_eq_one_iff_eq hp.ne').1 one).symm
  exact (Real.log_lt_sub_one_of_pos ratio ne').ne (mul_left_cancel₀ hp.ne' eq)
/-- 反证，将degMinpoly值化为q a -/
theorem posNeMem [Nonempty Ω] (Y:Ω → α) (q:α → ℝ) (hq: ∀ ω, 0 < q (Y ω)) (s:Finset α)
    (hs: ∀ ω, Y ω ∈ s) (h0: ∀ a ∈ s, 0 ≤ q a) (h1: ∑ a ∈ s, q a = 1)
    (e:H Y = (∑ ω, -Real.log (q (Y ω)))/Fintype.card Ω): ∀ a ∈ s, degMinpoly (fun ω => Y ω = a) = q a := by
  have pos: ∀ a, 0 < degMinpoly (fun ω => Y ω = a) → 0 < q a := fun a ha => by
    by_contra h
    exact ha.ne' (valEqZero213 fun ω e => h (e ▸ hq ω))
  have term := fun a ha => pId8 (valNonneg6 fun ω => Y ω = a) (h0 a ha) (pos a)
  rw [log25, cardEqSum_3P979 Y (fun a => -Real.log (degMinpoly fun ω => Y ω = a)) hs,
    cardEqSum_3P979 Y (fun a => -Real.log (q a)) hs] at e
  have total: ∑ a ∈ s, degMinpoly (fun ω => Y ω = a)*(Real.log (q a)-Real.log (degMinpoly fun ω => Y ω = a)) =
      ∑ a ∈ s, (q a-degMinpoly fun ω => Y ω = a) := by
    simp only [mul_neg, Finset.sum_neg_distrib, neg_inj] at e
    simp only [mul_sub, Finset.sum_sub_distrib, e, h1, iccEqW Y hs, sub_self]
  exact fun a ha => (term a ha).2 ((Finset.sum_eq_sum_iff_of_le fun a ha => (term a ha).1).1 total a ha)
/-- 将degMinpoly化为积 -/
theorem mul311 {Y:Ω → α} {Z:Ω → β} (h:H (fun ω => (Y ω, Z ω)) = H Y+H Z) (a:α) (b:β) :
    degMinpoly (fun ω => Y ω = a ∧ Z ω = b) = degMinpoly (fun ω => Y ω = a)*degMinpoly fun ω => Z ω = b := by
  classical
  rcases isEmpty_or_nonempty Ω with mvPowerSeriesPderiv | mvPowerSeriesPderiv
  · simp [degMinpoly]
  have hY: ∀ ω, Y ω ∈ insert a (Finset.univ.image Y) := fun ω => by simp
  have hZImpl: ∀ ω, Z ω ∈ insert b (Finset.univ.image Z) := fun ω => by simp
  have hValPos11: ∀ ω, 0 < degMinpoly fun ω' => Y ω' = Y ω := fun ω => valuePos_22P979 (ω := ω) rfl
  have hValPos15: ∀ ω, 0 < degMinpoly fun ω' => Z ω' = Z ω := fun ω => valuePos_22P979 (ω := ω) rfl
  rw [propextSmEq (q := fun ω => (Y ω, Z ω) = (a, b)) fun _ => Prod.mk_inj.symm]
  refine posNeMem (fun ω => (Y ω, Z ω)) (fun c => degMinpoly (fun ω => Y ω = c.1)*degMinpoly fun ω => Z ω = c.2)
    (fun ω => mul_pos (hValPos11 ω) (hValPos15 ω)) _ (fun ω => Finset.mk_mem_product (hY ω) (hZImpl ω))
    (fun _ _ => mul_nonneg (valNonneg6 _) (valNonneg6 _)) ?_ ?_ (a, b) (by simp)
  · rw [Finset.sum_product' (f := fun a b => degMinpoly (fun ω => Y ω = a)*degMinpoly fun ω => Z ω = b), ← Finset.sum_mul_sum,
      iccEqW Y hY, iccEqW Z hZImpl, one_mul]
  · simp only [fun ω => Real.log_mul (hValPos11 ω).ne' (hValPos15 ω).ne', neg_add, Finset.sum_add_distrib, add_div]
    rw [h, log25 Y, log25 Z]
end APF.ContDifferentiable
end
end

/- P.M53102 -/
section
open Filter Topology Finset
noncomputable section
namespace APF.ClassWarn
open ContDifferentiable
variable {Ω Ω' α β ι:Type*} [Fintype Ω] [Fintype Ω']
/-- 将degMinpoly写成基数比 -/
theorem inl3 (p:Ω → Prop) [DecidablePred p]:degMinpoly p = #(univ.filter p)/Fintype.card Ω := by
  unfold degMinpoly; congr
/-- 逐点得degMinpoly p=degMinpoly q -/
theorem propextSmEq {p q:Ω → Prop} (h: ∀ ω, p ω ↔ q ω):degMinpoly p = degMinpoly q :=
  congrArg degMinpoly (funext fun ω => propext (h ω))
/-- 比较degMinpoly在p和q处 -/
theorem mesSmLe {p q:Ω → Prop} (h: ∀ ω, p ω → q ω):degMinpoly p ≤ degMinpoly q := by
  classical
  rw [inl3, inl3]
  gcongr
  exact h _
/-- 用和式控制degMinpoly -/
theorem sumBd4 (s:Finset ι) (p:ι → Ω → Prop):degMinpoly (fun ω => ∃ i ∈ s, p i ω) ≤ ∑ i ∈ s, degMinpoly (p i) := by
  classical
  simp only [inl3, ← sum_div]
  have:(univ.filter fun ω => ∃ i ∈ s, p i ω) = s.biUnion fun i => univ.filter (p i) := by
    ext ω; simp
  rw [this]
  gcongr
  exact_mod_cast card_biUnion_le
/-- 将degMinpoly值化为degMinpoly p -/
theorem inlCongrGt (e:Ω ≃ Ω') (p:Ω' → Prop):degMinpoly (fun ω => p (e ω)) = degMinpoly p := by
  classical
  rw [inl3, inl3, Fintype.card_congr e]
  congr 2
  exact card_equiv e (by simp)
/-- 逐项，将degMinpoly展开为求和 -/
theorem sum322 [Fintype β] (A:Ω → β) (p:β → Prop) [DecidablePred p] :
    degMinpoly (fun ω => p (A ω)) = ∑ b with p b, degMinpoly fun ω => A ω = b := by
  classical
  simp only [inl3, ← sum_div]
  congr 1
  rw [card_eq_sum_card_fiberwise (f := A) (t := univ.filter p) (fun ω hω => by simpa using hω), Nat.cast_sum]
  refine sum_congr rfl fun b hb => ?_
  congr 2
  ext ω
  simpa using fun h:A ω = b => h ▸ (mem_filter.1 hb).2
/-- 用外延性，将degMinpoly化为商 -/
theorem card89 (dim29:Ω):degMinpoly (fun ω => ω = dim29) = 1/Fintype.card Ω := by
  classical
  have:(univ.filter fun ω => ω = dim29) = {dim29} := by ext ω; simp
  rw [inl3, this, card_singleton, Nat.cast_one]
/-- 将degMinpoly值化为degMinpoly p -/
theorem fibInlGt {G G':Type*} [AddGroup G] [AddGroup G'] [Fintype G] [Fintype G'] (f:G →+ G')
    (hf:Function.Surjective f) (p:G' → Prop):degMinpoly (fun a => p (f a)) = degMinpoly p := by
  classical
  have fib: ∀ b, degMinpoly (fun a => f a = b) = degMinpoly fun a => f a = 0 := fun b => by
    rw [inl3, inl3, AddMonoidHom.card_fiber_eq_of_mem_range f (hf b) (hf 0)]
  have one:(1:ℝ) = Fintype.card G'*degMinpoly fun a => f a = 0 := by
    have := sum322 f fun _ => True
    simp only [fib, filter_true, sum_const, card_univ, nsmul_eq_mul] at this
    rw [← this, inl3]
    simp
  have pos:(Fintype.card G':ℝ) ≠ 0 := by simp
  rw [sum322, inl3 p]
  simp only [fib, sum_const, nsmul_eq_mul]
  rw [eq_div_iff pos, mul_assoc, mul_comm _ (Fintype.card G':ℝ), ← one, mul_one]
/-- 将degMinpoly展开为连乘 -/
theorem prod20 [Fintype ι] [DecidableEq ι] [Fintype α] (p:ι → α → Prop) :
    degMinpoly (fun a:ι → α => ∀ i, p i (a i)) = ∏ i, degMinpoly (p i) := by
  classical
  have:(univ.filter fun a:ι → α => ∀ i, p i (a i)) = Fintype.piFinset fun i => univ.filter (p i) := by
    ext a; simp
  simp only [inl3, this, Fintype.card_piFinset, prod_div_distrib]
  simp
/-- 将H Y展开为有限和 -/
theorem negLog3 (Y:Ω → α) (s:Finset α) (hs: ∀ ω, Y ω ∈ s) :
    H Y = ∑ a ∈ s, Real.negMulLog (degMinpoly fun ω => Y ω = a) := by
  classical
  unfold H
  refine sum_subset (fun a ha => ?_) fun a _ ha => ?_
  · obtain ⟨ω, -, rfl⟩ := mem_image.1 (by convert ha)
    exact hs ω
  · have:(univ.filter fun ω => Y ω = a) = ∅ := filter_eq_empty_iff.2 fun ω _ e => ha (by simp [← e])
    simp [inl3, this]
/-- 由negLog3推得tendstoGtTop18 -/
theorem tendstoGtTop18 [Fintype β] {Θ:ℕ → Type*} [∀ k, Fintype (Θ k)] (A: ∀ k, Θ k → β)
    (h: ∀ b, Tendsto (fun k => degMinpoly fun ω => A k ω = b) atTop (𝓝 (1/Fintype.card β))) (φ:β → α) :
    Tendsto (fun k => H fun ω => φ (A k ω)) atTop (𝓝 (H φ)) := by
  classical
  have mem: ∀ b, φ b ∈ univ.image φ := fun b => mem_image_of_mem _ (mem_univ b)
  simp only [negLog3 φ _ mem, fun k => negLog3 (fun ω => φ (A k ω)) _ fun ω => mem _]
  refine tendsto_finsetSum _ fun a _ => (Real.continuous_negMulLog.tendsto _).comp ?_
  simp only [fun k => sum322 (A k) fun b => φ b = a]
  rw [sum322 (fun b:β => b) fun b => φ b = a]
  simp only [card89]
  exact tendsto_finsetSum _ fun b _ => h b
/-- 选取置换控制degMinpoly -/
theorem sum118 [Fintype β] (f f':Ω → β): ∃ e:Equiv.Perm Ω,
    degMinpoly (fun ω => f' (e ω) ≠ f ω) ≤ ∑ b, |degMinpoly (fun ω => f ω = b)-degMinpoly fun ω => f' ω = b| := by
  classical
  have sub: ∀ (g:Ω → β) (b:β) (n:ℕ), n ≤ #(univ.filter fun ω => g ω = b) →
      ∃ s:Finset Ω, (∀ ω ∈ s, g ω = b) ∧ #s = n := fun g b n hn =>
    let ⟨s, hs, hc⟩ := exists_subset_card_eq hn
    ⟨s, fun ω hω => (mem_filter.1 (hs hω)).2, hc⟩
  set c:β → ℕ := fun b => #(univ.filter fun ω => f ω = b)
  set c':β → ℕ := fun b => #(univ.filter fun ω => f' ω = b)
  choose s hs hc using fun b => sub f b (min (c b) (c' b)) (min_le_left _ _)
  choose s' hs' hc' using fun b => sub f' b (min (c b) (c' b)) (min_le_right _ _)
  have fib: ∀ (g:Ω → β) (s:β → Finset Ω), (∀ b, ∀ ω ∈ s b, g ω = b) → ∀ b,
      Fintype.card {x:{ω // ω ∈ s (g ω)} // g x = b} = #(s b) := fun g s hs b => by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun x => ⟨x.1.1, by have := x.1.2; rwa [x.2] at this⟩,
      fun y => ⟨⟨y.1, by rw [hs b y.1 y.2]; exact y.2⟩, hs b y.1 y.2⟩, fun _ => rfl, fun _ => rfl⟩
  let e₀:{ω // ω ∈ s (f ω)} ≃ {ω // ω ∈ s' (f' ω)} :=
    Equiv.ofFiberEquiv (f := fun x => f x) (g := fun x => f' x) fun b =>
      Fintype.equivOfCardEq (by rw [fib f s hs, fib f' s' hs', hc, hc'])
  refine ⟨e₀.extendSubtype, (mesSmLe (q := fun ω => ∃ b ∈ univ, f ω = b ∧ ω ∉ s b) fun ω hω => ?_).trans
    ((sumBd4 _ _).trans (sum_le_sum fun b _ => ?_))⟩
  · refine ⟨f ω, mem_univ _, rfl, fun mem => hω ?_⟩
    rw [e₀.extendSubtype_apply_of_mem ω mem]
    exact Equiv.ofFiberEquiv_map (f := fun x:{ω // ω ∈ s (f ω)} => f x)
      (g := fun x:{ω // ω ∈ s' (f' ω)} => f' x) _ ⟨ω, mem⟩
  · have:(univ.filter fun ω => f ω = b ∧ ω ∉ s b) = (univ.filter fun ω => f ω = b) \ s b := by
      ext ω; simp
    rw [inl3, inl3, inl3, this, card_sdiff_of_subset fun ω hω => by simpa using hs b ω hω, hc, ← sub_div,
      abs_div, Nat.abs_cast, Nat.cast_sub (min_le_left _ _), Nat.cast_min]
    gcongr
    change (c b:ℝ)-min (c b:ℝ) (c' b) ≤ |(c b:ℝ)-c' b|
    rcases le_total (c b:ℝ) (c' b) with h | h
    · simp [h]
    · rw [min_eq_right h]; exact le_abs_self _
/-- 选取δ控制negLog2 Y Z -/
theorem exContCont (n:ℕ) {ε:ℝ} (hε:0 < ε): ∃ δ > 0, ∀ {Ω α:Type} [Fintype Ω] (Y Z:Ω → α)
    (s:Finset α), #s ≤ n → (∀ ω, Y ω ∈ s) → degMinpoly (fun ω => Y ω ≠ Z ω) ≤ δ → negLog2 Y Z ≤ ε := by
  have cont:Continuous fun p:ℝ => Real.binEntropy p+p*Real.log n := by
    have := Real.binEntropy_continuous
    fun_prop
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 cont 0 ε hε
  refine ⟨δ/2, half_pos hδ, fun Y Z s hn hs hp => (binBd4 Y Z id s hs).trans ?_⟩
  have h₀ := valNonneg6 fun ω => Y ω ≠ Z ω
  have := h (degMinpoly fun ω => Y ω ≠ Z ω) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg h₀]; linarith)
  simp only [Real.binEntropy_zero, zero_mul, add_zero, Real.dist_eq, sub_zero] at this
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ h₀)) ((le_abs_self _).trans this.le)
  rcases (#s).eq_zero_or_pos with h0 | pos
  · simpa [h0] using Real.log_natCast_nonneg n
  · exact Real.log_le_log (by exact_mod_cast pos) (by exact_mod_cast hn)
end APF.ClassWarn
end
end

/- P.M64137 -/
section
open Finset MeasureTheory
open scoped BigOperators
namespace APF
/-- CoordAlph含大小及two_le -/
class CoordAlph (N:Type) where
  size:N → ℕ
  two_le: ∀ n, 2 ≤ size n
/-- 取BinIdx为ℕ -/
def BinIdx:Type := ℕ
/-- 赋予BinIdx可判等性 -/
instance:DecidableEq BinIdx := inferInstanceAs (DecidableEq ℕ)
/-- 为BinIdx给出CoordAlph -/
instance:CoordAlph BinIdx := ⟨fun _ => 2, fun _ => le_rfl⟩
/-- 取MAI为ℕ×ℕ -/
def MAI:Type := ℕ × ℕ
/-- 赋予MAI可判等性 -/
instance:DecidableEq MAI := inferInstanceAs (DecidableEq (ℕ × ℕ))
/-- 为MAI给出CoordAlph -/
instance:CoordAlph MAI := ⟨fun n => n.1+2, fun _ => Nat.le_add_left _ _⟩
variable (N:Type) [CoordAlph N] [DecidableEq N]
/-- 取各坐标有限集的乘积 -/
abbrev SampSpace:Type := (n:N) → Fin (CoordAlph.size n)
/-- 取值为Setoid (SampSpace N) -/
abbrev SampPart:Type := Setoid (SampSpace N)
variable {N}
/-- 赋予CoordAlph.size n非零性 -/
instance (n:N):NeZero (CoordAlph.size n) := ⟨by have := CoordAlph.two_le n; omega⟩
/-- 用核定义coordPart -/
abbrev coordPart (I:Finset N):SampPart N := Setoid.ker fun (ω:SampSpace N) (n:I) => ω n
/-- 用核定义outsidePartL -/
abbrev outsidePartL (I:Finset N):SampPart N := Setoid.ker fun (ω:SampSpace N) (n:{n // n ∉ I}) => ω n
/-- 要求coordPart I≤Y -/
def SampPart.IsSuppOn (Y:SampPart N) (I:Finset N):Prop := coordPart I ≤ Y
/-- 要求(coordPart I) (g ω) (g ω') -/
def Renaming (g:Equiv.Perm (SampSpace N)) (I:Finset N):Prop :=
  (∀ ω, (outsidePartL I) (g ω) ω) ∧ ∀ ω ω', (coordPart I) ω ω' → (coordPart I) (g ω) (g ω')
/-- 要求存在I使Renaming g I -/
def IsRenaming (g:Equiv.Perm (SampSpace N)):Prop := ∃ I, Renaming g I
/-- 取值为Setoid.comap g.symm Y -/
abbrev SampPart.move (g:Equiv.Perm (SampSpace N)) (Y:SampPart N):SampPart N := Setoid.comap g.symm Y
/-- 按条件分段定义extendZero -/
def extendZero (I:Finset N) (a:(n:I) → Fin (CoordAlph.size (n:N))):SampSpace N :=
  fun n => if h:n ∈ I then a ⟨n, h⟩ else 0
open Classical in
/-- 按各坐标字母数定义样本 -/
noncomputable def partEnt (I:Finset N) (Y:SampPart N):ℝ :=
  𝔼 a:(n:I) → Fin (CoordAlph.size (n:N)),
    -Real.log (dens (univ.filter fun b:(n:I) → Fin (CoordAlph.size (n:N)) =>
      Y (extendZero I a) (extendZero I b)):ℝ)
/-- 取各坐标有限集的乘积 -/
abbrev PathP (N:Type) [CoordAlph N]:Type := ℝ → Setoid ((n:N) → Fin (CoordAlph.size n))
namespace PathP
/-- 取restrict为x t⊔coordPart I -/
abbrev restrict (x:PathP N) (I:Finset N) (t:ℝ):SampPart N := x t ⊔ coordPart I
/-- 要求单调且像集有限 -/
structure IsFilOn (x:PathP N) (I:Finset N):Prop where
  mono:Monotone x
  finite:(Set.range x).Finite
  left: ∀ t, ∃ ε > 0, ∀ s ∈ Set.Ioc (t-ε) t, x s = x t
  low: ∃ t, x t = ⊥
  high: ∃ t, x t = ⊤
  pos: ∀ t, 0 < t → SampPart.IsSuppOn (x t) I
  neg: ∀ t, t ≤ 0 → x t = x.restrict I t ⊓ outsidePartL I
/-- 要求存在I使x.IsFilOn I -/
def FSF (x:PathP N):Prop := ∃ I, x.IsFilOn I
/-- 要求x.FSF∧∀t≤0,x t=⊥ -/
def IsNonnegativeFil (x:PathP N):Prop := x.FSF ∧ ∀ t ≤ 0, x t = ⊥
/-- 按条件分段定义F -/
noncomputable abbrev F (Y:SampPart N):PathP N := fun t => if t ≤ 0 then ⊥ else if t ≤ 1 then Y else ⊤
/-- 按条件分段定义negStep -/
noncomputable abbrev negStep (Y:SampPart N) (I:Finset N):PathP N :=
  fun t => if t ≤ -1 then ⊥ else if t ≤ 0 then Y ⊓ outsidePartL I else ⊤
/-- 取zero为F⊤ -/
noncomputable abbrev zero:PathP N := F ⊤
/-- 取dilate为x (t/ξ) -/
noncomputable abbrev dilate (ξ:ℝ) (x:PathP N):PathP N := fun t => x (t/ξ)
/-- 按条件分段定义add -/
noncomputable abbrev add (x x':PathP N):PathP N :=
  fun t => if t ≤ 0 then x t ⊔ x' t else x t ⊓ x' t
/-- 取值为SampPart.move g (x t) -/
abbrev move (g:Equiv.Perm (SampSpace N)) (x:PathP N):PathP N := fun t => SampPart.move g (x t)
/-- 按条件分段定义lift -/
noncomputable abbrev lift (ϱ:ℝ) (I:Finset N) (x:PathP N):PathP N :=
  fun t => if t ≤ 0 then x.restrict I (t-ϱ) ⊓ outsidePartL I else x.restrict I (t-ϱ)
/-- 限制两滤过在子集上的关系 -/
def OnChain (I:Finset N) (x x':PathP N):Prop :=
  x.IsFilOn I ∧ x'.IsFilOn I ∧ ∀ s t, x.restrict I s ≤ x'.restrict I t ∨ x'.restrict I t ≤ x.restrict I s
/-- 用上确界定义entQuantile -/
noncomputable def entQuantile (x:PathP N) (I:Finset N) (h:ℝ):ℝ :=
  sSup {t | h ≤ partEnt I (x.restrict I t)}
/-- 用积分定义entProfilePair -/
noncomputable def entProfilePair (I:Finset N) (x x':PathP N):ℝ :=
  ∫ h in (0:ℝ)..partEnt I (coordPart I), x.entQuantile I h*x'.entQuantile I h
/-- 取平方积分的平方根 -/
noncomputable def entropyDist (I:Finset N) (x x':PathP N):ℝ :=
  √(∫ h in (0:ℝ)..partEnt I (coordPart I), (x.entQuantile I h-x'.entQuantile I h)^2)
end PathP
/-- FCS含v及x -/
structure FCS (N:Type) [CoordAlph N] (ρ κ:Type) where
  v:Matrix ρ κ ℤ
  x:κ → PathP N
  β:κ → ℝ
namespace FCS
variable {ρ κ ρ' κ':Type}
/-- 要求逐行具备单位列 -/
def IsAdmissible [DecidableEq ρ] (Q:PathP N → Prop) (s:FCS N ρ κ):Prop :=
  (∀ i, Q (s.x i)) ∧ ∀ j, ∃ i, ∀ j', s.v j' i = if j' = j then 1 else 0
/-- 要求(s.x i).IsFilOn I -/
def IsSuppOn (s:FCS N ρ κ) (I:Finset N):Prop := ∀ i, (s.x i).IsFilOn I
/-- 按分块矩阵组合数据 -/
def blockTriangular (s:FCS N ρ κ) (u:Matrix ρ κ' ℤ) (s':FCS N ρ' κ'):FCS N (ρ ⊕ ρ') (κ ⊕ κ') :=
  ⟨Matrix.fromBlocks s.v u 0 s'.v, Sum.elim s.x s'.x, Sum.elim s.β s'.β⟩
/-- 取值为s.blockTriangular 0 s' -/
def directSum (s:FCS N ρ κ) (s':FCS N ρ' κ'):FCS N (ρ ⊕ ρ') (κ ⊕ κ') := s.blockTriangular 0 s'
/-- 给单位矩阵配标号与偏移 -/
def idSys [DecidableEq ρ] (x:ρ → PathP N) (β:ρ → ℝ):FCS N ρ ρ := ⟨1, x, β⟩
/-- 保留矩阵与偏移更换标号 -/
def mapLabels (f:PathP N → PathP N) (s:FCS N ρ κ):FCS N ρ κ := ⟨s.v, fun i => f (s.x i), s.β⟩
/-- 只更新各列偏移量 -/
def withShifts (s:FCS N ρ κ) (β:κ → ℝ):FCS N ρ κ := ⟨s.v, s.x, β⟩
/-- 同步伸缩标号与偏移量 -/
noncomputable def evalIff (ξ:ℝ) (s:FCS N ρ κ):FCS N ρ κ :=
  ⟨s.v, fun i => (s.x i).dilate ξ, fun i => ξ*s.β i⟩
/-- 缩放指定列并更新偏移 -/
def scaleColumn [DecidableEq κ] (s:FCS N ρ κ) (i:κ) (q:ℤ) (c:ℝ):FCS N ρ κ :=
  ⟨fun j i' => if i' = i then q*s.v j i' else s.v j i', s.x,
    fun i' => if i' = i then s.β i'+c else s.β i'⟩
/-- 组合FCS数据得到twoTest -/
def twoTest (x x':PathP N) (ϑ:ℝ):FCS N Unit Bool :=
  ⟨fun _ _ => 1, fun b => if b then x' else x, fun b => if b then ϑ else 0⟩
end FCS
/-- 定义实值泛函ColFunct -/
abbrev ColFunct (N:Type) [CoordAlph N]:Type 1 := ∀ {ρ κ:Type}, FCS N ρ κ → ℝ
/-- 要求组合nonneg与supp等条件 -/
structure IsRowAllocation {ρ κ:Type} [Fintype ρ] [Fintype κ] (v:Matrix ρ κ ℤ) (sh:κ → ℝ)
    (w:Matrix ρ κ ℝ):Prop where
  nonneg: ∀ j i, 0 ≤ w j i
  supp: ∀ j i, v j i = 0 → w j i = 0
  row: ∀ j, ∑ i, w j i = 1
  col: ∀ i, ∑ j, w j i = sh i
/-- 以对数和定义logEntropy -/
noncomputable def logEntropy {ρ κ:Type} [Fintype ρ] [Fintype κ] (v:Matrix ρ κ ℤ)
    (w:Matrix ρ κ ℝ):ℝ :=
  ∑ j, ∑ i, (w j i*Real.log |(v j i:ℝ)| + Real.negMulLog (w j i))
/-- 用J控制和 -/
def IsShiftSubgradient {ρ κ:Type} [Fintype κ] (J:ColFunct N) (s:FCS N ρ κ) (sh:κ → ℝ):Prop :=
  ∀ β, J s + ∑ i, sh i*(β i-s.β i) ≤ J (s.withShifts β)
/-- 要求ColumnAxioms含和及对角项 -/
structure ColumnAxioms (Q:PathP N → Prop) (f:ColFunct N):Prop where
  add: ∀ {ρ κ ρ' κ':Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] (s:FCS N ρ κ) (s':FCS N ρ' κ'), s.IsAdmissible Q → s'.IsAdmissible Q →
    f (s.directSum s') = f s+f s'
  diag: ∀ {ρ:Type} [Fintype ρ] [DecidableEq ρ] (x:ρ → PathP N) (β:ρ → ℝ), (∀ j, Q (x j)) →
    f (FCS.idSys x β) = ∑ j, β j
  mono: ∀ {ρ κ ρ' κ':Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] (s:FCS N ρ κ) (s':FCS N ρ' κ') (p:Matrix ρ' ρ ℤ) (p':Matrix ρ ρ' ℤ)
    (q:Matrix κ κ' ℤ), s.IsAdmissible Q → s'.IsAdmissible Q → p*p' = 1 → p'*p = 1 → s'.v = p*s.v*q →
    (∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) → f s' ≤ f s
  triangular: ∀ {ρ κ ρ' κ':Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] (s:FCS N ρ κ) (u:Matrix ρ κ' ℤ) (s':FCS N ρ' κ'), s.IsAdmissible Q → s'.IsAdmissible Q →
    (s.blockTriangular u s').IsAdmissible Q → f (s.directSum s') ≤ f (s.blockTriangular u s')
  move: ∀ {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s:FCS N ρ κ)
    (g:Equiv.Perm (SampSpace N)), s.IsAdmissible Q → IsRenaming g → f (s.mapLabels (PathP.move g)) = f s
  context: ∀ {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s:FCS N ρ κ) (I I':Finset N)
    (x':PathP N), s.IsAdmissible Q → s.IsSuppOn I → Q x' → x'.IsFilOn I' → Disjoint I I' →
    f (s.mapLabels fun x => x.add x') = f s
  raise: ∀ {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s:FCS N ρ κ) (c:ℝ),
    s.IsAdmissible Q → f (s.withShifts fun i => s.β i+c) = f s+Fintype.card ρ*c
/-- 要求PrAxioms含colFun及prime -/
structure PrAxioms (Q:PathP N → Prop) (J:ColFunct N) (Δ:ℕ → ColFunct N):Prop where
  colFun: ∀ ℓ, ℓ.Prime → ColumnAxioms Q (Δ ℓ)
  prime: ∀ ℓ:ℕ, ℓ.Prime → ∀ {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
    (s:FCS N ρ κ) (i:κ), s.IsAdmissible Q → (s.scaleColumn i ℓ 1).IsAdmissible Q → Δ ℓ (s.scaleColumn i ℓ 1) = Δ ℓ s
  le: ∀ ℓ:ℕ, ℓ.Prime → ∀ {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s:FCS N ρ κ),
    s.IsAdmissible Q → Δ ℓ s ≤ J s
  star: ∀ {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s:FCS N ρ κ), s.IsAdmissible Q →
    ∀ (P:Finset ℕ), (∀ ℓ ∈ P, ℓ.Prime) → ∀ ε > 0, ∃ sh w, IsShiftSubgradient J s sh ∧ IsRowAllocation s.v sh w ∧
      ∑ ℓ ∈ P, Real.log ℓ*(J s-Δ ℓ s) ≤ logEntropy s.v w+ε
/-- 用积分定义gsPosPart -/
noncomputable def gsPosPart (d ϑ:ℝ):ℝ :=
  ∫ z, max (d*z-ϑ) 0 ∂ProbabilityTheory.gaussianReal 0 1
/-- 要求GsAxioms含colFun及unit -/
structure GsAxioms (Q:PathP N → Prop) (J:ColFunct N) (Δ:ℕ → ColFunct N):Prop where
  colFun:ColumnAxioms Q J
  primeDefectAxioms:PrAxioms Q J Δ
  unit: ∀ {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] (s:FCS N ρ κ)
    (i:κ) (q:ℤ), q ≠ 0 → s.IsAdmissible Q → (s.scaleColumn i q 0).IsAdmissible Q → J (s.scaleColumn i q 0) = J s
  scale: ∀ {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s:FCS N ρ κ) (ξ:ℝ), 0 < ξ →
    s.IsAdmissible Q → J (s.evalIff ξ) = ξ*J s
  convex: ∀ {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s:FCS N ρ κ), s.IsAdmissible Q →
    ConvexOn ℝ Set.univ fun β => J (s.withShifts β)
  pair: ∀ (I:Finset N) (x x':PathP N) (ϑ:ℝ), Q x → Q x' → PathP.OnChain I x x' →
    J (FCS.twoTest x x' ϑ) = ϑ+gsPosPart (PathP.entropyDist I x x') ϑ
/-- 用real定义bivariateTail -/
noncomputable def bivariateTail (p q r a b:ℝ):ℝ :=
  ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)).real
    {z | a ≤ p*z.1 ∧ b ≤ q*z.1+r*z.2}
end APF
end

/- P.M61581 -/
section
open Finset
namespace APF.FlatR.EqEqRightSubtype
variable {X X' Z Z' G:Type*} [DecidableEq Z] [DecidableEq Z']
/-- 由image_image推得im5 -/
theorem im5 {s:Finset X} {f:X → Z} {f':X → Z'} (h: ∀ a ∈ s, ∀ b ∈ s, f a = f b ↔ f' a = f' b) :
    #(s.image f) = #(s.image f') := by
  classical
  have h₁: #((s.image fun a => (f a, f' a)).image Prod.fst) = #(s.image fun a => (f a, f' a)) := by
    refine card_image_of_injOn ?_
    simp only [coe_image]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
    exact Prod.ext e ((h a ha b hb).1 e)
  have h₂: #((s.image fun a => (f a, f' a)).image Prod.snd) = #(s.image fun a => (f a, f' a)) := by
    refine card_image_of_injOn ?_
    simp only [coe_image]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
    exact Prod.ext ((h a ha b hb).2 e) e
  rw [image_image] at h₁ h₂
  exact h₁.trans h₂.symm
variable [Fintype X] [Group G] [MulAction G X]
/-- 用L ω=L ω'刻画L -/
def AddSpace (G:Type*) [Group G] [MulAction G X] (L:X → Z):Prop :=
  ∀ (g:G) ω ω', L (g • ω) = L (g • ω') ↔ L ω = L ω'
/-- 用像定义detLogIff -/
def detLogIff (L L':X → Z) (z:Z):Finset Z := image L {ω | L' ω = z}
/-- 由detLogIff推得imActEq -/
theorem imActEq {L L':X → Z} (hL:AddSpace G L) (hL':AddSpace G L') (g:G) (ω:X) :
    #(detLogIff L L' (L' (g • ω))) = #(detLogIff L L' (L' ω)) := by
  classical
  have:({η | L' η = L' (g • ω)}:Finset X) = image (g • ·) {η | L' η = L' ω} := by
    ext η
    obtain ⟨η, rfl⟩ := MulAction.surjective g η
    simp [hL' g]
  rw [detLogIff, this, image_image]
  exact im5 fun a _ b _ => hL g a b
omit [Group G] [MulAction G X] in
/-- 将基数展开为有限和 -/
theorem univ42 {L L':X → Z} (h: ∀ ω ω', L ω = L ω' → L' ω = L' ω') :
    #(univ.image L) = ∑ z ∈ univ.image L', #(detLogIff L L' z) := by
  rw [← card_biUnion]
  · congr 1
    ext z
    simp only [detLogIff, mem_image, mem_biUnion, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨ω, e⟩ => ⟨_, ⟨ω, rfl⟩, ω, rfl, e⟩, fun ⟨_, _, ω, _, e⟩ => ⟨ω, e⟩⟩
  · intro z _ z' _ hNeA
    refine disjoint_left.2 fun y hy hy' => hNeA ?_
    simp only [detLogIff, mem_image, mem_filter, mem_univ, true_and] at hy hy'
    obtain ⟨ω, rfl, rfl⟩ := hy
    obtain ⟨ω', rfl, e⟩ := hy'
    exact h _ _ e.symm
omit [DecidableEq Z] in
/-- 选取函数φ控制φ z -/
theorem evalEqPoly5 (s:Finset Z): ∃ φ:Z → ℕ, Set.InjOn φ s ∧ ∀ z ∈ s, φ z < #s := by
  classical
  refine ⟨fun z => if hz:z ∈ s then s.equivFin ⟨z, hz⟩ else 0, fun z hz z' hz' e => ?_, fun z hz => by simp [hz]⟩
  simp only [mem_coe.1 hz, mem_coe.1 hz', dite_true] at e
  simpa using s.equivFin.injective (Fin.ext e)
variable [MulAction.IsPretransitive G X] [Nonempty X]
/-- 逐项证使基数与乘n的积相等 -/
theorem univIff {L L':X → Z} (hL:AddSpace G L) (hL':AddSpace G L')
    (h: ∀ ω ω', L ω = L ω' → L' ω = L' ω') :
    ∃ (n:ℕ) (f:X → Fin n), #(univ.image L) = n * #(univ.image L') ∧
      ∀ ω ω', L ω = L ω' ↔ L' ω = L' ω' ∧ f ω = f ω' := by
  obtain ⟨dim29⟩ := ‹Nonempty X›
  have hn (ω:X): #(detLogIff L L' (L' ω)) = #(detLogIff L L' (L' dim29)) := by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G dim29 ω
    exact imActEq hL hL' g dim29
  have hmem {ω ω':X} (e:L' ω = L' ω'):L ω ∈ detLogIff L L' (L' ω') := mem_image_of_mem _ (by simpa using e)
  choose φ hφ hlt using fun z => evalEqPoly5 (detLogIff L L' z)
  refine ⟨#(detLogIff L L' (L' dim29)), fun ω => ⟨φ (L' ω) (L ω), hn ω ▸ hlt _ _ (hmem rfl)⟩, ?_, fun ω ω' => ?_⟩
  · rw [univ42 h, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨ω, -, rfl⟩ := mem_image.1 hz
    exact hn ω
  · rw [Fin.mk.injEq]
    refine ⟨fun e => ⟨h _ _ e, by rw [h _ _ e, e]⟩, fun ⟨e', e⟩ => ?_⟩
    rw [e'] at e
    exact hφ _ (hmem e') (hmem rfl) e
/-- 使基数与乘n i的积相等 -/
theorem derE {q:ℕ} (L:Fin (q+1) → X → Z) (hL: ∀ m, AddSpace G (L m))
    (h: ∀ (i:Fin q) ω ω', L i.castSucc ω = L i.castSucc ω' → L i.succ ω = L i.succ ω')
    (h0:Function.Injective (L 0)) (hq: ∀ ω ω', L (Fin.last q) ω = L (Fin.last q) ω') :
    ∃ (n:Fin q → ℕ) (e:X ≃ ∀ i, Fin (n i)),
      (∀ i, #(univ.image (L i.castSucc)) = n i * #(univ.image (L i.succ))) ∧
      ∀ m ω ω', L m ω = L m ω' ↔ ∀ i:Fin q, m ≤ i.castSucc → e ω i = e ω' i := by
  classical
  choose n f hn hf using fun i:Fin q => univIff (hL i.castSucc) (hL i.succ) (h i)
  have hle (i i':Fin q):i.castSucc ≤ i'.castSucc ↔ i' = i ∨ i.succ ≤ i'.castSucc := by
    simp only [Fin.le_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    omega
  have hlast (i:Fin q): ¬ Fin.last q ≤ i.castSucc := (Fin.castSucc_lt_last i).not_ge
  have hlab (ω ω':X) (m):L m ω = L m ω' ↔ ∀ i:Fin q, m ≤ i.castSucc → f i ω = f i ω' := by
    induction m using Fin.reverseInduction with
    | last => simp [hq ω ω', hlast]
    | cast i ih => simp only [hf, ih, hle, or_imp, forall_and, forall_eq, and_comm]
  have hcard (m): #(univ.image (L m)) = ∏ i with m ≤ i.castSucc, n i := by
    induction m using Fin.reverseInduction with
    | last =>
      obtain ⟨dim29⟩ := ‹Nonempty X›
      rw [filter_false_of_mem fun i _ => hlast i, prod_empty, funext fun ω => hq ω dim29, image_const univ_nonempty,
        card_singleton]
    | cast i ih =>
      have:univ.filter (fun i':Fin q => i.castSucc ≤ i'.castSucc) =
          insert i (univ.filter fun i':Fin q => i.succ ≤ i'.castSucc) := by
        ext i'
        simp only [mem_filter, mem_univ, true_and, mem_insert, hle]
      rw [hn, ih, this, prod_insert (by simp)]
  have hbij:Function.Bijective fun ω i => f i ω := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun ω ω' e => h0 ((hlab ω ω' 0).2 fun i _ => congrFun e i), ?_⟩
    rw [← card_univ, ← card_image_of_injective univ h0, hcard]
    simp
  exact ⟨n, Equiv.ofBijective _ hbij, hn, fun m ω ω' => hlab ω ω' m⟩
end APF.FlatR.EqEqRightSubtype
end

/- P.M77786 -/
section
open Finset
namespace APF.FlatR.EqEqRightSubtype
variable {K A B:Type*} [Fintype K] [Fintype A] [DecidableEq A] {k:ℕ}
/-- 将基数写作k值 -/
def AbCast (k:ℕ) (ω:K → A):Prop := ∀ a, #{i | ω i = a}*Fintype.card A = k
omit [Fintype A] in
/-- 化简证明cardEquivEq -/
theorem cardEquivEq (ω:K → A) (σ:Equiv.Perm K) (a:A): #{i | ω (σ i) = a} = #{i | ω i = a} :=
  card_equiv σ (by simp)
/-- 改写传递AbCast条件 -/
theorem AbCast.putGt {ω:K → A} (h:AbCast k ω) (σ:Equiv.Perm K):AbCast k fun i => ω (σ i) :=
  fun a => by rw [cardEquivEq, h a]
/-- 化简传递AbCast条件 -/
theorem AbCast.equivEqSymmApplyGt {ω:K → A} (h:AbCast k ω) (τ:Equiv.Perm A):AbCast k fun i => τ (ω i) :=
  fun a => by simpa only [Equiv.eq_symm_apply] using h (τ.symm a)
/-- 选取置换使ω (σ i)=ω' i -/
theorem AbCast.atTop2 {ω ω':K → A} (h:AbCast k ω) (h':AbCast k ω') :
    ∃ σ:Equiv.Perm K, ∀ i, ω (σ i) = ω' i := by
  have hc (a:A):Fintype.card {i // ω' i = a} = Fintype.card {i // ω i = a} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact Nat.eq_of_mul_eq_mul_right (Fintype.card_pos_iff.2 ⟨a⟩) ((h' a).trans (h a).symm)
  exact ⟨Equiv.ofFiberEquiv fun a => Fintype.equivOfCardEq (hc a), Equiv.ofFiberEquiv_map _⟩
/-- 选取函数ω满足AbCast -/
theorem exCard {m:ℕ} (hk:Fintype.card K = m*Fintype.card A) :
    ∃ ω:K → A, AbCast (Fintype.card K) ω := by
  classical
  let e:K ≃ Fin m × A := Fintype.equivOfCardEq (by simp [hk])
  refine ⟨fun i => (e i).2, fun a => ?_⟩
  have: #{i | (e i).2 = a} = #((univ:Finset (Fin m)) ×ˢ ({a}:Finset A)) :=
    card_equiv e fun i => by simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton]
  simp [this, hk]
/-- 由sum_fiberwise推得sumEqMat -/
theorem AbCast.sumEqMat {R:Type*} [CommSemiring R] {ω:K → A} (h:AbCast k ω) (f:A → R) :
    (∑ i, f (ω i))*Fintype.card A = k * ∑ a, f a := by
  rw [← sum_fiberwise univ ω, Finset.sum_mul, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_congr rfl (g := fun _ => f a) fun i hi => by rw [(mem_filter.1 hi).2], sum_const, nsmul_eq_mul, ← h a]
  push_cast
  ring
/-- 化简传递AbCast条件 -/
theorem AbCast.map [Nonempty A] [Fintype B] [DecidableEq B] {ω:K → A} (h:AbCast k ω) {r:A → B}
    (hr:AbCast (Fintype.card A) r):AbCast k fun i => r (ω i) := fun b => by
  have h₁ := h.sumEqMat fun a => if r a = b then 1 else 0
  simp only [sum_boole, Nat.cast_id] at h₁
  refine Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := A)) ?_
  rw [mul_right_comm, h₁, mul_assoc, hr b]
/-- 逐项得AbCast (Fintype.card K) r -/
theorem card94 {r:K → A} (h: ∀ a a', #{i | r i = a} = #{i | r i = a'}) :
    AbCast (Fintype.card K) r := fun a => by
  rw [← card_univ (α := K), card_eq_sum_card_fiberwise (f := r) (s := univ) (t := univ) (by simp),
    sum_congr rfl fun a' _ => h a' a, sum_const, card_univ, smul_eq_mul, mul_comm]
/-- 构造AbCast所需见证 -/
theorem cardA57 {N:Type*} [DecidableEq N] {I J:Finset N} (h:I ⊆ J) (X:N → Type*)
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] :
    AbCast (Fintype.card ((n:J) → X n)) fun (b:(n:J) → X n) (n:I) => b ⟨n, h n.2⟩ := by
  let put (a:(n:I) → X n) (b:(n:J) → X n):(n:J) → X n :=
    fun n => if hn:n.1 ∈ I then a ⟨n, hn⟩ else b n
  have hres (a b):(fun n:I => put a b ⟨n, h n.2⟩) = a := funext fun n => dite_eq_left n.2
  have hPutE (a' b):put (fun n:I => b ⟨n, h n.2⟩) (put a' b) = b := funext fun n => by
    by_cases hn:n.1 ∈ I <;> simp [put, hn]
  refine card94 fun a a' => card_nbij' (put a') (put a) ?_ ?_ ?_ ?_
  · exact fun b _ => by simpa using hres a' b
  · exact fun b _ => by simpa using hres a b
  · intro b hb
    obtain rfl:_ = a := by simpa using hb
    exact hPutE a' b
  · intro b hb
    obtain rfl:_ = a' := by simpa using hb
    exact hPutE a b
end APF.FlatR.EqEqRightSubtype
end

/- P.M71497 -/
section
open Finset
open scoped Nat BigOperators
namespace APF.FlatR.EqEqRightSubtype
variable {K A B:Type*} [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A] [DecidableEq B] {k m:ℕ}
/-- 验证AbCast给出谓词可判定性 -/
instance:DecidablePred (AbCast k:(K → A) → Prop) := fun _ => Fintype.decidableForallFintype
/-- 用条件集定义unifEqRoot -/
def unifEqRoot (K A:Type*) [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A] (k:ℕ):Finset (K → A) :=
  {ω | AbCast k ω}
/-- 化简证属于unifEqRoot的判据 -/
theorem iffStirling {ω:K → A}:ω ∈ unifEqRoot K A k ↔ AbCast k ω := by simp [unifEqRoot]
/-- 用和控制Real.log m ! -/
theorem logBd38 (hm:m ≠ 0):Real.log m ! ≤ m*Real.log m-m+(1+Real.log m) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have h₁:Stirling.stirlingSeq n.succ ≤ Real.exp 1 / √2 :=
    (Stirling.stirlingSeq'_antitone n.zero_le).trans_eq Stirling.stirlingSeq_one
  have h₂ := Real.log_le_log (Stirling.stirlingSeq'_pos n) h₁
  have hn:(0:ℝ) < n.succ := Nat.cast_pos.2 n.succ_pos
  rw [Stirling.log_stirlingSeq_formula, Real.log_div hn.ne' (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_sqrt (by positivity), Real.log_mul (by positivity) hn.ne',
    Real.log_exp] at h₂
  have h₃ := Real.log_natCast_nonneg n.succ
  linarith
/-- 推出k*Real.log k-k≤Real.log k ! -/
theorem logBd228 (hk:k ≠ 0):k*Real.log k-k ≤ Real.log k ! := by
  have h₁ := Stirling.le_log_factorial_stirling hk
  have h₂ := Real.log_natCast_nonneg k
  have h₃:0 ≤ Real.log (2*Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  linarith
/-- 用积控制(Fintype.card K)! -/
theorem cardBd178 (hk:Fintype.card K = m*Fintype.card A) :
    (Fintype.card K)! ≤ m ! ^ Fintype.card A * #(unifEqRoot K A (Fintype.card K)) := by
  obtain ⟨ω, hω⟩ := exCard hk
  have hstab: #{g:Equiv.Perm K | ω ∘ g = ω} = m ! ^ Fintype.card A := by
    rw [← Fintype.card_subtype, DomMulAct.stabilizer_card, ← card_univ, ← prod_const]
    refine prod_congr rfl fun a _ => ?_
    rw [Fintype.card_subtype, Nat.eq_of_mul_eq_mul_right (Fintype.card_pos_iff.2 ⟨a⟩) ((hω a).trans hk)]
  rw [← Fintype.card_perm, ← card_univ]
  refine card_le_mul_card_image_of_maps_to (f := fun g:Equiv.Perm K => ω ∘ g)
    (fun g _ => iffStirling.2 (hω.putGt g)) _ fun ω' hSc4 => ?_
  obtain ⟨σ, hσ⟩ := hω.atTop2 (iffStirling.1 hSc4)
  rw [← hstab]
  refine (card_equiv (Equiv.mulRight σ⁻¹) fun g => ?_).le
  simp only [mem_filter, mem_univ, true_and, Equiv.coe_mulRight, funext_iff, Function.comp_apply, ← hσ]
  exact σ.forall_congr (by simp)
/-- 用对数控制差 -/
theorem cardLeLog2 [Nonempty A] (hm:m ≠ 0) (hk:Fintype.card K = m*Fintype.card A) :
    Fintype.card K*Real.log (Fintype.card A)-Fintype.card A*(1+Real.log m) ≤
      Real.log #(unifEqRoot K A (Fintype.card K)) := by
  have hA:Fintype.card A ≠ 0 := Fintype.card_ne_zero
  obtain ⟨ω, hω⟩ := exCard hk
  have hW:(0:ℝ) < #(unifEqRoot K A (Fintype.card K)) := Nat.cast_pos.2 (card_pos.2 ⟨ω, iffStirling.2 hω⟩)
  have h₁ := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 (cardBd178 hk))
  rw [Nat.cast_mul, Real.log_mul (by positivity) hW.ne', Nat.cast_pow, Real.log_pow] at h₁
  have h₂ := logBd228 (k := Fintype.card K) (hk ▸ mul_ne_zero hm hA)
  have h₃ := mul_le_mul_of_nonneg_left (logBd38 hm) (Nat.cast_nonneg (α := ℝ) (Fintype.card A))
  have h₄:(Fintype.card K:ℝ) = m*Fintype.card A := by exact_mod_cast hk
  have h₅:Real.log (Fintype.card K) = Real.log m+Real.log (Fintype.card A) := by
    rw [h₄, Real.log_mul (Nat.cast_ne_zero.2 hm) (Nat.cast_ne_zero.2 hA)]
  rw [h₅] at h₂
  rw [h₄] at h₂ ⊢
  linarith
omit [DecidableEq A] in
/-- 将基数展开为连乘 -/
theorem prod181 (c:A → B) (ω:K → A) :
    #{ω':K → A | c ∘ ω' = c ∘ ω} = ∏ i, #{b | c b = c (ω i)} := by
  rw [← Fintype.card_piFinset]
  congr 1
  ext ω'
  simp [funext_iff]
/-- 换指标，将基数展开为连乘 -/
theorem prod60 (c:A → B) {ω ω':K → A} (h:AbCast k ω) (h':AbCast k ω') :
    #{η:K → A | c ∘ η = c ∘ ω'} = ∏ i, #{b | c b = c (ω i)} := by
  obtain ⟨σ, hσ⟩ := h.atTop2 h'
  rw [prod181, ← Equiv.prod_comp σ fun i => #{b | c b = c (ω i)}]
  simp only [hσ]
/-- 用连乘控制基数 -/
theorem cardBd89 (c:A → B) {ω:K → A} (h:AbCast k ω) :
    #(unifEqRoot K A k) ≤ (∏ i, #{b | c b = c (ω i)}) * #((unifEqRoot K A k).image (c ∘ ·)) := by
  refine card_le_mul_card_image _ _ fun z hz => ?_
  obtain ⟨ω', hSc4, rfl⟩ := mem_image.1 hz
  rw [← prod60 c h (iffStirling.1 hSc4)]
  exact card_le_card (filter_subset_filter _ (subset_univ _))
/-- 用基数控制连乘 -/
theorem imLeCard (c:A → B) {ω:K → A} (h:AbCast k ω) :
    (∏ i, #{b | c b = c (ω i)}) * #((unifEqRoot K A k).image (c ∘ ·)) ≤ Fintype.card A^Fintype.card K := by
  rw [← Fintype.card_fun, ← card_univ, card_eq_sum_card_image (fun η:K → A => c ∘ η) univ, mul_comm,
    ← smul_eq_mul, ← sum_const]
  refine le_trans (sum_le_sum fun z hz => ?_) (sum_le_sum_of_subset (image_subset_image (subset_univ _)))
  obtain ⟨ω', hSc4, rfl⟩ := mem_image.1 hz
  exact (prod60 c h (iffStirling.1 hSc4)).ge
omit [DecidableEq K] in
/-- 逐项，将Real.log化为积 -/
theorem log107 [Nonempty A] (c:A → B) {ω:K → A} (h:AbCast k ω) :
    Real.log (∏ i, #{b | c b = c (ω i)}:ℕ) =
      k*(Real.log (Fintype.card A)-𝔼 a, -Real.log (dens {b | c b = c a}:ℝ)) := by
  have hA:(Fintype.card A:ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hpos (a:A):(#{b | c b = c a}:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨a, by simp⟩)
  have diffExp (a:A): -Real.log (dens {b | c b = c a}:ℝ) =
      Real.log (Fintype.card A)-Real.log #{b | c b = c a} := by
    rw [nnratCast_dens, Real.log_div (hpos a) hA, neg_sub]
  rw [Nat.cast_prod, Real.log_prod fun i _ => hpos _, Fintype.expect_eq_sum_div_card, sum_congr rfl fun a _ => diffExp a,
    sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_left_inj' hA,
    h.sumEqMat fun a => Real.log #{b | c b = c a}]
  field_simp
  ring
/-- 用基数控制两项之差 -/
theorem logCard11 [Nonempty A] (hm:m ≠ 0) (hk:Fintype.card K = m*Fintype.card A) (c:A → B) :
    |Real.log #((unifEqRoot K A (Fintype.card K)).image (c ∘ ·)) -
      Fintype.card K*𝔼 a, -Real.log (dens {b | c b = c a}:ℝ)| ≤ Fintype.card A*(1+Real.log m) := by
  obtain ⟨ω, hω⟩ := exCard hk
  have hW:(unifEqRoot K A (Fintype.card K)).Nonempty := ⟨ω, iffStirling.2 hω⟩
  have hS:(0:ℝ) < #((unifEqRoot K A (Fintype.card K)).image (c ∘ ·)) := Nat.cast_pos.2 (card_pos.2 (hW.image _))
  have hF:(0:ℝ) < (∏ i, #{b | c b = c (ω i)}:ℕ) :=
    Nat.cast_pos.2 (prod_pos fun i _ => card_pos.2 ⟨ω i, by simp⟩)
  have h₁ := Real.log_le_log (Nat.cast_pos.2 (card_pos.2 hW)) (Nat.cast_le (α := ℝ).2 (cardBd89 c hω))
  have h₂ := Real.log_le_log (by rw [Nat.cast_mul]; positivity) (Nat.cast_le (α := ℝ).2 (imLeCard c hω))
  rw [Nat.cast_mul, Real.log_mul hF.ne' hS.ne', log107 c hω] at h₁ h₂
  rw [Nat.cast_pow, Real.log_pow] at h₂
  have h₃ := cardLeLog2 hm hk
  have h₄:0 ≤ Fintype.card A*(1+Real.log m) := by
    have := Real.log_natCast_nonneg m
    positivity
  rw [abs_le]
  constructor <;> linarith
end APF.FlatR.EqEqRightSubtype
end

/- P.M63681 -/
section
open Set MeasureTheory
namespace APF.FlatR.EqEqRightSubtype
/-- 对n归纳证积可积 -/
theorem intOnEqSucc {f:ℝ → ℝ} {n:ℕ} (e:Fin (n+1) → ℝ) (he:Monotone e) (c:Fin n → ℝ)
    (hc: ∀ α:Fin n, ∀ t ∈ Ioc (e α.castSucc) (e α.succ), f t = c α) (h0: ∀ t, e (Fin.last n) < t → f t = 0) :
    IntegrableOn f (Ioi (e 0)) ∧ ∫ t in Ioi (e 0), f t = ∑ α:Fin n, (e α.succ-e α.castSucc)*c α := by
  induction n with
  | zero =>
    have h:EqOn f 0 (Ioi (e 0)) := h0
    exact ⟨(integrableOn_congr_fun h measurableSet_Ioi).2 integrableOn_zero,
      by simp [setIntegral_congr_fun measurableSet_Ioi h]⟩
  | succ n ih =>
    obtain ⟨hi, hs⟩ := ih (fun α => e α.succ) (he.comp Fin.strictMono_succ.monotone) (fun α => c α.succ)
      (fun α => hc α.succ) h0
    have h₁:e 0 ≤ e (Fin.succ 0) := he (Fin.zero_le _)
    have h:EqOn f (fun _ => c 0) (Ioc (e 0) (e (Fin.succ 0))) := hc 0
    have hi₀:IntegrableOn f (Ioc (e 0) (e (Fin.succ 0))) :=
      (integrableOn_congr_fun h measurableSet_Ioc).2 (integrableOn_const (by simp))
    rw [← Ioc_union_Ioi_eq_Ioi h₁]
    refine ⟨hi₀.union hi, ?_⟩
    rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi₀ hi, hs, Fin.sum_univ_succ,
      setIntegral_congr_fun measurableSet_Ioc h, setIntegral_const, Real.volume_real_Ioc_of_le h₁]
    rfl
end APF.FlatR.EqEqRightSubtype
end

/- P.M24550 -/
section
open Finset
namespace APF.FlatR.ExSmulEqAbsOneSubLe
/-- 选取函数g控制连乘 -/
theorem prodLeCard9 {G Y:Type*} [Fintype G] [Nonempty G] [Fintype Y] (f:Y → G → ℝ) (hf: ∀ y a, 0 ≤ f y a)
    {B:ℝ} (hB: ∀ y, ∑ a, f y a ≤ Fintype.card G*B) (m:ℕ) :
    ∃ g:Fin m → G, ∀ y, ∏ c, f y (g c) ≤ Fintype.card Y*B^m := by
  classical
  have total: ∑ g:Fin m → G, ∑ y, ∏ c, f y (g c) ≤ ∑ _g:Fin m → G, (Fintype.card Y:ℝ)*B^m := by
    rw [sum_comm]
    calc ∑ y, ∑ g:Fin m → G, ∏ c, f y (g c) = ∑ y, (∑ a, f y a)^m :=
          sum_congr rfl fun y _ => (Fintype.sum_pow (f y) m).symm
      _ ≤ ∑ _y:Y, (Fintype.card G*B)^m :=
          sum_le_sum fun y _ => pow_le_pow_left₀ (sum_nonneg fun a _ => hf y a) (hB y) m
      _ = _ := by
          simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_pow]
          ring
  obtain ⟨g, -, hg⟩ := exists_le_of_sum_le univ_nonempty total
  exact ⟨g, fun y => (single_le_sum (fun y _ => prod_nonneg fun c _ => hf y (g c)) (mem_univ y)).trans hg⟩
variable {G X:Type*} [Group G] [Fintype G] [Fintype X] [MulAction G X] [MulAction.IsPretransitive G X]
/-- 化简证交换两重求和次序 -/
theorem cardE34 (f:X → ℝ) (x:X):Fintype.card X * ∑ g:G, f (g • x) = Fintype.card G * ∑ y, f y := by
  have statement_eq_proof_type (y:X): ∑ g:G, f (g • y) = ∑ g:G, f (g • x) := by
    obtain ⟨a, rfl⟩ := MulAction.exists_smul_eq G x y
    exact Fintype.sum_equiv (Equiv.mulRight a) _ _ fun g => by rw [Equiv.coe_mulRight, mul_smul]
  have toFunInvFun (g:G): ∑ y, f (g • y) = ∑ y, f y := Fintype.sum_equiv (MulAction.toPerm g) _ _ fun _ => rfl
  calc Fintype.card X * ∑ g:G, f (g • x) = ∑ y:X, ∑ g:G, f (g • y) := by
        simp only [statement_eq_proof_type, sum_const, card_univ, nsmul_eq_mul]
    _ = ∑ g:G, ∑ y, f (g • y) := sum_comm
    _ = _ := by simp only [toFunInvFun, sum_const, card_univ, nsmul_eq_mul]
variable [DecidableEq X]
/-- 分类时用基数控制指数 -/
theorem expLeCard2 {S:Finset X} {p t:ℝ} (hp:p*Fintype.card X = #S) (ht: |t| ≤ 1) (x:X) :
    ∑ g:G, Real.exp (if g • x ∈ S then t else 0) ≤ Fintype.card G*Real.exp (p*(t+t^2)) := by
  have hX:(0:ℝ) < Fintype.card X := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨x⟩)
  have hp0:0 ≤ p := nonneg_of_mul_nonneg_left (hp ▸ Nat.cast_nonneg _) hX
  have hsum: ∑ y, Real.exp (if y ∈ S then t else 0) = Fintype.card X*(p*(Real.exp t-1)+1) := by
    have split (y:X):Real.exp (if y ∈ S then t else 0) = (if y ∈ S then Real.exp t-1 else 0)+1 := by
      split_ifs <;> simp
    simp only [split, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, card_univ, nsmul_eq_mul, ← hp]
    ring
  have hexpAux:Real.exp t-1 ≤ t+t^2 := by
    linarith [(abs_le.1 (Real.abs_exp_sub_one_sub_id_le ht)).2]
  have spanUniv_33:p*(Real.exp t-1)+1 ≤ Real.exp (p*(t+t^2)) :=
    (add_le_add_left (mul_le_mul_of_nonneg_left hexpAux hp0) 1).trans (Real.add_one_le_exp _)
  refine le_of_mul_le_mul_left ?_ hX
  rw [cardE34 (fun y => Real.exp (if y ∈ S then t else 0)) x, hsum, mul_left_comm]
  gcongr
variable (G) in
/-- 选取函数g控制乘(1-ε)的积 -/
theorem zModBd15 {S:Finset X} {p ε:ℝ} (hp:p*Fintype.card X = #S) (hε:0 < ε) (hε':ε ≤ 1) {m:ℕ}
    (hm:4*Real.log (2*Fintype.card X) ≤ m*p*ε^2) :
    ∃ g:Fin m → G, ∀ x, (1-ε)*(m*p) ≤ #{c | g c • x ∈ S} ∧ #{c | g c • x ∈ S} ≤ (1+ε)*(m*p) := by
  let t (b:Bool):ℝ := if b then ε/2 else -(ε/2)
  have ht (b): |t b| = ε/2 := by cases b <;> simp [t, abs_of_pos (half_pos hε)]
  obtain ⟨g, hg⟩ := prodLeCard9 (G := G) (Y := X × Bool) (B := Real.exp (p*(ε/2)^2))
    (fun y a => Real.exp ((if a • y.1 ∈ S then t y.2 else 0)-p*t y.2)) (fun _ _ => (Real.exp_pos _).le)
    (fun y => by
      simp only [Real.exp_sub, ← sum_div]
      rw [div_le_iff₀ (Real.exp_pos _), mul_assoc, ← Real.exp_add, ← ht y.2, sq_abs, ← mul_add, add_comm]
      exact expLeCard2 hp (by rw [ht]; linarith) y.1) m
  have key (x:X) (b:Bool):t b*(#{c | g c • x ∈ S}-m*p) ≤ ε/2*(ε*(m*p)) := by
    have hX:(0:ℝ) < 2*Fintype.card X := mul_pos two_pos (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨x⟩))
    have h := hg (x, b)
    rw [← Real.exp_sum, ← Real.exp_nat_mul, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_two,
      mul_comm _ (2:ℝ), ← Real.exp_log hX, ← Real.exp_add, Real.exp_le_exp, sum_sub_distrib, ← sum_filter] at h
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    linarith
  refine ⟨g, fun x => ⟨?_, ?_⟩⟩
  · have h := key x false
    simp only [t, Bool.false_eq_true, ite_false, neg_mul_comm] at h
    linarith [le_of_mul_le_mul_left h (half_pos hε)]
  · have h := key x true
    simp only [t, ite_true] at h
    linarith [le_of_mul_le_mul_left h (half_pos hε)]
variable (G) in
/-- 选取g满足归属条件 -/
theorem iccMem5 {X':Type*} [Fintype X'] [DecidableEq X'] [MulAction G X'] [MulAction.IsPretransitive G X']
    {S:Finset (X × X')} {p ε:ℝ} (hp:p*(Fintype.card X*Fintype.card X') = #S) (hε:0 < ε) (hε':ε ≤ 1)
    {m:ℕ} (hm:4*Real.log (2*(Fintype.card X*Fintype.card X')) ≤ m*p*ε^2) :
    ∃ g:Fin m → G × G, ∀ x:X × X', #{c | ∃ s ∈ S, ((g c).1 • s.1, (g c).2 • s.2) = x} ∈
      Set.Icc ⌈(1-ε)*(m*p)⌉₊ ⌊(1+ε)*(m*p)⌋₊ := by
  let _:MulAction (G × G) (X × X') :=
    { smul g x := (g.1 • x.1, g.2 • x.2)
      one_smul x := Prod.ext (one_smul G x.1) (one_smul G x.2)
      mul_smul g g' x := Prod.ext (mul_smul g.1 g'.1 x.1) (mul_smul g.2 g'.2 x.2) }
  have:MulAction.IsPretransitive (G × G) (X × X') := ⟨fun x y => by
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq G x.1 y.1
    obtain ⟨b, hb⟩ := MulAction.exists_smul_eq G x.2 y.2
    exact ⟨(a, b), Prod.ext ha hb⟩⟩
  rw [← Nat.cast_mul, ← Fintype.card_prod] at hp hm
  obtain ⟨g, hg⟩ := zModBd15 (G × G) hp hε hε' hm
  refine ⟨fun c => (g c)⁻¹, fun x => ?_⟩
  have statement_eq_proof_type (c):(∃ s ∈ S, ((g c)⁻¹.1 • s.1, (g c)⁻¹.2 • s.2) = x) ↔ g c • x ∈ S :=
    ⟨fun ⟨s, hs, e⟩ => (inv_smul_eq_iff (g := g c) (a := s) (b := x)).1 e ▸ hs,
      fun hx => ⟨_, hx, inv_smul_smul (g c) x⟩⟩
  simp only [statement_eq_proof_type]
  exact ⟨Nat.ceil_le.2 (hg x).1, Nat.le_floor (hg x).2⟩
/-- 清分母时用积控制对数 -/
theorem logLePow23 {k D c:ℕ} (hk:2 ≤ k) {N p:ℝ} (hN:0 < N) (transcendentalZMod:N ≤ (D:ℝ)^k) (hp:1 ≤ (k:ℝ)^c*p) :
    4*Real.log (2*N) ≤ (k^(c+D+5):ℕ)*p*(1/k)^2 := by
  have hk':(2:ℝ) ≤ k := Nat.ofNat_le_cast.2 hk
  have hD:(0:ℝ) < D := by
    rcases Nat.eq_zero_or_pos D with rfl | h
    · rw [Nat.cast_zero, zero_pow (by omega)] at transcendentalZMod
      exact absurd transcendentalZMod hN.not_ge
    · exact Nat.cast_pos.2 h
  have diffExp:Real.log (2*N) ≤ k*(D+1) := by
    have h₁:Real.log N ≤ k*Real.log D := (Real.log_le_log hN transcendentalZMod).trans_eq (Real.log_pow _ _)
    have h₂:Real.log D ≤ D := (Real.log_le_sub_one_of_pos hD).trans (by linarith)
    have h₃:Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
    rw [Real.log_mul two_ne_zero hN.ne']
    nlinarith
  have hpowA:(D:ℝ)+1 ≤ k^D := by
    exact_mod_cast (Nat.lt_two_pow_self (n := D)).trans_le (Nat.pow_le_pow_left hk D)
  calc 4*Real.log (2*N) ≤ k^2*(k*k^D)*1 := by
        rw [mul_one]
        exact (mul_le_mul_of_nonneg_left (diffExp.trans (by gcongr)) (by norm_num)).trans (by gcongr; nlinarith)
    _ ≤ k^2*(k*k^D)*(k^c*p) := by gcongr
    _ = _ := by
        push_cast
        field_simp
        ring
end APF.FlatR.ExSmulEqAbsOneSubLe
end

/- P.M78890 -/
section
open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace APF
/-- 用外延性得t≤μ.real (Ici c) -/
theorem tLeReal (μ:Measure ℝ) [IsFiniteMeasure μ] {t c:ℝ}
    (h: ∀ c' < c, t ≤ μ.real (Ici c')):t ≤ μ.real (Ici c) := by
  obtain ⟨u, mono, lt, lim⟩ := exists_seq_strictMono_tendsto c
  have inter: ⋂ n, Ici (u n) = Ici c := by
    ext x
    simp only [mem_iInter, mem_Ici]
    exact ⟨fun hx => le_of_tendsto' lim hx, fun hx n => (lt n).le.trans hx⟩
  have conv := tendsto_measure_iInter_atTop (μ := μ) (s := fun n => Ici (u n))
    (fun _ => measurableSet_Ici.nullMeasurableSet) (fun _ _ hmn => Ici_subset_Ici.2 (mono.monotone hmn))
    ⟨0, measure_ne_top _ _⟩
  rw [inter] at conv
  exact ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp conv) fun n => h _ (lt n)
/-- 双向比较得μ=ν -/
theorem mesIciEq3 {μ ν:Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h: ∀ c c', c < c' → μ.real (Ici c') ≤ ν.real (Ici c))
    (h': ∀ c c', c < c' → ν.real (Ici c') ≤ μ.real (Ici c)):μ = ν :=
  Measure.ext_of_Ici _ _ fun c => (measureReal_eq_measureReal_iff).1 <| le_antisymm
    (tLeReal ν fun c' hc => h c' c hc) (tLeReal μ fun c' hc => h' c' c hc)
/-- 逐点得μ.map X=μ'.map Y -/
theorem allSetEq {Ω Ω':Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ:Measure Ω} {μ':Measure Ω'}
    [IsProbabilityMeasure μ] [IsFiniteMeasure μ'] {X:Ω → ℝ} {Y:Ω' → ℝ} (hX:Measurable X) (hY:Measurable Y)
    (int: ∀ t, Integrable (fun ω => Real.exp (t*X ω)) μ) (h:mgf X μ = mgf Y μ'):μ.map X = μ'.map Y := by
  have all:integrableExpSet X μ = univ := eq_univ_of_forall int
  refine Measure.ext_of_complexMGF_eq hX.aemeasurable hY.aemeasurable (funext fun z => ?_)
  exact eqOn_complexMGF_of_mgf h (by simp [all])
/-- 用积分定义exp35 -/
def exp35 (ν:Measure (ℝ × ℝ)) (s t:ℝ):ℝ := ∫ p, Real.exp (s*p.1+t*p.2) ∂ν
/-- 要求高斯模型中Real.exp可积 -/
def IntgExp (ν:Measure (ℝ × ℝ)):Prop := ∀ s t:ℝ, Integrable (fun p:ℝ × ℝ => Real.exp (s*p.1+t*p.2)) ν
/-- 由单调性得IntgExp ν -/
theorem monoProp {ν:Measure (ℝ × ℝ)} (h₁: ∀ s, Integrable (fun p:ℝ × ℝ => Real.exp (s*p.1)) ν)
    (h₂: ∀ t, Integrable (fun p:ℝ × ℝ => Real.exp (t*p.2)) ν):IntgExp ν := fun s t => by
  refine ((h₁ (2*s)).add (h₂ (2*t))).mono' (by fun_prop) (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Pi.add_apply]
  rcases le_total (s*p.1) (t*p.2) with hp | hp
  · exact le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.2 (by linarith))
  · exact le_add_of_le_of_nonneg (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
/-- 环化简验证AnalyticOnNhd -/
theorem IntgExp.analyticGtExp {ν:Measure (ℝ × ℝ)} (h:IntgExp ν) (u v:ℝ) :
    AnalyticOnNhd ℝ (fun τ => exp35 ν (1+τ*u) (1+τ*v)) univ := by
  have sum: ∀ (τ:ℝ) (p:ℝ × ℝ), (1*p.1+1*p.2)+τ*(u*p.1+v*p.2) =
      (1+τ*u)*p.1+(1+τ*v)*p.2 := fun τ p => by ring
  set f:ℝ × ℝ → ℝ := fun p => 1*p.1+1*p.2 with hf
  have all:integrableExpSet (fun p:ℝ × ℝ => u*p.1+v*p.2) (ν.tilted f) = univ :=
    eq_univ_of_forall fun τ => (integrable_tilted_iff (h 1 1) _).2 <| by
      simpa only [smul_eq_mul, ← Real.exp_add, sum] using h (1+τ*u) (1+τ*v)
  have analyticAtGtPolynomial := analyticOnNhd_mgf (X := fun p:ℝ × ℝ => u*p.1+v*p.2) (μ := ν.tilted f)
  rw [all, interior_univ] at analyticAtGtPolynomial
  rcases eq_zero_or_neZero ν with rfl | _
  · simpa [exp35] using analyticOnNhd_const
  have pos:0 < ∫ p, Real.exp (f p) ∂ν := integral_exp_pos (h 1 1)
  convert analyticAtGtPolynomial.mul (analyticOnNhd_const (v := ∫ p, Real.exp (f p) ∂ν)) using 2 with τ
  rw [mgf, integral_exp_tilted, div_mul_cancel₀ _ pos.ne']
  simp only [exp35, Pi.add_apply, hf, sum]
/-- 化简证ν换成γ不改变exp35 -/
theorem exp117 {ν γ:Measure (ℝ × ℝ)} (hν:IntgExp ν) (hγ:IntgExp γ)
    (h: ∀ s > 0, ∀ t > 0, exp35 ν s t = exp35 γ s t) (s t:ℝ):exp35 ν s t = exp35 γ s t := by
  have opTgt: ∀ u:ℝ, ∀ᶠ τ in 𝓝 (0:ℝ), 0 < 1+τ*u := fun u =>
    (by fun_prop:Continuous fun τ:ℝ => 1+τ*u).continuousAt.eventually (lt_mem_nhds (by simp))
  have eq := (hν.analyticGtExp (s-1) (t-1)).eq_of_eventuallyEq (hγ.analyticGtExp (s-1) (t-1)) (z₀ := 0)
    (((opTgt (s-1)).and (opTgt (t-1))).mono fun τ hτ => h _ hτ.1 _ hτ.2)
  simpa using congrFun eq 1
/-- 逐点得ν=γ -/
theorem mesDualEq {ν γ:Measure (ℝ × ℝ)} [IsProbabilityMeasure ν] [IsFiniteMeasure γ] (hν:IntgExp ν)
    (hγ:IntgExp γ) (h: ∀ s > 0, ∀ t > 0, exp35 ν s t = exp35 γ s t):ν = γ := by
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  obtain ⟨a, b, form⟩: ∃ a b:ℝ, ∀ (τ:ℝ) (p:ℝ × ℝ), τ*L p = τ*a*p.1+τ*b*p.2 := by
    refine ⟨L (1, 0), L (0, 1), fun τ p => ?_⟩
    have:p = p.1 • ((1, 0):ℝ × ℝ)+p.2 • ((0, 1):ℝ × ℝ) := by ext <;> simp
    conv_lhs => rw [this, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]; ring
  have law:ν.map L = γ.map L := allSetEq L.measurable L.measurable
    (fun τ => by simpa only [form] using hν _ _)
    (funext fun τ => by simpa only [mgf, exp35, form] using exp117 hν hγ h _ _)
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one, law]
/-- 用映射定义mes5 -/
def mes5 (p q s:ℝ):Measure (ℝ × ℝ) :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).map fun z => (p*z.1, q*z.1+s*z.2)
/-- 验证mes5 p q s总测度为一 -/
instance (p q s:ℝ):IsProbabilityMeasure (mes5 p q s) := by
  unfold mes5; infer_instance
/-- 将积分化为Real.exp (t^2/2) -/
theorem exp39 (t:ℝ): ∫ z, Real.exp (t*z) ∂gaussianReal 0 1 = Real.exp (t^2/2) := by
  simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) t
/-- 证明exp保持乘法 -/
private theorem elim23 (p q s a b:ℝ) (z:ℝ × ℝ):Real.exp (a*(p*z.1)+b*(q*z.1+s*z.2)) =
    Real.exp ((a*p+b*q)*z.1)*Real.exp (b*s*z.2) := by
  rw [← Real.exp_add]; congr 1; ring
/-- 化简得IntgExp (mes5 p q s) -/
theorem mesAux9 (p q s:ℝ):IntgExp (mes5 p q s) := fun a b => by
  rw [mes5, integrable_map_measure (by fun_prop) (by fun_prop)]
  simpa only [Function.comp_def, elim23] using
    (integrable_exp_mul_gaussianReal (a*p+b*q)).mul_prod (integrable_exp_mul_gaussianReal (b*s))
/-- 把exp35化为指数 -/
theorem exp24 (p q s a b:ℝ) :
    exp35 (mes5 p q s) a b = Real.exp (((a*p+b*q)^2+(b*s)^2)/2) := by
  rw [exp35, mes5, integral_map (by fun_prop) (by fun_prop)]
  simp only [elim23]
  rw [integral_prod_mul (fun x => Real.exp ((a*p+b*q)*x)) fun x => Real.exp (b*s*x),
    exp39, exp39, ← Real.exp_add, add_div]
end APF
end
end

/- P.M67583 -/
section
open Finset
open scoped ENNReal
namespace APF.FlatR.IsModularSupLeSupRight
variable {L:Type*} [Lattice L]
/-- 逐分支定义leSupLeLeft -/
def leSupLeLeft (z:ℕ → L) (n:ℕ) (y:L):ℕ → L
  | 0 => if 0 < n then z 0 ⊓ y else y
  | m+1 => if m+1 < n then (z m ⊔ y) ⊓ z (m+1) else z m ⊔ y
/-- 由leSupLeLeft推得rangeBd29 -/
theorem rangeBd29 (f:L → ℝ≥0∞) (hf: ∀ a b, f (a ⊔ b)+f (a ⊓ b) ≤ f a+f b) {z:ℕ → L}
    (hz: ∀ m, z m ≤ z (m+1)) (y:L) (n:ℕ) :
    ∑ m ∈ range (n+1), f (leSupLeLeft z n y m) ≤ ∑ m ∈ range n, f (z m)+f y := by
  induction n with
  | zero => simp [leSupLeLeft]
  | succ n ih =>
    have hlowAux: ∑ m ∈ range n, f (leSupLeLeft z (n+1) y m) = ∑ m ∈ range n, f (leSupLeLeft z n y m) := by
      refine sum_congr rfl fun m hm => ?_
      have hm := mem_range.1 hm
      cases m with
      | zero => simp [leSupLeLeft, hm]
      | succ m => simp [leSupLeLeft, hm, hm.trans n.lt_succ_self]
    have hstepA:f (leSupLeLeft z (n+1) y n)+f (leSupLeLeft z (n+1) y (n+1)) ≤ f (leSupLeLeft z n y n)+f (z n) := by
      cases n with
      | zero => simpa [leSupLeLeft, add_comm] using hf (z 0) y
      | succ n =>
        have e:z n ⊔ y ⊔ z (n+1) = z (n+1) ⊔ y := by
          rw [sup_right_comm, sup_eq_right.2 (hz n)]
        simpa [leSupLeLeft, add_comm, e] using hf (z n ⊔ y) (z (n+1))
    rw [sum_range_succ] at ih
    rw [sum_range_succ, sum_range_succ, sum_range_succ, hlowAux, add_assoc]
    calc _ ≤ ∑ m ∈ range n, f (leSupLeLeft z n y m)+(f (leSupLeLeft z n y n)+f (z n)) := by gcongr
      _ = ∑ m ∈ range n, f (leSupLeLeft z n y m)+f (leSupLeLeft z n y n)+f (z n) := by rw [add_assoc]
      _ ≤ ∑ m ∈ range n, f (z m)+f y+f (z n) := by gcongr
      _ = _ := by rw [add_right_comm]
/-- 要求LeSupLeLeft含le及ge -/
structure LeSupLeLeft (x y:ℕ → L) (p q:ℕ) (z:ℕ → L):Prop where
  le: ∀ m < p+q, ∀ w, (∀ i < p, ∀ j < q, i+j = m → x i ⊓ y j ≤ w) → (∀ i < p, i+q = m → x i ≤ w) →
    (∀ j < q, p+j = m → y j ≤ w) → z m ≤ w
  ge: ∀ m < p+q, ∀ w, (∀ i < p, ∀ j < q, i+j+1 = m → w ≤ x i ⊔ y j) → (m < p → w ≤ x m) →
    (m < q → w ≤ y m) → w ≤ z m
variable {x y z:ℕ → L} {p q:ℕ}
/-- 整数运算得x i≤z (i+q) -/
theorem LeSupLeLeft.distBd88 (h:LeSupLeLeft x y p q z) (hx:Monotone x) {i:ℕ} (hi:i < p):x i ≤ z (i+q) :=
  h.ge _ (by omega) _ (fun i' _ j hj e => (hx (by omega)).trans le_sup_left) (fun _ => hx (by omega))
    (fun hq => by omega)
/-- 整数运算得z m≤z (m+1) -/
theorem LeSupLeLeft.mono (h:LeSupLeLeft x y p q z) (hx:Monotone x) (hy:Monotone y) {m:ℕ} (hm:m+1 < p+q) :
    z m ≤ z (m+1) := by
  refine h.le m (by omega) _ (fun i hi j hj e => ?_) (fun i hi e => ?_) (fun j hj e => ?_)
  · refine h.ge _ hm _ (fun i' _ j' _ e' => ?_) (fun _ => inf_le_left.trans (hx (by omega)))
      (fun _ => inf_le_right.trans (hy (by omega)))
    rcases le_total i i' with hi' | hi'
    · exact inf_le_left.trans ((hx hi').trans le_sup_left)
    · exact inf_le_right.trans ((hy (by omega)).trans le_sup_right)
  · exact h.ge _ hm _ (fun i' _ j' _ e' => (hx (by omega)).trans le_sup_left) (fun _ => hx (by omega))
      (fun _ => by omega)
  · exact h.ge _ hm _ (fun i' _ j' _ e' => (hy (by omega)).trans le_sup_right) (fun _ => by omega)
      (fun _ => hy (by omega))
variable [IsModularLattice L]
/-- 分类得z m⊓y q≤w -/
theorem LeSupLeLeft.cardLeLog (h:LeSupLeLeft x y p q z) (hy:Monotone y) {m:ℕ} (hm:m < p+q) {w:L}
    (h₁: ∀ i < p, ∀ j < q+1, i+j = m → x i ⊓ y j ≤ w) (h₃: ∀ j < q+1, p+j = m → y j ≤ w) :
    z m ⊓ y q ≤ w := by
  by_cases hq:q ≤ m
  · obtain ⟨i, rfl⟩: ∃ i, m = i+q := ⟨m-q, by omega⟩
    have hz:z (i+q) ≤ w ⊓ y q ⊔ x i := by
      refine h.le _ hm _ (fun i' hi' j hj e => le_sup_of_le_left (le_inf (h₁ i' hi' j (by omega) e) ?_))
        (fun i' _ e => by obtain rfl:i' = i := by omega
                          exact le_sup_right)
        (fun j hj e => le_sup_of_le_left (le_inf (h₃ j (by omega) e) (hy hj.le)))
      exact inf_le_right.trans (hy hj.le)
    calc z (i+q) ⊓ y q ≤ (w ⊓ y q ⊔ x i) ⊓ y q := by gcongr
      _ = w ⊓ y q ⊔ x i ⊓ y q := sup_inf_assoc_of_le _ inf_le_right
      _ ≤ w := sup_le inf_le_left (h₁ i (by omega) q (by omega) rfl)
  · exact inf_le_left.trans <| h.le m hm w (fun i hi j hj e => h₁ i hi j (by omega) e) (fun i _ e => by omega)
      (fun j hj e => h₃ j (by omega) e)
/-- 用cardLeLog推出LeSupLeLeft -/
theorem LeSupLeLeft.leSupLeLeft (h:LeSupLeLeft x y p q z) (hx:Monotone x) (hy:Monotone y) :
    LeSupLeLeft x y p (q+1) (leSupLeLeft z (p+q) (y q)) where
  le m hm w h₁ h₂ h₃ := by
    cases m with
    | zero =>
      simp only [IsModularSupLeSupRight.leSupLeLeft]
      split_ifs with h0
      · exact h.cardLeLog hy h0 h₁ h₃
      · exact h₃ q (by omega) (by omega)
    | succ m =>
      have hz:z m ≤ w := h.le m (by omega) w
        (fun i hi j hj e => (inf_le_inf_left _ (hy j.le_succ)).trans (h₁ i hi (j+1) (by omega) (by omega)))
        (fun i hi e => h₂ i hi (by omega))
        (fun j hj e => (hy j.le_succ).trans (h₃ (j+1) (by omega) (by omega)))
      simp only [IsModularSupLeSupRight.leSupLeLeft]
      split_ifs with h0
      · rw [sup_inf_assoc_of_le _ (h.mono hx hy h0), inf_comm]
        exact sup_le hz (h.cardLeLog hy h0 h₁ h₃)
      · exact sup_le hz (h₃ q (by omega) (by omega))
  ge m hm w h₁ h₂ h₃ := by
    have hz:m < p+q → w ≤ z m := fun h0 =>
      h.ge m h0 w (fun i hi j hj e => h₁ i hi j (by omega) e) h₂ (fun hq => h₃ (by omega))
    cases m with
    | zero =>
      have hy0:w ≤ y q := (h₃ (by omega)).trans (hy (by omega))
      simp only [IsModularSupLeSupRight.leSupLeLeft]
      split_ifs with h0
      exacts [le_inf (hz h0) hy0, hy0]
    | succ m =>
      have hw:w ≤ z m ⊔ y q := by
        by_cases hq:q ≤ m
        · obtain ⟨i, rfl⟩: ∃ i, m = i+q := ⟨m-q, by omega⟩
          exact (h₁ i (by omega) q (by omega) rfl).trans (sup_le_sup_right (h.distBd88 hx (by omega)) _)
        · exact le_sup_of_le_right ((h₃ (by omega)).trans (hy (by omega)))
      simp only [IsModularSupLeSupRight.leSupLeLeft]
      split_ifs with h0
      exacts [le_inf hw (hz h0), hw]
/-- 选取z满足LeSupLeLeft -/
theorem rangeBd8 (f:L → ℝ≥0∞) (hf: ∀ a b, f (a ⊔ b)+f (a ⊓ b) ≤ f a+f b) (hx:Monotone x)
    (hy:Monotone y) (p q:ℕ): ∃ z, LeSupLeLeft x y p q z ∧
      ∑ m ∈ range (p+q), f (z m) ≤ ∑ i ∈ range p, f (x i) + ∑ j ∈ range q, f (y j) := by
  induction q with
  | zero =>
    refine ⟨x, ⟨fun m hm w _ h₂ _ => h₂ m hm rfl, fun m hm w _ h₂ _ => h₂ hm⟩, by simp⟩
  | succ q ih =>
    obtain ⟨z, hz, hs⟩ := ih
    let z':ℕ → L := fun m => z (min m (p+q-1))
    have he: ∀ m < p+q, z' m = z m := fun m hm => by simp only [z']; rw [min_eq_left (by omega)]
    have hz':LeSupLeLeft x y p q z' :=
      ⟨fun m hm => he m hm ▸ hz.le m hm, fun m hm => he m hm ▸ hz.ge m hm⟩
    have hmono: ∀ m, z' m ≤ z' (m+1) := fun m => by
      by_cases hm:m+1 < p+q
      · exact hz'.mono hx hy hm
      · simp only [z']; rw [min_eq_right (by omega), min_eq_right (by omega)]
    refine ⟨_, hz'.leSupLeLeft hx hy, (rangeBd29 f hf hmono (y q) (p+q)).trans ?_⟩
    rw [sum_range_succ, ← add_assoc, sum_congr rfl fun m hm => congrArg f (he m (mem_range.1 hm))]
    gcongr
/-- 对k归纳得u≤w⊔b (n+1) -/
theorem uLeAdd {a b:ℕ → L} (ha:Monotone a) (hb:Antitone b) {u w:L} (n:ℕ)
    (hu: ∀ i ≤ n, u ≤ a i ⊔ b (i+1)) (h0:a 0 ≤ w) (hw: ∀ i ≤ n, a i ⊓ b i ≤ w):u ≤ w ⊔ b (n+1) := by
  have key: ∀ k ≤ n, u ≤ w ⊓ a k ⊔ b (k+1) := fun k hk => by
    induction k with
    | zero => exact (hu 0 hk).trans (sup_le_sup_right (le_inf h0 le_rfl) _)
    | succ k ih =>
      have h₁:w ⊓ a k ≤ a (k+1) ⊔ b (k+1+1) := le_sup_of_le_left (inf_le_right.trans (ha k.le_succ))
      calc u ≤ (w ⊓ a k ⊔ b (k+1)) ⊓ (a (k+1) ⊔ b (k+1+1)) := le_inf (ih (by omega)) (hu _ hk)
        _ = w ⊓ a k ⊔ (b (k+1+1) ⊔ a (k+1) ⊓ b (k+1)) := by
          rw [sup_inf_assoc_of_le _ h₁, inf_comm (b (k+1)), sup_comm (a (k+1)),
            sup_inf_assoc_of_le _ (hb (k+1).le_succ)]
        _ ≤ w ⊓ a (k+1) ⊔ b (k+1+1) :=
          sup_le (le_sup_of_le_left (inf_le_inf_left _ (ha k.le_succ)))
            (sup_le le_sup_right (le_sup_of_le_left (le_inf (hw _ hk) inf_le_left)))
  exact (key n le_rfl).trans (sup_le_sup_right inf_le_left _)
end APF.FlatR.IsModularSupLeSupRight
end

/- P.M16081 -/
section
open Finset OrderDual
open scoped ENNReal
namespace APF.FlatR.IsModularSupLeSupRight
/-- LatLeDual含rel及of_le -/
structure LatLeDual (L:Type*) [Lattice L] where
  rel:L → L → ℝ≥0∞
  of_le: ∀ {A B}, A ≤ B → rel A B = 0
  inf: ∀ A B, rel A (A ⊓ B) = rel A B
  sup: ∀ A B, rel (A ⊔ B) B = rel A B
  add: ∀ {A B C}, C ≤ B → B ≤ A → rel A C = rel A B+rel B C
  strict: ∀ {A B}, rel A B = 0 → A ≤ B
namespace LatLeDual
variable {L:Type*} [Lattice L] (M:LatLeDual L)
/-- 由B和h构造evalE3 -/
def evalE3:LatLeDual Lᵒᵈ where
  rel A B := M.rel (ofDual B) (ofDual A)
  of_le h := M.of_le h
  inf A B := (congrArg (M.rel · _) (sup_comm (ofDual A) (ofDual B))).trans (M.sup _ _)
  sup A B := (congrArg (M.rel _) (inf_comm (ofDual A) (ofDual B))).trans (M.inf _ _)
  add h h' := (M.add (A := ofDual _) h' h).trans (add_comm _ _)
  strict h := M.strict h
/-- 改写得M.rel A B≤M.rel A' B -/
theorem relBd17 {A A':L} (h:A ≤ A') (B:L):M.rel A B ≤ M.rel A' B := by
  rw [← M.sup A, ← M.sup A', M.add le_sup_right (sup_le_sup_right h B)]
  exact le_add_self
/-- 改写得M.rel A B'≤M.rel A B -/
theorem relBd24 (A:L) {B B':L} (h:B ≤ B'):M.rel A B' ≤ M.rel A B := by
  rw [← M.inf A B, ← M.inf A B', M.add (inf_le_inf_left A h) inf_le_left]
  exact le_self_add
/-- 推出M.rel A B≤M.rel A' B' -/
theorem mono {A A' B B':L} (h:A ≤ A') (h':B' ≤ B):M.rel A B ≤ M.rel A' B' :=
  (M.relBd17 h B).trans (M.relBd24 A' h')
/-- 推出M.rel A C≤M.rel A B+M.rel B C -/
theorem relBd34 (A B C:L):M.rel A C ≤ M.rel A B+M.rel B C := by
  rw [← M.sup A B, ← M.inf B C, ← M.add inf_le_left le_sup_right]
  exact M.mono le_sup_left inf_le_right
/-- 改写得M.rel (A⊔B) C=M.rel A C -/
theorem rel33 (A:L) {B C:L} (h:B ≤ C):M.rel (A ⊔ B) C = M.rel A C := by
  rw [← M.sup, sup_assoc, sup_eq_right.2 h, M.sup]
/-- 改写得M.rel A (C⊓S)=M.rel A C -/
theorem rel30 {A S:L} (h:A ≤ S) (C:L):M.rel A (C ⊓ S) = M.rel A C := by
  rw [← M.inf, inf_comm C, ← inf_assoc, inf_eq_left.2 h, M.inf]
/-- 改写得A≤B⊔C -/
theorem aBd3 {A B C:L} (h:M.rel (A ⊔ B) C ≤ M.rel B C) (hfin:M.rel B C ≠ ∞):A ≤ B ⊔ C := by
  rw [← M.sup, M.add le_sup_right (sup_le_sup_right le_sup_right C), M.sup B C] at h
  have h0 := (ENNReal.add_le_add_iff_right hfin).1 (h.trans_eq (zero_add _).symm)
  exact le_sup_left.trans (le_sup_left.trans (M.strict (le_zero_iff.1 h0)))
/-- 高斯模型中有A≤B -/
theorem aLeB13 {A B:L} (h: ∀ ε > (0:ℝ≥0∞), M.rel A B ≤ ε):A ≤ B :=
  M.strict (le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense h))
variable [IsModularLattice L]
/-- 将和写作M.rel值 -/
theorem split {A B:L} (h:B ≤ A) (X:L):M.rel (A ⊔ X) (B ⊔ X)+M.rel (A ⊓ X) (B ⊓ X) = M.rel A B := by
  have h₁:M.rel (A ⊔ X) (B ⊔ X) = M.rel A (B ⊔ A ⊓ X) := by
    rw [M.rel33 A le_sup_right, ← M.inf, inf_comm A, sup_inf_assoc_of_le _ h, inf_comm X]
  have h₂:M.rel (A ⊓ X) (B ⊓ X) = M.rel (B ⊔ A ⊓ X) B := by
    rw [M.rel30 inf_le_right, sup_comm, M.sup]
  rw [h₁, h₂, ← M.add le_sup_left (sup_le h inf_le_left)]
/-- 用M.rel A B控制M.rel -/
theorem cardLeLog (A B X:L):M.rel (A ⊓ X) (B ⊓ X) ≤ M.rel A B := by
  rw [← M.inf A B, ← M.split inf_le_left X]
  exact le_add_left (M.relBd24 _ (inf_le_inf_right _ inf_le_right))
/-- 改写证环化简估计和的上界 -/
theorem relBd40 (A B A' B':L) :
    M.rel (A ⊔ A') (B ⊔ B')+M.rel (A ⊓ A') (B ⊓ B') ≤ M.rel A B+M.rel A' B' := by
  have key: ∀ {A B A' B':L}, B ≤ A → B' ≤ A' →
      M.rel (A ⊔ A') (B ⊔ B')+M.rel (A ⊓ A') (B ⊓ B') = M.rel A B+M.rel A' B' := fun {A B A' B'} h h' => by
    rw [M.add (sup_le_sup_right h B') (sup_le_sup_left h' A), M.add (inf_le_inf_right B' h) (inf_le_inf_left A h'),
      ← M.split h B', ← M.split h' A, sup_comm A' A, sup_comm B' A, inf_comm A' A, inf_comm B' A]
    ring
  rw [← M.sup A B, ← M.sup A' B', ← key le_sup_right le_sup_right]
  exact add_le_add (M.relBd17 (sup_le_sup le_sup_left le_sup_left) _)
    (M.relBd17 (inf_le_inf le_sup_left le_sup_left) _)
/-- 证rel对并次可加 -/
theorem relBd70 (A B A' B':L):M.rel (A ⊔ A') (B ⊔ B') ≤ M.rel A B+M.rel A' B' :=
  le_self_add.trans (M.relBd40 A B A' B')
/-- 证rel对交次可加 -/
theorem relBd38 (A B A' B':L):M.rel (A ⊓ A') (B ⊓ B') ≤ M.rel A B+M.rel A' B' :=
  le_add_self.trans (M.relBd40 A B A' B')
/-- 化简证证rel对并次可加 -/
theorem relBd27 (A A' B:L):M.rel (A ⊔ A') B ≤ M.rel A B+M.rel A' B := by
  simpa using M.relBd70 A B A' B
/-- 化简证证rel对交次可加 -/
theorem relBd46 (A B B':L):M.rel A (B ⊓ B') ≤ M.rel A B+M.rel A B' := by
  simpa using M.relBd38 A B A B'
/-- 归纳时用和式控制M.rel -/
theorem relBd44 [OrderBot L] {J:Type*} (s:Finset J) (A:J → L) (B:L) :
    M.rel (s.sup A) B ≤ ∑ j ∈ s, M.rel (A j) B := by
  induction s using Finset.cons_induction with
  | empty => simp [M.of_le bot_le]
  | cons j s hj ih => rw [sup_cons, sum_cons]; exact (M.relBd27 _ _ _).trans (by gcongr)
/-- 归纳时用和式控制M.rel -/
theorem relBd33 [OrderTop L] {J:Type*} (s:Finset J) (A:L) (B:J → L) :
    M.rel A (s.inf B) ≤ ∑ j ∈ s, M.rel A (B j) := by
  induction s using Finset.cons_induction with
  | empty => simp [M.of_le le_top]
  | cons j s hj ih => rw [inf_cons, sum_cons]; exact (M.relBd46 _ _ _).trans (by gcongr)
/-- 用交与并展开rel -/
theorem rel22 {A S B U K:L} (hA:A ≤ S ⊔ B) (hU:U ≤ S) (hB:B ≤ K) :
    M.rel A (U ⊔ K) = M.rel A (U ⊔ B ⊔ (S ⊓ K ⊔ B)) := by
  rw [← M.rel30 hA, sup_inf_assoc_of_le _ (hU.trans le_sup_left), inf_comm K, sup_comm S,
    sup_inf_assoc_of_le _ hB, sup_assoc, sup_comm (S ⊓ K), ← sup_assoc B, sup_idem]
/-- 推出M.rel A C=M.rel (A⊔B) (C⊔B) -/
theorem rel37 {A C S B:L} (hA:A ≤ S) (hC:C ≤ S) (hB:B ⊓ S ≤ C):M.rel A C = M.rel (A ⊔ B) (C ⊔ B) := by
  rw [M.rel33 _ le_sup_right, ← M.rel30 hA (C ⊔ B), sup_inf_assoc_of_le _ hC, sup_eq_left.2 hB]
end LatLeDual
end APF.FlatR.IsModularSupLeSupRight
end

/- P.M92125 -/
section
open Finset
open scoped ENNReal
namespace APF.FlatR.IsModularSupLeSupRight
/-- 赋予L×L'模律 -/
instance {L L':Type*} [Lattice L] [Lattice L'] [IsModularLattice L] [IsModularLattice L'] :
    IsModularLattice (L × L') where
  sup_inf_le_assoc_of_le _ _ h :=
    ⟨IsModularLattice.sup_inf_le_assoc_of_le _ h.1, IsModularLattice.sup_inf_le_assoc_of_le _ h.2⟩
variable {L:Type*} [Lattice L]
/-- 要求MonotoneIsLat含hs及ht -/
structure MonotoneIsLat (M:LatLeDual L) (s t v C:ℝ) (P₀ P₁ P Q₀ Q₁ Q:ℝ → L) (B:L):Prop where
  hs:0 < s
  ht:0 < t
  hst:s+t = 1
  hvAux:0 ≤ v
  hC:0 ≤ C
  monotone30:Monotone P₀
  monotone28:Monotone P₁
  end4:Monotone P
  monotone29:Monotone Q₀
  monotone26:Monotone Q₁
  mQ:Monotone Q
  col: ∀ a a', P (s*a+t*a') ≤ P₀ a ⊔ P₁ a' ⊔ B
  row: ∀ a a' Λ, Q₀ a ⊓ Q₁ a' ⊓ (P₀ Λ ⊔ P₁ Λ) ≤ Q (s*a+t*a')
  hBBd5:B ≤ Q₀ 0
  hBBd4:B ≤ Q₁ 0
  bot:B ≤ Q 0
  hRelEqOfReal: ∀ a a', M.rel (P₀ a) (Q₀ a') = .ofReal (v*Real.exp (a-a'))
  hRelEqOfReal_2: ∀ a a', M.rel (P₁ a) (Q₁ a') = .ofReal (v*Real.exp (a-a'))
  val: ∀ a a', M.rel (P a) (Q a') = .ofReal (v*Real.exp (a-a'))
  hRelLeOfReal_2: ∀ a a', M.rel (P₀ a) (Q₁ a') ≤ .ofReal (C*Real.exp (a-a'))
  hRelLeOfReal: ∀ a a', M.rel (P₁ a) (Q₀ a') ≤ .ofReal (C*Real.exp (a-a'))
namespace MonotoneIsLat
variable {M:LatLeDual L} {s t v C:ℝ} {P₀ P₁ P Q₀ Q₁ Q:ℝ → L} {B:L}
/-- 用col推出MonotoneIsLat -/
theorem symm (h:MonotoneIsLat M s t v C P₀ P₁ P Q₀ Q₁ Q B):MonotoneIsLat M t s v C P₁ P₀ P Q₁ Q₀ Q B :=
  { h with
    hs := h.ht, ht := h.hs, hst := by rw [add_comm, h.hst]
    monotone30 := h.monotone28, monotone28 := h.monotone30, monotone29 := h.monotone26, monotone26 := h.monotone29
    col := fun a a' => by rw [add_comm, sup_comm (P₁ a)]; exact h.col a' a
    row := fun a a' Λ => by rw [add_comm, sup_comm (P₁ Λ), inf_comm (Q₁ a)]; exact h.row a' a Λ
    hBBd5 := h.hBBd4, hBBd4 := h.hBBd5, hRelEqOfReal := h.hRelEqOfReal_2, hRelEqOfReal_2 := h.hRelEqOfReal, hRelLeOfReal_2 := h.hRelLeOfReal, hRelLeOfReal := h.hRelLeOfReal_2 }
/-- 用并定义evalEqZero -/
def evalEqZero (P₀ P₁ Q₀ Q₁:ℝ → L) (B T:L) (y a:ℝ):L × L :=
  (P₀ a ⊔ P₁ (a-y) ⊔ B, Q₀ a ⊓ Q₁ (a+y) ⊓ T)
variable (h:MonotoneIsLat M s t v C P₀ P₁ P Q₀ Q₁ Q B)
include h
/-- 线性组合证evalEqZero单调 -/
theorem monotone45 (T:L) (y:ℝ):Monotone (evalEqZero P₀ P₁ Q₀ Q₁ B T y) := fun _ _ hab =>
  ⟨sup_le_sup_right (sup_le_sup (h.monotone30 hab) (h.monotone28 (by linarith))) _,
    inf_le_inf_right _ (inf_le_inf (h.monotone29 hab) (h.monotone26 (by linarith)))⟩
/-- 用evalEqZero控制P (a-t*y) -/
theorem diagHxLe (T:L) (y a:ℝ):P (a-t*y) ≤ (evalEqZero P₀ P₁ Q₀ Q₁ B T y a).1 := by
  have e:a-t*y = s*a+t*(a-y) := by linear_combination (-a)*h.hst
  rw [e]; exact h.col _ _
variable [IsModularLattice L]
/-- 用Q b控制交 -/
theorem castTr {a a' Λ b:ℝ} (ha:0 ≤ a) (ha':0 ≤ a') (hb:s*a+t*a' ≤ b) :
    Q₀ a ⊓ Q₁ a' ⊓ (P₀ Λ ⊔ P₁ Λ ⊔ B) ≤ Q b := by
  have hB:B ≤ Q₀ a ⊓ Q₁ a' := le_inf (h.hBBd5.trans (h.monotone29 ha)) (h.hBBd4.trans (h.monotone26 ha'))
  have h0:0 ≤ s*a+t*a' := add_nonneg (mul_nonneg h.hs.le ha) (mul_nonneg h.ht.le ha')
  rw [inf_comm, sup_comm _ B, sup_inf_assoc_of_le _ hB, inf_comm]
  exact sup_le (h.bot.trans (h.mQ (h0.trans hb))) ((h.row a a' Λ).trans (h.mQ hb))
/-- 用Q b控制evalEqZero -/
theorem expBd13 {y a Λ b:ℝ} (hy:0 ≤ y) (ha:0 ≤ a) (hb:a+t*y ≤ b) :
    (evalEqZero P₀ P₁ Q₀ Q₁ B (P₀ Λ ⊔ P₁ Λ ⊔ B) y a).2 ≤ Q b :=
  h.castTr ha (add_nonneg ha hy) (le_of_eq_of_le (by linear_combination a*h.hst) hb)
/-- 用指数控制M.rel -/
theorem relEqReal32 {y a Λ:ℝ} (hy:0 ≤ y) (h0:0 ≤ a) (ha:a ≤ Λ) :
    M.rel (evalEqZero P₀ P₁ Q₀ Q₁ B (P₀ Λ ⊔ P₁ Λ ⊔ B) y a).1 (evalEqZero P₀ P₁ Q₀ Q₁ B (P₀ Λ ⊔ P₁ Λ ⊔ B) y a).2 ≤
      .ofReal (v+(v+2*C)*Real.exp (-y)) := by
  have hvAux := h.hvAux
  have hC := h.hC
  have hB:B ≤ Q₀ a ⊓ Q₁ (a+y) := le_inf (h.hBBd5.trans (h.monotone29 h0)) (h.hBBd4.trans (h.monotone26 (by linarith)))
  simp only [evalEqZero]
  rw [M.rel30 (sup_le_sup_right (sup_le_sup (h.monotone30 ha) (h.monotone28 (by linarith))) B), M.rel33 _ hB]
  have e₁:a-(a+y) = -y := by ring
  have e₂:a-y-a = -y := by ring
  have h₃:M.rel (P₁ (a-y)) (Q₁ (a+y)) ≤ .ofReal (v*Real.exp (-y)) := by
    rw [h.hRelEqOfReal_2]; gcongr; linarith
  calc _ ≤ M.rel (P₀ a) (Q₀ a)+M.rel (P₀ a) (Q₁ (a+y)) +
        (M.rel (P₁ (a-y)) (Q₀ a)+M.rel (P₁ (a-y)) (Q₁ (a+y))) :=
        (M.relBd27 _ _ _).trans (add_le_add (M.relBd46 _ _ _) (M.relBd46 _ _ _))
    _ ≤ .ofReal v + .ofReal (C*Real.exp (-y))+(.ofReal (C*Real.exp (-y)) + .ofReal (v*Real.exp (-y))) := by
        gcongr
        · simp [h.hRelEqOfReal]
        · simpa only [e₁] using h.hRelLeOfReal_2 a (a+y)
        · simpa only [e₂] using h.hRelLeOfReal (a-y) a
    _ = _ := by
        rw [← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add] <;> try positivity
        congr 1; ring
omit [IsModularLattice L] in
/-- 清分母时用差控制乘l的积 -/
theorem mulLeAdd33 {η:ℝ} (hη:0 ≤ η) {k l:ℕ} (hk:k ≤ l+1):l*η ≤ (l+1:ℕ)*(η/s)-t*(k*η) := by
  have hs := h.hs
  have ht := h.ht
  have hk':(k:ℝ) ≤ (l+1:ℕ) := by exact_mod_cast hk
  have e:η/s = η+t*(η/s) := by field_simp; linear_combination (-η)*h.hst
  have h₁:η ≤ η/s := by rw [e]; exact le_add_of_nonneg_right (by positivity)
  have h₂:k*η ≤ (l+1:ℕ)*(η/s) := by gcongr
  rw [e]; push_cast at *; nlinarith
omit [IsModularLattice L] in
/-- 清分母时用(i+q:ℕ)*η控制和 -/
theorem addBd279 {η:ℝ} (hη:0 ≤ η) {k i q n:ℕ} (hq:t*n ≤ q) (hn:i+q+k ≤ n) :
    i*(η/s)+t*(k*η) ≤ (i+q:ℕ)*η := by
  have hs := h.hs
  have ht := h.ht
  have hst := h.hst
  have hn':(i:ℝ)+q+k ≤ n := by exact_mod_cast hn
  have hk:(0:ℝ) ≤ k := k.cast_nonneg
  have h₁:t*(i+q+s*k) ≤ q := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ ht.le) hq
    nlinarith
  have h₂:i+s*t*k ≤ s*(i+q) := by
    have e:(i:ℝ) = s*i+t*i := by linear_combination (-i:ℝ)*hst
    have e':(q:ℝ) = s*q+t*q := by linear_combination (-q:ℝ)*hst
    nlinarith
  have h₃ := mul_le_mul_of_nonneg_right h₂ (div_nonneg hη hs.le)
  push_cast
  calc _ = (i+s*t*k)*(η/s) := by field_simp
    _ ≤ _ := h₃
    _ = _ := by field_simp
/-- 清分母时用M.rel控制指数 -/
theorem relBd29 {η Λ:ℝ} (hη:0 ≤ η) {k l n p q:ℕ} (hk:k ≤ l+1) (hn:l+1+k ≤ n) (hp:s*n ≤ p)
    (hq:t*n ≤ q) (hl:l+1 < p+q) {z:ℕ → L × L}
    (hz:LeSupLeLeft (fun i:ℕ => evalEqZero P₀ P₁ Q₀ Q₁ B (P₀ Λ ⊔ P₁ Λ ⊔ B) (k*η) (i*(η/s)))
      (fun j:ℕ => evalEqZero P₁ P₀ Q₁ Q₀ B (P₀ Λ ⊔ P₁ Λ ⊔ B) (k*η) (j*(η/t))) p q z) [BoundedOrder L] :
    M.rel ((P₀ (l*η) ⊔ B) ⊓ (P₁ (l*η) ⊔ B)) (P (l*η) ⊔ Q (l*η+η)) + .ofReal (v*Real.exp (-η)) ≤
      M.rel (z (l+1)).1 (z (l+1)).2 := by
  have hs := h.hs
  have ht := h.ht
  have hy:0 ≤ k*η := by positivity
  have level: ∀ i j:ℕ, s*(i*(η/s))+t*(j*(η/t)) = (i+j:ℕ)*η := fun i j => by
    push_cast; field_simp
  have e₁:l*η+η = (l+1:ℕ)*η := by push_cast; ring
  have up:(z (l+1)).2 ≤ Q (l*η+η) := by
    refine (hz.le _ hl (⊤, Q (l*η+η)) (fun i _ j _ e => ⟨le_top, ?_⟩) (fun i _ e => ⟨le_top, ?_⟩)
      (fun j _ e => ⟨le_top, ?_⟩)).2
    · refine le_trans ?_ (h.castTr (Λ := Λ) (a := i*(η/s)) (a' := j*(η/t)) (by positivity) (by positivity)
        (by rw [level i j, e, e₁]))
      exact le_inf (inf_le_inf (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_left))
        (inf_le_left.trans inf_le_right)
    · exact h.expBd13 hy (by positivity) (by rw [e₁, ← e]; exact h.addBd279 hη hq (by omega))
    · rw [sup_comm (P₀ Λ)]
      exact h.symm.expBd13 hy (by positivity) (by rw [e₁, ← e, add_comm p]; exact h.symm.addBd279 hη hp (by omega))
  have low:P (l*η) ≤ (z (l+1)).1 := by
    refine (hz.ge _ hl (P (l*η), ⊥) (fun i _ j _ e => ⟨?_, bot_le⟩) (fun _ => ⟨?_, bot_le⟩)
      (fun _ => ⟨?_, bot_le⟩)).1
    · obtain rfl:l = i+j := by omega
      rw [← level]
      exact (h.col _ _).trans (sup_le (sup_le_sup (le_sup_of_le_left le_sup_left) (le_sup_of_le_left le_sup_left))
        (le_sup_of_le_left le_sup_right))
    · exact (h.end4 (h.mulLeAdd33 hη hk)).trans (h.diagHxLe _ _ _)
    · exact (h.end4 (h.symm.mulLeAdd33 hη hk)).trans (h.symm.diagHxLe _ _ _)
  have meet:(P₀ (l*η) ⊔ B) ⊓ (P₁ (l*η) ⊔ B) ≤ (z (l+1)).1 := by
    have h₀: ∀ {a}, l*η ≤ a → (P₀ (l*η) ⊔ B) ⊓ (P₁ (l*η) ⊔ B) ≤ P₀ a ⊔ P₁ (a-k*η) ⊔ B := fun ha =>
      inf_le_left.trans (sup_le_sup_right (le_sup_of_le_left (h.monotone30 ha)) _)
    have h₁: ∀ {a}, l*η ≤ a → (P₀ (l*η) ⊔ B) ⊓ (P₁ (l*η) ⊔ B) ≤ P₁ a ⊔ P₀ (a-k*η) ⊔ B := fun ha =>
      inf_le_right.trans (sup_le_sup_right (le_sup_of_le_left (h.monotone28 ha)) _)
    refine (hz.ge _ hl (_, ⊥) (fun i _ j _ e => ⟨?_, bot_le⟩) (fun _ => ⟨h₀ ?_, bot_le⟩)
      (fun _ => ⟨h₁ ?_, bot_le⟩)).1
    · obtain rfl:l = i+j := by omega
      rcases le_total (i*(η/s)) (j*(η/t)) with hij | hij
      · refine le_sup_of_le_right (h₁ ?_)
        rw [← level]
        exact (add_le_add_left (mul_le_mul_of_nonneg_left hij hs.le) _).trans_eq (by rw [← add_mul, h.hst, one_mul])
      · refine le_sup_of_le_left (h₀ ?_)
        rw [← level]
        exact (add_le_add_right (mul_le_mul_of_nonneg_left hij ht.le) _).trans_eq (by rw [← add_mul, h.hst, one_mul])
    · exact (h.mulLeAdd33 hη hk).trans (sub_le_self _ (by positivity))
    · exact (h.symm.mulLeAdd33 hη hk).trans (sub_le_self _ (by positivity))
  have e₂: -η = l*η-(l*η+η) := by ring
  rw [e₂, ← h.val, ← M.sup (P _), ← M.sup _ (P _ ⊔ _), ← M.add le_sup_right le_sup_right, ← sup_assoc, M.sup]
  exact M.mono (sup_le meet low) up
/-- 选取a控制指数 -/
theorem smEqDep {η:ℝ} (hη:0 ≤ η) (k N:ℕ) (hN:0 < N) [BoundedOrder L]: ∃ a ≥ 0,
    M.rel ((P₀ a ⊔ B) ⊓ (P₁ a ⊔ B)) (P a ⊔ Q (a+η)) + .ofReal (v*Real.exp (-η)) ≤
      .ofReal ((N+2*k+3)/N*(v+(v+2*C)*Real.exp (-(k*η)))) := by
  have hs := h.hs
  have ht := h.ht
  have hvAux := h.hvAux
  have hC := h.hC
  set n := N+2*k+1 with hn
  set p := ⌈s*n⌉₊
  set q := ⌈t*n⌉₊
  have hp:s*n ≤ p := Nat.le_ceil _
  have hq:t*n ≤ q := Nat.le_ceil _
  have hsum:(n:ℝ) = s*n+t*n := by linear_combination (-n:ℝ)*h.hst
  have hle:n ≤ p+q := by exact_mod_cast (by linarith:(n:ℝ) ≤ p+q)
  have hgeAux:(p:ℝ)+q ≤ N+2*k+3 := by
    have h₁:(p:ℝ) < s*n+1 := Nat.ceil_lt_add_one (by positivity)
    have h₂:(q:ℝ) < t*n+1 := Nat.ceil_lt_add_one (by positivity)
    have h₃:(n:ℝ) = N+2*k+1 := by rw [hn]; push_cast; ring
    linarith
  set Λ := p*(η/s)+q*(η/t)
  set w := v+(v+2*C)*Real.exp (-(k*η))
  have hw:0 ≤ w := by positivity
  obtain ⟨z, hz, hsum⟩ := rangeBd8 (fun A:L × L => M.rel A.1 A.2) (fun A A' => M.relBd40 _ _ _ _)
    (x := fun i:ℕ => evalEqZero P₀ P₁ Q₀ Q₁ B (P₀ Λ ⊔ P₁ Λ ⊔ B) (k*η) (i*(η/s)))
    (y := fun j:ℕ => evalEqZero P₁ P₀ Q₁ Q₀ B (P₀ Λ ⊔ P₁ Λ ⊔ B) (k*η) (j*(η/t)))
    (fun i j hij => h.monotone45 _ _ (by gcongr)) (fun i j hij => h.symm.monotone45 _ _ (by gcongr)) p q
  have hsum': ∑ m ∈ range (p+q), M.rel (z m).1 (z m).2 ≤ .ofReal ((N+2*k+3)*w) := by
    refine hsum.trans ((add_le_add (sum_le_card_nsmul _ _ (.ofReal w) fun i hi => ?_)
      (sum_le_card_nsmul _ _ (.ofReal w) fun j hj => ?_)).trans ?_)
    · have hi := (mem_range.1 hi).le
      exact h.relEqReal32 (by positivity) (by positivity) (le_add_of_le_of_nonneg (by gcongr) (by positivity))
    · have hj := (mem_range.1 hj).le
      rw [sup_comm (P₀ Λ)]
      exact h.symm.relEqReal32 (by positivity) (by positivity) (le_add_of_nonneg_of_le (by positivity) (by gcongr))
    · rw [card_range, card_range, ← add_nsmul, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
      gcongr; exact_mod_cast hgeAux
  have hmid: ∑ m ∈ Ico (k+1) (k+1+N), M.rel (z m).1 (z m).2 ≤
      ∑ _m ∈ Ico (k+1) (k+1+N), ENNReal.ofReal ((N+2*k+3)/N*w) := by
    refine (sum_le_sum_of_subset fun m hm => mem_range.2 (by have := mem_Ico.1 hm; omega)).trans (hsum'.trans ?_)
    rw [sum_const, Nat.card_Ico, add_tsub_cancel_left, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
    refine le_of_eq (congrArg _ ?_)
    have:(N:ℝ) ≠ 0 := by positivity
    field_simp
  obtain ⟨m, hm, hm'⟩ := ENNReal.exists_le_of_sum_le (nonempty_Ico.2 (by omega)) hmid
  have hm := mem_Ico.1 hm
  obtain ⟨l, rfl⟩: ∃ l, m = l+1 := ⟨m-1, by omega⟩
  exact ⟨_, by positivity, (h.relBd29 hη (by omega) (by omega) hp hq (by omega) hz).trans hm'⟩
/-- 选取a控制M.rel -/
theorem relLeOfReal {ε:ℝ} (hε:0 < ε) [BoundedOrder L] :
    ∃ a ≥ 0, M.rel ((P₀ a ⊔ B) ⊓ (P₁ a ⊔ B)) (P a ⊔ Q (a+1)) ≤ .ofReal ε := by
  have hvAux := h.hvAux
  have hC := h.hC
  obtain ⟨η, hη, hη₁, hAckMem⟩: ∃ η:ℝ, 0 < η ∧ η ≤ 1 ∧ v*η ≤ ε/3 := by
    refine ⟨min 1 (ε/3/(v+1)), by positivity, min_le_left _ _, ?_⟩
    calc _ ≤ (v+1)*(ε/3/(v+1)) := mul_le_mul (by linarith) (min_le_right _ _) (by positivity) (by positivity)
      _ = _ := by field_simp
  obtain ⟨k, hk⟩: ∃ k:ℕ, (v+2*C)*Real.exp (-(k*η)) ≤ ε/3 := by
    have:Filter.Tendsto (fun k:ℕ => (v+2*C)*Real.exp (-(k*η))) Filter.atTop (nhds ((v+2*C)*0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hη)).const_mul _
    exact (this.eventually (ge_mem_nhds (by rw [mul_zero]; positivity))).exists
  set w := v+(v+2*C)*Real.exp (-(k*η)) with hw
  obtain ⟨N, hN⟩ := exists_nat_gt ((2*k+3)*w/(ε/3))
  have hN₀:(0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
  obtain ⟨a, ha₀, ha⟩ := h.smEqDep hη.le k N (by exact_mod_cast hN₀)
  have spanUniv_33:(N+2*k+3)/N*w ≤ ε+v*Real.exp (-η) := by
    have h₁:(2*k+3)*w/N ≤ ε/3 := by
      rw [div_lt_iff₀ (by positivity)] at hN
      rw [div_le_iff₀ hN₀]; linarith
    have h₂:v*(1-η) ≤ v*Real.exp (-η) := by gcongr; linarith [Real.add_one_le_exp (-η)]
    have h₃:(N+2*k+3)/N*w = w+(2*k+3)*w/N := by field_simp; ring
    linarith
  refine ⟨a, ha₀, (M.relBd24 _ (sup_le_sup_left (h.mQ (by linarith:a+η ≤ a+1)) _)).trans ?_⟩
  have ha' := ha.trans (ENNReal.ofReal_le_ofReal spanUniv_33)
  rwa [ENNReal.ofReal_add hε.le (by positivity), ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top] at ha'
end MonotoneIsLat
end APF.FlatR.IsModularSupLeSupRight
end

/- P.M60324 -/
section
open Filter Topology Set
noncomputable section
namespace APF.SkelPar
variable {ρ κ:Type} [Fintype ρ] [Fintype κ] {v:Matrix ρ κ ℤ} {sh:κ → ℝ} {w:Matrix ρ κ ℝ}
/-- 由univ.pi构造expE -/
def expE (ρ κ:Type):Set (ρ → κ → ℝ) := univ.pi fun _ => univ.pi fun _ => Icc 0 1
omit [Fintype ρ] [Fintype κ] in
/-- 高斯模型中expE ρ κ紧 -/
theorem isCptExpId:IsCompact (expE ρ κ) := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
/-- 高斯模型中有w∈expE ρ κ -/
theorem subIff14 (h:IsRowAllocation v sh w):w ∈ expE ρ κ := fun j _ i _ =>
  ⟨h.nonneg j i, (Finset.single_le_sum (fun k _ => h.nonneg j k) (Finset.mem_univ i)).trans_eq (h.row j)⟩
/-- 展开证函数连续 -/
theorem cont14 (v:Matrix ρ κ ℤ):Continuous fun w:ρ → κ → ℝ => logEntropy v w := by
  unfold logEntropy
  fun_prop
/-- 求和保持IsRowAllocation -/
theorem tendstoGt36 {I:Type*} {l:Filter I} [l.NeBot] {s:I → κ → ℝ} {u:I → ρ → κ → ℝ}
    (h: ∀ᶠ i in l, IsRowAllocation v (s i) (u i)) {w:ρ → κ → ℝ} (lim:Tendsto u l (𝓝 w)) :
    IsRowAllocation v (fun k => ∑ j, w j k) w ∧ ∀ k, Tendsto (fun i => s i k) l (𝓝 (∑ j, w j k)) := by
  have entry: ∀ j k, Tendsto (fun i => u i j k) l (𝓝 (w j k)) := fun j k =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 lim j) k
  refine ⟨⟨fun j k => ge_of_tendsto (entry j k) (h.mono fun i hi => hi.nonneg j k), fun j k hvAux => ?_, fun j => ?_,
    fun _ => rfl⟩, fun k => ?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (entry j k) tendsto_const_nhds (h.mono fun i hi => hi.supp j k hvAux)
  · exact tendsto_nhds_unique_of_eventuallyEq (tendsto_finsetSum _ fun k _ => entry j k) tendsto_const_nhds
      (h.mono fun i hi => hi.row j)
  · exact (tendsto_finsetSum _ fun j _ => entry j k).congr' (h.mono fun i hi => hi.col k)
/-- 改写证选sh使和式不超J' β -/
theorem sumBd52 {I:Type*} {l:Filter I} [l.NeBot] {β₀:κ → ℝ} {J:I → (κ → ℝ) → ℝ}
    {J':(κ → ℝ) → ℝ} {d e:I → ℝ} {d':ℝ} (hJA: ∀ β, Tendsto (fun i => J i β) l (𝓝 (J' β)))
    (hd:Tendsto d l (𝓝 d')) (he:Tendsto e l (𝓝 0))
    (h: ∀ᶠ i in l, ∃ sh w, (∀ β, J i β₀ + ∑ k, sh k*(β k-β₀ k) ≤ J i β) ∧ IsRowAllocation v sh w ∧
      d i ≤ logEntropy v w+e i) :
    ∃ sh w, (∀ β, J' β₀ + ∑ k, sh k*(β k-β₀ k) ≤ J' β) ∧ IsRowAllocation v sh w ∧ d' ≤ logEntropy v w := by
  obtain ⟨s, hs⟩ := h.choice
  obtain ⟨u, hu⟩ := hs.choice
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le l
  replace hu := hu.filter_mono hU
  obtain ⟨w, -, lim⟩ := isCptExpId.ultrafilter_le_nhds' (U.map u) (hu.mono fun i hi => subIff14 hi.2.1)
  obtain ⟨cardBd3, share⟩ := tendstoGt36 (hu.mono fun i hi => hi.2.1) lim
  refine ⟨_, w, fun β => ?_, cardBd3, ?_⟩
  · exact le_of_tendsto_of_tendsto
      (((hJA β₀).mono_left hU).add (tendsto_finsetSum _ fun k _ => (share k).mul_const _))
      ((hJA β).mono_left hU) (hu.mono fun i hi => hi.1 β)
  · have dimA := (((cont14 v).tendsto w).comp lim).add (he.mono_left hU)
    rw [add_zero] at dimA
    exact le_of_tendsto_of_tendsto (hd.mono_left hU) dimA (hu.mono fun i hi => hi.2.2)
end APF.SkelPar
end
end

/- P.M52437 -/
section
open MeasureTheory Filter Topology ProbabilityTheory
namespace APF
/-- 推出0≤gsPosPart d ϑ -/
theorem valNonneg126 (d ϑ:ℝ):0 ≤ gsPosPart d ϑ :=
  integral_nonneg fun _ => le_max_right _ _
/-- 用指数控制gsPosPart -/
theorem expBd104 (d ϑ:ℝ) :
    gsPosPart d ϑ ≤ (∫ z, Real.exp (d*z) ∂gaussianReal 0 1)*Real.exp (-ϑ) := by
  rw [gsPosPart, ← integral_mul_const]
  refine integral_mono_of_nonneg (.of_forall fun _ => le_max_right _ _)
    ((integrable_exp_mul_gaussianReal d).mul_const _) (.of_forall fun z => ?_)
  refine max_le ?_ (by positivity)
  simp only [← Real.exp_add, ← sub_eq_add_neg]
  linarith [Real.add_one_le_exp (d*z-ϑ)]
/-- 化简证极限为零 -/
theorem tendstoTop6 (d:ℝ):Tendsto (gsPosPart d) atTop (𝓝 0) := by
  refine squeeze_zero (valNonneg126 d) (expBd104 d) ?_
  simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (∫ z, Real.exp (d*z) ∂gaussianReal 0 1)
/-- 由单调性证g可积 -/
theorem intOnIoi3 {g:ℝ → ℝ} (anti:Antitone g) (h₀: ∀ r, 0 ≤ g r) {d:ℝ}
    (h: ∀ r, g r ≤ gsPosPart d r):IntegrableOn g (Set.Ioi 0) := by
  refine Integrable.mono' ((integrableOn_exp_neg_Ioi 0).const_mul (∫ z, Real.exp (d*z) ∂gaussianReal 0 1))
    anti.measurable.aestronglyMeasurable (.of_forall fun r => ?_)
  rw [Real.norm_of_nonneg (h₀ r)]
  exact (h r).trans (expBd104 d r)
end APF
end

/- P.M09626 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace SupLeSupLeLeft
variable {ρ κ:Type} [Fintype ρ] [Fintype κ] (v:Matrix ρ κ ℤ)
/-- 展开证logEntropy v连续 -/
theorem cont31:Continuous (logEntropy v) := by
  unfold logEntropy
  refine continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ => ?_
  have h:Continuous fun w:Matrix ρ κ ℝ => w j i := (continuous_apply i).comp (continuous_apply j)
  exact (h.mul continuous_const).add (Real.continuous_negMulLog.comp h)
/-- 用条件集定义mat370 -/
def mat370 (sh:κ → ℝ):Set (Matrix ρ κ ℝ) :=
  {w | (∀ j i, 0 ≤ w j i) ∧ (∀ j i, v j i = 0 → w j i = 0) ∧ (∀ j, ∑ i, w j i = 1) ∧ ∀ i, ∑ j, w j i ≤ sh i}
/-- 化简证mat370 v sh闭 -/
theorem isClMat2 (sh:κ → ℝ):IsClosed (mat370 v sh) := by
  have h: ∀ j i, Continuous fun w:Matrix ρ κ ℝ => w j i := fun j i =>
    (continuous_apply i).comp (continuous_apply j)
  simp only [mat370, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_iInter fun j => isClosed_iInter fun i => isClosed_le continuous_const (h j i)).inter
    ((isClosed_iInter fun j => isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (h j i) continuous_const).inter
    ((isClosed_iInter fun j => isClosed_eq (continuous_finsetSum _ fun i _ => h j i) continuous_const).inter
    (isClosed_iInter fun i => isClosed_le (continuous_finsetSum _ fun j _ => h j i) continuous_const)))
/-- 高斯模型中mat370 v sh紧 -/
theorem isCptMat (sh:κ → ℝ):IsCompact (mat370 v sh) := by
  have hc:IsCompact (Set.Icc (fun _ _ => 0) (fun _ _ => 1):Set (ρ → κ → ℝ)) := isCompact_Icc
  refine hc.of_isClosed_subset (isClMat2 v sh) fun w hw => ⟨fun j i => hw.1 j i, fun j i => ?_⟩
  exact (Finset.single_le_sum (fun i _ => hw.1 j i) (Finset.mem_univ i)).trans (hw.2.2.1 j).le
variable {v}
/-- 推出w∈mat370 v hSmEqMat -/
theorem wMemMat {sh hSmEqMat:κ → ℝ} {w:Matrix ρ κ ℝ} (h:IsRowAllocation v sh w) (le: ∀ i, sh i ≤ hSmEqMat i) :
    w ∈ mat370 v hSmEqMat := ⟨h.nonneg, h.supp, h.row, fun i => (h.col i).trans_le (le i)⟩
/-- 双向比较得IsRowAllocation v sh w -/
theorem cardComm {sh:κ → ℝ} (hs: ∑ i, sh i ≤ Fintype.card ρ) {w:Matrix ρ κ ℝ}
    (h:w ∈ mat370 v sh):IsRowAllocation v sh w := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun i => ?_⟩
  have e: ∑ i, ∑ j, w j i = Fintype.card ρ := by
    rw [Finset.sum_comm]
    simp [h.2.2.1]
  exact (Finset.sum_eq_sum_iff_of_le fun i _ => h.2.2.2 i).1
    (le_antisymm (Finset.sum_le_sum fun i _ => h.2.2.2 i) (hs.trans e.ge)) i (Finset.mem_univ i)
/-- 选取w控制d a -/
theorem eNNRealBd5 {A:Type*} [Nonempty A] {sh:κ → ℝ} (hs: ∑ i, sh i ≤ Fintype.card ρ) (d:A → ℝ≥0∞)
    (h: ∀ a, ∀ ε > 0, ∃ w ∈ mat370 v fun i => sh i+ε,
      d a ≤ ENNReal.ofReal (logEntropy v w)+ENNReal.ofReal ε) :
    ∃ w, IsRowAllocation v sh w ∧ ∀ a, d a ≤ ENNReal.ofReal (logEntropy v w) := by
  have one: ∀ a, ∃ w ∈ mat370 v sh, d a ≤ ENNReal.ofReal (logEntropy v w) := fun a => by
    choose w hw hd using fun k:ℕ => h a (1/((k:ℝ)+1)) Nat.one_div_pos_of_nat
    have hw₁: ∀ k, w k ∈ mat370 v fun i => sh i+1 := fun k =>
      ⟨(hw k).1, (hw k).2.1, (hw k).2.2.1, fun i => ((hw k).2.2.2 i).trans <| by
        have:1/((k:ℝ)+1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) k]
        linarith⟩
    have:FirstCountableTopology (Matrix ρ κ ℝ) := inferInstanceAs (FirstCountableTopology (ρ → κ → ℝ))
    obtain ⟨w₀, h₀, φ, hφ, lim⟩ := (isCptMat v _).tendsto_subseq hw₁
    have hε:Tendsto (fun k => 1/((φ k:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    refine ⟨w₀, ⟨h₀.1, h₀.2.1, h₀.2.2.1, fun i => ?_⟩, ?_⟩
    · have hc:Continuous fun w:Matrix ρ κ ℝ => ∑ j, w j i :=
        continuous_finsetSum _ fun j _ => (continuous_apply i).comp (continuous_apply j)
      refine le_of_tendsto_of_tendsto' ((hc.tendsto w₀).comp lim) ?_ fun k => (hw (φ k)).2.2.2 i
      simpa using hε.const_add (sh i)
    · refine ge_of_tendsto' (x := atTop) ?_ fun k => hd (φ k)
      simpa using (ENNReal.tendsto_ofReal (((cont31 v).tendsto w₀).comp lim)).add
        (ENNReal.tendsto_ofReal hε)
  obtain ⟨w₁, h₁, -⟩ := one (Classical.arbitrary A)
  obtain ⟨w, hw, max⟩ := (isCptMat v sh).exists_isMaxOn ⟨w₁, h₁⟩ (cont31 v).continuousOn
  refine ⟨w, cardComm hs hw, fun a => ?_⟩
  obtain ⟨w', h', le⟩ := one a
  exact le.trans (ENNReal.ofReal_le_ofReal (max h'))
end SupLeSupLeLeft
end APF
end
end

/- P.M82397 -/
section
open Filter Topology MeasureTheory Set
namespace APF
/-- 分情形证线性组合得g y≤0 -/
theorem valNonpos13 {g:ℝ → ℝ} {x z:ℝ} (hxz:x ≤ z) (cont:ContinuousOn g (Icc x z))
    (mid: ∀ c h, 0 ≤ h → x ≤ c-h → c+h ≤ z → 2*g c ≤ g (c-h)+g (c+h)) (hx:g x = 0) (hz:g z = 0) :
    ∀ y ∈ Icc x z, g y ≤ 0 := by
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hxz) cont
  suffices g c ≤ 0 from fun y hy => (hmax hy).trans this
  rcases le_total (c-x) (z-c) with h | h
  · have h₁ := mid c (c-x) (sub_nonneg.2 hc.1) (by linarith) (by linarith)
    have h₂:g (c+(c-x)) ≤ g c := hmax ⟨by linarith [hc.1], by linarith⟩
    rw [sub_sub_cancel, hx] at h₁
    linarith
  · have h₁ := mid c (z-c) (sub_nonneg.2 hc.2) (by linarith) (by linarith)
    have h₂:g (c-(z-c)) ≤ g c := hmax ⟨by linarith, by linarith [hc.2]⟩
    rw [add_sub_cancel, hz] at h₁
    linarith
/-- 由单调性得ConvexOn ℝ (Ici 0) f -/
theorem convexIci2 {f:ℝ → ℝ} (cont:ContinuousOn f (Ici 0))
    (mid: ∀ c h, 0 ≤ h → 0 ≤ c-h → 2*f c ≤ f (c-h)+f (c+h)):ConvexOn ℝ (Ici 0) f := by
  refine LinearOrder.convexOn_of_lt (convex_Ici 0) fun x hx z _ hxz a b ha hb hab => ?_
  obtain rfl:a = 1-b := by linarith
  obtain ⟨s, hs⟩: ∃ s, f z-f x = s*(z-x) := ⟨_, (div_mul_cancel₀ _ (sub_pos.2 hxz).ne').symm⟩
  have key := valNonpos13 (g := fun y => f y-f x-s*(y-x)) hxz.le
    (((cont.mono fun y (hy:y ∈ Icc x z) => hx.trans hy.1).sub continuousOn_const).sub (by fun_prop))
    (fun c h h₀ h₁ _ => by linarith [mid c h h₀ (hx.trans h₁)]) (by simp) (by linarith)
    ((1-b)*x+b*z) ⟨by nlinarith, by nlinarith⟩
  have e:s*((1-b)*x+b*z-x) = b*(f z-f x) := by rw [hs]; ring
  simp only [smul_eq_mul]
  linarith
/-- 对n归纳得l a=a*l 1 -/
theorem mul277 {l:ℝ → ℝ} (haddAux: ∀ a b, 0 ≤ a → 0 ≤ b → l (a+b) = l a+l b)
    (hpos: ∀ a, 0 ≤ a → 0 ≤ l a) {a:ℝ} (ha:0 ≤ a):l a = a*l 1 := by
  have h0:l 0 = 0 := by simpa using haddAux 0 0 le_rfl le_rfl
  have hn: ∀ (n:ℕ) b, 0 ≤ b → l (n*b) = n*l b := fun n b hb => by
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [Nat.cast_succ, add_one_mul, haddAux _ _ (by positivity) hb, ih, add_one_mul]
  have mono: ∀ b c, 0 ≤ b → b ≤ c → l b ≤ l c := fun b c hb hbc => by
    have := haddAux b (c-b) hb (sub_nonneg.2 hbc)
    rw [add_sub_cancel] at this
    linarith [hpos (c-b) (sub_nonneg.2 hbc)]
  have key: ∀ n:ℕ, n * |l a-a*l 1| ≤ l 1 := fun n => by
    have hna:0 ≤ n*a := by positivity
    have h₁ := Nat.floor_le hna
    have h₂ := (Nat.lt_floor_add_one (n*a)).le
    have h₃ := mono _ _ (Nat.cast_nonneg _) h₁
    have h₄ := mono _ _ hna h₂
    have h₅ := hn ⌊n*a⌋₊ 1 zero_le_one
    have h₆ := haddAux (⌊n*a⌋₊ : ℝ) 1 (Nat.cast_nonneg _) zero_le_one
    have h₇ := hpos 1 zero_le_one
    rw [mul_one] at h₅
    rw [hn n a ha] at h₃ h₄
    rw [← abs_of_nonneg (Nat.cast_nonneg n:(0:ℝ) ≤ n), ← abs_mul, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right h₁ h₇, mul_le_mul_of_nonneg_right h₂ h₇]
  by_contra hNeA
  obtain ⟨n, hlt⟩ := exists_nat_gt (l 1 / |l a-a*l 1|)
  exact (key n).not_gt ((div_lt_iff₀ (abs_pos.2 (sub_ne_zero.2 hNeA))).1 hlt)
/-- 改写证积分的上下界 -/
theorem mulLeInt2 {r:ℝ → ℝ} (anti:Antitone r) {x y:ℝ} (h:x ≤ y) :
    (y-x)*r y ≤ ∫ b in x..y, r b ∧ ∫ b in x..y, r b ≤ (y-x)*r x := by
  have h₁ := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => r y) h intervalIntegrable_const
    anti.intervalIntegrable fun b hb => anti hb.2
  have h₂ := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ => r x) h anti.intervalIntegrable
    intervalIntegrable_const fun b hb => anti hb.1
  rw [intervalIntegral.integral_const, smul_eq_mul] at h₁ h₂
  exact ⟨h₁, h₂⟩
/-- 归纳得V c-V a=∫ b in a..c,r b -/
theorem subEqIntg {V r:ℝ → ℝ} (anti:Antitone r) {a c:ℝ} (hac:a ≤ c)
    (h: ∀ x y, a ≤ x → x ≤ y → (y-x)*r y ≤ V y-V x ∧ V y-V x ≤ (y-x)*r x) :
    V c-V a = ∫ b in a..c, r b := by
  have step: ∀ δ, 0 ≤ δ → ∀ n:ℕ,
      |V (a+n*δ)-V a - ∫ b in a..(a+n*δ), r b| ≤ δ*(r a-r (a+n*δ)) := fun δ hδ n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have hx:a ≤ a+n*δ := le_add_of_nonneg_right (by positivity)
      have hy:a+n*δ ≤ a+n*δ+δ := le_add_of_nonneg_right hδ
      have h₁ := h _ _ hx hy
      have h₂ := mulLeInt2 anti hy
      rw [Nat.cast_succ, add_one_mul, ← add_assoc, ← intervalIntegral.integral_add_adjacent_intervals
        (b := a+n*δ) anti.intervalIntegrable anti.intervalIntegrable]
      rw [add_sub_cancel_left] at h₁ h₂
      rw [abs_le] at ih ⊢
      constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, ih.1, ih.2]
  have lim:Tendsto (fun n:ℕ => (c-a)/n*(r a-r c)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (c-a)).mul_const (r a-r c)
  rw [← sub_eq_zero, ← abs_nonpos_iff]
  refine ge_of_tendsto lim ((eventually_gt_atTop 0).mono fun n hn => ?_)
  have := step ((c-a)/n) (div_nonneg (sub_nonneg.2 hac) n.cast_nonneg) n
  rwa [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne'), add_sub_cancel] at this
/-- 由trans_le推得tendstoGtTop28 -/
theorem tendstoGtTop28 {f:ℝ → ℝ} {r:ℝ} (conv:ConvexOn ℝ (Ici 0) f) (pos: ∀ x, 0 ≤ f x)
    (le: ∀ x, 0 ≤ x → f x ≤ x*r) (lim:Tendsto (fun x => f (x+1)-f x) atTop (𝓝 r)) :
    Tendsto (fun x => f x/x) atTop (𝓝 r) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨ψ, hψ, hd⟩ := ((eventually_ge_atTop 0).and (lim.eventually_const_lt ha)).exists
    have low:Tendsto (fun x:ℝ => (1-ψ/x)*(f (ψ+1)-f ψ)) atTop (𝓝 (f (ψ+1)-f ψ)) := by
      simpa using ((tendsto_const_nhds (x := ψ)).div_atTop tendsto_id |>.const_sub 1).mul_const (f (ψ+1)-f ψ)
    filter_upwards [low.eventually_const_lt hd, eventually_ge_atTop (ψ+1)] with x hx hgeAux
    have hx₀:0 < x := by linarith
    have slope := conv.secant_mono (a := ψ) (x := ψ+1) (y := x) hψ (mem_Ici.2 (by linarith)) hx₀.le
      (by linarith) (by linarith) hgeAux
    rw [add_sub_cancel_left, div_one, le_div_iff₀ (by linarith)] at slope
    refine hx.trans_le ?_
    rw [one_sub_div hx₀.ne', div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith [pos ψ]) hx₀.le
  · filter_upwards [eventually_gt_atTop 0] with x hx
    refine lt_of_le_of_lt ?_ ha
    rw [div_le_iff₀' hx]
    exact le x hx.le
end APF
end

/- P.M55032 -/
section
open MeasureTheory Set
noncomputable section
namespace APF
/-- 用差定义evRange -/
private def evRange (s b:ℝ):ℝ := (if b ≤ s then 1 else 0)-if b < 0 then 1 else 0
/-- 逐点，把evRange s化为差 -/
private theorem iocE (s:ℝ):evRange s = fun b => (Icc 0 s).indicator 1 b-(Ioo s 0).indicator 1 b := by
  funext b
  simp only [evRange, indicator, mem_Icc, mem_Ioo, Pi.one_apply]
  by_cases h₁:b ≤ s <;> by_cases h₂:b < 0 <;> simp [h₁, h₂, not_le.1, not_lt.1, not_lt.2, not_le.2]
/-- 分类，把绝对值化为和 -/
private theorem ioc6 (s b:ℝ): |evRange s b| = (Icc 0 s).indicator 1 b+(Ioo s 0).indicator 1 b := by
  simp only [evRange, indicator, mem_Icc, mem_Ioo, Pi.one_apply]
  by_cases h₁:b ≤ s <;> by_cases h₂:b < 0 <;> simp [h₁, h₂, not_le.1, not_lt.1, not_lt.2, not_le.2]
/-- 高斯模型中indicator可积 -/
private theorem intgIcc (a b:ℝ):Integrable ((Icc a b).indicator (1:ℝ → ℝ)) :=
  (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
/-- 高斯模型中indicator可积 -/
private theorem intgIoo (a b:ℝ):Integrable ((Ioo a b).indicator (1:ℝ → ℝ)) :=
  (integrableOn_const measure_Ioo_lt_top.ne).integrable_indicator measurableSet_Ioo
/-- 改写得∫ b,evRange s b=s -/
private theorem ioiEqPow (s:ℝ): ∫ b, evRange s b = s := by
  rw [iocE, integral_sub (intgIcc _ _) (intgIoo _ _), integral_indicator_one measurableSet_Icc,
    integral_indicator_one measurableSet_Ioo, Real.volume_real_Icc, Real.volume_real_Ioo, sub_zero, zero_sub,
    max_zero_sub_max_neg_zero_eq_self]
/-- 化简得∫ b,|evRange s b|=|s| -/
private theorem int6 (s:ℝ): ∫ b, |evRange s b| = |s| := by
  simp only [ioc6]
  rw [integral_add (intgIcc _ _) (intgIoo _ _), integral_indicator_one measurableSet_Icc,
    integral_indicator_one measurableSet_Ioo, Real.volume_real_Icc, Real.volume_real_Ioo, sub_zero, zero_sub,
    max_zero_add_max_neg_zero_eq_abs_self]
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ] {X:Ω → ℝ}
omit [IsProbabilityMeasure μ] in
/-- 化简证evRange可积 -/
private theorem intgGtVolume (hX:Measurable X) (int:Integrable X μ) :
    Integrable (fun q:Ω × ℝ => evRange (X q.1) q.2) (μ.prod volume) := by
  have measGt:Measurable fun q:Ω × ℝ => evRange (X q.1) q.2 := by
    refine Measurable.sub ?_ ?_
    · exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) measurable_const measurable_const
    · exact Measurable.ite (measurableSet_lt measurable_snd measurable_const) measurable_const measurable_const
  refine (integrable_prod_iff measGt.aestronglyMeasurable).2 ⟨.of_forall fun ω => ?_, ?_⟩
  · simp only [iocE]
    exact (intgIcc _ _).sub (intgIoo _ _)
  · simpa only [Real.norm_eq_abs, int6] using int.abs
/-- 逐点，将差展开为积分 -/
private theorem realEqInt2 (hX:Measurable X) (b:ℝ) :
    μ.real {ω | b ≤ X ω}-(if b < 0 then 1 else 0) = ∫ ω, evRange (X ω) b ∂μ := by
  have hm:MeasurableSet {ω | b ≤ X ω} := measurableSet_le measurable_const hX
  have e:(fun ω => if b ≤ X ω then (1:ℝ) else 0) = {ω | b ≤ X ω}.indicator 1 := by
    funext ω
    simp [indicator]
  simp only [evRange]
  rw [integral_sub (e ▸ (integrable_const 1).indicator hm) (integrable_const _), e, integral_indicator_one hm,
    integral_const, probReal_univ, one_smul]
/-- 证明1:ℝ可积 -/
theorem integrableGtReal (hX:Measurable X) (int:Integrable X μ) :
    Integrable fun b => μ.real {ω | b ≤ X ω}-if b < 0 then (1:ℝ) else 0 := by
  simp only [realEqInt2 hX]
  exact (intgGtVolume hX int).integral_prod_right
/-- 由realEqInt2推得realEqInt -/
theorem realEqInt (hX:Measurable X) (int:Integrable X μ) :
    ∫ b, (μ.real {ω | b ≤ X ω}-if b < 0 then (1:ℝ) else 0) = ∫ ω, X ω ∂μ := by
  simp only [realEqInt2 hX]
  rw [← integral_integral_swap (intgGtVolume hX int)]
  simp only [ioiEqPow]
end APF
end
end

/- P.M81645 -/
section
open MeasureTheory Filter Topology Complex Asymptotics
noncomputable section
namespace APF.IsProbabilityLp
/-- 由induction_on推得prodLeCard6 -/
theorem prodLeCard6 {ι:Type*} (s:Finset ι) {a b:ι → ℂ} (ha: ∀ c, ‖a c‖ ≤ 1)
    (hb: ∀ c, ‖b c‖ ≤ 1): ‖∏ c ∈ s, a c - ∏ c ∈ s, b c‖ ≤ ∑ c ∈ s, ‖a c-b c‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    have hA: ‖∏ d ∈ s, a d‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun d _ => ha d
    rw [Finset.prod_insert hc, Finset.prod_insert hc, Finset.sum_insert hc]
    calc ‖a c * ∏ d ∈ s, a d-b c * ∏ d ∈ s, b d‖
        = ‖(a c-b c) * ∏ d ∈ s, a d+b c*(∏ d ∈ s, a d - ∏ d ∈ s, b d)‖ := by congr 1; ring
      _ ≤ ‖a c-b c‖ * ‖∏ d ∈ s, a d‖ + ‖b c‖ * ‖∏ d ∈ s, a d - ∏ d ∈ s, b d‖ := by
          simpa only [norm_mul] using norm_add_le ((a c-b c) * ∏ d ∈ s, a d) (b c*(∏ d ∈ s, a d - ∏ d ∈ s, b d))
      _ ≤ ‖a c-b c‖ + ∑ d ∈ s, ‖a d-b d‖ :=
          (add_le_add) (mul_le_of_le_one_right (norm_nonneg _) hA)
            ((mul_le_of_le_one_left (norm_nonneg _) (hb c)).trans ih)
/-- 线性组合证函数的渐近界 -/
theorem cexpEqPow2 (v:ℝ) :
    (fun t:ℝ => cexp (-(v*t^2/2))-(1-v*t^2/2)) =o[𝓝 0] fun t => t^2 := by
  have hexpAux:(fun x:ℂ => cexp x-(1+x)) =o[𝓝 0] fun x => x := by
    simpa [sub_sub] using (Complex.hasDerivAt_exp 0).isLittleO
  have hlim:Tendsto (fun t:ℝ => -((v:ℂ)*t^2/2)) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have hO:(fun t:ℝ => -((v:ℂ)*t^2/2)) =O[𝓝 0] fun t => t^2 :=
    IsBigO.of_bound |v| (Eventually.of_forall fun t => by
      simp only [norm_neg, norm_div, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
      have:0 ≤ |v| * |t| ^ 2 := by positivity
      linarith)
  exact (hexpAux.comp_tendsto hlim).trans_isBigO hO
/-- 环化简证函数的渐近界 -/
theorem charEqPow (ν:Measure ℝ) [IsProbabilityMeasure ν] (h2:MemLp id 2 ν)
    (h0: ∫ x, x ∂ν = 0) :
    (fun t:ℝ => charFun ν t-cexp (-((∫ x, x^2 ∂ν:ℝ)*t^2/2))) =o[𝓝 0] fun t => t^2 := by
  have hT (t:ℝ):taylorWithinEval (charFun ν) 2 Set.univ 0 t = 1-(∫ x, x^2 ∂ν:ℝ)*t^2/2 := by
    have := taylorWithinEval_charFun_two_zero (P := ν) (X := id) aemeasurable_id (by simpa using h2) t
    simpa [h0] using this
  have hCharFunEqPow:(fun t:ℝ => charFun ν t-(1-(∫ x, x^2 ∂ν:ℝ)*t^2/2)) =o[𝓝 0] fun t => t^2 := by
    simpa only [hT, sub_zero] using taylor_isLittleO_univ (x₀ := 0) (contDiff_charFun (n := 2) h2)
  exact (hCharFunEqPow.sub (cexpEqPow2 (∫ x, x^2 ∂ν))).congr_left fun t => by ring
/-- 由exp_sum推得tendstoGtTop45 -/
theorem tendstoGtTop45 {ι:Type*} {s:ℕ → Finset ι} {w:ℕ → ι → ℝ} (hsq: ∀ i, ∑ c ∈ s i, w i c^2 = 1)
    (hw: ∀ ε > 0, ∀ᶠ i in atTop, ∀ c ∈ s i, |w i c| ≤ ε) {φ:ℝ → ℂ} (hφ: ∀ t, ‖φ t‖ ≤ 1) {v:ℝ} (hvAux:0 ≤ v)
    (ho:(fun t:ℝ => φ t-cexp (-(v*t^2/2))) =o[𝓝 0] fun t => t^2) :
    Tendsto (fun i => ∏ c ∈ s i, φ (w i c)) atTop (𝓝 (cexp (-(v/2)))) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, finsuppSingle_53⟩ := Metric.eventually_nhds_iff.1 (ho.bound (half_pos hε))
  filter_upwards [hw _ (half_pos hδ)] with i hi
  have mvP1021:cexp (-(v/2)) = ∏ c ∈ s i, cexp (-(v*(w i c)^2/2)) := by
    have hSqrtEqSqrtNonneg: ∑ c ∈ s i, (w i c:ℂ)^2 = 1 := by exact_mod_cast hsq i
    rw [← Complex.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.mul_sum, hSqrtEqSqrtNonneg, mul_one]
  have hunit (c:ι): ‖cexp (-(v*(w i c)^2/2))‖ ≤ 1 := by
    have: -((v:ℂ)*(w i c)^2/2) = ((-(v*w i c^2/2):ℝ):ℂ) := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal, Real.exp_le_one_iff, neg_nonpos]
    positivity
  rw [dist_eq_norm, mvP1021]
  calc _ ≤ ∑ c ∈ s i, ‖φ (w i c)-cexp (-(v*(w i c)^2/2))‖ :=
        prodLeCard6 _ (fun c => hφ _) hunit
    _ ≤ ∑ c ∈ s i, ε/2*w i c^2 := by
        refine Finset.sum_le_sum fun c hc => ?_
        have hc':dist (w i c) 0 < δ := by
          rw [Real.dist_eq, sub_zero]
          linarith [hi c hc]
        simpa using finsuppSingle_53 hc'
    _ < ε := by
        rw [← Finset.mul_sum, hsq i, mul_one]
        exact half_lt_self hε
end APF.IsProbabilityLp
end
end

/- P.M68907 -/
section
open Set
namespace APF
/-- 线性组合得ConvexOn ℝ univ f -/
theorem convexUniv2 {f:ℝ → ℝ} (hc:Continuous f)
    (hm: ∀ z h, 0 ≤ h → 2*f z ≤ f (z-h)+f (z+h)):ConvexOn ℝ univ f := by
  refine convexOn_of_slope_mono_adjacent convex_univ fun {x y z} _ _ hxy hyz => ?_
  have hxz:0 ≤ z-x := by linarith
  have key := valNonpos13 (g := fun t => (z-x)*(f t-f x)-(t-x)*(f z-f x)) (sub_nonneg.1 hxz)
    (by fun_prop) (fun t h hh _ _ => by nlinarith [mul_le_mul_of_nonneg_left (hm t h hh) hxz]) (by simp) (by simp)
    y ⟨hxy.le, hyz.le⟩
  rw [div_le_div_iff₀ (sub_pos.2 hxy) (sub_pos.2 hyz)]
  linarith
end APF
end

/- Q.M15940 -/
section
namespace MulSec
open Finset
/-- 要求存在A满足所列等式 -/
def MesEquiv {K V X Y:Type} [Field K] [Fintype V] [DecidableEq V] [Fintype Y]
    (S:(V → X) → K) (T:(V → Y) → K):Prop :=
  ∃ A:V → X → Y → K, ∀ x, S x = ∑ y:V → Y, (∏ v, A v (x v) (y v))*T y
variable (K:Type) [Field K]
variable {K}
/-- 要求存在t满足各项条件 -/
def AddCommMonH {α:Type} [AddCommMonoid α] (P:α → Prop) (r:ℕ) (F:α):Prop :=
  ∃ t:Fin r → α, (∀ i, P (t i)) ∧ F = ∑ i, t i
/-- 取zMod为Fin n→ZMod 2 -/
abbrev zMod (n:ℕ) := Fin n → ZMod 2
/-- 用幂定义mat191 -/
def mat191 (K:Type) [Field K] (n:ℕ):Matrix (zMod n) (zMod n) K :=
  fun x y => (-1)^(∑ i, x i*y i).val
end MulSec
end
