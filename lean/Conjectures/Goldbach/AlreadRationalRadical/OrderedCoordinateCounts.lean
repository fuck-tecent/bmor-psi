import Conjectures.Goldbach.AlreadRationalRadical.QuotientTensorEvaluations
import Conjectures.Goldbach.AlreadRationalRadical.LabelledMatrixHulls
import Conjectures.Goldbach.AlreadRationalRadical.WittMonomialDegrees

/-! 对带顺序的局部坐标逐层计数，通过固定单个分量后的绝对值和控制规模。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/
/-- 保留投影的依赖参数类型。 -/
private abbrev projectionType102 {T:Sort*} (_:T) := T

/- P.M03889 -/
section
open Finset Filter Topology MeasureTheory
noncomputable section
namespace APF.FlatR.FlatRec
variable {I I':Finset BinIdx} {x x':PathP BinIdx} {j:ℕ} {E E':Finset ℝ}
/-- 分类证删点保持Renaming2 -/
private theorem erase11 (h:Renaming2 x E) (h':Renaming2 x E') {e:ℝ} (he:e ∉ E') :
    Renaming2 x (E.erase e) := by
  refine ⟨fun u hu => h.1 u (mem_of_mem_erase hu), fun s t hs hst H => ?_⟩
  have hE: ∀ u ∈ E, u ≠ e → u < s ∨ t ≤ u := fun u hu hNeA => H u (mem_erase.2 ⟨hNeA, hu⟩)
  by_cases hinAux:e < s ∨ t ≤ e
  · exact h.2 s t hs hst fun u hu => if hu':u = e then hu' ▸ hinAux else hE u hu hu'
  obtain ⟨constantZeroNumberField, het⟩:s ≤ e ∧ e < t := by simpa [not_or] using hinAux
  obtain ⟨e', heAux, hminAux⟩ := exists_min_image ((insert t E').filter (e < ·)) id ⟨t, by simp [het]⟩
  have hee':e < e' := (mem_filter.1 heAux).2
  have hMemFilter10:e' ≤ t := hminAux t (by simp [het])
  have h₁:x s = x e := h.2 s e hs constantZeroNumberField fun u hu =>
    if hu':u = e then .inr hu'.ge else (hE u hu hu').imp_right (het.le.trans ·)
  have h₂:x e = x e' := h'.2 e e' (hs.trans_le constantZeroNumberField) hee'.le fun u hu =>
    (lt_or_gt_of_ne fun H:u = e => he (H ▸ hu)).imp_right fun H => hminAux u (by simp [hu, H])
  have h₃:x e' = x t := h.2 e' t (hs.trans_le (constantZeroNumberField.trans hee'.le)) hMemFilter10 fun u hu =>
    if hu':u = e then .inl (hu' ▸ hee') else (hE u hu hu').imp_left (·.trans_le (constantZeroNumberField.trans hee'.le))
  exact h₁.trans (h₂.trans h₃)
open Classical in
/-- 对E归纳传递Renaming2条件 -/
private theorem eMem7 (E:Finset ℝ) (h:Renaming2 x E) :
    Renaming2 x (E.filter fun e => ∀ E', Renaming2 x E' → e ∈ E') := by
  induction E using Finset.strongInduction with
  | H E ih =>
    by_cases hallAux: ∀ e ∈ E, ∀ E', Renaming2 x E' → e ∈ E'
    · rwa [filter_true_of_mem hallAux]
    push Not at hallAux
    obtain ⟨e, heE, E', hEImpl, he⟩ := hallAux
    have := ih (E.erase e) (erase_ssubset heE) (erase11 h hEImpl he)
    rwa [filter_erase, erase_eq_of_notMem] at this
    exact fun H => he ((mem_filter.1 H).2 E' hEImpl)
/-- 改写得Renaming2 x (single5 x) -/
theorem diteEqLeftEMem (h:Renaming2 x E):Renaming2 x (single5 x) := by
  have h': ∃ E, Renaming2 x E := ⟨E, h⟩
  rw [single5, dite_eq_left h']
  exact eMem7 _ h'.choose_spec
/-- 推出Renaming2 x (single5 x) -/
theorem single16 (hx:x.FSF):Renaming2 x (single5 x) := diteEqLeftEMem (exElimInrMat hx).choose_spec
/-- 改写得single5 x⊆E -/
theorem eInc (h:Renaming2 x E):single5 x ⊆ E := by
  classical
  intro e he
  rw [single5, dite_eq_left ⟨E, h⟩] at he
  exact (mem_filter.1 he).2 E h
/-- 分类得0<e -/
theorem ePosA {e:ℝ} (he:e ∈ single5 x):0 < e := by
  by_cases h: ∃ E, Renaming2 x E
  · exact (diteEqLeftEMem h.choose_spec).1 e he
  · simp [single5, dite_eq_right h] at he
/-- 化简证PathP.zero为顶元 -/
theorem evalIffEqTop2 {t:ℝ} (ht:0 < t):(PathP.zero:PathP BinIdx) t = ⊤ := by
  simp [PathP.zero, PathP.F, ht.not_ge]
/-- 化简得single5 PathP.zero=∅ -/
theorem evalIffEqEmpty:single5 PathP.zero = ∅ :=
  subset_empty.1 (eInc ⟨by simp, fun _ _ hs hst _ => by rw [evalIffEqTop2 hs, evalIffEqTop2 (hs.trans_le hst)]⟩)
/-- 化简得ioiUniv PathP.zero I j=0 -/
theorem evalIffEqZero3:ioiUniv PathP.zero I j = 0 := by
  rw [ioiUniv, setIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi fun t ht => by
    simp only [evalIffEqTop2 ht, logUnivEqZero]]
  simp
/-- 用mul_pos推出Renaming2 -/
private theorem evalIffIm (h:Renaming2 x E) {y:ℝ} (hy:0 < y) :
    Renaming2 (x.dilate y) (E.image (y * ·)) := by
  refine ⟨fun u hu => ?_, fun s t hs hst H => ?_⟩
  · obtain ⟨e, he, rfl⟩ := mem_image.1 hu
    exact mul_pos hy (h.1 e he)
  · refine h.2 _ _ (div_pos hs hy) (by gcongr) fun e he => ?_
    rw [lt_div_iff₀' hy, div_le_iff₀' hy]
    exact H _ (mem_image_of_mem _ he)
/-- 逐点证属于single5的判据 -/
theorem evalIffIff2 (hx:x.FSF) {y:ℝ} (hy:0 < y) {e:ℝ}:y*e ∈ single5 (x.dilate y) ↔ e ∈ single5 x := by
  have h₁ := evalIffIm (single16 hx) hy
  have h₂ := evalIffIm (diteEqLeftEMem h₁) (inv_pos.2 hy)
  have hx':(x.dilate y).dilate y⁻¹ = x := funext fun t => by
    rw [PathP.dilate, PathP.dilate, div_inv_eq_mul, mul_div_cancel_right₀ _ hy.ne']
  rw [hx'] at h₂
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨e', heAux, h'⟩ := mem_image.1 (eInc h₁ h)
    exact mul_left_cancel₀ hy.ne' h' ▸ heAux
  · obtain ⟨e', heAux, rfl⟩ := mem_image.1 (eInc h₂ h)
    rwa [mul_inv_cancel_left₀ hy.ne']
/-- 环化简，将ioiUniv化为积 -/
theorem evalIffEqMul9 {y:ℝ} (hy:0 < y):ioiUniv (x.dilate y) I j = y*ioiUniv x I j := by
  have h := integral_comp_mul_right_Ioi (fun t => logUniv2 (x t) I j) 0 (inv_pos.2 hy)
  simp only [zero_mul, inv_inv, smul_eq_mul] at h
  simp only [ioiUniv, PathP.dilate, div_eq_mul_inv _ y, h]
  ring
/-- 选取n满足StrictMono -/
theorem strictEqUniv (hE: ∀ e ∈ E, 0 < e): ∃ (n:ℕ) (e:Fin (n+1) → ℝ), StrictMono e ∧ e 0 = 0 ∧
    univ.image (fun α:Fin n => e α.succ) = E := by
  refine ⟨#E, Fin.cons 0 (E.orderEmbOfFin rfl), ?_, rfl, ?_⟩
  · exact Fin.strictMono_cons.2 ⟨fun α => hE _ (E.orderEmbOfFin_mem rfl α), (E.orderEmbOfFin rfl).strictMono⟩
  · simp only [Fin.cons_succ]
    exact E.image_orderEmbOfFin_univ rfl
/-- 展开得0<derivW j -/
theorem valPos10 (j:ℕ):0 < derivW j := by unfold derivW; positivity
/-- 推出derivW j^2=2/2^j -/
theorem pow43 (j:ℕ):derivW j^2 = 2/2^j := Real.sq_sqrt (by positivity)
/-- 环化简证清分母证极限为零 -/
theorem tendstoGtTop48:Tendsto (fun j:ℕ => derivW j*(j+1)) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 2 (one_lt_two (α := ℝ))).comp (tendsto_add_atTop_nat 1)
  have h' := (h.const_mul 4).sqrt
  rw [mul_zero, Real.sqrt_zero] at h'
  refine h'.congr fun j => ?_
  rw [Real.sqrt_eq_iff_mul_self_eq (by simp only [Function.comp]; positivity) (by have := valPos10 j; positivity),
    ← sq, mul_pow, pow43]
  simp only [Function.comp]
  push_cast
  field_simp
  ring
/-- 高斯模型中极限为零 -/
theorem tendstoTop2:Tendsto derivW atTop (𝓝 0) :=
  squeeze_zero (fun j => (valPos10 j).le)
    (fun j => le_mul_of_one_le_right (valPos10 j).le (le_add_of_nonneg_left j.cast_nonneg)) tendstoGtTop48
/-- 推出x.add x' t=x t⊓x' t -/
theorem iteEqRightNotGeEq2 {t:ℝ} (ht:0 < t):x.add x' t = x t ⊓ x' t := ite_eq_right ht.not_ge
/-- 选取C控制两项之差 -/
theorem unionBd (hd:Disjoint I I') (hx:TagH I x) (hx':TagH I' x'): ∃ C:ℝ, ∀ j, #(I ∪ I') ≤ j →
    |ioiUniv (x.add x') (I ∪ I') j-(ioiUniv x I j+ioiUniv x' I' j)| ≤ C*(derivW j*(j+1)) := by
  obtain ⟨C, hC⟩ := srLeUniv I I' hd
  have hp := (hx.add hx').1.1
  have hE: ∀ e ∈ single5 x ∪ single5 x' ∪ single5 (x.add x'), 0 < e := fun e he => by
    simp only [mem_union] at he
    rcases he with (he | he) | he <;> exact ePosA he
  obtain ⟨n, e, he, h0, hOneLeMul_5⟩ := strictEqUniv hE
  refine ⟨(∑ α:Fin n, (e α.succ-e α.castSucc))*C/2, fun j hj => ?_⟩
  rw [succE hp e he h0 (hOneLeMul_5 ▸ (single16 hp).mono subset_union_right hE),
    succE hx.1.1 e he h0 (hOneLeMul_5 ▸ (single16 hx.1.1).mono (subset_union_left.trans subset_union_left) hE),
    succE hx'.1.1 e he h0
      (hOneLeMul_5 ▸ (single16 hx'.1.1).mono (subset_union_right.trans subset_union_left) hE),
    ← mul_add, ← mul_sub, ← sum_add_distrib, ← sum_sub_distrib, abs_mul, abs_of_pos (half_pos (valPos10 j))]
  calc _ ≤ derivW j/2 * ∑ α:Fin n, (e α.succ-e α.castSucc)*(C*(j+1)) := by
        refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun α _ => ?_))
          (half_pos (valPos10 j)).le
        have hα:0 < e α.succ := h0 ▸ he α.succ_pos
        have hstepA:0 ≤ e α.succ-e α.castSucc := sub_nonneg.2 (he α.castSucc_lt_succ).le
        obtain ⟨h₁, h₂⟩ := hC j hj _ _ (hx.2.pos _ hα) (hx'.2.pos _ hα)
        rw [← mul_add, ← mul_sub, abs_mul, abs_of_nonneg hstepA, iteEqRightNotGeEq2 hα, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.2 h₁)]
        exact mul_le_mul_of_nonneg_left (by linarith) hstepA
    _ = _ := by rw [← sum_mul]; ring
/-- 用ite_eq_left推出ImpRight -/
theorem recGt2 (I:Finset BinIdx) (j:ℕ) (x:PathP BinIdx) (E:Finset ℝ) :
    ImpRight (cProps3 I j x E) fun ω => Option.rec ω fun e => ω.lab (x e) where
  one _ := by classical exact ite_eq_left ⟨rfl, fun _ => rfl⟩
  zero _ _ h := by
    classical
    refine ite_eq_right fun H => h (funext ?_)
    rintro (_ | e)
    exacts [H.1, H.2 e]
  wt _ _ := rfl
/-- 把范数化为绝对值 -/
theorem norm14 (a:ℝ): ‖(!₂[a, 0]:EuPl)‖ = |a| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
/-- 用R*derivW j控制idealMem -/
theorem mulBd110 {R:ℝ} (hR:0 ≤ R) (h: ∀ e ∈ E, |e| ≤ R):(cProps3 I j x E).idealMem ≤ R*derivW j := by
  refine Real.iSup_le ?_ (mul_nonneg hR (valPos10 j).le)
  rintro (_ | e)
  · exact norm_zero.trans_le (mul_nonneg hR (valPos10 j).le)
  · refine (norm14 _).trans_le ?_
    rw [abs_mul, abs_of_pos (valPos10 j)]
    exact mul_le_mul_of_nonneg_right (h e e.2) (valPos10 j).le
/-- 改写证极限为零 -/
theorem tendstoGtTop12 (I:Finset BinIdx) (x:PathP BinIdx) :
    Tendsto (fun j => (cmFld2 I j x).idealMem) atTop (𝓝 0) := by
  have h := tendstoTop2.const_mul (∑ e ∈ single5 x, |e|)
  rw [mul_zero] at h
  exact squeeze_zero (fun j => mvMat.valNonneg30 _) (fun j => mulBd110 (sum_nonneg fun _ _ => abs_nonneg _)
    fun e he => single_le_sum (f := fun e:ℝ => |e|) (fun _ _ => abs_nonneg _) he) h
/-- 构造e.MvPLenD所需见证 -/
private theorem inl43 {e:mvMat (DyadSample I j)} {ψ} (he:ImpRight e ψ) (hd: ∀ l, e.d l = 0) (hw:e.finsuppStrictBd = 0)
    (l₀:e.L) (h₀: ∀ ω ω', ψ ω l₀ = ψ ω' l₀ → ω = ω'):e.MvPLenD :=
  ⟨zX3 he (ImpRight.sub9 _) (fun l => .inl (hd l)) (fun l _ _ h => by rw [h () (hd l).symm]) hw.le,
    zX3 (ImpRight.sub9 _) he (fun _ => .inl rfl) (fun _ _ _ h => h₀ _ _ (h l₀ (hd l₀))) hw.ge⟩
/-- 推出(cmFld2 I j PathP.zero).MvPLenD -/
theorem evalIff13:(cmFld2 I j PathP.zero).MvPLenD := by
  refine inl43 (recGt2 _ _ _ _) ?_ (neg_eq_zero.2 evalIffEqZero3) none fun _ _ h => h
  rintro (_ | ⟨e, he⟩)
  · rfl
  · simp [evalIffEqEmpty] at he
/-- 由matGroup推得eqv12 -/
theorem eqv12:(cmFld2 I j x).matGroup.Eqv (cmFld2 I j x) := by
  have hd: ∀ l, (cmFld2 I j x).matGroup.d l = (cmFld2 I j x).d l := by
    rintro (_ | e) <;> ext i <;> fin_cases i <;> simp [mvMat.matGroup, cmFld2, cProps3, rec2]
  exact ⟨zX3 (recGt2 _ _ _ _).matGroup (recGt2 _ _ _ _) (fun l => .inr ⟨l, (hd l).symm⟩)
      (fun l _ _ h => h l (hd l).symm) le_rfl,
    zX3 (recGt2 _ _ _ _) (recGt2 _ _ _ _).matGroup (fun l => .inr ⟨l, hd l⟩) (fun l _ _ h => h l (hd l)) le_rfl⟩
/-- 由evalIff推得eqvEvalIff -/
theorem eqvEvalIff (hx:x.FSF) {y:ℝ} (hy:0 ≤ y):(cmFld2 I j (evalIffEvalIff x y)).Eqv ((cmFld2 I j x).evalIff y) := by
  rcases hy.eq_or_lt with rfl | hy
  · have h:((cmFld2 I j x).evalIff 0).MvPLenD :=
      inl43 ((recGt2 _ _ _ _).evalIff 0) (fun l => zero_smul ℝ _) (zero_mul _) none fun _ _ h => h
    rw [evalIffEvalIff, ite_eq_left le_rfl]
    exact ⟨evalIff13.1.trans h.2, h.1.trans evalIff13.2⟩
  rw [evalIffEvalIff, ite_eq_right hy.not_ge]
  have hw:(cmFld2 I j (x.dilate y)).finsuppStrictBd = ((cmFld2 I j x).evalIff y).finsuppStrictBd :=
    (congrArg Neg.neg (evalIffEqMul9 hy)).trans (mul_neg _ _).symm
  have hd: ∀ (e:single5 x) (e':single5 (x.dilate y)), y*e = e' →
      ((cmFld2 I j x).evalIff y).d (some e) = (cmFld2 I j (x.dilate y)).d (some e') := fun e e' h => by
    ext i
    fin_cases i <;> simp [mvMat.evalIff, cmFld2, cProps3, ← h, mul_assoc]
  have hx': ∀ (e e':ℝ), y*e = e' → x.dilate y e' = x e := fun e e' h => by
    rw [← h, PathP.dilate, mul_div_cancel_left₀ _ hy.ne']
  have h₀:((cmFld2 I j x).evalIff y).d none = 0 := smul_zero y
  have down: ∀ e':single5 (x.dilate y), ∃ e:single5 x, y*e = e' := fun e' =>
    have h:y*(e'/y) = e' := mul_div_cancel₀ _ hy.ne'
    ⟨⟨e'/y, (evalIffIff2 hx hy).1 (h.symm ▸ e'.2)⟩, h⟩
  refine ⟨zX3 (recGt2 _ _ _ _) ((recGt2 _ _ _ _).evalIff y) ?_ ?_ hw.le,
    zX3 ((recGt2 _ _ _ _).evalIff y) (recGt2 _ _ _ _) ?_ ?_ hw.ge⟩
  · rintro (_ | e')
    · exact .inl rfl
    · exact .inr ⟨some _, hd _ _ (down e').choose_spec⟩
  · rintro (_ | e') ω ω' h
    · exact h none h₀
    · obtain ⟨e, he⟩ := down e'
      change ω.lab (x.dilate y e') = ω'.lab (x.dilate y e')
      rw [hx' _ _ he]
      exact h (some e) (hd _ _ he)
  · rintro (_ | e)
    · exact .inl h₀
    · exact .inr ⟨some ⟨_, (evalIffIff2 hx hy).2 e.2⟩, (hd _ _ rfl).symm⟩
  · rintro (_ | e) ω ω' h
    · exact h none h₀.symm
    · change ω.lab (x e) = ω'.lab (x e)
      rw [← hx' e _ rfl]
      exact h (some ⟨_, (evalIffIff2 hx hy).2 e.2⟩) (hd _ _ rfl).symm
end APF.FlatR.FlatRec
end
end

/- P.M94061 -/
section
open Finset
noncomputable section
namespace APF.FlatR.OrdOriented
variable {V:Type} {X Y:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
section ord11
variable {Z X' Y':V → Type} [∀ v, Fintype (Z v)] [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]
  {S:(∀ v, X v) → ℚ} {T:(∀ v, Y v) → ℚ}
/-- 素数泛函中有ProtectedH T S -/
theorem protected3 (h:ProtectedH S T):ProtectedH T S := ⟨h.2, h.1⟩
/-- 素数泛函中有ProtectedH S U -/
theorem protectedH {U:(∀ v, Z v) → ℚ} (h:ProtectedH S T) (h':ProtectedH T U):ProtectedH S U :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩
/-- 构造ProtectedH所需见证 -/
theorem protected2 {S':(∀ v, X' v) → ℚ} {T':(∀ v, Y' v) → ℚ} (h:ProtectedH S T) (h':ProtectedH S' T') :
    ProtectedH (tensKron S S') (tensKron T T') := ⟨h.1.kronMapEqTr h'.1, h.2.kronMapEqTr h'.2⟩
/-- 素数泛函中S非零 -/
theorem sNeZero (h:ProtectedH S T) (hT:T ≠ 0):S ≠ 0 := h.2.rkBd.lamNeZero hT
/-- 推出PolyVleft G S y c -/
theorem injSurj (e: ∀ v, X v ≃ Y v) (h: ∀ x, S x = T fun v => e v (x v)) {G:Flat} {y:V → EuPl} {c:ℝ}
    (hT:PolyVleft G T y c):PolyVleft G S y c :=
  (PolyVleft.castEqLast (fun v => e v) (fun v => (e v).injective) (fun x => (h x).symm)
    fun x _ v => (e v).surjective (x v)).1 hT
end ord11
/-- 以对数和定义logCard7 -/
def logCard7 (Wo:V → Type) [∀ v, Fintype (Wo v)]:ℝ := ∑ v, Real.log (Fintype.card (Wo v))
/-- 要求OrdCard要求存在见证 -/
def OrdCard (T:(∀ v, X v) → ℚ) (y:V → EuPl) (ord:V → ℕ) (h j:ℝ) (𝒢:Set Flat):Prop :=
  ∃ (EvalElimCondition Wo:V → Type) (_: ∀ v, Fintype (EvalElimCondition v)) (_: ∀ v, Fintype (Wo v)) (O:(∀ v, EvalElimCondition v × Wo v) → ℚ),
    ProtectedH O T ∧ OrdUpdate O ord h ∧ ∀ G ∈ 𝒢, PolyVleft G O y (logCard7 Wo-j)
variable {S:(∀ v, X v) → ℚ} {T:(∀ v, Y v) → ℚ} {y:V → EuPl} {ord:V → ℕ} {h h' j j':ℝ} {𝒢:Set Flat}
/-- 推出OrdCard T y ord h j 𝒢 -/
theorem OrdCard.congr (hS:OrdCard S y ord h j 𝒢) (e:ProtectedH S T):OrdCard T y ord h j 𝒢 :=
  let ⟨EvalElimCondition, Wo, i₁, i₂, O, hO, hc⟩ := hS
  ⟨EvalElimCondition, Wo, i₁, i₂, O, protectedH hO e, hc⟩
omit [DecidableEq V] in
/-- 把联合logCard7分解为两项和 -/
private theorem logCard {Wo ord10:V → Type} [∀ v, Fintype (Wo v)] [∀ v, Fintype (ord10 v)]
    (w: ∀ v, Wo v) (w': ∀ v, ord10 v):logCard7 (fun v => Wo v × ord10 v) = logCard7 Wo+logCard7 ord10 := by
  rw [logCard7, logCard7, logCard7, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul]
  · exact Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨w v⟩).ne'
  · exact Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨w' v⟩).ne'
/-- 改写传递OrdCard条件 -/
theorem OrdCard.kronMapEqTr (hS:OrdCard S y ord h j 𝒢) (hT:OrdCard T y ord h' j' 𝒢) (hS0:S ≠ 0) (hT0Aux:T ≠ 0) :
    OrdCard (tensKron S T) y ord (h+h') (j+j') 𝒢 := by
  obtain ⟨EvalElimCondition, Wo, _, _, O, hO, hc, intermediateFieldAdjoin_53⟩ := hS
  obtain ⟨ord9, ord10, _, _, O', hO', hc', hPoly8⟩ := hT
  have h0 := sNeZero hO hS0
  have h0Aux := sNeZero hO' hT0Aux
  obtain ⟨x, -⟩ := Function.ne_iff.1 h0
  obtain ⟨x', -⟩ := Function.ne_iff.1 h0Aux
  have he: ∀ z, ord3 O O' z = APF.tensKron O O' fun v => Equiv.prodProdProdComm _ _ _ _ (z v) := fun _ => rfl
  refine ⟨_, _, inferInstance, inferInstance, ord3 O O', protectedH (ProtectedH.ofisomorphic _ he) (protected2 hO hO'),
    hc.ord3 hc', fun G hG => injSurj _ he ?_⟩
  rw [logCard (fun v => (x v).2) fun v => (x' v).2, add_sub_add_comm]
  exact (intermediateFieldAdjoin_53 G hG).kronMapEqTr h0 h0Aux (hPoly8 G hG)
/-- 由x和a构造topBd3 -/
def topBd3 (p:Prop) [Decidable p] (M:Type):(¬p → M) × (p → M) ≃ M where
  toFun x := if h:p then x.2 h else x.1 h
  invFun a := (fun _ => a, fun _ => a)
  left_inv x := by
    by_cases h:p
    · exact Prod.ext (funext fun h' => absurd h h') (funext fun _ => dite_eq_left h)
    · exact Prod.ext (funext fun _ => dite_eq_right h) (funext fun h' => absurd h' h)
  right_inv a := by simp
/-- 推出topBd3 p M x=x.1 h -/
theorem topBdE {p:Prop} [Decidable p] {M:Type} (h: ¬p) (x:(¬p → M) × (p → M)) :
    topBd3 p M x = x.1 h := dite_eq_right h
/-- 赋予p→M有限枚举 -/
instance instFintypeAux2 (p:Prop) (M:Type) [Fintype M]:Fintype (p → M) := Fintype.ofFinite _
/-- p→M换成M不改变基数 -/
theorem card190 {p:Prop} (h:p) (M:Type) [Fintype M]:Fintype.card (p → M) = Fintype.card M :=
  Fintype.card_congr ⟨fun f => f h, fun a _ => a, fun _ => rfl, fun _ => rfl⟩
/-- 反证证p→M至多单点 -/
theorem ssA {p:Prop} (h: ¬p) (M:Type):Subsingleton (p → M) :=
  ⟨fun _ _ => funext fun h' => absurd h' h⟩
/-- 反证得Fintype.card (p→M)=1 -/
theorem one149 {p:Prop} (h: ¬p) (M:Type) [Fintype M]:Fintype.card (p → M) = 1 :=
  have := ssA h M
  Fintype.card_eq_one_iff.2 ⟨fun h' => absurd h' h, fun _ => Subsingleton.elim ..⟩
omit [DecidableEq V] in
/-- 将logCard7写成对数平均值 -/
theorem out3 (out:V → Prop) [DecidablePred out] :
    logCard7 (fun v => out v → X v) = ∑ v with out v, Real.log (Fintype.card (X v)) := by
  rw [logCard7, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  split_ifs with hvAux
  · rw [card190 hvAux]
  · simp [one149 hvAux]
section unit
variable {M:Type} [Fintype M] [DecidableEq M]
/-- 构造OrdUpdate所需见证 -/
private theorem topBdGt {U:Finset V} {s:V} (hs:s ∈ U) (hordAux: ∀ v ∈ U, v ≠ s → ord s < ord v) :
    OrdUpdate (fun x: ∀ v, (¬(v = s ∨ v ∉ U) → M) × ((v = s ∨ v ∉ U) → M) => eqTens U fun v => topBd3 _ M (x v))
      ord 0 := by
  refine ⟨fun v x => if v = s ∨ v ∉ U then 1 else if topBd3 _ M (x v) = topBd3 _ M (x s) then 1 else 0,
    fun v x => by positivity, fun v x x' h1 h2 => ?_, fun v x => ?_, fun x => ?_⟩
  · by_cases hvAux:v = s ∨ v ∉ U
    · simp only [hvAux, ite_true]
    · obtain ⟨hvs, hvU⟩ := not_or.1 hvAux
      simp only [topBdE hvAux, h1, h2 s (hordAux v (not_not.1 hvU) hvs)]
  · by_cases hvAux:v = s ∨ v ∉ U
    · simp only [ite_eq_left hvAux, sum_const, card_univ, nsmul_eq_mul, mul_one]
      rw [one149 (not_not.2 hvAux), Nat.cast_one]
    · simp only [ite_eq_right hvAux, Function.update_self, Function.update_of_ne (Ne.symm (not_or.1 hvAux).1),
        topBdE hvAux, sum_boole, Nat.cast_le_one, card_le_one, mem_filter, mem_univ, true_and]
      exact fun a ha b hb => funext fun _ => ha.trans hb.symm
  · simp only [Real.exp_zero, one_mul, eqTens]
    split_ifs with hx
    · rw [Rat.cast_one, abs_one]
      refine (prod_eq_one fun v _ => ?_).ge
      by_cases hvAux:v = s ∨ v ∉ U
      · exact ite_eq_left hvAux
      · rw [ite_eq_right hvAux, ite_eq_left (hx v (not_not.1 (not_or.1 hvAux).2) s hs)]
    · rw [Rat.cast_zero, abs_zero]
      positivity
/-- 用he推出OrdCard -/
theorem ordWlog [Nonempty V] [Nonempty M] (hordAux:Function.Injective ord) (U:Finset V) :
    OrdCard (eqTens (A := M) U) y ord 0 0 𝒢 := by
  wlog hU:U.Nonempty
  · obtain ⟨t⟩ := ‹Nonempty V›
    have he:eqTens (A := M) U = eqTens {t} := funext fun z => by simp [eqTens, not_nonempty_iff_eq_empty.1 hU]
    exact he ▸ this hordAux {t} (singleton_nonempty t)
  obtain ⟨s, hs, hminAux⟩ := exists_min_image U ord hU
  refine ⟨_, _, inferInstance, inferInstance, _, ProtectedH.ofisomorphic (fun v => topBd3 _ M) fun _ => rfl,
    topBdGt hs fun v hvAux hvs => (hminAux v hvAux).lt_of_ne fun h => hvs (hordAux h).symm,
    fun G _ => injSurj (fun v => topBd3 _ M) (fun _ => rfl) ?_⟩
  have hout:(univ.filter fun v => v = s ∨ v ∉ U) = insert s Uᶜ := by ext; simp
  rw [sub_zero, out3 (X := fun _ => M), hout, sum_const, card_insert_of_notMem (by simpa), nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, add_comm]
  exact logCard6 G hU y
end unit
/-- 推出OrdCard (intA T) y ord 0 0 𝒢 -/
private theorem intOrd [Nonempty V] (hordAux:Function.Injective ord) {m:ℕ} {X:Fin m → V → Type}
    [∀ i v, Fintype (X i v)] {T: ∀ i, (∀ v, X i v) → ℚ} (h0: ∀ i, T i ≠ 0)
    (hT: ∀ i, OrdCard (T i) y ord 0 0 𝒢):OrdCard (intA T) y ord 0 0 𝒢 := by
  induction m with
  | zero =>
    refine (ordWlog (M := Unit) hordAux ∅).congr (ProtectedH.ofisomorphic (fun v => Equiv.ofUnique _ _) fun _ => ?_)
    simp [eqTens, intA]
  | succ m ih =>
    have h := (hT 0).kronMapEqTr (ih (fun i => h0 i.succ) fun i => hT i.succ) (h0 0) (intNeZero fun i => h0 i.succ)
    rw [add_zero] at h
    refine h.congr (protected3 (ProtectedH.ofisomorphic (fun v => (Fin.consEquiv fun i => X i v).symm) fun _ => ?_))
    exact Fin.prod_univ_succ _
/-- 验证素数泛函的OrdCard -/
theorem ord6 [Nonempty V] (hordAux:Function.Injective ord) (z:SInfD V):OrdCard z.evalEqSum y ord 0 0 𝒢 :=
  intOrd hordAux (fun _ => neIffArbitrary _) fun _ => ordWlog hordAux _
/-- 选取函数ord控制ord t -/
theorem injNeOrd (t:V): ∃ ord:V → ℕ, Function.Injective ord ∧ ∀ v ≠ t, ord t < ord v := by
  refine ⟨fun v => if v = t then 0 else Fintype.equivFin V v+1, fun u v h => ?_, fun v hvAux => by simp [hvAux]⟩
  by_cases hu:u = t <;> by_cases hvAux:v = t <;> simp_all [Fin.ext_iff.symm]
/-- 逐点得OrdCard S y ord h j 𝒢 -/
theorem ord4 (hordAux:Function.Injective ord) {t:V} (ht: ∀ v ≠ t, ord t < ord v) (A:Finset (X t))
    (hA: ∀ x, S x ≠ 0 → x t ∈ A) (intermediateFieldAdjoin_53: ∀ G ∈ 𝒢, PolyVleft G S y (Real.log A.card-j))
    (hh: ∀ a, open Classical in ∑ x with x t = a, |(S x:ℝ)| ≤ Real.exp h):OrdCard S y ord h j 𝒢 := by
  classical
  let B: ∀ v, Finset (X v) := Function.update (fun _ => univ) t A
  let e: ∀ v, (¬v = t → B v) × (v = t → B v) → X v := fun v a => (topBd3 (v = t) (B v) a).1
  have he: ∀ v, Function.Injective (e v) := fun v => Subtype.val_injective.comp (topBd3 _ _).injective
  have hrange: ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v) := fun x hx v => by
    have hB:x v ∈ B v := by
      by_cases hvAux:v = t
      · subst hvAux
        simpa [B] using hA x hx
      · simp [B, hvAux]
    exact ⟨(topBd3 _ _).symm ⟨x v, hB⟩, by simp [e]⟩
  have _ := ssA (not_not.2 (rfl:t = t)) (B t)
  refine ⟨_, _, inferInstance, inferInstance, fun z => S fun v => e v (z v),
    ⟨MaxH.sub' e fun _ => rfl, MaxH.castEqLast e he (fun _ => rfl) hrange⟩,
    ord2 hordAux t ht (fun v hvAux => ssA hvAux _) fun a => le_trans ?_ (hh (e t a)),
    fun G hG => (PolyVleft.castEqLast e he (fun _ => rfl) hrange).1 ?_⟩
  · have hinj:Function.Injective fun (z: ∀ v, (¬v = t → B v) × (v = t → B v)) v => e v (z v) :=
      fun z z' h => funext fun v => he v (congrFun h v)
    rw [← sum_image (f := fun x => |(S x:ℝ)|) hinj.injOn]
    refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => abs_nonneg _
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hx
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    rw [hz]
  · rw [out3 (X := fun v => B v), filter_eq', ite_eq_left (mem_univ t), sum_singleton, Fintype.card_coe]
    simpa only [B, Function.update_self] using intermediateFieldAdjoin_53 G hG
end APF.FlatR.OrdOriented
end
end

/- P.M44211 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.OrdOriented
variable {V:Type} {X Y:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
section posNode2
variable {P:Type}
/-- 用差定义posNode2 -/
def posNode2 (F:TensVal P) (ℓ:ℕ) (G:ℝ) (T:(∀ v, X v) → ℚ) (y:V → P):ℝ := F.val (labT T y)-isAlgIsRing F ℓ G T y
variable {F:TensVal P} {ℓ:ℕ} {G:ℝ} {y:V → P} (hℓ:ℓ.Prime) (hG:F.g y ≤ G) (hG0Aux:0 < G)
  {S:(∀ v, X v) → ℚ} {T:(∀ v, Y v) → ℚ}
include hℓ hG0Aux
/-- S换成T不改变posNode2 -/
theorem posNodeE (h:ProtectedH S T) (hT:T ≠ 0):posNode2 F ℓ G S y = posNode2 F ℓ G T y := by
  rw [posNode2, posNode2, F.congr h,
    le_antisymm (impSubset (F := F) (y := y) hℓ hG0Aux h.1 (sNeZero h hT)) (impSubset (F := F) (y := y) hℓ hG0Aux h.2 hT)]
/-- 比较posNode2第4参数的影响 -/
theorem posNodeBd2 (hS:S ≠ 0) (hT:T ≠ 0) (hint:Integral T) :
    posNode2 F ℓ G S y ≤ posNode2 F ℓ G (tensKron S T) y := by
  rw [posNode2, posNode2, F.mul _ _ y hS hT]
  linarith [addBd206 (F := F) (y := y) hℓ hG0Aux hS hT, mBd2 (F := F) (y := y) hℓ hG0Aux hint hT]
/-- 比较posNode2第4参数的影响 -/
theorem posNodeBd {ι:Type} [Fintype ι] [DecidableEq ι] {z:ι → SInfD V} {w:SInfD V}
    (hw:ProtectedH w.evalEqSum (intA fun i => (z i).evalEqSum)) (hS:S ≠ 0) (i:ι) :
    posNode2 F ℓ G (tensKron S (z i).evalEqSum) y ≤ posNode2 F ℓ G (tensKron S w.evalEqSum) y := by
  let r := intA fun k:{k // k ≠ i} => (z k).evalEqSum
  have hr:r ≠ 0 := intNeZero fun k => (z k).valNeZero31
  have hsplit:ProtectedH (intA fun i => (z i).evalEqSum) (tensKron (z i).evalEqSum r) :=
    ProtectedH.ofisomorphic (fun _ => Equiv.piSplitAt i _) fun _ => Fintype.prod_eq_mul_prod_subtype_ne _ i
  have he:ProtectedH (tensKron (tensKron S (z i).evalEqSum) r) (tensKron S w.evalEqSum) := protectedH (ofIsomorphicEquiv4 ..)
    (protected2 ⟨MaxH.reflA S, MaxH.reflA S⟩ (protected3 (protectedH hw hsplit)))
  rw [← posNodeE (F := F) (y := y) hℓ hG0Aux he (valNeZero9 hS w.valNeZero31)]
  exact posNodeBd2 (F := F) (y := y) hℓ hG0Aux (valNeZero9 hS (z i).valNeZero31) hr (Integral.intA fun k => (z k).valLeMul)
end posNode2
/-- 按定义求F.val的值 -/
theorem poly36 (F G:Flat) (z:SInfD V) (y:V → EuPl):F.val (labT z.evalEqSum y) = G.val (labT z.evalEqSum y) := by
  rw [SInfD.evalEqSum, F.intA _ fun _ => neIffArbitrary _, G.intA _ fun _ => neIffArbitrary _]
  refine sum_congr rfl fun i _ => ?_
  rw [F.logCard2, G.logCard2]
  rcases isEmpty_or_nonempty (z.S i) with hS | hS
  · rw [TensVal.g, TensVal.g, F.const _ _ fun u => hS.elim u, G.const _ _ fun u => hS.elim u]
  · rw [F.vleftE, G.vleftE]
/-- 反证得a≤b -/
private theorem aLeB24 {a b c:ℝ} (h: ∀ᶠ n:ℕ in atTop, n*a ≤ n*b+c):a ≤ b := by
  by_contra! hab
  have hlim:Tendsto (fun n:ℕ => (n:ℝ)*(a-b)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 hab)
  obtain ⟨n, h1, h2⟩ := (h.and (hlim.eventually_gt_atTop c)).exists
  linarith
/-- 化简得D≤c -/
private theorem aLeB11 {D L c:ℝ} (h: ∀ κ ∈ Set.Ioo (0:ℝ) 1, (1-κ)*(D-κ*L) ≤ c):D ≤ c := by
  have hlim:Tendsto (fun κ:ℝ => (1-κ)*(D-κ*L)) (𝓝[>] 0) (𝓝 ((1-0)*(D-0*L))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) 0)
  simpa using le_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT one_pos) h)
/-- 选取R控制0 -/
private theorem logPos3 {x:ℝ} (hx:0 ≤ x) :
    ∃ R:ℕ, 0 < R ∧ x ≤ Real.log R ∧ Real.log R ≤ x+Real.log 2 := by
  have h1 := Nat.le_ceil (Real.exp x)
  have h2 := (Nat.ceil_lt_add_one (Real.exp_pos x).le).le
  have hpos:(0:ℝ) < ⌈Real.exp x⌉₊ := (Real.exp_pos x).trans_le h1
  refine ⟨⌈Real.exp x⌉₊, by exact_mod_cast hpos, (Real.le_log_iff_exp_le hpos).2 h1,
    (Real.log_le_iff_le_exp hpos).2 ?_⟩
  rw [Real.exp_add, Real.exp_log two_pos]
  linarith [Real.one_le_exp hx]
section oriented
variable {EvalElimCondition Wo:V → Type} [∀ v, Fintype (EvalElimCondition v)] [∀ v, Fintype (Wo v)] {O:(∀ v, EvalElimCondition v × Wo v) → ℚ}
  {y:V → EuPl} {ord:V → ℕ} {specCommRingCat_9 h j c G:ℝ}
/-- 给出equivArrow2的取值规则 -/
private def equivArrow2 (n:ℕ) (v:V):(Fin n → EvalElimCondition v) × (Fin n → Wo v) ≃ (Fin n → EvalElimCondition v × Wo v) :=
  (Equiv.arrowProdEquivProdArrow _ _ _).symm
omit [Fintype V] [DecidableEq V] [∀ v, Fintype (EvalElimCondition v)] [∀ v, Fintype (Wo v)] in
/-- 把ordA n O x化为tensPow -/
private theorem ordE3 (n:ℕ) (x):ordA n O x = tensPow n O fun v => equivArrow2 n v (x v) := rfl
/-- 将F.val化为积 -/
private theorem poly58 (F:TensVal EuPl) (n:ℕ):F.val (labT (ordA n O) y) = n*F.val (labT O y) := by
  rw [F.congr (ProtectedH.ofisomorphic _ (ordE3 n)), F.pow]
/-- 反证传递SecIsSec条件 -/
private theorem ordPoly {F:TensVal EuPl} (h0:O ≠ 0) (hValueNonneg_4:0 < specCommRingCat_9) (intermediateFieldAdjoin_53:SecIsSec O y (F.val (labT O y)-specCommRingCat_9) c)
    {n:ℕ} (hn:1 ≤ n):SecIsSec (ordA n O) y (F.val (labT (ordA n O) y)-specCommRingCat_9) (n*c) := by
  intro G hG
  refine injSurj _ (ordE3 n) ((intermediateFieldAdjoin_53 G ?_).rkEqSm h0 n)
  rw [poly58, poly58] at hG
  have hn':(1:ℝ) ≤ n := by exact_mod_cast hn
  by_contra! hlt
  nlinarith
omit [DecidableEq V] in
/-- 将logCard7值化为n*logCard7 Wo -/
private theorem mul1461 (n:ℕ):logCard7 (fun v => Fin n → Wo v) = n*logCard7 Wo := by
  simp [logCard7, mul_sum]
variable (C:LiouvilleCertificate) [Nonempty V] (hO:Integral O) (h0:O ≠ 0) (hh:OrdUpdate O ord h) (hValueNonneg_4:0 < specCommRingCat_9)
  (hj:0 ≤ j) (intermediateFieldAdjoin_53:SecIsSec O y (C.F.val (labT O y)-specCommRingCat_9) (logCard7 Wo-j)) (hG:Flat.Vleft y ≤ G) (hG0Aux:0 < G)
  {S:Finset ℕ} (hS: ∀ ℓ ∈ S, ℓ.Prime)
include hO h0 hh hValueNonneg_4 hj intermediateFieldAdjoin_53 hG hG0Aux hS
/-- 逐项比较证最终满足和条件 -/
private theorem logBd446 {κ η:ℝ} (hκ:κ ∈ Set.Ioo (0:ℝ) 1) (hη:Flat.Vleft y*Real.log 4 < κ*η) :
    ∀ᶠ n:ℕ in atTop, (1-κ) * ∑ ℓ ∈ S, Real.log ℓ*(n*(posNode2 C.F.toTensVal ℓ G O y-κ)-η) ≤
      n*(h+j)+Real.log 2 := by
  have hg:C.F.g y ≤ G := (C.F.vleftE y).trans_le hG
  have hallAux := (eventually_all_finset S).2 fun ℓ hℓ => FlatR.polyBd2 (hS ℓ hℓ) hg hG0Aux hO h0 hκ.1
  filter_upwards [hallAux, eventually_ge_atTop 1] with n hn hn1
  choose! b U hU hcongrA hb hvalAux using fun ℓ hℓ => hn ℓ hℓ η
  obtain ⟨R, hR, hlowAux, hupAux⟩ := logPos3 (mul_nonneg n.cast_nonneg hj)
  have he := ProtectedH.ofisomorphic _ (ordE3 (O := O) n)
  have core := logBd135 C (he.1.valLeMul (hO.rkEqSm n)) (sNeZero he (valNeZero8 h0 n)) y (hh.ordA n) hValueNonneg_4
    (ordPoly h0 hValueNonneg_4 intermediateFieldAdjoin_53 hn1) hR ((mul1461 n).trans_le (by linarith)) S hS
    (fun ℓ x => U ℓ fun v => equivArrow2 n v (x v)) b (η := η)
    (fun ℓ hℓ => ⟨fun _ => hU ℓ hℓ _, fun _ => hcongrA ℓ hℓ _, fun hNeA => ?_⟩) hκ hη
  · have hsum: ∑ ℓ ∈ S, Real.log ℓ*(n*(posNode2 C.F.toTensVal ℓ G O y-κ)-η) ≤ ∑ ℓ ∈ S, b ℓ*Real.log ℓ :=
      sum_le_sum fun ℓ hℓ => (mul_le_mul_of_nonneg_left (hb ℓ hℓ) (Real.log_natCast_nonneg ℓ)).trans_eq (mul_comm ..)
    linarith [mul_le_mul_of_nonneg_left hsum (sub_pos.2 hκ.2).le]
  · have hU':ProtectedH (fun x => U ℓ fun v => equivArrow2 n v (x v)) (U ℓ) := ProtectedH.ofisomorphic _ fun _ => rfl
    rw [C.F.congr hU', poly58]
    exact hvalAux ℓ hℓ (hU'.1.rkBd.lamNeZero hNeA)
/-- 逐项时用h+j控制对数和 -/
private theorem logLeAdd8: ∑ ℓ ∈ S, Real.log ℓ*posNode2 C.F.toTensVal ℓ G O y ≤ h+j := by
  refine aLeB11 (L := ∑ ℓ ∈ S, Real.log ℓ) fun κ hκ => ?_
  let η := (Flat.Vleft y*Real.log 4+1)/κ
  have hη:Flat.Vleft y*Real.log 4 < κ*η := by
    rw [mul_div_cancel₀ _ hκ.1.ne']
    exact lt_add_one _
  refine aLeB24 (c := Real.log 2+(1-κ)*(η * ∑ ℓ ∈ S, Real.log ℓ))
    ((logBd446 C hO h0 hh hValueNonneg_4 hj intermediateFieldAdjoin_53 hG hG0Aux hS hκ hη).mono fun n hn => ?_)
  have hsum: ∑ ℓ ∈ S, Real.log ℓ*(n*(posNode2 C.F.toTensVal ℓ G O y-κ)-η) =
      n*(∑ ℓ ∈ S, Real.log ℓ*posNode2 C.F.toTensVal ℓ G O y-κ * ∑ ℓ ∈ S, Real.log ℓ) -
        η * ∑ ℓ ∈ S, Real.log ℓ := by
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun ℓ _ => by ring
  rw [hsum] at hn
  linarith
end oriented
/-- 逐项时用h+j控制对数和 -/
theorem OrdCard.logLeAdd8 (C:LiouvilleCertificate) [Nonempty V] {T:(∀ v, X v) → ℚ} (hT:Integral T)
    (h0:T ≠ 0) {y:V → EuPl} {ord:V → ℕ} {specCommRingCat_9 h j G:ℝ} (hValueNonneg_4:0 < specCommRingCat_9) (hj:0 ≤ j) (hG:Flat.Vleft y ≤ G)
    (hG0Aux:0 < G) (aMemB:OrdCard T y ord h j {F | C.F.val (labT T y)-specCommRingCat_9 ≤ F.val (labT T y)})
    {S:Finset ℕ} (hS: ∀ ℓ ∈ S, ℓ.Prime): ∑ ℓ ∈ S, Real.log ℓ*posNode2 C.F.toTensVal ℓ G T y ≤ h+j := by
  obtain ⟨EvalElimCondition, Wo, _, _, O, he, hh, intermediateFieldAdjoin_53⟩ := aMemB
  have hPoly8:SecIsSec O y (C.F.val (labT O y)-specCommRingCat_9) (logCard7 Wo-j) := fun F hF =>
    intermediateFieldAdjoin_53 F (by rwa [C.F.congr he, F.congr he] at hF)
  refine le_of_eq_of_le (sum_congr rfl fun ℓ hℓ => ?_)
    (OrdOriented.logLeAdd8 C (he.1.valLeMul hT) (sNeZero he h0) hh hValueNonneg_4 hj hPoly8 hG hG0Aux hS)
  rw [posNodeE (F := C.F.toTensVal) (y := y) (hS ℓ hℓ) hG0Aux he h0]
end APF.FlatR.OrdOriented
end
end

/- P.M07424 -/
section
open Finset Filter Topology
noncomputable section
namespace APF
section
namespace FlatR
end FlatR
open APF.FlatR
variable {V P:Type} {X Y:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
/-- 用h+j控制对数和 -/
theorem FlatR.logLeAdd22 (C:LiouvilleCertificate) {T:(∀ v, X v) → ℚ} (hT:Integral T) (h0:T ≠ 0) (y:V → EuPl) (t:V)
    (A:Finset (X t)) (hA: ∀ x, T x ≠ 0 → x t ∈ A) {specCommRingCat_9 j h G:ℝ} (hValueNonneg_4:0 < specCommRingCat_9) (hj:0 ≤ j)
    (hG:Flat.Vleft y ≤ G) (hG0Aux:0 < G) (intermediateFieldAdjoin_53:SecIsSec T y (C.F.val (labT T y)-specCommRingCat_9) (Real.log A.card-j))
    (hh: ∀ a, open Classical in ∑ x with x t = a, |(T x:ℝ)| ≤ Real.exp h)
    (S:Finset ℕ) (hS: ∀ ℓ ∈ S, ℓ.Prime) (z:ℕ → SInfD V) :
    ∑ ℓ ∈ S, Real.log ℓ*(C.F.val (labT (tensKron T (z ℓ).evalEqSum) y)-isAlgIsRing C.F.toTensVal ℓ G (tensKron T (z ℓ).evalEqSum) y) ≤
      h+j := by
  have _:Nonempty V := ⟨t⟩
  obtain ⟨w, hw⟩ := SInfD.prod13 fun ℓ:S => z ℓ
  obtain ⟨ord, hordAux, ht⟩ := OrdOriented.injNeOrd t
  have aMemB:OrdOriented.OrdCard (tensKron T w.evalEqSum) y ord (h+0) (j+0)
      {F | C.F.val (labT (tensKron T w.evalEqSum) y)-specCommRingCat_9 ≤ F.val (labT (tensKron T w.evalEqSum) y)} := by
    refine (OrdOriented.ord4 hordAux ht A hA (fun F hF => intermediateFieldAdjoin_53 F ?_) hh).kronMapEqTr (OrdOriented.ord6 hordAux w) h0 w.valNeZero31
    rw [Set.mem_ofPred_eq, C.F.mul _ _ y h0 w.valNeZero31, F.mul _ _ y h0 w.valNeZero31, OrdOriented.poly36 F C.F] at hF
    linarith
  rw [add_zero, add_zero] at aMemB
  refine le_trans (sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg ℓ))
    (aMemB.logLeAdd8 C (hT.kronMapEqTr w.valLeMul) (valNeZero9 h0 w.valNeZero31) hValueNonneg_4 hj hG hG0Aux hS)
  exact OrdOriented.posNodeBd (F := C.F.toTensVal) (y := y) (hS ℓ hℓ) hG0Aux hw h0 ⟨ℓ, hℓ⟩
/-- 化简得lamA C.F.toTensVal ℓ G y -/
theorem FlatR.powDvdIdeal (C:LiouvilleCertificate) [Nonempty V] {ℓ:ℕ} (hℓ:ℓ.Prime) (y:V → EuPl) {G:ℝ} (hG:Flat.Vleft y ≤ G)
    (hG0Aux:0 < G):lamA C.F.toTensVal ℓ G y := by
  intro z
  let one:(V → Unit) → ℚ := eqTens univ
  have honeA: ∀ x, one x = 1 := fun x => by simp [one, eqTens]
  have intermediateFieldAdjoin_53:SecIsSec one y (C.F.val (labT one y)-1) (Real.log (univ:Finset Unit).card-0) := fun F _ => by
    simpa using logCard6 (M := Unit) F univ_nonempty y
  have hA := logLeAdd22 C (intAux2 _) (neIffArbitrary _) y (Classical.arbitrary V) univ (fun _ _ => mem_univ _)
    (h := 0) one_pos le_rfl hG hG0Aux intermediateFieldAdjoin_53 (fun a => by simp [eqTens]) {ℓ} (by simpa) fun _ => z
  have he:ProtectedH (tensKron one z.evalEqSum) z.evalEqSum :=
    ProtectedH.ofisomorphic (fun _ => Equiv.punitProd _) fun x => by simp [tensKron, honeA]
  have hd := OrdOriented.posNodeE (F := C.F.toTensVal) (y := y) hℓ hG0Aux he z.valNeZero31
  rw [sum_singleton, add_zero, ← OrdOriented.posNode2, hd, OrdOriented.posNode2] at hA
  exact sub_nonpos.1 (nonpos_of_mul_nonpos_right hA (Real.log_pos (by exact_mod_cast hℓ.one_lt)))
/-- 用h+j控制对数和 -/
theorem FlatR.logLeAdd5 (C:LiouvilleCertificate) {T:(∀ v, X v) → ℚ} (hT:Integral T) (h0:T ≠ 0) (y:V → EuPl) (t:V)
    (A:Finset (X t)) (hA: ∀ x, T x ≠ 0 → x t ∈ A) {specCommRingCat_9 j h G:ℝ} (hValueNonneg_4:0 < specCommRingCat_9) (hj:0 ≤ j)
    (hG:Flat.Vleft y ≤ G) (hG0Aux:0 < G) (intermediateFieldAdjoin_53:SecIsSec T y (C.F.val (labT T y)-specCommRingCat_9) (Real.log A.card-j))
    (hh: ∀ a, open Classical in ∑ x with x t = a, |(T x:ℝ)| ≤ Real.exp h)
    (S:Finset ℕ) (hS: ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ*(C.F.val (labT T y)-sInfPoly C.F.toTensVal ℓ G T y) ≤ h+j := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨ε, hε, hεδ⟩ := exists_pos_mul_lt hδ (∑ ℓ ∈ S, Real.log ℓ)
  have hz (ℓ:ℕ): ∃ z:SInfD V, isAlgIsRing C.F.toTensVal ℓ G (tensKron T z.evalEqSum) y-C.F.val (labT z.evalEqSum y) <
      sInfPoly C.F.toTensVal ℓ G T y+ε := by
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := Real.lt_sInf_add_pos
      (s := {r | ∃ z:SInfD V, r = isAlgIsRing C.F.toTensVal ℓ G (tensKron T z.evalEqSum) y-C.F.val (labT z.evalEqSum y)})
      ⟨_, ⟨0, Fin.elim0, Fin.elim0⟩, rfl⟩ hε
    exact ⟨z, hz⟩
  choose z hz using hz
  have hsum: ∑ ℓ ∈ S, Real.log ℓ*(C.F.val (labT T y)-sInfPoly C.F.toTensVal ℓ G T y) ≤ ∑ ℓ ∈ S, (Real.log ℓ *
      (C.F.val (labT (tensKron T (z ℓ).evalEqSum) y)-isAlgIsRing C.F.toTensVal ℓ G (tensKron T (z ℓ).evalEqSum) y)+Real.log ℓ*ε) := by
    refine sum_le_sum fun ℓ _ => ?_
    rw [← mul_add, C.F.mul _ _ y h0 (z ℓ).valNeZero31]
    exact mul_le_mul_of_nonneg_left (by linarith [hz ℓ]) (Real.log_natCast_nonneg ℓ)
  rw [sum_add_distrib, ← sum_mul] at hsum
  linarith [logLeAdd22 C hT h0 y t A hA hValueNonneg_4 hj hG hG0Aux intermediateFieldAdjoin_53 hh S hS z]
/-- 定义vleftLeRfl -/
def LiouvilleCertificate.vleftLeRfl (C:LiouvilleCertificate) [Nonempty V] {ℓ:ℕ} (hℓ:ℓ.Prime) (y:V → EuPl)
    (hy:0 < Flat.Vleft y):GNonnegNonneg V :=
  FlatR.vleftLeRfl hℓ (C.F.vleftE y).le hy (powDvdIdeal C hℓ y le_rfl hy)
end
end APF
end
end

/- P.M44667 -/
section
open Finset
noncomputable section
namespace APF.FlatR.TypeLeSurj
section setoidMem
variable {E:Type} [Fintype E] [DecidableEq E] {X:Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T:(∀ v, X v) → ℚ}
/-- 素数泛函中有0≤log26 T v -/
theorem logNonneg9 (T:(∀ v, X v) → ℚ) (v:Bool ⊕ E):0 ≤ log26 T v := Real.log_natCast_nonneg _
/-- 化简得log26 T v≤c -/
theorem logLeC3 (h0:T ≠ 0) {v:Bool ⊕ E} {α:Type} (S:Finset α) (f:α → X v)
    (h: ∀ x, T x ≠ 0 → ∃ a ∈ S, f a = x v) {c:ℝ} (hc: #S ≤ Real.exp c):log26 T v ≤ c := by
  classical
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
  rw [log26, Real.log_le_iff_le_exp (Nat.cast_pos.2 (card_pos.2 ⟨x₀ v, by simpa using ⟨x₀, hx₀, rfl⟩⟩))]
  refine le_trans (Nat.cast_le.2 (card_le_card_of_surjOn f fun a ha => ?_)) hc
  obtain ⟨x, hx, rfl⟩ := (mem_filter.1 ha).2
  exact h x hx
/-- 用log26 T v控制基数 -/
theorem logBd642 {v:Bool ⊕ E} {α:Type} [Fintype α] (f:α → X v) (hf:Function.Injective f)
    (h: ∀ a, ∃ x, T x ≠ 0 ∧ x v = f a):Real.log (Fintype.card α) ≤ log26 T v :=
  logBd125 (card_le_card_of_injOn f (fun a _ => by simpa using h a) hf.injOn)
end setoidMem
variable {ρ κ:Type} [Fintype ρ] [Fintype κ] {I:Finset BinIdx} {E:Finset ℝ} {j n:ℕ}
  {s:FCS BinIdx ρ κ} {τ:MoveCarrier E → κ ⊕ ρ → ℕ}
/-- 将Fintype.card化为指数 -/
theorem exp110 (A:Type) [Fintype A] [Nonempty A] (n:ℕ) :
    (Fintype.card (Fin n → A):ℝ) = Real.exp (n*Real.log (Fintype.card A)) := by
  rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.2 Fintype.card_pos)]
  simp
/-- 素数泛函中ρ非空 -/
theorem cProps9 (hn:0 < n) (h:moveCarrier s I E j n τ ≠ 0) :
    Nonempty ρ ∧ Nonempty κ ∧ Nonempty (DyadSample I j) :=
  let ⟨r, i, ω, _⟩ := exCMFieldProperties h
  ⟨⟨r ⟨0, hn⟩⟩, ⟨i ⟨0, hn⟩⟩, ⟨ω ⟨0, hn⟩⟩⟩
/-- 用基数控制log26 -/
theorem logBd179 (hn:0 < n) (h:moveCarrier s I E j n τ ≠ 0) :
    log26 (moveCarrier s I E j n τ) (.inl false) ≤ n*smFunc I j+n*Real.log (Fintype.card κ) := by
  obtain ⟨-, _, _⟩ := cProps9 hn h
  refine logLeC3 h (univ:Finset ((Fin n → DyadSample I j) × (Fin n → κ)))
    (fun p k => (.inl (p.2 k), (p.1 k).lab ⊥)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, -, rfl⟩ := evalId5 hx
    exact ⟨(ω, i), mem_univ _, rfl⟩
  · rw [card_univ, Fintype.card_prod, Nat.cast_mul, exp110, exp110, Real.exp_add, smFunc]
/-- 用和控制log26 -/
private theorem logLeAdd17 (hn:0 < n) (h:moveCarrier s I E j n τ ≠ 0) (W:Finset (Fin n → ρ))
    (hW: ∀ r, logLeRk (fun a => a) r = inlInr15 τ → r ∈ W) {c:ℝ} (hc: #W ≤ Real.exp c) :
    log26 (moveCarrier s I E j n τ) (.inl true) ≤ n*smFunc I j+c := by
  obtain ⟨-, -, _⟩ := cProps9 hn h
  refine logLeC3 h ((univ:Finset (Fin n → DyadSample I j)) ×ˢ W)
    (fun p k => (.inr (p.2 k), (p.1 k).lab ⊥)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, ho, rfl⟩ := evalId5 hx
    exact ⟨(ω, r), mem_product.2 ⟨mem_univ _, hW r ho.row⟩, rfl⟩
  · rw [card_product, card_univ, Nat.cast_mul, exp110, Real.exp_add, smFunc]
    exact mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
/-- 用和式控制log26 -/
theorem logLeNegLog (hn:0 < n) (h:moveCarrier s I E j n τ ≠ 0) :
    log26 (moveCarrier s I E j n τ) (.inl true) ≤ n*smFunc I j+n * ∑ r, Real.negMulLog (inlInr15 τ r/n) := by
  classical
  exact logLeAdd17 hn h {r | logLeRk (fun a => a) r = inlInr15 τ} (by simp)
    (expBd59 hn _ _ fun _ hr => (mem_filter.1 hr).2)
/-- 用基数控制log26 -/
theorem logBd189 (hn:0 < n) (h:moveCarrier s I E j n τ ≠ 0) :
    log26 (moveCarrier s I E j n τ) (.inl true) ≤ n*smFunc I j+n*Real.log (Fintype.card ρ) := by
  classical
  obtain ⟨_, -, -⟩ := cProps9 hn h
  exact logLeAdd17 hn h univ (by simp) (exp110 ρ n).le
/-- 用log26控制乘n的积 -/
theorem mulLeLog5 (h:moveCarrier s I E j n τ ≠ 0):n*smFunc I j ≤ log26 (moveCarrier s I E j n τ) (.inl true) := by
  obtain ⟨r, i, -, ho⟩ := exCMFieldProperties h
  have := logBd642 (T := moveCarrier s I E j n τ) (fun ω:Fin n → DyadSample I j => evalE2 s E r i ω (.inl true))
    (fun _ _ e => (rId e).2) fun ω => ⟨_, ho.evalNeZero6 ω, rfl⟩
  simpa [smFunc] using this
/-- 逐项时用基数控制log26 -/
theorem logBd136 (hn:0 < n) (h:moveCarrier s I E j n τ ≠ 0) (e:E) :
    log26 (moveCarrier s I E j n τ) (.inr e) ≤
      n*Real.log (Fintype.card κ) + ∑ c, inlInr17 τ c*logUniv2 (s.x c e) I j := by
  classical
  obtain ⟨-, _, _⟩ := cProps9 hn h
  let lab:κ → Finset (OneMod I j) := fun c => univ.image (DyadSample.lab (s.x c e))
  let W:Finset (Fin n → κ) := {i | logLeRk (fun a => a) i = inlInr17 τ}
  refine logLeC3 h (W.sigma fun i => Fintype.piFinset fun k => lab (i k))
    (fun p k => (.inl (p.1 k), p.2 k)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, ho, rfl⟩ := evalId5 hx
    refine ⟨⟨i, fun k => (ω k).lab (s.x (i k) e)⟩, mem_sigma.2 ⟨by simpa [W] using ho.scalarIm, ?_⟩, rfl⟩
    exact Fintype.mem_piFinset.2 fun k => mem_image_of_mem _ (mem_univ _)
  · have hlab (c:κ):(#(lab c):ℝ) = Real.exp (logUniv2 (s.x c e) I j) :=
      (Real.exp_log (Nat.cast_pos.2 (card_pos.2 (univ_nonempty.image _)))).symm
    have htermA: ∀ i ∈ W, (#(Fintype.piFinset fun k => lab (i k)):ℝ) =
        Real.exp (∑ c, inlInr17 τ c*logUniv2 (s.x c e) I j) := fun i hi => by
      rw [Fintype.card_piFinset, Nat.cast_prod, prod_congr rfl fun k _ => hlab (i k), ← Real.exp_sum,
        sum28 (fun a => a) i fun c => logUniv2 (s.x c e) I j, (mem_filter.1 hi).2]
      simp only [mul_comm]
    rw [card_sigma, Nat.cast_sum, sum_congr rfl htermA, sum_const, nsmul_eq_mul, Real.exp_add, ← exp110]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_univ _)) (Real.exp_pos _).le
/-- 推出derivW j^2=2/2^j -/
theorem pow43 (j:ℕ):derivW j^2 = 2/2^j := Real.sq_sqrt (by positivity)
/-- 改写得derivW j^2≤2 -/
theorem powBd307 (j:ℕ):derivW j^2 ≤ 2 := by
  rw [pow43]
  exact div_le_self zero_le_two (one_le_pow₀ one_le_two)
/-- 多项式估算得derivW j≤2 -/
theorem expBd2 (j:ℕ):derivW j ≤ 2 := by nlinarith [powBd307 j, valPos10 j]
/-- 清分母时用基数控制积 -/
theorem powLeLog6 (I:Finset BinIdx) (j:ℕ):smFunc I j*derivW j^2 ≤ 2*Real.log (Fintype.card (MatAckD I)) := by
  have h:smFunc I j ≤ 2^j*Real.log (Fintype.card (MatAckD I)) := by
    have := logBd125 (Fintype.card_le_of_injective (fun ω:DyadSample I j => ω.1) Subtype.val_injective)
    rwa [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_two] at this
  rw [pow43]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
  field_simp
end APF.FlatR.TypeLeSurj
end
end

/- P.M19788 -/
section
open Finset MeasureTheory
noncomputable section
namespace APF.FlatR.TypeLeSurj
variable {ρ κ:Type} [Fintype ρ] [Fintype κ] {I:Finset BinIdx} {E:Finset ℝ} {j n:ℕ}
  {s:FCS BinIdx ρ κ} {τ:MoveCarrier E → κ ⊕ ρ → ℕ}
/-- 推出0≤logUniv2 Y I j -/
theorem valNonneg286 (Y:SampPart BinIdx) (I:Finset BinIdx) (j:ℕ):0 ≤ logUniv2 Y I j := Real.log_natCast_nonneg _
/-- 比较logUniv2在Y'和Y处 -/
theorem factorsPropsLe {Y Y':SampPart BinIdx} (h:Y ≤ Y'):logUniv2 Y' I j ≤ logUniv2 Y I j := by
  classical
  have hf:Function.FactorsThrough (DyadSample.lab Y':DyadSample I j → _) (DyadSample.lab Y) := fun _ _ => DyadSample.lab7 h
  refine logBd125 (card_le_card_of_surjOn (Function.extend (DyadSample.lab Y) (DyadSample.lab Y') id) fun l hl => ?_)
  obtain ⟨ω, -, rfl⟩ := mem_image.1 hl
  exact ⟨_, mem_image_of_mem _ (mem_univ ω), hf.extend_apply id ω⟩
/-- 由单调性证logUniv2可积 -/
theorem intOnGtIoi9 {x:PathP BinIdx} (hx:x.IsFilOn I) (j:ℕ) :
    IntegrableOn (fun t => logUniv2 (x t) I j) (Set.Ioi 0) := by
  obtain ⟨t₀, ht₀⟩ := hx.high
  have hanti:Antitone fun t => logUniv2 (x t) I j := fun _ _ h => factorsPropsLe (hx.mono h)
  have h1:IntegrableOn (fun t => logUniv2 (x t) I j) (Set.Icc 0 t₀) :=
    (hanti.antitoneOn _).integrableOn_isCompact isCompact_Icc
  refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun t ht => ?_
  have:t₀ ≤ t := le_of_not_ge fun h => ht.2 ⟨le_of_lt ht.1, h⟩
  rw [top_le_iff.1 (ht₀.ge.trans (hx.mono this)), logUnivEqZero]
/-- 环化简，将ioiUniv化为商 -/
theorem log46 (x:PathP BinIdx) (I:Finset BinIdx) (j:ℕ) :
    ioiUniv x I j = (∫ t in Set.Ioi (0:ℝ), logUniv2 (x (t*(derivW j)⁻¹)) I j)/2 := by
  rw [integral_comp_mul_right_Ioi (fun t => logUniv2 (x t) I j) 0 (inv_pos.2 (valPos10 j)), ioiUniv, zero_mul, inv_inv,
    smul_eq_mul]
  ring
/-- 逐项时用对数和控制ioiLog -/
theorem mulLeLog4 (hx: ∀ c, (s.x c).IsFilOn I) {M:ℝ} (hM0Aux:0 ≤ M) (hM: ∀ e ∈ E, e ≤ M) (hn:0 < n)
    (h:moveCarrier s I E j n τ ≠ 0):ioiLog (moveCarrier s I E j n τ) (fun e:E => e*derivW j) ≤
      ∑ c, inlInr17 τ c*ioiUniv (s.x c) I j+M*Real.log (Fintype.card κ)*n := by
  have hw := valPos10 j
  have hκ:0 ≤ n*Real.log (Fintype.card κ) := mul_nonneg n.cast_nonneg (Real.log_natCast_nonneg _)
  set a:ℝ → ℝ := (Set.Ioc 0 (M*derivW j)).indicator fun _ => n*Real.log (Fintype.card κ) with ha
  set b:κ → ℝ → ℝ := fun c t => inlInr17 τ c*logUniv2 (s.x c (t*(derivW j)⁻¹)) I j with hb
  have hai:IntegrableOn a (Set.Ioi 0) :=
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc).integrableOn
  have hbiAux (c:κ):IntegrableOn (b c) (Set.Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_right_iff (fun t => logUniv2 (s.x c t) I j) 0 (inv_pos.2 hw)).2
      (by simpa using intOnGtIoi9 (hx c) j)
    exact this.const_mul _
  have hb0Aux (t:ℝ):0 ≤ ∑ c, b c t := sum_nonneg fun c _ => mul_nonneg (Nat.cast_nonneg _) (valNonneg286 ..)
  have ha0 (t:ℝ):0 ≤ a t := Set.indicator_nonneg (fun _ _ => hκ) t
  have hle:(∫ t in Set.Ioi (0:ℝ), ⨆ e:E, if t ≤ e*derivW j then log26 (moveCarrier s I E j n τ) (.inr e) else 0) ≤
      ∫ t in Set.Ioi (0:ℝ), (a t + ∑ c, b c t) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun t => Real.iSup_nonneg fun e => ?_)
      (hai.add (integrable_finsetSum _ fun c _ => hbiAux c)) ?_
    · split_ifs
      exacts [logNonneg9 .., le_rfl]
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
    refine Real.iSup_le (fun e => ?_) (add_nonneg (ha0 t) (hb0Aux t))
    split_ifs with hte
    · have hmem:t ∈ Set.Ioc 0 (M*derivW j) := ⟨ht, hte.trans (mul_le_mul_of_nonneg_right (hM e e.2) hw.le)⟩
      refine (logBd136 hn h e).trans (add_le_add (by rw [ha, Set.indicator_of_mem hmem]) ?_)
      refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (factorsPropsLe ((hx c).mono ?_)) (Nat.cast_nonneg _)
      exact (mul_inv_le_iff₀ hw).2 hte
    · exact add_nonneg (ha0 t) (hb0Aux t)
  have hA: ∫ t in Set.Ioi (0:ℝ), a t = M*derivW j*(n*Real.log (Fintype.card κ)) := by
    rw [ha, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 Set.Ioc_subset_Ioi_self, setIntegral_const,
      Real.volume_real_Ioc_of_le (mul_nonneg hM0Aux hw.le), sub_zero, smul_eq_mul]
  have hB: ∑ c, ∫ t in Set.Ioi (0:ℝ), b c t = 2 * ∑ c, inlInr17 τ c*ioiUniv (s.x c) I j := by
    rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [hb, integral_const_mul, log46]
    ring
  rw [integral_add hai (integrable_finsetSum _ fun c _ => hbiAux c), integral_finsetSum _ fun c _ => hbiAux c,
    hA, hB] at hle
  rw [ioiLog]
  nlinarith [mul_le_mul_of_nonneg_left (expBd2 j) (mul_nonneg hM0Aux hκ)]
end APF.FlatR.TypeLeSurj
end
end

/- P.M83908 -/
section
open Finset
noncomputable section
namespace APF.FlatR.TypeLeSurj
variable {ρ κ:Type} [Fintype ρ] [Fintype κ] {I:Finset BinIdx} {E:Finset ℝ} {j n:ℕ}
  {s:FCS BinIdx ρ κ} {τ:MoveCarrier E → κ ⊕ ρ → ℕ}
/-- 用绝对值定义hiAux -/
abbrev hiAux (s:FCS BinIdx ρ κ) (r:ρ) (i:κ):ℝ := |(s.v r i:ℝ)|
/-- 逐项时用M控制和式 -/
theorem iccLeExp {M:ℝ} (hM0Aux:0 ≤ M)
    (hM: ∀ (r:Fin n → ρ) (U:Finset (Fin n → κ)), (∀ i ∈ U, GroundFld6 s τ r i) → ∑ i ∈ U, ∏ k, hiAux s (r k) (i k) ≤ M)
    (a:Fin n → MoveCarrier2 ρ κ I j) (W:Finset (MoveCarrier E → Fin n → MoveCarrier2 ρ κ I j)) (hW: ∀ x ∈ W, x (.inl true) = a) :
    ∑ x ∈ W, |(moveCarrier s I E j n τ x:ℝ)| ≤ M := by
  classical
  by_cases h: ∀ x ∈ W, moveCarrier s I E j n τ x = 0
  · rwa [sum_eq_zero fun x hx => by rw [h x hx, Rat.cast_zero, abs_zero]]
  push Not at h
  obtain ⟨x₀, hx₀, hNeA⟩ := h
  obtain ⟨r, i₀, ω, -, rfl⟩ := evalId5 hNeA
  let U:Finset (Fin n → κ) := {i | GroundFld6 s τ r i}
  have hU (i) (hi:i ∈ U):GroundFld6 s τ r i := (mem_filter.1 hi).2
  calc ∑ x ∈ W, |(moveCarrier s I E j n τ x:ℝ)|
      ≤ ∑ x ∈ U.image fun i => evalE2 s E r i ω, |(moveCarrier s I E j n τ x:ℝ)| := by
        rw [← sum_filter_ne_zero W]
        refine sum_le_sum_of_subset_of_nonneg (fun x hx' => ?_) fun _ _ _ => abs_nonneg _
        obtain ⟨hx, hx0⟩ := mem_filter.1 hx'
        obtain ⟨r', i, ω', ho, rfl⟩ := evalId5 (Rat.cast_ne_zero.1 (abs_ne_zero.1 hx0))
        obtain ⟨rfl, rfl⟩ := rId ((hW _ hx).trans (hW _ hx₀).symm)
        exact mem_image_of_mem _ (by simpa [U] using ho)
    _ = ∑ i ∈ U, ∏ k, hiAux s (r k) (i k) := by
        rw [sum_image fun i _ i' _ e => (iId3 (congrFun e _)).1]
        refine sum_congr rfl fun i hi => ?_
        rw [(hU i hi).evalEqProd, Rat.cast_prod, abs_prod]
        simp only [Rat.cast_intCast]
    _ ≤ M := hM r U hU
/-- 选取函数r₀控制和式 -/
theorem inlLeExp2 (hn:0 < n) (h:moveCarrier s I E j n τ ≠ 0) :
    ∃ (r₀:Fin n → ρ) (i₀:Fin n → κ), GroundFld6 s τ r₀ i₀ ∧ ∀ (a:Fin n → MoveCarrier2 ρ κ I j)
      (W:Finset (MoveCarrier E → Fin n → MoveCarrier2 ρ κ I j)), (∀ x ∈ W, x (.inl true) = a) →
      ∑ x ∈ W, |(moveCarrier s I E j n τ x:ℝ)| ≤
        Real.exp (logNegLog2 (hiAux s) n (valLtOne7 r₀ i₀)+Fintype.card ρ*Fintype.card κ*Real.log (n+1)) := by
  classical
  obtain ⟨r₁, i₁, -, h₁⟩ := exCMFieldProperties h
  obtain ⟨⟨r₀, i₀⟩, h₀, hmax⟩ := exists_max_image
    (univ.filter fun p:(Fin n → ρ) × (Fin n → κ) => GroundFld6 s τ p.1 p.2)
    (fun p => logNegLog2 (hiAux s) n (valLtOne7 p.1 p.2)) ⟨(r₁, i₁), by simpa using h₁⟩
  refine ⟨r₀, i₀, (mem_filter.1 h₀).2, iccLeExp (Real.exp_pos _).le fun r U hU => ?_⟩
  rw [Real.exp_add, mul_comm, ← Nat.cast_mul, Real.exp_nat_mul, Real.exp_log (by positivity)]
  refine sumLeCard12 r U _ (Real.exp_pos _).le fun i hi => ?_
  refine (sumLeExp3 (hiAux s) hn r (valLtOne7 r i) _ (fun i' hi' => (mem_filter.1 hi').2) fun i' hi' k => ?_).trans
    (Real.exp_le_exp.2 (hmax (r, i) (by simpa using hU i hi)))
  exact abs_pos.2 (Int.cast_ne_zero.2 ((hU i' (mem_filter.1 hi').1).ne k))
end APF.FlatR.TypeLeSurj
end
end

/- P.M75012 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR
open TypeLeSurj
variable {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] {I:Finset BinIdx} {E:Finset ℝ}
omit [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] in
/-- 逐点，把inl12化为inl20 -/
theorem inl17 (s:FCS BinIdx ρ κ) (j:ℕ):inl12 s I E j = fun v a => inl20 s I E j v a.1 := by
  funext v ⟨a, _⟩
  rcases v with (_ | _) | _ <;> rcases a with _ | _ <;> rfl
omit [DecidableEq κ] in
/-- 化简得limNe s I E j≠0 -/
theorem valNeZero125 [Nonempty ρ] {s:FCS BinIdx ρ κ} {Q:PathP BinIdx → Prop} (hs:s.IsAdmissible Q) {j:ℕ} (hj: #I ≤ j) :
    limNe s I E j ≠ 0 := by
  obtain ⟨r⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 r
  obtain ⟨ω⟩ := DyadSample.nonempPushforward hj
  refine Function.ne_iff.2 ⟨inlLab s I E j r i ω, ?_⟩
  simp [inlLabE, hi]
omit [DecidableEq ρ] [DecidableEq κ] in
/-- 推出Integral (limNe s I E j) -/
theorem intAux8 (s:FCS BinIdx ρ κ) (j:ℕ):Integral (limNe s I E j) := iocEqExp
omit [DecidableEq ρ] [DecidableEq κ] in
/-- 构造inlInr3的见证 -/
theorem inlInr3 {s:FCS BinIdx ρ κ} {j n:ℕ} {τ} (h:moveCarrier s I E j n τ ≠ 0) :
    ∑ i, inlInr17 τ i = n ∧ ∑ r, inlInr15 τ r = n := by
  obtain ⟨r, i, -, ho⟩ := exCMFieldProperties h
  exact ⟨ho.scalarIm ▸ sumEqN i, ho.row ▸ sumEqN r⟩
/-- 用绝对值和定义dimCond -/
private def dimCond (E:Finset ℝ):ℝ := ∑ e ∈ E, |e|
/-- 素数泛函中有0≤dimCond E -/
private theorem valNonneg288 (E:Finset ℝ):0 ≤ dimCond E := sum_nonneg fun _ _ => abs_nonneg _
/-- 素数泛函中有e≤dimCond E -/
private theorem eBd2 {e:ℝ} (he:e ∈ E):e ≤ dimCond E :=
  (le_abs_self e).trans (single_le_sum (f := fun e:ℝ => |e|) (fun _ _ => abs_nonneg _) he)
/-- 选取K控制Flat.Vleft -/
theorem flatBd (hE: ∀ e ∈ E, 0 < e): ∃ K:ℝ, ∀ (j:ℕ) (L:ℝ), 0 ≤ L →
    L ≤ Flat.Vleft (inlInr8 E j L) ∧ Flat.Vleft (inlInr8 E j L) ≤ L+K*derivW j := by
  refine ⟨Real.pi*dimCond E, fun j L hL => ?_⟩
  have hd:dist (0:EuPl) !₂[0, L] = L := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq hL]
  have hb := (Set.finite_range (inlInr8 E j L)).isBounded
  have hδ:0 ≤ dimCond E*derivW j := mul_nonneg (valNonneg288 E) (valPos10 j).le
  rw [vleftEqRange]
  refine ⟨hd.ge.trans (distBd47 hb ⟨.inl false, rfl⟩ ⟨.inl true, rfl⟩), ?_⟩
  have h := addBd43 (K := Set.range (inlInr8 E j L)) (Set.finite_range ![(0:EuPl), !₂[0, L]]).isBounded hδ ?_
  · rwa [← vleftEqRange ![(0:EuPl), !₂[0, L]], vleftEqDist, hd, ← mul_assoc] at h
  rintro _ ⟨(_ | _) | e, rfl⟩
  · exact ⟨0, ⟨0, rfl⟩, by simpa [inlInr8] using hδ⟩
  · exact ⟨_, ⟨1, rfl⟩, by simpa [inlInr8] using hδ⟩
  · have he:0 ≤ e*derivW j := mul_nonneg (hE e e.2).le (valPos10 j).le
    refine ⟨0, ⟨0, rfl⟩, le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (eBd2 e.2) (valPos10 j).le)⟩
    simp [inlInr8, EuclideanSpace.norm_eq, Real.sqrt_sq he]
section normLeEval
variable {s:FCS BinIdx ρ κ} {j n:ℕ} {τ:MoveCarrier E → κ ⊕ ρ → ℕ}
omit [DecidableEq κ] in
/-- 构造EquivChain所需映射 -/
private theorem sgEquivGt2 (hs:s.IsAdmissible (LocAux I E)) (hn:0 < n) (h:moveCarrier s I E j n τ ≠ 0) :
    EquivChain (moveCarrier s I E j n τ) (fun e:E => e*derivW j) (dimCond E*derivW j)
      (sgEquiv14 (moveCarrier s I E j n τ)) (sgEquivEquiv _) := by
  obtain ⟨-, ⟨i⟩, -⟩ := cProps9 hn h
  exact sgEquivGt (fun c => (hs.1 c).2.1.mono) (valNonneg288 E)
    (fun e he => ⟨((hs.1 i).2.2.1 e he).le, eBd2 he⟩) h
omit [DecidableEq ρ] [DecidableEq κ] in
/-- 用基数控制log26 -/
private theorem logBd413 (hn:0 < n) (h:moveCarrier s I E j n τ ≠ 0):log26 (moveCarrier s I E j n τ) (.inl false) ≤
    log26 (moveCarrier s I E j n τ) (.inl true)+n*Real.log (Fintype.card κ) :=
  (logBd179 hn h).trans (add_le_add_left (mulLeLog5 h) _)
/-- 用积定义logCard14 -/
private def logCard14 (ρ κ:Type) [Fintype ρ] [Fintype κ] (I:Finset BinIdx) (E:Finset ℝ):ℝ :=
  dimCond E^2*(2*(Real.log (Fintype.card (MatAckD I))+Real.log (Fintype.card ρ)+Real.log (Fintype.card κ)))
omit [DecidableEq ρ] [DecidableEq κ] in
/-- 展开得0≤logCard14 ρ κ I E -/
private theorem logCardNonneg:0 ≤ logCard14 ρ κ I E := by
  unfold logCard14
  positivity
omit [DecidableEq ρ] [DecidableEq κ] in
/-- 线性组合估计积的上界 -/
private theorem logLeCard (hn:0 < n) (h:moveCarrier s I E j n τ ≠ 0) (b:Bool) :
    log26 (moveCarrier s I E j n τ) (.inl b)*(dimCond E*derivW j)^2 ≤ logCard14 ρ κ I E*n := by
  have hρ:0 ≤ Real.log (Fintype.card ρ) := Real.log_natCast_nonneg _
  have hκ:0 ≤ Real.log (Fintype.card κ) := Real.log_natCast_nonneg _
  have h1:log26 (moveCarrier s I E j n τ) (.inl b) ≤
      n*(smFunc I j+(Real.log (Fintype.card ρ)+Real.log (Fintype.card κ))) := by
    rcases b with _ | _
    · linarith [logBd179 hn h, mul_nonneg n.cast_nonneg hρ]
    · linarith [logBd189 hn h, mul_nonneg n.cast_nonneg hκ]
  have h2:(smFunc I j+(Real.log (Fintype.card ρ)+Real.log (Fintype.card κ)))*derivW j^2 ≤
      2*(Real.log (Fintype.card (MatAckD I))+Real.log (Fintype.card ρ)+Real.log (Fintype.card κ)) := by
    linarith [powLeLog6 I j, mul_le_mul_of_nonneg_left (powBd307 j) (add_nonneg hρ hκ)]
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg n.cast_nonneg (sq_nonneg (dimCond E)))
  rw [logCard14]
  linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (dimCond E*derivW j))]
omit [DecidableEq κ] in
/-- 用对数和控制ioiLog -/
private theorem ioiLeInlInr (hs:s.IsAdmissible (LocAux I E)) (hn:0 < n) (h:moveCarrier s I E j n τ ≠ 0) :
    ioiLog (moveCarrier s I E j n τ) (fun e:E => e*derivW j) ≤
      ∑ c, inlInr17 τ c*ioiUniv (s.x c) I j+dimCond E*Real.log (Fintype.card κ)*n :=
  mulLeLog4 (fun c => (hs.1 c).2.1) (valNonneg288 E) (fun _ => eBd2) hn h
omit [DecidableEq κ] in
/-- 选取K控制0 -/
private theorem logNe3 (hs:s.IsAdmissible (LocAux I E)): ∃ K:ℝ, 0 ≤ K ∧ ∀ (j n:ℕ) (L D f:ℝ) τ, 2 ≤ L → 0 < n →
    0 ≤ D → moveCarrier s I E j n τ ≠ 0 →
    n*L*(smFunc I j+Real.log (Fintype.card ρ)) + ∑ i, inlInr17 τ i*ioiUniv (s.x i) I j-D ≤ f →
    SecIsSec (moveCarrier s I E j n τ) (inlInr8 E j L) (f-1)
      (log26 (moveCarrier s I E j n τ) (.inl true)-K*(D+n)/L) := by
  set c := Real.log (Fintype.card κ)
  have hc:0 ≤ c := Real.log_natCast_nonneg _
  have hMc:0 ≤ dimCond E*c := mul_nonneg (valNonneg288 E) hc
  have hq := logCardNonneg (ρ := ρ) (κ := κ) (I := I) (E := E)
  refine ⟨4*(1+(dimCond E*c+c+logCard14 ρ κ I E)), by positivity, fun j n L D f τ hL hn hD h hf => ?_⟩
  have hn1:(1:ℝ) ≤ n := Nat.one_le_cast.2 hn
  have intermediateFieldAdjoin_53 := (sgEquivGt2 hs hn h).maxIdealId (D := D+dimCond E*c*n+1) hL (by positivity) (by positivity)
    (logBd413 hn h) (logLeCard hn h)
  rw [← inlInr4] at intermediateFieldAdjoin_53
  intro G hG A _ _ _ k
  have hout := mul_le_mul_of_nonneg_left (logBd189 hn h) (by linarith:0 ≤ L)
  refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (sub_le_sub_left ?_ _) (vleftNonneg k)) _)
    (intermediateFieldAdjoin_53 G (by linarith [ioiLeInlInr hs hn h]) A k)
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  linarith [mul_nonneg hD (add_nonneg (add_nonneg hMc hc) hq)]
end normLeEval
omit [DecidableEq κ] in
/-- 选取K控制G.val -/
theorem polyNe {s:FCS BinIdx ρ κ} (hs:s.IsAdmissible (LocAux I E)): ∃ K:ℝ, ∀ (G:Flat) (j n:ℕ) (L:ℝ) τ,
    Finset.card I ≤ j → 1 ≤ L → 0 < n → moveCarrier s I E j n τ ≠ 0 →
    G.val (labT (moveCarrier s I E j n τ) (inlInr8 E j L)) ≤
      n*L*(smFunc I j + ∑ r, Real.negMulLog (inlInr15 τ r/n)) +
        ∑ i, inlInr17 τ i*ioiUniv (s.x i) I j+K*n := by
  refine ⟨Real.log (Fintype.card κ)+dimCond E*Real.log (Fintype.card κ)+logCard14 ρ κ I E/4,
    fun G j n L τ _ hL hn h => ?_⟩
  rw [inlInr4]
  linarith [(sgEquivGt2 hs hn h).polyLeInl G hL, logBd413 hn h, ioiLeInlInr hs hn h,
    logLeCard hn h false, mul_le_mul_of_nonneg_left (logLeNegLog hn h) (zero_le_one.trans hL)]
open Classical in
/-- 用h+j控制对数和 -/
private theorem logLeAdd23 (C:LiouvilleCertificate) {E:Type} [Fintype E] [DecidableEq E] {X:Bool ⊕ E → Type}
    [∀ v, Fintype (X v)] {T:(∀ v, X v) → ℚ} (hT:Integral T) (h0:T ≠ 0) {y:Bool ⊕ E → EuPl} {j h:ℝ}
    (hj:0 ≤ j) (hy:0 < Flat.Vleft y) (intermediateFieldAdjoin_53:SecIsSec T y (C.F.val (labT T y)-1) (log26 T (.inl true)-j))
    (hh: ∀ a (W:Finset (∀ v, X v)), (∀ x ∈ W, x (.inl true) = a) → ∑ x ∈ W, |(T x:ℝ)| ≤ Real.exp h)
    (S:Finset ℕ) (hS: ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ*(C.F.val (labT T y)-sInfPoly C.F.toTensVal ℓ (Flat.Vleft y) T y) ≤ h+j :=
  logLeAdd5 C hT h0 y (.inl true) {a | ∃ x, T x ≠ 0 ∧ x (.inl true) = a} (fun x hx => by simpa using ⟨x, hx, rfl⟩)
    one_pos hj le_rfl hy intermediateFieldAdjoin_53 (fun a => hh a _ (by simp)) S hS
omit [DecidableEq κ] in
/-- 选取K控制对数和 -/
theorem inlInr2 (C:LiouvilleCertificate) {s:FCS BinIdx ρ κ} (hs:s.IsAdmissible (LocAux I E)) :
    ∃ K:ℝ, ∀ (j n:ℕ) (L D:ℝ) τ, #I ≤ j → 2 ≤ L → 0 < n → 0 ≤ D → moveCarrier s I E j n τ ≠ 0 →
      n*L*(smFunc I j+Real.log (Fintype.card ρ)) + ∑ i, inlInr17 τ i*ioiUniv (s.x i) I j-D ≤
        C.F.val (labT (moveCarrier s I E j n τ) (inlInr8 E j L)) →
      ∃ π:ρ → κ → ℕ, (∀ r i, s.v r i = 0 → π r i = 0) ∧ (∀ r, ∑ i, π r i = inlInr15 τ r) ∧
        (∀ i, ∑ r, π r i = inlInr17 τ i) ∧ ∀ S:Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime) →
        ∑ ℓ ∈ S, Real.log ℓ*(C.F.val (labT (moveCarrier s I E j n τ) (inlInr8 E j L)) -
          sInfPoly C.F.toTensVal ℓ (Flat.Vleft (inlInr8 E j L)) (moveCarrier s I E j n τ) (inlInr8 E j L)) ≤
        n*(∑ r, ∑ i, (π r i/n*Real.log |(s.v r i:ℝ)| + Real.negMulLog (π r i/n)) -
          ∑ r, Real.negMulLog (inlInr15 τ r/n))+K*Real.log (n+1)+K*(D+n)/L := by
  obtain ⟨K, hK, intermediateFieldAdjoin_53⟩ := logNe3 hs
  refine ⟨K+Fintype.card ρ*Fintype.card κ, fun j n L D τ _ hL hn hD h hf => ?_⟩
  obtain ⟨r, i, ho, mulLeAdd⟩ := inlLeExp2 hn h
  have hν (a:ρ): ∑ c, valLtOne7 r i a c = inlInr15 τ a := (sum81 r i a).trans (congrFun ho.row a)
  refine ⟨valLtOne7 r i, fun a c h0 => bNe.2 fun k ha hc => ho.ne k (by rw [ha, hc, h0]), hν,
    fun c => (sum82 r i c).trans (congrFun ho.scalarIm c), fun S hS => ?_⟩
  obtain ⟨-, ⟨c⟩, -⟩ := cProps9 hn h
  obtain ⟨_, hV⟩ := flatBd (hs.1 c).2.2.1
  have hL0Aux:0 < L := by linarith
  have hA := logLeAdd23 C intAux14 h (by positivity) (hL0Aux.trans_le (hV j L hL0Aux.le).1)
    (intermediateFieldAdjoin_53 j n L D _ τ hL hn hD h hf) mulLeAdd S hS
  have diffExp:0 ≤ K*Real.log (n+1) := mul_nonneg hK (Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)]))
  have hrestA:0 ≤ (Fintype.card ρ*Fintype.card κ:ℝ)*(D+n)/L := by positivity
  simp only [logNegLog2, hν] at hA
  rw [add_mul, add_mul, add_div]
  linarith
end APF.FlatR
end
end

/- P.M30288 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR
/-- 实现NeBot实例 -/
instance:filter2.NeBot := ⟨fun h => by
  have h0: ∀ᶠ _p in filter2, False := h ▸ eventually_bot
  obtain ⟨_, h1⟩ := (eventually_curry_iff.1 h0).exists
  exact h1.exists.elim fun _ h2 => h2⟩
/-- 取值为Ultrafilter.of filter2 -/
def ufA:Ultrafilter (ℕ × ℕ) := Ultrafilter.of filter2
/-- FlatUF含Φ及single14 -/
structure FlatUF (F:Flat) (I:Finset BinIdx) (E:Finset ℝ) where
  Φ:ℕ × ℕ → GNonnegNonneg (MoveCarrier E)
  single14: ∀ p, 0 < p.1 → (Φ p).G = Flat.Vleft (inlInr8 E p.2 p.1)
  eval6: ∀ p S, (Φ p).g S = F.g fun v:S => inlInr8 E p.2 p.1 v
  le: ∀ p {X:MoveCarrier E → Type} [∀ v, Fintype (X v)] (T:(∀ v, X v) → ℚ), Integral T → T ≠ 0 →
    (Φ p).val T ≤ F.val (labT T (inlInr8 E p.2 p.1))
  bdd: ∀ {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s:FCS BinIdx ρ κ), s.IsAdmissible (LocAux I E) →
    ∃ K:ℝ, ∀ᶠ p in filter2, |cardSup (Φ p) s I p.2 p.1| ≤ K
open Classical in
/-- 按条件分段定义q -/
def FlatUF.q {F:Flat} {I:Finset BinIdx} {E:Finset ℝ} (Φ:FlatUF F I E):ColFunct BinIdx := fun {ρ κ} s =>
  if h:Finite ρ ∧ Finite κ then
    haveI := @Fintype.ofFinite ρ h.1
    haveI := @Fintype.ofFinite κ h.2
    limUnder (ufA:Filter (ℕ × ℕ)) fun p => cardSup (Φ.Φ p) s I p.2 p.1
  else 0
/-- 由单调性证明tendstoGtUF -/
theorem FlatUF.tendstoGtUF {F:Flat} {I:Finset BinIdx} {E:Finset ℝ} (Φ:FlatUF F I E) {ρ κ:Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] {s:FCS BinIdx ρ κ} (hs:s.IsAdmissible (LocAux I E)) :
    Tendsto (fun p => cardSup (Φ.Φ p) s I p.2 p.1) ufA (𝓝 (Φ.q s)) := by
  obtain ⟨K, hK⟩ := Φ.bdd s hs
  have hmem: ∀ᶠ p in (ufA:Filter (ℕ × ℕ)), cardSup (Φ.Φ p) s I p.2 p.1 ∈ Set.Icc (-K) K :=
    (hK.mono fun _ h => abs_le.1 h).filter_mono (Ultrafilter.of_le _)
  obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (ufA.map _) (le_principal_iff.2 hmem)
  have hfin:Finite ρ ∧ Finite κ := ⟨inferInstance, inferInstance⟩
  rw [FlatUF.q, dite_eq_left hfin, Subsingleton.elim (@Fintype.ofFinite ρ hfin.1) ‹_›,
    Subsingleton.elim (@Fintype.ofFinite κ hfin.2) ‹_›]
  exact tendsto_nhds_limUnder ⟨a, ha⟩
section bGt
variable (I:Finset BinIdx) (E:Finset ℝ) (f:ColFunct BinIdx)
/-- 要求f s'≤f s -/
def MatAdm:Prop := ∀ {ρ κ ρ' κ':Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s:FCS BinIdx ρ κ) (s':FCS BinIdx ρ' κ') (p:Matrix ρ' ρ ℤ) (p':Matrix ρ ρ' ℤ)
  (q:Matrix κ κ' ℤ), s.IsAdmissible (LocAux I E) → s'.IsAdmissible (LocAux I E) → p*p' = 1 → p'*p = 1 → s'.v = p*s.v*q →
  (∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) → f s' ≤ f s
/-- 用f控制f (s.directSum s') -/
def MatAdm2:Prop := ∀ {ρ κ ρ' κ':Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s:FCS BinIdx ρ κ) (u:Matrix ρ κ' ℤ) (s':FCS BinIdx ρ' κ'), s.IsAdmissible (LocAux I E) →
  s'.IsAdmissible (LocAux I E) → (s.blockTriangular u s').IsAdmissible (LocAux I E) → f (s.directSum s') ≤ f (s.blockTriangular u s')
/-- 要求f (s.scaleColumn i ℓ 1)=f s -/
def AdmLocal5 (ℓ:ℕ):Prop := ∀ {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
  (s:FCS BinIdx ρ κ) (i:κ), s.IsAdmissible (LocAux I E) → (s.scaleColumn i ℓ 1).IsAdmissible (LocAux I E) → f (s.scaleColumn i ℓ 1) = f s
/-- 核对f与f (s.directSum s')相等 -/
def EquivPerm6:Prop := ∀ {ρ κ ρ' κ':Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s:FCS BinIdx ρ κ) (s':FCS BinIdx ρ' κ') (g:Equiv.Perm (SampSpace BinIdx)), s.IsAdmissible (LocAux I E) →
  s'.IsAdmissible (LocAux I E) → Renaming g I → f ((s.mapLabels (PathP.move g)).directSum s') = f (s.directSum s')
/-- 核对f与f (s.directSum s')相等 -/
def AdmLocal8:Prop := ∀ {ρ κ ρ' κ':Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s:FCS BinIdx ρ κ) (s':FCS BinIdx ρ' κ') (I₁ I₂:Finset BinIdx) (x':PathP BinIdx),
  s.IsAdmissible (LocAux I E) → s'.IsAdmissible (LocAux I E) → s.IsSuppOn I₁ → LocAux I E x' → x'.IsFilOn I₂ → Disjoint I₁ I₂ →
  I₁ ⊆ I → I₂ ⊆ I → f ((s.mapLabels fun x => x.add x').directSum s') = f (s.directSum s')
/-- 将f化为和 -/
def AdmLocal7:Prop := ∀ {ρ κ ρ' κ':Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s:FCS BinIdx ρ κ) (s':FCS BinIdx ρ' κ') (c:ℝ), s.IsAdmissible (LocAux I E) → s'.IsAdmissible (LocAux I E) →
  f ((s.withShifts fun i => s.β i+c).directSum s') = f (s.directSum s')+Fintype.card ρ*c
/-- 要求f (s.directSum s')≤f s+f s' -/
def AdmLocal3:Prop := ∀ {ρ κ ρ' κ':Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s:FCS BinIdx ρ κ) (s':FCS BinIdx ρ' κ'), s.IsAdmissible (LocAux I E) → s'.IsAdmissible (LocAux I E) →
  f (s.directSum s') ≤ f s+f s'
/-- 要求f (s.directSum s)=2*f s -/
def AdmLocal4:Prop := ∀ {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s:FCS BinIdx ρ κ),
  s.IsAdmissible (LocAux I E) → f (s.directSum s) = 2*f s
/-- 要求f (s.directSum s')=f s+f s' -/
def AdmLocal:Prop := ∀ {ρ κ ρ' κ':Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s:FCS BinIdx ρ κ) (s':FCS BinIdx ρ' κ'), s.IsAdmissible (LocAux I E) → s'.IsAdmissible (LocAux I E) →
  f (s.directSum s') = f s+f s'
/-- 要求f (FCS.idSys x β)=∑j,β j -/
def LocalVec:Prop := ∀ {ρ:Type} [Fintype ρ] [DecidableEq ρ] (x:ρ → PathP BinIdx) (β:ρ → ℝ),
  (∀ j, LocAux I E (x j)) → f (FCS.idSys x β) = ∑ j, β j
/-- 要求f s≤J s -/
def AdmLocal6 (J:ColFunct BinIdx):Prop := ∀ {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s:FCS BinIdx ρ κ),
  s.IsAdmissible (LocAux I E) → f s ≤ J s
/-- 要求存在sh满足有界条件 -/
def AdmLocal2 (J:ColFunct BinIdx) (P:Finset ℕ) (Δ:ℕ → ColFunct BinIdx):Prop :=
  ∀ {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s:FCS BinIdx ρ κ), s.IsAdmissible (LocAux I E) →
    ∀ ε > 0, ∃ sh w, IsShiftSubgradient J s sh ∧ IsRowAllocation s.v sh w ∧
      ∑ ℓ ∈ P, Real.log ℓ*(J s-Δ ℓ s) ≤ logEntropy s.v w+ε
/-- 要求MonoUF含mono及triA -/
structure MonoUF (J:ColFunct BinIdx) (ℓ:ℕ):Prop where
  mono:MatAdm I E f
  triA:MatAdm2 I E f
  prime:AdmLocal5 I E f ℓ
  move:EquivPerm6 I E f
  context:AdmLocal8 I E f
  raise:AdmLocal7 I E f
  le:AdmLocal6 I E f J
end bGt
end APF.FlatR
end
end

/- P.M79016 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.ArbitraryCat
variable {ρ κ ρ' κ':Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E:Finset ℝ} {I:Finset BinIdx} {j:ℕ}
omit [Fintype ρ] [Fintype κ] in
/-- 改写证函数为单射 -/
theorem injGtInlLab (s:FCS BinIdx ρ κ) (I:Finset BinIdx) (E:Finset ℝ) (j:ℕ) :
    Function.Injective fun u:ρ × κ × DyadSample I j => inlLab s I E j u.1 u.2.1 u.2.2 := by
  rintro ⟨r, i, ω⟩ ⟨r', i', ω'⟩ h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrFun h (.inl false))
  obtain ⟨h3, -⟩ := Prod.ext_iff.1 (congrFun h (.inl true))
  rw [show i = i' from Sum.inl.inj h1, show ω = ω' from DyadSample.injProps h2, show r = r' from Sum.inr.inj h3]
/-- 由U和X构造cInlLab -/
def cInlLab (s:FCS BinIdx ρ κ) (I:Finset BinIdx) (E:Finset ℝ) (j:ℕ):InjCat (MoveCarrier E) where
  U := ρ × κ × DyadSample I j
  X := MoveCarrier2 ρ κ I j
  c u := s.v u.1 u.2.1
  l u := inlLab s I E j u.1 u.2.1 u.2.2
  inj := injGtInlLab s I E j
/-- 逐项，把val化为φ.sSup2 -/
theorem inlEqSup (φ:GNonnegNonneg (MoveCarrier E)) (s:FCS BinIdx ρ κ) :
    (cInlLab s I E j).val φ (.inl false) (inl12 s I E j (.inl false)) = φ.sSup2 (limNe s I E j) (inl12 s I E j) := by
  have h1:(cInlLab s I E j).evalEqSum = limNe s I E j := funext fun z => by
    refine (Fintype.sum_prod_type _).trans (sum_congr rfl fun r _ => (Fintype.sum_prod_type _).trans ?_)
    exact sum_congr rfl fun i _ => sum_congr rfl fun ω _ => hqEq Iff.rfl
  refine congrArg₂ φ.sSup2 h1 (funext₂ fun p a => ?_)
  rcases p with (_ | _) | _ <;> simp [inl12]
/-- 以φ为首项构造inl31 -/
def inl31 (φ:GNonnegNonneg (MoveCarrier E)) (v:Matrix ρ κ ℤ) (s':FCS BinIdx ρ' κ') (I:Finset BinIdx) (j:ℕ)
    (h:(∃ r i, v r i ≠ 0) ∨ ∃ u, (cInlLab s' I E j).c u ≠ 0):RealDep ρ κ E :=
  ⟨φ, v, cInlLab s' I E j, inl12 s' I E j (.inl false), h⟩
/-- 反证，将φ.sSup2化为差 -/
theorem sSupEqInl (φ:GNonnegNonneg (MoveCarrier E)) (s:FCS BinIdx ρ κ) (s':FCS BinIdx ρ' κ') (hj: #I ≤ j)
    (h:(∃ r i, s.v r i ≠ 0) ∨ ∃ u, (cInlLab s' I E j).c u ≠ 0) :
    φ.sSup2 (limNe (s.directSum s') I E j) (inl12 (s.directSum s') I E j) =
      (inl31 φ s.v s' I j h).matDep2 (cProps5 s.x I E j) fun i => s.β i-ioiUniv (s.x i) I j := by
  have := DyadSample.nonempPushforward hj
  rw [← inlEqSup]
  refine (InjCat.injectiveInjEq (N := cInlLab (s.directSum s') I E j) (N' := (inl31 φ s.v s' I j h).inlGt (cProps5 s.x I E j))
    φ _ (Sum.elim (fun u => (.inl u.1, .inl u.2.1, u.2.2)) fun u => (.inr u.1, .inr u.2.1, u.2.2))
    ?_ ?_ ?_ (RealDep.inlGtNeZero2 ..) ?_).symm
  · rintro ⟨r | r, i | i, ω⟩ hu
    · exact absurd ⟨.inl (r, i, ω), rfl⟩ hu
    · exact Int.cast_zero
    · exact Int.cast_zero
    · exact absurd ⟨.inr (r, i, ω), rfl⟩ hu
  · rintro (_ | _) <;> rfl
  · rintro (⟨r, i, ω⟩ | ⟨r, i, ω⟩) (⟨r', i', ω'⟩ | ⟨r', i', ω'⟩) p
    · refine Prod.ext_iff.trans (Iff.trans ?_ (RealDep.encodeIffComapNe ..).symm)
      rcases p with (_ | _) | a
      · exact and_congr (by simp [cInlLab, inlLab, comapNe]) DyadSample.injProps.eq_iff
      · exact and_congr (by simp [cInlLab, inlLab, comapNe]) DyadSample.injProps.eq_iff
      · refine (and_congr_right fun hi => ?_).trans (and_congr_left' (by simp [cInlLab, inlLab, comapNe]))
        obtain rfl:i = i' := Sum.inl.inj (Sum.inl.inj hi)
        rfl
    · refine ⟨fun hp => ?_, fun hp => by cases hp⟩
      rcases p with (_ | _) | a <;> cases congrArg Prod.fst hp
    · refine ⟨fun hp => ?_, fun hp => by cases hp⟩
      rcases p with (_ | _) | a <;> cases congrArg Prod.fst hp
    · refine Iff.trans ?_ Sum.inr_injective.eq_iff.symm
      rcases p with (_ | _) | a <;> simp [inl31, cInlLab, inlLab, FCS.directSum, FCS.blockTriangular]
  · rintro (_ | _) <;> rfl
/-- 清分母证极限为零 -/
theorem tendstoGtLam7 (K K':ℝ) :
    Tendsto (fun p:ℕ × ℕ => (p.1:ℝ)*(2/2^p.2)+K*(derivW p.2*(p.2+1))+K'/p.1) filter2 (𝓝 0) := by
  have h1:Tendsto (fun j:ℕ => (2/2^j:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have h2:Tendsto (fun j:ℕ => derivW j*(j+1)) atTop (𝓝 0) := by
    have h3:Tendsto (fun j:ℕ => ((j+1:ℕ):ℝ)^2/2^(j+1)*4) atTop (𝓝 (0*4)) :=
      ((tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two).comp (tendsto_add_atTop_nat 1)).mul_const 4
    have h4 := h3.sqrt
    rw [zero_mul, Real.sqrt_zero] at h4
    refine h4.congr fun j => ?_
    rw [derivW, ← Real.sqrt_sq (by positivity:(0:ℝ) ≤ j+1), ← Real.sqrt_mul (by positivity)]
    congr 1
    push_cast
    field_simp
    ring
  refine Metric.tendsto_nhds.2 fun ε hε => eventually_curry_iff.2 ?_
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_const_div_atTop_nhds_zero_nat K') (ε/2) (half_pos hε)] with L hL
  have h5 := (h1.const_mul (L:ℝ)).add (h2.const_mul K)
  rw [mul_zero, mul_zero, add_zero] at h5
  refine ((Metric.tendsto_nhds.1 h5 (ε/2) (half_pos hε)).mono fun j hj => ?_).filter_mono
    (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
  rw [dist_zero_right] at hL hj ⊢
  exact (norm_add_le _ _).trans_lt (by linarith)
/-- 最终有0<p.1∧j₀≤p.2 -/
theorem valPos37 (j₀:ℕ): ∀ᶠ p in filter2, 0 < p.1 ∧ j₀ ≤ p.2 := by
  refine eventually_curry_iff.2 ((eventually_gt_atTop 0).mono fun L hL => ?_)
  exact ((eventually_ge_atTop j₀).mono fun j hj => ⟨hL, hj⟩).filter_mono
    (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
end APF.FlatR.ArbitraryCat
end
end

/- P.M67777 -/
section
noncomputable section
namespace APF.FlatR.AddBelow
variable {ρ κ ρ' κ' mat984 real77:Type} {I:Finset BinIdx} {E:Finset ℝ}
/-- 推出(s.directSum s').IsAdmissible Q -/
theorem adm3 [DecidableEq ρ] [DecidableEq ρ'] {Q:PathP BinIdx → Prop} {s:FCS BinIdx ρ κ} {s':FCS BinIdx ρ' κ'}
    (hs:s.IsAdmissible Q) (hs':s'.IsAdmissible Q):(s.directSum s').IsAdmissible Q := by
  refine ⟨fun i => by cases i; exacts [hs.1 _, hs'.1 _], fun j => ?_⟩
  rcases j with j | j
  · obtain ⟨i, hi⟩ := hs.2 j
    exact ⟨.inl i, fun j' => by cases j' <;> simp [FCS.directSum, FCS.blockTriangular, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 j
    exact ⟨.inr i, fun j' => by cases j' <;> simp [FCS.directSum, FCS.blockTriangular, hi]⟩
/-- 推出(FCS.idSys x β).IsAdmissible Q -/
theorem admA [DecidableEq ρ] {Q:PathP BinIdx → Prop} {x:ρ → PathP BinIdx} (hx: ∀ j, Q (x j)) (β:ρ → ℝ) :
    (FCS.idSys x β).IsAdmissible Q := ⟨hx, fun j => ⟨j, fun _ => Matrix.one_apply⟩⟩
/-- 要求组合v与x等条件 -/
structure StepSubmSysCond (s:FCS BinIdx ρ κ) (s':FCS BinIdx ρ' κ') (e:ρ → ρ') (g:κ → κ'):Prop where
  v: ∀ j i, s.v j i = s'.v (e j) (g i)
  x: ∀ i, s.x i = s'.x (g i)
  β: ∀ i, s.β i = s'.β (g i)
/-- 取直和保持StepSubmSysCond -/
theorem StepSubmSysCond.mprA {ρ₁ κ₁ mat992 key6:Type} {s:FCS BinIdx ρ κ} {s':FCS BinIdx ρ' κ'} {t:FCS BinIdx ρ₁ κ₁}
    {t':FCS BinIdx mat992 key6} {e:ρ → ρ'} {g:κ → κ'} {e₁:ρ₁ → mat992} {g₁:κ₁ → key6} (h:StepSubmSysCond s s' e g)
    (h₁:StepSubmSysCond t t' e₁ g₁):StepSubmSysCond (s.directSum t) (s'.directSum t') (Sum.map e e₁) (Sum.map g g₁) where
  v j i := by cases j <;> cases i; exacts [h.v _ _, rfl, rfl, h₁.v _ _]
  x i := by cases i; exacts [h.x _, h₁.x _]
  β i := by cases i; exacts [h.β _, h₁.β _]
/-- 按定义得StepSubmSysCond s s id id -/
theorem StepSubmSysCond.reflA (s:FCS BinIdx ρ κ):StepSubmSysCond s s id id := ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
/-- 反证得f s≤f s' -/
theorem StepSubmSysCond.le [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
    {f:ColFunct BinIdx} (hf:MatAdm I E f) {s:FCS BinIdx ρ κ} {s':FCS BinIdx ρ' κ'} (hs:s.IsAdmissible (LocAux I E))
    (hs':s'.IsAdmissible (LocAux I E)) {e:ρ ≃ ρ'} {g:κ → κ'} (h:StepSubmSysCond s s' e g):f s ≤ f s' := by
  classical
  refine hf s' s ((1:Matrix ρ' ρ' ℤ).submatrix e (Equiv.refl _)) ((1:Matrix ρ' ρ' ℤ).submatrix (Equiv.refl _) e)
    ((1:Matrix κ' κ' ℤ).submatrix (Equiv.refl _) g) hs' hs ?_ ?_ ?_ fun i i' hi => ?_
  · rw [Matrix.submatrix_mul_equiv, Matrix.one_mul, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, Matrix.one_mul, Matrix.submatrix_one_equiv]
  · rw [Matrix.one_submatrix_mul, Matrix.mul_submatrix_one]
    ext j i
    exact h.v j i
  · obtain rfl:i = g i' := by
      by_contra hNeA
      exact hi (Matrix.one_apply_ne hNeA)
    exact ⟨(h.x i').symm, (h.β i').le⟩
/-- 要求在超滤极限中要求存在e -/
def depSR (s:FCS BinIdx ρ κ) (s':FCS BinIdx ρ' κ'):Prop := ∃ (e:ρ ≃ ρ') (g:κ ≃ κ'), StepSubmSysCond s s' e g
/-- 超滤极限中有depSR s s -/
theorem depSR.reflA (s:FCS BinIdx ρ κ):depSR s s := ⟨.refl _, .refl _, StepSubmSysCond.reflA s⟩
/-- 化简得depSR s' s -/
theorem depSR.symm {s:FCS BinIdx ρ κ} {s':FCS BinIdx ρ' κ'} (h:depSR s s'):depSR s' s := by
  obtain ⟨e, g, h⟩ := h
  exact ⟨e.symm, g.symm, fun j i => by simp [h.v], fun i => by simp [h.x], fun i => by simp [h.β]⟩
/-- 超滤极限中有depSR s s'' -/
theorem depSR.trans {s:FCS BinIdx ρ κ} {s':FCS BinIdx ρ' κ'} {s'':FCS BinIdx mat984 real77} (h:depSR s s') (h':depSR s' s'') :
    depSR s s'' := by
  obtain ⟨e, g, h⟩ := h
  obtain ⟨e', g', h'⟩ := h'
  exact ⟨e.trans e', g.trans g', fun j i => (h.v j i).trans (h'.v _ _), fun i => (h.x i).trans (h'.x _),
    fun i => (h.β i).trans (h'.β _)⟩
/-- 取直和保持depSR -/
theorem depSR.mprA {ρ₁ κ₁ mat992 key6:Type} {s:FCS BinIdx ρ κ} {s':FCS BinIdx ρ' κ'} {t:FCS BinIdx ρ₁ κ₁}
    {t':FCS BinIdx mat992 key6} (h:depSR s s') (h₁:depSR t t'):depSR (s.directSum t) (s'.directSum t') := by
  obtain ⟨e, g, h⟩ := h
  obtain ⟨e₁, g₁, h₁⟩ := h₁
  exact ⟨e.sumCongr e₁, g.sumCongr g₁, h.mprA h₁⟩
/-- 构造depSR所需见证 -/
theorem ssrDep25 (s:FCS BinIdx ρ κ) (s':FCS BinIdx ρ' κ'):depSR (s.directSum s') (s'.directSum s) :=
  ⟨.sumComm _ _, .sumComm _ _, by rintro (j | j) (i | i) <;> rfl, by rintro (i | i) <;> rfl,
    by rintro (i | i) <;> rfl⟩
/-- 构造depSR所需见证 -/
theorem ssrDepS (s:FCS BinIdx ρ κ) (s':FCS BinIdx ρ' κ') (s'':FCS BinIdx mat984 real77) :
    depSR ((s.directSum s').directSum s'') (s.directSum (s'.directSum s'')) :=
  ⟨.sumAssoc _ _ _, .sumAssoc _ _ _, by rintro ((j | j) | j) ((i | i) | i) <;> rfl,
    by rintro ((i | i) | i) <;> rfl, by rintro ((i | i) | i) <;> rfl⟩
/-- 由FCS.idSys构造aevalEqZero_2 -/
def aevalEqZero_2:FCS BinIdx Empty Empty := FCS.idSys Empty.elim Empty.elim
/-- 核验超滤极限中的IsAdmissible -/
theorem adm7 {Q:PathP BinIdx → Prop}:aevalEqZero_2.IsAdmissible Q := admA (fun j => j.elim) _
/-- 构造depSR所需见证 -/
theorem ssrDep24 (s:FCS BinIdx ρ κ):depSR (aevalEqZero_2.directSum s) s :=
  ⟨.emptySum _ _, .emptySum _ _, by rintro (⟨⟨⟩⟩ | j) (⟨⟨⟩⟩ | i); rfl, by rintro (⟨⟨⟩⟩ | i); rfl,
    by rintro (⟨⟨⟩⟩ | i); rfl⟩
/-- 双向比较得f s=f s' -/
theorem depSR.eq [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
    {f:ColFunct BinIdx} (hf:MatAdm I E f) {s:FCS BinIdx ρ κ} {s':FCS BinIdx ρ' κ'} (hs:s.IsAdmissible (LocAux I E))
    (hs':s'.IsAdmissible (LocAux I E)) (h:depSR s s'):f s = f s' := by
  obtain ⟨_, _, h₁⟩ := h.symm
  obtain ⟨_, _, h₂⟩ := h
  exact le_antisymm (h₂.le hf hs hs') (h₁.le hf hs' hs)
variable (I E) in
/-- MatS含sA4及sA3 -/
structure MatS:Type 1 where
  {ρ:Type}
  {κ:Type}
  [sA4:Fintype ρ]
  [sA3:DecidableEq ρ]
  [sA2:Fintype κ]
  {s:FCS BinIdx ρ κ}
  valid:s.IsAdmissible (LocAux I E)
/-- 定义gi906x108x0 -/
instance gi906x108x0:projectionType102 @MatS.sA4 := @MatS.sA4
/-- 定义gi906x108x1 -/
instance gi906x108x1:projectionType102 @MatS.sA3 := @MatS.sA3
/-- 定义gi906x108x2 -/
instance gi906x108x2:projectionType102 @MatS.sA2 := @MatS.sA2
/-- 为MatS I E给出Setoid -/
instance:Setoid (MatS I E) := ⟨fun a b => depSR a.s b.s, fun a => depSR.reflA a.s, depSR.symm, depSR.trans⟩
variable (I E) in
/-- 由Quotient构造MvPSr -/
def MvPSr:Type 1 := Quotient (inferInstance:Setoid (MatS I E))
/-- 由Quotient.mk构造idlInc -/
def idlInc [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s:FCS BinIdx ρ κ} (hs:s.IsAdmissible (LocAux I E)):MvPSr I E :=
  Quotient.mk _ ⟨hs⟩
/-- 超滤极限中有p a -/
theorem MvPSr.adjTop {p:MvPSr I E → Prop} (a:MvPSr I E) (h: ∀ {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    {s:FCS BinIdx ρ κ} (hs:s.IsAdmissible (LocAux I E)), p (idlInc hs)):p a :=
  Quotient.inductionOn a fun a => h a.valid
/-- 赋予MvPSr I E加法 -/
instance:Add (MvPSr I E) :=
  ⟨Quotient.map₂ (fun a b => ⟨adm3 a.valid b.valid⟩) fun _ _ h _ _ h' => depSR.mprA h h'⟩
/-- 赋予MvPSr I E零元 -/
instance:Zero (MvPSr I E) := ⟨idlInc adm7⟩
/-- 按定义，将和写作idlInc值 -/
theorem idealInc5 [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s:FCS BinIdx ρ κ}
    {s':FCS BinIdx ρ' κ'} (hs:s.IsAdmissible (LocAux I E)) (hs':s'.IsAdmissible (LocAux I E)) :
    idlInc hs+idlInc hs' = idlInc (adm3 hs hs') := rfl
/-- 超滤极限中有a+b+c=a+(b+c) -/
theorem MvPSr.add183 (a b c:MvPSr I E):a+b+c = a+(b+c) :=
  Quotient.inductionOn₃ a b c fun _ _ _ => Quotient.sound (ssrDepS _ _ _)
/-- 超滤极限中有a+b=b+a -/
theorem MvPSr.add185 (a b:MvPSr I E):a+b = b+a :=
  Quotient.inductionOn₂ a b fun _ _ => Quotient.sound (ssrDep25 _ _)
/-- 超滤极限中有0+a=a -/
theorem MvPSr.addEqA2 (a:MvPSr I E):0+a = a := Quotient.inductionOn a fun _ => Quotient.sound (ssrDep24 _)
/-- 为MvPSr I E给出AddCommMonoid -/
instance:AddCommMonoid (MvPSr I E) :=
  { add_assoc := MvPSr.add183, add_comm := MvPSr.add185,
    zero_add := MvPSr.addEqA2, add_zero := fun a => (MvPSr.add185 a 0).trans (MvPSr.addEqA2 a),
    nsmul := nsmulRec }
/-- 取值为f (Quotient.out a).s -/
def quotientOutA (f:ColFunct BinIdx) (a:MvPSr I E):ℝ := f (Quotient.out a).s
/-- 推出quotientOutA f (idlInc hs)=f s -/
theorem quotientOutE [Fintype ρ] [DecidableEq ρ] [Fintype κ] {f:ColFunct BinIdx} (hf:MatAdm I E f) {s:FCS BinIdx ρ κ}
    (hs:s.IsAdmissible (LocAux I E)):quotientOutA f (idlInc hs) = f s :=
  depSR.eq hf (Quotient.out (idlInc hs)).valid hs (Quotient.mk_out (⟨hs⟩:MatS I E))
/-- 通过Δ构造mat282 -/
def mat282 (Δ:MvPSr I E → ℝ):ColFunct BinIdx := fun {ρ κ} s =>
  Δ (@Classical.epsilon _ ⟨0⟩ fun a => ∃ (_:Fintype ρ) (_:DecidableEq ρ) (_:Fintype κ)
    (hs:s.IsAdmissible (LocAux I E)), a = idlInc hs)
/-- 推出mat282 Δ s=Δ (idlInc hs) -/
theorem matEqInc [Fintype ρ] [DecidableEq ρ] [Fintype κ] (Δ:MvPSr I E → ℝ) {s:FCS BinIdx ρ κ}
    (hs:s.IsAdmissible (LocAux I E)):mat282 Δ s = Δ (idlInc hs) := by
  obtain ⟨_, _, _, hs', h⟩ := Classical.epsilon_spec (p := fun a => ∃ (_:Fintype ρ) (_:DecidableEq ρ)
    (_:Fintype κ) (hs:s.IsAdmissible (LocAux I E)), a = idlInc hs) ⟨idlInc hs, _, _, _, hs, rfl⟩
  exact congrArg Δ (h.trans (Quotient.sound (depSR.reflA s)))
end APF.FlatR.AddBelow
end
end

/- P.M76109 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.DensLeOneAbsLeMaxAbsAbs
open AddBelow
variable {ι ρ κ ρ' κ':Type} {U:Ultrafilter ι} {I:ι → Finset BinIdx} {E:ι → Finset ℝ}
variable (U I E) in
/-- 要求NamesValid含names及levels -/
structure NamesValid:Prop where
  names: ∀ I₀, ∀ᶠ a in (U:Filter ι), I₀ ⊆ I a
  levels: ∀ E₀:Finset ℝ, (∀ e ∈ E₀, 0 < e) → ∀ᶠ a in (U:Filter ι), E₀ ⊆ E a
  pos: ∀ a, ∀ e ∈ E a, 0 < e
namespace NamesValid
variable (ex:NamesValid U I E)
include ex
/-- 由单调性证明filterLoc -/
theorem filterLoc {x:PathP BinIdx} (hx:x.IsNonnegativeFil): ∀ᶠ a in (U:Filter ι), LocAux (I a) (E a) x := by
  obtain ⟨I₀, hI⟩ := hx.1
  obtain ⟨E₀, hE⟩ := exElimInrMat hx.1
  filter_upwards [ex.names I₀, ex.levels E₀ hE.1] with a h₁ h₂
  exact ⟨hx, ElimH.monoFin hI h₁, hE.mono h₂ (ex.pos a)⟩
/-- 由单调性证明valid -/
theorem valid [DecidableEq ρ] [Finite κ] {s:FCS BinIdx ρ κ} (hs:s.IsAdmissible PathP.IsNonnegativeFil) :
    ∀ᶠ a in (U:Filter ι), s.IsAdmissible (LocAux (I a) (E a)) :=
  (eventually_all.2 fun i => ex.filterLoc (hs.1 i)).mono fun _ h => ⟨h, hs.2⟩
/-- 最终有Renaming g (I a) -/
theorem rename {g:Equiv.Perm (SampSpace BinIdx)} (hg:IsRenaming g): ∀ᶠ a in (U:Filter ι), Renaming g (I a) :=
  hg.elim fun I₀ h => (ex.names I₀).mono fun _ => ElimH.renamingA h
end NamesValid
/-- 验证超滤极限的MonoUF -/
def MetDep (I:Finset BinIdx) (E:Finset ℝ) (f J:ColFunct BinIdx) (ℓ:ℕ):Prop :=
  MonoUF I E f J ℓ ∧ AdmLocal I E f ∧ LocalVec I E f
variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {J:ColFunct BinIdx} {ℓ:ℕ}
namespace MetDep
variable {I:Finset BinIdx} {E:Finset ℝ} {f:ColFunct BinIdx} (h:MetDep I E f J ℓ) {s:FCS BinIdx ρ κ}
  (hs:s.IsAdmissible (LocAux I E))
include h hs
/-- 由单调性得∑j,s.β (c j)≤f s -/
theorem infLeHt {c:ρ → κ} (hc: ∀ j j', s.v j' (c j) = if j' = j then 1 else 0): ∑ j, s.β (c j) ≤ f s := by
  have filter3:StepSubmSysCond (FCS.idSys (fun j => s.x (c j)) fun j => s.β (c j)) s (Equiv.refl ρ) c :=
    ⟨fun j i => (Matrix.one_apply (α := ℤ)).trans (hc i j).symm, fun _ => rfl, fun _ => rfl⟩
  exact (h.2.2 _ _ fun j => hs.1 (c j)).ge.trans (filter3.le h.1.mono (admA (fun _ => hs.1 _) _) hs)
/-- 线性组合得f t=f s+c -/
theorem equivEqZero {t:FCS BinIdx ρ' κ'} (ht:t.IsAdmissible (LocAux I E)) {c:ℝ} (e:f (t.directSum s) = f (s.directSum s)+c) :
    f t = f s+c := by
  have e₁:f (t.directSum s) = f t+f s := h.2.1 t s ht hs
  have e₂:f (s.directSum s) = f s+f s := h.2.1 s s hs hs
  linarith
end MetDep
/-- 由ultralimit构造mat519 -/
def mat519 (U:Ultrafilter ι) (f:ι → ColFunct BinIdx):ColFunct BinIdx := fun s => ultralimit U fun a => f a s
variable {f:ι → ColFunct BinIdx} (h: ∀ᶠ a in (U:Filter ι), MetDep (I a) (E a) (f a) J ℓ)
include h
/-- 构造tendstoGtMat23的见证 -/
theorem tendstoGtMat23 {s:FCS BinIdx ρ κ} (hs: ∀ᶠ a in (U:Filter ι), s.IsAdmissible (LocAux (I a) (E a))) :
    Tendsto (fun a => f a s) U (𝓝 (mat519 U f s)) := by
  obtain ⟨_, h₀⟩ := hs.exists
  choose c hc using h₀.2
  refine tendstoTendstoGt U (C := max |∑ j, s.β (c j)| |J s|) ?_
  filter_upwards [h, hs] with a ha hvAux
  exact abs_le_max_abs_abs (ha.infLeHt hvAux hc) (ha.1.le s hvAux)
omit [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] in
/-- 推出mat519 U f t=mat519 U f s+c -/
theorem mat649 {s:FCS BinIdx ρ κ} {t:FCS BinIdx ρ' κ'} (hs: ∀ᶠ a in (U:Filter ι), s.IsAdmissible (LocAux (I a) (E a)))
    {c:ℝ} (e: ∀ᶠ a in (U:Filter ι), f a t = f a s+c):mat519 U f t = mat519 U f s+c :=
  subEqZeroAbsNonposIffGt (((tendstoGtMat23 h hs).add_const c).congr' (e.mono fun _ => Eq.symm))
/-- 比较mat519在s和t处 -/
theorem matBd130 {s:FCS BinIdx ρ κ} {t:FCS BinIdx ρ' κ'} (hs: ∀ᶠ a in (U:Filter ι), s.IsAdmissible (LocAux (I a) (E a)))
    (ht: ∀ᶠ a in (U:Filter ι), t.IsAdmissible (LocAux (I a) (E a))) (e: ∀ᶠ a in (U:Filter ι), f a s ≤ f a t) :
    mat519 U f s ≤ mat519 U f t :=
  le_of_tendsto_of_tendsto (tendstoGtMat23 h hs) (tendstoGtMat23 h ht) e
variable (ex:NamesValid U I E)
include ex
/-- 用mono推出ColumnAxioms -/
theorem mat634:ColumnAxioms PathP.IsNonnegativeFil (mat519 U f) where
  add s s' hs hs' := by
    refine subEqZeroAbsNonposIffGt (((tendstoGtMat23 h (ex.valid hs)).add (tendstoGtMat23 h (ex.valid hs'))).congr' ?_)
    filter_upwards [h, ex.valid hs, ex.valid hs'] with a ha hvAux hv'
    exact (ha.2.1 s s' hvAux hv').symm
  diag x β hx := by
    refine subEqZeroAbsNonposIffGt (tendsto_const_nhds.congr' ?_)
    filter_upwards [h, ex.valid (admA hx β)] with a ha hvAux
    exact (ha.2.2 x β hvAux.1).symm
  mono s s' p p' q hs hs' e e' hvAux hq := by
    refine matBd130 h (ex.valid hs') (ex.valid hs) ?_
    filter_upwards [h, ex.valid hs, ex.valid hs'] with a ha h₁ h₂
    exact ha.1.mono s s' p p' q h₁ h₂ e e' hvAux hq
  triangular s u s' hs hs' hu := by
    refine matBd130 h (ex.valid (adm3 hs hs')) (ex.valid hu) ?_
    filter_upwards [h, ex.valid hs, ex.valid hs', ex.valid hu] with a ha h₁ h₂ h₃
    exact ha.1.triA s u s' h₁ h₂ h₃
  move s g hs hg := by
    refine (mat649 h (ex.valid hs) ?_).trans (add_zero _)
    filter_upwards [h, ex.valid hs, ex.rename hg] with a ha hvAux suppAlg
    exact ha.equivEqZero (t := s.mapLabels (PathP.move g)) hvAux ⟨fun i => locMove (hvAux.1 i) suppAlg, hvAux.2⟩
      ((ha.1.move s s g hvAux hvAux suppAlg).trans (add_zero _).symm)
  context s I₁ I₂ x' hs on hx' hcovA hd := by
    refine (mat649 h (ex.valid hs) ?_).trans (add_zero _)
    filter_upwards [h, ex.valid hs, ex.filterLoc hx', ex.names I₁, ex.names I₂] with a ha hvAux loc h₁ h₂
    exact ha.equivEqZero (t := s.mapLabels fun x => x.add x') hvAux ⟨fun i => localA (hvAux.1 i) loc, hvAux.2⟩
      ((ha.1.context s s I₁ I₂ x' hvAux hvAux on loc hcovA hd h₁ h₂).trans (add_zero _).symm)
  raise s c hs := by
    refine mat649 h (ex.valid hs) ?_
    filter_upwards [h, ex.valid hs] with a ha hvAux
    exact ha.equivEqZero (t := s.withShifts fun i => s.β i+c) hvAux hvAux (ha.1.raise s s c hvAux hvAux)
/-- 核对scaleColumn对mat519的影响 -/
theorem mat1111 [DecidableEq κ] {s:FCS BinIdx ρ κ} {i:κ} (hs:s.IsAdmissible PathP.IsNonnegativeFil)
    (hi:(s.scaleColumn i ℓ 1).IsAdmissible PathP.IsNonnegativeFil):mat519 U f (s.scaleColumn i ℓ 1) = mat519 U f s := by
  refine (mat649 h (ex.valid hs) ?_).trans (add_zero _)
  filter_upwards [h, ex.valid hs, ex.valid hi] with a ha h₁ h₂
  exact (ha.1.prime s i h₁ h₂).trans (add_zero _).symm
/-- 推出mat519 U f s≤J s -/
theorem matBd269 {s:FCS BinIdx ρ κ} (hs:s.IsAdmissible PathP.IsNonnegativeFil):mat519 U f s ≤ J s := by
  refine le_of_tendsto (tendstoGtMat23 h (ex.valid hs)) ?_
  filter_upwards [h, ex.valid hs] with a ha hvAux
  exact ha.1.le s hvAux
omit h in
/-- 构造PrAxioms所需见证 -/
theorem matGt23 {P:ι → Finset ℕ} (idealNeZero: ∀ ℓ:ℕ, ℓ.Prime → ∀ᶠ a in (U:Filter ι), ℓ ∈ P a)
    {Δ:ι → ℕ → ColFunct BinIdx} (dAt: ∀ a, ∀ ℓ ∈ P a, MetDep (I a) (E a) (Δ a ℓ) J ℓ)
    (star: ∀ a, AdmLocal2 (I a) (E a) J (P a) (Δ a)) :
    PrAxioms PathP.IsNonnegativeFil J fun ℓ => mat519 U fun a => Δ a ℓ :=
  have h: ∀ {ℓ:ℕ}, ℓ.Prime → ∀ᶠ a in (U:Filter ι), MetDep (I a) (E a) (Δ a ℓ) J ℓ :=
    fun hℓ => (idealNeZero _ hℓ).mono fun a => dAt a _
  { colFun := fun _ hℓ => mat634 (h hℓ) ex
    prime := fun _ hℓ _ _ _ _ _ _ _ _ hs hi => mat1111 (h hℓ) ex hs hi
    le := fun _ hℓ _ _ _ _ _ _ hs => matBd269 (h hℓ) ex hs
    star := fun s hs P₀ hP ε hε => by
      have lim:Tendsto (fun a => ∑ ℓ ∈ P₀, Real.log ℓ*(J s-Δ a ℓ s)) U
          (𝓝 (∑ ℓ ∈ P₀, Real.log ℓ*(J s-mat519 U (fun a => Δ a ℓ) s))) :=
        tendsto_finsetSum _ fun ℓ hℓ => ((tendstoGtMat23 (h (hP ℓ hℓ)) (ex.valid hs)).const_sub _).const_mul _
      have sub: ∀ᶠ a in (U:Filter ι), ∀ ℓ ∈ P₀, ℓ ∈ P a :=
        (eventually_all_finset P₀).2 fun ℓ hℓ => idealNeZero ℓ (hP ℓ hℓ)
      obtain ⟨a, opTgt, hvAux, hsub⟩ :=
        ((lim.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε)))).and ((ex.valid hs).and sub)).exists
      obtain ⟨sh, w, share, cardBd3, dimA⟩ := star a s hvAux (ε/2) (half_pos hε)
      have more: ∑ ℓ ∈ P₀, Real.log ℓ*(J s-Δ a ℓ s) ≤ ∑ ℓ ∈ P a, Real.log ℓ*(J s-Δ a ℓ s) :=
        sum_le_sum_of_subset_of_nonneg hsub fun ℓ hℓ _ =>
          mul_nonneg (Real.log_natCast_nonneg ℓ) (sub_nonneg.2 ((dAt a ℓ hℓ).1.le s hvAux))
      exact ⟨sh, w, share, cardBd3, by linarith⟩ }
end APF.FlatR.DensLeOneAbsLeMaxAbsAbs
end
end

/- P.M04281 -/
section
open Finset
noncomputable section
namespace APF.FlatR.AddBelow
variable {ρ κ ρ' κ':Type} {I:Finset BinIdx} {E:Finset ℝ} {J:ColFunct BinIdx} {W:ℝ}
/-- 要求r+logEntropy s.v w≤W*J s -/
def BelowA [Fintype ρ] [Fintype κ] (J:ColFunct BinIdx) (W:ℝ) (s:FCS BinIdx ρ κ) (r:ℝ):Prop :=
  ∀ sh w, IsShiftSubgradient J s sh → IsRowAllocation s.v sh w → r+logEntropy s.v w ≤ W*J s
section sum
variable [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {s:FCS BinIdx ρ κ} {s':FCS BinIdx ρ' κ'} {sh:κ ⊕ κ' → ℝ}
  {w:Matrix (ρ ⊕ ρ') (κ ⊕ κ') ℝ}
/-- 改写传递IsRowAllocation条件 -/
theorem inlGt18 (h:IsRowAllocation (s.directSum s').v sh w):IsRowAllocation s.v (fun i => sh (.inl i)) w.toBlocks₁₁ where
  nonneg j i := h.nonneg _ _
  supp j i hvAux := h.supp (.inl j) (.inl i) hvAux
  row j := by
    have := h.row (.inl j)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun i _ => h.supp (.inl j) (.inr i) rfl, add_zero] at this
  col i := by
    have := h.col (.inl i)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun j _ => h.supp (.inr j) (.inl i) rfl, add_zero] at this
/-- 改写传递IsRowAllocation条件 -/
theorem inrGt17 (h:IsRowAllocation (s.directSum s').v sh w):IsRowAllocation s'.v (fun i => sh (.inr i)) w.toBlocks₂₂ where
  nonneg j i := h.nonneg _ _
  supp j i hvAux := h.supp (.inr j) (.inr i) hvAux
  row j := by
    have := h.row (.inr j)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun i _ => h.supp (.inr j) (.inl i) rfl, zero_add] at this
  col i := by
    have := h.col (.inr i)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun j _ => h.supp (.inl j) (.inr i) rfl, zero_add] at this
/-- 按定义，将logEntropy化为和 -/
theorem toBlocks13 (h:IsRowAllocation (s.directSum s').v sh w) :
    logEntropy (s.directSum s').v w = logEntropy s.v w.toBlocks₁₁+logEntropy s'.v w.toBlocks₂₂ := by
  have h₁: ∀ j i, w (.inl j) (.inr i) = 0 := fun j i => h.supp _ _ rfl
  have h₂: ∀ j i, w (.inr j) (.inl i) = 0 := fun j i => h.supp _ _ rfl
  simp only [logEntropy, Fintype.sum_sum_type, h₁, h₂, zero_mul, Real.negMulLog_zero, add_zero, sum_const_zero,
    zero_add]
  rfl
variable [DecidableEq ρ] [DecidableEq ρ'] (haddAux:AdmLocal I E J) (hs:s.IsAdmissible (LocAux I E))
  (hs':s'.IsAdmissible (LocAux I E))
include haddAux hs hs'
/-- 由directSum推得inlGt10 -/
theorem inlGt10 (h:IsShiftSubgradient J (s.directSum s') sh):IsShiftSubgradient J s fun i => sh (.inl i) := fun β => by
  have h₁ := h (Sum.elim β s'.β)
  have h₂:J ((s.directSum s').withShifts (Sum.elim β s'.β)) = J (s.withShifts β)+J s' := haddAux (s.withShifts β) s' hs hs'
  have h₃:J (s.directSum s') = J s+J s' := haddAux s s' hs hs'
  simp only [h₂, h₃, Fintype.sum_sum_type] at h₁
  simp only [FCS.directSum, FCS.blockTriangular, Sum.elim_inl, Sum.elim_inr, sub_self, mul_zero, sum_const_zero] at h₁
  linarith
/-- 由directSum推得inrGt15 -/
theorem inrGt15 (h:IsShiftSubgradient J (s.directSum s') sh):IsShiftSubgradient J s' fun i => sh (.inr i) := fun β => by
  have h₁ := h (Sum.elim s.β β)
  have h₂:J ((s.directSum s').withShifts (Sum.elim s.β β)) = J s+J (s'.withShifts β) := haddAux s (s'.withShifts β) hs hs'
  have h₃:J (s.directSum s') = J s+J s' := haddAux s s' hs hs'
  simp only [h₂, h₃, Fintype.sum_sum_type] at h₁
  simp only [FCS.directSum, FCS.blockTriangular, Sum.elim_inl, Sum.elim_inr, sub_self, mul_zero, sum_const_zero] at h₁
  linarith
/-- 取直和保持BelowA -/
theorem BelowA.mprA {r r':ℝ} (h:BelowA J W s r) (h':BelowA J W s' r'):BelowA J W (s.directSum s') (r+r') := by
  intro sh w hsh hw
  have h₁ := h _ _ (inlGt10 haddAux hs hs' hsh) (inlGt18 hw)
  have h₂ := h' _ _ (inrGt15 haddAux hs hs' hsh) (inrGt17 hw)
  rw [toBlocks13 hw, haddAux s s' hs hs']
  linarith
end sum
/-- 分类证对数熵为零 -/
theorem matEqZero125 [Fintype ρ] [DecidableEq ρ] {sh:ρ → ℝ} {w:Matrix ρ ρ ℝ}
    (h:IsRowAllocation (1:Matrix ρ ρ ℤ) sh w):logEntropy (1:Matrix ρ ρ ℤ) w = 0 := by
  have off: ∀ j i, i ≠ j → w j i = 0 := fun j i hNeA => h.supp j i (Matrix.one_apply_ne hNeA.symm)
  refine sum_eq_zero fun j _ => sum_eq_zero fun i _ => ?_
  by_cases hij:i = j
  · subst hij
    have := h.row i
    rw [sum_eq_single i (fun i' _ hNeA => off i i' hNeA) (by simp)] at this
    simp [this]
  · simp [off j i hij]
/-- 改写验证BelowA -/
theorem belowVec [Fintype ρ] [DecidableEq ρ] (hdiag:LocalVec I E J) {x:ρ → PathP BinIdx}
    (hx: ∀ j, LocAux I E (x j)) (β:ρ → ℝ):BelowA J W (FCS.idSys x β) (W * ∑ j, β j) := fun sh w _ hw => by
  have:logEntropy (FCS.idSys x β).v w = 0 := matEqZero125 hw
  rw [this, hdiag x β hx, add_zero]
/-- 用DecidableEq刻画AdmLocal2 -/
theorem rLeLog {P:Finset ℕ} {Δ:ℕ → ColFunct BinIdx}:AdmLocal2 I E J P Δ ↔
    ∀ {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s:FCS BinIdx ρ κ), s.IsAdmissible (LocAux I E) →
      ∀ r, BelowA J (∑ ℓ ∈ P, Real.log ℓ) s r → r ≤ ∑ ℓ ∈ P, Real.log ℓ*Δ ℓ s := by
  constructor
  · intro h ρ κ _ _ _ s hs r hr
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨sh, w, hsh, hw, hle⟩ := h s hs ε hε
    simp only [mul_sub, sum_sub_distrib, ← sum_mul] at hle
    linarith [hr sh w hsh hw]
  · intro h ρ κ _ _ _ s hs ε hε
    by_contra hNeA
    have := h s hs (∑ ℓ ∈ P, Real.log ℓ*Δ ℓ s+ε) fun sh w hsh hw => by
      have hlt := not_le.1 fun hle => hNeA ⟨sh, w, hsh, hw, hle⟩
      simp only [mul_sub, sum_sub_distrib, ← sum_mul] at hlt
      linarith
    linarith
/-- 用条件集定义addSMon7 -/
def addSMon7 (haddAux:AdmLocal I E J) (hdiag:LocalVec I E J) (W:ℝ):AddSubmonoid (MvPSr I E × ℝ) := {
  carrier := {x | ∃ a:MatS I E, x.1 = idlInc a.valid ∧ BelowA J W a.s x.2}
  zero_mem' := ⟨⟨adm7⟩, rfl, by
    simpa [aevalEqZero_2] using belowVec (W := W) hdiag (x := Empty.elim) (fun j => j.elim) Empty.elim⟩, add_mem' := by
    rintro x y ⟨a, ha, h⟩ ⟨b, hb, h'⟩
    exact ⟨⟨adm3 a.valid b.valid⟩, by rw [Prod.fst_add, ha, hb, idealInc5], h.mprA haddAux a.valid b.valid h'⟩ }
end APF.FlatR.AddBelow
end
end

/- P.M46504 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.HsNeIffTh
open ArbitraryCat
variable {ρ κ ρ' κ':Type} {F:Flat} {I:Finset BinIdx} {E:Finset ℝ}
/-- 推出(s.directSum s').IsAdmissible Q -/
theorem adm3 [DecidableEq ρ] [DecidableEq ρ'] {Q:PathP BinIdx → Prop} {s:FCS BinIdx ρ κ} {s':FCS BinIdx ρ' κ'}
    (hs:s.IsAdmissible Q) (hs':s'.IsAdmissible Q):(s.directSum s').IsAdmissible Q := by
  refine ⟨Sum.rec hs.1 hs'.1, Sum.rec (fun r => ?_) fun r => ?_⟩
  · obtain ⟨i, hi⟩ := hs.2 r
    exact ⟨.inl i, by rintro (r' | r') <;> simp [FCS.directSum, FCS.blockTriangular, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 r
    exact ⟨.inr i, by rintro (r' | r') <;> simp [FCS.directSum, FCS.blockTriangular, hi]⟩
/-- 超滤极限中e为正 -/
theorem ePos3 [DecidableEq ρ] [Nonempty ρ] {s:FCS BinIdx ρ κ} (hs:s.IsAdmissible (LocAux I E)): ∀ e ∈ E, 0 < e :=
  let ⟨i, _⟩ := hs.2 (Classical.arbitrary ρ)
  (hs.1 i).2.2.1
/-- 由单调性证极限为零 -/
theorem tendstoTop2:Tendsto (fun p:ℕ × ℕ => derivW p.2) filter2 (𝓝 0) := by
  have h1:Tendsto derivW atTop (𝓝 0) := Real.sqrt_zero ▸
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))).sqrt
  exact h1.comp (tendsto_atTop.2 fun j => (valPos37 j).mono fun _ h => h.2)
/-- 由单调性核对Tendsto条件 -/
theorem tendstoGtFilter:Tendsto (fun p:ℕ × ℕ => (p.1:ℝ)) filter2 atTop :=
  tendsto_atTop.2 fun a => eventually_curry_iff.2
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop a).mono fun _ h => .of_forall fun _ => h)
/-- 改写得a≤b -/
theorem aLeB16 {f g:ℕ × ℕ → ℝ} {a b:ℝ} (hf:Tendsto f ufA (𝓝 a)) (hg:Tendsto g ufA (𝓝 b))
    (K K':ℝ) (h: ∀ᶠ p in filter2, f p ≤ g p+K*derivW p.2+K'/p.1):a ≤ b := by
  have hU:(ufA:Filter (ℕ × ℕ)) ≤ filter2 := Ultrafilter.of_le _
  have h1 := (hg.add ((tendstoTop2.mono_left hU).const_mul K)).add
    ((tendsto_const_nhds (x := K')).div_atTop (tendstoGtFilter.mono_left hU))
  rw [mul_zero, add_zero, add_zero] at h1
  exact le_of_tendsto_of_tendsto hf h1 (h.filter_mono hU)
/-- 超滤极限中有a=b -/
theorem aEqB28 {f g:ℕ × ℕ → ℝ} {a b:ℝ} (hf:Tendsto f ufA (𝓝 a)) (hg:Tendsto g ufA (𝓝 b))
    (h: ∀ᶠ p in filter2, f p = g p):a = b :=
  tendsto_nhds_unique_of_eventuallyEq hf hg (h.filter_mono (Ultrafilter.of_le _))
variable (Φ:FlatUF F I E)
/-- 改写得(Φ.Φ p).g univ=(Φ.Φ p).G -/
theorem univE21 {p:ℕ × ℕ} (hp:0 < p.1):(Φ.Φ p).g univ = (Φ.Φ p).G := by
  have:Nonempty (univ:Finset (MoveCarrier E)) := ⟨⟨.inl false, mem_univ _⟩⟩
  rw [Φ.eval6, Φ.single14 p hp, F.vleftE, vleftEqRange, vleftEqRange]
  congr 1
  exact Set.ext fun _ => ⟨fun ⟨v, h⟩ => ⟨v, h⟩, fun ⟨v, h⟩ => ⟨⟨v, mem_univ v⟩, h⟩⟩
/-- 选取K控制(Φ.Φ p).G -/
theorem addBd218 (hE: ∀ e ∈ E, 0 < e) :
    ∃ K:ℝ, ∀ p:ℕ × ℕ, 0 < p.1 → p.1 ≤ (Φ.Φ p).G ∧ (Φ.Φ p).G ≤ p.1+K*derivW p.2 :=
  (flatBd hE).imp fun _ h p hp => Φ.single14 p hp ▸ h p.2 p.1 p.1.cast_nonneg
/-- 选取K控制g -/
theorem mulBd80 (hE: ∀ e ∈ E, 0 < e): ∃ K:ℝ, ∀ p:ℕ × ℕ, (Φ.Φ p).g (algMap E) ≤ K*derivW p.2 := by
  obtain ⟨n, e, he⟩ := strictEqUniv hE
  have:Nonempty (algMap E) := ⟨⟨_, inlMem2⟩⟩
  exact ⟨e (Fin.last n), fun p =>
    ((Φ.eval6 p _).trans (F.vleftE _)).trans_le (vleftLeMul hE p.2 (he.valNonneg3 _) he.aLeLast)⟩
/-- 清分母时用积控制指数 -/
private theorem expBd146 {G L K b t c:ℝ} (hL:0 < L) (hG:L ≤ G) (hK:K ≤ L) (hb:1 ≤ b) (ht: |t| ≤ K) :
    Real.exp ((t/b+L*(Real.log b+c))/G) ≤ Real.exp (L*c/G)*(b+t/G+K^2/(G*L)) := by
  have hG0Aux:0 < G := hL.trans_le hG
  have hb0Aux:0 < b := one_pos.trans_le hb
  have hx: |t/b/G| ≤ 1 := by
    rw [abs_div, abs_div, abs_of_pos hb0Aux, abs_of_pos hG0Aux, div_le_one hG0Aux]
    exact (div_le_self (abs_nonneg t) hb).trans (ht.trans (hK.trans hG))
  have h1:Real.exp (L*Real.log b/G) ≤ b := by
    refine (Real.exp_le_exp.2 ?_).trans_eq (Real.exp_log hb0Aux)
    rw [div_le_iff₀' hG0Aux]
    exact mul_le_mul_of_nonneg_right hG (Real.log_nonneg hb)
  have h2:b*(t/b/G)^2 ≤ K^2/(G*L) := by
    have ht2Aux:t^2 ≤ K^2 := sq_abs t ▸ pow_le_pow_left₀ (abs_nonneg t) ht 2
    calc b*(t/b/G)^2 = t^2/(G*(b*G)) := by field_simp
      _ ≤ K^2/(G*L) := by
        gcongr
        exact hG.trans (le_mul_of_one_le_left hG0Aux.le hb)
  have h3:b*Real.exp (t/b/G) ≤ b+t/G+K^2/(G*L) := by
    have h4 := mul_le_mul_of_nonneg_left (le_of_abs_le (Real.abs_exp_sub_one_sub_id_le hx)) hb0Aux.le
    have h5:b*(t/b/G) = t/G := by field_simp
    linarith
  calc Real.exp ((t/b+L*(Real.log b+c))/G)
      = Real.exp (L*c/G)*(Real.exp (L*Real.log b/G)*Real.exp (t/b/G)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans h3) (Real.exp_pos _).le
/-- 清分母时用和控制积 -/
theorem logBd178 {G L K b b' t t' c a:ℝ} (hL:0 < L) (hG:L ≤ G) (hK:K ≤ L) (hb:1 ≤ b) (hb':1 ≤ b')
    (ht: |t| ≤ K) (ht': |t'| ≤ K) (h:Real.exp (a/G) ≤ Real.exp ((t/b+L*(Real.log b+c))/G) +
      Real.exp ((t'/b'+L*(Real.log b'+c))/G)) :
    (b+b')*(a-L*(Real.log (b+b')+c)) ≤
      t+t'+(b+b')*Real.log (b+b')*(G-L)+2*K^2/L := by
  have hG0Aux:0 < G := hL.trans_le hG
  have hB:0 < b+b' := by linarith
  have h1 := h.trans (add_le_add (expBd146 hL hG hK hb ht) (expBd146 hL hG hK hb' ht'))
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a/G-L*c/G-Real.log (b+b'))) hB.le
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log hB, mul_div_cancel₀ _ hB.ne'] at h2
  rw [← mul_add, ← div_le_iff₀' (Real.exp_pos _)] at h1
  have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) hG0Aux.le
  have e1:G*((b+b')*(a/G-L*c/G-Real.log (b+b')+1)) =
      (b+b')*(a-L*c-G*Real.log (b+b')+G) := by field_simp
  have e2:G*(b+t/G+K^2/(G*L)+(b'+t'/G+K^2/(G*L))) =
      (b+b')*G+t+t'+2*K^2/L := by field_simp; ring
  linarith
end APF.FlatR.HsNeIffTh
end
end

/- P.M79771 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR
variable {F:Flat} {I:Finset BinIdx} {E:Finset ℝ}
section context
open ArbitraryCat
variable {ρ κ ρ' κ':Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
omit [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] in
/-- 推出(s.directSum s').IsAdmissible Q -/
private theorem isAdmissibleInProof_3P909 {Q:PathP BinIdx → Prop} {s:FCS BinIdx ρ κ} {s':FCS BinIdx ρ' κ'} (hs:s.IsAdmissible Q)
    (hs':s'.IsAdmissible Q):(s.directSum s').IsAdmissible Q := by
  refine ⟨Sum.rec hs.1 hs'.1, Sum.rec (fun r => ?_) fun r => ?_⟩
  · obtain ⟨i, hi⟩ := hs.2 r
    exact ⟨.inl i, by rintro (r' | r') <;> simp [FCS.directSum, FCS.blockTriangular, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 r
    exact ⟨.inr i, by rintro (r' | r') <;> simp [FCS.directSum, FCS.blockTriangular, hi]⟩
/-- 改写得LocAux I E PathP.zero -/
private theorem locAevalIff (hE: ∀ a ∈ E, 0 < a):LocAux I E PathP.zero :=
  ⟨⟨⟨∅, ElimH.evalIff6⟩, fun t ht => by rw [ElimH.evalIffEqBot, ite_eq_left ht]⟩,
    ElimH.monoFin ElimH.evalIff6 (empty_subset _), hE, fun s t hs hst _ => by
      rw [ElimH.evalIffEqBot, ElimH.evalIffEqBot, ite_eq_right hs.not_ge, ite_eq_right (hs.trans_le hst).not_ge]⟩
/-- 逐点得x.add PathP.zero=x -/
private theorem evalIffEqX2 (x:PathP BinIdx):x.add PathP.zero = x := funext fun t => by
  rw [PathP.add, ElimH.evalIffEqBot]
  split_ifs
  exacts [sup_bot_eq _, inf_top_eq _]
/-- 推出InlVleft (Φ.Φ p) p.2 p.1 -/
private theorem FlatUF.vleft8 (Φ:FlatUF F I E) (p:ℕ × ℕ):InlVleft (Φ.Φ p) p.2 p.1 := fun S hS =>
  have:Nonempty S := ⟨⟨_, hS⟩⟩
  (Φ.eval6 p S).trans (F.vleftE _)
/-- 由单调性证极限为零 -/
private theorem FlatUF.tendstoGtSup {I₁ I₂:Finset BinIdx} (hd:Disjoint I₁ I₂) (Φ:FlatUF F (I₁ ∪ I₂) E)
    {s:FCS BinIdx ρ κ} {s':FCS BinIdx ρ' κ'} (hs:s.IsAdmissible (LocAux (I₁ ∪ I₂) E)) (hs':s'.IsAdmissible (LocAux (I₁ ∪ I₂) E))
    (h:s.IsSuppOn I₁) {x' x'':PathP BinIdx} (hx':LocAux (I₁ ∪ I₂) E x') (h':x'.IsFilOn I₂)
    (hx'':LocAux (I₁ ∪ I₂) E x'') (h'':x''.IsFilOn I₂) :
    Tendsto (fun p:ℕ × ℕ => cardSup (Φ.Φ p) ((s.mapLabels fun x => x.add x').directSum s') (I₁ ∪ I₂) p.2 p.1 -
      cardSup (Φ.Φ p) ((s.mapLabels fun x => x.add x'').directSum s') (I₁ ∪ I₂) p.2 p.1) filter2 (𝓝 0) := by
  rcases isEmpty_or_nonempty (ρ ⊕ ρ') with hρ | hρ
  · simp only [cardSup, Fintype.card_eq_zero, Nat.cast_zero, zero_mul, sub_zero, tendsto_const_nhds]
  obtain ⟨K₁, K₁', h₁⟩ := exMatDep2 (ρ := ρ) hd hs.1 hx' h h'
  obtain ⟨K₂, K₂', h₂⟩ := exMatDep2 (ρ := ρ) hd hs.1 hx'' h h''
  have hErrBd := ((tendstoGtLam7 K₁ K₁').add (tendstoGtLam7 K₂ K₂')).const_mul (Fintype.card (ρ ⊕ ρ'):ℝ)
  rw [add_zero, mul_zero] at hErrBd
  refine squeeze_zero_norm' ((valPos37 (#(I₁ ∪ I₂)+1)).mono fun p ⟨hL, hj⟩ => ?_) hErrBd
  have hj': #(I₁ ∪ I₂) ≤ p.2 := by omega
  have hNeA:(∃ r i, s.v r i ≠ 0) ∨ ∃ u, (cInlLab s' (I₁ ∪ I₂) E p.2).c u ≠ 0 := by
    obtain ⟨r | r⟩ := hρ
    · obtain ⟨i, hi⟩ := hs.2 r
      exact .inl ⟨r, i, by simp [hi]⟩
    · obtain ⟨i, hi⟩ := hs'.2 r
      exact .inr ⟨(r, i, (DyadSample.nonempPushforward hj').some), by simp [cInlLab, hi]⟩
  have e₁ := h₁ p.2 p.1 (inl31 (Φ.Φ p) s.v s' _ p.2 hNeA) s.β hj (by exact_mod_cast hL) (Φ.vleft8 p)
  have e₂ := h₂ p.2 p.1 (inl31 (Φ.Φ p) s.v s' _ p.2 hNeA) s.β hj (by exact_mod_cast hL) (Φ.vleft8 p)
  rw [cardSup, cardSup, ← mul_sub, sub_sub_sub_cancel_right, Real.norm_eq_abs, abs_mul, Nat.abs_cast,
    sSupEqInl _ (s.mapLabels _) s' hj' hNeA, sSupEqInl _ (s.mapLabels _) s' hj' hNeA]
  exact mul_le_mul_of_nonneg_left ((abs_sub_le ..).trans (add_le_add e₁ ((abs_sub_comm ..).trans_le e₂)))
    (Nat.cast_nonneg _)
end context
/-- 化简得AdmLocal8 I E Φ.q -/
theorem FlatUF.hsHx (Φ:FlatUF F I E):AdmLocal8 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' I₁ I₂ x' hs hs' h hx' h' hd h₁ h₂
  obtain ⟨I', hI', hd', rfl⟩: ∃ I', I₁ ⊆ I' ∧ Disjoint I' I₂ ∧ I' ∪ I₂ = I :=
    ⟨I \ I₂, subset_sdiff.2 ⟨h₁, hd⟩, sdiff_disjoint, sdiff_union_of_subset h₂⟩
  have h0 := Φ.tendstoGtSup hd' hs hs' (fun i => ElimH.monoFin (h i) hI') hx' h' (locAevalIff hx'.2.2.1)
    (ElimH.monoFin ElimH.evalIff6 (empty_subset _))
  have hzeroA:(s.mapLabels fun x => x.add PathP.zero) = s := by simp only [evalIffEqX2, FCS.mapLabels]
  have hvAux:(s.mapLabels fun x => x.add x').IsAdmissible (LocAux (I' ∪ I₂) E) := ⟨fun i => localA (hs.1 i) hx', hs.2⟩
  rw [hzeroA] at h0
  exact sub_eq_zero.1 (tendsto_nhds_unique ((Φ.tendstoGtUF (isAdmissibleInProof_3P909 hvAux hs')).sub (Φ.tendstoGtUF (isAdmissibleInProof_3P909 hs hs')))
    (h0.mono_left (Ultrafilter.of_le _)))
end APF.FlatR
end
end

/- P.M17822 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.NegTop
variable {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {I:Finset BinIdx} {E:Finset ℝ}
/-- 改写证转换数域证明filter16 -/
theorem filter16: ∀ᶠ p in filter2, (2:ℝ) ≤ p.1 ∧ #I ≤ p.2 := by
  rw [filter2, eventually_curry_iff]
  filter_upwards [eventually_ge_atTop 2] with L hL
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop #I)] with j hj
  exact ⟨by exact_mod_cast hL, hj⟩
/-- 改写核对Tendsto条件 -/
theorem tendstoGtFilter:Tendsto (fun p:ℕ × ℕ => (p.1:ℝ)) filter2 atTop := by
  refine tendsto_atTop.2 fun a => ?_
  rw [filter2, eventually_curry_iff]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop a] with L hL
  exact Eventually.of_forall fun _ => hL
/-- 用filter2控制ufA -/
theorem filterBd3:(ufA:Filter (ℕ × ℕ)) ≤ filter2 := Ultrafilter.of_le _
/-- 素数泛函中极限为零 -/
theorem tendstoGt12 (K:ℝ):Tendsto (fun p:ℕ × ℕ => K/(p.1:ℝ)) ufA (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendstoGtFilter.mono_left filterBd3)
omit [Fintype ρ] [Fintype κ] in
/-- 核验素数泛函中的withShifts -/
theorem adm8 {s:FCS BinIdx ρ κ} {Q:PathP BinIdx → Prop} (hs:s.IsAdmissible Q) (β:κ → ℝ) :
    (s.withShifts β).IsAdmissible Q := hs
/-- 分类得Integral (zRange c T n τ) -/
theorem intAux9 {V:Type} {X Λ:V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    (c: ∀ v, X v → Λ v) {T:(∀ v, X v) → ℚ} (hT:Integral T) (n:ℕ) (τ: ∀ v, Λ v → ℕ) :
    Integral (zRange c T n τ) := by
  intro z
  unfold zRange
  split_ifs
  · exact hT.rkEqSm n z
  · exact ⟨0, by simp⟩
omit [DecidableEq ρ] in
/-- 化简得cardSup φ s I j L=0 -/
theorem cardSupEqZero [IsEmpty ρ] (φ:GNonnegNonneg (MoveCarrier E)) (s:FCS BinIdx ρ κ) (j:ℕ) (L:ℝ) :
    cardSup φ s I j L = 0 := by simp [cardSup]
/-- 比较cardSup在φ和ψ处 -/
theorem isEmptyLeNonnegLe {φ ψ:GNonnegNonneg (MoveCarrier E)} {s:FCS BinIdx ρ κ} {Q:PathP BinIdx → Prop} (hs:s.IsAdmissible Q) {j:ℕ}
    (hj: #I ≤ j) (L:ℝ) (h: ∀ {X:MoveCarrier E → Type} [∀ v, Fintype (X v)] (T:(∀ v, X v) → ℚ), Integral T →
      T ≠ 0 → φ.val T ≤ ψ.val T):cardSup φ s I j L ≤ cardSup ψ s I j L := by
  classical
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp [cardSupEqZero]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) (Nat.cast_nonneg _)
  exact φ.sSupBd7 ψ (valNeZero125 hs hj) _ fun n τ hτ =>
    h _ (intAux9 _ (intAux8 s j) n τ) hτ
omit [DecidableEq ρ] in
/-- 将gNonneg展开为二重和 -/
theorem sumDistrib (s:FCS BinIdx ρ κ) (j:ℕ) (τ:MoveCarrier E → κ ⊕ ρ → ℕ) :
    gNonneg (Λ := fun _ => κ ⊕ ρ) (inl20 s I E j) τ =
      ∑ i, inlInr17 τ i*s.β i - ∑ i, inlInr17 τ i*ioiUniv (s.x i) I j := by
  simp [gNonneg, Fintype.sum_sum_type, inl20, ← sum_sub_distrib, mul_sub, mul_comm]
/-- 对各项的对数加权求和 -/
def logCard8 (φ:GNonnegNonneg (MoveCarrier E)) (s:FCS BinIdx ρ κ) (I:Finset BinIdx) (j:ℕ) (L:ℝ) (n:ℕ)
    (τ:MoveCarrier E → κ ⊕ ρ → ℕ):ℝ :=
  (φ.val (moveCarrier s I E j n τ) - ∑ i, inlInr17 τ i*ioiUniv (s.x i) I j)/n -
    L*(Real.log (Fintype.card ρ)+smFunc I j)
omit [DecidableEq ρ] in
/-- 用cardSup控制基数 -/
theorem cardBd85 (φ:GNonnegNonneg (MoveCarrier E)) (s:FCS BinIdx ρ κ) {j n:ℕ} (L:ℝ) {τ:MoveCarrier E → κ ⊕ ρ → ℕ} (hn:0 < n)
    (h:moveCarrier s I E j n τ ≠ 0) (β:κ → ℝ) :
    Fintype.card ρ*(logCard8 φ s I j L n τ + ∑ i, inlInr17 τ i/n*β i) ≤ cardSup φ (s.withShifts β) I j L := by
  have hn':(0:ℝ) < n := by exact_mod_cast hn
  have h1 := φ.addLeSup (Λ := fun _ => κ ⊕ ρ) (fun _ a => a.1) (inl20 (s.withShifts β) I E j) (limNe s I E j) n τ h
  rw [sumDistrib, ← inl17, ← div_le_iff₀' hn'] at h1
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  simp only [logCard8, div_mul_eq_mul_div, ← sum_div]
  change (_+(∑ i, inlInr17 τ i*β i - ∑ i, inlInr17 τ i*ioiUniv (s.x i) I j))/_ ≤
    φ.sSup2 (limNe (s.withShifts β) I E j) _ at h1
  rw [add_div, sub_div] at h1
  rw [sub_div]
  linarith
/-- 选取n控制对数 -/
theorem logPos45 (C:ℝ) {η:ℝ} (hη:0 < η): ∃ n:ℕ, 0 < n ∧ C*Real.log (n+1) ≤ η*n := by
  have h1:Tendsto (fun n:ℕ => C*(Real.log ((n:ℝ)+1)/n)) atTop (𝓝 (C*0)) := by
    refine Tendsto.const_mul C ?_
    have h2:Tendsto (fun n:ℕ => Real.log ((n:ℝ)+1)^1/(1*((n:ℝ)+1) + -1)) atTop (𝓝 0) :=
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa using h2
  obtain ⟨n, hn, hn0Aux⟩ := ((h1.eventually (gt_mem_nhds (by simpa using hη))).and (eventually_gt_atTop 0)).exists
  refine ⟨n, hn0Aux, ?_⟩
  rw [← mul_div_assoc, div_lt_iff₀ (by exact_mod_cast hn0Aux)] at hn
  exact hn.le
/-- 要求PosTopCurryIff含pos及ne -/
structure PosTopCurryIff (φ:GNonnegNonneg (MoveCarrier E)) (s:FCS BinIdx ρ κ) (I:Finset BinIdx) (j:ℕ) (L:ℝ) (n:ℕ)
    (τ:MoveCarrier E → κ ⊕ ρ → ℕ):Prop where
  pos:0 < n
  ne:moveCarrier s I E j n τ ≠ 0
  top:cardSup φ s I j L ≤ Fintype.card ρ*(logCard8 φ s I j L n τ + ∑ i, inlInr17 τ i/n*s.β i+1/L)
/-- 选取n控制对数 -/
theorem logBd82 [Nonempty ρ] (φ:GNonnegNonneg (MoveCarrier E)) {s:FCS BinIdx ρ κ} {Q:PathP BinIdx → Prop} (hs:s.IsAdmissible Q)
    {j:ℕ} (hj: #I ≤ j) {L:ℝ} (hL:0 < L) (C:ℝ) :
    ∃ n τ, PosTopCurryIff φ s I j L n τ ∧ C*Real.log (n+1) ≤ n/L := by
  classical
  set G := φ.G * ∑ _v:MoveCarrier E, (Fintype.card (κ ⊕ ρ):ℝ)
  obtain ⟨n, hn, diffExp⟩ := logPos45 (max C G) (one_div_pos.2 hL)
  have hn':(0:ℝ) < n := by exact_mod_cast hn
  have hl:0 ≤ Real.log ((n:ℝ)+1) := Real.log_nonneg (by linarith)
  obtain ⟨τ, hτ, htop⟩ := φ.coeffNe (Λ := fun _ => κ ⊕ ρ) (fun _ a => a.1) (inl20 s I E j) (valNeZero125 hs hj) n
  refine ⟨n, τ, ⟨hn, hτ, mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)⟩, ?_⟩
  · rw [sumDistrib, ← inl17, ← mul_assoc] at htop
    have h1 := htop.trans (add_le_add_right ((mul_le_mul_of_nonneg_right (le_max_right C G) hl).trans diffExp) _)
    rw [← le_div_iff₀' hn', add_div, mul_div_cancel_right₀ _ hn'.ne', add_div, sub_div] at h1
    simp only [logCard8, div_mul_eq_mul_div, ← sum_div, sub_div]
    linarith
  · rw [div_eq_mul_one_div, mul_comm (n:ℝ)]
    exact (mul_le_mul_of_nonneg_right (le_max_left C G) hl).trans diffExp
/-- 要求MatCurryIff含supp及row -/
structure MatCurryIff (v:Matrix ρ κ ℤ) (τ:MoveCarrier E → κ ⊕ ρ → ℕ) (π:ρ → κ → ℕ):Prop where
  supp: ∀ r i, v r i = 0 → π r i = 0
  row: ∀ r, ∑ i, π r i = inlInr15 τ r
  col: ∀ i, ∑ r, π r i = inlInr17 τ i
/-- 逐项得∃π,MatCurryIff s.v τ π -/
theorem exNeIffZeroApply {s:FCS BinIdx ρ κ} {j n:ℕ} {τ:MoveCarrier E → κ ⊕ ρ → ℕ} (h:moveCarrier s I E j n τ ≠ 0) :
    ∃ π, MatCurryIff s.v τ π := by
  classical
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  simp only [zRange, Pi.zero_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at hz
  obtain ⟨hτ, hz⟩ := hz
  have hm (m:Fin n): ∃ r i ω, (fun v => z v m) = inlLab s I E j r i ω ∧ s.v r i ≠ 0 := by
    obtain ⟨r, -, h1⟩ := exists_ne_zero_of_sum_ne_zero (prod_ne_zero_iff.1 hz m (mem_univ m))
    obtain ⟨i, -, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
    obtain ⟨ω, -, h3⟩ := exists_ne_zero_of_sum_ne_zero h2
    exact ⟨r, i, ω, by simpa using h3⟩
  choose r i ω eventuallyCurryIff hvAux using hm
  have hr (m:Fin n):(z (.inl true) m).1 = .inr (r m) := congrArg Prod.fst (congrFun (eventuallyCurryIff m) _)
  have hi (m:Fin n):(z (.inl false) m).1 = .inl (i m) := congrArg Prod.fst (congrFun (eventuallyCurryIff m) _)
  refine ⟨fun a c => #{m | r m = a ∧ i m = c}, fun a c h0 => ?_, fun a => ?_, fun c => ?_⟩
  · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun m _ hm => hvAux m ?_)
    rw [hm.1, hm.2, h0]
  · rw [inlInr15, ← hτ, card_eq_sum_card_fiberwise (f := i) (t := univ) fun _ _ => mem_univ _]
    exact sum_congr rfl fun c _ => congrArg card (by ext m; simp [hr])
  · rw [inlInr17, ← hτ, card_eq_sum_card_fiberwise (f := r) (t := univ) fun _ _ => mem_univ _]
    exact sum_congr rfl fun a _ => congrArg card (by ext m; simp [hi, and_comm])
/-- 将π r i除以n -/
def algMap17 (π:ρ → κ → ℕ) (n:ℕ):ρ → κ → ℝ := fun r i => π r i/n
section algMap17
variable {s:FCS BinIdx ρ κ} {j n:ℕ} {τ:MoveCarrier E → κ ⊕ ρ → ℕ} {π:ρ → κ → ℕ}
omit [DecidableEq ρ] in
/-- 将求和化为inlInr15 τ r/n -/
theorem MatCurryIff.sum364 (h:MatCurryIff s.v τ π) (r:ρ): ∑ i, algMap17 π n r i = inlInr15 τ r/n := by
  simp only [algMap17, ← sum_div, ← h.row, Nat.cast_sum]
omit [DecidableEq ρ] in
/-- 将求和化为inlInr17 τ i/n -/
theorem MatCurryIff.sum165 (h:MatCurryIff s.v τ π) (i:κ): ∑ r, algMap17 π n r i = inlInr17 τ i/n := by
  simp only [algMap17, ← sum_div, ← h.col, Nat.cast_sum]
omit [DecidableEq ρ] in
/-- 将negLog展开为求和 -/
theorem MatCurryIff.negMulLogE (h:MatCurryIff s.v τ π) :
    negLog (algMap17 π n) = ∑ r, Real.negMulLog (inlInr15 τ r/n) := by
  simp only [negLog, h.sum364]
omit [DecidableEq ρ] in
/-- 推出MatNegLog s.v (algMap17 π n) -/
theorem MatCurryIff.unfoldSupp (h:MatCurryIff s.v τ π) (hn:0 < n) (h0:moveCarrier s I E j n τ ≠ 0) :
    MatNegLog s.v (algMap17 π n) := by
  classical
  refine ⟨fun r i => by unfold algMap17; positivity, fun r i hvAux => by simp [algMap17, h.supp r i hvAux], ?_⟩
  simp only [h.sum364, ← sum_div]
  rw [← Nat.cast_sum, (inlInr3 h0).2, div_self (by exact_mod_cast hn.ne')]
end algMap17
end APF.FlatR.NegTop
end
end

/- P.M77502 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR
/-- 验证超滤极限的AdmLocal -/
theorem FlatMove.add88 {F:Flat} (Z:FlatMove F) (I:Finset BinIdx) (E:Finset ℝ) :
    AdmLocal I E (integratedColRank Z.F) := fun s s' hs hs' => APF.add88 Z.mass _ Z.F s s' hs hs'
/-- 按定义验证LocalVec -/
theorem FlatMove.massCongr {F:Flat} (Z:FlatMove F) (I:Finset BinIdx) (E:Finset ℝ) :
    LocalVec I E (integratedColRank Z.F) := fun x β hx => by
  refine (diteEqLeftFintypeGt Z.F _).trans ((matEqSum3 Z.mass (fun j => Z.F (x j)) β).trans (sum_congr rfl fun j _ => ?_))
  rw [DensLeOneAbsLeMaxAbsAbs.valEqZero158 Z.normal (hx j).1 (hx j).2.1, zero_add]
/-- 选取Δ满足PrAxioms -/
theorem exprtests (J:ColFunct BinIdx)
    (h: ∀ (I:Finset BinIdx) (E:Finset ℝ) (P:Finset ℕ), (∀ ℓ ∈ P, ℓ.Prime) → ∃ Δ:ℕ → ColFunct BinIdx,
      (∀ ℓ ∈ P, MonoUF I E (Δ ℓ) J ℓ ∧ AdmLocal I E (Δ ℓ) ∧ LocalVec I E (Δ ℓ)) ∧ AdmLocal2 I E J P Δ) :
    ∃ Δ, PrAxioms PathP.IsNonnegativeFil J Δ := by
  let U:Ultrafilter (Finset BinIdx × Finset ℝ × Finset ℕ) := Ultrafilter.of atTop
  have mLeN_3: ∀ a₀, ∀ᶠ a in U.toFilter, a₀ ≤ a := fun a₀ =>
    (eventually_ge_atTop a₀).filter_mono (Ultrafilter.of_le _)
  have ex:DensLeOneAbsLeMaxAbsAbs.NamesValid U (fun a => a.1) fun a => a.2.1.filter (0 < ·) :=
    { names := fun I₀ => (mLeN_3 (I₀, ∅, ∅)).mono fun _ le => le.1
      levels := fun E₀ pos => (mLeN_3 (∅, E₀, ∅)).mono fun _ le e he => mem_filter.2 ⟨le.2.1 he, pos e he⟩
      pos := fun _ _ he => (mem_filter.1 he).2 }
  choose Δ dAt star using fun a:Finset BinIdx × Finset ℝ × Finset ℕ =>
    h a.1 (a.2.1.filter (0 < ·)) (a.2.2.filter Nat.Prime) fun _ hℓ => (mem_filter.1 hℓ).2
  exact ⟨_, DensLeOneAbsLeMaxAbsAbs.matGt23 ex (fun ℓ hℓ => (mLeN_3 (∅, ∅, {ℓ})).mono fun _ le =>
    mem_filter.2 ⟨le.2.2 (mem_singleton_self ℓ), hℓ⟩) dAt star⟩
end APF.FlatR
end
end

/- P.M30838 -/
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
open APF.PPM.WCP
variable {p:ℕ} [Fact p.Prime] {K:Type} [Field K] {r n:ℕ}
variable (p K) in
/-- 以映射复合构造mvPInr9 -/
private def mvPInr9 (q:Ideal (psIdl K (depA r n))) :
    psIdl K (depA r n) →+* MvPolynomial (inrE (depA r n)) (psIdl K (depA r n) ⧸ q) :=
  (MvPolynomial.map (Ideal.Quotient.mk q)).comp (isRelBind p (depA r n) K).toRingHom
/-- 改写证属于支撑的判据 -/
private theorem suppIff8 (q:Ideal (psIdl K (depA r n))) (F:psIdl K (depA r n)) (I:ProjH (depA r n)) :
    I ∈ (mvPInr9 p K q F).support ↔ D p K I F ∉ q := by
  rw [MvPolynomial.mem_support_iff, Ne, ← Ideal.Quotient.eq_zero_iff_mem]
  exact Iff.rfl
variable (p K) in
/-- 要求存在I控制idlEqP p 1 I -/
private def Supp2 (q:Ideal (psIdl K (depA r n))) (F:psIdl K (depA r n)):Prop :=
  ∃ I ∈ (mvPInr9 p K q F).support, ∃ a ∈ F.support, idlEqP p 1 I ≤ idlEqP p 1 a/p
/-- 用ne_zero推出PrIdeal2 -/
theorem outPr5:Ar96 := by
  intro ext p _ K _ r n q R θ hq hR hdegAux hind
  have hp:(0:ℝ) < p := by exact_mod_cast (Fact.out:p.Prime).pos
  set w:inrE (depA r n) → ℝ := fun v => (1:Fin r → ℝ) v.1.1*natBd p v
  have hw: ∀ a:ProjH (depA r n), idlEqP p 1 a = weight w a := fun _ => rfl
  by_contra hcon
  push Not at hcon
  have key: ∀ x:psIdl K (depA r n), x ≠ 0 → x ∣ R → Supp2 p K q x := by
    intro x
    refine UniqueFactorizationMonoid.induction_on_prime x (fun h => absurd rfl h) ?_ ?_
    · intro x hx _ _
      obtain ⟨c, hc, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 hx
      have hValueNonneg_47:C c ∉ q := fun h => hq.ne_top (Ideal.eq_top_of_isUnit_mem q h (hc.map C))
      refine ⟨0, (suppIff8 q _ 0).2 ?_, 0, ?_, by simp [idlEqP]⟩
      · have hcop:isRelBind p (depA r n) K (C c) = C (C c) := by
          rw [← algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_apply, algebraMap_eq]
        change (isRelBind p (depA r n) K (C c)).coeff 0 ∉ q
        rwa [hcop, coeff_zero_C]
      · rw [MvPolynomial.mem_support_iff, coeff_zero_C]
        exact hc.ne_zero
    · intro a f ha hf ih hfaAux hdivAux
      obtain ⟨I₂, hI₂, a₂, ha₂, hle₂⟩ := ih ha ((dvd_mul_left a f).trans hdivAux)
      obtain ⟨a₁, ha₁, hUnivGtGood⟩ := hcon f hf.irreducible ((dvd_mul_right f a).trans hdivAux)
      unfold Ar40 at hUnivGtGood
      push Not at hUnivGtGood
      obtain ⟨I₁, hle₁, hI₁⟩ := hUnivGtGood
      rw [← suppIff8] at hI₁
      obtain ⟨c, hc, hcle⟩ := (ext _ _ w _ _ I₁ hI₁ I₂ hI₂).1
      obtain ⟨c', hc', hAlgMapEqBy8⟩ := (ext _ _ w _ _ a₁ ha₁ a₂ ha₂).2
      refine ⟨c, by rwa [map_mul], c', hc', ?_⟩
      rw [hw, hw] at hle₁ hle₂ ⊢
      have h:(weight w a₁+weight w a₂)/(p:ℝ) ≤ weight w c'/p := by gcongr
      rw [add_div] at h
      linarith
  obtain ⟨I, hI, a, ha, hle⟩ := key R hR dvd_rfl
  have hda:idlEqP p 1 a ≤ p*θ := ((mem_restrictSupport_iff K).1 hdegAux) ha
  have hθ:idlEqP p 1 I ≤ θ := by
    calc idlEqP p 1 I ≤ idlEqP p 1 a/p := hle
      _ ≤ p*θ/p := by gcongr
      _ = θ := by field_simp
  exact (suppIff8 q R I).1 hI (hind I hθ)
end Arithmetic.WittVan
end
end
