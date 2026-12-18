import Conjectures.Goldbach.AlreadRationalRadical.BinaryFormCoordinates
import Conjectures.Goldbach.AlreadRationalRadical.ChartPolynomialIdeals

/-! 用带参数的格元素表示相邻截面的并交，通过有限族逼近目标子模。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M84136 -/
section
open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR
/-- PreTag含N及zero -/
structure PreTag (C R:Type) [Preorder C] [Preorder R] where
  N: ∀ {ι κ:Type} [Fintype ι] [Fintype κ], (κ → R) → (ι → C) → Matrix κ ι ℚ → ℝ≥0
  zero: ∀ {ι κ} [Fintype ι] [Fintype κ] (b:κ → R) (a:ι → C), N b a 0 = 0
  col: ∀ {ι ι' κ} [Fintype ι] [Fintype ι'] [Fintype κ] (b:κ → R) (a:ι → C) (a':ι' → C)
    (t:Matrix κ ι ℚ) (q:Matrix ι ι' ℚ), (∀ i i', q i i' ≠ 0 → a' i' ≤ a i) → N b a' (t*q) ≤ N b a t
  row: ∀ {ι κ κ'} [Fintype ι] [Fintype κ] [Fintype κ'] (b:κ → R) (b':κ' → R) (a:ι → C)
    (t:Matrix κ ι ℚ) (p:Matrix κ' κ ℚ), (∀ k' k, p k' k ≠ 0 → b k ≤ b' k') → N b' a (p*t) ≤ N b a t
  block: ∀ {ι ι' κ κ'} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] (b:κ → R) (b':κ' → R)
    (a:ι → C) (a':ι' → C) (t:Matrix κ ι ℚ) (t':Matrix κ' ι' ℚ) (w:Matrix κ ι' ℚ),
    N (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t 0 0 t') = N b a t+N b' a' t' ∧
    N b a t+N b' a' t' ≤ N (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t w 0 t')
/-- Tag含c及h -/
structure Tag (C:Type) where
  c:C
  h:ℝ
/-- 分情形得x=y -/
theorem Tag.ext {C:Type} {x y:Tag C} (hc:x.c = y.c) (hh:x.h = y.h):x = y := by
  cases x; cases y; cases hc; cases hh; rfl
/-- 为Tag C给出Preorder -/
instance (C:Type):Preorder (Tag C) where
  le a b := a.c = b.c ∧ a.h ≤ b.h
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
/-- 以a.c为首项构造up -/
def Tag.up {C:Type} (c:ℝ) (a:Tag C):Tag C := ⟨a.c, a.h+c⟩
/-- 以a.c为首项构造exAlgClos -/
def Tag.exAlgClos {C:Type} (a:Tag C):Tag C := ⟨a.c, -a.h⟩
/-- 以f a.c为首项构造map -/
def Tag.map {C C':Type} (f:C → C') (a:Tag C):Tag C' := ⟨f a.c, a.h⟩
/-- 以(a.c为首项构造mul -/
def Tag.mul {C C':Type} (a:Tag C) (a':Tag C'):Tag (C × C') := ⟨(a.c, a'.c), a.h+a'.h⟩
/-- 取值为PreTag (Tag C) (Tag R) -/
abbrev CardMono (C R:Type):Type 1 := PreTag (Tag C) (Tag R)
namespace PreTag
variable {C R C' R':Type}
/-- 由a和h构造pull -/
def pull [Preorder C] [Preorder R] [Preorder C'] [Preorder R'] (r:PreTag C R) (f:C' →o C) (g:R' →o R) :
    PreTag C' R' where
  N b a := r.N (g ∘ b) (f ∘ a)
  zero _ _ := r.zero _ _
  col _ _ _ t q h := r.col _ _ _ t q fun i i' e => f.mono (h i i' e)
  row _ _ _ t p h := r.row _ _ _ t p fun k k' e => g.mono (h k k' e)
  block b b' a a' t t' w := by
    rw [Sum.comp_elim, Sum.comp_elim]; exact r.block _ _ _ _ t t' w
/-- 由r.N构造ackMem -/
def ackMem [Preorder C] [Preorder R] (r:PreTag C R) (b:R) (a:C):ℝ :=
  r.N (fun _:Unit => b) (fun _:Unit => a) 1
/-- 由r.N构造mat112 -/
def mat112 [Preorder C] [Preorder R] (r:PreTag C R) {ι κ:Type} [Fintype ι] [Fintype κ] (b:κ → R) (a:ι → C) :
    ℝ := r.N b a fun _ _ => 1
/-- 化简比较r.N的取值 -/
private theorem elimBd10 [Preorder C] [Preorder R] (r:PreTag C R) {ι ι' κ κ':Type} [Fintype ι] [Fintype ι']
    [Fintype κ] [Fintype κ'] (b:κ → R) (b':κ' → R) (a:ι → C) (a':ι' → C) (t:Matrix κ ι ℚ)
    (t':Matrix κ' ι' ℚ) (w:Matrix κ' ι ℚ) :
    r.N (Sum.elim b' b) (Sum.elim a' a) (Matrix.fromBlocks t' w 0 t) ≤
      r.N (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks t 0 w t') := by
  classical
  have e:Matrix.fromBlocks t' w 0 t =
      (Matrix.fromBlocks 0 1 1 0:Matrix (κ' ⊕ κ) (κ ⊕ κ') ℚ) *
        (Matrix.fromBlocks t 0 w t'*(Matrix.fromBlocks 0 1 1 0:Matrix (ι ⊕ ι') (ι' ⊕ ι) ℚ)) := by
    simp [Matrix.fromBlocks_multiply]
  rw [e]
  refine (r.row (Sum.elim b b') _ _ _ _ ?_).trans (r.col _ _ _ _ _ ?_)
  · rintro (k | k) (k' | k') h <;> simp_all [Matrix.one_apply]
  · rintro (k | k) (k' | k') h <;> simp_all [Matrix.one_apply]
/-- 推出b.exAlgClos≤a.exAlgClos -/
private theorem rootNegLeNegLe {a b:Tag C} (h:a ≤ b):b.exAlgClos ≤ a.exAlgClos := ⟨h.1.symm, neg_le_neg h.2⟩
/-- 选取r实现r'.N b a m等式 -/
theorem tagE8 (r:CardMono C R): ∃ r':CardMono R C, ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (b:κ → Tag C)
    (a:ι → Tag R) (m:Matrix κ ι ℚ), r'.N b a m = r.N (Tag.exAlgClos ∘ a) (Tag.exAlgClos ∘ b) m.transpose := by
  refine ⟨{ N b a m := r.N (Tag.exAlgClos ∘ a) (Tag.exAlgClos ∘ b) m.transpose
            zero _ _ := r.zero _ _
            col b a a' t q h := ?_
            row b b' a t p h := ?_
            block b b' a a' t t' w := ?_ }, fun _ _ _ => rfl⟩
  · rw [Matrix.transpose_mul]
    exact r.row _ _ _ _ _ fun i' i e => rootNegLeNegLe (h i i' e)
  · rw [Matrix.transpose_mul]
    exact r.col _ _ _ _ _ fun k k' e => rootNegLeNegLe (h k' k e)
  · simp only [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Sum.comp_elim]
    refine ⟨(r.block _ _ _ _ _ _ 0).1, ?_⟩
    rw [add_comm]
    exact (r.block _ _ _ _ _ _ w.transpose).2.trans (r.elimBd10 _ _ _ _ _ _ _)
/-- 取matGroup为r.tagE8.choose -/
def matGroup (r:CardMono C R):CardMono R C := r.tagE8.choose
/-- 核对r.matGroup.N b a m与N相等 -/
theorem tagE (r:CardMono C R) {ι κ:Type} [Fintype ι] [Fintype κ] (b:κ → Tag C) (a:ι → Tag R)
    (m:Matrix κ ι ℚ):r.matGroup.N b a m = r.N (Tag.exAlgClos ∘ a) (Tag.exAlgClos ∘ b) m.transpose :=
  r.tagE8.choose_spec b a m
/-- 要求LocSm2含col及row -/
structure LocSm2 (r:CardMono C R):Prop where
  col: ∀ {ι κ} [Fintype ι] [Fintype κ] (b:κ → Tag R) (a:ι → Tag C) (m:Matrix κ ι ℚ) (c:ℝ),
    (r.N b (Tag.up c ∘ a) m:ℝ) = Real.exp c*r.N b a m
  row: ∀ {ι κ} [Fintype ι] [Fintype κ] (b:κ → Tag R) (a:ι → Tag C) (m:Matrix κ ι ℚ) (c:ℝ),
    (r.N (Tag.up c ∘ b) a m:ℝ) = Real.exp (-c)*r.N b a m
/-- 高斯模型中比较r.N的取值 -/
def TagMat (r:CardMono C R) (u u₀:C):Prop :=
  ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (b:κ → Tag R) (a:ι → Tag C) (m:Matrix κ (Option ι) ℚ) (h:ℝ),
    r.N b (fun o => o.elim ⟨u, h⟩ a) m ≤ r.N b (fun o => o.elim ⟨u₀, h⟩ a) m
/-- 高斯模型中比较r.N的取值 -/
def TagMat2 (r:CardMono C R) (τ t₀:R):Prop :=
  ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (b:κ → Tag R) (a:ι → Tag C) (m:Matrix (Option κ) ι ℚ) (h:ℝ),
    r.N (fun o => o.elim ⟨τ, h⟩ b) a m ≤ r.N (fun o => o.elim ⟨t₀, h⟩ b) a m
end PreTag
section subFinrank
variable {M:SMS.{0} ℚ} {ι κ μ:Type} [Fintype ι] [Fintype κ] [Fintype μ]
/-- 用上确界定义detNeZero2 -/
def detNeZero2 (q:Matrix μ ι ℚ) (U:ι → M.Sub Unit):M.Sub μ := univ.sup fun i => SMS.Sub.colImage (fun m => q m i) (U i)
/-- 用下确界定义mvPIffEval -/
def mvPIffEval (p:Matrix κ μ ℚ) (K:κ → M.Sub Unit):M.Sub μ := univ.inf fun k => (K k).comap fun _ m => p k m
end subFinrank
/-- MonTag含M及U -/
structure MonTag {C R:Type} [Preorder C] [Preorder R] (r:PreTag C R) where
  M:CMS.{0} ℚ
  U:C → M.toSMS.Sub Unit
  K:R → M.toSMS.Sub Unit
  monotone7:Monotone U
  monotone10:Monotone K
  rel_eq: ∀ {ι κ μ:Type} [Fintype ι] [Fintype κ] [Fintype μ] (a:ι → C) (b:κ → R)
    (p:Matrix κ μ ℚ) (q:Matrix μ ι ℚ), M.rel (detNeZero2 q (U ∘ a)) (mvPIffEval p (K ∘ b)) = r.N b a (p*q)
namespace MonTag
variable {C R C' R':Type} [Preorder C] [Preorder R] [Preorder C'] [Preorder R'] {r r':PreTag C R}
/-- 取Sub为ρ.M.toSMS.Sub ι -/
abbrev Sub (ρ:MonTag r) (ι:Type) := ρ.M.toSMS.Sub ι
/-- 以映射复合构造pull -/
def pull (ρ:MonTag r) (f:C' →o C) (g:R' →o R):MonTag (r.pull f g) where
  M := ρ.M
  U := ρ.U ∘ f
  K := ρ.K ∘ g
  monotone7 := ρ.monotone7.comp f.mono
  monotone10 := ρ.monotone10.comp g.mono
  rel_eq a b p q := ρ.rel_eq (f ∘ a) (g ∘ b) p q
/-- 取low为univ.inf (ρ.K∘b) -/
def low (ρ:MonTag r) {κ:Type} [Fintype κ] (b:κ → R):ρ.Sub Unit := univ.inf (ρ.K ∘ b)
/-- 取high为univ.sup (ρ.U∘a) -/
def high (ρ:MonTag r) {ι:Type} [Fintype ι] (a:ι → C):ρ.Sub Unit := univ.sup (ρ.U ∘ a)
/-- 规定SubInfCases的归纳类型 -/
inductive SubInfCases (ρ:MonTag r) (ρ':MonTag r') {infPlace:Type} [Fintype infPlace] (b₀:infPlace → R) :
    ∀ (ι:Type) [Fintype ι], ρ.Sub ι → ρ'.Sub ι → Prop
  | basic {ι κ ν μ:Type} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype μ] (a:ι → C) (b:κ → R)
      (q:Matrix ν ι ℚ) (p:Matrix κ ν ℚ) (m:Matrix μ ν ℚ) :
      SubInfCases ρ ρ' b₀ μ ((detNeZero2 q (ρ.U ∘ a) ⊓ mvPIffEval p (ρ.K ∘ b)).map m ⊔ (ρ.low b₀).pow μ)
        ((detNeZero2 q (ρ'.U ∘ a) ⊓ mvPIffEval p (ρ'.K ∘ b)).map m ⊔ (ρ'.low b₀).pow μ)
  | sup {ι:Type} [Fintype ι] {A B A' B'}:SubInfCases ρ ρ' b₀ ι A A' → SubInfCases ρ ρ' b₀ ι B B' →
      SubInfCases ρ ρ' b₀ ι (A ⊔ B) (A' ⊔ B')
  | inf {ι:Type} [Fintype ι] {A B A' B'}:SubInfCases ρ ρ' b₀ ι A A' → SubInfCases ρ ρ' b₀ ι B B' →
      SubInfCases ρ ρ' b₀ ι (A ⊓ B) (A' ⊓ B')
  | map {ι κ:Type} [Fintype ι] [Fintype κ] (t:Matrix κ ι ℚ) {A A'}:SubInfCases ρ ρ' b₀ ι A A' →
      SubInfCases ρ ρ' b₀ κ (A.map t ⊔ (ρ.low b₀).pow κ) (A'.map t ⊔ (ρ'.low b₀).pow κ)
  | comap {ι κ:Type} [Fintype ι] [Fintype κ] (t:Matrix κ ι ℚ) {A A' B B'}:SubInfCases ρ ρ' b₀ ι A A' →
      SubInfCases ρ ρ' b₀ κ B B' → SubInfCases ρ ρ' b₀ ι (A ⊓ B.comap t) (A' ⊓ B'.comap t)
  | lim {ι:Type} [Fintype ι] {A:ℕ → ρ.Sub ι} {A':ℕ → ρ'.Sub ι} {B B'}:(∀ n, SubInfCases ρ ρ' b₀ ι (A n) (A' n)) →
      Tendsto (fun n => ρ.M.rel (A n) B+ρ.M.rel B (A n)) atTop (𝓝 0) →
      Tendsto (fun n => ρ'.M.rel (A' n) B'+ρ'.M.rel B' (A' n)) atTop (𝓝 0) → SubInfCases ρ ρ' b₀ ι B B'
open Classical in
/-- 按条件分段定义evRange -/
def evRange {C R:Type} {r:CardMono C R} (ρ:MonTag r) (k₀:Tag R) (γ:ℝ → C) (c b:ℝ):ρ.Sub Unit :=
  if h: ∃ G, IsGLB {A | ∃ y ≥ (0:ℝ), A = ρ.U ⟨γ y, c-y*b⟩ ⊔ ρ.K k₀} G then h.choose else ⊤
end MonTag
end APF.FlatR
end
end

/- P.M28216 -/
section
open Finset Matrix
noncomputable section
namespace APF.FlatR.InfPre
open SMS SMS.Sub
variable {M:SMS.{0} ℚ} {ι ι' κ κ' μ μ':Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [Fintype μ] [Fintype μ']
/-- 属于(mvPIffEval p K).1的判据 -/
theorem subIff7 {p:Matrix κ μ ℚ} {K:κ → M.Sub Unit} {x} :
    x ∈ (mvPIffEval p K).1 ↔ ∀ k, (fun _ => arAct M.W p x k) ∈ (K k).1 := by
  simp only [mvPIffEval, infIff, mem_univ, forall_true_left]
  rfl
/-- 将mvPIffEval化为交 -/
theorem matE195 (p:Matrix κ μ ℚ) (p':Matrix κ' μ ℚ) (K:κ → M.Sub Unit) (K':κ' → M.Sub Unit) :
    mvPIffEval (fromRows p p') (Sum.elim K K') = mvPIffEval p K ⊓ mvPIffEval p' K' :=
  aEqB fun x => by simp only [subIff7, Sub.iffIff, arEqElim, Sum.forall, Sum.elim_inl, Sum.elim_inr]
/-- 把mvPIffEval化为直和 -/
theorem fromEqSubmodules3 (p:Matrix κ μ ℚ) (p':Matrix κ' μ' ℚ) (K:κ → M.Sub Unit) (K':κ' → M.Sub Unit) :
    mvPIffEval (fromBlocks p 0 0 p') (Sum.elim K K') = (mvPIffEval p K).directSum (mvPIffEval p' K') :=
  aEqB fun x => by
    simp only [subIff7, dirIffInl, arEqElim2, arEqZero, add_zero, zero_add, Sum.forall, Sum.elim_inl,
      Sum.elim_inr]
/-- 化简得mvPIffEval p K=⊤ -/
theorem top7 [IsEmpty κ] (p:Matrix κ μ ℚ) (K:κ → M.Sub Unit):mvPIffEval p K = ⊤ := by simp [mvPIffEval]
/-- 按定义，把逆像化为mvPIffEval -/
theorem univInf (m:Matrix μ' μ ℚ) (K:κ → M.Sub Unit) :
    ((univ.inf K).pow μ').comap m = mvPIffEval (m.submatrix Prod.fst id) (K ∘ (Prod.snd:μ' × κ → κ)) :=
  aEqB fun x => by
    simp only [subIff7, sysActIff, Sub.evalSm3, infIff, mem_univ, forall_true_left, Prod.forall]
    rfl
/-- 将mvPIffEval值化为univ.inf K -/
theorem matEqUniv2 (K:κ → M.Sub Unit):mvPIffEval (of fun _ (_:Unit) => 1) K = univ.inf K :=
  inf_congr rfl fun k _ => by
    have:(fun (_:Unit) (_:Unit) => (1:ℚ)) = (1:Matrix Unit Unit ℚ) := by ext; simp
    exact (congrArg (comap · (K k)) this).trans (comapIffVal4 _)
/-- 将detNeZero2值化为univ.sup U -/
theorem matEqUniv (U:ι → M.Sub Unit):detNeZero2 (of fun (_:Unit) _ => 1) U = univ.sup U :=
  sup_congr rfl fun k _ => by
    have:(of fun (_:Unit) (_:Unit) => (1:ℚ)) = (1:Matrix Unit Unit ℚ) := by ext; simp
    exact (congrArg (Sub.map · (U k)) this).trans (Sub.matEqS _)
/-- 把映射化为detNeZero2 -/
theorem mul217 (p:Matrix κ μ ℚ) (q:Matrix μ ι ℚ) (U:ι → M.Sub Unit):(detNeZero2 q U).map p = detNeZero2 (p*q) U := by
  unfold detNeZero2
  rw [apply_sup_eq_sup_comp (Sub.map p) (Sub.subSubmodules p) (Sub.subEqBot2 p)]
  exact sup_congr rfl fun i _ => Sub.hIdL p _ (U i)
/-- 将detNeZero2化为并 -/
theorem mat68 (q:Matrix μ ι ℚ) (q':Matrix μ ι' ℚ) (U:ι → M.Sub Unit) (U':ι' → M.Sub Unit) :
    detNeZero2 (fromCols q q') (Sum.elim U U') = detNeZero2 q U ⊔ detNeZero2 q' U' := by
  unfold detNeZero2
  rw [← univ_disjSum_univ, sup_disjSum]
  rfl
/-- 把detNeZero2化为直和 -/
theorem fromEqSubmodules (q:Matrix μ ι ℚ) (q':Matrix μ' ι' ℚ) (U:ι → M.Sub Unit) (U':ι' → M.Sub Unit) :
    detNeZero2 (fromBlocks q 0 0 q') (Sum.elim U U') = (detNeZero2 q U).directSum (detNeZero2 q' U') := by
  classical
  have h := directSumSubmsId (fromRows 1 0:Matrix (μ ⊕ μ') μ ℚ) (fromRows 0 1:Matrix (μ ⊕ μ') μ' ℚ)
    (detNeZero2 q U) (detNeZero2 q' U')
  rw [fromCols_fromRows_eq_fromBlocks, fromBlocks_one, Sub.matEqS, mul217, mul217] at h
  rw [h, ← mat68, fromRows_mul, fromRows_mul, fromCols_fromRows_eq_fromBlocks]
  simp
/-- 用交与并展开交 -/
theorem comapEqSum {ν ν':Type} [Fintype ν] [Fintype ν'] (t:Matrix κ ι ℚ) (X:M.Sub ν) (X':M.Sub ν')
    (m:Matrix ι ν ℚ) (m':Matrix κ ν' ℚ) (L:M.Sub Unit) :
    (X.map m ⊔ L.pow ι) ⊓ (X'.map m' ⊔ L.pow κ).comap t =
      (X.directSum X' ⊓ (L.pow κ).comap (fromCols (t*m) (-m'))).map (fromCols m 0) ⊔ L.pow ι := by
  have hEvalEqBy: ∀ {l}, l ∈ (L.pow ι).1 → arAct M.W t l ∈ (L.pow κ).1 := fun hl => arMemLe t L ⟨_, hl, rfl⟩
  refine aEqB fun x => ⟨fun ⟨h, h'⟩ => ?_, fun h => ?_⟩
  · obtain ⟨_, ⟨y, hy, rfl⟩, l, hl, rfl⟩ := addIff3.1 h
    obtain ⟨_, ⟨y', hy', rfl⟩, l', hl', e⟩ := addIff3.1 (sysActIff.1 h')
    refine addIff3.2 ⟨_, ⟨Sum.elim y y', ⟨⟨hy, hy'⟩, sysActIff.2 ?_⟩, rfl⟩, l, hl, by simp [arAct6]⟩
    have:arAct M.W (fromCols (t*m) (-m')) (Sum.elim y y') = l'-arAct M.W t l := by
      rw [map_add] at e
      simp only [arAct6, arActE, arAct11, Sum.elim_inl, Sum.elim_inr]
      linear_combination (norm := abel) -e
    exact this ▸ (L.pow κ).1.sub_mem hl' (hEvalEqBy hl)
  · obtain ⟨_, ⟨z, ⟨hz₀, hz⟩, rfl⟩, l, hl, rfl⟩ := addIff3.1 h
    obtain ⟨hy, hy'⟩ := dirIffInl.1 hz₀
    refine ⟨addIff3.2 ⟨_, ⟨_, hy, rfl⟩, l, hl, by simp [arAct6]⟩, sysActIff.2 <|
      addIff3.2 ⟨_, ⟨_, hy', rfl⟩, _, (L.pow κ).1.add_mem (sysActIff.1 hz) (hEvalEqBy hl), ?_⟩⟩
    simp only [arAct6, arActE, arAct11, arEqZero, map_add, add_zero]
    abel
end APF.FlatR.InfPre
end
end

/- P.M14708 -/
section
open Finset Matrix
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR.InfPre
open SMS SMS.Sub
variable {C R:Type} [Preorder C] [Preorder R] {r r':PreTag C R}
  {ι κ κ' μ ν ν' infPlace:Type} [Fintype ι] [Fintype κ] [Fintype κ'] [Fintype μ] [Fintype ν] [Fintype ν'] [Fintype infPlace]
section one
variable (ρ:MonTag r)
/-- 用外延性，把ρ.M.rel化为r.N -/
theorem relEqReal7 (a:ι → C) (b:κ → R):ρ.M.rel (ρ.high a) (ρ.low b) = r.N b a fun _ _ => 1 := by
  rw [MonTag.high, MonTag.low, ← matEqUniv, ← matEqUniv2, ρ.rel_eq]
  congr 2
  ext k i
  simp [Matrix.mul_apply]
/-- 用外延性，把ρ.M.rel化为r.N -/
theorem relEqReal3 (a:C) (b:R):ρ.M.rel (ρ.U a) (ρ.K b) = r.N (fun _:Unit => b) (fun _:Unit => a) 1 := by
  have h := relEqReal7 ρ (fun _:Unit => a) fun _:Unit => b
  have one:(fun (_:Unit) (_:Unit) => (1:ℚ)) = (1:Matrix Unit Unit ℚ) := by ext; simp
  simpa [MonTag.high, MonTag.low, one] using h
/-- 将M.rel化为和 -/
theorem rel61 {M:MSys.{0} ℚ} (X P P':M.toSMS.Sub ι) :
    M.rel X (P ⊓ P') = M.rel X P+M.rel (X ⊓ P) P' := by
  rw [← M.rel_inf, ← inf_assoc, M.rel_add (inf_le_left:X ⊓ P ⊓ P' ≤ X ⊓ P) inf_le_left, M.rel_inf, M.rel_inf]
/-- 将和写作r.N值 -/
theorem relEqElim (a:ι → C) (b:κ → R) (b':κ' → R) (q:Matrix ν ι ℚ) (p:Matrix κ ν ℚ) (p':Matrix κ' ν ℚ) :
    r.N b a (p*q)+ρ.M.rel (detNeZero2 q (ρ.U ∘ a) ⊓ mvPIffEval p (ρ.K ∘ b)) (mvPIffEval p' (ρ.K ∘ b')) =
      r.N (Sum.elim b b') a (fromRows p p'*q) := by
  rw [← ρ.rel_eq, ← ρ.rel_eq, Sum.comp_elim, matE195, rel61]
/-- 把逆像化为mvPIffEval -/
theorem lowSm (b₀:infPlace → R) (m:Matrix μ ν ℚ) :
    ((ρ.low b₀).pow μ).comap m = mvPIffEval (m.submatrix Prod.fst id) (ρ.K ∘ b₀ ∘ (Prod.snd:μ × infPlace → infPlace)) :=
  univInf m _
end one
variable (ρ:MonTag r) (ρ':MonTag r') (b₀:infPlace → R)
/-- 规定SubMatEqCases的归纳类型 -/
inductive SubMatEqCases:ρ.Sub ν → ρ'.Sub ν → Prop
  | mk {ι κ:Type} [Fintype ι] [Fintype κ] (a:ι → C) (b:κ → R) (q:Matrix ν ι ℚ) (p:Matrix κ ν ℚ) :
      SubMatEqCases (detNeZero2 q (ρ.U ∘ a) ⊓ mvPIffEval p (ρ.K ∘ b)) (detNeZero2 q (ρ'.U ∘ a) ⊓ mvPIffEval p (ρ'.K ∘ b))
/-- 规定SubEqCases的归纳类型 -/
inductive SubEqCases:ρ.Sub μ → ρ'.Sub μ → Prop
  | mk {ν:Type} [Fintype ν] {X:ρ.Sub ν} {X':ρ'.Sub ν} (h:SubMatEqCases ρ ρ' X X') (m:Matrix μ ν ℚ) :
      SubEqCases (X.map m ⊔ (ρ.low b₀).pow μ) (X'.map m ⊔ (ρ'.low b₀).pow μ)
variable {ρ ρ' b₀}
/-- 取直和保持SubMatEqCases -/
theorem SubMatEqCases.dirSubmodules {X:ρ.Sub ν} {X':ρ'.Sub ν} {Y:ρ.Sub ν'} {Y':ρ'.Sub ν'} (h:SubMatEqCases ρ ρ' X X')
    (h':SubMatEqCases ρ ρ' Y Y'):SubMatEqCases ρ ρ' (X.directSum Y) (X'.directSum Y') := by
  obtain ⟨a, b, q, p⟩ := h
  obtain ⟨a', b', q', p'⟩ := h'
  simpa only [Sum.comp_elim, fromEqSubmodules, fromEqSubmodules3, dirSubmodules3] using
    SubMatEqCases.mk (ρ := ρ) (ρ' := ρ') (Sum.elim a a') (Sum.elim b b') (fromBlocks q 0 0 q') (fromBlocks p 0 0 p')
/-- 化简传递SubMatEqCases条件 -/
theorem SubMatEqCases.compInfAssoc {X:ρ.Sub ν} {X':ρ'.Sub ν} (h:SubMatEqCases ρ ρ' X X') (b':κ → R) (p':Matrix κ ν ℚ) :
    SubMatEqCases ρ ρ' (X ⊓ mvPIffEval p' (ρ.K ∘ b')) (X' ⊓ mvPIffEval p' (ρ'.K ∘ b')) := by
  obtain ⟨a, b, q, p⟩ := h
  simpa only [Sum.comp_elim, matE195, inf_assoc] using
    SubMatEqCases.mk (ρ := ρ) (ρ' := ρ') a (Sum.elim b b') q (fromRows p p')
namespace SubEqCases
variable {A B:ρ.Sub ι} {A' B':ρ'.Sub ι}
/-- 化简传递SubEqCases条件 -/
theorem smEqTop (hA:SubEqCases ρ ρ' b₀ A A') (hB:SubEqCases ρ ρ' b₀ B B'):SubEqCases ρ ρ' b₀ (A ⊔ B) (A' ⊔ B') := by
  obtain ⟨h, m⟩ := hA
  obtain ⟨h', m'⟩ := hB
  simpa only [directSumSubmsId, ← sup_sup_distrib_right] using SubEqCases.mk (b₀ := b₀) (h.dirSubmodules h') (fromCols m m')
/-- 化简证映射保持SubEqCases -/
theorem map (t:Matrix κ ι ℚ) (hA:SubEqCases ρ ρ' b₀ A A') :
    SubEqCases ρ ρ' b₀ (A.map t ⊔ (ρ.low b₀).pow κ) (A'.map t ⊔ (ρ'.low b₀).pow κ) := by
  obtain ⟨h, m⟩ := hA
  simpa only [Sub.subSubmodules, Sub.hIdL, sup_assoc, sup_eq_right.2 (arMemLe t _)] using
    SubEqCases.mk (b₀ := b₀) h (t*m)
/-- 取逆像保持SubEqCases -/
theorem comapSm (t:Matrix κ ι ℚ) {B:ρ.Sub κ} {B':ρ'.Sub κ} (hA:SubEqCases ρ ρ' b₀ A A')
    (hB:SubEqCases ρ ρ' b₀ B B'):SubEqCases ρ ρ' b₀ (A ⊓ B.comap t) (A' ⊓ B'.comap t) := by
  obtain ⟨h, m⟩ := hA
  obtain ⟨h', m'⟩ := hB
  rw [comapEqSum, comapEqSum, lowSm, lowSm]
  exact .mk ((h.dirSubmodules h').compInfAssoc _ _) _
/-- 化简传递SubEqCases条件 -/
theorem degLeN (hA:SubEqCases ρ ρ' b₀ A A') (hB:SubEqCases ρ ρ' b₀ B B'):SubEqCases ρ ρ' b₀ (A ⊓ B) (A' ⊓ B') := by
  classical
  simpa only [comapIffVal4] using hA.comapSm 1 hB
/-- 构造lowBd的见证 -/
theorem lowBd (hA:SubEqCases ρ ρ' b₀ A A'):(ρ.low b₀).pow ι ≤ A ∧ (ρ'.low b₀).pow ι ≤ A' := by
  obtain ⟨h, m⟩ := hA
  exact ⟨le_sup_right, le_sup_right⟩
end SubEqCases
/-- 高斯模型中rel与∞不等 -/
theorem SubMatEqCases.relNe {X:ρ.Sub ν} {X':ρ'.Sub ν} (h:SubMatEqCases ρ ρ' X X') (b':κ → R) (p':Matrix κ ν ℚ) :
    ρ.M.rel X (mvPIffEval p' (ρ.K ∘ b')) ≠ ∞ := by
  obtain ⟨a, b, q, p⟩ := h
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top (le_add_self.trans (relEqElim ρ a b b' q p p').le)
/-- 改写证ρ.M.rel与∞不等 -/
theorem SubEqCases.relNe {A:ρ.Sub ι} {A':ρ'.Sub ι} (h:SubEqCases ρ ρ' b₀ A A') :
    ρ.M.rel A ((ρ.low b₀).pow ι) ≠ ∞ := by
  obtain ⟨h, m⟩ := h
  rw [ρ.M.rel_map, lowSm]
  exact h.relNe _ _
variable {c:ℝ≥0} (hN: ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (b:κ → R) (a:ι → C) (m:Matrix κ ι ℚ),
  r'.N b a m = c*r.N b a m)
include hN
/-- 将ρ'.M.rel化为积 -/
theorem SubMatEqCases.ideal5 {X:ρ.Sub ν} {X':ρ'.Sub ν} (h:SubMatEqCases ρ ρ' X X') (b':κ → R) (p':Matrix κ ν ℚ) :
    ρ'.M.rel X' (mvPIffEval p' (ρ'.K ∘ b')) = c*ρ.M.rel X (mvPIffEval p' (ρ.K ∘ b')) := by
  obtain ⟨a, b, q, p⟩ := h
  refine (ENNReal.add_right_inj (ENNReal.coe_ne_top (r := r'.N b a (p*q)))).1 ?_
  rw [relEqElim, hN, hN, ENNReal.coe_mul, ENNReal.coe_mul, ← mul_add, relEqElim]
/-- 将ρ'.M.rel化为积 -/
theorem SubEqCases.rel94 {A:ρ.Sub ι} {A':ρ'.Sub ι} (h:SubEqCases ρ ρ' b₀ A A') :
    ρ'.M.rel A' ((ρ'.low b₀).pow ι) = c*ρ.M.rel A ((ρ.low b₀).pow ι) := by
  obtain ⟨h, m⟩ := h
  rw [ρ.M.rel_map, ρ'.M.rel_map, lowSm, lowSm]
  exact h.ideal5 hN _ _
/-- 推出ρ'.M.rel A' B'=c*ρ.M.rel A B -/
theorem SubEqCases.ideal5 {A B:ρ.Sub ι} {A' B':ρ'.Sub ι} (hA:SubEqCases ρ ρ' b₀ A A') (hB:SubEqCases ρ ρ' b₀ B B') :
    ρ'.M.rel A' B' = c*ρ.M.rel A B := by
  have h := (hA.smEqTop hB).rel94 hN
  rw [ρ.M.rel_add hB.lowBd.1 le_sup_right, ρ'.M.rel_add hB.lowBd.2 le_sup_right, hB.rel94 hN, mul_add,
    ρ.M.relE, ρ'.M.relE] at h
  exact (ENNReal.add_left_inj (ENNReal.mul_ne_top ENNReal.coe_ne_top hB.relNe)).1 h
end APF.FlatR.InfPre
end
end

/- P.M28002 -/
section
open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR.InfPre
open SMS SMS.Sub MonTag
variable {C R:Type} {r r':CardMono C R} (ρ:MonTag r) {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 推出ρ.U (a i)≤ρ.high a -/
theorem leSupUnivLe4 (a:ι → Tag C) (i:ι):ρ.U (a i) ≤ ρ.high a := le_sup (f := ρ.U ∘ a) (mem_univ i)
/-- 推出ρ.low b≤ρ.K (b k) -/
theorem lowBd (b:κ → Tag R) (k:κ):ρ.low b ≤ ρ.K (b k) := inf_le (f := ρ.K ∘ b) (mem_univ k)
/-- 双向比较，将ρ.high化为并 -/
theorem elimE51 (x:Tag C) (a:ι → Tag C):ρ.high (fun o:Option ι => o.elim x a) = ρ.U x ⊔ ρ.high a := by
  refine le_antisymm (Finset.sup_le ?_) (sup_le (leSupUnivLe4 ρ (fun o:Option ι => o.elim x a) none)
    (Finset.sup_le fun i _ => leSupUnivLe4 ρ (fun o:Option ι => o.elim x a) (some i)))
  rintro (_ | i) -
  exacts [le_sup_left, le_sup_of_le_right (leSupUnivLe4 ρ a i)]
/-- 双向比较，将ρ.low化为交 -/
theorem low16 (x:Tag R) (b:κ → Tag R):ρ.low (fun o:Option κ => o.elim x b) = ρ.K x ⊓ ρ.low b := by
  refine le_antisymm (le_inf (lowBd ρ (fun o:Option κ => o.elim x b) none)
    (Finset.le_inf fun k _ => lowBd ρ (fun o:Option κ => o.elim x b) (some k))) (Finset.le_inf ?_)
  rintro (_ | k) -
  exacts [inf_le_left, inf_le_of_right_le (lowBd ρ b k)]
/-- 将high值化为ρ.U x -/
theorem lowTagGt (x:Tag C):ρ.high (fun _:Unit => x) = ρ.U x := by simp [high]
/-- 将low值化为ρ.K x -/
theorem low4 (x:Tag R):ρ.low (fun _:Unit => x) = ρ.K x := by simp [low]
/-- 用并控制ρ.U -/
theorem lowBd2 {u u₀:C} (h:r.TagMat u u₀) (c:ℝ) (b:κ → Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b := by
  have le := ENNReal.coe_le_coe.2 (h b (fun _:Unit => ⟨u₀, c⟩) (fun _ _ => 1) c)
  rw [← relEqReal7 ρ, ← relEqReal7 ρ, elimE51, elimE51, lowTagGt, sup_idem] at le
  have fin:ρ.M.rel (ρ.U ⟨u₀, c⟩) (ρ.low b) ≠ ∞ := by
    rw [← lowTagGt, relEqReal7]; exact ENNReal.coe_ne_top
  rw [← ρ.M.relE, sup_assoc, ρ.M.rel_add (le_sup_right:_ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b) le_sup_right,
    ρ.M.relE, ρ.M.relE] at le
  exact ρ.M.strict (le_zero_iff.1 ((ENNReal.add_le_add_iff_right fin).1 (le.trans_eq (zero_add _).symm)))
/-- 用ρ.K控制交 -/
theorem tagIsGLBLe {τ t₀:R} (h:r.TagMat2 τ t₀) (c:ℝ) (a:ι → Tag C) :
    ρ.K ⟨t₀, c⟩ ⊓ ρ.high a ≤ ρ.K ⟨τ, c⟩ := by
  have le := ENNReal.coe_le_coe.2 (h (fun _:Unit => ⟨t₀, c⟩) a (fun _ _ => 1) c)
  rw [← relEqReal7 ρ, ← relEqReal7 ρ, low16, low16, low4, inf_idem] at le
  have fin:ρ.M.rel (ρ.high a) (ρ.K ⟨t₀, c⟩) ≠ ∞ := by
    rw [← low4, relEqReal7]; exact ENNReal.coe_ne_top
  rw [inf_comm, rel61, inf_comm] at le
  exact ρ.M.strict (le_zero_iff.1 ((ENNReal.add_le_add_iff_left fin).1 (le.trans_eq (add_zero _).symm)))
section cut
variable (k₀:Tag R) (γ:ℝ → C) (c b:ℝ)
/-- 改写证ρ.M.rel与∞不等 -/
theorem relNe15 (x:Tag C):ρ.M.rel (ρ.U x ⊔ ρ.K k₀) (ρ.K k₀) ≠ ∞ := by
  rw [ρ.M.relE, relEqReal3]; exact ENNReal.coe_ne_top
/-- 取G作下确界 -/
private theorem pderivEqAeval: ∃ G, IsGLB {A | ∃ y ≥ (0:ℝ), A = ρ.U ⟨γ y, c-y*b⟩ ⊔ ρ.K k₀} G ∧
    ∀ ε > (0:ℝ≥0∞), ∃ t:Finset (ρ.Sub Unit),
      (t:Set _) ⊆ {A | ∃ y ≥ (0:ℝ), A = ρ.U ⟨γ y, c-y*b⟩ ⊔ ρ.K k₀} ∧ ρ.M.rel (t.inf id) G ≤ ε :=
  isGLBGtSub ρ.M _ (ρ.K k₀) _ ⟨0, le_rfl, rfl⟩ (fun _ ⟨_, _, e⟩ => e ▸ le_sup_right) (relNe15 ρ k₀ _)
/-- 改写证条件集为下确界 -/
theorem isGLBEqMul:IsGLB {A | ∃ y ≥ (0:ℝ), A = ρ.U ⟨γ y, c-y*b⟩ ⊔ ρ.K k₀} (ρ.evRange k₀ γ c b) := by
  have h := (pderivEqAeval ρ k₀ γ c b).imp fun _ => And.left
  rw [evRange, dite_eq_left h]
  exact h.choose_spec
/-- 用并控制ρ.evRange -/
theorem leZeroMulLe {y:ℝ} (hy:0 ≤ y):ρ.evRange k₀ γ c b ≤ ρ.U ⟨γ y, c-y*b⟩ ⊔ ρ.K k₀ :=
  (isGLBEqMul ρ k₀ γ c b).1 ⟨y, hy, rfl⟩
/-- 推出A≤ρ.evRange k₀ γ c b -/
theorem trEqZero2 {A:ρ.Sub Unit} (h: ∀ y ≥ (0:ℝ), A ≤ ρ.U ⟨γ y, c-y*b⟩ ⊔ ρ.K k₀):A ≤ ρ.evRange k₀ γ c b :=
  (isGLBEqMul ρ k₀ γ c b).2 fun _ ⟨y, hy, e⟩ => e ▸ h y hy
/-- 选取有限集控制ρ.M.rel -/
theorem relBd31 {ε:ℝ≥0∞} (hε:0 < ε): ∃ Y:Finset ℝ, (∀ y ∈ Y, 0 ≤ y) ∧
    ρ.M.rel (Y.inf fun y => ρ.U ⟨γ y, c-y*b⟩ ⊔ ρ.K k₀) (ρ.evRange k₀ γ c b) ≤ ε := by
  obtain ⟨G, hG, opTgt⟩ := pderivEqAeval ρ k₀ γ c b
  obtain ⟨t, ht, le⟩ := opTgt ε hε
  choose! y hy e using ht
  refine ⟨t.image y, fun _ h => ?_, ?_⟩
  · obtain ⟨A, hA, rfl⟩ := mem_image.1 h
    exact hy hA
  · rw [(isGLBEqMul ρ k₀ γ c b).unique hG]
    exact (ρ.M.relBd3 (Finset.le_inf fun A hA => (inf_le (mem_image_of_mem y hA)).trans (e hA).ge) G).trans le
/-- 按定义比较ρ.evRange的取值 -/
theorem univ2 {c c' b b':ℝ} (hc:c ≤ c') (hb:b' ≤ b):ρ.evRange k₀ γ c b ≤ ρ.evRange k₀ γ c' b' :=
  trEqZero2 ρ k₀ γ c' b' fun y hy => (leZeroMulLe ρ k₀ γ c b hy).trans <| sup_le_sup_right
    (ρ.monotone7 (show (⟨γ y, c-y*b⟩:Tag C) ≤ ⟨γ y, c'-y*b'⟩ from
      ⟨rfl, sub_le_sub hc (mul_le_mul_of_nonneg_left hb hy)⟩)) _
/-- 按定义，把ρ.M.rel化为指数 -/
theorem relEqReal43 (h:r.LocSm2) (x:Tag C) {δ:ℝ} (hδ:0 ≤ δ) :
    ρ.M.rel (ρ.U (x.up δ) ⊔ ρ.K k₀) (ρ.U x ⊔ ρ.K k₀) = ENNReal.ofReal ((Real.exp δ-1)*r.ackMem k₀ x) := by
  have le:ρ.U x ≤ ρ.U (x.up δ) := ρ.monotone7 ⟨rfl, le_add_of_nonneg_right hδ⟩
  have add := ρ.M.rel_add (le_sup_right:ρ.K k₀ ≤ ρ.U x ⊔ ρ.K k₀) (sup_le_sup_right le _)
  rw [ρ.M.relE, ρ.M.relE, relEqReal3, relEqReal3] at add
  have shift:(r.N (fun _:Unit => k₀) (fun _:Unit => x.up δ) 1:ℝ) = Real.exp δ*r.ackMem k₀ x :=
    h.col (fun _:Unit => k₀) (fun _:Unit => x) 1 δ
  rw [ENNReal.eq_sub_of_add_eq ENNReal.coe_ne_top add.symm, sub_mul, one_mul, ← shift, PreTag.ackMem,
    ENNReal.ofReal_sub _ (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
/-- 用外延性证条件集为下确界 -/
theorem isGLBId (h:r.LocSm2):IsGLB {A | ∃ b' < b, A = ρ.evRange k₀ γ c b'} (ρ.evRange k₀ γ c b) := by
  refine ⟨fun _ ⟨b', hb, e⟩ => e ▸ univ2 ρ k₀ γ le_rfl hb.le, fun G hG => trEqZero2 ρ k₀ γ c b fun y hy => ?_⟩
  let x:Tag C := ⟨γ y, c-y*b⟩
  have lim:Tendsto (fun η:ℝ => ENNReal.ofReal ((Real.exp (y*η)-1)*r.ackMem k₀ x)) (𝓝[>] 0) (𝓝 0) := by
    have:Continuous fun η:ℝ => ENNReal.ofReal ((Real.exp (y*η)-1)*r.ackMem k₀ x) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ρ.M.strict (le_zero_iff.1 (ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun η hη => ?_)))
  have hη:0 < η := hη
  rw [← relEqReal43 ρ k₀ h x (mul_nonneg hy hη.le)]
  refine ρ.M.relBd3 ((hG ⟨b-η, sub_lt_self b hη, rfl⟩).trans ((leZeroMulLe ρ k₀ γ c _ hy).trans_eq ?_)) _
  rw [show x.up (y*η) = ⟨γ y, c-y*(b-η)⟩ from Tag.ext rfl (by simp only [Tag.up, x]; ring)]
variable (ρ':MonTag r')
/-- 化简验证SubInfCases -/
theorem basicEmptyGt2 (x:Tag C) :
    SubInfCases ρ ρ' (fun _:Unit => k₀) Unit (ρ.U x ⊔ ρ.K k₀) (ρ'.U x ⊔ ρ'.K k₀) := by
  have h := SubInfCases.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _:Unit => k₀) (fun _:Unit => x) (Empty.elim:Empty → _)
    (Matrix.of fun (_:Unit) _ => 1) 0 (1:Matrix Unit Unit ℚ)
  simpa [matEqUniv, top7, nId, low4] using h
/-- 对hY归纳验证SubInfCases -/
theorem infGt2 {Y:Finset ℝ} (hY:Y.Nonempty) (x:ℝ → Tag C):SubInfCases ρ ρ' (fun _:Unit => k₀) Unit
    (Y.inf fun y => ρ.U (x y) ⊔ ρ.K k₀) (Y.inf fun y => ρ'.U (x y) ⊔ ρ'.K k₀) := by
  induction hY using Finset.Nonempty.cons_induction with
  | singleton y => simpa only [inf_singleton] using basicEmptyGt2 ρ k₀ ρ' (x y)
  | cons y Y hy _ ih => simpa only [inf_cons] using (basicEmptyGt2 ρ k₀ ρ' (x y)).inf ih
/-- 改写证极限为零 -/
private theorem tendstoGtRel12 {ε:ℕ → ℝ≥0∞} (hε:Tendsto ε atTop (𝓝 0)) {Y Z:ℕ → Finset ℝ}
    (hY: ∀ n, ρ.M.rel ((Y n).inf fun y => ρ.U ⟨γ y, c-y*b⟩ ⊔ ρ.K k₀) (ρ.evRange k₀ γ c b) ≤ ε n)
    (algMap154: ∀ n, Y n ⊆ Z n) (hZImpl: ∀ n, ∀ y ∈ Z n, 0 ≤ y) :
    Tendsto (fun n => ρ.M.rel ((Z n).inf fun y => ρ.U ⟨γ y, c-y*b⟩ ⊔ ρ.K k₀) (ρ.evRange k₀ γ c b) +
      ρ.M.rel (ρ.evRange k₀ γ c b) ((Z n).inf fun y => ρ.U ⟨γ y, c-y*b⟩ ⊔ ρ.K k₀)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε (fun _ => zero_le) fun n => ?_
  rw [ρ.M.rel_eq_zero_of_le (Finset.le_inf fun y hy => leZeroMulLe ρ k₀ γ c b (hZImpl n y hy)), add_zero]
  exact (ρ.M.relBd3 (inf_mono (algMap154 n)) _).trans (hY n)
/-- 用lim推出SubInfCases -/
theorem readGt:SubInfCases ρ ρ' (fun _:Unit => k₀) Unit (ρ.evRange k₀ γ c b) (ρ'.evRange k₀ γ c b) := by
  have pos: ∀ n:ℕ, (0:ℝ≥0∞) < (n:ℝ≥0∞)⁻¹ := fun n => ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)
  choose Y hY opTgt using fun n => relBd31 ρ k₀ γ c b (pos n)
  choose Y' hY' valuationIff_2 using fun n => relBd31 ρ' k₀ γ c b (pos n)
  have hZImpl: ∀ n, ∀ y ∈ insert 0 (Y n ∪ Y' n), (0:ℝ) ≤ y := fun n y hy => by
    rcases mem_insert.1 hy with rfl | hy
    exacts [le_rfl, (mem_union.1 hy).elim (hY n y) (hY' n y)]
  exact .lim (fun n => infGt2 ρ k₀ ρ' (insert_nonempty 0 (Y n ∪ Y' n)) fun y => ⟨γ y, c-y*b⟩)
    (tendstoGtRel12 ρ k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero opTgt
      (fun _ => subset_union_left.trans (subset_insert _ _)) hZImpl)
    (tendstoGtRel12 ρ' k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero valuationIff_2
      (fun _ => subset_union_right.trans (subset_insert _ _)) hZImpl)
end cut
end APF.FlatR.InfPre
end
end

/- P.M77114 -/
section
open Finset Filter Topology
open scoped NNReal
noncomputable section
namespace APF.FlatR.InfPre
variable {C R:Type} [Preorder C] [Preorder R] (r:PreTag C R)
  {ι ι' κ κ':Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
/-- 用r.N b a m控制r.N -/
theorem submatBd6 (b:κ → R) (a:ι → C) (m:Matrix κ ι ℚ) (e:ι' → ι) (f:κ' → κ) :
    r.N (b ∘ f) (a ∘ e) (m.submatrix f e) ≤ r.N b a m := by
  classical
  have h:m.submatrix f e = selA ℚ f*(m*(selA ℚ e).transpose) := by
    ext k i
    simp [selA, Matrix.mul_apply]
  rw [h]
  refine (r.row b _ _ _ _ fun k' k hk => ?_).trans (r.col _ _ _ _ _ fun i i' hi => ?_)
  · have:k = f k' := by simpa [selA] using hk
    exact this ▸ le_rfl
  · have:i = e i' := by simpa [selA] using hi
    exact this ▸ le_rfl
/-- 双向比较，将N值化为r.N b a m -/
theorem reindexA (b:κ → R) (a:ι → C) (m:Matrix κ ι ℚ) (e:ι' ≃ ι) (f:κ' ≃ κ) :
    r.N (b ∘ f) (a ∘ e) (m.submatrix f e) = r.N b a m := by
  refine le_antisymm (submatBd6 r b a m e f) ?_
  simpa [Function.comp_assoc] using submatBd6 r (b ∘ f) (a ∘ e) (m.submatrix f e) e.symm f.symm
/-- 化简证证N对加法次可加 -/
theorem addmem (b:κ → R) (a:ι → C) (m m':Matrix κ ι ℚ):r.N b a (m+m') ≤ r.N b a m+r.N b a m' := by
  classical
  have h:m+m' = (Matrix.fromCols 1 1:Matrix κ (κ ⊕ κ) ℚ) *
      (Matrix.fromBlocks m 0 0 m'*(Matrix.fromRows 1 1:Matrix (ι ⊕ ι) ι ℚ)) := by
    simp [Matrix.fromBlocks_mul_fromRows, Matrix.fromCols_mul_fromRows]
  rw [h, ← (r.block b b a a m m' 0).1]
  refine (r.row (Sum.elim b b) _ _ _ _ ?_).trans (r.col _ _ _ _ _ ?_)
  · rintro k (k' | k') h <;> simp_all [Matrix.one_apply]
  · rintro (k | k) k' h <;> simp_all [Matrix.one_apply]
/-- 用有限和控制r.N -/
theorem infLeHt {J:Type} (s:Finset J) (b:κ → R) (a:ι → C) (m:J → Matrix κ ι ℚ) :
    r.N b a (∑ j ∈ s, m j) ≤ ∑ j ∈ s, r.N b a (m j) :=
  Finset.le_sum_of_subadditive (r.N b a) (r.zero b a).le (addmem r b a) s m
/-- 反证时用r.ackMem控制r.N -/
theorem matLeAckMem [DecidableEq ι] [DecidableEq κ] (b:κ → R) (a:ι → C) (k:κ) (i:ι) (x:ℚ) :
    (r.N b a (Matrix.single k i x):ℝ) ≤ r.ackMem (b k) (a i) := by
  have h:Matrix.single k i x =
      Matrix.single k () x*((1:Matrix Unit Unit ℚ)*Matrix.single () i (1:ℚ)) := by
    simp
  rw [h]
  refine NNReal.coe_le_coe.2 ((r.row (fun _ => b k) _ _ _ _ fun k' _ hk => ?_).trans
    (r.col _ (fun _ => a i) _ _ _ fun _ i' hi => ?_))
  · have:k = k' := by
      by_contra hNeA
      exact hk (Matrix.single_apply_of_row_ne hNeA _ _ _)
    exact this ▸ le_rfl
  · have:i = i' := by
      by_contra hNeA
      exact hi (Matrix.single_apply_of_col_ne _ _ hNeA _)
    exact this ▸ le_rfl
/-- 用和式控制r.N -/
theorem ackMemBd (b:κ → R) (a:ι → C) (m:Matrix κ ι ℚ) :
    (r.N b a m:ℝ) ≤ ∑ k, ∑ i, r.ackMem (b k) (a i) := by
  classical
  calc (r.N b a m:ℝ) = r.N b a (∑ k, ∑ i, Matrix.single k i (m k i)) := by
        rw [← Matrix.matrix_eq_sum_single]
    _ ≤ ((∑ k, ∑ i, r.N b a (Matrix.single k i (m k i)):ℝ≥0):ℝ) :=
        NNReal.coe_le_coe.2 ((infLeHt r _ b a _).trans (sum_le_sum fun k _ => infLeHt r _ b a _))
    _ ≤ _ := by
        push_cast
        exact sum_le_sum fun k _ => sum_le_sum fun i _ => matLeAckMem r b a k i _
section ultralimit
variable {S:Type} (𝒰:Ultrafilter S) (r:S → PreTag C R)
  (h: ∀ b a, ∃ B:ℝ, ∀ᶠ σ in (𝒰:Filter S), (r σ).ackMem b a ≤ B)
include h
/-- 选取x满足Tendsto -/
theorem dNeTendsto (b:κ → R) (a:ι → C) (m:Matrix κ ι ℚ) :
    ∃ x, Tendsto (fun σ => (r σ).N b a m) 𝒰 (𝓝 x) := by
  choose B hB using h
  have bound: ∀ᶠ σ in (𝒰:Filter S), (r σ).N b a m ∈ Set.Icc 0 (∑ k, ∑ i, B (b k) (a i)).toNNReal := by
    have all: ∀ᶠ σ in (𝒰:Filter S), ∀ k i, (r σ).ackMem (b k) (a i) ≤ B (b k) (a i) :=
      eventually_all.2 fun k => eventually_all.2 fun i => hB _ _
    refine all.mono fun σ hσ => ⟨zero_le, NNReal.coe_le_coe.1 ?_⟩
    exact ((ackMemBd (r σ) b a m).trans (sum_le_sum fun k _ => sum_le_sum fun i _ => hσ k i)).trans
      (Real.le_coe_toNNReal _)
  obtain ⟨x, -, hx⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map fun σ => (r σ).N b a m) (le_principal_iff.2 bound)
  exact ⟨x, hx⟩
/-- 选取r满足Tendsto -/
theorem exTendstoFilter: ∃ r':PreTag C R, ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (b:κ → R) (a:ι → C)
    (m:Matrix κ ι ℚ), Tendsto (fun σ => (r σ).N b a m) 𝒰 (𝓝 (r'.N b a m)) := by
  have ex: ∀ (ι κ:Type) [Fintype ι] [Fintype κ] (b:κ → R) (a:ι → C) (m:Matrix κ ι ℚ),
      ∃ x, Tendsto (fun σ => (r σ).N b a m) 𝒰 (𝓝 x) := fun _ _ _ _ => dNeTendsto 𝒰 r h
  choose N lim using ex
  refine ⟨{ N := N _ _
            zero b a := tendsto_nhds_unique (lim _ _ b a 0) (by simpa only [PreTag.zero] using tendsto_const_nhds)
            col b a a' t q hq := le_of_tendsto_of_tendsto' (lim ..) (lim ..) fun σ => (r σ).col b a a' t q hq
            row b b' a t p hp := le_of_tendsto_of_tendsto' (lim ..) (lim ..) fun σ => (r σ).row b b' a t p hp
            block b b' a a' t t' w := ⟨?_, ?_⟩ }, lim _ _⟩
  · exact tendsto_nhds_unique (lim ..)
      (((lim ..).add (lim ..)).congr fun σ => ((r σ).block b b' a a' t t' w).1.symm)
  · exact le_of_tendsto_of_tendsto' ((lim ..).add (lim ..)) (lim ..) fun σ => ((r σ).block b b' a a' t t' w).2
end ultralimit
end APF.FlatR.InfPre
end
end

/- P.M69368 -/
section
open Filter Topology
open scoped NNReal ENNReal APF.EEqEqZero
noncomputable section
namespace APF.FlatR.InfPre
open SMS SMS.Sub EEqEqZero MonTag
variable {C R:Type} [Preorder C] [Preorder R] {r r':PreTag C R} {ρ:MonTag r} {ρ':MonTag r'}
  {ι infPlace:Type} [Fintype ι] [Fintype infPlace] {b₀:infPlace → R}
/-- 用条件集定义subA145 -/
private def subA145 (ρ:MonTag r) (ρ':MonTag r') (b₀:infPlace → R) (ι:Type) [Fintype ι] :
    Set (ρ.Sub ι × ρ'.Sub ι) := {p | SubEqCases ρ ρ' b₀ p.1 p.2}
/-- 推出(f a b,f' a' b')∈closure u -/
private theorem clMem6 {α α' β β' γ γ':Type} [TopologicalSpace α] [TopologicalSpace α'] [TopologicalSpace β]
    [TopologicalSpace β'] [TopologicalSpace γ] [TopologicalSpace γ'] {s:Set (α × α')} {t:Set (β × β')}
    {u:Set (γ × γ')} (f:α → β → γ) (f':α' → β' → γ') (hf:Continuous fun p:α × β => f p.1 p.2)
    (hf':Continuous fun p:α' × β' => f' p.1 p.2) {a a' b b'} (ha:(a, a') ∈ closure s)
    (hb:(b, b') ∈ closure t) (h: ∀ p ∈ s, ∀ q ∈ t, (f p.1 q.1, f' p.2 q.2) ∈ u):(f a b, f' a' b') ∈ closure u :=
  map_mem_closure₂ (f := fun (p:α × α') (q:β × β') => (f p.1 q.1, f' p.2 q.2))
    ((hf.comp (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
      (hf'.comp (continuous_fst.snd.prodMk continuous_snd.snd))) ha hb h
section ops
variable {M:CMS.{0} ℚ} {κ:Type} [Fintype κ] (t:Matrix κ ι ℚ)
/-- 高斯模型中函数连续 -/
private theorem contGt21 (L:M.toSMS.Sub κ) :
    Continuous fun p:M.toSMS.Sub ι × M.toSMS.Sub ι => p.1.map t ⊔ L :=
  contGt6 fun _ _ _ _ => le_add_right ((M.relLeReal _ _ _).trans (M.relBd5 t _ _))
/-- 高斯模型中函数连续 -/
private theorem contGtSm:Continuous fun p:M.toSMS.Sub ι × M.toSMS.Sub κ => p.1 ⊓ p.2.comap t :=
  contGt6 fun _ _ _ _ => (M.relBd15 _ _ _ _).trans (add_le_add le_rfl (M.relBd8 t _ _))
end ops
/-- 对h归纳证A属于闭包 -/
private theorem xIndep {A:ρ.Sub ι} {A':ρ'.Sub ι} (h:SubInfCases ρ ρ' b₀ ι A A') :
    (A, A') ∈ closure (subA145 ρ ρ' b₀ ι) := by
  induction h with
  | basic a b q p m => exact subset_closure (SubEqCases.mk (.mk a b q p) m)
  | sup _ _ hIhy ihBA =>
    exact clMem6 (· ⊔ ·) (· ⊔ ·) EEqEqZero.contGt9 EEqEqZero.contGt9
      hIhy ihBA fun _ h _ h' => SubEqCases.smEqTop h h'
  | inf _ _ hIhy ihBA =>
    exact clMem6 (· ⊓ ·) (· ⊓ ·) EEqEqZero.contGt10 EEqEqZero.contGt10
      hIhy ihBA fun _ h _ h' => SubEqCases.degLeN h h'
  | @map ι κ _ _ t _ _ _ ih =>
    exact clMem6 (fun A _:ρ.Sub ι => A.map t ⊔ (ρ.low b₀).pow κ)
      (fun A _:ρ'.Sub ι => A.map t ⊔ (ρ'.low b₀).pow κ) (contGt21 t ((ρ.low b₀).pow κ))
      (contGt21 t ((ρ'.low b₀).pow κ)) ih ih fun _ h _ _ => SubEqCases.map t h
  | @comap ι κ _ _ t _ _ _ _ _ _ hIhy ihBA =>
    exact clMem6 (fun (A:ρ.Sub ι) (B:ρ.Sub κ) => A ⊓ B.comap t)
      (fun (A:ρ'.Sub ι) (B:ρ'.Sub κ) => A ⊓ B.comap t) (contGtSm t) (contGtSm t)
      hIhy ihBA fun _ h _ h' => SubEqCases.comapSm t h h'
  | lim _ lim lim' ih =>
    exact isClosed_closure.mem_of_tendsto ((filterIff.2 lim).prodMk_nhds (filterIff.2 lim')) (.of_forall ih)
/-- 推出ρ'.M.rel A' B'=c*ρ.M.rel A B -/
theorem rel38 {c:ℝ≥0} (hN: ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (b:κ → R) (a:ι → C)
    (m:Matrix κ ι ℚ), r'.N b a m = c*r.N b a m) {A B:ρ.Sub ι} {A' B':ρ'.Sub ι}
    (hA:SubInfCases ρ ρ' b₀ ι A A') (hB:SubInfCases ρ ρ' b₀ ι B B'):ρ'.M.rel A' B' = c*ρ.M.rel A B := by
  have closed:IsClosed {p:(ρ.Sub ι × ρ'.Sub ι) × ρ.Sub ι × ρ'.Sub ι |
      ρ'.M.rel p.1.2 p.2.2 = c*ρ.M.rel p.1.1 p.2.1} :=
    isClosed_eq (contGtRel.comp (continuous_fst.snd.prodMk continuous_snd.snd))
      ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
        (contGtRel.comp (continuous_fst.fst.prodMk continuous_snd.fst)))
  have mem:((A, A'), (B, B')) ∈ closure (subA145 ρ ρ' b₀ ι ×ˢ subA145 ρ ρ' b₀ ι) := by
    rw [closure_prod_eq]
    exact ⟨xIndep hA, xIndep hB⟩
  exact closed.closure_subset_iff.2 (fun q (h:q ∈ subA145 ρ ρ' b₀ ι ×ˢ subA145 ρ ρ' b₀ ι) => SubEqCases.ideal5 hN h.1 h.2) mem
end APF.FlatR.InfPre
end
end

/- P.M10269 -/
section
open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR
namespace PreTag
variable {C R:Type} [Preorder C] [Preorder R] (r:PreTag C R)
  {ι ι' κ κ':Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
/-- 将N值化为r.N b a m -/
theorem reindexA (b:κ → R) (a:ι → C) (m:Matrix κ ι ℚ) (e:ι' ≃ ι) (f:κ' ≃ κ) :
    r.N (b ∘ f) (a ∘ e) (m.submatrix f e) = r.N b a m := InfPre.reindexA r b a m e f
/-- 用和式控制r.N -/
theorem ackMemBd (b:κ → R) (a:ι → C) (m:Matrix κ ι ℚ) :
    (r.N b a m:ℝ) ≤ ∑ k, ∑ i, r.ackMem (b k) (a i) := InfPre.ackMemBd r b a m
/-- 选取r满足Tendsto -/
theorem exTendstoFilter {S:Type} (𝒰:Ultrafilter S) (r:S → PreTag C R)
    (h: ∀ b a, ∃ B:ℝ, ∀ᶠ σ in (𝒰:Filter S), (r σ).ackMem b a ≤ B) :
    ∃ r':PreTag C R, ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (b:κ → R) (a:ι → C) (m:Matrix κ ι ℚ),
      Tendsto (fun σ => (r σ).N b a m) 𝒰 (𝓝 (r'.N b a m)) := InfPre.exTendstoFilter 𝒰 r h
end PreTag
/-- 构造r.matGroup.LocSm2所需见证 -/
theorem PreTag.LocSm2.matGroup {C R:Type} {r:CardMono C R} (h:r.LocSm2):r.matGroup.LocSm2 := by
  have tagNegAddEq: ∀ {T ι:Type} (c:ℝ) (a:ι → Tag T), Tag.exAlgClos ∘ Tag.up c ∘ a = Tag.up (-c) ∘ Tag.exAlgClos ∘ a :=
    fun c a => funext fun i => Tag.ext rfl (neg_add _ _)
  refine ⟨fun b a m c => ?_, fun b a m c => ?_⟩
  · rw [r.tagE, r.tagE, tagNegAddEq, h.row, neg_neg]
  · rw [r.tagE, r.tagE, tagNegAddEq, h.col]
section len
variable (M:CMS.{0} ℚ) {ι:Type} [Fintype ι]
/-- SubRead含N及read -/
structure SubRead (A B:M.toSMS.Sub Unit) where
  N:FMS.{0} ℚ
  read: ∀ (ι:Type) [Fintype ι], M.toSMS.Sub ι →o N.Sub ι
  surj: ∀ (ι:Type) [Fintype ι] (S:N.Sub ι), ∃ S', B.pow ι ≤ S' ∧ S' ≤ A.pow ι ∧ read ι S' = S
  rel15: ∀ (ι:Type) [Fintype ι] (S T:M.toSMS.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι → B.pow ι ≤ T → T ≤ A.pow ι →
    N.rel (read ι S) (read ι T) = M.rel S T
  hReadEqTop: ∀ (ι:Type) [Fintype ι], read ι (A.pow ι) = ⊤
  hReadEqBot: ∀ (ι:Type) [Fintype ι], read ι (B.pow ι) = ⊥
  hTBound: ∀ (ι:Type) [Fintype ι] (S T:M.toSMS.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι → B.pow ι ≤ T → T ≤ A.pow ι →
    read ι (S ⊔ T) = read ι S ⊔ read ι T
  readE: ∀ (ι:Type) [Fintype ι] (S T:M.toSMS.Sub ι), B.pow ι ≤ S → S ≤ A.pow ι → B.pow ι ≤ T → T ≤ A.pow ι →
    read ι (S ⊓ T) = read ι S ⊓ read ι T
  matrixSub_6: ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (t:Matrix κ ι ℚ) (S:M.toSMS.Sub ι), B.pow ι ≤ S →
    S ≤ A.pow ι → read κ (S.map t ⊔ B.pow κ) = (read ι S).map t
  matrixSub_8: ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (t:Matrix κ ι ℚ) (T:M.toSMS.Sub κ), B.pow κ ≤ T →
    T ≤ A.pow κ → read ι (A.pow ι ⊓ T.comap t) = (read κ T).comap t
open InfPre in
/-- 改写证SubRead非空 -/
theorem prLeIcc (A B:M.toSMS.Sub Unit) (h:B ≤ A) (hfin:M.rel A B ≠ ∞):Nonempty (SubRead M A B) :=
  ⟨{ N := M.sNeMass A B h hfin
     read ι _ := sub8 h hfin ι
     surj _ _ S := ⟨evalEqZero3 S, leIffLeLiftLe2 S, leIffLeLiftLe S, tE11 S⟩
     rel15 _ _ S T hS hS' hT hT' := by rw [rel39, sE27 hS hS', sE27 hT hT']
     hReadEqTop _ _ := tId8 subEqSucc
     hReadEqBot _ _ := tId8 aboveEqLow
     hTBound _ _ S T hS hS' hT hT' := tId8 (by rw [aboveE, sE27 hS hS', sE27 hT hT'])
     readE _ _ S T hS hS' hT hT' := tId8 (by rw [above2, sE27 hS hS', sE27 hT hT'])
     matrixSub_6 t S hS hS' := tId8 (by rw [subE7, sE27 hS hS'])
     matrixSub_8 t T hT hT' := tId8 (by rw [comap8, sE27 hT hT', inf_comm]) }⟩
end len
namespace MonTag
variable {C R:Type} [Preorder C] [Preorder R] {r r':PreTag C R} (ρ:MonTag r)
  {ι κ μ ν infPlace:Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [Fintype infPlace]
/-- 把ρ.M.rel化为实数嵌入 -/
theorem relEqReal7 (a:ι → C) (b:κ → R):ρ.M.rel (ρ.high a) (ρ.low b) = ENNReal.ofReal (r.mat112 b a) :=
  (InfPre.relEqReal7 ρ a b).trans ENNReal.ofReal_coe_nnreal.symm
/-- 把ρ.M.rel化为实数嵌入 -/
theorem relEqReal3 (a:C) (b:R):ρ.M.rel (ρ.U a) (ρ.K b) = ENNReal.ofReal (r.ackMem b a) :=
  (InfPre.relEqReal3 ρ a b).trans ENNReal.ofReal_coe_nnreal.symm
/-- 推出ρ'.M.rel A' B'=c*ρ.M.rel A B -/
theorem SubInfCases.ideal5 {ρ:MonTag r} {ρ':MonTag r'} {b₀:infPlace → R} {c:ℝ≥0}
    (hN: ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (b:κ → R) (a:ι → C) (m:Matrix κ ι ℚ),
      r'.N b a m = c*r.N b a m) {A B:ρ.Sub ι} {A' B':ρ'.Sub ι}
    (hA:SubInfCases ρ ρ' b₀ ι A A') (hB:SubInfCases ρ ρ' b₀ ι B B'):ρ'.M.rel A' B' = c*ρ.M.rel A B :=
  InfPre.rel38 hN hA hB
end MonTag
namespace MonTag
variable {C R:Type} {r r':CardMono C R} (ρ:MonTag r) {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 用并控制ρ.U -/
theorem lowBd2 {u u₀:C} (h:r.TagMat u u₀) (c:ℝ) (b:κ → Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b := InfPre.lowBd2 ρ h c b
/-- 用ρ.K控制交 -/
theorem tagIsGLBLe {τ t₀:R} (h:r.TagMat2 τ t₀) (c:ℝ) (a:ι → Tag C) :
    ρ.K ⟨t₀, c⟩ ⊓ ρ.high a ≤ ρ.K ⟨τ, c⟩ := InfPre.tagIsGLBLe ρ h c a
/-- 条件集为下确界 -/
theorem isGLBEqMul (k₀:Tag R) (γ:ℝ → C) (c b:ℝ) :
    IsGLB {A | ∃ y ≥ (0:ℝ), A = ρ.U ⟨γ y, c-y*b⟩ ⊔ ρ.K k₀} (ρ.evRange k₀ γ c b) := InfPre.isGLBEqMul ρ k₀ γ c b
/-- 选取有限集控制ρ.M.rel -/
theorem relBd31 (k₀:Tag R) (γ:ℝ → C) (c b:ℝ) {ε:ℝ≥0∞} (hε:0 < ε): ∃ Y:Finset ℝ, (∀ y ∈ Y, 0 ≤ y) ∧
    ρ.M.rel (Y.inf fun y => ρ.U ⟨γ y, c-y*b⟩ ⊔ ρ.K k₀) (ρ.evRange k₀ γ c b) ≤ ε := InfPre.relBd31 ρ k₀ γ c b hε
/-- 比较ρ.evRange的取值 -/
theorem univ2 (k₀:Tag R) (γ:ℝ → C) {c c' b b':ℝ} (hc:c ≤ c') (hb:b' ≤ b) :
    ρ.evRange k₀ γ c b ≤ ρ.evRange k₀ γ c' b' := InfPre.univ2 ρ k₀ γ hc hb
/-- 条件集为下确界 -/
theorem isGLBId (h:r.LocSm2) (k₀:Tag R) (γ:ℝ → C) (c b:ℝ) :
    IsGLB {A | ∃ b' < b, A = ρ.evRange k₀ γ c b'} (ρ.evRange k₀ γ c b) := InfPre.isGLBId ρ k₀ γ c b h
/-- 验证高斯模型的SubInfCases -/
theorem readGt (ρ':MonTag r') (k₀:Tag R) (γ:ℝ → C) (c b:ℝ) :
    SubInfCases ρ ρ' (fun _:Unit => k₀) Unit (ρ.evRange k₀ γ c b) (ρ'.evRange k₀ γ c b) := InfPre.readGt ρ k₀ γ c b ρ'
end MonTag
end APF.FlatR
end
end

/- P.M63203 -/
section
open Finset Filter Topology
open scoped ENNReal
noncomputable section
namespace APF.FlatR.IsModularSupLeSupRight
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L:Type} [Lattice L] [BoundedOrder L]
/-- 要求存在κ使B=univ.inf (K∘b) -/
def NumHt3 {T:Type} (K:T → L) (B:L):Prop := ∃ (κ:Type) (_:Fintype κ) (b:κ → T), B = univ.inf (K ∘ b)
/-- 要求存在ι使S=univ.sup (U∘a) -/
def UnivSup5 {T:Type} (U:T → L) (S:L):Prop := ∃ (ι:Type) (_:Fintype ι) (a:ι → T), S = univ.sup (U ∘ a)
/-- 化简得NumHt3 K (K k) -/
theorem NumHt3.ackMem {T:Type} (K:T → L) (k:T):NumHt3 K (K k) := ⟨Unit, inferInstance, fun _ => k, by simp⟩
/-- 化简得UnivSup5 U (U u) -/
theorem UnivSup5.ackMem {T:Type} (U:T → L) (u:T):UnivSup5 U (U u) := ⟨Unit, inferInstance, fun _ => u, by simp⟩
/-- 改写得NumHt3 K (B⊓B') -/
theorem NumHt3.degLeN {T:Type} {K:T → L} {B B':L} (h:NumHt3 K B) (h':NumHt3 K B'):NumHt3 K (B ⊓ B') := by
  obtain ⟨κ, _, b, rfl⟩ := h
  obtain ⟨κ', _, b', rfl⟩ := h'
  exact ⟨κ ⊕ κ', inferInstance, Sum.elim b b', by rw [← univ_disjSum_univ, inf_disjSum]; rfl⟩
/-- 改写得UnivSup5 U (S⊔S') -/
theorem UnivSup5.smEqTop {T:Type} {U:T → L} {S S':L} (h:UnivSup5 U S) (h':UnivSup5 U S'):UnivSup5 U (S ⊔ S') := by
  obtain ⟨κ, _, b, rfl⟩ := h
  obtain ⟨κ', _, b', rfl⟩ := h'
  exact ⟨κ ⊕ κ', inferInstance, Sum.elim b b', by rw [← univ_disjSum_univ, sup_disjSum]; rfl⟩
/-- NormProd2含U及K -/
structure NormProd2 (E:Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L:Type) [Lattice L] [BoundedOrder L]
    extends LatLeDual L where
  U:Tag E → L
  K:Tag E → L
  monotone7:Monotone U
  monotone10:Monotone K
  pair: ∀ ξ ζ c d, rel (U ⟨ξ, c⟩) (K ⟨ζ, d⟩) = .ofReal (Real.exp (c-d + ‖ξ-ζ‖ ^ 2/2))
  addLeLow: ∀ ξ finIdx c c' θ, θ ∈ Set.Icc (0:ℝ) 1 → ∀ B, NumHt3 K B →
    U ⟨(1-θ) • ξ+θ • finIdx, (1-θ)*c+θ*c'⟩ ≤ U ⟨ξ, c⟩ ⊔ U ⟨finIdx, c'⟩ ⊔ B
  addBd219: ∀ ζ ζ' d d' θ, θ ∈ Set.Icc (0:ℝ) 1 → ∀ S, UnivSup5 U S →
    K ⟨ζ, d⟩ ⊓ K ⟨ζ', d'⟩ ⊓ S ≤ K ⟨(1-θ) • ζ+θ • ζ', (1-θ)*d+θ*d'⟩
  scale: ∀ u c B, NumHt3 K B → rel (U (u.up c)) B = .ofReal (Real.exp c)*rel (U u) B
  shift: ∀ (u₀ u₁ u k:Tag E) {κ:Type} [Fintype κ] (b:κ → Tag E) (i:κ), b i ≤ k → ∀ c,
    rel ((U (u₀.up c) ⊔ univ.inf (K ∘ Tag.up c ∘ b)) ⊓ (U (u₁.up c) ⊔ univ.inf (K ∘ Tag.up c ∘ b)))
        (U (u.up c) ⊔ K (k.up c)) =
      rel ((U u₀ ⊔ univ.inf (K ∘ b)) ⊓ (U u₁ ⊔ univ.inf (K ∘ b))) (U u ⊔ K k)
namespace NormProd2
variable (F:NormProd2 E L)
/-- 比较U第1参数的影响 -/
theorem monotoneLe (ξ:E) {c c':ℝ} (h:c ≤ c'):F.U ⟨ξ, c⟩ ≤ F.U ⟨ξ, c'⟩ := F.monotone7 ⟨rfl, h⟩
/-- 比较K第1参数的影响 -/
theorem monotoneLe2 (ζ:E) {d d':ℝ} (h:d ≤ d'):F.K ⟨ζ, d⟩ ≤ F.K ⟨ζ, d'⟩ := F.monotone10 ⟨rfl, h⟩
variable [IsModularLattice L] {S B:L}
/-- 按定义得F.rel (F.U u) B≠∞ -/
theorem relNe (u:Tag E) (hB:NumHt3 F.K B):F.rel (F.U u) B ≠ ∞ := by
  obtain ⟨κ, _, b, rfl⟩ := hB
  refine ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun k _ => ?_) (F.relBd33 _ _ _)
  exact (F.pair u.c (b k).c u.h (b k).h).trans_ne ENNReal.ofReal_ne_top
/-- 由同余性证极限为零 -/
theorem tendstoGtLow (ξ:E) (c:ℝ) (hB:NumHt3 F.K B) :
    Tendsto (fun y:ℝ => F.rel (F.U ⟨ξ, c + -y⟩) B) atTop (𝓝 0) := by
  have h := ENNReal.Tendsto.mul_const (b := F.rel (F.U ⟨ξ, c⟩) B)
    (ENNReal.tendsto_ofReal Real.tendsto_exp_neg_atTop_nhds_zero) (.inr (F.relNe _ hB))
  rw [ENNReal.ofReal_zero, zero_mul] at h
  exact h.congr fun y => (F.scale ⟨ξ, c⟩ (-y) B hB).symm
/-- 环化简证极限为零 -/
theorem tendstoGtRel14 (hS:UnivSup5 F.U S) (ζ:E) (d:ℝ) :
    Tendsto (fun R:ℝ => F.rel S (F.K ⟨ζ, d+R⟩)) atTop (𝓝 0) := by
  obtain ⟨ι, _, a, rfl⟩ := hS
  have h: ∀ i, Tendsto (fun R:ℝ => F.rel (F.U (a i)) (F.K ⟨ζ, d+R⟩)) atTop (𝓝 0) := fun i => by
    refine (F.tendstoGtLow (a i).c (a i).h (.ackMem F.K ⟨ζ, d⟩)).congr fun R => ?_
    rw [F.pair, F.pair (a i).c ζ (a i).h]
    congr 2; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le)
    fun R => F.relBd44 _ _ _
  simpa using tendsto_finsetSum univ fun i _ => h i
/-- 用外延性证极限为零 -/
theorem deep (hS:UnivSup5 F.U S) (hB:NumHt3 F.K B) :
    Tendsto (fun R:ℝ => F.rel (S ⊓ F.K ⟨0, -R⟩) B) atTop (𝓝 0) := by
  obtain ⟨κ, _, b, rfl⟩ := hB
  have h: ∀ k, Tendsto (fun R:ℝ => F.rel (S ⊓ F.K ⟨0, -R⟩) (F.K (b k))) atTop (𝓝 0) := fun k => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (F.tendstoGtRel14 hS ((2:ℝ) • (b k).c) (2*(b k).h)) (fun _ => zero_le) fun R => ?_
    have mulLeAdd := F.addBd219 0 ((2:ℝ) • (b k).c) (-R) (2*(b k).h+R) (1/2) (by norm_num) S hS
    have e:(⟨(1-1/2:ℝ) • (0:E)+(1/2:ℝ) • (2:ℝ) • (b k).c,
        (1-1/2) * -R+1/2*(2*(b k).h+R)⟩:Tag E) = b k :=
      Tag.ext (by simp [smul_smul]) (by ring)
    rw [e] at mulLeAdd
    calc _ ≤ F.rel (S ⊓ F.K ⟨0, -R⟩) (S ⊓ F.K ⟨(2:ℝ) • (b k).c, 2*(b k).h+R⟩ ⊓ F.K ⟨0, -R⟩) :=
          F.relBd24 _ (le_of_eq_of_le (by ac_rfl) mulLeAdd)
      _ ≤ _ := (F.cardLeLog _ _ _).trans_eq (F.inf _ _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le)
    fun R => F.relBd33 _ _ _
  simpa using tendsto_finsetSum univ fun k _ => h k
omit [IsModularLattice L] in
/-- 选取v满足MonotoneIsLat -/
theorem monotone2 (ξ finIdx ζ:E) (c c' d:ℝ) {θ:ℝ} (h₀:0 < θ) (h₁:θ < 1): ∃ (v C:ℝ) (isOfOrder8 ζ₁:E) (d₀ d₁:ℝ),
    MonotoneIsLat F.toLatLeDual (1-θ) θ v C (fun a => F.U ⟨ξ, c+a⟩) (fun a => F.U ⟨finIdx, c'+a⟩)
      (fun a => F.U ⟨(1-θ) • ξ+θ • finIdx, (1-θ)*c+θ*c'+a⟩)
      (fun a => F.K ⟨isOfOrder8, d₀+a⟩) (fun a => F.K ⟨ζ₁, d₁+a⟩) (fun a => F.K ⟨ζ, d+a⟩)
      (univ.inf (F.K ∘ ![⟨isOfOrder8, d₀⟩, ⟨ζ₁, d₁⟩, ⟨ζ, d⟩])) := by
  set isOfOrder8 := ζ-θ • (finIdx-ξ) with isPrimitiveRoot_16
  set ζ₁ := ζ+(1-θ) • (finIdx-ξ) with hζ₁
  set d₀ := d-θ*(c'-c) with hd₀
  set d₁ := d+(1-θ)*(c'-c) with hd₁
  have hθ:θ ∈ Set.Icc (0:ℝ) 1 := ⟨h₀.le, h₁.le⟩
  have val: ∀ ξ ζ c d a a', F.rel (F.U ⟨ξ, c+a⟩) (F.K ⟨ζ, d+a'⟩) =
      .ofReal (Real.exp (c-d + ‖ξ-ζ‖ ^ 2/2)*Real.exp (a-a')) := fun ξ ζ c d a a' => by
    rw [F.pair, ← Real.exp_add]; congr 2; ring
  have bot: ∀ i, univ.inf (F.K ∘ ![⟨isOfOrder8, d₀⟩, ⟨ζ₁, d₁⟩, ⟨ζ, d⟩]) ≤ F.K (![⟨isOfOrder8, d₀⟩, ⟨ζ₁, d₁⟩, ⟨ζ, d⟩] i) :=
    fun i => Finset.inf_le (mem_univ i)
  refine ⟨Real.exp ((1-θ)*c+θ*c'-d + ‖(1-θ) • ξ+θ • finIdx-ζ‖ ^ 2/2),
    Real.exp (c-d₁ + ‖ξ-ζ₁‖ ^ 2/2)+Real.exp (c'-d₀ + ‖finIdx-isOfOrder8‖ ^ 2/2), isOfOrder8, ζ₁, d₀, d₁,
    by linarith, h₀, by ring, by positivity, by positivity,
    fun _ _ h => F.monotoneLe _ (by linarith), fun _ _ h => F.monotoneLe _ (by linarith), fun _ _ h => F.monotoneLe _ (by linarith),
    fun _ _ h => F.monotoneLe2 _ (by linarith), fun _ _ h => F.monotoneLe2 _ (by linarith), fun _ _ h => F.monotoneLe2 _ (by linarith),
    fun a a' => ?_, fun a a' Λ => ?_, by simpa using bot 0, by simpa using bot 1, by simpa using bot 2,
    fun a a' => ?_, fun a a' => ?_, val _ _ _ _, fun a a' => ?_, fun a a' => ?_⟩
  · exact (F.monotoneLe _ (by ring_nf; rfl)).trans (F.addLeLow ξ finIdx (c+a) (c'+a') θ hθ _ ⟨_, _, _, rfl⟩)
  · refine (F.addBd219 isOfOrder8 ζ₁ (d₀+a) (d₁+a') θ hθ _ ((UnivSup5.ackMem _ _).smEqTop (.ackMem _ _))).trans (F.monotone10 ⟨?_, ?_⟩)
    · simp only [isPrimitiveRoot_16, hζ₁]; module
    · simp only [hd₀, hd₁]; ring_nf; rfl
  · rw [val, (by rw [isPrimitiveRoot_16]; module:ξ-isOfOrder8 = (1-θ) • ξ+θ • finIdx-ζ), hd₀]; congr 3; ring
  · rw [val, (by rw [hζ₁]; module:finIdx-ζ₁ = (1-θ) • ξ+θ • finIdx-ζ), hd₁]; congr 3; ring
  · rw [val]; gcongr; exact le_add_of_nonneg_right (by positivity)
  · rw [val]; gcongr; exact le_add_of_nonneg_left (by positivity)
/-- 选取B控制F.rel -/
theorem relLeOfReal2 (ξ finIdx ζ:E) (c c' d:ℝ) {θ:ℝ} (h₀:0 < θ) (h₁:θ < 1) {ε:ℝ} (hε:0 < ε) :
    ∃ B, NumHt3 F.K B ∧ F.rel ((F.U ⟨ξ, c⟩ ⊔ B) ⊓ (F.U ⟨finIdx, c'⟩ ⊔ B))
      (F.U ⟨(1-θ) • ξ+θ • finIdx, (1-θ)*c+θ*c'⟩ ⊔ F.K ⟨ζ, d⟩) ≤ .ofReal ε := by
  obtain ⟨v, C, isOfOrder8, ζ₁, d₀, d₁, h⟩ := F.monotone2 ξ finIdx ζ c c' (d-1) h₀ h₁
  obtain ⟨a, ha₀, ha⟩ := h.relLeOfReal hε
  have up: ∀ (ξ:E) (c:ℝ), Tag.up (-a) ⟨ξ, c+a⟩ = ⟨ξ, c⟩ := fun ξ c => by simp [Tag.up]
  have hs := F.shift ⟨ξ, c+a⟩ ⟨finIdx, c'+a⟩ ⟨(1-θ) • ξ+θ • finIdx, (1-θ)*c+θ*c'+a⟩ ⟨ζ, d+a⟩
    ![⟨isOfOrder8, d₀⟩, ⟨ζ₁, d₁⟩, ⟨ζ, d-1⟩] 2 ⟨rfl, by simp; linarith⟩ (-a)
  simp only [up] at hs
  refine ⟨_, ⟨_, _, _, rfl⟩, hs.trans_le ?_⟩
  rwa [(by ring:d-1+(a+1) = d+a)] at ha
/-- 选取B满足NumHt3 -/
theorem cellLeExp (ξ finIdx:E) (c c':ℝ) {θ:ℝ} (hθ:θ ∈ Set.Icc (0:ℝ) 1) (hB:NumHt3 F.K B) {ε:ℝ≥0∞}
    (hε:0 < ε): ∃ B', NumHt3 F.K B' ∧ B' ≤ B ∧ F.rel ((F.U ⟨ξ, c⟩ ⊔ B') ⊓ (F.U ⟨finIdx, c'⟩ ⊔ B'))
      (F.U ⟨(1-θ) • ξ+θ • finIdx, (1-θ)*c+θ*c'⟩ ⊔ B) ≤ ε := by
  rcases hθ.1.eq_or_lt with rfl | h₀
  · exact ⟨B, hB, le_rfl, (F.of_le (by simp)).trans_le zero_le⟩
  rcases hθ.2.eq_or_lt with rfl | h₁
  · exact ⟨B, hB, le_rfl, (F.of_le (by simp)).trans_le zero_le⟩
  set u:Tag E := ⟨(1-θ) • ξ+θ • finIdx, (1-θ)*c+θ*c'⟩
  have hS:UnivSup5 F.U (F.U ⟨ξ, c⟩ ⊔ F.U ⟨finIdx, c'⟩ ⊔ F.U u) := ((UnivSup5.ackMem _ _).smEqTop (.ackMem _ _)).smEqTop (.ackMem _ _)
  have hε':0 < ε/2 := ENNReal.half_pos hε.ne'
  obtain ⟨R, hR⟩ := (ENNReal.tendsto_nhds_zero.1 (F.deep hS hB) _ hε').exists
  obtain ⟨δ, -, hδ, hLe_2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε'
  obtain ⟨B₀, hB₀, h⟩ := F.relLeOfReal2 ξ finIdx 0 c c' (-R) h₀ h₁ (ENNReal.ofReal_pos.1 hδ)
  refine ⟨B₀ ⊓ F.K ⟨0, -R⟩ ⊓ B, (hB₀.degLeN (.ackMem _ _)).degLeN hB, inf_le_right, ?_⟩
  set B' := B₀ ⊓ F.K ⟨0, -R⟩ ⊓ B
  have hB':B' ≤ B₀ := inf_le_left.trans inf_le_left
  have hA:(F.U ⟨ξ, c⟩ ⊔ B') ⊓ (F.U ⟨finIdx, c'⟩ ⊔ B') ≤ F.U ⟨ξ, c⟩ ⊔ F.U ⟨finIdx, c'⟩ ⊔ F.U u ⊔ B' :=
    inf_le_left.trans (sup_le_sup_right (le_sup_of_le_left le_sup_left) _)
  have h' := (F.relBd17 (inf_le_inf (sup_le_sup_left hB' _) (sup_le_sup_left hB' _)) _).trans h
  rw [F.rel22 hA le_sup_right (inf_le_left.trans inf_le_right)] at h'
  rw [← ENNReal.add_halves ε]
  refine (F.relBd34 _ _ _).trans (add_le_add (h'.trans hLe_2.le) (le_trans ?_ hR))
  have locB:B' ≤ F.U u ⊔ B := le_sup_of_le_right inf_le_right
  rw [sup_comm, F.rel33 _ (sup_le le_sup_left locB), F.rel33 _ locB]
  exact F.relBd24 _ le_sup_right
/-- 改写证极限为零 -/
theorem tendstoGtRel3 (ξ finIdx:E) (c c':ℝ) {θ:ℝ} (hθ:θ ∈ Set.Icc (0:ℝ) 1) (hB:NumHt3 F.K B) :
    Tendsto (fun R:ℝ => F.rel ((F.U ⟨ξ, c⟩ ⊔ F.K ⟨0, -R⟩) ⊓ (F.U ⟨finIdx, c'⟩ ⊔ F.K ⟨0, -R⟩) ⊓
        (F.U ⟨ξ, c⟩ ⊔ F.U ⟨finIdx, c'⟩))
      (F.U ⟨(1-θ) • ξ+θ • finIdx, (1-θ)*c+θ*c'⟩ ⊔ B)) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have hε':0 < ε/2 := ENNReal.half_pos hε.ne'
  obtain ⟨B', hB', -, h⟩ := F.cellLeExp ξ finIdx c c' hθ hB hε'
  have hS:UnivSup5 F.U (F.U ⟨ξ, c⟩ ⊔ F.U ⟨finIdx, c'⟩) := (UnivSup5.ackMem _ _).smEqTop (.ackMem _ _)
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (F.deep hS hB') _ (ENNReal.half_pos hε'.ne')] with R hR
  rw [← ENNReal.add_halves ε, ← ENNReal.add_halves (ε/2)]
  refine (F.relBd34 _ _ _).trans (add_le_add ?_ (h.trans_eq (ENNReal.add_halves _).symm))
  have trace: ∀ {A}, A ≤ F.U ⟨ξ, c⟩ ⊔ F.U ⟨finIdx, c'⟩ →
      F.rel ((A ⊔ F.K ⟨0, -R⟩) ⊓ (F.U ⟨ξ, c⟩ ⊔ F.U ⟨finIdx, c'⟩)) (A ⊔ B') ≤ ε/2/2 := fun hA => by
    rw [sup_inf_assoc_of_le _ hA, sup_comm, F.rel33 _ le_sup_left, inf_comm]
    exact (F.relBd24 _ le_sup_right).trans hR
  rw [inf_inf_distrib_right]
  exact (F.relBd38 _ _ _ _).trans (add_le_add (trace le_sup_left) (trace le_sup_right))
/-- 选取B满足NumHt3 -/
theorem relBd6 (ξ e:E) (c:ℝ) (β:ℕ → ℝ) (hB:NumHt3 F.K B) {ε:ℝ≥0∞} (hε:0 < ε) (n:ℕ) :
    ∃ B', NumHt3 F.K B' ∧ B' ≤ B ∧ ∀ i < n,
      F.rel ((F.U ⟨ξ+e, c-β i⟩ ⊔ B') ⊓ (F.U ⟨ξ-e, c+β i⟩ ⊔ B')) (F.U ⟨ξ, c⟩ ⊔ B) ≤ ε := by
  induction n with
  | zero => exact ⟨B, hB, le_rfl, by simp⟩
  | succ n ih =>
    obtain ⟨B₁, h₁, h₁', hTag_2⟩ := ih
    obtain ⟨B₂, h₂, -, hMulLeNonnegRight30⟩ := F.cellLeExp (ξ+e) (ξ-e) (c-β n) (c+β n) (θ := 1/2) (by norm_num) hB hε
    rw [(by module:(1-1/2:ℝ) • (ξ+e)+(1/2:ℝ) • (ξ-e) = ξ),
      (by ring:(1-1/2)*(c-β n)+1/2*(c+β n) = c)] at hMulLeNonnegRight30
    refine ⟨B₁ ⊓ B₂, h₁.degLeN h₂, inf_le_left.trans h₁', fun i hi => ?_⟩
    rcases (Nat.lt_succ_iff.1 hi).eq_or_lt with rfl | hi
    · exact (F.relBd17 (by gcongr <;> exact inf_le_right) _).trans hMulLeNonnegRight30
    · exact (F.relBd17 (by gcongr <;> exact inf_le_left) _).trans (hTag_2 i hi)
/-- 用并控制F.U -/
theorem addBd267 (ξ e:E) (c β:ℝ) (hB:NumHt3 F.K B) {η:ℝ} (hη:0 < η) :
    F.U ⟨ξ, c + -η⟩ ≤ (F.U ⟨ξ, c⟩ ⊔ B) ⊓ (F.U ⟨ξ+e, c-β⟩ ⊔ B) ⊔ (F.U ⟨ξ, c⟩ ⊔ B) ⊓ (F.U ⟨ξ-e, c+β⟩ ⊔ B) := by
  set W := (F.U ⟨ξ, c⟩ ⊔ B) ⊓ (F.U ⟨ξ+e, c-β⟩ ⊔ B) ⊔ (F.U ⟨ξ, c⟩ ⊔ B) ⊓ (F.U ⟨ξ-e, c+β⟩ ⊔ B)
  have hW:B ≤ W := le_sup_of_le_left (le_inf le_sup_right le_sup_right)
  refine F.aLeB13 fun ε hε => ?_
  have hε₂:0 < ε/2 := ENNReal.half_pos hε.ne'
  have hENNRealId16:0 < ε/2/2 := ENNReal.half_pos hε₂.ne'
  have lim:Tendsto (fun k:ℕ => k*η) atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const hη
  obtain ⟨k, hk₀, hk₁⟩ :=
    ((ENNReal.tendsto_nhds_zero.1 ((F.tendstoGtLow (ξ+e) (c-β) hB).comp lim) _ hENNRealId16).and
      (ENNReal.tendsto_nhds_zero.1 ((F.tendstoGtLow (ξ-e) (c+β) hB).comp lim) _ hENNRealId16)).exists
  obtain ⟨δ, hδ, hLe_2⟩: ∃ δ:ℝ≥0∞, 0 < δ ∧ (2*k+1) • δ ≤ ε/2 :=
    ⟨ε/2/(2*k+1:ℕ), ENNReal.div_pos hε₂.ne' (ENNReal.natCast_ne_top _), by
      rw [nsmul_eq_mul]; exact ENNReal.mul_div_le⟩
  obtain ⟨B', hB', hle, hm⟩ := F.relBd6 ξ e c (fun i => β+(k-i)*η) hB hδ (2*k+1)
  let a:ℕ → L := fun i => F.U ⟨ξ+e, c-(β+(k-i)*η)⟩ ⊔ B'
  let b:ℕ → L := fun i => F.U ⟨ξ-e, c+(β+(k-i)*η)⟩ ⊔ B'
  have cast: ∀ {i j:ℕ}, i ≤ j → (i:ℝ)*η ≤ j*η := fun h => by gcongr
  have ha:Monotone a := fun i j h => sup_le_sup_right (F.monotoneLe _ (by linarith [cast h])) _
  have hb:Antitone b := fun i j h => sup_le_sup_right (F.monotoneLe _ (by linarith [cast h])) _
  have existsSubMembershipAdjoinIff:F.U ⟨ξ, c + -η⟩ ≤ a 0 ⊔ (range (2*k+1)).sup (fun i => a i ⊓ b i) ⊔ b (2*k+1) := by
    refine uLeAdd ha hb (2*k) (fun i _ => ?_) le_sup_left
      fun i hi => le_sup_of_le_right (Finset.le_sup (f := fun i => a i ⊓ b i) (mem_range.2 (by omega)))
    have h := F.addLeLow (ξ+e) (ξ-e) (c-(β+(k-i)*η)) (c+(β+(k-(i+1:ℕ))*η)) (1/2)
      (by norm_num) B' hB'
    rw [(by module:(1-1/2:ℝ) • (ξ+e)+(1/2:ℝ) • (ξ-e) = ξ)] at h
    refine (F.monotoneLe _ (by push_cast; linarith)).trans (h.trans ?_)
    exact sup_le (sup_le_sup le_sup_left le_sup_left) (le_sup_of_le_left le_sup_right)
  have corner: ∀ i ∈ range (2*k+1), F.rel (a i ⊓ b i) W ≤ δ := fun i hi => by
    refine le_trans ?_ (hm i (mem_range.1 hi))
    rcases le_total i k with h | h
    · have:a i ⊓ b i ≤ F.U ⟨ξ+e, c-β⟩ ⊔ B :=
        inf_le_left.trans (sup_le_sup (F.monotoneLe _ (by linarith [cast h])) hle)
      exact (F.relBd24 _ le_sup_left).trans_eq (F.rel30 this _)
    · have:a i ⊓ b i ≤ F.U ⟨ξ-e, c+β⟩ ⊔ B :=
        inf_le_right.trans (sup_le_sup (F.monotoneLe _ (by linarith [cast h])) hle)
      exact (F.relBd24 _ le_sup_right).trans_eq (F.rel30 this _)
  have hRelEqBy:F.rel (a 0) W ≤ ε/2/2 := by
    rw [F.rel33 _ (hle.trans hW)]
    exact (F.mono (F.monotoneLe _ (by push_cast; linarith)) hW).trans hk₀
  have hRelEqBy_2:F.rel (b (2*k+1)) W ≤ ε/2/2 := by
    rw [F.rel33 _ (hle.trans hW)]
    exact (F.mono (F.monotoneLe _ (by push_cast; linarith)) hW).trans hk₁
  have mid:F.rel ((range (2*k+1)).sup fun i => a i ⊓ b i) W ≤ ε/2 :=
    (F.relBd44 _ _ _).trans ((sum_le_card_nsmul _ _ _ corner).trans (by rwa [card_range]))
  calc _ ≤ ε/2/2+ε/2+ε/2/2 := (F.relBd17 existsSubMembershipAdjoinIff W).trans <| (F.relBd27 _ _ _).trans <|
        (add_le_add) ((F.relBd27 _ _ _).trans (add_le_add hRelEqBy mid)) hRelEqBy_2
    _ = ε := by rw [add_right_comm, ENNReal.add_halves, ENNReal.add_halves]
/-- 由单调性得F.U ⟨ξ,c⟩≤W -/
theorem wBd3 (ξ:E) (c:ℝ) (hB:NumHt3 F.K B) {W:L} (hW:B ≤ W) (h: ∀ η > 0, F.U ⟨ξ, c + -η⟩ ≤ W) :
    F.U ⟨ξ, c⟩ ≤ W := by
  have hfin := F.relNe ⟨ξ, c⟩ hB
  have key: ∀ η > 0, F.rel (F.U ⟨ξ, c⟩) W + .ofReal (Real.exp (-η))*F.rel (F.U ⟨ξ, c⟩) B ≤ F.rel (F.U ⟨ξ, c⟩) B :=
    fun η hη => by
    rw [← F.scale ⟨ξ, c⟩ (-η) B hB]
    calc _ ≤ F.rel (F.U ⟨ξ, c⟩ ⊔ B) (F.U ⟨ξ, c + -η⟩ ⊔ B)+F.rel (F.U ⟨ξ, c + -η⟩ ⊔ B) B :=
          (add_le_add) (F.mono le_sup_left (sup_le (h η hη) hW)) (F.relBd17 le_sup_left _)
      _ = _ := by rw [← F.add le_sup_right (sup_le_sup_right (F.monotoneLe _ (by linarith)) _), F.sup]
  have lim:Tendsto (fun η:ℝ => F.rel (F.U ⟨ξ, c⟩) W + .ofReal (Real.exp (-η))*F.rel (F.U ⟨ξ, c⟩) B) (𝓝[>] 0)
      (𝓝 (F.rel (F.U ⟨ξ, c⟩) W + .ofReal (Real.exp (-0))*F.rel (F.U ⟨ξ, c⟩) B)) :=
    tendsto_const_nhds.add (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal
      (((by fun_prop:Continuous fun η:ℝ => Real.exp (-η)).tendsto 0).mono_left nhdsWithin_le_nhds)) (.inr hfin))
  have h0 := le_of_tendsto lim (eventually_nhdsWithin_of_forall key)
  rw [neg_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul] at h0
  exact F.strict (le_zero_iff.1 ((ENNReal.add_le_add_iff_right hfin).1 (h0.trans_eq (zero_add _).symm)))
/-- 用并控制F.U -/
theorem split (ξ e:E) (c β:ℝ) (hB:NumHt3 F.K B) :
    F.U ⟨ξ, c⟩ ≤ (F.U ⟨ξ, c⟩ ⊔ B) ⊓ (F.U ⟨ξ+e, c-β⟩ ⊔ B) ⊔ (F.U ⟨ξ, c⟩ ⊔ B) ⊓ (F.U ⟨ξ-e, c+β⟩ ⊔ B) :=
  F.wBd3 ξ c hB (le_sup_of_le_left (le_inf le_sup_right le_sup_right)) fun _ hη => F.addBd267 ξ e c β hB hη
end NormProd2
end APF.FlatR.IsModularSupLeSupRight
end
end

/- P.M34025 -/
section
open Finset
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR.IsModularSupLeSupRight
/-- 由rel和of_le构造sub129 -/
def sub129 (M:CMS.{0} ℚ):LatLeDual (M.toSMS.Sub Unit) where
  rel := M.rel
  of_le := M.rel_eq_zero_of_le
  inf := M.rel_inf
  sup A B := by simpa only [SMS.Sub.matEqS, SMS.Sub.comapIffVal4] using M.rel_map 1 A B
  add := M.rel_add
  strict := M.strict
section unifEqRoot
variable {C R:Type} [Preorder C] [Preorder R] {r r':PreTag C R} {ι κ infPlace:Type}
  [Fintype ι] [Fintype κ] [Fintype infPlace]
/-- 将detNeZero2值化为univ.sup U -/
theorem matEqUniv {M:SMS.{0} ℚ} (U:ι → M.Sub Unit):detNeZero2 (fun _ _ => 1) U = univ.sup U := by
  have e:(fun _ _ => 1:Matrix Unit Unit ℚ) = 1 := by ext; simp
  exact congrArg _ (funext fun i => (congrArg (SMS.Sub.map · (U i)) e).trans (SMS.Sub.matEqS _))
/-- 将mvPIffEval值化为univ.inf K -/
theorem matEqUniv2 {M:SMS.{0} ℚ} (K:κ → M.Sub Unit):mvPIffEval (fun _ _ => 1) K = univ.inf K := by
  have e:(fun _ _ => 1:Matrix Unit Unit ℚ) = 1 := by ext; simp
  exact congrArg _ (funext fun k => (congrArg (SMS.Sub.comap · (K k)) e).trans (SMS.Sub.comapIffVal4 _))
/-- 改写验证ρ.SubInfCases -/
theorem lowA5 (ρ:MonTag r) (ρ':MonTag r') (b₀:infPlace → R) (a:ι → C) (b:κ → R) :
    ρ.SubInfCases ρ' b₀ Unit (ρ.high a ⊓ ρ.low b ⊔ ρ.low b₀) (ρ'.high a ⊓ ρ'.low b ⊔ ρ'.low b₀) := by
  have h := MonTag.SubInfCases.basic (ρ := ρ) (ρ' := ρ') (b₀ := b₀) a b (fun (_:Unit) _ => 1) (fun _ _ => 1)
    (1:Matrix Unit Unit ℚ)
  rwa [matEqUniv, matEqUniv, matEqUniv2, matEqUniv2, SMS.Sub.matEqS, SMS.Sub.matEqS, SMS.Sub.nId,
    SMS.Sub.nId] at h
/-- 化简验证ρ.SubInfCases -/
theorem low7 (ρ:MonTag r) (ρ':MonTag r') (b₀:infPlace → R) (u:C) :
    ρ.SubInfCases ρ' b₀ Unit (ρ.U u ⊔ ρ.low b₀) (ρ'.U u ⊔ ρ'.low b₀) := by
  simpa [MonTag.high, MonTag.low] using lowA5 ρ ρ' b₀ (fun _:Unit => u) (Empty.elim:Empty → R)
/-- 化简验证ρ.SubInfCases -/
theorem low8 (ρ:MonTag r) (ρ':MonTag r') (b₀:infPlace → R) (a:ι → C) (k:R) :
    ρ.SubInfCases ρ' b₀ Unit (ρ.high a ⊓ ρ.K k ⊔ ρ.low b₀) (ρ'.high a ⊓ ρ'.K k ⊔ ρ'.low b₀) := by
  simpa [MonTag.low] using lowA5 ρ ρ' b₀ a (fun _:Unit => k)
/-- 双向比较，将ρ.high化为并 -/
theorem elimE27 (ρ:MonTag r) (u:C) (a:ι → C):ρ.high (fun o:Option ι => o.elim u a) = ρ.U u ⊔ ρ.high a :=
  le_antisymm
    (Finset.sup_le fun o _ => o.rec le_sup_left fun i => le_sup_of_le_right (le_sup (f := ρ.U ∘ a) (mem_univ i)))
    (sup_le (le_sup (f := ρ.U ∘ fun o:Option ι => o.elim u a) (mem_univ none))
      (Finset.sup_le fun i _ => le_sup (f := ρ.U ∘ fun o:Option ι => o.elim u a) (mem_univ (some i))))
/-- 双向比较，将ρ.low化为交 -/
theorem low9 (ρ:MonTag r) (k:R) (b:κ → R):ρ.low (fun o:Option κ => o.elim k b) = ρ.K k ⊓ ρ.low b :=
  le_antisymm (le_inf (inf_le (f := ρ.K ∘ fun o:Option κ => o.elim k b) (mem_univ none))
      (Finset.le_inf fun i _ => inf_le (f := ρ.K ∘ fun o:Option κ => o.elim k b) (mem_univ (some i))))
    (Finset.le_inf fun o _ => o.rec inf_le_left fun i => inf_le_of_right_le (inf_le (mem_univ i)))
/-- 将ρ.high化为并 -/
theorem tagEq2 (ρ:MonTag r) (u u':C):ρ.high ![u, u'] = ρ.U u ⊔ ρ.U u' := by
  simp [MonTag.high, Finset.univ_fin2]
/-- 推出ρ.low ![k,k']=ρ.K k⊓ρ.K k' -/
theorem low12 (ρ:MonTag r) (k k':R):ρ.low ![k, k'] = ρ.K k ⊓ ρ.K k' := by
  simp [MonTag.low, Finset.univ_fin2]
/-- 推出0≤r.mat112 b a -/
theorem matNonneg24 (r:PreTag C R) (b:κ → R) (a:ι → C):0 ≤ r.mat112 b a := NNReal.coe_nonneg _
/-- 将mat112值化为r.mat112 b a -/
theorem mat325 (ρ:MonTag r) (b:κ → R) (a:ι → C) (i:ι) :
    r.mat112 b (fun o:Option ι => o.elim (a i) a) = r.mat112 b a := by
  refine (ENNReal.ofReal_eq_ofReal_iff (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)).1
    ((ρ.relEqReal7 _ _).symm.trans (Eq.trans ?_ (ρ.relEqReal7 _ _)))
  rw [elimE27, sup_eq_right.2 (show ρ.U (a i) ≤ ρ.high a from le_sup (f := ρ.U ∘ a) (mem_univ i))]
/-- 将mat112值化为r.mat112 b a -/
theorem mat356 (ρ:MonTag r) (b:κ → R) (a:ι → C) (k:κ) :
    r.mat112 (fun o:Option κ => o.elim (b k) b) a = r.mat112 b a := by
  refine (ENNReal.ofReal_eq_ofReal_iff (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)).1
    ((ρ.relEqReal7 _ _).symm.trans (Eq.trans ?_ (ρ.relEqReal7 _ _)))
  rw [low9, inf_eq_right.2 (show ρ.low b ≤ ρ.K (b k) from inf_le (mem_univ k))]
variable (hN: ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (b:κ → R) (a:ι → C) (m:Matrix κ ι ℚ),
  r'.N b a m = 1*r.N b a m) (ρ:MonTag r) (ρ':MonTag r')
include hN
/-- 用交与并展开rel -/
theorem rel40 (u₀ u₁ u:C) (k:R) (b:κ → R) (i:κ) (hi:b i ≤ k) :
    ρ'.M.rel ((ρ'.U u₀ ⊔ ρ'.low b) ⊓ (ρ'.U u₁ ⊔ ρ'.low b)) (ρ'.U u ⊔ ρ'.K k) =
      ρ.M.rel ((ρ.U u₀ ⊔ ρ.low b) ⊓ (ρ.U u₁ ⊔ ρ.low b)) (ρ.U u ⊔ ρ.K k) := by
  have word: ∀ {r:PreTag C R} (ρ:MonTag r),
      ρ.M.rel ((ρ.U u₀ ⊔ ρ.low b) ⊓ (ρ.U u₁ ⊔ ρ.low b)) (ρ.U u ⊔ ρ.K k) =
        ρ.M.rel ((ρ.U u₀ ⊔ ρ.low b) ⊓ (ρ.U u₁ ⊔ ρ.low b))
          (ρ.U u ⊔ ρ.low b ⊔ (ρ.high ![u₀, u] ⊓ ρ.K k ⊔ ρ.low b)) := fun ρ =>
    (sub129 ρ.M).rel22
      (inf_le_left.trans (sup_le_sup_right (le_sup (f := ρ.U ∘ ![u₀, u]) (mem_univ 0)) _))
      (le_sup (f := ρ.U ∘ ![u₀, u]) (mem_univ 1)) ((inf_le (mem_univ i)).trans (ρ.monotone10 hi))
  rw [word, word, MonTag.SubInfCases.ideal5 hN ((low7 ρ ρ' b u₀).inf (low7 ρ ρ' b u₁))
    ((low7 ρ ρ' b u).sup (low8 ρ ρ' b _ k)), ENNReal.coe_one, one_mul]
/-- 用交与并展开rel -/
theorem rel44 (k₀ k₁ k:R) (u:C) (a:ι → C) (i:ι) (hi:u ≤ a i) :
    ρ'.M.rel (ρ'.K k ⊓ ρ'.U u) (ρ'.K k₀ ⊓ ρ'.high a ⊔ ρ'.K k₁ ⊓ ρ'.high a) =
      ρ.M.rel (ρ.K k ⊓ ρ.U u) (ρ.K k₀ ⊓ ρ.high a ⊔ ρ.K k₁ ⊓ ρ.high a) := by
  let b:Unit → R := fun _ => k₀
  have word: ∀ {r:PreTag C R} (ρ:MonTag r),
      ρ.M.rel (ρ.K k ⊓ ρ.U u) (ρ.K k₀ ⊓ ρ.high a ⊔ ρ.K k₁ ⊓ ρ.high a) =
        ρ.M.rel (ρ.high (fun _:Unit => u) ⊓ ρ.K k ⊔ ρ.low b)
          ((ρ.high a ⊓ ρ.K k₀ ⊔ ρ.low b) ⊔ (ρ.high a ⊓ ρ.K k₁ ⊔ ρ.low b)) := fun ρ => by
    have e:ρ.high (fun _:Unit => u) = ρ.U u := by simp [MonTag.high]
    rw [e, ← sup_sup_distrib_right, inf_comm (ρ.U u), inf_comm (ρ.high a), inf_comm (ρ.high a)]
    exact (sub129 ρ.M).rel37 (S := ρ.high a)
      (inf_le_right.trans ((ρ.monotone7 hi).trans (le_sup (f := ρ.U ∘ a) (mem_univ i))))
      (sup_le inf_le_right inf_le_right) (le_sup_of_le_left (inf_le_inf_right _ (inf_le (mem_univ ()))))
  rw [word, word, MonTag.SubInfCases.ideal5 hN (low8 ρ ρ' b _ k) ((low8 ρ ρ' b a k₀).sup (low8 ρ ρ' b a k₁)),
    ENNReal.coe_one, one_mul]
end unifEqRoot
/-- 以Tag.up c为首项构造tag5 -/
def tag5 (C:Type) (c:ℝ):Tag C →o Tag C := ⟨Tag.up c, fun _ _ h => ⟨h.1, add_le_add_left h.2 c⟩⟩
/-- 将exAlgClos写作t.exAlgClos.up值 -/
theorem tagNegAddEq {C:Type} (c:ℝ) (t:Tag C):(t.up c).exAlgClos = t.exAlgClos.up (-c) := Tag.ext rfl (neg_add _ _)
variable {C R:Type} {r:CardMono C R} (h:r.LocSm2) (ρ:MonTag r) {ι κ:Type} [Fintype ι] [Fintype κ]
include h
/-- 把N化为积 -/
theorem pullEqMul2 (c:ℝ) (b:κ → Tag R) (a:ι → Tag C) (m:Matrix κ ι ℚ) :
    (r.pull (tag5 C c) (tag5 R c)).N b a m = 1*r.N b a m := by
  refine NNReal.eq ?_
  change (r.N (Tag.up c ∘ b) (Tag.up c ∘ a) m:ℝ) = _
  rw [h.col, h.row, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, one_mul]
/-- 将ρ.M.rel化为积 -/
theorem relEqOfReal (c:ℝ) (a:ι → Tag C) (b:κ → Tag R) :
    ρ.M.rel (ρ.high (Tag.up c ∘ a)) (ρ.low b) = .ofReal (Real.exp c)*ρ.M.rel (ρ.high a) (ρ.low b) := by
  rw [ρ.relEqReal7, ρ.relEqReal7, ← ENNReal.ofReal_mul (Real.exp_pos c).le]
  exact congrArg _ (h.col _ _ _ _)
/-- 将ρ.M.rel化为积 -/
theorem relEqOfReal2 (c:ℝ) (a:ι → Tag C) (b:κ → Tag R) :
    ρ.M.rel (ρ.high a) (ρ.low (Tag.up c ∘ b)) = .ofReal (Real.exp (-c))*ρ.M.rel (ρ.high a) (ρ.low b) := by
  rw [ρ.relEqReal7, ρ.relEqReal7, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact congrArg _ (h.row _ _ _ _)
end APF.FlatR.IsModularSupLeSupRight
end
end

/- P.M11185 -/
section
open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- 要求TagIcc含mat95及tagMatrix -/
structure TagIcc (r:CardMono E E):Prop where
  mat95:r.LocSm2
  tagMatrix: ∀ {ι κ} [Fintype ι] [Fintype κ] (b:κ → Tag E) (a:ι → Tag E) (m:Matrix κ (Option ι) ℚ)
    (ξ finIdx:E) (β β' θ:ℝ), θ ∈ Set.Icc (0:ℝ) 1 →
    (r.N b (fun o => o.elim ⟨(1-θ) • ξ+θ • finIdx, (1-θ)*β+θ*β'⟩ a) m:ℝ) ≤
      (r.N b (fun o => o.elim ⟨ξ, β⟩ a) m:ℝ)^(1-θ)*(r.N b (fun o => o.elim ⟨finIdx, β'⟩ a) m:ℝ)^θ
  tagMatrix_2: ∀ {ι κ} [Fintype ι] [Fintype κ] (b:κ → Tag E) (a:ι → Tag E) (m:Matrix (Option κ) ι ℚ)
    (ζ ζ':E) (β β' θ:ℝ), θ ∈ Set.Icc (0:ℝ) 1 →
    (r.N (fun o => o.elim ⟨(1-θ) • ζ+θ • ζ', (1-θ)*β+θ*β'⟩ b) a m:ℝ) ≤
      (r.N (fun o => o.elim ⟨ζ, β⟩ b) a m:ℝ)^(1-θ)*(r.N (fun o => o.elim ⟨ζ', β'⟩ b) a m:ℝ)^θ
  pair: ∀ ξ ζ, r.ackMem ⟨ζ, 0⟩ ⟨ξ, 0⟩ = Real.exp (‖ξ-ζ‖ ^ 2/2)
namespace TagIcc
variable {r:CardMono E E} (h:TagIcc r) (ρ:MonTag r) {ι κ:Type} [Fintype ι] [Fintype κ]
include h
/-- 逐点得TagIcc r.matGroup -/
theorem matGroup:TagIcc r.matGroup where
  mat95 := h.mat95.matGroup
  tagMatrix b a m ξ finIdx β β' θ hθ := by
    have e: ∀ t:Tag E, (Tag.exAlgClos ∘ fun o => o.elim t a) = fun o:Option _ => o.elim t.exAlgClos (Tag.exAlgClos ∘ a) :=
      fun t => funext fun o => by cases o <;> rfl
    have := h.tagMatrix_2 (Tag.exAlgClos ∘ a) (Tag.exAlgClos ∘ b) m.transpose ξ finIdx (-β) (-β') θ hθ
    rw [(by ring:(1-θ) * -β+θ * -β' = -((1-θ)*β+θ*β'))] at this
    simp only [PreTag.tagE, e]
    exact this
  tagMatrix_2 b a m ξ finIdx β β' θ hθ := by
    have e: ∀ t:Tag E, (Tag.exAlgClos ∘ fun o => o.elim t b) = fun o:Option _ => o.elim t.exAlgClos (Tag.exAlgClos ∘ b) :=
      fun t => funext fun o => by cases o <;> rfl
    have := h.tagMatrix (Tag.exAlgClos ∘ a) (Tag.exAlgClos ∘ b) m.transpose ξ finIdx (-β) (-β') θ hθ
    rw [(by ring:(1-θ) * -β+θ * -β' = -((1-θ)*β+θ*β'))] at this
    simp only [PreTag.tagE, e]
    exact this
  pair ξ ζ := by
    rw [norm_sub_rev, ← h.pair, PreTag.ackMem, PreTag.tagE, Matrix.transpose_one]
    simp only [PreTag.ackMem, Function.comp_def, Tag.exAlgClos, neg_zero]
/-- 把r.ackMem化为指数 -/
theorem ackEqExp (ξ ζ:E) (c d:ℝ):r.ackMem ⟨ζ, d⟩ ⟨ξ, c⟩ = Real.exp (c-d + ‖ξ-ζ‖ ^ 2/2) := by
  have hc := h.mat95.col (fun _:Unit => (⟨ζ, d⟩:Tag E)) (fun _:Unit => (⟨ξ, 0⟩:Tag E)) 1 c
  have hr := h.mat95.row (fun _:Unit => (⟨ζ, 0⟩:Tag E)) (fun _:Unit => (⟨ξ, 0⟩:Tag E)) 1 d
  simp only [Function.comp_def, Tag.up, zero_add] at hc hr
  rw [PreTag.ackMem, hc, hr, sub_eq_add_neg, Real.exp_add, Real.exp_add, ← h.pair, mul_assoc]
  rfl
/-- 用并控制ρ.U -/
theorem addLeLow (ξ finIdx:E) (c c':ℝ) {θ:ℝ} (hθ:θ ∈ Set.Icc (0:ℝ) 1) (b:κ → Tag E) :
    ρ.U ⟨(1-θ) • ξ+θ • finIdx, (1-θ)*c+θ*c'⟩ ≤ ρ.U ⟨ξ, c⟩ ⊔ ρ.U ⟨finIdx, c'⟩ ⊔ ρ.low b := by
  let a:Fin 2 → Tag E := ![⟨ξ, c⟩, ⟨finIdx, c'⟩]
  have hN:r.mat112 b (fun o:Option (Fin 2) => o.elim _ a) ≤
      r.mat112 b (fun o:Option (Fin 2) => o.elim (a 0) a)^(1-θ) *
        r.mat112 b (fun o:Option (Fin 2) => o.elim (a 1) a)^θ := h.tagMatrix b a (fun _ _ => 1) ξ finIdx c c' θ hθ
  rw [IsModularSupLeSupRight.mat325 ρ, IsModularSupLeSupRight.mat325 ρ, ← Real.rpow_add' (IsModularSupLeSupRight.matNonneg24 r b a) (by simp), sub_add_cancel,
    Real.rpow_one] at hN
  have hrel := ENNReal.ofReal_le_ofReal hN
  rw [← ρ.relEqReal7, ← ρ.relEqReal7, IsModularSupLeSupRight.elimE27] at hrel
  rw [← IsModularSupLeSupRight.tagEq2]
  exact (IsModularSupLeSupRight.sub129 ρ.M).aBd3 hrel ((ρ.relEqReal7 _ _).trans_ne ENNReal.ofReal_ne_top)
/-- 用ρ.K控制交 -/
theorem addBd219 (ζ ζ':E) (d d':ℝ) {θ:ℝ} (hθ:θ ∈ Set.Icc (0:ℝ) 1) (a:ι → Tag E) :
    ρ.K ⟨ζ, d⟩ ⊓ ρ.K ⟨ζ', d'⟩ ⊓ ρ.high a ≤ ρ.K ⟨(1-θ) • ζ+θ • ζ', (1-θ)*d+θ*d'⟩ := by
  let b:Fin 2 → Tag E := ![⟨ζ, d⟩, ⟨ζ', d'⟩]
  have hN:r.mat112 (fun o:Option (Fin 2) => o.elim _ b) a ≤
      r.mat112 (fun o:Option (Fin 2) => o.elim (b 0) b) a^(1-θ) *
        r.mat112 (fun o:Option (Fin 2) => o.elim (b 1) b) a^θ := h.tagMatrix_2 b a (fun _ _ => 1) ζ ζ' d d' θ hθ
  rw [IsModularSupLeSupRight.mat356 ρ, IsModularSupLeSupRight.mat356 ρ, ← Real.rpow_add' (IsModularSupLeSupRight.matNonneg24 r b a) (by simp), sub_add_cancel,
    Real.rpow_one] at hN
  have hrel := ENNReal.ofReal_le_ofReal hN
  rw [← ρ.relEqReal7, ← ρ.relEqReal7, IsModularSupLeSupRight.low9] at hrel
  rw [← IsModularSupLeSupRight.low12]
  exact (IsModularSupLeSupRight.sub129 ρ.M).evalE3.aBd3 (A := OrderDual.toDual _) (B := OrderDual.toDual (ρ.low b))
    (C := OrderDual.toDual (ρ.high a)) hrel ((ρ.relEqReal7 a b).trans_ne ENNReal.ofReal_ne_top)
/-- 由U和K构造sub152 -/
private def sub152:IsModularSupLeSupRight.NormProd2 E (ρ.Sub Unit) where
  __ := IsModularSupLeSupRight.sub129 ρ.M
  U := ρ.U
  K := ρ.K
  monotone7 := ρ.monotone7
  monotone10 := ρ.monotone10
  pair ξ ζ c d := (ρ.relEqReal3 _ _).trans (by rw [h.ackEqExp])
  addLeLow ξ finIdx c c' θ hθ := by
    rintro _ ⟨κ, _, b, rfl⟩
    exact h.addLeLow ρ ξ finIdx c c' hθ b
  addBd219 ζ ζ' d d' θ hθ := by
    rintro _ ⟨ι, _, a, rfl⟩
    exact h.addBd219 ρ ζ ζ' d d' hθ a
  scale u c := by
    rintro _ ⟨κ, _, b, rfl⟩
    have := IsModularSupLeSupRight.relEqOfReal h.mat95 ρ c (fun _:Unit => u) b
    simp only [MonTag.high, univ_unique, sup_singleton, Function.comp_apply] at this
    exact this
  shift u₀ u₁ u k _ _ b i hi c :=
    IsModularSupLeSupRight.rel40 (IsModularSupLeSupRight.pullEqMul2 h.mat95 c) ρ (ρ.pull (IsModularSupLeSupRight.tag5 E c) (IsModularSupLeSupRight.tag5 E c)) u₀ u₁ u k b i hi
/-- 由t和t构造sub159 -/
private def sub159:IsModularSupLeSupRight.NormProd2 E (ρ.Sub Unit)ᵒᵈ where
  __ := (IsModularSupLeSupRight.sub129 ρ.M).evalE3
  U t := OrderDual.toDual (ρ.K t.exAlgClos)
  K t := OrderDual.toDual (ρ.U t.exAlgClos)
  monotone7 _ _ h := ρ.monotone10 ⟨h.1.symm, neg_le_neg h.2⟩
  monotone10 _ _ h := ρ.monotone7 ⟨h.1.symm, neg_le_neg h.2⟩
  pair ξ ζ c d := (ρ.relEqReal3 _ _).trans (by rw [Tag.exAlgClos, Tag.exAlgClos, h.ackEqExp, norm_sub_rev]; congr 2; ring)
  addLeLow ξ finIdx c c' θ hθ := by
    rintro _ ⟨κ, _, b, rfl⟩
    exact (h.addBd219 ρ ξ finIdx (-c) (-c') hθ (Tag.exAlgClos ∘ b)).trans (ρ.monotone10 ⟨rfl, by simp only [Tag.exAlgClos]; linarith⟩)
  addBd219 ζ ζ' d d' θ hθ := by
    rintro _ ⟨ι, _, a, rfl⟩
    have := h.addLeLow ρ ζ ζ' (-d) (-d') hθ (Tag.exAlgClos ∘ a)
    rw [(by ring:(1-θ) * -d+θ * -d' = -((1-θ)*d+θ*d'))] at this
    exact this
  scale u c := by
    rintro _ ⟨κ, _, b, rfl⟩
    have := IsModularSupLeSupRight.relEqOfReal2 h.mat95 ρ (-c) (Tag.exAlgClos ∘ b) (fun _:Unit => u.exAlgClos)
    simp only [MonTag.low, univ_unique, inf_singleton, Function.comp_apply, neg_neg, ← IsModularSupLeSupRight.tagNegAddEq] at this
    exact this
  shift u₀ u₁ u k _ _ b i hi c := by
    have := IsModularSupLeSupRight.rel44 (IsModularSupLeSupRight.pullEqMul2 h.mat95 (-c)) ρ (ρ.pull (IsModularSupLeSupRight.tag5 E (-c)) (IsModularSupLeSupRight.tag5 E (-c)))
      u₀.exAlgClos u₁.exAlgClos u.exAlgClos k.exAlgClos (Tag.exAlgClos ∘ b) i ⟨hi.1.symm, neg_le_neg hi.2⟩
    simp only [Function.comp_def, IsModularSupLeSupRight.tagNegAddEq]
    exact this
/-- 按定义证极限为零 -/
theorem tendstoGtRel7 (ξ finIdx:E) (c c':ℝ) {θ:ℝ} (hθ:θ ∈ Set.Icc (0:ℝ) 1) (b:κ → Tag E) :
    Tendsto (fun R:ℝ => ρ.M.rel ((ρ.U ⟨ξ, c⟩ ⊔ ρ.K ⟨0, -R⟩) ⊓ (ρ.U ⟨finIdx, c'⟩ ⊔ ρ.K ⟨0, -R⟩) ⊓
        (ρ.U ⟨ξ, c⟩ ⊔ ρ.U ⟨finIdx, c'⟩))
      (ρ.U ⟨(1-θ) • ξ+θ • finIdx, (1-θ)*c+θ*c'⟩ ⊔ ρ.low b)) atTop (𝓝 0) :=
  (h.sub152 ρ).tendstoGtRel3 ξ finIdx c c' hθ ⟨_, _, b, rfl⟩
/-- 用并控制ρ.U -/
theorem lowBd6 (ξ e:E) (c β:ℝ) (b:κ → Tag E) :
    ρ.U ⟨ξ, c⟩ ≤ (ρ.U ⟨ξ, c⟩ ⊔ ρ.low b) ⊓ (ρ.U ⟨ξ+e, c-β⟩ ⊔ ρ.low b) ⊔
      (ρ.U ⟨ξ, c⟩ ⊔ ρ.low b) ⊓ (ρ.U ⟨ξ-e, c+β⟩ ⊔ ρ.low b) :=
  (h.sub152 ρ).split ξ e c β ⟨_, _, b, rfl⟩
/-- 用ρ.K控制交 -/
theorem addBd230 (ζ e:E) (d β:ℝ) (a:ι → Tag E) :
    (ρ.high a ⊓ ρ.K ⟨ζ+e, d-β⟩ ⊔ ρ.K ⟨ζ, d⟩) ⊓ (ρ.high a ⊓ ρ.K ⟨ζ-e, d+β⟩ ⊔ ρ.K ⟨ζ, d⟩) ≤ ρ.K ⟨ζ, d⟩ := by
  have hS:IsModularSupLeSupRight.NumHt3 (h.sub159 ρ).K (OrderDual.toDual (ρ.high a)) :=
    ⟨_, _, Tag.exAlgClos ∘ a, congrArg (fun a => OrderDual.toDual (ρ.high a)) (funext fun i => Tag.ext rfl (neg_neg _).symm)⟩
  have key:(ρ.K ⟨ζ, - -d⟩ ⊓ ρ.high a ⊔ ρ.K ⟨ζ+e, -(-d - -β)⟩ ⊓ ρ.high a) ⊓
      (ρ.K ⟨ζ, - -d⟩ ⊓ ρ.high a ⊔ ρ.K ⟨ζ-e, -(-d + -β)⟩ ⊓ ρ.high a) ≤ ρ.K ⟨ζ, - -d⟩ :=
    (h.sub159 ρ).split ζ e (-d) (-β) hS
  rw [neg_neg, (by ring: -(-d - -β) = d-β), (by ring: -(-d + -β) = d+β)] at key
  rw [sup_comm (_ ⊓ ρ.K ⟨ζ+e, d-β⟩), sup_inf_assoc_of_le _ le_sup_right]
  refine sup_le le_rfl (le_trans (le_inf ?_ ?_) key)
  · exact inf_le_left.trans (le_sup_of_le_right (inf_comm _ _).le)
  · rw [sup_comm (ρ.K ⟨ζ, d⟩ ⊓ _), inf_comm (ρ.K ⟨ζ-e, d+β⟩), ← sup_inf_assoc_of_le _ inf_le_left]
    exact le_inf inf_le_right (inf_le_left.trans inf_le_left)
end TagIcc
end APF.FlatR
end
end

/- P.M34156 -/
section
open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- 取mvPEqLam为ξ+y•e -/
def mvPEqLam (ξ e:E) (y:ℝ):E := ξ+y • e
/-- 由ρ.evRange构造zRange -/
abbrev MonTag.zRange {r:CardMono E E} (ρ:MonTag r) (e:E) (b:ℝ) (a:Tag E):ρ.Sub Unit :=
  ρ.evRange ⟨0, 0⟩ (mvPEqLam a.c e) a.h b
namespace MonTag
variable {r:CardMono E E} (ρ:MonTag r)
/-- 用并控制ρ.zRange -/
private theorem partBd (e:E) (b:ℝ) (a:Tag E) {y:ℝ} (hy:0 ≤ y) :
    ρ.zRange e b a ≤ ρ.U ⟨a.c+y • e, a.h-y*b⟩ ⊔ ρ.K ⟨0, 0⟩ :=
  (ρ.isGLBEqMul _ _ _ _).1 ⟨y, hy, rfl⟩
/-- 推出X≤ρ.zRange e b a -/
private theorem xBd17 {e:E} {b:ℝ} {a:Tag E} {X:ρ.Sub Unit}
    (hX: ∀ y, 0 ≤ y → X ≤ ρ.U ⟨a.c+y • e, a.h-y*b⟩ ⊔ ρ.K ⟨0, 0⟩):X ≤ ρ.zRange e b a :=
  (ρ.isGLBEqMul _ _ _ _).2 fun _ ⟨y, hy, hA⟩ => hA ▸ hX y hy
/-- 用ρ.zRange控制ρ.K -/
private theorem leSupRightLe6 (e:E) (b:ℝ) (a:Tag E):ρ.K ⟨0, 0⟩ ≤ ρ.zRange e b a :=
  ρ.xBd17 fun _ _ => le_sup_right
/-- 用并控制ρ.zRange -/
private theorem partLeRflLe (e:E) (b:ℝ) (a:Tag E):ρ.zRange e b a ≤ ρ.U a ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using ρ.partBd e b a le_rfl
/-- 用并控制ρ.zRange -/
private theorem addBd663 (e:E) (b:ℝ) (a:Tag E) :
    ρ.zRange e b a ≤ ρ.U ⟨a.c+e, a.h-b⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using ρ.partBd e b a zero_le_one
/-- 高斯模型中函数反单调 -/
private theorem antitoneGt8 (e:E) (a:Tag E):Antitone fun b => ρ.zRange e b a :=
  fun _ _ hb => ρ.univ2 _ _ le_rfl hb
/-- 改写证ρ.M.rel与∞不等 -/
private theorem relNe5 (e:E) (a:Tag E) (b b':ℝ):ρ.M.rel (ρ.zRange e b a) (ρ.zRange e b' a) ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (ρ.M.relBd11 (ρ.partLeRflLe e b a) (ρ.leSupRightLe6 e b' a))
  rw [ρ.M.relE, ρ.relEqReal3]
  exact ENNReal.ofReal_ne_top
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- 将low值化为ρ.K k -/
private theorem low4 (k:Tag E):ρ.low (fun _:Unit => k) = ρ.K k := by simp [low]
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- 推出ρ.U (a i)≤ρ.high a -/
private theorem leSupUnivLe4 {ι:Type} [Fintype ι] (a:ι → Tag E) (i:ι):ρ.U (a i) ≤ ρ.high a :=
  le_sup (f := ρ.U ∘ a) (mem_univ i)
end MonTag
namespace TagIcc
variable {r:CardMono E E} (h:TagIcc r) (ρ:MonTag r) {ι κ:Type} [Fintype ι] [Fintype κ]
include h
/-- 把ρ.M.rel化为指数 -/
private theorem relEqReal32 (ξ ζ:E) (c d:ℝ) :
    ρ.M.rel (ρ.U ⟨ξ, c⟩) (ρ.K ⟨ζ, d⟩) = ENNReal.ofReal (Real.exp (c-d + ‖ξ-ζ‖ ^ 2/2)) := by
  rw [ρ.relEqReal3, h.ackEqExp]
/-- 化简验证ρ.M.SuccH -/
private theorem eNNRealOfRealZeroGt {α:Type} {l:Filter α} {ξ ζ:α → E} {c d:α → ℝ}
    (hl:Tendsto (fun x => c x-d x + ‖ξ x-ζ x‖ ^ 2/2) l atBot) :
    ρ.M.SuccH l (fun x => ρ.U ⟨ξ x, c x⟩) fun x => ρ.K ⟨ζ x, d x⟩ := by
  simpa only [MSys.SuccH, h.relEqReal32 ρ, ENNReal.ofReal_zero, Function.comp_apply] using
    ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp hl)
/-- 验证并满足ρ.M.SuccH -/
private theorem atTopGtInf (e:E) (b:ℝ) (a:Tag E) {x:ℝ} (hx:0 < x) {Y:Finset ℝ}
    (hY: ∀ y ∈ Y, 0 ≤ y ∧ y ≤ x) :
    ρ.M.SuccH atTop
      (fun R:ℝ => (ρ.U a ⊔ ρ.K ⟨0, -R⟩) ⊓ (ρ.U ⟨a.c+x • e, a.h-x*b⟩ ⊔ ρ.K ⟨0, -R⟩))
      fun _ => Y.inf fun y => ρ.U ⟨mvPEqLam a.c e y, a.h-y*b⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  refine .infGt fun y hy => ?_
  have hθ:y/x ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg (hY y hy).1 hx.le, (div_le_one hx).2 (hY y hy).2⟩
  have hc:(1-y/x) • a.c+(y/x) • (a.c+x • e) = mvPEqLam a.c e y := by
    rw [smul_add, smul_smul, div_mul_cancel₀ _ hx.ne', ← add_assoc, ← add_smul, sub_add_cancel, one_smul, mvPEqLam]
  have hh:(1-y/x)*a.h+y/x*(a.h-x*b) = a.h-y*b := by field_simp; ring
  have hC := h.tendstoGtRel7 ρ a.c (a.c+x • e) a.h (a.h-x*b) hθ fun _:Unit => ⟨0, 0⟩
  rw [hc, hh, ρ.low4] at hC
  have hK:ρ.M.SuccH atTop (fun R:ℝ => ρ.K ⟨0, -R⟩) fun _ => ρ.U ⟨mvPEqLam a.c e y, a.h-y*b⟩ ⊔ ρ.K ⟨0, 0⟩ :=
    .lam2 ((eventually_ge_atTop 0).mono fun R hR => le_sup_of_le_right (ρ.monotone10 ⟨rfl, neg_nonpos.2 hR⟩))
  refine (hK.degBd hC).mono (.of_forall fun R => ?_) (.of_forall fun _ => le_rfl)
  rw [inf_comm _ (_ ⊔ ρ.U _), ← sup_inf_assoc_of_le _ (le_inf le_sup_right le_sup_right)]
  refine le_inf (inf_le_left.trans (sup_le ?_ le_sup_left)) le_rfl
  exact le_sup_of_le_right le_sup_left
/-- 由le_antisymm推得leSupLeEq2 -/
theorem leSupLeEq2 (e:E) (b:ℝ) (a:Tag E):ρ.zRange e b a ⊔ ρ.zRange (-e) (-b) a = ρ.U a ⊔ ρ.K ⟨0, 0⟩ := by
  refine le_antisymm (sup_le (ρ.partLeRflLe _ _ _) (ρ.partLeRflLe _ _ _))
    (sup_le (ρ.M.aLeB3 fun ε hε => ?_) (le_sup_of_le_left (ρ.leSupRightLe6 _ _ _)))
  obtain ⟨Y, hY, hPowEqBy_91⟩ := ρ.relBd31 ⟨0, 0⟩ (mvPEqLam a.c e) a.h b (ENNReal.half_pos hε.ne')
  obtain ⟨Z, hZImpl, hPowEqBy_160⟩ := ρ.relBd31 ⟨0, 0⟩ (mvPEqLam a.c (-e)) a.h (-b) (ENNReal.half_pos hε.ne')
  obtain ⟨x₀, hx₀⟩ := (Y ∪ Z).bddAbove
  have hx:0 < max x₀ 1 := lt_max_of_lt_right one_pos
  have algMap154 := ((h.atTopGtInf ρ e b a hx fun y hy =>
      ⟨hY y hy, le_max_of_le_left (hx₀ (mem_union_left _ hy))⟩).smEqTop
    (h.atTopGtInf ρ (-e) (-b) a hx fun y hy =>
      ⟨hZImpl y hy, le_max_of_le_left (hx₀ (mem_union_right _ hy))⟩)).mono (A := fun _ => ρ.U a)
    (.of_forall fun R => by
      simpa only [ρ.low4, smul_neg, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg] using
        h.lowBd6 ρ a.c (max x₀ 1 • e) a.h (max x₀ 1*b) fun _:Unit => ⟨0, -R⟩)
    (.of_forall fun _ => le_rfl)
  refine (ρ.M.relBd3 (ρ.M.eLeDeg algMap154) _).trans ((ρ.M.relBd9 _ _ _ _).trans ?_)
  exact (add_le_add hPowEqBy_91 hPowEqBy_160).trans_eq (ENNReal.add_halves ε)
/-- 验证并满足ρ.M.SuccH -/
private theorem atTopGtMul (e:E) {b m:ℝ} (hm:m < b) (a:Tag E) {S:ℝ → ρ.Sub Unit}
    (hS: ∀ y, ρ.U ⟨a.c+y • e, a.h-y*b⟩ ≤ S y) :
    ρ.M.SuccH atTop (fun _ => ρ.zRange e b a) fun y => S y ⊓ ρ.K ⟨y • e, -(y*m)⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  have hK:ρ.M.SuccH atTop (fun y:ℝ => ρ.U ⟨a.c+y • e, a.h-y*b⟩) fun y => ρ.K ⟨y • e, -(y*m)⟩ := by
    refine h.eNNRealOfRealZeroGt ρ ?_
    have hlinAux:Tendsto (fun y:ℝ => y*(m-b)+(a.h + ‖a.c‖ ^ 2/2)) atTop atBot :=
      tendsto_atBot_add_const_right _ _ (tendsto_id.atTop_mul_const_of_neg (sub_neg.2 hm))
    refine hlinAux.congr fun y => ?_
    rw [add_sub_cancel_right]
    ring
  exact (((MSys.SuccH.lam2 (.of_forall hS)).infIdemGt hK).smEqTop (.lam2 (.of_forall fun _ => le_rfl))).mono
    ((eventually_ge_atTop 0).mono fun _ hy => ρ.partBd e b a hy) (.of_forall fun _ => le_rfl)
/-- 构造ρ.M.SuccH所需见证 -/
private theorem atTopGt8 (e:E) {b m b':ℝ} (hm:m < b) (hm':b' < m) (a₀:Tag E) (a:ι → Tag E)
    (a':κ → Tag E) :
    ρ.M.SuccH atTop (fun y:ℝ => (ρ.U a₀ ⊓ ρ.K ⟨y • e, -(y*m)⟩ ⊔ univ.sup fun i => ρ.zRange e b (a i)) ⊓
      univ.sup fun k => ρ.zRange (-e) (-b') (a' k)) fun _ => ρ.K ⟨0, 0⟩ := by
  let s (y:ℝ):Option (ι ⊕ κ) → Tag E := fun o => o.elim a₀
    (Sum.elim (fun i => ⟨(a i).c+y • e, (a i).h-y*b⟩) fun k => ⟨(a' k).c+y • -e, (a' k).h-y * -b'⟩)
  have h₀:ρ.M.SuccH atTop (fun y:ℝ => ρ.U a₀ ⊓ ρ.K ⟨y • e, -(y*m)⟩)
      fun y => ρ.high (s y) ⊓ ρ.K ⟨y • e, -(y*m)⟩ ⊔ ρ.K ⟨0, 0⟩ :=
    .lam2 (.of_forall fun y => le_sup_of_le_left (inf_le_inf_right _ (ρ.leSupUnivLe4 (s y) none)))
  have hP := h₀.degBd (.supGt (s := univ) fun i _ =>
    h.atTopGtMul ρ e hm (a i) fun y => ρ.leSupUnivLe4 (s y) (some (.inl i)))
  have hQ := MSys.SuccH.supGt (s := univ) fun k _ =>
    h.atTopGtMul ρ (-e) (neg_lt_neg hm') (a' k) fun y => ρ.leSupUnivLe4 (s y) (some (.inr k))
  refine (hP.degLeN hQ).trans (.lam2 (.of_forall fun y => ?_))
  simpa only [zero_add, zero_sub, smul_neg, mul_neg, neg_neg] using h.addBd230 ρ 0 (y • e) 0 (y*m) (s y)
/-- 用ρ.K控制交 -/
theorem univBd4 (e:E) {b b':ℝ} (hb:b' < b) (a:ι → Tag E) (a':κ → Tag E) :
    (univ.sup fun i => ρ.zRange e b (a i)) ⊓ (univ.sup fun k => ρ.zRange (-e) (-b') (a' k)) ≤ ρ.K ⟨0, 0⟩ := by
  obtain ⟨m, hm', hm⟩ := exists_between hb
  exact ρ.M.eLeDeg ((h.atTopGt8 ρ e hm hm' ⟨0, 0⟩ a a').mono
    (.of_forall fun _ => inf_le_inf_right _ le_sup_right) (.of_forall fun _ => le_rfl))
/-- 用ρ.zRange控制交 -/
theorem isGLBIdMatLe (e:E) (b:ℝ) (a a':Tag E):ρ.zRange e b a ⊓ (ρ.U a' ⊔ ρ.K ⟨0, 0⟩) ≤ ρ.zRange e b a' := by
  refine (ρ.isGLBId h.mat95 _ _ _ _).2 ?_
  rintro _ ⟨b₀, hb₀, rfl⟩
  refine ρ.M.aLeB3 fun ε hε => ?_
  obtain ⟨u, v, hu, huv, hvAux, hε'⟩ :=
    ρ.M.sLeRel (ρ.antitoneGt8 e a') hb₀ (ρ.relNe5 e a' b₀ b) hε
  have hind:(ρ.zRange e b a ⊓ (ρ.U a' ⊔ ρ.K ⟨0, 0⟩) ⊔ ρ.zRange e v a') ⊓ ρ.zRange (-e) (-u) a' ≤ ρ.zRange e v a' := by
    have := h.univBd4 ρ e huv ![a, a'] fun _:Unit => a'
    simp only [univ_fin2, sup_insert, sup_singleton, univ_unique, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    exact ((inf_le_inf_right _ (sup_le_sup_right (inf_le_left.trans (ρ.antitoneGt8 e a hvAux)) _)).trans this).trans
      (ρ.leSupRightLe6 _ _ _)
  refine (ρ.M.relBd _ (ρ.antitoneGt8 e a' (hu.trans huv.le))).trans
    ((ρ.M.relBd48 (inf_le_right.trans (h.leSupLeEq2 ρ e u a').ge) (ρ.antitoneGt8 e a' huv.le)).trans ?_)
  rwa [ρ.M.rel_eq_zero_of_le hind, add_zero]
/-- 用ρ.zRange控制交 -/
theorem addBd163 (ξ η:E) (c a b:ℝ) :
    ρ.zRange ξ a ⟨0, c⟩ ⊓ ρ.zRange η b ⟨0, c⟩ ≤ ρ.zRange (ξ+η) (a+b) ⟨0, c⟩ := by
  refine ρ.xBd17 fun y hy => ?_
  calc ρ.zRange ξ a ⟨0, c⟩ ⊓ ρ.zRange η b ⟨0, c⟩
      ≤ ρ.zRange η b ⟨0, c⟩ ⊓ (ρ.U ⟨0+y • ξ, c-y*a⟩ ⊔ ρ.K ⟨0, 0⟩) :=
        le_inf inf_le_right (inf_le_left.trans (ρ.partBd ξ a ⟨0, c⟩ hy))
    _ ≤ ρ.zRange η b ⟨0+y • ξ, c-y*a⟩ := h.isGLBIdMatLe ρ η b _ _
    _ ≤ ρ.U ⟨0+y • ξ+y • η, c-y*a-y*b⟩ ⊔ ρ.K ⟨0, 0⟩ := ρ.partBd η b _ hy
    _ = _ := by rw [smul_add, mul_add, add_assoc, sub_sub]
/-- 化简证极限为零 -/
theorem tendstoGtRel8 (e:E) (c:ℝ) {b b':ℝ} (hb:b < b') :
    Tendsto (fun y:ℝ => ρ.M.rel (ρ.U ⟨0, c⟩ ⊓ ρ.K ⟨y • e, -(y*b')⟩) (ρ.zRange e b ⟨0, c⟩)) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨u, v, hu, huv, hvAux, hε'⟩ := ρ.M.sLeRel (ρ.antitoneGt8 e ⟨0, c⟩) hb
    (ρ.relNe5 e _ b b') (ENNReal.half_pos hε.ne')
  obtain ⟨m, hum, algMap147⟩ := exists_between huv
  have hind := h.atTopGt8 ρ e algMap147 hum ⟨0, c⟩ (fun _:Unit => ⟨0, c⟩) fun _:Unit => ⟨0, c⟩
  simp only [univ_unique, sup_singleton] at hind
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hind _ (ENNReal.half_pos hε.ne'), eventually_ge_atTop 0] with y hy hy₀
  have hK:ρ.K ⟨y • e, -(y*b')⟩ ≤ ρ.K ⟨y • e, -(y*m)⟩ :=
    ρ.monotone10 ⟨rfl, neg_le_neg (mul_le_mul_of_nonneg_left (algMap147.le.trans hvAux) hy₀)⟩
  refine (ρ.M.relBd11 (inf_le_inf_left _ hK) (ρ.antitoneGt8 e _ (hu.trans huv.le))).trans
    ((ρ.M.relBd48 ((inf_le_left.trans le_sup_left).trans (h.leSupLeEq2 ρ e u ⟨0, c⟩).ge)
      (ρ.antitoneGt8 e _ huv.le)).trans ?_)
  exact (add_le_add hε' ((ρ.M.relBd _ (ρ.leSupRightLe6 _ _ _)).trans hy)).trans_eq (ENNReal.add_halves ε)
/-- 环化简，将ρ.M.rel化为积 -/
theorem relEqReal17 (e:E) (b c:ℝ):ρ.M.rel (ρ.zRange e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) =
    ENNReal.ofReal (Real.exp c)*ρ.M.rel (ρ.zRange e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) := by
  let up:Tag E →o Tag E := ⟨Tag.up c, fun _ _ hle => ⟨hle.1, add_le_add_left hle.2 c⟩⟩
  let ρ' := ρ.pull up OrderHom.id
  have hCutEqMin:ρ'.evRange ⟨0, 0⟩ (mvPEqLam 0 e) 0 b = ρ.zRange e b ⟨0, c⟩ := by
    have hy: ∀ y:ℝ, c-y*b = 0-y*b+c := fun y => by ring
    have hIsGLBEqBy := ρ.isGLBEqMul ⟨0, 0⟩ (mvPEqLam 0 e) c b
    simp only [hy] at hIsGLBEqBy
    exact (ρ'.isGLBEqMul _ _ _ _).unique hIsGLBEqBy
  have hkerAux := MonTag.SubInfCases.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _:Unit => ⟨0, 0⟩) (μ := Unit)
    (Empty.elim:Empty → Tag E) (Empty.elim:Empty → Tag E) (0:Matrix Unit Empty ℚ) 0 0
  simp only [detNeZero2, univ_eq_empty, sup_empty, bot_inf_eq, SMS.Sub.subEqBot2, bot_sup_eq, SMS.Sub.nId,
    MonTag.low4] at hkerAux
  have hrel := MonTag.SubInfCases.ideal5 (c := ⟨Real.exp c, (Real.exp_pos c).le⟩)
    (fun b a m => NNReal.eq (h.mat95.col b a m c)) (ρ.readGt ρ' ⟨0, 0⟩ (mvPEqLam 0 e) 0 b) hkerAux
  rw [hCutEqMin] at hrel
  rw [ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos c).le]
  exact hrel
/-- 用并控制ρ.zRange -/
private theorem subLeAdd25 (e:E) (c b δ:ℝ) (hδ:0 ≤ δ) :
    ρ.zRange e b ⟨e, c-δ⟩ ≤ ρ.zRange e (b+δ) ⟨e, c-δ⟩ ⊔ ρ.zRange e b ⟨0, c+b⟩ := by
  have hcell:ρ.zRange (-e) (-(b+δ)) ⟨e, c-δ⟩ ⊓ ρ.zRange e b ⟨e, c-δ⟩ ≤ ρ.zRange e b ⟨0, c+b⟩ := by
    refine (le_inf inf_le_right (inf_le_left.trans ?_)).trans (h.isGLBIdMatLe ρ e b ⟨e, c-δ⟩ ⟨0, c+b⟩)
    have hh:c-δ - -(b+δ) = c+b := by ring
    simpa only [add_neg_cancel, hh] using ρ.addBd663 (-e) (-(b+δ)) ⟨e, c-δ⟩
  refine le_trans ?_ (sup_le_sup_left hcell _)
  rw [← sup_inf_assoc_of_le _ (ρ.antitoneGt8 e _ (le_add_of_nonneg_right hδ)), h.leSupLeEq2 ρ]
  exact le_inf (ρ.partLeRflLe _ _ _) le_rfl
/-- 归纳时用并控制ρ.zRange -/
private theorem subLeRange2 (e:E) (c b δ:ℝ) (hδ:0 ≤ δ) (n:ℕ) :
    ρ.zRange e b ⟨e, c-δ⟩ ≤ ρ.zRange e (b+n*δ) ⟨e, c-δ⟩ ⊔
      ((range n).image fun j:ℕ => b+j*δ).sup fun t => ρ.zRange e t ⟨0, c+t⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [range_add_one, image_insert, sup_insert, Nat.cast_succ, add_mul, one_mul, ← add_assoc, ← sup_assoc]
    exact ih.trans (sup_le_sup_right (h.subLeAdd25 ρ e c _ δ hδ) _)
/-- 构造ρ.M.SuccH所需见证 -/
private theorem atTopGt9 (e:E) (a:Tag E) :
    ρ.M.SuccH atTop (fun b:ℝ => ρ.zRange e b a) fun _ => ρ.K ⟨0, 0⟩ := by
  have hU:ρ.M.SuccH atTop (fun b:ℝ => ρ.U ⟨a.c+e, a.h-b⟩) fun _ => ρ.K ⟨0, 0⟩ :=
    h.eNNRealOfRealZeroGt ρ (tendsto_atBot_add_const_right _ _ (tendsto_atBot_add_const_right _ _
      (tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot)))
  exact (hU.degBd (.lam2 (.of_forall fun _ => le_rfl))).mono (.of_forall fun b => ρ.addBd663 e b a)
    (.of_forall fun _ => le_rfl)
/-- 验证并满足ρ.M.SuccH -/
private theorem subGt40 (ξ:E) (c:ℝ) :
    ρ.M.SuccH (𝓝[>] 0) (fun _ => ρ.U ⟨ξ, c⟩) fun δ:ℝ => ρ.U ⟨ξ, c-δ⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  have hf:Continuous fun δ:ℝ =>
      ENNReal.ofReal (Real.exp (c-0 + ‖ξ-0‖ ^ 2/2)-Real.exp (c-δ-0 + ‖ξ-0‖ ^ 2/2)) :=
    ENNReal.continuous_ofReal.comp (by fun_prop)
  refine .tendstoLeLe ((hf.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun δ hδ => ?_)
  have hle:ρ.U ⟨ξ, c-δ⟩ ≤ ρ.U ⟨ξ, c⟩ := ρ.monotone7 ⟨rfl, sub_le_self c (le_of_lt hδ)⟩
  have haddAux := ρ.M.rel_add (le_sup_right:ρ.K ⟨0, 0⟩ ≤ _) (sup_le_sup_right hle (ρ.K ⟨0, 0⟩))
  rw [ρ.M.relE, ρ.M.relE, h.relEqReal32, h.relEqReal32] at haddAux
  rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le, haddAux, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
  exact ρ.M.relBd3 le_sup_left _
/-- 选取有限集控制ρ.M.rel -/
theorem relBd32 (e:E) (c:ℝ) {ε:ℝ≥0∞} (hε:0 < ε): ∃ B:Finset ℝ,
    ρ.M.rel (ρ.U ⟨e, c⟩) ((B.sup fun b => ρ.zRange e b ⟨0, c+b⟩) ⊔ ρ.K ⟨0, 0⟩) ≤ ε := by
  have hENNRealId6:0 < ε/3 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨δ, hMvPEqMul, hδ⟩ :=
    ((ENNReal.tendsto_nhds_zero.1 (h.subGt40 ρ e c) _ hENNRealId6).and eventually_mem_nhdsWithin).exists
  obtain ⟨b, hb⟩ := (ENNReal.tendsto_nhds_zero.1 (h.atTopGt9 ρ (-e) ⟨e, c-δ⟩) _ hENNRealId6).exists
  have hspecA:Tendsto (fun n:ℕ => -b+n*δ) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)
  obtain ⟨n, hn⟩ := (hspecA.eventually (ENNReal.tendsto_nhds_zero.1 (h.atTopGt9 ρ e ⟨e, c-δ⟩) _ hENNRealId6)).exists
  refine ⟨(range n).image fun j:ℕ => -b+j*δ, ?_⟩
  set T := ((range n).image fun j:ℕ => -b+j*δ).sup fun t => ρ.zRange e t ⟨0, c+t⟩
  have hcover:ρ.U ⟨e, c-δ⟩ ⊔ ρ.K ⟨0, 0⟩ ≤
      T ⊔ (ρ.zRange e (-b+n*δ) ⟨e, c-δ⟩ ⊔ ρ.zRange (-e) b ⟨e, c-δ⟩) := by
    rw [← h.leSupLeEq2 ρ e (-b), neg_neg, ← sup_assoc, sup_comm T]
    exact sup_le_sup_right (h.subLeRange2 ρ e c (-b) δ (le_of_lt hδ) n) _
  have hRelBd2 := (ρ.M.relBd9 _ _ _ _).trans (add_le_add hn hb)
  rw [sup_idem] at hRelBd2
  calc ρ.M.rel (ρ.U ⟨e, c⟩) (T ⊔ ρ.K ⟨0, 0⟩)
      ≤ ε/3+(ε/3+ε/3) := by
        refine (ρ.M.relBd2 _ _ _).trans (add_le_add hMvPEqMul ((ρ.M.relBd3 hcover _).trans ?_))
        refine (ρ.M.relBd9 _ _ _ _).trans ?_
        rwa [ρ.M.relEqZero2, zero_add]
    _ = ε := by rw [← add_assoc, ENNReal.add_thirds]
end TagIcc
end APF.FlatR
end
end

/- P.M93892 -/
section
open Matrix
open scoped NNReal
noncomputable section
namespace APF.FlatR.PreBlock
variable {C R:Type} [Preorder C] [Preorder R] (r:PreTag C R)
  {ι ι' κ κ' μ:Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]
/-- 推出r.N b' a' m'≤r.N b a m -/
theorem mulLeMax {b:κ → R} {b':κ' → R} {a:ι → C} {a':ι' → C} {m:Matrix κ ι ℚ} {m':Matrix κ' ι' ℚ}
    (p:Matrix κ' κ ℚ) (q:Matrix ι ι' ℚ) (hp: ∀ k' k, p k' k ≠ 0 → b k ≤ b' k')
    (hq: ∀ i i', q i i' ≠ 0 → a' i' ≤ a i) (h:p*(m*q) = m'):r.N b' a' m' ≤ r.N b a m :=
  h ▸ (r.row b b' a' _ p hp).trans (r.col b a a' m q hq)
/-- 化简得r.N b' a' m'≤r.N b a m -/
theorem matTransposeLe {b:κ → R} {b':κ' → R} {a:ι → C} {a':ι' → C} {m:Matrix κ ι ℚ} {m':Matrix κ' ι' ℚ}
    (f:κ' → κ) (e:ι' → ι) (hb: ∀ k, b (f k) ≤ b' k) (ha: ∀ i, a' i ≤ a (e i))
    (hm: ∀ k i, m' k i = m (f k) (e i)):r.N b' a' m' ≤ r.N b a m := by
  refine mulLeMax r (mat76 ℚ f) (mat76 ℚ e)ᵀ (fun k' k h => ?_) (fun i i' h => ?_) ?_
  · obtain rfl:k = f k' := by simpa [mat76] using h
    exact hb k'
  · obtain rfl:i = e i' := by simpa [mat76] using h
    exact ha i'
  · rw [← transpose_transpose (m*_), transpose_mul, transpose_transpose, matEqSubmat, matEqSubmat]
    ext k i
    exact (hm k i).symm
/-- 双向比较得r.N b' a' m'=r.N b a m -/
theorem leHsEq {b:κ → R} {b':κ' → R} {a:ι → C} {a':ι' → C} {m:Matrix κ ι ℚ} {m':Matrix κ' ι' ℚ}
    (f:κ' ≃ κ) (e:ι' ≃ ι) (hb: ∀ k, b' k = b (f k)) (ha: ∀ i, a' i = a (e i))
    (hm: ∀ k i, m' k i = m (f k) (e i)):r.N b' a' m' = r.N b a m :=
  le_antisymm (matTransposeLe r f e (fun k => (hb k).ge) (fun i => (ha i).le) hm)
    (matTransposeLe r f.symm e.symm (fun k => by simp [hb]) (fun i => by simp [ha]) fun k i => by simp [hm])
/-- 用r.N控制r.N c a p -/
theorem elimBd9 (c:κ → R) (d:μ → R) (a:ι → C) (p:Matrix κ ι ℚ) (m:Matrix μ ι ℚ) :
    r.N c a p ≤ r.N (Sum.elim c d) a (fromRows p m) :=
  matTransposeLe r Sum.inl id (fun _ => le_rfl) (fun _ => le_rfl) fun _ _ => rfl
/-- 用外延性估计和的上界 -/
theorem elimBd5 {a:ι → C} {a':ι' → C} {c:κ → R} {c':κ' → R} (d:μ → R) {p:Matrix κ ι ℚ}
    {p':Matrix κ' ι' ℚ} (m:Matrix μ ι' ℚ) (f:Matrix ι' ι ℚ) (g:Matrix κ' κ ℚ)
    (hf: ∀ i' i, f i' i ≠ 0 → a i ≤ a' i') (hg: ∀ k' k, g k' k ≠ 0 → c k ≤ c' k') (h:p'*f = g*p) :
    r.N (Sum.elim c d) a (fromRows p (m*f))+r.N c' a' p' ≤
      r.N c a p+r.N (Sum.elim c' d) a' (fromRows p' m) := by
  classical
  refine (r.block _ c' a a' _ p' (fromRows 0 m)).2.trans (le_of_le_of_eq ?_ (r.block c _ a a' p _ 0).1)
  refine mulLeMax r (fromBlocks (fromRows 1 0) (fromBlocks 0 0 0 1) (-g) (fromCols 1 0)) (fromBlocks 1 0 f 1)
    ?_ ?_ ?_
  · rintro ((k | k) | k) (l | l | l) existsDenCast <;> simp [Matrix.one_apply] at existsDenCast ⊢
    exacts [existsDenCast ▸ le_rfl, existsDenCast ▸ le_rfl, hg _ _ existsDenCast, existsDenCast ▸ le_rfl]
  · rintro (i | i) (j | j) hij <;> simp [Matrix.one_apply] at hij ⊢
    exacts [hij ▸ le_rfl, hf _ _ hij, hij ▸ le_rfl]
  · simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      fromRows_mul, Matrix.one_mul, fromCols_mul_fromRows, fromBlocks_mul_fromRows, h, Matrix.neg_mul,
      neg_add_cancel]
    ext ((k | k) | k) (l | l) <;> simp
end APF.FlatR.PreBlock
end
end

/- P.M62702 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR.IciSpace
section len
variable {M:CMS.{0} ℚ}
/-- 改写证环化简证rel保持加法 -/
theorem rel5 {A B K:M.toSMS.Sub Unit} (hA:K ≤ A) (hB:K ≤ B) :
    M.rel (A ⊔ B) K+M.rel (A ⊓ B) K = M.rel A K+M.rel B K := by
  rw [M.rel_add hB le_sup_right, M.rel_add (le_inf hA hB) (inf_le_left:A ⊓ B ≤ A), M.relE, M.rel_inf]
  ring
/-- 改写证证rel对并次可加 -/
theorem relBd12 (A B S:M.toSMS.Sub Unit):M.rel (A ⊔ B) S ≤ M.rel A S+M.rel B S := by
  refine (M.relBd2 _ (S ⊔ B) _).trans (add_le_add (M.relLeReal A S B) ?_)
  rw [M.rel7]
variable {A B S T:M.toSMS.Sub Unit} (W:SubRead M A B)
/-- 将rel值化为M.rel S T -/
theorem rel15 (hS:B ≤ S) (hS':S ≤ A) (hT:B ≤ T) (hT':T ≤ A) :
    W.N.rel (W.read Unit S) (W.read Unit T) = M.rel S T :=
  W.rel15 Unit S T (by rwa [SMS.Sub.nId]) (by rwa [SMS.Sub.nId]) (by rwa [SMS.Sub.nId])
    (by rwa [SMS.Sub.nId])
/-- 证明read保持交 -/
theorem readE (hS:B ≤ S) (hS':S ≤ A) (hT:B ≤ T) (hT':T ≤ A) :
    W.read Unit (S ⊓ T) = W.read Unit S ⊓ W.read Unit T :=
  W.readE Unit S T (by rwa [SMS.Sub.nId]) (by rwa [SMS.Sub.nId]) (by rwa [SMS.Sub.nId])
    (by rwa [SMS.Sub.nId])
/-- 把val化为实数值 -/
theorem readEqRel (hS:B ≤ S) (hS':S ≤ A):val (W.read Unit S) = (M.rel S B).toReal := by
  have bot:W.read Unit B = ⊥ := by simpa only [SMS.Sub.nId] using W.hReadEqBot Unit
  rw [FMS.subCardEq, FMS.rank, ← bot, rel15 W hS hS' le_rfl (hS.trans hS')]
/-- 把totalRank化为实数值 -/
theorem subEqRel2 (h:B ≤ A):totalRank (W.N.Sub Unit) = (M.rel A B).toReal := by
  have top:W.read Unit A = ⊤ := by simpa only [SMS.Sub.nId] using W.hReadEqTop Unit
  rw [totalRank, ← top, readEqRel W h le_rfl]
/-- 改写得S≤T -/
theorem sLeT2 (hS:B ≤ S) (hS':S ≤ A) (hT:B ≤ T) (hT':T ≤ A)
    (h:W.read Unit S ≤ W.read Unit T):S ≤ T :=
  M.strict (by rw [← rel15 W hS hS' hT hT', W.N.rel_eq_zero_of_le h])
end len
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r:CardMono E E}
section order
variable (ρ:MonTag r)
/-- 用ρ.zRange控制ρ.K -/
theorem leSupRightLe (e:E) (b:ℝ) (a:Tag E):ρ.K ⟨0, 0⟩ ≤ ρ.zRange e b a :=
  (ρ.isGLBEqMul _ _ _ _).2 (by rintro _ ⟨y, -, rfl⟩; exact le_sup_right)
/-- 用并控制ρ.zRange -/
theorem mulBd195 (e:E) (b c:ℝ) {y:ℝ} (hy:0 ≤ y) :
    ρ.zRange e b ⟨0, c⟩ ≤ ρ.U ⟨y • e, c-y*b⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa [mvPEqLam] using (ρ.isGLBEqMul ⟨0, 0⟩ (mvPEqLam 0 e) c b).1 ⟨y, hy, rfl⟩
/-- 用并控制ρ.zRange -/
theorem leRflLe (e:E) (b c:ℝ):ρ.zRange e b ⟨0, c⟩ ≤ ρ.U ⟨0, c⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using mulBd195 ρ e b c le_rfl
/-- 用并控制ρ.zRange -/
theorem addBd193 (e:E) (b c:ℝ):ρ.zRange e b ⟨0, c+b⟩ ≤ ρ.U ⟨e, c⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using mulBd195 ρ e b (c+b) zero_le_one
/-- 比较ρ.zRange的取值 -/
theorem univLe (e:E) {b b' c c':ℝ} (hc:c ≤ c') (hb:b' ≤ b):ρ.zRange e b ⟨0, c⟩ ≤ ρ.zRange e b' ⟨0, c'⟩ :=
  ρ.univ2 _ _ hc hb
/-- 用外延性核对ρ.zRange的等式 -/
theorem pow32 (e:E) {y:ℝ} (hy:0 < y) (b c:ℝ):ρ.zRange (y • e) (y*b) ⟨0, c⟩ = ρ.zRange e b ⟨0, c⟩ := by
  refine (ρ.isGLBEqMul _ _ _ _).unique ?_
  convert ρ.isGLBEqMul ⟨0, 0⟩ (mvPEqLam 0 e) c b using 1
  ext A
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z*y, mul_nonneg hz hy.le, by simp only [mvPEqLam, smul_smul, mul_assoc]⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z/y, div_nonneg hz hy.le, ?_⟩
    simp only [mvPEqLam, smul_smul, ← mul_assoc, div_mul_cancel₀ z hy.ne']
/-- 取高斯模型中的实数值 -/
def computableGtTail (e:E) (b:ℝ):ℝ := (ρ.M.rel (ρ.zRange e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)).toReal
/-- 推出0≤computableGtTail ρ e b -/
theorem valNonneg100 (e:E) (b:ℝ):0 ≤ computableGtTail ρ e b := ENNReal.toReal_nonneg
/-- 由SubRead构造AMAlg -/
abbrev AMAlg:Type 1 := SubRead ρ.M (ρ.U ⟨0, 0⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)
end order
variable (h:TagIcc r) (ρ:MonTag r)
include h
/-- 把ρ.M.rel化为指数 -/
theorem relEqReal20 (ξ:E) (c:ℝ) :
    ρ.M.rel (ρ.U ⟨ξ, c⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = ENNReal.ofReal (Real.exp (c + ‖ξ‖ ^ 2/2)) := by
  rw [ρ.M.relE, ρ.relEqReal3, h.ackEqExp, sub_zero, sub_zero]
/-- 化简证ρ.M.rel为一 -/
theorem relEqOne:ρ.M.rel (ρ.U ⟨0, 0⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = 1 := by simp [relEqReal20 h]
/-- 化简证AMAlg ρ非空 -/
theorem leSupRightA:Nonempty (AMAlg ρ) := prLeIcc _ _ _ le_sup_right (by simp [relEqOne h])
/-- 改写证ρ.M.rel与∞不等 -/
theorem relNe5 (e:E) (b c:ℝ):ρ.M.rel (ρ.zRange e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [relEqReal20 h]; exact ENNReal.ofReal_ne_top) (ρ.M.relBd3 (leRflLe ρ e b c) _)
/-- 把实数嵌入化为ρ.M.rel -/
theorem eNNRealEqRel (e:E) (b:ℝ):ENNReal.ofReal (computableGtTail ρ e b) = ρ.M.rel (ρ.zRange e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) :=
  ENNReal.ofReal_toReal (relNe5 h ρ e b 0)
/-- computableGtTail反单调 -/
theorem antitone21 (e:E):Antitone (computableGtTail ρ e) := fun _ _ hb =>
  ENNReal.toReal_mono (relNe5 h ρ e _ 0) (ρ.M.relBd3 (univLe ρ e le_rfl hb) _)
/-- 改写得computableGtTail ρ e b≤1 -/
theorem oneBd159 (e:E) (b:ℝ):computableGtTail ρ e b ≤ 1 := by
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one, ← relEqOne h ρ]
  exact ρ.M.relBd3 (leRflLe ρ _ _ _) _
/-- 用积控制computableGtTail -/
theorem lelengthzero (e:E) (b:ℝ):computableGtTail ρ e b ≤ Real.exp (‖e‖ ^ 2/2)*Real.exp (-b) := by
  have := ρ.M.relBd3 (addBd193 ρ e b (-b)) (ρ.K ⟨0, 0⟩)
  rw [neg_add_cancel, relEqReal20 h, add_comm, Real.exp_add] at this
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) this
/-- 用交与并展开和 -/
private theorem addEqRel (e:E) (b b':ℝ):computableGtTail ρ e b+computableGtTail ρ (-e) b' =
    (ρ.M.rel (ρ.zRange e b ⟨0, 0⟩ ⊔ ρ.zRange (-e) b' ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) +
      ρ.M.rel (ρ.zRange e b ⟨0, 0⟩ ⊓ ρ.zRange (-e) b' ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)).toReal := by
  rw [rel5 (leSupRightLe ρ _ _ _) (leSupRightLe ρ _ _ _),
    ENNReal.toReal_add (relNe5 h ρ _ _ _) (relNe5 h ρ _ _ _), computableGtTail, computableGtTail]
/-- 化简证和不小于一 -/
theorem oneLeAdd (e:E) (b:ℝ):1 ≤ computableGtTail ρ e b+computableGtTail ρ (-e) (-b) := by
  rw [addEqRel h, h.leSupLeEq2, relEqOne h, ENNReal.toReal_add ENNReal.one_ne_top
    (ne_top_of_le_ne_top (relNe5 h ρ _ _ _) (ρ.M.relBd3 inf_le_left _))]
  simp
/-- 化简证和不超过一 -/
theorem addLeOne2 (e:E) {b b':ℝ} (hb:b' < b):computableGtTail ρ e b+computableGtTail ρ (-e) (-b') ≤ 1 := by
  have indep:ρ.zRange e b ⟨0, 0⟩ ⊓ ρ.zRange (-e) (-b') ⟨0, 0⟩ ≤ ρ.K ⟨0, 0⟩ := by
    simpa using h.univBd4 ρ e hb (fun _:Unit => ⟨0, 0⟩) (fun _:Unit => ⟨0, 0⟩)
  rw [addEqRel h, ρ.M.rel_eq_zero_of_le indep, add_zero]
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one, ← relEqOne h ρ]
  exact ρ.M.relBd3 (sup_le (leRflLe ρ _ _ _) (leRflLe ρ _ _ _)) _
/-- 用指数控制差 -/
theorem subLeExp (e:E) (b:ℝ):1-computableGtTail ρ e b ≤ Real.exp (‖e‖ ^ 2/2)*Real.exp b := by
  have h₁ := oneLeAdd h ρ e b
  have h₂ := lelengthzero h ρ (-e) (-b)
  rw [norm_neg, neg_neg] at h₂
  linarith
variable {ρ} (W:AMAlg ρ)
/-- 改写得totalRank (W.N.Sub Unit)=1 -/
theorem subEqOne4:totalRank (W.N.Sub Unit) = 1 := by rw [subEqRel2 W le_sup_right, relEqOne h, ENNReal.toReal_one]
omit h in
/-- 核对val与computableGtTail相等 -/
theorem read2 (e:E) (b:ℝ):val (W.read Unit (ρ.zRange e b ⟨0, 0⟩)) = computableGtTail ρ e b :=
  readEqRel W (leSupRightLe ρ _ _ _) (leRflLe ρ _ _ _)
omit h in
/-- 由单调性证函数反单调 -/
private theorem antitoneGtRead (e:E):Antitone fun b => W.read Unit (ρ.zRange e b ⟨0, 0⟩) :=
  fun _ _ hb => (W.read Unit).mono (univLe ρ e le_rfl hb)
/-- 把W.read化为下确界 -/
private theorem readEqIio (e:E) (b:ℝ) :
    W.read Unit (ρ.zRange e b ⟨0, 0⟩) = ⨅ b' ∈ Iio b, W.read Unit (ρ.zRange e b' ⟨0, 0⟩) := by
  refine le_antisymm (le_iInf₂ fun b' hb => antitoneGtRead W e (le_of_lt hb)) ?_
  obtain ⟨S, hS, hS', eq⟩ := W.surj Unit (⨅ b' ∈ Iio b, W.read Unit (ρ.zRange e b' ⟨0, 0⟩))
  rw [SMS.Sub.nId] at hS hS'
  refine eq ▸ (W.read Unit).mono ((ρ.isGLBId h.mat95 _ _ _ _).2 ?_)
  rintro _ ⟨b', hb, rfl⟩
  exact sLeT2 W hS hS' (leSupRightLe ρ e b' ⟨0, 0⟩) (leRflLe ρ _ _ _) (eq ▸ iInf₂_le b' hb)
/-- 线性组合证上确界为顶元 -/
private theorem readEqTop (e:E): ⨆ b, W.read Unit (ρ.zRange e b ⟨0, 0⟩) = ⊤ := by
  refine CRL.aEqTop2 ?_
  have lim:Tendsto (fun b => 1-Real.exp (‖e‖ ^ 2/2)*Real.exp b) atBot (𝓝 1) := by
    simpa using (Real.tendsto_exp_atBot.const_mul (Real.exp (‖e‖ ^ 2/2))).const_sub 1
  rw [subEqOne4 h]
  refine le_of_tendsto' lim fun b => le_trans ?_ (RLat.strictMonotoneLe2 (le_iSup _ b))
  rw [read2]
  linarith [subLeExp h ρ e b]
/-- 化简证下确界为底元 -/
private theorem readEqBot (e:E): ⨅ b, W.read Unit (ρ.zRange e b ⟨0, 0⟩) = ⊥ := by
  refine CRL.aEqBot2 ?_
  have lim:Tendsto (fun b => Real.exp (‖e‖ ^ 2/2)*Real.exp (-b)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (Real.exp (‖e‖ ^ 2/2))
  refine ge_of_tendsto' lim fun b => le_trans (RLat.strictMonotoneLe2 (iInf_le _ b)) ?_
  rw [read2]
  exact lelengthzero h ρ e b
omit h in
/-- 环化简证Real.exp可积 -/
private theorem intOnGtExp (C:ℝ):IntegrableOn (fun a:ℝ => a*(C*Real.exp (-a))) (Ioi 0) := by
  have := (Real.GammaIntegral_convergent (s := 2) two_pos).const_mul C
  refine IntegrableOn.congr_fun this (fun a _ => ?_) measurableSet_Ioi
  norm_num
  ring
/-- 由mono'推得intOnGtIoi6 -/
private theorem intOnGtIoi6 (e:E):IntegrableOn (fun a => a*computableGtTail ρ e a) (Ioi 0) := by
  refine Integrable.mono' (intOnGtExp (Real.exp (‖e‖ ^ 2/2)))
    (measurable_id.mul (antitone21 h ρ e).measurable).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt ha) (valNonneg100 ρ e a))]
  exact mul_le_mul_of_nonneg_left (lelengthzero h ρ e a) (le_of_lt ha)
/-- 由norm_mul推得intOnGtIio -/
private theorem intOnGtIio (e:E):IntegrableOn (fun a => a*(1-computableGtTail ρ e a)) (Iio 0) := by
  have int:IntegrableOn (fun a:ℝ => -a*(Real.exp (‖e‖ ^ 2/2)*Real.exp a)) (Iio 0) := by
    simpa using (intOnGtExp (Real.exp (‖e‖ ^ 2/2))).comp_neg
  refine Integrable.mono' int
    (measurable_id.mul ((antitone21 h ρ e).measurable.const_sub 1)).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
  rw [norm_mul, Real.norm_of_nonpos (le_of_lt ha), Real.norm_of_nonneg (sub_nonneg.2 (oneBd159 h ρ e a))]
  exact mul_le_mul_of_nonneg_left (subLeExp h ρ e a) (neg_nonneg.2 (le_of_lt ha))
/-- 化简验证IsL2Fil -/
theorem readGt4 (e:E):IsL2Fil fun b => W.read Unit (ρ.zRange e b ⟨0, 0⟩) where
  anti := antitoneGtRead W e
  left := readEqIio h W e
  top := readEqTop h W e
  bot := readEqBot h W e
  integrableOn_Ioi_mul_val := by simpa only [read2] using intOnGtIoi6 h e
  integrableOn_Iio_mul_sub_val := by simpa only [read2, subEqOne4 h] using intOnGtIio h e
/-- 由L2F.ofIsFil构造exLogCard -/
def exLogCard (e:E):L2F (W.N.Sub Unit) := L2F.ofIsFil _ (readGt4 h W e)
/-- 按定义，把阶梯值化为W.read -/
theorem stepEqRead (e:E) (b:ℝ):(exLogCard h W e).step b = W.read Unit (ρ.zRange e b ⟨0, 0⟩) := rfl
/-- 将rankMes写作computableGtTail值 -/
theorem real3 (e:E) (b:ℝ):(exLogCard h W e).rankMes.real (Ici b) = computableGtTail ρ e b := by
  rw [L2F.rankstep, stepEqRead, read2]
/-- 验证rankMes总测度为一 -/
instance (e:E):IsProbabilityMeasure (exLogCard h W e).rankMes :=
  isProbabilityMeasure_iff_real.2 (by rw [L2F.rankuniv, subEqOne4 h])
/-- 验证L2F.rankMeas总测度为一 -/
instance (ξ η:E):IsProbabilityMeasure (L2F.rankMeas (exLogCard h W ξ) (exLogCard h W η)) :=
  isProbabilityMeasure_iff_real.2 (by rw [L2F.mesId5, subEqOne4 h])
end APF.FlatR.IciSpace
end
end

/- P.M58584 -/
section
open Matrix Finset
noncomputable section
namespace APF.FlatR.PreBlock
open SMS SMS.Sub
variable {M N:SMS.{0} ℚ} {ι ι' κ μ:Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]
/-- 把映射化为detNeZero2 -/
theorem mul217 (p:Matrix κ μ ℚ) (q:Matrix μ ι ℚ) (U:ι → M.Sub Unit):(detNeZero2 q U).map p = detNeZero2 (p*q) U := by
  unfold detNeZero2
  rw [Finset.apply_sup_eq_sup_comp (Sub.map p) (Sub.subSubmodules p) (Sub.subEqBot2 p)]
  refine Finset.sup_congr rfl fun i _ => ?_
  exact Sub.hIdL p _ (U i)
/-- 将detNeZero2化为并 -/
theorem mat68 (q:Matrix μ ι ℚ) (q':Matrix μ ι' ℚ) (U:ι → M.Sub Unit) (U':ι' → M.Sub Unit) :
    detNeZero2 (fromCols q q') (Sum.elim U U') = detNeZero2 q U ⊔ detNeZero2 q' U' := by
  unfold detNeZero2
  rw [← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl
/-- 把detNeZero2化为mvPIffEval -/
theorem mat65 [DecidableEq κ] (K:κ → M.Sub Unit) :
    detNeZero2 (1:Matrix κ κ ℚ) K = mvPIffEval (1:Matrix κ κ ℚ) K := by
  refine le_antisymm (Finset.sup_le fun i _ => Finset.le_inf fun k _ => ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    change (fun _ => ∑ m, (1:Matrix κ κ ℚ) k m • ∑ u, (1:Matrix κ κ ℚ) m i • x u) ∈ (K k).1
    by_cases h:k = i
    · subst h
      simpa [Matrix.one_apply, ite_smul] using hx
    · convert (K k).1.zero_mem using 1
      funext
      simp [Matrix.one_apply, ite_smul, h]
  · refine univLeB (fun k => of fun _ m => (1:Matrix κ κ ℚ) k m)
      (fun k => of fun m _ => (1:Matrix κ κ ℚ) m k) ?_
      fun k => Finset.le_sup (f := fun i => Sub.colImage (fun m => (1:Matrix κ κ ℚ) m i) (K i)) (mem_univ k)
    ext k l
    simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply]
/-- 把逆像化为mvPIffEval -/
theorem comapSmEqMul (p:Matrix κ μ ℚ) (q:Matrix μ ι ℚ) (K:κ → M.Sub Unit) :
    (mvPIffEval p K).comap q = mvPIffEval (p*q) K := by
  unfold mvPIffEval
  rw [Finset.apply_inf_eq_inf_comp (Sub.comap q) (Sub.comapSmId3 q) (Sub.subEqTop2 q)]
  refine Finset.inf_congr rfl fun i _ => ?_
  exact Sub.comapEqV _ q (K i)
/-- 展开证app与detNeZero2换序 -/
theorem app30 (φ:M.Hom N) (q:Matrix μ ι ℚ) (U:ι → M.Sub Unit) :
    φ.app μ (detNeZero2 q U) = detNeZero2 q (φ.app Unit ∘ U) := by
  unfold detNeZero2
  rw [map_finset_sup]
  exact Finset.sup_congr rfl fun i _ => φ.app_map _ _
/-- 展开证app与mvPIffEval换序 -/
theorem app24 (φ:M.Hom N) (p:Matrix κ μ ℚ) (K:κ → M.Sub Unit) :
    φ.app μ (mvPIffEval p K) = mvPIffEval p (φ.app Unit ∘ K) := by
  unfold mvPIffEval
  rw [map_finset_inf]
  exact Finset.inf_congr rfl fun i _ => φ.app_comap _ _
end APF.FlatR.PreBlock
end
end

/- P.M55705 -/
section
open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittVan
section Graded
variable (K:Type) {O:Type} [Field K] [CommRing O] [Algebra K O]
/-- 用restrictScalars定义poly65 -/
private def poly65 (k:ℕ):O →ₗ[K] Polynomial O :=
  (Polynomial.monomial k).restrictScalars K
/-- 按定义，把poly65化为单项式 -/
private lemma poly57 (k:ℕ) (u:O) :
    poly65 K k u = Polynomial.monomial k u := rfl
variable {K}
/-- 证明poly65保持乘法 -/
private lemma poly97 (a b:ℕ) (x y:O) :
    poly65 K (a+b) (x*y) = poly65 K a x*poly65 K b y := by
  simp [poly57, Polynomial.monomial_mul_monomial]
/-- 双向比较，把映射化为积 -/
private lemma poly77 (a b:ℕ) (P Q:Submodule K O) :
    (P*Q).map (poly65 K (a+b)) = P.map (poly65 K a)*Q.map (poly65 K b) := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, Submodule.mul_le]
    intro x hx y hy
    rw [Submodule.mem_comap, poly97]
    exact Submodule.mul_mem_mul (Submodule.mem_map_of_mem hx) (Submodule.mem_map_of_mem hy)
  · rw [Submodule.mul_le]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← poly97]
    exact Submodule.mem_map_of_mem (Submodule.mul_mem_mul hx hy)
/-- 对k归纳，把幂化为映射 -/
private lemma poly88 (U:Submodule K O) (k:ℕ) :
    U.map (poly65 K 1)^k = (U^k).map (poly65 K k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, Submodule.one_eq_span, Submodule.one_eq_span, Submodule.map_span,
      Set.image_singleton]
    simp [poly57]
  | succ k ih => rw [pow_succ, pow_succ, ih, poly77]
/-- 整数运算得z.coeff (s+1)=0 -/
private lemma coeffEqZero39 (U:Submodule K O) (s:ℕ) {z:Polynomial O}
    (hz:z ∈ ⨆ j ≤ s, U.map (poly65 K 1)^j):z.coeff (s+1) = 0 := by
  have hle:(⨆ j ≤ s, U.map (poly65 K 1)^j) ≤
      LinearMap.ker ((Polynomial.lcoeff O (s+1)).restrictScalars K) := by
    refine iSup₂_le fun j hj => ?_
    rw [poly88, Submodule.map_le_iff_le_comap]
    intro x _
    simp only [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.restrictScalars_apply,
      Polynomial.lcoeff_apply, poly57, Polynomial.coeff_monomial]
    simp [show j ≠ s+1 by omega]
  simpa using hle hz
end Graded
/-- 用hHnormPoly推出NumRk -/
theorem varHouse:DepLiouville := by
  intro hP hN σ K _ _ _ J
  classical
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian J:J.FG)
  let U:Submodule K (MvPolynomial σ K) := Submodule.span K (S:Set (MvPolynomial σ K))
  let V:Submodule K (Polynomial (MvPolynomial σ K)) := U.map (poly65 K 1)
  have hSmEqSm:V.FG := (Submodule.fg_span S.finite_toSet).map _
  obtain ⟨V', s, hVBound, hHnormPoly, -, hpowA⟩ := hN K K (Polynomial (MvPolynomial σ K))
    (Polynomial (MvPolynomial σ K)) (Fintype.card σ+1) V 0 (hP K σ) hSmEqSm (by rw [Submodule.map_zero]; simp)
  simp only [Submodule.span_eq] at hpowA
  have hinj:Function.Injective (poly65 K 1:MvPolynomial σ K → Polynomial (MvPolynomial σ K)) :=
    Polynomial.monomial_injective 1
  set U' := V'.comap (poly65 K 1)
  have hPoly31:U'.map (poly65 K 1) = V' :=
    Submodule.map_comap_eq_of_le (hVBound.trans (LinearMap.map_le_range (f := poly65 K 1)))
  have hMatE26:U' ≤ U := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hVBound (Submodule.mem_comap.mp hx)
    rwa [← hinj hyx]
  have hrank:Module.finrank K U' ≤ Fintype.card σ+1 := by
    rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj U'), hPoly31]
    exact hHnormPoly
  have key:U^(s+1) ≤ U'*U^s := by
    intro u hu
    have h1:poly65 K (s+1) u ∈ V^(s+1) := by
      rw [poly88]; exact Submodule.mem_map_of_mem hu
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (hpowA h1)
    rw [← hPoly31, poly88, ← poly77] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    have hz0Aux := coeffEqZero39 U s hz
    have hc:w = u := by
      have := congrArg (fun q:Polynomial (MvPolynomial σ K) => q.coeff (s+1)) hyz
      simpa [poly57, Polynomial.coeff_monomial, hz0Aux, add_comm 1 s] using this
    rw [← hc]
    exact hw
  have hiterA: ∀ j, U^(s+j) ≤ U'^j*U^s := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc U^(s+(j+1)) = U^(s+j)*U := by rw [← add_assoc, pow_succ]
        _ ≤ U'^j*U^s*U := mul_le_mul' ih le_rfl
        _ = U'^j*U^(s+1) := by rw [mul_assoc, pow_succ]
        _ ≤ U'^j*(U'*U^s) := mul_le_mul' le_rfl key
        _ = U'^(j+1)*U^s := by rw [pow_succ, mul_assoc]
  have:FiniteDimensional K U := FiniteDimensional.span_finset K S
  have:FiniteDimensional K U' := Submodule.finiteDimensional_of_le hMatE26
  let b := Module.finBasis K U'
  let g:Fin (Fintype.card σ+1) → MvPolynomial σ K := fun i =>
    if h:(i:ℕ) < Module.finrank K U' then (b ⟨i, h⟩:MvPolynomial σ K) else 0
  have hg: ∀ i, g i ∈ U' := by
    intro i
    simp only [g]
    split_ifs
    · exact (b _).2
    · exact zero_mem _
  set I := Ideal.span (Set.range g)
  have hRestrictScalarsEqBy_2:U' ≤ I.restrictScalars K := by
    intro x hx
    have hx':x = ∑ i, b.repr ⟨x, hx⟩ i • (b i:MvPolynomial σ K) := by
      have := congrArg U'.subtype (b.sum_repr ⟨x, hx⟩)
      rw [map_sum] at this
      simpa using this.symm
    rw [hx']
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    refine Ideal.subset_span ⟨⟨i, lt_of_lt_of_le i.2 hrank⟩, ?_⟩
    simp [g, i.2]
  have hpowI: ∀ j, U'^j ≤ (I^j).restrictScalars K := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_succ]
      exact Submodule.mul_le.mpr fun x hx y hy => Ideal.mul_mem_mul (ih hx) (hRestrictScalarsEqBy_2 hy)
  have hLe_75:U ≤ J.restrictScalars K :=
    Submodule.span_le.mpr fun x hx => hS ▸ Ideal.subset_span hx
  have hJU:J ≤ Ideal.span (↑U:Set (MvPolynomial σ K)) := by
    rw [← hS]
    exact Ideal.span_mono (Submodule.subset_span:(S:Set (MvPolynomial σ K)) ⊆ U)
  have hJpow: ∀ n, J^n ≤ Ideal.span (↑(U^n):Set (MvPolynomial σ K)) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
      exact Ideal.subset_span (Submodule.one_le.mp le_rfl)
    | succ n ih =>
      rw [pow_succ]
      refine (Ideal.mul_mono ih hJU).trans ?_
      rw [Ideal.span_mul_span, pow_succ]
      exact Ideal.span_mono (Submodule.mul_subset_mul _ _)
  refine ⟨g, s, fun i => hLe_75 (hMatE26 (hg i)), fun j => (hJpow (s+j)).trans (Ideal.span_le.mpr ?_)⟩
  intro x hx
  have hfin:U'^j*U^s ≤ (I^j).restrictScalars K :=
    Submodule.mul_le.mpr fun y hy z _ => Ideal.mul_mem_right z _ (hpowI j hy)
  exact hfin (hiterA j hx)
end Arithmetic.WittVan
end
end
