import Conjectures.Goldbach.AlreadRationalRadical.RankLattices
import Conjectures.Goldbach.AlreadRationalRadical.PartitionEntropy
import Conjectures.Goldbach.AlreadRationalRadical.MeasureExtension

/-! 将带有限坐标集的张量按克罗内克积相乘，并研究相应的单调量和距离估计。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/
/-- 保留投影的依赖参数类型。 -/
private abbrev projectionType15 {T:Sort*} (_:T) := T

/- Q.M38425 -/
section
namespace MulSec
open Finset
variable {K V X Y Z:Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y] [Fintype Z]
omit [Fintype X] in
/-- 构造MesEquiv所需映射 -/
lemma MesEquiv.trans {S:(V → X) → K} {T:(V → Y) → K} {R:(V → Z) → K}
    (h:MesEquiv S T) (h':MesEquiv T R):MesEquiv S R := by
  obtain ⟨A, hA⟩ := h; obtain ⟨B, hB⟩ := h'
  refine ⟨fun v x z => ∑ y, A v x y*B v y z, fun x => ?_⟩
  simp only [hA, hB, Fintype.prod_sum, prod_mul_distrib, mul_sum, sum_mul, mul_assoc]
  exact sum_comm
omit [Fintype X] in
/-- 构造MesEquiv所需映射 -/
lemma MesEquiv.midFldGt {S:(V → X) → K} {T:(V → Y) → K} (a:V → X → K) (g:V → X → Y)
    (h: ∀ x, S x = (∏ v, a v (x v))*T fun v => g v (x v)):MesEquiv S T := by
  classical
  refine ⟨fun v x y => a v x*if y = g v x then 1 else 0, fun x => ?_⟩
  rw [h, Fintype.sum_eq_single (fun v => g v (x v))]
  · simp
  · intro y hy
    obtain ⟨v, hvAux⟩ := Function.ne_iff.1 hy
    rw [prod_eq_zero (mem_univ v) (by simp [hvAux]), zero_mul]
omit [Fintype X] in
/-- 化简得MesEquiv S T -/
lemma MesEquiv.sub' {S:(V → X) → K} {T:(V → Y) → K} (g:V → X → Y)
    (h: ∀ x, S x = T fun v => g v (x v)):MesEquiv S T :=
  MesEquiv.midFldGt (fun _ _ => 1) g (by simpa using h)
/-- 按定义得MesEquiv S S -/
lemma MesEquiv.reflA (S:(V → X) → K):MesEquiv S S := MesEquiv.sub' (fun _ x => x) fun _ => rfl
omit [Fintype X] in
/-- 化简得MesEquiv S T -/
lemma MesEquiv.detLog {S:(V → X) → K} {T:(V → Y) → K} (o:V) (a:X → K) (g:V → X → Y)
    (h: ∀ x, S x = a (x o)*T fun v => g v (x v)):MesEquiv S T :=
  MesEquiv.midFldGt (fun v x => if v = o then a x else 1) g (by simpa using h)
/-- 用积定义kronMapEqTr -/
def kronMapEqTr (S:(V → X) → K) (T:(V → Y) → K) (z:V → X × Y):K :=
  S (fun v => (z v).1)*T fun v => (z v).2
/-- 构造MesEquiv所需映射 -/
lemma MesEquiv.mul {X' Y':Type} {S:(V → X') → K} {S':(V → Y') → K} {T:(V → X) → K}
    {T':(V → Y) → K} (h:MesEquiv S T) (h':MesEquiv S' T'):MesEquiv (kronMapEqTr S S') (kronMapEqTr T T') := by
  obtain ⟨A, hA⟩ := h; obtain ⟨B, hB⟩ := h'
  refine ⟨fun v x y => A v x.1 y.1*B v x.2 y.2, fun x => ?_⟩
  rw [← (Equiv.arrowProdEquivProdArrow V (fun _ => X) (fun _ => Y)).symm.sum_comp,
    Fintype.sum_prod_type]
  simp only [kronMapEqTr, hA, hB, sum_mul_sum, prod_mul_distrib]
  refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
  ring
/-- 通过G构造comap2 -/
def comap2 (o:V) (G:X → (V → Y) → K) (z:V → X × Y):K := G (z o).1 fun v => (z v).2
/-- 构造MesEquiv所需映射 -/
lemma MesEquiv.sumGt2 (o:V) (a:Y → X → K) (G:X → (V → Y) → K) :
    MesEquiv (fun z:V → Y => ∑ t, a (z o) t*G t z) (comap2 o G) := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨t0⟩⟩
  · exact ⟨fun _ _ _ => 0, fun x => by
      have:IsEmpty (V → X × Y) := ⟨fun f => hX.elim (f o).1⟩
      simp⟩
  refine ⟨fun v s y => (if v = o then a s y.1 else if y.1 = t0 then 1 else 0) *
    if y.2 = s then 1 else 0, fun x => ?_⟩
  symm
  refine (Fintype.sum_of_injective (fun t v => (if v = o then t else t0, x v)) ?_ _ _ ?_ ?_).symm
  · intro t t' h; simpa using congrFun h o
  · intro y hy
    by_contra hNeA
    refine hy ⟨(y o).1, funext fun v => ?_⟩
    have := prod_ne_zero_iff.1 (left_ne_zero_of_mul hNeA) v (mem_univ v)
    by_cases hvAux:v = o
    · subst hvAux; ext <;> simp_all
    · ext <;> simp_all
  · intro t
    rw [prod_eq_single o (fun v _ hvAux => by simp [hvAux]) (by simp)]
    simp [comap2]
/-- 逐点得MesEquiv S (comap2 o G) -/
lemma MesEquiv.comap14 (o:V) (a:Y → X → K) {G:X → (V → Y) → K} {S:(V → Y) → K}
    (h: ∀ z, S z = ∑ t, a (z o) t*G t z):MesEquiv S (comap2 o G) := by
  rw [funext h]; exact MesEquiv.sumGt2 o a G
open Classical in
/-- 按条件分段定义adjTop -/
noncomputable def adjTop (p:Prop):K := if p then 1 else 0
/-- 由同余性求adjTop的值 -/
lemma indep5 (p:Prop) [Decidable p]:(adjTop p:K) = if p then 1 else 0 := by
  unfold adjTop; congr
/-- 化简证adjTop为一 -/
@[simp] lemma one4:(adjTop True:K) = 1 := by simp [adjTop]
/-- 化简证adjTop为零 -/
@[simp] lemma valEqZero75:(adjTop False:K) = 0 := by simp [adjTop]
/-- 分类，将积写作adjTop值 -/
lemma mul11 (p q:Prop):(adjTop p*adjTop q:K) = adjTop (p ∧ q) := by
  by_cases p <;> by_cases q <;> simp [*]
/-- 把连乘化为adjTop -/
lemma prodId (p:X → Prop):(∏ i, adjTop (p i):K) = adjTop (∀ i, p i) := by
  classical
  simp only [indep5, prod_boole]; congr 1; simp
/-- 化简得∑i,adjTop (a=i)*f i=f a -/
@[simp] lemma sumEqP (a:X) (f:X → K): ∑ i, adjTop (a = i)*f i = f a := by
  classical simp [indep5]
/-- 化简得∑i,adjTop (i=a)*f i=f a -/
@[simp] lemma sum4 (a:X) (f:X → K): ∑ i, adjTop (i = a)*f i = f a := by
  classical simp [indep5]
/-- 指定有限指标集和取值函数的张量。 -/
structure TensObj (K V:Type):Type 1 where
  X:Type
  [fin:Fintype X]
  f:(V → X) → K
/-- 为@TensObj.fin给出projectionType15 -/
instance gi2474x106x0:projectionType15 @TensObj.fin := @TensObj.fin
/-- 打包有限类型X及函数f -/
abbrev mat26 (f:(V → X) → K):TensObj K V := ⟨X, f⟩
/-- 赋予DerOrd K V乘法 -/
instance:Mul (TensObj K V) := ⟨fun S T => mat26 (kronMapEqTr S.f T.f)⟩
/-- 赋予DerOrd K V单位元 -/
instance:One (TensObj K V) := ⟨mat26 fun _:V → Unit => 1⟩
/-- 要求ProjVarsCond2含mono及和 -/
structure ProjVarsCond2 (ψ:TensObj K V → ℝ):Prop where
  mono: ∀ S T, MesEquiv (TensObj.f S) (TensObj.f T) → ψ S ≤ ψ T
  add: ∀ (X:Type) [Fintype X] (F G:(V → X) → K), ψ (mat26 (F+G)) ≤ ψ (mat26 F)+ψ (mat26 G)
  zero: ∀ (X:Type) [Fintype X], ψ (mat26 (0:(V → X) → K)) = 0
variable {ψ φ:TensObj K V → ℝ}
/-- 比较ψ在mat26 S和mat26 T处 -/
lemma ProjVarsCond2.rkBd (h:ProjVarsCond2 ψ) {S:(V → X) → K} {T:(V → Y) → K} (H:MesEquiv S T) :
    ψ (mat26 S) ≤ ψ (mat26 T) := h.mono _ _ H
/-- 比较ψ在mat26 S和mat26 T处 -/
lemma ProjVarsCond2.midFldGt (h:ProjVarsCond2 ψ) {S:(V → X) → K} {T:(V → Y) → K} (g:V → X → Y)
    (H: ∀ x, S x = T fun v => g v (x v)):ψ (mat26 S) ≤ ψ (mat26 T) := h.rkBd (MesEquiv.sub' g H)
/-- 用有限和控制ψ -/
lemma ProjVarsCond2.mprA (h:ProjVarsCond2 ψ) {ι:Type*} (s:Finset ι) (F:ι → (V → X) → K) :
    ψ (mat26 (∑ i ∈ s, F i)) ≤ ∑ i ∈ s, ψ (mat26 (F i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi]; linarith [h.add X (F i) (∑ i ∈ s, F i)]
/-- 用Fintype.card ι*b控制ψ -/
lemma ProjVarsCond2.infLeHt (h:ProjVarsCond2 ψ) {ι:Type*} [Fintype ι] {G:(V → X) → K} (F:ι → (V → X) → K)
    (hG: ∀ x, G x = ∑ i, F i x) {b:ℝ} (hb: ∀ i, ψ (mat26 (F i)) ≤ b) :
    ψ (mat26 G) ≤ Fintype.card ι*b := by
  have:G = ∑ i, F i := funext fun x => by simp [hG]
  rw [this]
  refine (h.mprA _ _).trans ((sum_le_sum fun i _ => hb i).trans (by simp))
variable [Inhabited V]
/-- 由单调性得0≤ψ T -/
lemma ProjVarsCond2.valNonneg3 (h:ProjVarsCond2 ψ) (T):0 ≤ ψ T := by
  rw [← h.zero T.X]
  exact h.mono _ _ (MesEquiv.detLog default (fun _ => 0) (fun _ x => x) fun x => by simp)
open Classical in
omit [Fintype X] in
/-- 分类验证MesEquiv -/
lemma defaultDistribGt (F:(V → X) → K) (y:V → X) (T:(V → Y) → K) (t:V → Y) (ht:T t ≠ 0) :
    MesEquiv (fun x => if x = y then F y else 0) T := by
  refine MesEquiv.midFldGt (fun v s => (if v = default then F y*(T t)⁻¹ else 1)*if s = y v then 1 else 0)
    (fun v _ => t v) fun x => ?_
  simp only [prod_mul_distrib, prod_ite_eq', mem_univ, ite_true, prod_boole, forall_const,
    funext_iff]
  split_ifs <;> simp [ht]
/-- 用基数控制ψ T -/
lemma ProjVarsCond2.valLePow (h:ProjVarsCond2 ψ) (T:TensObj K V):ψ T ≤ Fintype.card (V → T.X)*ψ 1 := by
  classical
  refine h.infLeHt (G := T.f) (fun y x => if x = y then T.f y else 0) (fun x => by simp) fun y => ?_
  refine h.mono _ _ ?_
  convert defaultDistribGt T.f y (1:TensObj K V).f (fun _ => ()) one_ne_zero
/-- 构造Cone所需见证 -/
lemma coneCard:Cone (fun T:TensObj K V => (Fintype.card (V → T.X):ℝ)) {ψ | ProjVarsCond2 ψ} where
  closed := by
    have:{ψ:TensObj K V → ℝ | ProjVarsCond2 ψ} = (⋂ (S) (T) (_:MesEquiv (TensObj.f S) (TensObj.f T)), {ψ | ψ S ≤ ψ T}) ∩
        (⋂ (S:TensObj K V) (G), {ψ | ψ (mat26 (S.f+G)) ≤ ψ S+ψ (mat26 G)}) ∩
        ⋂ (S:TensObj K V), {ψ | ψ (mat26 (0:(V → S.X) → K)) = 0} := by
      ext ψ
      simp only [Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨⟨h.mono, fun S G => h.add _ S.f G⟩, fun S => h.zero _⟩,
        fun h => ⟨h.1.1, fun X _ F G => h.1.2 (mat26 F) G, fun X _ => h.2 (mat26 (0:(V → X) → K))⟩⟩
    rw [this]
    refine (IsClosed.inter ?_ ?_).inter ?_
    · exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
  add f hf g hg := ⟨fun S T h => add_le_add (hf.mono S T h) (hg.mono S T h),
    fun X _ F G => by
      have := hf.add X F G; have := hg.add X F G; simp only [Pi.add_apply]; linarith,
    fun X _ => by simp [hf.zero, hg.zero]⟩
  smul f hf a ha := ⟨fun S T h => mul_le_mul_of_nonneg_left (hf.mono S T h) ha,
    fun X _ F G => by
      have := mul_le_mul_of_nonneg_left (hf.add X F G) ha
      simp only [Pi.smul_apply, smul_eq_mul]; linarith,
    fun X _ => by simp [hf.zero]⟩
  tr f hf S := ⟨fun A B h => hf.mono _ _ ((MesEquiv.reflA _).mul h),
    fun X _ F G => by
      have:kronMapEqTr S.f (F+G) = kronMapEqTr S.f F+kronMapEqTr S.f G := funext fun z => by simp [kronMapEqTr, mul_add]
      show f (mat26 (kronMapEqTr S.f (F+G))) ≤ _
      rw [this]; exact hf.add _ _ _,
    fun X _ => by
      have:kronMapEqTr S.f (0:(V → X) → K) = 0 := funext fun z => by simp [kronMapEqTr]
      show f (mat26 (kronMapEqTr S.f (0:(V → X) → K))) = _
      rw [this]; exact hf.zero _⟩
  comm f hf := by
    have: ∀ S T U, f (S*(T*U)) ≤ f (T*(S*U)) := fun S T U =>
      hf.mono _ _ (MesEquiv.sub' (fun _ z => (z.2.1, z.1, z.2.2)) fun x => mul_left_comm _ _ _)
    exact fun S T U => le_antisymm (this _ _ _) (this _ _ _)
  one f hf S := le_antisymm (hf.mono _ _ (MesEquiv.sub' (fun _ z => z.1) fun x => mul_one _))
    (hf.mono _ _ (MesEquiv.sub' (fun _ z => (z, ())) fun x => (mul_one _).symm))
  valLePow f hf U := ⟨hf.valNonneg3 U, hf.valLePow U⟩
/-- smSMon含one及乘积 -/
structure smSMon (φ:TensObj K V → ℝ):Prop extends ProjVarsCond2 φ where
  one:φ 1 = 1
  mul: ∀ S T, φ (S*T) = φ S*φ T
/-- 选取φ控制乘r.1的积 -/
theorem ProjVarsCond2.eval2 (h:ProjVarsCond2 ψ) (h1:ψ 1 = 1) (R:Set (ℝ × TensObj K V × ℝ × TensObj K V))
    (hR: ∀ r ∈ R, ∀ U, r.1*ψ (r.2.1*U) ≤ r.2.2.1*ψ (r.2.2.2*U)) :
    ∃ φ, smSMon φ ∧ ∀ r ∈ R, r.1*φ r.2.1 ≤ r.2.2.1*φ r.2.2.2 := by
  obtain ⟨g, hg, g1, idealIdentity⟩ := (coneCard.evRange R).finInf (f := ψ) ⟨h, hR⟩ h1
  exact ⟨g, ⟨hg.1, g1, idealIdentity⟩, fun r hr => by simpa [idealIdentity, g1] using hg.2 r hr 1⟩
omit [Inhabited V] in
/-- 将φ化为积 -/
lemma smSMon.mul' (h:smSMon φ) (S:(V → X) → K) (T:(V → Y) → K) :
    φ (mat26 (kronMapEqTr S T)) = φ (mat26 S)*φ (mat26 T) := h.mul (mat26 S) (mat26 T)
/-- 由单调性得1≤φ (mat26 T) -/
lemma smSMon.logBd2 (h:smSMon φ) (T:(V → X) → K) (t) (ht:T t ≠ 0):1 ≤ φ (mat26 T) := by
  rw [← h.one]
  exact h.mono _ _ (MesEquiv.detLog default (fun _ => (T t)⁻¹) (fun v _ => t v) fun x =>
    (inv_mul_cancel₀ ht).symm)
omit [Inhabited V] in
/-- 由单调性证φ不超过一 -/
lemma smSMon.logLeRk4 (h:smSMon φ) (o:V) (a:X → K):φ (mat26 fun z:V → X => a (z o)) ≤ 1 := by
  rw [← h.one]
  exact h.mono _ _ (MesEquiv.detLog o a (fun _ _ => ()) fun x => (mul_one _).symm)
/-- 用连乘定义rkEqSm -/
def rkEqSm (n:ℕ) (T:(V → X) → K) (z:V → Fin n → X):K := ∏ i, T fun v => z v i
/-- 归纳，将φ值化为φ (mat26 T)^n -/
lemma smSMon.pow (h:smSMon φ) (T:(V → X) → K) (n:ℕ):φ (mat26 (rkEqSm n T)) = φ (mat26 T)^n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact le_antisymm (h.logLeRk4 default fun _ => 1) (h.logBd2 _ default (by simp [rkEqSm]))
  | succ n ih =>
    rw [pow_succ', ← ih, ← h.mul']
    refine le_antisymm (h.mono _ _ (MesEquiv.sub' (fun _ z => (z 0, Fin.tail z)) fun x => ?_))
      (h.mono _ _ (MesEquiv.sub' (fun _ z => Fin.cons z.1 z.2) fun x => ?_)) <;>
    simp [rkEqSm, kronMapEqTr, Fin.prod_univ_succ, Fin.tail]
end MulSec
end

/- Q.M29380 -/
section
namespace MulSec
open Finset Filter
/-- 反证得x≤y -/
lemma aNonpos {x y C:ℝ} (e:ℕ) (hy:0 < y)
    (h: ∀ n:ℕ, x^n ≤ C*((n:ℝ)+1)^e*y^n):x ≤ y := by
  by_contra hc
  have hr:1 < x/y := (one_lt_div hy).2 (not_le.1 hc)
  have := ((tendsto_pow_const_div_const_pow_of_one_lt e hr).comp
    (tendsto_add_atTop_nat 1)).const_mul (C*(x/y))
  rw [mul_zero] at this
  refine absurd (ge_of_tendsto' (b := 1) this fun n => ?_) (by norm_num)
  have hx:0 < x := hy.trans (not_le.1 hc)
  simp only [Function.comp, Nat.cast_add, Nat.cast_one]
  rw [mul_div_assoc', one_le_div (by positivity), pow_succ, mul_right_comm, div_pow]
  gcongr
  rw [div_le_iff₀ (by positivity)]; exact h n
variable {K V X Y Z:Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y] [Fintype Z]
  [Inhabited V] {φ:TensObj K V → ℝ}
/-- 由adjTop构造aevalId -/
noncomputable def aevalId (K X:Type) [Field K] (u v w:V) (x:V → X):K :=
  adjTop (x u = x v ∧ x u = x w)
/-- 以二为底取对数 -/
noncomputable def g (φ:TensObj K V → ℝ) (u v w:V):ℝ :=
  Real.log (φ (mat26 (aevalId K Bool u v w)))/Real.log 2
/-- 取d为g φ u v v -/
noncomputable def d (φ:TensObj K V → ℝ) (u v:V):ℝ := g φ u v v
omit [Inhabited V] in
/-- 比较φ第1参数的影响 -/
lemma smSMon.matBd137 (h:smSMon φ) (hc:Fintype.card X ≤ Fintype.card Y) (u v w) :
    φ (mat26 (aevalId K X u v w)) ≤ φ (mat26 (aevalId K Y u v w)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact h.rkBd (MesEquiv.sub' (fun _ => e) fun x => by simp [aevalId])
/-- 用外延性，将φ化为幂 -/
lemma smSMon.mat852 (h:smSMon φ) (n u v w) :
    φ (mat26 (aevalId K (Fin n → X) u v w)) = φ (mat26 (aevalId K X u v w))^n := by
  rw [← h.pow]; congr 2; ext z
  simp [aevalId, rkEqSm, prodId, funext_iff, forall_and]
/-- 化简证φ不小于一 -/
lemma smSMon.oneLeMat3 (h:smSMon φ) [Nonempty X] (u v w):1 ≤ φ (mat26 (aevalId K X u v w)) :=
  h.logBd2 _ (fun _ => Classical.arbitrary X) (by simp [aevalId])
/-- 张量度量中有0≤g φ u v w -/
lemma smSMon.valNonneg17 (h:smSMon φ) (u v w):0 ≤ g φ u v w :=
  div_nonneg (Real.log_nonneg (h.oneLeMat3 u v w)) (Real.log_nonneg one_le_two)
/-- 张量度量中有0≤d φ u v -/
lemma smSMon.valNonneg14 (h:smSMon φ) (u v):0 ≤ d φ u v := h.valNonneg17 ..
/-- 把φ值写成二的幂 -/
lemma smSMon.matEqPow5 (h:smSMon φ) (u v w):φ (mat26 (aevalId K Bool u v w)) = 2^g φ u v w := by
  rw [g, Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
    Real.exp_log (one_pos.trans_le (h.oneLeMat3 u v w))]
/-- 双向比较，将φ化为幂 -/
lemma smSMon.evalInl6 (h:smSMon φ) [Nonempty X] (u v w) :
    φ (mat26 (aevalId K X u v w)) = (Fintype.card X:ℝ)^g φ u v w := by
  have hq:0 < Fintype.card X := Fintype.card_pos
  have hg := h.valNonneg17 u v w
  have e: ∀ (a:ℝ) (n:ℕ), 0 ≤ a → (a^g φ u v w)^n = (a^n)^g φ u v w := fun a n ha => by
    rw [← Real.rpow_mul_natCast ha, ← Real.rpow_natCast_mul ha, mul_comm]
  refine le_antisymm (aNonpos (C := 2^g φ u v w) 0 (by positivity) fun n => ?_)
    (aNonpos (C := 2^g φ u v w) 0 (one_pos.trans_le (h.oneLeMat3 u v w)) fun n => ?_)
  all_goals
    have h1 := Nat.pow_log_le_self 2 (pow_pos hq n).ne'
    have h2 := (Nat.lt_pow_succ_log_self one_lt_two (Fintype.card X^n)).le
    generalize Nat.log 2 _ = k at h1 h2
    rw [← h.mat852, pow_zero, mul_one, e _ _ (by positivity)]
  · refine (h.matBd137 (Y := Fin (k+1) → Bool) (by simpa using h2) u v w).trans ?_
    rw [h.mat852, h.matEqPow5, pow_succ', e _ _ two_pos.le]
    gcongr; exact_mod_cast h1
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (h.matBd137 (X := Fin k → Bool) (by simpa using h1) u v w) (by positivity))
    rw [h.mat852, h.matEqPow5, ← pow_succ', e _ _ two_pos.le]
    gcongr; exact_mod_cast h2
/-- 用2^(r*g φ u v w)控制φ -/
lemma smSMon.matLePow21 (h:smSMon φ) {r:ℝ} (hr:(Fintype.card X:ℝ) ≤ 2^r) (u v w) :
    φ (mat26 (aevalId K X u v w)) ≤ 2^(r*g φ u v w) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [Subsingleton.elim (aevalId K X u v w) 0, h.zero]; positivity
  · rw [h.evalInl6, Real.rpow_mul two_pos.le]
    exact Real.rpow_le_rpow (by positivity) hr (h.valNonneg17 ..)
/-- 用φ控制2^(r*g φ u v w) -/
lemma smSMon.powLeMat11 (h:smSMon φ) {r:ℝ} (hr:2^r ≤ (Fintype.card X:ℝ)) (u v w) :
    2^(r*g φ u v w) ≤ φ (mat26 (aevalId K X u v w)) := by
  have:Nonempty X := Fintype.card_pos_iff.1 (by
    have:(0:ℝ) < Fintype.card X := lt_of_lt_of_le (by positivity) hr
    exact_mod_cast this)
  rw [h.evalInl6, Real.rpow_mul two_pos.le]
  exact Real.rpow_le_rpow (by positivity) hr (h.valNonneg17 ..)
/-- 张量度量中有a≤b -/
lemma indAllA {a b:ℝ} (h:(2:ℝ)^a ≤ 2^b):a ≤ b :=
  (Real.rpow_le_rpow_left_iff one_lt_two).1 h
omit [Inhabited V] in
/-- 用sub推出MesEquiv -/
lemma MesEquiv.move (u v:V) (G:X → (V → Y) → K):MesEquiv (comap2 u G) (kronMapEqTr (aevalId K X u v v) (comap2 v G)) := by
  classical
  by_cases huv:u = v
  · subst huv
    exact MesEquiv.sub' (fun _ s => (s.1, s)) fun x => by simp [kronMapEqTr, aevalId]
  · refine MesEquiv.trans (T := comap2 v fun (t:X) (z:V → X × Y) =>
      adjTop ((z u).1 = t)*G t fun w => (z w).2) ?_ ?_
    · exact MesEquiv.comap14 v (fun _ _ => (1:K)) fun z => by simp [comap2]
    · exact MesEquiv.sub' (fun w s => (if w = v then s.1 else s.2.1, s.1, s.2.2)) fun x => by
        simp [kronMapEqTr, aevalId, comap2, huv]
/-- 用二的幂倍控制φ -/
lemma smSMon.move (h:smSMon φ) {r:ℝ} (hr:(Fintype.card X:ℝ) ≤ 2^r) (u v:V)
    (G:X → (V → Y) → K):φ (mat26 (comap2 u G)) ≤ 2^(r*d φ u v)*φ (mat26 (comap2 v G)) := by
  refine (h.rkBd (MesEquiv.move u v G)).trans ?_
  rw [h.mul']
  exact mul_le_mul_of_nonneg_right (h.matLePow21 hr ..) (h.valNonneg3 _)
omit [Fintype V] [DecidableEq V] [Inhabited V] in
/-- 用外延性证d的对称性 -/
lemma orCommEq (u v):d φ u v = d φ v u := by
  unfold d g; congr 4; ext x; simp only [aevalId]; congr 1; grind
/-- 用外延性得d φ u u=0 -/
lemma smSMon.valEqZero35 (h:smSMon φ) (u):d φ u u = 0 := by
  refine le_antisymm (indAllA ?_) (h.valNonneg14 ..)
  rw [d, ← h.matEqPow5, Real.rpow_zero]
  convert h.logLeRk4 u fun _:Bool => (1:K) using 3; ext; simp [aevalId]
/-- 分情形得d φ u v≤1 -/
lemma smSMon.oneBd66 (h:smSMon φ) (u v):d φ u v ≤ 1 := by
  refine indAllA ?_
  rw [d, ← h.matEqPow5, Real.rpow_one]
  refine (h.infLeHt (fun (b:Bool) x => (if x u = b then 1 else 0)*if x v = b then 1 else 0)
    (fun x => ?_) (b := 1) fun b => ?_).trans (by simp)
  · simp only [aevalId]; cases x u <;> cases x v <;> simp
  · refine le_trans ?_ (h.logLeRk4 v fun s => if s = b then 1 else 0)
    exact h.rkBd (MesEquiv.detLog u (fun s => if s = b then 1 else 0) (fun _ s => s) fun x => rfl)
/-- 分类得d φ u w≤d φ u v+d φ v w -/
lemma smSMon.triA (h:smSMon φ) (u v w):d φ u w ≤ d φ u v+d φ v w := by
  refine indAllA ?_
  have := h.move (X := Bool) (r := 1) (by simp) u v fun s (z:V → Bool) => adjTop (s = z w)
  rw [Real.rpow_add two_pos, d, d, d, ← h.matEqPow5 u w, ← h.matEqPow5 v w]
  refine (h.rkBd (MesEquiv.sub' (fun _ s => (s, s)) fun x => by simp [aevalId, comap2])).trans
    (this.trans ?_)
  rw [one_mul, d]
  gcongr
  by_cases hvAux:v = w
  · subst hvAux
    exact (h.logLeRk4 v fun s:Bool × Bool => adjTop (s.1 = s.2)).trans (h.oneLeMat3 ..)
  · exact h.rkBd (MesEquiv.sub' (fun t s => if t = w then s.2 else s.1) fun x => by
      simp [aevalId, comap2, hvAux])
/-- 用2的幂控制和式 -/
lemma smSMon.uNeRk (h:smSMon φ) {r:ℝ} (hr:(Fintype.card X:ℝ) ≤ 2^r) (p q:V) (a b:Y → X → K) :
    φ (mat26 fun z:V → Y => ∑ i, a (z p) i*b (z q) i) ≤ 2^(r*d φ p q) := by
  refine (h.rkBd (MesEquiv.sumGt2 p a fun i z => b (z q) i)).trans
    ((h.move hr p q fun i z => b (z q) i).trans ?_)
  exact mul_le_of_le_one_right (by positivity) (h.logLeRk4 q fun s:X × Y => b s.2 s.1)
end MulSec
end

/- Q.M72748 -/
section
namespace hPow7
open Finset MulSec
open Classical
noncomputable section
/-- 赋予量化式有限枚举 -/
scoped instance (priority := 100000) instFintypeZMod {ι:Type} {α:ι → Type} [Fintype ι]
    [∀ i, Fintype (α i)]:Fintype (∀ i, α i) :=
  @Pi.instFintype ι α (fun a b => propDecidable (a = b)) _ _
variable {E W:Type} [Field E] [Fintype W] [Inhabited W] {Λ Λ' ι α:Type} {A A' S S':ℕ}
/-- 要求MvPInlCarrier要求存在见证 -/
def MvPInlCarrier (A:ℕ) (φ:(Λ → W) → α):Prop :=
  ∃ s:Finset Λ, #s ≤ A ∧ ∀ x y, (∀ i ∈ s, x i = y i) → φ x = φ y
omit [Fintype W] [Inhabited W] in
/-- 推出MvPInlCarrier A' φ -/
lemma MvPInlCarrier.mono {φ:(Λ → W) → α} (h:MvPInlCarrier A φ) (hA:A ≤ A'):MvPInlCarrier A' φ :=
  h.imp fun _ h => ⟨h.1.trans hA, h.2⟩
omit [Fintype W] [Inhabited W] in
/-- 构造MvPInlCarrier所需见证 -/
lemma MvPInlCarrier.srMap [Fintype ι] (g:ι → Λ) (ψ:(ι → W) → α) (h:Fintype.card ι ≤ A) :
    MvPInlCarrier A fun x => ψ fun i => x (g i) :=
  ⟨univ.image g, card_image_le.trans h, fun _x _y H => congrArg ψ <| funext fun _i =>
    H _ (mem_image_of_mem _ (mem_univ _))⟩
omit [Fintype W] [Inhabited W] in
/-- 化简验证MvPInlCarrier -/
lemma MvPInlCarrier.ackMem (i:Λ) (ψ:W → α):MvPInlCarrier 1 fun x => ψ (x i) :=
  MvPInlCarrier.srMap (fun _:Unit => i) (fun w => ψ (w ())) (by simp)
omit [Fintype W] [Inhabited W] in
/-- 整数运算传递MvPInlCarrier条件 -/
lemma MvPInlCarrier.starE {β γ} {φ:(Λ → W) → α} {ψ:(Λ → W) → β} (h:MvPInlCarrier A φ) (h':MvPInlCarrier A' ψ)
    (g:α → β → γ):MvPInlCarrier (A+A') fun x => g (φ x) (ψ x) := by
  obtain ⟨s, h1, h2⟩ := h; obtain ⟨t, k1A, k2A⟩ := h'
  exact ⟨s ∪ t, (card_union_le ..).trans (by omega), fun x y H => by
    simp only [h2 x y fun i hi => H i (mem_union_left _ hi),
      k2A x y fun i hi => H i (mem_union_right _ hi)]⟩
omit [Fintype W] [Inhabited W] in
/-- 构造MvPInlCarrier所需见证 -/
lemma MvPInlCarrier.const (a:α):MvPInlCarrier A fun _:Λ → W => a := ⟨∅, by simp, fun _ _ _ => rfl⟩
omit [Fintype W] [Inhabited W] in
/-- 验证张量度量的MvPInlCarrier -/
lemma MvPInlCarrier.exHt (i:Λ):MvPInlCarrier 1 fun x:Λ → W => x i := MvPInlCarrier.ackMem i id
variable {f g:(Λ → W) → E}
variable {z:ℕ} [hz:Fact (2 ≤ z)] {c c':ℕ}
/-- 整数运算得z^c≤z^c' -/
lemma powBd46 (h:c ≤ c'):z^c ≤ z^c' := Nat.pow_le_pow_right (by have := hz.out; omega) h
/-- 多项式估算得a+b≤z^(c+c'+1) -/
lemma addLePow4 {a b} (h:a ≤ z^c) (h':b ≤ z^c'):a+b ≤ z^(c+c'+1) := by
  have := powBd46 (z := z) (c.le_add_right c'); have := powBd46 (z := z) (c'.le_add_left c)
  have := hz.out
  rw [pow_succ]; nlinarith
omit hz in
/-- 用幂律得a*b≤z^(c+c') -/
lemma castMat2 {a b} (h:a ≤ z^c) (h':b ≤ z^c'):a*b ≤ z^(c+c') := by
  rw [pow_add]; exact Nat.mul_le_mul h h'
/-- 张量度量中有a≤z^a -/
lemma aLePow3 (a:ℕ):a ≤ z^a := (Nat.lt_pow_self hz.out).le
/-- 要求Fintype.card ι≤z^c -/
def sr5 (z c:ℕ) (ι:Type) [Fintype ι]:Prop := Fintype.card ι ≤ z^c
/-- 推出sr5 z (Fintype.card ι) ι -/
lemma sr5.coeffEqSupp (ι:Type) [Fintype ι]:sr5 z (Fintype.card ι) ι := aLePow3 _
omit hz in
/-- 化简得sr5 z 1 (Fin z) -/
lemma sr5.fin:sr5 z 1 (Fin z) := by simp [sr5]
omit hz in
/-- 化简得sr5 z (c+c') (ι×α) -/
lemma sr5.inlMemInr [Fintype ι] [Fintype α] (h:sr5 z c ι) (h':sr5 z c' α):sr5 z (c+c') (ι × α) := by
  simpa [sr5] using castMat2 h h'
/-- 化简得sr5 z (c+c'+1) (ι ⊕ α) -/
lemma sr5.mprA [Fintype ι] [Fintype α] (h:sr5 z c ι) (h':sr5 z c' α) :
    sr5 z (c+c'+1) (ι ⊕ α) := by simpa [sr5] using addLePow4 h h'
/-- 张量度量中有sr5 z c' ι -/
lemma sr5.mono [Fintype ι] (h:sr5 z c ι) (h':c ≤ c'):sr5 z c' ι := le_trans h (powBd46 h')
end
end hPow7
end

/- Q.M51274 -/
section
namespace MulSec
open Finset
section
variable {α β:Type} [AddCommMonoid α] [AddCommMonoid β] {P:α → Prop} {Q:β → Prop}
/-- 换指标得AddCommMonH P r F -/
lemma AddCommMonH.srMap {ι:Type} [Fintype ι] (t:ι → α) (h: ∀ i, P (t i)) {r F}
    (hr:Fintype.card ι = r) (hF:F = ∑ i, t i):AddCommMonH P r F :=
  ⟨fun i => t ((Fintype.equivFinOfCardEq hr).symm i), fun _ => h _, by
    rw [hF, Equiv.sum_comp]⟩
/-- 化简得AddCommMonH P (r+s) (F+G) -/
lemma AddCommMonH.add {r s F G} (h:AddCommMonH P r F) (h':AddCommMonH P s G):AddCommMonH P (r+s) (F+G) := by
  obtain ⟨t, ht, rfl⟩ := h; obtain ⟨u, hu, rfl⟩ := h'
  exact AddCommMonH.srMap (Sum.elim t u) (by rintro (i | i); exacts [ht i, hu i]) (by simp) (by simp)
end
variable {K V X Y Z:Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y] [Fintype Z]
  [Inhabited V] {φ:TensObj K V → ℝ}
end MulSec
end

/- Q.M50374 -/
section
namespace hPow7
open Finset MulSec
open Classical
noncomputable section
variable {E W:Type} [Field E] [Fintype W] [Inhabited W] {Λ Λ' ι α V P:Type} [Fintype V]
  {z:ℕ} [hz:Fact (2 ≤ z)] {c c':ℕ} {en:P → Bool → V} {n n':P → ℕ}
  {g g':(V → Λ → W) → E}
/-- 反证传递p条件 -/
lemma prodIndep {p:Prop} (h:(adjTop p:E) ≠ 0):p := by by_contra hp; simp [hp] at h
/-- 要求张量度量中核对y的等式 -/
def smCompletion {k:ℕ} (en:P → Bool → V) (n:P → ℕ) (y:V → P × Fin k → W):Prop :=
  ∀ p (j:Fin k), j < n p → y (en p false) (p, j) = y (en p true) (p, j)
end
end hPow7
end

/- Q.M46942 -/
section
namespace hPow7
open Finset MulSec
open Classical
noncomputable section
/-- RealDep含s及A -/
structure RealDep (W:Type) (z:ℕ) where
  s:ℕ
  A:ℕ
  S:ℕ
  enc:Fin z ↪ W
  hs:1 ≤ s
variable {E W O:Type} [Field E] [Fintype W] [Inhabited W] [Inhabited O]
  {Λ Λ' ι α β X X' R R' N:Type} {z:ℕ} [hz:Fact (2 ≤ z)] {c c':ℕ} {Γ:RealDep W z}
/-- 取logLeRk2为2^c*(Γ.S+z^c) -/
def RealDep.logLeRk2 (Γ:RealDep W z) (c:ℕ) := 2^c*(Γ.S+z^c)
/-- 以2^c*Γ.s为首项构造up -/
def RealDep.up (Γ:RealDep W z) (c:ℕ):RealDep W z :=
  ⟨2^c*Γ.s, Γ.A+c, Γ.logLeRk2 c, Γ.enc, Nat.mul_pos (by positivity) Γ.hs⟩
/-- 张量度量中有2^c≤2^c' -/
lemma sub7 (h:c ≤ c'):2^c ≤ 2^c' := Nat.pow_le_pow_right two_pos h
omit [Fintype W] [Inhabited W] in
/-- 比较logLeRk2在c和c'处 -/
lemma rangePolyLe (h:c ≤ c'):Γ.logLeRk2 c ≤ Γ.logLeRk2 c' := Nat.mul_le_mul (sub7 h) (by have := powBd46 (z := z) h; omega)
omit [Fintype W] [Inhabited W] hz in
/-- 整数运算得z^c≤Γ.logLeRk2 c -/
lemma powBd65:z^c ≤ Γ.logLeRk2 c := le_trans (by omega) (Nat.le_mul_of_pos_left _ (by positivity))
omit [Fintype W] [Inhabited W] in
/-- 用Γ.logLeRk2控制乘n的积 -/
lemma mulLeAdd9 (n):n*Γ.logLeRk2 c ≤ Γ.logLeRk2 (n+c) := by
  unfold RealDep.logLeRk2; rw [pow_add 2, mul_assoc]
  have := powBd46 (z := z) (c.le_add_left n)
  gcongr; exact Nat.lt_two_pow_self.le
omit [Fintype W] [Inhabited W] in
/-- 推出a+b≤Γ.logLeRk2 (2+(c+c')) -/
lemma addBd14 {a b} (h:a ≤ Γ.logLeRk2 c) (h':b ≤ Γ.logLeRk2 c'):a+b ≤ Γ.logLeRk2 (2+(c+c')) := by
  have := rangePolyLe (Γ := Γ) (c.le_add_right c'); have := rangePolyLe (Γ := Γ) (c'.le_add_left c)
  have := mulLeAdd9 (Γ := Γ) (c := c+c') 2; omega
variable {T T':X → (R → O → W) → (Λ → W) → E}
variable {ν:X → (R → O → W) → N}
/-- 赋予z非零性 -/
instance:NeZero z := ⟨by have := hz.out; omega⟩
variable {carrier31:Type} [Fintype X] [Fintype X'] [Fintype R] [Fintype R'] [Fintype Λ] [Fintype Λ']
variable {val:(carrier31 → O → W) → E} {SmBind:(carrier31 ⊕ R → O → W) → (X → Λ → W) → E}
end
end hPow7
end

/- Q.M38184 -/
section
namespace MulSec
open Finset
variable {K V X Y Z D:Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype Z] [Fintype D] [Inhabited V] {φ:TensObj K V → ℝ} {u v w:V}
/-- 核对(2^k:ℕ):ℝ与幂相等 -/
lemma pow144 (k:ℕ):((2^k:ℕ):ℝ) = 2^(k:ℝ) := by simp
end MulSec
end

/- Q.M05996 -/
section
namespace hPow7
open Finset MulSec
open Classical
noncomputable section
variable {D D' X X' valSr14 R Λ:Type} [Fintype D] [Fintype D'] [Fintype X] [Fintype X']
  [Fintype valSr14] [Fintype R] [Fintype Λ] {c c' nR valSr125 K K':ℕ} {Ψ toAffinePoint_50:ℝ}
variable {en:D → Bool → valSr14 → X}
/-- 以乘积类型定义Bd -/
abbrev Bd (z:ℕ) (Λ:Type) := ℕ × (Bool × Bool) × (Bool → Fin z → Λ)
/-- 按条件分段定义valA2 -/
def Bd.valA2 {z} (b:Bd z Λ):ℕ := if b.2.1.1 = b.2.1.2 then 0 else b.1
/-- 取valLtOne3为cond b (π k) id -/
def valLtOne3 (π:D → Equiv.Perm X) (k:D) (b:Bool):X → X := cond b (π k) id
omit [Fintype D] [Fintype X] in
/-- 推出(valLtOne3 π k b).Injective -/
lemma inj17 (π:D → Equiv.Perm X) (k b):(valLtOne3 π k b).Injective := by
  cases b; exacts [Function.injective_id, (π k).injective]
/-- 要求v k o=0 -/
def Lift {F:Type} [AddCommGroup F] (π:D → Equiv.Perm X) (π':D → Equiv.Perm X') (ε:X' × F ≃ X)
    (v:D → X' → F):Prop :=
  (∀ k o f, π k (ε (o, f)) = ε (π' k o, f+v k o)) ∧ ∀ k o, π' k o = o → v k o = 0
/-- 选取χ满足非等条件 -/
lemma inlStrictBd2 {C:Type} [Fintype C] (hC:2*Fintype.card D < Fintype.card C)
    (π:D → Equiv.Perm X): ∃ χ:X → C,
    ∀ k o, π k o ≠ o → χ (π k o) ≠ χ o := by
  have: ∀ s:Finset X, ∃ χ:X → C,
      ∀ k, ∀ o ∈ s, π k o ∈ s → π k o ≠ o → χ (π k o) ≠ χ o := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => (Fintype.card_pos_iff.1 (by omega)).some, by simp⟩
    | insert a s ha ih =>
      obtain ⟨χ, h⟩ := ih
      obtain ⟨u, hu⟩: ∃ u, ∀ k:D ⊕ D, χ (k.elim (π · a) fun k => (π k).symm a) ≠ u := by
        by_contra hh; push Not at hh
        have := Fintype.card_le_of_surjective _ hh
        simp at this; omega
      refine ⟨Function.update χ a u, fun k o h1 h2 h3 => ?_⟩
      have := hu (.inl k); have := hu (.inr k); have := (π k).symm_apply_apply o
      have := h k o
      simp only [Function.update_apply, Sum.elim_inl, Sum.elim_inr, mem_insert] at *
      grind
  exact (this univ).imp fun χ h k o => h k o (mem_univ _) (mem_univ _)
/-- 用Fintype.card控制基数 -/
lemma card50 {C L:Type} [Fintype C] [Fintype L] {i j:C} (h:i ≠ j) (p:(C → L) → Prop)
    (hp: ∀ f g, p f → p g → f i = g i ∧ f j = g j) :
    #{f | p f}*Fintype.card L^2 ≤ Fintype.card (C → L) := by
  have := Fintype.card_le_of_injective (fun s:{f // p f} × L × L =>
    Function.update (Function.update s.1.1 i s.2.1) j s.2.2) (by
      rintro ⟨⟨f, hf⟩, a, b⟩ ⟨⟨g, hg⟩, a', b'⟩ H
      have := hp f g hf hg
      have h1 := congrFun H i; have h2 := congrFun H j
      simp [h] at h1 h2 ⊢
      refine ⟨funext fun k => ?_, h1, h2⟩
      have := congrFun H k
      simp only [Function.update_apply] at this; grind)
  simpa [Fintype.card_subtype, sq] using this
/-- 用基数控制幂 -/
lemma sumBd43 {ι:Type} [Fintype ι] (p:ι → Prop) (f:ι → ℝ) :
    (∑ i, if p i then f i else 0)^2 ≤ #{i | p i} * ∑ i, if p i then f i^2 else 0 := by
  simp only [← sum_filter]; exact sq_sum_le_card_mul_sum_sq
/-- 多项式估算得a*K+1≤b*(K+1) -/
lemma addBd81 {a b K:ℕ} (h:a < b):a*K+1 ≤ b*(K+1) := by nlinarith
end
end hPow7
end

/- Q.M04138 -/
section
namespace hPow7
open Finset MulSec
open Classical
noncomputable section
variable {D IsSymmSubCondition X:Type} [Fintype D] [Fintype IsSymmSubCondition]
/-- 按两类分支定义FrameH -/
abbrev FrameH (D IsSymmSubCondition:Type) := (Bool × D × D) ⊕ IsSymmSubCondition
/-- 以乘积类型定义FamSym -/
abbrev FamSym (D IsSymmSubCondition:Type) := D × D × D × IsSymmSubCondition
/-- 排除左接右的指标组合 -/
abbrev isLeftIsRight (D IsSymmSubCondition:Type) := {k:D × FrameH D IsSymmSubCondition × FrameH D IsSymmSubCondition // ¬ (k.2.1.isLeft ∧ k.2.2.isRight)}
/-- 由g.2.1构造toAffPt6 -/
def toAffPt6 (g:FamSym D IsSymmSubCondition):D × FrameH D IsSymmSubCondition × FrameH D IsSymmSubCondition := (g.2.1, .inl (false, g.1, g.2.2.1), .inr g.2.2.2)
/-- 由g.1构造exp5 -/
def exp5 (g:FamSym D IsSymmSubCondition):D × FrameH D IsSymmSubCondition × FrameH D IsSymmSubCondition := (g.1, .inl (true, g.2.1, g.2.2.1), .inr g.2.2.2)
omit [Fintype D] [Fintype IsSymmSubCondition] in
/-- 由toAffPt6推得elimSubty -/
lemma elimSubty:(Sum.elim Subtype.val (Sum.elim toAffPt6 exp5) :
    isLeftIsRight D IsSymmSubCondition ⊕ FamSym D IsSymmSubCondition ⊕ FamSym D IsSymmSubCondition → D × FrameH D IsSymmSubCondition × FrameH D IsSymmSubCondition).Bijective := by
  constructor
  · rintro (⟨a, ha⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩) (⟨a', ha'⟩ | ⟨a', b', c', d'⟩ | ⟨a', b', c', d'⟩) h <;>
      simp [toAffPt6, exp5] at h ⊢ <;> grind
  · rintro ⟨k, ⟨_ | _, t, u⟩ | a, b | b⟩
    exacts [⟨.inl ⟨_, by simp⟩, rfl⟩, ⟨.inr (.inl (t, k, u, b)), rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩,
      ⟨.inr (.inr (k, t, u, b)), rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩]
/-- 逐分支定义equivPerm -/
def equivPerm:Bool → FrameH D IsSymmSubCondition → FrameH D IsSymmSubCondition
  | true, .inl (s, t, u) => .inl (s, u, t)
  | _, l => l
omit [Fintype D] [Fintype IsSymmSubCondition] in
/-- 推出equivPerm b (equivPerm b l)=l -/
@[simp] lemma renameEqF (b) (l:FrameH D IsSymmSubCondition):equivPerm b (equivPerm b l) = l := by cases b <;> rcases l with ⟨s, t, u⟩ | _ <;> rfl
omit [Fintype D] [Fintype IsSymmSubCondition] in
/-- 将equivPerm值化为.inr l -/
@[simp] lemma equivPerm26 (b) (l:IsSymmSubCondition):equivPerm (D := D) b (.inr l) = .inr l := by cases b <;> rfl
/-- 对两个坐标分别置换 -/
def equivInvolutive (b b':Bool) (k:isLeftIsRight D IsSymmSubCondition):isLeftIsRight D IsSymmSubCondition := ⟨(k.1.1, equivPerm b k.1.2.1, equivPerm b' k.1.2.2), by
  rcases k with ⟨⟨k, ⟨s, t, u⟩ | a, ⟨s', t', u'⟩ | a'⟩, h⟩ <;> cases b <;> cases b' <;> exact h⟩
omit [Fintype D] [Fintype IsSymmSubCondition] in
/-- 化简证函数为对合 -/
lemma involutiveGt (b:Bool) (b':D → Bool):Function.Involutive fun k:isLeftIsRight D IsSymmSubCondition => equivInvolutive b (b' k.1.1) k :=
  fun k => by simp [equivInvolutive]
/-- 按左右分支定义degEqVal -/
def degEqVal (π:D → Equiv.Perm X):FrameH D IsSymmSubCondition → Equiv.Perm X := Sum.elim (fun l => π l.2.1) fun _ => 1
/-- 用向量定义exCastSubmat -/
def exCastSubmat (g:FamSym D IsSymmSubCondition):Fin 4 → FrameH D IsSymmSubCondition := ![(toAffPt6 g).2.1, (exp5 g).2.1, .inr g.2.2.2, .inr g.2.2.2]
/-- 用向量定义mvP8 -/
def mvP8 (π:D → Equiv.Perm X) (g:FamSym D IsSymmSubCondition):Fin 4 → Equiv.Perm X := ![1, 1, π g.2.1, π g.1]
/-- 按直和的左右分支取值 -/
def sumLeIsNonarchimedean (π:D → Equiv.Perm X):isLeftIsRight D IsSymmSubCondition ⊕ FamSym D IsSymmSubCondition → Bool → Equiv.Perm X :=
  Sum.elim (fun k b => cond b (degEqVal π k.1.2.2*π k.1.1) (degEqVal π k.1.2.1)) fun g b => π (cond b g.2.1 g.1)
end
end hPow7
end

/- Q.M01956 -/
section
namespace hPow7
open Finset MulSec
open Classical
noncomputable section
/-- 按条件分段定义minMax3 -/
def minMax3 {α:Type} [LinearOrder α] {u:ℕ} (l:zMod u × Fin u) (it:zMod u → α) (p:zMod u):α :=
  if p l.2 = 0 then min (it p) (it (p+l.1)) else max (it p) (it (p+l.1))
/-- 逐分支定义ValLex -/
def ValLex {α β:Type} [LinearOrder α] {u:ℕ} (key:α → β) :
    List (zMod u × Fin u) → (zMod u → α) → Prop
  | [], _ => True
  | l :: leCiSupBddAboveRangeLe, it => (∀ p, key (it p) = key (it (p+l.1)) → it p = it (p+l.1)) ∧
      ValLex key leCiSupBddAboveRangeLe (minMax3 l it)
/-- 要求存在ly满足等价条件 -/
def LinKey:Prop := ∀ u, ∃ ly:List (zMod u × Fin u), ly.length ≤ (u+1)^2 ∧
  ∀ (α β:Type) [LinearOrder α] [LinearOrder β] (key:α → β), Monotone key →
    ∀ it:zMod u → α, ValLex key ly it ↔ ∀ p q, key (it p) = key (it q) → it p = it q
end
end hPow7
end

/- Q.M10576 -/
section
namespace hPow7
open Finset MulSec
open Classical
noncomputable section
/-- 用trans定义equivPerm3 -/
def equivPerm3 {X X' H:Type} (ε:X' × H ≃ X) (pm:H → Equiv.Perm X') (fl:Equiv.Perm H):Equiv.Perm X :=
  (ε.symm.trans ((Equiv.prodCongrLeft pm).trans ((Equiv.refl _).prodCongr fl))).trans ε
/-- 化简求equivPerm3的值 -/
@[simp] lemma equivPermE3 {X X' H:Type} (ε:X' × H ≃ X) (pm fl o u) :
    equivPerm3 ε pm fl (ε (o, u)) = ε (pm u o, fl u) := by simp [equivPerm3]
/-- 取值为cond b (port p.1) p.2 -/
def condPort {D H:Type} (port:D × Bool ↪ H) (p:(D × Bool) × H) (b:Bool):H := cond b (port p.1) p.2
end
end hPow7
end

/- Q.M67946 -/
section
namespace MulSec
open Finset
variable {K V X Y ι:Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype ι] [Inhabited V] {φ:TensObj K V → ℝ} {u v w:V}
/-- 化简证adjTop p:K为零 -/
lemma valEqZero9 {p:Prop} (h: ¬ p):(adjTop p:K) = 0 := by simp [h]
variable [DecidableEq ι]
end MulSec
end

/- Q.M49307 -/
section
namespace MulSec
open Finset
variable {K V W X Y:Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype W]
  [DecidableEq W] [Inhabited W] [Fintype X] [Fintype Y] {φ:TensObj K V → ℝ}
/-- 将z (f v)代入T -/
def up (f:V → W) (T:(V → X) → K) (z:W → X):K := T fun v => z (f v)
/-- 选取φ满足smSMon -/
lemma smSMon.ext' (h:smSMon φ) (f:V → W) (σ:W → V) (hσ: ∀ v, σ (f v) = v) (B:TensObj K W → ℝ)
    (B1A:B 1 = 1) (matA20: ∀ S T, B (S*T) = B S*B T)
    (BbA: ∀ (T:TensObj K V) S, MesEquiv (up f T.f) S.f → φ T ≤ B S) :
    ∃ φ':TensObj K W → ℝ, smSMon φ' ∧ (∀ S, 0 < B S → φ' S ≤ B S) ∧
      ∀ T:TensObj K V, φ T ≤ φ' (mat26 (up f T.f)) := by
  let E:TensObj K W → Set ℝ := fun U =>
    {r | ∃ (T:TensObj K V) (S:TensObj K W), 0 < B S ∧ MesEquiv (up f T.f) (kronMapEqTr U.f S.f) ∧ r = φ T/B S}
  have hi: ∀ U (T:TensObj K V) S, 0 < B S → MesEquiv (up f T.f) (kronMapEqTr U.f S.f) → φ T ≤ sSup (E U)*B S :=
    fun U T S hS R => by
      rw [← div_le_iff₀ hS]
      refine le_csSup ⟨B U, ?_⟩ ⟨T, S, hS, R, rfl⟩
      rintro _ ⟨T, S, hS, R, rfl⟩
      rw [div_le_iff₀ hS, ← matA20]; exact BbA T (U*S) R
  have z0: ∀ U:TensObj K W, MesEquiv (up f (0:(V → Empty) → K)) (kronMapEqTr U.f (1:TensObj K W).f) := fun U =>
    ⟨0, fun x => (x default).elim⟩
  have lo: ∀ U b, (∀ (T:TensObj K V) S, 0 < B S → MesEquiv (up f T.f) (kronMapEqTr U.f S.f) → φ T ≤ b*B S) →
      sSup (E U) ≤ b := fun U b H => csSup_le ⟨_, mat26 _, 1, by simp [B1A], z0 U, rfl⟩ (by
    rintro _ ⟨T, S, hS, R, rfl⟩; rw [div_le_iff₀ hS]; exact H T S hS R)
  have nn: ∀ U, 0 ≤ sSup (E U) := fun U => by
    simpa [B1A, h.zero] using hi U (mat26 _) 1 (by simp [B1A]) (z0 U)
  have hψ:ProjVarsCond2 fun U => sSup (E U) := ⟨fun S T H => lo _ _ fun T' S' hS R =>
      hi T T' S' hS (R.trans (H.mul (MesEquiv.reflA _))),
    fun X _ F G => lo _ _ fun T S hS ⟨A, hA⟩ => by
      rcases isEmpty_or_nonempty T.X with e | ⟨⟨x0⟩⟩
      · have:T = mat26 (0:(V → T.X) → K) := congrArg mat26 (Subsingleton.elim T.f 0)
        rw [this, h.zero]; exact mul_nonneg (add_nonneg (nn _) (nn _)) hS.le
      let c:((W → X) → K) → (V → T.X) → K := fun F x => ∑ y:W → X × S.X,
        (∏ v, A v (if f (σ v) = v then x (σ v) else x0) (y v))*kronMapEqTr F S.f y
      have hc: ∀ F, MesEquiv (up f (c F)) (kronMapEqTr F S.f) := fun F =>
        ⟨fun v s => A v (if f (σ v) = v then s else x0), fun x => sum_congr rfl fun y _ => by
          congr 1; refine prod_congr rfl fun v _ => ?_
          by_cases q:f (σ v) = v <;> simp [q]⟩
      have:T = mat26 (c F+c G) := congrArg mat26 (funext fun x => by
        have := hA fun v => if f (σ v) = v then x (σ v) else x0
        simp only [up, hσ, ite_true] at this
        rw [this]; simp [c, kronMapEqTr, add_mul, mul_add, sum_add_distrib])
      have a := h.add _ (c F) (c G)
      rw [← this] at a
      linarith [hi (mat26 F) (mat26 (c F)) S hS (hc F), hi (mat26 G) (mat26 (c G)) S hS (hc G)],
    fun X _ => le_antisymm (lo _ _ fun T S hS ⟨A, hA⟩ => by
      have:T = mat26 (0:(V → T.X) → K) := congrArg mat26 (funext fun x => by
        simpa [up, hσ, kronMapEqTr] using hA fun v => x (σ v))
      rw [this, h.zero, zero_mul]) (nn _)⟩
  obtain ⟨φ', h', H⟩ := hψ.eval2 (le_antisymm (lo _ _ fun T S hS R => by
      simpa [matA20, B1A] using BbA T (1*S) R) (by
      simpa [B1A, h.one] using hi 1 1 1 (by simp [B1A])
        (MesEquiv.sub' (fun _ _ => ((), ())) fun _ => (mul_one _).symm)))
    ({r | ∃ S, 0 < B S ∧ r = (1, S, B S, 1)} ∪ {r | ∃ T, r = (φ T, 1, 1, mat26 (up f T.f))}) (by
      rintro _ (⟨S, hS, rfl⟩ | ⟨T, rfl⟩) U
      · rw [one_mul]
        refine lo _ _ fun T S' hS' R => (hi (1*U) T (S*S') (by rw [matA20]; positivity) (R.trans
          (MesEquiv.sub' (S := kronMapEqTr (kronMapEqTr S.f U.f) S'.f) (T := kronMapEqTr (kronMapEqTr (1:TensObj K W).f U.f) (kronMapEqTr S.f S'.f))
          (fun _ s => (((), s.1.2), s.1.1, s.2)) fun x => by
            show _*_*_ = 1*_*(_*_); ring))).trans (le_of_eq ?_)
        rw [matA20]; ring
      · rw [one_mul]
        rcases (h.valNonneg3 T).eq_or_lt with h0 | h0
        · simpa [← h0] using nn _
        simp only
        rw [← le_div_iff₀' h0]
        refine lo _ _ fun T' S hS R => ?_
        rw [div_mul_eq_mul_div, le_div_iff₀' h0, ← h.mul]
        exact hi (mat26 (up f T.f)*U) (T*T') S hS (((MesEquiv.reflA (up f T.f)).mul R).trans
          (MesEquiv.sub' (S := kronMapEqTr (up f T.f) (kronMapEqTr (kronMapEqTr (1:TensObj K W).f U.f) S.f))
          (T := kronMapEqTr (kronMapEqTr (up f T.f) U.f) S.f) (fun _ s => ((s.1, s.2.1.2), s.2.2)) fun x => by
            show _*(1*_*_) = _*_*_; ring)))
  exact ⟨φ', h', fun S hS => by simpa [h'.one] using H _ (Or.inl ⟨S, hS, rfl⟩),
    fun T => by simpa [h'.one] using H _ (Or.inr ⟨T, rfl⟩)⟩
/-- 将z (σ w) w代入T -/
def push (σ:W → V) (T:(W → X) → K) (z:V → W → X):K := T fun w => z (σ w) w
omit [Fintype X] in
/-- 构造MesEquiv所需映射 -/
lemma MesEquiv.push (σ:W → V) {S:(W → X) → K} {T:(W → Y) → K} (h:MesEquiv S T) :
    MesEquiv (push σ S) (push σ T) := by
  obtain ⟨A, hA⟩ := h
  rcases isEmpty_or_nonempty Y with e | ⟨⟨y0A⟩⟩
  · exact ⟨0, fun x => by simp [MulSec.push, hA]⟩
  refine ⟨fun v s t => ∏ w, if σ w = v then A w (s w) (t w) else adjTop (t w = y0A), fun x => ?_⟩
  simp only [MulSec.push, hA]
  refine Fintype.sum_of_injective (fun η v w => if σ w = v then η w else y0A)
    (fun a b e => funext fun w => by simpa using congrFun (congrFun e (σ w)) w) _ _
    (fun y hy => by_contra fun hc => hy ⟨fun w => y (σ w) w, funext fun v => funext fun w => ?_⟩)
    fun η => ?_
  · have := prod_ne_zero_iff.1 (prod_ne_zero_iff.1 (left_ne_zero_of_mul hc) v (mem_univ _)) w
      (mem_univ _)
    by_cases q:σ w = v
    · simp [q]
    · simp only [q, ite_false] at this ⊢
      exact (by_contra fun e => this (valEqZero9 e):y v w = y0A).symm
  · rw [prod_comm]
    simp only [ite_true]
    congr 1
    refine prod_congr rfl fun w _ => ?_
    rw [Fintype.prod_eq_single (σ w) fun v hvAux => by simp [hvAux.symm]]; simp
/-- 选取φ满足smSMon -/
theorem smSMon.normLeFn (h:smSMon φ) (f:V → W) {n:ℕ} (hn:0 < n) (σ:ℕ → W → V)
    (hσ: ∀ ω v, σ ω (f v) = v): ∃ φ':TensObj K W → ℝ, smSMon φ' ∧
      (∀ T:TensObj K V, φ T ≤ φ' (mat26 fun z:W → T.X => T.f fun v => z (f v))) ∧
      (∀ u v, d φ' (f u) (f v) = d φ u v) ∧
      ∀ a b, n*d φ' a b ≤ ∑ ω ∈ range n, d φ (σ ω a) (σ ω b) := by
  have n0:(0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨φ', h', H1, H2⟩ := h.ext' f (σ 0) (hσ 0)
    (fun S => (∏ ω ∈ range n, φ (mat26 (push (σ ω) S.f)))^(n:ℝ)⁻¹)
    (by rw [prod_eq_one (f := fun ω => φ (mat26 (push (σ ω) (1:TensObj K W).f))) fun ω _ =>
          le_antisymm (h.logLeRk4 default fun _ => 1)
          (h.logBd2 _ (fun _ _ => ()) one_ne_zero), Real.one_rpow])
    (fun S T => by
      rw [← Real.mul_rpow (prod_nonneg fun _ _ => h.valNonneg3 _) (prod_nonneg fun _ _ => h.valNonneg3 _),
        ← prod_mul_distrib]
      congr 1
      refine prod_congr rfl fun ω _ => ?_
      rw [← h.mul']
      exact le_antisymm (h.midFldGt (S := push _ (kronMapEqTr S.f T.f))
        (fun _ s => (fun w => (s w).1, fun w => (s w).2)) fun _ => rfl)
        (h.midFldGt (T := push _ (kronMapEqTr S.f T.f)) (fun _ s w => (s.1 w, s.2 w)) fun _ => rfl))
    fun T S R => by
      rw [Real.le_rpow_inv_iff_of_pos (h.valNonneg3 _) (prod_nonneg fun _ _ => h.valNonneg3 _) n0,
        Real.rpow_natCast]
      refine le_trans (by simp) (prod_le_prod₀ (f := fun _ => φ T) (fun _ _ => h.valNonneg3 _)
        fun ω _ => le_trans ?_ (h.rkBd (R.push (σ ω))))
      exact h.midFldGt (S := T.f) (fun _ s _ => s) fun x => by simp [push, up, hσ]
  have key: ∀ a b, n*d φ' a b ≤ ∑ ω ∈ range n, d φ (σ ω a) (σ ω b) := fun a b => by
    have := H1 (mat26 (aevalId K Bool a b b)) (Real.rpow_pos_of_pos (prod_pos fun ω _ => one_pos.trans_le
      (h.logBd2 _ (fun _ _ => true) (by simp [push, aevalId]))) _)
    rw [Real.le_rpow_inv_iff_of_pos (h'.valNonneg3 _) (prod_nonneg fun _ _ => h.valNonneg3 _) n0,
      h'.matEqPow5, ← Real.rpow_mul two_pos.le, mul_comm] at this
    refine indAllA (this.trans ?_)
    rw [Real.rpow_sum_of_pos two_pos]
    refine prod_le_prod₀ (fun _ _ => h.valNonneg3 _) fun ω _ => ?_
    have := h.uNeRk (X := Bool) (r := 1) (by simp) (σ ω a) (σ ω b)
      (fun (s:W → Bool) i => adjTop (s a = i)) fun s i => adjTop (i = s b)
    simp only [sumEqP, one_mul] at this
    exact le_trans (h.midFldGt (fun _ s => s) fun x => by simp [push, aevalId]) this
  refine ⟨φ', h', H2, fun u v => le_antisymm (le_of_mul_le_mul_left ((key ..).trans ?_) n0)
    (indAllA ?_), key⟩
  · simp [hσ]
  · rw [d, d, ← h.matEqPow5, ← h'.matEqPow5]; exact H2 (mat26 (aevalId K Bool u v v))
/-- 逐项，把有限和化为和 -/
lemma smSMon.rangeEqAdd4 (h:smSMon φ) {k k' n:ℕ} (h1:k ≤ k') (h2:k' ≤ n) (a b x:V) :
    ∑ ω ∈ range n, d φ (if ω < k then a else x) (if ω < k' then b else x) =
      k*d φ a b+(k'-k)*d φ x b := by
  have c: ∀ k ≤ n, ∑ ω ∈ range n, (if ω < k then (1:ℝ) else 0) = k := fun k hk => by
    rw [sum_boole, show (range n).filter (· < k) = range k by ext; simp; omega, card_range]
  rw [← c k (h1.trans h2), ← c k' h2, ← sum_sub_distrib, sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  split_ifs <;> simp [h.valEqZero35]; omega
end MulSec
end

/- Q.M09019 -/
section
namespace MulSec
open Finset
variable {K V X Y:Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype X] [Fintype Y]
  {φ:TensObj K V → ℝ}
/-- 用2^(a+b)控制φ -/
lemma smSMon.matLePow10 (h:smSMon φ) (F G:(V → X) → K) {a b:ℝ} (ha:φ (mat26 F) ≤ 2^a)
    (hb:φ (mat26 G) ≤ 2^b):φ (mat26 fun x => F x*G x) ≤ 2^(a+b) := by
  refine (h.midFldGt (T := kronMapEqTr F G) (fun _ s => (s, s)) fun _ => rfl).trans ?_
  rw [h.mul', Real.rpow_add two_pos]; exact mul_le_mul ha hb (h.valNonneg3 _) (by positivity)
/-- 用2^(r*d φ u v)控制φ -/
lemma smSMon.logLePow11 (h:smSMon φ) {r:ℝ} (hr:(Fintype.card Y:ℝ) ≤ 2^r) (u v:V) (f g:X → Y) :
    φ (mat26 fun x => adjTop (f (x u) = g (x v))) ≤ 2^(r*d φ u v) := by
  simpa only [sumEqP] using h.uNeRk hr u v (fun s i => adjTop (f s = i)) fun s i => adjTop (i = g s)
open Classical in
omit [DecidableEq V] [Inhabited V] in
/-- 由mem_filter推得rkBd7 -/
lemma rkBd7 (L:(V → V → ℝ) →ₗ[ℝ] ℝ)
    (hL: ∀ S:V → Prop, 0 ≤ L fun u v => if S u ↔ S v then 0 else 1) (n:ℕ) :
    ∀ g:V → V → ℝ, #{p:V × V | g p.1 p.2 ≠ 0} = n → (∀ u v, 0 ≤ g u v) → (∀ u v, g u v = g v u) →
    (∀ u v w, min (g u v) (g v w) ≤ g u w) → 0 ≤ L fun u v => g u u+g v v-2*g u v := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g hn g0A valLtIsAlg gt
  rcases ({p:V × V | g p.1 p.2 ≠ 0}:Finset _).eq_empty_or_nonempty with e | e
  · have: ∀ u v, g u v = 0 := fun u v => by simpa using filter_eq_empty_iff.1 e (mem_univ (u, v))
    simp only [this, mul_zero, add_zero, sub_zero]; exact (map_zero L).ge
  obtain ⟨⟨a, b⟩, h1, h2⟩ := exists_min_image _ (fun p:V × V => g p.1 p.2) e
  simp only [mem_filter, mem_univ, true_and, Prod.forall] at h1 h2
  have valueNeZero_6:0 < g a b := (g0A ..).lt_of_ne' h1
  have tr: ∀ {u v w}, 0 < g u v → 0 < g v w → 0 < g u w := fun p q => (lt_min p q).trans_le (gt ..)
  have ge: ∀ {u v}, 0 < g a u → 0 < g a v → g a b ≤ g u v := fun p q =>
    h2 _ _ (tr (valLtIsAlg .. ▸ p) q).ne'
  have := ih _ ?_ (fun u v => g u v-if 0 < g a u ∧ 0 < g a v then g a b else 0) rfl
    (fun u v => by split_ifs with q; exacts [sub_nonneg.2 (ge q.1 q.2), by simp [g0A]])
    (fun u v => by simp only [valLtIsAlg u v, and_comm]) fun u v w => by
      have := gt u v w; have := g0A u v; have := g0A v w; have := g0A u w
      have := @tr a u v; have := @ge u w
      by_cases 0 < g a u <;> by_cases 0 < g a v <;> by_cases 0 < g a w <;> simp [*] <;> grind
  · refine (add_nonneg this (mul_nonneg valueNeZero_6.le (hL fun u => 0 < g a u))).trans_eq ?_
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    congr 1; ext u v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; grind
  · rw [← hn]
    refine card_lt_card ⟨fun p => ?_, fun q => ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      refine fun q e => q ?_
      rw [e, ite_eq_right fun q => (valueNeZero_6.trans_le (ge q.1 q.2)).ne' e, sub_zero]
    · simpa [valueNeZero_6, tr valueNeZero_6 (valLtIsAlg .. ▸ valueNeZero_6)] using q (x := (a, b)) (by simpa using h1)
/-- 用下确界定义ν' -/
noncomputable def ν' (T:(V → Y) → K) (U:TensObj K V):ℝ :=
  (sInf {J | AddCommMonH (fun S => MesEquiv S T) J U.f}:ℕ)
/-- 选取J满足AddCommMonH -/
lemma exSInfMem {T:(V → Y) → K} {t} (ht:T t ≠ 0) (U:TensObj K V) :
    ∃ J, ν' T U = (J:ℕ) ∧ AddCommMonH (fun S => MesEquiv S T) J U.f := by
  classical
  refine ⟨_, rfl, Nat.sInf_mem (s := {J | AddCommMonH (fun S => MesEquiv S T) J U.f})
    ⟨_, AddCommMonH.srMap (P := fun S => MesEquiv S T) (fun y x => if x = y then U.f y else 0) (fun y => ?_) rfl
      (by ext x; simp)⟩⟩
  convert defaultDistribGt U.f y T t ht
omit [Inhabited V] in
/-- 张量度量中有ν' T U≤J -/
lemma jBd3 {T:(V → Y) → K} {J} {U:TensObj K V} (h:AddCommMonH (fun S => MesEquiv S T) J U.f) :
    ν' T U ≤ J := Nat.cast_le.2 (Nat.sInf_le h)
/-- 逐点得ProjVarsCond2 (ν' T) -/
lemma monoJBd {T:(V → Y) → K} {t} (ht:T t ≠ 0):ProjVarsCond2 (ν' T) where
  mono S U := by
    rintro ⟨A, hA⟩
    obtain ⟨J, e, t, h, hT⟩ := exSInfMem ht U
    rw [e]
    refine jBd3 ⟨fun i x => ∑ y, (∏ v, A v (x v) (y v))*t i y,
      fun i => MesEquiv.trans ⟨A, fun _ => rfl⟩ (h i), funext fun x => ?_⟩
    simp only [hA, hT, Finset.sum_apply, mul_sum]; exact sum_comm
  add X _ F G := by
    obtain ⟨J, e, h⟩ := exSInfMem ht (mat26 F); obtain ⟨J', e', h'⟩ := exSInfMem ht (mat26 G)
    rw [e, e', ← Nat.cast_add]; exact jBd3 (h.add h')
  zero X _ := le_antisymm (by simpa using jBd3 (J := 0) ⟨default, fun i => i.elim0, by simp⟩)
    (Nat.cast_nonneg _)
/-- 选取m控制0 -/
theorem evalE3 (S:(V → X) → K) (T:(V → Y) → K) {t} (ht:T t ≠ 0)
    (H: ∀ φ, smSMon φ → φ (mat26 S) ≤ φ (mat26 T)) :
    ∃ m J, 0 < m ∧ J ≤ 2^m ∧ AddCommMonH (fun R => MesEquiv R (rkEqSm m T)) J (rkEqSm m S) := by
  by_contra h
  have ne: ∀ m, rkEqSm m T (fun v _ => t v) ≠ 0 := fun m => by simp [rkEqSm, ht]
  let p:ℕ → TensObj K V → ℝ := fun m => ((2:ℝ)^m)⁻¹ • fun W => ν' (rkEqSm m T) (mat26 (rkEqSm m S)*W)
  have hp: ∀ m, p m ∈ {ψ | ProjVarsCond2 ψ} := fun m =>
    coneCard.smul _ (coneCard.tr _ (monoJBd (ne m)) _) _ (by positivity)
  have h1: ∀ m, 1 ≤ p (m+1) 1 := fun m => by
    obtain ⟨J, e, hW⟩ := exSInfMem (ne (m+1)) (mat26 (rkEqSm (m+1) S))
    simp only [p, Pi.smul_apply, smul_eq_mul]
    rw [coneCard.one _ (monoJBd (ne _)), e, le_inv_mul_iff₀ (by positivity), mul_one]
    exact le_of_not_ge fun hc => h ⟨m+1, J, by omega, by exact_mod_cast hc, hW⟩
  have step: ∀ m (W:TensObj K V), ν' (rkEqSm (m+1) T) (mat26 (rkEqSm (m+1) S)*(mat26 T*W)) ≤
      ν' (rkEqSm m T) (mat26 (rkEqSm m S)*(mat26 S*W)) := fun m W => by
    refine ((monoJBd (ne _)).midFldGt (S := kronMapEqTr _ (kronMapEqTr T W.f)) (T := kronMapEqTr T (kronMapEqTr (rkEqSm m S) (kronMapEqTr S W.f)))
      (fun _ s => (s.2.1, Fin.tail s.1, s.1 0, s.2.2)) fun x => by
        simp only [kronMapEqTr, rkEqSm, Fin.prod_univ_succ, Fin.tail]; ring).trans ?_
    obtain ⟨J, e, t, ht, hW⟩ := exSInfMem (ne m) (mat26 (rkEqSm m S)*(mat26 S*W))
    rw [e]
    refine jBd3 ⟨fun i => kronMapEqTr T (t i), fun i => ((MesEquiv.reflA _).mul (ht i)).trans (MesEquiv.sub'
      (fun _ z => Fin.cons z.1 z.2) fun x => by simp [rkEqSm, kronMapEqTr, Fin.prod_univ_succ]),
      funext fun x => ?_⟩
    have := congrFun hW fun v => (x v).2
    simp only [Finset.sum_apply, kronMapEqTr, ← mul_sum] at this ⊢
    rw [← this]; rfl
  obtain ⟨f, hf, f1, hR⟩ := coneCard.mvPIffHyperfilter {r | ∃ W, r = (2, mat26 T*W, 1, mat26 S*W)}
      (fun r => 2*p 0 r.2.1) fun ε hε => by
    obtain ⟨N, hN⟩ := exists_nat_gt (1/ε)
    have hB:(N:ℝ) ≤ (∑ m ∈ range (N+1), p m) 1 := by
      rw [sum_range_succ', Pi.add_apply, Finset.sum_apply]
      have := sum_le_sum fun m (_:m ∈ range N) => h1 m
      simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
      linarith [(hp 0).valNonneg3 1]
    refine ⟨_, coneCard.mprA p hp (N+1), lt_of_lt_of_le (lt_trans (by positivity) hN) hB, ?_⟩
    rintro _ ⟨W, rfl⟩
    have a1: ∀ m ∈ range N, 2*p (m+1) (mat26 T*W) ≤ p m (mat26 S*W) := fun m _ => by
      simp only [p, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, show (2:ℝ)*(2^(m+1))⁻¹ = (2^m)⁻¹ by rw [pow_succ]; field_simp]
      exact mul_le_mul_of_nonneg_left (step m W) (by positivity)
    have a2 := sum_le_sum a1
    have a3:1 ≤ ε*(∑ m ∈ range (N+1), p m) 1 := by
      rw [div_lt_iff₀ hε] at hN; nlinarith
    have a4A := mul_le_mul_of_nonneg_left a3 ((hp 0).valNonneg3 (mat26 T*W))
    generalize (∑ m ∈ range (N+1), p m) 1 = B at *
    simp only [Finset.sum_apply]
    rw [sum_range_succ', sum_range_succ, mul_add, mul_sum]
    linarith [(hp N).valNonneg3 (mat26 S*W)]
  obtain ⟨φ, hφ, G⟩ := ProjVarsCond2.eval2 hf f1 {(2, mat26 T, 1, mat26 S)} (by rintro _ rfl W; exact hR _ ⟨W, rfl⟩)
  have := G _ rfl
  simp only at this
  linarith [H φ hφ, hφ.logBd2 T t ht]
omit [Fintype X] in
/-- 反证证求和保持MesEquiv -/
lemma MesEquiv.name {τ:Type} [Fintype τ] {Z:τ → Type} [∀ t, Fintype (Z t)] {S:τ → (V → X) → K}
    {T:(V → Y) → K} (g:V → (Σ t, Z t) → Y) (h: ∀ t, MesEquiv (S t) fun y => T fun v => g v ⟨t, y v⟩)
    (H: ∀ z:V → Σ t, Z t, T (fun v => g v (z v)) ≠ 0 → ∀ v, (z v).1 = (z default).1) :
    MesEquiv (∑ t, S t) T := by
  choose A hA using h
  refine MesEquiv.trans ⟨fun v x z => A z.1 v x z.2, fun x => ?_⟩ (MesEquiv.sub' g fun _ => rfl)
  simp only [Finset.sum_apply, hA]
  rw [← Fintype.sum_sigma' fun t (y:V → Z t) => (∏ v, A t v (x v) (y v))*T fun v => g v ⟨t, y v⟩]
  refine Fintype.sum_of_injective (fun q v => ⟨q.1, q.2 v⟩) ?_ _ _
    (fun z hz => by_contra fun hc => hz ?_) fun _ => rfl
  · rintro ⟨t, y⟩ ⟨t', y'⟩ e
    obtain rfl:t = t' := congrArg Sigma.fst (congrFun e default)
    exact congrArg _ (funext fun v => by simpa using congrFun e v)
  · have := H z (right_ne_zero_of_mul hc)
    exact ⟨⟨_, fun v => cast (congrArg Z (this v)) (z v).2⟩,
      funext fun v => Sigma.ext (this v).symm (cast_heq ..)⟩
end MulSec
end

/- Q.M87013 -/
section
namespace MulSec.sm134
open hPow7
/-- 取值为List (zMod u×Fin u) -/
abbrev intMod (u:ℕ) := List (zMod u × Fin u)
/-- 取intBd为Fin.cons b p -/
def intBd {u} (b:ZMod 2) (p:zMod u):zMod (u+1) := Fin.cons b p
/-- 用映射定义lift -/
def lift {u} (L:intMod u):intMod (u+1) := L.map fun l => (intBd 0 l.1, l.2.succ)
/-- 逐分支定义toRHEqRank -/
def toRHEqRank: ∀ u, intMod u
  | 0 => []
  | u+1 => (intBd 1 0, 0) :: lift (toRHEqRank u)
/-- 逐分支定义smBd20 -/
def smBd20: ∀ u, intMod u
  | 0 => []
  | u+1 => lift (smBd20 u) ++ (intBd 1 1, 0) :: lift (toRHEqRank u)
/-- 逐分支定义intLift -/
def intLift: ∀ u, intMod u
  | 0 => []
  | u+1 => (intBd 1 1, 0) :: lift (intLift u)
/-- 逐分支定义val -/
def val: ∀ {u}, zMod u → ℕ
  | 0, _ => 0
  | u+1, p => (p 0).val*2^u+val (Fin.tail p)
variable {u:ℕ} {α β:Type} [LinearOrder α] [LinearOrder β] {key:α → β}
/-- 分情形，将和写作intBd值 -/
lemma intBd4 (a b) (p q:zMod u):intBd a p+intBd b q = intBd (a+b) (p+q) := by
  ext i; cases i using Fin.cases <;> rfl
/-- 分情形得P p -/
lemma zTail {P:zMod (u+1) → Prop} (h0: ∀ p, P (intBd 0 p)) (h1: ∀ p, P (intBd 1 p)) (p):P p := by
  have: ∀ a:ZMod 2, a = 0 ∨ a = 1 := by decide
  rw [← Fin.cons_self_tail p]
  rcases this (p 0) with e | e <;> rw [e]; exacts [h0 _, h1 _]
/-- 化简得val (intBd 0 p)=val p -/
lemma fMemTop2 (p:zMod u):val (intBd 0 p) = val p := by simp [val, intBd]
/-- 化简得val (intBd 1 p)=2^u+val p -/
lemma maximalEqOne (p:zMod u):val (intBd 1 p) = 2^u+val p := by simp [val, intBd, ZMod.val_one]
/-- 张量度量中1+1:ZMod 2为零 -/
lemma zEqZero17:(1+1:ZMod 2) = 0 := by decide
/-- 对u归纳得val (p+1)+val p+1=2^u -/
lemma valEqOne (p:zMod u):val (p+1)+val p+1 = 2^u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    have e:(1:zMod (u+1)) = intBd 1 1 := by ext i; cases i using Fin.cases <;> rfl
    induction p using zTail <;> simp only [e, intBd4, zEqZero17, zero_add, fMemTop2, maximalEqOne, pow_succ] <;>
      grind
/-- 对u归纳证val为零 -/
lemma valEqZero2:val (0:zMod u) = 0 := by
  induction u with
  | zero => rfl
  | succ u ih => simp only [val, Pi.zero_apply, ZMod.val_zero, zero_mul, zero_add]; exact ih
/-- 逐分支定义pair3 -/
noncomputable def pair3:intMod u → (zMod u → α) → zMod u → α
  | [], it => it
  | l :: L, it => pair3 L (minMax3 l it)
/-- 把pair3的加法改为迭代 -/
lemma pair9 (L L':intMod u) (it:zMod u → α):pair3 (L ++ L') it = pair3 L' (pair3 L it) := by
  induction L generalizing it <;> simp [pair3, *]
omit [LinearOrder β] in
/-- 归纳得ValLex key L' (pair3 L it) -/
lemma keyPair (L L':intMod u) (it:zMod u → α) (h:ValLex key (L ++ L') it) :
    ValLex key L' (pair3 L it) := by
  induction L generalizing it with
  | nil => exact h
  | cons l L ih => exact ih _ h.2
/-- 用外延性证fun与minMax3换序 -/
lemma minMax (l:zMod u × Fin u) (it:zMod (u+1) → α) (b) :
    (fun p => minMax3 (intBd 0 l.1, l.2.succ) it (intBd b p)) = minMax3 l fun p => it (intBd b p) := by
  ext p; simp only [minMax3, intBd4, add_zero]; rfl
/-- 对L归纳核对pair3的等式 -/
lemma pair8 (L:intMod u) (it:zMod (u+1) → α) (b p) :
    pair3 (lift L) it (intBd b p) = pair3 L (fun p => it (intBd b p)) p := by
  induction L generalizing it with
  | nil => rfl
  | cons l L ih => rw [pair3, ← minMax]; exact ih _
omit [LinearOrder β] in
/-- 对L归纳传递ValLex条件 -/
lemma keyGtBd (L:intMod u) (it:zMod (u+1) → α) (b) (h:ValLex key (lift L) it) :
    ValLex key L fun p => it (intBd b p) := by
  induction L generalizing it with
  | nil => trivial
  | cons l L ih =>
    exact ⟨fun p => by simpa only [intBd4, add_zero] using h.1 (intBd b p), minMax l it b ▸ ih _ h.2⟩
/-- 按定义，把minMax3化为最小值 -/
lemma intEqMin (x p:zMod u) (it:zMod (u+1) → α) :
    minMax3 (intBd 1 x, 0) it (intBd 0 p) = min (it (intBd 0 p)) (it (intBd 1 (p+x))) := by
  simp only [minMax3, intBd4, zero_add]; exact ite_eq_left rfl
/-- 把minMax3化为最大值 -/
lemma step1A (x p:zMod u) (it:zMod (u+1) → α) :
    minMax3 (intBd 1 x, 0) it (intBd 1 p) = max (it (intBd 1 p)) (it (intBd 0 (p+x))) := by
  simp only [minMax3, intBd4, zEqZero17]; exact ite_eq_right (one_ne_zero (α := ZMod 2))
/-- 分类得∃q,minMax3 l it p=it q -/
lemma maxNonneg2 (l) (it:zMod u → α) (p): ∃ q, minMax3 l it p = it q := by
  unfold minMax3; split_ifs
  exacts [(min_choice ..).elim (⟨_, ·⟩) (⟨_, ·⟩), (max_choice ..).elim (⟨_, ·⟩) (⟨_, ·⟩)]
/-- 选取q使pair3 L it p=it q -/
lemma pairE6 (L:intMod u) (it:zMod u → α) (p): ∃ q, pair3 L it p = it q := by
  induction L generalizing it with
  | nil => exact ⟨p, rfl⟩
  | cons l L ih => obtain ⟨q, e⟩ := ih (minMax3 l it); exact (maxNonneg2 l it q).imp fun _ => e.trans
/-- 选取q使it p=pair3 L it q -/
lemma pair7 (L:intMod u) (hL: ∀ l ∈ L, l.1 l.2 = 1) (it:zMod u → α) (p) :
    ∃ q, it p = pair3 L it q := by
  induction L generalizing it p with
  | nil => exact ⟨p, rfl⟩
  | cons l L ih =>
    obtain ⟨q, e⟩: ∃ q, it p = minMax3 l it q := by
      have e:p+l.1+l.1 = p := by ext; simp [add_assoc, CharTwo.add_self_eq_zero]
      have: ∀ a:ZMod 2, a+1 = 0 ↔ ¬ a = 0 := by decide
      by_contra hc
      have h1 := not_exists.1 hc p; have h2 := not_exists.1 hc (p+l.1)
      simp only [minMax3, e, Pi.add_apply, hL l (by simp), this] at h1 h2
      grind
    exact e ▸ ih (fun l h => hL l (by simp [h])) _ q
/-- 要求it p≤it q -/
def MatMod6 (it:zMod u → α):Prop := ∀ p q, val p ≤ val q → it p ≤ it q
/-- 要求存在a满足等价条件 -/
def mat28 (it:zMod u → α):Prop := ∀ t, ∃ a b, (∀ p, t ≤ it p ↔ a ≤ val p ∧ val p < b) ∨
  ∀ p, t ≤ it p ↔ ¬ (a ≤ val p ∧ val p < b)
/-- 归纳得MatMod6 (pair3 (lift L) it) -/
lemma algIndepAlg {L:intMod u} (ih: ∀ it:zMod u → α, mat28 it → MatMod6 (pair3 L it)) (it:zMod (u+1) → α)
    (h0:mat28 fun p => it (intBd 0 p)) (h1:mat28 fun p => it (intBd 1 p))
    (h: ∀ t p q, t ≤ it (intBd 0 p) → t ≤ it (intBd 1 q)):MatMod6 (pair3 (lift L) it) := by
  intro p q
  induction p using zTail with
  | h0 p =>
    induction q using zTail with
    | h0 q => simpa only [fMemTop2, pair8] using ih _ h0 p q
    | h1 q =>
      obtain ⟨_, e⟩ := pairE6 L (fun p => it (intBd 0 p)) p
      obtain ⟨_, e'⟩ := pairE6 L (fun p => it (intBd 1 p)) q
      rw [pair8, pair8, e, e']; exact fun _ => h _ _ _ le_rfl
  | h1 p =>
    induction q using zTail with
    | h0 q => rw [fMemTop2, maximalEqOne]; have := valEqOne q; omega
    | h1 q => simpa only [maximalEqOne, pair8, add_le_add_iff_left] using ih _ h1 p q
/-- 构造MatMod6所需见证 -/
lemma zModMat8 (u): ∀ it:zMod u → α, mat28 it → MatMod6 (pair3 (toRHEqRank u) it) := by
  induction u with
  | zero => exact fun it _ p q _ => by rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it h
    have key: ∀ a b, ∃ a' b', (∀ v < 2^u, (a ≤ v ∧ v < b ∨ a ≤ 2^u+v ∧ 2^u+v < b) ↔
        a' ≤ v ∧ v < b') ∨ ∀ v < 2^u, (a ≤ v ∧ v < b ∨ a ≤ 2^u+v ∧ 2^u+v < b) ↔
        ¬ (a' ≤ v ∧ v < b') := fun a b => by
      by_cases 2^u ≤ a
      · exact ⟨a-2^u, b-2^u, Or.inl (by omega)⟩
      by_cases b ≤ 2^u
      · exact ⟨a, b, Or.inl (by omega)⟩
      · exact ⟨b-2^u, a, Or.inr (by omega)⟩
    have lt: ∀ p:zMod u, val p < 2^u := fun p => by have := valEqOne p; omega
    refine algIndepAlg ih _ (fun t => ?_) (fun t => ?_) fun t p q => ?_ <;>
      obtain ⟨a, b, H | H⟩ := h t <;>
      simp only [intEqMin, step1A, add_zero, le_min_iff, le_max_iff, H, fMemTop2, maximalEqOne]
    · exact ⟨a, b-2^u, Or.inl fun p => by have := lt p; omega⟩
    · obtain ⟨a', b', e⟩ := key a b
      exact ⟨a', b', e.symm.imp (fun e p => by have := e _ (lt p); omega)
        fun e p => by have := e _ (lt p); omega⟩
    · obtain ⟨a', b', e⟩ := key a b
      exact ⟨a', b', e.imp (fun e p => by have := e _ (lt p); omega)
        fun e p => by have := e _ (lt p); omega⟩
    · exact ⟨a, b-2^u, Or.inr fun p => by have := lt p; omega⟩
    all_goals have := lt p; have := lt q; omega
/-- 推出∃a,∀p,t≤it p↔a≤val p -/
lemma MatMod6.rkBd3 {it:zMod u → α} (h:MatMod6 it) (t:α): ∃ a, ∀ p, t ≤ it p ↔ a ≤ val p := by
  classical
  by_cases e: ∃ n p, val p = n ∧ t ≤ it p
  · obtain ⟨q, e1, e2⟩ := Nat.find_spec e
    exact ⟨_, fun p => ⟨fun h => Nat.find_min' e ⟨p, rfl, h⟩, fun H => e2.trans (h _ _ (e1 ▸ H))⟩⟩
  · exact ⟨2^u, fun p => iff_of_false (fun h => e ⟨_, p, rfl, h⟩) (by have := valEqOne p; omega)⟩
/-- 推出MatMod6 (pair3 (smBd20 u) it) -/
lemma zPair (u): ∀ it:zMod u → α, MatMod6 (pair3 (smBd20 u) it) := by
  induction u with
  | zero => exact fun it p q _ => by rw [Subsingleton.elim p q]
  | succ u ih =>
    intro it
    rw [smBd20, pair9]
    refine algIndepAlg (zModMat8 u) _ (fun t => ?_) (fun t => ?_) fun t p q => ?_ <;>
      obtain ⟨a, A⟩ := (ih fun p => it (intBd 0 p)).rkBd3 t <;>
      obtain ⟨b, B⟩ := (ih fun p => it (intBd 1 p)).rkBd3 t <;>
      simp only [intEqMin, step1A, le_min_iff, le_max_iff, pair8, A, B]
    · exact ⟨a, 2^u-b, Or.inl fun p => by have := valEqOne p; omega⟩
    · exact ⟨2^u-a, b, Or.inr fun p => by have := valEqOne p; omega⟩
    · have := valEqOne p; have := valEqOne q; omega
/-- 对u归纳得it p=it q -/
lemma zModKey (hk:Monotone key) (u): ∀ it:zMod u → α, MatMod6 it → ValLex key (intLift u) it →
    ∀ p q, key (it p) = key (it q) → it p = it q := by
  induction u with
  | zero => exact fun it _ _ p q _ => by rw [Subsingleton.elim p q]
  | succ u ih =>
    rintro it h ⟨h1, h2⟩
    have le: ∀ p q, it (intBd 0 p) ≤ it (intBd 1 q) := fun p q => h _ _ (by
      rw [fMemTop2, maximalEqOne]; have := valEqOne p; omega)
    rw [show minMax3 (intBd 1 1, 0) it = it from funext (zTail (fun p => by rw [intEqMin, min_eq_left (le ..)])
      fun p => by rw [step1A, max_eq_left (le ..)])] at h2
    have g0A := ih _ (fun p q e => h _ _ (by rwa [fMemTop2, fMemTop2])) (keyGtBd _ _ 0 h2)
    have g1 := ih _ (fun p q e => h _ _ (by rw [maximalEqOne, maximalEqOne]; omega)) (keyGtBd _ _ 1 h2)
    have cr: ∀ p q, key (it (intBd 0 p)) = key (it (intBd 1 q)) → it (intBd 0 p) = it (intBd 1 q) :=
      fun p q e => by
        have a := hk (h (intBd 0 p) (intBd 0 (0+1)) (by
          rw [fMemTop2, fMemTop2]; have := valEqOne p; have := valEqOne (0:zMod u); rw [valEqZero2] at this
          omega))
        have b := hk (le (0+1) 0)
        have c := hk (h (intBd 1 0) (intBd 1 q) (by rw [maximalEqOne, maximalEqOne, valEqZero2]; omega))
        have d := h1 (intBd 1 0)
        simp only [intBd4, zEqZero17] at d
        exact (g0A _ _ (by order)).trans ((d (by order)).symm.trans (g1 _ _ (by order)))
    exact zTail (fun p => zTail (g0A p) (cr p)) fun p =>
      zTail (fun q e => (cr q p e.symm).symm) (g1 p)
/-- 用h推出hPow7.LinKey -/
theorem exSSm:hPow7.LinKey := by
  intro u
  have lm: ∀ u, (toRHEqRank u).length = u := fun u => by induction u <;> simp [toRHEqRank, lift, *]
  have natEqQ: ∀ u, (intLift u).length = u := fun u => by induction u <;> simp [intLift, lift, *]
  have leCiSupBddAboveRangeLe: ∀ u, (smBd20 u).length ≤ u^2 := fun u => by
    induction u <;> simp [smBd20, lift, lm]; nlinarith
  have polyMvP3: ∀ {u} {L:intMod u}, (∀ l ∈ L, l.1 l.2 = 1) → ∀ l ∈ lift L, l.1 l.2 = 1 := fun h l hl => by
    obtain ⟨l, h2, rfl⟩ := List.mem_map.1 hl; exact h l h2
  have zModMatrix: ∀ u, ∀ l ∈ toRHEqRank u, l.1 l.2 = 1 := fun u => by
    induction u with
    | zero => simp [toRHEqRank]
    | succ u ih => exact List.forall_mem_cons.2 ⟨rfl, polyMvP3 ih⟩
  have sumLeIsNonarchimedean: ∀ u, ∀ l ∈ smBd20 u, l.1 l.2 = 1 := fun u => by
    induction u with
    | zero => simp [smBd20]
    | succ u ih => exact List.forall_mem_append.2 ⟨polyMvP3 ih, List.forall_mem_cons.2 ⟨rfl, polyMvP3 (zModMatrix u)⟩⟩
  refine ⟨smBd20 u ++ intLift u, by rw [List.length_append, natEqQ]; nlinarith [leCiSupBddAboveRangeLe u],
    fun α β _ _ key hk it => ⟨fun h p q => ?_, ?_⟩⟩
  · obtain ⟨p, e⟩ := pair7 _ (sumLeIsNonarchimedean u) it p; obtain ⟨q, e'⟩ := pair7 _ (sumLeIsNonarchimedean u) it q
    rw [e, e']; exact zModKey hk u _ (zPair u it) (keyPair _ _ _ h) p q
  · induction smBd20 u ++ intLift u generalizing it with
    | nil => exact fun _ => trivial
    | cons l L ih =>
      refine fun h => ⟨fun p => h _ _, ih _ fun p q => ?_⟩
      obtain ⟨p, e⟩ := maxNonneg2 l it p; obtain ⟨q, e'⟩ := maxNonneg2 l it q
      rw [e, e']; exact h p q
end MulSec.sm134
end

/- Q.M58372 -/
section
namespace hPow7
open Finset MulSec
open Classical
noncomputable section
variable {D D' D'' X X' Y Z:Type} [Fintype D] [Fintype D'] [Fintype D''] [Fintype X] [AddCommGroup Z]
/-- 通过centralizer构造sgEquiv3 -/
def sgEquiv3 (e:Y × Z ≃ X):Subgroup (Equiv.Perm X) :=
  Subgroup.centralizer (Set.range fun w:Z => equivPerm3 e (fun _ => 1) (Equiv.addRight w))
omit [Fintype X] in
/-- 化简证属于sgEquiv3 e的判据 -/
lemma add146 {e:Y × Z ≃ X} {p:Equiv.Perm X} :
    p ∈ sgEquiv3 e ↔ ∃ (σ:Y → Y) (v:Y → Z), ∀ y w, p (e (y, w)) = e (σ y, w+v y) := by
  simp only [sgEquiv3, Subgroup.mem_centralizer_iff, Set.forall_mem_range, Equiv.ext_iff,
    e.surjective.forall, Prod.forall, Equiv.Perm.mul_apply, equivPermE3]
  refine ⟨fun h => ⟨fun y => (e.symm (p (e (y, 0)))).1, fun y => (e.symm (p (e (y, 0)))).2,
    fun y w => ?_⟩, fun ⟨σ, v, h⟩ w y u => by simp [h, add_right_comm]⟩
  have := h w y 0
  rw [← e.apply_symm_apply (p _), equivPermE3] at this
  simpa [add_comm] using this.symm
/-- 要求存在Y满足有界条件 -/
def SmBd2 (n s:ℕ) (π:D → Equiv.Perm X):Prop :=
  ∃ (Y:Type) (_:Fintype Y) (e:Y × zMod s ≃ X), Fintype.card Y ≤ n ∧ ∀ k, π k ∈ sgEquiv3 e
/-- 对f归纳证使b' i与0相等 -/
lemma mvPDvdEval {ι:Type} [Fintype ι] {s:ℕ} (h:Fintype.card ι < 2^s) (f:ℕ) (b:ι → zMod s)
    (b':ι → zMod f): ∃ φ:zMod f →+ zMod s, ∀ i, b i = φ (b' i) → b' i = 0 := by
  induction f with
  | zero => exact ⟨0, fun _ _ => Subsingleton.elim ..⟩
  | succ f ih =>
    obtain ⟨φ, hφ⟩ := ih fun i => Fin.tail (b' i)
    obtain ⟨u, hu⟩: ∃ u, ∀ i, b i-φ (Fin.tail (b' i)) ≠ u := by
      by_contra hh; push Not at hh
      have := Fintype.card_le_of_surjective _ hh
      simp at this; omega
    refine ⟨AddMonoidHom.mk' (fun x => x 0 • u+φ (Fin.tail x)) fun x y => ?_, fun i hi => ?_⟩
    · rw [show Fin.tail (x+y) = Fin.tail x+Fin.tail y from rfl, map_add, Pi.add_apply, add_smul]
      abel
    · rcases (by decide: ∀ a:ZMod 2, a = 0 ∨ a = 1) (b' i 0) with h0 | h0
      · rw [← Fin.cons_self_tail (b' i), h0, hφ i (by simpa [h0] using hi)]
        ext j; cases j using Fin.cases <;> rfl
      · exact absurd (by simp [hi, h0]) (hu i)
omit [Fintype X] in
/-- 选取X满足SmBd2 -/
lemma unfold {F:Type} [AddCommGroup F] [Module (ZMod 2) F] [Finite F] {n s:ℕ} [Nonempty X]
    {π:D → Equiv.Perm X} (h:SmBd2 n (s+Module.finrank (ZMod 2) F) π)
    (hs:Fintype.card D*n < 2^s): ∃ (X':Type) (_:Fintype X') (_:Nonempty X')
    (π':D → Equiv.Perm X') (ε:X' × F ≃ X) (v:_), Lift π π' ε v ∧ SmBd2 n s π' := by
  obtain ⟨Y, _, e, h1, h2⟩ := h
  choose σ v hvAux using fun k => add146.1 (h2 k)
  let q := (Module.finBasis (ZMod 2) F).equivFun
  obtain ⟨t⟩:Nonempty (zMod (s+Module.finrank (ZMod 2) F) ≃ₗ[ZMod 2] zMod s × F) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by simp)
  obtain ⟨φ, hφ⟩ := mvPDvdEval (ι := D × Y) (s := s) (by
    rw [Fintype.card_prod]; exact (Nat.mul_le_mul_left _ h1).trans_lt hs) _
    (fun i => (t (v i.1 i.2)).1) fun i => q (t (v i.1 i.2)).2
  let ε:(Y × zMod s) × F ≃ X := Equiv.trans ⟨fun x => (x.1.1, t.symm (x.1.2+φ (q x.2), x.2)),
    fun x => ((x.1, (t x.2).1-φ (q (t x.2).2)), (t x.2).2), fun x => by simp, fun x => by simp⟩ e
  let p:D → Y × zMod s → Y × zMod s := fun k o =>
    (σ k o.1, o.2+((t (v k o.1)).1-φ (q (t (v k o.1)).2)))
  have hp: ∀ k o f, π k (ε (o, f)) = ε (p k o, f+(t (v k o.1)).2) := fun k o f => by
    simp only [ε, Equiv.trans_apply, Equiv.coe_fn_mk, hvAux, p]
    congr 2
    apply t.injective
    ext1 <;> simp
    abel
  have hi: ∀ k, (p k).Bijective := fun k => Finite.injective_iff_bijective.1 fun o o' h =>
    congrArg Prod.fst (ε.injective ((π k).injective (by simp only [hp, h, add_comm] :
      π k (ε (o, (t (v k o'.1)).2)) = π k (ε (o', (t (v k o.1)).2)))))
  refine ⟨Y × zMod s, inferInstance, ⟨(ε.symm (Classical.arbitrary X)).1⟩,
    fun k => Equiv.ofBijective _ (hi k), ε, _, ⟨hp, fun k o h => ?_⟩, Y, _, .refl _, h1,
    fun k => add146.2 ⟨σ k, fun y => (t (v k y)).1-φ (q (t (v k y)).2), fun _ _ => rfl⟩⟩
  have := congrArg Prod.snd h
  simpa using hφ (k, o.1) (by simpa [p, sub_eq_zero] using this)
end
end hPow7
end

/- Q.M79276 -/
section
namespace MulSec
open Finset
variable {K A B:Type} [Field K] {r s:ℝ} {F G:A → B → K}
/-- 按条件分段定义mvPPoly3 -/
def mvPPoly3 (K:Type) [Field K] (b:Bool):K := if b then 1 else -1
variable {n:ℕ}
/-- 用幂律，将mat191化为积 -/
lemma mat633 (x x' y:zMod n):mat191 K n (x+x') y = mat191 K n x y*mat191 K n x' y := by
  have: ∀ a b:ZMod 2, (a+b).val % 2 = (a.val+b.val) % 2 := by decide
  simp only [mat191, Pi.add_apply, add_mul, sum_add_distrib]
  rw [← pow_add, neg_one_pow_eq_pow_mod_two, this, ← neg_one_pow_eq_pow_mod_two]
/-- 化简证mat191的对称性 -/
lemma mat158 (x y:zMod n):mat191 K n x y = mat191 K n y x := by simp only [mat191, mul_comm]
/-- 将mat191化为积 -/
lemma mat206 (x y y':zMod n):mat191 K n x (y+y') = mat191 K n x y*mat191 K n x y' := by
  simp only [mat158 x, mat633]
/-- 选取b实现mat191 K n x y等式 -/
lemma mat678 (x y:zMod n): ∃ b, mat191 K n x y = mvPPoly3 K b :=
  (neg_one_pow_eq_or K _).elim (⟨true, ·⟩) (⟨false, ·⟩)
/-- 分情形证积为一 -/
lemma matEqOne40 (x y:zMod n):mat191 K n x y*mat191 K n x y = 1 := by
  obtain ⟨b, h⟩ := mat678 (K := K) x y; cases b <;> simp [h, mvPPoly3]
/-- 分类，将求和化为adjTop (x=y) -/
lemma mat383 (h2:(2:K) ≠ 0) (x y:zMod n) :
    ∑ t, (2^n)⁻¹*mat191 K n x t*mat191 K n t y = adjTop (x = y) := by
  simp only [mul_assoc, ← mul_sum, mat158 _ y]
  by_cases h:x = y
  · simp [h, matEqOne40, h2]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have e:mat191 K n (x+y) (Pi.single i 1) = -1 := by
    have: ∀ a b:ZMod 2, a ≠ b → (a+b).val = 1 := by decide
    simp [mat191, Pi.single_apply, this _ _ hi]
  have := Equiv.sum_comp (Equiv.addRight (Pi.single i 1)) fun t => mat191 K n (x+y) t
  simp only [Equiv.coe_addRight, mat206, e, ← sum_mul] at this
  simp only [← mat633, h, valEqZero75]
  rw [(mul_eq_zero.1 (show 2 * ∑ t, mat191 K n (x+y) t = 0 by linear_combination -this)).resolve_left
    h2, mul_zero]
end MulSec
end

/- Q.M15507 -/
section
namespace MulSec
open Finset
variable {k:ℕ}
/-- 将求和化为adjTop (x=y)*2^k -/
lemma suppE (x y:zMod k): ∑ t, mat191 ℝ k x t*mat191 ℝ k y t = adjTop (x = y)*2^k := by
  rw [← mat383 two_ne_zero, sum_mul]
  exact sum_congr rfl fun t _ => by rw [mat158 t]; field_simp
/-- 化简得mat191 ℝ k 0 x=1 -/
lemma matEqOne29 (x:zMod k):mat191 ℝ k 0 x = 1 := by simp [mat191]
/-- 使乘c 0的积与和式相等 -/
lemma castEqV (f:zMod k → ℝ): ∃ c:zMod k → ℝ, c 0*2^k = ∑ u, f u ∧
    ∀ u, f u = ∑ ξ, c ξ*mat191 ℝ k ξ u := by
  refine ⟨fun ξ => ∑ v, f v/2^k*mat191 ℝ k ξ v, by simp [matEqOne29, sum_mul], fun u => ?_⟩
  simp only [sum_mul]; rw [sum_comm]
  simp only [mul_assoc, ← mul_sum, mat158 _ u]
  rw [← sum4 u f]
  refine sum_congr rfl fun v _ => ?_
  simp only [mat158 _ v, suppE]; field_simp
/-- 逐项证交换两重求和次序 -/
lemma conv (c:zMod k → ℝ) (g:zMod k) :
    ∑ u, (∑ ξ, c ξ*mat191 ℝ k ξ u)*(∑ ξ, c ξ*mat191 ℝ k ξ (u+g)) =
      2^k * ∑ ξ, c ξ^2*mat191 ℝ k ξ g := by
  simp only [sum_mul_sum, mat206]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun ξ _ => ?_
  rw [sum_comm, sum_congr rfl (g := fun η => adjTop (ξ = η)*(2^k*(c ξ*c η*mat191 ℝ k η g)))
    fun η _ => by rw [← mul_assoc, ← suppE, sum_mul]; exact sum_congr rfl fun _ _ => by ring,
    sumEqP, sq]
/-- 换指标证选g使和式不超4^a -/
lemma rangeEqTop (a:ℕ) (h:k ≤ a*a): ∃ g:Fin (4^a) → zMod k, ∀ ξ ≠ 0,
    2 * ∑ p, mat191 ℝ k ξ (g p) ≤ 4^a := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin k) (β := Fin a × Fin a) (by simpa)
  let q:Fin (4^a) ≃ zMod a × zMod a := (Fintype.equivFinOfCardEq (by simp [← mul_pow])).symm
  refine ⟨fun p s => (q p).1 (e s).1*(q p).2 (e s).2, fun ξ hξ => ?_⟩
  let w:zMod a → zMod a := fun u j => ∑ s, if (e s).2 = j then ξ s*u (e s).1 else 0
  obtain ⟨s, hs⟩ := Function.ne_iff.1 hξ
  rw [q.sum_comp fun p => mat191 ℝ k ξ fun s => p.1 (e s).1*p.2 (e s).2, Fintype.sum_prod_type,
    sum_congr rfl (g := fun u => adjTop (w u = 0)*2^a) fun u _ => by
      rw [← suppE]
      refine sum_congr rfl fun v _ => ?_
      simp only [matEqOne29, mul_one]
      simp only [mat191, w, sum_mul]; rw [sum_comm]; simp [mul_assoc], ← sum_mul, ← mul_assoc,
    show (4:ℝ) = 2*2 by norm_num, mul_pow, two_mul]
  gcongr
  nth_rewrite 2 [← Equiv.sum_comp (Equiv.addRight (Pi.single (e s).1 1))]
  rw [← sum_add_distrib]
  refine (sum_le_card_nsmul _ _ 1 fun u _ => ?_).trans (by simp)
  by_cases h0:w u = 0
  · rw [valEqZero9 (p := w (Equiv.addRight _ u) = 0) fun h1 => hs ?_]; · simp [h0]
    have:w (u+Pi.single (e s).1 1) (e s).2 = w u (e s).2+ξ s := by
      rw [← sum_ite_eq_of_mem' univ s ξ (mem_univ s), ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      have := e.injective.eq_iff (a := t) (b := s)
      simp only [Pi.add_apply, Pi.single_apply, Prod.ext_iff] at this ⊢
      grind
    rw [show w (u+Pi.single (e s).1 1) = 0 from h1] at this
    simpa [h0] using this.symm
  · rw [valEqZero9 h0, indep5]; split_ifs <;> simp
end MulSec
end

/- Q.M04940 -/
section
namespace MulSec
open Finset
variable {K V W X Y ι:Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Inhabited V] [Fintype W] [DecidableEq W] [Inhabited W] [Fintype ι] {φ:TensObj K V → ℝ}
  {Q:Finset V} {a b c:V}
/-- 由adjTop构造detNeMap -/
noncomputable def detNeMap (K X:Type) [Field K] (Q:Finset V) (x:V → X):K :=
  adjTop (∀ u ∈ Q, ∀ v ∈ Q, x u = x v)
/-- 以二为底取对数 -/
noncomputable def valLtIsAlg (φ:TensObj K V → ℝ) (Q:Finset V):ℝ :=
  Real.log (φ (mat26 (detNeMap K Bool Q)))/Real.log 2
omit [Inhabited V] in
/-- 比较φ第1参数的影响 -/
lemma smSMon.matBd15 (h:smSMon φ) (hc:Fintype.card X ≤ Fintype.card Y) (Q) :
    φ (mat26 (detNeMap K X Q)) ≤ φ (mat26 (detNeMap K Y Q)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  exact h.rkBd (MesEquiv.sub' (fun _ => e) fun x => by simp [detNeMap])
/-- 用外延性，将φ化为幂 -/
lemma smSMon.mat687 (h:smSMon φ) (n Q) :
    φ (mat26 (detNeMap K (Fin n → X) Q)) = φ (mat26 (detNeMap K X Q))^n := by
  rw [← h.pow]; congr 2; ext z
  simp only [detNeMap, rkEqSm, prodId, funext_iff]; congr 1; grind
/-- 化简证φ不小于一 -/
lemma smSMon.oneLeMat2 (h:smSMon φ) [Nonempty X] (Q):1 ≤ φ (mat26 (detNeMap K X Q)) :=
  h.logBd2 _ (fun _ => Classical.arbitrary X) (by simp [detNeMap])
/-- 推出0≤valLtIsAlg φ Q -/
lemma smSMon.valNonneg202 (h:smSMon φ) (Q):0 ≤ valLtIsAlg φ Q :=
  div_nonneg (Real.log_nonneg (h.oneLeMat2 Q)) (Real.log_nonneg one_le_two)
/-- 把φ值写成二的幂 -/
lemma smSMon.matEqPow18 (h:smSMon φ) (Q):φ (mat26 (detNeMap K Bool Q)) = 2^valLtIsAlg φ Q := by
  rw [valLtIsAlg, Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
    Real.exp_log (one_pos.trans_le (h.oneLeMat2 Q))]
/-- 双向比较，将φ化为幂 -/
lemma smSMon.matEqCard8 (h:smSMon φ) [Nonempty X] (Q) :
    φ (mat26 (detNeMap K X Q)) = (Fintype.card X:ℝ)^valLtIsAlg φ Q := by
  have hq:0 < Fintype.card X := Fintype.card_pos
  have hg := h.valNonneg202 Q
  have e: ∀ (a:ℝ) (n:ℕ), 0 ≤ a → (a^valLtIsAlg φ Q)^n = (a^n)^valLtIsAlg φ Q := fun a n ha => by
    rw [← Real.rpow_mul_natCast ha, ← Real.rpow_natCast_mul ha, mul_comm]
  refine le_antisymm (aNonpos (C := 2^valLtIsAlg φ Q) 0 (by positivity) fun n => ?_)
    (aNonpos (C := 2^valLtIsAlg φ Q) 0 (one_pos.trans_le (h.oneLeMat2 Q)) fun n => ?_)
  all_goals
    have h1 := Nat.pow_log_le_self 2 (pow_pos hq n).ne'
    have h2 := (Nat.lt_pow_succ_log_self one_lt_two (Fintype.card X^n)).le
    generalize Nat.log 2 _ = k at h1 h2
    rw [← h.mat687, pow_zero, mul_one, e _ _ (by positivity)]
  · refine (h.matBd15 (Y := Fin (k+1) → Bool) (by simpa using h2) Q).trans ?_
    rw [h.mat687, h.matEqPow18, pow_succ', e _ _ two_pos.le]
    gcongr; exact_mod_cast h1
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (h.matBd15 (X := Fin k → Bool) (by simpa using h1) Q) (by positivity))
    rw [h.mat687, h.matEqPow18, ← pow_succ', e _ _ two_pos.le]
    gcongr; exact_mod_cast h2
omit [Fintype V] [Inhabited V] in
/-- 将valLtIsAlg值化为g φ u v w -/
lemma unfoldEvalEq2 (u v w:V):valLtIsAlg φ {u, v, w} = g φ u v w := by
  unfold valLtIsAlg g; congr 4; ext x; simp only [detNeMap, aevalId]; congr 1; simp; grind
omit [Fintype V] [Inhabited V] in
/-- 将valLtIsAlg值化为d φ u v -/
lemma insertMulEq (u v:V):valLtIsAlg φ {u, v} = d φ u v := by rw [d, ← unfoldEvalEq2]; simp
omit [Fintype V] [Fintype X] [Inhabited V] in
/-- 将detNeMap化为积 -/
lemma insertEqMul (ha:a ∈ Q) (x:V → X) :
    detNeMap K X (insert c Q) x = adjTop (x a = x c)*detNeMap K X Q x := by
  simp only [detNeMap, mul11, mem_insert]; congr 1; grind
/-- 用和控制valLtIsAlg -/
lemma smSMon.insertLeAdd (h:smSMon φ) (ha:a ∈ Q) (c):valLtIsAlg φ (insert c Q) ≤ d φ a c+valLtIsAlg φ Q := by
  refine indAllA ?_
  rw [← h.matEqPow18, funext (insertEqMul ha)]
  exact h.matLePow10 _ _ (by simpa using h.logLePow11 (Y := Bool) (r := 1) (by simp) a c id id) (h.matEqPow18 Q).le
omit [Fintype X] in
/-- 化简证求和保持MesEquiv -/
lemma MesEquiv.univA22 {S:ι → (V → X) → K} {T:(V → Y) → K} (h: ∀ t, MesEquiv (S t) T) :
    MesEquiv (∑ t, S t) (kronMapEqTr (detNeMap K ι univ) T) :=
  MesEquiv.name (Z := fun _ => Y) (fun _ z => (z.1, z.2)) (fun t => by simpa [kronMapEqTr, detNeMap] using h t)
    fun z hz v => hPow7.prodIndep (left_ne_zero_of_mul hz) v (mem_univ _) _ (mem_univ _)
/-- 选取函数ψ满足smSMon -/
lemma smSMon.pull (h:smSMon φ) (σ:W → V): ∃ ψ:TensObj K W → ℝ, smSMon ψ ∧ ∀ a b, d ψ a b = d φ (σ a) (σ b) := by
  have hψ:smSMon fun S:TensObj K W => φ (mat26 (push σ S.f)) := ⟨⟨fun S T R => h.rkBd (R.push σ),
    fun X _ F G => h.add _ (push σ F) (push σ G), fun X _ => h.zero _⟩,
    le_antisymm (h.logLeRk4 default fun _ => 1) (h.logBd2 _ (fun _ _ => ()) one_ne_zero), fun S T => by
      rw [← h.mul']
      exact le_antisymm (h.midFldGt (S := push _ (kronMapEqTr S.f T.f))
        (fun _ s => (fun w => (s w).1, fun w => (s w).2)) fun _ => rfl)
        (h.midFldGt (T := push _ (kronMapEqTr S.f T.f)) (fun _ s w => (s.1 w, s.2 w)) fun _ => rfl)⟩
  refine ⟨_, hψ, fun a b => le_antisymm (indAllA ?_) (indAllA ?_)⟩
  · rw [d, ← hψ.matEqPow5]
    have := h.logLePow11 (Y := Bool) (r := 1) (by simp) (σ a) (σ b) (fun s:W → Bool => s a) fun s => s b
    rw [one_mul] at this
    exact le_trans (h.midFldGt (fun _ s => s) fun x => by simp [push, aevalId]) this
  · rw [d, d, ← h.matEqPow5, ← hψ.matEqPow5]; exact h.midFldGt (fun _ s _ => s) fun x => rfl
/-- 取基数为j的有限子集 -/
abbrev Sub (k j:ℕ) := {B:Finset (Fin k) // #B = j}
/-- 选取E满足等价条件 -/
lemma isLeftIff {k i j:ℕ} (e:k = i+j): ∃ E:Sub k i → (Fin i ⊕ Fin j ≃ Fin k),
    ∀ B t, E B t ∈ B.1 ↔ t.isLeft := by
  refine ⟨fun B => (Equiv.sumCongr (Fintype.equivFinOfCardEq (α := {x // x ∈ B.1}) (by simp [B.2])).symm
    (Fintype.equivFinOfCardEq (α := {x // ¬ x ∈ B.1}) (by simp [B.2]; omega)).symm).trans
    (Equiv.sumCompl _), ?_⟩
  rintro B (t | t)
  · simp
  · simpa using Subtype.prop (p := fun x => ¬ x ∈ B.1) _
/-- 把连乘展开为二重和 -/
lemma prodEqSub (k:ℕ) (F G:Fin k → K): ∏ i, (F i+G i) =
    ∑ j:Fin (k+1), ∑ B:Sub k j, ∏ i, if i ∈ B.1 then F i else G i := by
  have := Fintype.prod_sum fun i (s:Bool) => cond s (F i) (G i)
  simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false] at this
  rw [this, ← Fintype.sum_sigma' fun (j:Fin (k+1)) (B:Sub k j) =>
    ∏ i, if i ∈ B.1 then F i else G i]
  refine (Fintype.sum_bijective (fun p i => decide (i ∈ p.2.1)) ⟨?_, fun σ => ⟨⟨⟨_, Nat.lt_succ_of_le
    ((card_le_univ _).trans (by simp))⟩, univ.filter (σ · = true), rfl⟩, by simp⟩⟩ _ _
    fun p => by simp only [Bool.cond_decide]).symm
  rintro ⟨j, B, h⟩ ⟨j', B', h'⟩ e
  obtain rfl:B = B' := by ext i; simpa using congrFun e i
  obtain rfl:j = j' := Fin.ext (h.symm.trans h')
  rfl
/-- 把连乘化为积 -/
lemma prodEqInl {k i j:ℕ} {B:Sub k i} {E:Fin i ⊕ Fin j ≃ Fin k} (hE: ∀ t, E t ∈ B.1 ↔ t.isLeft)
    (F G:Fin k → K):(∏ t, if t ∈ B.1 then F t else G t) =
      (∏ t, F (E (.inl t))) * ∏ t, G (E (.inr t)) := by
  rw [← E.prod_comp]; simp [hE]
/-- 化简证Sub k j非空 -/
lemma sub136 {k j:ℕ} (h:j ≤ k):Nonempty (Sub k j) :=
  Fintype.card_pos_iff.1 (by simpa using Nat.choose_pos h)
/-- 用幂控制φ (mat26 (F+G)) -/
lemma smSMon.matLeUniv2 (h:smSMon φ) (F G:(V → X) → K) {A:ℝ} (hF:φ (mat26 F) ≤ 2^A) (hG:φ (mat26 G) ≤ 2^A) :
    φ (mat26 (F+G)) ≤ 2^(valLtIsAlg φ univ+A) := by
  refine aNonpos (C := 1) 1 (by positivity) fun k => ?_
  rw [← h.pow]
  refine (h.infLeHt (fun j:Fin (k+1) => ∑ B:Sub k j, fun z:V → Fin k → X => ∏ i, if i ∈ B.1 then
    F fun v => z v i else G fun v => z v i) (fun z => by simp [rkEqSm, prodEqSub])
    (b := (2^(valLtIsAlg φ univ+A))^k) fun j => ?_).trans (by simp)
  obtain ⟨l, e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ j.2)
  obtain ⟨E, hE⟩ := isLeftIff e
  have := sub136 (Nat.le_of_lt_succ j.2)
  refine (h.rkBd (MesEquiv.univA22 (T := kronMapEqTr (rkEqSm j F) (rkEqSm l G)) fun B => MesEquiv.sub'
    (fun _ s => (fun t => s (E B (.inl t)), fun t => s (E B (.inr t)))) fun z =>
    prodEqInl (hE B) _ _)).trans ?_
  rw [h.mul', h.mul', h.pow, h.pow, h.matEqCard8, Real.rpow_add two_pos, mul_pow,
    show ((2:ℝ)^A)^k = (2^A)^j.1*(2^A)^l by rw [← pow_add, ← e],
    ← Real.rpow_mul_natCast two_pos.le, mul_comm _ (k:ℝ), Real.rpow_natCast_mul two_pos.le]
  have := h.valNonneg3 (mat26 F); have := h.valNonneg3 (mat26 G); have := h.valNonneg202 univ
  gcongr
  simp only [Fintype.card_finset_len, Fintype.card_fin]
  exact_mod_cast Nat.choose_le_two_pow ..
/-- 通过F构造q4A -/
def q4A {A B C D:Type} (a b c e:V) (F:A → B → C → D → K) (z:V → A × B × C × D):K :=
  F (z a).1 (z b).2.1 (z c).2.2.1 (z e).2.2.2
/-- 用二的幂倍控制φ -/
lemma smSMon.matBd83 {A B C D:Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] (h:smSMon φ) {r:ℝ}
    (hr:(Fintype.card A:ℝ) ≤ 2^r) (a b c e p:V) (F:A → B → C → D → K) :
    φ (mat26 (q4A a b c e F)) ≤ 2^(r*d φ a p)*φ (mat26 (q4A b c e p fun y z w x => F x y z w)) := by
  refine (h.move hr a p fun x (z:V → B × C × D) => F x (z b).1 (z c).2.1 (z e).2.2).trans ?_
  gcongr
  exact h.rkBd (MesEquiv.sub' (fun _ s => (s.2.1, s.2.2.1, s.2.2.2, s.1)) fun x => rfl)
/-- 用2的幂控制和式 -/
lemma smSMon.matLePow9 (h:smSMon φ) {l m r:ℝ} (hl:(Fintype.card X:ℝ) ≤ 2^l)
    (hm:(Fintype.card Y:ℝ) ≤ 2^m) (hr:(Fintype.card ι:ℝ) ≤ 2^r) (a b c e q:V)
    (α β:X × Y → ι → K):φ (mat26 (q4A a b c e fun x y z w => ∑ i, α (x, y) i*β (z, w) i)) ≤
      2^(l*d φ a b+m*d φ b b+l*d φ c q+m*d φ e q+r*d φ b q) := by
  simp only [Real.rpow_add two_pos, mul_assoc]
  refine (h.matBd83 hl a b c e b _).trans ?_; gcongr
  refine (h.matBd83 hm _ _ _ _ b _).trans ?_; gcongr
  refine (h.matBd83 hl _ _ _ _ q _).trans ?_; gcongr
  refine (h.matBd83 hm _ _ _ _ q _).trans ?_; gcongr
  exact h.uNeRk hr b q (fun s:X × Y × X × Y => α (s.1, s.2.1)) fun s => β s.2.2
/-- 选取l控制和 -/
theorem addLeMax2 (m v:ℕ) (hvAux:v ≤ m): ∃ l:ℝ, ∀ (V:Type) [Fintype V] [DecidableEq V] [Inhabited V]
    (φ:TensObj K V → ℝ), smSMon φ → ∀ a b c e b' e',
    l*d φ a c+m*d φ b e ≤ (d φ a b+d φ a c+d φ a e+d φ a b'+d φ a e') +
      max (l*(d φ a b+d φ b b'+d φ b' c)+m*d φ b' e+(v+1)*d φ b b')
        (l*(d φ a e+d φ e e'+d φ e' c)+m*d φ b e'-v*d φ e e') := by
  obtain ⟨i, hi⟩: ∃ i, 2^(m-v) = i+1 := ⟨_, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  obtain ⟨n, hn⟩: ∃ n, 2^m = n+1 := ⟨_, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  have hn2:n+1 = 2^v*(i+1) := by rw [← hi, ← pow_add, ← hn, Nat.add_sub_cancel' hvAux]
  let Y := Fin (n+1)
  have cs: ∀ j, (n+j+1)*Fintype.card (Sym Y j) = Fintype.card (Sym Y (j+1))*(j+1) :=
    fun j => by
      simp only [Sym.card_sym_eq_choose, Y, Fintype.card_fin]
      convert Nat.add_one_mul_choose_eq (n+j) j using 3 <;> omega
  obtain ⟨l, hl⟩: ∃ l:ℝ, (Fintype.card (Sym Y (i+1)):ℝ) = 2^l :=
    ⟨Real.log (Fintype.card (Sym Y (i+1)))/Real.log 2, by
    rw [Real.rpow_def_of_pos two_pos, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',
      Real.exp_log (by exact_mod_cast Fintype.card_pos)]⟩
  have hY:(Fintype.card Y:ℝ) = 2^(m:ℝ) := by simp only [Y, Fintype.card_fin, ← hn, pow144]
  have r1:(Fintype.card (Sym Y (i+1+1)):ℝ) ≤ 2^(l+(v+1:ℕ)) := by
    rw [Real.rpow_add two_pos, ← hl, ← pow144]
    have := cs (i+1); have := Nat.one_le_two_pow (n := v)
    exact_mod_cast Nat.le_of_mul_le_mul_right (c := i+1+1) (by
      rw [← cs, mul_comm, mul_assoc]; gcongr; rw [pow_succ]; nlinarith) (by omega)
  have r2:(Fintype.card (Sym Y i):ℝ) ≤ 2^(l-v) := by
    rw [Real.rpow_sub two_pos, ← hl, ← pow144, le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.le_of_mul_le_mul_right (c := i+1) (by
      rw [← cs, mul_assoc, mul_comm]; gcongr; omega) (by omega)
  refine ⟨l, fun V _ _ _ φ h a b c e b' e' => ?_⟩
  obtain ⟨ψ, h, eq⟩ := h.pull ![a, b, c, e, b', e']
  have t1 := h.matLePow9 hl.le hY.le r1 0 1 2 3 4 (fun s t => adjTop (s.2 ::ₛ s.1 = t)*t.1.count s.2)
    fun s t => adjTop (t = s.2 ::ₛ s.1)
  have t2 := h.matLePow9 hl.le hY.le r2 0 3 2 1 5 (fun s t => adjTop (s.1 = s.2 ::ₛ t))
    fun s t => adjTop (s.1 = s.2 ::ₛ t) * -(s.1.1.count s.2:K)
  have t3A := (h.midFldGt (S := q4A 0 1 2 3 fun x y z w => ∑ t:Sym Y i, adjTop (x = w ::ₛ t) *
    (adjTop (z = y ::ₛ t) * -(z.1.count y:K))) (fun _ s => (s.1, s.2.2.2, s.2.2.1, s.2.1))
    fun _ => by rfl).trans t2
  have lo := mul_le_mul (h.powLeMat11 hl.ge 0 2 2) (h.powLeMat11 hY.ge 1 3 3) (by positivity) (h.valNonneg3 _)
  rw [← h.mul', ← Real.rpow_add two_pos] at lo
  have := indAllA (lo.trans (le_trans (h.midFldGt (fun _ s => (s.1, s.2, s.1, s.2)) fun x => ?_)
    (h.matLeUniv2 _ _ (t1.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (le_max_left ..)))
    (t3A.trans (Real.rpow_le_rpow_of_exponent_le one_le_two (le_max_right ..))))))
  · have g1 := h.insertLeAdd (Q := {0, 1}) (a := 0) (by simp) 2
    have g2 := h.insertLeAdd (Q := {2, 0, 1}) (a := 0) (by simp) 3
    have contMap := h.insertLeAdd (Q := {3, 2, 0, 1}) (a := 0) (by simp) 4
    have sgAux2 := h.insertLeAdd (Q := {4, 3, 2, 0, 1}) (a := 0) (by simp) 5
    rw [insertMulEq] at g1
    rw [show ({5, 4, 3, 2, 0, 1}:Finset (Fin 6)) = univ by decide] at sgAux2
    change l*d ψ 0 2+m*d ψ 1 3 ≤ _ at this
    simp only [h.valEqZero35] at this
    simp only [eq, Matrix.cons_val, orCommEq c, orCommEq e b'] at this g1 g2 contMap sgAux2
    refine this.trans (add_le_add (by linarith) (max_le_max (le_of_eq ?_) (le_of_eq ?_))) <;>
      push_cast <;> ring
  · simp only [kronMapEqTr, aevalId, q4A, Pi.add_apply, and_self, mul_assoc, sumEqP]
    generalize (x 0).1 = A, (x 1).2 = y, (x 2).1 = C, (x 3).2 = w
    have key: ∑ t:Sym Y i, adjTop (A = w ::ₛ t)*(adjTop (C = y ::ₛ t) * -(C.1.count y:K)) =
        adjTop (y ::ₛ A = w ::ₛ C) * -(C.1.count y:K) := by
      by_cases q:y ∈ C
      · obtain ⟨s, rfl⟩: ∃ s, C = y ::ₛ s := ⟨_, (Sym.cons_erase q).symm⟩
        simp only [Sym.cons_inj_right, mul_left_comm (adjTop (A = _)), sumEqP, Sym.cons_swap w]
      · rw [show C.1.count y = 0 from Multiset.count_eq_zero_of_notMem q]; simp
    rw [key]
    by_cases q:y ::ₛ A = w ::ₛ C
    · rw [q, show (w ::ₛ C).1 = w ::ₘ C.1 from rfl, Multiset.count_cons]
      by_cases q':y = w
      · subst q'; simp [(Sym.cons_inj_right ..).1 q]
      · simp [q']
    · rw [mul11, valEqZero9 q, valEqZero9 fun e => q (by rw [e.1, e.2])]; simp
end MulSec
end

/- Q.M11302 -/
section
namespace MulSec
open Finset Filter Topology
/-- 改写得∃b,(a,b)∈t -/
lemma tMem4 {A Z:Type} [TopologicalSpace A] {s:Set A} {t:Set (A × (Z → Z → ℝ))}
    (ht:IsClosed t) (valLePow:Z → Z → A → ℝ) (hb: ∀ z w, Continuous (valLePow z w))
    (H: ∀ a ∈ s, ∃ b, (a, b) ∈ t ∧ ∀ z w, 0 ≤ b z w ∧ b z w ≤ valLePow z w a) {a} (ha:a ∈ closure s) :
    ∃ b, (a, b) ∈ t := by
  choose! E h1 h2 using H
  obtain ⟨U, hs, hU⟩ := mem_closure_iff_ultrafilter.1 ha
  choose b _ hl using fun z w => (isCompact_Icc (a := 0) (b := valLePow z w a+1)).ultrafilter_le_nhds
    (U.map fun a => E a z w) (by
      rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
      filter_upwards [hs, hU (((hb z w).tendsto a).eventually (gt_mem_nhds (lt_add_one _)))]
        with x h h' using ⟨(h2 x h z w).1, (h2 x h z w).2.trans h'.le⟩)
  exact ⟨b, ht.mem_of_tendsto (f := fun a => (a, E a)) (b := U) (Tendsto.prodMk_nhds hU
    (tendsto_pi_nhds.2 fun z => tendsto_pi_nhds.2 fun w => hl z w)) (mem_of_superset hs h1)⟩
variable {K:Type} [Field K] {Y:Type}
/-- 用条件集定义Base -/
def Base (K Y:Type) [Field K]:Set (Y → Y → ℝ) := {D | ∃ (V:Type) (_:Fintype V)
  (_:DecidableEq V) (_:Inhabited V) (φ:TensObj K V → ℝ) (s:ℝ) (f:Y → V), smSMon φ ∧ 0 < s ∧
  D = fun x y => s*d φ (f x) (f y)}
/-- 由单调性证D z w的上下界 -/
lemma Base.valLePow {Z:Type} {D:Z → Z → ℝ} (h:D ∈ Base K Z) (analyticAtGtPolynomial:Z → Z) (z w:Z) :
    0 ≤ D z w ∧ D z w ≤ D (analyticAtGtPolynomial z) z+D (analyticAtGtPolynomial z) (analyticAtGtPolynomial w)+D (analyticAtGtPolynomial w) w := by
  obtain ⟨V, _, _, _, φ, s, f, h, s0, rfl⟩ := h
  refine ⟨mul_nonneg s0.le (h.valNonneg14 ..), ?_⟩
  simp only [← mul_add]; gcongr
  linarith [h.triA (f z) (f (analyticAtGtPolynomial z)) (f w), h.triA (f (analyticAtGtPolynomial z)) (f (analyticAtGtPolynomial w)) (f w),
    orCommEq (φ := φ) (f z) (f (analyticAtGtPolynomial z))]
/-- 选取d满足d' -/
lemma Base.inrBd {D} (h:D ∈ Base K Y) {ε:ℝ} (ε0:0 < ε): ∃ d' ∈ Base K (Y ⊕ Y × Y × ℝ),
    (∀ u v, d' (.inl u) (.inl v) = D u v) ∧ (∀ x y r, d' (.inl x) (.inr (x, y, r)) ≤ D x y) ∧
    ∀ r, 0 ≤ r → r ≤ 1 → ∀ x y, d' (.inl x) (.inr (x, y, r)) ≤ r*D x y ∧
      d' (.inr (x, y, r)) (.inl y) ≤ (1-r)*D x y+ε ∧
      (∀ r', r ≤ r' → r' ≤ 1 → d' (.inr (x, y, r)) (.inr (x, y, r')) ≤ (r'-r)*D x y+ε) ∧
      ∀ x' y', d' (.inr (x, y, r)) (.inr (x', y', r)) ≤ (1-r)*D x x'+r*D y y'+ε := by
  obtain ⟨V, _, _, _, φ, s, f, h, s0, rfl⟩ := h
  obtain ⟨n, hn⟩ := exists_nat_gt (s/ε)
  have n0:(0:ℝ) < n := lt_trans (by positivity) hn
  rw [div_lt_iff₀ ε0] at hn
  let _:Inhabited (V ⊕ V × V × Fin (n+1)) := ⟨.inl default⟩
  obtain ⟨φ', h', -, e, H⟩ := h.normLeFn (W := V ⊕ V × V × Fin (n+1)) .inl (by exact_mod_cast n0)
    (fun ω => Sum.elim id fun q => if ω < q.2.2 then q.2.1 else q.1) fun _ _ => rfl
  obtain ⟨k, hk⟩: ∃ k:ℝ → Fin (n+1), ∀ r, (k r).1 = min ⌊r*n⌋₊ n :=
    ⟨fun r => ⟨_, Nat.lt_succ_of_le (min_le_right ..)⟩, fun _ => rfl⟩
  have topEquivFin := fun r => Nat.le_of_lt_succ (k r).2
  have k1A: ∀ r, 0 ≤ r → r ≤ 1 → ((k r).1:ℝ) ≤ r*n ∧ r*n ≤ (k r).1+1 := fun r tendstoGtAtTop r1 => by
    rw [hk, min_eq_left (Nat.floor_le_of_le (mul_le_of_le_one_left n0.le r1))]
    exact ⟨Nat.floor_le (by positivity), (Nat.lt_floor_add_one _).le⟩
  have two: ∀ r (A B:ℝ), ∑ ω ∈ range n, (if ω < (k r).1 then A else B) =
      (k r).1*A+(n-(k r).1)*B := fun r A B => by
    rw [sum_congr rfl (g := fun ω => B+(if ω < (k r).1 then 1 else 0)*(A-B)) fun ω _ => by
      split_ifs <;> ring, sum_add_distrib, ← sum_mul, sum_boole,
      show (range n).filter (· < (k r).1) = range (k r).1 by ext; have := topEquivFin r; simp; omega]
    simp; ring
  have a1 := fun x y r => (H (.inl x) (.inr (x, y, k r))).trans (le_of_eq
    ((sum_congr rfl fun ω _ => apply_ite (d φ x) ..).trans (two r _ _)))
  have a2 := fun x y r => (H (.inr (x, y, k r)) (.inl y)).trans (le_of_eq
    ((sum_congr rfl fun ω _ => apply_ite (d φ · y) ..).trans (two r _ _)))
  have a4A := fun x y x' y' r => (H (.inr (x, y, k r)) (.inr (x', y', k r))).trans (le_of_eq
    ((sum_congr rfl fun ω _ => apply_ite₂ (d φ) ..).trans (two r _ _)))
  simp only [h.valEqZero35] at a1 a2 a4A
  have fin: ∀ {u v:ℝ}, n*u ≤ n*v+1 → s*u ≤ s*v+ε := fun q =>
    le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left q s0.le]) n0
  refine ⟨_, ⟨_, _, _, ‹_›, φ', s, Sum.map f fun q => (f q.1, f q.2.1, k q.2.2), h', s0, rfl⟩,
    fun u v => by simp [e], fun x y r => ?_, fun r tendstoGtAtTop r1 x y => ⟨?_, ?_, fun r' l l' => ?_,
    fun x' y' => ?_⟩⟩ <;> simp only [Sum.map_inl, Sum.map_inr, mul_left_comm _ s, ← mul_add s] <;>
    have d0 := h.valNonneg14 (f x) (f y) <;> have d1 := h.oneBd66 (f x) (f y)
  · refine mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left ?_ n0) s0.le
    linarith [a1 (f x) (f y) r, mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 (topEquivFin r)) d0]
  · refine mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left ?_ n0) s0.le
    linarith [a1 (f x) (f y) r, mul_le_mul_of_nonneg_right (k1A r tendstoGtAtTop r1).1 d0]
  · exact fin (by linarith [a2 (f x) (f y) r, mul_le_mul_of_nonneg_right (k1A r tendstoGtAtTop r1).2 d0])
  · have := (H (.inr (f x, f y, k r)) (.inr (f x, f y, k r'))).trans (le_of_eq (h.rangeEqAdd4 (by
      simp only [hk]; gcongr) (topEquivFin r') ..))
    rw [h.valEqZero35] at this
    exact fin (by linarith [mul_le_mul_of_nonneg_right (k1A r tendstoGtAtTop r1).2 d0,
      mul_le_mul_of_nonneg_right (k1A r' (tendstoGtAtTop.trans l) l').1 d0])
  · exact fin (by linarith [a4A (f x) (f y) (f x') (f y') r, h.oneBd66 (f x) (f x'),
      mul_le_mul_of_nonneg_right (k1A r tendstoGtAtTop r1).2 (h.valNonneg14 (f x) (f x')),
      mul_le_mul_of_nonneg_right (k1A r tendstoGtAtTop r1).1 (h.valNonneg14 (f y) (f y'))])
/-- 张量度量中有F D≤G D -/
lemma mBd2 {F G:(Y → Y → ℝ) → ℝ} {D} (h:D ∈ closure (Base K Y)) (hF:Continuous F)
    (hG:Continuous G) (H: ∀ D ∈ Base K Y, F D ≤ G D):F D ≤ G D :=
  closure_minimal (s := Base K Y) (t := {D | F D ≤ G D}) (fun _ hD => H _ hD) (isClosed_le hF hG) h
/-- 化简得D x z≤D x y+D y z -/
lemma addBd133 {D} (h:D ∈ closure (Base K Y)) (x y z):D x z ≤ D x y+D y z :=
  mBd2 (F := fun D => D x z) (G := fun D => D x y+D y z) h (by fun_prop) (by fun_prop) (by
    rintro _ ⟨V, _, _, _, φ, s, f, h, s0, rfl⟩
    simp only [← mul_add]; exact mul_le_mul_of_nonneg_left (h.triA ..) s0.le)
end MulSec
end

/- Q.M59716 -/
section
namespace valSr.M
open Filter Topology Set
variable {S: ∀ Y:Type, (Y → Y → ℝ) → Prop} (I:SelfComm S) {Y:Type} {d:Y → Y → ℝ} {N:ℝ × ℝ → ℝ}
include I
/-- 化简得N (u+v)≤N u+N v -/
lemma mat2.add (h:mat2 S N) (u v):N (u+v) ≤ N u+N v := by simpa using I.triA h.1 (u+v) v 0
/-- 化简得N (-v)=N v -/
lemma mat2.exAlgClos (h:mat2 S N) (v):N (-v) = N v := by simpa using I.comm h.1 0 v
end valSr.M
namespace valSr
open MulSec Filter Topology
variable (K:Type) [Field K]
/-- 要求D∈closure (Base K Y) -/
def Spec (Y:Type) (D:Y → Y → ℝ):Prop := D ∈ closure (Base K Y)
/-- 化简得M.SelfComm (Spec K) -/
theorem spec7:M.SelfComm (Spec K) where
  self {Y _} h x := closure_minimal (t := {D:Y → Y → ℝ | D x x = 0}) (by
    rintro _ ⟨V, _, _, _, φ, s, f, h, s0, rfl⟩; simp [h.valEqZero35])
    (isClosed_eq (by fun_prop) (by fun_prop)) h
  comm {Y _} h x y := closure_minimal (t := {D:Y → Y → ℝ | D x y = D y x}) (by
    rintro _ ⟨V, _, _, _, φ, s, f, h, s0, rfl⟩; simp [orCommEq (f x)])
    (isClosed_eq (by fun_prop) (by fun_prop)) h
  triA := addBd133
  pull h g := map_mem_closure (f := fun D x y => D (g x) (g y)) (by fun_prop) h (by
    rintro _ ⟨V, _, _, _, φ, s, f, h, s0, rfl⟩; exact ⟨V, _, _, ‹_›, φ, s, f ∘ g, h, s0, rfl⟩)
  scale h t t0 := map_mem_closure (f := fun D x y => t*D x y) (by fun_prop) h (by
    rintro _ ⟨V, _, _, _, φ, s, f, h, s0, rfl⟩
    exact ⟨V, _, _, ‹_›, φ, t*s, f, h, by positivity, by simp [mul_assoc]⟩)
  lim F _ e he ht := isClosed_closure.mem_of_tendsto (f := e) (b := F) (tendsto_pi_nhds.2 fun x =>
    tendsto_pi_nhds.2 fun y => ht x y) (.of_forall he)
  addLeMax2 h a c b b' e e' := ⟨_, fun m v hvAux => (addLeMax2 (K := K) m v hvAux).imp fun l H =>
    mBd2 (F := fun d => l*d a c+m*d b e)
      (G := fun d => (d a b+d a c+d a e+d a b'+d a e') +
      max (l*(d a b+d b b'+d b' c)+m*d b' e+(v+1)*d b b')
        (l*(d a e+d e e'+d e' c)+m*d b e'-v*d e e')) h (by fun_prop) (by fun_prop) (by
      rintro _ ⟨V, _, _, _, φ, s, f, h, s0, rfl⟩
      simp only [← mul_add s, mul_left_comm _ s, ← mul_sub s, ← mul_max_of_nonneg _ _ s0.le]
      exact mul_le_mul_of_nonneg_left (H V φ h ..) s0.le)⟩
  sat {Y D} h := by
    obtain ⟨E, h1, h2, h3⟩ := tMem4 (s := Base K Y ×ˢ Set.Ioi (0:ℝ)) (a := (D, 0))
      (t := {t:((Y → Y → ℝ) × ℝ) × (Y ⊕ Y × Y × ℝ → Y ⊕ Y × Y × ℝ → ℝ) |
      t.2 ∈ closure (Base K _) ∧ (∀ u v, t.2 (.inl u) (.inl v) = t.1.1 u v) ∧
      ∀ r, 0 ≤ r → r ≤ 1 → ∀ x y, t.2 (.inl x) (.inr (x, y, r)) ≤ r*t.1.1 x y ∧
      t.2 (.inr (x, y, r)) (.inl y) ≤ (1-r)*t.1.1 x y+t.1.2 ∧ (∀ r', r ≤ r' → r' ≤ 1 →
        t.2 (.inr (x, y, r)) (.inr (x, y, r')) ≤ (r'-r)*t.1.1 x y+t.1.2) ∧ ∀ x' y',
        t.2 (.inr (x, y, r)) (.inr (x', y', r)) ≤ (1-r)*t.1.1 x x'+r*t.1.1 y y'+t.1.2})
      (by (simp only [Set.ofPred_and, Set.ofPred_forall]; repeat' first | exact isClosed_closure.preimage continuous_snd | exact isClosed_le (by fun_prop) (by fun_prop) | exact isClosed_eq (by fun_prop) (by fun_prop) | apply IsClosed.inter | refine isClosed_iInter fun _ => ?_)) (fun z w D => D.1 (z.elim id (·.1)) (z.elim id (·.2.1)) +
        D.1 (z.elim id (·.1)) (w.elim id (·.1))+D.1 (w.elim id (·.1)) (w.elim id (·.2.1)))
      (fun _ _ => by fun_prop) (fun D h => by
        obtain ⟨E, h1, h2, h3, h4⟩ := Base.inrBd h.1 h.2
        refine ⟨E, ⟨subset_closure h1, h2, h4⟩, fun z w => ?_⟩
        have := Base.valLePow h1 (fun z => .inl (z.elim id (·.1))) z w
        have b: ∀ z:Y ⊕ Y × Y × ℝ, E (.inl (z.elim id (·.1))) z ≤
            D.1 (z.elim id (·.1)) (z.elim id (·.2.1)) := by
          rintro (z | z); exacts [(h2 ..).le, h3 ..]
        exact ⟨this.1, this.2.trans (add_le_add_three (b z) (h2 ..).le (b w))⟩)
      (by rw [closure_prod_eq]; exact ⟨h, by simp⟩)
    simp only [add_zero] at h1 h2 h3
    have cm: ∀ x y, E x y = E y x := fun x y => closure_minimal (t := {D:_ → _ → ℝ | D x y = D y x}) (by
      rintro _ ⟨V, _, _, _, φ, s, f, h, s0, rfl⟩; simp [orCommEq (f x)])
      (isClosed_eq (by fun_prop) (by fun_prop)) h1
    refine ⟨_, E, .inl, fun x y r => .inr (x, y, r), h1, h2, fun x y r hr => ?_, fun x y r hr r' hr' => ?_,
      fun x y x' y' r hr => (h3 r hr.1 hr.2 x y).2.2.2 x' y'⟩
    · obtain ⟨a, b, c⟩ := h3 r hr.1 hr.2 x y
      have := addBd133 h1 (.inl x) (.inr (x, y, r)) (.inl y)
      rw [h2] at this
      rw [M.IsPrTrdeg, h2]; exact ⟨by linarith, by linarith⟩
    · rcases le_total r r' with k | k
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 k)]; exact (h3 r hr.1 hr.2 x y).2.2.1 r' k hr'.2
      · rw [cm, abs_of_nonneg (sub_nonneg.2 k)]; exact (h3 r' hr'.1 hr'.2 x y).2.2.1 r k hr.2
end valSr
end

/- Q.M96161 -/
section
namespace valSr
open Finset MvPolynomial
open scoped Polynomial
open Classical
noncomputable section
variable {R C D G K:Type} [CommRing R] [Fintype C] [Fintype D] [AddCommMonoid G] [Field K]
/-- 把函数写成有限支撑形式 -/
def finAdj (J:C → ℕ):C →₀ ℕ := Finsupp.equivFunOnFinite.symm J
/-- 用求和定义degNeEval -/
def degNeEval (v:C → R):MvPolynomial C R := ∑ c, monomial (Finsupp.single c 1) (v c)
/-- 用系数定义matA9 -/
def matA9 (M:C → C → R) (I J:C → ℕ):R := (∏ c, degNeEval (M c)^I c).coeff (finAdj J)
/-- 对s归纳证归纳证求和保持ρ -/
lemma matA9.rel {ρ:G → R → R → Prop} (h0: ∀ d, ρ d 0 0) (h1:ρ 0 1 1)
    (ha: ∀ d p p' q q', ρ d p p' → ρ d q q' → ρ d (p+q) (p'+q'))
    (hm: ∀ d e p p' q q', ρ d p p' → ρ e q q' → ρ (d+e) (p*q) (p'*q')) (u w:C → G) {M M':C → C → R}
    (h: ∀ c c', ρ (u c+w c') (M c c') (M' c c')) (I J) :
    ρ (∑ c, I c • u c + ∑ c, J c • w c) (matA9 M I J) (matA9 M' I J) := by
  have hs: ∀ {ι:Type} (s:Finset ι) d (f g:ι → R), (∀ i ∈ s, ρ d (f i) (g i)) →
      ρ d (∑ i ∈ s, f i) (∑ i ∈ s, g i) := fun s d f g H => by
    induction s using Finset.induction_on with
    | empty => exact h0 d
    | insert a s q ih =>
      rw [sum_insert q, sum_insert q]; exact ha _ _ _ _ _ (H a (by simp)) (ih fun i hi => H i (by simp [hi]))
  let σ:G → MvPolynomial C R → MvPolynomial C R → Prop := fun d F F' =>
    ∀ J:C →₀ ℕ, ρ (d + ∑ c, J c • w c) (F.coeff J) (F'.coeff J)
  have s1:σ 0 1 1 := fun J => by
    rw [coeff_one]; split_ifs with q
    exacts [by subst q; simpa, h0 _]
  have smA: ∀ {d e F F' E E'}, σ d F F' → σ e E E' → σ (d+e) (F*E) (F'*E') := fun a b J => by
    rw [coeff_mul, coeff_mul]
    refine hs _ _ _ _ fun p hp => ?_
    convert hm _ _ _ _ _ _ (a p.1) (b p.2) using 1
    simp only [← mem_antidiagonal.1 hp, Finsupp.add_apply, add_smul, sum_add_distrib]; abel
  have sl: ∀ c n, σ (n • u c) (degNeEval (M c)^n) (degNeEval (M' c)^n) := fun c n => by
    induction n with
    | zero => simpa using s1
    | succ n ih =>
      rw [pow_succ, pow_succ, succ_nsmul]
      refine smA ih fun J => ?_
      simp only [degNeEval, coeff_sum, coeff_monomial]
      refine hs _ _ _ _ fun p _ => ?_
      split_ifs with q
      exacts [by subst q; simpa [Finsupp.single_apply] using h c p, h0 _]
  have: ∀ s:Finset C, σ (∑ c ∈ s, I c • u c) (∏ c ∈ s, degNeEval (M c)^I c) (∏ c ∈ s, degNeEval (M' c)^I c) :=
    fun s => by
      induction s using Finset.induction_on with
      | empty => exact s1
      | insert a s q ih => rw [sum_insert q, prod_insert q, prod_insert q]; exact smA (sl a _) ih
  exact this univ (finAdj J)
/-- 将重标号展开为求和 -/
lemma renameEqMonomial {E:Type} (e:C → E) (v:C → R) :
    rename e (degNeEval v) = ∑ c, monomial (Finsupp.single (e c) 1) (v c) := by simp [degNeEval, rename_monomial]
/-- 逐项，将matA9值化为matA9 M I J -/
lemma matA9.isomorphic2 (e:C ≃ C) (M:C → C → R) (I J) :
    matA9 (fun c c' => M (e c) (e c')) (I ∘ e) (J ∘ e) = matA9 M I J := by
  rw [matA9, ← coeff_rename_mapDomain e e.injective, matA9, map_prod, ← e.prod_comp fun c => degNeEval (M c)^I c]
  refine congrArg₂ (fun (p:MvPolynomial C R) m => p.coeff m) ?_ ?_
  · exact prod_congr rfl fun c _ => by rw [map_pow, renameEqMonomial, degNeEval, ← e.sum_comp fun c' => monomial _ (M _ c')]; rfl
  · ext c; simp [finAdj]
/-- 由同余性求matA9的值 -/
lemma matA9.cardLeFac [DecidableEq C] (e:C ≃ C) (I J):matA9 (fun c c' => if c' = e c then (1:R) else 0) I J = if I = J ∘ e then 1 else 0 := by
  simp only [matA9, degNeEval, apply_ite (monomial _), map_zero, sum_ite_eq', mem_univ, ite_true, monomial_pow, one_pow,
    ← monomial_sum_one, coeff_monomial]
  congr 1
  rw [Finsupp.ext_iff, e.surjective.forall]
  simp [finAdj, Finsupp.single_apply, funext_iff]
/-- 对p归纳，把系数化为积 -/
lemma renameEqMul (J:Bool × C → ℕ) (p q:MvPolynomial C R) :
    (rename (false, ·) p*rename (true, ·) q).coeff (finAdj J) =
      p.coeff (finAdj fun c => J (false, c))*q.coeff (finAdj fun c => J (true, c)) := by
  induction p using MvPolynomial.induction_on' with
  | add _ _ a b => simp [add_mul, a, b]
  | monomial s a =>
  induction q using MvPolynomial.induction_on' with
  | add _ _ a b => simp only [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, a, b]
  | monomial t b =>
  simp only [rename_monomial, monomial_mul_monomial, coeff_monomial, ite_zero_mul_ite_zero]
  congr 1
  have i: ∀ (s:C →₀ ℕ) (x:Bool) c, s.mapDomain (x, ·) (x, c) = s c := fun s x c =>
    Finsupp.mapDomain_apply_of_injective (Prod.mk_right_injective x) ..
  have j: ∀ (s:C →₀ ℕ) (x y:Bool) c, x ≠ y → s.mapDomain (x, ·) (y, c) = 0 := fun s x y c h =>
    Finsupp.mapDomain_of_notMem_range _ _ (by simp [h])
  simp [finAdj, DFunLike.ext_iff, i, j]
/-- 用求和定义wt -/
def wt {n:ℕ} (S:Fin n → ℕ):ℕ := ∑ r, S r*(2*r+1)
/-- 将range (m+1)代入Fintype.piFinset -/
def powInj {n:ℕ} (m:ℕ):Finset (Fin n → ℕ) := Fintype.piFinset fun _ => range (m+1)
/-- 多项式估算得S∈powInj m -/
lemma degIff {n m} {S:Fin n → ℕ} (h:wt S ≤ m):S ∈ powInj m := Fintype.mem_piFinset.2 fun r =>
  mem_range.2 (by have := single_le_sum (f := fun r => S r*(2*r+1)) (by simp) (mem_univ r)
                  unfold wt at h; nlinarith)
/-- 用条件集定义asLeRk -/
def asLeRk (n j:ℕ):Finset ((Fin n → ℕ) × (Fin n → ℕ)) := {p ∈ powInj j ×ˢ powInj j | wt p.1+wt p.2 ≤ j}
/-- 选取α实现系数等式 -/
lemma matEqSum23 {n:ℕ} (N:C → C → K[X]) (A B:C → Fin n → K[X]) (j:ℕ) :
    ∃ α β:(C → ℕ) → (C → ℕ) → asLeRk n j × Fin (j+1) → K, ∀ I J:Bool × C → ℕ,
    (matA9 (fun c c':Bool × C => if c.1 = c'.1 then N c.2 c'.2 else ∑ r, A c.2 r * .X^(2*r.1+1)*B c'.2 r)
      I J).coeff j = ∑ i, α (fun c => I (false, c)) (fun c => J (false, c)) i *
        β (fun c => I (true, c)) (fun c => J (true, c)) i := by
  let F:(C → ℕ) → MvPolynomial (Fin n) (MvPolynomial C K[X]) := fun I =>
    ∏ c, (.C (degNeEval (N c)) + ∑ r, .C (.C (A c r))*X r)^I c
  let u:(Fin n → ℕ) → MvPolynomial C K[X] := fun S => ∏ r, degNeEval (B · r)^S r
  let Φ := fun I J S S' => ((F I).coeff (finAdj S)*u S').coeff (finAdj J)
  refine ⟨fun I J i => (.X^(wt i.1.1.1+wt i.1.1.2)*Φ I J i.1.1.1 i.1.1.2).coeff i.2,
    fun I J i => (Φ I J i.1.1.2 i.1.1.1).coeff (j-i.2), fun I J => ?_⟩
  have e: ∀ s, ∏ c, degNeEval (fun c':Bool × C => if s = c'.1 then N c c'.2 else
      ∑ r, A c r * .X^(2*r.1+1)*B c'.2 r)^I (s, c) = ∑ S ∈ (F fun c => I (s, c)).support.map
      Finsupp.equivFunOnFinite.toEmbedding,
      rename (s, ·) ((F fun c => I (s, c)).coeff (finAdj S))*(.C (.X^wt S)*rename (!s, ·) (u S)) := fun s => by
    have := eval₂_eq' (rename (s, ·):_ →ₐ[K[X]] _).toRingHom
      (fun r:Fin n => .C (.X^(2*r.1+1))*rename (!s, ·) (degNeEval (B · r))) (F fun c => I (s, c))
    refine Eq.trans ?_ (this.trans ?_)
    · simp only [F, eval₂_prod, eval₂_pow, eval₂_add, eval₂_sum, eval₂_mul, eval₂_C, eval₂_X]
      refine prod_congr rfl fun c _ => congrArg (· ^ _) ?_
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, renameEqMonomial, rename_C, mul_sum, C_mul_monomial]
      rw [sum_comm, degNeEval, Fintype.sum_prod_type]
      cases s <;> simp [mul_assoc, add_comm]
    · rw [sum_map]
      refine sum_congr rfl fun S _ => ?_
      simp [finAdj, u, wt, mul_pow, prod_mul_distrib, ← pow_mul, prod_pow_eq_pow_sum, mul_comm]
  rw [matA9, Fintype.prod_prod_type, Fintype.prod_bool, mul_comm, e, e, sum_mul_sum, ← sum_product', coeff_sum,
    Polynomial.finsetSum_coeff, Fintype.sum_prod_type]
  refine Eq.trans ?_ ((sum_coe_sort (asLeRk n j) fun p => (.X^(wt p.1+wt p.2)*Φ (fun c => I (false, c))
    (fun c => J (false, c)) p.1 p.2*Φ (fun c => I (true, c)) (fun c => J (true, c)) p.2 p.1).coeff j).symm.trans (sum_congr rfl fun p _ => ?_))
  swap
  · rw [Polynomial.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range]
  refine (sum_congr rfl fun p _ => ?_).trans (sum_congr_of_eq_on_inter (fun p _ h => ?_) (fun p _ h => ?_)
    fun _ _ _ => rfl)
  · rw [mul_assoc (_^_), ← renameEqMul, ← coeff_C_mul]
    refine congrArg (fun t : MvPolynomial (Bool × C) K[X] => (t.coeff (finAdj J)).coeff j) ?_
    simp only [pow_add, map_mul, Bool.not_true, Bool.not_false]; ring
  · rw [mul_assoc, Polynomial.coeff_X_pow_mul', ite_eq_right fun q => h (mem_filter.2 ⟨mem_product.2
      ⟨degIff (by omega), degIff (by omega)⟩, q⟩)]
  · simp only [mem_product, mem_map_equiv, mem_support_iff, not_and_or, not_not] at h
    rcases h with h | h <;> simp [Φ, finAdj, h]
/-- 逐分支定义H -/
def H:ℕ → ℕ → K[X]
  | _, 0 => 0
  | 0, b+1 => (if b = 0 then 1 else 0) - .X^2*H 0 b
  | r+1, b+1 => H r (b+1)+H r b - .X^2*H (r+1) b
/-- 归纳时用2*b控制次数 -/
lemma natSucc (r b:ℕ):(H (K := K) r (b+1)).natDegree ≤ 2*b := by
  induction r generalizing b with
  | zero => induction b with
    | zero => simp [H]
    | succ b i => rw [H, ite_eq_right b.succ_ne_zero]; compute_degree; omega
  | succ r j => induction b with
    | zero => simpa [H] using j 0
    | succ b i => rw [H]; have := j b; have := j (b+1); compute_degree; omega
/-- 对n归纳证(.X:K[X])^n整除差 -/
lemma powDvdRange2 (n a b:ℕ):(.X:K[X])^n ∣ (if a = b then .X^(2*a+1) else 0) -
    ∑ r ∈ range n, (1 - .X^2)*H r (a+1) * .X^(2*r+1)*H r (b+1) := by
  have k: ∀ n a b, ∑ r ∈ range n, (1 - .X^2)*H r (a+1) * .X^(2*r+1)*H (K := K) r (b+1) =
      .X^2 * ∑ r ∈ range n, (1 - .X^2)*H r a * .X^(2*r+1)*H r b +
      .X*(if a = 0 then 1 else 0)*(if b = 0 then 1 else 0) - .X^n*(.X^(n+1) *
      (H n (a+1) + .X^2*H n a)*(H n (b+1) + .X^2*H n b)) := fun n a b => by
    induction n with
    | zero => simp only [H, sum_range_zero]; ring
    | succ n i => rw [sum_range_succ, sum_range_succ, i, H, H]; ring
  induction a generalizing b with
  | zero => rw [k]; cases b <;> simp [H]
  | succ a i =>
    rw [k]
    rcases b with _ | b
    · simp [H]
    obtain ⟨c, hc⟩ := i b
    rw [← sub_add]
    refine dvd_add ⟨.X^2*c, ?_⟩ (dvd_mul_right ..)
    rw [mul_left_comm, ← hc]; by_cases q:a = b <;> simp [q]; ring
/-- 用条件集定义idlInc -/
def idlInc (n m l:ℕ):Finset (Fin n → ℕ) := {S ∈ powInj m | wt S = m ∧ ∑ r, S r = l}
/-- 要求存在n实现T x y等式 -/
def sr54 {X:Type} (j:ℕ) (T:X → X → K):Prop :=
  ∃ (n:ℕ) (α β:X → asLeRk n j × Fin (j+1) → K), ∀ x y, T x y = ∑ i, α x i*β y i
/-- 选取函数Ψ满足sr54 -/
theorem mvPGtBit (K:Type) [Field K] (n m l n' m' l':ℕ): ∃ Ψ:ℕ → (idlInc n m l × idlInc n m l) × idlInc n' m' l' × idlInc n' m' l' →
    (idlInc n m l × idlInc n m l) × idlInc n' m' l' × idlInc n' m' l' → K,
    (∀ x y, ∑ j ∈ range (4*(m+m')+1), Ψ j x y = if x = y then 1 else 0) ∧ ∀ j ≤ 4*(m+m'),
    sr54 j (Ψ j) ∧ sr54 (4*(m+m')-j) fun x y:_ × _ => Ψ j (x.1, y.2) (y.1, x.2) := by
  let u:Fin n ⊕ Fin n' → ℕ := Sum.elim (2 * · + 1) (2 * · + 2)
  let w:Fin n ⊕ Fin n' → ℕ := Sum.elim (2 * · + 1) (2 * ·)
  let signE:Fin n ⊕ Fin n' → Fin n ⊕ Fin n' → K[X] := Sum.elim
    (fun a => Sum.elim (fun c => if a = c then .X^(2*a.1+1) else 0) fun b => .X^(2*a.1+1)*H a (b+1))
    fun b => Sum.elim (fun a => (1 - .X^2)*H a (b+1) * .X^(2*a.1+1))
      fun d => if b = d then .X^(2*b.1+1) else 0
  have fd: ∀ p q, (signE p q).natDegree ≤ u p+w q := by
    rintro (p | p) (q | q) <;> simp only [signE, u, w, Sum.elim_inl, Sum.elim_inr]
    · split_ifs <;> simp
    · have := natSucc (K := K) p q; compute_degree; omega
    · have := natSucc (K := K) q p; compute_degree; omega
    · split_ifs <;> simp; omega
  let M:Bool × (Fin n ⊕ Fin n') → Bool × (Fin n ⊕ Fin n') → K[X] := fun c c' => if c.1 = c'.1 then
    if c.2.isRight = c'.2.isRight then 0 else (signE c.2 c'.2).reflect (u c.2+w c'.2) else signE c.2 c'.2
  have ch: ∀ j, ∃ (k:ℕ) (α β:_ → _ → asLeRk k j × Fin (j+1) → K), ∀ I J, (matA9 M I J).coeff j =
      ∑ i, α (fun c => I (false, c)) (fun c => J (false, c)) i *
        β (fun c => I (true, c)) (fun c => J (true, c)) i := fun j => by
    obtain ⟨α, β, h⟩ := matEqSum23 (n := n+(j+1)) (fun c c' => if c.isRight = c'.isRight then 0 else
      (signE c c').reflect (u c+w c')) (Sum.elim (fun a r => if r = a.castAdd _ then 1 else 0)
      fun b r => (1 - .X^2)*H r (b+1)) (Sum.elim (fun a r => if r = a.castAdd _ then 1 else 0)
      fun b r => H r (b+1)) j
    refine ⟨_, α, β, fun I J => Eq.trans ?_ (h I J)⟩
    rw [← sub_eq_zero, ← Polynomial.coeff_sub]
    refine Polynomial.X_pow_dvd_iff.1 (matA9.rel (ρ := fun (_:ℕ) p q => (.X:K[X])^(n+(j+1)) ∣ p-q) (by simp)
      (by simp) (fun _ p p' q q' a b => by convert dvd_add a b using 1; ring) (fun _ _ p p' q q' a b => by
        convert dvd_add (a.mul_right q) (b.mul_left p') using 1; ring) 0 0 ?_ I J) _ (by omega)
    rintro ⟨s, p⟩ ⟨t, q⟩
    simp only [M]; by_cases e:s = t
    · simp [e]
    simp only [e, ite_false]
    rcases p with p | p <;> rcases q with q | q
    · by_cases e:p = q <;> simp [signE, e, eq_comm (a := q)]
    · simp [signE]
    · simp [signE]
    · simpa only [signE, Sum.elim_inr, sum_range, Fin.ext_iff] using powDvdRange2 (n+(j+1)) p q
  let I := fun (t:Bool) (x y:(idlInc n m l × idlInc n m l) × idlInc n' m' l' × idlInc n' m' l') (c:Bool × (Fin n ⊕ Fin n')) =>
    let z := cond c.1 y x
    Sum.elim (cond (c.1 == t) z.1.1.1 z.1.2.1) (cond (c.1 == t) z.2.1.1 z.2.2.1) c.2
  have hc: ∀ {n m l} (x:idlInc n m l), ∑ r, x.1 r*(2*r+1) = m ∧ ∑ r, x.1 r = l := fun x => (mem_filter.1 x.2).2
  let e:Bool × (Fin n ⊕ Fin n') ≃ _ := Function.Involutive.toPerm (fun c => (xor c.1 c.2.isRight, c.2))
    fun c => by simp
  have he: ∀ c, e c = (xor c.1 c.2.isRight, c.2) := fun _ => rfl
  have ratFuncEqTop: ∀ x y, (matA9 M (I false x y) (I true x y)).natDegree ≤ 4*(m+m') ∧
      matA9 M (I false x y ∘ e) (I true x y ∘ e) = (matA9 M (I false x y) (I true x y)).reflect (4*(m+m')) :=
    fun x y => by
      have := matA9.rel (ρ := fun d (p q:K[X]) => p.natDegree ≤ d ∧ q = p.reflect d) (by simp) (by simp)
        (fun _ p p' q q' a b => ⟨(p.natDegree_add_le q).trans (max_le a.1 b.1), by simp [a.2, b.2]⟩)
        (fun _ _ p p' q q' a b => ⟨Polynomial.natDegree_mul_le.trans (add_le_add a.1 b.1), by
          rw [a.2, b.2, Polynomial.reflect_mul _ _ a.1 b.1]⟩) (u ·.2) (w ·.2) (M := M)
        (M' := fun c c' => M (e c) (e c')) (by
          have := fun p q => Polynomial.natDegree_reflect_le.trans (max_le le_rfl (fd p q))
          have k: ∀ p q, p.isRight = q.isRight → (signE p q).reflect (u p+w q) = signE p q := by
            rintro (p | p) (q | q) <;> simp [signE, u, w] <;> split_ifs with h <;> simp [h]
            congr 1; omega
          rintro ⟨_ | _, p | p⟩ ⟨_ | _, q | q⟩ <;> simp [M, he, fd, this, Polynomial.reflect_reflect] <;>
            exact (k _ _ (by rfl)).symm)
        (I false x y) (I true x y)
      rw [← matA9.isomorphic2 e M (_ ∘ e)]
      convert this using 3
      any_goals ext; simp [he]
      all_goals
        have := hc x.2.1; have := hc x.2.2; have := hc y.2.1; have := hc y.2.2
        simp [Fintype.sum_prod_type, I, u, w, (hc _).1]
        simp only [mul_add, sum_add_distrib, ← sum_mul] at *; omega
  refine ⟨fun j x y => (matA9 M (I false x y) (I true x y)).coeff j, fun x y => ?_, fun j hj => ⟨?_, ?_⟩⟩
  · let f:Bool × (Fin n ⊕ Fin n') ≃ _ := Function.Involutive.toPerm (fun c => (!c.1, c.2)) fun c => by simp
    have hf: ∀ c, f c = (!c.1, c.2) := fun _ => rfl
    have := (matA9.rel (ρ := fun (d:ℤ) (p q:K[X]) => (d < 0 → p.eval 1 = 0 ∧ q.eval 1 = 0) ∧
      (d = 0 → p.eval 1 = q.eval 1)) (by simp) (by simp) (by simp +contextual) (fun d e p p' q q' a b => by
        simp only [Polynomial.eval_mul]; rcases lt_trichotomy d 0 with k | k | k <;> grind)
      (fun c => cond c.2.isRight (-1) 0) (fun c => cond c.2.isRight 1 0) (M := M)
      (M' := fun c c' => if c' = f c then 1 else 0) (by
        have := invertibleOne (α := K)
        have := fun p q => (Polynomial.eval₂_reflect_eq_zero_iff (.id K) 1 _ _ (fd (.inr p) (.inl q))).2
          (by simp [signE])
        simp only [invOf_one', Polynomial.eval₂_id] at this
        rintro ⟨_ | _, p | p⟩ ⟨_ | _, q | q⟩ <;> simp [M, hf, this] <;> simp [signE] <;> by_cases h:p = q <;>
          simp [h, eq_comm (a := q)]) (I false x y) (I true x y)).2 (by
        simp [Fintype.sum_prod_type, I, ← Nat.cast_sum, (hc _).2])
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (ratFuncEqTop x y).1), matA9.cardLeFac, apply_ite (Polynomial.eval 1)] at this
    simp only [one_pow, mul_one, Polynomial.eval_one, Polynomial.eval_zero] at this
    rw [this]; congr 1
    refine propext ⟨fun e => ?_, by rintro rfl; ext ⟨_ | _, _⟩ <;> rfl⟩
    ext c
    exacts [congrFun e (false, .inl c), (congrFun e (true, .inl c)).symm, congrFun e (false, .inr c),
      (congrFun e (true, .inr c)).symm]
  · obtain ⟨k, α, β, h⟩ := ch j
    exact ⟨k, fun x => α (fun c => I false x x (false, c)) fun c => I true x x (false, c),
      fun x => β (fun c => I false x x (true, c)) fun c => I true x x (true, c), fun x y => h ..⟩
  · obtain ⟨k, α, β, h⟩ := ch (4*(m+m')-j)
    refine ⟨k, fun x => α (fun c => I false x x (e (false, c))) fun c => I true x x (e (false, c)),
      fun x => β (fun c => I false x x (e (true, c))) fun c => I true x x (e (true, c)), fun x y => ?_⟩
    have := h (I false (x.1, y.2) (y.1, x.2) ∘ e) (I true (x.1, y.2) (y.1, x.2) ∘ e)
    rw [(ratFuncEqTop ..).2, Polynomial.coeff_reflect, Polynomial.revAt_le (by omega), Nat.sub_sub_self hj] at this
    refine this.trans (sum_congr rfl fun i _ => ?_)
    congr 2 <;> ext (c | c) <;> rfl
end
end valSr
end

/- Q.M17382 -/
section
namespace Comp
open Finset Classical
open W (F)
/-- 按条件分段定义adjTop -/
noncomputable def adjTop (p:Prop):F := if p then 1 else 0
/-- 分类得adjTop (a=1)=a -/
lemma indep5 (a:F):adjTop (a = 1) = a := by
  have: ∀ a:F, a ≠ 1 → 0 = a := by decide
  unfold adjTop; split_ifs with h
  exacts [h.symm, this a h]
/-- 要求存在i实现f x等式 -/
def CompH {ι:Type} (f:(ι → F) → F):Prop := ∃ i φ, ∀ x, f x = (φ:F → F) (x i)
variable {ι κ:Type} {s s':ℕ} {Φ Ψ:(ι → F) → F}
/-- 构造CompH所需见证 -/
lemma CompH.exHt (i:ι):CompH fun x => x i := ⟨i, id, fun _ => rfl⟩
/-- 构造CompH所需见证 -/
lemma CompH.const [Nonempty ι] (c:F):CompH fun _:ι → F => c := ⟨Classical.arbitrary ι, fun _ => c, fun _ => rfl⟩
/-- 由同余性传递CompH条件 -/
lemma CompH.map (h:CompH Φ) (ψ:F → F):CompH fun x => ψ (Φ x) :=
  let ⟨i, φ, e⟩ := h; ⟨i, ψ ∘ φ, fun x => congrArg ψ (e x)⟩
/-- 构造CompH所需见证 -/
lemma CompH.suppAlg (h:CompH Φ) (r:ι → κ):CompH fun x:κ → F => Φ fun i => x (r i) :=
  let ⟨i, φ, e⟩ := h; ⟨r i, φ, fun _ => e _⟩
/-- 分类传递CompH条件 -/
lemma CompH.diteTrueFalseGt {p:Prop} {dp:Decidable p} {f:p → (ι → F) → F} {g: ¬ p → (ι → F) → F} (hf: ∀ h, CompH (f h))
    (hg: ∀ h, CompH (g h)):CompH fun x => if h:p then f h x else g h x := by
  by_cases h:p <;> simp only [h, dite_true, dite_false]
  exacts [hf _, hg _]
/-- 用有限函数等价编码 -/
def fldNorm {n:ℕ} (a:Fin n → F):ℕ := finFunctionFinEquiv (m := 2) a
/-- 张量度量中有fldNorm a<2^n -/
lemma powLt {n} (a:Fin n → F):fldNorm a < 2^n := Fin.is_lt _
/-- 将fldNorm a展开为求和 -/
lemma sumE {n} (a:Fin n → F):fldNorm a = ∑ i, (a i).val*2^(i:ℕ) := rfl
/-- 用外延性证fldNorm为单射 -/
lemma injA {n}:Function.Injective (fldNorm (n := n)) := fun _ _ h => finFunctionFinEquiv.injective (Fin.ext h)
end Comp
end

/- Q.M82482 -/
section
namespace Comp
open Finset Classical
open W (F)
variable {T s s':ℕ} {Var:Type}
/-- 为fldNorm选取逆向函数 -/
noncomputable def valLeOne (n k:ℕ):Fin n → F := Function.invFun fldNorm k
/-- 化简得fldNorm (valLeOne n k)=k -/
lemma kId {n k} (h:k < 2^n):fldNorm (valLeOne n k) = k :=
  Function.invFun_eq ⟨finFunctionFinEquiv.symm ⟨k, h⟩, by simp [fldNorm]⟩
variable {l:ℕ} {K:Type}
/-- 用外延性估计基数的上界 -/
lemma injectiveGt {q j:ℕ} (S:Finset ℕ) (hS: ∀ a ∈ S, ∀ c ∈ S, ∀ b, a ≤ b → b ≤ c → b ∈ S) :
    #{p ∈ S | p % q = j}*q ≤ #S+q := by
  rcases S.eq_empty_or_nonempty with rfl | h
  · simp
  have := card_le_card_of_injOn (s := {p ∈ S | p % q = j} ×ˢ range q) (t := S ∪ Ioc (S.max' h) (S.max' h+q))
    (fun x => x.1+x.2) (fun x hx => by
      obtain ⟨h1, h2⟩ := mem_product.1 hx
      have := S.le_max' _ (mem_filter.1 h1).1
      have := mem_range.1 h2
      beta_reduce
      refine mem_union.2 (or_iff_not_imp_right.2 fun h3 => hS _ (mem_filter.1 h1).1 _ (S.max'_mem h) _ (by omega) ?_)
      rw [mem_Ioc] at h3; omega) fun x hx y hy (e:x.1+x.2 = y.1+y.2) => by
      obtain ⟨h1, h2⟩ := mem_product.1 hx
      obtain ⟨h3, h4⟩ := mem_product.1 hy
      have:x.2 = y.2 := Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel
        ((mem_filter.1 h1).2.trans (mem_filter.1 h3).2.symm) (congrArg (· % q) e)) (mem_range.1 h2) (mem_range.1 h4)
      exact Prod.ext (by omega) this
  simpa using this.trans (card_union_le _ _)
end Comp
end

/- P.M12669 -/
section
open Finset
namespace APF.FlatR.ProdVars
variable {Q A:Type} [Fintype Q] [DecidableEq Q] [Fintype A]
/-- 将A化为积 -/
theorem updateEqCard4 (q:Q) (f:(Q → A) → ℝ) :
    ∑ z:Q → A, ∑ a, f (Function.update z q a) = Fintype.card A * ∑ z, f z := by
  have inv:Function.Involutive fun p:(Q → A) × A => (Function.update p.1 q p.2, p.1 q) := fun p => by simp
  rw [← Fintype.sum_prod_type', ← inv.bijective.sum_comp, Fintype.sum_prod_type]
  simp [mul_sum]
/-- 用基数控制和式 -/
theorem sumLeCard9 (subMemL:Q → ℕ) (P:Q → (Q → A) → ℝ) {c:ℝ} (hc:0 ≤ c) (h0: ∀ q z, 0 ≤ P q z)
    (hDepPos_3: ∀ q q' z a, q' ≠ q → subMemL q ≤ subMemL q' → P q (Function.update z q' a) = P q z)
    (hsum: ∀ q z, ∑ a, P q (Function.update z q a) ≤ c): ∑ z, ∏ q, P q z ≤ c^Fintype.card Q := by
  have key: ∀ s:Finset Q, (Fintype.card A:ℝ) ^ #s * ∑ z, ∏ q ∈ s, P q z ≤
      c ^ #s*Fintype.card (Q → A) := fun s => by
    induction s using Finset.induction_on_max_value subMemL with
    | empty => simp
    | insert q s hq hmax ih =>
      have step:(Fintype.card A:ℝ) * ∑ z, ∏ q' ∈ insert q s, P q' z ≤ c * ∑ z, ∏ q' ∈ s, P q' z := by
        rw [← updateEqCard4 q, mul_sum]
        refine sum_le_sum fun z _ => ?_
        have hrestA (a:A): ∏ q' ∈ s, P q' (Function.update z q a) = ∏ q' ∈ s, P q' z :=
          prod_congr rfl fun q' hq' => hDepPos_3 q' q z a (ne_of_mem_of_not_mem hq' hq).symm (hmax q' hq')
        simp only [prod_insert hq, hrestA, ← sum_mul]
        exact mul_le_mul_of_nonneg_right (hsum q z) (prod_nonneg fun _ _ => h0 _ _)
      rw [card_insert_of_notMem hq, pow_succ, pow_succ', mul_assoc, mul_assoc]
      refine (mul_le_mul_of_nonneg_left step (by positivity)).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left ih hc
  rcases isEmpty_or_nonempty (Q → A) with _ | _
  · simpa using pow_nonneg hc _
  have hpos:(0:ℝ) < Fintype.card (Q → A) := by exact_mod_cast Fintype.card_pos
  have := key univ
  rw [card_univ, ← Nat.cast_pow, ← Fintype.card_fun, mul_comm] at this
  exact le_of_mul_le_mul_right this hpos
end APF.FlatR.ProdVars
end
