import Conjectures.Goldbach.FfsumOdd.DoubleRows
import Conjectures.Goldbach.FfsumOdd.GateRatios
import Conjectures.Goldbach.FfsumOdd.DirectionMean
import Conjectures.Goldbach.FfsumOdd.RegularData

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.CriticalDuoCollect in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section CriticalSeedThin

/-!
# 任意单位种子的短缺集合

用有限种子集代替由固定目标和单个分母得到的互异种子。
先在每个有限余数及高位窗口内控制短缺种子的数量，
此步不涉及同一种子对应的双行条目数。
-/

namespace OddGoldbach.Critical

open Finset Polynomial
open scoped Classical
noncomputable section

open Critical FqMonicThree.Jet FqMonicThree.RayApprox

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E B I M : Poly}
  {j h a H U r : ℕ} {D : ι → ℕ}

/-- 给定种子集和窗口中样本量不足的种子。 -/
def seedThin (B E : Poly) (T : Finset (AdjoinRoot E)ˣ)
    (D : ι → ℕ) (a h H U : ℕ) (u : BoxData I j) : Finset (AdjoinRoot E)ˣ :=
  T.filter fun z =>
    2*H*multiCount B E D a h u z.val <
      U*𝓺^(h-j-I.natDegree-E.natDegree)*(unitSlots D (E*I)).card

/-- 每个单位种子对应不同的双射线类。 -/
theorem seedThin_bound (T : Finset (AdjoinRoot E)ˣ) (he : E.Monic) (hb : B.Monic) (hm : M.Monic)
    (hd : E ∣ B) (hi : IsCoprime E (M^𝓹))
    (hs : ∀ x ∈ slots D, Squarefree (slotProduct x))
    (hc : ∀ x ∈ slots D, IsCoprime (slotProduct x) (E*M^𝓹) →
      IsCoprime (slotProduct x) (B*M^𝓹))
    (hp : ∀ i, 0 < D i) (hr : (∑ i, D i) = r)
    (hh : j+B.natDegree+(M^𝓹).natDegree+(𝓹-1)*r ≤ h)
    (u : BoxData (M^𝓹) j)
    (hg : ∀ v : BoxData (M^𝓹) j,
      U*𝓺^(h+r-j-(M^𝓹).natDegree) ≤ H*(sampleIn B a (h+r) v).card) :
    (seedThin B E T D a h H U u).card * (U*(unitSlots D (E*M^𝓹)).card)^2 ≤
      (2*H)^2 * ((E*M^𝓹).natDegree+j+2)^(2*Fintype.card ι)*𝓺^r*
        𝓺^(E.natDegree+(M^𝓹).natDegree+j) := by
  let _ := residueUnitsFintype E he
  let _ := residueUnitsFintype (M^𝓹) (hm.pow _)
  let G := DoubleRay E (M^𝓹) j
  let W := 𝓺^(h+r-j-(M^𝓹).natDegree-E.natDegree)
  have h₀ := natDegree_le_of_dvd hd hb.ne_zero
  have ht : j+(M^𝓹).natDegree+E.natDegree ≤ h+r := by omega
  have hu := tooSmall_score (he.mul (hm.pow 𝓹)) (splitRay E (M^𝓹) j) (split_onto hi j)
    D hp (show 0 < W by unfold W; positivity) _
    (sampleScore_le he (hm.pow 𝓹) hi ht B a u) (score_average he hd ht u hg)
  rw [hr,← Nat.card_eq_fintype_card (α := G)] at hu
  refine le_trans (Nat.mul_le_mul_right _ ?_) (hu.trans
    (Nat.mul_le_mul_left _ (doubleRay_le he (hm.pow 𝓹) j)))
  apply card_le_card_of_injOn (fun z => rootRay E (M^𝓹) j z)
  · intro z hJ
    have hlt := (mem_filter.mp hJ).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (multi_score hb hm hd hs hc hr hh
      z u a)) ?_
    have ht' : W = 𝓺^(h-j-(M^𝓹).natDegree-E.natDegree)*𝓺^r := by
      unfold W
      rw [← pow_add]
      congr 1
      omega
    rw [ht']
    convert Nat.mul_lt_mul_of_pos_right hlt (by positivity : 0 < 𝓺^r) using 1 <;> ring
  · intro z _ z' _ he'
    exact congrArg Prod.fst he'

end
end OddGoldbach.Critical

end CriticalSeedThin

section CriticalSeedRare

/-!
# 任意种子集中的双行短缺

以双射线上的任意单位种子为输入。先在一个高位及模数窗口内估计，
再合并所有窗口，最后对辅助素方向作一次关联计数。
输入的种子集合仅用于限制求和范围，不要求其中每个种子恰好出现一次。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Pick

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
    {u v s r h j i a H U y : ℕ} {B E F J I P M : Poly}

/-- 存在某组有限及高位数字使计数不足的种子。 -/
def seedShort (B E I : Poly) (T : Finset (AdjoinRoot E)ˣ) (D : ι → ℕ)
    (a h j H U : ℕ) : Finset (AdjoinRoot E)ˣ :=
  T.filter fun z => ∃ b : BoxData I j, z ∈ seedThin B E T D a h H U b

/-- 不与分母相交的辅助素方向上登记短缺种子。 -/
def seedList (E I : Poly) (T : Finset (AdjoinRoot E)ˣ) (D : ι → ℕ)
    (a h j H U : ℕ) (P : Poly) : Finset (AdjoinRoot E)ˣ :=
  if IsCoprime P E then seedShort (E*P) E I T D a h j H U else ∅

/-- 一定比例的辅助方向发生短缺的种子。 -/
def seedRare (E I : Poly) (T : Finset (AdjoinRoot E)ˣ) (D : ι → ℕ)
    (a h j H U s : ℕ) : Finset (AdjoinRoot E)ˣ :=
  exceptions T (primes s) (seedList E I T D a h j H U)

/-- 对先固定判定过程的任意筛集合展开成员条件。 -/
theorem filter_detect {α : Type*} {T : Finset α} {x : α} {P : α → Prop}
    {d : DecidablePred P} : x ∈ @Finset.filter _ P d T ↔ x ∈ T ∧ P x := by
  let _ : DecidablePred P := d
  exact mem_filter

/-- 在普通参数化中登记的异常，必被种子级异常检测捕捉。 -/
theorem seed_rare_of_rare {T : Finset (AdjoinRoot E)ˣ} (hz : rowSeed E F J ∈ T)
    (hr : J ∈ rare E F I D a h j H U u s) :
    rowSeed E F J ∈ seedRare E I T D a h j H U s := by
  refine mem_filter.mpr ⟨hz,(mem_filter.mp hr).2.trans_le (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro P hp
  obtain ⟨hp,hf⟩ := filter_detect.mp hp
  refine filter_detect.mpr ⟨hp,?_⟩
  unfold failList at hf
  split at hf
  · rw [seedList,ite_eq_left ‹IsCoprime P E›]
    obtain ⟨b,hb⟩ := (mem_shortage.mp hf).2
    exact mem_filter.mpr ⟨hz,b,mem_filter.mpr ⟨hz,(mem_filter.mp hb).2⟩⟩
  exact False.elim (notMem_empty _ hf)

variable (p : Panel D u v s r h j i H U y)
include p

/-- 每个固定辅助素方向和固定窗口的短缺种子总数。 -/
theorem seed_few_thin (hnarrow : v+32*U ≤ u+r) (T : Finset (AdjoinRoot E)ˣ) (he : monicAt v E) (hr : rough y E) (hm : M.Monic)
    (hi : (M^𝓹).natDegree=i) (hp : P ∈ primes s)
    (hg : supply (E*P) (M^𝓹) a (h+r) j H U) (b : BoxData (M^𝓹) j) :
    (seedThin (E*P) E T D a h H U b).card * 𝓺^(16*U) ≤ 𝓺^u := by
  have ht : monicAt i (M^𝓹) := ⟨hm.pow _,hi⟩
  have h₀ := mem_primes.mp hp
  have hf : monicAt (v+s) (E*P) := monicAt_mul he ⟨h₀.1,h₀.2.2⟩
  have hh := seedThin_bound T he.1 hf.1 hm (dvd_mul_right E P)
    (rough_small hr ht.1 (hi.le.trans p.small))
    (fun _ hx => disjoint_square p.distinct hx _)
    (fun _ hx hc => by
      rw [IsCoprime.mul_right_iff] at hc
      exact (hc.1.mul_right (p.prime_coprime hp hx)).mul_right hc.2)
    (fun k => (Nat.zero_le y).trans_lt (p.lower k)) p.length
    (h := h) (by rw [hf.2,hi]; exact p.space) b hg
  rw [natDegree_mul he.1.ne_zero ht.1.ne_zero,he.2,hi,add_assoc v i j,add_comm i j] at hh
  exact Pick.sparse p.scale p.large (by rw [show v+(j+i) = v+i+j by omega]; exact p.rayCost)
    p.labels hnarrow (p.unit_floor he hr ht) hh

/-- 合并全部数字窗口。 -/
theorem seed_few (hnarrow : v+32*U ≤ u+r) (T : Finset (AdjoinRoot E)ˣ) (he : monicAt v E) (hr : rough y E) (hm : M.Monic)
    (hi : (M^𝓹).natDegree=i) (hp : P ∈ primes s)
    (hg : supply (E*P) (M^𝓹) a (h+r) j H U) :
    (seedShort (E*P) E (M^𝓹) T D a h j H U).card * 𝓺^(15*U) ≤ 𝓺^u := by
  have hh := digits_card (hm.pow 𝓹) j
  rw [hi] at hh
  have ht : Finite (BoxData (M^𝓹) j) := (Nat.card_pos_iff.mp (by rw [hh]; positivity)).2
  let _ := Fintype.ofFinite (BoxData (M^𝓹) j)
  have H₀ : Fintype.card (BoxData (M^𝓹) j) ≤ 𝓺^U := by
    rw [← Nat.card_eq_fintype_card,hh]
    exact Nat.pow_le_pow_right order_pos p.labels
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_))
    (sparse_union _ H₀ (seed_few_thin p hnarrow T he hr hm hi hp hg))
  intro J hJ
  obtain ⟨b,hb⟩ := (filter_detect.mp hJ).2
  exact mem_biUnion.mpr ⟨b,mem_univ _,hb⟩

/-- 对所有可用素方向作关联计数。 -/
theorem seed_rare_cost (hnarrow : v+32*U ≤ u+r) (T : Finset (AdjoinRoot E)ˣ) (he : monicAt v E) (hr : rough y E)
    (hm : M.Monic) (hi : (M^𝓹).natDegree=i) (hg : goodSupply E (M^𝓹) a s h r j H U) :
    (seedRare E (M^𝓹) T D a h j H U s).card * 𝓺^(14*U) ≤ 𝓺^u := by
  have hp := p.big
  have ht : 0 < (primes s).card := by
    have hf := primes_floor s (by omega)
    by_contra! hx
    rw [Nat.eq_zero_of_le_zero hx,mul_zero] at hf
    exact (by positivity : 0 < 𝓺^s).not_ge hf
  refine exception_cost p.scale ht fun P hP => ?_
  by_cases hc : IsCoprime P E
  · rw [seedList,ite_eq_left hc]
    exact seed_few p hnarrow T he hr hm hi hP (hg P hP hc)
  · simp [seedList,hc]

end
end OddGoldbach.Critical

end CriticalSeedRare

section CriticalDuoCode

/-!
# 一般碰撞的整除编码

对两个碰撞条目只记 D,E,M、另一素因子及差商。给定这些数据后，
除长因子 J 外的所有数据均可恢复，且交叉乘积差与 J 无关。
只需记录 J 是该非零交叉乘积差的首一因子，即获得一致的次指数重数界。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {p q p' q' : Duo} {F : Poly} {v u w r n : ℕ}

/-- 不同于原始条目对的五元多项式数据。 -/
abbrev DuoWitness := Poly × Poly × Poly × Poly × Poly

/-- 遗忘长因子后保留的五个数据。 -/
def duoCode (x : Duo × Duo) : DuoWitness := (x.1.D,x.1.E,x.1.M,x.2.E,x.1.step x.2)

/-- 数据可取值的有限集合。 -/
def duoBox (v u : ℕ) : Finset DuoWitness :=
  monics v ×ˢ monics v ×ˢ monics u ×ˢ monics v ×ˢ vectors (u-v)

/-- 有效参数长度确保代码空间的总量不超过全部外部参数的总量。 -/
theorem duoBox_card (hv : v ≤ u) (hw : u ≤ w) :
    (duoBox v u).card ≤ 𝓺^(2*v+u+w) := by
  simp only [duoBox,card_product,card_monics,card_vectors,← pow_add]
  exact Nat.pow_le_pow_right order_pos (by omega)

/-- 碰撞条目的代码位于规定窗口。 -/
theorem Duo.Match.code (h : p.Match q F v u w) (hv : v ≤ u) :
    duoCode (p,q) ∈ duoBox v u :=
  mem_product.mpr ⟨(mem_filter.mp h.fst.primeD).1,mem_product.mpr
    ⟨(mem_filter.mp h.fst.primeE).1,mem_product.mpr
      ⟨h.fst.short,mem_product.mpr ⟨(mem_filter.mp h.snd.primeE).1,h.step_mem hv⟩⟩⟩⟩

/-- 由相同代码恢复未显式记录的第二短因子。 -/
theorem Duo.Match.decode (h : p.Match q F v u w) (h' : p'.Match q' F v u w)
    (he : duoCode (p,q) = duoCode (p',q')) :
    p.D = p'.D ∧ p.E = p'.E ∧ p.M = p'.M ∧ q.D = q'.D ∧ q.E = q'.E ∧ q.M = q'.M := by
  simp only [duoCode,Prod.mk.injEq] at he
  obtain ⟨hd,he,hm,hq,hs⟩ := he
  refine ⟨hd,he,hm,h.sameD.symm.trans (hd.trans h'.sameD),hq,?_⟩
  have hh := h.step_mul
  rw [hd,hs,hm,h'.step_mul] at hh
  exact sub_left_inj.mp hh.symm

/-- 每个代码上的交叉乘积差固定。 -/
theorem Duo.Match.code_cross (h : p.Match q F v u w) (h' : p'.Match q' F v u w)
    (he : duoCode (p,q) = duoCode (p',q')) :
    p.cross q = p'.cross q' := by
  obtain ⟨hd,he,hm,hd',he',hm'⟩ := h.decode h' he
  unfold cross A
  rw [hd,he,hm,hd',he',hm']

/-- 每个代码上的长因子可以唯一恢复条目对。 -/
theorem Duo.Match.code_unique (h : p.Match q F v u w) (h' : p'.Match q' F v u w)
    (he : duoCode (p,q) = duoCode (p',q')) (hj : p.J = p'.J) :
    (p,q) = (p',q') := by
  obtain ⟨hd,he,hm,hd',he',hm'⟩ := h.decode h' he
  exact Prod.ext (Duo.equal hd hj he hm)
    (Duo.equal hd' (h.sameJ.symm.trans (hj.trans h'.sameJ)) he' hm')

/-- 交叉乘积差不为零时，给定代码的有序碰撞数是次指数的。 -/
theorem code_count {S : Finset (Duo × Duo)}
    (hs : ∀ x ∈ S, x.1.Match x.2 F v u w ∧ x.1.cross x.2 ≠ 0)
    {x : Duo × Duo} (hx : x ∈ S) (r : ℕ) (hn : 2*v+u ≤ n) :
    (S.filter fun y => duoCode y = duoCode x).card ≤ divisorLoss r n := by
  let T := S.filter fun y => duoCode y = duoCode x
  let f (y : Duo × Duo) := y.1.J
  have hi : Set.InjOn f T := by
    intro y hy z hz he
    obtain ⟨hy,hey⟩ := mem_filter.mp hy
    obtain ⟨hz,hez⟩ := mem_filter.mp hz
    exact (hs y hy).1.code_unique (hs z hz).1 (hey.trans hez.symm) he
  change T.card ≤ _
  rw [← card_image_of_injOn hi]
  apply divisor_count r n _ (hs x hx).2 ((hs x hx).1.cross_degree.trans hn)
  intro J hJ
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hJ
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  have h := (hs y hy).1
  rw [← h.code_cross (hs x hx).1 he]
  exact ⟨(mem_monics.mp h.fst.long).1,h.long_dvd⟩

end
end OddGoldbach.Critical

end CriticalDuoCode

section CriticalDuoCollision

/-!
# 双行单位种子的二阶矩上界

对交叉乘积差是否为零分别计数。前者用一个素因子的选择数界，
后者用任意非零多项式的首一因子数上界。此处只需次指数损失，
故不必进一步细分最大公因子的次数。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {F : Poly} {v u w r n : ℕ} {S : Finset Duo}

/-- 交叉乘积差非零的有序碰撞计数。 -/
theorem ordinary_count (h : ∀ p ∈ S, p.Clean F v u w) (hv : v ≤ u) (hw : u ≤ w)
    (r : ℕ) (hn : 2*v+u ≤ n) :
    ((matchesAt S (fun p => p.mark F)).filter fun x => ¬x.1.cross x.2 = 0).card ≤
      𝓺^(2*v+u+w)*divisorLoss r n := by
  let T := (matchesAt S (fun p => p.mark F)).filter fun x => ¬x.1.cross x.2 = 0
  have hs (x) (hx : x ∈ T) : x.1.Match x.2 F v u w ∧ x.1.cross x.2 ≠ 0 :=
    ⟨match_mem h (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  apply le_trans _ (Nat.mul_le_mul_right _ (duoBox_card hv hw))
  exact fiber_count duoCode (fun x hx => (hs x hx).1.code hv)
    (fun x hx => code_count hs hx r hn)

/-- 双行单位种子碰撞的原始有序对数。 -/
theorem duo_collision (h : ∀ p ∈ S, p.Clean F v u w) (hv : v ≤ u) (hw : u ≤ w)
    (r : ℕ) (hn : 2*v+u ≤ n) :
    (matchesAt S (fun p => p.mark F)).card ≤
      𝓺^(2*v+u+w)*(v+u+divisorLoss r n) := by
  rw [← card_filter_add_card_filter_not (s := matchesAt S (fun p => p.mark F))
    (fun x => x.1.cross x.2 = 0),mul_add]
  exact Nat.add_le_add (special_count h) (ordinary_count h hv hw r hn)

/-- 只含少量单位种子的条目子集必然很小。 -/
theorem duo_transfer {a b : ℕ} (h : ∀ p ∈ S, p.Clean F v u w)
    (hv : v ≤ u) (hw : u ≤ w) (hn : 2*v+u ≤ n)
    (hc : (S.image (fun p => p.mark F)).card * 𝓺^(2*a+b) ≤ 𝓺^(2*v+u+w))
    (hl : v+u+divisorLoss r n ≤ 𝓺^b) :
    S.card * 𝓺^a ≤ 𝓺^(2*v+u+w) := by
  let N := 𝓺^(2*v+u+w)
  let M := (S.image (fun p => p.mark F)).card
  have hm : S.card^2 ≤ M*(N*𝓺^b) :=
    (matchesAt_cs S (fun p => p.mark F)).trans
      (Nat.mul_le_mul_left _ ((duo_collision h hv hw r hn).trans (Nat.mul_le_mul_left _ hl)))
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow,← pow_mul,mul_comm a 2]
  exact (Nat.mul_le_mul_right _ hm).trans (calc
    _ = M*𝓺^(2*a+b)*N := by rw [pow_add]; ring
    _ ≤ N*N := Nat.mul_le_mul_right _ hc
    _ = _ := (sq _).symm)

end
end OddGoldbach.Critical

end CriticalDuoCollision

section CriticalDuoRare

/-!
# 双行样本的异常单位种子

固定 D,J 后，样本短缺之判定只依赖单位类，不依赖选来表示该类的
E,M 或分子差。先估计不同单位类的数目，再以碰撞界恢复真实行数。
由于允许先选任意双行子集，额外的行准入条件无需再作独立性假设。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Pick

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
    {u v w s r h j i a H U y n g : ℕ} {F I M : Poly} {S : Finset Duo}

/-- 恢复碰撞标签内的分母分解。 -/
def splitKey (z : Poly × Poly × Poly) : Poly × Poly := (z.1,z.2.1)

/-- 双行的可用性，以第一分母作为单位种子的分母。 -/
def Duo.missed (p : Duo) (F I : Poly) (D : ι → ℕ) (a h j H U u s : ℕ) : Prop :=
  p.A ∈ rare p.B (p.target F) I D a h j H U u s

/-- 固定分母时可直接选择同一套多项式代表。 -/
theorem Duo.label (p : Duo) (F : Poly) {B : Poly} (he : p.B = B) :
    (p.mark F).2.2 = seedLift B (rowSeed B (p.target F) p.A) := by
  subst B
  rfl

/-- 保留相同分解的条目恰有相同的第二分母。 -/
theorem splitKey_same {q k : Duo} (h : splitKey (k.mark F) = splitKey (q.mark F)) :
    k.B = q.B := by
  change (k.D,k.J) = (q.D,q.J) at h
  obtain ⟨hd,hj⟩ := Prod.mk.inj h
  rw [Duo.B,Duo.B,hd,hj]

variable (p : Panel D (v+u) (v+w) s r h j i H U y)
include p

set_option maxHeartbeats 480000 in
/-- 对固定分母的每个分解，短缺的碰撞标签数很小。 -/
theorem rare_split (hnarrow : v+w+32*U ≤ v+u+r) (hm : M.Monic) (hi : (M^𝓹).natDegree = i)
    (hs : ∀ q ∈ S, q.Clean F v u w) (hr : ∀ q ∈ S, rough y q.B)
    (hg : ∀ q ∈ S, goodSupply q.B (M^𝓹) a s h r j H U)
    (hc : ∀ q ∈ S, q.missed F (M^𝓹) D a h j H U (v+u) s)
    (x : Poly × Poly) :
    ((S.image fun q => q.mark F).filter fun z => splitKey z = x).card *
      𝓺^(14*U) ≤ 𝓺^(v+u) := by
  let W := (S.image fun q => q.mark F).filter fun z => splitKey z = x
  rcases W.eq_empty_or_nonempty with he|he
  · change W.card * _ ≤ _
    rw [he,card_empty,zero_mul]
    exact Nat.zero_le _
  obtain ⟨z,hz⟩ := he
  obtain ⟨hz,hzx⟩ := mem_filter.mp hz
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
  let T := S.image fun k => rowSeed q.B (k.target F) k.A
  let V := seedRare q.B (M^𝓹) T D a h j H U s
  apply le_trans _ (seed_rare_cost p hnarrow T (hs q hq).base (hr q hq) hm hi (hg q hq))
  apply Nat.mul_le_mul_right
  apply le_trans _ (card_image_le (s := V) (f := seedLift q.B))
  apply card_le_card_of_injOn (fun z => z.2.2)
  · intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    have he : k.B = q.B := splitKey_same (F := F) (hz'.trans hzx.symm)
    have hbad := hc k hk
    unfold Duo.missed at hbad
    rw [he] at hbad
    have hkin : rowSeed q.B (k.target F) k.A ∈ T := mem_image_of_mem
      (fun k : Duo => rowSeed q.B (k.target F) k.A) hk
    have hkin' : rowSeed q.B (k.target F) k.A ∈ V := seed_rare_of_rare hkin hbad
    exact mem_image.mpr ⟨rowSeed q.B (k.target F) k.A,hkin',(k.label F he).symm⟩
  · intro z hz z' hz' he
    have h₀ := (mem_filter.mp hz).2.trans (mem_filter.mp hz').2.symm
    unfold splitKey at h₀
    obtain ⟨hd,hj⟩ := Prod.mk.inj h₀
    exact Prod.ext hd (Prod.ext hj he)

/-- 汇总所有分母的带序分解。 -/
theorem rare_marks (hnarrow : v+w+32*U ≤ v+u+r) (hm : M.Monic) (hi : (M^𝓹).natDegree = i)
    (hs : ∀ q ∈ S, q.Clean F v u w) (hr : ∀ q ∈ S, rough y q.B)
    (hg : ∀ q ∈ S, goodSupply q.B (M^𝓹) a s h r j H U)
    (hc : ∀ q ∈ S, q.missed F (M^𝓹) D a h j H U (v+u) s) :
    (S.image fun q => q.mark F).card * 𝓺^(14*U) ≤ 𝓺^(2*v+u+w) := by
  let T := monics v ×ˢ monics w
  have hh : Set.MapsTo splitKey (S.image fun q => q.mark F) T := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨(mem_filter.mp (hs q hq).primeD).1,(hs q hq).long⟩
  rw [card_eq_sum_card_fiberwise hh,sum_mul]
  refine (sum_le_sum fun x _ => rare_split p hnarrow hm hi hs hr hg hc x).trans_eq ?_
  rw [sum_const,smul_eq_mul,show T.card = 𝓺^(v+w) by simp only [T,card_product,card_monics,pow_add],
    ← pow_add]
  congr 1
  omega

/-- 在次指数因子预算内，除去全部异常行的代价。 -/
theorem duo_rare (hnarrow : v+w+32*U ≤ v+u+r) (hm : M.Monic) (hi : (M^𝓹).natDegree = i)
    (hs : ∀ q ∈ S, q.Clean F v u w) (hr : ∀ q ∈ S, rough y q.B)
    (hg : ∀ q ∈ S, goodSupply q.B (M^𝓹) a s h r j H U)
    (hv : v ≤ u) (hw : u ≤ w) (hn : 2*v+u ≤ n)
    (hl : v+u+divisorLoss g n ≤ 𝓺^(4*U)) :
    (S.filter fun q => q.missed F (M^𝓹) D a h j H U (v+u) s).card *
      𝓺^(5*U) ≤ 𝓺^(2*v+u+w) := by
  refine duo_transfer (fun q hq => hs q (mem_filter.mp hq).1) hv hw hn ?_ hl
  rw [show 2*(5*U)+4*U = 14*U by omega]
  exact rare_marks p hnarrow hm hi (fun q hq => hs q (mem_filter.mp hq).1)
    (fun q hq => hr q (mem_filter.mp hq).1)
    (fun q hq => hg q (mem_filter.mp hq).1) (fun _ hq => (mem_filter.mp hq).2)

end
end OddGoldbach.Critical

end CriticalDuoRare

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.CriticalDuoCollect in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section CriticalTriModel

/-!
# 三侧筛的局部概率参数

每枚至少二次的素因子只禁至多三个剩余类，失败概率不超过三分之一。
一次素因子在未被完全覆盖时只禁至多两个类。
统一使用普通欧拉积的四次方作为生存概率下界。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Sieve SuperPolyChar2.Part52JointBinBound
open SuperPolyChar2.Part52DyadicModel

variable {U : Tests} {P : Poly} {y d : ℕ}

/-- 筛失败概率。 -/
def triProb (U : Tests) (P : Poly) := freq P (U P)

/-- 局部概率非负。 -/
theorem triProb_nonneg (U : Tests) (P : Poly) : 0 ≤ triProb U P := by
  unfold triProb freq
  positivity

/-- 以每枚素因子至多三个剩余类计。 -/
theorem TriLive.three (h : TriLive y U) (hp : P ∈ primeSet y) :
    triProb U P ≤ 3/(𝓺:ℝ)^P.natDegree := by
  unfold triProb freq
  exact div_le_div_of_nonneg_right (by exact_mod_cast (h _ hp).1) (by positivity)

/-- 剩余的局部概率严格为正。 -/
theorem TriLive.positive (h : TriLive y U) (hp : P ∈ primeSet y) :
    0 < 1-triProb U P := by
  rw [sub_pos,triProb,freq,div_lt_iff₀ (by positivity),one_mul]
  exact_mod_cast (h _ hp).2

/-- 去掉一次素因子后可使用半数上界。 -/
theorem TriLive.half (h : TriLive y U) (hp : P ∈ larger y) : triProb U P ≤ 1/2 := by
  have hn := norm_of_extra_real (extra_primes hp).2.2.1
  apply (h.three (mem_sdiff.mp hp).1).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hn]

/-- 每个二进分块上的局部失败概率总和至多三。 -/
theorem tri_band (y j : ℕ) :
    ∑ P ∈ bin tinyProduct y j, 3/(𝓺:ℝ)^P.natDegree ≤ 3 := by
  have hh (P) (hp : P ∈ bin tinyProduct y j) :
      3/(𝓺:ℝ)^P.natDegree = 3/2 * badProb 1 P := by
    have hn : ¬P ∣ (1:Poly) := fun h => (band_info hp).2.1.not_isUnit (isUnit_of_dvd_one h)
    rw [badProb,ite_eq_right hn]
    ring
  rw [sum_congr rfl hh,← mul_sum]
  linarith only [band_prob 1 y j]

/-- The fourth-power lower bound holds above the first layer. -/
theorem TriLive.local_floor (h : TriLive y U) (hp : P ∈ primeSet y)
    (hd : 1 < P.natDegree) : (1-normRecip P)^4 ≤ 1-triProb U P := by
  have hl := norm_of_extra_real (lt_of_le_of_lt tiny_le hd)
  have hw : normRecip P ≤ 1/9 := by
    rw [normRecip,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hl]
  have hu : triProb U P ≤ 3*normRecip P := by
    rw [normRecip,mul_one_div]
    exact h.three hp
  have hs := recip_pos P
  have ha := mul_nonneg hs.le (by linarith : 0 ≤ 1-6*normRecip P)
  have hb := mul_nonneg (pow_nonneg hs.le 3) (by linarith : 0 ≤ 4-normRecip P)
  linarith only [ha,hb,hu]

theorem TriLive.mass_pos (h : TriLive y U) : 0 < triMass y U :=
  prod_pos fun _ hp => h.positive hp

/-- For instance at norm five, avoiding three classes need not leave
the fourth power of the one-class probability. Account separately for
all first-degree places using just one surviving residue at each. -/
def firstLayer : ℝ := ∏ P ∈ primeSet 1, normRecip P

theorem firstLayer_pos : 0 < firstLayer := prod_pos fun P _ => recip_pos P

theorem TriLive.one_class (h : TriLive y U) (hp : P ∈ primeSet y) :
    normRecip P ≤ 1-triProb U P := by
  rw [le_sub_iff_add_le,normRecip,triProb,freq,← add_div,
    div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast (show 1+(U P).ncard ≤ 𝓺^P.natDegree by have := (h _ hp).2; omega)

theorem TriLive.mass_floor (h : TriLive y U) (hy : 1 ≤ y) :
    firstLayer * (euler y)^4 ≤ triMass y U := by
  rw [euler,← prod_pow,triMass]
  have he := union_sdiff_of_subset (primeSet_mono hy)
  rw [← he,prod_union sdiff_disjoint.symm,prod_union sdiff_disjoint.symm,← mul_assoc]
  have h₁ : (∏ P ∈ primeSet 1, (1-normRecip P)^4) ≤ 1 := by
    rw [prod_pow]
    exact pow_le_one₀ (euler_pos 1).le (euler_le_one 1)
  have h₂ := fun (P) (hp : P ∈ primeSet y \ primeSet 1) =>
    h.local_floor (mem_sdiff.mp hp).1 (extra_primes hp).2.2.1
  exact mul_le_mul
    ((mul_le_of_le_one_right firstLayer_pos.le h₁).trans
      (prod_le_prod₀ (fun P _ => (recip_pos P).le)
        fun P hp => h.one_class (primeSet_mono hy hp)))
    (prod_le_prod₀ (fun _ _ => Even.pow_nonneg (by decide : Even 4) _) h₂)
    (prod_nonneg fun _ _ => Even.pow_nonneg (by decide : Even 4) _)
    (prod_nonneg fun _ hp => (h.positive (primeSet_mono hy hp)).le)

theorem TriLive.lower (h : TriLive y U) (hd : d ≤ y) : TriLive d U :=
  fun _ hp => h _ (primeSet_mono hd hp)

def triReserve := firstLayer*(euler 1)^4

theorem triReserve_pos : 0 < triReserve := mul_pos firstLayer_pos (pow_pos (euler_pos _) _)

theorem TriLive.poly (h : TriLive y U) (hy : 1 ≤ y) :
    triReserve ≤ (y:ℝ)^4 * triMass y U := by
  refine le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (euler_pos _).le (euler_floor hy) 4) firstLayer_pos.le) ?_
  rw [mul_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.mass_floor hy) (by positivity)

end
end OddGoldbach.Critical

end CriticalTriModel

section CriticalTriSieve

/-!
# 任意部分三侧筛的带权上界

只测试给定的素因子子集。其余素因子在分块中保留，但赋予零失败概率。
用普通 CRT 给出无权联合矩，用频带的正交性给出平方能量联合矩。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Sieve SuperPolyChar2.Part52JointBinBound
open SuperPolyChar2.Part52DyadicModel

variable {Ω : Type*} {S : Finset Poly} {z m k : ℕ} {U : Tests}

/-- 剔除任意多素因子之后的精确筛界。代价只取决于测试模数的次数和。 -/
theorem tri_sub_sieve (k : ℕ) (U : Tests) (hu : TriLive z U) (hs : S ⊆ larger z)
    (T : Finset Ω) (w : Ω → ℝ) (A : Ω → Finset Poly)
    {Z : ℝ} (hZ : 0 ≤ Z) (hw : ∀ x ∈ T, 0 ≤ w x)
    (hex : ∀ D ⊆ S, (∑ P ∈ D, P.natDegree) ≤ 3+4*(k+2)*z →
      joint T w A D = Z * ∏ P ∈ D, triProb U P) :
    |total S T w A - Z * model S (triProb U)| ≤ Z * model S (triProb U) * rate 3 k := by
  let p := triProb U
  let q (P : Poly) : ℝ := if P ∈ S then p P else 0
  have h0 (P : Poly) : 0 ≤ q P := by
    unfold q
    split
    · exact triProb_nonneg _ _
    · exact le_rfl
  have h₁ (P : Poly) : q P ≤ 3/(𝓺:ℝ)^P.natDegree := by
    unfold q
    split
    · exact hu.three (mem_sdiff.mp (hs ‹_›)).1
    · positivity
  have h₂ (P : Poly) : q P ≤ 1/2 := by
    unfold q
    split
    · exact hu.half (hs ‹_›)
    · norm_num
  have ht : total (larger z) T w (fun x => A x ∩ S) = total S T w A := by
    refine sum_congr rfl fun x _ => congrArg (w x * ·) ?_
    have he : Disjoint (A x ∩ S) (larger z) ↔ Disjoint (A x) S := by
      rw [disjoint_left,disjoint_left]
      exact ⟨fun h _ h₁ h₂ => h (mem_inter.mpr ⟨h₁,h₂⟩) (hs h₂),
        fun h _ h₁ _ => h (mem_inter.mp h₁).1 (mem_inter.mp h₁).2⟩
    simp only [clean,he]
    split_ifs <;> rfl
  have hm : model (larger z) q = model S p := by
    unfold model
    rw [← prod_subset hs (f := fun P => 1-q P)
      (by intro P _ hne; simp only [q,ite_eq_right hne,sub_zero])]
    exact prod_congr rfl fun P hP => by simp only [q,ite_eq_left hP]
  -- 使用整组二进分块，截去的事件在每个块上仅会降低概率质量。
  have h := exact_sieve (range (z+1)) (bin tinyProduct z)
    (fun _ _ _ _ h => bins_disjoint _ _ h) k q h0
    (fun _ _ P _ => h₂ P) (by norm_num : (0:ℝ) ≤ 3)
    (fun j _ => (sum_le_sum (fun P _ => h₁ P)).trans (tri_band z j))
    T w (fun x => A x ∩ S) hZ hw
  rw [part_all,ht,hm] at h
  apply h
  intro D hD hc
  apply masked_joint
  intro he
  exact hex D he (cost_large z k D hD hc)

/-- 生存点上仅施加部分大素因子测试所得的上界。 -/
theorem tri_sieve_upper (hu : TriLive z U) (hs : S ⊆ larger z)
    (w : Poly → ℝ) {Z : ℝ} (hZ : 0 ≤ Z) (hw : ∀ x, 0 ≤ w x)
    (hex : ∀ D ⊆ S, (∑ P ∈ D, P.natDegree) ≤ 3+4*(k+2)*z →
      joint (vectors m) w (failures U S) D = Z * ∏ P ∈ D, triProb U P) :
    ∑ x ∈ triSift m z U, w x ≤ Z * (model S (triProb U) * (1+rate 3 k)) := by
  have hh := (abs_le.mp (tri_sub_sieve k U hu hs (vectors m) w (failures U S)
    hZ (fun _ _ => hw _) hex)).2
  refine le_trans (b := total S (vectors m) w (failures U S)) ?_ (by linarith only [hh])
  have he : ∑ x ∈ triSift m z U, w x =
      ∑ x ∈ triSift m z U, w x * clean S (failures U S x) := by
    refine sum_congr rfl fun x hx => ?_
    have hx' : survives U S x := fun _ hp =>
      (mem_filter.mp hx).2 _ (mem_sdiff.mp (hs hp)).1
    rw [clean,ite_eq_left ((survives_iff U S x).mp hx'),mul_one]
  rw [he]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => mul_nonneg (hw x) (by
    unfold clean
    split <;> norm_num)

/-- 联合失败测试在无权情形的精确计数。 -/
theorem tri_joint {D : Finset Poly} (hs : S ⊆ larger z) (hd : D ⊆ S)
    (hm : (∑ P ∈ D, P.natDegree) ≤ m) (U : Tests) :
    joint (vectors m) (fun _ => 1) (failures U S) D = (𝓺:ℝ)^m * ∏ P ∈ D, triProb U P := by
  have hp (P) (hP : P ∈ D) : P.Monic ∧ Irreducible P := by
    have h := extra_primes (hs (hd hP))
    exact ⟨h.1,h.2.1⟩
  let R (x : Poly) := ∀ P ∈ D, AdjoinRoot.mk P x ∈ U P
  let H (x : Poly) : ℝ := if R x then 1 else 0
  have hH : ∑ x ∈ vectors m, H x = ((selected m D U).card:ℝ) := by
    unfold H
    rw [sum_boole]
    rfl
  rw [joint,sum_filter]
  trans ∑ x ∈ vectors m, H x
  · refine sum_congr rfl fun x _ => ?_
    have he : D ⊆ failures U S x ↔ R x :=
      ⟨fun h P hP => (mem_filter.mp (h hP)).2,fun h _ hP =>
        mem_filter.mpr ⟨hd hP,h _ hP⟩⟩
    simp only [H,he]
  exact hH.trans (crt_freq m D hp hm U)

end
end OddGoldbach.Critical

end CriticalTriSieve

section CriticalTriBand

/-!
# 三侧筛上的频带能量

对于秩至多 j 的频带，仅检验次数超过 2j+1 的素因子。
舍去的小素因子至多花费 (2j+1) 的四次方。
对实际生存点数，用相同的估计只去掉一次素因子。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Sieve SuperPolyChar2.Part52JointBinBound

variable {m z l c d k j : ℕ} {T : Finset Frequency} {U : Tests}

/-- 三侧筛的固定截断损失。 -/
def triFactor (k : ℕ) := 1/triReserve * (1+rate 3 k)

/-- 三侧分块筛的误差非负。 -/
theorem tri_rate (k : ℕ) : 0 < rate 3 k := by
  unfold rate
  dsimp
  positivity

/-- 三侧筛固定截断损失为正。 -/
theorem triFactor_pos (k : ℕ) : 0 < triFactor k :=
  mul_pos (div_pos zero_lt_one (triReserve_pos)) (add_pos zero_lt_one (tri_rate k))

/-- 大素因子部分的概率非负。 -/
theorem TriLive.layer_nonneg (h : TriLive z U) (d : ℕ) :
    0 ≤ model (primeSet z \ primeSet d) (triProb U) := by
  apply prod_nonneg
  intro P hP
  exact (h.positive (mem_sdiff.mp hP).1).le

/-- 将概率乘积分解为低次与高次两块。 -/
theorem tri_split (U : Tests) (hz : d ≤ z) :
    triMass z U = triMass d U * model (primeSet z \ primeSet d) (triProb U) := by
  change triMass z U = (∏ P ∈ primeSet d, (1 - triProb U P)) *
    ∏ P ∈ primeSet z \ primeSet d, (1- triProb U P)
  rw [← prod_union sdiff_disjoint.symm,union_sdiff_of_subset (primeSet_mono hz)]
  rfl

/-- 在完整生存概率与大素因子部分之间转化。 -/
theorem TriLive.layer (h : TriLive z U) (hd : 1 ≤ d) (hz : d ≤ z) (k : ℕ) :
    model (primeSet z \ primeSet d) (triProb U) * (1+rate 3 k) ≤
      triMass z U * (d:ℝ)^4 * triFactor k := by
  let M := model (primeSet z \ primeSet d) (triProb U)
  have hm : 0 ≤ M := h.layer_nonneg d
  have hr : 0 ≤ 1+rate 3 k := (add_pos zero_lt_one (tri_rate k)).le
  have hq : 1 ≤ (d:ℝ)^4 * triMass d U * (1/triReserve) := by
    rw [← mul_div_assoc,le_div_iff₀ (triReserve_pos),one_mul,mul_one]
    exact (h.lower hz).poly hd
  rw [tri_split U hz,triFactor]
  calc
    _ ≤ M * (1+rate 3 k) * ((d:ℝ)^4 * triMass d U * (1/triReserve)) :=
      le_mul_of_one_le_right (mul_nonneg hm hr) hq
    _ = _ := by ring

/-- 实际生存样本数不超过模型质量乘固定常数。 -/
theorem tri_card (h : Room m z l c k) (hu : TriLive z U) :
    ((triSift m z U).card:ℝ) ≤ (𝓺:ℝ)^m * triMass z U * triFactor k := by
  have hm : 3+4*(k+2)*z ≤ m := h.budget.trans ((Nat.le_add_right _ _).trans h.length)
  have hs : primeSet z \ primeSet 1 ⊆ larger z :=
    sdiff_subset_sdiff (Subset.refl _) (primeSet_mono tiny_le)
  have hh := tri_sieve_upper (k := k) hu hs
    (fun _ => 1) (show (0:ℝ) ≤ (𝓺:ℝ)^m by positivity) (fun _ => zero_le_one)
    (fun D hd he => tri_joint hs hd (he.trans hm) U)
  rw [sum_const,nsmul_eq_mul,mul_one] at hh
  have hl := hu.layer le_rfl h.positive k
  rw [Nat.cast_one,one_pow,mul_one] at hl
  rw [mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left hl (by positivity))

/-- 舍去小素因子后的实际频带能量。 -/
theorem tri_partial (h : Room m z l c k) (hu : TriLive z U)
    (ht : T ⊆ modes m) (hr : ∀ f ∈ T, probeRank f 1 l c ≤ j)
    (b : Frequency → ℂ) :
    ∑ x ∈ triSift m z U, ‖wave T b x‖^2 ≤
      ((𝓺:ℝ)^m * ∑ f ∈ T, ‖b f‖^2) *
      (model (primeSet z \ primeSet (min z (2*j+1))) (triProb U) * (1+rate 3 k)) := by
  by_cases hz : z ≤ 2*j+1
  · rw [min_eq_left hz,sdiff_self,show (⊥ : Finset Poly) = ∅ from rfl,model,prod_empty,
      one_mul,← energy_wave ht]
    have hsub : triSift m z U ⊆ vectors m := filter_subset _ _
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
      (le_mul_of_one_le_right (sum_nonneg fun _ _ => sq_nonneg _)
        (le_add_of_nonneg_right (tri_rate k).le))
  rw [min_eq_right (le_of_not_ge hz)]
  have hc : 2*j < c := lt_of_lt_of_le (by omega) h.columns
  have hm : l+𝓹*(2*j) ≤ m := le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 𝓹 (by omega)) _) h.length
  have hs : primeSet z \ primeSet (2*j+1) ⊆ larger z :=
    sdiff_subset_sdiff (Subset.refl _) (tiny_subset (by omega))
  apply tri_sieve_upper hu hs _ (by positivity) (fun _ => sq_nonneg _)
  intro D hd he
  apply joint_wave ht hr hc hm hd _ (he.trans h.budget) U b
  intro P hp
  obtain ⟨h₁,h₂,h₃,_⟩ := extra_primes (hd hp)
  exact ⟨h₁,h₂,lt_trans (Nat.lt_succ_self _) h₃⟩

/-- 整个三侧生存集合上的能量上界。 -/
theorem tri_energy (h : Room m z l c k) (hu : TriLive z U)
    (ht : T ⊆ modes m) (hr : ∀ f ∈ T, probeRank f 1 l c ≤ j)
    (b : Frequency → ℂ) :
    ∑ x ∈ triSift m z U, ‖wave T b x‖^2 ≤
      ((𝓺:ℝ)^m * ∑ f ∈ T, ‖b f‖^2) *
      (triMass z U * (2*(j:ℝ)+1)^4 * triFactor k) := by
  apply (tri_partial h hu ht hr b).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hd : 1 ≤ min z (2*j+1) := le_min h.positive (by omega)
  apply (hu.layer hd (min_le_left _ _) k).trans
  have hd' : ((min z (2*j+1) : ℕ):ℝ) ≤ 2*(j:ℝ)+1 := by exact_mod_cast (min_le_right z (2*j+1))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd' _) hu.mass_pos.le)
    (triFactor_pos _).le

end
end OddGoldbach.Critical

end CriticalTriBand

section CriticalTriConcentration

/-!
# 三侧筛上的临界类投影误差

不必把频率划成对数层，直接按每一个秩求和。只要在秩 t 上
有效方向比例不超过 δ(t)²，投影误差便由 (2t+1)²δ(t) 的尾和控制。
频率估计和空间估计各施用一次柯西不等式，故没有额外窗口损失。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open SuperPolyChar2.Part52JointBinBound

variable {m z l c k j : ℕ} {T : Finset Frequency} {I : Poly} {O : Tests}
  {ι : Type*} {U : Finset ι} {Q : ι → Poly} {G : ι → Poly → ℂ}

/-- 两次筛估计合并后所需的代数形式。 -/
theorem tri_band_cs {X Y Z r s t w d N : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) (_hw : 0 ≤ w)
    (hd : 0 ≤ d) (hn : 0 ≤ N)
    (hy : 0 ≤ Y) (hz : 0 ≤ Z) (hc : X^2 ≤ Y*Z)
    (ha : Y ≤ r*s*t) (hb : Z ≤ (r*(d^2*N^2))*(s*w^4*t)) :
    X ≤ r*s*N*t*(w^2*d) := by
  have hh := (mul_le_mul ha hb hz (hy.trans ha))
  apply le_of_sq_le_sq _ (by positivity)
  exact (hc.trans hh).trans_eq (by ring)

/-- 单个频带的筛后绝对值总和。 -/
theorem tri_band_sum {d : ℝ} (hd : 0 ≤ d)
    (h : Room m z l c k) (ho : TriLive z O)
    (ht : T ⊆ modes m) (hr : ∀ f ∈ T, probeRank f 1 l c ≤ j)
    (hg : ∀ a ∈ U, ∀ x ∈ vectors m, ‖G a x‖ ≤ 1)
    (hs : Stable m c U Q G) (hl : ∀ f ∈ T, ((live U Q c f).card:ℝ) ≤ d^2 * U.card) :
    ∑ x ∈ triSift m z O, ‖wave T (combined m U G) x‖ ≤
      (𝓺:ℝ)^m * triMass z O * U.card * triFactor k * ((2*(j:ℝ)+1)^2*d) := by
  let b := combined m U G
  let R := triSift m z O
  have he : ∑ f ∈ T, ‖b f‖^2 ≤ d^2 * (U.card:ℝ)^2 :=
    combined_energy (sq_nonneg _) ht hg hs hl
  have hz : ∑ x ∈ R, ‖wave T b x‖^2 ≤
      ((𝓺:ℝ)^m*(d^2 * (U.card:ℝ)^2)) * (triMass z O * (2*(j:ℝ)+1)^4 * triFactor k) := by
    apply (tri_energy h ho ht hr b).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity))
      (mul_nonneg (mul_nonneg ho.mass_pos.le (by positivity)) (triFactor_pos _).le)
  exact tri_band_cs (by positivity) ho.mass_pos.le
    (triFactor_pos k).le (by positivity) hd (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _) sq_sum_le_card_mul_sum_sq
    (tri_card h ho) hz

/-- 三元临界类投影的显式有限尾界。 -/
theorem tri_concentrated (h : Room m z l c k) (ho : TriLive z O)
    (hc : j < c) (hi : Universal I j) (hl : I.natDegree+𝓹 ≤ l) (hm : m ≤ l+𝓹*c)
    (hg : ∀ a ∈ U, ∀ x ∈ vectors m, ‖G a x‖ ≤ 1)
    (hs : Stable m c U Q G) (δ : ℕ → ℝ) (hδ : ∀ t, 0 ≤ δ t)
    (hu : ∀ f ∈ modes m, j < probeRank f 1 l c →
      ((live U Q c f).card:ℝ) ≤ (δ (probeRank f 1 l c))^2 * U.card) :
    ∑ x ∈ triSift m z O, ‖(∑ a ∈ U, G a x) -
      wave (keptModes m I (m-𝓹*(j+1))) (combined m U G) x‖ ≤
      (𝓺:ℝ)^m * triMass z O * U.card * triFactor k * ∑ t ∈ Ioc j c, (2*(t:ℝ)+1)^2*δ t := by
  let T := modes m \ keptModes m I (m-𝓹*(j+1))
  let b := combined m U G
  let R := triSift m z O
  let r (f : Frequency) := probeRank f 1 l c
  have ht (f : Frequency) (hf : f ∈ T) : r f ∈ Ioc j c := by
    obtain ⟨hf,hne⟩ := mem_sdiff.mp hf
    exact mem_Ioc.mpr ⟨lt_of_not_ge (fun hr => hne (low_keptModes hf hr hc hi hl hm)),
      (probeRank_le _ _ _ _).2⟩
  calc
    _ = ∑ x ∈ R, ‖wave T b x‖ := by
      refine sum_congr rfl fun x hx => ?_
      rw [← combined_total U G (mem_filter.mp hx).1,difference_wave]
    _ ≤ ∑ x ∈ R, ∑ t ∈ Ioc j c, ‖wave (T.filter fun f => r f = t) b x‖ := by
      refine sum_le_sum fun x _ => ?_
      unfold wave
      rw [← sum_fiberwise_of_maps_to ht]
      exact norm_sum_le _ _
    _ ≤ _ := by
      rw [sum_comm,mul_sum]
      apply sum_le_sum
      intro t ht'
      refine tri_band_sum (hδ t) h ho ?_ ?_ hg hs ?_
      · exact (filter_subset _ _).trans sdiff_subset
      · exact fun _ hf => ((mem_filter.mp hf).2 : r _ = t).le
      · intro f hf
        obtain ⟨hf,he⟩ := mem_filter.mp hf
        have hj := (mem_Ioc.mp (ht f hf)).1
        exact (show ((live U Q c f).card:ℝ) ≤ (δ (r f))^2 * U.card from
          hu f (mem_sdiff.mp hf).1 hj).trans_eq (by rw [he])

end
end OddGoldbach.Critical

end CriticalTriConcentration

section CriticalTriMean

/-!
# 三侧筛秩尾和与统一方向均值

令 b 同时控制秩的最坏缩减倍数以及窗口长度与素因子次数的比。
每经过 2b 个整数秩，标准差至少多出一个四分之三的因子。
以伯努利不等式改写为一个普通几何级数，便可一次选定截断秩，
而不依赖各行的实际长度。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

variable {b : ℕ}

/-- 几何级数乘以二次因子仍可和。 -/
theorem tri_rank_summable (hb : 0 < b) (C : ℝ) :
    Summable fun t : ℕ => (2*(t:ℝ)+1)^2*(C*rankBase b ^ t) := by
  have hv := rankBase_bounds hb
  have h : ‖rankBase b‖ < 1 := by rw [Real.norm_eq_abs,abs_of_pos hv.1]; exact hv.2
  have h₁ := summable_pow_mul_geometric_of_norm_lt_one 1 h
  have h₂ := summable_geometric_of_lt_one hv.1.le hv.2
  have h₀ := summable_pow_mul_geometric_of_norm_lt_one 2 h
  apply (((h₀.mul_left (4*C)).add (h₁.mul_left (4*C))).add (h₂.mul_left C)).congr
  intro t
  simp only [pow_one]
  ring

/-- 选择一个不依赖实际列数的秩截断点。 -/
theorem tri_rank_tail (hb : 0 < b) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, ∀ j ≥ J, ∀ c > j,
      (∑ t ∈ Ioc j c, (2*(t:ℝ)+1)^2*(C*rankBase b ^ t)) < ε := by
  let g (t : ℕ) := (2*(t:ℝ)+1)^2*(C*rankBase b ^ t)
  have hs : Summable g := tri_rank_summable hb C
  obtain ⟨J,hJ⟩ := Metric.cauchySeq_iff.mp hs.hasSum.tendsto_sum_nat.cauchySeq ε hε
  refine ⟨J,fun j hj c hc => ?_⟩
  have h := hJ (c+1) (by omega) (j+1) (by omega)
  have he : Ioc j c = Ico (j+1) (c+1) := by ext t; rw [mem_Ioc,mem_Ico]; omega
  rw [Real.dist_eq,← sum_range_add_sum_Ico g (show j+1 ≤ c+1 by omega),add_sub_cancel_left] at h
  rw [he]
  exact (le_abs_self _).trans_lt h

/-- 一次确定截断秩，之后所有同尺寸自由倍数都满足相同的筛后集中界。 -/
theorem tri_direction_mean (a b k : ℕ) (hb : 0 < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
      {m z s c j : ℕ} {I : Poly} {O : Tests} {G : Poly × (ι → Poly) → Poly → ℂ},
    DirectionSize s c a b D → Room m z (s+(𝓹-1)*∑ i, D i) c k → TriLive z O →
    J ≤ j → j < c → Universal I j → I.natDegree+𝓹 ≤ s+(𝓹-1)*∑ i, D i →
    m ≤ s+(𝓹-1)*(∑ i, D i)+𝓹*c →
    (∀ v ∈ directions s D, ∀ x ∈ vectors m, ‖G v x‖ ≤ 1) →
    Stable m c (directions s D) direction G →
    ∑ x ∈ triSift m z O,
      ‖(∑ v ∈ directions s D, G v x) -
        wave (keptModes m I (m-𝓹*(j+1))) (combined m (directions s D) G) x‖ ≤
      (𝓺:ℝ)^m * triMass z O * (directions s D).card * ε := by
  have hk := triFactor_pos k
  obtain ⟨J,hJ⟩ := tri_rank_tail hb (directionFactor a) (div_pos hε hk)
  refine ⟨J,?_⟩
  intro ι inst inst' D m z s c j I O G hd h hB hj hc hi hl hm hg hs
  apply (tri_concentrated h hB hc hi hl hm hg hs
    (fun t => directionFactor a * rankBase b ^ t)
    (fun t => mul_nonneg (directionFactor_nonneg _) (pow_nonneg (rankBase_bounds hb).1.le _))
    (fun f _ _ => direction_rate hd f)).trans
  rw [mul_assoc (_ * _ * _) (triFactor _)]
  exact mul_le_mul_of_nonneg_left
    (by rw [mul_comm]; exact ((lt_div_iff₀ hk).mp (hJ j hj c hc)).le)
    (mul_nonneg (mul_nonneg (by positivity) hB.mass_pos.le) (Nat.cast_nonneg _))

end
end OddGoldbach.Critical

end CriticalTriMean

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.CriticalDuoCollect in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section CriticalDuoLive

/-!
# 三侧筛的全覆盖行

三枚禁类可能覆盖一次素因子的整个剩余域，此时带粗糙条件的行和为零。
利用局部标签的唯一性，任意生存点即可证明其行满足三侧投影的生存条件。
对完全覆盖的行无须作任何截断筛替换。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Pick OddGoldbach.Crt

variable {v u w h₁ h₂ z y : ℕ} {F P X Y Z x : Poly} {p : Duo}

/-- 任意禁类族的局部生存概率乘积都非负。 -/
theorem triMass_nonneg (y : ℕ) (O : Tests) : 0 ≤ triMass y O := by
  refine prod_nonneg fun P hp => sub_nonneg.mpr ?_
  have hm := (mem_primeSet.mp hp).1
  let : Module.Finite (𝓚) (AdjoinRoot P) := hm.finite_adjoinRoot
  let : Finite (AdjoinRoot P) := Module.finite_of_finite (𝓚)
  rw [freq,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast (Set.ncard_le_card (O P)).trans_eq (rc hm)

/-- 一处禁类至多有三种标签。 -/
theorem Duo.Valid.class_count (h : p.Valid F X Y Z v u w h₁ h₂ z y)
    (hp : P ∈ primeSet y) : (p.tests z X Y Z P).ncard ≤ 3 := by
  let q : Trio := ⟨X,Y,Z,p.J*p.M,p.A,p.B⟩
  have hq : q.ready y := ⟨h.outer,h.unit,h.unit_right⟩
  let r (x : AdjoinRoot P) := Classical.choose (AdjoinRoot.mk_surjective x)
  have hr (x : AdjoinRoot P) : AdjoinRoot.mk P (r x) = x :=
    Classical.choose_spec (AdjoinRoot.mk_surjective x)
  have he (x) (hx : x ∈ p.tests z X Y Z P) :
      q.localTest (fun l => l.natDegree ≤ z) P (r x) := by
    apply (tri_iff z X Y Z (p.J*p.M) p.A p.B P (r x)).mp
    rw [hr]
    exact hx
  refine le_trans (Set.ncard_le_ncard_of_injOn (fun x => q.tag P (r x))
    (t := Set.univ) (fun _ _ => Set.mem_univ _) ?_) (by simp)
  intro x hx x' hx' hh
  have hd := (AdjoinRoot.mk_eq_mk (f := P)).mpr
    (Trio.same_tag hq hp (he x hx) (he x' hx') hh)
  rwa [hr,hr] at hd

/-- 有生存点时，每个局部禁类都真小于完整剩余域。 -/
theorem Duo.Valid.live_of_pass (h : p.Valid F X Y Z v u w h₁ h₂ z y)
    (hz : z ≤ y)
    (hx : rough z (X+p.J*p.M*x) ∧ rough y (Y-p.A*x) ∧ rough y (Z-p.B*x)) :
    TriLive y (p.tests z X Y Z) := by
  intro P hp
  refine ⟨h.class_count hp,?_⟩
  have hm := (mem_primeSet.mp hp).1
  let : Module.Finite (𝓚) (AdjoinRoot P) := hm.finite_adjoinRoot
  let : Finite (AdjoinRoot P) := Module.finite_of_finite (𝓚)
  have hn : AdjoinRoot.mk P x ∉ p.tests z X Y Z P :=
    (tri_survive hz X Y Z (p.J*p.M) p.A p.B x).mpr hx P hp
  have he : p.tests z X Y Z P ≠ Set.univ := by
    intro he
    rw [he] at hn
    exact hn (Set.mem_univ _)
  exact (Set.ncard_lt_card he).trans_eq (rc hm)

/-- 全覆盖行的相关和恒等于零。 -/
theorem Duo.Valid.dead (h : p.Valid F X Y Z v u w h₁ h₂ z y)
    (hz : z ≤ y) (hd : ¬TriLive y (p.tests z X Y Z)) (m : ℕ) (f : Frequency) :
    duoRow p X Y Z m z y f = 0 := by
  unfold duoRow
  rw [sum_eq_zero,norm_zero]
  intro x _
  exact ite_eq_right (fun hx => hd (h.live_of_pass hz (x := x) hx))

end
end OddGoldbach.Critical

end CriticalDuoLive

section CriticalDuoOmit

/-!
# 双行选取在全部方向上的遗漏

原光滑投影使用所有合格方向。加强选取去掉的小量仍在未乘筛权之前估计，
因而只要对每个方向的固定窗口计数一次。这里以方向总数为单位返回误差。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Pick

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
  {j i H U u v w s r a h z T b t l m : ℕ} {A B C : Poly}

/-- 一个方向上的加强选取。 -/
def duoTrial (B A C : Poly) (a T b t : ℕ) (w : Poly × (ι → Poly)) (x : Poly) : ℂ :=
  if duoEligible B A w.1 (slotProduct w.2) a T b t (C-B*x) then 1 else 0

/-- 加强选取在所有方向上的质量。 -/
def duoTested (B A C : Poly) (a T b t s : ℕ) (D : ι → ℕ) (x : Poly) : ℂ :=
  ∑ w ∈ directions s D, duoTrial B A C a T b t w x

/-- 选取质量至多为方向个数。 -/
theorem duoTested_bound (B A C : Poly) (a T b t s : ℕ) (D : ι → ℕ) (x : Poly) :
    ‖duoTested B A C a T b t s D x‖ ≤ (directions s D).card := by
  refine (norm_sum_le _ _).trans ?_
  rw [← mul_one ((directions s D).card:ℝ),← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun w _ => ?_
  unfold duoTrial
  split <;> simp

omit [DecidableEq ι] in
/-- 逐方向的绝对误差恰等于差集大小。 -/
theorem duoTrial_loss (B A C : Poly) (a T b t m : ℕ) (w : Poly × (ι → Poly)) :
    (∑ x ∈ vectors m, ‖signal B A C a w x - duoTrial B A C a T b t w x‖) =
      ((duoDrop B A w.1 (slotProduct w.2) C a T b t m).card:ℝ) := by
  rw [duoDrop,← sum_boole]
  refine sum_congr rfl fun x _ => ?_
  unfold duoTrial signal
  by_cases h : duoEligible B A w.1 (slotProduct w.2) a T b t (C-B*x)
  · simp [h,h.1]
  · simp only [ite_eq_right h,sub_zero]
    split <;> simp_all

/-- 总遗漏的次数多项式因子。 -/
def duoOmitCost (v s r h m T t : ℕ) : ℝ :=
  (s:ℝ)+r+(((𝓹*v+(𝓹-1)*s+h+r+m+1+(T+1) : ℕ):ℝ)+((t:ℝ)/euler 1)^𝓺)

/-- 所有方向上加强选取的遗漏统一上界。 -/
theorem duo_omitted (p : Panel D u v s r h j i H U z) (q : Control m z s r T b t l)
    (he : monicAt v B) (hm : C.natDegree=h) (A : Poly) (a : ℕ) :
    (𝓺:ℝ)^b * omission B A C a m s D (duoTested B A C a T b t s D) ≤
      (directions s D).card * ((𝓺:ℝ)^m*duoOmitCost v s r h m T t) := by
  have h₀ : omission B A C a m s D (duoTested B A C a T b t s D) ≤
      ∑ x ∈ vectors m, ∑ w ∈ directions s D, ‖signal B A C a w x - duoTrial B A C a T b t w x‖ := by
    refine sum_le_sum fun x _ => ?_
    rw [hit,duoTested,← sum_sub_distrib]
    exact norm_sum_le _ _
  rw [sum_comm] at h₀
  refine (mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ (𝓺:ℝ)^b)).trans ?_
  rw [mul_sum,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun w hw => ?_
  obtain ⟨hp,hw⟩ := mem_product.mp hw
  obtain ⟨hw₁,hw₂⟩ := slot_degree hw
  have hd := hw₂.trans p.length
  have hp' := mem_primes.mp hp
  rw [duoTrial_loss]
  have ht := duoDrop_cost q he.1 hp ⟨hw₁,hd⟩
    (disjoint_square p.distinct hw univ) (p.prime_coprime hp hw).symm
    ((prime_rough hp p.big).mul (slot_rough p.lower hw)) A C a
  refine ht.trans_eq ?_
  rw [singleCost,sentinelCap,natDegree_mul hp'.1.ne_zero hw₁.ne_zero,
    hp'.2.2,hd,he.2,hm,duoOmitCost]
  push_cast
  ring

end
end OddGoldbach.Critical

end CriticalDuoOmit

section CriticalDuoParameters

/-!
# 双行转移的参数

记录单行投影、起点消去与双行碰撞估计共同需要的参数。
细筛截断取 y，涉及分母的辅助射线条件只要求较小截断 z。
相同的供给和投影估计须对给定次数的所有允许原点成立。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Pick

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- 半长度一侧任意三侧筛的统一投影和消去条件。 -/
structure DuoParameters (D : ι → ℕ) (v u w m h₁ h₂ z y : ℕ) where
  s : ℕ
  r : ℕ
  k : ℕ
  U : ℕ
  H : ℕ
  a : ℕ
  d : ℕ
  K : ℕ
  n : ℕ
  c : ℕ
  b : ℕ
  t : ℕ
  T : ℕ
  l : ℕ
  o : ℕ
  j : ℕ
  M : Poly
  ε : ℝ
  N : ℕ
  g : ℕ
  shape : DuoShape v u w m h₁ h₂ z y s r a d T b t c n K (3+4*(k+2)*y)
  narrow : v+w+32*U ≤ v+u+r
  panel : Panel D (v+u) (v+w) s r h₂ j (M^𝓹).natDegree H U z
  ctrl : Control m z s r T b t l
  order : v ≤ u
  lower : z ≤ y
  prime : y < s
  slots : ∀ i, y < D i
  room : 3+4*(k+2)*y ≤ m
  free : o ≤ m
  leading : j+(v+w)+o=h₂
  monic : M.Monic
  error : 0 ≤ ε
  cap : 2*v+u ≤ N
  budget : v+u+divisorLoss g N ≤ 𝓺^(4*U)
  supply : ∀ E, monicAt (v+w) E → Squarefree E → rough z E →
    goodSupply E (M^𝓹) a s h₂ r j H U
  bound : ∀ (E J C : Poly) (O : Tests), TriLive y O →
    deviation E J C (M^𝓹) a m o s D (triSift m y O) ≤
      (𝓺:ℝ)^m * triMass y O * (directions s D).card * ε

namespace DuoParameters

variable {D : ι → ℕ} {v u w m h₁ h₂ z y : ℕ} {F : Poly} {X Y Z : Duo → Poly}
  {S : Finset Duo} (p : DuoParameters D v u w m h₁ h₂ z y)

open SuperPolyChar2.Part52JointBinBound

/-- 使用投影倒数时的放大系数。 -/
def multiplier : ℝ := 16*(p.H:ℝ)/p.U

/-- 投影放大系数非负。 -/
theorem multiplier_nonneg : 0 ≤ p.multiplier := by unfold multiplier; positivity

/-- 以三侧局部生存率为单位的相对误差。 -/
def scale : ℝ := p.multiplier*(p.ε + rate 3 p.k)

/-- 相对误差非负。 -/
theorem scale_nonneg : 0 ≤ p.scale :=
  mul_nonneg p.multiplier_nonneg (add_nonneg p.error (tri_rate p.k).le)

/-- 双行上存在短缺投影的异常。 -/
def excluded (F : Poly) (q : Duo) :=
  q.missed F (p.M^𝓹) D p.a h₂ p.j p.H p.U (v+u) p.s

/-- 在任意给定的有效双行上，短缺异常是指数小的。 -/
theorem count (h : ∀ q ∈ S, q.Valid F (X q) (Y q) (Z q) v u w h₁ h₂ z y) :
    (S.filter (p.excluded F)).card*𝓺^(5*p.U) ≤ 𝓺^(2*v+u+w) :=
  duo_rare p.panel p.narrow p.monic rfl (fun q hq => (h q hq).clean) (fun q hq => (h q hq).base)
    (fun q hq => p.supply q.B (h q hq).clean.base (h q hq).square (h q hq).base)
    p.order ((Nat.le_add_right _ _).trans p.shape.offset) p.cap p.budget

/-- 非异常行满足单行投影所需的厚度。 -/
theorem dense {q : Duo} {X Y Z : Poly}
    (hq : q.Valid F X Y Z v u w h₁ h₂ z y) (he : ¬p.excluded F q) :
    thick q.B q.A Z (p.M^𝓹) p.a m p.o p.s D p.multiplier :=
  p.panel.thick hq.clean.base hq.base hq.clean.other hq.other hq.clean.pair
    ⟨p.monic.pow _,rfl⟩ hq.right p.shape.right p.free p.leading hq.clean.rhs hq.combined he

end DuoParameters

end
end OddGoldbach.Critical

end CriticalDuoParameters

section CriticalDuoCollect

/-!
# 双行估计的误差汇总

相对误差所乘的生存质量可逐行不同。遗漏上界先对单行求和，再用外部
参数空间的总量替换条目数。带相位的相关界须整组相加后才能使用。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Pick

/-- 遗漏估计的固定多项式因子非负。 -/
theorem duoOmitCost_nonneg (v s r h m T t : ℕ) : 0 ≤ duoOmitCost v s r h m T t := by
  exact add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (add_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (euler_pos _).le) _))

/-- 任意局部质量下的总和估计。 -/
theorem duo_collect {α : Type*} {S : Finset α} {d p q L ε ρ B R V : ℝ}
    (hd : 0 < d) (hp : 0 ≤ p) (hL : 0 ≤ L) (hB : 0 ≤ B) (hV : 0 ≤ V)
    (hc : (S.card:ℝ) ≤ q)
    (g M Z : α → ℝ)
    (hg : ∀ i ∈ S, d*g i ≤
      L*(p*M i*d*ε + d*(p*B) + d*(p*M i*ρ)) + V*(L*Z i))
    (hz : (∑ i ∈ S, Z i) ≤ d*(p*q*R)) :
    ∑ i ∈ S, g i ≤ p * (∑ i ∈ S, M i) * (L*(ε+ρ)) + p*q*(L*B+V*(L*R)) := by
  apply le_of_mul_le_mul_left _ hd
  rw [mul_sum]
  let a := d*p*(L*(ε+ρ))
  let b := d*p*(L*B)
  let c := V*L
  have ha (i) (hi : i ∈ S) : d*g i ≤ a*M i + b + c*Z i := by
    exact (hg i hi).trans_eq (by unfold a b c; ring)
  refine (sum_le_sum ha).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,← mul_sum]
  have hb : 0 ≤ b := mul_nonneg (mul_nonneg hd.le hp) (mul_nonneg hL hB)
  have hc' := mul_le_mul_of_nonneg_right hc hb
  have hz' := mul_le_mul_of_nonneg_left hz (show 0 ≤ c from mul_nonneg hV hL)
  exact (add_le_add (add_le_add le_rfl hc') hz').trans_eq (by unfold a b c; ring)

namespace DuoParameters

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
  {v u w m h₁ h₂ z y : ℕ} (p : DuoParameters D v u w m h₁ h₂ z y)

/-- 在非异常行上，除生存率相对误差外的绝对误差。 -/
def leakage : ℝ :=
  p.multiplier * (duoOmitCost (v+w) p.s p.r h₂ m p.T p.t / (𝓺:ℝ)^p.b) +
    (keptModes m (p.M^𝓹) p.o).card * (p.multiplier*duoCellCost v w h₂ m y p.s p.b)

/-- 绝对误差非负。 -/
theorem leakage_nonneg : 0 ≤ p.leakage := add_nonneg (mul_nonneg p.multiplier_nonneg
    (div_nonneg (duoOmitCost_nonneg _ _ _ _ _ _ _) (by positivity))) (mul_nonneg
      (Nat.cast_nonneg _) (mul_nonneg p.multiplier_nonneg (duoCellCost_nonneg _ _ _ _ _ _ _)))

/-- 以原始方向总数为单位的遗漏界。 -/
theorem omitted {q : Duo} {F X Y Z : Poly} (h : q.Valid F X Y Z v u w h₁ h₂ z y) :
    omission q.B q.A Z p.a m p.s D (duoTested q.B q.A Z p.a p.T p.b p.t p.s D) ≤
      (directions p.s D).card * ((𝓺:ℝ)^m*(duoOmitCost (v+w) p.s p.r h₂ m p.T p.t / (𝓺:ℝ)^p.b)) := by
  rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact duo_omitted p.panel p.ctrl h.clean.base h.right.2 q.A p.a

end DuoParameters

end
end OddGoldbach.Critical

end CriticalDuoCollect

end
