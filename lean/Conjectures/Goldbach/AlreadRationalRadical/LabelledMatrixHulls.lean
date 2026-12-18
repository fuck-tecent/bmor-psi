import Conjectures.Goldbach.AlreadRationalRadical.LiftedHyperplaneModels
import Conjectures.Goldbach.AlreadRationalRadical.TensorInfimumBounds
import Conjectures.Goldbach.AlreadRationalRadical.MatrixEquivalenceDeterminants

/-! 利用带标记的矩阵和非负权构造满足约束的表示，比较不同表示的包络。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/
/-- 保留投影的依赖参数类型。 -/
private abbrev projectionType95 {T:Sort*} (_:T) := T

/- P.M40620 -/
section
open Finset
noncomputable section
namespace APF.FlatR.PropFlat
open Flat (Vleft)
variable {S:Type} [Fintype S] {μ:S → ℚ} {a b:kronT} {φ:S → ∀ v, a.X v} {ψ:S → ∀ v, b.X v}
/-- 将a.T x展开为求和 -/
def HaveDecidable (a:kronT) (μ:S → ℚ) (φ:S → ∀ v, a.X v):Prop :=
  ∀ x, a.T x = ∑ s, haveI := Classical.propDecidable (x = φ s); if x = φ s then μ s else 0
/-- 要求lab s=lab s' -/
def LabH (a:kronT) (φ:S → ∀ v, a.X v) (p:EuPl) {M:Type} (lab:S → M):Prop :=
  ∀ s s', (∀ v, a.y v = p → φ s v = φ s' v) → lab s = lab s'
/-- 反证得∃s,x=φ s -/
theorem HaveDecidable.submatId5 (h:HaveDecidable a μ φ) {x} (hx:a.T x ≠ 0): ∃ s, x = φ s := by
  by_contra hNeA
  push Not at hNeA
  exact hx (by rw [h x]; exact sum_eq_zero fun s _ => ite_eq_right (hNeA s))
/-- 分类得HaveDecidable a μ φ -/
theorem sumEqEqRight (hφ:Function.Injective φ) (h1: ∀ s, a.T (φ s) = μ s)
    (h0: ∀ x, a.T x ≠ 0 → ∃ s, x = φ s):HaveDecidable a μ φ := fun x => by
  by_cases hx: ∃ s, x = φ s
  · obtain ⟨s, rfl⟩ := hx
    rw [sum_eq_single s (fun s' _ hNeA => ite_eq_right fun h => hNeA (hφ h).symm) (by simp), ite_eq_left rfl, h1]
  · rw [sum_eq_zero fun s _ => ite_eq_right fun h => hx ⟨s, h⟩]
    exact not_not.1 fun h => hx (h0 x h)
/-- 推出HaveDecidable (a.up c) μ φ -/
theorem HaveDecidable.up (h:HaveDecidable a μ φ) (c:ℝ):HaveDecidable (a.up c) μ φ := h
/-- 改写传递HaveDecidable条件 -/
theorem HaveDecidable.reindexA {S':Type} [Fintype S'] (h:HaveDecidable a μ φ) (e:S' ≃ S):HaveDecidable a (μ ∘ e) (φ ∘ e) := fun x => by
  classical
  rw [h x, ← e.sum_comp]
  rfl
/-- 改写传递HaveDecidable条件 -/
theorem HaveDecidable.restrictA {S':Type} [Fintype S'] (h:HaveDecidable a μ φ) {f:S' → S} (hf:Function.Injective f)
    (h0: ∀ s ∉ Set.range f, μ s = 0):HaveDecidable a (μ ∘ f) (φ ∘ f) := fun x =>
  (h x).trans (Fintype.sum_of_injective f hf _ _ (fun s hs => by rw [h0 s hs, ite_self]) fun _ => rfl).symm
/-- 逐点得a.ex F G=0 -/
theorem HaveDecidable.valEqZero414 [IsEmpty S] (h:HaveDecidable a μ φ) (F:Flat) (G:ℝ):a.ex F G = 0 := by
  have:a.T = 0 := funext fun x => by rw [h x]; simp
  simp [kronT.ex, this]
/-- 把suppLeUniv化为和 -/
theorem add55 (a:kronT) (c:ℝ) (x):(a.up c).suppLeUniv x = a.suppLeUniv x+c :=
  (add_assoc _ _ _).symm
open Classical in
/-- 由Z和z构造univIm10 -/
def univIm10 (a b:kronT) (φ:S → ∀ v, a.X v) (ψ:S → ∀ v, b.X v):ZRec ℚ a.X b.X a.y b.y where
  Z := (univ.image a.y ∪ univ.image b.y:Finset EuPl)
  place z := z
  p v := ⟨a.y v, by simp⟩
  p' v := ⟨b.y v, by simp⟩
  hp _ := rfl
  hp' _ := rfl
  A z x x' := if ∃ s, (∀ v, a.y v = z → x v = φ s v) ∧ ∀ v, b.y v = z → x' v = ψ s v then 1 else 0
  loc z x₁ x₂ x₁' x₂' h h' := by
    refine if_congr (exists_congr fun s => and_congr ?_ ?_) rfl rfl
    · exact forall_congr' fun v => forall_congr' fun hvAux => by rw [h v (Subtype.ext hvAux)]
    · exact forall_congr' fun v => forall_congr' fun hvAux => by rw [h' v (Subtype.ext hvAux)]
/-- 逐点得x=φ s -/
theorem xE129 (hk: ∀ v, LabH b ψ (a.y v) fun s => φ s v) {x} {s:S}
    (h: ∀ z, (univIm10 a b φ ψ).A z x (ψ s) ≠ 0):x = φ s := by
  funext v
  have hz := h ((univIm10 a b φ ψ).p v)
  simp only [univIm10, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hz
  obtain ⟨s', h1, h2⟩ := hz
  exact (h1 v rfl).trans (hk v s' s fun u hu => (h2 u hu).symm)
open Classical in
/-- 核对连乘与分段式相等 -/
theorem univIm (hk: ∀ v, LabH b ψ (a.y v) fun s => φ s v) (x) (s:S) :
    ∏ z, (univIm10 a b φ ψ).A z x (ψ s) = if x = φ s then 1 else 0 := by
  split_ifs with hx
  · exact prod_eq_one fun z _ => ite_eq_left ⟨s, fun v _ => congrFun hx v, fun _ _ => rfl⟩
  · by_contra hNeA
    exact hx (xE129 hk fun z => prod_ne_zero_iff.1 hNeA z (mem_univ z))
/-- 逐项得a.ZXH b -/
theorem HaveDecidable.evalNe (ha:HaveDecidable a μ φ) (hb:HaveDecidable b μ ψ) (hk: ∀ v, LabH b ψ (a.y v) fun s => φ s v)
    (hw: ∀ s, a.suppLeUniv (φ s) ≤ b.suppLeUniv (ψ s)):a.ZXH b := by
  classical
  refine kronT.MatIsSymmCases.evalNe ⟨univIm10 a b φ ψ, fun x => ?_, fun x x' hx' hA => ?_⟩
  · simp only [hb _, mul_sum]
    rw [ha x, sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_eq_single (ψ s) (fun x' _ hNeA => by rw [ite_eq_right hNeA, mul_zero]) (by simp), univIm hk,
      ite_eq_left rfl, ite_mul, one_mul, zero_mul]
    congr
  · obtain ⟨s, rfl⟩ := hb.submatId5 hx'
    rw [xE129 hk hA]
    exact hw s
/-- 用指数控制a.ex F G -/
theorem HaveDecidable.sumLeCard (ha:HaveDecidable a μ φ) (hb:HaveDecidable b μ ψ) (hk: ∀ v, LabH b ψ (a.y v) fun s => φ s v) {c:ℝ}
    (hw: ∀ s, a.suppLeUniv (φ s) ≤ b.suppLeUniv (ψ s)+c) (F:Flat) {G:ℝ} (hG:0 < G) :
    a.ex F G ≤ Real.exp (c/G)*b.ex F G := by
  rw [← kronT.exp8]
  exact (ha.evalNe (hb.up c) hk fun s => (hw s).trans_eq (add55 b c _).symm).sumLeCard F hG
/-- 由Sum.rec构造rec8 -/
def rec8 {S':Type} (a b:kronT) (φ:S → ∀ v, a.X v) (ψ:S' → ∀ v, b.X v) (s:S × S'): ∀ v, (a.mul b).X v :=
  Sum.rec (φ s.1) (ψ s.2)
/-- 反证传递HaveDecidable条件 -/
theorem HaveDecidable.mul {S':Type} [Fintype S'] {ν:S' → ℚ} {ψ:S' → ∀ v, b.X v} (ha:HaveDecidable a μ φ)
    (hb:HaveDecidable b ν ψ):HaveDecidable (a.mul b) (fun s => μ s.1*ν s.2) (rec8 a b φ ψ) := fun x => by
  refine (congrArg₂ (· * ·) (ha _) (hb _)).trans ?_
  rw [sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => sum_congr rfl fun s' _ => ?_
  by_cases h:x = rec8 a b φ ψ (s, s')
  · subst h
    exact (congrArg₂ (· * ·) (ite_eq_left rfl) (ite_eq_left rfl)).trans (ite_eq_left rfl).symm
  · rw [ite_eq_right h]
    by_contra hNeA
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hNeA
    refine h (funext ?_)
    rintro (v | v)
    exacts [congrFun (not_not.1 fun h => h1 (ite_eq_right h)) v, congrFun (not_not.1 fun h => h2 (ite_eq_right h)) v]
/-- 用hx推出HaveDecidable -/
theorem mGt {V:Type} [Fintype V] [DecidableEq V] [Nonempty V] (M:Type) [Fintype M] (y:V → EuPl) :
    HaveDecidable (kronT.mvPE M y) (fun _:M => 1) fun m _ => m := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine sumEqEqRight (fun _ _ h => congrFun h v₀) (fun _ => ite_eq_left fun _ _ => rfl) fun x hx => ?_
  refine ⟨x v₀, funext fun v => ?_⟩
  by_contra hNeA
  exact hx (ite_eq_right fun h => hNeA (h v v₀))
variable {M Q:Type} [Fintype M] [Fintype Q] [DecidableEq Q]
open Classical in
/-- 给出高斯模型条件 -/
def ext (a:kronT) (μ:S → ℚ) (φ:S → ∀ v, a.X v) (lab:S → M) (q:Q → EuPl):kronT where
  V := a.V ⊕ Q
  X := Sum.rec a.X fun _ => M
  hFinPlaceE := Sum.rec a.hFinPlaceE fun _ => inferInstance
  T x := ∑ s, haveI := Classical.propDecidable (x = Sum.rec (φ s) fun _ => lab s)
    if x = Sum.rec (φ s) (fun _ => lab s) then μ s else 0
  y := Sum.elim a.y q
  wt := Sum.rec a.wt fun _ _ => 0
  finsuppStrictBd := a.finsuppStrictBd
/-- 由Sum.rec构造lab_6 -/
def lab_6 (a:kronT) (μ:S → ℚ) (φ:S → ∀ v, a.X v) (lab:S → M) (q:Q → EuPl) (s:S) :
    ∀ v, (ext a μ φ lab q).X v := Sum.rec (φ s) fun _ => lab s
/-- 按定义验证HaveDecidable -/
theorem lab_4 (lab:S → M) (q:Q → EuPl):HaveDecidable (ext a μ φ lab q) μ (lab_6 a μ φ lab q) := fun _ => rfl
/-- 将suppLeUniv写作a.suppLeUniv值 -/
theorem lab6 (lab:S → M) (q:Q → EuPl) (s:S) :
    (ext a μ φ lab q).suppLeUniv (lab_6 a μ φ lab q s) = a.suppLeUniv (φ s) :=
  congrArg (· + a.finsuppStrictBd) <| (Fintype.sum_sum_type _).trans <| (congrArg (_ + ·) sum_const_zero).trans (add_zero _)
/-- 高斯模型中传递LabH条件 -/
theorem LabH.ext {p:EuPl} {N:Type} {l:S → N} (h:LabH a φ p l) (lab:S → M) (q:Q → EuPl) :
    LabH (ext a μ φ lab q) (lab_6 a μ φ lab q) p l :=
  fun s s' hs => h s s' fun v hvAux => hs (.inl v) hvAux
/-- 按定义验证LabH -/
theorem labCondLab (lab:S → M) (q:Q → EuPl) (p:Q) :
    LabH (ext a μ φ lab q) (lab_6 a μ φ lab q) (q p) lab :=
  fun _ _ hs => hs (.inr p) rfl
omit [Fintype S] in
/-- 按定义验证LabH -/
theorem labCondGt (v:a.V):LabH a φ (a.y v) fun s => φ s v := fun _ _ hs => hs v rfl
omit [Fintype S] in
/-- 高斯模型中有LabH a φ p l' -/
theorem LabH.mono {p:EuPl} {N N':Type} {l:S → N} {l':S → N'} (h:LabH a φ p l)
    (hl: ∀ s s', l s = l s' → l' s = l' s'):LabH a φ p l' := fun s s' hs => hl s s' (h s s' hs)
/-- 由Sum.rec构造recGt8 -/
def recGt8 (a:kronT) (φ:S → ∀ v, a.X v) (v₀:a.V) (c:a.X v₀ → M) (q:Q → EuPl) (s:S) :
    ∀ v, (a.recGt v₀ c q).X v := Sum.rec (φ s) fun _ => c (φ s v₀)
/-- 逐项传递HaveDecidable条件 -/
theorem HaveDecidable.recGt (h:HaveDecidable a μ φ) (v₀:a.V) (c:a.X v₀ → M) (q:Q → EuPl) :
    HaveDecidable (a.recGt v₀ c q) μ (recGt8 a φ v₀ c q) := fun x => by
  classical
  simp only [kronT.recGt]
  split_ifs with hx
  · refine (h _).trans <| sum_congr rfl fun s _ => if_congr ⟨fun h => funext ?_, fun h => ?_⟩ rfl rfl
    · rintro (v | p)
      exacts [congrFun h v, (hx p).trans (congrArg c (congrFun h v₀))]
    · subst h
      rfl
  · exact (sum_eq_zero fun s _ => ite_eq_right fun h => hx (by subst h; exact fun _ => rfl)).symm
omit [Fintype S] in
/-- 将suppLeUniv写作a.suppLeUniv值 -/
theorem inl6 (v₀:a.V) (c:a.X v₀ → M) (q:Q → EuPl) (s:S) :
    (a.recGt v₀ c q).suppLeUniv (recGt8 a φ v₀ c q s) = a.suppLeUniv (φ s) :=
  congrArg (· + a.finsuppStrictBd) <| (Fintype.sum_sum_type _).trans <| (congrArg (_ + ·) sum_const_zero).trans (add_zero _)
end APF.FlatR.PropFlat
end
end

/- P.M05544 -/
section
open Finset
noncomputable section
namespace APF.FlatR.PropFlat
open Flat (Vleft)
variable {S M Q:Type} [Fintype S] [Fintype M] [Fintype Q] [DecidableEq Q] {μ:S → ℚ} {a:kronT}
  {φ:S → ∀ v, a.X v} (F:Flat) {G:ℝ}
/-- 用基数控制ex -/
theorem HaveDecidable.labLeExp [Nonempty M] (ha:HaveDecidable a μ φ) (lab:S → M) {U:Type} [Fintype U] [DecidableEq U]
    [Nonempty U] (y₀:U → EuPl) (hk: ∀ u, LabH a φ (y₀ u) lab) (q:Q → EuPl) (hG:0 < G) :
    (ext a μ φ lab q).ex F G ≤
      a.ex F G*Real.exp ((Vleft (Sum.elim y₀ q)-Vleft y₀)*Real.log (Fintype.card M)/G) := by
  classical
  obtain ⟨u₀⟩ := ‹Nonempty U›
  let a₁ := ext a μ φ lab y₀
  have h₁:HaveDecidable a₁ μ (lab_6 a μ φ lab y₀) := lab_4 lab y₀
  have hle:a₁.ex F G ≤ a.ex F G := by
    refine (h₁.evalNe ha ?_ fun s => (lab6 lab y₀ s).le).sumLeCard F hG
    rintro (v | u)
    exacts [labCondGt v, hk u]
  let T:Finset a₁.V := univ.map ⟨Sum.inr, Sum.inr_injective⟩
  let c: ∀ v, a₁.X v → M := Sum.rec (fun _ _ => Classical.arbitrary M) fun _ m => m
  have hT: ∀ v ∈ T, ∃ u, v = .inr u := fun v hvAux => by
    obtain ⟨u, -, rfl⟩ := mem_map.1 hvAux
    exact ⟨u, rfl⟩
  have hmem: ∀ u, (.inr u:a₁.V) ∈ T := fun u => mem_map.2 ⟨u, mem_univ u, rfl⟩
  have hInrBd:a₁.ExpMul2 T c := fun x hx u hu v hvAux => by
    obtain ⟨s, rfl⟩ := h₁.submatId5 hx
    obtain ⟨u, rfl⟩ := hT u hu
    obtain ⟨v, rfl⟩ := hT v hvAux
    rfl
  have hrange:Set.range (fun v:T => a₁.y v) = Set.range y₀ := by
    ext p
    refine ⟨?_, fun ⟨u, hu⟩ => ⟨⟨.inr u, hmem u⟩, hu⟩⟩
    rintro ⟨⟨v, hvAux⟩, rfl⟩
    obtain ⟨u, rfl⟩ := hT v hvAux
    exact ⟨u, rfl⟩
  have hHKId := kronT.expBd16 F a₁ T c hInrBd (hmem u₀) q hG
  rw [vleft2 _ y₀ hrange, vleft2 _ (Sum.elim y₀ q)
    (by rw [Set.Sum.elim_range, Set.Sum.elim_range, hrange])] at hHKId
  have himgAux:(ext a μ φ lab q).ZXH (a₁.recGt (.inr u₀) (c (.inr u₀)) q) := by
    refine (lab_4 lab q).evalNe (h₁.recGt _ _ q) ?_ fun s =>
      ((lab6 lab q s).trans ((inl6 _ _ q s).trans (lab6 lab y₀ s)).symm).le
    rintro (v | p) s s' h
    exacts [h (.inl (.inl v)) rfl, h (.inr p) rfl]
  exact (himgAux.sumLeCard F hG).trans (hHKId.trans (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)))
section action
variable {Γ I:Type} [Group Γ] [MulAction Γ M]
omit [Fintype M] in
/-- 分类证使ρ g x与x相等 -/
theorem xE127 {X:Type} (f:I × M → X)
    (hf: ∀ (g:Γ) s s', f s = f s' → f (s.1, g • s.2) = f (s'.1, g • s'.2)) :
    ∃ ρ:Γ →* Equiv.Perm X, (∀ g s, ρ g (f s) = f (s.1, g • s.2)) ∧ ∀ g x, (∀ s, x ≠ f s) → ρ g x = x := by
  classical
  let act:Γ → X → X := fun g x => if h: ∃ s, x = f s then f (h.choose.1, g • h.choose.2) else x
  have h1: ∀ g s, act g (f s) = f (s.1, g • s.2) := fun g s => by
    have h: ∃ s', f s = f s' := ⟨s, rfl⟩
    exact (dite_eq_left h).trans (hf g _ _ h.choose_spec.symm)
  have h0: ∀ g x, (∀ s, x ≠ f s) → act g x = x := fun g x hx => dite_eq_right (not_exists.2 hx)
  let:MulAction Γ X :=
    { smul := act
      one_smul := fun x => by
        by_cases hx: ∃ s, x = f s
        · obtain ⟨s, rfl⟩ := hx
          exact (h1 1 s).trans (by rw [one_smul])
        · exact h0 1 x (not_exists.1 hx)
      mul_smul := fun g g' x => by
        change act (g*g') x = act g (act g' x)
        by_cases hx: ∃ s, x = f s
        · obtain ⟨s, rfl⟩ := hx
          rw [h1, h1, h1, mul_smul]
        · rw [h0 g' x (not_exists.1 hx), h0 g x (not_exists.1 hx), h0 _ x (not_exists.1 hx)] }
  exact ⟨MulAction.toPermHom Γ X, h1, h0⟩
/-- 逐项时用ex控制基数 -/
theorem HaveDecidable.expBd61 [MulAction.IsPretransitive Γ M] [Fintype I] {μ:I → ℚ} {φ:I × M → ∀ v, a.X v}
    (ha:HaveDecidable a (fun s => μ s.1) φ)
    (hφ: ∀ v (g:Γ) s s', φ s v = φ s' v → φ (s.1, g • s.2) v = φ (s'.1, g • s'.2) v)
    (hw: ∀ v (g:Γ) s, a.wt v (φ (s.1, g • s.2) v) = a.wt v (φ s v)) (v₀:a.V)
    (hk:LabH a φ (a.y v₀) Prod.snd) (q:Q → EuPl) (hG:0 < G) :
    a.ex F G*Real.exp ((Vleft (Sum.elim a.y q)-Vleft a.y)*Real.log (Fintype.card M)/G) ≤
      (ext a (fun s => μ s.1) φ Prod.snd q).ex F G := by
  classical
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i₀⟩⟩
  · rw [ha.valEqZero414, zero_mul]
    exact kronT.valNonneg16 F G _
  let y₀:Unit → EuPl := fun _ => a.y v₀
  let a₁ := ext a (fun s => μ s.1) φ Prod.snd y₀
  let φ₁ := lab_6 a (fun s => μ s.1) φ Prod.snd y₀
  have h₁:HaveDecidable a₁ (fun s => μ s.1) φ₁ := lab_4 _ y₀
  have hle:a.ex F G ≤ a₁.ex F G :=
    (ha.evalNe h₁ (fun v => (labCondGt v).ext _ _) fun s => (lab6 _ y₀ s).ge).sumLeCard F hG
  have hφ₁: ∀ v (g:Γ) s s', φ₁ s v = φ₁ s' v → φ₁ (s.1, g • s.2) v = φ₁ (s'.1, g • s'.2) v := by
    rintro (v | u) g s s' h
    exacts [hφ v g s s' h, congrArg (g • · : M → M) h]
  choose ρ hρ hLamBd4 using fun v => xE127 (fun s => φ₁ s v) (hφ₁ v)
  have hT: ∀ g x, a₁.T (fun v => ρ v g (x v)) = a₁.T x := fun g x => by
    rw [h₁, h₁, ← ((Equiv.refl I).prodCongr (MulAction.toPerm g)).sum_comp]
    refine sum_congr rfl fun s _ => congrArg (fun p => @ite ℚ p (Classical.propDecidable p) (μ s.1) 0) (propext ?_)
    exact ⟨fun h => funext fun v => (ρ v g).injective ((congrFun h v).trans (hρ v g s).symm),
      fun h => funext fun v => h ▸ hρ v g s⟩
  have hwt: ∀ v g x, a₁.wt v (ρ v g x) = a₁.wt v x := fun v g x => by
    by_cases hx: ∃ s, x = φ₁ s v
    · obtain ⟨s, rfl⟩ := hx
      rw [hρ]
      rcases v with v | u
      exacts [hw v g s, rfl]
    · rw [hLamBd4 v g x (not_exists.1 hx)]
  have hC := kronT.expBd64 F a₁ ρ hT hwt (.inr ()) (fun m:M => m) (fun g m => hρ (.inr ()) g (i₀, m)) q hG
  have hrange:Set.range a₁.y = Set.range a.y := by
    refine (Set.Sum.elim_range _ _).trans (Set.union_eq_left.2 ?_)
    rintro _ ⟨u, rfl⟩
    exact ⟨v₀, rfl⟩
  rw [vleft2 a₁.y a.y hrange, vleft2 (Sum.elim a₁.y q) (Sum.elim a.y q)
    (by rw [Set.Sum.elim_range, Set.Sum.elim_range, hrange])] at hC
  have himgAux:(a₁.recGt (.inr ()) (fun m:M => m) q).ZXH (ext a (fun s => μ s.1) φ Prod.snd q) := by
    refine (h₁.recGt _ _ q).evalNe (lab_4 _ q) ?_ fun s =>
      (((inl6 _ _ q s).trans (lab6 _ y₀ s)).trans (lab6 _ q s).symm).le
    rintro ((v | u) | p)
    exacts [(labCondGt v).ext _ _, hk.ext _ _, labCondLab _ q p]
  exact (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)).trans (hC.trans (himgAux.sumLeCard F hG))
end action
end APF.FlatR.PropFlat
end
end

/- P.M12880 -/
section
open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR
variable {A B ι κ:Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F:Flat)
open Classical in
/-- 由L和X构造labGtRec -/
def mvMat.labGtRec (e:mvMat A) {Q:Type} [Fintype Q] (M:Q → Type) [∀ p, Fintype (M p)] (lab: ∀ p, A → M p)
    (q:Q → EuPl):mvMat A where
  L := e.L ⊕ Q
  X := Sum.rec e.X M
  hFinPlaceE := Sum.rec e.hFinPlaceE inferInstance
  T ω z := if ∀ p, z (.inr p) = lab p ω then e.T ω fun l => z (.inl l) else 0
  d := Sum.elim e.d q
  wt := Sum.rec e.wt fun _ _ => 0
  finsuppStrictBd := e.finsuppStrictBd
/-- 要求存在Q满足各项条件 -/
def mvMat.LabHull (e' e:mvMat A):Prop :=
  ∃ (Q:Type) (_:Fintype Q) (M:Q → Type) (_: ∀ p, Fintype (M p)) (lab: ∀ p, A → M p) (q:Q → EuPl),
    e'.ZXH (e.labGtRec M lab q) ∧ ∀ p, ∃ (S:Set e.L) (r: ∀ l, e.X l → M p), q p ∈ convexHull ℝ (e.d '' S) ∧
      ∀ ω x, e.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = lab p ω
/-- 要求存在Q满足有界条件 -/
def mvMat.ZXCondL (R:ℝ) (e' e:mvMat A):Prop :=
  ∃ (Q:Type) (_:Fintype Q) (q:Q → EuPl), (∀ p, ‖q p‖ ≤ R) ∧ e'.ZXH (e.labGtRec (fun _ => Unit) (fun _ _ => ()) q)
namespace mvMat
section tell
variable {A B:Type} {Q:Type} [Fintype Q] {M:Q → Type} [∀ p, Fintype (M p)]
/-- 把T化为积 -/
private theorem labEqEval (e:mvMat A) (lab: ∀ p, A → M p) (q:Q → EuPl) (ω z) :
    (e.labGtRec M lab q).T ω z = eval3 (∀ p, z (.inr p) = lab p ω)*e.T ω fun l => z (.inl l) := eval5 _
/-- 将suppLeUniv写作e.suppLeUniv值 -/
private theorem labEqInl2 (e:mvMat A) (lab: ∀ p, A → M p) (q:Q → EuPl) (z) :
    (e.labGtRec M lab q).suppLeUniv z = e.suppLeUniv fun l => z (.inl l) := by
  refine congrArg (· + e.finsuppStrictBd) ((Fintype.sum_sum_type fun l => (e.labGtRec M lab q).wt l (z l)).trans ?_)
  exact (congrArg _ sum_const_zero).trans (add_zero _)
/-- 由Sum.rec构造recGt -/
private def recGt (e:mvMat A) (lab: ∀ p, A → M p) (q:Q → EuPl) (ω:A) (y: ∀ l, e.X l) :
    ∀ l, (e.labGtRec M lab q).X l := Sum.rec y fun p => lab p ω
/-- 将suppLeUniv写作e.suppLeUniv值 -/
private theorem inl6 (e:mvMat A) (lab: ∀ p, A → M p) (q:Q → EuPl) (ω y) :
    (e.labGtRec M lab q).suppLeUniv (recGt e lab q ω y) = e.suppLeUniv y := labEqInl2 ..
/-- 由sum_congr推得labGtRec -/
private theorem IdxMat.labGtRec {P:A → Type} [∀ ω, Fintype (P ω)] {e:mvMat A} {n c} (h:e.IdxMat (P := P) n c)
    (lab: ∀ p, A → M p) (q:Q → EuPl) :
    (e.labGtRec M lab q).IdxMat (fun ω y => recGt e lab q ω (n ω y)) c := fun ω x => by
  refine (labEqEval ..).trans ((congrArg _ (h ..)).trans ((mul_sum ..).trans ?_))
  refine sum_congr rfl fun y _ => (mul_assoc ..).symm.trans (congrArg (· * _) ?_)
  refine (evalE4 _ _).symm.trans (congrArg eval3 (propext ⟨fun H => funext ?_, ?_⟩))
  · rintro (l | p)
    exacts [congrFun H.2 l, H.1 p]
  · rintro rfl
    exact ⟨fun _ => rfl, rfl⟩
/-- 推出e.ZXH (e.labGtRec M lab q) -/
private theorem lab10 (e:mvMat A) (lab: ∀ p, A → M p) (q:Q → EuPl):e.ZXH (e.labGtRec M lab q) :=
  ((IdxMat.self e).detLog ((IdxMat.self e).labGtRec lab q) (fun l _ _ _ _ h => h (.inl l) rfl)
    fun _ _ => (inl6 ..).ge).evalNe fun l => .inr ⟨.inl l, rfl⟩
/-- 由add195推得labLab -/
private theorem labLab {Q':Type} [Fintype Q'] {M':Q' → Type} [∀ p, Fintype (M' p)] (e:mvMat A) (f:mvMat B)
    (lab: ∀ p, A → M p) (q:Q → EuPl) (lab': ∀ p, B → M' p) (q':Q' → EuPl) {N:Q ⊕ Q' → Type} {_: ∀ p, Fintype (N p)}
    (lb: ∀ p, A × B → N p) (h: ∀ p ω ω', lb (.inl p) ω = lb (.inl p) ω' → lab p ω.1 = lab p ω'.1)
    (h': ∀ p ω ω', lb (.inr p) ω = lb (.inr p) ω' → lab' p ω.2 = lab' p ω'.2) :
    ((e.labGtRec M lab q).mul (f.labGtRec M' lab' q')).ZXH ((e.mul f).labGtRec N lb (Sum.elim q q')) := by
  refine ((((IdxMat.self e).labGtRec lab q).mul ((IdxMat.self f).labGtRec lab' q')).detLog
    (((IdxMat.self e).mul (IdxMat.self f)).labGtRec lb _) ?_ fun ω y => le_of_eq ?_).evalNe ?_
  · rintro ((l | p) | (l | p)) ω y ω' y' H
    exacts [H (.inl (.inl l)) rfl, h p ω ω' (H (.inr (.inl p)) rfl), H (.inl (.inr l)) rfl,
      h' p ω ω' (H (.inr (.inr p)) rfl)]
  · rw [add195, inl6, inl6, inl6, add195]
  · rintro ((l | p) | (l | p))
    exacts [.inr ⟨.inl (.inl l), rfl⟩, .inr ⟨.inr (.inl p), rfl⟩, .inr ⟨.inl (.inr l), rfl⟩,
      .inr ⟨.inr (.inr p), rfl⟩]
/-- 由同余性证明labGt8 -/
private theorem labGt8 (a:ι → mvMat A) {Q:ι → Type} [∀ i, Fintype (Q i)] {M: ∀ i, Q i → Type}
    [∀ i p, Fintype (M i p)] (lab: ∀ i p, A → M i p) (q: ∀ i, Q i → EuPl) {N:(Σ i, Q i) → Type}
    [∀ p, Fintype (N p)] (lb: ∀ p, ι × A → N p)
    (h: ∀ i p ω ω', lb ⟨i, p⟩ ω = lb ⟨i, p⟩ ω' → ω.1 = i → ω'.1 = i ∧ lab i p ω.2 = lab i p ω'.2) :
    (detCol fun i => (a i).labGtRec (M i) (lab i) (q i)).ZXH ((detCol a).labGtRec N lb fun p => q p.1 p.2) := by
  let a' := fun i => (a i).labGtRec (M i) (lab i) (q i)
  have toLexE (i l j ω) (y: ∀ l, (a j).X l) :
      supId a' j (recGt (a j) (lab j) (q j) ω y) (some ⟨i, .inl l⟩) = supId a j y (some ⟨i, l⟩) := by
    by_cases hj:i = j
    · subst hj
      exact (sup4 (a := a') _ _).trans (sup4 y l).symm
    · exact (supEqNone (a := a') _ hj _).trans (supEqNone y hj l).symm
  have new (i p ω) (y: ∀ l, (a i).X l) :
      supId a' i (recGt (a i) (lab i) (q i) ω y) (some ⟨i, .inr p⟩) = some (lab i p ω) := sup4 (a := a') _ _
  refine ((IdxMat.detCol fun i => (IdxMat.self (a i)).labGtRec (lab i) (q i)).detLog
    ((IdxMat.detCol fun i => IdxMat.self (a i)).labGtRec lb _) ?_ fun ω y => le_of_eq ?_).evalNe ?_
  · rintro (_ | ⟨i, l | p⟩) ⟨j, ω⟩ y ⟨j', ω'⟩ y' H
    · exact H (.inl none) rfl
    · exact (toLexE i l j ω y).trans ((H (.inl (some ⟨i, l⟩)) rfl).trans (toLexE i l j' ω' y').symm)
    · have H' := H (.inr ⟨i, p⟩) rfl
      by_cases hj:j = i
      · obtain ⟨hj', e⟩ := h i p _ _ H' hj
        subst hj
        obtain rfl:j' = j := hj'
        exact (new _ p ω y).trans ((congrArg some e).trans (new _ p ω' y').symm)
      · have hj':j' ≠ i := fun hj' => hj (h i p _ _ H'.symm hj').1
        exact (supEqNone (a := a') _ (Ne.symm hj) _).trans (supEqNone (a := a') _ hj'.symm _).symm
  · exact (supE3 (a := a') _).trans ((inl6 ..).trans ((inl6 ..).trans (supE3 y)).symm)
  · rintro (_ | ⟨i, l | p⟩)
    exacts [.inl rfl, .inr ⟨.inl (some ⟨i, l⟩), rfl⟩, .inr ⟨.inr ⟨i, p⟩, rfl⟩]
/-- 反证证使r l (x l)与lab ω相等 -/
private theorem lab25 (e:mvMat A) {N:Type} [Nonempty N] (lab:A → N) (S:Set e.L)
    (h: ∀ l ∈ S, ∃ r:e.X l → N, ∀ ω x, e.T ω x ≠ 0 → r (x l) = lab ω) :
    ∃ r: ∀ l, e.X l → N, ∀ ω x, e.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = lab ω := by
  have h' (l): ∃ r:e.X l → N, l ∈ S → ∀ ω x, e.T ω x ≠ 0 → r (x l) = lab ω := by
    by_cases hl:l ∈ S
    · exact (h l hl).imp fun _ hr _ => hr
    · exact ⟨fun _ => Classical.arbitrary N, fun hl' => absurd hl' hl⟩
  choose r hr using h'
  exact ⟨r, fun ω x hx l hl => hr l hl ω x hx⟩
end tell
end mvMat
section
omit [Fintype A] in
/-- 高斯模型中有e'.LabHull e -/
theorem mvMat.ZXH.emptyElim {e e':mvMat A} (h:e'.ZXH e):e'.LabHull e :=
  ⟨Empty, inferInstance, fun _ => Unit, inferInstance, fun _ _ => (), Empty.elim, h.trans (mvMat.lab10 ..),
    fun p => p.elim⟩
omit [Fintype A] in
/-- 高斯模型中有e'.ZXCondL R e -/
theorem mvMat.ZXH.emptyElim4 {e e':mvMat A} (h:e'.ZXH e) (R:ℝ):e'.ZXCondL R e :=
  ⟨Empty, inferInstance, Empty.elim, fun p => p.elim, h.trans (mvMat.lab10 ..)⟩
omit [Fintype A] in
/-- 推出(e'.up c).LabHull (e.up c) -/
theorem mvMat.LabHull.up {e e':mvMat A} (h:e'.LabHull e) (c:ℝ):(e'.up c).LabHull (e.up c) :=
  let ⟨Q, _, M, _, lab, q, h, hq⟩ := h
  ⟨Q, _, M, _, lab, q, h.up le_rfl, hq⟩
omit [Fintype A] in
/-- 推出(e'.up c).ZXCondL R (e.up c) -/
theorem mvMat.ZXCondL.up {R:ℝ} {e e':mvMat A} (h:e'.ZXCondL R e) (c:ℝ):(e'.up c).ZXCondL R (e.up c) :=
  let ⟨Q, _, q, hq, h⟩ := h
  ⟨Q, _, q, hq, h.up le_rfl⟩
omit [Fintype A] [Fintype B] in
/-- 推出(e'.mul f').LabHull (e.mul f) -/
theorem mvMat.LabHull.mul {e e':mvMat A} {f f':mvMat B} (h:e'.LabHull e) (h':f'.LabHull f) :
    (e'.mul f').LabHull (e.mul f) := by
  obtain ⟨Q, _, M, _, lab, q, h, hq⟩ := h
  obtain ⟨Q', _, M', _, lab', q', h', hq'⟩ := h'
  let N:Q ⊕ Q' → Type := Sum.rec (fun p => Option (M p)) fun p => Option (M' p)
  let fin: ∀ p, Fintype (N p) := Sum.rec (fun _ => inferInstanceAs (Fintype (Option _)))
    fun _ => inferInstanceAs (Fintype (Option _))
  let lb: ∀ p, A × B → N p := Sum.rec (fun p ω => some (lab p ω.1)) fun p ω => some (lab' p ω.2)
  refine ⟨_, inferInstance, N, fin, lb, Sum.elim q q', (h.mul h').trans (mvMat.labLab e f lab q lab' q' lb
    (fun _ _ _ => Option.some.inj) fun _ _ _ => Option.some.inj), ?_⟩
  rintro (p | p)
  · obtain ⟨S, r, hS, hr⟩ := hq p
    refine ⟨Sum.inl '' S, Sum.rec (fun l x => some (r l x)) fun _ _ => none,
      (Set.image_image (mvMat.mul _ _).d _ S).symm ▸ hS, ?_⟩
    rintro ω x hx _ ⟨l, hl, rfl⟩
    exact congrArg some (hr _ _ (left_ne_zero_of_mul hx) l hl)
  · obtain ⟨S, r, hS, hr⟩ := hq' p
    refine ⟨Sum.inr '' S, Sum.rec (fun _ _ => none) fun l x => some (r l x),
      (Set.image_image (mvMat.mul _ _).d _ S).symm ▸ hS, ?_⟩
    rintro ω x hx _ ⟨l, hl, rfl⟩
    exact congrArg some (hr _ _ (right_ne_zero_of_mul hx) l hl)
omit [Fintype A] [Fintype B] in
/-- 推出(e'.mul f').ZXCondL R (e.mul f) -/
theorem mvMat.ZXCondL.mul {R:ℝ} {e e':mvMat A} {f f':mvMat B} (h:e'.ZXCondL R e) (h':f'.ZXCondL R f) :
    (e'.mul f').ZXCondL R (e.mul f) := by
  obtain ⟨Q, _, q, hq, h⟩ := h
  obtain ⟨Q', _, q', hq', h'⟩ := h'
  exact ⟨Q ⊕ Q', inferInstance, Sum.elim q q', Sum.rec hq hq', (h.mul h').trans
    (mvMat.labLab e f _ _ _ _ _ (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl)⟩
open Classical in
omit [Fintype A] in
/-- 推出(detCol a').LabHull (detCol a) -/
private theorem mvMat.labLabGt {a a':ι → mvMat A} (h: ∀ i, (a' i).LabHull (a i)):(detCol a').LabHull (detCol a) := by
  choose Q _ M _ lab q h S r hS hr using h
  let lb (p:Σ i, Q i) (ω:ι × A):Option (M p.1 p.2) := if ω.1 = p.1 then some (lab p.1 p.2 ω.2) else none
  refine ⟨_, inferInstance, _, inferInstance, lb, fun p => q p.1 p.2, (relationGen h).trans
    (labGt8 a lab q lb fun i p ω ω' e hω => ?_), fun ⟨i, p⟩ => ?_⟩
  · have e':some (lab i p ω.2) = lb ⟨i, p⟩ ω' := (ite_eq_left hω).symm.trans e
    have hSc4:ω'.1 = i := not_not.1 fun hSc4 => by cases e'.trans (ite_eq_right hSc4)
    exact ⟨hSc4, Option.some.inj (e'.trans (ite_eq_left hSc4))⟩
  · obtain ⟨r', hr'⟩ := lab25 (detCol a) (lb ⟨i, p⟩) ((fun l => some ⟨i, l⟩) '' S i p) (by
      rintro _ ⟨l, hl, rfl⟩
      refine ⟨Option.map (r i p l), fun ⟨j, ω⟩ x hx => ?_⟩
      obtain ⟨y, rfl⟩ := strictEqVal hx
      by_cases hj:j = i
      · subst hj
        rw [sup10] at hx
        exact (congrArg _ (sup4 y l)).trans ((congrArg some (hr j p ω y hx l hl)).trans (ite_eq_left rfl).symm)
      · exact (congrArg _ (supEqNone y (Ne.symm hj) l)).trans (ite_eq_right hj).symm)
    exact ⟨_, r', (Set.image_image ..).symm ▸ hS i p, hr'⟩
end
section link
variable {F} {s G:ℝ} (hG:0 < G) (t:mvMat B) (u:mvMat A) (k:B → A → ℚ)
include hG
/-- 逐项时用基数控制ex -/
private theorem labLeExp2 {M Q:Type} [Fintype M] [Fintype Q] (lab:A → M) (q:Q → EuPl) {S:Set u.L}
    {l₀:u.L} (h₀:l₀ ∈ S) (r: ∀ l, u.X l → M) (hr: ∀ ω x, u.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = lab ω) {δ:ℝ}
    (hδ:sinA (u.d '' S ∪ Set.range q) ≤ sinA (u.d '' S)+δ) :
    (intE2 s t (u.labGtRec (fun _ => M) (fun _ => lab) q) k).ex F G ≤
      (intE2 s t u k).ex F G*Real.exp (δ*Real.log (Fintype.card M)/G) := by
  classical
  rcases isEmpty_or_nonempty A with hA | ⟨⟨dim29⟩⟩
  · rw [kronT.valEqZero84 F G (funext fun z => sum_eq_zero fun _ _ => sum_of_isEmpty _)]
    exact mul_nonneg (kronT.valNonneg16 ..) (Real.exp_pos _).le
  let a := intE2 s t u k
  let S':Finset a.V := univ.filter fun v => v ∈ Sum.inr '' S
  let c: ∀ v, a.X v → M := Sum.rec (fun _ _ => lab dim29) r
  have hc:a.ExpMul2 S' c := fun z hz => by
    obtain ⟨β, -, hβ⟩ := exists_ne_zero_of_sum_ne_zero hz
    obtain ⟨α, -, hα⟩ := exists_ne_zero_of_sum_ne_zero hβ
    have hvAux: ∀ v ∈ S', c v (z v) = lab α := fun v hvAux => by
      obtain ⟨l, hl, rfl⟩ := (mem_filter.1 hvAux).2
      exact hr α _ (right_ne_zero_of_mul hα) l hl
    exact fun v h w h' => (hvAux v h).trans (hvAux w h').symm
  have hS':Set.range (fun v:S' => a.y v) = u.d '' S := by
    ext p
    refine ⟨?_, fun ⟨l, hl, e⟩ => ⟨⟨.inr l, mem_filter.2 ⟨mem_univ _, l, hl, rfl⟩⟩, e⟩⟩
    rintro ⟨⟨v, hvAux⟩, rfl⟩
    obtain ⟨l, hl, rfl⟩ := (mem_filter.1 hvAux).2
    exact ⟨l, hl, rfl⟩
  have h₁:(intE2 s t (u.labGtRec (fun _ => M) (fun _ => lab) q) k).ZXH (a.recGt (.inr l₀) (c (.inr l₀)) q) := by
    refine kronT.ZXH.locSm (Sum.elim (Sum.map id .inl) fun p => .inr (.inr p)) ?_ (fun _ _ => 1)
      (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_) fun z _ => ?_
    · rintro ((l | l) | p) <;> rfl
    · rw [prod_const_one, one_mul]
      refine Eq.symm ((eval5 _).trans ((mul_sum ..).trans (sum_congr rfl fun β _ => (mul_sum ..).trans
        (sum_congr rfl fun α _ => (mul_left_comm ..).trans (congrArg _ (Eq.trans ?_ (mvMat.labEqEval ..).symm))))))
      by_cases hα:u.T α (fun l => z (.inr (.inl l))) = 0
      · exact (mul_eq_zero_of_right _ hα).trans (mul_eq_zero_of_right _ hα).symm
      · exact congrArg (fun m => eval3 (∀ p, z (.inr (.inr p)) = m)*_) (hr α _ hα l₀ h₀)
    · refine ((inl5 ..).trans (Eq.symm ((kronT.inl6 ..).trans ((inl5 ..).trans ?_)))).le
      exact congrArg₂ (· + ·) rfl (mvMat.labEqInl2 u (fun _ => lab) q fun l => z (.inr l)).symm
  refine (h₁.sumLeCard F hG).trans ((kronT.expBd16 F a S' c hc (mem_filter.2 ⟨mem_univ _, l₀, h₀, rfl⟩) q hG).trans ?_)
  rw [vleftEqRange, vleftEqRange, Set.Sum.elim_range, hS']
  have h₂ := kronT.valNonneg16 F G a
  have h₃ := Real.log_natCast_nonneg (Fintype.card M)
  gcongr
  linarith
/-- 对D归纳估计ex的上界 -/
private theorem labReflLe {u':mvMat A} (h:u'.LabHull u):(intE2 s t u' k).ex F G ≤ (intE2 s t u k).ex F G := by
  classical
  obtain ⟨Q, _, M, _, lab, q, h, hq⟩ := h
  refine ((zX4 (mvMat.ZXH.reflA t) h k).sumLeCard F hG).trans ?_
  rcases isEmpty_or_nonempty A with hA | ⟨⟨dim29⟩⟩
  · rw [kronT.valEqZero84 F G (funext fun z => sum_eq_zero fun _ _ => sum_of_isEmpty _)]
    exact kronT.valNonneg16 ..
  suffices H: ∀ D:Finset Q, (intE2 s t (u.labGtRec M (D.piecewise lab fun p _ => lab p dim29) q) k).ex F G ≤
      (intE2 s t u k).ex F G by simpa using H univ
  intro D
  induction D using Finset.induction_on with
  | empty =>
    refine (shiftUncurry (mvMat.Loc.reflA t) (((mvMat.IdxMat.self u).labGtRec _ q).detLog (mvMat.IdxMat.self u) ?_
      fun _ _ => (mvMat.inl6 ..).le) k).evalNe.sumLeCard F hG
    rintro (l | p) ω y ω' y' H
    exacts [H l rfl, rfl]
  | insert p D hp ih =>
    obtain ⟨S, r, hS, hr⟩ := hq p
    obtain ⟨_, l₀, h₀, -⟩:(u.d '' S).Nonempty := convexHull_nonempty_iff.1 ⟨_, hS⟩
    let lb := D.piecewise lab fun p _ => lab p dim29
    have hbdAux:Bornology.IsBounded (u.d '' S) := (S.toFinite.image _).isBounded
    have h₁ := labLeExp2 (F := F) (s := s) hG t (u.labGtRec M lb q) k (lab p) (fun _:Unit => q p)
      (S := Sum.inl '' S) ⟨l₀, h₀, rfl⟩ (Sum.rec r fun _ _ => lab p dim29) (δ := 0) (by
        rintro ω x hx _ ⟨l, hl, rfl⟩
        exact hr ω _ (right_ne_zero_of_mul ((mvMat.labEqEval ..).symm.trans_ne hx)) l hl) (by
        rw [add_zero, show (u.labGtRec M lb q).d '' (Sum.inl '' S) = u.d '' S from Set.image_image ..,
          ← convexHullE hbdAux]
        exact eqEmptyNonnegLe (Set.union_subset (subset_convexHull ..) (Set.range_subset_iff.2 fun _ => hS))
          (isBounded_convexHull.2 hbdAux))
    rw [zero_mul, zero_div, Real.exp_zero, mul_one] at h₁
    refine le_trans ((shiftUncurry (mvMat.Loc.reflA t) (((mvMat.IdxMat.self u).labGtRec _ q).detLog
      (((mvMat.IdxMat.self u).labGtRec lb q).labGtRec _ _) ?_ fun _ _ => le_of_eq ?_) k).evalNe.sumLeCard F hG) (h₁.trans ih)
    · rintro (l | p') ω y ω' y' H
      · exact H (.inl (.inl l)) rfl
      · change (insert p D).piecewise lab (fun p _ => lab p dim29) p' ω =
          (insert p D).piecewise lab (fun p _ => lab p dim29) p' ω'
        by_cases hp':p' = p
        · subst hp'
          rw [piecewise_insert_self]
          exact H (.inr ()) rfl
        · rw [piecewise_insert_of_ne _ _ _ hp']
          exact H (.inl (.inr p')) rfl
    · rw [mvMat.inl6, mvMat.inl6, mvMat.inl6]
/-- 用基数控制ex -/
private theorem expBd150 {R:ℝ} (hR:0 ≤ R) {a a':ι → mvMat A} (h: ∀ i, (a' i).ZXCondL R (a i))
    (k:B → ι × A → ℚ):(intE2 s t (mvMat.detCol a') k).ex F G ≤
      (intE2 s t (mvMat.detCol a) k).ex F G*Real.exp (7*R*Real.log (Fintype.card ι)/G) := by
  choose Q _ q hq h using h
  refine ((zX4 (mvMat.ZXH.reflA t) ((mvMat.relationGen h).trans (mvMat.labGt8 a _ q (N := fun _ => ι)
    (fun _ => Prod.fst) fun i p ω ω' e hω => ⟨e.symm.trans hω, rfl⟩)) k).sumLeCard F hG).trans ?_
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [kronT.valEqZero84 F G (funext fun z => sum_eq_zero fun _ _ => sum_of_isEmpty _)]
    exact mul_nonneg (kronT.valNonneg16 ..) (Real.exp_pos _).le
  refine labLeExp2 hG t (mvMat.detCol a) k Prod.fst _ (S := {none}) rfl
    (Option.rec id fun _ _ => Classical.arbitrary ι) ?_ ?_
  · rintro ω x hx _ rfl
    exact not_not.1 (mt mvMat.valEqZero88 hx)
  · refine (addBd43 (Set.toFinite _).isBounded hR ?_).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (Real.pi_le_four.trans (by norm_num)) hR) _)
    rintro _ (hp | ⟨p, rfl⟩)
    · exact ⟨_, hp, (dist_self _).trans_le hR⟩
    · exact ⟨0, ⟨none, rfl, rfl⟩, (dist_zero_right _).trans_le (hq p.1 p.2)⟩
end link
/-- 改写估计ex的上界 -/
theorem expLeNonnegLeftLe {s G:ℝ} (hG:0 < G) {b b':κ → mvMat A} {a a':ι → mvMat A} (hb: ∀ k, (b' k).LabHull (b k))
    (ha: ∀ i, (a' i).LabHull (a i)) (m:Matrix κ ι ℚ):(adjE s b' a' m).ex F G ≤ (adjE s b a m).ex F G := by
  rw [adjE, adjE, kronT.exp8, kronT.exp8]
  refine mul_le_mul_of_nonneg_left ((labReflLe hG _ _ _ (mvMat.labLabGt ha)).trans ?_) (Real.exp_pos _).le
  rw [addZeroCasesGt, addZeroCasesGt F G s (mvMat.detCol b)]
  exact labReflLe hG _ _ _ (mvMat.labLabGt hb)
/-- 用基数控制ex -/
theorem expBd35 {s G R:ℝ} (hG:0 < G) (hR:0 ≤ R) {b b':κ → mvMat A} {a a':ι → mvMat A}
    (hb: ∀ k, (b' k).ZXCondL R (b k)) (ha: ∀ i, (a' i).ZXCondL R (a i)) (m:Matrix κ ι ℚ) :
    (adjE s b' a' m).ex F G ≤ (adjE s b a m).ex F G *
      Real.exp (7*R*(Real.log (Fintype.card ι)+Real.log (Fintype.card κ))/G) := by
  rw [adjE, adjE, kronT.exp8, kronT.exp8, mul_assoc, add_comm (Real.log _), mul_add, add_div, Real.exp_add,
    ← mul_assoc (kronT.ex ..)]
  refine mul_le_mul_of_nonneg_left ((expBd150 hG _ hR ha _).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)) (Real.exp_pos _).le
  rw [addZeroCasesGt, addZeroCasesGt F G s (mvMat.detCol b)]
  exact expBd150 hG _ hR hb _
variable {I:Finset BinIdx} {j:ℕ} {x:PathP BinIdx} {E E':Finset ℝ}
/-- 由Option.rec构造recLab -/
private def recLab (x:PathP BinIdx) (E:Finset ℝ) (ω:DyadSample I j): ∀ l, (cProps3 I j x E).X l :=
  Option.rec ω fun e => ω.lab (x e)
/-- 由sum_unique推得recGtOne -/
private theorem recGtOne (x:PathP BinIdx) (E:Finset ℝ) :
    (cProps3 I j x E).IdxMat (fun ω (_:Unit) => recLab x E ω) fun _ _ => 1 := fun ω z => by
  rw [Fintype.sum_unique]
  refine (eval5 1).trans (congrArg (eval3 · * 1) (propext ⟨fun H => funext ?_, ?_⟩))
  · rintro (_ | e)
    exacts [H.1, H.2 e]
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩
/-- 把suppLeUniv化为相反数 -/
private theorem sumZeroZeroAddEq (z):(cProps3 I j x E).suppLeUniv z = -ioiUniv x I j :=
  (congrArg (· + _) sum_const_zero).trans (zero_add _)
/-- 按定义证明detEvalNe -/
theorem detEvalNe (h:E ⊆ E'):(cProps3 I j x E).ZXH (cProps3 I j x E') := by
  refine ((recGtOne x E).detLog (recGtOne x E') ?_ fun _ _ => ((sumZeroZeroAddEq _).trans (sumZeroZeroAddEq _).symm).le).evalNe ?_
  · rintro (_ | e) ω _ ω' _ H
    exacts [H none rfl, H (some ⟨e, h e.2⟩) rfl]
  · rintro (_ | e)
    exacts [.inl rfl, .inr ⟨some ⟨e, h e.2⟩, rfl⟩]
/-- 由单调性得x t=⊤ -/
private theorem topE63 (hx:x.FSF) (hE:Renaming2 x E) {t:ℝ} (ht:0 < t) (h: ∀ e ∈ E, e < t) :
    x t = ⊤ := by
  obtain ⟨_, hx⟩ := hx
  obtain ⟨u, hu⟩ := hx.high
  rcases le_total u t with hut | hut
  · exact top_le_iff.1 (hu.ge.trans (hx.mono hut))
  · exact (hE.2 t u ht hut fun e he => .inl (h e he)).trans hu
/-- 选取e满足e.LabHull -/
theorem exLabProps (hx:x.FSF) (hE:Renaming2 x E) (hEImpl: ∀ e ∈ E', 0 < e) {R:ℝ} (hR: ∀ e ∈ E', e*derivW j ≤ R) :
    ∃ e, (cProps3 I j x E').ZXCondL R e ∧ e.LabHull (cProps3 I j x E) := by
  classical
  let Q := {t:E' // ∃ e ∈ E, (t:ℝ) ≤ e}
  let lab (t:Q) (ω:DyadSample I j):OneMod I j := ω.lab (x t.1)
  let q (t:E'):EuPl := !₂[t*derivW j, 0]
  refine ⟨(cProps3 I j x E).labGtRec (fun _ => OneMod I j) lab fun t => q t.1, ⟨E', inferInstance, q, fun t => ?_, ?_⟩,
    Q, inferInstance, _, inferInstance, lab, _, mvMat.ZXH.reflA _, fun ⟨t, ht⟩ => ?_⟩
  · have h:0 ≤ (t:ℝ)*derivW j := mul_nonneg (hEImpl t t.2).le (Real.sqrt_nonneg _)
    simpa [q, EuclideanSpace.norm_eq, Real.sqrt_sq h] using hR t t.2
  · refine ((recGtOne x E').detLog (((recGtOne x E).labGtRec _ _).labGtRec _ q) ?_ fun _ _ => le_of_eq ?_).evalNe ?_
    · rintro (_ | t) ω _ ω' _ H
      · exact H (.inl (.inl none)) rfl
      by_cases ht: ∃ e ∈ E, (t:ℝ) ≤ e
      · exact H (.inl (.inr ⟨t, ht⟩)) rfl
      · change ω.lab (x t) = ω'.lab (x t)
        rw [topE63 hx hE (hEImpl t t.2) fun e he => lt_of_not_ge fun h => ht ⟨e, he, h⟩]
        exact funext fun i => filter_congr fun _ _ => iff_of_true trivial trivial
    · rw [mvMat.inl6, mvMat.inl6, sumZeroZeroAddEq, sumZeroZeroAddEq]
    · rintro (_ | t)
      exacts [.inl rfl, .inr ⟨.inr t, rfl⟩]
  ·
    obtain ⟨e, he, hminAux⟩ := exists_min_image (E.filter ((t:ℝ) ≤ ·)) id (ht.imp fun _ => mem_filter.2)
    obtain ⟨heE, hte⟩ := mem_filter.1 he
    have ht₀ := hEImpl t t.2
    have he₀ := hE.1 e heE
    have hxe:x t = x e := hE.2 t e ht₀ hte fun u hu => (lt_or_ge u t).imp_right fun h => hminAux u (mem_filter.2 ⟨hu, h⟩)
    refine ⟨{none, some ⟨e, heE⟩}, Option.rec (DyadSample.lab (x t)) fun _ => id, ?_, fun ω z hz => ?_⟩
    · have hq:q t = ((t:ℝ)/e) • (!₂[e*derivW j, 0]:EuPl) := by
        ext i
        fin_cases i <;> simp [q]
        field_simp
      refine Set.mem_of_eq_of_mem hq ((convex_convexHull ℝ _).smul_mem_of_zero_mem (subset_convexHull ℝ _ ?_)
        (subset_convexHull ℝ _ ?_) ⟨by positivity, (div_le_one he₀).2 hte⟩)
      exacts [⟨none, .inl rfl, rfl⟩, ⟨some ⟨e, heE⟩, .inr rfl, rfl⟩]
    · obtain ⟨h₁, h₂⟩ := evalIffP.1 (left_ne_zero_of_mul ((eval5 1).symm.trans_ne hz))
      rintro _ (rfl | rfl)
      · exact congrArg (DyadSample.lab (x t)) h₁
      · exact (h₂ ⟨e, heE⟩).trans (congrArg ω.lab hxe.symm)
end APF.FlatR
end
end

/- P.M59340 -/
section
open Finset
noncomputable section
namespace APF.FlatR.PropFlat
variable {A B ι κ:Type}
/-- 要求核对e.T ω z与haveI相等 -/
def HaveDecidable2 (e:mvMat A) (ψ:A → ∀ l, e.X l):Prop :=
  ∀ ω z, e.T ω z = haveI := Classical.propDecidable (z = ψ ω); if z = ψ ω then 1 else 0
/-- 分类得HaveDecidable2 e ψ -/
theorem notNotA {e:mvMat A} {ψ:A → ∀ l, e.X l} (h1: ∀ ω, e.T ω (ψ ω) = 1) (h0: ∀ ω z, e.T ω z ≠ 0 → z = ψ ω) :
    HaveDecidable2 e ψ := fun ω z => by
  split_ifs with h
  · rw [h, h1]
  · exact not_not.1 fun hNeA => h (h0 ω z hNeA)
/-- 按定义得e.T ω (ψ ω)=1 -/
theorem HaveDecidable2.ackMem {e:mvMat A} {ψ:A → ∀ l, e.X l} (h:HaveDecidable2 e ψ) (ω:A):e.T ω (ψ ω) = 1 :=
  (h ω _).trans (ite_eq_left rfl)
/-- 高斯模型中有z=ψ ω -/
theorem HaveDecidable2.eq {e:mvMat A} {ψ:A → ∀ l, e.X l} (h:HaveDecidable2 e ψ) {ω:A} {z} (hz:e.T ω z ≠ 0):z = ψ ω :=
  not_not.1 fun hNeA => hz ((h ω z).trans (ite_eq_right hNeA))
section tell
variable {e:mvMat A} {ψ:A → ∀ l, e.X l} {Q:Type} [Fintype Q] (M:Q → Type) [∀ p, Fintype (M p)]
  (lab: ∀ p, A → M p) (q:Q → EuPl)
/-- 由Sum.rec构造lab8 -/
def lab8 (ψ:A → ∀ l, e.X l) (ω:A): ∀ l, (e.labGtRec M lab q).X l := Sum.rec (ψ ω) fun p => lab p ω
/-- 逐点传递HaveDecidable2条件 -/
theorem HaveDecidable2.labGtRec (h:HaveDecidable2 e ψ):HaveDecidable2 (e.labGtRec M lab q) (lab8 M lab q ψ) := by
  refine notNotA (fun ω => (ite_eq_left fun _ => rfl).trans (h.ackMem ω)) fun ω z hz => ?_
  have h1: ∀ p, z (.inr p) = lab p ω := not_not.1 fun hNeA => hz (ite_eq_right hNeA)
  have h2 := h.eq fun h0 => hz ((ite_eq_left h1).trans h0)
  funext l
  rcases l with l | p
  exacts [congrFun h2 l, h1 p]
/-- 将suppLeUniv写作e.suppLeUniv值 -/
theorem labEqInl2 (ω:A):(e.labGtRec M lab q).suppLeUniv (lab8 M lab q ψ ω) = e.suppLeUniv (ψ ω) :=
  congrArg (· + e.finsuppStrictBd) <| (Fintype.sum_sum_type _).trans <| (congrArg (_ + ·) sum_const_zero).trans (add_zero _)
end tell
section detCol
variable [Fintype ι] {a:ι → mvMat A} {ψ: ∀ i, A → ∀ l, (a i).X l}
open Classical in
/-- 由Option.rec构造rec7 -/
def rec7 (a:ι → mvMat A) (ψ: ∀ i, A → ∀ l, (a i).X l) (s:ι × A): ∀ l, (mvMat.detCol a).X l :=
  Option.rec s.1 fun p => if p.1 = s.1 then some (ψ p.1 s.2 p.2) else none
/-- 按定义，把rec7化为some -/
theorem rec6 (i:ι) (ω:A) (l:(a i).L):rec7 a ψ (i, ω) (some ⟨i, l⟩) = some (ψ i ω l) :=
  ite_eq_left rfl
/-- 将rec7值化为none -/
theorem recEqNone {i j:ι} (h:j ≠ i) (ω:A) (l:(a j).L):rec7 a ψ (i, ω) (some ⟨j, l⟩) = none :=
  ite_eq_right h
/-- 用ite_eq_right推出HaveDecidable2 -/
theorem rec14 (h: ∀ i, HaveDecidable2 (a i) (ψ i)):HaveDecidable2 (mvMat.detCol a) (rec7 a ψ) := by
  classical
  refine notNotA (fun ⟨i, ω⟩ => ?_) fun ⟨i, ω⟩ z hz => ?_
  · refine (ite_eq_left rfl).trans ((ite_eq_left fun j l hj => recEqNone hj ω l).trans ?_)
    refine (sum_eq_single (ψ i ω) (fun x _ hNeA => ?_) (by simp)).trans
      ((ite_eq_left fun l => rec6 i ω l).trans ((h i).ackMem ω))
    exact ite_eq_right fun hx => hNeA (funext fun l => Option.some.inj ((hx l).symm.trans (rec6 i ω l)))
  · have h1:z none = i := not_not.1 fun hNeA => hz (ite_eq_right hNeA)
    have hz1Aux := fun h0 => hz ((ite_eq_left h1).trans h0)
    have h2: ∀ j l, j ≠ i → z (some ⟨j, l⟩) = none := not_not.1 fun hNeA => hz1Aux (ite_eq_right hNeA)
    obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero fun h0 => hz1Aux ((ite_eq_left h2).trans h0)
    have h3: ∀ l, z (some ⟨i, l⟩) = some (x l) := not_not.1 fun hNeA => hx (ite_eq_right hNeA)
    obtain rfl := (h i).eq fun h0 => hx ((ite_eq_left h3).trans h0)
    funext l
    rcases l with _ | ⟨j, l⟩
    · exact h1
    · by_cases hj:j = i
      · subst hj
        exact (h3 l).trans (rec6 j ω l).symm
      · exact (h2 j l hj).trans (recEqNone hj ω l).symm
/-- 由sum_sigma推得recE3 -/
theorem recE3 (i:ι) (ω:A):(mvMat.detCol a).suppLeUniv (rec7 a ψ (i, ω)) = (a i).suppLeUniv (ψ i ω) := by
  classical
  refine (add_zero _).trans ((Fintype.sum_option _).trans ((add_comm _ _).trans (congrArg (· + (a i).finsuppStrictBd) ?_)))
  rw [Fintype.sum_sigma, sum_eq_single i (fun j _ hj => sum_eq_zero fun l _ => ?_) (by simp)]
  · exact sum_congr rfl fun l _ => congrArg (fun o:Option _ => o.elim 0 ((a i).wt l)) (rec6 i ω l)
  · exact congrArg (fun o:Option _ => o.elim 0 ((a j).wt l)) (recEqNone hj ω l)
/-- 推出i=s'.1∧ψ i ω l=ψ i s'.2 l -/
theorem iId4 {i:ι} {ω:A} {s':ι × A} {l:(a i).L}
    (h:rec7 a ψ (i, ω) (some ⟨i, l⟩) = rec7 a ψ s' (some ⟨i, l⟩)):i = s'.1 ∧ ψ i ω l = ψ i s'.2 l := by
  obtain ⟨j, ω'⟩ := s'
  obtain rfl:i = j := not_not.1 fun hNeA => by
    cases ((rec6 i ω l).symm.trans h).trans (recEqNone hNeA ω' l)
  exact ⟨rfl, Option.some.inj (((rec6 i ω l).symm.trans h).trans (rec6 i ω' l))⟩
/-- 分类证s换成s'不改变rec7 -/
theorem recE {a':ι → mvMat A} {ψ': ∀ i, A → ∀ l, (a' i).X l} {j:ι} {l:(a j).L} {l':(a' j).L}
    (hl: ∀ ω ω', ψ' j ω l' = ψ' j ω' l' → ψ j ω l = ψ j ω' l) {s s':ι × A}
    (h:rec7 a' ψ' s (some ⟨j, l'⟩) = rec7 a' ψ' s' (some ⟨j, l'⟩)) :
    rec7 a ψ s (some ⟨j, l⟩) = rec7 a ψ s' (some ⟨j, l⟩) := by
  obtain ⟨i, ω⟩ := s
  obtain ⟨i', ω'⟩ := s'
  by_cases hi:j = i
  · subst hi
    obtain ⟨rfl, h2⟩:j = i' ∧ _ := iId4 h
    exact (rec6 j ω l).trans ((congrArg some (hl _ _ h2)).trans (rec6 j ω' l).symm)
  · have hi':j ≠ i' := by
      rintro rfl
      exact hi (iId4 h.symm).1
    exact (recEqNone hi ω l).trans (recEqNone hi' ω' l).symm
end detCol
section link
variable [Fintype A] [Fintype B] (s:ℝ) {t:mvMat B} {u:mvMat A} {χ:B → ∀ l, t.X l} {ψ:A → ∀ l, u.X l}
/-- 由Sum.rec构造rec12 -/
def rec12 (k:B → A → ℚ) (χ:B → ∀ l, t.X l) (ψ:A → ∀ l, u.X l) (σ:B × A): ∀ v, (intE2 s t u k).X v :=
  Sum.rec (χ σ.1) (ψ σ.2)
/-- 构造HaveDecidable所需见证 -/
theorem recGt7 (k:B → A → ℚ) (ht:HaveDecidable2 t χ) (hu:HaveDecidable2 u ψ) :
    HaveDecidable (intE2 s t u k) (fun σ => k σ.1 σ.2) (rec12 s k χ ψ) := fun z => by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun β _ => sum_congr rfl fun α _ => ?_
  split_ifs with h
  · subst h
    exact (congrArg₂ (k β α * · * ·) (ht.ackMem β) (hu.ackMem α)).trans (by ring)
  · by_contra hNeA
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hNeA
    refine h (funext ?_)
    rintro (v | v)
    exacts [congrFun (ht.eq (right_ne_zero_of_mul h1)) v, congrFun (hu.eq h2) v]
/-- 把suppLeUniv化为和 -/
theorem inl5 (k:B → A → ℚ) (σ:B × A) :
    (intE2 s t u k).suppLeUniv (rec12 s k χ ψ σ) = t.suppLeUniv (χ σ.1)+u.suppLeUniv (ψ σ.2) :=
  (congrArg (· + (t.finsuppStrictBd+u.finsuppStrictBd)) (Fintype.sum_sum_type _)).trans (add_add_add_comm _ _ _ _)
end link
section pair
variable [Fintype A] (s:ℝ) {t u:mvMat A} {χ:A → ∀ l, t.X l} {ψ:A → ∀ l, u.X l}
/-- 由Sum.rec构造rec9 -/
def rec9 (χ:A → ∀ l, t.X l) (ψ:A → ∀ l, u.X l) (ω:A): ∀ v, (evalEqZero s t u).X v := Sum.rec (χ ω) (ψ ω)
/-- 用h推出HaveDecidable -/
theorem recGt4 (ht:HaveDecidable2 t χ) (hu:HaveDecidable2 u ψ):HaveDecidable (evalEqZero s t u) (fun _ => 1) (rec9 s χ ψ) := by
  classical
  have h := (recGt7 s (fun β α => if β = α then 1 else 0) ht hu).restrictA (f := fun ω:A => (ω, ω))
    (fun _ _ h => congrArg Prod.fst h) fun σ hσ => ite_eq_right fun h => hσ ⟨σ.1, Prod.ext rfl h⟩
  have hμ:((fun σ:A × A => if σ.1 = σ.2 then (1:ℚ) else 0) ∘ fun ω:A => (ω, ω)) = fun _ => 1 :=
    funext fun _ => ite_eq_left rfl
  rw [hμ] at h
  exact h
/-- 把suppLeUniv化为和 -/
theorem recEqLog (ω:A) :
    (evalEqZero s t u).suppLeUniv (rec9 s χ ψ ω) = t.suppLeUniv (χ ω)+u.suppLeUniv (ψ ω)-s*Real.log (Fintype.card A) :=
  (add55 _ _ _).trans (congrArg (· + _) (inl5 s _ (ω, ω)))
end pair
section adjE
variable [Fintype A] [Fintype ι] [Fintype κ] (s:ℝ) {b:κ → mvMat A} {a:ι → mvMat A} (m:Matrix κ ι ℚ)
  {χ: ∀ k, A → ∀ l, (b k).X l} {ψ: ∀ i, A → ∀ l, (a i).X l}
/-- 由Sum.rec构造adjId6 -/
def adjId6 (χ: ∀ k, A → ∀ l, (b k).X l) (ψ: ∀ i, A → ∀ l, (a i).X l) (σ:(κ × ι) × A) :
    ∀ v, (adjE s b a m).X v := Sum.rec (rec7 b χ (σ.1.1, σ.2)) (rec7 a ψ (σ.1.2, σ.2))
/-- 用h推出HaveDecidable -/
theorem adjGt (hb: ∀ k, HaveDecidable2 (b k) (χ k)) (ha: ∀ i, HaveDecidable2 (a i) (ψ i)) :
    HaveDecidable (adjE s b a m) (fun σ => m σ.1.1 σ.1.2) (adjId6 s m χ ψ) := by
  classical
  have h := (recGt7 s (fun β α => if β.2 = α.2 then m β.1 α.1 else 0) (rec14 hb) (rec14 ha)).restrictA
    (f := fun σ:(κ × ι) × A => ((σ.1.1, σ.2), (σ.1.2, σ.2)))
    (fun _ _ h => by simp only [Prod.ext_iff] at h ⊢; exact ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩)
    fun σ hσ => ite_eq_right fun h => hσ ⟨((σ.1.1, σ.2.1), σ.1.2), Prod.ext rfl (Prod.ext rfl h)⟩
  have hμ:((fun σ:(κ × A) × ι × A => if σ.1.2 = σ.2.2 then m σ.1.1 σ.2.1 else 0) ∘
      fun σ:(κ × ι) × A => ((σ.1.1, σ.2), (σ.1.2, σ.2))) = fun σ => m σ.1.1 σ.1.2 :=
    funext fun _ => ite_eq_left rfl
  rw [hμ] at h
  exact h
/-- 把suppLeUniv化为和 -/
theorem adjEqInl (σ:(κ × ι) × A):(adjE s b a m).suppLeUniv (adjId6 s m χ ψ σ) =
    (b σ.1.1).suppLeUniv (χ _ σ.2)+(a σ.1.2).suppLeUniv (ψ _ σ.2)-s*Real.log (Fintype.card A) := by
  rw [← recE3 (ψ := χ), ← recE3 (ψ := ψ)]
  exact (add55 _ _ _).trans (congrArg (· + _) (inl5 s _ ((σ.1.1, σ.2), (σ.1.2, σ.2))))
/-- 构造LabH所需见证 -/
theorem labGtLab {M:Type} {lab:A → M} {p:EuPl}
    (h: ∀ i, ∃ l, (a i).d l = p ∧ ∀ ω ω', ψ i ω l = ψ i ω' l → lab ω = lab ω') :
    LabH (adjE s b a m) (adjId6 s m χ ψ) p fun σ => (σ.1.2, lab σ.2) := fun σ σ' hσ => by
  obtain ⟨l, hl, hlab⟩ := h σ.1.2
  obtain ⟨h1, h2⟩ := iId4 (hσ (.inr (some ⟨σ.1.2, l⟩)) hl)
  exact Prod.ext h1 (hlab _ _ h2)
/-- 构造LabH所需见证 -/
theorem labGtLab2 {M:Type} {lab:A → M} {p:EuPl}
    (h: ∀ k, ∃ l, (b k).d l = p ∧ ∀ ω ω', χ k ω l = χ k ω' l → lab ω = lab ω') :
    LabH (adjE s b a m) (adjId6 s m χ ψ) (p + !₂[0, s]) fun σ => (σ.1.1, lab σ.2) := fun σ σ' hσ => by
  obtain ⟨l, hl, hlab⟩ := h σ.1.1
  obtain ⟨h1, h2⟩ := iId4 (hσ (.inl (some ⟨σ.1.1, l⟩)) (congrArg (· + _) hl))
  exact Prod.ext h1 (hlab _ _ h2)
end adjE
end APF.FlatR.PropFlat
end
end

/- P.M58118 -/
section
open Finset
noncomputable section
namespace APF.FlatR.PropFlat
open Flat (Vleft)
variable (F:Flat) {q:ℕ}
/-- 定义CMSum -/
abbrev CMSum (n:Fin q → ℕ):Type := ∀ r, Fin (n r)
/-- 将Real.log展开为对数和 -/
theorem log56 {n:Fin q → ℕ} (hn: ∀ r, 0 < n r) :
    Real.log (Fintype.card (CMSum n)) = ∑ r, Real.log (n r) := by
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun r _ => by simpa using (hn r).ne']
  simp
open Classical in
/-- 由L和X构造recElim -/
def recElim (n:Fin q → ℕ) (p₀:EuPl) (p:Fin q → EuPl) (c:ℝ):mvMat (CMSum n) where
  L := Option (Fin q)
  X := Option.rec (∀ i, Fin (n i)) fun i => Fin (n i)
  hFinPlaceE := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω ∧ ∀ i, z (some i) = ω i then 1 else 0
  d o := o.elim p₀ p
  wt _ _ := 0
  finsuppStrictBd := c
variable {n:Fin q → ℕ}
/-- 取recElim3为Option.rec ω ω -/
def recElim3 (p₀:EuPl) (p:Fin q → EuPl) (c:ℝ) (ω:CMSum n): ∀ l, (recElim n p₀ p c).X l := Option.rec ω ω
/-- 构造HaveDecidable2所需见证 -/
theorem recElim2 (p₀:EuPl) (p:Fin q → EuPl) (c:ℝ):HaveDecidable2 (recElim n p₀ p c) (recElim3 p₀ p c) := by
  refine notNotA (fun ω => ite_eq_left ⟨rfl, fun _ => rfl⟩) fun ω z hz => ?_
  have h:z none = ω ∧ ∀ i, z (some i) = ω i := not_not.1 fun hNeA => hz (ite_eq_right hNeA)
  funext l
  rcases l with _ | r
  exacts [h.1, h.2 r]
/-- 把suppLeUniv化为c -/
theorem recEqC (p₀:EuPl) (p:Fin q → EuPl) (c:ℝ) (x):(recElim n p₀ p c).suppLeUniv x = c :=
  (congrArg (· + c) sum_const_zero).trans (zero_add c)
section units
variable {U:Type} [Fintype U] [DecidableEq U]
/-- 由V和v构造sumEqSm -/
def sumEqSm (n:Fin q → ℕ) (y:Fin q → U → EuPl):kronT where
  V := Fin q × U
  X v := Fin (n v.1)
  T x := ∑ ω:CMSum n, haveI := Classical.propDecidable (x = fun v:Fin q × U => ω v.1)
    if x = fun v:Fin q × U => ω v.1 then 1 else 0
  y v := y v.1 v.2
  wt _ _ := 0
  finsuppStrictBd := 0
/-- 按定义验证HaveDecidable -/
theorem tailGt4 (y:Fin q → U → EuPl) :
    HaveDecidable (sumEqSm n y) (fun _:CMSum n => 1) fun ω (v:Fin q × U) => ω v.1 := fun _ => rfl
/-- 推出(sumEqSm n y).suppLeUniv x=0 -/
theorem valEqZero652 (y:Fin q → U → EuPl) (x):(sumEqSm n y).suppLeUniv x = 0 := (add_zero _).trans sum_const_zero
/-- 按定义，把ex化为基数 -/
theorem expE40 [Nonempty U] (M:Type) [Fintype M] [Nonempty M] (y:U → EuPl) (G:ℝ) :
    (kronT.mvPE M y).ex F G = Real.exp (Vleft y*Real.log (Fintype.card M)/G) := by
  have hT:(kronT.mvPE M y).T ≠ 0 := fun h =>
    one_ne_zero ((ite_eq_left fun _ _ => rfl).symm.trans (congrFun h fun _ => Classical.arbitrary M))
  rw [kronT.ex, ite_eq_right hT, kronT.zEqVleft]
/-- 双向比较得(sumEqSm n y).ex F G=1 -/
theorem one181 (n:Fin 0 → ℕ) (y:Fin 0 → U → EuPl) {G:ℝ} (hG:0 < G):(sumEqSm n y).ex F G = 1 := by
  have h := (mGt Unit fun _:Unit => (0:EuPl)).reindexA (Equiv.ofUnique (CMSum n) Unit)
  have coeff52: ∀ x, (kronT.mvPE Unit fun _:Unit => (0:EuPl)).suppLeUniv x = 0 := fun _ => (add_zero _).trans sum_const_zero
  have h1 := (tailGt4 y).evalNe h (fun v:Fin 0 × U => v.1.elim0) fun _ =>
    ((valEqZero652 y _).trans (coeff52 _).symm).le
  have h2 := h.evalNe (tailGt4 y) (fun _ _ _ _ => rfl) fun _ => ((valEqZero652 y _).trans (coeff52 _).symm).ge
  rw [le_antisymm (h1.sumLeCard F hG) (h2.sumLeCard F hG), expE40]
  simp
/-- 对r归纳，把ex化为积 -/
theorem tail3 [Nonempty U] (n:Fin (q+1) → ℕ) (y:Fin (q+1) → U → EuPl) {G:ℝ} (hG:0 < G) :
    (sumEqSm n y).ex F G = (kronT.mvPE (Fin (n 0)) (y 0)).ex F G*(sumEqSm (Fin.tail n) (Fin.tail y)).ex F G := by
  have h := ((mGt (Fin (n 0)) (y 0)).mul (tailGt4 (n := Fin.tail n) (Fin.tail y))).reindexA
    (Fin.consEquiv fun r => Fin (n r)).symm
  have hμ:((fun _:Fin (n 0) × CMSum (Fin.tail n) => (1:ℚ)*1) ∘ (Fin.consEquiv fun r => Fin (n r)).symm) =
      fun _ => 1 := funext fun _ => mul_one 1
  erw [hμ] at h
  have coeff52: ∀ x, ((kronT.mvPE (Fin (n 0)) (y 0)).mul (sumEqSm (Fin.tail n) (Fin.tail y))).suppLeUniv x = 0 := fun x => by
    refine (congrArg₂ (· + ·) (sum_eq_zero ?_) (add_zero 0)).trans (add_zero 0)
    rintro (v | v) - <;> rfl
  have h1 := (tailGt4 y).evalNe h ?_ fun _ => ((valEqZero652 y _).trans (coeff52 _).symm).le
  have h2 := h.evalNe (tailGt4 y) ?_ fun _ => ((valEqZero652 y _).trans (coeff52 _).symm).ge
  · rw [le_antisymm (h1.sumLeCard F hG) (h2.sumLeCard F hG), kronT.mul46]
  · rintro (u | ⟨r, u⟩) ω ω' hω
    exacts [hω (0, u) rfl, hω (r.succ, u) rfl]
  · rintro ⟨r, u⟩ ω ω' hω
    induction r using Fin.cases with
    | zero => exact hω (.inl u) rfl
    | succ r => exact hω (.inr (r, u)) rfl
/-- 对q归纳，把ex化为指数 -/
theorem exp113 [Nonempty U] (hn: ∀ r, 0 < n r) (y:Fin q → U → EuPl) {G:ℝ} (hG:0 < G) :
    (sumEqSm n y).ex F G = Real.exp ((∑ r, Vleft (y r)*Real.log (n r))/G) := by
  induction q with
  | zero => simp [one181 F n y hG]
  | succ q ih =>
    have:Nonempty (Fin (n 0)) := ⟨⟨0, hn 0⟩⟩
    rw [tail3 F n y hG, expE40, ih (n := Fin.tail n) (fun r => hn r.succ), Fin.sum_univ_succ, add_div, Real.exp_add,
      Fintype.card_fin]
    rfl
end units
/-- 逐点，把ex化为指数 -/
theorem recEqExp (hn: ∀ r, 0 < n r) (s:ℝ) (p₀ p₀':EuPl) (p p':Fin q → EuPl) (c c':ℝ) {G:ℝ}
    (hG:0 < G) :
    (evalEqZero s (recElim n p₀' p' c') (recElim n p₀ p c)).ex F G = Real.exp ((c'+c +
      ∑ r, (Vleft ![p₀, p r, p₀' + !₂[0, s], p' r + !₂[0, s]]-s)*Real.log (n r))/G) := by
  let y:Fin q → Fin 4 → EuPl := fun r => ![p₀, p r, p₀' + !₂[0, s], p' r + !₂[0, s]]
  have hp := recGt4 s (recElim2 (n := n) p₀' p' c') (recElim2 p₀ p c)
  have hu := (tailGt4 (n := n) y).up (c'+c-s*Real.log (Fintype.card (CMSum n)))
  have coeff52: ∀ ω x, (evalEqZero s (recElim n p₀' p' c') (recElim n p₀ p c)).suppLeUniv (rec9 s (recElim3 p₀' p' c') (recElim3 p₀ p c) ω) =
      ((sumEqSm n y).up (c'+c-s*Real.log (Fintype.card (CMSum n)))).suppLeUniv x := fun ω x => by
    rw [recEqLog, recEqC, recEqC]
    exact (((add55 _ _ x).trans (congrArg (· + _) (valEqZero652 y x))).trans (zero_add _)).symm
  have h1 := hp.evalNe hu ?_ fun _ => (coeff52 _ _).le
  have h2 := hu.evalNe hp ?_ fun _ => (coeff52 _ _).ge
  · rw [le_antisymm (h1.sumLeCard F hG) (h2.sumLeCard F hG), kronT.exp8, exp113 F hn y hG, ← Real.exp_add, ← add_div,
      log56 hn]
    simp only [sub_mul, sum_sub_distrib, mul_sum, y]
    congr 2
    ring
  · rintro ⟨r, u⟩ ω ω' hω
    fin_cases u
    exacts [congrFun (hω (.inr none) rfl) r, hω (.inr (some r)) rfl, congrFun (hω (.inl none) rfl) r,
      hω (.inl (some r)) rfl]
  · rintro ((_ | r) | _ | r) ω ω' hω
    exacts [funext fun r => hω (r, 2) rfl, hω (r, 3) rfl, funext fun r => hω (r, 0) rfl, hω (r, 1) rfl]
/-- 用积控制ex -/
theorem adjBd9 {ι κ:Type} [Fintype ι] [Fintype κ] (s:ℝ) (m:Matrix κ ι ℚ) (p₀:EuPl)
    (p p':ι → Fin q → EuPl) (c c':ι → ℝ) (t t':κ → Fin q → EuPl) (d d':κ → ℝ) {θ:ℝ}
    (hθ:θ ∈ Set.Icc (0:ℝ) 1) {G:ℝ} (hG:0 < G) :
    (adjE s (fun k => recElim n p₀ ((1-θ) • t k+θ • t' k) ((1-θ)*d k+θ*d' k))
        (fun i => recElim n p₀ ((1-θ) • p i+θ • p' i) ((1-θ)*c i+θ*c' i)) m).ex F G ≤
      (adjE s (fun k => recElim n p₀ (t k) (d k)) (fun i => recElim n p₀ (p i) (c i)) m).ex F G^(1-θ) *
        (adjE s (fun k => recElim n p₀ (t' k) (d' k)) (fun i => recElim n p₀ (p' i) (c' i)) m).ex F G^θ := by
  let P := adjE s (fun k => recElim n p₀ (t k) (d k)) (fun i => recElim n p₀ (p i) (c i)) m
  let P' := adjE s (fun k => recElim n p₀ (t' k) (d' k)) (fun i => recElim n p₀ (p' i) (c' i)) m
  let adjoinIdentityRecElim := adjE s (fun k => recElim n p₀ ((1-θ) • t k+θ • t' k) ((1-θ)*d k+θ*d' k))
    (fun i => recElim n p₀ ((1-θ) • p i+θ • p' i) ((1-θ)*c i+θ*c' i)) m
  let y':P.V → EuPl := P'.y
  let w': ∀ v, P.X v → ℝ := P'.wt
  have hMatGt2: ∀ x:EuPl, x = (1-θ) • x+θ • x := fun x => by module
  have hy:adjoinIdentityRecElim.y = (1-θ) • P.y+θ • y' := by
    funext v
    rcases v with (_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩
    · exact hMatGt2 _
    · exact hMatGt2 _
    · change (1-θ) • t k r+θ • t' k r + !₂[0, s] = (1-θ) • (t k r + !₂[0, s])+θ • (t' k r + !₂[0, s])
      module
    · exact hMatGt2 _
    · exact hMatGt2 _
    · rfl
  have hzeroA: ∀ {X:Type} (o:Option X), o.elim (0:ℝ) (fun _ => 0) =
      (1-θ)*o.elim (0:ℝ) (fun _ => 0)+θ*o.elim (0:ℝ) fun _ => 0 := by
    rintro X (_ | x) <;> simp
  have hw:adjoinIdentityRecElim.wt = (1-θ) • P.wt+θ • w' := by
    funext v x
    rcases v with (_ | ⟨k, l⟩) | _ | ⟨i, l⟩
    exacts [rfl, hzeroA x, rfl, hzeroA x]
  have h0:adjoinIdentityRecElim.finsuppStrictBd = (1-θ)*P.finsuppStrictBd+θ*P.finsuppStrictBd := by
    change P.finsuppStrictBd = _
    ring
  have h := kronT.addLePow11 F P P.y y' P.wt w' P.finsuppStrictBd P.finsuppStrictBd hθ hG
  rw [← hy, ← hw, ← h0] at h
  exact h
end APF.FlatR.PropFlat
end
end

/- P.M34255 -/
section
open Finset
noncomputable section
namespace APF.FlatR.PropFlat
open Flat (Vleft)
/-- 定义mvPPoly -/
def mvPPoly (δ:ℝ):EuPl := !₂[-δ, 0]
/-- 用向量定义expNonneg7 -/
def expNonneg7 (δ:ℝ):Fin 2 → EuPl := ![mvPPoly δ, mvPPoly δ + !₂[0, 1]]
/-- 用向量定义rangeNonunits -/
def rangeNonunits:Fin 2 → EuPl := ![0, 0 + !₂[0, 1]]
/-- 改写得rangeNonunits=![0,!₂[0,1]] -/
private theorem zeroAddEq:rangeNonunits = ![0, !₂[0, 1]] := by rw [rangeNonunits, zero_add]
/-- 分类，把expNonneg7化为向量 -/
private theorem finCasesEq8 (δ:ℝ):expNonneg7 δ = ![!₂[-δ, 0], !₂[-δ, 1]] := by
  simp only [expNonneg7, mvPPoly]
  congr 2
  ext i
  fin_cases i <;> simp
/-- 用外延性，将差写作δ值 -/
private theorem vleft11 {δ:ℝ} (hδ:0 ≤ δ):Vleft (Sum.elim rangeNonunits (expNonneg7 δ))-Vleft rangeNonunits = δ := by
  have h0:(0:EuPl) = !₂[0, 0] := by
    ext i
    fin_cases i <;> simp
  have hr:Set.range (Sum.elim rangeNonunits (expNonneg7 δ)) = Set.range ![!₂[-δ, 0], !₂[0, 0], !₂[-δ, 1], !₂[0, 1]] := by
    rw [Set.Sum.elim_range, zeroAddEq, finCasesEq8, h0]
    ext p
    simp only [Matrix.range_cons, Matrix.range_empty, Set.mem_union, Set.mem_singleton_iff, Set.mem_empty_iff_false]
    tauto
  rw [vleft2 _ _ hr, vleftEqPow (by linarith) (by linarith) zero_le_one, zeroAddEq, vleftEqDist,
    dist_zero_left, SinCosTh.normEqPow]
  simp
  ring
/-- 分类时用差控制δ -/
private theorem vleftBd7 {V:Type} [Fintype V] {δ:ℝ} (hδ:0 ≤ δ) (y:V → EuPl) {u v:V} (hu:y u = 0)
    (hvAux:y v = 0 + !₂[0, 1]) (hy: ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ 1) :
    δ ≤ Vleft (Sum.elim y (expNonneg7 δ))-Vleft y := by
  have:Nonempty V := ⟨u⟩
  rw [zero_add] at hvAux
  conv_lhs => rw [← vleft11 hδ]
  simp only [vleftEqRange]
  refine SinCosTh.subBd13 (SinCosTh.isBddRange _) (SinCosTh.isBddRange _) (SinCosTh.isBddRange _)
    (SinCosTh.isBddRange _) fun θ => ?_
  have hmono:valEqZero7 (Set.range y) θ ≤ valEqZero7 (Set.range (Sum.elim y (expNonneg7 δ))) θ :=
    SinCosTh.rangeLeC fun w => SinCosTh.cosLeRange (Sum.elim y (expNonneg7 δ)) (.inl w) θ
  have edge7:valEqZero7 (Set.range rangeNonunits) θ = max (cosSin θ 0) (cosSin θ !₂[0, 1]) := by rw [zeroAddEq, SinCosTh.rangeEqMax]
  rcases le_total 0 (Real.cos θ) with hc | hc
  · have:valEqZero7 (Set.range (Sum.elim rangeNonunits (expNonneg7 δ))) θ ≤ valEqZero7 (Set.range rangeNonunits) θ := by
      refine SinCosTh.rangeLeC ?_
      rintro (i | i)
      · exact SinCosTh.cosLeRange rangeNonunits i θ
      · rw [edge7, finCasesEq8]
        have hneg := mul_nonneg hδ hc
        fin_cases i <;> exact SinCosTh.cosLeMax (by simpa using hneg) (by simp) (by simp)
    linarith
  · have h1:valEqZero7 (Set.range y) θ ≤ valEqZero7 (Set.range rangeNonunits) θ := edge7 ▸ SinCosTh.rangeLeC fun w =>
      SinCosTh.cosLeMax (mul_nonpos_of_nonneg_of_nonpos (hy w).1 hc) (hy w).2.1 (hy w).2.2
    have h2:valEqZero7 (Set.range (Sum.elim rangeNonunits (expNonneg7 δ))) θ ≤ valEqZero7 (Set.range (Sum.elim y (expNonneg7 δ))) θ := by
      refine SinCosTh.rangeLeC ?_
      rintro (i | i)
      · rw [zeroAddEq]
        fin_cases i
        exacts [hu ▸ SinCosTh.cosLeRange (Sum.elim y (expNonneg7 δ)) (.inl u) θ,
          hvAux ▸ SinCosTh.cosLeRange (Sum.elim y (expNonneg7 δ)) (.inl v) θ]
      · exact SinCosTh.cosLeRange (Sum.elim y (expNonneg7 δ)) (.inr i) θ
    linarith
/-- 将差写作δ值 -/
private theorem vleft9 {δ:ℝ} (hδ:0 ≤ δ) (t:EuPl) :
    Vleft (Sum.elim (fun _:Unit => 0+t) fun _:Unit => mvPPoly δ+t)-Vleft (fun _:Unit => 0+t) = δ := by
  have hr:Set.range (Sum.elim (fun _:Unit => 0+t) fun _:Unit => mvPPoly δ+t) = Set.range ![0+t, mvPPoly δ+t] := by
    rw [Set.Sum.elim_range, Set.range_const, Set.range_const, Matrix.range_cons, Matrix.range_cons,
      Matrix.range_empty, Set.union_empty]
  rw [vleft2 _ _ hr, vleftEqDist, vleftEqZero, dist_add_right, dist_zero_left, SinCosTh.normEqPow]
  simp [mvPPoly, Real.sqrt_sq hδ]
/-- 用外延性证0:EuPl属于segment -/
private theorem segmentMem2 {δ x:ℝ} (hδ:0 < δ) (hx:0 ≤ x) :
    (0:EuPl) ∈ segment ℝ (mvPPoly δ) !₂[x, 0] := by
  have hpos:0 < x+δ := by linarith
  refine ⟨x/(x+δ), δ/(x+δ), by positivity, by positivity, by field_simp, ?_⟩
  ext i
  fin_cases i
  · simp [mvPPoly]; ring
  · simp [mvPPoly]
variable (F:Flat) {q:ℕ} {n:Fin q → ℕ} {ι κ:Type} [Fintype ι] [Fintype κ] (m:Matrix κ ι ℚ)
/-- 定义axA -/
def axA (x:Fin q → ℝ) (r:Fin q):EuPl := !₂[x r, 0]
/-- 由adjE构造adj12 -/
abbrev adj12 (n:Fin q → ℕ) (m:Matrix κ ι ℚ) (p₀:EuPl) (z:κ → Fin q → ℝ) (d:κ → ℝ) (x:ι → Fin q → ℝ)
    (c:ι → ℝ):kronT :=
  adjE 1 (fun k => recElim n p₀ (axA (z k)) (d k)) (fun i => recElim n p₀ (axA (x i)) (c i)) m
/-- 由adjId6构造adj14 -/
abbrev adj14 (n:Fin q → ℕ) (m:Matrix κ ι ℚ) (p₀:EuPl) (z:κ → Fin q → ℝ) (d:κ → ℝ) (x:ι → Fin q → ℝ)
    (c:ι → ℝ):(κ × ι) × CMSum n → ∀ v, (adj12 n m p₀ z d x c).X v :=
  adjId6 1 m (fun k => recElim3 p₀ (axA (z k)) (d k)) fun i => recElim3 p₀ (axA (x i)) (c i)
variable (z:κ → Fin q → ℝ) (d:κ → ℝ) (x:ι → Fin q → ℝ) (c:ι → ℝ)
/-- 验证高斯模型的HaveDecidable -/
theorem adjGt3 (p₀:EuPl):HaveDecidable (adj12 n m p₀ z d x c) (fun σ => m σ.1.1 σ.1.2) (adj14 n m p₀ z d x c) :=
  adjGt 1 m (fun _ => recElim2 _ _ _) fun _ => recElim2 _ _ _
/-- 把suppLeUniv化为和 -/
theorem adjEqLog (p₀:EuPl) (σ):(adj12 n m p₀ z d x c).suppLeUniv (adj14 n m p₀ z d x c σ) =
    d σ.1.1+c σ.1.2-1*Real.log (Fintype.card (CMSum n)) := by
  rw [adjEqInl, recEqC, recEqC]
/-- 比较rec7第3个输入 -/
private theorem recE4 {A:Type} {a:ι → mvMat A} (ψ: ∀ i, A → ∀ l, (a i).X l) {i i':ι} {ω ω':A}
    (hi:i = i') (hω:ω = ω') (l):rec7 a ψ (i, ω) l = rec7 a ψ (i', ω') l := by rw [hi, hω]
/-- 定义adj23 -/
abbrev adj23 (n:Fin q → ℕ) (m:Matrix κ ι ℚ) (δ:ℝ) (z:κ → Fin q → ℝ) (d:κ → ℝ) (x:ι → Fin q → ℝ)
    (c:ι → ℝ):kronT :=
  ext (adj12 n m 0 z d x c) (fun σ => m σ.1.1 σ.1.2) (adj14 n m 0 z d x c) Prod.snd (expNonneg7 δ)
/-- 为Equiv.Perm给出IsPretransitive -/
instance:MulAction.IsPretransitive (∀ r, Equiv.Perm (Fin (n r))) (CMSum n) :=
  ⟨fun ω ω' => ⟨fun r => Equiv.swap (ω r) (ω' r), funext fun _ => Equiv.swap_apply_left _ _⟩⟩
/-- 用ex控制基数 -/
theorem adjBd10 {δ:ℝ} (hδ:0 ≤ δ) (hz: ∀ k r, 0 ≤ z k r) (hx: ∀ i r, 0 ≤ x i r) {G:ℝ} (hG:0 < G) :
    (adj12 n m 0 z d x c).ex F G*Real.exp (δ*Real.log (Fintype.card (CMSum n))/G) ≤
      (adj23 n m δ z d x c).ex F G := by
  have hC := HaveDecidable.expBd61 F (Γ := ∀ r, Equiv.Perm (Fin (n r))) (μ := fun σ:κ × ι => m σ.1 σ.2)
    (adjGt3 (n := n) m z d x c 0) ?_ ?_ (.inr none)
    ((labGtLab 1 m (lab := id) fun _ => ⟨none, rfl, fun _ _ h => h⟩).mono fun _ _ h => (Prod.ext_iff.1 h).2)
    (expNonneg7 δ) hG
  · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (kronT.valNonneg16 F G _)) hC
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)) hG.le
    refine vleftBd7 hδ _ (u := .inr none) (v := .inl none) rfl rfl ?_
    have top: ∀ p:EuPl, 0 ≤ p 0 → p 1 = 0 → let p':EuPl := p + !₂[0, 1]; 0 ≤ p' 0 ∧ 0 ≤ p' 1 ∧ p' 1 ≤ 1 :=
      fun p h0 h1 => by simp [h0, h1]
    have low: ∀ p:EuPl, 0 ≤ p 0 → p 1 = 0 → 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 := fun p h0 h1 => by simp [h0, h1]
    rintro ((_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩)
    exacts [top 0 le_rfl rfl, top 0 le_rfl rfl, top _ (hz k r) rfl, low 0 le_rfl rfl, low 0 le_rfl rfl,
      low _ (hx i r) rfl]
  · have hg: ∀ (g: ∀ r, Equiv.Perm (Fin (n r))) (p:Fin q → EuPl) (c:ℝ) l (ω ω':CMSum n),
        recElim3 0 p c ω l = recElim3 0 p c ω' l → recElim3 0 p c (g • ω) l = recElim3 0 p c (g • ω') l := by
      rintro g p c (_ | r) ω ω' h
      exacts [congrArg (g • · : CMSum n → CMSum n) h, congrArg (g r) h]
    rintro ((_ | ⟨k, l⟩) | _ | ⟨i, l⟩) g σ σ' h
    · exact h
    · exact recE (ψ := fun k ω => recElim3 (n := n) 0 (axA (z k)) (d k) (g • ω))
        (ψ' := fun k => recElim3 (n := n) 0 (axA (z k)) (d k)) (j := k) (s := (σ.1.1, σ.2)) (s' := (σ'.1.1, σ'.2))
        (hg g _ _ l) h
    · exact h
    · exact recE (ψ := fun i ω => recElim3 (n := n) 0 (axA (x i)) (c i) (g • ω))
        (ψ' := fun i => recElim3 (n := n) 0 (axA (x i)) (c i)) (j := i) (s := (σ.1.2, σ.2)) (s' := (σ'.1.2, σ'.2))
        (hg g _ _ l) h
  · have hzeroA: ∀ {X:Type} (o o':Option X), o.elim (0:ℝ) (fun _ => 0) = o'.elim 0 fun _ => 0 := by
      rintro X (_ | _) (_ | _) <;> rfl
    rintro ((_ | ⟨k, l⟩) | _ | ⟨i, l⟩) g σ
    exacts [rfl, hzeroA _ _, rfl, hzeroA _ _]
/-- 分类时用基数控制ex -/
theorem adjBd11 [Nonempty (CMSum n)] {δ:ℝ} (hδ:0 ≤ δ) {G:ℝ} (hG:0 < G) :
    (adj23 n m δ z d x c).ex F G ≤
      (adj12 n m 0 z d x c).ex F G*Real.exp (δ*Real.log (Fintype.card (CMSum n))/G) := by
  have h := (adjGt3 (n := n) m z d x c 0).labLeExp F Prod.snd rangeNonunits ?_ (expNonneg7 δ) hG
  · rwa [vleft11 hδ] at h
  · intro u
    fin_cases u
    · exact (labGtLab 1 m (lab := id) fun _ => ⟨none, rfl, fun _ _ h => h⟩).mono fun _ _ h => (Prod.ext_iff.1 h).2
    · exact (labGtLab2 1 m (lab := id) fun _ => ⟨none, rfl, fun _ _ h => h⟩).mono fun _ _ h => (Prod.ext_iff.1 h).2
/-- 用labGtRec定义recElim5 -/
abbrev recElim5 (n:Fin q → ℕ) (δ:ℝ) (x:Fin q → ℝ) (c:ℝ):mvMat (CMSum n) :=
  (recElim n (mvPPoly δ) (axA x) c).labGtRec (fun r => Fin (n r)) (fun r ω => ω r) fun _ => 0
/-- 由lab8构造recElim4 -/
abbrev recElim4 (n:Fin q → ℕ) (δ:ℝ) (x:Fin q → ℝ) (c:ℝ):CMSum n → ∀ l, (recElim5 n δ x c).X l :=
  lab8 (fun r => Fin (n r)) (fun r ω => ω r) (fun _ => 0) (recElim3 (mvPPoly δ) (axA x) c)
/-- 按定义证明zRefl -/
theorem zRefl [Nonempty (CMSum n)] {δ:ℝ} (hδ:0 < δ) {x:Fin q → ℝ} (hx: ∀ r, 0 ≤ x r) (c:ℝ) :
    (recElim5 n δ x c).LabHull (recElim n (mvPPoly δ) (axA x) c) := by
  obtain ⟨dim29⟩ := ‹Nonempty (CMSum n)›
  refine ⟨Fin q, inferInstance, _, inferInstance, _, _, mvMat.ZXH.reflA _, fun r => ⟨{none, some r},
    Option.rec (fun ω => ω r) fun r' v => Function.update dim29 r' v r, ?_, fun ω y hy => ?_⟩⟩
  · refine segment_subset_convexHull ?_ ?_ (segmentMem2 hδ (hx r))
    exacts [⟨none, .inl rfl, rfl⟩, ⟨some r, .inr rfl, rfl⟩]
  · obtain rfl := (recElim2 _ _ _).eq hy
    rintro _ (rfl | rfl)
    exacts [rfl, Function.update_self r _ dim29]
/-- 分类时用指数控制ex -/
theorem adjLeExp2 [Nonempty (CMSum n)] {δ:ℝ} (hδ:0 < δ) (hz: ∀ k r, 0 ≤ z k r) (hx: ∀ i r, 0 ≤ x i r)
    (e:ℝ) {G:ℝ} (hG:0 < G):(adj23 n m δ z d x c).ex F G ≤
      Real.exp (2*e/G)*(adj12 n m (mvPPoly δ) z (fun k => d k-e) x fun i => c i-e).ex F G := by
  let χ := fun k => recElim4 n δ (z k) (d k-e)
  let ψ := fun i => recElim4 n δ (x i) (c i-e)
  let χ₀ := fun k => recElim3 (n := n) 0 (axA (z k)) (d k)
  let mat953 := fun i => recElim3 (n := n) 0 (axA (x i)) (c i)
  have hM := adjGt 1 m (χ := χ) (ψ := ψ) (fun _ => (recElim2 _ _ _).labGtRec _ _ _)
    fun _ => (recElim2 _ _ _).labGtRec _ _ _
  refine ((lab_4 _ _).sumLeCard hM ?_ (fun σ => ?_) F hG).trans (mul_le_mul_of_nonneg_left
    (expLeNonnegLeftLe F hG (fun k => zRefl hδ (hz k) _) (fun i => zRefl hδ (hx i) _) m)
    (Real.exp_nonneg _))
  · rintro (((_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩) | u)
    · exact fun _ _ h => h (.inl none) rfl
    · intro σ σ' h
      have hk:σ.1.1 = σ'.1.1 := h (.inl none) rfl
      have hω:σ.2 = σ'.2 := funext fun r => (iId4 (ψ := χ) (h (.inl (some ⟨σ.1.1, .inr r⟩)) rfl)).2
      exact recE4 χ₀ hk hω (some ⟨k, none⟩)
    · exact fun _ _ h => recE (ψ := χ₀) (ψ' := χ) (l := some r) (l' := .inl (some r)) (fun _ _ h => h)
        (h (.inl (some ⟨k, .inl (some r)⟩)) rfl)
    · exact fun _ _ h => h (.inr none) rfl
    · intro σ σ' h
      have hi:σ.1.2 = σ'.1.2 := h (.inr none) rfl
      have hω:σ.2 = σ'.2 := funext fun r => (iId4 (ψ := ψ) (h (.inr (some ⟨σ.1.2, .inr r⟩)) rfl)).2
      exact recE4 mat953 hi hω (some ⟨i, none⟩)
    · exact fun _ _ h => recE (ψ := mat953) (ψ' := ψ) (l := some r) (l' := .inl (some r)) (fun _ _ h => h)
        (h (.inr (some ⟨i, .inl (some r)⟩)) rfl)
    · fin_cases u
      · exact fun σ _ h => (iId4 (ψ := ψ) (h (.inr (some ⟨σ.1.2, .inl none⟩)) rfl)).2
      · exact fun σ _ h => (iId4 (ψ := χ) (h (.inl (some ⟨σ.1.1, .inl none⟩)) rfl)).2
  · rw [lab6, adjEqLog, adjEqInl, labEqInl2, labEqInl2, recEqC, recEqC]
    linarith
/-- 用基数控制ex -/
theorem adjLeExp3 {δ:ℝ} (hδ:0 ≤ δ) (e:ℝ) {G:ℝ} (hG:0 < G) :
    (adj12 n m (mvPPoly δ) z (fun k => d k-e) x fun i => c i-e).ex F G ≤
      Real.exp (-(2*e)/G)*((adj23 n m δ z d x c).ex F G *
        Real.exp (δ*Real.log (Fintype.card (Option ι))/G) *
          Real.exp (δ*Real.log (Fintype.card (Option κ))/G)) := by
  let χ₀ := fun k => recElim3 (n := n) 0 (axA (z k)) (d k)
  let mat953 := fun i => recElim3 (n := n) 0 (axA (x i)) (c i)
  let χ := fun k => recElim3 (n := n) (mvPPoly δ) (axA (z k)) (d k-e)
  let ψ := fun i => recElim3 (n := n) (mvPPoly δ) (axA (x i)) (c i-e)
  have h₁ := lab_4 (μ := fun σ => m σ.1.1 σ.1.2) (φ := adj14 n m 0 z d x c) Prod.snd (expNonneg7 δ)
  have h₂ := lab_4 (μ := fun σ => m σ.1.1 σ.1.2)
    (φ := lab_6 _ (fun σ => m σ.1.1 σ.1.2) (adj14 n m 0 z d x c) Prod.snd (expNonneg7 δ))
    (fun σ => some σ.1.2) fun _:Unit => mvPPoly δ+0
  have t₂ := h₁.labLeExp F (fun σ => some σ.1.2) (fun _:Unit => 0+0)
    (fun _ _ _ h => congrArg some (h (.inl (.inr none)) (add_zero 0).symm)) (fun _:Unit => mvPPoly δ+0) hG
  have t₃ := h₂.labLeExp F (fun σ => some σ.1.1) (fun _:Unit => 0 + !₂[0, 1])
    (fun _ _ _ h => congrArg some (h (.inl (.inl (.inl none))) rfl)) (fun _:Unit => mvPPoly δ + !₂[0, 1]) hG
  rw [vleft9 hδ] at t₂ t₃
  refine ((adjGt3 m z _ x _ _).sumLeCard (lab_4 _ _) ?_ (fun σ => ?_) F hG).trans
    (mul_le_mul_of_nonneg_left (t₃.trans (mul_le_mul_of_nonneg_right t₂ (Real.exp_nonneg _))) (Real.exp_nonneg _))
  · rintro ((_ | ⟨k, _ | r⟩) | _ | ⟨i, _ | r⟩) σ σ' h
    · exact h (.inl (.inl (.inl (.inl none)))) rfl
    · have hk:σ.1.1 = σ'.1.1 := Option.some.inj (h (.inr ()) rfl)
      have hω:σ.2 = σ'.2 := h (.inl (.inl (.inr 1))) rfl
      exact recE4 χ hk hω (some ⟨k, none⟩)
    · exact recE (ψ := χ) (ψ' := χ₀) (l := some r) (l' := some r) (fun _ _ h => h)
        (h (.inl (.inl (.inl (.inl (some ⟨k, some r⟩))))) rfl)
    · exact h (.inl (.inl (.inl (.inr none)))) rfl
    · have hi:σ.1.2 = σ'.1.2 := Option.some.inj (h (.inl (.inr ())) (add_zero _))
      have hω:σ.2 = σ'.2 := h (.inl (.inl (.inr 0))) rfl
      exact recE4 ψ hi hω (some ⟨i, none⟩)
    · exact recE (ψ := ψ) (ψ' := mat953) (l := some r) (l' := some r) (fun _ _ h => h)
        (h (.inl (.inl (.inl (.inr (some ⟨i, some r⟩))))) rfl)
  · rw [lab6, lab6, lab6, adjEqLog, adjEqLog]
    linarith
/-- 由exp_neg推得logCard12 -/
theorem logCard12 [Nonempty (CMSum n)] {δ:ℝ} (hδ:0 < δ) (hz: ∀ k r, 0 ≤ z k r) (hx: ∀ i r, 0 ≤ x i r) :
    let e := δ/2*Real.log (Fintype.card (CMSum n))
    let L := (adj12 n m (mvPPoly δ) z (fun k => d k-e) x fun i => c i-e).ex F 1
    let H := (adj12 n m 0 z d x c).ex F 1
    H ≤ L ∧ L*Real.exp (-(δ*(Real.log (Fintype.card (Option ι))+Real.log (Fintype.card (Option κ))))) ≤ H := by
  intro e L H
  have he:δ*Real.log (Fintype.card (CMSum n))/1 = 2*e/1 := by simp only [e]; ring
  have h1 := (adjBd10 F (n := n) m z d x c hδ.le hz hx one_pos).trans
    (adjLeExp2 F m z d x c hδ hz hx e one_pos)
  have h2 := adjLeExp3 F (n := n) m z d x c hδ.le e one_pos
  have h3 := adjBd11 F (n := n) m z d x c hδ.le one_pos
  rw [he] at h1 h3
  refine ⟨le_of_mul_le_mul_right (h1.trans_eq (mul_comm _ _)) (Real.exp_pos _), ?_⟩
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  refine h2.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3
    (Real.exp_nonneg _)) (Real.exp_nonneg _)) (Real.exp_nonneg _)).trans_eq ?_)
  rw [mul_assoc, mul_assoc, mul_left_comm, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring
end APF.FlatR.PropFlat
end
end

/- P.M02063 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.PropFlat
open Flat (Vleft)
/-- 高斯模型中有0<derivW j -/
theorem valPos10 (j:ℕ):0 < derivW j := Real.sqrt_pos.2 (by positivity)
/-- 推出derivW j^2=2/2^j -/
theorem pow43 (j:ℕ):derivW j^2 = 2/2^j := Real.sq_sqrt (by positivity)
/-- 高斯模型中极限为零 -/
theorem tendstoTop2:Tendsto derivW atTop (𝓝 0) := by
  have h:Tendsto (fun j:ℕ => (2:ℝ)/2^j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  exact Real.sqrt_zero ▸ h.sqrt
/-- 取exMvPEval为√(derivW j) -/
def exMvPEval (j:ℕ):ℝ := √(derivW j)
/-- 高斯模型中有0<exMvPEval j -/
theorem valPos262 (j:ℕ):0 < exMvPEval j := Real.sqrt_pos.2 (valPos10 j)
/-- 高斯模型中极限为零 -/
theorem tendstoTop21:Tendsto exMvPEval atTop (𝓝 0) := Real.sqrt_zero ▸ tendstoTop2.sqrt
/-- 化简证最终满足积条件 -/
theorem mulBd444 (x:ℝ): ∀ᶠ j in atTop, -exMvPEval j ≤ x*derivW j := by
  have h:Tendsto (fun j => x*exMvPEval j) atTop (𝓝 0) := by simpa using tendstoTop21.const_mul x
  filter_upwards [h.eventually_const_le (by norm_num:(-1:ℝ) < 0)] with j hj
  have hsq:exMvPEval j*exMvPEval j = derivW j := Real.mul_self_sqrt (valPos10 j).le
  rw [← hsq, ← mul_assoc, ← neg_one_mul (exMvPEval j)]
  exact mul_le_mul_of_nonneg_right hj (valPos262 j).le
variable (F:Flat) {q:ℕ} (n:ℕ → Fin q → ℕ) (e:Fin q → ℝ)
/-- 取值为ξ r/√(e r)*derivW j -/
def tag9 (j:ℕ) (ξ:EuclideanSpace ℝ (Fin q)) (r:Fin q):ℝ := ξ r / √(e r)*derivW j
/-- 对各项的对数加权求和 -/
def degNeEval (j:ℕ) (ξ:EuclideanSpace ℝ (Fin q)):ℝ := derivW j/2 * ∑ r, ξ r / √(e r)*Real.log (n j r)
/-- 由recElim构造logCard13 -/
def logCard13 (ξ:EuclideanSpace ℝ (Fin q)) (j:ℕ):mvMat (CMSum (n j)) :=
  recElim (n j) (mvPPoly (exMvPEval j)) (axA (tag9 e j ξ)) (-degNeEval n e j ξ-exMvPEval j/2*Real.log (Fintype.card (CMSum (n j))))
/-- 把up化为基数 -/
theorem logEqLog2 (ξ:EuclideanSpace ℝ (Fin q)) (j:ℕ) (h:ℝ):(logCard13 n e ξ j).up h =
    recElim (n j) (mvPPoly (exMvPEval j)) (axA (tag9 e j ξ))
      (-degNeEval n e j ξ+h-exMvPEval j/2*Real.log (Fintype.card (CMSum (n j)))) :=
  congrArg (recElim (n j) (mvPPoly (exMvPEval j)) (axA (tag9 e j ξ))) (sub_add_eq_add_sub _ _ _)
/-- 构造TendstoIdealMemH所需见证 -/
theorem atTopCard:TendstoIdealMemH atTop (logCard13 n e) := fun ξ => by
  have hnorm: ∀ x:ℝ, ‖(!₂[x, 0]:EuPl)‖ = |x| := fun x => by
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  have hlim:Tendsto (fun j => exMvPEval j+(∑ r, |ξ r / √(e r)|)*derivW j) atTop (𝓝 0) := by
    simpa using tendstoTop21.add (tendstoTop2.const_mul (∑ r, |ξ r / √(e r)|))
  refine squeeze_zero (fun j => mvMat.valNonneg30 _) (fun j => ?_) hlim
  have:Nonempty (logCard13 n e ξ j).L := ⟨none⟩
  have hsum:0 ≤ (∑ r, |ξ r / √(e r)|)*derivW j := mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (valPos10 j).le
  refine ciSup_le ?_
  rintro (_ | r)
  · refine (hnorm _).trans_le ?_
    rw [abs_neg, abs_of_pos (valPos262 j)]
    linarith
  · refine (hnorm _).trans_le ?_
    have := mul_le_mul_of_nonneg_right
      (single_le_sum (f := fun r => |ξ r / √(e r)|) (fun _ _ => abs_nonneg _) (mem_univ r)) (valPos10 j).le
    rw [tag9, abs_mul, abs_of_pos (valPos10 j)]
    linarith [valPos262 j]
/-- 逐点证axA保持加法 -/
theorem add737 (j:ℕ) (ξ finIdx:EuclideanSpace ℝ (Fin q)) (θ:ℝ) :
    axA (tag9 e j ((1-θ) • ξ+θ • finIdx)) = (1-θ) • axA (tag9 e j ξ)+θ • axA (tag9 e j finIdx) := by
  funext r
  ext i
  fin_cases i
  · simp [axA, tag9]
    ring
  · simp [axA]
/-- 证明degNeEval保持加法 -/
theorem add711 (j:ℕ) (ξ finIdx:EuclideanSpace ℝ (Fin q)) (θ:ℝ) :
    degNeEval n e j ((1-θ) • ξ+θ • finIdx) = (1-θ)*degNeEval n e j ξ+θ*degNeEval n e j finIdx := by
  simp only [degNeEval, mul_sum, ← sum_add_distrib, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun r _ => by ring
/-- 环化简，把up化为recElim -/
theorem logCardE2 (j:ℕ) (ξ finIdx:EuclideanSpace ℝ (Fin q)) (h h' θ:ℝ) :
    (logCard13 n e ((1-θ) • ξ+θ • finIdx) j).up ((1-θ)*h+θ*h') =
      recElim (n j) (mvPPoly (exMvPEval j)) ((1-θ) • axA (tag9 e j ξ)+θ • axA (tag9 e j finIdx))
        ((1-θ)*((logCard13 n e ξ j).up h).finsuppStrictBd+θ*((logCard13 n e finIdx j).up h').finsuppStrictBd) := by
  rw [logEqLog2, logEqLog2, logEqLog2, add737, add711]
  congr 1
  simp only [recElim]
  ring
/-- 要求核对c与分量相等 -/
def Tag2 (θ:ℝ) (a a' c:Tag (EuclideanSpace ℝ (Fin q))):Prop :=
  c = ⟨(1-θ) • a.c+θ • a'.c, (1-θ)*a.h+θ*a'.h⟩
/-- 用外延性得Tag2 θ a a a -/
theorem tag6 (θ:ℝ) (a:Tag (EuclideanSpace ℝ (Fin q))):Tag2 θ a a a :=
  Tag.ext (by module) (by ring)
/-- 用积控制r.N -/
theorem powBd441 {𝒰:Filter ℕ} [𝒰.NeBot] {r:CardMono _ _} (hr:TagMat3 F 𝒰 1 (logCard13 n e) (logCard13 n e) r)
    {ι κ:Type} [Fintype ι] [Fintype κ] (m:Matrix κ ι ℚ) {θ:ℝ} (hθ:θ ∈ Set.Icc (0:ℝ) 1)
    {b b' hMulLeNonnegLeft12:κ → Tag _} {a a' hSubalgEqAevalId:ι → Tag _} (hb: ∀ k, Tag2 θ (b k) (b' k) (hMulLeNonnegLeft12 k))
    (ha: ∀ i, Tag2 θ (a i) (a' i) (hSubalgEqAevalId i)) :
    (r.N hMulLeNonnegLeft12 hSubalgEqAevalId m:ℝ) ≤ (r.N b a m:ℝ)^(1-θ)*(r.N b' a' m:ℝ)^θ := by
  refine le_of_tendsto_of_tendsto' (hr hMulLeNonnegLeft12 hSubalgEqAevalId m) (((hr b a m).rpow_const (.inr (sub_nonneg.2 hθ.2))).mul
    ((hr b' a' m).rpow_const (.inr hθ.1))) fun j => ?_
  have mulLeAdd := funext fun k => (congrArg₂ (fun ζ h => (logCard13 n e ζ j).up h) (congrArg Tag.c (hb k))
    (show -(1*(hMulLeNonnegLeft12 k).h) = (1-θ) * -(1*(b k).h)+θ * -(1*(b' k).h) by rw [hb k]; ring)).trans
    (logCardE2 n e j _ _ _ _ θ)
  have hcol := funext fun i => (congrArg₂ (fun ξ h => (logCard13 n e ξ j).up h) (congrArg Tag.c (ha i))
    (show 1*(hSubalgEqAevalId i).h = (1-θ)*(1*(a i).h)+θ*(1*(a' i).h) by rw [ha i]; ring)).trans
    (logCardE2 n e j _ _ _ _ θ)
  rw [mulLeAdd, hcol]
  exact adjBd9 F 1 m _ _ _ _ _ _ _ _ _ hθ one_pos
variable {n e} (he: ∀ i, 0 < e i) (hn: ∀ i, Tendsto (fun j => Real.log (n j i)/2^j) atTop (𝓝 (e i)))
include he hn
/-- 由单调性证最终有0<n j r -/
theorem atTopA: ∀ᶠ j in atTop, ∀ r, 0 < n j r := by
  refine eventually_all.2 fun r => ((hn r).eventually_const_lt (he r)).mono fun j hj => ?_
  refine Nat.pos_of_ne_zero fun h0 => ?_
  simp [h0] at hj
omit he in
/-- 由div_apply推得tendstoGtLog19 -/
theorem tendstoGtLog19 (r:Fin q) (d:ℝ) :
    Tendsto (fun j => (√(1^2+(d*derivW j)^2)-1)/2*Real.log (n j r)) atTop (𝓝 (d^2*e r/2)) := by
  have oneLeExpExp:Tendsto (fun j => √(1^2+(d*derivW j)^2)+1) atTop (𝓝 2) := by
    have h := ((((tendstoTop2.const_mul d).pow 2).const_add (1^2)).sqrt).add_const 1
    norm_num at h ⊢
    exact h
  refine (((hn r).const_mul (d^2)).div oneLeExpExp two_ne_zero).congr fun j => ?_
  have hsq := Real.sq_sqrt (by positivity:(0:ℝ) ≤ 1^2+(d*derivW j)^2)
  have hpos:0 < √(1^2+(d*derivW j)^2)+1 := by positivity
  rw [Pi.div_apply, div_eq_iff hpos.ne']
  generalize √(1^2+(d*derivW j)^2) = s at hsq
  rw [mul_pow, pow43] at hsq
  linear_combination (-Real.log (n j r)/2)*hsq
/-- 用外延性核对Tendsto条件 -/
theorem tendstoGtLogCard (ξ ζ:EuclideanSpace ℝ (Fin q)) :
    Tendsto (fun j => (evalEqZero 1 (logCard13 n e ζ j) (logCard13 n e ξ j)).ex F 1) atTop (𝓝 (Real.exp (‖ξ-ζ‖ ^ 2/2))) := by
  have hlim := tendsto_finsetSum univ fun r _ => tendstoGtLog19 hn r (ξ r / √(e r)-ζ r / √(e r))
  have hvalAux: ∑ r, (ξ r / √(e r)-ζ r / √(e r))^2*e r/2 = ‖ξ-ζ‖ ^ 2/2 := by
    rw [EuclideanSpace.real_norm_sq_eq, sum_div]
    refine sum_congr rfl fun r _ => ?_
    rw [← sub_div, div_pow, Real.sq_sqrt (he r).le, div_mul_cancel₀ _ (he r).ne', PiLp.sub_apply]
  rw [hvalAux] at hlim
  refine (Real.continuous_exp.tendsto _ |>.comp hlim).congr' ?_
  filter_upwards [atTopA he hn, eventually_all.2 fun r => mulBd444 (ξ r / √(e r)),
    eventually_all.2 fun r => mulBd444 (ζ r / √(e r))] with j hpos hξ hζ
  have hupAux: ∀ x:ℝ, (!₂[x, 0]:EuPl) + !₂[0, 1] = !₂[x, 1] := fun x => by
    ext i
    fin_cases i <;> simp
  have hVleft3: ∀ r, Vleft ![mvPPoly (exMvPEval j), axA (tag9 e j ξ) r, mvPPoly (exMvPEval j) + !₂[0, 1], axA (tag9 e j ζ) r + !₂[0, 1]] =
      (tag9 e j ξ r+tag9 e j ζ r+2*exMvPEval j+1 +
        √(1^2+((ξ r / √(e r)-ζ r / √(e r))*derivW j)^2))/2 := fun r => by
    rw [mvPPoly, axA, axA, hupAux, hupAux, tag9, tag9, vleftEqPow (hξ r) (hζ r) zero_le_one, sub_mul]
    norm_num
    ring
  rw [logCard13, logCard13, recEqExp F hpos _ _ _ _ _ _ _ one_pos, Function.comp_apply, div_one, log56 hpos]
  simp only [hVleft3, degNeEval, tag9, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  exact congrArg _ (sum_congr rfl fun r _ => by ring)
/-- 由logEqLog2推得tendstoGtTag -/
theorem tendstoGtTag {𝒰:Filter ℕ} (h𝒰:𝒰 ≤ atTop) {r:CardMono _ _} (hr:TagMat3 F 𝒰 1 (logCard13 n e) (logCard13 n e) r)
    {ι κ:Type} [Fintype ι] [Fintype κ] (b:κ → Tag (Fin q → ℝ)) (a:ι → Tag (Fin q → ℝ)) (m:Matrix κ ι ℚ)
    (hb: ∀ k i, 0 ≤ (b k).c i) (ha: ∀ k i, 0 ≤ (a k).c i) :
    Tendsto (fun j => (adjE 1 (fun k => (hend (n j) j (b k).c).up (-(b k).h))
      (fun i => (hend (n j) j (a i).c).up (a i).h) m).ex F 1) 𝒰
      (𝓝 (r.N (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
        (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m)) := by
  have hL := hr (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
    (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m
  have hend: ∀ (ξ:Fin q → ℝ) j h, (logCard13 n e (WithLp.toLp 2 fun i => ξ i * √(e i)) j).up h =
      recElim (n j) (mvPPoly (exMvPEval j)) (axA fun i => ξ i*derivW j) (-(derivW j/2 * ∑ i, ξ i*Real.log (n j i))+h -
        exMvPEval j/2*Real.log (Fintype.card (CMSum (n j)))) := fun ξ j h => by
    have hcancelA: ∀ i, ξ i * √(e i) / √(e i) = ξ i := fun i => mul_div_cancel_right₀ _ (Real.sqrt_pos.2 (he i)).ne'
    rw [logEqLog2]
    unfold tag9 degNeEval
    simp only [hcancelA]
  simp only [one_mul, Function.comp_apply, Tag.map, hend] at hL
  have hLogNonneg_2:Tendsto (fun j => Real.exp (-(exMvPEval j*(Real.log (Fintype.card (Option ι)) +
      Real.log (Fintype.card (Option κ)))))) 𝒰 (𝓝 1) := by
    have h := ((tendstoTop21.mul_const (Real.log (Fintype.card (Option ι)) +
      Real.log (Fintype.card (Option κ)))).neg).rexp
    rw [zero_mul, neg_zero, Real.exp_zero] at h
    exact h.mono_left h𝒰
  have hleft := ((atTopA he hn).filter_mono h𝒰).mono fun j hj =>
    haveI:Nonempty (CMSum (n j)) := ⟨fun i => ⟨0, hj i⟩⟩
    logCard12 F (n := n j) m (fun k i => (b k).c i*derivW j)
      (fun k => -(derivW j/2 * ∑ i, (b k).c i*Real.log (n j i)) + -(b k).h) (fun k i => (a k).c i*derivW j)
      (fun k => -(derivW j/2 * ∑ i, (a k).c i*Real.log (n j i))+(a k).h) (valPos262 j)
      (fun k i => mul_nonneg (hb k i) (valPos10 j).le) fun k i => mul_nonneg (ha k i) (valPos10 j).le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [mul_one] using hL.mul hLogNonneg_2) hL
    (hleft.mono fun _ h => h.2) (hleft.mono fun _ h => h.1)
end APF.FlatR.PropFlat
end
end

/- P.M41170 -/
section
open Finset
noncomputable section
namespace APF.FlatR.CastLtConst
variable {A B:Type}
/-- 要求ImpRight含one及zero -/
structure ImpRight (e:mvMat A) (φ:A → ∀ l, e.X l):Prop where
  one: ∀ ω, e.T ω (φ ω) = 1
  zero: ∀ ω z, z ≠ φ ω → e.T ω z = 0
  wt: ∀ l x, e.wt l x = 0
namespace ImpRight
variable {e e':mvMat A} {f:mvMat B} {φ:A → ∀ l, e.X l} {φ':A → ∀ l, e'.X l} {ψ:B → ∀ l, f.X l}
/-- 化简求e.suppLeUniv的值 -/
theorem suppLeUniv (h:ImpRight e φ) (x):e.suppLeUniv x = e.finsuppStrictBd := by simp [mvMat.suppLeUniv, h.wt]
/-- 反证得x=φ ω -/
theorem xE48 (h:ImpRight e φ) {ω x} (hx:e.T ω x ≠ 0):x = φ ω := by
  by_contra hn
  exact hx (h.zero ω x hn)
/-- 用外延性得e.ZXH e' -/
theorem evalNe (h:ImpRight e φ) (h':ImpRight e' φ') (hd: ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l) (hw:e.finsuppStrictBd ≤ e'.finsuppStrictBd)
    (hφ: ∀ l ω ω', (∀ l', e'.d l' = e.d l → φ' ω l' = φ' ω' l') → φ ω l = φ ω' l):e.ZXH e' := by
  classical
  let P:Finset EuPl := univ.image e.d ∪ univ.image e'.d
  let S:ZRec ℚ e.X e'.X e.d e'.d :=
    { Z := P
      place := Subtype.val
      p l := ⟨e.d l, mem_union_left _ (mem_image_of_mem _ (mem_univ l))⟩
      p' l := ⟨e'.d l, mem_union_right _ (mem_image_of_mem _ (mem_univ l))⟩
      hp _ := rfl
      hp' _ := rfl
      A z x x' := if ∃ ω, (∀ l, e.d l = z → x l = φ ω l) ∧ ∀ l, e'.d l = z → x' l = φ' ω l then 1 else 0
      loc z x₁ x₂ x₁' x₂' h₁ h₂ := by
        refine if_congr (exists_congr fun ω => and_congr ?_ ?_) rfl rfl
        · exact forall_congr' fun l => imp_congr_right fun hl => by rw [h₁ l (Subtype.ext hl)]
        · exact forall_congr' fun l => imp_congr_right fun hl => by rw [h₂ l (Subtype.ext hl)] }
  refine Relation.ReflTransGen.single ⟨hd, S, fun ω x => ?_, fun _ _ _ _ _ => by rwa [h.suppLeUniv, h'.suppLeUniv]⟩
  rw [Finset.sum_eq_single (φ' ω) (fun x' _ hx' => by rw [h'.zero ω x' hx', mul_zero]) (by simp), h'.one, mul_one]
  by_cases hx:x = φ ω
  · rw [hx, h.one]
    exact (Finset.prod_eq_one fun z _ => ite_eq_left ⟨ω, fun _ _ => rfl, fun _ _ => rfl⟩).symm
  · rw [h.zero ω x hx]
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hx
    refine (Finset.prod_eq_zero (mem_univ (S.p l)) (ite_eq_right ?_)).symm
    rintro ⟨ω', h₁, h₂⟩
    exact hl ((h₁ l rfl).trans (hφ l ω ω' h₂).symm)
/-- 构造ImpRight所需见证 -/
theorem comapSm (h:ImpRight e φ) (g:B → A):ImpRight (e.comapSm g) fun b => φ (g b) :=
  ⟨fun _ => h.one _, fun _ => h.zero _, h.wt⟩
/-- 用congrFun推出ImpRight -/
theorem mul (h:ImpRight e φ) (h':ImpRight f ψ) :
    ImpRight (e.mul f) fun ω => Sum.rec (φ ω.1) (ψ ω.2) where
  one ω := by
    change e.T ω.1 (φ ω.1)*f.T ω.2 (ψ ω.2) = 1
    rw [h.one, h'.one, mul_one]
  zero ω z hz := by
    change e.T ω.1 (fun l => z (.inl l))*f.T ω.2 (fun l => z (.inr l)) = 0
    by_contra hn
    refine hz (funext fun l => ?_)
    rcases l with l | l
    · exact congrFun (h.xE48 (left_ne_zero_of_mul hn)) l
    · exact congrFun (h'.xE48 (right_ne_zero_of_mul hn)) l
  wt l x := by
    rcases l with l | l
    exacts [h.wt l x, h'.wt l x]
/-- 用congrFun推出ImpRight -/
theorem labGtRec [Fintype A] (h:ImpRight e φ) {Q:Type} [Fintype Q] (M:Q → Type) [∀ p, Fintype (M p)]
    (lab: ∀ p, A → M p) (q:Q → EuPl):ImpRight (e.labGtRec M lab q) fun ω => Sum.rec (φ ω) fun p => lab p ω where
  one ω := (ite_eq_left fun _ => rfl).trans (h.one ω)
  zero ω z hz := by
    by_contra hn
    simp only [mvMat.labGtRec, ite_eq_right_iff, Classical.not_imp] at hn
    refine hz (funext fun l => ?_)
    rcases l with l | p
    · exact congrFun (h.xE48 hn.2) l
    · exact hn.1 p
  wt l x := by
    rcases l with l | l
    exacts [h.wt l x, rfl]
end ImpRight
/-- 构造ImpRight所需见证 -/
theorem recGt2 (I:Finset BinIdx) (j:ℕ) (x:PathP BinIdx) (E:Finset ℝ) :
    ImpRight (cProps3 I j x E) fun ω => Option.rec ω fun e => ω.lab (x e) where
  one _ := ite_eq_left ⟨rfl, fun _ => rfl⟩
  zero ω z hz := ite_eq_right fun h => hz (funext fun l => by
    rcases l with _ | e
    exacts [h.1, h.2 e])
  wt _ _ := rfl
/-- 构造ImpRight所需见证 -/
theorem recGt5 {q:ℕ} (n:Fin q → ℕ) (j:ℕ) (ξ:Fin q → ℝ) :
    ImpRight (hend n j ξ) fun ω => Option.rec ω ω where
  one _ := ite_eq_left ⟨rfl, fun _ => rfl⟩
  zero ω z hz := ite_eq_right fun h => hz (funext fun l => by
    rcases l with _ | i
    exacts [h.1, h.2 i])
  wt _ _ := rfl
/-- 要求e.LabHull e'∧e'.LabHull e -/
def ReadH [Fintype A] (e e':mvMat A):Prop := e.LabHull e' ∧ e'.LabHull e
/-- 推出ReadH (e.up c) (e'.up c) -/
theorem ReadH.up [Fintype A] {e e':mvMat A} (h:ReadH e e') (c:ℝ):ReadH (e.up c) (e'.up c) :=
  ⟨h.1.up c, h.2.up c⟩
/-- 推出ReadH (e.mul f) (e'.mul f') -/
theorem ReadH.mul [Fintype A] [Fintype B] {e e':mvMat A} {f f':mvMat B} (h:ReadH e e') (h':ReadH f f') :
    ReadH (e.mul f) (e'.mul f') := ⟨h.1.mul h'.1, h.2.mul h'.2⟩
/-- 双向比较证明adj4 -/
theorem adj4 [Fintype A] {ι κ:Type} [Fintype ι] [Fintype κ] (F:Flat) {s G:ℝ} (hG:0 < G)
    {b b':κ → mvMat A} {a a':ι → mvMat A} (hb: ∀ k, ReadH (b k) (b' k)) (ha: ∀ i, ReadH (a i) (a' i))
    (m:Matrix κ ι ℚ):(adjE s b a m).ex F G = (adjE s b' a' m).ex F G :=
  le_antisymm (expLeNonnegLeftLe F hG (fun k => (hb k).1) (fun i => (ha i).1) m)
    (expLeNonnegLeftLe F hG (fun k => (hb k).2) (fun i => (ha i).2) m)
end APF.FlatR.CastLtConst
end
end

/- P.M76101 -/
section
open Finset
noncomputable section
namespace APF.FlatR.ImThrough
variable {P:Type} [Fintype P]
/-- 要求a.T x=∑p,eval3 (x=n p)*c p -/
def Eval2 (a:kronT) (n:P → ∀ v, a.X v) (c:P → ℚ):Prop := ∀ x, a.T x = ∑ p, eval3 (x = n p)*c p
/-- 逐点得a.ZXH b -/
theorem Eval2.evalNe {a b:kronT} {n:P → ∀ v, a.X v} {n':P → ∀ v, b.X v} {c:P → ℚ} (ha:Eval2 a n c)
    (hb:Eval2 b n' c) (h: ∀ v p p', (∀ v', b.y v' = a.y v → n' p v' = n' p' v') → n p v = n p' v)
    (hw: ∀ p, a.suppLeUniv (n p) ≤ b.suppLeUniv (n' p)):a.ZXH b := by
  let R (v:a.V) (x: ∀ v, a.X v) (x': ∀ v, b.X v):Prop :=
    ∃ p, x v = n p v ∧ ∀ v', b.y v' = a.y v → x' v' = n' p v'
  have hR (x p):(∀ v, R v x (n' p)) ↔ x = n p :=
    ⟨fun H => funext fun v => let ⟨p', h₁, h₂⟩ := H v; h₁.trans (h v p p' h₂).symm,
      fun H v => ⟨p, congrFun H v, fun _ _ => rfl⟩⟩
  refine (kronT.iffSMon (evalSMon a.y R (fun v _ _ _ _ h₁ h₂ => propext (exists_congr fun p => ?_))
    fun _ _ => Iff.rfl) (fun x => ?_) fun x x' h₀ hK => ?_).evalNe
  · rw [h₁ v rfl]
    exact and_congr_right fun _ => forall₂_congr fun v' hv' => by rw [h₂ v' hv']
  · simp only [ha x, hb _, mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm (eval3 (∀ v, R v x _)), evalE8, hR]
  · obtain ⟨p, -, hp⟩ := exists_ne_zero_of_sum_ne_zero (hb x' ▸ h₀)
    obtain rfl := evalIffP.1 (left_ne_zero_of_mul hp)
    obtain rfl := (hR x p).1 (evalIffP.1 hK)
    exact hw p
/-- 逐项传递Eval2条件 -/
theorem Eval2.recGt {a:kronT} {n:P → ∀ v, a.X v} {c:P → ℚ} (ha:Eval2 a n c) {M Q:Type} [Fintype M] [Fintype Q]
    [DecidableEq Q] (v₀:a.V) (r:a.X v₀ → M) (q:Q → EuPl) :
    Eval2 (a.recGt v₀ r q) (fun p => Sum.rec (n p) fun _ => r (n p v₀)) c := fun z => by
  refine (eval5 _).trans ((congrArg _ (ha _)).trans ((mul_sum ..).trans (sum_congr rfl fun p _ => ?_)))
  refine (mul_assoc ..).symm.trans (congrArg (· * _) ((evalE4 _ _).symm.trans (congrArg eval3 (propext ?_))))
  refine ⟨fun h => funext ?_, ?_⟩
  · rintro (v | u)
    exacts [congrFun h.2 v, (h.1 u).trans (congrArg r (congrFun h.2 v₀))]
  · rintro rfl
    exact ⟨fun _ => rfl, rfl⟩
variable {A ι κ:Type} [Fintype A] [Fintype ι] [Fintype κ]
omit [Fintype A] in
/-- 把T化为eval3 -/
private theorem evalE59 {a:ι → mvMat A} {ψ: ∀ i, A → ∀ l, (a i).X l} (h: ∀ i ω x, (a i).T ω x = eval3 (x = ψ i ω))
    (α:ι × A) (z):(mvMat.detCol a).T α z = eval3 (z = mvMat.supId a α.1 (ψ α.1 α.2)) := by
  simp only [mvMat.supE2, h, mul_comm (eval3 (z = _)), evalE8]
/-- 用sum_congr推出Eval2 -/
theorem adjGt2 (s:ℝ) {b:κ → mvMat A} {a:ι → mvMat A} {φ: ∀ k, A → ∀ l, (b k).X l}
    {ψ: ∀ i, A → ∀ l, (a i).X l} (hb: ∀ k ω x, (b k).T ω x = eval3 (x = φ k ω))
    (ha: ∀ i ω x, (a i).T ω x = eval3 (x = ψ i ω)) (m:Matrix κ ι ℚ) :
    Eval2 (adjE s b a m)
      (fun p:κ × ι × A => Sum.rec (mvMat.supId b p.1 (φ p.1 p.2.2)) (mvMat.supId a p.2.1 (ψ p.2.1 p.2.2)))
      fun p => m p.1 p.2.1 := fun z => by
  classical
  have key (k i ω):eval3 (z = Sum.rec (mvMat.supId b k (φ k ω)) (mvMat.supId a i (ψ i ω))) =
      (mvMat.detCol b).T (k, ω) (fun l => z (.inl l))*(mvMat.detCol a).T (i, ω) fun l => z (.inr l) := by
    refine Eq.trans ?_ ((evalE4 _ _).trans (congrArg₂ (· * ·) (evalE59 hb _ _) (evalE59 ha _ _)).symm)
    refine congrArg eval3 (propext ⟨?_, fun h => funext ?_⟩)
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro (l | l)
      exacts [congrFun h.1 l, congrFun h.2 l]
  simp only [adjE, kronT.up, intE2, Fintype.sum_prod_type, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  exact sum_congr rfl fun k _ => sum_comm.trans (sum_congr rfl fun i _ => sum_congr rfl fun ω _ =>
    (mul_assoc ..).trans ((mul_comm ..).trans (congrArg (· * m k i) (key k i ω).symm)))
end APF.FlatR.ImThrough
end
end

/- P.M32961 -/
section
open Finset
noncomputable section
namespace APF.FlatR.ProdOnePropext
open mvMat
open Flat (Vleft)
variable {A B M ι κ:Type} [Fintype M] [Fintype ι] [Fintype κ] (F:Flat) {s G R:ℝ}
/-- 用基数控制ex -/
theorem zModBd30 (a:kronT) (v₀:a.V) (c:a.X v₀ → M) [Nonempty M] (Y:M → kronT) (hY: ∀ m, (Y m).T ≠ 0)
    (hR:0 ≤ R) (hq: ∀ m v, dist ((Y m).y v) (a.y v₀) ≤ R) (hG:0 < G):(a.recInl2 v₀ c Y).ex F G ≤
      (a.rec3 v₀ fun x => (Y (c x)).zMod7 F).ex F G*Real.exp (Real.pi*R*Real.log (Fintype.card M)/G) := by
  classical
  have h := kronT.zModBd8 F a {v₀} (Function.update (β := fun v => a.X v → M) (fun _ _ => Classical.arbitrary M) v₀ c)
    (fun x _ u hu v hvAux => by rw [mem_singleton.1 hu, mem_singleton.1 hvAux]) (mem_singleton_self v₀) Y hY hG
  rw [Function.update_self] at h
  have h₁:Vleft (Sum.elim (fun v:({v₀}:Finset a.V) => a.y v) fun p:Σ m, (Y m).V => (Y p.1).y p.2) ≤
      Real.pi*R := by
    refine (vleftBd2 _ (fun _ => a.y v₀) hR ?_).trans_eq (by rw [vleftEqZero, zero_add])
    rintro (⟨v, hvAux⟩ | p)
    · simpa [mem_singleton.1 hvAux] using hR
    · exact hq p.1 p.2
  have h₂ := vleftNonneg fun v:({v₀}:Finset a.V) => a.y v
  have h₃ := kronT.valNonneg16 F G (a.rec3 v₀ fun x => (Y (c x)).zMod7 F)
  have h₄ := Real.log_natCast_nonneg (Fintype.card M)
  refine h.trans ?_
  gcongr
  linarith
open Classical in
/-- 由L和p构造hidAux -/
def hidAux (Y:M → kronT):mvMat M where
  L := Σ m, (Y m).V
  X p := Option ((Y p.1).X p.2)
  T m := kronT.recA (X := fun m => (Y m).X) m (Y m).T
  d p := (Y p.1).y p.2
  wt p o := o.elim 0 ((Y p.1).wt p.2)
  finsuppStrictBd := 0
/-- 由supId构造supE18 -/
def supE18 (Y:M → kronT) (m:M) (y: ∀ v, (Y m).X v): ∀ p, (hidAux Y).X p :=
  fun p => supId (fun m => end10 (Y m)) m y (some p)
/-- 将(hidAux Y).T m z展开为求和 -/
theorem eval62 (Y:M → kronT) (m:M) (z):(hidAux Y).T m z = ∑ y, eval3 (z = supE18 Y m y)*(Y m).T y := by
  have h := supE2 (fun m => end10 (Y m)) (m, ()) fun | none => m | some p => z p
  refine (Eq.symm (h.symm.trans (ite_eq_left rfl))).trans ?_
  refine sum_congr rfl fun y _ => congrArg (eval3 · * _) (propext ⟨fun h => funext fun p => congrFun h (some p), ?_⟩)
  rintro rfl
  exact funext fun o => by cases o <;> rfl
/-- 把和化为suppLeUniv -/
theorem sup17 (Y:M → kronT) (m:M) (y):(Y m).finsuppStrictBd+(hidAux Y).suppLeUniv (supE18 Y m y) = (Y m).suppLeUniv y := by
  refine Eq.trans ?_ (supE3 (a := fun m => end10 (Y m)) y)
  refine (add_assoc ..).symm.trans (congrArg (· + (0:ℝ)) (Eq.symm ?_))
  exact Fintype.sum_option fun o => (detCol fun m => end10 (Y m)).wt o (supId _ m y o)
/-- 把suppLeUniv化为和 -/
theorem add224 (a:ι → mvMat A) (g:ι → ℝ) (z) :
    (detCol fun i => (a i).up (g i)).suppLeUniv z = (detCol a).suppLeUniv z+g (z none) := by
  refine (add_zero _).trans ((Fintype.sum_option fun o => (detCol fun i => (a i).up (g i)).wt o (z o)).trans (Eq.symm ?_))
  refine (congrArg (· + g (z none)) ((add_zero _).trans (Fintype.sum_option fun o => (detCol a).wt o (z o)))).trans ?_
  exact add_right_comm ..
variable (a:ι → mvMat A) (c:ι → M) (Y:M → kronT)
/-- 用comapSm定义comap2 -/
def comap2:mvMat (ι × A) := ((detCol fun i => (a i).up (Y (c i)).finsuppStrictBd).mul (hidAux Y)).comapSm fun ω => (ω, c ω.1)
/-- 由loc27推得comapSmGt3 -/
theorem comapSmGt3 (hc: ∀ i j, (Y (c j)).V → c j = c i → j = i) :
    (detCol fun i => comapSm3 (a i) (Y (c i))).Loc (comap2 a c Y) := by
  refine loc27 (e := comap2 a c Y)
    (fun i y => Sum.rec (supId a i fun l => y (.inl l)) (supE18 Y (c i) fun v => y (.inr v))) (fun ω x => ?_)
    (fun i y => ?_) (fun x => fun | none => x (.inl none) | some ⟨i, .inl l⟩ => x (.inl (some ⟨i, l⟩))
                                  | some ⟨i, .inr v⟩ => x (.inr ⟨c i, v⟩)) ?_
    fun i y => (iffSup _).2 ⟨rfl, ?_, ?_⟩
  · refine (congrArg₂ (· * ·) (supE2 a ω fun l => x (.inl l)) (eval62 Y (c ω.1) fun l => x (.inr l))).trans
      ((inlEqSum (X := (comapSm3 (a ω.1) (Y (c ω.1))).X) _ _).symm.trans (sum_congr rfl fun y _ => ?_))
    refine (mul_mul_mul_comm ..).trans (congrArg (· * _) ((evalE4 ..).symm.trans (congrArg eval3 (propext ?_))))
    refine ⟨fun h => funext ?_, ?_⟩
    · rintro (l | l)
      exacts [congrFun h.1 l, congrFun h.2 l]
    · rintro rfl
      exact ⟨rfl, rfl⟩
  · refine Eq.ge ((inl4 (detCol fun i => (a i).up (Y (c i)).finsuppStrictBd) (hidAux Y) _).trans ?_)
    refine (congrArg (· + _) (add224 a (fun i => (Y (c i)).finsuppStrictBd) (supId a i fun l => y (.inl l)))).trans ?_
    exact (add_assoc ..).trans ((congrArg₂ (· + ·) (supE3 _) (sup17 ..)).trans (comapEqInl ..).symm)
  · rintro (_ | ⟨i, l | v⟩) x x' h
    exacts [h (.inl none) rfl, h (.inl (some ⟨i, l⟩)) rfl, h (.inr ⟨c i, v⟩) rfl]
  · rintro j (l | v) hj
    exacts [supEqNone _ hj l, supEqNone (a := fun m => end10 (Y m)) _ (mt (hc i j v) hj) v]
  · rintro (l | v)
    exacts [sup4 _ l, sup4 (a := fun m => end10 (Y m)) _ v]
variable [Fintype A] [Fintype B]
/-- 由locSm推得comapIdZXCond -/
theorem comapIdZXCond (t:mvMat B) (k:B → ι × A → ℚ) :
    (intE2 s t (comap2 a c Y) k).ZXH ((intE2 s t (detCol a) k).recInl2 (.inr none) c Y) := by
  refine kronT.ZXH.locSm (fun | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr p => .inr (.inr p)) ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_) fun z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rw [prod_const_one, one_mul]
    refine Eq.symm ((sum_mul ..).trans (sum_congr rfl fun β _ => (sum_mul ..).trans (sum_congr rfl fun α _ => ?_)))
    refine (mul_assoc ..).trans (congrArg _ ?_)
    by_cases h:z (.inr (.inl none)) = α.1
    · exact congrArg (fun i => _*(hidAux Y).T (c i) fun p => z (.inr (.inr p))) h
    · have h0 := valEqZero88 (a := a) (z := fun l => z (.inr (.inl l))) h
      exact (mul_eq_zero_of_left h0 _).trans (mul_eq_zero_of_left h0 _).symm
  · refine ((inl5 ..).trans (Eq.symm ((IteNeRightIffFlat.inl14 ..).trans ((congrArg (· + _) (inl5 ..)).trans ?_)))).le
    refine (add_assoc ..).trans (congrArg _ (Eq.symm ((inl4 _ (hidAux Y) _).trans ?_)))
    refine (congrArg (· + _) (add224 a (fun i => (Y (c i)).finsuppStrictBd) _)).trans ((add_assoc ..).trans ?_)
    exact congrArg _ (congrArg _ (add_zero _))
/-- 用基数控制ex -/
theorem comapLeMod [Nonempty M] (t:mvMat B) (k:B → ι × A → ℚ) (hc: ∀ i j, (Y (c j)).V → c j = c i → j = i)
    (hY: ∀ m, (Y m).T ≠ 0) (hR:0 ≤ R) (hq: ∀ m v, ‖(Y m).y v‖ ≤ R) (hG:0 < G) :
    (intE2 s t (detCol fun i => comapSm3 (a i) (Y (c i))) k).ex F G ≤
      (intE2 s t (detCol fun i => (a i).up ((Y (c i)).zMod7 F)) k).ex F G *
        Real.exp (Real.pi*R*Real.log (Fintype.card M)/G) := by
  refine (((shiftUncurry (Loc.reflA t) (comapSmGt3 a c Y hc) k).evalNe.trans (comapIdZXCond a c Y t k)).sumLeCard F hG).trans
    ((zModBd30 F (intE2 s t (detCol a) k) (.inr none) c Y hY hR
      (fun m v => (dist_zero_right _).trans_le (hq m v)) hG).trans
      (mul_le_mul_of_nonneg_right (kronT.ZXH.sumLeCard F ?_ hG) (Real.exp_pos _).le))
  refine kronT.ZXH.locSm id (fun _ => rfl) (fun _ _ => 1) (fun _ => id) (fun z => ?_) fun z _ => ?_
  · rw [prod_const_one, one_mul]
    rfl
  · refine ((IteNeRightIffFlat.add138 ..).trans ((congrArg (· + _) (inl5 ..)).trans ((add_assoc ..).trans ?_))).le
    exact Eq.symm ((inl5 ..).trans (congrArg _ (add224 a (fun i => (Y (c i)).zMod7 F) _)))
/-- 定义ackMem -/
private def ackMem:kronT := { kronT.mvPE Unit (Empty.elim:Empty → EuPl) with T := fun _ => 1 }
omit [Fintype A] in
/-- 改写得e.ZXH (comapSm3 e ackMem) -/
private theorem zSm (e:mvMat A):e.ZXH (comapSm3 e ackMem) := by
  refine ZXH.locSm (Sum.elim id Empty.elim) (Sum.rec (fun _ => rfl) fun v => v.elim)
    (fun l => Or.inr ⟨.inl l, rfl⟩) (fun _ _ => 1) (Sum.rec (fun _ => id) fun v => v.elim) (fun ω z => ?_)
    fun ω z _ => ?_
  · rw [prod_const_one, one_mul]
    exact (mul_one _).symm
  · exact Eq.ge ((comapEqInl ..).trans ((congrArg _ ((add_zero _).trans sum_const_zero)).trans (add_zero _)))
omit [Fintype A] in
/-- 推出(e.up c).up c'=e.up (c+c') -/
private theorem add22 (e:mvMat A) (c c':ℝ):(e.up c).up c' = e.up (c+c') :=
  congrArg (fun w => { e with finsuppStrictBd := w }) (add_assoc ..)
/-- 反证时用指数控制ex -/
theorem adjBd5 {r r':mvMat A} {Y:kronT} (h:r'.ZXH (comapSm3 r Y)) (hY:Y.T ≠ 0) (hR:0 ≤ R)
    (hq: ∀ v, ‖Y.y v‖ ≤ R) (hG:0 < G) (w:ℝ) (b:κ → mvMat A) (a:ι → mvMat A) (m:Matrix (Option κ) ι ℚ) :
    (adjE s (fun o => o.elim (r'.up w) b) a m).ex F G ≤
      (adjE s (fun o => o.elim (r.up (w+Y.zMod7 F)) b) a m).ex F G*Real.exp (Real.pi*R*Real.log 2/G) := by
  have h1:ackMem.T ≠ 0 := Function.ne_iff.2 ⟨fun _ => (), one_ne_zero⟩
  have h2:ackMem.zMod7 F = 0 := IteNeRightIffFlat.ssElimEq F ⟨Empty.elim⟩ h1
  have key := comapLeMod F (s := -s) (fun o:Option κ => o.elim (r.up w) b) Option.isSome
    (fun μ => cond μ ackMem Y) (detCol a) (fun α β => eval3 (β.2 = α.2)*m β.1 α.1) ?_ ?_ hR ?_ hG
  · rw [← addZeroCasesGt, ← addZeroCasesGt, Fintype.card_bool, Nat.cast_ofNat] at key
    rw [adjEqEval, adjEqEval, kronT.exp8, kronT.exp8, mul_assoc]
    refine mul_le_mul_of_nonneg_left (((zX4 (relationGen ?_) (ZXH.reflA _) _).sumLeCard F hG).trans (key.trans
      (mul_le_mul_of_nonneg_right ((zX4 (relationGen ?_) (ZXH.reflA _) _).sumLeCard F hG) (Real.exp_pos _).le)))
      (Real.exp_pos _).le
    · rintro (_ | k)
      exacts [comapSm42 r Y w ▸ h.up le_rfl, zSm _]
    · rintro (_ | k)
      · exact add22 r w _ ▸ ZXH.reflA _
      · simp [mvMat.up, h2]; exact ZXH.reflA (b k)
  · rintro (_ | i) (_ | j) v hvAux
    exacts [rfl, v.elim, absurd hvAux Bool.false_ne_true, v.elim]
  · rintro (_ | _)
    exacts [hY, h1]
  · rintro (_ | _) v
    exacts [hq v, v.elim]
end APF.FlatR.ProdOnePropext
end
end

/- P.M53872 -/
section
open Finset Filter Topology
noncomputable section
namespace APF.FlatR.FlatRec
variable {A B ι κ:Type}
/-- 要求ImpRight含one及zero -/
structure ImpRight (e:mvMat A) (ψ:A → ∀ l, e.X l):Prop where
  one: ∀ ω, e.T ω (ψ ω) = 1
  zero: ∀ ω x, x ≠ ψ ω → e.T ω x = 0
  wt: ∀ l x, e.wt l x = 0
/-- 定义push -/
def push (e:mvMat B) (φ:B → A):mvMat A := { e with T := Function.extend φ e.T 0 }
/-- 化简求e.suppLeUniv的值 -/
private theorem infPlace14 {e:mvMat A} (h: ∀ l x, e.wt l x = 0) (x: ∀ l, e.X l):e.suppLeUniv x = e.finsuppStrictBd := by
  simp [mvMat.suppLeUniv, h]
open Classical in
/-- 由Z和z构造insertUniv2 -/
private def insertUniv2 (e:mvMat B) (e':mvMat A) (ψ:B → ∀ l, e.X l) (ψ':B → ∀ l, e'.X l) :
    ZRec ℚ e.X e'.X e.d e'.d where
  Z := (insert 0 (univ.image e.d ∪ univ.image e'.d):Finset EuPl)
  place z := z
  p l := ⟨e.d l, by simp⟩
  p' l := ⟨e'.d l, by simp⟩
  hp _ := rfl
  hp' _ := rfl
  A z x x' := if ∃ β, (∀ l, e.d l = z → x l = ψ β l) ∧ ∀ l, e'.d l = z → x' l = ψ' β l then 1 else 0
  loc z x₁ x₂ x₁' x₂' h h' := by
    refine if_congr (exists_congr fun β => and_congr (forall₂_congr fun l hl => ?_)
      (forall₂_congr fun l hl => ?_)) rfl rfl
    · rw [h l (Subtype.ext hl)]
    · rw [h' l (Subtype.ext hl)]
/-- 反证得(push e φ).ZXH e' -/
theorem pushZX {e:mvMat B} {e':mvMat A} {φ:B → A} (hφ:Function.Injective φ) {ψ:B → ∀ l, e.X l}
    (he:ImpRight e ψ) (ψ':B → ∀ l, e'.X l) (hwt: ∀ l x, e'.wt l x = 0) (honeA: ∀ β, e'.T (φ β) (ψ' β) = 1)
    (hInrE: ∀ α x' β₀, e'.T α x' ≠ 0 → (∀ l, e'.d l = 0 → x' l = ψ' β₀ l) → ∃ β, α = φ β ∧ x' = ψ' β)
    (hd: ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l)
    (hlab: ∀ l β β', (∀ l', e'.d l' = e.d l → ψ' β l' = ψ' β' l') → ψ β l = ψ β' l)
    (hw:e.finsuppStrictBd ≤ e'.finsuppStrictBd):(push e φ).ZXH e' := by
  classical
  refine Relation.ReflTransGen.single ⟨hd, insertUniv2 e e' ψ ψ', fun α x => ?_, fun _ x x' _ _ => ?_⟩
  · have key: ∀ x', (∏ z, (insertUniv2 e e' ψ ψ').A z x x')*e'.T α x' ≠ 0 → ∃ β, α = φ β ∧ x' = ψ' β := by
      intro x' h
      obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h
      have h₀ := prod_ne_zero_iff.1 h₁ ⟨0, mem_insert_self _ _⟩ (mem_univ _)
      obtain ⟨β₀, -, hβ₀⟩ := (ite_ne_right_iff.1 h₀).1
      exact hInrE α x' β₀ h₂ hβ₀
    by_cases hα: ∃ β, φ β = α
    · obtain ⟨β, rfl⟩ := hα
      rw [Fintype.sum_eq_single (ψ' β) fun x' hx' => by
        by_contra h
        obtain ⟨β', h₁, h₂⟩ := key x' h
        exact hx' (hφ h₁ ▸ h₂)]
      change Function.extend φ e.T 0 (φ β) x = _
      rw [hφ.extend_apply, honeA, mul_one]
      by_cases hx:x = ψ β
      · subst hx
        exact (he.one β).trans (prod_eq_one fun z _ => ite_eq_left ⟨β, fun l _ => rfl, fun _ _ => rfl⟩).symm
      · obtain ⟨l, hl⟩ := Function.ne_iff.1 hx
        refine (he.zero β x hx).trans
          (prod_eq_zero (mem_univ ((insertUniv2 e e' ψ ψ').p l)) (ite_eq_right ?_)).symm
        rintro ⟨β', h₁, h₂⟩
        exact hl ((h₁ l rfl).trans (hlab l β β' h₂).symm)
    · change Function.extend φ e.T 0 α x = _
      rw [Function.extend_apply' _ _ _ hα]
      refine (sum_eq_zero fun x' _ => ?_).symm
      by_contra h
      obtain ⟨β, h₁, -⟩ := key x' h
      exact hα ⟨β, h₁.symm⟩
  · rw [infPlace14 (e := push e φ) he.wt, infPlace14 hwt]
    exact hw
/-- 改写证展开得push e id=e -/
theorem pushEqE (e:mvMat A):push e id = e := by
  unfold push
  rw [Function.extend_id]
/-- 反证得x=ψ ω -/
theorem ImpRight.xE57 {e:mvMat A} {ψ} (h:ImpRight e ψ) {ω x} (hx:e.T ω x ≠ 0):x = ψ ω :=
  by_contra fun H => hx (h.zero ω x H)
/-- 改写得e.ZXH e' -/
theorem zX3 {e e':mvMat A} {ψ ψ'} (he:ImpRight e ψ) (heAux:ImpRight e' ψ')
    (hd: ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l)
    (hlab: ∀ l β β', (∀ l', e'.d l' = e.d l → ψ' β l' = ψ' β' l') → ψ β l = ψ β' l)
    (hw:e.finsuppStrictBd ≤ e'.finsuppStrictBd):e.ZXH e' := by
  have := pushZX Function.injective_id he ψ' heAux.wt heAux.one
    (fun α _ _ h _ => ⟨α, rfl, heAux.xE57 h⟩) hd hlab hw
  rwa [pushEqE] at this
namespace ImpRight
variable {e:mvMat A} {ψ:A → ∀ l, e.X l} {e':mvMat B} {ψ':B → ∀ l, e'.X l}
/-- 用ite_eq_left推出ImpRight -/
theorem sub9 (A:Type) [Fintype A]:ImpRight (mvMat.sub9 A) fun ω _ => ω where
  one _ := by classical exact ite_eq_left rfl
  zero _ _ h := by classical exact ite_eq_right fun H => h (funext fun _ => H)
  wt _ _ := rfl
/-- 推出ImpRight (e.up c) ψ -/
theorem up (h:ImpRight e ψ) (c:ℝ):ImpRight (e.up c) ψ := ⟨h.one, h.zero, h.wt⟩
/-- 推出ImpRight e.matGroup ψ -/
theorem matGroup (h:ImpRight e ψ):ImpRight e.matGroup ψ := ⟨h.one, h.zero, h.wt⟩
/-- 推出ImpRight (e.evalIff t) ψ -/
theorem evalIff (h:ImpRight e ψ) (t:ℝ):ImpRight (e.evalIff t) ψ :=
  ⟨h.one, h.zero, fun l x => (congrArg (t * ·) (h.wt l x)).trans (mul_zero t)⟩
/-- 构造ImpRight所需见证 -/
theorem comapSm (h:ImpRight e ψ) (f:B → A):ImpRight (e.comapSm f) fun β => ψ (f β) :=
  ⟨fun _ => h.one _, fun _ => h.zero _, h.wt⟩
/-- 反证传递ImpRight条件 -/
theorem mul (h:ImpRight e ψ) (h':ImpRight e' ψ') :
    ImpRight (e.mul e') fun ω => Sum.rec (ψ ω.1) (ψ' ω.2) where
  one ω := (congrArg₂ (· * ·) (h.one ω.1) (h'.one ω.2)).trans (mul_one 1)
  zero ω x hx := by
    by_contra H
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 H
    refine hx (funext ?_)
    rintro (l | l)
    exacts [congrFun (h.xE57 h₁) l, congrFun (h'.xE57 h₂) l]
  wt := by
    rintro (l | l) x
    exacts [h.wt l x, h'.wt l x]
/-- 用prod_eq_zero推出ImpRight -/
theorem prodSubms {P:Type} [Fintype P] {A:P → Type} {e: ∀ p, mvMat (A p)} {ψ: ∀ p, A p → ∀ l, (e p).X l}
    (h: ∀ p, ImpRight (e p) (ψ p)):ImpRight (mvMat.prodSubms e) fun ω l => ψ l.1 (ω l.1) l.2 where
  one ω := prod_eq_one fun p _ => (h p).one _
  zero ω x hx := by
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hx
    exact prod_eq_zero (mem_univ l.1) ((h l.1).zero _ _ fun H => hl (congrFun H l.2))
  wt l x := (h l.1).wt l.2 x
end ImpRight
/-- 由detCol推得push8 -/
private theorem push8 (a:ι → mvMat B) [Fintype ι] {φ:B → A} (hφ:Function.Injective φ) (i:ι) (β:B) :
    (mvMat.detCol fun i => push (a i) φ).T (i, φ β) = (mvMat.detCol a).T (i, β) := by
  funext z
  simp only [mvMat.detCol, push, hφ.extend_apply]
/-- 逐点证T为零 -/
private theorem pushEqZero3 (a:ι → mvMat B) [Fintype ι] {φ:B → A} (i:ι) {α:A} (hα:α ∉ Set.range φ) :
    (mvMat.detCol fun i => push (a i) φ).T (i, α) = 0 := by
  funext z
  simp only [mvMat.detCol, push, Function.extend_apply' _ _ _ hα, kronT.recA, Pi.zero_apply, ite_self, sum_const_zero]
/-- 逐项，把ex化为积 -/
theorem adjEqExp3 [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F:Flat) {φ:B → A}
    (hφ:Function.Injective φ) (s G:ℝ) (b:κ → mvMat B) (a:ι → mvMat B) (m:Matrix κ ι ℚ) :
    (adjE s b a m).ex F G = Real.exp (s*(Real.log (Fintype.card A)-Real.log (Fintype.card B))/G) *
      (adjE s (fun k => push (b k) φ) (fun i => push (a i) φ) m).ex F G := by
  classical
  have hT:(adjE s (fun k => push (b k) φ) (fun i => push (a i) φ) m).T = (adjE s b a m).T := by
    funext z
    simp only [adjE, kronT.up, intE2, Fintype.sum_prod_type, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    refine sum_congr rfl fun k _ => (Fintype.sum_of_injective φ hφ _ _ (fun α hα => ?_) fun β => ?_).symm
    · refine sum_eq_zero fun i _ => mul_eq_zero_of_left (mul_eq_zero_of_right _ ?_) _
      exact congrFun (pushEqZero3 b k hα) _
    · simp only [push8 _ hφ]
      rfl
  have h:(adjE s (fun k => push (b k) φ) (fun i => push (a i) φ) m) =
      ((adjE s b a m).evalIffShift (adjE s (fun k => push (b k) φ) (fun i => push (a i) φ) m).T).up
        (-(s*(Real.log (Fintype.card A)-Real.log (Fintype.card B)))) := by
    simp only [adjE, kronT.up, kronT.evalIffShift, intE2, mvMat.detCol, push]
    congr 1
    ring
  rw [h, hT, kronT.exp8, ← mul_assoc, ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero, one_mul]
  rfl
end APF.FlatR.FlatRec
end
end

/- P.M23617 -/
section
open Finset
noncomputable section
namespace APF.FlatR.ProdOnePropext
open mvMat
variable {A B A' B' ι κ ι' κ':Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Fintype ι] [Fintype κ]
  [Fintype ι'] [Fintype κ'] (F:Flat) {s G R:ℝ}
/-- 将intE2值化为intE2 s t u k -/
theorem comapSm59 (t:mvMat B) (u:mvMat A) (φ:B' ≃ B) (ψ:A' ≃ A) (k:B → A → ℚ) :
    (intE2 s (t.comapSm φ) (u.comapSm ψ) fun β α => k (φ β) (ψ α)) = intE2 s t u k :=
  comapSm10 s t u φ ψ fun _ => Fintype.sum_equiv φ _ _ fun _ => Fintype.sum_equiv ψ _ _ fun _ => rfl
section mul
variable (b:κ → mvMat A) (a:ι → mvMat A) (m:Matrix κ ι ℚ) (b':κ' → mvMat B) (a':ι' → mvMat B)
  (m':Matrix κ' ι' ℚ)
/-- 由adjEqEval推得adjEqExp5 -/
private theorem adjEqExp5 [Nonempty A] [Nonempty B]:(adjE s b a m).ex F G*(adjE s b' a' m').ex F G =
    Real.exp (-(s*Real.log (Fintype.card (A × B)))/G)*(intE2 s (comapSm7 b b') (comapSm7 a a')
      fun β α => eval3 (β.2 = α.2)*Matrix.kroneckerMap (· * ·) m m' β.1 α.1).ex F G := by
  rw [adjEqEval, adjEqEval, kronT.exp8, kronT.exp8, mul_mul_mul_comm, exp49, ← mul289,
    ← comapSm59 _ _ (Equiv.prodProdProdComm κ κ' A B) (Equiv.prodProdProdComm ι ι' A B)]
  refine congrArg (fun k => _*(intE2 s (comapSm7 b b') (comapSm7 a a') k).ex F G) (funext₂ fun β α => ?_)
  rw [Prod.ext_iff, evalE4]
  exact mul_mul_mul_comm ..
/-- 用ex控制积 -/
theorem adjIdBd [Nonempty A] [Nonempty B] (hG:0 < G) :
    (adjE s b a m).ex F G*(adjE s b' a' m').ex F G ≤
      (adjE s (fun k:κ × κ' => (b k.1).mul (b' k.2)) (fun i:ι × ι' => (a i.1).mul (a' i.2))
        (Matrix.kroneckerMap (· * ·) m m')).ex F G := by
  rw [adjEqExp5, adjEqEval, kronT.exp8]
  exact mul_le_mul_of_nonneg_left ((shiftUncurry (comapSmGt2 b b') (comapSmGt2 a a') _).evalNe.sumLeCard F hG)
    (Real.exp_pos _).le
/-- 用基数控制ex -/
private theorem expBd129 {C:Type} [Fintype C] (t:mvMat C) (k:C → (ι × ι') × A × B → ℚ) (hR:0 ≤ R)
    (ha: ∀ i l, ‖(a i).d l‖ ≤ R) (ha': ∀ i l, ‖(a' i).d l‖ ≤ R) (hG:0 < G) :
    (intE2 s t (detCol fun p:ι × ι' => (a p.1).mul (a' p.2)) k).ex F G ≤
      (intE2 s t (comapSm7 a a') k).ex F G*Real.exp (Real.pi*R*Real.log (Fintype.card (ι × ι'))/G) := by
  refine ((shiftUncurry (Loc.reflA t) (locGt5 a a') k).evalNe.sumLeCard F hG).trans
    ((labBd2 F s t _ _ _ (comapSm7 a a').d (q₀ := .inl none) rfl k hR ?_ hG).trans (mul_le_mul_of_nonneg_right
      ((shiftUncurry (Loc.reflA t) (comapGtLoc a a') k).evalNe.sumLeCard F hG) (Real.exp_pos _).le))
  rintro (l | l)
  exacts [normLeR3 hR ha l, normLeR3 hR ha' l]
/-- 用基数控制ex -/
theorem adjBd4 [Nonempty A] [Nonempty B] (hG:0 < G) (hR:0 ≤ R) (hb: ∀ k l, ‖(b k).d l‖ ≤ R)
    (ha: ∀ i l, ‖(a i).d l‖ ≤ R) (hb': ∀ k l, ‖(b' k).d l‖ ≤ R) (ha': ∀ i l, ‖(a' i).d l‖ ≤ R) :
    (adjE s (fun k:κ × κ' => (b k.1).mul (b' k.2)) (fun i:ι × ι' => (a i.1).mul (a' i.2))
        (Matrix.kroneckerMap (· * ·) m m')).ex F G ≤
      (adjE s b a m).ex F G*(adjE s b' a' m').ex F G*Real.exp (Real.pi*R *
        (Real.log (Fintype.card (ι × ι'))+Real.log (Fintype.card (κ × κ')))/G) := by
  rw [adjEqExp5, adjEqEval, kronT.exp8, mul_assoc, mul_add, add_comm, add_div, Real.exp_add, ← mul_assoc (kronT.ex ..)]
  refine mul_le_mul_of_nonneg_left ((expBd129 F a a' _ _ hR ha ha' hG).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)) (Real.exp_pos _).le
  rw [addZeroCasesGt, addZeroCasesGt F G s (comapSm7 b b')]
  exact expBd129 F b b' _ _ hR hb hb' hG
end mul
/-- 分类时用连乘控制基数 -/
theorem prodSubmsGt5 {P:Type} [Fintype P] [DecidableEq P] (hG:0 < G) (b:κ → mvMat A)
    (a:ι → mvMat A) (m:Matrix κ ι ℚ):(adjE s b a m).ex F G^Fintype.card P ≤
      (adjE s (fun g:P → κ => mvMat.prodSubms fun p => b (g p)) (fun f:P → ι => mvMat.prodSubms fun p => a (f p))
        (Matrix.of fun g f => ∏ p, m (g p) (f p))).ex F G := by
  by_cases hA: ¬∀ _:P, Nonempty A
  · obtain ⟨p, hp⟩ := not_forall.1 hA
    have := not_nonempty_iff.1 hp
    rw [kronT.valEqZero84 F G (funext fun _ => Fintype.sum_empty _), zero_pow (Fintype.card_pos_iff.2 ⟨p⟩).ne']
    exact kronT.valNonneg16 ..
  rw [← card_univ, ← prod_const, adjEqEval, adjEqEval, kronT.exp8, kronT.exp8, prod_mul_distrib,
    exp56 s G (not_not.1 hA), ← prodEqProd3,
    ← comapSm59 _ _ (Equiv.arrowProdEquivProdArrow P (fun _ => κ) fun _ => A).symm
      (Equiv.arrowProdEquivProdArrow P (fun _ => ι) fun _ => A).symm]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
    ((shiftUncurry (prodSubmsGt3 b) (prodSubmsGt3 a) _).evalNe.sumLeCard F hG)) (prod_nonneg fun _ _ => (Real.exp_pos _).le)
  refine congrArg (fun k => (intE2 s (prodSm b P) (prodSm a P) k).ex F G) (funext₂ fun β α => ?_)
  rw [funext_iff, eval16]
  exact prod_mul_distrib
/-- 用ex控制基数 -/
theorem prodSubmsGt {P:Type} [Fintype P] [DecidableEq P] (hG:0 < G) (t:mvMat A) (a:ι → mvMat A) :
    (adjE s (fun _:Unit => t) a fun _ _ => 1).ex F G^Fintype.card P ≤
      (adjE s (fun _:Unit => mvMat.prodSubms fun _:P => t) (fun f:P → ι => mvMat.prodSubms fun p => a (f p))
        fun _ _ => 1).ex F G := by
  refine (prodSubmsGt5 F hG _ a _).trans_eq ?_
  rw [← adjIdId2 F _ _ _ (Equiv.refl (P → ι)) (Equiv.ofUnique Unit (P → Unit))]
  exact congrArg (fun m => (adjE s _ _ m).ex F G) (Matrix.ext fun _ _ => prod_const_one)
end APF.FlatR.ProdOnePropext
end
end

/- P.M07851 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
/-- Core含W'及dense -/
structure Core {K:Type} [Field K] (W:GsGeo K) where
  W':GsGeo K
  dense:W'.IsDense
  φ:W'.M.toSMS.Hom W.M.toSMS
  logAbs: ∀ (ι:Type) [Fintype ι] (S:W'.M.Sub ι), FMS.rank (M := W.M) (φ.app ι S) = FMS.rank S
  range: ∀ (ι:Type) [Fintype ι] (S:W.M.Sub ι), S ∈ Set.range (φ.app ι) ↔ S ∈ W.M.genCl W.stepSubsps ι
  F: ∀ x:PathP MAI, x.FSF → FMS.mapF φ (logAbs Unit) (W'.F x) = W.F x
  g: ∀ (g:MixRen) (y:W'.M.F), FMS.mapF φ (logAbs Unit) (g • y) = g • FMS.mapF φ (logAbs Unit) y
/-- 为@Core.dense给出projectionType95 -/
instance gi1257x22x0:projectionType95 @Core.dense := @Core.dense
/-- 改写证Core W非空 -/
theorem core6 {K:Type} [Field K] (hK: ∃ α:K, α ≠ 0 ∧ α ≠ 1) (W:GsGeo K):Nonempty (Core W) := by
  obtain ⟨b, range⟩ := asIdealE W
  exact ⟨{ W' := b.cardE
           dense := ⟨fun ι _ => b.cardEqUniv fun S => (range ι).le ⟨S, rfl⟩, hK⟩
           φ := b.φ
           logAbs := b.comapBdL
           range := fun ι _ S => by rw [← range]; rfl
           F := b.map_F
           g := b.algMap43 }⟩
namespace Core
section Field
variable {K:Type} [Field K] {W:GsGeo K} (c:Core W) {Γ:Type}
/-- 由FMS.mapF构造evalEqZero2 -/
def evalEqZero2 (y:c.W'.M.F):W.M.F := FMS.mapF c.φ (c.logAbs Unit) y
/-- 推出Isometry c.evalEqZero2 -/
theorem isoA:Isometry c.evalEqZero2 := FMS.isoCone _ _
/-- evalEqZero2与box换序 -/
theorem coneMatEq (x y:c.W'.M.F):c.evalEqZero2 (APF.RMA.box x y) = (APF.RMA.box (c.evalEqZero2 x) (c.evalEqZero2 y)) := FMS.coneE _ _ x y
/-- 证明evalEqZero2与数乘相容 -/
theorem isoEqEq (t:ℝ≥0) (x:c.W'.M.F):c.evalEqZero2 (t • x) = t • c.evalEqZero2 x := FMS.cone2 _ _ t x
/-- 推出c.evalEqZero2 0=0 -/
theorem valEqZero31:c.evalEqZero2 0 = 0 := FMS.coneEqZero _ _
/-- 构造cPair所需见证 -/
theorem isoEqEq2 (x y:c.W'.M.F):cPair (c.evalEqZero2 x) (c.evalEqZero2 y) = cPair x y ∧ radius (c.evalEqZero2 x) = radius x :=
  ⟨FMS.mat43 _ _ x y, by rw [radius, ← c.valEqZero31, c.isoA.dist_eq, radius]⟩
/-- 合并rankMes与mom1的条件 -/
theorem smLocEq2 (x:c.W'.M.F):(c.evalEqZero2 x).rankMes = x.rankMes ∧ (c.evalEqZero2 x).mom1 = x.mom1 :=
  ⟨FMS.cone3 _ _ x, FMS.coneE5 _ _ x⟩
/-- 证明evalEqZero2与数乘相容 -/
theorem smLocEq (g:MixRen) (x:c.W'.M.F):c.evalEqZero2 (g • x) = g • c.evalEqZero2 x := c.g g x
/-- 把c.evalEqZero2化为truncate -/
theorem smLocEq3 (A:ℝ≥0) (x:c.W'.M.F):c.evalEqZero2 (x.truncate A) = (c.evalEqZero2 x).truncate A := FMS.cone6 _ _ A x
/-- 将evalEqZero2值化为entF W Z -/
theorem rangeStepEq {Z:MSS → Γ} (h:Loc Z):c.evalEqZero2 (entF c.W' Z) = entF W Z := c.F _ (setoidKer h)
/-- 按定义证属于值域的判据 -/
theorem rangeIff10 (y:W.M.F):y ∈ Set.range c.evalEqZero2 ↔ StepSub W y := by
  refine ⟨?_, fun h => FMS.coneEqY _ _ fun t => (c.range Unit _).2 (h t)⟩
  rintro ⟨x, rfl⟩ t
  exact (c.range Unit _).1 ⟨x.step t, rfl⟩
/-- 用StabFix Z x刻画StabFix -/
theorem iffInj (Z:MSS → Γ) (x:c.W'.M.F):StabFix Z (c.evalEqZero2 x) ↔ StabFix Z x :=
  forall₂_congr fun g _ => by rw [← c.smLocEq, c.isoA.injective.eq_iff]
/-- 将dist值化为dist x y -/
private theorem dist8 (x y:c.W'.M.F):dist (c.evalEqZero2 x) (c.evalEqZero2 y) = dist x y := c.isoA.dist_eq x y
end Field
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} (c:Core W)
/-- 用存在性刻画SmComb -/
private theorem iffIffDns {Γ:Type} {Z:MSS → Γ} {y:W.M.F}:SmComb W Z y ↔ ∃ x, SmComb c.W' Z x ∧ c.evalEqZero2 x = y := by
  constructor
  · rintro ⟨hX, hZImpl⟩
    obtain ⟨x, rfl⟩ := (c.rangeIff10 y).2 hX
    exact ⟨x, ⟨fun t => (c.dense.dense Unit).ge trivial, (c.iffInj Z x).1 hZImpl⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(c.rangeIff10 _).1 ⟨x, rfl⟩, (c.iffInj Z x).2 hx.2⟩
/-- 由a和h构造combGram -/
private def combGram [NeZero p] {n η Λ} (𝒥:ExpSr c.W' n η Λ):ExpSr W n η Λ where
  comb E a := c.evalEqZero2 (𝒥.comb E a)
  add7 E a b h := by rw [𝒥.add7 E a b h, c.coneMatEq]
  spanEq E t a h := by rw [𝒥.spanEq E t a h, c.isoEqEq]
  gram E a b h := by rw [(c.isoEqEq2 _ _).1, 𝒥.gram E a b h]
  sub E i a h h0 := by rw [𝒥.sub E i a h h0]
  zMod_5 E a g h := by rw [← c.smLocEq, 𝒥.zMod_5 E a g h]
  spanEqTop E E' a h h' hd := by rw [𝒥.spanEqTop E E' a h h' hd]
  mvPDvdEval E a α γ β χ i hNeA h hl := by rw [𝒥.mvPDvdEval E a α γ β χ i hNeA h hl]
  submoduleZMod_22 E Z κ a ϱ h hZImpl hLamBd3 := by
    rw [← c.rangeStepEq hZImpl.2.1, ← c.isoEqEq, ← c.coneMatEq, ← c.coneMatEq, 𝒥.submoduleZMod_22 E Z κ a ϱ h hZImpl hLamBd3]
  mass E a h := by rw [← c.rangeStepEq h.1, (c.isoEqEq2 _ _).1, 𝒥.mass E a h]
  submoduleZMod_40 E Z a h hZImpl := by rw [← c.rangeStepEq (h.1.evalEqZero hZImpl.2.1), (c.isoEqEq2 _ _).1, 𝒥.submoduleZMod_40 E Z a h hZImpl]
  yMembership E a _ := (c.rangeIff10 _).1 ⟨_, rfl⟩
  prod E Z a b y y' h hZImpl hy hy' := by
    obtain ⟨x, hx, rfl⟩ := c.iffIffDns.1 hy
    obtain ⟨x', hx', rfl⟩ := c.iffIffDns.1 hy'
    rw [← c.coneMatEq, ← c.coneMatEq, c.dist8, c.dist8, c.dist8, 𝒥.prod E Z a b x x' h hZImpl hx hx']
  pos E Z a y h hZImpl hy := by
    obtain ⟨x, hx, rfl⟩ := c.iffIffDns.1 hy
    rw [(c.isoEqEq2 _ _).1]
    exact 𝒥.pos E Z a x h hZImpl hx
  moment E a k h := by
    rw [(c.smLocEq2 _).1, (c.isoEqEq2 _ 0).2]
    exact 𝒥.moment E a k h
  powDivisibility_3 E E' a ϱ h h' hLamBd3 := by
    rw [c.dist8]
    exact 𝒥.powDivisibility_3 E E' a ϱ h h' hLamBd3
  mean E a h := by rw [(c.smLocEq2 _).2, 𝒥.mean E a h]
  unit E a β h := by rw [𝒥.unit E a β h]
/-- 把poly2化为c.evalEqZero2 -/
private theorem combGramE [NeZero p] {n η Λ} (𝒥:ExpSr c.W' n η Λ) (l j E₁ E₂ s) :
    (c.combGram 𝒥).poly2 l j E₁ E₂ s = c.evalEqZero2 (𝒥.poly2 l j E₁ E₂ s) := rfl
/-- 使zeta4.comb与c.evalEqZero2相等 -/
theorem zEqComb [NeZero p] {n η Λ} (𝒥:ExpSr c.W' n η Λ) (h:𝒥.SmMod2): ∃ zeta4:ExpSr W n η Λ, zeta4.SmMod2 ∧
    ∀ {σ:Type} [Fintype σ] (E:σ → MSS → ZMod (p^n)) a, zeta4.comb E a = c.evalEqZero2 (𝒥.comb E a) := by
  refine ⟨c.combGram 𝒥, fun l j E₁ E₂ N s hE hN => ?_, fun _ _ => rfl⟩
  have hom := appRange p (N.map (ptEmb p))
    (fun v => (lo η l).toNNReal • 𝒥.poly2 l j E₁ E₂ (Function.invFun (ptEmb p) v)) (ptEmb p s) c.φ (c.logAbs Unit)
  change frobLim p _ (fun v => c.evalEqZero2 _) _ = c.evalEqZero2 _ at hom
  simp only [c.combGramE, ← c.isoEqEq, hom, c.dist8, (c.isoEqEq2 _ 0).2]
  exact h l j E₁ E₂ N s hE hN
end Core
end APF.ResGeo
end
end
