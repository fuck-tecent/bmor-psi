import Conjectures.Goldbach.AlreadRationalRadical.WeightedCoefficientSupport

/-! 用有限系统逼近积分列秩，检验极限模型在指定测试族上的取值。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M00243 -/
section
open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace APF
variable {N:Type} [CoordAlph N] {Q:PathP N → Prop} {J f:ColFunct N} {Δ:ℕ → ColFunct N}
  {ρ κ ρ' κ':Type}
namespace FCS
/-- 组合FCS数据得到subA -/
def subA [DecidableEq ρ] (s:FCS N ρ κ) (φ:ℝ):FCS N ρ (κ ⊕ ρ) :=
  ⟨fromCols s.v 1, Sum.elim s.x fun _ => PathP.zero, Sum.elim s.β fun _ => -φ⟩
/-- 组合FCS数据得到starE -/
def starE (x:PathP N) (β:ℝ) (x':PathP N) (β':ℝ):FCS N Unit Bool :=
  ⟨of fun _ _ => 1, fun b => if b then x' else x, fun b => if b then β' else β⟩
/-- 化简得(s.subA φ).IsAdmissible Q -/
theorem adm6 [DecidableEq ρ] {s:FCS N ρ κ} (hz:Q PathP.zero) (hx: ∀ i, Q (s.x i)) (φ:ℝ) :
    (s.subA φ).IsAdmissible Q :=
  ⟨by rintro (i | j); exacts [hx i, hz], fun j => ⟨.inr j, fun j' => by simp [subA, Matrix.one_apply]⟩⟩
/-- 按定义证明starAdm -/
theorem starAdm {x x':PathP N} (hx:Q x) (hx':Q x') (β β':ℝ):(starE x β x' β').IsAdmissible Q :=
  ⟨by rintro (_ | _); exacts [hx, hx'], fun _ => ⟨false, fun _ => rfl⟩⟩
/-- 化简得(idSys x β).IsAdmissible Q -/
theorem admA [DecidableEq ρ] {x:ρ → PathP N} (hx: ∀ j, Q (x j)) (β:ρ → ℝ):(idSys x β).IsAdmissible Q :=
  ⟨hx, fun j => ⟨j, fun j' => by simp [idSys, Matrix.one_apply]⟩⟩
/-- 推出(s.directSum s').IsAdmissible Q -/
theorem IsAdmissible.mprA [DecidableEq ρ] [DecidableEq ρ'] {s:FCS N ρ κ} {s':FCS N ρ' κ'} (h:s.IsAdmissible Q)
    (h':s'.IsAdmissible Q):(s.directSum s').IsAdmissible Q := by
  refine ⟨by rintro (i | i); exacts [h.1 i, h'.1 i], ?_⟩
  rintro (j | j)
  · obtain ⟨i, hi⟩ := h.2 j
    exact ⟨.inl i, by rintro (j' | j') <;> simp [FCS.directSum, blockTriangular, hi]⟩
  · obtain ⟨i, hi⟩ := h'.2 j
    exact ⟨.inr i, by rintro (j' | j') <;> simp [FCS.directSum, blockTriangular, hi]⟩
/-- 化简证明elimEqMat -/
theorem IsAdmissible.elimEqMat [DecidableEq ρ] [DecidableEq ρ'] {s:FCS N ρ κ} {s':FCS N ρ' κ'} (h:s.IsAdmissible Q)
    (h': ∀ i, Q (s'.x i)) {u:Matrix ρ κ' ℤ}
    (hu: ∀ j, ∃ i, (∀ j', s'.v j' i = if j' = j then 1 else 0) ∧ ∀ k, u k i = 0):(s.blockTriangular u s').IsAdmissible Q := by
  refine ⟨by rintro (i | i); exacts [h.1 i, h' i], ?_⟩
  rintro (j | j)
  · obtain ⟨i, hi⟩ := h.2 j
    exact ⟨.inl i, by rintro (j' | j') <;> simp [FCS.blockTriangular, hi]⟩
  · obtain ⟨i, hi, hi'⟩ := hu j
    exact ⟨.inr i, by rintro (j' | j') <;> simp [FCS.blockTriangular, hi, hi']⟩
end FCS
namespace ColumnAxioms
variable (h:ColumnAxioms Q f) [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
include h
/-- 用外延性得f s'≤f s -/
theorem monoSelLe {s:FCS N ρ κ} {s':FCS N ρ' κ'} (hs:s.IsAdmissible Q) (hs':s'.IsAdmissible Q) (e:ρ' ≃ ρ)
    (c:κ' → κ) (hvAux: ∀ j i, s'.v j i = s.v (e j) (c i)) (hx: ∀ i, s'.x i = s.x (c i))
    (hβ: ∀ i, s'.β i ≤ s.β (c i)):f s' ≤ f s := by
  refine h.mono s s' (selA ℤ e) (selA ℤ e.symm) (selA ℤ c)ᵀ hs hs' ?_ ?_ ?_ fun i i' hq => ?_
  · rw [selE, e.symm_comp_self, one6]
  · rw [selE, e.self_comp_symm, one6]
  · classical
    ext j i
    simp [Matrix.mul_apply, selA, hvAux]
  · obtain rfl:i = c i' := by simpa [selA] using hq
    exact ⟨(hx i').symm, hβ i'⟩
/-- 化简证双向比较得f s'=f s -/
theorem leHsEq {s:FCS N ρ κ} {s':FCS N ρ' κ'} (hs:s.IsAdmissible Q) (hs':s'.IsAdmissible Q) (e:ρ' ≃ ρ)
    (c:κ' ≃ κ) (hvAux: ∀ j i, s'.v j i = s.v (e j) (c i)) (hx: ∀ i, s'.x i = s.x (c i))
    (hβ: ∀ i, s'.β i = s.β (c i)):f s' = f s :=
  le_antisymm (h.monoSelLe hs hs' e c hvAux hx fun i => (hβ i).le)
    (h.monoSelLe hs' hs e.symm c.symm (by simp [hvAux]) (by simp [hx]) (by simp [hβ]))
/-- 逐点，将f化为和 -/
theorem starEqAdd {x x':PathP N} (hx:Q x) (hx':Q x') (β β':ℝ) :
    f (FCS.starE x β x' β') = f (FCS.twoTest x x' (β'-β))+β := by
  have e := h.raise (FCS.starE x 0 x' (β'-β)) β (FCS.starAdm hx hx' _ _)
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at e
  refine Eq.trans ?_ e
  simp only [FCS.starE, FCS.withShifts]
  congr 2
  funext b
  cases b <;> simp
/-- 按定义证核对starE对f的影响 -/
theorem starIdL {x x':PathP N} (hx:Q x) (hx':Q x') (β β':ℝ) :
    f (FCS.starE x β x' β') = f (FCS.starE x' β' x β) :=
  h.leHsEq (FCS.starAdm hx' hx _ _) (FCS.starAdm hx hx' _ _) (.refl _) Equiv.boolNot (fun _ _ => rfl)
    (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl)
/-- 改写得f (FCS.starE x β x β)=β -/
theorem star3 {x:PathP N} (hx:Q x) (β:ℝ):f (FCS.starE x β x β) = β := by
  have e := h.diag (fun _:Unit => x) (fun _ => β) fun _ => hx
  rw [Fintype.sum_unique] at e
  have hd := FCS.admA (fun _:Unit => hx) fun _ => β
  have ht := FCS.starAdm hx hx β β
  refine le_antisymm ?_ ?_
  · exact (h.monoSelLe hd ht (.refl _) (fun _ => ()) (fun _ _ => rfl) (by rintro (_ | _) <;> rfl)
      (by rintro (_ | _) <;> rfl)).trans e.le
  · exact e.ge.trans (h.monoSelLe ht hd (.refl _) (fun _ => false) (fun _ _ => rfl) (fun _ => rfl) fun _ => le_rfl)
/-- 用外延性估计和的上界 -/
theorem updateLeStar {s:FCS N ρ κ} (hs:s.IsAdmissible Q) [DecidableEq κ] (i:κ) {x':PathP N} (hx':Q x') (β':ℝ) :
    f ⟨s.v, Function.update s.x i x', Function.update s.β i β'⟩+s.β i ≤
      f s+f (FCS.starE (s.x i) (s.β i) x' β') := by
  let a:FCS N ρ (κ ⊕ Unit) :=
    ⟨fromCols s.v (replicateCol Unit fun j => s.v j i), Sum.elim s.x fun _ => x', Sum.elim s.β fun _ => β'⟩
  have hax: ∀ k, Q (a.x k) := by rintro (k | k); exacts [hs.1 k, hx']
  have ha:a.IsAdmissible Q := ⟨hax, fun j => (hs.2 j).elim fun k hk => ⟨.inl k, hk⟩⟩
  let d:FCS N Unit Unit := FCS.idSys (fun _ => s.x i) fun _ => s.β i
  have hd:d.IsAdmissible Q := FCS.admA (fun _ => hs.1 i) _
  have ht := FCS.starAdm (hs.1 i) hx' (s.β i) β'
  have hb:(d.blockTriangular (fromCols 0 1) a).IsAdmissible Q :=
    hd.elimEqMat hax fun j => (hs.2 j).elim fun k hk => ⟨.inl k, hk, fun _ => rfl⟩
  have h₁:f ⟨s.v, Function.update s.x i x', Function.update s.β i β'⟩ ≤ f a := by
    refine h.monoSelLe ha ⟨fun k => ?_, hs.2⟩ (.refl _) (fun k => if k = i then .inr () else .inl k) ?_ ?_ ?_
    · rcases eq_or_ne k i with rfl | hk
      · simpa using hx'
      · simpa [hk] using hs.1 k
    all_goals intros; split_ifs with hk <;> simp [a, hk]
  have h₂ := h.triangular d (fromCols 0 1) a hd ha hb
  have h₃:f (d.blockTriangular (fromCols 0 1) a) ≤ f ((FCS.starE (s.x i) (s.β i) x' β').directSum s) := by
    refine h.mono _ _ (fromBlocks 1 0 (replicateCol Unit fun j => s.v j i) 1)
      (fromBlocks 1 0 (-replicateCol Unit fun j => s.v j i) 1)
      (fromBlocks (of fun b _ => if b then 0 else 1) (fromCols 0 (of fun b _ => if b then 1 else 0))
        (of fun k _ => if k = i then -1 else 0) (fromCols 1 0)) (ht.mprA hs) hb ?_ ?_ ?_ ?_
    · simp [fromBlocks_multiply]
    · simp [fromBlocks_multiply]
    · ext (j | j) (k | k | k) <;>
        simp [FCS.blockTriangular, FCS.directSum, FCS.starE, d, a, FCS.idSys, Matrix.mul_apply, Matrix.one_apply]
    · rintro ((_ | _) | k) (k' | k' | k') <;>
        simp +contextual [FCS.blockTriangular, FCS.directSum, FCS.starE, d, a, FCS.idSys, Matrix.one_apply]
  rw [h.add _ _ hd ha, h.diag _ _ fun _ => hs.1 i, Fintype.sum_unique] at h₂
  rw [h.add _ _ ht hs] at h₃
  linarith
/-- 用和控制f -/
theorem starBd {s:FCS N ρ κ} (hs:s.IsAdmissible Q) {x':κ → PathP N} (hx': ∀ i, Q (x' i)) (β':κ → ℝ) :
    f ⟨s.v, x', β'⟩ ≤ f s + ∑ i, (f (FCS.starE (s.x i) (s.β i) (x' i) (β' i))-s.β i) := by
  classical
  have key: ∀ A:Finset κ, f ⟨s.v, A.piecewise x' s.x, A.piecewise β' s.β⟩ ≤
      f s + ∑ i ∈ A, (f (FCS.starE (s.x i) (s.β i) (x' i) (β' i))-s.β i) := fun A => by
    induction A using Finset.induction_on with
    | empty => simp
    | insert i A hi ih =>
      have hA:(⟨s.v, A.piecewise x' s.x, A.piecewise β' s.β⟩:FCS N ρ κ).IsAdmissible Q :=
        ⟨fun k => by by_cases hk:k ∈ A <;> simp [hk, hx', hs.1], hs.2⟩
      have := h.updateLeStar hA i (hx' i) (β' i)
      simp only [Finset.piecewise_eq_of_notMem _ _ _ hi] at this
      rw [Finset.piecewise_insert, Finset.piecewise_insert, Finset.sum_insert hi]
      linarith
  simpa using key Finset.univ
/-- 按定义得f s≤f (s.subA φ) -/
theorem admReflLe {s:FCS N ρ κ} (hz:Q PathP.zero) (hs:s.IsAdmissible Q) (φ:ℝ):f s ≤ f (s.subA φ) :=
  h.monoSelLe (FCS.adm6 hz hs.1 φ) hs (.refl _) .inl (fun _ _ => rfl) (fun _ => rfl) fun _ => le_rfl
end ColumnAxioms
section Model
variable [DecidableEq N] (hQ:PlusIffMoveAdd Q)
include hQ
/-- 化简证gsPosPart同时作上界 -/
theorem PlusIffMoveAdd.subLeNorm (hp: ∀ I x x' ϑ, Q x → Q x' → PathP.OnChain I x x' →
      f (FCS.twoTest x x' ϑ) ≤ ϑ+gsPosPart (PathP.entropyDist I x x') ϑ) {x:PathP N} (hx:Q x) (ϑ:ℝ) :
    f (FCS.twoTest x PathP.zero ϑ)-ϑ ≤ gsPosPart x.norm ϑ ∧
      f (FCS.twoTest PathP.zero x ϑ)-ϑ ≤ gsPosPart x.norm ϑ := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have e:PathP.entropyDist I PathP.zero x = PathP.entropyDist I x PathP.zero := by simp only [PathP.entropyDist, sub_sq_comm]
  have h₁ := hp I x _ ϑ hx hQ.zero hI.evalIff18
  have h₂ := hp I _ x ϑ hQ.zero hx hI.evalIff18.symm
  rw [e] at h₂
  rw [hI.valEqNorm] at h₁ h₂
  constructor <;> linarith
variable (h:GsAxioms Q J Δ) (hf:BGtAdmSub Q J f)
include h hf
omit hQ in
/-- 用和控制f -/
theorem BGtAdmSub.expBd13 (I:Finset N) (x x':PathP N) (ϑ:ℝ) (hx:Q x) (hx':Q x') (hc:PathP.OnChain I x x') :
    f (FCS.twoTest x x' ϑ) ≤ ϑ+gsPosPart (PathP.entropyDist I x x') ϑ :=
  (hf.le _ (FCS.starAdm hx hx' 0 ϑ)).trans (h.pair I x x' ϑ hx hx' hc).le
/-- gsPosPart同时作上界 -/
theorem BGtAdmSub.subLeNorm {x:PathP N} (hx:Q x) (ϑ:ℝ) :
    f (FCS.twoTest x PathP.zero ϑ)-ϑ ≤ gsPosPart x.norm ϑ ∧
      f (FCS.twoTest PathP.zero x ϑ)-ϑ ≤ gsPosPart x.norm ϑ := hQ.subLeNorm (hf.expBd13 h) hx ϑ
/-- 由sum_le_sum推得tendstoGtTop30 -/
theorem BGtAdmSub.tendstoGtTop30 [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s:FCS N ρ κ} (hs:s.IsAdmissible Q) :
    Tendsto (fun φ => f (s.subA φ)) atTop (𝓝 (f s)) := by
  choose c hc using hs.2
  have hs':s.IsAdmissible Q := ⟨hs.1, fun j => ⟨c j, hc j⟩⟩
  let d:FCS N ρ (κ ⊕ ρ) := ⟨fromCols s.v 1, Sum.elim s.x (s.x ∘ c), Sum.elim s.β (s.β ∘ c)⟩
  have hd:d.IsAdmissible Q :=
    ⟨by rintro (i | j); exacts [hs.1 i, hs.1 _], fun j => ⟨.inl (c j), hc j⟩⟩
  have h₁:f d ≤ f s := hf.bGt.monoSelLe hs' hd (.refl _) (Sum.elim id c)
    (by rintro j (i | i) <;> simp [d, hc, Matrix.one_apply]) (by rintro (i | i) <;> rfl) (by rintro (i | i) <;> rfl)
  have h₂: ∀ φ, f (s.subA φ) ≤ f s + ∑ j, gsPosPart (s.x (c j)).norm (s.β (c j)+φ) := fun φ => by
    refine (hf.bGt.starBd hd (FCS.adm6 hQ.zero hs.1 φ).1 (s.subA φ).β).trans (add_le_add h₁ ?_)
    rw [Fintype.sum_sum_type]
    simp only [d, FCS.subA, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, hf.bGt.star3 (hs.1 _), sub_self,
      Finset.sum_const_zero, zero_add]
    refine Finset.sum_le_sum fun j _ => ?_
    have := (hf.subLeNorm hQ h (hs.1 (c j)) (s.β (c j)+φ)).2
    rw [hf.bGt.starIdL (hs.1 _) hQ.zero, hf.bGt.starEqAdd hQ.zero (hs.1 _), sub_neg_eq_add]
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (hf.bGt.admReflLe hQ.zero hs') h₂
  simpa using (tendsto_finsetSum _ fun j _ => (tendstoTop6 (s.x (c j)).norm).comp
    (tendsto_atTop_add_const_left atTop (s.β (c j)) tendsto_id)).const_add (f s)
end Model
end APF
end
end

/- P.M48067 -/
section
open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace APF
variable {N:Type} [CoordAlph N] {Q:PathP N → Prop} {J f:ColFunct N} {Δ:ℕ → ColFunct N} {ρ κ ρ' κ':Type}
/-- MemBlocks含x及mem -/
structure MemBlocks (Q:PathP N → Prop) where
  x:PathP N
  mem:Q x
  β:ℝ
namespace MemBlocks
/-- 为MemBlocks Q给出Preorder -/
instance:Preorder (MemBlocks Q) where
  le l l' := l.x = l'.x ∧ l.β ≤ l'.β
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
/-- 以l.x为首项构造mvPPoly2 -/
def mvPPoly2 (ϑ:ℝ) (l:MemBlocks Q):MemBlocks Q := ⟨l.x, l.mem, l.β+ϑ⟩
/-- 以v为首项构造liEqInl -/
def liEqInl (v:Matrix ρ κ ℤ) (l:κ → MemBlocks Q):FCS N ρ κ := ⟨v, fun i => (l i).x, fun i => (l i).β⟩
open Classical in
/-- 用和定义uNeRk -/
def uNeRk (f:ColFunct N) (φ:ℝ) {ρ κ:Type} [Fintype ρ] [Fintype κ] (v:Matrix ρ κ ℤ) (l:κ → MemBlocks Q):ℝ :=
  f ((liEqInl v l).subA φ)+Fintype.card ρ*φ
variable [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']
/-- 将uNeRk化为和 -/
theorem card35 [DecidableEq ρ] (φ:ℝ) (v:Matrix ρ κ ℤ) (l:κ → MemBlocks Q) :
    uNeRk f φ v l = f ((liEqInl v l).subA φ)+Fintype.card ρ*φ := by
  unfold uNeRk
  congr!
variable (hz:Q PathP.zero) (h:ColumnAxioms Q f)
include hz
omit [Fintype ρ] [Fintype κ] in
/-- 核验高斯模型中的liEqInl -/
theorem adm6 [DecidableEq ρ] (φ:ℝ) (v:Matrix ρ κ ℤ) (l:κ → MemBlocks Q):((liEqInl v l).subA φ).IsAdmissible Q :=
  FCS.adm6 hz (fun i => (l i).mem) φ
include h
/-- 将f化为相反数 -/
theorem wittEqCard [DecidableEq ρ] (φ:ℝ) :
    f (FCS.idSys (fun _:ρ => PathP.zero) fun _ => -φ) = -(Fintype.card ρ*φ) := by
  simp [h.diag _ _ fun _ => hz]
/-- 改写得uNeRk f φ v l=0 -/
theorem valEqZero86 (φ:ℝ) [IsEmpty κ] (v:Matrix ρ κ ℤ) (l:κ → MemBlocks Q):uNeRk f φ v l = 0 := by
  classical
  have hd:(FCS.idSys (fun _:ρ => PathP.zero) fun _ => -φ).IsAdmissible Q := FCS.admA (fun _ => hz) _
  rw [card35, ← h.leHsEq (adm6 hz φ v l) hd (.refl _)
    (Equiv.emptySum κ ρ).symm (fun _ _ => rfl) (fun _ => rfl) fun _ => rfl, wittEqCard hz h, neg_add_cancel]
/-- 双向比较，将uNeRk化为和 -/
theorem matEqCard3 {φ φ':ℝ} (hφ:φ ≤ φ') [DecidableEq ρ] (v:Matrix ρ κ ℤ) (l:κ → MemBlocks Q) :
    uNeRk f φ' (fromCols v (1:Matrix ρ ρ ℤ)) (Sum.elim l fun _ => mvPPoly2 (-φ) ⟨PathP.zero, hz, 0⟩) =
      uNeRk f φ v l+Fintype.card ρ*(φ'-φ) := by
  rw [card35, card35, le_antisymm
    (h.monoSelLe (adm6 hz φ v l) (adm6 hz φ' _ _) (.refl _) (Sum.elim id .inr) ?_ ?_ ?_)
    (h.monoSelLe (adm6 hz φ' _ _) (adm6 hz φ v l) (.refl _) .inl ?_ ?_ ?_)]
  · ring
  · rintro j ((i | i) | i) <;> rfl
  · rintro ((i | i) | i) <;> rfl
  · rintro ((i | i) | i) <;> simp [FCS.subA, liEqInl, mvPPoly2, hφ]
  · rintro j (i | i) <;> rfl
  · rintro (i | i) <;> rfl
  · rintro (i | i) <;> simp [FCS.subA, liEqInl, mvPPoly2]
/-- 将uNeRk值化为uNeRk f φ v l -/
theorem subE32 (φ ϑ:ℝ) (v:Matrix ρ κ ℤ) (l:κ → MemBlocks Q) :
    uNeRk f (φ-ϑ) v (fun i => mvPPoly2 ϑ (l i)) = uNeRk f φ v l := by
  classical
  have e:(liEqInl v fun i => mvPPoly2 ϑ (l i)).subA (φ-ϑ) =
      ((liEqInl v l).subA φ).withShifts fun i => ((liEqInl v l).subA φ).β i+ϑ := by
    simp only [FCS.subA, FCS.withShifts, liEqInl, mvPPoly2]
    congr 1
    funext i
    rcases i with i | i
    · rfl
    · simp [neg_add_eq_sub]
  rw [card35, card35, e, h.raise _ _ (adm6 hz φ v l)]
  ring
/-- 由subA推得fromColsE3 -/
theorem fromColsE3 [DecidableEq ρ] [DecidableEq ρ'] (φ:ℝ) (v:Matrix ρ κ ℤ) (l:κ → MemBlocks Q)
    (w:Matrix ρ κ' ℤ) (v':Matrix ρ' κ' ℤ) (l':κ' → MemBlocks Q) :
    (((liEqInl v l).subA φ).blockTriangular (fromCols w 0) ((liEqInl v' l').subA φ)).IsAdmissible Q ∧
    f ((liEqInl (fromBlocks v w 0 v') (Sum.elim l l')).subA φ) =
      f (((liEqInl v l).subA φ).blockTriangular (fromCols w 0) ((liEqInl v' l').subA φ)) := by
  have hb:(((liEqInl v l).subA φ).blockTriangular (fromCols w 0) ((liEqInl v' l').subA φ)).IsAdmissible Q :=
    (adm6 hz φ v l).elimEqMat (adm6 hz φ v' l').1 fun j =>
      ⟨.inr j, fun j' => by simp [FCS.subA, Matrix.one_apply], fun _ => rfl⟩
  refine ⟨hb, h.leHsEq hb (adm6 hz φ _ _) (.refl _) (Equiv.sumSumSumComm _ _ _ _) ?_ ?_ ?_⟩
  · rintro (j | j) ((i | i) | (i | i)) <;> simp [FCS.subA, FCS.blockTriangular, liEqInl, Matrix.one_apply]
  · rintro ((i | i) | (i | i)) <;> rfl
  · rintro ((i | i) | (i | i)) <;> rfl
/-- 环化简，将uNeRk化为和 -/
theorem matEqAdd7 (φ:ℝ) (v:Matrix ρ κ ℤ) (l:κ → MemBlocks Q) (v':Matrix ρ' κ' ℤ) (l':κ' → MemBlocks Q) :
    uNeRk f φ (fromBlocks v 0 0 v') (Sum.elim l l') = uNeRk f φ v l+uNeRk f φ v' l' := by
  classical
  have e := h.add _ _ (adm6 hz φ v l) (adm6 hz φ v' l')
  rw [card35, card35, card35, (fromColsE3 hz h φ v l 0 v' l').2, fromCols_zero, ← FCS.directSum, e]
  simp only [Fintype.card_sum, Nat.cast_add]
  ring
/-- 用uNeRk控制和 -/
theorem addLeMat3 (φ:ℝ) (v:Matrix ρ κ ℤ) (l:κ → MemBlocks Q) (w:Matrix ρ κ' ℤ) (v':Matrix ρ' κ' ℤ)
    (l':κ' → MemBlocks Q):uNeRk f φ v l+uNeRk f φ v' l' ≤ uNeRk f φ (fromBlocks v w 0 v') (Sum.elim l l') := by
  classical
  obtain ⟨hb, e⟩ := fromColsE3 hz h φ v l w v' l'
  have := h.triangular _ _ _ (adm6 hz φ v l) (adm6 hz φ v' l') hb
  rw [h.add _ _ (adm6 hz φ v l) (adm6 hz φ v' l')] at this
  rw [card35, card35, card35, e, Fintype.card_sum, Nat.cast_add]
  linarith
/-- 由单调性比较uNeRk的取值 -/
theorem mulBd37 (φ:ℝ) (v:Matrix ρ κ ℤ) (l:κ → MemBlocks Q) (q:Matrix κ κ' ℤ) (l':κ' → MemBlocks Q)
    (hq: ∀ i i', q i i' ≠ 0 → l' i' ≤ l i):uNeRk f φ (v*q) l' ≤ uNeRk f φ v l := by
  classical
  rw [card35, card35, add_le_add_iff_right]
  refine h.mono _ _ 1 1 (fromBlocks q 0 0 1) (adm6 hz φ v l) (adm6 hz φ _ l') (by simp) (by simp) ?_ ?_
  · simp [FCS.subA, liEqInl, fromCols_mul_fromBlocks]
  · rintro (i | i) (i' | i') hi
    · exact ⟨(hq i i' hi).1.symm, (hq i i' hi).2⟩
    · exact (hi rfl).elim
    · exact (hi rfl).elim
    · exact ⟨rfl, le_rfl⟩
/-- 比较uNeRk在p*v和v处 -/
theorem mulBd36 (φ:ℝ) (p:Matrix ρ' ρ ℤ) (v:Matrix ρ κ ℤ) (l:κ → MemBlocks Q) :
    uNeRk f φ (p*v) l ≤ uNeRk f φ v l := by
  classical
  have hd:(FCS.idSys (fun _:ρ => PathP.zero) fun _ => -φ).IsAdmissible Q := FCS.admA (fun _ => hz) _
  have hd':(FCS.idSys (fun _:ρ' => PathP.zero) fun _ => -φ).IsAdmissible Q := FCS.admA (fun _ => hz) _
  have hb := hd.elimEqMat (u := fromCols v 0) (adm6 hz φ (p*v) l).1 fun j =>
    ⟨.inr j, fun j' => by simp [FCS.subA, Matrix.one_apply], fun _ => rfl⟩
  have h₁ := h.triangular _ _ _ hd (adm6 hz φ (p*v) l) hb
  have h₂ := h.mono _ _ (fromBlocks 1 0 p 1) (fromBlocks 1 0 (-p) 1)
    (fromBlocks (fromRows 0 1) (fromBlocks 1 0 0 0) (-p) (fromCols 0 1)) ((adm6 hz φ v l).mprA hd') hb
    (by simp [fromBlocks_multiply]) (by simp [fromBlocks_multiply])
    (by
      simp only [FCS.blockTriangular, FCS.directSum, FCS.idSys, FCS.subA, liEqInl, fromBlocks_multiply, mul_fromCols, Matrix.one_mul,
        Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, fromCols_mul_fromBlocks,
        fromCols_mul_fromRows]
      ext (j | j) (i | i | i) <;> simp)
    (by rintro ((i | i) | i) (i' | i' | i') <;>
      simp +contextual [FCS.blockTriangular, FCS.directSum, FCS.idSys, FCS.subA, liEqInl, Matrix.one_apply])
  rw [h.add _ _ hd (adm6 hz φ _ l), wittEqCard hz h] at h₁
  rw [h.add _ _ (adm6 hz φ v l) hd', wittEqCard hz h] at h₂
  rw [card35, card35]
  linarith
/-- 环化简，将uNeRk化为差 -/
theorem rankEqOne (φ:ℝ) (l:MemBlocks Q) :
    uNeRk f φ (of fun _ _:Unit => 1) (fun _ => l) = f (FCS.twoTest l.x PathP.zero (-φ-l.β))-(-φ-l.β) := by
  rw [card35, ← h.leHsEq (adm6 hz φ _ fun _ => l) (FCS.starAdm l.mem hz l.β (-φ)) (.refl _)
    Equiv.boolEquivPUnitSumPUnit, h.starEqAdd l.mem hz]
  · simp; ring
  · rintro _ (_ | _) <;> rfl
  · rintro (_ | _) <;> rfl
  · rintro (_ | _) <;> rfl
end MemBlocks
/-- 改写得ϑ≤f (FCS.twoTest x x' ϑ) -/
theorem ColumnAxioms.diagHxLe (h:ColumnAxioms Q f) {x x':PathP N} (hx:Q x) (hx':Q x') (ϑ:ℝ):ϑ ≤ f (FCS.twoTest x x' ϑ) := by
  have e := h.diag (fun _:Unit => x') (fun _ => ϑ) fun _ => hx'
  rw [Fintype.sum_unique] at e
  exact e.ge.trans (h.monoSelLe (FCS.starAdm hx hx' 0 ϑ) (FCS.admA (fun _ => hx') _) (.refl _)
    (fun _ => true) (fun _ _ => rfl) (fun _ => rfl) fun _ => le_rfl)
variable [DecidableEq N]
/-- 由同余性证极限为零 -/
theorem BGtAdmSub.tendstoGtBot (hQ:PlusIffMoveAdd Q) (h:GsAxioms Q J Δ) (hf:BGtAdmSub Q J f) (l:MemBlocks Q) :
    Tendsto (fun φ => MemBlocks.uNeRk f φ (fun _ _:Unit => 1) fun _ => l) atBot (𝓝 0) := by
  refine Tendsto.congr (fun φ => (MemBlocks.rankEqOne hQ.zero hf.bGt φ l).symm) ?_
  refine squeeze_zero (fun φ => sub_nonneg.2 (hf.bGt.diagHxLe l.mem hQ.zero _))
    (fun φ => (hf.subLeNorm hQ h l.mem _).1) ((tendstoTop6 _).comp ?_)
  exact tendsto_atTop_add_const_right _ _ tendsto_neg_atBot_atTop
/-- 给出高斯模型条件 -/
def BGtAdmSub.evalIffMonotone (hQ:PlusIffMoveAdd Q) (h:GsAxioms Q J Δ) (hf:BGtAdmSub Q J f):PreShift (MemBlocks Q) where
  o := ⟨PathP.zero, hQ.zero, 0⟩
  sh := MemBlocks.mvPPoly2
  monotone6 _ _ _ h := ⟨h.1, add_le_add_left h.2 _⟩
  addBd27 _ _ _ := ⟨⟨rfl, (add_assoc _ _ _).le⟩, rfl, (add_assoc _ _ _).ge⟩
  lBd _ := ⟨rfl, (add_zero _).le⟩
  lBd2 _ h _ := ⟨rfl, le_add_of_nonneg_right h⟩
  r := MemBlocks.uNeRk f
  valEqZero86 φ := MemBlocks.valEqZero86 hQ.zero hf.bGt φ
  matEqCard3 _ _ hφ := MemBlocks.matEqCard3 hQ.zero hf.bGt hφ
  subE32 φ ϑ := MemBlocks.subE32 hQ.zero hf.bGt φ ϑ
  matEqAdd7 φ := MemBlocks.matEqAdd7 hQ.zero hf.bGt φ
  mulBd37 φ := MemBlocks.mulBd37 hQ.zero hf.bGt φ
  mulBd36 φ := MemBlocks.mulBd36 hQ.zero hf.bGt φ
  addLeMat3 φ := MemBlocks.addLeMat3 hQ.zero hf.bGt φ
  tendstoGtBot := hf.tendstoGtBot hQ h
end APF
end
end

/- P.M58714 -/
section
open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace APF
variable {N:Type} [CoordAlph N] [DecidableEq N] {Q:PathP N → Prop} {J f:ColFunct N} {Δ:ℕ → ColFunct N}
  {hQ:PlusIffMoveAdd Q} {h:GsAxioms Q J Δ} {hf:BGtAdmSub Q J f} (W:(hf.evalIffMonotone hQ h).Real)
namespace BGtAdmSub
/-- 把W.U l化为缩放 -/
theorem memE (l:MemBlocks Q):W.U l = W.C.scale (-l.β) (W.U ⟨l.x, l.mem, 0⟩) := by
  rw [← W.hEq6]
  exact congrArg W.U (by simp [BGtAdmSub.evalIffMonotone, MemBlocks.mvPPoly2])
/-- 由同余性证明sms36 -/
theorem sms36 {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v:Matrix ρ κ ℤ) (l:κ → MemBlocks Q)
    (hvAux:(MemBlocks.liEqInl v l).IsAdmissible Q):SMS.Sub.isUnitGtElim v (fun i => W.U (l i)) ∈ W.C.L ρ ∧
      W.C.toLatSys.logIdx (SMS.Sub.isUnitGtElim v fun i => W.U (l i)) = f (MemBlocks.liEqInl v l) := by
  have e: ∀ φ, W.C.toLatSys.logIdx (W.C.subA φ (SMS.Sub.isUnitGtElim v fun i => W.U (l i))) = f ((MemBlocks.liEqInl v l).subA φ) :=
    fun φ => (W.value φ v l).trans (sub_eq_iff_eq_add.2 (MemBlocks.card35 φ v l))
  have hL := CSys.sMem8 (CSys.smsMem2 v fun i => W.mem (l i))
    fun φ => (hf.bGt.admReflLe hQ.zero hvAux φ).trans (e φ).ge
  exact ⟨hL, tendsto_nhds_unique ((CSys.tendstoGtInt hL).congr e) (hf.tendstoGtTop30 hQ h hvAux)⟩
/-- 改写得W.U l∈W.C.L Unit -/
theorem admMemMem (l:MemBlocks Q):W.U l ∈ W.C.L Unit := by
  have := (sms36 W 1 (fun _:Unit => l) (FCS.admA (fun _ => l.mem) _)).1
  rwa [SMS.Sub.matEqU] at this
open Classical in
/-- 按条件分段定义sub153 -/
def sub153 (x:PathP N):W.C.Sub Unit := if hx:Q x then W.U ⟨x, hx, 0⟩ else ⊥
/-- 推出sub153 W x=W.U ⟨x,hx,0⟩ -/
theorem diteEqLeftEq3 {x:PathP N} (hx:Q x):sub153 W x = W.U ⟨x, hx, 0⟩ := dite_eq_left hx
/-- 推出sub153 W PathP.zero=W.C.o -/
theorem evalIffE14:sub153 W PathP.zero = W.C.o := (diteEqLeftEq3 W hQ.zero).trans W.unitA
/-- 改写核对p条件 -/
theorem generalPositionGt2:W.C.toLatSys.GeneralPositionA fun p:{x // Q x} × ℝ => W.C.scale p.2 (sub153 W p.1.1) := by
  refine ⟨fun p => CSys.hSTendstoMem _ (diteEqLeftEq3 W p.1.2 ▸ admMemMem W _), fun ι _ S hS ε hε => ?_⟩
  obtain ⟨e, he⟩ := W.gen.2 ι S hS ε hε
  obtain ⟨e', heAux⟩ := GenCases.polyEqMap (V := fun p:{x // Q x} × ℝ => W.C.scale p.2 (sub153 W p.1.1))
    (U := fun p:MemBlocks Q × ℝ => W.C.subA p.2 (W.U p.1)) (fun p => by
      have := GenCases.lId3 (fun p:{x // Q x} × ℝ => W.C.scale p.2 (sub153 W p.1.1)) (⟨p.1.x, p.1.mem⟩, -p.1.β)
        (⟨_, hQ.zero⟩, p.2)
      rwa [evalIffE14, diteEqLeftEq3 W p.1.mem, ← memE, ← SMS.Sub.nId W.C.o] at this) e
  exact ⟨e', heAux ▸ he⟩
/-- 由T和U构造uZeroMem -/
def uZeroMem:ClZero Q f where
  T := W.C
  U := sub153 W
  U_zero := evalIffE14 W
  mem _ hx := diteEqLeftEq3 W hx ▸ W.mem _
  gen := generalPositionGt2 W
  value s hs := by
    have := (sms36 W s.v (fun i => ⟨s.x i, hs.1 i, s.β i⟩) hs).2
    simp only [memE W ⟨_, _, s.β _⟩, ← diteEqLeftEq3] at this
    exact this
end BGtAdmSub
end APF
end
end

/- P.M70853 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
variable {N:Type} [CoordAlph N] [DecidableEq N] {Q:PathP N → Prop} {J f:ColFunct N} {Δ:ℕ → ColFunct N}
/-- 高斯模型中ClZero Q f非空 -/
theorem uZero (hQ:PlusIffMoveAdd Q) (h:GsAxioms Q J Δ) (hf:BGtAdmSub Q J f):Nonempty (ClZero Q f) :=
  (hf.evalIffMonotone hQ h).localNeZero2.map BGtAdmSub.uZeroMem
namespace ClZero
variable (R:ClZero Q f) (hQ:PlusIffMoveAdd Q)
omit [DecidableEq N] in
/-- 化简得R.U x∈R.T.L Unit -/
theorem fMemMem {x:PathP N} (hx:Q x):R.U x ∈ R.T.L Unit := by
  simpa only [CSys.sId (R.mem x hx)] using R.gen.1 (⟨x, hx⟩, 0)
omit [DecidableEq N] in
/-- 将logIdx值化为ϑ -/
private theorem int29 {x:PathP N} (hx:Q x) (hf:ColumnAxioms Q f) (ϑ:ℝ) :
    R.T.toLatSys.logIdx (R.T.scale (-ϑ) (R.U x)) = ϑ := by
  have := R.value (FCS.idSys (fun _:Unit => x) fun _ => ϑ) (FCS.admA (fun _ => hx) _)
  rw [hf.diag _ _ fun _ => hx, Fintype.sum_unique] at this
  simpa only [FCS.idSys, SMS.Sub.matEqU] using this
omit [DecidableEq N] in
/-- 改写证核对logIdx与f相等 -/
private theorem intEqAbs {x x':PathP N} (hx:Q x) (hx':Q x') (β β':ℝ) :
    R.T.toLatSys.logIdx (R.T.scale (-β) (R.U x) ⊔ R.T.scale (-β') (R.U x')) = f (FCS.starE x β x' β') := by
  rw [← R.value _ (FCS.starAdm hx hx' β β'), SMS.Sub.scalarIm4]
  exact congrArg _ (congrArg₂ _ (SMS.Sub.smsEqU _).symm (SMS.Sub.smsEqU _).symm)
omit [DecidableEq N] in
/-- 按定义，把实数值化为差 -/
theorem relEqReal9 {x x':PathP N} (hx:Q x) (hx':Q x') (hf:ColumnAxioms Q f) (ϑ:ℝ) :
    (R.T.rel (R.U x) (R.T.scale (-ϑ) (R.U x'))).toReal = f (FCS.twoTest x x' ϑ)-ϑ := by
  have := R.intEqAbs hx hx' 0 ϑ
  rw [neg_zero, CSys.sId (R.mem x hx)] at this
  rw [CSys.rel4 (R.fMemMem hx) (CSys.hSTendstoMem _ (R.fMemMem hx')), this, R.int29 hx' hf]
  rfl
omit [DecidableEq N] in
/-- 用外延性，将RLat.rel化为差 -/
private theorem relEqSub5 {x x':PathP N} (hx:Q x) (hx':Q x') (hf:ColumnAxioms Q f) (r:ℝ) :
    RLat.rel (⟨_, R.fMemMem hx⟩:R.T.L Unit) (ShiftLat.shift r ⟨_, R.fMemMem hx'⟩) = f (FCS.twoTest x x' r)-r := by
  have e:(ShiftLat.shift r ⟨_, R.fMemMem hx'⟩:R.T.L Unit) = ⟨_, CSys.hSTendstoMem (-r) (R.fMemMem hx')⟩ :=
    Subtype.ext ((R.T.scale_eq_shift_neg (-r) ⟨_, R.fMemMem hx'⟩).trans (by rw [neg_neg]; rfl)).symm
  have := RLat.val_sup_add_val_inf (⟨_, R.fMemMem hx⟩:R.T.L Unit) ⟨_, CSys.hSTendstoMem (-r) (R.fMemMem hx')⟩
  rw [← R.relEqReal9 hx hx' hf, CSys.rel4 (R.fMemMem hx) (CSys.hSTendstoMem _ (R.fMemMem hx')), e, RLat.rel]
  exact sub_eq_sub_iff_add_eq_add.2 this.symm
omit [DecidableEq N] in
/-- 化简证RLat.rel可积 -/
private theorem intOnGtRel6 {x x':PathP N} (hx:Q x) (hx':Q x') (hf:ColumnAxioms Q f) {d:ℝ}
    (h: ∀ r, f (FCS.twoTest x x' r)-r ≤ gsPosPart d r):IntegrableOn (fun r =>
      RLat.rel (⟨_, R.fMemMem hx⟩:R.T.L Unit) (ShiftLat.shift r ⟨_, R.fMemMem hx'⟩)) (Set.Ioi 0) := by
  simp only [R.relEqSub5 hx hx' hf]
  refine intOnIoi3 (fun r r' hr => ?_) (fun r => sub_nonneg.2 (hf.diagHxLe hx hx' r)) h
  simp only [← R.relEqReal9 hx hx' hf]
  exact ENNReal.toReal_mono (CSys.relNe6 (R.fMemMem hx) (CSys.hSTendstoMem _ (R.fMemMem hx')))
    (R.T.relBd _ (CSys.subNonnegLe (neg_le_neg hr) (R.mem x' hx')))
include hQ in
/-- 化简证使n.pt.1与R.U x相等 -/
theorem int13 (hf:ColumnAxioms Q f)
    (hp: ∀ I x x' ϑ, Q x → Q x' → PathP.OnChain I x x' →
      f (FCS.twoTest x x' ϑ) ≤ ϑ+gsPosPart (PathP.entropyDist I x x') ϑ) {x:PathP N} (hx:Q x) :
    ∃ n:R.T.X, n.pt.1 = R.U x ∧ R.T.toLatSys.logIdx (R.U x) = 0 := by
  have e:(ShiftLat.base:R.T.L Unit) = ⟨_, R.fMemMem hQ.zero⟩ :=
    Subtype.ext ((SMS.Sub.nId _).trans R.U_zero.symm)
  refine ⟨⟨⟨_, R.fMemMem hx⟩, fun s hs => ?_, ?_, ?_⟩, rfl, ?_⟩
  · have := CSys.subNonnegLe (neg_nonpos.2 hs) (R.mem x hx)
    rwa [CSys.sId (R.mem x hx), R.T.scale_eq_shift_neg (-s) ⟨_, R.fMemMem hx⟩, neg_neg] at this
  · exact e ▸ R.intOnGtRel6 hx hQ.zero hf fun r => (hQ.subLeNorm hp hx r).1
  · exact e ▸ R.intOnGtRel6 hQ.zero hx hf fun r => (hQ.subLeNorm hp hx r).2
  · simpa only [neg_zero, CSys.sId (R.mem x hx)] using R.int29 hx hf 0
include hQ in
/-- 使n.pt.1与R.U x相等 -/
theorem cNe (h:GsAxioms Q J Δ) (hf:BGtAdmSub Q J f) {x:PathP N} (hx:Q x) :
    ∃ n:R.T.X, n.pt.1 = R.U x ∧ R.T.toLatSys.logIdx (R.U x) = 0 :=
  R.int13 hQ hf.bGt (hf.expBd13 h) hx
include hQ in
omit [DecidableEq N] in
/-- 将logIdx值化为f (s.subA φ) -/
private theorem int27 {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s:FCS N ρ κ)
    (hx: ∀ i, Q (s.x i)) (φ:ℝ) :
    R.T.toLatSys.logIdx (R.T.subA φ (SMS.Sub.isUnitGtElim s.v fun i => R.T.scale (-s.β i) (R.U (s.x i)))) = f (s.subA φ) := by
  rw [← R.value _ (FCS.adm6 hQ.zero hx φ), CSys.subA, CSys.univSupEq _ (R.U_zero ▸ R.mem _ hQ.zero),
    ← SMS.Sub.mat133, ← SMS.Sub.matEqInl]
  congr 2
  funext i
  cases i <;> simp [FCS.subA, R.U_zero]
include hQ in
omit [DecidableEq N] in
/-- 分情形证核对logIdx与积相等 -/
theorem int24 {infPlace:Type} (x x':infPlace → PathP N) (hx: ∀ a, Q (x a)) (hx': ∀ a, Q (x' a))
    (z: ∃ a, x a = PathP.zero ∧ x' a = PathP.zero) (c:ℝ)
    (e: ∀ {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v:Matrix ρ κ ℤ) (a:κ → infPlace) (β:κ → ℝ),
      GsReal v → f ⟨v, fun i => x' (a i), fun i => c*β i⟩ = c*f ⟨v, fun i => x (a i), β⟩) (hc:0 < c)
    {ρ κ:Type} [Fintype ρ] [Fintype κ] (v:Matrix ρ κ ℤ) (hvAux:ValFinty v) (a:κ → infPlace) (β:κ → ℝ) :
    R.T.toLatSys.logIdx (SMS.Sub.isUnitGtElim v fun i => R.T.scale (c*β i) (R.U (x' (a i)))) =
      c*R.T.toLatSys.logIdx (SMS.Sub.isUnitGtElim v fun i => R.T.scale (β i) (R.U (x (a i)))) := by
  classical
  obtain ⟨a₀, h₀, h₀'⟩ := z
  have hL := R.T.toLatSys.smsMem hvAux fun i => CSys.hSTendstoMem (β i) (R.fMemMem (hx (a i)))
  have hL' := R.T.toLatSys.smsMem hvAux fun i => CSys.hSTendstoMem (c*β i) (R.fMemMem (hx' (a i)))
  refine tendsto_nhds_unique ((CSys.tendstoGtInt hL').comp (tendsto_id.const_mul_atTop hc))
    (((CSys.tendstoGtInt hL).const_mul c).congr fun φ => ?_)
  have h₁ := R.int27 hQ ⟨v, fun i => x (a i), fun i => -β i⟩ (fun i => hx _) φ
  have h₂ := R.int27 hQ ⟨v, fun i => x' (a i), fun i => -(c*β i)⟩ (fun i => hx' _) (c*φ)
  have h₃ := e (Matrix.fromCols v 1) (Sum.elim a fun _ => a₀) (Sum.elim (fun i => -β i) fun _ => -φ)
    (FCS.adm6 (s := ⟨v, fun i => x (a i), β⟩) hQ.zero (fun i => hx _) φ).2
  simp only [neg_neg] at h₁ h₂
  simp only [Function.comp_apply, id, h₁, h₂, FCS.subA]
  convert h₃.symm using 5 with i i i <;> cases i <;> simp [h₀, h₀']
include hQ in
/-- 化简证使a.app与R.U相等 -/
theorem subEqApp (hf:ColumnAxioms Q f) :
    ∃ a:R.T.Action (renamingGroup N), ∀ (g:renamingGroup N) x, Q x → a.app g (R.U x) = R.U (x.move g.1) := by
  obtain ⟨a, ha⟩ := R.T.subEqApp _ R.gen
    (fun (g:renamingGroup N) (p:{x // Q x} × ℝ) => (⟨p.1.1.move g.1, hQ.move p.1.2 g.2⟩, p.2)) (fun _ => rfl)
    (fun _ _ _ => rfl)
    (fun g _ _ _ _ v α hvAux => by
      simpa only [one_mul] using R.int24 hQ (fun p:{x // Q x} => p.1) (fun p => p.1.move g.1)
        (fun p => p.2) (fun p => hQ.move p.2 g.2) ⟨⟨_, hQ.zero⟩, rfl, PathP.evalIff2 _⟩ 1
        (fun v a β hvAux => by
          simpa only [one_mul] using! hf.move ⟨v, fun i => (a i).1, β⟩ g.1 ⟨fun i => (a i).2, hvAux⟩ g.2)
        one_pos v hvAux (fun i => (α i).1) fun i => (α i).2)
    ⟨(⟨_, hQ.zero⟩, 0), (CSys.sId (R.mem _ hQ.zero)).trans R.U_zero, fun g => by
      simp only [PathP.evalIff2]
      exact (CSys.sId (R.mem _ hQ.zero)).trans R.U_zero⟩
    fun t p => ⟨(p.1, t+p.2), CSys.singleEqMul _ _ (R.mem _ p.1.2),
      fun g => CSys.singleEqMul _ _ (R.mem _ (hQ.move p.1.2 g.2))⟩
  refine ⟨a, fun g x hx => ?_⟩
  simpa only [CSys.sId (R.mem _ hx), CSys.sId (R.mem _ (hQ.move hx g.2))] using ha g (⟨x, hx⟩, 0)
section Scalar
variable {q:ℤ} {t:ℝ}
  (H: ∀ s:FCS N Unit Bool, s.IsAdmissible Q → (s.scaleColumn true q t).IsAdmissible Q → f (s.scaleColumn true q t) = f s)
include H
omit [DecidableEq N] in
/-- 核对scale对logIdx的影响 -/
private theorem int31 {x x':PathP N} (hx:Q x) (hx':Q x') (β β':ℝ) :
    R.T.toLatSys.logIdx (R.T.scale (-β) (R.U x) ⊔ (R.T.scale (-(β'+t)) (R.U x')).smul q) =
      R.T.toLatSys.logIdx (R.T.scale (-β) (R.U x) ⊔ R.T.scale (-β') (R.U x')) := by
  have hs := FCS.starAdm hx hx' β β'
  have hs':((FCS.starE x β x' β').scaleColumn true q t).IsAdmissible Q := ⟨hs.1, fun _ => ⟨false, fun _ => rfl⟩⟩
  rw [R.intEqAbs hx hx', ← H _ hs hs', ← R.value _ hs', SMS.Sub.scalarIm4, SMS.Sub.smulEqMat, ← SMS.Sub.scalarEqMat]
  simp [FCS.scaleColumn, FCS.starE, SMS.Sub.smsEqU]
include hQ
omit [DecidableEq N] in
/-- 双向比较得R.T.LocSm2 q t (R.U x) -/
private theorem memCl {x:PathP N} (hx:Q x):R.T.LocSm2 q t (R.U x) := by
  have hC := R.mem x hx
  have hL := R.fMemMem hx
  have hA := CSys.smulMem q (R.T.scaleC (-t) _ hC)
  have h₁:(R.T.scale (-t) (R.U x)).smul q ≤ R.U x := by
    have e := R.int31 H hx hx 0 0
    rw [neg_zero, zero_add, CSys.sId hC, sup_idem, sup_comm] at e
    exact le_sup_left.trans (CSys.sE17 hL
      (R.T.map_sup_mem _ _ (CSys.hSTendstoMem _ hL) _ hL) le_sup_right e.le).ge
  have h₂:R.U x ≤ (R.T.scale (-t) (R.U x)).smul q := CSys.sBd hC hA fun φ => by
    have e := R.int31 H hQ.zero hx (-φ) 0
    rw [neg_neg, neg_zero, zero_add, CSys.sId hC, R.U_zero, ← SMS.Sub.nId R.T.o, sup_comm,
      sup_comm _ (R.U x)] at e
    exact le_sup_left.trans (CSys.sE17 (CSys.isomMem φ hA) (CSys.isomMem φ hC)
      (sup_le_sup_right h₁ _) e.ge).ge
  refine ⟨hC, ?_⟩
  nth_rw 2 [le_antisymm h₂ h₁]
  rw [CSys.smulE _ _ (R.T.scaleC _ _ hC), ← CSys.singleEqMul _ _ hC, add_neg_cancel, CSys.sId hC]
omit [DecidableEq N] in
/-- 推出S.smul q=R.T.scale t S -/
private theorem smul18 {ι:Type} [Fintype ι] {S:R.T.Sub ι} (hS:S ∈ R.T.C ι):S.smul q = R.T.scale t S :=
  ((R.U_zero ▸ R.memCl hQ H hQ.zero:R.T.LocSm2 q t R.T.o).smulGen R.gen
    (fun p => (R.memCl hQ H p.1.2).rkEqSm p.2) hS).eq
end Scalar
end ClZero
/-- 高斯模型中有R.T.SMSSub ℓ -/
theorem ClZero.sgProd {ℓ:ℕ} (hℓ:ℓ.Prime) (R:ClZero Q (Δ ℓ)) (hQ:PlusIffMoveAdd Q) (h:GsAxioms Q J Δ) :
    R.T.SMSSub ℓ :=
  CSys.padicDvdHq (fun _ hS => R.smul18 hQ (fun s => h.primeDefectAxioms.prime ℓ hℓ s true) hS) hℓ
/-- 改写验证R.T.SMSSub2 -/
theorem ClZero.endDep (R:ClZero Q J) (hQ:PlusIffMoveAdd Q) (h:GsAxioms Q J Δ):R.T.SMSSub2 := by
  intro ι _ _ S hS q hq
  rw [← SMS.Sub.smulEqMat, R.smul18 hQ (fun s => h.unit s true q hq) hS, CSys.sId hS]
/-- 用和式控制差 -/
theorem BGtAdmSub.coordLeZero (_hQ:PlusIffMoveAdd Q) (_h:GsAxioms Q J Δ) (hf:BGtAdmSub Q J f) {ρ κ:Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] (s:FCS N ρ κ) (x':κ → PathP N) (hs:s.IsAdmissible Q) (hx': ∀ i, Q (x' i)) :
    f s-f ⟨s.v, x', s.β⟩ ≤ ∑ i, J (FCS.twoTest (s.x i) (x' i) 0) := by
  have := hf.bGt.starBd (s := ⟨s.v, x', s.β⟩) ⟨hx', hs.2⟩ hs.1 s.β
  refine sub_le_iff_le_add'.2 (this.trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)))
  rw [hf.bGt.starIdL (hx' i) (hs.1 i), hf.bGt.starEqAdd (hs.1 i) (hx' i), sub_self, add_sub_cancel_right]
  exact hf.le _ (FCS.starAdm (hs.1 i) (hx' i) _ _)
end APF
end
end

/- P.M64012 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open CAT0
variable {N:Type} [CoordAlph N] [DecidableEq N] {Q:PathP N → Prop} {f:ColFunct N}
/-- 将L2Pt.shiftedRank化为实数值 -/
theorem CSys.rel66 (T:CSys) (F G:T.X) (r:ℝ) :
    L2Pt.shiftedRank F G r = (T.rel F.pt.1 (T.scale (-r) G.pt.1)).toReal := by
  rw [CSys.rel4 F.pt.2 (CSys.hSTendstoMem _ G.pt.2), L2Pt.shiftedRank, RLat.relEqSub2, T.scale_eq_shift_neg, neg_neg]
  rfl
namespace ClZero
variable (R:ClZero Q f) (hQ:PlusIffMoveAdd Q) (hf:ColumnAxioms Q f) (hp:ValBd Q f) {x x':PathP N} {I:Finset N}
include hf hp
/-- 把实数值化为gsPosPart -/
theorem rel73 (hx:Q x) (hx':Q x') (h:PathP.OnChain I x x') (ϑ:ℝ) :
    (R.T.rel (R.U x) (R.T.scale (-ϑ) (R.U x'))).toReal = gsPosPart (PathP.entropyDist I x x') ϑ := by
  rw [R.relEqReal9 hx hx' hf]
  exact sub_eq_iff_eq_add'.2 (hp I x x' ϑ hx hx' h)
/-- 环化简，将dist化为积 -/
private theorem dist11 (hx:Q x) (hx':Q x') (h:PathP.OnChain I x x') {n n':R.T.X} (e:n.pt.1 = R.U x)
    (e':n'.pt.1 = R.U x') :
    dist n n' = PathP.entropyDist I x x' * √(4 * ∫ r in Set.Ioi (0:ℝ), gsPosPart 1 r) := by
  have comm:PathP.entropyDist I x' x = PathP.entropyDist I x x' := by simp only [PathP.entropyDist, sub_sq_comm]
  have hd:0 ≤ PathP.entropyDist I x x' := Real.sqrt_nonneg _
  simp only [L2Pt.distEqIoi, CSys.rel66, e, e', R.rel73 hf hp hx hx' h, R.rel73 hf hp hx' hx h.symm,
    comm, ← two_mul, integral_const_mul, ioi2 hd]
  rw [← Real.sqrt_sq hd, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd]
  congr 1
  ring
include hQ
/-- 把实数值化为gsPosPart -/
theorem relEqNorm (hx:Q x) (c φ:ℝ) :
    (R.T.rel (R.T.scale c (R.U x)) (R.T.scale φ R.T.o)).toReal = gsPosPart x.norm (c-φ) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have ho := R.mem _ hQ.zero
  rw [← hI.valEqNorm, ← R.rel73 hf hp hx hQ.zero hI.evalIff18,
    ← CSys.relEqReal c (R.mem x hx) (R.T.scaleC _ _ ho), ← CSys.singleEqMul _ _ ho, R.U_zero, neg_sub, add_sub_cancel]
/-- 清分母，把n'化为geodesicPt -/
private theorem plusLeEq (hx:Q x) {ξ finIdx:ℝ} (h₀:0 < finIdx) (le:finIdx ≤ ξ) {n n':R.T.X}
    (e:n.pt.1 = R.U (x.dilate ξ)) (e':n'.pt.1 = R.U (x.dilate finIdx)):n' = geodesicPt L2Pt.o n (finIdx/ξ) := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have hξ := h₀.trans_le le
  have zMod_11:(L2Pt.o:R.T.X).pt.1 = R.U PathP.zero := (SMS.Sub.nId _).trans R.U_zero.symm
  have base: ∀ {η:ℝ} (_:0 < η) {m:R.T.X} (_:m.pt.1 = R.U (x.dilate η)),
      dist L2Pt.o m = η*x.norm * √(4 * ∫ r in Set.Ioi (0:ℝ), gsPosPart 1 r) := fun hη _ em => by
    rw [dist_comm, R.dist11 hf hp (hQ.scale hx hη) hQ.zero (hI.evalIff hη).evalIff18 em zMod_11,
      (hI.evalIff hη).valEqNorm, (hQ.plus hx).evalIffEqNorm hη]
  refine pId ⟨by positivity, (div_le_one hξ).2 le⟩ (le_of_eq ?_) (le_of_eq ?_)
  · rw [base h₀ e', base hξ e]
    field_simp
  · rw [R.dist11 hf hp (hQ.scale hx h₀) (hQ.scale hx hξ) (hI.evalIff_13 h₀ hξ) e' e, hI.valEqNorm2 h₀ hξ,
      base hξ e, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 le)]
    field_simp
/-- 清分母时用缩放控制交 -/
theorem evalIffBd2 (hx:Q x) {ξ finIdx:ℝ} (h₀:0 < finIdx) (le:finIdx ≤ ξ) (β:ℝ) :
    R.T.o ⊓ R.T.scale (ξ*β) (R.U (x.dilate ξ)) ≤ R.T.scale (finIdx*β) (R.U (x.dilate finIdx)) := by
  have hξ := h₀.trans_le le
  have pt := fun {η} (hη:0 < η) => R.int13 hQ hf (fun I x x' ϑ a b c => (hp I x x' ϑ a b c).le) (hQ.scale hx hη)
  obtain ⟨n, e, -⟩ := pt hξ
  obtain ⟨n', e', -⟩ := pt h₀
  have term := (L2Pt.isLUBGtShift L2Pt.o n (τ := finIdx/ξ) ⟨by positivity, (div_le_one hξ).2 le⟩).1 ⟨ξ*β, rfl⟩
  rw [← R.plusLeEq hQ hf hp hx h₀ le e e'] at term
  have mvPPoly4 := (ShiftLat.shift (-(finIdx*β))).monotone term
  rw [OrderIso.map_inf, ← ShiftLat.shift_add, ← ShiftLat.shift_add,
    show -(finIdx*β)+finIdx/ξ*(ξ*β) = 0 by field_simp; ring,
    show -(finIdx*β) + -(1-finIdx/ξ)*(ξ*β) = -(ξ*β) by field_simp; ring, ShiftLat.shiftEqA] at mvPPoly4
  rw [← e, ← e', R.T.scale_eq_shift_neg, R.T.scale_eq_shift_neg, ← SMS.Sub.nId R.T.o]
  exact mvPPoly4
/-- 将R.T.normLeN化为差 -/
theorem norm23 (hx:Q x) (c:ℝ) {φ:ℝ} (hφ:0 ≤ φ) :
    R.T.normLeN (R.T.o ⊓ R.T.scale c (R.U x)) φ = gsPosPart x.norm (c-φ)-gsPosPart x.norm c := by
  have e := CSys.rel49 (R.T.scaleC c _ (R.mem x hx)) hφ
  have e₀ := R.relEqNorm hQ hf hp hx c 0
  rw [CSys.sId (R.U_zero ▸ R.mem _ hQ.zero), sub_zero] at e₀
  rwa [SMS.Sub.nId, R.relEqNorm hQ hf hp hx, e₀] at e
end ClZero
end APF
end
end

/- P.M60130 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
variable {N:Type} [CoordAlph N] [DecidableEq N] {Q:PathP N → Prop} {J f:ColFunct N} {Δ:ℕ → ColFunct N}
namespace ClZero
variable (R:ClZero Q f)
variable (hQ:PlusIffMoveAdd Q) (hf:ColumnAxioms Q f) (hp:ValBd Q f) {x:PathP N}
include hQ in
omit [DecidableEq N] in
/-- 推出R.T.o∈R.T.C Unit -/
private theorem smsSubMem:R.T.o ∈ R.T.C Unit := R.U_zero ▸ R.mem _ hQ.zero
include hQ in
omit [DecidableEq N] in
/-- 推出R.sub76 x β t∈R.T.C Unit -/
private theorem infMemMemMem (hx:Q x) (β t:ℝ):R.sub76 x β t ∈ R.T.C Unit :=
  (R.T.C Unit).inf_mem (R.smsSubMem hQ) (R.T.scaleC _ _ (R.mem _ (hQ.scale hx (Real.exp_pos t))))
include hQ hf hp
/-- R.sub76 x β反单调 -/
theorem antitone6 (hx:Q x) (β:ℝ):Antitone (R.sub76 x β) := fun t _ h =>
  le_inf inf_le_left (R.evalIffBd2 hQ hf hp hx (Real.exp_pos t) (Real.exp_le_exp.2 h) β)
/-- 验证高斯模型的R.T.Sub4 -/
private theorem subCondRange (hx:Q x) (β:ℝ):R.T.Sub4 (Set.range (R.sub76 x β)) (R.mvPEqLam x β) :=
  (CSys.rangeGtRel (R.infMemMemMem hQ hx β) (R.antitone6 hQ hf hp hx β)).1
/-- 推出R.mvPEqLam x β∈R.T.C Unit -/
private theorem atTopClMem (hx:Q x) (β:ℝ):R.mvPEqLam x β ∈ R.T.C Unit := (R.subCondRange hQ hf hp hx β).1
/-- 用R.sub76控制R.mvPEqLam -/
private theorem atTopClLe (hx:Q x) (β t:ℝ):R.mvPEqLam x β ≤ R.sub76 x β t := (R.subCondRange hQ hf hp hx β).2.1 _ ⟨t, rfl⟩
/-- 验证高斯模型的R.T.toMSys.SuccH -/
private theorem atTopGt5 (hx:Q x) (β φ:ℝ) :
    R.T.toMSys.SuccH atTop (R.sub76 x β) fun _ => R.T.subA φ (R.mvPEqLam x β) :=
  (CSys.rangeGtRel (R.infMemMemMem hQ hx β) (R.antitone6 hQ hf hp hx β)).2 φ
/-- 将R.T.normLeN化为积 -/
private theorem norm52 (hx:Q x) (β:ℝ) {φ:ℝ} (hφ:0 ≤ φ) :
    R.T.normLeN (R.mvPEqLam x β) φ = φ*gsReal x.norm β := by
  refine tendsto_nhds_unique
    (CSys.tendstoGt23 (R.atTopClMem hQ hf hp hx β) (R.atTopClLe hQ hf hp hx β) (R.atTopGt5 hQ hf hp hx β φ))
    (((tendstoGtTop50 x.norm β hφ).comp Real.tendsto_exp_atTop).congr fun t => ?_)
  rw [sub76, R.norm23 hQ hf hp (hQ.scale hx (Real.exp_pos t)) _ hφ, (hQ.plus hx).evalIffEqNorm (Real.exp_pos t),
    Function.comp_apply]
/-- 构造R.T.IsPure所需见证 -/
theorem norm6 (hx:Q x) (β:ℝ) :
    R.T.IsPure (R.mvPEqLam x β) ∧ R.T.locRank (R.mvPEqLam x β) = gsReal x.norm β := by
  have rk:R.T.locRank (R.mvPEqLam x β) = gsReal x.norm β := (R.norm52 hQ hf hp hx β zero_le_one).trans (one_mul _)
  have ho:R.mvPEqLam x β ≤ R.T.o.pow Unit := (R.atTopClLe hQ hf hp hx β 0).trans (inf_le_left.trans (SMS.Sub.nId _).ge)
  exact ⟨(CSys.mul63 (R.atTopClMem hQ hf hp hx β) ho).2 fun φ hφ => rk ▸ R.norm52 hQ hf hp hx β hφ, rk⟩
/-- 按定义证R.mvPEqLam x反单调 -/
theorem antitone4 (hx:Q x):Antitone (R.mvPEqLam x) := fun β β' h => by
  refine (R.subCondRange hQ hf hp hx β).2.2 _ (R.atTopClMem hQ hf hp hx β') ?_
  rintro _ ⟨t, rfl⟩
  exact (R.atTopClLe hQ hf hp hx β' t).trans (inf_le_inf_left _ (CSys.subNonnegLe
    (mul_le_mul_of_nonneg_left h (Real.exp_pos t).le) (R.mem _ (hQ.scale hx (Real.exp_pos t)))))
omit [DecidableEq N] hQ hf hp in
/-- 逐点核对R.mvPEqLam的等式 -/
theorem evalIffId7 (_hx:Q x) {ξ:ℝ} (hξ:0 < ξ) (β:ℝ):R.mvPEqLam (x.dilate ξ) (ξ*β) = R.mvPEqLam x β := by
  have e:R.sub76 (x.dilate ξ) (ξ*β) = R.sub76 x β ∘ fun t => t+Real.log ξ := by
    funext t
    simp only [sub76, Function.comp_apply, Real.exp_add, Real.exp_log hξ, PathP.evalIffE, mul_assoc]
  rw [mvPEqLam, mvPEqLam, e, (add_right_surjective _).range_comp]
/-- 按定义求R.mvPEqLam的值 -/
theorem evalIffEqBot2 (β:ℝ):R.mvPEqLam PathP.zero β = if β ≤ 0 then R.T.o else ⊥ := by
  obtain ⟨pure, rk⟩ := R.norm6 hQ hf hp hQ.zero β
  rw [(hQ.plus hQ.zero).normIff4.2 rfl, intgConstLe] at rk
  split_ifs with h
  · rw [ite_eq_left h] at rk
    refine (pure.sId3 CSys.card5.1 pure.2.1 ?_).trans (SMS.Sub.nId _)
    rw [CSys.card5.2, rk, Fintype.card_unit, Nat.cast_one]
  · rw [ite_eq_right h] at rk
    exact (CSys.subEqZero3.1.sId3 pure bot_le (rk.trans CSys.subEqZero3.2.symm).le).symm
/-- 用sE17推出R.T.SubSub -/
theorem rangeGt4 (hx:Q x):R.T.SubSub (Set.range fun β => R.T.scale (-β) (R.mvPEqLam x β)) (R.U x) := by
  have hC := R.mem x hx
  have rk := fun β => (R.norm6 hQ hf hp hx β).2
  obtain ⟨n, hn, sup, intE⟩ := CSys.rangeEqCard (fun β => (R.norm6 hQ hf hp hx β).1)
    (R.antitone4 hQ hf hp hx) (by simpa only [rk, Fintype.card_unit, Nat.cast_one] using intgGtSub2 _)
  simp only [rk, Fintype.card_unit, Nat.cast_one, intgEqZero3] at intE
  obtain ⟨-, -, hScale_7⟩ := R.int13 hQ hf (fun I x x' ϑ a b c => (hp I x x' ϑ a b c).le) hx
  have le:n ≤ R.U x := sup.2.2 _ hC <| by
    rintro _ ⟨β, rfl⟩
    have h:R.mvPEqLam x β ≤ R.T.scale β (R.U x) := by
      simpa only [Real.exp_zero, one_mul, PathP.evalIffEqX] using (R.atTopClLe hQ hf hp hx β 0).trans inf_le_right
    have := (CSys.monotoneA (-β) (R.atTopClMem hQ hf hp hx β) (R.T.scaleC _ _ hC)).2 h
    rwa [← CSys.singleEqMul _ _ hC, neg_add_cancel, CSys.sId hC] at this
  exact CSys.sE17 hn (R.fMemMem hx) le (hScale_7.trans intE.symm).le ▸ sup
/-- 逐点，把a.app化为R.mvPEqLam -/
theorem appEqMove (a:R.T.Action (renamingGroup N)) (ha: ∀ (g:renamingGroup N) x, Q x → a.app g (R.U x) = R.U (x.move g.1))
    (g:renamingGroup N) (hx:Q x) (β:ℝ):a.app g (R.mvPEqLam x β) = R.mvPEqLam (x.move g.1) β := by
  have e: ∀ t, a.app g (R.sub76 x β t) = R.sub76 (x.move g.1) β t := fun t => by
    have hs := hQ.scale hx (Real.exp_pos t)
    have ho := a.o g Unit
    rw [SMS.Sub.nId] at ho
    rw [sub76, a.degLeN g (R.smsSubMem hQ) (R.T.scaleC _ _ (R.mem _ hs)), ho, a.scale g _ _ (R.mem _ hs), ha g _ hs,
      PathP.evalIffEqMove, sub76]
  have := a.appA3 g (Set.forall_mem_range.2 (R.infMemMemMem hQ hx β)) (R.subCondRange hQ hf hp hx β)
  rw [← Set.range_comp, show a.app g ∘ R.sub76 x β = _ from funext e] at this
  exact this.isomorphicA (R.subCondRange hQ hf hp (hQ.move hx g.2) β)
/-- 核验高斯模型中的Tendsto -/
private theorem tendstoGtSubmSys {ρ κ:Type} [Fintype ρ] [Fintype κ] (v:Matrix ρ κ ℤ) {y:κ → PathP N}
    (hy: ∀ i, Q (y i)) (b:κ → ℝ) (φ:ℝ) :
    Tendsto (fun t => R.T.normLeN (SMS.Sub.isUnitGtElim v fun i => R.sub76 (y i) (b i) t) φ) atTop
      (𝓝 (R.T.normLeN (SMS.Sub.isUnitGtElim v fun i => R.mvPEqLam (y i) (b i)) φ)) :=
  CSys.tendstoGt23 (CSys.smsMem2 v fun i => R.atTopClMem hQ hf hp (hy i) _)
    (fun t => Finset.sup_mono_fun fun i _ => SMS.Sub.scalarInc _ (R.atTopClLe hQ hf hp (hy i) _ t))
    (CSys.smsGt2 v fun i => R.atTopGt5 hQ hf hp (hy i) _ φ)
/-- 将R.T.normLeN化为积 -/
theorem sms9 {infPlace:Type} (x x':infPlace → PathP N) (hx: ∀ a, Q (x a)) (hx': ∀ a, Q (x' a))
    (z: ∃ a, x a = PathP.zero ∧ x' a = PathP.zero) (c:ℝ) (hc:0 < c)
    (e: ∀ {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v:Matrix ρ κ ℤ) (a:κ → infPlace) (ξ β:κ → ℝ),
      (∀ i, 0 < ξ i) → GsReal v → f ⟨v, fun i => (x' (a i)).dilate (ξ i), fun i => c*β i⟩ =
        c*f ⟨v, fun i => (x (a i)).dilate (ξ i), β⟩)
    {ρ κ:Type} [Fintype ρ] [Fintype κ] (v:Matrix ρ κ ℤ) (a:κ → infPlace) (b:κ → ℝ) {φ:ℝ} (_hφ:0 ≤ φ) :
    R.T.normLeN (SMS.Sub.isUnitGtElim v fun i => R.mvPEqLam (x' (a i)) (c*b i)) (c*φ) =
      c*R.T.normLeN (SMS.Sub.isUnitGtElim v fun i => R.mvPEqLam (x (a i)) (b i)) φ := by
  obtain ⟨a₀, h₀, h₀'⟩ := z
  refine tendsto_nhds_unique (R.tendstoGtSubmSys hQ hf hp v (fun i => hx' (a i)) _ _)
    (((R.tendstoGtSubmSys hQ hf hp v (fun i => hx (a i)) _ _).const_mul c).congr fun t => ?_)
  let y (x:infPlace → PathP N) (p:infPlace × Set.Ioi (0:ℝ)):PathP N := (x p.1).dilate p.2
  let U (p:(infPlace × Set.Ioi (0:ℝ)) × ℝ) := R.T.scale p.2 (R.U (y x p.1))
  let U' (p:(infPlace × Set.Ioi (0:ℝ)) × ℝ) := R.T.scale (c*p.2) (R.U (y x' p.1))
  have hy: ∀ p, Q (y x p) := fun p => hQ.scale (hx _) p.2.2
  have hy': ∀ p, Q (y x' p) := fun p => hQ.scale (hx' _) p.2.2
  let p₀:infPlace × Set.Ioi (0:ℝ) := (a₀, ⟨1, Set.mem_Ioi.2 one_pos⟩)
  have z:y x p₀ = PathP.zero ∧ y x' p₀ = PathP.zero := by simp only [y, p₀, PathP.evalIffEqX, h₀, h₀', and_self]
  have ho := R.smsSubMem hQ
  obtain ⟨B, hB⟩ := GenCases.eval21.{0} (R := ℤ) (p₀, φ) ρ
  obtain ⟨E, hE⟩ := GenCases.subEqSubmSys4.{0} v (fun i => (GenCases.gen (p₀, 0)).elimRows 1
    (.gen ((a i, ⟨Real.exp t, Real.exp_pos t⟩), Real.exp t*b i))) B
  have key := (GenCases.int7 R.T.toLatSys R.T.toLatSys U U' (fun p => CSys.hSTendstoMem _ (R.fMemMem (hy _)))
    (fun p => CSys.hSTendstoMem _ (R.fMemMem (hy' _))) ⟨c, hc.le⟩
    (fun v α hvAux => R.int24 hQ (y x) (y x') hy hy' ⟨p₀, z⟩ c
      (fun v a β hvAux => e v (fun i => (a i).1) (fun i => (a i).2) β (fun i => (a i).2.2) hvAux) hc v hvAux
      (fun i => (α i).1) fun i => (α i).2) E B).2
  simp only [hE, hB, GenCases.eval, MSys.relE, U, U', z.1, z.2, R.U_zero, mul_zero, CSys.sId ho,
    SMS.Sub.comapIffVal4, ← CSys.univSupEq _ ho, mul_left_comm c] at key
  simp only [CSys.normLeN, sub76]
  rw [key, ENNReal.toReal_mul]
  rfl
end ClZero
end APF
end
end

/- P.M54427 -/
section
open MeasureTheory Filter Topology
open scoped BigOperators
noncomputable section
namespace APF
open ToLeLeLeInf CSys
/-- 分类证函数可积 -/
theorem ToLeLeLeInf.intgGtMax (d β:ℝ) :
    Integrable fun b => gsReal d (b-β)-if b < 0 then (1:ℝ) else 0 := by
  have box:Integrable ((Set.Icc (-|β|) |β|).indicator fun _ => (1:ℝ)) :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  have steps:Integrable fun b => (if b-β < 0 then (1:ℝ) else 0)-if b < 0 then (1:ℝ) else 0 := by
    refine box.mono' (Measurable.sub
      (Antitone.measurable fun _ _ h => antitoneGt3 zero_le_one (sub_le_sub_right h β))
      (antitoneGt3 zero_le_one).measurable).aestronglyMeasurable (.of_forall fun b => ?_)
    have h₁ := le_abs_self β
    have h₂ := neg_abs_le β
    by_cases hb:b ∈ Set.Icc (-|β|) |β|
    · rw [Set.indicator_of_mem hb]
      split_ifs <;> simp
    · rw [Set.indicator_of_notMem hb]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hb
      split_ifs <;> simp <;> rcases hb with hb | hb <;> linarith
  simpa only [Pi.add_def, sub_add_sub_cancel] using ((intgGtSub2 d).comp_sub_right β).add steps
variable {N:Type} [CoordAlph N] [DecidableEq N] {Q:PathP N → Prop} {f:ColFunct N}
namespace ClZero
variable (R:ClZero Q f) (hQ:PlusIffMoveAdd Q) (hf:ColumnAxioms Q f) (hp:ValBd Q f)
  {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s:FCS N ρ κ} (hs:s.IsAdmissible Q)
include hQ hf hp hs
/-- 推出R.sub19 s b∈R.T.C ρ -/
theorem normMem (b:ℝ):R.sub19 s b ∈ R.T.C ρ := smsMem2 _ fun i => (R.norm6 hQ hf hp (hs.1 i) _).1.1
/-- 推出R.sub19 s b≤R.T.o.pow ρ -/
theorem normLe (b:ℝ):R.sub19 s b ≤ R.T.o.pow ρ := smsSubLe4 fun i => (R.norm6 hQ hf hp (hs.1 i) _).1
/-- 高斯模型中R.sub19 s反单调 -/
theorem antitone9:Antitone (R.sub19 s) := fun _ _ h =>
  AntitoneIoi.iSupMonoLe _ fun i => R.antitone4 hQ hf hp (hs.1 i) (sub_le_sub_right h _)
omit hQ hf hp in
omit [DecidableEq N] in
/-- 逐点核对R.sub19的等式 -/
theorem evalIffE12 {ξ:ℝ} (hξ:0 < ξ) (b:ℝ):R.sub19 (s.evalIff ξ) b = R.sub19 s (b/ξ) := by
  refine congrArg (SMS.Sub.isUnitGtElim s.v) (funext fun i => ?_)
  rw [← R.evalIffId7 (hs.1 i) hξ, mul_sub, mul_div_cancel₀ _ hξ.ne']
  rfl
/-- 分类证函数可积 -/
theorem intgGtCard2 {g:ℝ → ℝ} (anti:Antitone g) {φ:ℝ} (hφ:0 < φ)
    (low: ∀ b, R.T.normLeN (R.sub19 s b) φ/φ ≤ g b) (high: ∀ b, g b ≤ R.T.locRank (R.T.inrBd (R.sub19 s b))) :
    Integrable fun b => g b-if b < 0 then (Fintype.card ρ:ℝ) else 0 := by
  choose c hc using hs.2
  have pure := fun i b => (R.norm6 hQ hf hp (hs.1 i) b).1
  have rk := fun i b => (R.norm6 hQ hf hp (hs.1 i) b).2
  refine integrable_of_le_of_le
    (anti.measurable.sub (antitoneGt3 (Nat.cast_nonneg _)).measurable).aestronglyMeasurable
    (.of_forall fun b => ?_) (.of_forall fun b => ?_)
    (integrable_finsetSum Finset.univ fun j _ => intgGtMax (s.x (c j)).norm (s.β (c j)))
    (integrable_finsetSum Finset.univ fun i _ => (intgGtMax (s.x i).norm (s.β i)).abs)
  · have h := (sumBd65 (fun i => pure i (b-s.β i)) hc hφ).trans (low b)
    simp only [rk] at h
    simp only [Finset.sum_sub_distrib]
    refine sub_le_sub h (le_of_eq ?_)
    split_ifs <;> simp
  · by_cases hb:b < 0
    · simp only [hb, ite_true]
      exact (sub_nonpos.2 ((high b).trans (cardBd22 (inrBdBd (R.normMem hQ hf hp hs b)
        (R.normLe hQ hf hp hs b)).1.2.1))).trans (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    · simp only [hb, ite_false, sub_zero]
      exact (high b).trans ((inrLeSum2 fun i => pure i (b-s.β i)).trans
        (Finset.sum_le_sum fun i _ => (rk i _).le.trans (le_abs_self _)))
/-- 高斯模型中函数反单调 -/
theorem antitoneGtInrBd:Antitone fun b => R.T.inrBd (R.sub19 s b) := fun x y h =>
  inrBdInc (R.normMem hQ hf hp hs y) (R.normMem hQ hf hp hs x) (R.normLe hQ hf hp hs x)
    (R.antitone9 hQ hf hp hs h)
/-- 高斯模型中函数可积 -/
theorem intgGtInrBd :
    Integrable fun b => R.T.locRank (R.T.inrBd (R.sub19 s b))-if b < 0 then (Fintype.card ρ:ℝ) else 0 :=
  R.intgGtCard2 hQ hf hp hs
    (fun x _ h => SAIsRing.eNNRealToRealMonoLe (inrBdBd (R.normMem hQ hf hp hs x) (R.normLe hQ hf hp hs x)).1.2.1
      (R.antitoneGtInrBd hQ hf hp hs h) zero_le_one) one_pos
    (fun b => inrBdBd5 (R.normMem hQ hf hp hs b) (R.normLe hQ hf hp hs b) one_pos) fun _ => le_rfl
/-- 高斯模型中函数可积 -/
theorem intgGtCard {φ:ℝ} (hφ:0 < φ) :
    Integrable fun b => R.T.normLeN (R.sub19 s b) φ/φ-if b < 0 then (Fintype.card ρ:ℝ) else 0 :=
  R.intgGtCard2 hQ hf hp hs
    (fun x _ h => div_le_div_of_nonneg_right
      (SAIsRing.eNNRealToRealMonoLe (R.normLe hQ hf hp hs x) (R.antitone9 hQ hf hp hs h) hφ.le) hφ.le) hφ
    (fun _ => le_rfl) fun b => inrBdBd5 (R.normMem hQ hf hp hs b) (R.normLe hQ hf hp hs b) hφ
omit hQ hf hp in
omit [DecidableEq N] in
/-- isUnitGtElim属于R.T.L ρ -/
private theorem smsMem6:SMS.Sub.isUnitGtElim s.v (fun i => R.T.scale (-s.β i) (R.U (s.x i))) ∈ R.T.L ρ :=
  R.T.toLatSys.smsMem (matApply3 hs.2) fun i => hSTendstoMem _ (R.fMemMem (hs.1 i))
/-- 用f s控制基数 -/
theorem cardBd77 {φ:ℝ} (hφ:0 < φ) :
    (∫ b, (R.T.normLeN (R.sub19 s b) φ/φ-if b < 0 then (Fintype.card ρ:ℝ) else 0))-Fintype.card ρ*φ ≤ f s := by
  rw [← R.value s hs]
  refine cardBd73 (R.smsMem6 hs) (R.normMem hQ hf hp hs) (R.normLe hQ hf hp hs)
    (R.antitone9 hQ hf hp hs) (fun b => ?_) hφ (R.intgGtCard hQ hf hp hs hφ)
  have mem := fun i b => (R.norm6 hQ hf hp (hs.1 i) b).1.1
  rw [sub19, sms24 _ _ fun i => mem i _]
  refine AntitoneIoi.iSupMonoLe _ fun i => ?_
  rw [show -b = -s.β i + -(b-s.β i) by ring, CSys.singleEqMul _ _ (mem i _)]
  exact (monotoneA _ (R.T.scaleC _ _ (mem i _)) (R.mem _ (hs.1 i))).2 ((R.rangeGt4 hQ hf hp (hs.1 i)).2.1 _ ⟨_, rfl⟩)
/-- 用基数控制f s -/
theorem inrBdBd4 :
    f s ≤ ∫ b, (R.T.locRank (R.T.inrBd (R.sub19 s b))-if b < 0 then (Fintype.card ρ:ℝ) else 0) := by
  have sat := fun b => inrBdBd (R.normMem hQ hf hp hs b) (R.normLe hQ hf hp hs b)
  have mem := fun i b => (R.norm6 hQ hf hp (hs.1 i) b).1.1
  obtain ⟨n, hn, sup, intE⟩ := rangeEqCard (fun b => (sat b).1) (R.antitoneGtInrBd hQ hf hp hs)
    (R.intgGtInrBd hQ hf hp hs)
  rw [← R.value s hs, ← intE]
  refine SAIsRing.intIdBd hn (R.smsMem6 hs) (Finset.sup_le fun i _ => ?_)
  have hU := R.mem _ (hs.1 i)
  have hn' := R.T.scaleC (s.β i) n sup.1
  have le:(R.U (s.x i)).colImage (fun j => s.v j i) ≤ R.T.scale (s.β i) n := by
    refine scalarLeS (mem i) (R.rangeGt4 hQ hf hp (hs.1 i)) _ hn' fun b => ?_
    have col:(R.mvPEqLam (s.x i) b).colImage (fun j => s.v j i) ≤ R.T.inrBd (R.sub19 s (b+s.β i)) := by
      refine le_trans ?_ (sat _).2.1
      simpa only [add_sub_cancel_right, sub19] using
        AntitoneIoi.scalarBd2 s.v (fun i' => R.mvPEqLam (s.x i') (b+s.β i-s.β i')) i
    refine ((monotoneA _ (R.T.map_mem_C _ _ (mem i b)) (sat _).1.1).2 col).trans ?_
    rw [show -b = s.β i + -(b+s.β i) by ring, CSys.singleEqMul _ _ (sat _).1.1]
    exact (monotoneA _ (R.T.scaleC _ _ (sat _).1.1) sup.1).2 (sup.2.1 _ ⟨_, rfl⟩)
  have mvPPoly4 := (monotoneA (-s.β i) (R.T.map_mem_C _ _ hU) hn').2 le
  rw [← CSys.singleEqMul _ _ sup.1, neg_add_cancel, sId sup.1] at mvPPoly4
  exact (scalarIm2 _ _ hU).ge.trans mvPPoly4
end ClZero
end APF
end
end

/- P.M59794 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
variable {N:Type} [CoordAlph N] [DecidableEq N] {Q:PathP N → Prop} {J f:ColFunct N} {Δ:ℕ → ColFunct N}
namespace ClZero
variable (R:ClZero Q f)
variable (hQ:PlusIffMoveAdd Q) (hf:ColumnAxioms Q f) (hp:ValBd Q f) {x:PathP N}
include hQ hf hp
/-- 化简证差可积 -/
theorem intgPos {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s:FCS N ρ κ) (hs:s.IsAdmissible Q) :
    Integrable (fun b => R.T.locRank (R.T.inrBd (R.sub19 s b))-if b < 0 then (Fintype.card ρ:ℝ) else 0) ∧
    ∀ φ ξ:ℝ, 0 < φ → 0 < ξ →
      Integrable (fun b => R.T.normLeN (R.sub19 s b) φ/φ-if b < 0 then (Fintype.card ρ:ℝ) else 0) ∧
      ξ*(∫ b, (R.T.normLeN (R.sub19 s b) φ/φ-if b < 0 then (Fintype.card ρ:ℝ) else 0)) -
        Fintype.card ρ*φ ≤ f (s.evalIff ξ) ∧
      f (s.evalIff ξ) ≤ ξ * ∫ b, (R.T.locRank (R.T.inrBd (R.sub19 s b))-if b < 0 then (Fintype.card ρ:ℝ) else 0) := by
  refine ⟨R.intgGtInrBd hQ hf hp hs, fun φ ξ hφ hξ => ⟨R.intgGtCard hQ hf hp hs hφ, ?_⟩⟩
  have hs':(s.evalIff ξ).IsAdmissible Q := ⟨fun i => hQ.scale (hs.1 i) hξ, hs.2⟩
  have rescale: ∀ g:R.T.Sub ρ → ℝ,
      ∫ b, (g (R.sub19 (s.evalIff ξ) b)-if b < 0 then (Fintype.card ρ:ℝ) else 0) =
        ξ * ∫ b, (g (R.sub19 s b)-if b < 0 then (Fintype.card ρ:ℝ) else 0) := fun g => by
    have e := Measure.integral_comp_div (fun b => g (R.sub19 s b)-if b < 0 then (Fintype.card ρ:ℝ) else 0) ξ
    simpa only [R.evalIffE12 hs hξ, div_lt_iff₀ hξ, zero_mul, abs_of_pos hξ, smul_eq_mul] using e
  exact ⟨rescale (fun S => R.T.normLeN S φ/φ) ▸ R.cardBd77 hQ hf hp hs' hφ,
    rescale (fun S => R.T.locRank (R.T.inrBd S)) ▸ R.inrBdBd4 hQ hf hp hs'⟩
end ClZero
namespace ClZero
variable (R:ClZero Q J) (hQ:PlusIffMoveAdd Q) (h:GsAxioms Q J Δ) {ρ κ:Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ] {s:FCS N ρ κ} {x:PathP N}
include hQ h
/-- 分情形得R.T.IsPure (R.sub19 s b) -/
private theorem bGtPair (hs:s.IsAdmissible Q) (b:ℝ):R.T.IsPure (R.sub19 s b) := by
  have ho := R.normLe hQ h.colFun h.pair hs b
  refine (CSys.mul63 (R.normMem hQ h.colFun h.pair hs b) ho).2 fun c hc => ?_
  rcases hc.eq_or_lt with rfl | hc
  · rw [CSys.normLeN, CSys.sId CSys.hSSIdMem, R.T.rel_eq_zero_of_le ho, ENNReal.toReal_zero, zero_mul]
  have e := R.sms9 hQ h.colFun h.pair (fun p:{x // Q x} => p.1) (fun p => p.1.dilate c) (fun p => p.2)
    (fun p => hQ.scale p.2 hc) ⟨⟨_, hQ.zero⟩, rfl, PathP.evalIffE6 hc⟩ c hc
    (fun v a ξ β hξ hvAux => by
      rw [← h.scale ⟨v, fun i => (a i).1.dilate (ξ i), β⟩ c hc ⟨fun i => hQ.scale (a i).2 (hξ i), hvAux⟩]
      simp only [FCS.evalIff, PathP.evalIffE, mul_comm c (ξ _)])
    s.v (fun i => ⟨s.x i, hs.1 i⟩) (fun i => b-s.β i) zero_le_one
  simp only [R.evalIffId7 (hs.1 _) hc, mul_one] at e
  exact e
/-- 双向比较，将J s展开为积分 -/
private theorem card99 (hs:s.IsAdmissible Q) :
    J s = ∫ b, (R.T.locRank (R.sub19 s b)-if b < 0 then (Fintype.card ρ:ℝ) else 0) := by
  have normLeEval := fun ξ hξ => ((R.intgPos hQ h.colFun h.pair s hs).2 1 ξ one_pos hξ).2
  simp only [ToLeLeLeInf.inrEqS2 (R.bGtPair hQ h hs _), div_one] at normLeEval
  refine le_antisymm ?_ (AntitoneIoi.aLeB6 fun ξ hξ => (normLeEval ξ hξ).1.trans (h.scale s ξ hξ hs).le)
  simpa only [h.scale s 1 one_pos hs, one_mul] using (normLeEval 1 one_pos).2
variable (r:R.T.DepDegDep ℚ)
/-- 构造IsL2Fil所需见证 -/
private theorem subMs (hx:Q x):IsL2Fil (L := r.M.Sub Unit) fun b => r.ρ (R.mvPEqLam x b) := by
  have measGt:Measurable fun z:ℝ => x.norm*z := by fun_prop
  refine MsCompl.antitoneAnti (fun _ _ le => r.ρ.mono (R.antitone4 hQ h.colFun h.pair hx le))
    ((ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm*z) ?_ (fun b => ?_) ?_
  · exact (memLp_map_measure_iff (by fun_prop) measGt.aemeasurable).2
      ((ProbabilityTheory.memLp_id_gaussianReal 2).const_mul _)
  · obtain ⟨pure, rk⟩ := R.norm6 hQ h.colFun h.pair hx b
    rw [FMS.subCardEq, r.hMem_5 _ pure.1 pure.2.1, rk, map_measureReal_apply measGt measurableSet_Ici]
    rfl
  · rw [FMS.matEqRange, r.mass, map_measureReal_apply measGt .univ, Set.preimage_univ, probReal_univ]
end ClZero
/-- 选取M满足RepresentsFn -/
theorem ClZero.idealBd2 (R:ClZero Q J) (hQ:PlusIffMoveAdd Q) (h:GsAxioms Q J Δ) :
    ∃ (M:FMS.{0} ℚ) (F:PathP N → M.F), RepresentsFn Q J M F := by
  classical
  obtain ⟨r⟩ := R.T.clPr (R.endDep hQ h)
  let F:PathP N → r.M.F := fun x => if hx:Q x then L2F.ofIsFil _ (R.subMs hQ h r hx) else 0
  have step: ∀ {x}, Q x → ∀ b, (F x).step b = r.ρ (R.mvPEqLam x b) := fun hx b => by simp only [F, dite_eq_left hx]
  refine ⟨r.M, F, r.mass, L2F.ext (funext fun b => ?_), fun s hs => ?_⟩
  · rw [step hQ.zero, R.evalIffEqBot2 hQ h.colFun h.pair, L2F.stepEqBot]
    split_ifs
    · rw [← SMS.Sub.nId R.T.o, r.top14]
    · exact CRL.aEqBot ((r.hMem_5 _ CSys.subEqZero3.1.1 bot_le).trans CSys.subEqZero3.2).le
  · have pure := fun i b => (R.norm6 hQ h.colFun h.pair (hs.1 i) b).1
    rw [diteEqLeftFintypeGt, jd, R.card99 hQ h hs]
    refine integral_congr_ae (.of_forall fun b => ?_)
    simp only [stepCard, sms5, step (hs.1 _)]
    rw [← r.sms13 _ fun i => ⟨(pure i _).1, (pure i _).2.1⟩,
      ← r.hMem_5 _ (R.normMem hQ h.colFun h.pair hs b) (R.normLe hQ h.colFun h.pair hs b)]
    rfl
/-- 选取M满足RepresentsFn -/
theorem GsAxioms.idealBd2 (hQ:PlusIffMoveAdd Q) (h:GsAxioms Q J Δ) :
    ∃ (M:FMS.{0} ℚ) (F:PathP N → M.F), RepresentsFn Q J M F ∧
      ∀ (ι:Type) [Fintype ι], M.genCl (sub65 Q F) ι = Set.univ :=
  let ⟨R⟩ := uZero hQ h h.comapMap
  let ⟨_, _, r⟩ := R.idealBd2 hQ h
  r.appE2 hQ
end APF
end
end

/- P.M64361 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
/-- 组合J与Δ等结构 -/
structure RepresentedModel where
  J:ColFunct MAI
  Δ:ℕ → ColFunct MAI
  M:FMS.{0} ℚ
  F:PathP MAI → M.F
  model:GsAxioms PathP.FSF J Δ
  rep:RepresentsFn PathP.FSF J M F
  gen: ∀ (ι:Type) [Fintype ι], M.genCl (sub65 PathP.FSF F) ι = Set.univ
  prod:IndepMultiply PathP.FSF F
  add: ∀ I I' (x x':PathP MAI), x.IsFilOn I → x'.IsFilOn I' → Disjoint I I' → F (x.add x') = (APF.RMA.box (F x) (F x'))
  lift: ∀ (ϱ:ℝ≥0) I (x:PathP MAI), x.IsFilOn I → F (x.lift ϱ I) = (APF.RMA.box (ϱ • F (PathP.F (coordPart I))) (F x))
  dist_lift: ∀ (ϱ:ℝ≥0) I (x x':PathP MAI), x.IsFilOn I → x'.IsFilOn I →
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x')
/-- 定义AdmSr -/
def GsModel.AdmSr (m:GsModel MAI) (J:ColFunct MAI):Prop :=
  ∀ {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s:FCS MAI ρ κ) (I:Finset MAI),
    s.IsAdmissible PathP.FSF → s.IsSuppOn I →
      Tendsto (fun ϱ:ℝ => integratedColRank m.F (s.mapLabels (PathP.lift ϱ I))) atTop (𝓝 (J s))
end APF
end
end

/- P.M38429 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.LeCongr
open PathP
variable {N:Type} [CoordAlph N] [DecidableEq N] {ρ κ ρ' κ':Type} {I I':Finset N}
/-- 由s.mapLabels构造up -/
abbrev up (ϱ:ℝ) (I:Finset N) (s:FCS N ρ κ):FCS N ρ κ := s.mapLabels (lift ϱ I)
omit [DecidableEq N] in
/-- 逐点，把up化为blockTriangular -/
theorem injEqTrueEq (ϱ:ℝ) (s:FCS N ρ κ) (u:Matrix ρ κ' ℤ) (s':FCS N ρ' κ') :
    up ϱ I (s.blockTriangular u s') = (up ϱ I s).blockTriangular u (up ϱ I s') := by
  simp only [FCS.blockTriangular, FCS.mapLabels, FCS.mk.injEq, true_and, and_true]
  funext i
  cases i <;> rfl
omit [DecidableEq N] in
/-- 把up化为FCS.twoTest -/
theorem lift11 (ϱ:ℝ) (x x':PathP N) (ϑ:ℝ) :
    up ϱ I (FCS.twoTest x x' ϑ) = FCS.twoTest (x.lift ϱ I) (x'.lift ϱ I) ϑ := by
  simp only [FCS.twoTest, FCS.mapLabels, apply_ite (lift ϱ I)]
/-- 高斯模型中有s.IsSuppOn I' -/
theorem sr65 {s:FCS N ρ κ} (h:s.IsSuppOn I) (le:I ⊆ I'):s.IsSuppOn I' := fun i => (h i).elimFin le
omit [DecidableEq N] in
/-- 核验高斯模型中的IsSuppOn -/
theorem sr266 {s:FCS N ρ κ} {s':FCS N ρ' κ'} (h:s.IsSuppOn I) (h':s'.IsSuppOn I) (u:Matrix ρ κ' ℤ) :
    (s.blockTriangular u s').IsSuppOn I := by
  rintro (i | i)
  exacts [h i, h' i]
omit [DecidableEq N] in
/-- 验证exElimInrSr2 -/
theorem exElimInrSr2 {x x':PathP N} (h:x.IsFilOn I) (h':x'.IsFilOn I) (ϑ:ℝ):(FCS.twoTest x x' ϑ).IsSuppOn I := by
  rintro (_ | _)
  exacts [h, h']
omit [DecidableEq N] in
/-- 核验高斯模型中的twoTest -/
theorem adm5 {Q:PathP N → Prop} {x x':PathP N} (h:Q x) (h':Q x') (ϑ:ℝ) :
    (FCS.twoTest x x' ϑ).IsAdmissible Q := FCS.starAdm h h' 0 ϑ
variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
  {s:FCS N ρ κ} {s':FCS N ρ' κ'}
omit [Fintype ρ] in
/-- 选取I使s.IsSuppOn I -/
theorem exElimInrSr (hs:s.IsAdmissible FSF): ∃ I, s.IsSuppOn I := polyNeNum s.x hs.1
omit [Fintype ρ] [Fintype ρ'] in
/-- 选取I满足s'.IsSuppOn -/
theorem exSr10 (hs:s.IsAdmissible FSF) (hs':s'.IsAdmissible FSF): ∃ I, s.IsSuppOn I ∧ s'.IsSuppOn I :=
  let ⟨I, h⟩ := exElimInrSr hs
  let ⟨I', h'⟩ := exElimInrSr hs'
  ⟨I ∪ I', sr65 h Finset.subset_union_left, sr65 h' Finset.subset_union_right⟩
omit [Fintype ρ] in
/-- 最终满足IsAdmissible条件 -/
theorem liGtFld (hs:s.IsAdmissible FSF) (on:s.IsSuppOn I): ∀ᶠ ϱ:ℝ in atTop, (up ϱ I s).IsAdmissible PathP.IsNonnegativeFil :=
  (eventually_all.2 fun i => (on i).atTopLift).mono fun _ h => ⟨h, hs.2⟩
variable {f f':ColFunct N}
/-- 化简证核对up对f的影响 -/
theorem union16 (hf:ColumnAxioms PathP.IsNonnegativeFil f) (hs:s.IsAdmissible FSF) (on:s.IsSuppOn I) {x':PathP N} (hcovA:x'.IsFilOn I')
    (hd:Disjoint I I') :
    ∀ᶠ ϱ:ℝ in atTop, f (up ϱ (I ∪ I') (s.mapLabels fun x => x.add x')) = f (up ϱ I s) := by
  filter_upwards [liGtFld hs on, hcovA.atTopLift, eventually_ge_atTop 0] with ϱ valid chain hLamBd3
  rw [← hf.context _ I I' _ valid (fun i => (on i).lift hLamBd3) chain (hcovA.lift hLamBd3) hd]
  simp only [FCS.mapLabels, fun i => lift9 (on i) hcovA hd hLamBd3]
/-- 化简证核对up对f的影响 -/
theorem atTop24 (hf:ColumnAxioms PathP.IsNonnegativeFil f) (hs:s.IsAdmissible FSF) (on:s.IsSuppOn I) (hcovA:s.IsSuppOn I') :
    ∀ᶠ ϱ:ℝ in atTop, f (up ϱ I s) = f (up ϱ I' s) := by
  have matEqPlace: ∀ {A B:Finset N}, s.IsSuppOn A → ∀ᶠ ϱ:ℝ in atTop, f (up ϱ (A ∪ B) s) = f (up ϱ A s) := fun {A B} h => by
    simpa only [aevalIffEqX, Finset.union_sdiff_self_eq_union] using!
      union16 hf hs h (evalIff6 (I := B \ A)) Finset.disjoint_sdiff
  filter_upwards [matEqPlace (B := I') on, matEqPlace (B := I) hcovA] with ϱ e e'
  rw [← e, ← e', Finset.union_comm]
/-- 要求FilterValid含tendsto等字段 -/
structure FilterValid (l:Filter ℝ) (f f':ColFunct N):Prop where
  tendsto: ∀ {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s:FCS N ρ κ} {I:Finset N},
    s.IsAdmissible FSF → s.IsSuppOn I → Tendsto (fun ϱ => f (up ϱ I s)) l (𝓝 (f' s))
/-- 由limUnder构造limEpsilon -/
def limEpsilon (l:Filter ℝ) (f:ColFunct N):ColFunct N :=
  fun s => limUnder l fun ϱ => f (up ϱ (Classical.epsilon s.IsSuppOn) s)
variable {l:Filter ℝ}
/-- 由同余性验证FilterValid -/
theorem tendstoSpec (hl:l ≤ atTop) (hf:ColumnAxioms PathP.IsNonnegativeFil f)
    (conv: ∀ {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s:FCS N ρ κ} {I:Finset N},
      s.IsAdmissible FSF → s.IsSuppOn I → ∃ a, Tendsto (fun ϱ => f (up ϱ I s)) l (𝓝 a)):FilterValid l f (limEpsilon l f) where
  tendsto hs on :=
    have hEpsilonSpec := Classical.epsilon_spec (exElimInrSr hs)
    (tendsto_nhds_limUnder (conv hs hEpsilonSpec)).congr' (hl (atTop24 hf hs hEpsilonSpec on))
namespace FilterValid
variable [l.NeBot] (lim:FilterValid l f f') (hl:l ≤ atTop)
include lim hl
omit [DecidableEq N] in
/-- 由同余性得f' s=f' s' -/
theorem eq (hs:s.IsAdmissible FSF) (hs':s'.IsAdmissible FSF) (on:s.IsSuppOn I) (hcovA:s'.IsSuppOn I')
    (h: ∀ᶠ ϱ:ℝ in atTop, f (up ϱ I s) = f (up ϱ I' s')):f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto hs on).congr' (hl h)) (lim.tendsto hs' hcovA)
omit [DecidableEq N] in
/-- 比较f'在s和s'处 -/
theorem le (hs:s.IsAdmissible FSF) (hs':s'.IsAdmissible FSF) (on:s.IsSuppOn I) (hcovA:s'.IsSuppOn I')
    (h: ∀ᶠ ϱ:ℝ in atTop, f (up ϱ I s) ≤ f (up ϱ I' s')):f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto (lim.tendsto hs on) (lim.tendsto hs' hcovA) (hl h)
/-- 核对mapLabels对f'的影响 -/
theorem move (hf:ColumnAxioms PathP.IsNonnegativeFil f) (s:FCS N ρ κ) (g:Equiv.Perm (SampSpace N)) (hs:s.IsAdmissible FSF)
    (hg:IsRenaming g):f' (s.mapLabels (PathP.move g)) = f' s := by
  obtain ⟨A, suppAlg⟩ := hg
  obtain ⟨B, on⟩ := exElimInrSr hs
  replace suppAlg := suppAlg.mono (Finset.subset_union_left (s₂ := B))
  replace on := sr65 on (Finset.subset_union_right (s₁ := A))
  refine lim.eq hl ⟨fun i => (hs.1 i).move ⟨_, suppAlg⟩, hs.2⟩ hs
    (fun i => (on i).move suppAlg.valBdE.1 suppAlg.valBdE.2) on ((liGtFld hs on).mono fun ϱ valid => ?_)
  rw [← hf.move _ g valid ⟨_, suppAlg⟩]
  simp only [FCS.mapLabels, liftEqMove suppAlg]
/-- 由单调性得ColumnAxioms FSF f' -/
theorem bGt (hf:ColumnAxioms PathP.IsNonnegativeFil f):ColumnAxioms FSF f' where
  add s s' hs hs' := by
    obtain ⟨I, on, hcovA⟩ := exSr10 hs hs'
    refine tendsto_nhds_unique ((lim.tendsto (hs.mprA hs') (sr266 on hcovA 0)).congr' (hl ?_))
      ((lim.tendsto hs on).add (lim.tendsto hs' hcovA))
    filter_upwards [liGtFld hs on, liGtFld hs' hcovA] with ϱ valid valid'
    rw [FCS.directSum, injEqTrueEq]
    exact hf.add _ _ valid valid'
  diag x β hx := by
    have hs := FCS.admA hx β
    obtain ⟨I, on⟩ := exElimInrSr hs
    exact tendsto_nhds_unique ((lim.tendsto hs on).congr'
      (hl ((liGtFld hs on).mono fun ϱ valid => hf.diag _ β valid.1))) tendsto_const_nhds
  mono s s' p p' q hs hs' e e' hvAux hq := by
    obtain ⟨I, on, hcovA⟩ := exSr10 hs hs'
    refine lim.le hl hs' hs hcovA on ?_
    filter_upwards [liGtFld hs on, liGtFld hs' hcovA] with ϱ valid valid'
    exact hf.mono _ _ p p' q valid valid' e e' hvAux fun i i' hi => ⟨congrArg (lift ϱ I) (hq i i' hi).1, (hq i i' hi).2⟩
  triangular s u s' hs hs' hb := by
    obtain ⟨I, on, hcovA⟩ := exSr10 hs hs'
    refine lim.le hl (hs.mprA hs') hb (sr266 on hcovA 0) (sr266 on hcovA u) ?_
    filter_upwards [liGtFld hs on, liGtFld hs' hcovA, liGtFld hb (sr266 on hcovA u)]
      with ϱ valid valid' block
    rw [injEqTrueEq] at block
    rw [FCS.directSum, injEqTrueEq, injEqTrueEq]
    exact hf.triangular _ u _ valid valid' block
  move s g hs hg := lim.move hl hf s g hs hg
  context s I I' x' hs on _ hcovA hd :=
    lim.eq hl ⟨fun i => ⟨_, (on i).add hcovA hd⟩, hs.2⟩ hs (fun i => (on i).add hcovA hd) on
      (union16 hf hs on hcovA hd)
  raise s c hs := by
    obtain ⟨I, on⟩ := exElimInrSr hs
    exact tendsto_nhds_unique ((lim.tendsto (s := s.withShifts fun i => s.β i+c) hs on).congr'
      (hl ((liGtFld hs on).mono fun ϱ valid => hf.raise _ c valid))) ((lim.tendsto hs on).add_const _)
/-- 推出f' (s.scaleColumn i q c)=f' s -/
theorem limHsEq [DecidableEq κ] {i:κ} {q:ℤ} {c:ℝ}
    (hf: ∀ s:FCS N ρ κ, s.IsAdmissible PathP.IsNonnegativeFil → (s.scaleColumn i q c).IsAdmissible PathP.IsNonnegativeFil → f (s.scaleColumn i q c) = f s)
    (hs:s.IsAdmissible FSF) (hs':(s.scaleColumn i q c).IsAdmissible FSF):f' (s.scaleColumn i q c) = f' s :=
  let ⟨_, on⟩ := exElimInrSr hs
  lim.eq hl hs' hs on on ((liGtFld hs on).mono fun _ valid => hf _ valid ⟨valid.1, hs'.2⟩)
/-- 由单调性得PrAxioms FSF f' Δ' -/
theorem letIA {Δ Δ':ℕ → ColFunct N} (h:PrAxioms PathP.IsNonnegativeFil f Δ)
    (pr34: ∀ ℓ:ℕ, ℓ.Prime → FilterValid l (Δ ℓ) (Δ' ℓ)):PrAxioms FSF f' Δ' where
  colFun ℓ hℓ := (pr34 ℓ hℓ).bGt hl (h.colFun ℓ hℓ)
  prime ℓ hℓ _ _ _ _ _ _ _ i := (pr34 ℓ hℓ).limHsEq hl fun s => h.prime ℓ hℓ s i
  le ℓ hℓ _ _ _ _ _ _ hs :=
    let ⟨_, on⟩ := exElimInrSr hs
    le_of_tendsto_of_tendsto ((pr34 ℓ hℓ).tendsto hs on) (lim.tendsto hs on)
      (hl ((liGtFld hs on).mono fun _ valid => h.le ℓ hℓ _ valid))
  star s hs P hP ε hε := by
    obtain ⟨I, on⟩ := exElimInrSr hs
    obtain ⟨sh, w, share, cardBd3, dimA⟩ := sumBd28 l s.v s.β
      (fun ϱ β => f (up ϱ I (s.withShifts β))) (fun β => f' (s.withShifts β))
      (fun ϱ => ∑ ℓ ∈ P, Real.log ℓ*(f (up ϱ I s)-Δ ℓ (up ϱ I s)))
      (∑ ℓ ∈ P, Real.log ℓ*(f' s-Δ' ℓ s)) (fun β => lim.tendsto (s := s.withShifts β) hs on)
      (tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto hs on).sub ((pr34 ℓ (hP ℓ hℓ)).tendsto hs on)).const_mul _)
      (hl ((liGtFld hs on).mono fun _ valid => h.star _ valid P hP))
    exact ⟨sh, w, share, cardBd3, dimA.trans (le_add_of_nonneg_right hε.le)⟩
end FilterValid
end APF.LeCongr
end
end

/- P.M09407 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.LeCongr
open PathP RMA
variable {N:Type} [CoordAlph N] [DecidableEq N] (m:GsModel N) {ρ κ:Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ] {I:Finset N} {s:FCS N ρ κ}
/-- 化简推导高斯模型界 -/
theorem meanRepLe (hs:s.IsAdmissible PathP.IsNonnegativeFil) (on:s.IsSuppOn I) (η:ℝ≥0) :
    integratedColRank m.F (up η I s) ≤ integratedColRank m.F s := by
  have mean := (m.rep.addEqRange leTopMap m.unifIffRoot (iteEqLeftEvalIff (I := I) le_rfl)).1
  have sFinA := antitoneGe m.mass hs.2 mean (fun i => m.F (s.x i)) s.β (zero_le (a := η))
  simp only [RMA.valEqZero3, xIdL, ← fun i => m.liftEqBd (hs.1 i) (on i)] at sFinA
  rwa [diteEqLeftFintypeGt, diteEqLeftFintypeGt]
/-- 要求ChainValid含nonneg及on -/
structure ChainValid (real75:ℝ) (I:Finset N) {κ:Type} (x:κ → PathP N):Prop where
  nonneg:0 ≤ real75
  on: ∀ i, (x i).IsFilOn I
  chain: ∀ ϱ, real75 ≤ ϱ → ∀ i, ((x i).lift ϱ I).IsNonnegativeFil
/-- 推出∃real75,ChainValid real75 I x -/
theorem exEvTopGeAt {κ:Type} [Finite κ] {x:κ → PathP N} (on: ∀ i, (x i).IsFilOn I): ∃ real75, ChainValid real75 I x :=
  let ⟨real75, h⟩ := eventually_atTop.1
    ((eventually_ge_atTop 0).and (eventually_all.2 fun i => (on i).atTopLift))
  ⟨real75, (h real75 le_rfl).1, on, fun ϱ hLamBd3 => (h ϱ hLamBd3).2⟩
/-- 由mapLabels推得antitoneGtIci -/
theorem antitoneGtIci {real75:ℝ} (h:ChainValid real75 I s.x) (hvAux:GsReal s.v) :
    AntitoneOn (fun ϱ => integratedColRank m.F (up ϱ I s)) (Set.Ici real75) := fun ϱ hLamBd3 σ _ le => by
  have sFinA := meanRepLe m (s := up ϱ I s) ⟨h.chain ϱ hLamBd3, hvAux⟩ (fun i => (h.on i).lift (h.nonneg.trans hLamBd3))
    (σ-ϱ).toNNReal
  simpa only [FCS.mapLabels, fun i => (h.on i).lift10, Real.coe_toNNReal _ (sub_nonneg.2 le), add_sub_cancel]
    using sFinA
variable {m} {f:ColFunct N}
/-- 选取a满足有界条件 -/
theorem exEvalRoots (hf:BGtAdmSub PathP.IsNonnegativeFil (integratedColRank m.F) f) {real75:ℝ} (h:ChainValid real75 I s.x) (hvAux:GsReal s.v) :
    ∃ a b, ∀ ϱ, real75 ≤ ϱ → f (up ϱ I s) ∈ Set.Icc a b := by
  choose c hc using id hvAux
  refine ⟨∑ j, s.β (c j), integratedColRank m.F (up real75 I s), fun ϱ hLamBd3 => ?_⟩
  have valid:(up ϱ I s).IsAdmissible PathP.IsNonnegativeFil := ⟨h.chain ϱ hLamBd3, hvAux⟩
  exact ⟨hf.bGt.sumBd24 _ c valid hc,
    (hf.le _ valid).trans (antitoneGtIci m h hvAux Set.self_mem_Ici hLamBd3 hLamBd3)⟩
/-- 构造FilterValid所需见证 -/
theorem atTop12 (m:GsModel N):FilterValid atTop (integratedColRank m.F) (limEpsilon atTop (integratedColRank m.F)) := by
  refine tendstoSpec le_rfl m.unifIffRoot.colFun fun {_ _ _ _ _ s I} hs on => ?_
  obtain ⟨real75, h⟩ := exEvTopGeAt on
  obtain ⟨a, b, normLeEval⟩ := exEvalRoots m.unifIffRoot.comapMap h hs.2
  have anti:Antitone fun ϱ => integratedColRank m.F (up (max ϱ real75) I s) := fun ϱ σ le =>
    antitoneGtIci m h hs.2 (Set.mem_Ici.2 (le_max_right _ _)) (Set.mem_Ici.2 (le_max_right _ _)) (max_le_max_right _ le)
  refine ⟨_, (tendsto_atTop_ciInf anti ⟨a, Set.forall_mem_range.2 fun ϱ => ?_⟩).congr' ?_⟩
  · exact (normLeEval _ (le_max_right _ _)).1
  · filter_upwards [eventually_ge_atTop real75] with ϱ hLamBd3
    rw [max_eq_left hLamBd3]
/-- 构造FilterValid所需见证 -/
theorem bGtGeTop (hf:BGtAdmSub PathP.IsNonnegativeFil (integratedColRank m.F) f) {𝒰:Ultrafilter ℝ} (h𝒰:(𝒰:Filter ℝ) ≤ atTop) :
    FilterValid 𝒰 f (limEpsilon 𝒰 f) := by
  refine tendstoSpec h𝒰 hf.bGt fun {_ _ _ _ _ s I} hs on => ?_
  obtain ⟨real75, h⟩ := exEvTopGeAt on
  obtain ⟨a, b, normLeEval⟩ := exEvalRoots hf h hs.2
  exact ⟨_, tendstoTendstoGt 𝒰 (h𝒰 ((eventually_ge_atTop real75).mono fun ϱ hLamBd3 =>
    abs_le_max_abs_abs (normLeEval ϱ hLamBd3).1 (normLeEval ϱ hLamBd3).2))⟩
namespace FilterValid
variable {J J':ColFunct N} {Δ:ℕ → ColFunct N} (lim:FilterValid atTop J J') (h:GsAxioms PathP.IsNonnegativeFil J Δ)
include lim h
/-- 化简得J' (s.evalIff ξ)=ξ*J' s -/
theorem evalIff {ξ:ℝ} (hξ:0 < ξ) (hs:s.IsAdmissible FSF):J' (s.evalIff ξ) = ξ*J' s := by
  obtain ⟨I, on⟩ := exElimInrSr hs
  have signE := (lim.tendsto (s := s.evalIff ξ) ⟨fun i => evalIffMap.scale (hs.1 i) hξ, hs.2⟩
    fun i => (on i).evalIff hξ).comp (tendsto_id.const_mul_atTop hξ)
  refine tendsto_nhds_unique (signE.congr' ((liGtFld hs on).mono fun ϱ valid => ?_))
    ((lim.tendsto hs on).const_mul ξ)
  rw [← h.scale _ ξ hξ valid]
  simp only [Function.comp_apply, id, FCS.evalIff, FCS.mapLabels, liftEqEvalIff hξ]
/-- 构造ConvexOn所需见证 -/
theorem convexGt (hs:s.IsAdmissible FSF):ConvexOn ℝ Set.univ fun β => J' (s.withShifts β) := by
  obtain ⟨I, on⟩ := exElimInrSr hs
  have polyA := fun β => lim.tendsto (s := s.withShifts β) hs on
  refine ⟨convex_univ, fun β _ β' _ a b ha hb hab => ?_⟩
  exact le_of_tendsto_of_tendsto (polyA _) (((polyA β).const_smul a).add ((polyA β').const_smul b))
    ((liGtFld hs on).mono fun _ valid => (h.convex _ valid).2 trivial trivial ha hb hab)
/-- 将J'化为和 -/
theorem evalEqZero {x x':PathP N} (hc:OnChain I x x') (ϑ:ℝ) :
    J' (FCS.twoTest x x' ϑ) = ϑ+gsPosPart (entropyDist I x x') ϑ := by
  refine tendsto_nhds_unique ((lim.tendsto (adm5 ⟨I, hc.1⟩ ⟨I, hc.2.1⟩ ϑ) (exElimInrSr2 hc.1 hc.2.1 ϑ)).congr' ?_)
    tendsto_const_nhds
  filter_upwards [hc.1.atTopLift, hc.2.1.atTopLift, eventually_ge_atTop 0] with ϱ ch ch' hLamBd3
  rw [lift11, h.pair I _ _ ϑ ch ch' (hc.lift hLamBd3).1, (hc.lift hLamBd3).2]
end FilterValid
/-- 构造GsAxioms所需见证 -/
theorem atTopGt3 (m:GsModel N) {𝒰:Ultrafilter ℝ} (h𝒰:(𝒰:Filter ℝ) ≤ atTop) :
    GsAxioms FSF (limEpsilon atTop (integratedColRank m.F)) fun ℓ => limEpsilon 𝒰 (m.Δ ℓ) :=
  have lim := atTop12 m
  have hAtTopE:FilterValid 𝒰 (integratedColRank m.F) (limEpsilon atTop (integratedColRank m.F)) :=
    ⟨fun hs on => (lim.tendsto hs on).mono_left h𝒰⟩
  { colFun := lim.bGt le_rfl m.unifIffRoot.colFun
    primeDefectAxioms := hAtTopE.letIA h𝒰 m.primeDefectAxioms fun _ hℓ => bGtGeTop (m.unifIffRoot.letIBGt hℓ) h𝒰
    unit := fun _ i q hq => lim.limHsEq le_rfl fun s => m.unifIffRoot.unit s i q hq
    scale := fun _ _ hξ hs => lim.evalIff m.unifIffRoot hξ hs
    convex := fun _ hs => lim.convexGt m.unifIffRoot hs
    pair := fun _ _ _ ϑ _ _ hc => lim.evalEqZero m.unifIffRoot hc ϑ }
end APF.LeCongr
end
end

/- P.M36796 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
namespace GsModel
variable (m:GsModel MAI)
/-- 选取J满足GsAxioms -/
theorem exAtTopTendsto: ∃ (J:ColFunct MAI) (Δ:ℕ → ColFunct MAI), m.AdmSr J ∧ GsAxioms PathP.FSF J Δ :=
  ⟨_, _, fun _ _ => (LeCongr.atTop12 m).tendsto, LeCongr.atTopGt3 m (𝒰 := (hyperfilter ℕ).map Nat.cast)
    (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop)⟩
/-- 用和定义intCoeff -/
private def intCoeff (f:ColFunct MAI) (x x':PathP MAI) (ϑ:ℝ):ℝ :=
  (f (FCS.twoTest x x' ϑ)-ϑ)+(f (FCS.twoTest x' x ϑ)-ϑ)
/-- 按定义，把幂化为和 -/
private theorem dist86 {I I':Finset MAI} {x y x' y':PathP MAI} (ofRealIdentity:x.IsNonnegativeFil) (subIffAsIdeal:y.IsNonnegativeFil)
    (upTop:x'.IsNonnegativeFil) (upTop_2:y'.IsNonnegativeFil) (hx:x.IsFilOn I) (hy:y.IsFilOn I) (hx':x'.IsFilOn I') (hy':y'.IsFilOn I')
    (hd:Disjoint I I') :
    dist (m.F (x.add x')) (m.F (y.add y'))^2 = dist (m.F x) (m.F y)^2+dist (m.F x') (m.F y')^2 := by
  have mean := fun {z:PathP MAI} (hz:z.IsNonnegativeFil) => (m.rep.addEqRange leTopMap m.unifIffRoot hz).1
  rw [m.add I I' x x' ofRealIdentity upTop hx hx' hd, m.add I I' y y' subIffAsIdeal upTop_2 hy hy' hd]
  exact FMS.Indep.dist29 (m.prod.pEqZero hd) (SMS.smsGt _) (SMS.smsGt _) m.mass
    (fun a => .gen ⟨x, a, ofRealIdentity, hx, rfl⟩) (fun a => .gen ⟨x', a, upTop, hx', rfl⟩) (fun a => .gen ⟨y, a, subIffAsIdeal, hy, rfl⟩)
    (fun a => .gen ⟨y', a, upTop_2, hy', rfl⟩) ((mean ofRealIdentity).trans (mean subIffAsIdeal).symm)
/-- 按定义证差属于Set.Icc -/
private theorem liftIcc2 {I:Finset MAI} {x x':PathP MAI} {real75 ϱ:ℝ}
    (h:LeCongr.ChainValid real75 I fun b:Bool => if b then x' else x) (hLamBd3:real75 ≤ ϱ) (ϑ:ℝ) :
    integratedColRank m.F (FCS.twoTest (x.lift ϱ I) (x'.lift ϱ I) ϑ)-ϑ ∈
      Set.Icc 0 (integratedColRank m.F (FCS.twoTest (x.lift real75 I) (x'.lift real75 I) ϑ)-ϑ) := by
  have low := m.unifIffRoot.colFun.sumBd24 _ (fun _ => true)
    (LeCongr.adm5 (h.chain ϱ hLamBd3 false) (h.chain ϱ hLamBd3 true) ϑ) fun _ _ => rfl
  have sFinA := LeCongr.antitoneGtIci m (s := FCS.twoTest x x' ϑ) h (fun _ => ⟨true, fun _ => rfl⟩)
    Set.self_mem_Ici hLamBd3 hLamBd3
  simp only [LeCongr.lift11] at sFinA
  exact ⟨sub_nonneg.2 (by simpa [FCS.twoTest] using low), sub_le_sub_right sFinA ϑ⟩
variable {m} {J:ColFunct MAI} {Δ:ℕ → ColFunct MAI} (hJA:m.AdmSr J) (h:GsAxioms PathP.FSF J Δ)
  {M:FMS.{0} ℚ} {F:PathP MAI → M.F} (r:RepresentsFn PathP.FSF J M F)
include hJA in
/-- 由lift11推得tendstoGtLift -/
private theorem AdmSr.tendstoGtLift {I:Finset MAI} {x x':PathP MAI} (hx:x.IsFilOn I) (hx':x'.IsFilOn I)
    (ϑ:ℝ):Tendsto (fun ϱ:ℝ => integratedColRank m.F (FCS.twoTest (x.lift ϱ I) (x'.lift ϱ I) ϑ)) atTop
      (𝓝 (J (FCS.twoTest x x' ϑ))) := by
  simpa only [LeCongr.lift11] using hJA _ I (LeCongr.adm5 ⟨I, hx⟩ ⟨I, hx'⟩ ϑ) (LeCongr.exElimInrSr2 hx hx' ϑ)
include hJA h r
/-- 由limit推得tendstoGtDist -/
theorem AdmSr.tendstoGtDist {I:Finset MAI} {x x':PathP MAI} (hx:x.IsFilOn I) (hx':x'.IsFilOn I) :
    Tendsto (fun ϱ:ℝ => dist (m.F (x.lift ϱ I)) (m.F (x'.lift ϱ I))) atTop (𝓝 (dist (F x) (F x'))) := by
  obtain ⟨real75, start⟩ := LeCongr.exEvTopGeAt (x := fun b:Bool => if b then x' else x) (by rintro (_ | _) <;> assumption)
  have start':LeCongr.ChainValid real75 I fun b:Bool => if b then x else x' :=
    ⟨start.nonneg, by rintro (_ | _) <;> assumption, fun ϱ hLamBd3 => by
      rintro (_ | _)
      exacts [start.chain ϱ hLamBd3 true, start.chain ϱ hLamBd3 false]⟩
  have formula := fun ϱ hLamBd3 =>
    m.rep.intIoi m.unifIffRoot (start.chain ϱ hLamBd3 false) (start.chain ϱ hLamBd3 true)
  have lim:Tendsto (fun ϱ:ℝ => ∫ ϑ in Set.Ioi 0, intCoeff (integratedColRank m.F) (x.lift ϱ I) (x'.lift ϱ I) ϑ) atTop
      (𝓝 (∫ ϑ in Set.Ioi 0, intCoeff J x x' ϑ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (intCoeff (integratedColRank m.F) (x.lift real75 I) (x'.lift real75 I))
      ((eventually_ge_atTop real75).mono fun ϱ hLamBd3 => (formula ϱ hLamBd3).1.aestronglyMeasurable)
      ((eventually_ge_atTop real75).mono fun ϱ hLamBd3 => .of_forall fun ϑ => ?_) (formula real75 le_rfl).1
      (.of_forall fun ϑ => ((hJA.tendstoGtLift hx hx' ϑ).sub_const ϑ).add ((hJA.tendstoGtLift hx' hx ϑ).sub_const ϑ))
    have left := m.liftIcc2 start hLamBd3 ϑ
    have right := m.liftIcc2 start' hLamBd3 ϑ
    exact (Real.norm_of_nonneg (add_nonneg left.1 right.1)).trans_le (add_le_add left.2 right.2)
  have limit: √(2 * ∫ ϑ in Set.Ioi 0, intCoeff J x x' ϑ) = dist (F x) (F x') :=
    (congrArg _ (r.intIoi h ⟨I, hx⟩ ⟨I, hx'⟩).2.symm).trans (Real.sqrt_sq dist_nonneg)
  refine limit ▸ (lim.const_mul 2).sqrt.congr' ((eventually_ge_atTop real75).mono fun ϱ hLamBd3 => ?_)
  exact (congrArg _ (formula ϱ hLamBd3).2.symm).trans (Real.sqrt_sq dist_nonneg)
/-- 将dist化为距离 -/
theorem AdmSr.dist24 (ϱ:ℝ≥0) (I:Finset MAI) (x x':PathP MAI) (hx:x.IsFilOn I) (hx':x'.IsFilOn I) :
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x') := by
  have lim := hJA.tendstoGtDist h r (hx.lift ϱ.coe_nonneg) (hx'.lift ϱ.coe_nonneg)
  simp only [hx.lift10, hx'.lift10] at lim
  exact tendsto_nhds_unique lim ((hJA.tendstoGtDist h r hx hx').comp (tendsto_atTop_add_const_left _ _ tendsto_id))
/-- 把幂化为和 -/
private theorem AdmSr.dist86 {I I':Finset MAI} {x y x' y':PathP MAI} (hx:x.IsFilOn I) (hy:y.IsFilOn I)
    (hx':x'.IsFilOn I') (hy':y'.IsFilOn I') (hd:Disjoint I I') :
    dist (F (x.add x')) (F (y.add y'))^2 = dist (F x) (F y)^2+dist (F x') (F y')^2 := by
  refine tendsto_nhds_unique (((hJA.tendstoGtDist h r (hx.add hx' hd) (hy.add hy' hd)).pow 2).congr' ?_)
    (((hJA.tendstoGtDist h r hx hy).pow 2).add ((hJA.tendstoGtDist h r hx' hy').pow 2))
  filter_upwards [hx.atTopLift, hy.atTopLift, hx'.atTopLift,
    hy'.atTopLift, eventually_ge_atTop 0] with ϱ ofRealIdentity subIffAsIdeal upTop upTop_2 hLamBd3
  rw [PathP.lift9 hx hx' hd hLamBd3, PathP.lift9 hy hy' hd hLamBd3]
  exact m.dist86 ofRealIdentity subIffAsIdeal upTop upTop_2 (hx.lift hLamBd3) (hy.lift hLamBd3) (hx'.lift hLamBd3) (hy'.lift hLamBd3) hd
/-- 将dist化为距离 -/
private theorem AdmSr.dist188 {I I':Finset MAI} {x x':PathP MAI} (hx:x.IsFilOn I) (hx':x'.IsFilOn I')
    (hd:Disjoint I I'):dist (F (x.add x')) ((2:ℝ≥0) • F x) = dist (F x) (F x') := by
  have double := hJA.dist86 h r hx (hx.evalIff (ξ := (2:ℝ≥0)) (by norm_num)) hx' PathP.evalIff6 hd
  have mat15 := hJA.dist86 h r hx PathP.evalIff6 PathP.evalIff6 hx' hd
  have mvPEqLam:dist (F x) ((2:ℝ≥0) • F x) = dist (F x) 0 := by
    simpa [show (1:ℝ)-2 = -1 by norm_num] using RMA.dist_smul_smul_eq_abs_sub 1 2 (F x)
  rw [PathP.aevalIffEqX, r.evalIffEqRoots evalIffMap h ⟨I, hx⟩ two_ne_zero, mvPEqLam, r.zero] at double
  rw [PathP.aevalIffEqX, PathP.add_comm', PathP.aevalIffEqX, r.zero, dist_comm 0] at mat15
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (double.trans mat15.symm)
/-- 把路径和映到box组合 -/
theorem AdmSr.add (I I':Finset MAI) (x x':PathP MAI) (hx:x.IsFilOn I) (hx':x'.IsFilOn I')
    (hd:Disjoint I I'):F (x.add x') = (APF.RMA.box (F x) (F x')) :=
  wId8 (hJA.dist188 h r hx hx' hd)
    (by rw [PathP.add_comm', hJA.dist188 h r hx' hx hd.symm, dist_comm])
omit hJA in
/-- 改写证环化简求cPair的值 -/
private theorem mat748 {I:Finset MAI} {x x':PathP MAI} (hc:PathP.OnChain I x x') :
    cPair (F x) (F x') = PathP.entProfilePair I x x' := by
  rw [cPair, (r.addEqRange evalIffMap h ⟨I, hc.1⟩).2, (r.addEqRange evalIffMap h ⟨I, hc.2.1⟩).2,
    r.distEqBd h ⟨I, hc.1⟩ ⟨I, hc.2.1⟩ hc, PathP.valBdE2 hc.1 hc.2.1, hc.1.normEqBd, hc.2.1.normEqBd]
  ring
omit hJA in
/-- 改写证环化简求F的值 -/
theorem AdmSr.lift (ϱ:ℝ≥0) (I:Finset MAI) (x:PathP MAI) (hx:x.IsFilOn I) :
    F (x.lift ϱ I) = (APF.RMA.box (ϱ • F (PathP.F (coordPart I))) (F x)) := by
  have top:(PathP.F (coordPart I)).IsFilOn I := PathP.zeroLeOneMove le_rfl
  have up:(x.lift ϱ I).IsFilOn I := hx.lift ϱ.coe_nonneg
  have sq: ∀ {z:PathP MAI}, z.IsFilOn I → radius (F z)^2 = PathP.entProfilePair I z z := fun hz => by
    rw [(r.addEqRange evalIffMap h ⟨I, hz⟩).2, hz.normEqBd]
  have up_top := mat748 h r (hx.liftValBd ϱ.coe_nonneg le_rfl).2.1
  have hMat6 := mat748 h r (hx.liftValBd ϱ.coe_nonneg le_rfl).1
  have hMat16 := mat748 h r (hx.liftValBd le_rfl le_rfl).2.1
  rw [hx.valEqZero] at hMat6 hMat16
  have expand := fun {z:PathP MAI} (hz:z.IsFilOn I) => PathP.valBd12 hx hz ϱ.coe_nonneg
  have self:radius (F (x.lift ϱ I))^2 =
      cPair (F (x.lift ϱ I)) (ϱ • F (PathP.F (coordPart I)))+cPair (F (x.lift ϱ I)) (F x) := by
    rw [sq up, expand up, matE2, up_top, hMat6, PathP.valBdE4 I _ (x.lift ϱ I),
      PathP.valBdE4 I x]
  have box:radius (APF.RMA.box (ϱ • F (PathP.F (coordPart I))) (F x))^2 = radius (F (x.lift ϱ I))^2 := by
    rw [self, powEqMat, val3, mul_pow, sq top, sq hx, mat4, matE2, matE _ (F x), hMat16, up_top,
      hMat6, expand top, expand hx, PathP.valBdE4 I x (PathP.F _)]
    ring
  exact wId ((sq_eq_sq₀ (valNN _) (valNN _)).1 box).ge (box.trans self).le
end GsModel
end APF
end
end

/- P.M93578 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA FMS
/-- 逐点得x=.zero -/
theorem PathP.IsFilOn.wEqZero5 {x:PathP MAI} {I I':Finset MAI} (h:x.IsFilOn I) (h':x.IsFilOn I')
    (hd:Disjoint I I'):x = .zero := by
  have h₀ := h.eval24 h'
  rw [Finset.disjoint_iff_inter_eq_empty.1 hd] at h₀
  funext t
  rw [ElimH.evalIffEqBot]
  split_ifs with ht
  · rw [h₀.neg t ht, ElimH.emptyEqBot2, inf_bot_eq]
  · exact top_unique (ElimH.emptyEqTop.ge.trans (h₀.pos t (not_le.1 ht)))
/-- 推出PathP.F (coordPart I)≠.zero -/
theorem PathP.valNeEvalIff {I:Finset MAI} (hI:I.Nonempty):PathP.F (coordPart I) ≠ .zero := fun e => by
  obtain ⟨n, hn⟩ := hI
  have h₁:coordPart I = ⊤ := by simpa [PathP.F, PathP.zero, zero_lt_one.not_ge] using congrFun e 1
  have h₂:coordPart I (fun _ => 0) fun k => ⟨1, CoordAlph.two_le k⟩ := h₁ ▸ trivial
  simpa [Fin.ext_iff] using ElimH.valBdIff.1 h₂ n hn
namespace GsModel
variable (m:GsModel MAI)
/-- 用条件集定义unifEqRoot -/
abbrev unifEqRoot (I:Finset MAI) (ι:Type) [Fintype ι]:Set (m.M.Sub ι) :=
  {S | SMS.GeneratedBy (stepSubspsOn PathP.IsNonnegativeFil m.F I) ι S}
/-- 取值为m.F (.F (coordPart I)) -/
abbrev top (I:Finset MAI):m.M.F := m.F (.F (coordPart I))
variable {I I':Finset MAI} {x x':PathP MAI}
/-- 推出Step5 (m.unifEqRoot I) (m.F x) -/
theorem step19 (hx:x.IsNonnegativeFil) (h:x.IsFilOn I):Step5 (m.unifEqRoot I) (m.F x) :=
  fun a => .gen ⟨x, a, hx, h, rfl⟩
/-- 验证高斯模型的Step5 -/
theorem stepTop (I:Finset MAI):Step5 (m.unifEqRoot I) (m.top I) :=
  m.step19 (PathP.iteEqLeftEvalIff le_rfl) (PathP.zeroLeOneMove le_rfl)
/-- 推出(m.top I).mom1=0 -/
theorem topEqZero3 (I:Finset MAI):(m.top I).mom1 = 0 :=
  (m.rep.addEqRange leTopMap m.unifIffRoot (PathP.iteEqLeftEvalIff le_rfl)).1
/-- 高斯模型中rankMes为零 -/
theorem topEqZero5 (hI:I.Nonempty) (a:ℝ):(m.top I).rankMes {a} = 0 :=
  m.rep.valEqZero257 leTopMap m.unifIffRoot (PathP.iteEqLeftEvalIff le_rfl) (PathP.valNeEvalIff hI) a
/-- 将F值化为ϱ•m.top I -/
theorem aevalIffEqTop (I:Finset MAI) (ϱ:ℝ≥0):m.F (PathP.zero.lift ϱ I) = ϱ • m.top I := by
  rw [m.liftEqBd leTopMap.zero PathP.evalIff6, m.rep.zero, boxEqTop]
/-- 把APF.RMA.box化为m.F -/
theorem topEqLift (h:x.IsFilOn I) {ϱ:ℝ} (hLamBd3:0 ≤ ϱ) (hc:(x.lift ϱ I).IsNonnegativeFil) (τ:ℝ≥0) :
    (APF.RMA.box (τ • m.top I) (m.F (x.lift ϱ I))) = m.F (x.lift (ϱ+τ) I) := by
  rw [← h.lift10, m.liftEqBd hc (h.lift hLamBd3)]
section LocalObjects
variable {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v:Matrix ρ κ ℤ) (y y':κ → PathP MAI) (β:κ → ℝ)
/-- 由jd构造lift19 -/
def lift19 (I I':Finset MAI) (ϱ real38:ℝ):ℝ :=
  jd v (fun i => (APF.RMA.box (m.F ((y i).lift ϱ I)) (m.F ((y' i).lift real38 I')))) β
omit [DecidableEq ρ] [Fintype κ] in
/-- 化简核对m.lift19的等式 -/
theorem lift17 (ϱ real38:ℝ):m.lift19 v y y' β I I' ϱ real38 = m.lift19 v y' y β I' I real38 ϱ := by
  simp only [lift19, boxMidEqL (m.F ((y _).lift ϱ I))]
variable {v y y'} (hvAux:GsReal v) (hd:Disjoint I I') (hy: ∀ i, (y i).IsFilOn I) (hy': ∀ i, (y' i).IsFilOn I')
  {real75:ℝ} (h₀:0 ≤ real75) (ch: ∀ ϱ ≥ real75, ∀ i, ((y i).lift ϱ I).IsNonnegativeFil) (ch': ∀ ϱ ≥ real75, ∀ i, ((y' i).lift ϱ I').IsNonnegativeFil)
include hd hy hy' h₀ ch ch'
omit [DecidableEq ρ] in
omit [Fintype κ] in
/-- 由同余性求m.lift19的值 -/
theorem lift22 {ϱ:ℝ} (hLamBd3:real75 ≤ ϱ):m.lift19 v y y' β I I' ϱ ϱ =
    integratedColRank m.F ((⟨v, fun i => (y i).add (y' i), β⟩:FCS MAI ρ κ).mapLabels (PathP.lift ϱ (I ∪ I'))) := by
  rw [diteEqLeftFintypeGt, lift19]
  congr 1
  funext i
  rw [← m.add I I' _ _ (ch ϱ hLamBd3 i) (ch' ϱ hLamBd3 i) ((hy i).lift (h₀.trans hLamBd3)) ((hy' i).lift (h₀.trans hLamBd3)) hd,
    ← PathP.lift9 (hy i) (hy' i) hd (h₀.trans hLamBd3)]
  rfl
include hvAux
set_option maxHeartbeats 600000 in
/-- 逐点，比较lift19在σ和ϱ处 -/
theorem liftBd10 {ϱ σ real38:ℝ} (hLamBd3:real75 ≤ ϱ) (hσ:ϱ ≤ σ) (hValueNonneg_57:real75 ≤ real38) :
    m.lift19 v y y' β I I' σ real38 ≤ m.lift19 v y y' β I I' ϱ real38 := by
  lift σ-ϱ to ℝ≥0 using sub_nonneg.2 hσ with τ hτ
  obtain rfl:σ = ϱ+τ := by rw [hτ]; ring
  have h := cardBd27 m.mass hvAux (τ • m.top I) (fun i => (APF.RMA.box (m.F ((y i).lift ϱ I)) (m.F ((y' i).lift real38 I')))) β
  rw [L2F.mul2, topEqZero3, mul_zero, mul_zero, add_zero] at h
  refine le_of_eq_of_le ?_ h
  rw [lift19]
  refine congrArg (fun t:κ → m.M.F => jd v t β) ?_
  funext i
  rw [← m.topEqLift (hy i) (h₀.trans hLamBd3) (ch ϱ hLamBd3 i)]
  exact Indep.elimShiftEq (m.prod.pEqZero hd) (SMS.smsGt _) (SMS.smsGt _)
    ((m.stepTop I).smul (SMS.smsGt _) τ) (m.step19 (ch ϱ hLamBd3 i) ((hy i).lift (h₀.trans hLamBd3)))
    (m.step19 (ch' real38 hValueNonneg_57 i) ((hy' i).lift (h₀.trans hValueNonneg_57)))
/-- 用m.lift19控制L -/
theorem lLeLift {L:ℝ} (lim:Tendsto (fun ϱ => m.lift19 v y y' β I I' ϱ ϱ) atTop (𝓝 L)) {ϱ real38:ℝ}
    (hLamBd3:real75 ≤ ϱ) (hValueNonneg_57:real75 ≤ real38):L ≤ m.lift19 v y y' β I I' ϱ real38 := by
  refine le_of_tendsto lim ?_
  filter_upwards [eventually_ge_atTop ϱ, eventually_ge_atTop real38] with σ h h'
  refine (m.liftBd10 β hvAux hd hy hy' h₀ ch ch' hLamBd3 h (hValueNonneg_57.trans h')).trans ?_
  rw [lift17, m.lift17 v y]
  exact m.liftBd10 β hvAux hd.symm hy' hy h₀ ch' ch hValueNonneg_57 h' hLamBd3
/-- 化简证jd属于基数 -/
theorem liftIcc {L:ℝ} (lim:Tendsto (fun ϱ => m.lift19 v y y' β I I' ϱ ϱ) atTop (𝓝 L)) {ϱ:ℝ≥0}
    (hLamBd3:real75 ≤ ϱ) {η:ℝ} (B:SubSteps (m.unifEqRoot I) (m.unifEqRoot I') (m.top I) (m.top I') ϱ η) :
    jd v (fun i => (APF.RMA.box (B.G (m.F ((y i).lift ϱ I))) (B.G' (m.F ((y' i).lift ϱ I'))))) β ∈
      Set.Icc (L-2*(Fintype.card ρ*η)) (m.lift19 v y y' β I I' ϱ ϱ+2*(Fintype.card ρ*η)) := by
  have s := fun i => m.step19 (ch ϱ hLamBd3 i) ((hy i).lift ϱ.coe_nonneg)
  have s' := fun i => m.step19 (ch' ϱ hLamBd3 i) ((hy' i).lift ϱ.coe_nonneg)
  have up: ∀ σ:ℝ≥0, real75 ≤ ϱ+σ := fun σ => hLamBd3.trans (le_add_of_nonneg_right σ.coe_nonneg)
  refine ⟨B.lower hvAux _ _ β s s' (fun σ i => ?_) L fun τ σ => ?_, B.upper hvAux _ _ β s s'⟩
  · rw [m.topEqLift (hy' i) ϱ.coe_nonneg (ch' ϱ hLamBd3 i)]
    exact m.step19 (ch' _ (up σ) i) ((hy' i).lift (h₀.trans (up σ)))
  · simp only [fun i => m.topEqLift (hy i) ϱ.coe_nonneg (ch ϱ hLamBd3 i),
      fun i => m.topEqLift (hy' i) ϱ.coe_nonneg (ch' ϱ hLamBd3 i)]
    exact m.lLeLift β hvAux hd hy hy' h₀ ch ch' lim (up τ) (up σ)
end LocalObjects
variable {m} {ϱ:ℝ≥0} {η:ℝ} (B:SubSteps (m.unifEqRoot I) (m.unifEqRoot I') (m.top I) (m.top I') ϱ η)
open Classical in
/-- 按条件分段定义approx -/
def approx (x:PathP MAI):B.N.F :=
  if x = .zero then 0 else if x.IsFilOn I then B.G (m.F (x.lift ϱ I)) else B.G' (m.F (x.lift ϱ I'))
/-- 按定义得approx B .zero=0 -/
theorem approxEqZero:approx B .zero = 0 := ite_eq_left rfl
/-- 分类得Step5 B.𝒱 (approx B x) -/
theorem stepApprox2 (h:x.IsFilOn I) (hc:(x.lift ϱ I).IsNonnegativeFil):Step5 B.𝒱 (approx B x) := by
  rw [approx, ite_eq_left h]
  split_ifs
  exacts [.aevalIff B.closed, B.steps _ (m.step19 hc (h.lift ϱ.coe_nonneg))]
/-- 反证得Step5 B.sub60 (approx B x) -/
theorem stepApprox (hd:Disjoint I I') (h:x.IsFilOn I') (hc:(x.lift ϱ I').IsNonnegativeFil) :
    Step5 B.sub60 (approx B x) := by
  rw [approx]
  split_ifs with h₀ h₁
  exacts [.aevalIff B.closed', absurd (h₁.wEqZero5 h hd) h₀,
    B.steps' _ (m.step19 hc (h.lift ϱ.coe_nonneg))]
open Classical in
/-- 反证时用2*η控制距离 -/
theorem distLeMul35 (x:PathP MAI) :
    dist (approx B x) (APF.RMA.box (B.G (m.F ((if x.IsFilOn I then x else .zero).lift ϱ I))) (B.G' (m.F ((if x.IsFilOn I then .zero else x).lift ϱ I')))) ≤ 2*η := by
  have h₁ := B.small
  have h₂ := B.qNeAeval
  have h₃ := (valNN _).trans h₁
  rw [approx]
  split_ifs with h₀ h h
  · subst h₀
    have := distBd 0 0 (B.G (ϱ • m.top I)) (B.G' (ϱ • m.top I'))
    rw [boxEqTop, dist_comm 0 (B.G _), dist_comm 0 (B.G' _)] at this
    rw [aevalIffEqTop, aevalIffEqTop]
    exact this.trans (by rw [two_mul]; exact add_le_add h₁ h₂)
  · exact absurd (h₀ ▸ PathP.evalIff6) h
  · rw [aevalIffEqTop, dist4]; linarith
  · rw [aevalIffEqTop, boxMidEqL, dist4]; linarith
/-- 逐点核对Tendsto条件 -/
theorem AdmSr.tendstoGtApprox {J:ColFunct MAI} (hJA:m.AdmSr J) (hd:Disjoint I I')
    (B: ∀ n:ℕ, SubSteps (m.unifEqRoot I) (m.unifEqRoot I') (m.top I) (m.top I') n (1/(n+1)))
    {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s:FCS MAI ρ κ)
    (hs:s.IsAdmissible fun x => x.IsFilOn I ∨ x.IsFilOn I') :
    Tendsto (fun n => integratedColRank (approx (B n)) s) atTop (𝓝 (J s)) := by
  classical
  obtain ⟨v, x, β⟩ := s
  have hvAux:GsReal v := hs.2
  set y:κ → PathP MAI := fun i => if (x i).IsFilOn I then x i else .zero with hy₀
  set y':κ → PathP MAI := fun i => if (x i).IsFilOn I then .zero else x i with hDep10
  have hy: ∀ i, (y i).IsFilOn I := fun i => by
    simp only [hy₀]; split_ifs with h
    exacts [h, PathP.evalIff6]
  have hy': ∀ i, (y' i).IsFilOn I' := fun i => by
    simp only [hDep10]; split_ifs with h
    exacts [PathP.evalIff6, (hs.1 i).resolve_left h]
  have sum:(fun i => (y i).add (y' i)) = x := funext fun i => by
    simp only [hy₀, hDep10]; split_ifs
    exacts [PathP.aevalIffEqX _, (PathP.add_comm' _ _).trans (PathP.aevalIffEqX _)]
  have on:FCS.IsSuppOn ⟨v, x, β⟩ (I ∪ I') := fun i => sum ▸ (hy i).add (hy' i) hd
  obtain ⟨real75, hEventuallyAtTop⟩ := eventually_atTop.1 ((eventually_ge_atTop (0:ℝ)).and
    ((eventually_all.2 fun i => (hy i).atTopLift).and
      (eventually_all.2 fun i => (hy' i).atTopLift)))
  have h₀ := (hEventuallyAtTop real75 le_rfl).1
  have ch := fun ϱ h => (hEventuallyAtTop ϱ h).2.1
  have ch' := fun ϱ h => (hEventuallyAtTop ϱ h).2.2
  have lim:Tendsto (fun ϱ => m.lift19 v y y' β I I' ϱ ϱ) atTop (𝓝 (J ⟨v, x, β⟩)) := by
    refine (hJA ⟨v, x, β⟩ (I ∪ I') ⟨fun i => ⟨_, on i⟩, hvAux⟩ on).congr' ?_
    filter_upwards [eventually_ge_atTop real75] with ϱ hLamBd3
    rw [m.lift22 β hd hy hy' h₀ ch ch' hLamBd3, sum]
  have err:Tendsto (fun n:ℕ => 2*(Fintype.card ρ+Fintype.card κ:ℝ)*(1/(n+1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2*(Fintype.card ρ+Fintype.card κ:ℝ))
  have opTgt: ∀ n:ℕ, |integratedColRank (approx (B n)) ⟨v, x, β⟩-jd v (fun i => (APF.RMA.box ((B n).G (m.F ((y i).lift (n:ℝ≥0) I))) ((B n).G' (m.F ((y' i).lift (n:ℝ≥0) I'))))) β| ≤ Fintype.card κ*(2*(1/(n+1))) := fun n => by
    rw [diteEqLeftFintypeGt]
    refine (subLeDist8 (B n).mass hvAux _ _ β).trans ?_
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => distLeMul35 (B n) (x i)
  have largeAux: ∀ᶠ n:ℕ in atTop, real75 ≤ (n:ℝ≥0) := tendsto_natCast_atTop_atTop.eventually_ge_atTop real75
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using err.const_sub (J ⟨v, x, β⟩))
    (by simpa using (lim.comp tendsto_natCast_atTop_atTop).add err) ?_ ?_
  · filter_upwards [largeAux] with n hn
    have h₁ := (m.liftIcc β hvAux hd hy hy' h₀ ch ch' lim hn (B n)).1
    have h₂ := (abs_le.1 (opTgt n)).1
    simp only [one_div] at h₁ h₂
    linarith
  · filter_upwards [largeAux] with n hn
    have h₁ := (m.liftIcc β hvAux hd hy hy' h₀ ch ch' lim hn (B n)).2
    have h₂ := (abs_le.1 (opTgt n)).2
    simp only [one_div, NNReal.coe_natCast] at h₁ h₂
    linarith
end GsModel
end APF
end
end

/- P.M06140 -/
section
open Filter Topology
open scoped NNReal
noncomputable section
namespace APF
open RMA FMS
namespace GsModel
variable {m:GsModel MAI} {J:ColFunct MAI} {Δ:ℕ → ColFunct MAI} (hJA:m.AdmSr J) (h:GsAxioms PathP.FSF J Δ)
  {M:FMS.{0} ℚ} {F:PathP MAI → M.F} (r:RepresentsFn PathP.FSF J M F)
include hJA h r
/-- 将rank值化为rank S*rank T -/
theorem AdmSr.topMass {I I':Finset MAI} (hd:Disjoint I I') (hI:I.Nonempty) (hI':I'.Nonempty)
    {ι κ:Type} [Fintype ι] [Fintype κ] {S:M.Sub ι} {T:M.Sub κ} (hS:SMS.GeneratedBy (stepSubspsOn PathP.FSF F I) ι S)
    (hT:SMS.GeneratedBy (stepSubspsOn PathP.FSF F I') κ T):rank (M := M) (S.rectProd T) = rank S*rank T := by
  have B: ∀ n:ℕ, SubSteps (m.unifEqRoot I) (m.unifEqRoot I') (m.top I) (m.top I') n (1/(n+1)) := fun n =>
    (hCHl m.mass (m.prod.pEqZero hd) (SMS.smsGt _) (SMS.smsGt _) (m.stepTop I)
      (m.stepTop I') (m.topEqZero3 I) (m.topEqZero3 I') (m.topEqZero5 hI) (m.topEqZero5 hI') n (by positivity)).some
  let Q:PathP MAI → Prop := fun x => x.IsFilOn I ∨ x.IsFilOn I'
  have chain: ∀ {x:PathP MAI} {I₀}, x.IsFilOn I₀ → ∀ᶠ n:ℕ in atTop, (x.lift (n:ℝ≥0) I₀).IsNonnegativeFil :=
    fun hx => tendsto_natCast_atTop_atTop.eventually hx.atTopLift
  refine evalSubA (l := atTop) (U := fun n => sub62 Q (approx (B n))) (V := sub62 Q F)
    (r.tendstoGt8 evalIffMap h atTop Q (fun x hx => hx.elim (⟨I, ·⟩) (⟨I', ·⟩)) (.inl PathP.evalIff6)
      (fun n => (B n).N) (fun n => (B n).mass) (fun n => approx (B n)) (fun n => approxEqZero (B n))
      (hJA.tendstoGtApprox hd B))
    (fun n => (B n).closed) (fun n => (B n).closed') (fun n => (B n).indep)
    (p := fun a => a.1.1.IsFilOn I) (p' := fun a => a.1.1.IsFilOn I')
    (fun a ha => (chain ha).mono fun n hn => stepApprox2 (B n) ha hn a.2)
    (fun a ha => (chain ha).mono fun n hn => stepApprox (B n) hd ha hn a.2) (hS.mono ?_) (hT.mono ?_)
  · rintro _ ⟨x, a, -, hx, rfl⟩
    exact .gen ⟨⟨(⟨x, .inl hx⟩, a), hx⟩, rfl⟩
  · rintro _ ⟨x, a, -, hx, rfl⟩
    exact .gen ⟨⟨(⟨x, .inr hx⟩, a), hx⟩, rfl⟩
/-- 化简得IndepMultiply PathP.FSF F -/
theorem AdmSr.infNotFinset:IndepMultiply PathP.FSF F := by
  intro I I' hd ι κ _ _ S T hS hT
  have:Infinite MAI := inferInstanceAs (Infinite (ℕ × ℕ))
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (I ∪ I')
  obtain ⟨n', hn'⟩ := Infinite.exists_notMem_finset (insert n (I ∪ I'))
  have matEqPlace: ∀ (I:Finset MAI) (n:MAI), ∀ U ∈ stepSubspsOn PathP.FSF F I,
      SMS.GeneratedBy (stepSubspsOn PathP.FSF F (insert n I)) Unit U := by
    rintro I n _ ⟨x, a, hx, hI, rfl⟩
    exact .gen ⟨x, a, hx, hI.elimFin (Finset.subset_insert n I), rfl⟩
  refine hJA.topMass h r ?_ (Finset.insert_nonempty n I) (Finset.insert_nonempty n' I')
    (hS.mono (matEqPlace I n)) (hT.mono (matEqPlace I' n'))
  simp only [Finset.mem_insert, Finset.mem_union, not_or] at hn hn'
  simp [hd, hn.2, hn'.1, hn'.2.1]
end GsModel
end APF
end
end

/- P.M01402 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
namespace GsModel
variable {m:GsModel MAI} {J:ColFunct MAI} {Δ:ℕ → ColFunct MAI} (hJA:m.AdmSr J) (h:GsAxioms PathP.FSF J Δ)
  {M:FMS.{0} ℚ} {F:PathP MAI → M.F} (r:RepresentsFn PathP.FSF J M F)
include hJA h r
/-- 推出IndepMultiply PathP.FSF F -/
theorem AdmSr.inlMemInr:IndepMultiply PathP.FSF F := hJA.infNotFinset h r
end GsModel
end APF
end
end

/- P.M42833 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
/-- RepresentedModel非空 -/
theorem GsModel.nonempseed (m:GsModel MAI):Nonempty RepresentedModel :=
  let ⟨J, Δ, hJA, h⟩ := m.exAtTopTendsto
  let ⟨M, F, r, gen⟩ := h.idealBd2 evalIffMap
  ⟨⟨J, Δ, M, F, h, r, gen, hJA.inlMemInr h r, hJA.add h r, AdmSr.lift h r, hJA.dist24 h r⟩⟩
end APF
end
end

/- P.M02596 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
/-- 要求中心极限中核对f的等式 -/
def MatFn (f:ColFunct MAI):Prop :=
  ∀ {m:ℕ} (c:BlockCopies m) {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v:Matrix ρ κ ℤ)
    (x:κ → Fin m → PathP MAI) (β:κ → ℝ), GsReal v → (∀ i j, (x i j).IsFilOn (c.I j)) →
    f ⟨v, fun i => c.pow (x i), β⟩ = f ⟨v, fun i => PathP.listSum (List.ofFn (x i)), β⟩
/-- PowModel含normal等字段 -/
structure PowModel extends RepresentedModel where
  normal: ∀ x x':PathP MAI, x.FSF → x'.FSF → ∃ p q r, ∀ a b,
    FMS.rank (M := M) ((F x).step a ⊓ (F x').step b) = bivariateTail p q r a b
  powerInvariant_J:MatFn J
  powerInvariant_prime: ∀ ℓ, ℓ.Prime → MatFn (Δ ℓ)
namespace RepresentedModel
variable (P:RepresentedModel) (W:ℕ → PosMoveAddD) (𝒰:Ultrafilter ℕ)
/-- 定义AdmTendsto -/
def AdmTendsto (J:ColFunct MAI) (Δ:ℕ → ColFunct MAI):Prop :=
  ∀ {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s:FCS MAI ρ κ), s.IsAdmissible PathP.FSF →
    Tendsto (fun i => P.J (s.mapLabels (W i).mat44)) 𝒰 (𝓝 (J s)) ∧
      ∀ ℓ:ℕ, ℓ.Prime → Tendsto (fun i => P.Δ ℓ (s.mapLabels (W i).mat44)) 𝒰 (𝓝 (Δ ℓ s))
end RepresentedModel
end APF
end
end

/- P.M11166 -/
section
open MeasureTheory Filter Topology Set
open scoped BigOperators
noncomputable section
namespace APF.AntitoneIoi
open RMA CAT0
section IsCMCond
variable {N:Type} [CoordAlph N] {Q:PathP N → Prop} {f:ColFunct N} {x x':PathP N}
/-- 分情形证明adm5 -/
theorem adm5 (hx:Q x) (hx':Q x') (ϑ:ℝ):(FCS.twoTest x x' ϑ).IsAdmissible Q :=
  ⟨fun b => by cases b; exacts [hx, hx'], fun _ => ⟨true, fun _ => rfl⟩⟩
/-- 用外延性，将f化为和 -/
theorem add245 (h:ColumnAxioms Q f) (hx:Q x) (hx':Q x') (ϑ:ℝ) :
    f (FCS.twoTest x x' ϑ) = ϑ+f (FCS.twoTest x' x (-ϑ)) := by
  have le: ∀ {x x':PathP N}, Q x → Q x' → ∀ ϑ, f (FCS.twoTest x x' ϑ) ≤ ϑ+f (FCS.twoTest x' x (-ϑ)) :=
    fun {x x'} hx hx' ϑ => by
      have hvAux := adm5 hx' hx (-ϑ)
      have raise := h.raise _ ϑ hvAux
      rw [Fintype.card_unit, Nat.cast_one, one_mul, add_comm] at raise
      rw [← raise]
      refine h.mono _ _ 1 1 (Matrix.of fun b b' => if b = b' then 0 else 1) ⟨hvAux.1, hvAux.2⟩ (adm5 hx hx' ϑ)
        (Matrix.one_mul 1) (Matrix.one_mul 1) ?_ ?_
      · ext _ b
        rw [Matrix.one_mul, Matrix.mul_apply]
        cases b <;> simp [FCS.twoTest, FCS.withShifts]
      · rintro (_ | _) (_ | _) <;> simp [FCS.twoTest, FCS.withShifts]
  have back := le hx' hx (-ϑ)
  rw [neg_neg] at back
  linarith [le hx hx' ϑ]
variable (f x x') in
/-- 用和定义completionE -/
def completionE (ϑ:ℝ):ℝ := (f (FCS.twoTest x x' ϑ)-ϑ)+(f (FCS.twoTest x' x ϑ)-ϑ)
/-- 逐点证completionE的对称性 -/
theorem completion13:completionE f x x' = completionE f x' x := funext fun _ => add_comm _ _
/-- 逐点核对completionE的等式 -/
theorem completion9 (h:ColumnAxioms Q f) (hx:Q x) (hx':Q x') {g:Equiv.Perm (SampSpace N)} (hg:IsRenaming g) :
    completionE f (x.move g) (x'.move g) = completionE f x x' := by
  have e: ∀ {x x':PathP N}, Q x → Q x' → ∀ ϑ, f (FCS.twoTest (x.move g) (x'.move g) ϑ) = f (FCS.twoTest x x' ϑ) :=
    fun hx hx' ϑ => by
      rw [← h.move _ g (adm5 hx hx' ϑ) hg]
      simp only [FCS.twoTest, FCS.mapLabels, apply_ite (PathP.move g)]
  funext ϑ
  rw [completionE, e hx hx', e hx' hx, completionE]
/-- 逐点核对completionE的等式 -/
theorem completion2 (h:ColumnAxioms Q f) (hx:Q x) (hx':Q x') {I I':Finset N} (hI:x.IsFilOn I) (hI':x'.IsFilOn I)
    {w:PathP N} (hw:Q w) (hw':w.IsFilOn I') (hd:Disjoint I I'):completionE f (x.add w) (x'.add w) = completionE f x x' := by
  have e: ∀ {x x':PathP N}, Q x → Q x' → x.IsFilOn I → x'.IsFilOn I → ∀ ϑ,
      f (FCS.twoTest (x.add w) (x'.add w) ϑ) = f (FCS.twoTest x x' ϑ) := fun hx hx' hI hI' ϑ => by
    rw [← h.context _ I I' w (adm5 hx hx' ϑ) (fun b => by cases b; exacts [hI, hI']) hw hw' hd]
    simp only [FCS.twoTest, FCS.mapLabels, apply_ite fun y:PathP N => y.add w]
  funext ϑ
  rw [completionE, e hx hx' hI hI', e hx' hx hI' hI, completionE]
variable [DecidableEq N]
omit [DecidableEq N] in
/-- 将L2Pt.shiftedRank化为差 -/
theorem max2 (R:ClZero Q f) (h:ColumnAxioms Q f) (hx:Q x) (hx':Q x') {n n':R.T.X} (hn:n.pt.1 = R.U x)
    (hn':n'.pt.1 = R.U x') (ϑ:ℝ):L2Pt.shiftedRank n n' ϑ = f (FCS.twoTest x x' ϑ)-ϑ := by
  have shift:(ShiftLat.shift ϑ n'.pt).1 = R.T.scale (-ϑ) n'.pt.1 := by
    rw [R.T.scale_eq_shift_neg, neg_neg]
    rfl
  have idx := CSys.comapNeEqInt n.pt.2 (n.pt ⊓ ShiftLat.shift ϑ n'.pt).2
  rw [CSys.comapNe, Sublattice.coe_inf, R.T.rel_inf, R.T.rel_eq_zero_of_le inf_le_left, ENNReal.toReal_zero, sub_zero] at idx
  rw [← R.relEqReal9 hx hx' h, ← hn, ← hn', ← shift, idx]
  rfl
omit [DecidableEq N] in
/-- 逐点，把completionE化为和 -/
theorem completionEqAdd (R:ClZero Q f) (h:ColumnAxioms Q f) (hx:Q x) (hx':Q x') {n n':R.T.X} (hn:n.pt.1 = R.U x)
    (hn':n'.pt.1 = R.U x'):completionE f x x' = fun ϑ => L2Pt.shiftedRank n n' ϑ+L2Pt.shiftedRank n' n ϑ :=
  funext fun ϑ => by rw [max2 R h hx hx' hn hn', max2 R h hx' hx hn' hn, completionE]
end IsCMCond
section MonotoneIsLat
variable {L:Type*} [Lattice L] [ShiftLat L] (F G:L2Pt L)
/-- 推出0≤L2Pt.shiftedRank F G r -/
theorem valNonneg34 (r:ℝ):0 ≤ L2Pt.shiftedRank F G r := RLat.relNonneg _ _
/-- L2Pt.shiftedRank反单调 -/
theorem antitone3:Antitone (L2Pt.shiftedRank F G) := fun _ _ h => RLat.relBd _ (G.monotoneGtShift h)
/-- 以积分表示距离平方 -/
theorem distEqIoi4:dist F G^2 = 2 * ∫ r in Ioi (0:ℝ), (L2Pt.shiftedRank F G r+L2Pt.shiftedRank G F r) :=
  Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg fun r => add_nonneg (valNonneg34 F G r) (valNonneg34 G F r)))
end MonotoneIsLat
section Cube
variable {q:ℕ} {I:Finset MAI} {x:Bool → PathP MAI}
variable (x) in
/-- 由PathP.mprA构造expE -/
abbrev expE (A:Finset (Fin q)) (s:Fin q → Bool):PathP MAI := PathP.mprA A fun i => (x (s i)).mvPIffEval2 i
variable (I) in
/-- 由A.biUnion构造detGtBlocks -/
def detGtBlocks (A:Finset (Fin q)):Finset MAI := A.biUnion fun i => I.image (MAI.supId i)
/-- 由disjoint_left推得disjointIm2 -/
private theorem disjointIm2 {i j:Fin q} (h:i ≠ j):Disjoint (I.image (MAI.supId i)) (I.image (MAI.supId j)) := by
  simp only [Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨n, -, rfl⟩ ⟨n', -, e⟩
  exact h (Fin.ext (MAI.supIff e).1).symm
/-- 验证disjointIm3 -/
theorem disjointIm3 {A:Finset (Fin q)} {i:Fin q} (h:i ∉ A) :
    Disjoint (I.image (MAI.supId i)) (detGtBlocks I A) :=
  (Finset.disjoint_biUnion_right _ _ _).2 fun _ hj => disjointIm2 fun e => h (e ▸ hj)
/-- 将expE化为和 -/
theorem exp17 (A:Finset (Fin q)) (i:Fin q) (s:Fin q → Bool) :
    expE x (insert i A) s = ((x (s i)).mvPIffEval2 i).add (expE x A s) := PathP.insertE A i _
/-- 逐点证核对update对expE的影响 -/
theorem exp11 {A:Finset (Fin q)} {i:Fin q} (h:i ∉ A) (s:Fin q → Bool) (b:Bool) :
    expE x A (Function.update s i b) = expE x A s := by
  have e: ∀ t, ∀ j ∈ A, (x (Function.update s i b j)).mvPIffEval2 j t = (x (s j)).mvPIffEval2 j t := fun t j hj => by
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hj h)]
  funext t
  simp only [expE, PathP.mprA, Finset.sup_congr rfl (e t), Finset.inf_congr rfl (e t)]
variable (hx: ∀ b, (x b).IsFilOn I)
include hx
/-- 核验中心极限中的expE -/
theorem exp79 (A:Finset (Fin q)) (s:Fin q → Bool):(expE x A s).IsFilOn (detGtBlocks I A) :=
  PathP.biUnionA A _ _ (fun _ _ => (hx _).mvPIffEval2 _) fun _ _ _ _ => disjointIm2
variable {f:ColFunct MAI} (h:ColumnAxioms PathP.FSF f)
include h
/-- 分情形核对completionE的等式 -/
theorem completion10 (c:ℕ) (b:Bool):completionE f ((x b).mvPIffEval2 c) ((x !b).mvPIffEval2 c) = completionE f (x true) (x false) := by
  obtain ⟨g, -, -, hg⟩ := move5 c I
  rw [hg _ (hx _), hg _ (hx _), completion9 h ⟨I, hx _⟩ ⟨I, hx _⟩ g.2]
  cases b
  exacts [completion13, rfl]
/-- 改写核对completionE的等式 -/
theorem completion11 (s:Fin q → Bool) (i:Fin q) :
    completionE f (expE x Finset.univ s) (expE x Finset.univ (Function.update s i !s i)) = completionE f (x true) (x false) := by
  have out := Finset.notMem_erase i Finset.univ
  rw [← Finset.insert_erase (Finset.mem_univ i), exp17, exp17, exp11 out, Function.update_self,
    completion2 h ⟨_, (hx _).mvPIffEval2 _⟩ ⟨_, (hx _).mvPIffEval2 _⟩ ((hx _).mvPIffEval2 _) ((hx _).mvPIffEval2 _) ⟨_, exp79 hx _ s⟩
      (exp79 hx _ s) (disjointIm3 out), completion10 hx h]
end Cube
section Zero
variable (Z:PowModel) {x x':PathP MAI}
/-- 将Z.J化为和 -/
theorem dist98 (hx:x.FSF) (hx':x'.FSF) (ϑ:ℝ) :
    Z.J (FCS.twoTest x x' ϑ) = ϑ+gsPosPart (dist (Z.F x) (Z.F x')) ϑ := by
  obtain ⟨p, q, r, h⟩ := Z.normal x x' hx hx'
  have law:L2F.rankMeas (Z.F x) (Z.F x') = mes5 p q r :=
    L2F.mesE _ _ fun a b => (real2 p q r a b).trans (h a b).symm
  rw [Z.rep.withLpE Z.model hx hx', law, maxE6]
  rw [L2F.distsub, law, intEqPow]
/-- 把completionE化为乘2的积 -/
theorem completionEqDist (hx:x.FSF) (hx':x'.FSF) :
    completionE Z.J x x' = fun ϑ => 2*gsPosPart (dist (Z.F x) (Z.F x')) ϑ := by
  funext ϑ
  rw [completionE, dist98 Z hx hx', dist98 Z hx' hx, dist_comm (Z.F x')]
  ring
/-- 按定义，把幂化为和 -/
theorem dist86 {I I':Finset MAI} {y y':PathP MAI} (hx:x.IsFilOn I) (hx':x'.IsFilOn I) (hy:y.IsFilOn I')
    (hy':y'.IsFilOn I') (hd:Disjoint I I'):dist (Z.F (x.add y)) (Z.F (x'.add y'))^2 =
      dist (Z.F x) (Z.F x')^2+dist (Z.F y) (Z.F y')^2 := by
  have step: ∀ {A:Finset MAI} {z:PathP MAI}, z.IsFilOn A → ∀ a,
      SMS.GeneratedBy (stepSubspsOn PathP.FSF Z.F A) Unit ((Z.F z).step a) := fun hz a => .gen ⟨_, a, ⟨_, hz⟩, hz, rfl⟩
  rw [Z.add _ _ _ _ hx hy hd, Z.add _ _ _ _ hx' hy' hd]
  exact FMS.Indep.dist29 (Z.prod.pEqZero hd) (SMS.smsGt _) (SMS.smsGt _) Z.rep.mass (step hx) (step hy)
    (step hx') (step hy') ((Z.rep.addEqRange evalIffMap Z.model ⟨I, hx⟩).1.trans
      (Z.rep.addEqRange evalIffMap Z.model ⟨I, hx'⟩).1.symm)
/-- 中心极限中积可积 -/
theorem intOnEqIoi3 (hx:x.FSF) (hx':x'.FSF):IntegrableOn (completionE Z.J x x') (Ioi 0) ∧
    dist (Z.F x) (Z.F x')^2 = 2 * ∫ ϑ in Ioi 0, completionE Z.J x x' ϑ := Z.rep.intIoi Z.model hx hx'
/-- 对A归纳，将距离展开为积 -/
theorem distEqCard {q:ℕ} {I:Finset MAI} {x:Bool → PathP MAI} (hx: ∀ b, (x b).IsFilOn I) (A:Finset (Fin q))
    (s:Fin q → Bool):dist (Z.F (expE x A s)) (Z.F (expE x A fun i => !s i))^2 =
      A.card*dist (Z.F (x true)) (Z.F (x false))^2 := by
  induction A using Finset.induction_on with
  | empty => simp [expE, PathP.emptyEqEvalIff]
  | insert i A hi ih =>
    rw [exp17, exp17, dist86 Z ((hx _).mvPIffEval2 _) ((hx _).mvPIffEval2 _) (exp79 hx _ _) (exp79 hx _ _)
      (disjointIm3 hi), ih, (intOnEqIoi3 Z ⟨_, (hx _).mvPIffEval2 _⟩ ⟨_, (hx _).mvPIffEval2 _⟩).2,
      completion10 hx Z.model.colFun, ← (intOnEqIoi3 Z ⟨_, hx _⟩ ⟨_, hx _⟩).2, Finset.card_insert_of_notMem hi]
    push_cast
    ring
end Zero
section Prime
variable (Z:PowModel) {ℓ:ℕ} (hℓ:ℓ.Prime) {x x':PathP MAI}
include hℓ
/-- 用C控制对数 -/
theorem logLeC2 {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s:FCS MAI ρ κ}
    (hs:s.IsAdmissible PathP.FSF) {C:ℝ} (hC: ∀ sh w, IsRowAllocation s.v sh w → logEntropy s.v w ≤ C) :
    Real.log ℓ*(Z.J s-Z.Δ ℓ s) ≤ C := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨sh, w, -, hw, le⟩ := Z.model.primeDefectAxioms.star s hs {ℓ} (by simpa using hℓ) ε hε
  rw [Finset.sum_singleton] at le
  exact le.trans (add_le_add (hC sh w hw) le_rfl)
/-- 用completionE控制差 -/
theorem completionBd2 (hx:x.FSF) (hx':x'.FSF) (ϑ:ℝ):completionE Z.J x x' ϑ-2 ≤ completionE (Z.Δ ℓ) x x' ϑ := by
  have one: ∀ {x x':PathP MAI}, x.FSF → x'.FSF → Z.J (FCS.twoTest x x' ϑ)-Z.Δ ℓ (FCS.twoTest x x' ϑ) ≤ 1 :=
    fun hx hx' => by
      have two:(2:ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
      refine le_of_mul_le_mul_left ?_ (Real.log_pos (one_lt_two.trans_le two))
      rw [mul_one]
      exact (logLeC2 Z hℓ (adm5 hx hx' ϑ) fun _ _ => logBd219).trans (Real.log_le_log two_pos two)
  rw [completionE, completionE]
  linarith [one hx hx', one hx' hx]
variable (R:ClZero PathP.FSF (Z.Δ ℓ))
include R
/-- 选取函数n满足IntegrableOn -/
theorem intOnEqIoi2: ∃ n:{x:PathP MAI // x.FSF} → R.T.X, ∀ x x', IntegrableOn (completionE (Z.Δ ℓ) x.1 x'.1) (Ioi 0) ∧
    Antitone (completionE (Z.Δ ℓ) x.1 x'.1) ∧ (∀ ϑ, 0 ≤ completionE (Z.Δ ℓ) x.1 x'.1 ϑ) ∧
      dist (n x) (n x')^2 = 2 * ∫ ϑ in Ioi 0, completionE (Z.Δ ℓ) x.1 x'.1 ϑ := by
  have hf := Z.model.letIBGt hℓ
  choose n hn _ using fun x:{x:PathP MAI // x.FSF} => R.cNe evalIffMap Z.model hf x.2
  refine ⟨n, fun x x' => ?_⟩
  rw [completionEqAdd R hf.bGt x.2 x'.2 (hn x) (hn x')]
  exact ⟨(L2Pt.intOnIoi _ _).add (L2Pt.intOnIoi _ _), (antitone3 _ _).add (antitone3 _ _),
    fun _ => add_nonneg (valNonneg34 _ _ _) (valNonneg34 _ _ _), distEqIoi4 _ _⟩
/-- 由sq_eq_sq₀推得ioiBd6 -/
theorem ioiBd6 {I:Finset MAI} {x:Bool → PathP MAI} (hx: ∀ b, (x b).IsFilOn I) :
    ∫ ϑ in Ioi 0, completionE Z.J (x true) (x false) ϑ ≤ ∫ ϑ in Ioi 0, completionE (Z.Δ ℓ) (x true) (x false) ϑ := by
  obtain ⟨n, hn⟩ := intOnEqIoi2 Z hℓ R
  have plus: ∀ b, (x b).FSF := fun b => ⟨I, hx b⟩
  refine ioiLeA (intOnEqIoi3 Z (plus _) (plus _)).1 fun k hk ξ hξ => ?_
  have pos:(0:ℝ) < k := Nat.cast_pos.2 hk
  let y:(Fin (k^2) → Bool) → {x:PathP MAI // x.FSF} :=
    fun s => ⟨expE x Finset.univ s, _, exp79 hx _ s⟩
  have diag: ∀ s, 2*((k:ℝ)^2*(∫ t in (0:ℝ)..ξ, completionE Z.J (x true) (x false) t)-2*k*ξ) ≤
      dist (n (y s)) (n (y fun i => !s i))^2 := fun s => by
    obtain ⟨int, -, nonneg, e⟩ := hn (y s) (y fun i => !s i)
    have dist:dist (Z.F (y s)) (Z.F (y fun i => !s i)) = k*dist (Z.F (x true)) (Z.F (x false)) := by
      rw [← sq_eq_sq₀ dist_nonneg (by positivity), distEqCard Z hx, mul_pow]
      simp
    rw [e]
    refine mul_le_mul_of_nonneg_left (intLeIoi ?_ int nonneg pos hξ fun t => ?_) zero_le_two
    · exact completionEqDist Z (plus _) (plus _) ▸ (cont20 _).const_mul 2
    · refine le_of_eq_of_le ?_ (completionBd2 Z hℓ (y s).2 (y _).2 _)
      simp only [completionEqDist Z (plus _) (plus _), completionEqDist Z (y _).2 (y _).2, dist, mul184 pos.le]
      ring
  have edge: ∀ s i, dist (n (y s)) (n (y (Function.update s i !s i)))^2 =
      2 * ∫ ϑ in Ioi 0, completionE (Z.Δ ℓ) (x true) (x false) ϑ := fun s i => by
    rw [(hn _ _).2.2.2, completion11 hx (Z.model.primeDefectAxioms.colFun ℓ hℓ)]
  have expE := (Finset.sum_le_sum fun s _ => diag s).trans (distBd119 (k^2) fun s => n (y s))
  simp only [edge, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at expE
  linarith [le_of_mul_le_mul_left expE (Nat.cast_pos.2 Fintype.card_pos)]
set_option maxHeartbeats 600000 in
/-- 线性组合，把Z.Δ化为Z.J -/
theorem hxModelEq (hx:x.FSF) (hx':x'.FSF) {ϑ:ℝ} (hValuePos_4:0 ≤ ϑ) :
    Z.Δ ℓ (FCS.twoTest x x' ϑ) = Z.J (FCS.twoTest x x' ϑ) := by
  have le: ∀ {x x':PathP MAI}, x.FSF → x'.FSF → ∀ ϑ, Z.Δ ℓ (FCS.twoTest x x' ϑ) ≤ Z.J (FCS.twoTest x x' ϑ) :=
    fun hx hx' ϑ => Z.model.primeDefectAxioms.le ℓ hℓ _ (adm5 hx hx' ϑ)
  obtain ⟨I, hI⟩ := PathP.polyNeNum (fun b => bif b then x else x') fun b => by cases b; exacts [hx', hx]
  obtain ⟨n, hn⟩ := intOnEqIoi2 Z hℓ R
  obtain ⟨int, anti, -⟩ := hn ⟨x, hx⟩ ⟨x', hx'⟩
  have e := volumeRestrictEq int (intOnEqIoi3 Z hx hx').1
    (fun t => add_le_add (sub_le_sub_right (le hx hx' t) t) (sub_le_sub_right (le hx' hx t) t))
    (ioiBd6 Z hℓ R hI) anti (completionEqDist Z hx hx' ▸ (cont20 _).const_mul 2) hValuePos_4
  rw [completionE, completionE] at e
  linarith [le hx hx' ϑ, le hx' hx ϑ]
end Prime
end APF.AntitoneIoi
end
end

/- P.M16148 -/
section
open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace L2F
variable {L:Type*} [CRL L]
/-- 验证总测度等于一 -/
theorem isProbMeasAux4 (hm:totalRank L = 1) (x y:L2F L):IsProbabilityMeasure (rankMeas x y) :=
  isProbabilityMeasure_iff_real.2 (by rw [mesId5, hm])
/-- 证明rankMeas与数乘相容 -/
theorem posNNRealGt {t:ℝ≥0} (ht:t ≠ 0) (x y:L2F L) :
    rankMeas (t • x) (t • y) = (rankMeas x y).map fun z => (t:ℝ) • z :=
  mesE _ _ fun a b => by
    have pos:(0:ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), stepBd ht, stepBd ht,
      ← jointIci]
    congr 1
    ext z
    simp only [mem_preimage, mem_prod, mem_Ici, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_le_iff₀' pos]
/-- 把rankMeas化为Measure.dirac -/
theorem mes30 (hm:totalRank L = 1):rankMeas (0:L2F L) 0 = Measure.dirac 0 :=
  mesE _ _ fun a b => by
    rw [Measure.real, Measure.dirac_apply' _ (measurableSet_Ici.prod measurableSet_Ici), stepEqBot, stepEqBot]
    by_cases ha:a ≤ 0 <;> by_cases hb:b ≤ 0 <;>
      simp [indicator, ha, hb, CRL.val_bot, Prod.le_def, ← hm, totalRank]
end L2F
namespace RepresentedModel
variable (P:RepresentedModel) {I:Finset MAI} {x x':PathP MAI}
/-- 验证L2F.rankMeas总测度为一 -/
instance (x x':PathP MAI):IsProbabilityMeasure (L2F.rankMeas (P.F x) (P.F x')) :=
  L2F.isProbMeasAux4 (L := P.M.Sub Unit) P.rep.mass _ _
/-- 改写核对L2F.rankMeas的等式 -/
theorem move30 (hx:x.FSF) (hx':x'.FSF) (g:renamingGroup MAI) :
    L2F.rankMeas (P.F (x.move g.1)) (P.F (x'.move g.1)) = L2F.rankMeas (P.F x) (P.F x') := by
  obtain ⟨act, logAbs, step⟩ := P.rep.subEqApp evalIffMap P.model P.gen
  refine L2F.mesE _ _ fun a b => ?_
  rw [L2F.jointIci, ← step g x a hx, ← step g x' b hx']
  exact (logAbs g Unit _).symm.trans (congrArg FMS.rank ((act.hom g).appE _ _))
/-- 将L2F.rankMeas化为数乘 -/
theorem evalIff21 (hx:x.IsFilOn I) (hx':x'.IsFilOn I) (c:ℕ) {w:ℝ} (hw:0 < w) :
    L2F.rankMeas (P.F ((x.mvPIffEval2 c).dilate w)) (P.F ((x'.mvPIffEval2 c).dilate w)) =
      (L2F.rankMeas (P.F x) (P.F x')).map fun z => w • z := by
  lift w to ℝ≥0 using hw.le
  have ne:w ≠ 0 := (NNReal.coe_pos.1 hw).ne'
  obtain ⟨g, -, -, hg⟩ := move5 c I
  rw [P.rep.evalIffEqRoots evalIffMap P.model ⟨_, hx.mvPIffEval2 c⟩ ne, P.rep.evalIffEqRoots evalIffMap P.model ⟨_, hx'.mvPIffEval2 c⟩ ne,
    L2F.posNNRealGt ne, hg x hx, hg x' hx', P.move30 ⟨I, hx⟩ ⟨I, hx'⟩]
/-- 按定义，将L2F.rankMeas化为和 -/
theorem prod67 {I':Finset MAI} {y y':PathP MAI} (hx:x.IsFilOn I) (hx':x'.IsFilOn I) (hy:y.IsFilOn I')
    (hy':y'.IsFilOn I') (hd:Disjoint I I'):L2F.rankMeas (P.F (x.add y)) (P.F (x'.add y')) =
      ((L2F.rankMeas (P.F x) (P.F x')).prod (L2F.rankMeas (P.F y) (P.F y'))).map fun p => p.1+p.2 := by
  have step: ∀ {A:Finset MAI} {z:PathP MAI}, z.IsFilOn A → ∀ a,
      SMS.GeneratedBy (stepSubspsOn PathP.FSF P.F A) Unit ((P.F z).step a) := fun hz a => .gen ⟨_, a, ⟨_, hz⟩, hz, rfl⟩
  rw [P.add _ _ _ _ hx hy hd, P.add _ _ _ _ hx' hy' hd]
  exact FMS.Indep.prod7 (P.prod.pEqZero hd) (SMS.smsGt _) (SMS.smsGt _) (step hx) (step hy)
    (step hx') (step hy')
/-- 将L2F.rankMeas化为数乘 -/
theorem evalIffEqMes (hx:x.IsFilOn I) (hx':x'.IsFilOn I) {J:Type} [Fintype J] [DecidableEq J] {c:J → ℕ}
    (hc:Function.Injective c) {w:J → ℝ} (hw: ∀ k, 0 < w k) (s:Finset J) :
    L2F.rankMeas (P.F (PathP.mprA s fun k => (x.mvPIffEval2 (c k)).dilate (w k)))
        (P.F (PathP.mprA s fun k => (x'.mvPIffEval2 (c k)).dilate (w k))) =
      (Measure.pi fun _:J => L2F.rankMeas (P.F x) (P.F x')).map fun ω => ∑ k ∈ s, w k • ω k := by
  have disjointSpan: ∀ {k k'}, k ≠ k' → Disjoint (I.image (MAI.supId (c k))) (I.image (MAI.supId (c k'))) := fun ne => by
    simp only [Finset.disjoint_left, Finset.mem_image]
    rintro _ ⟨n, -, rfl⟩ ⟨n', -, e⟩
    exact ne (hc (MAI.supIff e).1).symm
  have on: ∀ {z:PathP MAI}, z.IsFilOn I → ∀ s:Finset J, (PathP.mprA s fun k => (z.mvPIffEval2 (c k)).dilate (w k)).IsFilOn
      (s.biUnion fun k => I.image (MAI.supId (c k))) := fun hz s =>
    PathP.biUnionA s _ _ (fun k _ => (hz.mvPIffEval2 _).evalIff (hw k)) fun _ _ _ _ ne => disjointSpan ne
  induction s using Finset.induction_on with
  | empty =>
    rw [PathP.emptyEqEvalIff, PathP.emptyEqEvalIff, P.rep.zero,
      L2F.mes30 (L := P.M.Sub Unit) P.rep.mass]
    simp
  | insert k s hk ih =>
    rw [PathP.insertE, PathP.insertE, mesEqProd _ w hk, ← ih, ← P.evalIff21 hx hx' (c k) (hw k)]
    exact P.prod67 ((hx.mvPIffEval2 _).evalIff (hw k)) ((hx'.mvPIffEval2 _).evalIff (hw k)) (on hx s) (on hx' s)
      ((Finset.disjoint_biUnion_right _ _ _).2 fun k' hk' => disjointSpan fun e => hk (e ▸ hk'))
end RepresentedModel
/-- 逐点，把W.mat44 x化为PathP.mprA -/
theorem PosMoveAddD.matEqUniv3 (W:PosMoveAddD) (x:PathP MAI) :
    W.mat44 x = PathP.mprA Finset.univ fun c:W.s => (x.mvPIffEval2 c).dilate (W.w c) := by
  funext t
  simp only [PosMoveAddD.mat44, PathP.mprA, Finset.univ_eq_attach]
  rw [Finset.sup_attach W.s fun c => (x.mvPIffEval2 c).dilate (W.w c) t,
    Finset.inf_attach W.s fun c => (x.mvPIffEval2 c).dilate (W.w c) t]
end APF
end
end
