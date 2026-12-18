import Conjectures.Goldbach.AlreadRationalRadical.DyadicSamples
import Conjectures.Goldbach.AlreadRationalRadical.TensorApproximationSize
import Conjectures.Goldbach.AlreadRationalRadical.TaggedBlockRanks

/-! 将参数化子模的相对秩写成指数加权积分，并研究有限坐标的分组。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M58792 -/
section
noncomputable section
namespace APF.PairwiseSigma
/-- 用ω'刻画coordPart I ω ω' -/
private theorem valBdIff {I:Finset MAI} {ω ω':SampSpace MAI}:coordPart I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall
/-- 用量化式刻画outsidePartL -/
private theorem iffElim {I:Finset MAI} {ω ω':SampSpace MAI}:outsidePartL I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall
/-- 要求NullH含hMoveE等字段 -/
structure NullH (g:Equiv.Perm (SampSpace MAI)) (I B:Finset MAI):Prop where
  atTopAlgebraMap:(coordPart I).move g = coordPart B
  hMoveE:(outsidePartL I).move g = outsidePartL B
namespace NullH
variable {g g':Equiv.Perm (SampSpace MAI)} {I B B':Finset MAI}
/-- 改写得NullH (g'*g) I B' -/
theorem mul (h':NullH g' B B') (h:NullH g I B):NullH (g'*g) I B' :=
  ⟨by rw [SampPart.move_mul, h.atTopAlgebraMap, h'.atTopAlgebraMap], by rw [SampPart.move_mul, h.hMoveE, h'.hMoveE]⟩
/-- 改写得NullH g⁻¹ B I -/
theorem fderivE (h:NullH g I B):NullH g⁻¹ B I :=
  ⟨by rw [← h.atTopAlgebraMap, ← SampPart.move_mul, inv_mul_cancel, SampPart.tag3],
    by rw [← h.hMoveE, ← SampPart.move_mul, inv_mul_cancel, SampPart.tag3]⟩
/-- 推出(x.move g).IsFilOn B -/
theorem moveA (h:NullH g I B) {x:PathP MAI} (hx:x.IsFilOn I):(x.move g).IsFilOn B := hx.move h.atTopAlgebraMap h.hMoveE
/-- 用ω'刻画量化式 -/
theorem coeffIff11 (h:NullH g I B) {ω ω':SampSpace MAI} :
    (∀ n ∈ B, g ω n = g ω' n) ↔ ∀ n ∈ I, ω n = ω' n := by
  rw [← valBdIff, ← valBdIff, ← h.atTopAlgebraMap]
  change coordPart I (g.symm (g ω)) (g.symm (g ω')) ↔ _
  rw [g.symm_apply_apply, g.symm_apply_apply]
end NullH
section Swap
variable {u:Equiv.Perm (SampSpace MAI)} {B B':Finset MAI}
/-- 按条件分段定义imInvFun -/
private def imInvFun (u:Equiv.Perm (SampSpace MAI)) (B B':Finset MAI) (ω:SampSpace MAI):SampSpace MAI :=
  fun n => if n ∈ B' then u ω n else if n ∈ B then u⁻¹ ω n else ω n
/-- 推出imInvFun u B B' ω n=u ω n -/
private theorem iteEqLeftEq2 {n:MAI} (hn:n ∈ B') (ω:SampSpace MAI):imInvFun u B B' ω n = u ω n :=
  ite_eq_left hn
/-- 将imInvFun值化为u⁻¹ ω n -/
private theorem iteEqRightLeftEq (hd:Disjoint B B') {n:MAI} (hn:n ∈ B) (ω:SampSpace MAI) :
    imInvFun u B B' ω n = u⁻¹ ω n := by
  rw [imInvFun, ite_eq_right (Finset.disjoint_left.1 hd hn), ite_eq_left hn]
/-- 改写得imInvFun u B B' ω n=ω n -/
private theorem iteEqRightHnEq {n:MAI} (hn:n ∉ B) (hn':n ∉ B') (ω:SampSpace MAI) :
    imInvFun u B B' ω n = ω n := by
  rw [imInvFun, ite_eq_right hn', ite_eq_right hn]
/-- 逐点证imInvFun为对合 -/
private theorem involutiveA (hu:NullH u B B') (hd:Disjoint B B') :
    Function.Involutive (imInvFun u B B') := fun ω => funext fun n => by
  by_cases hn':n ∈ B'
  · rw [iteEqLeftEq2 hn', hu.coeffIff11.2 (fun m hm => iteEqRightLeftEq hd hm ω) n hn']
    simp
  by_cases hn:n ∈ B
  · rw [iteEqRightLeftEq hd hn, hu.fderivE.coeffIff11.2 (fun m hm => iteEqLeftEq2 hm ω) n hn]
    simp
  · rw [iteEqRightHnEq hn hn', iteEqRightHnEq hn hn']
/-- 选取h满足Renaming -/
theorem NullH.move8 (hu:NullH u B B') (hd:Disjoint B B') :
    ∃ h, Renaming h (B ∪ B') ∧ ∀ x:PathP MAI, x.IsFilOn B → x.move h = x.move u := by
  have inv := involutiveA hu hd
  have on: ∀ Y:SampPart MAI, Y.IsSuppOn B → Y.move inv.toPerm = Y.move u := fun Y hY => by
    have opTgt: ∀ ω, Y (imInvFun u B B' ω) (u⁻¹ ω) := fun ω => hY (valBdIff.2 fun n hn => iteEqRightLeftEq hd hn ω)
    ext ω ω'
    exact ⟨fun e => Y.trans' (Y.symm' (opTgt ω)) (Y.trans' e (opTgt ω')),
      fun e => Y.trans' (opTgt ω) (Y.trans' e (Y.symm' (opTgt ω')))⟩
  have away:(outsidePartL B).move inv.toPerm = outsidePartL B' := by
    ext ω ω'
    change outsidePartL B (imInvFun u B B' ω) (imInvFun u B B' ω') ↔ _
    rw [iffElim, iffElim]
    refine ⟨fun e n hn' => ?_, fun e n hn => ?_⟩
    · by_cases hn:n ∈ B
      · refine hu.coeffIff11.1 (fun m hm => ?_) n hn
        simpa only [iteEqLeftEq2 hm] using e m (Finset.disjoint_right.1 hd hm)
      · simpa only [iteEqRightHnEq hn hn'] using e n hn
    · by_cases hn':n ∈ B'
      · rw [iteEqLeftEq2 hn', iteEqLeftEq2 hn']
        exact hu.coeffIff11.2 (fun m hm => e m (Finset.disjoint_left.1 hd hm)) n hn'
      · rw [iteEqRightHnEq hn hn', iteEqRightHnEq hn hn', e n hn']
  refine ⟨inv.toPerm, ⟨fun ω => iffElim.2 fun n hn => ?_, fun ω ω' e => valBdIff.2 fun n hn => ?_⟩, fun x hx => ?_⟩
  · rw [Finset.notMem_union] at hn
    exact iteEqRightHnEq hn.1 hn.2 ω
  · rw [valBdIff] at e
    change imInvFun u B B' ω n = imInvFun u B B' ω' n
    rcases Finset.mem_union.1 hn with hn | hn
    · rw [iteEqRightLeftEq hd hn, iteEqRightLeftEq hd hn]
      exact hu.fderivE.coeffIff11.2 (fun m hm => e m (Finset.mem_union_right _ hm)) n hn
    · rw [iteEqLeftEq2 hn, iteEqLeftEq2 hn]
      exact hu.coeffIff11.2 (fun m hm => e m (Finset.mem_union_left _ hm)) n hn
  · funext t
    rcases le_or_gt t 0 with ht | ht
    · rw [PathP.move, PathP.move, hx.neg t ht, SampPart.move7, SampPart.move7, away, hu.hMoveE,
        on (x.restrict B t) le_sup_right]
    · exact on _ (hx.pos t ht)
end Swap
variable {A:Type} {s:Finset A} {u:A → Equiv.Perm (SampSpace MAI)} {B B':A → Finset MAI}
/-- 选取h满足Renaming -/
private theorem move38 (hu: ∀ a ∈ s, NullH (u a) (B a) (B' a))
    (hd: ∀ a ∈ s, Disjoint (B a) (B' a)) (hs:(s:Set A).PairwiseDisjoint fun a => B a ∪ B' a) :
    ∃ h, Renaming h (s.biUnion fun a => B a ∪ B' a) ∧
      ∀ a ∈ s, ∀ x:PathP MAI, x.IsFilOn (B a) → x.move h = x.move (u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Renaming.ackMem _, by simp⟩
  | insert a s ha ih =>
    obtain ⟨h, suppAlg, e⟩ := ih (fun b hb => hu b (Finset.mem_insert_of_mem hb))
      (fun b hb => hd b (Finset.mem_insert_of_mem hb)) (hs.subset (by simp))
    obtain ⟨h₀, hMemMove, e₀⟩ := (hu a (Finset.mem_insert_self _ _)).move8 (hd a (Finset.mem_insert_self _ _))
    have mat15: ∀ b ∈ s, Disjoint (B a ∪ B' a) (B b ∪ B' b) := fun b hb =>
      hs (by simp) (by simp [hb]) fun eq => ha (eq ▸ hb)
    rw [Finset.biUnion_insert]
    refine ⟨h₀*h, (hMemMove.mono Finset.subset_union_left).mul (suppAlg.mono Finset.subset_union_right), fun b hb x hx => ?_⟩
    rw [PathP.move_mul]
    rcases Finset.mem_insert.1 hb with rfl | hb'
    · rw [hx.moveEqX suppAlg, e₀ x hx]
      exact (Finset.disjoint_biUnion_left _ _ _).2 fun c hc => (mat15 c hc).symm.mono_right Finset.subset_union_left
    · rw [e b hb' x hx]
      exact ((hu b hb).moveA hx).moveEqX hMemMove ((mat15 b hb').mono_right Finset.subset_union_right)
/-- 选取h满足IsRenaming -/
theorem move29 (hu: ∀ a ∈ s, NullH (u a) (B a) (B' a)) (hB:(s:Set A).PairwiseDisjoint B)
    (hB':(s:Set A).PairwiseDisjoint B') :
    ∃ h, IsRenaming h ∧ ∀ a ∈ s, ∀ x:PathP MAI, x.IsFilOn (B a) → x.move h = x.move (u a) := by
  obtain ⟨σ, size, -, indepFunGt, fix⟩ := nId4 (s.biUnion B') (s.biUnion B)
  obtain ⟨τ, suppAlg, -, carry⟩ := renamingEqBd σ (fun n => congrArg (· + 2) (size n)) _ fix
  have mat15: ∀ a ∈ s, ∀ b ∈ s, Disjoint (B a) ((B' b).image σ) := fun a ha b hb =>
    indepFunGt.symm.mono ((Finset.subset_biUnion_of_mem B ha).trans Finset.subset_union_left)
      (Finset.image_subset_image (Finset.subset_biUnion_of_mem B' hb))
  obtain ⟨h, hMoveIm, e⟩ := move38 (u := fun a => τ*u a) (B' := fun a => (B' a).image σ)
    (fun a ha => NullH.mul ⟨(carry _).1, (carry _).2⟩ (hu a ha)) (fun a ha => mat15 a ha a ha)
    fun a ha b hb ne => Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_right.2 ⟨hB ha hb ne, mat15 a ha b hb⟩, Finset.disjoint_union_right.2
        ⟨(mat15 b hb a ha).symm, (Finset.disjoint_image σ.injective).2 (hB' ha hb ne)⟩⟩
  refine ⟨τ⁻¹*h, IsRenaming.mul ⟨_, suppAlg.fderivE⟩ ⟨_, hMoveIm⟩, fun a ha x hx => ?_⟩
  rw [PathP.move_mul, e a ha x hx, ← PathP.move_mul, inv_mul_cancel_left]
/-- 要求存在g满足各项条件 -/
def NullMove (φ:PathP MAI → PathP MAI) (I B:Finset MAI):Prop :=
  ∃ g, IsRenaming g ∧ NullH g I B ∧ ∀ x:PathP MAI, x.IsFilOn I → φ x = x.move g
namespace NullMove
variable {φ φ':PathP MAI → PathP MAI} {I B B':Finset MAI} {x:PathP MAI}
/-- 推出(φ x).IsFilOn B -/
theorem moveA (h:NullMove φ I B) (hx:x.IsFilOn I):(φ x).IsFilOn B :=
  let ⟨_, _, carry, e⟩ := h
  e x hx ▸ carry.moveA hx
/-- 推出(φ x).norm=x.norm -/
theorem norm (h:NullMove φ I B) (hx:x.IsFilOn I):(φ x).norm = x.norm :=
  let ⟨_, suppAlg, _, e⟩ := h
  e x hx ▸ PathP.FSF.moveEqNorm ⟨I, hx⟩ suppAlg
/-- 改写传递NullMove条件 -/
theorem comp (h':NullMove φ' B B') (h:NullMove φ I B):NullMove (fun x => φ' (φ x)) I B' :=
  let ⟨g, suppAlg, carry, e⟩ := h
  let ⟨g', clAux4, hPtsId, e'⟩ := h'
  ⟨g'*g, clAux4.mul suppAlg, hPtsId.mul carry, fun x hx => by
    rw [PathP.move_mul, ← e x hx, ← e' _ (h.moveA hx)]⟩
end NullMove
/-- 构造NullMove所需见证 -/
theorem imSup2 (c:ℕ) (I:Finset MAI):NullMove (PathP.mvPIffEval2 c) I (I.image (MAI.supId c)) :=
  let ⟨g, valBd2, off, e⟩ := move5 c I
  ⟨g.1, g.2, ⟨valBd2, off⟩, e⟩
/-- 构造NullMove所需见证 -/
theorem moveA4 {m:ℕ} (c:BlockCopies m) (j:Fin m) (k:Fin (c.q j)) :
    NullMove (PathP.move (c.g j k).1) (c.I j) (c.I' j k) :=
  ⟨_, (c.g j k).2, ⟨c.move_coordinatePartition j k, c.move_outsidePartition j k⟩, fun _ _ => rfl⟩
/-- 选取g满足IsRenaming -/
theorem move22 {I:A → Finset MAI} {φ φ':A → PathP MAI → PathP MAI}
    (h: ∀ a ∈ s, NullMove (φ a) (I a) (B a)) (h': ∀ a ∈ s, NullMove (φ' a) (I a) (B' a))
    (hB:(s:Set A).PairwiseDisjoint B) (hB':(s:Set A).PairwiseDisjoint B') :
    ∃ g, IsRenaming g ∧ ∀ a ∈ s, ∀ x:PathP MAI, x.IsFilOn (I a) → (φ a x).move g = φ' a x := by
  choose! g _ carry e using h
  choose! g' _ hPtsId e' using h'
  obtain ⟨r, suppAlg, hr⟩ := move29 (u := fun a => g' a*(g a)⁻¹)
    (fun a ha => (hPtsId a ha).mul (carry a ha).fderivE) hB hB'
  refine ⟨r, suppAlg, fun a ha x hx => ?_⟩
  rw [e a ha x hx, hr a ha _ ((carry a ha).moveA hx), ← PathP.move_mul, inv_mul_cancel_right, e' a ha x hx]
end APF.PairwiseSigma
end
end

/- P.M93692 -/
section
open Finset
noncomputable section
namespace APF.PairwiseSigma
section Sum
variable {A A':Type} (s:Finset A) (y:A → PathP MAI)
/-- 逐点，把dilate化为PathP.mprA -/
theorem infPlaceE3 {ξ:ℝ} (hξ:0 < ξ):(PathP.mprA s y).dilate ξ = PathP.mprA s fun a => (y a).dilate ξ := by
  funext t
  simp only [PathP.dilate, PathP.mprA, div_le_iff₀ hξ, zero_mul]
/-- 对s归纳，把move化为PathP.mprA -/
theorem finsuppEqSum10 (g:Equiv.Perm (SampSpace MAI)):(PathP.mprA s y).move g = PathP.mprA s fun a => (y a).move g := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [PathP.emptyEqEvalIff, PathP.emptyEqEvalIff, PathP.evalIff2]
  | insert a s _ ih => rw [PathP.insertE, PathP.insertE, PathP.move_add, ih]
/-- 逐点证y换成y'不改变mprA -/
theorem supInfCongrEq {s:Finset A} {y y':A → PathP MAI} (h: ∀ a ∈ s, y a = y' a) :
    PathP.mprA s y = PathP.mprA s y' := by
  funext t
  rw [PathP.mprA, PathP.mprA, sup_congr rfl fun a ha => congrFun (h a ha) t,
    inf_congr rfl fun a ha => congrFun (h a ha) t]
/-- 逐点，将PathP.mprA化为和 -/
theorem union11 [DecidableEq A] (s':Finset A) :
    PathP.mprA (s ∪ s') y = (PathP.mprA s y).add (PathP.mprA s' y) := by
  funext t
  by_cases ht:t ≤ 0 <;> simp only [PathP.mprA, PathP.add, ht, ite_true, ite_false, sup_union, inf_union]
/-- 逐点核对PathP.mprA的等式 -/
theorem im3 [DecidableEq A'] (e:A → A') (y:A' → PathP MAI) :
    PathP.mprA (s.image e) y = PathP.mprA s fun a => y (e a) := by
  funext t
  simp only [PathP.mprA, sup_image, inf_image, Function.comp_def]
/-- 逐点核对PathP.mprA的等式 -/
theorem range74 {T:A → Type} (t: ∀ a, Finset (T a)) (y:Sigma T → PathP MAI) :
    PathP.mprA (s.sigma t) y = PathP.mprA s fun a => PathP.mprA (t a) fun b => y ⟨a, b⟩ := by
  funext r
  by_cases hr:r ≤ 0 <;> simp only [PathP.mprA, hr, ite_true, ite_false, sup_sigma, inf_sigma]
/-- 逐点核对PathP.mprA的等式 -/
theorem iteTrueFalseGt (t:Finset A') (y:A × A' → PathP MAI) :
    PathP.mprA (s ×ˢ t) y = PathP.mprA s fun a => PathP.mprA t fun b => y (a, b) := by
  funext r
  by_cases hr:r ≤ 0 <;> simp only [PathP.mprA, hr, ite_true, ite_false, sup_product_left, inf_product_left]
variable {s y} {B:A → Finset MAI}
/-- 对s归纳得p s -/
private theorem indEmpty6 [DecidableEq A] (h: ∀ a ∈ s, (y a).IsFilOn (B a)) (hd:(s:Set A).PairwiseDisjoint B)
    {p:Finset A → Prop} (empty:p ∅) (step: ∀ a s I I', a ∉ s → (y a).IsFilOn I → (PathP.mprA s y).IsFilOn I' →
      Disjoint I I' → p s → p (insert a s)):p s := by
  induction s using Finset.induction_on with
  | empty => exact empty
  | insert a s ha ih =>
    have h' := fun b hb => h b (mem_insert_of_mem hb)
    have hd':(s:Set A).PairwiseDisjoint B := hd.subset (by simp)
    exact step a s _ _ ha (h a (mem_insert_self _ _)) (PathP.biUnionA s y B h' hd')
      ((disjoint_biUnion_right _ _ _).2 fun b hb => hd (by simp) (by simp [hb]) fun e => ha (e ▸ hb)) (ih h' hd')
/-- 将幂展开为有限和 -/
theorem norm21 (h: ∀ a ∈ s, (y a).IsFilOn (B a)) (hd:(s:Set A).PairwiseDisjoint B) :
    (PathP.mprA s y).norm^2 = ∑ a ∈ s, (y a).norm^2 := by
  classical
  refine indEmpty6 h hd (p := fun s => (PathP.mprA s y).norm^2 = ∑ a ∈ s, (y a).norm^2) ?_ ?_
  · rw [PathP.emptyEqEvalIff, (PathP.FSF.normIff4 ⟨∅, PathP.evalIff6⟩).2 rfl]
    simp
  · intro a s I I' ha on hcovA hd ih
    rw [PathP.insertE, PathP.norm10 on hcovA hd, ih, sum_insert ha]
/-- 改写证mat44与mprA换序 -/
theorem mat413 (W:PosMoveAddD) (h: ∀ a ∈ s, (y a).IsFilOn (B a)) (hd:(s:Set A).PairwiseDisjoint B) :
    W.mat44 (PathP.mprA s y) = PathP.mprA s fun a => W.mat44 (y a) := by
  classical
  refine indEmpty6 h hd (p := fun s => W.mat44 (PathP.mprA s y) = PathP.mprA s fun a => W.mat44 (y a)) ?_ ?_
  · rw [PathP.emptyEqEvalIff, PathP.emptyEqEvalIff, W.matEqZero19]
  · intro a s I I' _ on hcovA hd ih
    rw [PathP.insertE, PathP.insertE, W.mat224 on hcovA hd, ih]
end Sum
variable {m:ℕ}
/-- MvPDen含s及j -/
structure MvPDen (I:Fin m → Finset MAI) (A:Type) where
  s:Finset A
  j:A → Fin m
  w:A → ℝ
  φ:A → PathP MAI → PathP MAI
  B:A → Finset MAI
  pos: ∀ a ∈ s, 0 < w a
  copy: ∀ a ∈ s, NullMove (φ a) (I (j a)) (B a)
  disjointSpan:(s:Set A).PairwiseDisjoint B
namespace MvPDen
variable {I:Fin m → Finset MAI} {A A':Type} (𝓕:MvPDen I A) {t:Finset A} {x:Fin m → PathP MAI}
/-- 由PathP.mprA构造mat44 -/
abbrev mat44 (t:Finset A) (x:Fin m → PathP MAI):PathP MAI :=
  PathP.mprA t fun a => (𝓕.φ a (x (𝓕.j a))).dilate (𝓕.w a)
/-- 验证evalIff_41 -/
private theorem evalIff_41 (hx: ∀ j, (x j).IsFilOn (I j)) {a:A} (ha:a ∈ 𝓕.s) :
    ((𝓕.φ a (x (𝓕.j a))).dilate (𝓕.w a)).IsFilOn (𝓕.B a) := ((𝓕.copy a ha).moveA (hx _)).evalIff (𝓕.pos a ha)
/-- 核验中心极限中的mat44 -/
theorem matUnion (hx: ∀ j, (x j).IsFilOn (I j)) (ht:t ⊆ 𝓕.s):(𝓕.mat44 t x).IsFilOn (t.biUnion 𝓕.B) :=
  PathP.biUnionA t _ _ (fun _ ha => 𝓕.evalIff_41 hx (ht ha)) (𝓕.disjointSpan.subset ht)
/-- 逐项，将幂展开为有限和 -/
theorem matEqNorm2 (hx: ∀ j, (x j).IsFilOn (I j)) (ht:t ⊆ 𝓕.s) :
    (𝓕.mat44 t x).norm^2 = ∑ a ∈ t, 𝓕.w a^2*(x (𝓕.j a)).norm^2 := by
  rw [mat44, norm21 (fun _ ha => 𝓕.evalIff_41 hx (ht ha)) (𝓕.disjointSpan.subset ht)]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [PathP.FSF.evalIffEqNorm ⟨_, (𝓕.copy a (ht ha)).moveA (hx _)⟩ (𝓕.pos a (ht ha)), (𝓕.copy a (ht ha)).norm (hx _),
    mul_pow]
/-- 将𝓕.mat44化为和 -/
theorem mat290 [DecidableEq A] (ht:t ⊆ 𝓕.s) (x:Fin m → PathP MAI) :
    𝓕.mat44 𝓕.s x = (𝓕.mat44 t x).add (𝓕.mat44 (𝓕.s \ t) x) := by
  rw [mat44, mat44, mat44, ← union11, union_sdiff_of_subset ht]
/-- 核验中心极限中的Disjoint -/
theorem disjointBiUnion [DecidableEq A] (ht:t ⊆ 𝓕.s):Disjoint (t.biUnion 𝓕.B) ((𝓕.s \ t).biUnion 𝓕.B) :=
  (disjoint_biUnion_left _ _ _).2 fun _ ha => (disjoint_biUnion_right _ _ _).2 fun _ hb =>
    𝓕.disjointSpan (ht ha) (mem_sdiff.1 hb).1 fun e => (mem_sdiff.1 hb).2 (e ▸ ha)
/-- 选取g满足IsRenaming -/
theorem move8 [DecidableEq A'] (𝓖:MvPDen I A') (ht:t ⊆ 𝓕.s) {e:A → A'} (inj:Function.Injective e)
    (mem:t.image e ⊆ 𝓖.s) (hj: ∀ a ∈ t, 𝓖.j (e a) = 𝓕.j a) (hw: ∀ a ∈ t, 𝓖.w (e a) = 𝓕.w a) :
    ∃ g, IsRenaming g ∧ ∀ x:Fin m → PathP MAI, (∀ j, (x j).IsFilOn (I j)) →
      (𝓕.mat44 t x).move g = 𝓖.mat44 (t.image e) x := by
  have mem': ∀ a ∈ t, e a ∈ 𝓖.s := fun a ha => mem (mem_image_of_mem e ha)
  obtain ⟨g, suppAlg, hg⟩ := move22 (I := fun a => I (𝓕.j a)) (φ' := fun a => 𝓖.φ (e a))
    (B' := fun a => 𝓖.B (e a)) (fun a ha => 𝓕.copy a (ht ha)) (fun a ha => hj a ha ▸ 𝓖.copy _ (mem' a ha))
    (𝓕.disjointSpan.subset ht) fun a ha b hb ne => 𝓖.disjointSpan (mem' a ha) (mem' b hb) (inj.ne ne)
  refine ⟨g, suppAlg, fun x hx => ?_⟩
  rw [mat44, mat44, finsuppEqSum10, im3]
  exact supInfCongrEq fun a ha => by rw [PathP.evalIffEqMove, hg a ha _ (hx _), hj a ha, hw a ha]
end MvPDen
/-- 由disjoint_left推得disjointImage -/
private theorem disjointImage {I I':Finset MAI} {c c':ℕ} (h:Disjoint I I' ∨ c ≠ c') :
    Disjoint (I.image (MAI.supId c)) (I'.image (MAI.supId c')) := by
  simp only [disjoint_left, mem_image]
  rintro _ ⟨n, hn, rfl⟩ ⟨n', hn', e⟩
  obtain ⟨rfl, rfl⟩ := MAI.supIff e
  exact h.elim (fun h => disjoint_left.1 h hn hn') fun h => h rfl
variable (W:PosMoveAddD) (c:BlockCopies m) {x:Fin m → PathP MAI}
/-- 由disjointImage推得univGtIm -/
theorem univGtIm:((univ ×ˢ W.s:Finset (Fin m × ℕ)):Set (Fin m × ℕ)).PairwiseDisjoint
    fun a => (c.I a.1).image (MAI.supId a.2) := by
  rintro ⟨j, n⟩-⟨j', n'⟩-ne
  exact disjointImage (or_iff_not_imp_right.2 fun e => c.pairwise_disjoint_blocks fun e' => ne (Prod.ext e' (not_not.1 e)))
/-- 由s和a构造sub9 -/
def sub9:MvPDen c.I (Fin m × ℕ) where
  s := univ ×ˢ W.s
  j a := a.1
  w a := W.w a.2
  φ a := PathP.mvPIffEval2 a.2
  B a := (c.I a.1).image (MAI.supId a.2)
  pos _ ha := W.pos _ (mem_product.1 ha).2
  copy _ _ := imSup2 _ _
  disjointSpan := univGtIm W c
/-- 将W.mat44化为mat44 -/
theorem mat354 (hx: ∀ j, (x j).IsFilOn (c.I j)) :
    W.mat44 (PathP.listSum (List.ofFn x)) = (sub9 W c).mat44 (sub9 W c).s x := by
  rw [PathP.ofFnEqUniv, mat413 W (fun j _ => hx j) fun _ _ _ _ ne => c.pairwise_disjoint_blocks ne]
  exact (iteTrueFalseGt univ W.s fun a => ((x a.1).mvPIffEval2 a.2).dilate (W.w a.2)).symm
/-- 由disjointImage推得pairwiseGtIm2 -/
theorem pairwiseGtIm2 (s:Set (Σ j, Fin (c.q j) × ℕ)) :
    s.PairwiseDisjoint fun a => (c.I' a.1 a.2.1).image (MAI.supId a.2.2) := by
  rintro ⟨j, k, n⟩-⟨j', k', n'⟩-ne
  refine disjointImage (or_iff_not_imp_right.2 fun e => c.pairwise_disjoint_copies (i := ⟨j, k⟩) (j := ⟨j', k'⟩) fun e' => ne ?_)
  cases e'
  cases not_not.1 e
  rfl
/-- 中心极限中有0<1/√(c.q j) -/
theorem valPos112 (j:Fin m):0 < 1 / √(c.q j) := one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos j)))
/-- 取中心极限中的积 -/
def exSubalgAlgIndep:MvPDen c.I (Σ j, Fin (c.q j) × ℕ) where
  s := univ.sigma fun _ => univ ×ˢ W.s
  j a := a.1
  w a := W.w a.2.2*(1 / √(c.q a.1))
  φ a x := (x.move (c.g a.1 a.2.1).1).mvPIffEval2 a.2.2
  B a := (c.I' a.1 a.2.1).image (MAI.supId a.2.2)
  pos _ ha := mul_pos (W.pos _ (mem_product.1 (mem_sigma.1 ha).2).2) (valPos112 c _)
  copy _ _ := (imSup2 _ _).comp (moveA4 c _ _)
  disjointSpan := pairwiseGtIm2 c _
/-- 分情形，将W.mat44化为mat44 -/
theorem mat338 (hx: ∀ j, (x j).IsFilOn (c.I j)):W.mat44 (c.pow x) = (exSubalgAlgIndep W c).mat44 (exSubalgAlgIndep W c).s x := by
  have on: ∀ j k, ((x j).move (c.g j k).1).IsFilOn (c.I' j k) := fun j k => (moveA4 c j k).moveA (hx j)
  have disjointSpan: ∀ j, ((univ:Finset (Fin (c.q j))):Set (Fin (c.q j))).PairwiseDisjoint (c.I' j) :=
    fun j k _ k' _ ne => c.pairwise_disjoint_copies (i := ⟨j, k⟩) (j := ⟨j, k'⟩) fun e => ne (by cases e; rfl)
  have hPairwiseGtDisjoint:((univ:Finset (Fin m)):Set (Fin m)).PairwiseDisjoint fun j => univ.biUnion (c.I' j) :=
    fun j _ j' _ ne => (disjoint_biUnion_left _ _ _).2 fun k _ => (disjoint_biUnion_right _ _ _).2 fun k' _ =>
      c.pairwise_disjoint_copies (i := ⟨j, k⟩) (j := ⟨j', k'⟩) fun e => ne (congrArg Sigma.fst e)
  simp only [BlockCopies.pow, PathP.ofFnEqUniv]
  rw [mat413 W (fun j _ => (PathP.biUnionA _ _ _ (fun k _ => on j k) (disjointSpan j)).evalIff (valPos112 c j)) hPairwiseGtDisjoint]
  refine Eq.trans (supInfCongrEq fun j _ => ?_) (range74 _ _ _).symm
  rw [W.matE210 (valPos112 c j), mat413 W (fun k _ => on j k) (disjointSpan j), infPlaceE3 _ _ (valPos112 c j),
    iteTrueFalseGt]
  refine supInfCongrEq fun k _ => ?_
  rw [PosMoveAddD.mat44, infPlaceE3 _ _ (valPos112 c j)]
  exact supInfCongrEq fun n _ => by rw [PathP.evalIffE, mul_comm]; rfl
end APF.PairwiseSigma
end
end

/- P.M95957 -/
section
open MeasureTheory Filter Topology
noncomputable section
namespace APF.PPM.GenerateOneCancel
open RMA APF.ResGeo
variable {K:Type} [Field K]
/-- 选取co实现g H等式 -/
theorem range71 (p:ℕ) [Fact p.Prime] [CharP K p] (k:ℕ) {g:ℤ → K}
    (hg:Function.Periodic g (p^k:ℕ)) :
    ∃ co:ℕ → K, ∀ H, g H = ∑ i ∈ Finset.range (p^k), co i*stab2 K (-1) (-1) i H := by
  have hq:0 < p^k := pow_pos (Fact.out:p.Prime).pos k
  let G:ℤ → K := fun r => g (-r-1)
  refine ⟨fun i => (fwdDiff 1)^[i] G 0, fun H => ?_⟩
  have hq':(0:ℤ) < (p^k:ℕ) := by exact_mod_cast hq
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (-H-1) hq'.ne')
  have hrq:r < p^k := by exact_mod_cast hr ▸ Int.emod_lt_of_pos (-H-1) hq'
  have hH: -H-1 = r+(-H-1)/(p^k:ℕ)*(p^k:ℕ) := by rw [← hr, Int.emod_add_ediv_mul]
  have h₁:g H = G r := by
    rw [← hg.int_mul ((-H-1)/(p^k:ℕ)) H]
    congr 1
    simp only [Int.cast_id]
    omega
  have h₂: ∀ i ∈ Finset.range (p^k), stab2 K (-1) (-1) i H = r.choose i := by
    intro i hi
    have mapsToE:Function.Periodic (fun m:ℤ => ((Ring.choose m i:ℤ):K)) (p^k:ℕ) :=
      fun m => SubChooseEq.pow88 K p m (Finset.mem_range.1 hi)
    have := mapsToE.int_mul ((-H-1)/(p^k:ℕ)) r
    simp only [Int.cast_id] at this
    rw [stab2, show -1*H + -1 = -H-1 by ring, hH, this, Ring.choose_natCast, Int.cast_natCast]
  have h₃ := shift_eq_sum_fwdDiff_iter 1 G r 0
  rw [zero_add, nsmul_one] at h₃
  rw [h₁, h₃, Finset.sum_subset (Finset.range_subset_range.2 hrq) fun i _ hi => by
    rw [Nat.choose_eq_zero_of_lt (by simpa using hi), zero_smul]]
  exact Finset.sum_congr rfl fun i hi => by rw [h₂ i hi, nsmul_eq_mul, mul_comm]
variable {p:ℕ}
/-- 清分母，将coeffMs化为商 -/
theorem pow355 (hp:p ≠ 0) (j l:ℕ) (a:ℝ):coeffMs p j a = coeffMs p (j+l) a/(p^l:ℕ) := by
  have:(p:ℝ) ≠ 0 := by exact_mod_cast hp
  rw [coeffMs, coeffMs, ← Int.floor_div_natCast]
  congr 1
  push_cast
  field_simp
  ring
/-- 用条件集定义periodic2 -/
def periodic2 (K:Type) (p D:ℕ):Set (ℝ → K) :=
  {f | ∃ (k:ℕ) (g:ℤ → K), Function.Periodic g (p^k:ℕ) ∧ f = g ∘ coeffMs p (D+k)}
/-- 改写传递Function.Periodic条件 -/
theorem periodicGtPow {β:Type} (hp:p ≠ 0) {k:ℕ} (l:ℕ) {g:ℤ → β} (hg:Function.Periodic g (p^k:ℕ)) :
    Function.Periodic (fun n:ℤ => g (n/(p^l:ℕ))) (p^(k+l):ℕ) := by
  intro n
  have h:((p^l:ℕ):ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero l hp
  show g _ = g _
  rw [pow_add, Nat.cast_mul, Int.add_mul_ediv_right _ _ h, hg]
/-- 逐点得f*f'∈periodic2 K p D -/
theorem periodicMem (hp:p ≠ 0) (D:ℕ): ∀ f ∈ periodic2 K p D, ∀ f' ∈ periodic2 K p D, f*f' ∈ periodic2 K p D := by
  rintro _ ⟨k, g, hg, rfl⟩ _ ⟨l, g', hg', rfl⟩
  refine ⟨k+l, (fun n => g (n/(p^l:ℕ)))*fun n => g' (n/(p^k:ℕ)),
    (periodicGtPow hp l hg).mul (add_comm l k ▸ periodicGtPow hp k hg'), funext fun a => ?_⟩
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [pow355 hp (D+k) l a, pow355 hp (D+l) k a, add_assoc, add_assoc, add_comm l k]
/-- 清分母核对coeffMs的等式 -/
theorem polyEqPow (hp:p ≠ 0) (D k:ℕ) (a:ℝ):coeffMs p (D+k) (polyE p D a) = coeffMs p (D+k) a % (p^k:ℕ) := by
  have:(p:ℝ) ≠ 0 := by exact_mod_cast hp
  rw [Int.emod_def, ← pow355 hp, coeffMs, coeffMs, ← Int.floor_sub_intCast, polyE]
  congr 1
  push_cast
  field_simp
  ring
/-- 由sub_zero推得tendstoGtTop67 -/
theorem tendstoGtTop67 (hp:1 < p) (D:ℕ) (a:ℝ) :
    Tendsto (fun k => (coeffMs p (D+k) a:ℝ)/(p:ℝ)^(D+k)) atTop (𝓝 a) := by
  have hp':(1:ℝ) < p := by exact_mod_cast hp
  have hpos: ∀ k, (0:ℝ) < (p:ℝ)^(D+k) := fun k => by positivity
  have h0:Tendsto (fun k => a-1/(p:ℝ)^(D+k)) atTop (𝓝 (a-0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop_atTop_of_one_lt hp').comp (tendsto_add_atTop_nat D |>.congr fun k => add_comm k D)))
  rw [sub_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds (fun k => ?_) fun k => ?_
  · simp only
    rw [le_div_iff₀ (hpos k), sub_mul, one_div_mul_cancel (hpos k).ne']
    exact (Int.sub_one_lt_floor _).le
  · simp only
    rw [div_le_iff₀ (hpos k)]
    exact Int.floor_le _
/-- 逐点证generateFrom可测 -/
theorem msGenerate2 (hp:1 < p) (D:ℕ) :
    Measurable[.generateFrom (indicatorSm (periodic2 K p D))] (polyE p D) := by
  refine @measurable_of_tendsto_metrizable ℝ ℝ (.generateFrom (indicatorSm (periodic2 K p D))) _ _ _ _
    (fun k a => (coeffMs p (D+k) (polyE p D a):ℝ)/(p:ℝ)^(D+k)) _ (fun k => ?_)
    (tendsto_pi_nhds.2 fun a => tendstoGtTop67 hp D _)
  refine msGenerate fun T _ => ⟨k, fun n => T.indicator 1 (((n % (p^k:ℕ):ℤ):ℝ)/(p:ℝ)^(D+k)),
    fun n => by simp only [Int.add_emod_right], funext fun a => ?_⟩
  rw [Function.comp_apply, ← polyEqPow (by omega)]
  rfl
end APF.PPM.GenerateOneCancel
end
end

/- P.M44548 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.PPM
open RMA APF.ResGeo GenerateOneCancel
variable {K:Type} [Field K] {M M':FMS.{0} K} {X:Type} [MeasurableSpace X]
/-- 核对f (a+1/(p:ℝ)^D)与f相等 -/
def PderivGt {β:Type} (p D:ℕ) (f:ℝ → β):Prop := ∀ a, f (a+1/(p:ℝ)^D) = f a
/-- 推出f (polyE p D a)=f a -/
private theorem PderivGt.poly68 {β:Type} {p D:ℕ} {f:ℝ → β} (hf:PderivGt p D f) (a:ℝ):f (polyE p D a) = f a :=
  polyE16 hf a
/-- 验证稳定子的LocSm2 -/
def MatMod.TorH (N:MatMod M) (p D:ℕ) (c:ℝ) (y:M.F):Prop :=
  ∀ f:ℝ → K, MsCell f → PderivGt p D f → LocSm2 (N.instMulIdCard f) y y (c/(p:ℝ)^D)
namespace MatMod.TorH
variable {N N':MatMod M} {p D:ℕ} {c c':ℝ} {y y':M.F}
/-- 改写得N.TorH p D 0 y -/
theorem zeroStab (h:N.DifferentiableIcc y):N.TorH p D 0 y := fun f _ _ => by
  rw [zero_div]
  exact LocSm2.subZeroSubmSys fun a => stabA (h a) f
/-- 由单调性得N.TorH p D c' y -/
theorem mono (h:N.TorH p D c y) (hc:c ≤ c'):N.TorH p D c' y :=
  fun f hf hp => (h f hf hp).mono (div_le_div_of_nonneg_right hc (by positivity))
/-- 改写得N.exAlgClos.TorH p D c y -/
theorem exAlgClos (h:N.TorH p D c y):N.exAlgClos.TorH p D c y := fun f hf hp => by
  rw [msNegPreGt]
  refine h _ (hf.comp measurable_neg) fun a => ?_
  rw [← hp (-(a+_)), neg_add, neg_add_cancel_right]
/-- 改写传递N.TorH条件 -/
theorem box (h:N.TorH p D c y) (h':N.TorH p D c' y'):N.TorH p D (c+c') (APF.RMA.box y y') := fun f hf hp => by
  rw [add_div]
  exact (h f hf hp).box (h' f hf hp)
/-- 由单调性得N.TorH p D (c+2*c') y' -/
theorem opTgt (h:N.TorH p D c y) (h':SuccH y y' (c'/(p:ℝ)^D)):N.TorH p D (c+2*c') y' := fun f hf hp =>
  (((h f hf hp).addSubSub h'.symm).subSgSub h').mono (le_of_eq (by ring))
/-- 推出N.TorH p D c (sgSub u•y) -/
theorem mvPE (h:N.TorH p D c y) {u:(mvMat M)ˣ} (hu:N.CommuteIsHom u.1):N.TorH p D c (sgSub u • y) :=
  fun f hf hp => (h f hf hp).conj (hu f)
/-- 用N.TorH p D c y刻画TorH -/
theorem isHomIff2 {Φ:M.toSMS.Hom M'.toSMS} (h:FMS.SubAppH Φ):(N.map h).TorH p D c (isHomA h y) ↔ N.TorH p D c y := by
  simp only [MatMod.TorH, ← msCellEq, isHomIff3]
/-- 稳定子中有N.TorH p D c y -/
theorem equivEqZero (hy:N'.DifferentiableIcc y) (h₁:N'.DifferentiableIcc N.up) (h₂:N'.DifferentiableIcc N.degEv) (h:N.TorH p D c (APF.RMA.box y N'.up)) :
    N.TorH p D c y :=
  fun f hf hp => (h f hf hp).equivEqZero N'.topA hy hy (stabIff.1 (topStabIff h₁ h₂ f)).2
end MatMod.TorH
section Cell
variable {C:MsSpaceCell X (M.Sub Unit)} {h₁ h₂:X → ℝ} (H₁:SubCell C h₁) (H₂:SubCell C h₂) {p D:ℕ} {c c':ℝ} {y:M.F}
include H₁ H₂ in
/-- 推出SubCell C (h₁+h₂) -/
theorem SubCell.add:SubCell C (h₁+h₂) := ⟨H₁.measGt.add H₂.measGt, H₁.mem.add H₂.mem⟩
include H₁ in
/-- 验证积满足SubCell -/
theorem SubCell.mul (a:ℝ):SubCell C fun x => a*h₁ x := ⟨H₁.measGt.const_mul a, H₁.mem.const_mul a⟩
/-- 构造LocSm2所需见证 -/
theorem powGt18 (F₁:(subMemMem H₁).TorH p D c y) (F₂:(subMemMem H₂).TorH p D c' y) {φ:ℝ × ℝ → K} (hφ:MsCell φ)
    (p₁: ∀ b, PderivGt p D fun a => φ (a, b)) (p₂: ∀ a, PderivGt p D fun b => φ (a, b)) :
    LocSm2 (add57 C fun x => φ (h₁ x, h₂ x)) y y ((c+c')/(p:ℝ)^D) := by
  let S:Set (X → K) := {u | ∃ f g:ℝ → K, (MsCell f ∧ PderivGt p D f) ∧ (MsCell g ∧ PderivGt p D g) ∧ u = f ∘ h₁*g ∘ h₂}
  have one:MsCell (1:ℝ → K) ∧ PderivGt p D (1:ℝ → K) := ⟨.const 1, fun _ => rfl⟩
  have mul: ∀ {f g:ℝ → K}, MsCell f ∧ PderivGt p D f → MsCell g ∧ PderivGt p D g → MsCell (f*g) ∧ PderivGt p D (f*g) :=
    fun hf hg => ⟨hf.1.map₂ hg.1 (· * ·), fun a => congrArg₂ (· * ·) (hf.2 a) (hg.2 a)⟩
  have ind: ∀ T:Set ℝ, MeasurableSet T →
      MsCell (T.indicator (1:ℝ → K) ∘ polyE p D) ∧ PderivGt p D (T.indicator (1:ℝ → K) ∘ polyE p D) :=
    fun T hT => ⟨(MsCell.indicatorA hT).comp (msPoly p D),
      fun a => congrArg (T.indicator 1) (periodicPoly p D a)⟩
  have e:(fun x => φ (h₁ x, h₂ x)) = φ ∘ fun x => (polyE p D (h₁ x), polyE p D (h₂ x)) :=
    funext fun x => (((p₁ _).poly68 _).trans ((p₂ _).poly68 _)).symm
  rw [e]
  refine smSpan10 (S := S) ⟨1, 1, one, one, (mul_one _).symm⟩ ?_ ?_ ?_ ?_ hφ
  · rintro _ ⟨f, g, hf, hg, rfl⟩ _ ⟨f', g', hf', hg', rfl⟩
    exact ⟨f*f', g*g', mul hf hf', mul hg hg', mul_mul_mul_comm _ _ _ _⟩
  · rintro _ ⟨f, g, hf, hg, rfl⟩
    exact (hf.1.comp H₁.measGt).map₂ (hg.1.comp H₂.measGt) (· * ·)
  · rintro _ ⟨f, g, hf, hg, rfl⟩
    rw [addIdL (hf.1.comp H₁.measGt) (hg.1.comp H₂.measGt), ← comapCellEq H₁ hf.1, ← comapCellEq H₂ hg.1, add_div]
    exact (F₁ f hf.1 hf.2).mul (F₂ g hg.1 hg.2)
  · refine Measurable.prodMk (m := .generateFrom (indicatorSm S)) (msGenerate fun T hT => ?_)
      (msGenerate fun T hT => ?_)
    · exact ⟨_, 1, ind T hT, one, (mul_one _).symm⟩
    · exact ⟨1, _, one, ind T hT, (one_mul _).symm⟩
/-- 由comapCellEq推得msSnd -/
theorem msSnd (F₁:(subMemMem H₁).TorH p D c y) (F₂:(subMemMem H₂).TorH p D c' y):(subMemMem (H₁.add H₂)).TorH p D (c+c') y := by
  intro f hf hp
  rw [comapCellEq _ hf]
  have hφ:MsCell fun q:ℝ × ℝ => f (q.1+q.2) := hf.comp (measurable_fst.add measurable_snd)
  have p₁: ∀ b, PderivGt p D fun a => f (a+b) := fun b a => by
    simp only
    rw [add_right_comm, hp]
  have p₂: ∀ a, PderivGt p D fun b => f (a+b) := fun a b => by
    simp only
    rw [← add_assoc, hp]
  have h := powGt18 H₁ H₂ F₁ F₂ hφ p₁ p₂
  exact h
/-- 构造SuccH所需见证 -/
theorem torA (hp:p ≠ 0) (F₁:(subMemMem H₁).TorH p D c y) (F₂:(subMemMem H₂).TorH p D c' y) (t:Kˣ) :
    SuccH (sgSub ((subMemMem (H₁.add H₂)).tor p D t) • y) (sgSub ((subMemMem H₁).tor p D t*(subMemMem H₂).tor p D t) • y)
      ((c+c')/(p:ℝ)^D) := by
  have hq:(p:ℝ)^D ≠ 0 := pow_ne_zero D (by exact_mod_cast hp)
  let ψ:ℝ × ℝ → Kˣ := fun q => t^(coeffMs p D (q.1+q.2)-coeffMs p D q.1-coeffMs p D q.2)
  have hψ:MsCell ψ := (MsCell.coeffFinsupp ((((ms13 p D).comp measurable_add).sub
    ((ms13 p D).comp measurable_fst)).sub ((ms13 p D).comp measurable_snd))).map (t ^ ·)
  have p₁: ∀ b, PderivGt p D fun a => ψ (a, b) := fun b a => by
    simp only [ψ]
    rw [add_right_comm, powEqAdd4 hq, powEqAdd4 hq, add_sub_add_right_eq_sub]
  have p₂: ∀ a, PderivGt p D fun b => ψ (a, b) := fun a b => by
    simp only [ψ]
    rw [← add_assoc, powEqAdd4 hq, powEqAdd4 hq, sub_right_comm, add_sub_add_right_eq_sub, sub_right_comm]
  have sh := fun g:Kˣ → K => powGt18 H₁ H₂ F₁ F₂ (hψ.map g) (fun b a => congrArg g (p₁ b a))
    fun a b => congrArg g (p₂ a b)
  have hψ':MsCell fun x => ψ (h₁ x, h₂ x) := hψ.comp (H₁.measGt.prodMk H₂.measGt)
  have tor:MsCell fun a => (t:K)^coeffMs p D a := (coeffFinsuppMs p D).map ((t:K) ^ ·)
  set T := (subMemMem H₁).tor p D t*(subMemMem H₂).tor p D t with hT
  obtain ⟨u, hu⟩: ∃ u, (subMemMem (H₁.add H₂)).tor p D t = T*u := ⟨_, (mul_inv_cancel_left T _).symm⟩
  have hu':u.1 = add57 C fun x => ψ (h₁ x, h₂ x) := by
    rw [← T.mul_right_inj, ← Units.val_mul, ← hu, hT, Units.val_mul]
    simp only [MatMod.torEqPow]
    rw [comapCellEq _ tor, comapCellEq _ tor, comapCellEq _ tor, ← addIdL (tor.comp H₁.measGt) (tor.comp H₂.measGt),
      ← addIdL (by exact (tor.comp H₁.measGt).map₂ (tor.comp H₂.measGt) (· * ·)) (hψ'.map Units.val)]
    congr 1
    funext x
    simp only [ψ, Pi.mul_apply, Pi.add_apply, Function.comp_apply, Units.val_zpow_eq_zpow_val,
      ← zpow_add₀ t.ne_zero]
    congr 1
    ring
  rw [hu, map_mul, mul_smul]
  refine SuccH.smul _ (sgSubIff.2 ?_)
  rw [unitsInvEqEqOneRightGt hψ' hu', hu']
  exact ⟨sh Units.val, sh fun s => ((s⁻¹:Kˣ):K)⟩
/-- 由comp_apply推得powNeZeroMs -/
theorem powNeZeroMs (hp:p ≠ 0) (e:ℕ) (F:(subMemMem (H₁.mul ((p:ℝ)^e))).TorH p D c y) :
    (subMemMem H₁).TorH p (D+e) (c*(p:ℝ)^e) y := by
  intro f hf hper
  have hq:(p:ℝ)^e ≠ 0 := pow_ne_zero e (by exact_mod_cast hp)
  have hg:MsCell (f ∘ fun b => b/(p:ℝ)^e) := hf.comp (measurable_id.div_const _)
  have h := F _ hg fun b => by
    rw [Function.comp_apply, add_div, div_div, ← pow_add]
    exact hper _
  have e₁:(f ∘ fun b => b/(p:ℝ)^e) ∘ (fun x => (p:ℝ)^e*h₁ x) = f ∘ h₁ :=
    funext fun x => congrArg f (mul_div_cancel_left₀ _ hq)
  rw [comapCellEq _ hg, e₁] at h
  rw [comapCellEq _ hf, pow_add, mul_div_mul_right _ _ hq]
  exact h
end Cell
/-- 逐点得N.TorH p D 1 y -/
theorem outPr12 (p:ℕ) [Fact p.Prime] [CharP K p] {N:MatMod M} {y:M.F}
    (h: ∀ j i:ℕ, LocSm2 (N.instMulIdCard fun a => stab2 K (-1) (-1) i (coeffMs p j a)) y y (i/(p:ℝ)^j)) (D:ℕ) :
    N.TorH p D 1 y := by
  intro f hf hper
  have hp:1 < p := (Fact.out:p.Prime).one_lt
  have simp: ∀ (j:ℕ) (g:ℤ → K), MsCell (g ∘ coeffMs p j) := fun j g => (coeffFinsuppMs p j).map g
  rw [show f = f ∘ polyE p D from funext fun a => (hper.poly68 a).symm]
  refine smSpan10 (S := periodic2 K p D) ⟨0, 1, fun _ => rfl, rfl⟩ (periodicMem (by omega) D) ?_ ?_
    (msGenerate2 hp D) hf
  · rintro _ ⟨k, g, -, rfl⟩
    exact simp _ g
  rintro _ ⟨k, g, hg, rfl⟩
  let S:Set (ℝ → K) := {u | ∃ i < p^k, u = stab2 K (-1) (-1) i ∘ coeffMs p (D+k)}
  refine (smInd5 (S := S) ?_ ?_ ?_).2
  · rintro _ ⟨i, -, rfl⟩
    exact simp _ _
  · rintro _ ⟨i, hi, rfl⟩
    refine (h (D+k) i).mono ?_
    have hi':(i:ℝ) ≤ (p:ℝ)^k := by exact_mod_cast hi.le
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_add, mul_comm]
    gcongr
  · obtain ⟨co, hcoAux⟩ := range71 p k hg
    have e:g ∘ coeffMs p (D+k) = ∑ i ∈ Finset.range (p^k), co i • stab2 K (-1) (-1) i ∘ coeffMs p (D+k) :=
      funext fun a => by simp [hcoAux]
    rw [e]
    exact Submodule.sum_mem _ fun i hi =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_range.1 hi, rfl⟩)
/-- 要求在稳定子中要求存在c -/
def AtTopForall (N:MatMod M) (p:ℕ) {ι:Type} (y:ℕ → ι → M.F):Prop := ∃ c:ℝ, ∀ᶠ D in atTop, ∀ i, N.TorH p D c (y D i)
namespace AtTopForall
variable {N N':MatMod M} {p:ℕ} {ι ι':Type} {y y':ℕ → ι → M.F}
/-- 推出AtTopForall N p y -/
theorem zeroStab (h: ∀ D i, N.DifferentiableIcc (y D i)):AtTopForall N p y :=
  ⟨0, .of_forall fun D i => .zeroStab (h D i)⟩
/-- 推出AtTopForall N.exAlgClos p y -/
theorem exAlgClos (h:AtTopForall N p y):AtTopForall N.exAlgClos p y := h.imp fun _ hc => hc.mono fun _ hD i => (hD i).exAlgClos
/-- 由单调性传递AtTopForall条件 -/
theorem box (h:AtTopForall N p y) (h':AtTopForall N p y'):AtTopForall N p fun D i => (APF.RMA.box (y D i) (y' D i)) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c+c', (hc.and hc').mono fun _ hD i => (hD.1 i).box (hD.2 i)⟩
/-- 由单调性得AtTopForall N p y' -/
theorem hcAnd (h:AtTopForall N p y) (h':AtTopH p y y'):AtTopForall N p y' := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c+2*c', (hc.and hc').mono fun _ hD i => (hD.1 i).opTgt (hD.2 i)⟩
/-- AtTopForall对数乘的封闭性 -/
theorem mvPE (h:AtTopForall N p y) {u:ℕ → ι → (mvMat M)ˣ} (hu: ∀ D i, N.CommuteIsHom (u D i).1) :
    AtTopForall N p fun D i => sgSub (u D i) • y D i :=
  h.imp fun _ hc => hc.mono fun D hD i => (hD i).mvPE (hu D i)
/-- 由单调性传递AtTopForall条件 -/
theorem comp (h:AtTopForall N p y) (f:ℕ → ι' → ι):AtTopForall N p fun D i => y D (f D i) :=
  h.imp fun _ hc => hc.mono fun D hD i => hD (f D i)
/-- 由单调性得AtTopForall N p y -/
theorem finAbove {J:Type} [Finite J] (f:ι → J) (h: ∀ j, AtTopForall N p fun D (i:{i // f i = j}) => y D i) :
    AtTopForall N p y := by
  choose c hc using h
  obtain ⟨b, hb⟩ := (Set.finite_range c).bddAbove
  exact ⟨b, (eventually_all.2 hc).mono fun D hD i => (hD (f i) ⟨i, rfl⟩).mono (hb ⟨_, rfl⟩)⟩
end AtTopForall
end APF.PPM
end
end

/- P.M01316 -/
section
open scoped BigOperators
noncomputable section
namespace APF.PPM.CoeffZeroOneCoeffMem
open APF.ResGeo APF.ResGeo.IdemStab
open Finset hiding antidiagonal mem_antidiagonal
open Finset.HasAntidiagonal
variable {K:Type} [Field K] {M:FMS.{0} K} {σ:Type} [Fintype σ] [DecidableEq σ]
section Hom
variable {E:Type} [Ring E] [Algebra K E]
/-- 用系数和定义hom -/
def hom (τ:σ → K) (c:MvPowerSeries σ E) (k:ℕ):E :=
  ∑ I ∈ finsuppAntidiag univ k, (∏ j, τ j^I j) • MvPowerSeries.coeff I c
/-- 属于finsuppAntidiag的判据 -/
theorem finsuppIffDeg2 {I:σ →₀ ℕ} {k:ℕ}:I ∈ finsuppAntidiag univ k ↔ I.degree = k := by
  simp [mem_finsuppAntidiag, Finsupp.degree_eq_sum]
/-- 将hom τ (c*d) k展开为有限和 -/
theorem mulEqAntidiagonal (τ:σ → K) (c d:MvPowerSeries σ E) (k:ℕ) :
    hom τ (c*d) k = ∑ l ∈ antidiagonal k, hom τ c l.1*hom τ d l.2 := by
  simp only [hom, MvPowerSeries.coeff_mul, smul_sum, sum_mul_sum, smul_mul_smul_comm, ← sum_product',
    sum_sigma']
  refine sum_nbij' (fun x => ⟨(x.2.1.degree, x.2.2.degree), x.2⟩) (fun x => ⟨x.2.1+x.2.2, x.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨I, J, J'⟩ h
    simp only [mem_sigma, finsuppIffDeg2, mem_antidiagonal, mem_product, and_self, and_true] at h ⊢
    rw [← map_add, h.2, h.1]
  · rintro ⟨⟨l, l'⟩, J, J'⟩ h
    simp only [mem_sigma, finsuppIffDeg2, mem_antidiagonal, mem_product, and_true] at h ⊢
    rw [map_add, h.2.1, h.2.2, h.1]
  · rintro ⟨I, J, J'⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h
    rw [← h.2]
  · rintro ⟨⟨l, l'⟩, J, J'⟩ h
    simp only [mem_sigma, finsuppIffDeg2, mem_product] at h
    rw [← h.2.1, ← h.2.2]
  · rintro ⟨I, J, J'⟩ h
    simp only [mem_sigma, mem_antidiagonal] at h
    simp only [← h.2, Finsupp.add_apply, pow_add, prod_mul_distrib]
/-- 按定义求hom的值 -/
theorem mvPS3 (τ:σ → K) (k:ℕ):hom τ (1:MvPowerSeries σ E) k = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · simp [hom, hk]
  · refine sum_eq_zero fun I hI => ?_
    rw [MvPowerSeries.coeff_one, ite_eq_right, smul_zero]
    rintro rfl
    exact hk (finsuppIffDeg2.1 hI).symm
/-- 按条件分段定义mvPS21 -/
def mvPS21 (j:σ) (c:ℕ → E):MvPowerSeries σ E :=
  fun I => if I = Finsupp.single j (I j) then c (I j) else 0
omit [Fintype σ] in
/-- 核对系数与分段式相等 -/
theorem mvEqFinsupp2 (j:σ) (c:ℕ → E) (I:σ →₀ ℕ) :
    MvPowerSeries.coeff I (mvPS21 j c) = if I = Finsupp.single j (I j) then c (I j) else 0 := rfl
/-- 将hom值化为τ j^k•c k -/
theorem pow405 (τ:σ → K) (j:σ) (c:ℕ → E) (k:ℕ):hom τ (mvPS21 j c) k = τ j^k • c k := by
  rw [hom, sum_eq_single_of_mem (Finsupp.single j k) (finsuppIffDeg2.2 (Finsupp.degree_single _ _)) fun I hI hNeA => ?_]
  · rw [mvEqFinsupp2, Finsupp.single_eq_same, ite_eq_left rfl, prod_eq_single_of_mem j (mem_univ j) fun i _ hi => ?_,
      Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne hi, pow_zero]
  · rw [mvEqFinsupp2, ite_eq_right, smul_zero]
    intro h
    have hk := finsuppIffDeg2.1 hI
    rw [h, Finsupp.degree_single] at hk
    exact hNeA (hk ▸ h)
end Hom
variable (G:SASupp2 M) (A:Subalgebra K M.toSMS.saEnd)
/-- 要求sr51含zero及deg -/
structure sr51 (f:(σ → K) → M.toSMS.saEnd) (c:MvPowerSeries σ M.toSMS.saEnd):Prop where
  zero:MvPowerSeries.coeff 0 c = 1
  deg: ∀ I a, G.π a*MvPowerSeries.coeff I c = MvPowerSeries.coeff I c*G.π (a+I.degree)
  up: ∀ τ a b, b < a → G.π a*f τ*G.π b = 0
  poly: ∀ τ a (k:ℕ), G.π a*f τ*G.π (a+k) = hom τ c k*G.π (a+k)
  mem: ∀ τ, f τ ∈ A
  coeff_mem: ∀ I, MvPowerSeries.coeff I c ∈ A
namespace sr51
variable {G A} {f g:(σ → K) → M.toSMS.saEnd} {c d:MvPowerSeries σ M.toSMS.saEnd}
/-- 核对G.π a*hom τ c k与积相等 -/
theorem mulEqAdd107 (h:sr51 G A f c) (τ:σ → K) (a:ℤ) (k:ℕ):G.π a*hom τ c k = hom τ c k*G.π (a+k) := by
  rw [hom, mul_sum, sum_mul]
  exact sum_congr rfl fun I hI => by rw [mul_smul_comm, smul_mul_assoc, h.deg, finsuppIffDeg2.1 hI]
/-- 分类证整数运算验证sr51 -/
theorem ackMem:sr51 G A (1:(σ → K) → M.toSMS.saEnd) 1 where
  zero := MvPowerSeries.coeff_zero_one
  deg I a := by
    rw [MvPowerSeries.coeff_one]
    split_ifs with hI
    · simp [hI]
    · simp
  up τ a b hab := by rw [Pi.one_apply, mul_one, G.suppE a b hab.ne']
  poly τ a k := by
    rw [Pi.one_apply, mul_one, mvPS3]
    split_ifs with hk
    · simp [hk, G.idem]
    · rw [G.suppE a _ (by omega), zero_mul]
  mem _ := A.one_mem
  coeff_mem I := by
    rw [MvPowerSeries.coeff_one]
    split_ifs
    exacts [A.one_mem, A.zero_mem]
/-- 分情形证积为零 -/
private theorem matAckMem (h:sr51 G A f c) (h':sr51 G A g d) (τ:σ → K) {a b e:ℤ} (he:e < a ∨ b < e) :
    G.π a*f τ*G.π e*(g τ*G.π b) = 0 := by
  rcases he with he | he
  · rw [h.up τ a e he, zero_mul]
  · rw [mul_assoc, ← mul_assoc (G.π e), h'.up τ e b he, mul_zero]
/-- 反证得sr51 G A (f*g) (c*d) -/
theorem mul (h:sr51 G A f c) (h':sr51 G A g d):sr51 G A (f*g) (c*d) where
  zero := by simp [MvPowerSeries.coeff_mul, -MvPowerSeries.coeff_zero_eq_constantCoeff, h.zero, h'.zero]
  deg I a := by
    rw [MvPowerSeries.coeff_mul, mul_sum, sum_mul]
    refine sum_congr rfl fun J hJA => ?_
    rw [← mul_assoc, h.deg, mul_assoc, h'.deg, mul_assoc, ← mem_antidiagonal.1 hJA, map_add, Nat.cast_add, add_assoc]
  up τ a b hab := by
    rw [Pi.mul_apply, ← mul_assoc, mul_assoc _ (g τ)]
    exact mulEqZero7 G fun e => matAckMem h h' τ (by omega)
  poly τ a k := by
    rw [Pi.mul_apply, ← mul_assoc, mul_assoc _ (g τ), mulEqAntidiagonal, sum_mul,
      mulEqSupp G ((antidiagonal k).image fun l => a+l.1) fun e he => matAckMem h h' τ ?_, sum_image ?_]
    · refine sum_congr rfl fun l hl => ?_
      have second := h'.poly τ (a+l.1) l.2
      have commute := h'.mulEqAdd107 τ (a+l.1) l.2
      rw [add_assoc, ← Nat.cast_add, mem_antidiagonal.1 hl] at second commute
      rw [h.poly, mul_assoc, ← mul_assoc (G.π _), second, mul_assoc]
    · intro l hl l' hl' e
      have := mem_antidiagonal.1 (mem_coe.1 hl)
      have := mem_antidiagonal.1 (mem_coe.1 hl')
      simp only at e
      exact Prod.ext (by omega) (by omega)
    · by_contra heAux
      exact he (mem_image.2 ⟨((e-a).toNat, (a+k-e).toNat), mem_antidiagonal.2 (by simp only; omega),
        by simp only; omega⟩)
  mem τ := A.mul_mem (h.mem τ) (h'.mem τ)
  coeff_mem I := by
    rw [MvPowerSeries.coeff_mul]
    exact A.sum_mem fun J _ => A.mul_mem (h.coeff_mem _) (h'.coeff_mem _)
end sr51
variable {G A}
/-- 选取c使sr51 G A l.prod c -/
theorem exSrProd (l:List ((σ → K) → M.toSMS.saEnd)) (h: ∀ f ∈ l, ∃ c, sr51 G A f c) :
    ∃ c, sr51 G A l.prod c :=
  List.prod_induction (fun f => ∃ c, sr51 G A f c) (fun _ _ ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.mul h'⟩) ⟨1, sr51.ackMem⟩ h
/-- 选取c满足sr51 -/
theorem exSr6 {u:M.toSMS.saEnd} {f:K → M.toSMS.saEnd}
    (closed: ∀ x, (∀ a b, G.π a*x*G.π b ∈ A) → x ∈ A) (hπ: ∀ a, G.π a ∈ A) (hu:u ∈ A)
    (up: ∀ a b, b < a → G.π a*u*G.π b = 0) (diag: ∀ a, G.π a*u*G.π a = G.π a)
    (hf: ∀ t a b, G.π a*f t*G.π b = t^(b-a).toNat • (G.π a*u*G.π b)) (j:σ) :
    ∃ c, sr51 G A (fun τ:σ → K => f (τ j)) c := by
  choose U hU using fun i:ℕ => G.exSpanUniv fun b => G.π (b-i)*u
  have deg: ∀ (i:ℕ) a, G.π a*U i = U i*G.π (a+i) := fun i a => G.fEqG fun b => by
    rw [mul_assoc, mul_assoc, hU, ← mul_assoc, ← mul_assoc]
    rcases eq_or_ne (a+i) b with rfl | hb
    · rw [G.idem (a+i), hU, add_sub_cancel_right, G.idem]
    · rw [G.suppE _ _ hb, G.suppE a _ (by omega), zero_mul, zero_mul, mul_zero]
  refine ⟨mvPS21 j U, ?_, fun I a => ?_, fun τ a b hab => ?_, fun τ a k => ?_, fun τ => closed _ fun a b => ?_,
    fun I => ?_⟩
  · rw [mvEqFinsupp2, ite_eq_left (by simp)]
    exact G.fEqG fun b => by rw [hU]; simp [diag]
  · rw [mvEqFinsupp2]
    split_ifs with hI
    · rw [deg]
      conv_rhs => rw [hI, Finsupp.degree_single, Finsupp.single_eq_same]
    · simp
  · rw [hf, up a b hab, smul_zero]
  · rw [hf, pow405, smul_mul_assoc, hU, add_sub_cancel_left, add_sub_cancel_right, Int.toNat_natCast]
  · rw [hf]
    exact A.smul_mem (A.mul_mem (A.mul_mem (hπ a) hu) (hπ b)) _
  · rw [mvEqFinsupp2]
    split_ifs
    · refine closed _ fun a b => ?_
      rw [mul_assoc, hU]
      exact A.mul_mem (hπ a) (A.mul_mem (A.mul_mem (hπ _) hu) (hπ b))
    · exact A.zero_mem
/-- 用幂律，把积化为数乘 -/
theorem powEqNat {u:M.toSMS.saEnd} (up: ∀ a b, b < a → G.π a*u*G.π b = 0) {t:K} (ht:t ≠ 0) (a b:ℤ) :
    G.π a*(G.instMulIdCard (fun i => t⁻¹^i)*u*G.instMulIdCard fun i => t^i)*G.π b =
      t^(b-a).toNat • (G.π a*u*G.π b) := by
  rw [mul164]
  rcases lt_or_ge b a with hb | hb
  · rw [up a b hb, smul_zero, smul_zero]
  · rw [inv_zpow', ← zpow_add₀ ht, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 hb), neg_add_eq_sub]
/-- 整数运算，把积化为数乘 -/
theorem mulEqNat {u:M.toSMS.saEnd} (up: ∀ a b, b < a → G.π a*u*G.π b = 0)
    (diag: ∀ a, G.π a*u*G.π a = G.π a) (a b:ℤ) :
    G.π a*1*G.π b = (0:K)^(b-a).toNat • (G.π a*u*G.π b) := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · rw [mul_one, G.suppE a b hab.ne, zero_pow (by omega), zero_smul]
  · simp [diag, G.idem]
  · rw [mul_one, G.suppE a b hab.ne', up a b hab, smul_zero]
variable {G':SASupp2 M} (h: ∀ i, G'.valStrictBd2 i = G.valStrictBd2 i) (φ:ℤ → K)
include h
/-- 分情形证积为零 -/
theorem mulEqZero19 {a b:ℤ} (hab:b < a):G.π a*G'.instMulIdCard φ*G.π b = 0 := mulEqZero7 G' fun e => by
  rw [mul_assoc (G.π a), G'.mul39, mul_smul_comm, smul_mul_assoc]
  rcases lt_or_ge e a with he | he
  · rw [mulEqZero18 h he, zero_mul, smul_zero]
  · rw [mul_assoc, mulEqZero18 (fun i => (h i).symm) (hab.trans_le he), mul_zero, smul_zero]
/-- 分情形，把积化为数乘 -/
theorem mul325 (a:ℤ):G.π a*G'.instMulIdCard φ*G.π a = φ a • G.π a := by
  rw [mul167 G' a fun e he => ?_, mul_assoc (G.π a), G'.mul39, mul_smul_comm, smul_mul_assoc, mul297 h]
  rw [mul_assoc (G.π a), G'.mul39, mul_smul_comm, smul_mul_assoc]
  rcases lt_or_gt_of_ne he with he | he
  · rw [mulEqZero18 h he, zero_mul, smul_zero]
  · rw [mul_assoc, mulEqZero18 (fun i => (h i).symm) he, mul_zero, smul_zero]
end APF.PPM.CoeffZeroOneCoeffMem
end
end

/- P.M94065 -/
section
open Finset
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR.BotSupEqIic
open SMS SMS.Sub
section detNeZero2
variable {M:SMS.{0} ℚ} {ι κ σ:Type} [Fintype ι] [Fintype κ] [Fintype σ]
/-- 比较colImage在U和U'处 -/
theorem scalarInc (v:σ → ℚ) {U U':M.Sub Unit} (h:U ≤ U'):colImage v U ≤ colImage v U' := monoE _ h
/-- 证明colImage保持并 -/
theorem scalarColumnIm (v:σ → ℚ) (U U':M.Sub Unit):colImage v (U ⊔ U') = colImage v U ⊔ colImage v U' := Sub.subSubmodules _ _ _
/-- 化简得colImage v U≤pow σ U -/
theorem scalarBd (v:σ → ℚ) (U:M.Sub Unit):colImage v U ≤ pow σ U := by
  simpa only [nId, colImage] using arMemLe (Matrix.of fun i (_:Unit) => v i) U
/-- 高斯模型中colImage为底元 -/
theorem scalarEqBot (U:M.Sub Unit):colImage (fun _:σ => (0:ℚ)) U = ⊥ :=
  le_bot_iff.1 (comapSmIff3.2 (le_top.trans (comapEqTop _).ge))
/-- 比较pow在U和U'处 -/
theorem spanBd2 {U U':M.Sub Unit} (h:U ≤ U'):pow σ U ≤ pow σ U' :=
  fun _ hx => Sub.evalSm3.2 fun i => h (Sub.evalSm3.1 hx i)
/-- 用detNeZero2控制colImage -/
theorem scalarBd4 (q:Matrix σ ι ℚ) (U:ι → M.Sub Unit) (i:ι):colImage (fun m => q m i) (U i) ≤ detNeZero2 q U :=
  le_sup (f := fun i => colImage (fun m => q m i) (U i)) (mem_univ i)
/-- 比较detNeZero2在U和U'处 -/
theorem supFunLe (q:Matrix σ ι ℚ) {U U':ι → M.Sub Unit} (h: ∀ i, U i ≤ U' i):detNeZero2 q U ≤ detNeZero2 q U' :=
  sup_mono_fun fun i _ => scalarInc _ (h i)
/-- 推出detNeZero2 q U≤pow σ A -/
theorem bBdLe (q:Matrix σ ι ℚ) {U:ι → M.Sub Unit} {A:M.Sub Unit} (h: ∀ i, U i ≤ A) :
    detNeZero2 q U ≤ pow σ A :=
  Finset.sup_le fun i _ => (scalarInc _ (h i)).trans (scalarBd _ _)
/-- 用并控制colImage -/
theorem scalarBd6 (v:σ → ℚ) (U K:M.Sub Unit):colImage v (U ⊔ K) ≤ colImage v U ⊔ pow σ K := by
  rw [scalarColumnIm]
  exact sup_le_sup_left (scalarBd _ _) _
/-- 核对detNeZero2 q U⊔T与并相等 -/
theorem leSupLeEq4 {q q':Matrix σ ι ℚ} {U U':ι → M.Sub Unit} {T:M.Sub σ}
    (h: ∀ i, colImage (fun m => q m i) (U i) ⊔ T = colImage (fun m => q' m i) (U' i) ⊔ T):detNeZero2 q U ⊔ T = detNeZero2 q' U' ⊔ T := by
  refine le_antisymm (sup_le (Finset.sup_le fun i _ => ?_) le_sup_right)
    (sup_le (Finset.sup_le fun i _ => ?_) le_sup_right)
  · exact le_sup_left.trans ((h i).le.trans (sup_le_sup_right (scalarBd4 q' U' i) T))
  · exact le_sup_left.trans ((h i).ge.trans (sup_le_sup_right (scalarBd4 q U i) T))
/-- 分情形，将detNeZero2化为并 -/
theorem mat68 (q:Matrix σ ι ℚ) (q':Matrix σ κ ℚ) (U:ι → M.Sub Unit) (U':κ → M.Sub Unit) :
    detNeZero2 (Matrix.fromCols q q') (Sum.elim U U') = detNeZero2 q U ⊔ detNeZero2 q' U' := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (sup_le (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun i _ => ?_))
  · cases i
    exacts [le_sup_of_le_left (scalarBd4 q U _), le_sup_of_le_right (scalarBd4 q' U' _)]
  · exact scalarBd4 (Matrix.fromCols q q') (Sum.elim U U') (.inl i)
  · exact scalarBd4 (Matrix.fromCols q q') (Sum.elim U U') (.inr i)
variable [DecidableEq σ]
/-- 将mvPIffEval值化为pow σ K -/
theorem mat109 (K:M.Sub Unit):mvPIffEval (1:Matrix σ σ ℚ) (fun _ => K) = pow σ K := by
  refine aEqB fun x => ?_
  rw [mvPIffEval, infIff, Sub.evalSm3]
  refine forall_congr' fun k => ?_
  rw [imp_iff_right (mem_univ k), ← arAct10 (fun _ => k) (fun (_:Unit) m => (1:Matrix σ σ ℚ) k m)
    (fun _ => Matrix.one_apply_eq k) (fun _ _ hm => Matrix.one_apply_ne hm.symm) x]
  exact sysActIff
/-- 将detNeZero2值化为pow σ U -/
theorem mat65 (U:M.Sub Unit):detNeZero2 (1:Matrix σ σ ℚ) (fun _ => U) = pow σ U := by
  refine le_antisymm (bBdLe _ fun _ => le_rfl) ?_
  rw [← mat109]
  refine univLeB _ (fun j m (_:Unit) => (1:Matrix σ σ ℚ) m j) ?_ fun j => scalarBd4 1 (fun _ => U) j
  ext k m
  rw [Matrix.sum_apply]
  refine (sum_congr rfl fun j _ => Matrix.mul_apply).trans ?_
  simp [Matrix.one_apply]
/-- 证明pow保持并 -/
theorem leSupLeEq (U K:M.Sub Unit):pow σ (U ⊔ K) = pow σ U ⊔ pow σ K := by
  refine le_antisymm ?_ (sup_le (spanBd2 le_sup_left) (spanBd2 le_sup_right))
  rw [← mat65, ← mat65 U]
  exact Finset.sup_le fun j _ => (scalarBd6 _ _ _).trans (sup_le_sup_right (scalarBd4 1 (fun _ => U) j) _)
end detNeZero2
section rel
variable (M:MSys.{0} ℚ) {ι σ:Type} [Fintype ι] [Fintype σ]
/-- 证rel对并次可加 -/
theorem relBd12 (A B C:M.toSMS.Sub σ):M.rel (A ⊔ B) C ≤ M.rel A C+M.rel B C := by
  refine (M.relBd2 _ (C ⊔ B) _).trans (add_le_add (M.relLeReal _ _ _) (M.rel7 _ _).le)
/-- 用和式控制M.rel -/
theorem relBd61 {J:Type} (s:Finset J) (A:J → M.toSMS.Sub σ) (C:M.toSMS.Sub σ) :
    M.rel (s.sup A) C ≤ ∑ j ∈ s, M.rel (A j) C := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [M.rel_eq_zero_of_le]
  | insert j s hj ih =>
    rw [sup_insert, sum_insert hj]
    exact (relBd12 M _ _ _).trans (add_le_add le_rfl ih)
/-- 用和式控制M.rel -/
theorem relBd28 (q:Matrix σ ι ℚ) (U X:ι → M.toSMS.Sub Unit) {T:M.toSMS.Sub σ}
    (h: ∀ i, colImage (fun m => q m i) (X i) ≤ T):M.rel (detNeZero2 q U) T ≤ ∑ i, M.rel (U i) (X i) :=
  (relBd61 M _ _ _).trans
    (sum_le_sum fun i _ => (M.relBd _ (h i)).trans (M.relBd5 _ _ _))
end rel
section logPos
variable {M:CMS.{0} ℚ} {A B:M.toSMS.Sub Unit} (W:SubRead M A B) {ι σ:Type} [Fintype ι] [Fintype σ]
omit [Fintype ι] in
/-- 对s归纳证read与上确界换序 -/
theorem readEqSup (hBA:B ≤ A) (q:Matrix σ ι ℚ) {U:ι → M.toSMS.Sub Unit} (hB: ∀ i, B ≤ U i)
    (hA: ∀ i, U i ≤ A) (s:Finset ι):W.read σ ((s.sup fun i => colImage (fun m => q m i) (U i)) ⊔ pow σ B) =
      s.sup fun i => colImage (fun m => q m i) (W.read Unit (U i)) := by
  classical
  have up: ∀ i, colImage (fun m => q m i) (U i) ≤ pow σ A := fun i => (scalarInc _ (hA i)).trans (scalarBd _ _)
  induction s using Finset.induction_on with
  | empty => rw [sup_empty, sup_empty, bot_sup_eq, W.hReadEqBot]
  | insert j s hj ih =>
    rw [sup_insert, sup_insert, sup_sup_distrib_right, W.hTBound _ _ _ le_sup_right (sup_le (up j) (spanBd2 hBA))
      le_sup_right (sup_le (Finset.sup_le fun i _ => up i) (spanBd2 hBA)), ih]
    exact congrArg (· ⊔ _) (W.matrixSub_6 _ _ (by rw [nId]; exact hB j) (by rw [nId]; exact hA j))
/-- 按定义，把秩化为实数值 -/
theorem readEqRel2 (hBA:B ≤ A) (v:Matrix σ ι ℤ) {U:ι → M.toSMS.Sub Unit} (hB: ∀ i, B ≤ U i)
    (hA: ∀ i, U i ≤ A):FMS.rank (colSpan v fun i => W.read Unit (U i)) =
      (M.rel (detNeZero2 (v.map (↑)) U ⊔ pow σ B) (pow σ B)).toReal := by
  rw [← W.rel15 _ _ _ le_sup_right (sup_le (bBdLe _ hA) (spanBd2 hBA)) le_rfl (spanBd2 hBA), detNeZero2,
    readEqSup W hBA _ hB hA, W.hReadEqBot, colSpan, ← Finset.sup_univ_eq_iSup]
  rfl
end logPos
section rangeWittVec
variable {C R:Type} [Preorder C] [Preorder R] {r r':PreTag C R} {ρ:MonTag r} {ρ':MonTag r'}
  {ι σ:Type} [Fintype ι] [Fintype σ]
/-- 将low值化为ρ.K k -/
theorem low4 (ρ:MonTag r) (k:R):ρ.low (fun _:Unit => k) = ρ.K k := by simp [MonTag.low]
/-- 改写证明basicEmptyGt -/
theorem basicEmptyGt (k:R):MonTag.SubInfCases ρ ρ' (fun _:Unit => k) σ (pow σ (ρ.K k)) (pow σ (ρ'.K k)) := by
  have := MonTag.SubInfCases.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _:Unit => k) (μ := σ) (ν := Empty)
    (Empty.elim:Empty → C) (Empty.elim:Empty → R) 0 0 0
  rwa [sId2 (_ ⊓ _) ⊥, sId2 (_ ⊓ _) ⊥, Sub.subEqBot2, Sub.subEqBot2, bot_sup_eq, bot_sup_eq, low4,
    low4] at this
/-- 由detNeZero2推得univIndOnGt -/
theorem univIndOnGt {k:R} (q:Matrix σ ι ℚ) {U:ι → ρ.Sub Unit} {U':ι → ρ'.Sub Unit}
    (h: ∀ i, MonTag.SubInfCases ρ ρ' (fun _:Unit => k) Unit (U i) (U' i)) :
    MonTag.SubInfCases ρ ρ' (fun _:Unit => k) σ (detNeZero2 q U ⊔ pow σ (ρ.K k)) (detNeZero2 q U' ⊔ pow σ (ρ'.K k)) := by
  classical
  rw [detNeZero2, detNeZero2]
  induction (univ:Finset ι) using Finset.induction_on with
  | empty => simpa only [sup_empty, bot_sup_eq] using basicEmptyGt k
  | insert j s hj ih =>
    rw [sup_insert, sup_insert, sup_sup_distrib_right, sup_sup_distrib_right (colImage _ (U' j))]
    refine .sup ?_ ih
    simpa only [low4, colImage] using (h j).map (Matrix.of fun m _ => q m j)
end rangeWittVec
end APF.FlatR.BotSupEqIic
end
end

/- P.M72930 -/
section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR.BotSupEqIic
open SMS SMS.Sub
/-- 由单调性证totalRank可积 -/
theorem intOnGtStep {L:Type*} [CRL L] (x:L2F L) (c:ℝ) :
    IntegrableOn (fun a => totalRank L-val (x.step a)) (Iio c) := by
  have mono:Monotone fun a => totalRank L-val (x.step a) :=
    fun a b h => sub_le_sub_left (L2F.strictMonotoneLe (x.anti h)) _
  have signE:IntegrableOn (fun a => totalRank L-val (x.step a)) (Iio (-1)) := by
    refine Integrable.mono (x.integrableOn_Iio_mul_sub_val.mono_set (Iio_subset_Iio (by norm_num:(-1:ℝ) ≤ 0)))
      mono.measurable.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [norm_mul]
    refine le_mul_of_one_le_left (norm_nonneg _) ?_
    rw [Real.norm_eq_abs, abs_of_neg ((mem_Iio.1 ha).trans (by norm_num : (-1:ℝ)<0))]
    linarith [mem_Iio.1 ha]
  refine (signE.union ((mono.monotoneOn (Icc (-1) c)).integrableOn_isCompact isCompact_Icc)).mono_set fun a ha => ?_
  exact (lt_or_ge a (-1)).imp id fun h => ⟨h, le_of_lt ha⟩
/-- 逐项时用和式控制差 -/
theorem subLeSum5 {M:FMS.{0} ℚ} {σ κ:Type} [Fintype σ] [DecidableEq σ] (v:Matrix σ κ ℤ)
    (U:κ → M.Sub Unit) (e:σ → κ) (he: ∀ j j', v j' (e j) = if j' = j then 1 else 0) :
    FMS.rank (⊤ : M.Sub σ)-FMS.rank (colSpan v U) ≤ ∑ j, (M.mass-FMS.rank (U (e j))) := by
  have top:(⊤ : M.Sub σ) = detNeZero2 1 fun _:σ => ⊤ := by
    rw [mat65]
    exact aEqB fun x => iff_of_true (xMemSub _) (Sub.evalSm3.2 fun _ => xMemSub _)
  have le:M.rel (⊤ : M.Sub σ) (colSpan v U) ≤ ∑ j, M.rel ⊤ (U (e j)) := by
    rw [top]
    refine relBd28 M.toMSys 1 _ _ fun j => le_trans (le_of_eq ?_)
      (le_iSup (fun i => colImage (fun j => (v j i:ℚ)) (U i)) (e j))
    congr 1
    funext j'
    simp [he, Matrix.one_apply]
  rw [← FMS.relEqSub le_top]
  refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun j _ => FMS.relNe _ _) le).trans (le_of_eq ?_)
  rw [ENNReal.toReal_sum fun j _ => FMS.relNe _ _]
  exact Finset.sum_congr rfl fun j _ => FMS.relEqSub le_top
section real
variable {f:ℝ → ℝ} {m:ℝ}
/-- 由indicator推得intgEqM -/
theorem intgEqM {a:ℝ} (ha:0 < a) (m:ℝ) :
    (Integrable fun β => Real.exp (a*β)*if β < 0 then m else 0) ∧
      a * ∫ β, (Real.exp (a*β)*if β < 0 then m else 0) = m := by
  have e:(fun β => Real.exp (a*β)*if β < 0 then m else 0) =
      (Iio 0).indicator fun β => Real.exp (a*β)*m := by
    funext β; simp [indicator]
  rw [e, integral_indicator measurableSet_Iio, integral_mul_const, ← integral_Iic_eq_integral_Iio,
    integral_exp_mul_Iic ha]
  refine ⟨IntegrableOn.integrable_indicator (((integrableOn_exp_mul_Iic ha 0).mono_set
    Iio_subset_Iic_self).mul_const m) measurableSet_Iio, ?_⟩
  rw [mul_zero, Real.exp_zero]
  field_simp
/-- 证明积分的收敛性 -/
theorem tendstoGtLog19 (hf:Measurable f) (h₀: ∀ β, 0 ≤ f β) (hm: ∀ β, f β ≤ m)
    (high:Integrable fun β => Real.exp β*f β) (low:IntegrableOn (fun β => m-f β) (Iio 0)) :
    Tendsto (fun L:ℕ => ∫ β, Real.exp (1/L*β)*(f β-if β < 0 then m else 0)) atTop
      (𝓝 (∫ β, (f β-if β < 0 then m else 0))) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun β => Real.exp β*f β+(Iio 0).indicator (fun β => m-f β) β) (.of_forall fun L => ?_)
    ((eventually_ge_atTop 1).mono fun L hL => .of_forall fun β => ?_)
    (high.add (low.integrable_indicator measurableSet_Iio)) (.of_forall fun β => ?_)
  · exact (Measurable.mul (by fun_prop)
      (hf.sub (.ite measurableSet_Iio measurable_const measurable_const))).aestronglyMeasurable
  · have hL':(1:ℝ) ≤ L := Nat.one_le_cast.2 hL
    have ha:(1/L:ℝ) ≤ 1 := (div_le_one (by linarith)).2 hL'
    have ha₀:(0:ℝ) ≤ 1/L := by positivity
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    by_cases hβ:β < 0
    · rw [ite_eq_left hβ, indicator_of_mem (mem_Iio.2 hβ), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hm β))]
      refine le_add_of_nonneg_of_le (mul_nonneg (Real.exp_pos _).le (h₀ β))
        (mul_le_of_le_one_left (sub_nonneg.2 (hm β)) ?_)
      exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos ha₀ hβ.le)
    · rw [ite_eq_right hβ, indicator_of_notMem (by simpa using hβ), sub_zero, add_zero, abs_of_nonneg (h₀ β)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_of_le_one_left (not_lt.1 hβ) ha)) (h₀ β)
  · simpa using (((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).mul_const β).rexp.mul_const
      (f β-if β < 0 then m else 0))
/-- 由congr'推得filterGtLog -/
theorem filterGtLog {J:ℕ → ℝ} {J₀:ℝ} (hm:0 < m) (hJA:Tendsto J atTop (𝓝 J₀)) :
    Tendsto (fun L:ℕ => m*(L*(Real.log (m+1/L*J L)-Real.log m))) atTop (𝓝 J₀) := by
  have small:Tendsto (fun L:ℕ => 1/(L:ℝ)*J L/m) atTop (𝓝 0) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).mul hJA).div_const m
  have injEqMap:Tendsto (fun L:ℕ => L*(1/(L:ℝ)*J L/m)) atTop (𝓝 (J₀/m)) := by
    refine (hJA.div_const m).congr' ((eventually_gt_atTop 0).mono fun L hL => ?_)
    have:(0:ℝ) < L := Nat.cast_pos.2 hL
    field_simp
  have lim := (Real.tendsto_nat_mul_log_one_add_of_tendsto injEqMap).const_mul m
  rw [mul_div_cancel₀ _ hm.ne'] at lim
  refine lim.congr' ((small.eventually_const_lt (by norm_num:(-1:ℝ) < 0)).mono fun L hL => ?_)
  have e:m+1/L*J L = m*(1+1/L*J L/m) := by field_simp
  beta_reduce
  rw [e, Real.log_mul hm.ne' (by linarith), add_sub_cancel_left]
/-- 证明积分的收敛性 -/
theorem tendstoGtLog12 {V:ℝ → ℝ} (hf:Measurable f) (h₀: ∀ β, 0 ≤ f β) (hm: ∀ β, f β ≤ m)
    (hV: ∀ a > 0, (Integrable fun β => Real.exp (a*β)*f β) ∧ V a = ∫ β, a*Real.exp (a*β)*f β)
    (low:IntegrableOn (fun β => m-f β) (Iio 0)) :
    Tendsto (fun L:ℕ => m*(L*(Real.log (V (1/L))-Real.log m))) atTop
      (𝓝 (∫ β, (f β-if β < 0 then m else 0))) := by
  rcases ((h₀ 0).trans (hm 0)).eq_or_lt with rfl | hm₀
  · simp [fun β => le_antisymm (hm β) (h₀ β)]
  have value: ∀ a > 0, V a = m+a * ∫ β, Real.exp (a*β)*(f β-if β < 0 then m else 0) := fun a ha => by
    simp only [mul_sub, (hV a ha).2, mul_assoc]
    rw [integral_sub (hV a ha).1 (intgEqM ha m).1, integral_const_mul, mul_sub,
      (intgEqM ha m).2, add_sub_cancel]
  refine (filterGtLog hm₀ (tendstoGtLog19 hf h₀ hm (by simpa using (hV 1 one_pos).1) low)).congr'
    ((eventually_gt_atTop 0).mono fun L hL => ?_)
  have:(0:ℝ) < L := Nat.cast_pos.2 hL
  beta_reduce
  rw [value _ (by positivity)]
end real
end APF.FlatR.BotSupEqIic
end
end

/- P.M53094 -/
section
noncomputable section
namespace APF.FlatR.TagLeOne
variable {I I':Finset BinIdx} {x x':PathP BinIdx}
/-- 逐点得Renaming g.symm I -/
theorem renaming2 {g:Equiv.Perm (SampSpace BinIdx)} (hg:Renaming g I):Renaming g.symm I := by
  have h1: ∀ ω, outsidePartL I (g.symm ω) ω := fun ω => (outsidePartL I).symm (by simpa using hg.1 (g.symm ω))
  refine ⟨h1, fun ω ω' e => ?_⟩
  let η:SampSpace BinIdx := fun n => if n ∈ I then g.symm ω' n else g.symm ω n
  have hη:coordPart I η (g.symm ω') := ElimH.valBdIff.2 fun n hn => ite_eq_left hn
  have hg':g η = ω := funext fun n => by
    by_cases hn:n ∈ I
    · rw [ElimH.valBdIff.1 (hg.2 _ _ hη) n hn, g.apply_symm_apply]
      exact (ElimH.valBdIff.1 e n hn).symm
    · rw [ElimH.iffElim.1 (hg.1 η) n hn, ← ElimH.iffElim.1 (h1 ω) n hn]
      exact ite_eq_right hn
  rwa [← hg', g.symm_apply_apply]
/-- 逐点证交为底元 -/
theorem valEqBot (I:Finset BinIdx):coordPart I ⊓ outsidePartL I = ⊥ := by
  refine le_bot_iff.1 fun ω ω' e => funext fun n => ?_
  by_cases hn:n ∈ I
  exacts [ElimH.valBdIff.1 e.1 n hn, ElimH.iffElim.1 e.2 n hn]
/-- 由单调性得TagH I x -/
theorem monoFin4 (mono:Monotone x) (finite:(Set.range x).Finite)
    (left: ∀ t, 0 < t → ∃ ε > 0, ∀ s ∈ Set.Ioc (t-ε) t, x s = x t) (high: ∃ t, x t = ⊤)
    (pos: ∀ t, 0 < t → SampPart.IsSuppOn (x t) I) (neg: ∀ t ≤ 0, x t = ⊥):TagH I x := by
  have on:x.IsFilOn I :=
    { mono, finite, high, pos
      left := fun t => by
        rcases le_or_gt t 0 with ht | ht
        · exact ⟨1, one_pos, fun s hs => by rw [neg s (hs.2.trans ht), neg t ht]⟩
        · exact left t ht
      low := ⟨0, neg 0 le_rfl⟩
      neg := fun t ht => by rw [PathP.restrict, neg t ht, bot_sup_eq, valEqBot] }
  exact ⟨⟨⟨I, on⟩, neg⟩, on⟩
/-- 高斯模型中有TagH I' x -/
theorem elimFin2 (h:TagH I x) (hI:I ⊆ I'):TagH I' x := ⟨h.1, ElimH.monoFin h.2 hI⟩
/-- 改写得TagH I PathP.zero -/
theorem evalIff10 (I:Finset BinIdx):TagH I PathP.zero :=
  elimFin2 ⟨⟨⟨∅, ElimH.evalIff6⟩, fun t ht => by rw [ElimH.evalIffEqBot, ite_eq_left ht]⟩, ElimH.evalIff6⟩
    (Finset.empty_subset I)
/-- 由单调性得TagH I (x.dilate y) -/
theorem evalIff39 (h:TagH I x) {y:ℝ} (hy:0 < y):TagH I (x.dilate y) := by
  refine monoFin4 (fun s t hst => h.2.mono (div_le_div_of_nonneg_right hst hy.le))
    (h.2.finite.subset (by rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩)) (fun t _ => ?_) ?_
    (fun t ht => h.2.pos _ (div_pos ht hy)) fun t ht => h.1.2 _ (div_nonpos_of_nonpos_of_nonneg ht hy.le)
  · obtain ⟨ε, hε, eq⟩ := h.2.left (t/y)
    refine ⟨ε*y, mul_pos hε hy, fun s hs => eq _ ⟨?_, div_le_div_of_nonneg_right hs.2 hy.le⟩⟩
    rw [lt_div_iff₀ hy, sub_mul, div_mul_cancel₀ t hy.ne']
    exact hs.1
  · obtain ⟨t, ht⟩ := h.2.high
    exact ⟨t*y, by rw [PathP.dilate, mul_div_cancel_right₀ t hy.ne', ht]⟩
/-- 推出evalIffEvalIff x 0=PathP.zero -/
theorem evalIffE3 (x:PathP BinIdx):evalIffEvalIff x 0 = PathP.zero := ite_eq_left le_rfl
/-- 分类得TagH I (evalIffEvalIff x y) -/
theorem unfoldExacts2 (h:TagH I x) (y:ℝ):TagH I (evalIffEvalIff x y) := by
  unfold evalIffEvalIff
  split_ifs with hy
  exacts [evalIff10 I, evalIff39 h (not_le.1 hy)]
/-- 构造unfoldExacts的见证 -/
theorem unfoldExacts (h:x.IsNonnegativeFil) (y:ℝ):(evalIffEvalIff x y).IsNonnegativeFil :=
  let ⟨_, on⟩ := h.1
  (unfoldExacts2 ⟨h, on⟩ y).1
/-- 由单调性得TagH I (x.add x') -/
private theorem negPos (h:TagH I x) (h':TagH I x'):TagH I (x.add x') := by
  have neg: ∀ t ≤ 0, x.add x' t = ⊥ := fun t ht => by simp [PathP.add, ht, h.1.2 t ht, h'.1.2 t ht]
  have pos: ∀ t, 0 < t → x.add x' t = x t ⊓ x' t := fun t ht => ite_eq_right ht.not_ge
  refine monoFin4 (fun s t hst => ?_) (((h.2.finite.image2 (· ⊓ ·) h'.2.finite).insert ⊥).subset ?_) (fun t ht => ?_)
    ?_ (fun t ht => (le_inf (h.2.pos t ht) (h'.2.pos t ht)).trans (pos t ht).ge) neg
  · rcases le_or_gt s 0 with hs | hs
    · rw [neg s hs]
      exact bot_le
    · rw [pos s hs, pos t (hs.trans_le hst)]
      exact inf_le_inf (h.2.mono hst) (h'.2.mono hst)
  · rintro _ ⟨t, rfl⟩
    rcases le_or_gt t 0 with ht | ht
    · exact .inl (neg t ht)
    · exact .inr ⟨_, ⟨t, rfl⟩, _, ⟨t, rfl⟩, (pos t ht).symm⟩
  · obtain ⟨a, ha, eq⟩ := h.2.left t
    obtain ⟨b, hb, eq'⟩ := h'.2.left t
    refine ⟨min t (min a b), by positivity, fun s hs => ?_⟩
    have opTgt := hs.1
    simp only [sub_lt_comm, lt_min_iff] at opTgt
    rw [pos s (by linarith [opTgt.1]), pos t ht, eq s ⟨by linarith [opTgt.2.1], hs.2⟩,
      eq' s ⟨by linarith [opTgt.2.2], hs.2⟩]
  · obtain ⟨a, ha⟩ := h.2.high
    obtain ⟨b, hb⟩ := h'.2.high
    refine ⟨max 1 (max a b), ?_⟩
    rw [pos _ (one_pos.trans_le (le_max_left ..)), inf_eq_top_iff]
    exact ⟨top_le_iff.1 (ha ▸ h.2.mono ((le_max_left a b).trans (le_max_right ..))),
      top_le_iff.1 (hb ▸ h'.2.mono ((le_max_right a b).trans (le_max_right ..)))⟩
/-- 推出TagH (I ∪ I') (x.add x') -/
theorem negPosLeft (h:TagH I x) (h':TagH I' x'):TagH (I ∪ I') (x.add x') :=
  negPos (elimFin2 h Finset.subset_union_left) (elimFin2 h' Finset.subset_union_right)
/-- 改写得TagH I (x.move g) -/
theorem moveA2 (h:TagH I x) {g:Equiv.Perm (SampSpace BinIdx)} (hg:Renaming g I):TagH I (x.move g) := by
  have on := ElimH.move3 h.2 hg (renaming2 hg)
  refine ⟨⟨⟨I, on⟩, fun t ht => ?_⟩, on⟩
  rw [PathP.move, h.1.2 t ht]
  exact (ElimH.elimInr8 g).map_bot
/-- 逐点验证x.add -/
theorem evalIffE7 (x:PathP BinIdx):x.add PathP.zero = x ∧ PathP.zero.add x = x := by
  constructor <;> funext t <;> rw [PathP.add, ElimH.evalIffEqBot] <;> split_ifs <;> simp
/-- 逐点，把move化为PathP.zero -/
theorem evalIff2 (g:Equiv.Perm (SampSpace BinIdx)):(PathP.zero:PathP BinIdx).move g = PathP.zero := by
  funext t
  rw [PathP.move, ElimH.evalIffEqBot]
  split_ifs
  exacts [(ElimH.elimInr8 g).map_bot, (ElimH.elimInr8 g).map_top]
/-- 分类，将evalIffEvalIff化为move -/
theorem move19 (x:PathP BinIdx) (g:Equiv.Perm (SampSpace BinIdx)) (y:ℝ):evalIffEvalIff (x.move g) y = (evalIffEvalIff x y).move g := by
  unfold evalIffEvalIff
  split_ifs
  exacts [(evalIff2 g).symm, rfl]
/-- 逐点，将evalIffEvalIff化为和 -/
theorem unfoldIffEq (x x':PathP BinIdx) (y:ℝ):evalIffEvalIff (x.add x') y = (evalIffEvalIff x y).add (evalIffEvalIff x' y) := by
  unfold evalIffEvalIff
  split_ifs with hy
  · exact (evalIffE7 _).1.symm
  · funext t
    simp only [PathP.add, PathP.dilate, div_le_iff₀ (not_le.1 hy), zero_mul]
/-- 由单调性得PathP.OnChain I x x -/
theorem leImp (h:x.IsFilOn I):PathP.OnChain I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun l => sup_le_sup_right (h.mono l) _) fun l => sup_le_sup_right (h.mono l) _⟩
/-- 高斯模型中有0≤partEnt I Y -/
theorem valNonneg43 (I:Finset BinIdx) (Y:SampPart BinIdx):0 ≤ partEnt I Y :=
  Finset.expect_nonneg fun _ _ => neg_nonneg.2 (Real.log_nonpos (by positivity) (mod_cast Finset.dens_le_one))
/-- 推出0≤PathP.entProfilePair I x x -/
theorem valNonneg53 (I:Finset BinIdx) (x:PathP BinIdx):0 ≤ PathP.entProfilePair I x x :=
  intervalIntegral.integral_nonneg (valNonneg43 I _) fun _ _ => mul_self_nonneg _
end APF.FlatR.TagLeOne
end
end

/- P.M85820 -/
section
noncomputable section
namespace APF.FlatR.TagLeOne
open SMS.Sub
/-- 以Tag.map f为首项构造tag4 -/
def tag4 {C C':Type} (f:C → C'):Tag C →o Tag C' := ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩
/-- 比较rel第1个输入 -/
theorem rel36 {r:CardMono (PathP BinIdx) (PathP BinIdx)} (h:MatTag r) (ρ:MonTag r) {ι σ:Type} [Fintype ι]
    [Fintype σ] (v:Matrix σ ι ℚ) {x:ι → PathP BinIdx} (hx: ∀ i, (x i).IsNonnegativeFil) (b:ι → ℝ)
    {g:Equiv.Perm (SampSpace BinIdx)} (hg:IsRenaming g) :
    ρ.M.rel ((detNeZero2 v fun i => sub75 ρ ((x i).move g) 0 (b i)) ⊔ pow σ (ρ.K ⟨PathP.zero, 0⟩))
        (pow σ (ρ.K ⟨PathP.zero, 0⟩)) =
      ρ.M.rel ((detNeZero2 v fun i => sub75 ρ (x i) 0 (b i)) ⊔ pow σ (ρ.K ⟨PathP.zero, 0⟩))
        (pow σ (ρ.K ⟨PathP.zero, 0⟩)) := by
  let val:Tag {y:PathP BinIdx // y.IsNonnegativeFil} →o Tag (PathP BinIdx) := tag4 Subtype.val
  let exMatFull:Tag {y:PathP BinIdx // y.IsNonnegativeFil} →o Tag (PathP BinIdx) := tag4 fun y => y.1.move g
  let k₀:Tag {y:PathP BinIdx // y.IsNonnegativeFil} := ⟨⟨PathP.zero, (evalIff10 ∅).1⟩, 0⟩
  have steps := BotSupEqIic.univIndOnGt v fun i => (ρ.pull val val).readGt (ρ.pull exMatFull exMatFull) k₀
    (fun y => ⟨evalIffEvalIff (x i) y, unfoldExacts (hx i) y⟩) 0 (b i)
  have statement_eq_proof_type := MonTag.SubInfCases.ideal5 (c := 1) (fun b a m => (h.move (val ∘ b) (val ∘ a) m g (fun k => (b k).c.2)
    (fun i => (a i).c.2) hg).trans (one_mul _).symm) steps (BotSupEqIic.basicEmptyGt k₀)
  rw [ENNReal.coe_one, one_mul] at statement_eq_proof_type
  refine Eq.trans ?_ statement_eq_proof_type
  change _ = ρ.M.rel ((detNeZero2 v fun i => ρ.evRange ⟨PathP.zero.move g, 0⟩ (fun y => (evalIffEvalIff (x i) y).move g) 0 (b i)) ⊔
    pow σ (ρ.K ⟨PathP.zero.move g, 0⟩)) (pow σ (ρ.K ⟨PathP.zero.move g, 0⟩))
  simp only [evalIff2, ← move19]
end APF.FlatR.TagLeOne
end
end

/- P.M76592 -/
section
open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR
open RMA
variable {r:CardMono (PathP BinIdx) (PathP BinIdx)}
/-- 推出TagH I PathP.zero -/
theorem evalIff10 (I:Finset BinIdx):TagH I PathP.zero := TagLeOne.evalIff10 I
/-- 推出TagH I (evalIffEvalIff x y) -/
theorem TagH.evalIffEvalIff {I:Finset BinIdx} {x:PathP BinIdx} (h:TagH I x) (y:ℝ):TagH I (evalIffEvalIff x y) := TagLeOne.unfoldExacts2 h y
/-- 推出TagH (I ∪ I') (x.add x') -/
theorem TagH.add {I I':Finset BinIdx} {x x':PathP BinIdx} (h:TagH I x) (h':TagH I' x'):TagH (I ∪ I') (x.add x') :=
  TagLeOne.negPosLeft h h'
/-- 高斯模型中有TagH J x -/
theorem TagH.mono {I J:Finset BinIdx} {x:PathP BinIdx} (h:TagH I x) (hJA:I ⊆ J):TagH J x := TagLeOne.elimFin2 h hJA
/-- 推出TagH I (x.move g) -/
theorem TagH.move {I:Finset BinIdx} {x:PathP BinIdx} (h:TagH I x) {g:Equiv.Perm (SampSpace BinIdx)} (hg:Renaming g I) :
    TagH I (x.move g) := TagLeOne.moveA2 h hg
/-- 验证高斯模型的x.add -/
theorem aevalIffEqX (x:PathP BinIdx):x.add PathP.zero = x ∧ PathP.zero.add x = x := TagLeOne.evalIffE7 x
/-- 将evalIffEvalIff化为和 -/
theorem unfoldIffEq (x x':PathP BinIdx) (y:ℝ):evalIffEvalIff (x.add x') y = (evalIffEvalIff x y).add (evalIffEvalIff x' y) := TagLeOne.unfoldIffEq x x' y
/-- 推出PathP.OnChain I x x -/
theorem TagH.valNonnegMat {I:Finset BinIdx} {x:PathP BinIdx} (h:TagH I x):PathP.OnChain I x x := TagLeOne.leImp h.2
/-- 推出0≤PathP.entProfilePair I x x -/
theorem valNonneg53 (I:Finset BinIdx) (x:PathP BinIdx):0 ≤ PathP.entProfilePair I x x :=
  TagLeOne.valNonneg53 I x
namespace MatTag
variable (h:MatTag r) (ρ:MonTag r)
include h
/-- 验证高斯模型的EuclideanInner -/
private theorem derEqSeries {I:Finset BinIdx} {x:PathP BinIdx} (hx:TagH I x) :
    EuclideanInner r (fun _:Bool => evalIffEvalIff x) (fun _ => evalIffEvalIff x) fun _ _ => PathP.entProfilePair I x x :=
  h.chain I (fun _ => x) (fun _ => hx.1) hx.valNonnegMat
/-- 改写证EvalIffTag非空 -/
theorem leSupRightEvalIff:Nonempty (EvalIffTag ρ) := by
  classical
  obtain ⟨W⟩ := prLeIcc ρ.M _ _ le_sup_right
    ((TagLeOne.relEqOne (h.derEqSeries (evalIff10 ∅)) (fun _ => TagLeOne.evalIffE3 _) (fun _ => TagLeOne.evalIffE3 _) ρ true).trans_ne
      ENNReal.one_ne_top)
  have stepA4: ∀ x:PathP BinIdx, x.IsNonnegativeFil → IsL2Fil fun b => W.read Unit (sub75 ρ x 0 b) := fun x hx =>
    let ⟨_, on⟩ := hx.1
    TagLeOne.readGt2 (h.derEqSeries ⟨hx, on⟩) (fun _ => TagLeOne.evalIffE3 _) (fun _ => TagLeOne.evalIffE3 _) W true
  exact ⟨⟨W, fun x => if hx:x.IsNonnegativeFil then .ofIsFil _ (stepA4 x hx) else 0, fun x hx b => by rw [dite_eq_left hx]⟩⟩
variable {ρ} (m:EvalIffTag ρ)
/-- 高斯模型中有m.W.N.mass=1 -/
theorem eNNRealLeMetric:m.W.N.mass = 1 :=
  TagLeOne.subEqOne3 (h.derEqSeries (evalIff10 ∅)) (fun _ => TagLeOne.evalIffE3 _) (fun _ => TagLeOne.evalIffE3 _) m.W true
/-- 化简证核对colSpan对秩的影响 -/
theorem moveEqStep {σ κ:Type} [Fintype σ] [Fintype κ] (v:Matrix σ κ ℤ) (x:κ → PathP BinIdx) (a:κ → ℝ)
    (g:Equiv.Perm (SampSpace BinIdx)) (hx: ∀ i, (x i).IsNonnegativeFil) (hg:IsRenaming g) :
    FMS.rank (colSpan v fun i => (m.F ((x i).move g)).step (a i)) =
      FMS.rank (colSpan v fun i => (m.F (x i)).step (a i)) := by
  have exMatFull: ∀ i, ((x i).move g).IsNonnegativeFil := fun i => by
    obtain ⟨I, on⟩ := (hx i).1
    obtain ⟨J, hg⟩ := hg
    exact ((TagH.mono ⟨hx i, on⟩ subset_union_left).move (ElimH.renamingA hg subset_union_right)).1
  have read: ∀ y:κ → PathP BinIdx, (∀ i, (y i).IsNonnegativeFil) → FMS.rank (colSpan v fun i => (m.F (y i)).step (a i)) = _ :=
    fun y hy => by
      simp only [fun i => m.step (y i) (hy i)]
      exact BotSupEqIic.readEqRel2 m.W le_sup_right v (fun i => TagLeOne.trEqZero2 ρ _ _ _ _)
        fun i => TagLeOne.leZeroMulLe ρ _ (TagLeOne.evalIffE3 _) _ _
  rw [read _ exMatFull, read x hx, TagLeOne.rel36 h ρ _ hx a hg]
/-- 用readRead推出HasGsLaw -/
theorem subEqSubmSys:HasGsLaw PathP.IsNonnegativeFil m.F := fun I x x' hx hx' one p q s hp hq hs a b => by
  rw [m.step x hx, m.step x' hx']
  exact TagLeOne.readRead (h.chain I (fun j => cond j x' x) (Bool.rec hx hx') one) (fun _ => TagLeOne.evalIffE3 _)
    (fun _ => TagLeOne.evalIffE3 _) m.W (j := false) (j' := true) hp hq hs a b
/-- 把路径和映到box组合 -/
theorem add' (I I':Finset BinIdx) (x x':PathP BinIdx) (hx:x.IsNonnegativeFil) (hx':x'.IsNonnegativeFil) (hI:x.IsFilOn I)
    (hI':x'.IsFilOn I') (hd:Disjoint I I'):m.F (x.add x') = (APF.RMA.box (m.F x) (m.F x')) := by
  have frame := h.add I I' x x' ⟨hx, hI⟩ ⟨hx', hI'⟩ hd
  have hz := (TagH.add ⟨hx, hI⟩ ⟨hx', hI'⟩).1
  obtain ⟨σ, hσ⟩: ∃ σ:ℝ, σ^2 = PathP.entProfilePair I x x := ⟨_, Real.sq_sqrt (valNonneg53 I x)⟩
  obtain ⟨τ, hτ⟩: ∃ τ:ℝ, τ^2 = PathP.entProfilePair I' x' x' := ⟨_, Real.sq_sqrt (valNonneg53 I' x')⟩
  obtain ⟨ν, hν⟩: ∃ ν:ℝ, ν^2 = σ^2+τ^2 := ⟨_, Real.sq_sqrt (by positivity)⟩
  rw [← hσ, ← hτ] at frame
  have gram := @TagLeOne.mat292 _ _ _ _ _ _ _ _ _ _ frame (fun _ => TagLeOne.evalIffE3 _) (fun _ => TagLeOne.evalIffE3 _) m.W
  have matrixLog:cPair (m.F x) (m.F x) = σ^2 :=
    gram (j := 0) (j' := 0) (p := σ) (q := σ) (s := 0) rfl (sq σ).symm (by simp) (m.step x hx) (m.step x hx)
  have hMatEqPow2:cPair (m.F x') (m.F x') = τ^2 :=
    gram (j := 1) (j' := 1) (p := τ) (q := τ) (s := 0) rfl (sq τ).symm (by simp) (m.step x' hx') (m.step x' hx')
  have hMat218:cPair (m.F x) (m.F x') = 0 :=
    gram (j := 0) (j' := 1) (p := σ) (q := 0) (s := τ) rfl (mul_zero σ) (by simp) (m.step x hx) (m.step x' hx')
  have xz:cPair (m.F x) (m.F (x.add x')) = σ^2 :=
    gram (j := 0) (j' := 2) (p := σ) (q := σ) (s := τ) rfl (sq σ).symm rfl (m.step x hx) (m.step _ hz)
  have hMatEqPow3:cPair (m.F x') (m.F (x.add x')) = τ^2 :=
    gram (j := 1) (j' := 2) (p := τ) (q := τ) (s := σ) rfl (sq τ).symm (add_comm _ _) (m.step x' hx') (m.step _ hz)
  have zzA:cPair (m.F (x.add x')) (m.F (x.add x')) = σ^2+τ^2 :=
    gram (j := 2) (j' := 2) (p := ν) (q := ν) (s := 0) hν ((sq ν).symm.trans hν) (by simpa using hν)
      (m.step _ hz) (m.step _ hz)
  have norm:radius (APF.RMA.box (m.F x) (m.F x'))^2 = σ^2+τ^2 := by
    rw [powEqMat, ← matEqPow, ← matEqPow, matrixLog, hMatEqPow2, hMat218, mul_zero, add_zero]
  refine wId ?_ ?_
  · rw [← sq_le_sq₀ (valNN _) (valNN _), norm, ← matEqPow, zzA]
  · rw [norm, matE, xz, matE, hMatEqPow3]
end MatTag
end APF.FlatR
end
end

/- P.M96788 -/
section
open Finset
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR.BotSupEqIic
open SMS SMS.Sub
variable {r:CardMono (PathP BinIdx) (PathP BinIdx)} {I:Finset BinIdx} {A:InjTag r I}
  {ι σ:Type} [Fintype ι] [Fintype σ] [DecidableEq σ]
/-- 推出evalIffEvalIff x 0=PathP.zero -/
theorem evalIffE3 (x:PathP BinIdx):evalIffEvalIff x 0 = PathP.zero := ite_eq_left le_rfl
/-- 构造EuclideanInner所需见证 -/
theorem arEval (h:MatTag r) (A:InjTag r I) {x:PathP BinIdx} (hx:TagH I x) :
    EuclideanInner A.r (fun (_:Bool) y => A.pc (evalIffEvalIff x y)) (fun _ y => A.pr (evalIffEvalIff x y))
      fun _ _ => PathP.entProfilePair I x x := by
  obtain ⟨q, ξ, r', hr', hξ, hN⟩ := h.chain I (fun _ => x) (fun _ => hx.1) hx.valNonnegMat
  refine ⟨q, ξ, r', hr', hξ, fun b a m => (A.agree (fun k => ⟨evalIffEvalIff x (b k).2.1, (b k).2.2⟩)
    (fun i => ⟨evalIffEvalIff x (a i).2.1, (a i).2.2⟩) m (fun _ => hx.evalIffEvalIff _) fun _ => hx.evalIffEvalIff _).trans (hN b a m)⟩
/-- 由ρ.K构造smMat5 -/
abbrev smMat5 (ρ:MonTag A.r):ρ.Sub Unit := ρ.K ⟨A.pr PathP.zero, 0⟩
/-- 由ρ.U构造U0A -/
abbrev U0A (ρ:MonTag A.r) (c:ℝ):ρ.Sub Unit := ρ.U ⟨A.pc PathP.zero, c⟩
/-- 由ρ.evRange构造step1A -/
abbrev step1A (ρ:MonTag A.r) (x:PathP BinIdx) (c b:ℝ):ρ.Sub Unit :=
  ρ.evRange ⟨A.pr PathP.zero, 0⟩ (fun y => A.pc (evalIffEvalIff x y)) c b
/-- 要求高斯模型中传递u条件 -/
def EvalIffInj (A:InjTag r I) (u:A.C):Prop :=
  u = A.pc PathP.zero ∨ ∃ x b, TagH I x ∧ 0 < valBd22 I x ∧ u = A.injectiveIdentity x b
section cut
variable {C R:Type} {r:CardMono C R} (ρ:MonTag r) (k₀:Tag R) (γ:ℝ → C) (c b:ℝ)
/-- 用ρ.evRange控制ρ.K k₀ -/
theorem trEqZero2:ρ.K k₀ ≤ ρ.evRange k₀ γ c b :=
  (ρ.isGLBEqMul k₀ γ c b).2 (by rintro _ ⟨y, -, rfl⟩; exact le_sup_right)
/-- 用并控制ρ.evRange -/
theorem leZeroMulLe {y:ℝ} (hy:0 ≤ y):ρ.evRange k₀ γ c b ≤ ρ.U ⟨γ y, c-y*b⟩ ⊔ ρ.K k₀ :=
  (ρ.isGLBEqMul k₀ γ c b).1 ⟨y, hy, rfl⟩
/-- 用并控制ρ.evRange -/
theorem zeroZeroLe:ρ.evRange k₀ γ c b ≤ ρ.U ⟨γ 0, c⟩ ⊔ ρ.K k₀ := by
  simpa only [zero_mul, sub_zero] using leZeroMulLe ρ k₀ γ c b le_rfl
end cut
/-- 分类求gsReal2的值 -/
theorem unfoldEq3 (b:ℝ):gsReal2 0 b = if b ≤ 0 then 1 else 0 := by
  rw [gsReal2]
  split_ifs with hb <;> simp [hb]
variable (ρ:MonTag A.r)
/-- 用并控制step1A -/
theorem smMatBd5 (x:PathP BinIdx) (c b:ℝ):step1A ρ x c b ≤ U0A ρ c ⊔ smMat5 ρ := by
  simpa only [evalIffE3] using zeroZeroLe ρ ⟨A.pr PathP.zero, 0⟩ (fun y => A.pc (evalIffEvalIff x y)) c b
/-- 由evalIffE3推得smMatId2 -/
theorem smMatId2 (h:MatTag r) {x:PathP BinIdx} (hx:TagH I x) (b:ℝ) :
    (∃ u, EvalIffInj A u ∧ ∀ c, step1A ρ x c b = ρ.U ⟨u, c⟩ ⊔ smMat5 ρ) ∨ ∀ c, step1A ρ x c b = smMat5 ρ := by
  have hc: ∀ _:Bool, A.pc (evalIffEvalIff x 0) = A.pc PathP.zero := fun _ => by rw [evalIffE3]
  have hr: ∀ _:Bool, A.pr (evalIffEvalIff x 0) = A.pr PathP.zero := fun _ => by rw [evalIffE3]
  rcases (valNonneg53 I x).eq_or_lt with h₀ | h₀
  · have len: ∀ c, ρ.M.rel (step1A ρ x c b) (smMat5 ρ) = ENNReal.ofReal (Real.exp c*if b ≤ 0 then 1 else 0) :=
      fun c => by rw [(arEval h A hx).relEqReal8 hc hr ρ true c b, ← h₀, Real.sqrt_zero, unfoldEq3]
    by_cases hb:b ≤ 0
    · refine .inl ⟨_, .inl rfl, fun c => le_antisymm (smMatBd5 ρ x c b) (ρ.M.strict ?_)⟩
      have e := ρ.M.rel_add (trEqZero2 ρ _ _ c b) (smMatBd5 ρ x c b)
      have one := (arEval h A hx).ackEqExp hc hr true le_rfl c 0
      rw [evalIffE3] at one
      rw [ρ.M.relE, ρ.relEqReal3, one, len, ite_eq_left hb] at e
      simp only [sub_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
        (add_zero)] at e
      exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 (e.symm.trans (zero_add _).symm)
    · refine .inr fun c => le_antisymm (ρ.M.strict ?_) (trEqZero2 ρ _ _ c b)
      rw [len, ite_eq_right hb, mul_zero, ENNReal.ofReal_zero]
  · have hs:0 < valBd22 I x := Real.sqrt_pos.2 h₀
    exact .inl ⟨_, .inr ⟨x, b, hx, hs, rfl⟩, fun c =>
      ((arEval h A hx).supLeBelowEq hc hr ρ A.mat95 true h₀ (A.source x b hx hs) c).symm⟩
omit [DecidableEq σ] in
/-- 选取u满足EvalIffInj -/
theorem scalarColumnBd (h:MatTag r) {x:PathP BinIdx} (hx:TagH I x) (b:ℝ) (v:σ → ℚ): ∃ u w, EvalIffInj A u ∧
    ∀ c, colImage v (step1A ρ x c b) ⊔ pow σ (smMat5 ρ) = colImage w (ρ.U ⟨u, c⟩) ⊔ pow σ (smMat5 ρ) := by
  rcases smMatId2 ρ h hx b with ⟨u, hu, e⟩ | e
  · refine ⟨u, v, hu, fun c => ?_⟩
    rw [e, scalarColumnIm, sup_assoc, sup_eq_right.2 (scalarBd _ _)]
  · refine ⟨_, fun _ => 0, .inl rfl, fun c => ?_⟩
    rw [e, scalarEqBot, bot_sup_eq, sup_eq_right.2 (scalarBd _ _)]
/-- 把ρ.M.rel化为r.N -/
theorem rel27 {C R:Type} [Preorder C] [Preorder R] {r:PreTag C R} (ρ:MonTag r) (k:R) (a:ι → C)
    (w:Matrix σ ι ℚ):ρ.M.rel (detNeZero2 w (ρ.U ∘ a) ⊔ pow σ (ρ.K k)) (pow σ (ρ.K k)) = r.N (fun _:σ => k) a w := by
  rw [ρ.M.relE, ← mat109]
  exact (ρ.rel_eq a (fun _ => k) 1 w).trans (by rw [Matrix.one_mul])
/-- 用幂定义sub9 -/
def sub9 (ρ:MonTag A.r) (σ:Type) [Fintype σ] (c:ℝ):ρ.Sub σ := pow σ (U0A ρ c ⊔ smMat5 ρ)
/-- 用并定义sub161 -/
def sub161 (ρ:MonTag A.r) (u:ι → A.C) (w:Matrix σ ι ℚ) (c:ℝ):ρ.Sub σ :=
  detNeZero2 w (ρ.U ∘ fun i => ⟨u i, c⟩) ⊔ pow σ (smMat5 ρ)
section sub161
variable (u:ι → A.C) (w:Matrix σ ι ℚ)
/-- 把ρ.M.rel化为指数 -/
theorem relEqReal48 (c:ℝ):ρ.M.rel (sub161 ρ u w c) (pow σ (smMat5 ρ)) =
    ENNReal.ofReal (Real.exp c*A.r.N (fun _:σ => ⟨A.pr PathP.zero, 0⟩) (fun i => ⟨u i, 0⟩) w) := by
  rw [sub161, rel27, ← A.mat95.col, ENNReal.ofReal_coe_nnreal]
  simp only [Function.comp_def, Tag.up, zero_add]
/-- 逐点，把ρ.M.rel化为基数 -/
theorem relEqReal37 (hu: ∀ i, EvalIffInj A (u i)) {c c':ℝ} (hc:c' ≤ c) :
    ρ.M.rel (sub161 ρ u w c ⊔ sub9 ρ σ c') (pow σ (smMat5 ρ)) = ENNReal.ofReal ((Real.exp c-Real.exp c') *
      A.r.N (fun _:σ => ⟨A.pr PathP.zero, 0⟩) (fun i => ⟨u i, 0⟩) w+Real.exp c'*Fintype.card σ) := by
  have e:sub161 ρ u w c ⊔ sub9 ρ σ c' = detNeZero2 (Matrix.fromCols w 1)
      (ρ.U ∘ Sum.elim (fun i => ⟨u i, c⟩) fun _:σ => ⟨A.pc PathP.zero, c'⟩) ⊔ pow σ (smMat5 ρ) := by
    rw [sub161, sub9, leSupLeEq, Sum.comp_elim, mat68, ← sup_sup_distrib_right, ← mat65 (U0A ρ c')]
    rfl
  have tags:(Sum.elim (fun i => ⟨u i, c⟩) fun _:σ => ⟨A.pc PathP.zero, c'⟩:ι ⊕ σ → Tag A.C) =
      Tag.up c' ∘ Sum.elim (fun i => ⟨u i, c-c'⟩) fun _:σ => ⟨A.pc PathP.zero, 0⟩ := by
    funext i
    cases i <;> simp [Tag.up]
  rw [e, rel27, ← ENNReal.ofReal_coe_nnreal, tags, A.mat95.col, A.extendEqExp u w _ (sub_nonneg.2 hc) hu,
    Real.exp_sub]
  congr 1
  field_simp
end sub161
variable (v:Matrix σ ι ℚ) (x:ι → PathP BinIdx) (β₀:ι → ℝ)
/-- 用并定义cardBd2 -/
def cardBd2 (β c:ℝ):ρ.Sub σ := (detNeZero2 v fun i => step1A ρ (x i) c (β-β₀ i)) ⊔ pow σ (smMat5 ρ)
/-- 用实数值定义relCardBd -/
def relCardBd (β:ℝ):ℝ := (ρ.M.rel (cardBd2 ρ v x β₀ β 0) (pow σ (smMat5 ρ))).toReal
omit [DecidableEq σ] in
/-- 比较cardBd2的取值 -/
theorem stepBd14 {β β' c c':ℝ} (hβ:β' ≤ β) (hc:c ≤ c'):cardBd2 ρ v x β₀ β c ≤ cardBd2 ρ v x β₀ β' c' :=
  sup_le_sup_right (supFunLe _ fun _ => ρ.univ2 _ _ hc (sub_le_sub_right hβ _)) _
omit [DecidableEq σ] in
/-- 用sub9 ρ σ c控制cardBd2 -/
theorem stepBd4 (β c:ℝ):cardBd2 ρ v x β₀ β c ≤ sub9 ρ σ c :=
  sup_le (bBdLe _ fun _ => smMatBd5 ρ _ _ _) (spanBd2 le_sup_right)
variable {x}
omit [DecidableEq σ] in
/-- 选取函数u满足EvalIffInj -/
theorem mat647 (h:MatTag r) (hx: ∀ i, TagH I (x i)) (β:ℝ): ∃ (u:ι → A.C) (w:Matrix σ ι ℚ),
    (∀ i, EvalIffInj A (u i)) ∧ ∀ c, cardBd2 ρ v x β₀ β c = sub161 ρ u w c := by
  choose u w hu e using fun i => scalarColumnBd ρ h (hx i) (β-β₀ i) fun m => v m i
  exact ⟨u, Matrix.of fun m i => w i m, hu, fun c => leSupLeEq4 fun i => e i c⟩
/-- 用spanBd2推出SubBotLeInt -/
theorem addEqMin (h:MatTag r) (hx: ∀ i, TagH I (x i)) :
    SubBotLeInt (pow σ (smMat5 ρ)) (cardBd2 ρ v x β₀) (sub9 ρ σ) (relCardBd ρ v x β₀) := by
  choose u w hu e using mat647 ρ v β₀ h hx
  have len: ∀ β, relCardBd ρ v x β₀ β = A.r.N (fun _:σ => ⟨A.pr PathP.zero, 0⟩) (fun i => ⟨u β i, 0⟩) (w β) :=
    fun β => by rw [relCardBd, e, relEqReal48, Real.exp_zero, one_mul, ENNReal.toReal_ofReal (NNReal.coe_nonneg _)]
  have rel: ∀ β c, ρ.M.rel (cardBd2 ρ v x β₀ β c) (pow σ (smMat5 ρ)) =
      ENNReal.ofReal (Real.exp c*relCardBd ρ v x β₀ β) := fun β c => by rw [len, e, relEqReal48]
  refine ⟨fun _ _ => le_sup_right, stepBd14 ρ v x β₀, fun c c' hc => ?_, stepBd4 ρ v x β₀, fun β β' hβ => ?_,
    fun _ => ENNReal.toReal_nonneg, rel, fun β c c' hc => ?_⟩
  · exact spanBd2 (sup_le_sup_right (ρ.monotone7 (show (⟨_, c⟩:Tag A.C) ≤ ⟨_, c'⟩ from ⟨rfl, hc⟩)) _)
  · exact ENNReal.toReal_mono (rel β 0 ▸ ENNReal.ofReal_ne_top)
      (ρ.M.relBd3 (stepBd14 ρ v x β₀ hβ le_rfl) _)
  · have low := relEqReal37 ρ (u β) (w β) (hu β) (le_refl c')
    rw [← e, sup_eq_right.2 (stepBd4 ρ v x β₀ β c'), sub_self, zero_mul, zero_add] at low
    have join := relEqReal37 ρ (u β) (w β) (hu β) hc
    have h₁:0 ≤ Real.exp c-Real.exp c' := sub_nonneg.2 (Real.exp_le_exp.2 hc)
    rw [← e, ρ.M.rel_add (B := sub9 ρ σ c') (spanBd2 le_sup_right) le_sup_right, ρ.M.relE, low,
      ENNReal.ofReal_add (by positivity) (by positivity), ← len] at join
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 join
/-- 用并定义rangeIm -/
def rangeIm (ρ:MonTag A.r) (v:Matrix σ ι ℚ) (x:ι → PathP BinIdx) (β₀:ι → ℝ) (a:ℝ):ρ.Sub σ :=
  detNeZero2 v (ρ.U ∘ fun i => ⟨A.pc (evalIffEvalIff (x i) a), a*β₀ i⟩) ⊔ pow σ (smMat5 ρ)
omit [DecidableEq σ] in
/-- 用rangeIm控制cardBd2 -/
theorem cardBdBd2 {a:ℝ} (ha:0 < a) (β:ℝ):cardBd2 ρ v x β₀ β (a*β) ≤ rangeIm ρ v x β₀ a := by
  refine sup_le (Finset.sup_le fun i _ => ?_) le_sup_right
  have e:a*β-a*(β-β₀ i) = a*β₀ i := by ring
  refine (scalarInc _ (leZeroMulLe ρ _ _ _ _ ha.le)).trans ((scalarBd6 _ _ _).trans (sup_le_sup_right ?_ _))
  rw [e]
  exact scalarBd4 v (ρ.U ∘ fun i => ⟨A.pc (evalIffEvalIff (x i) a), a*β₀ i⟩) i
omit [DecidableEq σ] in
/-- 选取有限集控制ρ.M.rel -/
theorem relBd73 (h:MatTag r) (hx: ∀ i, TagH I (x i)) {a:ℝ} (ha:0 < a) {ε:ℝ≥0∞} (hε:0 < ε) :
    ∃ B:Finset ℝ, ρ.M.rel (rangeIm ρ v x β₀ a)
      ((B.sup fun β => cardBd2 ρ v x β₀ β (a*β)) ⊔ pow σ (smMat5 ρ)) ≤ ε := by
  classical
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  choose B hB using fun i => (arEval h A (hx i)).relBd25 (fun _ => by rw [evalIffE3]) (fun _ => by rw [evalIffE3])
    ρ true ha (a*β₀ i) (hδ i)
  refine ⟨univ.biUnion fun i => (B i).image (β₀ i + ·), ?_⟩
  rw [rangeIm]
  refine (relBd12 _ _ _ _).trans ?_
  rw [ρ.M.rel_eq_zero_of_le le_sup_right, add_zero]
  refine (relBd28 _ v _ _ fun i => ?_).trans
    ((sum_le_sum fun i _ => hB i).trans ((tsum_fintype δ).ge.trans hsum.le))
  refine (scalarBd6 _ _ _).trans (sup_le_sup_right (comapSmIff3.2 (Finset.sup_le fun b hb => ?_)) _)
  refine comapSmIff3.1 (le_trans ?_ (le_sup (f := fun β => cardBd2 ρ v x β₀ β (a*β))
    (mem_biUnion.2 ⟨i, mem_univ i, mem_image_of_mem _ hb⟩)))
  refine le_sup_of_le_left (le_trans (le_of_eq ?_) (scalarBd4 v _ i))
  rw [add_sub_cancel_left, mul_add]
  rfl
/-- 核验高斯模型中的Integrable -/
theorem intgEqExp (h:MatTag r) (hx: ∀ i, TagH I (x i)) {a:ℝ} (ha:0 < a) :
    (MeasureTheory.Integrable fun β => a*Real.exp (a*β)*relCardBd ρ v x β₀ β) ∧
    (A.r.N (fun _:σ => ⟨A.pr PathP.zero, 0⟩) (fun i => ⟨A.pc (evalIffEvalIff (x i) a), a*β₀ i⟩) v:ℝ) =
      ∫ β, a*Real.exp (a*β)*relCardBd ρ v x β₀ β :=
  (addEqMin ρ v β₀ h hx).bogomolovEqAr ha (cardBdBd2 ρ v β₀ ha) (NNReal.coe_nonneg _)
    ((rel27 ρ _ _ v).trans ENNReal.ofReal_coe_nnreal.symm) fun _ => relBd73 ρ v β₀ h hx ha
end APF.FlatR.BotSupEqIic
end
end

/- P.M64606 -/
section
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR.BotSupEqIic
open SMS SMS.Sub
variable {r:CardMono (PathP BinIdx) (PathP BinIdx)} {I:Finset BinIdx} {A:InjTag r I}
  {ι σ:Type} [Fintype ι] [Fintype σ]
/-- 以Tag.map f为首项构造tag4 -/
def tag4 {C C':Type} (f:C → C'):Tag C →o Tag C' :=
  ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩
/-- 改写求ρ'.M.rel的值 -/
theorem rel82 (ρ:MonTag r) (ρ':MonTag A.r) (v:Matrix σ ι ℚ) {x:ι → PathP BinIdx} (hx: ∀ i, TagH I (x i))
    (b:ι → ℝ):ρ'.M.rel ((detNeZero2 v fun i => step1A ρ' (x i) 0 (b i)) ⊔ pow σ (smMat5 ρ')) (pow σ (smMat5 ρ')) =
      ρ.M.rel ((detNeZero2 v fun i => sub75 ρ (x i) 0 (b i)) ⊔ pow σ (ρ.K ⟨PathP.zero, 0⟩))
        (pow σ (ρ.K ⟨PathP.zero, 0⟩)) := by
  let val:Tag {y // TagH I y} →o Tag (PathP BinIdx) := tag4 Subtype.val
  let ρ₀ := ρ.pull val val
  let ρ₁ := ρ'.pull (tag4 fun y:{y // TagH I y} => A.pc y) (tag4 fun y:{y // TagH I y} => A.pr y)
  let k₀:Tag {y // TagH I y} := ⟨⟨PathP.zero, evalIff10 I⟩, 0⟩
  have steps := univIndOnGt v fun i => ρ₀.readGt ρ₁ k₀ (fun y => ⟨evalIffEvalIff (x i) y, (hx i).evalIffEvalIff y⟩) 0 (b i)
  have := MonTag.SubInfCases.ideal5 (c := 1) (fun b a m => (A.agree (val ∘ b) (val ∘ a) m (fun k => (b k).c.2)
    fun i => (a i).c.2).trans (one_mul _).symm) steps (basicEmptyGt k₀)
  rw [ENNReal.coe_one, one_mul] at this
  exact this
/-- 把秩化为relCardBd -/
theorem step37 {ρ:MonTag r} (m:EvalIffTag ρ) (ρ':MonTag A.r) (v:Matrix σ ι ℤ) {x:ι → PathP BinIdx}
    (hx: ∀ i, TagH I (x i)) (β₀:ι → ℝ) (β:ℝ) :
    FMS.rank (colSpan v fun i => (m.F (x i)).step (β-β₀ i)) = relCardBd ρ' (v.map (↑)) x β₀ β := by
  have up: ∀ i, sub75 ρ (x i) 0 (β-β₀ i) ≤ ρ.U ⟨PathP.zero, 0⟩ ⊔ ρ.K ⟨PathP.zero, 0⟩ := fun i => by
    simpa only [evalIffE3] using zeroZeroLe ρ ⟨PathP.zero, 0⟩ (evalIffEvalIff (x i)) 0 (β-β₀ i)
  rw [relCardBd, cardBd2, rel82 ρ ρ' _ hx, ← readEqRel2 m.W le_sup_right v (fun i => trEqZero2 ρ _ _ _ _) up]
  simp only [fun i => m.step (x i) (hx i).1]
end APF.FlatR.BotSupEqIic
end
end

/- P.M56179 -/
section
open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR
open MeasureTheory
variable {r:CardMono (PathP BinIdx) (PathP BinIdx)} {σ κ:Type} [Fintype σ] [DecidableEq σ] [Fintype κ]
/-- 由同余性证积可积 -/
theorem intOnEqExp (h:MatTag r) {ρ:MonTag r} (m:EvalIffTag ρ) {I:Finset BinIdx} (A:InjTag r I)
    (s:FCS BinIdx σ κ) (hs:s.IsAdmissible (TagH I)) {a:ℝ} (ha:0 < a) :
    IntegrableOn (fun β => Real.exp (a*β)*FMS.rank (colSpan s.v fun i => (m.F (s.x i)).step (β-s.β i)))
      Set.univ ∧
    evalIff22 r s a = ∫ β, a*Real.exp (a*β)*FMS.rank (colSpan s.v fun i => (m.F (s.x i)).step (β-s.β i)) := by
  obtain ⟨ρ'⟩ := A.r.hcolsMat
  obtain ⟨hi, e⟩ := BotSupEqIic.intgEqExp ρ' (s.v.map (↑)) s.β h hs.1 ha
  simp only [BotSupEqIic.step37 m ρ' s.v hs.1]
  refine ⟨integrableOn_univ.2 ((hi.const_mul a⁻¹).congr (.of_forall fun β => ?_)), Eq.trans ?_ e⟩
  · simp only [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  · exact congrArg NNReal.toReal (A.agree _ (fun i => ⟨evalIffEvalIff (s.x i) a, a*s.β i⟩) _ (fun _ => evalIff10 I)
      fun i => (hs.1 i).evalIffEvalIff a).symm
/-- 由rankmass推得tendstoGtCard -/
theorem tendstoGtCard (h:MatTag r) {ρ:MonTag r} (m:EvalIffTag ρ) {I:Finset BinIdx} (A:InjTag r I)
    (s:FCS BinIdx σ κ) (hs:s.IsAdmissible (TagH I)) :
    Tendsto (fun L:ℕ => (Fintype.card σ:ℝ)*(L*(Real.log (evalIff22 r s (1/L))-Real.log (Fintype.card σ))))
      atTop (𝓝 (integratedColRank m.F s)) := by
  set f := fun β => FMS.rank (colSpan s.v fun i => (m.F (s.x i)).step (β-s.β i)) with hf
  have deg:integratedColRank m.F s = ∫ β, (f β-if β < 0 then (Fintype.card σ:ℝ) else 0) := by
    rw [integratedColRank, dite_eq_left (Finite.of_fintype σ), Subsingleton.elim (Fintype.ofFinite σ) ‹_›]
  have top:FMS.rank (⊤ : m.W.N.Sub σ) = Fintype.card σ := by rw [FMS.rankmass, h.eNNRealLeMetric m, mul_one]
  have anti:Antitone f := fun β β' hβ =>
    FMS.powSucc (iSup_mono fun i => BotSupEqIic.scalarInc _ ((m.F (s.x i)).anti (sub_le_sub_right hβ _)))
  have le: ∀ β, f β ≤ Fintype.card σ := fun β => top ▸ FMS.powSucc le_top
  choose e he using hs.2
  rw [deg]
  refine BotSupEqIic.tendstoGtLog12 anti.measurable (fun _ => FMS.valNonneg5 _) le
    (fun a ha => (intOnEqExp h m A s hs ha).imp_left integrableOn_univ.1) ?_
  have tail: ∀ j, IntegrableOn (fun β => m.W.N.mass-FMS.rank ((m.F (s.x (e j))).step (β-s.β (e j))))
      (Set.Iio 0) := fun j => by
    have := (BotSupEqIic.intOnGtStep (m.F (s.x (e j))) (-s.β (e j))).integrable_indicator measurableSet_Iio
    refine (integrable_indicator_iff measurableSet_Iio).1 ((this.comp_sub_right (s.β (e j))).congr
      (.of_forall fun β => ?_))
    simp only [Set.indicator, Set.mem_Iio, sub_lt_iff_lt_add, neg_add_cancel]
    rfl
  refine (integrable_finsetSum univ fun j _ => tail j).mono' (measurable_const.sub anti.measurable).aestronglyMeasurable
    (.of_forall fun β => ?_)
  rw [Real.norm_of_nonneg (sub_nonneg.2 (le β)), ← top]
  exact BotSupEqIic.subLeSum5 s.v _ e he
end APF.FlatR
end
end

/- P.M36982 -/
section
open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace APF.FlatR.TagRead
open SMS.Sub
section subFinrank
variable {M:SMS.{0} ℚ} {ι ι' κ κ' μ μ':Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [Fintype μ] [Fintype μ']
/-- 用detNeZero2控制colImage -/
theorem scalarBd4 (q:Matrix μ ι ℚ) (U:ι → M.Sub Unit) (i:ι):colImage (fun m => q m i) (U i) ≤ detNeZero2 q U :=
  Finset.le_sup (f := fun i => colImage (fun m => q m i) (U i)) (mem_univ i)
/-- 推出detNeZero2 q U≤B -/
theorem bBd7 {q:Matrix μ ι ℚ} {U:ι → M.Sub Unit} {B:M.Sub μ}
    (h: ∀ i, colImage (fun m => q m i) (U i) ≤ B):detNeZero2 q U ≤ B := Finset.sup_le fun i _ => h i
/-- 用存在性刻画x -/
theorem scalarImIff {v:μ → ℚ} {U:M.Sub Unit} {x} :
    x ∈ (colImage v U).1 ↔ ∃ y, (fun _ => y) ∈ U.1 ∧ x = fun m => v m • y := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y (), hy, funext fun m => Fintype.sum_unique fun i => v m • y i⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, hy, funext fun m => Fintype.sum_unique fun _:Unit => v m • y⟩
/-- 用存在性刻画x -/
theorem arAct82 {q:Matrix μ ι ℚ} {U:ι → M.Sub Unit} {x} :
    x ∈ (detNeZero2 q U).1 ↔ ∃ y:ι → M.W, (∀ i, (fun _ => y i) ∈ (U i).1) ∧ x = arAct M.W q y := by
  classical
  constructor
  · have h:detNeZero2 q U ≤ (univ.inf fun i => (U i).comap (mat76 ℚ fun _:Unit => i)).map q := by
      refine bBd7 fun i x hx => ?_
      obtain ⟨y, hy, rfl⟩ := scalarImIff.1 hx
      refine ⟨Pi.single i y, infIff.2 fun j _ => ?_, ?_⟩
      · rw [sysActIff, arAct19]
        by_cases hj:j = i
        · subst hj; simpa using hy
        · rw [Pi.single_eq_of_ne hj]; exact (U j).1.zero_mem
      · funext m
        simp [arEqSum, Pi.single_apply]
    intro hx
    obtain ⟨y, hy, rfl⟩ := h hx
    refine ⟨y, fun i => ?_, rfl⟩
    have := infIff.1 hy i (mem_univ i)
    rwa [sysActIff, arAct19] at this
  · rintro ⟨y, hy, rfl⟩
    have:arAct M.W q y = ∑ i, fun m => q m i • y i := by funext m; simp [arEqSum]
    rw [this]
    exact (detNeZero2 q U).1.sum_mem fun i _ => scalarBd4 q U i (scalarImIff.2 ⟨_, hy i, rfl⟩)
/-- 属于(mvPIffEval p K).1的判据 -/
theorem subIff7 {p:Matrix κ μ ℚ} {K:κ → M.Sub Unit} {x} :
    x ∈ (mvPIffEval p K).1 ↔ ∀ k, (fun _ => arAct M.W p x k) ∈ (K k).1 := by
  simp only [mvPIffEval, infIff, mem_univ, forall_true_left]
  rfl
/-- 将mvPIffEval值化为pow μ K -/
theorem mat109 [DecidableEq μ] (K:M.Sub Unit):mvPIffEval (1:Matrix μ μ ℚ) (fun _ => K) = pow μ K :=
  aEqB fun x => by simp only [subIff7, arEqEval, evalSm3]
/-- 将detNeZero2值化为mvPIffEval 1 U -/
theorem mat65 [DecidableEq μ] (U:μ → M.Sub Unit):detNeZero2 (1:Matrix μ μ ℚ) U = mvPIffEval 1 U :=
  aEqB fun x => by
    simp only [subIff7, arAct82, arEqEval]
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun h => ⟨x, h, rfl⟩⟩
/-- 化简证幂为顶元 -/
theorem subEqTop3:pow μ (⊤ : M.Sub Unit) = ⊤ := aEqB fun x => by simp only [evalSm3, xMemSub, implies_true]
/-- 比较pow在U和V处 -/
theorem spanBd2 {U V:M.Sub Unit} (h:U ≤ V):pow μ U ≤ pow μ V :=
  fun _ hx => evalSm3.2 fun i => h (evalSm3.1 hx i)
/-- 改写得colImage v U≤pow μ U -/
theorem scalarBd (v:μ → ℚ) (U:M.Sub Unit):colImage v U ≤ pow μ U := by
  have h := arMemLe (fun i (_:Unit) => v i) U
  rwa [nId] at h
/-- 证明colImage保持并 -/
theorem scalarColumnIm (v:μ → ℚ) (U V:M.Sub Unit):colImage v (U ⊔ V) = colImage v U ⊔ colImage v V := SMS.Sub.subSubmodules _ U V
/-- 推出detNeZero2 q U≤pow μ A -/
theorem bBdLe (q:Matrix μ ι ℚ) {U:ι → M.Sub Unit} {A:M.Sub Unit} (h: ∀ i, U i ≤ A) :
    detNeZero2 q U ≤ pow μ A := bBd7 fun i => (scalarBd _ _).trans (spanBd2 (h i))
/-- 双向比较，将detNeZero2化为并 -/
theorem mat68 (q:Matrix μ ι ℚ) (q':Matrix μ ι' ℚ) (U:ι → M.Sub Unit) (U':ι' → M.Sub Unit) :
    detNeZero2 (Matrix.fromCols q q') (Sum.elim U U') = detNeZero2 q U ⊔ detNeZero2 q' U' := by
  refine le_antisymm (bBd7 ?_) (sup_le (bBd7 fun i => ?_) (bBd7 fun i => ?_))
  · rintro (i | i)
    exacts [(scalarBd4 q U i).trans le_sup_left, (scalarBd4 q' U' i).trans le_sup_right]
  · exact scalarBd4 (Matrix.fromCols q q') (Sum.elim U U') (.inl i)
  · exact scalarBd4 (Matrix.fromCols q q') (Sum.elim U U') (.inr i)
/-- 将mvPIffEval化为交 -/
theorem matE195 (p:Matrix κ μ ℚ) (p':Matrix κ' μ ℚ) (K:κ → M.Sub Unit) (K':κ' → M.Sub Unit) :
    mvPIffEval (Matrix.fromRows p p') (Sum.elim K K') = mvPIffEval p K ⊓ mvPIffEval p' K' :=
  aEqB fun x => by simp only [subIff7, iffIff, arEqElim, Sum.forall, Sum.elim_inl, Sum.elim_inr]
/-- 化简得mvPIffEval p K=⊤ -/
theorem top7 [IsEmpty κ] (p:Matrix κ μ ℚ) (K:κ → M.Sub Unit):mvPIffEval p K = ⊤ :=
  aEqB fun x => by simp only [subIff7, xMemSub, IsEmpty.forall_iff]
/-- 分类时用并控制detNeZero2 -/
theorem bSmulLe (q:Matrix μ ι ℚ) (q':Matrix μ ι' ℚ) {U:ι → M.Sub Unit} {U':ι' → M.Sub Unit}
    {K:M.Sub Unit} (h: ∀ i, ∃ (c:ι' → ℚ), (∀ m, q m i = ∑ j, q' m j*c j) ∧ ∀ j, c j ≠ 0 → U i ≤ U' j ⊔ K) :
    detNeZero2 q U ≤ detNeZero2 q' U' ⊔ pow μ K := by
  classical
  refine bBd7 fun i x hx => ?_
  obtain ⟨c, hc, hU⟩ := h i
  obtain ⟨y, hy, rfl⟩ := scalarImIff.1 hx
  have:(fun m => q m i • y) = ∑ j, c j • fun m => q' m j • y := by
    funext m; simp [hc, Finset.sum_smul, smul_smul, mul_comm]
  rw [this]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj:c j = 0
  · rw [hj, zero_smul]; exact Submodule.zero_mem _
  refine Submodule.smul_mem _ _ ?_
  have h₁:colImage (fun m => q' m j) (U i) ≤ detNeZero2 q' U' ⊔ pow μ K :=
    (monoE _ (hU j hj)).trans ((SMS.Sub.subSubmodules _ _ _).le.trans (sup_le_sup (scalarBd4 q' U' j) (scalarBd _ K)))
  exact h₁ (scalarImIff.2 ⟨y, hy, rfl⟩)
/-- 用下确界定义left -/
def left (κ:Type) [Fintype κ] (S:M.Sub ι):M.Sub (ι × κ) :=
  univ.inf fun k:κ => S.comap (mat76 ℚ fun i => (i, k))
/-- 用下确界定义right -/
def right (ι:Type) [Fintype ι] (T:M.Sub κ):M.Sub (ι × κ) :=
  univ.inf fun i:ι => T.comap (mat76 ℚ fun k => (i, k))
/-- 化简证属于(left κ S).1的判据 -/
theorem iffTrueLeft {S:M.Sub ι} {x}:x ∈ (left κ S).1 ↔ ∀ k, (fun i => x (i, k)) ∈ S.1 := by
  simp only [left, infIff, mem_univ, forall_true_left, sysActIff, arAct19]
/-- 用T.1刻画x∈(right ι T).1 -/
theorem iffTrueLeft2 {T:M.Sub κ} {x}:x ∈ (right ι T).1 ↔ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  simp only [right, infIff, mem_univ, forall_true_left, sysActIff, arAct19]
/-- 逐点，将S.rectProd化为交 -/
theorem singleE2 (S:M.Sub ι) (T:M.Sub κ):S.rectProd T = left κ S ⊓ right ι T := by
  refine aEqB fun x => ?_
  rw [iffIff, iffTrueLeft, iffTrueLeft2]
  refine and_congr smsIff (sysActIff.trans (smsIff.trans (forall_congr' fun i => Iff.of_eq ?_)))
  congr 1
  funext k
  exact congrFun (arAct10 Prod.swap _ (by simp) (fun p q h => ite_eq_right fun e => h (by rw [e]; rfl)) x) (k, i)
omit [Fintype μ] in
/-- 化简核对arAct的等式 -/
theorem arAct116 [DecidableEq κ] (t:Matrix μ ι ℚ) (x:ι × κ → M.W) (p:μ × κ) :
    arAct M.W (t ⊗ₖ (1:Matrix κ κ ℚ)) x p = arAct M.W t (fun i => x (i, p.2)) p.1 := by
  simp [arEqSum, Fintype.sum_prod_type, Matrix.one_apply]
omit [Fintype μ] in
/-- 化简核对arAct的等式 -/
theorem arAct115 [DecidableEq ι] (t:Matrix μ κ ℚ) (x:ι × κ → M.W) (p:ι × μ) :
    arAct M.W ((1:Matrix ι ι ℚ) ⊗ₖ t) x p = arAct M.W t (fun k => x (p.1, k)) p.2 := by
  simp [arEqSum, Fintype.sum_prod_type, Matrix.one_apply]
/-- 把左分量化为mvPIffEval -/
theorem mat382 [DecidableEq μ'] (p:Matrix κ μ ℚ) (K:κ → M.Sub Unit) :
    left μ' (mvPIffEval p K) = mvPIffEval (p ⊗ₖ (1:Matrix μ' μ' ℚ)) fun k => K k.1 :=
  aEqB fun x => by simp only [iffTrueLeft, subIff7, arAct116, Prod.forall]; exact forall_comm
/-- 把右分量化为mvPIffEval -/
theorem matE369 [DecidableEq μ] (p:Matrix κ μ' ℚ) (K:κ → M.Sub Unit) :
    right μ (mvPIffEval p K) = mvPIffEval ((1:Matrix μ μ ℚ) ⊗ₖ p) fun k => K k.2 :=
  aEqB fun x => by simp only [iffTrueLeft2, subIff7, arAct115, Prod.forall]
/-- 逐点，把左分量化为detNeZero2 -/
theorem mat328 [DecidableEq μ'] (q:Matrix μ ι ℚ) (U:ι → M.Sub Unit) :
    left μ' (detNeZero2 q U) = detNeZero2 (q ⊗ₖ (1:Matrix μ' μ' ℚ)) fun i => U i.1 := by
  refine aEqB fun x => ?_
  simp only [iffTrueLeft, arAct82]
  constructor
  · intro h
    choose y hy e using h
    exact ⟨fun i => y i.2 i.1, fun i => hy i.2 i.1, funext fun p => by rw [arAct116, ← e]⟩
  · rintro ⟨y, hy, rfl⟩ k
    exact ⟨fun i => y (i, k), fun i => hy (i, k), funext fun i => arAct116 q y (i, k)⟩
/-- 逐点，把右分量化为detNeZero2 -/
theorem matE282 [DecidableEq μ] (q:Matrix μ' ι ℚ) (U:ι → M.Sub Unit) :
    right μ (detNeZero2 q U) = detNeZero2 ((1:Matrix μ μ ℚ) ⊗ₖ q) fun i => U i.2 := by
  refine aEqB fun x => ?_
  simp only [iffTrueLeft2, arAct82]
  constructor
  · intro h
    choose y hy e using h
    exact ⟨fun i => y i.1 i.2, fun i => hy i.1 i.2, funext fun p => by rw [arAct115, ← e]⟩
  · rintro ⟨y, hy, rfl⟩ k
    exact ⟨fun i => y (k, i), fun i => hy (k, i), funext fun i => arAct115 q y (k, i)⟩
end subFinrank
/-- 选取κ满足U -/
theorem subEqBot16 {M:FMS.{0} ℚ} {B:Set (M.Sub Unit)} {ι:Type} [Fintype ι] {S:M.Sub ι}
    (h:SubCases B ι S): ∃ (κ:Type) (_:Fintype κ) (U:κ → M.Sub Unit), (∀ k, U k ∈ B ∨ U k = ⊤ ∨ U k = ⊥) ∧
      ((∃ q, S = detNeZero2 q U) ∨ ∃ p, S = mvPIffEval p U) := by
  induction h with
  | @sum κ _ _ v U hU =>
    exact ⟨κ, inferInstance, U, fun k => (hU k).imp_right .inl, .inl ⟨v, (Finset.sup_univ_eq_iSup _).symm⟩⟩
  | @ker κ _ _ _ v U hU =>
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim U fun _ => ⊥, ?_, .inr ⟨Matrix.fromRows 1 v, ?_⟩⟩
    · rintro (i | k)
      exacts [(hU i).imp_right .inl, .inr (.inr rfl)]
    · rw [matE195, ← mat65]
      congr 1
      · rw [← Finset.sup_univ_eq_iSup, detNeZero2]
        congr 1
        funext i
        congr 1
        funext m
        simp [Matrix.one_apply, Pi.single_apply]
      · exact aEqB fun x => by simp only [subIff7, sysActIff, subIff3, funext_iff, Pi.zero_apply, forall_const]
end APF.FlatR.TagRead
end
end

/- P.M36827 -/
section
open Finset (univ mem_univ)
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR.TagRead
open SMS.Sub
variable {ι κ μ:Type} [Fintype ι] [Fintype κ] [Fintype μ]
section logPos
variable {M:CMS.{0} ℚ} {A B:M.toSMS.Sub Unit} (W:SubRead M A B) (hBA:B ≤ A)
include hBA
/-- 把秩化为实数值 -/
theorem readEqRel3 {S:M.toSMS.Sub μ} (hB:pow μ B ≤ S) (hA:S ≤ pow μ A) :
    FMS.rank (W.read μ S) = (M.rel S (pow μ B)).toReal := by
  rw [FMS.rank, ← W.hReadEqBot, W.rel15 μ S _ hB hA le_rfl (spanBd2 hBA)]
/-- 改写证read与colImage换序 -/
theorem readEqIm (v:μ → ℚ) {U:M.toSMS.Sub Unit} (hU:U ≤ A) :
    W.read μ (colImage v U ⊔ pow μ B) = colImage v (W.read Unit (U ⊔ B)) := by
  have h := W.matrixSub_6 (fun i (_:Unit) => v i) (U ⊔ B) ((nId B).le.trans le_sup_right)
    ((sup_le hU hBA).trans (nId A).ge)
  have e:colImage v (U ⊔ B) ⊔ pow μ B = colImage v U ⊔ pow μ B := by
    rw [scalarColumnIm, sup_assoc, sup_eq_right.2 (scalarBd v B)]
  exact (congrArg _ e.symm).trans h
/-- 展开证read与detNeZero2换序 -/
theorem read3 (q:Matrix μ ι ℚ) {U:ι → M.toSMS.Sub Unit} (hU: ∀ i, U i ≤ A) :
    W.read μ (detNeZero2 q U ⊔ pow μ B) = detNeZero2 q fun i => W.read Unit (U i ⊔ B) := by
  classical
  have hle: ∀ i, colImage (fun m => q m i) (U i) ≤ pow μ A := fun i => (scalarBd _ _).trans (spanBd2 (hU i))
  unfold detNeZero2
  induction (univ:Finset ι) using Finset.induction_on with
  | empty => simpa using W.hReadEqBot μ
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert, sup_sup_distrib_right, W.hTBound μ _ _ le_sup_right
      (sup_le (hle i) (spanBd2 hBA)) le_sup_right (sup_le (Finset.sup_le fun j _ => hle j) (spanBd2 hBA)), ih,
      readEqIm W hBA _ (hU i)]
/-- 展开证read与mvPIffEval换序 -/
theorem read4 (p:Matrix κ μ ℚ) {K:κ → M.toSMS.Sub Unit} (hB: ∀ k, B ≤ K k) (hA: ∀ k, K k ≤ A) :
    W.read μ (pow μ A ⊓ mvPIffEval p K) = mvPIffEval p fun k => W.read Unit (K k) := by
  classical
  have hle: ∀ k, pow μ B ≤ (K k).comap fun _ m => p k m := fun k =>
    comapSmIff3.1 ((arMemLe _ B).trans ((nId B).le.trans (hB k)))
  unfold mvPIffEval
  induction (univ:Finset κ) using Finset.induction_on with
  | empty => simpa using W.hReadEqTop μ
  | insert k s hk ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_inf_distrib_left, W.readE μ _ _
      (le_inf (spanBd2 hBA) (hle k)) inf_le_left (le_inf (spanBd2 hBA) (Finset.le_inf fun j _ => hle j))
      inf_le_left, ih]
    exact congrArg (· ⊓ _) (W.matrixSub_8 _ _ ((nId B).le.trans (hB k)) ((hA k).trans (nId A).ge))
end logPos
/-- 以a i为首项构造subMemL -/
def subMemL {C ι:Type} (h:ℝ) (a:ι → C):ι → Tag C := fun i => ⟨a i, h⟩
section readA
variable {C R:Type} {r:CardMono C R} (ρ:MonTag r) {c₀:C} {r₀:R}
/-- 高斯模型中有r.TagMat u u -/
theorem leRfl13 (u:C):r.TagMat u u := fun _ _ _ _ => le_rfl
/-- 高斯模型中有r.TagMat2 τ τ -/
theorem leRfl15 (τ:R):r.TagMat2 τ τ := fun _ _ _ _ => le_rfl
/-- 按定义，把ρ.M.rel化为r.N -/
theorem rel27 [DecidableEq μ] (a:ι → Tag C) (k₀:Tag R) (q:Matrix μ ι ℚ) :
    ρ.M.rel (detNeZero2 q (ρ.U ∘ a)) (pow μ (ρ.K k₀)) = r.N (fun _ => k₀) a q := by
  have h := ρ.rel_eq a (fun _:μ => k₀) 1 q
  rwa [Matrix.one_mul, show ρ.K ∘ (fun _:μ => k₀) = fun _ => ρ.K k₀ from rfl, mat109] at h
/-- 推出ρ.U (a i)≤ρ.high a -/
theorem leSupUnivLe4 (a:ι → Tag C) (i:ι):ρ.U (a i) ≤ ρ.high a := Finset.le_sup (f := ρ.U ∘ a) (mem_univ i)
/-- 推出ρ.low b≤ρ.K (b k) -/
theorem lowBd (b:κ → Tag R) (k:κ):ρ.low b ≤ ρ.K (b k) := Finset.inf_le (f := ρ.K ∘ b) (mem_univ k)
/-- 用并控制ρ.U -/
theorem lowSupLeSupLeftLe {u:C} (h:r.TagMat u c₀) (c:ℝ) (k₀:Tag R):ρ.U ⟨u, c⟩ ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K k₀ :=
  (ρ.lowBd2 h c fun _:Unit => k₀).trans (sup_le_sup_left (lowBd ρ (fun _:Unit => k₀) ()) _)
/-- 按定义证函数属于(ρ.high a).1 -/
theorem arActMem6 (a:ι → Tag C) (q:Matrix μ ι ℚ) (p:Matrix κ μ ℚ) (k:κ) {x}
    (hx:x ∈ (detNeZero2 q (ρ.U ∘ a)).1):(fun _ => arAct _ p x k) ∈ (ρ.high a).1 :=
  evalSm3.1 (arMemLe p _ ⟨x, bBdLe q (leSupUnivLe4 ρ a) hx, rfl⟩) k
variable {a:ι → C} {b:κ → R} (ha: ∀ i, r.TagMat (a i) c₀) (hb: ∀ k, r.TagMat2 (b k) r₀)
  (q:Matrix μ ι ℚ) (p:Matrix κ μ ℚ)
include hb in
/-- 用mvPIffEval控制交 -/
theorem subBd8 :
    detNeZero2 q (ρ.U ∘ subMemL 0 a) ⊓ pow μ (ρ.K ⟨r₀, 0⟩) ≤ mvPIffEval p (ρ.K ∘ subMemL 0 b) := fun x hx =>
  subIff7.2 fun k => ρ.tagIsGLBLe (hb k) 0 (subMemL 0 a)
    ⟨evalSm3.1 (arMemLe p _ ⟨x, hx.2, rfl⟩) k, arActMem6 ρ _ q p k hx.1⟩
include hb in
/-- 双向比较，将和写作r.N值 -/
theorem subMem26 [DecidableEq μ] :
    r.N (subMemL 0 b) (subMemL 0 a) (p*q) +
      ρ.M.rel (detNeZero2 q (ρ.U ∘ subMemL 0 a) ⊓ mvPIffEval p (ρ.K ∘ subMemL 0 b)) (pow μ (ρ.K ⟨r₀, 0⟩)) =
      r.N (subMemL 0 fun _ => r₀) (subMemL 0 a) q := by
  have h₀ := subBd8 ρ (a := a) hb q p
  rw [← ρ.rel_eq, show subMemL 0 (fun _:μ => r₀) = fun _ => ⟨r₀, 0⟩ from rfl, ← rel27 ρ,
    ← ρ.M.rel_inf (detNeZero2 q _) (pow μ _), ρ.M.rel_add (le_inf inf_le_left h₀) inf_le_left, ρ.M.rel_inf]
  congr 1
  refine ρ.M.rel3 (le_antisymm ?_ (inf_le_inf_left _ inf_le_right))
  exact le_inf inf_le_left (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
include ha hb in
/-- 用交与并展开交 -/
theorem subMem27 :
    (detNeZero2 q (ρ.U ∘ subMemL 0 a) ⊔ pow μ (ρ.K ⟨r₀, 0⟩)) ⊓ mvPIffEval p (fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) =
      detNeZero2 q (ρ.U ∘ subMemL 0 a) ⊓ mvPIffEval p (ρ.K ∘ subMemL 0 b) ⊔ pow μ (ρ.K ⟨r₀, 0⟩) := by
  have hK:pow μ (ρ.K ⟨r₀, 0⟩) ≤ mvPIffEval p fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := fun x hx =>
    subIff7.2 fun k => (le_sup_right:ρ.K ⟨r₀, 0⟩ ≤ _) (evalSm3.1 (arMemLe p _ ⟨x, hx, rfl⟩) k)
  rw [sup_comm, sup_inf_assoc_of_le _ hK, sup_comm]
  congr 1
  refine aEqB fun x => and_congr_right fun hx => subIff7.trans (Iff.trans (forall_congr' fun k => ?_) subIff7.symm)
  have hy := arActMem6 ρ _ q p k hx
  revert hy
  generalize (fun _:Unit => arAct _ p x k) = y
  intro hy
  constructor
  · intro h
    obtain ⟨u, hu, z, hz, rfl⟩ := addIff3.1 h
    refine (ρ.K ⟨b k, 0⟩).1.add_mem hu.2
      (ρ.tagIsGLBLe (hb k) 0 (fun o:Option ι => o.elim ⟨c₀, 0⟩ (subMemL 0 a)) ⟨hz, ?_⟩)
    have h₁:ρ.high (subMemL 0 a) ≤ ρ.high fun o:Option ι => o.elim ⟨c₀, 0⟩ (subMemL 0 a) :=
      Finset.sup_le fun i _ => leSupUnivLe4 ρ (fun o:Option ι => o.elim ⟨c₀, 0⟩ (subMemL 0 a)) (some i)
    have h₂ := leSupUnivLe4 ρ (fun o:Option ι => o.elim ⟨c₀, 0⟩ (subMemL 0 a)) none hu.1
    simpa using Submodule.sub_mem _ (h₁ hy) h₂
  · intro h
    let β:Bool → Tag R := fun o => if o then ⟨r₀, 0⟩ else ⟨b k, 0⟩
    have h₁:ρ.high (subMemL 0 a) ≤ ρ.U ⟨c₀, 0⟩ ⊔ ρ.low β := Finset.sup_le fun i _ => ρ.lowBd2 (ha i) 0 β
    obtain ⟨u, hu, z, hz, rfl⟩ := addIff3.1 (h₁ hy)
    refine addIff3.2 ⟨u, ⟨hu, ?_⟩, z, lowBd ρ β true hz, rfl⟩
    simpa using Submodule.sub_mem (ρ.K ⟨b k, 0⟩).1 h (lowBd ρ β false hz)
/-- 由SubRead构造AMAlg -/
abbrev AMAlg (c₀:C) (r₀:R) := SubRead ρ.M (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩)
variable {ρ} (W:AMAlg ρ c₀ r₀)
/-- 由W.read构造evalNe -/
def evalNe (u:C):W.N.Sub Unit := W.read Unit (ρ.U ⟨u, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)
/-- 由W.read构造cardEqLinMap -/
def cardEqLinMap (τ:R):W.N.Sub Unit := W.read Unit (ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)
/-- 改写得evalNe W c₀=⊤ -/
theorem evalNeEqTop:evalNe W c₀ = ⊤ := by rw [evalNe, ← W.hReadEqTop Unit, nId]
/-- 由同余性证cardEqLinMap为底元 -/
theorem bot18:cardEqLinMap W r₀ = ⊥ :=
  (congrArg _ ((sup_eq_right.2 inf_le_right).trans (nId _).symm)).trans (W.hReadEqBot Unit)
include ha hb in
/-- 将FMS.rank化为差 -/
theorem evalNeSubMem2 :
    FMS.rank (M := W.N) (detNeZero2 q (fun i => evalNe W (a i)) ⊓ mvPIffEval p fun k => cardEqLinMap W (b k)) =
      r.N (subMemL 0 fun _ => r₀) (subMemL 0 a) q-r.N (subMemL 0 b) (subMemL 0 a) (p*q) := by
  classical
  have hU: ∀ i, (ρ.U ∘ subMemL 0 a) i ≤ ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := fun i => lowSupLeSupLeftLe ρ (ha i) 0 _
  have hX := sup_le (bBdLe q hU) (spanBd2 le_sup_right)
  have hK:pow μ (ρ.K ⟨r₀, 0⟩) ≤ mvPIffEval p fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := fun x hx =>
    subIff7.2 fun k => (le_sup_right:ρ.K ⟨r₀, 0⟩ ≤ _) (evalSm3.1 (arMemLe p _ ⟨x, hx, rfl⟩) k)
  have h₁ := read3 W le_sup_right q hU
  have h₂ := read4 W le_sup_right p (K := fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)
    (fun _ => le_sup_right) fun _ => sup_le_sup_right inf_le_left _
  have h₃ := subMem26 ρ (a := a) hb q p
  unfold evalNe cardEqLinMap
  erw [← h₁]
  rw [← h₂, ← W.readE μ _ _ le_sup_right hX (le_inf (spanBd2 le_sup_right) hK) inf_le_left, ← inf_assoc,
    inf_eq_left.2 hX, subMem27 ρ ha hb, readEqRel3 W le_sup_right le_sup_right
      ((sup_le_sup_right inf_le_left _).trans hX), ρ.M.relE, eq_sub_iff_add_eq']
  have hfin := (ENNReal.add_ne_top.1 (h₃.trans_ne ENNReal.coe_ne_top)).2
  rw [← ENNReal.coe_toReal, ← ENNReal.coe_toReal, ← h₃, ENNReal.toReal_add ENNReal.coe_ne_top hfin]
include ha in
/-- 把秩化为r.N -/
theorem evalNeSubMem:FMS.rank (M := W.N) (detNeZero2 q fun i => evalNe W (a i)) = r.N (subMemL 0 fun _ => r₀) (subMemL 0 a) q := by
  have h := evalNeSubMem2 (b := (Empty.elim:Empty → R)) ha (fun k => k.elim) q 0 W
  rwa [top7, inf_top_eq, Matrix.zero_mul, r.zero, NNReal.coe_zero, sub_zero] at h
include hb in
/-- 将FMS.rank化为差 -/
theorem subMat [DecidableEq μ]:FMS.rank (M := W.N) (mvPIffEval p fun k => cardEqLinMap W (b k)) =
    r.N (subMemL 0 fun _ => r₀) (subMemL 0 fun _ => c₀) (1:Matrix μ μ ℚ)-r.N (subMemL 0 b) (subMemL 0 fun _ => c₀) p := by
  have h := evalNeSubMem2 (a := fun _:μ => c₀) (fun _ => leRfl13 c₀) hb 1 p W
  rwa [evalNeEqTop, mat65, mat109, subEqTop3, top_inf_eq, Matrix.mul_one] at h
end readA
end APF.FlatR.TagRead
end
end

/- P.M07535 -/
section
open Bornology Real
noncomputable section
namespace APF.FlatR.SinCosTh
variable {V V':Type} [Fintype V] [Fintype V'] {θ:ℝ}
/-- 线性组合，把和化为商 -/
theorem maxEqAdd2 (a b c:ℝ) :
    max a (max b c)+max (-a) (max (-b) (-c)) = (|a-b| + |b-c| + |c-a|)/2 := by
  simp only [max_def, abs]
  split_ifs <;> linarith
/-- 把和化为商 -/
theorem rangeEqSin (p q r:EuPl) (θ:ℝ) :
    valEqZero7 (Set.range ![p, q, r]) θ+valEqZero7 (Set.range ![p, q, r]) (θ+π) =
      (|cosSin θ (p-q)| + |cosSin θ (q-r)| + |cosSin θ (r-p)|)/2 := by
  simp only [rangeEqMax5, cosSin2, cosSinE, maxEqAdd2]
/-- 分类，把valEqZero7化为最大值 -/
theorem rangeEqMax6 {a a' c c' L:ℝ} (ha:a ≤ a') (hc:c ≤ c') (h:0 ≤ cos θ) :
    valEqZero7 (Set.range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) θ =
      max (cosSin θ !₂[a', 0]) (cosSin θ !₂[c', L]) := by
  refine le_antisymm (rangeLeC fun i => ?_) (max_le
    (cosLeRange ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 1 θ)
    (cosLeRange ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 3 θ))
  have h1:cosSin θ !₂[a, 0] ≤ cosSin θ !₂[a', 0] := by
    simpa only [cosEqCos, add_le_add_iff_right] using mul_le_mul_of_nonneg_right ha h
  have h2:cosSin θ !₂[c, L] ≤ cosSin θ !₂[c', L] := by
    simpa only [cosEqCos, add_le_add_iff_right] using mul_le_mul_of_nonneg_right hc h
  fin_cases i
  exacts [h1.trans (le_max_left _ _), le_max_left _ _, h2.trans (le_max_right _ _), le_max_right _ _]
/-- 分类，把valEqZero7化为最大值 -/
theorem rangeEqMax2 {a a' c c' L:ℝ} (ha:a ≤ a') (hc:c ≤ c') (h:cos θ ≤ 0) :
    valEqZero7 (Set.range ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]]) θ =
      max (cosSin θ !₂[a, 0]) (cosSin θ !₂[c, L]) := by
  refine le_antisymm (rangeLeC fun i => ?_) (max_le
    (cosLeRange ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 0 θ)
    (cosLeRange ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] 2 θ))
  have h1:cosSin θ !₂[a', 0] ≤ cosSin θ !₂[a, 0] := by
    simpa only [cosEqCos, add_le_add_iff_right] using mul_le_mul_of_nonpos_right ha h
  have h2:cosSin θ !₂[c', L] ≤ cosSin θ !₂[c, L] := by
    simpa only [cosEqCos, add_le_add_iff_right] using mul_le_mul_of_nonpos_right hc h
  fin_cases i
  exacts [le_max_left _ _, h1.trans (le_max_left _ _), le_max_right _ _, h2.trans (le_max_right _ _)]
/-- 核对range对valEqZero7的影响 -/
theorem range68 (k:V → EuPl) {a a' d:ℝ} (h: ∀ i, -d ≤ k i 1) (ha: ∃ i, k i 0 = a)
    (ha': ∃ i, k i 0 = a') (hθ:0 ≤ sin θ) :
    valEqZero7 (Set.range (Sum.elim k ![!₂[a, -d], !₂[a', -d]])) θ = valEqZero7 (Set.range k) θ := by
  have corner: ∀ x:ℝ, (∃ i, k i 0 = x) → cosSin θ !₂[x, -d] ≤ valEqZero7 (Set.range k) θ := by
    rintro _ ⟨i, rfl⟩
    refine le_trans ?_ (cosLeRange k i θ)
    rw [cosEqCos, cosSin]
    exact add_le_add_right (mul_le_mul_of_nonneg_right (h i) hθ) _
  have:Nonempty V := ⟨ha.choose⟩
  refine le_antisymm (rangeLeC ?_)
    (rangeLeC fun i => cosLeRange (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inl i) θ)
  rintro (i | i)
  · exact cosLeRange k i θ
  · fin_cases i
    exacts [corner a ha, corner a' ha']
/-- 分类，把valEqZero7化为最大值 -/
theorem rangeEqMax3 (k:V → EuPl) {a a' d:ℝ} (h: ∀ i, a ≤ k i 0 ∧ k i 0 ≤ a' ∧ -d ≤ k i 1)
    (hθ:sin θ ≤ 0) :
    valEqZero7 (Set.range (Sum.elim k ![!₂[a, -d], !₂[a', -d]])) θ =
      max (cosSin θ !₂[a, -d]) (cosSin θ !₂[a', -d]) := by
  refine le_antisymm (rangeLeC ?_) (max_le
    (cosLeRange (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inr 0) θ)
    (cosLeRange (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) (.inr 1) θ))
  rintro (i | i)
  · obtain ⟨h1, h2, h3⟩ := h i
    have hs := mul_le_mul_of_nonpos_right h3 hθ
    rw [Sum.elim_inl, cosEqCos, cosEqCos, cosSin]
    rcases le_total 0 (cos θ) with hc | hc
    · exact le_max_of_le_right (add_le_add (mul_le_mul_of_nonneg_right h2 hc) hs)
    · exact le_max_of_le_left (add_le_add (mul_le_mul_of_nonpos_right h1 hc) hs)
  · fin_cases i
    exacts [le_max_left _ _, le_max_right _ _]
/-- 用最大值控制cosSin θ p -/
theorem cosLeMax {p:EuPl} {H:ℝ} (h0:p 0*cos θ ≤ 0) (h1:0 ≤ p 1) (h2:p 1 ≤ H) :
    cosSin θ p ≤ max (cosSin θ 0) (cosSin θ !₂[0, H]) := by
  rw [cosEqZero, cosEqCos, cosSin]
  rcases le_total 0 (sin θ) with hs | hs
  · exact le_max_of_le_right (by linarith [mul_le_mul_of_nonneg_right h2 hs])
  · exact le_max_of_le_left (by linarith [mul_nonpos_of_nonneg_of_nonpos h1 hs])
/-- 双向比较证valEqZero7保持减法 -/
theorem range51 (y:V → EuPl) {u v:V} {H:ℝ} (hu:y u = 0) (hvAux:y v = !₂[0, H])
    (hy: ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ H) (b:EuPl) (hb:b 0 ≤ 0 ∧ 0 ≤ b 1 ∧ b 1 ≤ H) (θ:ℝ) :
    valEqZero7 (Set.range fun o:Option V => o.elim b y) θ-valEqZero7 (Set.range y) θ =
      valEqZero7 (Set.range ![0, !₂[0, H], b]) θ-valEqZero7 (Set.range ![0, !₂[0, H]]) θ := by
  have:Nonempty V := ⟨u⟩
  have edge7:max (cosSin θ 0) (cosSin θ !₂[0, H]) ≤ valEqZero7 (Set.range y) θ :=
    max_le (hu ▸ cosLeRange y u θ) (hvAux ▸ cosLeRange y v θ)
  rw [rangeEqMax4, rangeEqMax5, rangeEqMax, ← max_assoc]
  rcases le_total 0 (cos θ) with hc | hc
  · have hle := cosLeMax (θ := θ) (mul_nonpos_of_nonpos_of_nonneg hb.1 hc) hb.2.1 hb.2.2
    rw [max_eq_right (hle.trans edge7), max_eq_left hle, sub_self, sub_self]
  · have heq:valEqZero7 (Set.range y) θ = max (cosSin θ 0) (cosSin θ !₂[0, H]) :=
      le_antisymm (rangeLeC fun w =>
        cosLeMax (mul_nonpos_of_nonneg_of_nonpos (hy w).1 hc) (hy w).2.1 (hy w).2.2) edge7
    rw [heq, max_comm]
/-- 线性组合得s*cos θ≤sin θ -/
theorem cosLeSin {s:ℝ} (hs:0 ≤ s) (h1:min s (π/2) ≤ θ) (h2:θ ≤ π/2):s*cos θ ≤ sin θ := by
  rcases h2.eq_or_lt with rfl | hlt
  · simp
  have hMinLeIffE:s ≤ θ := (min_le_iff.1 h1).resolve_right (not_le.2 hlt)
  have hcos:0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hlt⟩
  have htan := hMinLeIffE.trans (le_tan (hs.trans hMinLeIffE) hlt)
  rwa [tan_eq_sin_div_cos, le_div_iff₀ hcos] at htan
/-- 比较cosSin第2参数的影响 -/
theorem cosBd4 {p:EuPl} {ϖ Y H:ℝ} (hH:0 < H) (hϖ:0 ≤ ϖ) (hY:0 ≤ Y)
    (hp:p 1 = 0 ∧ -ϖ ≤ p 0 ∧ p 0 ≤ Y) (h1:min (Y/H) (π/2) ≤ θ) (h2:θ ≤ π-min (ϖ/H) (π/2)) :
    cosSin θ p ≤ cosSin θ !₂[0, H] := by
  rw [cosEqCos, cosSin, hp.1, zero_mul, zero_mul, add_zero, zero_add]
  rcases le_total θ (π/2) with hθ | hθ
  · have equationA := cosLeSin (div_nonneg hY hH.le) h1 hθ
    have h0:0 ≤ θ := (le_min (div_nonneg hY hH.le) pi_div_two_pos.le).trans h1
    have hc:0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_div_two_pos], hθ⟩
    rw [div_mul_eq_mul_div, div_le_iff₀' hH] at equationA
    exact (mul_le_mul_of_nonneg_right hp.2.2 hc).trans equationA
  · have equationA := cosLeSin (θ := π-θ) (div_nonneg hϖ hH.le) (by linarith) (by linarith)
    have h0:0 ≤ min (ϖ/H) (π/2) := le_min (div_nonneg hϖ hH.le) pi_div_two_pos.le
    have hc:cos θ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hθ (by linarith [pi_div_two_pos])
    rw [cos_pi_sub, sin_pi_sub, div_mul_eq_mul_div, div_le_iff₀' hH] at equationA
    linarith [mul_le_mul_of_nonpos_right hp.2.1 hc]
/-- 比较valEqZero7第1参数的影响 -/
theorem rangeBd19 (base:V → EuPl) (k:V' → EuPl) (t:EuPl) (h0: ∃ i, k i = 0) (θ:ℝ) :
    valEqZero7 (Set.range fun o:Option V => o.elim t base) θ ≤ valEqZero7 (Set.range (Sum.elim base fun i => t+k i)) θ := by
  obtain ⟨i, hi⟩ := h0
  refine rangeLeC ?_
  rintro (_ | v)
  · simpa [hi] using cosLeRange (Sum.elim base fun i => t+k i) (.inr i) θ
  · exact cosLeRange (Sum.elim base fun i => t+k i) (.inl v) θ
/-- 用valEqZero7控制和 -/
theorem rangeBd20 [Nonempty V'] (base:V → EuPl) (k:V' → EuPl) (t:EuPl)
    (h: ∀ v, cosSin θ (base v) ≤ cosSin θ t) :
    valEqZero7 (Set.range fun o:Option V => o.elim t base) θ+valEqZero7 (Set.range k) θ ≤
      valEqZero7 (Set.range (Sum.elim base fun i => t+k i)) θ := by
  have h1:valEqZero7 (Set.range fun o:Option V => o.elim t base) θ ≤ cosSin θ t := by
    refine rangeLeC ?_
    rintro (_ | v)
    exacts [le_rfl, h v]
  have h2:valEqZero7 (Set.range k) θ ≤ valEqZero7 (Set.range (Sum.elim base fun i => t+k i)) θ-cosSin θ t :=
    rangeLeC fun i => by
      rw [le_sub_iff_add_le', ← cosSin3]
      exact cosLeRange (Sum.elim base fun i => t+k i) (.inr i) θ
  linarith
omit [Fintype V'] in
/-- 用δ控制valEqZero7 -/
theorem rangeBd9 [Nonempty V'] {k:V' → EuPl} {δ:ℝ} (hk: ∀ i, ‖k i‖ ≤ δ) (θ:ℝ) :
    valEqZero7 (Set.range k) θ ≤ δ :=
  rangeLeC fun i => (le_abs_self _).trans ((cosLeNorm θ _).trans (hk i))
omit [Fintype V'] in
/-- 用δ*s控制valEqZero7 -/
theorem rangeLeMul5 [Nonempty V'] {k:V' → EuPl} {δ s:ℝ} (hk: ∀ i, k i 0 ≤ 0 ∧ ‖k i‖ ≤ δ) (h0:0 ≤ θ)
    (h1:θ ≤ s) (h2:θ ≤ π/2):valEqZero7 (Set.range k) θ ≤ δ*s := by
  refine rangeLeC fun i => ?_
  have hc:0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_div_two_pos], h2⟩
  have hs:0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_div_two_pos])
  have hk1Aux:k i 1 ≤ δ := (le_abs_self _).trans ((PiLp.norm_apply_le (k i) 1).trans (hk i).2)
  have hδ:0 ≤ δ := (norm_nonneg _).trans (hk i).2
  have := mul_le_mul hk1Aux ((sin_le h0).trans h1) hs hδ
  rw [cosSin]
  linarith [mul_nonpos_of_nonpos_of_nonneg (hk i).1 hc]
end APF.FlatR.SinCosTh
end
end
