import Conjectures.Goldbach.AlreadRationalRadical.BinaryFormCoordinates

/-! 以有限坐标的置换描述样本重排，研究配对变量及其分布。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M17294 -/
section
open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
open Classical in
/-- 用交定义rectProd -/
def SMS.Sub.rectProd {R:Type} [CommRing R] {M:SMS.{u} R} {ι κ:Type} [Fintype ι] [Fintype κ]
    (S:M.Sub ι) (T:M.Sub κ):M.Sub (ι × κ) :=
  (SMS.Sub.pi fun _:κ => S) ⊓
    (SMS.Sub.pi fun _:ι => T).comap fun (p:κ × ι) (q:ι × κ) => if p = q.swap then 1 else 0
variable {N:Type} [CoordAlph N] [DecidableEq N] {K:Type} [Field K]
/-- 用上确界定义colSpan -/
def colSpan {M:FMS.{u} K} {ρ κ:Type} [Fintype ρ] (v:Matrix ρ κ ℤ) (U:κ → M.Sub Unit) :
    M.Sub ρ :=
  ⨆ i, SMS.Sub.colImage (fun j => (v j i:K)) (U i)
open Classical in
/-- 给出高斯模型条件 -/
def integratedColRank {M:FMS.{u} K} (F:PathP N → M.F):ColFunct N := fun {ρ _} s =>
  if h:Finite ρ then
    haveI := @Fintype.ofFinite ρ h
    ∫ b, (FMS.rank (colSpan s.v fun i => (F (s.x i)).step (b-s.β i)) -
      if b < 0 then (Fintype.card ρ:ℝ) else 0)
  else 0
/-- 用条件集定义stepSubspsOn -/
def stepSubspsOn {M:FMS.{u} K} (Q:PathP N → Prop) (F:PathP N → M.F) (I:Finset N) :
    Set (M.Sub Unit) :=
  {U | ∃ x a, Q x ∧ x.IsFilOn I ∧ U = (F x).step a}
/-- 将FMS.rank化为积 -/
def IndepMultiply {M:FMS.{u} K} (Q:PathP N → Prop) (F:PathP N → M.F):Prop :=
  ∀ (I I':Finset N), Disjoint I I' → ∀ {ι κ:Type} [Fintype ι] [Fintype κ]
    (S:M.Sub ι) (T:M.Sub κ), SMS.GeneratedBy (stepSubspsOn Q F I) ι S → SMS.GeneratedBy (stepSubspsOn Q F I') κ T →
    FMS.rank (M := M) (S.rectProd T) = FMS.rank S*FMS.rank T
/-- 将秩写作bivariateTail值 -/
def HasGsLaw {M:FMS.{u} K} (Q:PathP N → Prop) (F:PathP N → M.F):Prop :=
  ∀ (I:Finset N) (x x':PathP N), Q x → Q x' → PathP.OnChain I x x' → ∀ p q r:ℝ,
    p^2 = PathP.entProfilePair I x x → p*q = PathP.entProfilePair I x x' →
    q^2+r^2 = PathP.entProfilePair I x' x' →
    ∀ a b, FMS.rank (M := M) ((F x).step a ⊓ (F x').step b) = bivariateTail p q r a b
open RMA in
/-- BinGauss含M及质量 -/
structure BinGauss where
  M:FMS.{0} ℚ
  mass:M.mass = 1
  F:PathP BinIdx → M.F
  move: ∀ {ρ κ:Type} [Fintype ρ] [Fintype κ] (v:Matrix ρ κ ℤ) (x:κ → PathP BinIdx) (a:κ → ℝ)
    (g:Equiv.Perm (SampSpace BinIdx)), (∀ i, (x i).IsNonnegativeFil) → IsRenaming g →
    FMS.rank (colSpan v fun i => (F ((x i).move g)).step (a i)) =
      FMS.rank (colSpan v fun i => (F (x i)).step (a i))
  normal:HasGsLaw PathP.IsNonnegativeFil F
  add: ∀ (I I':Finset BinIdx) (x x':PathP BinIdx), x.IsNonnegativeFil → x'.IsNonnegativeFil → x.IsFilOn I → x'.IsFilOn I' →
    Disjoint I I' → F (x.add x') = (APF.RMA.box (F x) (F x'))
  prod:IndepMultiply PathP.IsNonnegativeFil F
  Δ:ℕ → ColFunct BinIdx
  primeDefectAxioms:PrAxioms PathP.IsNonnegativeFil (integratedColRank F) Δ
/-- 要求高斯模型中BinGauss非空 -/
def HasBinModel:Prop := Nonempty BinGauss
end APF
end
end

/- P.M14778 -/
section
noncomputable section
namespace APF.FlatR.KernelsElements
open SMS SMS.Sub FMS
universe u
variable {R:Type} [CommRing R] {ι ι' κ μ:Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]
section Elements
variable {M:SMS.{u} R}
/-- 属于(S.rectProd T).1的判据 -/
theorem iffSwap {S:M.Sub ι} {T:M.Sub κ} {x:ι × κ → M.W} :
    x ∈ (S.rectProd T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  refine and_congr smsIff (sysActIff.trans ?_)
  rw [arAct10 Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact smsIff
/-- 把T.rectProd化为逆像 -/
theorem comapSm47 (S:M.Sub ι) (T:M.Sub κ):T.rectProd S = (S.rectProd T).comap (selA R (Equiv.prodComm ι κ)) :=
  aEqB fun _ => iffSwap.trans <| and_comm.trans <| Iff.symm <| comapSmIff2.trans iffSwap
/-- 逐点证rectProd为底元 -/
theorem subEqBot14 (T:M.Sub κ):(⊥ : M.Sub ι).rectProd T = ⊥ :=
  bot_unique fun _ hx => subIff3.2 <| funext fun p => congrFun (subIff3.1 ((iffSwap.1 hx).1 p.2)) p.1
open Classical in
/-- 按条件分段定义mat653 -/
def mat653 (κ:Type) (t:Matrix ι' ι R):Matrix (ι' × κ) (ι × κ) R :=
  fun p q => if p.2 = q.2 then t p.1 q.1 else 0
omit [Fintype ι'] in
/-- 逐项核对arAct的等式 -/
theorem arAct98 (t:Matrix ι' ι R) (x:ι × κ → M.W) (p:ι' × κ) :
    arAct M.W (mat653 κ t) x p = arAct M.W t (fun i => x (i, p.2)) p.1 := by
  rw [arEqSum, arEqSum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single p.2 (fun k _ hk => by simp [mat653, hk.symm]) (by simp)]
  simp [mat653]
/-- 逐点，将映射写作X.map值 -/
theorem mat685 (s:Matrix μ ι' R) (t:Matrix ι' ι R) (X:M.Sub (ι × κ)) :
    (X.map (mat653 κ t)).map (mat653 κ s) = X.map (mat653 κ (s*t)) := by
  have mul: ∀ x:ι × κ → M.W,
      arAct M.W (mat653 κ s) (arAct M.W (mat653 κ t) x) = arAct M.W (mat653 κ (s*t)) x := fun x => by
    funext p
    simp only [arAct98, arActE]
  refine aEqB fun y => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (mul x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, mul x⟩
/-- 用rectProd控制映射 -/
theorem matBd47 (t:Matrix ι' ι R) (S:M.Sub ι) (T:M.Sub κ) :
    (S.rectProd T).map (mat653 κ t) ≤ (S.map t).rectProd T := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨col, row⟩ := iffSwap.1 hx
  simp only [iffSwap, arAct98]
  refine ⟨fun k => ⟨_, col k, rfl⟩, fun j => ?_⟩
  rw [show (fun k => arAct M.W t (fun i => x (i, k)) j) = ∑ i, t j i • fun k => x (i, k) from
    funext fun k => by simp [arEqSum]]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (row i)
/-- 计算rectProd在底元处的值 -/
theorem comapSm35 (t:Matrix ι' ι R) (S:M.Sub ι) (T:M.Sub κ) :
    S.rectProd T ⊓ comap (mat653 κ t) ⊥ = (S ⊓ comap t ⊥).rectProd T :=
  aEqB fun x => by
    simp only [iffIff, iffSwap, sysActIff, subIff3, funext_iff, arAct98, forall_and, Prod.forall,
      Pi.zero_apply]
    rw [forall_comm (α := ι')]
    tauto
/-- 化简证计算map在底元处的值 -/
theorem matEqSm4 [DecidableEq μ] [DecidableEq ι'] (k:Matrix μ ι R) (p:Matrix ι' ι R) (n:M.Sub ι) :
    n.map (Matrix.fromRows k p) ⊓ comap (Matrix.fromCols (1:Matrix μ μ R) (0:Matrix μ ι' R)) ⊥ =
      ((n ⊓ comap k ⊥).map p).map (Matrix.fromRows (0:Matrix μ ι' R) (1:Matrix ι' ι' R)) := by
  rw [← comapSm2, comapEqV, hIdL]
  simp only [Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.fromRows_mul]
  have statement_eq_proof_type: ∀ x ∈ (n ⊓ comap k ⊥).1,
      arAct M.W (Matrix.fromRows k p) x = arAct M.W (Matrix.fromRows (0:Matrix μ ι R) p) x := fun x hx => by
    rw [arEqElim, arEqElim, arEqZero, subIff3.1 (sysActIff.1 hx.2)]
  exact aEqB fun y => exists_congr fun x => and_congr_right fun hx => by rw [statement_eq_proof_type x hx]
/-- 将n的底元值化为n -/
theorem comapSm62 (k:Matrix μ ι R) (p:Matrix ι' ι R) (n:M.Sub ι) :
    n ⊓ comap k ⊥ ⊓ comap p ⊥ = n ⊓ comap (Matrix.fromRows k p) ⊥ :=
  aEqB fun x => by
    simp only [iffIff, sysActIff, subIff3, arEqElim, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, and_assoc]
/-- 逐点证逆像为底元 -/
theorem comapSubm12 [DecidableEq ι'] :
    comap (M := M) (Matrix.fromRows (0:Matrix μ ι' R) (1:Matrix ι' ι' R)) ⊥ = ⊥ :=
  bot_unique fun x hx => subIff3.2 <| funext fun i => by
    simpa [arEqElim] using congrFun (subIff3.1 (sysActIff.1 hx)) (.inr i)
end Elements
section absSubNonpos
variable {M:FMS.{u} R}
/-- 核对rectProd对秩的影响 -/
theorem single32 (S:M.Sub ι) (T:M.Sub κ):rank (M := M) (T.rectProd S) = rank (M := M) (S.rectProd T) := by
  rw [comapSm47, comapSel]
/-- 将rank化为积 -/
def SingleH (T:M.Sub κ) (S:M.Sub ι):Prop := rank (M := M) (S.rectProd T) = rank S*rank T
/-- 将rank化为和 -/
theorem matComapSm2 (t:Matrix ι' ι R) (S:M.Sub ι) (T:M.Sub κ) :
    rank (M := M) (S.rectProd T) =
      rank (M := M) ((S.rectProd T).map (mat653 κ t))+rank (M := M) ((S ⊓ comap t ⊥).rectProd T) := by
  rw [← comapSm35, ← rankMapKer]
/-- 用和控制秩 -/
theorem comapLeLeft (t:Matrix ι' ι R) (S:M.Sub ι) (T:M.Sub κ) :
    rank (M := M) (S.rectProd T) ≤ rank (M := M) ((S.map t).rectProd T)+rank (M := M) ((S ⊓ comap t ⊥).rectProd T) := by
  rw [matComapSm2 t]
  exact add_le_add_left (strictrank.monotone (matBd47 t S T)) _
variable {T:M.Sub κ}
/-- 线性组合，将rank化为积 -/
theorem mat512 (t:Matrix ι' ι R) {S:M.Sub ι} (hS:SingleH T S) (hK:SingleH T (S ⊓ comap t ⊥)) :
    rank (M := M) ((S.rectProd T).map (mat653 κ t)) = rank (M := M) (S.map t)*rank T := by
  have e := matComapSm2 t S T
  rw [hS, hK, rankMapKer t S] at e
  linarith
/-- 用秩控制积 -/
theorem matMonotone (t:Matrix ι' ι R) {S:M.Sub ι} (hS:SingleH T S) (hK:SingleH T (S ⊓ comap t ⊥)) :
    rank (M := M) (S.map t)*rank T ≤ rank (M := M) ((S.map t).rectProd T) :=
  (mat512 t hS hK).ge.trans (strictrank.monotone (matBd47 t S T))
/-- 用积控制秩 -/
theorem comapIm (π:Matrix μ ι' R) (q:Matrix ι' ι R) {n:M.Sub ι} (hn:SingleH T n)
    (hK:SingleH T (n ⊓ comap (π*q) ⊥)) (hq:SingleH T (n.map q)) :
    rank (M := M) ((n.map q ⊓ comap π ⊥).rectProd T) ≤ rank (M := M) (n.map q ⊓ comap π ⊥)*rank T := by
  have image:rank (M := M) (n.map (π*q))*rank T ≤ rank (M := M) (((n.map q).rectProd T).map (mat653 κ π)) := by
    rw [← mat512 _ hn hK, ← mat685]
    exact strictrank.monotone (SMS.Sub.monoE _ (matBd47 q n T))
  have e := matComapSm2 π (n.map q) T
  rw [hq, rankMapKer π (n.map q), SMS.Sub.hIdL] at e
  linarith
/-- 用kernels推出SingleH -/
theorem comapSubm8 {n:M.Sub ι}
    (sm155: ∀ {ρ:Type} [Fintype ρ] (t:Matrix ρ ι R), SingleH T (n.map t))
    (kernels: ∀ {ρ:Type} [Fintype ρ] (t:Matrix ρ ι R), SingleH T (n ⊓ comap t ⊥))
    (k:Matrix μ ι R) (p:Matrix ι' ι R):SingleH T ((n ⊓ comap k ⊥).map p) := by
  classical
  refine le_antisymm ?_ (matMonotone p (kernels k) (by rw [comapSm62]; exact kernels _))
  have hn:SingleH T n := by simpa using sm155 (1:Matrix ι ι R)
  have upper := comapIm (Matrix.fromCols (1:Matrix μ μ R) (0:Matrix μ ι' R)) (Matrix.fromRows k p) hn
    (kernels _) (sm155 _)
  rw [matEqSm4, subInfBotEq comapSubm12] at upper
  have lower := comapLeLeft (Matrix.fromRows (0:Matrix μ ι' R) (1:Matrix ι' ι' R)) ((n ⊓ comap k ⊥).map p) T
  rw [comapSubm12, inf_bot_eq, subEqBot14, FMS.rank_bot, add_zero] at lower
  exact lower.trans upper
end absSubNonpos
end APF.FlatR.KernelsElements
end
end

/- P.M51586 -/
section
open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace APF.FlatR
/-- 规定SubCases的归纳类型 -/
inductive SubCases {M:FMS.{0} ℚ} (B:Set (M.Sub Unit)): ∀ (ι:Type) [Fintype ι], M.Sub ι → Prop
  | sum {ι κ:Type} [Fintype ι] [Fintype κ] (v:Matrix ι κ ℚ) (U:κ → M.Sub Unit) :
      (∀ k, U k ∈ B ∨ U k = ⊤) → SubCases B ι (⨆ k, SMS.Sub.colImage (fun i => v i k) (U k))
  | ker {ι κ:Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (v:Matrix κ ι ℚ) (U:ι → M.Sub Unit) :
      (∀ i, U i ∈ B ∨ U i = ⊤) →
      SubCases B ι ((⨆ i, SMS.Sub.colImage (Pi.single i 1) (U i)) ⊓ SMS.Sub.comap v ⊥)
section
variable {M:FMS.{0} ℚ} {B:Set (M.Sub Unit)} {J ρ:Type} [Fintype J] [Fintype ρ] {U:J → M.Sub Unit}
/-- 把映射化为上确界 -/
private theorem sms48 (t:Matrix ρ (Unit × J) ℚ) (U:J → M.Sub Unit) :
    (SMS.Sub.pi U).map t = (⨆ j, SMS.Sub.colImage (fun i => t i ((), j)) (U j):M.Sub ρ) :=
  (FMS.sms2 (fun i j => t i ((), j)) U).symm
/-- 验证高斯模型的SubCases -/
private theorem smsSub32 (hU: ∀ j, U j ∈ B ∨ U j = ⊤) (t:Matrix ρ (Unit × J) ℚ) :
    SubCases B ρ ((SMS.Sub.pi U).map t) :=
  sms48 t U ▸ SubCases.sum (fun i j => t i ((), j)) U hU
/-- 用sum推出SubCases -/
private theorem smsSub30 (hU: ∀ j, U j ∈ B ∨ U j = ⊤) (t:Matrix ρ (Unit × J) ℚ) :
    SubCases B (Unit × J) (SMS.Sub.pi U ⊓ SMS.Sub.comap t ⊥) := by
  classical
  have sum:(⨆ i:Unit × J, SMS.Sub.colImage (Pi.single i 1) (U i.2):M.Sub (Unit × J)) = SMS.Sub.pi U := by
    rw [← SMS.Sub.matEqS (SMS.Sub.pi U), sms48, iSup_prod, iSup_unique]
    refine iSup_congr fun j => congrArg (SMS.Sub.colImage · (U j)) (funext fun i => ?_)
    rw [Matrix.one_apply, Pi.single_apply]
  exact sum ▸ SubCases.ker t (fun i => U i.2) fun i => hU i.2
/-- 推出KernelsElements.SingleH T S -/
private theorem comapSubm17 {ι κ:Type} [Fintype ι] [Fintype κ] {T:M.Sub κ}
    (h: ∀ {ρ:Type} [Fintype ρ] (S:M.Sub ρ), SubCases B ρ S → KernelsElements.SingleH T S) {S:M.Sub ι} (hS:SMS.GeneratedBy B ι S) :
    KernelsElements.SingleH T S := by
  obtain ⟨n, m, U, k, p, hU, rfl⟩ := hS.subEqSubmSys
  exact KernelsElements.comapSubm8 (fun t => h _ (smsSub32 hU t)) (fun t => h _ (smsSub30 hU t)) k p
end
/-- 将FMS.rank化为积 -/
theorem singleSub {M:FMS.{0} ℚ} (B B':Set (M.Sub Unit))
    (h: ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (S:M.Sub ι) (T:M.Sub κ), SubCases B ι S → SubCases B' κ T →
      FMS.rank (M := M) (S.rectProd T) = FMS.rank S*FMS.rank T)
    {ι κ:Type} [Fintype ι] [Fintype κ] (S:M.Sub ι) (T:M.Sub κ) (hS:SMS.GeneratedBy B ι S)
    (hT:SMS.GeneratedBy B' κ T):FMS.rank (M := M) (S.rectProd T) = FMS.rank S*FMS.rank T := by
  have left: ∀ {ρ:Type} [Fintype ρ] (T:M.Sub ρ), SubCases B' ρ T → KernelsElements.SingleH S T := fun T hT => by
    have:KernelsElements.SingleH T S := comapSubm17 (fun A hA => h A T hA hT) hS
    rw [KernelsElements.SingleH, KernelsElements.single32, this, mul_comm]
  rw [KernelsElements.single32, comapSubm17 left hT, mul_comm]
end APF.FlatR
end
end

/- P.M12953 -/
section
noncomputable section
namespace APF
namespace ElimH
variable {N:Type} [CoordAlph N] [DecidableEq N] {I I':Finset N}
omit [DecidableEq N] in
/-- 用ω'刻画coordPart I ω ω' -/
theorem valBdIff {ω ω':SampSpace N}:coordPart I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩
omit [DecidableEq N] in
/-- 用量化式刻画outsidePartL -/
theorem iffElim {ω ω':SampSpace N}:outsidePartL I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩
omit [DecidableEq N] in
/-- 比较coordPart在I'和I处 -/
theorem valBdBd (h:I ⊆ I'):coordPart I' ≤ coordPart I :=
  fun _ _ e => valBdIff.2 fun n hn => valBdIff.1 e n (h hn)
omit [DecidableEq N] in
/-- 比较outsidePartL在I和I'处 -/
theorem hnLeA (h:I ⊆ I'):outsidePartL I ≤ outsidePartL I' :=
  fun _ _ e => iffElim.2 fun n hn => iffElim.1 e n fun hn' => hn (h hn')
/-- 用coordPart控制outsidePartL -/
theorem memSdiffLe:outsidePartL I ≤ coordPart (I' \ I) :=
  fun _ _ e => valBdIff.2 fun n hn => iffElim.1 e n (Finset.mem_sdiff.1 hn).2
/-- 分类时用outsidePartL控制交 -/
theorem hnSdiffLe:coordPart (I' \ I) ⊓ outsidePartL I' ≤ outsidePartL I := by
  intro ω ω' e
  refine iffElim.2 fun n hn => ?_
  by_cases hn':n ∈ I'
  · exact valBdIff.1 e.1 n (Finset.mem_sdiff.2 ⟨hn', hn⟩)
  · exact iffElim.1 e.2 n hn'
/-- 双向比较得x.IsFilOn I' -/
theorem monoFin {x:PathP N} (hx:x.IsFilOn I) (h:I ⊆ I'):x.IsFilOn I' where
  mono := hx.mono
  finite := hx.finite
  left := hx.left
  low := hx.low
  high := hx.high
  pos t ht := (valBdBd h).trans (hx.pos t ht)
  neg t ht := by
    have hoff:x t ≤ outsidePartL I := (hx.neg t ht).le.trans inf_le_right
    refine le_antisymm (le_inf le_sup_left (hoff.trans (hnLeA h))) ?_
    have h₁:x.restrict I' t ≤ x.restrict I t := sup_le_sup_left (valBdBd h) _
    have h₂:x.restrict I' t ≤ coordPart (I' \ I) :=
      sup_le (hoff.trans memSdiffLe) (valBdBd Finset.sdiff_subset)
    refine le_trans ?_ (hx.neg t ht).ge
    exact le_inf (inf_le_left.trans h₁) ((inf_le_inf_right _ h₂).trans hnSdiffLe)
omit [DecidableEq N] in
/-- 分类得Renaming g I' -/
theorem renamingA {g:Equiv.Perm (SampSpace N)} (hg:Renaming g I) (h:I ⊆ I'):Renaming g I' := by
  refine ⟨fun ω => hnLeA h (hg.1 ω), fun ω ω' e => valBdIff.2 fun n hn => ?_⟩
  by_cases hn':n ∈ I
  · exact valBdIff.1 (hg.2 ω ω' (valBdBd h e)) n hn'
  · rw [iffElim.1 (hg.1 ω) n hn', iffElim.1 (hg.1 ω') n hn', valBdIff.1 e n hn]
omit [DecidableEq N] in
/-- 用Y刻画SampPart.move -/
theorem elimInrIff {g:Equiv.Perm (SampSpace N)} {Y:SampPart N} {a b:SampSpace N} :
    SampPart.move g Y a b ↔ Y (g.symm a) (g.symm b) := Iff.rfl
omit [DecidableEq N] in
/-- 用外延性，将move值化为Y -/
theorem elimInrEqY (g:Equiv.Perm (SampSpace N)) (Y:SampPart N):SampPart.move g.symm (SampPart.move g Y) = Y := by
  ext a b
  rw [elimInrIff, elimInrIff, Equiv.symm_symm, g.symm_apply_apply, g.symm_apply_apply]
omit [DecidableEq N] in
/-- 高斯模型中SampPart.move单调 -/
theorem monotoneInr (g:Equiv.Perm (SampSpace N)):Monotone (SampPart.move g) := fun _ _ h _ _ e => h e
/-- 通过toOrderIso构造elimInr8 -/
def elimInr8 (g:Equiv.Perm (SampSpace N)):SampPart N ≃o SampPart N :=
  Equiv.toOrderIso ⟨SampPart.move g, SampPart.move g.symm, elimInrEqY g, elimInrEqY g.symm⟩
    (monotoneInr g) (monotoneInr g.symm)
omit [DecidableEq N] in
/-- 将elimInr8值化为coordPart I -/
theorem elimInr3 {g:Equiv.Perm (SampSpace N)} (hg:Renaming g I) (hg':Renaming g.symm I) :
    elimInr8 g (coordPart I) = coordPart I := by
  ext a b
  exact ⟨fun e => by simpa using hg.2 _ _ e, fun e => hg'.2 a b e⟩
omit [DecidableEq N] in
/-- 将elimInr8值化为outsidePartL I -/
theorem elimInrE4 {g:Equiv.Perm (SampSpace N)} (hg':Renaming g.symm I):elimInr8 g (outsidePartL I) = outsidePartL I := by
  ext a b
  exact ⟨fun e => (outsidePartL I).trans ((outsidePartL I).symm (hg'.1 a)) ((outsidePartL I).trans e (hg'.1 b)),
    fun e => (outsidePartL I).trans (hg'.1 a) ((outsidePartL I).trans e ((outsidePartL I).symm (hg'.1 b)))⟩
omit [DecidableEq N] in
/-- 由单调性得(x.move g).IsFilOn I -/
theorem move3 {x:PathP N} (hx:x.IsFilOn I) {g:Equiv.Perm (SampSpace N)} (hg:Renaming g I)
    (hg':Renaming g.symm I):(x.move g).IsFilOn I where
  mono := (elimInr8 g).monotone.comp hx.mono
  finite := by
    have := hx.finite.image (elimInr8 g)
    rwa [← Set.range_comp] at this
  left t := by
    obtain ⟨ε, hε, h⟩ := hx.left t
    exact ⟨ε, hε, fun s hs => congrArg (SampPart.move g) (h s hs)⟩
  low := hx.low.imp fun _ h => (congrArg (elimInr8 g) h).trans (elimInr8 g).map_bot
  high := hx.high.imp fun _ h => (congrArg (elimInr8 g) h).trans (elimInr8 g).map_top
  pos t ht := (elimInr3 hg hg').ge.trans ((elimInr8 g).monotone (hx.pos t ht))
  neg t ht := by
    have := congrArg (elimInr8 g) (hx.neg t ht)
    rwa [PathP.restrict, map_inf, map_sup, elimInr3 hg hg', elimInrE4 hg'] at this
/-- 化简得(x.move g).FSF -/
theorem moveA5 {x:PathP N} (hx:x.FSF) {g:Equiv.Perm (SampSpace N)} (hg:IsRenaming g)
    (hg':IsRenaming g.symm):(x.move g).FSF := by
  obtain ⟨I, hx⟩ := hx
  obtain ⟨J, hg⟩ := hg
  obtain ⟨J', hg'⟩ := hg'
  refine ⟨I ∪ J ∪ J', move3 (monoFin hx ?_) (renamingA hg ?_) (renamingA hg' ?_)⟩ <;>
    intro n hn <;> simp [hn]
omit [DecidableEq N] in
/-- 化简证coordPart为顶元 -/
theorem emptyEqTop:coordPart (∅ : Finset N) = ⊤ := top_le_iff.1 fun _ _ _ => valBdIff.2 (by simp)
omit [DecidableEq N] in
/-- 逐点证outsidePartL为底元 -/
theorem emptyEqBot2:outsidePartL (∅ : Finset N) = ⊥ := le_bot_iff.1 fun _ _ e => funext fun n => iffElim.1 e n (by simp)
omit [DecidableEq N] in
/-- 核对PathP.zero与分段式相等 -/
theorem evalIffEqBot (t:ℝ):(PathP.zero:PathP N) t = if t ≤ 0 then ⊥ else ⊤ := by
  simp [PathP.zero, PathP.F]
omit [DecidableEq N] in
/-- 由evalIffEqBot推得evalIff6 -/
theorem evalIff6:(PathP.zero:PathP N).IsFilOn ∅ where
  mono s t h := by
    rw [evalIffEqBot, evalIffEqBot]
    split_ifs with hs ht ht
    exacts [le_rfl, bot_le, absurd (h.trans ht) hs, le_rfl]
  finite := (Set.toFinite {⊥, ⊤}).subset (by rintro _ ⟨t, rfl⟩; rw [evalIffEqBot]; split_ifs <;> simp)
  left t := by
    rcases le_or_gt t 0 with ht | ht
    · exact ⟨1, one_pos, fun s hs => by rw [evalIffEqBot, evalIffEqBot, ite_eq_left ht, ite_eq_left (hs.2.trans ht)]⟩
    · exact ⟨t, ht, fun s hs => by
        rw [evalIffEqBot, evalIffEqBot, ite_eq_right ht.not_ge, ite_eq_right (by simpa using hs.1)]⟩
  low := ⟨0, by simp [evalIffEqBot]⟩
  high := ⟨1, by simp [evalIffEqBot]⟩
  pos t ht := by rw [SampPart.IsSuppOn, evalIffEqBot, ite_eq_right ht.not_ge]; exact le_top
  neg t ht := by rw [emptyEqBot2, evalIffEqBot, ite_eq_left ht, inf_bot_eq]
end ElimH
end APF
end
end

/- P.M58202 -/
section
noncomputable section
namespace APF.RenamingMemIm
open ElimH
section Swap
variable {α:Type} [DecidableEq α] [Nonempty α] {J:Finset α} {f:α → α}
/-- 按条件分段定义imInvFun -/
def imInvFun (J:Finset α) (f:α → α) (n:α):α :=
  if n ∈ J then f n else if n ∈ J.image f then Function.invFunOn f J n else n
/-- 推出imInvFun J f n=f n -/
theorem pair6 {n:α} (hn:n ∈ J):imInvFun J f n = f n := ite_eq_left hn
/-- 改写得imInvFun J f n=n -/
theorem nE30 {n:α} (hn:n ∉ J ∪ J.image f):imInvFun J f n = n := by
  rw [Finset.notMem_union] at hn
  rw [imInvFun, ite_eq_right hn.1, ite_eq_right hn.2]
/-- 改写得imInvFun J f (f n)=n -/
theorem nE36 (hf:Set.InjOn f J) (hd:Disjoint (J.image f) J) {n:α} (hn:n ∈ J) :
    imInvFun J f (f n) = n := by
  have mem := Finset.mem_image_of_mem f hn
  rw [imInvFun, ite_eq_right (Finset.disjoint_left.1 hd mem), ite_eq_left mem]
  exact hf.leftInvOn_invFunOn hn
/-- 分类证imInvFun J f为对合 -/
theorem involutiveA (hf:Set.InjOn f J) (hd:Disjoint (J.image f) J) :
    Function.Involutive (imInvFun J f) := by
  intro n
  by_cases hn:n ∈ J ∪ J.image f
  · rcases Finset.mem_union.1 hn with hn | hn
    · rw [pair6 hn, nE36 hf hd hn]
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
      rw [nE36 hf hd hm, pair6 hm]
  · rw [nE30 hn, nE30 hn]
/-- 选取置换满足σ -/
theorem labelEqIm {β:Type} (label:α → β) (hf:Set.InjOn f J) (hd:Disjoint (J.image f) J)
    (hl: ∀ n ∈ J, label (f n) = label n): ∃ σ:Equiv.Perm α, (∀ n, label (σ n) = label n) ∧ σ*σ = 1 ∧
      (∀ n ∈ J, σ n = f n) ∧ ∀ n ∉ J ∪ J.image f, σ n = n := by
  refine ⟨(involutiveA hf hd).toPerm, fun n => ?_, Equiv.ext (involutiveA hf hd),
    fun n hn => pair6 hn, fun n hn => nE30 hn⟩
  change label (imInvFun J f n) = label n
  by_cases hn:n ∈ J ∪ J.image f
  · rcases Finset.mem_union.1 hn with hn | hn
    · rw [pair6 hn, hl n hn]
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
      rw [nE36 hf hd hm, hl m hm]
  · rw [nE30 hn]
end Swap
section Action
variable {N:Type} [CoordAlph N] [DecidableEq N] {σ:Equiv.Perm N}
omit [DecidableEq N] in
/-- 比较size第1个输入 -/
theorem sz7 (hσ: ∀ n, CoordAlph.size (σ n) = CoordAlph.size n) (n:N) :
    CoordAlph.size (σ.symm n) = CoordAlph.size n := by
  rw [← hσ, σ.apply_symm_apply]
omit [DecidableEq N] in
/-- 改写证m:ℕ换成n不改变ω -/
theorem labelEq (ω:SampSpace N) {m n:N} (h:m = n):(ω m:ℕ) = ω n := by rw [h]
/-- 由n和n构造equivPerm9 -/
def equivPerm9 (σ:Equiv.Perm N) (hσ: ∀ n, CoordAlph.size (σ n) = CoordAlph.size n):Equiv.Perm (SampSpace N) where
  toFun ω n := (ω (σ.symm n)).cast (sz7 hσ n)
  invFun ω n := (ω (σ n)).cast (hσ n)
  left_inv ω := funext fun n => Fin.ext (labelEq ω (σ.symm_apply_apply n))
  right_inv ω := funext fun n => Fin.ext (labelEq ω (σ.apply_symm_apply n))
variable (hσ: ∀ n, CoordAlph.size (σ n) = CoordAlph.size n)
omit [DecidableEq N] in
/-- 将equivPerm9值化为ω n -/
theorem equivPerm2 (ω:SampSpace N) (n:N):(equivPerm9 σ hσ ω (σ n):ℕ) = ω n :=
  labelEq ω (σ.symm_apply_apply n)
omit [DecidableEq N] in
/-- 用a (σ n)=b (σ n)刻画equivPerm9 -/
theorem equivPermIff4 {a b:SampSpace N} {n:N} :
    (equivPerm9 σ hσ).symm a n = (equivPerm9 σ hσ).symm b n ↔ a (σ n) = b (σ n) :=
  (Fin.cast_injective (hσ n)).eq_iff
/-- 推出Renaming (equivPerm9 σ hσ) S -/
theorem renamingPerm {S:Finset N} (hS: ∀ n ∉ S, σ n = n):Renaming (equivPerm9 σ hσ) S := by
  refine ⟨fun ω => iffElim.2 fun n hn => Fin.ext ?_, fun ω ω' e => valBdIff.2 fun n hn => ?_⟩
  · exact labelEq ω (σ.symm_apply_eq.2 (hS n hn).symm)
  · have mem:σ.symm n ∈ S := by
      by_contra out
      have := hS _ out
      rw [σ.apply_symm_apply] at this
      exact out (this ▸ hn)
    exact congrArg (Fin.cast (sz7 hσ n)) (valBdIff.1 e _ mem)
/-- 用外延性，把move化为coordPart -/
theorem valBdE7 (I:Finset N):(coordPart I).move (equivPerm9 σ hσ) = coordPart (I.image σ) := by
  ext a b
  simp only [elimInrIff, valBdIff, equivPermIff4, Finset.forall_mem_image]
/-- 把move化为outsidePartL -/
theorem moveEqIm (I:Finset N):(outsidePartL I).move (equivPerm9 σ hσ) = outsidePartL (I.image σ) := by
  ext a b
  simp only [elimInrIff, iffElim, equivPermIff4]
  rw [σ.surjective.forall (p := fun n => n ∉ I.image σ → a n = b n)]
  simp only [σ.injective.mem_finset_image]
end Action
/-- 赋予MAI非空性 -/
instance:Nonempty MAI := ⟨(0, 0)⟩
/-- 使(σ n).1与n.1相等 -/
theorem nId4 (J A:Finset MAI): ∃ σ:Equiv.Perm MAI, (∀ n, (σ n).1 = n.1) ∧ σ*σ = 1 ∧
    Disjoint (J.image σ) (A ∪ J) ∧ ∀ n, n ∉ J ∪ J.image σ → σ n = n := by
  let B := (A ∪ J).sup (fun n => n.2)+1
  let f:MAI → MAI := fun n => (n.1, n.2+B)
  have indepFunGt:Disjoint (J.image f) (A ∪ J) := by
    refine Finset.disjoint_left.2 fun n hn hn' => ?_
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    have:m.2+B ≤ (A ∪ J).sup fun n => n.2 := Finset.le_sup (f := fun n:MAI => n.2) hn'
    omega
  have inj:Set.InjOn f J := fun m _ n _ e =>
    Prod.ext (congrArg Prod.fst e :) (Nat.add_right_cancel (congrArg Prod.snd e :))
  obtain ⟨σ, keep, xE14, equivPerm_22, fix⟩ := labelEqIm (fun n:MAI => n.1) inj
    (indepFunGt.mono_right Finset.subset_union_right) fun _ _ => rfl
  have image:J.image σ = J.image f := Finset.image_congr equivPerm_22
  exact ⟨σ, keep, xE14, image ▸ indepFunGt, image ▸ fix⟩
/-- 化简证使(σ n).1与n.1相等 -/
theorem nId7 (I:Finset MAI) (f:MAI → MAI) (hf:Set.InjOn f I)
    (hl: ∀ n ∈ I, (f n).1 = n.1): ∃ (σ:Equiv.Perm MAI) (S:Finset MAI), (∀ n, (σ n).1 = n.1) ∧
      (∀ n ∈ I, σ n = f n) ∧ ∀ n ∉ S, σ n = n := by
  obtain ⟨σ, keep, xE14, indepFunGt, fix⟩ := nId4 I (I.image f)
  have back (n):σ (σ n) = n := congrArg (fun e:Equiv.Perm MAI => e n) xE14
  have image:(I.image σ).image (f ∘ σ) = I.image f := by
    rw [Finset.image_image]
    exact Finset.image_congr fun n _ => congrArg f (back n)
  have inj:Set.InjOn (f ∘ σ) (I.image σ:Finset MAI) := by
    intro m hm n hn e
    obtain ⟨m, hm', rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨n, hn', rfl⟩ := Finset.mem_image.1 hn
    simp only [Function.comp_apply, back] at e
    rw [hf hm' hn' e]
  obtain ⟨τ, keep', -, equivPerm_22, fix'⟩ := labelEqIm (fun n:MAI => n.1) inj
    (image ▸ (indepFunGt.mono_right Finset.subset_union_left).symm) fun n hn => by
      obtain ⟨n, hn', rfl⟩ := Finset.mem_image.1 hn
      rw [Function.comp_apply, back, hl n hn', keep]
  refine ⟨τ*σ, (I ∪ I.image σ) ∪ (I.image σ ∪ (I.image σ).image (f ∘ σ)), fun n => ?_, fun n hn => ?_,
    fun n hn => ?_⟩
  · exact (keep' _).trans (keep n)
  · rw [Equiv.Perm.mul_apply, equivPerm_22 _ (Finset.mem_image_of_mem σ hn), Function.comp_apply, back]
  · rw [Finset.notMem_union] at hn
    rw [Equiv.Perm.mul_apply, fix n hn.1, fix' n hn.2]
end APF.RenamingMemIm
end
end

/- P.M75839 -/
section
noncomputable section
namespace APF.RenamingMemIm
open ElimH
variable {N:Type} [CoordAlph N] [DecidableEq N] {I I':Finset N} {g:Equiv.Perm (SampSpace N)}
/-- 取各坐标有限集的乘积 -/
abbrev SzCarrier5 (I:Finset N):Type := (n:I) → Fin (CoordAlph.size (n:N))
/-- 取restrictA为ω n -/
def restrictA (I:Finset N) (ω:SampSpace N):SzCarrier5 I := fun n => ω n
/-- 按条件分段定义sizeCarrier -/
def sizeCarrier (I:Finset N) (ω:SampSpace N) (a:SzCarrier5 I):SampSpace N :=
  fun n => if h:n ∈ I then a ⟨n, h⟩ else ω n
omit [DecidableEq N] in
/-- 用restrictA刻画coordPart -/
theorem valIffRestrict {ω ω':SampSpace N}:coordPart I ω ω' ↔ restrictA I ω = restrictA I ω' := Iff.rfl
/-- 逐点，将restrictA值化为a -/
theorem restrictEqA2 (ω:SampSpace N) (a:SzCarrier5 I):restrictA I (sizeCarrier I ω a) = a :=
  funext fun n => by simp [restrictA, sizeCarrier]
/-- 化简验证outsidePartL -/
theorem szCarrier4 (ω:SampSpace N) (a:SzCarrier5 I):outsidePartL I (sizeCarrier I ω a) ω :=
  iffElim.2 fun n hn => by simp [sizeCarrier, hn]
/-- 推出restrictA I (extendZero I a)=a -/
theorem restrictEqA (a:SzCarrier5 I):restrictA I (extendZero I a) = a :=
  funext fun n => by simp [restrictA, extendZero]
/-- 化简验证outsidePartL -/
theorem renaming8 (a b:SzCarrier5 I):outsidePartL I (extendZero I a) (extendZero I b) :=
  iffElim.2 fun n hn => by simp [extendZero, hn]
/-- 验证高斯模型的coordPart -/
theorem valRestrict (ω:SampSpace N):coordPart I (extendZero I (restrictA I ω)) ω :=
  valIffRestrict.2 (restrictEqA _)
/-- 逐点得ω=ω' -/
theorem exactsEq2 {ω ω':SampSpace N} (h:coordPart I ω ω') (h':outsidePartL I ω ω'):ω = ω' := by
  funext n
  by_cases hn:n ∈ I
  exacts [valBdIff.1 h n hn, iffElim.1 h' n hn]
omit [DecidableEq N] in
/-- 推出outsidePartL I≤coordPart I' -/
theorem valBdBd2 (hd:Disjoint I I'):outsidePartL I ≤ coordPart I' :=
  fun _ _ e => valBdIff.2 fun n hn => iffElim.1 e n (Finset.disjoint_right.1 hd hn)
/-- 由restrictA构造sub86 -/
def sub86 (I:Finset N) (g:Equiv.Perm (SampSpace N)) (a:SzCarrier5 I):SzCarrier5 I :=
  restrictA I (g (extendZero I a))
/-- 把restrictA化为sub86 -/
theorem toNNRealId9 (hg:Renaming g I) (ω:SampSpace N):restrictA I (g ω) = sub86 I g (restrictA I ω) :=
  (hg.2 _ _ (valRestrict ω)).symm
/-- 改写证sub86 I g为单射 -/
theorem inj110 (hg:Renaming g I):Function.Injective (sub86 I g) := by
  intro a b e
  have hoff:outsidePartL I (g (extendZero I a)) (g (extendZero I b)) :=
    (outsidePartL I).trans (hg.1 _) ((outsidePartL I).trans (renaming8 a b) ((outsidePartL I).symm (hg.1 _)))
  have := g.injective (exactsEq2 (valIffRestrict.2 e) hoff)
  rw [← restrictEqA a, this, restrictEqA]
/-- 用外延性得g=g' -/
theorem gE10 {g':Equiv.Perm (SampSpace N)} (hg:Renaming g I) (hg':Renaming g' I)
    (e:sub86 I g = sub86 I g'):g = g' := by
  ext1 ω
  refine exactsEq2 (valIffRestrict.2 ?_) ((outsidePartL I).trans (hg.1 ω) ((outsidePartL I).symm (hg'.1 ω)))
  rw [toNNRealId9 hg, toNNRealId9 hg', e]
/-- 化简得Renaming g.symm I -/
theorem renaming2 (hg:Renaming g I):Renaming g.symm I := by
  refine ⟨fun ω => ?_, fun ω ω' e => inj110 hg ?_⟩
  · simpa using (outsidePartL I).symm (hg.1 (g.symm ω))
  · change sub86 I g (restrictA I _) = sub86 I g (restrictA I _)
    rw [← toNNRealId9 hg, ← toNNRealId9 hg, g.apply_symm_apply, g.apply_symm_apply]
    exact e
/-- 用双射给出等价 -/
def equivPerm19 (hg:Renaming g I):Equiv.Perm (SzCarrier5 I) :=
  Equiv.ofBijective (sub86 I g) (inj110 hg).bijective_of_finite
/-- 验证高斯模型的coordPart -/
theorem valPerm (hg:Renaming g I) (a:SzCarrier5 I) :
    coordPart I (extendZero I (equivPerm19 hg a)) (g (extendZero I a)) := valRestrict _
/-- 将sizeCarrier值化为ω -/
theorem szCarrier3 (e:Equiv.Perm (SzCarrier5 I)) (ω:SampSpace N) :
    sizeCarrier I (sizeCarrier I ω (e (restrictA I ω))) (e.symm (restrictA I (sizeCarrier I ω (e (restrictA I ω))))) = ω := by
  refine exactsEq2 (I := I) (valIffRestrict.2 ?_) ((outsidePartL I).trans (szCarrier4 _ _) (szCarrier4 _ _))
  rw [restrictEqA2, restrictEqA2, e.symm_apply_apply]
/-- 由ω和ω构造equivPerm17 -/
def equivPerm17 (I:Finset N) (e:Equiv.Perm (SzCarrier5 I)):Equiv.Perm (SampSpace N) where
  toFun ω := sizeCarrier I ω (e (restrictA I ω))
  invFun ω := sizeCarrier I ω (e.symm (restrictA I ω))
  left_inv := szCarrier3 e
  right_inv := szCarrier3 e.symm
/-- restrictA与e换序 -/
theorem restrict3 (e:Equiv.Perm (SzCarrier5 I)) (ω:SampSpace N) :
    restrictA I (equivPerm17 I e ω) = e (restrictA I ω) := restrictEqA2 _ _
/-- 改写得Renaming (equivPerm17 I e) I -/
theorem renamingPerm3 (e:Equiv.Perm (SzCarrier5 I)):Renaming (equivPerm17 I e) I := by
  refine ⟨fun ω => szCarrier4 _ _, fun ω ω' h => valIffRestrict.2 ?_⟩
  rw [restrict3, restrict3, valIffRestrict.1 h]
omit [DecidableEq N] in
/-- 高斯模型中有Y a b↔Y a' b' -/
theorem srIff2 {Y:SampPart N} (hY:Y.IsSuppOn I) {a a' b b':SampSpace N} (ha:coordPart I a a') (hb:coordPart I b b') :
    Y a b ↔ Y a' b' :=
  ⟨fun e => Y.trans (Y.symm (hY ha)) (Y.trans e (hY hb)), fun e => Y.trans (hY ha) (Y.trans e (Y.symm (hY hb)))⟩
/-- Y.move g换成Y不改变partEnt -/
theorem move11 (hg:Renaming g I) {Y:SampPart N} (hY:Y.IsSuppOn I):partEnt I (Y.move g) = partEnt I Y := by
  classical
  have hg' := renaming2 hg
  unfold partEnt
  refine Fintype.expect_equiv (equivPerm19 hg') _ _ fun a => ?_
  simp only [Finset.dens]
  congr 5
  refine Finset.card_equiv (equivPerm19 hg') fun b => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (srIff2 hY (valPerm hg' a) (valPerm hg' b)).symm
/-- 选取置换使f' (e b)=f b -/
theorem exEquivPerm4 {X α:Type} [Fintype X] [DecidableEq α] (f f':X → α)
    (h: ∀ a, (Finset.univ.filter fun b => f b = a).card = (Finset.univ.filter fun b => f' b = a).card) :
    ∃ e:Equiv.Perm X, ∀ b, f' (e b) = f b := by
  have fib (a:α):{b // f b = a} ≃ {b // f' b = a} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, h])
  exact ⟨Equiv.ofFiberEquiv fib, Equiv.ofFiberEquiv_map fib⟩
end APF.RenamingMemIm
end
end

/- P.M85227 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
section General
variable {N:Type} [CoordAlph N] [DecidableEq N]
omit [DecidableEq N] in
/-- 高斯模型中有Renaming g I' -/
theorem Renaming.mono {g:Equiv.Perm (SampSpace N)} {I I':Finset N} (h:Renaming g I) (le:I ⊆ I') :
    Renaming g I' := ElimH.renamingA h le
omit [DecidableEq N] in
/-- 推出Renaming (g*h) I -/
theorem Renaming.mul {g h:Equiv.Perm (SampSpace N)} {I:Finset N} (hg:Renaming g I) (hh:Renaming h I) :
    Renaming (g*h) I :=
  ⟨fun ω => (outsidePartL I).trans (hg.1 (h ω)) (hh.1 ω), fun _ _ e => hg.2 _ _ (hh.2 _ _ e)⟩
/-- 推出Renaming g⁻¹ I -/
theorem Renaming.fderivE {g:Equiv.Perm (SampSpace N)} {I:Finset N} (hg:Renaming g I):Renaming g⁻¹ I :=
  RenamingMemIm.renaming2 hg
omit [DecidableEq N] in
/-- 构造Renaming所需见证 -/
theorem Renaming.ackMem (I:Finset N):Renaming (1:Equiv.Perm (SampSpace N)) I :=
  ⟨fun _ => (outsidePartL I).refl' _, fun _ _ h => h⟩
/-- 由单调性得IsRenaming (g*h) -/
theorem IsRenaming.mul {g h:Equiv.Perm (SampSpace N)} (hg:IsRenaming g) (hh:IsRenaming h) :
    IsRenaming (g*h) :=
  let ⟨I, hI⟩ := hg
  let ⟨J, hJA⟩ := hh
  ⟨I ∪ J, (hI.mono Finset.subset_union_left).mul (hJA.mono Finset.subset_union_right)⟩
/-- 由carrier构造sgEquiv7 -/
def sgEquiv7 (I:Finset N):Subgroup (Equiv.Perm (SampSpace N)) where
  carrier := {g | Renaming g I}
  mul_mem' := Renaming.mul
  one_mem' := Renaming.ackMem I
  inv_mem' := Renaming.fderivE
/-- 由carrier构造renamingGroup -/
def renamingGroup (N:Type) [CoordAlph N] [DecidableEq N]:Subgroup (Equiv.Perm (SampSpace N)) where
  carrier := {g | IsRenaming g}
  mul_mem' := IsRenaming.mul
  one_mem' := ⟨∅, Renaming.ackMem ∅⟩
  inv_mem' := fun ⟨I, h⟩ => ⟨I, h.fderivE⟩
/-- 用外延性证sgEquiv7 I有限 -/
theorem sgEquiv11 (I:Finset N):Finite (sgEquiv7 I) :=
  Finite.of_injective (fun g:sgEquiv7 I => RenamingMemIm.sub86 I g.1) fun g g' e =>
    Subtype.ext (RenamingMemIm.gE10 g.2 g'.2 e)
/-- 用外延性证闭包有限 -/
theorem renamingGroup.adjCl2 (s:Finset (renamingGroup N)):Finite (Subgroup.closure (s:Set (renamingGroup N))) := by
  choose I hI using fun g:renamingGroup N => (g.2:IsRenaming g.1)
  have le:Subgroup.closure (s:Set (renamingGroup N)) ≤ (sgEquiv7 (s.sup I)).subgroupOf (renamingGroup N) :=
    (Subgroup.closure_le _).2 fun g hg => (hI g).mono (Finset.le_sup (f := I) hg)
  have := sgEquiv11 (s.sup I)
  exact Finite.of_injective (fun g:Subgroup.closure (s:Set (renamingGroup N)) => (⟨g.1.1, le g.2⟩:sgEquiv7 (s.sup I)))
    fun g g' e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :))
/-- 选取g满足Renaming -/
theorem move8 (I:Finset N) (e:Equiv.Perm ((n:I) → Fin (CoordAlph.size (n:N)))) :
    ∃ g, Renaming g I ∧ ∀ ω (n:I), g ω n = e (fun m => ω m) n :=
  ⟨RenamingMemIm.equivPerm17 I e, RenamingMemIm.renamingPerm3 e, fun ω n => congrFun (RenamingMemIm.restrict3 e ω) n⟩
omit [DecidableEq N] in
/-- 按定义得Y.move 1=Y -/
theorem SampPart.tag3 (Y:SampPart N):Y.move 1 = Y := rfl
omit [DecidableEq N] in
/-- 推出Y.move (g*h)=(Y.move h).move g -/
theorem SampPart.move_mul (g h:Equiv.Perm (SampSpace N)) (Y:SampPart N):Y.move (g*h) = (Y.move h).move g := rfl
omit [DecidableEq N] in
/-- 按定义，把move化为交 -/
theorem SampPart.move7 (g:Equiv.Perm (SampSpace N)) (Y Y':SampPart N):(Y ⊓ Y').move g = Y.move g ⊓ Y'.move g := rfl
omit [DecidableEq N] in
/-- 把move化为并 -/
theorem SampPart.move12 (g:Equiv.Perm (SampSpace N)) (Y Y':SampPart N):(Y ⊔ Y').move g = Y.move g ⊔ Y'.move g :=
  (ElimH.elimInr8 g).map_sup Y Y'
omit [DecidableEq N] in
/-- 推出Y.move g≤Y'.move g↔Y≤Y' -/
theorem SampPart.moveIff (g:Equiv.Perm (SampSpace N)) {Y Y':SampPart N}:Y.move g ≤ Y'.move g ↔ Y ≤ Y' :=
  (ElimH.elimInr8 g).le_iff_le
/-- 构造valBdE的见证 -/
theorem Renaming.valBdE {g:Equiv.Perm (SampSpace N)} {I:Finset N} (h:Renaming g I) :
    (coordPart I).move g = coordPart I ∧ (outsidePartL I).move g = outsidePartL I :=
  ⟨ElimH.elimInr3 h h.fderivE, ElimH.elimInrE4 h.fderivE⟩
/-- 用外延性得Y.move g=Y -/
theorem Renaming.moveEqX {g:Equiv.Perm (SampSpace N)} {I I':Finset N} (h:Renaming g I)
    (hd:Disjoint I I') {Y:SampPart N} (hY:Y.IsSuppOn I'):Y.move g = Y := by
  ext a b
  exact RenamingMemIm.srIff2 hY (RenamingMemIm.valBdBd2 hd (h.fderivE.1 a)) (RenamingMemIm.valBdBd2 hd (h.fderivE.1 b))
/-- 构造move11的见证 -/
theorem Renaming.move11 {g:Equiv.Perm (SampSpace N)} {I:Finset N} (h:Renaming g I) {Y:SampPart N}
    (hY:Y.IsSuppOn I):(Y.move g).IsSuppOn I ∧ partEnt I (Y.move g) = partEnt I Y :=
  ⟨h.valBdE.1.ge.trans ((SampPart.moveIff g).2 hY), RenamingMemIm.move11 h hY⟩
omit [DecidableEq N] in
/-- 按定义得x.move 1=x -/
theorem PathP.tag3 (x:PathP N):x.move 1 = x := rfl
omit [DecidableEq N] in
/-- 推出x.move (g*h)=(x.move h).move g -/
theorem PathP.move_mul (g h:Equiv.Perm (SampSpace N)) (x:PathP N):x.move (g*h) = (x.move h).move g := rfl
open Classical in
/-- 按各坐标字母数定义样本 -/
def univFilter27 {α:Type} (I:Finset N) (f:SampSpace N → α) (a:α):ℕ :=
  (Finset.univ.filter fun b:(n:I) → Fin (CoordAlph.size (n:N)) => f (extendZero I b) = a).card
/-- 选取g满足Renaming -/
theorem algNumsEqConj {α:Type} (I:Finset N) (f f':SampSpace N → α) (hf:SampPart.IsSuppOn (Setoid.ker f) I)
    (hf':SampPart.IsSuppOn (Setoid.ker f') I) (h: ∀ a, univFilter27 I f a = univFilter27 I f' a) :
    ∃ g, Renaming g I ∧ ∀ ω, f' (g ω) = f ω := by
  classical
  obtain ⟨e, he⟩ := RenamingMemIm.exEquivPerm4 (fun b => f (extendZero I b)) (fun b => f' (extendZero I b)) h
  refine ⟨RenamingMemIm.equivPerm17 I e, RenamingMemIm.renamingPerm3 e, fun ω => ?_⟩
  have h₁:f' (extendZero I (RenamingMemIm.restrictA I (RenamingMemIm.equivPerm17 I e ω))) = f' (RenamingMemIm.equivPerm17 I e ω) :=
    hf' (RenamingMemIm.valRestrict _)
  have h₂:f (extendZero I (RenamingMemIm.restrictA I ω)) = f ω := hf (RenamingMemIm.valRestrict _)
  rw [← h₁, RenamingMemIm.restrict3, he, h₂]
/-- 选取g满足Renaming -/
theorem renamingEqBd (σ:Equiv.Perm N) (hσ: ∀ n, CoordAlph.size (σ n) = CoordAlph.size n)
    (S:Finset N) (hS: ∀ n ∉ S, σ n = n): ∃ g, Renaming g S ∧ (∀ ω n, (g ω (σ n):ℕ) = ω n) ∧
      ∀ I:Finset N, (coordPart I).move g = coordPart (I.image σ) ∧ (outsidePartL I).move g = outsidePartL (I.image σ) :=
  ⟨RenamingMemIm.equivPerm9 σ hσ, RenamingMemIm.renamingPerm hσ hS, RenamingMemIm.equivPerm2 hσ,
    fun I => ⟨RenamingMemIm.valBdE7 hσ I, RenamingMemIm.moveEqIm hσ I⟩⟩
end General
/-- 推出Z ((g*h).1 ω) ω -/
theorem transStab (Z:SampPart MAI) {g h:renamingGroup MAI} (hg: ∀ ω, Z (g.1 ω) ω) (hh: ∀ ω, Z (h.1 ω) ω) (ω) :
    Z ((g*h).1 ω) ω := Z.trans' (hg _) (hh ω)
/-- 化简得Z ((g⁻¹).1 ω) ω -/
theorem stab3 (Z:SampPart MAI) {g:renamingGroup MAI} (hg: ∀ ω, Z (g.1 ω) ω) (ω):Z ((g⁻¹).1 ω) ω := by
  simpa using Z.symm' (hg (g.1⁻¹ ω))
/-- 由carrier构造adjLeSm -/
def adjLeSm (Z:SampPart MAI):Subgroup (renamingGroup MAI) where
  carrier := {g | ∀ ω, Z (g.1 ω) ω}
  mul_mem' := fun hg hh => transStab Z hg hh
  one_mem' := fun _ => Z.refl' _
  inv_mem' := fun hg => stab3 Z hg
/-- 使(σ n).1与n.1相等 -/
theorem nId4 (J A:Finset MAI): ∃ σ:Equiv.Perm MAI, (∀ n, (σ n).1 = n.1) ∧ σ*σ = 1 ∧
    Disjoint (J.image σ) (A ∪ J) ∧ ∀ n, n ∉ J ∪ J.image σ → σ n = n := RenamingMemIm.nId4 J A
/-- 由n.1构造supId -/
def MAI.supId (c:ℕ) (n:MAI):MAI := (n.1, Nat.pair c n.2)
/-- 用外延性得c=c'∧n=n' -/
theorem MAI.supIff {c c':ℕ} {n n':MAI} (h:MAI.supId c n = MAI.supId c' n'):c = c' ∧ n = n' := by
  obtain ⟨hc, h₂⟩ := Nat.pair_eq_pair.1 (congrArg Prod.snd h :)
  exact ⟨hc, Prod.ext (congrArg Prod.fst h :) h₂⟩
/-- 取rkBd为ω (MAI.supId c n) -/
def MAI.rkBd (c:ℕ) (ω:SampSpace MAI):SampSpace MAI := fun n => ω (MAI.supId c n)
/-- 用核定义elimInr42 -/
abbrev MAI.elimInr42 (c:ℕ):SampPart MAI := Setoid.ker fun (ω:SampSpace MAI) (n:{n // ∀ m, MAI.supId c m ≠ n}) => ω n
/-- 按条件分段定义mvPIffEval2 -/
abbrev PathP.mvPIffEval2 (c:ℕ) (x:PathP MAI):PathP MAI := fun t =>
  if t ≤ 0 then Setoid.comap (MAI.rkBd c) (x t) ⊓ MAI.elimInr42 c else Setoid.comap (MAI.rkBd c) (x t)
/-- 逐点，将交写作outsidePartL值 -/
private theorem setoidEqIm (c:ℕ) (I:Finset MAI) :
    Setoid.comap (MAI.rkBd c) (outsidePartL I) ⊓ MAI.elimInr42 c = outsidePartL (I.image (MAI.supId c)) := by
  ext a b
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ElimH.iffElim.2 fun n hn => ?_
    by_cases copy: ∃ m, MAI.supId c m = n
    · obtain ⟨m, rfl⟩ := copy
      exact ElimH.iffElim.1 h₁ m fun hm => hn (Finset.mem_image_of_mem _ hm)
    · exact congrFun h₂ ⟨n, fun m hm => copy ⟨m, hm⟩⟩
  · intro h
    refine ⟨ElimH.iffElim.2 fun m hm => ElimH.iffElim.1 h (MAI.supId c m) fun mem => ?_,
      funext fun n => ElimH.iffElim.1 h n fun mem => ?_⟩
    · obtain ⟨m', hm', e⟩ := Finset.mem_image.1 mem
      exact hm ((MAI.supIff e).2 ▸ hm')
    · obtain ⟨m, -, e⟩ := Finset.mem_image.1 mem
      exact n.2 m e
/-- 使x.mvPIffEval2与x.move g.1相等 -/
theorem move5 (c:ℕ) (I:Finset MAI): ∃ g:renamingGroup MAI,
    (coordPart I).move g.1 = coordPart (I.image (MAI.supId c)) ∧ (outsidePartL I).move g.1 = outsidePartL (I.image (MAI.supId c)) ∧
      ∀ x:PathP MAI, x.IsFilOn I → x.mvPIffEval2 c = x.move g.1 := by
  obtain ⟨σ, S, keep, hSetoidEqMove, fix⟩ :=
    RenamingMemIm.nId7 I (MAI.supId c) (fun _ _ _ _ e => (MAI.supIff e).2) fun _ _ => rfl
  obtain ⟨g, hg, encodeBd, atTopAlgebraMap⟩ := renamingEqBd σ (fun n => congrArg (· + 2) (keep n)) S fix
  have image:I.image σ = I.image (MAI.supId c) := Finset.image_congr hSetoidEqMove
  have agree (ω:SampSpace MAI):coordPart I (MAI.rkBd c ω) (g.symm ω) :=
    ElimH.valBdIff.2 fun n hn => Fin.ext <| by
      rw [← encodeBd (g.symm ω) n, g.apply_symm_apply]
      exact RenamingMemIm.labelEq ω (hSetoidEqMove n hn).symm
  have comap_eq {Y:SampPart MAI} (hY:Y.IsSuppOn I):Setoid.comap (MAI.rkBd c) Y = Y.move g := by
    ext a b
    exact RenamingMemIm.srIff2 hY (agree a) (agree b)
  refine ⟨⟨g, S, hg⟩, image ▸ (atTopAlgebraMap I).1, image ▸ (atTopAlgebraMap I).2, fun x hx => funext fun t => ?_⟩
  change PathP.mvPIffEval2 c x t = SampPart.move g (x t)
  rcases le_or_gt t 0 with ht | ht
  · rw [PathP.mvPIffEval2, ite_eq_left ht, hx.neg t ht, SampPart.move7, (atTopAlgebraMap I).2, image, ← setoidEqIm,
      ← comap_eq (Y := x.restrict I t) le_sup_right, ← inf_assoc]
    rfl
  · rw [PathP.mvPIffEval2, ite_eq_right ht.not_ge, comap_eq (hx.pos t ht)]
end APF
end
end

/- P.M32518 -/
section
noncomputable section
namespace APF.DisjointVars
open ElimH
variable {N:Type} [CoordAlph N] [DecidableEq N] {I I':Finset N} {Y Y' Z:SampPart N}
/-- 按条件分段定义normLeFn -/
def normLeFn (I:Finset N) (a b:SampSpace N):SampSpace N := fun n => if n ∈ I then b n else a n
/-- 推出coordPart I (normLeFn I a b) b -/
theorem valBd49 (a b:SampSpace N):coordPart I (normLeFn I a b) b := valBdIff.2 fun _ hn => ite_eq_left hn
/-- 验证高斯模型的outsidePartL -/
theorem iteEqRight (a b:SampSpace N):outsidePartL I a (normLeFn I a b) := iffElim.2 fun _ hn => (ite_eq_right hn).symm
/-- 逐点得normLeFn I a b=b -/
theorem bE23 {a b:SampSpace N} (h:outsidePartL I a b):normLeFn I a b = b := by
  funext n
  by_cases hn:n ∈ I
  exacts [ite_eq_left hn, (ite_eq_right hn).trans (iffElim.1 h n hn)]
/-- 逐点证a换成b不改变normLeFn -/
theorem iteTrueFalseEq (c:SampSpace N) {a b:SampSpace N} (h:coordPart I a b):normLeFn I c a = normLeFn I c b := by
  funext n
  by_cases hn:n ∈ I
  · simp only [normLeFn, hn, ite_true, valBdIff.1 h n hn]
  · simp only [normLeFn, hn, ite_false]
/-- 逐点核对normLeFn的等式 -/
theorem inter7 (c a:SampSpace N):normLeFn I' c (normLeFn I c a) = normLeFn (I ∩ I') c a := by
  funext n
  by_cases hn:n ∈ I <;> by_cases hn':n ∈ I' <;> simp [normLeFn, hn, hn']
omit [DecidableEq N] in
/-- 推出outsidePartL I≤coordPart I' -/
theorem valBdBd2 (hd:Disjoint I I'):outsidePartL I ≤ coordPart I' :=
  fun _ _ e => valBdIff.2 fun n hn => iffElim.1 e n (Finset.disjoint_right.1 hd hn)
/-- 逐点证交为底元 -/
theorem valEqBot:coordPart I ⊓ outsidePartL I = ⊥ := by
  refine le_bot_iff.1 fun a b e => funext fun n => ?_
  by_cases hn:n ∈ I
  exacts [valBdIff.1 e.1 n hn, iffElim.1 e.2 n hn]
/-- 推出Y⊓outsidePartL I=⊥ -/
theorem bot16 (h:Y ≤ coordPart I):Y ⊓ outsidePartL I = ⊥ :=
  le_bot_iff.1 ((inf_le_inf_right _ h).trans valEqBot.le)
omit [DecidableEq N] in
/-- 高斯模型中有Y.IsSuppOn I' -/
theorem sr65 (h:Y.IsSuppOn I) (le:I ⊆ I'):Y.IsSuppOn I' := (valBdBd le).trans h
/-- 推出(Y⊓Y').IsSuppOn (I ∪ I') -/
theorem sr130 (h:Y.IsSuppOn I) (h':Y'.IsSuppOn I'):(Y ⊓ Y').IsSuppOn (I ∪ I') :=
  le_inf (sr65 h Finset.subset_union_left) (sr65 h' Finset.subset_union_right)
/-- 分类得Y.IsSuppOn (I ∩ I') -/
theorem sr146 (h:Y.IsSuppOn I) (h':Y.IsSuppOn I'):Y.IsSuppOn (I ∩ I') := fun a b e =>
  Y.trans (h' (valBdIff.2 fun n hn => by
    by_cases hI:n ∈ I
    · rw [normLeFn, ite_eq_left hI, valBdIff.1 e n (Finset.mem_inter.2 ⟨hI, hn⟩)]
    · rw [normLeFn, ite_eq_right hI])) (h (valBd49 a b))
/-- 双向比较，将并写作Y值 -/
theorem valEqY (h:Y.IsSuppOn I):Y ⊓ outsidePartL I ⊔ coordPart I = Y := by
  refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
  have h₁:(Y ⊓ outsidePartL I) a (normLeFn I a b) := ⟨Y.trans e (Y.symm (h (valBd49 a b))), iteEqRight a b⟩
  exact (Y ⊓ outsidePartL I ⊔ coordPart I).trans (le_sup_left (a := Y ⊓ outsidePartL I) h₁) (le_sup_right (b := coordPart I) (valBd49 a b))
/-- 分类证Y保持交 -/
theorem union8 (h:Y.IsSuppOn I) (h':Y'.IsSuppOn I') (hd:Disjoint I I') :
    Y ⊓ outsidePartL I ⊔ Y' ⊓ outsidePartL I' = Y ⊓ Y' ⊓ outsidePartL (I ∪ I') := by
  refine le_antisymm (sup_le (le_inf (le_inf inf_le_left ?_) ?_) (le_inf (le_inf ?_ inf_le_left) ?_))
    fun a b e => ?_
  · exact inf_le_right.trans ((valBdBd2 hd).trans h')
  · exact inf_le_right.trans (hnLeA Finset.subset_union_left)
  · exact inf_le_right.trans ((valBdBd2 hd.symm).trans h)
  · exact inf_le_right.trans (hnLeA Finset.subset_union_right)
  have h₁:(Y ⊓ outsidePartL I) a (normLeFn I a b) := ⟨Y.trans e.1.1 (Y.symm (h (valBd49 a b))), iteEqRight a b⟩
  have h₂:(Y' ⊓ outsidePartL I') (normLeFn I a b) b := by
    refine ⟨Y'.trans (Y'.symm (h' (valBdBd2 hd (iteEqRight a b)))) e.1.2, iffElim.2 fun n hn => ?_⟩
    by_cases hI:n ∈ I
    · exact ite_eq_left hI
    · exact (ite_eq_right hI).trans (iffElim.1 e.2 n (by simp [hI, hn]))
  exact Setoid.trans' _ (le_sup_left (b := Y' ⊓ outsidePartL I') h₁) (le_sup_right (a := Y ⊓ outsidePartL I) h₂)
/-- 要求高斯模型中传递Z条件 -/
def ElimAct (I:Finset N) (Z:SampPart N):Prop := ∀ c a b, Z a b → Z (normLeFn I c a) (normLeFn I c b)
/-- 推出ElimAct I (Y⊓outsidePartL I) -/
theorem valBd45 (h:Y.IsSuppOn I):ElimAct I (Y ⊓ outsidePartL I) := fun c a b e =>
  ⟨Y.trans (h (valBd49 c a)) (Y.trans e.1 (Y.symm (h (valBd49 c b)))),
    (outsidePartL I).trans ((outsidePartL I).symm (iteEqRight c a)) (iteEqRight c b)⟩
/-- 化简得ElimAct (I ∩ I') Z -/
theorem ElimAct.eval24 (h:ElimAct I Z) (h':ElimAct I' Z):ElimAct (I ∩ I') Z := fun c a b e => by
  simpa only [inter7] using h' c _ _ (h c a b e)
/-- 用交与并展开Z -/
theorem ElimAct.zEqBd (h:ElimAct I Z) (le:Z ≤ outsidePartL I):Z = (Z ⊔ coordPart I) ⊓ outsidePartL I := by
  refine le_antisymm (le_inf le_sup_left le) fun a b e => ?_
  have hle:Z ⊔ coordPart I ≤ Setoid.comap (normLeFn I a) Z :=
    sup_le (h a) fun u v huv => by
      change Z (normLeFn I a u) (normLeFn I a v)
      rw [iteTrueFalseEq a huv]
  have := hle e.1
  change Z (normLeFn I a a) (normLeFn I a b) at this
  rwa [bE23 ((outsidePartL I).refl' a), bE23 e.2] at this
/-- 分类得Z≤outsidePartL (I ∩ I') -/
theorem zLeInter (h:Z ≤ outsidePartL I) (h':Z ≤ outsidePartL I'):Z ≤ outsidePartL (I ∩ I') := fun a b e =>
  iffElim.2 fun n hn => by
    by_cases hI:n ∈ I
    exacts [iffElim.1 (h' e) n fun hI' => hn (Finset.mem_inter.2 ⟨hI, hI'⟩), iffElim.1 (h e) n hI]
omit [DecidableEq N] in
/-- 高斯模型中move为底元 -/
theorem elimInrEqBot (g:Equiv.Perm (SampSpace N)):(⊥ : SampPart N).move g = ⊥ := (elimInr8 g).map_bot
omit [DecidableEq N] in
/-- 高斯模型中move为顶元 -/
theorem elimInrEqTop (g:Equiv.Perm (SampSpace N)):(⊤ : SampPart N).move g = ⊤ := (elimInr8 g).map_top
/-- 分类，把move化为outsidePartL -/
theorem move14 {g:Equiv.Perm (SampSpace N)} (hg:Renaming g I) (hd:Disjoint I I') :
    (outsidePartL I').move g = outsidePartL I' := by
  have split:outsidePartL I' = coordPart I ⊓ outsidePartL (I ∪ I') := by
    refine le_antisymm (le_inf (valBdBd2 hd.symm) (hnLeA Finset.subset_union_right)) fun a b e => ?_
    refine iffElim.2 fun n hn => ?_
    by_cases hI:n ∈ I
    exacts [valBdIff.1 e.1 n hI, iffElim.1 e.2 n (by simp [hI, hn])]
  rw [split, SampPart.move7, hg.valBdE.1, (hg.mono Finset.subset_union_left).valBdE.2]
omit [DecidableEq N] in
/-- 化简得Renaming (r*g*r⁻¹) I' -/
theorem renamingI {g r:Equiv.Perm (SampSpace N)} (hg:Renaming g I) (h₁:(coordPart I).move r = coordPart I')
    (h₂:(outsidePartL I).move r = outsidePartL I'):Renaming (r*g*r⁻¹) I' := by
  rw [Renaming, ← h₁, ← h₂]
  refine ⟨fun ω => ?_, fun ω ω' e => ?_⟩
  · simpa [elimInrIff, Equiv.Perm.inv_def] using hg.1 (r.symm ω)
  · simpa [elimInrIff, Equiv.Perm.inv_def] using hg.2 _ _ (elimInrIff.1 e)
end APF.DisjointVars
end
end

/- P.M46987 -/
section
open Filter Topology
noncomputable section
namespace APF.DisjointVars
open ElimH PathP
/-- 要求AntiAnti含finite及左分量 -/
structure AntiAnti {α:Type*} (f:ℝ → α):Prop where
  finite:(Set.range f).Finite
  left: ∀ t, ∀ᶠ s in 𝓝[≤] t, f s = f t
namespace AntiAnti
variable {α β γ:Type*} {f:ℝ → α} {g:ℝ → β}
/-- 构造AntiAnti所需见证 -/
theorem const (a:α):AntiAnti fun _:ℝ => a :=
  ⟨(Set.finite_singleton a).subset (by rintro _ ⟨_, rfl⟩; rfl), fun _ => .of_forall fun _ => rfl⟩
/-- 改写传递AntiAnti条件 -/
theorem map₂ (hf:AntiAnti f) (hg:AntiAnti g) (φ:α → β → γ):AntiAnti fun t => φ (f t) (g t) where
  finite := (hf.finite.image2 φ hg.finite).subset (by
    rintro _ ⟨t, rfl⟩
    exact ⟨_, ⟨t, rfl⟩, _, ⟨t, rfl⟩, rfl⟩)
  left t := by
    filter_upwards [hf.left t, hg.left t] with s h₁ h₂
    rw [h₁, h₂]
/-- 高斯模型中传递AntiAnti条件 -/
theorem map (hf:AntiAnti f) (φ:α → γ):AntiAnti fun t => φ (f t) := hf.map₂ hf fun a _ => φ a
/-- 分情形时用c控制AntiAnti -/
theorem evRange (c:ℝ):AntiAnti fun t:ℝ => t ≤ c where
  finite := Set.toFinite _
  left t := by
    rcases le_or_gt t c with h | h
    · filter_upwards [self_mem_nhdsWithin] with s (hs:s ≤ t)
      exact propext (iff_of_true (hs.trans h) h)
    · filter_upwards [Ioc_mem_nhdsLE h] with s hs
      exact propext (iff_of_false hs.1.not_ge h.not_ge)
/-- 用c控制AntiAnti -/
theorem computableGt2 {f':ℝ → α} (hf:AntiAnti f) (hf':AntiAnti f') (c:ℝ):AntiAnti fun t => if t ≤ c then f t else f' t := by
  classical
  convert (evRange c).map₂ (hf.map₂ hf' Prod.mk) fun p z => if p then z.1 else z.2
/-- 验证φ满足AntiAnti -/
theorem comp (hf:AntiAnti f) {φ:ℝ → ℝ} (hc:Continuous φ) (hm:Monotone φ):AntiAnti fun t => f (φ t) where
  finite := hf.finite.subset (Set.range_comp_subset_range φ f)
  left t :=
    have maps:Set.MapsTo φ (Set.Iic t) (Set.Iic (φ t)) := fun _ hs => hm hs
    (hc.continuousWithinAt.tendsto_nhdsWithin maps).eventually (hf.left (φ t))
/-- 选取ε使f s=f t -/
theorem ioc17 (hf:AntiAnti f) (t:ℝ): ∃ ε > 0, ∀ s ∈ Set.Ioc (t-ε) t, f s = f t := by
  obtain ⟨l, hl, h⟩ := mem_nhdsLE_iff_exists_Ioc_subset.1 (hf.left t)
  exact ⟨t-l, sub_pos.2 hl, fun s hs => h (by simpa using hs)⟩
end AntiAnti
variable {N:Type} [CoordAlph N] [DecidableEq N] {I I':Finset N} {x x':PathP N} {Y Y':ℝ → SampPart N}
omit [DecidableEq N] in
/-- 高斯模型中有AntiAnti x -/
theorem finUpwards (h:x.IsFilOn I):AntiAnti x where
  finite := h.finite
  left t := by
    obtain ⟨ε, hε, h⟩ := h.left t
    filter_upwards [Ioc_mem_nhdsLE (sub_lt_self t hε)] with s hs using h s hs
/-- 要求PropextH含ofapplyA及mono -/
structure PropextH (I:Finset N) (Y:ℝ → SampPart N):Prop where
  ofapplyA:AntiAnti Y
  mono:Monotone Y
  on: ∀ t, (Y t).IsSuppOn I
  low: ∃ t, Y t ≤ coordPart I
  high: ∃ t, Y t = ⊤
/-- 按条件分段定义iocLE -/
abbrev iocLE (I:Finset N) (Y:ℝ → SampPart N):PathP N := fun t => if t ≤ 0 then Y t ⊓ outsidePartL I else Y t
omit [DecidableEq N] in
/-- 推出(x.restrict I t).IsSuppOn I -/
theorem sr69 (x:PathP N) (I:Finset N) (t:ℝ):(x.restrict I t).IsSuppOn I := le_sup_right
/-- 逐点得(iocLE I Y).restrict I=Y -/
theorem yE23 (h: ∀ t, (Y t).IsSuppOn I):(iocLE I Y).restrict I = Y := by
  funext t
  rw [PathP.restrict, iocLE]
  split_ifs
  exacts [valEqY (h t), sup_eq_left.2 (h t)]
omit [DecidableEq N] in
/-- 逐点得iocLE I (x.restrict I)=x -/
theorem xE45 (h:x.IsFilOn I):iocLE I (x.restrict I) = x := by
  funext t
  rw [iocLE]
  split_ifs with ht
  exacts [(h.neg t ht).symm, sup_eq_left.2 (h.pos t (not_le.1 ht))]
omit [DecidableEq N] in
/-- 改写得PropextH I (x.restrict I) -/
theorem ofApplyValBd (h:x.IsFilOn I):PropextH I (x.restrict I) where
  ofapplyA := (finUpwards h).map (· ⊔ coordPart I)
  mono _ _ st := sup_le_sup_right (h.mono st) _
  on := sr69 x I
  low := h.low.imp fun t ht => by rw [PathP.restrict, ht, bot_sup_eq]
  high := h.high.imp fun t ht => by rw [PathP.restrict, ht, top_sup_eq]
/-- 反证得(iocLE I Y).IsFilOn I -/
theorem PropextH.moveA (h:PropextH I Y):(iocLE I Y).IsFilOn I := by
  have ofapplyA:AntiAnti (iocLE I Y) := (h.ofapplyA.map (· ⊓ outsidePartL I)).computableGt2 h.ofapplyA 0
  refine ⟨fun s t st => ?_, ofapplyA.finite, ofapplyA.ioc17, ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [iocLE, iocLE]
    split_ifs with hs ht ht
    exacts [inf_le_inf_right _ (h.mono st), inf_le_left.trans (h.mono st), absurd (st.trans ht) hs, h.mono st]
  · obtain ⟨t, ht⟩ := h.low
    exact ⟨min t 0, (ite_eq_left (min_le_right _ _)).trans (bot16 ((h.mono (min_le_left _ _)).trans ht))⟩
  · obtain ⟨t, ht⟩ := h.high
    exact ⟨max t 1, (ite_eq_right (zero_lt_one.trans_le (le_max_right _ _)).not_ge).trans
      (top_le_iff.1 (ht.ge.trans (h.mono (le_max_left _ _))))⟩
  · rw [iocLE, ite_eq_right ht.not_ge]
    exact h.on t
  · rw [yE23 h.on, iocLE, ite_eq_left ht]
omit [DecidableEq N] in
/-- 由单调性传递PropextH条件 -/
theorem PropextH.comp (h:PropextH I Y) {φ:ℝ → ℝ} (hc:Continuous φ) (hm:Monotone φ) (hs:φ.Surjective) :
    PropextH I fun t => Y (φ t) :=
  ⟨h.ofapplyA.comp hc hm, h.mono.comp hm, fun _ => h.on _, hs.exists.1 h.low, hs.exists.1 h.high⟩
/-- PropextH对交的封闭性 -/
theorem PropextH.degLeN (h:PropextH I Y) (h':PropextH I' Y'):PropextH (I ∪ I') fun t => Y t ⊓ Y' t where
  ofapplyA := h.ofapplyA.map₂ h'.ofapplyA (· ⊓ ·)
  mono := h.mono.inf h'.mono
  on t := sr130 (h.on t) (h'.on t)
  low := by
    obtain ⟨t, ht⟩ := h.low
    obtain ⟨t', ht'⟩ := h'.low
    refine ⟨min t t', fun a b e => valBdIff.2 fun n hn => ?_⟩
    rcases Finset.mem_union.1 hn with hn | hn
    exacts [valBdIff.1 (ht (h.mono (min_le_left _ _) e.1)) n hn,
      valBdIff.1 (ht' (h'.mono (min_le_right _ _) e.2)) n hn]
  high := by
    obtain ⟨t, ht⟩ := h.high
    obtain ⟨t', ht'⟩ := h'.high
    exact ⟨max t t', top_le_iff.1 (le_inf (ht.ge.trans (h.mono (le_max_left _ _)))
      (ht'.ge.trans (h'.mono (le_max_right _ _))))⟩
omit [DecidableEq N] in
/-- 分类时用a控制PropextH -/
theorem valBdGt2 {Z:SampPart N} (h:Z.IsSuppOn I) (a b:ℝ) (hab:a ≤ b) :
    PropextH I fun t => if t ≤ a then coordPart I else if t ≤ b then Z else ⊤ where
  ofapplyA := (AntiAnti.const _).computableGt2 ((AntiAnti.const _).computableGt2 (AntiAnti.const _) b) a
  mono s t st := by
    dsimp only
    split_ifs <;> first | exact le_rfl | exact le_top | exact h | (exfalso; linarith)
  on t := by
    split_ifs
    exacts [le_rfl, h, le_top]
  low := ⟨a, (ite_eq_left le_rfl).le⟩
  high := ⟨b+1, by rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]⟩
/-- 逐点，把F Z化为iocLE -/
theorem diteEqLeftConstEq2 (Z:SampPart N) (I:Finset N) :
    F Z = iocLE I fun t => if t ≤ 0 then coordPart I else if t ≤ 1 then Z else ⊤ := by
  funext t
  rw [F, iocLE]
  split_ifs
  exacts [valEqBot.symm, rfl, rfl]
/-- 逐点，将negStep化为差 -/
theorem valBd26 (Z:SampPart N) (I:Finset N) :
    negStep Z I = iocLE I fun t => if t ≤ -1 then coordPart I else if t ≤ 0 then Z else ⊤ := by
  funext t
  rw [negStep, iocLE]
  split_ifs
  exacts [valEqBot.symm, by exfalso; linarith, rfl, rfl]
omit [DecidableEq N] in
/-- 按定义，把x.lift ϱ I化为iocLE -/
theorem poly16 (ϱ:ℝ) (I:Finset N) (x:PathP N):x.lift ϱ I = iocLE I fun t => x.restrict I (t-ϱ) := rfl
/-- 改写得t/ξ≤0↔t≤0 -/
theorem iffLeIffZeroMul {ξ t:ℝ} (hξ:0 < ξ):t/ξ ≤ 0 ↔ t ≤ 0 := by rw [div_le_iff₀ hξ, zero_mul]
omit [DecidableEq N] in
/-- 逐点，把dilate化为iocLE -/
theorem evalIffE13 {ξ:ℝ} (hξ:0 < ξ):(iocLE I Y).dilate ξ = iocLE I fun t => Y (t/ξ) := by
  funext t
  simp only [dilate, iocLE, iffLeIffZeroMul hξ]
/-- 逐点，把和化为交 -/
theorem union9 (h: ∀ t, (Y t).IsSuppOn I) (h': ∀ t, (Y' t).IsSuppOn I') (hd:Disjoint I I') :
    (iocLE I Y).add (iocLE I' Y') = iocLE (I ∪ I') fun t => Y t ⊓ Y' t := by
  funext t
  simp only [add, iocLE]
  split_ifs
  exacts [union8 (h t) (h' t) hd, rfl]
omit [DecidableEq N] in
/-- 逐点，把move化为iocLE -/
theorem move18 {g:Equiv.Perm (SampSpace N)} (h:(outsidePartL I).move g = outsidePartL I') :
    (iocLE I Y).move g = iocLE I' fun t => (Y t).move g := by
  funext t
  simp only [PathP.move, iocLE]
  split_ifs
  exacts [by rw [SampPart.move7, h], rfl]
omit [DecidableEq N] in
/-- 由单调性传递PropextH条件 -/
theorem PropextH.move (h:PropextH I Y) {g:Equiv.Perm (SampSpace N)} (hg:(coordPart I).move g = coordPart I') :
    PropextH I' fun t => (Y t).move g where
  ofapplyA := h.ofapplyA.map _
  mono := (monotoneInr g).comp h.mono
  on t := hg.ge.trans (monotoneInr g (h.on t))
  low := h.low.imp fun _ ht => (monotoneInr g ht).trans hg.le
  high := h.high.imp fun _ ht => by rw [ht, elimInrEqTop]
/-- 将x.add化为交 -/
theorem union5 (h:x.IsFilOn I) (h':x'.IsFilOn I') (hd:Disjoint I I') :
    x.add x' = iocLE (I ∪ I') fun t => x.restrict I t ⊓ x'.restrict I' t := by
  rw [← union9 (sr69 x I) (sr69 x' I') hd, xE45 h, xE45 h']
/-- 由单调性得x.IsFilOn (I ∩ I') -/
theorem monoFin3 (h:x.IsFilOn I) (h':x.IsFilOn I'):x.IsFilOn (I ∩ I') := by
  refine ⟨h.mono, h.finite, h.left, h.low, h.high, fun t ht => sr146 (h.pos t ht) (h'.pos t ht), fun t ht => ?_⟩
  have hNegE: ∀ {J}, x.IsFilOn J → ElimAct J (x t) := fun hJA => hJA.neg t ht ▸ valBd45 (sr69 x _ t)
  exact ((hNegE h).eval24 (hNegE h')).zEqBd
    (zLeInter ((h.neg t ht).le.trans inf_le_right) ((h'.neg t ht).le.trans inf_le_right))
end APF.DisjointVars
end
end

/- P.M06497 -/
section
open scoped BigOperators
noncomputable section
namespace APF.DisjointVars
open ElimH
section Finite
variable {A B α β:Type*} [Fintype A] [Fintype B]
/-- 化简证展开证degMinpoly为正 -/
private theorem valPos22 {p:A → Prop} {a:A} (h:p a):0 < ContDifferentiable.degMinpoly p := by
  unfold ContDifferentiable.degMinpoly
  refine div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨a, by simpa using h⟩)) ?_
  exact Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)
/-- 按定义证degMinpoly为正 -/
private theorem valPosLt (f:A → α) (a:A):0 < ContDifferentiable.degMinpoly fun u => f u = f a := valPos22 (a := a) rfl
/-- 核对degMinpoly与积相等 -/
private theorem mul783 (p:A → Prop) (q:B → Prop) :
    ContDifferentiable.degMinpoly (fun z:A × B => p z.1 ∧ q z.2) = ContDifferentiable.degMinpoly p*ContDifferentiable.degMinpoly q := by
  classical
  unfold ContDifferentiable.degMinpoly
  rw [div_mul_div_comm, Fintype.card_prod, ← Nat.cast_mul, ← Nat.cast_mul, ← Finset.card_product]
  congr 3
  ext z
  simp
/-- 把联合H分解为两项和 -/
theorem add364 [Nonempty A] [Nonempty B] (f:A → α) (g:B → β) :
    ContDifferentiable.H (fun z:A × B => (f z.1, g z.2)) = ContDifferentiable.H f+ContDifferentiable.H g := by
  have hA:(Fintype.card A:ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hB:(Fintype.card B:ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hptAux: ∀ z:A × B, -Real.log (ContDifferentiable.degMinpoly fun z':A × B => (f z'.1, g z'.2) = (f z.1, g z.2)) =
      -Real.log (ContDifferentiable.degMinpoly fun a => f a = f z.1) + -Real.log (ContDifferentiable.degMinpoly fun b => g b = g z.2) := fun z => by
    simp only [Prod.mk.injEq]
    rw [mul783 (fun a => f a = f z.1) fun b => g b = g z.2,
      Real.log_mul (valPosLt f _).ne' (valPosLt g _).ne', neg_add]
  rw [ContDifferentiable.log25, ContDifferentiable.log25 f, ContDifferentiable.log25 g]
  simp only [hptAux, Finset.sum_add_distrib, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_prod, Nat.cast_mul, ← Finset.mul_sum]
  field_simp
/-- 双向比较得f a=f a' -/
theorem cardPosEq {f:A → α} {g:A → β} (h: ∀ a a', f a = f a' → g a = g a') (e:ContDifferentiable.H f ≤ ContDifferentiable.H g)
    {a a':A} (hg:g a = g a'):f a = f a' := by
  classical
  have hA:(0:ℝ) < Fintype.card A := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)
  have hsub: ∀ b, (Finset.univ.filter fun u => f u = f b) ⊆ Finset.univ.filter fun u => g u = g b :=
    fun b u hu => by simpa using h u b (by simpa using hu)
  have hpr: ∀ b, (ContDifferentiable.degMinpoly fun u => f u = f b) ≤ ContDifferentiable.degMinpoly fun u => g u = g b := fun b => by
    unfold ContDifferentiable.degMinpoly
    refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) hA.le
    convert Finset.card_le_card (hsub b)
  have hle: ∀ b ∈ Finset.univ, -Real.log (ContDifferentiable.degMinpoly fun u => g u = g b) ≤ -Real.log (ContDifferentiable.degMinpoly fun u => f u = f b) :=
    fun b _ => neg_le_neg (Real.log_le_log (valPosLt f b) (hpr b))
  rw [ContDifferentiable.log25, ContDifferentiable.log25, div_le_div_iff_of_pos_right hA] at e
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 (le_antisymm (Finset.sum_le_sum hle) e) a' (Finset.mem_univ _)
  have hcard := Real.log_injOn_pos (valPosLt g a') (valPosLt f a') (neg_injective heq)
  unfold ContDifferentiable.degMinpoly at hcard
  rw [div_left_inj₀ hA.ne', Nat.cast_inj] at hcard
  have hsetAux := Finset.eq_of_subset_of_card_le (hsub a') (by convert hcard.le)
  have:a ∈ Finset.univ.filter fun u => f u = f a' := by rw [hsetAux]; simpa using hg
  simpa using this
end Finite
variable {N:Type} [CoordAlph N] [DecidableEq N] {I I':Finset N} {Y Y':SampPart N}
/-- 化简验证coordPart -/
theorem valBdGt (I:Finset N) (ω:SampSpace N):coordPart I (extendZero I fun n => ω n) ω :=
  valBdIff.2 fun n hn => by simp [extendZero, hn]
/-- 构造partEnt所需见证 -/
theorem szGtQuotient (I:Finset N) (Y:SampPart N) :
    partEnt I Y = ContDifferentiable.H fun a:(n:I) → Fin (CoordAlph.size (n:N)) => Quotient.mk Y (extendZero I a) := by
  rw [partEnt, ContDifferentiable.log25, Finset.expect_eq_sum_div_card, Finset.card_univ]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.nnratCast_dens, ContDifferentiable.degMinpoly]
  congr 5
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
  exact ⟨Y.symm', Y.symm'⟩
/-- 改写得partEnt I Y'≤partEnt I Y -/
theorem quotientSoundLe (I:Finset N) (h:Y ≤ Y'):partEnt I Y' ≤ partEnt I Y := by
  rw [szGtQuotient, szGtQuotient]
  exact ContDifferentiable.leAntisymmLe fun _ _ e => Quotient.sound (h (Quotient.exact e))
/-- 化简证partEnt为零 -/
theorem topEqZero2 (I:Finset N):partEnt I (⊤ : SampPart N) = 0 := by
  rw [partEnt]
  exact Finset.expect_eq_zero fun a _ => by simp
/-- 改写证双向比较得Y=Y' -/
theorem yE13 (hY:Y.IsSuppOn I) (h:Y ≤ Y') (e:partEnt I Y ≤ partEnt I Y'):Y = Y' := by
  rw [szGtQuotient, szGtQuotient] at e
  refine le_antisymm h fun a b hab => ?_
  have ha := hY (valBdGt I a)
  have hb := hY (valBdGt I b)
  have key := cardPosEq (fun _ _ e => Quotient.sound (h (Quotient.exact e))) e
    (a := fun n => a n) (a' := fun n => b n) (Quotient.sound (Y'.trans (h ha) (Y'.trans hab (Y'.symm (h hb)))))
  exact Y.trans (Y.symm ha) (Y.trans (Quotient.exact key) hb)
/-- 将partEnt化为和 -/
theorem unionEqAdd2 (hd:Disjoint I I') (hY:Y.IsSuppOn I) (hY':Y'.IsSuppOn I') :
    partEnt (I ∪ I') (Y ⊓ Y') = partEnt I Y+partEnt I' Y' := by
  let e := Equiv.piFinsetUnion (fun n:N => Fin (CoordAlph.size n)) hd
  have left: ∀ z, Y (extendZero (I ∪ I') (e z)) (extendZero I z.1) := fun z => hY (valBdIff.2 fun n hn => by
    have hn':n ∈ I ∪ I' := Finset.mem_union_left _ hn
    rw [extendZero, extendZero, dite_eq_left hn, dite_eq_left hn']
    exact Equiv.piFinsetUnion_left _ hd hn hn')
  have right: ∀ z, Y' (extendZero (I ∪ I') (e z)) (extendZero I' z.2) := fun z => hY' (valBdIff.2 fun n hn => by
    have hn':n ∈ I ∪ I' := Finset.mem_union_right _ hn
    rw [extendZero, extendZero, dite_eq_left hn, dite_eq_left hn']
    exact Equiv.piFinsetUnion_right _ hd hn hn')
  rw [szGtQuotient, szGtQuotient, szGtQuotient, ← add364, ← ContDifferentiable.unfoldCongrEq e]
  refine ContDifferentiable.leUnfoldEq fun z z' => ?_
  simp only [Prod.mk.injEq, Function.comp_apply, Quotient.eq]
  exact ⟨fun h => ⟨Y.trans (left z) (Y.trans h.1 (Y.symm (left z'))),
      Y'.trans (right z) (Y'.trans h.2 (Y'.symm (right z')))⟩,
    fun h => ⟨Y.trans (Y.symm (left z)) (Y.trans h.1 (left z')),
      Y'.trans (Y'.symm (right z)) (Y'.trans h.2 (right z'))⟩⟩
/-- 改写得partEnt I' Y=partEnt I Y -/
theorem disjointLeTopEq (h:I ⊆ I') (hY:Y.IsSuppOn I):partEnt I' Y = partEnt I Y := by
  have := unionEqAdd2 (I' := I' \ I) (Y' := ⊤) Finset.disjoint_sdiff hY le_top
  rwa [Finset.union_sdiff_of_subset h, inf_top_eq, topEqZero2, add_zero] at this
end APF.DisjointVars
end
end

/- P.M73749 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
variable {N:Type} [CoordAlph N] [DecidableEq N]
/-- 验证高斯模型的partEnt -/
theorem szGtQuotient (I:Finset N) (Y:SampPart N) :
    partEnt I Y = ContDifferentiable.H fun a:(n:I) → Fin (CoordAlph.size (n:N)) => Quotient.mk Y (extendZero I a) :=
  DisjointVars.szGtQuotient I Y
/-- 高斯模型中有0≤partEnt I Y -/
theorem valNonneg43 (I:Finset N) (Y:SampPart N):0 ≤ partEnt I Y :=
  (szGtQuotient I Y).symm ▸ ContDifferentiable.valNonneg20 _
/-- 高斯模型中partEnt为零 -/
theorem topEqZero2 (I:Finset N):partEnt I (⊤ : SampPart N) = 0 :=
  DisjointVars.topEqZero2 I
/-- 比较partEnt在Y'和Y处 -/
theorem quotientSoundLe (I:Finset N) {Y Y':SampPart N} (h:Y ≤ Y'):partEnt I Y' ≤ partEnt I Y :=
  DisjointVars.quotientSoundLe I h
/-- 高斯模型中有Y=Y' -/
theorem yE13 {I:Finset N} {Y Y':SampPart N} (hY:Y.IsSuppOn I) (h:Y ≤ Y') (e:partEnt I Y ≤ partEnt I Y') :
    Y = Y' :=
  DisjointVars.yE13 hY h e
/-- I'换成I不改变partEnt -/
theorem disjointLeTopEq {I I':Finset N} (h:I ⊆ I') {Y:SampPart N} (hY:Y.IsSuppOn I):partEnt I' Y = partEnt I Y :=
  DisjointVars.disjointLeTopEq h hY
/-- 将partEnt化为和 -/
theorem unionEqAdd2 {I I':Finset N} (h:Disjoint I I') {Y Y':SampPart N} (hY:Y.IsSuppOn I)
    (hY':Y'.IsSuppOn I'):partEnt (I ∪ I') (Y ⊓ Y') = partEnt I Y+partEnt I' Y' :=
  DisjointVars.unionEqAdd2 h hY hY'
namespace PathP
variable {I I':Finset N} {x x' y:PathP N}
/-- 高斯模型中有x.IsFilOn I' -/
theorem IsFilOn.elimFin (h:x.IsFilOn I) (le:I ⊆ I'):x.IsFilOn I' :=
  ElimH.monoFin h le
/-- 推出x.IsFilOn (I ∩ I') -/
theorem IsFilOn.eval24 (h:x.IsFilOn I) (h':x.IsFilOn I'):x.IsFilOn (I ∩ I') :=
  DisjointVars.monoFin3 h h'
/-- 选取I使(x i).IsFilOn I -/
theorem polyNeNum {κ:Type} [Finite κ] (x:κ → PathP N) (h: ∀ i, (x i).FSF): ∃ I, ∀ i, (x i).IsFilOn I := by
  have := Fintype.ofFinite κ
  choose A hA using h
  exact ⟨Finset.univ.biUnion A, fun i => (hA i).elimFin (Finset.subset_biUnion_of_mem A (Finset.mem_univ i))⟩
/-- 高斯模型中有(F Y).IsFilOn I -/
theorem zeroLeOneMove {Y:SampPart N} (h:Y.IsSuppOn I):(F Y).IsFilOn I :=
  DisjointVars.diteEqLeftConstEq2 Y I ▸ (DisjointVars.valBdGt2 h 0 1 zero_le_one).moveA
/-- 推出(negStep Y I).IsFilOn I -/
theorem smCond2 {Y:SampPart N} (h:Y.IsSuppOn I):(negStep Y I).IsFilOn I :=
  DisjointVars.valBd26 Y I ▸ (DisjointVars.valBdGt2 h (-1) 0 neg_one_lt_zero.le).moveA
/-- 核验高斯模型中的zero -/
theorem evalIff6:(zero:PathP N).IsFilOn I :=
  zeroLeOneMove le_top
/-- 推出(F Y).IsNonnegativeFil -/
theorem iteEqLeftEvalIff {Y:SampPart N} (h:Y.IsSuppOn I):(F Y).IsNonnegativeFil :=
  ⟨⟨I, zeroLeOneMove h⟩, fun _ ht => ite_eq_left ht⟩
/-- 改写得(x.dilate ξ).IsFilOn I -/
theorem IsFilOn.evalIff (h:x.IsFilOn I) {ξ:ℝ} (hξ:0 < ξ):(x.dilate ξ).IsFilOn I := by
  rw [← DisjointVars.xE45 h, DisjointVars.evalIffE13 hξ]
  exact ((DisjointVars.ofApplyValBd h).comp (continuous_id.div_const ξ) (fun _ _ st => div_le_div_of_nonneg_right st hξ.le)
    fun t => ⟨t*ξ, mul_div_cancel_right₀ t hξ.ne'⟩).moveA
/-- 推出(x.add x').IsFilOn (I ∪ I') -/
theorem IsFilOn.add (h:x.IsFilOn I) (h':x'.IsFilOn I') (hd:Disjoint I I'):(x.add x').IsFilOn (I ∪ I') :=
  DisjointVars.union5 h h' hd ▸ ((DisjointVars.ofApplyValBd h).degLeN (DisjointVars.ofApplyValBd h')).moveA
/-- 改写得(x.move g).IsFilOn I' -/
theorem IsFilOn.move (h:x.IsFilOn I) {g:Equiv.Perm (SampSpace N)} (h₁:(coordPart I).move g = coordPart I')
    (h₂:(outsidePartL I).move g = outsidePartL I'):(x.move g).IsFilOn I' := by
  rw [← DisjointVars.xE45 h, DisjointVars.move18 h₂]
  exact ((DisjointVars.ofApplyValBd h).move h₁).moveA
/-- 高斯模型中有(x.move g).FSF -/
theorem FSF.move (h:x.FSF) {g:Equiv.Perm (SampSpace N)} (hg:IsRenaming g):(x.move g).FSF :=
  ElimH.moveA5 h hg (hg.imp fun _ => Renaming.fderivE)
/-- 逐点得x.move g=x -/
theorem IsFilOn.moveEqX (h:x.IsFilOn I') {g:Equiv.Perm (SampSpace N)} (hg:Renaming g I)
    (hd:Disjoint I I'):x.move g = x := by
  rw [← DisjointVars.xE45 h, DisjointVars.move18 (DisjointVars.move14 hg hd)]
  congr 1
  exact funext fun t => hg.moveEqX hd (DisjointVars.sr69 x I' t)
/-- 推出(x.lift ϱ I).IsFilOn I -/
theorem IsFilOn.lift (h:x.IsFilOn I) {ϱ:ℝ} (_hLamBd3:0 ≤ ϱ):(x.lift ϱ I).IsFilOn I :=
  ((DisjointVars.ofApplyValBd h).comp (continuous_sub_right ϱ) (fun _ _ st => sub_le_sub_right st ϱ)
    fun t => ⟨t+ϱ, add_sub_cancel_right t ϱ⟩).moveA
/-- 最终满足IsNonnegativeFil条件 -/
theorem IsFilOn.atTopLift (h:x.IsFilOn I): ∀ᶠ ϱ:ℝ in atTop, (x.lift ϱ I).IsNonnegativeFil := by
  obtain ⟨t₀, ht₀⟩ := (DisjointVars.ofApplyValBd h).low
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (-t₀)] with ϱ h₀ h₁
  refine ⟨⟨I, h.lift h₀⟩, fun t ht => (ite_eq_left ht).trans (DisjointVars.bot16 ?_)⟩
  exact ((DisjointVars.ofApplyValBd h).mono (by linarith)).trans ht₀
omit [DecidableEq N] in
/-- 逐点得x.add x'=x'.add x -/
theorem add_comm' (x x':PathP N):x.add x' = x'.add x :=
  funext fun t => by rw [add, add, sup_comm, inf_comm]
omit [DecidableEq N] in
/-- 逐点得x.add zero=x -/
theorem aevalIffEqX (x:PathP N):x.add zero = x := by
  funext t
  simp only [add, ElimH.evalIffEqBot]
  split_ifs
  exacts [sup_bot_eq _, inf_top_eq _]
omit [DecidableEq N] in
/-- 逐点得x.dilate 1=x -/
theorem evalIffEqX (x:PathP N):x.dilate 1 = x :=
  funext fun t => congrArg x (div_one t)
omit [DecidableEq N] in
/-- 逐点，将dilate写作x.dilate值 -/
theorem evalIffE (ξ finIdx:ℝ) (x:PathP N):(x.dilate finIdx).dilate ξ = x.dilate (ξ*finIdx) :=
  funext fun t => congrArg x (div_div t ξ finIdx)
omit [DecidableEq N] in
/-- 逐点，把dilate化为zero -/
theorem evalIffE6 {ξ:ℝ} (hξ:0 < ξ):(zero:PathP N).dilate ξ = zero := by
  funext t
  simp only [dilate, ElimH.evalIffEqBot, DisjointVars.iffLeIffZeroMul hξ]
omit [DecidableEq N] in
/-- 逐点，把dilate化为和 -/
theorem addEqMul14 {ξ:ℝ} (hξ:0 < ξ) (x x':PathP N):(x.add x').dilate ξ = (x.dilate ξ).add (x'.dilate ξ) := by
  funext t
  simp only [dilate, add, DisjointVars.iffLeIffZeroMul hξ]
omit [DecidableEq N] in
/-- 按定义，把move化为dilate -/
theorem evalIffEqMove (g:Equiv.Perm (SampSpace N)) (ξ:ℝ) (x:PathP N) :
    (x.dilate ξ).move g = (x.move g).dilate ξ := rfl
omit [DecidableEq N] in
/-- 逐点，把move化为和 -/
theorem move_add (g:Equiv.Perm (SampSpace N)) (x x':PathP N) :
    (x.add x').move g = (x.move g).add (x'.move g) := by
  funext t
  simp only [move, add]
  split_ifs
  exacts [SampPart.move12 g _ _, SampPart.move7 g _ _]
omit [DecidableEq N] in
/-- 逐点，把move化为zero -/
theorem evalIff2 (g:Equiv.Perm (SampSpace N)):(zero:PathP N).move g = zero := by
  funext t
  simp only [move, ElimH.evalIffEqBot]
  split_ifs
  exacts [DisjointVars.elimInrEqBot g, DisjointVars.elimInrEqTop g]
omit [DecidableEq N] in
/-- 逐点得(F Y).move g=F (Y.move g) -/
theorem move6 (g:Equiv.Perm (SampSpace N)) (Y:SampPart N):(F Y).move g = F (Y.move g) := by
  funext t
  simp only [move, F]
  split_ifs
  exacts [DisjointVars.elimInrEqBot g, rfl, DisjointVars.elimInrEqTop g]
omit [DecidableEq N] in
/-- 化简得x.lift 0 I=x -/
theorem IsFilOn.valEqZero (h:x.IsFilOn I):x.lift 0 I = x := by
  simp only [DisjointVars.poly16, sub_zero]
  exact DisjointVars.xE45 h
/-- 将提升写作x.lift值 -/
theorem IsFilOn.lift10 (_h:x.IsFilOn I) (ϱ real38:ℝ):(x.lift ϱ I).lift real38 I = x.lift (ϱ+real38) I := by
  rw [DisjointVars.poly16 real38, DisjointVars.poly16 ϱ, DisjointVars.poly16, DisjointVars.yE23 fun _ => DisjointVars.sr69 x I _]
  simp only [sub_sub, add_comm real38 ϱ]
/-- 把提升化为zero -/
theorem smEqEvalIff:(negStep ⊤ I).lift 1 I = (zero:PathP N) := by
  rw [zero, DisjointVars.diteEqLeftConstEq2 ⊤ I, DisjointVars.valBd26, DisjointVars.poly16,
    DisjointVars.yE23 (DisjointVars.valBdGt2 le_top (-1) 0 neg_one_lt_zero.le).on]
  simp only [ite_self, sub_le_iff_le_add, neg_add_cancel]
/-- 把提升化为和 -/
theorem lift9 (h:x.IsFilOn I) (h':x'.IsFilOn I') (hd:Disjoint I I') {ϱ:ℝ} (_hLamBd3:0 ≤ ϱ) :
    (x.add x').lift ϱ (I ∪ I') = (x.lift ϱ I).add (x'.lift ϱ I') := by
  rw [DisjointVars.union5 h h' hd, DisjointVars.poly16, DisjointVars.poly16, DisjointVars.poly16,
    DisjointVars.yE23 ((DisjointVars.ofApplyValBd h).degLeN (DisjointVars.ofApplyValBd h')).on,
    DisjointVars.union9 (fun _ => DisjointVars.sr69 x I _) (fun _ => DisjointVars.sr69 x' I' _) hd]
omit [DecidableEq N] in
/-- 把dilate化为提升 -/
theorem liftEqEvalIff {ξ:ℝ} (hξ:0 < ξ) (ϱ:ℝ) (x:PathP N) :
    (x.lift ϱ I).dilate ξ = (x.dilate ξ).lift (ξ*ϱ) I := by
  rw [DisjointVars.poly16, DisjointVars.poly16, DisjointVars.evalIffE13 hξ]
  simp only [restrict, dilate, sub_div, mul_div_cancel_left₀ ϱ hξ.ne']
/-- 把move化为提升 -/
theorem liftEqMove {g:Equiv.Perm (SampSpace N)} (hg:Renaming g I) (ϱ:ℝ) (x:PathP N) :
    (x.lift ϱ I).move g = (x.move g).lift ϱ I := by
  rw [DisjointVars.poly16, DisjointVars.poly16, DisjointVars.move18 hg.valBdE.2]
  simp only [restrict, move, SampPart.move12, hg.valBdE.1]
/-- 按条件分段定义mprA -/
abbrev mprA {J:Type} (s:Finset J) (x:J → PathP N):PathP N :=
  fun t => if t ≤ 0 then s.sup fun j => x j t else s.inf fun j => x j t
omit [DecidableEq N] in
/-- 逐点得mprA ∅ x=zero -/
theorem emptyEqEvalIff {J:Type} (x:J → PathP N):mprA ∅ x = zero :=
  funext fun t => by rw [mprA, ElimH.evalIffEqBot, Finset.sup_empty, Finset.inf_empty]
omit [DecidableEq N] in
/-- 逐点，将mprA化为和 -/
theorem insertE {J:Type} [DecidableEq J] (s:Finset J) (j:J) (x:J → PathP N) :
    mprA (insert j s) x = (x j).add (mprA s x) := by
  funext t
  simp only [mprA, add, Finset.sup_insert, Finset.inf_insert]
  split_ifs <;> rfl
omit [CoordAlph N] in
/-- 验证disjointUnion3 -/
private theorem disjointUnion3 {J:Type} [DecidableEq J] {s:Finset J} {j:J} {A:J → Finset N}
    (hj:j ∉ s) (hd:((insert j s:Finset J):Set J).PairwiseDisjoint A):Disjoint (A j) (s.biUnion A) :=
  (Finset.disjoint_biUnion_right _ _ _).2 fun _ hi =>
    hd (Finset.mem_insert_self j s) (Finset.mem_insert_of_mem hi) fun e => hj (e ▸ hi)
/-- 由induction_on推得biUnionA -/
theorem biUnionA {J:Type} (s:Finset J) (x:J → PathP N) (A:J → Finset N) (h: ∀ j ∈ s, (x j).IsFilOn (A j))
    (hd:(s:Set J).PairwiseDisjoint A):(mprA s x).IsFilOn (s.biUnion A) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact emptyEqEvalIff x ▸ evalIff6
  | insert j s hj ih =>
    rw [insertE, Finset.biUnion_insert]
    exact (h j (Finset.mem_insert_self j s)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) (hd.subset (Finset.subset_insert j s)))
      (disjointUnion3 hj hd)
omit [DecidableEq N] in
/-- 逐点得mprA s x=mprA s y -/
private theorem supInfCongrEq {J:Type} {s:Finset J} {x y:J → PathP N} (h: ∀ j ∈ s, x j = y j) :
    mprA s x = mprA s y := by
  funext t
  rw [mprA, mprA, Finset.sup_congr rfl fun j hj => congrFun (h j hj) t,
    Finset.inf_congr rfl fun j hj => congrFun (h j hj) t]
omit [DecidableEq N] in
/-- 逐点，将mprA值化为zero -/
private theorem iccLePow {J:Type} (s:Finset J):mprA s (fun _ => (zero:PathP N)) = zero := by
  funext t
  simp only [mprA, ElimH.evalIffEqBot]
  split_ifs
  exacts [Finset.sup_bot s, Finset.inf_top s]
omit [DecidableEq N] in
/-- 逐点，把mprA化为dilate -/
private theorem infPlaceE3 {J:Type} (s:Finset J) (x:J → PathP N) {ξ:ℝ} (hξ:0 < ξ) :
    mprA s (fun j => (x j).dilate ξ) = (mprA s x).dilate ξ := by
  funext t
  simp only [mprA, dilate, DisjointVars.iffLeIffZeroMul hξ]
omit [DecidableEq N] in
/-- 逐点，将mprA化为和 -/
private theorem span57 {J:Type} (s:Finset J) (x y:J → PathP N) :
    mprA s (fun j => (x j).add (y j)) = (mprA s x).add (mprA s y) := by
  funext t
  simp only [mprA, add]
  split_ifs
  exacts [Finset.sup_sup, Finset.inf_inf]
omit [DecidableEq N] in
/-- 由evalIffE推得evalIff19 -/
private theorem evalIff19 (ξ finIdx:ℝ) (x:PathP N):(x.dilate finIdx).dilate ξ = (x.dilate ξ).dilate finIdx := by
  rw [evalIffE, evalIffE, mul_comm]
/-- 选取g满足Renaming -/
private theorem move26 {J:Type} (s:Finset J) (A:J → Finset N)
    (hd:(s:Set J).PairwiseDisjoint A) (g:J → Equiv.Perm (SampSpace N)) (hg: ∀ j ∈ s, Renaming (g j) (A j)) :
    ∃ g', Renaming g' (s.biUnion A) ∧ ∀ x:J → PathP N, (∀ j ∈ s, (x j).IsFilOn (A j)) →
      mprA s (fun j => (x j).move (g j)) = (mprA s x).move g' := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Renaming.ackMem _, fun x _ => by rw [emptyEqEvalIff, emptyEqEvalIff, tag3]⟩
  | insert j s hj ih =>
    have hds := hd.subset (Finset.subset_insert j s)
    have hdj := disjointUnion3 hj hd
    have hgjAux := hg j (Finset.mem_insert_self j s)
    obtain ⟨g', hg', hx⟩ := ih hds fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.biUnion_insert]
    refine ⟨g j*g', (hgjAux.mono Finset.subset_union_left).mul (hg'.mono Finset.subset_union_right), fun x h => ?_⟩
    have hs: ∀ i ∈ s, (x i).IsFilOn (A i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hrestA := (biUnionA s x A hs hds).move hg'.valBdE.1 hg'.valBdE.2
    rw [insertE, insertE, hx x hs, move_mul, move_add, move_add,
      (h j (Finset.mem_insert_self j s)).moveEqX hg' hdj.symm, hrestA.moveEqX hgjAux hdj]
end PathP
/-- 要求PlusIffMoveAdd含plus及zero -/
structure PlusIffMoveAdd (Q:PathP N → Prop):Prop where
  plus: ∀ {x}, Q x → x.FSF
  zero:Q PathP.zero
  scale: ∀ {x} {ξ:ℝ}, Q x → 0 < ξ → Q (x.dilate ξ)
  add: ∀ {x x' I I'}, Q x → Q x' → x.IsFilOn I → x'.IsFilOn I' → Disjoint I I' → Q (x.add x')
  move: ∀ {x g}, Q x → IsRenaming g → Q (x.move g)
/-- 构造PlusIffMoveAdd所需见证 -/
theorem leTopMap:PlusIffMoveAdd (PathP.IsNonnegativeFil:PathP N → Prop) := by
  refine ⟨And.left, PathP.iteEqLeftEvalIff (I := ∅) le_top, fun h hξ => ⟨h.1.imp fun _ h => h.evalIff hξ, fun t ht => ?_⟩,
    fun hx hx' h h' hd => ⟨⟨_, h.add h' hd⟩, fun t ht => ?_⟩, fun h hg => ⟨h.1.move hg, fun t ht => ?_⟩⟩
  · exact h.2 _ ((DisjointVars.iffLeIffZeroMul hξ).2 ht)
  · rw [PathP.add, ite_eq_left ht, hx.2 t ht, hx'.2 t ht, sup_idem]
  · rw [PathP.move, h.2 t ht, DisjointVars.elimInrEqBot]
/-- 构造PlusIffMoveAdd所需见证 -/
theorem evalIffMap:PlusIffMoveAdd (PathP.FSF:PathP N → Prop) :=
  ⟨id, ⟨∅, PathP.evalIff6⟩, fun h hξ => h.imp fun _ h => h.evalIff hξ, fun _ _ h h' hd => ⟨_, h.add h' hd⟩,
    fun h hg => h.move hg⟩
namespace PathP
variable {I:Finset MAI} {x x':PathP MAI}
/-- 由l.foldr构造listSum -/
abbrev listSum (l:List (PathP MAI)):PathP MAI := l.foldr PathP.add PathP.zero
/-- 对n归纳，把listSum化为mprA -/
theorem ofFnEqUniv {n:ℕ} (x:Fin n → PathP MAI):listSum (List.ofFn x) = mprA Finset.univ x := by
  induction n with
  | zero => exact (emptyEqEvalIff x).symm
  | succ n ih =>
    rw [List.ofFn_succ, listSum, List.foldr_cons, ← listSum, ih, Fin.univ_succ]
    funext t
    simp only [mprA, add, Finset.sup_cons, Finset.inf_cons, Finset.sup_map, Finset.inf_map]
    split_ifs <;> rfl
/-- 由hg推得mvPIffEval2 -/
theorem IsFilOn.mvPIffEval2 (h:x.IsFilOn I) (c:ℕ):(x.mvPIffEval2 c).IsFilOn (I.image (MAI.supId c)) := by
  obtain ⟨g, h₁, h₂, hg⟩ := move5 c I
  exact hg x h ▸ h.move h₁ h₂
/-- 把mvPIffEval2化为zero -/
theorem evalIff8 (c:ℕ):(zero:PathP MAI).mvPIffEval2 c = zero := by
  obtain ⟨g, -, -, hg⟩ := move5 c ∅
  rw [hg _ evalIff6, evalIff2]
/-- 逐点，把mvPIffEval2化为dilate -/
theorem evalIffE20 (c:ℕ) {ξ:ℝ} (hξ:0 < ξ) (x:PathP MAI):(x.dilate ξ).mvPIffEval2 c = (x.mvPIffEval2 c).dilate ξ := by
  funext t
  simp only [mvPIffEval2, dilate, DisjointVars.iffLeIffZeroMul hξ]
/-- 把mvPIffEval2化为和 -/
theorem subsetLeftRightEq (c:ℕ) {I':Finset MAI} (h:x.IsFilOn I) (h':x'.IsFilOn I') (hd:Disjoint I I') :
    (x.add x').mvPIffEval2 c = (x.mvPIffEval2 c).add (x'.mvPIffEval2 c) := by
  obtain ⟨g, -, -, hg⟩ := move5 c (I ∪ I')
  rw [hg _ (h.add h' hd), hg _ (h.elimFin Finset.subset_union_left),
    hg _ (h'.elimFin Finset.subset_union_right), move_add]
end PathP
/-- BlockCopies含I及q -/
structure BlockCopies (m:ℕ) where
  I:Fin m → Finset MAI
  pairwise_disjoint_blocks:Pairwise fun j j' => Disjoint (I j) (I j')
  q:Fin m → ℕ
  pos: ∀ j, 0 < q j
  g: ∀ j, Fin (q j) → renamingGroup MAI
  I': ∀ j, Fin (q j) → Finset MAI
  move_coordinatePartition: ∀ j k, SampPart.move (g j k).1 (coordPart (I j)) = coordPart (I' j k)
  move_outsidePartition: ∀ j k, SampPart.move (g j k).1 (outsidePartL (I j)) = outsidePartL (I' j k)
  pairwise_disjoint_copies:Pairwise fun a b:Σ j, Fin (q j) => Disjoint (I' a.1 a.2) (I' b.1 b.2)
/-- 由PathP.listSum构造pow -/
abbrev BlockCopies.pow {m:ℕ} (c:BlockCopies m) (x:Fin m → PathP MAI):PathP MAI :=
  PathP.listSum (List.ofFn fun j =>
    (PathP.listSum (List.ofFn fun k => (x j).move (c.g j k).1)).dilate (1 / √(c.q j)))
namespace BlockCopies
variable {m:ℕ} (c:BlockCopies m) {x:Fin m → PathP MAI}
/-- 1/√(c.q j:ℝ)为正 -/
private theorem logPos5 (j:Fin m):0 < 1 / √(c.q j:ℝ) :=
  one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos j)))
/-- 由pow推得ofFnA -/
theorem ofFnA (h: ∀ j, (x j).IsFilOn (c.I j)):(c.pow x).FSF ∧ (PathP.listSum (List.ofFn x)).FSF := by
  simp only [pow, PathP.ofFnEqUniv]
  refine ⟨⟨_, PathP.biUnionA _ _ (fun j => Finset.univ.biUnion (c.I' j)) (fun j _ => ?_) fun j _ j' _ ne => ?_⟩,
    ⟨_, PathP.biUnionA _ _ c.I (fun j _ => h j) fun _ _ _ _ ne => c.pairwise_disjoint_blocks ne⟩⟩
  · refine (PathP.biUnionA _ _ _ (fun k _ => (h j).move (c.move_coordinatePartition j k) (c.move_outsidePartition j k)) fun k _ k' _ ne => ?_).evalIff
      (c.logPos5 j)
    exact c.pairwise_disjoint_copies (i := ⟨j, k⟩) (j := ⟨j, k'⟩) fun e => ne (by simpa using e)
  · refine (Finset.disjoint_biUnion_left _ _ _).2 fun k _ => (Finset.disjoint_biUnion_right _ _ _).2 fun k' _ => ?_
    exact c.pairwise_disjoint_copies (i := ⟨j, k⟩) (j := ⟨j', k'⟩) fun e => ne (congrArg Sigma.fst e)
/-- 化简验证c.pow -/
theorem evalIff9 {ξ:ℝ} (hξ:0 < ξ) (x:Fin m → PathP MAI) :
    c.pow (fun j => (x j).dilate ξ) = (c.pow x).dilate ξ ∧
      PathP.listSum (List.ofFn fun j => (x j).dilate ξ) = (PathP.listSum (List.ofFn x)).dilate ξ := by
  simp only [pow, PathP.ofFnEqUniv, PathP.evalIffEqMove, PathP.infPlaceE3 _ _ hξ, PathP.evalIff19 _ ξ, and_self]
/-- 化简验证c.pow -/
theorem evalIff4:c.pow (fun _ => PathP.zero) = PathP.zero ∧
    PathP.listSum (List.ofFn fun _:Fin m => PathP.zero) = PathP.zero := by
  simp only [pow, PathP.ofFnEqUniv, PathP.evalIff2, PathP.iccLePow, PathP.evalIffE6 (c.logPos5 _),
    and_self]
end BlockCopies
/-- PosMoveAddD含s及w -/
structure PosMoveAddD where
  s:Finset ℕ
  w:ℕ → ℝ
  pos: ∀ c ∈ s, 0 < w c
  sq: ∑ c ∈ s, w c^2 = 1
namespace PosMoveAddD
variable (W:PosMoveAddD) {I I':Finset MAI} {x x':PathP MAI}
/-- 由PathP.mprA构造mat44 -/
abbrev mat44 (x:PathP MAI):PathP MAI := PathP.mprA W.s fun c => (x.mvPIffEval2 c).dilate (W.w c)
/-- 由W.s.biUnion构造cardLeMul -/
def cardLeMul (I:Finset MAI):Finset MAI := W.s.biUnion fun c => I.image (MAI.supId c)
/-- 按定义证明pairwiseGtIm -/
private theorem pairwiseGtIm (I:Finset MAI) :
    (W.s:Set ℕ).PairwiseDisjoint fun c => I.image (MAI.supId c) := fun c _ c' _ ne => by
  refine Finset.disjoint_left.2 fun n hn hn' => ?_
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hn
  obtain ⟨b, -, e⟩ := Finset.mem_image.1 hn'
  exact ne (MAI.supIff e).1.symm
/-- 核验高斯模型中的mat44 -/
theorem matUnion (h:x.IsFilOn I):(W.mat44 x).IsFilOn (W.cardLeMul I) :=
  PathP.biUnionA _ _ _ (fun c hc => (h.mvPIffEval2 c).evalIff (W.pos c hc)) (W.pairwiseGtIm I)
/-- 由cardLeMul推得disjoint4 -/
theorem disjoint4 (h:Disjoint I I'):Disjoint (W.cardLeMul I) (W.cardLeMul I') := by
  refine Finset.disjoint_left.2 fun n hn hn' => ?_
  simp only [cardLeMul, Finset.mem_biUnion, Finset.mem_image] at hn hn'
  obtain ⟨c, -, a, ha, rfl⟩ := hn
  obtain ⟨c', -, b, hb, e⟩ := hn'
  exact Finset.disjoint_left.1 h ha ((MAI.supIff e).2 ▸ hb)
/-- 推出W.mat44 PathP.zero=PathP.zero -/
theorem matEqZero19:W.mat44 PathP.zero = PathP.zero :=
  (PathP.supInfCongrEq fun c hc => by rw [PathP.evalIff8, PathP.evalIffE6 (W.pos c hc)]).trans
    (PathP.iccLePow W.s)
/-- 把W.mat44化为dilate -/
theorem matE210 {ξ:ℝ} (hξ:0 < ξ) (x:PathP MAI):W.mat44 (x.dilate ξ) = (W.mat44 x).dilate ξ :=
  (PathP.supInfCongrEq fun c _ => by rw [PathP.evalIffE20 c hξ, PathP.evalIff19]).trans (PathP.infPlaceE3 W.s _ hξ)
/-- 将W.mat44化为和 -/
theorem mat224 (h:x.IsFilOn I) (h':x'.IsFilOn I') (hd:Disjoint I I') :
    W.mat44 (x.add x') = (W.mat44 x).add (W.mat44 x') :=
  (PathP.supInfCongrEq fun c hc => by rw [PathP.subsetLeftRightEq c h h' hd, PathP.addEqMul14 (W.pos c hc)]).trans
    (PathP.span57 W.s _ _)
/-- 选取g满足IsRenaming -/
theorem zModE3 {g:Equiv.Perm (SampSpace MAI)} (hg:Renaming g I) :
    ∃ g', IsRenaming g' ∧ ∀ x:PathP MAI, x.IsFilOn I → W.mat44 (x.move g) = (W.mat44 x).move g' := by
  choose r h₁ h₂ hr using fun c => move5 c I
  obtain ⟨g', hg', hsum⟩ := PathP.move26 W.s _ (W.pairwiseGtIm I)
    (fun c => (r c).1*g*(r c).1⁻¹) fun c _ => DisjointVars.renamingI hg (h₁ c) (h₂ c)
  refine ⟨g', ⟨_, hg'⟩, fun x hx => ?_⟩
  rw [mat44, mat44, ← hsum _ fun c hc => (hx.mvPIffEval2 c).evalIff (W.pos c hc)]
  refine PathP.supInfCongrEq fun c _ => ?_
  rw [PathP.evalIffEqMove, hr c _ (hx.move hg.valBdE.1 hg.valBdE.2), hr c x hx, ← PathP.move_mul,
    ← PathP.move_mul, inv_mul_cancel_right]
end PosMoveAddD
end APF
end
end

/- P.M80932 -/
section
noncomputable section
namespace APF.RenamingLeBotIff
open ElimH PathP
variable {N:Type} [CoordAlph N] [DecidableEq N] {I I' D:Finset N} {x x':PathP N} {Y Y' Z:SampPart N}
/-- 按条件分段定义normLeFn -/
private def normLeFn (I:Finset N) (a b:SampSpace N):SampSpace N := fun n => if n ∈ I then b n else a n
/-- 推出coordPart I (normLeFn I a b) b -/
private theorem valBd49 (a b:SampSpace N):coordPart I (normLeFn I a b) b := valBdIff.2 fun _ hn => ite_eq_left hn
/-- 验证高斯模型的outsidePartL -/
private theorem iteEqRight (a b:SampSpace N):outsidePartL I a (normLeFn I a b) := iffElim.2 fun _ hn => (ite_eq_right hn).symm
omit [DecidableEq N] in
/-- 推出outsidePartL I≤coordPart D -/
theorem valBdBd2 (hd:Disjoint I D):outsidePartL I ≤ coordPart D :=
  fun _ _ e => valBdIff.2 fun n hn => iffElim.1 e n (Finset.disjoint_right.1 hd hn)
/-- 逐点证交为底元 -/
theorem valEqBot:coordPart I ⊓ outsidePartL I = ⊥ := by
  refine le_bot_iff.1 fun a b e => funext fun n => ?_
  by_cases hn:n ∈ I
  exacts [valBdIff.1 e.1 n hn, iffElim.1 e.2 n hn]
/-- 双向比较，将并写作Y值 -/
theorem valEqY (h:Y.IsSuppOn I):Y ⊓ outsidePartL I ⊔ coordPart I = Y := by
  refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
  have h₁:(Y ⊓ outsidePartL I) a (normLeFn I a b) := ⟨Y.trans e (Y.symm (h (valBd49 a b))), iteEqRight a b⟩
  exact (Y ⊓ outsidePartL I ⊔ coordPart I).trans (le_sup_left (a := Y ⊓ outsidePartL I) h₁) (le_sup_right (b := coordPart I) (valBd49 a b))
/-- 高斯模型中有Y≤Z -/
theorem yLeZ (hY:Y.IsSuppOn I) (hZImpl:Z.IsSuppOn I) (hd:Disjoint I D) (h:Y ⊓ coordPart D ≤ Z):Y ≤ Z :=
  fun a b e => Z.trans (h ⟨Y.trans e (Y.symm (hY (valBd49 a b))), valBdBd2 hd (iteEqRight a b)⟩) (hZImpl (valBd49 a b))
omit [DecidableEq N] in
/-- 推出(x.restrict I t).IsSuppOn I -/
theorem sr69 (x:PathP N) (I:Finset N) (t:ℝ):(x.restrict I t).IsSuppOn I := le_sup_right
omit [DecidableEq N] in
/-- 由单调性证x.restrict I单调 -/
theorem monotone16 (h:x.IsFilOn I):Monotone (x.restrict I) := fun _ _ st => sup_le_sup_right (h.mono st) _
omit [DecidableEq N] in
/-- 推出x.restrict I t=x t -/
theorem supEqLeftPosEq (h:x.IsFilOn I) {t:ℝ} (ht:0 < t):x.restrict I t = x t := sup_eq_left.2 (h.pos t ht)
/-- 分类，将限制写作x.restrict值 -/
theorem liftEqSub (ϱ t:ℝ):(x.lift ϱ I).restrict I t = x.restrict I (t-ϱ) := by
  rw [PathP.restrict, PathP.lift]
  split_ifs
  exacts [valEqY (sr69 x I _), sup_eq_left.2 (sr69 x I _)]
omit [DecidableEq N] in
/-- 核对限制与分段式相等 -/
theorem valBd11 (h:Y.IsSuppOn I) (t:ℝ):(F Y).restrict I t = if t ≤ 0 then coordPart I else if t ≤ 1 then Y else ⊤ := by
  rw [PathP.restrict, F]
  split_ifs
  exacts [bot_sup_eq _, sup_eq_left.2 h, top_sup_eq _]
omit [DecidableEq N] in
/-- 核对限制与分段式相等 -/
theorem evalIffEqBd (t:ℝ):(zero:PathP N).restrict I t = if t ≤ 0 then coordPart I else ⊤ := by
  rw [zero, valBd11 le_top, ite_self]
omit [DecidableEq N] in
/-- 核对限制与分段式相等 -/
theorem valBd24 (t:ℝ):(F (coordPart I)).restrict I t = if t ≤ 1 then coordPart I else ⊤ := by
  rw [valBd11 le_rfl]
  split_ifs with h₀ h₁
  exacts [rfl, absurd (h₀.trans zero_le_one) h₁, rfl, rfl]
/-- 核对限制与分段式相等 -/
theorem smEqBd (t:ℝ):(negStep ⊤ I).restrict I t = if t ≤ -1 then coordPart I else ⊤ := by
  rw [PathP.restrict, negStep]
  split_ifs
  exacts [bot_sup_eq _, valEqY le_top, top_sup_eq _]
/-- 把限制化为move -/
theorem move23 {g:Equiv.Perm (SampSpace N)} (hg:Renaming g I) (t:ℝ) :
    (x.move g).restrict I t = (x.restrict I t).move g := by
  rw [PathP.restrict, PathP.restrict, SampPart.move12, hg.valBdE.1]

/-- 双向比较，把限制化为交 -/
theorem union6 (h:x.IsFilOn I) (h':x'.IsFilOn I') (hd:Disjoint I I') (t:ℝ) :
    (x.add x').restrict (I ∪ I') t = x.restrict I t ⊓ x'.restrict I' t := by
  have le:coordPart (I ∪ I') ≤ x.restrict I t ⊓ x'.restrict I' t :=
    le_inf ((valBdBd Finset.subset_union_left).trans (sr69 x I t))
      ((valBdBd Finset.subset_union_right).trans (sr69 x' I' t))
  rw [PathP.restrict, PathP.add]
  split_ifs with ht
  · rw [h.neg t ht, h'.neg t ht]
    refine le_antisymm (sup_le (sup_le (le_inf inf_le_left ?_) (le_inf ?_ inf_le_left)) le) fun a b e => ?_
    · exact inf_le_right.trans ((valBdBd2 hd).trans (sr69 x' I' t))
    · exact inf_le_right.trans ((valBdBd2 hd.symm).trans (sr69 x I t))
    ·
      have h₁:(x.restrict I t ⊓ outsidePartL I) a (normLeFn I a b) :=
        ⟨(x.restrict I t).trans e.1 ((x.restrict I t).symm (sr69 x I t (valBd49 a b))), iteEqRight a b⟩
      have h₂:(x'.restrict I' t ⊓ outsidePartL I') (normLeFn I a b) (normLeFn I' (normLeFn I a b) b) :=
        ⟨(x'.restrict I' t).trans ((x'.restrict I' t).symm (sr69 x' I' t (valBdBd2 hd (iteEqRight a b))))
          ((x'.restrict I' t).trans e.2 ((x'.restrict I' t).symm (sr69 x' I' t (valBd49 _ b)))), iteEqRight _ b⟩
      have h₃:coordPart (I ∪ I') (normLeFn I' (normLeFn I a b) b) b := valBdIff.2 fun n hn => by
        rcases Finset.mem_union.1 hn with hn | hn <;> simp [normLeFn, hn]
      exact Setoid.trans' _ (le_sup_left (b := coordPart (I ∪ I')) (Setoid.trans' _
        (le_sup_left (b := x'.restrict I' t ⊓ outsidePartL I') h₁) (le_sup_right (a := x.restrict I t ⊓ outsidePartL I) h₂)))
        (le_sup_right (b := coordPart (I ∪ I')) h₃)
  · rw [← supEqLeftPosEq h (not_le.1 ht), ← supEqLeftPosEq h' (not_le.1 ht), sup_eq_left.2 le]
/-- 将x.restrict化为交 -/
theorem unionEqEvalIff (h:x.IsFilOn I) (hd:Disjoint I D) (t:ℝ) :
    x.restrict (I ∪ D) t = x.restrict I t ⊓ (zero:PathP N).restrict D t := by
  rw [← union6 h PathP.evalIff6 hd, aevalIffEqX]
omit [DecidableEq N] in
/-- 分类证分段式的上下界 -/
theorem yLeBd (hY:Y.IsSuppOn I) (p:Prop) [Decidable p] :
    Y ≤ (if p then coordPart I else ⊤) ∨ (if p then coordPart I else ⊤) ≤ Y := by
  split_ifs
  exacts [.inr hY, .inl le_top]
end APF.RenamingLeBotIff
end
end

/- P.M27058 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
/-- 取MSS为SampSpace MAI -/
abbrev MSS := SampSpace MAI
/-- 取MixRen为renamingGroup MAI -/
abbrev MixRen := renamingGroup MAI
/-- 验证总测度为一 -/
instance (n:ℕ) [NeZero n] : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) where
  measure_univ := by
    classical
    rw [Measure.uniformOfFinset_apply]
    simp [ENNReal.div_self, NeZero.ne n]
/-- 按各坐标字母数定义样本 -/
def prodMes:Measure MSS :=
  Measure.infinitePi fun m => MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin (CoordAlph.size m)))
/-- 验证prodMes总测度为一 -/
instance:IsProbabilityMeasure prodMes := by unfold prodMes; infer_instance
/-- 由prodMes.real构造eventProb -/
def eventProb (A:MSS → Prop):ℝ := prodMes.real {ω | A ω}
open Classical in
/-- 按各坐标字母数定义样本 -/
def sz3 (I:Finset MAI) (A:MSS → Prop):ℝ :=
  ContDifferentiable.degMinpoly fun x:(n:I) → Fin (CoordAlph.size (n:MAI)) => A (extendZero I x)
section Defs
variable {Γ Δ Θ:Type}
/-- 要求Loc要求存在见证 -/
def Loc (Z:MSS → Γ):Prop := ∃ I:Finset MAI, DependsOn Z (I:Set MAI)
/-- 通过Z构造pairV -/
abbrev pairV (Z:MSS → Γ) (Z':MSS → Δ):MSS → Γ × Δ := fun ω => (Z ω, Z' ω)
/-- 取moveVar为Z∘g.1.symm -/
abbrev moveVar (g:MixRen) (Z:MSS → Γ):MSS → Γ := Z ∘ g.1.symm
/-- 取smSz为ω n -/
def smSz (I:Finset MAI):MSS → ((n:I) → Fin (CoordAlph.size (n:MAI))) := fun ω n => ω n
/-- 验证商满足Loc -/
def LocU [Fintype Γ] (E:MSS → Γ):Prop := Loc E ∧ ∀ c, eventProb (fun ω => E ω = c) = 1/Fintype.card Γ
/-- 验证积满足Loc -/
def Indep (Z:MSS → Γ) (Z':MSS → Δ):Prop :=
  Loc Z ∧ Loc Z' ∧ ∀ c z, eventProb (fun ω => Z ω = c ∧ Z' ω = z) = eventProb (fun ω => Z ω = c)*eventProb (fun ω => Z' ω = z)
/-- 定义MutuallyIndep -/
def MutuallyIndep {σ:Type} [Fintype σ] {Γ:σ → Type} (Z: ∀ α, MSS → Γ α):Prop :=
  (∀ α, Loc (Z α)) ∧ ∀ c: ∀ α, Γ α, eventProb (fun ω => ∀ α, Z α ω = c α) = ∏ α, eventProb (fun ω => Z α ω = c α)
/-- 验证积满足Loc -/
def CondallyIndep (Z:MSS → Γ) (Z':MSS → Δ) (E:MSS → Θ):Prop :=
  Loc Z ∧ Loc Z' ∧ Loc E ∧ ∀ c z e, eventProb (fun ω => Z ω = c ∧ Z' ω = z ∧ E ω = e)*eventProb (fun ω => E ω = e) =
    eventProb (fun ω => Z ω = c ∧ E ω = e)*eventProb (fun ω => Z' ω = z ∧ E ω = e)
/-- 要求核对eventProb的等式 -/
def SameLaw (Z Z':MSS → Γ):Prop := ∀ c, eventProb (fun ω => Z ω = c) = eventProb (fun ω => Z' ω = c)
/-- 要求Z' ω=Z' ω' -/
def DetBy (Z':MSS → Δ) (Z:MSS → Γ):Prop := ∀ ω ω', Z ω = Z ω' → Z' ω = Z' ω'
/-- 用求和定义H -/
def H (Z:MSS → Γ):ℝ := ∑ᶠ c, Real.negMulLog (eventProb fun ω => Z ω = c)
/-- 把积化为基数 -/
def Sm3 [Fintype Γ] [Fintype Δ] (f:Γ → Δ):Prop :=
  ∀ c, Nat.card {a // f a = c}*Fintype.card Δ = Fintype.card Γ
end Defs
/-- 由n.1构造equivPerm4 -/
def equivPerm4 (τ:ℕ → Equiv.Perm ℕ) (n:MAI):MAI := (n.1, τ n.1 n.2)
/-- 由n和n构造equivPerm7 -/
def equivPerm7 (τ:ℕ → Equiv.Perm ℕ):Equiv.Perm MSS where
  toFun ω n := ω (n.1, (τ n.1).symm n.2)
  invFun ω n := ω (n.1, τ n.1 n.2)
  left_inv ω := funext fun n =>
    congrArg (fun m:ℕ => (show Fin (n.1+2) from ω (n.1, m))) ((τ n.1).symm_apply_apply n.2)
  right_inv ω := funext fun n =>
    congrArg (fun m:ℕ => (show Fin (n.1+2) from ω (n.1, m))) ((τ n.1).apply_symm_apply n.2)
/-- 要求存在置换满足各项条件 -/
def EquivPermH (g:MixRen) (I I':Finset MAI):Prop :=
  ∃ τ:ℕ → Equiv.Perm ℕ, g.1 = equivPerm7 τ ∧ (∀ n, equivPerm4 τ (equivPerm4 τ n) = n) ∧ I.image (equivPerm4 τ) = I' ∧
    ∀ n, n ∉ I → n ∉ I' → equivPerm4 τ n = n
/-- InrD含g及I -/
structure InrD where
  g:MixRen
  I:Finset MAI
namespace InrD
/-- 由SampPart.move构造exHt -/
abbrev exHt (B:InrD):SampPart MAI := SampPart.move B.g.1 (coordPart B.I)
/-- 由SampPart.move构造evalEqFderiv -/
abbrev evalEqFderiv (B:InrD):SampPart MAI := SampPart.move B.g.1 (outsidePartL B.I)
/-- 要求Setoid.ker Z=B.exHt -/
def Is {Γ:Type} (B:InrD) (Z:MSS → Γ):Prop := Setoid.ker Z = B.exHt
/-- 要求B.exHt≤Setoid.ker Z -/
def SetoidKer {Γ:Type} (B:InrD) (Z:MSS → Γ):Prop := B.exHt ≤ Setoid.ker Z
/-- 验证高斯模型的Loc -/
def LocSetoid {Γ:Type} (B:InrD) (Z:MSS → Γ):Prop := Loc Z ∧ B.evalEqFderiv ≤ Setoid.ker Z
/-- 以g*B.g为首项构造move -/
def move (g:MixRen) (B:InrD):InrD := ⟨g*B.g, B.I⟩
/-- 以1为首项构造cardLeMul -/
def cardLeMul (I:Finset MAI):InrD := ⟨1, I⟩
/-- 要求ArH要求存在见证 -/
def ArH (B B₁ B₂:InrD):Prop :=
  ∃ (g:MixRen) (I₁ I₂:Finset MAI), Disjoint I₁ I₂ ∧ B₁.exHt = (InrD.mk g I₁).exHt ∧ B₁.evalEqFderiv = (InrD.mk g I₁).evalEqFderiv ∧
    B₂.exHt = (InrD.mk g I₂).exHt ∧ B₂.evalEqFderiv = (InrD.mk g I₂).evalEqFderiv ∧
    B.exHt = (InrD.mk g (I₁ ∪ I₂)).exHt ∧ B.evalEqFderiv = (InrD.mk g (I₁ ∪ I₂)).evalEqFderiv
end InrD
/-- 用差定义coordIdx -/
def coordIdx (q l:ℕ):MAI := (q-2, l)
/-- 给出coordVar的取值规则 -/
def coordVar (q l:ℕ):MSS → ZMod q := fun ω => ((ω (coordIdx q l):ℕ):ZMod q)
end APF.ResGeo
end
end

/- P.M17797 -/
section
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace APF.ResGeo
variable {Γ Δ Θ:Type}
namespace ExpDep
/-- 取各坐标有限集的乘积 -/
abbrev SzCarrier2 (I:Finset MAI):Type := (n:I) → Fin (CoordAlph.size (n:MAI))
/-- 逐点得smSz I (extendZero I x)=x -/
theorem smSzEqX (I:Finset MAI) (x:SzCarrier2 I):smSz I (extendZero I x) = x :=
  funext fun n => dite_eq_left n.2
/-- 核对extendZero对Z的影响 -/
theorem smSzE {Z:MSS → Γ} {I:Finset MAI} (h:DependsOn Z (I:Set MAI)) (ω:MSS) :
    Z (extendZero I (smSz I ω)) = Z ω :=
  h fun _ hn => dite_eq_left hn
/-- 逐点验证DependsOn -/
theorem dependsSz (I:Finset MAI):DependsOn (smSz I) (I:Set MAI) :=
  fun _ _ h => funext fun n => h n n.2
/-- 高斯模型中有Loc (smSz I) -/
theorem locSmSz (I:Finset MAI):Loc (smSz I) := ⟨I, dependsSz I⟩
/-- 高斯模型中有DependsOn Z' S -/
theorem dependsOn3 {Z:MSS → Γ} {Z':MSS → Δ} {S:Set MAI} (h:DependsOn Z S) (h':DetBy Z' Z) :
    DependsOn Z' S := fun _ _ e => h' _ _ (h e)
/-- 用外延性传递DependsOn条件 -/
theorem dependsOnA {Z:MSS → Γ} {Z':MSS → Δ} {I I':Finset MAI} (h:DependsOn Z (I:Set MAI))
    (h':DependsOn Z' (I':Set MAI)):DependsOn (pairV Z Z') ((I ∪ I':Finset MAI):Set MAI) :=
  fun _ _ e => Prod.ext (h fun n hn => e n (by simp [show n ∈ I from hn]))
    (h' fun n hn => e n (by simp [show n ∈ I' from hn]))
/-- 由同余性验证DetBy -/
theorem dependsGt (Z:MSS → Γ) (f:Γ → Δ):DetBy (fun ω => f (Z ω)) Z := fun _ _ e => congrArg f e
/-- 选取P实现A等式 -/
theorem exPropext {Z:MSS → Γ} {A:MSS → Prop} (h:DetBy A Z): ∃ P:Γ → Prop, A = fun ω => P (Z ω) :=
  ⟨fun c => ∃ ω, Z ω = c ∧ A ω, funext fun ω => propext
    ⟨fun a => ⟨ω, rfl, a⟩, fun ⟨ω', e, a⟩ => h ω' ω e ▸ a⟩⟩
end ExpDep
/-- 用IsSuppOn刻画DependsOn -/
theorem dependsIffInr {Z:MSS → Γ} {I:Finset MAI} :
    DependsOn Z (I:Set MAI) ↔ SampPart.IsSuppOn (Setoid.ker Z) I :=
  ⟨fun h _ _ e => h (ElimH.valBdIff.1 e), fun h _ _ e => h (ElimH.valBdIff.2 e)⟩
/-- 高斯模型中有Loc Z' -/
theorem Loc.rootConjecture {Z:MSS → Γ} {Z':MSS → Δ} (h:Loc Z) (h':DetBy Z' Z):Loc Z' :=
  h.imp fun _ hI => ExpDep.dependsOn3 hI h'
/-- 高斯模型中有Loc (f∘Z) -/
theorem Loc.comp {Z:MSS → Γ} (h:Loc Z) (f:Γ → Δ):Loc (f ∘ Z) := h.rootConjecture (ExpDep.dependsGt Z f)
/-- 推出Loc (pairV Z Z') -/
theorem Loc.evalEqZero {Z:MSS → Γ} {Z':MSS → Δ} (h:Loc Z) (h':Loc Z'):Loc (pairV Z Z') :=
  let ⟨_, hI⟩ := h
  let ⟨_, hI'⟩ := h'
  ⟨_, ExpDep.dependsOnA hI hI'⟩
/-- 逐点传递Loc条件 -/
theorem Loc.prodSubms {σ:Type} [Finite σ] {Γ:σ → Type} {Z: ∀ α, MSS → Γ α} (h: ∀ α, Loc (Z α)) :
    Loc fun ω α => Z α ω := by
  have := Fintype.ofFinite σ
  choose I hI using h
  refine ⟨Finset.univ.biUnion I, fun ω ω' e => funext fun α => hI α fun n hn => e n ?_⟩
  exact Finset.mem_biUnion.2 ⟨α, Finset.mem_univ α, hn⟩
/-- 按定义得(Set.range Z).Finite -/
theorem Loc.finFldRange {Z:MSS → Γ} (h:Loc Z):(Set.range Z).Finite := by
  obtain ⟨I, hI⟩ := h
  refine (Set.finite_range fun x => Z (extendZero I x)).subset ?_
  rintro _ ⟨ω, rfl⟩
  exact ⟨smSz I ω, ExpDep.smSzE hI ω⟩
/-- 按定义，把核化为SampPart.move -/
theorem setoidEqInr (g:MixRen) (Z:MSS → Γ):Setoid.ker (moveVar g Z) = SampPart.move g.1 (Setoid.ker Z) := rfl
/-- 推出Setoid.ker (smSz I)=coordPart I -/
theorem setoidE (I:Finset MAI):Setoid.ker (smSz I) = coordPart I := rfl
/-- 用g刻画moveVar g Z=Z -/
theorem setoidIff2 {g:MixRen} {Z:MSS → Γ}:moveVar g Z = Z ↔ g ∈ adjLeSm (Setoid.ker Z) := by
  refine ⟨fun h ω => ?_, fun h => funext fun ω => ?_⟩
  · simpa using (congrFun h (g.1 ω)).symm
  · simpa using (h (g.1.symm ω)).symm
namespace ExpDep
/-- 按定义核对moveVar的等式 -/
theorem loc4 (g h:MixRen) (Z:MSS → Γ):moveVar (g*h) Z = moveVar g (moveVar h Z) := rfl
/-- 推出moveVar g (moveVar g⁻¹ Z)=Z -/
theorem zE4 (g:MixRen) (Z:MSS → Γ):moveVar g (moveVar g⁻¹ Z) = Z :=
  funext fun ω => congrArg Z (g.1.apply_symm_apply ω)
/-- 验证moveVar满足DependsOn -/
theorem dependsOn5 {g:MixRen} {I:Finset MAI} (hg:Renaming g.1 I) {Z:MSS → Γ}
    (h:DependsOn Z (I:Set MAI)):DependsOn (moveVar g Z) (I:Set MAI) :=
  fun _ _ e => h (ElimH.valBdIff.1 (hg.fderivE.2 _ _ (ElimH.valBdIff.2 e)))
/-- 选取有限集满足DependsOn -/
theorem polyNeNum {Z:MSS → Γ} (h:Loc Z) (g:MixRen) :
    ∃ I:Finset MAI, DependsOn Z (I:Set MAI) ∧ Renaming g.1 I := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨J, hJA⟩ := g.2
  exact ⟨I ∪ J, hI.mono (by simp), hJA.mono Finset.subset_union_right⟩
/-- 选取有限集满足DependsOn -/
theorem exDependsOn {Z:MSS → Γ} {Z':MSS → Δ} (h:Loc Z) (h':Loc Z') :
    ∃ I:Finset MAI, DependsOn Z (I:Set MAI) ∧ DependsOn Z' (I:Set MAI) :=
  let ⟨I, hI⟩ := h.evalEqZero h'
  ⟨I, fun _ _ e => congrArg Prod.fst (hI e), fun _ _ e => congrArg Prod.snd (hI e)⟩
/-- 高斯模型中smSz I可测 -/
theorem msSmSz (I:Finset MAI):Measurable (smSz I) :=
  Measurable.of_eval fun n => measurable_pi_apply n.1
/-- 把real化为商 -/
theorem smEqCard (I:Finset MAI) (x:SzCarrier2 I) :
    (prodMes.map (smSz I)).real {x} = 1/Fintype.card (SzCarrier2 I) := by
  have h:prodMes.map (smSz I) = _ := Measure.infinitePi_map_restrict _
  rw [h, measureReal_def, Measure.pi_singleton]
  simp [ENNReal.toReal_prod]
/-- 比较degMinpoly第1个输入 -/
theorem unfoldCongrGt {X Y:Type} [Fintype X] [Fintype Y] (e:X ≃ Y) (p:Y → Prop) :
    ContDifferentiable.degMinpoly (fun x => p (e x)) = ContDifferentiable.degMinpoly p := by
  classical
  unfold ContDifferentiable.degMinpoly
  rw [Fintype.card_congr e]
  congr 2
  exact Finset.card_equiv e fun x => by simp
end ExpDep
/-- 推出Loc (moveVar g Z) -/
theorem Loc.locA {Z:MSS → Γ} (h:Loc Z) (g:MixRen):Loc (moveVar g Z) :=
  let ⟨I, hI, hg⟩ := ExpDep.polyNeNum h g
  ⟨I, ExpDep.dependsOn5 hg hI⟩
/-- 用外延性得eventProb A=sz3 I A -/
theorem smUnivEq {A:MSS → Prop} {I:Finset MAI} (h:DependsOn A (I:Set MAI)):eventProb A = sz3 I A := by
  classical
  have e:{ω | A ω} = smSz I ⁻¹' (Finset.univ.filter fun x => A (extendZero I x):Finset (ExpDep.SzCarrier2 I)) := by
    ext ω
    simp [ExpDep.smSzE h]
  rw [eventProb, e, ← map_measureReal_apply (ExpDep.msSmSz I) MeasurableSet.of_discrete, ← sum_measureReal_singleton]
  simp only [ExpDep.smEqCard, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  unfold sz3 ContDifferentiable.degMinpoly
  congr
/-- 核对moveVar对eventProb的影响 -/
theorem locE2 (g:MixRen) {A:MSS → Prop} (h:Loc A):eventProb (moveVar g A) = eventProb A := by
  obtain ⟨I, hI, hg⟩ := ExpDep.polyNeNum h g
  let f:ExpDep.SzCarrier2 I → ExpDep.SzCarrier2 I := fun x => smSz I (g.1.symm (extendZero I x))
  have inj:Function.Injective f := fun x y e => by
    have := hg.2 _ _ e
    rw [g.1.apply_symm_apply, g.1.apply_symm_apply] at this
    exact (ExpDep.smSzEqX I x).symm.trans (Eq.trans this (ExpDep.smSzEqX I y))
  rw [smUnivEq hI, smUnivEq (ExpDep.dependsOn5 hg hI), sz3, sz3,
    ← ExpDep.unfoldCongrGt (Equiv.ofBijective f inj.bijective_of_finite) fun x => A (extendZero I x)]
  exact congrArg ContDifferentiable.degMinpoly (funext fun x => (ExpDep.smSzE hI _).symm)
namespace ExpDep
/-- 高斯模型中有0≤eventProb A -/
theorem valNonneg6 (A:MSS → Prop):0 ≤ eventProb A := measureReal_nonneg
/-- 高斯模型中有eventProb A≤1 -/
theorem oneBd8 (A:MSS → Prop):eventProb A ≤ 1 := measureReal_le_one
/-- 逐点得eventProb A=eventProb B -/
theorem propextSmEq {A B:MSS → Prop} (h: ∀ ω, A ω ↔ B ω):eventProb A = eventProb B :=
  congrArg eventProb (funext fun ω => propext (h ω))
/-- 改写得eventProb A=1 -/
theorem one10 {A:MSS → Prop} (h: ∀ ω, A ω):eventProb A = 1 := by
  rw [eventProb, Set.eq_univ_of_forall (s := {ω | A ω}) h, probReal_univ]
/-- 改写得eventProb A=0 -/
theorem valEqZero26 {A:MSS → Prop} (h: ∀ ω, ¬ A ω):eventProb A = 0 := by
  rw [eventProb, Set.eq_empty_of_forall_notMem (s := {ω | A ω}) h, measureReal_empty]
/-- 验证条件集满足MeasurableSet -/
theorem msSet2 {A:MSS → Prop} (h:Loc A):MeasurableSet {ω | A ω} := by
  obtain ⟨I, hI⟩ := h
  have e:{ω | A ω} = smSz I ⁻¹' {x | A (extendZero I x)} := by
    ext ω
    simp [smSzE hI]
  exact e ▸ msSmSz I MeasurableSet.of_discrete
/-- 化简得0<eventProb A -/
theorem valPos22 {A:MSS → Prop} (h:Loc A) {ω:MSS} (hω:A ω):0 < eventProb A := by
  classical
  obtain ⟨I, hI⟩ := h
  rw [smUnivEq hI, sz3, ContDifferentiable.degMinpoly]
  refine div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨smSz I ω, ?_⟩)) (Nat.cast_pos.2 Fintype.card_pos)
  simpa [smSzE hI] using hω
/-- 将有限和化为eventProb A -/
theorem sum27 {Z:MSS → Γ} {A:MSS → Prop} (hZImpl:Loc Z) (hA:Loc A) {s:Finset Γ}
    (hs: ∀ ω, A ω → Z ω ∈ s): ∑ c ∈ s, eventProb (fun ω => Z ω = c ∧ A ω) = eventProb A := by
  have e:{ω | A ω} = ⋃ c ∈ s, {ω | Z ω = c ∧ A ω} := by
    ext ω
    simpa using hs ω
  rw [eventProb, e, measureReal_biUnion_finset]
  · rfl
  · exact fun c _ c' _ ne => Set.disjoint_left.2 fun ω h h' => ne (h.1.symm.trans h'.1)
  · exact fun c _ => msSet2 ((hZImpl.evalEqZero hA).comp fun x => x.1 = c ∧ x.2)
open Classical in
/-- 将eventProb展开为有限和 -/
theorem filterE3 {Z:MSS → Γ} (hZImpl:Loc Z) (P:Γ → Prop) {s:Finset Γ} (hs: ∀ ω, Z ω ∈ s) :
    eventProb (fun ω => P (Z ω)) = ∑ c ∈ s.filter P, eventProb fun ω => Z ω = c := by
  rw [← sum27 (A := fun ω => P (Z ω)) hZImpl (hZImpl.comp P) (s := s.filter P) fun ω h => Finset.mem_filter.2 ⟨hs ω, h⟩]
  refine Finset.sum_congr rfl fun c hc => propextSmEq fun ω => ⟨And.left, fun e => ⟨e, ?_⟩⟩
  exact (e ▸ (Finset.mem_filter.1 hc).2:P (Z ω))
/-- 选取有限集使Z ω∈s -/
theorem separableEqEval {Z:MSS → Γ} (h:Loc Z): ∃ s:Finset Γ, ∀ ω, Z ω ∈ s :=
  ⟨h.finFldRange.toFinset, fun ω => by simp⟩
/-- 化简证有限和为一 -/
theorem iccEqW {Z:MSS → Γ} (hZImpl:Loc Z) {s:Finset Γ} (hs: ∀ ω, Z ω ∈ s) :
    ∑ c ∈ s, eventProb (fun ω => Z ω = c) = 1 := by
  have h := sum27 (A := fun _ => True) hZImpl (hZImpl.comp fun _ => True) (s := s) fun ω _ => hs ω
  rw [one10 fun _ => trivial] at h
  simpa using h
/-- 化简求eventProb的值 -/
theorem filterUnivGt [Fintype Γ] {E:MSS → Γ} (h:LocU E) (P:Γ → Prop):eventProb (fun ω => P (E ω)) = ContDifferentiable.degMinpoly P := by
  rw [filterE3 h.1 P (s := Finset.univ) fun _ => Finset.mem_univ _, ContDifferentiable.degMinpoly]
  simp [h.2, div_eq_mul_inv]
/-- 用外延性，将eventProb化为积 -/
theorem mul115 {A A':MSS → Prop} {I I':Finset MAI} (h:DependsOn A (I:Set MAI))
    (h':DependsOn A' (I':Set MAI)) (hd:Disjoint I I'):eventProb (fun ω => A ω ∧ A' ω) = eventProb A*eventProb A' := by
  have coords:ProbabilityTheory.iIndepFun (fun n (ω:MSS) => ω n) prodMes :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have ind := (coords.indepFun_finset I I' hd measurable_pi_apply).measure_inter_preimage_eq_mul
    {x | A (extendZero I x)} {x | A' (extendZero I' x)} MeasurableSet.of_discrete MeasurableSet.of_discrete
  have e:(fun (ω:MSS) (n:I) => ω n) ⁻¹' {x | A (extendZero I x)} = {ω | A ω} :=
    Set.ext fun ω => (smSzE h ω).to_iff
  have e':(fun (ω:MSS) (n:I') => ω n) ⁻¹' {x | A' (extendZero I' x)} = {ω | A' ω} :=
    Set.ext fun ω => (smSzE h' ω).to_iff
  rw [e, e'] at ind
  exact (congrArg ENNReal.toReal ind).trans ENNReal.toReal_mul
end ExpDep
end APF.ResGeo
end
end

/- P.M74183 -/
section
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace APF.ResGeo
variable {Γ Δ Θ:Type}
/-- 改写得LocU (smSz I) -/
theorem smSz4 (I:Finset MAI):LocU (smSz I) := by
  refine ⟨ExpDep.locSmSz I, fun c => ?_⟩
  rw [← ExpDep.smEqCard I c, map_measureReal_apply (ExpDep.msSmSz I) MeasurableSet.of_discrete]
  rfl
/-- 推出LocU (moveVar g E) -/
theorem LocU.locA [Fintype Γ] {E:MSS → Γ} (h:LocU E) (g:MixRen):LocU (moveVar g E) :=
  ⟨h.1.locA g, fun c => (locE2 g (h.1.comp (· = c))).trans (h.2 c)⟩
/-- 改写得LocU (f∘E) -/
theorem LocU.comp [Fintype Γ] [Fintype Δ] {E:MSS → Γ} (h:LocU E) {f:Γ → Δ} (hf:Sm3 f) :
    LocU (f ∘ E) := by
  classical
  refine ⟨h.1.comp f, fun c => (ExpDep.filterUnivGt h (f · = c)).trans ?_⟩
  have hΓ:(Fintype.card Γ:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨E 0⟩).ne'
  have hΔ:(Fintype.card Δ:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨c⟩).ne'
  rw [ContDifferentiable.degMinpoly, div_eq_div_iff hΓ hΔ, one_mul, ← hf c, Nat.cast_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]
/-- 用外延性得Sm3 e -/
theorem uniqueSymmApply [Fintype Γ] [Fintype Δ] (e:Γ ≃ Δ):Sm3 e := fun c => by
  have:Unique {a // e a = c} :=
    ⟨⟨⟨e.symm c, e.apply_symm_apply c⟩⟩, fun a => Subtype.ext (e.eq_symm_apply.2 a.2)⟩
  rw [Nat.card_unique, one_mul, Fintype.card_congr e]
/-- 逐项得Sm3 f -/
theorem cardEqSubtype [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] (f:Γ →+ Δ)
    (hf:Function.Surjective f):Sm3 f := fun c => by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.card_univ (α := Γ),
    Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ) fun _ _ => Finset.mem_univ _,
    Finset.sum_congr rfl fun c' _ => AddMonoidHom.card_fiber_eq_of_mem_range f (hf c') (hf c),
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
namespace ExpDep
/-- 高斯模型中传递LocU条件 -/
theorem smIndep [Fintype Γ] [Fintype Δ] {E:MSS → Γ} (h:LocU E) (e:Γ ≃ Δ):LocU fun ω => e (E ω) :=
  h.comp (uniqueSymmApply e)
/-- 逐项，将eventProb化为积 -/
theorem mul56 {Z:MSS → Γ} {Z':MSS → Δ} (h:Indep Z Z') (P:Γ → Prop) (Q:Δ → Prop) :
    eventProb (fun ω => P (Z ω) ∧ Q (Z' ω)) = eventProb (fun ω => P (Z ω))*eventProb fun ω => Q (Z' ω) := by
  classical
  obtain ⟨s, hs⟩ := separableEqEval h.1
  obtain ⟨t, ht⟩ := separableEqEval h.2.1
  rw [filterE3 (h.1.evalEqZero h.2.1) (fun x => P x.1 ∧ Q x.2) (s := s ×ˢ t) fun ω => Finset.mem_product.2 ⟨hs ω, ht ω⟩,
    filterE3 h.1 P hs, filterE3 h.2.1 Q ht, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.filter_product]
  refine Finset.sum_congr (by congr) fun x _ => ?_
  rw [← h.2.2]
  exact propextSmEq fun ω => Prod.ext_iff
/-- 高斯模型中有DetBy Z Z -/
theorem smInjSm (Z:MSS → Γ):DetBy Z Z := fun _ _ e => e
/-- 由同余性得DetBy Z (pairV Z Z') -/
theorem smInj (Z:MSS → Γ) (Z':MSS → Δ):DetBy Z (pairV Z Z') := fun _ _ e => congrArg Prod.fst e
/-- 由同余性得DetBy Z' (pairV Z Z') -/
theorem smInj2 (Z:MSS → Γ) (Z':MSS → Δ):DetBy Z' (pairV Z Z') := fun _ _ e => congrArg Prod.snd e
/-- 逐项得LocU E -/
theorem smSmHA [Fintype Γ] [Fintype Δ] {E:MSS → Γ} {E':MSS → Δ} (h:LocU (pairV E E')):LocU E := by
  refine ⟨h.1.rootConjecture (smInj E E'), fun c => ?_⟩
  have hΔ:(Fintype.card Δ:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨E' 0⟩).ne'
  rw [← sum27 (h.1.rootConjecture (smInj2 E E')) (A := fun ω => E ω = c) (h.1.comp (·.1 = c)) (s := Finset.univ)
    fun _ _ => Finset.mem_univ _,
    Finset.sum_congr rfl fun z _ => (propextSmEq fun ω => and_comm.trans Prod.ext_iff.symm).trans (h.2 (c, z)),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul, mul_one_div,
    div_mul_cancel_right₀ hΔ, one_div]
/-- 高斯模型中有LocU E' -/
theorem submHASubm [Fintype Γ] [Fintype Δ] {E:MSS → Γ} {E':MSS → Δ} (h:LocU (pairV E E')):LocU E' :=
  smSmHA (smIndep h (Equiv.prodComm Γ Δ))
end ExpDep
/-- 用LocU刻画LocU (pairV E E') -/
theorem indepIff [Fintype Γ] [Fintype Δ] {E:MSS → Γ} {E':MSS → Δ} :
    LocU (pairV E E') ↔ LocU E ∧ LocU E' ∧ Indep E E' := by
  have card:(1:ℝ)/Fintype.card (Γ × Δ) = 1/Fintype.card Γ*(1/Fintype.card Δ) := by
    rw [Fintype.card_prod, Nat.cast_mul, one_div_mul_one_div]
  constructor
  · intro h
    have h₁ := ExpDep.smSmHA h
    have h₂ := ExpDep.submHASubm h
    refine ⟨h₁, h₂, h₁.1, h₂.1, fun c z => ?_⟩
    rw [h₁.2, h₂.2, ← card, ← h.2 (c, z)]
    exact ExpDep.propextSmEq fun ω => (Prod.mk_inj).symm
  · rintro ⟨h₁, h₂, h⟩
    refine ⟨h₁.1.evalEqZero h₂.1, fun c => ?_⟩
    rw [card, ← h₁.2 c.1, ← h₂.2 c.2, ← h.2.2]
    exact ExpDep.propextSmEq fun ω => Prod.ext_iff
/-- 逐项证LocU的等价判据 -/
theorem iffIndep {σ:Type} [Fintype σ] [DecidableEq σ] {Γ:σ → Type} [∀ α, Fintype (Γ α)]
    {E: ∀ α, MSS → Γ α}:LocU (fun ω α => E α ω) ↔ (∀ α, LocU (E α)) ∧ MutuallyIndep E := by
  have card:(1:ℝ)/Fintype.card (∀ α, Γ α) = ∏ α, (1:ℝ)/Fintype.card (Γ α) := by simp
  constructor
  · intro h
    have h₁: ∀ α, LocU (E α) := fun α => ExpDep.smSmHA (ExpDep.smIndep h (Equiv.piSplitAt α Γ))
    refine ⟨h₁, fun α => (h₁ α).1, fun c => ?_⟩
    rw [Finset.prod_congr rfl fun α _ => (h₁ α).2 (c α), ← card, ← h.2 c]
    exact ExpDep.propextSmEq fun ω => funext_iff.symm
  · rintro ⟨h₁, h⟩
    refine ⟨Loc.prodSubms h.1, fun c => ?_⟩
    rw [card, ← Finset.prod_congr rfl fun α _ => (h₁ α).2 (c α), ← h.2]
    exact ExpDep.propextSmEq fun ω => funext_iff
/-- 改写得Indep Z' Z -/
theorem Indep.symm {Z:MSS → Γ} {Z':MSS → Δ} (h:Indep Z Z'):Indep Z' Z :=
  ⟨h.2.1, h.1, fun z c => by rw [mul_comm, ← h.2.2]; exact ExpDep.propextSmEq fun ω => and_comm⟩
/-- 用trans推出Indep -/
theorem Indep.locA {Z:MSS → Γ} {Z':MSS → Δ} (h:Indep Z Z') (g:MixRen):Indep (moveVar g Z) (moveVar g Z') := by
  refine ⟨h.1.locA g, h.2.1.locA g, fun c z => ?_⟩
  have e := locE2 g ((h.1.evalEqZero h.2.1).comp fun x => x.1 = c ∧ x.2 = z)
  have e₁ := locE2 g (h.1.comp (· = c))
  have e₂ := locE2 g (h.2.1.comp (· = z))
  exact e.trans ((h.2.2 c z).trans (congrArg₂ (· * ·) e₁ e₂).symm)
/-- 由同余性得Indep Y Y' -/
theorem Indep.mono {Γ' Δ':Type} {Z:MSS → Γ} {Z':MSS → Δ} {Y:MSS → Γ'} {Y':MSS → Δ'} (h:Indep Z Z')
    (hY:DetBy Y Z) (hY':DetBy Y' Z'):Indep Y Y' := by
  refine ⟨h.1.rootConjecture hY, h.2.1.rootConjecture hY', fun c z => ?_⟩
  obtain ⟨P, hP⟩ := ExpDep.exPropext (Z := Z) (A := fun ω => Y ω = c) fun ω ω' e => congrArg (· = c) (hY ω ω' e)
  obtain ⟨Q, hQ⟩ := ExpDep.exPropext (Z := Z') (A := fun ω => Y' ω = z) fun ω ω' e => congrArg (· = z) (hY' ω ω' e)
  rw [hP, hQ, ← ExpDep.mul56 h]
  exact ExpDep.propextSmEq fun ω => by rw [congrFun hP ω, congrFun hQ ω]
/-- 高斯模型中有Indep Z Z' -/
theorem indepA {Z:MSS → Γ} {Z':MSS → Δ} {I I':Finset MAI} (h:DependsOn Z (I:Set MAI))
    (h':DependsOn Z' (I':Set MAI)) (hd:Disjoint I I'):Indep Z Z' :=
  ⟨⟨I, h⟩, ⟨I', h'⟩, fun c z => ExpDep.mul115 (ExpDep.dependsOn3 h (ExpDep.dependsGt Z (· = c)))
    (ExpDep.dependsOn3 h' (ExpDep.dependsGt Z' (· = z))) hd⟩
/-- 用congrArg推出Indep -/
theorem Indep.elimA {Z₁:MSS → Γ} {Z₂:MSS → Δ} {Z₃:MSS → Θ} (h:Indep Z₁ (pairV Z₂ Z₃)) (h':Indep Z₂ Z₃) :
    Indep (pairV Z₁ Z₂) Z₃ ∧ Indep Z₂ (pairV Z₁ Z₃) := by
  have all: ∀ a b c, eventProb (fun ω => Z₁ ω = a ∧ pairV Z₂ Z₃ ω = (b, c)) =
      eventProb (fun ω => Z₁ ω = a)*(eventProb (fun ω => Z₂ ω = b)*eventProb fun ω => Z₃ ω = c) := fun a b c => by
    rw [h.2.2, ← h'.2.2]
    exact congrArg _ (ExpDep.propextSmEq fun ω => Prod.ext_iff)
  have h₂ := h.mono (ExpDep.smInjSm Z₁) (ExpDep.smInj Z₂ Z₃)
  have h₃ := h.mono (ExpDep.smInjSm Z₁) (ExpDep.smInj2 Z₂ Z₃)
  refine ⟨⟨h.1.evalEqZero h'.1, h'.2.1, fun ⟨a, b⟩ c => ?_⟩, h'.1, h.1.evalEqZero h'.2.1, fun b ⟨a, c⟩ => ?_⟩
  · simp only [Prod.mk.injEq] at all ⊢
    rw [h₂.2.2, mul_assoc, ← all]
    exact ExpDep.propextSmEq fun ω => and_assoc
  · simp only [Prod.mk.injEq] at all ⊢
    rw [h₃.2.2, mul_left_comm, ← all]
    exact ExpDep.propextSmEq fun ω => and_left_comm
/-- 用propextSmEq推出LocU -/
theorem Indep.mvPDvdEval [Fintype Γ] {E:MSS → Γ} {Z:MSS → Δ} (hE:LocU E) (h:Indep E Z) (e:Δ → Γ ≃ Γ) :
    LocU (fun ω => e (Z ω) (E ω)) ∧ Indep (fun ω => e (Z ω) (E ω)) Z := by
  have loc:Loc fun ω => e (Z ω) (E ω) := (h.1.evalEqZero h.2.1).comp fun x => e x.2 x.1
  have valLtOne7: ∀ c z, eventProb (fun ω => e (Z ω) (E ω) = c ∧ Z ω = z) = 1/Fintype.card Γ*eventProb fun ω => Z ω = z := by
    intro c z
    rw [← hE.2 ((e z).symm c), ← h.2.2]
    exact ExpDep.propextSmEq fun ω => and_congr_left fun hz => by rw [hz, Equiv.eq_symm_apply]
  have valE2:LocU fun ω => e (Z ω) (E ω) := by
    refine ⟨loc, fun c => ?_⟩
    obtain ⟨s, hs⟩ := ExpDep.separableEqEval h.2.1
    rw [← ExpDep.sum27 h.2.1 (A := fun ω => e (Z ω) (E ω) = c) (loc.comp (· = c)) fun ω _ => hs ω,
      Finset.sum_congr rfl fun z _ => (ExpDep.propextSmEq fun ω => and_comm).trans (valLtOne7 c z),
      ← Finset.mul_sum, ExpDep.iccEqW h.2.1 hs, mul_one]
  exact ⟨valE2, loc, h.2.1, fun c z => by rw [valLtOne7, valE2.2]⟩
namespace ExpDep
/-- 对s归纳得MutuallyIndep Z -/
theorem keyInd {σ:Type} [Fintype σ] {Γ:σ → Type} {Z: ∀ α, MSS → Γ α} {I:σ → Finset MAI}
    (h: ∀ α, DependsOn (Z α) (I α:Set MAI)) (hd:Pairwise fun α β => Disjoint (I α) (I β)):MutuallyIndep Z := by
  classical
  refine ⟨fun α => ⟨I α, h α⟩, fun c => ?_⟩
  have key: ∀ s:Finset σ, eventProb (fun ω => ∀ α ∈ s, Z α ω = c α) = ∏ α ∈ s, eventProb fun ω => Z α ω = c α := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using one10 fun _ => trivial
    | insert α s hα ih =>
      have dep:DependsOn (fun ω => ∀ β ∈ s, Z β ω = c β) ((s.biUnion I:Finset MAI):Set MAI) :=
        fun ω ω' e => propext (forall₂_congr fun β hβ => by
          rw [h β fun n hn => e n (Finset.mem_biUnion.2 ⟨β, hβ, hn⟩)])
      rw [Finset.prod_insert hα, ← ih, ← mul115 (dependsOn3 (h α) (dependsGt _ (· = c α))) dep
        ((Finset.disjoint_biUnion_right ..).2 fun β hβ => hd fun e => hα (e ▸ hβ))]
      exact propextSmEq fun ω => Finset.forall_mem_insert ..
  simpa using key Finset.univ
/-- 推出SameLaw (moveVar g Z) Z -/
theorem locA6 {Z:MSS → Γ} (h:Loc Z) (g:MixRen):SameLaw (moveVar g Z) Z := fun c => locE2 g (h.comp (· = c))
/-- 高斯模型中有SameLaw E E' -/
theorem bothA [Fintype Γ] {E E':MSS → Γ} (h:LocU E) (h':LocU E'):SameLaw E E' :=
  fun c => (h.2 c).trans (h'.2 c).symm
/-- 化简传递SameLaw条件 -/
theorem extIffHE {Z Y:MSS → Γ} {Z' Y':MSS → Δ} (h:Indep Z Z') (h':Indep Y Y') (l:SameLaw Z Y)
    (l':SameLaw Z' Y'):SameLaw (pairV Z Z') (pairV Y Y') := fun ⟨c, z⟩ => by
  simp only [Prod.mk.injEq]
  rw [h.2.2, h'.2.2, l, l']
end ExpDep
end APF.ResGeo
end
end

/- P.M67268 -/
section
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace APF.ResGeo
variable {Γ Δ Θ:Type}
namespace ExpDep
/-- 核对eventProb与degMinpoly相等 -/
theorem szCarrier2 {Z:MSS → Γ} {I:Finset MAI} (h:DependsOn Z (I:Set MAI)) (P:Γ → Prop) :
    eventProb (fun ω => P (Z ω)) = ContDifferentiable.degMinpoly fun x:SzCarrier2 I => P (Z (extendZero I x)) :=
  smUnivEq (dependsOn3 h (dependsGt Z P))
/-- 由同余性求H的值 -/
theorem szCarrier {Z:MSS → Γ} {I:Finset MAI} (h:DependsOn Z (I:Set MAI)) :
    H Z = ContDifferentiable.H fun x:SzCarrier2 I => Z (extendZero I x) := by
  classical
  rw [H, ContDifferentiable.H, finsum_eq_sum_of_support_subset (s := Finset.univ.image fun x:SzCarrier2 I => Z (extendZero I x))]
  · exact Finset.sum_congr (by congr) fun c _ => congrArg _ (szCarrier2 h (· = c))
  · intro c hc
    by_contra hc'
    refine hc ((congrArg _ (valEqZero26 fun ω e => hc' ?_)).trans Real.negMulLog_zero)
    exact Finset.mem_image.2 ⟨smSz I ω, Finset.mem_univ _, (smSzE h ω).trans e⟩
/-- 推出DependsOn (pairV Z Z') S -/
theorem dependsOn9 {Z:MSS → Γ} {Z':MSS → Δ} {S:Set MAI} (h:DependsOn Z S) (h':DependsOn Z' S) :
    DependsOn (pairV Z Z') S := fun _ _ e => Prod.ext (h e) (h' e)
end ExpDep
/-- 改写得H Z=partEnt I (Setoid.ker Z) -/
theorem setoid13 {Z:MSS → Γ} {I:Finset MAI} (h:DependsOn Z (I:Set MAI)):H Z = partEnt I (Setoid.ker Z) := by
  rw [ExpDep.szCarrier h, szGtQuotient]
  exact ContDifferentiable.leUnfoldEq fun _ _ => Quotient.eq
/-- 高斯模型中有0≤H Z -/
theorem valNonneg20 (Z:MSS → Γ):0 ≤ H Z :=
  finsum_nonneg fun _ => Real.negMulLog_nonneg (ExpDep.valNonneg6 _) (ExpDep.oneBd8 _)
/-- 推出H E=Real.log (Fintype.card Γ) -/
theorem LocU.H [Fintype Γ] {E:MSS → Γ} (h:LocU E):H E = Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h.1
  rw [ExpDep.szCarrier hI]
  exact ContDifferentiable.logE4 fun c => (ExpDep.szCarrier2 hI (· = c)).symm.trans (h.2 c)
/-- 改写得H Z'≤H Z -/
theorem logBdLe {Z:MSS → Γ} {Z':MSS → Δ} (h:Loc Z) (h':DetBy Z' Z):H Z' ≤ H Z := by
  obtain ⟨I, hI⟩ := h
  rw [ExpDep.szCarrier hI, ExpDep.szCarrier (ExpDep.dependsOn3 hI h')]
  exact ContDifferentiable.leAntisymmLe fun _ _ => h' _ _
/-- 改写得H (pairV Z Z')≤H Z+H Z' -/
theorem addBd24 {Z:MSS → Γ} {Z':MSS → Δ} (h:Loc Z) (h':Loc Z'):H (pairV Z Z') ≤ H Z+H Z' := by
  obtain ⟨I, hI, hI'⟩ := ExpDep.exDependsOn h h'
  rw [ExpDep.szCarrier hI, ExpDep.szCarrier hI', ExpDep.szCarrier (ExpDep.dependsOn9 hI hI')]
  exact ContDifferentiable.addBd24 _ _
/-- 改写得H (pairV Z Z')=H Z+H Z' -/
theorem Indep.H {Z:MSS → Γ} {Z':MSS → Δ} (h:Indep Z Z'):H (pairV Z Z') = H Z+H Z' := by
  obtain ⟨I, hI, hI'⟩ := ExpDep.exDependsOn h.1 h.2.1
  rw [ExpDep.szCarrier hI, ExpDep.szCarrier hI', ExpDep.szCarrier (ExpDep.dependsOn9 hI hI')]
  refine ContDifferentiable.add173 fun a b => ?_
  rw [← ExpDep.szCarrier2 hI (· = a), ← ExpDep.szCarrier2 hI' (· = b), ← h.2.2]
  exact (ExpDep.szCarrier2 (ExpDep.dependsOn9 hI hI') fun x => x.1 = a ∧ x.2 = b).symm
/-- 用基数控制H Z -/
theorem binBd2 [Fintype Γ] {Z:MSS → Γ} (h:Loc Z) (c₀:Γ):H Z ≤ Real.binEntropy (eventProb fun ω => Z ω ≠ c₀) +
    (eventProb fun ω => Z ω ≠ c₀)*Real.log (Fintype.card Γ) := by
  obtain ⟨I, hI⟩ := h
  have binBd := ContDifferentiable.binBd (fun x:ExpDep.SzCarrier2 I => Z (extendZero I x)) (fun _ => ()) fun _ => c₀
  have unit:ContDifferentiable.H (fun _:ExpDep.SzCarrier2 I => ()) ≤ 0 := by simpa using ContDifferentiable.logBd3 fun _:ExpDep.SzCarrier2 I => ()
  have mono:ContDifferentiable.H (fun x:ExpDep.SzCarrier2 I => Z (extendZero I x)) ≤ ContDifferentiable.H fun x:ExpDep.SzCarrier2 I => (Z (extendZero I x), ()) :=
    ContDifferentiable.leAntisymmLe fun _ _ => congrArg Prod.fst
  rw [ExpDep.szCarrier hI, ExpDep.szCarrier2 hI (· ≠ c₀)]
  rw [ContDifferentiable.negLog2] at binBd
  linarith
end APF.ResGeo
end
end
