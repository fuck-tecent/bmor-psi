import Conjectures.Goldbach.AlreadRationalRadical.IntegratedColumnModels
import Conjectures.Goldbach.AlreadRationalRadical.HomogeneousPlanarValues
import Conjectures.Goldbach.AlreadRationalRadical.GlobalScalingDefects

/-! 研究坐标重排的有限近似及其收敛性，并将路径的滤过分解成若干部分。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M53674 -/
section
open scoped BigOperators
noncomputable section
namespace APF
namespace FromSum
open AGG SMS.Sub Matrix
variable {A:AGG} {ι ι' κ κ':Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
/-- 属于(reindexSp e S).1的判据 -/
theorem iffSub {e:ι ≃ κ} {S:A.M.Sub ι} {x:κ → A.M.W}:x ∈ (reindexSp e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  have hArAct8: ∀ z:ι → A.M.W, arAct A.M.W (reindexMat ℚ e) z = fun k => z (e.symm k) := fun z =>
    arAct10 e.symm _ (fun k => by simp [reindexMat]) (fun k i h => by simp [reindexMat, ← Equiv.eq_symm_apply, h]) z
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [hArAct8] using hz
  · exact fun h => ⟨_, h, by simp [hArAct8]⟩
/-- 属于(BinFm.piSp U).1的判据 -/
theorem iffEquiv {U:ι → A.M.Sub Unit} {x:ι → A.M.W} :
    x ∈ (BinFm.piSp U).1 ↔ ∀ j, (fun _:Unit => x j) ∈ (U j).1 := by
  rw [BinFm.piSp, ← Finset.inf_univ_eq_iInf]
  refine infIff.trans (forall_congr' fun j => ?_)
  refine (forall_prop_of_true (Finset.mem_univ j)).trans (sysActIff.trans (iff_of_eq ?_))
  exact congrArg (· ∈ (U j).1) (arAct10 (fun _ => j) _ (by simp) (fun _ i h => by simp [h]) x)
omit [Fintype ι] [Fintype ι'] in
/-- 用外延性，将elim值化为x -/
theorem elimEqX {W:Type} (x:ι ⊕ ι' → W):Sum.elim (fun i => x (.inl i)) (fun k => x (.inr k)) = x := by
  ext (i | k) <;> rfl
/-- 由reindexSp构造swap -/
abbrev swap (X:A.M.Sub (ι ⊕ ι')):A.M.Sub (ι' ⊕ ι) := reindexSp (Equiv.sumComm ι ι') X
/-- 改写得swap (dirSp S S')=dirSp S' S -/
theorem swap2 (S:A.M.Sub ι) (S':A.M.Sub ι'):swap (dirSp S S') = dirSp S' S :=
  aEqB fun _ => by rw [iffSub]; exact and_comm
/-- 将swap的底元值化为dirSp -/
theorem swapEqSubmSys (S:A.M.Sub ι) (S':A.M.Sub ι') (t:Matrix κ ι ℚ) (t':Matrix κ ι' ℚ) :
    swap (dirSp S S' ⊓ SMS.Sub.comap (fromCols t t') ⊥) = dirSp S' S ⊓ SMS.Sub.comap (fromCols t' t) ⊥ :=
  aEqB fun _ => by
    simp only [iffSub, iffIff, dirIffInl, sysActIff, arAct6, Equiv.sumComm_apply, Sum.swap_inl,
      Sum.swap_inr]
    rw [add_comm, and_comm (a := _ ∈ S.1)]
/-- 取逆像保持A.StepGen -/
theorem smsSub6 {S:A.M.Sub ι} (hS:A.StepGen S) (t:Matrix κ ι ℚ):A.StepGen (S ⊓ SMS.Sub.comap t ⊥) :=
  smsInf hS (comapSmSub t sub21)
omit [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] in
/-- 推出StepLog2 (fromBlocks a b c e) N -/
theorem fromBlocksA3 {a:Matrix κ ι ℚ} {b:Matrix κ ι' ℚ} {c:Matrix κ' ι ℚ} {e:Matrix κ' ι' ℚ} {N:ℝ}
    (ha:StepLog2 a N) (hb:StepLog2 b N) (hc:StepLog2 c N) (he:StepLog2 e N):StepLog2 (fromBlocks a b c e) N := by
  rintro (k | k) (i | i)
  exacts [ha k i, hb k i, hc k i, he k i]
omit [Fintype ι] [Fintype κ] in
/-- 化简验证StepLog2 -/
theorem mat303:StepLog2 (0:Matrix κ ι ℚ) 1 := fun _ _ => by simp
omit [Fintype ι] in
/-- 分类验证StepLog2 -/
theorem mat246 [DecidableEq ι]:StepLog2 (1:Matrix ι ι ℚ) 1 := fun k i => by
  rw [Matrix.one_apply]; split_ifs <;> simp
omit [Fintype ι] [Fintype κ] in
/-- 改写传递StepLog2条件 -/
theorem matApply {g:Matrix κ ι ℚ} {N:ℝ} (hg:StepLog2 g N) (x:ℚ):StepLog2 (x • g) (|(x:ℝ)| * N) :=
  fun k i => by
    rw [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hg k i) (abs_nonneg _)
omit [Fintype ι] [Fintype κ] in
/-- 算术度数中有StepLog2 g N' -/
theorem fromColsA {g:Matrix κ ι ℚ} {N N':ℝ} (hg:StepLog2 g N) (h:N ≤ N'):StepLog2 g N' :=
  fun k i => (hg k i).trans h
/-- 选取x控制0 -/
theorem valPos66 {g:Matrix κ ι ℚ} {N:ℝ} (hN:0 < N) (hg:StepLog2 g N) :
    ∃ x:ℚ, 0 < x ∧ (x:ℝ) ≤ N ∧ StepLog2 g x := by
  obtain ⟨q, hq₀, hNatBd⟩ := exists_rat_btwn hN
  let s:Finset ℚ := insert q (Finset.univ.image fun p:κ × ι => |g p.1 p.2|)
  have hs:s.Nonempty := Finset.insert_nonempty _ _
  refine ⟨s.max' hs, ?_, ?_, fun k i => ?_⟩
  · exact (Rat.cast_pos.1 hq₀).trans_le (s.le_max' q (Finset.mem_insert_self _ _))
  · rcases Finset.mem_insert.1 (s.max'_mem hs) with h | h
    · rw [h]; exact hNatBd.le
    · obtain ⟨p, -, h⟩ := Finset.mem_image.1 h
      rw [← h, Rat.cast_abs]
      exact hg _ _
  · rw [← Rat.cast_abs, Rat.cast_le]
    exact s.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(k, i), Finset.mem_univ _, rfl⟩))
/-- 推出m*Real.log 2≤lamBinEnt m -/
theorem logBd161 (m:ℕ):m*Real.log 2 ≤ lamBinEnt m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [lamBinEnt]
  · have:(1:ℝ) ≤ m := by exact_mod_cast hm
    exact mul_le_mul_of_nonneg_left (Real.log_le_log two_pos (by linarith)) (by positivity)
/-- 用基数控制logCost g -/
theorem cardBd11 (g:Matrix ι ι ℤ):logCost g ≤ lamBinEnt (Fintype.card ι) := by
  classical
  rw [logCost, lamBinEnt, ← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun k _ => Real.log_le_log (by positivity) ?_
  have h₁:(1:ℝ) ≤ (Finset.univ:Finset ι).card := by exact_mod_cast Finset.card_pos.2 ⟨k, Finset.mem_univ k⟩
  have h₂:((Finset.univ.filter fun i => g k i ≠ 0).card:ℝ) ≤ (Finset.univ:Finset ι).card := by
    exact_mod_cast Finset.card_filter_le _ _
  linarith
/-- 比较log第1参数的影响 -/
theorem logBd428 {g:Matrix κ ι ℚ} (hg:StepLog2 g 1) :
    Real.log (maxAbs (mat195 g)) ≤ Real.log (denMat g) := by
  have hd := valPos34 g
  have le:maxAbs (mat195 g) ≤ denMat g := Finset.sup_le fun p _ => by
    have e:((mat195 g p.1 p.2:ℤ):ℚ) = denMat g*g p.1 p.2 := congrFun (congrFun (matEqMat g) p.1) p.2
    have h: |g p.1 p.2| ≤ 1 := by exact_mod_cast hg p.1 p.2
    have: |((mat195 g p.1 p.2:ℤ):ℚ)| ≤ denMat g := by
      rw [e, abs_mul, Nat.abs_cast]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) h
    rw [← Int.cast_abs, ← Int.natCast_natAbs] at this
    exact_mod_cast this
  rcases (maxAbs (mat195 g)).eq_zero_or_pos with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast le)
variable (d:ArakDeg A) {S:A.M.Sub ι} {S':A.M.Sub ι'}
/-- 用基数控制d.ratDefect -/
theorem cardBd107 [DecidableEq ι] (hS:A.StepGen S) {g s:Matrix ι ι ℚ} (hs:s*g = 1) (hg:StepLog2 g 1) :
    d.ratDefect S g ≤ lamBinEnt (Fintype.card ι) := by
  have hd:(denMat g:ℚ) ≠ 0 := by exact_mod_cast (valPos34 g).ne'
  have hs':((denMat g:ℚ)⁻¹ • s)*matZ ℚ (mat195 g) = 1 := by
    rw [matEqMat, smul_mul, mul_smul_comm, smul_smul, inv_mul_cancel₀ hd, one_smul, hs]
  have inj:Function.Injective (mat195 g).mulVec := by
    intro x y h
    have cast: ∀ z:ι → ℤ, (matZ ℚ (mat195 g)).mulVec (fun i => (z i:ℚ)) = fun k => ((mat195 g).mulVec z k:ℚ) :=
      fun z => by ext k; simp [mulVec, dotProduct]
    have := congrArg (((denMat g:ℚ)⁻¹ • s).mulVec) ((cast x).trans (h ▸ (cast y).symm))
    simp only [mulVec_mulVec, hs', one_mulVec] at this
    exact funext fun i => by exact_mod_cast congrFun this i
  have hkerAux:restrictedKernel (mat195 g) S = ⊥ := by rw [restrictedKernel, comapSmEqBot hs', inf_bot_eq]
  have hlg:FMS.rank (M := A.M) (S.map g) = FMS.rank S := by
    rw [FMS.rankMapKer g S, comapSmEqBot hs, inf_bot_eq, FMS.rank_bot, add_zero]
  have := d.ratIm (mat195 g) S hS inj
  have := cardBd11 (mat195 g)
  have := mul_le_mul_of_nonneg_left (logBd428 hg) (FMS.valNonneg5 S)
  rw [ArakDeg.ratDefect, ArakDeg.intDefect, hkerAux, d.degEqZero, hlg]
  linarith
/-- 用基数控制d.ratDefect -/
theorem matLeCard [DecidableEq ι] {X:A.M.Sub (ι ⊕ ι')} (hX:A.StepGen X) :
    d.ratDefect X (fromCols (1:Matrix ι ι ℚ) (0:Matrix ι ι' ℚ)) ≤ lamBinEnt (Fintype.card ι+Fintype.card ι') := by
  have cast:matZ ℚ (projLeftMat ι ι') = fromCols 1 0 := by
    ext i (j | j) <;> simp [projLeftMat, Matrix.one_apply, eq_comm]
  have hflatA: ∀ x:ι' → A.M.W, arAct A.M.W (matZ ℚ (inclRightMat ι ι')) x = Sum.elim (0:ι → A.M.W) x := fun x => by
    classical
    ext (i | k) <;> simp [arEqSum, inclRightMat]
  have hkerAux:restrictedKernel (projLeftMat ι ι') X = dirSp ⊥ (flat X) := aEqB fun x => by
    simp only [restrictedKernel, cast, iffIff, sysActIff, dirIffInl, subIff3, arAct6, arEqEval, arEqZero, add_zero, hflatA]
    rw [and_comm]
    refine and_congr_right fun h => ?_
    rw [← h, elimEqX]
  have := d.cut X hX
  have := logBd161 (Fintype.card (ι ⊕ ι'))
  rw [← cast, d.int4 hX, ArakDeg.intDefect, hkerAux, d.directSum _ _ sub21 (comapSmSub _ hX), d.degEqZero,
    ← Fintype.card_sum]
  linarith
/-- 用外延性求d.ratDefect的值 -/
theorem swapEqCols {X:A.M.Sub (ι ⊕ ι')} (hX:A.StepGen X) (t:Matrix κ ι ℚ) (t':Matrix κ ι' ℚ) :
    d.ratDefect (swap X) (fromCols t' t) = d.ratDefect X (fromCols t t') := by
  rw [← d.submatId6 (Equiv.sumComm ι ι') (Equiv.refl κ) hX]
  congr 1
  ext k (i | i) <;> rfl
/-- 将d.ratDefect化为差 -/
theorem fromColsEqSubmSys [DecidableEq ι] (hS:A.StepGen S) (hS':A.StepGen S') (t:Matrix κ ι ℚ) (t':Matrix κ ι' ℚ)
    (h:(S.map t:A.M.Sub κ) ≤ S'.map t') :
    d.ratDefect (dirSp S S') (fromCols t t') = d.ratDefect S' t' -
      d.ratDefect (dirSp S S' ⊓ SMS.Sub.comap (fromCols t t') ⊥) (fromCols (1:Matrix ι ι ℚ) (0:Matrix ι ι' ℚ)) := by
  rw [← swapEqCols d (smsSubmodules hS hS'), swap2, d.matEqSubmSys hS' hS t' t h, ← swapEqSubmSys,
    swapEqCols d (smsSub6 (smsSubmodules hS hS') _)]
/-- 线性组合证d.ratDefect为零 -/
theorem fromEqZero [DecidableEq ι'] (hS:A.StepGen S) (hS':A.StepGen S') :
    d.ratDefect (dirSp S S') (fromCols (0:Matrix ι' ι ℚ) (1:Matrix ι' ι' ℚ)) = 0 := by
  have zero: ∀ {μ:Type} [Fintype μ] {X:A.M.Sub μ}, A.StepGen X → d.ratDefect X (0:Matrix Unit μ ℚ) = 0 :=
    fun hX => d.valEqZero62 hX (le_bot_iff.1 (comapSmIff3.2 (by rw [comapEqTop]; exact le_top)))
  have := d.matEqSubmSys hS hS' (0:Matrix Unit ι ℚ) 0
    ((comapSmIff3.2 (by rw [comapEqTop]; exact le_top):_ ≤ ⊥).trans bot_le)
  rw [fromCols_zero, zero (smsSubmodules hS hS'), zero hS, comapEqTop, inf_top_eq] at this
  linarith
/-- 将d.ratDefect化为和 -/
theorem mulEqSub3 [DecidableEq ι] (hS:A.StepGen S) (p:Matrix κ ι ℚ) {g:Matrix ι ι ℚ}
    (h:S ⊓ SMS.Sub.comap (p*g) ⊥ ≤ SMS.Sub.comap (g-1) ⊥) :
    d.ratDefect S (p*g) = d.ratDefect S g+d.ratDefect (S.map g:A.M.Sub ι) p := by
  have hK := smsSub6 hS (p*g)
  rw [← d.smsEqSub2 hS p g, d.huSubmSysEq hK h, d.matEqZero11 hK, add_zero]
end FromSum
end APF
end
end

/- P.M44771 -/
section
open scoped BigOperators
noncomputable section
namespace APF
namespace FromSum
open AGG SMS.Sub Matrix
variable {A:AGG} (d:ArakDeg A) {ι ι' κ κ':Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  {S:A.M.Sub ι} {S':A.M.Sub ι'}
/-- 取mvPDvdEval为fromBlocks 1 g 0 1 -/
abbrev mvPDvdEval {ι ι':Type} [DecidableEq ι] [DecidableEq ι'] (g:Matrix ι ι' ℚ):Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ :=
  fromBlocks 1 g 0 1
/-- 由fromBlocks构造wittVec3 -/
abbrev wittVec3 (ι ι':Type) [DecidableEq ι] [DecidableEq ι'] (x:ℚ):Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ :=
  fromBlocks 1 0 0 (x • 1)
/-- 用外延性，把映射化为交 -/
theorem sms44 [DecidableEq ι] [DecidableEq ι'] {t:Matrix κ ι ℚ} {t':Matrix κ ι' ℚ} {g:Matrix ι ι' ℚ}
    (h₁:(S'.map g:A.M.Sub ι) ≤ S) (h₂:S' ≤ SMS.Sub.comap (t'-t*g) ⊥) :
    (dirSp (S ⊓ SMS.Sub.comap t ⊥) S').map (mvPDvdEval (-g)) = dirSp S S' ⊓ SMS.Sub.comap (fromCols t t') ⊥ := by
  have e: ∀ b ∈ S'.1, arAct A.M.W t' b = arAct A.M.W t (arAct A.M.W g b) := fun b hb => by
    have := subIff3.1 (sysActIff.1 (h₂ hb))
    rwa [arAct8, arActE, sub_eq_zero] at this
  refine aEqB fun y => ?_
  simp only [specIffTop, iffIff, sysActIff, dirIffInl, subIff3, arEqElim2, arAct6, arEqEval, arEqZero,
    arAct11, zero_add]
  constructor
  · rintro ⟨x, ⟨⟨ha, hK⟩, hb⟩, rfl⟩
    simp only [Sum.elim_inl, Sum.elim_inr]
    refine ⟨⟨S.1.add_mem ha (S.1.neg_mem (h₁ ⟨_, hb, rfl⟩)), hb⟩, ?_⟩
    change arAct A.M.W t (_ + -_)+_ = 0
    rw [map_add, map_neg, hK, e _ hb, zero_add, neg_add_cancel]
  · rintro ⟨⟨ha, hb⟩, hK⟩
    refine ⟨Sum.elim ((fun i => y (.inl i))+arAct A.M.W g fun k => y (.inr k)) fun k => y (.inr k),
      ⟨⟨S.1.add_mem ha (h₁ ⟨_, hb, rfl⟩), ?_⟩, hb⟩, ?_⟩
    · change arAct A.M.W t (_+_) = 0
      rw [map_add, ← e _ hb, hK]
    · ext (i | k) <;> simp
/-- 用基数控制d.ratDefect -/
theorem cardBd68 (hS:A.StepGen S) (hS':A.StepGen S') {t:Matrix κ ι ℚ} {t':Matrix κ ι' ℚ} {g:Matrix ι ι' ℚ}
    (hg:StepLog2 g 1) (h₁:(S'.map g:A.M.Sub ι) ≤ S) (h₂:S' ≤ SMS.Sub.comap (t'-t*g) ⊥)
    (h₃:(S'.map t':A.M.Sub κ) = S.map t) :
    d.ratDefect S' t' ≤ d.ratDefect S t+2*lamBinEnt (Fintype.card ι+Fintype.card ι') := by
  classical
  have hK := smsSubmodules (smsSub6 hS t) hS'
  have plus := d.matEqSubmSys hS hS' t t' h₃.le
  have hHS5 := fromColsEqSubmSys d hS hS' t t' h₃.ge
  have cut := matLeCard d (smsSub6 (smsSubmodules hS hS') (fromCols t t'))
  have snd:fromCols (0:Matrix ι' ι ℚ) (1:Matrix ι' ι' ℚ)*mvPDvdEval (-g) = fromCols 0 1 := by
    simp [fromCols_mul_fromBlocks]
  have mul := mulEqSub3 d hK (fromCols (0:Matrix ι' ι ℚ) 1) (g := mvPDvdEval (-g)) fun x hx => by
    have h₀ := subIff3.1 (sysActIff.1 hx.2)
    rw [snd, arAct6, arEqZero, arEqEval, zero_add] at h₀
    rw [sysActIff, subIff3, arAct8, arEqEval, arEqElim2, h₀, sub_eq_zero]
    ext (i | k) <;> simp [congrFun h₀]
  have evalNe := cardBd107 d hK (g := mvPDvdEval (-g)) (s := mvPDvdEval g)
    (by simp [fromBlocks_multiply])
    (fromBlocksA3 mat246 (fun k i => by simpa using hg k i) mat303 mat246)
  rw [snd, fromEqZero d (smsSub6 hS t) hS', sms44 h₁ h₂] at mul
  rw [Fintype.card_sum] at evalNe
  linarith
/-- 用基数控制d.ratDefect -/
theorem optionLeftEqZero (hS:A.StepGen S) (hS':A.StepGen S') {t:Matrix κ ι ℚ} {t':Matrix κ ι' ℚ} {g:Matrix ι ι' ℚ} {N:ℝ}
    (hN:0 < N) (hg:StepLog2 g N) (h₁:(S'.map g:A.M.Sub ι) ≤ S) (h₂:S' ≤ SMS.Sub.comap (t'-t*g) ⊥)
    (h₃:(S'.map t':A.M.Sub κ) = S.map t) :
    d.ratDefect S' t' ≤ d.ratDefect S t+FMS.rank (M := A.M) (S.map t)*Real.log N +
      3*lamBinEnt (Fintype.card ι+Fintype.card ι') := by
  obtain ⟨x, hx, hxNAux, hgx⟩ := valPos66 hN hg
  have hx':(0:ℝ) < x := Rat.cast_pos.2 hx
  have := cardBd68 d hS hS' (t := x • t) (t' := t') (g := x⁻¹ • g)
    (fromColsA (matApply hgx x⁻¹) (by rw [Rat.cast_inv, abs_inv, abs_of_pos hx', inv_mul_cancel₀ hx'.ne']))
    ((matLeS _ _ _).trans h₁)
    (by rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hx.ne', one_smul])
    (by rw [smulSmulEq hx.ne'.isUnit, h₃])
  rw [d.add31 hS t hx.ne', abs_of_pos hx'] at this
  have := mul_le_mul_of_nonneg_left (Real.log_le_log hx' hxNAux) (FMS.valNonneg5 (M := A.M) (S.map t))
  have := valNonneg22 (Fintype.card ι+Fintype.card ι')
  linarith
/-- 把映射化为交 -/
theorem sms47 [DecidableEq ι] [DecidableEq ι'] (t:Matrix κ ι ℚ) (t':Matrix κ ι' ℚ) {x:ℚ} (hx:x ≠ 0) :
    (dirSp S S' ⊓ SMS.Sub.comap (fromCols t (x • t')) ⊥).map (wittVec3 ι ι' x) =
      dirSp S S' ⊓ SMS.Sub.comap (fromCols t t') ⊥ := by
  have:fromCols t (x • t') = fromCols t t'*wittVec3 ι ι' x := by simp [fromCols_mul_fromBlocks]
  rw [this, ← comapEqV, comapSm2, dirSubmodules6, smulSmulEq hx.isUnit, SMS.Sub.matEqS,
    SMS.Sub.matEqS]
/-- 用基数控制d.ratDefect -/
theorem evalEqPoly2 (hS:A.StepGen S) (hS':A.StepGen S') {t:Matrix κ ι ℚ} {t':Matrix κ ι' ℚ}
    (h:(S'.map t':A.M.Sub κ) ≤ S.map t) {x:ℚ} (hx:1 ≤ |x|) :
    d.ratDefect (dirSp S S') (fromCols t (x • t')) ≤ d.ratDefect (dirSp S S') (fromCols t t') +
      FMS.rank S'*Real.log |(x:ℝ)| + lamBinEnt (Fintype.card ι+Fintype.card ι') := by
  classical
  have hx₀:x ≠ 0 := by rintro rfl; norm_num at hx
  have hx₁:(1:ℝ) ≤ |(x:ℝ)| := by exact_mod_cast hx
  have hK := smsSub6 (smsSubmodules hS hS') (fromCols t t')
  have plus := d.matEqSubmSys hS hS' t t' h
  have hHS6 := d.matEqSubmSys hS hS' t (x • t') ((matLeS _ _ _).trans h)
  have snd:fromCols (0:Matrix ι' ι ℚ) (1:Matrix ι' ι' ℚ)*wittVec3 ι ι' x⁻¹ =
      x⁻¹ • fromCols 0 1 := by
    ext k (i | i) <;> simp [fromCols_mul_fromBlocks]
  have mul := mulEqSub3 d hK (fromCols (0:Matrix ι' ι ℚ) 1) (g := wittVec3 ι ι' x⁻¹) fun y hy => by
    have h₀ := subIff3.1 (sysActIff.1 hy.2)
    rw [snd, actE, arAct6, arEqZero, arEqEval, zero_add, smul_eq_zero_iff_right (inv_ne_zero hx₀)] at h₀
    rw [sysActIff, subIff3, arAct8, arEqEval, arEqElim2, h₀, sub_eq_zero]
    ext (i | k) <;> simp [congrFun h₀]
  have move := sms47 (S := S) (S' := S') t (x • t') (inv_ne_zero hx₀)
  have evalNe := cardBd107 d hK (g := wittVec3 ι ι' x⁻¹) (s := wittVec3 ι ι' x)
    (by simp [fromBlocks_multiply, smul_smul, hx₀])
    (fromBlocksA3 mat246 mat303 mat303 (fromColsA (matApply mat246 _)
      (by rw [mul_one, Rat.cast_inv, abs_inv]; exact inv_le_one_of_one_le₀ hx₁)))
  have logLePow:FMS.rank (M := A.M) ((dirSp S S' ⊓ SMS.Sub.comap (fromCols t t') ⊥).map
      (fromCols (0:Matrix ι' ι ℚ) 1)) ≤ FMS.rank S' := FMS.powSucc <| by
    rintro _ ⟨y, hy, rfl⟩
    rw [arAct6, arEqZero, arEqEval, zero_add]
    exact hy.1.2
  have := mul_le_mul_of_nonneg_right logLePow (Real.log_nonneg hx₁)
  rw [smul_smul, inv_mul_cancel₀ hx₀, one_smul] at move
  rw [snd, move, d.add31 hK _ (inv_ne_zero hx₀), Rat.cast_inv, abs_inv, Real.log_inv] at mul
  rw [Fintype.card_sum] at evalNe
  linarith
/-- 将d.ratDefect化为积 -/
theorem wittEqLog [DecidableEq ι] [DecidableEq ι'] (hS:A.StepGen S) (hS':A.StepGen S') {x:ℚ} (hx:x ≠ 0) :
    d.ratDefect (dirSp S S') (wittVec3 ι ι' x) =
      FMS.rank S'*Real.log |(x:ℝ)| := by
  rw [d.matEqAdd5 hS hS', d.add31 hS' _ hx, d.matEqZero11 hS, d.matEqZero11 hS', SMS.Sub.matEqS, zero_add, zero_add]
/-- 线性组合证ratDefect保持加法 -/
theorem mat171 [DecidableEq ι] (hS:A.StepGen S) (hS':A.StepGen S') (t:Matrix κ ι ℚ) (t':Matrix κ ι' ℚ)
    {x:ℚ} (hx:x ≠ 0) :
    d.ratDefect (dirSp S S') (fromCols t (x • t')) +
        d.ratDefect (dirSp S S' ⊓ SMS.Sub.comap (fromCols t (x • t')) ⊥)
          (fromCols (1:Matrix ι ι ℚ) (0:Matrix ι ι' ℚ)) =
      d.ratDefect (dirSp S S') (fromCols t t') +
        d.ratDefect (dirSp S S' ⊓ SMS.Sub.comap (fromCols t t') ⊥) (fromCols (1:Matrix ι ι ℚ) (0:Matrix ι ι' ℚ)) +
        FMS.rank (M := A.M) (S'.map t')*Real.log |(x:ℝ)| := by
  classical
  have fueterPolyaConjectureStatement := d.smsEqSub2 (smsSubmodules hS hS') (fromCols t t') (wittVec3 ι ι' x)
  have sumEqMul := d.smsEqSub2 (smsSub6 (smsSubmodules hS hS') (fromCols t (x • t')))
    (fromCols (1:Matrix ι ι ℚ) (0:Matrix ι ι' ℚ)) (wittVec3 ι ι' x)
  have hkerAux:(dirSp S S' ⊓ SMS.Sub.comap (fromCols t (x • t')) ⊥) ⊓
      SMS.Sub.comap (fromCols (1:Matrix ι ι ℚ) (0:Matrix ι ι' ℚ)) ⊥ = dirSp ⊥ (S' ⊓ SMS.Sub.comap t' ⊥) :=
    aEqB fun y => by
      simp only [iffIff, sysActIff, dirIffInl, subIff3, arAct6, arEqZero, arEqEval, add_zero, actE]
      rw [and_comm]
      refine and_congr_right fun h => ?_
      rw [h, map_zero, zero_add, smul_eq_zero_iff_right hx, and_iff_right S.1.zero_mem]
  simp only [fromCols_mul_fromBlocks, Matrix.mul_zero, Matrix.mul_one, Matrix.mul_smul, add_zero, zero_add,
    smul_zero] at fueterPolyaConjectureStatement sumEqMul
  rw [dirSubmodules6, smulSmulEq hx.isUnit, SMS.Sub.matEqS, SMS.Sub.matEqS, wittEqLog d hS hS' hx] at fueterPolyaConjectureStatement
  rw [hkerAux, sms47 t t' hx, wittEqLog d sub21 (smsSub6 hS' t') hx] at sumEqMul
  rw [FMS.rankMapKer t' S'] at fueterPolyaConjectureStatement
  linarith
end FromSum
end APF
end
end

/- P.M97999 -/
section
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace APF
namespace FromSum
open AGG SMS.Sub Matrix
open RMA (cPair matE)
variable {A:AGG} (d:ArakDeg A) {ι ι' κ:Type} [Fintype ι] [Fintype ι'] [Fintype κ]
/-- 用基数控制d.ratDefect -/
theorem fromLeLog2 {S:A.M.Sub ι} {V:A.M.Sub ι'} (hS:A.StepGen S) (hV:A.StepGen V) (t:Matrix κ ι ℚ)
    {g:Matrix ι ι' ℚ} (hg:StepLog2 g 1) (h:(V.map g:A.M.Sub ι) ≤ S) {x:ℚ} (hx:1 ≤ |x|) :
    d.ratDefect (dirSp S V) (fromCols t (x • (t*g))) ≤ d.ratDefect S t+FMS.rank V*Real.log |(x:ℝ)| +
      4*lamBinEnt (2*Fintype.card ι+Fintype.card ι') := by
  classical
  have le:V.map (t*g) ≤ S.map t := (SMS.Sub.hIdL t g V).ge.trans (monoE t h)
  have add := optionLeftEqZero d hS (smsSubmodules hS hV) (t := t) (t' := fromCols t (t*g)) (g := fromCols 1 g) one_pos
    (by rintro k (i | i); exacts [mat246 k i, hg k i])
    (by rw [directSumSubmsId, SMS.Sub.matEqS]; exact sup_le le_rfl h)
    (by rw [mul_fromCols, Matrix.mul_one, sub_self, comapEqTop]; exact le_top)
    (by rw [directSumSubmsId, sup_eq_left.2 le])
  have raise := evalEqPoly2 d hS hV le hx
  have := monotone4 (show Fintype.card ι+Fintype.card ι' ≤ 2*Fintype.card ι+Fintype.card ι' by omega)
  rw [Real.log_one, mul_zero, add_zero, Fintype.card_sum, ← add_assoc, ← two_mul] at add
  linarith
/-- 用外延性求d.ratDefect的值 -/
theorem submatId18 (e:ι ≃ ι') {S:A.M.Sub ι} (hS:A.StepGen S) (t:Matrix κ ι' ℚ) :
    d.ratDefect (reindexSp e S) t = d.ratDefect S (t.submatrix id e) := by
  rw [← d.submatId6 e (Equiv.refl κ) hS]
  congr 1
  ext k i
  simp
/-- 由toFun和invFun构造toFunElim8 -/
def toFunElim8 (n:ℕ):Fin n ⊕ Unit ≃ Fin (n+1) where
  toFun := Sum.elim Fin.castSucc fun _ => Fin.last n
  invFun := Fin.lastCases (.inr ()) .inl
  left_inv := by rintro (i | i) <;> simp
  right_inv i := by cases i using Fin.lastCases <;> simp
/-- 将U i代入BinFm.piSp -/
abbrev towerA (U:ℕ → A.M.Sub Unit) (n:ℕ):A.M.Sub (Fin (n+1)) := BinFm.piSp fun i => U i
/-- 取row为r i -/
def row (r:ℕ → ℚ) (n:ℕ):Matrix Unit (Fin (n+1)) ℚ := fun _ i => r i
variable {U:ℕ → A.M.Sub Unit} {r:ℕ → ℚ} {x:ℚ}
/-- 将d.ratDefect化为积 -/
theorem towerEqLog (hU:A.StepGen (U 0)) (hr:r 0 ≠ 0) :
    d.ratDefect (towerA U 0) (row r 0) = FMS.rank (U 0)*Real.log |(r 0:ℝ)| := by
  have e₁:towerA U 0 = reindexSp (Equiv.ofUnique Unit (Fin 1)) (U 0) := aEqB fun y => by
    rw [iffEquiv, iffSub, Fin.forall_fin_one]; rfl
  have e₂:(row r 0).submatrix id (Equiv.ofUnique Unit (Fin 1)) = r 0 • 1 := by
    ext k i; simp [row]
  rw [e₁, submatId18 d _ hU, e₂, d.add31 hU _ hr, d.matEqZero11 hU, SMS.Sub.matEqS, zero_add]
/-- 分类时用对数控制d.ratDefect -/
theorem towerBd12 (hU: ∀ i, A.StepGen (U i)) (anti:Antitone U) (hr: ∀ i, r (i+1) = x*r i)
    (hx:1 ≤ |x|) (n:ℕ):d.ratDefect (towerA U (n+1)) (row r (n+1)) ≤ d.ratDefect (towerA U n) (row r n) +
      FMS.rank (U (n+1))*Real.log |(x:ℝ)| + 4*lamBinEnt (2*(n+1)+1) := by
  let g:Matrix (Fin (n+1)) Unit ℚ := Matrix.of fun i _ => if i = Fin.last n then 1 else 0
  have hT:A.StepGen (towerA U n) := submSys fun _ => hU _
  have e₁:towerA U (n+1) = reindexSp (toFunElim8 (n+1)) (dirSp (towerA U n) (U (n+1))) := aEqB fun y => by
    rw [iffEquiv, iffSub, dirIffInl, iffEquiv, Fin.forall_fin_succ']; rfl
  have e₂:(row r (n+1)).submatrix id (toFunElim8 (n+1)) = fromCols (row r n) (x • (row r n*g)) := by
    ext k (i | i) <;> simp [row, toFunElim8, g, hr, Matrix.mul_apply]
  have hg:StepLog2 g 1 := fun k i => by simp only [g, of_apply]; split_ifs <;> simp
  have le:(U (n+1)).map g ≤ towerA U n := by
    rintro _ ⟨u, hu, rfl⟩
    refine iffEquiv.2 fun j => ?_
    by_cases h:j = Fin.last n
    · have:(fun _:Unit => arAct A.M.W g u j) = u := by ext; simp [arEqSum, g, h]
      rw [this, h]
      exact anti n.le_succ hu
    · have:(fun _:Unit => arAct A.M.W g u j) = 0 := by ext; simp [arEqSum, g, h]
      rw [this]
      exact (U j).1.zero_mem
  have := fromLeLog2 d hT (hU (n+1)) (row r n) hg le hx
  rwa [Fintype.card_fin, Fintype.card_unit, ← e₂, ← submatId18 d _ (smsSubmodules hT (hU _)), ← e₁] at this
/-- 归纳时用对数控制d.ratDefect -/
theorem towerLeLog (hU: ∀ i, A.StepGen (U i)) (anti:Antitone U) (hr₀:r 0 ≠ 0) (hr: ∀ i, r (i+1) = x*r i)
    (hx:1 ≤ |x|) (n:ℕ):d.ratDefect (towerA U n) (row r n) ≤ FMS.rank (U 0)*Real.log |(r 0:ℝ)| +
      (∑ i ∈ Finset.range n, FMS.rank (U (i+1)))*Real.log |(x:ℝ)| + n*(4*lamBinEnt (2*n+1)) := by
  induction n with
  | zero => simp [towerEqLog d (hU 0) hr₀]
  | succ n ih =>
    have step := towerBd12 d hU anti hr hx n
    have mono := mul_le_mul_of_nonneg_left (monotone4 (show 2*n+1 ≤ 2*(n+1)+1 by omega)) n.cast_nonneg
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith
/-- 将有限和化为R+z.mom1 -/
theorem rangeEqAdd {z:A.M.F} {R:ℕ} (hz:BinFm.IntStep z R) :
    ∑ i ∈ Finset.range (2*R), FMS.rank (z.step (((i+1:ℕ):ℝ)-R)) = R+z.mom1 := by
  have high: ∀ a > (R:ℝ), z.step a = ⊥ := fun a ha => by
    have:(R:ℤ)+1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    rw [hz.1 a, ← le_bot_iff, ← hz.2.2]
    exact z.anti (by exact_mod_cast this)
  have cardBd2 := L2F.mat60 R.cast_nonneg hz.2.1 high (L2F.const 1)
  have msLeVolume := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := 2*R)
    (a := fun k => (k:ℝ)-R) (f := fun a => cPair (L2F.ofLatEl (z.step a)) (L2F.const 1))
    fun k _ => L2F.intervalGtMat _ _ _ _
  have iteratedPreimage: ∀ k:ℕ, ∫ a in ((k:ℝ)-R)..((k+1:ℕ)-R), cPair (L2F.ofLatEl (z.step a)) (L2F.const 1) =
      FMS.rank (z.step (((k+1:ℕ):ℝ)-R)) := fun k => by
    rw [intervalIntegral.integral_of_le (by push_cast; linarith),
      setIntegral_congr_fun (g := fun _ => FMS.rank (z.step (((k+1:ℕ):ℝ)-R))) measurableSet_Ioc]
    · simp
    · intro a ha
      have: ⌈a⌉ = (k+1:ℕ)-R := Int.ceil_eq_iff.2 (by push_cast at ha ⊢; exact ⟨by linarith [ha.1], ha.2⟩)
      simp only [matE _ (L2F.const 1), L2F.matEqMul, L2F.matIdEq, one_mul]
      rw [hz.1 a, this, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, FMS.subCardEq]
  have mass:totalRank (A.M.Sub Unit) = 1 := A.mass
  simp only [iteratedPreimage] at msLeVolume
  rw [matE, L2F.matEqMul, L2F.cardEqC, mass] at cardBd2
  rw [msLeVolume, Nat.cast_zero, zero_sub, Nat.cast_mul, Nat.cast_two, two_mul, add_sub_cancel_right]
  linarith
/-- 用对数控制积 -/
theorem logBd9 (R:ℕ):(2*R:ℕ)*(4*lamBinEnt (2*(2*R)+1)) ≤ 160*(R:ℝ)^2*Real.log (2*R) := by
  rcases R.eq_zero_or_pos with rfl | hR
  · simp
  have h:(1:ℝ) ≤ R := by exact_mod_cast hR
  have h₁:Real.log (2*(4*R+1)) ≤ 4*Real.log (2*R) := by
    have:(R:ℝ) ≤ R^4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2*(4*R+1)) ≤ Real.log ((2*R)^4) := Real.log_le_log (by positivity) (by linarith)
      _ = 4*Real.log (2*R) := by rw [Real.log_pow]; norm_num
  have h₂:0 ≤ Real.log (2*R) := Real.log_nonneg (by linarith)
  have h₃:lamBinEnt (2*(2*R)+1) ≤ 5*R*(4*Real.log (2*R)) := by
    have:((2*(2*R)+1:ℕ):ℝ) = 4*R+1 := by push_cast; ring
    rw [lamBinEnt, this]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  push_cast
  nlinarith
/-- 用对数控制d.ratDefect -/
theorem oneLeLog4 {z:A.M.F} {R:ℕ} (hfin:A.IsFinGenerated z) (hz:BinFm.IntStep z R) (hx:1 ≤ |x|) :
    d.ratDefect (sub37 z R) (mat110 x R) ≤ z.mom1*Real.log |(x:ℝ)| + 160*R^2*Real.log (2*R) := by
  have hx₀:x ≠ 0 := by rintro rfl; norm_num at hx
  have := towerLeLog d (U := fun i => z.step ((i:ℝ)-R)) (r := fun i => x^((i:ℤ)-R))
    (fun _ => hfin.2 _) (fun i j h => z.anti (sub_le_sub_right (Nat.cast_le.2 h) _)) (zpow_ne_zero _ hx₀)
    (fun i => by rw [Nat.cast_succ, add_sub_right_comm, zpow_add_one₀ hx₀, mul_comm]) hx (2*R)
  have mass:FMS.rank (⊤ : A.M.Sub Unit) = 1 := A.mass
  have powLeAdd := logBd9 R
  simp only [Nat.cast_zero, zero_sub, hz.2.1, mass, rangeEqAdd hz, Rat.cast_zpow, abs_zpow, Real.log_zpow,
    Int.cast_neg, Int.cast_natCast] at this
  change d.ratDefect (sub37 z R) (mat110 x R) ≤ _ at this
  linarith
/-- 用外延性证映射为顶元 -/
theorem subEqTop13 {z:A.M.F} {R:ℕ} (hz:BinFm.IntStep z R) (hx:x ≠ 0) :
    ((sub37 z R).map (mat110 x R):A.M.Sub Unit) = ⊤ := by
  refine top_le_iff.1 fun y _ => ⟨Pi.single 0 (x^(R:ℤ) • y ()), iffEquiv.2 fun j => ?_, ?_⟩
  · by_cases h:j = 0
    · simp only [h, Fin.val_zero, Nat.cast_zero, zero_sub, hz.2.1]
      exact xMemSub _
    · rw [Pi.single_eq_of_ne h]
      exact Submodule.zero_mem _
  · ext k
    rw [arEqSum, Finset.sum_eq_single 0 (fun j _ h => by rw [Pi.single_eq_of_ne h, smul_zero]) (by simp)]
    simp [mat110, smul_smul, hx]
end FromSum
end APF
end
end

/- P.M06565 -/
section
open scoped BigOperators ENNReal
noncomputable section
namespace APF
namespace FromSum
open AGG SMS.Sub Matrix
variable {A:AGG} (d:ArakDeg A) {ι ι' κ:Type} [Fintype ι] [Fintype ι'] [Fintype κ]
  {S₀:A.M.Sub ι} {S':A.M.Sub ι'} {t:Matrix Unit ι ℚ} {U U':A.M.Sub Unit}
/-- 取逆像保持A.StepGen -/
theorem comapSubm10 (h₀:A.StepGen S₀) (hU:A.StepGen U):A.StepGen (S₀ ⊓ U.comap t) := smsInf h₀ (comapSmSub t hU)
/-- 改写得(S₀⊓U.comap t).map t=U -/
theorem comapEqU (ht:(S₀.map t:A.M.Sub Unit) = ⊤) (U:A.M.Sub Unit):(S₀ ⊓ U.comap t).map t = U := by
  rw [comapSm2, ht, top_inf_eq]
/-- 用基数控制两项之差 -/
theorem matLeCard2 (h₀:A.StepGen S₀) (ht:(S₀.map t:A.M.Sub Unit) = ⊤) (hU:A.StepGen U) {q:ℚ} (hq:0 < q)
    (hn:StepLog2 t q): |d.suppGtLog S₀ t U-(d.ratDefect S₀ t-d.ratDefect (dirSp S₀ U) (fromCols t (q • 1)) +
      FMS.rank U*Real.log q)| ≤ 3*lamBinEnt (2*Fintype.card ι+1) := by
  classical
  set K := dirSp S₀ U ⊓ SMS.Sub.comap (fromCols t (q • (1:Matrix Unit Unit ℚ))) ⊥ with hLog4
  have hK:A.StepGen K := smsSub6 (smsSubmodules h₀ hU) _
  have hq':(0:ℝ) < q := Rat.cast_pos.2 hq
  have hIff_2: ∀ {x}, x ∈ K.1 ↔ ((fun i => x (.inl i)) ∈ S₀.1 ∧ (fun k => x (.inr k)) ∈ U.1) ∧
      arAct A.M.W t (fun i => x (.inl i)) = -q • fun k => x (.inr k) := by
    intro x
    simp only [hLog4, iffIff, dirIffInl, sysActIff, subIff3, arAct6, actE, arEqEval, neg_smul,
      eq_neg_iff_add_eq_zero]
  have fst:K.map (fromCols (1:Matrix ι ι ℚ) (0:Matrix ι Unit ℚ)) ≤ S₀ ⊓ U.comap t := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨⟨ha, hu⟩, e⟩ := hIff_2.1 hx
    rw [arAct6, arEqEval, arEqZero, add_zero]
    exact ⟨ha, sysActIff.2 (e ▸ U.1.smul_mem _ hu)⟩
  have graph:(S₀ ⊓ U.comap t).map (fromRows (1:Matrix ι ι ℚ) ((-q)⁻¹ • t)) ≤ K := by
    rintro _ ⟨a, ha, rfl⟩
    rw [arEqElim, arEqEval, actE]
    refine hIff_2.2 ⟨⟨ha.1, U.1.smul_mem _ ha.2⟩, ?_⟩
    exact (smul_inv_smul₀ (neg_ne_zero.2 hq.ne') (arAct A.M.W t a)).symm
  have e₁:fromCols t (0:Matrix Unit Unit ℚ) = t*fromCols (1:Matrix ι ι ℚ) (0:Matrix ι Unit ℚ) := by
    rw [mul_fromCols, Matrix.mul_one, Matrix.mul_zero]
  have e₂:t = fromCols t (0:Matrix Unit Unit ℚ)*fromRows (1:Matrix ι ι ℚ) ((-q)⁻¹ • t) := by
    rw [fromCols_mul_fromRows, Matrix.mul_one, Matrix.zero_mul, add_zero]
  have image:K.map (fromCols t (0:Matrix Unit Unit ℚ)) = (S₀ ⊓ U.comap t).map t := by
    refine le_antisymm ?_ ?_
    · rw [e₁, ← SMS.Sub.hIdL]; exact monoE t fst
    · exact (congrArg (SMS.Sub.map · _) e₂).trans_le ((SMS.Sub.hIdL _ _ _).symm.trans_le (monoE _ graph))
  have up := optionLeftEqZero d (comapSubm10 h₀ hU) hK one_pos
    (show StepLog2 (fromCols (1:Matrix ι ι ℚ) (0:Matrix ι Unit ℚ)) 1 by
      rintro k (i | i)
      exacts [mat246 k i, mat303 k i])
    fst (by rw [← e₁, sub_self, comapEqTop]; exact le_top) image
  have down := optionLeftEqZero d hK (comapSubm10 h₀ hU) one_pos
    (show StepLog2 (fromRows (1:Matrix ι ι ℚ) ((-q)⁻¹ • t)) 1 by
      rintro (k | k) i
      · exact mat246 k i
      · refine fromColsA (matApply hn _) (le_of_eq ?_) k i
        rw [Rat.cast_inv, abs_inv, Rat.cast_neg, abs_neg, abs_of_pos hq', inv_mul_cancel₀ hq'.ne'])
    graph (by rw [← e₂, sub_self, comapEqTop]; exact le_top) image.symm
  have agree:K ≤ SMS.Sub.comap (fromCols t 0-(-q) • fromCols (0:Matrix Unit ι ℚ) 1) ⊥ := fun x hx => by
    rw [sysActIff, subIff3, arAct8, actE, arAct6, arAct6, arEqZero, arEqZero, arEqEval, add_zero,
      zero_add, (hIff_2.1 hx).2, sub_self]
  have snd:K.map (fromCols (0:Matrix Unit ι ℚ) 1) = U := by
    rw [← smulSmulEq (neg_ne_zero.2 hq.ne').isUnit, ← comapEqU ht U, ← image]
    refine aEqB fun y => exists_congr fun x => and_congr_right fun hx => ?_
    have := subIff3.1 (sysActIff.1 (agree hx))
    rw [arAct8, sub_eq_zero] at this
    rw [this]
  have scale := d.huSubmSysEq hK agree
  have plus := d.matEqSubmSys h₀ hU t (q • 1) (ht ▸ le_top)
  rw [d.add31 hK _ (neg_ne_zero.2 hq.ne'), snd, Rat.cast_neg, abs_neg, abs_of_pos hq'] at scale
  rw [Real.log_one, mul_zero, add_zero, Fintype.card_sum, Fintype.card_unit] at up down
  rw [← add_assoc, ← two_mul] at up
  rw [add_right_comm (Fintype.card ι), ← two_mul] at down
  rw [ArakDeg.suppGtLog, abs_le, plus]
  constructor <;> linarith
/-- 用基数控制d.ratDefect -/
theorem addBd92 (h₀:A.StepGen S₀) (hS':A.StepGen S') {t':Matrix Unit ι' ℚ} {g:Matrix ι ι' ℚ} {q:ℚ} (hq:q ≠ 0)
    (hg:StepLog2 g 1) (h₁:(S'.map g:A.M.Sub ι) ≤ S₀) (h₂:S' ≤ SMS.Sub.comap (t'-q • (t*g)) ⊥) :
    d.ratDefect S' t' ≤ d.suppGtLog S₀ t (S'.map t')+FMS.rank (M := A.M) (S'.map t')*Real.log |(q:ℝ)| +
      3*lamBinEnt (Fintype.card ι+Fintype.card ι') := by
  have image:(S'.map g).map t = S'.map t' := by
    rw [SMS.Sub.hIdL, ← smulSmulEq hq.isUnit]
    refine aEqB fun y => exists_congr fun x => and_congr_right fun hx => ?_
    have := subIff3.1 (sysActIff.1 (h₂ hx))
    rw [arAct8, sub_eq_zero] at this
    rw [this]
  have le:S'.map g ≤ S₀ ⊓ (S'.map t').comap t := le_inf h₁ (comapSmIff3.1 image.le)
  have image':(S₀ ⊓ (S'.map t').comap t).map t = S'.map t' :=
    le_antisymm (comapSmIff3.2 inf_le_right) (image.ge.trans (monoE t le))
  have hX := comapSubm10 (t := t) h₀ (sub16 t' hS')
  have := optionLeftEqZero d hX hS' (t := q • t) (t' := t') one_pos hg le (by rwa [Matrix.smul_mul])
    (by rw [smulSmulEq hq.isUnit, image'])
  rwa [d.add31 hX t hq, image', Real.log_one, mul_zero, add_zero] at this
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
section
namespace ArakDeg
end ArakDeg
open APF.ArakDeg
open AGG
variable {A:AGG} (d:ArakDeg A) {ι ι' κ κ':Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  {S:A.M.Sub ι} {S':A.M.Sub ι'}
/-- 用基数控制d.ratDefect -/
theorem ArakDeg.optionLeftEqZero (hS:A.StepGen S) (hS':A.StepGen S') {t:Matrix κ ι ℚ} {t':Matrix κ ι' ℚ} {g:Matrix ι ι' ℚ} {N:ℝ}
    (hN:0 < N) (hg:StepLog2 g N) (h₁:(S'.map g:A.M.Sub ι) ≤ S) (h₂:S' ≤ SMS.Sub.comap (t'-t*g) ⊥)
    (h₃:(S'.map t':A.M.Sub κ) = S.map t) :
    d.ratDefect S' t' ≤ d.ratDefect S t+FMS.rank (M := A.M) (S.map t)*Real.log N +
      3*lamBinEnt (Fintype.card ι+Fintype.card ι') :=
  FromSum.optionLeftEqZero d hS hS' hN hg h₁ h₂ h₃
/-- ratDefect保持加法 -/
theorem ArakDeg.mat171 [DecidableEq ι] (hS:A.StepGen S) (hS':A.StepGen S') (t:Matrix κ ι ℚ) (t':Matrix κ ι' ℚ)
    {x:ℚ} (hx:x ≠ 0) :
    d.ratDefect (dirSp S S') (Matrix.fromCols t (x • t')) +
        d.ratDefect (dirSp S S' ⊓ SMS.Sub.comap (Matrix.fromCols t (x • t')) ⊥)
          (Matrix.fromCols (1:Matrix ι ι ℚ) (0:Matrix ι ι' ℚ)) =
      d.ratDefect (dirSp S S') (Matrix.fromCols t t') +
        d.ratDefect (dirSp S S' ⊓ SMS.Sub.comap (Matrix.fromCols t t') ⊥)
          (Matrix.fromCols (1:Matrix ι ι ℚ) (0:Matrix ι ι' ℚ)) +
        FMS.rank (M := A.M) (S'.map t')*Real.log |(x:ℝ)| :=
  FromSum.mat171 d hS hS' t t' hx
/-- 用基数控制d.ratDefect -/
theorem ArakDeg.matLeCard [DecidableEq ι] {X:A.M.Sub (ι ⊕ ι')} (hX:A.StepGen X) :
    d.ratDefect X (Matrix.fromCols (1:Matrix ι ι ℚ) (0:Matrix ι ι' ℚ)) ≤ lamBinEnt (Fintype.card ι+Fintype.card ι') :=
  FromSum.matLeCard d hX
variable {S₀:A.M.Sub ι} {t:Matrix Unit ι ℚ} {U U':A.M.Sub Unit}
/-- 用基数控制两项之差 -/
theorem ArakDeg.matLeCard2 (h₀:A.StepGen S₀) (ht:(S₀.map t:A.M.Sub Unit) = ⊤) (hU:A.StepGen U) {q:ℚ} (hq:0 < q)
    (hn:StepLog2 t q): |d.suppGtLog S₀ t U-(d.ratDefect S₀ t-d.ratDefect (dirSp S₀ U) (Matrix.fromCols t (q • 1)) +
      FMS.rank U*Real.log q)| ≤ 3*lamBinEnt (2*Fintype.card ι+1) :=
  FromSum.matLeCard2 d h₀ ht hU hq hn
/-- 用基数控制d.ratDefect -/
theorem ArakDeg.addBd92 (h₀:A.StepGen S₀) (hS':A.StepGen S') {t':Matrix Unit ι' ℚ} {g:Matrix ι ι' ℚ} {q:ℚ} (hq:q ≠ 0)
    (hg:StepLog2 g 1) (h₁:(S'.map g:A.M.Sub ι) ≤ S₀) (h₂:S' ≤ SMS.Sub.comap (t'-q • (t*g)) ⊥) :
    d.ratDefect S' t' ≤ d.suppGtLog S₀ t (S'.map t')+FMS.rank (M := A.M) (S'.map t')*Real.log |(q:ℝ)| +
      3*lamBinEnt (Fintype.card ι+Fintype.card ι') :=
  FromSum.addBd92 d h₀ hS' hq hg h₁ h₂
/-- 推出A.StepGen (sub37 z R) -/
theorem AGG.rootSub {z:A.M.F} (hz:A.IsFinGenerated z) (R:ℕ):A.StepGen (sub37 z R) :=
  submSys fun _ => hz.2 _
/-- 算术度数中映射为顶元 -/
theorem AGG.subEqTop13 {z:A.M.F} {R:ℕ} (hz:BinFm.IntStep z R) {x:ℚ} (hx:x ≠ 0) :
    ((sub37 z R).map (mat110 x R):A.M.Sub Unit) = ⊤ :=
  FromSum.subEqTop13 hz hx
end
end APF
end
end

/- P.M30786 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.WordComm
open AGG
variable {A:AGG}
/-- 要求存在μ满足各项条件 -/
def DependsMes (u:depSR A) (h:ℝ):Prop :=
  ∃ (μ:Type) (_:Fintype μ) (U:μ → A.M.Sub Unit) (hU: ∀ j, U j ∈ A.stepSubsps),
    idlInc (BinFm.piSp U) (submSys fun j => smsGen (hU j)) = u ∧ ∑ j, Real.binEntropy (FMS.rank (U j)) = h
/-- (0:depSR A) 0满足DependsMes -/
theorem DependsMes.aevalIff:DependsMes (0:depSR A) 0 :=
  ⟨Empty, inferInstance, Empty.elim, fun j => j.elim, idealIncEqZero _, by simp⟩
/-- 构造DependsMes所需见证 -/
theorem DependsMes.polyE2 {U:A.M.Sub Unit} (hU:U ∈ A.stepSubsps) :
    DependsMes (idlInc U (smsGen hU)) (Real.binEntropy (FMS.rank U)) :=
  ⟨Unit, inferInstance, fun _ => U, fun _ => hU, clsE (uId U) _ _, by simp⟩
/-- 按定义得DependsMes (u+u') (h+h') -/
theorem DependsMes.add {u u':depSR A} {h h':ℝ} (hu:DependsMes u h) (hu':DependsMes u' h'):DependsMes (u+u') (h+h') := by
  obtain ⟨μ, _, U, hU, rfl, rfl⟩ := hu
  obtain ⟨μ', _, U', hU', rfl, rfl⟩ := hu'
  exact ⟨μ ⊕ μ', inferInstance, Sum.elim U U', Sum.rec hU hU', clsE (elim5 U U') _ _,
    Fintype.sum_sum_type _⟩
/-- 对n归纳得DependsMes (n•u) (n*h) -/
theorem DependsMes.valLeSz {u:depSR A} {h:ℝ} (hu:DependsMes u h) (n:ℕ):DependsMes (n • u) (n*h) := by
  induction n with
  | zero => simpa using DependsMes.aevalIff
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add hu
/-- 对t归纳得v≤h -/
theorem sm28.vLeH2 {a b u t:depSR A} {v h:ℝ} (hopAux:sm28 a b v) (hu:DependsMes u h) (e:b+u = a+t):v ≤ h := by
  obtain ⟨p, rfl, rfl, hvAux⟩ := hopAux
  obtain ⟨μ, _, U, hU, rfl, rfl⟩ := hu
  induction t using depSR.adjTop with | _ θ T hT
  obtain ⟨f, hf⟩ := idealIffLow.1 e
  have hb (k i) (h:p.g k i ≠ 0):Real.log |(p.g k i:ℝ)| ≤ Real.log p.R := by
    refine Real.log_le_log (abs_pos.2 (by exact_mod_cast h)) ?_
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast p.bound k i
  have h := SubWordWord.mvPNonpos ⟨p.S, p.word, p.g, p.inj, Real.log p.R, hb, U, hU, T, f, hf⟩
  change p.val-_ ≤ 0 at h
  linarith
/-- 对n归纳得n•x+c=n•y+c -/
theorem add370 {M:Type*} [AddCommMonoid M] {x y c:M} (e:x+c = y+c) (n:ℕ) :
    n • x+c = n • y+c := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, succ_nsmul, add_assoc, e, add_left_comm, ih, add_left_comm, add_assoc]
/-- 反证得v≤h -/
theorem sm28.vLeH {a b u t c:depSR A} {v h:ℝ} (hopAux:sm28 a b v) (hu:DependsMes u h)
    (e:b+u+c = a+t+c):v ≤ h := by
  obtain ⟨w, hw⟩ := sm28.reflA c
  have key (n:ℕ):n*v+w ≤ n*h := by
    refine ((hopAux.valLeSz n).add hw).vLeH2 (t := n • t) (hu.valLeSz n) ?_
    have h₁ := add370 e n
    rw [nsmul_add, nsmul_add] at h₁
    rw [add_right_comm, h₁, add_right_comm]
  by_contra hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (-w/(v-h))
  rw [div_lt_iff₀ (by linarith)] at hn
  linarith [key n]
/-- 定义smCompletion -/
abbrev smCompletion (A:AGG):Type 1 := Algebra.GrothendieckAddGroup (depSR A)
/-- 构造和grA -/
abbrev grA:depSR A →+ smCompletion A := Algebra.GrothendieckAddGroup.of
/-- 改写得grA a=grA b↔∃c,a+c=b+c -/
theorem addIff19 {a b:depSR A}:grA a = grA b ↔ ∃ c, a+c = b+c := by
  have h := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (depSR A))).eq_iff_exists (x := a) (y := b)
  refine h.trans ⟨fun ⟨c, e⟩ => ⟨c, ?_⟩, fun ⟨c, e⟩ => ⟨⟨c, trivial⟩, ?_⟩⟩
  · rwa [add_comm a, add_comm b]
  · rwa [add_comm a, add_comm b] at e
/-- 要求存在a满足有界条件 -/
def Sm48 (x:smCompletion A) (γ:ℝ):Prop :=
  ∃ a b u t v h, sm28 a b v ∧ DependsMes u h ∧ x = grA b+grA u-(grA a+grA t) ∧ γ ≤ v-h
/-- 构造Sm48所需见证 -/
theorem Sm48.aevalIff:Sm48 (0:smCompletion A) 0 := ⟨0, 0, 0, 0, 0, 0, .aevalIff, .aevalIff, by simp, by simp⟩
/-- 线性组合得Sm48 (x+y) (γ+δ) -/
theorem Sm48.add {x y:smCompletion A} {γ δ:ℝ} (hx:Sm48 x γ) (hy:Sm48 y δ):Sm48 (x+y) (γ+δ) := by
  obtain ⟨a, b, u, t, v, h, h₁, h₂, rfl, h₃⟩ := hx
  obtain ⟨a', b', u', t', v', h', h₁', h₂', rfl, h₃'⟩ := hy
  refine ⟨_, _, _, t+t', _, _, h₁.add h₁', h₂.add h₂', ?_, by linarith⟩
  simp only [map_add]
  abel
/-- 对n归纳得Sm48 (n•x) (n*γ) -/
theorem Sm48.valLeSz {x:smCompletion A} {γ:ℝ} (hx:Sm48 x γ) (n:ℕ):Sm48 (n • x) (n*γ) := by
  induction n with
  | zero => simpa using Sm48.aevalIff
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add hx
/-- 化简得Sm48 (grA b-grA a) v -/
theorem Sm48.optionLeftEqEval3 {a b:depSR A} {v:ℝ} (h:sm28 a b v):Sm48 (grA b-grA a) v :=
  ⟨a, b, 0, 0, v, 0, h, .aevalIff, by simp, by simp⟩
/-- 化简得Sm48 (grA u) (-h) -/
theorem Sm48.indepFunGt {u:depSR A} {h:ℝ} (hu:DependsMes u h):Sm48 (grA u) (-h) :=
  ⟨0, 0, u, 0, 0, h, .aevalIff, hu, by simp, by simp⟩
/-- 化简得Sm48 (-grA t) 0 -/
theorem Sm48.exAlgClos (t:depSR A):Sm48 (-grA t) 0 := ⟨0, 0, 0, t, 0, 0, .aevalIff, .aevalIff, by simp, by simp⟩
/-- 改写证线性组合得γ≤0 -/
theorem Sm48.eNonpos {γ:ℝ} (h:Sm48 (0:smCompletion A) γ):γ ≤ 0 := by
  obtain ⟨a, b, u, t, v, h, h₁, h₂, e, h₃⟩ := h
  rw [eq_comm, sub_eq_zero, ← map_add, ← map_add, addIff19] at e
  obtain ⟨c, e⟩ := e
  linarith [h₁.vLeH h₂ e]
end APF.WordComm
end
end

/- P.M65603 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.WordComm
open AGG
variable {A:AGG}
/-- 取mvPE为Finsupp.single a 1 -/
abbrev mvPE (a:depSR A):depSR A →₀ ℤ := Finsupp.single a 1
/-- 规定SSRNegCases的归纳类型 -/
inductive SSRNegCases (A:AGG):(depSR A →₀ ℤ) → ℝ → Prop
  | neg (t:depSR A):SSRNegCases A (-mvPE t) 0
  | step {U:A.M.Sub Unit} (hU:U ∈ A.stepSubsps) :
      SSRNegCases A (mvPE (idlInc U (smsGen hU))) (-Real.binEntropy (FMS.rank U))
  | add (a b:depSR A):SSRNegCases A (mvPE (a+b)-(mvPE a+mvPE b)) 0
  | sub (a b:depSR A):SSRNegCases A (mvPE a+mvPE b-mvPE (a+b)) 0
  | evalNe {ι κ:Type} [Fintype ι] [Fintype κ] {g:Matrix κ ι ℤ} (hg:Function.Injective g.mulVec)
      {S:A.M.Sub ι} (h:A.StepGen S):SSRNegCases A (mvPE (idlInc (ratIm g S) (sub16 _ h))-mvPE (idlInc S h))
        (A.globalDefect g S-FMS.rank S*Real.log (maxAbs g)-logCost g)
  | cut {ι κ:Type} [Fintype ι] [Fintype κ] {S:A.M.Sub (ι ⊕ κ)} (h:A.StepGen S) :
      SSRNegCases A (mvPE (idlInc (flat S) (comapSmSub _ h))+mvPE (idlInc (firstProj S) (sub16 _ h))-mvPE (idlInc S h))
        (A.globalDefect (projLeftMat ι κ) S-Fintype.card (ι ⊕ κ)*Real.log 2)
/-- 按定义证app属于A.stepSubsps -/
theorem actMem2 (g:renamingGroup MAI) {U:A.M.Sub Unit} (hU:U ∈ A.stepSubsps):(A.act.hom g).app Unit U ∈ A.stepSubsps := by
  obtain ⟨x, a, hx, rfl⟩ := hU
  exact ⟨x.move g.1, a, hx.move g.2, A.act_step_eq_step_move g x a hx⟩
/-- 通过addMonoidHom构造move -/
def move (g:renamingGroup MAI):(depSR A →₀ ℤ) →+ (depSR A →₀ ℤ) := Finsupp.mapDomain.addMonoidHom (g • ·)
/-- 推出move g (mvPE a)=mvPE (g•a) -/
theorem move35 (g:renamingGroup MAI) (a:depSR A):move g (mvPE a) = mvPE (g • a) := Finsupp.mapDomain_single
/-- 化简得SSRNegCases A (move g c) γ -/
theorem SSRNegCases.move (g:renamingGroup MAI) {c:depSR A →₀ ℤ} {γ:ℝ} (h:SSRNegCases A c γ):SSRNegCases A (move g c) γ := by
  cases h with
  | neg t => simpa only [map_neg, move35] using SSRNegCases.neg (g • t)
  | step hU => simpa only [move35, idealInc10, A.rank_act] using SSRNegCases.step (actMem2 g hU)
  | add a b => simpa only [map_sub, map_add, move35, depSR.add184] using SSRNegCases.add (g • a) (g • b)
  | sub a b => simpa only [map_sub, map_add, move35, depSR.add184] using SSRNegCases.sub (g • a) (g • b)
  | evalNe hg h =>
    simpa only [map_sub, move35, idealInc10, SMS.Hom.app_map, actE3, A.rank_act] using SSRNegCases.evalNe hg (actApp g h)
  | cut h =>
    simpa only [map_sub, map_add, move35, idealInc10, SMS.Hom.app_map, SMS.Hom.app_comap, actE3]
      using SSRNegCases.cut (actApp g h)
/-- 按条件筛出ElimRow -/
def ElimRow (A:AGG):Type 1 := {r:(depSR A →₀ ℤ) × ℝ // SSRNegCases A r.1 r.2}
/-- 实现SMul实例 -/
instance:SMul (renamingGroup MAI) (ElimRow A) := ⟨fun g r => ⟨(move g r.1.1, r.1.2), r.2.move g⟩⟩
/-- 化简得move 1 c=c -/
theorem tag3 (c:depSR A →₀ ℤ):move 1 c = c := by
  simp only [move, one_smul]
  exact Finsupp.mapDomain_id
/-- 推出move (g*h) c=move g (move h c) -/
theorem move_mul (g h:renamingGroup MAI) (c:depSR A →₀ ℤ):move (g*h) c = move g (move h c) := by
  simp only [move, mul_smul]
  exact Finsupp.mapDomain_comp (f := (h • ·)) (g := (g • ·))
/-- 实现MulAction实例 -/
instance:MulAction (renamingGroup MAI) (ElimRow A) where
  one_smul _ := Subtype.ext (Prod.ext (tag3 _) rfl)
  mul_smul g h _ := Subtype.ext (Prod.ext (move_mul g h _) rfl)
/-- 由toAddMonoidHom构造和 -/
def tosubmCompletion:(depSR A →₀ ℤ) →+ smCompletion A := (Finsupp.linearCombination ℤ grA).toAddMonoidHom
/-- 推出tosubmCompletion (mvPE a)=grA a -/
theorem finsuppLinSingleEq (a:depSR A):tosubmCompletion (mvPE a) = grA a := (Finsupp.linearCombination_single ℤ 1 a).trans (one_smul _ _)
/-- 化简得Sm48 (tosubmCompletion c) γ -/
theorem SSRNegCases.negNeg {c:depSR A →₀ ℤ} {γ:ℝ} (h:SSRNegCases A c γ):Sm48 (tosubmCompletion c) γ := by
  cases h with
  | neg t => simpa only [map_neg, finsuppLinSingleEq] using Sm48.exAlgClos t
  | step hU => simpa only [finsuppLinSingleEq] using Sm48.indepFunGt (.polyE2 hU)
  | add a b => simpa only [map_sub, map_add, finsuppLinSingleEq, sub_self] using Sm48.aevalIff
  | sub a b => simpa only [map_sub, map_add, finsuppLinSingleEq, sub_self] using Sm48.aevalIff
  | evalNe hg h => simpa only [map_sub, finsuppLinSingleEq] using Sm48.optionLeftEqEval3 (.evalNe hg h)
  | cut h => simpa only [map_sub, map_add, finsuppLinSingleEq] using Sm48.optionLeftEqEval3 (.evRange h)
/-- 取mat74为r.1.1 -/
def mat74 (r:ElimRow A):depSR A →₀ ℤ := r.1.1
/-- 证明gramEqDet保持加法 -/
theorem add7 (n n':ElimRow A →₀ ℕ):AddNsmulMem.gramEqDet mat74 (n+n') = AddNsmulMem.gramEqDet mat74 n+AddNsmulMem.gramEqDet mat74 n' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _
/-- 将gramEqDet值化为k•mat74 r -/
theorem finsupp3 (r:ElimRow A) (k:ℕ):AddNsmulMem.gramEqDet mat74 (Finsupp.single r k) = k • mat74 r :=
  Finsupp.sum_single_index (zero_smul _ _)
/-- 用add推出Sm48 -/
theorem matGtMul3 (n:ElimRow A →₀ ℕ):Sm48 (tosubmCompletion (AddNsmulMem.gramEqDet mat74 n)) (n.sum fun r k => (k:ℝ)*r.1.2) := by
  induction n using Finsupp.induction_linear with
  | zero => simpa [AddNsmulMem.gramEqDet] using Sm48.aevalIff
  | add n n' h h' =>
    rw [add7, map_add, Finsupp.sum_add_index' (by simp) (by simp [add_mul])]
    exact h.add h'
  | single r k =>
    rw [finsupp3, map_nsmul, Finsupp.sum_single_index (by simp)]
    exact r.2.negNeg.valLeSz k
/-- 要求存在n实现gramEqDet等式 -/
def Mat64 (c:depSR A →₀ ℤ):Prop := ∃ n, AddNsmulMem.gramEqDet mat74 n = c
/-- 子模系中有Mat64 c -/
theorem SSRNegCases.mat46 {c:depSR A →₀ ℤ} {γ:ℝ} (h:SSRNegCases A c γ):Mat64 c :=
  ⟨Finsupp.single ⟨(c, γ), h⟩ 1, (finsupp3 _ _).trans (one_smul _ _)⟩
/-- 按定义得Mat64 (c+c') -/
theorem Mat64.add {c c':depSR A →₀ ℤ} (h:Mat64 c) (h':Mat64 c'):Mat64 (c+c') := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨n', rfl⟩ := h'
  exact ⟨n+n', add7 n n'⟩
/-- 对a归纳得Mat64 (mvPE a) -/
theorem matH57 (a:depSR A):Mat64 (mvPE a) := by
  induction a using depSR.adjTop with | _ ι S h
  refine clSub (P := fun ι _ S => ∀ h:A.StepGen S, Mat64 (mvPE (idlInc S h))) ?_ ?_ ?_ ?_ ?_ h h
  · exact fun U hU _ => (SSRNegCases.step hU).mat46
  · intro ι κ _ _ S S' h h' ih ih' _
    have := (SSRNegCases.add (idlInc S h) (idlInc S' h')).mat46.add ((ih h).add (ih' h'))
    rwa [sub_add_cancel] at this
  · intro ι κ _ _ e S h ih _
    rw [idealInc11 e h]
    exact ih h
  · intro ι κ _ _ g S h hg ih _
    have := (SSRNegCases.evalNe hg h).mat46.add (ih h)
    rwa [sub_add_cancel] at this
  · intro ι κ _ _ S h ih
    have := (SSRNegCases.cut h).mat46.add (ih h)
    rw [sub_add_cancel] at this
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · have h₁ := this.add (SSRNegCases.neg (idlInc (firstProj S) (sub16 _ h))).mat46
      rwa [add_neg_cancel_right] at h₁
    · have h₁ := this.add (SSRNegCases.neg (idlInc (flat S) (comapSmSub _ h))).mat46
      rwa [add_neg_cancel_comm] at h₁
/-- 化简证使f (g•a)与f a相等 -/
theorem evalE30 (A:AGG): ∃ f:depSR A → ℝ, (∀ (g:renamingGroup MAI) a, f (g • a) = f a) ∧
    ∃ φ:(depSR A →₀ ℤ) →+ ℝ, (∀ a, φ (mvPE a) = f a) ∧ ∀ c γ, SSRNegCases A c γ → γ ≤ φ c := by
  obtain ⟨f, hf, hg⟩ := AddNsmulMem.sum166 (G := renamingGroup MAI) renamingGroup.adjCl2
    (mat74 (A := A)) (fun r => r.1.2)
    (fun g r b => Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ _) (fun _ _ => rfl)
    (fun n hn => Sm48.eNonpos (A := A) (by simpa only [hn, map_zero] using matGtMul3 n))
    matH57 (fun b => (SSRNegCases.neg b).mat46)
  refine ⟨f, hg, (Finsupp.linearCombination ℤ f).toAddMonoidHom, fun a => by simp, fun c γ h => ?_⟩
  simpa [Finsupp.linearCombination_apply, mat74] using hf ⟨(c, γ), h⟩
end APF.WordComm
end
end

/- P.M55384 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 AGG WordComm
/-- 线性组合证ArakDeg A非空 -/
theorem nonempDeg (A:AGG):Nonempty (ArakDeg A) := by
  classical
  obtain ⟨f, hG, φ, hφ, mulLeAdd⟩ := evalE30 A
  refine ⟨{
    deg := fun S => if h:A.StepGen S then f (idlInc S h) else 0
    summable := fun t S h => summRankNe t h
    nonpos := fun S h => ?_
    directSum := fun S S' h h' => ?_
    reindex := fun e S h => ?_
    act := fun g _ _ S h => ?_
    step := fun U hU => ?_
    ratIm := fun g S h hg => ?_
    cut := fun S h => ?_ }⟩
  · have := mulLeAdd _ _ (.neg (idlInc S h))
    rw [map_neg, hφ] at this
    rw [dite_eq_left h]
    linarith
  · have h₁ := mulLeAdd _ _ (.add (idlInc S h) (idlInc S' h'))
    have h₂ := mulLeAdd _ _ (.sub (idlInc S h) (idlInc S' h'))
    simp only [map_sub, map_add, hφ] at h₁ h₂
    rw [dite_eq_left h, dite_eq_left h', dite_eq_left (smsSubmodules h h'), idealInc13 h h']
    linarith
  · rw [dite_eq_left h, dite_eq_left (sub16 _ h), idealInc11 e h]
  · rw [dite_eq_left h, dite_eq_left (actApp g h), ← idealInc10 g h, hG]
  · rw [dite_eq_left (smsGen hU), ← hφ]
    exact mulLeAdd _ _ (.step hU)
  · have := mulLeAdd _ _ (.evalNe hg h)
    rw [map_sub, hφ, hφ] at this
    rw [dite_eq_left h, dite_eq_left (sub16 _ h)]
    linarith
  · have := mulLeAdd _ _ (.cut h)
    rw [map_sub, map_add, hφ, hφ, hφ] at this
    rw [dite_eq_left h, dite_eq_left (sub16 _ h), dite_eq_left (comapSmSub _ h)]
    linarith
end APF
end
end

/- P.M89046 -/
section
open MeasureTheory Filter Topology
open scoped NNReal Pointwise
noncomputable section
namespace APF.ClassWarn
open RMA PathP
variable {N:Type} [CoordAlph N] [DecidableEq N] {I:Finset N} {x y w:PathP N}
omit [DecidableEq N] in
/-- 推出x.restrict I t=x t -/
theorem supEqLeftPosEq (h:x.IsFilOn I) {t:ℝ} (ht:0 < t):x.restrict I t = x t := sup_eq_left.2 (h.pos t ht)
omit [DecidableEq N] in
/-- 改写得x.restrict I t=coordPart I -/
theorem valBdE16 (hx:x.IsNonnegativeFil) {t:ℝ} (ht:t ≤ 0):x.restrict I t = coordPart I := by
  rw [PathP.restrict, hx.2 t ht, bot_sup_eq]
/-- 逐点证交为底元 -/
theorem valEqBot (I:Finset N):coordPart I ⊓ outsidePartL I = ⊥ :=
  le_bot_iff.1 fun _ _ e => funext fun n =>
    if hn:n ∈ I then ElimH.valBdIff.1 e.1 n hn else ElimH.iffElim.1 e.2 n hn
/-- 按条件分段定义evRange -/
abbrev evRange (φ:ℝ → SampPart N):PathP N := fun t => if t ≤ 0 then ⊥ else φ t
omit [DecidableEq N] in
/-- 推出evRange φ t=φ t -/
theorem iteEqRightNotGeEq (φ:ℝ → SampPart N) {t:ℝ} (ht:0 < t):evRange φ t = φ t := ite_eq_right ht.not_ge
/-- 由bot_le推得negEqLeft -/
theorem negEqLeft {φ:ℝ → SampPart N} (mono:Monotone φ) (fin:(Set.range φ).Finite)
    (left: ∀ t, ∃ ε > 0, ∀ s ∈ Set.Ioc (t-ε) t, φ s = φ t) (high: ∃ t, φ t = ⊤)
    (pos: ∀ t, 0 < t → (φ t).IsSuppOn I):(evRange φ).IsNonnegativeFil ∧ (evRange φ).IsFilOn I := by
  have neg: ∀ t ≤ 0, evRange φ t = ⊥ := fun t ht => ite_eq_left ht
  suffices h:(evRange φ).IsFilOn I from ⟨⟨⟨I, h⟩, neg⟩, h⟩
  refine ⟨fun s t hst => ?_, (fin.insert ⊥).subset ?_, fun t => ?_, ⟨0, neg 0 le_rfl⟩, ?_,
    fun t ht => by rw [iteEqRightNotGeEq φ ht]; exact pos t ht, fun t ht => ?_⟩
  · rcases le_or_gt s 0 with hs | hs
    · rw [neg s hs]; exact bot_le
    · rw [iteEqRightNotGeEq φ hs, iteEqRightNotGeEq φ (hs.trans_le hst)]; exact mono hst
  · rintro _ ⟨t, rfl⟩
    rcases le_or_gt t 0 with ht | ht
    · exact Or.inl (neg t ht)
    · exact Or.inr ⟨t, (iteEqRightNotGeEq φ ht).symm⟩
  · rcases le_or_gt t 0 with ht | ht
    · exact ⟨1, one_pos, fun s hs => by rw [neg t ht, neg s (hs.2.trans ht)]⟩
    · obtain ⟨ε, hε, h⟩ := left t
      refine ⟨min ε t, lt_min hε ht, fun s hs => ?_⟩
      have h₁ := min_le_left ε t
      have h₂ := min_le_right ε t
      rw [iteEqRightNotGeEq φ ht, iteEqRightNotGeEq φ (by linarith [hs.1]), h s ⟨by linarith [hs.1], hs.2⟩]
  · obtain ⟨t, ht⟩ := high
    refine ⟨max t 1, ?_⟩
    rw [iteEqRightNotGeEq φ (lt_max_of_lt_right one_pos)]
    exact top_le_iff.1 (ht.ge.trans (mono (le_max_left _ _)))
  · rw [PathP.restrict, neg t ht, bot_sup_eq, valEqBot]
/-- 用条件集定义evalEqZero3 -/
def evalEqZero3 (I:Finset N) (x:PathP N) (r:ℝ):Set ℝ := {t | 0 < t ∧ r ≤ partEnt I (x t)}
/-- 反证得t≤T -/
theorem tBd6 (h:Monotone x) {T:ℝ} (hT:x T = ⊤) {r:ℝ} (hr:0 < r) {t:ℝ}
    (ht:t ∈ evalEqZero3 I x r):t ≤ T := by
  by_contra hlt
  have:x t = ⊤ := top_le_iff.1 (hT.ge.trans (h (not_le.1 hlt).le))
  have h₂ := ht.2
  rw [this, topEqZero2] at h₂
  exact absurd hr h₂.not_gt
/-- 由单调性证evalEqZero3上有界 -/
theorem bddAboveA (h:x.IsFilOn I) {r:ℝ} (hr:0 < r):BddAbove (evalEqZero3 I x r) :=
  let ⟨T, hT⟩ := h.high
  ⟨T, fun _ ht => tBd6 h.mono hT hr ht⟩
/-- 推出0≤sSup (evalEqZero3 I x r) -/
theorem sSupNonneg (r:ℝ):0 ≤ sSup (evalEqZero3 I x r) := Real.sSup_nonneg fun _ ht => ht.1.le
/-- 把x.entQuantile化为上确界 -/
theorem sm20 (hx:x.IsNonnegativeFil) (h:x.IsFilOn I) {r:ℝ} (hr:0 < r):x.entQuantile I r = sSup (evalEqZero3 I x r) := by
  rw [PathP.entQuantile]
  rcases le_or_gt r (partEnt I (coordPart I)) with hle | hgt
  · have hsetAux:{t | r ≤ partEnt I (x.restrict I t)} = Set.Iic 0 ∪ evalEqZero3 I x r := by
      ext t
      rcases le_or_gt t 0 with ht | ht
      · simp [valBdE16 hx ht, hle, ht]
      · simp [supEqLeftPosEq h ht, evalEqZero3, ht]
    rw [hsetAux]
    rcases (evalEqZero3 I x r).eq_empty_or_nonempty with he | hNeA
    · simp [he]
    · rw [csSup_union bddAbove_Iic Set.nonempty_Iic (bddAboveA h hr) hNeA, csSup_Iic]
      exact max_eq_right (sSupNonneg r)
  · congr 1
    ext t
    have h₁:partEnt I (x.restrict I t) < r := (quotientSoundLe I le_sup_right).trans_lt hgt
    refine iff_of_false h₁.not_ge fun ht => ?_
    rw [supEqLeftPosEq h ht.1] at h₁
    exact h₁.not_ge ht.2
/-- 把entQuantile化为积 -/
theorem evalIffEqMul4 (x:PathP N) {ξ:ℝ} (hξ:0 < ξ) (r:ℝ) :
    (x.dilate ξ).entQuantile I r = ξ*x.entQuantile I r := by
  rw [PathP.entQuantile, PathP.entQuantile, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg hξ.le]
  congr 1
  ext t
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hξ.ne', smul_eq_mul, inv_mul_eq_div]
  rfl
set_option maxHeartbeats 900000 in
/-- 环化简，把m.F w化为APF.RMA.box -/
theorem twoStepEq (m:GsModel N) (hw:w.IsNonnegativeFil) (hx:x.IsNonnegativeFil) (hy:y.IsNonnegativeFil) (wxA:OnChain I w x)
    (wyA:OnChain I w y) (idealQuotient:OnChain I x y)
    (h: ∀ r, 0 < r → w.entQuantile I r = x.entQuantile I r+y.entQuantile I r):m.F w = (APF.RMA.box (m.F x) (m.F y)) := by
  obtain ⟨-, one, two⟩ := HasGsLaw.algMapHom m.mass leTopMap m.normal
  have key: ∀ {x y:PathP N}, x.IsNonnegativeFil → y.IsNonnegativeFil → OnChain I w x → OnChain I x y →
      (∀ r, 0 < r → w.entQuantile I r = x.entQuantile I r+y.entQuantile I r) →
      dist (m.F w) ((2:ℝ≥0) • m.F x) = dist (m.F x) (m.F y) := by
    intro x y hx hy wxA idealQuotient h
    have two_pos:(0:ℝ) < (2:ℝ≥0) := by norm_num
    have w2A := (wxA.evalIff one_pos two_pos).1
    rw [PathP.evalIffEqX] at w2A
    rw [← (one x hx).2.2.2 2 two_ne_zero, (two I _ _ hw (leTopMap.scale hx two_pos) w2A).2.1,
      (two I _ _ hx hy idealQuotient).2.1, entropyDist, entropyDist]
    apply congrArg Real.sqrt
    refine intervalIntegral.integral_congr_ae (.of_forall fun r hr => ?_)
    rw [Set.uIoc_of_le (valNonneg43 _ _)] at hr
    rw [evalIffEqMul4 x two_pos, h r hr.1]
    push_cast
    ring
  refine RMA.wId8 (key hx hy wxA idealQuotient h) ?_
  rw [key hy hx wyA idealQuotient.symm fun r hr => by rw [h r hr, add_comm], dist_comm]
omit [DecidableEq N] in
/-- 分情形得OnChain I x y -/
theorem leGtInl (hw:Monotone w) (hx:x.IsNonnegativeFil) (hy:y.IsNonnegativeFil) (sSup6:x.IsFilOn I) (sSupA5:y.IsFilOn I)
    (cardSm: ∀ t, 0 < t → ∃ s, x t = w s) (expSymPowerSeries: ∀ t, 0 < t → ∃ s, y t = w s):OnChain I x y := by
  refine ⟨sSup6, sSupA5, fun s t => ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · rw [valBdE16 hx hs]; exact Or.inl le_sup_right
  rcases le_or_gt t 0 with ht | ht
  · rw [valBdE16 hy ht]; exact Or.inr le_sup_right
  obtain ⟨s', hs'⟩ := cardSm s hs
  obtain ⟨t', ht'⟩ := expSymPowerSeries t ht
  rw [supEqLeftPosEq sSup6 hs, supEqLeftPosEq sSupA5 ht, hs', ht']
  exact (le_total s' t').imp (fun h => hw h) fun h => hw h
/-- 将x (t+a)代入evRange -/
abbrev sumSm2 (a:ℝ) (x:PathP N):PathP N := evRange fun t => x (t+a)
/-- 由negEqLeft推得monoFin2 -/
theorem monoFin2 (h:x.IsFilOn I) {a:ℝ} (ha:0 ≤ a):(sumSm2 a x).IsNonnegativeFil ∧ (sumSm2 a x).IsFilOn I := by
  refine negEqLeft (fun s t hst => h.mono (by linarith)) (h.finite.subset ?_) (fun t => ?_) ?_
    fun t ht => h.pos _ (by linarith)
  · rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩
  · obtain ⟨ε, hε, e⟩ := h.left (t+a)
    exact ⟨ε, hε, fun s hs => e _ ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  · obtain ⟨t, ht⟩ := h.high
    exact ⟨t-a, by simpa using ht⟩
omit [DecidableEq N] in
/-- 核对dilate与分段式相等 -/
theorem evalIffEqTop (Y:SampPart N) {a t:ℝ} (ha:0 < a) (ht:0 < t) :
    (PathP.F Y).dilate a t = if t ≤ a then Y else ⊤ := by
  simp only [PathP.dilate, PathP.F, (div_pos ht ha).not_ge, ite_false, div_le_one ha]
/-- 用外延性，将sSup化为和 -/
theorem sSup8 (h:x.IsFilOn I) {a:ℝ} (ha:0 < a) (first: ∀ t, 0 < t → t ≤ a → x t = x a)
    {r:ℝ} (hr:0 < r) :
    sSup (evalEqZero3 I x r) = sSup (evalEqZero3 I ((PathP.F (x a)).dilate a) r)+sSup (evalEqZero3 I (sumSm2 a x) r) := by
  have spanMemMatrixCondition: ∀ t, t ∈ evalEqZero3 I (sumSm2 a x) r ↔ 0 < t ∧ r ≤ partEnt I (x (t+a)) := fun t =>
    and_congr_right fun ht => by rw [sumSm2, iteEqRightNotGeEq _ ht]
  have hEvalIffIff: ∀ t, t ∈ evalEqZero3 I ((PathP.F (x a)).dilate a) r ↔ (0 < t ∧ t ≤ a) ∧ r ≤ partEnt I (x a) := by
    intro t
    rw [and_assoc]
    refine and_congr_right fun ht => ?_
    rw [evalIffEqTop _ ha ht]
    split_ifs with addBoundCls
    · simp [addBoundCls]
    · simp [addBoundCls, topEqZero2, hr]
  rcases le_or_gt r (partEnt I (x a)) with hle | hgt
  · have head:evalEqZero3 I ((PathP.F (x a)).dilate a) r = Set.Ioc 0 a := by
      ext t; simp [hEvalIffIff, hle]
    have ha':a ∈ evalEqZero3 I x r := ⟨ha, hle⟩
    rw [head, csSup_Ioc ha]
    refine le_antisymm (csSup_le ⟨a, ha'⟩ fun t ht => ?_) ?_
    · rcases le_or_gt t a with addBoundCls | addBoundCls
      · linarith [sSupNonneg (I := I) (x := sumSm2 a x) r]
      · have:t-a ∈ evalEqZero3 I (sumSm2 a x) r := (spanMemMatrixCondition _).2 ⟨by linarith, by simpa using ht.2⟩
        linarith [le_csSup (bddAboveA (monoFin2 h ha.le).2 hr) this]
    · have bdd := bddAboveA h hr
      refine add_le_of_le_sub_left (Real.sSup_le (fun t ht => ?_) (sub_nonneg.2 (le_csSup bdd ha')))
      rw [spanMemMatrixCondition] at ht
      exact le_sub_iff_add_le.2 (le_csSup bdd ⟨by linarith [ht.1], ht.2⟩)
  · have small: ∀ t, 0 < t → partEnt I (x t) < r := fun t ht => by
      rcases le_or_gt t a with addBoundCls | addBoundCls
      · rwa [first t ht addBoundCls]
      · exact (quotientSoundLe I (h.mono addBoundCls.le)).trans_lt hgt
    have e₁:evalEqZero3 I x r = ∅ := Set.eq_empty_of_forall_notMem fun t ht => (small t ht.1).not_ge ht.2
    have e₂:evalEqZero3 I ((PathP.F (x a)).dilate a) r = ∅ :=
      Set.eq_empty_of_forall_notMem fun t ht => hgt.not_ge ((hEvalIffIff t).1 ht).2
    have e₃:evalEqZero3 I (sumSm2 a x) r = ∅ := Set.eq_empty_of_forall_notMem fun t ht =>
      (small (t+a) (by linarith [ht.1])).not_ge ((spanMemMatrixCondition t).1 ht).2
    simp [e₁, e₂, e₃]
/-- 分类，把m.F x化为APF.RMA.box -/
theorem haPosEq (m:GsModel N) (hx:x.IsNonnegativeFil) (h:x.IsFilOn I) {a:ℝ≥0} (ha:0 < a)
    (first: ∀ t:ℝ, 0 < t → t ≤ a → x t = x a) :
    m.F x = (APF.RMA.box (a • m.F (PathP.F (x a))) (m.F (sumSm2 a x))) := by
  have ha':(0:ℝ) < a := ha
  have hY := h.pos a ha'
  have head:((PathP.F (x a)).dilate a).IsNonnegativeFil := leTopMap.scale (iteEqLeftEvalIff hY) ha'
  have hEvalIff4 := (zeroLeOneMove hY).evalIff ha'
  obtain ⟨tail, hTailFin⟩ := monoFin2 h ha'.le
  have v₀: ∀ t, 0 < t → ∃ s, x t = x s := fun t _ => ⟨t, rfl⟩
  have v₁: ∀ t, 0 < t → ∃ s, (PathP.F (x a)).dilate a t = x s := fun t ht => by
    rw [evalIffEqTop _ ha' ht]
    split_ifs
    exacts [⟨a, rfl⟩, h.high.imp fun _ e => e.symm]
  have v₂: ∀ t, 0 < t → ∃ s, sumSm2 a x t = x s := fun t ht => ⟨t+a, iteEqRightNotGeEq _ ht⟩
  rw [← ((HasGsLaw.algMapHom m.mass leTopMap m.normal).2.1 _ (iteEqLeftEvalIff hY)).2.2.2 a ha.ne']
  refine twoStepEq m hx head tail (leGtInl h.mono hx head h hEvalIff4 v₀ v₁)
    (leGtInl h.mono hx tail h hTailFin v₀ v₂)
    (leGtInl h.mono head tail hEvalIff4 hTailFin v₁ v₂) fun r hr => ?_
  rw [sm20 hx h hr, sm20 head hEvalIff4 hr, sm20 tail hTailFin hr, sSup8 h ha' first hr]
end APF.ClassWarn
end
end

/- P.M07601 -/
section
open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace APF.ClassWarn
open RMA PathP
variable {N:Type} [CoordAlph N] [DecidableEq N] {I:Finset N} {x x':PathP N}
/-- 用和定义completionE -/
def completionE (I:Finset N) (Y Y':SampPart N):ℝ := √(partEnt I (Y ⊓ Y')-partEnt I Y') + √(partEnt I (Y ⊓ Y')-partEnt I Y)
/-- 展开得0≤completionE I Y Y' -/
theorem completionNonneg (I:Finset N) (Y Y':SampPart N):0 ≤ completionE I Y Y' := by unfold completionE; positivity
/-- 化简得completionE I Y Y=0 -/
theorem completionEqZero3 (I:Finset N) (Y:SampPart N):completionE I Y Y = 0 := by simp [completionE]
/-- 由同余性求dist的值 -/
theorem distEqSub4 (m:GsModel N) {Z Y:SampPart N} (hZImpl:Z.IsSuppOn I) (le:Z ≤ Y) :
    dist (m.F (PathP.F Z)) (m.F (PathP.F Y)) = √(partEnt I Z-partEnt I Y) := by
  have hY:Y.IsSuppOn I := hZImpl.trans le
  rw [((HasGsLaw.algMapHom m.mass leTopMap m.normal).2.2 I _ _ (iteEqLeftEvalIff hZImpl) (iteEqLeftEvalIff hY)
    (valBdE5 hZImpl le).1).2.1]
  have sq := valBdE2 (zeroLeOneMove hZImpl) (zeroLeOneMove hY)
  rw [(valBdE5 hZImpl le_rfl).2, (valBdE5 hY le_rfl).2, (valBdE5 hZImpl le).2] at sq
  rw [← Real.sqrt_sq (show 0 ≤ entropyDist I (PathP.F Z) (PathP.F Y) from Real.sqrt_nonneg _), sq]
  congr 1
  ring
/-- 用completionE控制距离 -/
theorem distLeReal (m:GsModel N) {Y Y':SampPart N} (hY:Y.IsSuppOn I) (hY':Y'.IsSuppOn I) :
    dist (m.F (PathP.F Y)) (m.F (PathP.F Y')) ≤ completionE I Y Y' := by
  have hZImpl:(Y ⊓ Y').IsSuppOn I := le_inf hY hY'
  rw [completionE, ← distEqSub4 m hZImpl inf_le_left, ← distEqSub4 m hZImpl inf_le_right, add_comm]
  exact dist_triangle_left _ _ _
/-- 要求x s=x t -/
def Ioi2 (x:PathP N) (B:Finset ℝ):Prop :=
  ∀ s t, 0 < s → s ≤ t → (∀ b ∈ B, b < s ∨ t ≤ b) → x s = x t
omit [DecidableEq N] in
/-- 高斯模型中有Ioi2 x B' -/
theorem Ioi2.mono {B B':Finset ℝ} (h:Ioi2 x B) (le:B ⊆ B'):Ioi2 x B' :=
  fun s t hs hst hb => h s t hs hst fun b hb' => hb b (le hb')
omit [DecidableEq N] in
/-- 选取有限集控制0 -/
theorem exFinFinset (h:x.IsFilOn I): ∃ B:Finset ℝ, (∀ b ∈ B, 0 < b) ∧ Ioi2 x B := by
  classical
  refine ⟨(h.finite.toFinset.image fun Y => sSup {r | x r = Y}).filter (0 < ·),
    fun b hb => (Finset.mem_filter.1 hb).2, fun s t hs hst hb => ?_⟩
  by_contra ne
  have lt: ∀ r ∈ {r | x r = x s}, r < t := fun r hr =>
    not_le.1 fun htrAux => ne (le_antisymm (h.mono hst) ((h.mono htrAux).trans hr.le))
  have bdd:BddAbove {r | x r = x s} := ⟨t, fun r hr => (lt r hr).le⟩
  have hsbAux:s ≤ sSup {r | x r = x s} := le_csSup bdd rfl
  rcases hb _ (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨x s, by simp, rfl⟩, hs.trans_le hsbAux⟩) with hlt | hle
  · exact hlt.not_ge hsbAux
  · obtain ⟨ε, hε, left⟩ := h.left t
    obtain ⟨r, hr, hCardEqLeTrans⟩ := exists_lt_of_lt_csSup (s := {r | x r = x s}) ⟨s, rfl⟩
      ((sub_lt_self t hε).trans_le hle)
    exact ne (hr.symm.trans (left r ⟨hCardEqLeTrans, (lt r hr).le⟩))
omit [DecidableEq N] in
/-- 线性组合证删点保持Ioi2 -/
theorem Ioi2.sumSm2 {B:Finset ℝ} (h:Ioi2 x B) {a:ℝ} (ha:0 ≤ a) :
    Ioi2 (sumSm2 a x) ((B.erase a).image (· - a)) := by
  intro s t hs hst hb
  rw [ClassWarn.sumSm2, iteEqRightNotGeEq _ hs, iteEqRightNotGeEq _ (hs.trans_le hst)]
  refine h _ _ (by linarith) (by linarith) fun b hStepEqLeISup => ?_
  rcases eq_or_ne b a with rfl | ne
  · exact Or.inl (by linarith)
  · refine (hb (b-a) (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨ne, hStepEqLeISup⟩))).imp ?_ ?_ <;>
      intro _ <;> linarith
omit [DecidableEq N] in
/-- 由单调性得x t=⊤ -/
theorem Ioi2.top11 (h:Ioi2 x ∅) (on:x.IsFilOn I) {t:ℝ} (ht:0 < t):x t = ⊤ := by
  obtain ⟨T, hT⟩ := on.high
  rw [h t (max t T) ht (le_max_left _ _) (by simp)]
  exact top_le_iff.1 (hT.ge.trans (on.mono (le_max_right _ _)))
/-- 用外延性证和可积 -/
theorem intOnEqIoi4 {f g:ℝ → ℝ} {a c:ℝ} (ha:0 < a) (first: ∀ t, 0 < t → t ≤ a → f t = c)
    (tail: ∀ t, 0 < t → g t = f (t+a)) (hg:IntegrableOn g (Set.Ioi 0)) :
    IntegrableOn f (Set.Ioi 0) ∧ ∫ t in Set.Ioi 0, f t = a*c + ∫ t in Set.Ioi 0, g t := by
  have eq₁:Set.EqOn (fun _ => c) f (Set.Ioc 0 a) := fun t ht => (first t ht.1 ht.2).symm
  have eq₂:Set.EqOn g (fun t => f (t+a)) (Set.Ioi 0) := fun t ht => tail t ht
  have i₁:IntegrableOn f (Set.Ioc 0 a) :=
    (integrableOn_const (by simp)).congr_fun eq₁ measurableSet_Ioc
  have pre:(· + a) ⁻¹' Set.Ioi a = Set.Ioi 0 := by ext t; simp
  have mp := measurePreserving_add_right (volume:Measure ℝ) a
  have emb := measurableEmbedding_addRight a
  have i₂:IntegrableOn f (Set.Ioi a) := by
    rw [← mp.integrableOn_comp_preimage emb, pre]
    exact hg.congr_fun eq₂ measurableSet_Ioi
  rw [← Set.Ioc_union_Ioi_eq_Ioi ha.le]
  refine ⟨i₁.union i₂, ?_⟩
  rw [setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i₁ i₂,
    ← setIntegral_congr_fun measurableSet_Ioc eq₁, ← mp.setIntegral_preimage_emb emb f, pre,
    Set.Ioc_union_Ioi_eq_Ioi ha.le, setIntegral_congr_fun measurableSet_Ioi eq₂]
  simp [ha.le]
/-- 对n归纳证completionE可积 -/
theorem intOnLeIoi (m:GsModel N) (n:ℕ): ∀ {x x':PathP N} (B:Finset ℝ), B.card ≤ n →
    (∀ b ∈ B, 0 < b) → x.IsNonnegativeFil → x'.IsNonnegativeFil → x.IsFilOn I → x'.IsFilOn I → Ioi2 x B → Ioi2 x' B →
    IntegrableOn (fun t => completionE I (x t) (x' t)) (Set.Ioi 0) ∧
      dist (m.F x) (m.F x') ≤ ∫ t in Set.Ioi 0, completionE I (x t) (x' t) := by
  have base: ∀ {x x':PathP N}, x.IsNonnegativeFil → x'.IsNonnegativeFil → x.IsFilOn I → x'.IsFilOn I → Ioi2 x ∅ → Ioi2 x' ∅ →
      IntegrableOn (fun t => completionE I (x t) (x' t)) (Set.Ioi 0) ∧
        dist (m.F x) (m.F x') ≤ ∫ t in Set.Ioi 0, completionE I (x t) (x' t) := by
    intro x x' hx hx' h h' hB hB'
    have:x = x' := funext fun t => by
      rcases le_or_gt t 0 with ht | ht
      · rw [hx.2 t ht, hx'.2 t ht]
      · rw [hB.top11 h ht, hB'.top11 h' ht]
    simp [this, completionEqZero3]
  induction n with
  | zero =>
    intro x x' B hn _ hx hx' h h' hB hB'
    obtain rfl:B = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hn)
    exact base hx hx' h h' hB hB'
  | succ n ih =>
    intro x x' B hn pos hx hx' h h' hB hB'
    rcases B.eq_empty_or_nonempty with rfl | ne
    · exact base hx hx' h h' hB hB'
    have mem := B.min'_mem ne
    have least := B.min'_le
    set a := B.min' ne
    have ha:0 < a := pos a mem
    have first: ∀ {y:PathP N}, Ioi2 y B → ∀ t, 0 < t → t ≤ a → y t = y a := fun hy t ht addBoundCls =>
      hy t a ht addBoundCls fun b hb => Or.inr (least b hb)
    obtain ⟨int, le⟩ := ih ((B.erase a).image (· - a))
      (Finset.card_image_le.trans (by rw [Finset.card_erase_of_mem mem]; omega))
      (fun b hb => by
        obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
        rw [Finset.mem_erase] at hb'
        exact sub_pos.2 (lt_of_le_of_ne (least b' hb'.2) hb'.1.symm))
      (monoFin2 h ha.le).1 (monoFin2 h' ha.le).1 (monoFin2 h ha.le).2 (monoFin2 h' ha.le).2
      (hB.sumSm2 ha.le) (hB'.sumSm2 ha.le)
    obtain ⟨isIntIff, eq⟩ := intOnEqIoi4 (f := fun t => completionE I (x t) (x' t)) (c := completionE I (x a) (x' a)) ha
      (fun t ht addBoundCls => by rw [first hB t ht addBoundCls, first hB' t ht addBoundCls])
      (fun t ht => by rw [sumSm2, sumSm2, iteEqRightNotGeEq _ ht, iteEqRightNotGeEq _ ht]) int
    refine ⟨isIntIff, ?_⟩
    rw [eq, haPosEq m hx h (a := ⟨a, ha.le⟩) ha (first hB), haPosEq m hx' h' (a := ⟨a, ha.le⟩) ha (first hB')]
    refine (distBd _ _ _ _).trans (add_le_add ?_ le)
    exact (RMA.distE _ _ _).trans_le
      (mul_le_mul_of_nonneg_left (distLeReal m (h.pos a ha) (h'.pos a ha)) ha.le)
/-- 用积分控制距离 -/
theorem filterLeDist (m:GsModel N) (hx:x.IsNonnegativeFil) (hx':x'.IsNonnegativeFil) (h:x.IsFilOn I) (h':x'.IsFilOn I) :
    dist (m.F x) (m.F x') ≤ ∫ t in Set.Ioi 0, completionE I (x t) (x' t) := by
  obtain ⟨B, pos, hB⟩ := exFinFinset h
  obtain ⟨B', pos', hB'⟩ := exFinFinset h'
  exact (intOnLeIoi m _ (B ∪ B') le_rfl (fun b hb => (Finset.mem_union.1 hb).elim (pos b) (pos' b))
    hx hx' h h' (hB.mono Finset.subset_union_left) (hB'.mono Finset.subset_union_right)).2
/-- 化简得dist (m.F x) (m.F x')≤T*ε -/
theorem distLeMul28 (m:GsModel N) (hx:x.IsNonnegativeFil) (hx':x'.IsNonnegativeFil) (h:x.IsFilOn I) (h':x'.IsFilOn I) {T ε:ℝ}
    (hT:0 ≤ T) (top: ∀ t, T < t → x t = x' t) (close: ∀ t, 0 < t → completionE I (x t) (x' t) ≤ ε) :
    dist (m.F x) (m.F x') ≤ T*ε := by
  refine (filterLeDist m hx hx' h h').trans ?_
  have le: ∫ t in Set.Ioi 0, completionE I (x t) (x' t) ≤ ∫ t in Set.Ioi 0, (Set.Iic T).indicator (fun _ => ε) t := by
    refine integral_mono_of_nonneg (.of_forall fun t => completionNonneg _ _ _) ?_ ?_
    · rw [integrable_indicator_iff measurableSet_Iic]
      exact integrableOn_const (by simp [Set.Iic_inter_Ioi])
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => ?_)
      rcases le_or_gt t T with htT | htT
      · simpa [htT] using close t ht
      · simp [htT.not_ge, top t htT, completionEqZero3]
  refine le.trans_eq ?_
  rw [integral_indicator measurableSet_Iic]
  simp [Set.Iic_inter_Ioi, hT]
end APF.ClassWarn
end
end

/- P.M89919 -/
section
open MeasureTheory Filter Topology
noncomputable section
namespace APF.ClassWarn
open PathP ContDifferentiable
section General
variable {N N':Type} [CoordAlph N] [DecidableEq N] [CoordAlph N'] [DecidableEq N'] {I:Finset N}
  {J:Finset N'} {x:PathP N} {A A':SampSpace N' → SampSpace N}
/-- 由evRange构造setoidComap -/
abbrev setoidComap (A:SampSpace N' → SampSpace N) (x:PathP N):PathP N' := evRange fun t => Setoid.comap A (x t)
omit [DecidableEq N] [DecidableEq N'] in
/-- 高斯模型中逆像单调 -/
theorem monotoneSetoid (A:SampSpace N' → SampSpace N):Monotone (Setoid.comap A:SampPart N → SampPart N') :=
  fun _ _ h _ _ e => h e
omit [DecidableEq N] in
/-- 由negEqLeft推得setoidComap3 -/
theorem setoidComap3 (h:x.IsFilOn I) (hA:coordPart J ≤ Setoid.comap A (coordPart I)) :
    (setoidComap A x).IsNonnegativeFil ∧ (setoidComap A x).IsFilOn J := by
  refine negEqLeft ((monotoneSetoid A).comp h.mono) ?_ (fun t => ?_) (h.high.imp fun t ht => ?_)
    fun t ht => hA.trans (monotoneSetoid A (h.pos t ht))
  · have := h.finite.image (Setoid.comap A)
    rwa [← Set.range_comp] at this
  · obtain ⟨ε, hε, e⟩ := h.left t
    exact ⟨ε, hε, fun s hs => by rw [e s hs]⟩
  · rw [ht]; rfl
/-- 逐点，把extendZero化为b -/
theorem restrictEqA (I:Finset N) (b:(n:I) → Fin (CoordAlph.size (n:N))) :
    (fun n:I => extendZero I b n) = b := funext fun n => dite_eq_left n.2
/-- 改写证coordPart的等价判据 -/
theorem valBdIff4 {ω:SampSpace N} {b:(n:I) → Fin (CoordAlph.size (n:N))} :
    coordPart I ω (extendZero I b) ↔ (fun n:I => ω n) = b := by
  rw [coordPart, Setoid.ker_def, restrictEqA]
/-- 按定义验证coordPart -/
theorem valBdGt (I:Finset N) (ω:SampSpace N):coordPart I ω (extendZero I fun n => ω n) :=
  valBdIff4.2 rfl
omit [DecidableEq N] in
/-- 改写求partEnt的值 -/
theorem setoidEqQuotient2 (J:Finset N') (A:SampSpace N' → SampSpace N) (Y:SampPart N) :
    partEnt J (Setoid.comap A Y) = H fun a => Quotient.mk Y (A (extendZero J a)) := by
  rw [szGtQuotient]
  exact leUnfoldEq fun a b => Quotient.eq.trans (Quotient.eq (r := Setoid.comap A Y)).symm
omit [DecidableEq N] in
/-- 将差写作negLog2值 -/
theorem setoidEqQuotient (J:Finset N') (A A':SampSpace N' → SampSpace N) (Y:SampPart N) :
    partEnt J (Setoid.comap A Y ⊓ Setoid.comap A' Y)-partEnt J (Setoid.comap A' Y) =
      negLog2 (fun a => Quotient.mk Y (A (extendZero J a))) fun a => Quotient.mk Y (A' (extendZero J a)) := by
  rw [negLog2, setoidEqQuotient2 J A', szGtQuotient]
  congr 1
  refine leUnfoldEq fun a b => ?_
  rw [Prod.mk.injEq, Quotient.eq, Quotient.eq, Quotient.eq]
  rfl
/-- 选取δ控制completionE -/
theorem szLeCompletion (I:Finset N) {ε:ℝ} (hε:0 < ε): ∃ δ > 0, ∀ (J:Finset N')
    (A A':SampSpace N' → SampSpace N) (Y:SampPart N), Y.IsSuppOn I → sz3 J (fun ω => ¬ coordPart I (A ω) (A' ω)) ≤ δ →
      completionE J (Setoid.comap A Y) (Setoid.comap A' Y) ≤ ε := by
  classical
  obtain ⟨δ, hδ, h⟩ := exContCont (Fintype.card ((n:I) → Fin (CoordAlph.size (n:N))))
    (show 0 < (ε/2)^2 by positivity)
  refine ⟨δ, hδ, fun J A A' Y hY hp => ?_⟩
  have mulReal: ∀ A A':SampSpace N' → SampSpace N, sz3 J (fun ω => ¬ coordPart I (A ω) (A' ω)) ≤ δ →
      √(partEnt J (Setoid.comap A Y ⊓ Setoid.comap A' Y)-partEnt J (Setoid.comap A' Y)) ≤ ε/2 := by
    intro A A' hp
    rw [Real.sqrt_le_iff, setoidEqQuotient]
    refine ⟨by positivity, h _ _ (Finset.univ.image fun b => Quotient.mk Y (extendZero I b)) Finset.card_image_le
      (fun a => Finset.mem_image.2 ⟨_, Finset.mem_univ _, (Quotient.sound (hY (valBdGt I _))).symm⟩)
      ((mesSmLe fun a ne e => ne (Quotient.sound (hY e))).trans hp)⟩
  have h₁ := mulReal A A' hp
  have h₂ := mulReal A' A ((mesSmLe fun a ne e => ne ((coordPart I).symm e)).trans hp)
  rw [inf_comm] at h₂
  rw [completionE]
  linarith
/-- 选取δ控制距离 -/
theorem distBd82 (m:GsModel N') (h:x.IsFilOn I) {ε:ℝ} (hε:0 < ε): ∃ δ > 0, ∀ (J:Finset N')
    (A A':SampSpace N' → SampSpace N), coordPart J ≤ Setoid.comap A (coordPart I) → coordPart J ≤ Setoid.comap A' (coordPart I) →
      sz3 J (fun ω => ¬ coordPart I (A ω) (A' ω)) ≤ δ → dist (m.F (setoidComap A x)) (m.F (setoidComap A' x)) ≤ ε := by
  obtain ⟨T, hT⟩ := h.high
  have pos:0 < max T 1 := lt_max_of_lt_right one_pos
  obtain ⟨δ, hδ, close⟩ := szLeCompletion (N' := N') I (div_pos hε pos)
  refine ⟨δ, hδ, fun J A A' hA hA' hp => ?_⟩
  rw [← mul_div_cancel₀ ε pos.ne']
  refine distLeMul28 m (setoidComap3 h hA).1 (setoidComap3 h hA').1 (setoidComap3 h hA).2 (setoidComap3 h hA').2
    pos.le (fun t ht => ?_) fun t ht => ?_
  · have:x t = ⊤ := top_le_iff.1 (hT.ge.trans (h.mono ((le_max_left _ _).trans ht.le)))
    rw [setoidComap, setoidComap, iteEqRightNotGeEq _ (pos.trans ht), iteEqRightNotGeEq _ (pos.trans ht), this]
    rfl
  · rw [setoidComap, setoidComap, iteEqRightNotGeEq _ ht, iteEqRightNotGeEq _ ht]
    exact close J A A' _ (h.pos t ht) hp
omit [DecidableEq N] [DecidableEq N'] in
/-- 逐点，把move化为setoidComap -/
theorem setoidComapE (A:SampSpace N' → SampSpace N) (g:Equiv.Perm (SampSpace N')) (x:PathP N) :
    (setoidComap A x).move g = setoidComap (A ∘ g.symm) x := by
  funext t
  rcases le_or_gt t 0 with ht | ht
  · simp only [PathP.move, setoidComap, evRange, ht, ite_true]
    exact (ElimH.elimInr8 g).map_bot
  · rw [PathP.move, setoidComap, setoidComap, iteEqRightNotGeEq _ ht, iteEqRightNotGeEq _ ht]; rfl
/-- 用基数控制partEnt -/
theorem setoidComap2 (J:Finset N') (A:SampSpace N' → SampSpace N) {Y:SampPart N} (hY:Y.IsSuppOn I) :
    partEnt J (Setoid.comap A Y) ≤ Real.log (Fintype.card ((n:I) → Fin (CoordAlph.size (n:N)))) := by
  rw [setoidEqQuotient2]
  refine (leAntisymmLe (Z := fun a (n:I) => A (extendZero J a) n) fun a b e => Quotient.sound (hY e)).trans ?_
  exact logBd3 _
/-- 将entProfilePair展开为积分 -/
theorem valEqIoc (hx:x.IsNonnegativeFil) (h:x.IsFilOn I) {x':PathP N} (hx':x'.IsNonnegativeFil) (h':x'.IsFilOn I) {L:ℝ}
    (hL: ∀ t, 0 < t → partEnt I (x t) ≤ L) :
    entProfilePair I x x' = ∫ r in Set.Ioc 0 L, sSup (evalEqZero3 I x r)*sSup (evalEqZero3 I x' r) := by
  have off: ∀ L:ℝ, (∀ t, 0 < t → partEnt I (x t) ≤ L) →
      ∫ r in Set.Ioi 0, sSup (evalEqZero3 I x r)*sSup (evalEqZero3 I x' r) =
        ∫ r in Set.Ioc 0 L, sSup (evalEqZero3 I x r)*sSup (evalEqZero3 I x' r) := fun L hL => by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self
      fun r hr => ?_
    have lt:L < r := not_le.1 fun le => hr.2 ⟨hr.1, le⟩
    have:evalEqZero3 I x r = ∅ := Set.eq_empty_of_forall_notMem fun t ht => ((hL t ht.1).trans_lt lt).not_ge ht.2
    simp [this]
  rw [← off L hL, off _ fun t ht => quotientSoundLe I (h.pos t ht), entProfilePair,
    intervalIntegral.integral_of_le (valNonneg43 _ _)]
  exact setIntegral_congr_fun measurableSet_Ioc fun r hr => by
    simp only [sm20 hx h hr.1, sm20 hx' h' hr.1]
/-- 高斯模型中sSup反单调 -/
theorem antitoneGtSup (h:x.IsFilOn I):AntitoneOn (fun r => sSup (evalEqZero3 I x r)) (Set.Ioi 0) :=
  fun r hr _ _ le => Real.sSup_le
    (fun _ ht => le_csSup (bddAboveA h hr) ⟨ht.1, le.trans ht.2⟩) (sSupNonneg r)
/-- 推出sSup (evalEqZero3 I x r)≤T -/
theorem sSupLeT (h:Monotone x) {T:ℝ} (h₀:0 ≤ T) (hT:x T = ⊤) {r:ℝ} (hr:0 < r) :
    sSup (evalEqZero3 I x r) ≤ T := Real.sSup_le (fun _ ht => tBd6 h hT hr ht) h₀
/-- 选取h满足Renaming -/
theorem sz11 (A:SampSpace N' → SampSpace N) (hA':coordPart J ≤ Setoid.comap A' (coordPart I)) :
    ∃ h, Renaming h J ∧ sz3 J (fun ω => ¬ coordPart I (A ω) (A' (h.symm ω))) ≤
      ∑ b:(n:I) → Fin (CoordAlph.size (n:N)), |degMinpoly (fun a => (fun n:I => A (extendZero J a) n) = b) -
        degMinpoly fun a => (fun n:I => A' (extendZero J a) n) = b| := by
  obtain ⟨e, he⟩ := sum118 (fun a (n:I) => A (extendZero J a) n) fun a (n:I) => A' (extendZero J a) n
  obtain ⟨h, suppAlg, hh⟩ := move8 J e
  have key: ∀ a, ¬ coordPart I (A (extendZero J a)) (A' (h (extendZero J a))) →
      (fun n:I => A' (extendZero J (e a)) n) ≠ fun n:I => A (extendZero J a) n := fun a ne eq => by
    have h₁:coordPart J (h (extendZero J a)) (extendZero J (e a)) :=
      valBdIff4.2 (funext fun n => by rw [hh, restrictEqA])
    have h₂:coordPart I (A' (extendZero J (e a))) (A (extendZero J a)) := eq
    exact ne ((coordPart I).symm ((coordPart I).trans (hA' h₁) h₂))
  exact ⟨h⁻¹, suppAlg.fderivE, (mesSmLe key).trans he⟩
end General
variable {I:Finset MAI} {x x':PathP MAI}
/-- 把x.pull k化为setoidComap -/
theorem pullEqApprox (k:ℕ) (x:PathP MAI):x.pull k = setoidComap (MAI.approx k) x := rfl
/-- 核验高斯模型中的pull -/
theorem pullCard (k:ℕ) (h:x.IsFilOn I):(x.pull k).IsNonnegativeFil ∧ (x.pull k).IsFilOn (MAI.smCard2 k I) :=
  setoidComap3 h (valLeSetoid subset_rfl)
/-- 由同余性证明tendstoApprox -/
theorem tendstoApprox (I:Finset MAI) (b:(n:I) → Fin (CoordAlph.size (n:MAI))) :
    Tendsto (fun k => degMinpoly fun a => (fun n:I => MAI.approx k (extendZero (MAI.smCard2 k I) a) n) = b) atTop
      (𝓝 (1/Fintype.card ((n:I) → Fin (CoordAlph.size (n:MAI))))) :=
  (tendstoSz I (extendZero I b)).congr fun _ => propextSmEq fun _ => valBdIff4
/-- 由同余性证明tendstoApprox2 -/
theorem tendstoApprox2 {g:Equiv.Perm (SampSpace MAI)} (hg:Renaming g I)
    (b:(n:I) → Fin (CoordAlph.size (n:MAI))) :
    Tendsto (fun k => degMinpoly fun a => (fun n:I => g.symm (MAI.approx k (extendZero (MAI.smCard2 k I) a)) n) = b) atTop
      (𝓝 (1/Fintype.card ((n:I) → Fin (CoordAlph.size (n:MAI))))) := by
  refine (tendstoSz I (g (extendZero I b))).congr fun k => propextSmEq fun a => .trans ?_ valBdIff4
  exact ⟨fun e => by simpa using hg.fderivE.2 _ _ e, fun e => by simpa using hg.2 _ _ e⟩
/-- 由szGtQuotient推得tendstoGtCard2 -/
theorem tendstoGtCard2 {Y:SampPart MAI} (hY:Y.IsSuppOn I) :
    Tendsto (fun k => partEnt (MAI.smCard2 k I) (Setoid.comap (MAI.approx k) Y)) atTop (𝓝 (partEnt I Y)) := by
  rw [szGtQuotient I Y]
  refine (tendstoGtTop18 _ (tendstoApprox I) fun b => Quotient.mk Y (extendZero I b)).congr fun k => ?_
  rw [setoidEqQuotient2]
  congr 1
  exact funext fun a => (Quotient.sound (hY (valBdGt I _))).symm
/-- 用外延性证明smCardE -/
theorem smCardE (h:x.IsFilOn I) {r:ℝ} (hr:r ∉ partEnt I '' Set.range x) :
    ∀ᶠ k in atTop, evalEqZero3 (MAI.smCard2 k I) (x.pull k) r = evalEqZero3 I x r := by
  have: ∀ Y ∈ Set.range x, ∀ᶠ k in atTop, SampPart.IsSuppOn Y I →
      (r ≤ partEnt (MAI.smCard2 k I) (Setoid.comap (MAI.approx k) Y) ↔ r ≤ partEnt I Y) := fun Y hY => by
    by_cases on:SampPart.IsSuppOn Y I
    · rcases lt_or_gt_of_ne (show r ≠ partEnt I Y from fun e => hr ⟨Y, hY, e.symm⟩) with lt | gt
      · exact ((tendstoGtCard2 on).eventually_const_lt lt).mono fun k hk _ => iff_of_true hk.le lt.le
      · exact ((tendstoGtCard2 on).eventually_lt_const gt).mono fun k hk _ =>
          iff_of_false hk.not_ge gt.not_ge
    · exact .of_forall fun k hcovA => absurd hcovA on
  refine ((eventually_all_finite h.finite).2 this).mono fun k hk => Set.ext fun t => ?_
  refine and_congr_right fun ht => ?_
  rw [pullEqApprox, setoidComap, iteEqRightNotGeEq _ ht]
  exact hk _ ⟨t, rfl⟩ (h.pos t ht)
/-- 推出∃T,0<T∧x T=⊤∧x' T=⊤ -/
theorem coeffNe (h:x.IsFilOn I) (h':x'.IsFilOn I): ∃ T, 0 < T ∧ x T = ⊤ ∧ x' T = ⊤ := by
  obtain ⟨t, ht⟩ := h.high
  obtain ⟨t', ht'⟩ := h'.high
  refine ⟨max 1 (max t t'), lt_max_of_lt_left one_pos, top_le_iff.1 (ht.ge.trans (h.mono ?_)),
    top_le_iff.1 (ht'.ge.trans (h'.mono ?_))⟩ <;> simp
/-- 由单调性核对Tendsto条件 -/
theorem tendstoGtSmCard (hx:x.IsNonnegativeFil) (hx':x'.IsNonnegativeFil) (h:x.IsFilOn I) (h':x'.IsFilOn I) :
    Tendsto (fun k => entProfilePair (MAI.smCard2 k I) (x.pull k) (x'.pull k)) atTop (𝓝 (entProfilePair I x x')) := by
  set L := Real.log (Fintype.card ((n:I) → Fin (CoordAlph.size (n:MAI))))
  obtain ⟨T, hT, top, top'⟩ := coeffNe h h'
  have bound: ∀ {y:PathP MAI}, y.IsFilOn I → y T = ⊤ → ∀ k r, 0 < r →
      |sSup (evalEqZero3 (MAI.smCard2 k I) (y.pull k) r)| ≤ T := fun hy e k r hr => by
    rw [abs_of_nonneg (sSupNonneg r)]
    exact sSupLeT (pullCard k hy).2.mono hT.le (by rw [pullEqApprox, setoidComap, iteEqRightNotGeEq _ hT, e]; rfl) hr
  have measGt: ∀ {y:PathP MAI}, y.IsFilOn I → ∀ k, AEStronglyMeasurable
      (fun r => sSup (evalEqZero3 (MAI.smCard2 k I) (y.pull k) r)) (volume.restrict (Set.Ioc 0 L)) := fun hy k =>
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc
      ((antitoneGtSup (pullCard k hy).2).mono Set.Ioc_subset_Ioi_self)).aestronglyMeasurable
  rw [valEqIoc (L := L) hx h hx' h' fun t ht => setoidComap2 I id (h.pos t ht)]
  simp only [fun k => valEqIoc (L := L) (pullCard k h).1 (pullCard k h).2 (pullCard k h').1
    (pullCard k h').2 fun t ht => by rw [pullEqApprox, setoidComap, iteEqRightNotGeEq _ ht]; exact setoidComap2 _ _ (h.pos t ht)]
  refine tendsto_integral_of_dominated_convergence (fun _ => T*T) (fun k => (measGt h k).mul (measGt h' k))
    (integrableOn_const (by simp)) (fun k => ?_) ?_
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (bound h top k r hr.1) (bound h' top' k r hr.1) (abs_nonneg _) hT.le
  · have null := ((h.finite.image (partEnt I)).union (h'.finite.image (partEnt I))).countable.ae_notMem
      (volume.restrict (Set.Ioc 0 L))
    refine null.mono fun r hr => tendsto_const_nhds.congr' ?_
    rw [Set.mem_union, not_or] at hr
    filter_upwards [smCardE h hr.1, smCardE h' hr.2] with k e e'
    rw [e, e']
/-- 选取函数h满足Renaming -/
theorem equivGtSz {g:Equiv.Perm (SampSpace MAI)} (hg:Renaming g I) :
    ∃ h:ℕ → Equiv.Perm (SampSpace BinIdx), (∀ k, Renaming (h k) (MAI.smCard2 k I)) ∧
      Tendsto (fun k => sz3 (MAI.smCard2 k I) fun ω =>
        ¬ coordPart I (g.symm (MAI.approx k ω)) (MAI.approx k ((h k).symm ω))) atTop (𝓝 0) := by
  choose h suppAlg le using fun k => sz11 (g.symm ∘ MAI.approx k)
    (valLeSetoid (k := k) (I := I) subset_rfl)
  have lim := tendsto_finsetSum Finset.univ fun b _ =>
    ((tendstoApprox2 hg b).sub (tendstoApprox I b)).abs
  rw [sub_self, abs_zero, Finset.sum_const_zero] at lim
  exact ⟨h, suppAlg, squeeze_zero (fun k => valNonneg6 _) le lim⟩
end APF.ClassWarn
end
end

/- P.M45710 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
namespace PathP
variable {I I':Finset MAI} {x x':PathP MAI} (k:ℕ)
/-- 核验高斯模型中的pull -/
theorem pullCard (_hx:x.IsNonnegativeFil) (h:x.IsFilOn I):(x.pull k).IsNonnegativeFil ∧ (x.pull k).IsFilOn (MAI.smCard2 k I) :=
  ClassWarn.pullCard k h
/-- 按定义证明disjointCard -/
theorem disjointCard (h:Disjoint I I') (k':ℕ):Disjoint (MAI.smCard2 k I) (MAI.smCard2 k' I') := by
  refine Finset.disjoint_left.2 fun b hb hb' => ?_
  obtain ⟨n, hn, j, -, rfl⟩ := ClassWarn.smCardIff.1 hb
  obtain ⟨n', hn', j', -, e⟩ := ClassWarn.smCardIff.1 hb'
  exact Finset.disjoint_left.1 h hn ((ClassWarn.nE13 e).1 ▸ hn')
/-- 分情形，把pull化为和 -/
theorem pull5 (x x':PathP MAI):(x.add x').pull k = (x.pull k).add (x'.pull k) := by
  funext t
  rcases le_or_gt t 0 with ht | ht
  · simp [pull, add, ht]
  · simp only [pull, add, ht.not_ge, ite_false]
    rfl
/-- 用inl推出OnChain -/
theorem smPull (_hx:x.IsNonnegativeFil) (_hx':x'.IsNonnegativeFil) (h:OnChain I x x') :
    OnChain (MAI.smCard2 k I) (x.pull k) (x'.pull k) := by
  obtain ⟨c, on⟩ := ClassWarn.pullCard k h.1
  obtain ⟨c', hcovA⟩ := ClassWarn.pullCard k h.2.1
  refine ⟨on, hcovA, fun s t => ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · rw [ClassWarn.valBdE16 c hs]; exact Or.inl le_sup_right
  rcases le_or_gt t 0 with ht | ht
  · rw [ClassWarn.valBdE16 c' ht]; exact Or.inr le_sup_right
  have := h.2.2 s t
  rw [ClassWarn.supEqLeftPosEq h.1 hs, ClassWarn.supEqLeftPosEq h.2.1 ht] at this
  rw [ClassWarn.supEqLeftPosEq on hs, ClassWarn.supEqLeftPosEq hcovA ht, pull, pull, ite_eq_right hs.not_ge, ite_eq_right ht.not_ge]
  exact this.imp (fun le => ClassWarn.monotoneSetoid _ le) fun le => ClassWarn.monotoneSetoid _ le
/-- 核验高斯模型中的Tendsto -/
theorem tendstoGtSmCard (hx:x.IsNonnegativeFil) (hx':x'.IsNonnegativeFil) (h:OnChain I x x') :
    Tendsto (fun k => entProfilePair (MAI.smCard2 k I) (x.pull k) (x'.pull k)) atTop (𝓝 (entProfilePair I x x')) :=
  ClassWarn.tendstoGtSmCard hx hx' h.1 h.2.1
end PathP
/-- 构造CauchySeq所需见证 -/
theorem GsModel.cauchyGtPull (m:GsModel BinIdx) {x:PathP MAI} (hx:x.IsNonnegativeFil) :
    CauchySeq fun k => m.F (x.pull k) := by
  obtain ⟨I, h⟩ := hx.1
  refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
  obtain ⟨δ, hδ, close⟩ := ClassWarn.distBd82 m h (half_pos hε)
  have lim:Tendsto (fun k:ℕ => (∑ n ∈ I, CoordAlph.size n:ℝ)/2^k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨k, hk⟩ := (lim.eventually_lt_const hδ).exists
  refine ⟨k, fun k' le => ?_⟩
  have sub := ClassWarn.smInc le (subset_refl I)
  rw [dist_comm]
  exact (close (MAI.smCard2 k' I) _ _ (ClassWarn.valLeSetoid sub) (ClassWarn.valLeSetoid subset_rfl)
    ((ClassWarn.szBd11 le sub).trans hk.le)).trans_lt (half_lt_self hε)
/-- 选取函数h满足IsRenaming -/
theorem GsModel.tendstoGtDist9 (m:GsModel BinIdx) {I:Finset MAI} {g:Equiv.Perm (SampSpace MAI)}
    (hg:Renaming g I): ∃ h:ℕ → Equiv.Perm (SampSpace BinIdx), (∀ k, IsRenaming (h k)) ∧
      ∀ x:PathP MAI, x.IsNonnegativeFil → x.IsFilOn I →
        Tendsto (fun k => dist (m.F ((x.move g).pull k)) (m.F ((x.pull k).move (h k)))) atTop (𝓝 0) := by
  obtain ⟨h, suppAlg, lim⟩ := ClassWarn.equivGtSz hg
  refine ⟨h, fun k => ⟨_, suppAlg k⟩, fun x _ on => Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨δ, hδ, close⟩ := ClassWarn.distBd82 m on (half_pos hε)
  filter_upwards [lim.eventually_lt_const hδ] with k hk
  have le := ClassWarn.valLeSetoid (k := k) (I := I) subset_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, ClassWarn.pullEqApprox k x, ClassWarn.setoidComapE]
  exact (close (MAI.smCard2 k I) (g.symm ∘ MAI.approx k) _ (fun _ _ e => hg.fderivE.2 _ _ (le e))
    (fun a b e => @le ((h k)⁻¹ a) ((h k)⁻¹ b) ((suppAlg k).fderivE.2 a b e)) hk.le).trans_lt (half_lt_self hε)
end APF
end
end

/- P.M01845 -/
section
open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.CongrUnder
open RMA PathP RLat
variable {I:Finset MAI} {x x':PathP MAI}
/-- 逐点，把pull化为zero -/
theorem evalIff12 (k:ℕ):(zero:PathP MAI).pull k = zero := by
  funext t
  by_cases ht:t ≤ 0
  · simp only [pull, zero, F, ht, ite_true]
  · simp only [pull, zero, F, ht, ite_false, ite_self]
    rfl
/-- 推出(x.pull k).IsNonnegativeFil -/
theorem pullA2 (hx:x.IsNonnegativeFil) (k:ℕ):(x.pull k).IsNonnegativeFil := let ⟨_, h⟩ := hx.1; (pullCard k hx h).1
/-- 由单调性得OnChain I x x -/
theorem leImp (h:x.IsFilOn I):OnChain I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun le => sup_le_sup_right (h.mono le) _)
    fun le => sup_le_sup_right (h.mono le) _⟩
/-- 由normEqBd推得tendstoGtPull3 -/
theorem tendstoGtPull3 (hx:x.IsNonnegativeFil):Tendsto (fun k => (x.pull k).norm) atTop (𝓝 x.norm) := by
  obtain ⟨I, h⟩ := hx.1
  have lim := (tendstoGtSmCard hx hx (leImp h)).sqrt
  simpa only [← h.normEqBd, fun k => (pullCard k hx h).2.normEqBd.symm, Real.sqrt_sq (PathP.normNonneg _)] using lim
/-- 用和式控制两项之差 -/
theorem subLeSum7 {M:FMS.{0} ℚ} {ρ κ:Type} [Fintype ρ] [Fintype κ] (v:Matrix ρ κ ℤ)
    (U V:κ → M.Sub Unit): |FMS.rank (colSpan v U)-FMS.rank (colSpan v V)| ≤ ∑ i, rkDist (U i) (V i) := by
  have mulReal: ∀ U V:κ → M.Sub Unit, FMS.rank (colSpan v U)-FMS.rank (colSpan v V) ≤ ∑ i, rkDist (U i) (V i) :=
    fun U V => (FromSupSum.subLeRel v U V).trans (Finset.sum_le_sum fun i _ => by
      rw [rel2]; exact le_add_of_nonneg_right (relNonneg _ _))
  exact abs_sub_le_iff.2 ⟨mulReal U V, by simpa only [supInfCommEq] using mulReal V U⟩
variable (m:GsModel BinIdx)
/-- 由limUnder构造limTop4 -/
def limTop4 (x:PathP MAI):m.M.F := limUnder atTop fun k => m.F (x.pull k)
/-- 验证tendstoGtPull -/
theorem tendstoGtPull (hx:x.IsNonnegativeFil):Tendsto (fun k => m.F (x.pull k)) atTop (𝓝 (limTop4 m x)) :=
  haveI := L2F.completeSpace (L := m.M.Sub Unit)
  (m.cauchyGtPull hx).tendsto_limUnder
/-- 化简得limTop4 m zero=m.F zero -/
theorem evalIff17:limTop4 m zero = m.F zero :=
  tendsto_nhds_unique (tendstoGtPull m leTopMap.zero) (by simpa only [evalIff12] using tendsto_const_nhds)
/-- 把val化为gsReal -/
theorem stepEqNorm2 (hx:x.IsNonnegativeFil) (ne:x ≠ zero) (b:ℝ):val ((limTop4 m x).step b) = gsReal x.norm b := by
  have pos:x.norm ≠ 0 := fun e => ne (hx.1.normIff4.1 e)
  refine L2F.step36 (L := m.M.Sub Unit) m.mass (tendstoGtPull m hx)
    (continuous_iff_continuousAt.2 fun c =>
      (contAtGt2 pos c).comp (continuousAt_const.prodMk continuousAt_id)) (fun c => ?_) b
  refine ((contAtGt2 pos c).tendsto.comp
    ((tendstoGtPull3 hx).prodMk_nhds tendsto_const_nhds)).congr fun k => ?_
  exact (m.rep.stepEqNorm leTopMap m.unifIffRoot (pullA2 hx k) c).symm
/-- 要求IsHomSA含chain及tendsto -/
structure IsHomSA (y:ℕ → PathP BinIdx) (x:PathP MAI):Prop where
  chain:x.IsNonnegativeFil
  tendsto:Tendsto (fun k => m.F (y k)) atTop (𝓝 (limTop4 m x))
  zero:x = zero → ∀ k, y k = zero
/-- 构造IsHomSA所需见证 -/
theorem pullGt (hx:x.IsNonnegativeFil):IsHomSA m (fun k => x.pull k) x :=
  ⟨hx, tendstoGtPull m hx, fun e k => e ▸ evalIff12 k⟩
variable {m} in
/-- 分类证极限为零 -/
theorem IsHomSA.tendstoGtStep2 {y:ℕ → PathP BinIdx} (h:IsHomSA m y x) (b:ℝ) :
    Tendsto (fun k => rkDist ((m.F (y k)).step b) ((limTop4 m x).step b)) atTop (𝓝 0) := by
  by_cases e:x = PathP.zero
  · simpa only [h.zero e, e, evalIff17, valEqZero30] using tendsto_const_nhds
  refine L2F.tendstoGtStep9 (L := m.M.Sub Unit) m.mass h.tendsto ?_
  simp only [stepEqNorm2 m h.chain e]
  exact (contAtGt2 (fun n => e (h.chain.1.normIff4.1 n)) b).comp
    (continuousAt_const.prodMk continuousAt_id)
/-- 选取函数h满足IsRenaming -/
theorem equivGtPull {κ:Type} [Finite κ] {x:κ → PathP MAI} (hx: ∀ i, (x i).IsNonnegativeFil)
    {g:Equiv.Perm (SampSpace MAI)} (hg:IsRenaming g): ∃ h:ℕ → Equiv.Perm (SampSpace BinIdx),
      (∀ k, IsRenaming (h k)) ∧ ∀ i, IsHomSA m (fun k => ((x i).pull k).move (h k)) ((x i).move g) := by
  obtain ⟨I, hI⟩ := hg
  obtain ⟨I', on⟩ := polyNeNum x fun i => (hx i).1
  obtain ⟨h, suppAlg, lim⟩ := m.tendstoGtDist9 (hI.mono (Finset.subset_union_left (s₂ := I')))
  have chain := fun i => leTopMap.move (hx i) ⟨I, hI⟩
  refine ⟨h, suppAlg, fun i => ⟨chain i, (tendstoGtPull m (chain i)).congr_dist
    (lim _ (hx i) ((on i).elimFin Finset.subset_union_right)), fun e k => ?_⟩⟩
  have:x i = PathP.zero := by
    rw [← (hx i).1.normIff4, ← (hx i).1.moveEqNorm ⟨I, hI⟩, (chain i).1.normIff4, e]
  rw [this, evalIff12, evalIff2]
/-- 化简核对Tendsto条件 -/
theorem tendstoGtStep15 {ρ κ:Type} [Fintype ρ] [Fintype κ] (v:Matrix ρ κ ℤ) {x:κ → PathP MAI}
    {y:κ → ℕ → PathP BinIdx} (h: ∀ i, IsHomSA m (y i) (x i)) (a:κ → ℝ) :
    Tendsto (fun k => FMS.rank (colSpan v fun i => (m.F (y i k)).step (a i))) atTop
      (𝓝 (FMS.rank (colSpan v fun i => (limTop4 m (x i)).step (a i)))) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun k => subLeSum7 v _ _) ?_)
  simpa using tendsto_finsetSum Finset.univ fun i _ => (h i).tendstoGtStep2 (a i)
/-- 核对colSpan对秩的影响 -/
theorem moveEqStep2 {ρ κ:Type} [Fintype ρ] [Fintype κ] (v:Matrix ρ κ ℤ) (x:κ → PathP MAI) (a:κ → ℝ)
    (g:Equiv.Perm (SampSpace MAI)) (hx: ∀ i, (x i).IsNonnegativeFil) (hg:IsRenaming g) :
    FMS.rank (colSpan v fun i => (limTop4 m ((x i).move g)).step (a i)) =
      FMS.rank (colSpan v fun i => (limTop4 m (x i)).step (a i)) := by
  obtain ⟨h, suppAlg, approx⟩ := equivGtPull m hx hg
  exact tendsto_nhds_unique ((tendstoGtStep15 m v approx a).congr fun k =>
    m.move v _ a (h k) (fun i => pullA2 (hx i) k) (suppAlg k))
    (tendstoGtStep15 m v (fun i => pullGt m (hx i)) a)
/-- 由sub62推得tendstoGt8 -/
theorem tendstoGt8 {ι:Type} [Fintype ι] (w:sm72 ℚ ({x:PathP MAI // x.IsNonnegativeFil} × ℝ) ι) :
    Tendsto (fun k => FMS.rank (M := m.M) (w.eval (sub62 PathP.IsNonnegativeFil fun x => m.F (x.pull k)))) atTop
      (𝓝 (FMS.rank (M := m.M) (w.eval (sub62 PathP.IsNonnegativeFil (limTop4 m))))) := by
  obtain ⟨l, evalBd⟩ := w.exSub6.{0}
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun k => (subBd (L := m.M.Sub ι) _ _).trans (evalBd _ _ _)) ?_)
  simpa [sub62] using tendsto_list_sum l fun a _ => (pullGt m a.1.2).tendstoGtStep2 a.2
/-- 改写合并幂与和的条件 -/
theorem norm50 {N:Type} [CoordAlph N] [DecidableEq N] {I:Finset N} {x x':PathP N}
    (hc:OnChain I x x'):x.norm^2 = entProfilePair I x x ∧ x.norm*(entProfilePair I x x'/x.norm) = entProfilePair I x x' ∧
      (entProfilePair I x x'/x.norm)^2 + √(entProfilePair I x' x'-(entProfilePair I x x'/x.norm)^2)^2 = entProfilePair I x' x' := by
  have root: √(entProfilePair I x x) = x.norm := by rw [← hc.1.normEqBd, Real.sqrt_sq x.normNonneg]
  exact root ▸ pow56 (hc.1.normEqBd ▸ sq_nonneg _) (hc.2.1.normEqBd ▸ sq_nonneg _) (valBdBd3 hc.1 hc.2.1)
/-- 分类证明tendstoGtPull2 -/
theorem tendstoGtPull2 (hx:x.IsNonnegativeFil) (hx':x'.IsNonnegativeFil) (hc:OnChain I x x') :
    Tendsto (fun k => entProfilePair (MAI.smCard2 k I) (x.pull k) (x'.pull k)/(x.pull k).norm) atTop
      (𝓝 (entProfilePair I x x'/x.norm)) := by
  by_cases e:x.norm = 0
  · have zero: ∀ k, (x.pull k).norm = 0 := fun k => by
      rw [(pullA2 hx k).1.normIff4, hx.1.normIff4.1 e, evalIff12]
    simpa only [e, zero, div_zero] using tendsto_const_nhds
  · exact (tendstoGtSmCard hx hx' hc).div (tendstoGtPull3 hx) e
/-- 用word推出HasGsLaw -/
theorem hxLaw:HasGsLaw PathP.IsNonnegativeFil (limTop4 m) := by
  intro I x x' hx hx' hc p q r hp hq hr a b
  have law: ∀ k, L2F.rankMeas (m.F (x.pull k)) (m.F (x'.pull k)) = mes5 _ _ _ := fun k =>
    have h := norm50 (smPull k hx hx' hc)
    L2F.mesE _ _ fun a b => (real2 _ _ _ a b).trans (m.normal _ _ _ (pullA2 hx k)
      (pullA2 hx' k) (smPull k hx hx' hc) _ _ _ h.1 h.2.1 h.2.2 a b).symm
  obtain ⟨h₁, h₂, h₃⟩ := norm50 hc
  rw [← real2, linCombinationEq (hp.trans h₁.symm) (hq.trans h₂.symm) (hr.trans h₃.symm),
    ← FMS.subCardEq, ← L2F.jointIci]
  congr 1
  refine leContEq (l := atTop) (fun k => L2F.rankMeas (m.F (x.pull k)) (m.F (x'.pull k)))
    (fun a b => ?_) fun f hf bound => ?_
  · have word := tendstoGt8 m ((sm72.gen (⟨x, hx⟩, a)).inf (.gen (⟨x', hx'⟩, b)))
    simp only [sm72.eval, sub62] at word
    simp only [L2F.jointIci]
    exact word
  · have hHx5 := tendstoGtPull2 hx hx' hc
    simp only [law]
    exact tendstoGtTop31 (tendstoGtPull3 hx) hHx5
      ((tendstoGtSmCard hx' hx' (leImp hc.2.1)).sub (hHx5.pow 2)).sqrt hf bound
/-- 把limTop4化为APF.RMA.box -/
theorem tendstoHxEq (I I':Finset MAI) (x x':PathP MAI) (hx:x.IsNonnegativeFil) (hx':x'.IsNonnegativeFil) (on:x.IsFilOn I)
    (hcovA:x'.IsFilOn I') (hd:Disjoint I I'):limTop4 m (x.add x') = (APF.RMA.box (limTop4 m x) (limTop4 m x')) := by
  refine tendsto_nhds_unique (tendstoGtPull m (leTopMap.add hx hx' on hcovA hd))
    (((contGt.tendsto _).comp ((tendstoGtPull m hx).prodMk_nhds (tendstoGtPull m hx'))).congr fun k => ?_)
  rw [pull5]
  exact (m.add _ _ _ _ (pullA2 hx k) (pullA2 hx' k) (pullCard k hx on).2 (pullCard k hx' hcovA).2
    (disjointCard k hd k)).symm
/-- 用prod推出IndepMultiply -/
theorem stepPull:IndepMultiply PathP.IsNonnegativeFil (limTop4 m) := by
  intro I I' hd ι κ _ _ S T hS hT
  obtain ⟨w, rfl, on⟩ := exSmEval hS
  obtain ⟨w', rfl, hcovA⟩ := exSmEval hT
  obtain ⟨v, hvAux⟩ := w.subEqEval w'
  have step: ∀ k {A:Finset MAI} (x:PathP MAI) (a:ℝ), x.IsNonnegativeFil → x.IsFilOn A →
      (m.F (x.pull k)).step a ∈ stepSubspsOn PathP.IsNonnegativeFil m.F (MAI.smCard2 k A) :=
    fun k _ x a hx hA => ⟨_, a, pullA2 hx k, (pullCard k hx hA).2, rfl⟩
  have lim := tendstoGt8 m v
  rw [hvAux m.M.toSMS] at lim
  refine tendsto_nhds_unique (lim.congr fun k => ?_) ((tendstoGt8 m w).mul (tendstoGt8 m w'))
  rw [hvAux m.M.toSMS]
  exact m.prod _ _ (disjointCard k hd k) _ _ (on _ _ _ (step k)) (hcovA _ _ _ (step k))
end APF.CongrUnder
end
end

/- P.M55900 -/
section
open Filter Topology
open scoped BigOperators
noncomputable section
namespace APF.CongrUnder
open PathP
variable {ρ κ ρ' κ':Type}
/-- 以s.v为首项构造pull15 -/
def pull15 (k:ℕ) (s:FCS MAI ρ κ):FCS BinIdx ρ κ := ⟨s.v, fun i => (s.x i).pull k, s.β⟩
/-- 构造pullAdm的见证 -/
theorem pullAdm [DecidableEq ρ] {s:FCS MAI ρ κ} (h:s.IsAdmissible PathP.IsNonnegativeFil) (k:ℕ) :
    (pull15 k s).IsAdmissible PathP.IsNonnegativeFil :=
  ⟨fun i => pullA2 (h.1 i) k, h.2⟩
/-- 把pull15化为blockTriangular -/
theorem pull24 (k:ℕ) (s:FCS MAI ρ κ) (u:Matrix ρ κ' ℤ) (s':FCS MAI ρ' κ') :
    pull15 k (s.blockTriangular u s') = (pull15 k s).blockTriangular u (pull15 k s') := by
  simp only [FCS.blockTriangular, pull15, FCS.mk.injEq, true_and, and_true]
  funext i
  cases i <;> rfl
variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {m:GsModel BinIdx}
  {f:ColFunct BinIdx} {f':ColFunct MAI}
/-- 逐项相加控制距离 -/
theorem distBd230 (hf:BGtAdmSub PathP.IsNonnegativeFil (integratedColRank m.F) f) {v:Matrix ρ κ ℤ} (hvAux:GsReal v)
    {x x':κ → PathP BinIdx} (hx: ∀ i, (x i).IsNonnegativeFil) (hx': ∀ i, (x' i).IsNonnegativeFil) (β:κ → ℝ) :
    dist (f ⟨v, x, β⟩) (f ⟨v, x', β⟩) ≤ ∑ i, dist (m.F (x i)) (m.F (x' i)) := by
  have mulReal: ∀ {x x':κ → PathP BinIdx}, (∀ i, (x i).IsNonnegativeFil) → (∀ i, (x' i).IsNonnegativeFil) →
      f ⟨v, x, β⟩-f ⟨v, x', β⟩ ≤ ∑ i, dist (m.F (x i)) (m.F (x' i)) := fun hx hx' =>
    (hf.coordLeZero leTopMap m.unifIffRoot ⟨v, _, β⟩ _ ⟨hx, hvAux⟩ hx').trans (Finset.sum_le_sum fun i _ =>
      m.rep.subLeNorm m.unifIffRoot (hx i) (hx' i))
  exact abs_sub_le_iff.2 ⟨mulReal hx hx', by simpa only [dist_comm] using mulReal hx' hx⟩
/-- 要求TendstoLim含tendsto等字段 -/
structure TendstoLim (f:ColFunct BinIdx) (f':ColFunct MAI):Prop where
  tendsto: ∀ {ρ κ:Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s:FCS MAI ρ κ), s.IsAdmissible PathP.IsNonnegativeFil →
    Tendsto (fun k => f (pull15 k s)) atTop (𝓝 (f' s))
/-- 由limUnder构造limTop5 -/
def limTop5 (f:ColFunct BinIdx):ColFunct MAI := fun s => limUnder atTop fun k => f (pull15 k s)
/-- 化简得TendstoLim f (limTop5 f) -/
theorem tendstoSeq (hf:BGtAdmSub PathP.IsNonnegativeFil (integratedColRank m.F) f):TendstoLim f (limTop5 f) where
  tendsto s hs := by
    refine CauchySeq.tendsto_limUnder (cauchySeq_iff_tendsto_dist_atTop_0.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun p => distBd230 hf hs.2 (pullAdm hs p.1).1 (pullAdm hs p.2).1 s.β) ?_))
    simpa [pull15] using tendsto_finsetSum Finset.univ fun i _ =>
      cauchySeq_iff_tendsto_dist_atTop_0.1 (m.cauchyGtPull (hs.1 i))
/-- 化简验证TendstoLim -/
theorem tendstoIffZero (m:GsModel BinIdx):TendstoLim (integratedColRank m.F) (integratedColRank (limTop4 m)) where
  tendsto s hs := by
    simp only [diteEqLeftFintypeGt]
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun k => subLeDist8 m.mass hs.2 _ _ s.β) ?_)
    simpa [pull15] using tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_iff_dist_tendsto_zero.1 (tendstoGtPull m (hs.1 i))
namespace TendstoLim
variable (lim:TendstoLim f f')
include lim
/-- 由同余性得f' s=f' s' -/
theorem eq {s:FCS MAI ρ κ} {s':FCS MAI ρ' κ'} (hs:s.IsAdmissible PathP.IsNonnegativeFil) (hs':s'.IsAdmissible PathP.IsNonnegativeFil)
    (h: ∀ k, f (pull15 k s) = f (pull15 k s')):f' s = f' s' :=
  tendsto_nhds_unique ((lim.tendsto s hs).congr h) (lim.tendsto s' hs')
/-- 比较f'在s和s'处 -/
theorem le {s:FCS MAI ρ κ} {s':FCS MAI ρ' κ'} (hs:s.IsAdmissible PathP.IsNonnegativeFil) (hs':s'.IsAdmissible PathP.IsNonnegativeFil)
    (h: ∀ k, f (pull15 k s) ≤ f (pull15 k s')):f' s ≤ f' s' :=
  le_of_tendsto_of_tendsto' (lim.tendsto s hs) (lim.tendsto s' hs') h
/-- 核对mapLabels对f'的影响 -/
theorem move (hf:BGtAdmSub PathP.IsNonnegativeFil (integratedColRank m.F) f) (s:FCS MAI ρ κ) (g:Equiv.Perm (SampSpace MAI))
    (hs:s.IsAdmissible PathP.IsNonnegativeFil) (hg:IsRenaming g):f' (s.mapLabels (PathP.move g)) = f' s := by
  obtain ⟨h, suppAlg, approx⟩ := equivGtPull m hs.1 hg
  have valid:(s.mapLabels (PathP.move g)).IsAdmissible PathP.IsNonnegativeFil := ⟨fun i => (approx i).chain, hs.2⟩
  refine tendsto_nhds_unique (((lim.tendsto _ valid).congr_dist (squeeze_zero (fun _ => dist_nonneg)
    (fun k => distBd230 hf hs.2 (pullAdm valid k).1
      (fun i => leTopMap.move (pullA2 (hs.1 i) k) (suppAlg k)) s.β) ?_)).congr
    fun k => hf.bGt.move _ (h k) (pullAdm hs k) (suppAlg k)) (lim.tendsto s hs)
  simpa [pull15, FCS.mapLabels] using tendsto_finsetSum Finset.univ fun i _ =>
    (tendstoGtPull m (approx i).chain).dist (approx i).tendsto
/-- 用add推出ColumnAxioms -/
theorem bGt (hf:BGtAdmSub PathP.IsNonnegativeFil (integratedColRank m.F) f):ColumnAxioms PathP.IsNonnegativeFil f' where
  add s s' hs hs' := by
    refine tendsto_nhds_unique ((lim.tendsto _ (hs.mprA hs')).congr fun k => ?_)
      ((lim.tendsto s hs).add (lim.tendsto s' hs'))
    rw [FCS.directSum, pull24]
    exact hf.bGt.add _ _ (pullAdm hs k) (pullAdm hs' k)
  diag x β hx := tendsto_nhds_unique ((lim.tendsto _ (FCS.admA hx β)).congr fun k =>
    hf.bGt.diag _ β fun j => pullA2 (hx j) k) tendsto_const_nhds
  mono s s' p p' q hs hs' e e' hvAux hq := lim.le hs' hs fun k =>
    hf.bGt.mono _ _ p p' q (pullAdm hs k) (pullAdm hs' k) e e' hvAux fun i i' hi =>
      ⟨congrArg (pull k) (hq i i' hi).1, (hq i i' hi).2⟩
  triangular s u s' hs hs' hb := lim.le (hs.mprA hs') hb fun k => by
    have valid := pullAdm hb k
    rw [pull24] at valid
    rw [FCS.directSum, pull24, pull24]
    exact hf.bGt.triangular _ u _ (pullAdm hs k) (pullAdm hs' k) valid
  move s g hs hg := lim.move hf s g hs hg
  context s I I' x' hs on hx' hcovA hd :=
    lim.eq ⟨fun i => leTopMap.add (hs.1 i) hx' (on i) hcovA hd, hs.2⟩ hs fun k => by
      simpa only [pull15, FCS.mapLabels, pull5] using hf.bGt.context _ _ _ _ (pullAdm hs k)
        (fun i => (pullCard k (hs.1 i) (on i)).2) (pullA2 hx' k) (pullCard k hx' hcovA).2 (disjointCard k hd k)
  raise s c hs := tendsto_nhds_unique
    ((lim.tendsto (s.withShifts fun i => s.β i+c) hs).congr fun k => hf.bGt.raise _ c (pullAdm hs k))
    ((lim.tendsto s hs).add_const _)
end TendstoLim
/-- 构造PrAxioms所需见证 -/
theorem limPrGt (m:GsModel BinIdx):PrAxioms PathP.IsNonnegativeFil (integratedColRank (limTop4 m)) fun ℓ => limTop5 (m.Δ ℓ) :=
  have lim := tendstoIffZero m
  have pr34: ∀ ℓ:ℕ, ℓ.Prime → TendstoLim (m.Δ ℓ) (limTop5 (m.Δ ℓ)) :=
    fun _ hℓ => tendstoSeq (m.unifIffRoot.letIBGt hℓ)
  { colFun := fun ℓ hℓ => (pr34 ℓ hℓ).bGt (m.unifIffRoot.letIBGt hℓ)
    prime := fun ℓ hℓ _ _ _ _ _ _ _ i hs hs' => (pr34 ℓ hℓ).eq hs' hs fun k =>
      m.primeDefectAxioms.prime ℓ hℓ _ i (pullAdm hs k) (pullAdm hs' k)
    le := fun ℓ hℓ _ _ _ _ _ s hs => le_of_tendsto_of_tendsto' ((pr34 ℓ hℓ).tendsto s hs) (lim.tendsto s hs)
      fun k => m.primeDefectAxioms.le ℓ hℓ _ (pullAdm hs k)
    star := fun s hs P hP ε hε => by
      obtain ⟨sh, w, share, cardBd3, dimA⟩ := sumBd28 atTop s.v s.β
        (fun k β => integratedColRank m.F (pull15 k (s.withShifts β))) (fun β => integratedColRank (limTop4 m) (s.withShifts β))
        (fun k => ∑ ℓ ∈ P, Real.log ℓ*(integratedColRank m.F (pull15 k s)-m.Δ ℓ (pull15 k s)))
        (∑ ℓ ∈ P, Real.log ℓ*(integratedColRank (limTop4 m) s-limTop5 (m.Δ ℓ) s)) (fun β => lim.tendsto (s.withShifts β) hs)
        (tendsto_finsetSum _ fun ℓ hℓ => ((lim.tendsto s hs).sub ((pr34 ℓ (hP ℓ hℓ)).tendsto s hs)).const_mul _)
        (.of_forall fun k => m.primeDefectAxioms.star _ (pullAdm hs k) P hP)
      exact ⟨sh, w, share, cardBd3, dimA.trans (le_add_of_nonneg_right hε.le)⟩ }
end APF.CongrUnder
end
end

/- P.M17735 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
/-- 高斯模型中GsModel MAI非空 -/
theorem GsModel.nonempbin (m:GsModel BinIdx):Nonempty (GsModel MAI) :=
  ⟨⟨m.M, m.mass, CongrUnder.limTop4 m, CongrUnder.moveEqStep2 m, CongrUnder.hxLaw m, CongrUnder.tendstoHxEq m, CongrUnder.stepPull m,
    fun ℓ => CongrUnder.limTop5 (m.Δ ℓ), CongrUnder.limPrGt m⟩⟩
end APF
end
end

/- P.M94333 -/
section
open MeasureTheory Filter Topology Set
open scoped BigOperators
noncomputable section
namespace APF.AntitoneIoi
variable (Z:PowModel) {ℓ:ℕ} (hℓ:ℓ.Prime) (R:ClZero PathP.FSF (Z.Δ ℓ)) (hp:ValBd PathP.FSF (Z.Δ ℓ))
  {ρ κ:Type} [Fintype ρ] [Fintype κ]
include hℓ hp
/-- 推出R.T.IsPure (R.mvPEqLam x β) -/
theorem norm6 {x:PathP MAI} (hx:x.FSF) (β:ℝ):R.T.IsPure (R.mvPEqLam x β) :=
  (R.norm6 evalIffMap (Z.model.primeDefectAxioms.colFun ℓ hℓ) hp hx β).1
/-- 构造smsBd10的见证 -/
theorem smsBd10 (v:Matrix ρ κ ℤ) {x:κ → PathP MAI} (hx: ∀ i, (x i).FSF) (b:κ → ℝ) :
    SMS.Sub.isUnitGtElim v (fun i => R.mvPEqLam (x i) (b i)) ∈ R.T.C ρ ∧
      SMS.Sub.isUnitGtElim v (fun i => R.mvPEqLam (x i) (b i)) ≤ R.T.o.pow ρ :=
  ⟨CSys.smsMem2 v fun i => (norm6 Z hℓ R hp (hx i) _).1,
    supLeLe v fun i => (norm6 Z hℓ R hp (hx i) _).2.1.trans (SMS.Sub.nId _).le⟩
/-- 双向比较，将积分化为Z.J s -/
theorem inrBd12 [DecidableEq ρ] {s:FCS MAI ρ κ} (hs:s.IsAdmissible PathP.FSF) :
    ∫ b, (R.T.locRank (R.T.inrBd (R.sub19 s b))-if b < 0 then (Fintype.card ρ:ℝ) else 0) = Z.J s := by
  obtain ⟨int, normLeEval⟩ := R.intgPos evalIffMap (Z.model.primeDefectAxioms.colFun ℓ hℓ) hp s hs
  have valid: ∀ {ξ:ℝ}, 0 < ξ → (s.evalIff ξ).IsAdmissible PathP.FSF :=
    fun hξ => ⟨fun i => evalIffMap.scale (hs.1 i) hξ, hs.2⟩
  refine le_antisymm ?_ ?_
  ·
    have pos: ∀ n:ℕ, (0:ℝ) < n+1 := fun n => n.cast_add_one_pos
    have mem := fun b => smsBd10 Z hℓ R hp s.v hs.1 fun i => b-s.β i
    refine le_of_tendsto' (integral_tendsto_of_tendsto_of_monotone (fun n:ℕ => (normLeEval _ 1 (pos n) one_pos).1) int
      (.of_forall fun b n n' h => ?_) (.of_forall fun b => ?_)) fun n => aLeB6 fun ξ hξ =>
        (normLeEval _ ξ (pos n) hξ).2.1.trans ((Z.model.primeDefectAxioms.le ℓ hℓ _ (valid hξ)).trans (Z.model.scale s ξ hξ hs).le)
    · exact sub_le_sub_right (monotoneGtIoi (mem b).1 (mem b).2 (pos n) (pos n') (by simpa using h)) _
    · exact ((CSys.inrBdBd (mem b).1 (mem b).2).2.2.comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).sub_const _
  ·
    obtain ⟨C, hC⟩ := matLeLam s.v
    refine aLeB6 (C := C/Real.log ℓ) fun ξ hξ => le_trans ?_ (normLeEval 1 ξ one_pos hξ).2.2
    rw [← Z.model.scale s ξ hξ hs, sub_le_comm, le_div_iff₀' (Real.log_pos (by exact_mod_cast hℓ.one_lt))]
    exact logLeC2 Z hℓ (valid hξ) hC
variable (v:Matrix ρ κ ℤ) {x:κ → PathP MAI} (hx: ∀ i, (x i).FSF) (b:κ → ℝ)
omit hℓ hp in
variable (x) in
/-- 用局部秩定义inrBdSubmSys -/
def inrBdSubmSys (t:ℝ):ℝ := R.T.locRank (R.T.inrBd (SMS.Sub.isUnitGtElim v fun i => R.mvPEqLam (x i) (t+b i)))
omit hℓ hp in
variable (x) in
/-- 用秩定义stepA6 -/
def stepA6 (t:ℝ):ℝ := FMS.rank (M := Z.M) (SMS.Sub.isUnitGtElim (matZ ℚ v) fun i => (Z.F (x i)).step (t+b i))
include hx
/-- inrBdSubmSys反单调 -/
theorem antitone11:Antitone (inrBdSubmSys Z R v x b) := fun _ _ h =>
  inrBdBd3 (smsBd10 Z hℓ R hp v hx _).1 (smsBd10 Z hℓ R hp v hx _).1 (smsBd10 Z hℓ R hp v hx _).2
    (iSupMonoLe v fun i => R.antitone4 evalIffMap (Z.model.primeDefectAxioms.colFun ℓ hℓ) hp (hx i) (add_le_add h le_rfl))
omit hℓ hp hx in
/-- 中心极限中stepA6反单调 -/
theorem antitoneStep:Antitone (stepA6 Z v x b) := fun _ _ h =>
  FMS.powSucc (iSupMonoLe _ fun i => (Z.F (x i)).anti (add_le_add h le_rfl))
/-- 用和式控制差 -/
theorem subLeNorm3 {ε:ℝ} (hε:0 < ε):inrBdSubmSys Z R v x b (-ε)-inrBdSubmSys Z R v x b 0 ≤
    ∑ i, (gsReal (x i).norm (b i-ε)-gsReal (x i).norm (b i)) := by
  have hf := Z.model.primeDefectAxioms.colFun ℓ hℓ
  refine (inrLeSum v (fun i => norm6 Z hℓ R hp (hx i) _) (fun i => norm6 Z hℓ R hp (hx i) _)
    fun i => R.antitone4 evalIffMap hf hp (hx i) (by linarith)).trans_eq ?_
  simp only [(R.norm6 evalIffMap hf hp (hx _) _).2, zero_add, neg_add_eq_sub]
omit hℓ hp in
/-- 用和式控制差 -/
theorem stepLeNorm {ε:ℝ} (hε:0 < ε):stepA6 Z v x b (-ε)-stepA6 Z v x b 0 ≤
    ∑ i, (gsReal (x i).norm (b i-ε)-gsReal (x i).norm (b i)) := by
  refine (eNNRealToRealSum _ fun i => (Z.F (x i)).anti (by linarith)).trans_eq ?_
  simp only [Z.rep.stepEqNorm evalIffMap Z.model (hx _), zero_add, neg_add_eq_sub]
section Cut
variable [DecidableEq ρ]
omit hℓ hp hx in
variable (x) in
/-- 组合FCS数据得到evRange -/
def evRange (δ:ℝ):FCS MAI ρ (κ ⊕ ρ) :=
  ⟨Matrix.fromCols v 1, Sum.elim x fun _ => PathP.zero, Sum.elim (fun i => -b i) fun _ => δ⟩
omit hℓ hp [Fintype ρ] [Fintype κ] in
/-- 构造adm10的见证 -/
theorem adm10 (δ:ℝ):(evRange v x b δ).IsAdmissible PathP.FSF :=
  ⟨by rintro (i | j); exacts [hx i, evalIffMap.zero], fun j => ⟨.inr j, fun _ => Matrix.one_apply⟩⟩
/-- 分类，把局部秩化为基数 -/
theorem inrEqCard2 (δ t:ℝ):R.T.locRank (R.T.inrBd (R.sub19 (evRange v x b δ) t)) =
    if t ≤ δ then (Fintype.card ρ:ℝ) else inrBdSubmSys Z R v x b t := by
  rw [ClZero.sub19, evRange, matEqInl4 v fun _ => R.evalIffEqBot2 evalIffMap (Z.model.primeDefectAxioms.colFun ℓ hℓ) hp (t-δ)]
  simp only [Sum.elim_inl, sub_neg_eq_add, sub_nonpos]
  split_ifs
  · rw [sup_eq_right.2 (smsBd10 Z hℓ R hp v hx _).2, inrEqCard]
  · rw [SMS.Sub.subEqBot8, sup_bot_eq, inrBdSubmSys]
omit hℓ hp hx in
/-- 分类，将stepCard化为差 -/
theorem stepCardEqCard (δ t:ℝ):stepCard (evRange v x b δ).v (fun i => Z.F ((evRange v x b δ).x i)) (evRange v x b δ).β t =
    (if t ≤ δ then (Fintype.card ρ:ℝ) else stepA6 Z v x b t)-if t < 0 then (Fintype.card ρ:ℝ) else 0 := by
  have e:matZ ℚ (Matrix.fromCols v (1:Matrix ρ ρ ℤ)) = Matrix.fromCols (matZ ℚ v) 1 := by
    rw [matZ, Matrix.fromCols_map, Matrix.map_one _ Int.cast_zero Int.cast_one]
  rw [stepCard, sms5, evRange, e, matEqInl4 (V := (Z.F PathP.zero).step (t-δ)) _ fun _ => rfl,
    Z.rep.zero, L2F.stepEqBot]
  simp only [Sum.elim_inl, sub_neg_eq_add, sub_nonpos]
  congr 1
  split_ifs
  · rw [SMS.Sub.subEqTop3, sup_top_eq, FMS.rankmass, Z.rep.mass, mul_one]
  · rw [SMS.Sub.subEqBot8, sup_bot_eq, stepA6]
/-- 由inrEqCard2推得intEqStep -/
theorem intEqStep {s t:ℝ} (h:s ≤ t) :
    ∫ r in s..t, inrBdSubmSys Z R v x b r = ∫ r in s..t, stepA6 Z v x b r := by
  refine int11 (e := fun t => if t < 0 then (Fintype.card ρ:ℝ) else 0) (m := Fintype.card ρ)
    (antitone11 Z hℓ R hp v hx b) (antitoneStep Z v b) (fun δ => ?_) (fun δ => ?_) (fun δ => ?_) h
  · simpa only [inrEqCard2 Z hℓ R hp v hx] using
      (R.intgPos evalIffMap (Z.model.primeDefectAxioms.colFun ℓ hℓ) hp _ (adm10 v hx b δ)).1
  · simp only [← stepCardEqCard]
    exact intg2 Z.rep.mass (adm10 v hx b δ).2 _ _
  · simp only [← stepCardEqCard, ← inrEqCard2 Z hℓ R hp v hx]
    rw [inrBd12 Z hℓ R hp (adm10 v hx b δ), ← Z.rep.deg _ (adm10 v hx b δ), diteEqLeftFintypeGt, jd]
end Cut
/-- 把inrBdSubmSys化为stepA6 -/
theorem step46:inrBdSubmSys Z R v x b 0 = stepA6 Z v x b 0 := by
  classical
  have tail := tendsto_finsetSum Finset.univ fun i _ =>
    (tendstoGtSub (x i).norm (b i)).sub_const (gsReal (x i).norm (b i))
  simp only [sub_self, Finset.sum_const_zero] at tail
  exact le_antisymm
    (limAddLe (antitone11 Z hℓ R hp v hx b) (antitoneStep Z v b)
      (intEqStep Z hℓ R hp v hx b) tail fun _ => stepLeNorm Z v hx b)
    (limAddLe (antitoneStep Z v b) (antitone11 Z hℓ R hp v hx b)
      (fun h => (intEqStep Z hℓ R hp v hx b h).symm) tail fun _ => subLeNorm3 Z hℓ R hp v hx b)
end APF.AntitoneIoi
end
end

/- P.M12870 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u
namespace PowModel
variable (Z:PowModel)
/-- 把Z.Δ化为Z.J -/
theorem withLpE {ℓ:ℕ} (hℓ:ℓ.Prime) (R:ClZero PathP.FSF (Z.Δ ℓ)) {x x':PathP MAI} (hx:x.FSF)
    (hx':x'.FSF) (ϑ:ℝ):Z.Δ ℓ (FCS.twoTest x x' ϑ) = Z.J (FCS.twoTest x x' ϑ) := by
  rcases le_total 0 ϑ with hValuePos_4 | hValuePos_4
  · exact AntitoneIoi.hxModelEq Z hℓ R hx hx' hValuePos_4
  · rw [AntitoneIoi.add245 (Z.model.primeDefectAxioms.colFun ℓ hℓ) hx hx', AntitoneIoi.add245 Z.model.colFun hx hx',
      AntitoneIoi.hxModelEq Z hℓ R hx' hx (neg_nonneg.2 hValuePos_4)]
/-- 推出ValBd PathP.FSF (Z.Δ ℓ) -/
theorem hxModel {ℓ:ℕ} (hℓ:ℓ.Prime) (R:ClZero PathP.FSF (Z.Δ ℓ)):ValBd PathP.FSF (Z.Δ ℓ) :=
  fun I x x' ϑ hx hx' hc => (Z.withLpE hℓ R hx hx' ϑ).trans (Z.model.pair I x x' ϑ hx hx' hc)
/-- 把局部秩化为秩 -/
theorem inrEqStep {ℓ:ℕ} (hℓ:ℓ.Prime) (R:ClZero PathP.FSF (Z.Δ ℓ)) {ρ κ:Type} [Fintype ρ] [Fintype κ]
    (v:Matrix ρ κ ℤ) (x:κ → PathP MAI) (b:κ → ℝ) (hx: ∀ i, (x i).FSF) :
    R.T.locRank (R.T.inrBd (SMS.Sub.isUnitGtElim v fun i => R.mvPEqLam (x i) (b i))) =
      FMS.rank (colSpan v fun i => (Z.F (x i)).step (b i)) := by
  simpa only [AntitoneIoi.inrBdSubmSys, AntitoneIoi.stepA6, zero_add, sms5] using AntitoneIoi.step46 Z hℓ R (Z.hxModel hℓ R) v hx b
end PowModel
end APF
end
end

/- P.M01068 -/
section
open Finset
noncomputable section
namespace APF.FlatR.IsLeftNodeTh
variable {B Z W V Z₀ W₀:Type} {X X₀:V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [Fintype W₀] {D:NodePosSigma B}
/-- 逐分支定义inlInr59 -/
def inlInr59 (hz:Q D → Prop): ∀ p, (∀ v, X₀ v) × (B → Z₀) × (B → W₀) → setoidMem X₀ (fun _:Q D => Z₀ × W₀) p → ℚ
  | .inl v, h, x => adjTop (x = h.1 v)
  | .inr q, h, x => adjTop (q.isLeft → x.2 = h.2.2 (mulEqZero D q))*adjTop (hz q → x.1 = h.2.1 (mulEqZero D q))
/-- 由mvDvdDiagonal构造mvPIffEval2 -/
def mvPIffEval2 (T₀:FamA B Z₀ W₀ V X₀) (hz:Q D → Prop):(∀ p, setoidMem X₀ (fun _:Q D => Z₀ × W₀) p) → ℚ :=
  mvDvdDiagonal (fun h => T₀ h.2.1 h.2.2 h.1) (inlInr59 hz)
variable (T₀:FamA B Z₀ W₀ V X₀)
/-- 验证积满足mvPIffEval2 -/
theorem inrGtInl (x: ∀ p, setoidMem X₀ (fun _:Q D => Z₀ × W₀) p):mvPIffEval2 T₀ (fun q => q.isLeft) x =
    ∑ z:B → Z₀, ∑ w:B → W₀, adjTop (∀ a, x (.inr (.inl a)) = (z (D.node a), w (D.node a))) *
      T₀ z w fun v => x (.inl v) := by
  rw [mvPIffEval2, mvDvdDiagonal, Fintype.sum_prod_type, Fintype.sum_eq_single (fun v => x (.inl v)) fun ξ hξ => ?_,
    Fintype.sum_prod_type]
  · refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => ?_
    simp only [Fintype.prod_sum_type (α₁ := V), inlInr59, ← smEqMul, prodId, implies_true, true_and]
    rw [mul_comm]
    congr 1
    exact propextExactsEq ⟨fun k a => Prod.ext ((k (.inl a)).2 rfl) ((k (.inl a)).1 rfl), fun k => Sum.forall.2
      ⟨fun a => ⟨fun _ => congrArg Prod.snd (k a), fun _ => congrArg Prod.fst (k a)⟩,
        fun _ => ⟨nofun, nofun⟩⟩⟩
  · obtain ⟨v, hvAux⟩ := Function.ne_iff.1 hξ
    exact sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inl v)) (valEqZero9 hvAux.symm))
omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X₀ v)] in
/-- 验证积满足T₀.inrNode -/
theorem inr18 (x: ∀ p, setoidMem X₀ (fun _:D.A => Z₀ × W₀) p):T₀.inrNode D.node x =
    ∑ z:B → Z₀, ∑ w:B → W₀, adjTop (∀ a, x (.inr a) = (z (D.node a), w (D.node a))) *
      T₀ z w fun v => x (.inl v) := by
  simp only [FamA.inrNode, adjTop, ite_mul, one_mul, zero_mul]
/-- 逐分支定义cardBd -/
def cardBd {Y:V → Type} {M:Type} :
    ∀ p:V ⊕ Q D, (∀ p':V ⊕ D.A, setoidMem Y (fun _ => M) p') → setoidMem Y (fun _:Q D => M) p
  | .inl v, z => z (.inl v)
  | .inr q, z => z (.inr (Sum.elim id (Sum.elim D.submatEqMul D.submatEqMul) q))
/-- 用loc11推出RatTens -/
theorem pushInl:RatTens (push (Sum.map id Sum.inl) (T₀.inrNode D.node)) (mvPIffEval2 (D := D) T₀ fun _ => True) := by
  refine RatTens.trans (T := mvPIffEval2 T₀ fun q => q.isLeft)
    (RatTens.sub' cardBd fun z => by rw [inrGtInl, push, inr18]; rfl) ?_
  refine mulSumComm (Equiv.refl _) (fun _ => rfl) ?_
  rintro (v | a | j)
  · exact Loc.loc11 id fun _ _ _ => rfl
  · exact Loc.loc11 id fun _ _ _ => by simp [inlInr59]
  · exact Loc.mprA (fun _ _ => 1) (fun (x:Z₀ × W₀) ι => (ι, x.2)) fun h _ x => by
      simpa [inlInr59] using (sum95 (h.2.1 (mulEqZero D (.inr j))) fun _ => 1).symm
omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X₀ v)] in
/-- 逐点证T₀.inrNode非零 -/
theorem nodeNeZero (hD:Function.Surjective D.node) (h0:T₀ ≠ 0):T₀.inrNode D.node ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨ξ, hξ⟩ := Function.ne_iff.1 hw
  refine Function.ne_iff.2 ⟨fun p => match p with
    | .inl v => ξ v
    | .inr a => (z (D.node a), w (D.node a)), ?_⟩
  rw [inr18, Fintype.sum_eq_single z fun z' hz' => ?_, Fintype.sum_eq_single w fun w' hw' => ?_]
  · simpa using hξ
  · exact mul_eq_zero_of_left (valEqZero9 fun k => hw' (funext (hD.forall.2 fun a => (congrArg Prod.snd (k a)).symm))) _
  · exact sum_eq_zero fun _ _ => mul_eq_zero_of_left
      (valEqZero9 fun k => hz' (funext (hD.forall.2 fun a => (congrArg Prod.fst (k a)).symm))) _
variable (t:SignVal D Z W) (T:FamA B Z W V X)
/-- 逐分支定义inrId -/
def inrId: ∀ p, (∀ v, X v) × ContDifferentiable t → setoidMem X (fun _:Q D => PriorityLeEqTrueClass t × PostCarrier t) p → ℚ
  | .inl v, h, x => adjTop (x = h.1 v)
  | .inr q, h, x => evalEqUniv t (Elim4 univ q) q (loc2 t q h.2) x.1 x.2
/-- 由mvDvdDiagonal构造arActA -/
def arActA:(∀ p, setoidMem X (fun _:Q D => PriorityLeEqTrueClass t × PostCarrier t) p) → ℚ := mvDvdDiagonal (fun h => postA t T h.2.1 h.1) (inrId t)
/-- 逐分支定义inlInr104 -/
def inlInr104: ∀ p, setoidMem X t.setoidMem3 p → setoidMem X (fun _:Q D => PriorityLeEqTrueClass t × PostCarrier t) p
  | .inl _, x => x
  | .inr (.inl _), x => ((x, Classical.arbitrary _), Classical.arbitrary _)
  | .inr (.inr (.inl j)), x => (Classical.arbitrary _, Function.update (Classical.arbitrary (PostCarrier t)) j x)
  | .inr (.inr (.inr _)), x => ((Classical.arbitrary _, x), Classical.arbitrary _)
omit [Fintype B] [DecidableEq B] [Fintype Z] in
/-- 分情形，把evalEqUniv化为adjTop -/
theorem univInl3 (a:D.A) (l l':t.FrameH) (m:t.TrdegOverCondition) (o:PostCarrier t) :
    evalEqUniv t (Elim4 univ (.inl a)) (.inl a) (l, m) (l', m) o = adjTop (D.optionA a = none → l' = l) := by
  cases h:D.optionA a with
  | none => rw [iteEqRightEq t (by simp [Elim4, elim24, h])]; simp
  | some i => rw [postE t ⟨i, mem_univ i, h⟩]; simp [post]
/-- 逐项，把t.recA T x化为arActA -/
theorem arAct21 (x: ∀ p, setoidMem X t.setoidMem3 p):t.recA T x = arActA t T fun p => inlInr104 t p (x p) := by
  rw [arActA, mvDvdDiagonal, Fintype.sum_prod_type, Fintype.sum_eq_single (fun v => x (.inl v)) fun ξ hξ => ?_,
    Fintype.sum_prod_type, SignVal.recA]
  · refine sum_congr rfl fun l _ => ?_
    rw [Fintype.sum_eq_single (fun j => x (.inr (.inr (.inr j)))) fun m hm => ?_]
    · simp only [Fintype.prod_sum_type, inrId, inlInr104, univInl3, postE t (elimIff.2 (mem_univ _)),
        iteEqRightEq t notInr, prodId, post, loc2, Function.update_self, prod_const_one, one4, postA]
      split_ifs with hx
      · rw [one2 hx]
        ring
      · rw [valEqZero9 hx]
        ring
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hm
      refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inr (.inr (.inr j)))) ?_)
      exact (iteEqRightEq t notInr ..).trans (valEqZero9 fun k => hj (congrArg Prod.snd k).symm)
  · obtain ⟨v, hvAux⟩ := Function.ne_iff.1 hξ
    exact sum_eq_zero fun _ _ => mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (Sum.inl v)) (valEqZero9 hvAux.symm))
/-- 推出RatTens (t.recA T) (arActA t T) -/
theorem arActAux7:RatTens (t.recA T) (arActA t T) := RatTens.sub' (inlInr104 t) (arAct21 t T)
end APF.FlatR.IsLeftNodeTh
end
end
