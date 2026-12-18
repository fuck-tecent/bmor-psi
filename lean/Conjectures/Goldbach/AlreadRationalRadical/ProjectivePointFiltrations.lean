import Conjectures.Goldbach.AlreadRationalRadical.ParallelogramBounds
import Conjectures.Goldbach.AlreadRationalRadical.ProjectiveFactorization
import Conjectures.Goldbach.AlreadRationalRadical.FiniteFieldActions

/-! 比较点与超平面模型的滤过，研究相容性和无穷远点处的极限。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M33961 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0 BinFm Matrix
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- SAZeroStab含U及V -/
structure SAZeroStab (M:FMS.{0} K) extends SASupp2 M where
  U:ℕ → M.toSMS.saEnd
  V:ℕ → M.toSMS.saEnd
  u:K → M.toSMS.saEnd
  v:K → M.toSMS.saEnd
  U_zero:U 0 = 1
  valueEqZero_93:V 0 = 1
  natDegreeLeD: ∀ i (l:ℕ), π i*U l = U l*π (i+l)
  hAddEqMul: ∀ i (l:ℕ), π (i+l)*V l = V l*π i
  hAddEqPow: ∀ α i (l:ℕ), π i*u α*π (i+l) = α^l • (U l*π (i+l))
  updateMembership: ∀ α i j, j < i → π i*u α*π j = 0
  hAddEqPow_2: ∀ β i (l:ℕ), π (i+l)*v β*π i = β^l • (V l*π i)
  hMulEqZero: ∀ β i j, i < j → π i*v β*π j = 0
  addEqMul_3: ∀ α β, u (α+β) = u α*u β
  hAddEqMul_2: ∀ α β, v (α+β) = v α*v β
  join: ∀ i, (toSASupp2.oneLeRk i).sub3 (u 1) = (toSASupp2.valStrictBd2 (-i)).sub3 (v 1)
/-- 定义DerMid -/
def SAZeroStab.DerMid (S:SAZeroStab M) (T:M.Sub Unit):Prop := (∀ i, Stab (S.π i) T) ∧ ∀ l, Stab (S.U l) T ∧ Stab (S.V l) T
/-- SpecOne含ρ及hRange2 -/
structure SpecOne (M:FMS.{0} K) extends SAZeroStab M where
  ρ:SpecialLinearGroup (Fin 2) K →* M.toSMS.saEndˣ
  hRange2: ∀ α, (ρ (specGroup3 α)).1 = u α
  hRangeE: ∀ β, (ρ (specGroup β)).1 = v β
  hIcoE: ∀ t:Kˣ, (ρ (specGroup2 t)).1 = toSASupp2.instMulIdCard fun i => (t:K)^(-2*i-1)
/-- 由矩阵给出特殊线性群元 -/
def specGroup4 (s:OnePoint K):SpecialLinearGroup (Fin 2) K := s.elim ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩ specGroup3
/-- 由saStep构造isWtIffFilter -/
def SpecOne.isWtIffFilter (S:SpecOne M) (s:OnePoint K):M.F := saStep (S.ρ (specGroup4 s)) S.toSASupp2.valA2
/-- 选取满足条件的stab2 -/
def stab2 (K:Type) [Field K] (a b:ℤ) (n:ℕ):ℤ → K := fun i => ((Ring.choose (a*i+b) n:ℤ):K)
end APF.ResGeo
end
end

/- P.M41085 -/
section
open scoped BigOperators
noncomputable section
namespace APF.ResGeo
open SMS
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 由同余性得c l=0 -/
theorem valEqZero606 [Infinite K] {V:Type*} [AddCommGroup V] [Module K V] {n:ℕ} {c:ℕ → V}
    (h: ∀ α:K, ∑ l ∈ Finset.range n, α^l • c l = 0) {l:ℕ} (hl:l < n):c l = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => ?_
  have zero:(∑ l ∈ Finset.range n, Polynomial.monomial l (φ (c l))) = 0 := by
    refine Polynomial.zero_of_eval_zero _ fun α => ?_
    simpa [Polynomial.eval_finsetSum, mul_comm] using congrArg φ (h α)
  simpa [Polynomial.coeff_monomial, Finsupp.single_apply, hl] using congrArg (fun P : Polynomial K => P.coeff l) zero
/-- 要求SAStab含sign及zero -/
structure SAStab (G:SASupp2 M) (ε:ℤ) (U:ℕ → M.toSMS.saEnd) (u:K → M.toSMS.saEnd):Prop where
  sign:ε = 1 ∨ ε = -1
  zero:U 0 = 1
  deg: ∀ i (l:ℕ), G.π i*U l = U l*G.π (i+ε*l)
  detCol: ∀ α i (l:ℕ), G.π i*u α*G.π (i+ε*l) = α^l • (U l*G.π (i+ε*l))
  off: ∀ α i j, ε*(j-i) < 0 → G.π i*u α*G.π j = 0
  add: ∀ α β, u (α+β) = u α*u β
/-- 改写得SAStab S.toSASupp2 1 S.U S.u -/
theorem SAZeroStab.signInl (S:SAZeroStab M):SAStab S.toSASupp2 1 S.U S.u where
  sign := .inl rfl
  zero := S.U_zero
  deg i l := by rw [one_mul, S.natDegreeLeD]
  detCol α i l := by rw [one_mul, S.hAddEqPow]
  off α i j h := S.updateMembership α i j (by omega)
  add := S.addEqMul_3
/-- 推出SAStab S.toSASupp2 (-1) S.V S.v -/
theorem SAZeroStab.signInr (S:SAZeroStab M):SAStab S.toSASupp2 (-1) S.V S.v where
  sign := .inr rfl
  zero := S.valueEqZero_93
  deg i l := by simpa using S.hAddEqMul (i + -1*l) l
  detCol α i l := by simpa using S.hAddEqPow_2 α (i + -1*l) l
  off α i j h := S.hMulEqZero α i j (by omega)
  add := S.hAddEqMul_2
namespace SAStab
variable {G:SASupp2 M} {ε:ℤ} {U:ℕ → M.toSMS.saEnd} {u:K → M.toSMS.saEnd} (h:SAStab G ε U u)
include h
/-- 验证和满足ε -/
theorem cases (i j:ℤ):ε*(j-i) < 0 ∨ ∃ l:ℕ, j = i+ε*l := by
  rcases lt_or_ge (ε*(j-i)) 0 with hlt | hgeAux
  · exact .inl hlt
  · refine .inr ⟨(ε*(j-i)).toNat, ?_⟩
    rw [Int.toNat_of_nonneg hgeAux]
    rcases h.sign with rfl | rfl <;> ring
/-- 化简得G.π i*u α*G.π i=G.π i -/
theorem wittVec3 (α:K) (i:ℤ):G.π i*u α*G.π i = G.π i := by
  simpa [h.zero] using h.detCol α i 0
/-- 分情形证整数运算得u 0=1 -/
theorem valLeGam:u 0 = 1 := by
  refine G.fEqG3 fun i j => ?_
  rw [mul_one]
  rcases h.cases i j with hlt | ⟨l, rfl⟩
  · rw [h.off _ _ _ hlt, G.suppE i j (by rintro rfl; simp at hlt)]
  · rcases l with _ | l
    · simp [h.wittVec3, G.idem]
    · rw [h.detCol, zero_pow l.succ_ne_zero, zero_smul, G.suppE]
      rcases h.sign with rfl | rfl <;> omega
/-- 由val和inv构造mvPE -/
def mvPE (α:K):M.toSMS.saEndˣ where
  val := u α
  inv := u (-α)
  val_inv := by rw [← h.add, add_neg_cancel, h.valLeGam]
  inv_val := by rw [← h.add, neg_add_cancel, h.valLeGam]
/-- 用外延性，将h.mvPE化为积 -/
theorem isUnit6 (α β:K):h.mvPE (α+β) = h.mvPE α*h.mvPE β := Units.ext (h.add α β)
/-- 用外延性得h.mvPE 0=1 -/
theorem one79:h.mvPE 0 = 1 := Units.ext h.valLeGam
/-- 把mvPE的负输入化为求逆 -/
theorem unitsEq (α:K):h.mvPE (-α) = (h.mvPE α)⁻¹ := Units.ext rfl
/-- 由mul278推得mul306 -/
theorem mul306 {τ:ℤ → K} {t:K} (hτ: ∀ i (l:ℕ), τ (i+ε*l) = τ i*t^l) (α:K) :
    G.instMulIdCard τ*u (α*t) = u α*G.instMulIdCard τ := by
  refine G.fEqG3 fun i j => ?_
  rw [G.mul278, G.mul263]
  rcases h.cases i j with hlt | ⟨l, rfl⟩
  · rw [h.off _ _ _ hlt, h.off _ _ _ hlt, smul_zero, smul_zero]
  · rw [h.detCol, h.detCol, smul_smul, smul_smul, hτ, mul_pow]
    congr 1
    ring
/-- 分情形得Stab (u α) T -/
theorem adjLeSm {T:M.Sub Unit} (hπ: ∀ i, Stab (G.π i) T) (hU: ∀ l, Stab (U l) T) (α:K):Stab (u α) T := by
  refine G.stab21 (fun i j => ?_) hπ
  rcases h.cases i j with hlt | ⟨l, rfl⟩
  · rw [h.off _ _ _ hlt]
    exact Stab.aevalIff T
  · rw [h.detCol]
    exact ((hU l).mul (hπ _)).smul _
/-- 反证，将积展开为有限和 -/
theorem fromBlocks2 (α β:K) (i:ℤ) (n:ℕ):G.π i*(u α*u β)*G.π (i+ε*n) =
    ∑ l ∈ Finset.range (n+1), (α^l*β^(n-l)) • (U l*U (n-l)*G.π (i+ε*n)) := by
  have inj:Function.Injective fun l:ℕ => i+ε*l := fun a b e => by
    rcases h.sign with rfl | rfl <;> simp only at e <;> omega
  rw [← mul_assoc, mul_assoc, G.mulEqSupp ((Finset.range (n+1)).map ⟨_, inj⟩), Finset.sum_map]
  · refine Finset.sum_congr rfl fun l hl => ?_
    have e:i+ε*n = i+ε*l+ε*(n-l:ℕ) := by
      rw [Nat.cast_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))]
      ring
    calc G.π i*u α*G.π (i+ε*l)*(u β*G.π (i+ε*n))
        = α^l • (U l*(G.π (i+ε*l)*u β*G.π (i+ε*n))) := by
          rw [h.detCol, smul_mul_assoc, mul_assoc, mul_assoc]
      _ = _ := by rw [e, h.detCol, mul_smul_comm, smul_smul, mul_assoc]
  · intro m hm
    rcases h.cases i m with hlt | ⟨l, rfl⟩
    · exact .inl (h.off _ _ _ hlt)
    · have hl:n < l := by
        by_contra hl
        exact hm (Finset.mem_map.2 ⟨l, Finset.mem_range.2 (by omega), rfl⟩)
      refine .inr ((mul_assoc _ _ _).symm.trans (h.off _ _ _ ?_))
      rcases h.sign with rfl | rfl <;> omega
/-- 整数运算，把积化为数乘 -/
theorem mul [Infinite K] (l m:ℕ):U l*U m = ((l+m).choose m:K) • U (l+m) := by
  refine G.fEqG fun j => ?_
  obtain ⟨i, rfl⟩: ∃ i, j = i+ε*(l+m:ℕ) := ⟨j-ε*(l+m:ℕ), by ring⟩
  have key := valEqZero606 (K := K) (n := l+m+1) (l := l)
    (c := fun k => U k*U (l+m-k)*G.π (i+ε*(l+m:ℕ)) -
      ((l+m).choose k:K) • (U (l+m)*G.π (i+ε*(l+m:ℕ)))) (fun α => ?_) (by omega)
  · rw [sub_eq_zero, Nat.add_sub_cancel_left, Nat.choose_symm_add] at key
    rw [key, smul_mul_assoc]
  · have e := h.fromBlocks2 α 1 i (l+m)
    rw [← h.add, h.detCol, add_pow, Finset.sum_smul] at e
    simp only [one_pow, mul_one] at e
    simp only [smul_sub, Finset.sum_sub_distrib, smul_smul]
    exact sub_eq_zero.2 e.symm
/-- 由mul284推得mul303 -/
theorem mul303 (s:Set ℤ) :
    ⨆ i, ((G.oneLeVal s).sub3 (u 1)).sub3 (G.π i) = ⨆ l ∈ s, ⨆ m, intgGtNorm (U m*G.π l) := by
  simp only [← Sub.mul15]
  simp only [G.mul284]
  refine le_antisymm (iSup_le fun i => iSup₂_le fun l hl => ?_) (iSup₂_le fun l hl => iSup_le fun m => ?_)
  · rcases h.cases i l with hlt | ⟨m, rfl⟩
    · rw [h.off _ _ _ hlt, saEqBot]
      exact bot_le
    · rw [h.detCol]
      exact (subLe2 _ _).trans (le_iSup₂_of_le _ hl (le_iSup (fun k => intgGtNorm (U k*G.π (i+ε*m))) m))
  · obtain ⟨i, rfl⟩: ∃ i, l = i+ε*m := ⟨l-ε*m, by ring⟩
    refine le_iSup_of_le i (le_iSup₂_of_le _ hl (le_of_eq ?_))
    rw [h.detCol, one_pow, one_smul]
/-- 由mul_assoc推得stabMemMul -/
theorem stabMemMul [Infinite K] (s:Set ℤ) :
    (∀ i, Stab (G.π i) (⨆ l ∈ s, ⨆ m, intgGtNorm (U m*G.π l))) ∧ ∀ k, Stab (U k) (⨆ l ∈ s, ⨆ m, intgGtNorm (U m*G.π l)) := by
  have le: ∀ l ∈ s, ∀ m, intgGtNorm (U m*G.π l) ≤ ⨆ l ∈ s, ⨆ m, intgGtNorm (U m*G.π l) := fun l hl m =>
    le_iSup₂_of_le l hl (le_iSup (fun m => intgGtNorm (U m*G.π l)) m)
  simp only [Stab, FMS.subE11, ← mul48]
  refine ⟨fun i => iSup₂_le fun l hl => iSup_le fun m => ?_, fun k => iSup₂_le fun l hl => iSup_le fun m => ?_⟩
  · rw [← mul_assoc, h.deg, mul_assoc, G.mul76]
    split_ifs with e
    · rw [e]
      exact le l hl m
    · rw [mul_zero, saEqBot]
      exact bot_le
  · rw [← mul_assoc, h.mul, smul_mul_assoc]
    exact (subLe2 _ _).trans (le l hl _)
end SAStab
end APF.ResGeo
end
end

/- P.M40034 -/
section
noncomputable section
namespace APF.ResGeo
open SMS Matrix
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 取Mat2为ℤ→M.Sub Unit -/
def Mat2 (M:FMS.{0} K):Type := ℤ → M.Sub Unit
/-- 为M.toSMS.saEndˣ给出MulAction -/
instance:MulAction M.toSMS.saEndˣ (Mat2 M) where
  smul g w i := (w i).sub3 g.1
  one_smul w := funext fun i => Sub.aId4 (w i)
  mul_smul g g' w := funext fun i => Sub.mul15 g.1 g'.1 (w i)
/-- 按定义得(g•w) i=(w i).sub3 g.1 -/
theorem Mat2.mul129 (g:M.toSMS.saEndˣ) (w:Mat2 M) (i:ℤ):(g • w) i = (w i).sub3 g.1 := rfl
/-- 逐点得g•w=w -/
theorem Mat2.smulEqMat {g:M.toSMS.saEndˣ} {w:Mat2 M} (h: ∀ i, Stab g.1 (w i)):g • w = w :=
  funext fun i => (h i).sE19
namespace SASupp2
variable (G:SASupp2 M)
/-- 取w₀为G.oneLeRk -/
def w₀:Mat2 M := G.oneLeRk
/-- 取mat587为G.valStrictBd2 (-i) -/
def mat587:Mat2 M := fun i => G.valStrictBd2 (-i)
/-- 由val和inv构造tor -/
def tor (c:ℤ → ℤ) (t:Kˣ):M.toSMS.saEndˣ where
  val := G.instMulIdCard fun i => (t:K)^c i
  inv := G.instMulIdCard fun i => (t:K)^(-c i)
  val_inv := by
    rw [← G.mul91, ← G.one22]
    congr 1
    funext i
    simp [zpow_ne_zero]
  inv_val := by
    rw [← G.mul91, ← G.one22]
    congr 1
    funext i
    simp [zpow_ne_zero]
/-- 核对(G.tor c t).1与幂相等 -/
theorem torEqPow (c:ℤ → ℤ) (t:Kˣ):(G.tor c t).1 = G.instMulIdCard fun i => (t:K)^c i := rfl
/-- 逐点证tor保持乘法 -/
theorem tor3 (c:ℤ → ℤ) (s t:Kˣ):G.tor c (s*t) = G.tor c s*G.tor c t := by
  refine Units.ext ?_
  rw [Units.val_mul, torEqPow, torEqPow, torEqPow, ← G.mul91]
  congr 1
  funext i
  simp [mul_zpow]
/-- 用外延性，将G.tor化为积 -/
theorem tor6 (c d:ℤ → ℤ) (t:Kˣ):G.tor (c+d) t = G.tor c t*G.tor d t := by
  refine Units.ext ?_
  rw [Units.val_mul, torEqPow, torEqPow, torEqPow, ← G.mul91]
  congr 1
  funext i
  simp [zpow_add₀]
/-- 推出G.tor c t•G.w₀=G.w₀ -/
theorem tor5 (c:ℤ → ℤ) (t:Kˣ):G.tor c t • G.w₀ = G.w₀ := Mat2.smulEqMat fun i => G.stab13 _ (Set.Ici i)
/-- 推出G.tor c t•G.mat587=G.mat587 -/
theorem torEqMat (c:ℤ → ℤ) (t:Kˣ):G.tor c t • G.mat587 = G.mat587 := Mat2.smulEqMat fun i => G.stab13 _ (Set.Iio (-i))
variable {G} {n:M.toSMS.saEndˣ}
/-- 化简得n.1*G.π b=G.π (-b-1)*n.1 -/
theorem mul803 (h₀:n • G.w₀ = G.mat587) (h₁:n • G.mat587 = G.w₀) (b:ℤ) :
    n.1*G.π b = G.π (-b-1)*n.1 := by
  refine G.mul271 (σ := fun b => -b-1) (fun a b hab => ?_) (fun a b e => by simpa using e) b
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine (G.mulIff15 (s := Set.Iio (-(-b-1))) (t := Set.Ici (-b-1))).1
      (congrFun h₁ (-b-1)).le a (not_le.2 hlt) b ?_
    simp
  · refine (G.mulIff15 (s := Set.Ici b) (t := Set.Iio (-b))).1 (congrFun h₀ b).le a ?_ b Set.self_mem_Ici
    simp only [Set.mem_Iio]
    omega
/-- 用外延性证n保持乘法 -/
theorem tor7 (h₀:n • G.w₀ = G.mat587) (h₁:n • G.mat587 = G.w₀) (c:ℤ → ℤ) (t:Kˣ) :
    n*G.tor c t = G.tor (fun i => c (-i-1)) t*n := by
  refine Units.ext (G.fEqG fun b => ?_)
  simp only [Units.val_mul, torEqPow, mul_assoc, G.mul39, mul_smul_comm, mul803 h₀ h₁]
  rw [← mul_assoc, G.mul39, smul_mul_assoc]
  simp
end SASupp2
namespace SAZeroStab
variable (S:SAZeroStab M)
/-- 取mvPEqDet为S.signInl.mvPE α -/
def mvPEqDet (α:K):M.toSMS.saEndˣ := S.signInl.mvPE α
/-- 取morGt为S.signInr.mvPE β -/
def morGt (β:K):M.toSMS.saEndˣ := S.signInr.mvPE β
/-- 将S.mvPEqDet化为积 -/
theorem addEqMul49 (α β:K):S.mvPEqDet (α+β) = S.mvPEqDet α*S.mvPEqDet β := S.signInl.isUnit6 α β
/-- 将S.morGt化为积 -/
theorem morGt7 (α β:K):S.morGt (α+β) = S.morGt α*S.morGt β := S.signInr.isUnit6 α β
/-- 用幂律，将S.mvPEqDet化为积 -/
theorem mulEqTor3 (α:K) (t:Kˣ):S.mvPEqDet (α*t) = (S.toSASupp2.tor id t)⁻¹*S.mvPEqDet α*S.toSASupp2.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.signInl.mul306 (fun i l => by simp [zpow_add₀]) α)
/-- 用外延性，将S.morGt化为积 -/
theorem morGtEqTor (β:K) (t:Kˣ):S.morGt (β*(t:K)⁻¹) = (S.toSASupp2.tor id t)⁻¹*S.morGt β*S.toSASupp2.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.signInr.mul306 (fun i l => by simp [zpow_add₀]) β)
/-- 改写得S.toSASupp2.sMon5 (S.v β) -/
theorem sMon25 (β:K):S.toSASupp2.sMon5 (S.v β) := fun a b hab => by
  rcases hab.eq_or_lt with rfl | hlt
  · rw [S.signInr.wittVec3, S.idem]
  · rw [S.hMulEqZero β a b hlt, S.suppE a b hlt.ne]
/-- 核对数乘与mat587相等 -/
theorem mat542 (α:K):S.mvPEqDet α • S.toSASupp2.mat587 = S.toSASupp2.mat587 :=
  Mat2.smulEqMat fun _ => S.toSASupp2.mulIff18.2 fun a ha b hb => S.updateMembership α a b (hb.trans_le ha)
/-- 将数乘写作S.toSASupp2.w₀值 -/
theorem morGt3 (β:K):S.morGt β • S.toSASupp2.w₀ = S.toSASupp2.w₀ := Mat2.smulEqMat (S.sMon25 β).adjLeSm
/-- 由one_mul推得morGt9 -/
theorem morGt9 {s:K} (hs:s ≠ 0):S.mvPEqDet s • S.toSASupp2.w₀ = S.morGt s⁻¹ • S.toSASupp2.mat587 := by
  have join:S.mvPEqDet 1 • S.toSASupp2.w₀ = S.morGt 1 • S.toSASupp2.mat587 := funext S.join
  have hu := S.mulEqTor3 1 (Units.mk0 s hs)
  have hvAux := S.morGtEqTor 1 (Units.mk0 s hs)
  rw [one_mul, Units.val_mk0] at hu hvAux
  rw [hu, hvAux, mul_smul, mul_smul, mul_smul, mul_smul, SASupp2.tor5, SASupp2.torEqMat, join]
/-- 由morGt9推得morGt6 -/
theorem morGt6 {s:K} (hs:s ≠ 0):S.morGt s • S.toSASupp2.mat587 = S.mvPEqDet s⁻¹ • S.toSASupp2.w₀ := by
  rw [S.morGt9 (inv_ne_zero hs), inv_inv]
/-- 由addEqMul49推得add378 -/
theorem add378 (α β:K) (w:Mat2 M):S.mvPEqDet α • S.mvPEqDet β • w = S.mvPEqDet (α+β) • w := by rw [addEqMul49, mul_smul]
/-- 由morGt7推得morGt15 -/
theorem morGt15 (α β:K) (w:Mat2 M):S.morGt α • S.morGt β • w = S.morGt (α+β) • w := by rw [morGt7, mul_smul]
/-- 改写得S.mvPEqDet 0•w=w -/
theorem wE24 (w:Mat2 M):S.mvPEqDet 0 • w = w := by rw [mvPEqDet, S.signInl.one79, one_smul]
/-- 改写得S.morGt 0•w=w -/
theorem morGtEqW (w:Mat2 M):S.morGt 0 • w = w := by rw [morGt, S.signInr.one79, one_smul]
/-- 由addLeMax2推得morGt11 -/
theorem morGt11 (t:K) (w:Mat2 M):addLeMax2 S.mvPEqDet S.morGt t • w = S.mvPEqDet t • S.morGt (-t⁻¹) • S.mvPEqDet t • w := by
  rw [addLeMax2, mul_smul, mul_smul]
/-- 改写证核对数乘与mat587相等 -/
theorem morGtEqMat {t:K} (ht:t ≠ 0):addLeMax2 S.mvPEqDet S.morGt t • S.toSASupp2.w₀ = S.toSASupp2.mat587 := by
  rw [morGt11, S.morGt9 ht, morGt15, neg_add_cancel, morGtEqW, mat542]
/-- 将数乘写作S.toSASupp2.w₀值 -/
theorem morGt18 {t:K} (ht:t ≠ 0):addLeMax2 S.mvPEqDet S.morGt t • S.toSASupp2.mat587 = S.toSASupp2.w₀ := by
  rw [morGt11, mat542, S.morGt6 (neg_ne_zero.2 (inv_ne_zero ht)), add378, inv_neg, inv_inv,
    (add_neg_cancel), wE24]
/-- 由morGt11推得morGt10 -/
theorem morGt10 {t:K} (ht:t ≠ 0) (a:K) :
    addLeMax2 S.mvPEqDet S.morGt t • S.mvPEqDet a • S.toSASupp2.w₀ = S.morGt (-a/t^2) • S.toSASupp2.mat587 := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [wE24, S.morGtEqMat ht, neg_zero, zero_div, morGtEqW]
  rw [morGt11, add378]
  rcases eq_or_ne (t+a) 0 with h₀ | h₀
  · rw [h₀, wE24, morGt3, S.morGt9 ht, show a = -t by linear_combination h₀]
    congr 2
    field_simp
  · have e: -t⁻¹+(t+a)⁻¹ = -a/(t*(t+a)) := by field_simp; ring
    rw [S.morGt9 h₀, morGt15, e, S.morGt6 (by           simp [*]), add378, S.morGt6 (by simp [*])]
    congr 2
    field_simp
    ring
/-- 将逆元写作S.toSASupp2.tor值 -/
theorem mulEqTor (t:Kˣ) :
    addLeMax2 S.mvPEqDet S.morGt t*(addLeMax2 S.mvPEqDet S.morGt 1)⁻¹ = S.toSASupp2.tor (fun i => -2*i-1) t := by
  have conj:addLeMax2 S.mvPEqDet S.morGt t = (S.toSASupp2.tor id t)⁻¹*addLeMax2 S.mvPEqDet S.morGt 1*S.toSASupp2.tor id t := by
    have hu := S.mulEqTor3 1 t
    have hvAux := S.morGtEqTor (-1) t
    rw [one_mul] at hu
    rw [neg_one_mul] at hvAux
    rw [addLeMax2, addLeMax2, hu, hvAux, inv_one]
    group
  rw [conj, mul_assoc _ (addLeMax2 _ _ _), SASupp2.tor7 (S.morGtEqMat one_ne_zero) (S.morGt18 one_ne_zero),
    ← mul_assoc, mul_inv_cancel_right, inv_mul_eq_iff_eq_mul, ← SASupp2.tor6]
  congr 1
  funext i
  simp only [id, Pi.add_apply]
  ring
/-- 分情形验证S.toSASupp2.sMon5 -/
theorem sMon26 {n:M.toSMS.saEndˣ} (h₀:n • S.toSASupp2.w₀ = S.toSASupp2.mat587) (h₁:n • S.toSASupp2.mat587 = S.toSASupp2.w₀)
    (a:K):S.toSASupp2.sMon5 (n*S.mvPEqDet a*n⁻¹).1 := by
  have conj: ∀ i, S.π i = n.1*S.π (-i-1)*(n⁻¹).1 := fun i => by
    rw [SASupp2.mul803 h₀ h₁, Units.mul_inv_cancel_right]
    simp
  intro i j hij
  have detCol:S.π (-i-1)*S.u a*S.π (-j-1) = S.π (-i-1)*S.π (-j-1) := by
    rcases hij.eq_or_lt with rfl | hlt
    · rw [S.signInl.wittVec3, S.idem]
    · rw [S.updateMembership a _ _ (by omega), S.suppE _ _ (by omega)]
  calc S.π i*(n*S.mvPEqDet a*n⁻¹).1*S.π j = n.1*(S.π (-i-1)*S.u a*S.π (-j-1))*(n⁻¹).1 := by
        rw [conj i, conj j]
        simp only [Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
        rfl
    _ = S.π i*S.π j := by
        rw [detCol, conj i, conj j]
        simp only [mul_assoc, Units.inv_mul_cancel_left]
/-- 由mul_smul推得morGt17 -/
theorem morGt17 {t:K} (ht:t ≠ 0) (a:K) :
    addLeMax2 S.mvPEqDet S.morGt t*S.mvPEqDet a = S.morGt (-a/t^2)*addLeMax2 S.mvPEqDet S.morGt t := by
  set n := addLeMax2 S.mvPEqDet S.morGt t
  have h₀:n • S.toSASupp2.w₀ = S.toSASupp2.mat587 := S.morGtEqMat ht
  have fix:((S.morGt (-a/t^2))⁻¹*(n*S.mvPEqDet a*n⁻¹)) • S.toSASupp2.mat587 = S.toSASupp2.mat587 := by
    rw [mul_smul, mul_smul, mul_smul, inv_smul_eq_iff.2 h₀.symm, S.morGt10 ht, inv_smul_smul]
  have one:(S.morGt (-a/t^2))⁻¹*(n*S.mvPEqDet a*n⁻¹) = 1 := by
    refine Units.ext (SASupp2.sMon5.cEqOne ((S.sMon25 _).mul (S.sMon26 h₀ (S.morGt18 ht) a)) fun i => ?_)
    simpa only [Stab, Mat2.mul129, SASupp2.mat587, neg_neg] using (congrFun fix (-i)).le
  rw [← mul_inv_eq_iff_eq_mul, eq_comm, ← inv_mul_eq_one, one]
/-- 由addLeMax2推得morGt13 -/
theorem morGt13 {t:K} (ht:t ≠ 0) (b:K) :
    addLeMax2 S.mvPEqDet S.morGt t*S.morGt b = S.mvPEqDet (-(t^2*b))*addLeMax2 S.mvPEqDet S.morGt t := by
  have inv:addLeMax2 S.mvPEqDet S.morGt (-t) = (addLeMax2 S.mvPEqDet S.morGt t)⁻¹ := by
    simp only [addLeMax2, mvPEqDet, morGt, inv_neg, SAStab.unitsEq]
    group
  have h := S.morGt17 (neg_ne_zero.2 ht) (-(t^2*b))
  rw [inv, show -(-(t^2*b))/(-t)^2 = b by field_simp, inv_mul_eq_iff_eq_mul] at h
  rw [h, ← mul_assoc, inv_mul_cancel_right]
/-- 在点与超平面中选取ρ -/
theorem idealBd2: ∃ ρ:SpecialLinearGroup (Fin 2) K →* M.toSMS.saEndˣ, (∀ α, ρ (specGroup3 α) = S.mvPEqDet α) ∧
    (∀ β, ρ (specGroup β) = S.morGt β) ∧ ∀ t:Kˣ, ρ (specGroup2 t) = S.toSASupp2.tor (fun i => -2*i-1) t := by
  obtain ⟨ρ, hu, hvAux⟩ := exSpecGroup S.mvPEqDet S.morGt S.addEqMul49 S.morGt7 (fun _ => S.morGt17) (fun _ => S.morGt13)
    fun s hs t ht => by
      have h := S.toSASupp2.tor3 (fun i => -2*i-1) (Units.mk0 s hs) (Units.mk0 t ht)
      simpa only [← S.mulEqTor, Units.val_mul, Units.val_mk0] using h.symm
  refine ⟨ρ, hu, hvAux, fun t => ?_⟩
  rw [← S.mulEqTor, ← ResGeo.mulEqTor]
  simp only [addLeMax2, map_mul, map_inv, hu, hvAux]
end SAZeroStab
end APF.ResGeo
end
end

/- P.M38698 -/
section
open Filter Topology
open scoped BigOperators
noncomputable section
namespace APF.ResGeo
open SMS
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 推出FMS.rank (s.sup A)≤s.card*c -/
private theorem supLeCard {J:Type} (s:Finset J) (A:J → M.Sub Unit) {c:ℝ}
    (h: ∀ j, FMS.rank (A j) ≤ c):FMS.rank (s.sup A) ≤ s.card*c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [FMS.rank_bot]
  | insert j s hj ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hj]
    push_cast
    linarith [FMS.addBd38 (A j) (s.sup A), h j]
namespace SAZeroStab
variable (S:SAZeroStab M) (N:ℕ)
/-- 取点与超平面中的上确界 -/
def computableGtTail:M.Sub Unit := ⨆ i, ((S.toSASupp2.oneLeRk N).sub3 (S.u 1)).sub3 (S.π i)
/-- 核验点与超平面中的N -/
theorem ici6:S.computableGtTail N = ⨆ l ∈ Set.Ici (N:ℤ), ⨆ m, intgGtNorm (S.U m*S.π l) := S.signInl.mul303 (Set.Ici (N:ℤ))
/-- 由mul303推得iio5 -/
theorem iio5:S.computableGtTail N = ⨆ l ∈ Set.Iio (-N:ℤ), ⨆ m, intgGtNorm (S.V m*S.π l) := by
  rw [computableGtTail, S.join]
  exact S.signInr.mul303 (Set.Iio (-N:ℤ))
/-- 推出S.DerMid (S.computableGtTail N) -/
theorem iciIio [Infinite K]:S.DerMid (S.computableGtTail N) := by
  refine ⟨fun i => ?_, fun l => ⟨?_, ?_⟩⟩
  · rw [ici6]
    exact (S.signInl.stabMemMul _).1 i
  · rw [ici6]
    exact (S.signInl.stabMemMul _).2 l
  · rw [iio5]
    exact (S.signInr.stabMemMul _).2 l
/-- 用computableGtTail控制oneLeRk -/
theorem iciSupLe:S.toSASupp2.oneLeRk N ≤ S.computableGtTail N := by
  rw [ici6]
  exact iSup₂_mono fun l _ => le_iSup_of_le 0 (by rw [S.U_zero, one_mul])
/-- 用computableGtTail控制valStrictBd2 -/
theorem iioSupLe:S.toSASupp2.valStrictBd2 (-N) ≤ S.computableGtTail N := by
  rw [iio5]
  exact iSup₂_mono fun l _ => le_iSup_of_le 0 (by rw [S.valueEqZero_93, one_mul])
/-- 核对valStrictBd2对秩的影响 -/
theorem joinEq (i:ℤ):FMS.rank (S.toSASupp2.valStrictBd2 (-i)) = FMS.rank (S.toSASupp2.oneLeRk i) := by
  rw [← appEnd (S.signInr.mvPE 1), ← appEnd (S.signInl.mvPE 1) (S.toSASupp2.oneLeRk i)]
  exact congrArg FMS.rank (S.join i).symm
/-- 以乘(2*N+2)的积约束秩 -/
theorem addBd295:FMS.rank (S.computableGtTail N) ≤ (2*N+2)*FMS.rank (S.toSASupp2.oneLeRk N) := by
  let P:ℤ → M.Sub Unit := fun i => ((S.toSASupp2.oneLeRk N).sub3 (S.u 1)).sub3 (S.π i)
  have le:S.computableGtTail N ≤ S.toSASupp2.oneLeRk N ⊔ S.toSASupp2.valStrictBd2 (-N) ⊔ (Finset.Ico (-N:ℤ) N).sup P := by
    refine iSup_le fun i => ?_
    have im:P i ≤ intgGtNorm (S.π i) := Sub.monotoneLLe _ le_top
    rcases le_or_gt (N:ℤ) i with h | h
    · exact le_sup_of_le_left (le_sup_of_le_left (im.trans (S.toSASupp2.leSupLe (s := Set.Ici _) h)))
    rcases lt_or_ge i (-N:ℤ) with h' | h'
    · exact le_sup_of_le_left (le_sup_of_le_right (im.trans (S.toSASupp2.leSupLe (s := Set.Iio _) h')))
    · exact le_sup_of_le_right (Finset.le_sup (f := P) (Finset.mem_Ico.2 ⟨h', h⟩))
  have h₁ := supLeCard (Finset.Ico (-N:ℤ) N) P fun i =>
    (FMS.valNonneg51 _ _).trans (FMS.valNonneg51 _ _)
  rw [Int.card_Ico, show (N - -N:ℤ).toNat = 2*N by omega] at h₁
  push_cast at h₁
  linarith [FMS.powSucc le, FMS.addBd38 (S.toSASupp2.oneLeRk N ⊔ S.toSASupp2.valStrictBd2 (-N)) ((Finset.Ico (-N:ℤ) N).sup P),
    FMS.addBd38 (S.toSASupp2.oneLeRk N) (S.toSASupp2.valStrictBd2 (-N)), S.joinEq N]
/-- 选取N控制秩 -/
theorem exEvGeTop {ε:ℝ} (hε:0 < ε): ∃ N, FMS.rank (S.computableGtTail N) ≤ ε := by
  obtain ⟨N, h₁, h₂⟩ := ((eventually_ge_atTop 1).and
    (S.toSASupp2.tendstoGtTop44.eventually (eventually_le_nhds (show (0:ℝ) < ε/4 by positivity)))).exists
  have h₃:(1:ℝ) ≤ N := by exact_mod_cast h₁
  have h₄ := FMS.valNonneg5 (S.toSASupp2.oneLeRk N)
  exact ⟨N, by nlinarith [S.addBd295 N]⟩
end SAZeroStab
end APF.ResGeo
end
end

/- P.M59765 -/
section
noncomputable section
namespace APF.ResGeo
open RMA Matrix
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 核对specGroup4与矩阵相等 -/
theorem oneInfty7:(specGroup4 (K := K) OnePoint.infty).1 = !![0, -1; 1, 0] := rfl
/-- 核对specGroup4与矩阵相等 -/
theorem onePt45 (a:K):(specGroup4 (a:OnePoint K)).1 = !![1, 0; a, 1] := rfl
/-- 把specGroup4化为addLeMax2 -/
theorem oneInfty6:specGroup4 (K := K) OnePoint.infty = addLeMax2 specGroup3 specGroup 1 := by
  refine Subtype.ext ?_
  simp only [oneInfty7, addLeMax2, Matrix.SpecialLinearGroup.coe_mul]
  simp [specGroup3, specGroup]
/-- 分类证specGroup4为零 -/
theorem matIdEqZero (g:SpecialLinearGroup (Fin 2) K):((specGroup4 (mat3 (g 0 0) (g 1 0)))⁻¹*g) 1 0 = 0 := by
  unfold mat3
  split_ifs with h <;>
    simp [oneInfty7, onePt45, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, h]
/-- 对s归纳证使mat3与s'相等 -/
theorem matId7L {s s':OnePoint K} (h:s ≠ s') :
    ∃ g:SpecialLinearGroup (Fin 2) K, mat3 (g 0 0) (g 1 0) = s ∧ mat3 (g 0 1) (g 1 1) = s' := by
  induction s using OnePoint.rec with
  | infty =>
    induction s' using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe b => exact ⟨⟨!![0, -1; 1, -b], by simp [det_fin_two]⟩, by simp [mat3], by simp [mat3]⟩
  | coe a =>
    induction s' using OnePoint.rec with
    | infty => exact ⟨specGroup3 a, by simp [mat3, specGroup3], by simp [mat3, specGroup3]⟩
    | coe b =>
      have hab:b-a ≠ 0 := sub_ne_zero.2 fun e => h (by rw [e])
      refine ⟨⟨!![1, (b-a)⁻¹; a, (b-a)⁻¹*b], ?_⟩, by simp [mat3], ?_⟩
      · rw [det_fin_two_of]
        field_simp
      · simp [mat3, hab, mul_right_comm _ b]
/-- 分类证saStep为零 -/
theorem valEqZero562 (u:M.toSMS.saEndˣ):saStep u (0:M.F) = 0 := xE29 fun a => by
  rw [L2F.stepEqBot]
  split_ifs
  exacts [Stab.top _, Stab.numEqOne _]
/-- 将saStep值化为L2F.ofLatEl T -/
theorem xExactsEq {u:M.toSMS.saEndˣ} {T:M.Sub Unit} (h:Stab u.1 T):saStep u (L2F.ofLatEl T) = L2F.ofLatEl T :=
  xE29 fun a => by
    rw [L2F.stepEqBot2]
    split_ifs
    exacts [Stab.top _, h, Stab.numEqOne _]
/-- 改写传递L2F.IsOpp条件 -/
theorem stab18 (u:M.toSMS.saEndˣ) {x x':M.F} (h:L2F.IsOpp x x'):L2F.IsOpp (saStep u x) (saStep u x') := by
  rw [L2F.IsOpp, ← saMatEq2, h, valEqZero562]
/-- 改写传递L2F.PairingsAt条件 -/
theorem mat358 {u:M.toSMS.saEndˣ} {x x':M.F} {T:M.Sub Unit} (hT:Stab u.1 T)
    (h:L2F.PairingsAt x x' T):L2F.PairingsAt (saStep u x) (saStep u x') T := by
  rwa [L2F.PairingsAt, ← xExactsEq hT, mat219, mat219]
end APF.ResGeo
end
end

/- P.M54098 -/
section
open scoped BigOperators
noncomputable section
namespace APF.ResGeo.SubChooseEq
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 要求(P j).sub3 f≤P (j-n) -/
def AntiH (P:ℤ → M.Sub Unit) (n:ℕ) (f:M.toSMS.saEnd):Prop := ∀ j, (P j).sub3 f ≤ P (j-n)
namespace AntiH
variable {P:ℤ → M.Sub Unit} {m n:ℕ} {f g:M.toSMS.saEnd}
/-- 整数运算得AntiH P n f -/
theorem mono (anti:Antitone P) (h:AntiH P m f) (hmn:m ≤ n):AntiH P n f :=
  fun j => (h j).trans (anti (by omega))
/-- 改写得AntiH P 0 1 -/
theorem ackMem:AntiH P 0 1 := by
  rintro j _ ⟨x, hx, rfl⟩
  rw [Nat.cast_zero, sub_zero]
  exact hx
/-- 按定义得AntiH P n 0 -/
theorem aevalIff:AntiH P n 0 := by
  rintro j _ ⟨x, -, rfl⟩
  exact (P _).1.zero_mem
/-- 按定义得AntiH P n (f+g) -/
theorem add (hf:AntiH P n f) (hg:AntiH P n g):AntiH P n (f+g) := by
  rintro j _ ⟨x, hx, rfl⟩
  exact (P _).1.add_mem (hf j ⟨x, hx, rfl⟩) (hg j ⟨x, hx, rfl⟩)
/-- 按定义得AntiH P n (c•f) -/
theorem smul (c:K) (hf:AntiH P n f):AntiH P n (c • f) := by
  rintro j _ ⟨x, hx, rfl⟩
  exact (P _).1.smul_mem c (hf j ⟨x, hx, rfl⟩)
/-- 环化简得AntiH P (m+n) (f*g) -/
theorem mul (hf:AntiH P m f) (hg:AntiH P n g):AntiH P (m+n) (f*g) := by
  rintro j _ ⟨x, hx, rfl⟩
  have := hf (j-n) ⟨_, hg j ⟨x, hx, rfl⟩, rfl⟩
  rwa [show j-n-m = j-(m+n:ℕ) by push_cast; ring] at this
end AntiH
variable (G:SASupp2 M) {P:ℤ → M.Sub Unit}
/-- 改写证求和保持AntiH -/
theorem sumMem36 {n:ℕ} {J:Type} (s:Finset J) {f:J → ℤ → K} (h: ∀ a ∈ s, AntiH P n (G.instMulIdCard (f a))) :
    AntiH P n (G.instMulIdCard (∑ a ∈ s, f a)) := by
  refine Finset.sum_induction f (fun g => AntiH P n (G.instMulIdCard g)) (fun g g' hg hg' => ?_) ?_ h
  · rw [G.add109]; exact hg.add hg'
  · rw [← zero_smul K (0:ℤ → K), G.smulMulEq, zero_smul]; exact AntiH.aevalIff
/-- 逐点得stab2 K a b 0=1 -/
theorem stabEqOne (a b:ℤ):stab2 K a b 0 = 1 := by
  funext i; simp [stab2]
/-- 逐点证stab2保持加法 -/
theorem add211 (n:ℕ):stab2 K (-1) 0 (n+1) = stab2 K (-1) (-1) n+stab2 K (-1) (-1) (n+1) := by
  funext i
  simp only [stab2, Pi.add_apply]
  rw [← Int.cast_add, ← Ring.choose_succ_succ]
  congr 2
  ring
/-- 环化简，将stab2化为积 -/
theorem addEqRange7 (n:ℕ):stab2 K 1 1 (n+1) =
    (-1:K) • ∑ a ∈ Finset.range (n+1), stab2 K 1 1 a*stab2 K (-1) (-1) (n+1-a) := by
  funext i
  have h := Ring.add_choose_eq (r := 1*i+1) (s := -1*i + -1) (n+1) (Commute.all _ _)
  rw [show 1*i+1+(-1*i + -1) = 0 by ring, Ring.choose_zero_succ,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Nat.sub_self, Ring.choose_zero_right,
    mul_one] at h
  simp only [stab2, Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, neg_one_smul]
  rw [eq_neg_of_add_eq_zero_right h.symm]
  push_cast
  rfl
/-- 用ackMem推出AntiH -/
theorem oneAckMem (anti:Antitone P) (h: ∀ n, AntiH P n (G.instMulIdCard (stab2 K (-1) (-1) n))) (n:ℕ) :
    AntiH P n (G.instMulIdCard (stab2 K (-1) 0 n)) := by
  cases n with
  | zero => rw [stabEqOne, G.one22]; exact AntiH.ackMem
  | succ n => rw [add211, G.add109]; exact ((h n).mono anti n.le_succ).add (h (n+1))
/-- 用ackMem推出AntiH -/
theorem strOne (h: ∀ n, AntiH P n (G.instMulIdCard (stab2 K (-1) (-1) n))) (n:ℕ) :
    AntiH P n (G.instMulIdCard (stab2 K 1 1 n)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [stabEqOne, G.one22]; exact AntiH.ackMem
    | succ n =>
      rw [addEqRange7, G.smulMulEq]
      refine (sumMem36 G _ fun a ha => ?_).smul _
      have ha := Finset.mem_range.1 ha
      have := (ih a ha).mul (h (n+1-a))
      rwa [Nat.add_sub_cancel' ha.le, ← G.mul91] at this
end APF.ResGeo.SubChooseEq
end
end

/- P.M37070 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] {M N:FMS.{0} K}
/-- PHM含F及H -/
structure PHM (a:Action (evGL p) M) where
  F:FpSpace p → M.F
  H:FpDual p → M.F
  smul_F: ∀ (g:evGL p) d, d ≠ 0 → a.smul g (F d) = F (g.1 d)
  smul_H: ∀ (g:evGL p) φ, NZFS p φ → a.smul g (H φ) = H (φ ∘ₗ g.1.symm.toLinearMap)
  F_smul: ∀ (c:ZMod p) d, c ≠ 0 → F (c • d) = F d
  H_smul: ∀ (c:ZMod p) φ, c ≠ 0 → H (c • φ) = H φ
  mean:(F (e p 0)).mom1 = 0
  antipodal:L2F.IsOpp (F (e p 0)) (H (coordFn p 0))
  pairFF0:cPair (F (e p 0)) (F (e p 1)) = 0
  conePairing_F_H_eq_zero:cPair (F (e p 0)) (H (coordFn p 1)) = 0
  conePairing_H_H_eq_zero:cPair (H (coordFn p 0)) (H (coordFn p 1)) = 0
  box_F_add_self_left:(APF.RMA.box (F (e p 0+e p 1)) (F (e p 1))) = (APF.RMA.box (F (e p 0)) (F (e p 1)))
  box_H_add_self_left:(APF.RMA.box (H (coordFn p 0+coordFn p 1)) (H (coordFn p 1))) = (APF.RMA.box (H (coordFn p 0)) (H (coordFn p 1)))
/-- SubFlag含F及smulEq -/
structure SubFlag (a:Action (evGL p) M) where
  F:FpSpace p → M.F
  subgroupZMod_4: ∀ (g:evGL p) d, d ≠ 0 → a.smul g (F d) = F (g.1 d)
  smulEq: ∀ (c:ZMod p) d, c ≠ 0 → F (c • d) = F d
  mean:(F (e p 0)).mom1 = 0
  hMatEqZero:cPair (F (e p 0)) (F (e p 1)) = 0
  add9:(APF.RMA.box (F (e p 0+e p 1)) (F (e p 1))) = (APF.RMA.box (F (e p 0)) (F (e p 1)))
variable {a:Action (evGL p) M} {b:Action (evGL p) N}
namespace PHM
/-- 取f为X.F (e p i) -/
abbrev f (X:PHM a) (i:ℕ):M.F := X.F (e p i)
/-- 取h为X.H (coordFn p i) -/
abbrev h (X:PHM a) (i:ℕ):M.F := X.H (coordFn p i)
/-- 要求L2F.stepCan (X.f i) (X.h i) z -/
abbrev IsBalancedAt (X:PHM a) (i:ℕ) (z:M.F):Prop := L2F.stepCan (X.f i) (X.h i) z
/-- 要求X.f 0=Y.f 0∧X.h 0=Y.h 0 -/
def Eqv (X Y:PHM a):Prop := X.f 0 = Y.f 0 ∧ X.h 0 = Y.h 0
/-- 验证模型公理的Y.IsBalancedAt -/
def Compatible (X Y:PHM a):Prop :=
  Y.IsBalancedAt 0 (X.f 0) ∧ Y.IsBalancedAt 0 (X.h 0) ∧ Y.IsBalancedAt 0 (X.f 1) ∧ Y.IsBalancedAt 0 (X.h 1)
/-- 用数乘定义ptFil -/
def ptFil (X:PHM a) (s:OnePoint (ZMod p)):M.F := (1/2:ℝ≥0) • (APF.RMA.box (X.F (ptVec s)) (X.H (ptCovec s)))
/-- 取值为cPair (X.f 0) (Y.f 0) -/
abbrev pairing (X Y:PHM a):ℝ := cPair (X.f 0) (Y.f 0)
/-- 由APF.RMA.box构造V -/
def V (X:PHM a):M.F := (APF.RMA.box (X.f 0) (X.f 1))
/-- 由APF.RMA.box构造V' -/
def V' (X:PHM a):M.F := (APF.RMA.box (X.h 0) (X.h 1))
variable {X Y Z:PHM a}
section PhaseMapZeroEvenPhaseData
open PairIffSmul
variable {u v:FpSpace p} {φ ψ:FpDual p}
/-- 把数乘化为X.F -/
private theorem sgLapplyEq (X:PHM a) (g:evGL p) (i:ℕ):a.smul g (X.f i) = X.F (g.1 (e p i)) :=
  X.smul_F g _ (valNeZero3 i)
/-- 把数乘化为X.H -/
private theorem finsuppLapply11 (X:PHM a) (g:evGL p) (i:ℕ):a.smul g (X.h i) = X.H (toLinOnePt g (coordFn p i)) :=
  X.smul_H g _ (evMono i)
/-- 要求MatAlg含f₀及f₁ -/
private structure MatAlg (a:Action (evGL p) M) (g:evGL p) (u v:FpSpace p) (φ ψ:FpDual p):Prop where
  f₀: ∀ X:PHM a, X.F u = a.smul g (X.f 0)
  f₁: ∀ X:PHM a, X.F v = a.smul g (X.f 1)
  h₀: ∀ X:PHM a, X.H φ = a.smul g (X.h 0)
  h₁: ∀ X:PHM a, X.H ψ = a.smul g (X.h 1)
/-- 化简得∃g,MatAlg a g u v φ ψ -/
private theorem relativeGtInl (a:Action (evGL p) M) (h:frameA u v φ ψ): ∃ g, MatAlg a g u v φ ψ := by
  have normed:frameA u v ((φ u)⁻¹ • φ) ((ψ v)⁻¹ • ψ) :=
    ⟨h.hIntegrableOnGtRel_2.smul (inv_ne_zero h.hValueNeZero_3), h.hIntegrableOnGtRel.smul (inv_ne_zero h.hValueNeZero_6), by simp [h.hValueNeZero_3], by simp [h.hValueNeZero_6],
      by simp [h.eq₁], by simp [h.eq₂]⟩
  obtain ⟨g, e₀, e₁, s₀, s₁⟩ := normed.exDerTwo (by simp [h.hValueNeZero_3]) (by simp [h.hValueNeZero_6])
  exact ⟨g, fun X => by rw [sgLapplyEq, e₀], fun X => by rw [sgLapplyEq, e₁],
    fun X => by rw [finsuppLapply11, s₀, X.H_smul _ _ (inv_ne_zero h.hValueNeZero_3)],
    fun X => by rw [finsuppLapply11, s₁, X.H_smul _ _ (inv_ne_zero h.hValueNeZero_6)]⟩
/-- 将cPair值化为cPair x y -/
private theorem mat145 (g:evGL p) (x y:M.F):cPair (a.smul g x) (a.smul g y) = cPair x y := mat20 _ _ x y
/-- 验证a.smul满足L2F.stepCan -/
private theorem imp21 (g:evGL p) {x y z:M.F} (h:L2F.stepCan x y z) :
    L2F.stepCan (a.smul g x) (a.smul g y) (a.smul g z) := (cone4 _ _).2 h
/-- 选取g实现X.F u等式 -/
private theorem exImp3 (a:Action (evGL p) M) (hu:u ≠ 0): ∃ g, ∀ X:PHM a, X.F u = a.smul g (X.f 0) := by
  obtain ⟨_, _, _, fr⟩ := exFrame7 hu
  exact (relativeGtInl a fr).imp fun _ m => m.f₀
/-- 选取g实现X.H φ等式 -/
private theorem exImp4 (a:Action (evGL p) M) (hφ:NZFS p φ) :
    ∃ g, ∀ X:PHM a, X.H φ = a.smul g (X.h 0) := by
  obtain ⟨_, _, _, fr⟩ := exFrame8 hφ
  exact (relativeGtInl a fr).imp fun _ m => m.h₀
/-- 使X.H φ与数乘相等 -/
private theorem exImp5 (a:Action (evGL p) M) (hφ:NZFS p φ) (h:φ u ≠ 0) :
    ∃ g, ∀ X:PHM a, X.F u = a.smul g (X.f 0) ∧ X.H φ = a.smul g (X.h 0) := by
  obtain ⟨_, _, fr⟩ := exFrame4 hφ h
  exact (relativeGtInl a fr).imp fun _ m X => ⟨m.f₀ X, m.h₀ X⟩
end PhaseMapZeroEvenPhaseData
open PairIffSmul
/-- 改写得X.F d=Y.F d -/
theorem Eqv.F (h:Eqv X Y) {d} (hd:d ≠ 0):X.F d = Y.F d := by
  obtain ⟨g, m⟩ := exImp3 a hd
  rw [m, m, h.1]
/-- 改写得X.H φ=Y.H φ -/
theorem Eqv.H (h:Eqv X Y) {φ} (hφ:NZFS p φ):X.H φ = Y.H φ := by
  obtain ⟨g, m⟩ := exImp4 a hφ
  rw [m, m, h.2]
/-- 改写得L2F.IsOpp (X.F d) (X.H φ) -/
theorem valEqZero32 (X:PHM a) {d φ} (hφ:NZFS p φ) (h:φ d ≠ 0):L2F.IsOpp (X.F d) (X.H φ) := by
  obtain ⟨g, m⟩ := exImp5 a hφ h
  rw [(m X).1, (m X).2]
  exact (cone5 _ _).2 X.antipodal
/-- 改写得(X.F d).mom1=0 -/
theorem normE (X:PHM a) {d} (hd:d ≠ 0):(X.F d).mom1 = 0 := by
  obtain ⟨g, m⟩ := exImp3 a hd
  rw [m]
  exact (coneE5 _ _ _).trans X.mean
/-- 化简得(X.H φ).mom1=0 -/
theorem valEqZero89 (X:PHM a) {φ} (hφ:NZFS p φ):(X.H φ).mom1 = 0 := by
  obtain ⟨d, hd⟩ := valNeZero163 hφ
  rw [(X.valEqZero32 hφ hd).eNNRealLeBall, X.normE fun e => hd (by simp [e]), neg_zero]
/-- X.F d换成X.f 0不改变半径 -/
theorem pow12 (X:PHM a) {d} (hd:d ≠ 0):radius (X.F d) = radius (X.f 0) := by
  obtain ⟨g, m⟩ := exImp3 a hd
  rw [m]
  exact coneE4 _ _ _
/-- X.H φ换成X.f 0不改变半径 -/
theorem matEqMatEq (X:PHM a) {φ} (hφ:NZFS p φ):radius (X.H φ) = radius (X.f 0) := by
  obtain ⟨d, hd⟩ := valNeZero163 hφ
  rw [(X.valEqZero32 hφ hd).amEqSupp, X.pow12 fun e => hd (by simp [e])]
/-- 选取g满足MatAlg -/
private theorem exOneNeZeroMat (a:Action (evGL p) M): ∃ g, MatAlg a g (e p 1) (e p 0) (coordFn p 1) (coordFn p 0) :=
  relativeGtInl a (frame53 one_ne_zero)
/-- 改写得cPair (X.f 1) (X.h 0)=0 -/
private theorem matEqZero96 (X:PHM a):cPair (X.f 1) (X.h 0) = 0 := by
  obtain ⟨g, m⟩ := exOneNeZeroMat a
  rw [f, h, m.f₀, m.h₁, mat145, X.conePairing_F_H_eq_zero]
/-- 改写得Compatible X X -/
theorem topSmul (X:PHM a):Compatible X X :=
  ⟨X.antipodal.constSmul, X.antipodal.constConst,
    (X.antipodal.sEqStep _).2 (by rw [matE _ (X.F _), X.pairFF0, X.matEqZero96, add_zero]),
    (X.antipodal.sEqStep _).2 (by rw [matE _ (X.F _), X.conePairing_F_H_eq_zero, matE, X.conePairing_H_H_eq_zero, add_zero])⟩
/-- 构造L2F.stepCan所需见证 -/
private theorem Compatible.impTop (h:Compatible X Y) {u v φ ψ} (fr:frameA u v φ ψ) :
    L2F.stepCan (Y.F u) (Y.H φ) (X.F u) ∧ L2F.stepCan (Y.F u) (Y.H φ) (X.H φ) ∧
      L2F.stepCan (Y.F u) (Y.H φ) (X.F v) ∧ L2F.stepCan (Y.F u) (Y.H φ) (X.H ψ) := by
  obtain ⟨g, m⟩ := relativeGtInl a fr
  simp only [m.f₀, m.f₁, m.h₀, m.h₁]
  exact ⟨imp21 g h.1, imp21 g h.2.1, imp21 g h.2.2.1, imp21 g h.2.2.2⟩
/-- 化简得Compatible Y X -/
theorem Compatible.symm (h:Compatible X Y):Compatible Y X := by
  have opTgt := matNonposMat X.antipodal Y.antipodal h.1 h.2.1
  have mvP342 := h.impTop (frame53 one_ne_zero)
  have signE := matNonposMat X.antipodal (Y.valEqZero32 (evMono 1) (by simp)) mvP342.2.2.1 mvP342.2.2.2
  exact ⟨opTgt.1, opTgt.2, signE.1, signE.2⟩
/-- 改写得Compatible X' Y' -/
theorem Compatible.congr {X' Y'} (h:Compatible X Y) (hX:Eqv X X') (hY:Eqv Y Y'):Compatible X' Y' := by
  have f₁:X.f 1 = X'.f 1 := hX.F (valNeZero3 1)
  have h₁:X.h 1 = X'.h 1 := hX.H (evMono 1)
  rw [Compatible, IsBalancedAt, IsBalancedAt, IsBalancedAt, IsBalancedAt, ← hX.1, ← hX.2, ← hY.1, ← hY.2, ← f₁, ← h₁]
  exact h
/-- 构造L2F.stepCan所需见证 -/
theorem Compatible.impTopSmulEq (h:Compatible X Y) {d φ v} (hφ:NZFS p φ) (hd:φ d ≠ 0) (hvAux:v ≠ 0)
    (hf:φ v = 0 ∨ ∃ c:ZMod p, v = c • d):L2F.stepCan (Y.F d) (Y.H φ) (X.F v) := by
  obtain hf | ⟨c, rfl⟩ := hf
  · obtain ⟨_, fr⟩ := exFrame3 hφ hd hvAux hf
    exact (h.impTop fr).2.2.1
  · obtain ⟨_, _, fr⟩ := exFrame4 hφ hd
    rw [X.F_smul c d (left_ne_zero_of_smul hvAux)]
    exact (h.impTop fr).1
/-- 构造L2F.stepCan所需见证 -/
theorem Compatible.impTopLeftNeZeroSmul (h:Compatible X Y) {d φ ψ} (hφ:NZFS p φ) (hd:φ d ≠ 0) (hψ:NZFS p ψ)
    (hf:ψ d = 0 ∨ ∃ c:ZMod p, ψ = c • φ):L2F.stepCan (Y.F d) (Y.H φ) (X.H ψ) := by
  obtain hf | ⟨c, rfl⟩ := hf
  · obtain ⟨_, fr⟩ := exFrame5 hφ hd hψ hf
    exact (h.impTop fr).2.2.2
  · obtain ⟨_, _, fr⟩ := exFrame4 hφ hd
    rw [X.H_smul c φ (left_ne_zero_of_smul hψ.1)]
    exact (h.impTop fr).2.1
/-- 验证积满足radius -/
theorem pow44 (X:PHM a) (ι:ℕ ↪ ℕ) (n) :
    radius (succAdd (fun i => X.f (ι i)) n)^2 = radius (X.f 0)^2*n ∧
      radius (succAdd (fun i => X.h (ι i)) n)^2 = radius (X.f 0)^2*n := by
  have topA: ∀ i, L2F.IsOpp (X.f (ι i)) (X.h (ι i)) := fun i => X.valEqZero32 (evMono _) (by simp)
  have fr: ∀ {i k}, i < k → frameA (e p (ι k)) (e p (ι i)) (coordFn p (ι k)) (coordFn p (ι i)) :=
    fun hik => frame53 (ι.injective.ne hik.ne')
  refine ⟨pow134 topA (fun i => X.pow12 (valNeZero3 _)) (fun i k hik => ?_) n,
    pow134 (fun i => (topA i).symm) (fun i => X.matEqMatEq (evMono _)) (fun i k hik => ?_) n⟩
  · obtain ⟨g, m⟩ := relativeGtInl a (fr hik)
    exact ⟨(topA k).evalIffEval (X.topSmul.impTop (fr hik)).2.2.1, by rw [f, f, m.f₀, m.f₁, mat145, X.pairFF0]⟩
  · obtain ⟨g, m⟩ := relativeGtInl a (fr hik)
    exact ⟨((topA k).evalIffEval (X.topSmul.impTop (fr hik)).2.2.2).symm, by rw [h, h, m.h₀, m.h₁, mat145, X.conePairing_H_H_eq_zero]⟩
/-- 由mat145推得matBd210 -/
private theorem matBd210 (X Y:PHM a):(cPair (X.f 1) (Y.f 0) ≤ 0 ∧ cPair (X.f 1) (Y.h 0) ≤ 0) ∧
    cPair (X.h 1) (Y.f 0) ≤ 0 ∧ cPair (X.h 1) (Y.h 0) ≤ 0 := by
  choose g m using fun i:ℕ => relativeGtInl a (frame53 (p := p) (Nat.succ_ne_zero i).symm)
  have lines := fun n => (X.pow44 succInj n).1.le
  have hyps := fun n => (X.pow44 succInj n).2.le
  refine ⟨⟨tNonpos (ξ := Y.f 0) lines fun i => ?_, tNonpos (ξ := Y.h 0) lines fun i => ?_⟩,
    tNonpos (ξ := Y.f 0) hyps fun i => ?_, tNonpos (ξ := Y.h 0) hyps fun i => ?_⟩
  · rw [← mat145 (g i), ← (m i).f₁, ← (m i).f₀]; rfl
  · rw [← mat145 (g i), ← (m i).f₁, ← (m i).h₀]; rfl
  · rw [← mat145 (g i), ← (m i).h₁, ← (m i).f₀]; rfl
  · rw [← mat145 (g i), ← (m i).h₁, ← (m i).h₀]; rfl
/-- 要求MatRightEmb含hcoordInl及HF -/
private structure MatRightEmb (X Y:PHM a) (u v:FpSpace p) (φ ψ:FpDual p):Prop where
  hcoordInl:cPair (X.F u) (Y.F u) = pairing X Y
  DifferentiableCondition:cPair (X.F u) (Y.H φ) = -pairing X Y
  HF:cPair (X.H φ) (Y.F u) = -pairing X Y
  HH:cPair (X.H φ) (Y.H φ) = pairing X Y
  hMatEqZero6:cPair (X.F v) (Y.F u) = 0
  hMatEqZero7:cPair (X.F v) (Y.H φ) = 0
  hMatEqZero4:cPair (X.H ψ) (Y.F u) = 0
  hMatEqZero5:cPair (X.H ψ) (Y.H φ) = 0
/-- 化简得MatRightEmb X Y u v φ ψ -/
private theorem Compatible.mvPEqEval3 (h:Compatible X Y) {u v φ ψ} (fr:frameA u v φ ψ):MatRightEmb X Y u v φ ψ := by
  obtain ⟨g, m⟩ := relativeGtInl a fr
  obtain ⟨⟨n₁, n₂⟩, n₃, n₄⟩ := matBd210 X Y
  have k₁ := (Y.antipodal.sEqStep _).1 h.1
  have k₂ := (Y.antipodal.sEqStep _).1 h.2.1
  have k₃ := (Y.antipodal.sEqStep _).1 h.2.2.1
  have k₄ := (Y.antipodal.sEqStep _).1 h.2.2.2
  have hCBd3 := (X.antipodal.sEqStep _).1 h.symm.1
  rw [matE _ (X.F _), matE _ (X.H _)] at hCBd3
  constructor <;> simp only [m.f₀, m.f₁, m.h₀, m.h₁, mat145] <;> linarith
/-- 将cPair值化为pairing X Y -/
theorem Compatible.matEqInt (h:Compatible X Y) {d} (hd:d ≠ 0):cPair (X.F d) (Y.F d) = pairing X Y := by
  obtain ⟨_, _, _, fr⟩ := exFrame7 hd
  exact (h.mvPEqEval3 fr).hcoordInl
/-- 将cPair值化为pairing X Y -/
theorem Compatible.matEqInt3 (h:Compatible X Y) {φ} (hφ:NZFS p φ):cPair (X.H φ) (Y.H φ) = pairing X Y := by
  obtain ⟨_, _, _, fr⟩ := exFrame8 hφ
  exact (h.mvPEqEval3 fr).HH
/-- 分类求cPair的值 -/
theorem Compatible.matEqInt2 (h:Compatible X Y) {d φ} (hφ:NZFS p φ) (hd:d ≠ 0) :
    cPair (X.F d) (Y.H φ) = if φ d = 0 then 0 else -pairing X Y := by
  split_ifs with h₀
  · obtain ⟨_, _, fr⟩ := exFrame6 hφ hd h₀
    exact (h.mvPEqEval3 fr).hMatEqZero7
  · obtain ⟨_, _, fr⟩ := exFrame4 hφ h₀
    exact (h.mvPEqEval3 fr).DifferentiableCondition
/-- 推出cPair (X.F u) (Y.F v)=0 -/
theorem Compatible.matEqZero26 (h:Compatible X Y) {u v} (huv:LinearIndependent (ZMod p) ![u, v]) :
    cPair (X.F u) (Y.F v) = 0 := by
  obtain ⟨_, _, fr, -⟩ := frame3 huv
  exact (h.mvPEqEval3 fr.symm).hMatEqZero6
/-- 推出cPair (X.H φ) (Y.H ψ)=0 -/
theorem Compatible.matEqZero29 (h:Compatible X Y) {φ ψ} (hφ:NZFS p φ) (hψ:NZFS p ψ)
    (huv:LinearIndependent (ZMod p) ![φ, ψ]):cPair (X.H φ) (Y.H ψ) = 0 := by
  obtain ⟨_, _, fr, -⟩ := frameE hφ hψ huv
  exact (h.mvPEqEval3 fr.symm).hMatEqZero5
/-- smul与box换序 -/
private theorem contContEq (g:evGL p) (x y:M.F):a.smul g (APF.RMA.box x y) = (APF.RMA.box (a.smul g x) (a.smul g y)) := coneE _ _ x y
/-- 化简核对APF.RMA.box的等式 -/
theorem smulEqCongEq (X:PHM a) {u v u' v'} (h:LinearIndependent (ZMod p) ![u, v])
    (hs:Submodule.span (ZMod p) {u, v} = Submodule.span (ZMod p) {u', v'}) :
    (APF.RMA.box (X.F u) (X.F v)) = (APF.RMA.box (X.F u') (X.F v')) := by
  refine span32 (P := ⊤) (B := fun u v => (APF.RMA.box (X.F u) (X.F v))) (fun _ _ => boxMidEqL _ _)
    (fun c u v hc => by rw [X.F_smul c u hc]) (fun u _ v _ huv => ?_) trivial trivial h hs
  obtain ⟨φ, ψ, fr, h₁, h₂⟩ := frame3 huv
  obtain ⟨g, rfl, rfl, -⟩ := fr.exDerTwo h₁ h₂
  have ne:e p 0+e p 1 ≠ 0 := fun e => by simpa using congrArg (coordFn p 0) e
  rw [← map_add, ← X.smul_F g _ ne, ← sgLapplyEq, ← sgLapplyEq, ← contContEq, ← contContEq, X.box_F_add_self_left]
/-- 化简证核对neZeroEq的box变换 -/
theorem neZeroEq (X:PHM a) {u v u' v'} (hu:NZFS p u) (hvAux:NZFS p v)
    (h:LinearIndependent (ZMod p) ![u, v])
    (hs:Submodule.span (ZMod p) {u, v} = Submodule.span (ZMod p) {u', v'}) :
    (APF.RMA.box (X.H u) (X.H v)) = (APF.RMA.box (X.H u') (X.H v')) := by
  refine span32 (P := smZMod84 p) (B := fun u v => (APF.RMA.box (X.H u) (X.H v))) (fun _ _ => boxMidEqL _ _)
    (fun c u v hc => by rw [X.H_smul c u hc]) (fun φ hφ ψ hψ huv => ?_) hu.2 hvAux.2 h hs
  obtain ⟨u, v, fr, h₁, h₂⟩ := frameE ⟨huv.ne_zero 0, hφ⟩ ⟨huv.ne_zero 1, hψ⟩ huv
  obtain ⟨g, -, -, rfl, rfl⟩ := fr.exDerTwo h₁ h₂
  have fin:NZFS p (coordFn p 0+coordFn p 1) := ⟨fun e => by simpa using LinearMap.congr_fun e (ResGeo.e p 0),
    (smZMod84 p).add_mem (evMono 0).2 (evMono 1).2⟩
  rw [← LinearMap.add_comp, ← X.smul_H g _ fin, ← finsuppLapply11, ← finsuppLapply11, ← contContEq, ← contContEq, X.box_H_add_self_left]
/-- 构造L2F.stepCan所需见证 -/
private theorem impTopMap (X:PHM a) {u v φ ψ} (fr:frameA u v φ ψ) :
    L2F.IsOpp (APF.RMA.box (X.F u) (X.F v)) (APF.RMA.box (X.H φ) (X.H ψ)) ∧ ∀ z, L2F.stepCan (X.F u) (X.H φ) z → L2F.stepCan (X.F v) (X.H ψ) z →
      L2F.stepCan (APF.RMA.box (X.F u) (X.F v)) (APF.RMA.box (X.H φ) (X.H ψ)) z := by
  have o₁ := X.valEqZero32 fr.hIntegrableOnGtRel_2 fr.hValueNeZero_3
  have o₂ := X.valEqZero32 fr.hIntegrableOnGtRel fr.hValueNeZero_6
  obtain ⟨k₁, k₂⟩ := (X.topSmul.impTop fr.symm).2.2
  exact ⟨o₂.box o₁ k₁ k₂, fun z h₁ h₂ => o₂.boxHz o₁ k₁ k₂ h₂ h₁⟩
/-- 推出L2F.IsOpp X.V X.V' -/
theorem zeroNeOneSub (X:PHM a):L2F.IsOpp X.V X.V' := (X.impTopMap (frame53 zero_ne_one)).1
/-- 构造cPair所需见证 -/
theorem mat184 (X:PHM a) {χ:FpDual p} (hχ:χ = 0 ∨ NZFS p χ) {S:M.Sub Unit}
    (h: ∀ v ψ, χ v = 0 → NZFS p ψ → ψ v ≠ 0 → L2F.PairingsAt (X.F v) (X.H ψ) S) {v ψ} (hvAux:χ v = 0)
    (hψ:NZFS p ψ) (h':ψ v ≠ 0):cPair (L2F.ofLatEl S) (X.F v) = 0 ∧ cPair (L2F.ofLatEl S) (X.H ψ) = 0 := by
  obtain ⟨N, hN⟩ := atTopE hχ hψ h'
  have signE: ∀ i, cPair (L2F.ofLatEl S) (X.f (i+N)) = cPair (L2F.ofLatEl S) (X.F v) ∧
      cPair (L2F.ofLatEl S) (X.h (i+N)) = -cPair (L2F.ofLatEl S) (X.F v) := fun i => by
    obtain ⟨hn, ψ', fin, n₁, n₂⟩ := hN (i+N) (Nat.le_add_left N i)
    have k₁:_+_ = _ := h v ψ' hvAux fin n₁
    have k₂:_+_ = _ := h _ ψ' hn fin n₂
    have k₃:_+_ = _ := h _ _ hn (evMono (i+N)) (by simp)
    constructor <;> linarith
  have le := tNonpos (ξ := L2F.ofLatEl S) (fun n => (X.pow44 (addRightEmbedding N) n).1.le)
    fun i => ((matE _ _).trans (signE i).1).ge
  have ge := tNonpos (ξ := L2F.ofLatEl S) (fun n => (X.pow44 (addRightEmbedding N) n).2.le)
    fun i => ((matE _ _).trans (signE i).2).ge
  have k:_+_ = _ := h v ψ hvAux hψ h'
  constructor <;> linarith
/-- 用smul推出L2F.IsOpp -/
theorem setoid4 (X:PHM a) {s t} (h:s ≠ t):L2F.IsOpp (X.ptFil s) (X.ptFil t) := by
  have fr := frame56 h
  obtain ⟨k₁, k₂⟩ := (X.topSmul.impTop fr.symm).2.2
  have := (X.valEqZero32 fr.hIntegrableOnGtRel fr.hValueNeZero_6).symm.box (X.valEqZero32 fr.hIntegrableOnGtRel_2 fr.hValueNeZero_3) k₁.symm k₂.symm
  rw [boxMidEqL (X.H _)] at this
  exact this.smul _
/-- 环化简合并积与差的条件 -/
private theorem Compatible.mat569 (h:Compatible X Y) {u v φ ψ} (fr:frameA u v φ ψ) :
    cPair (APF.RMA.box (X.F u) (X.H ψ)) (APF.RMA.box (Y.F u) (Y.H ψ)) = 2*pairing X Y ∧ cPair (APF.RMA.box (X.F u) (X.H ψ)) (APF.RMA.box (Y.F v) (Y.H φ)) = -(2*pairing X Y) := by
  have hImMono := X.valEqZero32 fr.hIntegrableOnGtRel fr.hValueNeZero_6
  have hAddRightEmb2 := Y.valEqZero32 fr.hIntegrableOnGtRel_2 fr.hValueNeZero_3
  have hAddRightEmb := Y.valEqZero32 fr.hIntegrableOnGtRel fr.hValueNeZero_6
  have hImpTopE := (hImMono.evalIffEval (X.topSmul.impTop fr.symm).2.2.1).symm
  obtain ⟨hImpTop_4, hImpTop_2, hImpTop_3, hImpTop⟩ := h.symm.impTop fr.symm
  have t := h.mvPEqEval3 fr
  have t' := h.mvPEqEval3 fr.symm
  constructor
  · rw [BindD.matBd24 hImMono.symm hAddRightEmb.symm hImpTopE (hImMono.evalIffEval hImpTop_3).symm (hImMono.evalIffEval hImpTop_2).symm
      (hAddRightEmb.evalIffEval (h.impTop fr.symm).2.2.1).symm (hAddRightEmb.evalIffEval (Y.topSmul.impTop fr.symm).2.2.1).symm
      (hAddRightEmb.evalIffEval (h.impTop fr.symm).2.1).symm, t.hcoordInl, t.hMatEqZero4, t'.hMatEqZero7, t'.HH]
    ring
  · rw [BindD.matBd24 hImMono.symm hAddRightEmb2.symm hImpTopE (hImMono.evalIffEval hImpTop_4).symm (hImMono.evalIffEval hImpTop).symm
      (hAddRightEmb2.evalIffEval (h.impTop fr).1).symm (hAddRightEmb2.evalIffEval (Y.topSmul.impTop fr).2.2.1).symm
      (hAddRightEmb2.evalIffEval (h.impTop fr).2.2.2).symm, t'.hMatEqZero6, t'.HF, t.DifferentiableCondition, t.hMatEqZero5]
    ring
/-- 选取t满足X.V -/
private theorem yId4 (s:OnePoint (ZMod p)): ∃ t, s ≠ t ∧ ∀ X:PHM a,
    X.V = (APF.RMA.box (X.F (ptVec s)) (X.F (ptVec t))) ∧ X.V' = (APF.RMA.box (X.H (ptCovec t)) (X.H (ptCovec s))) := by
  have fr:frameA (e p 0) (e p 1) (coordFn p 0) (coordFn p 1) := frame53 zero_ne_one
  have fin: ∀ (c:ZMod p) (X:PHM a), X.V = (APF.RMA.box (X.F (ptVec c)) (X.F (ptVec OnePoint.infty))) ∧
      X.V' = (APF.RMA.box (X.H (ptCovec OnePoint.infty)) (X.H (ptCovec c))) := fun c X =>
    ⟨X.smulEqCongEq fr.pEqZero (smId67 c), X.neZeroEq fr.hIntegrableOnGtRel_2 fr.hIntegrableOnGtRel fr.indep' (smId60 c)⟩
  induction s using OnePoint.rec with
  | infty => exact ⟨_, OnePoint.infty_ne_coe 0, fun X =>
      ⟨(fin 0 X).1.trans (boxMidEqL _ _), (fin 0 X).2.trans (boxMidEqL _ _)⟩⟩
  | coe c => exact ⟨_, OnePoint.coe_ne_infty c, fin c⟩
/-- 分类证转换数域求cPair的值 -/
theorem Compatible.mat87 (h:Compatible X Y) (s t) [Decidable (s = t)] :
    cPair (X.ptFil s) (Y.ptFil t) = if s = t then pairing X Y/2 else -pairing X Y/2 := by
  rw [ptFil, ptFil, mat9]
  split_ifs with hst
  · obtain ⟨t', ht', -⟩ := yId4 (a := a) s
    rw [← hst, (h.mat569 (frame56 ht')).1]
    push_cast
    ring
  · rw [(h.mat569 (frame56 hst)).2]
    push_cast
    ring
/-- 化简证环化简验证L2F.stepCan -/
theorem Compatible.setoidA9 (h:Compatible X Y) {s t} (hst:s ≠ t) :
    L2F.stepCan (Y.ptFil s) (Y.ptFil t) (X.ptFil s) ∧ L2F.stepCan (Y.ptFil s) (Y.ptFil t) (X.ptFil t) := by
  classical
  simp only [(Y.setoid4 hst).sEqStep, h.mat87, hst, hst.symm, ↓reduceIte]
  constructor <;> ring
/-- 构造L2F.stepCan所需见证 -/
theorem Compatible.setoid5 (h:Compatible X Y) (s):L2F.stepCan Y.V Y.V' (X.ptFil s) ∧
    L2F.stepCan Y.V Y.V' (X.F (ptVec s)) ∧ L2F.stepCan Y.V Y.V' (X.H (ptCovec s)) := by
  obtain ⟨t, hst, hV⟩ := yId4 (a := a) s
  have fr := frame56 hst
  have instFintypeAux := (Y.impTopMap fr).2 _ (h.impTop fr).1 (h.impTop fr.symm).2.2.1
  have trEqMul := (Y.impTopMap fr).2 _ (h.impTop fr).2.2.2 (h.impTop fr.symm).2.1
  rw [← (hV Y).1, ← (hV Y).2] at instFintypeAux trEqMul
  exact ⟨Y.zeroNeOneSub.smulStep (Y.zeroNeOneSub.stepA instFintypeAux trEqMul) _, instFintypeAux, trEqMul⟩
/-- 将数乘写作x值 -/
private theorem xE53 (x:M.F):(1/2:ℝ≥0) • (APF.RMA.box x x) = x := by
  rw [boxE, add5, add_halves, one_smul]
/-- 由ptFil推得setoid2 -/
theorem setoid2 (X:PHM a) (s):(APF.RMA.box (X.ptFil s) ((1/2:ℝ≥0) • X.V)) = X.F (ptVec s) ∧
    (APF.RMA.box (X.ptFil s) ((1/2:ℝ≥0) • X.V')) = X.H (ptCovec s) := by
  obtain ⟨t, hst, hV⟩ := yId4 (a := a) s
  have fr := frame56 hst
  have o₁ := X.valEqZero32 fr.hIntegrableOnGtRel_2 fr.hValueNeZero_3
  have o₂ := X.valEqZero32 fr.hIntegrableOnGtRel fr.hValueNeZero_6
  have k₁ := o₁.evalIffEval (X.topSmul.impTop fr).2.2.2
  have k₂ := (o₂.evalIffEval (X.topSmul.impTop fr.symm).2.2.1).symm
  constructor
  · rw [ptFil, ← boxE, (hV X).1, BindD.hnEq o₂.symm k₂ k₂, xE53]
  · rw [ptFil, ← boxE, (hV X).2, boxMidEqL (X.F _), boxMidEqL (X.H (ptCovec t)), BindD.hnEq o₁ k₁ k₁,
      xE53]
/-- 改写得X.ptFil s=Y.ptFil s -/
theorem Eqv.setoidA (h:Eqv X Y) (s):X.ptFil s = Y.ptFil s := by
  rw [PHM.ptFil, PHM.ptFil, h.F (valNeZero5 s), h.H (linZeroApply s)]
/-- 证明smul与数乘相容 -/
private theorem contContEq2 (g:evGL p) (t:ℝ≥0) (x:M.F):a.smul g (t • x) = t • a.smul g x := cone2 _ _ t x
/-- 验证数乘满足a.smul -/
private theorem setoid28 (X:PHM a) {m:ℕ} (hm:m ≠ 0) :
    a.smul (sgZMod5 p 1 m) (X.ptFil (0:ZMod p)) = (1/2:ℝ≥0) • (APF.RMA.box (X.h m) (X.f 0)) ∧
      a.smul (sgZMod5 p 1 m) (X.ptFil OnePoint.infty) = (1/2:ℝ≥0) • (APF.RMA.box (X.f m) (X.h 0)) := by
  have zero:X.ptFil (0:ZMod p) = (1/2:ℝ≥0) • (APF.RMA.box (X.h 1) (X.f 0)) := by
    change _ • (APF.RMA.box (X.F (e p 0+(0:ZMod p) • e p 1)) (X.H ((0:ZMod p) • coordFn p 0-coordFn p 1))) = _
    rw [boxMidEqL, zero_smul, zero_smul, add_zero, zero_sub, ← neg_one_smul (ZMod p),
      X.H_smul _ _ (neg_ne_zero.2 one_ne_zero)]
  have infty:X.ptFil OnePoint.infty = (1/2:ℝ≥0) • (APF.RMA.box (X.f 1) (X.h 0)) := rfl
  simp only [zero, infty, contContEq2, contContEq, sgLapplyEq, finsuppLapply11, sgZMod5, sgZMod9, sgZMod10, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne zero_ne_one hm.symm, and_self]
/-- 化简证(distUnder的收敛性 -/
theorem tendstoGtSetoid (X:PHM a) (n:ℕ) :
    Tendsto (distUnder fun l => a.smul (sgZMod5 p 1 (l+n+1)) (X.ptFil (0:ZMod p))) atTop
      (𝓝 ((1/2:ℝ≥0) • X.f 0)) ∧
    Tendsto (distUnder fun l => a.smul (sgZMod5 p 1 (l+n+1)) (X.ptFil OnePoint.infty)) atTop
      (𝓝 ((1/2:ℝ≥0) • X.h 0)) := by
  have comapBd := fun l => (X.topSmul.impTop (frame53 (l+n).succ_ne_zero.symm)).2.2
  have sumsA := X.pow44 (addRightEmbedding (n+1))
  simp only [fun l => (X.setoid28 (l+n).succ_ne_zero).1, fun l => (X.setoid28 (l+n).succ_ne_zero).2]
  exact ⟨tendstoGtTop52 X.antipodal (fun l => X.antipodal.evalIffEval (comapBd l).2) (fun k => (sumsA k).2) _,
    tendstoGtTop52 X.antipodal.symm (fun l => (X.antipodal.evalIffEval (comapBd l).1).symm) (fun k => (sumsA k).1) _⟩
end PHM
end APF.ResGeo
end
end

/- P.M05757 -/
section
open Filter Topology
open scoped NNReal
noncomputable section
namespace APF.ResGeo.ContTwo
open RMA PHM
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] {M N:FMS.{0} K}
variable {a:Action (evGL p) M} {b:Action (evGL p) N} {X Y:PHM a}
/-- 证明smul与数乘相容 -/
theorem contContEq2 {G:Type} [Group G] (a:Action G M) (g:G) (t:ℝ≥0) (x:M.F) :
    a.smul g (t • x) = t • a.smul g x := cone2 _ _ t x
/-- smul与box换序 -/
theorem contContEq {G:Type} [Group G] (a:Action G M) (g:G) (x y:M.F) :
    a.smul g (APF.RMA.box x y) = (APF.RMA.box (a.smul g x) (a.smul g y)) := coneE _ _ x y
/-- 模型公理中a.smul g连续 -/
theorem cont19 {G:Type} [Group G] (a:Action G M) (g:G):Continuous (a.smul g) :=
  (isoCone2 _ _).continuous
/-- 改写证使X.H φ与数乘相等 -/
theorem filterEqLim {v:FpSpace p} {φ:FpDual p} (hφ:NZFS p φ) (h:φ v ≠ 0) :
    ∃ g:evGL p, ∀ X:PHM a, X.F v = a.smul g (X.f 0) ∧ X.H φ = a.smul g (X.h 0) := by
  obtain ⟨g, hvAux, hg⟩ := algCard hφ h
  refine ⟨g, fun X => ⟨by rw [X.smul_F g _ (valNeZero3 0), hvAux], ?_⟩⟩
  rw [X.smul_H g _ (evMono 0), ← X.H_smul _ φ (inv_ne_zero h), ← hg]
/-- 化简得coordFn p i (e p i)≠0 -/
theorem valNeZero137 (i:ℕ):coordFn p i (e p i) ≠ 0 := by simp
/-- 推出L2F.IsOpp (X.f i) (X.h i) -/
theorem eqNeElim (X:PHM a) (i:ℕ):L2F.IsOpp (X.f i) (X.h i) := X.valEqZero32 (evMono i) (valNeZero137 i)
/-- 化简得Y.IsBalancedAt i (X.f j) -/
theorem eqNeElim2 (h:Compatible X Y) (i j:ℕ):Y.IsBalancedAt i (X.f j) :=
  h.impTopSmulEq (evMono i) (valNeZero137 i) (valNeZero3 j) <|
    (eq_or_ne i j).elim (fun e => .inr ⟨1, by simp [e]⟩) fun e => .inl (by simp [e])
/-- 化简得Y.IsBalancedAt i (X.h j) -/
theorem eqNeElim3 (h:Compatible X Y) (i j:ℕ):Y.IsBalancedAt i (X.h j) :=
  h.impTopLeftNeZeroSmul (evMono i) (valNeZero137 i) (evMono j) <|
    (eq_or_ne j i).elim (fun e => .inr ⟨1, by simp [e]⟩) fun e => .inl (by simp [e])
/-- 化简得cPair (X.f i) (Y.h j)=0 -/
theorem valEqZero255 (h:Compatible X Y) {i j:ℕ} (hij:i ≠ j):cPair (X.f i) (Y.h j) = 0 := by
  rw [h.matEqInt2 (evMono j) (valNeZero3 i), ite_eq_left (by simp [hij.symm])]
/-- 改写得cPair (X.h i) (Y.f j)=0 -/
theorem valEqZero199 (h:Compatible X Y) {i j:ℕ} (hij:i ≠ j):cPair (X.h i) (Y.f j) = 0 := by
  rw [matE, valEqZero255 h.symm hij.symm]
/-- 改写得cPair (X.f i) (Y.f j)=0 -/
theorem valEqZero155 (h:Compatible X Y) {i j:ℕ} (hij:i ≠ j):cPair (X.f i) (Y.f j) = 0 := by
  have := (eqNeElim Y j).mat61 (eqNeElim2 h j i)
  rw [valEqZero255 h hij] at this
  exact neg_eq_zero.1 this.symm
/-- 改写得cPair (X.h i) (Y.h j)=0 -/
theorem valEqZero297 (h:Compatible X Y) {i j:ℕ} (hij:i ≠ j):cPair (X.h i) (Y.h j) = 0 := by
  rw [(eqNeElim Y j).mat61 (eqNeElim3 h j i), valEqZero199 h hij, neg_zero]
section Two
variable {L:Type*} [CRL L] {n n' m m' x y:L2F L} (hn:L2F.IsOpp n n') (hm:L2F.IsOpp m m')
  (aeval0:L2F.stepCan m m' n) (casesZero:L2F.stepCan n n' x) (ny:L2F.stepCan n n' y) (valuationBound:L2F.stepCan m m' x)
  (my:L2F.stepCan m m' y)
include hn hm aeval0 casesZero ny valuationBound my
/-- 把box嵌套改为右结合 -/
theorem valBdEq:(APF.RMA.box (APF.RMA.box n m) (APF.RMA.box x y)) = (APF.RMA.box (APF.RMA.box n x) (APF.RMA.box m y)) := by
  rw [boxMidEqL n x, boxMidEqL m y, boxMidEqL (APF.RMA.box n m),
    BindD.elimBoxEq2 hn hm (hn.evalIffEval casesZero) (hn.evalIffEval ny) (hm.evalIffEval valuationBound) (hm.evalIffEval my) (hm.evalIffEval aeval0)]
/-- 化简证cPair为零 -/
theorem valEqZero237 (h₁:cPair n x = 0) (h₂:cPair n y = 0) (h₃:cPair m x = 0) (h₄:cPair m y = 0) :
    cPair (APF.RMA.box n m) (APF.RMA.box x y) = 0 := by
  rw [matE, hm.matBd aeval0 (hm.stepA valuationBound my), matE _ n, matE _ m, hn.matE15 casesZero ny,
    hm.matE15 valuationBound my, h₁, h₂, h₃, h₄]
  simp
end Two
/-- 把box嵌套改为右结合 -/
theorem inrOneSmulEq (h:Compatible X Y) {u v:FpSpace p} {φ:FpDual p} (hφ:NZFS p φ) (hu:φ u ≠ 0) (hvAux:v ≠ 0)
    (h₀:φ v = 0):(APF.RMA.box (APF.RMA.box (X.F u) (Y.F u)) (APF.RMA.box (X.F v) (Y.F v))) = (APF.RMA.box (APF.RMA.box (X.F u) (X.F v)) (APF.RMA.box (Y.F u) (Y.F v))) :=
  valBdEq (X.valEqZero32 hφ hu) (Y.valEqZero32 hφ hu)
    (h.impTopSmulEq hφ hu (fun e => hu (by simp [e])) (.inr ⟨1, (one_smul _ _).symm⟩))
    (X.topSmul.impTopSmulEq hφ hu hvAux (.inl h₀)) (h.symm.impTopSmulEq hφ hu hvAux (.inl h₀)) (h.impTopSmulEq hφ hu hvAux (.inl h₀))
    (Y.topSmul.impTopSmulEq hφ hu hvAux (.inl h₀))
/-- 把box嵌套改为右结合 -/
theorem inrOneSmulEq2 (h:Compatible X Y) {u:FpSpace p} {φ ψ:FpDual p} (hφ:NZFS p φ) (hu:φ u ≠ 0)
    (hψ:NZFS p ψ) (h₀:ψ u = 0) :
    (APF.RMA.box (APF.RMA.box (X.H φ) (Y.H φ)) (APF.RMA.box (X.H ψ) (Y.H ψ))) = (APF.RMA.box (APF.RMA.box (X.H φ) (X.H ψ)) (APF.RMA.box (Y.H φ) (Y.H ψ))) :=
  valBdEq (X.valEqZero32 hφ hu).symm (Y.valEqZero32 hφ hu).symm
    (h.impTopLeftNeZeroSmul hφ hu hφ (.inr ⟨1, (one_smul _ _).symm⟩)).symm
    (X.topSmul.impTopLeftNeZeroSmul hφ hu hψ (.inl h₀)).symm (h.symm.impTopLeftNeZeroSmul hφ hu hψ (.inl h₀)).symm
    (h.impTopLeftNeZeroSmul hφ hu hψ (.inl h₀)).symm (Y.topSmul.impTopLeftNeZeroSmul hφ hu hψ (.inl h₀)).symm
/-- 把box嵌套改为右结合 -/
theorem inrOneSmulEq3 (h:Compatible X Y) {u:FpSpace p} {ψ:FpDual p} (hu:u ≠ 0) (hψ:NZFS p ψ) (h₀:ψ u = 0) :
    (APF.RMA.box (APF.RMA.box (X.F u) (Y.F u)) (APF.RMA.box (X.H ψ) (Y.H ψ))) = (APF.RMA.box (APF.RMA.box (X.F u) (X.H ψ)) (APF.RMA.box (Y.F u) (Y.H ψ))) := by
  obtain ⟨i, hi⟩ := valNeZero90 hu
  have hφ := evMono (p := p) i
  exact valBdEq (X.valEqZero32 hφ hi) (Y.valEqZero32 hφ hi) (h.impTopSmulEq hφ hi hu (.inr ⟨1, (one_smul _ _).symm⟩))
    (X.topSmul.impTopLeftNeZeroSmul hφ hi hψ (.inl h₀)) (h.symm.impTopLeftNeZeroSmul hφ hi hψ (.inl h₀)) (h.impTopLeftNeZeroSmul hφ hi hψ (.inl h₀))
    (Y.topSmul.impTopLeftNeZeroSmul hφ hi hψ (.inl h₀))
/-- 将dist化为距离 -/
theorem dist48 (h:Compatible X Y):dist (X.h 0) (Y.h 0) = dist (X.f 0) (Y.f 0) :=
  X.antipodal.dist11 Y.antipodal (eqNeElim3 h 0 0) (eqNeElim2 h.symm 0 0)
section LaxHom
variable (d:ZCom a b) (hX:L2F.IsOpp (d.lmIff (X.f 0)) (d.lmIff (X.h 0)))
include hX
/-- 构造L2F.IsOpp所需见证 -/
theorem cone37 {v:FpSpace p} {φ:FpDual p} (hφ:NZFS p φ) (h:φ v ≠ 0) :
    L2F.IsOpp (d.lmIff (X.F v)) (d.lmIff (X.H φ)) := by
  obtain ⟨g, hg⟩ := filterEqLim (a := a) hφ h
  rw [(hg X).1, (hg X).2, d.zModEq, d.zModEq]
  exact (cone5 _ _).2 hX
/-- lmIff与box换序 -/
theorem matConeEq {v:FpSpace p} {φ:FpDual p} (hφ:NZFS p φ) (h:φ v ≠ 0) {z:M.F}
    (hz:L2F.stepCan (X.F v) (X.H φ) z):d.lmIff (APF.RMA.box z (X.F v)) = (APF.RMA.box (d.lmIff z) (d.lmIff (X.F v))) :=
  antisymmBdEq d.toLaxHom (mat36 d.toLaxHom (cone37 d hX hφ h) hz).2.1.le
/-- lmIff与box换序 -/
theorem matConeEq2 {v:FpSpace p} {φ:FpDual p} (hφ:NZFS p φ) (h:φ v ≠ 0) {z:M.F}
    (hz:L2F.stepCan (X.F v) (X.H φ) z):d.lmIff (APF.RMA.box z (X.H φ)) = (APF.RMA.box (d.lmIff z) (d.lmIff (X.H φ))) :=
  antisymmBdEq d.toLaxHom (mat36 d.toLaxHom (cone37 d hX hφ h) hz).2.2.le
end LaxHom
section sf3
variable {S:ℕ → PHM a}
/-- 选取y满足Tendsto -/
theorem yE21 {x:M.F} (h:Tendsto (fun n => (S n).f 0) atTop (𝓝 x)) {v:FpSpace p} (hvAux:v ≠ 0) :
    ∃ y, Tendsto (fun n => (S n).F v) atTop (𝓝 y) ∧ ∀ X:PHM a, X.f 0 = x → X.F v = y := by
  obtain ⟨i, hi⟩ := valNeZero90 hvAux
  obtain ⟨g, hg⟩ := filterEqLim (a := a) (evMono i) hi
  refine ⟨a.smul g x, ?_, fun X e => by rw [(hg X).1, e]⟩
  simpa only [(hg _).1, Function.comp_def] using ((cont19 a g).tendsto x).comp h
/-- 选取y满足Tendsto -/
theorem yE22 {x:M.F} (h:Tendsto (fun n => (S n).h 0) atTop (𝓝 x)) {φ:FpDual p} (hφ:NZFS p φ) :
    ∃ y, Tendsto (fun n => (S n).H φ) atTop (𝓝 y) ∧ ∀ X:PHM a, X.h 0 = x → X.H φ = y := by
  obtain ⟨v, hvAux⟩ := valNeZero148 hφ
  obtain ⟨g, hg⟩ := filterEqLim (a := a) hφ hvAux
  refine ⟨a.smul g x, ?_, fun X e => by rw [(hg X).2, e]⟩
  simpa only [(hg _).2, Function.comp_def] using ((cont19 a g).tendsto x).comp h
/-- 改写得Compatible X Y -/
theorem yTop (hf:Tendsto (fun n => (S n).f 0) atTop (𝓝 (X.f 0)))
    (hh:Tendsto (fun n => (S n).h 0) atTop (𝓝 (X.h 0))) (h: ∀ n, Compatible (S n) Y):Compatible X Y := by
  obtain ⟨y, hy, eyA⟩ := yE21 hf (valNeZero3 1)
  obtain ⟨z, hz, ez⟩ := yE22 hh (evMono 1)
  rw [← eyA X rfl] at hy
  rw [← ez X rfl] at hz
  have cl := Y.antipodal.smulStep2.closed
  exact ⟨cl.mem_of_tendsto hf (.of_forall fun n => (h n).1), cl.mem_of_tendsto hh (.of_forall fun n => (h n).2.1),
    cl.mem_of_tendsto hy (.of_forall fun n => (h n).2.2.1), cl.mem_of_tendsto hz (.of_forall fun n => (h n).2.2.2)⟩
end sf3
section Cont
variable {E:Type*} [MetricSpace E] [RMA E] {x y:ℕ → E} {x' y':E}
/-- 由comp_def推得tendstoGtLim -/
theorem tendstoGtLim (hx:Tendsto x atTop (𝓝 x')) (hy:Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => cPair (x n) (y n)) atTop (𝓝 (cPair x' y')) := by
  simpa only [Function.comp_def] using (contGtMat.tendsto (x', y')).comp (hx.prodMk_nhds hy)
/-- 化简得cPair x' y'=0 -/
theorem valEqZero286 (hx:Tendsto x atTop (𝓝 x')) (hy:Tendsto y atTop (𝓝 y')) (h: ∀ n, cPair (x n) (y n) = 0) :
    cPair x' y' = 0 := tendsto_nhds_unique (tendstoGtLim hx hy) (by simpa only [h] using tendsto_const_nhds)
/-- 由comp_def推得tendstoGeDist -/
theorem tendstoGeDist [CAT0 E] (hx:Tendsto x atTop (𝓝 x')) (hy:Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => (APF.RMA.box (x n) (y n))) atTop (𝓝 (APF.RMA.box x' y')) := by
  simpa only [Function.comp_def] using (contGt.tendsto (x', y')).comp (hx.prodMk_nhds hy)
end Cont
end APF.ResGeo.ContTwo
end
end

/- P.M07125 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0 ContTwo
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] {M N P:FMS.{0} K}
variable {a:Action (evGL p) M} {b:Action (evGL p) N} {c:Action (evGL p) P}
/-- 要求IsPtModel含smul_F及smul_H -/
structure IsPtModel (a:Action (evGL p) M) (F:FpSpace p → M.F) (H:FpDual p → M.F):Prop where
  smul_F: ∀ (g:evGL p) d, d ≠ 0 → a.smul g (F d) = F (g.1 d)
  smul_H: ∀ (g:evGL p) φ, NZFS p φ → a.smul g (H φ) = H (φ ∘ₗ g.1.symm.toLinearMap)
  F_smul: ∀ (c:ZMod p) d, c ≠ 0 → F (c • d) = F d
  H_smul: ∀ (c:ZMod p) φ, c ≠ 0 → H (c • φ) = H φ
  mean:(F (e p 0)).mom1 = 0
  antipodal:L2F.IsOpp (F (e p 0)) (H (coordFn p 0))
  pairFF0:cPair (F (e p 0)) (F (e p 1)) = 0
  conePairing_F_H_eq_zero:cPair (F (e p 0)) (H (coordFn p 1)) = 0
  conePairing_H_H_eq_zero:cPair (H (coordFn p 0)) (H (coordFn p 1)) = 0
  box_F_add_self_left:(APF.RMA.box (F (e p 0+e p 1)) (F (e p 1))) = (APF.RMA.box (F (e p 0)) (F (e p 1)))
  box_H_add_self_left:(APF.RMA.box (H (coordFn p 0+coordFn p 1)) (H (coordFn p 1))) = (APF.RMA.box (H (coordFn p 0)) (H (coordFn p 1)))
/-- 定义toModel -/
def IsPtModel.toModel {F H} (h:IsPtModel a F H):PHM a := { h with F := F, H := H }
/-- 验证模型公理的L2F.IsOpp -/
def ZCom.DifferentiableIcc (d:ZCom a b) (X:PHM a):Prop := L2F.IsOpp (d.lmIff (X.f 0)) (d.lmIff (X.h 0))
/-- 验证模型公理的Y.f -/
def ZCom.NullH (d:ZCom a b) (X:PHM a) (Y:PHM b):Prop :=
  Y.f 0 = d.lmIff (X.f 0) ∧ Y.h 0 = d.lmIff (X.h 0)
namespace PHM
variable {X Y Z:PHM a}
/-- 逐点得X=Y -/
private theorem xEqY53 (hF: ∀ d, X.F d = Y.F d) (hH: ∀ φ, X.H φ = Y.H φ):X = Y := by
  cases X
  cases Y
  congr 1
  exacts [funext hF, funext hH]
/-- 验证数乘满足IsPtModel -/
theorem meanMulZeroGt (t:ℝ≥0) (X:PHM a):IsPtModel a (fun d => t • X.F d) fun φ => t • X.H φ where
  smul_F g d hd := by rw [contContEq2, X.smul_F g d hd]
  smul_H g φ hφ := by rw [contContEq2, X.smul_H g φ hφ]
  F_smul c d hc := by rw [X.F_smul c d hc]
  H_smul c φ hc := by rw [X.H_smul c φ hc]
  mean := by rw [L2F.mul2, X.mean, mul_zero]
  antipodal := X.antipodal.smul t
  pairFF0 := by rw [mat9, X.pairFF0, mul_zero]
  conePairing_F_H_eq_zero := by rw [mat9, X.conePairing_F_H_eq_zero, mul_zero]
  conePairing_H_H_eq_zero := by rw [mat9, X.conePairing_H_H_eq_zero, mul_zero]
  box_F_add_self_left := by rw [← boxE, ← boxE, X.box_F_add_self_left]
  box_H_add_self_left := by rw [← boxE, ← boxE, X.box_H_add_self_left]
/-- 用toModel定义smul -/
def smul (t:ℝ≥0) (X:PHM a):PHM a := (meanMulZeroGt t X).toModel
/-- 赋予ℝ≥0 (PHM a)标量作用 -/
instance:SMul ℝ≥0 (PHM a) := ⟨smul⟩
/-- 按定义得(t•X).F d=t•X.F d -/
@[simp] theorem nullEq (t:ℝ≥0) (X:PHM a) (d):(t • X).F d = t • X.F d := rfl
/-- 按定义得(t•X).H φ=t•X.H φ -/
@[simp] theorem smulEqEq (t:ℝ≥0) (X:PHM a) (φ):(t • X).H φ = t • X.H φ := rfl
/-- 化简验证IsPtModel -/
theorem meanZeroGt (h:Compatible X Y):IsPtModel a (fun d => (APF.RMA.box (X.F d) (Y.F d))) fun φ => (APF.RMA.box (X.H φ) (Y.H φ)) where
  smul_F g d hd := by rw [contContEq, X.smul_F g d hd, Y.smul_F g d hd]
  smul_H g φ hφ := by rw [contContEq, X.smul_H g φ hφ, Y.smul_H g φ hφ]
  F_smul c d hc := by rw [X.F_smul c d hc, Y.F_smul c d hc]
  H_smul c φ hc := by rw [X.H_smul c φ hc, Y.H_smul c φ hc]
  mean := by rw [L2F.addE, X.mean, Y.mean, add_zero]
  antipodal := Y.antipodal.box X.antipodal h.1 h.2.1
  pairFF0 := valEqZero237 X.antipodal Y.antipodal h.1 (eqNeElim2 X.topSmul 0 1) (eqNeElim2 h.symm 0 1) (eqNeElim2 h 0 1)
    (eqNeElim2 Y.topSmul 0 1) X.pairFF0 (valEqZero155 h zero_ne_one) (valEqZero155 h.symm zero_ne_one) Y.pairFF0
  conePairing_F_H_eq_zero := valEqZero237 X.antipodal Y.antipodal h.1 (eqNeElim3 X.topSmul 0 1) (eqNeElim3 h.symm 0 1) (eqNeElim3 h 0 1)
    (eqNeElim3 Y.topSmul 0 1) X.conePairing_F_H_eq_zero (valEqZero255 h zero_ne_one) (valEqZero255 h.symm zero_ne_one) Y.conePairing_F_H_eq_zero
  conePairing_H_H_eq_zero := valEqZero237 X.antipodal.symm Y.antipodal.symm h.2.1.symm (eqNeElim3 X.topSmul 0 1).symm
    (eqNeElim3 h.symm 0 1).symm (eqNeElim3 h 0 1).symm (eqNeElim3 Y.topSmul 0 1).symm X.conePairing_H_H_eq_zero
    (valEqZero297 h zero_ne_one) (valEqZero297 h.symm zero_ne_one) Y.conePairing_H_H_eq_zero
  box_F_add_self_left := by
    rw [inrOneSmulEq h (evMono 0) (by simp) (valNeZero3 1) (by simp),
      inrOneSmulEq h (evMono 0) (by simp) (valNeZero3 1) (by simp), X.box_F_add_self_left, Y.box_F_add_self_left]
  box_H_add_self_left := by
    rw [inrOneSmulEq2 h (u := e p 0) addZMod (by simp) (evMono 1) (by simp),
      inrOneSmulEq2 h (u := e p 0) (evMono 0) (by simp) (evMono 1) (by simp), X.box_H_add_self_left, Y.box_H_add_self_left]
/-- 取值为(meanZeroGt h).toModel -/
def box (X Y:PHM a) (h:Compatible X Y):PHM a := (meanZeroGt h).toModel
/-- 按定义，把F化为APF.RMA.box -/
@[simp] theorem boxE6 (h:Compatible X Y) (d):(X.box Y h).F d = (APF.RMA.box (X.F d) (Y.F d)) := rfl
/-- 按定义，把H化为APF.RMA.box -/
@[simp] theorem boxE8 (h:Compatible X Y) (φ):(X.box Y h).H φ = (APF.RMA.box (X.H φ) (Y.H φ)) := rfl
/-- 验证模型公理的Compatible -/
def IsBoxSum (X Y Z:PHM a):Prop := Compatible X Y ∧ Z.f 0 = (APF.RMA.box (X.f 0) (Y.f 0)) ∧ Z.h 0 = (APF.RMA.box (X.h 0) (Y.h 0))
/-- 要求存在Y使IsBoxSum X Y Z -/
def Le (X Z:PHM a):Prop := ∃ Y, IsBoxSum X Y Z
/-- 按定义得IsBoxSum X Y (X.box Y h) -/
theorem boxCondBox (h:Compatible X Y):IsBoxSum X Y (X.box Y h) := ⟨h, rfl, rfl⟩
/-- 分类验证IsPtModel -/
theorem iteEqLeftGt2 (X:PHM a) :
    IsPtModel (a.comp (rankLeMinpoly p)) (fun d => X.H (finsuppCombination d))
      fun φ => open Classical in if NZFS p φ then X.F (injMono2 φ) else 0 where
  smul_F g d hd := by rw [Action.subAppEq, X.smul_H _ _ (injectiveMono hd), ← evGeTopEq]
  smul_H g φ hφ := by
    rw [ite_eq_left hφ, ite_eq_left (hφ.toLinOnePt g), Action.subAppEq, X.smul_F _ _ (injNeZero hφ), injMonoId2 g hφ]
  F_smul c d hc := by rw [finsuppCongrEq, X.H_smul c _ hc]
  H_smul c φ hc := by
    by_cases hφ:NZFS p φ
    · rw [ite_eq_left hφ, ite_eq_left (hφ.smul hc), convNeZeroEq hc hφ, X.F_smul c _ hc]
    · rw [ite_eq_right hφ, ite_eq_right (mt (iffSmulInvCancel hc).1 hφ)]
  mean := by rw [finsuppLapply3, X.valEqZero89 (evMono 0)]
  antipodal := by simpa only [finsuppLapply3, ite_eq_left (evMono _), injMono] using X.antipodal.symm
  pairFF0 := by simpa only [finsuppLapply3] using X.conePairing_H_H_eq_zero
  conePairing_F_H_eq_zero := by
    simpa only [finsuppLapply3, ite_eq_left (evMono _), injMono] using valEqZero199 X.topSmul zero_ne_one
  conePairing_H_H_eq_zero := by simpa only [ite_eq_left (evMono _), injMono] using X.pairFF0
  box_F_add_self_left := by simpa only [add239, finsuppLapply3] using X.box_H_add_self_left
  box_H_add_self_left := by
    simpa only [ite_eq_left (evMono _), ite_eq_left addZMod, injMono, add188] using X.box_F_add_self_left
/-- 用toModel定义evalE3 -/
def evalE3 (X:PHM a):PHM (a.comp (rankLeMinpoly p)) := (iteEqLeftGt2 X).toModel
/-- 按定义，把X.evalE3.F化为X.H -/
theorem evalId12L (X:PHM a) (d):X.evalE3.F d = X.H (finsuppCombination d) := rfl
/-- 推出X.evalE3.H φ=X.F (injMono2 φ) -/
theorem evalE20 (X:PHM a) {φ} (h:NZFS p φ):X.evalE3.H φ = X.F (injMono2 φ) := ite_eq_left h
/-- 改写得X.evalE3.f i=X.h i -/
@[simp] theorem evalId (X:PHM a) (i):X.evalE3.f i = X.h i := by
  rw [f, evalId12L X, finsuppLapply3]
/-- 改写得X.evalE3.h i=X.f i -/
@[simp] theorem evalId3L (X:PHM a) (i):X.evalE3.h i = X.f i := by
  rw [h, evalE20 X (evMono i), injMono]
/-- 构造IsPtModel所需见证 -/
theorem zModGt40 (X:PHM a) (ι:ℕ ↪ ℕ) :
    IsPtModel (a.comp (valEqOne7 p ι)) (fun d => X.F (zMod14 ι d)) fun φ => X.H (finsuppDom ι φ) := by
  obtain ⟨g, hvAux, hφ⟩ := iciBd (p := p) ι
  have f₀:X.F (zMod14 ι (e p 0)) = a.smul g (X.f 0) := by rw [X.smul_F g _ (valNeZero3 0), hvAux _ (by simp)]
  have f₁:X.F (zMod14 ι (e p 1)) = a.smul g (X.f 1) := by rw [X.smul_F g _ (valNeZero3 1), hvAux _ (by simp)]
  have f₂:X.F (zMod14 ι (e p 0+e p 1)) = a.smul g (X.F (e p 0+e p 1)) := by
    rw [X.smul_F g _ addNeZero3, hvAux _ (by simp)]
  have h₀:X.H (finsuppDom ι (coordFn p 0)) = a.smul g (X.h 0) := by rw [X.smul_H g _ (evMono 0), ← hφ _ (by simp)]
  have h₁:X.H (finsuppDom ι (coordFn p 1)) = a.smul g (X.h 1) := by rw [X.smul_H g _ (evMono 1), ← hφ _ (by simp)]
  have h₂:X.H (finsuppDom ι (coordFn p 0+coordFn p 1)) = a.smul g (X.H (coordFn p 0+coordFn p 1)) := by
    rw [X.smul_H g _ addZMod, ← hφ _ (by simp)]
  exact {
    smul_F g d hd := by
      rw [Action.subAppEq, X.smul_F _ _ ((map_ne_zero_iff _ (inj8 ι)).2 hd), zMod22]
    smul_H g φ hφ := by rw [Action.subAppEq, X.smul_H _ _ (hφ.finsuppDom ι), ← rangeEquivEq]
    F_smul c d hc := by rw [LinearMap.map_smul, X.F_smul c _ hc]
    H_smul c φ hc := by rw [smulEqIteEq, X.H_smul c _ hc]
    mean := by rw [zMod10, X.normE (valNeZero3 _)]
    antipodal := by rw [f₀, h₀]; exact (cone5 _ _).2 X.antipodal
    pairFF0 := by rw [f₀, f₁]; exact (mat20 _ _ _ _).trans X.pairFF0
    conePairing_F_H_eq_zero := by rw [f₀, h₁]; exact (mat20 _ _ _ _).trans X.conePairing_F_H_eq_zero
    conePairing_H_H_eq_zero := by rw [h₀, h₁]; exact (mat20 _ _ _ _).trans X.conePairing_H_H_eq_zero
    box_F_add_self_left := by rw [f₀, f₁, f₂, ← contContEq, ← contContEq, X.box_F_add_self_left]
    box_H_add_self_left := by rw [h₀, h₁, h₂, ← contContEq, ← contContEq, X.box_H_add_self_left] }
/-- 用toModel定义rkBd -/
def rkBd (X:PHM a) (ι:ℕ ↪ ℕ):PHM (a.comp (valEqOne7 p ι)) := (zModGt40 X ι).toModel
/-- 推出(X.rkBd ι).f i=X.f (ι i) -/
@[simp] theorem coeff10 (X:PHM a) (ι i):(X.rkBd ι).f i = X.f (ι i) := congrArg X.F (zMod10 ι i)
/-- 推出(X.rkBd ι).h i=X.h (ι i) -/
@[simp] theorem rkBd2 (X:PHM a) (ι i):(X.rkBd ι).h i = X.h (ι i) := congrArg X.H (finsuppLapply ι i)
/-- 化简验证IsPtModel -/
theorem smulEqGt (d:ZCom a b) (h:d.DifferentiableIcc X) :
    IsPtModel b (fun v => d.lmIff (X.F v)) fun φ => d.lmIff (X.H φ) := by
  have kf := eqNeElim2 X.topSmul 0 1
  have hMap := eqNeElim3 X.topSmul 0 1
  have s₀ := evMono (p := p) 0
  have s₁ := evMono (p := p) 1
  have s₂ := addZMod (p := p)
  exact {
    smul_F g v hvAux := by rw [← d.zModEq, X.smul_F g v hvAux]
    smul_H g φ hφ := by rw [← d.zModEq, X.smul_H g φ hφ]
    F_smul c v hc := by rw [X.F_smul c v hc]
    H_smul c φ hc := by rw [X.H_smul c φ hc]
    mean := (matAntisymmEq _ _).trans X.mean
    antipodal := h
    pairFF0 := (matE _ _).trans ((mat36 _ h kf).2.1.trans ((matE _ _).trans X.pairFF0))
    conePairing_F_H_eq_zero := (matE _ _).trans ((mat36 _ h hMap).2.1.trans ((matE _ _).trans X.conePairing_F_H_eq_zero))
    conePairing_H_H_eq_zero := (matE _ _).trans ((mat36 _ h hMap).2.2.trans ((matE _ _).trans X.conePairing_H_H_eq_zero))
    box_F_add_self_left := by
      have k:L2F.stepCan (X.F (e p 0+e p 1)) (X.h 0) (X.f 1) :=
        X.topSmul.impTopSmulEq s₀ (by simp) (valNeZero3 1) (.inl (by simp))
      rw [boxMidEqL, ← matConeEq d h s₀ (by simp) k, boxMidEqL, X.box_F_add_self_left, boxMidEqL,
        matConeEq d h s₀ (by simp) kf, boxMidEqL]
    box_H_add_self_left := by
      have k:L2F.stepCan (X.f 0) (X.H (coordFn p 0+coordFn p 1)) (X.h 1) :=
        X.topSmul.impTopLeftNeZeroSmul s₂ (by simp) s₁ (.inl (by simp))
      rw [boxMidEqL, ← matConeEq2 d h s₂ (by simp) k, boxMidEqL, X.box_H_add_self_left, boxMidEqL,
        matConeEq2 d h s₀ (by simp) hMap, boxMidEqL] }
/-- 取值为(smulEqGt d h).toModel -/
def map (X:PHM a) (d:ZCom a b) (h:d.DifferentiableIcc X):PHM b := (smulEqGt d h).toModel
/-- 推出i.valPolyLe.DifferentiableIcc X -/
theorem top37 (i:ZApp a b) (X:PHM a):i.valPolyLe.DifferentiableIcc X := (cone5 _ _).2 X.antipodal
/-- 用映射定义topNull -/
def topNull (X:PHM a) (i:ZApp a b):PHM b := X.map i.valPolyLe (top37 i X)
/-- 按定义，把F化为i.lmIff -/
@[simp] theorem nullEq3 (X:PHM a) (i:ZApp a b) (v):(X.topNull i).F v = i.lmIff (X.F v) := rfl
/-- 按定义，把H化为i.lmIff -/
@[simp] theorem nullEq2 (X:PHM a) (i:ZApp a b) (φ):(X.topNull i).H φ = i.lmIff (X.H φ) := rfl
/-- 按定义得d.NullH X (X.map d h) -/
theorem null6 (d:ZCom a b) (h:d.DifferentiableIcc X):d.NullH X (X.map d h) := ⟨rfl, rfl⟩
/-- 构造i.valPolyLe.NullH所需见证 -/
theorem null7 (i:ZApp a b) (X:PHM a):i.valPolyLe.NullH X (X.topNull i) := ⟨rfl, rfl⟩
/-- 把topNull化为数乘 -/
theorem evalBdEq2 (i:ZApp a b) (t:ℝ≥0) (X:PHM a):(t • X).topNull i = t • X.topNull i :=
  xEqY53 (fun _ => cone2 i.hom (i.logAbs Unit) t _) fun _ => cone2 i.hom (i.logAbs Unit) t _
/-- 将X.evalE3.topNull化为evalE3 -/
theorem evalId18 (i:ZApp a b) (X:PHM a):X.evalE3.topNull (i.rkBd (rankLeMinpoly p)) = (X.topNull i).evalE3 :=
  xEqY53 (fun _ => rfl) fun φ => by
    classical
    exact (apply_ite i.lmIff (NZFS p φ) _ _).trans (if_congr Iff.rfl rfl (coneEqZero i.hom (i.logAbs Unit)))
/-- 推出(t•X).evalE3=t•X.evalE3 -/
theorem evalE6 (t:ℝ≥0) (X:PHM a):(t • X).evalE3 = t • X.evalE3 :=
  xEqY53 (fun _ => rfl) fun φ => by
    classical
    exact ((apply_ite (t • · : M.F → M.F) (NZFS p φ) _ _).trans (if_congr Iff.rfl rfl (RMA.valEqZero10 t))).symm
/-- 推出(t•X).rkBd ι=t•X.rkBd ι -/
theorem rkBd4 (t:ℝ≥0) (X:PHM a) (ι):(t • X).rkBd ι = t • X.rkBd ι := rfl
/-- 推出Compatible (s•X) (t•Y) -/
theorem Compatible.smul (h:Compatible X Y) (s t:ℝ≥0):Compatible (s • X) (t • Y) :=
  have k: ∀ {z}, Y.IsBalancedAt 0 z → (t • Y).IsBalancedAt 0 (s • z) := fun hz => Y.antipodal.smulStepH (Y.antipodal.smulStep hz s) t
  ⟨k h.1, k h.2.1, k h.2.2.1, k h.2.2.2⟩
/-- 推出Eqv Z (X.box Y h.1) -/
private theorem IsBoxSum.comapMap2 (h:IsBoxSum X Y Z):Eqv Z (X.box Y h.1) := h.2
/-- 把Z.f i化为APF.RMA.box -/
private theorem IsBoxSum.evFinGt (h:IsBoxSum X Y Z) (i):Z.f i = (APF.RMA.box (X.f i) (Y.f i)) := h.comapMap2.F (valNeZero3 i)
/-- 把Z.h i化为APF.RMA.box -/
private theorem IsBoxSum.boxTheoreEq (h:IsBoxSum X Y Z) (i):Z.h i = (APF.RMA.box (X.h i) (Y.h i)) := h.comapMap2.H (evMono i)
/-- 构造Y.f所需见证 -/
private theorem IsBoxSum.boxEq (h:IsBoxSum X Y Z) (i):Y.f i = (APF.RMA.box (Z.f i) (X.h i)) ∧ Y.h i = (APF.RMA.box (Z.h i) (X.f i)) := by
  rw [h.evFinGt, h.boxTheoreEq, boxMidEqL (X.f i), boxMidEqL (X.h i), (eqNeElim X i).xId4 (eqNeElim2 h.1.symm i i),
    (eqNeElim X i).symm.xId4 (eqNeElim3 h.1.symm i i).symm]
  exact ⟨rfl, rfl⟩
/-- 改写得Compatible Z W -/
theorem IsBoxSum.topBoxH {W} (h:IsBoxSum X Y Z) (hX:Compatible X W) (hY:Compatible Y W):Compatible Z W := by
  rw [Compatible, h.evFinGt, h.boxTheoreEq, h.evFinGt, h.boxTheoreEq]
  exact ⟨W.antipodal.stepA hX.1 hY.1, W.antipodal.stepA hX.2.1 hY.2.1, W.antipodal.stepA hX.2.2.1 hY.2.2.1,
    W.antipodal.stepA hX.2.2.2 hY.2.2.2⟩
/-- 改写得Compatible Y W -/
theorem IsBoxSum.topBox2 {W} (h:IsBoxSum X Y Z) (hX:Compatible X W) (hZImpl:Compatible Z W):Compatible Y W := by
  rw [Compatible, (h.boxEq 0).1, (h.boxEq 0).2, (h.boxEq 1).1, (h.boxEq 1).2]
  exact ⟨W.antipodal.stepA hZImpl.1 hX.2.1, W.antipodal.stepA hZImpl.2.1 hX.1, W.antipodal.stepA hZImpl.2.2.1 hX.2.2.2,
    W.antipodal.stepA hZImpl.2.2.2 hX.2.2.1⟩
/-- 模型公理中有IsBoxSum Y X Z -/
theorem IsBoxSum.symm (h:IsBoxSum X Y Z):IsBoxSum Y X Z :=
  ⟨h.1.symm, h.2.1.trans (boxMidEqL _ _), h.2.2.trans (boxMidEqL _ _)⟩
/-- 把Z.F d化为APF.RMA.box -/
theorem IsBoxSum.F (h:IsBoxSum X Y Z) {d} (hd:d ≠ 0):Z.F d = (APF.RMA.box (X.F d) (Y.F d)) := h.comapMap2.F hd
/-- 把Z.H φ化为APF.RMA.box -/
theorem IsBoxSum.H (h:IsBoxSum X Y Z) {φ} (hφ:NZFS p φ):Z.H φ = (APF.RMA.box (X.H φ) (Y.H φ)) := h.comapMap2.H hφ
/-- 把Z.ptFil s化为APF.RMA.box -/
theorem IsBoxSum.setoidA (h:IsBoxSum X Y Z) (s):Z.ptFil s = (APF.RMA.box (X.ptFil s) (Y.ptFil s)) := by
  rw [PHM.ptFil, h.F (valNeZero5 s), h.H (linZeroApply s),
    inrOneSmulEq3 h.1 (valNeZero5 s) (linZeroApply s) (iffTop.2 rfl), boxE]
  rfl
/-- 将pairing化为和 -/
theorem IsBoxSum.tendstoGtTop4 {W} (h:IsBoxSum X Y Z) (hX:Compatible X W) (hY:Compatible Y W) :
    pairing Z W = pairing X W+pairing Y W := by
  rw [PHM.pairing, h.2.1, matE, W.antipodal.matE15 hX.1 hY.1, matE (W.f 0), matE (W.f 0)]
/-- 验证模型公理的Y.f -/
theorem IsBoxSum.differentiableGtEval (h:IsBoxSum X Y Z):Y.f 0 = (APF.RMA.box (Z.f 0) (X.h 0)) ∧ Y.h 0 = (APF.RMA.box (Z.h 0) (X.f 0)) := h.boxEq 0
/-- 由同余性传递IsBoxSum条件 -/
theorem IsBoxSum.smul (h:IsBoxSum X Y Z) (t:ℝ≥0):IsBoxSum (t • X) (t • Y) (t • Z) :=
  ⟨h.1.smul t t, (congrArg (t • ·) h.2.1).trans (boxE _ _ _), (congrArg (t • ·) h.2.2).trans (boxE _ _ _)⟩
/-- 构造IsBoxSum所需见证 -/
theorem box3 (X:PHM a) (s t:ℝ≥0):IsBoxSum (s • X) (t • X) ((s+t) • X) :=
  ⟨X.topSmul.smul s t, (add5 _ _ _).symm, (add5 _ _ _).symm⟩
/-- 推出(t•X).ptFil s=t•X.ptFil s -/
theorem smulEqSetoid (t:ℝ≥0) (X:PHM a) (s):(t • X).ptFil s = t • X.ptFil s := by
  rw [ptFil, ptFil, nullEq, smulEqEq, ← boxE, ← mul_smul, ← mul_smul, mul_comm]
/-- 推出s•t•X=(s*t)•X -/
theorem mul29 (s t:ℝ≥0) (X:PHM a):s • t • X = (s*t) • X :=
  xEqY53 (fun _ => (mul_smul s t _).symm) fun _ => (mul_smul s t _).symm
/-- 将数乘写作X值 -/
theorem xId5 (X:PHM a):(1:ℝ≥0) • X = X :=
  xEqY53 (fun _ => one_smul ℝ≥0 _) fun _ => one_smul ℝ≥0 _
/-- 模型公理中有Compatible X Y -/
theorem Le.topBoxH (h:Le X Y):Compatible X Y :=
  have ⟨_, hs⟩ := h
  (hs.topBoxH X.topSmul hs.1.symm).symm
/-- 化简得Le X X -/
theorem Le.reflA (X:PHM a):Le X X :=
  ⟨(0:ℝ≥0) • X, by simpa only [add_zero, xId5] using box3 X 1 0⟩
/-- 改写得Le X Z -/
theorem Le.trans (h:Le X Y) (h':Le Y Z) (hc:Compatible X Z):Le X Z := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨E, hE⟩ := h'
  have hXE:Compatible X E := (hE.topBox2 (Le.topBoxH ⟨D, hD⟩).symm hc.symm).symm
  have hDE:Compatible D E := hD.topBox2 hXE hE.1
  refine ⟨D.box E hDE, ((boxCondBox hDE).topBoxH hD.1.symm hXE.symm).symm, ?_, ?_⟩
  · rw [hE.2.1, hD.2.1, E.antipodal.elimShiftEq hXE.1 hDE.1]
    rfl
  · rw [hE.2.2, hD.2.2, E.antipodal.symm.elimShiftEq hXE.2.1.symm hDE.2.1.symm]
    rfl
/-- 推出Le (t•X) (t•Y) -/
theorem Le.smul (h:Le X Y) (t:ℝ≥0):Le (t • X) (t • Y) := h.elim fun D hD => ⟨t • D, hD.smul t⟩
/-- 由同余性得Le X' Y' -/
theorem Le.congr {X' Y'} (h:Le X Y) (hX:Eqv X X') (hY:Eqv Y Y'):Le X' Y' :=
  h.imp fun _ hD => ⟨hD.1.congr hX ⟨rfl, rfl⟩, by rw [← hY.1, ← hX.1, hD.2.1], by rw [← hY.2, ← hX.2, hD.2.2]⟩
/-- 化简得Le (s•X) (t•X) -/
theorem actSmul (X:PHM a) {s t:ℝ≥0} (h:s ≤ t):Le (s • X) (t • X) :=
  ⟨(t-s) • X, by simpa only [add_tsub_cancel_of_le h] using box3 X s (t-s)⟩
/-- 化简得Compatible X.evalE3 Y.evalE3 -/
theorem Compatible.evalE3 (h:Compatible X Y):Compatible X.evalE3 Y.evalE3 := by
  simp only [Compatible, IsBalancedAt, evalId, evalId3L]
  exact ⟨h.2.1.symm, h.1.symm, h.2.2.2.symm, h.2.2.1.symm⟩
/-- 化简传递Compatible条件 -/
theorem Compatible.rkBd (h:Compatible X Y) (ι):Compatible (X.rkBd ι) (Y.rkBd ι) := by
  simp only [Compatible, IsBalancedAt, coeff10, rkBd2]
  exact ⟨eqNeElim2 h _ _, eqNeElim3 h _ _, eqNeElim2 h _ _, eqNeElim3 h _ _⟩
/-- 化简得Le X.evalE3 Y.evalE3 -/
theorem Le.evalE3 (h:Le X Y):Le X.evalE3 Y.evalE3 :=
  h.elim fun D hD => ⟨D.evalE3, hD.1.evalE3, by simpa only [evalId] using hD.2.2, by simpa only [evalId3L] using hD.2.1⟩
/-- 用Compatible X Y刻画Compatible -/
private theorem iffCongrElim (i:ZApp a b):Compatible (X.topNull i) (Y.topNull i) ↔ Compatible X Y :=
  have k: ∀ {z}, (Y.topNull i).IsBalancedAt 0 (i.lmIff z) ↔ Y.IsBalancedAt 0 z := cone4 i.hom (i.logAbs Unit)
  and_congr k (and_congr k (and_congr k k))
/-- 推出Le (X.topNull i) (Y.topNull i) -/
theorem Le.topNull (h:Le X Y) (i:ZApp a b):Le (X.topNull i) (Y.topNull i) :=
  h.elim fun D hD => ⟨D.topNull i, (iffCongrElim i).2 hD.1,
    (congrArg i.lmIff hD.2.1).trans (coneE i.hom (i.logAbs Unit) _ _),
    (congrArg i.lmIff hD.2.2).trans (coneE i.hom (i.logAbs Unit) _ _)⟩
/-- 用Compatible X Y刻画Compatible -/
theorem iffMat (i:ZApp a b):Compatible (X.topNull i) (Y.topNull i) ↔ Compatible X Y := iffCongrElim i
/-- 把ptFil化为i.lmIff -/
theorem setoidE5 (i:ZApp a b) (X:PHM a) (s):(X.topNull i).ptFil s = i.lmIff (X.ptFil s) :=
  ((cone2 i.hom (i.logAbs Unit) _ _).trans (congrArg _ (coneE i.hom (i.logAbs Unit) _ _))).symm
/-- 选取γ实现X.evalE3.ptFil等式 -/
theorem evalEqSetoid: ∃ (γ:Matrix.GeneralLinearGroup (Fin 2) (ZMod p)),
    ∀ {M:FMS.{0} K} {a:Action (evGL p) M} (X:PHM a) s, X.evalE3.ptFil s = X.ptFil (γ • s) := by
  refine ⟨ContTwo.matGroup p, fun X s => ?_⟩
  obtain ⟨⟨c, hc, polynomialEqMvPolynomial⟩, c', hc', ec'⟩ := zModNe2 s
  rw [ptFil, ptFil, evalId12L, evalE20 X (linZeroApply s), polynomialEqMvPolynomial, ec', injEqU (smul_ne_zero hc' (valNeZero5 _)),
    X.F_smul c' _ hc', X.H_smul c _ hc, boxMidEqL]
/-- 由同余性验证IsPtModel -/
private theorem limUnderGt (X:ℕ → PHM a) {x x':M.F} (hx:Tendsto (fun n => (X n).f 0) atTop (𝓝 x))
    (hx':Tendsto (fun n => (X n).h 0) atTop (𝓝 x')) :
    IsPtModel a (fun v => limUnder atTop fun n => (X n).F v) fun φ => limUnder atTop fun n => (X n).H φ := by
  have tFA: ∀ {v}, v ≠ 0 → Tendsto (fun n => (X n).F v) atTop (𝓝 (limUnder atTop fun n => (X n).F v)) :=
    fun hvAux => tendsto_nhds_limUnder ((yE21 hx hvAux).imp fun _ h => h.1)
  have log18: ∀ {φ}, NZFS p φ → Tendsto (fun n => (X n).H φ) atTop (𝓝 (limUnder atTop fun n => (X n).H φ)) :=
    fun hφ => tendsto_nhds_limUnder ((yE22 hx' hφ).imp fun _ h => h.1)
  have f₀ := tFA (valNeZero3 0)
  have f₁ := tFA (valNeZero3 1)
  have h₀ := log18 (evMono 0)
  have h₁ := log18 (evMono 1)
  exact {
    smul_F g v hvAux := by
      have := ((cont19 a g).tendsto _).comp (tFA hvAux)
      simp only [Function.comp_def, PHM.smul_F _ g v hvAux] at this
      exact this.limUnder_eq.symm
    smul_H g φ hφ := by
      have := ((cont19 a g).tendsto _).comp (log18 hφ)
      simp only [Function.comp_def, PHM.smul_H _ g φ hφ] at this
      exact this.limUnder_eq.symm
    F_smul c v hc := by simp only [PHM.F_smul _ c v hc]
    H_smul c φ hc := by simp only [PHM.H_smul _ c φ hc]
    mean := by
      rw [← L2F.top3]
      exact valEqZero286 tendsto_const_nhds f₀ fun n => (L2F.top3 _).trans (X n).mean
    antipodal := tendsto_nhds_unique (tendstoGeDist f₀ h₀) (tendsto_const_nhds.congr fun n => Eq.symm (X n).antipodal)
    pairFF0 := valEqZero286 f₀ f₁ fun n => (X n).pairFF0
    conePairing_F_H_eq_zero := valEqZero286 f₀ h₁ fun n => (X n).conePairing_F_H_eq_zero
    conePairing_H_H_eq_zero := valEqZero286 h₀ h₁ fun n => (X n).conePairing_H_H_eq_zero
    box_F_add_self_left := tendsto_nhds_unique (tendstoGeDist (tFA addNeZero3) f₁)
      ((tendstoGeDist f₀ f₁).congr fun n => (X n).box_F_add_self_left.symm)
    box_H_add_self_left := tendsto_nhds_unique (tendstoGeDist (log18 addZMod) h₁)
      ((tendstoGeDist h₀ h₁).congr fun n => (X n).box_H_add_self_left.symm) }
/-- 选取Y满足Compatible -/
theorem exLimSig (X:ℕ → PHM a) (hc: ∀ m n, Compatible (X m) (X n)) (h:CauchySeq fun n => (X n).f 0) :
    ∃ Y:PHM a, Tendsto (fun n => (X n).f 0) atTop (𝓝 (Y.f 0)) ∧ Tendsto (fun n => (X n).h 0) atTop (𝓝 (Y.h 0)) ∧
      ∀ W, (∀ n, Compatible (X n) W) → Compatible Y W := by
  have h':CauchySeq fun n => (X n).h 0 := by
    simpa only [Metric.cauchySeq_iff, dist48 (hc _ _)] using h
  have hf := h.tendsto_limUnder
  have hh := h'.tendsto_limUnder
  exact ⟨(limUnderGt X hf hh).toModel, hf, hh, fun W hW => yTop hf hh hW⟩
/-- 由同余性得Le X' Y' -/
theorem Le.ecA {X Y:ℕ → PHM a} {X' Y':PHM a} (h: ∀ n, Le (X n) (Y n))
    (ec2: ∀ m n, Compatible (X m) (X n)) (hXY: ∀ m n, Compatible (X m) (Y n)) (ec3: ∀ m n, Compatible (Y m) (Y n))
    (hX:Tendsto (fun n => (X n).f 0) atTop (𝓝 (X'.f 0)) ∧ Tendsto (fun n => (X n).h 0) atTop (𝓝 (X'.h 0)))
    (hY:Tendsto (fun n => (Y n).f 0) atTop (𝓝 (Y'.f 0)) ∧ Tendsto (fun n => (Y n).h 0) atTop (𝓝 (Y'.h 0))) :
    Le X' Y' := by
  choose D hD using h
  have hDX: ∀ m n, Compatible (D m) (X n) := fun m n => (hD m).topBox2 (ec2 m n) (hXY n m).symm
  have hPowEqLtTwoPowSelf_2: ∀ m n, Compatible (D m) (Y n) := fun m n => (hD m).topBox2 (hXY m n) (ec3 m n)
  have hDD: ∀ m n, Compatible (D m) (D n) := fun m n => (hD m).topBox2 (hDX n m).symm (hPowEqLtTwoPowSelf_2 n m).symm
  have conv:Tendsto (fun n => (D n).f 0) atTop (𝓝 (APF.RMA.box (Y'.f 0) (X'.h 0))) :=
    (tendstoGeDist hY.1 hX.2).congr fun n => (hD n).differentiableGtEval.1.symm
  obtain ⟨D', hf, hh, hW⟩ := exLimSig D hDD conv.cauchySeq
  exact ⟨D', (hW X' fun n => (yTop hX.1 hX.2 fun m => (hDX n m).symm).symm).symm,
    tendsto_nhds_unique hY.1 ((tendstoGeDist hX.1 hf).congr fun n => (hD n).2.1.symm),
    tendsto_nhds_unique hY.2 ((tendstoGeDist hX.2 hh).congr fun n => (hD n).2.2.symm)⟩
/-- 分类证使X.F v与Q.F v相等 -/
theorem exIteEqLeft (Q:SubFlag a) (Q':SubFlag (a.comp (rankLeMinpoly p))) (h:L2F.IsOpp (Q.F (e p 0)) (Q'.F (e p 0)))
    (h':cPair (Q.F (e p 0)) (Q'.F (e p 1)) = 0) :
    ∃ X:PHM a, (∀ v, X.F v = Q.F v) ∧ ∀ φ, NZFS p φ → X.H φ = Q'.F (injMono2 φ) := by
  classical
  have hm:IsPtModel a Q.F fun φ => if NZFS p φ then Q'.F (injMono2 φ) else 0 := {
    smul_F := Q.subgroupZMod_4
    smul_H g φ hφ := by
      rw [ite_eq_left hφ, ite_eq_left (hφ.toLinOnePt g), ← injMonoId2 g hφ, ← Q'.subgroupZMod_4 _ _ (injNeZero hφ),
        Action.subAppEq, starEqV]
    F_smul := Q.smulEq
    H_smul c φ hc := by
      by_cases hφ:NZFS p φ
      · rw [ite_eq_left hφ, ite_eq_left (hφ.smul hc), convNeZeroEq hc hφ, Q'.smulEq c _ hc]
      · rw [ite_eq_right hφ, ite_eq_right (mt (iffSmulInvCancel hc).1 hφ)]
    mean := Q.mean
    antipodal := by simpa only [ite_eq_left (evMono _), injMono] using h
    pairFF0 := Q.hMatEqZero
    conePairing_F_H_eq_zero := by simpa only [ite_eq_left (evMono _), injMono] using h'
    conePairing_H_H_eq_zero := by simpa only [ite_eq_left (evMono _), injMono] using Q'.hMatEqZero
    box_F_add_self_left := Q.add9
    box_H_add_self_left := by
      simpa only [ite_eq_left (evMono _), ite_eq_left addZMod, injMono, add188]
        using Q'.add9 }
  exact ⟨hm.toModel, fun _ => rfl, fun φ hφ => ite_eq_left hφ⟩
end PHM
namespace ZCom.NullH
open PHM
variable {d:ZCom a b} {X Y Z:PHM a} {X' Y' Z':PHM b}
/-- 改写得d.DifferentiableIcc X -/
theorem comapBdL (h:d.NullH X X'):d.DifferentiableIcc X := by rw [ZCom.DifferentiableIcc, ← h.1, ← h.2]; exact X'.antipodal
/-- 推出X'.F v=d.lmIff (X.F v) -/
theorem F (h:d.NullH X X') {v} (hvAux:v ≠ 0):X'.F v = d.lmIff (X.F v) :=
  Eqv.F (Y := X.map d h.comapBdL) h hvAux
/-- 推出X'.H φ=d.lmIff (X.H φ) -/
theorem H (h:d.NullH X X') {φ} (hφ:NZFS p φ):X'.H φ = d.lmIff (X.H φ) :=
  Eqv.H (Y := X.map d h.comapBdL) h hφ
/-- 推出X'.ptFil s=d.lmIff (X.ptFil s) -/
theorem setoidA (h:d.NullH X X') (s):X'.ptFil s = d.lmIff (X.ptFil s) := by
  obtain ⟨i, hi⟩ := valNeZero90 (valNeZero5 s)
  have k := X.topSmul.impTopLeftNeZeroSmul (evMono i) hi (linZeroApply s) (.inl (iffTop.2 rfl))
  rw [PHM.ptFil, h.F (valNeZero5 s), h.H (linZeroApply s), boxMidEqL,
    ← matConeEq d h.comapBdL (evMono i) hi k, boxMidEqL]
  exact (matEq d.toLaxHom _ _).symm
/-- 改写得(d.trans d').NullH X X'' -/
theorem trans {d':ZCom b c} {X'':PHM c} (h:d.NullH X X') (h':d'.NullH X' X'') :
    (d.trans d').NullH X X'' := ⟨by rw [h'.1, h.1]; rfl, by rw [h'.2, h.2]; rfl⟩
/-- 改写得d.NullH Y Y' -/
theorem congr (h:d.NullH X X') (hX:Eqv X Y) (hY:Eqv X' Y'):d.NullH Y Y' :=
  ⟨by rw [← hX.1, ← hY.1, h.1], by rw [← hX.2, ← hY.2, h.2]⟩
/-- 改写传递Compatible条件 -/
theorem topBoxH (h:d.NullH X X') (h':d.NullH Y Y') (hc:Compatible X Y) :
    Compatible X' Y' ∧ pairing X' Y' = pairing X Y := by
  have k: ∀ {z}, Y.IsBalancedAt 0 z → _ := fun hz => mat36 d.toLaxHom h'.comapBdL hz
  have f₁:X'.f 1 = d.lmIff (X.f 1) := h.F (valNeZero3 1)
  have h₁:X'.h 1 = d.lmIff (X.h 1) := h.H (evMono 1)
  rw [Compatible, IsBalancedAt, IsBalancedAt, IsBalancedAt, IsBalancedAt, pairing, h.1, h.2, h'.1, h'.2, f₁, h₁]
  exact ⟨⟨(k hc.1).1, (k hc.2.1).1, (k hc.2.2.1).1, (k hc.2.2.2).1⟩, (k hc.1).2.1⟩
/-- 推出d.NullH (t•X) (t•X') -/
theorem smul (h:d.NullH X X') (t:ℝ≥0):d.NullH (t • X) (t • X') :=
  ⟨(congrArg (t • ·) h.1).trans (matEq d.toLaxHom t _).symm,
    (congrArg (t • ·) h.2).trans (matEq d.toLaxHom t _).symm⟩
/-- 改写得d.NullH Z Z' -/
theorem mprA (h:d.NullH X X') (h':d.NullH Y Y') (hs:IsBoxSum X Y Z) (hs':IsBoxSum X' Y' Z') :
    d.NullH Z Z' :=
  ⟨by rw [hs'.2.1, hs.2.1, h.1, h'.1, matConeEq d h'.comapBdL (evMono 0) (valNeZero137 0) hs.1.1],
    by rw [hs'.2.2, hs.2.2, h.2, h'.2, matConeEq2 d h'.comapBdL (evMono 0) (valNeZero137 0) hs.1.2.1]⟩
/-- 改写得d.NullH Y Y' -/
theorem differentiableGtEval (h:d.NullH X X') (h':d.NullH Z Z') (hs:IsBoxSum X Y Z) (hs':IsBoxSum X' Y' Z') :
    d.NullH Y Y' :=
  have hc:Compatible Z X := (Le.topBoxH ⟨Y, hs⟩).symm
  ⟨by rw [hs'.differentiableGtEval.1, hs.differentiableGtEval.1, h.2, h'.1, matConeEq2 d h.comapBdL (evMono 0) (valNeZero137 0) hc.1],
    by rw [hs'.differentiableGtEval.2, hs.differentiableGtEval.2, h.1, h'.2, matConeEq d h.comapBdL (evMono 0) (valNeZero137 0) hc.2.1]⟩
/-- 化简证明evalE3 -/
theorem evalE3 (h:d.NullH X X'):(d.rkBd (rankLeMinpoly p)).NullH X.evalE3 X'.evalE3 :=
  ⟨by simpa using h.2, by simpa using h.1⟩
/-- 化简证明rkBd -/
theorem rkBd (h:d.NullH X X') (ι):(d.rkBd (valEqOne7 p ι)).NullH (X.rkBd ι) (X'.rkBd ι) :=
  ⟨by simpa using h.F (valNeZero3 _), by simpa using h.H (evMono _)⟩
end ZCom.NullH
/-- 验证模型公理的G.IsBalancedAt -/
def SubFlag.AtTopH3 (Q:SubFlag a) (G:PHM a):Prop := G.IsBalancedAt 0 (Q.F (e p 0)) ∧ G.IsBalancedAt 0 (Q.F (e p 1))
/-- 要求cPair (Q.F (e p 0)) ξ≤0 -/
def SubFlag.AtTopHQ (Q:SubFlag a):Prop :=
  ∀ ξ:M.F, (∀ᶠ n in atTop, a.smul (sgZMod5 p 0 n) ξ = ξ) → cPair (Q.F (e p 0)) ξ ≤ 0
/-- 化简得X.Compatible G -/
theorem PHM.hQA {X G:PHM a} {Q:SubFlag a} {Q':SubFlag (a.comp (rankLeMinpoly p))}
    (h: ∀ i, X.f i = Q.F (e p i)) (h': ∀ i, X.h i = Q'.F (e p i)) (hQ:Q.AtTopH3 G) (hQ':Q'.AtTopH3 G.evalE3) :
    X.Compatible G := by
  simp only [SubFlag.AtTopH3, PHM.IsBalancedAt, PHM.evalId, PHM.evalId3L] at hQ'
  rw [PHM.Compatible, h, h, h', h']
  exact ⟨hQ.1, hQ'.1.symm, hQ.2, hQ'.2.symm⟩
end APF.ResGeo
end
end

/- P.M04517 -/
section
open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace APF.ResGeo.Top
open RMA
section Cone
variable {X:Type*} [MetricSpace X] [RMA X]
/-- 线性组合证双向比较得x=y -/
theorem xEqY35 {x y:X} (hx:radius x^2 ≤ cPair x y) (hy:radius y^2 ≤ cPair x y):x = y := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))
  rw [intIoi]
  linarith
variable [CAT0 X]
/-- 拆配对并提取半径平方 -/
theorem pow79 (x y:X):cPair x (APF.RMA.box x y) = radius x^2+cPair x y := by
  rw [cPair, powEqMat, dist4]; ring
/-- 改写证核对expandEq的box变换 -/
theorem expandEq {x y z:X} (hx:cPair x (APF.RMA.box y z) ≤ cPair x y+cPair x z) (hy:cPair y (APF.RMA.box x z) ≤ cPair y x+cPair y z) :
    (APF.RMA.box x (APF.RMA.box y z)) = (APF.RMA.box y (APF.RMA.box x z)) := by
  have expand: ∀ w, cPair w x+cPair w y+cPair w z ≤ cPair (APF.RMA.box x (APF.RMA.box y z)) w := fun w => by
    linarith [matBd w x (APF.RMA.box y z), matBd w y z, matE w (APF.RMA.box x (APF.RMA.box y z))]
  have h₁ := expand x
  have h₂ := expand y
  have h₃ := expand z
  rw [matEqPow] at h₁ h₂ h₃
  have h₄ := matBd (APF.RMA.box x (APF.RMA.box y z)) y (APF.RMA.box x z)
  have h₅ := matBd (APF.RMA.box x (APF.RMA.box y z)) x z
  refine xEqY35 ?_ ?_ <;> rw [powEqMat, powEqMat] <;> linarith [matE y x, matE z x, matE z y]
end Cone
variable {K:Type} [Field K] {p:ℕ} [Fact p.Prime] {M:FMS.{0} K} {a:Action (evGL p) M} (Q:SubFlag a)
/-- 取值为radius (Q.F (e p 0))^2 -/
def sNeMass:ℝ := radius (Q.F (e p 0))^2
/-- 化简得radius (Q.F d)^2=sNeMass Q -/
theorem pow12 {d:FpSpace p} (hd:d ≠ 0):radius (Q.F d)^2 = sNeMass Q := by
  obtain ⟨g, hg, -⟩ := atTopE (B := ⊥) (d := d) (by simpa using hd)
  rw [← hg, ← Q.subgroupZMod_4 g _ (valNeZero3 0), Action.smul, coneE4, sNeMass]
/-- 分类得0≤cPair (Q.F u) (Q.F v) -/
theorem valNonneg95 {u v:FpSpace p} (hu:u ≠ 0) (hvAux:v ≠ 0):0 ≤ cPair (Q.F u) (Q.F v) := by
  by_cases h:u ∈ evNIdl v
  · obtain ⟨r, rfl⟩ := mem_span_singleton.1 h
    rw [Q.smulEq r v (left_ne_zero_of_smul hu), matEqPow]
    positivity
  · obtain ⟨g, rfl, rfl⟩ := algEqDep hvAux h
    rw [← Q.subgroupZMod_4 g _ (valNeZero3 0), ← Q.subgroupZMod_4 g _ (valNeZero3 1), Action.smul, Action.smul, mat20, Q.hMatEqZero]
/-- 化简证替换box第1项Q.F (u+v) -/
theorem flat {u v:FpSpace p} (hvAux:v ≠ 0) (hu:u ∉ evNIdl v):(APF.RMA.box (Q.F (u+v)) (Q.F v)) = (APF.RMA.box (Q.F u) (Q.F v)) := by
  obtain ⟨g, rfl, rfl⟩ := algEqDep hvAux hu
  have ne:e p 0+e p 1 ≠ 0 := fun h => by simpa using congrArg (coordFn p 0) h
  rw [← map_add, ← Q.subgroupZMod_4 g _ ne, ← Q.subgroupZMod_4 g _ (valNeZero3 0), ← Q.subgroupZMod_4 g _ (valNeZero3 1), Action.smul, Action.smul, Action.smul,
    ← coneE, ← coneE, Q.add9]
/-- 规定BotCases的归纳类型 -/
inductive BotCases:smSMon p → M.F → Prop
  | bot:BotCases ⊥ 0
  | step {B x d}:BotCases B x → d ∉ B → BotCases (evNIdl d ⊔ B) (APF.RMA.box (Q.F d) x)
variable {Q} {B C:smSMon p} {x y ξ:M.F} {d:FpSpace p}
/-- 模型公理中d非零 -/
theorem dNeZero (hd:d ∉ B):d ≠ 0 := fun h => hd (h ▸ B.zero_mem)
/-- 选取x使BotCases Q B x -/
theorem cardNeZero (Q:SubFlag a) (B:smSMon p) [FiniteDimensional (ZMod p) B]: ∃ x, BotCases Q B x :=
  submFgIffFinDim (P := fun B => ∃ x, BotCases Q B x) bot_le ⟨0, .bot⟩ fun _ _ _ _ hd ⟨_, h⟩ => ⟨_, h.step hd⟩
namespace BotCases
/-- 归纳得FiniteDimensional (ZMod p) B -/
theorem fin (h:BotCases Q B x):FiniteDimensional (ZMod p) B := by
  induction h with
  | bot => infer_instance
  | step _ _ ih => infer_instance
/-- 对h归纳证映射保持BotCases -/
theorem map (h:BotCases Q B x) (g:evGL p):BotCases Q (B.map g.1.toLinearMap) (a.smul g x) := by
  induction h with
  | bot => rw [Submodule.map_bot, Action.smul, coneEqZero]; exact .bot
  | step _ hd ih =>
    rw [Submodule.map_sup, map_span, Set.image_singleton, Action.smul, coneE]
    change BotCases Q _ (APF.RMA.box (a.smul g _) (a.smul g _))
    rw [Q.subgroupZMod_4 g _ (dNeZero hd)]
    exact ih.step (by simpa using hd)
/-- 对h归纳得a.smul g x=x -/
theorem isLocRingId (h:BotCases Q B x) {g:evGL p} (hg: ∀ v ∈ B, g.1 v = v):a.smul g x = x := by
  induction h with
  | bot => exact coneEqZero _ _
  | step _ hd ih =>
    rw [Action.smul, coneE]
    change (APF.RMA.box (a.smul g _) (a.smul g _)) = _
    rw [Q.subgroupZMod_4 g _ (dNeZero hd), hg _ (mem_sup_left (mem_span_singleton_self _)),
      ih fun v hvAux => hg v (mem_sup_right hvAux)]
/-- 用cPair ξ x控制乘t的积 -/
theorem rkBd24 (h:BotCases Q B x) {t:ℝ} (ht: ∀ u ∈ B, u ≠ 0 → t ≤ cPair ξ (Q.F u)) :
    t*finrank (ZMod p) B ≤ cPair ξ x := by
  induction h with
  | bot => simp
  | @step _ x d h hd ih =>
    have := h.fin
    rw [rk9 hd]
    linarith [matBd ξ (Q.F d) x, ih fun u hu => ht u (mem_sup_right hu),
      ht _ (mem_sup_left (mem_span_singleton_self _)) (dNeZero hd)]
/-- 化简得0≤cPair (Q.F d) x -/
theorem valNonneg140 (h:BotCases Q B x) (hd:d ≠ 0):0 ≤ cPair (Q.F d) x := by
  simpa using h.rkBd24 fun u _ hu => valNonneg95 Q hd hu
variable (hQ:Q.AtTopHQ)
include hQ
/-- 双向比较得cPair (Q.F d) x=0 -/
theorem suppE (h:BotCases Q B x) (hd:d ∉ B):cPair (Q.F d) x = 0 := by
  have := h.fin
  refine le_antisymm ?_ (h.valNonneg140 (dNeZero hd))
  obtain ⟨g, rfl, signE⟩ := atTopE hd
  have := hQ _ (signE.mono fun n hn => (h.map g⁻¹).isLocRingId hn)
  rwa [← mat20 (a.hom g) (a.rank_hom_app g Unit), ← Action.smul, ← Action.smul, ← Action.mul47, mul_inv_cancel, Action.xId9,
    Q.subgroupZMod_4 g _ (valNeZero3 0)] at this
/-- 用秩计算半径平方 -/
theorem powEqRk (h:BotCases Q B x):radius x^2 = sNeMass Q*finrank (ZMod p) B := by
  induction h with
  | bot => simp
  | step h hd ih =>
    have := h.fin
    rw [powEqMat, rk9 hd, ih, h.suppE hQ hd, pow12 Q (dNeZero hd)]
    ring
/-- 改写证核对swap的box变换 -/
theorem swap {u v:FpSpace p} (h:BotCases Q C x) (hu:u ∉ C) (hvAux:v ∉ evNIdl u ⊔ C) :
    (APF.RMA.box (Q.F v) (APF.RMA.box (Q.F u) x)) = (APF.RMA.box (Q.F u) (APF.RMA.box (Q.F v) x)) := by
  have hv':v ∉ C := fun h => hvAux (mem_sup_right h)
  have u0 := dNeZero hu
  have v0 := dNeZero hvAux
  refine expandEq ?_ ?_
  · rw [(h.step hu).suppE hQ hvAux]
    exact add_nonneg (valNonneg95 Q v0 u0) (h.valNonneg140 v0)
  · rw [(h.step hv').suppE hQ (uNotMem hu hvAux)]
    exact add_nonneg (valNonneg95 Q u0 v0) (h.valNonneg140 u0)
/-- 模型公理中有x=y -/
private theorem xEqY62 (h:BotCases Q B x) (lines: ∀ u ∈ B, u ≠ 0 → sNeMass Q ≤ cPair x (Q.F u)) (h':BotCases Q B y) :
    x = y := xEqY35 (h.powEqRk hQ ▸ h'.rkBd24 lines) (h'.powEqRk hQ ▸ h'.rkBd24 lines)
/-- 归纳得sNeMass Q≤cPair x (Q.F d) -/
theorem rkModMem (h:BotCases Q B x): ∀ d ∈ B, d ≠ 0 → sNeMass Q ≤ cPair x (Q.F d) := by
  induction hn:finrank (ZMod p) B using Nat.strong_induction_on generalizing B x with | _ n ih => ?_
  obtain - | @⟨B, x, v, h, hvAux⟩ := h
  · simp
  have := h.fin
  have dim:finrank (ZMod p) B < n := by exact_mod_cast hn ▸ (rk9 hvAux).symm ▸ lt_add_one _
  have lines := ih _ dim h rfl
  have v0 := dNeZero hvAux
  intro d hd d0
  obtain ⟨_, hw, u, hu, rfl⟩ := mem_sup.1 hd
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hw
  rw [matE]
  obtain rfl | tendstoGtAtTop := eq_or_ne r 0
  · rw [zero_smul, zero_add] at d0 ⊢
    linarith [matBd (Q.F u) (Q.F v) x, valNonneg95 Q d0 v0, lines u hu d0, matE x (Q.F u)]
  obtain rfl | u0 := eq_or_ne u 0
  · rw [add_zero, Q.smulEq r v tendstoGtAtTop, pow79, pow12 Q v0, h.suppE hQ hvAux, add_zero]
  by_cases hB:B ≤ evNIdl u
  · obtain rfl:B = evNIdl u ⊔ ⊥ := by simpa using hB.antisymm ((span_singleton_le_iff_mem _ _).2 hu)
    rw [h.xEqY62 hQ lines (BotCases.bot.step (by simpa using u0)), boxEqTop, ← Q.smulEq r v tendstoGtAtTop,
      ← flat Q u0 (by simpa [smul_mem_iff _ tendstoGtAtTop] using hvAux), pow79, pow12 Q d0]
    exact le_add_of_nonneg_right (valNonneg95 Q d0 u0)
  · obtain ⟨w, hw, hwu⟩ := IsConcreteLE.not_le_iff_exists.1 hB
    obtain ⟨φ, -, valuationSubringAlgebraMap_8, hLamGtEqEqOneIff⟩ := isHomIffCl hwu
    have split := linEqB hw (valuationSubringAlgebraMap_8 ▸ one_ne_zero:φ w ≠ 0)
    obtain ⟨z, hz⟩ := cardNeZero Q (B ⊓ LinearMap.ker φ)
    have hw':w ∉ B ⊓ LinearMap.ker φ := fun h => by simpa [valuationSubringAlgebraMap_8] using h.2
    have hv':v ∉ B ⊓ LinearMap.ker φ := fun h => hvAux h.1
    have dim':finrank (ZMod p) ↥(evNIdl v ⊔ B ⊓ LinearMap.ker φ) < n := by
      have:(finrank (ZMod p) ↥(evNIdl v ⊔ B ⊓ LinearMap.ker φ):ℝ) = finrank (ZMod p) B := by
        rw [rk9 hv', rk14 hw (valuationSubringAlgebraMap_8 ▸ one_ne_zero:φ w ≠ 0)]
      exact (Nat.cast_injective this).trans_lt dim
    have low := ih _ dim' (hz.step hv') rfl _ (add_mem (mem_sup_left (smul_mem _ r (mem_span_singleton_self v)))
      (mem_sup_right ⟨hu, hLamGtEqEqOneIff u (mem_span_singleton_self u)⟩)) d0
    rw [h.xEqY62 hQ lines (split ▸ hz.step hw'), hz.swap hQ hw' (split.symm ▸ hvAux)]
    linarith [matBd (Q.F (r • v+u)) (Q.F w) (APF.RMA.box (Q.F v) z), valNonneg95 Q d0 (dNeZero hw'),
      matE (APF.RMA.box (Q.F v) z) (Q.F (r • v+u))]
/-- 模型公理中有x=y -/
theorem isomorphicA (h:BotCases Q B x) (h':BotCases Q B y):x = y := h.xEqY62 hQ (h.rkModMem hQ) h'
end BotCases
end APF.ResGeo.Top
end
end

/- P.M44720 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0
variable {K:Type} [Field K] {G:Type} [Group G]
/-- 要求存在A控制距离 -/
def valPrimes {I:Type} (𝒰:Ultrafilter I) {N:I → FMS.{0} K} (x: ∀ i, (N i).F):Prop :=
  ∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰:Filter I), dist (x i) ((x i).truncate A) ≤ ε
/-- LieRk含cls及surj -/
structure LieRk {I:Type} (𝒰:Ultrafilter I) (N:I → FMS.{0} K) (Ω:FMS.{0} K) where
  cls: ∀ (ι:Type) [Fintype ι], (∀ i, (N i).Sub ι) → Ω.Sub ι
  surj: ∀ ι [Fintype ι], Function.Surjective (cls ι)
  idealInc2: ∀ ι [Fintype ι] S T, cls ι (fun i => S i ⊓ T i) = cls ι S ⊓ cls ι T
  idealInc: ∀ ι [Fintype ι] S T, cls ι (fun i => S i ⊔ T i) = cls ι S ⊔ cls ι T
  idealInc4: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι K) S, cls κ (fun i => (S i).map t) = (cls ι S).map t
  idealInc6: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι K) S,
    cls ι (fun i => (S i).comap t) = (cls κ S).comap t
  idealIncEqTop: ∀ ι [Fintype ι], cls ι (fun _ => ⊤) = ⊤
  idealInc3: ∀ ι [Fintype ι] S, FMS.rank (cls ι S) = ultralimit 𝒰 fun i => FMS.rank (S i)
  lim:(∀ i, (N i).F) → Ω.F
  stepEqIio: ∀ x, valPrimes 𝒰 x → ∀ t, (lim x).step t = ⨅ s ∈ Set.Iio t, cls Unit fun i => (x i).step s
variable {I:Type} {𝒰:Ultrafilter I} {N N':I → FMS.{0} K} {M Ω Ω':FMS.{0} K}
/-- valPrimes对数乘的封闭性 -/
private theorem valPrimesGt2 {x: ∀ i, (N i).F} (t:ℝ≥0) (hx:valPrimes 𝒰 x):valPrimes 𝒰 fun i => t • x i := by
  obtain rfl | ht := eq_or_ne t 0
  · exact AemeasurableFst.FilterDist.lowLeRfl (.of_forall fun i => by rw [RMA.zero_smul']; exact L2F.antiA)
  · intro ε hε
    have pos:(0:ℝ) < t := by positivity
    obtain ⟨A, hA⟩ := hx (ε/t) (by positivity)
    refine ⟨t*A, hA.mono fun i hi => ?_⟩
    rwa [L2F.mul66 ht, RMA.distE, ← le_div_iff₀' pos]
/-- 选取F实现Sub等式 -/
private theorem appEqRel {ι:Type} [Fintype ι] (s:Set I) (f: ∀ i ∈ s, (N i).Sub ι) :
    ∃ F: ∀ i, (N i).Sub ι, ∀ i (hi:i ∈ s), F i = f i hi := by
  classical exact ⟨fun i => if hi:i ∈ s then f i hi else ⊥, fun i hi => dite_eq_left hi⟩
/-- 选取Ω满足Nonempty -/
theorem exSubGtCls (𝒰:Ultrafilter I) (N:I → FMS.{0} K) (h: ∀ i, (N i).mass = 1) :
    ∃ Ω, Nonempty (LieRk 𝒰 N Ω) := by
  obtain ⟨Ω, ⟨V⟩⟩ := FMS.subGt 𝒰 N 1 fun i => (h i).le
  exact ⟨Ω, ⟨{
    cls _ _ := V.idlInc
    surj _ _ := V.surjComap
    idealInc2 _ _ := V.idealInc2
    idealInc _ _ := V.idealInc
    idealInc4 := V.idealInc4
    idealInc6 := V.idealInc6
    idealIncEqTop _ _ := V.idealIncEqTop
    idealInc3 _ _ := V.idealInc3
    lim := V.mvPIffHyperfilter
    stepEqIio _ hx := (V.sub35 Unit).stepEqIio hx }⟩⟩
namespace LieRk
variable (U:LieRk 𝒰 N Ω) (h: ∀ i, (N i).mass = 1)
/-- 化简证U.cls为底元 -/
theorem clsEqBot (ι:Type) [Fintype ι]:U.cls ι (fun _ => ⊥) = ⊥ :=
  CRL.aEqBot (by simp only [FMS.subCardEq, U.idealInc3, FMS.rank_bot, tendstoGtEqC, le_refl])
/-- 选取φ实现φ.app等式 -/
private theorem appEqCls2: ∃ φ:(SMS.prodSubms fun i => (N i).toSMS).Hom Ω.toSMS,
    ∀ ι [Fintype ι] S, φ.app ι (SMS.prodSubmsSub S) = U.cls ι S := by
  choose π hπ using fun i => SMS.app19 (N := fun i => (N i).toSMS) i
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => U.cls ι fun i => (π i).app ι A, fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩,
    fun t A => ?_, fun t A => ?_⟩, fun ι _ S => congrArg _ (funext fun i => hπ i ι S)⟩
  · exact (congrArg _ (funext fun i => (π i).appE3 A B)).trans (U.idealInc ι _ _)
  · exact (congrArg _ (funext fun i => (π i).appE A B)).trans (U.idealInc2 ι _ _)
  · exact (congrArg _ (funext fun i => (π i).appEqTop)).trans (U.idealIncEqTop ι)
  · exact (congrArg _ (funext fun i => (π i).appEqBot)).trans (U.clsEqBot ι)
  · exact (congrArg _ (funext fun i => (π i).app_map t A)).trans (U.idealInc4 t _)
  · exact (congrArg _ (funext fun i => (π i).app_comap t A)).trans (U.idealInc6 t _)
include h in
/-- 使V.idlInc S与U.cls ι S相等 -/
theorem lim8: ∃ V:FMS.UFProd 𝒰 N Ω, (∀ ι [Fintype ι] S, V.idlInc S = U.cls ι S) ∧
    ∀ x, valPrimes 𝒰 x → V.mvPIffHyperfilter x = U.lim x := by
  obtain ⟨φ, hφ⟩ := U.appEqCls2
  let V:FMS.UFProd 𝒰 N Ω :=
    { hom := φ
      surj ι _ A := let ⟨S, hS⟩ := U.surj ι A; ⟨SMS.prodSubmsSub S, (hφ ι S).trans hS⟩
      hSubGt ι _ S A hA := by
        rw [show A = SMS.prodSubmsSub S from SMS.Sub.ext fun x => (hA x).trans SMS.iffInf2.symm, hφ, U.idealInc3]
      bdd := ⟨1, .of_forall fun i => (h i).le⟩ }
  refine ⟨V, hφ, fun x hx => L2F.ext (funext fun t => ?_)⟩
  rw [U.stepEqIio x hx, (V.sub35 Unit).stepEqIio hx]
  exact biInf_congr fun s _ => hφ Unit _
include U h
/-- 由同余性得Ω.mass=1 -/
theorem eNNRealLeMetric:Ω.mass = 1 := by
  obtain ⟨V, -⟩ := U.lim8 h
  exact tendsto_nhds_unique V.tendstoGtLam4 (tendsto_const_nhds.congr fun i => (h i).symm)
/-- 由lim推得tendstoGtLim -/
theorem tendstoGtLim {x y} (hx:valPrimes 𝒰 x) (hy:valPrimes 𝒰 y) :
    Tendsto (fun i => cPair (x i) (y i)) 𝒰 (𝓝 (cPair (U.lim x) (U.lim y))) := by
  obtain ⟨V, -, lim⟩ := U.lim8 h
  rw [← lim x hx, ← lim y hy]
  exact (V.sub35 Unit).tendstoGtLim hx hy
/-- 由lim推得tendstoGtDist -/
theorem tendstoGtDist {x y} (hx:valPrimes 𝒰 x) (hy:valPrimes 𝒰 y) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist (U.lim x) (U.lim y))) := by
  obtain ⟨V, -, lim⟩ := U.lim8 h
  rw [← lim x hx, ← lim y hy]
  exact (V.sub35 Unit).tendstoGtDist hx hy
/-- 由lim推得tendstoGtLim2 -/
theorem tendstoGtLim2 {x} (hx:valPrimes 𝒰 x):Tendsto (fun i => (x i).mom1) 𝒰 (𝓝 (U.lim x).mom1) := by
  obtain ⟨V, -, lim⟩ := U.lim8 h
  rw [← lim x hx]
  exact (V.sub35 Unit).tendstoGtLim2 hx
/-- 改写证lim与box换序 -/
theorem limE {x y} (hx:valPrimes 𝒰 x) (hy:valPrimes 𝒰 y):U.lim (fun i => (APF.RMA.box (x i) (y i))) = (APF.RMA.box (U.lim x) (U.lim y)) := by
  obtain ⟨V, -, lim⟩ := U.lim8 h
  obtain ⟨valuationPrimesMulVecLin, e⟩ := (V.sub35 Unit).limE hx hy
  rwa [← lim x hx, ← lim y hy, ← lim _ valuationPrimesMulVecLin]
/-- 证明lim与数乘相容 -/
theorem limE2 (t:ℝ≥0) {x} (hx:valPrimes 𝒰 x):U.lim (fun i => t • x i) = t • U.lim x := by
  obtain ⟨V, -, lim⟩ := U.lim8 h
  obtain ⟨valuationPrimesMulVecLin, e⟩ := (V.sub35 Unit).limE2 hx (tendsto_const_nhds (x := t))
  rwa [← lim x hx, ← lim _ valuationPrimesMulVecLin]
/-- 把U.lim化为truncate -/
theorem lim7 (A:ℝ≥0) {x} (hx:valPrimes 𝒰 x):U.lim (fun i => (x i).truncate A) = (U.lim x).truncate A := by
  obtain ⟨V, -, lim⟩ := U.lim8 h
  rw [← lim x hx, ← lim _ (AemeasurableFst.FilterDist.lowLeRfl (.of_forall fun i => L2F.lowEqLeft (x i) A))]
  exact (V.sub35 Unit).lim7 hx A
/-- 对n归纳传递valPrimes条件 -/
private theorem valEqLim4 {x:ℕ → ∀ i, (N i).F} (hx: ∀ n, valPrimes 𝒰 (x n)) (n:ℕ) :
    valPrimes 𝒰 (fun i => distUnder (fun k => x k i) n) ∧
      U.lim (fun i => distUnder (fun k => x k i) n) = distUnder (fun k => U.lim (x k)) n := by
  induction n with
  | zero => exact ⟨hx 0, rfl⟩
  | succ n ih =>
    have ht:(1/(n+2):ℝ) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])⟩
    simp only [distUnder, toNNRealId2 _ _ ht]
    refine ⟨AemeasurableFst.FilterDist.box (valPrimesGt2 _ ih.1) (valPrimesGt2 _ (hx _)), ?_⟩
    rw [U.limE h (valPrimesGt2 _ ih.1) (valPrimesGt2 _ (hx _)), U.limE2 h _ ih.1, U.limE2 h _ (hx _), ih.2]
/-- 用le_of_tendsto推出valPrimes -/
theorem valEqLim {x:ℕ → ∀ i, (N i).F} (hx:valPrimes 𝒰 (x 0)) (he: ∀ i, IsoEquiv fun n => x n i)
    (hl: ∀ n i, (x n i).rankMes = (x 0 i).rankMes) (heAux:IsoEquiv fun n => U.lim (x n)) :
    valPrimes 𝒰 (fun i => trdegEqCardinal fun n => x n i) ∧ U.lim (fun i => trdegEqCardinal fun n => x n i) = trdegEqCardinal fun n => U.lim (x n) := by
  have mean := U.valEqLim4 h fun n => L2F.FilterDist.valToNNRealCoe hx (.of_forall (hl n))
  obtain ⟨V, -, -⟩ := U.lim8 h
  obtain ⟨B, hB⟩ := (((V.sub35 Unit).tendstoGtLam hx).pow 2).isBoundedUnder_le
  have hkjA: ∀ n:ℕ, ∀ᶠ i in (𝒰:Filter I),
      dist (distUnder (fun k => x k i) n) (trdegEqCardinal fun k => x k i) ≤ √(B/(n+1)) := fun n => by
    filter_upwards [eventually_map.1 hB] with i hi
    refine Real.le_sqrt_of_sq_le (((he i).distBd148 n).trans ?_)
    gcongr
    linarith [(he i).distEqPow5 0, sq_nonneg (radius (trdegEqCardinal fun k => x k i))]
  have small:Tendsto (fun n:ℕ => √(B/(n+1))) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero, Real.sqrt_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul B).sqrt
  have valuationPrimesMulVecLin:valPrimes 𝒰 fun i => trdegEqCardinal fun n => x n i := L2F.FilterDist.rootFilter fun ε hε => by
    obtain ⟨n, hn⟩ := (small.eventually (eventually_le_nhds hε)).exists
    exact ⟨_, (mean n).1, (hkjA n).mono fun i hi => (dist_comm _ _).trans_le (hi.trans hn)⟩
  refine ⟨valuationPrimesMulVecLin, tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 ?_) heAux.tendstoGtTop5⟩
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) small
  rw [← (mean n).2]
  exact le_of_tendsto (U.tendstoGtDist h (mean n).1 valuationPrimesMulVecLin) (hkjA n)
/-- 化简证使U.cls ι T与app相等 -/
theorem subEqApp (Γ:I → Subgroup G) (hΓ: ∀ g, ∀ᶠ i in (𝒰:Filter I), g ∈ Γ i) (b: ∀ i, Action (Γ i) (N i)) :
    ∃ a:Action G Ω, ∀ g ι [Fintype ι] (S T: ∀ i, (N i).Sub ι),
      (∀ᶠ i in (𝒰:Filter I), ∃ hg:g ∈ Γ i, T i = ((b i).hom ⟨g, hg⟩).app ι (S i)) →
      U.cls ι T = (a.hom g).app ι (U.cls ι S) := by
  classical
  obtain ⟨V, cls, -⟩ := U.lim8 h
  simp only [← cls]
  obtain ⟨B, hB⟩ := V.subEqApp (G := fun i => Γ i) fun i => ⟨(b i).toAction, (b i).rank_hom_app⟩
  have germ: ∀ {σ τ: ∀ i, Γ i}, (∀ᶠ i in (𝒰:Filter I), σ i = τ i) →
      ∀ ι [Fintype ι] S, (B.hom σ).app ι S = (B.hom τ).app ι S := fun e ι _ S => by
    obtain ⟨S, rfl⟩ := V.surjComap S
    rw [hB, hB]
    exact V.clsE (e.mono fun i hi => by rw [hi])
  let π:G → ∀ i, Γ i := fun g i => if hg:g ∈ Γ i then ⟨g, hg⟩ else 1
  have hπ: ∀ g i (hg:g ∈ Γ i), π g i = ⟨g, hg⟩ := fun g i hg => dite_eq_left hg
  refine ⟨⟨⟨fun g => B.hom (π g), fun ι _ S => ?_, fun g g' ι _ S => ?_⟩, fun g => B.logAbs (π g)⟩,
    fun g ι _ S T e => ?_⟩
  · exact (germ (.of_forall fun i => hπ 1 i (one_mem _)) ι S).trans (B.one ι S)
  · refine (germ ?_ ι S).trans (B.mul (π g) (π g') ι S)
    filter_upwards [hΓ g, hΓ g'] with i h₁ h₂
    rw [Pi.mul_apply, hπ g i h₁, hπ g' i h₂, hπ _ i (mul_mem h₁ h₂)]
    rfl
  · refine (V.clsE ?_).trans (hB (π g) ι S).symm
    filter_upwards [e] with i ⟨hg, hi⟩
    rw [hi, hπ g i hg]
/-- 选取D满足valPrimes -/
theorem cls2 (s:Set I) (hs:s ∈ 𝒰) (d: ∀ i ∈ s, FMS.LaxHom M (N i)) :
    ∃ D:FMS.LaxHom M Ω, (∀ ι [Fintype ι] (S:M.Sub ι) (T: ∀ i, (N i).Sub ι),
        (∀ i (hi:i ∈ s), T i = (d i hi).app ι S) → D.app ι S = U.cls ι T) ∧
      ∀ (x:M.F) (y: ∀ i, (N i).F), (∀ i (hi:i ∈ s), y i = (d i hi).mapF x) →
        valPrimes 𝒰 y ∧ D.mapF x = U.lim y := by
  obtain ⟨V, cls, -⟩ := U.lim8 h
  have le: ∀ {ι} [Fintype ι] {S T: ∀ i, (N i).Sub ι}, (∀ i ∈ s, S i ≤ T i) → V.idlInc S ≤ V.idlInc T := fun e =>
    inf_eq_left.1 ((V.idealInc2 _ _).symm.trans (V.clsE (mem_of_superset hs fun i hi => inf_eq_left.2 (e i hi))))
  have eq: ∀ {ι} [Fintype ι] {S T: ∀ i, (N i).Sub ι}, (∀ i ∈ s, S i = T i) → V.idlInc S = V.idlInc T := fun e =>
    V.clsE (mem_of_superset hs e)
  choose F hF using fun ι [Fintype ι] (A:M.Sub ι) => appEqRel s fun i hi => (d i hi).app ι A
  let D:FMS.LaxHom M Ω :=
    { app ι _ := ⟨fun A => V.idlInc (F ι A), fun A B hAB => le fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi]; exact ((d i hi).app ι).mono hAB⟩
      rank_app ι _ A := (V.idealInc3 _).trans ((tendstoGtE (mem_of_superset hs fun i hi => by
        rw [Set.mem_ofPred_eq, hF _ _ i hi, (d i hi).rank_app])).trans (tendstoGtEqC _))
      app_top ι _ := (eq fun i hi => (hF _ _ i hi).trans ((d i hi).app_top ι)).trans V.idealIncEqTop
      map_le t A := (V.idealInc4 t _).ge.trans (le fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi]; exact (d i hi).map_le t A)
      le_comap t B := (le fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi]; exact (d i hi).le_comap t B).trans (V.idealInc6 t _).le
      app_directSum A B := (eq fun i hi => by
        rw [hF _ _ i hi, hF _ _ i hi, hF _ _ i hi, (d i hi).app_directSum]).trans (V.idealInc12 _ _) }
  have grA: ∀ ι [Fintype ι] (S:M.Sub ι) (T: ∀ i, (N i).Sub ι), (∀ i (hi:i ∈ s), T i = (d i hi).app ι S) →
      D.app ι S = U.cls ι T := fun ι _ S T e => (eq fun i hi => (hF _ _ i hi).trans (e i hi).symm).trans (cls ι T)
  refine ⟨D, grA, fun x y e => ?_⟩
  have valuationPrimesMulVecLin:valPrimes 𝒰 y := L2F.FilterDist.boxLim (μ := x.rankMes) (mem_of_superset hs fun i hi => by
    rw [Set.mem_ofPred_eq, e i hi, matAntisymmEq2])
  refine ⟨valuationPrimesMulVecLin, L2F.ext (funext fun t => ?_)⟩
  rw [U.stepEqIio y valuationPrimesMulVecLin, (D.mapF x).left]
  exact biInf_congr fun r _ => grA Unit (x.step r) _ fun i hi => by rw [e i hi]; rfl
/-- 使Φ.app ι S与U.cls ι T相等 -/
theorem toRingEqMap (s:Set I) (hs:s ∈ 𝒰) (φ: ∀ i ∈ s, M.toSMS.Hom (N i).toSMS)
    (hφ: ∀ i hi ι [Fintype ι] (S:M.Sub ι), FMS.rank (M := N i) ((φ i hi).app ι S) = FMS.rank S) :
    ∃ Φ:M.toSMS.Hom Ω.toSMS, ∀ ι [Fintype ι] (S:M.Sub ι), FMS.rank (M := Ω) (Φ.app ι S) = FMS.rank S ∧
      ∀ T: ∀ i, (N i).Sub ι, (∀ i (hi:i ∈ s), T i = (φ i hi).app ι S) → Φ.app ι S = U.cls ι T := by
  obtain ⟨V, cls, -⟩ := U.lim8 h
  have eq: ∀ {ι} [Fintype ι] {S T: ∀ i, (N i).Sub ι}, (∀ i ∈ s, S i = T i) → V.idlInc S = V.idlInc T := fun e =>
    V.clsE (mem_of_superset hs e)
  choose F hF using fun ι [Fintype ι] (A:M.Sub ι) => appEqRel (N := N) s fun i hi => (φ i hi).app ι A
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => V.idlInc (F ι A), fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩, fun t A => ?_, fun t A => ?_⟩,
    fun ι _ S => ⟨?_, fun T e => (eq fun i hi => (hF _ _ i hi).trans (e i hi).symm).trans (cls ι T)⟩⟩
  · exact (eq fun i hi => by simp only [Pi.sup_apply, hF _ _ i hi, SMS.Hom.appE3]).trans (V.idealInc _ _)
  · exact (eq fun i hi => by simp only [Pi.inf_apply, hF _ _ i hi, SMS.Hom.appE]).trans (V.idealInc2 _ _)
  · exact (eq fun i hi => (hF _ _ i hi).trans (φ i hi).appEqTop).trans V.idealIncEqTop
  · exact (eq fun i hi => (hF _ _ i hi).trans (φ i hi).appEqBot).trans V.clsEqBot
  · exact (eq fun i hi => by rw [hF _ _ i hi, hF _ _ i hi, (φ i hi).app_map]).trans (V.idealInc4 t _)
  · exact (eq fun i hi => by rw [hF _ _ i hi, hF _ _ i hi, (φ i hi).app_comap]).trans (V.idealInc6 t _)
  · exact (V.idealInc3 _).trans ((tendstoGtE (mem_of_superset hs fun i hi => by
      rw [Set.mem_ofPred_eq, hF _ _ i hi, hφ])).trans (tendstoGtEqC _))
/-- 把D.mapF化为U'.lim -/
private theorem lim10 (U':LieRk 𝒰 N' Ω') (d: ∀ i, FMS.LaxHom (N i) (N' i)) (D:FMS.LaxHom Ω Ω')
    (hD: ∀ ι [Fintype ι] S, D.app ι (U.cls ι S) = U'.cls ι fun i => (d i).app ι (S i)) {x} (hx:valPrimes 𝒰 x) :
    D.mapF (U.lim x) = U'.lim fun i => (d i).mapF (x i) := by
  obtain ⟨V, cls, lim⟩ := U.lim8 h
  obtain ⟨V', cls', lim'⟩ := U'.lim8 fun i => (subAppEq2 (d i)).trans (h i)
  rw [← lim x hx, ← lim' _ (L2F.FilterDist.valToNNRealCoe hx (.of_forall fun i => matAntisymmEq2 (d i) (x i)))]
  exact V.lim10 V' d (fun ι _ S => by rw [cls, cls', hD]) hx
/-- 选取D满足valPrimes -/
theorem lim11 (U':LieRk 𝒰 N' Ω') (d: ∀ i, FMS.LaxHom (N i) (N' i)) :
    ∃ D:FMS.LaxHom Ω Ω', (∀ ι [Fintype ι] S, D.app ι (U.cls ι S) = U'.cls ι fun i => (d i).app ι (S i)) ∧
      ∀ x, valPrimes 𝒰 x → D.mapF (U.lim x) = U'.lim fun i => (d i).mapF (x i) := by
  obtain ⟨V, cls, -⟩ := U.lim8 h
  obtain ⟨V', cls', -⟩ := U'.lim8 fun i => (subAppEq2 (d i)).trans (h i)
  obtain ⟨D, hD⟩ := V.cls2 V' d
  simp only [cls, cls'] at hD
  exact ⟨D, hD, fun x hx => U.lim10 h U' d D hD hx⟩
end LieRk
/-- 验证APF.RMA.box满足valPrimes -/
theorem valPrimes.box {x y: ∀ i, (N i).F} (_h: ∀ i, (N i).mass = 1) (hx:valPrimes 𝒰 x) (hy:valPrimes 𝒰 y) :
    valPrimes 𝒰 fun i => (APF.RMA.box (x i) (y i)) := AemeasurableFst.FilterDist.box hx hy
/-- 按定义验证valPrimes -/
theorem valPrimes.const (x:M.F):valPrimes 𝒰 (N := fun _ => M) fun _ => x :=
  L2F.FilterDist.boxLim (.of_forall fun _ => rfl)
/-- 推出valPrimes 𝒰 y -/
theorem valPrimes.valToNNRealCoe {x: ∀ i, (N i).F} {y: ∀ i, (N' i).F} (hx:valPrimes 𝒰 x) (h: ∀ i, (y i).rankMes = (x i).rankMes) :
    valPrimes 𝒰 y := L2F.FilterDist.valToNNRealCoe hx (.of_forall h)
/-- UFCls含U及U' -/
structure UFCls (𝒰:Ultrafilter I) (S T:MetDep K G) extends Ext S T where
  U:LieRk 𝒰 (fun _ => S.src.M) T.src.M
  U':LieRk 𝒰 (fun _ => S.tgt.M) T.tgt.M
  hAppEqCls: ∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A
  hAppEqCls_2: ∀ ι [Fintype ι] A, i'.hom.app ι A = U'.cls ι fun _ => A
  act: ∀ g ι [Fintype ι] A, (T.src.a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (S.src.a.hom g).app ι (A n)
  act': ∀ g ι [Fintype ι] A, (T.tgt.a.hom g).app ι (U'.cls ι A) = U'.cls ι fun n => (S.tgt.a.hom g).app ι (A n)
  grA: ∀ ι [Fintype ι] A, T.d.app ι (U.cls ι A) = U'.cls ι fun n => S.d.app ι (A n)
/-- 逐点，把i.lmIff x化为U.lim -/
private theorem lim12 {O:FamInter K G} {b:Action G Ω} (U:LieRk 𝒰 (fun _ => O.M) Ω) (i:ZApp O.a b)
    (hi: ∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A) (x):i.lmIff x = U.lim fun _ => x := by
  refine L2F.ext (funext fun t => ?_)
  rw [U.stepEqIio _ (valPrimes.const x), (i.lmIff x).left]
  exact biInf_congr fun r _ => hi Unit _
/-- 改写证使i.hom.app与U.cls相等 -/
private theorem appEqCls (𝒰:Ultrafilter I) (O:FamInter K G) :
    ∃ (P:FamInter K G) (U:LieRk 𝒰 (fun _ => O.M) P.M) (i:ZApp O.a P.a),
      (∀ ι [Fintype ι] A, i.hom.app ι A = U.cls ι fun _ => A) ∧
      ∀ g ι [Fintype ι] A, (P.a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (O.a.hom g).app ι (A n) := by
  have one: ∀ _:I, O.M.mass = 1 := fun _ => O.one
  obtain ⟨Ω, ⟨U⟩⟩ := exSubGtCls 𝒰 (fun _ => O.M) one
  obtain ⟨a, ha⟩ := U.subEqApp one (fun _ => ⊤) (fun _ => .of_forall fun _ => trivial)
    fun _ => O.a.comp (Subgroup.subtype ⊤)
  have act: ∀ g ι [Fintype ι] A, (a.hom g).app ι (U.cls ι A) = U.cls ι fun n => (O.a.hom g).app ι (A n) :=
    fun g ι _ A => (ha g ι A _ (.of_forall fun _ => ⟨trivial, rfl⟩)).symm
  obtain ⟨Φ, hΦ⟩ := U.toRingEqMap one Set.univ univ_mem (fun _ _ => SMS.Hom.idA _) fun _ _ _ _ _ => rfl
  have diag: ∀ ι [Fintype ι] A, Φ.app ι A = U.cls ι fun _ => A := fun ι _ A => (hΦ ι A).2 _ fun _ _ => rfl
  exact ⟨⟨Ω, a, U.eNNRealLeMetric one⟩, U, ⟨Φ, fun ι _ A => (hΦ ι A).1, fun g ι _ A => by rw [diag, diag, act]⟩, diag, act⟩
/-- 推出∃T,Nonempty (UFCls 𝒰 S T) -/
theorem exDiagAct (𝒰:Ultrafilter I) (S:MetDep K G): ∃ T, Nonempty (UFCls 𝒰 S T) := by
  obtain ⟨P, U, i, diag, act⟩ := appEqCls 𝒰 S.src
  obtain ⟨P', U', i', mulEqDiagonal_5, act'⟩ := appEqCls 𝒰 S.tgt
  obtain ⟨D, grA, lmIff⟩ := U.lim11 (fun _ => S.src.one) U' fun _ => S.d.toLaxHom
  have zMod_5: ∀ g ι [Fintype ι] A, D.app ι ((P.a.hom g).app ι A) = (P'.a.hom g).app ι (D.app ι A) := fun g ι _ A => by
    obtain ⟨A, rfl⟩ := U.surj ι A
    simp only [act, act', grA, S.d.zMod_5]
  refine ⟨⟨P, P', ⟨D, zMod_5⟩⟩, ⟨⟨⟨i, i', fun x => ?_⟩, U, U', diag, mulEqDiagonal_5, act, act', grA⟩⟩⟩
  rw [lim12 U i diag, lim12 U' i' mulEqDiagonal_5]
  exact lmIff _ (valPrimes.const x)
namespace UFCls
variable {S T:MetDep K G} (E:UFCls 𝒰 S T)
/-- 把E.i.lmIff x化为E.U.lim -/
theorem lim6 (x):E.i.lmIff x = E.U.lim fun _ => x := lim12 E.U E.i E.hAppEqCls x
/-- 把E.i'.lmIff化为E.U'.lim -/
theorem lim4 (x):E.i'.lmIff x = E.U'.lim fun _ => x := lim12 E.U' E.i' E.hAppEqCls_2 x
/-- 改写求T.src.a.smul的值 -/
theorem srcEqLim (g) {x} (hx:valPrimes 𝒰 x):T.src.a.smul g (E.U.lim x) = E.U.lim fun n => S.src.a.smul g (x n) := by
  obtain ⟨V, cls, lim⟩ := E.U.lim8 fun _ => S.src.one
  rw [← lim x hx, ← lim (fun n => S.src.a.smul g (x n)) (hx.valToNNRealCoe fun n => FMS.cone3 _ _ (x n))]
  exact V.srcEqLim (b := ⟨T.src.a.toAction, T.src.a.rank_hom_app⟩) (fun _ => S.src.a.rank_hom_app g)
    (fun A => by rw [cls, cls]; exact E.act g Unit A) hx
/-- 把T.d.lmIff化为E.U'.lim -/
theorem lim5 {x} (hx:valPrimes 𝒰 x):T.d.lmIff (E.U.lim x) = E.U'.lim fun n => S.d.lmIff (x n) :=
  E.U.lim10 (fun _ => S.src.one) E.U' (fun _ => S.d.toLaxHom) T.d.toLaxHom E.grA hx
end UFCls
end APF.ResGeo
end
end

/- P.M95262 -/
section
open Finset
namespace APF.DCB
/-- 取NumLam为ZMod 2 -/
abbrev NumLam := ZMod 2
/-- 要求存在t满足有界条件 -/
def MvPHouse {X:Type} (a:X → ℤ) (ValH:(X → ℤ) → Prop) (J lo hi acc z:ℕ):Prop :=
  ∃ (t:Fin J → X → ℤ) (h:Fin J → ℤ) (E Z:X → ℤ), (∀ j, ValH (t j) ∧ -(lo:ℤ) ≤ h j ∧ h j < hi) ∧
    ∀ x, (a x:ℚ) = ∑ j, (2:ℚ)^h j*t j x+E x/(2:ℚ)^lo+(2:ℚ)^hi*Z x ∧
      |(E x:ℚ)/(2:ℚ)^lo| ≤ 1/2^acc ∧ |Z x| ≤ 2^z
/-- 要求存在A满足各项条件 -/
def SignTypeH {V P:Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] {curveSubm:V → Type}
    (en:P → Bool → V) (ld:P → ℕ) (t:(∀ v, curveSubm v) → ℤ):Prop :=
  ∃ A: ∀ v, curveSubm v → ((p:P) → Fin (2^ld p)) → SignType,
    (∀ v x y y', (∀ p, (∃ b, en p b = v) → y p = y' p) → A v x y = A v x y') ∧
    ∀ x, t x = ∑ y:(p:P) → Fin (2^ld p), ∏ v, (A v (x v) y:ℤ)
/-- 取张量赋值中的向量 -/
def resultantIffRoots:Fin 4 → Bool → Fin 4 :=
  ![fun b => cond b 1 0, fun b => cond b 3 2, fun b => cond b 3 0, fun b => cond b 2 1]
/-- 要求存在n₀满足有界条件 -/
def Perm2:Prop :=
  ∀ ρ:ℕ, 0 < ρ → ∃ n₀ β:ℕ, ∀ C C' n:ℕ, 1 ≤ C → 1 ≤ C' → n₀*(C+C')^3 ≤ n →
    MvPHouse (oppositeIndicator n) (fun t => ∃ p ≤ n, SignTypeH (curveSubm := fun _ => Fin (2^n)) resultantIffRoots ![p, p, n-p, n-p] t)
      (2^(n/ρ)) ((C+β)*n) (C'*n) (C*n) (β*n)
/-- 要求存在K满足有界条件 -/
def SmSpan8:Prop :=
  ∃ K:ℕ, ∀ ν k₀:ℕ, ∃ k ≥ k₀, ∃ (D:ℕ) (g:Fin D → Fin k → NumLam) (β ld:ℕ), 0 < D ∧ D^ν ≤ 2^k ∧ D ≤ β ∧
    Submodule.span NumLam (Set.range g) = ⊤ ∧ ld*D ≤ K*β ∧
    ∃ n₀ b:ℕ, ∀ C C' n:ℕ, 1 ≤ C → 1 ≤ C' → n₀*(C+C')^3 ≤ n → ∀ π:Equiv.Perm (Fin k → NumLam),
      MvPHouse (X := (Fin k → NumLam) → Fin (2^(β*n)) × Fin (2^(β*n)))
        (fun x => if ∀ v, (x v).2 = (x (π v)).1 then 1 else 0)
        (SignTypeH (P := (Fin k → NumLam) × Fin D) (fun p c => cond c (p.1+g p.2) p.1) fun _ => ld*n)
        ((C+C'+b)*n) ((C+b)*n) (C'*n) (C*n) (b*n)
end APF.DCB
end
