import Conjectures.Goldbach.AlreadRationalRadical.GeneratedModuleClosure

/-! 研究子模系统间与标量乘法相容的映射，并在给定上下界间构造相对系统。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M87874 -/
section
open scoped ENNReal
noncomputable section
namespace APF
universe u
namespace MSys
variable {R:Type} [CommRing R] (M:MSys.{u} R) {ι κ:Type} [Fintype ι] [Fintype κ]
open SMS SMS.Sub
/-- 算术度数中有M.rel A A=0 -/
theorem relEqZero2 (A:M.toSMS.Sub ι):M.rel A A = 0 := M.rel_eq_zero_of_le le_rfl
/-- 化简得M.rel (A⊔B) B=M.rel A B -/
theorem relE (A B:M.toSMS.Sub ι):M.rel (A ⊔ B) B = M.rel A B := by
  classical
  simpa only [Sub.matEqS, comapIffVal4] using M.rel_map 1 A B
/-- 改写得M.rel (B⊔A) B=M.rel A B -/
theorem rel7 (A B:M.toSMS.Sub ι):M.rel (B ⊔ A) B = M.rel A B := by rw [sup_comm, relE]
/-- 改写得M.rel A B=M.rel A B' -/
theorem rel3 {A B B':M.toSMS.Sub ι} (h:A ⊓ B = A ⊓ B'):M.rel A B = M.rel A B' := by
  rw [← M.rel_inf, h, M.rel_inf]
/-- 化简得M.rel A B≤M.rel A' B -/
theorem relBd3 {A A':M.toSMS.Sub ι} (h:A ≤ A') (B:M.toSMS.Sub ι):M.rel A B ≤ M.rel A' B := by
  simpa [M.rel_eq_zero_of_le h] using M.relBd2 A A' B
/-- 化简得M.rel A B'≤M.rel A B -/
theorem relBd (A:M.toSMS.Sub ι) {B B':M.toSMS.Sub ι} (h:B ≤ B'):M.rel A B' ≤ M.rel A B := by
  simpa [M.rel_eq_zero_of_le h] using M.relBd2 A B B'
/-- 改写证映射后rel不变 -/
theorem rel6 (t:Matrix κ ι R) (A:M.toSMS.Sub ι) (B:M.toSMS.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.comap t) := by rw [← M.rel_map, relE]
/-- 改写证映射后rel不变 -/
theorem rel21 (t:Matrix κ ι R) (A B:M.toSMS.Sub ι) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ comap t ⊥) := by rw [rel6, algEqI]
/-- 改写证映射后rel不变 -/
theorem rel32 (t:Matrix κ ι R) {A B:M.toSMS.Sub ι} (h:B ≤ A) :
    M.rel (A.map t) (B.map t) = M.rel A (B ⊔ A ⊓ comap t ⊥) := by
  rw [rel21, ← M.rel_inf, inf_comm A, sup_inf_assoc_of_le _ h, inf_comm A]
/-- 将M.rel化为和 -/
theorem rel8 (t:Matrix κ ι R) {A B:M.toSMS.Sub ι} (h:B ≤ A) :
    M.rel A B = M.rel (A.map t) (B.map t)+M.rel (A ⊓ comap t ⊥) B := by
  rw [M.rel32 t h, M.rel_add (le_sup_left:B ≤ B ⊔ A ⊓ comap t ⊥) (sup_le h inf_le_left),
    rel7]
/-- 改写证映射保持M.rel -/
theorem rel31 (t:Matrix κ ι R) {A B:M.toSMS.Sub ι} (h:(A ⊔ B) ⊓ comap t ⊥ = ⊥) :
    M.rel (A.map t) (B.map t) = M.rel A B := by
  rw [← relE, ← Sub.subSubmodules, M.rel32 t le_sup_right, h, sup_bot_eq, relE]
/-- 改写证映射保持M.rel -/
theorem rel10 [DecidableEq ι] {t:Matrix κ ι R} {s:Matrix ι κ R} (h:s*t = 1)
    (A B:M.toSMS.Sub ι):M.rel (A.map t) (B.map t) = M.rel A B :=
  M.rel31 t (by rw [comapSmEqBot h, inf_bot_eq])
/-- 将M.rel化为和 -/
theorem rel13 (A B:M.toSMS.Sub ι) (A' B':M.toSMS.Sub κ) :
    M.rel (A.directSum A') (B.directSum B') = M.rel A B+M.rel A' B' := by
  have hl: ∀ (X:M.toSMS.Sub ι) (X':M.toSMS.Sub κ), (X.directSum X').map (mat76 R Sum.inl) = X := fun X X' =>
    aEqB fun y => by
      simp only [specIffTop, dirIffInl, arAct19]
      exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx.1, fun hy => ⟨Sum.elim y 0, ⟨hy, X'.1.zero_mem⟩, rfl⟩⟩
  have hr: ∀ (X:M.toSMS.Sub ι) (X':M.toSMS.Sub κ), (X.directSum X').map (mat76 R Sum.inr) = X' := fun X X' =>
    aEqB fun y => by
      simp only [specIffTop, dirIffInl, arAct19]
      exact ⟨fun ⟨x, hx, e⟩ => e ▸ hx.2, fun hy => ⟨Sum.elim 0 y, ⟨X.1.zero_mem, hy⟩, rfl⟩⟩
  have h₁:M.rel (A.directSum A') ((A ⊓ B).directSum A') = M.rel A B := by
    rw [← hl A A', rel6, hl]
    refine M.rel3 (aEqB fun x => ?_)
    simp only [iffIff, dirIffInl, sysActIff, arAct19]
    tauto
  have h₂:M.rel ((A ⊓ B).directSum A') ((A ⊓ B).directSum (A' ⊓ B')) = M.rel A' B' := by
    rw [← hr (A ⊓ B) A', rel6, hr]
    refine M.rel3 (aEqB fun x => ?_)
    simp only [iffIff, dirIffInl, sysActIff, arAct19]
    tauto
  rw [← M.rel_inf, dirSubmodules3, M.rel_add (dirBd le_rfl inf_le_left) (dirBd inf_le_left le_rfl), h₁, h₂]
end MSys
namespace FMS
variable {R:Type} [CommRing R] {M:FMS.{u} R} {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 算术度数中有0≤rank A -/
theorem valNonneg5 (A:M.Sub ι):0 ≤ rank A := ENNReal.toReal_nonneg
/-- 比较rank在A和B处 -/
theorem powSucc {A B:M.Sub ι} (h:A ≤ B):rank A ≤ rank B := strictrank.monotone h
/-- 算术度数中有A=B -/
theorem aEqB4 {A B:M.Sub ι} (h:A ≤ B) (h':rank B ≤ rank A):A = B :=
  h.eq_or_lt.resolve_right fun hlt => (strictrank hlt).not_ge h'
/-- 把实数值化为差 -/
theorem relEqSub {A B:M.Sub ι} (h:B ≤ A):(M.rel A B).toReal = rank A-rank B := by
  rw [rank, M.rel_add (bot_le: ⊥ ≤ B) h, ENNReal.toReal_add (relNe _ _) (relNe _ _), rank,
    (add_sub_cancel_right)]
/-- 推出RLat.rkDist A B=rank A-rank B -/
theorem subE3 {A B:M.Sub ι} (h:B ≤ A):RLat.rkDist A B = rank A-rank B := by
  rw [RLat.rkDist, sup_eq_left.2 h, inf_eq_right.2 h, subCardEq, subCardEq]
/-- 用RLat.rkDist控制和 -/
theorem subBd17 (t:Matrix κ ι R) (A B:M.Sub ι) :
    RLat.rkDist (A.map t:M.Sub κ) (B.map t)+RLat.rkDist (A ⊓ SMS.Sub.comap t ⊥) (B ⊓ SMS.Sub.comap t ⊥) ≤
      RLat.rkDist A B := by
  simp only [RLat.rkDist, subCardEq]
  have h₁ := rankMapKer t (A ⊔ B)
  have h₂ := rankMapKer t (A ⊓ B)
  have h₃ := powSucc (M := M) (SMS.Sub.leInfInfLeLeftLe t A B)
  have h₄:rank (A ⊓ SMS.Sub.comap t ⊥ ⊔ B ⊓ SMS.Sub.comap t ⊥) ≤ rank ((A ⊔ B) ⊓ SMS.Sub.comap t ⊥) :=
    powSucc (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right))
  rw [SMS.Sub.subSubmodules] at h₁
  rw [← inf_inf_distrib_right]
  linarith
end FMS
end APF
end
end

/- P.M17221 -/
section
open scoped BigOperators Kronecker
noncomputable section
namespace APF.BasisProd
open SMS SMS.Sub FMS
universe u
section Blocks
variable {R:Type} [CommRing R] {ι κ J J':Type} [Fintype ι] [Fintype κ] [Fintype J] [Fintype J']
omit [Fintype κ] in
/-- 逐点证fun与arAct换序 -/
theorem arAct46 {W:Type u} [AddCommGroup W] [Module R W] [DecidableEq J] (t:Matrix κ ι R)
    (x:ι × J → W) (j:J) :
    (fun k => arAct W (Matrix.blockDiagonal fun _:J => t) x (k, j)) = arAct W t fun i => x (i, j) := by
  funext k
  simp [arEqSum, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]
/-- 逐点，把映射化为Sub.pi -/
theorem subE30 {M:SMS.{u} R} [DecidableEq J] (t:Matrix κ ι R) (A:J → M.Sub ι) :
    (Sub.pi A).map (Matrix.blockDiagonal fun _:J => t) = Sub.pi fun j => (A j).map t := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact smsIff.2 fun j => ⟨_, smsIff.1 hx j, (arAct46 t x j).symm⟩
  · choose x hx e using fun j => specIffTop.1 (smsIff.1 hy j)
    exact ⟨fun p => x p.2 p.1, smsIff.2 hx, funext fun p =>
      (congrFun (arAct46 t (fun p => x p.2 p.1) p.2) p.1).trans (congrFun (e p.2) p.1)⟩
/-- 用Sub.pi控制映射 -/
theorem subBd23 {M:SMS.{u} R} [DecidableEq ι] (P:Matrix J' J R) (A:M.Sub ι) :
    (Sub.pi fun _:J => A).map ((1:Matrix ι ι R) ⊗ₖ P) ≤ Sub.pi fun _:J' => A := by
  rintro _ ⟨x, hx, rfl⟩
  refine smsIff.2 fun j' => ?_
  have e:(fun i => arAct M.W ((1:Matrix ι ι R) ⊗ₖ P) x (i, j')) = ∑ j, P j' j • fun i => x (i, j) := by
    funext i
    simp [arEqSum, Fintype.sum_prod_type, Matrix.one_apply]
  rw [e]
  exact A.1.sum_mem fun j _ => A.1.smul_mem _ (smsIff.1 hx j)
/-- 双向比较，把映射化为Sub.pi -/
theorem sub59 {M:SMS.{u} R} [DecidableEq ι] [DecidableEq J'] {P:Matrix J' J R} {Q:Matrix J J' R}
    (h:P*Q = 1) (A:M.Sub ι) :
    (Sub.pi fun _:J => A).map ((1:Matrix ι ι R) ⊗ₖ P) = Sub.pi fun _:J' => A := by
  refine le_antisymm (subBd23 P A) ?_
  rw [← Sub.matEqS (Sub.pi fun _:J' => A), ← Matrix.one_kronecker_one, ← h]
  nth_rw 1 [← Matrix.mul_one (1:Matrix ι ι R)]
  rw [Matrix.mul_kronecker_mul, ← hIdL]
  exact monoE _ (subBd23 Q A)
omit [Fintype κ] [Fintype J] in
/-- 推出selA R f*t=t.submatrix f id -/
theorem selEqSubmat (f:κ → ι) (t:Matrix ι J R):selA R f*t = t.submatrix f id := matEqSubmat f t
omit [Fintype ι] [Fintype J] in
/-- 将积写作t.submatrix值 -/
theorem selEqSubmat2 (t:Matrix J κ R) (e:κ ≃ ι):t*selA R e = t.submatrix id e.symm := by
  ext j i
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm i) (fun k _ h => ?_) (by simp)]
  · simp [selA]
  · simp [selA, ← e.symm_apply_eq, h.symm]
/-- 改写证映射保持秩 -/
theorem sub72 {M:FMS.{u} R} [DecidableEq ι] {t:Matrix κ ι R} {s:Matrix ι κ R} (h:s*t = 1)
    (A:M.Sub ι):rank (A.map t:M.Sub κ) = rank A := by
  rw [rankMapKer t A, comapSmEqBot h, inf_bot_eq, FMS.rank_bot, add_zero]
/-- 改写证映射保持秩 -/
theorem sel6 {M:FMS.{u} R} (e:κ ≃ ι) (A:M.Sub ι):rank (A.map (selA R e):M.Sub κ) = rank A := by
  classical
  refine sub72 (s := selA R e.symm) ?_ A
  rw [selE, e.self_comp_symm, one6]
end Blocks
section CoeffEvalH
variable {K F E:Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra K E]
  {n m m' ι κ:Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']
/-- 由Matrix.of构造mat179 -/
def mat179 (b:Module.Basis n K F) (t:Matrix κ ι F):Matrix (κ × n) (ι × n) K :=
  Matrix.of fun k i => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2
/-- 把mat179化为坐标 -/
theorem matEqRepr (b:Module.Basis n K F) (t:Matrix κ ι F) (k:κ × n) (i:ι × n) :
    mat179 b t k i = b.repr (t k.1 i.1*b i.2) k.2 := Algebra.leftMulMatrix_eq_repr_mul _ _ _ _
/-- 用外延性求mat179的值 -/
theorem mat234 (b:Module.Basis n K F) (t:Matrix κ ι K) :
    mat179 b (t.map (algebraMap K F)) = Matrix.blockDiagonal fun _:n => t := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  simp [mat179, Matrix.blockDiagonal_apply, Matrix.algebraMap_matrix_apply]
variable [Fintype ι] [Fintype κ] {M:FMS.{u} K}
/-- 用外延性，将mat179化为积 -/
theorem mat711 [DecidableEq ι] [DecidableEq κ] (c:Module.Basis m K E) (c':Module.Basis m' K E)
    (t:Matrix κ ι E) :
    mat179 c t = ((1:Matrix κ κ K) ⊗ₖ c.toMatrix c')*mat179 c' t*((1:Matrix ι ι K) ⊗ₖ c'.toMatrix c) := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  have h := congrFun₂ (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix c c' c c'
    (Algebra.lmul K E (t k i))) l l'
  simp only [Matrix.mul_apply] at h
  simpa [mat179, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Algebra.leftMulMatrix_apply] using h.symm
/-- 比较rank第2个输入 -/
theorem subProdSubms2 (c:Module.Basis m K E) (c':Module.Basis m' K E) (t:Matrix κ ι E) (A:M.Sub ι) :
    rank (M := M) ((Sub.pi fun _:m => A).map (mat179 c t)) = rank (M := M) ((Sub.pi fun _:m' => A).map (mat179 c' t)) := by
  classical
  rw [mat711 c c', ← hIdL, ← hIdL, sub59 (Module.Basis.toMatrix_mul_toMatrix_flip c' c)]
  refine sub72 (s := (1:Matrix κ κ K) ⊗ₖ c'.toMatrix c) ?_ _
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.one_kronecker_one]
/-- 用外延性，将rank化为积 -/
theorem subProdSubms [Algebra F E] [IsScalarTower K F E] (b:Module.Basis n K F) (d:Module.Basis m F E)
    (t:Matrix κ ι F) (A:M.Sub ι) :
    rank (M := M) ((Sub.pi fun _:n × m => A).map (mat179 (b.smulTower d) (t.map (algebraMap F E)))) =
      Fintype.card m*rank (M := M) ((Sub.pi fun _:n => A).map (mat179 b t)) := by
  have hA:(Sub.pi fun _:n × m => A).map (selA K (Equiv.prodAssoc ι n m)) =
      Sub.pi fun _:m => Sub.pi fun _:n => A := by
    refine Sub.ext fun y => selIff.trans ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact smsIff.2 fun j => smsIff.2 fun l => smsIff.1 hx (l, j)
    · exact ⟨y ∘ (Equiv.prodAssoc ι n m).symm, smsIff.2 fun p => smsIff.1 (smsIff.1 hy p.2) p.1, rfl⟩
  have ht:selA K (Equiv.prodAssoc κ n m)*mat179 (b.smulTower d) (t.map (algebraMap F E)) =
      (Matrix.blockDiagonal fun _:m => mat179 b t)*selA K (Equiv.prodAssoc ι n m) := by
    rw [selEqSubmat, selEqSubmat2]
    ext ⟨⟨k, l⟩, j⟩ ⟨i, l', j'⟩
    simp [mat179, Algebra.smulTower_leftMulMatrix_algebraMap, Matrix.blockDiagonal_apply]
  rw [← sel6 (Equiv.prodAssoc κ n m), hIdL, ht, ← hIdL, hA, subE30, smsEqSum]
  simp
/-- 由subProdSubms2推得card43 -/
theorem card43 (φ:F →ₐ[K] E) (b:Module.Basis n K F) (c:Module.Basis m K E)
    (t:Matrix κ ι F) (A:M.Sub ι) :
    Fintype.card n*rank (M := M) ((Sub.pi fun _:m => A).map (mat179 c (t.map φ))) =
      Fintype.card m*rank (M := M) ((Sub.pi fun _:n => A).map (mat179 b t)) := by
  let _:Algebra F E := φ.toAlgebra
  have:IsScalarTower K F E := .of_algHom φ
  have:Module.Finite K E := .of_basis c
  have:Module.Finite F E := .of_restrictScalars_finite K F E
  let d := Module.finBasis F E
  have card:Fintype.card m = Fintype.card n*Fintype.card (Fin (Module.finrank F E)) := by
    rw [← Fintype.card_prod, Fintype.card_congr (c.indexEquiv (b.smulTower d))]
  rw [subProdSubms2 c (b.smulTower d), card, Nat.cast_mul, mul_assoc]
  exact congrArg _ (subProdSubms b d t A)
/-- 把映射化为上确界 -/
theorem sub38 (b:Module.Basis n K F) (t:Matrix κ ι F) (U:ι → M.Sub Unit) :
    (Sub.pi fun _:n => Sub.pi U).map (mat179 b (Matrix.of fun k (p:Unit × ι) => t k p.2)) =
      (⨆ p:ι × n, Sub.colImage (fun r => mat179 b t r p) (U p.1):M.Sub (κ × n)) := by
  have hU:(Sub.pi fun p:ι × n => U p.1).map (selA K (Equiv.prodAssoc Unit ι n)) =
      Sub.pi fun _:n => Sub.pi U := by
    refine Sub.ext fun y => selIff.trans ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact smsIff.2 fun l => smsIff.2 fun i => smsIff.1 hx (i, l)
    · exact ⟨y ∘ (Equiv.prodAssoc Unit ι n).symm, smsIff.2 fun p => smsIff.1 (smsIff.1 hy p.2) p.1, rfl⟩
  rw [sms2, ← hU, hIdL, selEqSubmat2]
  rfl
end CoeffEvalH
end APF.BasisProd
end
end

/- P.M18360 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
open SMS SMS.Sub
namespace FMS
variable {R:Type} [CommRing R] {M:FMS.{u} R} {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 逐点证逆像保持秩 -/
theorem comapSel (e:κ ≃ ι) (X:M.Sub κ):rank (M := M) (X.comap (selA R e)) = rank X := by
  rw [rankMapKer (selA R e)]
  have h₁:(X.comap (selA R e)).map (selA R e) = X := aEqB fun y => by
    simp only [selIff, comapSmIff2]
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hy => ⟨y ∘ e.symm, by simpa [Function.comp_assoc] using hy,
      by simp [Function.comp_assoc]⟩⟩
  have h₂:X.comap (selA R e) ⊓ SMS.Sub.comap (selA R e) ⊥ = ⊥ := bot_unique fun x hx => subIff3.2 <| by
    have:x ∘ e = 0 := subIff3.1 (comapSmIff2.1 hx.2)
    funext i
    simpa using congrFun this (e.symm i)
  rw [h₁, h₂, rank_bot, add_zero]
omit [Fintype κ] in
/-- 改写证y的等价判据 -/
theorem iffInfLeFin [Finite κ] {S:κ → M.Sub ι} {y}:y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  refine ⟨fun h j => (iInf_le S j:(⨅ j, S j) ≤ S j) h, fun h => ?_⟩
  have := Fintype.ofFinite κ
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction (p := fun T:M.Sub ι => y ∈ T.1) trivial (fun _ h _ h' => ⟨h, h'⟩) fun j _ => h j
/-- 改写证映射保持秩 -/
theorem subInfBotEq {t:Matrix κ ι R} (h:SMS.Sub.comap (M := M.toSMS) t ⊥ = ⊥) (A:M.Sub ι) :
    rank (M := M) (A.map t) = rank A := by
  rw [rankMapKer t A, h, inf_bot_eq, rank_bot, add_zero]
end FMS
end APF
end
end

/- P.M49235 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace FMS
variable {R S:Type} [CommRing R] [CommRing S] [Algebra R S]
section Over
variable (M:FMS.{u} R) [Module S M.W] [IsScalarTower R S M.W] [SMulCommClass S R M.W]
  (h: ∀ s:S, M.toSMS.InrInl6 (DistribSMul.toLinearMap R M.W s))
/-- 组合saEnd数据得到saEnd11 -/
private def saEnd11 (s:S):M.toSMS.saEnd := ⟨DistribSMul.toLinearMap R M.W s, h s⟩
omit [Algebra R S] [IsScalarTower R S M.W] in
/-- 将linProj值化为arAct M.W t x -/
private theorem smsEqAct {ι κ:Type} [Fintype ι] [Fintype κ] (t:Matrix κ ι S) (x:ι → M.W) :
    SMS.linProj (t.map (saEnd11 M h)) x = arAct M.W t x := funext fun k => SMS.sum15 _ x k
/-- 把restrictScalars化为映射 -/
private theorem restrictmap {ι κ:Type} [Fintype ι] [Fintype κ] (t:Matrix κ ι S) (A:Submodule S (ι → M.W)) :
    (A.map (arAct M.W t)).restrictScalars R = (A.restrictScalars R).map (SMS.linProj (t.map (saEnd11 M h))) :=
  Submodule.ext fun y => by
    simp only [Submodule.restrictScalars_mem, Submodule.mem_map, smsEqAct]
omit [SMulCommClass S R M.W] in
/-- 把restrictScalars化为并 -/
private theorem restrictScalars4 {ι:Type} (A B:Submodule S (ι → M.W)) :
    (A ⊔ B).restrictScalars R = A.restrictScalars R ⊔ B.restrictScalars R := Submodule.restrictScalars_sup R A B
/-- 把restrictScalars化为逆像 -/
private theorem comapEqScalars3 {ι κ:Type} [Fintype ι] [Fintype κ] (t:Matrix κ ι S) (B:Submodule S (κ → M.W)) :
    (B.comap (arAct M.W t)).restrictScalars R = (B.restrictScalars R).comap (SMS.linProj (t.map (saEnd11 M h))) :=
  Submodule.ext fun y => by
    simp only [Submodule.restrictScalars_mem, Submodule.mem_comap, smsEqAct]
include h in
/-- 用sup_mem推出SmBotInfBotMem -/
theorem restrictScalarsGt:SmBotInfBotMem S M.W fun ι => {A | A.restrictScalars R ∈ M.D ι} where
  bot_mem ι _ := M.bot_mem ι
  inf_mem hA hB := M.inf_mem hA hB
  sup_mem hA hB := by
    rw [Set.mem_ofPred_eq, Submodule.restrictScalars_sup]
    exact M.sup_mem hA hB
  map_mem t A hA := by
    rw [Set.mem_ofPred_eq, restrictmap M h]
    exact SMS.memInrIffMem _ ⟨_, hA⟩
  aMemComap t B hB := by
    rw [Set.mem_ofPred_eq, comapEqScalars3 M h]
    exact SMS.comapMem2 _ ⟨_, hB⟩
/-- 由SMS.srMap构造sms23 -/
def sms23:SMS.{u} S := SMS.srMap M.W (fun ι => {A | A.restrictScalars R ∈ M.D ι}) (restrictScalarsGt M h)
/-- 组合Sub数据得到sub135 -/
def sub135 {ι:Type} (A:(sms23 M h).Sub ι):M.Sub ι :=
  ⟨Submodule.restrictScalars R (show Submodule S (ι → M.W) from A.1), A.2⟩
/-- 用外延性验证SMSMap2 -/
theorem smsGtRel6:SMSMap2 (sms23 M h) fun A B => M.rel (sub135 M h A) (sub135 M h B) where
  relEqZero hAB := M.rel_eq_zero_of_le hAB
  hRelE A B := M.rel_inf (sub135 M h A) (sub135 M h B)
  rel_add hCB hBA := M.rel_add hCB hBA
  rel_map t A B := by
    have e:sub135 M h (A.map t ⊔ B) = (sub135 M h A).sub34 (t.map (saEnd11 M h)) ⊔ sub135 M h B :=
      Subtype.ext ((restrictScalars4 (S := S) M _ _).trans (congrArg (· ⊔ (sub135 M h B).1) (restrictmap M h t A.1)))
    have e':sub135 M h (B.comap t) = (sub135 M h B).sub53 (t.map (saEnd11 M h)) :=
      Subtype.ext (comapEqScalars3 M h t B.1)
    rw [e, e', M.toMSys.rel26]
/-- 构造SubsmsSub18 -/
private def smsSub18 {ι:Type} (B:M.Sub ι) (hB: ∀ s:S, ∀ x ∈ B.1, s • x ∈ B.1):(sms23 M h).Sub ι :=
  ⟨(⟨B.1.toAddSubmonoid, fun s {x} => hB s x⟩:Submodule S (ι → M.W)), B.2⟩
/-- 改写得B.sub3 f≤B -/
private theorem bBd34 {ι:Type} [Fintype ι] (f:M.toSMS.saEnd) {A:ℕ → M.Sub ι} {B:M.Sub ι}
    (hA: ∀ n, (A n).sub3 f ≤ A n) (hB:Tendsto (fun n => M.rel (A n) B+M.rel B (A n)) atTop (𝓝 0)) :
    B.sub3 f ≤ B := by
  refine M.strict (le_zero_iff.1 (ge_of_tendsto' hB fun n => (M.relBd2 _ (A n) B).trans ?_))
  rw [add_comm, ← M.toMSys.relE (B.sub3 f), M.toMSys.rel56]
  exact add_le_add le_rfl (M.toMSys.relBd B ((SMS.Sub.galConnectionSub f).le_u (hA n)))
/-- 构造StrictMap2所需见证 -/
theorem smsGtRel8 :
    StrictMap2 (MSys.srMap (sms23 M h) (fun A B => M.rel (sub135 M h A) (sub135 M h B)) (smsGtRel6 M h)) where
  strict e := M.strict e
  complete := MSys.cauchyNhds fun ι _ A hA => by
    obtain ⟨B, hB⟩ := M.complete.exLimSig (fun n => sub135 M h (A n)) hA
    refine ⟨smsSub18 M h B fun s x hx => bBd34 M (saEnd11 M h s) (fun n => ?_) hB ⟨x, hx, rfl⟩, hB⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (A n).1.smul_mem s hy
  fin := M.fin
/-- 由FMS.srMap构造smsRel -/
def smsRel:FMS.{u} S := FMS.srMap (MSys.srMap (sms23 M h) (fun A B => M.rel (sub135 M h A) (sub135 M h B))
  (smsGtRel6 M h)) (smsGtRel8 M h)
end Over
/-- AppSMul含app及hSubGt -/
structure AppSMul (M:FMS.{u} R) (N:FMS.{u} S) where
  app: ∀ (ι:Type) [Fintype ι], M.Sub ι ≃o N.Sub ι
  hSubGt: ∀ ι [Fintype ι] A, rank (app ι A) = rank A
  kroneckerMapApplyOneApplyEq: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι R) A,
    app κ (A.map t) = (app ι A).map (t.map (algebraMap R S))
  hAppE: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι R) B,
    app ι (B.comap t) = (app κ B).comap (t.map (algebraMap R S))
section Fractions
variable (M:FMS.{u} R) [Module S M.W] [IsScalarTower R S M.W] {s:S} {r q:R} (hq:IsUnit (algebraMap R S q))
  (e:s*algebraMap R S q = algebraMap R S r)
include hq e
omit [Module S M.W] [IsScalarTower R S M.W] in
/-- 改写得y=s•x↔q•y=r•x -/
private theorem iffAlgComm {V:Type u} [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V]
    {x y:V}:y = s • x ↔ q • y = r • x := by
  rw [← algebraMap_smul S q, ← algebraMap_smul S r, ← e, mul_comm, mul_smul, hq.smul_left_cancel]
/-- 构造M.toSMS.InrInl6所需见证 -/
private theorem distribMap:M.toSMS.InrInl6 (DistribSMul.toLinearMap R M.W s) := by
  refine ⟨_, (SMS.Sub.comap (Matrix.of fun _:Unit => Sum.elim (fun _:Unit => -r) fun _:Unit => q)
    (⊥ : M.Sub Unit)).2, fun x => ?_⟩
  rw [SMS.Sub.sysActIff, SMS.Sub.subIff3, DistribSMul.toLinearMap_apply, iffAlgComm hq e]
  simp [funext_iff, arEqSum, neg_add_eq_zero, @eq_comm _ (r • _)]
/-- 改写得s•x∈A.1 -/
private theorem kerSubmSysMem {ι:Type} [Fintype ι] (A:M.Sub ι) {x} (hx:x ∈ A.1):s • x ∈ A.1 := by
  classical
  have ker:SMS.Sub.comap (M := M.toSMS) (q • (1:Matrix ι ι R)) ⊥ = ⊥ := bot_unique fun y hy => by
    have := SMS.Sub.subIff3.1 (SMS.Sub.sysActIff.1 hy)
    rw [actE, arEqEval, ← algebraMap_smul S q, ← smul_zero (algebraMap R S q), hq.smul_left_cancel] at this
    exact SMS.Sub.subIff3.2 this
  have gEqInl:A.map (q • (1:Matrix ι ι R)) = A :=
    aEqB4 ((SMS.Sub.matLeS q 1 A).trans (SMS.Sub.matEqS A).le) (subInfBotEq ker A).ge
  obtain ⟨a, ha, singleIdentity⟩ := SMS.Sub.specIffTop.1 (gEqInl.ge (A.1.smul_mem r hx))
  rw [actE, arEqEval, ← iffAlgComm hq e] at singleIdentity
  exact singleIdentity ▸ ha
end Fractions
/-- 选取N满足Nonempty -/
private theorem exDistribMap (M:FMS.{u} R) [Module S M.W] [IsScalarTower R S M.W]
    (hf: ∀ s:S, ∃ r q:R, IsUnit (algebraMap R S q) ∧ s*algebraMap R S q = algebraMap R S r) :
    ∃ N:FMS.{u} S, Nonempty (AppSMul M N) := by
  choose r q hq e using hf
  have h: ∀ s:S, M.toSMS.InrInl6 (DistribSMul.toLinearMap R M.W s) := fun s => distribMap M (hq s) (e s)
  have hMat14: ∀ {ι κ:Type} [Fintype ι] (t:Matrix κ ι R) (x:ι → M.W),
      arAct M.W (t.map (algebraMap R S)) x = arAct M.W t x := fun t x => funext fun k => by simp [arEqSum]
  refine ⟨smsRel M h, ⟨⟨fun ι _ =>
    { toFun A := smsSub18 M h A fun s _ => kerSubmSysMem M (hq s) (e s) A
      invFun := sub135 M h
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl }, fun _ _ _ => rfl,
    fun t A => SMS.Sub.ext fun y => ?_, fun t A => SMS.Sub.ext fun x => ?_⟩⟩⟩
  · exact exists_congr fun x => and_congr_right' (by rw [← hMat14 t x]; rfl)
  · exact iff_of_eq (congrArg (· ∈ A.1) (hMat14 t x).symm)
/-- 选取N满足Nonempty -/
private theorem exMatAct (M:FMS.{u} R) (P:Submonoid R) [IsLocalization P S]
    (h: ∀ q ∈ P, SMS.Sub.comap (Matrix.of fun _ _:Unit => q) (⊥ : M.Sub Unit) = ⊥) :
    ∃ N:FMS.{u} S, Nonempty (AppSMul M N) := by
  have matE107: ∀ (q:R) (x:Unit → M.W), arAct M.W (Matrix.of fun _ _:Unit => q) x = fun _ => q • x () :=
    fun q x => funext fun _ => by simp [arEqSum]
  have unit: ∀ q:P, IsUnit (algebraMap R (Module.End R M.W) q) := fun q => by
    refine (Module.End.isUnit_iff _).2 ⟨(injective_iff_map_eq_zero _).2 fun w hw => ?_, fun w => ?_⟩
    · refine congrFun (SMS.Sub.subIff3.1 ((h q q.2).le (SMS.Sub.sysActIff.2 (SMS.Sub.subIff3.2 ?_) :
        (fun _:Unit => w) ∈ _))) ()
      rw [matE107]
      exact funext fun _ => hw
    · have gEqInl := aEqB4 le_top (subInfBotEq (h q q.2) ⊤).ge
      obtain ⟨x, -, ex⟩ := SMS.Sub.specIffTop.1 (gEqInl.ge (SMS.Sub.xMemSub fun _ => w))
      rw [matE107] at ex
      exact ⟨x (), congrFun ex ()⟩
  have:IsLocalizedModule P (LinearMap.id:M.W →ₗ[R] M.W) :=
    ⟨unit, fun y => ⟨(y, 1), one_smul _ y⟩, fun e => ⟨1, congrArg _ e⟩⟩
  let _:Module S M.W := IsLocalizedModule.module P LinearMap.id
  have:IsScalarTower R S M.W := IsLocalizedModule.isScalarTower_module P LinearMap.id
  refine exDistribMap M fun s => ?_
  obtain ⟨x, e⟩ := IsLocalization.surj P s
  exact ⟨x.1, x.2, IsLocalization.map_units S x.2, e⟩
/-- 选取N满足Nonempty -/
private theorem exKillSubmSys (M:FMS.{u} R) (q:R) (hs:Function.Surjective (algebraMap R S))
    (hk: ∀ r, algebraMap R S r = 0 → q ∣ r)
    (h:SMS.Sub.map (Matrix.of fun _ _:Unit => q) (⊤ : M.Sub Unit) = ⊥) :
    ∃ N:FMS.{u} S, Nonempty (AppSMul M N) := by
  have kill: ∀ w:M.W, q • w = 0 := fun w => by
    simpa [arEqSum] using congrFun (SMS.Sub.subIff3.1 (h.le ⟨fun _ => w, trivial, rfl⟩)) ()
  have ker:RingHom.ker (algebraMap R S) ≤ RingHom.ker (algebraMap R (Module.End R M.W)) := fun r hr => by
    obtain ⟨c, rfl⟩ := hk r hr
    exact LinearMap.ext fun w => (mul_smul q c w).trans (kill _)
  let ψ:S →+* Module.End R M.W := (algebraMap R S).liftOfSurjective hs ⟨_, ker⟩
  have hψ: ∀ r, ψ (algebraMap R S r) = algebraMap R _ r := (algebraMap R S).liftOfSurjective_comp_apply hs ⟨_, ker⟩
  let _:Module S M.W := Module.compHom M.W ψ
  have:IsScalarTower R S M.W := ⟨fun r s w => by
    change ψ (r • s) w = r • ψ s w
    rw [Algebra.smul_def, map_mul, hψ]
    rfl⟩
  refine exDistribMap M fun s => ?_
  obtain ⟨r, rfl⟩ := hs s
  exact ⟨r, 1, by simp, by simp⟩
/-- 选取N满足Nonempty -/
theorem exNonZeroNeZero (M:FMS.{u} ℤ)
    (h: ∀ n:ℤ, n ≠ 0 → SMS.Sub.comap (Matrix.of fun _ _:Unit => n) (⊥ : M.Sub Unit) = ⊥) :
    ∃ N:FMS.{u} ℚ, Nonempty (AppSMul M N) :=
  exMatAct M (nonZeroDivisors ℤ) fun q hq => h q (nonZeroDivisors.ne_zero hq)
/-- 选取N满足Nonempty -/
theorem exZMod2 (M:FMS.{u} ℤ) (n:ℕ)
    (h:SMS.Sub.map (Matrix.of fun _ _:Unit => (n:ℤ)) (⊤ : M.Sub Unit) = ⊥) :
    ∃ N:FMS.{u} (ZMod n), Nonempty (AppSMul M N) :=
  exKillSubmSys M n (ZMod.ringHom_surjective _) (fun r hr => (ZMod.intCast_zmod_eq_zero_iff_dvd r n).1 hr) h
end FMS
end APF
end
end

/- P.M31633 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.MapIffInf
universe u
open SMS SMS.Sub
variable {R:Type} [CommRing R] {M:SMS.{u} R} {ι ι' κ J:Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype J]
open Classical in
/-- 通过kroneckerMap构造suppLeCard -/
abbrev suppLeCard (κ:Type) (t:Matrix ι' ι R):Matrix (ι' × κ) (ι × κ) R :=
  Matrix.kroneckerMap (· * ·) t (1:Matrix κ κ R)
omit [Fintype ι'] in
/-- 逐点求arAct的值 -/
theorem arAct65 (t:Matrix ι' ι R) (x:ι × κ → M.W) :
    arAct M.W (suppLeCard κ t) x = fun p => arAct M.W t (fun i => x (i, p.2)) p.1 := by
  classical
  funext p
  simp [arEqSum, Fintype.sum_prod_type, Matrix.one_apply]
/-- 逐点，把映射化为Sub.pi -/
theorem sub59 (t:Matrix ι' ι R) (Y:J → M.Sub ι) :
    (Sub.pi Y).map (suppLeCard J t) = Sub.pi fun j => (Y j).map t := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact smsIff.2 fun j => ⟨_, smsIff.1 hx j, by rw [arAct65]⟩
  · choose x hx e using fun j => specIffTop.1 (smsIff.1 hy j)
    refine ⟨fun p => x p.2 p.1, smsIff.2 hx, ?_⟩
    rw [arAct65]
    exact funext fun p => congrFun (e p.2) p.1
/-- 用外延性，把逆像化为Sub.pi -/
theorem sub120 (t:Matrix ι' ι R) (Y:J → M.Sub ι') :
    (Sub.pi Y).comap (suppLeCard J t) = Sub.pi fun j => (Y j).comap t :=
  Sub.ext fun x => by simp only [sysActIff, smsIff, arAct65]
/-- 用A.mvPIffEval ι控制B.mvPIffEval -/
theorem subIffLe {A B:M.Sub κ} (h:B ≤ A):B.mvPIffEval ι ≤ A.mvPIffEval ι :=
  fun _ hx => subIff7.2 fun i => h (subIff7.1 hx i)
/-- 用外延性，把U.pow化为直和 -/
theorem dirSubmodules2 (U:M.Sub Unit):U.pow (ι ⊕ κ) = (U.pow ι).directSum (U.pow κ) :=
  Sub.ext fun x => by simp only [evalSm3, dirIffInl, Sum.forall]
omit [Fintype ι] in
/-- 改写得selA R e*selA R e.symm=1 -/
theorem selEqOne2 [DecidableEq ι] (e:ι ≃ κ):selA R e*selA R e.symm = 1 := by
  rw [selE, e.symm_comp_self, one6]
/-- 把逆像化为映射 -/
theorem comapEqSel (e:ι ≃ κ) (A:M.Sub ι):A.comap (selA R e) = A.map (selA R e.symm) := by
  classical
  exact (comapSmE (selEqOne2 e.symm) (selEqOne2 e) A).symm
/-- 把逆像化为A -/
theorem comapEqA3 (e:ι ≃ κ) (A:M.Sub ι):(A.comap (selA R e)).comap (selA R e.symm) = A := by
  classical rw [comapEqV, selEqOne2, comapIffVal4]
/-- 化简证A.comap的等价判据 -/
theorem comapSmIff6 (e:ι ≃ κ) {A B:M.Sub ι}:A.comap (selA R e) ≤ B.comap (selA R e) ↔ A ≤ B :=
  ⟨fun h => by simpa only [comapEqA3] using monotoneSetoid (selA R e.symm) h, monotoneSetoid _⟩
/-- 由A和B构造suppAlg -/
def suppAlg (e:ι ≃ κ):M.Sub ι ≃o M.Sub κ where
  toFun A := A.comap (selA R e)
  invFun B := B.comap (selA R e.symm)
  left_inv := comapEqA3 e
  right_inv := comapEqA3 e.symm
  map_rel_iff' := comapSmIff6 e
/-- 属于(suppAlg e A).1的判据 -/
theorem iffSub5 {e:ι ≃ κ} {A:M.Sub ι} {x}:x ∈ (suppAlg e A).1 ↔ (fun i => x (e i)) ∈ A.1 := comapSmIff2
/-- 子模系中属于suppAlg的判据 -/
theorem iffSub4 {e:ι ≃ κ} {A:M.Sub κ} {x}:x ∈ ((suppAlg e).symm A).1 ↔ (fun i => x (e.symm i)) ∈ A.1 :=
  comapSmIff2
/-- 将rel值化为N.rel A B -/
theorem rel57 (N:MSys.{u} R) (e:ι ≃ κ) (A B:N.toSMS.Sub ι):N.rel (suppAlg e A) (suppAlg e B) = N.rel A B := by
  classical
  change N.rel (A.comap (selA R e)) (B.comap (selA R e)) = _
  rw [comapEqSel, comapEqSel, N.rel10 (selEqOne2 e)]
/-- 由suppAlg构造up -/
def up (ι:Type) [Fintype ι]:M.Sub ι ≃o M.Sub (ι × Unit) := suppAlg (Equiv.prodPUnit ι).symm
/-- 用A.1刻画x∈(up ι A).1 -/
theorem mvPIffEven {A:M.Sub ι} {x}:x ∈ (up ι A).1 ↔ (fun i => x (i, ())) ∈ A.1 := iffSub5
/-- 用外延性，把up ι A化为Sub.pi -/
theorem subE160 (A:M.Sub ι):up ι A = Sub.pi fun _:Unit => A :=
  Sub.ext fun _ => mvPIffEven.trans ⟨fun h => smsIff.2 fun _ => h, fun h => smsIff.1 h ()⟩
/-- 把up化为U.mvPIffEval -/
theorem powLeAdd3 (U:M.Sub Unit):up ι (U.pow ι) = U.mvPIffEval ι :=
  Sub.ext fun _ => mvPIffEven.trans (evalSm3.trans subIff7.symm)
/-- 把up化为映射 -/
theorem mapMat4 (t:Matrix ι' ι R) (A:M.Sub ι):up ι' (A.map t) = (up ι A).map (suppLeCard Unit t) := by
  rw [subE160, subE160, sub59]
/-- 把up化为逆像 -/
theorem comapSm17 (t:Matrix ι' ι R) (A:M.Sub ι'):up ι (A.comap t) = (up ι' A).comap (suppLeCard Unit t) := by
  rw [subE160, subE160, sub120]
/-- 将rel值化为N.rel A B -/
theorem rel16 (N:MSys.{u} R) (A B:N.toSMS.Sub ι):N.rel (up ι A) (up ι B) = N.rel A B := rel57 N _ A B
/-- 由suppAlg构造detCol -/
def detCol (Y:J → M.Sub ι):M.Sub (ι × Unit × J) := suppAlg ((Equiv.refl ι).prodCongr (Equiv.punitProd J).symm) (Sub.pi Y)
/-- 用量化式刻画x∈(detCol Y).1 -/
theorem iffIffSubSub {Y:J → M.Sub ι} {x}:x ∈ (detCol Y).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (Y j).1 := iffSub5.trans smsIff
/-- 比较detCol在Y和Z处 -/
theorem monotoneSubLe {Y Z:J → M.Sub ι} (h: ∀ j, Y j ≤ Z j):detCol Y ≤ detCol Z := (suppAlg _).monotone (subBd5 h)
/-- 把detCol化为mvPIffEval -/
theorem subE65 (U:J → M.Sub Unit):(detCol fun j => (U j).pow ι) = (Sub.pi U).mvPIffEval ι :=
  Sub.ext fun x => by
    simp only [iffIffSubSub, evalSm3, subIff7, smsIff]
    exact forall_comm
/-- 将N.rel展开为求和 -/
theorem rel45 (N:MSys.{u} R) (Y Z:J → N.toSMS.Sub ι):N.rel (detCol Y) (detCol Z) = ∑ j, N.rel (Y j) (Z j) := by
  rw [detCol, detCol, rel57, N.rel12]
/-- 用detCol控制映射 -/
theorem subLe (t:Matrix ι' ι R) (Y:J → M.Sub ι) :
    (detCol Y).map (suppLeCard (Unit × J) t) ≤ detCol fun j => (Y j).map t := by
  rintro _ ⟨x, hx, rfl⟩
  exact iffIffSubSub.2 fun j => ⟨_, iffIffSubSub.1 hx j, by rw [arAct65]⟩
/-- 用并控制映射 -/
theorem subSupLeSupLe (t:Matrix ι' ι R) (S:M.Sub ι) (a b:M.Sub Unit) :
    (S ⊓ a.pow ι ⊔ b.pow ι).map t ≤ S.map t ⊓ a.pow ι' ⊔ b.pow ι' := by
  rw [Sub.subSubmodules]
  exact sup_le_sup ((leInfInfLeLeftLe t _ _).trans (inf_le_inf_left _ (arMemLe t a))) (arMemLe t b)
/-- 用交与并展开directSum -/
theorem dirSubmodules8 (S:M.Sub ι) (T:M.Sub κ) (a b:M.Sub Unit):S.directSum T ⊓ a.pow _ ⊔ b.pow _ =
    (S ⊓ a.pow ι ⊔ b.pow ι).directSum (T ⊓ a.pow κ ⊔ b.pow κ) := by
  rw [dirSubmodules2, dirSubmodules2, dirSubmodules3, dirSubmodules5]
/-- 把实数值化为差 -/
theorem relEqSub3 {N:FMS.{u} R} (S:N.Sub ι) {a b:N.Sub ι} (h:b ≤ a) :
    (N.rel (S ⊓ a ⊔ b) b).toReal = FMS.rank (S ⊓ a)-FMS.rank (S ⊓ b) := by
  rw [N.relE, ← N.rel_inf, FMS.relEqSub inf_le_left, inf_assoc, inf_eq_right.2 h]
section Matrix2g
variable {A B:M.Sub κ} {hBA:B ≤ A}
/-- 改写得sub58 S≤A.mvPIffEval ι -/
theorem leTopSubLe (S:(SMS.sNeMass A B hBA).Sub ι):sub58 S ≤ A.mvPIffEval ι := by
  rw [← subE24 (hBA := hBA)]; exact iffSmIffSub.2 le_top
/-- 改写得B.mvPIffEval ι≤sub58 S -/
theorem subBotLeLe (S:(SMS.sNeMass A B hBA).Sub ι):B.mvPIffEval ι ≤ sub58 S := by
  rw [← subE27 (hBA := hBA)]; exact iffSmIffSub.2 bot_le
/-- 改写得sub58 (sub67 hBA X)=X -/
theorem xE36 {X:M.Sub (ι × κ)} (h₁:B.mvPIffEval ι ≤ X) (h₂:X ≤ A.mvPIffEval ι) :
    sub58 (sub67 hBA X) = X := by rw [exSubInjEq, inf_eq_left.2 h₂, sup_eq_left.2 h₁]
/-- 子模系中属于sub58的判据 -/
theorem dirIffInl2 {S:(SMS.sNeMass A B hBA).Sub ι} {T:(SMS.sNeMass A B hBA).Sub ι'} {x} :
    x ∈ (sub58 (S.directSum T)).1 ↔
      (fun p => x (.inl p.1, p.2)) ∈ (sub58 S).1 ∧ (fun p => x (.inr p.1, p.2)) ∈ (sub58 T).1 :=
  ⟨fun ⟨h, l, r⟩ => ⟨⟨fun i => h (.inl i), l⟩, fun i => h (.inr i), r⟩,
    fun ⟨⟨h, l⟩, h', r⟩ => ⟨Sum.rec h h', l, r⟩⟩
end Matrix2g
/-- 用交与并展开sub58 -/
theorem orderSupEq {a b:M.Sub Unit} (h:b ≤ a) (S:M.Sub ι) :
    sub58 (sub67 h (up ι S)) = up ι (S ⊓ a.pow ι ⊔ b.pow ι) := by
  rw [exSubInjEq, OrderIso.map_sup, OrderIso.map_inf, powLeAdd3, powLeAdd3]
end APF.MapIffInf
end
end

/- P.M29268 -/
section
open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.MapIffInf
universe u
open SMS SMS.Sub
variable {R:Type} [CommRing R]
/-- 验证积满足SMSMap2 -/
theorem relGt2 (M:MSys.{u} R) (c:ℝ≥0):SMSMap2 M.toSMS fun A B => c*M.rel A B where
  relEqZero h := by rw [M.rel_eq_zero_of_le h, mul_zero]
  hRelE A B := by rw [M.rel_inf]
  rel_add h h' := by rw [M.rel_add h h', mul_add]
  rel_map t A B := by rw [M.rel_map]
/-- 化简得(⨆ n,f n)≠∞ -/
private theorem eNNRealMulISupNe_2 {c:ℝ≥0} (hc:c ≠ 0) {f:ℕ → ℝ≥0∞} (h:(⨆ n, c*f n) ≠ ∞) :
    (⨆ n, f n) ≠ ∞ := fun e => h (by rw [← ENNReal.mul_iSup, e, ENNReal.mul_top (by simpa using hc)])
/-- 化简证极限为零 -/
private theorem tendstoGtTop100 (c:ℝ≥0) {f:ℕ → ℝ≥0∞} (h:Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => c*f n) atTop (𝓝 0) := by
  simpa using ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.coe_ne_top (r := c)))
/-- 构造StrictMap2所需见证 -/
theorem relGt3 (M:FMS.{u} R) (c:ℝ≥0) (hc:c ≠ 0) (h) :
    StrictMap2 (MSys.srMap M.toSMS (fun A B => c*M.rel A B) h) where
  strict e := M.strict ((mul_eq_zero.1 e).resolve_left (by simpa using hc))
  complete :=
    { up A hA hb := by
        obtain ⟨B, h₀, lim⟩ := M.complete.up A hA (eNNRealMulISupNe_2 hc hb)
        exact ⟨B, fun n => mul_eq_zero_of_right _ (h₀ n), tendstoGtTop100 c lim⟩
      down A hA hb := by
        obtain ⟨B, h₀, lim⟩ := M.complete.down A hA (eNNRealMulISupNe_2 hc hb)
        exact ⟨B, fun n => mul_eq_zero_of_right _ (h₀ n), tendstoGtTop100 c lim⟩ }
  fin := ENNReal.mul_ne_top ENNReal.coe_ne_top M.fin
section Matrix2g
variable {κ:Type} [Fintype κ]
/-- 改写验证SMSMap2 -/
theorem smsGtRel3 (M:MSys.{u} R) (A B:M.toSMS.Sub κ) (hBA:B ≤ A) :
    SMSMap2 (SMS.sNeMass A B hBA) fun S T => M.rel (sub58 S) (sub58 T) where
  relEqZero h := M.rel_eq_zero_of_le (iffSmIffSub.2 h)
  hRelE S T := by rw [subtypeSmEq2, M.rel_inf]
  rel_add h h' := M.rel_add (iffSmIffSub.2 h) (iffSmIffSub.2 h')
  rel_map t S T := by
    rw [subtypeSmEq3, mat187, comapSm22, sup_assoc, sup_eq_right.2 (subBotLeLe T), M.rel_map]
    refine M.rel3 ?_
    rw [inf_comm (Sub.comap _ _), ← inf_assoc, inf_eq_left.2 (leTopSubLe S)]
/-- 构造StrictMap2所需见证 -/
theorem smsGtRel4 (M:CMS.{u} R) (A B:M.toSMS.Sub κ) (hBA:B ≤ A) (h:M.rel A B ≠ ∞) (h') :
    StrictMap2 (MSys.srMap (SMS.sNeMass A B hBA) (fun S T => M.rel (sub58 S) (sub58 T)) h') where
  strict e := iffSmIffSub.1 (M.strict e)
  complete :=
    { up S hS hb := by
        obtain ⟨X, h₀, lim⟩ := M.complete.up (fun n => sub58 (S n)) (fun _ _ l => iffSmIffSub.2 (hS l)) hb
        have low:B.mvPIffEval _ ≤ X := (subBotLeLe (S 0)).trans (M.strict (h₀ 0))
        have high:X ≤ A.mvPIffEval _ := M.strict <| le_zero_iff.1 <|
          ge_of_tendsto' lim fun n => M.relBd X (leTopSubLe (S n))
        refine ⟨sub67 hBA X, ?_⟩
        change (∀ n, M.rel _ (sub58 _) = 0) ∧ Tendsto (fun n => M.rel (sub58 _) _) _ _
        rw [xE36 low high]
        exact ⟨h₀, lim⟩
      down S hS hb := by
        obtain ⟨X, h₀, lim⟩ := M.complete.down (fun n => sub58 (S n)) (fun _ _ l => iffSmIffSub.2 (hS l)) hb
        have high:X ≤ A.mvPIffEval _ := (M.strict (h₀ 0)).trans (leTopSubLe (S 0))
        have low:B.mvPIffEval _ ≤ X := M.strict <| le_zero_iff.1 <|
          ge_of_tendsto' lim fun n => M.relBd3 (subBotLeLe (S n)) X
        refine ⟨sub67 hBA X, ?_⟩
        change (∀ n, M.rel (sub58 _) _ = 0) ∧ Tendsto (fun n => M.rel _ (sub58 _)) _ _
        rw [xE36 low high]
        exact ⟨h₀, lim⟩ }
  fin := by
    change M.rel (sub58 _) (sub58 _) ≠ ∞
    rw [subE24, subE27, M.relEqCard2]
    simpa using h
end Matrix2g
section Pi
variable {J:Type} {ι κ:Type} [Fintype ι] [Fintype κ]
section Comp
variable {N:J → SMS.{u} R}
/-- 由toFun和invFun构造subSubmSys2 -/
def subSubmSys2 (N:J → SMS.{u} R) (ι:Type) [Fintype ι]:(∀ j, (N j).Sub ι) ≃o (SMS.prodSubms N).Sub ι where
  toFun := prodSubmsSub
  invFun := sub52
  left_inv := sE10
  right_inv := aE11
  map_rel_iff' := iffSubIffSub
/-- 比较sub52在A和B处 -/
theorem monotoneSubmSysLe {A B:(SMS.prodSubms N).Sub ι} (h:A ≤ B) (j:J):sub52 A j ≤ sub52 B j :=
  (subSubmSys2 N ι).symm.monotone h j
/-- 证明sub52保持交 -/
theorem mapInfSubmSysEq (A B:(SMS.prodSubms N).Sub ι) (j:J):sub52 (A ⊓ B) j = sub52 A j ⊓ sub52 B j :=
  congrFun ((subSubmSys2 N ι).symm.map_inf A B) j
/-- 证明sub52保持并 -/
theorem mapSupMatEq (A B:(SMS.prodSubms N).Sub ι) (j:J):sub52 (A ⊔ B) j = sub52 A j ⊔ sub52 B j :=
  congrFun ((subSubmSys2 N ι).symm.map_sup A B) j
/-- 把sub52化为映射 -/
theorem convMatEq (t:Matrix κ ι R) (A:(SMS.prodSubms N).Sub ι) (j:J):sub52 (A.map t) j = (sub52 A j).map t := by
  conv_lhs => rw [← aE11 A, ← subTheoreGt, sE10]
/-- 把sub52化为逆像 -/
theorem comapSm63 (t:Matrix κ ι R) (A:(SMS.prodSubms N).Sub κ) (j:J) :
    sub52 (A.comap t) j = (sub52 A j).comap t := by
  conv_lhs => rw [← aE11 A, ← comapSm9, sE10]
end Comp
variable [Fintype J]
/-- 用sum_congr推出SMSMap2 -/
theorem smsGtRel (M:J → FMS.{u} R):SMSMap2 (SMS.prodSubms fun j => (M j).toSMS)
    fun A B => ∑ j, (M j).rel (sub52 A j) (sub52 B j) where
  relEqZero h := Finset.sum_eq_zero fun j _ => (M j).rel_eq_zero_of_le (monotoneSubmSysLe h j)
  hRelE A B := by simp only [mapInfSubmSysEq, MSys.rel_inf]
  rel_add h h' := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (M j).rel_add (monotoneSubmSysLe h j) (monotoneSubmSysLe h' j)
  rel_map t A B := by simp only [mapSupMatEq, convMatEq, comapSm63, MSys.rel_map]
/-- 推出(⨆ n,f n j)≠∞ -/
private theorem neTopLeNeTopSupMonoNe {f:ℕ → J → ℝ≥0∞} (h:(⨆ n, ∑ j, f n j) ≠ ∞) (j:J):(⨆ n, f n j) ≠ ∞ :=
  ne_top_of_le_ne_top h (iSup_mono fun _ => Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j))
/-- 证明和式的收敛性 -/
private theorem tendstoGtTop99 {f:ℕ → J → ℝ≥0∞} (h: ∀ j, Tendsto (fun n => f n j) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ j, f n j) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum Finset.univ fun j _ => h j
/-- 用sum_eq_zero推出StrictMap2 -/
theorem smsGtRel2 (M:J → FMS.{u} R) (h):StrictMap2 (MSys.srMap (SMS.prodSubms fun j => (M j).toSMS)
    (fun A B => ∑ j, (M j).rel (sub52 A j) (sub52 B j)) h) where
  strict {_ _ A B} e := (subSubmSys2 _ _).symm.le_iff_le.1 fun j =>
    (M j).strict (Finset.sum_eq_zero_iff.1 e j (Finset.mem_univ j))
  complete :=
    { up A hA hb := by
        choose B h₀ lim using fun j => (M j).complete.up (fun n => sub52 (A n) j)
          (fun _ _ l => monotoneSubmSysLe (hA l) j) (neTopLeNeTopSupMonoNe hb j)
        refine ⟨prodSubmsSub B, fun n => ?_, ?_⟩
        · exact Finset.sum_eq_zero fun j _ => by rw [sE10, h₀]
        · exact tendstoGtTop99 fun j => by simpa only [sE10] using lim j
      down A hA hb := by
        choose B h₀ lim using fun j => (M j).complete.down (fun n => sub52 (A n) j)
          (fun _ _ l => monotoneSubmSysLe (hA l) j) (neTopLeNeTopSupMonoNe hb j)
        refine ⟨prodSubmsSub B, fun n => ?_, ?_⟩
        · exact Finset.sum_eq_zero fun j _ => by rw [sE10, h₀]
        · exact tendstoGtTop99 fun j => by simpa only [sE10] using lim j }
  fin := ENNReal.sum_ne_top.2 fun j _ => FMS.relNe _ _
end Pi
end APF.MapIffInf
end
end

/- P.M24813 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace FMS
variable {R:Type} [CommRing R]
/-- 验证积满足SMSMap2 -/
theorem relGt2 (M:FMS.{u} R) (c:ℝ≥0):SMSMap2 M.toSMS fun A B => c*M.rel A B :=
  MapIffInf.relGt2 M.toMSys c
/-- 验证子模系的StrictMap2 -/
theorem relGt3 (M:FMS.{u} R) (c:ℝ≥0) (hc:c ≠ 0) :
    StrictMap2 (MSys.srMap M.toSMS (fun A B => c*M.rel A B) (relGt2 M c)) :=
  MapIffInf.relGt3 M c hc _
/-- 由FMS.srMap构造tendstoNe -/
def tendstoNe (M:FMS.{u} R) (c:ℝ≥0) (hc:c ≠ 0):FMS.{u} R :=
  FMS.srMap (MSys.srMap M.toSMS (fun A B => c*M.rel A B) (relGt2 M c)) (relGt3 M c hc)
/-- 将rank值化为c*rank S -/
theorem tendstoNeReal (M:FMS.{u} R) (c:ℝ≥0) (hc:c ≠ 0) {ι:Type} [Fintype ι] (S:M.Sub ι) :
    rank (M := M.tendstoNe c hc) S = c*rank S := ENNReal.toReal_mul
end FMS
namespace CMS
variable {R:Type} [CommRing R] (M:CMS.{u} R) {κ:Type} [Fintype κ] (A B:M.toSMS.Sub κ) (hBA:B ≤ A)
/-- 验证子模系的SMSMap2 -/
theorem smsGtRel3:SMSMap2 (SMS.sNeMass A B hBA) fun S T =>
    M.rel (⟨SMS.sm129 A B S.1, S.2⟩:M.toSMS.Sub (_ × κ)) ⟨SMS.sm129 A B T.1, T.2⟩ :=
  MapIffInf.smsGtRel3 M.toMSys A B hBA
/-- 验证子模系的StrictMap2 -/
theorem smsGtRel4 (h:M.rel A B ≠ ∞):StrictMap2 (MSys.srMap (SMS.sNeMass A B hBA) (fun S T =>
    M.rel (⟨SMS.sm129 A B S.1, S.2⟩:M.toSMS.Sub (_ × κ)) ⟨SMS.sm129 A B T.1, T.2⟩) (smsGtRel3 M A B hBA)) :=
  MapIffInf.smsGtRel4 M A B hBA h _
/-- 由FMS.srMap构造sNeMass -/
def sNeMass (h:M.rel A B ≠ ∞):FMS.{u} R := FMS.srMap (MSys.srMap (SMS.sNeMass A B hBA) (fun S T =>
    M.rel (⟨SMS.sm129 A B S.1, S.2⟩:M.toSMS.Sub (_ × κ)) ⟨SMS.sm129 A B T.1, T.2⟩) (smsGtRel3 M A B hBA))
  (smsGtRel4 M A B hBA h)
variable {M A B hBA} {h:M.rel A B ≠ ∞} {ι ι':Type} [Fintype ι] [Fintype ι']
/-- 取值为SMS.sub58 (hBA:=hBA) S -/
def lift (S:(M.sNeMass A B hBA h).Sub ι):M.toSMS.Sub (ι × κ) := SMS.sub58 (hBA := hBA) S
/-- 取rkBd为SMS.sub67 hBA X -/
def rkBd (hBA:B ≤ A) (h:M.rel A B ≠ ∞) (X:M.toSMS.Sub (ι × κ)):(M.sNeMass A B hBA h).Sub ι := SMS.sub67 hBA X
/-- 按定义，将rel写作M.rel值 -/
theorem rel23 (S T:(M.sNeMass A B hBA h).Sub ι):(M.sNeMass A B hBA h).rel S T = M.rel (lift S) (lift T) := rfl
/-- 推出lift S≤lift T↔S≤T -/
theorem liftIff {S T:(M.sNeMass A B hBA h).Sub ι}:lift S ≤ lift T ↔ S ≤ T := SMS.iffSmIffSub
/-- 双向比较证提升为单射 -/
theorem injGtCommute:Function.Injective (lift:(M.sNeMass A B hBA h).Sub ι → _) :=
  fun _ _ e => le_antisymm (liftIff.1 e.le) (liftIff.1 e.ge)
/-- 证明lift保持交 -/
theorem infEqRk (S T:(M.sNeMass A B hBA h).Sub ι):lift (S ⊓ T) = lift S ⊓ lift T := SMS.subtypeSmEq2 S T
/-- 证明lift保持并 -/
theorem lift3 (S T:(M.sNeMass A B hBA h).Sub ι):lift (S ⊔ T) = lift S ⊔ lift T := SMS.subtypeSmEq3 S T
/-- 将lift的顶元值化为mvPIffEval -/
theorem liftEqCastSucc:lift (⊤ : (M.sNeMass A B hBA h).Sub ι) = A.mvPIffEval ι := SMS.subE24
/-- 将lift的底元值化为mvPIffEval -/
theorem liftEqSucc:lift (⊥ : (M.sNeMass A B hBA h).Sub ι) = B.mvPIffEval ι := SMS.subE27
open Classical in
/-- 将lift化为并 -/
theorem liftIdL (t:Matrix ι' ι R) (S:(M.sNeMass A B hBA h).Sub ι):lift (S.map t:(M.sNeMass A B hBA h).Sub ι') =
    (lift S).map (Matrix.kroneckerMap (· * ·) t (1:Matrix κ κ R)) ⊔ B.mvPIffEval ι' := SMS.mat187 t S
open Classical in
/-- 将lift化为交 -/
theorem lift6 (t:Matrix ι' ι R) (S:(M.sNeMass A B hBA h).Sub ι'):lift (S.comap t:(M.sNeMass A B hBA h).Sub ι) =
    (lift S).comap (Matrix.kroneckerMap (· * ·) t (1:Matrix κ κ R)) ⊓ A.mvPIffEval ι := SMS.comapSm22 t S
/-- 用交与并展开lift -/
theorem liftE4 (X:M.toSMS.Sub (ι × κ)):lift (rkBd hBA h X) = X ⊓ A.mvPIffEval ι ⊔ B.mvPIffEval ι := SMS.exSubInjEq X
/-- 比较rkBd在X和Y处 -/
theorem rkBdBd3 {X Y:M.toSMS.Sub (ι × κ)} (l:X ≤ Y):rkBd hBA h X ≤ rkBd hBA h Y := SMS.supLeSupRightInfLeInfRightLe l
/-- 把FMS.rank S化为实数值 -/
theorem rel19 (S:(M.sNeMass A B hBA h).Sub ι):FMS.rank S = (M.rel (lift S) (B.mvPIffEval ι)).toReal := by
  rw [FMS.rank, rel23, liftEqSucc]
end CMS
namespace FMS
variable {R:Type} [CommRing R] (M:FMS.{u} R)
/-- AntiD含n及c -/
structure AntiD where
  n:ℕ
  c:Fin (n+1) → M.Sub Unit
  anti:Antitone c
  first:c 0 = ⊤
  last:c (Fin.last n) = ⊥
variable {M}
/-- 比较pi第6参数的影响 -/
theorem AntiD.smsBd (C:M.AntiD):(SMS.Sub.pi fun j:Fin C.n => C.c j.succ) ≤
    SMS.Sub.pi fun j:Fin C.n => C.c j.castSucc := SMS.Sub.subBd5 fun j => C.anti j.castSucc_le_succ
/-- 通过sNeMass构造grA -/
def AntiD.grA (C:M.AntiD):FMS.{u} R :=
  M.toCMS.sNeMass (SMS.Sub.pi fun j:Fin C.n => C.c j.castSucc) (SMS.Sub.pi fun j:Fin C.n => C.c j.succ) C.smsBd
    (relNe _ _)
/-- 用并定义msLeVolume -/
private def AntiD.msLeVolume (C:M.AntiD) {ι:Type} [Fintype ι] (S:M.Sub ι):M.Sub (ι × Unit × Fin C.n) :=
  MapIffInf.detCol fun j => S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι
/-- 将lift值化为C.msLeVolume S -/
private theorem AntiD.liftE19 (C:M.AntiD) {ι:Type} [Fintype ι] (S:M.Sub ι) :
    CMS.lift (CMS.rkBd C.smsBd (relNe _ _) (C.msLeVolume S)) = C.msLeVolume S := by
  refine MapIffInf.xE36 ?_ ?_ <;> rw [← MapIffInf.subE65] <;> refine MapIffInf.monotoneSubLe fun j => ?_
  · exact le_sup_right
  · exact sup_le inf_le_right (SMS.Sub.spanBd2 (C.anti j.castSucc_le_succ))
/-- 把实数值化为rank S -/
private theorem AntiD.rel87 (C:M.AntiD) {ι:Type} [Fintype ι] (S:M.Sub ι) :
    (M.rel (C.msLeVolume S) ((SMS.Sub.pi fun j:Fin C.n => C.c j.succ).mvPIffEval ι)).toReal = rank S := by
  have iteratedPreimage := fun j:Fin C.n => MapIffInf.relEqSub3 S (SMS.Sub.spanBd2 (ι := ι) (C.anti j.castSucc_le_succ))
  have h₁ := Fin.sum_univ_castSucc fun j => rank (S ⊓ (C.c j).pow ι)
  have h₂ := Fin.sum_univ_succ fun j => rank (S ⊓ (C.c j).pow ι)
  rw [C.last, SMS.Sub.subEqBot8, inf_bot_eq, rank_bot] at h₁
  rw [C.first, SMS.Sub.subEqTop3, inf_top_eq] at h₂
  rw [← MapIffInf.subE65, msLeVolume, MapIffInf.rel45, ENNReal.toReal_sum fun _ _ => relNe _ _]
  simp only [iteratedPreimage, Finset.sum_sub_distrib]
  linarith
/-- 逐点证使val (f S)与val S相等 -/
theorem AntiD.smsIff2 (C:M.AntiD) (ι:Type) [Fintype ι]: ∃ f:M.Sub ι →o C.grA.Sub ι,
    (∀ S, val (f S) = val S) ∧ f ⊤ = ⊤ ∧ ∀ S (x:ι × Unit × Fin C.n → M.W),
      x ∈ SMS.sm129 _ _ (f S).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈
        (S ⊓ SMS.Sub.pow ι (C.c j.castSucc) ⊔ SMS.Sub.pow ι (C.c j.succ)).1 := by
  refine ⟨⟨fun S => CMS.rkBd C.smsBd (relNe _ _) (C.msLeVolume S), fun S T h => CMS.rkBdBd3 <|
    MapIffInf.monotoneSubLe fun j => sup_le_sup_right (inf_le_inf_right _ h) _⟩, fun S => ?_, ?_, fun S x => ?_⟩
  · exact (CMS.rel19 _).trans ((congrArg (fun X => (M.rel X _).toReal) (C.liftE19 S)).trans (C.rel87 S))
  · refine CMS.injGtCommute ((C.liftE19 ⊤).trans (Eq.trans ?_ CMS.liftEqCastSucc.symm))
    rw [← MapIffInf.subE65]
    exact congrArg MapIffInf.detCol (funext fun j => by
      rw [top_inf_eq, sup_eq_left.2 (SMS.Sub.spanBd2 (C.anti j.castSucc_le_succ))])
  · exact (congrArg (x ∈ ·.1) (C.liftE19 S)).to_iff.trans MapIffInf.iffIffSubSub
/-- 取值为(C.smsIff2 ι).choose -/
def AntiD.sub32 (C:M.AntiD) (ι:Type) [Fintype ι]:M.Sub ι →o C.grA.Sub ι := (C.smsIff2 ι).choose
/-- 由L2F.mapRank构造stepH4 -/
def AntiD.stepH4 (C:M.AntiD) (x:M.F):C.grA.F :=
  L2F.mapRank (C.sub32 Unit) (C.smsIff2 Unit).choose_spec.1 (C.smsIff2 Unit).choose_spec.2.1 x
/-- 用SMS.Sub.pow刻画x -/
theorem AntiD.liftIffSubmSys (C:M.AntiD) {ι:Type} [Fintype ι] (S:M.Sub ι) (x:ι × Unit × Fin C.n → M.W) :
    x ∈ (CMS.lift (C.sub32 ι S)).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈
      (S ⊓ SMS.Sub.pow ι (C.c j.castSucc) ⊔ SMS.Sub.pow ι (C.c j.succ)).1 := (C.smsIff2 ι).choose_spec.2.2 S x
/-- 将lift值化为C.msLeVolume S -/
private theorem AntiD.lift12 (C:M.AntiD) {ι:Type} [Fintype ι] (S:M.Sub ι) :
    CMS.lift (C.sub32 ι S) = C.msLeVolume S := SMS.Sub.ext fun x => (C.liftIffSubmSys S x).trans MapIffInf.iffIffSubSub.symm
/-- 用C.sub32控制映射 -/
theorem AntiD.liftIffLiftLe (C:M.AntiD) {ι κ:Type} [Fintype ι] [Fintype κ] (t:Matrix κ ι R) (A:M.Sub ι) :
    (C.sub32 ι A).map t ≤ C.sub32 κ (A.map t) := by
  refine CMS.liftIff.1 ((CMS.liftIdL t _).trans_le (sup_le ?_ (MapIffInf.subBotLeLe _)))
  rw [C.lift12, C.lift12]
  exact (MapIffInf.subLe t _).trans (MapIffInf.monotoneSubLe fun j => MapIffInf.subSupLeSupLe t A _ _)
/-- 用逆像控制C.sub32 -/
theorem AntiD.comapSmBd4 (C:M.AntiD) {ι κ:Type} [Fintype ι] [Fintype κ] (t:Matrix κ ι R) (B:M.Sub κ) :
    C.sub32 ι (B.comap t) ≤ (C.sub32 κ B).comap t :=
  SMS.Sub.comapSmIff.1 ((C.liftIffLiftLe t _).trans ((C.sub32 κ).mono (SMS.Sub.comapLeB t B)))
/-- 用外延性，把C.sub32化为直和 -/
theorem AntiD.dirSubmodules12 (C:M.AntiD) {ι κ:Type} [Fintype ι] [Fintype κ] (A:M.Sub ι) (B:M.Sub κ) :
    C.sub32 (ι ⊕ κ) (A.directSum B) = (C.sub32 ι A).directSum (C.sub32 κ B) := by
  refine CMS.injGtCommute (SMS.Sub.ext fun x => (C.liftIffSubmSys _ x).trans (Iff.trans ?_ MapIffInf.dirIffInl2.symm))
  refine Iff.trans ?_ (and_congr (C.liftIffSubmSys A _) (C.liftIffSubmSys B _)).symm
  simp only [MapIffInf.dirSubmodules8, SMS.Sub.dirIffInl, forall_and]
end FMS
namespace FMS
variable {R:Type} [CommRing R]
open RMA
/-- LaxHom含app及rank_app -/
structure LaxHom (M N:FMS.{u} R) where
  app: ∀ (ι:Type) [Fintype ι], M.Sub ι →o N.Sub ι
  rank_app: ∀ ι [Fintype ι] (A:M.Sub ι), rank (app ι A) = rank A
  app_top: ∀ ι [Fintype ι], app ι ⊤ = ⊤
  map_le: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι R) (A:M.Sub ι), (app ι A).map t ≤ app κ (A.map t)
  le_comap: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι R) (B:M.Sub κ),
    app ι (B.comap t) ≤ (app κ B).comap t
  app_directSum: ∀ {ι κ} [Fintype ι] [Fintype κ] (A:M.Sub ι) (B:M.Sub κ),
    app (ι ⊕ κ) (A.directSum B) = (app ι A).directSum (app κ B)
/-- 由L2F.mapRank构造mapF -/
def LaxHom.mapF {M N:FMS.{u} R} (d:LaxHom M N) (x:M.F):N.F :=
  L2F.mapRank (d.app Unit) (d.rank_app Unit) (d.app_top Unit) x
/-- 要求TopSuccLe含topA及comapBdL -/
structure TopSuccLe {M N:FMS.{u} R} (d:LaxHom M N) (V:M.F) (V':N.F):Prop where
  topA:L2F.IsOpp (d.mapF V) V'
  comapBdL: ∀ x, L2F.stepCan (d.mapF V) V' (d.mapF x)
  lowE: ∀ x, cPair (d.mapF x) (d.mapF V) = cPair x V
  dist_eq: ∀ x y, Tendsto (fun r:ℝ≥0 => dist (APF.RMA.box (r • V) x) (APF.RMA.box (r • V) y)) atTop (𝓝 (dist (d.mapF x) (d.mapF y)))
/-- 由map_le和le_comap构造valPolyLe -/
def AntiD.valPolyLe {M:FMS.{u} R} (C:M.AntiD):LaxHom M C.grA where
  app ι _ := C.sub32 ι
  rank_app ι _ := (C.smsIff2 ι).choose_spec.1
  app_top ι _ := (C.smsIff2 ι).choose_spec.2.1
  map_le := C.liftIffLiftLe
  le_comap := C.comapSmBd4
  app_directSum := C.dirSubmodules12
/-- 推出C.valPolyLe.mapF x=C.stepH4 x -/
theorem AntiD.appGt {M:FMS.{u} R} (C:M.AntiD) (x:M.F):C.valPolyLe.mapF x = C.stepH4 x := rfl
/-- 以映射复合构造comp -/
def LaxHom.comp {M N P:FMS.{u} R} (e:LaxHom N P) (d:LaxHom M N):LaxHom M P where
  app ι _ := (e.app ι).comp (d.app ι)
  rank_app ι _ A := (e.rank_app ι _).trans (d.rank_app ι A)
  app_top ι _ := by simp [d.app_top, e.app_top]
  map_le t A := (e.map_le t _).trans ((e.app _).mono (d.map_le t A))
  le_comap t B := ((e.app _).mono (d.le_comap t B)).trans (e.le_comap t _)
  app_directSum A B := by simp [d.app_directSum, e.app_directSum]
/-- 按定义，将mapF写作e.mapF值 -/
theorem LaxHom.subAppEq {M N P:FMS.{u} R} (e:LaxHom N P) (d:LaxHom M N) (x:M.F) :
    (e.comp d).mapF x = e.mapF (d.mapF x) := rfl
/-- 将d.app化为app -/
def LaxHom.SubApp2 {M N:FMS.{u} R} (d:LaxHom M N) {G:Type} [Group G] (a:AppD G M) (b:AppD G N):Prop :=
  ∀ g ι [Fintype ι] (A:M.Sub ι), d.app ι ((a.hom g).app ι A) = (b.hom g).app ι (d.app ι A)
/-- 给出子模系条件 -/
def relDistinctSubmSys (M:FMS.{u} R) (b a:M.Sub Unit) (h:b ≤ a):FMS.{u} R := M.toCMS.sNeMass a b h (relNe _ _)
/-- 验证子模系的SMSMap2 -/
theorem smsGtRel {J:Type} [Fintype J] (M:J → FMS.{u} R):SMSMap2 (SMS.prodSubms fun j => (M j).toSMS)
    fun A B => ∑ j, (M j).rel (SMS.sub52 A j) (SMS.sub52 B j) := MapIffInf.smsGtRel M
/-- 验证子模系的StrictMap2 -/
theorem smsGtRel2 {J:Type} [Fintype J] (M:J → FMS.{u} R):StrictMap2 (MSys.srMap (SMS.prodSubms fun j => (M j).toSMS)
    (fun A B => ∑ j, (M j).rel (SMS.sub52 A j) (SMS.sub52 B j)) (smsGtRel M)) := MapIffInf.smsGtRel2 M _
/-- 由FMS.srMap构造prodSubms -/
def prodSubms {J:Type} [Fintype J] (M:J → FMS.{u} R):FMS.{u} R := FMS.srMap (MSys.srMap (SMS.prodSubms fun j => (M j).toSMS)
    (fun A B => ∑ j, (M j).rel (SMS.sub52 A j) (SMS.sub52 B j)) (smsGtRel M)) (smsGtRel2 M)
/-- 由S和l构造sub31 -/
def sub31 {M:FMS.{u} R} {b a:M.Sub Unit} (h:b ≤ a) (ι:Type) [Fintype ι] :
    M.Sub ι →o (M.relDistinctSubmSys b a h).Sub ι where
  toFun S := CMS.rkBd h (relNe _ _) (S.comap (selA R fun i => (i, ())))
  monotone' _ _ l := CMS.rkBdBd3 (SMS.Sub.monotoneSetoid _ l)
/-- 用交与并展开lift -/
private theorem lift27 {M:FMS.{u} R} {b a:M.Sub Unit} (h:b ≤ a) {ι:Type} [Fintype ι] (S:M.Sub ι) :
    CMS.lift (sub31 h ι S) = MapIffInf.up ι (S ⊓ a.pow ι ⊔ b.pow ι) := MapIffInf.orderSupEq h S
/-- 将rank化为差 -/
theorem subE21 {M:FMS.{u} R} {b a:M.Sub Unit} (h:b ≤ a) {ι:Type} [Fintype ι] (S:M.Sub ι) :
    rank (sub31 h ι S) = rank (S ⊓ a.pow ι)-rank (S ⊓ b.pow ι) := by
  refine (CMS.rel19 _).trans ?_
  rw [lift27, ← MapIffInf.powLeAdd3, MapIffInf.rel16, MapIffInf.relEqSub3 S (SMS.Sub.spanBd2 h)]
/-- 以乘1的积约束差 -/
theorem subLeMul6 {M:FMS.{u} R} {b a:M.Sub Unit} (h:b ≤ a) (S T:M.Sub Unit) (l:T ≤ S) :
    val (sub31 h Unit S)-val (sub31 h Unit T) ≤ 1*(val S-val T) := by
  have h₁ := RLat.relBd7 S T (a.pow Unit)
  have h₂:rank (T ⊓ b.pow Unit) ≤ rank (S ⊓ b.pow Unit) := powSucc (inf_le_inf_right _ l)
  rw [RLat.rel, RLat.rel, inf_eq_right.2 l, inf_eq_right.2 (inf_le_inf_right _ l)] at h₁
  simp only [subCardEq, subE21] at h₁ ⊢
  linarith
/-- 改写得sub31 h ι⊤=⊤ -/
theorem top6 {M:FMS.{u} R} {b a:M.Sub Unit} (h:b ≤ a) (ι:Type) [Fintype ι] :
    sub31 h ι ⊤ = ⊤ := by
  refine CMS.injGtCommute ((lift27 h ⊤).trans (Eq.trans ?_ CMS.liftEqCastSucc.symm))
  rw [top_inf_eq, sup_eq_left.2 (SMS.Sub.spanBd2 h), MapIffInf.powLeAdd3]
/-- 改写得sub31 h ι⊥=⊥ -/
theorem bot5 {M:FMS.{u} R} {b a:M.Sub Unit} (h:b ≤ a) (ι:Type) [Fintype ι] :
    sub31 h ι ⊥ = ⊥ := by
  refine CMS.injGtCommute ((lift27 h ⊥).trans (Eq.trans ?_ CMS.liftEqSucc.symm))
  rw [bot_inf_eq, bot_sup_eq, MapIffInf.powLeAdd3]
/-- 通过stepStepGt构造topBotE -/
def topBotE {M:FMS.{u} R} {b a:M.Sub Unit} (h:b ≤ a) (x:M.F):(M.relDistinctSubmSys b a h).F :=
  L2F.stepStepGt (sub31 h Unit) 1 (subLeMul6 h) (top6 h Unit) (bot5 h Unit) x
end FMS
end APF
end
end

/- P.M78375 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace AppSubTh
open SMS SMS.Sub
variable {R:Type} [CommRing R] {ι κ J:Type} [Fintype ι] [Fintype κ] [Fintype J]
open Classical in
/-- 通过kroneckerMap构造suppLeCard -/
def suppLeCard (μ:Type) (t:Matrix κ ι R):Matrix (κ × μ) (ι × μ) R :=
  Matrix.kroneckerMap (· * ·) t (1:Matrix μ μ R)
omit [Fintype κ] in
/-- 化简核对arAct的等式 -/
theorem arAct65 {W:Type u} [AddCommGroup W] [Module R W] {μ:Type} [Fintype μ] (t:Matrix κ ι R)
    (x:ι × μ → W) (k:κ) (m:μ):arAct W (suppLeCard μ t) x (k, m) = arAct W t (fun i => x (i, m)) k := by
  classical
  simp [suppLeCard, arEqSum, Fintype.sum_prod_type, Matrix.one_apply]
section InrD
variable {M N:SMS.{u} R}
/-- 用逆像定义detCol -/
def detCol (Y:J → M.Sub ι):M.Sub (ι × Unit × J) := (Sub.pi Y).comap (selA R fun p:ι × J => (p.1, (), p.2))
/-- 用量化式刻画x∈(detCol Y).1 -/
theorem iffIffSubSub {Y:J → M.Sub ι} {x}:x ∈ (detCol Y).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (Y j).1 :=
  comapSmIff2.trans smsIff
/-- 比较detCol在Y和Z处 -/
theorem monotoneSubLe {Y Z:J → M.Sub ι} (h: ∀ j, Y j ≤ Z j):detCol Y ≤ detCol Z := monotoneSetoid _ (subBd5 h)
/-- 证明detCol保持交 -/
theorem subGt2 (Y Z:J → M.Sub ι):detCol (fun j => Y j ⊓ Z j) = detCol Y ⊓ detCol Z := by
  rw [detCol, subE8, Sub.comapSmId3, detCol, detCol]
/-- 逐点证detCol保持并 -/
theorem leSupLeGt (Y Z:J → M.Sub ι):detCol (fun j => Y j ⊔ Z j) = detCol Y ⊔ detCol Z := by
  refine le_antisymm (fun x hx => ?_) (sup_le (monotoneSubLe fun _ => le_sup_left) (monotoneSubLe fun _ => le_sup_right))
  choose a ha b hb e using fun j => addIff3.1 (iffIffSubSub.1 hx j)
  exact addIff3.2 ⟨fun p => a p.2.2 p.1, iffIffSubSub.2 ha, fun p => b p.2.2 p.1, iffIffSubSub.2 hb,
    funext fun p => congrFun (e p.2.2) p.1⟩
/-- 把mvPIffEval化为detCol -/
theorem subE29 (U:J → M.Sub Unit):(Sub.pi U).mvPIffEval ι = detCol fun j => (U j).pow ι :=
  aEqB fun x => by
    simp only [subIff7, iffIffSubSub, evalSm3]
    exact (forall_congr' fun _ => Sub.smsIff).trans forall_comm
/-- 把detCol化为逆像 -/
theorem comapSm29 (t:Matrix κ ι R) (Y:J → M.Sub κ):detCol (fun j => (Y j).comap t) =
    (detCol Y).comap (suppLeCard (Unit × J) t) :=
  aEqB fun x => by simp only [iffIffSubSub, Sub.sysActIff, arAct65]
/-- 逐点，把detCol化为映射 -/
theorem subGt5 (t:Matrix κ ι R) (Y:J → M.Sub ι):detCol (fun j => (Y j).map t) =
    (detCol Y).map (suppLeCard (Unit × J) t) := by
  refine aEqB fun y => ⟨fun hy => ?_, ?_⟩
  · choose x hx e using fun j => Sub.specIffTop.1 (iffIffSubSub.1 hy j)
    refine ⟨fun p => x p.2.2 p.1, iffIffSubSub.2 hx, funext fun p => ?_⟩
    exact (arAct65 t (fun p:ι × Unit × J => x p.2.2 p.1) p.1 p.2).trans (congrFun (e p.2.2) p.1)
  · rintro ⟨x, hx, rfl⟩
    exact iffIffSubSub.2 fun j => ⟨_, iffIffSubSub.1 hx j, funext fun k => (arAct65 t x k ((), j)).symm⟩
/-- 改写证app与detCol换序 -/
theorem app21 (φ:M.Hom N) (Y:J → M.Sub ι):φ.app _ (detCol Y) = detCol fun j => φ.app ι (Y j) := by
  rw [detCol, φ.app_comap, φ.appEqSub, detCol]
/-- 用逆像定义transitionMapA -/
def transitionMapA (X:M.Sub (ι × Unit)):M.Sub ι := X.comap (selA R Prod.fst)
/-- 用Unit刻画x -/
theorem transitionMapIff {X:M.Sub (ι × Unit)} {x}:x ∈ (transitionMapA X).1 ↔ (fun p:ι × Unit => x p.1) ∈ X.1 := comapSmIff2
/-- 比较transitionMapA在X和Y处 -/
theorem transitionBd {X Y:M.Sub (ι × Unit)} (h:X ≤ Y):transitionMapA X ≤ transitionMapA Y := monotoneSetoid _ h
/-- transitionMapA保持交 -/
theorem transitionMap2 (X Y:M.Sub (ι × Unit)):transitionMapA (X ⊓ Y) = transitionMapA X ⊓ transitionMapA Y := Sub.comapSmId3 _ X Y
/-- 逐点证transitionMapA保持并 -/
theorem transitionMap3 (X Y:M.Sub (ι × Unit)):transitionMapA (X ⊔ Y) = transitionMapA X ⊔ transitionMapA Y := by
  refine le_antisymm (fun x hx => ?_) (sup_le (transitionBd le_sup_left) (transitionBd le_sup_right))
  obtain ⟨a, ha, b, hb, e⟩ := addIff3.1 (transitionMapIff.1 hx)
  exact addIff3.2 ⟨fun i => a (i, ()), transitionMapIff.2 ha, fun i => b (i, ()), transitionMapIff.2 hb,
    funext fun i => congrFun e (i, ())⟩
/-- 将transitionMapA化为幂 -/
theorem transitionMap5 (U:M.Sub Unit):transitionMapA (U.mvPIffEval ι) = U.pow ι :=
  aEqB fun x => by simp only [transitionMapIff, subIff7, evalSm3]
/-- 核对transitionMapA与S相等 -/
theorem transitionEqS (S:M.Sub ι):transitionMapA (S.comap (selA R fun i => (i, ()))) = S :=
  aEqB fun _ => transitionMapIff.trans comapSmIff2
/-- 将transitionMapA化为逆像 -/
theorem transitionMap4 (t:Matrix κ ι R) (X:M.Sub (κ × Unit)) :
    transitionMapA (X.comap (suppLeCard Unit t)) = (transitionMapA X).comap t :=
  aEqB fun x => by
    rw [transitionMapIff, Sub.sysActIff, Sub.sysActIff, transitionMapIff]
    exact iff_of_eq (congrArg (· ∈ X.1) (funext fun p => arAct65 t _ p.1 p.2))
/-- 将transitionMapA化为映射 -/
theorem transitionMapE (t:Matrix κ ι R) (X:M.Sub (ι × Unit)) :
    transitionMapA (X.map (suppLeCard Unit t)) = (transitionMapA X).map t := by
  refine aEqB fun y => ⟨fun hy => ?_, ?_⟩
  · obtain ⟨x, hx, e⟩ := Sub.specIffTop.1 (transitionMapIff.1 hy)
    exact ⟨fun i => x (i, ()), transitionMapIff.2 hx, funext fun k => (arAct65 t x k ()).symm.trans (congrFun e (k, ()))⟩
  · rintro ⟨x, hx, rfl⟩
    exact transitionMapIff.2 ⟨_, transitionMapIff.1 hx, funext fun p => arAct65 t _ p.1 p.2⟩
end InrD
section absSubNonpos
open FMS
variable {M:FMS.{u} R}
/-- 将rank展开为求和 -/
theorem equivRefl6 (Y:J → M.Sub ι):rank (M := M) (detCol Y) = ∑ j, rank (Y j) :=
  (comapSel ((Equiv.refl ι).prodCongr (Equiv.punitProd J).symm) _).trans (smsEqSum Y)
/-- 将rank值化为rank X -/
theorem tendstoBd4 (X:M.Sub (ι × Unit)):rank (M := M) (transitionMapA X) = rank X := comapSel (Equiv.prodPUnit ι) X
variable {A B:M.Sub κ} {hBA:B ≤ A} {h:M.rel A B ≠ ∞}
/-- 推出B.mvPIffEval ι≤CMS.lift S -/
theorem liftBd5 (S:(M.toCMS.sNeMass A B hBA h).Sub ι):B.mvPIffEval ι ≤ CMS.lift S :=
  CMS.liftEqSucc.symm.trans_le (CMS.liftIff.2 bot_le)
/-- 推出CMS.lift S≤A.mvPIffEval ι -/
theorem liftBd4 (S:(M.toCMS.sNeMass A B hBA h).Sub ι):CMS.lift S ≤ A.mvPIffEval ι :=
  (CMS.liftIff.2 le_top).trans_eq CMS.liftEqCastSucc
/-- 将CMS.lift化为并 -/
theorem liftIdL (t:Matrix J ι R) (S:(M.toCMS.sNeMass A B hBA h).Sub ι) :
    CMS.lift (S.map t:(M.toCMS.sNeMass A B hBA h).Sub J) = (CMS.lift S).map (suppLeCard κ t) ⊔ B.mvPIffEval J := CMS.liftIdL t S
/-- 将CMS.lift化为交 -/
theorem lift6 (t:Matrix J ι R) (S:(M.toCMS.sNeMass A B hBA h).Sub J) :
    CMS.lift (S.comap t:(M.toCMS.sNeMass A B hBA h).Sub ι) = (CMS.lift S).comap (suppLeCard κ t) ⊓ A.mvPIffEval ι :=
  CMS.lift6 t S
/-- 将rank化为差 -/
theorem liftRelEq (S:(M.toCMS.sNeMass A B hBA h).Sub ι) :
    rank S = rank (M := M) (CMS.lift S)-rank (M := M) (B.mvPIffEval ι) :=
  (CMS.rel19 S).trans (relEqSub (liftBd5 S))
end absSubNonpos
end AppSubTh
end APF
end
end

/- P.M96896 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace AppSubTh
open SMS SMS.Sub FMS
variable {R:Type} [CommRing R] {M N:FMS.{u} R} {ι κ:Type} [Fintype ι] [Fintype κ]
section LaxHom
variable (d:LaxHom M N)
/-- 把d.app化为映射 -/
theorem subSubmSysEq [DecidableEq ι] {t:Matrix κ ι R} {s:Matrix ι κ R} (h:s*t = 1) (A:M.Sub ι) :
    d.app κ (A.map t) = (d.app ι A).map t := by
  refine (aEqB4 (d.map_le t A) (le_of_eq ?_)).symm
  rw [d.rank_app, subInfBotEq (comapSmEqBot h), subInfBotEq (comapSmEqBot h), d.rank_app]
/-- 由单调性证app与pi换序 -/
theorem smsId15 {J:Type} [Fintype J] (A:J → M.Sub ι) :
    d.app (ι × J) (Sub.pi A) = Sub.pi fun j => d.app ι (A j) := by
  refine aEqB4 (fun x hx => Sub.smsIff.2 fun j => ?_) (le_of_eq ?_)
  · have le:Sub.pi A ≤ (A j).comap (selA R fun i => (i, j)) := fun y hy => comapSmIff2.2 (Sub.smsIff.1 hy j)
    exact comapSmIff2.1 (d.le_comap _ _ ((d.app _).mono le hx))
  · simp only [d.rank_app, smsEqSum]
end LaxHom
section leIffLe_2
variable {b a:M.Sub Unit} {h:b ≤ a}
/-- 定义evalEqZero3 -/
def evalEqZero3 (X:(M.relDistinctSubmSys b a h).Sub ι):M.Sub ι := transitionMapA (CMS.lift X)
/-- 证明evalEqZero3保持交 -/
theorem above2 (X Y:(M.relDistinctSubmSys b a h).Sub ι):evalEqZero3 (X ⊓ Y) = evalEqZero3 X ⊓ evalEqZero3 Y :=
  (congrArg transitionMapA (CMS.infEqRk X Y)).trans (transitionMap2 _ _)
/-- 证明evalEqZero3保持并 -/
theorem aboveE (X Y:(M.relDistinctSubmSys b a h).Sub ι):evalEqZero3 (X ⊔ Y) = evalEqZero3 X ⊔ evalEqZero3 Y :=
  (congrArg transitionMapA (CMS.lift3 X Y)).trans (transitionMap3 _ _)
/-- 将evalEqZero3的顶元值化为pow -/
theorem subEqSucc:evalEqZero3 (⊤ : (M.relDistinctSubmSys b a h).Sub ι) = a.pow ι := (congrArg transitionMapA CMS.liftEqCastSucc).trans (transitionMap5 a)
/-- 将evalEqZero3的底元值化为pow -/
theorem aboveEqLow:evalEqZero3 (⊥ : (M.relDistinctSubmSys b a h).Sub ι) = b.pow ι := (congrArg transitionMapA CMS.liftEqSucc).trans (transitionMap5 b)
/-- 将evalEqZero3化为并 -/
theorem subE7 (t:Matrix κ ι R) (X:(M.relDistinctSubmSys b a h).Sub ι) :
    evalEqZero3 (X.map t:(M.relDistinctSubmSys b a h).Sub κ) = (evalEqZero3 X).map t ⊔ b.pow κ :=
  (congrArg transitionMapA (liftIdL t X)).trans (by rw [transitionMap3, transitionMapE, transitionMap5, evalEqZero3])
/-- 将evalEqZero3化为交 -/
theorem comap8 (t:Matrix κ ι R) (X:(M.relDistinctSubmSys b a h).Sub κ) :
    evalEqZero3 (X.comap t:(M.relDistinctSubmSys b a h).Sub ι) = (evalEqZero3 X).comap t ⊓ a.pow ι :=
  (congrArg transitionMapA (lift6 t X)).trans (by rw [transitionMap2, transitionMap4, transitionMap5, evalEqZero3])
/-- 推出b.pow ι≤evalEqZero3 X -/
theorem leIffLeLiftLe2 (X:(M.relDistinctSubmSys b a h).Sub ι):b.pow ι ≤ evalEqZero3 X :=
  (transitionMap5 b).symm.trans_le (transitionBd (liftBd5 X))
/-- 推出evalEqZero3 X≤a.pow ι -/
theorem leIffLeLiftLe (X:(M.relDistinctSubmSys b a h).Sub ι):evalEqZero3 X ≤ a.pow ι :=
  (transitionBd (liftBd4 X)).trans_eq (transitionMap5 a)
/-- 将rank化为差 -/
theorem sub47 (X:(M.relDistinctSubmSys b a h).Sub ι):rank X = rank (evalEqZero3 X)-rank (M := M) (b.pow ι) := by
  rw [evalEqZero3, tendstoBd4, ← transitionMap5, tendstoBd4]
  exact liftRelEq X
/-- 用交与并展开evalEqZero3 -/
theorem symmEqSubEq (S:M.Sub ι):evalEqZero3 (sub31 h ι S) = S ⊓ a.pow ι ⊔ b.pow ι :=
  (congrArg transitionMapA (CMS.liftE4 _)).trans (by rw [transitionMap3, transitionMap2, transitionEqS, transitionMap5, transitionMap5])
end leIffLe_2
variable (C:M.AntiD)
/-- 推出C.c j.succ≤C.c j.castSucc -/
theorem coeffLeCard (j:Fin C.n):C.c j.succ ≤ C.c j.castSucc := C.anti j.castSucc_le_succ
/-- 取子模系中的并 -/
def iteratedPreimage (S:M.Sub ι) (j:Fin C.n):M.Sub ι := S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι
/-- 取lift为CMS.lift X -/
def lift (X:C.grA.Sub ι):M.Sub (ι × Unit × Fin C.n) := CMS.lift X
variable {C} in
/-- 推出lift C X≤lift C Y↔X≤Y -/
theorem liftIff {X Y:C.grA.Sub ι}:lift C X ≤ lift C Y ↔ X ≤ Y := CMS.liftIff
variable {C} in
/-- 子模系中有X=Y -/
theorem homext {X Y:C.grA.Sub ι} (h:lift C X = lift C Y):X = Y := CMS.injGtCommute h
/-- 证明lift保持交 -/
theorem infEqRk (X Y:C.grA.Sub ι):lift C (X ⊓ Y) = lift C X ⊓ lift C Y := CMS.infEqRk X Y
/-- 证明lift保持并 -/
theorem lift3 (X Y:C.grA.Sub ι):lift C (X ⊔ Y) = lift C X ⊔ lift C Y := CMS.lift3 X Y
/-- 将lift的顶元值化为detCol -/
theorem liftEqCastSucc:lift C (⊤ : C.grA.Sub ι) = detCol fun j:Fin C.n => (C.c j.castSucc).pow ι :=
  CMS.liftEqCastSucc.trans (subE29 _)
/-- 将lift的底元值化为detCol -/
theorem liftEqSucc:lift C (⊥ : C.grA.Sub ι) = detCol fun j:Fin C.n => (C.c j.succ).pow ι :=
  CMS.liftEqSucc.trans (subE29 _)
/-- 把提升化为detCol -/
theorem lift12 (S:M.Sub ι):lift C (C.sub32 ι S) = detCol (iteratedPreimage C S) :=
  aEqB fun x => (C.liftIffSubmSys S x).trans iffIffSubSub.symm
/-- 将rank X展开为求和 -/
theorem sum169 {X:C.grA.Sub ι} {Y:Fin C.n → M.Sub ι} (h:lift C X = detCol Y) :
    rank X = ∑ j, (rank (Y j)-rank (M := M) ((C.c j.succ).pow ι)) := by
  rw [Finset.sum_sub_distrib, ← equivRefl6, ← equivRefl6, ← h, ← subE29]
  exact liftRelEq X
/-- 将rank展开为求和 -/
theorem iteratedPreimage4 (S T:M.Sub ι):rank (C.sub32 ι S ⊓ C.sub32 ι T) =
    ∑ j, (rank (iteratedPreimage C S j ⊓ iteratedPreimage C T j)-rank (M := M) ((C.c j.succ).pow ι)) :=
  sum169 C (by rw [infEqRk, lift12, lift12, subGt2])
/-- 逐项，将rank展开为系数和 -/
theorem mulOneAEq (S T:M.Sub ι):rank (C.sub32 ι S ⊓ C.sub32 ι T) =
    ∑ j, rank (sub31 (coeffLeCard C j) ι S ⊓ sub31 (coeffLeCard C j) ι T) := by
  rw [iteratedPreimage4]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sub47, above2, symmEqSubEq, symmEqSubEq, iteratedPreimage, iteratedPreimage]
/-- 化简证使提升与app相等 -/
theorem subEqApp {G:Type} [Group G] (a:FMS.AppD G M) (h: ∀ g j, (a.hom g).app Unit (C.c j) = C.c j) :
    ∃ b:FMS.AppD G C.grA, C.valPolyLe.SubApp2 a b ∧
      ∀ g ι [Fintype ι] S, CMS.lift ((b.hom g).app ι S) = (a.hom g).app _ (CMS.lift S) := by
  obtain ⟨b, hb⟩ := a.toAction.tagEqMul C.smsBd (fun g => by simp only [Hom.appEqSub, h])
    (fun g => by simp only [Hom.appEqSub, h])
  refine ⟨⟨b, fun g => coneSub fun ι _ S T =>
    (congrArg₂ M.rel (hb g ι S) (hb g ι T)).trans ((a.coneStep g).rel _ _)⟩, fun g ι _ S => ?_, hb⟩
  refine homext ((lift12 C _).trans (Eq.trans ?_ (hb g ι (C.sub32 ι S)).symm))
  change _ = (a.hom g).app _ (lift C (C.sub32 ι S))
  rw [lift12, app21]
  simp only [iteratedPreimage, Hom.appE3, Hom.appE, Hom.app11, h]
  rfl
/-- 推出rank (C.sub32 ι S)=rank S -/
theorem botLe (S:M.Sub ι):rank (C.sub32 ι S) = rank S := C.valPolyLe.rank_app ι S
/-- 线性组合传递IsCompl条件 -/
theorem isCompl3 {X Y:M.Sub Unit} (h:IsCompl X Y) (hc: ∀ j, C.c j = C.c j ⊓ X ⊔ C.c j ⊓ Y) :
    IsCompl (C.sub32 Unit X) (C.sub32 Unit Y) := by
  have sup:C.sub32 Unit X ⊔ C.sub32 Unit Y = ⊤ := by
    refine top_unique (liftIff.1 ?_)
    rw [liftEqCastSucc, lift3, lift12, lift12, ← leSupLeGt]
    refine monotoneSubLe fun j => ?_
    simp only [iteratedPreimage, nId]
    exact (hc _).le.trans (sup_le_sup ((inf_comm _ _).le.trans le_sup_left) ((inf_comm _ _).le.trans le_sup_left))
  refine ⟨disjoint_iff.2 (CRL.aEqBot ?_), codisjoint_iff.2 sup⟩
  have h₁ := rankinf (C.sub32 Unit X) (C.sub32 Unit Y)
  have h₂ := rankinf X Y
  have h₃:rank (⊤ : C.grA.Sub Unit) = rank (⊤ : M.Sub Unit) :=
    (congrArg rank (C.valPolyLe.app_top _)).symm.trans (botLe C ⊤)
  rw [sup, botLe, botLe] at h₁
  rw [h.sup_eq_top, h.inf_eq_bot, FMS.rank_bot] at h₂
  rw [subCardEq]
  linarith
/-- 用isCompl3推出L2F.IsOpp -/
theorem stepH8 {n n':M.F} (h:L2F.IsOpp n n') (hc: ∀ j, L2F.PairingsAt n n' (C.c j)) :
    L2F.IsOpp (C.stepH4 n) (C.stepH4 n') := by
  have atoms:{a:ℝ | 0 < n.rankMes {a}}.Countable := by
    simpa using Measure.countable_meas_level_set_pos (μ := n.rankMes) measurable_id
  refine L2F.mat166 (atoms.dense_compl ℝ) fun a ha => ?_
  have ha:n.rankMes {a} = 0 := by simpa using ha
  exact isCompl3 C (h.isComplMap ha) fun j => (h.sEqStep2 _).1 (hc j) a ha
end AppSubTh
end APF
end
end

/- P.M21307 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.MapIffInf
universe u
open SMS SMS.Sub FMS
variable {R:Type} [CommRing R] {M:FMS.{u} R} {ι κ:Type} [Fintype ι] [Fintype κ]
section leIffLe_2
variable {b a:M.Sub Unit} {h:b ≤ a}
/-- 定义evalEqZero3 -/
def evalEqZero3 (T:(M.relDistinctSubmSys b a h).Sub ι):M.Sub ι := (up ι).symm (CMS.lift T)
/-- 将up值化为CMS.lift T -/
theorem lift13 (T:(M.relDistinctSubmSys b a h).Sub ι):up ι (evalEqZero3 T) = CMS.lift T := (up ι).apply_symm_apply _
/-- 用S≤T刻画evalEqZero3 -/
theorem valLeOne8 {S T:(M.relDistinctSubmSys b a h).Sub ι}:evalEqZero3 S ≤ evalEqZero3 T ↔ S ≤ T := (up ι).symm.le_iff_le.trans CMS.liftIff
/-- 双向比较证evalEqZero3为单射 -/
theorem injSub:Function.Injective (evalEqZero3:(M.relDistinctSubmSys b a h).Sub ι → M.Sub ι) :=
  fun _ _ e => le_antisymm (valLeOne8.1 e.le) (valLeOne8.1 e.ge)
/-- 用交与并展开evalEqZero3 -/
theorem symmEqSubEq (S:M.Sub ι):evalEqZero3 (sub31 h ι S) = S ⊓ a.pow ι ⊔ b.pow ι :=
  (up ι).symm_apply_eq.2 (orderSupEq h S)
/-- 证明evalEqZero3保持交 -/
theorem above2 (S T:(M.relDistinctSubmSys b a h).Sub ι):evalEqZero3 (S ⊓ T) = evalEqZero3 S ⊓ evalEqZero3 T :=
  (congrArg (up ι).symm (CMS.infEqRk S T)).trans ((up ι).symm.map_inf _ _)
/-- 证明evalEqZero3保持并 -/
theorem aboveE (S T:(M.relDistinctSubmSys b a h).Sub ι):evalEqZero3 (S ⊔ T) = evalEqZero3 S ⊔ evalEqZero3 T :=
  (congrArg (up ι).symm (CMS.lift3 S T)).trans ((up ι).symm.map_sup _ _)
/-- 将evalEqZero3化为并 -/
theorem subE7 (t:Matrix κ ι R) (S:(M.relDistinctSubmSys b a h).Sub ι) :
    evalEqZero3 (S.map t:(M.relDistinctSubmSys b a h).Sub κ) = (evalEqZero3 S).map t ⊔ b.pow κ :=
  (up κ).symm_apply_eq.2 <| (CMS.liftIdL t S).trans <| by rw [OrderIso.map_sup, mapMat4, powLeAdd3, lift13]
/-- 属于(evalEqZero3 T).1的判据 -/
theorem maxIdealIff2 {T:(M.relDistinctSubmSys b a h).Sub ι} {x}:x ∈ (evalEqZero3 T).1 ↔ (fun p => x p.1) ∈ (CMS.lift T).1 :=
  iffSub4
/-- 改写得b.pow ι≤evalEqZero3 T -/
theorem leIffLeLiftLe2 (T:(M.relDistinctSubmSys b a h).Sub ι):b.pow ι ≤ evalEqZero3 T :=
  (up ι).le_iff_le.1 (by rw [powLeAdd3, lift13]; exact subBotLeLe T)
/-- 改写得evalEqZero3 T≤a.pow ι -/
theorem leIffLeLiftLe (T:(M.relDistinctSubmSys b a h).Sub ι):evalEqZero3 T ≤ a.pow ι :=
  (up ι).le_iff_le.1 (by rw [powLeAdd3, lift13]; exact leTopSubLe T)
/-- 改写得evalEqZero3 (sub31 h ι S)=S -/
theorem sE46 {S:M.Sub ι} (h₁:b.pow ι ≤ S) (h₂:S ≤ a.pow ι):evalEqZero3 (sub31 h ι S) = S := by
  rw [symmEqSubEq, inf_eq_left.2 h₂, sup_eq_left.2 h₁]
/-- 推出sub31 h ι (evalEqZero3 T)=T -/
theorem tId5 (T:(M.relDistinctSubmSys b a h).Sub ι):sub31 h ι (evalEqZero3 T) = T :=
  injSub (sE46 (leIffLeLiftLe2 T) (leIffLeLiftLe T))
/-- 将evalEqZero3值化为c.1 -/
theorem sEq5 (c:Set.Icc b a):evalEqZero3 (sub31 h Unit c.1) = c.1 :=
  sE46 ((nId b).le.trans c.2.1) (c.2.2.trans (nId a).ge)
/-- 改写证sub31的等价判据 -/
theorem iffLeCoe {c d:Set.Icc b a}:sub31 h Unit c.1 ≤ sub31 h Unit d.1 ↔ c ≤ d := by
  rw [← valLeOne8, sEq5, sEq5, Subtype.coe_le_coe]
/-- 由c和T构造iccSub -/
def iccSub (h:b ≤ a):Set.Icc b a ≃o (M.relDistinctSubmSys b a h).Sub Unit where
  toFun c := sub31 h Unit c.1
  invFun T := ⟨evalEqZero3 T, (nId b).ge.trans (leIffLeLiftLe2 T), (leIffLeLiftLe T).trans (nId a).le⟩
  left_inv c := Subtype.ext (sEq5 c)
  right_inv := tId5
  map_rel_iff' := iffLeCoe
/-- 改写得val (iccSub h c)=val c -/
theorem iccSub2 [Fact (b ≤ a)] (c:Set.Icc b a):val (iccSub h c) = val c := by
  refine (subE21 h c.1).trans ?_
  rw [nId, nId, inf_eq_left.2 c.2.2, inf_eq_right.2 c.2.1]
  rfl
/-- 将iccSub值化为sub31 h Unit S -/
theorem iccSub3 [Fact (b ≤ a)] (S:M.Sub Unit):iccSub h (L2F.isLocalFld b a S) = sub31 h Unit S := by
  refine injSub ((symmEqSubEq (S ⊓ a ⊔ b)).trans ?_)
  rw [symmEqSubEq, nId, nId, inf_eq_left.2 (sup_le inf_le_right h), sup_assoc, sup_idem]
/-- 把topBotE h x化为L2F.mapRank -/
theorem iccSubE [Fact (b ≤ a)] (x:M.F):topBotE h x =
    L2F.mapRank ⟨iccSub h, (iccSub h).monotone⟩ iccSub2 (iccSub h).map_top (L2F.rkBd b a x) :=
  L2F.ext (funext fun c => (iccSub3 (x.step c)).symm)
end leIffLe_2
end APF.MapIffInf
end
end

/- P.M07586 -/
section
open Filter Topology
noncomputable section
namespace APF.ComplUnion
universe u
open SMS SMS.Sub FMS
section Elements
variable {R:Type} [CommRing R] {M:SMS.{u} R} {ι:Type} [Fintype ι]
/-- 推出A.sub3 f≤B.sub3 f -/
theorem monotoneLLe (f:M.saEnd) {A B:M.Sub ι} (h:A ≤ B):A.sub3 f ≤ B.sub3 f :=
  (galConnectionSub f).monotone_l h
/-- 双向比较得A.sub3 (-f)=A.sub3 f -/
theorem negLeAntisymmEq (f:M.saEnd) (A:M.Sub ι):A.sub3 (-f) = A.sub3 f := by
  have le: ∀ g:M.saEnd, A.sub3 (-g) ≤ A.sub3 g := by
    rintro g _ ⟨x, hx, rfl⟩
    exact (A.sub3 g).1.neg_mem ⟨x, hx, rfl⟩
  exact le_antisymm (le f) (by simpa using le (-f))
/-- 改写估计sub3的上界 -/
theorem subBd9 (f g:M.saEnd):(⊤ : M.Sub ι).sub3 (f*g) ≤ (⊤ : M.Sub ι).sub3 f := by
  rw [mul15]
  exact monotoneLLe f le_top
/-- 用f=0刻画sub3 -/
theorem subIff8 {f:M.saEnd}:(⊤ : M.Sub Unit).sub3 f = ⊥ ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ botE ⊤⟩
  exact congrFun (subIff3.1 (h.le ⟨fun _ => w, trivial, rfl⟩)) ()
/-- 把sub3化为幂 -/
theorem sub68 (f:M.saEnd):(⊤ : M.Sub ι).sub3 f = ((⊤ : M.Sub Unit).sub3 f).pow ι := by
  rw [← subMatEq4, subEqTop3]
/-- 由同余性得e.1 (x i)=x i -/
theorem linFunEq3 {e:M.saEnd} (he:e*e = e) {x:ι → M.W} (hx:x ∈ ((⊤ : M.Sub ι).sub3 e).1)
    (i:ι):e.1 (x i) = x i := by
  obtain ⟨y, -, rfl⟩ := hx
  exact LinearMap.congr_fun (congrArg Subtype.val he) (y i)
/-- 由同余性得e.1 (x i)=0 -/
theorem valEqZero272 {e e':M.saEnd} (h:e*e' = 0) {x:ι → M.W}
    (hx:x ∈ ((⊤ : M.Sub ι).sub3 e').1) (i:ι):e.1 (x i) = 0 := by
  obtain ⟨y, -, rfl⟩ := hx
  exact LinearMap.congr_fun (congrArg Subtype.val h) (y i)
/-- 逐点合并并与交的条件 -/
theorem sub71 {e e':M.saEnd} (he:e*e = e) (heAux:e'*e' = e') (h:e*e' = 0)
    (h':e'*e = 0):(⊤ : M.Sub ι).sub3 (e+e') = (⊤ : M.Sub ι).sub3 e ⊔ (⊤ : M.Sub ι).sub3 e' ∧
      (⊤ : M.Sub ι).sub3 e ⊓ (⊤ : M.Sub ι).sub3 e' = ⊥ := by
  refine ⟨le_antisymm (addBd11 e e' ⊤) (sup_le ?_ ?_), bot_unique fun x hx => subIff3.2 (funext fun i => ?_)⟩
  · simpa only [add_mul, he, h', add_zero] using subBd9 (ι := ι) (e+e') e
  · simpa only [add_mul, heAux, h, zero_add] using subBd9 (ι := ι) (e+e') e'
  · exact (linFunEq3 he hx.1 i).symm.trans (valEqZero272 h hx.2 i)
/-- 逐点得A⊓sub18 f⊥=⊥ -/
theorem smsEqBot {f:M.saEnd} (hf:Function.Injective f.1) (A:M.Sub ι) :
    A ⊓ sub18 f ⊥ = ⊥ :=
  bot_unique fun _ hx => subIff3.2 <| funext fun i =>
    hf ((congrFun (subIff3.1 (iffIffSub2.1 hx.2)) i).trans (map_zero f.1).symm)
/-- 选取f满足等价条件 -/
theorem inrIff10 (Γ:M.Sub (Unit ⊕ Unit)) (total: ∀ w, ∃ x ∈ Γ.1, x (.inl ()) = w)
    (single: ∀ x ∈ Γ.1, x (.inl ()) = 0 → x (.inr ()) = 0) :
    ∃ f:M.saEnd, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  choose p mem fst using total
  have value: ∀ x ∈ Γ.1, x (.inr ()) = p (x (.inl ())) (.inr ()) := fun x hx =>
    sub_eq_zero.1 (single _ (Γ.1.sub_mem hx (mem _)) (sub_eq_zero.2 (fst _).symm))
  let f:M.W →ₗ[R] M.W :=
    { toFun w := p w (.inr ())
      map_add' v w := by
        have := value _ (Γ.1.add_mem (mem v) (mem w))
        rw [Pi.add_apply, Pi.add_apply, fst, fst] at this
        exact this.symm
      map_smul' c w := by
        have := value _ (Γ.1.smul_mem c (mem w))
        rw [Pi.smul_apply, Pi.smul_apply, fst] at this
        exact this.symm }
  have graph: ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f (x (.inl ())) := fun x => ⟨value x, fun h => by
    have statement_eq_proof_type:x = p (x (.inl ())) := funext fun
      | .inl () => (fst _).symm
      | .inr () => h
    exact statement_eq_proof_type ▸ mem _⟩
  exact ⟨⟨f, Γ.1, Γ.2, graph⟩, graph⟩
/-- 核对映射与⊤:M.Sub Unit相等 -/
theorem fromEqSm (f:M.saEnd):(evalNeEqSm f).map (selA R Sum.inl) = (⊤ : M.Sub Unit) :=
  top_unique fun y _ => selIff.2 ⟨Sum.elim y fun _ => f.1 (y ()), comapIffInr.2 rfl, rfl⟩
/-- 逐点，把映射化为sub18 -/
theorem selEqSub (f g:M.saEnd) :
    (evalNeEqSm f ⊓ evalNeEqSm g).map (selA R Sum.inl) = (⊥ : M.Sub Unit).sub18 (f-g) := by
  refine Sub.ext fun y => selIff.trans ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact subIff3.2 (funext fun _ => sub_eq_zero.2 ((comapIffInr.1 hx.1).symm.trans (comapIffInr.1 hx.2)))
  · exact ⟨Sum.elim y fun _ => f.1 (y ()), ⟨comapIffInr.2 rfl, comapIffInr.2
      (sub_eq_zero.1 (congrFun (subIff3.1 (iffIffSub2.1 hy)) ()))⟩, rfl⟩
end Elements
section absSubNonpos
variable {R:Type} [CommRing R] {M:FMS.{u} R} {ι:Type} [Fintype ι]
/-- 线性组合证证rank对并次可加 -/
theorem addBd38 (A B:M.Sub ι):rank (A ⊔ B) ≤ rank A+rank B := by
  linarith [rankinf A B, valNonneg5 (A ⊓ B)]
/-- 用rank S控制秩 -/
theorem valNonneg51 (f:M.toSMS.saEnd) (S:M.Sub ι):rank (M := M) (S.sub3 f) ≤ rank S := by
  linarith [sub6 f S, valNonneg5 (M := M) (S ⊓ sub18 f ⊥)]
/-- 将rank值化为rank S -/
theorem addZero2 {f:M.toSMS.saEnd} (hf:Function.Injective f.1) (S:M.Sub ι) :
    rank (M := M) (S.sub3 f) = rank S := by
  rw [sub6 f S, smsEqBot hf, FMS.rank_bot, add_zero]
/-- 选取f满足等价条件 -/
theorem inrIff2 (Γ:M.Sub (Unit ⊕ Unit)) (h₁:rank (Γ.map (selA R Sum.inl):M.Sub Unit) = M.mass)
    (h₂:rank Γ = M.mass): ∃ f:M.toSMS.saEnd, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  have gEqInl:(Γ.map (selA R Sum.inl):M.Sub Unit) = ⊤ := CRL.aEqTop (L := M.Sub Unit) h₁.ge
  have split := rankMapKer (selA R (Sum.inl:Unit → Unit ⊕ Unit)) Γ
  have ker:Γ ⊓ Sub.comap (selA R Sum.inl) (⊥ : M.Sub Unit) = ⊥ :=
    CRL.aEqBot (L := M.Sub (Unit ⊕ Unit)) (by rw [subCardEq]; linarith)
  refine inrIff10 Γ (fun w => ?_) fun x hx h => ?_
  · obtain ⟨x, hx, e⟩ := selIff.1 (gEqInl.ge (xMemSub fun _ => w))
    exact ⟨x, hx, congrFun e ()⟩
  · exact congrFun (subIff3.1 (ker.le ⟨hx, comapSmIff2.2 (subIff3.2 (funext fun _ => h))⟩)) _
/-- 逐点证映射保持秩 -/
theorem sel5 {f:M.toSMS.saEnd} {G:M.Sub (Unit ⊕ Unit)} (h:G ≤ evalNeEqSm f) :
    rank (G.map (selA R Sum.inl):M.Sub Unit) = rank G := by
  have ker:G ⊓ Sub.comap (selA R Sum.inl) (⊥ : M.Sub Unit) = ⊥ := bot_unique fun x hx => by
    have fst:x (.inl ()) = 0 := congrFun (subIff3.1 (comapSmIff2.1 hx.2)) ()
    refine subIff3.2 (funext fun
      | .inl () => fst
      | .inr () => by rw [comapIffInr.1 (h hx.1), fst, map_zero]; rfl)
  rw [rankMapKer (selA R (Sum.inl:Unit → Unit ⊕ Unit)) G, ker, FMS.rank_bot, add_zero]
/-- 将rank值化为M.mass -/
theorem selLeRfl (f:M.toSMS.saEnd):rank (M := M) (evalNeEqSm f) = M.mass := by
  rw [← sel5 le_rfl, fromEqSm, FMS.mass]
/-- 将RLat.rkDist化为积 -/
theorem subMeet (f g:M.toSMS.saEnd):RLat.rkDist (L := M.Sub (Unit ⊕ Unit)) (evalNeEqSm f) (evalNeEqSm g) =
    2*rank ((⊤ : M.Sub Unit).sub3 (f-g):M.Sub Unit) := by
  have meet := sel5 (M := M) (inf_le_left:evalNeEqSm f ⊓ evalNeEqSm g ≤ evalNeEqSm f)
  have cNePow := rankinf (M := M) (evalNeEqSm f) (evalNeEqSm g)
  have rank := sub6 (f-g) (⊤ : M.Sub Unit)
  rw [selEqSub] at meet
  rw [selLeRfl, selLeRfl, FMS.mass] at cNePow
  rw [top_inf_eq] at rank
  rw [RLat.rkDist, subCardEq, subCardEq]
  linarith
/-- 用基数控制RLat.rel -/
theorem relLeCard (f g:M.toSMS.saEnd) (S:M.Sub ι):RLat.rel (S.sub3 f:M.Sub ι) (S.sub3 g) ≤
    Fintype.card ι*rank ((⊤ : M.Sub Unit).sub3 (f-g):M.Sub Unit) := by
  have le:S.sub3 f ≤ S.sub3 g ⊔ (⊤ : M.Sub ι).sub3 (f-g) := by
    have := addBd11 g (f-g) S
    rw [add_sub_cancel] at this
    exact this.trans (sup_le_sup_left (monotoneLLe _ le_top) _)
  have := (powSucc (M := M) (sup_le le le_sup_left)).trans (addBd38 _ _)
  rw [sub68, subEqCard2] at this
  rw [RLat.relEqSub2, subCardEq, subCardEq]
  linarith
/-- 选取g满足Tendsto -/
theorem exLimSig (f:ℕ → M.toSMS.saEnd)
    (h: ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, rank (Sub.sub3 (f m-f n) (⊤ : M.Sub Unit)) < ε) :
    ∃ g:M.toSMS.saEnd, Tendsto (fun n => rank (Sub.sub3 (f n-g) (⊤ : M.Sub Unit))) atTop (𝓝 0) := by
  obtain ⟨Γ, lim⟩ := RLat.exLimSig (L := M.Sub (Unit ⊕ Unit)) (fun n => evalNeEqSm (f n)) fun ε hε =>
    (h _ (half_pos hε)).imp fun N hN m hm n hn => by linarith [subMeet (f m) (f n), hN m hm n hn]
  have length:rank Γ = M.mass := by
    refine (abs_sub_nonpos.1 (ge_of_tendsto' lim fun n => ?_)).symm
    simpa only [subCardEq, selLeRfl] using RLat.subBd (L := M.Sub _) (evalNeEqSm (f n)) Γ
  have gEqInl:rank (Γ.map (selA R Sum.inl):M.Sub Unit) = M.mass := by
    refine (abs_sub_nonpos.1 (ge_of_tendsto' lim fun n => le_trans ?_ (subBd7 (selA R Sum.inl) _ Γ))).symm
    rw [fromEqSm]
    exact RLat.subBd (L := M.Sub Unit) ⊤ (Γ.map (selA R Sum.inl))
  obtain ⟨g, hg⟩ := inrIff2 Γ gEqInl length
  obtain rfl:Γ = evalNeEqSm g := Sub.ext fun x => (hg x).trans comapIffInr.symm
  simp only [subMeet] at lim
  exact ⟨g, by simpa using lim.const_mul 2⁻¹⟩
end absSubNonpos
end APF.ComplUnion
end
end

/- P.M31590 -/
section
open scoped BigOperators TensorProduct
open Filter
noncomputable section
namespace APF.BasisProd
universe u
variable {K K' F:Type} [Field K] [Field K'] [Field F] [Algebra K K'] [Algebra K F] [Algebra F K']
  [IsScalarTower K F K'] {W:Type u} [AddCommGroup W] [Module K W] {n ι κ:Type} [Fintype n] [DecidableEq n]
/-- 用复合定义coordA -/
def coordA (l:K' →ₗ[K] K):K' ⊗[K] W →ₗ[K] W := (TensorProduct.lid K W).toLinearMap ∘ₗ l.rTensor W
/-- 把纯张量的像写成数乘 -/
@[simp] theorem coord9 (l:K' →ₗ[K] K) (a:K') (w:W):coordA l (a ⊗ₜ[K] w) = l a • w := by simp [coordA]
/-- 对y归纳核对coordA的等式 -/
theorem coordE2 (l:K' →ₗ[K] K) (c:K') (y:K' ⊗[K] W) :
    coordA l (c • y) = coordA (l ∘ₗ LinearMap.mulLeft K c) y := by
  induction y with
  | add y z hy hz => simp [hy, hz]
  | tmul a w => simp [TensorProduct.smul_tmul']
/-- 取ackMem为1 ⊗ₜ x i -/
def ackMem (K':Type) [Field K'] [Algebra K K'] (x:ι → W):ι → K' ⊗[K] W := fun i => 1 ⊗ₜ x i
/-- 用求和定义inj -/
def inj (K':Type) [Field K'] [Algebra K K'] [Algebra F K'] (b:Module.Basis n K F) (x:ι × n → W) :
    ι → K' ⊗[K] W := fun i => ∑ l, algebraMap F K' (b l) ⊗ₜ x (i, l)
/-- 用复合定义natDeg -/
def natDeg (b:Module.Basis n K F) (π:K' →ₗ[F] F) (l:n):K' →ₗ[K] K := b.coord l ∘ₗ π.restrictScalars K
/-- 由coordA构造exMat -/
def exMat (b:Module.Basis n K F) (π:K' →ₗ[F] F) (y:ι → K' ⊗[K] W):ι × n → W :=
  fun p => coordA (natDeg b π p.2) (y p.1)
variable (b:Module.Basis n K F) (π:K' →ₗ[F] F)
omit [Fintype n] [DecidableEq n] in
/-- 推出natDeg b π l a=b.repr (π a) l -/
@[simp] theorem repr7 (l:n) (a:K'):natDeg b π l a = b.repr (π a) l := rfl
omit [IsScalarTower K F K'] [DecidableEq n] in
/-- 逐点证inj保持加法 -/
theorem injMat10 (x x':ι × n → W):inj K' b (x+x') = inj K' b x+inj K' b x' := by
  funext i
  simp [inj, TensorProduct.tmul_add, Finset.sum_add_distrib]
omit [IsScalarTower K F K'] [DecidableEq n] in
/-- 逐点证inj为零 -/
theorem valEqZero239:inj K' b (0:ι × n → W) = 0 := by
  funext i
  simp [inj]
omit [Fintype n] [DecidableEq n] in
/-- 逐点证exMat保持加法 -/
theorem exMat2 (y y':ι → K' ⊗[K] W):exMat b π (y+y') = exMat b π y+exMat b π y' := by
  funext p
  simp [exMat]
omit [Fintype n] [DecidableEq n] in
/-- 逐点证exMat为零 -/
theorem valEqZero283:exMat b π (0:ι → K' ⊗[K] W) = 0 := by
  funext p
  simp [exMat]
omit [IsScalarTower K F K'] [DecidableEq n] in
/-- 逐点，将inj K' b x展开为求和 -/
theorem injEqAlgMap (x:ι × n → W):inj K' b x = ∑ l, algebraMap F K' (b l) • ackMem (K := K) K' fun i => x (i, l) := by
  funext i
  simp [inj, ackMem, TensorProduct.smul_tmul', Algebra.smul_def]
/-- 由Matrix.of构造mat255 -/
def mat255 (b:Module.Basis n K F) (ι:Type) [DecidableEq ι]:Matrix ι (ι × n) F :=
  Matrix.of fun i p => if i = p.1 then b p.2 else 0
omit [IsScalarTower K F K'] [DecidableEq n] in
/-- 逐点，将arAct值化为inj K' b x -/
theorem arEqInj [Fintype ι] [DecidableEq ι] (x:ι × n → W) :
    arAct (K' ⊗[K] W) ((mat255 b ι).map (algebraMap F K')) (ackMem K' x) = inj K' b x := by
  funext i
  simp [arEqSum, mat255, ackMem, inj, Fintype.sum_prod_type, apply_ite (algebraMap F K'), TensorProduct.smul_tmul',
    Algebra.smul_def]
omit [DecidableEq n] in
/-- 逐项，把求和化为代数映射 -/
theorem algMap290 (s:F) (w:W) :
    ∑ l, algebraMap F K' (b l) ⊗ₜ[K] (b.repr s l • w) = algebraMap F K' s ⊗ₜ[K] w := by
  conv_rhs => rw [← b.sum_repr s, map_sum, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← TensorProduct.smul_tmul, Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
/-- 逐项证inj与arAct换序 -/
theorem injEqAct [Fintype ι] (t:Matrix κ ι F) (x:ι × n → W) :
    inj K' b (arAct W (mat179 b t) x) = arAct (K' ⊗[K] W) (t.map (algebraMap F K')) (inj K' b x) := by
  funext k
  simp only [inj, arEqSum, matEqRepr, TensorProduct.tmul_sum, Fintype.sum_prod_type, Matrix.map_apply,
    Finset.smul_sum, TensorProduct.smul_tmul', smul_eq_mul, ← map_mul, ← algMap290 b (t k _*_)]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
/-- 归纳，将coordA展开为求和 -/
theorem coordEqLeftMat (s:F) (y:K' ⊗[K] W) (l:n) :
    coordA (natDeg b π l) (algebraMap F K' s • y) = ∑ m, Algebra.leftMulMatrix b s l m • coordA (natDeg b π m) y := by
  induction y with
  | add y z hy hz => simp only [smul_add, map_add, hy, hz, Finset.sum_add_distrib]
  | tmul a w =>
    simp only [TensorProduct.smul_tmul', coord9, repr7, algebraMap_smul, map_smul, smul_smul,
      ← Finset.sum_smul, smul_eq_mul]
    rw [← Algebra.leftMulMatrix_mulVec_repr]
    rfl
/-- 逐点证exMat与arAct换序 -/
theorem exMatEqAct [Fintype ι] (t:Matrix κ ι F) (y:ι → K' ⊗[K] W) :
    exMat b π (arAct (K' ⊗[K] W) (t.map (algebraMap F K')) y) = arAct W (mat179 b t) (exMat b π y) := by
  funext p
  simp only [exMat, arEqSum, map_sum, Matrix.map_apply, coordEqLeftMat, mat179, Matrix.of_apply,
    Fintype.sum_prod_type]
/-- 逐点得exMat b π (inj K' b x)=x -/
theorem exMatEqX (h:π 1 = 1) (x:ι × n → W):exMat b π (inj K' b x) = x := by
  funext p
  have e: ∀ s:F, π (algebraMap F K' s) = s := fun s => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h, smul_eq_mul, mul_one]
  simp [exMat, inj, e, Finsupp.single_apply]
/-- 选取π使π 1=1 -/
theorem algMap55 (F K':Type) [Field F] [Field K'] [Algebra F K']: ∃ π:K' →ₗ[F] F, π 1 = 1 :=
  Module.Projective.exists_dual_eq_one F (one_ne_zero:(1:K') ≠ 0)
omit [DecidableEq n] in
/-- 归纳证最终满足二重和条件 -/
theorem algEqY {J:Type} (c:Module.Basis J F K') (y:K' ⊗[K] W): ∀ᶠ s:Finset J in atTop,
    ∑ j ∈ s, c j • ∑ l, algebraMap F K' (b l) ⊗ₜ[K] coordA (natDeg b (c.coord j) l) y = y := by
  induction y with
  | add y z hy hz =>
    filter_upwards [hy, hz] with s e e'
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, smul_add, e, e']
  | tmul a w =>
    filter_upwards [eventually_ge_atTop (c.repr a).support] with s hs
    simp only [coord9, repr7, algMap290, TensorProduct.smul_tmul', ← TensorProduct.sum_tmul]
    congr 1
    conv_rhs => rw [← c.linearCombination_repr a, Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ hs _ (by simp)]
    simp [Algebra.smul_def, mul_comm]
omit [DecidableEq n] in
/-- 逐点得y∈S -/
theorem yMemS [Finite ι] {S:Submodule K' (ι → K' ⊗[K] W)} {y:ι → K' ⊗[K] W}
    (h: ∀ π:K' →ₗ[F] F, inj K' b (exMat b π y) ∈ S):y ∈ S := by
  let c := Module.Basis.ofVectorSpace F K'
  obtain ⟨s, hs⟩ := (eventually_all.2 fun i => algEqY b c (y i)).exists
  have e: ∑ j ∈ s, c j • inj K' b (exMat b (c.coord j) y) = y := funext fun i => by
    rw [← hs i, Finset.sum_apply]
    rfl
  rw [← e]
  exact S.sum_mem fun j _ => S.smul_mem _ (h _)
end APF.BasisProd
end
end

/- P.M44535 -/
section
open scoped BigOperators TensorProduct
noncomputable section
namespace APF.BasisProd
open SMS
universe u
variable {K K' F:Type} [Field K] [Field K'] [Field F] [Algebra K K'] [Algebra K F] [Algebra F K']
  [IsScalarTower K F K'] {n ι κ:Type} [Fintype n] [DecidableEq n] [Fintype ι] [Fintype κ]
/-- 用条件集定义toAffPt -/
def toAffPt (K':Type) [Field K'] [Algebra K K'] {W:Type u} [AddCommGroup W] [Module K W]
    (A:Submodule K (ι → W)):Submodule K' (ι → K' ⊗[K] W) := {
  carrier := {y | ∀ l:K' →ₗ[K] K, (fun i => coordA l (y i)) ∈ A}, add_mem' ha hb l := by simp only [Pi.add_apply, map_add]; exact A.add_mem (ha l) (hb l)
  zero_mem' l := by simp only [Pi.zero_apply, map_zero]; exact A.zero_mem
  smul_mem' c y hy l := by simpa only [Pi.smul_apply, coordE2] using hy _ }
omit [Fintype ι] in
/-- 化简得ackMem K' x∈toAffPt K' A -/
theorem ackMemMem3 {W:Type u} [AddCommGroup W] [Module K W] {A:Submodule K (ι → W)} {x:ι → W} (hx:x ∈ A) :
    ackMem K' x ∈ toAffPt K' A := fun l => by simp only [ackMem, coord9]; exact A.smul_mem (l 1) hx
/-- 要求SMSRet含xMemU及ret_mem -/
structure SMSRet {M:SMS.{u} K} (b:Module.Basis n K F) (S:Submodule K' (ι → K' ⊗[K] M.W))
    (X:M.Sub (ι × n)):Prop where
  xMemU: ∀ x ∈ X.1, inj K' b x ∈ S
  ret_mem: ∀ y ∈ S, ∀ π:K' →ₗ[F] F, exMat b π y ∈ X.1
namespace SMSRet
section PP
variable {M:SMS.{u} K} {b:Module.Basis n K F} {S S':Submodule K' (ι → K' ⊗[K] M.W)} {X X':M.Sub (ι × n)}
  {T:Submodule K' (κ → K' ⊗[K] M.W)} {Y:M.Sub (κ × n)}
/-- 改写得S≤S'↔X≤X' -/
theorem valIffComap (h:SMSRet b S X) (h':SMSRet b S' X'):S ≤ S' ↔ X ≤ X' := by
  refine ⟨fun l x hx => ?_, fun l y hy => yMemS b fun π => h'.xMemU _ (l (h.ret_mem y hy π))⟩
  obtain ⟨π, hπ⟩ := algMap55 F K'
  rw [← exMatEqX b π hπ x]
  exact h'.ret_mem _ (l (h.xMemU x hx)) π
/-- 双向比较得S=S' -/
theorem hcEq2 (h:SMSRet b S X) (h':SMSRet b S' X):S = S' :=
  le_antisymm ((h.valIffComap h').2 le_rfl) ((h'.valIffComap h).2 le_rfl)
/-- 双向比较得X=X' -/
theorem someHcEq (h:SMSRet b S X) (h':SMSRet b S X'):X = X' :=
  le_antisymm ((h.valIffComap h').1 le_rfl) ((h'.valIffComap h).1 le_rfl)
omit [DecidableEq n] in
/-- 用zero_mem推出SMSRet -/
theorem numEqOne (b:Module.Basis n K F):SMSRet b (⊥ : Submodule K' (ι → K' ⊗[K] M.W)) ⊥ :=
  ⟨fun x hx => by rw [Sub.subIff3.1 hx, valEqZero239]; exact zero_mem _,
    fun y hy π => by rw [(Submodule.mem_bot _).1 hy, valEqZero283]; exact zero_mem _⟩
omit [DecidableEq n] in
/-- 推出SMSRet b (S⊓S') (X⊓X') -/
theorem degLeN (h:SMSRet b S X) (h':SMSRet b S' X'):SMSRet b (S ⊓ S') (X ⊓ X') :=
  ⟨fun x hx => ⟨h.xMemU x hx.1, h'.xMemU x hx.2⟩, fun y hy π => ⟨h.ret_mem y hy.1 π, h'.ret_mem y hy.2 π⟩⟩
omit [DecidableEq n] in
/-- 改写得SMSRet b (S⊔S') (X⊔X') -/
theorem smEqTop (h:SMSRet b S X) (h':SMSRet b S' X'):SMSRet b (S ⊔ S') (X ⊔ X') := by
  refine ⟨fun x hx => ?_, fun y hy π => ?_⟩
  · obtain ⟨a, ha, a', ha', rfl⟩ := Sub.addIff3.1 hx
    rw [injMat10]
    exact Submodule.add_mem_sup (h.xMemU a ha) (h'.xMemU a' ha')
  · obtain ⟨a, ha, a', ha', rfl⟩ := Submodule.mem_sup.1 hy
    rw [exMat2]
    exact Submodule.add_mem_sup (h.ret_mem a ha π) (h'.ret_mem a' ha' π)
/-- 按定义证映射保持SMSRet -/
theorem map (h:SMSRet b S X) (t:Matrix κ ι F) :
    SMSRet b (S.map (arAct _ (t.map (algebraMap F K')))) (X.map (mat179 b t)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, h.xMemU x hx, (injEqAct b t x).symm⟩
  · rintro _ ⟨y, hy, rfl⟩ π
    exact ⟨_, h.ret_mem y hy π, (exMatEqAct b π t y).symm⟩
/-- 取逆像保持SMSRet -/
theorem comapSm (h:SMSRet b T Y) (t:Matrix κ ι F) :
    SMSRet b (T.comap (arAct _ (t.map (algebraMap F K')))) (Y.comap (mat179 b t)) :=
  ⟨fun x hx => by rw [Submodule.mem_comap, ← injEqAct]; exact h.xMemU _ hx,
    fun y hy π => by rw [Sub.sysActIff, ← exMatEqAct]; exact h.ret_mem _ hy π⟩
omit [DecidableEq n] in
/-- 用sum_mem推出SMSRet -/
theorem toAffPt (b:Module.Basis n K F) (A:M.Sub ι):SMSRet b (toAffPt K' A.1) (Sub.pi fun _:n => A) := by
  refine ⟨fun x hx => ?_, fun y hy π => Sub.smsIff.2 fun l => hy (natDeg b π l)⟩
  rw [injEqAlgMap]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (ackMemMem3 (Sub.smsIff.1 hx l))
omit [DecidableEq n] in
/-- 双向比较，把S化为代数映射 -/
theorem uEqSm [DecidableEq ι] (h:SMSRet b S X) :
    S = (BasisProd.toAffPt K' X.1).map (arAct _ ((mat255 b ι).map (algebraMap F K'))) := by
  refine le_antisymm (fun y hy => yMemS b fun π => ?_) ?_
  · exact Submodule.mem_map.2 ⟨_, ackMemMem3 (h.ret_mem y hy π), arEqInj b _⟩
  · rw [Submodule.map_le_iff_le_comap]
    refine fun y hy => yMemS b fun π => ?_
    rw [injEqAlgMap]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    rw [Submodule.mem_comap, arEqInj]
    exact h.xMemU _ (hy (natDeg b π l))
end PP
/-- 选取Y满足SMSRet -/
theorem up {M:FMS.{u} K} {E m:Type} [Field E] [Algebra K E] [Algebra E K'] [IsScalarTower K E K'] [Fintype m]
    [DecidableEq m] {b:Module.Basis n K F} {S:Submodule K' (ι → K' ⊗[K] M.W)} {X:M.Sub (ι × n)}
    (h:SMSRet b S X) (φ:F →ₐ[K] E) (hφ: ∀ s, algebraMap E K' (φ s) = algebraMap F K' s)
    (c:Module.Basis m K E) :
    ∃ Y:M.Sub (ι × m), SMSRet c S Y ∧ Fintype.card n*FMS.rank Y = Fintype.card m*FMS.rank X := by
  classical
  have hX:(Sub.pi fun _:n => X).map (mat179 b (mat255 b ι)) = X :=
    ((toAffPt b X).map (mat255 b ι)).someHcEq (by rwa [← h.uEqSm])
  have e:((mat255 b ι).map φ).map (algebraMap E K') = (mat255 b ι).map (algebraMap F K') :=
    Matrix.ext fun _ _ => hφ _
  have hY := (toAffPt (K' := K') c X).map ((mat255 b ι).map φ)
  rw [e, ← h.uEqSm] at hY
  exact ⟨_, hY, by rw [card43 φ b c, hX]⟩
end SMSRet
section Bc
variable {M:SMS.{u} K}
/-- 逐点证toAffPt保持交 -/
theorem smForallAndEq (A B:M.Sub ι):toAffPt K' (A ⊓ B).1 = toAffPt K' A.1 ⊓ toAffPt K' B.1 :=
  Submodule.ext fun _ => forall_and
/-- 子模系中toAffPt为顶元 -/
theorem subEqTop16:toAffPt K' (⊤ : M.Sub ι).1 = ⊤ := top_unique fun _ _ _ => trivial
/-- 改写证toAffPt为底元 -/
theorem subEqBot15:toAffPt K' (⊥ : M.Sub ι).1 = ⊥ := by
  have h := SMSRet.toAffPt (K' := K') (.singleton Unit K) (⊥ : M.Sub ι)
  rw [Sub.subEqBot10] at h
  exact h.hcEq2 (.numEqOne _)
/-- 证明toAffPt保持并 -/
theorem subEq2 (A B:M.Sub ι):toAffPt K' (A ⊔ B).1 = toAffPt K' A.1 ⊔ toAffPt K' B.1 := by
  have h := SMSRet.toAffPt (K' := K') (.singleton Unit K) (A ⊔ B)
  rw [Sub.sub10] at h
  exact h.hcEq2 ((SMSRet.toAffPt _ A).smEqTop (.toAffPt _ B))
/-- 把toAffPt化为代数映射 -/
theorem arAct57 (t:Matrix κ ι K) (A:M.Sub ι) :
    toAffPt K' (A.map t).1 = (toAffPt K' A.1).map (arAct _ (t.map (algebraMap K K'))) := by
  have h := (SMSRet.toAffPt (K' := K') (.singleton Unit K) A).map (t.map (algebraMap K K))
  rw [mat234, subE30] at h
  exact (SMSRet.toAffPt _ _).hcEq2 h
/-- 逐点，把toAffPt化为代数映射 -/
theorem comapEqComap2 (t:Matrix κ ι K) (B:M.Sub κ) :
    toAffPt K' (B.comap t).1 = (toAffPt K' B.1).comap (arAct _ (t.map (algebraMap K K'))) := by
  refine Submodule.ext fun y => forall_congr' fun l => iff_of_eq (congrArg (· ∈ B.1) (funext fun k => ?_))
  simp [arEqSum]
end Bc
end APF.BasisProd
end
end

/- P.M49735 -/
section
open scoped BigOperators TensorProduct ENNReal
noncomputable section
namespace APF.BasisProd
open SMS FMS
universe u
variable {K K':Type} [Field K] [Field K'] [Algebra K K'] {ι κ:Type}
/-- 选取F控制F₀ -/
theorem algEqZero2 [Algebra.IsAlgebraic K K'] [Finite ι] [Finite κ] (t:Matrix κ ι K')
    (F₀:IntermediateField K K') [FiniteDimensional K F₀] :
    ∃ (F:IntermediateField K K') (_:FiniteDimensional K F) (s:Matrix κ ι F), F₀ ≤ F ∧ s.map F.val = t := by
  let T:Set K' := Set.range fun p:κ × ι => t p.1 p.2
  have:FiniteDimensional K (IntermediateField.adjoin K T) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have mem: ∀ k i, t k i ∈ F₀ ⊔ IntermediateField.adjoin K T := fun k i =>
    (le_sup_right:_ ≤ F₀ ⊔ _) (IntermediateField.subset_adjoin K T ⟨(k, i), rfl⟩)
  exact ⟨F₀ ⊔ .adjoin K T, inferInstance, Matrix.of fun k i => ⟨t k i, mem k i⟩, le_sup_left, rfl⟩
/-- 要求存在F使SMSRet b S X -/
def TendstoPush (M:SMS.{u} K) (S:Submodule K' (ι → K' ⊗[K] M.W)):Prop :=
  ∃ (F:IntermediateField K K') (n:Type) (_:Fintype n) (_:DecidableEq n) (b:Module.Basis n K F)
    (X:M.Sub (ι × n)), SMSRet b S X
/-- 子模系中有TendstoPush M S -/
theorem SMSRet.ofBasisA {M:SMS.{u} K} {F:IntermediateField K K'} {n:Type} [Fintype n] [DecidableEq n]
    {b:Module.Basis n K F} {S:Submodule K' (ι → K' ⊗[K] M.W)} {X:M.Sub (ι × n)} (h:SMSRet b S X) :
    TendstoPush M S := ⟨F, n, _, inferInstance, b, X, h⟩
variable {M:FMS.{u} K} [Fintype ι] [Fintype κ]
/-- 用基数控制0:ℝ -/
theorem cardPos {F n:Type} [Field F] [Algebra K F] [Fintype n] (b:Module.Basis n K F) :
    (0:ℝ) < Fintype.card n := by
  have := b.index_nonempty
  exact_mod_cast Fintype.card_pos
/-- 分类证使rank X与基数相等 -/
theorem surjEqRel (S:Submodule K' (ι → K' ⊗[K] M.W)): ∃ r:ℝ,
    ∀ (F:IntermediateField K K') (n:Type) [Fintype n] [DecidableEq n] (b:Module.Basis n K F)
      (X:M.Sub (ι × n)), SMSRet b S X → rank X = Fintype.card n*r := by
  by_cases hS:TendstoPush M.toSMS S
  swap
  · exact ⟨0, fun _ _ _ _ _ _ h => (hS h.ofBasisA).elim⟩
  obtain ⟨F₀, n₀, _, _, b₀, X₀, h₀⟩ := hS
  refine ⟨rank (M := M) X₀/Fintype.card n₀, fun F n _ _ b X h => ?_⟩
  have:FiniteDimensional K F₀ := .of_basis b₀
  have:FiniteDimensional K F := .of_basis b
  let c := Module.finBasis K (F₀ ⊔ F:IntermediateField K K')
  obtain ⟨Y₀, k₀, e₀⟩ := h₀.up (IntermediateField.inclusion le_sup_left) (fun _ => rfl) c
  obtain ⟨Y, k, e⟩ := h.up (IntermediateField.inclusion le_sup_right) (fun _ => rfl) c
  cases k₀.someHcEq k
  have := cardPos b₀
  rw [← mul_div_assoc, eq_div_iff this.ne']
  refine mul_left_cancel₀ (cardPos c).ne' ?_
  linear_combination Fintype.card n*e₀-Fintype.card n₀*e
/-- 取值为(surjEqRel S).choose -/
def lengthA (S:Submodule K' (ι → K' ⊗[K] M.W)):ℝ := (surjEqRel S).choose
/-- 推出rank X=Fintype.card n*lengthA S -/
theorem SMSRet.rel11 {F:IntermediateField K K'} {n:Type} [Fintype n] [DecidableEq n] {b:Module.Basis n K F}
    {S:Submodule K' (ι → K' ⊗[K] M.W)} {X:M.Sub (ι × n)} (h:SMSRet b S X) :
    rank X = Fintype.card n*lengthA S := (surjEqRel S).choose_spec F n b X h
variable [Algebra.IsAlgebraic K K']
/-- 选取F满足SMSRet -/
theorem polyNeNum {S:Submodule K' (ι → K' ⊗[K] M.W)} {T:Submodule K' (κ → K' ⊗[K] M.W)}
    (hS:TendstoPush M.toSMS S) (hT:TendstoPush M.toSMS T) (t:Matrix κ ι K') :
    ∃ (F:IntermediateField K K') (n:Type) (_:Fintype n) (_:DecidableEq n) (b:Module.Basis n K F)
      (X:M.Sub (ι × n)) (Y:M.Sub (κ × n)) (s:Matrix κ ι F),
      SMSRet b S X ∧ SMSRet b T Y ∧ s.map (algebraMap F K') = t := by
  obtain ⟨F₁, n₁, _, _, b₁, X₁, h₁⟩ := hS
  obtain ⟨F₂, n₂, _, _, b₂, X₂, h₂⟩ := hT
  have:FiniteDimensional K F₁ := .of_basis b₁
  have:FiniteDimensional K F₂ := .of_basis b₂
  obtain ⟨F, _, s, le, e⟩ := algEqZero2 t (F₁ ⊔ F₂)
  let c := Module.finBasis K F
  obtain ⟨X, hX, -⟩ := h₁.up (IntermediateField.inclusion (le_sup_left.trans le)) (fun _ => rfl) c
  obtain ⟨Y, hY, -⟩ := h₂.up (IntermediateField.inclusion (le_sup_right.trans le)) (fun _ => rfl) c
  exact ⟨F, _, _, inferInstance, c, X, Y, s, hX, hY, e⟩
omit [Algebra.IsAlgebraic K K'] in
/-- 推出TendstoPush M (toAffPt K' A.1) -/
theorem finMid2 {M:SMS.{u} K} (A:M.Sub ι):TendstoPush M (toAffPt K' A.1) :=
  (SMSRet.toAffPt (Module.finBasis K (⊥ : IntermediateField K K')) A).ofBasisA
/-- 构造SmBotInfBotMem所需见证 -/
theorem botBasisGt (M:FMS.{u} K):SmBotInfBotMem K' (K' ⊗[K] M.W) fun _ => {S | TendstoPush M.toSMS S} where
  bot_mem _ _ := (SMSRet.numEqOne (Module.finBasis K (⊥ : IntermediateField K K'))).ofBasisA
  inf_mem hA hB := by
    obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := polyNeNum hA hB 0
    exact (hX.degLeN hY).ofBasisA
  sup_mem hA hB := by
    obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := polyNeNum hA hB 0
    exact (hX.smEqTop hY).ofBasisA
  map_mem t _ hA := by
    obtain ⟨F, n, _, _, b, X, -, s, hX, -, rfl⟩ := polyNeNum hA (finMid2 ⊥) t
    exact (hX.map s).ofBasisA
  aMemComap t _ hB := by
    obtain ⟨F, n, _, _, b, -, Y, s, -, hY, rfl⟩ := polyNeNum (finMid2 ⊥) hB t
    exact (hY.comapSm s).ofBasisA
variable (K') in
/-- 由SMS.srMap构造sms20 -/
def sms20 (M:FMS.{u} K):SMS.{u} K' := SMS.srMap (K' ⊗[K] M.W) (fun _ => {S | TendstoPush M.toSMS S}) (botBasisGt M)
/-- 比较lengthA在S.1和T.1处 -/
theorem relLeLeLeft {S T:(sms20 K' M).Sub ι} (h:S ≤ T):lengthA (M := M) S.1 ≤ lengthA (M := M) T.1 := by
  obtain ⟨F, n, _, _, b, X, Y, -, hX, hY, -⟩ := polyNeNum S.2 T.2 0
  have := powSucc ((hX.valIffComap hY).1 h)
  rw [hX.rel11, hY.rel11] at this
  exact le_of_mul_le_mul_left this (cardPos b)
/-- 由同余性证lengthA保持减法 -/
theorem comapReal (t:Matrix κ ι K') (S:(sms20 K' M).Sub ι) (T:(sms20 K' M).Sub κ) :
    lengthA (M := M) (S.map t ⊔ T).1-lengthA (M := M) T.1 = lengthA (M := M) S.1-lengthA (M := M) (S ⊓ T.comap t).1 := by
  obtain ⟨F, n, _, _, b, X, Y, s, hX, hY, rfl⟩ := polyNeNum S.2 T.2 t
  have e := congrArg ENNReal.toReal (M.rel_map (mat179 b s) X Y)
  rw [relEqSub le_sup_right, ← M.rel_inf, relEqSub inf_le_left, ((hX.map s).smEqTop hY).rel11,
    (hX.degLeN (hY.comapSm s)).rel11, hX.rel11, hY.rel11, ← mul_sub, ← mul_sub] at e
  exact mul_left_cancel₀ (cardPos b).ne' e
/-- 改写验证SMSMap2 -/
theorem smsGtReal (M:FMS.{u} K):SMSMap2 (sms20 K' M)
    fun S T => ENNReal.ofReal (lengthA (M := M) S.1-lengthA (M := M) (S ⊓ T).1) where
  relEqZero h := by rw [inf_eq_left.2 h, sub_self, ENNReal.ofReal_zero]
  hRelE A B := by rw [← inf_assoc, inf_idem]
  rel_add h h' := by
    rw [inf_eq_right.2 h, inf_eq_right.2 h', inf_eq_right.2 (h.trans h'),
      ← ENNReal.ofReal_add (sub_nonneg.2 (relLeLeLeft h')) (sub_nonneg.2 (relLeLeLeft h)), sub_add_sub_cancel]
  rel_map t A B := by rw [inf_eq_right.2 le_sup_right, comapReal]
variable (K') in
/-- 由MSys.srMap构造smsReal -/
def smsReal (M:FMS.{u} K):MSys.{u} K' :=
  MSys.srMap (sms20 K' M) (fun S T => ENNReal.ofReal (lengthA (M := M) S.1-lengthA (M := M) (S ⊓ T).1)) (smsGtReal M)
variable (K') in
/-- 由A和B构造bddHomSub4 -/
def bddHomSub4 (M:FMS.{u} K) (ι:Type) [Fintype ι]:BoundedLatticeHom (M.Sub ι) ((smsReal K' M).toSMS.Sub ι) where
  toFun A := ⟨toAffPt K' A.1, finMid2 A⟩
  map_sup' A B := Subtype.ext (subEq2 A B)
  map_inf' A B := Subtype.ext (smForallAndEq A B)
  map_top' := Subtype.ext (subEqTop16 (M := M.toSMS))
  map_bot' := Subtype.ext (subEqBot15 (M := M.toSMS))
/-- 把bddHomSub4化为代数映射 -/
theorem algMap119 (t:Matrix κ ι K) (A:M.Sub ι) :
    bddHomSub4 K' M κ (A.map t) = (bddHomSub4 K' M ι A).map (t.map (algebraMap K K')) := Subtype.ext (arAct57 t A)
/-- 把bddHomSub4化为代数映射 -/
theorem comapSm39 (t:Matrix κ ι K) (B:M.Sub κ) :
    bddHomSub4 K' M ι (B.comap t) = (bddHomSub4 K' M κ B).comap (t.map (algebraMap K K')) := Subtype.ext (comapEqComap2 t B)
/-- 将card的底元值化为rank -/
theorem card87 {F:IntermediateField K K'} {n:Type} [Fintype n] [DecidableEq n] {b:Module.Basis n K F}
    {S:(smsReal K' M).toSMS.Sub ι} {X:M.Sub (ι × n)} (h:SMSRet b S.1 X) :
    Fintype.card n*((smsReal K' M).rel S ⊥).toReal = rank X := by
  have h₀:lengthA (M := M) (⊥ : (sms20 K' M).Sub ι).1 = 0 :=
    (mul_eq_zero.1 ((SMSRet.numEqOne b).rel11.symm.trans FMS.rank_bot)).resolve_left (cardPos b).ne'
  have h₁:lengthA (M := M) (⊥ : (sms20 K' M).Sub ι).1 ≤ lengthA (M := M) S.1 := relLeLeLeft (bot_le (a := S))
  rw [h.rel11]
  change _*(ENNReal.ofReal (lengthA (M := M) S.1-lengthA (M := M) (S ⊓ ⊥).1)).toReal = _
  rw [inf_bot_eq]
  exact congrArg _ ((ENNReal.toReal_ofReal (sub_nonneg.2 h₁)).trans (by rw [h₀, sub_zero]))
/-- 将card的底元值化为rank -/
theorem card51 {F:IntermediateField K K'} {n:Type} [Fintype n] [DecidableEq n] (b:Module.Basis n K F)
    (t:Matrix κ ι F) (A:M.Sub ι) :
    Fintype.card n*((smsReal K' M).rel ((bddHomSub4 K' M ι A).map (t.map F.val)) ⊥).toReal =
      rank (M := M) ((Sub.pi fun _:n => A).map (mat179 b t)) := card87 ((SMSRet.toAffPt b A).map t)
/-- 把实数值化为rank A -/
theorem rel50 (A:M.Sub ι):((smsReal K' M).rel (bddHomSub4 K' M ι A) ⊥).toReal = rank A := by
  let b := Module.finBasis K (⊥ : IntermediateField K K')
  refine mul_left_cancel₀ (cardPos b).ne' ?_
  rw [card87 (S := bddHomSub4 K' M ι A) (SMSRet.toAffPt b A), smsEqSum]
  simp
/-- 选取矩阵实现S等式 -/
theorem sE24 (S:(smsReal K' M).toSMS.Sub ι) :
    ∃ (κ:Type) (_:Fintype κ) (A:M.Sub κ) (t:Matrix ι κ K'), S = (bddHomSub4 K' M κ A).map t := by
  classical
  obtain ⟨F, n, _, _, b, X, h⟩ := S.2
  exact ⟨ι × n, inferInstance, X, _, Subtype.ext h.uEqSm⟩
/-- 推出(smsReal K' M).rel S T≠∞ -/
theorem relNe (S T:(smsReal K' M).toSMS.Sub ι):(smsReal K' M).rel S T ≠ ∞ := ENNReal.ofReal_ne_top
end APF.BasisProd
end
end

/- P.M11313 -/
section
open Filter Topology
noncomputable section
namespace APF.UFLeLim
universe u
open FMS
variable {R:Type} [CommRing R] {I:Type} {𝒰:Ultrafilter I} {M M':I → FMS.{u} R} {N N':FMS.{u} R}
  (U:UFProd 𝒰 M N) {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 由单调性比较U'.idlInc的取值 -/
theorem idealBd5 (U':UFProd 𝒰 M' N') {φ: ∀ i, (M i).toSMS.Hom (M' i).toSMS}
    (h: ∀ᶠ i in (𝒰:Filter I), SubAppH (φ i)) {S T: ∀ i, (M i).Sub ι} (l:U.idlInc S ≤ U.idlInc T) :
    U'.idlInc (fun i => (φ i).app ι (S i)) ≤ U'.idlInc fun i => (φ i).app ι (T i) :=
  (U'.sub35 ι).clsIffTendsto.2 <| ((U.sub35 ι).clsIffTendsto.1 l).congr' <|
    h.mono fun i hi => (hi.relA7 (S i) (T i)).symm
/-- 双向比较核对U'.idlInc的等式 -/
theorem idealInc19 (U':UFProd 𝒰 M' N') {φ: ∀ i, (M i).toSMS.Hom (M' i).toSMS}
    (h: ∀ᶠ i in (𝒰:Filter I), SubAppH (φ i)) {S T: ∀ i, (M i).Sub ι} (e:U.idlInc S = U.idlInc T) :
    U'.idlInc (fun i => (φ i).app ι (S i)) = U'.idlInc fun i => (φ i).app ι (T i) :=
  le_antisymm (idealBd5 U U' h e.le) (idealBd5 U U' h e.ge)
end APF.UFLeLim
end
end

/- P.M48381 -/
section
open scoped ENNReal BigOperators
noncomputable section
namespace APF
universe u
/-- 逐点证fun与arAct换序 -/
theorem arAct46 {R:Type} [CommRing R] {W:Type u} [AddCommGroup W] [Module R W] {ι κ J:Type}
    [Fintype ι] [Fintype J] [DecidableEq J] (t:J → Matrix κ ι R) (x:ι × J → W) (j:J) :
    (fun k => arAct W (Matrix.blockDiagonal t) x (k, j)) = arAct W (t j) fun i => x (i, j) := by
  funext k
  simp [arEqSum, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]
namespace SMS.Sub
variable {R:Type} [CommRing R] {M:SMS.{u} R} {ι κ J:Type} [Fintype ι] [Fintype κ] [Fintype J]
/-- 按定义，把映射化为pi -/
theorem prodSubmsId3 [DecidableEq J] (t:J → Matrix κ ι R) (A:J → M.Sub ι) :
    (pi A).map (Matrix.blockDiagonal t) = pi fun j => (A j).map (t j) := by
  refine aEqB fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact smsIff.2 fun j => ⟨_, smsIff.1 hx j, (arAct46 t x j).symm⟩
  · choose x hx e using smsIff.1 hy
    refine ⟨fun p => x p.2 p.1, smsIff.2 hx, funext fun p => ?_⟩
    exact (congrFun (arAct46 t _ p.2) p.1).trans (congrFun (e p.2) p.1)
/-- 把逆像化为pi -/
theorem prodSubmsId2 [DecidableEq J] (t:J → Matrix κ ι R) (B:J → M.Sub κ) :
    (pi B).comap (Matrix.blockDiagonal t) = pi fun j => (B j).comap (t j) :=
  aEqB fun x => by simp only [sysActIff, smsIff, arAct46]
omit [Fintype κ] in
/-- 逐点证arAct属于V.1 -/
theorem arActMem {t:Matrix κ ι R} {x:ι → M.W} {U:ι → M.Sub Unit} {V:M.Sub Unit} (k:κ)
    (hx: ∀ i, (fun _:Unit => x i) ∈ (U i).1) (h: ∀ i, (U i).map (t k i • (1:Matrix Unit Unit R)) ≤ V) :
    (fun _:Unit => arAct M.W t x k) ∈ V.1 := by
  have:(fun _:Unit => arAct M.W t x k) = ∑ i, arAct M.W (t k i • (1:Matrix Unit Unit R)) fun _ => x i := by
    funext; simp [arEqSum]
  rw [this]
  exact V.1.sum_mem fun i _ => h i ⟨_, hx i, rfl⟩
end SMS.Sub
namespace MSys
variable {R:Type} [CommRing R] (M:MSys.{u} R) {ι J:Type} [Fintype ι] [Fintype J]
open SMS SMS.Sub
/-- 用M.rel控制和式 -/
theorem relBd50 (U:M.toSMS.Sub Unit) (V:J → M.toSMS.Sub Unit) {X:M.toSMS.Sub J}
    (h: ∀ x ∈ X.1, ∀ j, (fun _:Unit => x j) ∈ (V j).1): ∑ j, M.rel U (V j) ≤ M.rel (U.pow J) X := by
  rw [← M.rel12 fun _ => U]
  refine le_trans ?_ (M.relBd5 (mat76 R (Prod.snd:Unit × J → J)) _ _)
  refine (M.relBd3 (fun y hy => ?_) _).trans (M.relBd _ ?_)
  · exact ⟨fun j => y ((), j), evalSm3.2 (smsIff.1 hy), arAct19 _ _⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [arAct19]
    exact smsIff.2 (h x hx)
end MSys
end APF
end
end

/- P.M67367 -/
section
open scoped ENNReal
noncomputable section
namespace APF.FlatR.InfPre
open SMS SMS.Sub MapIffInf
variable {M:CMS.{0} ℚ} {A B:M.toSMS.Sub Unit} {h:B ≤ A} {hfin:M.rel A B ≠ ∞}
  {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 定义evalEqZero3 -/
def evalEqZero3 (T:(M.sNeMass A B h hfin).Sub ι):M.toSMS.Sub ι := (up ι).symm (CMS.lift T)
/-- 由S和l构造sub8 -/
def sub8 (h:B ≤ A) (hfin:M.rel A B ≠ ∞) (ι:Type) [Fintype ι]:M.toSMS.Sub ι →o (M.sNeMass A B h hfin).Sub ι where
  toFun S := CMS.rkBd h hfin (up ι S)
  monotone' _ _ l := CMS.rkBdBd3 ((up ι).monotone l)
/-- 将up值化为CMS.lift T -/
theorem lift13 (T:(M.sNeMass A B h hfin).Sub ι):up ι (evalEqZero3 T) = CMS.lift T := (up ι).apply_symm_apply _
/-- 子模系中evalEqZero3为单射 -/
theorem injSub:Function.Injective (evalEqZero3:(M.sNeMass A B h hfin).Sub ι → M.toSMS.Sub ι) :=
  (up ι).symm.injective.comp CMS.injGtCommute
/-- 证明evalEqZero3保持交 -/
theorem above2 (S T:(M.sNeMass A B h hfin).Sub ι):evalEqZero3 (S ⊓ T) = evalEqZero3 S ⊓ evalEqZero3 T :=
  (congrArg (up ι).symm (CMS.infEqRk S T)).trans ((up ι).symm.map_inf _ _)
/-- 证明evalEqZero3保持并 -/
theorem aboveE (S T:(M.sNeMass A B h hfin).Sub ι):evalEqZero3 (S ⊔ T) = evalEqZero3 S ⊔ evalEqZero3 T :=
  (congrArg (up ι).symm (CMS.lift3 S T)).trans ((up ι).symm.map_sup _ _)
/-- 将evalEqZero3的顶元值化为pow -/
theorem subEqSucc:evalEqZero3 (⊤ : (M.sNeMass A B h hfin).Sub ι) = A.pow ι :=
  (up ι).symm_apply_eq.2 (CMS.liftEqCastSucc.trans (powLeAdd3 A).symm)
/-- 将evalEqZero3的底元值化为pow -/
theorem aboveEqLow:evalEqZero3 (⊥ : (M.sNeMass A B h hfin).Sub ι) = B.pow ι :=
  (up ι).symm_apply_eq.2 (CMS.liftEqSucc.trans (powLeAdd3 B).symm)
/-- 将evalEqZero3化为并 -/
theorem subE7 (t:Matrix κ ι ℚ) (S:(M.sNeMass A B h hfin).Sub ι) :
    evalEqZero3 (S.map t:(M.sNeMass A B h hfin).Sub κ) = (evalEqZero3 S).map t ⊔ B.pow κ :=
  (up κ).symm_apply_eq.2 <| (CMS.liftIdL t S).trans <| by rw [OrderIso.map_sup, mapMat4, powLeAdd3, lift13]
/-- 将evalEqZero3化为交 -/
theorem comap8 (t:Matrix κ ι ℚ) (S:(M.sNeMass A B h hfin).Sub κ) :
    evalEqZero3 (S.comap t:(M.sNeMass A B h hfin).Sub ι) = (evalEqZero3 S).comap t ⊓ A.pow ι :=
  (up ι).symm_apply_eq.2 <| (CMS.lift6 t S).trans <| by rw [OrderIso.map_inf, comapSm17, powLeAdd3, lift13]
/-- 推出B.pow ι≤evalEqZero3 T -/
theorem leIffLeLiftLe2 (T:(M.sNeMass A B h hfin).Sub ι):B.pow ι ≤ evalEqZero3 T :=
  aboveEqLow.ge.trans ((up ι).symm.monotone (CMS.liftIff.2 bot_le))
/-- 推出evalEqZero3 T≤A.pow ι -/
theorem leIffLeLiftLe (T:(M.sNeMass A B h hfin).Sub ι):evalEqZero3 T ≤ A.pow ι :=
  ((up ι).symm.monotone (CMS.liftIff.2 le_top)).trans subEqSucc.le
/-- 将rel写作M.rel值 -/
theorem rel39 (S T:(M.sNeMass A B h hfin).Sub ι):(M.sNeMass A B h hfin).rel S T = M.rel (evalEqZero3 S) (evalEqZero3 T) := by
  rw [CMS.rel23, ← lift13, ← lift13, rel16]
/-- 将evalEqZero3值化为S -/
theorem sE27 {S:M.toSMS.Sub ι} (h₁:B.pow ι ≤ S) (h₂:S ≤ A.pow ι):evalEqZero3 (sub8 h hfin ι S) = S :=
  (up ι).symm_apply_eq.2 <| (CMS.liftE4 _).trans <| by
    rw [← powLeAdd3, ← powLeAdd3, ← OrderIso.map_inf, ← OrderIso.map_sup, inf_eq_left.2 h₂, sup_eq_left.2 h₁]
/-- 将sub8值化为T -/
theorem tE11 (T:(M.sNeMass A B h hfin).Sub ι):sub8 h hfin ι (evalEqZero3 T) = T :=
  injSub (sE27 (leIffLeLiftLe2 T) (leIffLeLiftLe T))
/-- 推出sub8 h hfin ι S=T -/
theorem tId8 {S:M.toSMS.Sub ι} {T:(M.sNeMass A B h hfin).Sub ι} (e:evalEqZero3 T = S):sub8 h hfin ι S = T :=
  e ▸ tE11 T
end APF.FlatR.InfPre
end
end

/- P.M19577 -/
section
open scoped ENNReal
noncomputable section
namespace APF
universe u
namespace SMS.Sub
variable {R:Type} [CommRing R] {M:SMS.{u} R} {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 比较pow在U和V处 -/
theorem relLe {U V:M.Sub Unit} (h:U ≤ V):pow ι U ≤ pow ι V :=
  fun _ hx => evalSm3.2 fun i => h (evalSm3.1 hx i)
/-- 把pow化为直和 -/
theorem dirSubmodules2 (U:M.Sub Unit):pow (ι ⊕ κ) U = (pow ι U).directSum (pow κ U) :=
  aEqB fun x => by simp only [evalSm3, dirIffInl, Sum.forall]
/-- 改写得(pow κ U).comap t=pow ι U -/
theorem comapSm16 [DecidableEq ι] {t:Matrix κ ι R} {s:Matrix ι κ R} (h:s*t = 1) (U:M.Sub Unit) :
    (pow κ U).comap t = pow ι U := by
  refine le_antisymm (fun x hx => ?_) (comapSmIff3.1 (arMemLe t U))
  rw [← arEqEval (R := R) x, ← h, arActE]
  exact arMemLe s U ⟨_, hx, rfl⟩
end SMS.Sub
namespace MSys
variable {R:Type} [CommRing R] (M:MSys.{u} R) {ι κ:Type} [Fintype ι] [Fintype κ]
open SMS SMS.Sub
/-- 改写核对M.rel的等式 -/
theorem rel76 (e:ι ≃ κ) (U V:M.toSMS.Sub Unit) :
    M.rel (pow κ U) (pow κ V) = M.rel (pow ι U) (pow ι V) := by
  classical
  have h₁:mat76 R e.symm*(mat76 R e.symm).transpose = 1 := matEqOne21 e.symm.injective
  have h₂:(mat76 R e.symm).transpose*mat76 R e.symm = 1 := (Matrix.mul_eq_one_comm_of_equiv e.symm).1 h₁
  rw [← powEqObj h₁ U, ← powEqObj h₁ V, M.rel10 h₂]
/-- 将M.rel化为积 -/
theorem relEqCard (ι:Type) [Fintype ι] (U V:M.toSMS.Sub Unit) :
    M.rel (pow ι U) (pow ι V) = Fintype.card ι*M.rel U V := by
  refine Fintype.induction_empty_option
    (P := fun ι _ => M.rel (pow ι U) (pow ι V) = Fintype.card ι*M.rel U V) ?_ ?_ ?_ ι
  · intro α β _ e ih
    let _:Fintype α := Fintype.ofEquiv β e.symm
    rw [M.rel76 e, ih, Fintype.card_congr e]
  · rw [M.rel_eq_zero_of_le (sId2 _ _).le]; simp
  · intro α _ ih
    rw [M.rel76 (Equiv.optionEquivSumPUnit.{0} α).symm, dirSubmodules2, dirSubmodules2, M.rel13, ih, nId,
      nId, Fintype.card_option, Nat.cast_succ, add_mul, one_mul]
/-- 改写得M.rel (A⊔B) C=M.rel B C -/
theorem rel9 {A C:M.toSMS.Sub ι} (h:A ≤ C) (B:M.toSMS.Sub ι):M.rel (A ⊔ B) C = M.rel B C := by
  rw [← M.relE, sup_right_comm, sup_eq_right.2 h, M.rel7]
/-- 改写证环化简估计和的上界 -/
theorem relBd19 (A B N:M.toSMS.Sub ι) :
    M.rel (A ⊔ B) N+M.rel (A ⊓ B) N ≤ M.rel A N+M.rel B N := by
  have h₁:M.rel (A ⊔ B) N ≤ M.rel B (A ⊔ N)+M.rel A N := by
    have := M.relBd2 (A ⊔ B) (A ⊔ N) N
    rwa [M.rel9 le_sup_left, M.relE] at this
  have h₂:M.rel B (A ⊔ N)+M.rel (A ⊓ B) N ≤ M.rel B N := by
    rw [← M.rel_inf B N, M.rel_add (le_sup_right:B ⊓ N ≤ A ⊓ B ⊔ B ⊓ N) (sup_le inf_le_right inf_le_left),
      M.relE]
    exact add_le_add (M.relBd _ (sup_le_sup inf_le_left inf_le_right)) (M.relBd _ inf_le_right)
  calc _ ≤ M.rel B (A ⊔ N)+M.rel A N+M.rel (A ⊓ B) N := add_le_add h₁ le_rfl
    _ = M.rel A N+(M.rel B (A ⊔ N)+M.rel (A ⊓ B) N) := by ring
    _ ≤ _ := add_le_add le_rfl h₂
/-- 用M.rel A N控制和 -/
theorem relBd37 (t:Matrix κ ι R) (A:M.toSMS.Sub ι) {N:M.toSMS.Sub ι} {N':M.toSMS.Sub κ}
    (h:N.map t ≤ N'):M.rel (A.map t) N'+M.rel (A ⊓ comap t ⊥) N ≤ M.rel A N := by
  rw [← M.rel_inf A N, M.rel8 t (inf_le_left:A ⊓ N ≤ A)]
  exact add_le_add (M.relBd _ ((monoE t inf_le_right).trans h)) (M.relBd _ inf_le_right)
end MSys
end APF
end
end

/- P.M46035 -/
section
open scoped BigOperators
noncomputable section
namespace APF
universe u
namespace FMS
variable {R:Type} [CommRing R] {M:FMS.{u} R} {𝒰:Set (M.Sub Unit)} {ι:Type} [Fintype ι]
/-- 用bot推出SMS.GeneratedBy -/
theorem smsSSup {s:Set (M.Sub ι)} (hs:s.Finite) (h: ∀ A ∈ s, SMS.GeneratedBy 𝒰 ι A):SMS.GeneratedBy 𝒰 ι (sSup s) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => rw [sSup_empty]; exact .bot ι
  | insert _ _ ih =>
    rw [sSup_insert]
    exact (h _ (Set.mem_insert _ _)).sup (ih fun A hA => h A (Set.mem_insert_of_mem _ hA))
/-- 用top推出SMS.GeneratedBy -/
theorem smsSInf {s:Set (M.Sub ι)} (hs:s.Finite) (h: ∀ A ∈ s, SMS.GeneratedBy 𝒰 ι A):SMS.GeneratedBy 𝒰 ι (sInf s) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => rw [sInf_empty]; exact .top ι
  | insert _ _ ih =>
    rw [sInf_insert]
    exact (h _ (Set.mem_insert _ _)).inf (ih fun A hA => h A (Set.mem_insert_of_mem _ hA))
end FMS
end APF
end
end

/- P.M21322 -/
section
open scoped ENNReal
noncomputable section
namespace APF
universe u
namespace MSys
variable {R:Type} [CommRing R] (M:MSys.{u} R) {ι:Type} [Fintype ι] {A B a b:M.toSMS.Sub ι}
/-- 用交与并展开rel -/
theorem rel29 (h:a ≤ A) (B:M.toSMS.Sub ι) :
    M.rel A a = M.rel (A ⊔ B) (a ⊔ B)+M.rel (A ⊓ B) (a ⊓ B) := by
  have h₁:M.rel A (a ⊔ A ⊓ B) = M.rel (A ⊔ B) (a ⊔ B) := by
    rw [inf_comm, ← sup_inf_assoc_of_le B h, inf_comm, M.rel_inf, ← M.relE, ← sup_assoc, sup_eq_left.2 h]
  have h₂:M.rel (a ⊔ A ⊓ B) a = M.rel (A ⊓ B) (a ⊓ B) := by
    rw [M.rel7]
    exact M.rel3 (by rw [← inf_assoc, inf_right_comm _ a B, inf_assoc A B B, inf_idem])
  rw [M.rel_add le_sup_left (sup_le h inf_le_left), h₁, h₂]
/-- 改写证rel保持加法 -/
theorem rel5 (h:a ≤ A) (h':b ≤ B) :
    M.rel A a+M.rel B b = M.rel (A ⊔ B) (a ⊔ b)+M.rel (A ⊓ B) (a ⊓ b) := by
  rw [M.rel29 h B, M.rel29 h' a, sup_comm B, sup_comm b, inf_comm B, inf_comm b,
    M.rel_add (sup_le_sup_left h' a) (sup_le_sup_right h B), M.rel_add (inf_le_inf_left a h') (inf_le_inf_right B h),
    (add_add_add_comm)]
end MSys
end APF
end
end

/- P.M88122 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace L2F
open RMA CAT0
variable {L:Type*} [CRL L] (hm:totalRank L = 1)
include hm
/-- 环化简得x.negShift.mom1=0 -/
theorem valEqZero13 (x:L2F L):x.negShift.mom1 = 0 := by rw [negShift, natAbsEqAdd, hm]; ring
/-- 平移不改变负向归一化 -/
theorem natAbs6 (x:L2F L) (c:ℝ):(x.shift c).negShift = x.negShift := by
  rw [negShift, negShift, natAbsE, natAbsEqAdd, hm]; congr 1; ring
/-- 推出x.negShift.negShift=x.negShift -/
theorem midEq (x:L2F L):x.negShift.negShift = x.negShift := natAbs6 hm x _
/-- 改写证negShift为零 -/
theorem constEqZero10 (c:ℝ):(const c:L2F L).negShift = 0 := by
  rw [← natAbsEqConst, natAbs6 hm, negShift, valEqZero6, neg_zero, natAbsEqX]
/-- 环化简，将cPair化为差 -/
theorem matE23 (x y:L2F L):cPair x.negShift y.negShift = cPair x y-x.mom1*y.mom1 := by
  rw [show y.negShift = y.shift (-y.mom1) from rfl, matE26, valEqZero13 hm, negShift, mat33]; ring
/-- 把幂化为差 -/
theorem pow3 (x:L2F L):radius x.negShift^2 = radius x^2-x.mom1^2 := by
  rw [← matEqPow, ← matEqPow, matE23 hm, sq]
/-- 环化简，把幂化为和 -/
theorem distE12 (x y:L2F L):dist x y^2 = dist x.negShift y.negShift^2+(x.mom1-y.mom1)^2 := by
  rw [intIoi, intIoi, pow3 hm, pow3 hm, matE23 hm]; ring
/-- 用dist x y控制距离 -/
theorem distBd2 (x y:L2F L):dist x.negShift y.negShift ≤ dist x y :=
  (sq_le_sq₀ dist_nonneg dist_nonneg).1 (by rw [distE12 hm x y]; exact le_add_of_nonneg_right (sq_nonneg _))
/-- 用距离控制半径 -/
theorem distBd72 (x:L2F L) (c:ℝ):radius x.negShift ≤ dist x (const c) := by
  have := distBd2 hm x (const c)
  rwa [constEqZero10 hm] at this
/-- 推出radius x.negShift≤radius x -/
theorem rBd2 (x:L2F L):radius x.negShift ≤ radius x := distBd72 hm x 0
/-- 把幂化为和 -/
theorem distEqPow3 (x:L2F L) (c:ℝ):dist x (const c)^2 = radius x.negShift^2+(x.mom1-c)^2 := by
  rw [distE12 hm, constEqZero10 hm, cardEqC, hm, mul_one, radius]
/-- 用差控制幂 -/
theorem midLeDist (x y:L2F L) :
    radius (mid x y).negShift^2 ≤ (radius x.negShift^2+radius y.negShift^2)/2-dist x.negShift y.negShift^2/4 := by
  have cn := distle x y (const ((x.mom1+y.mom1)/2)) (t := 1/2) ⟨by norm_num, by norm_num⟩
  rw [dist_comm _ x, dist_comm _ y, dist_comm, distEqPow3 hm, distEqPow3 hm, distEqPow3 hm,
    distE12 hm x y] at cn
  rw [mid]
  nlinarith [sq_nonneg ((geodesicPt x y (1/2)).mom1-(x.mom1+y.mom1)/2)]
end L2F
end APF
end
end

/- P.M35010 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace AppSubTh
open SMS SMS.Sub FMS
variable {R:Type} [CommRing R] {ι κ:Type} [Fintype ι] [Fintype κ]
section Matrix2g
variable {M:SMS.{u} R} {A B:M.Sub κ} {hBA:B ≤ A}
omit [Fintype ι] in
/-- 商与分次中属于S.1的判据 -/
theorem smIff24 {S:(SMS.sNeMass A B hBA).Sub ι} (x:ι → A.1) :
    (fun i => Submodule.Quotient.mk (x i)) ∈ S.1 ↔ (fun p:ι × κ => (x p.1).1 p.2) ∈ (sub58 S).1 :=
  ⟨fun h => ⟨fun i => (x i).2, h⟩, fun ⟨_, h⟩ => h⟩
omit [Fintype ι] in
/-- 选取x实现y等式 -/
theorem idealBd2 (y:ι → (SMS.sNeMass A B hBA).W): ∃ x:ι → A.1, y = fun i => Submodule.Quotient.mk (x i) := by
  choose x hx using fun i => Submodule.Quotient.mk_surjective _ (y i)
  exact ⟨x, funext fun i => (hx i).symm⟩
end Matrix2g
variable {M:FMS.{u} R} (C:M.AntiD) {f:M.toSMS.saEnd} (hf: ∀ j, (C.c j).sub3 f ≤ C.c j)
include hf
end AppSubTh
end APF
end
end
