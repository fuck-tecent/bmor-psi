import Conjectures.Goldbach.AlreadRationalRadical.ParallelogramBounds
import Conjectures.Goldbach.AlreadRationalRadical.BinaryFormCoordinates

/-! 按指数的剩余类拆分多项式，研究扩张代换如何保持分次族的饱和性。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M29584 -/
section
open scoped BigOperators
noncomputable section
namespace APF
namespace BinFm
namespace ComapEqTrunc
open SMS.Sub FMS
variable {K:Type} [Field K] {M:FMS.{0} K} {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 化简证x的等价判据 -/
theorem iffInf {J:Type} [Fintype J] {A:J → M.Sub ι} {x}:x ∈ (⨅ j, A j).1 ↔ ∀ j, x ∈ (A j).1 := by
  rw [← Finset.inf_univ_eq_iInf]
  exact infIff.trans (by simp)
/-- 将SMS.Sub.map化为上确界 -/
theorem smsEqSub {J:Type} (t:Matrix κ ι K) (A:J → M.Sub ι) :
    SMS.Sub.map t (⨆ j, A j:M.Sub ι) = (⨆ j, (A j).map t:M.Sub κ) :=
  GaloisConnection.l_iSup (α := M.Sub ι) (β := M.Sub κ) (galConnectionSub2 t)
/-- 二元型滤过中有A=B -/
theorem aEqB9 {A B:M.Sub ι} (h:A ≤ B) (h':rank B ≤ rank A):A = B :=
  RLat.aEqB3 (L := M.Sub ι) h h'
/-- 推出A.map (s+t)≤A.map s⊔A.map t -/
theorem addBd21 (s t:Matrix κ ι K) (A:M.Sub ι):A.map (s+t) ≤ A.map s ⊔ A.map t := by
  rintro _ ⟨x, hx, rfl⟩
  exact addIff3.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, (arAct5 s t x).symm⟩
/-- 对s归纳得A.map (∑j∈s,t j)≤B -/
theorem sumLeB2 {J:Type} (s:Finset J) (t:J → Matrix κ ι K) {A:M.Sub ι} {B:M.Sub κ}
    (h: ∀ j ∈ s, A.map (t j) ≤ B):A.map (∑ j ∈ s, t j) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (addBd21 _ _ A).trans (sup_le (h j (Finset.mem_insert_self j s))
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))
/-- 改写证映射保持秩 -/
theorem subInfBotEq {t:Matrix κ ι K} (ht:comap t (⊥ : M.Sub κ) = ⊥) (A:M.Sub ι) :
    rank (M := M) (A.map t) = rank A := by
  rw [rankMapKer t A, ht, inf_bot_eq, FMS.rank_bot, add_zero]
/-- 二元型滤过中逆像为底元 -/
theorem comapEqBot2 [DecidableEq ι] {t:Matrix ι ι K} (ht:t.det ≠ 0):comap t (⊥ : M.Sub ι) = ⊥ :=
  comapSmEqBot (Matrix.nonsing_inv_mul t ht.isUnit)
/-- 改写得(A.map t).comap t=A -/
theorem comapEqA [DecidableEq ι] {t:Matrix ι ι K} (ht:t.det ≠ 0) (A:M.Sub ι) :
    (A.map t).comap t = A := by
  rw [algEqI, comapEqBot2 ht, sup_bot_eq]
/-- 推出A.comap t=A.map t⁻¹ -/
theorem comapSm24 [DecidableEq ι] {t:Matrix ι ι K} (ht:t.det ≠ 0) (A:M.Sub ι) :
    A.comap t = A.map t⁻¹ :=
  (comapSmE (Matrix.nonsing_inv_mul t ht.isUnit) (Matrix.mul_nonsing_inv t ht.isUnit) A).symm
/-- 改写得(A.comap t).map t=A -/
theorem comapEqA2 [DecidableEq ι] {t:Matrix ι ι K} (ht:t.det ≠ 0) (A:M.Sub ι) :
    (A.comap t).map t = A := by
  rw [comapSm24 ht, hIdL, Matrix.mul_nonsing_inv t ht.isUnit, SMS.Sub.matEqS]
/-- 将rank化为和 -/
theorem comapInfCommEq {μ:Type} [Fintype μ] {J:Matrix μ κ K} {t:Matrix κ ι K}
    (ht:comap t (⊥ : M.Sub κ) = ⊥) (hJA:comap J (⊥ : M.Sub μ) = (⊤ : M.Sub ι).map t) (B:M.Sub κ) :
    rank B = rank (M := M) (B.map J)+rank (M := M) (B.comap t) := by
  rw [rankMapKer J B, hJA, inf_comm, ← comapEqSub, subInfBotEq ht]
section Blocks
variable {J:Type} [Fintype J] {τ:J → Type} [∀ j, Fintype (τ j)] (f: ∀ j, τ j → ι)
/-- 用下确界定义sub55 -/
def sub55 (A: ∀ j, M.Sub (τ j)):M.Sub ι := ⨅ j, (A j).comap (selA K (f j))
/-- 化简证属于(sub55 f A).1的判据 -/
theorem iffApp {A: ∀ j, M.Sub (τ j)} {x}:x ∈ (sub55 f A).1 ↔ ∀ j, x ∘ f j ∈ (A j).1 := by
  simp only [sub55, iffInf, comapSmIff2]
/-- 由iffIff推得iffIffForallGt -/
theorem iffIffForallGt (A B: ∀ j, M.Sub (τ j)) :
    sub55 f A ⊓ sub55 f B = sub55 f fun j => A j ⊓ B j :=
  aEqB fun x => by simp only [iffIff, iffApp, forall_and]
/-- 按定义得B.map t≤sub55 f A -/
theorem iffAppLe {t:Matrix ι κ K} {B:M.Sub κ} {A: ∀ j, M.Sub (τ j)}
    (h: ∀ j, B.map (t.submatrix (f j) id) ≤ A j):B.map t ≤ sub55 f A := by
  rintro _ ⟨x, hx, rfl⟩
  exact (iffApp f).2 fun j => h j ⟨x, hx, rfl⟩
variable {f} (hf:Function.Bijective fun p:Σ j, τ j => f p.1 p.2)
include hf
omit [Fintype κ] in
/-- 将arAct M.W t x展开为求和 -/
theorem arAct62 (t:Matrix κ ι K) (x:ι → M.W) :
    arAct M.W t x = ∑ j, arAct M.W (t.submatrix id (f j)) (x ∘ f j) := by
  funext k
  rw [Finset.sum_apply, arEqSum, ← hf.sum_comp, Fintype.sum_sigma]
  rfl
/-- 改写得(sub55 f A).map t≤B -/
theorem bBd6 {t:Matrix κ ι K} {A: ∀ j, M.Sub (τ j)} {B:M.Sub κ}
    (h: ∀ j, (A j).map (t.submatrix id (f j)) ≤ B):(sub55 f A).map t ≤ B := by
  rintro _ ⟨x, hx, rfl⟩
  rw [arAct62 hf]
  exact B.1.sum_mem fun j _ => h j ⟨_, (iffApp f).1 hx j, rfl⟩
open Classical in
/-- 把联合rank分解为两项和 -/
private theorem insertEqBot (A: ∀ j, M.Sub (τ j)) (s:Finset J) {j:J} (hj:j ∉ s) :
    rank (sub55 f fun i => if i ∈ insert j s then A i else ⊥) =
      rank (A j)+rank (sub55 f fun i => if i ∈ s then A i else ⊥) := by
  rw [rankMapKer (selA K (f j))]
  congr 2
  · refine le_antisymm (comapSmIff.2 fun x hx => comapSmIff2.2 ?_) fun y hy => ?_
    · simpa using (iffApp f).1 hx j
    · let e := Equiv.ofBijective _ hf
      let x:ι → M.W := fun i => Pi.single (M := fun i => τ i → M.W) j y (e.symm i).1 (e.symm i).2
      have hx: ∀ i, x ∘ f i = Pi.single (M := fun i => τ i → M.W) j y i := fun i => funext fun a => by
        have:e.symm (f i a) = ⟨i, a⟩ := e.symm_apply_apply ⟨i, a⟩
        simp only [x, Function.comp_apply]
        rw [this]
      refine selIff.2 ⟨x, (iffApp f).2 fun i => ?_, by rw [hx, Pi.single_eq_same]⟩
      rw [hx]
      by_cases hi:i = j
      · subst hi
        simpa using hy
      · rw [Pi.single_eq_of_ne hi]
        exact Submodule.zero_mem _
  · refine aEqB fun x => ?_
    simp only [iffIff, iffApp, comapSmIff2]
    constructor
    · rintro ⟨h, h'⟩ i
      by_cases hi:i = j
      · subst hi
        simpa [hj] using h'
      · simpa [hi] using h i
    · intro h
      refine ⟨fun i => ?_, by simpa [hj] using h j⟩
      by_cases hi:i = j
      · subst hi
        rw [show x ∘ f i = 0 by simpa [hj] using h i]
        exact Submodule.zero_mem _
      · simpa [hi] using h i
/-- 将rank (sub55 f A)展开为求和 -/
theorem sum34 (A: ∀ j, M.Sub (τ j)):rank (sub55 f A) = ∑ j, rank (A j) := by
  classical
  have h: ∀ s:Finset J, rank (sub55 f fun i => if i ∈ s then A i else ⊥) = ∑ j ∈ s, rank (A j) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      have:(sub55 f fun i => (⊥ : M.Sub (τ i))) = ⊥ := le_bot_iff.1 fun x hx => subIff3.2 <| funext fun i => by
        obtain ⟨p, rfl⟩ := hf.2 i
        exact congrFun (subIff3.1 ((iffApp f).1 hx p.1)) p.2
      simp [this, FMS.rank_bot]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, ← ih]
      convert insertEqBot hf A s hj
  simpa using h Finset.univ
end Blocks
section Hom
variable {N:FMS.{0} K} (φ:M.toSMS.Hom N.toSMS)
  (hφ: ∀ A:M.Sub Unit, rank (M := N) (φ.app Unit A) = rank A)
include hφ
/-- 对s归纳证作用保持秩 -/
theorem appSupCongr (A:M.Sub ι):rank (M := N) (φ.app ι A) = rank A := by
  classical
  have h: ∀ (s:Finset ι) (A:M.Sub ι), (∀ x ∈ A.1, ∀ i ∉ s, x i = 0) → rank (M := N) (φ.app ι A) = rank A := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro A hA
      have:A = ⊥ := le_bot_iff.1 fun x hx => subIff3.2 (funext fun i => hA x hx i (by simp))
      rw [this, φ.appEqBot, FMS.rank_bot, FMS.rank_bot]
    | insert j s _ ih =>
      intro A hA
      rw [rankMapKer (selA K fun _:Unit => j) A, rankMapKer (selA K fun _:Unit => j) (φ.app ι A), ← φ.app_map, hφ,
        ← ih (A ⊓ _), φ.appE, φ.app_comap, φ.appEqBot]
      intro x hx i hi
      by_cases hij:i = j
      · exact hij ▸ congrFun (subIff3.1 (comapSmIff2.1 hx.2)) ()
      · exact hA x hx.1 i (by simp [hi, hij])
  exact h Finset.univ A fun _ _ i hi => absurd (Finset.mem_univ i) hi
/-- 将φ.app化为上确界 -/
theorem appE7 {J:Type} (A:J → M.Sub ι) :
    φ.app ι (⨆ j, A j:M.Sub ι) = (⨆ j, φ.app ι (A j):N.Sub ι) := by
  classical
  have hdir:Directed (· ≤ ·) fun s:Finset J => (s.sup A:M.Sub ι) :=
    Monotone.directed_le fun _ _ h => Finset.sup_mono h
  have h := CRL.monotoneDirectedEq (L := M.Sub ι) (L' := N.Sub ι) (f := φ.app ι) (fun _ _ h => φ.mono h)
    (C := 1) (fun x y _ => by simp only [subCardEq, appSupCongr φ hφ, one_mul, le_refl]) hdir
  have e: ∀ {L:Type} [CompleteLattice L] (B:J → L), ⨆ j, B j = ⨆ s:Finset J, s.sup B := fun B => by
    simp only [Finset.sup_eq_iSup]
    exact iSup_eq_iSup_finset B
  rw [e A, h, e fun j => φ.app ι (A j)]
  exact iSup_congr fun s => map_finset_sup (φ.app ι) s A
end Hom
end ComapEqTrunc
end BinFm
end APF
end
end

/- P.M48699 -/
section
open Polynomial
open scoped BigOperators
noncomputable section
namespace APF.ResGeo
namespace SubVecMulTh
open RMA CAT0 BinFm SMS.Sub FMS
variable {K:Type} [Field K] {M:FMS.{0} K} {ι κ ι' κ':Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
/-- 用差定义sub50 -/
def sub50 (A:M.Sub ι):ℝ := rank (⊤ : M.Sub ι)-rank A
/-- 比较sub50在B和A处 -/
theorem subLeLeftMonotoneLe {A B:M.Sub ι} (h:A ≤ B):sub50 B ≤ sub50 A := sub_le_sub_left (strictrank.monotone h) _
/-- 线性组合，将sub50化为差 -/
theorem comapSmSub2 (t:Matrix κ ι K) (B:M.Sub κ) :
    sub50 (M := M) (B.comap t) = sub50 B-sub50 (M := M) (map t ⊤ ⊔ B) := by
  have h₁ := rankMapKer t (⊤ : M.Sub ι)
  have h₂ := rankMapKer (M := M) t (B.comap t)
  have h₃ := rankinf (M := M) (map t ⊤) B
  rw [top_inf_eq] at h₁
  rw [comapEqSub, inf_eq_right.2 (monotoneSetoid t bot_le)] at h₂
  simp only [sub50]
  linarith
/-- 线性组合估计差的上界 -/
theorem comapSubmSubmSys {t:Matrix κ ι K} {t':Matrix κ' ι' K} {J:Matrix κ' κ K} {B:M.Sub κ} {B':M.Sub κ'}
    (gEqInl:map J (⊤ : M.Sub κ) = ⊤) (ht:map J (map t (⊤ : M.Sub ι)) ≤ map t' ⊤) (hB:B.map J ≤ B') :
    sub50 B'-sub50 (M := M) (B'.comap t') ≤ sub50 B-sub50 (M := M) (B.comap t) := by
  have h₁ := comapSmSub2 (M := M) J (map t' ⊤ ⊔ B')
  have h₂:sub50 (M := M) (comap J (map t' ⊤ ⊔ B')) ≤ sub50 (M := M) (map t ⊤ ⊔ B) :=
    subLeLeftMonotoneLe (comapSmIff.1 (by rw [SMS.Sub.subSubmodules]; exact sup_le_sup ht hB))
  rw [gEqInl, top_sup_eq, sub50.eq_1 ⊤, sub_self, sub_zero] at h₁
  rw [comapSmSub2, comapSmSub2 t]
  linarith
section Blocks
variable {J:Type} [Fintype J] {τ:J → Type} [∀ j, Fintype (τ j)] {f: ∀ j, τ j → ι}
/-- 将sub50展开为求和 -/
theorem sum135 (hf:Function.Bijective fun p:Σ j, τ j => f p.1 p.2) (A: ∀ j, M.Sub (τ j)) :
    sub50 (ComapEqTrunc.sub55 f A) = ∑ j, sub50 (A j) := by
  have top:ComapEqTrunc.sub55 f (fun j => (⊤ : M.Sub (τ j))) = ⊤ :=
    top_unique fun _ _ => (ComapEqTrunc.iffApp f).2 fun _ => xMemSub _
  simp only [sub50, Finset.sum_sub_distrib]
  rw [← top, ComapEqTrunc.sum34 hf, ComapEqTrunc.sum34 hf]
/-- 将sub50展开为求和 -/
theorem smsSub28 (A:J → M.Sub ι):sub50 (M := M) (SMS.Sub.pi A) = ∑ j, sub50 (A j) := by
  have e:SMS.Sub.pi A = ComapEqTrunc.sub55 (fun j i => (i, j)) A :=
    aEqB fun _ => smsIff.trans (ComapEqTrunc.iffApp _).symm
  rw [e]
  exact sum135 ((Equiv.sigmaEquivProd J ι).trans (Equiv.prodComm J ι)).bijective A
end Blocks
/-- 由comapSmIff2推得sumBd66 -/
theorem sumBd66 {L X V τ:Type} [Fintype L] [Fintype X] [Fintype V] [Fintype τ] [DecidableEq X] [DecidableEq τ]
    (E:L → M.Sub ι) (ℓ:X → V → L) (hℓ: ∀ x, Function.Injective (ℓ x)) (J:X → Matrix τ ι K)
    (S:X → Matrix ι τ K) (hS: ∀ x y, J x*S y = if x = y then 1 else 0) (B:X → V → M.Sub τ)
    (hB: ∀ x v, (E (ℓ x v)).map (J x) ≤ B x v) :
    ∑ x, (∑ v, sub50 (B x v)-sub50 (⨅ v, B x v)) ≤ ∑ l, sub50 (E l)-sub50 (⨅ l, E l) := by
  classical
  let 𝒥:Matrix (τ × X × V) (ι × L) K := .of fun k m => if m.2 = ℓ k.2.1 k.2.2 then J k.2.1 k.1 m.1 else 0
  have hBlocks (F:ι × L → M.W) (φ:X × V) :
      (fun j => arAct M.W 𝒥 F (j, φ)) = arAct M.W (J φ.1) fun i => F (i, ℓ φ.1 φ.2) := by
    funext j
    simp [𝒥, arEqSum, Fintype.sum_prod_type]
  have key := comapSubmSubmSys (M := M) (t := selA K (Prod.fst:ι × L → ι))
    (t' := selA K fun k:τ × X × V => (k.1, k.2.1)) (J := 𝒥) (B := SMS.Sub.pi E)
    (B' := SMS.Sub.pi fun φ:X × V => B φ.1 φ.2) ?_ ?_ ?_
  · have e:comap (selA K (Prod.fst:ι × L → ι)) (SMS.Sub.pi E) = (⨅ l, E l:M.Sub ι) :=
      aEqB fun F => comapSmIff2.trans (smsIff.trans (ComapEqTrunc.iffInf (x := F)).symm)
    have e':comap (selA K fun k:τ × X × V => (k.1, k.2.1)) (SMS.Sub.pi fun φ:X × V => B φ.1 φ.2) =
        SMS.Sub.pi fun x => (⨅ v, B x v:M.Sub τ) := aEqB fun _ => by
      simp only [comapSmIff2, smsIff, ComapEqTrunc.iffInf, Prod.forall]
      rfl
    rwa [e, e', smsSub28, smsSub28, smsSub28, Fintype.sum_prod_type, ← Finset.sum_sub_distrib] at key
  · refine subEqTop5 (s := .of fun m k => if m.2 = ℓ k.2.1 k.2.2 then S k.2.1 m.1 k.1 else 0) ?_
    ext ⟨j, x, v⟩ ⟨j', x', v'⟩
    have h := congrFun (congrFun (hS x x') j) j'
    rw [Matrix.mul_apply] at h
    simp only [𝒥, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, h]
    by_cases hx:x = x'
    · subst hx
      simp [(hℓ x).eq_iff, Matrix.one_apply, and_comm, ite_and, @eq_comm _ v']
    · simp [hx]
  · rintro _ ⟨_, ⟨F, -, rfl⟩, rfl⟩
    refine selIff.2 ⟨fun k => arAct M.W (J k.2) F k.1, xMemSub _, funext fun k => ?_⟩
    rw [arAct7]
    exact (congrFun (hBlocks (F ∘ Prod.fst) k.2) k.1).symm
  · rintro _ ⟨F, hF, rfl⟩
    exact smsIff.2 fun φ => hBlocks F φ ▸ hB φ.1 φ.2 ⟨_, smsIff.1 hF _, rfl⟩
end SubVecMulTh
end APF.ResGeo
end
end

/- P.M56262 -/
section
open Polynomial
open scoped BigOperators
noncomputable section
namespace APF
namespace BinFm
namespace sm28
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 转换数域得f.degree<e -/
theorem degLtE {f:K[X]} {e:ℕ} (h:f.natDegree < e):f.degree < e :=
  degree_le_natDegree.trans_lt (by exact_mod_cast h)
/-- 分情形得f.degree<e -/
theorem degLtE5 {f:K[X]} {e:ℕ} (h:f ≠ 0 → f.natDegree < e):f.degree < e := by
  rcases eq_or_ne f 0 with rfl | hf
  · exact WithBot.bot_lt_coe e
  · exact degLtE (h hf)
/-- 整数运算得(u*f).degree<e' -/
theorem degStrictBd {u f:K[X]} {e m e':ℕ} (hu:u.natDegree ≤ m) (hf:f.degree < e) (h:e+m ≤ e') :
    (u*f).degree < e' := degLtE5 fun hNeA => by
  have := (natDegree_lt_iff_degree_lt (right_ne_zero_of_mul hNeA)).2 hf
  have := natDegree_mul_le (p := u) (q := f)
  omega
/-- 用e控制次数 -/
theorem degLtE2 {i e:ℕ} (h:i < e):(X^i:K[X]).degree < e := degLtE (by simpa using h)
/-- 推出(rowPoly g i).natDegree≤1 -/
theorem natLeOne2 (g:Matrix (Fin 2) (Fin 2) K) (i:Fin 2):(rowPoly g i).natDegree ≤ 1 := natDegree_linear_le
/-- 推出(rowPoly g i^n).natDegree≤n -/
theorem natLeN (g:Matrix (Fin 2) (Fin 2) K) (i:Fin 2) (n:ℕ):(rowPoly g i^n).natDegree ≤ n := by
  simpa using natDegree_pow_le_of_le n (natLeOne2 g i)
/-- 用积定义liMemSm -/
def liMemSm (g:Matrix (Fin 2) (Fin 2) K) (e j:ℕ):K[X] := rowPoly g 0^j*rowPoly g 1^(e-1-j)
/-- 用e-j:ℕ控制次数 -/
theorem degLtSub (g:Matrix (Fin 2) (Fin 2) K) {e j:ℕ} (h:j < e):(rowPoly g 1^(e-1-j)).degree < (e-j:ℕ) :=
  degLtE (by have := natLeN g 1 (e-1-j); omega)
/-- 推出(liMemSm g e j).degree<e -/
theorem degLtE4 (g:Matrix (Fin 2) (Fin 2) K) {e j:ℕ} (h:j < e):(liMemSm g e j).degree < e :=
  degStrictBd (natLeN g 0 j) (degLtSub g h) (by omega)
/-- 选取c实现f等式 -/
theorem sum290 {g:Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0) {e:ℕ} {f:K[X]} (hf:f.degree < e) :
    ∃ c:Fin e → K, f = ∑ j, c j • liMemSm g e j := by
  have hu:IsUnit (symMat g e).det := (matNeZero2 hg e).isUnit
  refine ⟨(symMat g e)⁻¹.mulVec fun i => f.coeff i, ?_⟩
  ext n
  rw [finsetSum_coeff]
  rcases lt_or_ge n e with hn | hn
  · have:(symMat g e).mulVec ((symMat g e)⁻¹.mulVec fun i => f.coeff i) ⟨n, hn⟩ = f.coeff n := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    rw [← this, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by simp [symMat, liMemSm, mul_comm]
  · rw [(degree_lt_iff_coeff_zero f e).1 hf n hn]
    exact (Finset.sum_eq_zero fun j _ => by
      rw [smul_eq_C_mul, coeff_C_mul, (degree_lt_iff_coeff_zero _ e).1 (degLtE4 g j.2) n hn, mul_zero]).symm
/-- 取inlE为f.coeff r•w -/
def inlE (e:ℕ) (f:K[X]) (w:M.W):Fin e → M.W := fun r => f.coeff r • w
/-- 用系数定义mat279 -/
def mat279 (T:K[X] →ₗ[K] K[X]) (e e':ℕ):Matrix (Fin e') (Fin e) K := fun r i => (T (X^(i:ℕ))).coeff r
/-- 证明inlE与数乘相容 -/
theorem inlIdIff (e:ℕ) (c:K) (f:K[X]) (w:M.W):inlE e (c • f) w = c • inlE e f w := by
  funext r; simp [inlE, mul_smul]
/-- 逐点，将inlE展开为有限和 -/
theorem inlE9 {J:Type*} (s:Finset J) (e:ℕ) (f:J → K[X]) (w:M.W) :
    inlE e (∑ j ∈ s, f j) w = ∑ j ∈ s, inlE e (f j) w := by
  funext r; simp [inlE, Finset.sum_smul]
/-- 按定义，把polyMat化为mat279 -/
theorem mat180 (u:K[X]) (e e':ℕ):polyMat u e e' = mat279 (LinearMap.mulLeft K u) e e' := rfl
/-- 将系数和化为(T f).coeff r -/
theorem coeff55 (T:K[X] →ₗ[K] K[X]) {e:ℕ} {f:K[X]} (hf:f.degree < e) (r:ℕ) :
    ∑ i:Fin e, (T (X^(i:ℕ))).coeff r*f.coeff i = (T f).coeff r := by
  have:f = ∑ i:Fin e, f.coeff i • X^(i:ℕ) := by
    rw [sum_fin (fun i a => a • (X:K[X])^i) (by simp) hf]
    simpa only [smul_eq_C_mul] using (sum_C_mul_X_pow_eq f).symm
  conv_rhs => rw [this]
  simp [mul_comm]
/-- 逐点，把arAct化为inlE -/
theorem arActEqInl (T:K[X] →ₗ[K] K[X]) {e:ℕ} (e':ℕ) {f:K[X]} (hf:f.degree < e) (w:M.W) :
    arAct M.W (mat279 T e e') (inlE e f w) = inlE e' (T f) w := by
  funext r
  simp only [arEqSum, mat279, inlE, ← mul_smul, ← Finset.sum_smul, coeff55 T hf]
/-- 用外延性，将积写作mat279值 -/
theorem mat164 (S T:K[X] →ₗ[K] K[X]) {e e':ℕ} (e'':ℕ) (h: ∀ i < e, (T (X^i)).degree < e') :
    mat279 S e' e''*mat279 T e e' = mat279 (S ∘ₗ T) e e'' := by
  ext r i
  exact coeff55 S (h i i.2) r
/-- 将映射写作A.map值 -/
theorem mat367 (S T:K[X] →ₗ[K] K[X]) {e e':ℕ} (e'':ℕ) (h: ∀ i < e, (T (X^i)).degree < e')
    (A:M.Sub (Fin e)):(A.map (mat279 T e e')).map (mat279 S e' e'') = A.map (mat279 (S ∘ₗ T) e e'') := by
  rw [SMS.Sub.hIdL, mat164 S T e'' h]
/-- 将映射写作A.map值 -/
theorem eE13 (u v:K[X]) {e e':ℕ} (e'':ℕ) (h:e+u.natDegree ≤ e') (A:M.Sub (Fin e)) :
    (A.map (polyMat u e e')).map (polyMat v e' e'') = A.map (polyMat (v*u) e e'') := by
  rw [mat180, mat180, mat180, mat367 _ _ _ fun i hi => degStrictBd le_rfl (degLtE2 hi) h,
    LinearMap.mulLeft_mul]
/-- 用外延性证mat279为一 -/
theorem matEqOne23 (e:ℕ):mat279 (LinearMap.id:K[X] →ₗ[K] K[X]) e e = 1 := by
  ext r i
  simp [mat279, coeff_X_pow, Matrix.one_apply, Fin.val_inj]
/-- 将mat279展开为有限和 -/
theorem mat343 {J:Type*} (s:Finset J) (T:J → K[X] →ₗ[K] K[X]) (e e':ℕ) :
    mat279 (∑ j ∈ s, T j) e e' = ∑ j ∈ s, mat279 (T j) e e' := by
  ext r i
  simp [mat279, Matrix.sum_apply]
/-- 逐点证交换两重求和次序 -/
theorem arAct44 {ι κ J:Type} [Fintype ι] (s:Finset J) (t:J → Matrix κ ι K) (x:ι → M.W) :
    arAct M.W (∑ j ∈ s, t j) x = ∑ j ∈ s, arAct M.W (t j) x := by
  funext r
  simp only [arEqSum, Matrix.sum_apply, Finset.sum_smul, Finset.sum_apply]
  exact Finset.sum_comm
/-- 逐点，将arAct展开为有限和 -/
theorem arEqInl2 (g:Matrix (Fin 2) (Fin 2) K) (e:ℕ) (x:Fin e → M.W) :
    arAct M.W (symMat g e) x = ∑ i:Fin e, inlE e (liMemSm g e i) (x i) := by
  funext r
  simp only [arEqSum, Finset.sum_apply]
  rfl
/-- 用映射定义maxIdealMem -/
def maxIdealMem (g:Matrix (Fin 2) (Fin 2) K) (A:ℕ → M.Sub Unit) (e:ℕ):M.Sub (Fin e) :=
  (piSp fun j:Fin e => A j).map (symMat g e)
/-- 把maxIdealMem化为piSp -/
theorem smsSubGt2 (A:ℕ → M.Sub Unit) (e:ℕ):maxIdealMem 1 A e = piSp fun j:Fin e => A j := by
  rw [maxIdealMem, matEqOne3, SMS.Sub.matEqS]
/-- 逐点证inlE属于maxIdealMem -/
theorem inlIdMem2 (g:Matrix (Fin 2) (Fin 2) K) (A:ℕ → M.Sub Unit) {e j:ℕ} (hj:j < e) {w:M.W}
    (hw:(fun _ => w) ∈ (A j).1):inlE e (liMemSm g e j) w ∈ (maxIdealMem g A e).1 := by
  refine ⟨Pi.single ⟨j, hj⟩ w, (iffEquiv _ _).2 fun i => ?_, ?_⟩
  · by_cases h:i = ⟨j, hj⟩
    · simpa [h] using hw
    · rw [Pi.single_eq_of_ne h]; exact (A i).1.zero_mem
  · rw [arEqInl2, Finset.sum_eq_single ⟨j, hj⟩ (fun i _ h => ?_) (by simp), Pi.single_eq_same]
    funext r; simp [inlE, h]
/-- 用幂律证inlE属于maxIdealMem -/
theorem inlMem {g:Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0) (A:ℕ → M.Sub Unit) {e i:ℕ} {w:M.W}
    (hw: ∀ r, i ≤ r → (fun _ => w) ∈ (A r).1) {f:K[X]} (hf:f.degree < (e-i:ℕ)) :
    inlE e (rowPoly g 0^i*f) w ∈ (maxIdealMem g A e).1 := by
  obtain ⟨c, rfl⟩ := sum290 hg hf
  rw [Finset.mul_sum, inlE9]
  refine Submodule.sum_mem _ fun j _ => ?_
  have hj := j.2
  have:rowPoly g 0^i*liMemSm g (e-i) j = liMemSm g e (i+j) := by
    rw [liMemSm, liMemSm, pow_add, mul_assoc, show e-i-1-j = e-1-(i+j) by omega]
  rw [mul_smul_comm, inlIdIff, this]
  exact Submodule.smul_mem _ _ (inlIdMem2 g A (by omega) (hw _ (by omega)))
/-- 用B控制映射 -/
theorem matLeB2 (g:Matrix (Fin 2) (Fin 2) K) (A:ℕ → M.Sub Unit) (T:K[X] →ₗ[K] K[X]) {e e':ℕ}
    {B:M.Sub (Fin e')} (h: ∀ i < e, ∀ w, (fun _ => w) ∈ (A i).1 → inlE e' (T (liMemSm g e i)) w ∈ B.1) :
    (maxIdealMem g A e).map (mat279 T e e') ≤ B := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  rw [arEqInl2, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [arActEqInl T e' (degLtE4 g i.2)]
  exact h i i.2 _ ((iffEquiv _ _).1 hx i)
/-- 用maxIdealMem控制映射 -/
theorem matBd27 (g:Matrix (Fin 2) (Fin 2) K) {g':Matrix (Fin 2) (Fin 2) K} (hg':g'.det ≠ 0)
    {A A':ℕ → M.Sub Unit} (T:K[X] →ₗ[K] K[X]) {e e':ℕ} (σ:ℕ → ℕ) (hA: ∀ i r, σ i ≤ r → A i ≤ A' r)
    (h: ∀ i < e, ∃ f:K[X], f.degree < (e'-σ i:ℕ) ∧ T (liMemSm g e i) = rowPoly g' 0^σ i*f) :
    (maxIdealMem g A e).map (mat279 T e e') ≤ maxIdealMem g' A' e' := by
  refine matLeB2 g A T fun i hi w hw => ?_
  obtain ⟨f, hf, e⟩ := h i hi
  rw [e]
  exact inlMem hg' A' (fun r hr => hA i r hr hw) hf
/-- 归纳时用a e'控制映射 -/
theorem leBaseLe2 {a:GradedFam M} (h:a.FamIsSaturated) {e e':ℕ} (he:e ≤ e'):(a e).map (polyMat 1 e e') ≤ a e' := by
  induction e', he using Nat.le_induction with
  | base => rw [mat180, LinearMap.mulLeft_one, matEqOne23, SMS.Sub.matEqS]
  | succ n hn ih =>
    have := (SMS.Sub.monoE _ ih).trans (h 0 1 n)
    rw [mat30, eE13 _ _ _ (by simpa using hn)] at this
    simpa using this
/-- 归纳时用a e'控制映射 -/
theorem powBd881 {a:GradedFam M} (h:a.FamIsSaturated) (i:ℕ) {e e':ℕ} (he:e+i ≤ e') :
    (a e).map (polyMat (X^i) e e') ≤ a e' := by
  induction i generalizing e with
  | zero => simpa using leBaseLe2 h he
  | succ i ih =>
    have := (SMS.Sub.monoE _ (h 1 0 e)).trans (ih (e := e+1) (by omega))
    rw [mat30, eE13 _ _ _ (by simp)] at this
    simpa [pow_succ] using this
/-- 用a e'控制映射 -/
theorem rangeDegLe {a:GradedFam M} (h:a.FamIsSaturated) {u:K[X]} {e e':ℕ} (he:e+u.natDegree ≤ e') :
    (a e).map (polyMat u e e') ≤ a e' := by
  have:polyMat u e e' = ∑ i ∈ Finset.range (u.natDegree+1), u.coeff i • polyMat (X^i) e e' := by
    ext r j
    conv_lhs => rw [polyMat, u.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    simp [Matrix.sum_apply, polyMat, mul_assoc]
  rintro _ ⟨x, hx, rfl⟩
  rw [this, arAct44]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [actE]
  exact Submodule.smul_mem _ _ (powBd881 h i (by have := Finset.mem_range.1 hi; omega) ⟨x, hx, rfl⟩)
end sm28
end BinFm
end APF
end
end

/- P.M29656 -/
section
open Polynomial
open scoped BigOperators
noncomputable section
namespace APF
namespace BinFm
namespace sm28
variable {K:Type} [Field K] {M:FMS.{0} K} {q:ℕ}
/-- 用幂定义basisConstr -/
def basisConstr (K:Type) [Field K] (q r:ℕ):K[X] →ₗ[K] K[X] :=
  (basisMonomials K).constr K fun i => if i % q = r then X^(i/q) else 0
/-- 用复合定义linLeft2 -/
def linLeft2 (K:Type) [Field K] (q r:ℕ):K[X] →ₗ[K] K[X] :=
  LinearMap.mulLeft K (X^r) ∘ₗ (expand K q).toLinearMap
/-- 按定义，将linLeft2化为积 -/
theorem expand3 (r:ℕ) (f:K[X]):linLeft2 K q r f = X^r*expand K q f := rfl
/-- 化简求basisConstr的值 -/
theorem pow387 (r i:ℕ):basisConstr K q r (X^i) = if i % q = r then X^(i/q) else 0 := by
  have := (basisMonomials K).constr_basis K (fun i => if i % q = r then (X:K[X])^(i/q) else 0) i
  simpa only [basisConstr, coe_basisMonomials, monomial_one_right_eq_X_pow] using this
/-- 用外延性得S=T -/
theorem sEqT4 {S T:K[X] →ₗ[K] K[X]} (h: ∀ i, S (X^i) = T (X^i)):S = T :=
  (basisMonomials K).ext fun i => by simpa only [coe_basisMonomials, monomial_one_right_eq_X_pow] using h i
/-- 改写得i=q*j+r↔i % q=r∧j=i/q -/
theorem addIff30 {r:ℕ} (hr:r < q) (i j:ℕ):i = q*j+r ↔ i % q = r ∧ j = i/q := by
  constructor
  · rintro rfl
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr]
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact (Nat.div_add_mod i q).symm
/-- 分类，将系数写作f.coeff值 -/
theorem coeff120 {r:ℕ} (hr:r < q) (f:K[X]) (j:ℕ):(basisConstr K q r f).coeff j = f.coeff (q*j+r) := by
  have:lcoeff K j ∘ₗ basisConstr K q r = lcoeff K (q*j+r) := (basisMonomials K).ext fun i => by
    simp only [coe_basisMonomials, monomial_one_right_eq_X_pow, LinearMap.comp_apply, lcoeff_apply, pow387,
      coeff_X_pow, eq_comm (a := q*j+r), addIff30 hr]
    split_ifs with h <;> simp_all [coeff_X_pow]
  exact LinearMap.congr_fun this f
/-- 把comapEqVal化为mat279 -/
theorem getE {r:ℕ} (hr:r < q) (e:ℕ):comapEqVal K q r e = mat279 (basisConstr K q r) e _ := by
  ext j i
  simp [comapEqVal, mat279, coeff120 hr, coeff_X_pow, eq_comm]
/-- 改写得j<(e+q-1-r)/q↔q*j+r<e -/
theorem addIff16 {r:ℕ} (hr:r < q) (e j:ℕ):j < (e+q-1-r)/q ↔ q*j+r < e := by
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), add_mul, mul_comm j q]
  omega
/-- 推出(basisConstr K q r f).degree<e' -/
theorem degStrictBd2 {r:ℕ} (hr:r < q) {f:K[X]} {e e':ℕ} (hf:f.degree < e) (h: ∀ j, q*j+r < e → j < e') :
    (basisConstr K q r f).degree < e' :=
  (degree_lt_iff_coeff_zero _ _).2 fun j hj => by
    rw [coeff120 hr]
    exact (degree_lt_iff_coeff_zero _ _).1 hf _ (not_lt.1 fun h' => (h j h').not_ge hj)
/-- 归纳，将basisConstr化为积 -/
theorem expandEqMul3 (hq:0 < q) (r:ℕ) (a f:K[X]):basisConstr K q r (expand K q a*f) = a*basisConstr K q r f := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, add_mul, ha, hb]
  | monomial n c =>
    have:basisConstr K q r ∘ₗ LinearMap.mulLeft K (X^(q*n)) = LinearMap.mulLeft K (X^n) ∘ₗ basisConstr K q r :=
      sEqT4 fun i => by
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← pow_add, pow387, Nat.mul_add_mod,
          Nat.mul_add_div hq, mul_ite, mul_zero]
    have := LinearMap.congr_fun this f
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at this
    rw [← C_mul_X_pow_eq_monomial, map_mul (expand K q), map_pow (expand K q), expand_C, expand_X,
      ← pow_mul, mul_assoc, mul_assoc, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, this]
/-- 将有限和化为LinearMap.id -/
theorem sumEqMap (hq:0 < q): ∑ r:Fin q, linLeft2 K q r ∘ₗ basisConstr K q r = LinearMap.id :=
  sEqT4 fun i => by
    rw [LinearMap.sum_apply, Finset.sum_eq_single ⟨i % q, Nat.mod_lt i hq⟩ (fun r _ h => ?_) (by simp)]
    · simp [pow387, expand3, ← pow_mul, ← pow_add, Nat.mod_add_div]
    · rw [LinearMap.comp_apply, pow387, ite_eq_right fun h' => h (Fin.ext h'.symm), map_zero]
/-- 用arAct刻画x∈(a.pull q e).1 -/
theorem frameIff {a:GradedFam M} {e:ℕ} {x:Fin e → M.W} :
    x ∈ (a.pull q e).1 ↔ ∀ r:Fin q, arAct M.W (comapEqVal K q r e) x ∈ (a _).1 := by
  refine ⟨fun h r => (iInf_le (fun r:Fin q => (a _).comap (comapEqVal K q r e)) r :) h, fun h => ?_⟩
  rw [GradedFam.pull, ← Finset.inf_univ_eq_iInf]
  exact (SMS.Sub.infE _ _).ge (Submodule.mem_finsetInf.2 fun r _ => h r)
/-- 将mat279 T e e'展开为有限和 -/
theorem sum238 (hq:0 < q) (T:K[X] →ₗ[K] K[X]) (e e':ℕ) :
    mat279 T e e' = ∑ r:Fin q, mat279 (T ∘ₗ linLeft2 K q r) ((e+q-1-r)/q) e'*comapEqVal K q r e := by
  have:T = ∑ r:Fin q, (T ∘ₗ linLeft2 K q r) ∘ₗ basisConstr K q r := LinearMap.ext fun f => by
    conv_lhs => rw [← LinearMap.id_apply (R := K) f, ← sumEqMap hq, LinearMap.sum_apply, map_sum]
    rw [LinearMap.sum_apply]; rfl
  conv_lhs => rw [this, mat343]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [getE r.2, mat164 _ _ _ fun i hi => degStrictBd2 r.2 (degLtE2 hi) fun j => (addIff16 r.2 e j).2]
/-- 用B控制映射 -/
theorem pullBd (hq:0 < q) {a:GradedFam M} (T:K[X] →ₗ[K] K[X]) {e e':ℕ} {B:M.Sub (Fin e')}
    (h: ∀ r < q, (a ((e+q-1-r)/q)).map (mat279 (T ∘ₗ linLeft2 K q r) _ e') ≤ B) :
    (a.pull q e).map (mat279 T e e') ≤ B := by
  rintro _ ⟨x, hx, rfl⟩
  rw [sum238 hq, arAct44]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [arActE]
  exact h r r.2 ⟨_, frameIff.1 hx r, rfl⟩
/-- 改写得B≤a.pull q e -/
theorem pull4 {a:GradedFam M} {e:ℕ} {B:M.Sub (Fin e)}
    (h: ∀ r < q, B.map (mat279 (basisConstr K q r) e _) ≤ a ((e+q-1-r)/q)):B ≤ a.pull q e :=
  le_iInf fun r => by rw [getE r.2]; exact SMS.Sub.comapSmIff.1 (h r r.2)
/-- 推出a.pull q e≤b.pull q e -/
theorem pullBd2 {a b:GradedFam M} {e:ℕ} (h: ∀ r < q, a ((e+q-1-r)/q) ≤ b _):a.pull q e ≤ b.pull q e :=
  iInf_mono fun r => SMS.Sub.monotoneSetoid _ (h r r.2)
/-- 用a.pull q e'控制映射 -/
theorem pullBd3 (hq:0 < q) {a:GradedFam M} (h:a.FamIsSaturated) {u:K[X]} {e e':ℕ} (he:e+u.natDegree ≤ e') :
    (a.pull q e).map (polyMat u e e') ≤ a.pull q e' := by
  refine pull4 fun r hr => ?_
  rw [mat180, mat367 _ _ _ fun i hi => degStrictBd le_rfl (degLtE2 hi) he]
  refine pullBd hq _ fun s hs => ?_
  have op:(basisConstr K q r ∘ₗ LinearMap.mulLeft K u) ∘ₗ linLeft2 K q s =
      LinearMap.mulLeft K (basisConstr K q r (u*X^s)) := LinearMap.ext fun f => by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, expand3]
    rw [← mul_assoc, mul_comm, expandEqMul3 hq, mul_comm]
  rw [op, ← mat180]
  rcases eq_or_ne (basisConstr K q r (u*X^s)) 0 with h0 | h0
  · rintro _ ⟨x, -, rfl⟩
    rw [h0, show polyMat (0:K[X]) _ _ = 0 by ext; simp [polyMat], arEqZero]
    exact zero_mem _
  obtain ⟨n, hn⟩: ∃ n, n = (e+q-1-s)/q := ⟨_, rfl⟩
  rcases n with _ | n
  · rw [← hn]
    rintro _ ⟨x, -, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
    exact zero_mem _
  refine rangeDegLe h ?_
  have h₁:q*n+s < e := (addIff16 hs e n).1 (by omega)
  have h₂:q*(basisConstr K q r (u*X^s)).natDegree+r ≤ u.natDegree+s := by
    have := leadingCoeff_ne_zero.2 h0
    rw [leadingCoeff, coeff120 hr] at this
    exact (le_natDegree_of_ne_zero this).trans (natDegree_mul_le.trans (by simp))
  have := (addIff16 hr e' (n+(basisConstr K q r (u*X^s)).natDegree)).2 (by rw [mul_add]; omega)
  omega
/-- 定义ExpandH -/
def ExpandH (K:Type) [Field K] (q:ℕ):Prop :=
  0 < q ∧ ∀ α β:K, (C α*X+C β)^q = expand K q (C (α^q)*X+C (β^q))
/-- 用外延性得(a.pull q).IsSaturated -/
theorem pullIsSaturated (hq:ExpandH K q) {a:GradedFam M} (h:a.IsSaturated) (hm:a.FamIsSaturated):(a.pull q).IsSaturated := by
  intro α β e hNeA
  rw [mat30]
  refine le_antisymm (pull4 fun r hr => ?_)
    (SMS.Sub.comapSmIff.1 (pullBd3 hq.1 hm (Nat.add_le_add_left natDegree_linear_le e)))
  have hne':(α^q, β^q) ≠ 0 := fun h0 => hNeA (by
    rw [Prod.ext_iff] at h0 ⊢
    exact ⟨pow_eq_zero_iff hq.1.ne' |>.1 h0.1, pow_eq_zero_iff hq.1.ne' |>.1 h0.2⟩)
  have idx:(e+q-1-r)/q+1 = (e+q+q-1-r)/q := by
    rw [show e+q+q-1-r = e+q-1-r+q by omega, Nat.add_div_right _ hq.1]
  have lin:(C α*X+C β).natDegree ≤ 1 := natDegree_linear_le
  rw [← h _ _ _ hne', ← SMS.Sub.comapSmIff, mat30, mat180 (C (α^q)*X+C (β^q)), idx,
    mat367 _ _ _ fun i hi => degStrictBd2 hr (degLtE2 hi) fun j => (addIff16 hr e j).2]
  have op:LinearMap.mulLeft K (C (α^q)*X+C (β^q)) ∘ₗ basisConstr K q r =
      basisConstr K q r ∘ₗ LinearMap.mulLeft K ((C α*X+C β)^(q-1)*(C α*X+C β)) := LinearMap.ext fun f => by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← pow_succ, Nat.sub_add_cancel hq.1, hq.2, expandEqMul3 hq.1]
  have deg:((C α*X+C β)^(q-1)).natDegree ≤ q-1 := by simpa using natDegree_pow_le_of_le (q-1) lin
  have totalDegreeLeMul := natDegree_mul_le (p := (C α*X+C β)^(q-1)) (q := C α*X+C β)
  rw [op, ← mat367 _ _ _ fun i hi => degStrictBd le_rfl (degLtE2 hi) (show _ ≤ e+q by omega), ← mat180,
    ← eE13 _ _ (e' := e+1) _ (by omega), ← getE hr, SMS.Sub.comapSmIff]
  refine le_trans ?_ (iInf_le (fun r:Fin q => (a _).comap (comapEqVal K q r (e+q))) ⟨r, hr⟩)
  exact (SMS.Sub.monoE _ (SMS.Sub.comapSmIff.2 le_rfl)).trans (pullBd3 hq.1 hm (by omega))
/-- 用S控制映射 -/
theorem pullLeS (hq:0 < q) {a:GradedFam M} (p:K × K) (e:ℕ) {S:M.Sub Unit}
    (h: ∀ n, (a n).map (monomialRow (p.1^q, p.2^q) n) ≤ S):(a.pull q e).map (monomialRow p e) ≤ S := by
  have:monomialRow p e = ∑ r:Fin q, (p.1^(r:ℕ)*p.2^(e-1-r-q*((e+q-1-r)/q-1))) •
      (monomialRow (p.1^q, p.2^q) ((e+q-1-r)/q)*comapEqVal K q r e) := by
    ext _ i
    have hr := Nat.mod_lt i hq
    have hi := (Nat.div_add_mod i q).symm
    have hj := (addIff16 hr e (i/q)).2 (hi ▸ i.2)
    rw [Matrix.sum_apply, Finset.sum_eq_single ⟨i % q, hr⟩ (fun r _ h => ?_) (by simp), Matrix.smul_apply,
      Matrix.mul_apply, Finset.sum_eq_single ⟨i/q, hj⟩ (fun j _ h => ?_) (by simp)]
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt hj
      have := (addIff16 hr e (i/q+n)).1 (by omega)
      simp only [monomialRow, comapEqVal, ← hi, ite_true, mul_one, smul_eq_mul, ← pow_mul, hn]
      rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
      rw [mul_add] at this
      congr 2
      · omega
      · rw [show (i:ℕ)/q+n+1-1-i/q = n by omega, Nat.add_sub_cancel, mul_add]; omega
    · rw [comapEqVal, ite_eq_right fun h' => h (Fin.ext ((addIff30 hr _ _).1 h').2), mul_zero]
    · rw [Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_zero fun j _ => ?_, smul_zero]
      rw [comapEqVal, ite_eq_right fun h' => h (Fin.ext ((addIff30 r.2 _ _).1 h').1.symm), mul_zero]
  rintro _ ⟨x, hx, rfl⟩
  rw [this, arAct44]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [actE, arActE]
  exact Submodule.smul_mem _ _ (h _ ⟨_, frameIff.1 hx r, rfl⟩)
/-- 双向比较求maxIdealMem的值 -/
theorem famE3 (hq:0 < q) {g g':Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0) (hg':g'.det ≠ 0)
    (hl:rowPoly g' 0^q = expand K q (rowPoly g 0)) {A:ℕ → M.Sub Unit} (hA:Monotone A) (e:ℕ) :
    maxIdealMem g' (fun j => A (j/q)) e = GradedFam.pull q (maxIdealMem g A) e := by
  refine le_antisymm (pull4 fun r hr => ?_) ?_
  · refine matBd27 g' hg _ (· / q) (fun i s h => hA h) fun i hi => ?_
    have hi' := Nat.div_add_mod i q
    refine ⟨basisConstr K q r (rowPoly g' 0^(i % q)*rowPoly g' 1^(e-1-i)),
      degStrictBd2 hr (degStrictBd (natLeN g' 0 _) (degLtSub g' hi) le_rfl) fun j hj => ?_, ?_⟩
    · have := (addIff16 hr e (j+i/q)).2 (by rw [mul_add]; omega)
      omega
    · rw [← expandEqMul3 hq, map_pow, ← hl, ← pow_mul, ← mul_assoc, ← pow_add, hi', liMemSm]
  · rw [← SMS.Sub.matEqS (GradedFam.pull q (maxIdealMem g A) e), ← matEqOne23]
    refine pullBd hq _ fun r hr => ?_
    refine matBd27 g hg' _ (q * ·) (fun i s h => hA ((Nat.le_div_iff_mul_le hq).2 (by rwa [mul_comm])))
      fun i hi => ⟨X^r*expand K q (rowPoly g 1^((e+q-1-r)/q-1-i)), degLtE ?_, ?_⟩
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt hi
      have h₁ := (addIff16 hr e (i+n)).1 (by omega)
      have h₂ := Nat.mul_le_mul_right q (natLeN g 1 n)
      rw [show (e+q-1-r)/q-1-i = n by omega]
      refine natDegree_mul_le.trans_lt ?_
      rw [natDegree_X_pow, natDegree_expand, mul_add] at *
      rw [mul_comm n q] at h₂
      omega
    · rw [LinearMap.id_comp, expand3, liMemSm, map_mul, map_pow, ← hl, pow_mul]
      ring
end sm28
end BinFm
end APF
end
end

/- P.M22454 -/
section
open Polynomial
open scoped BigOperators
noncomputable section
namespace APF
namespace BinFm
namespace ComapEqTrunc
open SMS.Sub FMS
variable {K:Type} [Field K] {M:FMS.{0} K} {ι:Type}
/-- 取detNeZero2为(f j).coeff i -/
def detNeZero2 (f:ι → K[X]) (n:ℕ):Matrix (Fin n) ι K := fun i j => (f j).coeff i
/-- 逐项，将积写作detNeZero2值 -/
theorem mul126 (p:K[X]) {f:ι → K[X]} {n:ℕ} (hf: ∀ j, (f j).natDegree < n) (n':ℕ) :
    polyMat p n n'*detNeZero2 f n = detNeZero2 (fun j => p*f j) n' := by
  ext i j
  simp only [Matrix.mul_apply, polyMat, detNeZero2]
  conv_rhs => rw [(f j).as_sum_range_C_mul_X_pow' (hf j), Finset.mul_sum, finsetSum_coeff]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm, coeff_C_mul, mul_comm]
/-- 用p.natDegree+j控制次数 -/
theorem natBd11 (p:K[X]) (j:ℕ):(p*X^j).natDegree ≤ p.natDegree+j :=
  natDegree_mul_le.trans (by simp)
/-- 整数运算，将积写作polyMat值 -/
theorem eId2 (p':K[X]) {p:K[X]} {e e':ℕ} (hp:p.natDegree+e ≤ e') (e'':ℕ) :
    polyMat p' e' e''*polyMat p e e' = polyMat (p'*p) e e'' := by
  refine (mul126 p' (f := fun j:Fin e => p*X^(j:ℕ)) (fun j => ?_) e'').trans ?_
  · have := natBd11 p j
    omega
  · simp only [← mul_assoc]
    rfl
/-- 化简得trunc K q e=polyMat 1 e q -/
theorem ps4 (q e:ℕ):trunc K q e = polyMat 1 e q := by
  ext i j
  simp [trunc, polyMat, coeff_X_pow]
/-- 用外延性证polyMat为一 -/
theorem one11 (e:ℕ):polyMat (1:K[X]) e e = 1 := by
  ext i j
  simp [polyMat, coeff_X_pow, Matrix.one_apply, Fin.ext_iff]
/-- 将积写作detNeZero2值 -/
theorem trunc11 {f:ι → K[X]} {n:ℕ} (hf: ∀ j, (f j).natDegree < n) (q:ℕ) :
    trunc K q n*detNeZero2 f n = detNeZero2 f q := by
  simp only [ps4, mul126 1 hf, one_mul]
/-- 将积写作polyMat值 -/
theorem trunc4 {p:K[X]} {e e':ℕ} (hp:p.natDegree+e ≤ e') (q:ℕ) :
    trunc K q e'*polyMat p e e' = polyMat p e q := by
  rw [ps4, eId2 1 hp, one_mul]
/-- 分类，将积写作polyMat值 -/
theorem truncEqPow (r:K[X]) {i q n:ℕ} (hn:n ≤ q+i) (e:ℕ) :
    polyMat (r*X^i) q n*trunc K q e = polyMat (r*X^i) e n := by
  ext m j
  simp only [Matrix.mul_apply, trunc, mul_ite, mul_one, mul_zero]
  by_cases hj:(j:ℕ) < q
  · rw [Finset.sum_eq_single ⟨j, hj⟩ (fun k _ hk => ite_eq_right fun h => hk (Fin.ext h)) (by simp), ite_eq_left rfl]
    rfl
  · rw [Finset.sum_eq_zero fun k _ => ite_eq_right (by omega), polyMat, mul_assoc, ← pow_add, coeff_mul_X_pow',
      ite_eq_right]
    omega
/-- 将积写作trunc值 -/
theorem trunc3 {q q':ℕ} (h:q ≤ q') (e:ℕ):trunc K q q'*trunc K q' e = trunc K q e := by
  simpa [← ps4] using truncEqPow (1:K[X]) (i := 0) h e
/-- 计算comap在底元处的值 -/
theorem comapEqSub3 (i q:ℕ) :
    comap (trunc K i (q+i)) (⊥ : M.Sub _) = (⊤ : M.Sub _).map (polyMat (X^i) q (q+i)) := by
  apply le_antisymm
  · intro x hx
    refine ⟨fun k => x ⟨k+i, by omega⟩, xMemSub _, funext fun r => ?_⟩
    simp only [arEqSum, polyMat, ← pow_add, coeff_X_pow, ite_smul, one_smul, zero_smul]
    by_cases hr:(r:ℕ) < i
    · have h := congrFun (subIff3.1 (sysActIff.1 hx)) ⟨r, hr⟩
      rw [arEqSum, Finset.sum_eq_single r (fun k _ hk => by simp [trunc, Fin.ext_iff.not.1 hk.symm])
        (by simp)] at h
      rw [Finset.sum_eq_zero fun k _ => ite_eq_right (by omega)]
      simpa [trunc] using h.symm
    · rw [Finset.sum_eq_single ⟨r-i, by omega⟩ (fun k _ hk => ite_eq_right fun h => hk (Fin.ext (by simp; omega)))
        (by simp), ite_eq_left (by simp; omega)]
      congr 1
      exact Fin.ext (by simp; omega)
  · rw [← comapSmIff, SMS.Sub.hIdL, trunc4 (by simp [add_comm])]
    have:polyMat (X^i:K[X]) q i = 0 := by
      ext r k
      rw [polyMat, ← pow_add, coeff_X_pow, ite_eq_right (by omega), Matrix.zero_apply]
    rw [this, matEqBot]
/-- 化简证逆像为底元 -/
theorem comapEqBot5 (i q:ℕ):comap (polyMat (X^i:K[X]) q (q+i)) (⊥ : M.Sub _) = ⊥ :=
  smsSub5 (pow_ne_zero i X_ne_zero) q i (by simp)
/-- 推出(C α*X+C β).natDegree≤1 -/
theorem natLeOne (α β:K):(C α*X+C β).natDegree ≤ 1 := natDegree_linear_le
/-- 用e控制次数 -/
theorem natLtE (g:Matrix (Fin 2) (Fin 2) K) {e:ℕ} (j:Fin e) :
    (rowPoly g 0^(j:ℕ)*rowPoly g 1^(e-1-j)).natDegree < e := by
  have h: ∀ i n, (rowPoly g i^n).natDegree ≤ n := fun i n =>
    natDegree_pow_le.trans ((Nat.mul_le_mul_left n (natLeOne (g i 0) (g i 1))).trans_eq (mul_one n))
  have := natDegree_mul_le.trans (add_le_add (h 0 j) (h 1 (e-1-j)))
  omega
/-- 将积写作detNeZero2值 -/
theorem truncEqBd (g:Matrix (Fin 2) (Fin 2) K) (n e:ℕ):trunc K n e*symMat g e =
    detNeZero2 (fun j:Fin e => rowPoly g 0^(j:ℕ)*rowPoly g 1^(e-1-j)) n :=
  trunc11 (natLtE g) n
variable {a:GradedFam M}
/-- 用bot_le推出a.FamIsSaturated -/
theorem mkEqZeroBotLe (h:a.IsSaturated):a.FamIsSaturated := fun α β e => by
  by_cases h₀:(α, β) = 0
  · obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.1 h₀
    have:linMat (0:K) 0 e = 0 := by
      ext i j
      simp [linMat]
    rw [this, matEqBot]
    exact bot_le
  · exact comapSmIff.2 (h α β e h₀).ge
/-- 归纳时用a (e+d)控制映射 -/
theorem powLeAdd10 (h:a.FamIsSaturated) (e d:ℕ): ∀ k ≤ d, (a e).map (polyMat (X^k) e (e+d)) ≤ a (e+d) := by
  induction d with
  | zero =>
    intro k hk
    rw [Nat.le_zero.1 hk, pow_zero]
    exact le_of_eq (by rw [show polyMat (1:K[X]) e (e+0) = 1 from one11 e, SMS.Sub.matEqS]; rfl)
  | succ d ih =>
    have step: ∀ (α β:K) (k:ℕ), k ≤ d →
        (a e).map (polyMat ((C α*X+C β)*X^k) e (e+d+1)) ≤ a (e+d+1) := fun α β k hk => by
      rw [← eId2 _ (e' := e+d) (by simp; omega), ← SMS.Sub.hIdL, ← mat30]
      exact (monoE _ (ih k hk)).trans (h α β _)
    intro k hk
    rw [← add_assoc]
    rcases hk.eq_or_lt with rfl | hk
    · simpa [pow_succ'] using step 1 0 d le_rfl
    · simpa using step 0 1 k (by omega)
/-- 用a e'控制映射 -/
theorem eqZeroOrPosSubsingletonLe (h:a.FamIsSaturated) {p:K[X]} {e e':ℕ} (hp: ∀ j < e, p.natDegree+j < e') :
    (a e).map (polyMat p e e') ≤ a e' := by
  rcases e.eq_zero_or_pos with rfl | he
  · rw [Subsingleton.elim (polyMat p 0 e') 0, matEqBot]
    exact bot_le
  obtain ⟨d, rfl⟩: ∃ d, e' = e+d := ⟨e'-e, by have := hp (e-1) (by omega); omega⟩
  have hd:p.natDegree ≤ d := by
    have := hp (e-1) (by omega)
    omega
  have:polyMat p e (e+d) = ∑ k ∈ Finset.range (p.natDegree+1), p.coeff k • polyMat (X^k) e (e+d) := by
    ext i j
    conv_lhs => rw [polyMat, p.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    simp only [Matrix.sum_apply, Matrix.smul_apply, polyMat, mul_assoc, coeff_C_mul, smul_eq_mul]
  rw [this]
  exact sumLeB2 _ _ fun k hk => (matLeS _ _ _).trans
    (powLeAdd10 h e d k (by have := Finset.mem_range.1 hk; omega))
/-- 要求FamTrunc含deg及comap_eq -/
structure FamTrunc (a:GradedFam M) (p:K[X]) (d:ℕ):Prop where
  deg:p.natDegree ≤ d
  comap_eq: ∀ e e', e' = e+d → (a e').comap (polyMat p e e') = a e
/-- 化简得FamTrunc a 1 0 -/
theorem FamTrunc.ackMem:FamTrunc a 1 0 :=
  ⟨by simp, fun e e' h => by rw [h.trans (add_zero e), one11, SMS.Sub.comapIffVal4]⟩
/-- 改写得FamTrunc a (C α*X+C β) 1 -/
theorem FamTrunc.degNeEval (h:a.IsSaturated) {α β:K} (h₀:(α, β) ≠ 0):FamTrunc a (C α*X+C β) 1 :=
  ⟨natLeOne α β, by rintro e _ rfl; rw [← mat30]; exact h α β e h₀⟩
/-- 改写得FamTrunc a (p*p') (d+d') -/
theorem FamTrunc.mul {p p':K[X]} {d d':ℕ} (h:FamTrunc a p d) (h':FamTrunc a p' d'):FamTrunc a (p*p') (d+d') where
  deg := natDegree_mul_le.trans (add_le_add h.deg h'.deg)
  comap_eq e e' he := by
    rw [← eId2 p (e' := e+d') (by have := h'.deg; omega), ← comapEqV,
      h.comap_eq _ _ (by omega), h'.comap_eq _ _ rfl]
/-- 对n归纳得FamTrunc a (p^n) n -/
theorem FamTrunc.pow {p:K[X]} (h:FamTrunc a p 1) (n:ℕ):FamTrunc a (p^n) n := by
  induction n with
  | zero => simpa using FamTrunc.ackMem
  | succ n ih => exact pow_succ p n ▸ ih.mul h
/-- 对s归纳证求和保持FamTrunc -/
theorem FamTrunc.inlMemInr {J:Type} (s:Finset J) {p:J → K[X]} {d:J → ℕ} (h: ∀ j, FamTrunc a (p j) (d j)) :
    FamTrunc a (∏ j ∈ s, p j) (∑ j ∈ s, d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using FamTrunc.ackMem
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (h j).mul ih
/-- 化简得FamTrunc a (X^n) n -/
theorem FamTrunc.polyMvP16 (h:a.IsSaturated) (n:ℕ):FamTrunc a (X^n) n := by
  simpa using (FamTrunc.degNeEval h (α := 1) (β := 0) (by simp)).pow n
end ComapEqTrunc
end BinFm
end APF
end
end

/- P.M59150 -/
section
open Polynomial
open scoped BigOperators
noncomputable section
namespace APF
namespace BinFm
namespace ComapEqTrunc
open SMS.Sub FMS
variable {K:Type} [Field K] {M:FMS.{0} K} {ι:Type} {q:ℕ}
/-- 取lengthA为(e+q-1-r)/q -/
abbrev lengthA (q r e:ℕ):ℕ := (e+q-1-r)/q
/-- 改写得j<lengthA q r e↔q*j+r<e -/
theorem addIff13 {r:ℕ} (hr:r < q) {e j:ℕ}:j < lengthA q r e ↔ q*j+r < e := by
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), add_mul, mul_comm j q]
  omega
/-- 整数运算，将lengthA化为和 -/
theorem add181 {r:ℕ} (hr:r < q) (e:ℕ):lengthA q r (e+q) = lengthA q r e+1 := by
  rw [lengthA, lengthA, ← Nat.add_div_right _ (by omega:0 < q)]
  congr 1
  omega
/-- 整数运算得lengthA q r (q*m)=m -/
theorem mulEqM {r:ℕ} (hr:r < q) (m:ℕ):lengthA q r (q*m) = m := by
  refine eq_of_forall_lt_iff fun j => (addIff13 hr).trans ⟨fun h => ?_, fun h => ?_⟩
  · exact lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.le_add_right _ r) h) q.zero_le
  · have := Nat.mul_le_mul_left q (show j+1 ≤ m from h)
    rw [mul_add] at this
    omega
/-- 以q*j+r为首项构造comapNe -/
def comapNe (e:ℕ) (r:Fin q) (j:Fin (lengthA q r e)):Fin e := ⟨q*j+r, (addIff13 r.2).1 j.2⟩
/-- 用外延性证函数为双射 -/
theorem bijGtComapNe (hq:0 < q) (e:ℕ) :
    Function.Bijective fun p:Σ r:Fin q, Fin (lengthA q r e) => comapNe e p.1 p.2 := by
  constructor
  · rintro ⟨r, j⟩ ⟨r', j'⟩ h
    have h:q*j+r = q*j'+r' := congrArg Fin.val h
    obtain rfl:r = r' := Fin.ext <| by
      have := congrArg (· % q) h
      simpa [Nat.mod_eq_of_lt] using this
    obtain rfl:j = j' := Fin.ext (Nat.eq_of_mul_eq_mul_left hq (by omega))
    rfl
  · intro i
    exact ⟨⟨⟨i % q, Nat.mod_lt _ hq⟩, ⟨i/q, (addIff13 (Nat.mod_lt _ hq)).2 (by rw [Nat.div_add_mod]; exact i.2)⟩⟩,
      Fin.ext (Nat.div_add_mod i q)⟩
/-- 将有限和化为e -/
theorem icoEqExp (hq:0 < q) (e:ℕ): ∑ r:Fin q, lengthA q r e = e := by
  simpa using Fintype.card_of_bijective (bijGtComapNe hq e)
/-- 由lt_succ_iff推得add257 -/
theorem add257 (hq:0 < q) (r:Fin q) (e:ℕ) :
    (r = ⟨e % q, Nat.mod_lt _ hq⟩ → lengthA q r e = e/q ∧ lengthA q r (e+1) = e/q+1) ∧
      (r ≠ ⟨e % q, Nat.mod_lt _ hq⟩ → lengthA q r (e+1) = lengthA q r e) := by
  have he := Nat.div_add_mod e q
  refine ⟨?_, fun hr => eq_of_forall_lt_iff fun j => ?_⟩
  · rintro rfl
    constructor <;> refine eq_of_forall_lt_iff fun j => (addIff13 (Nat.mod_lt _ hq)).trans ?_
    · rw [← Nat.mul_lt_mul_left (b := j) hq]
      omega
    · rw [Nat.lt_succ_iff (m := j), ← Nat.mul_le_mul_left_iff (n := j) hq]
      omega
  · rw [addIff13 r.2, addIff13 r.2]
    have:q*j+r ≠ e := fun h => hr (Fin.ext (by simp [← h, Nat.mod_eq_of_lt]))
    omega
/-- 把a.pull q e化为sub55 -/
theorem pullEqApprox (a:GradedFam M) (e:ℕ):a.pull q e = sub55 (comapNe e) fun r:Fin q => a (lengthA q r e) := by
  refine iInf_congr fun r => congrArg (comap · _) ?_
  ext j i
  simp [comapEqVal, selA, comapNe, Fin.ext_iff]
/-- 将rank展开为有限和 -/
theorem pullEqSum2 (hq:0 < q) (a:GradedFam M) (e:ℕ):rank (a.pull q e) = ∑ r:Fin q, rank (a (lengthA q r e)) := by
  rw [pullEqApprox, sum34 (bijGtComapNe hq e)]
/-- 用a'.pull q e'控制映射 -/
theorem pullBd (hq:0 < q) {a a':GradedFam M} {e e':ℕ} {t:Matrix (Fin e') (Fin e) K}
    (h: ∀ r' r:Fin q, (a (lengthA q r e)).map (t.submatrix (comapNe e' r') (comapNe e r)) ≤ a' (lengthA q r' e')) :
    (a.pull q e).map t ≤ a'.pull q e' := by
  rw [pullEqApprox, pullEqApprox]
  exact iffAppLe _ fun r' => bBd6 (bijGtComapNe hq e) (h r')
/-- 对u归纳，把系数化为积 -/
theorem expandEqCoeff2 {P:K[X]} (hP:P.natDegree < q) (u:K[X]) (j:ℕ) {r:ℕ} (hr:r < q) :
    (P*expand K q u).coeff (q*j+r) = P.coeff r*u.coeff j := by
  induction u using Polynomial.induction_on' with
  | add u v hu hvAux => simp only [map_add (expand K q), mul_add, coeff_add, hu, hvAux]
  | monomial m c =>
    rw [expand_monomial, ← C_mul_X_pow_eq_monomial, mul_left_comm, coeff_C_mul, coeff_mul_X_pow', coeff_monomial,
      mul_comm m q]
    rcases lt_trichotomy m j with h | rfl | h
    · have := Nat.mul_le_mul_left q (show m+1 ≤ j from h)
      rw [mul_add] at this
      rw [coeff_eq_zero_of_natDegree_lt (n := q*j+r-q*m) (by omega)]
      simp [h.ne]
    · simp [mul_comm]
    · have := Nat.mul_le_mul_left q (show j+1 ≤ m from h)
      rw [mul_add] at this
      rw [ite_eq_right (by omega)]
      simp [h.ne']
/-- 把submatrix化为数乘 -/
theorem submatEqCoeff {f u:ι → K[X]} {P:K[X]} (hP:P.natDegree < q) (h: ∀ j, f j = P*expand K q (u j))
    (n:ℕ) (r:Fin q):(detNeZero2 f n).submatrix (comapNe n r) id = P.coeff r • detNeZero2 u (lengthA q r n) := by
  ext i j
  exact (congrArg (fun z : K[X] => z.coeff (q*i+r)) (h j)).trans (expandEqCoeff2 hP (u j) i r.2)
/-- 把submatrix化为数乘 -/
theorem submatEqCoeff2 (hq:0 < q) (k e e':ℕ) (r' r:Fin q) :
    (polyMat (X^k:K[X]) e e').submatrix (comapNe e' r') (comapNe e r) =
      (X^((k+r) % q):K[X]).coeff r' • polyMat (X^((k+r)/q)) (lengthA q r e) (lengthA q r' e') := by
  refine submatEqCoeff (f := fun j => X^k*X^(comapNe e r j:ℕ)) (by simpa using Nat.mod_lt _ hq) (fun j => ?_) e' r'
  simp only [comapNe, map_pow, expand_X, ← pow_mul, ← pow_add]
  congr 1
  have := Nat.div_add_mod (k+r) q
  rw [mul_add]
  omega
/-- 环化简，把submatrix化为数乘 -/
theorem expandEqCoeff (u:K[X]) (e e':ℕ) (r' r:Fin q) :
    (polyMat (expand K q u) e e').submatrix (comapNe e' r') (comapNe e r) =
      (X^(r:ℕ):K[X]).coeff r' • polyMat u (lengthA q r e) (lengthA q r' e') := by
  refine submatEqCoeff (f := fun j => expand K q u*X^(comapNe e r j:ℕ)) (by simp) (fun j => ?_) e' r'
  simp only [comapNe, map_mul, map_pow, expand_X, ← pow_mul, pow_add]
  ring
variable {a:GradedFam M}
/-- 分类时用a.pull q e'控制映射 -/
theorem pullBd4 (hq:0 < q) (h:a.FamIsSaturated) {k e e':ℕ} (hk:k+e ≤ e') :
    (a.pull q e).map (polyMat (X^k) e e') ≤ a.pull q e' := by
  refine pullBd hq fun r' r => ?_
  rw [submatEqCoeff2 hq, coeff_X_pow]
  split_ifs with hr
  · rw [one_smul]
    refine eqZeroOrPosSubsingletonLe h fun j hj => (addIff13 r'.2).2 ?_
    have := Nat.div_add_mod (k+r) q
    rw [addIff13 r.2] at hj
    rw [natDegree_X_pow, mul_add]
    omega
  · rw [zero_smul, matEqBot]
    exact bot_le
/-- 化简得(a.pull q).FamIsSaturated -/
theorem pullA11 (hq:0 < q) (h:a.FamIsSaturated):(a.pull q).FamIsSaturated := fun α β e => by
  have:linMat α β e = α • polyMat (X^1) e (e+1)+β • polyMat (X^0) e (e+1) := by
    ext i j
    simp [mat30, polyMat, add_mul, mul_assoc]
  rw [this]
  exact (addBd21 _ _ _).trans (sup_le
    ((matLeS _ _ _).trans (pullBd4 hq h (by omega)))
    ((matLeS _ _ _).trans (pullBd4 hq h (by omega))))
/-- 用a.pull q e控制逆像 -/
theorem pullBd5 (hq:0 < q) {u:K[X]} (h:FamTrunc a u 1) (e:ℕ) :
    (a.pull q (e+q)).comap (polyMat (expand K q u) e (e+q)) ≤ a.pull q e := by
  intro x hx
  rw [pullEqApprox] at hx ⊢
  refine (iffApp _).2 fun r => ?_
  rw [← h.comap_eq _ _ (add181 r.2 e)]
  have hr:arAct M.W ((polyMat (expand K q u) e (e+q)).submatrix (comapNe _ r) id) x ∈ (a _).1 :=
    (iffApp _).1 (sysActIff.1 hx) r
  rw [arAct62 (bijGtComapNe hq e), Finset.sum_eq_single r (fun r' _ hr' => ?_) (by simp)] at hr
  · simpa [expandEqCoeff] using hr
  · simp [expandEqCoeff, coeff_X_pow, Fin.ext_iff.not.1 hr'.symm]
/-- 分情形，将幂写作expand值 -/
theorem powEqExpand (Λ:Frobenius K) (α β:K) :
    (C α*X+C β)^Λ.q = expand K Λ.q (C (Λ.φ α)*X+C (Λ.φ β)) := by
  rw [map_add, map_mul, expand_C, expand_C, expand_X]
  rcases eq_or_ne α 0 with rfl | hα
  · simp [Λ.apply_eq_pow, Λ.q_pos.ne']
  · have:C α*X+C β = C α*(X-C (-β/α)) := by
      rw [mul_sub, ← C_mul, mul_div_cancel₀ _ hα, C_neg, sub_neg_eq_add]
    rw [this, mul_pow, Λ.poly, ← C_pow, ← Λ.apply_eq_pow, mul_sub, ← C_mul, ← map_mul, mul_div_cancel₀ _ hα, map_neg, C_neg,
      sub_neg_eq_add]
/-- 化简得(Λ.φ α,Λ.φ β)≠0 -/
theorem valNeZero107 (Λ:Frobenius K) {α β:K} (h:(α, β) ≠ 0):(Λ.φ α, Λ.φ β) ≠ 0 := by
  simpa using h
/-- 改写得(a.pull Λ.q).IsSaturated -/
theorem pullIsSaturated (Λ:Frobenius K) (h:a.IsSaturated):(a.pull Λ.q).IsSaturated := fun α β e h₀ => by
  have hmul := pullA11 Λ.q_pos (mkEqZeroBotLe h)
  refine le_antisymm ?_ (comapSmIff.1 (hmul α β e))
  refine le_trans ?_ (pullBd5 Λ.q_pos (FamTrunc.degNeEval h (valNeZero107 Λ h₀)) e)
  have hq := Λ.q_pos
  have hl := natLeOne α β
  rw [← powEqExpand, ← pow_sub_one_mul hq.ne', ← eId2 _ (e' := e+1) (by omega), ← comapEqV, mat30]
  refine monotoneSetoid _ (comapSmIff.1 (eqZeroOrPosSubsingletonLe hmul fun j hj => ?_))
  have := natDegree_pow_le.trans (Nat.mul_le_mul_left (Λ.q-1) hl)
  omega
end ComapEqTrunc
end BinFm
end APF
end
end

/- P.M59348 -/
section
namespace APF.BinFm
variable {K:Type} [Field K] {M:FMS.{0} K} {n:ℕ} {U:Fin n → M.Sub Unit} {T:Matrix (Fin n) (Fin n) K}
/-- 逐点得(piSp U).map T≤piSp U -/
theorem arSmLe (hU:Monotone U) (hT: ∀ i j, i < j → T i j = 0):(piSp U).map T ≤ piSp U := by
  rintro _ ⟨x, hx, rfl⟩
  refine (iffEquiv U _).2 fun i => ?_
  have e:(fun _:Unit => arAct M.W T x i) = ∑ j, T i j • fun _:Unit => x j := by
    funext u
    simp [arAct]
  rw [e]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases lt_or_ge i j with h | h
  · rw [hT i j h, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (hU h ((iffEquiv U x).1 hx j))
/-- 对i归纳得(piSp U).comap T=piSp U -/
theorem comapSm27 (hU:Monotone U) (hT: ∀ i j, i < j → T i j = 0) (hd: ∀ i, T i i ≠ 0) :
    (piSp U).comap T = piSp U := by
  refine le_antisymm (fun x hx => (iffEquiv U x).2 fun i => ?_) fun x hx => arSmLe hU hT ⟨x, hx, rfl⟩
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have e:(fun _:Unit => x i) = (T i i)⁻¹ • ((fun _:Unit => arAct M.W T x i) -
        ∑ j ∈ Finset.univ.erase i, T i j • fun _:Unit => x j) := by
      funext u
      simp [arAct, smul_smul, hd i]
    rw [e]
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ((iffEquiv U _).1 hx i) (Submodule.sum_mem _ fun j hj => ?_))
    rcases (Finset.ne_of_mem_erase hj).lt_or_gt with h | h
    · exact Submodule.smul_mem _ _ (hU h.le (ih j h))
    · rw [hT i j h, zero_smul]
      exact Submodule.zero_mem _
end APF.BinFm
end

/- P.M39329 -/
section
open scoped BigOperators
noncomputable section
namespace APF.ResGeo.SubChooseEq
open BinFm FMS
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 用逆像定义analyticAtE -/
def analyticAtE (A:M.Sub Unit):Submodule K M.W := A.1.comap (LinearMap.pi fun _:Unit => LinearMap.id)
/-- 推出x∈A.1↔x ()∈analyticAtE A -/
theorem iffIffSub3 {A:M.Sub Unit} {x:Unit → M.W}:x ∈ A.1 ↔ x () ∈ analyticAtE A := Iff.rfl
/-- 比较analyticAtE在A和B处 -/
theorem hALe {A B:M.Sub Unit} (h:A ≤ B):analyticAtE A ≤ analyticAtE B := fun _ hw => h hw
/-- 用有限和定义co -/
def co {e:ℕ} (j:ℕ) (f:Fin e → M.W):M.W := ∑ i:Fin e, (((i:ℕ).choose j:ℕ):K) • f i
/-- 取值为(i:ℕ).choose j:ℕ -/
def aevalId6L (K:Type) [Field K] (e:ℕ):Matrix (Fin e) (Fin e) K := fun j i => ((i:ℕ).choose j:ℕ)
/-- 取ev为1 -/
def ev (K:Type) [Field K] (e:ℕ):Matrix Unit (Fin e) K := fun _ _ => 1
/-- 按条件分段定义natBd -/
def natBd (K:Type) [Field K] (e:ℕ):Matrix (Fin e) (Fin (e+1)) K := fun i k => if (i:ℕ) < k then 1 else 0
/-- 改写得co j f=0 -/
theorem valEqZero552 {e j:ℕ} (h:e ≤ j) (f:Fin e → M.W):co j f = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [Nat.choose_eq_zero_of_lt (i.2.trans_le h), Nat.cast_zero, zero_smul]
/-- 将arAct展开为求和 -/
theorem arEqSum2 {e:ℕ} (f:Fin e → M.W):arAct M.W (ev K e) f () = ∑ i, f i := by simp [arEqSum, ev]
/-- 化简得co 0 f=∑i,f i -/
theorem sum305 {e:ℕ} (f:Fin e → M.W):co 0 f = ∑ i, f i := by simp [co]
/-- 将arAct展开为有限和 -/
theorem arEqSum4 {e:ℕ} (f:Fin (e+1) → M.W) (i:Fin e) :
    arAct M.W (natBd K e) f i = ∑ k:Fin (e+1), if (i:ℕ) < k then f k else 0 := by simp [arEqSum, natBd]
/-- 将有限和化为k.choose (j+1) -/
private theorem sumEqAdd7 {e k:ℕ} (hk:k ≤ e) (j:ℕ) :
    ∑ i:Fin e, (if (i:ℕ) < k then (i:ℕ).choose j else 0) = k.choose (j+1) := by
  have: ∀ k, ∑ i ∈ Finset.range k, i.choose j = k.choose (j+1) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ', add_comm]
  rw [← this, Fin.sum_univ_eq_sum_range (fun i => if i < k then i.choose j else 0), ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega
/-- 逐项，将co值化为co (j+1) f -/
theorem arEqAdd {e:ℕ} (j:ℕ) (f:Fin (e+1) → M.W):co j (arAct M.W (natBd K e) f) = co (j+1) f := by
  simp only [co, arEqSum4, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sumEqAdd7 (Nat.lt_succ_iff.1 k.2) j, Nat.cast_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp
/-- 逐项得f=0 -/
theorem fEqZero13 {e:ℕ} {f:Fin (e+1) → M.W} (h₀: ∑ i, f i = 0) (h:arAct M.W (natBd K e) f = 0):f = 0 := by
  have tail: ∀ n:ℕ, ∑ k:Fin (e+1), (if n ≤ k then f k else 0) = 0 := fun n => by
    cases n with
    | zero => simpa using h₀
    | succ n =>
      rcases lt_or_ge n e with hn | hn
      · exact (arEqSum4 f ⟨n, hn⟩).symm.trans (congrFun h _)
      · exact Finset.sum_eq_zero fun k _ => ite_eq_right (by have := k.2; omega)
  funext i
  have: ∑ k:Fin (e+1), (if (i:ℕ) ≤ k then f k else 0) =
      f i + ∑ k:Fin (e+1), (if (i:ℕ)+1 ≤ k then f k else 0) := by
    rw [← Fintype.sum_ite_eq i f, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases lt_trichotomy i k with hk | rfl | hk
    · simp [hk.ne, hk.le, Nat.succ_le_of_lt hk]
    · simp
    · have:(k:ℕ) < i := hk
      rw [ite_eq_right (by omega), ite_eq_right hk.ne', ite_eq_right (by omega), add_zero]
  rwa [tail, tail, add_zero, eq_comm] at this
variable (A A':ℕ → M.Sub Unit) (P:ℤ → M.Sub Unit)
/-- 用交定义mvPS2 -/
def mvPS2 (e:ℕ) (l:ℤ):M.Sub (Fin e) :=
  piSp (fun i:Fin e => A i ⊓ A' (e-1-i)) ⊓ (piSp fun j:Fin e => P (l-j)).comap (aevalId6L K e)
/-- 用映射定义Val -/
def Val (e:ℕ) (l:ℤ):M.Sub Unit := (mvPS2 A A' P e l).map (ev K e)
variable {A A' P}
/-- 分情形证属于mvPS2的判据 -/
theorem subIff18 {e:ℕ} {l:ℤ} {f:Fin e → M.W}:f ∈ (mvPS2 A A' P e l).1 ↔
    (∀ i:Fin e, f i ∈ analyticAtE (A i) ∧ f i ∈ analyticAtE (A' (e-1-i))) ∧ ∀ j:ℕ, co j f ∈ analyticAtE (P (l-j)) := by
  refine and_congr (iffEquiv _ _) ((iffEquiv _ _).trans ⟨fun h j => ?_, fun h j => h j⟩)
  rcases lt_or_ge j e with hj | hj
  · exact h ⟨j, hj⟩
  · rw [valEqZero552 hj]; exact zero_mem _
/-- 逐点证属于analyticAtE的判据 -/
theorem valIffSum {e:ℕ} {l:ℤ} {y:M.W}:y ∈ analyticAtE (Val A A' P e l) ↔ ∃ f ∈ (mvPS2 A A' P e l).1, ∑ i, f i = y :=
  ⟨fun ⟨f, hf, h⟩ => ⟨f, hf, (arEqSum2 f).symm.trans (congrFun h ())⟩,
    fun ⟨f, hf, h⟩ => ⟨f, hf, funext fun _ => (arEqSum2 f).trans h⟩⟩
/-- 改写得Val A A' P e l≤P l -/
theorem valBd (e:ℕ) (l:ℤ):Val A A' P e l ≤ P l := fun y hy => by
  obtain ⟨f, hf, h⟩ := valIffSum.1 (iffIffSub3.1 hy)
  have := (subIff18.1 hf).2 0
  rwa [sum305, h, Nat.cast_zero, sub_zero] at this
/-- 逐点得mvPS2 A A' P e l=⊥ -/
theorem bot22 {e:ℕ} (h: ∀ i < e, A i ⊓ A' (e-1-i) = ⊥) (l:ℤ):mvPS2 A A' P e l = ⊥ :=
  le_bot_iff.1 fun f hf => funext fun i => by
    have:(fun _ => f i) ∈ (A i ⊓ A' (e-1-i)).1 := (subIff18.1 hf).1 i
    rw [h i i.2] at this
    exact congrFun this ()
variable (hA:Monotone A) (hA':Monotone A')
include hA hA'
/-- 逐项证arAct属于mvPS2 -/
theorem arMemSub {e:ℕ} {l:ℤ} {f:Fin (e+1) → M.W} (hf:f ∈ (mvPS2 A A' P (e+1) l).1) (h₀: ∑ i, f i = 0) :
    arAct M.W (natBd K e) f ∈ (mvPS2 A A' P e (l-1)).1 := by
  obtain ⟨h₁, h₂⟩ := subIff18.1 hf
  refine subIff18.2 ⟨fun i => ⟨?_, ?_⟩, fun j => ?_⟩
  · have:arAct M.W (natBd K e) f i = -∑ k:Fin (e+1), if (i:ℕ) < k then 0 else f k := by
      rw [eq_neg_iff_add_eq_zero, arEqSum4, ← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun k _ => by split_ifs <;> simp).trans h₀
    rw [this]
    refine neg_mem (sum_mem fun k _ => ?_)
    split_ifs with hk
    exacts [zero_mem _, hALe (hA (not_lt.1 hk)) (h₁ k).1]
  · rw [arEqSum4]
    refine sum_mem fun k _ => ?_
    split_ifs with hk
    exacts [hALe (hA' (by omega)) (h₁ k).2, zero_mem _]
  · rw [arEqAdd, show l-1-j = l-(j+1:ℕ) by push_cast; ring]
    exact h₂ (j+1)
/-- 改写证证rank对加法次可加 -/
theorem addLeVal2 (e:ℕ) (l:ℤ) :
    rank (mvPS2 A A' P (e+1) l) ≤ rank (Val A A' P (e+1) l)+rank (mvPS2 A A' P e (l-1)) := by
  set Z:M.Sub (Fin (e+1)) := mvPS2 A A' P (e+1) l ⊓ SMS.Sub.comap (ev K (e+1)) ⊥ with hZImpl
  have zero: ∀ f ∈ Z.1, ∑ i, f i = 0 := fun f hf => (arEqSum2 f).symm.trans (congrFun hf.2 ())
  have ker:Z ⊓ SMS.Sub.comap (natBd K e) ⊥ = ⊥ := le_bot_iff.1 fun f hf => fEqZero13 (zero f hf.1) hf.2
  have im:Z.map (natBd K e) ≤ mvPS2 A A' P e (l-1) := by
    rintro _ ⟨f, hf, rfl⟩
    exact arMemSub hA hA' hf.1 (zero f hf)
  rw [rankMapKer (ev K (e+1)), ← hZImpl, rankMapKer (natBd K e) Z, ker, FMS.rank_bot, add_zero]
  exact add_le_add le_rfl (powSucc im)
/-- 归纳时用和式控制秩 -/
theorem addLeRange {e:ℕ} (h: ∀ i < e, A i ⊓ A' (e-1-i) = ⊥) (t:ℕ) (l:ℤ) :
    rank (mvPS2 A A' P (e+t) l) ≤ ∑ s ∈ Finset.range t, rank (Val A A' P (e+(t-s)) (l-s)) := by
  induction t generalizing l with
  | zero => simp [bot22 h, FMS.rank_bot]
  | succ t ih =>
    rw [Finset.sum_range_succ', add_comm (∑ s ∈ Finset.range t, _), Nat.sub_zero, Nat.cast_zero, sub_zero]
    refine (addLeVal2 hA hA' (e+t) l).trans (add_le_add le_rfl ((ih _).trans_eq ?_))
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Nat.add_sub_add_right, show l-1-s = l-(s+1:ℕ) by push_cast; ring]
end APF.ResGeo.SubChooseEq
end
end

/- P.M39429 -/
section
open scoped BigOperators
noncomputable section
namespace APF.ResGeo.SubChooseEq
open FMS
variable {K:Type} [Field K] {M:FMS.{0} K} (G:SASupp2 M)
/-- 按定义得f.1 w∈analyticAtE S -/
theorem iSupMem {f:M.toSMS.saEnd} {i:ℤ} {S:M.Sub Unit} (h: ∀ l ≥ i, intgGtNorm (f*G.π l) ≤ S) {w:M.W}
    (hw:w ∈ analyticAtE (G.oneLeRk i)):f.1 w ∈ analyticAtE S :=
  (G.mul142 f i).le.trans (iSup₂_le h) ⟨_, hw, rfl⟩
/-- 按定义得f.1 w∈analyticAtE S -/
theorem iSupMem2 {f:M.toSMS.saEnd} {i:ℤ} {S:M.Sub Unit} (h: ∀ l < i, intgGtNorm (f*G.π l) ≤ S) {w:M.W}
    (hw:w ∈ analyticAtE (G.valStrictBd2 i)):f.1 w ∈ analyticAtE S :=
  (G.mul339 f i).le.trans (iSup₂_le h) ⟨_, hw, rfl⟩
/-- 用S控制intgGtNorm -/
theorem saLeS (S:M.Sub Unit):intgGtNorm (0:M.toSMS.saEnd) ≤ S := by
  rintro _ ⟨x, -, rfl⟩
  exact S.1.zero_mem
/-- 用G.oneLeRk i控制intgGtNorm -/
theorem leISupLe2 {i l:ℤ} (h:i ≤ l):intgGtNorm (G.π l) ≤ G.oneLeRk i := le_iSup₂ (f := fun l (_:l ≥ i) => intgGtNorm (G.π l)) l h
/-- 用G.valStrictBd2控制intgGtNorm -/
theorem leSupLe3 {i l:ℤ} (h:l < i):intgGtNorm (G.π l) ≤ G.valStrictBd2 i := le_iSup₂ (f := fun l (_:l < i) => intgGtNorm (G.π l)) l h
/-- (G.π i).1 w属于analyticAtE -/
theorem leRflMem (i:ℤ) (w:M.W):(G.π i).1 w ∈ analyticAtE (G.oneLeRk i) := leISupLe2 G le_rfl ⟨fun _ => w, trivial, rfl⟩
/-- 改写得(G.π i).1 w∈analyticAtE S -/
theorem suppIdMem {i:ℤ} {w:M.W} (hw:w ∈ analyticAtE (G.oneLeRk (i+1))) (S:M.Sub Unit):(G.π i).1 w ∈ analyticAtE S :=
  iSupMem G (fun l hl => by rw [G.suppE i l (by omega)]; exact saLeS S) hw
/-- 化简得(G.π i).1 w∈analyticAtE S -/
theorem eqNeMulMem {i:ℤ} {S:M.Sub Unit} (h₁:G.valStrictBd2 i ≤ S) (h₂:S ≤ G.valStrictBd2 (i+1)) {w:M.W}
    (hw:w ∈ analyticAtE S):(G.π i).1 w ∈ analyticAtE S := by
  have:(1-G.π i).1 w ∈ analyticAtE S := iSupMem2 G (fun l hl => by
    rcases eq_or_ne i l with rfl | hNeA
    · rw [sub_mul, one_mul, G.idem, sub_self]; exact saLeS S
    · rw [sub_mul, one_mul, G.suppE i l hNeA, sub_zero]; exact (leSupLe3 G (by omega)).trans h₁) (hALe h₂ hw)
  simpa using sub_mem hw this
/-- 逐项证核对积与分段式相等 -/
theorem sum139 (s:Finset ℤ) (l:ℤ):(∑ i ∈ s, G.π i)*G.π l = if l ∈ s then G.π l else 0 := by
  rw [Finset.sum_mul, ← Finset.sum_ite_eq' s l fun _ => G.π l]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [h, G.idem]
  · exact G.suppE i l h
/-- 分类证和式属于analyticAtE -/
theorem icoMem4 (T:ℤ) (w:M.W):(1 - ∑ i ∈ Finset.Ico (-T) T, G.π i).1 w ∈ analyticAtE (G.oneLeRk T ⊔ G.valStrictBd2 (-T)) := by
  have:(fun _ => w) ∈ (G.oneLeRk T ⊔ G.valStrictBd2 T).1 := by rw [(G.isComplMap T).sup_eq_top]; trivial
  obtain ⟨u, hu, v, hvAux, h⟩ := SMS.Sub.addIff3.1 this
  rw [← show u ()+v () = w from congrFun h (), map_add]
  refine add_mem (iSupMem G (fun l hl => ?_) (iffIffSub3.1 hu))
    (iSupMem2 G (fun l hl => ?_) (iffIffSub3.1 hvAux))
  · rw [sub_mul, one_mul, sum139, ite_eq_right (by simp; omega), sub_zero]
    exact (leISupLe2 G hl).trans le_sup_left
  · rw [sub_mul, one_mul, sum139]
    split_ifs with h
    · rw [sub_self]; exact saLeS _
    · rw [sub_zero]
      exact (leSupLe3 G (by simp at h; omega)).trans le_sup_right
/-- 用并定义notInPr -/
def notInPr (idealMvP2:ℤ → M.Sub Unit) (T:ℤ):M.Sub Unit :=
  G.oneLeRk T ⊔ G.valStrictBd2 (-T) ⊔ (Finset.Ico (-T) T).sup fun i => G.oneLeRk i ⊓ idealMvP2 i
variable {idealMvP2:ℤ → M.Sub Unit} {T:ℤ}
/-- 化简证w属于analyticAtE -/
theorem wNotPr {w:M.W} (h: ∀ i ∈ Finset.Ico (-T) T, (G.π i).1 w ∈ analyticAtE (idealMvP2 i)):w ∈ analyticAtE (notInPr G idealMvP2 T) := by
  have h₁:(1 - ∑ i ∈ Finset.Ico (-T) T, G.π i).1 w ∈ analyticAtE (notInPr G idealMvP2 T) := hALe le_sup_left (icoMem4 G T w)
  have h₂: ∑ i ∈ Finset.Ico (-T) T, (G.π i).1 w ∈ analyticAtE (notInPr G idealMvP2 T) := sum_mem fun i hi =>
    hALe ((Finset.le_sup (f := fun i => G.oneLeRk i ⊓ idealMvP2 i) hi).trans le_sup_right) ⟨leRflMem G i w, h i hi⟩
  simpa using add_mem h₁ h₂
/-- 分情形证差属于analyticAtE -/
theorem sumNotPr (h₁: ∀ i, G.valStrictBd2 i ≤ idealMvP2 i) (h₂: ∀ i, idealMvP2 i ≤ G.valStrictBd2 (i+1)) {J:Type} [Fintype J]
    {f:J → M.W} {b:J → K} {c:ℤ → K}
    (h: ∀ i ∈ Finset.Ico (-T) T, ∀ j, f j ∈ analyticAtE (G.oneLeRk (i+1)) ∨ f j ∈ analyticAtE (idealMvP2 i) ∨ b j = c i) :
    (G.instMulIdCard c).1 (∑ j, f j) - ∑ j, b j • f j ∈ analyticAtE (notInPr G idealMvP2 T) := by
  refine wNotPr G fun i hi => ?_
  have e:(G.π i).1 ((G.instMulIdCard c).1 (∑ j, f j)) = c i • (G.π i).1 (∑ j, f j) :=
    LinearMap.congr_fun (congrArg Subtype.val (G.mul78 c i)) _
  rw [map_sub, e, map_sum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun j _ => ?_
  rw [map_smul, ← sub_smul]
  rcases h i hi j with hj | hj | hj
  · exact Submodule.smul_mem _ _ (suppIdMem G hj _)
  · exact Submodule.smul_mem _ _ (eqNeMulMem G (h₁ i) (h₂ i) hj)
  · rw [hj, sub_self, zero_smul]; exact zero_mem _
/-- 归纳时用和式控制秩 -/
theorem supLeCard {J:Type} (s:Finset J) (A:J → M.Sub Unit):rank (s.sup A) ≤ ∑ j ∈ s, rank (A j) := by
  induction s using Finset.cons_induction with
  | empty => exact FMS.rank_bot.le
  | cons j s hj ih => rw [Finset.sup_cons, Finset.sum_cons]; exact (addBd38 _ _).trans (add_le_add le_rfl ih)
/-- 用和式控制秩 -/
theorem notLeIco:rank (notInPr G idealMvP2 T) ≤ rank (G.oneLeRk T)+rank (G.valStrictBd2 (-T)) + ∑ i ∈ Finset.Ico (-T) T, rank (G.oneLeRk i ⊓ idealMvP2 i) :=
  (addBd38 _ _).trans (add_le_add (addBd38 _ _) (supLeCard _ _))
end APF.ResGeo.SubChooseEq
end
end

/- P.M89775 -/
section
namespace APF.BinFm
variable {A:Type} [CommRing A]
/-- 化简证核对linMat与和相等 -/
theorem suppEqSucc {κ:Type} (α β:A) {e:ℕ} (t:Matrix κ (Fin (e+1)) A) (j:κ) (i:Fin e) :
    (t*linMat α β e) j i = t j i.succ*α+t j i.castSucc*β := by
  simp only [Matrix.mul_apply, linMat, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
  congr 1
  · rw [Finset.sum_eq_single i.succ] <;> simp +contextual [Fin.ext_iff]
  · rw [Finset.sum_eq_single i.castSucc] <;> simp +contextual [Fin.ext_iff]
/-- 按条件分段定义matA290 -/
def matA290 (α β:A) (e:ℕ):Matrix (Fin e) (Fin (e+1)) A := fun j m =>
  if (j:ℕ) < m then (-β)^(m-j-1:ℕ)*α^(e-(m-j):ℕ) else 0
/-- 按条件分段定义mat296 -/
def mat296 (α β:A) (e:ℕ):Matrix (Fin e) (Fin (e+1)) A := fun j m =>
  if (m:ℕ) ≤ j then (-α)^(j-m:ℕ)*β^(e-1-(j-m):ℕ) else 0
/-- 用外延性，把积化为数乘 -/
theorem matEqPow6 (α β:A) (e:ℕ):matA290 α β e*linMat α β e = α^e • 1 := by
  ext ⟨j, hj⟩ ⟨i, hi⟩
  simp only [suppEqSucc, matA290, Fin.val_succ, Fin.val_castSucc, Matrix.smul_apply, Matrix.one_apply, Fin.mk.injEq]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [show ¬ j < i+1 by omega, show ¬ j < i by omega, h.ne']
  · obtain ⟨e, rfl⟩: ∃ n, e = n+1 := ⟨e-1, by omega⟩
    simp [pow_succ]
  · obtain ⟨a, rfl⟩: ∃ a, i = j+a+1 := ⟨i-j-1, by omega⟩
    obtain ⟨b, rfl⟩: ∃ b, e = a+2+b := ⟨e-a-2, by omega⟩
    rw [ite_eq_left (by omega), ite_eq_left h, ite_eq_right h.ne, show j+a+1+1-j-1 = a+1 by omega,
      show a+2+b-(j+a+1+1-j) = b by omega, show j+a+1-j-1 = a by omega,
      show a+2+b-(j+a+1-j) = b+1 by omega]
    simp only [smul_zero]
    ring
/-- 用外延性，把积化为数乘 -/
theorem matEqPow3 (α β:A) (e:ℕ):mat296 α β e*linMat α β e = β^e • 1 := by
  ext ⟨j, hj⟩ ⟨i, hi⟩
  simp only [suppEqSucc, mat296, Fin.val_succ, Fin.val_castSucc, Matrix.smul_apply, Matrix.one_apply,
    Fin.mk.injEq]
  rcases lt_trichotomy i j with h | rfl | h
  · obtain ⟨a, rfl⟩: ∃ a, j = i+a+1 := ⟨j-i-1, by omega⟩
    obtain ⟨b, rfl⟩: ∃ b, e = a+2+b := ⟨e-a-2, by omega⟩
    rw [ite_eq_left (by omega), ite_eq_left h.le, ite_eq_right h.ne', show i+a+1-(i+1) = a by omega,
      show a+2+b-1-a = b+1 by omega, show i+a+1-i = a+1 by omega,
      show a+2+b-1-(a+1) = b by omega]
    simp only [smul_zero]
    ring
  · obtain ⟨e, rfl⟩: ∃ n, e = n+1 := ⟨e-1, by omega⟩
    simp [pow_succ]
  · simp [show ¬ i+1 ≤ j by omega, show ¬ i ≤ j by omega, h.ne]
/-- 选取矩阵使s*linMat α β e=1 -/
theorem matEqOne15 {α β:A} (h:IsCoprime α β) (e:ℕ) :
    ∃ s:Matrix (Fin e) (Fin (e+1)) A, s*linMat α β e = 1 := by
  obtain ⟨a, b, hab⟩ := h.pow (m := e) (n := e)
  refine ⟨a • matA290 α β e+b • mat296 α β e, ?_⟩
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, matEqPow6, matEqPow3, smul_smul, smul_smul, ← add_smul,
    hab, one_smul]
end APF.BinFm
end

/- P.M13905 -/
section
open Polynomial
open scoped BigOperators
noncomputable section
namespace APF
namespace BinFm
namespace ValSucc
open SMS.Sub FMS ComapEqTrunc
variable {K:Type} [Field K] {M:FMS.{0} K}
section Directed
variable {ι κ J:Type} [Fintype ι] [Fintype κ] [Nonempty J]
/-- 将comap化为上确界 -/
theorem comapSm71 (t:Matrix κ ι K) {A:J → M.Sub κ} (h:Directed (· ≤ ·) A) :
    comap t (⨆ j, A j:M.Sub κ) = (⨆ j, (A j).comap t:M.Sub ι) := by
  refine CRL.monotoneDirectedEq (L := M.Sub κ) (L' := M.Sub ι) (f := comap t) (fun _ _ => monotoneSetoid t)
    (C := 1) (fun x y hxy => ?_) h
  rw [one_mul, subCardEq, subCardEq, subCardEq, subCardEq, ← relEqSub hxy,
    ← relEqSub (monotoneSetoid t hxy)]
  exact ENNReal.toReal_mono (relNe _ _) (M.relBd8 t x y)
/-- 用c控制上确界 -/
theorem subLeC {A:J → M.Sub ι} (h:Directed (· ≤ ·) A) {c:ℝ} (hc: ∀ j, rank (A j) ≤ c) :
    rank (⨆ j, A j:M.Sub ι) ≤ c :=
  (CRL.isLUBGt (L := M.Sub ι) h).2 (Set.forall_mem_range.2 hc)
end Directed
/-- 规定ConsCases的归纳类型 -/
inductive ConsCases:K[X] → ℕ → Prop
  | one:ConsCases 1 0
  | cons {α β:K} (h:(α, β) ≠ 0) {q:K[X]} {m:ℕ}:ConsCases q m → ConsCases ((C α*X+C β)*q) (m+1)
/-- 对h归纳得q.natDegree≤m -/
theorem ConsCases.minpolyBd {q:K[X]} {m:ℕ} (h:ConsCases q m):q.natDegree ≤ m := by
  induction h with
  | one => simp
  | cons _ _ ih => exact natDegree_mul_le.trans ((add_le_add (natLeOne _ _) ih).trans_eq (add_comm _ _))
/-- 对h归纳得ConsCases (q*q') (m'+m) -/
theorem ConsCases.mul {q q':K[X]} {m m':ℕ} (h:ConsCases q m) (h':ConsCases q' m'):ConsCases (q*q') (m'+m) := by
  induction h with
  | one => simpa using h'
  | cons h₀ _ ih => rw [mul_assoc]; exact ih.cons h₀
/-- 对m归纳验证ConsCases -/
theorem succProdSucc {m:ℕ} (l:Fin m → K × K) (hl: ∀ i, l i ≠ 0) :
    ConsCases (∏ i, (C (l i).1*X+C (l i).2)) m := by
  induction m with
  | zero => simpa using ConsCases.one
  | succ m ih =>
    rw [Fin.prod_univ_succ]
    exact (ih _ fun i => hl i.succ).cons (hl 0)
/-- 对h归纳证使q与连乘相等 -/
theorem ConsCases.prod13 {q:K[X]} {m:ℕ} (h:ConsCases q m) :
    ∃ l:Fin m → K × K, (∀ i, l i ≠ 0) ∧ q = ∏ i, (C (l i).1*X+C (l i).2) := by
  induction h with
  | one => exact ⟨0, fun i => i.elim0, by simp⟩
  | @cons α β h₀ _ _ _ ih =>
    obtain ⟨l, hl, rfl⟩ := ih
    exact ⟨Fin.cons (α, β) l, Fin.cases h₀ hl, by simp [Fin.prod_univ_succ]⟩
section CompatRing2
variable {a:GradedFam M}
/-- 取满足ConsCases x.1 x.2的子型 -/
abbrev directedA (K:Type) [Field K] := {x:K[X] × ℕ // ConsCases x.1 x.2}
/-- 赋予directedA K非空性 -/
instance:Nonempty (directedA K) := ⟨⟨(1, 0), .one⟩⟩
/-- 用逆像定义rootIff2 -/
def rootIff2 (a:GradedFam M) (e:ℕ) (x:directedA K):M.Sub (Fin e) := (a (e+x.1.2)).comap (polyMat x.1.1 e (e+x.1.2))
/-- 推出a.fam9 e=⨆ x,rootIff2 a e x -/
theorem rootIffE (a:GradedFam M) (e:ℕ):a.fam9 e = ⨆ x, rootIff2 a e x := by
  refine le_antisymm (iSup_le fun m => iSup₂_le fun l hl => le_iSup (rootIff2 a e) ⟨(_, m), succProdSucc l hl⟩)
    (iSup_le fun x => ?_)
  obtain ⟨l, hl, hx⟩ := x.2.prod13
  exact le_iSup_of_le x.1.2 (le_iSup₂_of_le l hl (by rw [rootIff2, hx]))
/-- 用a.fam9 e控制逆像 -/
theorem comapBd2 {q:K[X]} {m e e':ℕ} (h:ConsCases q m) (he:e' = e+m) :
    (a e').comap (polyMat q e e') ≤ a.fam9 e := by
  subst he
  exact rootIffE a e ▸ le_iSup (rootIff2 a e) ⟨(q, m), h⟩
/-- 化简得a e≤a.fam9 e -/
theorem famBd2 (a:GradedFam M) (e:ℕ):a e ≤ a.fam9 e := by
  simpa [one11] using comapBd2 (a := a) (e := e) (e' := e) ConsCases.one rfl
/-- 整数运算估计逆像的上界 -/
theorem comapLeE (h:a.FamIsSaturated) {q q':K[X]} {e e' e'':ℕ} (hq:q.natDegree+e ≤ e')
    (hq':q'.natDegree+e' ≤ e''):(a e').comap (polyMat q e e') ≤ (a e'').comap (polyMat (q'*q) e e'') := by
  rw [← eId2 q' hq, ← comapEqV]
  exact monotoneSetoid _ (comapSmIff.1 (eqZeroOrPosSubsingletonLe h fun j hj => by omega))
/-- 用comapLeE推出Directed -/
theorem directedLeRootIff (h:a.FamIsSaturated) (e:ℕ):Directed (· ≤ ·) (rootIff2 a e) := by
  rintro ⟨⟨q, m⟩, hq⟩ ⟨⟨q', m'⟩, hq'⟩
  have d := hq.minpolyBd
  have d' := hq'.minpolyBd
  refine ⟨⟨(q'*q, m+m'), hq'.mul hq⟩, comapLeE h ?_ ?_, ?_⟩
  · simp only at *
    omega
  · simp only at *
    omega
  · simp only [rootIff2, mul_comm q' q] at *
    exact comapLeE h (by omega) (by omega)
/-- 双向比较得a.fam9.IsSaturated -/
theorem isSaturated5 (h:a.FamIsSaturated):a.fam9.IsSaturated := fun α β e h₀ => by
  have hl:(C α*X+C β).natDegree+e ≤ e+1 := by
    have := natLeOne α β
    omega
  have lin:ConsCases (C α*X+C β) 1 := by simpa using ConsCases.one.cons h₀
  rw [rootIffE a (e+1), comapSm71 _ (directedLeRootIff h _)]
  simp only [rootIff2, comapEqV, mat30, eId2 _ hl]
  refine le_antisymm (iSup_le fun x => comapBd2 (x.2.mul lin) (add_assoc _ _ _)) ?_
  rw [rootIffE]
  refine iSup_mono fun x => ?_
  have d := x.2.minpolyBd
  have := natLeOne α β
  rw [mul_comm x.1.1]
  exact comapLeE h (by omega) (by omega)
end CompatRing2
/-- 将piSp值化为S.pow J -/
theorem univSub {J:Type} [Fintype J] (S:M.Sub Unit):(piSp fun _:J => S) = S.pow J :=
  aEqB fun x => (iffEquiv _ x).trans evalSm3.symm
/-- 由le_antisymm推得famGt2 -/
theorem famGt2 (S:M.Sub Unit):GradedFam.IsSaturated fun e => piSp fun _:Fin e => S := fun α β e h₀ => by
  simp only [univSub]
  refine le_antisymm ?_ (comapSmIff.1 (arMemLe _ S))
  obtain ⟨s, hs⟩ := matEqOne15
    ((Semifield.isCoprime_iff (m := α) (n := β)).2 (by simpa [imp_iff_not_or] using h₀)) e
  calc comap (linMat α β e) (S.pow _) ≤ comap (linMat α β e) (comap s (S.pow _)) :=
        monotoneSetoid _ (comapSmIff.1 (arMemLe s S))
    _ = S.pow _ := by rw [comapEqV, hs, SMS.Sub.comapIffVal4]
/-- 由rowPoly推得add104 -/
theorem add104 (g:Matrix (Fin 2) (Fin 2) K) (α β:K) (e:ℕ) :
    symMat g (e+1)*linMat α β e =
      linMat (α*g 0 0+β*g 1 0) (α*g 0 1+β*g 1 1) e*symMat g e := by
  have hl:C (α*g 0 0+β*g 1 0)*X+C (α*g 0 1+β*g 1 1) = C α*rowPoly g 0+C β*rowPoly g 1 := by
    simp only [rowPoly, map_add, map_mul]
    ring
  rw [mat30 (α*g 0 0+β*g 1 0), hl]
  refine Eq.trans ?_ (mul126 _ (natLtE g) (e+1)).symm
  ext i j
  have h₁:e+1-1-(j+1) = e-1-j := by omega
  have h₂:e+1-1-j = e-1-j+1 := by omega
  simp only [suppEqSucc, symMat, detNeZero2, Fin.val_succ, Fin.val_castSucc, h₁, h₂, ← coeff_mul_C, ← coeff_add]
  exact congrArg (fun z : K[X] => z.coeff i) (by ring)
/-- 把映射化为逆像 -/
theorem matEqSm2 (γ:GL (Fin 2) K) {e:ℕ} (A:M.Sub (Fin e)) :
    A.map (symMat (γ:Matrix (Fin 2) (Fin 2) K) e) = A.comap (symMat (γ⁻¹:GL (Fin 2) K) e) :=
  comapSmE (by rw [← matE16, Units.inv_mul, matEqOne3])
    (by rw [← matE16, Units.mul_inv, matEqOne3]) A
/-- 由comapEqV推得famGtSm -/
theorem famGtSm (γ:GL (Fin 2) K) {a:GradedFam M} (h:a.IsSaturated) :
    GradedFam.IsSaturated fun e => (a e).comap (symMat (γ:Matrix (Fin 2) (Fin 2) K) e) := fun α β e h₀ => by
  rw [comapEqV, add104, ← comapEqV, h]
  intro h₁
  have h₂:Matrix.vecMul ![α, β] (γ:Matrix (Fin 2) (Fin 2) K) = 0 := by
    obtain ⟨h₁, h₂⟩ := Prod.mk_eq_zero.1 h₁
    ext i
    fin_cases i <;> simpa [Matrix.vecMul, dotProduct]
  have h₃ := Matrix.eq_zero_of_vecMul_eq_zero γ.det_ne_zero h₂
  exact h₀ (Prod.ext (congrFun h₃ 0) (congrFun h₃ 1))
/-- 由matEqSm2推得famGtMat -/
theorem famGtMat (γ:GL (Fin 2) K) {a:GradedFam M} (h:a.IsSaturated) :
    GradedFam.IsSaturated fun e => (a e).map (symMat (γ:Matrix (Fin 2) (Fin 2) K) e) := by
  simpa only [matEqSm2] using famGtSm γ⁻¹ h
end ValSucc
end BinFm
end APF
end
end

/- P.M27842 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 推出a.fam9.IsSaturated -/
theorem GradedFam.FamIsSaturated.isSaturated5 {a:GradedFam M} (h:a.FamIsSaturated):a.fam9.IsSaturated := ValSucc.isSaturated5 h
/-- 推出a.FamIsSaturated -/
theorem GradedFam.IsSaturated.mul {a:GradedFam M} (h:a.IsSaturated):a.FamIsSaturated := ComapEqTrunc.mkEqZeroBotLe h
/-- 核验二元型滤过中的e -/
theorem GradedFam.FamIsSaturated.smEqTop {a a':GradedFam M} (h:a.FamIsSaturated) (h':a'.FamIsSaturated):GradedFam.FamIsSaturated fun e => a e ⊔ a' e :=
  fun α β e => (SMS.Sub.subSubmodules ..).trans_le (sup_le_sup (h α β e) (h' α β e))
/-- 由comapSmId3推得degLeN -/
theorem GradedFam.IsSaturated.degLeN {a a':GradedFam M} (h:a.IsSaturated) (h':a'.IsSaturated):GradedFam.IsSaturated fun e => a e ⊓ a' e :=
  fun α β e h₀ => by rw [SMS.Sub.comapSmId3, h α β e h₀, h' α β e h₀]
/-- 核验二元型滤过中的e -/
theorem GradedFam.famGt2 (S:M.Sub Unit):GradedFam.IsSaturated fun e => piSp fun _:Fin e => S := ValSucc.famGt2 S
/-- 核验二元型滤过中的e -/
theorem GradedFam.FamIsSaturated.valPolyLe {N:FMS.{0} K} (d:FMS.LaxHom M N) {a:GradedFam M} (h:a.FamIsSaturated) :
    GradedFam.FamIsSaturated fun e => d.app (Fin e) (a e) :=
  fun α β e => (d.map_le _ _).trans ((d.app _).monotone (h α β e))
/-- 由app_comap推得hom -/
theorem GradedFam.IsSaturated.hom {N:FMS.{0} K} (φ:M.toSMS.Hom N.toSMS) {a:GradedFam M} (h:a.IsSaturated) :
    GradedFam.IsSaturated (M := N) fun e => φ.app (Fin e) (a e) :=
  fun α β e h₀ => by rw [← φ.app_comap, h α β e h₀]
/-- 核验二元型滤过中的e -/
theorem GradedFam.IsSaturated.algMap7 (γ:GL (Fin 2) K) {a:GradedFam M} (h:a.IsSaturated) :
    GradedFam.IsSaturated fun e => (a e).map (symMat (γ:Matrix (Fin 2) (Fin 2) K) e) := ValSucc.famGtMat γ h
/-- 推出(a.pull Λ.q).IsSaturated -/
theorem GradedFam.IsSaturated.pull (Λ:Frobenius K) {a:GradedFam M} (h:a.IsSaturated):(a.pull Λ.q).IsSaturated := ComapEqTrunc.pullIsSaturated Λ h
/-- SatF含b及sat -/
structure SatF (M:FMS.{0} K) where
  b:GradedFam M
  sat:b.IsSaturated
/-- 分情形得x=y -/
theorem SatF.ext {M:FMS.{0} K}
    {x y:SatF M} (h:x.b = y.b):x = y := by
  cases x; cases y; cases h; rfl
namespace SatF
/-- 赋予SatF M偏序 -/
instance:PartialOrder (SatF M) := PartialOrder.lift SatF.b fun _ _ => SatF.ext
/-- 用量化式刻画𝔟≤lim3 -/
theorem iffIffConst {𝔟 lim3:SatF M}:𝔟 ≤ lim3 ↔ ∀ e, 𝔟.b e ≤ lim3.b e := Iff.rfl
/-- 组合SatF数据得到const -/
def const (S:M.Sub Unit):SatF M := ⟨_, GradedFam.famGt2 S⟩
/-- 组合SatF数据得到degLeN -/
def degLeN (𝔟 lim3:SatF M):SatF M := ⟨_, 𝔟.sat.degLeN lim3.sat⟩
/-- 组合SatF数据得到gen -/
def gen (a:GradedFam M) (h:a.FamIsSaturated):SatF M := ⟨_, h.isSaturated5⟩
/-- 由gen构造algIndepAlg -/
def algIndepAlg (𝔟 lim3:SatF M):SatF M := gen _ (𝔟.sat.mul.smEqTop lim3.sat.mul)
/-- 组合SatF数据得到pull -/
def pull (Λ:Frobenius K) (𝔟:SatF M):SatF M := ⟨_, 𝔟.sat.pull Λ⟩
/-- 组合SatF数据得到hom -/
def hom {N:FMS.{0} K} (φ:M.toSMS.Hom N.toSMS) (𝔟:SatF M):SatF N := ⟨_, 𝔟.sat.hom φ⟩
/-- 组合SatF数据得到algMap7 -/
def algMap7 (γ:GL (Fin 2) K) (𝔟:SatF M):SatF M := ⟨_, 𝔟.sat.algMap7 γ⟩
/-- 由gen构造valPolyLe -/
def valPolyLe {N:FMS.{0} K} (d:FMS.LaxHom M N) (𝔟:SatF M):SatF N := gen _ (𝔟.sat.mul.valPolyLe d)
variable (𝔟 lim3:SatF M)
/-- 用上确界定义fiber -/
def fiber (p:K × K):M.Sub Unit := ⨆ e, (𝔟.b e).map (monomialRow p e)
/-- 用上确界定义rank -/
def rank:ℝ := ⨆ e, (FMS.rank (𝔟.b (e+1))-FMS.rank (𝔟.b e))
/-- 要求二元型滤过中差上有界 -/
def HasDeg:Prop := BddAbove (Set.range fun e:ℕ => e*𝔟.rank-FMS.rank (𝔟.b e))
/-- 用上确界定义degree -/
def degree:ℝ := ⨆ e:ℕ, (e*𝔟.rank-FMS.rank (𝔟.b e))
/-- 用上确界定义suppIdeal -/
def suppIdeal (g:Matrix (Fin 2) (Fin 2) K) (q:ℕ):M.Sub (Fin q) :=
  ⨆ e, ((𝔟.b e).comap (symMat g e)).map (trunc K q e)
end SatF
end BinFm
end APF
end
end

/- P.M64247 -/
section
open Filter hiding map comap map_mono comap_mono comap_comap map_map
open Topology Polynomial
open scoped BigOperators
noncomputable section
namespace APF
namespace BinFm
namespace ValSucc
open SMS.Sub FMS ComapEqTrunc
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 用外延性，把积化为数乘 -/
theorem add258 (p:K × K) (α β:K) (e:ℕ) :
    monomialRow p (e+1)*linMat α β e = (α*p.1+β*p.2) • monomialRow p e := by
  ext u j
  have h₁:e+1-1-(j+1) = e-1-j := by omega
  have h₂:e+1-1-j = e-1-j+1 := by omega
  simp only [suppEqSucc, monomialRow, Fin.val_succ, Fin.val_castSucc, h₁, h₂, Matrix.smul_apply, smul_eq_mul]
  ring
/-- 证明monomialRow与数乘相容 -/
theorem pow78 (c:K) (p:K × K) (e:ℕ):monomialRow (c • p) e = c^(e-1) • monomialRow p e := by
  ext u j
  have:c^(e-1) = c^(j:ℕ)*c^(e-1-j) := by
    rw [← pow_add]
    congr 1
    omega
  simp only [monomialRow, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Matrix.smul_apply, mul_pow, this]
  ring
/-- 化简证逆像为底元 -/
theorem comapEqBot3 {α β:K} (h:(α, β) ≠ 0) (e:ℕ):SMS.Sub.comap (linMat α β e) (⊥ : M.Sub _) = ⊥ := by
  obtain ⟨s, hs⟩ := matEqOne15
    ((Semifield.isCoprime_iff (m := α) (n := β)).2 (by simpa [imp_iff_not_or] using h)) e
  exact comapSmEqBot hs
/-- 用外延性证差非零 -/
theorem valNeZero37 {p:K × K} (hp:p ≠ 0):(p.2, -p.1) ≠ 0 := fun h =>
  hp (Prod.ext (neg_eq_zero.1 (congrArg Prod.snd h)) (congrArg Prod.fst h))
/-- 将rank化为和 -/
theorem comapSmEq {p:K × K} (hp:p ≠ 0) {e:ℕ} (A:M.Sub (Fin (e+1))) :
    rank A = rank (M := M) (A.map (monomialRow p (e+1)))+rank (M := M) (A.comap (linMat p.2 (-p.1) e)) :=
  comapInfCommEq (comapEqBot3 (valNeZero37 hp) e) (smsSub2 hp e) A
/-- 用A.map控制映射 -/
theorem comapSmLeAdd {p:K × K} {α β:K} (h:α*p.1+β*p.2 ≠ 0) {e:ℕ} (A:M.Sub (Fin (e+1))) :
    (A.comap (linMat α β e)).map (monomialRow p e) ≤ A.map (monomialRow p (e+1)) := by
  rw [← smulSmulEq h.isUnit, ← add258, ← SMS.Sub.hIdL]
  exact monoE _ (comapLeB _ A)
/-- 用外延性证函数单调 -/
theorem depFinsupp2 {a:GradedFam M} (h:a.FamIsSaturated) {p:K × K} (hp:p ≠ 0):Monotone fun e => (a e).map (monomialRow p e) := by
  obtain ⟨α, β, hl⟩: ∃ α β, α*p.1+β*p.2 ≠ 0 := by
    by_cases h₁:p.1 = 0
    · exact ⟨0, 1, by simpa using fun h₂ => hp (Prod.ext h₁ h₂)⟩
    · exact ⟨1, 0, by simpa⟩
  exact monotone_nat_of_le_succ fun e => (monoE _ (comapSmIff.1 (h α β e))).trans (comapSmLeAdd hl _)
/-- 对s归纳证和非零 -/
theorem addNeZero14 {s s':OnePoint K} (h:s' ≠ s):(homCoords s).2*(homCoords s').1 + -(homCoords s).1*(homCoords s').2 ≠ 0 := by
  induction s using OnePoint.rec <;> induction s' using OnePoint.rec
  · exact absurd rfl h
  · simp [homCoords]
  · simp [homCoords]
  · simpa [homCoords, add_neg_eq_zero] using h
/-- 用外延性证最终满足和条件 -/
theorem addNeZero2 {α β:K} (h:(α, β) ≠ 0) :
    ∀ᶠ s:OnePoint K in cofinite, α*(homCoords s).1+β*(homCoords s).2 ≠ 0 := by
  obtain ⟨s₀, c, hc, e⟩ := cNe (p := (-β, α)) fun h' =>
    h (Prod.ext (congrArg Prod.snd h') (neg_eq_zero.1 (congrArg Prod.fst h')))
  have hα:α = c*(homCoords s₀).2 := congrArg Prod.snd e
  have hβ:β = c * -(homCoords s₀).1 := by rw [mul_neg, ← neg_eq_iff_eq_neg]; exact congrArg Prod.fst e
  filter_upwards [eventually_cofinite_ne s₀] with s hs
  rw [hα, hβ, mul_assoc, mul_assoc, ← mul_add]
  exact mul_ne_zero hc (addNeZero14 hs)
/-- 归纳证最终满足映射条件 -/
theorem ConsCases.subLeAdd9 {q:K[X]} {m:ℕ} (h:ConsCases q m) (e:ℕ) :
    ∀ᶠ s:OnePoint K in cofinite, ∀ A:M.Sub (Fin (e+m)),
      (A.comap (polyMat q e (e+m))).map (monomialRow (homCoords s) e) ≤ A.map (monomialRow (homCoords s) (e+m)) := by
  induction h with
  | one => exact .of_forall fun s A => by rw [show polyMat (1:K[X]) e (e+0) = 1 from one11 e]; simp
  | @cons α β h₀ q m hq ih =>
    filter_upwards [ih, addNeZero2 h₀] with s hs hl A
    rw [← eId2 _ (e' := e+m) (by have := hq.minpolyBd; omega), ← comapEqV]
    refine (hs _).trans ?_
    have := comapSmLeAdd hl (e := e+m) A
    rwa [mat30] at this
/-- 选取q控制rank A -/
theorem card10 (T:Finset (OnePoint K)): ∃ q, ConsCases q T.card ∧ ∀ e e', e' = e+T.card →
    ∀ A:M.Sub (Fin e'), rank A ≤ ∑ s ∈ T, rank (M := M) (A.map (monomialRow (homCoords s) e')) +
      rank (M := M) (A.comap (polyMat q e e')) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, .one, by rintro e _ rfl A; simp [one11]⟩
  | insert s T hs ih =>
    obtain ⟨q, hq, ih⟩ := ih
    rw [Finset.card_insert_of_notMem hs]
    refine ⟨_, hq.cons (valNeZero37 (valNeZero4 s)), ?_⟩
    intro e e' he A
    obtain rfl:e' = e+T.card+1 := he
    have h₁ := comapSmEq (valNeZero4 s) (e := e+T.card) A
    have h₂ := ih e _ rfl (SMS.Sub.comap (linMat (homCoords s).2 (-(homCoords s).1) (e+T.card)) A)
    have h₃ := Finset.sum_le_sum fun s' (hs':s' ∈ T) =>
      powSucc (comapSmLeAdd (addNeZero14 (ne_of_mem_of_not_mem hs' hs)) (e := e+T.card) A)
    rw [comapEqV, mat30, eId2 _ (by have := hq.minpolyBd; omega), ← mat30] at h₂
    rw [Finset.sum_insert hs]
    linarith
/-- 改写得rank A=0 -/
theorem valEqZero77 (A:M.Sub (Fin 0)):rank A = 0 := by rw [sId2 A ⊥, FMS.rank_bot]
/-- 用基数和控制rank A -/
theorem rangeBd14 (T:Finset (OnePoint K)) (A:M.Sub (Fin T.card)) :
    rank A ≤ ∑ s ∈ T, rank (M := M) (A.map (monomialRow (homCoords s) T.card)) := by
  obtain ⟨q, -, h⟩ := card10 (M := M) T
  simpa only [valEqZero77, add_zero] using h 0 _ (zero_add _).symm A
/-- 化简得rank A≤e*ρ -/
theorem infOnePt [Infinite K] {e:ℕ} {A:M.Sub (Fin e)} {ρ:ℝ}
    (h: ∀ᶠ s:OnePoint K in cofinite, rank (M := M) (A.map (monomialRow (homCoords s) e)) ≤ ρ):rank A ≤ e*ρ := by
  have:Infinite (OnePoint K) := .of_injective _ OnePoint.coe_injective
  obtain ⟨T, hT, rfl⟩ := (Set.infinite_of_finite_compl h).exists_subset_card_eq e
  refine (rangeBd14 T A).trans ?_
  simpa using Finset.sum_le_card_nsmul T _ ρ fun s hs => hT hs
/-- 改写得rank (a.fam9 e)≤e*ρ -/
theorem famUpwards [Infinite K] {a:GradedFam M} (h:a.FamIsSaturated) {ρ:ℝ}
    (htRank: ∀ s e, rank (M := M) ((a e).map (monomialRow (homCoords s) e)) ≤ ρ) (e:ℕ):rank (a.fam9 e) ≤ e*ρ := by
  rw [rootIffE]
  refine subLeC (directedLeRootIff h e) fun x => infOnePt ?_
  filter_upwards [x.2.subLeAdd9 (M := M) e] with s hs
  exact (powSucc (hs _)).trans (htRank s _)
/-- 二元型滤过中极限为零 -/
theorem tendstoCofin {ι:Type} {f:ι → ℝ} {c:ℝ} (h₀: ∀ i, 0 ≤ f i)
    (h: ∀ T:Finset ι, ∑ i ∈ T, f i ≤ c):Tendsto f cofinite (𝓝 0) :=
  (summable_of_sum_le h₀ h).tendsto_cofinite_zero
/-- 由const_sub推得tendstoCofin2 -/
theorem tendstoCofin2 {a:GradedFam M} (h:a.FamIsSaturated) {ρ C:ℝ}
    (htRank: ∀ s e, rank (M := M) ((a e).map (monomialRow (homCoords s) e)) ≤ ρ) (hlg: ∀ e:ℕ, e*ρ-C ≤ rank (a e)) :
    Tendsto (fun s => rank (M := M) (⨆ e, (a e).map (monomialRow (homCoords s) e))) cofinite (𝓝 ρ) := by
  have := tendstoCofin (f := fun s => ρ-rank (M := M) (⨆ e, (a e).map (monomialRow (homCoords s) e))) (c := C)
    (fun s => sub_nonneg.2 (subLeC (depFinsupp2 h (valNeZero4 s)).directed_le (htRank s))) fun T => by
      have h₁ := (hlg _).trans (rangeBd14 T (a _))
      have h₂ := Finset.sum_le_sum fun s (_:s ∈ T) =>
        powSucc (le_iSup (α := M.Sub Unit) (fun e => (a e).map (monomialRow (homCoords s) e)) T.card)
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      linarith
  simpa using this.const_sub ρ
end ValSucc
end BinFm
end APF
end
end

/- P.M64423 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K:Type} [Field K] {M:FMS.{0} K}
namespace SatF
variable (𝔟 lim3:SatF M)
/-- 改写证映射后秩不变 -/
theorem satRight {p:K × K} (hp:p ≠ 0) (e:ℕ) :
    FMS.rank (M := M) ((𝔟.b (e+1)).map (monomialRow p (e+1))) = FMS.rank (𝔟.b (e+1))-FMS.rank (𝔟.b e) := by
  rw [ValSucc.comapSmEq hp (𝔟.b (e+1)), 𝔟.sat _ _ e (ValSucc.valNeZero37 hp), add_sub_cancel_right]
/-- 二元型滤过中函数单调 -/
theorem depFinsupp2 {p:K × K} (hp:p ≠ 0):Monotone fun e => (𝔟.b e).map (monomialRow p e) := ValSucc.depFinsupp2 𝔟.sat.mul hp
/-- 用𝔟.fiber p控制映射 -/
private theorem leSupSubLe (p:K × K) (e:ℕ):(𝔟.b e).map (monomialRow p e) ≤ 𝔟.fiber p :=
  le_iSup (α := M.Sub Unit) (fun e => (𝔟.b e).map (monomialRow p e)) e
/-- 由satRight推得tendstoGtTop92 -/
private theorem tendstoGtTop92 {p:K × K} (hp:p ≠ 0) :
    Tendsto (fun e => FMS.rank (𝔟.b (e+1))-FMS.rank (𝔟.b e)) atTop (𝓝 (FMS.rank (𝔟.fiber p))) := by
  simp only [← 𝔟.satRight hp]
  exact (CRL.tendstoGtTop7 (L := M.Sub Unit) (𝔟.depFinsupp2 hp)).comp (tendsto_add_atTop_nat 1)
/-- 化简证函数单调 -/
private theorem monotoneGtAdd:Monotone fun e => FMS.rank (𝔟.b (e+1))-FMS.rank (𝔟.b e) := fun e e' h => by
  simp only [← 𝔟.satRight (valNeZero4 OnePoint.infty)]
  exact FMS.powSucc (𝔟.depFinsupp2 (valNeZero4 _) (Nat.succ_le_succ h))
/-- 构造tendstoGtTop21的见证 -/
theorem tendstoGtTop21:Tendsto (fun e => FMS.rank (𝔟.b (e+1))-FMS.rank (𝔟.b e)) atTop (𝓝 𝔟.rank) :=
  tendsto_atTop_ciSup 𝔟.monotoneGtAdd
    ⟨_, Set.forall_mem_range.2 (𝔟.monotoneGtAdd.ge_of_tendsto (𝔟.tendstoGtTop92 (valNeZero4 OnePoint.infty)))⟩
/-- 将rank值化为𝔟.rank -/
theorem tendstoUniqueEq {p:K × K} (hp:p ≠ 0):FMS.rank (𝔟.fiber p) = 𝔟.rank :=
  tendsto_nhds_unique (𝔟.tendstoGtTop92 hp) 𝔟.tendstoGtTop21
/-- 改写证c•p换成p不改变fiber -/
theorem matMatIdEq (p:K × K) {c:K} (hc:c ≠ 0):𝔟.fiber (c • p) = 𝔟.fiber p :=
  iSup_congr fun e => by rw [ValSucc.pow78, SMS.Sub.smulSmulEq (pow_ne_zero _ hc).isUnit]
/-- 推出𝔟.fiber p≤lim3.fiber p -/
theorem iSupMonoSubmSysLe {𝔟 lim3:SatF M} (h:𝔟 ≤ lim3) (p:K × K):𝔟.fiber p ≤ lim3.fiber p :=
  iSup_mono fun e => SMS.Sub.monoE _ (iffIffConst.1 h e)
/-- 线性组合证函数单调 -/
theorem monotoneGtMul:Monotone fun e:ℕ => e*𝔟.rank-FMS.rank (𝔟.b e) :=
  monotone_nat_of_le_succ fun e => by
    have := 𝔟.monotoneGtAdd.ge_of_tendsto 𝔟.tendstoGtTop21 e
    push_cast
    linarith
/-- 用e*𝔟.rank控制秩 -/
private theorem logLePow (e:ℕ):FMS.rank (𝔟.b e) ≤ e*𝔟.rank := by
  simpa [ValSucc.valEqZero77] using 𝔟.monotoneGtMul e.zero_le
/-- 推出0≤𝔟.degree -/
theorem valNonneg33:0 ≤ 𝔟.degree := Real.iSup_nonneg fun e => sub_nonneg.2 (𝔟.logLePow e)
/-- 验证tendstoGtTop5 -/
theorem HasDeg.tendstoGtTop5 {𝔟:SatF M} (h:𝔟.HasDeg) :
    Tendsto (fun e:ℕ => e*𝔟.rank-FMS.rank (𝔟.b e)) atTop (𝓝 𝔟.degree) := tendsto_atTop_ciSup 𝔟.monotoneGtMul h
/-- 用𝔟.degree控制差 -/
private theorem HasDeg.adjBd {𝔟:SatF M} (h:𝔟.HasDeg) (e:ℕ):e*𝔟.rank-FMS.rank (𝔟.b e) ≤ 𝔟.degree := le_ciSup h e
/-- 推出𝔟.HasDeg∧𝔟.degree≤C -/
private theorem cBd22 {𝔟:SatF M} {C:ℝ} (h: ∀ e:ℕ, e*𝔟.rank-FMS.rank (𝔟.b e) ≤ C) :
    𝔟.HasDeg ∧ 𝔟.degree ≤ C := ⟨⟨C, Set.forall_mem_range.2 h⟩, ciSup_le h⟩
/-- 化简得𝔟.rank=ρ -/
private theorem tendstoTopEq {𝔟:SatF M} {ρ C:ℝ} (low: ∀ e:ℕ, e*ρ-C ≤ FMS.rank (𝔟.b e))
    (high: ∀ e:ℕ, FMS.rank (𝔟.b e) ≤ e*ρ):𝔟.rank = ρ := by
  have h₁:Tendsto (fun e:ℕ => (e:ℝ)⁻¹*FMS.rank (𝔟.b e)) atTop (𝓝 𝔟.rank) := by
    simpa only [Finset.sum_range_sub fun e => FMS.rank (𝔟.b e), ValSucc.valEqZero77, sub_zero] using 𝔟.tendstoGtTop21.cesaro
  have h₂:Tendsto (fun e:ℕ => ρ-(e:ℝ)⁻¹*C) atTop (𝓝 ρ) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat.mul_const C).const_sub ρ
  refine tendsto_nhds_unique h₁ (tendsto_of_tendsto_of_tendsto_of_le_of_le' h₂ tendsto_const_nhds ?_ ?_)
  all_goals filter_upwards [eventually_gt_atTop 0] with e he
  all_goals have heAux:(0:ℝ) < e := Nat.cast_pos.2 he
  · rw [le_inv_mul_iff₀ heAux, mul_sub, mul_inv_cancel_left₀ heAux.ne']
    exact low e
  · exact (inv_mul_le_iff₀ heAux).2 (high e)
/-- 用外延性得(const S).fiber p=S -/
theorem constEqS (S:M.Sub Unit) (p:K × K):(const S).fiber p = S := by
  have hb: ∀ e, (const S).b e = S.pow (Fin e) := fun e => ValSucc.univSub S
  refine le_antisymm (iSup_le fun e => ?_) (((const S).leSupSubLe p 1).trans_eq' ?_)
  · rw [hb]
    exact (SMS.Sub.arMemLe _ S).trans_eq (SMS.Sub.nId S)
  · rw [hb, SMS.Sub.powEqObj (s := Matrix.of fun _ _ => 1), SMS.Sub.nId]
    ext
    simp [Matrix.mul_apply, monomialRow]
/-- 改写得(const S).rank=FMS.rank S -/
theorem constE3 (S:M.Sub Unit):(const S).rank = FMS.rank S := by
  rw [← (const S).tendstoUniqueEq (valNeZero4 OnePoint.infty), constEqS]
/-- 化简合并HasDeg与次数的条件 -/
theorem constEqZero (S:M.Sub Unit):(const S).HasDeg ∧ (const S).degree = 0 := by
  have h := cBd22 (𝔟 := const S) (C := 0) fun e => by
    rw [constE3, show (const S).b e = piSp fun _ => S from rfl, sum7]
    simp
  exact ⟨h.1, h.2.antisymm (valNonneg33 _)⟩
/-- 二元型滤过中b为顶元 -/
theorem constEqTop (e:ℕ):(const (⊤ : M.Sub Unit)).b e = ⊤ := subEqTop
/-- 二元型滤过中b为底元 -/
theorem constEqBot2 (e:ℕ):(const (⊥ : M.Sub Unit)).b e = ⊥ := subEqBot6
section
variable [Infinite K] {𝔟 lim3}
omit [Infinite K] in
/-- 将FMS.rank化为和 -/
private theorem eqAddEq (𝔟 lim3:SatF M) (e:ℕ):FMS.rank (M := M) (𝔟.b e ⊔ lim3.b e) =
    FMS.rank (𝔟.b e)+FMS.rank (lim3.b e)-FMS.rank ((𝔟.degLeN lim3).b e) :=
  eq_sub_of_add_eq (FMS.rankinf _ _)
omit [Infinite K] in
/-- 用和控制秩 -/
private theorem addSubCancelRightSubmSys (𝔟 lim3:SatF M) {p:K × K} (hp:p ≠ 0) (e:ℕ) :
    FMS.rank (M := M) ((𝔟.b e ⊔ lim3.b e).map (monomialRow p e)) ≤ 𝔟.rank+lim3.rank-FMS.rank (M := M) (𝔟.fiber p ⊓ lim3.fiber p) := by
  rw [← 𝔟.tendstoUniqueEq hp, ← lim3.tendstoUniqueEq hp, ← FMS.rankinf, add_sub_cancel_right, SMS.Sub.subSubmodules]
  exact FMS.powSucc (sup_le_sup (𝔟.leSupSubLe p e) (lim3.leSupSubLe p e))
omit [Infinite K] in
/-- 用FMS.rank控制秩 -/
theorem leInfInfLeLeftLe2 (𝔟 lim3:SatF M) {p:K × K} (hp:p ≠ 0) :
    (𝔟.degLeN lim3).rank ≤ FMS.rank (M := M) (𝔟.fiber p ⊓ lim3.fiber p) := by
  rw [← tendstoUniqueEq _ hp]
  exact FMS.powSucc (le_inf (iSupMonoSubmSysLe (iffIffConst.2 fun _ => inf_le_left) p) (iSupMonoSubmSysLe (iffIffConst.2 fun _ => inf_le_right) p))
omit [Infinite K] in
/-- 用和控制秩 -/
private theorem subLeLeft (𝔟 lim3:SatF M) (s:OnePoint K) (e:ℕ) :
    FMS.rank (M := M) ((𝔟.b e ⊔ lim3.b e).map (monomialRow (homCoords s) e)) ≤ 𝔟.rank+lim3.rank-(𝔟.degLeN lim3).rank :=
  (addSubCancelRightSubmSys 𝔟 lim3 (valNeZero4 s) e).trans (sub_le_sub_left (leInfInfLeLeftLe2 𝔟 lim3 (valNeZero4 s)) _)
/-- 改写得(𝔟.degLeN lim3).HasDeg -/
theorem HasDeg.degLeN (h:𝔟.HasDeg) (h':lim3.HasDeg):(𝔟.degLeN lim3).HasDeg :=
  (cBd22 (C := 𝔟.degree+lim3.degree) fun e => by
    have := ValSucc.infOnePt (.of_forall fun s => subLeLeft 𝔟 lim3 s e)
    rw [eqAddEq] at this
    linarith [h.adjBd e, h'.adjBd e]).1
/-- 改写合并HasDeg与秩的条件 -/
theorem genBd3 {a:GradedFam M} (h:a.FamIsSaturated) (ρ C:ℝ) (htRank: ∀ s e, FMS.rank (M := M) ((a e).map (monomialRow (homCoords s) e)) ≤ ρ)
    (hlg: ∀ e:ℕ, e*ρ-C ≤ FMS.rank (a e)) :
    (gen a h).HasDeg ∧ (gen a h).rank = ρ ∧ (gen a h).degree ≤ C ∧ (∀ e, a e ≤ (gen a h).b e) ∧
      Tendsto (fun s => FMS.rank (M := M) (⨆ e, (a e).map (monomialRow (homCoords s) e))) cofinite (𝓝 ρ) := by
  have low: ∀ e:ℕ, e*ρ-C ≤ FMS.rank ((gen a h).b e) := fun e => (hlg e).trans (FMS.powSucc (ValSucc.famBd2 a e))
  have hrk:(gen a h).rank = ρ := tendstoTopEq low (ValSucc.famUpwards h htRank)
  have torsionPoints := cBd22 (𝔟 := gen a h) (C := C) fun e => by rw [hrk]; linarith [low e]
  exact ⟨torsionPoints.1, hrk, torsionPoints.2, ValSucc.famBd2 a, ValSucc.tendstoCofin2 h htRank hlg⟩
/-- 改写合并HasDeg与和的条件 -/
private theorem add493 (h:𝔟.HasDeg) (h':lim3.HasDeg) :
    (𝔟.algIndepAlg lim3).HasDeg ∧ (𝔟.algIndepAlg lim3).rank = 𝔟.rank+lim3.rank-(𝔟.degLeN lim3).rank :=
  (genBd3 (𝔟.sat.mul.smEqTop lim3.sat.mul) _ (𝔟.degree+lim3.degree) (subLeLeft 𝔟 lim3) fun e => by
    rw [eqAddEq]
    linarith [h.adjBd e, h'.adjBd e, (𝔟.degLeN lim3).logLePow e]).imp_right And.left
/-- 推出(𝔟.algIndepAlg lim3).HasDeg -/
theorem HasDeg.algIndepAlg (h:𝔟.HasDeg) (h':lim3.HasDeg):(𝔟.algIndepAlg lim3).HasDeg := (add493 h h').1
/-- 核验二元型滤过中的lim3 -/
theorem add132 (h:𝔟.HasDeg) (h':lim3.HasDeg):(𝔟.algIndepAlg lim3).rank+(𝔟.degLeN lim3).rank = 𝔟.rank+lim3.rank :=
  eq_sub_iff_add_eq.1 (add493 h h').2
omit [Infinite K] in
/-- 推出𝔟≤𝔟.algIndepAlg lim3 -/
theorem leSupLeftLeSupRightLe:𝔟 ≤ 𝔟.algIndepAlg lim3 :=
  iffIffConst.2 fun e => le_sup_left.trans (ValSucc.famBd2 (fun e => 𝔟.b e ⊔ lim3.b e) e)
omit [Infinite K] in
/-- 推出lim3≤𝔟.algIndepAlg lim3 -/
theorem leSupRightLe2:lim3 ≤ 𝔟.algIndepAlg lim3 :=
  iffIffConst.2 fun e => le_sup_right.trans (ValSucc.famBd2 (fun e => 𝔟.b e ⊔ lim3.b e) e)
/-- 用和控制和式 -/
theorem drop (h:𝔟.HasDeg) (h':lim3.HasDeg) (T:Finset (OnePoint K)) :
    (𝔟.algIndepAlg lim3).degree+(𝔟.degLeN lim3).degree + ∑ s ∈ T, (FMS.rank (M := M) (𝔟.fiber (homCoords s) ⊓ lim3.fiber (homCoords s))-(𝔟.degLeN lim3).rank)
      ≤ 𝔟.degree+lim3.degree := by
  obtain ⟨q, hq, zeroNeEval⟩ := ValSucc.card10 (M := M) T
  refine le_of_tendsto' (((h.algIndepAlg h').tendstoGtTop5.add
    ((h.degLeN h').tendstoGtTop5.comp (tendsto_add_atTop_nat T.card))).add_const _) fun e => ?_
  have h₁ := zeroNeEval e _ rfl (𝔟.b (e+T.card) ⊔ lim3.b (e+T.card))
  have h₂ := Finset.sum_le_sum fun s (_:s ∈ T) => addSubCancelRightSubmSys 𝔟 lim3 (valNeZero4 s) (e+T.card)
  have h₃:FMS.rank (M := M) ((𝔟.b (e+T.card) ⊔ lim3.b (e+T.card)).comap (polyMat q e (e+T.card))) ≤
      FMS.rank ((𝔟.algIndepAlg lim3).b e) := FMS.powSucc (ValSucc.comapBd2 (a := fun e => 𝔟.b e ⊔ lim3.b e) hq rfl)
  have h₄ := h.adjBd (e+T.card)
  have h₅ := h'.adjBd (e+T.card)
  rw [eqAddEq] at h₁
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Function.comp_apply, (add493 h h').2,
    Nat.cast_add] at *
  linarith
/-- 由add_const推得tendstoGt2 -/
theorem tendstoGt2 (h:𝔟.HasDeg) (h':lim3.HasDeg) :
    Tendsto (fun s:OnePoint K => FMS.rank (M := M) (𝔟.fiber (homCoords s) ⊓ lim3.fiber (homCoords s))) cofinite (𝓝 (𝔟.degLeN lim3).rank) := by
  have := ValSucc.tendstoCofin (c := 𝔟.degree+lim3.degree) (fun s => sub_nonneg.2 (leInfInfLeLeftLe2 𝔟 lim3 (valNeZero4 s)))
    fun T => by linarith [drop h h' T, (𝔟.algIndepAlg lim3).valNonneg33, (𝔟.degLeN lim3).valNonneg33]
  simpa using this.add_const (𝔟.degLeN lim3).rank
end
/-- 化简合并HasDeg与秩的条件 -/
theorem tendsto2 [Infinite K] {N:FMS.{0} K} (d:FMS.LaxHom M N) (h:𝔟.HasDeg) :
    (𝔟.valPolyLe d).HasDeg ∧ (𝔟.valPolyLe d).rank = 𝔟.rank ∧ (𝔟.valPolyLe d).degree ≤ 𝔟.degree ∧
      Tendsto (fun s => RLat.rkDist ((𝔟.valPolyLe d).fiber (homCoords s)) (d.app Unit (𝔟.fiber (homCoords s)))) cofinite (𝓝 0) := by
  have htRank: ∀ s e, (d.app (Fin e) (𝔟.b e)).map (monomialRow (homCoords s) e) ≤ d.app Unit (𝔟.fiber (homCoords s)) := fun s e =>
    (d.map_le _ _).trans ((d.app Unit).monotone (𝔟.leSupSubLe _ e))
  have hgr: ∀ s, FMS.rank (d.app Unit (𝔟.fiber (homCoords s))) = 𝔟.rank := fun s => by rw [d.rank_app, 𝔟.tendstoUniqueEq (valNeZero4 s)]
  obtain ⟨fin, hrk, torsionPoints, le, lim⟩ := genBd3 (𝔟.sat.mul.valPolyLe d) 𝔟.rank 𝔟.degree
    (fun s e => (FMS.powSucc (htRank s e)).trans_eq (hgr s)) fun e => by rw [d.rank_app]; linarith [h.adjBd e]
  refine ⟨fin, hrk, torsionPoints, squeeze_zero (fun s => RLat.valNonneg8 _ _) (fun s => ?_)
    (by simpa using (lim.const_sub 𝔟.rank).const_mul 2)⟩
  have h₁ := FMS.rankinf ((𝔟.valPolyLe d).fiber (homCoords s)) (d.app Unit (𝔟.fiber (homCoords s)))
  have h₂:FMS.rank (M := N) (⨆ e, (d.app (Fin e) (𝔟.b e)).map (monomialRow (homCoords s) e)) ≤
      FMS.rank (M := N) ((𝔟.valPolyLe d).fiber (homCoords s) ⊓ d.app Unit (𝔟.fiber (homCoords s))) :=
    FMS.powSucc (le_inf (iSup_mono fun e => SMS.Sub.monoE _ (le e)) (iSup_le (htRank s)))
  rw [hgr, tendstoUniqueEq _ (valNeZero4 s), show (𝔟.valPolyLe d).rank = 𝔟.rank from hrk] at h₁
  simp only [RLat.rkDist, FMS.subCardEq]
  linarith
end SatF
end BinFm
end APF
end
end

/- P.M49694 -/
section
open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace APF
namespace BinFm
namespace ComapEqTrunc
open SMS.Sub FMS
open Filter (Tendsto atTop)
variable {K:Type} [Field K] {M:FMS.{0} K} (𝔟:SatF M)
/-- 化简验证𝔞.rank -/
theorem iffAndSelf {N:FMS.{0} K} {𝔞:SatF N} {𝔟:SatF M} (h: ∀ e, rank (𝔞.b e) = rank (𝔟.b e)) :
    𝔞.rank = 𝔟.rank ∧ (𝔞.HasDeg ↔ 𝔟.HasDeg) ∧ 𝔞.degree = 𝔟.degree := by
  simp only [SatF.HasDeg, SatF.degree, SatF.rank, h, and_self]
/-- 由cast_succ推得tendstoGtTop23 -/
theorem tendstoGtTop23 (q:ℕ):Tendsto (fun e => rank (𝔟.b (e+q))-rank (𝔟.b e)) atTop (𝓝 (q*𝔟.rank)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h := (𝔟.tendstoGtTop21.comp (Filter.tendsto_add_atTop_nat q)).add ih
    rw [Nat.cast_succ, add_mul, one_mul, add_comm _ 𝔟.rank]
    refine h.congr fun e => ?_
    simp only [Function.comp_apply, sub_add_sub_cancel]
    rfl
/-- 用上确界定义evalEqZero34 -/
def evalEqZero34 (q:ℕ):M.Sub (Fin q) := ⨆ e, (𝔟.b e).map (trunc K q e)
/-- 化简证整数运算证函数单调 -/
theorem monotoneGtTrunc (q:ℕ):Monotone fun e => (𝔟.b e).map (trunc K q e) :=
  monotone_nat_of_le_succ fun e => by
    rw [ps4 q e, ← trunc4 (e' := e+1) (by simp), ← SMS.Sub.hIdL]
    exact monoE _ (eqZeroOrPosSubsingletonLe 𝔟.sat.mul fun j hj => by simp; omega)
/-- 用evalEqZero34控制映射 -/
theorem leSupLeDegLe (p:K[X]) (e q:ℕ):(𝔟.b e).map (polyMat p e q) ≤ evalEqZero34 𝔟 q := by
  refine le_iSup_of_le (p.natDegree+e) ?_
  rw [← trunc4 le_rfl q, ← SMS.Sub.hIdL]
  exact monoE _ (eqZeroOrPosSubsingletonLe 𝔟.sat.mul fun j hj => by omega)
/-- 将rank值化为q*𝔟.rank -/
theorem mul670 (q:ℕ):rank (evalEqZero34 𝔟 q) = q*𝔟.rank := by
  have h := (CRL.tendstoGtTop7 (L := M.Sub (Fin q)) (monotoneGtTrunc 𝔟 q)).comp (Filter.tendsto_add_atTop_nat q)
  refine tendsto_nhds_unique (h.congr fun e => ?_) (tendstoGtTop23 𝔟 q)
  rw [comapInfCommEq (comapEqBot5 q e) (comapEqSub3 q e) (𝔟.b (e+q)),
    (FamTrunc.polyMvP16 𝔟.sat q).comap_eq e _ rfl, add_sub_cancel_right]
  rfl
/-- 把映射化为evalEqZero34 -/
theorem trunc6 {q q':ℕ} (h:q ≤ q'):(evalEqZero34 𝔟 q').map (trunc K q q') = evalEqZero34 𝔟 q := by
  simp only [evalEqZero34, smsEqSub, SMS.Sub.hIdL, trunc3 h]
/-- 用evalEqZero34控制映射 -/
theorem powBd388 (r:K[X]) {i q n:ℕ} (hn:n ≤ q+i) :
    (evalEqZero34 𝔟 q).map (polyMat (r*X^i) q n) ≤ evalEqZero34 𝔟 n := by
  simp only [evalEqZero34, smsEqSub, SMS.Sub.hIdL, truncEqPow r hn]
  exact iSup_le fun e => leSupLeDegLe 𝔟 _ e n
/-- 用evalEqZero34控制映射 -/
theorem powLeReflLe (r:K[X]) (q:ℕ):(evalEqZero34 𝔟 q).map (polyMat r q q) ≤ evalEqZero34 𝔟 q := by
  simpa using powBd388 𝔟 r (i := 0) (le_refl q)
/-- 把逆像化为evalEqZero34 -/
theorem comapSm45 (q i:ℕ):(evalEqZero34 𝔟 (q+i)).comap (polyMat (X^i) q (q+i)) = evalEqZero34 𝔟 q := by
  refine (aEqB9 (comapSmIff.1 ?_) ?_).symm
  · simpa using powBd388 𝔟 1 (le_refl (q+i))
  · have h := comapInfCommEq (comapEqBot5 i q) (comapEqSub3 i q) (evalEqZero34 𝔟 (q+i))
    rw [trunc6 𝔟 (Nat.le_add_left i q), mul670, mul670, Nat.cast_add] at h
    rw [mul670]
    linarith
variable {g:Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0)
include hg
/-- 把逆元化为symMat -/
theorem mat708 (e:ℕ):(symMat g e)⁻¹ = symMat g⁻¹ e :=
  Matrix.inv_eq_left_inv (by rw [← matE16, Matrix.mul_nonsing_inv g hg.isUnit, matEqOne3])
/-- 把逆像化为映射 -/
theorem comapEqMat {e:ℕ} (A:M.Sub (Fin e)):A.comap (symMat g e) = A.map (symMat g⁻¹ e) := by
  rw [comapSm24 (matNeZero2 hg e), mat708 hg]
/-- 由comapEqMat推得famGtSm2 -/
theorem famGtSm2:GradedFam.IsSaturated fun e => (𝔟.b e).comap (symMat g e) := by
  simp only [comapEqMat hg]
  simpa using 𝔟.sat.algMap7 (Matrix.GeneralLinearGroup.mkOfDetNeZero g hg)⁻¹
/-- 组合SatF数据得到chartA -/
def chartA:SatF M := ⟨_, famGtSm2 𝔟 hg⟩
/-- 按定义求𝔟.suppIdeal的值 -/
theorem elimE2 (q:ℕ):𝔟.suppIdeal g q = evalEqZero34 (chartA 𝔟 hg) q := rfl
/-- 推出(chartA 𝔟 hg).rank=𝔟.rank -/
theorem chart4:(chartA 𝔟 hg).rank = 𝔟.rank :=
  (iffAndSelf fun e => (subInfBotEq (comapEqBot2 (matNeZero2 hg e)) _).symm.trans
    (congrArg rank (comapEqA2 (matNeZero2 hg e) _))).1
/-- 将rank值化为q*𝔟.rank -/
theorem mul17 (q:ℕ):rank (𝔟.suppIdeal g q) = q*𝔟.rank := by rw [elimE2 𝔟 hg, mul670, chart4]
/-- 将A.map化为映射 -/
theorem comapSm19 (q:ℕ) {e:ℕ} (A:M.Sub (Fin e)) :
    A.map (mat66 g q e) = (A.comap (symMat g e)).map (trunc K q e) := by
  rw [comapSm24 (matNeZero2 hg e), SMS.Sub.hIdL, mat66]
omit hg in
/-- 用外延性，把积化为数乘 -/
theorem matEqDet17 (e:ℕ):monomialRow (oneMat g) e*symMat g e = g.det^(e-1) • (coordA K 1 0*trunc K 1 e) := by
  rw [mat38]
  ext _ j
  have h₀:g 0 0 * -g 0 1+g 0 1*g 0 0 = 0 := by ring
  have h₁:g 1 0 * -g 0 1+g 1 1*g 0 0 = g.det := by
    rw [Matrix.det_fin_two]
    ring
  simp only [monomialRow, oneMat, h₀, h₁, Matrix.smul_apply, Matrix.mul_apply, coordA, trunc]
  rcases eq_or_ne (j:ℕ) 0 with h | h
  · simp [h]
  · simp [h, h.symm]
/-- 把映射化为𝔟.fiber -/
theorem coordE:(𝔟.suppIdeal g 1).map (coordA K 1 0) = 𝔟.fiber (oneMat g) := by
  rw [SatF.suppIdeal, smsEqSub]
  refine iSup_congr fun e => ?_
  rw [SMS.Sub.hIdL, ← smulSmulEq (hg.isUnit.pow (e-1)), ← matEqDet17, ← SMS.Sub.hIdL,
    comapEqA2 (matNeZero2 hg e)]
omit hg in
/-- 用piSp控制映射 -/
theorem truncLe {m n:ℕ} (t:Matrix (Fin m) (Fin n) K) (S:M.Sub Unit) :
    (piSp fun _ => S).map t ≤ piSp fun _ => S := by
  have h: ∀ n, (piSp fun _:Fin n => S) = S.pow (Fin n) := fun n =>
    aEqB fun x => (iffEquiv _ x).trans evalSm3.symm
  rw [h, h]
  exact arMemLe t S
/-- 把suppIdeal化为piSp -/
theorem constE (S:M.Sub Unit) (q:ℕ):(SatF.const S).suppIdeal g q = piSp fun _ => S := by
  refine aEqB9 (iSup_le fun e => ?_) ?_
  · rw [← comapSm19 hg]
    exact truncLe _ S
  · simp [sum7, mul17 _ hg, SatF.constE3]
end ComapEqTrunc
end BinFm
end APF
end
end

/- P.M11309 -/
section
open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace APF
namespace BinFm
namespace ComapEqTrunc
open SMS.Sub FMS
open Filter (Tendsto atTop)
variable {K:Type} [Field K] {M:FMS.{0} K} (𝔟:SatF M) (Λ:Frobenius K)
/-- 将rank展开为有限和 -/
theorem pullEqSum3 (e:ℕ):rank ((𝔟.pull Λ).b e) = ∑ r:Fin Λ.q, rank (𝔟.b (lengthA Λ.q r e)) := pullEqSum2 Λ.q_pos 𝔟.b e
/-- 化简证rank保持减法 -/
theorem pullEqAdd (e:ℕ) :
    rank ((𝔟.pull Λ).b (e+1))-rank ((𝔟.pull Λ).b e) = rank (𝔟.b (e/Λ.q+1))-rank (𝔟.b (e/Λ.q)) := by
  rw [pullEqSum3, pullEqSum3, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single ⟨e % Λ.q, Nat.mod_lt _ Λ.q_pos⟩ (fun r _ hr => ?_) (by simp)]
  · obtain ⟨h, h'⟩ := (add257 Λ.q_pos _ e).1 rfl
    rw [h, h']
  · rw [(add257 Λ.q_pos r e).2 hr, sub_self]
/-- 推出(𝔟.pull Λ).rank=𝔟.rank -/
theorem pull11:(𝔟.pull Λ).rank = 𝔟.rank := by
  simp only [SatF.rank, pullEqAdd]
  exact Function.Surjective.iSup_comp (f := fun e => e/Λ.q)
    (fun m => ⟨Λ.q*m, Nat.mul_div_cancel_left m Λ.q_pos⟩) fun m => rank (𝔟.b (m+1))-rank (𝔟.b m)
/-- 环化简，把差化为积 -/
theorem pullEqMul3 (m:ℕ):((Λ.q*m:ℕ):ℝ)*(𝔟.pull Λ).rank-rank ((𝔟.pull Λ).b (Λ.q*m)) =
    Λ.q*(m*𝔟.rank-rank (𝔟.b m)) := by
  rw [pull11, pullEqSum3, Finset.sum_congr rfl fun r _ => by rw [mulEqM r.2]]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  ring
/-- 用𝔟.HasDeg刻画HasDeg -/
theorem pullIff2:(𝔟.pull Λ).HasDeg ↔ 𝔟.HasDeg := by
  have hq:(0:ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c/Λ.q, Set.forall_mem_range.2 fun m => ?_⟩
    rw [le_div_iff₀' hq, ← pullEqMul3]
    exact hc ⟨_, rfl⟩
  · rintro ⟨c, hc⟩
    refine ⟨Λ.q*c, Set.forall_mem_range.2 fun e => ?_⟩
    refine ((𝔟.pull Λ).monotoneGtMul (Nat.le_mul_of_pos_left e Λ.q_pos)).trans ?_
    exact (pullEqMul3 𝔟 Λ e).trans_le (mul_le_mul_of_nonneg_left (hc ⟨e, rfl⟩) hq.le)
/-- 分类，把次数化为积 -/
theorem pull2:(𝔟.pull Λ).degree = Λ.q*𝔟.degree := by
  by_cases h:𝔟.HasDeg
  · have h' := ((pullIff2 𝔟 Λ).2 h).tendstoGtTop5.comp (Filter.tendsto_id.const_mul_atTop' Λ.q_pos)
    exact tendsto_nhds_unique (h'.congr (pullEqMul3 𝔟 Λ)) (h.tendstoGtTop5.const_mul _)
  · rw [SatF.degree, SatF.degree, Real.iSup_of_not_bddAbove h, Real.iSup_of_not_bddAbove (mt (pullIff2 𝔟 Λ).1 h), mul_zero]
/-- 把submatrix化为数乘 -/
theorem submatEqPow (p:K × K) (e:ℕ) (r:Fin Λ.q):(monomialRow p e).submatrix id (comapNe e r) =
    (p.1^(r:ℕ)*p.2^(e-1-r-Λ.q*(lengthA Λ.q r e-1))) • monomialRow (Λ.φ p.1, Λ.φ p.2) (lengthA Λ.q r e) := by
  ext _ j
  have h := (addIff13 r.2).1 (show lengthA Λ.q r e-1 < lengthA Λ.q r e by have := j.2; omega)
  obtain ⟨d, hd⟩: ∃ d, lengthA Λ.q r e-1 = j+d := ⟨lengthA Λ.q r e-1-j, by have := j.2; omega⟩
  have he:e-1-(Λ.q*j+r) = e-1-r-Λ.q*(j+d)+Λ.q*d := by
    rw [hd, mul_add] at h
    rw [mul_add]
    omega
  simp only [Matrix.submatrix_apply, monomialRow, comapNe, Matrix.smul_apply, Λ.apply_eq_pow, smul_eq_mul, hd, he,
    Nat.add_sub_cancel_left, ← pow_mul]
  ring
/-- 将fiber写作𝔟.fiber值 -/
theorem pull3 {p:K × K} (hp:p ≠ 0):(𝔟.pull Λ).fiber p = 𝔟.fiber (Λ.φ p.1, Λ.φ p.2) := by
  refine aEqB9 (iSup_le fun e => ?_) ?_
  · refine (congrArg (SMS.Sub.map _) (pullEqApprox 𝔟.b e)).trans_le
      (bBd6 (bijGtComapNe Λ.q_pos e) fun r => ?_)
    rw [submatEqPow]
    exact (matLeS _ _ _).trans (le_iSup (fun e => (𝔟.b e).map (monomialRow (Λ.φ p.1, Λ.φ p.2) e)) _)
  · rw [SatF.tendstoUniqueEq _ hp, SatF.tendstoUniqueEq _ (valNeZero107 Λ hp), pull11]
/-- 将幂写作expand值 -/
theorem powEqExpand3 (g:Matrix (Fin 2) (Fin 2) K) (i:Fin 2):rowPoly g i^Λ.q = expand K Λ.q (rowPoly (g.map Λ.φ) i) :=
  powEqExpand Λ (g i 0) (g i 1)
/-- 环化简，把submatrix化为数乘 -/
theorem truncEqCoeff (g:Matrix (Fin 2) (Fin 2) K) (n m:ℕ) (r' r:Fin Λ.q) :
    (trunc K n (Λ.q*m)*symMat g (Λ.q*m)).submatrix (comapNe n r') (comapNe _ r) =
      (rowPoly g 0^(r:ℕ)*rowPoly g 1^(Λ.q-1-r)).coeff r' •
        (trunc K (lengthA Λ.q r' n) (lengthA Λ.q r (Λ.q*m))*symMat (g.map Λ.φ) (lengthA Λ.q r (Λ.q*m)) :
          Matrix (Fin _) (Fin _) K) := by
  rw [truncEqBd, truncEqBd]
  refine submatEqCoeff (f := fun j => rowPoly g 0^(comapNe _ r j:ℕ)*rowPoly g 1^(Λ.q*m-1-comapNe _ r j))
    (natLtE g r) (fun j => ?_) n r'
  have hm := mulEqM r.2 m
  obtain ⟨d, hd⟩: ∃ d, m = j+d+1 := ⟨m-1-j, by have := j.2; omega⟩
  have h₁:lengthA Λ.q r (Λ.q*m)-1-j = d := by omega
  have h₂:Λ.q*m-1-(Λ.q*j+r) = Λ.q-1-r+Λ.q*d := by
    have := congrArg (Λ.q * ·) hd
    simp only [mul_add, mul_one] at this
    omega
  simp only [comapNe, h₁, h₂, map_mul, map_pow, ← powEqExpand3, ← pow_mul, pow_add]
  ring
/-- 将suppIdeal写作GradedFam.pull值 -/
theorem pullEqFam {g:Matrix (Fin 2) (Fin 2) K} (hg:g.det ≠ 0) (n:ℕ) :
    (𝔟.pull Λ).suppIdeal g n = GradedFam.pull Λ.q (𝔟.suppIdeal (g.map Λ.φ)) n := by
  have hinv:g⁻¹.map Λ.φ*g.map Λ.φ = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul g hg.isUnit, Matrix.map_one _ (map_zero _) (map_one _)]
  have hg':(g.map Λ.φ).det ≠ 0 := (Matrix.isUnit_det_of_left_inverse hinv).ne_zero
  refine aEqB9 (iSup_le fun e => ?_) ?_
  · refine (monotoneGtTrunc (chartA _ hg) n (Nat.le_mul_of_pos_left e Λ.q_pos)).trans ?_
    refine ((congrArg (SMS.Sub.map _) (comapEqMat hg _)).trans (SMS.Sub.hIdL _ _ _)).trans_le ?_
    refine pullBd Λ.q_pos fun r' r => ?_
    rw [truncEqCoeff, ← Matrix.inv_eq_left_inv hinv]
    refine (matLeS _ _ _).trans ?_
    rw [← SMS.Sub.hIdL, ← comapEqMat hg']
    exact le_iSup (fun e => ((𝔟.b e).comap (symMat (g.map Λ.φ) e)).map (trunc K _ e)) _
  · simp only [pullEqSum2 Λ.q_pos, mul17 _ hg, mul17 _ hg', pull11, ← Finset.sum_mul, ← Nat.cast_sum,
      icoEqExp Λ.q_pos, le_refl]
/-- 分类，把toZeroMat化为映射 -/
theorem finCasesEq2 (s:OnePoint K):toZeroMat (Λ.up 1 s) = (toZeroMat s).map Λ.φ := by
  ext i j
  cases s <;> fin_cases i <;> fin_cases j <;> simp [toZeroMat, Frobenius.up]
end ComapEqTrunc
end BinFm
end APF
end
end

/- P.M47497 -/
section
open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace APF
open RMA
namespace BinFm
namespace SubSatTh
open SMS SMS.Sub
variable {K:Type} [Field K] {M:FMS.{0} K} {g g':Matrix (Fin 2) (Fin 2) K} {X X':ℕ → M.Sub Unit}
/-- 用映射定义freeLePow -/
def freeLePow (g:Matrix (Fin 2) (Fin 2) K) (X:ℕ → M.Sub Unit) (e:ℕ):M.Sub (Fin e) :=
  (piSp fun j:Fin e => X j).map (symMat g e)
/-- 把映射化为逆像 -/
theorem matEqSm (hg:g.det ≠ 0) {e:ℕ} (A:M.Sub (Fin e)) :
    A.map (symMat g e) = A.comap (symMat g⁻¹ e) :=
  comapSmE (by rw [← matE16, Matrix.nonsing_inv_mul g hg.isUnit, matEqOne3])
    (by rw [← matE16, Matrix.mul_nonsing_inv g hg.isUnit, matEqOne3]) A
/-- 化简得freeLePow g X e=⊤ -/
theorem top24 (hg:g.det ≠ 0) (hX: ∀ j, X j = ⊤) (e:ℕ):freeLePow g X e = ⊤ := by
  simp only [freeLePow, hX, subEqTop, matEqSm hg, subEqTop2]
/-- 用幂律得symMat u e i j=0 -/
private theorem matEqZero57 {u:Matrix (Fin 2) (Fin 2) K} (hu:u 0 1 = 0) {e:ℕ} {i j:Fin e} (h:i < j) :
    symMat u e i j = 0 := by
  rw [symMat, rowPoly, hu, C_0, add_zero, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
    ite_eq_right (not_le.2 (show (i:ℕ) < j from h)), mul_zero]
/-- 比较freeLePow在g'和g处 -/
private theorem matInvRightLe2 (hg:g.det ≠ 0) {c:K} (h:g' 0 = c • g 0) (hX:Monotone X) (e:ℕ) :
    freeLePow g' X e ≤ freeLePow g X e := by
  have eq:g' = g'*g⁻¹*g := (Matrix.nonsing_inv_mul_cancel_right _ _ hg.isUnit).symm
  have hu:(g'*g⁻¹) 0 1 = 0 := by
    have := congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 0) 1
    rw [Matrix.mul_apply] at this ⊢
    simp only [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, this]
    simp
  rw [freeLePow, eq, matE16, ← Sub.hIdL]
  exact Sub.monoE _ (arSmLe (fun _ _ hij => hX hij) fun _ _ => matEqZero57 hu)
/-- 改写证g'换成g不改变freeLePow -/
theorem hgMatEq2 (hg:g.det ≠ 0) (hg':g'.det ≠ 0) {c:K} (h:g' 0 = c • g 0) (hX:Monotone X) (e:ℕ) :
    freeLePow g' X e = freeLePow g X e := by
  have hc:c ≠ 0 := by
    rintro rfl
    exact hg' (Matrix.det_eq_zero_of_row_eq_zero 0 (congrFun (h.trans (zero_smul _ _))))
  exact le_antisymm (matInvRightLe2 hg h hX e) (matInvRightLe2 hg' (c := c⁻¹) (by rw [h, inv_smul_smul₀ hc]) hX e)
/-- 将arAct值化为Fin.cons 0 y -/
private theorem arEqCons {e:ℕ} (y:Fin e → M.W):arAct M.W (linMat (1:K) 0 e) y = Fin.cons 0 y := by
  funext i
  simp only [arEqSum, linMat, ite_self, add_zero]
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [Fin.val_inj]
/-- 将arAct值化为Fin.snoc y 0 -/
private theorem arEqSnoc {e:ℕ} (y:Fin e → M.W):arAct M.W (linMat (0:K) 1 e) y = Fin.snoc y 0 := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [arEqSum, linMat, fun j:Fin e => j.2.ne']
  · simp [arEqSum, linMat, Fin.val_inj]
/-- 用外延性，把piSp化为映射 -/
private theorem add593 (h₀:X' 0 = ⊥) (h: ∀ j, X' (j+1) = X j) (e:ℕ) :
    (piSp fun j:Fin (e+1) => X' j) = (piSp fun j:Fin e => X j).map (linMat 1 0 e) := by
  refine Sub.ext fun x => (iffEquiv _ x).trans (Fin.forall_fin_succ.trans ?_)
  simp only [Sub.specIffTop, iffEquiv, arEqCons, Fin.val_zero, Fin.val_succ, h₀, h]
  constructor
  · rintro ⟨hx₀, hx⟩
    have:x 0 = 0 := congrFun hx₀ ()
    exact ⟨Fin.tail x, hx, this ▸ Fin.cons_self_tail x⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨rfl, hy⟩
/-- 用外延性，把逆像化为piSp -/
private theorem comapSm67 (X:ℕ → M.Sub Unit) (e:ℕ) :
    (piSp fun j:Fin (e+1) => X j).comap (linMat 0 1 e) = piSp fun j:Fin e => X j := by
  refine Sub.ext fun y => ?_
  simp only [Sub.sysActIff, iffEquiv, arEqSnoc, Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last,
    Fin.val_castSucc]
  exact and_iff_left (Submodule.zero_mem _)
/-- 把freeLePow化为映射 -/
theorem add199 (h₀:X' 0 = ⊥) (h: ∀ j, X' (j+1) = X j) (e:ℕ) :
    freeLePow g X' (e+1) = (freeLePow g X e).map (linMat (g 0 0) (g 0 1) e) := by
  rw [freeLePow, freeLePow, add593 h₀ h, Sub.hIdL, Sub.hIdL, ValSucc.add104]
  simp
/-- 把逆像化为freeLePow -/
private theorem comapSm53 (hg:g.det ≠ 0) (e:ℕ) :
    (freeLePow g X (e+1)).comap (linMat (g 1 0) (g 1 1) e) = freeLePow g X e := by
  have inv := fun j => congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 1) j
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at inv
  rw [freeLePow, freeLePow, matEqSm hg, matEqSm hg, comapEqV, ValSucc.add104, inv, inv,
    ← comapEqV, ← comapSm67 X e]
  simp
/-- 逐点，把逆像化为freeLePow -/
theorem comapSm41 (hg:g.det ≠ 0) {α β:K} (h:g 0 0*β ≠ g 0 1*α) (hX:Monotone X) (e:ℕ) :
    (freeLePow g X (e+1)).comap (linMat α β e) = freeLePow g X e := by
  have det:(!![g 0 0, g 0 1; α, β]:Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    rwa [Matrix.det_fin_two_of, sub_ne_zero]
  have row:(!![g 0 0, g 0 1; α, β]:Matrix (Fin 2) (Fin 2) K) 0 = (1:K) • g 0 := by
    funext i
    fin_cases i <;> simp
  rw [← hgMatEq2 hg det row hX, ← hgMatEq2 hg det row hX]
  exact comapSm53 det e
end SubSatTh
end BinFm
end APF
end
end

/- P.M45986 -/
section
open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace APF
namespace BinFm
namespace ComapEqTrunc
open SMS.Sub FMS
open Filter (Tendsto atTop)
variable {K:Type} [Field K] {M:FMS.{0} K} (𝔟:SatF M)
  {k:ℕ} (g:Fin k → Matrix (Fin 2) (Fin 2) K) (q:Fin k → ℕ)
/-- 由mat66构造mat389 -/
def mat389 (e:ℕ):Matrix (Σ v, Fin (q v)) (Fin e) K := fun i j => mat66 (g i.1) (q i.1) e i.2 j
/-- 由sub55构造sub132 -/
abbrev sub132 (Λ: ∀ v, M.Sub (Fin (q v))):M.Sub (Σ v, Fin (q v)) := sub55 (fun v => Sigma.mk v) Λ
/-- 将rank (sub132 q Λ)展开为求和 -/
theorem sum140 (Λ: ∀ v, M.Sub (Fin (q v))):rank (sub132 q Λ) = ∑ v, rank (Λ v) :=
  sum34 Function.bijective_id Λ
/-- 把逆像化为下确界 -/
theorem comapSm36 (Λ: ∀ v, M.Sub (Fin (q v))) (e:ℕ) :
    (sub132 q Λ).comap (mat389 g q e) = ⨅ v, (Λ v).comap (mat66 (g v) (q v) e) :=
  aEqB fun _ => (sysActIff.trans (iffApp _)).trans (Iff.symm iffInf)
variable {g} (hg: ∀ v, (g v).det ≠ 0)
include hg
/-- 用sub132控制映射 -/
theorem matBd164 (e:ℕ):(𝔟.b e).map (mat389 g q e) ≤ sub132 q fun v => 𝔟.suppIdeal (g v) (q v) :=
  iffAppLe _ fun v => (comapSm19 (hg v) (q v) _).trans_le
    (le_iSup (fun e => ((𝔟.b e).comap (symMat (g v) e)).map (trunc K (q v) e)) e)
/-- 构造FamTrunc所需见证 -/
theorem satEqZero:FamTrunc 𝔟.b (∏ v, rowPoly (g v) 0^q v) (∑ v, q v) :=
  FamTrunc.inlMemInr _ fun v => (FamTrunc.degNeEval 𝔟.sat fun h => hg v <| by
    obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
    simp [Matrix.det_fin_two, h₀, h₁]).pow (q v)
/-- 由同余性证连乘非零 -/
theorem prodNeZero: ∏ v, rowPoly (g v) 0^q v ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ fun h => hg v <| by
    have h₀ := congrArg (fun z : K[X] => z.coeff 1) h
    have h₁ := congrArg (fun z : K[X] => z.coeff 0) h
    simp only [rowPoly, coeff_add, coeff_C_mul, coeff_X, coeff_C, coeff_zero] at h₀ h₁
    simp_all [Matrix.det_fin_two]
variable (mat15:Pairwise fun v w => g v 0 0*g w 0 1 ≠ g v 0 1*g w 0 0)
include mat15
/-- 按定义，把差化为秩 -/
theorem comapMat2 (e:ℕ) (T:M.Sub (Σ v, Fin (q v))) :
    rank (M := M) (𝔟.b (e + ∑ v, q v) ⊓ T.comap (mat389 g q _))-rank (𝔟.b e) =
      rank (M := M) ((𝔟.b (e + ∑ v, q v)).map (mat389 g q _) ⊓ T) := by
  have hsatAux := satEqZero 𝔟 q hg
  have hkerAux:SMS.Sub.comap (mat389 g q (e + ∑ v, q v)) (⊥ : M.Sub _) = _ := (mat160 g hg mat15 q e).2
  have htop:(T.comap (mat389 g q (e + ∑ v, q v))).comap (polyMat (∏ v, rowPoly (g v) 0^q v) e _) = ⊤ :=
    top_unique (comapSmIff.1 (hkerAux.ge.trans (monotoneSetoid _ bot_le)))
  rw [comapInfCommEq (smsSub5 (prodNeZero q hg) e _ hsatAux.deg) hkerAux, comapSm2, comapSmId3, htop,
    inf_top_eq, hsatAux.comap_eq e _ rfl, add_sub_cancel_right]
/-- 证明和式的收敛性 -/
theorem tendstoGt5 (Λ: ∀ v, M.Sub (Fin (q v))) :
    Tendsto (fun e => rank (M := M) (𝔟.b (e + ∑ v, q v) ⊓ ⨅ v, (Λ v).comap (mat66 (g v) (q v) _)) -
      rank (𝔟.b e)) atTop (𝓝 (∑ v, rank (M := M) (𝔟.suppIdeal (g v) (q v) ⊓ Λ v))) := by
  set T := sub132 q fun v => 𝔟.suppIdeal (g v) (q v) with hT
  set I:ℕ → M.Sub (Σ v, Fin (q v)) := fun e => (𝔟.b (e + ∑ v, q v)).map (mat389 g q _) with hI
  have hle: ∀ e, I e ≤ T := fun e => matBd164 𝔟 q hg _
  have hlim:Tendsto (fun e => rank (I e)) atTop (𝓝 (rank T)) := by
    have h := tendstoGtTop23 𝔟 (∑ v, q v)
    simp only [hT, sum140, mul17 _ (hg _), ← Finset.sum_mul, ← Nat.cast_sum]
    refine h.congr fun e => ?_
    simpa using comapMat2 𝔟 q hg mat15 e ⊤
  simp only [← comapSm36, comapMat2 𝔟 q hg mat15]
  rw [← sum140, show (sub132 q fun v => 𝔟.suppIdeal (g v) (q v) ⊓ Λ v) = T ⊓ sub132 q Λ from
    (iffIffForallGt _ _ _).symm]
  have hlowAux:Tendsto (fun e => rank (M := M) (T ⊓ sub132 q Λ)-(rank T-rank (I e))) atTop
      (𝓝 (rank (M := M) (T ⊓ sub132 q Λ))) := by
    simpa using (hlim.const_sub (rank T)).const_sub (rank (M := M) (T ⊓ sub132 q Λ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlowAux tendsto_const_nhds (fun e => ?_) fun e =>
    powSucc (inf_le_inf_right _ (hle e))
  have h := RLat.subLeAdd (L := M.Sub _) (sub132 q Λ) (hle e)
  rw [inf_comm _ T, inf_comm _ (I e)] at h
  exact sub_le_comm.1 h
end ComapEqTrunc
end BinFm
end APF
end
end

/- P.M02369 -/
section
noncomputable section
namespace APF.FlatR
variable {V:Type} [Fintype V]
/-- 用和定义cosSin -/
def cosSin (θ:ℝ) (p:EuPl):ℝ := p 0*Real.cos θ+p 1*Real.sin θ
/-- 取值为sSup (cosSin θ '' K) -/
def valEqZero7 (K:Set EuPl) (θ:ℝ):ℝ := sSup (cosSin θ '' K)
/-- 用商定义sinA -/
def sinA (K:Set EuPl):ℝ := (∫ θ in (0:ℝ)..2*Real.pi, valEqZero7 K θ)/2
/-- 用商定义range19 -/
def range19 (y:V → EuPl):ℝ := (∫ θ in (0:ℝ)..Real.pi, valEqZero7 (Set.range y) θ)/2
/-- 用商定义range18 -/
def range18 (y:V → EuPl):ℝ := (∫ θ in Real.pi..2*Real.pi, valEqZero7 (Set.range y) θ)/2
end APF.FlatR
end
end
