import Conjectures.Goldbach.AlreadRationalRadical.OrderedFiltrationExtensions
import Conjectures.Goldbach.AlreadRationalRadical.TensorFamilyBounds
import Conjectures.Goldbach.AlreadRationalRadical.EquivariantSystems
import Conjectures.Goldbach.AlreadRationalRadical.TensorApproximationSize
import Conjectures.Goldbach.AlreadRationalRadical.WittZeroLoci
import Conjectures.Goldbach.AlreadRationalRadical.FiniteImageCompression

/-! 在正特征完美域上研究维特坐标的局部性质和常数条件在矩阵变换下的保持性。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M57646 -/
section
open Polynomial
open scoped BigOperators
noncomputable section
namespace APF
namespace FromColsSubTh
open BinFm SMS.Sub
section Ring
variable {A:Type} [CommRing A] {g:Matrix (Fin 2) (Fin 2) A} {e:ℕ}
/-- g 0 1^((j:ℕ)-i)整除symMat -/
theorem powDvdMat4 (i j:Fin e):g 0 1^((j:ℕ)-i) ∣ symMat g e i j := by
  rw [symMat, coeff_mul]
  refine Finset.dvd_sum fun p hp => Dvd.dvd.mul_right ?_ _
  have hp:p.1 ≤ i := Nat.le.intro (by simpa using hp)
  rw [rowPoly, add_pow, finsetSum_coeff]
  refine Finset.dvd_sum fun m _ => ?_
  rw [mul_pow, ← C_pow, ← C_pow, ← C_eq_natCast, coeff_mul_C, coeff_mul_C, coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · exact ((pow_dvd_pow _ (by omega)).mul_left _).mul_right _
  · simp
/-- 改写得symMat g e i j=0 -/
theorem matEqZero57 (h:g 0 1 = 0) {i j:Fin e} (hij:i < j):symMat g e i j = 0 := by
  have := powDvdMat4 (g := g) i j
  rwa [h, zero_pow (Nat.sub_ne_zero_of_lt hij), zero_dvd_iff] at this
/-- 将symMat化为积 -/
theorem matEqPow7 (a c:A) (j i:Fin e) :
    symMat !![1, a; 0, c] e j i = a^((i:ℕ)-j)*(i:ℕ).choose j*c^(e-1-i) := by
  have l:rowPoly !![1, a; 0, c] 0 = X+C a := by simp [rowPoly]
  have l':rowPoly !![1, a; 0, c] 1 = C c := by simp [rowPoly]
  rw [symMat, l, l', ← C_pow, coeff_mul_C, coeff_X_add_C_pow]
/-- 用积定义eval10 -/
def eval10 (a c:A) (q e:ℕ):Matrix (Fin q) (Fin e) A := trunc A q e*symMat !![1, a; 0, c] e
/-- 核对trunc与t (j.castLE h) i相等 -/
theorem truncEqLE {q:ℕ} (h:q ≤ e) {ι:Type} (t:Matrix (Fin e) ι A) (j:Fin q) (i:ι) :
    (trunc A q e*t) j i = t (j.castLE h) i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (j.castLE h) (fun k _ hk => ?_) (by simp)]
  · simp [trunc]
  · rw [trunc, ite_eq_right fun e => hk (Fin.ext e.symm), zero_mul]
/-- 按定义，将eval10化为积 -/
theorem evalEqPow {q:ℕ} (h:q ≤ e) (a c:A) (j:Fin q) (i:Fin e) :
    eval10 a c q e j i = a^(i.1-j.1)*i.1.choose j*c^(e-1-i) := by
  rw [eval10, truncEqLE h, matEqPow7]
  rfl
/-- 用外延性，把matZ化为eval10 -/
theorem eval45 {q:ℕ} (h:q ≤ e) (a c:ℕ):matZ ℚ (eval10 (a:ℤ) c q e) = eval10 (a:ℚ) c q e := by
  ext j i
  simp [evalEqPow h]
/-- 化简证幂整除eval10 -/
theorem powDvdEval {q:ℕ} (h:q ≤ e) (a c:A) (j:Fin q) (i:Fin e) :
    (g 0 0*a+g 0 1*c)^(i.1-j.1) ∣ (eval10 a c q e*symMat g e) j i := by
  rw [eval10, Matrix.mul_assoc, ← matE16, truncEqLE h]
  simpa [Matrix.mul_apply] using powDvdMat4 (g := g * !![1, a; 0, c]) (j.castLE h) i
end Ring
variable {K:Type} [Field K] {M:FMS.{0} K} {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 逐点得(piSp U).map t≤piSp V -/
theorem truncLe {t:Matrix κ ι K} {U:ι → M.Sub Unit} {V:κ → M.Sub Unit}
    (h: ∀ k i, t k i ≠ 0 → U i ≤ V k):(piSp U).map t ≤ piSp V := by
  rintro _ ⟨x, hx, rfl⟩
  refine (iffEquiv _ _).2 fun k => ?_
  have:(fun _:Unit => arAct M.W t x k) = ∑ i, t k i • fun _:Unit => x i := by
    funext; simp [arEqSum]
  rw [this]
  refine (V k).1.sum_mem fun i _ => ?_
  by_cases hi:t k i = 0
  · rw [hi, zero_smul]; exact (V k).1.zero_mem
  · exact (V k).1.smul_mem _ (h k i hi ((iffEquiv _ _).1 hx i))
/-- 由piSp构造evalEqZero4 -/
def evalEqZero4 (z:M.F) (R e:ℕ):M.Sub (Fin e) := piSp fun j:Fin e => z.step (R-j)
/-- 用映射定义exMvIdeal -/
def exMvIdeal (g:Matrix (Fin 2) (Fin 2) K) (z:M.F) (R e:ℕ):M.Sub (Fin e) := (evalEqZero4 z R e).map (symMat g e)
variable {g g' γ:Matrix (Fin 2) (Fin 2) K} {z:M.F} {R e:ℕ}
/-- 把exMvIdeal化为evalEqZero4 -/
theorem smsSubEq2:exMvIdeal 1 z R e = evalEqZero4 z R e := by rw [exMvIdeal, matEqOne3, SMS.Sub.matEqS]
/-- 比较exMvIdeal在g'和g处 -/
theorem zModBd2 (hg:g.det ≠ 0) (h:g' 0 0*g 0 1 = g' 0 1*g 0 0):exMvIdeal g' z R e ≤ exMvIdeal g z R e := by
  have e₁:g' = g'*g⁻¹*g := (Matrix.nonsing_inv_mul_cancel_right g g' hg.isUnit).symm
  have e₂:(g'*g⁻¹) 0 1 = 0 := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.mul_smul]
    simp [Matrix.mul_apply, h]
  rw [exMvIdeal, e₁, matE16, ← SMS.Sub.hIdL]
  refine monoE _ (truncLe fun k i hk => z.anti (sub_le_sub_left ?_ _))
  exact_mod_cast not_lt.1 fun hlt => hk (matEqZero57 e₂ hlt)
/-- g'换成g不改变exMvIdeal -/
theorem leHgEq (hg:g.det ≠ 0) (hg':g'.det ≠ 0) (h:g' 0 0*g 0 1 = g' 0 1*g 0 0) :
    exMvIdeal g' z R e = exMvIdeal g z R e :=
  le_antisymm (zModBd2 hg h) (zModBd2 hg' (by linear_combination -h))
/-- 把逆像化为exMvIdeal -/
theorem comapSm80 (hγ:γ.det ≠ 0):(exMvIdeal (g*γ) z R e).comap (symMat γ e) = exMvIdeal g z R e := by
  rw [exMvIdeal, matE16, ← SMS.Sub.hIdL, algEqI,
    comapSmEqBot (Matrix.nonsing_inv_mul _ (matNeZero2 hγ e).isUnit), sup_bot_eq, exMvIdeal]
/-- 把evalEqZero4化为逆像 -/
theorem comapSm54 (hz:IntStep z R) (he:2*R ≤ e):evalEqZero4 z R e = (mulEqPr z R).comap (trunc K (2*R) e) := by
  have arEqLE: ∀ x:Fin e → M.W, arAct M.W (trunc K (2*R) e) x = fun j => x (j.castLE he) := fun x =>
    arAct10 _ _ (fun j => by simp [trunc]) (fun j i h => by simpa [trunc] using fun e => h (Fin.ext e.symm)) x
  refine aEqB fun x => ?_
  rw [sysActIff, arEqLE, evalEqZero4, mulEqPr, iffEquiv, iffEquiv]
  refine ⟨fun h j => h (j.castLE he), fun h j => ?_⟩
  rcases lt_or_ge (j:ℕ) (2*R) with hj | hj
  · exact h ⟨j, hj⟩
  · have hj:2*(R:ℝ) ≤ (j:ℕ) := by exact_mod_cast hj
    rw [top_le_iff.1 (hz.2.1.ge.trans (z.anti (show (R:ℝ)-(j:ℕ) ≤ -R by linarith)))]
    exact xMemSub _
/-- 把exMvIdeal化为逆像 -/
theorem comapSm38 {a c:K} (hc:c ≠ 0) (hg:g.det ≠ 0) (h:g 0 = ![c, -a]) (hz:IntStep z R)
    (he:2*R ≤ e):exMvIdeal g z R e = (mulEqPr z R).comap (eval10 a c (2*R) e) := by
  have hγ:(!![1, a; 0, c]:Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by simpa using hc
  rw [← comapSm80 hγ, eval10, ← comapEqV, ← comapSm54 hz he, ← smsSubEq2,
    leHgEq (g := 1) (by simp) (by rw [Matrix.det_mul]; exact mul_ne_zero hg hγ)]
  simp [Matrix.mul_apply, h, mul_comm]
variable {k:ℕ} {D D':Data M k}
/-- 把D.sections化为下确界 -/
theorem lam7 (D:Data M k) (e:ℕ):D.sections e = ⨅ v, exMvIdeal (D.g v) (D.z v) (D.R v) e := rfl
/-- 改写得D'.sections e=D.sections e -/
theorem lamInfCongrEq (hg: ∀ v, D'.g v 0 = D.g v 0) (hz:D'.z = D.z) (hR:D'.R = D.R) (e:ℕ) :
    D'.sections e = D.sections e := by
  rw [lam7, lam7, hz, hR]
  exact iInf_congr fun v => leHgEq (D.det v) (D'.det v) (by rw [hg, mul_comm])
/-- 推出D'.saMvP p∧D'.rHBd p=D.rHBd p -/
theorem hpEq (hg: ∀ v, D'.g v 0 = D.g v 0) (hz:D'.z = D.z) (hR:D'.R = D.R) {p:K × K} (hp:D.saMvP p) :
    D'.saMvP p ∧ D'.rHBd p = D.rHBd p := by
  have hp':D'.saMvP p := ⟨hp.1, fun v => by rw [Data.degNeEval, hg]; exact hp.2 v⟩
  refine ⟨hp', L2F.ext (funext fun a => ?_)⟩
  have idx:D'.sectionAt a = D.sectionAt a := by rw [Data.sectionAt, Data.sumR, hR]; rfl
  rw [D'.stepEqComapNe hp', D.stepEqComapNe hp, lamInfCongrEq hg hz hR, idx]
/-- 分情形，将D.sections化为交 -/
theorem last3 (D:Data M (k+1)) (D₀:Data M k) (hg: ∀ v, D₀.g v 0 = D.g v.castSucc 0)
    (hz: ∀ v, D₀.z v = D.z v.castSucc) (hR: ∀ v, D₀.R v = D.R v.castSucc) (e:ℕ) :
    D.sections e = D₀.sections e ⊓ exMvIdeal (D.g (Fin.last k)) (D.z (Fin.last k)) (D.R (Fin.last k)) e := by
  have statement_eq_proof_type: ∀ v, exMvIdeal (D₀.g v) (D₀.z v) (D₀.R v) e = exMvIdeal (D.g v.castSucc) (D.z v.castSucc) (D.R v.castSucc) e :=
    fun v => by rw [hz, hR]; exact leHgEq (D.det _) (D₀.det v) (by rw [hg, mul_comm])
  rw [lam7, lam7]
  simp only [statement_eq_proof_type]
  refine le_antisymm (le_inf (le_iInf fun v => iInf_le _ _) (iInf_le _ _)) (le_iInf fun v => ?_)
  cases v using Fin.lastCases
  exacts [inf_le_right, inf_le_left.trans (iInf_le _ _)]
/-- 环化简，将FMS.rank化为和 -/
theorem sum125 (D:Data M k) (he:2*D.sumR ≤ e) :
    FMS.rank (D.sections e) = (e-2*D.sumR)*M.mass + ∑ v, ((D.z v).mom1+D.R v*M.mass) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' he
  rw [D.addEqSum2]
  push_cast
  ring
/-- 将FMS.rank化为和 -/
theorem add204 (hz:IntStep z R):FMS.rank (mulEqPr z R) = z.mom1+R*M.mass := by
  rw [mulEqPr, sum7, hz.addEqRange, ← Fin.sum_univ_eq_sum_range fun i => FMS.rank (z.step (R-i))]
end FromColsSubTh
end APF
end
end

/- P.M33619 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace SupLeSupLeLeft
universe u
open SMS SMS.Sub
section PP
variable {R:Type} [CommRing R] {M:SMS.{u} R} {ρ κ κ':Type} [Fintype ρ] [Fintype κ] [Fintype κ']
/-- 用isUnitGtElim控制colImage -/
theorem scalarBd2 (v:Matrix ρ κ R) (U:κ → M.Sub Unit) (i:κ) :
    (U i).colImage (fun j => v j i) ≤ isUnitGtElim v U :=
  Finset.le_sup (f := fun i => (U i).colImage fun j => v j i) (Finset.mem_univ i)
/-- 推出isUnitGtElim v U≤B -/
theorem atomBd {v:Matrix ρ κ R} {U:κ → M.Sub Unit} {B:M.Sub ρ}
    (h: ∀ i, (U i).colImage (fun j => v j i) ≤ B):isUnitGtElim v U ≤ B := Finset.sup_le fun i _ => h i
/-- 比较isUnitGtElim在U和V处 -/
theorem iSupMonoLe (v:Matrix ρ κ R) {U V:κ → M.Sub Unit} (h: ∀ i, U i ≤ V i):isUnitGtElim v U ≤ isUnitGtElim v V :=
  atomBd fun i => (scalarInc _ (h i)).trans (scalarBd2 v V i)
/-- 将isUnitGtElim化为并 -/
theorem matEqInl (v:Matrix ρ κ R) (v':Matrix ρ κ' R) (U:κ ⊕ κ' → M.Sub Unit) :
    isUnitGtElim (Matrix.fromCols v v') U = isUnitGtElim v (fun i => U (.inl i)) ⊔ isUnitGtElim v' fun i => U (.inr i) := by
  refine le_antisymm (atomBd ?_) (sup_le (atomBd fun i => ?_) (atomBd fun i => ?_))
  · rintro (i | i)
    · exact (scalarBd2 v (fun i => U (.inl i)) i).trans le_sup_left
    · exact (scalarBd2 v' (fun i => U (.inr i)) i).trans le_sup_right
  · exact scalarBd2 (Matrix.fromCols v v') U (.inl i)
  · exact scalarBd2 (Matrix.fromCols v v') U (.inr i)
/-- 改写得U.colImage v≤U.pow ρ -/
theorem scalarBd (v:ρ → R) (U:M.Sub Unit):U.colImage v ≤ U.pow ρ := by
  have h := arMemLe (Matrix.of fun i (_:Unit) => v i) U
  rwa [nId] at h
/-- 逐点证属于isUnitGtElim的判据 -/
theorem vMemSm6 [DecidableEq ρ] {U:ρ → M.Sub Unit} {x:ρ → M.W} :
    x ∈ (isUnitGtElim (1:Matrix ρ ρ R) U).1 ↔ ∀ j, (fun _:Unit => x j) ∈ (U j).1 := by
  constructor
  · intro hx j
    have h:isUnitGtElim (1:Matrix ρ ρ R) U ≤ (U j).comap (mat76 R fun _ => j) := atomBd fun i y hy => by
      obtain ⟨w, hw, rfl⟩ := scalarImIff.1 hy
      rw [comapSmIff4]
      by_cases e:j = i
      · subst e
        simpa only [Matrix.one_apply_eq, one_smul] using hw
      · simp only [Matrix.one_apply_ne e, zero_smul]
        exact (U j).1.zero_mem
    exact comapSmIff4.1 (h hx)
  · intro h
    have e:x = ∑ i, fun j => (1:Matrix ρ ρ R) j i • x i := by
      funext j
      simp [Matrix.one_apply]
    rw [e]
    exact Submodule.sum_mem _ fun i _ => scalarBd2 1 U i (scalarImIff.2 ⟨x i, h i, rfl⟩)
/-- 由iffIff推得mat334 -/
theorem mat334 [DecidableEq ρ] (U:ρ → M.Sub Unit) (V:M.Sub Unit) :
    isUnitGtElim (1:Matrix ρ ρ R) U ⊓ V.pow ρ = isUnitGtElim 1 fun j => V ⊓ U j :=
  aEqB fun x => by
    simp only [iffIff, vMemSm6, evalSm3]
    exact ⟨fun h j => ⟨h.2 j, h.1 j⟩, fun h => ⟨fun j => (h j).2, fun j => (h j).1⟩⟩
omit [Fintype ρ] in
/-- 化简得ValFinty v -/
theorem matApply3 [DecidableEq ρ] {v:Matrix ρ κ ℤ} (h:GsReal v):ValFinty v := by
  classical
  choose c hc using h
  refine ⟨Matrix.of fun i j => if i = c j then 1 else 0, fun j j' => ?_⟩
  simp [Matrix.mul_apply, hc]
end PP
section Rel
variable {R:Type} [CommRing R] (M:MSys.{u} R) {ρ κ:Type} [Fintype ρ] [Fintype κ]
/-- 证rel对并次可加 -/
theorem relBd12 (A A' B:M.toSMS.Sub ρ):M.rel (A ⊔ A') B ≤ M.rel A B+M.rel A' B :=
  le_self_add.trans (M.relBd19 A A' B)
/-- 用和式控制M.rel -/
theorem relBd22 (v:Matrix ρ κ R) (U:κ → M.toSMS.Sub Unit) (B:M.toSMS.Sub ρ) :
    M.rel (isUnitGtElim v U) B ≤ ∑ i, M.rel ((U i).colImage fun j => v j i) B := by
  classical
  unfold isUnitGtElim
  induction (Finset.univ:Finset κ) using Finset.induction_on with
  | empty => simp [M.rel_eq_zero_of_le bot_le]
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (relBd12 M _ _ _).trans (add_le_add le_rfl ih)
/-- 将有限和化为M.rel (A n) (A 0) -/
theorem rangeEqRel {A:ℕ → M.toSMS.Sub ρ} (h:Monotone A) (n:ℕ) :
    ∑ k ∈ Finset.range n, M.rel (A (k+1)) (A k) = M.rel (A n) (A 0) := by
  induction n with
  | zero => rw [Finset.sum_range_zero, M.relEqZero2]
  | succ n ih =>
    have e:M.rel (A (n+1)) (A 0) = M.rel (A (n+1)) (A n)+M.rel (A n) (A 0) :=
      M.rel_add (h n.zero_le) (h n.le_succ)
    rw [Finset.sum_range_succ, ih, e, add_comm]
end Rel
section FMS
variable {K:Type} [Field K] {M:FMS.{0} K} {ρ:Type} [Fintype ρ]
/-- 把BinFm.piSp化为isUnitGtElim -/
theorem suppEqMat2 [DecidableEq ρ] (U:ρ → M.Sub Unit):BinFm.piSp U = isUnitGtElim (1:Matrix ρ ρ K) U := by
  have e:BinFm.piSp U = ⨅ j, (U j).comap (mat76 K fun _:Unit => j) := rfl
  rw [e]
  refine le_antisymm (fun x hx => vMemSm6.2 fun j => ?_) (le_iInf fun j x hx => ?_)
  · exact comapSmIff4.1 (iInf_le (fun j => (U j).comap (mat76 K fun _:Unit => j)) j hx)
  · exact comapSmIff4.2 (vMemSm6.1 hx j)
/-- 改写估计差的上界 -/
theorem subBd21 {A B:M.Sub ρ} (h:A ≤ B) (C:M.Sub ρ) :
    FMS.rank (B ⊔ C)-FMS.rank B ≤ FMS.rank (A ⊔ C)-FMS.rank A := by
  have h₁ := RLat.relBd C h
  rwa [RLat.relEqSub2, RLat.relEqSub2, sup_comm C, sup_comm C] at h₁
/-- 改写估计差的上界 -/
theorem scalarLeSub (v:ρ → K) {U U':M.Sub Unit} (h:U ≤ U') {B:M.Sub ρ} (hB:U.colImage v ≤ B) :
    FMS.rank (B ⊔ U'.colImage v)-FMS.rank B ≤ FMS.rank U'-FMS.rank U := by
  refine (subBd21 hB _).trans ?_
  rw [sup_eq_right.2 (scalarInc v h), ← FMS.relEqSub (scalarInc v h), ← FMS.relEqSub h]
  exact ENNReal.toReal_mono (FMS.relNe _ _) (M.toMSys.relBd5 _ _ _)
/-- 逐点，将FMS.rank展开为求和 -/
theorem matUnfold [DecidableEq ρ] (U:ρ → M.Sub Unit) :
    FMS.rank (M := M) (isUnitGtElim (1:Matrix ρ ρ K) U) = ∑ j, FMS.rank (U j) := by
  unfold isUnitGtElim
  induction (Finset.univ:Finset ρ) using Finset.induction_on with
  | empty => simp [FMS.rank_bot]
  | insert i s hi ih =>
    have hcol:FMS.rank (M := M) ((U i).colImage fun j => (1:Matrix ρ ρ K) j i) = FMS.rank (U i) := by
      have hs:mat76 K (fun _:Unit => i)*Matrix.of (fun j (_:Unit) => (1:Matrix ρ ρ K) j i) = 1 := by
        ext
        simp [matEqSubmat]
      have := FMS.rankMapKer (Matrix.of fun j (_:Unit) => (1:Matrix ρ ρ K) j i) (U i)
      rw [comapSmEqBot hs, inf_bot_eq, FMS.rank_bot, add_zero] at this
      exact this.symm
    have hkerAux:(s.sup fun k => (U k).colImage fun j => (1:Matrix ρ ρ K) j k) ≤
        (⊥ : M.Sub Unit).comap (mat76 K fun _ => i) := Finset.sup_le fun k hk y hy => by
      obtain ⟨w, -, rfl⟩ := scalarImIff.1 hy
      have e:i ≠ k := fun e => hi (e ▸ hk)
      refine comapSmIff4.2 (Sub.subIff3.2 ?_)
      funext
      simp [Matrix.one_apply_ne e]
    have hinf:((U i).colImage fun j => (1:Matrix ρ ρ K) j i) ⊓
        (s.sup fun k => (U k).colImage fun j => (1:Matrix ρ ρ K) j k) = ⊥ := bot_unique fun y hy => by
      obtain ⟨w, -, rfl⟩ := scalarImIff.1 hy.1
      have h₀ := congrFun (Sub.subIff3.1 (comapSmIff4.1 (hkerAux hy.2))) ()
      simp only [Matrix.one_apply_eq, one_smul, Pi.zero_apply] at h₀
      refine Sub.subIff3.2 ?_
      funext
      simp [h₀]
    have hmodAux := FMS.rankinf (M := M) ((U i).colImage fun j => (1:Matrix ρ ρ K) j i)
      (s.sup fun k => (U k).colImage fun j => (1:Matrix ρ ρ K) j k)
    rw [hinf, FMS.rank_bot, add_zero, hcol, ih] at hmodAux
    rw [Finset.sup_insert, Finset.sum_insert hi, hmodAux]
end FMS
end SupLeSupLeLeft
end APF
end
end

/- P.M87586 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace SupLeSupLeLeft
open SMS SMS.Sub
/-- 改写得∫ a,h a≤δ*g (c-δ) -/
theorem intLeMul3 {h g:ℝ → ℝ} (hh:Integrable h) (hg:Antitone g) (g0A: ∀ a, 0 ≤ g a)
    {c δ:ℝ} (hδ:0 ≤ δ) (h₁: ∀ a, a ≤ c → h a ≤ 0) (h₂: ∀ a, c < a → h a ≤ g (a-δ)-g a) :
    ∫ a, h a ≤ δ*g (c-δ) := by
  have hi: ∀ a b, IntervalIntegrable g volume a b := fun a b => hg.intervalIntegrable
  have hi': ∀ a b, IntervalIntegrable (fun t => g (t-δ)) volume a b := fun a b =>
    Antitone.intervalIntegrable fun s t hst => hg (sub_le_sub_right hst δ)
  have left: ∫ a in Set.Iic c, h a ≤ 0 := setIntegral_nonpos measurableSet_Iic h₁
  have right: ∫ a in Set.Ioi c, h a ≤ δ*g (c-δ) := by
    refine le_of_tendsto (intervalIntegral_tendsto_integral_Ioi c hh.integrableOn tendsto_id) ?_
    filter_upwards [eventually_ge_atTop c] with r hr
    have e₁: ∫ a in c..r, h a ≤ ∫ a in c..r, (g (a-δ)-g a) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hr hh.intervalIntegrable ((hi' c r).sub (hi c r))
        fun a ha => h₂ a ha.1
    rw [intervalIntegral.integral_sub (hi' c r) (hi c r), intervalIntegral.integral_comp_sub_right] at e₁
    have e₂ := intervalIntegral.integral_add_adjacent_intervals (hi (c-δ) c) (hi c r)
    have e₃ := intervalIntegral.integral_add_adjacent_intervals (hi (c-δ) (r-δ)) (hi (r-δ) r)
    have e₄:0 ≤ ∫ a in (r-δ)..r, g a := intervalIntegral.integral_nonneg (by linarith) fun a _ => g0A a
    have e₅: ∫ a in (c-δ)..c, g a ≤ ∫ _ in (c-δ)..c, g (c-δ) :=
      intervalIntegral.integral_mono_on (by linarith) (hi _ _) intervalIntegrable_const fun a ha => hg ha.1
    rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at e₅
    change ∫ a in c..r, h a ≤ _
    linarith
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := c) hh.integrableOn hh.integrableOn]
  linarith
variable {K:Type} [Field K] {M:FMS.{0} K} {ρ κ:Type} [Fintype ρ] [Fintype κ]
/-- 由isUnitGtElim构造sub19 -/
def sub19 (v:Matrix ρ κ ℤ) (y:κ → M.F) (β:κ → ℝ) (a:ℝ):M.Sub ρ :=
  isUnitGtElim (matZ K v) fun i => (y i).step (a-β i)
/-- 将stepCard化为差 -/
theorem step12 (v:Matrix ρ κ ℤ) (y:κ → M.F) (β:κ → ℝ) (a:ℝ) :
    stepCard v y β a = FMS.rank (sub19 v y β a)-if a < 0 then (Fintype.card ρ:ℝ) else 0 := by
  rw [stepCard, sms5, sub19]
/-- sub19 v y β反单调 -/
theorem antitone9 (v:Matrix ρ κ ℤ) (y:κ → M.F) (β:κ → ℝ):Antitone (sub19 v y β) :=
  fun _ _ h => iSupMonoLe _ fun i => (y i).anti (sub_le_sub_right h _)
/-- 用sub19控制colImage -/
theorem stepBd18 (v:Matrix ρ κ ℤ) (y:κ → M.F) (β:κ → ℝ) (a:ℝ) (i:κ) :
    ((y i).step (a-β i)).colImage (fun j => (v j i:K)) ≤ sub19 v y β a :=
  scalarBd2 (matZ K v) (fun i => (y i).step (a-β i)) i
/-- 分类得sh k≤g (c-δ) -/
theorem expLePow [DecidableEq ρ] (hm:M.mass = 1) {v:Matrix ρ κ ℤ} (hvAux:GsReal v) {y:κ → M.F}
    {β sh:κ → ℝ} (hsh: ∀ β', jd v y β + ∑ i, sh i*(β' i-β i) ≤ jd v y β') (k:κ) {g:ℝ → ℝ}
    (hg:Antitone g) (g0A: ∀ a, 0 ≤ g a) {c δ:ℝ} (hδ:0 < δ)
    (h₁: ∀ a, a ≤ c → ((y k).step (a-δ-β k)).colImage (fun j => (v j k:K)) ≤ sub19 v y β a)
    (h₂: ∀ a, c < a → FMS.rank (M := M) (sub19 v y β a ⊔ ((y k).step (a-δ-β k)).colImage fun j => (v j k:K)) -
      FMS.rank (sub19 v y β a) ≤ g (a-δ)-g a):sh k ≤ g (c-δ) := by
  classical
  set β' := Function.update β k (β k+δ) with hβ'
  have hsum: ∑ i, sh i*(β' i-β i) = sh k*δ := by
    rw [Finset.sum_eq_single k (fun i _ hi => by simp [hβ', hi]) (by simp)]
    simp [hβ']
  have hle: ∀ a, sub19 v y β' a ≤ sub19 v y β a ⊔ ((y k).step (a-δ-β k)).colImage fun j => (v j k:K) :=
    fun a => atomBd fun i => by
      by_cases hi:i = k
      · subst hi
        rw [show a-β' i = a-δ-β i by simp [hβ']; ring]
        exact le_sup_right
      · rw [show β' i = β i by simp [hβ', hi]]
        exact (stepBd18 v y β a i).trans le_sup_left
  have hint := intg2 hm hvAux y
  have key := intLeMul3 ((hint β').sub (hint β)) hg g0A hδ.le (c := c) (fun a ha => ?_) fun a ha => ?_
  · have h := hsh β'
    simp only [Pi.sub_apply] at key
    rw [integral_sub (hint β') (hint β)] at key
    rw [hsum, jd, jd] at h
    exact le_of_mul_le_mul_right (by linarith) hδ
  · have := FMS.powSucc ((hle a).trans (sup_le le_rfl (h₁ a ha)))
    simp only [Pi.sub_apply, step12]
    linarith
  · have := FMS.powSucc (hle a)
    have := h₂ a ha
    simp only [Pi.sub_apply, step12]
    linarith
/-- 要求MatInt含zero及succ -/
structure MatInt [DecidableEq ρ] {n:ℕ} (y:ρ → M.F) (b:ρ → ℝ) (v:Matrix ρ (Fin n) ℤ)
    (S:ℕ → M.Sub ρ):Prop where
  zero:S 0 = isUnitGtElim 1 fun j => (y j).step (b j)
  succ: ∀ i:Fin n, S (i+1) = S i ⊔ colImage (fun j => (v j i:K)) ⊤
  last:S n = ⊤
/-- 按左右分支定义elim74 -/
def elim74 (n:ℕ) (y:ρ → M.F) (ξ:ℝ≥0):ρ ⊕ Fin n → M.F := Sum.elim (fun j => ξ • y j) fun _ => 0
/-- 按左右分支定义rootA -/
def rootA (n:ℕ) (b:ρ → ℝ) (ξ ϑ:ℝ):ρ ⊕ Fin n → ℝ :=
  Sum.elim (fun j => -(ξ*b j)) fun i => -(ϑ*((i:ℕ)+1))
omit [Fintype ρ] [Fintype κ] in
/-- 构造GsReal所需见证 -/
theorem matCols2 [DecidableEq ρ] (v:Matrix ρ κ ℤ) :
    GsReal (Matrix.fromCols (1:Matrix ρ ρ ℤ) v) := fun j => ⟨.inl j, fun j' => by simp [Matrix.one_apply]⟩
omit [Fintype ρ] [Fintype κ] in
/-- 逐点证核对函数与j'相等 -/
theorem matE419 [DecidableEq ρ] (v:Matrix ρ κ ℤ) (j:ρ) :
    (fun j' => ((Matrix.fromCols (1:Matrix ρ ρ ℤ) v j' (.inl j):ℤ):K)) =
      fun j' => (1:Matrix ρ ρ K) j' j := by
  funext j'
  simp [Matrix.one_apply]
namespace MatInt
variable [DecidableEq ρ] {n:ℕ} {y:ρ → M.F} {b:ρ → ℝ} {v:Matrix ρ (Fin n) ℤ} {S:ℕ → M.Sub ρ}
  (h:MatInt y b v S) {ξ:ℝ≥0} (hξ:ξ ≠ 0) {ϑ:ℝ} (hValuePos_4:0 < ϑ)
include h
/-- 比较S在i和i+1处 -/
theorem addLePow9 (i:Fin n):S i ≤ S (i+1) := (h.succ i).symm ▸ le_sup_left
/-- 对k归纳得S i≤S k -/
theorem mono {i k:ℕ} (hik:i ≤ k) (hk:k ≤ n):S i ≤ S k := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (h.addLePow9 ⟨k, hk⟩)
/-- 用S (i+1)控制colImage -/
theorem scalarLeAdd (i:Fin n):colImage (fun j => (v j i:K)) ⊤ ≤ S (i+1) := (h.succ i).symm ▸ le_sup_right
/-- 将有限和化为Fintype.card ρ -/
theorem elimEqCard2 (hm:M.mass = 1) :
    ∑ k, Sum.elim (fun j => FMS.rank ((y j).step (b j)))
      (fun i:Fin n => FMS.rank (S (i+1))-FMS.rank (S i)) k = Fintype.card ρ := by
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Fin.sum_univ_eq_sum_range (fun i => FMS.rank (S (i+1))-FMS.rank (S i)),
    Finset.sum_range_sub (fun i => FMS.rank (S i)), h.zero, h.last, matUnfold, FMS.rankmass, hm]
  ring
include hξ hValuePos_4
/-- 归纳时用sub19控制S k -/
theorem matBd67 {k:ℕ} (hk:k ≤ n) {a:ℝ} (ha:a ≤ -(ϑ*k)) :
    S k ≤ sub19 (Matrix.fromCols 1 v) (elim74 n y ξ) (rootA n b ξ ϑ) a := by
  have hAevalIffEval:(0:ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  induction k with
  | zero =>
    rw [h.zero]
    refine atomBd fun j => le_trans ?_ (stepBd18 _ _ _ a (.inl j))
    rw [matE419]
    refine scalarInc _ ?_
    simp only [elim74, rootA, Sum.elim_inl, L2F.stepBd hξ]
    refine (y j).anti ?_
    rw [div_le_iff₀ hAevalIffEval]
    simp only [Nat.cast_zero, mul_zero, neg_zero] at ha
    linarith
  | succ k ih =>
    push_cast at ha
    rw [h.succ ⟨k, hk⟩]
    refine sup_le (ih (by omega) (by linarith)) (le_trans ?_ (stepBd18 _ _ _ a (.inr ⟨k, hk⟩)))
    refine scalarInc _ ?_
    simp only [elim74, rootA, Sum.elim_inr, L2F.stepEqBot]
    rw [ite_eq_left (by linarith)]
variable (hm:M.mass = 1) {sh:ρ ⊕ Fin n → ℝ}
  (hsh: ∀ β', jd (Matrix.fromCols 1 v) (elim74 n y ξ) (rootA n b ξ ϑ) + ∑ i, sh i*(β' i-rootA n b ξ ϑ i) ≤
    jd (Matrix.fromCols 1 v) (elim74 n y ξ) β')
include hm hsh
/-- 分类时用差控制sh (.inr i) -/
theorem inrLeAdd (i:Fin n):sh (.inr i) ≤ FMS.rank (S (i+1))-FMS.rank (S i) := by
  have hC:0 ≤ FMS.rank (S (i+1))-FMS.rank (S i) := sub_nonneg.2 (FMS.powSucc (h.addLePow9 i))
  set C := FMS.rank (S (i+1))-FMS.rank (S i) with hCdef
  set c:ℝ := -(ϑ*((i:ℕ)+1)) with hc
  have hg:Antitone fun a:ℝ => if a ≤ c then C else 0 := fun a a' haaAux => by
    by_cases h':a' ≤ c
    · simp [h', haaAux.trans h']
    · simp only [h', ite_false]
      split_ifs
      exacts [hC, le_rfl]
  have key := expLePow hm (matCols2 v) hsh (.inr i) hg (fun a => by split_ifs; exacts [hC, le_rfl])
    (c := c) hValuePos_4 (fun a ha => ?_) fun a ha => ?_
  · rwa [ite_eq_left (by linarith)] at key
  · exact (scalarInc _ le_top).trans ((h.scalarLeAdd i).trans (h.matBd67 hξ hValuePos_4 i.2 (by push_cast; exact ha)))
  · rw [ite_eq_right ha.not_ge, sub_zero]
    simp only [elim74, Sum.elim_inr, L2F.stepEqBot, show rootA n b ξ ϑ (.inr i) = c from rfl, sub_nonpos]
    split_ifs with ha'
    · refine (subBd21 (h.matBd67 hξ hValuePos_4 i.2.le (by linarith)) _).trans ?_
      rw [hCdef, h.succ i]
      exact le_rfl
    · rw [colImage, SMS.Sub.subEqBot2, sup_bot_eq, sub_self]
/-- 清分母时用秩控制sh (.inl j) -/
theorem inlLeStep (j:ρ):sh (.inl j) ≤ FMS.rank ((y j).step (b j-(ϑ*n+1)/ξ)) := by
  have hAevalIffEval:(ξ:ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hξ
  have hanti:Antitone fun a => (elim74 n y ξ (.inl j)).step (a-rootA n b ξ ϑ (.inl j)) :=
    fun _ _ haaAux => (elim74 n y ξ (.inl j)).anti (sub_le_sub_right haaAux _)
  have key := expLePow hm (matCols2 v) hsh (.inl j)
    (g := fun a => FMS.rank ((elim74 n y ξ (.inl j)).step (a-rootA n b ξ ϑ (.inl j))))
    (fun _ _ haaAux => FMS.powSucc (hanti haaAux)) (fun _ => FMS.valNonneg5 _) (c := -(ϑ*n)) one_pos
    (fun a ha => le_top.trans (h.last ▸ h.matBd67 hξ hValuePos_4 le_rfl ha))
    fun a _ => scalarLeSub _ (hanti (sub_le_self a zero_le_one)) (stepBd18 _ _ _ a _)
  simp only [elim74, rootA, Sum.elim_inl, L2F.stepBd hξ] at key
  convert key using 3
  field_simp
  ring
end MatInt
/-- 清分母核对Tendsto条件 -/
theorem tendstoGtStep10 (y:M.F) (b:ℝ) {c:ℝ} (hc:0 < c) :
    Tendsto (fun t:ℝ => FMS.rank (y.step (b-c/Real.exp t))) atTop (𝓝 (FMS.rank (y.step b))) := by
  have hanti:Antitone fun t:ℝ => y.step (b-c/Real.exp t) := fun s t hst =>
    y.anti (sub_le_sub_left (div_le_div_of_nonneg_left hc.le (Real.exp_pos s) (Real.exp_le_exp.2 hst)) b)
  have e: ⨅ t:ℝ, y.step (b-c/Real.exp t) = y.step b := by
    refine le_antisymm ?_ (le_iInf fun t => y.anti (sub_le_self b (by positivity)))
    rw [y.left b]
    refine le_iInf₂ fun a ha => iInf_le_of_le (Real.log (c/(b-a))) (le_of_eq ?_)
    have hab:0 < b-a := sub_pos.2 ha
    rw [Real.exp_log (by positivity)]
    congr 1
    field_simp
    ring
  exact e ▸ CRL.tendstoGtTop6 hanti
end SupLeSupLeLeft
end APF
end
end

/- P.M16723 -/
section
open Polynomial
open scoped BigOperators NNReal
noncomputable section
namespace APF.PPM.CeilOneCast
open BinFm FMS RMA APF.ResGeo APF.ResGeo.SubChooseEq
variable {K:Type} [Field K] {M:FMS.{0} K} (G:SASupp2 M)
/-- 将instMulIdCard展开为有限和 -/
theorem sum255 {J:Type} (s:Finset J) (a:J → K) (c:J → ℤ → K) :
    G.instMulIdCard (fun H => ∑ j ∈ s, a j*c j H) = ∑ j ∈ s, a j • G.instMulIdCard (c j) := G.fEqG fun i => by
  simp only [G.mul39, Finset.sum_mul, smul_mul_assoc, Finset.sum_smul, smul_smul]
/-- 改写证G.instMulIdCard为零 -/
theorem valEqZero438:G.instMulIdCard (fun _ => 0) = 0 := G.fEqG fun i => by rw [G.mul39, zero_smul, zero_mul]
/-- 比较intgGtNorm第1参数的影响 -/
theorem mulIffMulLe {c:ℤ → K} {s:Set ℤ} (h: ∀ H ∉ s, c H = 0):intgGtNorm (G.instMulIdCard c) ≤ intgGtNorm (G.degMinpoly s) := by
  rw [mulIff (G.mul67 s), SASupp2.degMinpoly, ← G.mul91]
  congr 1
  funext H
  by_cases hH:H ∈ s
  · simp [hH]
  · simp [h H hH]
/-- 由mulIffMulLe推得iciMem -/
theorem iciMem {c:ℤ → K} {i:ℤ} (h: ∀ H < i, c H = 0) (v:M.W):(G.instMulIdCard c).1 v ∈ analyticAtE (G.oneLeRk i) := by
  rw [G.iciE]
  exact mulIffMulLe G (fun H hH => h H (by simpa using hH)) ⟨fun _ => v, trivial, rfl⟩
/-- 由mulIffMulLe推得iioIdMem -/
theorem iioIdMem {c:ℤ → K} {i:ℤ} (h: ∀ H ≥ i, c H = 0) (v:M.W):(G.instMulIdCard c).1 v ∈ analyticAtE (G.valStrictBd2 i) := by
  rw [G.iioE]
  exact mulIffMulLe G (fun H hH => h H (by simpa using hH)) ⟨fun _ => v, trivial, rfl⟩
/-- 由degMinpoly推得linFunEq6 -/
theorem linFunEq6 {s:Set ℤ} {v:M.W} (hvAux:(G.degMinpoly s).1 v = v) {c c':ℤ → K} (h: ∀ H ∈ s, c H = c' H) :
    (G.instMulIdCard c).1 v = (G.instMulIdCard c').1 v := by
  have:G.instMulIdCard c*G.degMinpoly s = G.instMulIdCard c'*G.degMinpoly s := by
    rw [SASupp2.degMinpoly, ← G.mul91, ← G.mul91]
    congr 1
    funext H
    by_cases hH:H ∈ s
    · simp [hH, h H hH]
    · simp [hH]
  have := LinearMap.congr_fun (congrArg Subtype.val this) v
  change (G.instMulIdCard c).1 ((G.degMinpoly s).1 v) = (G.instMulIdCard c').1 ((G.degMinpoly s).1 v) at this
  rwa [hvAux] at this
/-- 逐点证stab2保持加法 -/
theorem add211 (b:ℤ) (n:ℕ) :
    stab2 K (-1) (b+1) (n+1) = stab2 K (-1) b n+stab2 K (-1) b (n+1) := by
  funext i
  simp only [stab2, Pi.add_apply]
  rw [← Int.cast_add, ← Ring.choose_succ_succ, add_assoc]
/-- 用oneAckMem推出AntiH -/
theorem antiSucc {P:ℤ → M.Sub Unit} (anti:Antitone P)
    (h: ∀ n, AntiH P n (G.instMulIdCard (stab2 K (-1) (-1) n))) (R n:ℕ):AntiH P n (G.instMulIdCard (stab2 K (-1) R n)) := by
  induction R generalizing n with
  | zero => exact oneAckMem G anti h n
  | succ R ih =>
    cases n with
    | zero => rw [stabEqOne, G.one22]; exact AntiH.ackMem
    | succ n =>
      rw [Nat.cast_succ, add211, G.add109]
      exact ((ih n).mono anti n.le_succ).add (ih (n+1))
/-- 取值为G.valA2.shift (-(1/2)) -/
def mvP3:M.F := G.valA2.shift (-(1/2))
/-- 取natAbs2为G.w'.shift (1/2) -/
def natAbs2:M.F := G.w'.shift (1/2)
/-- 把阶梯值化为G.oneLeRk -/
theorem mvP53 (a:ℝ):(mvP3 G).step a = G.oneLeRk ⌈a⌉ := by
  rw [mvP3, L2F.natAbsEqStep, G.valEqSub]
  congr 2
  ring
/-- 将阶梯值写作G.valStrictBd2值 -/
theorem natAbsEqSub (a:ℝ):(natAbs2 G).step a = G.valStrictBd2 (1 - ⌈a⌉) := by
  rw [natAbs2, L2F.natAbsEqStep, G.stepEqSub, show a-1/2-1/2 = a-1 by ring, Int.ceil_sub_one, neg_sub]
/-- 改写证环化简证和为零 -/
theorem mvPEqZero20:(mvP3 G).mom1+(natAbs2 G).mom1 = 0 := by
  rw [mvP3, natAbs2, L2F.natAbsEqAdd, L2F.natAbsEqAdd, G.val9.eNNRealLeBall]
  ring
/-- 整数运算验证IsCompl -/
theorem isComplMvP (R:ℕ) (m:ℤ):IsCompl ((roundedTruncation R (mvP3 G)).step m) ((roundedTruncation R (natAbs2 G)).step (1-m)) := by
  rw [show 1-(m:ℝ) = (1-m:ℤ) by push_cast; rfl, step15, step15]
  rcases le_or_gt m (-R) with h | h
  · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact isCompl_top_bot
  rcases le_or_gt m R with h' | h'
  · rw [ite_eq_right h.not_ge, ite_eq_left h', ite_eq_right (by omega), ite_eq_left (by omega), mvP53, natAbsEqSub,
      Int.ceil_intCast, Int.ceil_intCast, sub_sub_cancel]
    exact G.isComplMap m
  · rw [ite_eq_right h.not_ge, ite_eq_right h'.not_ge, ite_eq_left (by omega)]
    exact isCompl_bot_top
/-- 组合ComplIsRev数据得到lab -/
def lab (b:M.F) (R:ℕ):ComplIsRev M :=
  ⟨roundedTruncation R (mvP3 G), roundedTruncation R (natAbs2 G), roundedTruncation R b, R, rangeStep _ _, rangeStep _ _, rangeStep _ _,
    isComplMvP G R⟩
/-- 分类时用sections控制mvPS2 -/
theorem finActLe (T:ComplIsRev M) (e:ℕ):mvPS2 T.A T.A' T.P e T.R ≤ T.valLePow3.sections e := by
  intro f hf
  obtain ⟨h₀, h₁⟩ := subIff18.1 hf
  refine FMS.iffInfLeFin.2 fun v => ?_
  fin_cases v
  · refine ⟨f, (iffEquiv _ _).2 fun j => (h₀ j).1, ?_⟩
    change arAct M.W (symMat 1 e) f = f
    rw [matEqOne3, arEqEval]
  · refine ⟨fun j => f j.rev, (iffEquiv _ _).2 fun j => ?_, funext fun i => ?_⟩
    · have := (h₀ j.rev).2
      rwa [show e-1-j.rev = j by rw [Fin.val_rev]; omega] at this
    · exact (ComplIsRev.arEqRev e _ i).trans (by rw [Fin.rev_rev])
  · refine ⟨arAct M.W (aevalId6L K e) f, (iffEquiv _ _).2 fun j => ?_, ?_⟩
    · have := h₁ j
      rwa [ComplIsRev.P, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this
    · change arAct M.W (symMat (ComplIsRev.rangeBd K 2) e) _ = f
      rw [arAct4, mul_eq_one_comm.1 (ComplIsRev.evalEqOne2 e), arEqEval]
/-- 按条件分段定义mNePoly -/
def mNePoly (K:Type) [Field K] (R m:ℕ) (H:ℤ):K[X] :=
  if H ∈ Set.Icc (-R:ℤ) R then (X-C 1)^m*X^(R-H).toNat else 0
variable {R m:ℕ} {H:ℤ}
/-- 将mNePoly化为积 -/
theorem toNat4 (h:H ∈ Set.Icc (-R:ℤ) R):mNePoly K R m H = (X-C 1)^m*X^(R-H).toNat := ite_eq_left h
/-- 分类得(mNePoly K R m H).coeff i=0 -/
theorem coeffEqZero49 {i:ℕ} (h:H < R-i):(mNePoly K R m H).coeff i = 0 := by
  rw [mNePoly]
  split_ifs with hH
  · rw [coeff_mul_X_pow', ite_eq_right (by omega)]
  · rfl
/-- 分类得(mNePoly K R m H).coeff i=0 -/
theorem coeffEqZero52 {i:ℕ} (h:(R+m:ℤ)-i < H):(mNePoly K R m H).coeff i = 0 := by
  rw [mNePoly]
  split_ifs with hH
  · refine coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt ?_)
    rw [natDegree_pow, natDegree_X_sub_C, natDegree_X_pow]
    have := hH.2
    omega
  · rfl
/-- 分类时用2*R+m+1:ℕ控制次数 -/
theorem degLtAdd3:(mNePoly K R m H).degree < (2*R+m+1:ℕ) := by
  refine (degree_lt_iff_coeff_zero _ _).2 fun i hi => ?_
  by_cases hH:H ∈ Set.Icc (-R:ℤ) R
  · exact coeffEqZero52 (by have := hH.1; omega)
  · rw [mNePoly, ite_eq_right hH, coeff_zero]
/-- 核对系数与分段式相等 -/
theorem taylorEqSub2 (h:H ∈ Set.Icc (-R:ℤ) R) (j:ℕ):(taylor 1 (mNePoly K R m H)).coeff j =
    if m ≤ j then stab2 K (-1) R (j-m) H else 0 := by
  rw [toNat4 h, taylor_mul, taylor_pow, map_sub, taylor_X, taylor_C, add_sub_cancel_right, taylor_X_pow,
    coeff_X_pow_mul', C_1, coeff_X_add_one_pow, stab2,
    show -1*H+R = ((R-H).toNat:ℕ) by have := h.2; omega, Ring.choose_natCast, Int.cast_natCast]
/-- 整数运算，把求值化为积 -/
theorem evalEqRange (h:H ∈ Set.Icc (-R:ℤ) R) {t:K} (ht:t ≠ 0) :
    (mNePoly K R m H).eval t = (t-1)^m*t^R*t⁻¹^H := by
  rw [toNat4 h, eval_mul, eval_pow, eval_pow, eval_sub, eval_X, eval_C, mul_assoc, ← zpow_natCast t (R-H).toNat,
    Int.toNat_of_nonneg (by have := h.2; omega), zpow_sub₀ ht, zpow_natCast, inv_zpow, div_eq_mul_inv]
variable (R m) in
/-- 定义freeLePow -/
def freeLePow (v:M.W) (i:Fin (2*R+m+1)):M.W := (G.instMulIdCard fun H => (mNePoly K R m H).coeff i).1 v
/-- 由coeff55推得coeff193 -/
theorem coeff193 (v:M.W) (T:K[X] →ₗ[K] K[X]) (r:ℕ) :
    ∑ i:Fin (2*R+m+1), (T (X^(i:ℕ))).coeff r • freeLePow G R m v i =
      (G.instMulIdCard fun H => (T (mNePoly K R m H)).coeff r).1 v := by
  simp only [← sm28.coeff55 T degLtAdd3 r]
  rw [sum255]
  simp [freeLePow]
variable {b:M.F} {v:M.W}
/-- 分类证freeLePow G R m v属于mvPS2 -/
theorem equivIffMem (low: ∀ n, AntiH (fun l:ℤ => b.step l) n (G.instMulIdCard (stab2 K (-1) (-1) n)))
    (hvAux:(G.degMinpoly (Set.Icc (-R:ℤ) R)).1 v = v) (hb:v ∈ analyticAtE (b.step (R-m:ℤ))) :
    freeLePow G R m v ∈ (mvPS2 (lab G b R).A (lab G b R).A' (lab G b R).P (2*R+m+1) R).1 := by
  refine subIff18.2 ⟨fun i => ⟨?_, ?_⟩, fun j => ?_⟩
  · refine hALe ?_ (iciMem G (i := R-(i:ℕ)) (fun H => coeffEqZero49) v)
    have := stepLeZ (R := R) (mvP3 G) (m := R-(i:ℕ)) (by omega)
    rwa [mvP53, Int.ceil_intCast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this
  · refine hALe ?_ (iioIdMem G (i := 1-(R-(2*R+m+1-1-i:ℕ)))
      (fun H hH => coeffEqZero52 (by have := i.2; omega)) v)
    have := stepLeZ (R := R) (natAbs2 G) (m := R-(2*R+m+1-1-i:ℕ)) (by omega)
    rwa [natAbsEqSub, Int.ceil_intCast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this
  · have add11 := coeff193 G (R := R) (m := m) v (taylor 1) j
    simp only [taylor_X_pow, C_1, coeff_X_add_one_pow] at add11
    rw [co, add11, linFunEq6 G hvAux fun H hH => taylorEqSub2 hH j]
    refine hALe (stepLeZ b (by omega)) ?_
    split_ifs with hj
    · have anti:Antitone fun l:ℤ => b.step l := fun _ _ h => b.anti (Int.cast_le.2 h)
      have := antiSucc G anti low R (j-m) (R-m) ⟨fun _ => v, hb, rfl⟩
      rwa [show (R-m-(j-m:ℕ):ℤ) = R-j by omega] at this
    · rw [valEqZero438]
      exact zero_mem _
/-- 将arAct化为数乘 -/
theorem surjInvE (hvAux:(G.degMinpoly (Set.Icc (-R:ℤ) R)).1 v = v) {t:K} (ht:t ≠ 0) :
    arAct M.W (monomialRow (t, 1) _) (freeLePow G R m v) () = ((t-1)^m*t^R) • (G.instMulIdCard fun H => t⁻¹^H).1 v := by
  have := coeff193 G (R := R) (m := m) v (taylor t) 0
  simp only [taylor_coeff_zero, eval_pow, eval_X] at this
  simp only [arEqSum, monomialRow, one_pow, mul_one]
  rw [this, linFunEq6 G hvAux (c' := ((t-1)^m*t^R) • fun H => t⁻¹^H) fun H hH => evalEqRange hH ht,
    G.smulMulEq]
  rfl
/-- 由degNeEval推得powLab -/
theorem powLab [Infinite K] (low: ∀ n, AntiH (fun l:ℤ => b.step l) n (G.instMulIdCard (stab2 K (-1) (-1) n)))
    (hvAux:(G.degMinpoly (Set.Icc (-R:ℤ) R)).1 v = v) {l:ℤ} (hl:l ≤ R) (hb:v ∈ analyticAtE (b.step l)) {t:K} (h₀:t ≠ 0)
    (h₁:t ≠ 1):(G.instMulIdCard fun H => t⁻¹^H).1 v ∈ analyticAtE (((lab G b R).valLePow3.saturatedFil.fiber (t, 1)).step l) := by
  obtain ⟨m, rfl⟩: ∃ m:ℕ, l = R-m := ⟨(R-l).toNat, by omega⟩
  have off:(lab G b R).valLePow3.saMvP (t, 1) := by
    refine ⟨by simp, fun v => ?_⟩
    fin_cases v <;> simp [Data.degNeEval, ComplIsRev.valLePow3, ComplIsRev.rangeBd, h₀, ← sub_eq_add_neg, sub_eq_zero, h₁]
  have idx:(lab G b R).valLePow3.sectionAt (R-m:ℤ) = 2*R+m+1 := by
    rw [Data.sectionAt, ComplIsRev.mul350, Int.ceil_intCast, show (lab G b R).R = R from rfl]
    omega
  have unit:(t-1)^m*t^R ≠ 0 := mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 h₁)) (pow_ne_zero _ h₀)
  rw [Data.stepVarEq _ off, Data.stepEqComapNe _ off, idx, ← Submodule.smul_mem_iff _ unit, ← surjInvE G hvAux h₀]
  exact ⟨_, finActLe (lab G b R) _ (equivIffMem G low hvAux hb), rfl⟩
end APF.PPM.CeilOneCast
end
end

/- P.M08473 -/
section
noncomputable section
namespace APF.PPM.WCP.FinsuppWt
open MvPolynomial
variable {p:ℕ} [Fact p.Prime] {ι:Type} {dep natural37:ι → ℕ} {K:Type} [Field K]
/-- 以(l为首项构造numEqOne -/
def numEqOne (h0: ∀ l, 1 ≤ dep l) (l:ι):inrE dep := ⟨(l, 0), h0 l⟩
/-- 清分母，把idlEqP化为权重 -/
theorem depFinsupp (h0: ∀ l, 1 ≤ dep l) (a:ι →₀ ℕ) :
    idlEqP p 1 (up (numEqOne h0) (fun l => p^(dep l-1)) a) =
      (Finsupp.weight (1:ι → ℕ) a:ℕ) := by
  have hp:(p:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out:p.Prime).ne_zero
  refine (finsupp9 (w := 1) (fun l => ?_) a).trans ?_
  · have hd:(p:ℝ)^dep l = (p:ℝ)^(dep l-1)*p := by rw [← pow_succ, Nat.sub_add_cancel (h0 l)]
    simp only [Pi.one_apply, one_mul, natBd, numEqOne, Nat.cast_pow]
    rw [hd, zero_add, pow_one]
    field_simp
  · simp [Finsupp.weight_apply, Finsupp.sum]
omit [Fact p.Prime] in
/-- 按定义，把系数化为X v -/
theorem aevalIdEqZero {A:Type} [CommRing A] (v:inrE dep):(aevalId p dep A v.1.1).coeff v.1.2 = X v := by
  simp only [aevalId, WittVector.coeff_mk, v.2, dite_true]
  rfl
variable {h: ∀ l, natural37 l ≤ dep l} {φ:psIdl K natural37 →ₐ[K] psIdl K dep}
end APF.PPM.WCP.FinsuppWt
end
end

/- Q.M63624 -/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal
variable {p:ℕ} [Fact p.Prime] {n:ℕ} {k:Type*} [Field k]
namespace SumHbd
/-- 将WittVector.map化为映射 -/
theorem wittVec103 {A B C:Type*} [CommRing A] [CommRing B] [CommRing C] (f:B →+* C) (g:A →+* B)
    (x:WittVector p A):WittVector.map f (WittVector.map g x) = WittVector.map (f.comp g) x := by
  ext j; simp
/-- 用外延性得WittVector.map f x=x -/
theorem wittEqX {A:Type*} [CommRing A] (f:A →+* A) (hf: ∀ x, f x = x) (x:WittVector p A) :
    WittVector.map f x = x := by
  ext j; simp [hf]
/-- 逐点得(shift p k i P).coeff 0=P -/
theorem shiftEqP (i:Fin n) (P:MvPolynomial (V n) k):(shift p k i P).coeff 0 = P := by
  let φ:(MvPolynomial (V n) k)[X] →ₐ[k] MvPolynomial (V n) k :=
    (Polynomial.aeval (0:MvPolynomial (V n) k)).restrictScalars k
  have h := sfE φ (fun i' => WittVector.map Polynomial.C (aevalId p k i') +
    if i' = i then WittVector.teichmuller p Polynomial.X else 0) P
  have e:(fun i' => WittVector.map (φ:_ →+* _) (WittVector.map Polynomial.C (aevalId p k i') +
      if i' = i then WittVector.teichmuller p Polynomial.X else 0)) = aevalId p k := by
    funext i'
    rw [map_add, wittVec103, wittEqX]
    · split_ifs <;> simp [φ, WittVector.map_teichmuller]
    · intro x; simp [φ]
  rw [e, depEqQ] at h
  rw [Polynomial.coeff_zero_eq_eval_zero]
  refine Eq.trans ?_ h
  simp only [φ, AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval]; rfl
end SumHbd
/-- 将constantCoeff值化为ev k z P -/
theorem constCoeff3 (z:Fin n → WittVector p k) (P:MvPolynomial (V n) k) :
    constantCoeff (trans z P) = ev k z P := by
  let ψ:MvPolynomial (V n) k →ₐ[k] k := MvPolynomial.aeval (R := k) (fun _:V n => (0:k))
  have h := sfE ψ (fun i => coeffEqSupp p k _ (z i)+aevalId p k i) P
  have e:(fun i => WittVector.map (ψ:MvPolynomial (V n) k →+* k)
      (coeffEqSupp p k _ (z i)+aevalId p k i)) = z := by
    funext i
    rw [map_add, wittVec40]
    have:WittVector.map (ψ:MvPolynomial (V n) k →+* k) (aevalId p k i) = 0 := by
      ext j; simp [aevalId, ψ]
    rw [this, add_zero]
    exact SumHbd.wittEqX _ (fun x => rfl) _
  rw [e] at h
  rw [← h, trans]
  simp [ψ]
/-- 用congrArg推出TopConst -/
theorem shiftGt4 (z:Fin n → WittVector p k):TopConst (fun i => shift p k i) (trans z) := by
  intro i P a
  have key:Polynomial.mapAlgHom (trans z) (shift p k i P) = shift p k i (trans z P) := by
    conv_lhs => rw [shift, sfE]
    conv_rhs => rw [trans, sfE]
    refine congrArg (fun z => ev k z P) ?_
    funext i'
    have h1:WittVector.map ((Polynomial.mapAlgHom (trans z):_ →ₐ[k] _):_ →+* _)
        (WittVector.map Polynomial.C (aevalId p k i')) =
        WittVector.map Polynomial.C (coeffEqSupp p k _ (z i')+aevalId p k i') := by
      rw [SumHbd.wittVec103, ← wittEqEval2 (k := k) (fun i => coeffEqSupp p k _ (z i)+aevalId p k i) i',
        SumHbd.wittVec103]
      exact congrArg (fun f => WittVector.map f _) (RingHom.ext fun x => by simp; rfl)
    have h2:WittVector.map ((shift p k i:_ →ₐ[k] _):_ →+* _) (aevalId p k i') =
        WittVector.map Polynomial.C (aevalId p k i') +
          if i' = i then WittVector.teichmuller p Polynomial.X else 0 := by
      rw [shift, wittEqEval2]
    have h3:WittVector.map Polynomial.C (coeffEqSupp p k (MvPolynomial (V n) k) (z i')) =
        coeffEqSupp p k (MvPolynomial (V n) k)[X] (z i') := by
      rw [coeffEqSupp, coeffEqSupp, SumHbd.wittVec103]; congr 1
    rw [map_add, map_add, h1, wittVec40, h2, map_add, h3]
    split_ifs
    · rw [WittVector.map_teichmuller]; simp; ring
    · simp
  have := congrArg (fun G => G.coeff a) key
  simpa [Polynomial.coeff_map] using this
/-- 构造ConstSaturation所需见证 -/
theorem suppToSubr (z:Fin n → WittVector p k):ConstSaturation wittVec52 (trans z) := by
  rintro ⟨i, j⟩
  let A := (supported k {u:V n | wittVec52 u < wittVec52 ((i, j):V n)}).toSubring
  have hlt: ∀ l < j, wittVec52 ((i, l):V n) < wittVec52 ((i, j):V n) := by
    intro l hl; have := i.isLt; simp only [wittVec52]; nlinarith
  have hc: ∀ l, (coeffEqSupp p k (MvPolynomial (V n) k) (z i)).coeff l ∈ A := fun l => by
    simp only [coeffEqSupp, WittVector.map_coeff]; exact Subalgebra.algebraMap_mem _ _
  have hu: ∀ l < j, (aevalId p k i).coeff l ∈ A := fun l hl => by
    simp only [aevalId, WittVector.coeff_mk]; exact (X_mem_supported).2 (hlt l hl)
  have hcar := coeffA A j (fun l _ => hc l) hu
  have e:trans z (X ((i, j):V n)) = (coeffEqSupp p k _ (z i)+aevalId p k i).coeff j := by
    simp [trans, depEqCoeff]
  rw [e]
  have hX:(aevalId p k i).coeff j = X (i, j) := by simp [aevalId]
  have e2:(coeffEqSupp p k _ (z i)+aevalId p k i).coeff j-X (i, j) =
      ((coeffEqSupp p k _ (z i)+aevalId p k i).coeff j-(coeffEqSupp p k _ (z i)).coeff j-(aevalId p k i).coeff j) +
        (coeffEqSupp p k _ (z i)).coeff j := by rw [hX]; ring
  rw [e2]; exact A.add_mem hcar (hc j)
namespace SumHbd
/-- 把平移化为维特映射 -/
theorem shiftEqVec (i:Fin n) (v:V n):shift p k i (X v) =
    (WittVector.map Polynomial.C (aevalId p k v.1) +
      if v.1 = i then WittVector.teichmuller p Polynomial.X else 0).coeff v.2 := by
  simp [shift, depEqCoeff]
/-- 把维特映射化为Polynomial.C -/
theorem wittEqPoly (i:Fin n) (j:ℕ) :
    (WittVector.map Polynomial.C (aevalId p k i)).coeff j = Polynomial.C (X (i, j)) := by
  simp [aevalId]
/-- 限定系数中出现的变量 -/
theorem wittSupported (s:Set (V n)) (l a:ℕ) :
    ((WittVector.teichmuller p (Polynomial.X:(MvPolynomial (V n) k)[X])).coeff l).coeff a ∈
      supported k s := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [WittVector.teichmuller_coeff_zero, Polynomial.coeff_X]
    split_ifs
    exacts [Subalgebra.one_mem _, Subalgebra.zero_mem _]
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hl]; simp
/-- 限定系数中出现的变量 -/
theorem valEqZero7 (i:Fin n) (v:V n) (a:ℕ) :
    (shift p k i (X v)).coeff a ∈ supported k {u | wittVec52 u ≤ wittVec52 v} := by
  obtain ⟨i', j⟩ := v
  rw [shiftEqVec]
  by_cases h:i' = i
  · subst h
    simp only [ite_true]
    let s:Set (V n) := {u | wittVec52 u < wittVec52 ((i', j):V n)}
    let B := Polynomial.liftsRing ((supported k s).toSubring.subtype)
    have hBotE: ∀ G:(MvPolynomial (V n) k)[X], (∀ a, G.coeff a ∈ supported k s) → G ∈ B := by
      intro G hG
      rw [← Polynomial.lifts_iff_liftsRing, Polynomial.lifts_iff_coeff_lifts]
      intro a; exact ⟨⟨_, hG a⟩, rfl⟩
    have hCoeffEqBy_16: ∀ G ∈ B, ∀ a, G.coeff a ∈ supported k s := by
      intro G hG a
      rw [← Polynomial.lifts_iff_liftsRing, Polynomial.lifts_iff_coeff_lifts] at hG
      obtain ⟨⟨x, hx⟩, e⟩ := hG a
      rw [← e]; exact hx
    have hlt: ∀ l < j, wittVec52 ((i', l):V n) < wittVec52 ((i', j):V n) := by
      intro l hl; have := i'.isLt; simp only [wittVec52]; nlinarith
    have ha: ∀ l < j, (WittVector.map Polynomial.C (aevalId p k i')).coeff l ∈ B := by
      intro l hl; apply hBotE; intro a
      rw [wittEqPoly, Polynomial.coeff_C]
      split_ifs
      exacts [(X_mem_supported).2 (hlt l hl), Subalgebra.zero_mem _]
    have hb: ∀ l < j, (WittVector.teichmuller p (Polynomial.X:(MvPolynomial (V n) k)[X])).coeff l ∈ B :=
      fun l _ => hBotE _ fun a => wittSupported s l a
    have hcar := hCoeffEqBy_16 _ (coeffA B j ha hb) a
    have hmono:supported k s ≤ supported k {u | wittVec52 u ≤ wittVec52 ((i', j):V n)} :=
      supported_mono fun u (hu:wittVec52 u < _) => show wittVec52 u ≤ _ from le_of_lt hu
    set x := WittVector.map Polynomial.C (aevalId p k i')
    set y := WittVector.teichmuller p (Polynomial.X:(MvPolynomial (V n) k)[X])
    have e:(x+y).coeff j = ((x+y).coeff j-x.coeff j-y.coeff j)+x.coeff j+y.coeff j := by
      ring
    rw [e, Polynomial.coeff_add, Polynomial.coeff_add]
    refine Subalgebra.add_mem _ (Subalgebra.add_mem _ (hmono (by simpa using hcar)) ?_)
      (wittSupported _ j a)
    rw [wittEqPoly, Polynomial.coeff_C]
    split_ifs
    exacts [(X_mem_supported).2 (show wittVec52 _ ≤ wittVec52 _ from le_rfl), Subalgebra.zero_mem _]
  · simp only [h, ite_false, add_zero, wittEqPoly, Polynomial.coeff_C]
    split_ifs
    exacts [(X_mem_supported).2 (show wittVec52 _ ≤ wittVec52 _ from le_rfl), Subalgebra.zero_mem _]
end SumHbd
namespace SumHbd
/-- 由x和carrier构造mvP451 -/
def mvP451 (σ:Type*) (w:σ → ℕ):MulSubgroups (MvPolynomial σ k)[X] where
  F x := { carrier := {G | ∀ a, ∀ c ∈ (G.coeff a).support, ((Finsupp.weight w c+a:ℕ):ℤ) = x}
           zero_mem' := fun a c hc => by simp at hc, add_mem' := fun {G H} hG hH a c hc => by
             classical
             rw [Polynomial.coeff_add] at hc
             rcases Finset.mem_union.mp (support_add hc) with h | h
             exacts [hG a c h, hH a c h]
           neg_mem' := fun {G} hG a c hc => hG a c (by simpa using hc) }
  one := by
    intro a c hc
    rw [Polynomial.coeff_one] at hc
    split_ifs at hc with h
    · subst h; rw [← C_1] at hc; rw [WtEqZero.aEqZero4 hc]; simp
    · simp at hc
  mul := by
    intro x y G H hG hH a c hc
    classical
    rw [Polynomial.coeff_mul] at hc
    obtain ⟨⟨b, d⟩, hbdAux, hc'⟩ := Finset.mem_biUnion.mp (support_sum hc)
    obtain ⟨c1, h1, c2, h2, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hc')
    have hbd':b+d = a := by simpa using hbdAux
    have e1 := hG b c1 h1
    have e2 := hH d c2 h2
    rw [← e1, ← e2, map_add, ← hbd']; push_cast; ring
/-- 按定义证属于F的判据 -/
theorem mvPIffCoeff2 {σ:Type*} {w:σ → ℕ} {x:ℤ} {G:(MvPolynomial σ k)[X]} :
    G ∈ (mvP451 σ w).F x ↔ ∀ a, ∀ c ∈ (G.coeff a).support, ((Finsupp.weight w c+a:ℕ):ℤ) = x :=
  Iff.rfl
/-- 分类，将和写作dep15值 -/
theorem hom (i:Fin n) (v:V n) (a:ℕ) :
    ∀ c ∈ ((shift p k i (X v)).coeff a).support, Finsupp.weight (dep15 p) c+a = dep15 p v := by
  let Φ := mvP451 (k := k) (V n) (dep15 p)
  have hx:AnalyticAtH Φ 1 v.2 (WittVector.map Polynomial.C (aevalId p k v.1)) := by
    intro j _
    rw [wittEqPoly, mvPIffCoeff2]
    intro a c hc
    rw [Polynomial.coeff_C] at hc
    split_ifs at hc with h
    · subst h; rw [WtEqZero.aEqFinsupp hc, WtEqZero.finsupp10]; simp [dep15]
    · simp at hc
  have hy:AnalyticAtH Φ 1 v.2 (if v.1 = i then WittVector.teichmuller p
      (Polynomial.X:(MvPolynomial (V n) k)[X]) else 0) := by
    split_ifs
    · apply AnalyticAtH.lamVec
      rw [mvPIffCoeff2]
      intro a c hc
      rw [Polynomial.coeff_X] at hc
      split_ifs at hc with h
      · subst h; rw [← C_1] at hc; rw [WtEqZero.aEqZero4 hc]; simp
      · simp at hc
    · exact AnalyticAtH.aevalIff
  have := (hx.add hy) v.2 le_rfl
  rw [← shiftEqVec, mvPIffCoeff2] at this
  intro c hc
  have h := this a c hc
  simp only [one_mul] at h
  exact_mod_cast h
/-- 用和定义evalEqPoly -/
def evalEqPoly (i:Fin n):Derivation k (MvPolynomial (V n) k) (MvPolynomial (V n) k) where
  toFun P := (shift p k i P).coeff 1
  map_add' P Q := by simp
  map_smul' c P := by simp
  map_one_eq_zero' := by simp [Polynomial.coeff_one]
  leibniz' P Q := by
    show (shift p k i (P*Q)).coeff 1 = P • (shift p k i Q).coeff 1+Q • (shift p k i P).coeff 1
    rw [map_mul, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp [shiftEqP, smul_eq_mul]
    ring
/-- 按定义，把evalEqPoly化为系数 -/
theorem shiftCoeff (i:Fin n) (P:MvPolynomial (V n) k) :
    evalEqPoly (p := p) i P = (shift p k i P).coeff 1 := rfl
end SumHbd
/-- 构造LocSm2所需见证 -/
theorem dep37 [CharP k p] [PerfectRing k p] :
    LocSm2 (dep15 p) (wittVec52 (n := n)) (fun i => shift p k i) where
  hValuePos_10 v := pow_pos (Fact.out:p.Prime).pos _
  iEqJ := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    change a*n+i = b*n+j at h
    have hi := i.isLt; have hj := j.isLt
    have h1:a = b := by
      have:(a*n+i)/n = (b*n+j)/n := congrArg (· / n) h
      rwa [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, zero_add,
        Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, zero_add] at this
    subst h1
    have:(i:ℕ) = j := by omega
    exact Prod.ext (Fin.ext this) rfl
  zero i P := SumHbd.shiftEqP i P
  hom i v a := SumHbd.hom i v a
  supp i v a := SumHbd.valEqZero7 i v a
  ker F hF := by
    by_contra hallAux
    push Not at hallAux
    apply notIrr (p := p) _ hF
    rintro ⟨i, j⟩
    refine pderivEqZero7 i (SumHbd.evalEqPoly (p := p) i) ?_ ?_ ?_ (hallAux i) j
    · intro v hvAux
      rw [SumHbd.shiftCoeff, SumHbd.shiftEqVec]
      simp [hvAux]
    · rw [SumHbd.shiftCoeff, SumHbd.shiftEqVec]
      simp [WittVector.add_coeff_zero]
    · intro j hj
      have h := rangeEqZero2 (aevalId p k i) j hj
      refine Eq.trans ?_ h
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [SumHbd.shiftCoeff, SumHbd.shiftEqVec]
      simp [aevalId]
end WVD
end
end

/- Q.M62093 -/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal
namespace LeNeZeroRenameEq
/-- 选取多元式控制总次 -/
theorem renameEqDeg {p n D:ℕ} (hp:D < p) {k:Type*} [Field k] {H:MvPolynomial (V n) k}
    (hH:PolyH (dep15 p) D H): ∃ H₀:MvPolynomial (Fin n) k,
      rename (fun i => ((i, 0):V n)) H₀ = H ∧ H₀.totalDegree ≤ D := by
  have hinj:Function.Injective (fun i:Fin n => ((i, 0):V n)) := fun a b h => by simpa using h
  obtain ⟨H₀, rfl⟩ := exists_rename_eq_of_vars_subset_range H _ hinj (by
    intro v hvAux
    obtain ⟨a, ha, hva⟩ := (mem_vars_iff_mem_support v).1 hvAux
    have h1 := (Finsupp.le_weight_of_ne_zero' (dep15 p) (Finsupp.mem_support_iff.1 hva)).trans (hH a ha)
    refine ⟨v.1, Prod.ext rfl ?_⟩
    by_contra h
    have:p ≤ p^v.2 := Nat.le_self_pow (fun h' => h h'.symm) p
    simp only [dep15] at h1
    omega)
  refine ⟨H₀, rfl, Finset.sup_le fun a ha => ?_⟩
  have := hH (a.mapDomain fun i => ((i, 0):V n))
    (by rw [mem_support_iff, coeff_rename_mapDomain _ hinj]; exact mem_support_iff.1 ha)
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj hinj] at this
  simpa [dep15] using this
variable {p:ℕ} [Fact p.Prime] {n:ℕ} {k:Type*} [Field k]
end LeNeZeroRenameEq
open LeNeZeroRenameEq
end WVD
end
end

/- P.M19792 -/
section
noncomputable section
namespace APF.PPM.WCP.ArFm
open MvPolynomial
variable {p:ℕ} [Fact p.Prime] {d n:ℕ}
/-- 取polyMvP3为v.1 -/
def polyMvP3 (v:inrE fun _:Fin d => n):WVD.V d := v.1
/-- 数域原子中polyMvP3为单射 -/
theorem injInr3:Function.Injective (polyMvP3:inrE (fun _:Fin d => n) → WVD.V d) := Subtype.val_injective
/-- 逐点证valLtOne2为一 -/
theorem univEqOne {ι:Type} [Fintype ι] [DecidableEq ι]:valLtOne2 (Finset.univ:Finset ι) = 1 := by
  funext l
  simp [valLtOne2]
/-- 将Finsupp.weight化为积 -/
theorem finsupp6 (a:ProjH fun _:Fin d => n) :
    (Finsupp.weight (WVD.dep15 p) (a.mapDomain polyMvP3):ℝ) = idlEqP p 1 a*((p:ℝ)^n/p) := by
  have hp:(p:ℝ) ≠ 0 := by exact_mod_cast (Fact.out:p.Prime).ne_zero
  have h := finsuppEqPow (p := p) (dep := fun _:Fin d => n) (n := n) (fun _ => le_rfl) Finset.univ a
  have e:Finsupp.weight (WVD.dep15 p) (a.mapDomain polyMvP3) = Finsupp.weight (dep3 p n Finset.univ) a := by
    rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj injInr3]
    simp [dep3, WVD.dep15, polyMvP3]
  rw [e, ← mul_div_assoc, ← univEqOne, ← h, mul_div_cancel_right₀ _ hp]
variable {K:Type} [Field K]
/-- 选取a实现b等式 -/
theorem bEqDom {Q:psIdl K fun _:Fin d => n} {b:WVD.V d →₀ ℕ} (hb:b ∈ (rename polyMvP3 Q).support) :
    ∃ a ∈ Q.support, b = a.mapDomain polyMvP3 := by
  classical
  rw [support_rename_of_injective injInr3, Finset.mem_image] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  exact ⟨a, ha, rfl⟩
/-- 构造WVD.PolyH所需见证 -/
theorem renameA {N:ℝ} {Q:psIdl K fun _:Fin d => n} (hQ:Q ∈ smDep p _ K 1 N) :
    WVD.PolyH (WVD.dep15 p) ⌊N*((p:ℝ)^n/p)⌋₊ (rename polyMvP3 Q) := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := bEqDom hb
  refine Nat.le_floor ?_
  rw [finsupp6]
  exact mul_le_mul_of_nonneg_right (depIffSupp.1 hQ a ha) (by positivity)
/-- 构造WVD.SuppFinsupp所需见证 -/
theorem rename2 {θ:ℝ} (hθ:0 < θ) {Q:psIdl K fun _:Fin d => n} (hQ:Q ∈ smDep7 p _ K 1 θ) :
    WVD.SuppFinsupp (WVD.dep15 p) (⌊θ*((p:ℝ)^n/p)⌋₊ + 1) (rename polyMvP3 Q) := by
  have hp:(0:ℝ) < p := by exact_mod_cast (Fact.out:p.Prime).pos
  intro b hb
  obtain ⟨a, ha, rfl⟩ := bEqDom hb
  refine Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).2 ?_)
  rw [finsupp6]
  exact mul_lt_mul_of_pos_right (depIffSupp5.1 hQ a ha) (by positivity)
/-- 改写证重标号属于supported -/
theorem renameMemSupp (Q:psIdl K fun _:Fin d => n) :
    rename polyMvP3 Q ∈ supported K {v:WVD.V d | WVD.wittVec52 v < n*d} := by
  classical
  rw [mem_supported]
  intro v hvAux
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 (vars_rename polyMvP3 Q (Finset.mem_coe.1 hvAux))
  have h1:u.1.2+1 ≤ n := u.2
  have h2 := u.1.1.2
  have h3 := Nat.mul_le_mul_right d h1
  change u.1.2*d+u.1.1 < n*d
  rw [add_mul] at h3
  omega
/-- 把WVD.trans化为重标号 -/
theorem rename4 (z:Pt p (Fin d) K) (Q:psIdl K fun _:Fin d => n) :
    WVD.trans z (rename polyMvP3 Q) = rename polyMvP3 (algIndepEqZero _ K z Q) := by
  have e:WVD.trans z (rename polyMvP3 Q) =
      ev K (fun _:Fin d => n) (fun i => WVD.coeffEqSupp p K (MvPolynomial (WVD.V d) K) (z i)+WVD.aevalId p K i) Q := by
    rw [WVD.trans, WVD.ev, aeval_rename]
    rfl
  rw [e, algIndepEqZero, sfE]
  refine DFunLike.congr_fun (evalId5L fun i => ?_) Q
  rw [Pt.add41, Pi.add_apply, map_add, map_add]
  congr 1
  · congr 1
    ext j:1
    simp [Pt.map, WVD.coeffEqSupp]
  · refine TruncatedWittVector.ext fun j => ?_
    have hX := rename_X (R := K) polyMvP3 (⟨(i, j), j.2⟩:inrE fun _:Fin d => n)
    refine Eq.trans ?_ (hX.symm.trans ?_) <;> simp [WittVector.coeff_truncate, Pt.map, aevalId, WVD.aevalId, j.2, polyMvP3]
omit [Fact p.Prime] in
/-- 化简证整数运算得H=0 -/
theorem gEqZero3 [CharP K p] {D:ℕ} (hD:D < p) {H:MvPolynomial (Fin d) K} (hH:H.totalDegree ≤ D)
    (h: ∀ ω:Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ D) → eval (fun i => (ω i:K)) H = 0):H = 0 := by
  classical
  have hinj:Set.InjOn (fun k:ℕ => (k:K)) (Finset.range (D+1):Finset ℕ) := by
    intro a ha b hb hab
    have ha':a < D+1 := by simpa using ha
    have hb':b < D+1 := by simpa using hb
    exact CharP.natCast_injOn_Iio K p (show a < p by omega) (show b < p by omega) hab
  refine eq_zero_of_eval_zero_at_prod_finset H (fun _ => (Finset.range (D+1)).image fun k:ℕ => (k:K))
    (fun i => ?_) fun x hx => ?_
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree H i).trans hH)
  · choose k hk hkx using fun i => Finset.mem_image.1 (hx i)
    have := h (fun i => k i) fun i => by
      have := Finset.mem_range.1 (hk i)
      omega
    simpa [hkx] using this
end APF.PPM.WCP.ArFm
end
end

/- P.M04901 -/
section
noncomputable section
namespace APF.PPM.WCP.ArFm
open MvPolynomial WVD
variable {p:ℕ} [Fact p.Prime] {d n:ℕ}
section surjectiveEqCoeff
variable {S S':Type} [CommRing S] [CommRing S'] {Φ:MulSubgroups S} {m:ℕ} {σ:Type}
/-- 用natAbsMvP推出AnalyticAtH -/
theorem wittVec34 (c:ℤ):AnalyticAtH Φ 0 m (c:WittVector p S) := fun j _ => by
  rw [← map_intCast (WittVector.map (p := p) (Int.castRingHom S)), WittVector.map_coeff, zero_mul]
  exact Φ.natAbsMvP _
/-- 对s归纳传递AnalyticAtH条件 -/
theorem totalEval (hm:Monotone Φ.F) {u:σ → WittVector p S} {γ:ℤ} (hγ:0 ≤ γ) (hu: ∀ i, AnalyticAtH Φ γ m (u i))
    {P:MvPolynomial σ ℤ} {e₀:ℕ} (hP:P.totalDegree ≤ e₀):AnalyticAtH Φ (e₀*γ) m (aeval u P) := by
  rw [aeval_def, eval₂_eq]
  refine AnalyticAtH.mprA fun a ha => ?_
  have hprodA: ∀ s:Finset σ, AnalyticAtH Φ (((∑ i ∈ s, a i:ℕ):ℤ)*γ) m (∏ i ∈ s, u i^a i) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using AnalyticAtH.ackMem
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).ofeqA (by push_cast; ring)
  refine ((wittVec34 _).mul (hprodA a.support)).mono hm ?_
  rw [zero_add]
  have h: ∑ i ∈ a.support, a i ≤ e₀ := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ
/-- 用add推出AnalyticAtH -/
theorem evalAux10 (hm:Monotone Φ.F) {u c:σ → WittVector p S} {γ:ℤ} (hγ:γ ≤ 0)
    (hc: ∀ i, AnalyticAtH Φ 0 m (c i)) (hu: ∀ i, AnalyticAtH Φ γ m (u i-c i)) (P:MvPolynomial σ ℤ) :
    AnalyticAtH Φ γ m (aeval u P-aeval c P) := by
  have hu0: ∀ i, AnalyticAtH Φ 0 m (u i) := fun i => by
    simpa using ((hu i).mono hm hγ).add (hc i)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using AnalyticAtH.aevalIff
  | add P Q hP hQ =>
    have e:aeval u (P+Q)-aeval c (P+Q) = (aeval u P-aeval c P)+(aeval u Q-aeval c Q) := by
      rw [map_add, map_add]; ring
    rw [e]
    exact hP.add hQ
  | mul_X P i hP =>
    have e:aeval u (P*X i)-aeval c (P*X i) =
        (aeval u P-aeval c P)*u i+aeval c P*(u i-c i) := by
      rw [map_mul, map_mul, aeval_X, aeval_X]; ring
    have hcP:AnalyticAtH Φ 0 m (aeval c P) := by simpa using totalEval hm le_rfl hc (le_refl P.totalDegree)
    rw [e]
    exact ((hP.mul (hu0 i)).ofeqA (add_zero γ)).add ((hcP.mul (hu i)).ofeqA (zero_add γ))
/-- 归纳证f与代数求值换序 -/
theorem mvP7 {A B:Type} [CommRing A] [CommRing B] (f:A →+* B) (u:σ → A) (P:MvPolynomial σ ℤ) :
    f (aeval u P) = aeval (fun i => f (u i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP => simp only [map_mul, hP, aeval_X]
/-- 改写求aeval的值 -/
theorem evalEqEval6 (z:σ → ℤ) (P:MvPolynomial σ ℤ) :
    aeval (wittVec2 p S z) P = ((eval z P:ℤ):WittVector p S) := by
  have := mvP7 (Int.castRingHom (WittVector p S)) z P
  rw [aeval_eq_eval] at this
  exact this.symm
/-- 将valBd3值化为wittVec2 p S z -/
theorem iterateFixCastEq {ι:Type} (k:ι → ℕ) (z:ι → ℤ):Pt.valBd3 k (wittVec2 p S z) = wittVec2 p S z := by
  funext l
  exact Function.iterate_fixed (map_intCast _ _) _
/-- 逐点证valBd3保持减法 -/
theorem subE75 {ι:Type} (k:ι → ℕ) (x y:Pt p ι S):Pt.valBd3 k (x-y) = Pt.valBd3 k x-Pt.valBd3 k y := by
  funext l
  exact iterate_map_sub _ _ _ _
/-- 把系数化为幂 -/
theorem coeff22 [CharP S p] {ι:Type} (k:ι → ℕ) (x:Pt p ι S) (l:ι) (j:ℕ) :
    (Pt.valBd3 k x l).coeff j = (x l).coeff j^p^k l :=
  WittVector.iterate_frobenius_coeff _ _ _
/-- 环化简证系数属于Φ.F -/
theorem coeffPow [CharP S p] {ι:Type} (k:ι → ℕ) (x:Pt p ι S) (l:ι) {γ:ℤ} (h:AnalyticAtH Φ γ m (x l))
    {j:ℕ} (hj:j ≤ m):(Pt.valBd3 k x l).coeff j ∈ Φ.F (γ*(p:ℤ)^k l*(p:ℤ)^j) := by
  rw [coeff22]
  convert Φ.pow (h j hj) (p^k l) using 2
  push_cast
  ring
end surjectiveEqCoeff
variable {K:Type} [CommRing K] {ι:Type} {dep:ι → ℕ}
variable (p n K dep) in
/-- 由Pt.valBd3构造xiA -/
def xiA (Ξ:ι → MvPolynomial (Fin d) ℤ):Pt p ι (psIdl K fun _:Fin d => n) :=
  Pt.valBd3 (fun l => n-dep l) fun l => aeval (aevalId p (fun _:Fin d => n) K) (Ξ l)
variable [CharP K p] {Ξ:ι → MvPolynomial (Fin d) ℤ}
/-- 逐点核对ev的等式 -/
theorem evalE45 (hn: ∀ l, dep l ≤ n) (z:Fin d → ℤ) (R:psIdl K dep) :
    ev K _ (wittVec2 p K z) (ev K dep (xiA p n K dep Ξ) R) = ev K dep (wittVec2 p K fun l => eval z (Ξ l)) R := by
  rw [sfE, ← iterateFixCastEq fun l => n-dep l]
  refine DFunLike.congr_fun (evalId5L fun l => TruncatedWittVector.ext fun j => ?_) R
  have key:WittVector.truncate n (WittVector.map (ev K (fun _:Fin d => n) (wittVec2 p K z):_ →+* K)
      (aeval (aevalId p (fun _:Fin d => n) K) (Ξ l))) = WittVector.truncate n (wittVec2 p K (fun l => eval z (Ξ l)) l) := by
    rw [wittVec2, ← evalEqEval6, mvP7, mvP7, mvP7]
    congr 2
    funext i
    exact wittVecE2 (K := K) (dep := fun _:Fin d => n) (wittVec2 p K z) i
  have hj := congrArg (TruncatedWittVector.coeff ⟨j, j.2.trans_le (hn l)⟩) key
  simp only [WittVector.coeff_truncate, WittVector.map_coeff] at hj
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, coeff22, Pt.map, WittVector.map_coeff, xiA,
    coeff22, map_pow, hj]
variable [Fintype ι] [DecidableEq ι]
omit [CharP K p] in
/-- 由sum_mul推得sumEqFinsupp -/
theorem sumEqFinsupp (hn: ∀ l, dep l ≤ n) (a:ProjH dep) :
    ((∑ l, (p:ℤ)^(n-dep l)*(domDeg p a l:ℤ):ℤ):ℝ)*p = idlEqP p 1 a*(p:ℝ)^n := by
  have hp:(p:ℝ) ≠ 0 := by exact_mod_cast (Fact.out:p.Prime).ne_zero
  rw [depE]
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pow_sub₀ _ hp (hn l), Pi.one_apply]
  field_simp
/-- 由univEqOne推得finsuppEqPow3 -/
theorem finsuppEqPow3 (a:ProjH fun _:Fin d => n) :
    ((Finsupp.weight (dep3 p n Finset.univ) a:ℕ):ℝ)*p = idlEqP p 1 a*(p:ℝ)^n := by
  rw [← univEqOne]
  exact finsuppEqPow (fun _ => le_rfl) _ a
/-- 转换数域证ev属于smDep -/
theorem depMemMul (hn: ∀ l, dep l ≤ n) {e₀:ℕ} (powerSeriesCoeff_13: ∀ l, (Ξ l).totalDegree ≤ e₀) {N:ℝ} {R:psIdl K dep}
    (hR:R ∈ smDep p dep K 1 N):ev K dep (xiA p n K dep Ξ) R ∈ smDep p _ K 1 (e₀*N) := by
  have hp:(0:ℝ) < p := by exact_mod_cast (Fact.out:p.Prime).pos
  have hm:Monotone (dep4 p (fun _:Fin d => n) K n Finset.univ).F := monotoneMvP _
  have h:ev K dep (xiA p n K dep Ξ) R ∈
      (dep4 p (fun _:Fin d => n) K n Finset.univ).F ⌊e₀*N*(p:ℝ)^n/p⌋ := by
    refine depMem7 _ hm (fun c => mvPMem _ c) (g := fun l => e₀*1*(p:ℤ)^(n-dep l))
      (fun l j _ => ?_) fun a ha => ?_
    · refine coeffPow (fun l => n-dep l) (fun l => aeval (aevalId p (fun _:Fin d => n) K) (Ξ l)) l
        (totalEval hm zero_le_one (fun i => ?_) (powerSeriesCoeff_13 l)) (le_refl j)
      simpa using depMem3 (p := p) (K := K) (dep := fun _:Fin d => n) (n := n) Finset.univ i j
    · rw [Int.le_floor, le_div_iff₀ hp]
      simp only [mul_one, mul_assoc]
      rw [← Finset.mul_sum, Int.cast_mul, mul_assoc, sumEqFinsupp hn, Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (depIffSupp.1 hR a ha) (by positivity))
        (Nat.cast_nonneg _)
  refine depIffSupp.2 fun a ha => ?_
  have h1 := mvPIffSupp.1 h a ha
  rw [finsupp2, Int.le_floor, le_div_iff₀ hp, Int.cast_natCast, finsuppEqPow3] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)
/-- 转换数域证ev属于smDep4 -/
theorem depMem17 (hn: ∀ l, dep l ≤ n) (ω:Fin d → ℤ) {θ:ℝ} {R:psIdl K dep}
    (hR:R ∈ smDep4 dep K (wittVec2 p K fun l => eval ω (Ξ l)) 1 θ) :
    ev K dep (xiA p n K dep Ξ) R ∈ smDep4 _ K (wittVec2 p K ω) 1 θ := by
  have hp:(0:ℝ) < p := by exact_mod_cast (Fact.out:p.Prime).pos
  set Φ := dep10 (fun _:Fin d => n) K n Finset.univ (wittVec2 p K ω) with hΦ
  have hm:Monotone Φ.F := fun x y hxy Q hQ => monotoneMvP _ hxy hQ
  have hK: ∀ c:K, algebraMap K _ c ∈ Φ.F 0 := fun c => by
    change algIndepEqZero _ K (wittVec2 p K ω) (algebraMap K _ c) ∈ (mvP14 K _).F 0
    rw [AlgHom.commutes]
    exact mvPMem _ c
  set η:Pt p ι (psIdl K fun _:Fin d => n) := Pt.valBd3 (fun l => n-dep l)
    ((fun l => aeval (aevalId p (fun _:Fin d => n) K) (Ξ l))-wittVec2 p _ fun l => eval ω (Ξ l)) with hη
  have e:xiA p n K dep Ξ = Pt.map (algebraMap K _) (wittVec2 p K fun l => eval ω (Ξ l))+η := by
    rw [hη, subE75, iterateFixCastEq, Pt.wittVecE4, xiA, add_sub_cancel]
  have h:ev K dep η (algIndepEqZero dep K (wittVec2 p K fun l => eval ω (Ξ l)) R) ∈ Φ.F (-(⌊θ*(p:ℝ)^n/p⌋ + 1)) := by
    refine depMem7 Φ hm hK (g := fun l => -1*(p:ℤ)^(n-dep l))
      (fun l j hj => ?_) fun a ha => ?_
    · rw [hη]
      refine coeffPow (fun l => n-dep l) _ l ?_ (le_refl j)
      rw [Pi.sub_apply, wittVec2, ← evalEqEval6]
      refine evalAux10 hm (by norm_num) (fun i => wittVec34 _) (fun i => ?_) _
      have := depMem9 (p := p) (K := K) (dep := fun _:Fin d => n) (n := n) Finset.univ (wittVec2 p K ω) i
        (hj.trans_le (hn l))
      rwa [Pt.wittVecE4, ite_eq_left (Finset.mem_univ i), Nat.sub_self, pow_zero] at this
    · simp only [neg_mul, one_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      rw [Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, sumEqFinsupp hn]
      exact mul_lt_mul_of_pos_right (depIffSupp5.1 hR a ha) (by positivity)
  rw [dep13, ← e] at h
  refine depIffSupp5.2 fun a ha => ?_
  have h1 := mvPIffSupp.1 h a ha
  have h2:Finsupp.weight (fun v => -(dep3 p n Finset.univ v:ℤ)) a =
      -((Finsupp.weight (dep3 p n Finset.univ) a:ℕ):ℤ) := by
    rw [← finsupp2]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [h2, neg_le_neg_iff, Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, Int.cast_natCast, finsuppEqPow3] at h1
  exact lt_of_mul_lt_mul_right h1 (by positivity)
end APF.PPM.WCP.ArFm
end
end

/- P.M09177 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace L2F
variable {L L':Type*} [CRL L] [CRL L'] (f:L →o L') (hvAux: ∀ a, val (f a) = val a) (ht:f ⊤ = ⊤)
/-- 高斯模型中核对val的等式 -/
def Step9 (x y:L2F L):Prop := ∀ a b, val (f (x.step a) ⊓ f (y.step b)) = val (x.step a ⊓ y.step b)
variable {f}
/-- 将dist值化为dist x y -/
theorem Step9.dist11 {x y:L2F L} (h:Step9 f x y) :
    dist (mapRank f hvAux ht x) (mapRank f hvAux ht y) = dist x y := by
  have h': ∀ a b, val (f (y.step a) ⊓ f (x.step b)) = val (y.step a ⊓ x.step b) := fun a b => by
    rw [inf_comm, h b a, inf_comm]
  simp only [distEqIoi, integratedRank, RLat.rel, stepE2, hvAux, h _ _, h']
/-- mapRank与box换序 -/
theorem Step9.distIdEq {x y:L2F L} (h:Step9 f x y) :
    mapRank f hvAux ht (APF.RMA.box x y) = (APF.RMA.box (mapRank f hvAux ht x) (mapRank f hvAux ht y)) :=
  lipschitzMatEq f hvAux ht (h.dist11 hvAux ht)
include hvAux ht in
/-- 分类得Step9 f (t•x) y -/
theorem Step9.stepH {x y:L2F L} (h:Step9 f x y) (t:ℝ≥0):Step9 f (t • x) y := fun a b => by
  rcases eq_or_ne t 0 with rfl | ne
  · rw [arLeftMat, evalIffEqConst, constEqBot]
    split_ifs
    · rw [ht, top_inf_eq, top_inf_eq, hvAux]
    · rw [bot2 f hvAux, bot_inf_eq, bot_inf_eq, CRL.val_bot, CRL.val_bot]
  · rw [stepBd ne, h]
end L2F
namespace GsGeo
variable {K K':Type} [Field K] [Field K'] (A:GsGeo K)
/-- 要求SubTopPair含logAbs及top -/
structure SubTopPair (N:FMS.{0} K') (f:A.M.Sub Unit →o N.Sub Unit) (b:FMS.AppD (renamingGroup MAI) N):Prop where
  logAbs: ∀ S, FMS.rank (f S) = FMS.rank S
  top:f ⊤ = ⊤
  act: ∀ g S, (b.hom g).app Unit (f S) = f ((A.act.hom g).app Unit S)
  pair: ∀ x x':PathP MAI, x.FSF → x'.FSF → L2F.Step9 f (A.F x) (A.F x')
  power: ∀ {m} (c:BlockCopies m) {ρ κ:Type} [Fintype ρ] [Fintype κ] (v:Matrix ρ κ K')
    (x:κ → Fin m → PathP MAI) (a:κ → ℝ), (∀ i j, (x i j).IsFilOn (c.I j)) →
    FMS.rank (M := N) (⨆ i, SMS.Sub.colImage (fun r => v r i) (f ((A.F (c.pow (x i))).step (a i)))) =
      FMS.rank (M := N) (⨆ i, SMS.Sub.colImage (fun r => v r i)
        (f ((A.F (PathP.listSum (List.ofFn (x i)))).step (a i))))
variable {A} {N:FMS.{0} K'} {f:A.M.Sub Unit →o N.Sub Unit} {b:FMS.AppD (renamingGroup MAI) N} (h:A.SubTopPair N f b)
/-- 由M和mass构造cardE -/
def SubTopPair.cardE:GsGeo K' where
  M := N
  mass := by rw [FMS.mass, ← h.top, h.logAbs, ← A.mass, FMS.mass]
  F x := L2F.mapRank f h.logAbs h.top (A.F x)
  act := b.toAction
  rank_act := b.logAbs
  act_step_eq_step_move g x a hx := (h.act g _).trans (congrArg f (A.act_step_eq_step_move g x a hx))
  chain I x x' hx hx' hc p q r hp hq hr a a' :=
    (h.pair x x' hx hx' a a').trans (A.chain I x x' hx hx' hc p q r hp hq hr a a')
  normal x x' hx hx' :=
    let ⟨p, q, r, e⟩ := A.normal x x' hx hx'
    ⟨p, q, r, fun a a' => (h.pair x x' hx hx' a a').trans (e a a')⟩
  scale ξ x hξ hx := by rw [A.scale ξ x hξ hx, L2F.lipschitzOneEq]
  add I I' x x' hx hx' hd := by rw [A.add I I' x x' hx hx' hd, (h.pair x x' ⟨I, hx⟩ ⟨I', hx'⟩).distIdEq]
  lift ϱ I x hx := by
    rw [A.lift ϱ I x hx, ((h.pair _ x ⟨I, PathP.zeroLeOneMove le_rfl⟩ ⟨I, hx⟩).stepH h.logAbs h.top ϱ).distIdEq,
      L2F.lipschitzOneEq]
  dist_lift ϱ I x x' hx hx' := by
    rw [(h.pair _ _ ⟨I, hx.lift ϱ.coe_nonneg⟩ ⟨I, hx'.lift ϱ.coe_nonneg⟩).dist11 h.logAbs h.top,
      (h.pair x x' ⟨I, hx⟩ ⟨I, hx'⟩).dist11 h.logAbs h.top,
      A.dist_lift ϱ I x x' hx hx']
  power := h.power
end GsGeo
end APF
end
end

/- P.M74089 -/
section
open Filter Finset
noncomputable section
namespace APF.PairwiseSigma
/-- 将d*q∉F代入F.filter -/
def filter33 (F:Finset ℕ) (q:ℕ):Finset ℕ := F.filter fun d => d*q ∉ F
/-- 整数运算估计基数的上界 -/
theorem filterBd12 (F:Finset ℕ) {q:ℕ} (hq:q ≠ 0) (q':ℕ) :
    #(filter33 F (q*q')) ≤ #(filter33 F q) + #(filter33 F q') := by
  have inj: #(filter33 F (q*q') \ filter33 F q) ≤ #(filter33 F q') := by
    refine card_le_card_of_injOn (· * q) (fun d hd => ?_) fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hq.bot_lt e
    simp only [filter33, coe_sdiff, coe_filter, Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_not] at hd ⊢
    exact ⟨hd.2 hd.1.1, by rw [mul_assoc]; exact hd.1.2⟩
  have := le_card_sdiff (filter33 F q) (filter33 F (q*q'))
  omega
/-- 双向比较估计基数的上界 -/
theorem filterLeDivisors {N p n:ℕ} (hp:p.Prime) (h:p^n ∣ N) :
    #(filter33 N.divisors p)*(n+1) ≤ #N.divisors := by
  have mem: ∀ {d}, d ∈ filter33 N.divisors p → d ∣ N ∧ N ≠ 0 ∧ ¬d*p ∣ N := fun hd => by
    simp only [filter33, mem_filter, Nat.mem_divisors, not_and, not_not] at hd
    exact ⟨hd.1.1, hd.1.2, fun e => hd.1.2 (hd.2 e)⟩
  have dvd: ∀ {d k}, d ∈ filter33 N.divisors p → k < n+1 → p^k ∣ d := fun {d k} hd hk => by
    obtain ⟨⟨e, rfl⟩, -, out⟩ := mem hd
    have isRelBind:Nat.Coprime p e := hp.coprime_iff_not_dvd.2 fun h => out (mul_dvd_mul_left d h)
    exact (pow_dvd_pow p (Nat.lt_succ_iff.1 hk)).trans ((isRelBind.pow_left n).dvd_of_dvd_mul_right h)
  have le: ∀ {c k k'}, p^k*c ∈ filter33 N.divisors p → p^k'*c ∈ filter33 N.divisors p → k' ≤ k :=
    fun {c k k'} hk hk' => not_lt.1 fun lt => (mem hk).2.2 (Dvd.dvd.trans (by
      rw [mul_right_comm, ← pow_succ]
      exact mul_dvd_mul_right (pow_dvd_pow p lt) c) (mem hk').1)
  rw [← card_range (n+1), ← card_product]
  refine card_le_card_of_injOn (fun z => z.1/p^z.2) ?_ ?_
  · rintro ⟨d, k⟩ hz
    obtain ⟨hd, hk⟩ := mem_product.1 hz
    exact Nat.mem_divisors.2 ⟨(Nat.div_dvd_of_dvd (dvd hd (mem_range.1 hk))).trans (mem hd).1, (mem hd).2.1⟩
  · rintro ⟨d, k⟩ hz ⟨d', k'⟩ hz' e
    obtain ⟨hd, hk⟩ := mem_product.1 hz
    obtain ⟨hd', hk'⟩ := mem_product.1 hz'
    obtain ⟨c, rfl⟩:p^k ∣ d := dvd hd (mem_range.1 hk)
    obtain ⟨c', rfl⟩:p^k' ∣ d' := dvd hd' (mem_range.1 hk')
    simp only [Nat.mul_div_cancel_left _ (pow_pos hp.pos _)] at e
    subst e
    rw [le_antisymm (le hd hd') (le hd' hd)]
/-- 用divisors定义facDivisors -/
def facDivisors (i:ℕ):Finset ℕ := (i.factorial^i).divisors
/-- 推出1∈facDivisors i -/
theorem oneDivisors (i:ℕ):1 ∈ facDivisors i := Nat.one_mem_divisors.2 (by positivity)
/-- 中心极限中d为正 -/
theorem dPos {i d:ℕ} (h:d ∈ facDivisors i):0 < d := Nat.pos_of_mem_divisors h
/-- 中心极限中基数的上界 -/
private theorem filterLeFacDivisors {p i:ℕ} (hp:p.Prime) (hi:p ≤ i) :
    #(filter33 (facDivisors i) p)*(i+1) ≤ #(facDivisors i) :=
  filterLeDivisors hp (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hi) i)
/-- 对q归纳证最终满足积条件 -/
theorem filterLeDivisors2 {q:ℕ} (hq:q ≠ 0) :
    ∀ δ:ℝ, 0 < δ → ∀ᶠ i in atTop, (#(filter33 (facDivisors i) q):ℝ) ≤ δ * #(facDivisors i) := by
  induction q using Nat.recOnMul with
  | zero => exact absurd rfl hq
  | one =>
    refine fun δ hδ => .of_forall fun i => ?_
    rw [filter33, filter_false_of_mem (by simp), card_empty, Nat.cast_zero]
    positivity
  | prime p hp =>
    intro δ hδ
    filter_upwards [eventually_ge_atTop p, tendsto_natCast_atTop_atTop.eventually_ge_atTop δ⁻¹] with i hi hi'
    have bound:(#(filter33 (facDivisors i) p):ℝ)*(i+1) ≤ #(facDivisors i) := by exact_mod_cast filterLeFacDivisors hp hi
    have facBd:1 ≤ δ*(i+1) := by
      rw [← inv_le_iff_one_le_mul₀' hδ]
      linarith
    calc (#(filter33 (facDivisors i) p):ℝ) ≤ δ*(i+1) * #(filter33 (facDivisors i) p) :=
          le_mul_of_one_le_left (Nat.cast_nonneg _) facBd
      _ ≤ δ * #(facDivisors i) := by
          rw [mul_assoc, mul_comm (i+1:ℝ)]
          exact mul_le_mul_of_nonneg_left bound hδ.le
  | mul q q' ih ih' =>
    intro δ hδ
    filter_upwards [ih (left_ne_zero_of_mul hq) _ (half_pos hδ), ih' (right_ne_zero_of_mul hq) _ (half_pos hδ)]
      with i h h'
    have sub:(#(filter33 (facDivisors i) (q*q')):ℝ) ≤ #(filter33 (facDivisors i) q) + #(filter33 (facDivisors i) q') := by
      exact_mod_cast filterBd12 _ (left_ne_zero_of_mul hq) q'
    linarith
/-- 整数运算证最终满足积条件 -/
theorem oneLeDivisors {δ:ℝ} (hδ:0 < δ): ∀ᶠ i in atTop, 1 ≤ δ * #(facDivisors i) := by
  filter_upwards [filterLeDivisors2 two_ne_zero δ hδ] with i hi
  refine le_trans ?_ hi
  have ne:(facDivisors i).Nonempty := ⟨1, oneDivisors i⟩
  have top:(facDivisors i).max' ne ∈ filter33 (facDivisors i) 2 := mem_filter.2 ⟨max'_mem _ _, fun h => by
    have := le_max' _ _ h
    have := dPos (max'_mem _ ne)
    omega⟩
  exact_mod_cast card_pos.2 ⟨_, top⟩
/-- 用像定义oneInf -/
def oneInf (F:Finset ℕ):Finset ℕ := (F.sigma range).image fun z => Nat.pair z.1 z.2
/-- 化简证属于oneInf F的判据 -/
theorem unpairIff {F:Finset ℕ} {c:ℕ}:c ∈ oneInf F ↔ c.unpair.1 ∈ F ∧ c.unpair.2 < c.unpair.1 := by
  simp only [oneInf, mem_image, mem_sigma, mem_range]
  refine ⟨?_, fun h => ⟨⟨_, _⟩, h, Nat.pair_unpair c⟩⟩
  rintro ⟨z, h, rfl⟩
  simpa only [Nat.unpair_pair] using h
/-- 用商定义expBd -/
def expBd (i c:ℕ):ℝ := 1 / √(#(facDivisors i)*c.unpair.1)
/-- 逐项，把有限和化为基数比 -/
theorem expEqDivisors (i:ℕ) {F:Finset ℕ} (hF:F ⊆ facDivisors i) :
    ∑ c ∈ oneInf F, expBd i c^2 = #F / #(facDivisors i) := by
  rw [oneInf, sum_image fun z _ z' _ e => by
    obtain ⟨e₁, e₂⟩ := Nat.pair_eq_pair.1 e
    exact Sigma.ext e₁ (heq_of_eq e₂), sum_sigma, card_eq_sum_ones F, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun d hd => ?_
  have pos:(0:ℝ) < d := Nat.cast_pos.2 (dPos (hF hd))
  simp only [expBd, Nat.unpair_pair, sum_const, card_range, nsmul_eq_mul]
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp
  simp
/-- 用基数控制0:ℝ -/
private theorem facDivisorsBd (i:ℕ):(0:ℝ) < #(facDivisors i) := Nat.cast_pos.2 (card_pos.2 ⟨1, oneDivisors i⟩)
/-- 改写得0<expBd i c -/
theorem logPos5 {i c:ℕ} (hc:c ∈ oneInf (facDivisors i)):0 < expBd i c := by
  have := facDivisorsBd i
  have:(0:ℝ) < c.unpair.1 := Nat.cast_pos.2 (dPos (unpairIff.1 hc).1)
  rw [expBd]
  positivity
/-- 由s和w构造matNeAbs -/
def matNeAbs (i:ℕ):PosMoveAddD where
  s := oneInf (facDivisors i)
  w := expBd i
  pos _ := logPos5
  sq := by rw [expEqDivisors i Subset.rfl, div_self (facDivisorsBd i).ne']
/-- 推出PosMoveAddD.AtTopMes matNeAbs -/
theorem filterPos:PosMoveAddD.AtTopMes matNeAbs := by
  intro ε hε
  filter_upwards [oneLeDivisors (pow_pos hε 2)] with i hi c hc
  have one:(1:ℝ) ≤ c.unpair.1 := Nat.one_le_cast.2 (dPos (unpairIff.1 hc).1)
  have pos := facDivisorsBd i
  refine le_of_sq_le_sq ?_ hε.le
  change expBd i c^2 ≤ _
  rw [expBd, div_pow, Real.sq_sqrt (by positivity), one_pow, div_le_iff₀ (by positivity), ← mul_assoc]
  exact hi.trans (le_mul_of_one_le_right (by positivity) one)
/-- 要求MemUnpair含sub及mem -/
structure MemUnpair (W:PosMoveAddD) (q:ℕ) (δ:ℝ) (T:Finset ℕ) (e:Fin q × ℕ → ℕ):Prop where
  sub:T ⊆ W.s
  mem: ∀ k, ∀ c ∈ T, e (k, c) ∈ W.s
  inj:Function.Injective e
  weight: ∀ k, ∀ c ∈ T, W.w (e (k, c)) = W.w c*(1 / √q)
  sumSm2: ∑ c ∈ W.s \ T, W.w c^2 ≤ δ
/-- 用外延性证明atTop8 -/
theorem atTop8 {q:ℕ} (hq:0 < q) {δ:ℝ} (hδ:0 < δ) :
    ∀ᶠ i in atTop, ∃ T e, MemUnpair (matNeAbs i) q δ T e := by
  filter_upwards [filterLeDivisors2 hq.ne' δ hδ] with i hi
  refine ⟨(matNeAbs i).s \ oneInf (filter33 (facDivisors i) q),
    fun z => Nat.pair (z.2.unpair.1*q) (z.2.unpair.2*q+z.1), sdiff_subset, fun k c hc => ?_, ?_,
    fun k c _ => ?_, ?_⟩
  · simp only [matNeAbs, Finset.mem_sdiff, unpairIff, filter33, mem_filter, Nat.unpair_pair] at hc ⊢
    refine ⟨by tauto, ?_⟩
    calc c.unpair.2*q+k < (c.unpair.2+1)*q := by rw [add_one_mul]; exact Nat.add_lt_add_left k.2 _
      _ ≤ c.unpair.1*q := Nat.mul_le_mul_right q hc.1.2
  · rintro ⟨k, c⟩ ⟨k', c'⟩ e
    obtain ⟨e₁, e₂⟩ := Nat.pair_eq_pair.1 e
    have hk:k = k' := Fin.ext (by
      simpa only [Nat.mul_add_mod_of_lt k.2, Nat.mul_add_mod_of_lt k'.2] using congrArg (· % q) e₂)
    subst hk
    have hc:c.unpair = c'.unpair := Prod.ext (Nat.eq_of_mul_eq_mul_right hq e₁)
      (Nat.eq_of_mul_eq_mul_right hq (Nat.add_right_cancel e₂))
    rw [← Nat.pair_unpair c, hc, Nat.pair_unpair]
  · simp only [matNeAbs, expBd, Nat.unpair_pair, Nat.cast_mul]
    rw [← mul_assoc, Real.sqrt_mul' _ (Nat.cast_nonneg q), one_div_mul_one_div]
  · have sub:oneInf (filter33 (facDivisors i) q) ⊆ (matNeAbs i).s := fun c hc =>
      unpairIff.2 ⟨filter_subset _ _ (unpairIff.1 hc).1, (unpairIff.1 hc).2⟩
    rw [Finset.sdiff_sdiff_eq_self sub]
    exact (expEqDivisors i (filter_subset _ _)).trans_le ((div_le_iff₀ (facDivisorsBd i)).2 hi)
end APF.PairwiseSigma
end
end

/- P.M73617 -/
section
open Finset Filter Topology
namespace APF
namespace TensVal
variable {P:Type} (F:TensVal P)
/-- 要求F.distLeAdd O' -/
def DepthH (O:Option MemMaxMax) (F:TensVal P):Prop := ∀ O' ∈ O, F.distLeAdd O'
/-- 推出(F.comapSm f).DepthH O -/
private theorem DepthH.comapSm {Q:Type} {O:Option MemMaxMax} {F:TensVal P} (hF:F.DepthH O) (f:Q → P) :
    (F.comapSm f).DepthH O := fun O' h => distLeAdd.comapSm (hF O' h) f
/-- 选取G满足G.comapSm -/
private theorem comapSmEqElim {Z Ω:Type} [Fintype Ω] {O:Option MemMaxMax} (hF:F.DepthH O) (w:Ω → ℝ)
    (hw: ∀ ω, 0 ≤ w ω) (hw1: ∑ ω, w ω = 1) (σ:Ω → Z → P) :
    ∃ G:TensVal (P ⊕ Z), G.DepthH O ∧ G.comapSm Sum.inl = F ∧
      ∀ a b, G.d a b ≤ ∑ ω, w ω*F.d (Sum.elim id (σ ω) a) (Sum.elim id (σ ω) b) := by
  have ext: ∃ G:TensVal (P ⊕ Z), G.DepthH O ∧ G.comapSm Sum.inl = F ∧
      ∀ x:LabTens (P ⊕ Z), G.val x ≤ ∑ ω, w ω*(F.comapSm (Sum.elim id (σ ω))).val x := by
    cases O with
    | none => exact (F.comapSm31 w hw hw1 σ).imp fun _ h => ⟨by simp [DepthH], h⟩
    | some O =>
      exact (F.comapSm40 O (hF O rfl) w hw hw1 σ).imp fun _ h => ⟨fun _ e => Option.some.inj e ▸ h.1, h.2⟩
  obtain ⟨G, hG, elimPos, hle⟩ := ext
  refine ⟨G, hG, elimPos, fun a b => ?_⟩
  refine (div_le_div_of_nonneg_right (hle (labT (eqTens (A := Bool) univ) ![a, b]))
    (Real.log_nonneg one_le_two)).trans_eq ?_
  rw [sum_div]
  refine sum_congr rfl fun ω _ => ?_
  rw [mul_div_assoc, ← F.comapSm4]
  rfl
/-- 按条件分段定义mes8 -/
private noncomputable def mes8 (N:ℕ) (ω:Fin N) (z:P × P × ℝ):P :=
  if ω.val < ⌈z.2.2*N⌉₊ then z.2.1 else z.1
/-- 选取s控制r -/
private theorem ncardCard {N:ℕ} (hN:0 < N) {r:ℝ} (hr:r ∈ Set.Icc (0:ℝ) 1) :
    ∃ s:ℝ, r ≤ s ∧ s ≤ r+1/N ∧ ∀ a b:ℝ,
      ∑ ω:Fin N, (1/N:ℝ)*(if ω.val < ⌈r*N⌉₊ then a else b) = s*a+(1-s)*b := by
  have hN':(0:ℝ) < N := by exact_mod_cast hN
  have hk: ⌈r*N⌉₊ ≤ N := Nat.ceil_le.2 (mul_le_of_le_one_left hN'.le hr.2)
  refine ⟨⌈r*N⌉₊ / N, (le_div_iff₀ hN').2 (Nat.le_ceil _), ?_, fun a b => ?_⟩
  · rw [div_le_iff₀ hN', add_mul, one_div_mul_cancel hN'.ne']
    exact (Nat.ceil_lt_add_one (mul_nonneg hr.1 hN'.le)).le
  · have hsplit: ∀ ω:Fin N, (if ω.val < ⌈r*N⌉₊ then a else b) =
        b+if ω.val < ⌈r*N⌉₊ then a-b else 0 := fun ω => by split_ifs <;> ring
    simp only [hsplit]
    rw [← mul_sum, sum_add_distrib, ← sum_filter, sum_const, sum_const, Fin.card_filter_val_lt, min_eq_right hk,
      card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    field_simp
    ring
/-- 分支取id和fst -/
private def algMap:P ⊕ P × P × ℝ → P := Sum.elim id Prod.fst
/-- 按左右分支定义rkExp2 -/
private noncomputable def rkExp2:P ⊕ P × P × ℝ → ℝ := Sum.elim 0 fun z => F.d z.1 z.2.1
/-- 分类时用F.rkExp2 a控制F.d -/
private theorem elimLeRkExp (N:ℕ) (ω:Fin N) (a:P ⊕ P × P × ℝ) :
    F.d (algMap a) (Sum.elim id (mes8 N ω) a) ≤ F.rkExp2 a := by
  rcases a with p | ⟨p, q, r⟩
  · simp [algMap, rkExp2, F.valEqZero35]
  · simp only [algMap, rkExp2, mes8, Sum.elim_inr]
    split_ifs
    exacts [le_rfl, (F.valEqZero35 p).trans_le (F.valNonneg14 p q)]
/-- 选取G满足G.comapSm -/
private theorem comapEqExp {O:Option MemMaxMax} (hF:F.DepthH O) {N:ℕ} (hN:0 < N) :
    ∃ G:TensVal (P ⊕ P × P × ℝ), G.DepthH O ∧ G.comapSm Sum.inl = F ∧
      (∀ a b, G.d a b ≤ F.rkExp2 a+F.d (algMap a) (algMap b)+F.rkExp2 b) ∧ ∀ p q, ∀ r ∈ Set.Icc (0:ℝ) 1,
        G.d (.inl p) (.inr (p, q, r)) ≤ (r+1/N)*F.d p q ∧ G.d (.inr (p, q, r)) (.inl q) ≤ (1-r)*F.d p q := by
  have hN':(0:ℝ) < N := by exact_mod_cast hN
  have hw1: ∑ _ω:Fin N, (1/N:ℝ) = 1 := by simp [hN'.ne']
  obtain ⟨G, hG, elimPos, hle⟩ := F.comapSmEqElim hF (fun _:Fin N => 1/N) (fun _ => by positivity) hw1 (mes8 N)
  refine ⟨G, hG, elimPos, fun a b => ?_, fun p q r hr => ?_⟩
  · refine ((hle a b).trans (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (by positivity))).trans_eq
      (by rw [← sum_mul, hw1, one_mul])
    have ha := F.elimLeRkExp N ω a
    have hb := F.elimLeRkExp N ω b
    have t₁ := F.addBd12 (Sum.elim id (mes8 N ω) a) (algMap a) (Sum.elim id (mes8 N ω) b)
    have t₂ := F.addBd12 (algMap a) (algMap b) (Sum.elim id (mes8 N ω) b)
    rw [F.orCommEq] at ha
    linarith
  · obtain ⟨s, hs₁, hs₂, hs⟩ := ncardCard hN hr
    have h₁ := hle (.inl p) (.inr (p, q, r))
    have h₂ := hle (.inr (p, q, r)) (.inl q)
    simp only [Sum.elim_inl, Sum.elim_inr, id, mes8, apply_ite (F.d p), apply_ite (F.d · q), F.valEqZero35, hs] at h₁ h₂
    have hd := F.valNonneg14 p q
    constructor <;> nlinarith
/-- 选取G满足G.comapSm -/
theorem comapEqIcc (O:Option MemMaxMax) (hF:F.DepthH O) :
    ∃ G:TensVal (P ⊕ P × P × ℝ), G.DepthH O ∧ G.comapSm Sum.inl = F ∧ ∀ p q, ∀ r ∈ Set.Icc (0:ℝ) 1,
      G.d (.inl p) (.inr (p, q, r)) = r*F.d p q ∧ G.d (.inr (p, q, r)) (.inl q) = (1-r)*F.d p q := by
  choose G hG elimPos hbdAux hdivAux using fun n:ℕ => F.comapEqExp hF n.succ_pos
  obtain ⟨H, hH, hmodAux⟩ := exTendstoFilter (hyperfilter ℕ) G fun a b => ⟨_, .of_forall fun n => hbdAux n a b⟩
  have hComapSm3:H.comapSm Sum.inl = F := by
    apply TensVal.ext; funext x
    refine tendsto_nhds_unique (hH { x with y := Sum.inl ∘ x.y }) (tendsto_const_nhds.congr fun n => ?_)
    rw [← elimPos n]
    rfl
  refine ⟨H, fun O' h => hmodAux O' (.of_forall fun n => hG n O' h), hComapSm3, fun p q r hr => ?_⟩
  have hErrBd:Tendsto (fun n:ℕ => (r+1/(n.succ:ℝ))*F.d p q) (hyperfilter ℕ) (𝓝 ((r+0)*F.d p q)) := by
    refine ((tendsto_const_nhds.add ?_).mul_const _).mono_left Nat.hyperfilter_le_atTop
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h₁ := le_of_tendsto_of_tendsto' (tendstoGt3 hH _ _) hErrBd fun n => (hdivAux n p q r hr).1
  have h₂ := le_of_tendsto' (tendstoGt3 hH _ _) fun n => (hdivAux n p q r hr).2
  have triA := H.addBd12 (.inl p) (.inr (p, q, r)) (.inl q)
  rw [← H.comapSm4, hComapSm3] at triA
  constructor <;> linarith
/-- 规定VarNegCases的归纳类型 -/
private inductive VarNegCases (P:Type):Type
  | of (p:P)
  | midMem (a b:VarNegCases P) (r:ℝ)
/-- 逐分支定义depth -/
private def VarNegCases.depth:VarNegCases P → ℕ
  | .of _ => 0
  | .midMem a b _ => max a.depth b.depth+1
/-- 逐分支定义matEqCard -/
private def VarNegCases.matEqCard:VarNegCases P → P
  | .of p => p
  | .midMem a _ _ => a.matEqCard
/-- 逐分支定义inlBd -/
private def VarNegCases.inlBd (n:ℕ):VarNegCases P → VarNegCases P ⊕ VarNegCases P × VarNegCases P × ℝ
  | .of p => .inl (.of p)
  | .midMem a b r => if max a.depth b.depth+1 ≤ n then .inl (.midMem a b r) else .inr (a, b, r)
/-- 分情形得t.inlBd n=.inl t -/
private theorem VarNegCases.inlEqInl {n:ℕ} {t:VarNegCases P} (h:t.depth ≤ n):t.inlBd n = .inl t := by
  cases t with
  | of p => rfl
  | midMem a b r => exact ite_eq_left h
/-- 要求H.val x=K.val x -/
private def InsertUnion (n:ℕ) (H K:TensVal (VarNegCases P)):Prop :=
  ∀ x:LabTens (VarNegCases P), (∀ v, (x.y v).depth ≤ n) → H.val x = K.val x
/-- 分类得H.d a b=K.d a b -/
private theorem InsertUnion.mat231 {n:ℕ} {H K:TensVal (VarNegCases P)} (h:InsertUnion n H K) {a b:VarNegCases P} (ha:a.depth ≤ n)
    (hb:b.depth ≤ n):H.d a b = K.d a b :=
  congrArg (· / Real.log 2) (h (labT _ ![a, b]) fun v => by fin_cases v <;> assumption)
/-- 选取K满足InsertUnion -/
private theorem mul24 {O:Option MemMaxMax} (n:ℕ) (H:{H:TensVal (VarNegCases P) // H.DepthH O}) :
    ∃ K:{H:TensVal (VarNegCases P) // H.DepthH O}, InsertUnion n K.1 H.1 ∧
      ∀ a b:VarNegCases P, max a.depth b.depth = n → ∀ r ∈ Set.Icc (0:ℝ) 1,
        K.1.d a (.midMem a b r) = r*H.1.d a b ∧ K.1.d (.midMem a b r) b = (1-r)*H.1.d a b := by
  obtain ⟨G, hG, elimPos, hdivAux⟩ := H.1.comapEqIcc O H.2
  refine ⟨⟨G.comapSm (VarNegCases.inlBd n), hG.comapSm _⟩, fun x hx => ?_, fun a b hn r hr => ?_⟩
  · have hy:VarNegCases.inlBd n ∘ x.y = Sum.inl ∘ x.y := funext fun v => VarNegCases.inlEqInl (hx v)
    rw [← elimPos]
    exact congrArg (fun y => G.val { x with y := y }) hy
  · have hnew:(VarNegCases.midMem a b r).inlBd n = .inr (a, b, r) := ite_eq_right (by omega)
    simp only [comapSm4, hnew, VarNegCases.inlEqInl (show a.depth ≤ n by omega),
      VarNegCases.inlEqInl (show b.depth ≤ n by omega)]
    exact hdivAux a b r hr
/-- 选取Q满足各项条件 -/
theorem comapSm61 (O:Option MemMaxMax) (hF:F.DepthH O) :
    ∃ (Q:Type) (G:IccMaxD Q) (i:P → Q), G.toTensVal.comapSm i = F ∧ G.toTensVal.DepthH O := by
  choose next hagreeA hdivAux using mul24 (P := P) (O := O)
  let S:ℕ → {H:TensVal (VarNegCases P) // H.DepthH O} := Nat.rec ⟨F.comapSm VarNegCases.matEqCard, hF.comapSm _⟩ next
  have midNumbers: ∀ n m, n ≤ m → InsertUnion n (S m).1 (S n).1 := fun n m h x hx => by
    induction m, h using Nat.le_induction with
    | base => rfl
    | succ m h ih => exact (hagreeA m (S m) x fun v => (hx v).trans h).trans ih
  obtain ⟨G, hvalAux, hmodAux⟩ := exTendstoConst (l := atTop) (fun n => (S n).1)
    (fun x => (S (univ.sup fun v => (x.y v).depth)).1.val x) fun x => tendsto_const_nhds.congr' <|
      (eventually_ge_atTop _).mono fun m hm =>
        (midNumbers _ m hm x fun v => le_sup (f := fun v => (x.y v).depth) (mem_univ v)).symm
  have hG: ∀ n, InsertUnion n G (S n).1 := fun n x hx => by
    rw [hvalAux]
    exact (midNumbers _ n (Finset.sup_le fun v _ => hx v) x fun v =>
      le_sup (f := fun v => (x.y v).depth) (mem_univ v)).symm
  refine ⟨VarNegCases P, ⟨G, VarNegCases.midMem, fun a b r hr => ?_⟩, VarNegCases.of, ?_,
    fun O' h => hmodAux O' (.of_forall fun n => (S n).2 O' h)⟩
  · have ha := le_max_left a.depth b.depth
    have hb := le_max_right a.depth b.depth
    rw [(hG _).mat231 ha hb, (hG _).mat231 (b := .midMem a b r) (Nat.le_succ_of_le ha) le_rfl,
      (hG _).mat231 (a := .midMem a b r) le_rfl (Nat.le_succ_of_le hb)]
    exact hdivAux _ (S _) a b rfl r hr
  · apply TensVal.ext; funext x
    exact hG 0 { x with y := VarNegCases.of ∘ x.y } fun _ => le_rfl
/-- 选取Q实现comapSm等式 -/
theorem isGalLeRank: ∃ (Q:Type) (G:IccMaxD Q) (i:P → Q), G.toTensVal.comapSm i = F :=
  let ⟨Q, G, i, h, _⟩ := F.comapSm61 none (by simp [DepthH]); ⟨Q, G, i, h⟩
/-- 选取Q满足G.distLeAdd -/
theorem comapSm43 {O:MemMaxMax} (hF:F.distLeAdd O) :
    ∃ (Q:Type) (G:IccMaxD Q) (i:P → Q), G.toTensVal.comapSm i = F ∧ G.distLeAdd O :=
  let ⟨Q, G, i, h, h'⟩ := F.comapSm61 (some O) (fun _ h => Option.some.inj h ▸ hF); ⟨Q, G, i, h, h' O rfl⟩
end TensVal
end APF
end

/- P.M85748 -/
section
namespace APF.DCB
open Finset hPow7 Classical AbsHom
open Fintype (card)
noncomputable section
/-- InrD含t及h -/
structure InrD (X:Type) (J z:ℕ) where
  t:Fin J → X → ℤ
  h:Fin J → ℤ
  dg:Bool → Fin (z+1) → X → SignType
/-- 按两类分支定义BsA -/
abbrev BsA (J z:ℕ) := Fin J ⊕ Option (Fin 3 × Fin (z+1))
variable {X Bl:Type} {J z:ℕ}
/-- 用向量定义signType -/
def InrD.signType (B:InrD X J z) (lo hi:ℕ) (c:Fin 3) (k:Fin (z+1)) (x:X):SignType × ℤ :=
  ![(B.dg false k x, (lo:ℤ)-k.1), (B.dg true k x, -((hi:ℤ)+k.1)), (-B.dg false k x, (lo:ℤ)-k.1)] c
/-- 按左右分支定义term -/
def InrD.term (B:InrD X J z) (lo hi i:ℕ) (I:X → Prop) (x:X):BsA J z → sm3 :=
  Sum.elim (fun j => (B.t j x:sm3)*mono i (1, -B.h j)) fun o =>
    o.elim (adjTop (I x)) fun d => mono i (B.signType lo hi d.1 d.2 x)
/-- 定义Spec -/
def InrD.Spec (B:InrD X J z) (lo hi acc:ℕ) (I:X → Prop):Prop :=
  (∀ j, -(lo:ℤ) ≤ B.h j ∧ B.h j < hi) ∧ ∀ x, (adjTop (I x):ℚ) = ∑ j, (2:ℚ)^B.h j*B.t j x +
      ∑ k, ((B.dg false k x:ℤ):ℚ)*2^((k.1:ℤ)-lo) + ∑ k, ((B.dg true k x:ℤ):ℚ)*2^(hi+k.1) ∧
    |∑ k, ((B.dg false k x:ℤ):ℚ)*2^((k.1:ℤ)-lo)| ≤ 1/2^acc
/-- 整数运算得|E|≤2^z -/
private lemma absDivAbsPos {E:ℤ} {lo acc:ℕ} (h: |(E:ℚ)/2^lo| ≤ 1/2^acc) (hz:lo ≤ acc+z) :
    |E| ≤ 2^z := by
  rw [abs_div, abs_of_pos (by positivity:(0:ℚ) < 2^lo), div_le_div_iff₀ (by positivity) (by positivity),
    one_mul] at h
  have h': |(E:ℚ)| * 2^acc ≤ 2^z*2^acc :=
    h.trans (by rw [← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega))
  exact_mod_cast le_of_mul_le_mul_right h' (by positivity)
/-- 选取B满足B.Spec -/
theorem exValSpec {I:X → Prop} {_:DecidablePred I} {ValH:(X → ℤ) → Prop} {lo hi acc:ℕ}
    (h:MvPHouse (fun x => if I x then 1 else 0) ValH J lo hi acc z) (hz:lo ≤ acc+z) :
    ∃ B:InrD X J z, (∀ j, ValH (B.t j)) ∧ B.Spec lo hi acc I := by
  obtain ⟨t, h, E, Z, ht, hx⟩ := h
  choose contDiffAtA hE using fun x => expBd5 (absDivAbsPos (hx x).2.1 hz)
  choose der3 hZImpl using fun x => expBd5 (hx x).2.2
  have hEImpl: ∀ x, ∑ k, ((contDiffAtA x k:ℤ):ℚ)*2^((k.1:ℤ)-lo) = E x/2^lo := fun x => by
    rw [hE x, Int.cast_sum, sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_div_assoc]
  have hZ': ∀ x, ∑ k, ((der3 x k:ℤ):ℚ)*2^(hi+k.1) = 2^hi*Z x := fun x => by
    rw [hZImpl x, Int.cast_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [pow_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_left_comm]
  refine ⟨⟨t, h, fun c k x => cond c (der3 x k) (contDiffAtA x k)⟩, fun j => (ht j).1, fun j => (ht j).2, fun x => ?_⟩
  simp only [Bool.cond_true, Bool.cond_false, hEImpl, hZ']
  refine ⟨?_, (hx x).2.1⟩
  rw [← (hx x).1, indep5]
  split_ifs with hI <;> simp [hI]
/-- 用基数定义mulEqZero -/
def mulEqZero [Fintype Bl] (st:Bl → BsA J z) (c:Fin 3):ℕ := #{b | ∃ k, st b = .inr (some (c, k))}
/-- 验证二进循环的s.elim -/
def CharZero4 [Fintype Bl] (κ:ℕ) (s:amAlg) (st:Bl → BsA J z):Prop :=
  s.elim ((∀ b, st b ≠ .inr none) ∧ mulEqZero st 2 = 0 ∧ mulEqZero st 0 ≤ κ ∧ mulEqZero st 1 ≤ κ) fun c =>
    cond c ((∀ b, st b ≠ .inr none) ∧ mulEqZero st 2 = 0 ∧ mulEqZero st 0 ≤ κ ∧ κ < mulEqZero st 1)
      ((∀ b j, st b ≠ .inl j) ∧ mulEqZero st 1 = 0 ∧ κ < mulEqZero st 0)
/-- 用求和定义matNeAbs -/
def InrD.matNeAbs [Fintype Bl] (B:InrD X J z) (lo hi i κ:ℕ) (I:X → Prop) (x:Bl → X) (s:amAlg):sm3 :=
  ∑ st:Bl → BsA J z, adjTop (CharZero4 κ s st) * ∏ b, B.term lo hi i I (x b) (st b)
/-- 要求∃k,s=.inr (some (c,k)) -/
private def InrInl8 (c:Fin 3) (s:BsA J z):Prop := ∃ k, s = .inr (some (c, k))
/-- 定义InlInr5 -/
private def InlInr5 (s:BsA J z):Prop := (∀ j, s ≠ .inl j) ∧ ¬ InrInl8 1 s
/-- 要求s≠.inr none∧¬ InrInl8 2 s -/
private def Inr2 (s:BsA J z):Prop := s ≠ .inr none ∧ ¬ InrInl8 2 s
section values
variable {B:InrD X J z} {lo hi acc i:ℕ} {I:X → Prop}
/-- 用求和定义oneA -/
private def InrD.oneA (B:InrD X J z) (lo:ℕ) (x:X):ℚ := ∑ k, ((B.dg false k x:ℤ):ℚ)*2^((k.1:ℤ)-lo)
/-- 把ev值写成二的幂 -/
private lemma termEqPow2 (x:X) (j:Fin J):ev (B.term lo hi i I x (.inl j)) = 2^B.h j*B.t j x := by
  simp [InrD.term, searchMvP, depFinsupp2, smEqZ3, mul_comm]
/-- 将ev值化为adjTop (I x) -/
private lemma termE2 (x:X):ev (B.term lo hi i I x (.inr none)) = adjTop (I x) := someEq _
/-- 将ev化为积 -/
private lemma termEqPow (x:X) (k:Fin (z+1)) :
    ev (B.term lo hi i I x (.inr (some (0, k)))) = ((B.dg false k x:ℤ):ℚ)*2^((k.1:ℤ)-lo) := by
  simp [InrD.term, InrD.signType, depFinsupp2]
/-- 将ev化为积 -/
private lemma termEqPow3 (x:X) (k:Fin (z+1)) :
    ev (B.term lo hi i I x (.inr (some (1, k)))) = ((B.dg true k x:ℤ):ℚ)*2^(hi+k.1) := by
  rw [← zpow_natCast, Nat.cast_add, ← neg_neg ((hi:ℤ)+k.1)]
  exact depFinsupp2 _
/-- 将ev化为相反数 -/
private lemma termEqPow4 (x:X) (k:Fin (z+1)) :
    ev (B.term lo hi i I x (.inr (some (2, k)))) = -(((B.dg false k x:ℤ):ℚ)*2^((k.1:ℤ)-lo)) := by
  simp [InrD.term, InrD.signType, depFinsupp2]
/-- 由sum_sum_type推得sumEqInl2 -/
private lemma sumEqInl2 (f:BsA J z → ℚ): ∑ s, f s = ∑ j, f (.inl j)+(f (.inr none) +
    (∑ k, f (.inr (some (0, k))) + ∑ k, f (.inr (some (1, k))) + ∑ k, f (.inr (some (2, k))))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_three]
/-- 分情形，把和式化为cond -/
private lemma termEq (x:X) (v:Bool) :
    ∑ s, adjTop (v = decide (InrInl8 0 s))*(adjTop (InlInr5 s)*ev (B.term lo hi i I x s)) =
      cond v (B.oneA lo x) (adjTop (I x)-B.oneA lo x) := by
  rw [sumEqInl2]
  simp only [termEqPow2, termE2, termEqPow, termEqPow3, termEqPow4]
  cases v <;> simp [InrInl8, InlInr5, InrD.oneA, sub_eq_add_neg]
/-- 分情形，把和式化为cond -/
private lemma inrEq (h:B.Spec lo hi acc I) (x:X) (v:Bool) :
    ∑ s, adjTop (v = decide (InrInl8 0 s))*(adjTop (Inr2 s)*ev (B.term lo hi i I x s)) =
      cond v (B.oneA lo x) (adjTop (I x)-B.oneA lo x) := by
  rw [sumEqInl2, (h.2 x).1, add_right_comm (∑ j, (2:ℚ)^B.h j*B.t j x)]
  simp only [termEqPow2, termE2, termEqPow, termEqPow3, termEqPow4]
  cases v <;> simp [InrInl8, Inr2, InrD.oneA]
/-- 构造AMAlg2所需见证 -/
private lemma term5 (x:X) {s:BsA J z} (hs:InrInl8 1 s):AMAlg2 hi (ev (B.term lo hi i I x s)) := by
  obtain ⟨k, rfl⟩ := hs
  exact ⟨B.dg true k x*2^k.1, by rw [termEqPow3, zpow_natCast, pow_add]; push_cast; ring⟩
/-- 用destZpowAdd推出AMAlg2 -/
private lemma term3 (h:B.Spec lo hi acc I) (x:X) (s:BsA J z) :
    AMAlg2 (-lo) (ev (B.term lo hi i I x s)) := by
  have hE: ∀ k:Fin (z+1), AMAlg2 (-lo) (((B.dg false k x:ℤ):ℚ)*2^((k.1:ℤ)-lo)) := fun k =>
    destZpowAdd ⟨B.dg false k x, mul_comm _ _⟩ (by omega)
  rcases s with j | _ | ⟨c, k⟩
  · exact destZpowAdd ⟨_, termEqPow2 x j⟩ (h.1 j).1
  · exact termE2 (B := B) x ▸ destZpowAdd (exactsA _) (by omega)
  · fin_cases c
    · exact termEqPow (B := B) x k ▸ hE k
    · exact destZpowAdd (term5 x ⟨k, rfl⟩) (by omega)
    · simpa [termEqPow4] using some2 someA (hE k)
/-- 用mono3推出CoeffSupp -/
private lemma termA2 (x:X) (s:BsA J z):CoeffSupp i (i+1) (B.term lo hi i I x s) := by
  rcases s with j | _ | d
  · exact (CoeffSupp.natAbsMvP _).mul (mono3 _ le_rfl i.lt_succ_self)
  · exact (SignExacts.adjTop _).epA
  · exact mono3 _ le_rfl i.lt_succ_self
variable [Fintype Bl] {κ:ℕ}
/-- 验证积满足BsA -/
private lemma term4 (x:Bl → X) (s:amAlg):ev (B.matNeAbs lo hi i κ I x s) =
    ∑ st:Bl → BsA J z, adjTop (CharZero4 κ s st) * ∏ b, ev (B.term lo hi i I (x b) (st b)) :=
  (coeffSumE _ _).trans (sum_congr rfl fun st _ => by rw [← ev, searchMvP, someEq, coeff16])
/-- 把mulEqZero化为基数 -/
private lemma unfoldEq16 (st:Bl → BsA J z) (c:Fin 3):mulEqZero st c = #{b | InrInl8 c (st b)} := by
  unfold mulEqZero InrInl8
  congr
/-- 由sum_comm推得sumEqMul8 -/
private lemma sumEqMul8 (w:ℕ → Prop) (L:BsA J z → Prop) (g:Bl → BsA J z → ℚ) :
    ∑ st:Bl → BsA J z, adjTop ((∀ b, L (st b)) ∧ w (mulEqZero st 0)) * ∏ b, g b (st b) =
      ∑ S:Bl → Bool, adjTop (w #{b | S b = true}) *
        ∏ b, ∑ s, adjTop (S b = decide (InrInl8 0 s))*(adjTop (L s)*g b s) := by
  simp only [← sum8, prod_mul_distrib, prodId, ← funext_iff, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun st _ => ?_
  simp only [mul_left_comm (adjTop (w _):ℚ), sum4, decide_eq_true_eq]
  rw [← mul11, mul_assoc, unfoldEq16]
/-- 化简证mulEqZero为零的判据 -/
private lemma iffAcc {st:Bl → BsA J z} {c:Fin 3}:mulEqZero st c = 0 ↔ ∀ b, ¬ InrInl8 c (st b) := by
  simp [mulEqZero, InrInl8]
/-- 由termEq推得condStrictBd -/
private lemma condStrictBd (x:Bl → X):ev (B.matNeAbs lo hi i κ I x (some false)) =
    ∑ S:Bl → Bool, adjTop (κ < #{b | S b = true}) *
      ∏ b, cond (S b) (B.oneA lo (x b)) (adjTop (I (x b))-B.oneA lo (x b)) := by
  simp only [← termEq (hi := hi) (i := i)]
  rw [term4, ← sumEqMul8 (κ < ·) InlInr5 fun b => fun s => ev (B.term lo hi i I (x b) s)]
  refine sum_congr rfl fun st _ => congrArg (· * _) (propextExactsEq ?_)
  simp only [CharZero4, Option.elim, Bool.cond_false, iffAcc, InlInr5, forall_and, and_assoc]
/-- 由inrEq推得condBd -/
private lemma condBd (h:B.Spec lo hi acc I) (x:Bl → X) :
    ev (B.matNeAbs lo hi i κ I x none)+ev (B.matNeAbs lo hi i κ I x (some true)) =
    ∑ S:Bl → Bool, adjTop (#{b | S b = true} ≤ κ) *
      ∏ b, cond (S b) (B.oneA lo (x b)) (adjTop (I (x b))-B.oneA lo (x b)) := by
  simp only [← inrEq (i := i) h]
  rw [term4, term4, ← sumEqMul8 (· ≤ κ) Inr2 fun b => fun s => ev (B.term lo hi i I (x b) s),
    ← sum_add_distrib]
  refine sum_congr rfl fun st _ => ?_
  rw [← add_mul]
  congr 1
  simp only [CharZero4, Option.elim, Bool.cond_true, iffAcc, Inr2, forall_and, and_assoc, ← not_le]
  by_cases h1:mulEqZero st 1 ≤ κ <;> simp [h1, -not_le]
/-- 分类，把和式化为adjTop -/
private lemma sum338 (h:B.Spec lo hi acc I) (x:Bl → X) :
    ∑ s, ev (B.matNeAbs lo hi i κ I x s) = adjTop (∀ b, I (x b)) := by
  rw [sumEqAdd, ← add_assoc, condBd h, condStrictBd, ← sum_add_distrib]
  have honeA: ∀ n:ℕ, (adjTop (n ≤ κ)+adjTop (κ < n):ℚ) = 1 := fun n => by
    by_cases hn:n ≤ κ <;> simp [hn, ← not_le]
  simp only [← add_mul, honeA, one_mul]
  rw [sum8 fun b v => cond v (B.oneA lo (x b)) (adjTop (I (x b))-B.oneA lo (x b)), ← prodId]
  simp
/-- 分类时用商控制绝对值 -/
private lemma cardAcc (h:B.Spec lo hi acc I) (x:Bl → X) :
    |ev (B.matNeAbs lo hi i κ I x (some false))| ≤ 2^(2*card Bl)/2^(acc*κ) := by
  let g:Bl → amAlg → ℚ := fun b s => s.elim (adjTop (I (x b))-B.oneA lo (x b)) fun c => cond c 0 (B.oneA lo (x b))
  have hg: ∀ b, ∑ t, g b t = adjTop (I (x b)) := fun b => by simp [g]
  have hS := cond3 (fun S => adjTop (κ < #{b | S b = true})) g
  simp only [decide_eq_true_eq, hg] at hS
  rw [condStrictBd]
  refine (hS.symm ▸ cardDivLeOne g (fun b => ?_) fun b => (h.2 (x b)).2 :)
  rw [hg]
  by_cases hI:I (x b) <;> simp [hI]
/-- 用someA推出AMAlg2 -/
private lemma card76 (h:B.Spec lo hi acc I) (x:Bl → X) (s:amAlg) {n:ℕ}
    (hn: ∀ st:Bl → BsA J z, CharZero4 κ s st → n ≤ mulEqZero st 1) :
    AMAlg2 (hi*n-lo*card Bl) (ev (B.matNeAbs lo hi i κ I x s)) := by
  rw [term4]
  refine sumMem7 fun st _ => ?_
  by_cases hst:CharZero4 κ s st
  swap
  · rw [valEqZero9 hst, zero_mul]
    exact someA
  have hfac: ∀ b, AMAlg2 ((if InrInl8 1 (st b) then (hi:ℤ) else 0)-lo) (ev (B.term lo hi i I (x b) (st b))) := by
    intro b
    split_ifs with hb
    · exact destZpowAdd (term5 _ hb) (by omega)
    · exact zero_sub (lo:ℤ) ▸ term3 h _ _
  rw [one2 hst, one_mul]
  refine destZpowAdd (sumProd2 univ hfac) ?_
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul,
    mul_comm _ (lo:ℤ), mul_comm _ (hi:ℤ)]
  gcongr
  exact unfoldEq16 st 1 ▸ hn st hst
end values
/-- 线性组合验证ConstSaturation -/
theorem termSumA [Fintype Bl] {B:InrD X J z} {lo hi acc D i κ:ℕ} {I:X → Prop} (h:B.Spec lo hi acc I)
    {p:AMAlgD} (h1:p.e+2*card Bl ≤ acc*κ) (h2:lo*card Bl ≤ p.b) (h3:p.ζ+lo*card Bl ≤ hi*κ)
    (x:Bl → X) (h4: ∀ s, idealEqLog D (B.matNeAbs lo hi i κ I x s) ≤ 2^p.m) :
    ConstSaturation D i p (∀ b, I (x b)) (B.matNeAbs lo hi i κ I x) where
  epA _ := CoeffSupp.mprA fun _ _ => (SignExacts.adjTop _).epA.mul (CoeffSupp.inlMemInr fun _ _ => termA2 _ _)
  sum := sum338 h x
  small := (cardAcc h x).trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul, add_comm]
    exact pow_le_pow_right₀ one_le_two h1)
  pole := by
    have:(lo:ℤ)*card Bl ≤ p.b := by exact_mod_cast h2
    exact destZpowAdd (card76 h x _ fun _ _ => Nat.zero_le _) (by push_cast; linarith)
  div := by
    have:(p.ζ:ℤ)+lo*card Bl ≤ hi*κ := by exact_mod_cast h3
    exact destZpowAdd (card76 h x _ fun _ hst => hst.2.2.2.le) (by linarith)
  norm := h4
end
end APF.DCB
end

/- P.M41147 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open Fintype (card)
noncomputable section
open W (F)
/-- 用p刻画(adjTop p:F)=1 -/
lemma pIff3 (p:Prop):(adjTop p:F) = 1 ↔ p := by
  by_cases h:p <;> simp [h]
/-- 反证证使a c与adjTop相等 -/
lemma exTwoEx (a:Bool → F) (h: ¬ (a false = 1 ∧ a true = 1)) :
    ∃! s:amAlg, ∀ c, a c = adjTop (s = some c) := by
  have two: ∀ x:F, x = 0 ∨ x = 1 := by decide
  refine existsUnique_of_exists_of_unique ?_ fun s t hs ht => ?_
  · rcases two (a false) with h0 | h0 <;> rcases two (a true) with h1 | h1
    · exact ⟨none, by simp [h0, h1]⟩
    · exact ⟨some true, by simp [h0, h1]⟩
    · exact ⟨some false, by simp [h0, h1]⟩
    · exact absurd ⟨h0, h1⟩ h
  · refine Option.ext fun c => ?_
    rw [← pIff3 (s = some c), ← pIff3 (t = some c), ← hs, ← ht]
variable {V B:Type} [Fintype V]
/-- 逐点，把amAlg化为adjTop -/
lemma sm104 (σ:ℕ) (a:V → Bool → F) (h: ∀ v, ¬ (a v false = 1 ∧ a v true = 1)) :
    ∑ st:V → amAlg, (adjTop (CutOutWt σ st)*adjTop (∀ v c, a v c = adjTop (st v = some c)):sm3) =
      adjTop (∀ c, #{v | a v c = 1} ≤ σ) := by
  choose s hs hu using fun v => exTwoEx (a v) (h v)
  have e: ∀ st:V → amAlg, (∀ v c, a v c = adjTop (st v = some c)) ↔ st = s :=
    fun st => ⟨fun H => funext fun v => hu v _ (H v), fun H v => H ▸ hs v⟩
  simp only [e, mul_comm (adjTop (CutOutWt σ _))]
  rw [sum4 s fun st => adjTop (CutOutWt σ st)]
  refine propextExactsEq (forall_congr' fun c => ?_)
  simp only [hs _ c, pIff3]
/-- 逐项证F对积的封闭性 -/
lemma inlLeProd [Fintype B] (σ:ℕ) (g:V → amAlg → sm3) (g':V → (Bool ⊕ B → F) → sm3)
    (hg: ∀ v s, g v s = ∑ b:Bool ⊕ B → F, adjTop (∀ c, b (.inl c) = adjTop (s = some c))*g' v b)
    (hz: ∀ v b, b (.inl false) = 1 → b (.inl true) = 1 → g' v b = 0) :
    ∑ st:V → amAlg, adjTop (CutOutWt σ st) * ∏ v, g v (st v) =
      ∑ β:V → Bool ⊕ B → F, adjTop (∀ c, #{v | β v (.inl c) = 1} ≤ σ) * ∏ v, g' v (β v) := by
  simp only [hg, ← sum8, prod_mul_distrib, prodId, mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun β _ => ?_
  rw [← sum_mul]
  by_cases h: ∀ v, ¬ (β v (.inl false) = 1 ∧ β v (.inl true) = 1)
  · rw [sm104 σ (fun v c => β v (.inl c)) h]
  · push Not at h
    obtain ⟨v, h0, h1⟩ := h
    rw [prod_eq_zero (mem_univ v) (hz v _ h0 h1), mul_zero, mul_zero]
/-- 逐点，将F展开为二重和 -/
lemma inlEqSum3 {Q R U C:Type} [Fintype Q] [Fintype R] [Fintype U] [Fintype C]
    (G:(Q → R → F) → (Q × U → C → F) → sm3) :
    ∑ ω:Q → R ⊕ U × C → F, G (fun q r => ω q (.inl r)) (fun v b => ω v.1 (.inr (v.2, b))) = ∑ κ, ∑ β, G κ β := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    ⟨fun ω => (fun q r => ω q (.inl r), fun v b => ω v.1 (.inr (v.2, b))),
      fun p q => Sum.elim (p.1 q) fun r => p.2 (q, r.1) r.2, fun ω => ?_, fun _ => rfl⟩ _ _ fun _ => rfl
  funext q r
  cases r <;> rfl
end
end APF.DCB
end

/- P.M94825 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open Fintype (card)
noncomputable section
variable {S:Type} [Fintype S] {D lo hi:ℕ}
/-- 逐分支定义sm251 -/
def sm251:{B:ℕ} → (Fin B → S → S → sm3) → (S → sm3) → S → sm3
  | 0, _, v => v
  | _+1, mat24, v => fun s => ∑ s', mat24 0 s s'*sm251 (fun c => mat24 c.succ) v s'
/-- 将sm251 mat24 v s展开为求和 -/
lemma smEqMat6 {B:ℕ} (mat24:Fin (B+1) → S → S → sm3) (v:S → sm3) (s:S) :
    sm251 mat24 v s = ∑ s', mat24 0 s s'*sm251 (fun c => mat24 c.succ) v s' := rfl
/-- 化简证交换两重求和次序 -/
lemma smEqMat3 {B:ℕ} (u:S → sm3) (mat24:Fin (B+1) → S → S → sm3) (v:S → sm3) :
    ∑ s, u s*sm251 mat24 v s = ∑ s', (∑ s, u s*mat24 0 s s')*sm251 (fun c => mat24 c.succ) v s' := by
  simp only [smEqMat6 mat24, mul_sum, sum_mul, mul_assoc]
  exact sum_comm
/-- 改写得S,G (Fin.cons s sg) -/
lemma cons18 {n:ℕ} (G:(Fin (n+1) → S) → sm3) :
    ∑ sg, G sg = ∑ s, ∑ sg:Fin n → S, G (Fin.cons s sg) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => S) _ _ fun _ => rfl).symm
/-- 对B归纳，将积展开为求和 -/
lemma lastEqSm {B:ℕ} (u:S → sm3) (mat24:Fin B → S → S → sm3) (v:S → sm3) :
    ∑ sg:Fin (B+1) → S, u (sg 0)*v (sg (.last B)) * ∏ c, mat24 c (sg c.castSucc) (sg c.succ) =
      ∑ s, u s*sm251 mat24 v s := by
  induction B generalizing u with
  | zero => rw [cons18]; simp [sm251]
  | succ B ih =>
    rw [smEqMat3, ← ih, cons18, sum_comm]
    refine sum_congr rfl fun sg _ => ?_
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun s _ => ?_
    rw [Fin.prod_univ_succ]
    simp only [← Fin.succ_last, Fin.cons_succ, Fin.cons_zero, Fin.castSucc_zero, ← Fin.succ_castSucc]
    ring
/-- 用hvAux推出CoeffSupp -/
lemma smMat94 {B:ℕ} {mat24:Fin B → S → S → sm3} {v:S → sm3} (h: ∀ c s s', CoeffSupp lo hi (mat24 c s s'))
    (hvAux: ∀ s, CoeffSupp lo hi (v s)) (s:S):CoeffSupp lo hi (sm251 mat24 v s) := by
  induction B generalizing s with
  | zero => exact hvAux s
  | succ B ih => exact CoeffSupp.mprA fun s' _ => (h 0 s s').mul (ih (fun c => h c.succ) s')
/-- 用2^(B*(g+m)+m)控制idealEqLog -/
lemma smLePow6 {B g m:ℕ} {mat24:Fin B → S → S → sm3} {v:S → sm3} (hS:card S ≤ 2^g)
    (h: ∀ c s s', idealEqLog D (mat24 c s s') ≤ 2^m) (hvAux: ∀ s, idealEqLog D (v s) ≤ 2^m) (s:S) :
    idealEqLog D (sm251 mat24 v s) ≤ 2^(B*(g+m)+m) := by
  induction B generalizing s with
  | zero => simpa [sm251] using hvAux s
  | succ B ih =>
    refine (sumBd2 _ _).trans ((sumLePow2 hS fun s' =>
      mulLePow9 (h 0 s s') (ih (fun c => h c.succ) s')).trans (le_of_eq ?_))
    congr 1
    ring
end
end APF.DCB
end

/- P.M18493 -/
section
namespace APF.DCB
open Finset hPow7 Classical
open Fintype (card)
noncomputable section
section
variable {S A B J C C':Type} [Fintype S] [Fintype A] [Fintype B] [Fintype J]
/-- 定义Sm28 -/
def Sm28 (c:S → C) (v:S → sm3) (n:A → C) (v':A → sm3):Prop :=
  ∀ k, ∑ s, adjTop (c s = k)*v s = ∑ a, adjTop (n a = k)*v' a
namespace Sm28
variable {c:S → C} {v:S → sm3} {n:A → C} {v':A → sm3}
/-- 逐项证交换两重求和次序 -/
private lemma pairEqBd (G:C → sm3) {T:Finset C} (hT: ∀ s, c s ∈ T) :
    ∑ s, G (c s)*v s = ∑ k ∈ T, G k * ∑ s, adjTop (c s = k)*v s := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single_of_mem (c s) (hT s) fun k _ hk => by rw [valEqZero9 hk.symm, zero_mul, mul_zero], one2 rfl,
    one_mul]
/-- 由sum_congr推得expBd -/
lemma expBd (h:Sm28 c v n v') (G:C → sm3): ∑ s, G (c s)*v s = ∑ a, G (n a)*v' a := by
  rw [pairEqBd G (T := univ.image c ∪ univ.image n) (by simp),
    pairEqBd G (T := univ.image c ∪ univ.image n) (by simp)]
  exact sum_congr rfl fun k _ => by rw [h k]
/-- 逐项证连乘保持Sm28 -/
lemma prodSubms {S:J → Type} [∀ j, Fintype (S j)] {c: ∀ j, S j → C} {v: ∀ j, S j → sm3} {n:J → A → C}
    {v':J → A → sm3} (h: ∀ j, Sm28 (c j) (v j) (n j) (v' j)) :
    Sm28 (fun (s: ∀ j, S j) j => c j (s j)) (fun s => ∏ j, v j (s j)) (fun (a:J → A) j => n j (a j))
      fun a => ∏ j, v' j (a j) := by
  intro k
  simp only [funext_iff, ← prodId, ← prod_mul_distrib]
  rw [sum8 fun j s => adjTop (c j s = k j)*v j s, sum8 fun j a => adjTop (n j a = k j)*v' j a]
  exact prod_congr rfl fun j _ => h j (k j)
end Sm28
end
/-- 用基数定义sm18 -/
def sm18 {U:Type} [Fintype U] (st:U → amAlg) (c:Bool):ℕ := #{v | st v = some c}
/-- 要求存在Y满足有界条件 -/
def Sm53 (D i:ℕ) (p:AMAlgD) (U:Type) [Fintype U] (m:ℕ) {A:Type} [Fintype A] (w:sm3) (w':A → sm3)
    (n:A → Bool → ℕ):Prop :=
  ∃ (Y:Type) (_:Fintype Y) (L:Y → sm3) (I:Y → U → Prop) (g:Y → U → amAlg → sm3),
    (∀ y, CoeffSupp 0 i (L y)) ∧ ∑ y, idealEqLog D (L y) ≤ 2^m ∧ (∀ y v, ConstSaturation D i p (I y v) (g y v)) ∧
    w = ∑ y, L y * ∏ v, adjTop (I y v) ∧
    ∀ G:(Bool → ℕ) → sm3, ∑ y, L y * ∑ st:U → amAlg, G (sm18 st) * ∏ v, g y v (st v) = ∑ a, G (n a)*w' a
section
variable {U U' J Y:Type} [Fintype U] [Fintype U'] [Fintype J] [Fintype Y]
/-- 逐点，将sm18值化为sm18 st -/
lemma cardCompGt (e:U' ≃ U) (st:U → amAlg):sm18 (fun v => st (e v)) = sm18 st := by
  funext c
  simp only [sm18, card_filter]
  exact e.sum_comp fun v => if st v = some c then 1 else 0
/-- 逐点证核对elim对sm18的影响 -/
lemma elim46 (st:U → amAlg):sm18 (Sum.elim st fun _:U' => none) = sm18 st := by
  funext c
  simp only [sm18, card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false,
    sum_const_zero, add_zero]
  rfl
/-- 逐点，将sm18 st展开为求和 -/
lemma sum431 (st:J × U → amAlg):sm18 st = ∑ j, sm18 fun v => st (j, v) := by
  funext c
  simp only [sm18, card_filter, Fintype.sum_prod_type, Finset.sum_apply]
/-- 将积展开为求和 -/
lemma sumSumEq (L:Y → sm3) (g:Y → U → amAlg → sm3) (G:(Bool → ℕ) → sm3) :
    ∑ y, L y * ∑ st:U → amAlg, G (sm18 st) * ∏ v, g y v (st v) =
      ∑ t:Y × (U → amAlg), G (sm18 t.2)*(L t.1 * ∏ v, g t.1 v (t.2 v)) := by
  simp only [Fintype.sum_prod_type, mul_sum, mul_left_comm]
end
namespace Sm53
variable {D i u m m':ℕ} {p:AMAlgD} {U U' A B J:Type} [Fintype U] [Fintype U'] [Fintype A] [Fintype B]
  [Fintype J] {w:sm3} {w':A → sm3} {n:A → Bool → ℕ}
/-- 逐项得Sm53 D i p U' m w w' n -/
lemma rename (h:Sm53 D i p U m w w' n) (e:U' ≃ U):Sm53 D i p U' m w w' n := by
  obtain ⟨Y, iY, L, I, g, hL, hn, hg, hw, hG⟩ := h
  refine ⟨Y, iY, L, fun y v => I y (e v), fun y v => g y (e v), hL, hn, fun y v => hg y (e v), ?_, fun G => ?_⟩
  · rw [hw]
    exact sum_congr rfl fun y _ => by rw [e.prod_comp fun v => adjTop (I y v)]
  · rw [← hG]
    refine sum_congr rfl fun y _ => congrArg _ (Fintype.sum_equiv (e.arrowCongr (.refl _)) _ _ fun st => ?_)
    rw [← cardCompGt e, ← e.prod_comp]
    simp
/-- 推出Sm53 D i p (U ⊕ U') m w w' n -/
lemma mvPId6 (h:Sm53 D i p U m w w' n) (U':Type) [Fintype U']:Sm53 D i p (U ⊕ U') m w w' n := by
  obtain ⟨Y, iY, L, I, g, hL, hn, hg, hw, hG⟩ := h
  refine ⟨Y, iY, L, fun y => Sum.elim (I y) fun _ => True, fun y => Sum.elim (g y) fun _ s => adjTop (s = none), hL, hn,
    ?_, ?_, fun G => ?_⟩
  · rintro y (v | v)
    exacts [hg y v, ConstSaturation.sumSmallGt p]
  · simpa [Fintype.prod_sum_type] using hw
  · rw [← hG]
    refine sum_congr rfl fun y _ => congrArg _ ?_
    rw [inlEqSum]
    refine sum_congr rfl fun st _ => ?_
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, prodId, ← funext_iff, ← mul_assoc,
      mul_comm _ (adjTop _)]
    simp only [mul_assoc]
    rw [sum4 (fun _ => none) fun st':U' → amAlg => G (sm18 (Sum.elim st st')) * ∏ v, g y v (st v),
      elim46]
/-- 化简得Sm53 D i p (Fin u) m w w' n -/
lemma fin (h:Sm53 D i p U m w w' n) (hu:card U ≤ u):Sm53 D i p (Fin u) m w w' n :=
  (h.mvPId6 (Fin (u-card U))).rename (Fintype.equivOfCardEq (by simp; omega))
/-- 逐项比较证求和保持Sm53 -/
lemma inlMemInr {w:J → sm3} {w':J → A → sm3} {n:J → A → Bool → ℕ} (h: ∀ j, Sm53 D i p U m (w j) (w' j) (n j)) :
    Sm53 D i p (J × U) (card J*m) (∏ j, w j) (fun a:J → A => ∏ j, w' j (a j)) fun a => ∑ j, n j (a j) := by
  choose Y iY L I g hL hn hg hw hG using h
  refine ⟨∀ j, Y j, inferInstance, fun y => ∏ j, L j (y j), fun y v => I v.1 (y v.1) v.2,
    fun y v => g v.1 (y v.1) v.2, fun y => CoeffSupp.inlMemInr fun j _ => hL j _, ?_, fun y v => hg _ _ _, ?_, fun G => ?_⟩
  · calc _ ≤ ∑ y: ∀ j, Y j, ∏ j, idealEqLog D (L j (y j)) := sum_le_sum fun y _ => prodBd _ _
      _ = ∏ j, ∑ y, idealEqLog D (L j y) := sum8 fun j y => idealEqLog D (L j y)
      _ ≤ ∏ _j:J, (2:ℝ)^m := prod_le_prod₀ (fun j _ => sum_nonneg fun y _ => valNN _ _) fun j _ => hn j
      _ = _ := by rw [prod_const, card_univ, ← pow_mul, mul_comm]
  · simp only [hw, ← sum8, prod_mul_distrib, Fintype.prod_prod_type]
  · have hSmGt j:Sm28 (fun t:Y j × (U → amAlg) => sm18 t.2) (fun t => L j t.1 * ∏ v, g j t.1 v (t.2 v))
        (n j) (w' j) :=
      fun k => (sumSumEq (L j) (g j) fun c => adjTop (c = k)).symm.trans (hG j fun c => adjTop (c = k))
    rw [← (Sm28.prodSubms hSmGt).expBd fun k => G (∑ j, k j), sumSumEq]
    refine Fintype.sum_equiv ⟨fun t j => (t.1 j, fun v => t.2 (j, v)),
      fun t => (fun j => (t j).1, fun v => (t v.1).2 v.2), fun _ => rfl, fun _ => rfl⟩ _ _ fun t => ?_
    simp only [Equiv.coe_fn_mk, sum431 t.2, Fintype.prod_prod_type, prod_mul_distrib]
/-- 逐项比较传递Sm53条件 -/
lemma comapMap {w:B → sm3} {w':B → A → sm3} {n:B → A → Bool → ℕ} (h: ∀ b, Sm53 D i p U m (w b) (w' b) (n b))
    (M:B → sm3) (he: ∀ b, CoeffSupp 0 i (M b)) (hM: ∑ b, idealEqLog D (M b) ≤ 2^m') :
    Sm53 D i p U (m'+m) (∑ b, M b*w b) (fun a:B × A => M a.1*w' a.1 a.2) fun a => n a.1 a.2 := by
  choose Y iY L I g hL hn hg hw hG using h
  refine ⟨Σ b, Y b, inferInstance, fun y => M y.1*L y.1 y.2, fun y => I y.1 y.2, fun y => g y.1 y.2,
    fun y => (he _).mul (hL _ _), ?_, fun y v => hg _ _ _, ?_, fun G => ?_⟩
  · calc _ ≤ ∑ y:Σ b, Y b, idealEqLog D (M y.1)*idealEqLog D (L y.1 y.2) := sum_le_sum fun y _ => mulLeCard
      _ = ∑ b, idealEqLog D (M b) * ∑ y, idealEqLog D (L b y) := by simp only [Fintype.sum_sigma, mul_sum]
      _ ≤ ∑ b, idealEqLog D (M b)*2^m := sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hn b) (valNN _ _)
      _ ≤ _ := by
          rw [← sum_mul, pow_add]
          exact mul_le_mul_of_nonneg_right hM (by positivity)
  · simp only [hw, Fintype.sum_sigma, mul_sum, mul_assoc]
  · simp only [Fintype.sum_sigma, Fintype.sum_prod_type, mul_assoc, mul_left_comm _ (M _), ← mul_sum, hG]
end Sm53
end
end APF.DCB
end

/- P.M14223 -/
section
namespace APF.DCB.NormSpace2
open Finset hPow7 Classical
open MulSec (zMod)
open W (F)
open Comp (CompH fldNorm valLeOne kId powLt injA sumE)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι:Type} {T w n:ℕ}
/-- 用sm40推出sm14 -/
lemma smGt98 [Nonempty ι] {a:(ι → F) → Fin w → F} (ha: ∀ i, CompH (a · i)) (c:ℕ) :
    sm14 (5*w+1) fun x => adjTop (fldNorm (a x) < c) := by
  by_cases hc:c < 2^w
  · refine sm40 (DCB.smSmGt5.smGt7 w ha (fun i => CompH.const (valLeOne w c i)) (CompH.const 0) (CompH.const 1)) fun x => ?_
    simp [kId hc]
  · exact sm40 oneGt fun x => one2 ((powLt _).trans_le (not_lt.1 hc))
/-- 分类证整数运算验证sm14 -/
lemma smGt86 [Nonempty ι] {a:(ι → F) → Fin w → F} (ha: ∀ i, CompH (a · i)) (c:ℕ) :
    sm14 (5*w+1) fun x => adjTop (c ≤ fldNorm (a x)) := by
  by_cases hc:c < 2^w
  · refine sm40 (DCB.smSmGt5.smGt7 w ha (fun i => CompH.const (valLeOne w c i)) (CompH.const 0) (CompH.const 0)) fun x => ?_
    simp [kId hc]
  · refine sm40 (sm27 (smGt2 (CompH.const 0) (CompH.const 0) (CompH.const 0) fun _ _ _ => False) (by omega))
      fun x => propextExactsEq (iff_false_intro fun h => hc (h.trans_lt (powLt _)))
/-- 由单调性验证sm14 -/
lemma smGtOff [Nonempty ι] {a:(ι → F) → Fin w → F} (ha: ∀ i, CompH (a · i)) (h off H:ℕ) :
    sm14 (10*w+2) fun x => adjTop (off < h+fldNorm (a x) ∧ h+fldNorm (a x) ≤ H+off) :=
  (smGt3 (smGt86 ha (off+1-h)) (smGt98 ha (H+off+1-h))).mono (by omega)
    fun x => propextExactsEq (by omega)
omit [Val] in
/-- 分类，把F值写成二的幂 -/
lemma sm119 (m:ℕ): ∑ z:Fin n → F, ∏ k:Fin n, (adjTop (adjTop (k.1 < m) = (0:F) → z k = 0):sm3) =
    2^min n m := by
  have one: ∀ k:ℕ, ∑ y:F, (adjTop (adjTop (k < m) = (0:F) → y = 0):sm3) = if k < m then 2 else 1 := fun k => by
    rw [show (univ:Finset F) = {0, 1} from rfl]
    by_cases h:k < m <;> simp [h, one_add_one_eq_two]
  rw [sum8 fun (k:Fin n) (y:F) => (adjTop (adjTop (k.1 < m) = (0:F) → y = 0):sm3)]
  simp only [one]
  rw [Fin.prod_univ_eq_prod_range (fun k => if k < m then (2:sm3) else 1), prod_ite, prod_const_one, mul_one,
    prod_const]
  congr 1
  rw [← card_range (min n m)]
  congr 1
  ext k; simp
/-- 验证幂满足sm14 -/
lemma smGtMin [Nonempty ι] {a:(ι → F) → Fin w → F} (ha: ∀ i, CompH (a · i)) (n:ℕ) :
    sm14 (1003*(n+w+1)) fun x => 2^min n (fldNorm (a x)) := by
  have smGt24 := smGt28 (ι := ι ⊕ Fin n) (o := fun x k => x (.inr k)) (fun i => (ha i).suppAlg Sum.inl)
    fun _ => CompH.exHt _
  have free := smCard (ι := ι ⊕ Fin n) (B := Fin n) (smGtProd fun k:Fin n =>
    smGt2 (CompH.exHt (.inl (.inr k))) (CompH.exHt (.inr k)) (CompH.exHt (.inr k)) fun m z _ => m = 0 → z = 0)
  refine (smCard (smGt24.mul free)).mono (by simp; omega) fun x => ?_
  rw [← sm119, ← sum4 (fun k:Fin n => (adjTop (k.1 < fldNorm (a x)):F))
    fun o => ∑ z:Fin n → F, ∏ k, (adjTop (o k = 0 → z k = 0):sm3)]
  exact sum_congr rfl fun o _ => congrArg (· * _) (propextExactsEq funext_iff.symm)
omit [Val] in
/-- 将fldNorm值化为fldNorm z/2^T -/
lemma natEqPow (z:Fin (T+w) → F):fldNorm (fun k => z (Fin.natAdd T k)) = fldNorm z/2^T := by
  have e:fldNorm z = fldNorm (fun k => z (Fin.castAdd w k))+2^T*fldNorm fun k => z (Fin.natAdd T k) := by
    simp only [sumE, Fin.sum_univ_add, mul_sum, Fin.val_castAdd, Fin.val_natAdd, pow_add]
    congr 1; exact sum_congr rfl fun i _ => by ring
  rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (powLt _), zero_add]
/-- 选取函数f满足sm14 -/
lemma min5 [Nonempty ι] {a:(ι → F) → Fin w → F} {ad:(ι → F) → Fin T → F} (ha: ∀ i, CompH (a · i))
    (hd: ∀ i, CompH (ad · i)) (n:ℕ) {off:ℕ} (hoff:off < 2^w) :
    ∃ f:(ι → F) → sm3, sm14 (1100*(n+T+w+1)) f ∧
      ∀ x, fldNorm (a x) ≤ off → f x = 2^min n ((off-fldNorm (a x)+fldNorm (ad x))/2^T) := by
  let B := Bool × Fin (T+w)
  have v: ∀ t, CompH fun x:ι ⊕ B → F => x (.inr t) := fun t => CompH.exHt _
  have addBd37 := smGtAdd (T+w) (ι := ι ⊕ B) (a := fun _ => valLeOne (T+w) off)
    (b := fun x => mvPId6 (T+w) (ad fun j => x (.inl j))) (c := fun x k => x (.inr (false, k)))
    (fun _ => CompH.const _) (constGt fun i => (hd i).suppAlg Sum.inl) (fun _ => v _) (CompH.const 0)
  have addBd103 := smGtAdd (T+w) (ι := ι ⊕ B) (a := fun x k => x (.inr (true, k)))
    (b := fun x => mvPId6 (T+w) (a fun j => x (.inl j))) (c := fun x k => x (.inr (false, k)))
    (fun _ => v _) (constGt fun i => (ha i).suppAlg Sum.inl) (fun _ => v _) (CompH.const 0)
  have pow := smGtMin (ι := ι ⊕ B) (a := fun x k => x (.inr (true, Fin.natAdd T k))) (fun _ => v _) n
  refine ⟨_, sm27 (smCard ((smGt3 addBd37 addBd103).mul pow)) (by simp [B]; omega), fun x hx => ?_⟩
  have facBd:off+fldNorm (ad x) < 2^(T+w) := by
    have := powLt (ad x)
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_lt (Nat.two_pow_pos T)
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_lt (Nat.two_pow_pos w)
    rw [pow_add, hp, hq]; nlinarith [Nat.zero_le (p*q)]
  let b₀:B → F := fun t => valLeOne (T+w) (cond t.1 (off-fldNorm (a x)+fldNorm (ad x)) (off+fldNorm (ad x))) t.2
  have h0:fldNorm (fun k => b₀ (false, k)) = off+fldNorm (ad x) := kId facBd
  have h1:fldNorm (fun k => b₀ (true, k)) = off-fldNorm (a x)+fldNorm (ad x) :=
    kId (k := off-fldNorm (a x)+fldNorm (ad x)) (by omega)
  simp only [Sum.elim_inl, Sum.elim_inr, sumEqSubsetEq (Nat.le_add_right T w), sumEqSubsetEq (Nat.le_add_left w T),
    kId (show off < 2^(T+w) by omega), ZMod.val_zero, add_zero]
  rw [← h1, ← natEqPow, ← sum4 b₀ fun b => (2:sm3)^min n (fldNorm fun k => b (true, Fin.natAdd T k))]
  refine sum_congr rfl fun b _ => congrArg (· * _) (propextExactsEq ?_)
  change fldNorm (fun k => b (false, k)) = off+fldNorm (ad x) ∧
    fldNorm (fun k => b (false, k)) = fldNorm (fun k => b (true, k))+fldNorm (a x) ↔ _
  refine ⟨fun h => funext ?_, ?_⟩
  · rintro ⟨_ | _, k⟩
    · exact congrFun (aId2 h.1) k
    · exact congrFun (aId2 (show fldNorm (fun k => b (true, k)) = off-fldNorm (a x)+fldNorm (ad x) by omega)) k
  · rintro rfl
    omega
omit [Val] in
/-- 对q归纳得∑g∈range N,(q+g)/N=q -/
lemma rangeEqQ {N:ℕ} (hN:0 < N) (q:ℕ): ∑ g ∈ range N, (q+g)/N = q := by
  induction q with
  | zero => exact sum_eq_zero fun g hg => by simpa using Or.inr (mem_range.1 hg)
  | succ q ih =>
    have h1 := sum_range_succ (fun g => (q+g)/N) N
    have h2 := sum_range_succ' (fun g => (q+g)/N) N
    simp only [Nat.add_div_right _ hN, add_zero, ih] at h1 h2
    have: ∀ g, q+1+g = q+(g+1) := fun g => by omega
    simp only [this]; omega
omit [Val] in
/-- 整数运算，将求和化为q -/
lemma minEqQ {q:ℕ} (hq:q ≤ n*2^T): ∑ g:zMod T, min n ((q+fldNorm g)/2^T) = q := by
  have h: ∀ g:zMod T, min n ((q+fldNorm g)/2^T) = (q+fldNorm g)/2^T := fun g => by
    refine min_eq_right (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).2 ?_))
    have := powLt g
    rw [Nat.succ_mul]; omega
  simp only [h]
  refine Eq.trans ?_ (rangeEqQ (Nat.two_pow_pos T) q)
  rw [← Fin.sum_univ_eq_sum_range fun g => (q+g)/2^T]
  exact Fintype.sum_equiv (finFunctionFinEquiv (m := 2)) _ _ fun _ => rfl
/-- 选取函数Θ满足sa7 -/
lemma offE [Nonempty ι] {a:(ι → F) → Fin w → F} {ad:(ι → F) → Fin T → F} (ha: ∀ i, CompH (a · i))
    (hd: ∀ i, CompH (ad · i)) (n:ℕ) {off:ℕ} (hoff:off < 2^w) :
    ∃ Θ:(zMod T → ι → F) → sm3, sa7 (1100*(n+T+w+1)) Θ ∧ ∀ x S, (∀ g, ad (x g) = g) →
      (∀ g, fldNorm (a (x g)) = S) → S ≤ off → off ≤ S+n*2^T → Θ x = 2^(off-S) := by
  obtain ⟨f, hf, e⟩ := min5 ha hd n hoff
  refine ⟨_, mat12.loc hf, fun x S h1 h2 h3 h4 => ?_⟩
  rw [prod_congr rfl fun g _ => e (x g) (h2 g ▸ h3), prod_pow_eq_pow_sum]
  simp only [h1, h2]
  rw [minEqQ (by omega)]
end
end APF.DCB.NormSpace2
end

/- P.M68977 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
/-- 按条件分段定义cardEqT -/
def cardEqT (σ:Type) [DecidableEq σ] (n:ℕ) (κ:ℝ) (p q:σ × Fin n):ℝ :=
  if p.1 = q.1 then (min (p.2:ℕ) q.2+1)*κ else 0
/-- 给出κ条件 -/
def eNNRealLeMetric (n:ℕ) (κ:ℝ) (a:Fin n → ℝ≥0):ℝ := ∑ j, (a j:ℝ)*((j:ℕ)+1)*κ
/-- 用有限和定义subMemL -/
def subMemL {n:ℕ} (a:Fin n → ℝ≥0) (l:ℕ):ℝ≥0 := ∑ j:Fin n, if l ≤ (j:ℕ) then a j else 0
/-- 验证和满足subMemL -/
def SubMem {n:ℕ} (a a':Fin n → ℝ≥0):Prop :=
  ∀ l, subMemL a' l ≤ subMemL a l ∧ subMemL a l ≤ subMemL a' l+1 ∧ subMemL a (l+1) ≤ subMemL a' l
end APF.Ultralimits
end
