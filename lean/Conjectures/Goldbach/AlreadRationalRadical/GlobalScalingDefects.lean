import Conjectures.Goldbach.AlreadRationalRadical.PolynomialHeightEstimates
import Conjectures.Goldbach.AlreadRationalRadical.LocalRankDefects

/-! 计算整数倍缩放对整体亏损的影响，并估计有理线性形式对应的亏损。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/
/-- 保留投影的依赖参数类型。 -/
private abbrev projectionType73 {T:Sort*} (_:T) := T

/- P.M44989 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
/-- 转换数域得0≤lamBinEnt m -/
theorem valNonneg22 (m:ℕ):0 ≤ lamBinEnt m :=
  mul_nonneg m.cast_nonneg (by exact_mod_cast Real.log_natCast_nonneg (2*m))
/-- 线性组合证lamBinEnt单调 -/
theorem monotone4:Monotone lamBinEnt := fun m n h => by
  rcases m.eq_zero_or_pos with rfl | hm
  · simpa [lamBinEnt] using valNonneg22 n
  · have h':(m:ℝ) ≤ n := Nat.cast_le.2 h
    exact mul_le_mul h' (Real.log_le_log (by positivity) (by linarith))
      (by exact_mod_cast Real.log_natCast_nonneg (2*m)) n.cast_nonneg
/-- 算术度数中有0<denMat t -/
theorem valPos34 {ι κ:Type} [Fintype ι] [Fintype κ] (t:Matrix κ ι ℚ):0 < denMat t := MatCalculus.valPos34 t
/-- 将matZ化为数乘 -/
theorem matEqMat {ι κ:Type} [Fintype ι] [Fintype κ] (t:Matrix κ ι ℚ) :
    matZ ℚ (mat195 t) = (denMat t:ℚ) • t := MatCalculus.matEqMat t
namespace ArakDeg
open AGG MatCalculus
variable {A:AGG} (d:ArakDeg A) {ι κ μ:Type} [Fintype ι] [Fintype κ] [Fintype μ]
  {S S':A.M.Sub ι}
/-- 算术度数中d.deg为零 -/
theorem degEqZero:d.deg (⊥ : A.M.Sub ι) = 0 := MatCalculus.degEqZero d
/-- 算术度数中d.deg为零 -/
theorem degEqZero2:d.deg (⊤ : A.M.Sub ι) = 0 := MatCalculus.degEqZero2 d
/-- 将d.deg展开为求和 -/
theorem deg3 {U:ι → A.M.Sub Unit} (h: ∀ j, A.StepGen (U j)):d.deg (BinFm.piSp U) = ∑ j, d.deg (U j) :=
  MatCalculus.deg3 d h
/-- 将d.deg展开为求和 -/
theorem subEqDeg {J:Type} [Fintype J] {S:J → A.M.Sub ι} (h: ∀ j, A.StepGen (S j)) :
    d.deg (SMS.Sub.pi S:A.M.Sub (ι × J)) = ∑ j, d.deg (S j) := MatCalculus.subEqDeg d J S h
/-- 将d.ratDefect化为差 -/
theorem int26 (hS:A.StepGen S) {t:Matrix κ ι ℚ} {t':Matrix κ ι ℤ} {q:ℤ} (hq:q ≠ 0)
    (h:matZ ℚ t' = (q:ℚ) • t) :
    d.ratDefect S t = d.intDefect S t'-FMS.rank (M := A.M) (S.map t)*Real.log |(q:ℝ)| := by
  have hd:(denMat t:ℤ) ≠ 0 := Int.natCast_ne_zero.2 (valPos34 t).ne'
  have common:(denMat t:ℤ) • t' = q • mat195 t := injMat11 <| by
    rw [mat148, mat148, h, matEqMat, smul_smul, smul_smul, Int.cast_natCast, mul_comm]
  have h₁ := intE3 d hS hd t'
  rw [common, intE3 d hS hq, suppEqStep (Int.cast_ne_zero.2 hq) h,
    suppEqStep (Nat.cast_ne_zero.2 (valPos34 t).ne') (matEqMat t), Int.cast_natCast, Nat.abs_cast] at h₁
  rw [ratDefect]
  linarith
/-- 把d.ratDefect化为d.intDefect -/
theorem int4 (hS:A.StepGen S) (t:Matrix κ ι ℤ):d.ratDefect S (matZ ℚ t) = d.intDefect S t := by
  simpa using d.int26 hS (t := matZ ℚ t) (t' := t) one_ne_zero (by simp)
/-- 环化简，将d.ratDefect化为和 -/
theorem add31 (hS:A.StepGen S) (t:Matrix κ ι ℚ) {q:ℚ} (hq:q ≠ 0) :
    d.ratDefect S (q • t) = d.ratDefect S t+FMS.rank (M := A.M) (S.map t)*Real.log |(q:ℝ)| := by
  obtain ⟨a, u, ha, hu⟩ := finEqMap t
  have hd:(q.den:ℤ) ≠ 0 := Int.natCast_ne_zero.2 q.den_nz
  have hn:q.num ≠ 0 := Rat.num_ne_zero.2 hq
  have hu':matZ ℚ (q.num • u) = ((a*q.den:ℤ):ℚ) • q • t := by
    rw [mat148, hu, smul_smul, smul_smul, ← q.mul_den_eq_num]
    push_cast
    ring_nf
  have diffExp:Real.log |(q:ℝ)| = Real.log |(q.num:ℝ)| - Real.log |((q.den:ℤ):ℝ)| := by
    rw [Rat.cast_def, abs_div, Real.log_div (by simpa using hn) (by simp), Int.cast_natCast]
  rw [d.int26 hS (mul_ne_zero ha hd) hu', d.int26 hS ha hu, intE3 d hS hn,
    SMS.Sub.smulSmulEq hq.isUnit, suppEqStep (Int.cast_ne_zero.2 ha) hu, diffExp, Int.cast_mul, abs_mul,
    Real.log_mul (by simpa using ha) (by simp)]
  ring
/-- 改写证d.ratDefect为零 -/
theorem matEqZero11 [DecidableEq ι] (hS:A.StepGen S):d.ratDefect S (1:Matrix ι ι ℚ) = 0 := by
  rw [← one8, d.int4 hS, intEqDeg d (one_mul 1), AGG.ratIm, one8, SMS.Sub.matEqS, sub_self]
/-- 改写得d.ratDefect S t=0 -/
theorem valEqZero62 (hS:A.StepGen S) {t:Matrix κ ι ℚ} (h:(S.map t:A.M.Sub κ) = ⊥):d.ratDefect S t = 0 := by
  obtain ⟨q, u, hq, hu⟩ := finEqMap t
  rw [d.int26 hS hq hu, intEqZero3 d ((suppEqStep (Int.cast_ne_zero.2 hq) hu S).trans h), h, FMS.rank_bot, zero_mul,
    sub_zero]
/-- 改写证t换成t'不改变ratDefect -/
theorem huSubmSysEq (hS:A.StepGen S) {t t':Matrix κ ι ℚ} (h:S ≤ SMS.Sub.comap (t-t') ⊥) :
    d.ratDefect S t = d.ratDefect S t' := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := qNeMat t t'
  have h':S ≤ SMS.Sub.comap (matZ ℚ u-matZ ℚ u') ⊥ := by
    rwa [hu, hu', ← smul_sub, SMS.Sub.comapSm6 (Int.cast_ne_zero.2 hq).isUnit]
  rw [d.int26 hS hq hu, d.int26 hS hq hu', int7 d h', coeCongrEq h]
/-- 环化简，将d.ratDefect化为和 -/
theorem matEqAdd5 {ι' κ':Type} [Fintype ι'] [Fintype κ'] {S':A.M.Sub ι'} (hS:A.StepGen S) (hS':A.StepGen S')
    (t:Matrix κ ι ℚ) (t':Matrix κ' ι' ℚ) :
    d.ratDefect (dirSp S S') (Matrix.fromBlocks t 0 0 t') = d.ratDefect S t+d.ratDefect S' t' := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := qNeMat t t'
  have h:matZ ℚ (Matrix.fromBlocks u 0 0 u') = (q:ℚ) • Matrix.fromBlocks t 0 0 t' := by
    rw [mat140, hu, hu', Matrix.fromBlocks_smul, smul_zero, smul_zero]
  rw [d.int26 (smsSubmodules hS hS') hq h, d.int26 hS hq hu, d.int26 hS' hq hu', int14 d hS hS',
    SMS.Sub.dirSubmodules6, FMS.rank_directSum]
  ring
/-- 改写核对d.ratDefect的等式 -/
theorem submatId6 {ι' κ':Type} [Fintype ι'] [Fintype κ'] (e:ι ≃ ι') (f:κ ≃ κ') (hS:A.StepGen S)
    (t:Matrix κ ι ℚ):d.ratDefect (reindexSp e S) (t.submatrix f.symm e.symm) = d.ratDefect S t := by
  obtain ⟨q, u, hq, hu⟩ := finEqMap t
  have h:matZ ℚ (u.submatrix f.symm e.symm) = (q:ℚ) • t.submatrix f.symm e.symm :=
    congrArg (Matrix.submatrix · f.symm e.symm) hu
  rw [d.int26 (sub16 _ hS) hq h, d.int26 hS hq hu, int23 d e f hS, submatId11, subMatEq3]
/-- 线性组合证ratDefect保持加法 -/
theorem smsEqSub2 (hS:A.StepGen S) (s:Matrix μ κ ℚ) (t:Matrix κ ι ℚ) :
    d.ratDefect S (s*t)+d.ratDefect (S ⊓ SMS.Sub.comap (s*t) ⊥) t = d.ratDefect S t+d.ratDefect (S.map t:A.M.Sub κ) s := by
  obtain ⟨q, u, v, hq, hu, hvAux⟩ := qNeMat t s
  have hq':(q:ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  have h:matZ ℚ (v*u) = ((q*q:ℤ):ℚ) • (s*t) := by
    rw [cast3, hu, hvAux, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Int.cast_mul]
  have hmul := intEqDet d hS v u
  rw [idealEqRH (Int.cast_ne_zero.2 (mul_ne_zero hq hq)) h, suppEqStep hq' hu] at hmul
  have hlg := FMS.rankMapKer s (S.map t:A.M.Sub κ)
  rw [← SMS.Sub.comapSm2, SMS.Sub.comapEqV, SMS.Sub.hIdL] at hlg
  rw [d.int26 hS (mul_ne_zero hq hq) h, d.int26 hS hq hu, d.int26 (sub16 t hS) hq hvAux,
    d.int26 (smsInf hS (comapSmSub _ sub21)) hq hu, SMS.Sub.hIdL, hlg, Int.cast_mul, abs_mul,
    Real.log_mul (by simpa using hq) (by simpa using hq)]
  linarith
/-- 环化简，将d.ratDefect化为差 -/
theorem matEqSubmSys [DecidableEq μ] {S':A.M.Sub μ} (hS:A.StepGen S) (hS':A.StepGen S') (t:Matrix κ ι ℚ)
    (t':Matrix κ μ ℚ) (h:(S'.map t':A.M.Sub κ) ≤ S.map t) :
    d.ratDefect (dirSp S S') (Matrix.fromCols t t') = d.ratDefect S t -
      d.ratDefect (dirSp S S' ⊓ SMS.Sub.comap (Matrix.fromCols t t') ⊥)
        (Matrix.fromCols (0:Matrix μ ι ℚ) (1:Matrix μ μ ℚ)) := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := qNeMat t t'
  have hq':(q:ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  have hX := smsSubmodules hS hS'
  have hcols:matZ ℚ (Matrix.fromCols u u') = (q:ℚ) • Matrix.fromCols t t' := by
    rw [mat118, hu, hu']
    ext k (i | i) <;> rfl
  rw [d.int26 hX hq hcols, d.int26 hS hq hu, int22 d hS hS' (by rwa [suppEqStep hq' hu, suppEqStep hq' hu']),
    idealEqRH hq' hcols, SMS.Sub.directSumSubmsId, sup_eq_left.2 h, ← matEqZero27, ← one8, ← mat118,
    d.int4 (smsInf hX (comapSmSub _ sub21))]
  ring
/-- 分类时用基数控制d.ratDefect -/
theorem logCardLe (hS:A.StepGen S) {t:Matrix κ ι ℚ} {N:ℝ} (hN:0 < N) (ht:StepLog2 t N) :
    d.ratDefect S t ≤ FMS.rank (M := A.M) (S.map t)*Real.log N+2*lamBinEnt (Fintype.card ι+Fintype.card κ) := by
  obtain ⟨q, u, hq, hu⟩ := finEqMap t
  have hq':(q:ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  have entry: ∀ k i, (u k i).natAbs ≤ maxAbs u := fun k i =>
    Finset.le_sup (f := fun p:κ × ι => (u p.1 p.2).natAbs) (Finset.mem_univ (k, i))
  by_cases h₀:maxAbs u = 0
  · have minimalPeriodA:u = 0 := by
      ext k i
      exact Int.natAbs_eq_zero.1 (Nat.le_zero.1 (h₀ ▸ entry k i))
    have hbot:(S.map t:A.M.Sub κ) = ⊥ := by
      rw [← suppEqStep hq' hu, minimalPeriodA, AGG.ratIm, matEqZero27, SMS.Sub.matEqBot]
    rw [d.valEqZero62 hS hbot, hbot, FMS.rank_bot, zero_mul, zero_add]
    exact mul_nonneg two_pos.le (valNonneg22 _)
  have hCastPos:0 < |(q:ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hq)
  have norm:(maxAbs u:ℝ) ≤ |(q:ℝ)| * N := by
    rw [← Nat.le_floor_iff (by positivity)]
    refine Finset.sup_le fun p _ => Nat.le_floor ?_
    have e:(u p.1 p.2:ℝ) = q*t p.1 p.2 := by exact_mod_cast congrFun (congrFun hu p.1) p.2
    rw [Nat.cast_natAbs, Int.cast_abs, e, abs_mul]
    exact mul_le_mul_of_nonneg_left (ht _ _) hCastPos.le
  have diffExp := Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero h₀)) norm
  rw [Real.log_mul hCastPos.ne' hN.ne'] at diffExp
  have hK := intLeEvalNe d hS h₀ entry
  rw [suppEqStep hq' hu] at hK
  have := mul_le_mul_of_nonneg_left diffExp (FMS.valNonneg5 (M := A.M) (S.map t))
  rw [d.int26 hS hq hu]
  linarith
/-- 用和控制基数 -/
theorem degBd (hS:A.StepGen S) (hS':A.StepGen S') :
    d.deg S+d.deg S' + ∑' ℓ:Nat.Primes, Real.log ℓ*A.locJoinDefect ℓ S S'-4*Fintype.card ι ≤
      d.deg (S ⊔ S')+d.deg (S ⊓ S') := by
  classical
  simp only [mat86]
  exact MatCalculus.degBd d hS hS'
/-- 用d.ratDefect控制基数 -/
private theorem logBd355 [DecidableEq ι] (hS:A.StepGen S) {l:Matrix κ ι ℚ} {t:Matrix ι κ ℚ} {c:ℚ}
    (hc:c ≠ 0) {e:ℕ} (h:t*l = c^(e+1) • 1) (ht:StepLog2 t (|(c:ℝ)| ^ e)) :
    FMS.rank S*Real.log |(c:ℝ)| - 2*lamBinEnt (Fintype.card κ+Fintype.card ι) ≤ d.ratDefect S l := by
  have hu:IsUnit (c^(e+1)) := (pow_ne_zero _ hc).isUnit
  have hmul := d.smsEqSub2 hS t l
  rw [h, SMS.Sub.comapSm6 hu, SMS.Sub.comapIffVal4, inf_bot_eq, d.valEqZero62 sub21 (SMS.Sub.subEqBot2 l),
    d.add31 hS _ (pow_ne_zero _ hc), d.matEqZero11 hS, SMS.Sub.matEqS, Rat.cast_pow, abs_pow, Real.log_pow] at hmul
  have hK := d.logCardLe (sub16 l hS) (pow_pos (abs_pos.2 (Rat.cast_ne_zero.2 hc)) e) ht
  rw [SMS.Sub.hIdL, h, SMS.Sub.smulSmulEq hu, SMS.Sub.matEqS, Real.log_pow] at hK
  push_cast at hmul
  linarith
/-- 由单调性估计绝对值的上界 -/
private theorem absAbsPow {α β:ℚ} (h: |β| ≤ |α|) {a b e:ℕ} (he:a+b = e) :
    |(((-β)^a*α^b:ℚ):ℝ)| ≤ |(α:ℝ)| ^ e := by
  have h': |(β:ℝ)| ≤ |(α:ℝ)| := by exact_mod_cast h
  push_cast
  rw [abs_mul, abs_pow, abs_pow, abs_neg, ← he, pow_add]
  gcongr
/-- 分类时用d.ratDefect控制差 -/
theorem addBd22 {e:ℕ} {S:A.M.Sub (Fin e)} (hS:A.StepGen S) {p:ℤ × ℤ} (hp:IsCoprime p.1 p.2) :
    FMS.rank S*ht p-2*lamBinEnt (2*e+1) ≤ d.ratDefect S (BinFm.linMat (p.2:ℚ) (-p.1) e) := by
  rcases e with _ | e
  · rw [SMS.Sub.sId2 S ⊥, d.valEqZero62 sub21 (SMS.Sub.subEqBot2 _), FMS.rank_bot, zero_mul, zero_sub]
    exact neg_nonpos.2 (mul_nonneg two_pos.le (valNonneg22 _))
  have card:Fintype.card (Fin (e+1+1))+Fintype.card (Fin (e+1)) = 2*(e+1)+1 := by
    simp only [Fintype.card_fin]
    omega
  have abs: ∀ n:ℤ, ((n.natAbs:ℕ):ℝ) = |((n:ℚ):ℝ)| := fun n => by simp
  rcases le_total p.1.natAbs p.2.natAbs with h | h
  · have h₂:p.2 ≠ 0 := fun h₀ => hp.ne_zero_or_ne_zero.elim (fun h₁ => h₁ (by omega)) fun h₁ => h₁ h₀
    have hle: |(-p.1:ℚ)| ≤ |(p.2:ℚ)| := by
      rw [abs_neg, ← Int.cast_abs, ← Int.cast_abs, Int.cast_le, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
      exact Int.ofNat_le.2 h
    rw [ht, max_eq_right h, abs, ← card]
    refine logBd355 d hS (Int.cast_ne_zero.2 h₂) (BinFm.matEqPow6 _ _ _) fun j m => ?_
    rw [BinFm.matA290]
    split_ifs with hjm
    · exact absAbsPow hle (by omega)
    · simp
  · have h₁:p.1 ≠ 0 := fun h₀ => hp.ne_zero_or_ne_zero.elim (fun h₁ => h₁ h₀) fun h₂ => h₂ (by omega)
    have hle: |(p.2:ℚ)| ≤ |(-p.1:ℚ)| := by
      rw [abs_neg, ← Int.cast_abs, ← Int.cast_abs, Int.cast_le, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
      exact Int.ofNat_le.2 h
    rw [ht, max_eq_left h, abs, ← card, ← abs_neg, ← Rat.cast_neg]
    refine logBd355 d hS (neg_ne_zero.2 (Int.cast_ne_zero.2 h₁)) (BinFm.matEqPow3 _ _ _) fun j m => ?_
    rw [BinFm.mat296]
    split_ifs with hjm
    · exact absAbsPow hle (by omega)
    · simp
end ArakDeg
end APF
end
end

/- P.M89427 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace Sr2
open AGG
section hts4
variable {ι ι':Type} (e:Option ι' ≃ ι)
open Classical in
/-- 按条件分段定义mat419 -/
def mat419:Matrix ι ι' ℤ := fun k j => if k = e (some j) then 1 else 0
/-- 取elimMat4为(e.symm k).elim 1 v -/
def elimMat4 (v:ι' → ℤ):ι → ℤ := fun k => (e.symm k).elim 1 v
open Classical in
/-- 按条件分段定义mat336 -/
def mat336:Matrix Unit ι ℤ := fun _ k => if k = e none then 1 else 0
/-- 化简得elimMat4 e v (e none)=1 -/
theorem elimMatEqOne (v:ι' → ℤ):elimMat4 e v (e none) = 1 := by simp [elimMat4]
/-- 推出elimMat4 e v (e (some j))=v j -/
theorem elimMat (v:ι' → ℤ) (j:ι'):elimMat4 e v (e (some j)) = v j := by simp [elimMat4]
variable [Fintype ι']
/-- 化简证mulVec为零 -/
theorem matEqZero80 (u:ι' → ℤ):(mat419 e).mulVec u (e none) = 0 := by
  simp [mat419, Matrix.mulVec, dotProduct]
/-- 把mulVec化为u j -/
theorem mat838 (u:ι' → ℤ) (j:ι'):(mat419 e).mulVec u (e (some j)) = u j := by
  classical
  simp [mat419, Matrix.mulVec, dotProduct]
/-- 由Fin.cons构造mat686 -/
def mat686 {n:ℕ} (v:ι' → ℤ) (w:Matrix ι' (Fin n) ℤ):Matrix ι (Fin (n+1)) ℤ :=
  fun k => Fin.cons (elimMat4 e v k) fun i => (mat419 e).mulVec (fun j => w j i) k
variable {n:ℕ} (v:ι' → ℤ) (w:Matrix ι' (Fin n) ℤ)
/-- 推出mat686 e v w k 0=elimMat4 e v k -/
theorem matEqElimMat (k:ι):mat686 e v w k 0 = elimMat4 e v k := rfl
/-- 按定义，把mat686化为mulVec -/
theorem mat567 (k:ι) (i:Fin n) :
    mat686 e v w k i.succ = (mat419 e).mulVec (fun j => w j i) k := rfl
/-- 化简证relBd6为一 -/
theorem relBdEqOne:relBd6 (mat686 e v w) (e none) = 1 := by
  simp [relBd6, Fin.sum_univ_succ, matEqElimMat, mat567, elimMatEqOne, matEqZero80]
/-- 将relBd6化为和 -/
theorem relBdE (j:ι') :
    relBd6 (mat686 e v w) (e (some j)) = (if v j = 0 then 0 else 1)+relBd6 w j := by
  simp [relBd6, Fin.sum_univ_succ, matEqElimMat, mat567, elimMat, mat838]
/-- 把求和化为和 -/
theorem inlEqSum2 [Fintype ι] (f:ι → ℝ): ∑ k, f k = f (e none) + ∑ j, f (e (some j)) := by
  rw [← e.sum_comp, Fintype.sum_option]
end hts4
variable {A:AGG} {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 用T定义index -/
def index (ℓ:Nat.Primes) (S' S:A.M.Sub ι) (v:ι → ℤ):ℝ≥0∞ :=
  (A.pl ℓ).T.rel (A.realize ℓ S') (A.realize ℓ S ⊔ SMS.Sub.colImage v (A.pl ℓ).T.o)
/-- 用T控制A.realize -/
theorem stepLeN (ℓ:Nat.Primes) (S:A.M.Sub ι):A.realize ℓ S ≤ (A.pl ℓ).T.o.pow ι := (A.isPurerank ℓ S).1.2.1
/-- 将A.realize化为交 -/
theorem grpOverE (ℓ:Nat.Primes) (s:Matrix κ ι ℤ) (T:A.M.Sub κ) :
    A.realize ℓ (T.comap (matZ ℚ s)) = (A.pl ℓ).T.o.pow ι ⊓ (A.realize ℓ T).comap s := by
  have := A.realize_inf_comap ℓ s ⊤ T
  rwa [top_inf_eq, subE2] at this
section Step
variable [DecidableEq ι] [DecidableEq κ] {s:Matrix κ ι ℤ} {r:Matrix ι κ ℤ} {c:ι → ℤ} {d:Matrix Unit ι ℤ}
  (h:ArH s r c d)
include h
/-- 把指数化为A.localReal -/
theorem ArH.idx9 (ℓ:Nat.Primes) (S:A.M.Sub ι) :
    index ℓ ((ratIm s S).comap (matZ ℚ s)) S c = A.localReal ℓ s S := by
  rw [index, grpOverE, ← h.algEqI _ (stepLeN ℓ S)]
  exact h.rel54 _ _ (stepLeN ℓ _) _
/-- 改写证逆像保持指数 -/
theorem ArH.idx5 (ℓ:Nat.Primes) (T' T:A.M.Sub κ) (u:κ → ℤ) :
    index ℓ (T'.comap (matZ ℚ s)) (T.comap (matZ ℚ s)) (r.mulVec u) = index ℓ T' T u := by
  rw [index, grpOverE, grpOverE, ← h.scalarEqSm]
  exact h.rel54 _ _ (stepLeN ℓ _) _
/-- 把逆像化为并 -/
theorem ArH.evalDistinctEqSubmSys (S:A.M.Sub ι) :
    (ratIm s S).comap (matZ ℚ s) = S ⊔ SMS.Sub.colImage (fun k => (c k:ℚ)) ⊤ := by
  have := (h.ofReal3 (Int.castRingHom ℚ)).algEqI ⊤ (Z := S) (le_top.trans subEqTop15.ge)
  rwa [subEqTop15, top_inf_eq] at this
/-- 逐点，把逆像化为并 -/
theorem ArH.smsEqSm (T:A.M.Sub κ) (u:κ → ℤ) :
    (T ⊔ SMS.Sub.colImage (fun j => (u j:ℚ)) ⊤).comap (matZ ℚ s) =
      T.comap (matZ ℚ s) ⊔ SMS.Sub.colImage (fun k => (r.mulVec u k:ℚ)) ⊤ := by
  have := (h.ofReal3 (Int.castRingHom ℚ)).scalarEqSm ⊤ T fun j => (u j:ℚ)
  rw [subEqTop15, top_inf_eq, top_inf_eq] at this
  have hcast:(fun k => (r.mulVec u k:ℚ)) = (r.map (Int.castRingHom ℚ)).mulVec fun j => (u j:ℚ) := by
    funext k
    simp [Matrix.mulVec, dotProduct]
  rw [hcast]
  exact this
/-- 将rank值化为FMS.rank T+1 -/
theorem ArH.comapMass (hc:Fintype.card ι = Fintype.card κ+1) (T:A.M.Sub κ) :
    FMS.rank (M := A.M) (T.comap (matZ ℚ s)) = FMS.rank T+1 := by
  rw [← A.mass]
  exact (h.ofReal3 (Int.castRingHom ℚ)).comapEqSub2 A.M hc T
end Step
/-- 要求SubScore含next及last -/
structure SubScore (S:A.M.Sub ι) (a:ι → ℝ) (c:ι → ℕ) (X:ℝ≥0∞) (y:ℝ) {n:ℕ} (v:Matrix ι (Fin n) ℤ)
    (T:ℕ → A.M.Sub ι) (lam:Fin n → ℝ):Prop where
  first:T 0 = S
  next: ∀ i:Fin n, T (i+1) = T i ⊔ SMS.Sub.colImage (fun j => (v j i:ℚ)) ⊤
  last:T n = ⊤
  contDiffAtE: ∀ j i, v j i ≠ 0 → Real.log |(v j i:ℝ)| ≤ lam i-a j
  ind:X = ∑' ℓ:Nat.Primes, ENNReal.ofReal (Real.log ℓ) *
    ∑ i:Fin n, index ℓ (T (i+1)) (T i) fun j => v j i
  score:y = ∑ j, a j - ∑ i:Fin n, lam i*(FMS.rank (T (i+1))-FMS.rank (T i)) -
    ∑ j, Real.log (c j+relBd6 v j:ℕ)
omit [Fintype ι] in
/-- 改写得S=S' -/
theorem sE41 [IsEmpty ι] (S S':A.M.Sub ι):S = S' :=
  sId6 fun x => by
    rw [Subsingleton.elim x 0]
    exact iff_of_true S.1.zero_mem S'.1.zero_mem
/-- 按定义验证SubScore -/
theorem SubScore.aevalEqZero_2 [IsEmpty ι] (S:A.M.Sub ι) (a:ι → ℝ) (c:ι → ℕ) :
    SubScore S a c 0 0 (n := 0) 0 (fun _ => S) 0 where
  first := rfl
  next i := i.elim0
  last := sE41 _ _
  contDiffAtE _ i := i.elim0
  ind := by simp
  score := by simp
/-- 取逆像保持SubScore -/
theorem SubScore.logGtRec [DecidableEq ι] [DecidableEq κ] (e:Option κ ≃ ι) {u:κ → ℤ} {s:Matrix κ ι ℤ}
    (hs:ArH s (mat419 e) (elimMat4 e u) (mat336 e)) {S:A.M.Sub ι} {a:ι → ℝ} {c:ι → ℕ}
    {X:ℝ≥0∞} {y:ℝ} (hu: ∀ j, u j ≠ 0 → Real.log |(u j:ℝ)| ≤ a (e none)-a (e (some j)))
    {n:ℕ} {v:Matrix κ (Fin n) ℤ} {T:ℕ → A.M.Sub κ} {lam:Fin n → ℝ}
    (h:SubScore (ratIm s S) (fun j => a (e (some j))) (fun j => c (e (some j))+if u j = 0 then 0 else 1)
      X y v T lam) :
    SubScore S a c (A.globalReal s S+X) (y+a (e none)*(FMS.rank S-FMS.rank (ratIm s S))-Real.log (1+c (e none)))
      (mat686 e u v) (fun i => i.rec S fun i _ => (T i).comap (matZ ℚ s)) (Fin.cons (a (e none)) lam) := by
  have hcard:Fintype.card ι = Fintype.card κ+1 := by rw [← Fintype.card_congr e, Fintype.card_option]
  refine ⟨rfl, fun i => ?_, ?_, fun k i => ?_, ?_, ?_⟩
  · refine i.cases ?_ fun i => ?_
    · change (T 0).comap (matZ ℚ s) = _
      rw [h.first]
      exact hs.evalDistinctEqSubmSys S
    · change (T (i+1)).comap (matZ ℚ s) = _
      rw [h.next i]
      exact hs.smsEqSm _ _
  · change (T n).comap (matZ ℚ s) = ⊤
    rw [h.last]
    exact subEqTop2 _
  · obtain ⟨k, rfl⟩ := e.surjective k
    refine i.cases ?_ fun i => ?_ <;> cases k with
    | none => simp [matEqElimMat, mat567, elimMatEqOne, matEqZero80]
    | some j =>
      simp only [matEqElimMat, mat567, elimMat, mat838, Fin.cons_zero, Fin.cons_succ]
      first | exact hu j | exact h.contDiffAtE j i
  · rw [h.ind, globalReal, ← tsum_add]
    refine tsum_congr fun ℓ => ?_
    rw [← mul_add, Fin.sum_univ_succ, ← hs.idx9 ℓ S, ← h.first]
    congr 2
    exact Finset.sum_congr rfl fun i _ => (hs.idx5 ℓ _ _ _).symm
  · rw [h.score, inlEqSum2 e, inlEqSum2 e, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, hs.comapMass hcard, h.first,
      relBdEqOne, relBdE, add_assoc, add_sub_add_right_eq_sub, Nat.rec_zero]
    rw [Nat.cast_add (c (e none)), Nat.cast_one, add_comm (c (e none):ℝ)]
    ring
/-- 线性组合证求和保持X -/
theorem SubScore.logBd24 {U:ι → A.M.Sub Unit} (hU: ∀ j, U j ∈ A.stepSubsps) {a:ι → ℝ} {c:ι → ℕ} {X:ℝ≥0∞}
    {y:ℝ} {n:ℕ} {v:Matrix ι (Fin n) ℤ} {T:ℕ → A.M.Sub ι} {lam:Fin n → ℝ}
    (h:SubScore (BinFm.piSp U) a c X y v T lam) :
    X ≠ ∞ ∧ X.toReal+y ≤ ∑ j, (a j*FMS.rank (U j)+Real.binEntropy (FMS.rank (U j))) := by
  classical
  obtain ⟨w, hw, hle⟩ := A.primeDefectBound n U v T hU h.first h.next h.last
  have hX:X ≤ ENNReal.ofReal (logEntropy (Matrix.fromCols (1:Matrix ι ι ℤ) v) w) := h.ind.le.trans hle
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hX, ?_⟩
  have h1 := ENNReal.toReal_le_of_le_ofReal (valNonneg131 hw) hX
  have h2 := matLeLam hw h.contDiffAtE c
  rw [h.score]
  linarith
end Sr2
end APF
end
end

/- P.M56815 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace AGG
variable (A:AGG)
open Classical in
/-- 用elim定义mat280 -/
def mat280 {ι ι':Type} (e:Option ι' ≃ ι) (v:ι' → ℤ):Matrix ι' ι ℤ :=
  fun j k => (e.symm k).elim (-v j) fun j' => if j = j' then 1 else 0
open Classical in
/-- 给出算术度数归纳类型 -/
inductive SubIsEmptyCases: ∀ (ι:Type) [Fintype ι], A.M.Sub ι → (ι → ℝ) → (ι → ℕ) → ℝ≥0∞ → ℝ → Prop
  | nil (ι:Type) [Fintype ι] [IsEmpty ι] (S a c):SubIsEmptyCases ι S a c 0 0
  | step {ι ι':Type} [Fintype ι] [Fintype ι'] (e:Option ι' ≃ ι) (v:ι' → ℤ) (S:A.M.Sub ι) (a:ι → ℝ)
      (c:ι → ℕ) (X:ℝ≥0∞) (y:ℝ) :
      (∀ j, v j ≠ 0 → Real.log |(v j:ℝ)| ≤ a (e none)-a (e (some j))) →
      SubIsEmptyCases ι' (ratIm (mat280 e v) S) (fun j => a (e (some j)))
        (fun j => c (e (some j))+if v j = 0 then 0 else 1) X y →
      SubIsEmptyCases ι S a c (A.globalReal (mat280 e v) S+X)
        (y+a (e none)*(FMS.rank S-FMS.rank (ratIm (mat280 e v) S))-Real.log (1+c (e none)))
/-- 用求和定义binEntAux -/
def binEntAux {μ:Type} [Fintype μ] (U:μ → A.M.Sub Unit) (a:μ → ℝ):ℝ :=
  ∑ j, (a j*FMS.rank (U j)+Real.binEntropy (FMS.rank (U j)))
variable {A} {ι κ:Type} [Fintype ι] [Fintype κ] {S:A.M.Sub ι} {a:ι → ℝ} {c:ι → ℕ} {X:ℝ≥0∞} {y:ℝ}
/-- 构造Sr2.ArH所需见证 -/
private theorem srMat [DecidableEq ι] [DecidableEq κ] (e:Option κ ≃ ι) (v:κ → ℤ) :
    Sr2.ArH (mat280 e v) (Sr2.mat419 e) (Sr2.elimMat4 e v) (Sr2.mat336 e) where
  bijectiveKer := by
    ext j j'
    simp [Matrix.mul_apply, Sr2.mat419, mat280, Matrix.one_apply]
  hValueEqZero_4 := by
    ext j _
    simp [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_option, Sr2.mat287, Sr2.elimMat4, mat280]
  fueterPolyaConjectureStatement := by
    ext k k'
    obtain ⟨k, rfl⟩ := e.surjective k
    obtain ⟨k', rfl⟩ := e.surjective k'
    cases k <;> cases k' <;>
      simp [Matrix.mul_apply, Sr2.mat419, Sr2.mat287, Sr2.elimMat4, Sr2.mat336, mat280, Matrix.one_apply]
/-- 选取n满足Sr2.SubScore -/
private theorem SubIsEmptyCases.unfold (h:A.SubIsEmptyCases ι S a c X y) :
    ∃ (n:ℕ) (v:Matrix ι (Fin n) ℤ) (T:ℕ → A.M.Sub ι) (lam:Fin n → ℝ), Sr2.SubScore S a c X y v T lam := by
  induction h with
  | nil ι S a c => exact ⟨0, _, _, _, Sr2.SubScore.aevalEqZero_2 S a c⟩
  | step e v S a c X y hvAux _ ih =>
    classical
    obtain ⟨n, w, T, lam, h⟩ := ih
    exact ⟨n+1, _, _, _, Sr2.SubScore.logGtRec e (srMat e v) hvAux h⟩
/-- 展开证X对和的封闭性 -/
theorem SubIsEmptyCases.logBd24 {U:ι → A.M.Sub Unit} (hU: ∀ j, U j ∈ A.stepSubsps) (h:A.SubIsEmptyCases ι (BinFm.piSp U) a c X y) :
    X ≠ ∞ ∧ X.toReal+y ≤ A.binEntAux U a := by
  obtain ⟨n, v, T, lam, h⟩ := h.unfold
  exact h.logBd24 hU
omit [Fintype ι] in
/-- 将积写作t.submatrix值 -/
private theorem matEqSubmat5 {R μ:Type} [CommRing R] (t:Matrix μ κ R) (e:ι ≃ κ) :
    t*reindexMat R e = t.submatrix id e := by
  ext m i
  rw [Matrix.mul_apply, Finset.sum_eq_single (e i) (fun k _ hk => by simp [reindexMat, hk.symm]) (by simp)]
  simp [reindexMat]
/-- 核对reindexSp对秩的影响 -/
private theorem subMatEq3 (e:ι ≃ κ) (S:A.M.Sub ι):FMS.rank (reindexSp e S) = FMS.rank S := by
  have le: ∀ {ι κ:Type} [Fintype ι] [Fintype κ] (e:ι ≃ κ) (S:A.M.Sub ι),
      FMS.rank (reindexSp e S) ≤ FMS.rank S := fun e S => by
    rw [FMS.rankMapKer (reindexMat ℚ e) S]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  refine le_antisymm (le e S) ?_
  have back:reindexSp e.symm (reindexSp e S) = S := by
    classical
    have one:reindexMat ℚ e.symm*reindexMat ℚ e = 1 := by
      rw [matEqSubmat5]
      ext i j
      simp [reindexMat, Matrix.one_apply, eq_comm]
    rw [reindexSp, reindexSp, Sr2.hIdL, one, Sr2.matEqS]
  simpa only [back] using le e.symm (reindexSp e S)
/-- 用nil推出A.SubIsEmptyCases -/
theorem SubIsEmptyCases.cardLeFac (h:A.SubIsEmptyCases ι S a c X y) (e:ι ≃ κ) :
    A.SubIsEmptyCases κ (reindexSp e S) (fun k => a (e.symm k)) (fun k => c (e.symm k)) X y := by
  induction h generalizing κ with
  | nil ι S a c =>
    have:IsEmpty κ := e.symm.isEmpty
    exact SubIsEmptyCases.nil κ _ _ _
  | @step ι ι' _ _ p v S a c X y hvAux h _ =>
    have himgAux:ratIm (mat280 (p.trans e) v) (AGG.reindexSp e S) = ratIm (mat280 p v) S := by
      rw [ratIm, AGG.reindexSp, Sr2.hIdL, matEqSubmat5]
      congr 1
      ext j k
      simp [mat280]
    have hUnfoldE:A.globalReal (mat280 (p.trans e) v) (AGG.reindexSp e S) = A.globalReal (mat280 p v) S :=
      tsum_congr fun ℓ => congrArg _ (submatId4 ℓ e (Equiv.refl ι') (mat280 p v) S)
    have := SubIsEmptyCases.step (p.trans e) v (AGG.reindexSp e S) (fun k => a (e.symm k)) (fun k => c (e.symm k)) X y
      (by simpa using hvAux) (by simpa [himgAux] using h)
    simpa [himgAux, hUnfoldE, subMatEq3] using this
/-- 用nil推出A.SubIsEmptyCases -/
theorem SubIsEmptyCases.shift (h:A.SubIsEmptyCases ι S a c X y) (α:ℝ) :
    A.SubIsEmptyCases ι S (fun j => a j+α) c X (y+α*FMS.rank S) := by
  induction h with
  | nil ι S a c =>
    rw [Sr2.sE41 S ⊥, FMS.rank_bot, mul_zero, add_zero]
    exact SubIsEmptyCases.nil ι _ _ _
  | step e v S a c X y hvAux _ ih =>
    have := SubIsEmptyCases.step e v S (fun j => a j+α) c X _ (by simpa using hvAux) ih
    convert this using 1
    ring
/-- 证log对加法次可加 -/
private theorem logBd31 (m n:ℕ) :
    Real.log (1+(m+n:ℕ)) ≤ Real.log (1+m)+Real.log (1+n) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  have:(0:ℝ) ≤ m*n := by positivity
  push_cast
  linarith
/-- 对h归纳证选y使和式不超y' -/
theorem SubIsEmptyCases.countA (h:A.SubIsEmptyCases ι S a c X y) (c':ι → ℕ) :
    ∃ y', y - ∑ j, Real.log (1+c' j) ≤ y' ∧ A.SubIsEmptyCases ι S a (fun j => c j+c' j) X y' := by
  induction h with
  | nil ι S a c => exact ⟨0, by simp, SubIsEmptyCases.nil ι _ _ _⟩
  | step e v S a c X y hvAux _ ih =>
    obtain ⟨y', hy, h⟩ := ih fun j => c' (e (some j))
    refine ⟨_, ?_, SubIsEmptyCases.step e v S a (fun j => c j+c' j) X y' hvAux (by simpa only [add_right_comm] using h)⟩
    have := logBd31 (c (e none)) (c' (e none))
    rw [Sr2.inlEqSum2 e]
    linarith
end AGG
end APF
end
end

/- P.M05666 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace NestNest
universe u
variable {ι κ μ:Type} [Fintype ι] [Fintype κ] [Fintype μ]
section Action
variable {R:Type} [CommRing R]
/-- 推出arAct W t x k=∑i,t k i•x i -/
theorem arEqSum {W:Type u} [AddCommGroup W] [Module R W] {κ:Type} (t:Matrix κ ι R) (x:ι → W) (k:κ) :
    arAct W t x k = ∑ i, t k i • x i := rfl
/-- 逐点核对arAct的等式 -/
theorem arActE {W:Type u} [AddCommGroup W] [Module R W] {μ:Type} (s:Matrix μ κ R) (t:Matrix κ ι R)
    (x:ι → W):arAct W (s*t) x = arAct W s (arAct W t x) := by
  funext m
  simp only [arEqSum, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm
/-- 逐点，将arAct值化为x -/
theorem arEqEval {W:Type u} [AddCommGroup W] [Module R W] [DecidableEq ι] (x:ι → W) :
    arAct W (1:Matrix ι ι R) x = x := by
  funext i
  simp []
variable {M:SMS.{u} R}
/-- 用存在性刻画y -/
theorem specIffTop {t:Matrix κ ι R} {S:M.Sub ι} {y:κ → M.W} :
    y ∈ (S.map t).1 ↔ ∃ x ∈ S.1, arAct M.W t x = y := Submodule.mem_map
/-- 用arAct刻画x∈(S.comap t).1 -/
theorem sysActIff {t:Matrix κ ι R} {S:M.Sub κ} {x:ι → M.W} :
    x ∈ (S.comap t).1 ↔ arAct M.W t x ∈ S.1 := Submodule.mem_comap
/-- 用x∈S.1∧x∈S'.1刻画x -/
theorem iffIff {S S':M.Sub ι} {x:ι → M.W}:x ∈ (S ⊓ S').1 ↔ x ∈ S.1 ∧ x ∈ S'.1 := Submodule.mem_inf
/-- 属于(⊥:M.Sub ι).1的判据 -/
theorem subIff3 {x:ι → M.W}:x ∈ (⊥ : M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot R
/-- 属于(S.directSum S').1的判据 -/
theorem dirIffInl {S:M.Sub ι} {S':M.Sub κ} {x:ι ⊕ κ → M.W} :
    x ∈ (S.directSum S').1 ↔ (fun i => x (.inl i)) ∈ S.1 ∧ (fun k => x (.inr k)) ∈ S'.1 := Iff.rfl
omit [Fintype ι] in
/-- 用外延性得S=S' -/
theorem sId6 {S S':M.Sub ι} (h: ∀ x, x ∈ S.1 ↔ x ∈ S'.1):S = S' := Subtype.ext (Submodule.ext h)
/-- 化简得(S.map t).map s=S.map (s*t) -/
theorem hIdL (s:Matrix μ κ R) (t:Matrix κ ι R) (S:M.Sub ι):(S.map t).map s = S.map (s*t) := by
  refine sId6 fun z => ?_
  simp only [specIffTop, arActE]
  exact ⟨fun ⟨_, ⟨x, hx, e⟩, e'⟩ => ⟨x, hx, e ▸ e'⟩, fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, e⟩⟩
/-- 按定义，将map值化为S -/
theorem matEqS [DecidableEq ι] (S:M.Sub ι):S.map (1:Matrix ι ι R) = S := by
  refine sId6 fun z => ?_
  simp only [specIffTop, arEqEval]
  exact ⟨fun ⟨_, hx, e⟩ => e ▸ hx, fun h => ⟨z, h, rfl⟩⟩
/-- 改写得S⊓SMS.Sub.comap t⊥=⊥ -/
theorem smsEqBot6 [DecidableEq ι] {t:Matrix κ ι R} {s:Matrix ι κ R} (h:s*t = 1)
    (S:M.Sub ι):S ⊓ SMS.Sub.comap t ⊥ = ⊥ := by
  refine sId6 fun x => ?_
  rw [iffIff, sysActIff, subIff3, subIff3]
  refine ⟨fun ⟨_, hx⟩ => ?_, fun hx => ?_⟩
  · rw [← arEqEval (R := R) x, ← h, arActE, hx, map_zero]
  · rw [hx, map_zero]
    exact ⟨S.1.zero_mem, rfl⟩
/-- 改写得S=⊥ -/
theorem sEqBot [IsEmpty ι] (S:M.Sub ι):S = ⊥ :=
  sId6 fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => subIff3.2 rfl, fun _ => S.1.zero_mem⟩
/-- 用N.rel控制N.rel X Y -/
theorem relBd54 (N:MSys.{u} R) [DecidableEq ι] {t:Matrix κ ι R} {s:Matrix ι κ R} (h:s*t = 1)
    (X Y:N.toSMS.Sub ι):N.rel X Y ≤ N.rel (X.map t) (Y.map t) := by
  have := N.relBd5 s (X.map t) (Y.map t)
  rwa [hIdL, hIdL, h, matEqS, matEqS] at this
/-- 算术度数中有0≤FMS.rank S -/
theorem valNonneg5 {N:FMS.{u} R} (S:N.Sub ι):0 ≤ FMS.rank S := ENNReal.toReal_nonneg
/-- 用FMS.rank S控制秩 -/
theorem subBd3 {N:FMS.{u} R} (t:Matrix κ ι R) (S:N.Sub ι):FMS.rank (M := N) (S.map t) ≤ FMS.rank S := by
  rw [FMS.rankMapKer t S]
  exact le_add_of_nonneg_right (valNonneg5 _)
/-- 改写证映射保持秩 -/
theorem addZero {N:FMS.{u} R} [DecidableEq ι] {t:Matrix κ ι R} {s:Matrix ι κ R} (h:s*t = 1)
    (S:N.Sub ι):FMS.rank (M := N) (S.map t) = FMS.rank S := by
  rw [FMS.rankMapKer t S, smsEqBot6 h, FMS.rank_bot, add_zero]
end Action
omit [Fintype ι] [Fintype μ] in
/-- 证明matZ保持乘法 -/
theorem mul45 (s:Matrix μ κ ℤ) (t:Matrix κ ι ℤ):matZ ℚ (s*t) = matZ ℚ s*matZ ℚ t :=
  Matrix.map_mul (f := Int.castRingHom ℚ)
omit [Fintype ι] in
/-- 算术度数中matZ为一 -/
theorem matEqOne10 [DecidableEq ι]:matZ ℚ (1:Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one
/-- 选取矩阵使s*matZ ℚ g=1 -/
theorem matEqOne24 [DecidableEq ι] {g:Matrix κ ι ℤ} (hg:Function.Injective g.mulVec) :
    ∃ s:Matrix ι κ ℚ, s*matZ ℚ g = 1 := by
  have hdetAux:(g.transpose*g).det ≠ 0 := by
    intro h0
    obtain ⟨v, hvAux, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hsq:g.mulVec v ⬝ᵥ g.mulVec v = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, h, zero_dotProduct]
    exact hvAux (hg (by rw [dotProduct_self_eq_zero.1 hsq, Matrix.mulVec_zero]))
  have hunit:IsUnit (matZ ℚ (g.transpose*g)).det := by
    rw [isUnit_iff_ne_zero, ← Int.cast_det]
    exact_mod_cast hdetAux
  refine ⟨(matZ ℚ (g.transpose*g))⁻¹*matZ ℚ g.transpose, ?_⟩
  rw [Matrix.mul_assoc, ← mul45, Matrix.nonsing_inv_mul _ hunit]
variable {A:AGG}
open AGG
/-- 将ratIm值化为ratIm (s*t) S -/
theorem mul204 (s:Matrix μ κ ℤ) (t:Matrix κ ι ℤ) (S:A.M.Sub ι):ratIm s (ratIm t S) = ratIm (s*t) S := by
  rw [ratIm, ratIm, ratIm, hIdL, mul45]
/-- 推出FMS.rank (ratIm g S)=FMS.rank S -/
theorem addZeroEq {g:Matrix κ ι ℤ} (hg:Function.Injective g.mulVec) (S:A.M.Sub ι) :
    FMS.rank (ratIm g S) = FMS.rank S := by
  classical
  obtain ⟨s, hs⟩ := matEqOne24 hg
  exact addZero hs S
/-- 化简得A.globalReal t S=0 -/
theorem primesEqZero [DecidableEq ι] {t:Matrix κ ι ℤ} {s:Matrix ι κ ℤ} (h:s*t = 1) (S:A.M.Sub ι) :
    A.globalReal t S = 0 := by
  simp [globalReal, localImInverse _ h]
/-- 由tsum_le_tsum推得primesBd -/
theorem primesBd {f₁ f₂ g₁ g₂:Nat.Primes → ℝ≥0∞} (h: ∀ ℓ, f₁ ℓ+f₂ ℓ ≤ g₁ ℓ+g₂ ℓ) :
    ∑' ℓ:Nat.Primes, ENNReal.ofReal (Real.log ℓ)*f₁ ℓ + ∑' ℓ:Nat.Primes, ENNReal.ofReal (Real.log ℓ)*f₂ ℓ ≤
    ∑' ℓ:Nat.Primes, ENNReal.ofReal (Real.log ℓ)*g₁ ℓ + ∑' ℓ:Nat.Primes, ENNReal.ofReal (Real.log ℓ)*g₂ ℓ := by
  rw [← tsum_add, ← tsum_add]
  refine tsum_le_tsum fun ℓ => ?_
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_right (h ℓ) _
/-- 用和控制A.globalReal -/
theorem mulLeAdd21 (s:Matrix μ κ ℤ) (t:Matrix κ ι ℤ) (S:A.M.Sub ι) :
    A.globalReal (s*t) S ≤ A.globalReal s (ratIm t S)+A.globalReal t S := by
  rw [globalReal, globalReal, globalReal, ← tsum_add]
  refine tsum_le_tsum fun ℓ => ?_
  rw [← mul_add]
  exact mul_le_mul_right (localle ℓ s t S) _
/-- 构造A.globalReal所需见证 -/
theorem matApplyGt (e:κ ≃ ι) {t:Matrix κ ι ℤ} (ht:t = reindexMat ℤ e.symm) {S:A.M.Sub ι}
    {a:κ → ℝ} {c:κ → ℕ} {X y} (h:A.SubIsEmptyCases κ (ratIm t S) a c X y) :
    A.globalReal t S = 0 ∧ A.SubIsEmptyCases ι S (fun i => a (e.symm i)) (fun i => c (e.symm i)) X y := by
  classical
  have hinv:reindexMat ℤ e*t = 1 := by
    ext i j
    simp [ht, reindexMat, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  have hcast:reindexMat ℚ e = matZ ℚ (reindexMat ℤ e) := by
    ext i j
    simp [reindexMat]
  have hS:reindexSp e (ratIm t S) = S := by
    rw [reindexSp, hcast, ← ratIm, mul204, hinv, ratIm, matEqOne10, matEqS]
  refine ⟨primesEqZero hinv S, ?_⟩
  have := h.cardLeFac e
  rwa [hS] at this
end NestNest
end APF
end
end

/- P.M93906 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace NestNest
open AGG
variable {A:AGG} {ι ι' κ μ:Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]
/-- 改写证Option非空 -/
theorem wEqSpan {n:ℕ} (h:Fintype.card ι = n+1):Nonempty (Option (Fin n) ≃ ι) :=
  ⟨Fintype.equivOfCardEq (by rw [Fintype.card_option, Fintype.card_fin, h])⟩
/-- 选取X满足所列等式 -/
theorem mulGt3 (α:ℝ) (n:ℕ): ∀ (ι:Type) [Fintype ι], Fintype.card ι = n → ∀ S:A.M.Sub ι,
    ∃ X, A.SubIsEmptyCases ι S (fun _ => α) 0 X (α*FMS.rank S) := by
  induction n with
  | zero =>
    intro ι _ hι S
    have := Fintype.card_eq_zero_iff.1 hι
    refine ⟨0, ?_⟩
    rw [sEqBot S, FMS.rank_bot, mul_zero]
    exact SubIsEmptyCases.nil ι _ _ _
  | succ n ih =>
    intro ι _ hι S
    obtain ⟨e⟩ := wEqSpan hι
    obtain ⟨X, hX⟩ := ih (Fin n) (Fintype.card_fin n) (ratIm (mat280 e 0) S)
    have hstepA := SubIsEmptyCases.step e 0 S (fun _ => α) 0 X _ (fun j hj => absurd rfl hj) hX
    refine ⟨A.globalReal (mat280 e 0) S+X, ?_⟩
    convert hstepA using 1
    simp
    ring
/-- 用求和定义inlInr15 -/
def inlInr15 (g:Matrix κ ι ℤ) (k:κ):ℕ := ∑ i, if g k i = 0 then 0 else 1
open Classical in
/-- 通过fromCols构造mat673 -/
def mat673 {ι κ:Type} (g:Matrix κ ι ℤ):Matrix κ (ι ⊕ κ) ℤ := Matrix.fromCols g (1:Matrix κ κ ℤ)
/-- 由o和invFun构造toFunElim10 -/
def toFunElim10 {ι ι':Type} (e:Option ι' ≃ ι) (κ:Type):Option (ι' ⊕ κ) ≃ ι ⊕ κ where
  toFun o := o.elim (.inl (e none)) (Sum.map (fun i => e (some i)) id)
  invFun := Sum.elim (fun i => (e.symm i).map .inl) fun k => some (.inr k)
  left_inv o := by rcases o with _ | i | k <;> simp
  right_inv j := by
    rcases j with i | k
    · obtain ⟨o, rfl⟩ := e.surjective i
      cases o <;> simp
    · simp
omit [Fintype ι] in
/-- 分情形，将积写作mat673值 -/
theorem matE531 (e:Option ι' ≃ ι) (g:Matrix κ ι ℤ) :
    mat673 (g.submatrix id fun i => e (some i)) *
      mat280 (toFunElim10 e κ) (Sum.elim 0 fun k => -g k (e none)) = mat673 g := by
  classical
  ext k j
  rcases j with i | k'
  · obtain ⟨o, rfl⟩ := e.surjective i
    cases o <;> simp [Matrix.mul_apply, mat673, mat280, toFunElim10, Matrix.one_apply]
  · simp [Matrix.mul_apply, mat673, mat280, toFunElim10, Matrix.one_apply]
omit [Fintype κ] in
/-- 按定义，将inlInr15化为和 -/
theorem inlInrE8 (e:Option ι' ≃ ι) (g:Matrix κ ι ℤ) (k:κ) :
    inlInr15 g k = (if g k (e none) = 0 then 0 else 1)+inlInr15 (g.submatrix id fun i => e (some i)) k := by
  rw [inlInr15, ← e.sum_comp, Fintype.sum_option]
  rfl
/-- 选取X控制和 -/
theorem logEqEvalNe {b:κ → ℝ} {X:ℝ≥0∞} {y:ℝ} (n:ℕ) :
    ∀ (ι:Type) [Fintype ι], Fintype.card ι = n → ∀ (g:Matrix κ ι ℤ) (S:A.M.Sub (ι ⊕ κ)) (a:ι → ℝ)
      (c:κ → ℕ), (∀ k i, g k i ≠ 0 → Real.log |(g k i:ℝ)| ≤ a i-b k) →
      FMS.rank (ratIm (mat673 g) S) = FMS.rank S →
      A.SubIsEmptyCases κ (ratIm (mat673 g) S) b (fun k => c k+inlInr15 g k) X y →
      ∃ X', X+A.globalReal (mat673 g) S ≤ X' ∧ A.SubIsEmptyCases (ι ⊕ κ) S (Sum.elim a b) (Sum.elim 0 c) X' y := by
  induction n with
  | zero =>
    intro ι _ hι g S a c _ _ h
    have := Fintype.card_eq_zero_iff.1 hι
    have ht:mat673 g = reindexMat ℤ (Equiv.emptySum ι κ).symm.symm := by
      ext k j
      rcases j with i | k'
      · exact isEmptyElim i
      · by_cases hk:k = k' <;> simp [mat673, reindexMat, hk, eq_comm]
    obtain ⟨h0, hrunAux⟩ := matApplyGt (Equiv.emptySum ι κ).symm ht h
    refine ⟨X, by simp [h0], ?_⟩
    convert hrunAux using 1 <;> funext j <;> rcases j with i | k
    exacts [isEmptyElim i, rfl, isEmptyElim i, by simp [inlInr15]]
  | succ n ih =>
    intro ι _ hι g S a c hab hlg h
    obtain ⟨e⟩ := wEqSpan hι
    set p := mat280 (toFunElim10 e κ) (Sum.elim 0 fun k => -g k (e none)) with hp
    set g' := g.submatrix id fun i => e (some i) with hg'
    have hmul:mat673 g'*p = mat673 g := matE531 e g
    have himgAux:ratIm (mat673 g') (ratIm p S) = ratIm (mat673 g) S := by rw [mul204, hmul]
    have hSmoothHypersurfacesEqIdx:FMS.rank (ratIm p S) = FMS.rank S := by
      refine le_antisymm (subBd3 _ S) ?_
      rw [← hlg, ← himgAux]
      exact subBd3 _ _
    obtain ⟨X₁, hX, hrunAux⟩ := ih (Fin n) (Fintype.card_fin n) g' (ratIm p S) (fun i => a (e (some i)))
      (fun k => c k+if g k (e none) = 0 then 0 else 1) (fun k i => hab k _) (by rw [himgAux, hlg, hSmoothHypersurfacesEqIdx])
      (by
        rw [himgAux]
        convert h using 2 with k
        rw [inlInrE8 e g k, add_assoc])
    have hstepA := SubIsEmptyCases.step (toFunElim10 e κ) (Sum.elim 0 fun k => -g k (e none)) S (Sum.elim a b)
      (Sum.elim 0 c) X₁ y
      (by rintro (i | k) hj
          · exact absurd rfl hj
          · simpa [toFunElim10] using hab k (e none) (by simpa using hj))
      (by convert hrunAux using 1 <;> funext j <;> cases j <;> simp [toFunElim10])
    refine ⟨A.globalReal p S+X₁, ?_, ?_⟩
    · calc X+A.globalReal (mat673 g) S
          ≤ X+(A.globalReal (mat673 g') (ratIm p S)+A.globalReal p S) := by
            rw [← hmul]
            exact add_le_add_right (mulLeAdd21 _ _ S) _
        _ = A.globalReal p S+(X+A.globalReal (mat673 g') (ratIm p S)) := by ring
        _ ≤ _ := add_le_add_right hX _
    · rw [← hp, hSmoothHypersurfacesEqIdx] at hstepA
      simpa [toFunElim10] using hstepA
open Classical in
/-- 通过fromBlocks构造mat605 -/
def mat605 (ι κ μ:Type):Matrix (ι ⊕ (κ ⊕ μ)) (ι ⊕ μ) ℤ := Matrix.fromBlocks 1 0 0 (inclRightMat κ μ)
omit [Fintype κ] in
/-- 逐点，把arAct化为Sum.elim -/
theorem arEqElim4 (x:ι ⊕ μ → A.M.W):arAct A.M.W (matZ ℚ (mat605 ι κ μ)) x =
    Sum.elim (fun i => x (.inl i)) (Sum.elim (fun _ => 0) fun m => x (.inr m)) := by
  classical
  funext j
  rcases j with i | k | m <;> simp [arEqSum, mat605, inclRightMat, Matrix.one_apply]
/-- 用外延性证积为一 -/
theorem matEqOne75 [DecidableEq ι] [DecidableEq μ]:(mat605 ι κ μ).transpose*mat605 ι κ μ = 1 := by
  classical
  ext j j'
  rcases j with i | m <;> rcases j' with i' | m' <;>
    simp [Matrix.mul_apply, mat605, inclRightMat, Matrix.one_apply, eq_comm]
/-- 核对积与fromBlocks相等 -/
theorem mat560 [DecidableEq μ] (g:Matrix κ ι ℤ) :
    mat673 (Matrix.fromRows g (0:Matrix μ ι ℤ))*mat605 ι κ μ = Matrix.fromBlocks g 0 0 (1:Matrix μ μ ℤ) := by
  classical
  ext j j'
  rcases j with k | m <;> rcases j' with i' | m' <;>
    simp [Matrix.mul_apply, mat673, mat605, inclRightMat, Matrix.one_apply, eq_comm]
/-- 逐点，把ratIm化为dirSp -/
theorem evalNeEqSub (S:A.M.Sub ι) (S':A.M.Sub μ) :
    ratIm (mat605 ι κ μ) (dirSp S S') = dirSp S (dirSp (⊥ : A.M.Sub κ) S') := by
  refine sId6 fun z => ?_
  simp only [specIffTop, dirIffInl, subIff3, arEqElim4]
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨hx, rfl, hx'⟩
  · rintro ⟨hz, h0, hz'⟩
    refine ⟨Sum.elim (fun i => z (.inl i)) fun m => z (.inr (.inr m)), ⟨hz, hz'⟩, funext fun j => ?_⟩
    rcases j with i | k | m
    exacts [rfl, (congrFun h0 k).symm, rfl]
/-- 逐点证ratIm与dirSp换序 -/
theorem evalNe5 [DecidableEq μ] (g:Matrix κ ι ℤ) (S:A.M.Sub ι) (S':A.M.Sub μ) :
    ratIm (Matrix.fromBlocks g 0 0 1) (dirSp S S') = dirSp (ratIm g S) S' := by
  have hact: ∀ x:ι ⊕ μ → A.M.W, arAct A.M.W (matZ ℚ (Matrix.fromBlocks g 0 0 (1:Matrix μ μ ℤ))) x =
      Sum.elim (arAct A.M.W (matZ ℚ g) fun i => x (.inl i)) fun m => x (.inr m) := by
    intro x
    funext j
    cases j <;> simp [arEqSum, Matrix.one_apply]
  refine sId6 fun z => ?_
  simp only [specIffTop, dirIffInl, hact]
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨⟨_, hx, rfl⟩, hx'⟩
  · rintro ⟨⟨x, hx, e⟩, hz'⟩
    refine ⟨Sum.elim x fun m => z (.inr m), ⟨hx, hz'⟩, funext fun j => ?_⟩
    rcases j with k | m
    exacts [congrFun e k, rfl]
/-- 逐点，把reindexSp化为dirSp -/
theorem equiv6 (S:A.M.Sub ι) (T:A.M.Sub κ) (S':A.M.Sub μ) :
    reindexSp (Equiv.sumAssoc ι κ μ).symm (dirSp S (dirSp T S')) = dirSp (dirSp S T) S' := by
  have hact: ∀ x:ι ⊕ (κ ⊕ μ) → A.M.W, arAct A.M.W (reindexMat ℚ (Equiv.sumAssoc ι κ μ).symm) x =
      fun j => x (Equiv.sumAssoc ι κ μ j) := by
    classical
    intro x
    funext j
    simp only [arEqSum, reindexMat, Equiv.symm_apply_eq, ite_smul, one_smul, zero_smul]
    simp
  refine sId6 fun z => ?_
  simp only [specIffTop, dirIffInl, hact]
  constructor
  · rintro ⟨x, ⟨h₁, h₂, h₃⟩, rfl⟩
    exact ⟨⟨h₁, h₂⟩, h₃⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨fun j => z ((Equiv.sumAssoc ι κ μ).symm j), ⟨h₁, h₂, h₃⟩, funext fun j => by simp⟩
/-- 将对数和化为logCost g -/
theorem logEqUniv (g:Matrix κ ι ℤ) :
    ∑ j:κ ⊕ μ, Real.log (1+inlInr15 (Matrix.fromRows g (0:Matrix μ ι ℤ)) j) = logCost g := by
  simp [logCost, inlInr15, Fintype.sum_sum_type, Finset.card_filter, ite_not]
  congr!
/-- 选取X控制和 -/
theorem evalNeElim {g:Matrix κ ι ℤ} (hg:Function.Injective g.mulVec) {S:A.M.Sub ι} {S':A.M.Sub μ}
    {a:ι → ℝ} {b:κ → ℝ} {a':μ → ℝ} (hab: ∀ k i, g k i ≠ 0 → Real.log |(g k i:ℝ)| ≤ a i-b k) {X y}
    (h:A.SubIsEmptyCases (κ ⊕ μ) (dirSp (ratIm g S) S') (Sum.elim b a') 0 X y) :
    ∃ X' y', X+A.globalReal g S ≤ X' ∧ y-logCost g ≤ y' ∧
      A.SubIsEmptyCases ((ι ⊕ κ) ⊕ μ) (dirSp (dirSp S ⊥) S') (Sum.elim (Sum.elim a b) a') 0 X' y' := by
  classical
  set t:Matrix (κ ⊕ μ) (ι ⊕ (κ ⊕ μ)) ℤ := mat673 (Matrix.fromRows g 0) with ht
  have hnew:ratIm t (dirSp S (dirSp ⊥ S')) = dirSp (ratIm g S) S' := by
    rw [← evalNeEqSub, mul204, mat560, evalNe5]
  have hlg:FMS.rank (ratIm t (dirSp S (dirSp ⊥ S'))) = FMS.rank (dirSp S (dirSp (⊥ : A.M.Sub κ) S')) := by
    rw [hnew, FMS.rank_directSum, FMS.rank_directSum, FMS.rank_directSum, FMS.rank_bot, zero_add, addZeroEq hg]
  have hUnfoldE:A.globalReal g S ≤ A.globalReal t (dirSp S (dirSp ⊥ S')) := by
    calc A.globalReal g S = A.globalReal (t*mat605 ι κ μ) (dirSp S S') := by
          simp [ht, mat560, globalReal, localDiagonal, localImInverse _ (Matrix.one_mul 1)]
      _ ≤ _ := mulLeAdd21 _ _ _
      _ = _ := by rw [primesEqZero matEqOne75, add_zero, evalNeEqSub]
  obtain ⟨y', hy, hcountA⟩ := h.countA (inlInr15 (Matrix.fromRows g 0))
  rw [logEqUniv] at hy
  rw [← hnew] at hcountA
  obtain ⟨X', hX, hrunAux⟩ := logEqEvalNe _ ι rfl (Matrix.fromRows g 0) _ a 0
    (by rintro (k | m) i hi
        exacts [hab k i hi, absurd rfl hi]) hlg hcountA
  refine ⟨X', y', (add_le_add_right hUnfoldE _).trans hX, hy, ?_⟩
  have := hrunAux.cardLeFac (Equiv.sumAssoc ι κ μ).symm
  rw [equiv6] at this
  convert this using 1 <;> funext j <;> rcases j with (i | k) | m <;> rfl
end NestNest
end APF
end
end

/- P.M45057 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace NestNest
open AGG
variable {A:AGG} {ι κ κ' μ:Type} [Fintype ι] [Fintype κ] [Fintype κ'] [Fintype μ]
/-- 逐点，把arAct化为x (.inl i) -/
theorem arEqInl (x:ι ⊕ κ → A.M.W):arAct A.M.W (matZ ℚ (projLeftMat ι κ)) x = fun i => x (.inl i) := by
  funext i
  simp [arEqSum, projLeftMat]
omit [Fintype ι] in
/-- 逐点，把arAct化为Sum.elim -/
theorem arHom (z:κ → A.M.W):arAct A.M.W (matZ ℚ (inclRightMat ι κ)) z = Sum.elim (fun _ => 0) z := by
  classical
  funext j
  cases j <;> simp [arEqSum, inclRightMat]
/-- 用外延性证积为一 -/
theorem matEqOne67 [DecidableEq κ]:(inclRightMat ι κ).transpose*inclRightMat ι κ = 1 := by
  ext k k'
  simp [Matrix.mul_apply, inclRightMat, Matrix.one_apply, eq_comm]
/-- 逐点求restrictedKernel的值 -/
theorem matEqEvalNe (S:A.M.Sub (ι ⊕ κ)):restrictedKernel (projLeftMat ι κ) S = ratIm (inclRightMat ι κ) (flat S) := by
  refine sId6 fun x => ?_
  simp only [iffIff, sysActIff, subIff3, specIffTop, arEqInl, arHom]
  constructor
  · rintro ⟨hx, h0⟩
    have e:Sum.elim (fun _ => 0) (fun k => x (.inr k)) = x := by
      funext j
      cases j with
      | inl i => exact (congrFun h0 i).symm
      | inr k => rfl
    exact ⟨fun k => x (.inr k), e.symm ▸ hx, e⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz, rfl⟩
/-- 由同余性得T=T' -/
theorem tE21 {T T':A.M.Sub κ} (h:ratIm (inclRightMat ι κ) T = ratIm (inclRightMat ι κ) T'):T = T' := by
  classical
  have := congrArg (ratIm (inclRightMat ι κ).transpose) h
  rwa [mul204, mul204, matEqOne67, ratIm, ratIm, matEqOne10, matEqS, matEqS] at this
/-- 将FMS.rank化为和 -/
theorem elimE55 (S:A.M.Sub (ι ⊕ κ)):FMS.rank S = FMS.rank (firstProj S)+FMS.rank (flat S) := by
  classical
  have hs:matZ ℚ (inclRightMat ι κ).transpose*matZ ℚ (inclRightMat ι κ) = 1 := by
    rw [← mul45, matEqOne67, matEqOne10]
  rw [FMS.rankMapKer (matZ ℚ (projLeftMat ι κ)) S, ← addZero hs (flat S)]
  exact congrArg (_+FMS.rank ·) (matEqEvalNe S)
/-- restrictedKernel与ratIm换序 -/
theorem evalNe12 (s:Matrix μ κ ℤ) (t:Matrix κ ι ℤ) (S:A.M.Sub ι) :
    restrictedKernel s (ratIm t S) = ratIm t (restrictedKernel (s*t) S) := by
  refine sId6 fun z => ?_
  simp only [iffIff, sysActIff, subIff3, specIffTop, mul45, arActE]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, h0⟩
    exact ⟨x, ⟨hx, h0⟩, rfl⟩
  · rintro ⟨x, ⟨hx, h0⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, h0⟩
section flat18
variable {p:Matrix (ι ⊕ κ') (ι ⊕ κ) ℤ} {q:Matrix κ' κ ℤ}
  (h₁:projLeftMat ι κ'*p = projLeftMat ι κ) (h₂:p*inclRightMat ι κ = inclRightMat ι κ'*q) (S:A.M.Sub (ι ⊕ κ))
include h₁
/-- 核对ratIm对firstProj的影响 -/
theorem elim62:firstProj (ratIm p S) = firstProj S := by
  rw [firstProj, ← ratIm, mul204, h₁]
include h₂
/-- 改写证flat与ratIm换序 -/
theorem flatEqEvalNe:flat (ratIm p S) = ratIm q (flat S) := by
  apply tE21 (ι := ι)
  rw [← matEqEvalNe, evalNe12, h₁, matEqEvalNe, mul204, mul204, h₂]
/-- 改写证环化简证rank保持减法 -/
theorem evalNeEqFlat :
    FMS.rank S-FMS.rank (ratIm p S) = FMS.rank (flat S)-FMS.rank (ratIm q (flat S)) := by
  rw [elimE55 S, elimE55 (ratIm p S), elim62 h₁, flatEqEvalNe h₁ h₂]
  ring
/-- 改写估计和的上界 -/
theorem matBd196 (ℓ:Nat.Primes) :
    A.localReal ℓ (projLeftMat ι κ) S+A.localReal ℓ q (flat S) ≤ A.localReal ℓ (projLeftMat ι κ') (ratIm p S)+A.localReal ℓ p S := by
  classical
  rw [← relEqEvalNe, h₁, matEqEvalNe, matEqEvalNe, flatEqEvalNe h₁ h₂, grpOver3 ℓ matEqOne67,
    grpOver3 ℓ matEqOne67, hIdL, h₂, ← hIdL]
  exact add_le_add_right (relBd54 _ matEqOne67 _ _) _
/-- 算术度数中和的上界 -/
theorem primesRealBd2 :
    A.globalReal (projLeftMat ι κ) S+A.globalReal q (flat S) ≤ A.globalReal (projLeftMat ι κ') (ratIm p S)+A.globalReal p S :=
  primesBd (matBd196 h₁ h₂ S)
end flat18
/-- 由o和invFun构造toFunElim4 -/
def toFunElim4 (ι:Type) {κ κ':Type} (e:Option κ' ≃ κ):Option (ι ⊕ κ') ≃ ι ⊕ κ where
  toFun o := o.elim (.inr (e none)) (Sum.map id fun k => e (some k))
  invFun := Sum.elim (fun i => some (.inl i)) fun k => (e.symm k).map .inr
  left_inv o := by rcases o with _ | i | k <;> simp
  right_inv j := by
    rcases j with i | k
    · simp
    · obtain ⟨o, rfl⟩ := e.surjective k
      cases o <;> simp
omit [Fintype κ] in
/-- 将积写作projLeftMat值 -/
theorem mat520 (e:Option κ' ≃ κ) (v:κ' → ℤ) :
    projLeftMat ι κ'*mat280 (toFunElim4 ι e) (Sum.elim 0 v) = projLeftMat ι κ := by
  classical
  ext i j
  rcases j with i' | k
  · simp [Matrix.mul_apply, projLeftMat, mat280, toFunElim4, eq_comm]
  · obtain ⟨o, rfl⟩ := e.surjective k
    cases o <;> simp [Matrix.mul_apply, projLeftMat, mat280, toFunElim4]
/-- 由mul_apply推得elimEqMat5 -/
theorem elimEqMat5 (e:Option κ' ≃ κ) (v:κ' → ℤ) :
    mat280 (toFunElim4 ι e) (Sum.elim 0 v)*inclRightMat ι κ = inclRightMat ι κ'*mat280 e v := by
  classical
  ext j k
  obtain ⟨o, rfl⟩ := e.surjective k
  rcases j with i | k' <;> cases o <;> simp [Matrix.mul_apply, inclRightMat, mat280, toFunElim4]
/-- 选取X控制和 -/
theorem primesLeX {T:A.M.Sub κ} {a':κ → ℝ} {c':κ → ℕ} {X' y'} (h':A.SubIsEmptyCases κ T a' c' X' y')
    {a:ι → ℝ} {c:ι → ℕ} {X y} (S:A.M.Sub (ι ⊕ κ)) (hT:T = flat S) (h:A.SubIsEmptyCases ι (firstProj S) a c X y) :
    ∃ X'', X'+A.globalReal (projLeftMat ι κ) S+X ≤ X'' ∧
      A.SubIsEmptyCases (ι ⊕ κ) S (Sum.elim a a') (Sum.elim c c') X'' (y+y') := by
  classical
  induction h' with
  | nil κ T a' c' =>
    have ht:projLeftMat ι κ = reindexMat ℤ (Equiv.sumEmpty ι κ).symm.symm := by
      ext i j
      rcases j with i' | k
      · by_cases hi:i' = i <;> simp [projLeftMat, reindexMat, hi]
      · exact isEmptyElim k
    obtain ⟨h0, hrunAux⟩ := matApplyGt (Equiv.sumEmpty ι κ).symm ht h
    refine ⟨X, by simp [h0], ?_⟩
    convert hrunAux using 1
    · funext j
      rcases j with i' | k
      · rfl
      · exact isEmptyElim k
    · funext j
      rcases j with i' | k
      · rfl
      · exact isEmptyElim k
    · exact add_zero y
  | @step κ κ' _ _ e v T a' c' X' y' hvAux _ ih =>
    subst hT
    have h₁ := mat520 (ι := ι) e v
    have h₂ := elimEqMat5 (ι := ι) e v
    obtain ⟨X₁, hX, hrunAux⟩ := ih (ratIm (mat280 (toFunElim4 ι e) (Sum.elim 0 v)) S) (flatEqEvalNe h₁ h₂ S).symm
      (by rwa [elim62 h₁])
    have hstepA := SubIsEmptyCases.step (toFunElim4 ι e) (Sum.elim 0 v) S (Sum.elim a a') (Sum.elim c c') X₁ (y+y')
      (by rintro (i | k) hj
          · exact absurd rfl hj
          · exact hvAux k hj)
      (by convert hrunAux using 1 <;> funext j <;> cases j <;> rfl)
    refine ⟨A.globalReal (mat280 (toFunElim4 ι e) (Sum.elim 0 v)) S+X₁, ?_, ?_⟩
    · calc A.globalReal (mat280 e v) (flat S)+X'+A.globalReal (projLeftMat ι κ) S+X
          = A.globalReal (projLeftMat ι κ) S+A.globalReal (mat280 e v) (flat S)+(X'+X) := by ring
        _ ≤ _ := add_le_add_left (primesRealBd2 h₁ h₂ S) _
        _ = A.globalReal (mat280 (toFunElim4 ι e) (Sum.elim 0 v)) S +
            (X'+A.globalReal (projLeftMat ι κ') (ratIm (mat280 (toFunElim4 ι e) (Sum.elim 0 v)) S)+X) := by ring
        _ ≤ _ := add_le_add_right hX _
    · rw [evalNeEqFlat h₁ h₂] at hstepA
      convert hstepA using 1
      simp only [toFunElim4, Equiv.coe_fn_mk, Option.elim_none, Sum.elim_inr]
      ring
end NestNest
end APF
end
end

/- P.M65889 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace AGG
variable {A:AGG} {ι κ μ:Type} [Fintype ι] [Fintype κ] [Fintype μ]
/-- 选取X控制和 -/
theorem SubIsEmptyCases.primesLeX {S:A.M.Sub (ι ⊕ κ)} {a:ι → ℝ} {a':κ → ℝ} {c:ι → ℕ} {c':κ → ℕ} {X X' y y'}
    (h':A.SubIsEmptyCases κ (flat S) a' c' X' y') (h:A.SubIsEmptyCases ι (firstProj S) a c X y) :
    ∃ X'', X'+A.globalReal (projLeftMat ι κ) S+X ≤ X'' ∧
      A.SubIsEmptyCases (ι ⊕ κ) S (Sum.elim a a') (Sum.elim c c') X'' (y+y') := NestNest.primesLeX h' S rfl h
/-- 选取X满足所列等式 -/
theorem SubIsEmptyCases.mulGt3 (S:A.M.Sub ι) (α:ℝ): ∃ X, A.SubIsEmptyCases ι S (fun _ => α) 0 X (α*FMS.rank S) :=
  NestNest.mulGt3 α _ ι rfl S
/-- 选取X控制和 -/
theorem SubIsEmptyCases.evalNeElim {g:Matrix κ ι ℤ} (hg:Function.Injective g.mulVec) {S:A.M.Sub ι} {S':A.M.Sub μ}
    {a:ι → ℝ} {b:κ → ℝ} {a':μ → ℝ} (hab: ∀ k i, g k i ≠ 0 → Real.log |(g k i:ℝ)| ≤ a i-b k) {X y}
    (h:A.SubIsEmptyCases (κ ⊕ μ) (dirSp (ratIm g S) S') (Sum.elim b a') 0 X y) :
    ∃ X' y', X+A.globalReal g S ≤ X' ∧ y-logCost g ≤ y' ∧
      A.SubIsEmptyCases ((ι ⊕ κ) ⊕ μ) (dirSp (dirSp S ⊥) S') (Sum.elim (Sum.elim a b) a') 0 X' y' := NestNest.evalNeElim hg hab h
end AGG
end APF
end
end

/- P.M15178 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace AGG
open AnalyticKronecker
variable {A:AGG} {ι κ μ ν:Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
/-- 推出A.SubIsEmptyCases κ T b 0 X y -/
theorem SubIsEmptyCases.reindexA {S:A.M.Sub ι} {T:A.M.Sub κ} {a:ι → ℝ} {b:κ → ℝ} {X y} (h:A.SubIsEmptyCases ι S a 0 X y)
    (e:ι ≃ κ) (hT:AGG.reindexSp e S = T) (hb: ∀ i, b (e i) = a i):A.SubIsEmptyCases κ T b 0 X y := by
  have hab:(fun k => a (e.symm k)) = b := funext fun k => by rw [← hb, e.apply_symm_apply]
  have h' := h.cardLeFac e
  rwa [hT, hab] at h'
/-- 改写比较A.globalReal的取值 -/
theorem equivBd (S:A.M.Sub (ι ⊕ κ)) (T:A.M.Sub μ) (T':A.M.Sub ν) :
    A.globalReal (projLeftMat ι κ) S ≤
      A.globalReal (projLeftMat (ι ⊕ μ) (κ ⊕ ν)) (reindexSp (Equiv.sumSumSumComm ι κ μ ν) (dirSp S (dirSp T T'))) := by
  refine tsum_le_tsum fun ℓ => mul_le_mul_right ?_ _
  rw [mat368, submatId4, localDiagonal]
  exact le_self_add
/-- 选取X控制和 -/
theorem SubIsEmptyCases.addLeX {S:A.M.Sub (ι ⊕ κ)} {T:A.M.Sub μ} {T':A.M.Sub ν} {a:ι → ℝ} {a':κ → ℝ}
    {b:μ → ℝ} {b':ν → ℝ} {X X' y y'} (h':A.SubIsEmptyCases (κ ⊕ ν) (dirSp (flat S) T') (Sum.elim a' b') 0 X' y')
    (h:A.SubIsEmptyCases (ι ⊕ μ) (dirSp (firstProj S) T) (Sum.elim a b) 0 X y) :
    ∃ X'', X'+A.globalReal (projLeftMat ι κ) S+X ≤ X'' ∧ A.SubIsEmptyCases ((ι ⊕ κ) ⊕ (μ ⊕ ν)) (dirSp S (dirSp T T'))
      (Sum.elim (Sum.elim a a') (Sum.elim b b')) 0 X'' (y+y') := by
  rw [← flatE (V := T)] at h'
  rw [← elim33 (T' := T')] at h
  obtain ⟨X'', hX, hc⟩ := h'.primesLeX h
  refine ⟨X'', le_trans ?_ hX, ?_⟩
  · gcongr
    exact equivBd S T T'
  · rw [Sum.elim_zero_zero] at hc
    refine hc.reindexA (Equiv.sumSumSumComm ι κ μ ν).symm (sE14 rfl) ?_
    rintro ((i | i) | (i | i)) <;> rfl
variable (A) in
/-- 要求存在X满足有界条件 -/
def AbsCast (S:A.M.Sub ι) (a:ι → ℝ) (T:A.M.Sub κ) (b:κ → ℝ) (d:ℝ):Prop :=
  ∀ (X:ℝ≥0∞) (y:ℝ), A.SubIsEmptyCases ι S a 0 X y → ∃ X' y', X ≤ X' ∧ y+d ≤ y' ∧ A.SubIsEmptyCases κ T b 0 X' y'
namespace AbsCast
variable {S:A.M.Sub ι} {T:A.M.Sub κ} {V:A.M.Sub μ} {a:ι → ℝ} {b:κ → ℝ} {c:μ → ℝ} {d d':ℝ}
/-- 线性组合得A.AbsCast S a T b d' -/
theorem mono (h:A.AbsCast S a T b d) (hd:d' ≤ d):A.AbsCast S a T b d' := fun X y hc => by
  obtain ⟨X', y', hX, hy, hc'⟩ := h X y hc
  exact ⟨X', y', hX, by linarith, hc'⟩
/-- 推出A.AbsCast S a V c (d+d') -/
theorem trans (h:A.AbsCast S a T b d) (h':A.AbsCast T b V c d'):A.AbsCast S a V c (d+d') := fun X y hc => by
  obtain ⟨X', y', hX, hy, hc'⟩ := h X y hc
  obtain ⟨X'', y'', hX', hy', hcA⟩ := h' X' y' hc'
  exact ⟨X'', y'', hX.trans hX', by linarith, hcA⟩
/-- 推出A.AbsCast S a T b 0 -/
theorem reindexA (e:ι ≃ κ) (hT:reindexSp e S = T) (hb: ∀ i, b (e i) = a i):A.AbsCast S a T b 0 :=
  fun X y hc => ⟨X, y, le_rfl, (add_zero y).le, hc.reindexA e hT hb⟩
/-- 按定义验证A.AbsCast -/
theorem elimA:A.AbsCast (dirSp (dirSp S T) V) (Sum.elim (Sum.elim a b) c)
    (dirSp S (dirSp T V)) (Sum.elim a (Sum.elim b c)) 0 :=
  reindexA (Equiv.sumAssoc ι κ μ) equiv6 (by rintro ((i | i) | i) <;> rfl)
/-- 按定义验证A.AbsCast -/
theorem elim69:A.AbsCast (dirSp S (dirSp T V)) (Sum.elim a (Sum.elim b c))
    (dirSp (dirSp S T) V) (Sum.elim (Sum.elim a b) c) 0 :=
  reindexA (Equiv.sumAssoc ι κ μ).symm (sE14 equiv6) (by rintro (i | i | i) <;> rfl)
/-- 按定义验证A.AbsCast -/
theorem swap:A.AbsCast (dirSp S (dirSp T V)) (Sum.elim a (Sum.elim b c))
    (dirSp T (dirSp S V)) (Sum.elim b (Sum.elim a c)) 0 :=
  reindexA (toFunElim3 ι κ μ) sInlIffEq (by rintro (i | i | i) <;> rfl)
/-- 按定义验证A.AbsCast -/
theorem left (e:ι ≃ κ) (hT:reindexSp e S = T) (hb: ∀ i, b (e i) = a i) :
    A.AbsCast (dirSp S V) (Sum.elim a c) (dirSp T V) (Sum.elim b c) 0 :=
  reindexA (e.sumCongr (Equiv.refl μ)) (by rw [sumCongrE, hT, equivEqS])
    (by rintro (i | i); exacts [hb i, rfl])
/-- 按定义验证A.AbsCast -/
theorem right (e:ι ≃ κ) (hT:reindexSp e S = T) (hb: ∀ i, b (e i) = a i) :
    A.AbsCast (dirSp V S) (Sum.elim c a) (dirSp V T) (Sum.elim c b) 0 :=
  reindexA ((Equiv.refl μ).sumCongr e) (by rw [sumCongrE, hT, equivEqS])
    (by rintro (i | i); exacts [rfl, hb i])
/-- 构造A.AbsCast所需见证 -/
theorem shift (α:ℝ) {a':ι → ℝ} (hb: ∀ i, a' i = a i+α) :
    A.AbsCast S a S a' (α*FMS.rank S) := fun X y hc => by
  obtain rfl:a' = fun i => a i+α := funext hb
  exact ⟨X, _, le_rfl, le_rfl, hc.shift α⟩
/-- 构造A.AbsCast所需见证 -/
theorem evalNeElim {g:Matrix κ ι ℤ} (hg:Function.Injective g.mulVec)
    (hab: ∀ k i, g k i ≠ 0 → Real.log |(g k i:ℝ)| ≤ a i-b k) :
    A.AbsCast (dirSp (ratIm g S) V) (Sum.elim b c) (dirSp (dirSp S ⊥) V) (Sum.elim (Sum.elim a b) c) (-logCost g) :=
  fun X y hc => by
    obtain ⟨X', y', hX, hy, hc'⟩ := hc.evalNeElim hg hab
    exact ⟨X', y', le_self_add.trans hX, by linarith, hc'⟩
/-- 构造A.AbsCast所需见证 -/
theorem flat (Q:A.M.Sub (ι ⊕ κ)):A.AbsCast (dirSp (flat Q) V) (Sum.elim 0 c) (dirSp Q V) (Sum.elim 0 c) 0 := by
  intro X y hc
  obtain ⟨X₀, h₀⟩ := SubIsEmptyCases.mulGt3 (dirSp (firstProj Q) (⊥ : A.M.Sub Empty)) 0
  have hz:(fun _ => 0:ι ⊕ Empty → ℝ) = Sum.elim (0:ι → ℝ) (0:Empty → ℝ) := Sum.elim_zero_zero.symm
  rw [hz] at h₀
  obtain ⟨X', hX, hc'⟩ := hc.addLeX h₀
  refine ⟨X', _, (le_self_add.trans le_self_add).trans hX, by simp, hc'.reindexA
    ((Equiv.refl _).sumCongr ((Equiv.sumComm _ _).trans (Equiv.sumEmpty μ Empty))) ?_ ?_⟩
  · rw [sumCongrE, equivEqS, sEq, equiv14, equivEqS2]
  · rintro ((i | i) | (i | i))
    exacts [rfl, rfl, i.elim, rfl]
/-- 构造A.AbsCast所需见证 -/
theorem elimA3 (Q:A.M.Sub (ι ⊕ κ)):A.AbsCast (dirSp (firstProj Q) V) (Sum.elim 0 c) (dirSp Q V) (Sum.elim 0 c) 0 := by
  intro X y hc
  obtain ⟨X₀, h₀⟩ := SubIsEmptyCases.mulGt3 (dirSp (AGG.flat Q) (⊥ : A.M.Sub Empty)) 0
  have hz:(fun _ => 0:κ ⊕ Empty → ℝ) = Sum.elim (0:κ → ℝ) (0:Empty → ℝ) := Sum.elim_zero_zero.symm
  rw [hz] at h₀
  obtain ⟨X', hX, hc'⟩ := h₀.addLeX hc
  refine ⟨X', _, le_add_self.trans hX, by simp, hc'.reindexA
    ((Equiv.refl _).sumCongr (Equiv.sumEmpty μ Empty)) ?_ ?_⟩
  · rw [sumCongrE, equivEqS, equivEqS2]
  · rintro ((i | i) | (i | i))
    exacts [rfl, rfl, rfl, i.elim]
end AbsCast
/-- 将A.binEntAux化为和 -/
theorem elimEqAdd2 (U:ι → A.M.Sub Unit) (U':κ → A.M.Sub Unit) (a:ι → ℝ) (a':κ → ℝ) :
    A.binEntAux (Sum.elim U U') (Sum.elim a a') = A.binEntAux U a+A.binEntAux U' a' := by
  simp [binEntAux, Fintype.sum_sum_type]
/-- 核对A.binEntAux的等式 -/
theorem sumEntropyEq (e:κ ≃ ι) (U:ι → A.M.Sub Unit) (a:ι → ℝ) :
    A.binEntAux (U ∘ e) (a ∘ e) = A.binEntAux U a :=
  e.sum_comp fun j => a j*FMS.rank (U j)+Real.binEntropy (FMS.rank (U j))
/-- 化简证A.binEntAux为零 -/
theorem binEqZero2 (a:ι → ℝ):A.binEntAux (fun _ => ⊥) a = 0 := by
  simp [binEntAux, FMS.rank_bot]
/-- 化简得A.binEntAux U a=0 -/
theorem binEqZero [IsEmpty ι] (U:ι → A.M.Sub Unit) (a:ι → ℝ):A.binEntAux U a = 0 := by
  simp [binEntAux]
end AGG
end APF
end
end

/- P.M64225 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace AGG
open AnalyticKronecker
variable {A:AGG} {ι κ μ:Type} [Fintype ι] [Fintype κ] [Fintype μ]
variable (A) in
/-- 要求存在ν满足各项条件 -/
def SubElim (S:A.M.Sub ι) (B:ℝ):Prop :=
  ∃ (ν:Type) (_:Fintype ν) (U:ν → A.M.Sub Unit) (a₀:ν → ℝ), (∀ j, U j ∈ A.stepSubsps) ∧
    ∀ {μ:Type} [Fintype μ] (S':A.M.Sub μ) (a':μ → ℝ),
      A.AbsCast (dirSp S S') (Sum.elim 0 a') (dirSp (BinFm.piSp U) S') (Sum.elim a₀ a') (A.binEntAux U a₀-B)
namespace SubElim
variable {S:A.M.Sub ι} {T:A.M.Sub κ} {B B':ℝ}
/-- 用reindexA推出A.SubElim -/
theorem polyE2 {U:A.M.Sub Unit} (hU:U ∈ A.stepSubsps):A.SubElim U (A.binEntAux (fun _:Unit => U) 0) := by
  refine ⟨Unit, inferInstance, fun _ => U, 0, fun _ => hU, fun S' a' => ?_⟩
  rw [uId, sub_self]
  exact AbsCast.reindexA (Equiv.refl _) equivEqS fun _ => rfl
/-- 改写得A.SubElim S 0 -/
theorem empty [IsEmpty ι] (S:A.M.Sub ι):A.SubElim S 0 := by
  refine ⟨ι, inferInstance, isEmptyElim, 0, isEmptyElim, fun S' a' => ?_⟩
  rw [binEqZero, sub_self, sId2 (BinFm.piSp _) S]
  exact AbsCast.reindexA (Equiv.refl _) equivEqS fun _ => rfl
/-- 由单调性得A.SubElim T B -/
theorem mono22 (h:A.SubElim S B) (hT: ∀ {μ:Type} [Fintype μ] (S':A.M.Sub μ) (a':μ → ℝ),
    A.AbsCast (dirSp T S') (Sum.elim 0 a') (dirSp S S') (Sum.elim 0 a') 0):A.SubElim T B := by
  obtain ⟨ν, _, U, a₀, hU, h⟩ := h
  exact ⟨ν, inferInstance, U, a₀, hU, fun S' a' => ((hT S' a').trans (h S' a')).mono (by simp)⟩
/-- 推出A.SubElim (reindexSp e S) B -/
theorem cardLeFac (h:A.SubElim S B) (e:ι ≃ κ):A.SubElim (reindexSp e S) B :=
  h.mono22 fun _ _ => AbsCast.left e.symm (sE14 rfl) fun _ => rfl
/-- 推出A.SubElim (flat Q) B -/
theorem flat {Q:A.M.Sub (ι ⊕ κ)} (h:A.SubElim Q B):A.SubElim (flat Q) B := h.mono22 fun _ _ => AbsCast.flat Q
/-- 推出A.SubElim (firstProj Q) B -/
theorem elimA3 {Q:A.M.Sub (ι ⊕ κ)} (h:A.SubElim Q B):A.SubElim (firstProj Q) B := h.mono22 fun _ _ => AbsCast.elimA3 Q
/-- 改写得A.SubElim (dirSp S T) (B+B') -/
theorem sub5 (h:A.SubElim S B) (h':A.SubElim T B'):A.SubElim (dirSp S T) (B+B') := by
  obtain ⟨ν, _, U, a, hU, h⟩ := h
  obtain ⟨ν', _, U', a', hU', h'⟩ := h'
  refine ⟨ν' ⊕ ν, inferInstance, Sum.elim U' U, Sum.elim a' a, Sum.forall.2 ⟨hU', hU⟩, fun V c => ?_⟩
  rw [elim5, elimEqAdd2, ← Sum.elim_zero_zero]
  refine ((((AbsCast.elimA.trans (h _ _)).trans AbsCast.swap).trans (h' _ _)).trans AbsCast.elim69).mono ?_
  linarith
/-- 对n归纳传递A.SubElim条件 -/
theorem exMatDiagonal (h:A.SubElim S B) (n:ℕ):A.SubElim (exMatDiagonal n S) (n*B) := by
  induction n with
  | zero => simpa using empty (AGG.exMatDiagonal 0 S)
  | succ n ih =>
    rw [← add242, Nat.cast_succ, add_mul, one_mul, add_comm _ B]
    exact (h.sub5 ih).cardLeFac _
/-- 推出∃B',A.SubElim (ratIm g S) B' -/
theorem evalNe (h:A.SubElim S B) {g:Matrix κ ι ℤ} (hg:Function.Injective g.mulVec): ∃ B', A.SubElim (ratIm g S) B' := by
  obtain ⟨ν, _, U, a, hU, h⟩ := h
  obtain ⟨r, hr⟩ := Finite.exists_le fun p:κ × ι => Real.log |(g p.1 p.2:ℝ)|
  let U':ν ⊕ κ → A.M.Sub Unit := Sum.elim U fun _ => ⊥
  let a':ν ⊕ κ → ℝ := Sum.elim (fun j => a j+r) 0
  let d:ℝ := -logCost g-r*FMS.rank S+(A.binEntAux U a-B)+r*FMS.rank (BinFm.piSp U)
  refine ⟨A.binEntAux U' a'-d, ν ⊕ κ, inferInstance, U', a', Sum.forall.2 ⟨hU, fun _ => A.subMem3⟩,
    fun V c => ?_⟩
  have gate:A.AbsCast (AGG.dirSp (AGG.ratIm g S) V) (Sum.elim 0 c) (AGG.dirSp S (AGG.dirSp ⊥ V))
      (Sum.elim (fun _ => r) (Sum.elim 0 c)) (-logCost g+0) :=
    (AbsCast.evalNeElim hg fun k i _ => by simpa using hr (k, i)).trans AbsCast.elimA
  have down:A.AbsCast (AGG.dirSp S (AGG.dirSp (⊥ : A.M.Sub κ) V)) (Sum.elim (fun _ => r) (Sum.elim 0 c)) _
      (Sum.elim 0 (Sum.elim (fun _ => -r) fun j => c j-r)) _ :=
    AbsCast.shift (-r) (by rintro (i | i | i) <;> simp [sub_eq_add_neg])
  have up:A.AbsCast (AGG.dirSp (BinFm.piSp U) (AGG.dirSp (⊥ : A.M.Sub κ) V))
      (Sum.elim a (Sum.elim (fun _ => -r) fun j => c j-r)) _ (Sum.elim (fun j => a j+r) (Sum.elim 0 c)) _ :=
    AbsCast.shift r (by rintro (i | i | i) <;> simp)
  rw [elim5, subEqBot6]
  refine ((((gate.trans down).trans (h _ _)).trans up).trans AbsCast.elim69).mono (le_of_eq ?_)
  simp only [d, FMS.rank_directSum]
  ring
/-- 线性组合证X对和的封闭性 -/
theorem bound (h:A.SubElim S B) {V:μ → A.M.Sub Unit} (hV: ∀ j, V j ∈ A.stepSubsps) {c:μ → ℝ} {X y}
    (hc:A.SubIsEmptyCases (ι ⊕ μ) (AGG.dirSp S (BinFm.piSp V)) (Sum.elim 0 c) 0 X y) :
    X ≠ ∞ ∧ X.toReal+y-A.binEntAux V c ≤ B := by
  obtain ⟨ν, _, U, a, hU, h⟩ := h
  obtain ⟨X', y', hX, hy, hc'⟩ := h _ _ X y hc
  rw [← elim5] at hc'
  obtain ⟨hX', hle⟩ := hc'.logBd24 (Sum.forall.2 ⟨hU, hV⟩)
  rw [elimEqAdd2] at hle
  have := ENNReal.toReal_mono hX' hX
  exact ⟨ne_top_of_le_ne_top hX' hX, by linarith⟩
/-- 改写证A.globalReal与∞不等 -/
theorem primesRealNe {Q:A.M.Sub (ι ⊕ κ)} (h:A.SubElim Q B):A.globalReal (projLeftMat ι κ) Q ≠ ∞ := by
  obtain ⟨X', h'⟩ := SubIsEmptyCases.mulGt3 (AGG.flat Q) 0
  obtain ⟨X, h₀⟩ := SubIsEmptyCases.mulGt3 (AGG.firstProj Q) 0
  obtain ⟨X'', hX, hc⟩ := h'.primesLeX h₀
  rw [Sum.elim_zero_zero] at hc
  have hc' := hc.reindexA (T := AGG.dirSp Q (BinFm.piSp (isEmptyElim:Empty → A.M.Sub Unit)))
    (b := Sum.elim 0 0) (Equiv.sumEmpty _ Empty).symm (sE14 equivEqS2) (by rintro (i | i) <;> rfl)
  exact ne_top_of_le_ne_top (h.bound isEmptyElim hc').1 ((le_add_self.trans le_self_add).trans hX)
end SubElim
/-- 选取B使A.SubElim S B -/
theorem exPolyEvalNe {S:A.M.Sub ι} (h:A.StepGen S): ∃ B, A.SubElim S B := by
  refine clSub (P := fun ι _ S => ∃ B, A.SubElim S B) ?_ ?_ ?_ ?_ ?_ h
  · exact fun U hU => ⟨_, SubElim.polyE2 hU⟩
  · rintro ι κ _ _ S S' - - ⟨B, h⟩ ⟨B', h'⟩
    exact ⟨_, h.sub5 h'⟩
  · rintro ι κ _ _ e S-⟨B, h⟩
    exact ⟨_, h.cardLeFac e⟩
  · rintro ι κ _ _ g S-hg ⟨B, h⟩
    exact h.evalNe hg
  · rintro ι κ _ _ S-⟨B, h⟩
    exact ⟨⟨_, h.flat⟩, _, h.elimA3⟩
/-- 化简比较A.globalReal的取值 -/
theorem primesRealBd [DecidableEq ι] (t:Matrix κ ι ℤ) (S:A.M.Sub ι) :
    A.globalReal t S ≤ A.globalReal (projLeftMat κ ι) (ratIm (Matrix.fromRows t (1:Matrix ι ι ℤ)) S) := by
  refine tsum_le_tsum fun ℓ => mul_le_mul_right ?_ _
  have split:Matrix.fromCols (0:Matrix ι κ ℤ) (1:Matrix ι ι ℤ) *
      Matrix.fromRows t (1:Matrix ι ι ℤ) = 1 := by
    simp [Matrix.fromCols_mul_fromRows]
  have := localle ℓ (projLeftMat κ ι) (Matrix.fromRows t (1:Matrix ι ι ℤ)) S
  rwa [matEqT, localImInverse ℓ split, add_zero] at this
end AGG
end APF
end
end

/- P.M66127 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace AGG
open AnalyticKronecker
variable (A:AGG) {ι κ μ:Type} [Fintype ι] [Fintype κ] [Fintype μ]
/-- 要求存在n满足有界条件 -/
def SubElim2 (S:A.M.Sub ι) (B:ℝ):Prop :=
  ∃ (n:ℕ) (U:Fin n → A.M.Sub Unit) (a₀:Fin n → ℝ), (∀ j, U j ∈ A.stepSubsps) ∧
    ∀ {μ:Type} [Fintype μ] (S':A.M.Sub μ) (a':μ → ℝ) (X:ℝ≥0∞) (y:ℝ),
      A.SubIsEmptyCases (ι ⊕ μ) (dirSp S S') (Sum.elim 0 a') 0 X y →
      ∃ X' y', X ≤ X' ∧ y-B+A.binEntAux U a₀ ≤ y' ∧
        A.SubIsEmptyCases (Fin n ⊕ μ) (dirSp (BinFm.piSp U) S') (Sum.elim a₀ a') 0 X' y'
/-- 要求存在n满足有界条件 -/
def SubMonomial (S:A.M.Sub ι) (α s:ℝ):Prop :=
  ∃ (n:ℕ) (U:Fin n → A.M.Sub Unit) (a:Fin n → ℝ) (X:ℝ≥0∞) (y:ℝ), (∀ j, U j ∈ A.stepSubsps) ∧
    A.SubIsEmptyCases (ι ⊕ Fin n) (dirSp S (BinFm.piSp U)) (Sum.elim (fun _ => α) a) 0 X y ∧
    (X = ∞ ∨ s ≤ X.toReal+y-A.binEntAux U a)
variable {A}
/-- 推出A.SubElim2 S B↔A.SubElim S B -/
private theorem iffHcFin {S:A.M.Sub ι} {B:ℝ}:A.SubElim2 S B ↔ A.SubElim S B := by
  constructor
  · rintro ⟨n, U, a, hU, h⟩
    refine ⟨Fin n, inferInstance, U, a, hU, fun S' a' X y hc => ?_⟩
    obtain ⟨X', y', hX, hy, hc'⟩ := h S' a' X y hc
    exact ⟨X', y', hX, by linarith, hc'⟩
  · rintro ⟨ν, _, U, a, hU, h⟩
    let e := Fintype.equivFin ν
    refine ⟨_, U ∘ e.symm, a ∘ e.symm, fun j => hU _, fun S' a' X y hc => ?_⟩
    obtain ⟨X', y', hX, hy, hc'⟩ :=
      (h S' a').trans (AbsCast.left (b := a ∘ e.symm) e (sEq2 e U) fun i => by simp) X y hc
    exact ⟨X', y', hX, by rw [sumEntropyEq]; linarith, hc'⟩
/-- 线性组合得A.SubMonomial S α s -/
private theorem equivHc {S:A.M.Sub ι} {α s:ℝ} {U:μ → A.M.Sub Unit} {a:μ → ℝ} {X y}
    (hU: ∀ j, U j ∈ A.stepSubsps) (hc:A.SubIsEmptyCases (ι ⊕ μ) (dirSp S (BinFm.piSp U)) (Sum.elim (fun _ => α) a) 0 X y)
    (hs:X ≠ ∞ → s ≤ X.toReal+y-A.binEntAux U a):A.SubMonomial S α s := by
  let e := Fintype.equivFin μ
  obtain ⟨X', y', hX, hy, hc'⟩ := AbsCast.right (b := a ∘ e.symm) e (sEq2 e U) (fun i => by simp) X y hc
  refine ⟨_, U ∘ e.symm, a ∘ e.symm, X', y', fun j => hU _, hc', or_iff_not_imp_left.2 fun hX' => ?_⟩
  have := hs (ne_top_of_le_ne_top hX' hX)
  have := ENNReal.toReal_mono hX' hX
  rw [sumEntropyEq]
  linarith
/-- 选取B使A.SubElim2 S B -/
theorem exImpSub {S:A.M.Sub ι} (h:A.StepGen S): ∃ B, A.SubElim2 S B :=
  (exPolyEvalNe h).imp fun _ => iffHcFin.2
/-- 算术度数中有s≤n*B -/
theorem SubElim2.le {S:A.M.Sub ι} {B:ℝ} (h:A.SubElim2 S B) (n:ℕ) {s:ℝ}
    (hs:A.SubMonomial (exMatDiagonal n S) 0 s):s ≤ n*B := by
  obtain ⟨m, V, c, X, y, hV, hc, hs⟩ := hs
  obtain ⟨hX, hle⟩ := ((iffHcFin.1 h).exMatDiagonal n).bound hV hc
  exact (hs.resolve_left hX).trans hle
/-- 推出A.globalReal t S≠∞ -/
theorem summRankNe (t:Matrix κ ι ℤ) {S:A.M.Sub ι} (h:A.StepGen S):A.globalReal t S ≠ ∞ := by
  classical
  obtain ⟨B, hB⟩ := exPolyEvalNe (sub16 (matZ ℚ (Matrix.fromRows t (1:Matrix ι ι ℤ))) h)
  exact ne_top_of_le_ne_top hB.primesRealNe (primesRealBd t S)
variable {α s s':ℝ}
/-- 推出A.SubMonomial S α s' -/
theorem SubMonomial.mono {S:A.M.Sub ι} (h:A.SubMonomial S α s) (hs:s' ≤ s):A.SubMonomial S α s' := by
  obtain ⟨n, U, a, X, y, hU, hc, hX⟩ := h
  exact ⟨n, U, a, X, y, hU, hc, hX.imp id fun h => hs.trans h⟩
/-- 改写传递A.SubMonomial条件 -/
theorem SubMonomial.cardLeFac {S:A.M.Sub ι} (h:A.SubMonomial S α s) (e:ι ≃ κ):A.SubMonomial (reindexSp e S) α s := by
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  refine ⟨n, U, a, X, y, hU, hc.reindexA (e.sumCongr (Equiv.refl _)) ?_ (by rintro (i | i) <;> rfl), hs⟩
  rw [sumCongrE, equivEqS]
/-- 构造A.SubMonomial所需见证 -/
theorem SubMonomial.mulGt3 (S:A.M.Sub ι) (α:ℝ):A.SubMonomial S α (α*FMS.rank S) := by
  obtain ⟨X, hc⟩ := SubIsEmptyCases.mulGt3 S α
  refine equivHc (μ := Empty) (U := isEmptyElim) (a := 0) isEmptyElim (hc.reindexA (Equiv.sumEmpty ι Empty).symm
    (sE14 equivEqS2) fun _ => rfl) fun _ => ?_
  rw [binEqZero, sub_zero]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg
/-- 线性组合传递A.SubMonomial条件 -/
theorem SubMonomial.primesLeX {S:A.M.Sub (ι ⊕ κ)} (h':A.SubMonomial (flat S) α s') (h:A.SubMonomial (firstProj S) α s) :
    A.SubMonomial S α (s+s'+(A.globalReal (projLeftMat ι κ) S).toReal) := by
  obtain ⟨n', U', a', X', y', hU', hc', hs'⟩ := h'
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  obtain ⟨X'', hX, hcA⟩ := hc'.addLeX hc
  have hα:Sum.elim (fun _:ι => α) (fun _:κ => α) = fun _ => α := Sum.elim_const_const α
  rw [← elim5, hα] at hcA
  refine equivHc (Sum.forall.2 ⟨hU, hU'⟩) hcA fun hfin => ?_
  obtain ⟨h₁, hFDvd⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top hfin hX)
  obtain ⟨hENNRealAddNeTop, hτ⟩ := ENNReal.add_ne_top.1 h₁
  have hle := ENNReal.toReal_mono hfin hX
  rw [ENNReal.toReal_add h₁ hFDvd, ENNReal.toReal_add hENNRealAddNeTop hτ] at hle
  have := hs.resolve_left hFDvd
  have := hs'.resolve_left hENNRealAddNeTop
  rw [elimEqAdd2]
  linarith
/-- 线性组合传递A.SubMonomial条件 -/
theorem SubMonomial.evalNeElim {g:Matrix κ ι ℤ} (hg:Function.Injective g.mulVec) {S:A.M.Sub ι} {β:ℝ}
    (hab: ∀ k i, g k i ≠ 0 → Real.log |(g k i:ℝ)| ≤ α-β) (h:A.SubMonomial (ratIm g S) β s) :
    A.SubMonomial S α (s+(A.globalReal g S).toReal-logCost g) := by
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  obtain ⟨X', y', hX, hy, hc'⟩ := hc.evalNeElim (a := fun _ => α) hg hab
  have hcA := hc'.reindexA (b := Sum.elim (fun _ => α) (Sum.elim (fun _ => β) a)) _ equiv6
    (by rintro ((i | i) | i) <;> rfl)
  rw [← subEqBot6, ← elim5] at hcA
  refine equivHc (Sum.forall.2 ⟨fun _ => A.subMem3, hU⟩) hcA fun hfin => ?_
  obtain ⟨hFDvd, hτ⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top hfin hX)
  have hle := ENNReal.toReal_mono hfin hX
  rw [ENNReal.toReal_add hFDvd hτ] at hle
  have := hs.resolve_left hFDvd
  rw [elimEqAdd2, binEqZero2]
  linarith
/-- 线性组合传递A.SubMonomial条件 -/
theorem SubMonomial.indepFunGt {S:A.M.Sub ι} {U:μ → A.M.Sub Unit} (hU: ∀ j, U j ∈ A.stepSubsps)
    (h:A.SubMonomial (dirSp S (BinFm.piSp U)) α s):A.SubMonomial S α (s-A.binEntAux U fun _ => α) := by
  obtain ⟨n, V, a, X, y, hV, hc, hs⟩ := h
  have hc' := hc.reindexA (b := Sum.elim (fun _ => α) (Sum.elim (fun _ => α) a)) _ equiv6
    (by rintro ((i | i) | i) <;> rfl)
  rw [← elim5] at hc'
  refine equivHc (Sum.forall.2 ⟨hU, hV⟩) hc' fun hfin => ?_
  have := hs.resolve_left hfin
  rw [elimEqAdd2]
  linarith
end AGG
end APF
end
end

/- P.M76861 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace AGG
namespace FinOver
variable {A:AGG} {ι κ μ ν:Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
/-- 将t代入Matrix.blockDiagonal -/
abbrev mat514 (n:ℕ) (t:Matrix κ ι ℤ):Matrix (κ × Fin n) (ι × Fin n) ℤ := Matrix.blockDiagonal fun _ => t
omit [Fintype κ] in
/-- 化简核对arAct的等式 -/
theorem arAct124 (n:ℕ) (t:Matrix κ ι ℤ) (x:ι × Fin n → A.M.W) (k:κ) (j:Fin n) :
    arAct A.M.W (matZ ℚ (mat514 n t)) x (k, j) = arAct A.M.W (matZ ℚ t) (fun i => x (i, j)) k := by
  simp [arEqSum, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, apply_ite (Int.cast (R := ℚ))]
/-- 逐点证ratIm与exMatDiagonal换序 -/
theorem evalNe16 (n:ℕ) (t:Matrix κ ι ℤ) (S:A.M.Sub ι):ratIm (mat514 n t) (exMatDiagonal n S) = exMatDiagonal n (ratIm t S) :=
  sId6 fun x => by
    simp only [specIffTop, smsIff]
    constructor
    · rintro ⟨y, hy, rfl⟩ j
      exact ⟨_, hy j, funext fun k => (arAct124 n t y k j).symm⟩
    · intro h
      choose y hy hx using h
      refine ⟨fun p => y p.2 p.1, hy, funext fun ⟨k, j⟩ => ?_⟩
      rw [arAct124]
      exact congrFun (hx j) k
omit [Fintype κ] in
/-- 逐点证mulVec为单射 -/
theorem injMat28 (n:ℕ) {t:Matrix κ ι ℤ} (ht:Function.Injective t.mulVec) :
    Function.Injective (mat514 n t).mulVec := by
  intro x y h
  ext ⟨i, j⟩
  refine congrFun (ht (a₁ := fun i => x (i, j)) (a₂ := fun i => y (i, j)) (funext fun k => ?_)) i
  simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply] using congrFun h (k, j)
omit [Fintype ι] [Fintype κ] in
/-- 反证时用r控制对数 -/
theorem logLeR (n:ℕ) {t:Matrix κ ι ℤ} {r:ℝ} (ht: ∀ k i, t k i ≠ 0 → Real.log |(t k i:ℝ)| ≤ r) (p q)
    (h:mat514 n t p q ≠ 0):Real.log |(mat514 n t p q:ℝ)| ≤ r := by
  simp only [Matrix.blockDiagonal_apply] at h ⊢
  split_ifs at h ⊢
  · exact ht _ _ h
  · exact absurd rfl h
/-- 将logCost值化为n*logCost t -/
theorem logUniv4 (n:ℕ) (t:Matrix κ ι ℤ):logCost (mat514 n t) = n*logCost t := by
  classical
  have h (k:κ) (j:Fin n):(Finset.univ.filter fun p => mat514 n t (k, j) p ≠ 0).card =
      (Finset.univ.filter fun i => t k i ≠ 0).card := by
    symm
    refine Finset.card_bij (fun i _ => (i, j)) ?_ ?_ ?_
    · simp [Matrix.blockDiagonal_apply]
    · simp
    · rintro ⟨i, j'⟩
      simp +contextual [Matrix.blockDiagonal_apply]
  unfold logCost
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_congr rfl fun j _ => by rw [Finset.filter_congr_decidable, h k j]]
  simp
/-- 化简核对A.globalReal的等式 -/
theorem primesReal4 {ι' κ':Type} [Fintype ι'] [Fintype κ'] (e:ι ≃ ι') (f:κ ≃ κ') {t:Matrix κ ι ℤ}
    {t':Matrix κ' ι' ℤ} (h: ∀ k i, t' (f k) (e i) = t k i) (S:A.M.Sub ι) :
    A.globalReal t' (reindexSp e S) = A.globalReal t S := by
  have:t' = t.submatrix f.symm e.symm := by
    ext k i
    simp [← h]
  simp only [this, globalReal, submatId4]
/-- 将A.globalReal化为和 -/
theorem primesReal3 (t:Matrix κ ι ℤ) (t':Matrix ν μ ℤ) (S:A.M.Sub ι) (S':A.M.Sub μ) :
    A.globalReal (Matrix.fromBlocks t 0 0 t') (dirSp S S') = A.globalReal t S+A.globalReal t' S' := by
  simp only [globalReal, localDiagonal, mul_add, tsum_add]
/-- 归纳，将A.globalReal化为积 -/
theorem primesReal6 (n:ℕ) (t:Matrix κ ι ℤ) (S:A.M.Sub ι) :
    A.globalReal (mat514 n t) (exMatDiagonal n S) = n*A.globalReal t S := by
  induction n with
  | zero =>
    have h (ℓ:Nat.Primes):A.localReal ℓ (mat514 0 t) (exMatDiagonal 0 S) = 0 :=
      localImInverse ℓ (s := 0) (Subsingleton.elim _ _) _
    simp [globalReal, h]
  | succ n ih =>
    have h := primesReal4 (toFunElim2 ι n) (toFunElim2 κ n) (t := Matrix.fromBlocks t 0 0 (mat514 n t))
      (t' := mat514 (n+1) t) ?_ (dirSp S (exMatDiagonal n S))
    · rw [sms27 fun _ => S, primesReal3, ih] at h
      rw [h]
      push_cast
      ring
    · rintro (k | ⟨k, j⟩) (i | ⟨i, j'⟩) <;>
        simp [toFunElim2, Matrix.blockDiagonal_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
/-- 推出A.StepGen (exMatDiagonal n S) -/
theorem blockApply2 (n:ℕ) {S:A.M.Sub ι} (h:A.StepGen S):A.StepGen (exMatDiagonal n S) := smsSub3 fun _ => h
/-- 按定义得A.SubMonomial S' α s -/
theorem depSR.ssrDep10 {S:A.M.Sub ι} {S':A.M.Sub κ} (h:depSR S S') {α s:ℝ} (hs:A.SubMonomial S α s) :
    A.SubMonomial S' α s := by
  obtain ⟨e, rfl⟩ := h
  exact hs.cardLeFac e
/-- 化简传递A.SubMonomial条件 -/
theorem logUniv_4 {g:Matrix κ ι ℤ} (hg:Function.Injective g.mulVec) {S:A.M.Sub ι} (hS:A.StepGen S) {r:ℝ}
    (hr: ∀ k i, g k i ≠ 0 → Real.log |(g k i:ℝ)| ≤ r) (n:ℕ) {α s:ℝ}
    (h:A.SubMonomial (exMatDiagonal n (ratIm g S)) (α-r) s) :
    A.SubMonomial (exMatDiagonal n S) α (s+n*A.globalDefect g S-n*logCost g) := by
  rw [← evalNe16] at h
  have := SubMonomial.evalNeElim (α := α) (injMat28 n hg) (fun p q hpq => (logLeR n hr p q hpq).trans (by simp)) h
  rwa [primesReal6, logUniv4, ENNReal.toReal_mul, ENNReal.toReal_natCast, ← primesReal (summRankNe g hS)] at this
/-- 由reindexSp构造sub166 -/
def sub166 (n:ℕ) (S:A.M.Sub (ι ⊕ κ)):A.M.Sub (ι × Fin n ⊕ κ × Fin n) :=
  reindexSp (Equiv.sumProdDistrib ι κ (Fin n)) (exMatDiagonal n S)
/-- 构造depSR所需见证 -/
theorem ssrDep12 (n:ℕ) (S:A.M.Sub (ι ⊕ κ)):depSR (exMatDiagonal n S) (sub166 n S) := ⟨_, rfl⟩
/-- 推出A.StepGen (sub166 n S) -/
theorem blockApply (n:ℕ) {S:A.M.Sub (ι ⊕ κ)} (h:A.StepGen S):A.StepGen (sub166 n S) :=
  sub16 _ (blockApply2 n h)
/-- 用量化式刻画Sum.elim -/
theorem elimIff8 (n:ℕ) (S:A.M.Sub (ι ⊕ κ)) (x:ι × Fin n → A.M.W) (z:κ × Fin n → A.M.W) :
    Sum.elim x z ∈ (sub166 n S).1 ↔ ∀ j, Sum.elim (fun i => x (i, j)) (fun k => z (k, j)) ∈ S.1 := by
  rw [sub166, iffSub, smsIff]
  refine forall_congr' fun j => iff_of_eq ?_
  congr 1
  ext (i | k) <;> rfl
/-- 把flat化为exMatDiagonal -/
theorem flatE6 (n:ℕ) (S:A.M.Sub (ι ⊕ κ)):flat (sub166 n S) = exMatDiagonal n (flat S) :=
  sId6 fun x => by simp only [flatIffElim, elimIff8, smsIff]
/-- 把firstProj化为exMatDiagonal -/
theorem elim29 (n:ℕ) (S:A.M.Sub (ι ⊕ κ)):firstProj (sub166 n S) = exMatDiagonal n (firstProj S) :=
  sId6 fun x => by
    simp only [castIffElim, elimIff8, smsIff]
    constructor
    · rintro ⟨z, hz⟩ j
      exact ⟨_, hz j⟩
    · intro h
      choose z hz using h
      exact ⟨fun p => z p.2 p.1, hz⟩
/-- 分类，将A.globalDefect化为积 -/
theorem matE360 (n:ℕ) {S:A.M.Sub (ι ⊕ κ)} (h:A.StepGen S) :
    A.globalDefect (projLeftMat _ _) (sub166 n S) = n*A.globalDefect (projLeftMat ι κ) S := by
  rw [primesReal (summRankNe _ (blockApply n h)), primesReal (summRankNe _ h), sub166,
    primesReal4 _ (.refl _) (t := mat514 n (projLeftMat ι κ)), primesReal6, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rintro ⟨k, j⟩ ⟨i | i, j'⟩
  · by_cases hj:j' = j <;> by_cases hi:i = k <;> simp [projLeftMat, Matrix.blockDiagonal_apply, hi, hj, Ne.symm]
  · simp [projLeftMat, Matrix.blockDiagonal_apply]
end FinOver
end AGG
end APF
end
end

/- P.M68111 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.WordComm
open AGG
variable {A:AGG} {ι κ μ ι' κ':Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']
section Action
variable {R W:Type} [CommRing R] [AddCommGroup W] [Module R W]
omit [Fintype κ] in
/-- 推出arAct W t x k=∑i,t k i•x i -/
theorem arEqSum (t:Matrix κ ι R) (x:ι → W) (k:κ):arAct W t x k = ∑ i, t k i • x i := rfl
omit [Fintype μ] in
/-- 用外延性核对arAct的等式 -/
theorem arActE (s:Matrix μ κ R) (t:Matrix κ ι R) (x:ι → W):arAct W (s*t) x = arAct W s (arAct W t x) := by
  ext m
  simp only [arEqSum, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm
omit [Fintype κ] in
/-- 将arAct值化为x∘e.symm -/
theorem arAct15 (e:ι ≃ κ) (x:ι → W):arAct W (reindexMat R e) x = x ∘ e.symm := by
  ext k
  rw [arEqSum, Finset.sum_eq_single (e.symm k)]
  · simp [reindexMat]
  · intro i _ hi
    have:e i ≠ k := fun h => hi (by rw [← h, e.symm_apply_apply])
    simp [reindexMat, this]
  · simp
omit [Fintype κ] [Fintype κ'] in
/-- 用外延性，把arAct化为Sum.elim -/
theorem arEqElim2 (t:Matrix κ ι R) (t':Matrix κ' ι' R) (x:ι ⊕ ι' → W) :
    arAct W (Matrix.fromBlocks t 0 0 t') x = Sum.elim (arAct W t (x ∘ .inl)) (arAct W t' (x ∘ .inr)) := by
  ext (k | k) <;> simp [arEqSum]
/-- 将arAct值化为x∘.inl -/
theorem arEqInl (x:ι ⊕ κ → W):arAct W (matZ R (projLeftMat ι κ)) x = x ∘ .inl := by
  ext i
  rw [arEqSum, Finset.sum_eq_single (.inl i)]
  · simp [projLeftMat]
  · intro j _ hj
    simp [projLeftMat, hj]
  · simp
omit [Fintype ι] in
/-- 用外延性，把arAct化为Sum.elim -/
theorem arHom (x:κ → W):arAct W (matZ R (inclRightMat ι κ)) x = Sum.elim (fun _ => 0) x := by
  ext (i | k)
  · simp [arEqSum, inclRightMat]
  · rw [arEqSum, Finset.sum_eq_single k]
    · simp [inclRightMat]
    · intro j _ hj
      simp [inclRightMat, hj.symm]
    · simp
end Action
omit [Fintype ι] in
/-- 用外延性得S=S' -/
theorem sId6 {S S':A.M.Sub ι} (h: ∀ x, x ∈ S.1 ↔ x ∈ S'.1):S = S' := Subtype.ext (Submodule.ext h)
/-- 用存在性刻画y -/
theorem specIffTop {t:Matrix κ ι ℚ} {S:A.M.Sub ι} {y} :
    y ∈ (S.map t).1 ↔ ∃ x ∈ S.1, arAct A.M.W t x = y := Submodule.mem_map
/-- 属于(reindexSp e S).1的判据 -/
theorem iffSub {e:ι ≃ κ} {S:A.M.Sub ι} {y}:y ∈ (reindexSp e S).1 ↔ y ∘ e ∈ S.1 := by
  rw [specIffTop]
  refine ⟨?_, fun h => ⟨_, h, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    rw [arAct15]
    convert hx using 1
    ext i; simp
  · rw [arAct15]
    ext k; simp
/-- 用复合刻画y∈(dirSp S S').1 -/
theorem inlIff {S:A.M.Sub ι} {S':A.M.Sub κ} {y} :
    y ∈ (dirSp S S').1 ↔ y ∘ .inl ∈ S.1 ∧ y ∘ .inr ∈ S'.1 := Iff.rfl
/-- 改写证属于(flat S).1的判据 -/
theorem flatIffElim {S:A.M.Sub (ι ⊕ κ)} {y}:y ∈ (flat S).1 ↔ Sum.elim (fun _ => 0) y ∈ S.1 := by
  rw [← arHom (R := ℚ)]; rfl
/-- 用存在性刻画y -/
theorem castIffElim {S:A.M.Sub (ι ⊕ κ)} {y}:y ∈ (firstProj S).1 ↔ ∃ z, Sum.elim y z ∈ S.1 := by
  rw [specIffTop]
  refine ⟨?_, fun ⟨z, h⟩ => ⟨_, h, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x ∘ .inr, ?_⟩
    rwa [arEqInl, Sum.elim_comp_inl_inr]
  · rw [arEqInl]; rfl
omit [Fintype κ] in
/-- 改写证y的等价判据 -/
theorem iffInf [Finite κ] {S:κ → A.M.Sub ι} {y}:y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  refine ⟨fun h j => (iInf_le S j:(⨅ j, S j) ≤ S j) h, fun h => ?_⟩
  have := Fintype.ofFinite κ
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction (p := fun T:A.M.Sub ι => y ∈ T.1) trivial (fun _ h _ h' => ⟨h, h'⟩) fun j _ => h j
/-- 属于(BinFm.piSp U).1的判据 -/
theorem iffEquiv {U:ι → A.M.Sub Unit} {y}:y ∈ (BinFm.piSp U).1 ↔ ∀ j, (fun _ => y j) ∈ (U j).1 := by
  rw [BinFm.piSp, iffInf]
  refine forall_congr' fun j => ?_
  have:arAct A.M.W (fun (_:Unit) i => open Classical in if i = j then (1:ℚ) else 0) y = fun _ => y j := by
    funext u
    refine (arEqSum _ y u).trans ?_
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  rw [← this]; rfl
/-- 推出reindexSp (.refl ι) S=S -/
theorem equivEqS (S:A.M.Sub ι):reindexSp (.refl ι) S = S := sId6 fun _ => iffSub
/-- 化简核对reindexSp的等式 -/
theorem sEq (e:ι ≃ κ) (f:κ ≃ μ) (S:A.M.Sub ι):reindexSp f (reindexSp e S) = reindexSp (e.trans f) S :=
  sId6 fun _ => by simp only [iffSub]; rfl
/-- 化简证reindexSp与dirSp换序 -/
theorem sumCongrE (e:ι ≃ ι') (f:κ ≃ κ') (S:A.M.Sub ι) (S':A.M.Sub κ) :
    reindexSp (e.sumCongr f) (dirSp S S') = dirSp (reindexSp e S) (reindexSp f S') :=
  sId6 fun _ => by simp only [iffSub, inlIff]; rfl
/-- 将reindexSp值化为dirSp S' S -/
theorem sumCommE (S:A.M.Sub ι) (S':A.M.Sub κ):reindexSp (.sumComm ι κ) (dirSp S S') = dirSp S' S :=
  sId6 fun _ => by simp only [iffSub, inlIff]; exact and_comm
/-- 把reindexSp化为dirSp -/
theorem sumEqS (S:A.M.Sub ι) (S':A.M.Sub κ) (S'':A.M.Sub μ) :
    reindexSp (.sumAssoc ι κ μ) (dirSp (dirSp S S') S'') = dirSp S (dirSp S' S'') :=
  sId6 fun _ => by simp only [iffSub, inlIff]; exact and_assoc
/-- 将reindexSp值化为S' -/
theorem emptySumE [IsEmpty ι] (S:A.M.Sub ι) (S':A.M.Sub κ):reindexSp (.emptySum ι κ) (dirSp S S') = S' :=
  sId6 fun y => by
    simp only [iffSub, inlIff]
    refine and_iff_right_of_imp fun _ => ?_
    convert S.1.zero_mem using 1
/-- 将piSp值化为U -/
theorem uId (U:A.M.Sub Unit):BinFm.piSp (fun _:Unit => U) = U :=
  sId6 fun y => by rw [iffEquiv]; exact ⟨fun h => h (), fun h _ => h⟩
/-- 按定义，把BinFm.piSp化为dirSp -/
theorem elim5 (U:ι → A.M.Sub Unit) (U':κ → A.M.Sub Unit) :
    BinFm.piSp (Sum.elim U U') = dirSp (BinFm.piSp U) (BinFm.piSp U') :=
  sId6 fun y => by simp only [iffEquiv, inlIff, Sum.forall]; rfl
/-- 化简核对ratIm的等式 -/
theorem evalNeE (s:Matrix μ κ ℤ) (t:Matrix κ ι ℤ) (S:A.M.Sub ι):ratIm (s*t) S = ratIm s (ratIm t S) := by
  have h:matZ ℚ (s*t) = matZ ℚ s*matZ ℚ t := Matrix.map_mul (f := Int.castRingHom ℚ)
  refine sId6 fun y => ?_
  simp only [specIffTop, h, arActE]
  exact ⟨fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, e⟩, fun ⟨_, ⟨x, hx, e⟩, e'⟩ => ⟨x, hx, e ▸ e'⟩⟩
/-- 用外延性，将ratIm值化为S -/
theorem evalNeEqS [DecidableEq ι] (S:A.M.Sub ι):ratIm (1:Matrix ι ι ℤ) S = S := by
  have h (x:ι → A.M.W):arAct A.M.W (matZ ℚ (1:Matrix ι ι ℤ)) x = x := by
    ext i; simp []
  exact sId6 fun y => by simp only [specIffTop, h, exists_eq_right]
/-- q•t换成t不改变ratIm -/
theorem evalNe8 {q:ℤ} (hq:q ≠ 0) (t:Matrix κ ι ℤ) (S:A.M.Sub ι):ratIm (q • t) S = ratIm t S := by
  have h (x:ι → A.M.W):arAct A.M.W (matZ ℚ (q • t)) x = arAct A.M.W (matZ ℚ t) ((q:ℚ) • x) := by
    ext k; simp [arEqSum, smul_smul, mul_comm]
  have hq':(q:ℚ) ≠ 0 := by exact_mod_cast hq
  refine sId6 fun y => ?_
  simp only [specIffTop, h]
  refine ⟨fun ⟨x, hx, e⟩ => ⟨_, S.1.smul_mem _ hx, e⟩, fun ⟨x, hx, e⟩ => ⟨_, S.1.smul_mem (q:ℚ)⁻¹ hx, ?_⟩⟩
  rwa [smul_inv_smul₀ hq']
/-- 把ratIm化为reindexSp -/
theorem evalNe7 (t:Matrix κ ι ℤ) (f:κ ≃ κ') (S:A.M.Sub ι) :
    ratIm (t.submatrix f.symm id) S = reindexSp f (ratIm t S) := by
  refine sId6 fun y => ?_
  rw [iffSub, specIffTop, specIffTop]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  change arAct A.M.W (matZ ℚ t) x ∘ f.symm = y ↔ _
  rw [Equiv.comp_symm_eq]
/-- 化简证ratIm与dirSp换序 -/
theorem evalNe5 (t:Matrix κ ι ℤ) (t':Matrix κ' ι' ℤ) (S:A.M.Sub ι) (S':A.M.Sub ι') :
    ratIm (Matrix.fromBlocks t 0 0 t') (dirSp S S') = dirSp (ratIm t S) (ratIm t' S') := by
  have h:matZ ℚ (Matrix.fromBlocks t 0 0 t') = Matrix.fromBlocks (matZ ℚ t) 0 0 (matZ ℚ t') := by
    simp [Matrix.fromBlocks_map]
  refine sId6 fun y => ?_
  simp only [specIffTop, inlIff, h, arEqElim2]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨h₁, h₂⟩, rfl⟩
    exact ⟨⟨_, h₁, rfl⟩, _, h₂, rfl⟩
  · rintro ⟨⟨x, hx, e⟩, x', hx', e'⟩
    refine ⟨Sum.elim x x', ⟨hx, hx'⟩, ?_⟩
    rw [Sum.elim_comp_inl, Sum.elim_comp_inr, e, e', Sum.elim_comp_inl_inr]
/-- 化简证firstProj与dirSp换序 -/
theorem elim30 (X:A.M.Sub (ι ⊕ κ)) (Y:A.M.Sub (ι' ⊕ κ')) :
    firstProj (reindexSp (.sumSumSumComm ι κ ι' κ') (dirSp X Y)) = dirSp (firstProj X) (firstProj Y) := by
  refine sId6 fun y => ?_
  simp only [castIffElim, iffSub, inlIff]
  have e₁ (z:κ ⊕ κ' → A.M.W):(Sum.elim y z ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inl =
      Sum.elim (y ∘ .inl) (z ∘ .inl) := by ext (i | i) <;> rfl
  have e₂ (z:κ ⊕ κ' → A.M.W):(Sum.elim y z ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inr =
      Sum.elim (y ∘ .inr) (z ∘ .inr) := by ext (i | i) <;> rfl
  simp only [e₁, e₂]
  exact ⟨fun ⟨z, h, h'⟩ => ⟨⟨_, h⟩, _, h'⟩, fun ⟨⟨z, h⟩, z', h'⟩ => ⟨Sum.elim z z', h, h'⟩⟩
/-- 用外延性证flat与dirSp换序 -/
theorem flatE7 (X:A.M.Sub (ι ⊕ κ)) (Y:A.M.Sub (ι' ⊕ κ')) :
    flat (reindexSp (.sumSumSumComm ι κ ι' κ') (dirSp X Y)) = dirSp (flat X) (flat Y) := by
  refine sId6 fun y => ?_
  simp only [flatIffElim, iffSub, inlIff]
  have e₁:(Sum.elim (fun _ => 0) y ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inl =
      Sum.elim (fun _ => 0) (y ∘ .inl) := by ext (i | i) <;> rfl
  have e₂:(Sum.elim (fun _ => 0) y ∘ Equiv.sumSumSumComm ι κ ι' κ') ∘ .inr =
      Sum.elim (fun _ => 0) (y ∘ .inr) := by ext (i | i) <;> rfl
  rw [e₁, e₂]
/-- 按定义，将dirSp化为交 -/
theorem comapSm81 (S:A.M.Sub ι) (S':A.M.Sub κ):dirSp S S' =
    S.comap (matZ ℚ (projLeftMat ι κ)) ⊓ S'.comap (matZ ℚ (projLeftMat κ ι)*reindexMat ℚ (.sumComm ι κ)) := by
  refine sId6 fun y => ?_
  change _ ↔ arAct A.M.W _ y ∈ S.1 ∧ arAct A.M.W _ y ∈ S'.1
  rw [arActE, arAct15, arEqInl, arEqInl]
  rfl
/-- 改写证app与dirSp换序 -/
theorem app23 (φ:A.M.toSMS.Hom A.M.toSMS) (S:A.M.Sub ι) (S':A.M.Sub κ) :
    φ.app (ι ⊕ κ) (dirSp S S') = dirSp (φ.app ι S) (φ.app κ S') := by
  rw [comapSm81, comapSm81, map_inf, φ.app_comap, φ.app_comap]
/-- 改写得0≤A.globalDefect t S -/
theorem valNonneg29 (t:Matrix κ ι ℤ) {S:A.M.Sub ι} (h:A.StepGen S):0 ≤ A.globalDefect t S := by
  rw [primesReal (summRankNe t h)]; exact ENNReal.toReal_nonneg
/-- 化简证作用保持globalDefect -/
theorem actE3 (g:renamingGroup MAI) (t:Matrix κ ι ℤ) (S:A.M.Sub ι):A.globalDefect t ((A.act.hom g).app ι S) = A.globalDefect t S := by
  simp only [globalDefect, toRealE, act5]
/-- 化简核对A.globalDefect的等式 -/
theorem submatId10 (e:ι ≃ ι') (f:κ ≃ κ') (t:Matrix κ ι ℤ) (S:A.M.Sub ι) :
    A.globalDefect (t.submatrix f.symm e.symm) (reindexSp e S) = A.globalDefect t S := by
  simp only [globalDefect, toRealE, submatId4]
/-- 将A.globalDefect化为和 -/
theorem matEqAdd11 (t:Matrix κ ι ℤ) (t':Matrix κ' ι' ℤ) {S:A.M.Sub ι} {S':A.M.Sub ι'} (h:A.StepGen S)
    (h':A.StepGen S'):A.globalDefect (Matrix.fromBlocks t 0 0 t') (dirSp S S') = A.globalDefect t S+A.globalDefect t' S' := by
  rw [primesReal (summRankNe _ (smsSubmodules h h')), primesReal (summRankNe _ h), primesReal (summRankNe _ h'),
    ← ENNReal.toReal_add (summRankNe _ h) (summRankNe _ h')]
  simp only [globalReal, localDiagonal, mul_add, tsum_add]
/-- 用和控制A.globalDefect -/
theorem mulLeEvalNe2 (s:Matrix μ κ ℤ) (t:Matrix κ ι ℤ) {S:A.M.Sub ι} (h:A.StepGen S) :
    A.globalDefect (s*t) S ≤ A.globalDefect s (ratIm t S)+A.globalDefect t S := by
  have h':A.StepGen (ratIm t S) := sub16 _ h
  rw [primesReal (summRankNe _ h), primesReal (summRankNe _ h), primesReal (summRankNe _ h'),
    ← ENNReal.toReal_add (summRankNe _ h') (summRankNe _ h)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨summRankNe _ h', summRankNe _ h⟩) ?_
  simp only [globalReal, ← tsum_add, ← mul_add]
  exact tsum_le_tsum fun ℓ => by gcongr; exact localle ℓ s t S
/-- 推出FMS.rank (ratIm t S)=FMS.rank S -/
theorem evalNeId2 {t:Matrix κ ι ℤ} (ht:Function.Injective t.mulVec) (S:A.M.Sub ι) :
    FMS.rank (ratIm t S) = FMS.rank S := by
  classical
  have le {ι κ:Type} [Fintype ι] [Fintype κ] (t:Matrix κ ι ℤ) (S:A.M.Sub ι) :
      FMS.rank (ratIm t S) ≤ FMS.rank S := by
    rw [FMS.rankMapKer (matZ ℚ t) S]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  have hdetAux:(t.conjTranspose*t).det ≠ 0 := fun h => by
    obtain ⟨v, hvAux, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    rw [Matrix.conjTranspose_mul_self_mulVec_eq_zero] at h0
    exact hvAux (ht (h0.trans (Matrix.mulVec_zero t).symm))
  have hS:ratIm ((t.conjTranspose*t).adjugate*t.conjTranspose) (ratIm t S) = S := by
    rw [← evalNeE, Matrix.mul_assoc, Matrix.adjugate_mul, evalNe8 hdetAux, evalNeEqS]
  have h := le ((t.conjTranspose*t).adjugate*t.conjTranspose) (ratIm t S)
  rw [hS] at h
  exact (le t S).antisymm h
/-- 将A.globalDefect化为和 -/
theorem evalNeId3 {q:ℕ} (hq:1 ≤ q) {t:Matrix κ ι ℤ} (ht:Function.Injective t.mulVec) {S:A.M.Sub ι}
    (h:A.StepGen S):A.globalDefect ((q:ℤ) • t) S = A.globalDefect t S+FMS.rank S*Real.log q := by
  have hq':(q:ℤ) ≠ 0 := by omega
  have h0:0 ≤ FMS.rank S*Real.log q :=
    mul_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by exact_mod_cast hq))
  rw [primesReal (summRankNe _ h), primesReal (summRankNe _ h), primesReal2 hq', evalNeId2 ht,
    ENNReal.toReal_add (summRankNe _ h) ENNReal.ofReal_ne_top, Int.cast_natCast, Nat.abs_cast,
    ENNReal.toReal_ofReal h0]
end APF.WordComm
end
end

/- P.M26188 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace AGG
namespace FinOver
variable {A:AGG} {ι κ μ ν:Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {α s s':ℝ}
/-- 用and_iff_right推出A.SubMonomial -/
theorem flatSE {S:A.M.Sub ι} {T:A.M.Sub κ} (hS:A.SubMonomial S α s) (hT:A.SubMonomial T α s') :
    A.SubMonomial (dirSp S T) α (s+s') := by
  have h1:flat (dirSp S T) = T := sId6 fun x => by
    rw [flatIffElim, inlIff]
    exact and_iff_right S.1.zero_mem
  have h2:firstProj (dirSp S T) = S := sId6 fun x => by
    simp only [castIffElim, inlIff]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨0, h, T.1.zero_mem⟩⟩
  exact (SubMonomial.primesLeX (h1.symm ▸ hT) (h2.symm ▸ hS)).mono (le_add_of_nonneg_right ENNReal.toReal_nonneg)
/-- 由reindexSp构造sub146 -/
def sub146 (X:A.M.Sub (ι ⊕ κ)) (Y:A.M.Sub μ) (Z:A.M.Sub ν):A.M.Sub ((ι ⊕ μ) ⊕ (κ ⊕ ν)) :=
  reindexSp (Equiv.sumSumSumComm ι κ μ ν) (dirSp X (dirSp Y Z))
/-- 属于(sub146 X Y Z).1的判据 -/
theorem elimIff10 (X:A.M.Sub (ι ⊕ κ)) (Y:A.M.Sub μ) (Z:A.M.Sub ν) (x:ι ⊕ μ → A.M.W)
    (z:κ ⊕ ν → A.M.W):Sum.elim x z ∈ (sub146 X Y Z).1 ↔
      Sum.elim (fun i => x (.inl i)) (fun k => z (.inl k)) ∈ X.1 ∧ (fun m => x (.inr m)) ∈ Y.1 ∧
        (fun n => z (.inr n)) ∈ Z.1 := by
  rw [sub146, iffSub, inlIff, inlIff]
  refine and_congr (iff_of_eq ?_) Iff.rfl
  congr 1
  ext (i | k) <;> rfl
/-- 按定义，把flat化为dirSp -/
theorem flat17 (X:A.M.Sub (ι ⊕ κ)) (Y:A.M.Sub μ) (Z:A.M.Sub ν) :
    flat (sub146 X Y Z) = dirSp (flat X) Z :=
  sId6 fun x => by
    rw [flatIffElim, elimIff10, inlIff, flatIffElim]
    exact and_congr Iff.rfl (and_iff_right Y.1.zero_mem)
/-- 把firstProj化为dirSp -/
theorem elim53 (X:A.M.Sub (ι ⊕ κ)) (Y:A.M.Sub μ) (Z:A.M.Sub ν) :
    firstProj (sub146 X Y Z) = dirSp (firstProj X) Y :=
  sId6 fun x => by
    simp only [castIffElim, elimIff10, inlIff]
    exact ⟨fun ⟨z, h, h', _⟩ => ⟨⟨_, h⟩, h'⟩, fun ⟨⟨z, h⟩, h'⟩ => ⟨Sum.elim z 0, h, h', Z.1.zero_mem⟩⟩
/-- 分类比较A.globalReal的取值 -/
theorem reflMatLe (X:A.M.Sub (ι ⊕ κ)) (Y:A.M.Sub μ) (Z:A.M.Sub ν) :
    A.globalReal (projLeftMat ι κ) X ≤ A.globalReal (projLeftMat _ _) (sub146 X Y Z) := by
  rw [sub146, primesReal4 _ (.refl _) (t := Matrix.fromBlocks (projLeftMat ι κ) 0 0 (projLeftMat μ ν)), primesReal3]
  · exact le_self_add
  · rintro (k | k) ((i | i) | (i | i))
    case h.inl.inl.inl => by_cases hi:i = k <;> simp [projLeftMat, Equiv.sumSumSumComm, hi]
    case h.inr.inr.inl => by_cases hi:i = k <;> simp [projLeftMat, Equiv.sumSumSumComm, hi]
    all_goals simp [projLeftMat]
/-- 用summRankNe推出A.SubMonomial -/
theorem flatHopen {X:A.M.Sub (ι ⊕ κ)} {Y:A.M.Sub μ} {Z:A.M.Sub ν} (hX:A.StepGen X) (hY:A.StepGen Y)
    (hZImpl:A.StepGen Z) (hopen:A.SubMonomial (dirSp (flat X) Z) α s') (elim172:A.SubMonomial (dirSp (firstProj X) Y) α s) :
    A.SubMonomial (dirSp X (dirSp Y Z)) α (s+s'+A.globalDefect (projLeftMat ι κ) X) := by
  rw [← flat17 X Y Z] at hopen
  rw [← elim53 X Y Z] at elim172
  have hw:A.StepGen (sub146 X Y Z) := sub16 _ (smsSubmodules hX (smsSubmodules hY hZImpl))
  refine (depSR.symm ⟨_, rfl⟩).ssrDep10 ((hopen.primesLeX elim172).mono ?_)
  rw [primesReal (summRankNe _ hX)]
  gcongr
  · exact summRankNe _ hw
  · exact reflMatLe X Y Z
/-- 对q归纳传递A.SubMonomial条件 -/
theorem elim93 {X:A.M.Sub (ι ⊕ κ)} (hX:A.StepGen X) (hmid:A.SubMonomial (dirSp (flat X) (firstProj X)) α s)
    (q:ℕ) :
    A.SubMonomial (dirSp (firstProj X) (exMatDiagonal q X)) α (α*FMS.rank (firstProj X)+q*(s+A.globalDefect (projLeftMat ι κ) X)) := by
  induction q with
  | zero => simpa using (ssrDep15 _ (exMatDiagonal 0 X)).symm.ssrDep10 (SubMonomial.mulGt3 (firstProj X) α)
  | succ q ih =>
    have h := flatHopen hX (blockApply2 q hX) (sub16 _ hX) hmid ih
    have e:depSR (dirSp X (dirSp (exMatDiagonal q X) (firstProj X))) (dirSp (firstProj X) (exMatDiagonal (q+1) X)) :=
      (ssrDep13 _ _ _).symm.trans (((ssrDep18 q X).sub5 (.reflA _)).trans (ssrDep14 _ _))
    refine (e.ssrDep10 h).mono (le_of_eq ?_)
    push_cast
    ring
/-- 由单调性传递A.SubMonomial条件 -/
theorem emptyDep {X:A.M.Sub (ι ⊕ κ)} (hX:A.StepGen X) (hmid:A.SubMonomial (dirSp (flat X) (firstProj X)) α s)
    (q:ℕ):A.SubMonomial (exMatDiagonal (q+1) X) α (α*FMS.rank X+q*s+(q+1)*A.globalDefect (projLeftMat ι κ) X) := by
  have h := flatHopen hX (blockApply2 q hX) (sub21 (ι := Empty))
    ((ssrDep15 _ _).symm.ssrDep10 (SubMonomial.mulGt3 (flat X) α)) (elim93 hX hmid q)
  have e:depSR (dirSp X (dirSp (exMatDiagonal q X) (⊥ : A.M.Sub Empty))) (exMatDiagonal (q+1) X) :=
    ((depSR.reflA X).sub5 (ssrDep15 _ _)).trans (ssrDep18 q X)
  refine (e.ssrDep10 h).mono (le_of_eq ?_)
  rw [← flatE3 X]
  ring
/-- 求和保持A.SubMonomial -/
theorem binEntAux2 {θ:Type} [Fintype θ] {I:A.M.Sub ι} {K:A.M.Sub κ} {U:μ → A.M.Sub Unit}
    {S:A.M.Sub ν} {T:A.M.Sub θ} (hU: ∀ j, U j ∈ A.stepSubsps) (hc:depSR (dirSp (dirSp I K) (BinFm.piSp U)) (dirSp S T))
    (hl:FMS.rank K+FMS.rank I = FMS.rank S) (n:ℕ) (h:A.SubMonomial (exMatDiagonal n S) α s) :
    A.SubMonomial (dirSp (exMatDiagonal n K) (exMatDiagonal n I)) α (s-n * ∑ j, Real.binEntropy (FMS.rank (U j))) := by
  have hT:FMS.rank T = ∑ j, FMS.rank (U j) := by
    have := hc.rel11
    simp only [FMS.rank_directSum, sum7] at this
    linarith
  have e:depSR (dirSp (exMatDiagonal n S) (exMatDiagonal n T))
      (dirSp (dirSp (exMatDiagonal n K) (exMatDiagonal n I)) (BinFm.piSp fun p:μ × Fin n => U p.1)) := by
    rw [← sCommGt]
    exact (ssrDep19 n S T).symm.trans <| (hc.symm.exMatDiagonal n).trans <|
      (ssrDep19 n (dirSp I K) (BinFm.piSp U)).trans <|
        ((ssrDep19 n I K).trans (ssrDep14 _ _)).sub5 (.reflA _)
  have h' := SubMonomial.indepFunGt (U := fun p:μ × Fin n => U p.1) (fun p => hU p.1)
    (e.ssrDep10 (flatSE h (SubMonomial.mulGt3 (exMatDiagonal n T) α)))
  refine h'.mono (le_of_eq ?_)
  simp only [binEntAux, mul209, hT, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
  ring
end FinOver
end AGG
end APF
end
end

/- P.M56691 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace AGG
variable {A:AGG}
/-- SubWordWord含S及word -/
structure SubWordWord (A:AGG) (ι κ₁ κ₂ μ θ:Type) [Fintype ι] [Fintype κ₁] [Fintype κ₂] [Fintype μ] [Fintype θ] where
  S:A.M.Sub ι
  word:A.StepGen S
  g:Matrix (κ₁ ⊕ κ₂) ι ℤ
  inj:Function.Injective g.mulVec
  r:ℝ
  bound: ∀ k i, g k i ≠ 0 → Real.log |(g k i:ℝ)| ≤ r
  U:μ → A.M.Sub Unit
  steps: ∀ j, U j ∈ A.stepSubsps
  T:A.M.Sub θ
  e:(κ₁ ⊕ κ₂) ⊕ μ ≃ ι ⊕ θ
  hElimE:reindexSp e (dirSp (dirSp (firstProj (ratIm g S)) (flat (ratIm g S))) (BinFm.piSp U)) = dirSp S T
namespace SubWordWord
variable {ι κ₁ κ₂ μ θ:Type} [Fintype ι] [Fintype κ₁] [Fintype κ₂] [Fintype μ] [Fintype θ]
  (c:SubWordWord A ι κ₁ κ₂ μ θ)
/-- 用和定义mvP4 -/
def mvP4:ℝ := A.globalDefect c.g c.S+A.globalDefect (projLeftMat κ₁ κ₂) (ratIm c.g c.S)-FMS.rank c.S*c.r-logCost c.g -
  ∑ j, Real.binEntropy (FMS.rank (c.U j))
/-- 环化简证求和保持A.SubMonomial -/
theorem inlBd (q N:ℕ) {α s:ℝ} (h:A.SubMonomial (exMatDiagonal N c.S) (α-c.r) s) :
    A.SubMonomial (exMatDiagonal (N*(q+1)) c.S) α
      ((α-c.r)*(N*FMS.rank c.S)+q*(s-N * ∑ j, Real.binEntropy (FMS.rank (c.U j))) +
        (q+1)*N*(A.globalDefect c.g c.S+A.globalDefect (projLeftMat κ₁ κ₂) (ratIm c.g c.S)-logCost c.g)) := by
  have hw:A.StepGen (ratIm c.g c.S) := sub16 _ c.word
  have hl := (FinOver.flatE3 (ratIm c.g c.S)).trans (FinOver.evalNeId2 c.inj c.S)
  have hmid := FinOver.binEntAux2 c.steps ⟨c.e, c.hElimE⟩ hl N h
  rw [← FinOver.flatE6, ← FinOver.elim29] at hmid
  have hWord := FinOver.emptyDep (FinOver.blockApply N hw) hmid q
  rw [FinOver.matE360 N hw, ← (FinOver.ssrDep12 N _).rel11, FinOver.mul209, FinOver.evalNeId2 c.inj] at hWord
  have e := ((FinOver.ssrDep12 N (ratIm c.g c.S)).symm.exMatDiagonal (q+1)).trans (FinOver.ssrDep17 _ _ _)
  refine (FinOver.logUniv_4 c.inj c.word c.bound _ (e.ssrDep10 hWord)).mono (le_of_eq ?_)
  push_cast
  ring
/-- 逐项，把有限和化为和 -/
private theorem range143 (L:ℝ) (k:ℕ): ∑ j ∈ Finset.range (k+1), (L-1)^j*L^(k+1-j) =
    (L-1) * ∑ j ∈ Finset.range k, (L-1)^j*L^(k-j)+L^(k+1) := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.add_sub_add_right, pow_zero, one_mul, Nat.sub_zero, add_left_inj]
  exact Finset.sum_congr rfl fun j _ => by ring
/-- 用和式控制乘L^k的积 -/
private theorem powLeRange2 {k:ℕ} (hk:0 < k) {L:ℝ} (hL:L = 2*k) :
    L^k*(k/2) ≤ ∑ j ∈ Finset.range k, (L-1)^j*L^(k-j) := by
  have hk':(1:ℝ) ≤ k := by exact_mod_cast hk
  have hL0Aux:0 < L := by linarith
  have h (j:ℕ) (hj:j ∈ Finset.range k):L^k/2 ≤ (L-1)^j*L^(k-j) := by
    have hjk := (Finset.mem_range.1 hj).le
    have hb := one_add_mul_le_pow (a := -L⁻¹) (by linarith [inv_le_one_of_one_le₀ (by linarith:1 ≤ L)]) j
    have hj2:(j:ℝ)*L⁻¹ ≤ 1/2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hL0Aux]
      linarith [(Nat.cast_le (α := ℝ)).2 hjk]
    have e:(L-1)^j*L^(k-j) = L^k*(1 + -L⁻¹)^j := by
      rw [show L-1 = L*(1 + -L⁻¹) by field_simp; ring, mul_pow, mul_right_comm, ← pow_add,
        Nat.add_sub_cancel' hjk]
    rw [e, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith) (pow_pos hL0Aux k).le
  calc L^k*(k/2) = ∑ _j ∈ Finset.range k, L^k/2 := by simp; ring
    _ ≤ _ := Finset.sum_le_sum h
/-- 归纳证求和保持SubMonomial -/
theorem pair3 (_hc:0 ≤ c.mvP4) (L:ℕ) (hL:1 ≤ L) (k:ℕ) (α:ℝ):A.SubMonomial (exMatDiagonal (L^k) c.S) α
    (α*(L^k*FMS.rank c.S)+c.mvP4 * ∑ j ∈ Finset.range k, ((L:ℝ)-1)^j*L^(k-j)) := by
  obtain ⟨q, rfl⟩: ∃ q, L = q+1 := ⟨L-1, by omega⟩
  induction k generalizing α with
  | zero => exact (SubMonomial.mulGt3 _ α).mono (by rw [FinOver.mul209]; simp)
  | succ k ih =>
    rw [pow_succ (q+1) k, range143]
    refine (c.inlBd q _ (ih (α-c.r))).mono ?_
    have hH:0 ≤ ((q:ℝ)+1)^k * ∑ j, Real.binEntropy (FMS.rank (c.U j)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => FinOver.binNonneg _)
    unfold mvP4
    push_cast
    rw [pow_succ]
    linarith
/-- 反证得c.mvP4≤0 -/
theorem mvPNonpos:c.mvP4 ≤ 0 := by
  by_contra hpos
  have hpos:0 < c.mvP4 := not_le.1 hpos
  obtain ⟨B, hB⟩ := exImpSub c.word
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 (2*B/c.mvP4))
  have hk0Aux:0 < k := by exact_mod_cast (le_max_left _ _).trans_lt hk
  have top63:2*B < k*c.mvP4 := (div_lt_iff₀ hpos).1 ((le_max_right _ _).trans_lt hk)
  have h := hB.le _ (c.pair3 hpos.le (2*k) (by omega) k 0)
  have h' := mul_le_mul_of_nonneg_left (powLeRange2 hk0Aux (L := ((2*k:ℕ):ℝ)) (by simp)) hpos.le
  have hL:(0:ℝ) < ((2*k:ℕ):ℝ)^k := by positivity
  rw [Nat.cast_pow] at h
  nlinarith
end SubWordWord
end AGG
end APF
end
end

/- P.M23431 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.WordComm
open AGG
/-- FamInter含ι及fin -/
structure FamInter (A:AGG):Type 1 where
  ι:Type
  [fin:Fintype ι]
  S:A.M.Sub ι
  word:A.StepGen S
/-- 实现projectionType73实例 -/
instance gi451x16x0:projectionType73 @FamInter.fin := @FamInter.fin
variable {A:AGG} {ι κ μ:Type} [Fintype ι] [Fintype κ] [Fintype μ]
/-- 为FamInter A给出Setoid -/
instance (A:AGG):Setoid (FamInter A) where
  r x y := ∃ e:x.ι ≃ y.ι, reindexSp e x.S = y.S
  iseqv := {
    refl := fun x => ⟨.refl _, equivEqS _⟩
    symm := fun ⟨e, h⟩ => ⟨e.symm, by rw [← h, sEq, e.self_trans_symm, equivEqS]⟩
    trans := fun ⟨e, h⟩ ⟨f, h'⟩ => ⟨e.trans f, by rw [← sEq, h, h']⟩ }
/-- 由Quotient构造depSR -/
def depSR (A:AGG):Type 1 := Quotient (inferInstance:Setoid (FamInter A))
/-- 由Quotient.mk构造idlInc -/
def idlInc (S:A.M.Sub ι) (h:A.StepGen S):depSR A := Quotient.mk _ ⟨ι, S, h⟩
/-- 用存在性刻画idlInc -/
theorem idealIffLow {S:A.M.Sub ι} {S':A.M.Sub κ} {h h'}:idlInc S h = idlInc S' h' ↔ ∃ e:ι ≃ κ, reindexSp e S = S' :=
  Quotient.eq
/-- 将idlInc值化为idlInc S h -/
theorem idealInc11 (e:ι ≃ κ) {S:A.M.Sub ι} (h:A.StepGen S) (h'):idlInc (reindexSp e S) h' = idlInc S h :=
  (idealIffLow.2 ⟨e, rfl⟩).symm
/-- 按定义得idlInc S h=idlInc S' h' -/
theorem clsE {S S':A.M.Sub ι} (e:S = S') (h h'):idlInc S h = idlInc S' h' := by subst e; rfl
/-- 算术度数中有P a -/
theorem depSR.adjTop {P:depSR A → Prop} (h: ∀ (ι:Type) [Fintype ι] (S:A.M.Sub ι) (h:A.StepGen S), P (idlInc S h))
    (a:depSR A):P a := Quotient.ind (fun x => h x.ι x.S x.word) a
/-- 由sumCongrE推得word6 -/
theorem word6 ⦃x x':FamInter A⦄ (h:x ≈ x') ⦃y y':FamInter A⦄ (h':y ≈ y') :
    (⟨_, dirSp x.S y.S, smsSubmodules x.word y.word⟩:FamInter A) ≈ ⟨_, dirSp x'.S y'.S, smsSubmodules x'.word y'.word⟩ := by
  obtain ⟨e, h⟩ := h
  obtain ⟨f, h'⟩ := h'
  exact ⟨e.sumCongr f, by rw [sumCongrE, h, h']⟩
/-- 赋予depSR A加法 -/
instance:Add (depSR A) := ⟨Quotient.map₂ (fun x y => ⟨_, dirSp x.S y.S, smsSubmodules x.word y.word⟩) word6⟩
/-- 赋予depSR A零元 -/
instance:Zero (depSR A) := ⟨idlInc (⊥ : A.M.Sub Empty) sub21⟩
/-- 按定义，将idlInc化为和 -/
theorem idealInc13 {S:A.M.Sub ι} {S':A.M.Sub κ} (h:A.StepGen S) (h':A.StepGen S') (h'') :
    idlInc (dirSp S S') h'' = idlInc S h+idlInc S' h' := rfl
/-- 对a归纳得a+b=b+a -/
theorem depSR.add185 (a b:depSR A):a+b = b+a := by
  induction a using depSR.adjTop
  induction b using depSR.adjTop
  exact idealIffLow.2 ⟨_, sumCommE _ _⟩
/-- 对a归纳得a+b+c=a+(b+c) -/
theorem depSR.add183 (a b c:depSR A):a+b+c = a+(b+c) := by
  induction a using depSR.adjTop
  induction b using depSR.adjTop
  induction c using depSR.adjTop
  exact idealIffLow.2 ⟨_, sumEqS _ _ _⟩
/-- 对a归纳得idlInc S h+a=a -/
theorem idealEqA [IsEmpty ι] {S:A.M.Sub ι} (h:A.StepGen S) (a:depSR A):idlInc S h+a = a := by
  induction a using depSR.adjTop
  exact idealIffLow.2 ⟨_, emptySumE _ _⟩
/-- 为depSR A给出AddCommMonoid -/
instance:AddCommMonoid (depSR A) :=
  { add_assoc := depSR.add183, add_comm := depSR.add185,
    zero_add := idealEqA _, add_zero := fun a => (depSR.add185 a 0).trans (idealEqA _ a),
    nsmul := nsmulRec }
/-- 算术度数中有idlInc S h=0 -/
theorem idealIncEqZero [IsEmpty ι] {S:A.M.Sub ι} (h:A.StepGen S):idlInc S h = 0 :=
  (add_zero _).symm.trans (idealEqA h 0)
/-- 由同余性证明actApp6 -/
theorem actApp6 (g:renamingGroup MAI) ⦃x y:FamInter A⦄ (h:x ≈ y) :
    (⟨_, (A.act.hom g).app _ x.S, actApp g x.word⟩:FamInter A) ≈ ⟨_, (A.act.hom g).app _ y.S, actApp g y.word⟩ := by
  obtain ⟨e, h⟩ := h
  exact ⟨e, ((A.act.hom g).app_map _ _).symm.trans (congrArg _ h)⟩
/-- 实现SMul实例 -/
instance:SMul (renamingGroup MAI) (depSR A) :=
  ⟨fun g => Quotient.map (fun x => ⟨_, (A.act.hom g).app _ x.S, actApp g x.word⟩) (actApp6 g)⟩
/-- 按定义，将数乘写作idlInc值 -/
theorem idealInc10 (g:renamingGroup MAI) {S:A.M.Sub ι} (h:A.StepGen S) :
    g • idlInc S h = idlInc ((A.act.hom g).app ι S) (actApp g h) := rfl
/-- 实现MulAction实例 -/
instance:MulAction (renamingGroup MAI) (depSR A) where
  one_smul a := by
    induction a using depSR.adjTop
    exact clsE (A.act.one _ _) _ _
  mul_smul g h a := by
    induction a using depSR.adjTop
    exact clsE (A.act.mul g h _ _) _ _
/-- 对a归纳得g•(a+b)=g•a+g•b -/
theorem depSR.add184 (g:renamingGroup MAI) (a b:depSR A):g • (a+b) = g • a+g • b := by
  induction a using depSR.adjTop
  induction b using depSR.adjTop
  exact clsE (app23 _ _ _) _ _
end APF.WordComm
end
end

/- P.M91999 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.WordComm
open AGG
variable {A:AGG} {ι κ μ ι' κ':Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']
/-- 化简得logCost (q•g)=logCost g -/
theorem logUniv3 {q:ℤ} (hq:q ≠ 0) (g:Matrix κ ι ℤ):logCost (q • g) = logCost g := by
  simp [logCost, hq]
/-- 核对submatrix对logCost的影响 -/
theorem logUniv (g:Matrix κ ι ℤ) (f:κ' ≃ κ):logCost (g.submatrix f id) = logCost g :=
  Fintype.sum_equiv f _ _ fun _ => rfl
/-- 按定义，将logCost化为和 -/
theorem matEqAdd9 (g:Matrix κ ι ℤ) (g':Matrix κ' ι ℤ) :
    logCost (Matrix.fromRows g g') = logCost g+logCost g' := by
  simp only [logCost, Fintype.sum_sum_type]; rfl
/-- 将logCost化为和 -/
theorem logUniv5 (g:Matrix κ ι ℤ) (g':Matrix κ' ι' ℤ) :
    logCost (Matrix.fromBlocks g 0 0 g') = logCost g+logCost g' := by
  simp [logCost, Finset.card_filter, Fintype.sum_sum_type]
  congr!
/-- 用外延性，将logCost化为积 -/
theorem logUnivEqCard [DecidableEq ι]:logCost (1:Matrix ι ι ℤ) = Fintype.card ι*Real.log 2 := by
  have h (k:ι):(Finset.univ.filter fun i => (1:Matrix ι ι ℤ) k i ≠ 0) = {k} := by
    ext i; simp [Matrix.one_apply, eq_comm]
  simp only [logCost, h, Finset.card_singleton, Nat.cast_one, one_add_one_eq_two]
  simp
/-- 化简证mulVec为单射 -/
theorem injMat23 [DecidableEq ι]:Function.Injective (1:Matrix ι ι ℤ).mulVec :=
  fun x y e => by simpa using e
/-- MatFld含fin及S -/
structure MatFld (A:AGG):Type 1 where
  {ι:Type}
  {κ₁:Type}
  {κ₂:Type}
  [fin:Fintype ι]
  [hIntegrableOnGtRel_2:Fintype κ₁]
  [hIntegrableOnGtRel:Fintype κ₂]
  S:A.M.Sub ι
  word:A.StepGen S
  g:Matrix (κ₁ ⊕ κ₂) ι ℤ
  inj:Function.Injective g.mulVec
  R:ℕ
  one_le:1 ≤ R
  bound: ∀ k i, (g k i).natAbs ≤ R
/-- 为@MatFld.fin给出projectionType73 -/
instance gi472x52x0:projectionType73 @MatFld.fin := @MatFld.fin
/-- 实现projectionType73实例 -/
instance gi472x52x1:projectionType73 @MatFld.hIntegrableOnGtRel_2 := @MatFld.hIntegrableOnGtRel_2
/-- 实现projectionType73实例 -/
instance gi472x52x2:projectionType73 @MatFld.hIntegrableOnGtRel := @MatFld.hIntegrableOnGtRel
namespace MatFld
variable (p p':MatFld A)
/-- 推出A.StepGen (ratIm p.g p.S) -/
theorem evalDistinct_17:A.StepGen (ratIm p.g p.S) := sub16 _ p.word
/-- 取valSr27为idlInc p.S p.word -/
def valSr27:depSR A := idlInc p.S p.word
/-- 用和定义ssrDep23 -/
def ssrDep23:depSR A :=
  idlInc (firstProj (ratIm p.g p.S)) (sub16 _ p.evalDistinct_17)+idlInc (flat (ratIm p.g p.S)) (comapSmSub _ p.evalDistinct_17)
/-- 用和定义val -/
def val:ℝ := A.globalDefect p.g p.S+A.globalDefect (projLeftMat p.κ₁ p.κ₂) (ratIm p.g p.S)-FMS.rank p.S*Real.log p.R-logCost p.g
/-- 用积定义evalIff -/
def evalIff (q:ℕ) (hq:1 ≤ q):MatFld A where
  S := p.S
  word := p.word
  g := (q:ℤ) • p.g
  inj x y h := p.inj (by
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec] at h
    exact smul_right_injective _ (by omega) h)
  R := q*p.R
  one_le := Nat.mul_pos hq p.one_le
  bound k i := by
    rw [Matrix.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left q (p.bound k i)
/-- 将ssrDep23写作p.ssrDep23值 -/
theorem evalIffEqDep (q:ℕ) (hq:1 ≤ q):(p.evalIff q hq).ssrDep23 = p.ssrDep23 := by
  have h:ratIm ((q:ℤ) • p.g) p.S = ratIm p.g p.S := evalNe8 (by omega) _ _
  exact congrArg₂ _ (clsE (congrArg _ h) _ _) (clsE (congrArg _ h) _ _)
/-- 改写得(p.evalIff q hq).val=p.val -/
theorem evalIffE15 (q:ℕ) (hq:1 ≤ q):(p.evalIff q hq).val = p.val := by
  have hq':(q:ℤ) ≠ 0 := by omega
  have hR := p.one_le
  change A.globalDefect ((q:ℤ) • p.g) p.S+A.globalDefect (projLeftMat p.κ₁ p.κ₂) (ratIm ((q:ℤ) • p.g) p.S) -
    FMS.rank p.S*Real.log (q*p.R:ℕ)-logCost ((q:ℤ) • p.g) = _
  rw [evalNeId3 hq p.inj p.word, evalNe8 hq', logUniv3 hq', Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity), val]
  ring
/-- 定义mvPIffEval -/
abbrev mvPIffEval:(p.κ₁ ⊕ p.κ₂) ⊕ p'.κ₁ ⊕ p'.κ₂ ≃ (p.κ₁ ⊕ p'.κ₁) ⊕ p.κ₂ ⊕ p'.κ₂ := .sumSumSumComm _ _ _ _
/-- 由同余性证mulVec为单射 -/
theorem injMat10:Function.Injective ((Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.mvPIffEval p').symm id).mulVec := by
  intro x y h
  have h':(Matrix.fromBlocks p.g 0 0 p'.g).mulVec x = (Matrix.fromBlocks p.g 0 0 p'.g).mulVec y :=
    (p.mvPIffEval p').symm.surjective.injective_comp_right h
  simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add] at h'
  rw [← Sum.elim_comp_inl_inr x, ← Sum.elim_comp_inl_inr y, p.inj (congrArg (· ∘ Sum.inl) h'),
    p'.inj (congrArg (· ∘ Sum.inr) h')]
/-- 由S和word构造add -/
def add (h:p'.R = p.R):MatFld A where
  S := dirSp p.S p'.S
  word := smsSubmodules p.word p'.word
  g := (Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.mvPIffEval p').symm id
  inj := p.injMat10 p'
  R := p.R
  one_le := p.one_le
  bound := by
    rintro ((k | k) | (k | k)) (i | i)
    exacts [p.bound _ _, Nat.zero_le _, Nat.zero_le _, h ▸ p'.bound _ _,
      p.bound _ _, Nat.zero_le _, Nat.zero_le _, h ▸ p'.bound _ _]
/-- 把ratIm化为reindexSp -/
theorem evalNe17 (h:p'.R = p.R) :
    ratIm (p.add p' h).g (p.add p' h).S = reindexSp (p.mvPIffEval p') (dirSp (ratIm p.g p.S) (ratIm p'.g p'.S)) :=
  (evalNe7 _ _ _).trans (congrArg _ (evalNe5 _ _ _ _))
/-- 把ssrDep23化为和 -/
theorem ssrDep (h:p'.R = p.R):(p.add p' h).ssrDep23 = p.ssrDep23+p'.ssrDep23 := by
  rw [ssrDep23, ssrDep23, ssrDep23, add_add_add_comm]
  refine congrArg₂ _ (clsE ?_ _ _) (clsE ?_ _ _)
  · rw [evalNe17]; exact elim30 _ _
  · rw [evalNe17]; exact flatE7 _ _
/-- 把projLeftMat化为submatrix -/
theorem mat541:projLeftMat (p.κ₁ ⊕ p'.κ₁) (p.κ₂ ⊕ p'.κ₂) =
    (Matrix.fromBlocks (projLeftMat p.κ₁ p.κ₂) 0 0 (projLeftMat p'.κ₁ p'.κ₂)).submatrix (Equiv.refl _).symm (p.mvPIffEval p').symm := by
  ext (i | i) ((j | j) | (j | j)) <;> simp [projLeftMat]
  all_goals congr 1; simp
/-- 推出(p.add p' h).val=p.val+p'.val -/
theorem addNeRat (h:p'.R = p.R):(p.add p' h).val = p.val+p'.val := by
  have h₁:A.globalDefect (p.add p' h).g (p.add p' h).S = A.globalDefect p.g p.S+A.globalDefect p'.g p'.S := by
    rw [← matEqAdd11 _ _ p.word p'.word, ← submatId10 (.refl _) (p.mvPIffEval p'), equivEqS]; rfl
  have h₂:A.globalDefect (projLeftMat _ _) (ratIm (p.add p' h).g (p.add p' h).S) =
      A.globalDefect (projLeftMat _ _) (ratIm p.g p.S)+A.globalDefect (projLeftMat _ _) (ratIm p'.g p'.S) := by
    rw [evalNe17, ← matEqAdd11 _ _ p.evalDistinct_17 p'.evalDistinct_17, ← submatId10 (p.mvPIffEval p') (.refl _), ← mat541]; rfl
  have h₃:FMS.rank (p.add p' h).S = FMS.rank p.S+FMS.rank p'.S := FMS.rank_directSum _ _
  have h₄:logCost (p.add p' h).g = logCost p.g+logCost p'.g :=
    (logUniv _ _).trans (logUniv5 _ _)
  have h₅:(p.add p' h).R = p.R := rfl
  rw [val, val, val, h₁, h₂, h₃, h₄, h₅, h]
  ring
end MatFld
/-- 要求存在p满足有界条件 -/
def sm28 (a b:depSR A) (v:ℝ):Prop := ∃ p:MatFld A, p.valSr27 = a ∧ p.ssrDep23 = b ∧ v ≤ p.val
/-- 算术度数中有sm28 a b v' -/
theorem sm28.mono {a b:depSR A} {v v':ℝ} (h:sm28 a b v) (hvAux:v' ≤ v):sm28 a b v' := by
  obtain ⟨p, h₁, h₂, h₃⟩ := h
  exact ⟨p, h₁, h₂, hvAux.trans h₃⟩
/-- 改写得sm28 (a+a') (b+b') (v+v') -/
theorem sm28.add {a b a' b':depSR A} {v v':ℝ} (h:sm28 a b v) (h':sm28 a' b' v'):sm28 (a+a') (b+b') (v+v') := by
  obtain ⟨p, rfl, rfl, h⟩ := h
  obtain ⟨p', rfl, rfl, h'⟩ := h'
  have hR:(p'.evalIff p.R p.one_le).R = (p.evalIff p'.R p'.one_le).R := mul_comm _ _
  refine ⟨(p.evalIff p'.R p'.one_le).add (p'.evalIff p.R p.one_le) hR, rfl, ?_, ?_⟩
  · rw [MatFld.ssrDep, MatFld.evalIffEqDep, MatFld.evalIffEqDep]
  · rw [MatFld.addNeRat, MatFld.evalIffE15, MatFld.evalIffE15]
    exact add_le_add h h'
/-- 构造sm28所需见证 -/
theorem sm28.evalNe {g:Matrix κ ι ℤ} (hg:Function.Injective g.mulVec) {S:A.M.Sub ι} (h:A.StepGen S) :
    sm28 (idlInc S h) (idlInc (ratIm g S) (sub16 _ h)) (A.globalDefect g S-FMS.rank S*Real.log (maxAbs g)-logCost g) := by
  set g':Matrix (κ ⊕ Empty) ι ℤ := Matrix.fromRows g 0 with hg'
  have hp:projLeftMat κ Empty*g' = g := by
    ext k i; simp [Matrix.mul_apply, projLeftMat, hg']
  refine ⟨⟨S, h, g', fun x y e => hg ?_, max 1 (maxAbs g), le_max_left _ _, ?_⟩, rfl, ?_, ?_⟩
  · rw [← hp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e]
  · rintro (k | k) i
    · exact le_max_of_le_right (Finset.le_sup (f := fun p:κ × ι => (g p.1 p.2).natAbs) (Finset.mem_univ (k, i)))
    · exact k.elim
  · rw [MatFld.ssrDep23, idealIncEqZero (S := flat _), add_zero]
    exact clsE ((evalNeE _ g' S).symm.trans (congrArg (AGG.ratIm · S) hp)) _ _
  · have h₁ := mulLeEvalNe2 (projLeftMat κ Empty) g' h
    have h₂:Real.log (max 1 (maxAbs g):ℕ) = Real.log (maxAbs g) := by
      rcases maxAbs g with _ | n <;> simp
    have h₃:logCost g' = logCost g := by rw [hg', matEqAdd9]; simp [logCost]
    rw [hp] at h₁
    change _ ≤ A.globalDefect g' S+A.globalDefect (projLeftMat κ Empty) (AGG.ratIm g' S)-FMS.rank S*Real.log (max 1 (maxAbs g):ℕ) -
      logCost g'
    rw [h₂, h₃]
    linarith
/-- 用congrArg₂推出sm28 -/
theorem sm28.evRange {S:A.M.Sub (ι ⊕ κ)} (h:A.StepGen S) :
    sm28 (idlInc S h) (idlInc (flat S) (comapSmSub _ h)+idlInc (firstProj S) (sub16 _ h))
      (A.globalDefect (projLeftMat ι κ) S-Fintype.card (ι ⊕ κ)*Real.log 2) := by
  classical
  refine ⟨⟨S, h, 1, injMat23, 1, le_rfl, fun k i => ?_⟩, rfl, ?_, ?_⟩
  · rw [Matrix.one_apply]; split_ifs <;> simp
  · rw [MatFld.ssrDep23, add_comm]
    exact congrArg₂ _ (clsE (congrArg _ (evalNeEqS S)) _ _) (clsE (congrArg _ (evalNeEqS S)) _ _)
  · have h₁ := valNonneg29 (1:Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) h
    change _ ≤ A.globalDefect 1 S+A.globalDefect (projLeftMat ι κ) (AGG.ratIm 1 S)-FMS.rank S*Real.log (1:ℕ)-logCost 1
    rw [evalNeEqS, logUnivEqCard, Nat.cast_one, Real.log_one]
    linarith
/-- 对c归纳得∃w,sm28 c c w -/
theorem sm28.reflA (c:depSR A): ∃ w, sm28 c c w := by
  classical
  induction c using depSR.adjTop with | _ ι S h
  have h₁ := sm28.evalNe injMat23 h
  exact ⟨_, clsE (evalNeEqS S) _ h ▸ h₁⟩
/-- 用mono推出sm28 -/
theorem sm28.aevalIff:sm28 (0:depSR A) 0 0 := by
  have h₁ := sm28.evRange (A := A) (ι := Empty) (κ := Empty) (S := ⊥) sub21
  simp only [idealIncEqZero, add_zero] at h₁
  exact h₁.mono (by simpa using valNonneg29 _ sub21)
/-- 归纳得sm28 (n•a) (n•b) (n*v) -/
theorem sm28.valLeSz {a b:depSR A} {v:ℝ} (h:sm28 a b v) (n:ℕ):sm28 (n • a) (n • b) (n*v) := by
  induction n with
  | zero => simpa using sm28.aevalIff
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add h
end APF.WordComm
end
end

/- P.M61303 -/
section
open Finset
noncomputable section
namespace APF.FlatR.IsPretransitiveSegment
variable {V X I P:Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I]
variable (T:(V → X) → ℚ) (u:V) (c:X → I)
section getDNone
variable (F:TensVal P) (y:V → P) (q p:P)
/-- 比较val第1参数的影响 -/
theorem polyBd9:F.val (labT T y) ≤ F.val (labT (sMul T u c) (elim20 (y u) y)) := by
  have hy:elim20 (y u) y = y ∘ fun o:Option V => o.getD u := by
    ext (_ | v) <;> rfl
  rw [hy]
  exact F.valNonnegNeIffLe (X := fun _ => X × I) (fun o:Option V => o.getD u) _ _ (fun _ _ => 1)
    (fun _ a => (a, c a)) (fun z => by simp [sMul]) y
/-- 比较val第1参数的影响 -/
theorem starIdL:F.val (labT (starE T u c) (elim27 q p y)) ≤ F.val (labT (starE T u c) (elim27 p q y)) := by
  let h:Option (Option V) → Option (Option V) := fun o => o.elim (some none) fun o' => o'.elim none (some ∘ some)
  have hy:elim27 p q y = elim27 q p y ∘ h := by
    ext (_ | _ | v) <;> rfl
  rw [hy]
  exact F.valNonnegNeIffLe (X := fun _ => X × I) h _ _ (fun _ _ => 1) (fun _ a => a)
    (fun z => by rw [prod_const_one, one_mul]; exact if_congr and_comm rfl rfl) _
/-- 分类，比较val第1参数的影响 -/
theorem polyBd23 :
    F.val (labT (starE T u c) (elim27 (y u) p y)) ≤ F.val (labT (sMul T u c) (elim20 p y)) := by
  have hy:elim27 (y u) p y = elim20 p y ∘ fun o => o.getD (some u) := by
    ext (_ | _ | v) <;> rfl
  rw [hy, ← F.push']
  refine F.rkBd (RatTens.midFldGt (fun o a => if o = some u ∧ c (a (some (some u))).1 ≠ (a none).2 then 0 else 1)
    (fun o a => a (some o)) fun z => ?_) _
  rw [prod_eq_single (some u) (fun v _ hvAux => by simp [hvAux]) (by simp)]
  simp only [push, starE, sMul, Option.getD_some, Option.getD_none, true_and, ne_eq, ite_not]
  split_ifs <;> simp_all
/-- 分类，比较val第1参数的影响 -/
theorem polyBd28 :
    F.val (labT (starE T u c) (elim27 p p y)) ≤ F.val (labT (sMul T u c) (elim20 p y)) := by
  have hy:elim27 p p y = elim20 p y ∘ fun o => o.getD none := by
    ext (_ | _ | v) <;> rfl
  rw [hy, ← F.push']
  refine F.rkBd (RatTens.midFldGt (fun o a => if o = none ∧ (a (some none)).2 ≠ (a none).2 then 0 else 1)
    (fun o a => a (some o)) fun z => ?_) _
  rw [prod_eq_single none (fun v _ hvAux => by simp [hvAux]) (by simp)]
  simp only [push, starE, sMul, Option.getD_some, Option.getD_none, true_and, ne_eq, ite_not]
  by_cases h:c (z (some u) (some (some u))).1 = (z none (some none)).2
  · simp [h]
  · simp [h]
end getDNone
variable (F:Flat)
/-- 构造ConvexOn所需见证 -/
theorem convexGtPoly {W:Type} {Y:Option W → Type} [Fintype W] [DecidableEq W] [∀ o, Fintype (Y o)]
    (S:(∀ o, Y o) → ℚ) (y:W → EuPl):ConvexOn ℝ Set.univ fun q => F.val (labT S (elim20 q y)) := by
  refine ⟨convex_univ, fun q _ q' _ a b ha hb hab => ?_⟩
  have:elim20 (a • q+b • q') y = a • elim20 q y+b • elim20 q' y := by
    funext o
    rcases o with _ | v
    · rfl
    · exact (Convex.combo_self hab (y v)).symm
  simp only [this]
  exact (F.polyGt S).2 trivial trivial ha hb hab
/-- 比较val第1参数的影响 -/
theorem logLeLog {y:V → EuPl} {a b:EuPl} (ha:a ∈ segment ℝ (y u) b) :
    F.val (labT (starE T u c) (elim27 a b y)) ≤ F.val (labT (sMul T u c) (elim20 b y)) :=
  ((convexGtPoly F (starE T u c) (elim20 b y)).le_on_segment trivial trivial ha).trans
    (max_le (polyBd23 T u c F.toTensVal y b) (polyBd28 T u c F.toTensVal y b))
end APF.FlatR.IsPretransitiveSegment
end
end
