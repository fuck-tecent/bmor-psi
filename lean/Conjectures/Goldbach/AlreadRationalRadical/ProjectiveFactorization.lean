import Conjectures.Goldbach.AlreadRationalRadical.BinaryFormCoordinates

/-! 按射影直线各点处的重数提取线性因子，并考察分式线性变换下的取值。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M64412 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
section PrNeZero
variable {k:Type} [Field k] {ι:Type}
/-- 用最大值定义maxDeg -/
def maxDeg (f g:k[X]):ℕ := max f.natDegree g.natDegree
/-- 用差定义elimVAdd -/
def elimVAdd (l:OnePoint k) (f g:k[X]):k[X] := l.elim f fun v => g-C v*f
/-- 由b.elim构造vAdd -/
def vAdd (b:OnePoint k) (D:ℕ) (q:k[X]):ℕ := b.elim (D-q.natDegree) fun v => rootMultiplicity v q
open Classical in
/-- 按条件分段定义stepBd2 -/
def stepBd2 (a:ℕ) (b l:OnePoint k) (f g:k[X]):ℤ :=
  if elimVAdd l f g = 0 then a else min (a:ℤ) (2*vAdd b (maxDeg f g) (elimVAdd l f g)-a)
/-- 用有限和定义stepOnePt -/
def stepOnePt (a:ι → ℕ) (N:Finset ι) (b l:ι → OnePoint k) (f g:k[X]):ℤ :=
  ∑ v ∈ N, stepBd2 (a v) (b v) (l v) f g-2*maxDeg f g
/-- 由stepOnePt构造matOnePt -/
def matOnePt (a:OnePoint k → ℕ) (N:Finset (OnePoint k)) (f g:k[X]):ℤ := stepOnePt a N id id f g
open Classical in
/-- 按条件分段定义mat3 -/
def mat3 (x y:k):OnePoint k := if x = 0 then OnePoint.infty else ((y/x:k):OnePoint k)
/-- 由s.elim构造onePt4 -/
def onePt4 (f g:k[X]) (s:OnePoint k):OnePoint k :=
  s.elim (mat3 (f.coeff (maxDeg f g)) (g.coeff (maxDeg f g))) fun v => mat3 (f.eval v) (g.eval v)
/-- 用matOnePt a N f g控制matOnePt -/
def IsMaxSet (a:OnePoint k → ℕ) (N:Finset (OnePoint k)) (f g:k[X]):Prop :=
  IsCoprime f g ∧ ∀ f' g', IsCoprime f' g' → matOnePt a N f' g' ≤ matOnePt a N f g
end PrNeZero
section Split
variable {k:Type} [Field k] {ι:Type}
/-- 验证积满足x.natDegree -/
def NatVAdd (n:ι → ℕ) (N:Finset ι) (b l:ι → OnePoint k) (D:ℕ) (x y:k[X]):Prop :=
  x.natDegree ≤ D ∧ y.natDegree ≤ D ∧ ∀ v ∈ N, elimVAdd (l v) x y = 0 ∨ 2*n v ≤ vAdd (b v) D (elimVAdd (l v) x y)
/-- 用连乘定义elimSplit -/
def elimSplit (n:ι → ℕ) (N:Finset ι) (b:ι → OnePoint k):k[X] :=
  ∏ v ∈ N, (b v).elim 1 fun c => (X-C c)^(2*n v)
end Split
/-- 用积定义wt -/
def wt (p:ℕ) (ω:OnePoint (ZMod p) → ℝ≥0) (e:ℕ) (v:OnePoint (ZMod p)):ℕ := 2 * ⌊(p:ℝ≥0)^e*ω v/2⌋₊
/-- 用映射定义oneMod5 -/
def oneMod5 (p:ℕ):Finset (OnePoint (ZMod p)) :=
  ({0, 2, 3}:Finset (ZMod p)).map ⟨(↑), OnePoint.coe_injective⟩
end APF.ResGeo
end
end

/- P.M80790 -/
section
open Polynomial
noncomputable section
namespace APF.ResGeo.InjInfty
variable {k:Type} [Field k] {ι:Type}
/-- 以映射复合构造detLog -/
def detLog (b:OnePoint k) (D:ℕ) (q:k[X]):k[X] := b.elim (reflect D q) fun c => q.comp (X+C c)
/-- 用差定义degNeEval -/
def degNeEval (b:OnePoint k):k[X] := b.elim 1 fun c => X-C c
/-- 由b.elim构造elimOnePt -/
def elimOnePt (b:OnePoint k) (e:ℕ):k[X] := b.elim (X^e) fun _ => 1
/-- 要求X^m∣detLog b D q -/
def EvalNorm (b:OnePoint k) (D m:ℕ) (q:k[X]):Prop := X^m ∣ detLog b D q
/-- 将detLog值化为reflect D q -/
theorem detEqReflect (D:ℕ) (q:k[X]):detLog OnePoint.infty D q = reflect D q := rfl
/-- 将detLog值化为q.comp (X+C c) -/
theorem detEqAdd (c:k) (D:ℕ) (q:k[X]):detLog (c:OnePoint k) D q = q.comp (X+C c) := rfl
/-- 按定义证degNeEval为一 -/
theorem oneEqOne:degNeEval (OnePoint.infty:OnePoint k) = 1 := rfl
/-- 将degNeEval值化为X-C c -/
theorem oneEqSub (c:k):degNeEval (c:OnePoint k) = X-C c := rfl
/-- 对b归纳证detLog为零 -/
theorem detEqZero (b:OnePoint k) (D:ℕ):detLog b D (0:k[X]) = 0 := by
  induction b using OnePoint.rec with
  | infty => simp [detEqReflect]
  | coe c => simp [detEqAdd]
/-- 证明detLog保持减法 -/
theorem detLogE (b:OnePoint k) (D:ℕ) (p q:k[X]):detLog b D (p-q) = detLog b D p-detLog b D q := by
  induction b using OnePoint.rec with
  | infty => simp only [detEqReflect, reflect_sub]
  | coe c => simp only [detEqAdd, sub_comp]
/-- 对b归纳，将detLog化为积 -/
theorem detLog4 (b:OnePoint k) (D:ℕ) (a:k) (q:k[X]):detLog b D (C a*q) = C a*detLog b D q := by
  induction b using OnePoint.rec with
  | infty => simp only [detEqReflect, reflect_C_mul]
  | coe c => simp only [detEqAdd, mul_comp, C_comp]
/-- 证明detLog保持乘法 -/
theorem loc23 (b:OnePoint k) {D E:ℕ} {p q:k[X]} (hp:p.natDegree ≤ D) (hq:q.natDegree ≤ E) :
    detLog b (D+E) (p*q) = detLog b D p*detLog b E q := by
  induction b using OnePoint.rec with
  | infty => exact reflect_mul p q hp hq
  | coe c => simp only [detEqAdd, mul_comp]
/-- 对b归纳证detLog为一 -/
theorem detEqOne2 (b:OnePoint k):detLog b 0 (1:k[X]) = 1 := by
  induction b using OnePoint.rec with
  | infty => simp [detEqReflect]
  | coe c => simp [detEqAdd]
/-- 推出detLog b m (p^m)=detLog b 1 p^m -/
theorem detLog3 (b:OnePoint k) {p:k[X]} (hp:p.natDegree ≤ 1) (m:ℕ) :
    detLog b m (p^m) = detLog b 1 p^m := by
  induction m with
  | zero => simp [detEqOne2]
  | succ m ih =>
    have hm:(p^m).natDegree ≤ m := natDegree_pow_le.trans (by nlinarith)
    rw [pow_succ, loc23 b hm hp, ih, pow_succ]
/-- 对b归纳得(degNeEval b).Monic -/
theorem monic12 (b:OnePoint k):(degNeEval b).Monic := by
  induction b using OnePoint.rec with
  | infty => exact monic_one
  | coe c => exact monic_X_sub_C c
/-- 对b归纳证次数不超过一 -/
theorem natLeOne3 (b:OnePoint k):(degNeEval b).natDegree ≤ 1 := by
  induction b using OnePoint.rec with
  | infty => simp [oneEqOne]
  | coe c => simp [oneEqSub]
/-- 推出(degNeEval b^m).natDegree≤m -/
theorem natLeM2 (b:OnePoint k) (m:ℕ):(degNeEval b^m).natDegree ≤ m :=
  natDegree_pow_le.trans (by have := natLeOne3 b; nlinarith)
/-- 归纳得detLog b 1 (degNeEval b)=X -/
theorem detEqX (b:OnePoint k):detLog b 1 (degNeEval b) = X := by
  induction b using OnePoint.rec with
  | infty => simp [detEqReflect, oneEqOne]
  | coe c => simp [detEqAdd, oneEqSub]
/-- 推出(elimOnePt b e).natDegree≤e -/
theorem natLeE (b:OnePoint k) (e:ℕ):(elimOnePt b e).natDegree ≤ e := by
  induction b using OnePoint.rec with
  | infty => simp [elimOnePt]
  | coe c => simp [elimOnePt]
/-- 归纳得detLog b e (elimOnePt b e)=1 -/
theorem detEqOne (b:OnePoint k) (e:ℕ):detLog b e (elimOnePt b e) = 1 := by
  induction b using OnePoint.rec with
  | infty => simp [detEqReflect, elimOnePt, reflect_monomial]
  | coe c => simp [detEqAdd, elimOnePt]
/-- 对b归纳证X互素 -/
theorem isCoprimeLog {b b':OnePoint k} (h:b ≠ b'):IsCoprime X (detLog b' 1 (degNeEval b)) := by
  rw [irreducible_X.coprime_iff_not_dvd, X_dvd_iff]
  induction b using OnePoint.rec with
  | infty =>
    induction b' using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe c' => simp [detEqAdd, oneEqOne]
  | coe c =>
    induction b' using OnePoint.rec with
    | infty => simp [detEqReflect, oneEqSub]
    | coe c' =>
      have hc:c'-c ≠ 0 := sub_ne_zero.2 fun e => h (by rw [e])
      simpa [detEqAdd, oneEqSub] using hc
/-- 化简得EvalNorm b D 0 q -/
theorem onePt18 (b:OnePoint k) (D:ℕ) (q:k[X]):EvalNorm b D 0 q := by simp [EvalNorm]
/-- 化简验证EvalNorm -/
theorem placeEval (b:OnePoint k) (D m:ℕ):EvalNorm b D m (0:k[X]) := by simp [EvalNorm, detEqZero]
/-- 推出EvalNorm b D m' q -/
theorem EvalNorm.mono {b:OnePoint k} {D m m':ℕ} {q:k[X]} (h:EvalNorm b D m q) (hm:m' ≤ m):EvalNorm b D m' q :=
  (pow_dvd_pow X hm).trans h
/-- 改写得EvalNorm b D m (p-q) -/
theorem EvalNorm.midFldGt {b:OnePoint k} {D m:ℕ} {p q:k[X]} (hp:EvalNorm b D m p) (hq:EvalNorm b D m q) :
    EvalNorm b D m (p-q) := by
  rw [EvalNorm, detLogE]
  exact dvd_sub hp hq
/-- 改写得EvalNorm b D m (C a*q) -/
theorem EvalNorm.polyAbs {b:OnePoint k} {D m:ℕ} {q:k[X]} (a:k) (hq:EvalNorm b D m q):EvalNorm b D m (C a*q) := by
  rw [EvalNorm, detLog4]
  exact Dvd.dvd.mul_left hq _
/-- 推出EvalNorm b (D+E) (m+m') (p*q) -/
theorem EvalNorm.mul {b:OnePoint k} {D E m m':ℕ} {p q:k[X]} (dp:p.natDegree ≤ D) (dq:q.natDegree ≤ E)
    (hp:EvalNorm b D m p) (hq:EvalNorm b E m' q):EvalNorm b (D+E) (m+m') (p*q) := by
  rw [EvalNorm, loc23 b dp dq, pow_add]
  exact mul_dvd_mul hp hq
/-- 推出EvalNorm b m m (degNeEval b^m) -/
theorem onePt25 (b:OnePoint k) (m:ℕ):EvalNorm b m m (degNeEval b^m) := by
  rw [EvalNorm, detLog3 b (natLeOne3 b), detEqX]
/-- 用m≤vAdd b D q刻画EvalNorm -/
theorem vAddIff {b:OnePoint k} {D m:ℕ} {q:k[X]} (h0:q ≠ 0) (hq:q.natDegree ≤ D) :
    EvalNorm b D m q ↔ m ≤ vAdd b D q := by
  induction b using OnePoint.rec with
  | infty =>
    change X^m ∣ reflect D q ↔ m ≤ D-q.natDegree
    rw [X_pow_dvd_iff]
    constructor
    · intro h
      by_contra hm
      have hc := h (D-q.natDegree) (by omega)
      rw [coeff_reflect, revAt_le (by omega), Nat.sub_sub_self hq] at hc
      exact h0 (leadingCoeff_eq_zero.1 hc)
    · intro h j hj
      rw [coeff_reflect, revAt_le (by omega)]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  | coe c =>
    change X^m ∣ q.comp (X+C c) ↔ m ≤ rootMultiplicity c q
    rw [le_rootMultiplicity_iff h0, X_sub_C_pow_dvd_iff]
/-- 用q刻画EvalNorm b D m q -/
theorem aevalIff_9 {b:OnePoint k} {D m:ℕ} {q:k[X]} (hq:q.natDegree ≤ D) :
    EvalNorm b D m q ↔ q = 0 ∨ m ≤ vAdd b D q := by
  by_cases h0:q = 0
  · simp [h0, placeEval]
  · simp [h0, vAddIff h0 hq]
/-- 证明vAdd保持加法 -/
theorem vAdd2 (b:OnePoint k) {D E:ℕ} {p q:k[X]} (dp:p.natDegree ≤ D) (dq:q.natDegree ≤ E)
    (hp:p ≠ 0) (hq:q ≠ 0):vAdd b (D+E) (p*q) = vAdd b D p+vAdd b E q := by
  induction b using OnePoint.rec with
  | infty =>
    change D+E-(p*q).natDegree = D-p.natDegree+(E-q.natDegree)
    rw [natDegree_mul hp hq]
    omega
  | coe c => exact rootMultiplicity_mul (mul_ne_zero hp hq)
/-- 选取a满足EvalNorm -/
theorem EvalNorm.exCoeffHp {b:OnePoint k} {D m:ℕ} {p q:k[X]} (hp:EvalNorm b D m p) (hq:EvalNorm b D m q)
    (hp': ¬ EvalNorm b D (m+1) p): ∃ a:k, EvalNorm b D (m+1) (q-C a*p) := by
  obtain ⟨p₁, epA⟩ := hp
  obtain ⟨q₁, eq⟩ := hq
  have h1:p₁.coeff 0 ≠ 0 := fun h => hp' (by
    rw [EvalNorm, epA, pow_succ]
    exact mul_dvd_mul_left _ (X_dvd_iff.2 h))
  refine ⟨q₁.coeff 0/p₁.coeff 0, ?_⟩
  rw [EvalNorm, detLogE, detLog4, epA, eq, pow_succ, mul_left_comm, ← mul_sub]
  refine mul_dvd_mul_left _ (X_dvd_iff.2 ?_)
  rw [coeff_sub, coeff_C_mul, div_mul_cancel₀ _ h1, sub_self]
/-- 选取e满足r.natDegree -/
theorem EvalNorm.dEqDeg {b:OnePoint k} {D m:ℕ} {q:k[X]} (h:EvalNorm b D m q) (h0:q ≠ 0)
    (hq:q.natDegree ≤ D): ∃ (e:ℕ) (r:k[X]), D = m+e ∧ r.natDegree ≤ e ∧ q = degNeEval b^m*r := by
  rw [vAddIff h0 hq] at h
  induction b using OnePoint.rec with
  | infty =>
    change m ≤ D-q.natDegree at h
    exact ⟨D-m, q, by omega, by omega, by simp [oneEqOne]⟩
  | coe c =>
    obtain ⟨r, hr⟩ := (le_rootMultiplicity_iff h0).1 h
    have hr0:r ≠ 0 := fun e => h0 (by rw [hr, e, mul_zero])
    have hd:q.natDegree = m+r.natDegree := by
      rw [hr, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero c)) hr0, natDegree_pow, natDegree_X_sub_C, mul_one]
    exact ⟨D-m, r, by omega, by omega, hr⟩
/-- 改写得EvalNorm b' e m' r -/
theorem EvalNorm.locDvdDvdLeft {b b':OnePoint k} (hb:b ≠ b') {m e m':ℕ} {r:k[X]} (hr:r.natDegree ≤ e)
    (h:EvalNorm b' (m+e) m' (degNeEval b^m*r)):EvalNorm b' e m' r := by
  rw [EvalNorm, loc23 b' (natLeM2 b m) hr, detLog3 b' (natLeOne3 b)] at h
  exact (isCoprimeLog hb).pow.dvd_of_dvd_mul_left h
/-- 用连乘定义onePt17 -/
def onePt17 (m:ι → ℕ) (N:Finset ι) (b:ι → OnePoint k):k[X] := ∏ v ∈ N, degNeEval (b v)^m v
/-- 点与超平面中onePt17非零 -/
theorem valNeZero86 (m:ι → ℕ) (N:Finset ι) (b:ι → OnePoint k):onePt17 m N b ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (monic12 (b v)).ne_zero
/-- 用和式控制次数 -/
theorem natLeSum2 (m:ι → ℕ) (N:Finset ι) (b:ι → OnePoint k) :
    (onePt17 m N b).natDegree ≤ ∑ v ∈ N, m v :=
  (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => natLeM2 (b v) (m v))
/-- 归纳，把onePt17化为elimSplit -/
theorem mulEqSplit (n:ι → ℕ) (N:Finset ι) (b:ι → OnePoint k) :
    onePt17 (fun v => 2*n v) N b = elimSplit n N b := by
  refine Finset.prod_congr rfl fun v _ => ?_
  induction b v using OnePoint.rec with
  | infty => simp [oneEqOne]
  | coe c => simp [oneEqSub]
/-- 用mul推出EvalNorm -/
theorem sumMem21 (m:ι → ℕ) {N:Finset ι} (b:ι → OnePoint k) {v:ι} (hvAux:v ∈ N) :
    EvalNorm (b v) (∑ w ∈ N, m w) (m v) (onePt17 m N b) := by
  classical
  rw [onePt17, ← Finset.mul_prod_erase N _ hvAux, ← Finset.add_sum_erase N _ hvAux]
  exact EvalNorm.mul (m' := 0) (natLeM2 _ _) (natLeSum2 m (N.erase v) b) (onePt25 _ _)
    (onePt18 _ _ _)
/-- 选取e满足r.natDegree -/
theorem dEqDeg2 (m:ι → ℕ) (b:ι → OnePoint k) (N:Finset ι) (hb:Set.InjOn b N) {D:ℕ}
    {q:k[X]} (h0:q ≠ 0) (hq:q.natDegree ≤ D) (h: ∀ v ∈ N, EvalNorm (b v) D (m v) q) :
    ∃ (e:ℕ) (r:k[X]), D = ∑ v ∈ N, m v+e ∧ r.natDegree ≤ e ∧ q = onePt17 m N b*r := by
  classical
  induction N using Finset.induction_on generalizing D q with
  | empty => exact ⟨D, q, by simp, hq, by simp [onePt17]⟩
  | insert v N hvAux ih =>
    obtain ⟨e, r, rfl, hr, rfl⟩ := (h v (Finset.mem_insert_self v N)).dEqDeg h0 hq
    have hNeA: ∀ w ∈ N, b v ≠ b w := fun w hw e =>
      hvAux (hb (by simp) (by simp [hw]) e ▸ hw)
    obtain ⟨e', r', rfl, hr', rfl⟩ := ih (hb.mono (by simp)) (right_ne_zero_of_mul h0) hr
      fun w hw => (h w (Finset.mem_insert_of_mem hw)).locDvdDvdLeft (hNeA w hw) hr
    refine ⟨e', r', by rw [Finset.sum_insert hvAux, add_assoc], hr', ?_⟩
    rw [onePt17, onePt17, Finset.prod_insert hvAux, mul_assoc]
end APF.ResGeo.InjInfty
end
end

/- P.M15191 -/
section
open Polynomial
noncomputable section
namespace APF.ResGeo.InjInfty
variable {k:Type} [Field k] {ι:Type}
/-- 要求mvPS2含valBd4等字段 -/
structure mvPS2 (m:ι → ℕ) (N:Finset ι) (b l:ι → OnePoint k) (D:ℕ) (x y:k[X]):Prop where
  derivationRatFunc_2:x.natDegree ≤ D
  valueEqZero_14:y.natDegree ≤ D
  valBd4: ∀ v ∈ N, EvalNorm (b v) D (m v) (elimVAdd (l v) x y)
/-- 由l.elim构造elim115 -/
def elim115 (l:OnePoint k) (x y:k[X]):k[X] := l.elim (-y) fun _ => x
/-- 对l归纳，将elimVAdd化为积 -/
theorem mul346 (l:OnePoint k) (c x y:k[X]):elimVAdd l (c*x) (c*y) = c*elimVAdd l x y := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v =>
    change c*y-C v*(c*x) = c*(y-C v*x)
    ring
/-- 证明elimVAdd保持减法 -/
theorem subE78 (l:OnePoint k) (x y x' y':k[X]) :
    elimVAdd l (x-x') (y-y') = elimVAdd l x y-elimVAdd l x' y' := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v =>
    change y-y'-C v*(x-x') = y-C v*x-(y'-C v*x')
    ring
/-- 推出(elimVAdd l x y).natDegree≤D -/
theorem natDegLe5 (l:OnePoint k) {D:ℕ} {x y:k[X]} (hx:x.natDegree ≤ D) (hy:y.natDegree ≤ D) :
    (elimVAdd l x y).natDegree ≤ D := by
  induction l using OnePoint.rec with
  | infty => exact hx
  | coe v => exact (natDegree_sub_le _ _).trans (max_le hy ((natDegree_C_mul_le _ _).trans hx))
/-- 推出(elim115 l x y).natDegree≤D -/
theorem elimLe (l:OnePoint k) {D:ℕ} {x y:k[X]} (hx:x.natDegree ≤ D) (hy:y.natDegree ≤ D) :
    (elim115 l x y).natDegree ≤ D := by
  induction l using OnePoint.rec with
  | infty => exact (natDegree_neg y).trans_le hy
  | coe v => exact hx
/-- 对l归纳证x保持减法 -/
theorem mid4 (l:OnePoint k) (x y x' y':k[X]) :
    x*y'-y*x' = elim115 l x y*elimVAdd l x' y'-elimVAdd l x y*elim115 l x' y' := by
  induction l using OnePoint.rec with
  | infty =>
    change _ = -y*x'-x * -y'
    ring
  | coe v =>
    change _ = x*(y'-C v*x')-(y-C v*x)*x'
    ring
variable {m:ι → ℕ} {N:Finset ι} {b l:ι → OnePoint k} {D D':ℕ} {x y x' y':k[X]}
/-- 用mvPS2刻画NatVAdd -/
theorem mulIff14 {n:ι → ℕ}:NatVAdd n N b l D x y ↔ mvPS2 (fun v => 2*n v) N b l D x y :=
  ⟨fun h => ⟨h.1, h.2.1, fun v hvAux => (aevalIff_9 (natDegLe5 _ h.1 h.2.1)).2 (h.2.2 v hvAux)⟩,
    fun h => ⟨h.derivationRatFunc_2, h.valueEqZero_14, fun v hvAux => (aevalIff_9 (natDegLe5 _ h.derivationRatFunc_2 h.valueEqZero_14)).1 (h.valBd4 v hvAux)⟩⟩
/-- 用D控制次数 -/
theorem mvPS2.matE10 (h:mvPS2 m N b l D x y) (v:ι):(elimVAdd (l v) x y).natDegree ≤ D := natDegLe5 _ h.derivationRatFunc_2 h.valueEqZero_14
/-- 由单调性传递mvPS2条件 -/
theorem mvPS2.mul {m':ι → ℕ} (h:mvPS2 m N b l D x y) {E:ℕ} {c:k[X]} (hc:c.natDegree ≤ E) {e:ι → ℕ}
    (he: ∀ v ∈ N, EvalNorm (b v) E (e v) c) (hm: ∀ v ∈ N, m' v ≤ e v+m v) :
    mvPS2 m' N b l (E+D) (c*x) (c*y) :=
  ⟨natDegree_mul_le.trans (add_le_add hc h.derivationRatFunc_2), natDegree_mul_le.trans (add_le_add hc h.valueEqZero_14), fun v hvAux => by
    rw [mul346]
    exact (EvalNorm.mul hc (h.matE10 v) (he v hvAux) (h.valBd4 v hvAux)).mono (hm v hvAux)⟩
/-- 推出mvPS2 m N b l D (C a*x) (C a*y) -/
theorem mvPS2.polyAbs (h:mvPS2 m N b l D x y) (a:k):mvPS2 m N b l D (C a*x) (C a*y) :=
  ⟨(natDegree_C_mul_le _ _).trans h.derivationRatFunc_2, (natDegree_C_mul_le _ _).trans h.valueEqZero_14, fun v hvAux => by
    rw [mul346]
    exact (h.valBd4 v hvAux).polyAbs a⟩
/-- 推出mvPS2 m N b l D (x-x') (y-y') -/
theorem mvPS2.midFldGt (h:mvPS2 m N b l D x y) (h':mvPS2 m N b l D x' y'):mvPS2 m N b l D (x-x') (y-y') :=
  ⟨(natDegree_sub_le _ _).trans (max_le h.derivationRatFunc_2 h'.derivationRatFunc_2), (natDegree_sub_le _ _).trans (max_le h.valueEqZero_14 h'.valueEqZero_14),
    fun v hvAux => by
      rw [subE78]
      exact (h.valBd4 v hvAux).midFldGt (h'.valBd4 v hvAux)⟩
/-- 选取e满足r.natDegree -/
theorem mvPS2.addEqDeg (hb:Set.InjOn b N) (h:mvPS2 m N b l D x y) (h':mvPS2 m N b l D' x' y')
    (hd:x*y'-y*x' ≠ 0): ∃ (e:ℕ) (r:k[X]), D+D' = ∑ v ∈ N, m v+e ∧ r.natDegree ≤ e ∧
      x*y'-y*x' = onePt17 m N b*r := by
  refine dEqDeg2 m b N hb hd ((natDegree_sub_le _ _).trans (max_le
    (natDegree_mul_le.trans (add_le_add h.derivationRatFunc_2 h'.valueEqZero_14)) (natDegree_mul_le.trans (add_le_add h.valueEqZero_14 h'.derivationRatFunc_2))))
    fun v hvAux => ?_
  rw [mid4 (l v)]
  refine EvalNorm.midFldGt ?_ ?_
  · simpa using EvalNorm.mul (elimLe (l v) h.derivationRatFunc_2 h.valueEqZero_14) (h'.matE10 v) (onePt18 _ _ _) (h'.valBd4 v hvAux)
  · exact EvalNorm.mul (m' := 0) (h.matE10 v) (elimLe (l v) h'.derivationRatFunc_2 h'.valueEqZero_14) (h.valBd4 v hvAux) (onePt18 _ _ _)
/-- 整数运算得∑v∈N,m v≤D+D' -/
theorem mvPS2.infLeHt (hb:Set.InjOn b N) (h:mvPS2 m N b l D x y) (h':mvPS2 m N b l D' x' y')
    (hd:x*y'-y*x' ≠ 0): ∑ v ∈ N, m v ≤ D+D' := by
  obtain ⟨e, -, he, -⟩ := h.addEqDeg hb h' hd
  omega
section Step
variable [DecidableEq ι] {v:ι}
/-- 分类传递mvPS2条件 -/
theorem mvPS2.totalDeg (h:mvPS2 m N b l D x y) (hvAux:EvalNorm (b v) D (m v+1) (elimVAdd (l v) x y)) :
    mvPS2 (m+Pi.single v 1) N b l D x y :=
  ⟨h.derivationRatFunc_2, h.valueEqZero_14, fun w hw => by
    by_cases e:w = v
    · subst e
      simpa using hvAux
    · simpa [e] using h.valBd4 w hw⟩
/-- 分类传递mvPS2条件 -/
theorem mvPS2.coeffEqCoeff4 (h:mvPS2 m N b l D x y) (v:ι) :
    mvPS2 (m+Pi.single v 1) N b l (1+D) (degNeEval (b v)*x) (degNeEval (b v)*y) := by
  refine h.mul (natLeOne3 (b v)) (e := Pi.single v 1) (fun w _ => ?_) fun w _ => by simp [add_comm]
  by_cases e:w = v
  · subst e
    simpa using onePt25 (b w) 1
  · simpa [e] using onePt18 _ _ _
/-- 选取E满足mvPS2 -/
theorem mvPS2.polyE2 (h:mvPS2 m N b l D x y) (h':mvPS2 m N b l D' x' y') (hD:D ≤ D') (hd:x*y'-y*x' ≠ 0)
    (hvAux:v ∈ N): ∃ (E E':ℕ) (z w z' w':k[X]), E+E' = D+D'+1 ∧ mvPS2 (m+Pi.single v 1) N b l E z w ∧
      mvPS2 (m+Pi.single v 1) N b l E' z' w' ∧ z*w'-w*z' ≠ 0 := by
  have hl:degNeEval (b v)*(x*y'-y*x') ≠ 0 := mul_ne_zero (monic12 _).ne_zero hd
  by_cases hx:EvalNorm (b v) D (m v+1) (elimVAdd (l v) x y)
  · refine ⟨D, 1+D', _, _, _, _, by omega, h.totalDeg hx, h'.coeffEqCoeff4 v, fun e => hl ?_⟩
    rw [← e]
    ring
  · obtain ⟨e, rfl⟩: ∃ e, D' = e+D := ⟨D'-D, by omega⟩
    have hu:mvPS2 m N b l (e+D) (elimOnePt (b v) e*x) (elimOnePt (b v) e*y) :=
      h.mul (natLeE _ _) (e := 0) (fun w _ => onePt18 _ _ _) fun w _ => by simp
    have hu': ¬ EvalNorm (b v) (e+D) (m v+1) (elimVAdd (l v) (elimOnePt (b v) e*x) (elimOnePt (b v) e*y)) := by
      rwa [mul346, EvalNorm, loc23 _ (natLeE _ _) (h.matE10 v), detEqOne, one_mul]
    obtain ⟨a, ha⟩ := (hu.valBd4 v hvAux).exCoeffHp (h'.valBd4 v hvAux) hu'
    rw [← mul346, ← subE78] at ha
    refine ⟨1+D, e+D, _, _, _, _, by omega, h.coeffEqCoeff4 v, (h'.midFldGt (hu.polyAbs a)).totalDeg ha, fun e => hl ?_⟩
    rw [← e]
    ring
end Step
/-- 选取E控制E -/
theorem mvPS2.order (h:mvPS2 m N b l D x y) (h':mvPS2 m N b l D' x' y') (hd:x*y'-y*x' ≠ 0) :
    ∃ (E E':ℕ) (z w z' w':k[X]), E ≤ E' ∧ E+E' = D+D' ∧ mvPS2 m N b l E z w ∧ mvPS2 m N b l E' z' w' ∧
      z*w'-w*z' ≠ 0 := by
  rcases le_total D D' with hD | hD
  · exact ⟨D, D', x, y, x', y', hD, rfl, h, h', hd⟩
  · refine ⟨D', D, x', y', x, y, hD, add_comm _ _, h', h, fun e => hd ?_⟩
    rw [← neg_eq_zero, ← e]
    ring
/-- 选取D控制D -/
theorem algEqDep (m:ι → ℕ) (N:Finset ι) (b l:ι → OnePoint k) :
    ∃ (D D':ℕ) (x y x' y':k[X]), D ≤ D' ∧ D+D' = ∑ v ∈ N, m v ∧ mvPS2 m N b l D x y ∧ mvPS2 m N b l D' x' y' ∧
      x*y'-y*x' ≠ 0 := by
  classical
  induction hs: ∑ v ∈ N, m v generalizing m with
  | zero =>
    have hm: ∀ v ∈ N, m v = 0 := Finset.sum_eq_zero_iff.1 hs
    refine ⟨0, 0, 1, 0, 0, 1, le_rfl, rfl, ⟨by simp, by simp, fun v hvAux => ?_⟩, ⟨by simp, by simp, fun v hvAux => ?_⟩,
      by simp⟩
    all_goals
      rw [hm v hvAux]
      exact onePt18 _ _ _
  | succ s ih =>
    obtain ⟨v, hvAux, hm⟩: ∃ v ∈ N, m v ≠ 0 := Finset.exists_ne_zero_of_sum_ne_zero (by omega)
    obtain ⟨m', rfl⟩: ∃ m':ι → ℕ, m = m'+Pi.single v 1 := by
      refine ⟨m-Pi.single v 1, funext fun w => ?_⟩
      by_cases e:w = v
      · subst e
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp [e]
    have hs': ∑ w ∈ N, m' w = s := by
      simpa [Finset.sum_add_distrib, Finset.sum_pi_single', hvAux] using hs
    obtain ⟨D, D', x, y, x', y', hD, hsum, h, h', hd⟩ := ih m' hs'
    obtain ⟨E, E', z, w, z', w', hE, g, g', valLtOne⟩ := h.polyE2 h' hD hd hvAux
    obtain ⟨F, F', p, q, p', q', hF, hF', f, f', fd⟩ := g.order g' valLtOne
    exact ⟨F, F', p, q, p', q', hF, by omega, f, f', fd⟩
/-- 选取D控制D -/
theorem smEqMap (m:ι → ℕ) (N:Finset ι) (b l:ι → OnePoint k) (hb:Set.InjOn b N) :
    ∃ (D D':ℕ) (x y x' y':k[X]), D ≤ D' ∧ D+D' = ∑ v ∈ N, m v ∧ mvPS2 m N b l D x y ∧ mvPS2 m N b l D' x' y' ∧
      x*y'-y*x' = onePt17 m N b := by
  obtain ⟨D, D', x, y, x', y', hD, hsum, h, h', hd⟩ := algEqDep m N b l
  obtain ⟨e, r, he, hr, hdetAux⟩ := h.addEqDeg hb h' hd
  obtain ⟨c, rfl⟩: ∃ c, C c = r := natDegree_eq_zero.1 (by omega)
  have hc:c ≠ 0 := fun e => hd (by rw [hdetAux, e, C_0, mul_zero])
  refine ⟨D, D', x, y, C c⁻¹*x', C c⁻¹*y', hD, hsum, h, h'.polyAbs _, ?_⟩
  calc x*(C c⁻¹*y')-y*(C c⁻¹*x') = C c⁻¹*(x*y'-y*x') := by ring
    _ = onePt17 m N b*C (c*c⁻¹) := by rw [hdetAux, C_mul]; ring
    _ = onePt17 m N b := by rw [mul_inv_cancel₀ hc, C_1, mul_one]
end APF.ResGeo.InjInfty
end
end

/- P.M51580 -/
section
open Polynomial
noncomputable section
namespace APF.ResGeo.NatLeOnePt
variable {k:Type} [Field k] {A:Type} [CommRing A] [Algebra k A]
/-- 用代数求值定义natDeg -/
def natDeg (D:ℕ) (q:k[X]) (x y:A):A := MvPolynomial.aeval ![x, y] (q.homogenize D)
/-- 逐项，将natDeg展开为系数和 -/
theorem range13 (D:ℕ) (q:k[X]) (x y:A) :
    natDeg D q x y = ∑ i ∈ Finset.range (D+1), algebraMap k A (q.coeff i)*x^i*y^(D-i) := by
  rw [natDeg, homogenize, map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, mul_assoc]
/-- 证明natDeg保持加法 -/
theorem fmEqSym (D:ℕ) (p q:k[X]) (x y:A):natDeg D (p+q) x y = natDeg D p x y+natDeg D q x y := by
  simp [natDeg]
/-- 证明natDeg保持减法 -/
theorem sub80 (D:ℕ) (p q:k[X]) (x y:A):natDeg D (p-q) x y = natDeg D p x y-natDeg D q x y := by
  simp [natDeg]
/-- 将natDeg化为积 -/
theorem mulEqMap (D:ℕ) (c:k) (q:k[X]) (x y:A) :
    natDeg D (C c*q) x y = algebraMap k A c*natDeg D q x y := by
  simp [natDeg]
/-- 将natDeg展开为有限和 -/
theorem fromBlocks3 {ι:Type} (s:Finset ι) (D:ℕ) (q:ι → k[X]) (x y:A) :
    natDeg D (∑ i ∈ s, q i) x y = ∑ i ∈ s, natDeg D (q i) x y := by
  simp [natDeg, homogenize_finsetSum]
/-- 将natDeg值化为y^D -/
theorem valEqZero91 (D:ℕ) (x y:A):natDeg D (1:k[X]) x y = y^D := by
  simp [natDeg]
/-- 证明natDeg保持乘法 -/
theorem mul68 {D E:ℕ} {p q:k[X]} (hp:p.natDegree ≤ D) (hq:q.natDegree ≤ E) (x y:A) :
    natDeg (D+E) (p*q) x y = natDeg D p x y*natDeg E q x y := by
  simp [natDeg, homogenize_mul p q hp hq]
/-- 化简得(L^n).natDegree≤n -/
theorem natLeN4 {L:k[X]} (hL:L.natDegree ≤ 1) (n:ℕ):(L^n).natDegree ≤ n := by
  simpa using natDegree_pow_le_of_le n hL
/-- 对n归纳，将natDeg化为幂 -/
theorem keyMvP2 {L:k[X]} (hL:L.natDegree ≤ 1) (n:ℕ) (x y:A) :
    natDeg n (L^n) x y = natDeg 1 L x y^n := by
  induction n with
  | zero => simp [valEqZero91]
  | succ n ih => rw [pow_succ, mul68 (natLeN4 hL n) hL, ih, pow_succ]
/-- 将natDeg化为和 -/
theorem addEqMap (a b:k) (x y:A) :
    natDeg 1 (C a*X+C b) x y = algebraMap k A a*x+algebraMap k A b*y := by
  simp [natDeg]
/-- 环化简，将natDeg化为积 -/
theorem mulEqPow13 (D:ℕ) (q:k[X]) (c x y:A):natDeg D q (c*x) (c*y) = c^D*natDeg D q x y := by
  rw [range13, range13, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [Nat.add_sub_cancel_left]
  ring
/-- 推出natDeg D q X 1=q -/
theorem qId4 {D:ℕ} {q:k[X]} (hq:q.natDegree ≤ D):natDeg D q X 1 = q :=
  aeval_homogenize_X_one q hq
/-- 化简得natDeg D q v 1=q.eval v -/
theorem eval272 {D:ℕ} {q:k[X]} (hq:q.natDegree ≤ D) (v:k):natDeg D q v 1 = q.eval v := by
  rw [natDeg, aeval_homogenize_of_eq_one hq _ (by simp)]
  simp
/-- 将natDeg值化为q.coeff D -/
theorem coeff141 (D:ℕ) (q:k[X]):natDeg D q (1:k) 0 = q.coeff D := by
  rw [range13, Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp
  · intro i hi
    have:D-i ≠ 0 := Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi)
    simp [this]
/-- 推出(natDeg D q L L').natDegree≤D -/
theorem natBd4 (D:ℕ) (q:k[X]) {L L':k[X]} (hL:L.natDegree ≤ 1) (hL':L'.natDegree ≤ 1) :
    (natDeg D q L L').natDegree ≤ D := by
  rw [range13]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi':i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_assoc, algebraMap_eq]
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  have h₁ := natLeN4 hL i
  have h₂ := natLeN4 hL' (D-i)
  omega
/-- 逐项核对natDeg的等式 -/
theorem rangeCongrEq (D:ℕ) (q:k[X]) {L L':k[X]} (hL:L.natDegree ≤ 1) (hL':L'.natDegree ≤ 1) (x y:A) :
    natDeg D (natDeg D q L L') x y = natDeg D q (natDeg 1 L x y) (natDeg 1 L' x y) := by
  rw [range13 D q L L', fromBlocks3, range13 D q]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [Nat.add_sub_cancel_left, mul_assoc, algebraMap_eq, mulEqMap,
    mul68 (natLeN4 hL i) (natLeN4 hL' j), keyMvP2 hL, keyMvP2 hL',
    mul_assoc]
/-- 取pxA为s.elim 1 id -/
def pxA (s:OnePoint k):k := s.elim 1 id
/-- 由s.elim构造pyA -/
def pyA (s:OnePoint k):k := s.elim 0 fun _ => 1
/-- 由natDeg构造val -/
def val (D:ℕ) (q:k[X]) (s:OnePoint k):k := natDeg D q (pxA s) (pyA s)
/-- 用差定义degNeEval -/
def degNeEval (s:OnePoint k):k[X] := s.elim 1 fun v => X-C v
/-- 推出f.natDegree≤maxDeg f g -/
theorem natBd3 (f g:k[X]):f.natDegree ≤ maxDeg f g := le_max_left _ _
/-- 推出g.natDegree≤maxDeg f g -/
theorem natBd2 (f g:k[X]):g.natDegree ≤ maxDeg f g := le_max_right _ _
/-- 将val值化为q.coeff D -/
theorem oneEqCoeff (D:ℕ) (q:k[X]):val D q OnePoint.infty = q.coeff D := coeff141 D q
/-- 推出val D q v=q.eval v -/
theorem eval13 {D:ℕ} {q:k[X]} (hq:q.natDegree ≤ D) (v:k):val D q v = q.eval v := eval272 hq v
/-- 分情形证次数不超过一 -/
theorem natLeOne (s:OnePoint k):(degNeEval s).natDegree ≤ 1 := by
  cases s <;> simp [degNeEval]
/-- 分情形证degNeEval s非零 -/
theorem valNeZero37 (s:OnePoint k):degNeEval s ≠ 0 := by
  cases s <;> simp [degNeEval, X_sub_C_ne_zero]
/-- 分情形得val 1 (degNeEval s) s=0 -/
theorem valEqZero292 (s:OnePoint k):val 1 (degNeEval s) s = 0 := by
  cases s with
  | infty => simp [oneEqCoeff, degNeEval, coeff_one]
  | coe v => rw [eval13 (natLeOne _)]; simp [degNeEval]
/-- 选取c使L=C c*degNeEval s -/
theorem lEqMul {L:k[X]} (hL:L.natDegree ≤ 1) {s:OnePoint k} (h:val 1 L s = 0) :
    ∃ c:k, L = C c*degNeEval s := by
  obtain ⟨a, b, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hL
  cases s with
  | infty => exact ⟨b, by simpa [val, addEqMap, pxA, pyA, degNeEval] using h⟩
  | coe v =>
    have hb:b = -(a*v) := by
      simp only [val, addEqMap, pxA, pyA, OnePoint.elim_some, id, Algebra.algebraMap_self_apply] at h
      linear_combination h
    exact ⟨a, by simp [hb, degNeEval, sub_eq_add_neg, mul_add]⟩
/-- 分情形证(degNeEval s) q互素 -/
theorem isCoprime4 {D:ℕ} {q:k[X]} (hq:q.natDegree ≤ D) {s:OnePoint k} (h:val D q s ≠ 0) :
    IsCoprime (degNeEval s) q := by
  cases s with
  | infty => exact isCoprime_one_left
  | coe v =>
    rw [eval13 hq] at h
    exact (irreducible_X_sub_C v).coprime_iff_not_dvd.mpr fun hd => h (dvd_iff_isRoot.mp hd)
/-- 分情形，把elimVAdd化为natDeg -/
theorem elimVAdd2 (l:OnePoint k) (f g:k[X]):elimVAdd l f g = natDeg 1 (degNeEval l) g f := by
  cases l <;> simp [elimVAdd, degNeEval, natDeg]
/-- 分情形，把onePt4化为mat3 -/
theorem matE3 (f g:k[X]) (s:OnePoint k) :
    onePt4 f g s = mat3 (val (maxDeg f g) f s) (val (maxDeg f g) g s) := by
  cases s with
  | infty => simp [onePt4, oneEqCoeff]
  | coe v => rw [eval13 (natBd3 f g), eval13 (natBd2 f g)]; rfl
/-- 用存在性刻画m -/
theorem vIffDeg {b:OnePoint k} {D m:ℕ} {q:k[X]} (hq:q.natDegree ≤ D) (h₀:q ≠ 0) :
    m ≤ vAdd b D q ↔ ∃ (E:ℕ) (r:k[X]), D = m+E ∧ r.natDegree ≤ E ∧ q = degNeEval b^m*r := by
  cases b with
  | infty =>
    simp only [vAdd, degNeEval, OnePoint.elim_infty, one_pow, one_mul]
    constructor
    · intro h
      exact ⟨D-m, q, by omega, by omega, rfl⟩
    · rintro ⟨E, r, rfl, hr, rfl⟩
      omega
  | coe v =>
    simp only [vAdd, degNeEval, OnePoint.elim_some]
    rw [le_rootMultiplicity_iff h₀]
    constructor
    · rintro ⟨r, rfl⟩
      have hr:r ≠ 0 := right_ne_zero_of_mul h₀
      rw [natDegree_mul (left_ne_zero_of_mul h₀) hr, natDegree_pow, natDegree_X_sub_C, mul_one] at hq
      exact ⟨D-m, r, by omega, by omega, rfl⟩
    · rintro ⟨E, r, -, -, rfl⟩
      exact dvd_mul_right _ _
/-- 化简证C c*q换成q不改变vAdd -/
theorem vAdd12 (b:OnePoint k) (D:ℕ) {c:k} (hc:c ≠ 0) (q:k[X]) :
    vAdd b D (C c*q) = vAdd b D q := by
  cases b with
  | infty => simp [vAdd, natDegree_C_mul hc]
  | coe v =>
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · simp [vAdd, rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc) hq)]
/-- 反证证整数运算验证val -/
theorem inftyPushNe {f g:k[X]} (h:IsCoprime f g) (s:OnePoint k) :
    val (maxDeg f g) f s ≠ 0 ∨ val (maxDeg f g) g s ≠ 0 := by
  cases s with
  | infty =>
    rw [oneEqCoeff, oneEqCoeff]
    by_contra hc
    push Not at hc
    have key: ∀ {p:k[X]} {D:ℕ}, p.natDegree ≤ D → p.coeff D = 0 → p = 0 ∨ p.natDegree < D :=
      fun {p D} hp h0 => hp.eq_or_lt.imp_left fun e => leadingCoeff_eq_zero.mp (by rw [leadingCoeff, e, h0])
    have hNeA := h.ne_zero_or_ne_zero
    rcases key (le_max_left _ _) hc.1 with hf | hf <;> rcases key (le_max_right _ _) hc.2 with hg | hg <;>
      simp_all [maxDeg]
    omega
  | coe v =>
    rw [eval13 (natBd3 f g), eval13 (natBd2 f g)]
    exact aeval_ne_zero_of_isCoprime h v
/-- 双向比较得maxDeg f g=D -/
theorem dId4 {D:ℕ} {f g:k[X]} (hf:f.natDegree ≤ D) (hg:g.natDegree ≤ D)
    (h:val D f OnePoint.infty ≠ 0 ∨ val D g OnePoint.infty ≠ 0):maxDeg f g = D := by
  rw [oneEqCoeff, oneEqCoeff] at h
  refine le_antisymm (max_le hf hg) ?_
  rcases h with h | h
  · exact le_max_of_le_left (le_natDegree_of_ne_zero h)
  · exact le_max_of_le_right (le_natDegree_of_ne_zero h)
/-- 分类得mat3 (c*x) (c*y)=mat3 x y -/
theorem evalEval2 {c:k} (hc:c ≠ 0) (x y:k):mat3 (c*x) (c*y) = mat3 x y := by
  by_cases hx:x = 0 <;> simp [mat3, hc, hx, mul_div_mul_left _ _ hc]
/-- 选取c满足y -/
theorem cNeMat {x y:k} (h:x ≠ 0 ∨ y ≠ 0) :
    ∃ c:k, c ≠ 0 ∧ y = c*pxA (mat3 x y) ∧ x = c*pyA (mat3 x y) := by
  by_cases hx:x = 0
  · exact ⟨y, h.resolve_left (not_not.mpr hx), by simp [mat3, hx, pxA], by simp [mat3, hx, pyA]⟩
  · exact ⟨x, hx, by simp [mat3, hx, pxA, mul_div_cancel₀], by simp [mat3, hx, pyA]⟩
end APF.ResGeo.NatLeOnePt
end
end

/- P.M21141 -/
section
open Polynomial
noncomputable section
namespace APF.ResGeo.InjInfty
variable {k:Type} [Field k] {ι:Type}
open Classical in
/-- 按条件分段定义vAdd4 -/
def vAdd4 (a:ℕ) (b l:OnePoint k) (f g:k[X]):ℕ :=
  if elimVAdd l f g = 0 then 0 else a-vAdd b (maxDeg f g) (elimVAdd l f g)
/-- 用有限和定义vAdd5 -/
def vAdd5 (a:ι → ℕ) (N:Finset ι) (b l:ι → OnePoint k) (f g:k[X]):ℕ :=
  ∑ v ∈ N, vAdd4 (a v) (b v) (l v) f g+maxDeg f g
/-- 分类，将stepBd2化为差 -/
theorem stepEqVAdd (a:ℕ) (b l:OnePoint k) (f g:k[X]):stepBd2 a b l f g = a-2*vAdd4 a b l f g := by
  unfold stepBd2 vAdd4
  split_ifs
  · simp
  · omega
/-- 环化简，将stepOnePt化为差 -/
theorem vAdd13 (a:ι → ℕ) (N:Finset ι) (b l:ι → OnePoint k) (f g:k[X]) :
    stepOnePt a N b l f g = (∑ v ∈ N, a v:ℕ)-2*vAdd5 a N b l f g := by
  simp only [stepOnePt, vAdd5, stepEqVAdd, Finset.sum_sub_distrib, ← Finset.mul_sum]
  push_cast
  ring
/-- 用maxDeg f g控制次数 -/
theorem natBd20 (l:OnePoint k) (f g:k[X]):(elimVAdd l f g).natDegree ≤ maxDeg f g :=
  natDegLe5 l (le_max_left _ _) (le_max_right _ _)
variable {a:ι → ℕ} {N:Finset ι} {b l:ι → OnePoint k} {D D':ℕ} {x y x' y' f g:k[X]}
/-- 选取c满足mvPS2 -/
theorem cNeVAdd (a:ι → ℕ) (N:Finset ι) (b l:ι → OnePoint k) (f g:k[X]) :
    ∃ c:k[X], c ≠ 0 ∧ mvPS2 a N b l (vAdd5 a N b l f g) (c*f) (c*g) := by
  classical
  have h:mvPS2 (fun v => a v-vAdd4 (a v) (b v) (l v) f g) N b l (maxDeg f g) f g := by
    refine ⟨le_max_left _ _, le_max_right _ _, fun v _ => (aevalIff_9 (natBd20 _ f g)).2 ?_⟩
    unfold vAdd4
    split_ifs with h0
    · exact Or.inl h0
    · exact Or.inr (by omega)
  exact ⟨_, valNeZero86 _ N b, h.mul (natLeSum2 _ N b) (fun v hvAux => sumMem21 _ b hvAux)
    fun v _ => by omega⟩
/-- 用和控制和式 -/
theorem sumLeVAdd (hb:Set.InjOn b N) (h:mvPS2 a N b l D x y) (hNeA:f*y ≠ g*x) :
    ∑ v ∈ N, a v ≤ vAdd5 a N b l f g+D := by
  obtain ⟨c, hc, hs⟩ := cNeVAdd a N b l f g
  refine hs.infLeHt hb h fun e => mul_ne_zero hc (sub_ne_zero.2 hNeA) ?_
  rw [← e]
  ring
/-- 线性组合得∃c,x=c*f∧y=c*g -/
theorem xEqMul (hfg:IsCoprime f g) (e:f*y = g*x): ∃ c, x = c*f ∧ y = c*g := by
  obtain ⟨p, q, hpq⟩ := hfg
  exact ⟨p*x+q*y, by linear_combination (-x)*hpq-q*e, by linear_combination (-y)*hpq+p*e⟩
/-- 整数运算，将maxDeg化为和 -/
theorem mulEqDeg {c:k[X]} (hc:c ≠ 0) (hfg:IsCoprime f g) :
    maxDeg (c*f) (c*g) = c.natDegree+maxDeg f g := by
  unfold maxDeg
  by_cases hf:f = 0
  · have hg:g ≠ 0 := hfg.ne_zero_or_ne_zero.resolve_left (not_not.2 hf)
    simp [hf, natDegree_mul hc hg]
  by_cases hg:g = 0
  · simp [hg, natDegree_mul hc hf]
  rw [natDegree_mul hc hf, natDegree_mul hc hg]
  omega
/-- 分类得vAdd5 a N b l f g≤D -/
theorem vAddLe3 (hb:Set.InjOn b N) (hfg:IsCoprime f g) {c:k[X]} (hc:c ≠ 0)
    (h:mvPS2 a N b l D (c*f) (c*g)):vAdd5 a N b l f g ≤ D := by
  have hD:c.natDegree+maxDeg f g ≤ D := mulEqDeg hc hfg ▸ max_le h.derivationRatFunc_2 h.valueEqZero_14
  obtain ⟨E, rfl⟩: ∃ E, D = E+maxDeg f g := ⟨D-maxDeg f g, by omega⟩
  have hE:c.natDegree ≤ E := by omega
  have hvAux: ∀ v ∈ N, EvalNorm (b v) E (vAdd4 (a v) (b v) (l v) f g) c := fun v hvAux => by
    unfold vAdd4
    split_ifs with h0
    · exact onePt18 _ _ _
    · have h1 := (vAddIff (mul346 (l v) c f g ▸ mul_ne_zero hc h0) (h.matE10 v)).1 (h.valBd4 v hvAux)
      rw [mul346, vAdd2 _ hE (natBd20 _ f g) hc h0] at h1
      exact (vAddIff hc hE).2 (by omega)
  obtain ⟨e, -, he, -⟩ := dEqDeg2 _ b N hb hc hE hvAux
  unfold vAdd5
  omega
/-- 整数运算得vAdd5 a N b l f g=D -/
theorem vAddEq (hb:Set.InjOn b N) (h:mvPS2 a N b l D x y) (h':mvPS2 a N b l D' x' y')
    (hD:D+D' = ∑ v ∈ N, a v) (hd:x*y'-y*x' ≠ 0) (hfg:IsCoprime f g) (e:f*y = g*x) :
    vAdd5 a N b l f g = D := by
  obtain ⟨c, rfl, rfl⟩ := xEqMul hfg e
  have hc:c ≠ 0 := fun e => hd (by simp [e])
  have hNeA:f*y' ≠ g*x' := fun e => hd (by linear_combination c*e)
  have h1 := sumLeVAdd hb h' hNeA
  have h2 := vAddLe3 hb hfg hc h
  omega
/-- 选取f满足IsCoprime -/
theorem natEqMap (x y:k[X]): ∃ f g:k[X], IsCoprime f g ∧ f*y = g*x := by
  classical
  obtain ⟨f, g, hf, hg, hu⟩ := extract_gcd x y
  exact ⟨f, g, (gcd_isUnit_iff f g).1 hu, by linear_combination f*hg-g*hf⟩
/-- 分类得mat3 (u*s) (u*t)=mat3 s t -/
theorem evalEval2 {u:k} (hu:u ≠ 0) (s t:k):mat3 (u*s) (u*t) = mat3 s t := by
  unfold mat3
  by_cases hs:s = 0
  · simp [hs]
  · rw [ite_eq_right hs, ite_eq_right (mul_ne_zero hu hs), mul_div_mul_left _ _ hu]
/-- 归纳，将onePt4值化为onePt4 f g -/
theorem mul283 {u:k} (hu:u ≠ 0) (f g:k[X]):onePt4 (C u*f) (C u*g) = onePt4 f g := by
  funext s
  induction s using OnePoint.rec with
  | infty => simp [onePt4, maxDeg, natDegree_C_mul hu, evalEval2 hu]
  | coe v => simp [onePt4, evalEval2 hu]
/-- 分类估计绝对值的上界 -/
theorem stepUnfold (a a':ℕ) (b l:OnePoint k) (f g:k[X]) :
    |stepBd2 a b l f g-stepBd2 a' b l f g| ≤ |(a:ℤ)-a'| := by
  unfold stepBd2
  split_ifs
  · exact le_rfl
  · rw [abs_le]
    rcases abs_cases ((a:ℤ)-a') with h | h <;> omega
end APF.ResGeo.InjInfty
end
end

/- P.M01257 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
section Split
variable {k:Type} [Field k] {ι:Type}
/-- 选取G控制G -/
theorem sum46 (n:ι → ℕ) (N:Finset ι) (b l:ι → OnePoint k) (hb:Set.InjOn b N) :
    ∃ (G:ℕ) (x y x' y':k[X]), G ≤ ∑ v ∈ N, n v ∧ NatVAdd n N b l (∑ v ∈ N, n v-G) x y ∧
      NatVAdd n N b l (∑ v ∈ N, n v+G) x' y' ∧ x*y'-y*x' = elimSplit n N b := by
  obtain ⟨D, D', x, y, x', y', hD, hsum, h, h', hd⟩ := InjInfty.smEqMap (fun v => 2*n v) N b l hb
  rw [← Finset.mul_sum] at hsum
  refine ⟨∑ v ∈ N, n v-D, x, y, x', y', Nat.sub_le _ _, InjInfty.mulIff14.2 ?_, InjInfty.mulIff14.2 ?_,
    hd.trans (InjInfty.mulEqSplit n N b)⟩
  · rwa [show ∑ v ∈ N, n v-(∑ v ∈ N, n v-D) = D by omega]
  · rwa [show ∑ v ∈ N, n v+(∑ v ∈ N, n v-D) = D' by omega]
/-- 整数运算合并积与差的条件 -/
theorem mulBd33 {n:ι → ℕ} {N:Finset ι} {b l:ι → OnePoint k} (hb:Set.InjOn b N) {G:ℕ}
    {x y x' y':k[X]} (hG:G ≤ ∑ v ∈ N, n v) (h:NatVAdd n N b l (∑ v ∈ N, n v-G) x y)
    (h':NatVAdd n N b l (∑ v ∈ N, n v+G) x' y') (hd:x*y'-y*x' = elimSplit n N b) {f g:k[X]}
    (hfg:IsCoprime f g):(f*y = g*x → stepOnePt (fun v => 2*n v) N b l f g = 2*G) ∧
      (f*y ≠ g*x → stepOnePt (fun v => 2*n v) N b l f g ≤ -(2*G)) := by
  rw [InjInfty.mulIff14] at h h'
  have hsum: ∑ v ∈ N, 2*n v = 2 * ∑ v ∈ N, n v := (Finset.mul_sum _ _ _).symm
  have hd0Aux:x*y'-y*x' ≠ 0 := by
    rw [hd, ← InjInfty.mulEqSplit]
    exact InjInfty.valNeZero86 _ N b
  rw [InjInfty.vAdd13]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have := InjInfty.vAddEq hb h h' (by omega) hd0Aux hfg e
    omega
  · have := InjInfty.sumLeVAdd hb h e
    omega
/-- 选取G满足x -/
private theorem mulBd209 {a:OnePoint k → ℕ} (ha: ∀ v, Even (a v)) (N:Finset (OnePoint k)) :
    ∃ (G:ℕ) (x y:k[X]), (x ≠ 0 ∨ y ≠ 0) ∧ ∀ f g, IsCoprime f g →
      (f*y = g*x → matOnePt a N f g = 2*G) ∧ (f*y ≠ g*x → matOnePt a N f g ≤ -(2*G)) := by
  obtain ⟨n, rfl⟩: ∃ n:OnePoint k → ℕ, a = fun v => 2*n v :=
    ⟨fun v => a v/2, funext fun v => (Nat.two_mul_div_two_of_even (ha v)).symm⟩
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ := sum46 n N id id (Set.injOn_id _)
  refine ⟨G, x, y, ?_, fun f g hfg => mulBd33 (Set.injOn_id _) hG h h' hd hfg⟩
  by_contra! h0
  rw [h0.1, h0.2, zero_mul, zero_mul, sub_zero, ← InjInfty.mulEqSplit] at hd
  exact InjInfty.valNeZero86 _ _ _ hd.symm
/-- 选取f控制0 -/
theorem isMaxBd (a:OnePoint k → ℕ) (ha: ∀ v, Even (a v)) (N:Finset (OnePoint k)) :
    ∃ f g, IsMaxSet a N f g ∧ 0 ≤ matOnePt a N f g := by
  obtain ⟨G, x, y, -, completionE⟩ := mulBd209 ha N
  obtain ⟨f, g, hfg, e⟩ := InjInfty.natEqMap x y
  have hG := (completionE f g hfg).1 e
  refine ⟨f, g, ⟨hfg, fun f' g' h' => ?_⟩, by omega⟩
  by_cases e':f'*y = g'*x
  · rw [hG, (completionE f' g' h').1 e']
  · have := (completionE f' g' h').2 e'
    omega
/-- 反证得f*g'=f'*g -/
theorem mul183 {a:OnePoint k → ℕ} (ha: ∀ v, Even (a v)) {N:Finset (OnePoint k)} {f g f' g':k[X]}
    (h:IsCoprime f g) (h':IsCoprime f' g') (hp:0 < matOnePt a N f g) (hp':0 < matOnePt a N f' g') :
    f*g' = f'*g := by
  obtain ⟨G, x, y, hxy, completionE⟩ := mulBd209 ha N
  have par: ∀ {f g:k[X]}, IsCoprime f g → 0 < matOnePt a N f g → f*y = g*x := fun {f g} h hp => by
    by_contra e
    have := (completionE f g h).2 e
    omega
  have e := par h hp
  have e' := par h' hp'
  rcases hxy with hx | hy
  · exact mul_right_cancel₀ hx (by linear_combination f'*e-f*e')
  · exact mul_right_cancel₀ hy (by linear_combination g'*e-g*e')
/-- 按定义得onePt4 f g=onePt4 f' g' -/
theorem mulIsIffEq {f g f' g':k[X]} (h:IsCoprime f g) (h':IsCoprime f' g') (e:f*g' = f'*g) :
    onePt4 f g = onePt4 f' g' := by
  obtain ⟨c, rfl, rfl⟩ := InjInfty.xEqMul h (e.trans (mul_comm _ _))
  obtain ⟨u, hu, rfl⟩ := isUnit_iff.1 (h'.isUnit_of_dvd' (dvd_mul_right c f) (dvd_mul_right c g))
  exact (InjInfty.mul283 hu.ne_zero f g).symm
/-- 用和式控制两项之差 -/
theorem subRightDistrib (a a':OnePoint k → ℕ) (N:Finset (OnePoint k)) (f g:k[X]) :
    |matOnePt a N f g-matOnePt a' N f g| ≤ ∑ v ∈ N, |(a v:ℤ)-a' v| := by
  rw [matOnePt, matOnePt, stepOnePt, stepOnePt, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => InjInfty.stepUnfold _ _ _ _ f g)
end Split
end APF.ResGeo
end
end

/- P.M54101 -/
section
open Polynomial
noncomputable section
namespace APF.ResGeo.NatLeOnePt
variable {k:Type} [Field k] {A:Type} [CommRing A] [Algebra k A]
/-- 由natDeg构造midFldGt -/
def midFldGt (γ:GL (Fin 2) k) (D:ℕ) (q:k[X]):k[X] :=
  natDeg D q (C (γ 0 0)*X+C (γ 0 1)) (C (γ 1 0)*X+C (γ 1 1))
variable (γ:GL (Fin 2) k)
/-- 推出(midFldGt γ D q).natDegree≤D -/
theorem natDegLe10 (D:ℕ) (q:k[X]):(midFldGt γ D q).natDegree ≤ D :=
  natBd4 D q natDegree_linear_le natDegree_linear_le
/-- 把natDeg化为代数映射 -/
theorem algMap282 (D:ℕ) (q:k[X]) (x y:A):natDeg D (midFldGt γ D q) x y =
    natDeg D q (algebraMap k A (γ 0 0)*x+algebraMap k A (γ 0 1)*y)
      (algebraMap k A (γ 1 0)*x+algebraMap k A (γ 1 1)*y) := by
  rw [midFldGt, rangeCongrEq D q natDegree_linear_le natDegree_linear_le, addEqMap, addEqMap]
/-- 环化简核对midFldGt的等式 -/
theorem mul514 (γ':GL (Fin 2) k) (D:ℕ) (q:k[X]):midFldGt γ' D (midFldGt γ D q) = midFldGt (γ*γ') D q := by
  rw [midFldGt, algMap282, midFldGt]
  congr 1 <;> simp only [algebraMap_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, C_add, C_mul] <;> ring
/-- 化简得midFldGt 1 D q=q -/
theorem qE18 {D:ℕ} {q:k[X]} (hq:q.natDegree ≤ D):midFldGt 1 D q = q := by
  simpa [midFldGt] using qId4 hq
/-- 将midFldGt值化为q -/
theorem subNonunits {D:ℕ} {q:k[X]} (hq:q.natDegree ≤ D):midFldGt γ⁻¹ D (midFldGt γ D q) = q := by
  rw [mul514, mul_inv_cancel, qE18 hq]
/-- 化简得midFldGt γ D 0=0 -/
theorem valEqZero440 (D:ℕ):midFldGt γ D 0 = 0 := by
  simp [midFldGt, natDeg]
/-- 改写得midFldGt γ D q=0↔q=0 -/
theorem iffLinLe {D:ℕ} {q:k[X]} (hq:q.natDegree ≤ D):midFldGt γ D q = 0 ↔ q = 0 :=
  ⟨fun h => by rw [← subNonunits γ hq, h, valEqZero440], fun h => h ▸ valEqZero440 γ D⟩
/-- 证明midFldGt保持乘法 -/
theorem addEqMul28 {D E:ℕ} {p q:k[X]} (hp:p.natDegree ≤ D) (hq:q.natDegree ≤ E) :
    midFldGt γ (D+E) (p*q) = midFldGt γ D p*midFldGt γ E q := mul68 hp hq _ _
/-- 将midFldGt化为幂 -/
theorem pow207 {L:k[X]} (hL:L.natDegree ≤ 1) (n:ℕ):midFldGt γ n (L^n) = midFldGt γ 1 L^n := keyMvP2 hL n _ _
/-- 化简证elimVAdd与midFldGt换序 -/
theorem subE78 (D:ℕ) (l:OnePoint k) (f g:k[X]) :
    elimVAdd l (midFldGt γ D f) (midFldGt γ D g) = midFldGt γ D (elimVAdd l f g) := by
  cases l with
  | infty => rfl
  | coe v => simp only [elimVAdd, OnePoint.elim_some, midFldGt, sub80, mulEqMap, algebraMap_eq]
/-- 验证和满足γ -/
theorem addNe6 {x y:k} (h:x ≠ 0 ∨ y ≠ 0) :
    γ 0 0*x+γ 0 1*y ≠ 0 ∨ γ 1 0*x+γ 1 1*y ≠ 0 := by
  by_contra hc
  push Not at hc
  have hd:γ 0 0*γ 1 1-γ 0 1*γ 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using γ.det_ne_zero
  rcases h with h | h
  · exact mul_ne_zero hd h (by linear_combination γ 1 1*hc.1-γ 0 1*hc.2)
  · exact mul_ne_zero hd h (by linear_combination γ 0 0*hc.2-γ 1 0*hc.1)
/-- 分情形得pxA s≠0∨pyA s≠0 -/
theorem natLeNe (s:OnePoint k):pxA s ≠ 0 ∨ pyA s ≠ 0 := by
  cases s <;> simp [pxA, pyA]
variable [DecidableEq k]
/-- 分情形，将数乘写作mat3值 -/
theorem matE21 (s:OnePoint k) :
    γ • s = mat3 (γ 1 0*pxA s+γ 1 1*pyA s) (γ 0 0*pxA s+γ 0 1*pyA s) := by
  cases s with
  | infty => rw [OnePoint.smul_infty_eq_ite]; simp [mat3, pxA, pyA]
  | coe v => rw [OnePoint.smul_some_eq_ite]; simp [mat3, pxA, pyA]
/-- 线性组合，将数乘写作mat3值 -/
theorem matE24 {x y:k} (h:x ≠ 0 ∨ y ≠ 0) :
    γ • mat3 x y = mat3 (γ 1 0*y+γ 1 1*x) (γ 0 0*y+γ 0 1*x) := by
  obtain ⟨c, hc, hy, hx⟩ := cNeMat h
  rw [matE21, ← evalEval2 hc]
  congr 1
  · linear_combination -γ 1 0*hy-γ 1 1*hx
  · linear_combination -γ 0 0*hy-γ 0 1*hx
/-- 改写证使val与乘c^D的积相等 -/
theorem cNePow4 (s:OnePoint k) :
    ∃ c:k, c ≠ 0 ∧ ∀ (D:ℕ) (q:k[X]), val D (midFldGt γ D q) s = c^D*val D q (γ • s) := by
  obtain ⟨c, hc, hx, hy⟩ := cNeMat (addNe6 γ (natLeNe s)).symm
  rw [← matE21] at hx hy
  refine ⟨c, hc, fun D q => ?_⟩
  rw [val, algMap282, val, ← mulEqPow13, ← hx, ← hy]
  rfl
/-- 使midFldGt与乘C c的积相等 -/
theorem cNeMul3 (b:OnePoint k): ∃ c:k, c ≠ 0 ∧ midFldGt γ 1 (degNeEval (γ • b)) = C c*degNeEval b := by
  obtain ⟨c, -, hc⟩ := cNePow4 γ b
  obtain ⟨e, he⟩ := lEqMul (natDegLe10 γ 1 (degNeEval (γ • b))) (by rw [hc, valEqZero292, mul_zero])
  refine ⟨e, ?_, he⟩
  rintro rfl
  rw [C_0, zero_mul, iffLinLe γ (natLeOne _)] at he
  exact valNeZero37 _ he
/-- 改写证环化简比较vAdd的取值 -/
theorem vAddBd6 (b:OnePoint k) {D:ℕ} {q:k[X]} (hq:q.natDegree ≤ D) (h₀:q ≠ 0) :
    vAdd (γ • b) D q ≤ vAdd b D (midFldGt γ D q) := by
  obtain ⟨E, r, hD, hr, hqr⟩ := (vIffDeg hq h₀).mp (le_refl (vAdd (γ • b) D q))
  obtain ⟨c, -, hc⟩ := cNeMul3 γ b
  generalize vAdd (γ • b) D q = m at hD hqr
  rw [vIffDeg (natDegLe10 γ D q) ((iffLinLe γ hq).not.mpr h₀)]
  refine ⟨E, C (c^m)*midFldGt γ E r, hD, (natDegree_C_mul_le _ _).trans (natDegLe10 γ E r), ?_⟩
  rw [hqr, hD, addEqMul28 γ (natLeN4 (natLeOne _) m) hr, pow207 γ (natLeOne _), hc,
    C_pow]
  ring
/-- 双向比较核对vAdd的等式 -/
theorem vAdd27 (b:OnePoint k) {D:ℕ} {q:k[X]} (hq:q.natDegree ≤ D) (h₀:q ≠ 0) :
    vAdd b D (midFldGt γ D q) = vAdd (γ • b) D q := by
  refine le_antisymm ?_ (vAddBd6 γ b hq h₀)
  have h := vAddBd6 γ⁻¹ (γ • b) (natDegLe10 γ D q) ((iffLinLe γ hq).not.mpr h₀)
  rwa [inv_smul_smul, subNonunits γ hq] at h
/-- 构造val所需见证 -/
theorem impNeZeroNe {f g:k[X]} (h:IsCoprime f g) (s:OnePoint k) :
    val (maxDeg f g) (midFldGt γ (maxDeg f g) f) s ≠ 0 ∨ val (maxDeg f g) (midFldGt γ (maxDeg f g) g) s ≠ 0 := by
  obtain ⟨c, hc, hvalAux⟩ := cNePow4 γ s
  rw [hvalAux, hvalAux]
  exact (inftyPushNe h (γ • s)).imp (mul_ne_zero (pow_ne_zero _ hc)) (mul_ne_zero (pow_ne_zero _ hc))
/-- 合并两次maxDeg运算 -/
theorem dIdEq {f g:k[X]} (h:IsCoprime f g) :
    maxDeg (midFldGt γ (maxDeg f g) f) (midFldGt γ (maxDeg f g) g) = maxDeg f g :=
  dId4 (natDegLe10 _ _ _) (natDegLe10 _ _ _) (impNeZeroNe γ h _)
/-- 分情形证midFldGt互素 -/
theorem isCoprime2 {f g:k[X]} (h:IsCoprime f g) :
    IsCoprime (midFldGt γ (maxDeg f g) f) (midFldGt γ (maxDeg f g) g) := by
  obtain ⟨u, v, huv⟩ := id h
  obtain ⟨c, hc, hlinAux⟩ := cNeMul3 γ (γ⁻¹ • OnePoint.infty)
  rw [smul_inv_smul] at hlinAux
  set s:OnePoint k := γ⁻¹ • OnePoint.infty
  set n := maxDeg u v+maxDeg f g
  have norm2:midFldGt γ (maxDeg u v) u*midFldGt γ (maxDeg f g) f+midFldGt γ (maxDeg u v) v*midFldGt γ (maxDeg f g) g =
      (C c*degNeEval s)^n := by
    rw [← addEqMul28 γ (natBd3 u v) (natBd3 f g),
      ← addEqMul28 γ (natBd2 u v) (natBd2 f g), ← hlinAux,
      ← pow207 γ (natLeOne _), midFldGt, midFldGt, ← fmEqSym, huv]
    simp [midFldGt, degNeEval, n]
  have isRelBind: ∀ q:k[X], val (maxDeg f g) (midFldGt γ (maxDeg f g) q) s ≠ 0 →
      IsCoprime ((C c*degNeEval s)^n) (midFldGt γ (maxDeg f g) q) := fun q hq =>
    ((isCoprime_mul_unit_left_left (isUnit_C.mpr hc.isUnit) _ _).mpr
      (isCoprime4 (natDegLe10 _ _ _) hq)).pow_left
  refine IsRelPrime.isCoprime fun z hf hg => ?_
  have hz:z ∣ (C c*degNeEval s)^n := norm2 ▸ dvd_add (hf.mul_left _) (hg.mul_left _)
  rcases impNeZeroNe γ h s with hs | hs
  · exact (isRelBind f hs).isUnit_of_dvd' hz hf
  · exact (isRelBind g hs).isUnit_of_dvd' hz hg
omit [DecidableEq k] in
/-- 分情形时用maxDeg f g控制次数 -/
theorem natBd5 (l:OnePoint k) (f g:k[X]):(elimVAdd l f g).natDegree ≤ maxDeg f g := by
  cases l with
  | infty => exact natBd3 f g
  | coe v =>
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le (natBd2 f g) ((natDegree_C_mul_le _ _).trans (natBd3 f g)))
/-- 分类核对stepBd2的等式 -/
theorem stepBdE3 (a:ℕ) (b l:OnePoint k) {f g:k[X]} (h:IsCoprime f g) :
    stepBd2 a b l (midFldGt γ (maxDeg f g) f) (midFldGt γ (maxDeg f g) g) = stepBd2 a (γ • b) l f g := by
  rw [stepBd2, stepBd2, dIdEq γ h, subE78]
  by_cases h₀:elimVAdd l f g = 0
  · simp [valEqZero440, h₀]
  · simp [iffLinLe γ (natBd5 l f g), h₀, vAdd27 γ b (natBd5 l f g) h₀]
/-- 改写核对onePt4的等式 -/
theorem powNeZeroEq {f g:k[X]} (h:IsCoprime f g) (s:OnePoint k) :
    onePt4 (midFldGt γ (maxDeg f g) f) (midFldGt γ (maxDeg f g) g) s = onePt4 f g (γ • s) := by
  obtain ⟨c, hc, hvalAux⟩ := cNePow4 γ s
  rw [matE3, matE3, dIdEq γ h, hvalAux, hvalAux, evalEval2 (pow_ne_zero _ hc)]
omit [DecidableEq k] in
/-- 证明val保持加法 -/
theorem evalEvalEqMap (D:ℕ) (a b:k) (f g:k[X]) (s:OnePoint k) :
    val D (C a*g+C b*f) s = a*val D g s+b*val D f s := by
  simp only [val, fmEqSym, mulEqMap, Algebra.algebraMap_self_apply]
omit [DecidableEq k] in
/-- 用maxDeg f g控制次数 -/
theorem natBd14 (a b:k) (f g:k[X]):(C a*g+C b*f).natDegree ≤ maxDeg f g :=
  natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (natBd2 f g))
    ((natDegree_C_mul_le _ _).trans (natBd3 f g))
omit [DecidableEq k] in
/-- 将maxDeg值化为maxDeg f g -/
theorem add241 {f g:k[X]} (h:IsCoprime f g) :
    maxDeg (C (γ 1 0)*g+C (γ 1 1)*f) (C (γ 0 0)*g+C (γ 0 1)*f) = maxDeg f g := by
  refine dId4 (natBd14 _ _ f g) (natBd14 _ _ f g) ?_
  rw [evalEvalEqMap, evalEvalEqMap]
  exact (addNe6 γ (inftyPushNe h _).symm).symm
omit [DecidableEq k] in
/-- 由det_fin_two推得isCoprime3 -/
theorem isCoprime3 {f g:k[X]} (h:IsCoprime f g) :
    IsCoprime (C (γ 1 0)*g+C (γ 1 1)*f) (C (γ 0 0)*g+C (γ 0 1)*f) := by
  obtain ⟨u, v, huv⟩ := h
  have hd:γ 0 0*γ 1 1-γ 0 1*γ 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using γ.det_ne_zero
  obtain ⟨e, he⟩ := hd.isUnit.exists_right_inv
  have heAux:(C (γ 0 0)*C (γ 1 1)-C (γ 0 1)*C (γ 1 0))*C e = (1:k[X]) := by
    rw [← C_mul, ← C_mul, ← C_sub, ← C_mul, he, C_1]
  exact ⟨C e*(C (γ 0 0)*u-C (γ 0 1)*v), C e*(C (γ 1 1)*v-C (γ 1 0)*u),
    by linear_combination huv+(u*f+v*g)*heAux⟩
/-- 使elimVAdd与乘C c的积相等 -/
theorem cNeAdd (l:OnePoint k) (f g:k[X]): ∃ c:k, c ≠ 0 ∧
    elimVAdd (γ • l) (C (γ 1 0)*g+C (γ 1 1)*f) (C (γ 0 0)*g+C (γ 0 1)*f) = C c*elimVAdd l f g := by
  obtain ⟨c, hc, hlinAux⟩ := cNeMul3 γ l
  refine ⟨c, hc, ?_⟩
  have h := algMap282 γ 1 (degNeEval (γ • l)) g f
  rw [hlinAux, mulEqMap, algebraMap_eq] at h
  rw [elimVAdd2, elimVAdd2, h]
/-- 分类核对stepBd2的等式 -/
theorem stepBdE (a:ℕ) (b l:OnePoint k) {f g:k[X]} (h:IsCoprime f g) :
    stepBd2 a b (γ • l) (C (γ 1 0)*g+C (γ 1 1)*f) (C (γ 0 0)*g+C (γ 0 1)*f) = stepBd2 a b l f g := by
  obtain ⟨c, hc, hl⟩ := cNeAdd γ l f g
  by_cases h₀:elimVAdd l f g = 0 <;> simp [stepBd2, add241 γ h, hl, vAdd12 b _ hc, hc, h₀]
/-- 将onePt4化为数乘 -/
theorem add192 {f g:k[X]} (h:IsCoprime f g) (s:OnePoint k) :
    onePt4 (C (γ 1 0)*g+C (γ 1 1)*f) (C (γ 0 0)*g+C (γ 0 1)*f) s = γ • onePt4 f g s := by
  rw [matE3, matE3, add241 γ h, evalEvalEqMap, evalEvalEqMap, matE24 γ (inftyPushNe h s)]
end APF.ResGeo.NatLeOnePt
end
end

/- P.M60514 -/
section
open Polynomial
open scoped BigOperators
noncomputable section
namespace APF.ResGeo.ExpandEven
section SubmoduleUnivCondition
variable {k:Type} [Field k] {a:OnePoint k → ℕ} {N:Finset (OnePoint k)} {f g f' g':k[X]}
/-- 逐点，把乘2的积化为a -/
theorem mulEqA6 {ι:Type} {a:ι → ℕ} (ha: ∀ v, Even (a v)):(fun v => 2*(a v/2)) = a :=
  funext fun v => Nat.two_mul_div_two_of_even (ha v)
/-- 选取G满足matOnePt -/
theorem mul804 (ha: ∀ v, Even (a v)) (N:Finset (OnePoint k)) :
    ∃ G:ℕ, ∀ f g:k[X], IsCoprime f g → matOnePt a N f g = 2*G ∨ matOnePt a N f g ≤ -(2*G) := by
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ := sum46 (fun v => a v/2) N id id (Set.injOn_id _)
  refine ⟨G, fun f g hfg => ?_⟩
  have key := mulBd33 (Set.injOn_id _) hG h h' hd hfg
  rw [mulEqA6 ha] at key
  by_cases e:f*y = g*x
  · exact Or.inl (key.1 e)
  · exact Or.inr (key.2 e)
/-- 推出0≤matOnePt a N f g -/
theorem valNonneg152 (ha: ∀ v, Even (a v)) (h:IsMaxSet a N f g):0 ≤ matOnePt a N f g := by
  obtain ⟨f₀, g₀, h₀, h0⟩ := isMaxBd a ha N
  exact h0.trans (h.2 f₀ g₀ h₀.1)
/-- 整数运算得IsMaxSet a N f g -/
theorem isMaxSet (ha: ∀ v, Even (a v)) (h:IsCoprime f g) (hp:0 < matOnePt a N f g):IsMaxSet a N f g := by
  obtain ⟨G, hG⟩ := mul804 ha N
  refine ⟨h, fun f' g' h' => ?_⟩
  have h1 := hG f g h
  have h2 := hG f' g' h'
  omega
/-- 验证差满足onePt4 -/
theorem mulInlLe (ha: ∀ v, Even (a v)) (h:IsMaxSet a N f g) (h':IsCoprime f' g') :
    onePt4 f g = onePt4 f' g' ∨ matOnePt a N f' g' ≤ -matOnePt a N f g := by
  obtain ⟨G, hG⟩ := mul804 ha N
  have h0 := valNonneg152 ha h
  have h1 := hG f g h.1
  have h2 := hG f' g' h'
  have h3 := h.2 f' g' h'
  by_cases hp:0 < matOnePt a N f' g'
  · exact Or.inl (mulIsIffEq h.1 h' (mul183 ha h.1 h' (by omega) hp))
  · right
    omega
/-- 推出onePt4 f g=onePt4 f' g' -/
theorem resolveRightEq (ha: ∀ v, Even (a v)) (h:IsMaxSet a N f g) (h':IsCoprime f' g')
    (hp:0 < matOnePt a N f' g'):onePt4 f g = onePt4 f' g' := by
  have h0 := valNonneg152 ha h
  exact (mulInlLe ha h h').resolve_right (by omega)
/-- 用上确界定义sSupIsCoprime -/
def sSupIsCoprime (a:OnePoint k → ℕ) (N:Finset (OnePoint k)):ℤ :=
  sSup {x | ∃ f g:k[X], IsCoprime f g ∧ matOnePt a N f g = x}
/-- 把sSupIsCoprime化为matOnePt -/
theorem isGreatestSupEqEq (h:IsMaxSet a N f g):sSupIsCoprime a N = matOnePt a N f g := by
  refine IsGreatest.csSup_eq ⟨⟨f, g, h.1, rfl⟩, ?_⟩
  rintro _ ⟨f', g', h', rfl⟩
  exact h.2 f' g' h'
/-- 用和式控制两项之差 -/
theorem haAbsLe {a':OnePoint k → ℕ} (ha: ∀ v, Even (a v)) (ha': ∀ v, Even (a' v)) :
    |sSupIsCoprime a N-sSupIsCoprime a' N| ≤ ∑ v ∈ N, |(a v:ℤ)-a' v| := by
  obtain ⟨f, g, h, -⟩ := isMaxBd a ha N
  obtain ⟨f', g', h', -⟩ := isMaxBd a' ha' N
  have h1 := abs_le.1 (subRightDistrib a a' N f g)
  have h2 := abs_le.1 (subRightDistrib a a' N f' g')
  have h3 := h.2 f' g' h'.1
  have h4 := h'.2 f g h.1
  rw [isGreatestSupEqEq h, isGreatestSupEqEq h', abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
/-- 分类时用和式控制matOnePt -/
theorem sumBd36 (a:OnePoint k → ℕ) (N:Finset (OnePoint k)) (f g:k[X]) :
    matOnePt a N f g ≤ ∑ v ∈ N, (a v:ℤ) := by
  have h: ∑ v ∈ N, stepBd2 (a v) (id v) (id v) f g ≤ ∑ v ∈ N, (a v:ℤ) := by
    refine Finset.sum_le_sum fun v _ => ?_
    unfold stepBd2
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  unfold matOnePt stepOnePt
  omega
end SubmoduleUnivCondition
section Expand
variable {k:Type} [Field k]
/-- 将maxDeg值化为q*maxDeg f g -/
theorem expandEqMul2 (q:ℕ) (f g:k[X]):maxDeg (expand k q f) (expand k q g) = q*maxDeg f g := by
  simp only [maxDeg, natDegree_expand, mul_comm _ q, mul_max]
/-- 归纳证elimVAdd与expand换序 -/
theorem expand4 (q:ℕ) (l:OnePoint k) (f g:k[X]) :
    elimVAdd l (expand k q f) (expand k q g) = expand k q (elimVAdd l f g) := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v => simp [elimVAdd]
/-- 分类，将rootMultiplicity化为积 -/
theorem rootMult2 (v:k) (q:k[X]) {n:ℕ} (hn:n ≠ 0) :
    rootMultiplicity v (q^n) = n*rootMultiplicity v q := by
  classical
  by_cases hq:q = 0
  · simp [hq, hn]
  rw [← count_roots, roots_pow, Multiset.count_nsmul, count_roots]
variable {p:ℕ} [Fact p.Prime]
/-- 归纳，将vAdd值化为p*vAdd b D q -/
theorem vAdd22 (b:OnePoint (ZMod p)) (D:ℕ) (q:(ZMod p)[X]) :
    vAdd b (p*D) (expand _ p q) = p*vAdd b D q := by
  induction b using OnePoint.rec with
  | infty => simp [vAdd, natDegree_expand, Nat.mul_sub, mul_comm p q.natDegree]
  | coe v =>
    change rootMultiplicity v _ = p*rootMultiplicity v q
    rw [ZMod.expand_card, rootMult2 v q (Fact.out:p.Prime).ne_zero]
/-- 分类，将stepBd2化为积 -/
theorem stepBdE4 (a:ℕ) (b l:OnePoint (ZMod p)) (f g:(ZMod p)[X]) :
    stepBd2 (p*a) b l (expand _ p f) (expand _ p g) = p*stepBd2 a b l f g := by
  have hp:0 < p := (Fact.out:p.Prime).pos
  unfold stepBd2
  rw [expand4, expandEqMul2, vAdd22]
  simp only [expand_eq_zero hp]
  split_ifs
  · push_cast
    rfl
  · rw [mul_min_of_nonneg _ _ (Int.natCast_nonneg p)]
    push_cast
    congr 1
    ring
/-- 环化简，将matOnePt化为积 -/
theorem expandEqMul (a:OnePoint (ZMod p) → ℕ) (N:Finset (OnePoint (ZMod p))) (f g:(ZMod p)[X]) :
    matOnePt (fun v => p*a v) N (expand _ p f) (expand _ p g) = p*matOnePt a N f g := by
  simp only [matOnePt, stepOnePt, stepBdE4, expandEqMul2, mul_sub, Finset.mul_sum]
  push_cast
  ring
/-- 归纳，将onePt4值化为onePt4 f g -/
theorem expandE2 (f g:(ZMod p)[X]):onePt4 (expand _ p f) (expand _ p g) = onePt4 f g := by
  have hp:0 < p := (Fact.out:p.Prime).pos
  funext s
  induction s using OnePoint.rec with
  | infty => simp [onePt4, expandEqMul2, coeff_expand_mul' hp]
  | coe v => simp [onePt4, expand_eval, ZMod.pow_card]
/-- 分情形传递NatVAdd条件 -/
theorem expandGt {ι:Type} {n:ι → ℕ} {N:Finset ι} {b l:ι → OnePoint (ZMod p)} {D:ℕ}
    {x y:(ZMod p)[X]} (h:NatVAdd n N b l D x y) :
    NatVAdd (fun v => p*n v) N b l (p*D) (expand _ p x) (expand _ p y) := by
  obtain ⟨hx, hy, h⟩ := h
  refine ⟨?_, ?_, fun v hvAux => ?_⟩
  · rw [natDegree_expand, mul_comm]
    exact Nat.mul_le_mul_left p hx
  · rw [natDegree_expand, mul_comm]
    exact Nat.mul_le_mul_left p hy
  · rw [expand4, vAdd22]
    rcases h v hvAux with h | h
    · left
      rw [h, map_zero]
    · right
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left p h
/-- 归纳，把elimSplit化为expand -/
theorem mulEqExpand {ι:Type} (n:ι → ℕ) (N:Finset ι) (b:ι → OnePoint (ZMod p)) :
    elimSplit (fun v => p*n v) N b = expand _ p (elimSplit n N b) := by
  rw [ZMod.expand_card, elimSplit, elimSplit, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  induction b v using OnePoint.rec with
  | infty => simp
  | coe c =>
    simp only [OnePoint.elim_some, ← pow_mul]
    congr 1
    ring
/-- 用mul_pos推出IsMaxSet -/
theorem isMaxGtExpand {a:OnePoint (ZMod p) → ℕ} (ha: ∀ v, Even (a v)) {N:Finset (OnePoint (ZMod p))}
    {f g:(ZMod p)[X]} (h:IsMaxSet a N f g):IsMaxSet (fun v => p*a v) N (expand _ p f) (expand _ p g) := by
  have hp:(0:ℤ) < p := Int.natCast_pos.2 (Fact.out:p.Prime).pos
  have hfg:IsCoprime (expand _ p f) (expand _ p g) := h.1.map (expand (ZMod p) p).toRingHom
  rcases (valNonneg152 ha h).lt_or_eq with h0 | h0
  · refine isMaxSet (fun v => (ha v).mul_left p) hfg ?_
    rw [expandEqMul]
    exact mul_pos hp h0
  refine ⟨hfg, fun f' g' h' => ?_⟩
  rw [expandEqMul, ← h0, mul_zero]
  obtain ⟨G, x, y, x', y', hG, hs, hs', hd⟩ := sum46 (fun v => a v/2) N id id (Set.injOn_id _)
  have hG0Aux:G = 0 := by
    have key := mulBd33 (Set.injOn_id _) hG hs hs' hd h.1
    rw [mulEqA6 ha] at key
    unfold matOnePt at h0
    by_cases e:f*y = g*x
    · have := key.1 e
      omega
    · have := key.2 e
      omega
  subst hG0Aux
  have he := expandGt hs
  have heAux := expandGt hs'
  simp only [Nat.sub_zero, Nat.add_zero, Finset.mul_sum] at he heAux
  have hd':expand _ p x*expand _ p y'-expand _ p y*expand _ p x' =
      elimSplit (fun v => p*(a v/2)) N id := by
    rw [mulEqExpand, ← hd, map_sub, map_mul, map_mul]
  have key := mulBd33 (G := 0) (Set.injOn_id _) (Nat.zero_le _) he heAux hd' h'
  have ha2Aux:(fun v => 2*(p*(a v/2))) = fun v => p*a v := funext fun v => by
    rw [mul_left_comm, Nat.two_mul_div_two_of_even (ha v)]
  rw [ha2Aux] at key
  by_cases e:f'*expand _ p y = g'*expand _ p x
  · exact (key.1 e).le.trans (by simp)
  · exact (key.2 e).trans (by simp)
end Expand
end APF.ResGeo.ExpandEven
end
end

/- P.M54024 -/
section
open Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.ExpandEven
variable {p:ℕ} [Fact p.Prime] {N:Finset (OnePoint (ZMod p))} {a a':OnePoint (ZMod p) → ℕ}
  {f g:(ZMod p)[X]}
section ContainsSpecialLinearTopCondition
/-- 对j归纳，将matOnePt化为积 -/
theorem expandEqPow (a:OnePoint (ZMod p) → ℕ) (N:Finset (OnePoint (ZMod p))) (f g:(ZMod p)[X])
    (j:ℕ):matOnePt (fun v => p^j*a v) N (expand _ (p^j) f) (expand _ (p^j) g) =
      p^j*matOnePt a N f g := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := expandEqMul (fun v => p^j*a v) N (expand _ (p^j) f) (expand _ (p^j) g)
    simp only [expand_expand, ← mul_assoc, ← pow_succ', ih] at h
    exact h
/-- 归纳，将onePt4值化为onePt4 f g -/
theorem expandE (f g:(ZMod p)[X]) (j:ℕ) :
    onePt4 (expand _ (p^j) f) (expand _ (p^j) g) = onePt4 f g := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', ← expand_expand, ← expand_expand, expandE2, ih]
/-- 用h推出IsMaxSet -/
theorem isMaxGtExpand2 (ha: ∀ v, Even (a v)) (h:IsMaxSet a N f g) (j:ℕ) :
    IsMaxSet (fun v => p^j*a v) N (expand _ (p^j) f) (expand _ (p^j) g) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have h := isMaxGtExpand (fun v => (ha v).mul_left (p^j)) ih
    simp only [expand_expand, ← mul_assoc, ← pow_succ'] at h
    exact h
/-- 将sSupIsCoprime化为积 -/
theorem pow231 (ha: ∀ v, Even (a v)) (j:ℕ):sSupIsCoprime (fun v => p^j*a v) N = p^j*sSupIsCoprime a N := by
  obtain ⟨f, g, h, -⟩ := isMaxBd a ha N
  rw [isGreatestSupEqEq (isMaxGtExpand2 ha h j), expandEqPow, isGreatestSupEqEq h]
end ContainsSpecialLinearTopCondition
section metDist
/-- 用(p:ℝ)^e控制0:ℝ -/
theorem powBd2 (e:ℕ):(0:ℝ) < (p:ℝ)^e := pow_pos (Nat.cast_pos.2 (Fact.out:p.Prime).pos) e
/-- 用和式控制两项之差 -/
theorem absPosAbsDiv {x y:ℤ} {e j:ℕ}
    (h: |x-p^j*y| ≤ ∑ v ∈ N, |(a' v:ℤ)-((p^j*a v:ℕ):ℤ)|) :
    |(x:ℝ)/p^(e+j)-y/p^e| ≤ ∑ v ∈ N, |(a' v:ℝ)/p^(e+j)-a v/p^e| := by
  have he := powBd2 (p := p) e
  have hj := powBd2 (p := p) j
  have hs: ∀ s t:ℝ, |s/p^(e+j)-t/p^e| = |s-p^j*t| / p^(e+j) := fun s t => by
    rw [← abs_of_pos (powBd2 (p := p) (e+j)), ← abs_div, abs_of_pos (powBd2 (p := p) (e+j)), pow_add]
    congr 1
    field_simp
  simp only [hs, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (powBd2 _).le
  exact_mod_cast h
/-- 用和式控制两项之差 -/
theorem haLeft (ha: ∀ v, Even (a v)) (ha': ∀ v, Even (a' v)) (e j:ℕ) :
    |(sSupIsCoprime a' N:ℝ)/p^(e+j)-sSupIsCoprime a N/p^e| ≤
      ∑ v ∈ N, |(a' v:ℝ)/p^(e+j)-a v/p^e| := by
  refine absPosAbsDiv ?_
  rw [← pow231 ha j]
  exact haAbsLe ha' fun v => (ha v).mul_left _
/-- 用和式控制两项之差 -/
theorem expandA (a a':OnePoint (ZMod p) → ℕ) (f g:(ZMod p)[X]) (e j:ℕ) :
    |(matOnePt a' N (expand _ (p^j) f) (expand _ (p^j) g):ℝ)/p^(e+j)-matOnePt a N f g/p^e| ≤
      ∑ v ∈ N, |(a' v:ℝ)/p^(e+j)-a v/p^e| := by
  refine absPosAbsDiv ?_
  rw [← expandEqPow]
  exact subRightDistrib _ _ N _ _
end metDist
section Weights
variable (ω:OnePoint (ZMod p) → ℝ≥0)
omit [Fact p.Prime] in
/-- 推出Even (wt p ω e v) -/
theorem evenA (e:ℕ) (v:OnePoint (ZMod p)):Even (wt p ω e v) := even_two_mul _
/-- 用ω v控制商 -/
theorem eNNRealLeMul (e:ℕ) (v:OnePoint (ZMod p)):(wt p ω e v:ℝ)/p^e ≤ ω v := by
  have h:((⌊(p:ℝ≥0)^e*ω v/2⌋₊ : ℝ≥0):ℝ) ≤ ((p:ℝ≥0)^e*ω v/2:ℝ≥0) :=
    NNReal.coe_le_coe.2 (Nat.floor_le zero_le)
  rw [div_le_iff₀ (powBd2 e), wt]
  push_cast at h ⊢
  linarith
/-- 用商控制差 -/
theorem powBd504 (e:ℕ) (v:OnePoint (ZMod p)):(ω v:ℝ)-2/p^e ≤ (wt p ω e v:ℝ)/p^e := by
  have h:(((p:ℝ≥0)^e*ω v/2:ℝ≥0):ℝ) < ((⌊(p:ℝ≥0)^e*ω v/2⌋₊ + 1:ℝ≥0):ℝ) :=
    NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one _)
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (powBd2 e), wt]
  push_cast at h ⊢
  linarith
/-- 点与超平面中极限为零 -/
theorem tendstoPeriodic (c:ℝ):Tendsto (fun e:ℕ => c/(p:ℝ)^e) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out:p.Prime).one_lt))
/-- 由sub推得tendstoGtTop42 -/
theorem tendstoGtTop42 (v:OnePoint (ZMod p)):Tendsto (fun e => (wt p ω e v:ℝ)/p^e) atTop (𝓝 (ω v)) := by
  have h:Tendsto (fun e:ℕ => (ω v:ℝ)-2/p^e) atTop (𝓝 (ω v)) := by
    simpa using tendsto_const_nhds.sub (tendstoPeriodic (p := p) 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds (fun e => powBd504 ω e v) fun e => eNNRealLeMul ω e v
omit [Fact p.Prime] in
/-- 逐点，将wt值化为wt p ω (e+1) -/
theorem sm176 (e:ℕ):wt p (fun v => p*ω v) e = wt p ω (e+1) := by
  funext v
  simp only [wt, pow_succ, mul_assoc]
/-- 验证tendstoGtLam6 -/
theorem tendstoGtLam6 (e:ℕ):Tendsto (fun j => e+j) atTop atTop :=
  tendsto_atTop_mono (fun j => Nat.le_add_left j e) tendsto_id
/-- 证明和式的收敛性 -/
theorem tendstoGtTop83 (c:OnePoint (ZMod p) → ℝ) (e:ℕ) :
    Tendsto (fun j => ∑ v ∈ N, |(wt p ω (e+j) v:ℝ)/p^(e+j)-c v|) atTop
      (𝓝 (∑ v ∈ N, |(ω v:ℝ)-c v|)) := by
  refine tendsto_finsetSum _ fun v _ => Tendsto.abs (Tendsto.sub_const ?_ _)
  exact (tendstoGtTop42 ω v).comp (tendstoGtLam6 e)
/-- 证明和式的收敛性 -/
theorem tendstoGtTop40 (ω':OnePoint (ZMod p) → ℝ≥0) :
    Tendsto (fun e => ∑ v ∈ N, |(wt p ω e v:ℝ)/p^e-(wt p ω' e v:ℝ)/p^e|) atTop
      (𝓝 (∑ v ∈ N, |(ω v:ℝ)-ω' v|)) :=
  tendsto_finsetSum _ fun v _ => ((tendstoGtTop42 ω v).sub (tendstoGtTop42 ω' v)).abs
end Weights
section Limit
variable (ω:OnePoint (ZMod p) → ℝ≥0)
/-- 选取δ满足Tendsto -/
theorem tendstoGtTop32 (N:Finset (OnePoint (ZMod p))) :
    ∃ δ:ℝ≥0, Tendsto (fun e => (sSupIsCoprime (wt p ω e) N:ℝ)/p^e) atTop (𝓝 δ) := by
  have hc:CauchySeq fun e => (sSupIsCoprime (wt p ω e) N:ℝ)/p^e := by
    refine cauchySeq_of_le_tendsto_0' (fun e => (N.card*2:ℝ)/p^e) (fun e m hm => ?_) (tendstoPeriodic _)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [dist_comm, Real.dist_eq]
    refine (haLeft (evenA ω e) (evenA ω (e+j)) e j).trans ?_
    rw [mul_div_assoc, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun v _ => abs_le.2 ?_
    have h2:(2:ℝ)/p^(e+j) ≤ 2/p^e :=
      div_le_div_of_nonneg_left zero_le_two (powBd2 e)
        (pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out:p.Prime).one_le) hm)
    constructor <;> linarith [eNNRealLeMul ω e v, powBd504 ω e v, eNNRealLeMul ω (e+j) v, powBd504 ω (e+j) v]
  obtain ⟨δ, hδ⟩ := cauchySeq_tendsto_of_complete hc
  have h0:0 ≤ δ := by
    refine ge_of_tendsto' hδ fun e => div_nonneg ?_ (powBd2 e).le
    obtain ⟨f, g, h, h0⟩ := isMaxBd _ (evenA ω e) N
    rw [isGreatestSupEqEq h]
    exact_mod_cast h0
  exact ⟨⟨δ, h0⟩, hδ⟩
/-- 线性组合证明atTop26 -/
theorem atTop26 (h:IsCoprime f g) {e:ℕ}
    (hlt: ∑ v ∈ N, |(ω v:ℝ)-a v/p^e| < matOnePt a N f g/p^e) {F G:ℕ → (ZMod p)[X]}
    (hFG: ∀ m, IsMaxSet (wt p ω m) N (F m) (G m)): ∀ᶠ m in atTop, onePt4 (F m) (G m) = onePt4 f g := by
  obtain ⟨j₀, hMulLeAdd⟩ := eventually_atTop.1 ((tendstoGtTop83 ω _ e).eventually_lt_const hlt)
  refine eventually_atTop.2 ⟨e+j₀, fun m hm => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_self_add.trans hm)
  have h1 := hMulLeAdd j (by omega)
  have h2 := (abs_le.1 (expandA (N := N) a (wt p ω (e+j)) f g e j)).1
  have h3:(0:ℝ) < (matOnePt (wt p ω (e+j)) N (expand _ (p^j) f) (expand _ (p^j) g):ℝ)/p^(e+j) := by
    linarith
  rw [← expandE f g j]
  refine resolveRightEq (evenA ω _) (hFG _) (h.map (expand (ZMod p) (p^j)).toRingHom) ?_
  exact_mod_cast (div_pos_iff_of_pos_right (powBd2 _)).1 h3
/-- 化简证使onePt4与φ相等 -/
theorem zMod73 {δ:ℝ} (hδ:Tendsto (fun e => (sSupIsCoprime (wt p ω e) N:ℝ)/p^e) atTop (𝓝 δ))
    (h0:0 < δ): ∃ φ, ∀ F G:ℕ → (ZMod p)[X], (∀ m, IsMaxSet (wt p ω m) N (F m) (G m)) →
      ∀ᶠ m in atTop, onePt4 (F m) (G m) = φ := by
  have hz:Tendsto (fun e => ∑ v ∈ N, |(ω v:ℝ)-wt p ω e v/p^e|) atTop (𝓝 0) := by
    simpa [abs_sub_comm] using tendstoGtTop83 (N := N) ω (fun v => ω v) 0
  obtain ⟨e, he⟩ := (hz.eventually_lt hδ h0).exists
  obtain ⟨f, g, h, -⟩ := isMaxBd _ (evenA ω e) N
  rw [isGreatestSupEqEq h] at he
  exact ⟨onePt4 f g, fun F G hFG => atTop26 ω h.1 he hFG⟩
/-- 选取F满足IsMaxSet -/
theorem zGtSubMem (N:Finset (OnePoint (ZMod p))) :
    ∃ F G:ℕ → (ZMod p)[X], ∀ m, IsMaxSet (wt p ω m) N (F m) (G m) := by
  choose F G h _ using fun m => isMaxBd _ (evenA ω m) N
  exact ⟨F, G, h⟩
end Limit
end APF.ResGeo.ExpandEven
end
end

/- P.M64846 -/
section
open Polynomial
open scoped BigOperators
noncomputable section
namespace APF.ResGeo.OnePtInfty
variable {k:Type} [Field k]
/-- 推出elimVAdd OnePoint.infty f g=f -/
@[simp] theorem elimEqF (f g:k[X]):elimVAdd OnePoint.infty f g = f := rfl
/-- 将elimVAdd值化为g-C v*f -/
@[simp] theorem elimVEqMul (v:k) (f g:k[X]):elimVAdd (v:OnePoint k) f g = g-C v*f := rfl
/-- 将vAdd值化为D-q.natDegree -/
@[simp] theorem vEqDeg (D:ℕ) (q:k[X]):vAdd OnePoint.infty D q = D-q.natDegree := rfl
/-- 按定义，把vAdd化为根重数 -/
@[simp] theorem vEqMult (v:k) (D:ℕ) (q:k[X]):vAdd (v:OnePoint k) D q = rootMultiplicity v q := rfl
/-- 推出f.natDegree≤maxDeg f g -/
theorem natBd3 (f g:k[X]):f.natDegree ≤ maxDeg f g := le_max_left _ _
/-- 推出g.natDegree≤maxDeg f g -/
theorem natBd2 (f g:k[X]):g.natDegree ≤ maxDeg f g := le_max_right _ _
/-- 归纳时用maxDeg f g控制次数 -/
theorem natBd5 (l:OnePoint k) (f g:k[X]):(elimVAdd l f g).natDegree ≤ maxDeg f g := by
  induction l using OnePoint.rec with
  | infty => exact natBd3 f g
  | coe v =>
    refine (natDegree_sub_le _ _).trans (max_le (natBd2 f g) ?_)
    exact (natDegree_C_mul_le _ _).trans (natBd3 f g)
/-- 对v归纳得∑v∈N,vAdd v D q≤D -/
theorem vAddLe {D:ℕ} {q:k[X]} (hq:q ≠ 0) (hD:q.natDegree ≤ D) (N:Finset (OnePoint k)) :
    ∑ v ∈ N, vAdd v D q ≤ D := by
  classical
  let S:Finset (OnePoint k) := q.roots.toFinset.map ⟨(↑), OnePoint.coe_injective⟩
  have hS:OnePoint.infty ∉ S := by simp [S]
  have h₁: ∑ v ∈ N, vAdd v D q ≤ ∑ v ∈ insert OnePoint.infty S, vAdd v D q := by
    refine Finset.sum_le_sum_of_ne_zero fun v _ hvAux => ?_
    induction v using OnePoint.rec with
    | infty => exact Finset.mem_insert_self _ _
    | coe v =>
      refine Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨v, ?_, rfl⟩)
      rw [Multiset.mem_toFinset, mem_roots hq]
      exact (rootMultiplicity_pos hq).1 (Nat.pos_of_ne_zero hvAux)
  have h₂: ∑ v ∈ S, vAdd v D q = q.roots.card := by
    rw [Finset.sum_map, ← Multiset.toFinset_sum_count_eq]
    exact Finset.sum_congr rfl fun v _ => (count_roots q).symm
  rw [Finset.sum_insert hS, h₂, vEqDeg] at h₁
  have := card_roots' q
  omega
/-- 化简得vAdd v D q≤D -/
theorem vAddLe2 {D:ℕ} {q:k[X]} (hq:q ≠ 0) (hD:q.natDegree ≤ D) (v:OnePoint k):vAdd v D q ≤ D := by
  simpa using vAddLe hq hD {v}
/-- 归纳，将rootMultiplicity化为积 -/
theorem rootMult {q:k[X]} (hq:q ≠ 0) (v:k) (n:ℕ) :
    rootMultiplicity v (q^n) = n*rootMultiplicity v q := by
  induction n with
  | zero => simp [rootMultiplicity_eq_zero]
  | succ n ih => rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hq) hq), ih, Nat.succ_mul]
/-- 推出vAdd v (n*D) (q^n)=n*vAdd v D q -/
theorem vAdd3 {q:k[X]} (hq:q ≠ 0) (v:OnePoint k) (D n:ℕ) :
    vAdd v (n*D) (q^n) = n*vAdd v D q := by
  induction v using OnePoint.rec with
  | infty => rw [vEqDeg, vEqDeg, natDegree_pow, Nat.mul_sub]
  | coe v => exact rootMult hq v n
/-- 推出maxDeg (f^n) (g^n)=n*maxDeg f g -/
theorem powEqMul12 (f g:k[X]) (n:ℕ):maxDeg (f^n) (g^n) = n*maxDeg f g := by
  rw [maxDeg, maxDeg, natDegree_pow, natDegree_pow, Nat.mul_max_mul_left]
/-- 对l归纳得maxDeg f g=0 -/
theorem valEqZero142 {f g:k[X]} (h:IsCoprime f g) {l:OnePoint k} (hl:elimVAdd l f g = 0) :
    maxDeg f g = 0 := by
  induction l using OnePoint.rec with
  | infty =>
    obtain rfl:f = 0 := hl
    rw [maxDeg, natDegree_eq_zero_of_isUnit (isCoprime_zero_left.1 h)]
    rfl
  | coe v =>
    obtain rfl:g = C v*f := sub_eq_zero.1 hl
    have hf:f.natDegree = 0 := natDegree_eq_zero_of_isUnit (h.isUnit_of_dvd (dvd_mul_left _ _))
    have := natDegree_C_mul_le v f
    rw [maxDeg]
    omega
/-- 对l归纳得l=l' -/
theorem lId5 {f g:k[X]} (h:IsCoprime f g) {l l':OnePoint k} (hl:elimVAdd l f g = 0)
    (hl':elimVAdd l' f g = 0):l = l' := by
  have hNeA: ¬ (f = 0 ∧ g = 0) := fun e => not_isCoprime_zero_zero (e.1 ▸ e.2 ▸ h)
  induction l using OnePoint.rec with
  | infty =>
    induction l' using OnePoint.rec with
    | infty => rfl
    | coe w => exact absurd ⟨hl, by simpa [show f = 0 from hl] using hl'⟩ hNeA
  | coe v =>
    induction l' using OnePoint.rec with
    | infty => exact absurd ⟨hl', by simpa [show f = 0 from hl'] using hl⟩ hNeA
    | coe w =>
      have e:g = C v*f := sub_eq_zero.1 hl
      have e':g = C w*f := sub_eq_zero.1 hl'
      have hf:f ≠ 0 := fun h0 => hNeA ⟨h0, by simp [e, h0]⟩
      rw [C_injective (mul_right_cancel₀ hf (e.symm.trans e'))]
/-- 把stepBd2化为最小值 -/
theorem stepEqMin (a:ℕ) (b l:OnePoint k) {f g:k[X]} (hl:elimVAdd l f g ≠ 0) :
    stepBd2 a b l f g = min (a:ℤ) (2*vAdd b (maxDeg f g) (elimVAdd l f g)-a) := ite_eq_right hl
/-- 分类得stepBd2 a b l f g≤a -/
theorem stepLeA (a:ℕ) (b l:OnePoint k) (f g:k[X]):stepBd2 a b l f g ≤ a := by
  unfold stepBd2
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _
/-- 用(2-N.card)*a控制matOnePt -/
theorem cardBd52 (a:ℕ) (N:Finset (OnePoint k)) {f g:k[X]} (h:IsCoprime f g)
    (hD:maxDeg f g = 0):matOnePt (fun _ => a) N f g ≤ (2-N.card)*a := by
  classical
  have hc: ∀ v ∈ N, stepBd2 a v v f g ≤ (if elimVAdd v f g = 0 then 2*(a:ℤ) else 0)-a := by
    intro v _
    split_ifs with hvAux
    · linarith [stepLeA a v v f g]
    · have := vAddLe2 hvAux (natBd5 v f g) v
      rw [stepEqMin a v v hvAux]
      refine (min_le_right _ _).trans ?_
      omega
  have hcard:(N.filter fun v => elimVAdd v f g = 0).card ≤ 1 :=
    Finset.card_le_one.2 fun v hvAux w hw =>
      lId5 h (Finset.mem_filter.1 hvAux).2 (Finset.mem_filter.1 hw).2
  have hs := Finset.sum_le_sum hc
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
    nsmul_eq_mul] at hs
  have hcardA:((N.filter fun v => elimVAdd v f g = 0).card:ℤ) ≤ 1 := by exact_mod_cast hcard
  have ha:(0:ℤ) ≤ a := Int.natCast_nonneg a
  simp only [matOnePt, stepOnePt, id, hD]
  nlinarith
/-- 将matOnePt展开为有限和 -/
theorem minE2 (a:ℕ) (N:Finset (OnePoint k)) {f g:k[X]} (h:IsCoprime f g) (hD:maxDeg f g ≠ 0) :
    matOnePt (fun _ => a) N f g =
      ∑ v ∈ N, min (a:ℤ) (2*vAdd v (maxDeg f g) (elimVAdd v f g)-a)-2*maxDeg f g := by
  simp only [matOnePt, stepOnePt, id]
  congr 1
  exact Finset.sum_congr rfl fun v _ => stepEqMin a v v fun e => hD (valEqZero142 h e)
/-- 用maxDeg f g控制vAdd -/
theorem vAddBd {f g:k[X]} (h:IsCoprime f g) (hD:maxDeg f g ≠ 0) (v:OnePoint k) :
    vAdd v (maxDeg f g) (elimVAdd v f g) ≤ maxDeg f g :=
  vAddLe2 (fun e => hD (valEqZero142 h e)) (natBd5 v f g) v
/-- 用差控制matOnePt -/
theorem cardBd92 (a:ℕ) (N:Finset (OnePoint k)) {f g:k[X]} (h:IsCoprime f g) (hD:maxDeg f g ≠ 0) :
    matOnePt (fun _ => a) N f g ≤ N.card*min (a:ℤ) (2*maxDeg f g-a)-2*maxDeg f g := by
  rw [minE2 a N h hD, ← nsmul_eq_mul, ← Finset.sum_const]
  refine sub_le_sub_right (Finset.sum_le_sum fun v _ => min_le_min_left _ ?_) _
  have := vAddBd h hD v
  omega
/-- 分类证matOnePt非正 -/
theorem valNonpos7 (a:ℕ) {N:Finset (OnePoint k)} (h2:N.card = 2) {f g:k[X]}
    (h:IsCoprime f g):matOnePt (fun _ => a) N f g ≤ 0 := by
  by_cases hD:maxDeg f g = 0
  · simpa [h2] using cardBd52 a N h hD
  · have := cardBd92 a N h hD
    rw [h2] at this
    omega
end APF.ResGeo.OnePtInfty
end
end

/- P.M65112 -/
section
open Polynomial
open scoped BigOperators
noncomputable section
namespace APF.ResGeo.OnePtInfty
variable {k:Type} [Field k]
/-- g-C c*f换成g不改变wronskian -/
theorem wronskianE (f g:k[X]) (c:k):wronskian f (g-C c*f) = wronskian f g := by
  simp only [wronskian, derivative_sub, derivative_mul, derivative_C]
  ring
/-- 分类时用2*maxDeg f g控制和 -/
theorem wronskianLeMul {f g:k[X]} (hW:wronskian f g ≠ 0) :
    (wronskian f g).natDegree+2 ≤ 2*maxDeg f g := by
  have hlt := natDegree_wronskian_lt_add hW
  have hf := natBd3 f g
  have hg := natBd2 f g
  by_cases hfg:f.natDegree = g.natDegree
  swap
  · omega
  have rEqZero:f ≠ 0 := fun e => hW (by simp [e])
  have hg0:g ≠ 0 := fun e => hW (by simp [e])
  have hl:f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 rEqZero
  set c := g.leadingCoeff/f.leadingCoeff with hc
  have hc0:c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.2 hg0) hl
  rw [← wronskianE f g c] at hW ⊢
  have hNeA:g-C c*f ≠ 0 := fun e => hW (by simp [e])
  have hdegAux:(g-C c*f).degree < g.degree := by
    refine degree_sub_lt_left ?_ hg0 ?_
    · rw [degree_C_mul hc0, degree_eq_natDegree rEqZero, degree_eq_natDegree hg0, hfg]
    · rw [leadingCoeff_mul, leadingCoeff_C, hc, div_mul_cancel₀ _ hl]
  have h₁ := natDegree_lt_natDegree hNeA hdegAux
  have h₂ := natDegree_wronskian_lt_add hW
  omega
/-- 归纳时用和控制vAdd -/
theorem vAddBd4 {f g:k[X]} (hW:wronskian f g ≠ 0) (v:OnePoint k) :
    vAdd v (maxDeg f g) (elimVAdd v f g) ≤ vAdd v (2*maxDeg f g-2) (wronskian f g)+1 := by
  induction v using OnePoint.rec with
  | infty =>
    have hlt := natDegree_wronskian_lt_add hW
    have hg := natBd2 f g
    have hf := natBd3 f g
    simp only [vEqDeg, elimEqF]
    omega
  | coe v =>
    simp only [vEqMult, elimVEqMul]
    set q := g-C v*f with hq
    set o := rootMultiplicity v q
    have h₁:(X-C v)^o ∣ q := pow_rootMultiplicity_dvd q v
    have h₂:(X-C v)^(o-1) ∣ derivative q := pow_sub_one_dvd_derivative_of_pow_dvd h₁
    have h₃:(X-C v)^(o-1) ∣ q := (pow_dvd_pow _ (Nat.sub_le o 1)).trans h₁
    have h₄:(X-C v)^(o-1) ∣ wronskian f g := by
      rw [← wronskianE f g v, ← hq]
      exact dvd_sub (h₂.mul_left _) (h₃.mul_left _)
    have := (le_rootMultiplicity_iff hW).2 h₄
    omega
/-- 用和控制和式 -/
theorem vLeCard {f g:k[X]} (hW:wronskian f g ≠ 0) (N:Finset (OnePoint k)) :
    ∑ v ∈ N, vAdd v (maxDeg f g) (elimVAdd v f g)+2 ≤ 2*maxDeg f g+N.card := by
  have hdegAux := wronskianLeMul hW
  have h₁ := vAddLe hW (D := 2*maxDeg f g-2) (by omega) N
  have h₂ := Finset.sum_le_sum fun v (_:v ∈ N) => vAddBd4 hW v
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h₂
  omega
/-- 对v归纳得g=f*X -/
theorem gEqMul2 {f g:k[X]} (hD:maxDeg f g = 1) {N:Finset (OnePoint k)} (h3:N.card = 3)
    (hfix: ∀ v ∈ N, vAdd v 1 (elimVAdd v f g) ≠ 0):g = f*X := by
  by_contra hNeA
  have hq:g-f*X ≠ 0 := sub_ne_zero.2 hNeA
  have hf := natBd3 f g
  have hg := natBd2 f g
  have hdegAux:(g-f*X).natDegree ≤ max g.natDegree (f.natDegree+1) :=
    (natDegree_sub_le _ _).trans (max_le_max le_rfl (natDegree_mul_le.trans (by simp)))
  have h₁ := vAddLe hq (D := 2) (by omega) N
  have h₂: ∀ v ∈ N, 1 ≤ vAdd v 2 (g-f*X) := by
    intro v hvAux
    have hv' := hfix v hvAux
    induction v using OnePoint.rec with
    | infty =>
      simp only [vEqDeg, elimEqF] at hv' ⊢
      omega
    | coe v =>
      simp only [vEqMult, elimVEqMul] at hv' ⊢
      have oneLeExpExp:(g-C v*f).IsRoot v := by
        by_contra hr
        exact hv' (rootMultiplicity_eq_zero hr)
      refine (rootMultiplicity_pos hq).2 ?_
      simpa [mul_comm] using oneLeExpExp
  have h₃ := Finset.sum_le_sum h₂
  rw [Finset.sum_const, h3] at h₃
  simp only [smul_eq_mul] at h₃
  omega
end APF.ResGeo.OnePtInfty
end
end

/- P.M57807 -/
section
open Polynomial
noncomputable section
namespace APF.ResGeo.NatLeOnePt
variable {k k':Type} [Field k] [Field k'] (φ:k →+* k')
/-- 化简证映射保持maxDeg -/
theorem onePtEq (f g:k[X]):maxDeg (f.map φ) (g.map φ) = maxDeg f g := by
  simp [maxDeg]
/-- 分情形，把elimVAdd化为映射 -/
theorem elimVAddE (l:OnePoint k) (f g:k[X]):elimVAdd (l.map φ) (f.map φ) (g.map φ) = (elimVAdd l f g).map φ := by
  cases l <;> simp [elimVAdd]
/-- 分情形证映射保持vAdd -/
theorem vAdd7 (b:OnePoint k) (D:ℕ) (q:k[X]):vAdd (b.map φ) D (q.map φ) = vAdd b D q := by
  cases b
  · simp [vAdd]
  · exact (eq_rootMultiplicity_map φ.injective _).symm
/-- 分类证映射保持stepBd2 -/
theorem stepBdE2 (a:ℕ) (b l:OnePoint k) (f g:k[X]) :
    stepBd2 a (b.map φ) (l.map φ) (f.map φ) (g.map φ) = stepBd2 a b l f g := by
  by_cases h₀:elimVAdd l f g = 0 <;> simp [stepBd2, onePtEq, elimVAddE, vAdd7, h₀]
/-- 分类，把mat3化为映射 -/
theorem algEqChange (x y:k):mat3 (φ x) (φ y) = (mat3 x y).map φ := by
  by_cases hx:x = 0 <;> simp [mat3, hx]
/-- 分情形，把onePt4化为映射 -/
theorem onePtE12 (f g:k[X]) (s:OnePoint k) :
    onePt4 (f.map φ) (g.map φ) (s.map φ) = (onePt4 f g s).map φ := by
  cases s <;> simp [onePt4, onePtEq, algEqChange]
end APF.ResGeo.NatLeOnePt
end
end

/- P.M58930 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
variable {k:Type} [Field k] [DecidableEq k] {ι:Type}
/-- 用系数和定义rangeCoeff9 -/
def rangeCoeff9 (γ:GL (Fin 2) k) (D:ℕ) (q:k[X]):k[X] :=
  ∑ i ∈ Finset.range (D+1), C (q.coeff i)*(C (γ 0 0)*X+C (γ 0 1))^i*(C (γ 1 0)*X+C (γ 1 1))^(D-i)
omit [DecidableEq k] in
/-- 核对rangeCoeff9与midFldGt相等 -/
private theorem rangeCoeff15 (γ:GL (Fin 2) k) (D:ℕ) (q:k[X]):rangeCoeff9 γ D q = NatLeOnePt.midFldGt γ D q :=
  (NatLeOnePt.range13 D q _ _).symm
/-- 化简证rangeCoeff9互素 -/
theorem isCoprimeEqCoeff (γ:GL (Fin 2) k) (a:ι → ℕ) (N:Finset ι) (b l:ι → OnePoint k) {f g:k[X]}
    (h:IsCoprime f g):IsCoprime (rangeCoeff9 γ (maxDeg f g) f) (rangeCoeff9 γ (maxDeg f g) g) ∧
      stepOnePt a N b l (rangeCoeff9 γ (maxDeg f g) f) (rangeCoeff9 γ (maxDeg f g) g) = stepOnePt a N (fun v => γ • b v) l f g ∧
      ∀ s, onePt4 (rangeCoeff9 γ (maxDeg f g) f) (rangeCoeff9 γ (maxDeg f g) g) s = onePt4 f g (γ • s) := by
  simp only [rangeCoeff15]
  refine ⟨NatLeOnePt.isCoprime2 γ h, ?_, NatLeOnePt.powNeZeroEq γ h⟩
  simp only [stepOnePt, NatLeOnePt.stepBdE3 γ _ _ _ h, NatLeOnePt.dIdEq γ h]
/-- 化简证数乘互素 -/
theorem isCoprimeEqAdd (γ:GL (Fin 2) k) (a:ι → ℕ) (N:Finset ι) (b l:ι → OnePoint k) {f g:k[X]}
    (h:IsCoprime f g) :
    IsCoprime (C (γ 1 0)*g+C (γ 1 1)*f) (C (γ 0 0)*g+C (γ 0 1)*f) ∧
      stepOnePt a N b (fun v => γ • l v) (C (γ 1 0)*g+C (γ 1 1)*f) (C (γ 0 0)*g+C (γ 0 1)*f) =
        stepOnePt a N b l f g ∧
      ∀ s, onePt4 (C (γ 1 0)*g+C (γ 1 1)*f) (C (γ 0 0)*g+C (γ 0 1)*f) s = γ • onePt4 f g s := by
  refine ⟨NatLeOnePt.isCoprime3 γ h, ?_, NatLeOnePt.add192 γ h⟩
  simp only [stepOnePt, NatLeOnePt.stepBdE γ _ _ _ h, NatLeOnePt.add241 γ h]
omit [DecidableEq k] in
/-- 构造stepOnePt所需见证 -/
theorem onePtE22 {k':Type} [Field k'] (φ:k →+* k') (a:ι → ℕ) (N:Finset ι) (b l:ι → OnePoint k)
    (f g:k[X]):stepOnePt a N (fun v => (b v).map φ) (fun v => (l v).map φ) (f.map φ) (g.map φ) = stepOnePt a N b l f g ∧
      ∀ s, onePt4 (f.map φ) (g.map φ) (s.map φ) = (onePt4 f g s).map φ := by
  refine ⟨?_, NatLeOnePt.onePtE12 φ f g⟩
  simp only [stepOnePt, NatLeOnePt.stepBdE2, NatLeOnePt.onePtEq]
end APF.ResGeo
end
end

/- P.M40575 -/
section
open Polynomial
open scoped BigOperators
noncomputable section
namespace APF.ResGeo.OnePtInfty
section General
variable {k:Type} [Field k] [DecidableEq k]
/-- 逐项，将数乘写作onePt4值 -/
theorem onePt47 (γ:GL (Fin 2) k) {N:Finset (OnePoint k)} (hN: ∀ v ∈ N, γ • v ∈ N)
    (hγ: ∀ v ∈ N, γ • γ • v = v) {a:ℕ} (ha:Even a) {f g:k[X]} (h:IsCoprime f g)
    (hpos:0 < matOnePt (fun _ => a) N f g) (s:OnePoint k):γ • onePt4 f g (γ • s) = onePt4 f g s := by
  obtain ⟨h₁, e₁, v₁⟩ := isCoprimeEqCoeff γ (fun _ => a) N id (fun v => γ • v) h
  obtain ⟨h₂, e₂, v₂⟩ := isCoprimeEqAdd γ (fun _ => a) N id (fun v => γ • v) h₁
  set f₁ := rangeCoeff9 γ (maxDeg f g) f
  set g₁ := rangeCoeff9 γ (maxDeg f g) g
  set f₂ := C (γ 1 0)*g₁+C (γ 1 1)*f₁
  set g₂ := C (γ 0 0)*g₁+C (γ 0 1)*f₁
  have e₃:matOnePt (fun _ => a) N f₂ g₂ = stepOnePt (fun _ => a) N id (fun v => γ • γ • v) f₂ g₂ := by
    simp only [matOnePt, stepOnePt, id]
    congr 1
    exact Finset.sum_congr rfl fun v hvAux => by rw [hγ v hvAux]
  have e₄:stepOnePt (fun _ => a) N (fun v => γ • id v) (fun v => γ • v) f g = matOnePt (fun _ => a) N f g := by
    simp only [matOnePt, stepOnePt, id]
    congr 1
    exact Finset.sum_nbij' (fun v => γ • v) (fun v => γ • v) hN hN hγ hγ fun _ _ => rfl
  have e:matOnePt (fun _ => a) N f₂ g₂ = matOnePt (fun _ => a) N f g := by rw [e₃, e₂, e₁, e₄]
  have hValIff := mulIsIffEq h₂ h (mul183 (fun _ => ha) h₂ h (e ▸ hpos) hpos)
  rw [← v₁, ← v₂, hValIff]
/-- 通过mkOfDetNeZero构造matGt2 -/
def matGt2 (h2:(2:k) ≠ 0):GL (Fin 2) k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![4, -12; 1, -4] (by
    rw [Matrix.det_fin_two_of, show (4:k) * -4 - -12*1 = -(2*2) by ring]
    exact neg_ne_zero.2 (mul_ne_zero h2 h2))
/-- 线性组合，将数乘写作t值 -/
theorem matGtEqT (h2:(2:k) ≠ 0) {s t:k} (hs:s ≠ 4) (e:4*s-12 = t*(s-4)) :
    matGt2 h2 • (s:OnePoint k) = t := by
  have hs':s + -4 ≠ 0 := fun e => hs (by linear_combination e)
  rw [OnePoint.smul_some_eq_ite]
  simp only [matGt2, Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, hs', ite_false]
  rw [OnePoint.coe_eq_coe, div_eq_iff hs']
  linear_combination e
/-- 用absurd推出s -/
theorem sE53 (h2:(2:k) ≠ 0) {s:OnePoint k} (hs:matGt2 h2 • s = s) :
    s = (6:k) ∨ s = (2:k) := by
  induction s using OnePoint.rec with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite] at hs
    simp [matGt2] at hs
  | coe s =>
    rw [OnePoint.smul_some_eq_ite] at hs
    simp only [matGt2, Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul] at hs
    split_ifs at hs with h0
    · exact absurd hs (OnePoint.infty_ne_coe s)
    rw [OnePoint.coe_eq_coe, div_eq_iff h0] at hs
    have:(s-6)*(s-2) = 0 := by linear_combination -hs
    rcases mul_eq_zero.1 this with e | e
    · exact Or.inl (by rw [sub_eq_zero.1 e])
    · exact Or.inr (by rw [sub_eq_zero.1 e])
/-- 环化简证核对数乘与3:k相等 -/
theorem matGtE2 (h2:(2:k) ≠ 0):matGt2 h2 • ((0:k):OnePoint k) = (3:k) :=
  matGtEqT h2 (fun e => mul_ne_zero h2 h2 (by linear_combination -e)) (by ring)
/-- 环化简证核对数乘与0:k相等 -/
theorem matGt9 (h2:(2:k) ≠ 0):matGt2 h2 • ((3:k):OnePoint k) = (0:k) :=
  matGtEqT h2 (fun e => one_ne_zero (α := k) (by linear_combination -e)) (by ring)
/-- 环化简证核对数乘与2:k相等 -/
theorem matGt5 (h2:(2:k) ≠ 0):matGt2 h2 • ((2:k):OnePoint k) = (2:k) :=
  matGtEqT h2 (fun e => h2 (by linear_combination -e)) (by ring)
/-- 环化简证核对数乘与6:k相等 -/
theorem matGtE4 (h2:(2:k) ≠ 0):matGt2 h2 • ((6:k):OnePoint k) = (6:k) :=
  matGtEqT h2 (fun e => h2 (by linear_combination e)) (by ring)
end General
variable {p:ℕ} [Fact p.Prime]
/-- 化简证属于oneMod5 p的判据 -/
theorem zModIff10 {v:OnePoint (ZMod p)} :
    v ∈ oneMod5 p ↔ v = (0:ZMod p) ∨ v = (2:ZMod p) ∨ v = (3:ZMod p) := by
  simp only [oneMod5, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨w, rfl | rfl | rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl | rfl) <;> simp
/-- 整数运算证2:ZMod p非零 -/
theorem zNeZero19 (hp:7 ≤ p):(2:ZMod p) ≠ 0 := by
  intro e
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast e))
  omega
/-- 用sE53推出onePt4 -/
theorem zMod83 (hp:7 ≤ p) {a:ℕ} (ha:Even a) {f g:(ZMod p)[X]} (h:IsCoprime f g)
    (hpos:0 < matOnePt (fun _ => a) (oneMod5 p) f g) :
    onePt4 f g ((6:ZMod p):OnePoint _) = (6:ZMod p) ∨
      onePt4 f g ((6:ZMod p):OnePoint _) = (2:ZMod p) := by
  have h2 := zNeZero19 hp
  have hN: ∀ v ∈ oneMod5 p, matGt2 h2 • v ∈ oneMod5 p ∧ matGt2 h2 • matGt2 h2 • v = v := by
    intro v hvAux
    rcases zModIff10.1 hvAux with rfl | rfl | rfl <;> simp [zModIff10, matGtE2, matGt5, matGt9]
  have := onePt47 (matGt2 h2) (fun v hvAux => (hN v hvAux).1) (fun v hvAux => (hN v hvAux).2) ha h hpos (6:ZMod p)
  rw [matGtE4] at this
  exact sE53 h2 this
end APF.ResGeo.OnePtInfty
end
end

/- P.M78635 -/
section
open Polynomial Matrix
noncomputable section
namespace APF.ResGeo.MatNumFld
variable {k k':Type} [Field k] [Field k'] (φ:k →+* k') {ι:Type}
/-- 分情形，把elimVAdd化为映射 -/
theorem elimVAddE (l:OnePoint k) (x y:k[X]):elimVAdd (l.map φ) (x.map φ) (y.map φ) = (elimVAdd l x y).map φ := by
  cases l <;> simp [elimVAdd]
/-- 分情形证映射保持vAdd -/
theorem vAdd7 (b:OnePoint k) (D:ℕ) (q:k[X]):vAdd (b.map φ) D (q.map φ) = vAdd b D q := by
  cases b
  · simp [vAdd]
  · exact (eq_rootMultiplicity_map φ.injective _).symm
/-- 化简证映射保持NatVAdd -/
theorem natLePolyGt {n:ι → ℕ} {N:Finset ι} {b l:ι → OnePoint k} {D:ℕ} {x y:k[X]} (h:NatVAdd n N b l D x y) :
    NatVAdd n N (fun v => (b v).map φ) (fun v => (l v).map φ) D (x.map φ) (y.map φ) := by
  refine ⟨natDegree_map_le.trans h.1, natDegree_map_le.trans h.2.1, fun v hvAux => ?_⟩
  simpa only [elimVAddE, vAdd7, Polynomial.map_eq_zero] using h.2.2 v hvAux
/-- 逐项，把elimSplit化为映射 -/
theorem elimSplitE (n:ι → ℕ) (N:Finset ι) (b:ι → OnePoint k) :
    elimSplit n N (fun v => (b v).map φ) = (elimSplit n N b).map φ := by
  rw [elimSplit, elimSplit, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  cases b v <;> simp
/-- 分类时用matOnePt控制stepOnePt -/
theorem mulBd186 {n:OnePoint k → ℕ} {N:Finset (OnePoint k)} {f g:k[X]}
    (h:IsMaxSet (fun v => 2*n v) N f g) {f' g':k'[X]} (h':IsCoprime f' g') :
    stepOnePt (fun v => 2*n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' ≤ matOnePt (fun v => 2*n v) N f g := by
  obtain ⟨G, x, y, x', y', hG, s, s', hd⟩ := sum46 n N id id (Set.injOn_id _)
  have up:stepOnePt (fun v => 2*n v) N (fun v => v.map φ) (fun v => v.map φ) f' g' ≤ 2*G := by
    have completionE := mulBd33 (Option.map_injective φ.injective).injOn hG (natLePolyGt φ s) (natLePolyGt φ s')
      ((by simp [← hd]:_ = (elimSplit n N id).map φ).trans (elimSplitE φ n N id).symm) h'
    by_cases hparA:f'*y.map φ = g'*x.map φ
    · exact (completionE.1 hparA).le
    · exact (completionE.2 hparA).trans (by omega)
  obtain ⟨f₀, g₀, powMemO, nonneg⟩ := isMaxBd (fun v => 2*n v) (fun v => even_two_mul _) N
  have := h.2 f₀ g₀ powMemO.1
  have completionE := mulBd33 (Set.injOn_id _) hG s s' hd h.1
  rw [← matOnePt] at completionE
  by_cases hparA:f*y = g*x
  · exact up.trans (completionE.1 hparA).ge
  · have := completionE.2 hparA
    omega
/-- 改写核对stepOnePt的等式 -/
theorem equivFinE3 (a:ι → ℕ) (N:Finset ι) (b l:ι → OnePoint k) (f g:k[X]) :
    stepOnePt (fun v => a (N.equivFin.symm v)) Finset.univ (fun v => b (N.equivFin.symm v))
      (fun v => l (N.equivFin.symm v)) f g = stepOnePt a N b l f g := by
  rw [stepOnePt, stepOnePt, ← Finset.sum_coe_sort N, ← N.equivFin.symm.sum_comp]
variable [DecidableEq k']
/-- 选取γ实现数乘等式 -/
theorem onePtE20 [Finite k] [Infinite k']: ∃ (γ:GL (Fin 2) k') (b:OnePoint k → k'),
    ∀ v, γ • (b v:OnePoint k') = v.map φ := by
  obtain ⟨c, hc⟩ := (Set.finite_range φ).exists_notMem
  let γ:GL (Fin 2) k' := GeneralLinearGroup.mkOfDetNeZero !![c, 1; 1, 0] (by simp [det_fin_two])
  have infty:γ • (OnePoint.infty:OnePoint k') = c := by simp [γ, OnePoint.smul_infty_eq_ite]
  have fin: ∀ v:OnePoint k, ∃ b:k', γ • (b:OnePoint k') = v.map φ := fun v => by
    refine (OnePoint.ne_infty_iff_exists (x := γ⁻¹ • v.map φ)).1 (fun h => ?_) |>.imp fun b hb => ?_
    · rw [inv_smul_eq_iff, infty] at h
      cases v
      · simp at h
      · exact hc ⟨_, by simpa using h⟩
    · rw [hb, smul_inv_smul]
  choose b hb using fin
  exact ⟨γ, b, hb⟩
/-- 选取F控制stepOnePt -/
theorem isCoprimeE {n:OnePoint k → ℕ} {N:Finset (OnePoint k)} {f g:k[X]}
    (h:IsMaxSet (fun v => 2*n v) N f g) (γ:GL (Fin 2) k') (b:OnePoint k → OnePoint k')
    (hb: ∀ v, γ • b v = v.map φ): ∃ F G:k'[X], IsCoprime F G ∧
      stepOnePt (fun v => 2*n v) N b (fun v => v.map φ) F G = matOnePt (fun v => 2*n v) N f g ∧
      (∀ s, onePt4 F G (b s) = (onePt4 f g s).map φ) ∧
      ∀ F' G', IsCoprime F' G' →
        stepOnePt (fun v => 2*n v) N b (fun v => v.map φ) F' G' ≤ matOnePt (fun v => 2*n v) N f g := by
  obtain ⟨co, completionE, val⟩ := isCoprimeEqCoeff γ (fun v => 2*n v) N b (fun v => v.map φ) ((isCoprime_map φ).2 h.1)
  obtain ⟨hCompletionE, val'⟩ := onePtE22 φ (fun v => 2*n v) N id id f g
  refine ⟨_, _, co, ?_, fun s => by rw [val, hb, val'], fun F' G' h' => ?_⟩
  · simp only [completionE, hb]
    exact hCompletionE
  · obtain ⟨optionEquivLeftCoeff, back, -⟩ := isCoprimeEqCoeff γ⁻¹ (fun v => 2*n v) N (fun v => v.map φ) (fun v => v.map φ) h'
    have move:(fun v:OnePoint k => γ⁻¹ • v.map φ) = b := funext fun v => by rw [← hb, inv_smul_smul]
    rw [← move, ← back]
    exact mulBd186 φ h optionEquivLeftCoeff
end APF.ResGeo.MatNumFld
end
end

/- P.M90542 -/
section
open Polynomial
open scoped BigOperators
noncomputable section
namespace APF.ResGeo.OnePtInfty
variable {p:ℕ} [Fact p.Prime]
/-- 将幂写作C值 -/
theorem zMod198 (v:ZMod p) (i:ℕ):(C v:(ZMod p)[X])^p^i = C v := by
  rw [← C_pow, ZMod.pow_card_pow]
/-- 对v归纳，将elimVAdd化为幂 -/
theorem elimVAdd3 (v:OnePoint (ZMod p)) (f g:(ZMod p)[X]) (i:ℕ) :
    elimVAdd v (f^p^i) (g^p^i) = elimVAdd v f g^p^i := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe v => rw [elimVEqMul, elimVEqMul, sub_pow_char_pow, mul_pow, zMod198]
/-- 改写得∃f₀,f=f₀^p -/
theorem fEqPow {f:(ZMod p)[X]} (hf:derivative f = 0): ∃ f₀, f = f₀^p :=
  ⟨contract p f, by rw [← ZMod.expand_card, expand_contract p hf (Fact.out:p.Prime).ne_zero]⟩
/-- 选取i满足g -/
theorem polyNeZero {f g:(ZMod p)[X]} (h:IsCoprime f g) (hD:maxDeg f g ≠ 0) :
    ∃ (i:ℕ) (f₀ g₀:(ZMod p)[X]), f = f₀^p^i ∧ g = g₀^p^i ∧ IsCoprime f₀ g₀ ∧ wronskian f₀ g₀ ≠ 0 := by
  induction hn:maxDeg f g using Nat.strong_induction_on generalizing f g with
  | _ n ih =>
    by_cases hW:wronskian f g = 0
    swap
    · exact ⟨0, f, g, by simp, by simp, h, hW⟩
    obtain ⟨hf, hg⟩ := h.wronskian_eq_zero_iff.1 hW
    obtain ⟨f₁, rfl⟩ := fEqPow hf
    obtain ⟨g₁, rfl⟩ := fEqPow hg
    have hp:1 < p := (Fact.out:p.Prime).one_lt
    rw [powEqMul12] at hD hn
    have hPowBd73:maxDeg f₁ g₁ ≠ 0 := right_ne_zero_of_mul hD
    have h₁:IsCoprime f₁ g₁ := (IsCoprime.pow_iff (by omega) (by omega)).1 h
    have hlt:maxDeg f₁ g₁ < n := hn ▸ lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hPowBd73) hp
    obtain ⟨i, f₀, g₀, rfl, rfl, h₀, monic36⟩ := ih _ hlt h₁ hPowBd73 rfl
    exact ⟨i+1, f₀, g₀, by rw [← pow_mul, pow_succ], by rw [← pow_mul, pow_succ], h₀, monic36⟩
/-- 将vAdd化为积 -/
theorem vAdd9 {f g:(ZMod p)[X]} (h:IsCoprime f g) (hD:maxDeg f g ≠ 0) (i:ℕ)
    (v:OnePoint (ZMod p)):vAdd v (maxDeg (f^p^i) (g^p^i)) (elimVAdd v (f^p^i) (g^p^i)) =
      p^i*vAdd v (maxDeg f g) (elimVAdd v f g) := by
  rw [powEqMul12, elimVAdd3, vAdd3 fun e => hD (valEqZero142 h e)]
/-- 用3*a控制积 -/
theorem powLeMul25 (a:ℕ) {N:Finset (OnePoint (ZMod p))} (h3:N.card = 3) {f g:(ZMod p)[X]}
    (h:IsCoprime f g) (hW:wronskian f g ≠ 0) (i:ℕ) :
    (2*maxDeg f g+1)*matOnePt (fun _ => a) N (f^p^i) (g^p^i) ≤ 3*a := by
  have hdegAux := wronskianLeMul hW
  have hD:maxDeg f g ≠ 0 := by omega
  have hq:p^i ≠ 0 := pow_ne_zero _ (Fact.out:p.Prime).ne_zero
  have hsum := vLeCard hW N
  rw [minE2 a N h.pow (by rw [powEqMul12]; exact mul_ne_zero hq hD)]
  simp only [vAdd9 h hD]
  rw [powEqMul12]
  set D := maxDeg f g
  set q := p^i
  set o:OnePoint (ZMod p) → ℕ := fun v => vAdd v D (elimVAdd v f g)
  have htermA: ∀ v ∈ N, (2*D+1:ℤ)*min (a:ℤ) (2*(q*o v:ℕ)-a) ≤ a+2*D*q*o v := by
    intro v _
    have h₁ := min_le_left (a:ℤ) (2*(q*o v:ℕ)-a)
    have h₂ := min_le_right (a:ℤ) (2*(q*o v:ℕ)-a)
    have h₃ := mul_le_mul_of_nonneg_left h₁ (show (0:ℤ) ≤ D+1 by positivity)
    have h₄ := mul_le_mul_of_nonneg_left h₂ (show (0:ℤ) ≤ D by positivity)
    push_cast at h₃ h₄ ⊢
    linarith
  have hs := Finset.sum_le_sum htermA
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, h3, ← Finset.mul_sum] at hs
  have hsum':(∑ v ∈ N, (o v:ℤ)) ≤ 2*D+1 := by
    have: ∑ v ∈ N, o v ≤ 2*D+1 := by
      change ∑ v ∈ N, o v+2 ≤ 2*D+N.card at hsum
      omega
    exact_mod_cast this
  have h₅ := mul_le_mul_of_nonneg_left hsum' (show (0:ℤ) ≤ 2*D*q by positivity)
  simp only [nsmul_eq_mul] at hs
  push_cast at hs ⊢
  linarith
/-- 逐项比较证matOnePt非正 -/
theorem valNonpos24 {k:Type} [Field k] (a:ℕ) {N:Finset (OnePoint k)} (h3:N.card = 3)
    {f g:k[X]} (h:IsCoprime f g) (hD:maxDeg f g ≠ 0) {v:OnePoint k} (hvAux:v ∈ N)
    (ho:vAdd v (maxDeg f g) (elimVAdd v f g) = 0):matOnePt (fun _ => a) N f g ≤ 0 := by
  classical
  rw [minE2 a N h hD, ← Finset.add_sum_erase N _ hvAux, ho]
  have htermA: ∀ w ∈ N.erase v, min (a:ℤ) (2*vAdd w (maxDeg f g) (elimVAdd w f g)-a) ≤ maxDeg f g := by
    intro w _
    have := vAddBd h hD w
    omega
  have hs := Finset.sum_le_sum htermA
  rw [Finset.sum_const, Finset.card_erase_of_mem hvAux, h3] at hs
  simp only [nsmul_eq_mul] at hs
  push_cast at hs ⊢
  omega
/-- 化简得maxDeg f (f*X^n)=n -/
theorem powEqN {k:Type} [Field k] {f:k[X]} {n:ℕ} (h:IsCoprime f (f*X^n)) :
    maxDeg f (f*X^n) = n := by
  have hu:IsUnit f := h.isUnit_of_dvd (dvd_mul_right _ _)
  rw [maxDeg, natDegree_mul_X_pow _ hu.ne_zero, natDegree_eq_zero_of_isUnit hu]
  simp
/-- 用最小值控制matOnePt -/
theorem powLeMin2 {k:Type} [Field k] (a:ℕ) {N:Finset (OnePoint k)} (h3:N.card = 3) {f:k[X]}
    {n:ℕ} (hn:n ≠ 0) (h:IsCoprime f (f*X^n)) :
    matOnePt (fun _ => a) N f (f*X^n) ≤ min (3*a-2*n:ℤ) (4*n-3*a) := by
  have := cardBd92 a N h (by rwa [powEqN h])
  rw [powEqN h, h3] at this
  omega
/-- 由powEqMul12推得mulEqPow11 -/
theorem mulEqPow11 (a:ℕ) {N:Finset (OnePoint (ZMod p))} (h3:N.card = 3) {f g:(ZMod p)[X]}
    (h:IsCoprime f g) :
    5*matOnePt (fun _ => a) N f g ≤ 3*a ∨ ∃ e, g = f*X^p^e ∧ 2*p^e < 3*a ∧ 3*a < 4*p^e := by
  by_cases hD:maxDeg f g = 0
  · have := cardBd52 a N h hD
    rw [h3] at this
    left
    omega
  by_cases hneg:matOnePt (fun _ => a) N f g ≤ 0
  · left
    omega
  obtain ⟨i, f₀, g₀, rfl, rfl, h₀, hW⟩ := polyNeZero h hD
  have hq:p^i ≠ 0 := pow_ne_zero _ (Fact.out:p.Prime).ne_zero
  have hFacE:maxDeg f₀ g₀ ≠ 0 := fun e => hD (by rw [powEqMul12, e, mul_zero])
  by_cases h₁:maxDeg f₀ g₀ = 1
  · have hfix: ∀ v ∈ N, vAdd v 1 (elimVAdd v f₀ g₀) ≠ 0 := fun v hvAux e =>
      hneg (valNonpos24 a h3 h hD hvAux (by rw [vAdd9 h₀ hFacE, h₁, e, mul_zero]))
    obtain rfl := gEqMul2 h₁ h3 hfix
    rw [mul_pow] at h hneg ⊢
    have := powLeMin2 a h3 hq h
    exact Or.inr ⟨i, rfl, by omega, by omega⟩
  · have hb := powLeMul25 a h3 h₀ hW i
    have h₂:(2:ℤ) ≤ maxDeg f₀ g₀ := by omega
    left
    nlinarith
/-- 对v归纳，将matOnePt化为差 -/
theorem powEqCard3 (a e:ℕ) (N:Finset (OnePoint (ZMod p))) :
    matOnePt (fun _ => a) N 1 (X^p^e) = N.card*min (a:ℤ) (2*p^e-a)-2*p^e := by
  have hq:p^e ≠ 0 := pow_ne_zero _ (Fact.out:p.Prime).ne_zero
  have hX:maxDeg (1:(ZMod p)[X]) X = 1 := by simp [maxDeg]
  have hD:maxDeg (1:(ZMod p)[X]) (X^p^e) = p^e := by simp [maxDeg]
  have ho: ∀ v:OnePoint (ZMod p), vAdd v (p^e) (elimVAdd v 1 (X^p^e)) = p^e := by
    intro v
    induction v using OnePoint.rec with
    | infty => simp
    | coe v =>
      rw [vEqMult, elimVEqMul, mul_one, ← zMod198 v e, ← sub_pow_char_pow, rootMultiplicity_X_sub_C_pow]
  rw [minE2 a N isCoprime_one_left (by rwa [hD]), hD]
  simp [ho]
/-- 对s归纳，将onePt4值化为id -/
theorem onePtEqE (e:ℕ):onePt4 (1:(ZMod p)[X]) (X^p^e) = id := by
  have hD:maxDeg (1:(ZMod p)[X]) (X^p^e) = p^e := by simp [maxDeg]
  funext s
  induction s using OnePoint.rec with
  | infty => simp [onePt4, hD, mat3, coeff_one, (Fact.out:p.Prime).ne_zero]
  | coe v => simp [onePt4, mat3, ZMod.pow_card_pow]
end APF.ResGeo.OnePtInfty
end
end

/- P.M34018 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
section Real
variable {p:ℕ} [Fact p.Prime]
/-- 选取δ满足Tendsto -/
theorem exOneMod2 (N:Finset (OnePoint (ZMod p))) (ω:OnePoint (ZMod p) → ℝ≥0) :
    ∃ (δ:ℝ≥0) (φ:OnePoint (ZMod p) → OnePoint (ZMod p)), ∀ f g:ℕ → (ZMod p)[X],
      (∀ e, IsMaxSet (wt p ω e) N (f e) (g e)) →
      Tendsto (fun e => (matOnePt (wt p ω e) N (f e) (g e):ℝ)/p^e) atTop (𝓝 δ) ∧
        (0 < δ → ∀ᶠ e in atTop, onePt4 (f e) (g e) = φ) := by
  obtain ⟨δ, hδ⟩ := ExpandEven.tendstoGtTop32 ω N
  have ht: ∀ f g:ℕ → (ZMod p)[X], (∀ e, IsMaxSet (wt p ω e) N (f e) (g e)) →
      Tendsto (fun e => (matOnePt (wt p ω e) N (f e) (g e):ℝ)/p^e) atTop (𝓝 δ) := fun f g h =>
    hδ.congr fun e => by rw [ExpandEven.isGreatestSupEqEq (h e)]
  by_cases h0:0 < δ
  · obtain ⟨φ, hφ⟩ := ExpandEven.zMod73 ω hδ h0
    exact ⟨δ, φ, fun f g h => ⟨ht f g h, fun _ => hφ f g h⟩⟩
  · exact ⟨δ, id, fun f g h => ⟨ht f g h, fun h => absurd h h0⟩⟩
/-- 选取满足条件的oneMod7 -/
def oneMod7 (N:Finset (OnePoint (ZMod p))) (ω:OnePoint (ZMod p) → ℝ≥0):ℝ≥0 := (exOneMod2 N ω).choose
/-- 用choose_spec定义oneMod14 -/
def oneMod14 (N:Finset (OnePoint (ZMod p))) (ω:OnePoint (ZMod p) → ℝ≥0):OnePoint (ZMod p) → OnePoint (ZMod p) :=
  (exOneMod2 N ω).choose_spec.choose
/-- 由oneMod7构造oneMod10 -/
abbrev oneMod10 (N:Finset (OnePoint (ZMod p))) (ω:ℝ≥0):ℝ≥0 := oneMod7 N fun _ => ω
/-- 由oneMod14构造exMatTr -/
abbrev exMatTr (N:Finset (OnePoint (ZMod p))) (ω:ℝ≥0):OnePoint (ZMod p) → OnePoint (ZMod p) := oneMod14 N fun _ => ω
variable (N:Finset (OnePoint (ZMod p))) (ω ω':OnePoint (ZMod p) → ℝ≥0)
/-- 验证tendstoTop3 -/
theorem tendstoTop3 (f g:ℕ → (ZMod p)[X]) (h: ∀ e, IsMaxSet (wt p ω e) N (f e) (g e)) :
    Tendsto (fun e => (matOnePt (wt p ω e) N (f e) (g e):ℝ)/p^e) atTop (𝓝 (oneMod7 N ω)) ∧
      (0 < oneMod7 N ω → ∀ᶠ e in atTop, onePt4 (f e) (g e) = oneMod14 N ω) :=
  (exOneMod2 N ω).choose_spec.choose_spec f g h
/-- 由同余性证明tendstoGtTop68 -/
private theorem tendstoGtTop68:Tendsto (fun e => (ExpandEven.sSupIsCoprime (wt p ω e) N:ℝ)/p^e) atTop (𝓝 (oneMod7 N ω)) := by
  obtain ⟨F, G, h⟩ := ExpandEven.zGtSubMem ω N
  exact (tendstoTop3 N ω F G h).1.congr fun e => by rw [ExpandEven.isGreatestSupEqEq (h e)]
/-- 转换数域核对oneMod7条件 -/
theorem isCoprimeExpandEq {f g:(ZMod p)[X]} (h:IsCoprime f g) {δ:ℝ} (hδ:0 < δ)
    (hl:Tendsto (fun e => (matOnePt (wt p ω e) N (expand _ (p^e) f) (expand _ (p^e) g):ℝ)/p^e)
      atTop (𝓝 δ)):(oneMod7 N ω:ℝ) = δ ∧ oneMod14 N ω = onePt4 f g := by
  have hc: ∀ e, IsCoprime (expand (ZMod p) (p^e) f) (expand _ (p^e) g) := fun e =>
    h.map (expand (ZMod p) (p^e)).toRingHom
  have hp: ∀ᶠ e in atTop, 0 < matOnePt (wt p ω e) N (expand _ (p^e) f) (expand _ (p^e) g) := by
    filter_upwards [hl.eventually_const_lt hδ] with e he
    exact_mod_cast (div_pos_iff_of_pos_right (ExpandEven.powBd2 e)).1 he
  have hLe_2:(oneMod7 N ω:ℝ) = δ := by
    refine tendsto_nhds_unique_of_eventuallyEq (tendstoGtTop68 N ω) hl ?_
    filter_upwards [hp] with e he
    rw [ExpandEven.isGreatestSupEqEq (ExpandEven.isMaxSet (ExpandEven.evenA ω e) (hc e) he)]
  refine ⟨hLe_2, ?_⟩
  obtain ⟨F, G, hFG⟩ := ExpandEven.zGtSubMem ω N
  have h0:0 < oneMod7 N ω := NNReal.coe_pos.1 (hLe_2 ▸ hδ)
  obtain ⟨e, h1, h2⟩ := (((tendstoTop3 N ω F G hFG).2 h0).and hp).exists
  rw [← h1, ExpandEven.resolveRightEq (ExpandEven.evenA ω e) (hFG e) (hc e) h2, ExpandEven.expandE]
/-- 用和式控制两项之差 -/
theorem subLeSum: |(oneMod7 N ω:ℝ)-oneMod7 N ω'| ≤ ∑ v ∈ N, |(ω v:ℝ)-ω' v| :=
  le_of_tendsto_of_tendsto' ((tendstoGtTop68 N ω).sub (tendstoGtTop68 N ω')).abs (ExpandEven.tendstoGtTop40 ω ω')
    fun e => ExpandEven.haLeft (ExpandEven.evenA ω' e) (ExpandEven.evenA ω e) e 0
/-- 化简分列最小值与和的条件 -/
theorem minEqSum (h:oneMod14 N ω ≠ oneMod14 N ω') :
    min (oneMod7 N ω) (oneMod7 N ω') = 0 ∨ (oneMod7 N ω:ℝ)+oneMod7 N ω' ≤ ∑ v ∈ N, |(ω v:ℝ)-ω' v| := by
  refine or_iff_not_imp_left.2 fun h0 => ?_
  obtain ⟨h1, h2⟩ := lt_min_iff.1 (pos_iff_ne_zero.2 h0)
  obtain ⟨F, G, hFG⟩ := ExpandEven.zGtSubMem ω N
  obtain ⟨F', G', hIsMaxOrderIndexSetEqHbest⟩ := ExpandEven.zGtSubMem ω' N
  obtain ⟨t, hφ⟩ := tendstoTop3 N ω F G hFG
  obtain ⟨t', hφ'⟩ := tendstoTop3 N ω' F' G' hIsMaxOrderIndexSetEqHbest
  refine le_of_tendsto_of_tendsto (t.add t') (ExpandEven.tendstoGtTop40 ω ω') ?_
  filter_upwards [hφ h1, hφ' h2] with e he heAux
  have hle := (ExpandEven.mulInlLe (ExpandEven.evenA ω' e) (hIsMaxOrderIndexSetEqHbest e) (hFG e).1).resolve_left
    fun hvAux => h (he.symm.trans (hvAux.symm.trans heAux))
  have hle':(matOnePt (wt p ω' e) N (F e) (G e):ℝ)/p^e ≤ -(matOnePt (wt p ω' e) N (F' e) (G' e)/p^e) := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (ExpandEven.powBd2 e).le
  have hlip := ExpandEven.expandA (N := N) (wt p ω' e) (wt p ω e) (F e) (G e) e 0
  simp only [pow_zero, expand_one, add_zero] at hlip
  linarith [(abs_le.1 hlip).2]
/-- 改写得oneMod7 N ω≤∑v∈N,ω v -/
theorem sumBd6:oneMod7 N ω ≤ ∑ v ∈ N, ω v := by
  obtain ⟨F, G, hFG⟩ := ExpandEven.zGtSubMem ω N
  rw [← NNReal.coe_le_coe, NNReal.coe_sum]
  refine le_of_tendsto' (tendstoTop3 N ω F G hFG).1 fun e => ?_
  have h:(matOnePt (wt p ω e) N (F e) (G e):ℝ) ≤ ∑ v ∈ N, (wt p ω e v:ℝ) := by
    exact_mod_cast ExpandEven.sumBd36 (wt p ω e) N (F e) (G e)
  refine (div_le_div_of_nonneg_right h (ExpandEven.powBd2 e).le).trans ?_
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun v _ => ExpandEven.eNNRealLeMul ω e v
/-- 验证积满足oneMod7 -/
theorem mul116:oneMod7 N (fun v => p*ω v) = p*oneMod7 N ω ∧
    (0 < oneMod7 N ω → oneMod14 N (fun v => p*ω v) = oneMod14 N ω) := by
  have hp:0 < p := (Fact.out:p.Prime).pos
  obtain ⟨F, G, hFG⟩ := ExpandEven.zGtSubMem ω N
  obtain ⟨t, hφ⟩ := tendstoTop3 N ω F G hFG
  obtain ⟨t', hφ'⟩ := tendstoTop3 N (fun v => p*ω v) (fun e => F (e+1)) (fun e => G (e+1))
    fun e => ExpandEven.sm176 ω e ▸ hFG (e+1)
  have hδ:oneMod7 N (fun v => p*ω v) = p*oneMod7 N ω := by
    refine NNReal.coe_injective (tendsto_nhds_unique t' ?_)
    refine ((t.comp (tendsto_add_atTop_nat 1)).const_mul (p:ℝ)).congr fun e => ?_
    have:(p:ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
    simp only [ExpandEven.sm176, Function.comp, pow_succ]
    field_simp
  refine ⟨hδ, fun h0 => ?_⟩
  have h1 := hφ' (hδ ▸ mul_pos (Nat.cast_pos.2 hp) h0)
  obtain ⟨e, h2, h3⟩ := (h1.and ((tendsto_add_atTop_nat 1).eventually (hφ h0))).exists
  exact h2.symm.trans h3
end Real
end APF.ResGeo
end
end

/- P.M21198 -/
section
open Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.OnePtInfty
/-- 用积定义subMemL -/
def subMemL (p:ℕ) (ω:ℝ≥0) (e:ℕ):ℕ := 2 * ⌊(p:ℝ≥0)^e*ω/2⌋₊
/-- 按定义，把权重化为subMemL -/
theorem subMem30 (p:ℕ) (ω:ℝ≥0) (e:ℕ):wt p (fun _ => ω) e = fun _ => subMemL p ω e := rfl
/-- 推出Even (subMemL p ω e) -/
theorem evenSubMem (p:ℕ) (ω:ℝ≥0) (e:ℕ):Even (subMemL p ω e) := even_two_mul _
/-- 用p^e*ω控制subMemL -/
theorem subLePow (p:ℕ) (ω:ℝ≥0) (e:ℕ):(subMemL p ω e:ℝ) ≤ p^e*ω := by
  have h:((⌊(p:ℝ≥0)^e*ω/2⌋₊ : ℝ≥0):ℝ) ≤ ((p:ℝ≥0)^e*ω/2:ℝ≥0) :=
    NNReal.coe_le_coe.2 (Nat.floor_le zero_le)
  rw [subMemL]
  push_cast at h ⊢
  linarith
/-- 用和控制积 -/
theorem powLtSubMem (p:ℕ) (ω:ℝ≥0) (e:ℕ):(p:ℝ)^e*ω < subMemL p ω e+2 := by
  have h:(((p:ℝ≥0)^e*ω/2:ℝ≥0):ℝ) < ((⌊(p:ℝ≥0)^e*ω/2⌋₊ + 1:ℝ≥0):ℝ) :=
    NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one _)
  rw [subMemL]
  push_cast at h ⊢
  linarith
variable {p:ℕ} [Fact p.Prime]
/-- 用(p:ℝ)^e控制0:ℝ -/
theorem powBd19 (e:ℕ):(0:ℝ) < (p:ℝ)^e := pow_pos (Nat.cast_pos.2 (Fact.out:p.Prime).pos) e
/-- 点与超平面中极限为零 -/
theorem tendstoPeriodic (c:ℝ):Tendsto (fun e:ℕ => c/(p:ℝ)^e) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out:p.Prime).one_lt))
/-- 线性组合核对Tendsto条件 -/
theorem tendstoGtSubMem (ω:ℝ≥0):Tendsto (fun e => (subMemL p ω e:ℝ)/(p:ℝ)^e) atTop (𝓝 ω) := by
  have hlowAux:Tendsto (fun e:ℕ => (ω:ℝ)-2/(p:ℝ)^e) atTop (𝓝 ω) := by
    simpa using (tendstoPeriodic (p := p) 2).const_sub (ω:ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlowAux tendsto_const_nhds (fun e => ?_) fun e => ?_
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (powBd19 e)]
    linarith [powLtSubMem p ω e]
  · rw [div_le_iff₀ (powBd19 e)]
    linarith [subLePow p ω e]
variable (N:Finset (OnePoint (ZMod p))) (ω:ℝ≥0)
/-- 选取f满足IsMaxSet -/
theorem zGtSubMem: ∃ f g:ℕ → (ZMod p)[X], ∀ e, IsMaxSet (fun _ => subMemL p ω e) N (f e) (g e) := by
  choose f g h using fun e => isMaxBd (fun _ => subMemL p ω e) (fun _ => evenSubMem p ω e) N
  exact ⟨f, g, fun e => (h e).1⟩
/-- 用b控制oneMod10 -/
theorem bBd11 {b c:ℝ} (h: ∀ (e:ℕ) (f g:(ZMod p)[X]), IsCoprime f g →
    (matOnePt (fun _ => subMemL p ω e) N f g:ℝ) ≤ b*p^e+c):(oneMod10 N ω:ℝ) ≤ b := by
  obtain ⟨f, g, hfg⟩ := zGtSubMem N ω
  have hb:Tendsto (fun e:ℕ => b+c/(p:ℝ)^e) atTop (𝓝 b) := by
    simpa using (tendstoPeriodic (p := p) c).const_add b
  refine le_of_tendsto_of_tendsto' (tendstoTop3 N (fun _ => ω) f g hfg).1 hb fun e => ?_
  rw [div_le_iff₀ (powBd19 e), add_mul, div_mul_cancel₀ _ (powBd19 e).ne']
  exact h e _ _ (hfg e).1
/-- 由onePtEqE推得card47 -/
theorem card47 (h:0 < N.card*min (ω:ℝ) (2-ω)-2) :
    (oneMod10 N ω:ℝ) = N.card*min (ω:ℝ) (2-ω)-2 ∧ exMatTr N ω = id := by
  have hvalAux:onePt4 (1:(ZMod p)[X]) X = id := by simpa using onePtEqE (p := p) 0
  rw [← hvalAux]
  refine isCoprimeExpandEq N (fun _ => ω) isCoprime_one_left h ?_
  have hl := tendstoGtSubMem (p := p) ω
  refine (((hl.min (hl.const_sub 2)).const_mul (N.card:ℝ)).sub_const 2).congr fun e => ?_
  have hq := powBd19 (p := p) e
  rw [subMem30, map_one, expand_X, powEqCard3]
  push_cast
  rw [sub_div, mul_div_assoc, ← min_div_div_right hq.le, sub_div, mul_div_cancel_right₀ _ hq.ne']
/-- 证明oneMod10 N ω:ℝ连续 -/
theorem contGe4:Continuous fun ω:ℝ≥0 => (oneMod10 N ω:ℝ) := by
  refine (LipschitzWith.of_dist_le_mul (K := N.card) fun x y => ?_).continuous
  simpa [Real.dist_eq, NNReal.dist_eq] using subLeSum N (fun _ => x) fun _ => y
/-- 将oneMod10化为差 -/
theorem card134 {u v:ℝ≥0} (huv:u < v)
    (h: ∀ x ∈ Set.Ioo u v, 0 < N.card*min (x:ℝ) (2-x)-2) (hω:ω ∈ Set.Icc u v) :
    (oneMod10 N ω:ℝ) = N.card*min (ω:ℝ) (2-ω)-2 := by
  have hclAux:IsClosed {x:ℝ≥0 | (oneMod10 N x:ℝ) = N.card*min (x:ℝ) (2-x)-2} :=
    isClosed_eq (contGe4 N) (by fun_prop)
  rw [← closure_Ioo huv.ne] at hω
  exact hclAux.closure_subset_iff.2 (fun x hx => (card47 N x (h x hx)).1) hω
/-- 双向比较证oneMod10为零 -/
theorem valEqZero623 (h2:N.card = 2):(oneMod10 N ω:ℝ) = 0 := by
  refine le_antisymm (bBd11 N ω (c := 0) fun e f g h => ?_) (NNReal.coe_nonneg _)
  have := valNonpos7 (subMemL p ω e) h2 h
  simpa using this
/-- 将oneMod10值化为N.card*ω-2 -/
theorem card28 (h₁:2 ≤ (N.card:ℝ)*ω) (h₂:ω ≤ 1):(oneMod10 N ω:ℝ) = N.card*ω-2 := by
  have h₂':(ω:ℝ) ≤ 1 := h₂
  have hk:(2:ℝ) ≤ N.card := h₁.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h₂')
  rcases hk.eq_or_lt with hk | hk
  · rw [valEqZero623 N ω (by exact_mod_cast hk.symm)]
    rw [← hk] at h₁ ⊢
    linarith
  have hk0Aux:(0:ℝ) < N.card := by linarith
  have huv:(2/N.card:ℝ≥0) < 1 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    rwa [div_lt_one hk0Aux]
  have hu:(2/N.card:ℝ≥0) ≤ ω := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rwa [div_le_iff₀' hk0Aux]
  rw [card134 N ω huv (fun x hx => ?_) ⟨hu, h₂⟩, min_eq_left (by linarith)]
  have hx₁:((2/N.card:ℝ≥0):ℝ) < x := hx.1
  have hx₂:(x:ℝ) < 1 := hx.2
  push_cast at hx₁
  rw [div_lt_iff₀' hk0Aux] at hx₁
  rw [min_eq_left (by linarith)]
  linarith
/-- 将oneMod10值化为4-3*ω -/
theorem mul292 (h3:N.card = 3) (h₁:1 ≤ ω) (h₂:3*ω ≤ 4):(oneMod10 N ω:ℝ) = 4-3*ω := by
  have h₁':(1:ℝ) ≤ ω := h₁
  have h₂':3*(ω:ℝ) ≤ 4 := by exact_mod_cast h₂
  have huv:(1:ℝ≥0) < 4/3 := by
    rw [← NNReal.coe_lt_coe]
    norm_num
  have hvAux:ω ≤ 4/3 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith
  rw [card134 N ω huv (fun x hx => ?_) ⟨h₁, hvAux⟩, min_eq_right (by linarith), h3]
  · push_cast
    ring
  have hx₁:(1:ℝ) < x := hx.1
  have hx₂:(x:ℝ) < (4/3:ℝ≥0) := hx.2
  push_cast at hx₂
  rw [min_eq_right (by linarith), h3]
  push_cast
  linarith
/-- 用6控制差 -/
theorem subMemBd7 (h: ∀ i:ℤ, ¬ (2*(p:ℝ)^i < 3*ω ∧ 3*(ω:ℝ) < 4*(p:ℝ)^i)) {e j:ℕ}
    (hj:2*p^j < 3*subMemL p ω e):4*(p:ℝ)^j-3*subMemL p ω e ≤ 6 := by
  have hq := powBd19 (p := p) e
  have hp:(p:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out:p.Prime).ne_zero
  have hj':2*(p:ℝ)^j < 3*subMemL p ω e := by exact_mod_cast hj
  have hw := h (j-e)
  rw [zpow_sub₀ hp, zpow_natCast, zpow_natCast, ← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ hq,
    lt_div_iff₀ hq, not_and, not_lt] at hw
  have := hw (by linarith [subLePow p ω e])
  linarith [powLtSubMem p ω e]
/-- 用3*ω/5控制oneMod10 -/
theorem mulBd106 (h3:N.card = 3)
    (h: ∀ i:ℤ, ¬ (2*(p:ℝ)^i < 3*ω ∧ 3*(ω:ℝ) < 4*(p:ℝ)^i)):(oneMod10 N ω:ℝ) ≤ 3*ω/5 := by
  refine bBd11 N ω (c := 6) fun e f g hfg => ?_
  have hle := subLePow p ω e
  rcases mulEqPow11 (subMemL p ω e) h3 hfg with hb | ⟨j, rfl, hj, -⟩
  · have:5*(matOnePt (fun _ => subMemL p ω e) N f g:ℝ) ≤ 3*subMemL p ω e := by exact_mod_cast hb
    linarith
  · have hb := (powLeMin2 (subMemL p ω e) h3 (pow_ne_zero j (Fact.out:p.Prime).ne_zero) hfg).trans
      (min_le_right _ _)
    have hb':(matOnePt (fun _ => subMemL p ω e) N f (f*X^p^j):ℝ) ≤ 4*(p:ℝ)^j-3*subMemL p ω e := by
      exact_mod_cast hb
    have h0:0 ≤ 3*(ω:ℝ)/5*p^e := by positivity
    linarith [subMemBd7 ω h hj]
/-- 选取a满足IsCoprime -/
theorem evenE (h:0 < oneMod10 N ω): ∃ (a:ℕ) (f g:(ZMod p)[X]), Even a ∧ IsCoprime f g ∧
    0 < matOnePt (fun _ => a) N f g ∧ onePt4 f g = exMatTr N ω := by
  obtain ⟨f, g, hfg⟩ := zGtSubMem N ω
  obtain ⟨hlim, hvalAux⟩ := tendstoTop3 N (fun _ => ω) f g hfg
  have hpos := hlim.eventually (lt_mem_nhds (show (0:ℝ) < oneMod10 N ω from h))
  obtain ⟨e, he₁, he₂⟩ := (hpos.and (hvalAux h)).exists
  refine ⟨subMemL p ω e, f e, g e, evenSubMem p ω e, (hfg e).1, ?_, he₂⟩
  exact_mod_cast (div_pos_iff_of_pos_right (powBd19 e)).1 he₁
end APF.ResGeo.OnePtInfty
end
end

/- P.M06269 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
section R
variable {p:ℕ} [Fact p.Prime]
/-- 验证点与超平面的onePt4 -/
theorem zModE123 (hp:7 ≤ p) {a:ℕ} (ha:Even a) {f g:(ZMod p)[X]} (h:IsCoprime f g)
    (hpos:0 < matOnePt (fun _ => a) (oneMod5 p) f g) :
    onePt4 f g ((6:ZMod p):OnePoint _) = (6:ZMod p) ∨ onePt4 f g ((6:ZMod p):OnePoint _) = (2:ZMod p) :=
  OnePtInfty.zMod83 hp ha h hpos
variable (N:Finset (OnePoint (ZMod p))) (ω:ℝ≥0)
/-- 由min_eq_left推得cardA21 -/
theorem cardA21 (h₁:2 ≤ (N.card:ℝ)*ω) (h₂:ω ≤ 1) :
    (oneMod10 N ω:ℝ) = N.card*ω-2 ∧ (0 < oneMod10 N ω → exMatTr N ω = id) := by
  have hd := OnePtInfty.card28 N ω h₁ h₂
  refine ⟨hd, fun h => (OnePtInfty.card47 N ω ?_).2⟩
  have h₂':(ω:ℝ) ≤ 1 := h₂
  rw [min_eq_left (by linarith), ← hd]
  exact h
/-- 线性组合核对oneMod10条件 -/
theorem minEqRightCardLt (h3:N.card = 3) (h₁:1 ≤ ω) (h₂:3*ω ≤ 4) :
    (oneMod10 N ω:ℝ) = 4-3*ω ∧ (0 < oneMod10 N ω → exMatTr N ω = id) := by
  have hd := OnePtInfty.mul292 N ω h3 h₁ h₂
  refine ⟨hd, fun h => (OnePtInfty.card47 N ω ?_).2⟩
  have h₁':(1:ℝ) ≤ ω := h₁
  have h':(0:ℝ) < oneMod10 N ω := h
  rw [min_eq_right (by linarith), h3]
  push_cast
  linarith
/-- 线性组合得5*oneMod10 N ω≤3*ω -/
theorem mulBd48 (h3:N.card = 3) (h: ∀ i:ℤ, ¬ (2*(p:ℝ)^i < 3*ω ∧ 3*(ω:ℝ) < 4*(p:ℝ)^i)) :
    5*oneMod10 N ω ≤ 3*ω := by
  have := OnePtInfty.mulBd106 N ω h3 h
  rw [← NNReal.coe_le_coe]
  push_cast
  linarith
/-- 用hvalAux推出exMatTr -/
theorem zModE66 (hp:7 ≤ p) (h:0 < oneMod10 (oneMod5 p) ω) :
    exMatTr (oneMod5 p) ω ((6:ZMod p):OnePoint _) = (6:ZMod p) ∨
      exMatTr (oneMod5 p) ω ((6:ZMod p):OnePoint _) = (2:ZMod p) := by
  obtain ⟨a, f, g, ha, hfg, hpos, hvalAux⟩ := OnePtInfty.evenE (oneMod5 p) ω h
  exact hvalAux ▸ zModE123 hp ha hfg hpos
end R
end APF.ResGeo
end
end

/- P.M70407 -/
section
open scoped BigOperators
noncomputable section
namespace APF.ResGeo
open SMS
variable {K:Type} [Field K] {M:FMS.{0} K}
/-- 比较intgGtNorm在c•f和f处 -/
theorem subLe2 (c:K) (f:M.toSMS.saEnd):intgGtNorm (c • f) ≤ intgGtNorm f := Sub.smulMemLe c f ⊤
/-- intgGtNorm为底元 -/
theorem saEqBot:intgGtNorm (0:M.toSMS.saEnd) = ⊥ := Sub.botE ⊤
namespace Stab
variable {S:M.Sub Unit}
/-- 点与超平面中有Stab f⊤ -/
theorem top (f:M.toSMS.saEnd):Stab f ⊤ := le_top
/-- 点与超平面中有Stab f⊥ -/
theorem numEqOne (f:M.toSMS.saEnd):Stab f ⊥ := (Sub.subEqBot5 f).le
/-- 点与超平面中有S.sub3 u.1=S -/
theorem sE19 {u:M.toSMS.saEndˣ} (h:Stab u.1 S):S.sub3 u.1 = S :=
  FMS.aEqB4 h (appEnd u S).ge
/-- 改写证展开得Stab (u⁻¹).1 S -/
theorem fderivE {u:M.toSMS.saEndˣ} (h:Stab u.1 S):Stab (u⁻¹).1 S := by
  unfold Stab
  nth_rw 1 [← h.sE19]
  rw [← Sub.mul15, Units.inv_mul, Sub.aId4]
end Stab
/-- 由条件集构造子代数 -/
def subalgSubalgEnd2 (S:M.Sub Unit):Subalgebra K M.toSMS.saEnd := {
  carrier := {f | Stab f S}
  mul_mem' := Stab.mul, add_mem' := Stab.add
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Stab.ackMem S).smul c }
namespace SASupp2
variable (G:SASupp2 M) {f g:M.toSMS.saEnd}
/-- 点与超平面中有f=g -/
theorem fEqG3 (h: ∀ a b, G.π a*f*G.π b = G.π a*g*G.π b):f = g :=
  G.fEqG2 fun a => G.fEqG (h a)
/-- 把积化为数乘 -/
theorem mul278 (φ:ℤ → K) (f:M.toSMS.saEnd) (a b:ℤ) :
    G.π a*(G.instMulIdCard φ*f)*G.π b = φ a • (G.π a*f*G.π b) := by
  rw [← mul_assoc, G.mul78, smul_mul_assoc, smul_mul_assoc]
/-- 把积化为数乘 -/
theorem mul263 (φ:ℤ → K) (f:M.toSMS.saEnd) (a b:ℤ) :
    G.π a*(f*G.instMulIdCard φ)*G.π b = φ b • (G.π a*f*G.π b) := by
  rw [mul_assoc, mul_assoc, G.mul39, mul_smul_comm, mul_smul_comm, mul_assoc]
/-- 逐项得f*g=∑m∈s,f*G.π m*g -/
theorem mulEqSupp (s:Finset ℤ) (h: ∀ m ∉ s, f*G.π m = 0 ∨ G.π m*g = 0) :
    f*g = ∑ m ∈ s, f*G.π m*g := by
  classical
  let χ:ℤ → K := fun m => if f*G.π m = 0 then 0 else 1
  have hχ: ∀ m, χ m • (f*G.π m) = f*G.π m := fun m => by
    by_cases hm:f*G.π m = 0 <;> simp [χ, hm]
  have h₁:f = f*G.instMulIdCard χ := G.fEqG fun m => by rw [mul_assoc, G.mul39, mul_smul_comm, hχ]
  have h₂:G.instMulIdCard χ*g = ∑ m ∈ s, χ m • (G.π m*g) := G.fEqG2 fun k => by
    simp only [← mul_assoc, G.mul78, Finset.mul_sum, mul_smul_comm, G.mul76, smul_mul_assoc, ite_mul,
      zero_mul, smul_ite, smul_zero, Finset.sum_ite_eq]
    split_ifs with hk
    · rfl
    · rcases h k hk with h₀ | h₀ <;> simp [χ, h₀]
  calc f*g = f*(G.instMulIdCard χ*g) := by rw [← mul_assoc, ← h₁]
    _ = _ := by
      rw [h₂, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m      _ => by rw [mul_smul_comm, ← mul_assoc, ← smul_mul_assoc, hχ]
/-- 分类得f*G.π b=G.π (σ b)*f -/
theorem mul271 {σ:ℤ → ℤ} (h: ∀ a b, a ≠ σ b → G.π a*f*G.π b = 0) (hσ:Function.Injective σ)
    (b:ℤ):f*G.π b = G.π (σ b)*f := by
  refine G.fEqG3 fun a c => ?_
  rw [mul_assoc, mul_assoc, G.mul76, ← mul_assoc (G.π a) (G.π (σ b)), G.mul76]
  by_cases hb:b = c
  · subst hb
    by_cases ha:a = σ b
    · simp [ha, mul_assoc]
    · simp [ha, ← mul_assoc, h a b ha]
  · by_cases ha:a = σ b
    · simp [ha, hb, h _ c (hσ.ne hb)]
    · simp [ha, hb]
/-- 用上确界定义oneLeVal -/
def oneLeVal (s:Set ℤ):M.Sub Unit := ⨆ l ∈ s, intgGtNorm (G.π l)
/-- 把G.oneLeRk i化为G.oneLeVal -/
theorem ici3 (i:ℤ):G.oneLeRk i = G.oneLeVal (Set.Ici i) := rfl
/-- 按定义求G.valStrictBd2的值 -/
theorem iio2 (i:ℤ):G.valStrictBd2 i = G.oneLeVal (Set.Iio i) := rfl
/-- 把sub3化为上确界 -/
theorem mul284 (f:M.toSMS.saEnd) (s:Set ℤ):(G.oneLeVal s).sub3 f = ⨆ l ∈ s, intgGtNorm (f*G.π l) := by
  simp only [oneLeVal, FMS.subE11, mul48]
/-- 用G.oneLeVal s控制intgGtNorm -/
theorem leSupLe {s:Set ℤ} {l:ℤ} (h:l ∈ s):intgGtNorm (G.π l) ≤ G.oneLeVal s :=
  le_iSup₂ (f := fun l (_:l ∈ s) => intgGtNorm (G.π l)) l h
/-- 用量化式刻画intgGtNorm -/
theorem mulIff40 {s:Set ℤ}:intgGtNorm f ≤ G.oneLeVal s ↔ ∀ a ∉ s, G.π a*f = 0 := by
  have detCol: ∀ a, G.π a*(G.degMinpoly s*f) = s.indicator (1:ℤ → K) a • (G.π a*f) := fun a => by
    rw [← mul_assoc, degMinpoly, G.mul78, smul_mul_assoc]
  rw [oneLeVal, ← G.framePre3, mulIff (G.mul67 s)]
  refine ⟨fun h a ha => ?_, fun h => G.fEqG2 fun a => ?_⟩
  · rw [← h, detCol, Set.indicator_of_notMem ha, zero_smul]
  · by_cases ha:a ∈ s <;> simp [detCol, ha, h a]
/-- 用量化式刻画sub3 -/
theorem mulIff15 {s t:Set ℤ} :
    (G.oneLeVal s).sub3 f ≤ G.oneLeVal t ↔ ∀ a ∉ t, ∀ b ∈ s, G.π a*f*G.π b = 0 := by
  simp only [G.mul284, iSup_le_iff, G.mulIff40, mul_assoc]
  exact ⟨fun h a ha b hb => h b hb a ha, fun h b hb a ha => h a ha b hb⟩
/-- 用量化式刻画sub3 -/
theorem mulIff39 {i j:ℤ} :
    (G.oneLeRk i).sub3 f ≤ G.oneLeRk j ↔ ∀ a < j, ∀ b ≥ i, G.π a*f*G.π b = 0 := by
  simp only [ici3, mulIff15, Set.mem_Ici, not_le, ge_iff_le]
/-- 用量化式刻画sub3 -/
theorem mulIff18 {i j:ℤ} :
    (G.valStrictBd2 i).sub3 f ≤ G.valStrictBd2 j ↔ ∀ a ≥ j, ∀ b < i, G.π a*f*G.π b = 0 := by
  simp only [iio2, mulIff15, Set.mem_Iio, not_lt, ge_iff_le]
/-- 用ha推出Stab -/
theorem stab13 (φ:ℤ → K) (s:Set ℤ):Stab (G.instMulIdCard φ) (G.oneLeVal s) :=
  G.mulIff15.2 fun a ha b hb => by
    rw [G.mul78, smul_mul_assoc, G.suppE a b (by rintro rfl; exact ha hb), smul_zero]
/-- 要求G.π a*g*G.π b=G.π a*G.π b -/
def sMon5 (g:M.toSMS.saEnd):Prop := ∀ a b, a ≤ b → G.π a*g*G.π b = G.π a*G.π b
variable {G}
/-- 用量化式刻画G.sMon5 g -/
theorem sMonIffAdd:G.sMon5 g ↔ ∀ i, (G.oneLeRk i).sub3 (g-1) ≤ G.oneLeRk (i+1) := by
  simp only [mulIff39, mul_sub, sub_mul, mul_one, sub_eq_zero]
  exact ⟨fun h i a ha b hb => h a b (by omega), fun h a b hab => h b a (by omega) b le_rfl⟩
/-- 整数运算得Stab g (G.oneLeRk i) -/
theorem sMon5.adjLeSm (h:G.sMon5 g) (i:ℤ):Stab g (G.oneLeRk i) :=
  G.mulIff39.2 fun a ha b hb => by rw [h a b (by omega), G.suppE a b (by omega)]
/-- 改写得G.sMon5 (f*g) -/
theorem sMon5.mul (hf:G.sMon5 f) (hg:G.sMon5 g):G.sMon5 (f*g) := by
  refine sMonIffAdd.2 fun i => ?_
  rw [show f*g-1 = (f-1)*g+(g-1) by rw [sub_mul,one_mul]; abel]
  refine (Sub.addBd11 _ _ _).trans (sup_le ?_ (sMonIffAdd.1 hg i))
  rw [Sub.mul15]
  exact (Sub.monotoneLLe _ (hg.adjLeSm i)).trans (sMonIffAdd.1 hf i)
/-- 分情形得g=1 -/
theorem sMon5.cEqOne (h:G.sMon5 g) (h': ∀ i, Stab g (G.valStrictBd2 i)):g = 1 := by
  refine G.fEqG3 fun a b => ?_
  rw [mul_one]
  rcases le_or_gt a b with hab | hab
  · exact h a b hab
  · rw [G.mulIff18.1 (h' a) a le_rfl b hab, G.suppE a b hab.ne']
end SASupp2
end APF.ResGeo
end
end
