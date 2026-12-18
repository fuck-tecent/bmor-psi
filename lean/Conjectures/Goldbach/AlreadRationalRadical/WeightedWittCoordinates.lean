import Conjectures.Goldbach.AlreadRationalRadical.MeasureExtension

/-! 用单项式支撑的权控制代入后的滤过层，并研究维特坐标多项式的偏导数。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- Q.M18194 -/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal
variable {σ R:Type*} [CommRing R] {w:σ → ℕ}
namespace WtEqZero
/-- 将weight值化为u v -/
theorem finsupp10 {M:Type*} [AddCommMonoid M] (u:σ → M) (v:σ) :
    Finsupp.weight u (Finsupp.single v 1) = u v := by
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]
/-- 反证得a=0 -/
theorem aEqZero4 {c:R} {a:σ →₀ ℕ} (ha:a ∈ (C c:MvPolynomial σ R).support):a = 0 := by
  classical
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h0
  · exact h0.symm
  · exact absurd rfl ha
/-- 反证得a=Finsupp.single v 1 -/
theorem aEqFinsupp {v:σ} {a:σ →₀ ℕ} (ha:a ∈ (X v:MvPolynomial σ R).support) :
    a = Finsupp.single v 1 := by
  classical
  rw [mem_support_iff, coeff_X] at ha
  split_ifs at ha with h0
  · exact h0.symm
  · exact absurd rfl ha
end WtEqZero
open WtEqZero
/-- 维特辅助式中有PolyH w N' P -/
theorem PolyH.mono {N N':ℕ} {P:MvPolynomial σ R} (h:PolyH w N P) (hN:N ≤ N'):PolyH w N' P :=
  fun a ha => (h a ha).trans hN
/-- 推出SuppFinsupp w s' P -/
theorem SuppFinsupp.mono {s s':ℕ} {P:MvPolynomial σ R} (h:SuppFinsupp w s P) (hs:s' ≤ s):SuppFinsupp w s' P :=
  fun a ha => hs.trans (h a ha)
/-- 化简验证PolyH -/
theorem PolyH.aevalIff (N:ℕ):PolyH w N (0:MvPolynomial σ R) := fun a ha => by simp at ha
/-- 化简验证SuppFinsupp -/
theorem SuppFinsupp.aevalIff (s:ℕ):SuppFinsupp w s (0:MvPolynomial σ R) := fun a ha => by simp at ha
/-- 推出SuppFinsupp w 0 P -/
theorem SuppFinsupp.numEqOne (P:MvPolynomial σ R):SuppFinsupp w 0 P := fun _ _ => Nat.zero_le _
/-- 化简验证PolyH -/
theorem PolyH.C (N:ℕ) (c:R):PolyH w N (C c:MvPolynomial σ R) := fun a ha => by
  rw [aEqZero4 ha]; simp
/-- 推出PolyH w N (P+Q) -/
theorem PolyH.add {N:ℕ} {P Q:MvPolynomial σ R} (h:PolyH w N P) (h':PolyH w N Q):PolyH w N (P+Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.mp (support_add ha) with h1 | h1
  exacts [h a h1, h' a h1]
/-- 推出SuppFinsupp w s (P+Q) -/
theorem SuppFinsupp.add {s:ℕ} {P Q:MvPolynomial σ R} (h:SuppFinsupp w s P) (h':SuppFinsupp w s Q):SuppFinsupp w s (P+Q) := by
  classical
  intro a ha
  rcases Finset.mem_union.mp (support_add ha) with h1 | h1
  exacts [h a h1, h' a h1]
/-- 化简得PolyH w N (-P) -/
theorem PolyH.exAlgClos {N:ℕ} {P:MvPolynomial σ R} (h:PolyH w N P):PolyH w N (-P) :=
  fun a ha => h a (by simpa using ha)
/-- 化简得SuppFinsupp w s (-P) -/
theorem SuppFinsupp.exAlgClos {s:ℕ} {P:MvPolynomial σ R} (h:SuppFinsupp w s P):SuppFinsupp w s (-P) :=
  fun a ha => h a (by simpa using ha)
/-- 化简得PolyH w N (c•P) -/
theorem PolyH.smul {N:ℕ} {P:MvPolynomial σ R} (c:R) (h:PolyH w N P):PolyH w N (c • P) := by
  intro a ha; apply h; rw [mem_support_iff] at ha ⊢; intro h0; apply ha; simp [h0]
/-- 化简得SuppFinsupp w s (c•P) -/
theorem SuppFinsupp.smul {s:ℕ} {P:MvPolynomial σ R} (c:R) (h:SuppFinsupp w s P):SuppFinsupp w s (c • P) := by
  intro a ha; apply h; rw [mem_support_iff] at ha ⊢; intro h0; apply ha; simp [h0]
/-- 对t归纳证求和保持PolyH -/
theorem PolyH.mprA {ι:Type*} {t:Finset ι} {N:ℕ} {P:ι → MvPolynomial σ R}
    (h: ∀ i ∈ t, PolyH w N (P i)):PolyH w N (∑ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using PolyH.aevalIff N
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))
/-- 对t归纳证求和保持SuppFinsupp -/
theorem SuppFinsupp.mprA {ι:Type*} {t:Finset ι} {s:ℕ} {P:ι → MvPolynomial σ R}
    (h: ∀ i ∈ t, SuppFinsupp w s (P i)):SuppFinsupp w s (∑ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using SuppFinsupp.aevalIff s
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))
/-- 改写得PolyH w (N+N') (P*Q) -/
theorem PolyH.mul {N N':ℕ} {P Q:MvPolynomial σ R} (h:PolyH w N P) (h':PolyH w N' Q) :
    PolyH w (N+N') (P*Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul P Q ha)
  rw [map_add]; exact add_le_add (h b hb) (h' c hc)
/-- 改写得SuppFinsupp w (s+s') (P*Q) -/
theorem SuppFinsupp.mul {s s':ℕ} {P Q:MvPolynomial σ R} (h:SuppFinsupp w s P) (h':SuppFinsupp w s' Q) :
    SuppFinsupp w (s+s') (P*Q) := by
  classical
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul P Q ha)
  rw [map_add]; exact add_le_add (h b hb) (h' c hc)
/-- 对t归纳证求和保持PolyH -/
theorem PolyH.inlMemInr {ι:Type*} {t:Finset ι} {N:ι → ℕ} {P:ι → MvPolynomial σ R}
    (h: ∀ i ∈ t, PolyH w (N i) (P i)):PolyH w (∑ i ∈ t, N i) (∏ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (PolyH.C (w := w) 0 (1:R))
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
/-- 对t归纳证求和保持SuppFinsupp -/
theorem SuppFinsupp.inlMemInr {ι:Type*} {t:Finset ι} {s:ι → ℕ} {P:ι → MvPolynomial σ R}
    (h: ∀ i ∈ t, SuppFinsupp w (s i) (P i)):SuppFinsupp w (∑ i ∈ t, s i) (∏ i ∈ t, P i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (SuppFinsupp.numEqOne (w := w) (1:MvPolynomial σ R))
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
/-- 化简证PolyH的等价判据 -/
theorem polyIffWt (N:ℕ) (P:MvPolynomial σ R):PolyH w N P ↔ weightedTotalDegree w P ≤ N := by
  simp [PolyH, weightedTotalDegree, Finset.sup_le_iff]
namespace WtEqZero
variable (w) in
/-- 用积定义eval26 -/
def eval26:MvPolynomial σ R →ₐ[R] (MvPolynomial σ R)[X] :=
  aeval fun v => Polynomial.C (X v)*Polynomial.X^(w v)
/-- 逐项，将eval26化为积 -/
theorem evalIdEqPoly2 (a:σ →₀ ℕ) (c:R) :
    eval26 w (monomial a c) = Polynomial.C (monomial a c)*Polynomial.X^Finsupp.weight w a := by
  classical
  rw [eval26, aeval_monomial, monomial_eq, Finsupp.weight_apply]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum,
    map_mul, map_prod, map_pow, Polynomial.algebraMap_apply, algebraMap_eq, smul_eq_mul]
  rw [mul_assoc]; congr 3
  exact Finset.sum_congr rfl fun v _ => mul_comm _ _
/-- 由map_sum推得evalEqHom -/
theorem evalEqHom (P:MvPolynomial σ R) (j:ℕ) :
    (eval26 w P).coeff j = weightedHomogeneousComponent w j P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff, weightedHomogeneousComponent_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [evalIdEqPoly2, Polynomial.coeff_C_mul_X_pow]
  by_cases h:Finsupp.weight w a = j
  · simp [h]
  · simp [h, Ne.symm h]
/-- 用外延性得P=0 -/
theorem pEqZero8 {P:MvPolynomial σ R} (h:eval26 w P = 0):P = 0 := by
  classical
  ext a
  have h1 := congrArg (fun q => q.coeff (Finsupp.weight w a)) h
  simp only [evalEqHom, Polynomial.coeff_zero] at h1
  have := coeff35 a h1
  simpa [coeff_weightedHomogeneousComponent] using this
/-- 由evalEqHom推得evalEqDeg -/
theorem evalEqDeg {P:MvPolynomial σ R} (hP:P ≠ 0) :
    (eval26 w P).natDegree = weightedTotalDegree w P := by
  classical
  have hNeA:P.support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image P.support (Finsupp.weight w) hNeA
  have htop:weightedTotalDegree w P = Finsupp.weight w a :=
    le_antisymm (Finset.sup_le hmax) (le_weightedTotalDegree w ha)
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [evalEqHom]
    exact weightedHomogeneousComponent_eq_zero _ _ hj
  · rw [evalEqHom, htop]
    intro h0
    have := coeff35 a h0
    simp [coeff_weightedHomogeneousComponent] at this
    exact (mem_support_iff.1 ha) this
/-- 用幂刻画SuppFinsupp w s P -/
theorem polyIff6 (s:ℕ) (P:MvPolynomial σ R) :
    SuppFinsupp w s P ↔ Polynomial.X^s ∣ eval26 w P := by
  classical
  rw [Polynomial.X_pow_dvd_iff]
  constructor
  · intro h d hd
    rw [evalEqHom]
    apply weightedHomogeneousComponent_eq_zero'
    intro a ha hw
    have := h a ha
    omega
  · intro h a ha
    by_contra hlt
    push Not at hlt
    have h2 := h _ hlt
    rw [evalEqHom] at h2
    have := coeff35 a h2
    simp [coeff_weightedHomogeneousComponent] at this
    exact (mem_support_iff.1 ha) this
open Classical in
/-- 反证证属于supported的判据 -/
theorem suppIffPolyCond (t:Set σ) (P:MvPolynomial σ R) :
    P ∈ supported R t ↔ PolyH (fun v => if v ∈ t then 0 else 1) 0 P := by
  rw [mem_supported]
  constructor
  · intro h a ha
    rw [Nat.le_zero, Finsupp.weight_apply, Finsupp.sum]
    apply Finset.sum_eq_zero
    intro v hvAux
    have:v ∈ t := h (Finset.mem_coe.2 ((mem_vars_iff_mem_support v).2 ⟨a, ha, hvAux⟩))
    simp [this]
  · intro h v hvAux
    obtain ⟨a, ha, hva⟩ := (mem_vars_iff_mem_support v).1 (Finset.mem_coe.1 hvAux)
    by_contra hvt
    have h1 := h a ha
    rw [Nat.le_zero, Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_zero_iff] at h1
    have h2 := h1 v hva
    simp [hvt] at h2
    exact (Finsupp.mem_support_iff.1 hva) h2
end WtEqZero
/-- 由natDegree_mul推得wtDeg -/
theorem wtDeg [IsDomain R] {P Q:MvPolynomial σ R} (hP:P ≠ 0) (hQ:Q ≠ 0) :
    weightedTotalDegree w (P*Q) = weightedTotalDegree w P+weightedTotalDegree w Q := by
  rw [← evalEqDeg (mul_ne_zero hP hQ), ← evalEqDeg hP, ← evalEqDeg hQ, map_mul]
  exact Polynomial.natDegree_mul (fun h => hP (pEqZero8 h)) (fun h => hQ (pEqZero8 h))
/-- 改写证整数运算得PolyH w N Q -/
theorem PolyH.actA [IsDomain R] {N:ℕ} {P Q:MvPolynomial σ R} (h:PolyH w N P) (hP:P ≠ 0)
    (hd:Q ∣ P):PolyH w N Q := by
  obtain ⟨S, rfl⟩ := hd
  have hQ:Q ≠ 0 := left_ne_zero_of_mul hP
  have hS:S ≠ 0 := right_ne_zero_of_mul hP
  rw [polyIffWt] at h ⊢
  rw [wtDeg hQ hS] at h
  omega
/-- 化简得SuppFinsupp w s P -/
theorem SuppFinsupp.aAux [IsDomain R] {s:ℕ} {P U:MvPolynomial σ R} (h:SuppFinsupp w s (U*P))
    (hU:constantCoeff U ≠ 0):SuppFinsupp w s P := by
  rw [polyIff6] at h ⊢
  rw [map_mul] at h
  refine Prime.pow_dvd_of_dvd_mul_left Polynomial.prime_X s ?_ h
  rw [Polynomial.X_dvd_iff, evalEqHom]
  intro h0
  have := coeff35 0 h0
  apply hU
  simpa [constantCoeff_eq, coeff_weightedHomogeneousComponent] using this
/-- 改写得Q∈supported R t -/
theorem qMemSupp [IsDomain R] {t:Set σ} {P Q:MvPolynomial σ R} (h:P ∈ supported R t)
    (hP:P ≠ 0) (hd:Q ∣ P):Q ∈ supported R t := by
  rw [suppIffPolyCond] at h ⊢
  exact h.actA hP hd
/-- 由x和carrier构造mvP14 -/
def mvP14 (R:Type*) [CommRing R] (u:σ → ℤ):MulSubgroups (MvPolynomial σ R) where
  F x := { carrier := {P | ∀ a ∈ P.support, Finsupp.weight u a ≤ x}
           zero_mem' := fun a ha => by simp at ha, add_mem' := fun {P Q} hP hQ a ha => by
             classical
             rcases Finset.mem_union.mp (support_add ha) with h | h
             exacts [hP a h, hQ a h]
           neg_mem' := fun {P} hP a ha => hP a (by simpa using ha) }
  one := by
    show ∀ a ∈ (1:MvPolynomial σ R).support, Finsupp.weight u a ≤ 0
    intro a ha
    rw [← C_1] at ha
    rw [aEqZero4 ha]; simp
  mul := by
    intro x y a b ha hb
    show ∀ c ∈ (a*b).support, Finsupp.weight u c ≤ x+y
    classical
    intro c hc
    obtain ⟨d, hd, e, he, rfl⟩ := Finset.mem_add.mp (support_mul a b hc)
    rw [map_add]; exact add_le_add (ha d hd) (hb e he)
/-- 按定义证属于F的判据 -/
theorem mvPIffSupp {u:σ → ℤ} {x:ℤ} {P:MvPolynomial σ R} :
    P ∈ (mvP14 R u).F x ↔ ∀ a ∈ P.support, Finsupp.weight u a ≤ x := Iff.rfl
/-- 维特辅助式中F单调 -/
theorem monotoneMvP (u:σ → ℤ):Monotone (mvP14 R u).F := fun _x _y hxy _P hP =>
  mvPIffSupp.2 fun a ha => (mvPIffSupp.1 hP a ha).trans hxy
/-- 化简得C c∈(mvP14 R u).F 0 -/
theorem mvPMem (u:σ → ℤ) (c:R):C c ∈ (mvP14 R u).F 0 :=
  mvPIffSupp.2 fun a ha => by rw [aEqZero4 ha]; simp
/-- 改写得X v∈(mvP14 R u).F (u v) -/
theorem mvPMem2 (u:σ → ℤ) (v:σ):X v ∈ (mvP14 R u).F (u v) :=
  mvPIffSupp.2 fun a ha => by rw [aEqFinsupp ha, finsupp10]
/-- 将Finsupp.weight化为权重 -/
theorem finsupp2 (a:σ →₀ ℕ) :
    Finsupp.weight (fun v => (w v:ℤ)) a = (Finsupp.weight w a:ℕ) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
/-- 对r归纳得a^r∈Φ.F (r*x) -/
theorem MulSubgroups.pow {S:Type*} [CommRing S] (Φ:MulSubgroups S) {x:ℤ} {a:S} (h:a ∈ Φ.F x) (r:ℕ) :
    a^r ∈ Φ.F (r*x) := by
  induction r with
  | zero => simpa using Φ.one
  | succ r ih =>
    have := Φ.mul ih h
    rw [pow_succ]
    convert this using 2
    push_cast; ring
/-- 对t归纳证连乘属于和式 -/
theorem MulSubgroups.inlMemInr {S ι:Type*} [CommRing S] (Φ:MulSubgroups S) {t:Finset ι} {x:ι → ℤ} {a:ι → S}
    (h: ∀ i ∈ t, a i ∈ Φ.F (x i)): ∏ i ∈ t, a i ∈ Φ.F (∑ i ∈ t, x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Φ.mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
/-- 改写证c属于Φ.F 0 -/
theorem MulSubgroups.natAbsMvP {S:Type*} [CommRing S] (Φ:MulSubgroups S) (c:ℤ):(c:S) ∈ Φ.F 0 := by
  rw [← zsmul_one]
  exact AddSubgroup.zsmul_mem _ Φ.one c
namespace WtEqZero
/-- 化简证积属于Φ.F -/
theorem filterCl.term {S:Type*} [CommRing S] [Algebra R S] (Φ:MulSubgroups S)
    (hR: ∀ c:R, algebraMap R S c ∈ Φ.F 0) (u:σ → ℤ) (g:σ → S) (P:MvPolynomial σ R)
    (hg: ∀ v ∈ P.vars, g v ∈ Φ.F (u v)) (a:σ →₀ ℕ) (ha:a ∈ P.support) :
    algebraMap R S (AddMonoidAlgebra.coeff P a) * ∏ i ∈ a.support, g i^a i ∈ Φ.F (Finsupp.weight u a) := by
  have h2: ∏ i ∈ a.support, g i^a i ∈ Φ.F (∑ i ∈ a.support, (a i:ℤ)*u i) :=
    WVD.MulSubgroups.inlMemInr Φ fun i hi => WVD.MulSubgroups.pow Φ (hg i ((mem_vars_iff_mem_support i).2 ⟨a, ha, hi⟩)) (a i)
  have := Φ.mul (hR (AddMonoidAlgebra.coeff P a)) h2
  rw [zero_add] at this
  convert this using 2
  simp [Finsupp.weight_apply, Finsupp.sum]
end WtEqZero
/-- 改写得aeval g P∈Φ.F x -/
theorem MulSubgroups.mvPEqMap2 {S:Type*} [CommRing S] [Algebra R S] (Φ:MulSubgroups S)
    (hR: ∀ c:R, algebraMap R S c ∈ Φ.F 0) (u:σ → ℤ) (g:σ → S) (x:ℤ) (P:MvPolynomial σ R)
    (hg: ∀ v ∈ P.vars, g v ∈ Φ.F (u v)) (hP: ∀ a ∈ P.support, Finsupp.weight u a = x) :
    aeval g P ∈ Φ.F x := by
  rw [aeval_def, eval₂_eq]
  refine sum_mem fun a ha => ?_
  rw [← hP a ha]
  exact WtEqZero.filterCl.term Φ hR u g P hg a ha
/-- 改写得aeval g P∈Φ.F x -/
theorem MulSubgroups.mvPLeSupp {S:Type*} [CommRing S] [Algebra R S] (Φ:MulSubgroups S) (hm:Monotone Φ.F)
    (hR: ∀ c:R, algebraMap R S c ∈ Φ.F 0) (u:σ → ℤ) (g:σ → S) (x:ℤ) (P:MvPolynomial σ R)
    (hg: ∀ v ∈ P.vars, g v ∈ Φ.F (u v)) (hP: ∀ a ∈ P.support, Finsupp.weight u a ≤ x) :
    aeval g P ∈ Φ.F x := by
  rw [aeval_def, eval₂_eq]
  refine sum_mem fun a ha => ?_
  exact hm (hP a ha) (WtEqZero.filterCl.term Φ hR u g P hg a ha)
end WVD
end
end

/- Q.M31110 -/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal
namespace depSR
variable {p:ℕ} [Fact p.Prime]
/-- 逐系数构造维特向量 -/
def matGtEval {S:Type*} [CommRing S] (x:S) (a:WittVector p S):WittVector p S :=
  WittVector.mk p fun j => x^p^j*a.coeff j
/-- 化简证映射与matGtEval换序 -/
theorem wittVec107 {R S:Type*} [CommRing R] [CommRing S] (f:R →+* S) (x:R)
    (a:WittVector p R):WittVector.map f (matGtEval x a) = matGtEval (f x) (WittVector.map f a) := by
  ext j; simp [matGtEval, WittVector.map_coeff]
/-- 逐项，将积写作matGtEval值 -/
theorem wittVec129 {σ:Type*} (x:MvPolynomial σ ℚ) (a:WittVector p (MvPolynomial σ ℚ)) :
    WittVector.teichmuller p x*a = matGtEval x a := by
  apply (WittVector.ghostMap.bijective_of_invertible p (MvPolynomial σ ℚ)).1
  rw [map_mul]
  ext1 n
  simp only [Pi.mul_apply, WittVector.ghostMap_apply, WittVector.ghostComponent_teichmuller]
  simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial, matGtEval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi':i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have e:(x^p^i)^p^(n-i) = x^p^n := by
    rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hi']
  rw [mul_pow, e]; ring
/-- 将积写作matGtEval值 -/
theorem wittVec90 {σ:Type*} (x:MvPolynomial σ ℤ) (a:WittVector p (MvPolynomial σ ℤ)) :
    WittVector.teichmuller p x*a = matGtEval x a := by
  refine WittVector.map_injective (MvPolynomial.map (Int.castRingHom ℚ))
    (MvPolynomial.map_injective _ Int.cast_injective) ?_
  rw [map_mul, WittVector.map_teichmuller, wittVec107, wittVec129]
/-- 将积写作matGtEval值 -/
theorem wittVec97 {S:Type*} [CommRing S] (x:S) (a:WittVector p S) :
    WittVector.teichmuller p x*a = matGtEval x a := by
  let f:MvPolynomial (Option ℕ) ℤ →+* S :=
    MvPolynomial.eval₂Hom (Int.castRingHom S) fun o => o.elim x a.coeff
  have hx:f (X none) = x := by simp [f]
  have ha:WittVector.map f (WittVector.mk p fun i => (X (some i):MvPolynomial (Option ℕ) ℤ)) = a := by
    ext i; simp [f, WittVector.map_coeff]
  have := congrArg (WittVector.map f)
    (wittVec90 (p := p) (X none:MvPolynomial (Option ℕ) ℤ) (WittVector.mk p fun i => X (some i)))
  rwa [map_mul, WittVector.map_teichmuller, wittVec107, hx, ha] at this
end depSR
variable {p:ℕ} [Fact p.Prime] {S:Type*} [CommRing S] {Φ:MulSubgroups S} {γ δ:ℤ} {m:ℕ}
  {a b:WittVector p S}
/-- 把系数化为积 -/
theorem wittEqCoeff (x:S) (a:WittVector p S) (j:ℕ) :
    (WittVector.teichmuller p x*a).coeff j = x^p^j*a.coeff j := by
  rw [depSR.wittVec97]; simp [depSR.matGtEval]
namespace depSR
variable {p:ℕ} [Fact p.Prime] {S:Type*} [CommRing S]
/-- 取单点支撑的代数元 -/
def fIdeal (Φ:MulSubgroups S):Subring (LaurentPolynomial S) := {
  carrier := {f | ∀ x, f.coeff x ∈ Φ.F x}
  mul_mem' {f g} hf hg x := by
    rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
    refine AddSubgroup.sum_mem _ fun h _ => ?_
    have := Φ.mul (hf h) (hg (-h+x))
    rwa [add_neg_cancel_left] at this
  one_mem' x := by
    have e:(1:LaurentPolynomial S) = AddMonoidAlgebra.single 0 1 := rfl
    rw [e, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst h; exact Φ.one
    · exact zero_mem _, add_mem' {f g} hf hg x := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact add_mem (hf x) (hg x)
  zero_mem' x := by simp
  neg_mem' {f} hf x := by
    rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]; exact neg_mem (hf x) }
/-- 分类证属于fIdeal Φ的判据 -/
theorem amAlgIff {Φ:MulSubgroups S} (x:ℤ) (s:S) :
    AddMonoidAlgebra.single x s ∈ fIdeal Φ ↔ s ∈ Φ.F x := by
  constructor
  · intro h; have := h x
    rwa [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at this
  · intro h y
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with e
    · subst e; exact h
    · exact zero_mem _
/-- 用值域定义srVec2 -/
def srVec2 (A:Subring S):Subring (WittVector p S) := (WittVector.map A.subtype).range
/-- 用外延性证属于srVec2的判据 -/
theorem coeffIff24 {A:Subring S} {w:WittVector p S}:w ∈ srVec2 A ↔ ∀ j, w.coeff j ∈ A := by
  constructor
  · rintro ⟨v, rfl⟩ j; rw [WittVector.map_coeff]; exact (v.coeff j).2
  · intro h
    refine ⟨WittVector.mk p fun j => ⟨w.coeff j, h j⟩, ?_⟩
    ext j; simp [WittVector.map_coeff]
/-- 用积定义domDeg -/
def domDeg (γ:ℤ) (c:WittVector p S):WittVector p (LaurentPolynomial S) :=
  WittVector.teichmuller p (LaurentPolynomial.T γ)*WittVector.map LaurentPolynomial.C c
/-- 环化简证属于srVec2的判据 -/
theorem coeffIff25 {Φ:MulSubgroups S} {γ:ℤ} {c:WittVector p S} :
    domDeg γ c ∈ srVec2 (fIdeal Φ) ↔ ∀ j, c.coeff j ∈ Φ.F (γ*(p:ℤ)^j) := by
  rw [coeffIff24]
  refine forall_congr' fun j => ?_
  rw [domDeg, wittEqCoeff, WittVector.map_coeff, LaurentPolynomial.T_pow, mul_comm,
    ← LaurentPolynomial.single_eq_C_mul_T, amAlgIff]
  have e:((p^j:ℕ):ℤ)*γ = γ*(p:ℤ)^j := by push_cast; ring
  rw [e]
/-- 证明domDeg保持加法 -/
theorem add15 (γ:ℤ) (c d:WittVector p S):domDeg γ (c+d) = domDeg γ c+domDeg γ d := by
  simp [domDeg, mul_add]
/-- 改写得domDeg γ (-c)=-domDeg γ c -/
theorem mapNegNegEq (γ:ℤ) (c:WittVector p S):domDeg γ (-c) = -domDeg γ c := by
  rw [domDeg, domDeg, map_neg, mul_neg]
/-- 证明domDeg保持乘法 -/
theorem addEqMul8 (γ δ:ℤ) (c d:WittVector p S):domDeg (γ+δ) (c*d) = domDeg γ c*domDeg δ d := by
  simp only [domDeg, map_mul, LaurentPolynomial.T_add]; ring
/-- 逐系数构造维特向量 -/
def algIndepEqZero (m:ℕ) (a:WittVector p S):WittVector p S :=
  WittVector.mk p fun j => if j ≤ m then a.coeff j else 0
omit [Fact (Nat.Prime p)] in
/-- 把系数化为a.coeff j -/
theorem coeff130 {m j:ℕ} (a:WittVector p S) (h:j ≤ m):(algIndepEqZero m a).coeff j = a.coeff j := by
  simp [algIndepEqZero, h]
/-- 分类证domDeg属于srVec2 -/
theorem exSupp {Φ:MulSubgroups S} {γ:ℤ} {m:ℕ} {a:WittVector p S} (h:AnalyticAtH Φ γ m a) :
    domDeg γ (algIndepEqZero m a) ∈ srVec2 (fIdeal Φ) := by
  rw [coeffIff25]; intro j
  simp only [algIndepEqZero, WittVector.coeff_mk]
  split_ifs with hj
  · exact h j hj
  · exact zero_mem _
/-- 改写得AnalyticAtH Φ γ m a -/
theorem coeffIff19 {Φ:MulSubgroups S} {γ:ℤ} {m:ℕ} {c a:WittVector p S} (h:domDeg γ c ∈ srVec2 (fIdeal Φ))
    (e: ∀ j ≤ m, a.coeff j = c.coeff j):AnalyticAtH Φ γ m a := fun j hj => by
  rw [e j hj]; exact coeffIff25.1 h j
end depSR
open depSR
variable {p:ℕ} [Fact p.Prime] {S:Type*} [CommRing S] {Φ:MulSubgroups S} {γ δ:ℤ} {m:ℕ}
  {a b:WittVector p S}
/-- 用量化式刻画truncate -/
theorem wittIffCoeff:WittVector.truncate (m+1) a = WittVector.truncate (m+1) b ↔
    ∀ j ≤ m, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have := congrArg (TruncatedWittVector.coeff ⟨j, by omega⟩) h
    simpa [TruncatedWittVector.coeff_truncate] using this
  · intro h
    exact TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      exact h i (by omega)
namespace depSR
/-- a换成b不改变truncate -/
theorem ps4 {m:ℕ} {a b:WittVector p S} (h: ∀ j ≤ m, a.coeff j = b.coeff j) :
    WittVector.truncate (m+1) a = WittVector.truncate (m+1) b := wittIffCoeff.2 h
/-- 比较truncate第2个输入 -/
theorem wittVecE26 (m:ℕ) (a:WittVector p S) :
    WittVector.truncate (m+1) (algIndepEqZero m a) = WittVector.truncate (m+1) a :=
  ps4 fun _j hj => coeff130 a hj
end depSR
/-- 用zero_mem推出AnalyticAtH -/
theorem AnalyticAtH.aevalIff:AnalyticAtH Φ γ m (0:WittVector p S) := fun j _ => by
  rw [WittVector.zero_coeff]; exact zero_mem _
/-- 用zero_mem推出AnalyticAtH -/
theorem AnalyticAtH.ackMem:AnalyticAtH Φ 0 m (1:WittVector p S) := fun j _ => by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [WittVector.one_coeff_zero]; simpa using Φ.one
  · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj]; exact zero_mem _
omit [Fact (Nat.Prime p)] in
/-- 推出AnalyticAtH Φ δ m a -/
theorem AnalyticAtH.ofeqA (ha:AnalyticAtH Φ γ m a) (e:γ = δ):AnalyticAtH Φ δ m a := e ▸ ha
/-- 改写得AnalyticAtH Φ γ m (a+b) -/
theorem AnalyticAtH.add (ha:AnalyticAtH Φ γ m a) (hb:AnalyticAtH Φ γ m b):AnalyticAtH Φ γ m (a+b) := by
  refine coeffIff19 (c := algIndepEqZero m a+algIndepEqZero m b) ?_ ?_
  · rw [add15]; exact add_mem (exSupp ha) (exSupp hb)
  · refine wittIffCoeff.1 ?_
    rw [map_add, map_add, wittVecE26, wittVecE26]
/-- 改写得AnalyticAtH Φ γ m (-a) -/
theorem AnalyticAtH.exAlgClos (ha:AnalyticAtH Φ γ m a):AnalyticAtH Φ γ m (-a) := by
  refine coeffIff19 (c := -algIndepEqZero m a) ?_ ?_
  · rw [mapNegNegEq]; exact neg_mem (exSupp ha)
  · refine wittIffCoeff.1 ?_
    rw [map_neg, map_neg, wittVecE26]
/-- 推出AnalyticAtH Φ (γ+δ) m (a*b) -/
theorem AnalyticAtH.mul (ha:AnalyticAtH Φ γ m a) (hb:AnalyticAtH Φ δ m b):AnalyticAtH Φ (γ+δ) m (a*b) := by
  refine coeffIff19 (c := algIndepEqZero m a*algIndepEqZero m b) ?_ ?_
  · rw [addEqMul8]; exact mul_mem (exSupp ha) (exSupp hb)
  · refine wittIffCoeff.1 ?_
    rw [map_mul, map_mul, wittVecE26, wittVecE26]
/-- 推出AnalyticAtH Φ (r*γ) m (a^r) -/
theorem AnalyticAtH.pow (ha:AnalyticAtH Φ γ m a) (r:ℕ):AnalyticAtH Φ (r*γ) m (a^r) := by
  induction r with
  | zero => rw [pow_zero]; exact AnalyticAtH.ackMem.ofeqA (by simp)
  | succ r ih => rw [pow_succ]; exact (ih.mul ha).ofeqA (by push_cast; ring)
/-- 对t归纳证求和保持AnalyticAtH -/
theorem AnalyticAtH.mprA {ι:Type*} {t:Finset ι} {c:ι → WittVector p S} (h: ∀ i ∈ t, AnalyticAtH Φ γ m (c i)) :
    AnalyticAtH Φ γ m (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact AnalyticAtH.aevalIff
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun l hl => h l (Finset.mem_insert_of_mem hl))
/-- 用zero_mem推出AnalyticAtH -/
theorem AnalyticAtH.lamVec {x:S} (hx:x ∈ Φ.F γ):AnalyticAtH Φ γ m (WittVector.teichmuller p x) := fun j _ => by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [WittVector.teichmuller_coeff_zero]; simpa using hx
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hj]; exact zero_mem _
omit [Fact (Nat.Prime p)] in
/-- 推出AnalyticAtH Φ δ m a -/
theorem AnalyticAtH.mono (hm:Monotone Φ.F) (ha:AnalyticAtH Φ γ m a) (h:γ ≤ δ):AnalyticAtH Φ δ m a :=
  fun j hj => hm (mul_le_mul_of_nonneg_right h (by positivity)) (ha j hj)
/-- 用hk推出AnalyticAtH -/
theorem AnalyticAtH.coeffEqSupp {k:Type*} [CommRing k] [Algebra k S] (hk: ∀ c:k, algebraMap k S c ∈ Φ.F 0)
    (c:WittVector p k):AnalyticAtH Φ 0 m (coeffEqSupp p k S c) := fun j _ => by
  rw [WVD.coeffEqSupp, WittVector.map_coeff, zero_mul]; exact hk _
/-- 用mprA推出AnalyticAtH -/
theorem AnalyticAtH.arActA {n:ℕ} {k:Type*} [CommRing k] [Algebra k S]
    (hk: ∀ c:k, algebraMap k S c ∈ Φ.F 0) (B:Matrix (Fin n) (Fin n) (WittVector p k))
    {z:Fin n → WittVector p S} (hz: ∀ i, AnalyticAtH Φ γ m (z i)) (i:Fin n) :
    AnalyticAtH Φ γ m (arActA B z i) := by
  simp only [WVD.arActA, Matrix.mulVec, dotProduct, Matrix.map_apply]
  exact AnalyticAtH.mprA fun l _ => ((AnalyticAtH.coeffEqSupp hk (B i l)).mul (hz l)).ofeqA (zero_add γ)
namespace depSR
/-- 由zero_add推得coeff17 -/
theorem coeff17 {x y:WittVector p S} {j:ℕ} (hx: ∀ l < j, x.coeff l = 0)
    (hy: ∀ l < j, y.coeff l = 0) :
    (∀ l < j, (x+y).coeff l = 0) ∧ (x+y).coeff j = x.coeff j+y.coeff j := by
  obtain ⟨u, rfl⟩: ∃ u, x = WittVector.verschiebung^[j] u := ⟨_, WittVector.eq_iterate_verschiebung hx⟩
  obtain ⟨v, rfl⟩: ∃ v, y = WittVector.verschiebung^[j] v := ⟨_, WittVector.eq_iterate_verschiebung hy⟩
  rw [← iterate_map_add]
  refine ⟨fun l hl => WittVector.iterate_verschiebung_coeff_eq_zero _ hl, ?_⟩
  have h1 := WittVector.iterate_verschiebung_coeff (u+v) j 0
  have h2 := WittVector.iterate_verschiebung_coeff u j 0
  have h3 := WittVector.iterate_verschiebung_coeff v j 0
  simp only [zero_add] at h1 h2 h3
  rw [h1, h2, h3, WittVector.add_coeff_zero]
end depSR
/-- 线性组合证差属于A -/
theorem coeffA (A:Subring S) (j:ℕ) (ha: ∀ l < j, a.coeff l ∈ A) (hb: ∀ l < j, b.coeff l ∈ A) :
    (a+b).coeff j-a.coeff j-b.coeff j ∈ A := by
  classical
  let P:ℕ → Prop := fun l => l < j
  have selA: ∀ (Q:ℕ → Prop) [DecidablePred Q] (x:WittVector p S) (l:ℕ),
      (WittVector.select Q x).coeff l = if Q l then x.coeff l else 0 := by
    intro Q _ x l; simp [WittVector.select]
  set c := WittVector.select P a+WittVector.select P b with hc
  have hCNotMemAdjoin: ∀ l, c.coeff l ∈ A := by
    have:c ∈ srVec2 A := by
      refine add_mem (coeffIff24.2 fun l => ?_) (coeffIff24.2 fun l => ?_) <;>
      · rw [selA]; split_ifs with h
        · first | exact ha l h | exact hb l h
        · exact zero_mem _
    exact coeffIff24.1 this
  set a2 := WittVector.select (fun i => ¬P i) a
  set b2A := WittVector.select (fun i => ¬P i) b
  set c2 := WittVector.select (fun i => ¬P i) c
  have hi: ∀ (x:WittVector p S), ∀ l < j, (WittVector.select (fun i => ¬P i) x).coeff l = 0 := by
    intro x l hl; rw [selA]; simp [P, hl]
  have e:a+b = WittVector.select P c+(c2+(a2+b2A)) := by
    have singleIdentity:WittVector.select P a+a2 = a := WittVector.select_add_select_not P a
    have evalIdentity:WittVector.select P b+b2A = b := WittVector.select_add_select_not P b
    rw [← add_assoc, WittVector.select_add_select_not, hc]
    linear_combination -singleIdentity-evalIdentity
  have hab := depSR.coeff17 (hi a) (hi b)
  have hcab := depSR.coeff17 (x := c2) (hi c) hab.1
  rw [e, WittVector.coeff_add_of_disjoint j, hcab.2, hab.2]
  · rw [selA, ite_eq_right (lt_irrefl j)]
    have h1:c2.coeff j = c.coeff j := by rw [selA]; simp [P]
    have h2:a2.coeff j = a.coeff j := by rw [selA]; simp [P]
    have h3:b2A.coeff j = b.coeff j := by rw [selA]; simp [P]
    rw [h1, h2, h3]
    convert hCNotMemAdjoin j using 1; ring
  · intro l
    by_cases hl:l < j
    · exact Or.inr (hcab.1 l hl)
    · left; rw [selA, ite_eq_right hl]
end WVD
end
end

/- Q.M97701 -/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal
variable {p:ℕ} [Fact p.Prime] {n:ℕ} {k S S':Type*} [CommRing k] [CommRing S] [CommRing S']
  [Algebra k S] [Algebra k S']
omit [Fact (Nat.Prime p)] in
/-- 推出ev k z (X v)=(z v.1).coeff v.2 -/
theorem depEqCoeff (z:Fin n → WittVector p S) (v:V n):ev k z (X v) = (z v.1).coeff v.2 := by
  simp [ev]
/-- 用外延性证φ与ev换序 -/
theorem sfE (φ:S →ₐ[k] S') (z:Fin n → WittVector p S) (P:MvPolynomial (V n) k) :
    φ (ev k z P) = ev k (fun i => WittVector.map (φ:S →+* S') (z i)) P := by
  have:φ.comp (ev k z) = ev k (fun i => WittVector.map (φ:S →+* S') (z i)) := by
    ext v; simp [ev]
  exact DFunLike.congr_fun this P
/-- 用外延性，将map值化为z i -/
theorem wittEqEval2 (z:Fin n → WittVector p S) (i:Fin n) :
    WittVector.map (ev k z:MvPolynomial (V n) k →+* S) (aevalId p k i) = z i := by
  ext j; simp [ev, aevalId]
/-- 把维特映射化为coeffEqSupp -/
theorem wittVec40 (φ:S →ₐ[k] S') (c:WittVector p k) :
    WittVector.map (φ:S →+* S') (coeffEqSupp p k S c) = coeffEqSupp p k S' c := by
  ext j; simp [coeffEqSupp]
/-- 化简证映射与arActA换序 -/
theorem wittEqAct (φ:S →ₐ[k] S') (B:Matrix (Fin n) (Fin n) (WittVector p k))
    (z:Fin n → WittVector p S) (i:Fin n) :
    WittVector.map (φ:S →+* S') (arActA B z i) =
      arActA B (fun i => WittVector.map (φ:S →+* S') (z i)) i := by
  simp only [arActA, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, wittVec40]
/-- 把维特映射化为wittVec7 -/
theorem wittVec36 (φ:S →+* S') (y:ℕ → S) :
    WittVector.map φ (wittVec7 p y) = wittVec7 p fun j => φ (y j) := by
  ext j; by_cases h:j = 0 <;> simp [wittVec7, h]
/-- 化简核对arActA的等式 -/
theorem arAct4 (B' B:Matrix (Fin n) (Fin n) (WittVector p k)) (z:Fin n → WittVector p S) :
    arActA B' (arActA B z) = arActA (B'*B) z := by
  simp only [arActA, Matrix.mulVec_mulVec, Matrix.map_mul]
/-- 将arActA值化为z -/
theorem arEqEval (z:Fin n → WittVector p S) :
    arActA (1:Matrix (Fin n) (Fin n) (WittVector p k)) z = z := by
  simp [arActA]
/-- arActA与fun换序 -/
theorem arAct5 (B:Matrix (Fin n) (Fin n) (WittVector p k)) (z z':Fin n → WittVector p S) :
    arActA B (fun i => z i+z' i) = fun i => arActA B z i+arActA B z' i :=
  Matrix.mulVec_add _ z z'
omit [Fact (Nat.Prime p)] in
/-- 用外延性得ev k (aevalId p k) P=P -/
theorem depEqQ (P:MvPolynomial (V n) k):ev k (aevalId p k) P = P := by
  have:ev k (aevalId p k) = AlgHom.id k (MvPolynomial (V n) k) := by
    ext v:1; simp [ev, aevalId]
  rw [this]; rfl
/-- 核对arActA对truncate的影响 -/
theorem wittVecE7 {m:ℕ} (B:Matrix (Fin n) (Fin n) (WittVector p k))
    {z z':Fin n → WittVector p S}
    (h: ∀ i, WittVector.truncate m (z i) = WittVector.truncate m (z' i)) (i:Fin n) :
    WittVector.truncate m (arActA B z i) = WittVector.truncate m (arActA B z' i) := by
  simp only [arActA, Matrix.mulVec, dotProduct, map_sum, map_mul, h]
end WVD
end
end

/- Q.M54411 -/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal
variable {p:ℕ} [Fact p.Prime] {S:Type*} [CommRing S] {Φ:MulSubgroups S} {γ δ:ℤ} {m:ℕ}
  {a b:WittVector p S}
namespace ToSum
/-- 用幂定义wittVec6 -/
def wittVec6 (p:ℕ) [Fact p.Prime] {S:Type*} [CommRing S] (i:ℕ) (x:S):WittVector p S :=
  (⇑(WittVector.verschiebung (p := p) (R := S)))^[i] (WittVector.teichmuller p x)
/-- 核对系数与分段式相等 -/
theorem wittVecE18 (i:ℕ) (x:S) (j:ℕ):(wittVec6 p i x).coeff j = if j = i then x else 0 := by
  unfold wittVec6
  rcases lt_trichotomy j i with h | h | h
  · rw [WittVector.iterate_verschiebung_coeff_eq_zero _ h, ite_eq_right h.ne]
  · subst h
    have := WittVector.iterate_verschiebung_coeff (WittVector.teichmuller p x) j 0
    rw [zero_add] at this
    rw [this, ite_eq_left rfl, WittVector.teichmuller_coeff_zero]
  · obtain ⟨k, rfl⟩: ∃ k, j = (k+1)+i := ⟨j-i-1, by omega⟩
    rw [WittVector.iterate_verschiebung_coeff, ite_eq_right (by omega)]
    exact WittVector.teichmuller_coeff_pos (p := p) x (k+1) (Nat.succ_pos k)
/-- 核对系数与分段式相等 -/
theorem rangeEqCoeff2 (a:WittVector p S) (k j:ℕ) :
    (∑ i ∈ Finset.range k, wittVec6 p i (a.coeff i)).coeff j = if j < k then a.coeff j else 0 := by
  induction k generalizing j with
  | zero => simp
  | succ k ih =>
    have hd: ∀ n, (∑ i ∈ Finset.range k, wittVec6 p i (a.coeff i)).coeff n = 0 ∨
        (wittVec6 p k (a.coeff k)).coeff n = 0 := by
      intro n
      rw [ih, wittVecE18]
      by_cases hn:n < k
      · right; rw [ite_eq_right (by omega)]
      · left; rw [ite_eq_right hn]
    rw [Finset.sum_range_succ, WittVector.coeff_add_of_disjoint (h := hd), ih, wittVecE18]
    rcases lt_trichotomy j k with h | h | h
    · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_left (by omega), add_zero]
    · subst h; rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (by omega), zero_add]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
/-- 比较truncate第2个输入 -/
theorem wittVec28 (a:WittVector p S) (m:ℕ):WittVector.truncate (m+1) a =
    WittVector.truncate (m+1) (∑ i ∈ Finset.range (m+1), wittVec6 p i (a.coeff i)) := by
  refine TruncatedWittVector.ext fun i => ?_
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, rangeEqCoeff2, ite_eq_left i.isLt]
/-- 核对幂与teichmuller相等 -/
theorem wittFrob5 [CharP S p] (l:ℕ) (u:S) :
    (⇑(WittVector.frobenius (p := p) (R := S)))^[l] (WittVector.teichmuller p u) =
      WittVector.teichmuller p (u^p^l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih, WittVector.frobenius_eq_map_frobenius,
      WittVector.map_teichmuller, frobenius_def, ← pow_mul, pow_succ]
/-- 将积写作wittVec6值 -/
theorem wittVecE34 [CharP S p] (i l:ℕ) (u w:S) :
    wittVec6 p i u*wittVec6 p l w = wittVec6 p (i+l) (u^p^l*w^p^i) := by
  unfold wittVec6
  rw [WittVector.iterate_verschiebung_mul, wittFrob5, wittFrob5, map_mul]
/-- 推出Coeff3 Φ γ m (wittVec6 p i x) -/
theorem coeffVec2 {i:ℕ} {x:S} (hx:x ∈ Φ.F ((γ+i)*(p:ℤ)^i)):Coeff3 Φ γ m (wittVec6 p i x) := by
  intro j _
  rw [wittVecE18]
  split_ifs with h
  · subst h; exact hx
  · exact zero_mem _
/-- 由同余性得Coeff3 Φ γ m b -/
theorem coeff31 (ha:Coeff3 Φ γ m a)
    (h:WittVector.truncate (m+1) a = WittVector.truncate (m+1) b):Coeff3 Φ γ m b := by
  intro j hj
  have := congrArg (fun x => x.coeff ⟨j, Nat.lt_succ_of_le hj⟩) h
  simp only [WittVector.coeff_truncate] at this
  rw [← this]; exact ha j hj
/-- 要求x.coeff j=0 -/
def Z (n:ℕ) (x:WittVector p S):Prop := ∀ j < n, x.coeff j = 0
/-- 改写得Z (i+l) (x*y) -/
theorem Z.mul [CharP S p] {i l:ℕ} {x y:WittVector p S} (hx:Z i x) (hy:Z l y) :
    Z (i+l) (x*y) := by
  intro j hj
  have ex := WittVector.eq_iterate_verschiebung hx
  have eyA := WittVector.eq_iterate_verschiebung hy
  rw [ex, eyA, WittVector.iterate_verschiebung_mul]
  exact WittVector.iterate_verschiebung_coeff_eq_zero _ hj
/-- 对k归纳得Z (k+1) (a^p^k-1) -/
theorem wittCoeff5 [CharP S p] (h:a.coeff 0 = 1) (k:ℕ):Z (k+1) (a^p^k-1) := by
  have hc: ∀ r:ℕ, WittVector.constantCoeff (a^r) = 1 := fun r => by
    rw [map_pow, show WittVector.constantCoeff a = 1 from h, one_pow]
  induction k with
  | zero =>
    intro j hj
    obtain rfl:j = 0 := by omega
    show WittVector.constantCoeff (a^p^0-1) = 0
    rw [map_sub, hc, map_one, sub_self]
  | succ k ih =>
    have hg:Z 1 (∑ r ∈ Finset.range p, (a^p^k)^r) := by
      intro j hj
      obtain rfl:j = 0 := by omega
      show WittVector.constantCoeff _ = 0
      rw [map_sum]
      simp_rw [← pow_mul, hc]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, CharP.cast_eq_zero]
    have := Z.mul ih hg
    rw [mul_geom_sum, ← pow_mul, ← pow_succ] at this
    exact this
end ToSum
omit [Fact (Nat.Prime p)] in
/-- 线性组合得Coeff3 Φ γ m a -/
theorem AnalyticAtH.toR (hm:Monotone Φ.F) (ha:AnalyticAtH Φ γ m a):Coeff3 Φ γ m a := fun j hj =>
  hm (by
    rw [add_mul]
    have:(0:ℤ) ≤ (j:ℤ)*(p:ℤ)^j := by positivity
    linarith) (ha j hj)
/-- 线性组合得Coeff3 Φ γ m (a+b) -/
theorem Coeff3.add (hm:Monotone Φ.F) (ha:Coeff3 Φ γ m a) (hb:Coeff3 Φ γ m b):Coeff3 Φ γ m (a+b) := by
  intro j hj
  have key: ∀ {c:WittVector p S}, Coeff3 Φ γ m c → AnalyticAtH Φ (γ+j) j c := fun hc i hi =>
    hm (mul_le_mul_of_nonneg_right (by
      have:(i:ℤ) ≤ j := by exact_mod_cast hi
      linarith) (by positivity)) (hc i (hi.trans hj))
  exact (AnalyticAtH.add (key ha) (key hb)) j le_rfl
/-- 对t归纳证求和保持Coeff3 -/
theorem Coeff3.mprA (hm:Monotone Φ.F) {ι:Type*} {t:Finset ι} {c:ι → WittVector p S}
    (h: ∀ i ∈ t, Coeff3 Φ γ m (c i)):Coeff3 Φ γ m (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => intro j _; rw [Finset.sum_empty, WittVector.zero_coeff]; exact zero_mem _
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact Coeff3.add hm (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
/-- 环化简得Coeff3 Φ (γ+δ) m (a*b) -/
theorem Coeff3.mul [CharP S p] (hm:Monotone Φ.F) (ha:Coeff3 Φ γ m a) (hb:Coeff3 Φ δ m b) :
    Coeff3 Φ (γ+δ) m (a*b) := by
  refine ToSum.coeff31 (a := (∑ i ∈ Finset.range (m+1), ToSum.wittVec6 p i (a.coeff i)) *
    (∑ i ∈ Finset.range (m+1), ToSum.wittVec6 p i (b.coeff i))) ?_ ?_
  · rw [Finset.sum_mul_sum]
    refine Coeff3.mprA hm fun i hi => Coeff3.mprA hm fun l hl => ?_
    rw [ToSum.wittVecE34]
    apply ToSum.coeffVec2
    have hi':i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hl':l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have h1 := Φ.pow (ha i hi') (p^l)
    have h2 := Φ.pow (hb l hl') (p^i)
    convert Φ.mul h1 h2 using 2
    push_cast; ring
  · rw [map_mul, map_mul, ← ToSum.wittVec28, ← ToSum.wittVec28]
/-- 对r归纳得Coeff3 Φ 0 m (a^r) -/
theorem Coeff3.pow [CharP S p] (hm:Monotone Φ.F) (ha:Coeff3 Φ 0 m a) (r:ℕ):Coeff3 Φ 0 m (a^r) := by
  induction r with
  | zero => rw [pow_zero]; exact AnalyticAtH.toR hm AnalyticAtH.ackMem
  | succ r ih => rw [pow_succ]; simpa using Coeff3.mul hm ih ha
/-- 推出Coeff3 Φ γ m (arActA B z i) -/
theorem Coeff3.arActA [CharP S p] (hm:Monotone Φ.F) {n:ℕ} {k:Type*} [CommRing k] [Algebra k S]
    (hk: ∀ c:k, algebraMap k S c ∈ Φ.F 0) (B:Matrix (Fin n) (Fin n) (WittVector p k))
    {z:Fin n → WittVector p S} (hz: ∀ i, Coeff3 Φ γ m (z i)) (i:Fin n) :
    Coeff3 Φ γ m (arActA B z i) := by
  simp only [WVD.arActA, Matrix.mulVec, dotProduct, Matrix.map_apply]
  exact Coeff3.mprA hm fun j _ => by simpa using Coeff3.mul hm ((AnalyticAtH.coeffEqSupp hk (B i j)).toR hm) (hz j)
/-- 用外延性证truncate为一 -/
theorem wittEqOne [CharP S p] (h:a.coeff 0 = 1) :
    WittVector.truncate (m+1) (a^p^m) = 1 := by
  have hz := ToSum.wittCoeff5 h m
  have:WittVector.truncate (m+1) (a^p^m-1) = 0 :=
    TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, hz i i.isLt, TruncatedWittVector.coeff_zero]
  rwa [map_sub, map_one, sub_eq_zero] at this
end WVD
end
end

/- Q.M43683 -/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal
variable {p:ℕ} [Fact p.Prime] {n:ℕ} {K:Type*} [Field K] [CharP K p] {Φ:MulSubgroups K} {τ:K}
namespace ToIZero
/-- 归纳得(a^r).coeff 0=a.coeff 0^r -/
theorem coeff24 {S:Type*} [CommRing S] (a:WittVector p S) (r:ℕ) :
    (a^r).coeff 0 = a.coeff 0^r := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]
/-- 比较truncate第2个输入 -/
theorem wittVec9 {S:Type*} [CommRing S] [CharP S p] {m:ℕ} {v:WittVector p S}
    (hvAux:v.coeff 0 = 1) (a:ℕ) :
    WittVector.truncate (m+1) (v^a) = WittVector.truncate (m+1) (v^(a % p^m)) := by
  conv_lhs => rw [← Nat.mod_add_div a (p^m)]
  rw [pow_add, pow_mul, map_mul, map_pow (WittVector.truncate (m+1)) (v^p^m),
    wittEqOne hvAux, one_pow, mul_one]
end ToIZero
end WVD
end
end

/- Q.M07981 -/
section
noncomputable section
namespace WVD
namespace MvPIsHom
open Polynomial
/-- 推出(taylor r f).coeff j=f.coeff j -/
theorem taylorEqCoeff {R:Type*} [CommRing R] (f:R[X]) (r:R) {j:ℕ}
    (hj:f.natDegree ≤ j):(taylor r f).coeff j = f.coeff j := by
  rcases hj.lt_or_eq with h | rfl
  · rw [coeff_eq_zero_of_natDegree_lt h, coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_taylor])]
  · rw [coeff_taylor_natDegree, coeff_natDegree]
/-- 整数运算核对resultant的等式 -/
theorem resultantE {R:Type*} [CommRing R] (f g:R[X]) (r:R) {m n:ℕ}
    (hf:f.natDegree ≤ m) (hg:g.natDegree ≤ n) :
    resultant (taylor r f) (taylor r g) m n = resultant f g m n := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hf
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hg
  have hf':(taylor r f).natDegree ≤ f.natDegree := (natDegree_taylor f r).le
  have hg':(taylor r g).natDegree ≤ g.natDegree := (natDegree_taylor g r).le
  rw [resultant_add_right_deg (hg := hg'), resultant_add_left_deg (hf := hf'),
    resultant_add_right_deg (hg := le_rfl), resultant_add_left_deg (hf := le_rfl),
    taylorEqCoeff _ _ (by omega), taylorEqCoeff _ _ le_rfl]
  have := resultant_taylor f g r
  rw [natDegree_taylor, natDegree_taylor] at this
  rw [this]
variable {σ k:Type*} [CommRing k] {w:σ → ℕ}
/-- 用key推出SuppFinsupp -/
theorem sylvesterA {s W:ℕ} {F G:(MvPolynomial σ k)[X]}
    (hF: ∀ i, SuppFinsupp w (s-i*W) (F.coeff i)) (hG: ∀ i, SuppFinsupp w (s-i*W) (G.coeff i))
    (m n:ℕ) (i j:Fin (m+n)):SuppFinsupp w (s-(i:ℕ)*W) (sylvester F G m n i j) := by
  have key: ∀ (H:(MvPolynomial σ k)[X]), (∀ i, SuppFinsupp w (s-i*W) (H.coeff i)) →
      ∀ j':ℕ, SuppFinsupp w (s-(i:ℕ)*W) (H.coeff ((i:ℕ)-j')) := fun H hH j' =>
    (hH _).mono (Nat.sub_le_sub_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _)
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact key G hG _
    · exact SuppFinsupp.aevalIff _
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact key F hF _
    · exact SuppFinsupp.aevalIff _
/-- 化简证求和保持SuppFinsupp -/
theorem sumRange4 {s W:ℕ} {F G:(MvPolynomial σ k)[X]}
    (hF: ∀ i, SuppFinsupp w (s-i*W) (F.coeff i)) (hG: ∀ i, SuppFinsupp w (s-i*W) (G.coeff i))
    (m n:ℕ) :
    SuppFinsupp w (∑ i ∈ Finset.range (m+n), (s-i*W)) (resultant F G m n) := by
  rw [resultant, Matrix.det_apply]
  apply SuppFinsupp.mprA
  intro p _
  have h1:SuppFinsupp w (∑ i, (s-((p i:Fin (m+n)):ℕ)*W)) (∏ i, sylvester F G m n (p i) i) :=
    SuppFinsupp.inlMemInr fun i _ => sylvesterA hF hG m n _ _
  rw [Equiv.sum_comp p (fun i:Fin (m+n) => s-(i:ℕ)*W),
    Fin.sum_univ_eq_sum_range (fun i => s-i*W) (m+n)] at h1
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> rw [h]
  · simpa using h1
  · simpa using h1.exAlgClos
/-- 用hG推出PolyH -/
theorem polyResultant {N:ℕ} {F G:(MvPolynomial σ k)[X]}
    (hF: ∀ i, PolyH w N (F.coeff i)) (hG: ∀ i, PolyH w N (G.coeff i)) (m n:ℕ) :
    PolyH w ((m+n)*N) (resultant F G m n) := by
  have entry: ∀ i j:Fin (m+n), PolyH w N (sylvester F G m n i j) := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · exact hG _
      · exact PolyH.aevalIff _
    | right j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · exact hF _
      · exact PolyH.aevalIff _
  rw [resultant, Matrix.det_apply]
  apply PolyH.mprA
  intro p _
  have h1:PolyH w (∑ _i:Fin (m+n), N) (∏ i, sylvester F G m n (p i) i) :=
    PolyH.inlMemInr fun i _ => entry _ _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> rw [h]
  · simpa using h1
  · simpa using h1.exAlgClos
/-- 改写得resultant F G m n∈A -/
theorem resultantMem {S:Type*} [CommRing S] (A:Subring S) {F G:S[X]}
    (hF: ∀ i, F.coeff i ∈ A) (hG: ∀ i, G.coeff i ∈ A) (m n:ℕ) :
    resultant F G m n ∈ A := by
  have hl: ∀ H:S[X], (∀ i, H.coeff i ∈ A) → H ∈ lifts A.subtype := by
    intro H hH
    rw [lifts_iff_coeff_lifts]
    intro i; exact ⟨⟨_, hH i⟩, rfl⟩
  obtain ⟨F', rfl⟩ := (mem_lifts _).mp (hl F hF)
  obtain ⟨G', rfl⟩ := (mem_lifts _).mp (hl G hG)
  rw [resultant_map_map]
  exact (resultant F' G' m n).2
/-- 反证证resultant非零 -/
theorem resultantNeZero2 {B:Type*} [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B]
    {f g:B[X]} (hf:f ≠ 0) (hfg:IsRelPrime f g):resultant f g ≠ 0 := by
  classical
  intro h0
  set K := FractionRing B
  set ι := algebraMap B K
  have inj:Function.Injective ι := IsFractionRing.injective B K
  have e1:(f.map ι).natDegree = f.natDegree := natDegree_map_eq_of_injective inj f
  have e2:(g.map ι).natDegree = g.natDegree := natDegree_map_eq_of_injective inj g
  have h1:resultant (f.map ι) (g.map ι) = 0 := by
    have := congrArg ι h0
    rw [map_zero, ← resultant_map_map, ← e1, ← e2] at this
    exact this
  rw [resultant_eq_zero_iff, ← isRelPrime_iff_isCoprime] at h1
  obtain ⟨-, h1⟩ := h1
  simp only [IsRelPrime, not_forall] at h1
  obtain ⟨d, ⟨a', ha'⟩, ⟨b', hb'⟩, hdu⟩ := h1
  have hfK:f.map ι ≠ 0 := (Polynomial.map_ne_zero_iff inj).mpr hf
  have hd0Aux:d ≠ 0 := by rintro rfl; simp at ha'; exact hfK ha'
  have ha0:a' ≠ 0 := by rintro rfl; simp at ha'; exact hfK ha'
  have hdegAux:0 < d.natDegree := by
    by_contra hc
    apply hdu
    rw [eq_C_of_natDegree_eq_zero (by omega:d.natDegree = 0)]
    apply isUnit_C.mpr
    apply Ne.isUnit
    intro hc0
    apply hd0Aux
    rw [eq_C_of_natDegree_eq_zero (by omega:d.natDegree = 0), hc0, map_zero]
  have hNatDegEqBy:a'.natDegree < f.natDegree := by
    rw [← e1, ha', natDegree_mul hd0Aux ha0]; omega
  have hrel:g.map ι*a' = f.map ι*b' := by rw [ha', hb']; ring
  obtain ⟨c1, hc1, singleIdentity⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors B) a'
  obtain ⟨c2, hc2Aux, evalIdentity⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors B) b'
  set a0 := IsLocalization.integerNormalization (nonZeroDivisors B) a'
  set b0A := IsLocalization.integerNormalization (nonZeroDivisors B) b'
  have hOneLeC_3:c1 ≠ 0 := nonZeroDivisors.ne_zero hc1
  have hC2NeNonZeroDivisors:c2 ≠ 0 := nonZeroDivisors.ne_zero hc2Aux
  have ea':map ι a0 = C (ι c1)*a' := by
    rw [singleIdentity]; simp [Algebra.smul_def, Polynomial.algebraMap_apply, ι]
  have eb':map ι b0A = C (ι c2)*b' := by
    rw [evalIdentity]; simp [Algebra.smul_def, Polynomial.algebraMap_apply, ι]
  have key:g*(C c2*a0) = f*(C c1*b0A) := by
    apply map_injective ι inj
    simp only [Polynomial.map_mul, map_C, ea', eb']
    linear_combination (C (ι c1)*C (ι c2))*hrel
  have hOneLeInv:ι c1 ≠ 0 := fun h => hOneLeC_3 (inj (h.trans (map_zero ι).symm))
  have hSrNeRoot:a0 ≠ 0 := by
    intro h; rw [h, Polynomial.map_zero] at ea'
    exact mul_ne_zero (C_ne_zero.mpr hOneLeInv) ha0 ea'.symm
  have hα:C c2*a0 ≠ 0 := mul_ne_zero (C_ne_zero.mpr hC2NeNonZeroDivisors) hSrNeRoot
  have hdvd:f ∣ C c2*a0 := hfg.dvd_of_dvd_mul_right ⟨C c1*b0A, by rw [mul_comm, key]⟩
  have hle := natDegree_le_of_dvd hdvd hα
  rw [natDegree_C_mul hC2NeNonZeroDivisors, ← natDegree_map_eq_of_injective inj a0, ea',
    natDegree_C_mul hOneLeInv] at hle
  omega
end MvPIsHom
end WVD
end
end

/- Q.M11001 -/
section
noncomputable section
namespace WVD
namespace MvPIsHom
open MvPolynomial
open scoped Polynomial
variable {σ k:Type*} [CommRing k] [DecidableEq σ]
/-- 用trans定义mvP12 -/
def mvP12 (y:σ):MvPolynomial σ k ≃ₐ[k] (MvPolynomial {u // u ≠ y} k)[X] :=
  (renameEquiv k (Equiv.optionSubtypeNe y).symm).trans (optionEquivLeft k {u // u ≠ y})
/-- 以映射复合构造polyMvP -/
def polyMvP (y:σ):MvPolynomial σ k →+* (MvPolynomial σ k)[X] :=
  (Polynomial.mapRingHom (rename (Subtype.val:{u // u ≠ y} → σ)).toRingHom).comp
    (mvP12 y).toRingEquiv.toRingHom
/-- 把polyMvP y P化为映射 -/
theorem mvPRename4 (y:σ) (P:MvPolynomial σ k) :
    polyMvP y P = (mvP12 y P).map (rename (Subtype.val:{u // u ≠ y} → σ)).toRingHom := rfl
/-- 将polyMvP值化为Polynomial.X -/
theorem mvPEqPoly6 (y:σ):polyMvP y (X y:MvPolynomial σ k) = Polynomial.X := by
  simp [mvPRename4, mvP12]
/-- 把polyMvP化为Polynomial.C -/
theorem mvPEqPoly4 {y u:σ} (h:u ≠ y):polyMvP y (X u:MvPolynomial σ k) = Polynomial.C (X u) := by
  simp [mvPRename4, mvP12, Equiv.optionSubtypeNe_symm_of_ne h]
/-- 把polyMvP化为Polynomial.C -/
theorem mvPEqPoly5 (y:σ) (a:k):polyMvP y (C a:MvPolynomial σ k) = Polynomial.C (C a) := by
  simp [mvPRename4, mvP12]
/-- 核对系数与分段式相等 -/
theorem coeff68 (y:σ) (P:MvPolynomial σ k) (i:ℕ) (b:σ →₀ ℕ) :
    ((polyMvP y P).coeff i).coeff b = if b y = 0 then P.coeff (b+Finsupp.single y i) else 0 := by
  classical
  rw [mvPRename4, Polynomial.coeff_map]
  split_ifs with hb
  · have hsub:(↑b.support:Set σ) ⊆ Set.range (Subtype.val:{u // u ≠ y} → σ) := by
      intro u hu
      refine ⟨⟨u, ?_⟩, rfl⟩
      rintro rfl; exact (Finsupp.mem_support_iff.mp hu) hb
    set d := Finsupp.comapDomain (Subtype.val:{u // u ≠ y} → σ) b
      Subtype.val_injective.injOn with hd0Aux
    have hd:Finsupp.mapDomain Subtype.val d = b :=
      Finsupp.mapDomain_comapDomain _ Subtype.val_injective _ hsub
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← hd, coeff_rename_mapDomain _ Subtype.val_injective, hd]
    simp only [mvP12, AlgEquiv.trans_apply, renameEquiv_apply]
    rw [optionEquivLeft_coeff_coeff]
    have:d.optionElim i =
        Finsupp.mapDomain (Equiv.optionSubtypeNe y).symm (b+Finsupp.single y i) := by
      ext o
      rw [Finsupp.mapDomain_equiv_apply]
      cases o with
      | none => simp [hb]
      | some u => simp [hd0Aux, Ne.symm u.2]
    rw [this, coeff_rename_mapDomain _ (Equiv.injective _)]
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [coeff_rename_eq_zero]
    intro d hd
    exfalso; apply hb
    rw [← hd, Finsupp.mapDomain_of_notMem_range]
    simp
/-- 反证证b对和的封闭性 -/
theorem finsupp95 {y:σ} {P:MvPolynomial σ k} {i:ℕ} {b:σ →₀ ℕ}
    (hb:b ∈ ((polyMvP y P).coeff i).support):b y = 0 ∧ b+Finsupp.single y i ∈ P.support := by
  rw [mem_support_iff, coeff68] at hb
  split_ifs at hb with h
  · exact ⟨h, mem_support_iff.mpr hb⟩
  · exact absurd rfl hb
omit [DecidableEq σ] in
/-- 将Finsupp.weight化为和 -/
theorem finsupp39 (w:σ → ℕ) (b:σ →₀ ℕ) (y:σ) (i:ℕ) :
    Finsupp.weight w (b+Finsupp.single y i) = Finsupp.weight w b+i*w y := by
  simp [map_add, Finsupp.weight_apply, Finsupp.sum_single_index]
/-- 整数运算传递PolyH条件 -/
theorem polyCoeff {w:σ → ℕ} {N:ℕ} {y:σ} {P:MvPolynomial σ k} (h:PolyH w N P) (i:ℕ) :
    PolyH w (N-i*w y) ((polyMvP y P).coeff i) := by
  intro b hb
  have h1 := h _ (finsupp95 hb).2
  rw [finsupp39] at h1
  omega
/-- 整数运算传递SuppFinsupp条件 -/
theorem coeff11 {w:σ → ℕ} {s:ℕ} {y:σ} {P:MvPolynomial σ k} (h:SuppFinsupp w s P) (i:ℕ) :
    SuppFinsupp w (s-i*w y) ((polyMvP y P).coeff i) := by
  intro b hb
  have h1 := h _ (finsupp95 hb).2
  rw [finsupp39] at h1
  omega
/-- 推出(polyMvP y P).natDegree*w y≤N -/
theorem natLeN6 {w:σ → ℕ} {N:ℕ} {y:σ} {P:MvPolynomial σ k} (h:PolyH w N P) :
    (polyMvP y P).natDegree*w y ≤ N := by
  by_cases h0:polyMvP y P = 0
  · simp [h0]
  have hl:(polyMvP y P).coeff (polyMvP y P).natDegree ≠ 0 := by
    rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr h0
  obtain ⟨b, hb⟩ := MvPolynomial.ne_zero_iff.mp hl
  rw [← mem_support_iff] at hb
  have h1 := h _ (finsupp95 hb).2
  rw [finsupp39] at h1
  omega
/-- 限定系数中出现的变量 -/
theorem coeffMemSupp {rk:σ → ℕ} (hrk:Function.Injective rk) {l:ℕ} {y:σ}
    (hy:rk y = l) {P:MvPolynomial σ k} (hP:P ∈ supported k {v | rk v < l+1}) (i:ℕ) :
    (polyMvP y P).coeff i ∈ supported k {v | rk v < l} := by
  classical
  rw [mem_supported] at hP ⊢
  intro u hu
  rw [Finset.mem_coe, mem_vars_iff_mem_support] at hu
  obtain ⟨b, hb, hubAux⟩ := hu
  obtain ⟨hby, hb2⟩ := finsupp95 hb
  have huy:u ≠ y := by rintro rfl; exact (Finsupp.mem_support_iff.mp hubAux) hby
  have:u ∈ P.vars := by
    rw [mem_vars_iff_mem_support]
    refine ⟨_, hb2, ?_⟩
    rw [Finsupp.mem_support_iff] at hubAux ⊢
    simp [Ne.symm huy, hubAux]
  have h2:rk u < l+1 := hP this
  have h3:rk u ≠ l := fun h => huy (hrk (h.trans hy.symm))
  show rk u < l
  omega
/-- 化简得polyMvP y c=Polynomial.C c -/
theorem polyE37 {s:Set σ} {y:σ} (hy:y ∉ s) {c:MvPolynomial σ k}
    (hc:c ∈ supported k s):polyMvP y c = Polynomial.C c := by
  rw [supported_eq_range_rename] at hc
  obtain ⟨c', rfl⟩ := hc
  have:(polyMvP y).comp (rename ((↑):s → σ)).toRingHom =
      (Polynomial.C:MvPolynomial σ k →+* (MvPolynomial σ k)[X]).comp (rename ((↑):s → σ)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [mvPEqPoly5]
    · intro u
      have hu:(u:σ) ≠ y := fun h => hy (h ▸ u.2)
      simp [mvPEqPoly4 hu]
  exact congrArg (fun f => f c') this
/-- 由mvPRename4推得natEqMvP -/
theorem natEqMvP (y:σ) (P:MvPolynomial σ k) :
    (polyMvP y P).natDegree = (mvP12 y P).natDegree := by
  rw [mvPRename4]
  exact Polynomial.natDegree_map_eq_of_injective (rename_injective _ Subtype.val_injective) _
end MvPIsHom
end WVD
end
end

/- Q.M28248 -/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal
namespace InlGrind
variable {σ k:Type*} [Field k]
/-- 由x和carrier构造mvP625 -/
def mvP625 (u:σ → ℤ) (e:ℤ):MulSubgroups (MvPolynomial σ k)[X] where
  F x := { carrier := {G | ∀ a, ∀ c ∈ (G.coeff a).support, Finsupp.weight u c+e*a ≤ x}
           zero_mem' := fun a c hc => by simp at hc, add_mem' := fun {G H} hG hH a c hc => by
             classical
             rw [Polynomial.coeff_add] at hc
             rcases Finset.mem_union.mp (support_add hc) with h | h
             exacts [hG a c h, hH a c h]
           neg_mem' := fun {G} hG a c hc => hG a c (by simpa using hc) }
  one := by
    show ∀ a, ∀ c ∈ ((1:(MvPolynomial σ k)[X]).coeff a).support, Finsupp.weight u c+e*a ≤ 0
    intro a c hc
    rw [Polynomial.coeff_one] at hc
    split_ifs at hc with h
    · subst h; rw [← C_1] at hc; rw [WtEqZero.aEqZero4 hc]; simp
    · simp at hc
  mul := by
    intro _ _ G H hG hH
    rename_i x y
    show ∀ a, ∀ c ∈ ((G*H).coeff a).support, Finsupp.weight u c+e*a ≤ x+y
    intro a c hc
    classical
    rw [Polynomial.coeff_mul] at hc
    obtain ⟨p, hp, hc⟩ := Finset.mem_biUnion.mp (support_sum hc)
    obtain ⟨d, hd, f, hf, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hc)
    have h0 := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have h1:Finsupp.weight u d+e*p.1 ≤ x := hG p.1 d hd
    have h2:Finsupp.weight u f+e*p.2 ≤ y := hH p.2 f hf
    rw [map_add, ← h0]; push_cast; linarith
/-- 按定义证属于F的判据 -/
theorem mvPIffCoeff4 {u:σ → ℤ} {e x:ℤ} {G:(MvPolynomial σ k)[X]} :
    G ∈ (mvP625 u e).F x ↔ ∀ a, ∀ c ∈ (G.coeff a).support, Finsupp.weight u c+e*a ≤ x := Iff.rfl
/-- 维特辅助式中F单调 -/
theorem monotoneMvP5 (u:σ → ℤ) (e:ℤ):Monotone (mvP625 (k := k) u e).F := fun _x _y hxy _G hG =>
  mvPIffCoeff4.2 fun a c hc => (mvPIffCoeff4.1 hG a c hc).trans hxy
/-- 分类证代数映射属于F -/
theorem algMvP3 (u:σ → ℤ) (e:ℤ) (c:k) :
    algebraMap k (MvPolynomial σ k)[X] c ∈ (mvP625 u e).F 0 := by
  refine mvPIffCoeff4.2 fun a d hd => ?_
  rw [Polynomial.algebraMap_apply, Polynomial.coeff_C] at hd
  split_ifs at hd with h
  · subst h; rw [algebraMap_eq] at hd; rw [WtEqZero.aEqZero4 hd]; simp
  · simp at hd
/-- 由同余性得T P∈(mvP625 u e).F x -/
theorem subsetMemMem (T:MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]) (u:σ → ℤ) (e x:ℤ)
    (P:MvPolynomial σ k) (hg: ∀ v ∈ P.vars, T (X v) ∈ (mvP625 u e).F (u v))
    (hP: ∀ a ∈ P.support, Finsupp.weight u a ≤ x):T P ∈ (mvP625 u e).F x := by
  have h := congrArg (fun φ => φ P) (aeval_unique T)
  rw [h]
  exact MulSubgroups.mvPLeSupp (mvP625 u e) (monotoneMvP5 u e) (algMvP3 u e) u _ x P hg hP
/-- 将Finsupp.weight化为相反数 -/
theorem finsupp16 {w:σ → ℕ} (a:σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v:ℤ)) a = -(Finsupp.weight w a:ℤ) := by
  rw [← finsupp2]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]
/-- 限定系数中出现的变量 -/
theorem coeffMemSupp3 (T:MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]) (u:σ → ℕ) (t:Set σ)
    (hu: ∀ v ∈ t, u v = 0) (htwAux: ∀ Q:MvPolynomial σ k, Q ∈ supported k t ↔ PolyH u 0 Q)
    (hT: ∀ v ∈ t, ∀ a, (T (X v)).coeff a ∈ supported k t) {P:MvPolynomial σ k}
    (hP:P ∈ supported k t) (a:ℕ):(T P).coeff a ∈ supported k t := by
  have h := subsetMemMem T (fun v => (u v:ℤ)) 0 0 P ?_ ?_
  · refine (htwAux _).2 fun c hc => ?_
    have := mvPIffCoeff4.1 h a c hc
    rw [finsupp2] at this
    simpa using this
  · intro v hvAux
    have hvt:v ∈ t := (mem_supported.1 hP) (Finset.mem_coe.2 hvAux)
    refine mvPIffCoeff4.2 fun b c hc => ?_
    have := (htwAux _).1 (hT v hvt b) c hc
    rw [finsupp2, hu v hvt]
    simp only [zero_mul, add_zero, Nat.cast_zero]
    exact_mod_cast this
  · intro c hc
    rw [finsupp2]
    exact_mod_cast (htwAux P).1 hP c hc
end InlGrind
variable {σ α k:Type*} [Field k] {w rk:σ → ℕ}
  {T:α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}
/-- 改写得Finsupp.weight w c+a≤N -/
theorem LocSm2.finsuppLeN (hT:LocSm2 w rk T) {P:MvPolynomial σ k} {N:ℕ} (h:PolyH w N P) (i:α)
    (a:ℕ): ∀ c ∈ ((T i P).coeff a).support, Finsupp.weight w c+a ≤ N := by
  have H := InlGrind.subsetMemMem (T i) (fun v => (w v:ℤ)) 1 N P ?_ ?_
  · intro c hc
    have := InlGrind.mvPIffCoeff4.1 H a c hc
    rw [finsupp2] at this
    omega
  · intro v _
    refine InlGrind.mvPIffCoeff4.2 fun b c hc => ?_
    have := hT.hom i v b c hc
    rw [finsupp2]
    omega
  · intro c hc
    rw [finsupp2]
    exact_mod_cast h c hc
/-- 整数运算传递SuppFinsupp条件 -/
theorem LocSm2.coeff29 (hT:LocSm2 w rk T) {P:MvPolynomial σ k} {s:ℕ} (h:SuppFinsupp w s P) (i:α)
    (a:ℕ):SuppFinsupp w (s-a) ((T i P).coeff a) := by
  have H := InlGrind.subsetMemMem (T i) (fun v => -(w v:ℤ)) (-1) (-(s:ℤ)) P ?_ ?_
  · intro c hc
    have := InlGrind.mvPIffCoeff4.1 H a c hc
    rw [InlGrind.finsupp16] at this
    omega
  · intro v _
    refine InlGrind.mvPIffCoeff4.2 fun b c hc => ?_
    have := hT.hom i v b c hc
    rw [InlGrind.finsupp16]
    omega
  · intro c hc
    rw [InlGrind.finsupp16]
    have := h c hc
    omega
/-- 限定系数中出现的变量 -/
theorem LocSm2.coeffMemSupp2 (hT:LocSm2 w rk T) {P:MvPolynomial σ k} {l:ℕ}
    (h:P ∈ supported k {v | rk v < l}) (i:α) (a:ℕ) :
    (T i P).coeff a ∈ supported k {v | rk v < l} :=
  InlGrind.coeffMemSupp3 (T i) _ {v | rk v < l} (fun _ hvAux => ite_eq_left hvAux) (WtEqZero.suppIffPolyCond _)
    (fun v hvAux b => supported_mono (s := {u | rk u ≤ rk v}) (t := {u | rk u < l})
      (fun _ hu => Nat.lt_of_le_of_lt hu hvAux) (hT.supp i v b))
    h a
namespace InlGrind
/-- 在维特辅助式中选取i -/
theorem coeffBd (hT:LocSm2 w rk T) {P F:MvPolynomial σ k} {t:ℕ} (hP:P ≠ 0)
    (hF:Irreducible F) (hFPImpl:F ∣ P)
    (ht: ∀ (F:MvPolynomial σ k) (a:ℕ), Irreducible F → F^a ∣ P → a ≤ t) :
    ∃ i, ∃ a ≤ t, ¬ F ∣ (T i P).coeff a := by
  obtain ⟨a, G, hG, rfl⟩ := WfDvdMonoid.max_power_factor hP hF
  have hat:a ≤ t := ht F a hF (dvd_mul_right _ _)
  obtain ⟨i, hD⟩ := hT.ker F hF
  set D := (T i F).coeff 1 with den12
  have hPr5:Prime F := hF.prime
  have hcomapEq: ¬ F ∣ D := by
    intro hdvd
    have hF0:F ≠ 0 := hF.ne_zero
    have hW:PolyH w (weightedTotalDegree w F) F := (polyIffWt _ _).2 le_rfl
    have h1 := hT.finsuppLeN hW i 1
    obtain ⟨c, hc⟩ := (ne_zero_iff).1 hD
    have hc':c ∈ D.support := mem_support_iff.2 hc
    have hpos := h1 c hc'
    have hDle:PolyH w (weightedTotalDegree w F-1) D := fun d hd => by
      have := h1 d hd; omega
    have h2 := hDle.actA hD hdvd
    rw [polyIffWt] at h2
    omega
  obtain ⟨U, hU⟩:Polynomial.X ∣ T i F-Polynomial.C F := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_C_zero, hT.zero, sub_self]
  have hU0Aux:U.coeff 0 = D := by
    have := congrArg (fun q => q.coeff 1) hU
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C, one_ne_zero, ite_false, sub_zero] at this
    rw [den12, this, mul_comm, Polynomial.coeff_mul_X]
  have eReal_10:T i F = Polynomial.X*U+Polynomial.C F := by rw [← hU]; ring
  obtain ⟨E, hE⟩:Polynomial.X*U+Polynomial.C F-Polynomial.X*U ∣
      (Polynomial.X*U+Polynomial.C F)^a-(Polynomial.X*U)^a := sub_dvd_pow_sub_pow _ _ _
  rw [add_sub_cancel_left] at hE
  have hEq38:T i (F^a*G) = Polynomial.X^a*(U^a*T i G)+Polynomial.C F*(E*T i G) := by
    rw [map_mul, map_pow, eReal_10, ← sub_add_cancel ((Polynomial.X*U+Polynomial.C F)^a)
      ((Polynomial.X*U)^a), hE]
    ring
  have hcoefA:(T i (F^a*G)).coeff a = D^a*G+F*(E*T i G).coeff a := by
    rw [hEq38, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    have := Polynomial.coeff_X_pow_mul (U^a*T i G) a 0
    rw [zero_add] at this
    rw [this, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_pow,
      ← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero, hU0Aux, hT.zero]
  refine ⟨i, a, hat, fun hdvd => ?_⟩
  rw [hcoefA] at hdvd
  have h3:F ∣ D^a*G := (dvd_add_left (dvd_mul_right F _)).1 hdvd
  rcases hPr5.dvd_or_dvd h3 with h4 | h4
  · exact hcomapEq (hPr5.dvd_of_dvd_pow h4)
  · exact hG h4
end InlGrind
/-- 选取多元式满足IsRelPrime -/
theorem evalEqZero13 [Infinite k] (hT:LocSm2 w rk T) {P:MvPolynomial σ k} {N t l:ℕ} (hP:P ≠ 0)
    (hN:PolyH w N P) (hl:P ∈ supported k {v | rk v < l})
    (ht: ∀ (F:MvPolynomial σ k) (a:ℕ), Irreducible F → F^a ∣ P → a ≤ t) :
    ∃ Q:MvPolynomial σ k, IsRelPrime P Q ∧ PolyH w N Q ∧ Q ∈ supported k {v | rk v < l} ∧
      ∀ τ, TopConst T τ → ∀ s, SuppFinsupp w s (τ P) → SuppFinsupp w (s-t) (τ Q) := by
  classical
  set S:Set (MvPolynomial σ k) := {Q | ∃ i, ∃ a ≤ t, Q = (T i P).coeff a} with hS
  set W:Submodule k (MvPolynomial σ k) := Submodule.span k S with hW
  have good: ∀ Q ∈ W, PolyH w N Q ∧ Q ∈ supported k {v | rk v < l} ∧
      ∀ τ, TopConst T τ → ∀ s, SuppFinsupp w s (τ P) → SuppFinsupp w (s-t) (τ Q) := by
    intro Q hQ
    induction hQ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, a, hat, rfl⟩ := hx
      refine ⟨fun c hc => ?_, hT.coeffMemSupp2 hl i a, fun τ hτ s hs => ?_⟩
      · have := hT.finsuppLeN hN i a c hc; omega
      · rw [hτ]
        exact (hT.coeff29 hs i a).mono (by omega)
    | zero =>
      exact ⟨PolyH.aevalIff _, zero_mem _, fun τ _ s _ => by rw [map_zero]; exact SuppFinsupp.aevalIff _⟩
    | add x y _ _ hx hy =>
      exact ⟨hx.1.add hy.1, add_mem hx.2.1 hy.2.1, fun τ hτ s hs => by
        rw [map_add]; exact (hx.2.2 τ hτ s hs).add (hy.2.2 τ hτ s hs)⟩
    | smul c x _ hx =>
      exact ⟨hx.1.smul c, Subalgebra.smul_mem _ hx.2.1 c, fun τ hτ s hs => by
        rw [map_smul]; exact (hx.2.2 τ hτ s hs).smul c⟩
  let ι := {q // q ∈ (UniqueFactorizationMonoid.factors P).toFinset}
  let p:ι → Submodule k W := fun q =>
    Submodule.comap W.subtype ((Ideal.span {q.1}).restrictScalars k)
  have hp: ∀ q, p q ≠ ⊤ := by
    intro q htop
    have hq := Multiset.mem_toFinset.1 q.2
    obtain ⟨i, a, hat, hnd⟩ := InlGrind.coeffBd hT hP
      (UniqueFactorizationMonoid.irreducible_of_factor _ hq)
      (UniqueFactorizationMonoid.dvd_of_mem_factors hq) ht
    have hmem:(T i P).coeff a ∈ W := Submodule.subset_span ⟨i, a, hat, rfl⟩
    have h2:(⟨_, hmem⟩:W) ∈ p q := htop ▸ Submodule.mem_top
    simp only [p, Submodule.mem_comap, Submodule.subtype_apply, Submodule.restrictScalars_mem,
      Ideal.mem_span_singleton] at h2
    exact hnd h2
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  obtain ⟨h1, h2, h3⟩ := good x.1 x.2
  refine ⟨x.1, WfDvdMonoid.isRelPrime_of_no_irreducible_factors (fun h => hP h.1)
    fun z hz hzPAux hzQ => ?_, h1, h2, h3⟩
  obtain ⟨q, hq, hZcLeLog_2⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd hP hz hzPAux
  apply hx ⟨q, Multiset.mem_toFinset.2 hq⟩
  simp only [p, Submodule.mem_comap, Submodule.subtype_apply, Submodule.restrictScalars_mem,
    Ideal.mem_span_singleton]
  exact hZcLeLog_2.symm.dvd.trans hzQ
end WVD
end
end

/- Q.M28478 -/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal
variable {σ α k:Type*} [Field k] {w rk:σ → ℕ}
  {T:α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}
namespace DvdNotDvdNotUnit
/-- 化简证明wtEqZero -/
theorem wtEqZero (w:σ → ℕ):weightedTotalDegree w (1:MvPolynomial σ k) = 0 :=
  Nat.le_zero.1 ((polyIffWt 0 _).1 (by simpa using (PolyH.C (w := w) 0 (1:k))))
/-- 由pow_zero推得wtDeg2 -/
theorem wtDeg2 (w:σ → ℕ) {F:MvPolynomial σ k} (hF:F ≠ 0) (a:ℕ) :
    weightedTotalDegree w (F^a) = a*weightedTotalDegree w F := by
  induction a with
  | zero =>
    rw [pow_zero, zero_mul, wtEqZero]
  | succ n ih => rw [pow_succ, wtDeg (pow_ne_zero _ hF) hF, ih]; ring
/-- 选取H控制乘2的积 -/
theorem gen (w:σ → ℕ) {s:ℕ} (hs:0 < s) (P:MvPolynomial σ k) (hP:P ≠ 0) :
    ∃ H U P₁:MvPolynomial σ k, ∃ r:ℕ, H ≠ 0 ∧ P = U*P₁ ∧ U ∣ H^r ∧
      s*weightedTotalDegree w H ≤ 2*weightedTotalDegree w U ∧
      ∀ (F:MvPolynomial σ k) (a:ℕ), Irreducible F → F^a ∣ P₁ → 2*a < s := by
  induction P using (wellFounded_dvdNotUnit (α := MvPolynomial σ k)).induction with
  | _ P ih =>
  by_cases hallAux: ∀ (F:MvPolynomial σ k) (a:ℕ), Irreducible F → F^a ∣ P → 2*a < s
  · exact ⟨1, 1, P, 0, one_ne_zero, (one_mul P).symm, dvd_refl _, by simp only [wtEqZero]; omega, hallAux⟩
  push Not at hallAux
  obtain ⟨F, a, hF, ⟨Q, hQ⟩, ha⟩ := hallAux
  have ha1Aux:a ≠ 0 := by omega
  have hPowNePowNeZero_15:F^a ≠ 0 := pow_ne_zero _ hF.ne_zero
  have hAevalGtElim:Q ≠ 0 := by
    rintro rfl; rw [mul_zero] at hQ; exact hP hQ
  have hlt:DvdNotUnit Q P :=
    ⟨hAevalGtElim, F^a, fun hu => hF.not_isUnit ((isUnit_pow_iff ha1Aux).1 hu), by rw [hQ, mul_comm]⟩
  obtain ⟨H', U', P₁, r', hHAux, hQe, hU', hdegAux, hrestA⟩ := ih Q hlt hAevalGtElim
  have hCoeff13:U' ≠ 0 := left_ne_zero_of_mul (hQe ▸ hAevalGtElim)
  refine ⟨F*H', F^a*U', P₁, a+r', mul_ne_zero hF.ne_zero hHAux, by rw [hQ, hQe, mul_assoc],
    ?_, ?_, hrestA⟩
  · rw [mul_pow]
    exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (hU'.trans (pow_dvd_pow _ (by omega)))
  · rw [wtDeg hF.ne_zero hHAux, wtDeg hPowNePowNeZero_15 hCoeff13, wtDeg2 w hF.ne_zero]
    have h1 := Nat.mul_le_mul_right (weightedTotalDegree w F) ha
    nlinarith
end DvdNotDvdNotUnit
/-- 选取H控制乘2的积 -/
theorem split (w:σ → ℕ) {P:MvPolynomial σ k} {N s M:ℕ} (hP:P ≠ 0) (hN:PolyH w N P) (hs:0 < s)
    (hM:N ≤ M*s): ∃ H U P₁:MvPolynomial σ k, ∃ r:ℕ, H ≠ 0 ∧ PolyH w (2*M) H ∧ P = U*P₁ ∧
      U ∣ H^r ∧ ∀ (F:MvPolynomial σ k) (a:ℕ), Irreducible F → F^a ∣ P₁ → 2*a < s := by
  obtain ⟨H, U, P₁, r, hH, hPe, hU, hdegAux, hrestA⟩ := DvdNotDvdNotUnit.gen w hs P hP
  refine ⟨H, U, P₁, r, hH, ?_, hPe, hU, hrestA⟩
  have hU0Aux:U ≠ 0 := left_ne_zero_of_mul (hPe ▸ hP)
  have hP1:P₁ ≠ 0 := right_ne_zero_of_mul (hPe ▸ hP)
  rw [polyIffWt] at hN ⊢
  rw [hPe, wtDeg hU0Aux hP1] at hN
  have h2:s*weightedTotalDegree w H ≤ s*(2*M) := by nlinarith
  exact Nat.le_of_mul_le_mul_left h2 hs
end WVD
end
end

/- Q.M49862 -/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal
namespace SiegelA
/-- 将无穷和化为x^d*(1-x)⁻¹ -/
lemma sumEqPow6 (x:ℝ≥0∞) (d:ℕ) :
    ∑' s:ℕ, (if d ≤ s then x^s else 0) = x^d*(1-x)⁻¹ := by
  have hg:Function.Injective (fun t:ℕ => t+d) := add_left_injective d
  rw [← hg.tsum_eq]
  · simp only [le_add_iff_nonneg_left, zero_le, ite_true, pow_add]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, mul_comm]
  · intro s hs
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hs
    exact ⟨s-d, Nat.sub_add_cancel hs.1⟩
open Classical in
/-- 分类证交换两重求和次序 -/
lemma centerInv {A:Type*} (σ:A → ℕ) (x:ℝ≥0∞) :
    ∑' s:ℕ, x^s * ∑' a, (if σ a ≤ s then (1:ℝ≥0∞) else 0) = (1-x)⁻¹ * ∑' a, x^σ a := by
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  congr 1; ext a
  rw [mul_comm ((1-x)⁻¹), ← sumEqPow6 x (σ a)]
  congr 1; ext s; split_ifs <;> simp
end SiegelA
/-- 反证证使积与0相等 -/
theorem actEqY {A C k:Type*} [Field k] (σ:A → ℕ) (subMemL:C → ℕ) {x:ℝ≥0∞} (_hx0:0 < x)
    (hx:x < 1) (h: ∑' c, x^subMemL c < ∑' a, x^σ a) (M:C → A → k)
    (hM: ∀ c a, M c a ≠ 0 → subMemL c ≤ σ a) :
    ∃ u:A →₀ k, u ≠ 0 ∧ ∀ c, (u.sum fun a t => t*M c a) = 0 := by
  classical
  set MulIdentityElimBoundCondition:ℕ → ℝ≥0∞ := fun s => ∑' a, if σ a ≤ s then (1:ℝ≥0∞) else 0 with hNoetherian
  set setoidSmul:ℕ → ℝ≥0∞ := fun s => ∑' c, if subMemL c ≤ s then (1:ℝ≥0∞) else 0 with hNCImpl
  have h1x:(1-x)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top)
  have hSubNeENNReal:(1-x)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt hx).ne'
  have hlt: ∑' s, x^s*setoidSmul s < ∑' s, x^s*MulIdentityElimBoundCondition s := by
    simp only [hNoetherian, hNCImpl]
    rw [SiegelA.centerInv, SiegelA.centerInv]; exact ENNReal.mul_lt_mul_right h1x hSubNeENNReal h
  obtain ⟨s, hs⟩: ∃ s, setoidSmul s < MulIdentityElimBoundCondition s := by
    by_contra hNeA; push Not at hNeA
    exact hlt.not_ge (tsum_le_tsum fun s => mul_le_mul_right (hNeA s) _)
  have hfin:{c | (1:ℝ≥0∞) ≤ if subMemL c ≤ s then 1 else 0}.Finite :=
    ENNReal.finite_const_le_of_tsum_ne_top (hs.trans_le le_top).ne one_ne_zero
  set CsA := hfin.toFinset with toFinsetErase
  have hCs: ∀ c, c ∈ CsA ↔ subMemL c ≤ s := by
    intro c; simp only [toFinsetErase, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    split_ifs with hc <;> simp [hc]
  have hSetoidSmulEqCard:setoidSmul s = CsA.card := by
    simp only [hNCImpl]
    rw [tsum_eq_sum (s := CsA)]
    · rw [Finset.sum_congr rfl (fun c hc => ite_eq_left ((hCs c).1 hc))]; simp
    · intro c hc; rw [ite_eq_right (fun h' => hc ((hCs c).2 h'))]
  rw [hSetoidSmulEqCard] at hs
  simp only [hNoetherian] at hs
  rw [tsum_eq_iSup_sum, lt_iSup_iff] at hs
  obtain ⟨t, ht⟩ := hs
  rw [Finset.sum_boole] at ht
  set t' := t.filter (fun a => σ a ≤ s) with ht'
  have hcard:CsA.card < t'.card := by exact_mod_cast ht
  let ψ:(t' → k) →ₗ[k] (CsA → k) :=
    { toFun := fun v c => ∑ a:t', v a*M c a
      map_add' := by intro v w; ext c; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro r v; ext c; simp [Finset.mul_sum, mul_assoc] }
  have hkerAux := LinearMap.ker_ne_bot_of_finrank_lt (f := ψ) (by simpa using hcard)
  obtain ⟨v, hvAux, hv0Aux⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hkerAux
  refine ⟨Finsupp.embDomain (Function.Embedding.subtype (· ∈ t'))
    (Finsupp.equivFunOnFinite.symm v), ?_, ?_⟩
  · rw [Ne, Finsupp.embDomain_eq_zero]
    intro h0; apply hv0Aux
    have := congrArg Finsupp.equivFunOnFinite h0
    rw [Equiv.apply_symm_apply] at this
    rw [this]; ext; simp
  · intro c
    rw [Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Function.Embedding.subtype_apply]
    by_cases hc:c ∈ CsA
    · have := congrFun (LinearMap.mem_ker.1 hvAux) ⟨c, hc⟩
      simpa [ψ] using this
    · refine Finset.sum_eq_zero fun a _ => ?_
      have ha:σ a.1 ≤ s := (Finset.mem_filter.1 a.2).2
      have:M c a.1 = 0 := by
        by_contra hNeA
        exact hc ((hCs c).2 ((hM c a.1 hNeA).trans ha))
      simp [this]
end WVD
end
end

/- Q.M90070 -/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal
namespace GhostGhost
/-- 把f.coeff 1化为求值 -/
theorem ps9 {R:Type*} [CommRing R] (f:R[X]) :
    f.coeff 1 = (Polynomial.derivative f).eval 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp
variable {p:ℕ} [Fact p.Prime]
/-- 把系数和化为和 -/
theorem rangeEqPoly {S:Type*} [CommRing S] (a:WittVector p S) (j:ℕ) :
    ∑ l ∈ Finset.range (j+1), (p:S[X])^l *
      ((WittVector.map Polynomial.C a+WittVector.teichmuller p (Polynomial.X:S[X])).coeff l)^p^(j-l)
      = Polynomial.C (WittVector.ghostComponent j a)+Polynomial.X^p^j := by
  have h1 := WittVector.ghostComponent_apply j
    (WittVector.map Polynomial.C a+WittVector.teichmuller p (Polynomial.X:S[X]))
  have h2 := WittVector.ghostComponent_apply j a
  rw [aeval_wittPolynomial] at h1 h2
  rw [map_add, WittVector.ghostComponent_teichmuller] at h1
  rw [← h1, h2]
  congr 1
  rw [WittVector.ghostComponent_apply, aeval_wittPolynomial, map_sum]
  simp [WittVector.map_coeff]
/-- 把维特映射化为a.coeff l -/
theorem wittEqCoeff18 {S:Type*} [CommRing S] (a:WittVector p S) (l:ℕ) :
    ((WittVector.map Polynomial.C a+WittVector.teichmuller p (Polynomial.X:S[X])).coeff l).eval 0
      = a.coeff l := by
  have h:WittVector.map (Polynomial.evalRingHom (0:S))
      (WittVector.map Polynomial.C a+WittVector.teichmuller p (Polynomial.X:S[X])) = a := by
    have e1:(Polynomial.evalRingHom (0:S)) Polynomial.X = 0 := by simp
    have e2:WittVector.map (Polynomial.evalRingHom (0:S)) (WittVector.map Polynomial.C a) = a := by
      ext n; simp [WittVector.map_coeff]
    rw [map_add, WittVector.map_teichmuller, e1, WittVector.teichmuller_zero, add_zero, e2]
  conv_rhs => rw [← h]
  rw [WittVector.map_coeff]; rfl
/-- 反证证系数和为零 -/
theorem rangeEqZero11 {S:Type*} [CommRing S] [IsDomain S] [CharZero S] (a:WittVector p S)
    (j:ℕ) (hj:1 ≤ j) :
    ∑ l ∈ Finset.range (j+1), a.coeff l^(p^(j-l)-1) *
      ((WittVector.map Polynomial.C a+WittVector.teichmuller p (Polynomial.X:S[X])).coeff l).coeff 1
      = 0 := by
  set y := WittVector.map Polynomial.C a+WittVector.teichmuller p (Polynomial.X:S[X])
  have h := congrArg (fun q => (Polynomial.derivative q).eval 0) (rangeEqPoly a j)
  have hp:2 ≤ p^j := by
    have := Nat.one_lt_pow (n := j) (by omega) (Fact.out:p.Prime).one_lt
    omega
  have hr:(Polynomial.derivative (Polynomial.C (WittVector.ghostComponent j a) +
      Polynomial.X^p^j)).eval 0 = 0 := by
    rw [Polynomial.derivative_add, Polynomial.derivative_C, zero_add, Polynomial.derivative_X_pow]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [zero_pow (by omega), mul_zero]
  rw [hr] at h
  have hl:(Polynomial.derivative (∑ l ∈ Finset.range (j+1), (p:S[X])^l *
      (y.coeff l)^p^(j-l))).eval 0 = (p:S)^j * ∑ l ∈ Finset.range (j+1),
        a.coeff l^(p^(j-l)-1)*(y.coeff l).coeff 1 := by
    rw [Finset.mul_sum, Polynomial.derivative_sum, Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro l hl
    have hlj:l ≤ j := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hl
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_pow]
    simp only [Polynomial.derivative_natCast, mul_zero, zero_mul, zero_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_C]
    rw [wittEqCoeff18, ← ps9]
    have:(p:S)^j = (p:S)^l*((p^(j-l):ℕ):S) := by
      rw [Nat.cast_pow, ← pow_add, Nat.add_sub_cancel' hlj]
    rw [this]; ring
  rw [hl] at h
  rcases mul_eq_zero.mp h with h0 | h0
  · exact absurd h0 (pow_ne_zero _ (by exact_mod_cast (Fact.out:p.Prime).ne_zero))
  · exact h0
end GhostGhost
variable {p:ℕ} [Fact p.Prime] {S:Type*} [CommRing S]
/-- 逐项证系数和为零 -/
theorem rangeEqZero2 (a:WittVector p S) (j:ℕ) (hj:1 ≤ j) :
    ∑ l ∈ Finset.range (j+1), a.coeff l^(p^(j-l)-1) *
      ((WittVector.map Polynomial.C a+WittVector.teichmuller p (Polynomial.X:S[X])).coeff l).coeff 1
      = 0 := by
  set φ:MvPolynomial ℕ ℤ →+* S := MvPolynomial.eval₂Hom (Int.castRingHom S) a.coeff
  set A:WittVector p (MvPolynomial ℕ ℤ) := WittVector.mk p X
  have hA:WittVector.map φ A = a := by
    ext n; simp [A, φ, WittVector.map_coeff]
  have hy:WittVector.map (Polynomial.mapRingHom φ)
      (WittVector.map Polynomial.C A+WittVector.teichmuller p (Polynomial.X:(MvPolynomial ℕ ℤ)[X]))
      = WittVector.map Polynomial.C a+WittVector.teichmuller p (Polynomial.X:S[X]) := by
    rw [map_add, WittVector.map_teichmuller, Polynomial.coe_mapRingHom, Polynomial.map_X, ← hA]
    congr 1
    ext n; simp [WittVector.map_coeff]
  have h0 := GhostGhost.rangeEqZero11 A j hj
  rw [← hy, ← hA]
  have := congrArg φ h0
  rw [map_zero] at this
  rw [← this, map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_mul, map_pow, WittVector.map_coeff, WittVector.map_coeff, Polynomial.coe_mapRingHom,
    Polynomial.coeff_map]
end WVD
end
end

/- Q.M36501 -/
section
namespace WVD
namespace MvPIsHom
/-- 由sum_le_sum推得rangePos -/
theorem rangePos {δ W s M N:ℕ} (hδ:0 < δ) (hW:0 < W) (hs:0 < s) (hN:N ≤ M*s)
    (hMulBd36:δ*W ≤ 2*N) :
    0 < ∑ i ∈ Finset.range δ, (s-i*W) ∧
      δ*N ≤ 8*(M+1)^2 * ∑ i ∈ Finset.range δ, (s-i*W) := by
  set S := ∑ i ∈ Finset.range δ, (s-i*W) with hS
  constructor
  · have := Finset.single_le_sum (f := fun i => s-i*W) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hδ)
    simp only [zero_mul, Nat.sub_zero] at this
    omega
  set κ := min δ (s/(2*W)+1) with hLog6
  have side6:κ ≤ δ := min_le_left _ _
  have hκ:κ*s ≤ 2*S := by
    have h1: ∑ i ∈ Finset.range κ, (s-i*W) ≤ S :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono side6) (fun _ _ _ => Nat.zero_le _)
    have h2: ∑ i ∈ Finset.range κ, s ≤ ∑ i ∈ Finset.range κ, 2*(s-i*W) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [Finset.mem_range] at hi
      have hi':i ≤ s/(2*W) := by
        have := min_le_right δ (s/(2*W)+1); omega
      have h3:i*(2*W) ≤ s := le_trans (Nat.mul_le_mul_right _ hi') (Nat.div_mul_le_self _ _)
      have h4:2*(i*W) ≤ s := by nlinarith
      omega
    rw [← Finset.mul_sum] at h2
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h2
    omega
  have hM:M*(2*S) ≤ 8*(M+1)^2*S := by
    have:2*M ≤ 8*(M+1)^2 := by nlinarith
    calc M*(2*S) = (2*M)*S := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ this
  rcases Nat.lt_or_ge (s/(2*W)+1) δ with hlt | hgeAux
  · have hExp8:κ = s/(2*W)+1 := by omega
    have hSEqMulRightCancel:s < κ*(2*W) := by
      rw [hExp8, Nat.add_mul, one_mul]; exact Nat.lt_div_mul_add (by omega)
    have h5:δ*W ≤ (4*M*κ)*W := by
      have:2*N ≤ 2*(M*s) := by omega
      have h6Aux:M*s ≤ M*(κ*(2*W)) := Nat.mul_le_mul_left _ hSEqMulRightCancel.le
      nlinarith
    have h7:δ ≤ 4*M*κ := Nat.le_of_mul_le_mul_right h5 hW
    calc δ*N ≤ (4*M*κ)*(M*s) :=     Nat.mul_le_mul h7 hN
      _ = 4*M*M*(κ*s) := by ring
      _ ≤ 4*M*M*(2*S) := Nat.mul_le_mul_left _ hκ
      _ = (8*M*M)*S := by ring
      _ ≤ 8*(M+1)^2*S := Nat.mul_le_mul_right _ (by nlinarith)
  · have hExp8:κ = δ := by omega
    rw [hExp8] at hκ
    calc δ*N ≤ δ*(M*s)    := Nat.mul_le_mul_left _ hN
      _ = M*(δ*s) := by     ring
      _ ≤ M*(2*S) := Nat.mul_le_mul_left _ hκ
      _ ≤ 8*(M+1)^2 *     S := hM
end MvPIsHom
end WVD
end

/- Q.M54146 -/
section
noncomputable section
namespace WVD
open MvPolynomial
open scoped Polynomial ENNReal
namespace MvPIsHom
/-- 推出a y≤(polyMvP y P).natDegree -/
theorem natBd21 {σ k:Type*} [CommRing k] [DecidableEq σ] (y:σ)
    {P:MvPolynomial σ k} {a:σ →₀ ℕ} (ha:a ∈ P.support):a y ≤ (polyMvP y P).natDegree := by
  apply Polynomial.le_natDegree_of_ne_zero
  rw [MvPolynomial.ne_zero_iff]
  refine ⟨a-Finsupp.single y (a y), ?_⟩
  rw [coeff68, ite_eq_left (by simp)]
  have:a-Finsupp.single y (a y)+Finsupp.single y (a y) = a :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr le_rfl)
  rw [this]; exact mem_support_iff.mp ha
/-- 分类证整数运算求polyMvP的值 -/
theorem poly74 {σ k:Type*} [CommRing k] [Nontrivial k] [DecidableEq σ] {rk:σ → ℕ}
    (hrk:Function.Injective rk) {l:ℕ} {y:σ} (hy:rk y = l)
    {τ:MvPolynomial σ k →ₐ[k] MvPolynomial σ k} (hτ:ConstSaturation rk τ)
    {P:MvPolynomial σ k} (hP:P ∈ supported k {v | rk v < l+1}) :
    polyMvP y (τ P) = Polynomial.taylor (τ (X y)-X y)
      ((polyMvP y P).map (τ:MvPolynomial σ k →+* MvPolynomial σ k)) := by
  set c := τ (X y)-X y with hc
  have hcs:c ∈ supported k {v | rk v < l} := by have := hτ y; rwa [hy] at this
  have hynAux:y ∉ {v | rk v < l} := by simp [hy]
  have mvPowerSeries_49: ∀ a, τ (C a) = C a := fun a => by rw [← MvPolynomial.algebraMap_eq]; exact τ.commutes a
  rw [supported_eq_range_rename] at hP
  obtain ⟨P', rfl⟩ := hP
  have:((polyMvP y).comp (τ:MvPolynomial σ k →+* MvPolynomial σ k)).comp
      (rename ((↑):{v | rk v < l+1} → σ)).toRingHom =
      (((Polynomial.taylorAlgHom c).toRingHom).comp
        ((Polynomial.mapRingHom (τ:MvPolynomial σ k →+* MvPolynomial σ k)).comp (polyMvP y))).comp
      (rename ((↑):{v | rk v < l+1} → σ)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [mvPowerSeries_49, mvPEqPoly5]
    · intro u
      by_cases huy:(u:σ) = y
      · have hY3:τ (X y) = X y+c := by rw [hc]; ring
        simp [huy, hY3, mvPEqPoly6, polyE37    hynAux hcs]
      · have hul:rk (u:σ) < l := by
          have h1:rk (u:σ) < l+1 := u.2
          have h2:rk (u:σ) ≠ l := fun h => huy (hrk (h.trans hy.symm))
          omega
        have hSuppEqBy:τ (X (u:σ)) ∈ supported k {v | rk v < l} := by
          have h1 := hτ (u:σ)
          have h2:X (u:σ) ∈ supported k {v | rk v < l} := X_mem_supported.mpr hul
          have h3:τ (X (u:σ))-X (u:σ) ∈ supported k {v | rk v < l} :=
            supported_mono (s := {v | rk v < rk (u:σ)}) (t := {v | rk v < l})
              (fun _ hvAux => lt_trans hvAux hul) h1
          simpa using add_mem h3 h2
        simp [mvPEqPoly4 huy, polyE37 hynAux hSuppEqBy]
  have := congrArg (fun f => f P') this
  simpa using this
end MvPIsHom
variable {σ α k:Type*} [Field k] {w rk:σ → ℕ}
  {T:α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}
/-- 选取多元式满足SuppFinsupp -/
theorem elim (hw: ∀ v, 0 < w v) (hrk:Function.Injective rk) {P Q:MvPolynomial σ k}
    {N s M l:ℕ} (hP:P ≠ 0) (hPQ:IsRelPrime P Q)
    (hPl:P ∈ supported k {v | rk v < l+1}) (hQl:Q ∈ supported k {v | rk v < l+1})
    (hPN:PolyH w N P) (polyH12:PolyH w N Q) (hs:0 < s) (hM:N ≤ M*s) :
    ∃ (R:MvPolynomial σ k) (N' s':ℕ), R ≠ 0 ∧ R ∈ supported k {v | rk v < l} ∧ PolyH w N' R ∧
      0 < s' ∧ N' ≤ 8*(M+1)^2*s' ∧
      ∀ τ, ConstSaturation rk τ → SuppFinsupp w s (τ P) → SuppFinsupp w s (τ Q) → SuppFinsupp w s' (τ R) := by
  classical
  have hPMemSupp:P ∈ supported k {v | rk v < l} →
      ∃ (R:MvPolynomial σ k) (N' s':ℕ), R ≠ 0 ∧ R ∈ supported k {v | rk v < l} ∧
        PolyH w N' R ∧ 0 < s' ∧ N' ≤ 8*(M+1)^2*s' ∧
        ∀ τ, ConstSaturation rk τ → SuppFinsupp w s (τ P) → SuppFinsupp w s (τ Q) → SuppFinsupp w s' (τ R) := by
    intro h
    refine ⟨P, N, s, hP, h, hPN, hs, ?_, fun τ _ h1 _ => h1⟩
    calc N ≤ M*s := hM
      _ ≤ 8*(M+1)^2*s := Nat.mul_le_mul_right _ (by nlinarith)
  by_cases hy: ∃ y, rk y = l
  swap
  · push Not at hy
    apply hPMemSupp
    refine supported_mono ?_ hPl
    intro v hvAux
    simp only [Set.mem_ofPred_eq] at hvAux ⊢
    have := hy v; omega
  obtain ⟨y, hy⟩ := hy
  by_cases hδ1:(MvPIsHom.polyMvP y P).natDegree = 0
  · apply hPMemSupp
    rw [mem_supported] at hPl ⊢
    intro u hu
    have hu' := hu
    rw [Finset.mem_coe, mem_vars_iff_mem_support] at hu'
    obtain ⟨a, ha, hua⟩ := hu'
    have h1:rk u < l+1 := hPl hu
    have h2:u ≠ y := by
      rintro rfl
      have := MvPIsHom.natBd21 u ha
      rw [hδ1] at this
      exact (Finsupp.mem_support_iff.mp hua) (by omega)
    have h3:rk u ≠ l := fun h => h2 (hrk (h.trans hy.symm))
    show rk u < l
    omega
  have hdP := MvPIsHom.natLeN6 (y := y) hPN
  have hMvP8 := MvPIsHom.natLeN6 (y := y) polyH12
  set F := MvPIsHom.polyMvP y P with hF
  set G := MvPIsHom.polyMvP y Q with hG
  have hsum := MvPIsHom.rangePos (δ := F.natDegree+G.natDegree) (W := w y) (M := M) (N := N)
    (by omega) (hw y) hs hM
    (by rw [Nat.add_mul]; omega)
  refine ⟨Polynomial.resultant F G F.natDegree G.natDegree, (F.natDegree+G.natDegree)*N,
    ∑ i ∈ Finset.range (F.natDegree+G.natDegree), (s-i*w y), ?_, ?_, ?_, hsum.1, hsum.2, ?_⟩
  ·
    have hrel:IsRelPrime (MvPIsHom.mvP12 (k := k) y P) (MvPIsHom.mvP12 y Q) := by
      intro d h1 h2
      have hu := hPQ (by simpa using map_dvd (MvPIsHom.mvP12 y).symm h1)
        (by simpa using map_dvd (MvPIsHom.mvP12 y).symm h2)
      simpa using hu.map (MvPIsHom.mvP12 y)
    have hP':MvPIsHom.mvP12 (k := k) y P ≠ 0 :=
      fun h => hP ((MvPIsHom.mvP12 y).injective (h.trans (map_zero _).symm))
    have hNeA := MvPIsHom.resultantNeZero2 hP' hrel
    have hEvalGt:Polynomial.resultant F G F.natDegree G.natDegree =
        rename (Subtype.val:{u // u ≠ y} → σ) (Polynomial.resultant (MvPIsHom.mvP12 y P) (MvPIsHom.mvP12 y Q)) := by
      rw [hF, hG, MvPIsHom.natEqMvP, MvPIsHom.natEqMvP, MvPIsHom.mvPRename4, MvPIsHom.mvPRename4,
        Polynomial.resultant_map_map]
      rfl
    rw [hEvalGt]
    intro h0
    apply hNeA
    exact rename_injective _ Subtype.val_injective (h0.trans (map_zero _).symm)
  ·
    exact MvPIsHom.resultantMem (supported k {v | rk v < l}).toSubring
      (fun i => MvPIsHom.coeffMemSupp hrk hy hPl i) (fun i => MvPIsHom.coeffMemSupp hrk hy hQl i) _ _
  ·
    exact MvPIsHom.polyResultant (fun i => (MvPIsHom.polyCoeff hPN i).mono (Nat.sub_le _ _))
      (fun i => (MvPIsHom.polyCoeff polyH12 i).mono (Nat.sub_le _ _)) _ _
  ·
    intro τ hτ hPBd7 hAlgMap16
    have e1:τ (Polynomial.resultant F G F.natDegree G.natDegree) =
        Polynomial.resultant (MvPIsHom.polyMvP y (τ P)) (MvPIsHom.polyMvP y (τ Q)) F.natDegree G.natDegree := by
      rw [MvPIsHom.poly74 hrk hy hτ hPl, MvPIsHom.poly74 hrk hy hτ hQl, MvPIsHom.resultantE _ _ _
        (Polynomial.natDegree_map_le) (Polynomial.natDegree_map_le), Polynomial.resultant_map_map]
      rfl
    rw [e1]
    exact MvPIsHom.sumRange4 (fun i => MvPIsHom.coeff11 hPBd7 i) (fun i => MvPIsHom.coeff11 hAlgMap16 i) _ _
end WVD
end
end

/- P.M36453 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
/-- 取满足v.2<dep v.1的子型 -/
def inrE {ι:Type} (dep:ι → ℕ):Type := {v:ι × ℕ // v.2 < dep v.1}
/-- 赋予inrE dep可判等性 -/
instance {ι:Type} [DecidableEq ι] (dep:ι → ℕ):DecidableEq (inrE dep) := Subtype.instDecidableEq
/-- 化简证inrE dep有限 -/
theorem elimInrDep11 {ι:Type} [Finite ι] (dep:ι → ℕ):Finite (inrE dep) :=
  Finite.of_injective (fun v:inrE dep => (⟨v.1.1, ⟨v.1.2, v.2⟩⟩:Σ l, Fin (dep l))) fun v w h => by
    obtain ⟨⟨l, j⟩, hvAux⟩ := v
    obtain ⟨⟨l', j'⟩, hw⟩ := w
    simp only [Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have:j = j' := by simpa using h
    subst this; rfl
/-- 赋予inrE dep有限枚举 -/
instance {ι:Type} [Finite ι] (dep:ι → ℕ):Fintype (inrE dep) := @Fintype.ofFinite _ (elimInrDep11 dep)
/-- 用多元式定义psIdl -/
abbrev psIdl (K:Type) [CommRing K] {ι:Type} (dep:ι → ℕ):Type := MvPolynomial (inrE dep) K
/-- 取ProjH为inrE dep→₀ ℕ -/
abbrev ProjH {ι:Type} (dep:ι → ℕ):Type := inrE dep →₀ ℕ
/-- 取Pt为ι→WittVector p S -/
abbrev Pt (p:ℕ) (ι:Type) (S:Type):Type := ι → WittVector p S
variable (p:ℕ) {ι:Type} {dep:ι → ℕ}
/-- 用商定义natBd -/
def natBd (v:inrE dep):ℝ := (p:ℝ)^(v.1.2+1)/(p:ℝ)^dep v.1.1
/-- 用权重定义idlEqP -/
def idlEqP (ω:ι → ℝ) (a:ProjH dep):ℝ := Finsupp.weight (fun v => ω v.1.1*natBd p v) a
/-- 用权重定义domDeg -/
def domDeg [DecidableEq ι] (a:ProjH dep) (l:ι):ℕ := Finsupp.weight (fun v:inrE dep => if v.1.1 = l then p^v.1.2 else 0) a
section dep152
variable (K:Type) [CommRing K] (dep)
/-- 构造子模smDep -/
def smDep (ω:ι → ℝ) (γ:ℝ):Submodule K (psIdl K dep) := restrictSupport K {a | idlEqP p ω a ≤ γ}
/-- 构造子模smDep6 -/
def smDep6 (ω:ι → ℝ) (γ:ℝ):Submodule K (psIdl K dep) := restrictSupport K {a | idlEqP p ω a < γ}
/-- 构造子模smDep3 -/
def smDep3 (ω:ι → ℝ) (γ:ℝ):Submodule K (psIdl K dep) := restrictSupport K {a | γ ≤ idlEqP p ω a}
/-- 构造子模smDep7 -/
def smDep7 (ω:ι → ℝ) (γ:ℝ):Submodule K (psIdl K dep) := restrictSupport K {a | γ < idlEqP p ω a}
/-- 构造子模smDep2 -/
def smDep2 (ω:ι → ℝ) (γ:ℝ):Submodule K (psIdl K dep) := restrictSupport K {a | idlEqP p ω a = γ}
/-- 取smDep5为smDep6 p dep K 1 T -/
abbrev smDep5 (T:ℝ):Submodule K (psIdl K dep) := smDep6 p dep K 1 T
/-- 由Module.Dual构造DualCarrier -/
abbrev DualCarrier (T:ℝ):Type := Module.Dual K (smDep5 p dep K T)
/-- 用dualAnnihilator定义natEqPoly -/
def natEqPoly (T:ℝ) (N:Submodule K (psIdl K dep)):Submodule K (DualCarrier p dep K T) :=
  (N.comap (smDep5 p dep K T).subtype).dualAnnihilator
end dep152
variable [Fact p.Prime]
section maps
variable {p} (K:Type) [CommRing K]
/-- 指定变量的代数求值 -/
def ev (dep:ι → ℕ) {S:Type} [CommRing S] [Algebra K S] (z:Pt p ι S):psIdl K dep →ₐ[K] S :=
  aeval fun v => (z v.1.1).coeff v.1.2
/-- 取值为WittVector.map f (z l) -/
def Pt.map {S S':Type} [CommRing S] [CommRing S'] (f:S →+* S') (z:Pt p ι S):Pt p ι S' :=
  fun l => WittVector.map f (z l)
variable (p dep) in
/-- 由WittVector.mk构造aevalId -/
def aevalId:Pt p ι (psIdl K dep) := fun l =>
  WittVector.mk p fun j => if h:j < dep l then X (⟨(l, j), h⟩:inrE dep) else 0
variable (p dep) in
/-- 由ev构造isRelBind -/
def isRelBind:psIdl K dep →ₐ[K] psIdl (psIdl K dep) dep :=
  ev K dep (Pt.map (C:psIdl K dep →+* psIdl (psIdl K dep) dep) (aevalId p dep K)+aevalId p dep (psIdl K dep))
variable (p) in
/-- 以映射复合构造D -/
def D (I:ProjH dep):Module.End K (psIdl K dep) :=
  ((lcoeff (psIdl K dep) I).restrictScalars K).comp (isRelBind p dep K).toLinearMap
variable (dep) in
/-- 由ev构造algIndepEqZero -/
def algIndepEqZero (y:Pt p ι K):psIdl K dep →ₐ[K] psIdl K dep :=
  ev K dep (Pt.map (C:K →+* psIdl K dep) y+aevalId p dep K)
variable (dep) in
/-- 用逆像定义smDep4 -/
def smDep4 (y:Pt p ι K) (ω:ι → ℝ) (θ:ℝ):Submodule K (psIdl K dep) :=
  (smDep7 p dep K ω θ).comap (algIndepEqZero dep K y).toLinearMap
variable (p) in
/-- 取wittVec2为y l:WittVector p K -/
def wittVec2 (y:ι → ℤ):Pt p ι K := fun l => (y l:WittVector p K)
/-- 用幂定义valBd3 -/
def Pt.valBd3 {S:Type} [CommRing S] (i:ι → ℕ) (z:Pt p ι S):Pt p ι S :=
  fun l => (⇑(WittVector.frobenius (p := p) (R := S)))^[i l] (z l)
end maps
/-- 按条件分段定义valLtOne2 -/
def valLtOne2 [DecidableEq ι] (T:Finset ι):ι → ℝ := fun l => if l ∈ T then 1 else 0
end APF.PPM.WCP
end
end

/- P.M14500 -/
section
noncomputable section
namespace APF.PPM.WCP.DepVec
open MvPolynomial
variable {p:ℕ} {ι:Type} {dep:ι → ℕ} {K:Type} [CommRing K]
/-- 以界限证明构造指标对 -/
def elimInrDep4 (l:ι) (i:ℕ) (h:i < dep l):inrE dep := ⟨(l, i), h⟩
/-- 用外延性得u=v -/
theorem uEqV2 {u v:inrE dep} (h₁:u.1.1 = v.1.1) (h₂:u.1.2 = v.1.2):u = v :=
  Subtype.ext (Prod.ext h₁ h₂)
/-- 按定义，将系数写作X值 -/
theorem aevalIdL {l:ι} {i:ℕ} (h:i < dep l):(aevalId p dep K l).coeff i = X (elimInrDep4 l i h) := by
  simp only [aevalId, WittVector.coeff_mk, h, dite_true]
  rfl
/-- 把系数化为X v -/
theorem aevalIdEqZero (v:inrE dep):(aevalId p dep K v.1.1).coeff v.1.2 = X v :=
  aevalIdL v.2
variable [Fact p.Prime]
/-- 把isRelBind化为维特映射 -/
theorem depEqVec (v:inrE dep) :
    isRelBind p dep K (X v) =
      (WittVector.map (C:psIdl K dep →+* psIdl (psIdl K dep) dep) (aevalId p dep K v.1.1) +
        aevalId p dep (psIdl K dep) v.1.1).coeff v.1.2 :=
  aeval_X _ _
/-- 用量化式刻画truncate -/
theorem wittIffCoeff {S:Type} [CommRing S] {n:ℕ} {a b:WittVector p S} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
    rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this
  · intro h
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i i.2
end APF.PPM.WCP.DepVec
end
end

/- P.M26744 -/
section
noncomputable section
namespace APF.PPM.WCP.DepVec
open MvPolynomial WVD
variable {p:ℕ} {ι:Type} {dep:ι → ℕ} {K:Type} [CommRing K] [DecidableEq ι]
/-- 逐点证domDeg保持加法 -/
theorem add15 (a b:ProjH dep):domDeg p (a+b) = domDeg p a+domDeg p b :=
  funext fun _ => map_add _ a b
/-- 逐点证domDeg为零 -/
theorem depEqZero:domDeg p (0:ProjH dep) = 0 :=
  funext fun _ => map_zero _
/-- 核对domDeg与分段式相等 -/
theorem finsuppEqSingle (v:inrE dep) (l:ι) :
    domDeg p (Finsupp.single v 1) l = if v.1.1 = l then p^v.1.2 else 0 :=
  WtEqZero.finsupp10 _ v
variable (p dep K) in
/-- 由x和carrier构造dep18 -/
def dep18 (l:ι):MulSubgroups (psIdl (psIdl K dep) dep) where
  F x :=
    { carrier := {G | ∀ I, ∀ a ∈ (G.coeff I).support, ((domDeg p a l+domDeg p I l:ℕ):ℤ) = x}
      zero_mem' := fun I a ha => by simp at ha, add_mem' := fun {G H} hG hH I a ha => by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at ha
        rcases Finset.mem_union.mp (support_add ha) with h | h
        exacts [hG I a h, hH I a h]
      neg_mem' := fun {G} hG I a ha => hG I a (by simpa using ha) }
  one := by
    intro I a ha
    rw [coeff_one] at ha
    split_ifs at ha with h
    · subst h
      rw [← C_1] at ha
      rw [WtEqZero.aEqZero4 ha, depEqZero]
      simp
    · simp at ha
  mul := by
    intro x y G H hG hH I a ha
    rw [coeff_mul] at ha
    obtain ⟨⟨I₁, I₂⟩, hI, ha'⟩ := Finset.mem_biUnion.mp (support_sum ha)
    obtain ⟨a₁, h₁, a₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ ha')
    have hI':I₁+I₂ = I := by simpa using hI
    rw [← hG I₁ a₁ h₁, ← hH I₂ a₂ h₂, ← hI', add15, add15]
    simp only [Pi.add_apply]
    push_cast
    ring
/-- 分类证单项式属于F -/
theorem monomialDep6 (l:ι) (I a:ProjH dep) (c:K) :
    (monomial I (monomial a c):psIdl (psIdl K dep) dep) ∈ (dep18 p dep K l).F (domDeg p a l+domDeg p I l:ℕ) := by
  intro I' a' ha
  rw [coeff_monomial] at ha
  split_ifs at ha with h
  · subst h
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  · simp at ha
variable [Fact p.Prime]
/-- 分类证isRelBind属于F -/
theorem depMem31 (l:ι) (v:inrE dep) :
    isRelBind p dep K (X v) ∈ (dep18 p dep K l).F ((if v.1.1 = l then p^v.1.2 else 0:ℕ):ℤ) := by
  have hdegAux: ∀ t:inrE dep, ((domDeg p (Finsupp.single t 1) l:ℕ):ℤ) =
      (if t.1.1 = l then 1 else 0)*(p:ℤ)^t.1.2 := by
    intro t
    rw [finsuppEqSingle]
    split_ifs <;> simp
  have hw:AnalyticAtH (dep18 p dep K l) (if v.1.1 = l then 1 else 0) v.1.2
      (WittVector.map (C:psIdl K dep →+* psIdl (psIdl K dep) dep) (aevalId p dep K v.1.1)) := by
    intro i hi
    have hi':i < dep v.1.1 := lt_of_le_of_lt hi v.2
    have h := monomialDep6 (p := p) l 0 (Finsupp.single (elimInrDep4 _ i hi') 1) (1:K)
    rw [depEqZero, Pi.zero_apply, add_zero, hdegAux] at h
    rw [WittVector.map_coeff, aevalIdL hi']
    exact h
  have he:AnalyticAtH (dep18 p dep K l) (if v.1.1 = l then 1 else 0) v.1.2 (aevalId p dep (psIdl K dep) v.1.1) := by
    intro i hi
    have hi':i < dep v.1.1 := lt_of_le_of_lt hi v.2
    have h := monomialDep6 (p := p) l (Finsupp.single (elimInrDep4 _ i hi') 1) 0 (1:K)
    rw [depEqZero, Pi.zero_apply, zero_add, hdegAux] at h
    rw [aevalIdL hi']
    exact h
  have h := (hw.add he) v.1.2 le_rfl
  rw [depEqVec]
  convert h using 2
  split_ifs <;> simp
/-- 改写证isRelBind属于F -/
theorem depMem29 (l:ι) (b:ProjH dep) (c:K) :
    isRelBind p dep K (monomial b c) ∈ (dep18 p dep K l).F (domDeg p b l) := by
  have hC: ∀ c:K, algebraMap K (psIdl (psIdl K dep) dep) c ∈ (dep18 p dep K l).F 0 := fun c => by
    have h := monomialDep6 (p := p) l (0:ProjH dep) 0 c
    rw [depEqZero] at h
    exact h
  rw [aeval_unique (isRelBind p dep K)]
  refine MulSubgroups.mvPEqMap2 _ hC (fun v => ((if v.1.1 = l then p^v.1.2 else 0:ℕ):ℤ)) _ _ _
    (fun v _ => depMem31 l v) fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact finsupp2 b
/-- 选取b实现domDeg p b等式 -/
theorem add186 {I a:ProjH dep} {Q:psIdl K dep} (ha:a ∈ ((isRelBind p dep K Q).coeff I).support) :
    ∃ b ∈ Q.support, domDeg p b = domDeg p a+domDeg p I := by
  rw [Q.as_sum, map_sum, coeff_sum] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  refine ⟨b, hb, funext fun l => ?_⟩
  exact_mod_cast (depMem29 l b _ I a hab).symm
end APF.PPM.WCP.DepVec
end
end

/- P.M59446 -/
section
noncomputable section
namespace APF.PPM.WCP.DepVec
open MvPolynomial WVD
variable {p:ℕ} [Fact p.Prime] {ι:Type} {dep:ι → ℕ} {K:Type} [CommRing K]
/-- 用条件集定义finEqRk -/
def finEqRk (u:inrE dep):Set (inrE dep) := {t | t.1.1 = u.1.1 ∧ t.1.2 < u.1.2}
variable (p K) in
/-- 用差定义dep6 -/
def dep6 (u:inrE dep):psIdl (psIdl K dep) dep := isRelBind p dep K (X u)-C (X u)-X u
/-- 验证变量支撑限制 -/
theorem mvPSupported2 {σ R:Type*} [CommRing R] {T:Set σ} {t:σ} (ht:t ∈ T) :
    (X t:MvPolynomial σ R) ∈ supported R T :=
  Algebra.subset_adjoin ⟨t, ht, rfl⟩
/-- 改写得dep6 p K u∈A -/
theorem depMemA (u:inrE dep) (A:Subring (psIdl (psIdl K dep) dep))
    (hw: ∀ t ∈ finEqRk u, C (X t) ∈ A) (he: ∀ t ∈ finEqRk u, X t ∈ A):dep6 p K u ∈ A := by
  have h := coeffA (a := WittVector.map (C:psIdl K dep →+* psIdl (psIdl K dep) dep) (aevalId p dep K u.1.1))
    (b := aevalId p dep (psIdl K dep) u.1.1) A u.1.2 (fun i hi => ?_) (fun i hi => ?_)
  · rwa [WittVector.map_coeff, aevalIdEqZero, aevalIdEqZero, ← depEqVec] at h
  · rw [WittVector.map_coeff, aevalIdL (hi.trans u.2)]
    exact hw _ ⟨rfl, hi⟩
  · rw [aevalIdL (hi.trans u.2)]
    exact he _ ⟨rfl, hi⟩
/-- 反证证系数为零 -/
theorem depEqZero7 {u v:inrE dep} (hvAux:v ∉ finEqRk u) :
    (dep6 p K u).coeff (Finsupp.single v 1) = 0 := by
  have h:dep6 p K u ∈ supported (psIdl K dep) (finEqRk u) :=
    depMemA u (supported (psIdl K dep) (finEqRk u)).toSubring
      (fun t _ => Subalgebra.algebraMap_mem _ _) fun t ht => mvPSupported2 ht
  by_contra h0
  exact hvAux (mem_supported.1 h ((mem_vars_iff_mem_support v).2 ⟨_, mem_support_iff.2 h0, by simp⟩))
/-- 限定系数中出现的变量 -/
theorem depMemSupp (u:inrE dep) (I:ProjH dep):(dep6 p K u).coeff I ∈ supported K (finEqRk u) := by
  obtain ⟨G, hG⟩ := depMemA (p := p) u
    (MvPolynomial.map (σ := inrE dep) (supported K (finEqRk u)).toSubring.subtype).range
    (fun t ht => ⟨C ⟨X t, mvPSupported2 ht⟩, map_C _ _⟩) fun t _ => ⟨X t, map_X _ _⟩
  rw [← hG, coeff_map]
  exact (G.coeff I).2
/-- 环化简，把系数化为和 -/
theorem dep41 [DecidableEq ι] (u v:inrE dep) :
    (isRelBind p dep K (X u)).coeff (Finsupp.single v 1) =
      (if u = v then 1 else 0)+(dep6 p K u).coeff (Finsupp.single v 1) := by
  have h0:(0:ProjH dep) ≠ Finsupp.single v 1 := (Finsupp.single_ne_zero.2 one_ne_zero).symm
  rw [dep6, MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, coeff_C, ite_eq_right h0, coeff_X]
  simp only [Finsupp.single_left_inj one_ne_zero]
  ring
end APF.PPM.WCP.DepVec
end
end

/- P.M44118 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
variable {p:ℕ} [Fact p.Prime] {ι:Type} {dep:ι → ℕ} {K:Type} [CommRing K]
  {S S':Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
omit [Fact p.Prime] in
/-- 把ev化为系数 -/
theorem depEqCoeff (z:Pt p ι S) (v:inrE dep):ev K dep z (X v) = (z v.1.1).coeff v.1.2 := aeval_X _ _
/-- 改写得ev K dep z=ev K dep z' -/
theorem evalId5L {z z':Pt p ι S}
    (h: ∀ l, WittVector.truncate (dep l) (z l) = WittVector.truncate (dep l) (z' l)) :
    ev K dep z = ev K dep z' := by
  refine algHom_ext fun v => ?_
  rw [depEqCoeff, depEqCoeff]
  exact DepVec.wittIffCoeff.1 (h v.1.1) v.1.2 v.2
/-- 按定义证φ与ev换序 -/
theorem sfE (φ:S →ₐ[K] S') (z:Pt p ι S) (Q:psIdl K dep) :
    φ (ev K dep z Q) = ev K dep (Pt.map (φ:S →+* S') z) Q := by
  have:φ.comp (ev K dep z) = ev K dep (Pt.map (φ:S →+* S') z) := by
    refine algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, depEqCoeff, depEqCoeff, Pt.map, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun this Q
/-- 逐点证map保持加法 -/
theorem Pt.add41 (f:S →+* S') (x y:Pt p ι S):Pt.map f (x+y) = Pt.map f x+Pt.map f y := by
  funext l
  exact map_add (WittVector.map f) (x l) (y l)
/-- 逐点，把映射化为wittVec2 -/
theorem Pt.wittVecE4 (f:S →+* S') (z:ι → ℤ):Pt.map f (wittVec2 p S z) = wittVec2 p S' z := by
  funext l
  exact map_intCast (WittVector.map f) (z l)
/-- 改写证映射保持truncate -/
theorem wittVecE2 (z:Pt p ι S) (l:ι) :
    WittVector.truncate (dep l) (Pt.map (ev K dep z:psIdl K dep →+* S) (aevalId p dep K) l) =
      WittVector.truncate (dep l) (z l) := by
  refine DepVec.wittIffCoeff.2 fun j hj => ?_
  rw [Pt.map, WittVector.map_coeff, DepVec.aevalIdL hj]
  exact depEqCoeff z _
omit [Fact (Nat.Prime p)] in
/-- 推出ev K dep (aevalId p dep K) Q=Q -/
theorem depEqQ (Q:psIdl K dep):ev K dep (aevalId p dep K) Q = Q := by
  have:ev K dep (aevalId p dep K) = AlgHom.id K _ := by
    refine algHom_ext fun v => ?_
    rw [depEqCoeff, DepVec.aevalIdEqZero]
    rfl
  exact DFunLike.congr_fun this Q
/-- 按定义，把ev化为常数项 -/
theorem depEqConstCoeff (Q:psIdl K dep):ev K dep (0:Pt p ι K) Q = constantCoeff Q := by
  have:ev K dep (0:Pt p ι K) = aeval (0:inrE dep → K) := by
    refine algHom_ext fun v => ?_
    rw [depEqCoeff, aeval_X]
    exact WittVector.zero_coeff _ _ _
  rw [this, aeval_zero]
  rfl
/-- 核对wittVec2对truncate的影响 -/
theorem wittVecE5 [CharP S p] {z z':ι → ℤ} {l:ι} {n:ℕ} (h:z l ≡ z' l [ZMOD (p:ℤ)^n]) :
    WittVector.truncate n (wittVec2 p S z l) = WittVector.truncate n (wittVec2 p S z' l) := by
  have hp:WittVector.truncate n ((p:WittVector p S)^n) = WittVector.truncate n 0 := by
    refine DepVec.wittIffCoeff.2 fun j hj => ?_
    rw [WittVector.coeff_p_pow_eq_zero p S hj.ne, WittVector.zero_coeff]
  obtain ⟨c, hc⟩ := h.dvd
  have e:wittVec2 p S z' l = wittVec2 p S z l+(p:WittVector p S)^n*(c:WittVector p S) := by
    rw [wittVec2, wittVec2, eq_add_of_sub_eq' hc]
    push_cast
    rfl
  rw [e, map_add, map_mul, hp, map_zero, zero_mul, add_zero]
/-- 求得常数项为z l -/
theorem wittVecE8 (z:ι → ℤ) (l:ι):(wittVec2 p S z l).coeff 0 = (z l:S) := by
  exact map_intCast (WittVector.constantCoeff (p := p) (R := S)) (z l)
/-- 按定义，把D p K I Q化为系数 -/
theorem pderiv2 (I:ProjH dep) (Q:psIdl K dep):D p K I Q = (isRelBind p dep K Q).coeff I := rfl
/-- 逐点，将Pt.map化为映射 -/
private theorem Pt.hIdL {A B E:Type} [CommRing A] [CommRing B] [CommRing E] (g:B →+* E) (f:A →+* B)
    (z:Pt p ι A):Pt.map g (Pt.map f z) = Pt.map (g.comp f) z := by
  funext l
  ext j
  simp only [Pt.map, WittVector.map_coeff, RingHom.comp_apply]
/-- 逐点证映射为零 -/
private theorem Pt.toFunEqZero {A B:Type} [CommRing A] [CommRing B] (f:A →+* B) :
    Pt.map f (0:Pt p ι A) = 0 := by
  funext l
  exact map_zero (WittVector.map f)
/-- 逐点，把映射化为aevalId -/
private theorem evalE34 {A B:Type} [CommRing A] [CommRing B] (f:psIdl A dep →+* psIdl B dep)
    (hf: ∀ v, f (X v) = X v):Pt.map f (aevalId p dep A) = aevalId p dep B := by
  funext l
  ext1 j
  rw [Pt.map, WittVector.map_coeff]
  by_cases hj:j < dep l
  · rw [DepVec.aevalIdL hj, DepVec.aevalIdL hj, hf]
  · simp [aevalId, hj]
omit [Fact p.Prime] in
/-- 把ev化为代数映射 -/
private theorem depEqMvP2 (Q:psIdl K dep) :
    ev K dep (aevalId p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have:ev K dep (aevalId p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [depEqCoeff, DepVec.aevalIdEqZero, mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q
variable (K dep) in
/-- 由aevalTower构造evalEqZero -/
private def evalEqZero (x η:Pt p ι S):psIdl (psIdl K dep) dep →ₐ[K] S :=
  aevalTower (ev K dep x) fun v => (η v.1.1).coeff v.1.2
/-- 把evalEqZero化为ev -/
private theorem dep57 (x η:Pt p ι S) (Q:psIdl K dep) :
    evalEqZero dep K x η (isRelBind p dep K Q) = ev K dep (x+η) Q := by
  rw [isRelBind, sfE, Pt.add41, Pt.hIdL]
  refine DFunLike.congr_fun (evalId5L fun l => ?_) Q
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add, evalEqZero, aevalTower_comp_C, wittVecE2]
  congr 1
  refine DepVec.wittIffCoeff.2 fun j hj => ?_
  rw [Pt.map, WittVector.map_coeff, DepVec.aevalIdL hj]
  exact aevalTower_X _ _ _
omit [Fact p.Prime] in
/-- 将evalEqZero化为积 -/
private theorem depE63 (x η:Pt p ι S) (I:ProjH dep) (R:psIdl K dep) :
    evalEqZero dep K x η (monomial I R) = ev K dep x R*ev K dep η (monomial I 1) := by
  rw [monomial_eq, monomial_eq, C_1, one_mul, map_mul, map_finsuppProd, map_finsuppProd, evalEqZero, aevalTower_C]
  simp only [map_pow, aevalTower_X, depEqCoeff]
omit [Fact p.Prime] in
/-- 将evalEqZero展开为系数和 -/
private theorem dep33 (x η:Pt p ι S) {G:psIdl (psIdl K dep) dep} {s:Finset (ProjH dep)} (hs:G.support ⊆ s) :
    evalEqZero dep K x η G = ∑ I ∈ s, ev K dep x (G.coeff I)*ev K dep η (monomial I 1) := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum, ← Finset.sum_subset hs]
  · exact Finset.sum_congr rfl fun I _ => depE63 x η I _
  · intro I _ hI
    rw [notMem_support_iff.1 hI, map_zero, zero_mul]
/-- 按定义，将ev展开为有限和 -/
theorem eval10 (x η:Pt p ι S) (Q:psIdl K dep) {s:Finset (ProjH dep)} (hs:(isRelBind p dep K Q).support ⊆ s) :
    ev K dep (x+η) Q = ∑ I ∈ s, ev K dep x (D p K I Q)*ev K dep η (monomial I 1) := by
  rw [← dep57, dep33 x η hs]
  rfl
/-- 把系数化为ev -/
private theorem dep17 (x:Pt p ι S) (I:ProjH dep) (Q:psIdl K dep) :
    (ev K dep (Pt.map (C:S →+* psIdl S dep) x+aevalId p dep S) Q).coeff I = ev K dep x (D p K I Q) := by
  have h:mapAlgHom (ev K dep x) (isRelBind p dep K Q) =
      ev K dep (Pt.map (C:S →+* psIdl S dep) x+aevalId p dep S) Q := by
    rw [isRelBind, sfE, Pt.add41, Pt.hIdL,
      evalE34 (A := psIdl K dep) (B := S) _ fun v => by rw [RingHom.coe_coe, mapAlgHom_apply, map_X]]
    refine DFunLike.congr_fun (evalId5L fun l => ?_) Q
    rw [Pi.add_apply, Pi.add_apply, map_add, map_add]
    congr 1
    refine DepVec.wittIffCoeff.2 fun j hj => ?_
    rw [Pt.map, Pt.map, WittVector.map_coeff, WittVector.map_coeff, DepVec.aevalIdL hj]
    exact (map_C _ _).trans (congrArg C (depEqCoeff x _))
  rw [← h, mapAlgHom_apply, coeff_map]
  rfl
/-- 用外延性证D为一 -/
theorem depEqOne:D p K (0:ProjH dep) = 1 := by
  refine LinearMap.ext fun Q => ?_
  have h:(evalEqZero dep K (aevalId p dep K) 0:psIdl (psIdl K dep) dep →+* psIdl K dep) = constantCoeff := by
    refine ringHom_ext (fun R => ?_) fun v => ?_
    · rw [RingHom.coe_coe, evalEqZero, aevalTower_C, depEqQ, constantCoeff_C]
    · rw [RingHom.coe_coe, evalEqZero, aevalTower_X, constantCoeff_X]
      exact WittVector.zero_coeff _ _ _
  have h' := dep57 (aevalId p dep K) 0 Q
  rw [add_zero, depEqQ, ← RingHom.coe_coe, h] at h'
  exact h'
/-- 将constantCoeff值化为Q.coeff I -/
theorem constEqCoeff (I:ProjH dep) (Q:psIdl K dep):constantCoeff (D p K I Q) = Q.coeff I := by
  rw [← depEqConstCoeff (p := p), ← dep17, Pt.toFunEqZero, zero_add, depEqQ]
/-- 将D p K I (Q*R)展开为有限和 -/
theorem mulEqHasAntidiagonal [DecidableEq ι] (I:ProjH dep) (Q R:psIdl K dep) :
    D p K I (Q*R) = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal I, D p K q.1 Q*D p K q.2 R := by
  rw [pderiv2, map_mul, coeff_mul]
  rfl
/-- 选取b实现domDeg p b等式 -/
theorem add12 [DecidableEq ι] {I a:ProjH dep} {Q:psIdl K dep} (ha:a ∈ (D p K I Q).support) :
    ∃ b ∈ Q.support, domDeg p b = domDeg p a+domDeg p I := by
  exact DepVec.add186 ha
/-- 由le_weight推得depE23 -/
theorem depE23 [Finite ι] [DecidableEq ι] (w:ι → ℕ):{a:ProjH dep | domDeg p a = w}.Finite := by
  refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun v:inrE dep => w v.1.1)).subset ?_
  rintro a rfl v
  refine Finsupp.le_weight (fun u:inrE dep => if u.1.1 = v.1.1 then p^u.1.2 else 0) ?_ a
  simp [(Fact.out:p.Prime).ne_zero]
/-- 逐项，将D展开为系数和 -/
private theorem monomial34 (I J:ProjH dep) (Q:psIdl K dep) {s:Finset (ProjH dep)} (hs:(isRelBind p dep K Q).support ⊆ s) :
    D p K I (D p K J Q) = ∑ L ∈ s, (D p K J (monomial L 1)).coeff I • D p K L Q := by
  have hw: ∀ R:psIdl K dep, ev K dep (Pt.map (C:psIdl (psIdl K dep) dep →+* psIdl (psIdl (psIdl K dep) dep) dep)
      (Pt.map (C:psIdl K dep →+* psIdl (psIdl K dep) dep) (aevalId p dep K))) R = C (C R) := fun R => by
    rw [Pt.hIdL]
    have h := sfE (IsScalarTower.toAlgHom K (psIdl K dep) (psIdl (psIdl (psIdl K dep) dep) dep)) (aevalId p dep K) R
    rw [depEqQ] at h
    exact h.symm
  rw [pderiv2 I, isRelBind, ← dep17, Pt.add41, add_assoc, eval10 _ _ Q hs, coeff_sum, coeff_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [hw, coeff_C_mul, coeff_C_mul, dep17, depEqMvP2, coeff_map, algebraMap_eq, mul_comm,
    smul_eq_C_mul]
/-- 由pderiv2推得coeff147 -/
private theorem coeff147 (I J:ProjH dep) (R:psIdl K dep):(D p K J R).coeff I = (D p K I R).coeff J := by
  classical
  have hw: ∀ T:psIdl K dep, ev K dep (Pt.map (C:psIdl K dep →+* psIdl (psIdl K dep) dep) (aevalId p dep K)) T = C T := fun T => by
    have h := sfE (IsScalarTower.toAlgHom K (psIdl K dep) (psIdl (psIdl K dep) dep)) (aevalId p dep K) T
    rw [depEqQ] at h
    exact h.symm
  rw [pderiv2 J, isRelBind, add_comm, eval10 _ _ R (s := insert I (isRelBind p dep K R).support) (Finset.subset_insert _ _),
    coeff_sum, coeff_sum, Finset.sum_eq_single_of_mem I (Finset.mem_insert_self _ _)]
  · rw [hw, mul_comm, coeff_C_mul, depEqMvP2, coeff_map, algebraMap_eq, mul_comm, coeff_C_mul, coeff_monomial]
    simp
  · intro L _ hL
    rw [hw, mul_comm, coeff_C_mul, depEqMvP2, coeff_map, algebraMap_eq, mul_comm, coeff_C_mul, coeff_monomial]
    simp [hL]
/-- 将D p K I*D p K J展开为系数和 -/
theorem mulEqDep [Finite ι] [DecidableEq ι] (I J:ProjH dep) :
    D p K I*D p K J =
      ∑ L ∈ (depE23 (p := p) (domDeg p I+domDeg p J)).toFinset, (D p K J (monomial L 1)).coeff I • D p K L := by
  refine LinearMap.ext fun Q => ?_
  rw [mul_apply_eq_comp, LinearMap.sum_apply,
    monomial34 I J Q (s := (depE23 (p := p) (domDeg p I+domDeg p J)).toFinset ∪ (isRelBind p dep K Q).support)
      Finset.subset_union_right]
  refine (Finset.sum_subset Finset.subset_union_left fun L _ hL => ?_).symm
  have h0:(D p K J (monomial L 1)).coeff I = 0 := by
    by_contra h
    obtain ⟨b, hb, e⟩ := add12 (mem_support_iff.2 h)
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)] at e
    exact hL ((Set.Finite.mem_toFinset _).2 e)
  rw [h0, zero_smul]
/-- 逐项得Commute (D p K I) (D p K J) -/
theorem commute19 (I J:ProjH dep):Commute (D p K I) (D p K J) := by
  refine LinearMap.ext fun Q => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, monomial34 I J Q subset_rfl, monomial34 J I Q subset_rfl]
  exact Finset.sum_congr rfl fun L _ => by rw [coeff147]
/-- 改写证整理D与map的次序 -/
theorem mvP45 {A:Type} [CommRing A] (f:K →+* A) (I:ProjH dep) (Q:psIdl K dep) :
    D p A I (MvPolynomial.map f Q) = MvPolynomial.map f (D p K I Q) := by
  let _:Algebra K A := f.toAlgebra
  have h := dep17 (aevalId p dep A) I Q
  rw [depEqMvP2] at h
  refine Eq.trans ?_ h
  rw [pderiv2, isRelBind, ev, ev]
  exact congrArg (fun G:psIdl (psIdl A dep) dep => G.coeff I) (aeval_map_algebraMap A _ Q)
/-- 把ev化为代数映射 -/
theorem dep13 (y:Pt p ι K) (x:Pt p ι S) (Q:psIdl K dep) :
    ev K dep x (algIndepEqZero dep K y Q) = ev K dep (Pt.map (algebraMap K S) y+x) Q := by
  rw [algIndepEqZero, sfE, Pt.add41, Pt.hIdL]
  refine DFunLike.congr_fun (evalId5L fun l => ?_) Q
  have hC:(ev K dep x:psIdl K dep →+* S).comp C = algebraMap K S := (ev K dep x).comp_algebraMap
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add, wittVecE2, hC]
/-- 改写求algIndepEqZero的值 -/
theorem depEqHom:algIndepEqZero dep K (0:Pt p ι K) = AlgHom.id K _ := by
  refine AlgHom.ext fun Q => ?_
  rw [algIndepEqZero, Pt.toFunEqZero, zero_add, depEqQ]
  rfl
/-- 改写核对algIndepEqZero的等式 -/
theorem trdeg2 (y y':Pt p ι K) (Q:psIdl K dep):algIndepEqZero dep K (y+y') Q = algIndepEqZero dep K y (algIndepEqZero dep K y' Q) := by
  conv_rhs => rw [algIndepEqZero, dep13]
  rw [algIndepEqZero, Pt.add41, add_comm (Pt.map _ y), add_assoc]
  rfl
/-- y换成y'不改变algIndepEqZero -/
theorem dep27 {y y':Pt p ι K}
    (h: ∀ l, WittVector.truncate (dep l) (y l) = WittVector.truncate (dep l) (y' l)) :
    algIndepEqZero dep K y = algIndepEqZero dep K y' := by
  refine evalId5L fun l => ?_
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add]
  congr 1
  refine DepVec.wittIffCoeff.2 fun j hj => ?_
  rw [Pt.map, Pt.map, WittVector.map_coeff, WittVector.map_coeff, DepVec.wittIffCoeff.1 (h l) j hj]
/-- 把系数化为ev -/
theorem dep14 (y:Pt p ι K) (I:ProjH dep) (Q:psIdl K dep) :
    (algIndepEqZero dep K y Q).coeff I = ev K dep y (D p K I Q) := by
  exact dep17 y I Q
/-- 改写证algIndepEqZero与D换序 -/
theorem dep38 (y:Pt p ι K) (I:ProjH dep) (Q:psIdl K dep) :
    algIndepEqZero dep K y (D p K I Q) = D p K I (algIndepEqZero dep K y Q) := by
  rw [pderiv2 I (algIndepEqZero dep K y Q), isRelBind, dep13, algIndepEqZero, ← dep17, Pt.add41, Pt.hIdL, add_assoc]
  rfl
/-- 选取b控制domDeg -/
theorem exSupp [DecidableEq ι] {y:Pt p ι K} {a:ProjH dep} {Q:psIdl K dep} (ha:a ∈ (algIndepEqZero dep K y Q).support) :
    ∃ b ∈ Q.support, (∀ l, domDeg p a l ≤ domDeg p b l) ∧ ∀ l, y l = 0 → domDeg p a l = domDeg p b l := by
  rw [mem_support_iff, dep14, (D p K a Q).as_sum, map_sum] at ha
  obtain ⟨c, hc, hNeA⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨b, hb, e⟩ := add12 hc
  refine ⟨b, hb, fun l => by rw [e]; exact Nat.le_add_left _ _, fun l hl => ?_⟩
  have h0:domDeg p c l = 0 := by
    rw [domDeg, Finsupp.weight_apply]
    refine Finset.sum_eq_zero fun v hvAux => ?_
    have hvl:v.1.1 ≠ l := by
      rintro rfl
      refine hNeA ?_
      rw [ev, aeval_monomial, Finsupp.prod, Finset.prod_eq_zero hvAux, mul_zero]
      rw [hl, WittVector.zero_coeff, zero_pow (Finsupp.mem_support_iff.1 hvAux)]
    simp [hvl]
  rw [e, Pi.add_apply, h0, zero_add]
/-- 由depEqZero7推得finsupp18 -/
theorem finsupp18 [DecidableEq ι] (v u:inrE dep) :
    (u = v → D p K (Finsupp.single v 1) (X u) = 1) ∧
    (u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2 → D p K (Finsupp.single v 1) (X u) = 0) ∧
    D p K (Finsupp.single v 1) (X u) ∈ supported K {t:inrE dep | t.1.1 = u.1.1 ∧ t.1.2 < u.1.2} := by
  rw [pderiv2, DepVec.dep41]
  refine ⟨?_, fun h => ?_, add_mem ?_ (DepVec.depMemSupp u _)⟩
  · rintro rfl
    rw [DepVec.depEqZero7 fun h => lt_irrefl _ h.2]
    simp
  · have hNeA:u ≠ v := by
      rintro rfl
      simp at h
    rw [DepVec.depEqZero7 fun hvAux => h.elim (fun h => h hvAux.1.symm) fun h => lt_asymm h hvAux.2]
    simp [hNeA]
  · split_ifs
    exacts [one_mem _, zero_mem _]
/-- 将D化为和 -/
private theorem finsupp35 [DecidableEq ι] (v:inrE dep) (Q R:psIdl K dep) :
    D p K (Finsupp.single v 1) (Q*R) =
      D p K (Finsupp.single v 1) Q*R+Q*D p K (Finsupp.single v 1) R := by
  rw [mulEqHasAntidiagonal, Finsupp.antidiagonal_single, Finset.sum_map, Finset.Nat.sum_antidiagonal_succ]
  simp [depEqOne, add_comm]
/-- 对Q归纳，将D展开为求和 -/
theorem finsuppEqInr [Finite ι] [DecidableEq ι] (v:inrE dep) (Q:psIdl K dep) :
    D p K (Finsupp.single v 1) Q = ∑ u:inrE dep, D p K (Finsupp.single v 1) (X u)*pderiv u Q := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    have h0:(0:ProjH dep) ≠ Finsupp.single v 1 := (Finsupp.single_ne_zero.2 one_ne_zero).symm
    rw [pderiv2, algHom_C]
    change (C (C c):psIdl (psIdl K dep) dep).coeff _ = _
    simp [coeff_C, h0]
  | add Q R hQ hR => simp only [map_add, hQ, hR, mul_add, Finset.sum_add_distrib]
  | mul_X Q u hQ =>
    rw [finsupp35, hQ, Finset.sum_mul]
    have h:Q*D p K (Finsupp.single v 1) (X u) =
        ∑ t:inrE dep, D p K (Finsupp.single v 1) (X t)*(Q*pderiv t (X u)) := by
      rw [Finset.sum_eq_single u]
      · rw [pderiv_X_self, mul_one, mul_comm]
      · intro t _ ht
        rw [pderiv_X_of_ne ht.symm, mul_zero, mul_zero]
      · simp
    rw [h, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [pderiv_mul]
    ring
/-- 对hn归纳得pderiv v Q=0 -/
theorem pderivEqZero5 [Finite ι] [DecidableEq ι] {l:ι} {Q:psIdl K dep}
    (h: ∀ v:inrE dep, v.1.1 = l → D p K (Finsupp.single v 1) Q = 0) (v:inrE dep) (hvAux:v.1.1 = l) :
    pderiv v Q = 0 := by
  induction hn:dep l-v.1.2 using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    have e := finsuppEqInr (p := p) v Q
    rw [h v hvAux, Finset.sum_eq_single v, (finsupp18 v v).1 rfl, one_mul] at e
    · exact e.symm
    · intro u _ hu
      by_cases hlt:u.1.1 ≠ v.1.1 ∨ u.1.2 < v.1.2
      · rw [(finsupp18 v u).2.1 hlt, zero_mul]
      · push Not at hlt
        have hul:u.1.1 = l := hlt.1.trans hvAux
        have hlev:v.1.2 < u.1.2 := lt_of_le_of_ne hlt.2 fun e' => hu (DepVec.uEqV2 hlt.1 e'.symm)
        have hu2:u.1.2 < dep l := hul ▸ u.2
        rw [ih (dep l-u.1.2) (by omega) u hul rfl, mul_zero]
    · simp
end APF.PPM.WCP
end
end

/- P.M90144 -/
section
noncomputable section
namespace APF.PPM.WCP.XNeZeroWt
open MvPolynomial
open scoped Polynomial
variable {p:ℕ} [Fact p.Prime] {K:Type} [Field K] [CharP K p] {m:ℕ}
variable {k:Type} [Field k] [Algebra K k] {β:Type} {B':β → Matrix (Fin 2) (Fin 2) (WittVector p K)}
  {μ₁ μ₂ T:ℕ}
/-- 用权重定义wt -/
def wt (p:ℕ) {ι:Type} {dep:ι → ℕ} (I:ProjH dep):ℕ := Finsupp.weight (fun v:inrE dep => p^v.1.2) I
end APF.PPM.WCP.XNeZeroWt
end
end

/- P.M14023 -/
section
noncomputable section
namespace APF.PPM.WittGeo.InvEqUEq
open MvPolynomial
variable {p:ℕ} [Fact p.Prime] {ι:Type} {dep:ι → ℕ} {K:Type} [Field K]
  {V V':Type} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
/-- 由WCP.ev构造valStrictBd -/
abbrev valStrictBd (ξ:WCP.Pt p ι K) (I:WCP.ProjH dep):K := WCP.ev K dep ξ (monomial I 1)
/-- 用数乘定义polyMvP3 -/
def polyMvP3 (ξ:WCP.Pt p ι K):(WCP.ProjH dep →₀ V) →ₗ[K] V := Finsupp.lsum K fun I => valStrictBd ξ I • LinearMap.id
omit [Fact p.Prime] in
/-- 按定义，将polyMvP3化为数乘 -/
theorem sum123 (ξ:WCP.Pt p ι K) (x:WCP.ProjH dep →₀ V):polyMvP3 ξ x = x.sum fun I v => valStrictBd ξ I • v := rfl
omit [Fact p.Prime] in
/-- 将polyMvP3化为数乘 -/
theorem finsupp33 (ξ:WCP.Pt p ι K) (I:WCP.ProjH dep) (v:V):polyMvP3 ξ (Finsupp.single I v) = valStrictBd ξ I • v := by
  rw [sum123]
  exact Finsupp.sum_single_index (smul_zero _)
omit [Fact p.Prime] in
/-- 将polyMvP3展开为有限和 -/
theorem finsuppEqSum13 (ξ:WCP.Pt p ι K) (s:Finset (WCP.ProjH dep)) (f:WCP.ProjH dep → V) (h: ∀ I, f I ≠ 0 → I ∈ s) :
    polyMvP3 ξ (Finsupp.onFinset s f h) = ∑ I ∈ s, valStrictBd ξ I • f I := by
  rw [sum123, Finsupp.onFinset_sum _ fun _ => smul_zero _]
omit [Fact p.Prime] in
/-- 化简证φ与polyMvP3换序 -/
theorem finsupp28 (φ:V →ₗ[K] V') (ξ:WCP.Pt p ι K) (x:WCP.ProjH dep →₀ V) :
    φ (polyMvP3 ξ x) = polyMvP3 ξ (Finsupp.mapRange φ (map_zero φ) x) := by
  rw [sum123, sum123, Finsupp.sum_mapRange_index fun _ => smul_zero _, map_finsuppSum]
  simp only [map_smul]
omit [Fact p.Prime] in
/-- 化简得φ (polyMvP3 ξ x)∈N -/
theorem nMem3 {N:Submodule K V} (φ:V' →ₗ[K] V) {x:WCP.ProjH dep →₀ V'} (h: ∀ I, φ (x I) ∈ N)
    (ξ:WCP.Pt p ι K):φ (polyMvP3 ξ x) ∈ N := by
  rw [sum123, map_finsuppSum]
  exact N.sum_mem fun I _ => by simpa only [map_smul] using N.smul_mem _ (h I)
/-- 按定义，将polyMvP3值化为x 0 -/
theorem sumFinsuppEq (x:WCP.ProjH dep →₀ V):polyMvP3 (0:WCP.Pt p ι K) x = x 0 := by
  classical
  rw [sum123, Finsupp.sum_eq_single 0]
  · rw [valStrictBd, WCP.depEqConstCoeff, constantCoeff_monomial, ite_eq_left rfl, one_smul]
  · intro I _ hI
    rw [valStrictBd, WCP.depEqConstCoeff, constantCoeff_monomial, ite_eq_right hI, zero_smul]
  · intro _
    exact smul_zero _
/-- 按支撑构造有限支撑函数 -/
def smA (Q:WCP.psIdl K dep) (v:V):WCP.ProjH dep →₀ V :=
  Finsupp.onFinset Q.support (fun I => Q.coeff I • v) fun _ h => mem_support_iff.2 (left_ne_zero_of_smul h)
/-- 按定义得smA Q v I=Q.coeff I•v -/
theorem coeff20 (Q:WCP.psIdl K dep) (v:V) (I:WCP.ProjH dep):smA Q v I = Q.coeff I • v := rfl
omit [Fact p.Prime] in
/-- 逐项，将polyMvP3化为数乘 -/
theorem dep81 (ξ:WCP.Pt p ι K) (Q:WCP.psIdl K dep) (v:V):polyMvP3 ξ (smA Q v) = WCP.ev K dep ξ Q • v := by
  rw [smA, finsuppEqSum13]
  conv_rhs => rw [Q.as_sum, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [smul_smul, mul_comm, ← smul_eq_mul (Q.coeff I), ← map_smul, smul_monomial, smul_eq_mul, mul_one]
/-- 按支撑构造有限支撑函数 -/
def shift (p:ℕ) [Fact p.Prime] (a:WCP.ProjH dep) (Q:WCP.psIdl K dep) (v:V):WCP.ProjH dep →₀ WCP.ProjH dep →₀ V :=
  Finsupp.onFinset (WCP.isRelBind p dep K Q).support (fun J => smA (monomial a 1*WCP.D p K J Q) v) fun J h =>
    mem_support_iff.2 fun h0 => h (by ext I; simp [coeff20, WCP.pderiv2, h0])
/-- 按定义，将shift化为数乘 -/
theorem shiftEqMonomial (a J I:WCP.ProjH dep) (Q:WCP.psIdl K dep) (v:V) :
    shift p a Q v J I = (monomial a 1*WCP.D p K J Q).coeff I • v := rfl
/-- 逐项，将polyMvP3化为数乘 -/
theorem shiftEqDep (ξ ε:WCP.Pt p ι K) (a:WCP.ProjH dep) (Q:WCP.psIdl K dep) (v:V) :
    polyMvP3 ξ (polyMvP3 ε (shift p a Q v)) = (valStrictBd ξ a*WCP.ev K dep (ξ+ε) Q) • v := by
  rw [shift, finsuppEqSum13, map_sum, WCP.eval10 ξ ε Q subset_rfl, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_smul, dep81, smul_smul, map_mul]
  congr 1
  ring
omit [Fact p.Prime] in
/-- 逐点证domDeg保持加法 -/
theorem add15 [DecidableEq ι] (a b:WCP.ProjH dep):WCP.domDeg p (a+b) = WCP.domDeg p a+WCP.domDeg p b :=
  funext fun _ => map_add _ _ _
/-- 改写证domDeg保持加法 -/
theorem add200 [DecidableEq ι] {a b J I:WCP.ProjH dep} {v:V} (h:shift p a (monomial b (1:K)) v J I ≠ 0) :
    WCP.domDeg p a+WCP.domDeg p b = WCP.domDeg p I+WCP.domDeg p J := by
  have h1:I ∈ (monomial a (1:K)*WCP.D p K J (monomial b 1)).support :=
    mem_support_iff.2 (left_ne_zero_of_smul h)
  obtain ⟨a', ha', I', hI', rfl⟩ := Finset.mem_add.1 (support_mul _ _ h1)
  obtain ⟨b', hb', e⟩ := WCP.add12 hI'
  rw [Finset.mem_singleton.1 (support_monomial_subset ha'), add15, add_assoc, ← e,
    Finset.mem_singleton.1 (support_monomial_subset hb')]
variable [Infinite K]
omit [Fact p.Prime] in
/-- 逐点得Q=0 -/
private theorem qEqZero13 {Q:WCP.psIdl K dep} (h: ∀ ξ:WCP.Pt p ι K, WCP.ev K dep ξ Q = 0):Q = 0 := by
  refine MvPolynomial.funext fun x => ?_
  let ξ:WCP.Pt p ι K := fun l => WittVector.mk p fun j => if h:j < dep l then x ⟨(l, j), h⟩ else 0
  have hξ:WCP.ev K dep ξ = aeval x := by
    refine algHom_ext fun v => ?_
    rw [WCP.depEqCoeff, aeval_X]
    simp only [ξ, v.2, dite_true]
    rfl
  have := h ξ
  rw [hξ] at this
  rw [map_zero]
  exact this
omit [Fact p.Prime] in
/-- 逐项得φ (x I)=0 -/
theorem coeffEqZero2 (φ:V →ₗ[K] V') {x:WCP.ProjH dep →₀ V} (h: ∀ ξ:WCP.Pt p ι K, φ (polyMvP3 ξ x) = 0)
    (I:WCP.ProjH dep):φ (x I) = 0 := by
  classical
  rw [← Module.forall_dual_apply_eq_zero_iff K]
  intro ℓ
  have h0:(∑ L ∈ x.support, monomial L (ℓ (φ (x L))):WCP.psIdl K dep) = 0 := by
    refine qEqZero13 (p := p) fun ξ => ?_
    rw [← map_zero ℓ, ← h ξ, sum123, Finsupp.sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
  have h1 := congrArg (fun Q:WCP.psIdl K dep => Q.coeff I) h0
  simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
  split_ifs at h1 with hI
  · exact h1
  · rw [Finsupp.notMem_support_iff.1 hI, map_zero, map_zero]
omit [Fact p.Prime] in
/-- 维特几何中有φ (x I)∈N -/
theorem rangeNonneg {N:Submodule K V} (φ:V' →ₗ[K] V) {x:WCP.ProjH dep →₀ V'}
    (h: ∀ ξ:WCP.Pt p ι K, φ (polyMvP3 ξ x) ∈ N) (I:WCP.ProjH dep):φ (x I) ∈ N :=
  (Submodule.Quotient.mk_eq_zero N).1 <|
    coeffEqZero2 (N.mkQ ∘ₗ φ) (fun ξ => (Submodule.Quotient.mk_eq_zero N).2 (h ξ)) I
omit [Fact p.Prime] in
/-- 逐点得x=y -/
theorem xEqY29 {x y:WCP.ProjH dep →₀ V} (h: ∀ ξ:WCP.Pt p ι K, polyMvP3 ξ x = polyMvP3 ξ y):x = y := by
  refine sub_eq_zero.1 (Finsupp.ext fun I => ?_)
  exact coeffEqZero2 (p := p) (LinearMap.id (R := K)) (x := x-y)
    (fun ξ => by rw [map_sub, h, sub_self, map_zero]) I
end APF.PPM.WittGeo.InvEqUEq
end
end
