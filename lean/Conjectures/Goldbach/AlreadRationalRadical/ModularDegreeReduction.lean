import Conjectures.Goldbach.AlreadRationalRadical.TranslationMassBounds
import Conjectures.Goldbach.AlreadRationalRadical.RadicalPolynomialLifts
import Conjectures.Goldbach.AlreadRationalRadical.WidthAndDensityBounds

/-! 在素数大于指定次数界时，将整数多项式的约束传递到模素数的分层坐标。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M46574 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.IntegerRed
open APF APF.PPM.WCP MvPolynomial
variable {ι κ φ:Type} {n s k:ℕ}
section
variable {p:ℕ} [Fact p.Prime] {K:Type} [Field K] {m:ℕ} {τ:ι → ℝ}
omit [Fact (Nat.Prime p)] in
/-- 比较smDep在x和y处 -/
private theorem depBd {L:Type} {dep:L → ℕ} {ω:L → ℝ} {x y:ℝ} (h:x ≤ y) :
    smDep p dep K ω x ≤ smDep p dep K ω y :=
  fun _ hQ => depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
omit [Fact p.Prime] in
/-- 改写得ψ B∈Z -/
private theorem zMem24 {L A:Type} [CommRing A] [Algebra K A]
    (ψ:MvPolynomial L K →ₐ[K] A) {Z:Submodule K A} {B:MvPolynomial L K}
    (h: ∀ a ∈ B.support, ψ (monomial a 1) ∈ Z):ψ B ∈ Z := by
  rw [B.as_sum, map_sum]
  refine Z.sum_mem fun a ha => ?_
  rw [← mul_one (B.coeff a), ← smul_eq_mul, ← smul_monomial, map_smul]
  exact Z.smul_mem _ (h a ha)
/-- 清分母，把积化为幂 -/
private theorem pow602 {L:Type} (v:inrE fun _:L => m+1) :
    natBd p v*(p:ℝ)^m = (p:ℝ)^v.1.2 := by
  have hp:(p:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out:p.Prime).ne_zero
  rw [natBd]
  field_simp
  ring
/-- 将natBd化为商 -/
private theorem pow1147 {L:Type} (v:inrE fun _:L => m+1) :
    natBd p v = (p:ℝ)^v.1.2/(p:ℝ)^m :=
  eq_div_of_mul_eq (pow_pos (Nat.cast_pos.2 (Fact.out:p.Prime).pos) m).ne' (pow602 v)
omit [Fact p.Prime] in
/-- 将idlEqP值化为c*idlEqP p 1 a -/
private theorem mul103 {L:Type} {dep:L → ℕ} (c:ℝ) (a:ProjH dep) :
    idlEqP p (fun _ => c) a = c*idlEqP p 1 a := by
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring
/-- 对a归纳，将积写作prodA值 -/
private theorem lexEqProd2 (a:ProjH fun _:ExpCarrier3 ι φ s => m+1) :
    idlEqP p (lexA (m+1) k τ) a*(p:ℝ)^m = prodA p (m+1) k τ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [idlEqP, prodA]
  | add a b ha hb => rw [mLeAdd, add_mul, ha, hb, prodA, prodA,
      prodA, map_add, Nat.cast_add]
  | single v c =>
    have e:lexA (m+1) k τ v.1.1 = inlInr45 (m+1) k τ v.1.1 := by
      rcases v.1.1 with l | l | l <;> simp [lexA, inlInr45]
    rw [SigDep.finsuppEqMul, prodA, Finsupp.weight_single, mul_assoc, mul_assoc,
      pow602, e, smul_eq_mul]
    push_cast
    rfl
/-- 改写证属于addMvP2的判据 -/
private theorem addIffDep {N:ℕ} {F:psIdl K fun _:ExpCarrier3 ι φ s => m+1} :
    F ∈ addMvP2 p K (m+1) k τ N ↔ F ∈ smDep p _ K (lexA (m+1) k τ) (N/(p:ℝ)^m) := by
  have hp:(0:ℝ) < (p:ℝ)^m := pow_pos (Nat.cast_pos.2 (Fact.out:p.Prime).pos) m
  refine forall₂_congr fun a _ => ?_
  change prodA p (m+1) k τ a ≤ N ↔ idlEqP p _ a ≤ _
  rw [le_div_iff₀ hp, lexEqProd2, Nat.cast_le]
omit [Fact p.Prime] in
/-- 分类证mvPPoly5属于addMvP2 -/
private theorem succPosMemAdd2 {N:ℕ} {T:psIdl K fun _:ExpCarrier3 ι φ s => m+1}
    (h:T ∈ sm237 p K (m+1) k τ N) :
    mvPPoly5 K (m+1) m.succ_pos T ∈ addMvP2 p K (m+1) k τ N := by
  classical
  have key := (WVD.mvP14 K fun v:inrE (fun _:ExpCarrier3 ι φ s => m+1) =>
      ((inlInr45 (m+1) k τ v.1.1*p^v.1.2:ℕ):ℤ)).mvPEqMap2 (WVD.mvPMem _)
    (fun v => ((inlInr45 (m+1) k τ v.1.1*p^v.1.2:ℕ):ℤ))
    (fun v => mvPPoly5 K (m+1) m.succ_pos (X v)) N T (fun v _ => by
      rw [mvPPoly5, aeval_X]
      split_ifs
      · exact WVD.monotoneMvP _ (Int.natCast_nonneg _) (WVD.MulSubgroups.one _)
      · exact WVD.mvPMem2 _ v)
    fun a ha => by rw [WVD.finsupp2]; exact congrArg _ (h ha)
  intro a ha
  have e:aeval (fun v => mvPPoly5 K (m+1) m.succ_pos (X v)) T =
      mvPPoly5 K (m+1) m.succ_pos T :=
    DFunLike.congr_fun (algHom_ext fun v => aeval_X _ v) T
  have := WVD.mvPIffSupp.1 (e ▸ key) a ha
  rw [WVD.finsupp2] at this
  exact Int.ofNat_le.1 this
/-- 推出explBds20 n k τ l≤(n+1)*k^2 -/
private theorem powBoundInProof_445P194 (n k:ℕ) (τ:ι → ℝ) (l:ι) (h:τ l ≤ 1/4) :
    explBds20 n k τ l ≤ (n+1)*k^2 := by
  rw [explBds20, Nat.ceil_le, explBds26]
  push_cast
  nlinarith [show (0:ℝ) ≤ ((n:ℝ)+1)*(k:ℝ)^2 by positivity]
/-- 推出suppSup4 w U≤U.totalDegree*B -/
private theorem totalDegreeBound_14P194 {L:Type} (w:L → ℕ) (U:MvPolynomial L ℤ) (B:ℕ)
    (hw: ∀ l, w l ≤ B):suppSup4 w U ≤ U.totalDegree*B := by
  refine Finset.sup_le fun a ha => ?_
  calc Finsupp.weight w a = ∑ l ∈ a.support, a l*w l := by
        simp [Finsupp.weight_apply, Finsupp.sum]
    _ ≤ ∑ l ∈ a.support, a l*B := Finset.sum_le_sum fun l _ => Nat.mul_le_mul_left _ (hw l)
    _ = (∑ l ∈ a.support, a l)*B := (Finset.sum_mul ..).symm
    _ ≤ U.totalDegree*B := Nat.mul_le_mul_right _ (le_totalDegree ha)
/-- 按左右分支定义elim82 -/
private def elim82 (κ:Type):κ ⊕ κ → ℝ := Sum.elim (fun _ => 0) fun _ => 1
/-- 用积定义evalInl10 -/
private def evalInl10 (p:ℕ) [Fact p.Prime] (K:Type) [Field K] (m:ℕ) (κ:Type) :
    Pt p κ (psIdl K fun _:κ ⊕ κ => m+1) :=
  fun i => aevalId p _ K (.inl i)*aevalId p _ K (.inr i)
/-- 逐项证inrE加权齐次 -/
private theorem isWtGtCoeff (ω:κ ⊕ κ → ℝ) (i:κ) {j:ℕ}
    (hj:j < m+1) :
    IsWeightedHomogeneous (fun v:inrE (fun _:κ ⊕ κ => m+1) => ω v.1.1*natBd p v)
      ((evalInl10 p K m κ i).coeff j)
      ((ω (.inl i)+ω (.inr i))*((p:ℝ)^j/(p:ℝ)^m)) := by
  classical
  have hf: ∀ (b:Fin 2) (t:ℕ) (ht:t < m+1),
      Function.uncurry ![(aevalId p (fun _:κ ⊕ κ => m+1) K (.inl i)).coeff,
        (aevalId p (fun _:κ ⊕ κ => m+1) K (.inr i)).coeff] (b, t) =
        X (⟨(![Sum.inl i, Sum.inr i] b, t), ht⟩:inrE fun _:κ ⊕ κ => m+1) := by
    intro b t ht
    fin_cases b <;> simp [aevalId, Nat.lt_succ_iff.1 ht] <;> rfl
  rw [evalInl10, WittVector.mul_coeff, WittVector.peval, aeval_def, eval₂_eq]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  have hw := fun b => ExpBd.valEqZero715 p j hd b
  have hle: ∀ x ∈ d.support, x.2 ≤ j := fun x hx =>
    not_lt.1 fun h => Finsupp.mem_support_iff.1 hx ((hw x.1).2 x.2 h)
  have hsum: ∀ b:Fin 2, ∑ t ∈ Finset.range (j+1),
      d (b, t) • (ω (![Sum.inl i, Sum.inr i] b)*((p:ℝ)^t/(p:ℝ)^m)) =
        ω (![Sum.inl i, Sum.inr i] b)*((p:ℝ)^j/(p:ℝ)^m) := fun b => by
    have h := congrArg (Nat.cast:ℕ → ℝ) (hw b).1
    push_cast at h
    rw [← h, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [nsmul_eq_mul]; ring
  have key: ∑ x ∈ d.support,
      d x • (ω (![Sum.inl i, Sum.inr i] x.1)*((p:ℝ)^x.2/(p:ℝ)^m)) =
        (ω (.inl i)+ω (.inr i))*((p:ℝ)^j/(p:ℝ)^m) := by
    rw [Finset.sum_subset (s₂ := Finset.univ ×ˢ Finset.range (j+1))
      (fun x hx => Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2
        (Nat.lt_succ_of_le (hle x hx))⟩)
      (fun x _ hx => by rw [Finsupp.notMem_support_iff.1 hx, zero_smul]),
      Finset.sum_product, Fin.sum_univ_two, hsum, hsum]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h := (isWeightedHomogeneous_C (fun v:inrE (fun _:κ ⊕ κ => m+1) => ω v.1.1*natBd p v)
    (((WittVector.wittMul p j).coeff d:ℤ):K)).mul
      (IsWeightedHomogeneous.prod d.support (fun x => Function.uncurry
        ![(aevalId p (fun _:κ ⊕ κ => m+1) K (.inl i)).coeff,
          (aevalId p (fun _:κ ⊕ κ => m+1) K (.inr i)).coeff] x^d x)
        (fun x => d x • (ω (![Sum.inl i, Sum.inr i] x.1)*((p:ℝ)^x.2/(p:ℝ)^m)))
        fun x hx => by
        obtain ⟨b, t⟩ := x
        rw [hf b t ((hle _ hx).trans_lt hj)]
        have := (isWeightedHomogeneous_X K (fun v:inrE (fun _:κ ⊕ κ => m+1) =>
          ω v.1.1*natBd p v) ⟨(![Sum.inl i, Sum.inr i] b, t), (hle _ hx).trans_lt hj⟩).pow (d (b, t))
        convert this using 2
        · rfl
        · exact congrArg (HMul.hMul _) (pow1147 (p := p) (⟨(![Sum.inl i, Sum.inr i] b, t),
            (hle _ hx).trans_lt hj⟩:inrE fun _:κ ⊕ κ => m+1)).symm)
  rw [zero_add, key, map_intCast] at h
  rwa [eq_intCast]
/-- 化简证inrE加权齐次 -/
private theorem isWtGtMonomial2 (ω:κ ⊕ κ → ℝ)
    (a:ProjH fun _:κ => m+1) :
    IsWeightedHomogeneous (fun v:inrE (fun _:κ ⊕ κ => m+1) => ω v.1.1*natBd p v)
      (ev K _ (evalInl10 p K m κ) (monomial a 1))
      (idlEqP p (fun i => ω (.inl i)+ω (.inr i)) a) := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod, map_prod]
  simp only [map_pow, depEqCoeff]
  convert IsWeightedHomogeneous.prod a.support _ _ fun v _ =>
    (isWtGtCoeff (K := K) ω v.1.1 v.2).pow (a v) using 1
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, pow1147]
/-- 归纳证使维特映射与积相等 -/
private theorem elimEqPos {b:Pt p κ (psIdl K fun _:ExpCarrier3 ι φ s => m+1)}
    {r:Pt p (ExpCarrier4 κ φ s) (psIdl K fun _:ExpCarrier3 ι φ s => m+1)} {e:κ → ℕ} {c:ℕ}
    (he: ∀ i, e i ≤ c)
    (hb: ∀ i, ∀ j < m+1, (b i).coeff j ∈ addMvP2 p K (m+1) k τ (m*p^j) ⊓
      restrictSupport K {a:ProjH (fun _:ExpCarrier3 ι φ s => m+1) |
        ∀ v, a v ≠ 0 → v.1.1 = inrInl7 ∧ 0 < v.1.2})
    (hr: ∀ i, ∀ j < m+1, (r (.inl i)).coeff j ∈ sm237 p K (m+1) k τ (e i*p^j))
    (a:ProjH fun _:κ ⊕ κ => m+1) :
    ∃ (N:ℕ) (β:psIdl K fun _:ExpCarrier3 ι φ s => m+1)
      (a':ProjH fun _:ExpCarrier4 κ φ s => m+1),
      ev K _ (Sum.elim b fun i =>
          WittVector.map (mvPPoly5 K (m+1) m.succ_pos).toRingHom (r (.inl i)))
          (monomial a 1) =
        mvPPoly5 K (m+1) m.succ_pos (ev K _ r (monomial a' 1))*β ∧
      ev K _ r (monomial a' 1) ∈ sm237 p K (m+1) k τ N ∧
      idlEqP p 1 a' = idlEqP p (elim82 κ) a ∧ (N:ℝ) ≤ c*idlEqP p 1 a*(p:ℝ)^m ∧
      β ∈ smDep p _ K (lexA (m+1) k τ) (m*idlEqP p 1 a) ∧
      β ∈ smDep p _ K 1 (m*idlEqP p 1 a) := by
  have hp:(0:ℝ) < (p:ℝ)^m := pow_pos (Nat.cast_pos.2 (Fact.out:p.Prime).pos) m
  have one: ∀ (ω:ExpCarrier3 ι φ s → ℝ) {x:ℝ}, 0 ≤ x →
      (1:psIdl K fun _:ExpCarrier3 ι φ s => m+1) ∈ smDep p _ K ω x := fun ω x hx => by
    have h := powDep (Q := (0:psIdl K fun _:ExpCarrier3 ι φ s => m+1)) (γ := x) (p := p)
      (ω := ω) (Submodule.zero_mem _) 0
    rw [pow_zero, Nat.cast_zero, zero_mul] at h
    exact depBd hx h
  have one':ev K (fun _:ExpCarrier4 κ φ s => m+1) r (monomial 0 1) ∈
      sm237 p K (m+1) k τ 0 := fun x hx => by
    classical
    rw [monomial_zero', C_1, map_one] at hx
    rw [Finset.mem_singleton.1 (support_monomial_subset (s := 0) (a := (1:K)) hx)]
    exact map_zero (Finsupp.weight _)
  have hm:a ∈ AddSubmonoid.closure
      (Set.range fun v => (Finsupp.single v 1:ProjH fun _:κ ⊕ κ => m+1)) := by
    induction a using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | single v c =>
      rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single]
      exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self v)) c
  induction hm using AddSubmonoid.closure_induction with
  | zero => exact ⟨0, 1, 0, by simp, one', by simp [idlEqP], by simp [idlEqP], one _ (by simp [idlEqP]),
      one _ (by simp [idlEqP])⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, β, a', e1, e2, e3A, e4, e5, e6⟩ := hx
    obtain ⟨N', β', a'', f1, f2, f3A, f4, f5, pair2⟩ := hy
    have sp: ∀ {σ:Type} (u v:σ →₀ ℕ),
        (monomial (u+v) 1:MvPolynomial σ K) = monomial u 1*monomial v 1 :=
      fun u v => by rw [monomial_mul_monomial, one_mul]
    refine ⟨N+N', β*β', a'+a'', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sp, sp, map_mul, map_mul, map_mul, e1, f1]
      ring
    · rw [sp, map_mul]
      intro z hz
      obtain ⟨u, hu, v, hvAux, rfl⟩ := suppEqAdd hz
      exact (map_add _ u v).trans (congrArg₂ (· + ·) (e2 hu) (f2 hvAux))
    · rw [mLeAdd, mLeAdd, e3A, f3A]
    · rw [mLeAdd, Nat.cast_add]
      linarith
    · rw [mLeAdd, mul_add]
      exact mulDep e5 f5
    · rw [mLeAdd, mul_add]
      exact mulDep e6 pair2
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    have hd := pow602 (p := p) v
    have h0 := (valPos16 (p := p) v).le
    simp only [SigDep.finsuppEqMul v, Nat.cast_one, one_mul, Pi.one_apply]
    rw [show (monomial (Finsupp.single v 1) 1:psIdl K fun _:κ ⊕ κ => m+1) = X v from rfl, depEqCoeff]
    generalize hvAux:natBd p v = d at hd h0
    obtain ⟨⟨i | i, j⟩, hj⟩ := v
    · have h1 := addIffDep.1 (hb i j hj).1
      rw [Nat.cast_mul, Nat.cast_pow, ← hd, ← mul_assoc, mul_div_cancel_right₀ _ hp.ne'] at h1
      refine ⟨0, (b i).coeff j, 0, by simp, one', by simp [idlEqP, elim82],
        by rw [Nat.cast_zero]; positivity, h1,
        depIffSupp.2 fun z hz => le_trans (le_of_eq ?_) (depIffSupp.1 h1 z hz)⟩
      simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [((hb i j hj).2 hz w (Finsupp.mem_support_iff.1 hw)).1]
      rfl
    · obtain ⟨w, hw⟩: ∃ w:inrE fun _:ExpCarrier4 κ φ s => m+1, w.1 = (.inl i, j) :=
        ⟨⟨(.inl i, j), hj⟩, rfl⟩
      have vAddRingChar:ev K (fun _:ExpCarrier4 κ φ s => m+1) r (monomial (Finsupp.single w 1) 1) =
          (r (.inl i)).coeff j := by
        rw [show (monomial (Finsupp.single w 1) 1:psIdl K fun _:ExpCarrier4 κ φ s => m+1) =
          X w from rfl, depEqCoeff, hw]
      refine ⟨e i*p^j, 1, Finsupp.single w 1, by rw [vAddRingChar, mul_one]; rfl, vAddRingChar ▸ hr i j hj, ?_, ?_,
        one _ (by positivity), one _ (by positivity)⟩
      · rw [SigDep.finsuppEqMul, ← hvAux]
        simp [elim82, natBd, hw]
      · rw [mul_assoc, hd, Nat.cast_mul, Nat.cast_pow]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (he i)) (by positivity)
end
/-- 验证积满足mvP50 -/
theorem mvP563 (hn:0 < n) (hnk:n ≤ k) {τ:ι → ℝ} (ρ:κ → MvPolynomial ι ℤ)
    (u:ℕ → φ → MvPolynomial ι ℤ) (p:ℕ) [Fact p.Prime] (hτ: ∀ l, 0 ≤ τ l ∧ τ l ≤ 1/4)
    (hρ: ∀ i, (ρ i).totalDegree ≤ k) {c:psIdl (ResGeo.PFC p) fun _:ι => n}
    (hc:c ∈ Arithmetic.sm15 p (ResGeo.PFC p) n k (sf51 p n ρ)) {A:psIdl
      (ResGeo.PFC p) fun _:ι => n}
    (hA:A ∈ smDep p _ (ResGeo.PFC p) 1 k) :
    mvP50 (s := s) (φ := φ) p (ResGeo.PFC p) n k τ (c*A) ∈
        smDep p _ (ResGeo.PFC p) (lexA n k τ) (expBd44 n k) ∧
      suppMonomial18 p (ResGeo.PFC p) n k hn τ (expBd44 n k)
          (mvP50 (s := s) p (ResGeo.PFC p) n k τ (c*A)) ∈
        Arithmetic.sm15 p (ResGeo.PFC p) n (explBds17 k) (sf35 (s := s) p n k τ ρ u) *
          smDep p _ (ResGeo.PFC p) 1 (2*(expBd44 n k:ℝ)) := by
  classical
  obtain ⟨B, hB, rfl⟩ := hc
  obtain ⟨m, rfl⟩: ∃ m, n = m+1 := ⟨n-1, by omega⟩
  have hk:1 ≤ k := by omega
  have hp:(0:ℝ) < (p:ℝ)^m := pow_pos (Nat.cast_pos.2 (Fact.out:p.Prime).pos) m
  have hκ := fun l => powBoundInProof_445P194 (m+1) k τ l (hτ l).2
  have hSmDepEqBy:A ∈ smDep p _ _ (fun l => (explBds20 (m+1) k τ l:ℝ))
      (((m+1+1)*k^2:ℕ)*k) := depIffSupp.2 fun a ha =>
    (suppLeSumLe (fun l => Nat.cast_le.2 (hκ l)) a).trans <| by
      rw [mul103]
      exact mul_le_mul_of_nonneg_left (depIffSupp.1 hA a ha) (Nat.cast_nonneg _)
  obtain ⟨dA, hHasLin⟩ := mvP324 (s := s) (φ := φ) k τ (hn := hn) (hd := hA) (he := hSmDepEqBy)
  have fac := elimEqPos (r := sf35 (s := s) p (m+1) k τ ρ u)
    (b := fun i => wittVec48 p _ (m+1) (suppSup4 (explBds20 (m+1) k τ) (ρ i)))
    (c := k*((m+1+1)*k^2))
    (fun i => (totalDegreeBound_14P194 _ (ρ i) _ hκ).trans (Nat.mul_le_mul_right _ (hρ i)))
    (fun i j hj => coeffSupp _ (m+1) k τ _ hj)
    (fun i j hj => inlCoeff3 (m+1) k τ ρ u i hj)
  have logBd:k*((m+1+1)*k^2)*(2*k)+(m+1+1)*k^2*k+3*((m+1)*k) ≤
      expBd44 (m+1) k := by
    have rkEqSm: ∀ a ≤ 5, (m+2)*k^a ≤ (m+2)*k^5 := fun a ha =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
    have h2 := rkEqSm 4 (by norm_num)
    have h3 := rkEqSm 3 (by norm_num)
    have h4 := rkEqSm 1 (by norm_num)
    rw [expBd44, explBds26]
    nlinarith
  have facBd:k ≤ explBds17 k := by
    have := Nat.le_self_pow (show 8 ≠ 0 by norm_num) k
    rw [explBds17]
    omega
  have hAdd346 := fun i j (hj:j < m+1) =>
    wittMvP6 (s := s) (φ := φ) (p := p) k τ ρ i hj
  have hAdd212 := fun i j (hj:j < m+1) =>
    sf96 (s := s) (p := p) k τ ρ hn u i hj
  generalize mvP50 (s := s) (φ := φ) p (ResGeo.PFC p) (m+1) k τ = Φ at dA hHasLin hAdd346 ⊢
  generalize hz:(Sum.elim (fun i => wittVec48 (ι := ι) (φ := φ) (s := s) p
    (ResGeo.PFC p) (m+1) (suppSup4 (explBds20 (m+1) k τ) (ρ i))) fun i =>
      WittVector.map (mvPPoly5 (ResGeo.PFC p) (m+1) m.succ_pos).toRingHom
        (sf35 (s := s) p (m+1) k τ ρ u (.inl i))) = z at fac
  have e:Φ.comp (ev (ResGeo.PFC p) (fun _:κ => m+1) (sf51 p (m+1) ρ)) =
      (ev (ResGeo.PFC p) _ z).comp (ev _ _ (evalInl10 p (ResGeo.PFC p) m κ)) := by
    refine AlgHom.ext fun Q => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, sfE, sfE]
    refine DFunLike.congr_fun (evalId5L fun i => ?_) Q
    have t := fun y => wittVecE2 (K := ResGeo.PFC p) (dep := fun _:κ ⊕ κ => m+1) z y
    have t1 := WVD.wittIffCoeff.2 fun j hj => hAdd346 i j (Nat.lt_succ_of_le hj)
    have t2:WittVector.truncate (m+1) (z (.inr i)) = WittVector.truncate (m+1)
        (aeval (inrInl34 p (ResGeo.PFC p) (m+1)) (eval19 (s := s)
          (explBds20 (m+1) k τ) (suppSup4 (explBds20 (m+1) k τ) (ρ i)) (ρ i))) :=
      WVD.wittIffCoeff.2 fun j hj => by rw [← hz]; exact hAdd212 i j (Nat.lt_succ_of_le hj)
    refine t1.trans ?_
    simp only [Pt.map, evalInl10] at t ⊢
    rw [map_mul, map_mul, map_mul, t, t, t2, ← hz]
    rfl
  obtain ⟨Z, hZImpl⟩: ∃ Z:Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p)
      fun _:ExpCarrier3 ι φ s => m+1), ∀ X, X ∈ Z ↔
      X*Φ A ∈ smDep p _ _ (lexA (m+1) k τ) (expBd44 (m+1) k) ∧
        suppMonomial18 p _ (m+1) k hn τ (expBd44 (m+1) k) (X*Φ A) ∈
          Arithmetic.sm15 p _ (m+1) (explBds17 k) (sf35 (s := s) p (m+1) k τ ρ u) *
            smDep p _ _ 1 (2*(expBd44 (m+1) k:ℝ)) :=
    ⟨(smDep p _ _ (lexA (m+1) k τ) (expBd44 (m+1) k) ⊓
      (Arithmetic.sm15 p _ (m+1) (explBds17 k) (sf35 (s := s) p (m+1) k τ ρ u) *
        smDep p _ _ 1 (2*(expBd44 (m+1) k:ℝ))).comap
      ({ toFun := suppMonomial18 p _ (m+1) k hn τ (expBd44 (m+1) k)
         map_add' := add228 _
         map_smul' := monomialSmulEq _ }:_ →ₗ[ResGeo.PFC p] _)).comap
        (LinearMap.mulRight _ (Φ A)),
      fun _ => Iff.rfl⟩
  rw [AlgHom.toLinearMap_apply, map_mul, ← hZImpl, ← AlgHom.comp_apply, e]
  refine zMem24 _ fun a ha => ?_
  rw [AlgHom.comp_apply]
  refine zMem24 _ fun b hb => ?_
  have lo:idlEqP p (elim82 κ) b = idlEqP p 1 a :=
    (isWtGtMonomial2 _ a (mem_support_iff.1 hb)).trans
      (by simp [elim82, mul103])
  have hi:idlEqP p 1 b = 2*idlEqP p 1 a :=
    (isWtGtMonomial2 1 a (mem_support_iff.1 hb)).trans
      (by rw [← mul103]; norm_num)
  have ha1Aux := depIffSupp3.1 hB.1 a ha
  have hak := depIffSupp.1 hB.2 a ha
  obtain ⟨N, β, a', e1, e2, e3A, e4, e5, e6⟩ := fac b
  have m0:(0:ℝ) ≤ m := Nat.cast_nonneg _
  have n1:(N:ℝ)/(p:ℝ)^m ≤ (k*((m+1+1)*k^2):ℕ)*(2*(k:ℝ)) := by
    rw [div_le_iff₀ hp]
    refine e4.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      hp.le)
    linarith
  have n0:0 ≤ (N:ℝ)/(p:ℝ)^m := by positivity
  have n2A:(m:ℝ)*idlEqP p 1 b ≤ m*(2*k) := mul_le_mul_of_nonneg_left (by linarith) m0
  have sc2 := (Nat.cast_le (α := ℝ)).2 logBd
  have q1A:(0:ℝ) ≤ (m+1+1)*k^2*k := by positivity
  have q2A:(0:ℝ) ≤ (m+1)*k := by positivity
  push_cast at n1 sc2 dA hHasLin
  obtain ⟨N', hN'⟩: ∃ N', p^m*expBd44 (m+1) k = N+N' :=
    Nat.exists_eq_add_of_le (by
      have:(N:ℝ) ≤ expBd44 (m+1) k*(p:ℝ)^m := (div_le_iff₀ hp).1 (by linarith)
      rw [mul_comm]
      exact_mod_cast this)
  have toNNRealSubm:(N':ℝ)/(p:ℝ)^m = expBd44 (m+1) k-N/(p:ℝ)^m := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hp.ne', add_comm, mul_comm]
    exact_mod_cast hN'.symm
  have w1A := succPosMemAdd2 e2
  have w2A:β*Φ A ∈ smDep p _ _ (lexA (m+1) k τ) (N'/(p:ℝ)^m) :=
    depBd (by linarith) (mulDep e5 dA)
  rw [hZImpl, e1, mul_assoc]
  refine ⟨depBd (by linarith) (mulDep (addIffDep.1 w1A) w2A), ?_⟩
  rw [suppMonomial18, Nat.add_sub_cancel, hN', addEqMul17 w1A (addIffDep.2 w2A),
    gE33 e2]
  refine Submodule.mul_mem_mul ⟨monomial a' 1, ⟨depIffSupp3.2 fun x hx => ?_, depIffSupp.2 fun x hx => ?_⟩,
    rfl⟩ (depBd ?_ (smDepMem7 (mulDep e6 hHasLin)))
  · rwa [Finset.mem_singleton.1 (support_monomial_subset hx), e3A, lo]
  · rw [Finset.mem_singleton.1 (support_monomial_subset hx), e3A, lo]
    exact hak.trans (by exact_mod_cast facBd)
  · rw [Nat.add_sub_cancel]
    linarith
end ExpBd.IntegerRed
end
end

/- P.M67371 -/
section
open scoped BigOperators
noncomputable section
namespace ExpBd.IntegerRed
open APF APF.PPM.WCP MvPolynomial
variable {ι κ φ:Type} {n s k:ℕ}
/-- 对a归纳证映射后权重不变 -/
private theorem finsupp6 {σ τ:Type} (g:σ → τ) (w:τ → ℕ) (a:σ →₀ ℕ) :
    Finsupp.weight w (Finsupp.mapDomain g a) = Finsupp.weight (fun v => w (g v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
  | single u k => rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]
/-- 逐项，将Finsupp.weight化为积 -/
private theorem finsupp45 {σ:Type} (c:ℕ) (w:σ → ℕ) (a:σ →₀ ℕ) :
    Finsupp.weight (fun v => c*w v) a = c*Finsupp.weight w a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring
/-- 将Finsupp.weight化为权重 -/
private theorem finsupp9 {σ τ:Type} (f:σ → τ) (e:σ → ℕ) (w:τ → ℕ) (a:σ →₀ ℕ) :
    Finsupp.weight w (FinsuppWt.up f e a) = Finsupp.weight (fun v => e v*w (f v)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single u k =>
    rw [FinsuppWt.finsupp26, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul,
      smul_eq_mul]
    ring
/-- 比较weight在w和w'处 -/
private theorem finsuppBd3 {σ:Type} {w w':σ → ℕ} (h: ∀ v, w v ≤ w' v) (a:σ →₀ ℕ) :
    Finsupp.weight w a ≤ Finsupp.weight w' a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (h v)
section grpOver
variable (p:ℕ) (hn:0 < n)
/-- 用幂定义dep126 -/
private abbrev dep126:(ExpCarrier3 ι φ s →₀ ℕ) →+ ProjH (fun _:ExpCarrier3 ι φ s => n) :=
  FinsuppWt.up (FinsuppWt.numEqOne (dep := fun _:ExpCarrier3 ι φ s => n) fun _ => hn)
    fun _ => p^(n-1)
/-- 将grpOver化为幂 -/
private theorem depE4 (K:Type) [Field K] (l:ExpCarrier3 ι φ s) :
    grpOver p (fun _:ExpCarrier3 ι φ s => n) K (X l) =
      X (FinsuppWt.numEqOne (dep := fun _:ExpCarrier3 ι φ s => n) (fun _ => hn) l)^p^(n-1) := by
  rw [grpOver, aeval_X]
  simp only [aevalId, WittVector.coeff_mk, hn, ↓reduceDIte]
  rfl
/-- 逐项，将grpOver展开为有限和 -/
private theorem castEqMonomial (K:Type) [Field K] {α:Type} (S:Finset α)
    (m:α → ExpCarrier3 ι φ s →₀ ℕ) (c:α → ℤ) :
    grpOver p (fun _:ExpCarrier3 ι φ s => n) K
            (map (Int.castRingHom K) (∑ a ∈ S, monomial (m a) (c a))) =
      ∑ a ∈ S, monomial (dep126 p hn (m a)) (Int.castRingHom K (c a)) := by
  simp only [map_sum, map_monomial]
  exact Finset.sum_congr rfl fun a _ => FinsuppWt.monomial2 (depE4 p hn K) _ _
/-- 将重标号展开为系数和 -/
private theorem renameInl (U:MvPolynomial ι ℤ) :
    rename (Sum.inl:ι → ExpCarrier3 ι φ s) U =
      ∑ a ∈ U.support, monomial (Finsupp.mapDomain Sum.inl a) (U.coeff a) := by
  conv_lhs => rw [U.as_sum]
  simp only [map_sum, rename_monomial]
/-- 逐点，将prodA化为积 -/
private theorem prodDep (τ:ι → ℝ) (a:ι →₀ ℕ) :
    prodA p n k τ (dep126 (s := s) (φ := φ) p hn (Finsupp.mapDomain Sum.inl a)) =
      p^(n-1)*Finsupp.weight (explBds20 n k τ) a := by
  rw [prodA, finsupp9, finsupp6, ← finsupp45]
  refine congrArg (fun w => Finsupp.weight w a) (funext fun v => ?_)
  simp only [FinsuppWt.numEqOne, pow_zero, mul_one]
  rfl
end grpOver
section homogenize
variable {p:ℕ} [Fact p.Prime] {K:Type} [Field K] (hn:0 < n) (τ:ι → ℝ)
omit [Fact p.Prime] in
/-- 将suppMonomial25化为单项式 -/
private theorem monomialIdentity_33P196 (N:ℕ) (m:ProjH (fun _:ExpCarrier3 ι φ s => n)) (c:K) :
    suppMonomial25 p K n k hn τ N (monomial m c) =
      monomial (m+Finsupp.single (inlInr27 n hn) (N-prodA p n k τ m)) c := by
  classical
  by_cases hc:c = 0
  · simp [suppMonomial25, hc]
  · simp [suppMonomial25, support_monomial, hc]
omit [Fact (Nat.Prime p)] in
/-- 将suppMonomial25展开为有限和 -/
private theorem sumIdentity_299P196 (N:ℕ) {α:Type} (S:Finset α)
    (F:α → psIdl K (fun _:ExpCarrier3 ι φ s => n)) :
    suppMonomial25 p K n k hn τ N (∑ a ∈ S, F a) = ∑ a ∈ S, suppMonomial25 p K n k hn τ N (F a) :=
  map_sum (AddMonoidHom.mk' _ (add228 (hn := hn) (τ := τ) N)) F S
/-- 归纳，将suppMonomial25化为幂 -/
private theorem pow991 {B:psIdl K (fun _:ExpCarrier3 ι φ s => n)} {E:ℕ}
    (hB:B ∈ smDep p _ K (lexA n k τ) E) (m:ℕ) :
    suppMonomial25 p K n k hn τ (p^(n-1)*(m*E)) (B^m) =
      suppMonomial25 p K n k hn τ (p^(n-1)*E) B^m := by
  induction m with
  | zero => rw [zero_mul, mul_zero, pow_zero, pow_zero, inlInrApply, pow_zero]
  | succ m ih =>
    have hMatBd2 := (smIffPow _ _).1
      (by simpa only [← Nat.cast_mul] using powDep hB m)
    rw [pow_succ, pow_succ, ← ih, ← addEqMul17 hMatBd2 ((smIffPow _ _).1 hB)]
    congr 1
    ring
variable (p)
/-- 逐项求suppMonomial25的值 -/
private theorem grpOver49 (U:MvPolynomial ι ℤ) :
    suppMonomial25 p (ResGeo.PFC p) n k hn τ (p^(n-1)*suppSup4 (explBds20 n k τ) U)
        (grpOver p _ (ResGeo.PFC p)
          (map (Int.castRingHom _) (rename (Sum.inl:ι → ExpCarrier3 ι φ s) U))) =
      grpOver p _ (ResGeo.PFC p) (map (Int.castRingHom _) (eval19 (s := s) (φ := φ)
        (explBds20 n k τ) (suppSup4 (explBds20 n k τ) U) U)) := by
  rw [renameInl, eval19, castEqMonomial p hn, castEqMonomial p hn, sumIdentity_299P196]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [monomialIdentity_33P196, prodDep, map_add, FinsuppWt.finsupp26,
    ← mul_tsub]
  rfl
include hn in
/-- 改写证grpOver属于addMvP2 -/
private theorem sfMem17 (U:MvPolynomial ι ℤ) :
    grpOver p _ (ResGeo.PFC p) (map (Int.castRingHom _) (rename (Sum.inl:ι → ExpCarrier3 ι φ s) U)) ∈
      addMvP2 p (ResGeo.PFC p) n k τ (p^(n-1)*suppSup4 (explBds20 n k τ) U) := by
  rw [renameInl, castEqMonomial p hn]
  refine Submodule.sum_mem _ fun a ha => (monomial_mem_restrictSupport _).2 (Or.inl ?_)
  change prodA p n k τ _ ≤ _
  rw [prodDep]
  exact Nat.mul_le_mul_left _ (Finset.le_sup (f := fun a => Finsupp.weight _ a) ha)
include hn in
/-- 转换数域证grpOver属于smDep -/
private theorem grpDep26 {d:ℕ} (V:MvPolynomial (ExpCarrier3 ι φ s) ℤ)
    (hV:V.totalDegree ≤ d) :
    grpOver p _ (ResGeo.PFC p) (map (Int.castRingHom _) V) ∈
      smDep p (fun _:ExpCarrier3 ι φ s => n) (ResGeo.PFC p) 1 d := by
  have h := castEqMonomial p hn (ResGeo.PFC p) V.support id V.coeff
  simp only [id, ← V.as_sum] at h
  rw [h]
  refine Submodule.sum_mem _ fun a ha => (monomial_mem_restrictSupport _).2 (Or.inl ?_)
  change idlEqP p 1 _ ≤ (d:ℝ)
  rw [FinsuppWt.depFinsupp (fun _ => hn)]
  have h1:Finsupp.weight (fun _ => (1:ℕ)) a ≤ d := by
    rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
    exact (le_totalDegree ha).trans hV
  exact_mod_cast h1
end homogenize
/-- 整数运算证G对和的封闭性 -/
private theorem addBd255 {c G U:ℕ} (hk:1 ≤ k) (hnk:n ≤ k) (hG:G ≤ k)
    (hc:c = (n+1)*k^2) (hU:U ≤ c*k) :
    G*U+c*k+n*k ≤ expBd44 n k ∧ G*k+2*G+n*k ≤ expBd44 n k := by
  have hE:expBd44 n k = 12*(c*k^3) := by rw [expBd44, explBds26, hc]; ring
  have hk2Aux:k ≤ k^2 := Nat.le_self_pow two_ne_zero k
  have hk3:k^2 ≤ k^3 := Nat.pow_le_pow_right hk (by norm_num)
  have hc2Aux:k^2 ≤ c := hc ▸ Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  have e1:G*U ≤ c*k^3 :=
    calc G*U ≤ k*(c*k) := Nat.mul_le_mul hG hU
      _ = c*k^2 := by ring
      _ ≤ c*k^3 := Nat.mul_le_mul_left _ hk3
  have e2:c*k ≤ c*k^3 := Nat.mul_le_mul_left _ (hk2Aux.trans hk3)
  have e3A:k^2 ≤ c*k^3 := hc2Aux.trans (Nat.le_mul_of_pos_right _ (pow_pos hk 3))
  have e4:n*k ≤ k^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hnk
  have e5:G*k ≤ k^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hG
  constructor <;> omega
/-- 验证积满足mvP50 -/
theorem mvP556 (hn:0 < n) (hnk:n ≤ k) {τ:ι → ℝ} (ρ:κ → MvPolynomial ι ℤ)
    {u:ℕ → φ → MvPolynomial ι ℤ} {g:ℕ → φ → ℕ} (p:ℕ) [Fact p.Prime]
    (hτ: ∀ l, 0 ≤ τ l ∧ τ l ≤ 1/4) {j:ℕ} (hj:j < s) (f:φ)
    (hu:(u j f).totalDegree ≤ k) (hg:g j f ≤ k) {A:psIdl (ResGeo.PFC p) fun _:ι => n}
    (hA:A ∈ smDep p _ (ResGeo.PFC p) 1 k) :
    mvP50 (s := s) (φ := φ) p (ResGeo.PFC p) n k τ (sf62 p n u g j f*A) ∈
        smDep p _ (ResGeo.PFC p) (lexA n k τ) (expBd44 n k) ∧
      suppMonomial18 p (ResGeo.PFC p) n k hn τ (expBd44 n k)
          (mvP50 (s := s) p (ResGeo.PFC p) n k τ (sf62 p n u g j f*A)) ∈
        (Submodule.span _ {sf72 (s := s) p n g j f} ⊔
            Arithmetic.sm15 p (ResGeo.PFC p) n (explBds17 k) (sf35 (s := s) p n k τ ρ
                u)) *
          smDep p _ (ResGeo.PFC p) 1 (2*(expBd44 n k:ℝ)) := by
  have hk:1 ≤ k := hn.trans_le hnk
  obtain ⟨c, hc⟩: ∃ c, c = (n+1)*k^2 := ⟨_, rfl⟩
  have hw: ∀ l, explBds20 n k τ l ≤ c := fun l => by
    rw [explBds20, Nat.ceil_le, hc, explBds26]
    push_cast
    nlinarith [(hτ l).2, (by positivity:(0:ℝ) ≤ ((n:ℝ)+1)*(k:ℝ)^2)]
  set w := explBds20 n k τ
  set U := suppSup4 w (u j f)
  set G := g j f
  have hU:U ≤ c*k := Finset.sup_le fun a ha => by
    have h1:Finsupp.weight (fun _:ι => (1:ℕ)) a ≤ k := by
      rw [← DFunLike.congr_fun Finsupp.degree_eq_weight_one a]
      exact (le_totalDegree ha).trans hu
    calc Finsupp.weight w a ≤ Finsupp.weight (fun _ => c*1) a :=
          finsuppBd3 (fun l => by rw [mul_one]; exact hw l) a
      _ = c*Finsupp.weight (fun _:ι => (1:ℕ)) a := finsupp45 c _ a
      _ ≤ c*k := Nat.mul_le_mul_left _ h1
  obtain ⟨hNumE, hCardEqBy_25⟩ := addBd255 hk hnk hg hc hU
  have hGU:G*U ≤ expBd44 n k := by omega
  have hMem_22:A ∈ smDep p _ (ResGeo.PFC p) (fun l => (w l:ℝ)) ((c:ℝ)*k) := by
    refine SuppWt.qMemDep2 (ω' := fun _ => (c:ℝ)) (fun l => by exact_mod_cast hw l)
      le_rfl (depIffSupp.2 fun a ha => ?_)
    rw [SuppWt.mul103]
    exact mul_le_mul_of_nonneg_left (depIffSupp.1 hA a ha) (Nat.cast_nonneg _)
  obtain ⟨hφA, hHdimLe⟩ := mvP324 (s := s) (φ := φ) k τ hn hA hMem_22
  set Φ := mvP50 (s := s) (φ := φ) p (ResGeo.PFC p) n k τ A
  set B := grpOver p _ (ResGeo.PFC p)
    (map (Int.castRingHom _) (rename (Sum.inl:ι → ExpCarrier3 ι φ s) (u j f)))
  have hφ:mvP50 (s := s) (φ := φ) p (ResGeo.PFC p) n k τ (sf62 p n u g j f*A) =
      B^G*Φ := by
    simp only [sf62, map_mul, map_pow, mvP468, B, Φ, G]
  have hLogBd49 := sfMem17 (s := s) (φ := φ) (k := k) p hn τ (u j f)
  have hB := (smIffPow _ _).2 hLogBd49
  have hAdd305:(G:ℝ)*U+c*k+n*k ≤ expBd44 n k := by exact_mod_cast hNumE
  have hk0Aux:(0:ℝ) ≤ k := k.cast_nonneg
  refine ⟨?_, ?_⟩
  · rw [hφ]
    refine SuppWt.qMemDep2 (fun _ => le_rfl) ?_ (mulDep (powDep hB G) hφA)
    linarith
  have hΦ:Φ ∈ smDep p _ (ResGeo.PFC p) (lexA n k τ)
      ((expBd44 n k-G*U:ℕ):ℝ) := by
    refine SuppWt.qMemDep2 (fun _ => le_rfl) ?_ hφA
    rw [Nat.cast_sub hGU]
    push_cast
    linarith
  have hbasisApply:B^G ∈ addMvP2 p (ResGeo.PFC p) n k τ (p^(n-1)*(G*U)) :=
    (smIffPow _ _).1 (by simpa only [← Nat.cast_mul] using powDep hB G)
  have hsplit := addEqMul17 (hn := hn) hbasisApply ((smIffPow _ _).1 hΦ)
  rw [← mul_add, Nat.add_sub_cancel' hGU] at hsplit
  rw [hφ, suppMonomial18, hsplit, pow991 hn τ hB, grpOver49 p hn τ]
  have hdivAux: ∀ m:ℕ, ((p^(n-1)*m:ℕ):ℝ)/(p:ℝ)^(n-1) = m := fun m => by
    rw [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _
      (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out:p.Prime).ne_zero))]
  have hH := smDepMem7 (k := k) (hn := hn) (τ := τ)
    (N := p^(n-1)*(expBd44 n k-G*U)) hHdimLe
  rw [hdivAux] at hH
  have hY := smDepMem7 (k := k) (hn := hn) (τ := τ) (N := p^(n-1)*U)
    (grpDep26 p hn (rename (Sum.inl:ι → ExpCarrier3 ι φ s) (u j f))
      ((totalDegree_rename_le _ _).trans hu))
  rw [hdivAux, grpOver49 p hn τ] at hY
  have hX: ∀ l:ExpCarrier3 ι φ s, grpOver p (fun _:ExpCarrier3 ι φ s => n) (ResGeo.PFC p) (X l) ∈
      smDep p (fun _:ExpCarrier3 ι φ s => n) (ResGeo.PFC p) 1 1 := fun l => by
    simpa using grpDep26 p hn (X l) (totalDegree_X l).le
  have hrel := sf85 (s := s) (k := k) hn hk τ ρ u p
    (Sum.inr ((⟨j, hj⟩, f), 0))
  rw [sf98 hn τ ρ u p] at hrel
  have hInr3:mvP147 n k τ ρ u (Sum.inr ((⟨j, hj⟩, f), (0:Fin 2))) =
      eval19 (s := s) (φ := φ) w U (u j f) -
        X (arFm6 ⟨j, hj⟩ f 0)*X (arFm6 ⟨j, hj⟩ f 1) := rfl
  rw [hInr3] at hrel
  simp only [map_sub, map_mul, map_X] at hrel
  have hOverBd:sf72 (s := s) p n g j f =
      grpOver p _ (ResGeo.PFC p) (X (arFm6 (φ := φ) (ι := ι) ⟨j, hj⟩ f 0))^G := by
    simp only [sf72, inrInl13, hj, ↓reduceDIte, map_X, G]
  rw [hOverBd]
  generalize grpOver p _ (ResGeo.PFC p) (map (Int.castRingHom _)
    (eval19 (s := s) (φ := φ) w U (u j f))) = Y at hY hrel ⊢
  generalize suppMonomial25 p (ResGeo.PFC p) n k hn τ (p^(n-1)*(expBd44 n k-G*U))
    Φ = H at hH ⊢
  have hvAux := hX (arFm6 ⟨j, hj⟩ f 0)
  have he := hX (arFm6 ⟨j, hj⟩ f 1)
  generalize grpOver p _ (ResGeo.PFC p) (X (arFm6 (φ := φ) (ι := ι) ⟨j, hj⟩ f 0)) = v
    at hvAux hrel ⊢
  generalize grpOver p _ (ResGeo.PFC p) (X (arFm6 (φ := φ) (ι := ι) ⟨j, hj⟩ f 1)) = e
    at he hrel ⊢
  set D:ℝ := k+U+2
  have hYEqMul:Y ∈ smDep p _ (ResGeo.PFC p) 1 D := SuppWt.qMemDep2 (fun _ => le_rfl)
    (by simp only [D]; linarith) hY
  have hSmEqLeRfl:v*e ∈ smDep p _ (ResGeo.PFC p) 1 D := SuppWt.qMemDep2 (fun _ => le_rfl)
    (by simp only [D]; linarith [(U.cast_nonneg:(0:ℝ) ≤ U)])
    (mulDep hvAux he)
  have hQ: ∑ i ∈ Finset.range G, Y^i*(v*e)^(G-1-i) ∈
      smDep p _ (ResGeo.PFC p) 1 (G*D) := by
    refine Submodule.sum_mem _ fun i hi => SuppWt.qMemDep2 (fun _ => le_rfl) ?_
      (mulDep (powDep hYEqMul i) (powDep hSmEqLeRfl _))
    have hi':i+(G-1-i) ≤ G := by have := Finset.mem_range.1 hi; omega
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi') (by positivity)
  have heq:Y^G*H = v^G*(e^G*H) +
      (Y-v*e)*((∑ i ∈ Finset.range G, Y^i*(v*e)^(G-1-i))*H) := by
    linear_combination (-H)*geom_sum₂_mul Y (v*e) G
  have hcs:((expBd44 n k-G*U:ℕ):ℝ) = expBd44 n k-(G:ℝ)*U := by
    rw [Nat.cast_sub hGU, Nat.cast_mul]
  have hAdd283:(G:ℝ)*k+2*G+n*k ≤ expBd44 n k := by exact_mod_cast hCardEqBy_25
  rw [hcs] at hH
  rw [heq]
  refine add_mem (Submodule.mul_mem_mul
      (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_)
    (Submodule.mul_mem_mul (Submodule.mem_sup_right hrel) ?_)
  · refine SuppWt.qMemDep2 (fun _ => le_rfl) ?_ (mulDep (powDep he _) hH)
    nlinarith [(G.cast_nonneg:(0:ℝ) ≤ G), (U.cast_nonneg:(0:ℝ) ≤ U)]
  · refine SuppWt.qMemDep2 (fun _ => le_rfl) ?_ (mulDep hQ hH)
    simp only [D]
    linarith
end ExpBd.IntegerRed
end
end

/- P.M39741 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.IntegerRed
open APF APF.PPM.WCP MvPolynomial
section Degrees
variable {p:ℕ} [Fact p.Prime] {K:Type} [Field K] {L:Type} {dep:L → ℕ}
/-- 推出P∈smDep p dep K ω (x*a+y*b) -/
private theorem pMemDep4 {ω ω₁ ω₂:L → ℝ} {x y a b:ℝ} (hx:0 ≤ x) (hy:0 ≤ y)
    (h: ∀ l, ω l ≤ x*ω₁ l+y*ω₂ l) {P:psIdl K dep} (h₁:P ∈ smDep p dep K ω₁ a)
    (h₂:P ∈ smDep p dep K ω₂ b):P ∈ smDep p dep K ω (x*a+y*b) := depIffSupp.2 fun m hm => by
  have e: ∀ m:ProjH dep,
      idlEqP p (fun l => x*ω₁ l+y*ω₂ l) m = x*idlEqP p ω₁ m+y*idlEqP p ω₂ m := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp [idlEqP]
    | add a b ha hb => rw [mLeAdd, mLeAdd, mLeAdd, ha, hb]; ring
    | single v c => simp only [idlEqP, Finsupp.weight_single, nsmul_eq_mul]; ring
  refine (suppLeSumLe h m).trans ((e m).le.trans (add_le_add ?_ ?_))
  · exact mul_le_mul_of_nonneg_left (depIffSupp.1 h₁ m hm) hx
  · exact mul_le_mul_of_nonneg_left (depIffSupp.1 h₂ m hm) hy
omit [Fact (Nat.Prime p)] in
/-- 化简证1:psIdl K dep属于smDep -/
private theorem depMem15 {ω:L → ℝ} {x:ℝ} (hx:0 ≤ x) :
    (1:psIdl K dep) ∈ smDep p dep K ω x := by
  refine DepZM.depBd6 hx ?_
  simpa using powDep (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
end Degrees
/-- 整点中Arithmetic.null单调 -/
private theorem monotoneAr {ι κ φ:Type} {p:ℕ} {K:Type} [Field K] {n k:ℕ}
    {r:Pt p κ (psIdl K fun _:ι => n)} {τ:ι → ℝ} {γ:ℕ → ℝ} {U:ℕ → φ → psIdl K fun _:ι => n} :
    Monotone (Arithmetic.null p K n k r τ γ U) :=
  monotone_nat_of_le_succ fun _ => le_sup_left
/-- 用expBd44 n k控制和 -/
private theorem powBd1613 {n k:ℕ} (hk:1 ≤ k) {γ:ℕ → ℝ} {j:ℕ}
    (h:γ j ≤ (k:ℝ)^2/4) :
    explBds61 n k γ j+((n+1)*k^2*k+n*k) ≤ expBd44 n k := by
  have h1: ⌈(explBds26 n k:ℝ)*γ j⌉₊ ≤ (n+1)*k^4 := Nat.ceil_le.2 <| by
    refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    rw [explBds26]
    push_cast
    ring
  have rkEqSm: ∀ a ≤ 5, (n+1)*k^a ≤ (n+1)*k^5 := fun a ha =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
  have h2 := rkEqSm 4 (by norm_num)
  have h3 := rkEqSm 3 (by norm_num)
  have h4 := rkEqSm 1 (by norm_num)
  have e:expBd44 n k = 12*((n+1)*k^5) := by rw [expBd44, explBds26]; ring
  have e3A:(n+1)*k^2*k = (n+1)*k^3 := by ring
  have e1:(n+1)*k^1 = n*k+k := by ring
  rw [explBds61, e, e3A]
  omega
variable {ι κ φ:Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k:ℕ}
/-- 用addEqMul17推出mvP50 -/
theorem mvP512 (hn:0 < n) (_hι:Fintype.card ι ≤ k)
    (_hκ:Fintype.card κ ≤ k) (hφ:Fintype.card φ ≤ k) (hnk:n ≤ k) (_hs:s ≤ k)
    {AevalIdentitySubmoduleSystem:ℕ} {J:ℝ} {z:ι → ℤ} {ρ:κ → MvPolynomial ι ℤ}
    {u:ℕ → φ → MvPolynomial ι ℤ} {g:ℕ → φ → ℕ} {τ:ι → ℝ} {γ:ℕ → ℝ} (hJA:0 < J)
    (hC:Arithmetic.ConstTuple.EvalPairwise s k AevalIdentitySubmoduleSystem J z ρ u g τ γ) (p:ℕ) [Fact p.Prime] {i:ℕ} (hi:i <
        s)
    {P:psIdl (ResGeo.PFC p) fun _:ι => n}
    (hP:P ∈ DepZM.smSF20 p n k (sf51 p n ρ) τ γ (sf62 p n u g) i) :
    mvP50 (s := s) (φ := φ) p (ResGeo.PFC p) n k τ P ∈
        smDep p _ (ResGeo.PFC p) (lexA (s := s) n k τ) (explBds61 n k γ i) ∧
      suppMonomial18 (s := s) p (ResGeo.PFC p) n k hn τ (explBds61 n k γ i)
          (mvP50 (s := s) p (ResGeo.PFC p) n k τ P) ∈
        Arithmetic.null p (ResGeo.PFC p) n (explBds17 k) (sf35 (s := s) p n k τ ρ u)
          (inlInr40 (s := s) n k τ u) (explBds37 k γ) (sf72 (s := s) p n g) (i+1) := by
  have hk:1 ≤ k := hn.trans_le hnk
  have hp:(p:ℝ)^(n-1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out:p.Prime).ne_zero)
  obtain ⟨hFlag, card147, oneLeOneLeOneLe2⟩ := powBd880 hφ hn hnk hJA hC
  have hτ: ∀ l, 0 ≤ τ l ∧ τ l ≤ 1/4 := fun l => ⟨(hFlag l).1, (hC.1 l).2⟩
  have hρ: ∀ i, (ρ i).totalDegree ≤ k := fun i => (hC.2.1 i).1.1
  have hSmNe2:4*(expBd44 n k:ℝ)+2*k ≤ explBds17 k := by exact_mod_cast oneLeOneLeOneLe2
  have mvPA:(0:ℝ) ≤ k := Nat.cast_nonneg _
  have saAux4:(0:ℝ) ≤ expBd44 n k := Nat.cast_nonneg _
  have mul: ∀ {a b:ℕ} {F G:psIdl (ResGeo.PFC p) fun _:ExpCarrier3 ι φ s => n},
      F ∈ smDep p _ _ (lexA n k τ) a → G ∈ smDep p _ _ (lexA n k τ) b →
      suppMonomial18 p _ n k hn τ (a+b) (F*G) =
        suppMonomial18 p _ n k hn τ a F*suppMonomial18 p _ n k hn τ b G := fun hF hG => by
    rw [suppMonomial18, mul_add]
    exact addEqMul17 ((smIffPow _ _).1 hF) ((smIffPow _ _).1 hG)
  have dg: ∀ (a:ℕ) {d:ℝ} {F:psIdl (ResGeo.PFC p) fun _:ExpCarrier3 ι φ s => n},
      F ∈ smDep p _ _ 1 d → suppMonomial18 p _ n k hn τ a F ∈ smDep p _ _ 1 (d+a) :=
    fun a d F hF => by
    have := smDepMem7 (hn := hn) (k := k) (τ := τ) (N := p^(n-1)*a) hF
    rwa [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hp] at this
  set Φ := mvP50 (s := s) (φ := φ) p (ResGeo.PFC p) n k τ
  have cof: ∀ A ∈ smDep p (fun _:ι => n) (ResGeo.PFC p) 1 k,
      Φ A ∈ smDep p _ _ (lexA n k τ) ((n+1)*k^2*k+n*k:ℕ) ∧
        Φ A ∈ smDep p _ _ 1 (n*k) := fun A hA => by
    have h2 := mvP324 (s := s) (φ := φ) k τ hn hA (pMemDep4
      (x := ((n+1)*k^2:ℕ)) (Nat.cast_nonneg _) le_rfl
      (fun l => by rw [Pi.one_apply, mul_one, zero_mul, add_zero]; exact Nat.cast_le.2 (hFlag l).2.2)
      hA hA)
    refine ⟨DepZM.depBd6 ?_ h2.1, h2.2⟩
    push_cast
    linarith
  induction i using Nat.strong_induction_on generalizing P with
  | _ i ih =>
  obtain ⟨-, -, d1, d2, d3⟩ := card147 i hi
  have hDistGtInl:(n:ℝ)*k+explBds61 n k γ i ≤ expBd44 n k := by exact_mod_cast d2
  have wt:Φ P ∈ smDep p _ _ (lexA n k τ) (explBds61 n k γ i) := by
    refine DepZM.depBd6 ?_ (mvP324 k τ hn hP.1.1 (pMemDep4
      (Nat.cast_nonneg (explBds26 n k)) zero_le_one
      (fun l => by rw [Pi.one_apply, mul_one]; exact (hFlag l).2.1) hP.1.2 hP.1.1)).1
    linarith
  have derivationSubmodule := DepZM.depBd6 hDistGtInl (dg (explBds61 n k γ i) (cof P hP.1.1).2)
  refine ⟨wt, ?_⟩
  rw [DepZM.nullE]
  refine Submodule.mem_sup_right ⟨⟨DepZM.depBd6 (by linarith) derivationSubmodule, ?_⟩,
    (Submodule.mem_iInf _).2 fun f => ?_⟩
  · have h2:suppMonomial18 p _ n k hn τ (explBds61 n k γ i) (Φ P) ∈
        smDep p _ _ (lexA n k τ) (explBds61 n k γ i) :=
      (smIffPow _ _).2 fun a ha =>
        le_of_eq (memEqProdMem ((smIffPow _ _).1 wt) ha)
    have h3 := smPredEq (hn := hn) (k := k) (τ := τ)
      (N := p^(n-1)*explBds61 n k γ i)
      (mvP493 (p := p) (s := s) (φ := φ) k τ P)
    have t0:0 ≤ expBd47 n k := by
      unfold expBd47 explBds49 expBd33; positivity
    refine DepZM.depBd6 (by linarith) (pMemDep4
      (y := ∑ l, |inlInr40 (s := s) n k τ u l|) t0
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun l => ?_) h2 h3)
    have h4 := (le_abs_self _).trans (Finset.single_le_sum
      (f := fun l => |inlInr40 (s := s) n k τ u l|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l))
    rcases l with l | l | l
    · exact le_of_eq (by simp only [inlInr40, lexA, inr10]; ring)
    · exact le_of_eq (by simp only [inlInr40, lexA, inr10]; ring)
    · simpa only [lexA, inr10, mul_zero, mul_one, zero_add] using h4
  set S := Submodule.span _ {sf72 (s := s) p n g i f} ⊔
    Arithmetic.sm15 p (ResGeo.PFC p) n (explBds17 k) (sf35 (s := s) p n k τ ρ u) ⊔
    Arithmetic.null p (ResGeo.PFC p) n (explBds17 k) (sf35 (s := s) p n k τ ρ u)
      (inlInr40 (s := s) n k τ u) (explBds37 k γ) (sf72 (s := s) p n g) i
  have s1:Submodule.span _ {sf72 (s := s) p n g i f} ⊔
      Arithmetic.sm15 p (ResGeo.PFC p) n (explBds17 k) (sf35 (s := s) p n k τ ρ u) ≤
          S :=
    le_sup_left
  have s2:Arithmetic.null p (ResGeo.PFC p) n (explBds17 k) (sf35 (s := s) p n k τ ρ u)
      (inlInr40 (s := s) n k τ u) (explBds37 k γ) (sf72 (s := s) p n g) i ≤ S :=
    le_sup_right
  obtain ⟨Z, hZImpl⟩: ∃ Z:Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _:ι => n), ∀ X,
      X ∈ Z ↔ suppMonomial18 p _ n k hn τ (expBd44 n k) (Φ X) ∈
        S*smDep p _ _ 1 (2*(expBd44 n k:ℝ)) :=
    ⟨(S*smDep p _ _ 1 (2*(expBd44 n k:ℝ))).comap
      (({ toFun := suppMonomial18 p _ n k hn τ (expBd44 n k)
          map_add' := add228 _
          map_smul' := monomialSmulEq _ }:_ →ₗ[ResGeo.PFC p] _) ∘ₗ Φ.toLinearMap),
      fun _ => Iff.rfl⟩
  obtain ⟨⟨du, -⟩, matrixValuationSubring, -⟩ := (hC.2.2 i hi).1 f
  have toLexE: ∀ j ≤ i, Arithmetic.null p _ n k (sf51 p n ρ) τ γ (sf62 p n u g) j *
      smDep p _ _ 1 k ≤ Z := by
    intro j hj
    induction j with
    | zero => exact (Submodule.bot_mul _).le.trans bot_le
    | succ j ihjA =>
      rw [DepZM.nullE, Submodule.sup_mul]
      refine sup_le (ihjA (by omega)) (Submodule.mul_le.2 fun Q hQ A hA => ?_)
      obtain ⟨w, hw⟩ := ih j hj (by omega) hQ
      have logBd := powBd1613 (n := n) hk (card147 j (by omega)).2.1
      obtain ⟨b, hb⟩: ∃ b, expBd44 n k = explBds61 n k γ j+b :=
        Nat.exists_eq_add_of_le (by omega)
      have hb':(n:ℝ)*k+b ≤ 2*expBd44 n k := by
        exact_mod_cast (show n*k+b ≤ 2*expBd44 n k by omega)
      have e := mul w (DepZM.depBd6 (Nat.cast_le.2 (show _ ≤ b by omega)) (cof A hA).1)
      rw [← hb] at e
      rw [hZImpl, map_mul, e]
      exact Submodule.mul_mem_mul (s2 (monotoneAr hj hw))
        (DepZM.depBd6 hb' (dg b (cof A hA).2))
  have facBd:P ∈ Z := by
    refine (?_:_ ≤ Z) ((Submodule.mem_iInf _).1 hP.2 f)
    rw [Submodule.sup_mul, Submodule.sup_mul]
    refine sup_le (sup_le ?_ ?_) (toLexE i le_rfl) <;> refine Submodule.mul_le.2 fun c hc A hA => ?_
    · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hc
      rw [smul_mul_assoc]
      exact Z.smul_mem t ((hZImpl _).2
        (mul_le_mul' s1 le_rfl (mvP556 hn hnk ρ p hτ hi f du matrixValuationSubring hA).2))
    · exact (hZImpl _).2
        (mul_le_mul' (le_sup_right.trans s1) le_rfl (mvP563 hn hnk ρ u p hτ hρ hc hA).2)
  obtain ⟨a, ha⟩: ∃ a, expBd44 n k = explBds61 n k γ i+a :=
    Nat.exists_eq_add_of_le (by omega)
  have ha':(a:ℝ) ≤ expBd44 n k := Nat.cast_le.2 (by omega)
  have hCastLe2:(g i f:ℝ) ≤ k := Nat.cast_le.2 matrixValuationSubring
  have e := mul wt (depMem15 (Nat.cast_nonneg a))
  have e1:suppMonomial18 (ι := ι) (φ := φ) (s := s) p (ResGeo.PFC p) n k hn τ a 1 =
      inlInr70 p _ n hn^a := by
    rw [inlInr70, ← pow_mul]
    exact inlInrApply _
  rw [← ha, mul_one, e1] at e
  rw [hZImpl, e] at facBd
  obtain ⟨α, β, γ', hα, hβ, hγ, honeA⟩ := smDepEqPow (k := k) hn τ ρ u p ⟨i, hi⟩ f a (g i f)
  have toFunFinsupp:sf72 (ι := ι) (s := s) p n g i f =
      grpOver p _ _ (X (arFm6 ⟨i, hi⟩ f 0))^g i f := by
    simp only [sf72, inrInl13, hi, ↓reduceDIte, map_X]
  rw [← toFunFinsupp] at honeA
  have hb := sf85 hn hk τ ρ u p (Sum.inr ((⟨i, hi⟩, f), 1))
  generalize suppMonomial18 p (ResGeo.PFC p) n k hn τ (explBds61 n k γ i) (Φ P) = T at facBd derivationSubmodule ⊢
  rw [← mul_one T, honeA, mul_add, mul_add, ← mul_assoc, mul_left_comm T, mul_left_comm T]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · have := Submodule.mul_mem_mul facBd hα
    rw [mul_assoc S] at this
    exact mul_le_mul' le_rfl (DepZM.smDepBd16.trans (DepZM.depBd6
        (by linarith))) this
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (DepZM.depBd6 (by linarith) (mulDep derivationSubmodule hβ))
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_right hb))
      (DepZM.depBd6 (by linarith) (mulDep derivationSubmodule hγ))
end ExpBd.IntegerRed
end
end

/- P.M20350 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.IntegerRed
open APF Arithmetic Arithmetic.E APF.PPM.WCP MvPolynomial
/-- 整点中null单调 -/
private theorem nullBd {ι κ φ:Type} {n p:ℕ} [Fact p.Prime] {K:Type} [Field K] {k:ℕ}
    {r:Pt p κ (psIdl K fun _:ι => n)} {τ:ι → ℝ} {γ:ℕ → ℝ} {U:ℕ → φ → psIdl K fun _:ι => n} :
    Monotone (null p K n k r τ γ U) :=
  monotone_nat_of_le_succ fun _ => le_sup_left
/-- 选取函数w满足ZMODH -/
private theorem idealNe {α:Type} {q p n:ℕ} (hp:p.Prime) (hpq: ¬ (p:ℤ) ∣ q)
    (y:α → ℤ) (e:α → ℕ): ∃ w:α → ℤ, ZMODH q ((p:ℤ)^n) y e w := by
  have hc:IsCoprime (q:ℤ) p := (Nat.isCoprime_iff_coprime.2
    ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => hpq (by exact_mod_cast h))).symm
  choose a b hab using fun l => (hc.pow:IsCoprime ((q:ℤ)^e l) ((p:ℤ)^n))
  refine ⟨fun l => a l*y l, fun l => Int.modEq_iff_dvd.2 ⟨y l*b l, ?_⟩⟩
  linear_combination (-(y l))*hab l
variable {ι κ φ:Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k:ℕ}
/-- 用sfSmDep2推出ConstTuple.NullSF -/
theorem constTuple2 (hι:Fintype.card ι ≤ k) (hκ:Fintype.card κ ≤ k)
    (hφ:Fintype.card φ ≤ k) (hn:0 < n) (hnk:n ≤ k) (hs:s ≤ k) {AevalIdentitySubmoduleSystem:ℕ} {J:ℝ}
    {z:ι → ℤ} {ρ:κ → MvPolynomial ι ℤ} {u:ℕ → φ → MvPolynomial ι ℤ} {g:ℕ → φ → ℕ}
    {τ:ι → ℝ} {γ:ℕ → ℝ} {q:ℕ} (hJA:0 < J) (hC:ConstTuple.EvalPairwise s k AevalIdentitySubmoduleSystem J z ρ u g τ γ)
    (p:ℕ) [Fact p.Prime] (hpq: ¬ (p:ℤ) ∣ q)
    (hkill: ∀ z', ZMODH q ((p:ℤ)^n) (inlInr43 n k q J z u)
        (inlLog n k q J τ z u) z' →
      ConstTuple.NullSF n s (explBds17 k) p z' (mvP147 n k τ ρ u)
        (fun j f => X (inrInl13 s j f)) g (inlInr40 n k τ u) (explBds37 k γ)) :
    ConstTuple.NullSF n s k p z ρ u g τ γ := by
  obtain ⟨z', hz'⟩ := idealNe (n := n) Fact.out hpq (inlInr43 n k q J z u)
    (inlLog n k q J τ z u)
  suffices ∀ j ≤ s, ∀ P ∈ null p (ResGeo.PFC p) n k (sf51 p n ρ) τ γ
      (sf62 p n u g) j, ev (ResGeo.PFC p) (fun _:ι => n) (wittVec2 p (ResGeo.PFC p) z) P = 0
    from this s le_rfl
  intro j
  induction j with
  | zero => rintro-P hP; rw [(Submodule.mem_bot _).1 hP, map_zero]
  | succ j ih =>
    intro hj P hP
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hP
    rw [map_add, ih (by omega) a ha, zero_add]
    obtain ⟨hle, mvP1019⟩ := mvP512 hn hι hκ hφ hnk hs hJA hC p
      (by omega) hb
    exact sfSmDep2 k hn J z u τ hpq _ hle hz'
      (hkill z' hz' _ (nullBd (by omega:j+1 ≤ s) mvP1019))
end ExpBd.IntegerRed
end
end

/- P.M46390 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.WidthExpThry
open APF APF.ResGeo RMA
open APF.ResGeo.TranscendentalEval (exMvIdeal)
section CoprimeCardCondition
variable {K:Type} [Field K] {M:FMS.{0} K} {k:ℕ} {c:Fin k → ℤ}
open Classical in
/-- 用像定义onePt29 -/
private def onePt29 (K:Type) [Field K] (c:Fin k → ℤ):Finset (OnePoint K) :=
  Finset.univ.image fun i => ((c i:K):OnePoint K)
open Classical in
/-- 按条件分段定义onePt5 -/
private def onePt5 (c:Fin k → ℤ) (z:Fin k → M.F) (v:OnePoint K):M.F :=
  if h: ∃ i, ((c i:K):OnePoint K) = v then z h.choose else 0
/-- 按定义，把hZImpl化为frobLim -/
private theorem onePt48 [Infinite K] (p:ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (z:Fin k → M.F)
    (s:ℤ):hZImpl p c z s = frobLim p (onePt29 K c) (onePt5 c z) ((s:K):OnePoint K) := rfl
/-- 分类得(onePt5 c z v).mom1=0 -/
private theorem oneEqZero2 {z:Fin k → M.F} (hz: ∀ i, (z i).mom1 = 0) (v:OnePoint K) :
    (onePt5 c z v).mom1 = 0 := by
  unfold onePt5
  split_ifs
  · exact hz _
  · exact L2F.valEqZero6
variable (hc:Function.Injective fun i => (c i:K))
include hc
/-- 按定义，将onePt5值化为z i -/
private theorem onePt43 (z:Fin k → M.F) (i:Fin k):onePt5 c z ((c i:K):OnePoint K) = z i := by
  have h: ∃ i', ((c i':K):OnePoint K) = ((c i:K):OnePoint K) := ⟨i, rfl⟩
  rw [onePt5, dite_eq_left h, hc (OnePoint.coe_injective h.choose_spec)]
/-- 把有限和化为求和 -/
private theorem onePt37 {A:Type} [AddCommMonoid A] (f:OnePoint K → A) :
    ∑ v ∈ onePt29 K c, f v = ∑ i, f ((c i:K):OnePoint K) := by
  classical
  exact Finset.sum_image fun _ _ _ _ e => hc (OnePoint.coe_injective e)
/-- 改写得(onePt29 K c).card=k -/
private theorem oneEqK:(onePt29 K c).card = k := by
  classical
  rw [onePt29, Finset.card_image_of_injective _ fun _ _ e => hc (OnePoint.coe_injective e), Finset.card_univ,
    Fintype.card_fin]
end CoprimeCardCondition
/-- 多项式估算证a:K与b不等 -/
private theorem bNe2 {K:Type} [Ring K] {p:ℕ} [CharP K p] {a b:ℤ} (h0:a < b) (hp:b-a < p) :
    (a:K) ≠ b := by
  intro e
  have h:((b-a:ℤ):K) = 0 := by rw [Int.cast_sub, e, sub_self]
  rw [CharP.intCast_eq_zero_iff K p] at h
  obtain ⟨m, hm⟩ := h
  rcases lt_trichotomy m 0 with hm0 | rfl | hm0
  · nlinarith
  · omega
  · nlinarith
/-- 由absurd推得injNeAdd -/
private theorem injNeAdd (K:Type) [Field K] {p k h:ℕ} [CharP K p] (hp:h+1+k < p) :
    (Function.Injective fun i:Fin k => ((((i:ℕ):ℤ)+1:ℤ):K)) ∧
      (Function.Injective fun v:Fin (h+2) => ((exMvIdeal (h+2) v:ℤ):K)) ∧
      ∀ (i:Fin k) (v:Fin (h+2)), ((((i:ℕ):ℤ)+1:ℤ):K) ≠ ((exMvIdeal (h+2) v:ℤ):K) := by
  refine ⟨fun i j e => ?_, TranscendentalEval.injGtOnePt K p (by omega), fun i v e => ?_⟩
  · rcases lt_trichotomy (i:ℕ) j with hij | hij | hij
    · exact absurd e (bNe2 (by omega) (by omega))
    · exact Fin.ext hij
    · exact absurd e.symm (bNe2 (by omega) (by omega))
  · refine bNe2 (p := p) ?_ ?_ e.symm
    · simp only [exMvIdeal]; omega
    · simp only [exMvIdeal]; omega
/-- 选取函数γ控制和式 -/
theorem logUnfold:PrNeZero14 := by
  intro p _ _ V n t η l ν q logBd hν evalEqZero_3
  unfold SumDist at evalEqZero_3
  have t0:0 < t := by linarith [logBd.facBd]
  have t1:1 ≤ t := by linarith [logBd.facBd]
  have hl:l ≤ ⌈l⌉₊ := Nat.le_ceil l
  have existsDenCast:(⌈l⌉₊ : ℝ) < l+1 := Nat.ceil_lt_add_one (by linarith [logBd.par.two_le_l])
  have submoduleIffSubalgebra:t^7+3 ≤ l := by
    have a:t ≤ t^7 := le_self_pow₀ t1 (by norm_num)
    have b:t ≤ t^13 := le_self_pow₀ t1 (by norm_num)
    have:t^7*t ≤ t^7*t^13 := mul_le_mul_of_nonneg_left b (by positivity)
    nlinarith [logBd.pow, pow_add t 7 13, logBd.facBd]
  have hh:(sum11 t:ℝ) < t^7+1 := Nat.ceil_lt_add_one (by positivity)
  generalize hk: ⌈l⌉₊ = k at evalEqZero_3 hl existsDenCast
  generalize hH:sum11 t = h at hh ⊢
  have hp:h+1+k < p := by
    have:(h:ℝ)+1+k < p := by linarith [logBd.par.lp]
    exact_mod_cast this
  have k3:3 ≤ k := by
    have:(3:ℝ) ≤ k := by linarith [pow_pos t0 7]
    exact_mod_cast this
  obtain ⟨hc', hc, hd⟩ := injNeAdd (AlgebraicClosure (ZMod p)) hp
  have mvPA:(0:ℝ) < k := by positivity
  set c':Fin k → ℤ := fun i => ((i:ℕ):ℤ)+1
  set z:Fin k → V.M.F := fun i => q (c' i)
  set g:ℤ → V.M.F := hZImpl p c' z
  have hz: ∑ i, radius (z i) = k*ν := by simp [z, fun σ => (evalEqZero_3 σ).1]
  have hTest: ∀ σ, radius (g σ) = radius (g 0) := fun σ => by
    simp only [g, onePt48]
    exact sqEqNonnegEq p _ _ _ _
  refine ⟨fun σ => (k:ℝ≥0)⁻¹ • g σ, (k:ℝ)⁻¹*radius (g 0), fun σ => ?_⟩
  obtain ⟨hq, -, hg⟩ := evalEqZero_3 σ
  obtain ⟨low, opTgt⟩ := hg (g σ) rfl
  have sqrtLog_7:radius ((k:ℝ≥0)⁻¹ • g σ) = (k:ℝ)⁻¹*radius (g σ) := by rw [val3]; simp
  have hdist:dist ((k:ℝ≥0)⁻¹ • g σ) (q σ) ≤ 3/t := by
    have e:q σ = (k:ℝ≥0)⁻¹ • ((k:ℝ≥0) • q σ) := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [e, RMA.distE]
    calc ((k:ℝ≥0)⁻¹:ℝ)*dist (g σ) ((k:ℝ≥0) • q σ) ≤ (k:ℝ)⁻¹*(3*l/t) := by
          push_cast; gcongr
      _ = 3/t*(l/k) := by ring
      _ ≤ 3/t := mul_le_of_le_one_right (by positivity) ((div_le_one mvPA).2 hl)
  refine ⟨by rw [sqrtLog_7, hTest], hdist, fun a ha => ?_⟩
  set G := radius (g σ) with hG
  have EvalEvalCondition:0 ≤ G := valNN _
  rw [← hTest σ, ← hG]
  have key:k*ν-G ≤ sum22 η l/(ν-1) := by
    have xNeZeroIsHomogeneousXNotMem:0 ≤ k*ν-G := by linarith [(sumBd9 p hc' z σ).trans_eq hz]
    have valuationIff_2:ν-(k:ℝ)⁻¹*G ≤ 3/t := by
      have := TranscendentalEval.subLeDist9 (q σ) ((k:ℝ≥0)⁻¹ • g σ)
      rw [hq, sqrtLog_7, dist_comm] at this
      exact (le_abs_self _).trans (this.trans hdist)
    have t3A:3/t ≤ 2 := by rw [div_le_iff₀ t0]; linarith [logBd.facBd]
    have hEBd2:k*(ν-2) ≤ G := by
      have:k*(ν-(k:ℝ)⁻¹*G) ≤ k*2 := mul_le_mul_of_nonneg_left (by linarith) mvPA.le
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ mvPA.ne', one_mul] at this
      linarith
    rw [le_div_iff₀ (by linarith)]
    have:2*k*((k*ν-G)*(ν-1)) ≤ 2*k*sum22 η l := by
      nlinarith [mul_le_mul_of_nonneg_left (show 2*k*(ν-1) ≤ k*ν+G by linarith) xNeZeroIsHomogeneousXNotMem]
    exact le_of_mul_le_mul_left this (by positivity)
  have disjointSpan:Disjoint (onePt29 (AlgebraicClosure (ZMod p)) (exMvIdeal (h+2))) (onePt29 _ c') := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [onePt29, Finset.mem_image, Finset.mem_univ, true_and] at hx hx'
    obtain ⟨v, rfl⟩ := hx
    obtain ⟨i, e⟩ := hx'
    exact hd i v (OnePoint.coe_injective e)
  have test := Ultralimits.distLeMat3 p V.mass _ _ disjointSpan (by rw [oneEqK hc']; exact k3) (onePt5 (exMvIdeal (h+2)) a)
    (fun _ => 0) (onePt5 c' z)
    (fun v => ⟨oneEqZero2 ha v, L2F.valEqZero6, oneEqZero2 (fun i => (evalEqZero_3 _).2.1) v⟩) (k:ℝ≥0)
    (by rw [oneEqK hc']; simp) ((σ:AlgebraicClosure (ZMod p)):OnePoint _)
  have hz': ∑ v ∈ onePt29 _ c', radius (onePt5 c' z v) = k*ν := by
    rw [onePt37 hc', ← hz]
    exact Finset.sum_congr rfl fun i _ => congrArg radius (onePt43 hc' z i)
  simp only [boxEqTop, matEqZero, Finset.sum_const_zero, add_zero, onePt37 hc, onePt43 hc, hz',
    ← onePt48] at test
  change ∑ v, (G^2/((k:ℝ≥0):ℝ)-dist (a v) ((k:ℝ≥0)⁻¹ • g (exMvIdeal (h+2) v))*G)-G*(k*ν-G) ≤
    cPair (hZImpl p (exMvIdeal (h+2)) a σ) (g σ) at test
  change _ ≤ cPair (hZImpl p (exMvIdeal (h+2)) a σ) ((k:ℝ≥0)⁻¹ • g σ)
  rw [matE2]
  have e: ∑ v, (G^2/((k:ℝ≥0):ℝ)-dist (a v) ((k:ℝ≥0)⁻¹ • g (exMvIdeal (h+2) v))*G) =
      G * ∑ v, ((k:ℝ)⁻¹*G-dist (a v) ((k:ℝ≥0)⁻¹ • g (exMvIdeal (h+2) v))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
  rw [e] at test
  have main:G*(∑ v, ((k:ℝ)⁻¹*G-dist (a v) ((k:ℝ≥0)⁻¹ • g (exMvIdeal (h+2) v)))-sum22 η l/(ν-1))
      ≤ cPair (hZImpl p (exMvIdeal (h+2)) a σ) (g σ) := by
    nlinarith [mul_le_mul_of_nonneg_left key EvalEvalCondition]
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left main (by positivity)
end Arithmetic.E.WidthExpThry
end
end

/- P.M93263 -/
section
open scoped NNReal
noncomputable section
namespace Arithmetic.E.WidthExpThry
open APF APF.ResGeo RMA
namespace Ar77
section Cone
variable {X:Type*} [MetricSpace X] [RMA X] [CAT0 X]
/-- 拆配对并提取半径平方 -/
theorem matE15 (x y:X):cPair x (APF.RMA.box x y) = radius x^2+cPair x y := by
  rw [cPair, powEqMat, dist4, cPair]; ring
/-- 核对幂与dist x y^2相等 -/
theorem dist90 (x y:X):dist (APF.RMA.box x y) ((2:ℝ≥0) • x)^2 = dist x y^2 := by
  rw [intIoi, intIoi x y, powEqMat, val3, matE2, matE (APF.RMA.box x y) x, matE15]
  push_cast; ring
end Cone
section Span
variable {K:Type} [Field K] {W:GsGeo K} [W.IsDense] {Γ Δ:Type}
/-- 验证和满足dist -/
theorem dist65 {Z:MSS → Γ} {Z':MSS → Δ} (h:Indep Z Z') {a b:W.M.F} (ha:IsPolar a) (hb:IsPolar b)
    (hab:IsPolar (APF.RMA.box a b)) (fa:StabFix Z a) (fb:StabFix Z b) {x x' y y':W.M.F}
    (hx:x ∈ {u | ∃ c d:ℝ≥0, u = (APF.RMA.box (c • a) (d • b))}) (hx':x' ∈ {u | ∃ c d:ℝ≥0, u = (APF.RMA.box (c • a) (d • b))})
    (hy:StabFix Z' y) (hy':StabFix Z' y') :
    dist (APF.RMA.box x y) (APF.RMA.box x' y')^2 = dist x x'^2+dist y y'^2 ∧ cPair (APF.RMA.box x y) (APF.RMA.box x' y') = cPair x x'+cPair y y' := by
  obtain ⟨B, hB, hB'⟩ := h.rangeE
  have flat := smulBoxGe a b
  refine (dist23 (B := B) ⟨flat.zero, flat.smul, flat.box⟩ ?_ hx hx' (hy.exMvPEval hB') (hy'.exMvPEval hB')).imp_right And.left
  rintro _ ⟨c, d, rfl⟩
  exact ⟨clMat ha hb hab (fun q hq => ⟨ha.matEqZero10 (fa.monoLeft h.1) hq, hb.matEqZero10 (fb.monoLeft h.1) hq⟩) c d,
    (subrIsCl B).1.box _ ((subrIsCl B).1.smul c _ (fa.on hB)) _ ((subrIsCl B).1.smul d _ (fb.on hB))⟩
end Span
section Tower
variable {p:ℕ} [Fact p.Prime] [NeZero p] {W:ResGG p} [W.IsDense] {n j:ℕ} {η l:ℝ}
omit [Fact p.Prime] in
/-- 逐点传递LocU条件 -/
theorem smFunGt2 {E₁ E₂:MSS → ZMod (p^n)} (h:LocU (pairV E₁ E₂)) :
    LocU (pairV (fun ω => -E₂ ω) (isHomMap E₁ E₂ 0)) := by
  have := ExpDep.smIndep h
    { toFun := fun q => (-q.2, q.1), invFun := fun q => (q.2, -q.1),
      left_inv := fun q => by simp, right_inv := fun q => by simp }
  convert this using 1
  funext ω
  simp [isHomMap, pairV]
/-- 逐点传递LocU条件 -/
theorem lamInd {E₁ E₂:MSS → ZMod (p^n)} (h:LocU (pairV E₁ E₂)) :
    LocU (pairV E₂ (isHomMap E₁ E₂ (-1))) ∧ LocU (pairV (isHomMap E₁ E₂ 0) (isHomMap E₁ E₂ (-1))) := by
  obtain ⟨hComapEqHB, lamSm, ind⟩ := indepIff.1 (SrcSrc.shiftMod h (-1))
  obtain ⟨powMemMem, indA⟩ := DependsA.shift lamSm ind.symm fun c => c
  have e:(fun ω => E₂ ω+isHomMap E₁ E₂ (-1) ω) = isHomMap E₁ E₂ 0 := funext fun ω => by simp [isHomMap]
  rw [e] at powMemMem indA
  exact ⟨indepIff.2 ⟨lamSm, hComapEqHB, ind.symm⟩, indepIff.2 ⟨powMemMem, hComapEqHB, indA⟩⟩
variable (T:TowerConstsAux W n l η)
/-- 归纳，将APF.RMA.box化为数乘 -/
theorem add357 (hj:j < n) (hle:Le (T.G j) (T.G (j+1)))
    (hU:CtrEqv fun E => (APF.RMA.box (T.G (j+1) E) (T.G j E)))
    (hAddGt:Le (fun E => (APF.RMA.box (T.G (j+1) E) (T.G j E))) fun E => (APF.RMA.box (T.G (j+1) E) (T.G j E)))
    {E₁ E₂:MSS → ZMod (p^n)} (hE:LocU (pairV E₁ E₂)) (σ:ℤ) :
    (APF.RMA.box (evNIdl T j E₁ E₂ 0) (evNIdl T j E₁ E₂ (-1))) =
      toNNRealSubm2 η l • (APF.RMA.box (APF.RMA.box (T.G (j+1) (isHomMap E₁ E₂ σ)) (T.G j (isHomMap E₁ E₂ σ))) (APF.RMA.box (T.G (j+1) E₂) (T.G j E₂))) := by
  set U:(MSS → ZMod (p^n)) → W.M.F := fun E => (APF.RMA.box (T.G (j+1) E) (T.G j E))
  set A := isHomMap E₁ E₂ 0
  set B := isHomMap E₁ E₂ (-1)
  obtain ⟨algMap155, hAB⟩ := lamInd hE
  obtain ⟨u₁, lamSm, -⟩ := indepIff.1 hE
  obtain ⟨powMemMem, hComapEqHB, hHB⟩ := indepIff.1 hAB
  have h₀:(APF.RMA.box (T.G (j+1) A) (T.G j E₂)) = (APF.RMA.box (T.G (j+1) A) (T.G j B)) := by
    have := hle _ _ (smFunGt2 hE)
    rw [T.hLe_22 j hj.le E₂ lamSm] at this
    rw [boxMidEqL, ← this, boxMidEqL]
    congr 2
    funext ω
    simp [B, isHomMap]; ring
  have h₁:(APF.RMA.box (T.G (j+1) B) (T.G j E₂)) = (APF.RMA.box (T.G (j+1) B) (T.G j A)) := by
    have := hle _ _ algMap155
    rw [boxMidEqL, ← this, boxMidEqL]
    congr 2
    funext ω
    simp [A, isHomMap]
  have h₂ := (dist2 hHB ((T.eqvReflMat (j+1) hj).isCentered A powMemMem) ((T.eqvReflMat j hj.le).isCentered A powMemMem) (hU.isCentered A powMemMem)
    ((T.eqvReflMat (j+1) hj).eqv.evalEqU powMemMem) ((T.eqvReflMat j hj.le).eqv.evalEqU powMemMem) ((T.eqvReflMat j hj.le).eqv.evalEqU hComapEqHB)
    ((T.eqvReflMat (j+1) hj).eqv.evalEqU hComapEqHB)).2.2
  have h₃:(APF.RMA.box (U A) (U B)) = (APF.RMA.box (U E₂) (U B)) := by
    rw [← hAddGt _ _ algMap155]
    congr 2
    funext ω
    simp [A, isHomMap]
  have step: ∀ t:ℤ, (APF.RMA.box (U (isHomMap E₁ E₂ (t+1))) (U E₂)) = (APF.RMA.box (U (isHomMap E₁ E₂ t)) (U E₂)) := fun t => by
    rw [← hAddGt _ _ (SrcSrc.shiftMod hE t)]
    congr 2
    funext ω
    simp [isHomMap]; ring
  have shift: ∀ m:ℤ, (APF.RMA.box (U (isHomMap E₁ E₂ (σ+m))) (U E₂)) = (APF.RMA.box (U (isHomMap E₁ E₂ σ)) (U E₂)) := fun m => by
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih => rw [← add_assoc, step, ih]
    | pred m ih => rw [← ih, ← step, show σ+(-(m:ℤ)-1)+1 = σ + -(m:ℤ) by ring]
  have hσ := shift (-1-σ)
  rw [add_sub_cancel] at hσ
  simp only [evNIdl, TranscendentalEval.lab, TranscendentalEval.add35]
  rw [← boxE, h₀, h₁, boxMidEqL (T.G (j+1) B), h₂, boxMidEqL (T.G j B)]
  change toNNRealSubm2 η l • (APF.RMA.box (U A) (U B)) = toNNRealSubm2 η l • (APF.RMA.box (U (isHomMap E₁ E₂ σ)) (U E₂))
  rw [h₃, boxMidEqL, hσ]
end Tower
end Ar77
/-- 构造PrNeZero38所需见证 -/
theorem unfoldCons:Ar77 := by
  unfold Ar77 PrNeZero38
  intro cons p _ _ sm29 n j η l S E₁ E₂ σ hparA hToAE hj hE
  obtain ⟨hle, hU, hAddGt⟩ := cons S hparA hToAE hj
  obtain ⟨affA, lamSm, iL⟩ := indepIff.1 (SrcSrc.shiftMod hE σ)
  rw [Ar77.add357 S.T hj hle hU hAddGt hE σ]
  simp only [evNIdl, TranscendentalEval.lab, TranscendentalEval.add35]
  have hlo:0 ≤ lo η l := by
    rw [lo]; nlinarith [hparA.eta_lt, hparA.two_le_l, hparA.eta_pos]
  have hw:0 ≤ winMass η := by linarith [hparA.expBd2.1, hparA.eta_pos]
  have hN:((toNNRealSubm2 η l:ℝ≥0):ℝ) = lo η l := Real.coe_toNNReal _ hlo
  have sumLeMul := (S.T.hPowEqMul (j+1) hj _ affA).1
  have nb := (S.T.hPowEqMul j hj.le _ affA).1
  have n₀ := (S.T.hPowEqMul j hj.le _ lamSm).1
  have n₁ := (S.T.hPowEqMul (j+1) hj _ lamSm).1
  have hDist8:dist (S.T.G j (isHomMap E₁ E₂ σ)) (S.T.G (j+1) (isHomMap E₁ E₂ σ))^2 = winMass η := by
    simpa [toNNRealAux10] using (S.T.toNNRealEqPow j hj 0 ⟨le_rfl, zero_le_one⟩ _ affA).2.2
  have d₀:dist (S.T.G j E₂) (S.T.G (j+1) E₂)^2 = winMass η := by
    simpa [toNNRealAux10] using (S.T.toNNRealEqPow j hj 0 ⟨le_rfl, zero_le_one⟩ _ lamSm).2.2
  have span := fun x x' y y':S.W.M.F => Ar77.dist65 (x := x) (x' := x') (y := y) (y' := y') iL ((S.T.eqvReflMat (j+1) hj).isCentered _ affA) ((S.T.eqvReflMat j hj.le).isCentered _ affA)
    (hU.isCentered _ affA) ((S.T.eqvReflMat (j+1) hj).eqv.evalEqU affA) ((S.T.eqvReflMat j hj.le).eqv.evalEqU affA)
  have f₀ := (S.T.eqvReflMat j hj.le).eqv.evalEqU lamSm
  have fU := hU.eqv.evalEqU lamSm
  have hq:sum16 η l j^2 = lo η l^2*((2*j+1)*winMass η) := by
    rw [sum16, mul_pow, Real.sq_sqrt (by positivity)]
  constructor
  · rw [mat9, (span _ _ _ _ ⟨1, 0, by simp⟩ ⟨1, 1, by simp⟩ f₀ fU).2, Ar77.matE15,
      boxMidEqL (S.T.G (j+1) E₂), Ar77.matE15, cPair, cPair, hN, hq, sumLeMul, nb, n₀, n₁, dist_comm, hDist8, d₀]
    push_cast
    ring
  · rw [smul_smul (2:ℝ≥0) (toNNRealSubm2 η l), mul_comm (2:ℝ≥0), ← smul_smul, RMA.distE, boxE, mul_pow,
      (span _ _ _ _ ⟨1, 1, by simp⟩ ⟨2, 0, by simp⟩ fU ((smMatCl E₂).1.smul 2 _ f₀)).1, Ar77.dist90,
      boxMidEqL (S.T.G (j+1) E₂), Ar77.dist90, hN, dist_comm, hDist8, d₀]
    ring
end Arithmetic.E.WidthExpThry
end
end

/- P.M28597 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.WidthExpThry
open APF APF.ResGeo APF.PPM
open Arithmetic.Reg (srA sumEv srMem erA val5 iffIffSr xLeSr)
open Arithmetic.E.DnsEstimates (Coeff2 combEqAdd2)
namespace Ar72
/-- 推出5*(2*Real.log J+4)^k≤√t -/
theorem depthLeMin {J t:ℝ} {n k:ℕ} (hJA:1 ≤ J) (hk:k ≤ n) (h:5*(2*Real.log J+4)^n ≤ √t) :
    5*(2*Real.log J+4)^k ≤ √t :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [Real.log_nonneg hJA]) hk) (by norm_num)).trans h
/-- 线性组合得√t≤t -/
theorem tBd3 {t:ℝ} (ht:1 ≤ t): √t ≤ t := by
  have h1:1 ≤ √t := Real.one_le_sqrt.2 ht
  nlinarith [Real.mul_self_sqrt (show 0 ≤ t by linarith)]
/-- 环化简得(5*X-4)*ar22 t≤t⁻¹^5 -/
theorem numNonneg {t X:ℝ} (ht:1 ≤ t) (h:5*X ≤ √t):(5*X-4)*ar22 t ≤ t⁻¹^5 := by
  have hs:0 < √t := Real.sqrt_pos.2 (by linarith)
  have e:(5*X-4)*ar22 t = (5*X-4) / √t*t⁻¹^5 := by unfold ar22; ring
  rw [e]
  exact mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ (by linarith) hs.le)
/-- 环化简得(2*X-1)*l^256≤t^(b*530) -/
theorem exceptionalLeHt {t X l:ℝ} {b:ℕ} (ht:1 ≤ t) (h:5*X ≤ √t) (hl:0 ≤ l) (hl':l ≤ t^b)
    (hb:1 ≤ b):(2*X-1)*l^256 ≤ t^(b*530) := by
  have h1:2*X-1 ≤ t := by linarith [tBd3 ht]
  calc (2*X-1)*l^256 ≤ t*(t^b)^256 :=
        mul_le_mul h1 (pow_le_pow_left₀ hl hl' 256) (by positivity) (by linarith)
    _ = t^(b*256+1) := by rw [← pow_mul, pow_succ]; ring
    _ ≤ t^(b*530) := pow_le_pow_right₀ ht (by omega)
end Ar72
open Ar72 in
/-- 构造MaxLog所需见证 -/
theorem sizesPrimes:Ar72 := by
  intro sizes A d h n J t hn hT hJA hDepPos_3
  have hb:1 ≤ max5 n ∧ (12*6+12)*(n+1)+9 ≤ max5 n-1 ∧
      ExpBd.max18 2000 n+4 ≤ max5 n-1 ∧ 10*((n+4)*10+21) ≤ max5 n*530 := by
    unfold max5; omega
  have m₁:n ≤ ExpBd.max18 2000 n := le_trans (le_max_left n 10) (le_max_left _ _)
  have m₂:2000 ≤ ExpBd.max18 2000 n := le_max_right _ _
  have m₃:10 ≤ ExpBd.max18 2000 n := le_trans (le_max_right n 10) (le_max_left _ _)
  let K:srA.{0} := ⟨ExpBd.max18 2000 n, max5 n-1, 530, t, hb.2.2.1, le_rfl⟩
  have:Reg.Bd (n:ℝ) := ⟨Nat.cast_le.2 m₁⟩
  have:Reg.Bd ((10:ℕ):ℝ) := ⟨Nat.cast_le.2 m₃⟩
  have:Reg.Bd (2000:ℝ) := ⟨by exact_mod_cast m₂⟩
  have all := iffIffSr.1 ((Arithmetic.Reg.mulLePow2 n (C₀ := 10) (by omega)).and (Arithmetic.Reg.lamBd2.and
    (Arithmetic.Reg.lamBd 2 1 (xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)))))
  have idealLeOne:(7:ℝ) ≤ t := (xLeSr (by norm_num)).trans hT
  have ht:(3:ℝ) ≤ t := by linarith
  have hPowLeJ_7:(7:ℝ) ≤ J :=
    idealLeOne.trans ((le_self_pow₀ (by linarith) (Nat.mul_ne_zero (by omega) (by omega))).trans hJA)
  have diffExp:Real.log J ≤ t := by
    have := depthLeMin (k := 1) (by linarith) hn hDepPos_3
    linarith [tBd3 (show 1 ≤ t by linarith), Real.log_nonneg (show 1 ≤ J by linarith)]
  have ok: ∀ l:ℝ, t^max5 n/2 ≤ l → l ≤ t^max5 n → srA.SrLam ⟨J, l⟩ := fun l hl hl' => by
    have hpowA:t^(max5 n-1) ≤ l :=
      calc t^(max5 n-1) = t^(max5 n-1)*2/2 := by ring
        _ ≤ t^(max5 n-1)*t/2 := by gcongr; linarith
        _ = t^max5 n/2 := by rw [← pow_succ, Nat.sub_add_cancel hb.1]
        _ ≤ l := hl
    refine ⟨hT, hpowA, ?_, diffExp⟩
    calc l^530 ≤ (t^max5 n)^530 := pow_le_pow_left₀ (le_trans (by positivity) hpowA) hl' 530
      _ ≤ J := by rwa [← pow_mul]
  have H := fun l hl hl' => all ⟨J, l⟩ (ok l hl hl')
  have e_t: ∀ s:Sc, sumEv s = t := fun _ => rfl
  intro Λ hΛ hd
  have hη:(0:ℝ) < t⁻¹^2 := by positivity
  have existsCongr:t⁻¹^2 < 1/4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC:J ≤ J^10 := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p:Nat.Primes) (h₁:J^10 ≤ (p:ℕ)) (_:((p:ℕ):ℝ) ≤ 2*J^10) =>
    combEqAdd2 (p := p) (A.res p) n _ Λ hη existsCongr (fun l hl => by
      obtain ⟨-, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (hPowLeJ_7.trans hJC).trans h₁)
  choose 𝒥 hKN S hL hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' htLeRk => ?_⟩
  have hok := ok l (hΛ l l.2).1 (hΛ l l.2).2
  obtain ⟨⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀:10*Sc.logSubIff ⟨J, l⟩ n 10 ≤ z := by
    refine le_trans ?_ hz
    have:((10*((n+4)*10+21):ℕ):ℝ) ≤ (max5 n*530:ℕ) := by exact_mod_cast hb.2.2.2
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ t by linarith)
    simp only [e_t] at hD
    push_cast at h2 hD ⊢
    linarith
  have hj:(j:ℕ)+1 ≤ n := j.2
  have hdj := depthLeMin (k := (j:ℕ)+1) (by linarith) hj hDepPos_3
  have adm:DnsEstimates.NatAbsMin n 6 (⟨J, l⟩:Sc) := ⟨hn, by norm_num, hb.2.1, hok⟩
  obtain ⟨y, hy, hl⟩ := sizes (_K := K) (d := d) (C := 2000) (s := ⟨J, l⟩) (fun p => S p.1 p.2.1 p.2.2 l) h adm
    (fun p => hL p.1 p.2.1 p.2.2 l) hDepPos_3 ((j:ℕ)+1) hj z hz₀ hz' L htLeRk
  have hErrBd := numNonneg (show 1 ≤ t by linarith) hdj
  obtain ⟨suppLeLog, hUnivGtGood, hgood⟩ := hl.mono (ratMono_2 := erA ⟨J, l⟩ 5) (e' := erA ⟨J, l⟩ 5) hErrBd hErrBd
  refine ⟨y, suppLeLog, hy.fin, hy.mean, hy.range.2 _ (by simp [e_t]), ?_, hy.ht.trans ?_, hUnivGtGood, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [e_t]))
  · have h1 := exceptionalLeHt (b := max5 n) (show 1 ≤ t by linarith) hdj (by linarith [k₁.trans k₂])
      (hΛ l l.2).2 hb.1
    simp only [Arithmetic.Reg.val5, Arithmetic.Reg.srMem, e_t]
    push_cast at h1 ⊢
    linarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have hDependsOnE:DependsOn (fun ω => E ω ≠ sm2 _ L ω) (I:Set MAI) := fun ω ω' hω => by
      simp only [sm2, dependsIffInr.2 hI hω, dependsIffInr.2 hI' hω]
    have := hgood ⟨p, h₁, h₂⟩ hp E ⟨hE, (smUnivEq hDependsOnE).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5:(0:ℝ) ≤ t⁻¹^5 := by positivity
    exact this.trans (by simp only [Arithmetic.Reg.erA, e_t]; linarith)
end Arithmetic.E.WidthExpThry
end
end

/- P.M97899 -/
section
open scoped NNReal
noncomputable section
namespace Arithmetic.E.WidthExpThry
open APF APF.ResGeo RMA
open APF.ResGeo.TranscendentalEval (exMvIdeal lab)
open Arithmetic.Reg (srA sumEv srMem erA val5)
namespace Ar97
/-- 改写得l/2≤lo (t⁻¹^2) l -/
theorem intMulLe {t l:ℝ} (ht:1 ≤ t) (hl:0 ≤ l):l/2 ≤ lo (t⁻¹^2) l := by
  have h:t⁻¹^2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)
  rw [lo]
  nlinarith
/-- 清分母时用ar22 t/2控制和 -/
theorem logBd15 {t l:ℝ} (ht:10^6 ≤ t) (hl:t^20 ≤ l) :
    14/lo (t⁻¹^2) l+3*t⁻¹^8 ≤ ar22 t/2 := by
  have t0:0 < t := by linarith
  have t1:1 ≤ t := by linarith
  have hlo:t^20/2 ≤ lo (t⁻¹^2) l := (div_le_div_of_nonneg_right hl (by norm_num)).trans
    (intMulLe t1 ((pow_nonneg t0.le 20).trans hl))
  have x0:0 < t⁻¹ := inv_pos.2 t0
  have x1:t⁻¹ ≤ 10⁻¹^6 := by rw [inv_pow]; exact inv_anti₀ (by positivity) ht
  have e1:14/lo (t⁻¹^2) l ≤ 28*t⁻¹^20 := by
    rw [div_le_iff₀ (by linarith [pow_pos t0 20]), inv_pow]
    calc (14:ℝ) = 28*(t^20)⁻¹*(t^20/2) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have e2:t⁻¹^6 ≤ ar22 t := by
    have hs: √t ≤ t := Real.sqrt_le_iff.2 ⟨t0.le, by nlinarith⟩
    rw [ar22, pow_succ, div_eq_mul_inv]
    gcongr
  have e3A:t⁻¹^20 ≤ t⁻¹^8 := pow_le_pow_of_le_one x0.le (x1.trans (by norm_num)) (by norm_num)
  have e4:62*t⁻¹^2 ≤ 1 := by
    have:t⁻¹^2 ≤ (10⁻¹^6)^2 := by gcongr
    linarith [show (62:ℝ)*(10⁻¹^6)^2 ≤ 1 by norm_num]
  have e5:31*t⁻¹^8 ≤ t⁻¹^6/2 := by
    have:t⁻¹^8 = t⁻¹^6*t⁻¹^2 := by ring
    rw [this]
    nlinarith [pow_pos x0 6]
  linarith
end Ar97
open Ar97 in
/-- 构造SrAr11所需见证 -/
theorem logFm:Ar97 := by
  intro logBd evalEqMap placeForm K A d C n j Q s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hW hSmLeM hj hQ diffExp he₁ he₂ hPowBd73 hPowBd75
  obtain ⟨h, logHeightLeNum, good⟩ := evalEqMap U hA hW hj hQ diffExp he₁ he₂ hPowBd73 hPowBd75
  obtain ⟨hT, halAux, -, -⟩ := hW.ok
  have ht:10^6 ≤ sumEv s := (Arithmetic.Reg.xLeSr le_rfl).trans hT
  have hl:sumEv s^20 ≤ s.lam := (pow_le_pow_right₀ (by linarith) hW.exponent).trans halAux
  have hl1Aux:1 ≤ s.lam := (one_le_pow₀ (by linarith)).trans hl
  have hL:s.lam/2 ≤ lo (srMem s) s.lam := intMulLe (by linarith) (by linarith)
  have hT2Aux:(2:ℝ) ≤ disjointUnionA (sumEv s) := by exact_mod_cast (le_self_add:(2:ℝ≥0) ≤ 2+sum11 (sumEv s)/2)
  have hL0Aux:(0:ℝ) < lo (srMem s) s.lam := by linarith
  have hAddOrderOfEqN:1 ≤ (disjointUnionA (sumEv s):ℝ)*lo (srMem s) s.lam := by nlinarith
  have coe:(((disjointUnionA (sumEv s)*toNNRealSubm2 (srMem s) s.lam)⁻¹:ℝ≥0):ℝ) = ((disjointUnionA (sumEv s):ℝ)*lo (srMem s) s.lam)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, toNNRealSubm2, Real.coe_toNNReal _ hL0Aux.le]
  have hNeA:disjointUnionA (sumEv s)*toNNRealSubm2 (srMem s) s.lam ≠ 0 := by
    intro h0
    have := congrArg ((↑):ℝ≥0 → ℝ) h0
    rw [NNReal.coe_mul, toNNRealSubm2, Real.coe_toNNReal _ hL0Aux.le, NNReal.coe_zero] at this
    linarith
  refine ⟨(disjointUnionA (sumEv s)*toNNRealSubm2 (srMem s) s.lam)⁻¹ • h,
    (logHeightLeNum.smul hA (disjointUnionA (sumEv s)*toNNRealSubm2 (srMem s) s.lam)⁻¹).mono ?_ ?_, good.mono le_rfl fun p hp => ?_⟩
  · rw [coe]
    exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hAddOrderOfEqN)
  · rw [coe, ← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]
  · have tr := placeForm (𝒮 p) (Q:ℤ) (logBd hW p) (hSmLeM p) hj (U.valE2 p)
    have hT0Aux:disjointUnionA (sumEv s) ≠ 0 := by
      intro h0
      rw [h0, NNReal.coe_zero] at hT2Aux
      linarith
    set Z := hZImpl p.1 (exMvIdeal (sum11 (sumEv s)+2)) (fun v => ncardCard v • U.x p v) Q
    set b := (APF.RMA.box ((𝒮 p).T.ValMvPH j 1 (isHomMap (U.E₁ p) (U.E₂ p) Q)) ((𝒮 p).T.G j (U.E₂ p)))
    have e0:disjointUnionA (sumEv s) • evNIdl (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q = (disjointUnionA (sumEv s)*toNNRealSubm2 (srMem s) s.lam) • b := by
      rw [← smul_smul]
      rfl
    have e1:(𝒮 p).evalEqZero2 b = (disjointUnionA (sumEv s)*toNNRealSubm2 (srMem s) s.lam)⁻¹ • (𝒮 p).evalEqZero2 ((disjointUnionA (sumEv s)*toNNRealSubm2 (srMem s) s.lam) • b) := by
      rw [DenseD.isoEqEq, smul_smul, inv_mul_cancel₀ hNeA, one_smul]
    have d2:dist ((𝒮 p).evalEqZero2 Z) ((𝒮 p).evalEqZero2 ((disjointUnionA (sumEv s)*toNNRealSubm2 (srMem s) s.lam) • b)) ≤
        disjointUnionA (sumEv s)*(3*lo (srMem s) s.lam*(ar22 (sumEv s)+(sumEv s)⁻¹^8)) := by
      rw [← e0, DenseD.dist8]
      calc dist Z _ = dist (disjointUnionA (sumEv s) • (disjointUnionA (sumEv s))⁻¹ • Z) (disjointUnionA (sumEv s) • evNIdl (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q) := by
            rw [smul_smul, mul_inv_cancel₀ hT0Aux, one_smul]
        _ = disjointUnionA (sumEv s)*dist ((disjointUnionA (sumEv s))⁻¹ • Z) (evNIdl (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q) := RMA.distE _ _ _
        _ ≤ _ := by gcongr; exact tr
    have key := logBd15 ht hl
    have hLe_65:srMem s = (sumEv s)⁻¹^2 := rfl
    rw [← hLe_65] at key
    rw [AGG.resE, e1, RMA.distE, coe]
    have triA := dist_triangle (A.reduceFil p.1 h) ((𝒮 p).evalEqZero2 Z) ((𝒮 p).evalEqZero2 ((disjointUnionA (sumEv s)*toNNRealSubm2 (srMem s) s.lam) • b))
    rw [inv_mul_le_iff₀ (by linarith)]
    have depH6:14 = lo (srMem s) s.lam*(14/lo (srMem s) s.lam) := by field_simp
    have hLtOfLtOfLeE:(0:ℝ) < disjointUnionA (sumEv s) := by linarith
    have hsum:dist (A.reduceFil p.1 h) ((𝒮 p).evalEqZero2 Z)+disjointUnionA (sumEv s)*(3*lo (srMem s) s.lam*(ar22 (sumEv s)+(sumEv s)⁻¹^8)) ≤
        (disjointUnionA (sumEv s):ℝ)*lo (srMem s) s.lam*(ε₁+ε₂+7/2*ar22 (sumEv s)) := by
      have hp':dist (A.reduceFil p.1 h) ((𝒮 p).evalEqZero2 Z) ≤ disjointUnionA (sumEv s)*(lo (srMem s) s.lam*(ε₁+ε₂)+14) := hp
      rw [depH6] at hp'
      have:(disjointUnionA (sumEv s):ℝ)*lo (srMem s) s.lam*(14/lo (srMem s) s.lam+3*(sumEv s)⁻¹^8) ≤
          (disjointUnionA (sumEv s):ℝ)*lo (srMem s) s.lam*(ar22 (sumEv s)/2) := by gcongr
      nlinarith
    linarith
end Arithmetic.E.WidthExpThry
end
end

/- P.M19989 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.WidthExpThry
open APF APF.ResGeo APF.ResGeo.TranscendentalEval RMA
open Arithmetic.Reg (srA sumEv srMem erA val5)
/-- 由单调性得t⁻¹^6≤ar22 t -/
private theorem powBd838 {t:ℝ} (ht:1 ≤ t):t⁻¹^6 ≤ ar22 t := by
  have h₀:0 < t := by linarith
  have hs: √t ≤ t := Real.sqrt_le_iff.2 ⟨h₀.le, by nlinarith⟩
  have hs₀:0 < √t := Real.sqrt_pos.2 h₀
  rw [ar22, pow_succ, div_eq_mul_inv]
  gcongr
/-- 推出ar22 t≤t⁻¹^5 -/
private theorem powBd852 {t:ℝ} (ht:1 ≤ t):ar22 t ≤ t⁻¹^5 :=
  div_le_self (by positivity) (Real.one_le_sqrt.2 ht)
/-- 构造SrAr10所需见证 -/
theorem fibreWide:Ar89 := by
  intro fibre K A d C n j s _ _ _ 𝒮 z ε₁ ε₂ D₁ D₂ hA wide hSmLeM hj hz hzJ hε₁ hε₂ hPowBd73 hPowBd75 h₁ h₂
  have ok := wide.ok
  have halAux := wide.exponent
  have h₀:(10:ℕ) ≤ 10 := le_rfl
  obtain ⟨c₂, rfl, hrem⟩ := Arithmetic.Reg.lamBd28 (n := n) hA h₀ 4 (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  have ev: ∀ {P:Sc → Prop}, (∀ᶠ s in Arithmetic.Reg.subIff2, P s) → P s := fun h => Arithmetic.Reg.iffIffSr.1 h s ok
  have hrem := ev hrem
  have hVarsSubsetUniv := ev (Arithmetic.Reg.addNeLog n (C₀ := 10) (by omega))
  have hloc := ev (Arithmetic.Reg.smBd5 n h₀ 1 (Arithmetic.Reg.mvP3 (by intro _ _; omega)))
  have mulEqCard := ev (Arithmetic.Reg.arSubIff7 n (C₀ := 10) (by omega))
  obtain ⟨hΔ, -⟩ := ev (Arithmetic.Reg.mulLePow2 n (C₀ := 10) (by omega))
  obtain ⟨-, equationA⟩ := ev Arithmetic.Reg.lamNonneg
  have hti := ev (Arithmetic.Reg.mulBd7 8 6 (Arithmetic.Reg.xLeSr (by norm_num)) (by omega))
  obtain ⟨-, -, pos, -⟩ := ev Arithmetic.Reg.antitoneBd
  have hκ := ev (Arithmetic.Reg.evalE9 2 7 (Arithmetic.Reg.xLeSr (by norm_num)) (by omega))
  have hJlAux := ev (Arithmetic.Reg.lamBd 2 1 (Arithmetic.Reg.xLeSr (by norm_num)) (Arithmetic.Reg.mvP3 (by intro _ _; omega)))
  obtain ⟨ht, htlAux, hLamEqDivEqMulInv⟩ := ev Arithmetic.Reg.lamBd2
  have hExp15 := ev (Arithmetic.Reg.evalEqDep 16 (Arithmetic.Reg.xLeSr (by norm_num)))
  have h21:s.lam^21 ≤ s.J := ok.lamBd13 (Arithmetic.Reg.mvP3 (by intro _ _; omega))
  have hJA:16 ≤ s.J := hExp15.trans (htlAux.trans hLamEqDivEqMulInv)
  obtain ⟨hQ, -, diffExp⟩ := oneLeLog (show 0 ≤ z by linarith)
  have m₁:(1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have m₀:(0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have one:(fun p => (𝒮 p).T.ValMvPH j 1) = fun p => (𝒮 p).T.G (j+1) := funext fun p => add35 _ j
  have zero: ∀ p, (𝒮 p).T.ValMvPH j 0 = (𝒮 p).T.G j := fun p => by funext E; simp [TowerConstsAux.ValMvPH, toNNRealAux10]
  set k := sum11 (sumEv s)+2 with hk
  have nonnegativeStarIdentity := sm83 (J := s.J) (z := z/2+s.logSubIff n 10) (by linarith) (by linarith) 0
  have sY := sm83 (J := s.J) (z := z-Real.log (expSubIff z)) (by linarith) (by linarith) 1
  obtain ⟨linearMapFstAdd, hg, hEImpl⟩ := hVarsSubsetUniv z 0 1 hz fun h => zero_ne_one (congrArg Prod.snd h)
  have existsDenCast:(k:ℝ) ≤ s.lam := by
    have := Nat.ceil_lt_add_one (show 0 ≤ sumEv s^7 by positivity)
    have h7:(1:ℝ) ≤ sumEv s^7 := one_le_pow₀ (by linarith)
    simp only [hk, sum11, Nat.cast_add, Nat.cast_ofNat]
    linarith
  choose g hg using fun v:Fin k => hg (exMvIdeal k v) (by
    simpa [exMvIdeal] using (Nat.cast_le.2 v.2.le).trans existsDenCast)
  choose E' hEImpl using hEImpl
  choose E₁ E₂ valE2 opTgt hu using fun p => hloc p (𝒮 p).W ((𝒮 p).T.ValMvPH j 1) ((𝒮 p).T.G j) _ _
    (expSubIff z) (E' p) (icc5 _ hj m₁) (zero p ▸ icc5 _ hj m₀) (loLe _ hj m₁) (zero p ▸ loLe _ hj m₀) nonnegativeStarIdentity.detLog sY.detLog
    (mulEqCard z _ (by linarith) linearMapFstAdd) (hEImpl p).1 (hEImpl p).2.1 (hEImpl p).2.2
  obtain ⟨y₁, r₁, l₁⟩ := h₁ _ nonnegativeStarIdentity
  obtain ⟨y₂, r₂, l₂⟩ := h₂ _ sY
  let U:Arithmetic.Reg.IndepH d 𝒮 j k 1 ε₁ ε₂ D₁ D₂ := ⟨_, _, nonnegativeStarIdentity.detLog, sY.detLog, y₁, y₂, r₁, r₂, one ▸ l₁, l₂, g, E₁, E₂,
    valE2, fun p v => loc15 (by linarith) (valE2 p) (opTgt p) (hg v)⟩
  obtain ⟨w, logHeightLeNum, hred⟩ := fibre (Q := expSubIff z) U hA wide hSmLeM hj hQ (by linarith) hε₁ hε₂ hPowBd73 hPowBd75
  have t1:1 ≤ sumEv s := by linarith
  have hSuppEqLeNsmul := powBd838 t1
  have hNLeT_2 := powBd852 t1
  have e5:(sumEv s)⁻¹^5 ≤ 1/16 := by
    have:(sumEv s)⁻¹ ≤ 16⁻¹ := by gcongr
    calc (sumEv s)⁻¹^5 ≤ (sumEv s)⁻¹ := pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1/16 := by linarith
  have hti':8*s.tiA 1 ≤ ar22 (sumEv s) := hti.trans hSuppEqLeNsmul
  have hslAux:val5 s*Real.log (expSubIff z) ≤ s.lam*s.J :=
    mul_le_mul equationA (by linarith) (Real.log_natCast_nonneg _) (by linarith)
  have hUnfold5 := pos 1
  have hfin := hrem 𝒮 j 1 z _ _ (ε₁+ε₂+4*ar22 (sumEv s)) _ _ w _ hj m₁ (by linarith) linearMapFstAdd logHeightLeNum ?_ hred hu
    (by linarith) (by linarith) ?_
  · rw [one] at hfin
    refine Arithmetic.Reg.ar23 hfin le_rfl ?_
    have := powBd35 (show 2 ≤ s.lam by linarith) 21 (30*4+77)
    norm_num at this ⊢
    linarith
  · have h₄:2*s.lam ≤ s.J := by simpa using hJlAux
    have h₅:s.lam*s.J ≤ s.J^2/2 := by nlinarith
    have h₆:s.J ≤ s.J^2/2 := by nlinarith
    linarith
  · have:erA s 5 = (sumEv s)⁻¹^5 := rfl
    linarith
end Arithmetic.E.WidthExpThry
end
end

/- P.M40305 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.WidthExpThry
open APF APF.ResGeo RMA
open APF.ResGeo.TranscendentalEval (exMvIdeal)
namespace Ar90
variable {X:Type*} [MetricSpace X] [RMA X]
/-- 展开得radius x≤radius y+dist x y -/
theorem distBd15 (x y:X):radius x ≤ radius y+dist x y := by
  unfold radius
  linarith [dist_triangle x y 0]
/-- 推出cPair x y≤radius x*radius y -/
theorem matLeMul10 (x y:X):cPair x y ≤ radius x*radius y := by
  have h₁ := distBd15 x y
  have h₂ := distBd15 y x
  rw [dist_comm] at h₂
  have h₃:0 ≤ (dist x y-(radius x-radius y))*(dist x y+(radius x-radius y)) :=
    mul_nonneg (by linarith) (by linarith)
  unfold cPair
  nlinarith
end Ar90
open Ar90 in
/-- 构造PrNeZero71所需见证 -/
theorem htposBd:Ar90 := by
  intro hT hH p _ _ V n t η l ν r e r₀ q y a σ hR hν hq he hvAux
  obtain ⟨γ, μ, hγ⟩ := hT hR (by linarith) hq
  have htposA:(0:ℝ) < t := by linarith [hR.facBd]
  have hDivEqInv:3/t ≤ 1 := by rw [div_le_one htposA]; linarith [hR.facBd]
  have hDist_7:0 ≤ 3/t := by positivity
  have hμ:ν-3/t ≤ μ := by
    have h := distBd15 (q σ) (γ σ)
    rw [(hq σ).1, (hγ σ).1, dist_comm] at h
    linarith [(hγ σ).2.1]
  have hMinpoly3:0 < μ := by linarith
  have hS: ∑ v, (μ-dist (a v) (γ (exMvIdeal _ v)))-sum22 η l/(ν-1) ≤
      radius (hZImpl p (exMvIdeal _) a σ) := by
    have h := ((hγ σ).2.2 a fun v => (hvAux v).2.2.1).trans (matLeMul10 _ _)
    rw [(hγ σ).1, mul_comm (radius _)] at h
    exact le_of_mul_le_mul_left h hMinpoly3
  have elimNode: ∀ v, radius (a v)-μ+dist (a v) (γ (exMvIdeal _ v)) ≤
      if (v:ℕ) < 2 then 2*e+2*r₀ else e^2/ν+2*r₀ := by
    intro v
    obtain ⟨hy, hyqAux, -, ha⟩ := hvAux v
    obtain ⟨hSum4, hDist_13, -⟩ := hγ (exMvIdeal _ v)
    have hqnAux := (hq (exMvIdeal _ v)).1
    have hDistEqBy_4:dist (y v) (γ (exMvIdeal _ v)) ≤ e-1+3/t := by
      linarith [dist_triangle (y v) (q (exMvIdeal _ v)) (γ (exMvIdeal _ v)), dist_comm (q (exMvIdeal _ v)) (γ (exMvIdeal _ v))]
    have hay := distBd15 (a v) (ncardCard v • y v)
    have hDistTriangle := dist_triangle (a v) (ncardCard v • y v) (γ (exMvIdeal _ v))
    unfold ncardCard at hay hDistTriangle ha
    split_ifs at hay hDistTriangle ha ⊢ with hv2Aux
    · rw [one_smul] at hay hDistTriangle ha
      have hr := distBd15 (y v) (q (exMvIdeal _ v))
      rw [hy, hqnAux] at hr
      rw [hy] at hay
      linarith
    · have hExpBd9 := hH (γ (exMvIdeal _ v)) (y v) e ν (by linarith) (by linarith) (by rw [hSum4]; linarith)
      rw [RMA.val3, hy] at hay
      rw [hy] at hExpBd9
      push_cast at hay hExpBd9
      linarith
  have hsum: ∑ v:Fin (sum11 t+2), (radius (a v)-μ+dist (a v) (γ (exMvIdeal _ v))) ≤
      2*(2*e+2*r₀)+sum11 t*(e^2/ν+2*r₀) := by
    refine (Finset.sum_le_sum fun v _ => elimNode v).trans (le_of_eq ?_)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hsplit: ∑ v, radius (a v) - ∑ v, (μ-dist (a v) (γ (exMvIdeal _ v))) =
      ∑ v, (radius (a v)-μ+dist (a v) (γ (exMvIdeal _ v))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hPowLeJ_5:sum36 t η l ν e (2*r₀) =
      sum22 η l/(ν-1)+(2*(2*e+2*r₀)+sum11 t*(e^2/ν+2*r₀)) := by
    unfold sum36
    ring
  rw [hPowLeJ_5]
  linarith
end Arithmetic.E.WidthExpThry
end
end

/- P.M90697 -/
section
open Filter
open scoped NNReal
noncomputable section
namespace Arithmetic.E.WidthExpThry
open APF APF.ResGeo APF.PPM RMA
open Arithmetic.Reg (srA sumEv erA)
open Arithmetic.E.DnsEstimates (Coeff2 NatAbsMin ArName EqvMvP)
/-- 用hMem_30推出SrAr12 -/
theorem numSucc:Ar91 := by
  intro num zero succ small K A d C n s _ _ _ 𝒮 hA adm hMem_30 j hj z hz hz'
  have facts := Arithmetic.Reg.iffIffSr.1 ((Arithmetic.Reg.inj2 (n := n) hA (le_refl 10)).and
    ((Arithmetic.Reg.arSubIff7 n (C₀ := 10) (by omega)).and ((Arithmetic.Reg.mulLePow2 n (C₀ := 10) (by omega)).and
    ((Arithmetic.Reg.mulBd7 1 6 (Arithmetic.Reg.xLeSr (by norm_num)) (by have := adm.exponent; omega)).and
    (Arithmetic.Reg.antitoneBd.and (Arithmetic.Reg.cBd 1 (Arithmetic.Reg.xLeSr (by norm_num)))))))) s adm.ok
  obtain ⟨htrAux, mulEqCard, ⟨hΔ, -, hbase⟩, hti, ⟨pos, -⟩, hJA⟩ := facts
  have hL := sm83 (J := s.J) (z := z) (by linarith) (by linarith) 0
  have one:(1:ℝ) ≤ s.algMap n 10 := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [one_le_pow₀ (n := 10) hJA])) (one_le_pow₀ hJA)) hbase
  have size:Real.exp z ≤ s.logLeRk2 n 10 (ex n j) :=
    calc Real.exp z ≤ Real.exp ((30:ℕ)*s.logSubIff n 10) := Real.exp_le_exp.2 (by exact_mod_cast hz')
      _ = (s.algMap n 10:ℝ)^30 := by rw [Real.exp_nat_mul, Sc.logSubIff, Real.exp_log (by linarith)]
      _ ≤ (s.algMap n 10:ℝ)^ex n j := pow_le_pow_right₀ one (by unfold ex; omega)
      _ ≤ _ := by exact_mod_cast Nat.le_add_right _ 2
  have isRatGt {j:ℕ} (hj:j ≤ n) (V:MSS → ℤ) (hV:MatPosBits s n 10 V)
      (sz: ∀ ω, |(V ω:ℝ)| ≤ s.logLeRk2 n 10 (ex n j)) :
      ∃ y, IsRat d y (sumEv s+1) (s.lam^256) ∧ Arithmetic.Reg.RedFun 𝒮 (erA s 6) (erA s 6) y (fun p => (𝒮 p).T.G j) V := by
    have pos := Arithmetic.Reg.iffIffSr.1 Arithmetic.Reg.lamBd2 s adm.ok
    have e:((s.lamE:ℝ≥0):ℝ) = s.lam := Real.coe_toNNReal _ (by linarith [pos.1, pos.2.1])
    have low: ∀ p, ∃ (D:DigMod (𝒮 p).W) (L:GoodTower D (Arithmetic.Reg.srMem s) s.lamE), ∀ j, (𝒮 p).T.G j = (L.G j).up n :=
      fun p => by rw [e]; exact hMem_30 p
    choose D L link using low
    let T:ArName 6 𝒮 := ⟨D, L, fun p => (strictEqUniv (num adm p).2.2.1).some, link⟩
    have all: ∀ k j, k ≤ j → j ≤ n → EqvMvP d T k j := fun k => by
      induction k with
      | zero => exact fun j _ hj => zero T hA adm j hj
      | succ k ih =>
        rintro (_ | j) hk hj
        · omega
        · exact succ T hA adm k j (by omega) hj (ih _ (by omega) hj) (ih _ (by omega) (by omega))
    exact small T hA adm j hj (all j j le_rfl hj) V hV sz
  obtain ⟨y, hy, hl⟩ := isRatGt hj _ (mulEqCard z _ hz hL)
    fun ω => (smLeExp (by linarith) 0 ω).trans size
  exact htrAux 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.eqvReflMat j hj).eqv, (𝒮 p).T.diffHj j hj⟩) hz hL hy hl
    (by linarith [pos 6]) (by linarith)
end Arithmetic.E.WidthExpThry
end
end

/- P.M87242 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.WidthExpThry
open APF APF.ResGeo RMA
open APF.ResGeo.TranscendentalEval (exMvIdeal)
namespace PrNeZero56
section Field
variable {K:Type} [Field K] [Infinite K] {M:FMS.{0} K} (p:ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
/-- 反证，把hZImpl化为APF.RMA.box -/
theorem labOnePtEq {k:ℕ} {c:Fin (k+2) → ℤ} (hc:Function.Injective fun i => (c i:K))
    (z:Fin (k+2) → M.F) (hz: ∀ v:Fin (k+2), 2 ≤ (v:ℕ) → z v = 0) (s:ℤ) :
    hZImpl p c z s = (APF.RMA.box (z 0) (z 1)) := by
  classical
  have lab: ∀ i, (if h: ∃ j, ((c j:K):OnePoint K) = ((c i:K):OnePoint K) then z h.choose else 0) =
      z i := fun i => by
    have h: ∃ j, ((c j:K):OnePoint K) = ((c i:K):OnePoint K) := ⟨i, rfl⟩
    simp only [dite_eq_left h]
    rw [hc (OnePoint.coe_injective h.choose_spec)]
  have ne:((c 0:K):OnePoint K) ≠ ((c 1:K):OnePoint K) := fun e => by
    have := hc (OnePoint.coe_injective e)
    simp at this
  unfold hZImpl
  rw [offRangeEq (N := {((c 0:K):OnePoint K), ((c 1:K):OnePoint K)}) p]
  · refine Eq.trans ?_ (congrArg₂ (fun a b : M.F => APF.RMA.box a b) (lab 0) (lab 1))
    convert injInjEq p _ _ ne
  · intro v hvAux
    rcases Finset.mem_insert.1 hvAux with rfl | hvAux
    · exact Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩
    · rw [Finset.mem_singleton.1 hvAux]
      exact Finset.mem_image.2 ⟨1, Finset.mem_univ _, rfl⟩
  · intro v hvAux hn
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hvAux
    rw [lab]
    refine hz i ?_
    by_contra hi
    have:i = 0 ∨ i = 1 := by
      simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
      omega
    rcases this with rfl | rfl <;> simp at hn
end Field
end PrNeZero56
open PrNeZero56 in
/-- 反证时用k*r控制距离 -/
theorem algClosZMod3:PrNeZero56 := by
  intro p _ _ V k z r σ hk hz
  have hc := TranscendentalEval.injGtOnePt (AlgebraicClosure (ZMod p)) p hk
  let z':Fin (k+2) → V.M.F := fun v => if 2 ≤ (v:ℕ) then 0 else z v
  have two:hZImpl p (exMvIdeal _) z' σ = (APF.RMA.box (z 0) (z 1)) := by
    rw [labOnePtEq p hc z' (fun v hvAux => ite_eq_left_iff.2 fun h => absurd hvAux h) σ]
    simp [z']
  rw [← two]
  refine (distBd19 p hc z z' σ).trans ?_
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have signE: ∀ i:Fin k, dist (z i.succ.succ) (z' i.succ.succ) ≤ r := fun i => by
    simp only [z', Fin.val_succ, le_add_iff_nonneg_left, zero_le, ite_true]
    exact hz _ (by simp)
  have sum := Finset.sum_le_sum fun i (_:i ∈ Finset.univ) => signE i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  simp only [z', Fin.val_zero, Fin.val_succ]
  simp only [show ¬ 2 ≤ 0 from by omega, show ¬ 2 ≤ 0+1 from by omega, ite_false, dist_self, zero_add]
  exact sum
end Arithmetic.E.WidthExpThry
end
end

/- P.M52037 -/
section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.WidthExpThry
open APF APF.ResGeo RMA
open APF.ResGeo.TranscendentalEval (exMvIdeal dAux dAux3 dExtIff)
open Arithmetic.Reg (srA)
/-- 验证和满足d.NumMap -/
theorem haveLeRfl:SrMonomial := by
  intro _ A d C s _ _ k z R Q hf hz hA hok hQ hk hR diffExp hD
  have:Reg.Bd (2:ℝ) := ⟨(by norm_num:(2:ℝ) ≤ ((10:ℕ):ℝ)).trans (Reg.Bd.le (x := ((10:ℕ):ℝ)))⟩
  have h₀:(10:ℕ) ≤ 10 := le_rfl
  have hdvd := Reg.iffIffSr.1 (Reg.logLeSubm2 h₀ 2) s hok
  obtain ⟨_, _, _, anti⟩ := Reg.iffIffSr.1 Reg.antitoneBd s hok
  obtain ⟨ht, htlAux, hLamEqDivEqMulInv⟩ := Reg.iffIffSr.1 Reg.lamBd2 s hok
  have hl:2 ≤ s.lam := ht.trans htlAux
  have dEqAdd:((dExtIff z R hf hz).sumR:ℝ) ≤ s.lam*s.lam^2 := by
    have:(dExtIff z R hf hz).sumR = k*R := by simp [BinFm.Data.sumR, dExtIff, dAux]
    rw [this, Nat.cast_mul]
    gcongr
  have hSLeUniv := Reg.iffIffSr.1 (Reg.sumLeD hA h₀ 5 (Reg.mvP3 (by intro _ _; omega))) s hok
    (dExtIff z R hf hz) (dEqAdd.trans (by rw [← pow_succ']; gcongr <;> linarith))
    ((Real.log_le_self (by positivity)).trans ?_) hD
  · refine (hSLeUniv.depGt (hdvd k Q hQ hk diffExp)).mono (by linarith [anti (show 1 ≤ 5 by norm_num)]) fun p hp x => ?_
    have hkp:k ≤ p.1 := by
      have:s.J ≤ s.J^10 := le_self_pow₀ (by linarith) (by omega)
      exact_mod_cast hk.trans (hLamEqDivEqMulInv.trans (this.trans p.2.1))
    have hc := TranscendentalEval.injGtOnePt (AlgebraicClosure (ZMod p.1)) p.1 hkp
    let D := dAux (M := (A.res p.1).M) hc (fun v => A.reduceFil p.1 (z v)) R
      fun v => AGG.suppRes _ (hz v)
    have off:D.saMvP ((Q:ℤ), (1:ℤ)) := dAux3 D (fun _ => rfl) fun v h =>
      hp.2 v ((CharP.intCast_eq_zero_iff _ _ _).1 h)
    have h₁ := hp.1 D ⟨fun _ => rfl, fun _ => rfl, rfl⟩ (Q, 1) off
    have e:D.rHBd ((Q:ℤ), (1:ℤ)) = hZImpl p.1 (exMvIdeal k) D.z Q := by
      rw [rangeBdOnePtEq p.1 hc (A.res p.1).mass D (fun v => TranscendentalEval.onePt8 _ v), ← D.stepVarEq off, Int.cast_one]
    have h₂ := distBd19 p.1 hc D.z x Q
    have h₃:s.tiA 5 ≤ 1 := by simpa [Sc.tiA] using anti (Nat.zero_le 5)
    rw [e] at h₁
    exact (dist_triangle _ _ _).trans ((add_le_add (h₁.trans h₃) h₂).trans_eq (add_comm _ _))
  · calc 2*((dExtIff z R hf hz).H:ℝ)*(dExtIff z R hf hz).sumR ≤ s.lam*s.lam*(s.lam*s.lam^2) := by
          gcongr
          exact hk
      _ = s.lam^5 := by ring
end Arithmetic.E.WidthExpThry
end
end

/- P.M91840 -/
section
open scoped NNReal
noncomputable section
namespace Arithmetic.E.WidthExpThry
open APF APF.ResGeo RMA APF.ResGeo.PrP3
namespace PrNeZero48
variable {p:ℕ} [Fact p.Prime] {W:ResGG p} [W.IsDense] {D:DigMod W} {η l:ℝ}
/-- 构造Le所需见证 -/
theorem polyE2 (h:WinOK p η l) (L:GoodTower D η l) (j:ℕ) :
    Le ((L.G j).up (j+1)) (L.G (j+1)) ∧ CtrEqv (fun E => (APF.RMA.box (L.G (j+1) E) ((L.G j).up (j+1) E))) ∧
      Le (fun E => (APF.RMA.box (L.G (j+1) E) ((L.G j).up (j+1) E))) fun E => (APF.RMA.box (L.G (j+1) E) ((L.G j).up (j+1) E)) := by
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hb := LiftingModel.Lift.box (O := O) h hG hG' (O.lift2 h hG)
  exact ⟨(O.lift2 h hG).mono h hG hG' le_rfl fun _ _ => zero_le, hb.ctrEqv,
    hb.mono h hG hb le_rfl fun _ _ => le_rfl⟩
end PrNeZero48
/-- 用eqvTop推出ResGeo.WinOK -/
theorem smHj:PrNeZero48 := by
  intro p _ _ sm29 n j η l S h ⟨D, L, hL⟩ hj
  have hj':j+1 ≤ n := Nat.succ_le_of_lt hj
  obtain ⟨le, eqvRefl, flat⟩ := PrNeZero48.polyE2 h L j
  have key:(L.G j).up n = ((L.G j).up (j+1)).up n := (add22 j.le_succ hj' (L.G j)).symm
  rw [hL j, hL (j+1), key]
  refine ⟨xLePow3 hj' le, ?_, ?_⟩
  · exact eqvTop (x := fun E => (APF.RMA.box (L.G (j+1) E) ((L.G j).up (j+1) E))) hj' eqvRefl
  · exact xLePow3 (x := fun E => (APF.RMA.box (L.G (j+1) E) ((L.G j).up (j+1) E)))
      (y := fun E => (APF.RMA.box (L.G (j+1) E) ((L.G j).up (j+1) E))) hj' flat
end Arithmetic.E.WidthExpThry
end
end

/- P.M74233 -/
section
noncomputable section
namespace Arithmetic.E.WidthExpThry
open APF APF.ResGeo
/-- 构造ParTest所需见证 -/
theorem arLeRfl5:SrSm6 := by
  intro K n s _ _ w p
  have ok := w.ok
  have ht:(10:ℝ)^6 ≤ Arithmetic.Reg.sumEv s := (Arithmetic.Reg.xLeSr le_rfl).trans ok.1
  have htlAux:Arithmetic.Reg.sumEv s ≤ s.lam := by
    simpa using ok.powLeLam (a := 1) (by have := w.exponent; omega)
  have hLamEqDivEqMulInv:s.lam ≤ s.J := by simpa using ok.lamBd13 (a := 1) (by have := K.hBeBound; omega)
  have hJA:2 ≤ s.J := by linarith
  have hBy76:2*s.J ≤ s.J^10 := by
    have:s.J ≤ s.J^9 := le_self_pow₀ (by linarith) (by norm_num)
    nlinarith
  have hp:s.J^10 ≤ ((p.1:ℕ):ℝ) := p.2.1
  have h0:0 < Arithmetic.Reg.sumEv s := by linarith
  refine ⟨⟨?_, by rw [Arithmetic.Reg.srMem]; positivity, ?_, by linarith, by linarith⟩, rfl, ht,
    (Arithmetic.Reg.xLeSr2 (n:ℝ)).trans ok.1, ok.powLeLam w.exponent⟩
  · exact_mod_cast (show (7:ℝ) ≤ ((p.1:ℕ):ℝ) by linarith)
  · rw [Arithmetic.Reg.srMem, inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
    nlinarith
end Arithmetic.E.WidthExpThry
end
end

/- P.M98521 -/
section
namespace Arithmetic.E.WidthExpThry
open Arithmetic.E.DnsEstimates
/-- 验证剩余界的Reg.resLog -/
theorem ar60:MaxLog := by
  have nameA2:PrNeZero6 := spanNotErase
  have uXYAux:SmIndep2 := dependsOn7
  have ihxA:SrSm := hbaseOrder
  have rpowNonneg_2:SrBMemH := orderBd
  have pre5:PrNeZero8 := preHx hxMod
  have mean5:PrNeZero9 := boxBox (hunifAckMem nameA2 hcInj hGStep) top10
  have stepsA:SrAr5 := arLeRfl neZeroMonomial ihxA rpowNonneg_2 mean5
  have hRoot6:SrAr6 := arLeRfl2 ihxA rpowNonneg_2 namesSz stepsA
  have nameA:SrAr4 := arLeRfl3 ihxA rpowNonneg_2 uXYAux (locHat uXYAux)
  have leOfDvd_2:SrAr := powZeroOneMul ihxA rpowNonneg_2 hRoot6 (insertNamePos nameA2) zModLoc nameA
    zModLoc3 zModLoc2 smZMod54
  have scheme5:PrNeZero10 :=
    succPre toNNRealToNNRealCoe pre5 (casesZero2 hxMod pre5) hEInd
  have hSmLam:SrAr3 := lamBd25 ihxA rpowNonneg_2 (accAdm ihxA rpowNonneg_2 uXYAux smLam) nameA
    hyZMod hyZMod2 hGStep2 scheme5 zAbel (valSz uXYAux) zModLoc zModLoc2 locLoc2
  have argument2:SrAr2 := admRound ihxA rpowNonneg_2 tEqSupp
  exact @topSizes ihxA leOfDvd_2 hSmLam argument2 distA4 logUnfold algClosZMod3 eval9 smHj logLtLtLe arLeRfl5
    arLeRfl4 haveLeRfl htposBd unfoldCons smEvalIff logRed logFm fibreWide numSucc
    leastSymNe sizesPrimes
end Arithmetic.E.WidthExpThry
end

/- P.M67705 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace ExpBd.AtomDep2
open Arithmetic Arithmetic.ConstTuple DepZM
open APF APF.PPM.WCP MvPolynomial AbcPoly
open APF.PPM (sm6)
open APF.ResGeo (PFC)
/-- 归纳时用(L.map w).sum*D控制和 -/
theorem sumBd87 {α:Type} (L:List α) (w c:α → ℝ) (D:ℝ)
    (h: ∀ f ∈ L, 0 ≤ w f ∧ c f ≤ D) :
    (L.map fun f => w f*c f).sum ≤ (L.map w).sum*D := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h a (by simp)).2 (h a (by simp)).1)
      (ih fun f hf => h f (List.mem_cons_of_mem a hf))
/-- 归纳时用(A+2)^j*B控制和式 -/
theorem rangeLePow13 {r:ℕ → ℝ} {A B:ℝ} {s:ℕ} (hr: ∀ j, 0 ≤ r j) (hA:0 ≤ A) (hB:0 ≤ B)
    (step: ∀ i < s, r i ≤ A * ∑ j ∈ Finset.range i, r j+B) :
    ∀ j ≤ s, ∑ j' ∈ Finset.range j, r j'+B ≤ (A+2)^j*B := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h' := step j (by omega)
    have hS0:0 ≤ ∑ j' ∈ Finset.range j, r j' := Finset.sum_nonneg fun j _ => hr j
    have h4 := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith:(0:ℝ) ≤ A+2)
    rw [Finset.sum_range_succ, pow_succ]
    nlinarith [mul_nonneg hA hB]
section General
variable {ι V:Type} [Fintype ι] [DecidableEq ι] {p:ℕ} [Fact p.Prime] {dep:ι → ℕ}
/-- 化简证ev为零 -/
theorem sfEqZero2 {y y':ι → ℤ} {T:Finset ι} {x:ℝ} {F:psIdl (PFC p) dep} (hx:0 ≤ x)
    (ideal2: ∀ l ∈ T, y l ≡ y' l [ZMOD (p:ℤ)^dep l])
    (hF:F ∈ smDep4 dep (PFC p) (wittVec2 p (PFC p) y) (valLtOne2 T) x) :
    ev (PFC p) dep (wittVec2 p (PFC p) y') F = 0 := by
  have h := depEqZero2.1 (depDep3 p dep y y' T T x ideal2 subset_rfl hF) 0
      (by simpa [idlEqP] using hx)
  rwa [depEqOne, one_apply_eq_self] at h
/-- 用1/k控制len -/
theorem lenBd3 {N e:ℝ} {k:ℕ} {y:V → ι → ℤ} {len:sm6 (IhCases ι V) → sm6 (IhCases ι V) → ℝ}
    (bGt:PrimesRk p dep N e k y len) (hN:0 ≤ N) {z w:V} {T T':Finset ι} {a c:ℝ}
    (hT:T.Nonempty)
    (sub:T ⊆ T') (hc:a+2*e ≤ c) (ideal2: ∀ l ∈ T, y w l ≡ y z l [ZMOD (p:ℤ)^dep l]) :
    len (.atom (.t z T' a)) (.atom (.t w T c)) ≤ 1/k :=
  bGt.upper z w [] T T' a c hT sub fun _ _ h =>
    sfEqZero2 (mul_nonneg (by linarith) hN) ideal2 (h w List.mem_cons_self)
end General
/-- 逐分支定义elim55 -/
def elim55 {ι:Type} {s B:ℕ} (e:ℝ):PtsAux ι s B → ℝ
  | .inr (.inl i) => (3+2*((s:ℝ)-(i:ℕ)))*e
  | _ => 0
/-- 线性组合证elim55的上下界 -/
theorem mulLeElim {ι:Type} {s B:ℕ} {e:ℝ} (he:0 ≤ e) (i:Fin s) :
    3*e ≤ elim55 e (.inr (.inl i):PtsAux ι s B) ∧
        elim55 e (.inr (.inl i):PtsAux ι s B) ≤
        (3+2*s)*e := by
  have h₁:((i:ℕ):ℝ) ≤ s := Nat.cast_le.2 i.2.le
  have h₂:(0:ℝ) ≤ (i:ℕ) := Nat.cast_nonneg _
  exact ⟨mul_le_mul_of_nonneg_right (by linarith) he, mul_le_mul_of_nonneg_right (by linarith) he⟩
variable [CardAbs] {ι κ φ:Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k:ℕ} {p:ℕ}
  [Fact p.Prime]
  {z:ι → ℤ} {ρ:κ → MvPolynomial ι ℤ} {u:ℕ → φ → MvPolynomial ι ℤ} {N e:ℝ}
  {y':PtsAux ι s (DepZM.constFam ι n s k) → PrSet ι κ φ s → ℤ}
  {len:sm6 (IhCases (PrSet ι κ φ s) (PtsAux ι s (DepZM.constFam ι n s k))) →
      sm6 (IhCases (PrSet ι κ φ s) (PtsAux ι s (DepZM.constFam ι n s k))) → ℝ}
/-- 分类时用商控制len -/
theorem bGtSg2 (span:ArFm) (hL:ExpVec ι κ φ n s k) (hk:1 ≤ k) (hn:0 < n)
    (hρ: ∀ c, (ρ c).totalDegree ≤ k ∧ (p:ℤ)^n ∣ eval z (ρ c))
    (hu: ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k)
    (hp:CardAbs.sz k < p) (hN:0 < N) (hy:ZMOD5 p n y'
        (evalDep (s := s) (k := k) n z ρ u)) (he:0 ≤ e)
    (bGt:PrimesRk p (depth3 ι κ φ n s) N e (CardAbs.sz k) y' len) (i:Fin s) {a:ℝ}
    (ha:a+5*e ≤ explBds12 k s) :
    len (.atom (.t (.inr (.inl i)) (univFilter5 κ i) a)) (smAr κ n i) ≤
        1/(CardAbs.sz k:ℕ) := by
  have hθ := hL.pos
  have hOneLeExp := LengthLeEqMap2.oneBd35 (s := s) hk
  have dep: ∀ l, depth3 ι κ φ n s l ≤ n := fun l => by unfold depth3; split <;> omega
  obtain ⟨ws, hws, mem⟩: ∃ ws, (smAr κ n i :
      sm6 (IhCases (PrSet ι κ φ s) (PtsAux ι s (DepZM.constFam ι n s k)))) =
      zMod41 (.inr (.inr (i, fun _ => 0))) ws (univFilter5 κ i) (2*explBds12 k s) ∧ ∀ g,
          .inr (.inr (i, castLeSucc g)) ∈ ws := by
    classical
    refine ⟨(Finset.univ:Finset (ι → Fin (constFam ι n s k+1))).toList.map fun g =>
        .inr (.inr (i, castLeSucc g)), ?_,
      fun g => List.mem_map.2 ⟨g, by simp, rfl⟩⟩
    unfold smAr zMod41
    rw [List.map_map]
    rfl
  rw [hws]
  refine bGt.upper _ _ ws _ _ a _ ⟨_, LengthLeEqMap2.inrMem2 i⟩ subset_rfl fun q hq hind => ?_
  have hx:(1+3*e)*explBds12 k s ≤ 2*explBds12 k s-a-2*e := by nlinarith
  generalize 2*explBds12 k s-a-2*e = x at hx hind
  have hx0:0 < x := lt_of_lt_of_le (by positivity) hx
  have hM:((k:ℕ):ℝ)*((1+3*e)*N) ≤ ((expBd40 k s:ℕ):ℝ)*(x*N) := by
    have h0:(k:ℝ)/explBds12 k s ≤ expBd40 k s := Nat.le_ceil _
    rw [div_le_iff₀ hθ] at h0
    calc (k:ℝ)*((1+3*e)*N) ≤ expBd40 k s*explBds12 k s*((1+3*e)*N) :=
          mul_le_mul_of_nonneg_right h0 (by positivity)
      _ = expBd40 k s*((1+3*e)*explBds12 k s*N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx hN.le) (Nat.cast_nonneg _)
  have hdegAux: ∀ l, (sgMvP (Fintype.equivFin ι) ρ u i l).totalDegree ≤ k := by
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
    · simp only [sgMvP, totalDegree_X]; exact hk
    · exact (totalDegree_rename_le _ _).trans (hρ c).1
    · exact (totalDegree_rename_le _ _).trans (hu j j.2 f)
    · simp only [sgMvP]
      split_ifs
      · rw [totalDegree_X]; exact hk
      · simp
    · simp [sgMvP]
  have hgr: ∀ ω:Fin (Fintype.card ι) → ℤ, (∀ a, 0 ≤ ω a ∧ ω a ≤
      CardAbs.normLePow (Fintype.card ι) n (expBd40 k s)) →
      q ∈ smDep4 (depth3 ι κ φ n s) (PFC p) (wittVec2 p (PFC p) fun l =>
          eval ω (sgMvP (Fintype.equivFin ι) ρ u i l))
        (valLtOne2 (univFilter5 κ i)) (0+x*N) := by
    intro ω hω
    let g₀:ι → Fin (constFam ι n s k+1) := fun m =>
      ⟨(ω (Fintype.equivFin ι m)).toNat, Nat.lt_succ_of_le (Int.toNat_le.2 (hω _).2)⟩
    let g:ι → Fin (DepZM.constFam ι n s k+1) := castLeSucc g₀
    have hg: ∀ m, (g m:ℤ) = ω (Fintype.equivFin ι m) := fun m => Int.toNat_of_nonneg (hω _).1
    have hSc4:ω = fun a => (g ((Fintype.equivFin ι).symm a):ℤ) := by
      funext a
      rw [hg, Equiv.apply_symm_apply]
    have htRank: ∀ l, eval ω (sgMvP (Fintype.equivFin ι) ρ u i l) =
        evalDep (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l := by
      intro l
      rw [inrSubgp, hSc4]
      exact evalEqSg (Fintype.equivFin ι) ρ u i (fun m => (g m:ℤ)) l
    rw [zero_add]
    refine depDep3 p (depth3 ι κ φ n s) (y' (.inr (.inr (i, g)))) _ (univFilter5 κ i)
        (univFilter5 κ i) (x*N)
        (fun l _ => ?_) subset_rfl
      (hind _ (List.mem_cons_of_mem _ (mem g₀)))
    show y' (.inr (.inr (i, g))) l ≡ eval ω (sgMvP (Fintype.equivFin ι) ρ u i l)
        [ZMOD (p:ℤ)^depth3 ι κ φ n s l]
    rw [htRank]
    exact (hy _ l).of_dvd (pow_dvd_pow _ (dep l))
  have key := span (Fintype.card ι) n (expBd40 k s) p (lt_trans hL.normLePow hp) (PFC p)
      (PrSet ι κ φ s)
      (depth3 ι κ φ n s)
    (sgMvP (Fintype.equivFin ι) ρ u i) k (univFilter5 κ i) ((1+3*e)*N) (x*N) 0 q dep hdegAux
        (mul_pos hx0 hN) hM
    (depIffSupp.2 fun a ha => (depIffSupp4.1 hq a ha).le) hgr (fun a => z ((Fintype.equivFin ι).symm a))
  refine sfEqZero2 le_rfl (fun l _ => ?_) key
  show eval (fun a => z ((Fintype.equivFin ι).symm a)) (sgMvP (Fintype.equivFin ι) ρ u i l) ≡
    y' (.inr (.inl i)) l [ZMOD (p:ℤ)^depth3 ι κ φ n s l]
  rw [evalEqSg]
  exact ((sg46 (k := k) z ρ u i (fun c => (hρ c).2) l).trans (hy _ l).symm).of_dvd
      (pow_dvd_pow _ (dep l))
/-- 对j归纳证len小于一 -/
theorem completionMid (span:ArFm) (hL:ExpVec ι κ φ n s k) (hk:1 ≤ k) (hn:0 < n)
    (hρ: ∀ c, (ρ c).totalDegree ≤ k ∧ (p:ℤ)^n ∣ eval z (ρ c))
    (hu: ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k)
    (hp:CardAbs.sz k < p) (hN:0 < N) (hy:ZMOD5 p n y'
        (evalDep (s := s) (k := k) n z ρ u)) (he:0 ≤ e)
    (completionE:(2*s+8)*e ≤ explBds12 k s) (rbA :
        (8*(k:ℝ)^4+2)^s*(32*k^4+1+1/explBds12 k s) ≤ CardAbs.sz k)
    (bGt:PrimesRk p (depth3 ι κ φ n s) N e (CardAbs.sz k) y' len) {x:ExpCarrier5 ι φ s k}
    {dp:PtsAux ι s (DepZM.constFam ι n s k) → PrSet ι κ φ s → ℝ} {dq:Fin s → φ → ℝ}
    (hdpAux: ∀ (i:Fin s) (f:φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f)
    (hMatBd:UnivFilter6 x dq)
    (hR:RulesSum3 (ptsFin ι κ φ n s k x) (elim55 e) len dp (2*e) (1/(CardAbs.sz k:ℕ)))
    (i:Fin s) :
    len (.atom (.t (.inr (.inl i)) (univFilter5 κ i)
        (elim55 e (.inr (.inl i):PtsAux ι s (DepZM.constFam ι n s k)))))
        (submPts κ n x i) < 1 := by
  have hθ := hL.pos
  have k1A:(1:ℝ) ≤ k := by exact_mod_cast hk
  have hR0Aux:(0:ℝ) < CardAbs.sz k := by
    exact_mod_cast (show 0 < CardAbs.sz k by have := CardAbs.facBd k; omega)
  have s0:(0:ℝ) ≤ s := Nat.cast_nonneg s
  obtain ⟨η, hη⟩: ∃ η:ℝ, η = 1/(CardAbs.sz k:ℕ) := ⟨_, rfl⟩
  have hValuePos_3:0 < η := hη ▸ one_div_pos.2 hR0Aux
  let S:Fin s → sm6 (IhCases (PrSet ι κ φ s) (PtsAux ι s (DepZM.constFam ι n s k))) := fun i =>
    .atom (.t (.inr (.inl i)) (univFilter5 κ i)
        (elim55 e (.inr (.inl i):PtsAux ι s (DepZM.constFam ι n s k))))
  have top: ∀ i:Fin s, elim55 e (.inr (.inl i) :
      PtsAux ι s (DepZM.constFam ι n s k))+5*e ≤
      explBds12 k s :=
      fun i => by
    linarith [(mulLeElim (ι := ι) (B := DepZM.constFam ι n s k) he i).2]
  let r:ℕ → ℝ := fun j => if h:j < s then len (S ⟨j, h⟩) (submPts κ n x ⟨j, h⟩)+η else 0
  have hrj: ∀ i:Fin s, r i = len (S i) (submPts κ n x i)+η := fun i => dite_eq_left i.2
  have hr0: ∀ j, 0 ≤ r j := by
    intro j
    simp only [r]
    split_ifs
    · exact add_nonneg (bGt.nonneg _ _) hValuePos_3.le
    · exact le_rfl
  have hSYImpl: ∀ i:Fin s, len (S i) (smAr2 κ n) ≤ η := fun i => hη ▸
    lenBd3 bGt hN.le ⟨_, LengthLeEqMap2.inrMem3⟩ (sgInc2 i) (by linarith [top i])
      fun l hl => elimEnd6 hn hy (inlInr42 z ρ u i l hl)
  have ext4: ∀ i j:Fin s, j < i → len (S i) (S j) ≤ η := fun i j h => by
    rw [hη]
    refine lenBd3 bGt hN.le ⟨_, LengthLeEqMap2.inrMem2 j⟩ (sgInc h.le) ?_
      fun l hl => elimEnd6 hn hy (inrInl14 z ρ u h.le l hl)
    have:((j:ℕ):ℝ)+1 ≤ (i:ℕ) := by exact_mod_cast (show (j:ℕ)+1 ≤ i from h)
    show (3+2*((s:ℝ)-(i:ℕ)))*e+2*e ≤ (3+2*((s:ℝ)-(j:ℕ)))*e
    nlinarith
  have hSLeCompletion: ∀ i:Fin s, len (S i) (smAr κ n i) ≤ η := fun i => hη ▸
    bGtSg2 span hL hk hn hρ hu hp hN hy he bGt i (top i)
  have hpre: ∀ (i:Fin s) (j:ℕ), j ≤ i → len (S i) (submPts2 κ n x j) ≤ ∑ j' ∈ Finset.range j,
      r j'+η := by
    intro i j
    induction j with
    | zero =>
      intro _
      rw [Finset.sum_range_zero, zero_add]
      exact hSYImpl i
    | succ j ih =>
      intro hj
      have hjs:j < s := lt_of_le_of_lt (Nat.le_of_succ_le hj) i.2
      rw [submPts2, dite_eq_left hjs, Finset.sum_range_succ]
      refine (bGt.inf_le _ _ _).trans ?_
      have h₁ := bGt.triangle (S i) (S ⟨j, hjs⟩) (submPts κ n x ⟨j, hjs⟩)
      have h₂ := ext4 i ⟨j, hjs⟩ hj
      have h₃:r j = _ := hrj ⟨j, hjs⟩
      have h₄ := ih (by omega)
      change _+len (S i) (submPts κ n x ⟨j, hjs⟩) ≤ _
      linarith
  have hstepA: ∀ i:Fin s, r i ≤ 8*(k:ℝ)^4 * ∑ j ∈ Finset.range i,
      r j+(32*k^4+1+1/explBds12 k s)*η := by
    intro i
    rw [hrj i]
    have hRangeEqSumNonneg_2:0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
    have hD:len (S i) (submPts2 κ n x i ⊓ smAr κ n i ⊓ smAr2 κ n) ≤
        ∑ j ∈ Finset.range i,
        r j+3*η := by
      linarith [bGt.inf_le (S i) (submPts2 κ n x i ⊓ smAr κ n i) (smAr2 κ n),
          bGt.inf_le (S i) (submPts2 κ n x i) (smAr κ n i),
        hSYImpl i, hSLeCompletion i, hpre i i le_rfl]
    have hClBallMem := bGt.nonneg (S i) (submPts κ n x i)
    have hsum:((ptsAux3 κ n x i (submPts2 κ n x i)).pl.map fun f =>
        dp (ptsAux3 κ n x i (submPts2 κ n x i)).z f.ϖ*f.g).sum =
        ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
            dq i f*max20 k s (i+1) (x.2.2.1 i f) := by
      simp only [ptsAux3, List.map_map, Function.comp_def, hdpAux]
      exact univE6 _ _
    have hrule := (hR _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)).trans (add_le_add
      (sumBd87 _ _ _ (∑ j ∈ Finset.range i, r j+3*η+η) fun f hf => by
        obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.1 hf
        refine ⟨mul_nonneg ((hMatBd.1 i f₀ (List.mem_filter.1 hf₀).2).trans_eq (hdpAux i f₀).symm)
            (le_max_left _ _),
          (add_le_add) hD ?_⟩
        rw [hη]
        exact lenBd3 bGt hN.le (Finset.singleton_nonempty _)
          (Finset.singleton_subset_iff.2 (inrSg i i f₀))
          ((add_le_add le_rfl (by linarith:2*e ≤ 5*e)).trans (top i))
          fun l _ => Int.ModEq.refl _) hη.ge)
    erw [hsum] at hrule
    change (_-expBd32 k s (i+1) (expBd43 x i)-2*e)*len (S i)
        (submPts κ n x i) ≤ _ at hrule
    have hX3 := hMatBd.2.1 i
    have hXA2 := hMatBd.2.2 i
    have hc1:explBds23 k s 1*explBds16 k = 20*(k:ℝ)^2*explBds12 k s := by
      unfold explBds12; field_simp
    have hc:20*explBds12 k s ≤ explBds23 k s (i+1)*explBds16 k :=
      calc 20*explBds12 k s ≤ 20*(k:ℝ)^2*explBds12 k s :=
            mul_le_mul_of_nonneg_right (by nlinarith) hθ.le
        _ ≤ _ := hc1 ▸ mul_le_mul_of_nonneg_right (unfoldNegLe hk (by omega)) (valNonneg216 k)
    have hPowLeT_2:explBds23 k s (i+1)*(k:ℝ)^2/3 =
        explBds23 k s (i+1)*explBds16 k/2*(8*k^4) := by
      unfold explBds16; field_simp; ring
    rw [hPowLeT_2] at hXA2
    generalize ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
        dq i f*max20 k s (i+1) (x.2.2.1 i f) = S₀
      at hrule hX3 hXA2
    generalize len (S i) (submPts κ n x i) = X at hrule hClBallMem
    generalize ∑ j ∈ Finset.range i, r j = sr5 at hrule hRangeEqSumNonneg_2
    generalize explBds23 k s (i+1)*explBds16 k = c at hc hX3 hXA2
    have h₁:c/2*X ≤ (S₀-expBd32 k s (i+1) (expBd43 x i)-2*e)*X :=
      mul_le_mul_of_nonneg_right (by nlinarith) hClBallMem
    have h₂:S₀*(sr5+3*η+η) ≤ c/2*(8*k^4)*(sr5+3*η+η) :=
      mul_le_mul_of_nonneg_right hXA2 (by linarith)
    have h₃:η ≤ c/2*(1/explBds12 k s*η) := by
      rw [← mul_assoc, mul_one_div]
      exact le_mul_of_one_le_left hValuePos_3.le ((one_le_div hθ).2 (by linarith))
    have h₄:X ≤ 8*k^4*(sr5+3*η+η)+1/explBds12 k s*η :=
      le_of_mul_le_mul_left (a := c/2) (by rw [mul_add, ← mul_assoc]; linarith) (by linarith)
    linarith
  have hB:0 < (32*(k:ℝ)^4+1+1/explBds12 k s)*η := by positivity
  have midMem := rangeLePow13 hr0 (by positivity) hB.le (fun j hj => hstepA ⟨j, hj⟩) s le_rfl
  have one := Finset.single_le_sum (fun j _ => hr0 j) (Finset.mem_range.2 i.2)
  have last:(8*(k:ℝ)^4+2)^s*((32*k^4+1+1/explBds12 k s)*η) ≤ 1 := by
    rw [← mul_assoc, hη, mul_one_div, div_le_one hR0Aux]
    exact rbA
  have := hrj i
  change len (S i) (submPts κ n x i) < 1
  linarith
end ExpBd.AtomDep2
end
end

/- P.M96034 -/
section
namespace ExpBd.AtomDep2
open Arithmetic Arithmetic.ConstTuple DepZM
open APF APF.PPM.WCP
open RationalAbc (towerSz2)
section
variable {ι κ φ:Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k:ℕ}
/-- 用(2*s+3)*a控制基数 -/
theorem cardLeAdd5 (hι:Fintype.card ι ≤ a) (hκ:Fintype.card κ ≤ a) (hφ:Fintype.card φ ≤ a)
    (ha:1 ≤ a) :
    Fintype.card (PrSet ι κ φ s) ≤ (2*s+3)*a := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  nlinarith [Nat.mul_le_mul_left s hφ, Nat.mul_le_mul_left s hι]
/-- 用(2*s+3)*a*n控制基数 -/
theorem cardLeAdd8 (hι:Fintype.card ι ≤ a) (hκ:Fintype.card κ ≤ a) (hφ:Fintype.card φ ≤ a)
    (ha:1 ≤ a)
    (hn:0 < n):Fintype.card (inrE (depth3 ι κ φ n s)) ≤ (2*s+3)*a*n := by
  have dep: ∀ l, depth3 ι κ φ n s l ≤ n := fun l => by unfold depth3; split <;> omega
  have h := Fintype.card_le_of_injective
    (fun v:inrE (depth3 ι κ φ n s) => (v.1.1,
        (⟨v.1.2, lt_of_lt_of_le v.2 (dep _)⟩:Fin n))) (by
      rintro ⟨⟨l, i⟩, hi⟩ ⟨⟨l', j⟩, hj⟩ h
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl)
  rw [Fintype.card_prod, Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right n (cardLeAdd5 hι hκ hφ ha))
end
/-- 用幂控制WittVan.arIneq -/
theorem powBd489 {k s d n:ℕ} (hk:1 ≤ k) (hd:d ≤ k) (hn:n ≤ k) :
    WittVan.arIneq d n (expBd40 k s) ≤ (2*k+2)^(n+(4*s+15)*n) := by
  have h₁:(n-1).factorial ≤ (2*k+2)^n :=
    (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))
  have h₂:n*d*expBd40 k s ≤ (2*k+2)^(4*s+14) := by
    rw [pow326 k s hk]
    calc _ ≤ (2*k+2)*(2*k+2)*((2*k+2)*(2*k+2)^(4*s+11)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
              (Nat.mul_le_mul (by omega) (powBd94 hk le_rfl))
      _ = _ := by rw [← pow_succ', mul_assoc, ← pow_succ', ← pow_succ']
  have h₃:2*n*d*expBd40 k s+1 ≤ (2*k+2)^(4*s+15) := by
    have h1:1 ≤ (2*k+2)^(4*s+14) := Nat.one_le_pow _ _ (by omega)
    have h4 := Nat.mul_le_mul_right ((2*k+2)^(4*s+14)) (show 4 ≤ 2*k+2 by omega)
    rw [mul_assoc 2 n, mul_assoc 2, show 4*s+15 = 4*s+14+1 from rfl, pow_succ']
    omega
  rw [pow_add, pow_mul]
  exact Nat.mul_le_mul h₁ (Nat.pow_le_pow_left h₃ _)
/-- 用(2*k+2)的幂控制arIneq -/
theorem powBd499 {k s d n a:ℕ} (hk:1 ≤ k) (hd:d ≤ a) :
    arIneq d n k s ≤ (2*k+2)^((4*s+14)*3^(n*a)) := by
  have h₁:arIneq d n k s ≤ arTuple4 (n*a) (expBd40 k s) :=
      arBd15 (Nat.mul_le_mul_left n hd) le_rfl
  have h₂:8*expBd40 k s+8 ≤ (2*k+2)^(4*s+14) := by
    have hX := Nat.mul_le_mul_left k (powBd94 (s := s) hk le_rfl)
    have h1:1 ≤ (2*k+2)^(4*s+11) := Nat.one_le_pow _ _ (by omega)
    have h3:8*k+8 ≤ (2*k+2)^3 := by
      have:(2*k+2)^3 = 8*k+8+(8*k^3+24*k^2+16*k) := by ring
      omega
    rw [pow326 k s hk, show 4*s+14 = 3+(4*s+11) by ring, pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_right _ h3)
    rw [add_mul, mul_assoc 8 k]
    omega
  rw [pow_mul]
  exact (h₁.trans (arLePow2 _ _)).trans (Nat.pow_le_pow_left h₂ _)
/-- 多项式估算估计对数的上界 -/
theorem logLePow38 {a k s d n:ℕ} (hk:1 ≤ k) (hs:s ≤ k) (hd:d ≤ a) :
    Real.log ((arIneq d n k s+2)*(k+1)) ≤ (((2*k+2)^(n*a+4):ℕ):ℝ) := by
  have hg := powBd499 (s := s) (n := n) hk hd
  have hG:(4*s+14)*3^(n*a)+2 ≤ (2*k+2)^(n*a+3) := by
    have h1:1 ≤ 3^(n*a) := Nat.one_le_pow _ _ (by norm_num)
    have h3:4*s+16 ≤ (2*k+2)^3 := by
      have:(2*k+2)^3 = 24*k+8+(8*k^3+24*k^2) := by ring
      omega
    calc _ ≤ 3^(n*a)*(4*s+16) := by nlinarith
      _ ≤ (2*k+2)^(n*a)*(2*k+2)^3 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) h3
      _ = _ := (pow_add _ _ _).symm
  generalize (4*s+14)*3^(n*a) = G at hg hG
  have h₁:(arIneq d n k s+2)*(k+1) ≤ (2*k+2)^(G+2) := by
    have h1:1 ≤ (2*k+2)^G := Nat.one_le_pow _ _ (by omega)
    have h4 := Nat.mul_le_mul_left ((2*k+2)^G) (show 4 ≤ 2*k+2 by omega)
    rw [pow_succ, pow_succ]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h₂:((arIneq d n k s:ℝ)+2)*(k+1) ≤ ((2*k+2:ℕ):ℝ)^(G+2) := by
    exact_mod_cast h₁
  have h₃:Real.log ((2*k+2:ℕ):ℝ) ≤ ((2*k+2:ℕ):ℝ) :=
      Real.log_le_self (Nat.cast_nonneg _)
  refine (Real.log_le_log (by positivity) h₂).trans ?_
  rw [Real.log_pow, show n*a+4 = n*a+3+1 from rfl, pow_succ, Nat.cast_mul]
  exact mul_le_mul (Nat.cast_le.2 hG) h₃ (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
/-- 线性组合得ExpVec ι κ φ n s k -/
theorem powLeRfl2 [CardAbs] {ι κ φ:Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k E:ℕ}
    (hι:Fintype.card ι ≤ a) (hκ:Fintype.card κ ≤ a) (hφ:Fintype.card φ ≤ a) (ha:1 ≤ a)
    (hak:a ≤ k)
    (hn0Aux:0 < n) (hn:n ≤ k) (hs:s ≤ k) (hR:CardAbs.sz k = (2*k+2)^E)
    (hE:(4*s+14)*((2*s+3)*a*n)+10*(s+2) ≤ E)
    (hCardBd12:constFam ι n s k ≤ WittVan.arIneq (Fintype.card ι) n (expBd40 k s)) :
        ExpVec ι κ φ n s k := by
  have hk:1 ≤ k := ha.trans hak
  have q := powLeMax k
  have hX := powBd94 (s := s) hk le_rfl
  have hg := hCardBd12.trans (powBd489 hk (hι.trans hak) hn)
  have hw:s+((n+(4*s+15)*n+1)*a+2)+n*a+18+4*s ≤ E := by
    have h₁:a ≤ n*a := Nat.le_mul_of_pos_left a hn0Aux
    have h₂:(4*s+14)*((2*s+3)*a*n) = (n+(4*s+15)*n)*a+2*(n*a) +
      (8*s^2+36*s+24)*(n*a) := by ring
    rw [add_mul _ 1]
    omega
  have he:4*(s+1)+(4*s+11)+(4*s+11+1)*((2*s+3)*a*n) < E := by
    have := Nat.mul_le_mul_right ((2*s+3)*a*n) (show 4*s+11+1 ≤ 4*s+14 by omega)
    omega
  clear hE hCardBd12
  generalize n+(4*s+15)*n = G at hg hw
  have hPolyEqZero2:G+1 ≤ (G+1)*a := Nat.le_mul_of_pos_right _ ha
  have up: ∀ {e:ℕ}, e ≤ E → (2*k+2)^e ≤ CardAbs.sz k := fun h =>
    hR ▸ Nat.pow_le_pow_right (by omega) h
  have one: ∀ e:ℕ, 1 ≤ (2*k+2)^e := fun e => Nat.one_le_pow _ _ (by omega)
  have four: ∀ e:ℕ, 4*(2*k+2)^e ≤ (2*k+2)^(e+1) := fun e => by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)
  have hg1:constFam ι n s k+1 ≤ (2*k+2)^(G+1) := by
    have := four G
    have := one G
    omega
  have hXPos:(0:ℝ) < ((960*k^4*(k^2+k)*(12*k^4)^(s-1):ℕ):ℝ) :=
    Nat.cast_pos.2 (lt_of_lt_of_le two_pos (powBd746 k s hk))
  have hMulLeLeft := (Nat.mul_le_mul_left 4 hX).trans (four _)
  refine ⟨hs, valPos111 k s hk, ?_, ?_, ?_, ?_, ?_⟩
  · have hB:(1:ℝ) < ((2*k+2:ℕ):ℝ) := by exact_mod_cast (show 1 < 2*k+2 by omega)
    have hB0:(0:ℝ) < ((2*k+2:ℕ):ℝ) := one_pos.trans hB
    have hθ:1/((2*k+2:ℕ):ℝ)^(4*s+11+1) ≤ explBds12 k s/2 := by
      rw [pow95 k s hk, div_div]
      refine one_div_le_one_div_of_le (mul_pos hXPos two_pos) ?_
      have h4:(4:ℝ)*((960*k^4*(k^2+k)*(12*k^4)^(s-1):ℕ):ℝ) ≤
          ((2*k+2:ℕ):ℝ)^(4*s+11+1) := by exact_mod_cast hMulLeLeft
      linarith
    have hc := Nat.mul_le_mul_left (4*s+11+1) (cardLeAdd8 (s := s) hι hκ hφ ha hn0Aux)
    refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by positivity) hθ _)
    rw [hR, Nat.cast_pow, div_pow, one_pow, ← pow_mul,
        div_lt_div_iff₀ (pow_pos hB0 _) (pow_pos hB0 _), one_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (powBd136 hk le_rfl) (pow_pos hB0 _).le) ?_
    rw [← pow_add]
    exact pow_lt_pow_right₀ hB (by omega)
  · rw [pow95 k s hk, div_mul_eq_mul_div, one_mul, le_div_iff₀ hXPos]
    have h3:3*(960*k^4*(k^2+k)*(12*k^4)^(s-1)) ≤ CardAbs.sz k :=
      (Nat.mul_le_mul_right _ (by norm_num)).trans (hMulLeLeft.trans (up (by omega)))
    exact_mod_cast h3
  · exact lt_of_lt_of_le (by omega) (hg1.trans (up (by omega)))
  · have hValueEqZero_15:(1:ℝ) ≤ k := by exact_mod_cast hk
    have diffExp := logLePow38           (n := n) hk hs hι
    have heq:explBds16 k/k *        (CardAbs.sz k:ℝ) = (CardAbs.sz k:ℝ)/(12*(k:ℝ)^3) := by
      unfold explBds16; field_simp
    have h₁:(k+1)*(2*k+2)   ^ (n*a+4) ≤ (2*k+2)^(n*a+4+1) := by
      rw [pow_succ' _ (n*a+4)]
      exact Nat.mul_le_mul_right _    (by omega)
    have h₂:((k+1)*(2*k +     2)^(n*a+4)+2)*(12*k^3) ≤ CardAbs.sz k := by
      have h4 := four (n*a+4 +    1)
      have h1 := one (n*a+4 +     1)
      refine le_trans ?_ (up (e :=    n*a+4+1+1+4) (by omega))
      rw [pow_add _ (n*a+4+1    + 1)]
      exact Nat.mul_le_mul (by omega) (by omega)
    have h₃:(((k:ℝ)+1)*(((2   * k+2)^(n*a+4):ℕ):ℝ)+2)*(12*(k:ℝ)^3) ≤
        CardAbs.sz k := by
      exact_mod_cast h₂
    rw [heq, le_div_iff₀ (by positivity)]
    refine le_trans ?_ h₃
    gcongr
  · have h₁:(k+2)^s ≤ (2*k+2)^s := Nat.pow_le_pow_left (by omega) _
    have h₂:(constFam ι n s k+1)^Fintype.card ι ≤ (2*k+2)^((G+1)*a) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left hg1 _).trans (Nat.pow_le_pow_right (one _) hι)
    have h₃ := four ((G+1)*a)
    have h₄ := four ((G+1)*a+1)
    have h₅ := one ((G+1)*a)
    refine le_trans ?_ (up (e := s+((G+1)*a+2)) (by omega))
    rw [pow_add _ s]
    exact Nat.mul_le_mul h₁ (le_trans (by omega) h₄)
/-- 用积定义facLeRight3 -/
abbrev facLeRight3 (a s n:ℕ):CardAbs where
  sz := towerSz2 a s n
  facBd k := by
    have h:(2*k+2)^8 ≤ towerSz2 a s n k := Nat.pow_le_pow_right (by omega) (by omega)
    have h₁:(2*k)^3 ≤ (2*k+2)^3 := Nat.pow_le_pow_left (by omega) 3
    have h₂:2^3 ≤ (2*k+2)^3 := Nat.pow_le_pow_left (by omega) 3
    have h₃:2^5 ≤ (2*k+2)^5 := Nat.pow_le_pow_left (by omega) 5
    have h₄:(2*k+2)^3*2^5 ≤ (2*k+2)^8 :=
        (Nat.mul_le_mul_left _ h₃).trans_eq (by ring)
    rw [mul_pow] at h₁
    omega
  normLePow d n M := min (WittVan.arIneq d n M) (arTuple2 d n M)
  powBd92 _ _ _ := min_le_right _ _
/-- 化简得@ArFm (facLeRight3 a s n) -/
theorem prMin3 (a s n:ℕ) (h:WittVan.PrIsCl WittVan.arIneq) :
    @ArFm (facLeRight3 a s n) := by
  intro d n M
  show ∀ (p:ℕ) [Fact p.Prime], min _ _ < p → _
  rcases le_total (WittVan.arIneq d n M) (arTuple2 d n M) with hle | hle
  · simpa only [CardAbs.normLePow, min_eq_left hle] using h d n M
  · simpa only [CardAbs.normLePow, min_eq_right hle] using constTuple d n M
end ExpBd.AtomDep2
end

/- P.M45432 -/
section
namespace Arithmetic.AbcPoly
open APF APF.FMS
/-- 由单调性合并差与和的条件 -/
theorem subRel2:PrSub := by
  intro p _ B _ _ j Ω N κ η r X P G τ L S S' hS
  have hrel: ∀ A A':N.Sub Unit, RLat.rel A A' = rank A-rank (A ⊓ A') := fun _ _ => rfl
  have hRelEqSub: ∀ A A':Ω.Sub Unit, RLat.rel A A' = rank A-rank (A ⊓ A') := fun _ _ => rfl
  have e1 := L.length S
  rw [inf_eq_left.2 hS] at e1
  refine ⟨fun h0 h0Aux hS' => ?_, fun hle => ?_⟩
  · have e2 := L.length S'
    have e3A := L.length (S ⊔ S')
    have e4 := L.length (S ⊓ S')
    rw [inf_eq_right.2 h0] at e1
    rw [inf_eq_left.2 hS', inf_eq_right.2 h0Aux] at e2
    rw [inf_eq_left.2 (sup_le hS hS'), inf_eq_right.2 (h0.trans le_sup_left)] at e3A
    rw [inf_eq_left.2 (inf_le_left.trans hS), inf_eq_right.2 (le_inf h0 h0Aux)] at e4
    simp only [Set.mem_Icc] at e1 e2 e3A e4
    have hinf:L.lift (S ⊓ S') = L.lift S ⊓ L.lift S' := L.lift_inf S S' h0Aux
    have hsup:L.lift S ⊔ L.lift S' ≤ L.lift (S ⊔ S') :=
      sup_le (L.mono le_sup_left) (L.mono le_sup_right)
    have m1 := rankinf S S'
    have prodEqMul := rankinf (L.lift S) (L.lift S')
    rw [← hinf] at prodEqMul
    refine ⟨?_, ?_⟩
    · rw [hRelEqSub, hrel, ← hinf, abs_le]
      constructor <;> linarith
    · rw [hrel, inf_eq_right.2 hsup]
      linarith
  · have e2 := L.length S'
    rw [inf_eq_left.2 (hle.trans hS)] at e2
    simp only [Set.mem_Icc] at e1 e2
    have hK:rank (S' ⊓ X.smMat5 P) ≤ rank (S ⊓ X.smMat5 P) := strictrank.monotone (inf_le_inf_right _ hle)
    linarith
end Arithmetic.AbcPoly
end
