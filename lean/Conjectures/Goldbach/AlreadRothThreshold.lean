import Conjectures.Goldbach.AlreadRothThreshold.RothApproximation

/-! 估计结式与系数，给出有理逼近的显式分母门槛。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/

/- P.M48899 -/
section
section
noncomputable section
namespace ExpBd.RothTheorem
open APF APF.PPM.WCP MvPolynomial
/-- 将finrank值化为s.ncard -/
theorem rkEqNcard {K: Type} [Field K] {σ: Type} (s: Set (σ →₀ ℕ)) :
    Module.finrank K (restrictSupport K s) = s.ncard :=
  Module.finrank_eq_nat_card_basis (basisRestrictSupport K s)
/-- 以(0为首项构造toAffPt32 -/
def toAffPt32 (n: ℕ) (u: inrE (fun _: Unit => n)): inrE (arRoth2 n) := ⟨(0, u.1.2), u.2⟩
/-- 由同余性证toAffPt32 n为单射 -/
theorem inj148 (n: ℕ): Function.Injective (toAffPt32 n) := by
  rintro ⟨⟨⟨⟩, j⟩, hj⟩ ⟨⟨⟨⟩, j'⟩, hj'⟩ h
  have: j = j' := congrArg (fun v: inrE (arRoth2 n) => v.1.2) h
  subst this
  rfl
/-- 将系数写作X值 -/
theorem eval91 {p: ℕ} [Fact p.Prime] {n: ℕ} {K: Type} [Field K]
    (u: inrE (fun _: Unit => n)) :
    (aevalId p (arRoth2 n) K 0).coeff u.1.2 = X (toAffPt32 n u) := by
  show (if h: u.1.2 < n then (X ⟨(0, u.1.2), h⟩: psIdl K (arRoth2 n)) else 0) = _
  exact dite_eq_left u.2
/-- 逐项证单项式属于idealDep2 -/
theorem monomialIdealDep {p: ℕ} [Fact p.Prime] {n: ℕ} {K: Type} [Field K] {t: ℝ}
    (a: ProjH (arRoth2 n)) (ha: t ≤ idlEqP p arRoth32 a) :
    monomial a (1: K) ∈ idealDep2 p K (arRoth2 n) n (aevalId p (arRoth2 n) K 0) t := by
  classical
  set b: ProjH (fun _: Unit => n) :=
    Finsupp.comapDomain (toAffPt32 n) a (fun _ _ _ _ h => inj148 n h) with hBEqMat
  set m: ProjH (arRoth2 n) := Finsupp.mapDomain (toAffPt32 n) b with hMEqAdd
  have hm: ∀ u, m (toAffPt32 n u) = a (toAffPt32 n u) := fun u => by
    rw [hMEqAdd]
    have h1: Finsupp.mapDomain (toAffPt32 n) b (toAffPt32 n u) = b u :=
        Finsupp.mapDomain_apply_of_injective (inj148 n) b u
    rw [h1, hBEqMat]
    rfl
  have hrange: ∀ v: inrE (arRoth2 n), v.1.1 = 0 → ∃ u, toAffPt32 n u = v := fun v hvAux =>
    ⟨⟨((), v.1.2), v.2⟩, Subtype.ext (Prod.ext hvAux.symm rfl)⟩
  have hle: m ≤ a := by
    intro v
    by_cases hvAux: v.1.1 = 0
    · obtain ⟨u, rfl⟩ := hrange v hvAux
      exact (hm u).le
    · have h0: Finsupp.mapDomain (toAffPt32 n) b v = 0 := Finsupp.mapDomain_of_notMem_range b v (by
        rintro ⟨u, rfl⟩
        exact hvAux rfl)
      rw [hMEqAdd, h0]
      exact Nat.zero_le _
  have hArRoth5: idlEqP p arRoth32 m = idlEqP p 1 b := by
    rw [hMEqAdd]
    simp only [idlEqP, Finsupp.weight_apply]
    exact (Finsupp.sum_mapDomain_index
        (h := fun (i: inrE (arRoth2 n)) (c: ℕ) => c • (arRoth32 i.1.1 * natBd p i))
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)).trans
      (Finsupp.sum_congr fun u _ => by simp [arRoth32, toAffPt32, natBd, arRoth2])
  have hArRoth2: idlEqP p arRoth32 (a - m) = 0 := by
    simp only [idlEqP, Finsupp.weight_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hvAux: v.1.1 = 0
    · obtain ⟨u, rfl⟩ := hrange v hvAux
      simp [hm u]
    · simp [arRoth32, hvAux]
  have hb: t ≤ idlEqP p 1 b := by
    have haddAux: idlEqP p arRoth32 ((a - m) + m) = idlEqP p arRoth32 (a - m) + idlEqP p arRoth32 m := by
      simp only [idlEqP, map_add]
    rw [tsub_add_cancel_of_le hle] at haddAux
    linarith
  have hgen: monomial m (1: K) ∈ idealDep2 p K (arRoth2 n) n (aevalId p (arRoth2 n) K 0) t := by
    apply Ideal.subset_span
    rw [SetLike.mem_coe, Submodule.mem_map]
    refine ⟨monomial b 1, ?_, ?_⟩
    · rw [smDep3, mem_restrictSupport_iff, support_monomial, ite_eq_right one_ne_zero]
      simpa using hb
    · rw [AlgHom.toLinearMap_apply, ev, aeval_monomial, map_one, one_mul, hMEqAdd, monomial_eq, C_1,
        one_mul,
        Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      exact Finsupp.prod_congr fun u _ => congrArg (· ^ b u) (eval91 u)
  have h := Ideal.mul_mem_left _ (monomial (a - m) (1: K)) hgen
  rwa [monomial_mul_monomial, mul_one, tsub_add_cancel_of_le hle] at h
/-- 改写证Q属于idealDep2 -/
theorem qIdealDep3 {p: ℕ} [Fact p.Prime] {n: ℕ} {K: Type} [Field K] {t: ℝ}
    (Q: psIdl K (arRoth2 n)) (hQ: ∀ a ∈ Q.support, t ≤ idlEqP p arRoth32 a) :
    Q ∈ idealDep2 p K (arRoth2 n) n (aevalId p (arRoth2 n) K 0) t := by
  rw [Q.as_sum]
  refine Ideal.sum_mem _ fun a ha => ?_
  have h := Ideal.mul_mem_left _ (C (Q.coeff a))
      (monomialIdealDep (K := K) a (hQ a ha))
  rwa [C_mul_monomial, mul_one] at h
/-- 选取Q满足Q -/
theorem qNeDep {p: ℕ} [Fact p.Prime] {n d e ν: ℕ} {K: Type} [Field K]
    (σ: Fin d → psIdl K (arRoth2 n) →ₐ[K] psIdl K (arRoth2 n)) (l: Fin d → WittVector p (psIdl K (arRoth2 n)))
    (hinj: ∀ i, Function.Injective (σ i))
    (hdegAux: ∀ i (Q: psIdl K (arRoth2 n)), Q ∈ smDep2 p (arRoth2 n) K 1 e → σ i Q ∈ smDep2 p (arRoth2 n) K 1 e)
    (hpowA: ∀ i (Q: psIdl K (arRoth2 n)), Q ∈ idealDep2 p K (arRoth2 n) n (aevalId p (arRoth2 n) K 0) ν →
      σ i Q ∈ idealDep2 p K (arRoth2 n) n (l i) ν)
    (h: d * (arRoth74 p n e ν).ncard < (arRoth36 p n e).ncard) :
    ∃ Q: psIdl K (arRoth2 n), Q ≠ 0 ∧ Q ∈ smDep2 p (arRoth2 n) K 1 e ∧ ∀ i, Q ∈ idealDep2 p K (arRoth2 n) n
        (l i) ν := by
  classical
  have hfin: (arRoth36 p n e).Finite := Set.finite_of_ncard_pos (by omega)
  have: Finite ↥(arRoth36 p n e) := hfin.to_subtype
  have: FiniteDimensional K ↥(smDep2 p (arRoth2 n) K 1 e) :=
    Module.Finite.of_basis (basisRestrictSupport K (arRoth36 p n e))
  have hWr: Module.finrank K ↥(smDep2 p (arRoth2 n) K 1 e) = (arRoth36 p n e).ncard :=
    rkEqNcard (arRoth36 p n e)
  have hcard: (arRoth36 p n e \ arRoth74 p n e ν).ncard + (arRoth74 p n e ν).ncard =
      (arRoth36 p n e).ncard :=
    Set.ncard_sdiff_add_ncard_of_subset (fun a ha => ha.1) hfin
  have hMem_31: restrictSupport K (arRoth36 p n e \ arRoth74 p n e ν) ≤ smDep2 p (arRoth2 n) K 1 e := by
    intro Q hQ
    have hs: (↑Q.support: Set (ProjH (arRoth2 n))) ⊆ arRoth36 p n e \ arRoth74 p n e ν := hQ
    exact (show (↑Q.support: Set (ProjH (arRoth2 n))) ⊆ arRoth36 p n e from hs.trans fun a ha => ha.1)
  let U: Fin d → Submodule K (psIdl K (arRoth2 n)) := fun i =>
    (restrictSupport K (arRoth36 p n e \ arRoth74 p n e ν)).map (σ i).toLinearMap
  have hUW: ∀ i, U i ≤ smDep2 p (arRoth2 n) K 1 e := by
    rintro i _ ⟨Q, hQ, rfl⟩
    exact hdegAux i Q (hMem_31 hQ)
  have unit4: ∀ i, Module.finrank K ↥(U i) = (arRoth36 p n e \ arRoth74 p n e ν).ncard := fun i =>
    (Submodule.equivMapOfInjective _ (hinj i) _).finrank_eq.symm.trans (rkEqNcard _)
  have hIdealDepEqBy_2: ∀ i, ∀ Q ∈ U i, Q ∈ idealDep2 p K (arRoth2 n) n (l i) ν := by
    rintro i _ ⟨Q, hQ, rfl⟩
    refine hpowA i Q (qIdealDep3 Q fun a ha => ?_)
    have hs: (↑Q.support: Set (ProjH (arRoth2 n))) ⊆ arRoth36 p n e \ arRoth74 p n e ν := hQ
    have ha' := hs (Finset.mem_coe.mpr ha)
    exact not_lt.mp fun hlt => ha'.2 ⟨ha'.1, hlt⟩
  have key: ∀ s: Finset (Fin d), Module.finrank K ↥(smDep2 p (arRoth2 n) K 1 e) ≤
      Module.finrank K ↥(smDep2 p (arRoth2 n) K 1 e ⊓ ⨅ i ∈ s, U i) + s.card *
          (arRoth74 p n e ν).ncard := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · have h0: smDep2 p (arRoth2 n) K 1 e ⊓ ⨅ i ∈ (∅ : Finset (Fin d)), U i = smDep2 p (arRoth2 n) K 1 e :=
        by simp
      rw [h0, Finset.card_empty, zero_mul, add_zero]
    intro i s hi ih
    rw [Finset.iInf_insert, Finset.card_insert_of_notMem hi, add_one_mul]
    have hA: smDep2 p (arRoth2 n) K 1 e ⊓ (U i ⊓ ⨅ j ∈ s, U j) =
        (smDep2 p (arRoth2 n) K 1 e ⊓ ⨅ j ∈ s, U j) ⊓ U i := by
      rw [inf_comm (U i), inf_assoc]
    rw [hA]
    have: FiniteDimensional K ↥(smDep2 p (arRoth2 n) K 1 e ⊓ ⨅ j ∈ s, U j) :=
      Submodule.finiteDimensional_of_le inf_le_left
    have: FiniteDimensional K ↥(U i) := Submodule.finiteDimensional_of_le (hUW i)
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (smDep2 p (arRoth2 n) K 1 e ⊓ ⨅ j ∈ s, U j) (U i)
    have h2: Module.finrank K ↥((smDep2 p (arRoth2 n) K 1 e ⊓ ⨅ j ∈ s, U j) ⊔ U i) ≤
        Module.finrank K ↥(smDep2 p (arRoth2 n) K 1 e) :=
      Submodule.finrank_mono (sup_le inf_le_left (hUW i))
    have h3 := unit4 i
    generalize s.card * (arRoth74 p n e ν).ncard = k at *
    omega
  have hk := key Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at hk
  have hNeA: (smDep2 p (arRoth2 n) K 1 e ⊓ ⨅ i ∈ (Finset.univ: Finset (Fin d)), U i) ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at hk
    generalize d * (arRoth74 p n e ν).ncard = k at *
    omega
  obtain ⟨Q, hQ, hAevalGtElim⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNeA
  simp only [Submodule.mem_inf, Submodule.mem_iInf, Finset.mem_univ, forall_const] at hQ
  exact ⟨Q, hAevalGtElim, hQ.1, fun i => hIdealDepEqBy_2 i Q (hQ.2 i)⟩
/-- 推出PrVec36 n d e ν -/
theorem hprim2 (n d e ν: ℕ)
    (h: ∀ (p: ℕ) [Fact p.Prime], d * (arRoth74 p n e ν).ncard < (arRoth36 p n e).ncard) :
        PrVec36 n d e ν := by
  intro p _ α β hprim
  choose σ hinj hdegAux hpowA using fun i => matVec8 p n (α i) (β i) (hprim i)
  exact qNeDep σ (fun i => wittSF p n (α i) (β i)) hinj
      (fun i Q hQ => hdegAux i e Q hQ)
    (fun i Q hQ => hpowA i ν Q hQ) (h p)
end ExpBd.RothTheorem
end
end
end

/- P.M09670 -/
section
noncomputable section
namespace ExpBd.RothTheorem
open APF APF.PPM.WCP MvPolynomial
section Count
variable {p: ℕ} [Fact p.Prime] {n: ℕ}
/-- 逐分支定义elimInr59 -/
def elimInr59: Fin n ⊕ Fin (n - 1) → inrE (arRoth2 n)
  | .inl j => ⟨(0, j.1), j.2⟩
  | .inr j => ⟨(1, j.1 + 1), by have := j.2; show j.1 + 1 < n; omega⟩
/-- 以(1为首项构造elimInr47 -/
def elimInr47 (hn: 1 ≤ n): inrE (arRoth2 n) := ⟨(1, 0), hn⟩
/-- 反证证elimInr59为单射 -/
theorem injInr8: Function.Injective (elimInr59 (n := n)) := by
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (Fin.ext (congrArg (fun v: inrE (arRoth2 n) => v.1.2) h))
  · exact absurd (congrArg (fun v: inrE (arRoth2 n) => v.1.1) h) (by simp [elimInr59])
  · exact absurd (congrArg (fun v: inrE (arRoth2 n) => v.1.1) h) (by simp [elimInr59])
  · have h': i.1 + 1 = j.1 + 1 := congrArg (fun v: inrE (arRoth2 n) => v.1.2) h
    exact congrArg Sum.inr (Fin.ext (by omega))
/-- 反证得elimInr59 s≠elimInr47 hn -/
theorem elimInrNe (hn: 1 ≤ n) (s: Fin n ⊕ Fin (n - 1)): elimInr59 s ≠ elimInr47 hn := by
  intro h
  rcases s with j | j
  · have h': (0: Fin 2) = 1 := congrArg (fun v: inrE (arRoth2 n) => v.1.1) h
    exact absurd h' (by decide)
  · have h': j.1 + 1 = 0 := congrArg (fun v: inrE (arRoth2 n) => v.1.2) h
    omega
/-- 反证得∃s,elimInr59 s=v -/
theorem elimInrEqV2 (hn: 1 ≤ n) (v: inrE (arRoth2 n)) (hvAux: v ≠ elimInr47 hn): ∃ s,
    elimInr59 s = v := by
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hj': j < n := hj
  fin_cases l
  · exact ⟨.inl ⟨j, hj'⟩, rfl⟩
  · rcases j with _ | j
    · exact absurd rfl hvAux
    · exact ⟨.inr ⟨j, by omega⟩, rfl⟩
/-- 用外延性，把求和化为和 -/
theorem sumEqPos (hn: 1 ≤ n) (f: inrE (arRoth2 n) → ℝ) :
    ∑ v, f v = f (elimInr47 hn) + ∑ s, f (elimInr59 s) := by
  classical
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ (elimInr47 hn))]
  congr 1
  have h: Finset.univ.erase (elimInr47 hn) = Finset.univ.image elimInr59 := by
    ext v
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
    exact ⟨elimInrEqV2 hn v, by rintro ⟨s, rfl⟩; exact elimInrNe hn s⟩
  rw [h, Finset.sum_image fun a _ b _ hab => injInr8 hab]
/-- 将Finsupp.weight展开为求和 -/
theorem finsuppEqInl {σ: Type} [Fintype σ] (w: σ → ℝ) (a: σ →₀ ℕ) :
    Finsupp.weight w a = ∑ v, (a v: ℝ) * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [nsmul_eq_mul]
omit [Fact p.Prime] in
/-- 将idlEqP化为和 -/
theorem elimInr11 (hn: 1 ≤ n) (ω: Fin 2 → ℝ) (a: ProjH (arRoth2 n)) :
    idlEqP p ω a = a (elimInr47 hn) * (ω 1 * natBd p (elimInr47 hn)) +
      ∑ s, (a (elimInr59 s): ℝ) * (ω (elimInr59 s).1.1 * natBd p (elimInr59 s)) := by
  unfold idlEqP
  rw [finsuppEqInl, sumEqPos hn]
  rfl
/-- 化简得arRoth32 1=0 -/
theorem valEqZero526: arRoth32 1 = 0 := by simp [arRoth32]
omit [Fact p.Prime] in
/-- 将natBd化为商 -/
theorem elimInrEqPow4 (hn: 1 ≤ n): natBd p (elimInr47 hn) = (p: ℝ) / (p: ℝ)^n := by
  show (p: ℝ)^(0 + 1) / (p: ℝ)^n = _
  rw [zero_add, pow_one]
/-- 用积定义lamInr -/
def lamInr (p n: ℕ) (lam: ℝ) (s: Fin n ⊕ Fin (n - 1)): ℝ :=
  (1 + lam * arRoth32 (elimInr59 s).1.1) * natBd p (elimInr59 s)
/-- 分类得0<lamInr p n lam s -/
theorem lamPos5 {lam: ℝ} (hlam: 0 ≤ lam)
    (s: Fin n ⊕ Fin (n - 1)): 0 < lamInr p n lam s := by
  have hx: 0 ≤ arRoth32 (elimInr59 s).1.1 := by unfold arRoth32; split_ifs <;> norm_num
  exact mul_pos (by nlinarith) (valPos16 (p := p) _)
/-- 把函数写成有限支撑形式 -/
def finsuppFin12 (a: ProjH (arRoth2 n)): (Fin n ⊕ Fin (n - 1)) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun s => a (elimInr59 s)
omit [Fact p.Prime] in
/-- 逐项，将Finsupp.weight化为和 -/
theorem finsuppEqInr3 (hn: 1 ≤ n) (lam: ℝ) (a: ProjH (arRoth2 n)) :
    Finsupp.weight (lamInr p n lam) (finsuppFin12 a) =
      idlEqP p 1 a - a (elimInr47 hn) * natBd p (elimInr47 hn) + lam * idlEqP p arRoth32 a := by
  rw [finsuppEqInl, elimInr11 hn 1 a, elimInr11 hn arRoth32 a]
  simp only
      [show ∀ s, (finsuppFin12 a) s = a (elimInr59 s) from fun _ => rfl, lamInr, Pi.one_apply, one_mul, valEqZero526, zero_mul, mul_zero,
      zero_add]
  have h: ∀ s, (a (elimInr59 s): ℝ) *
      ((1 + lam * arRoth32 (elimInr59 s).1.1) * natBd p (elimInr59 s)) =
      a (elimInr59 s) * natBd p (elimInr59 s) +
        lam * (a (elimInr59 s) * (arRoth32 (elimInr59 s).1.1 * natBd p (elimInr59 s))) :=
            fun s => by ring
  rw [Finset.sum_congr rfl fun s _ => h s, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring
omit [Fact p.Prime] in
/-- 把连乘化为积 -/
theorem lam43 (lam: ℝ) :
    ∏ s, lamInr p n lam s = (1 + lam)^n * ∏ s, natBd p (elimInr59 (n := n) s) := by
  simp only [lamInr, Finset.prod_mul_distrib]
  congr 1
  rw [Fintype.prod_sum_type]
  simp [elimInr59, arRoth32]
/-- 整数运算，将card值化为2*n-1 -/
theorem cardEqMul (hn: 1 ≤ n): Fintype.card (Fin n ⊕ Fin (n - 1)) = 2 * n - 1 := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega
/-- 推出∑j∈Finset.range m,q^(j+1)≤2*q^m -/
theorem rangeLePow7 {q: ℝ} (hq: 2 ≤ q) (m: ℕ) :
    ∑ j ∈ Finset.range m, q^(j + 1) ≤ 2 * q^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ q m]
    have h0: 0 ≤ q^m := pow_nonneg (by linarith) m
    nlinarith
/-- 逐项得∑s,lamInr p n lam s≤2*(2+lam) -/
theorem lamBd50 (hn: 1 ≤ n) {lam: ℝ} (hlam: 0 ≤ lam) :
    ∑ s, lamInr p n lam s ≤ 2 * (2 + lam) := by
  have hp2: (2: ℝ) ≤ p := by exact_mod_cast (Fact.out: p.Prime).two_le
  have hpn: 0 < (p: ℝ)^n := pow_pos (by linarith) n
  have hA: ∑ j: Fin n, (p: ℝ)^(j.1 + 1) / (p: ℝ)^n ≤ 2 := by
    rw [← Finset.sum_div, div_le_iff₀ hpn, Fin.sum_univ_eq_sum_range (fun j => (p: ℝ)^(j + 1)) n]
    exact rangeLePow7 hp2 n
  have hB: ∑ j: Fin (n - 1), (p: ℝ)^(j.1 + 1 + 1) / (p: ℝ)^n ≤ 2 := by
    rw [← Finset.sum_div, div_le_iff₀ hpn, Fin.sum_univ_eq_sum_range
        (fun j => (p: ℝ)^(j + 1 + 1)) (n - 1)]
    have h1: ∑ j ∈ Finset.range (n - 1), (p: ℝ)^(j + 1 + 1) =
        p * ∑ j ∈ Finset.range (n - 1), (p: ℝ)^(j + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h2: (p: ℝ)^n = p * (p: ℝ)^(n - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [h1, h2]
    nlinarith [rangeLePow7 hp2 (n - 1)]
  rw [Fintype.sum_sum_type]
  have eA: ∑ j: Fin n, lamInr p n lam (.inl j) = (1 + lam) * ∑ j: Fin n, (p: ℝ)^(j.1 + 1) /
      (p: ℝ)^n := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp [lamInr, elimInr59, arRoth32, natBd]
  have eB: ∑ j: Fin (n - 1), lamInr p n lam (.inr j) = ∑ j: Fin (n - 1), (p: ℝ) ^
      (j.1 + 1 + 1) / (p: ℝ)^n :=
    Finset.sum_congr rfl fun j _ => by simp [lamInr, elimInr59, arRoth32, natBd]
  rw [eA, eB]
  nlinarith
/-- 用外延性得a=b -/
theorem aEqB61 (hn: 1 ≤ n) {a b: ProjH (arRoth2 n)} {γ: ℝ} (ha: idlEqP p 1 a = γ)
    (hb: idlEqP p 1 b = γ) (h: finsuppFin12 a = finsuppFin12 b): a = b := by
  have hs: ∀ s, a (elimInr59 s) = b (elimInr59 s) := fun s => DFunLike.congr_fun h s
  ext v
  by_cases hvAux: v = elimInr47 hn
  · subst hvAux
    have e1 := elimInr11 (p := p) hn 1 a
    have e2 := elimInr11 (p := p) hn 1 b
    simp only [hs, Pi.one_apply, one_mul] at e1 e2
    have hd := valPos16 (p := p) (elimInr47 hn)
    have h': (a (elimInr47 hn): ℝ) * natBd p (elimInr47 hn) = b (elimInr47 hn) * natBd p (elimInr47 hn) := by linarith
    exact_mod_cast mul_right_cancel₀ hd.ne' h'
  · obtain ⟨s, rfl⟩ := elimInrEqV2 hn v hvAux
    exact hs s
/-- 用连乘控制基数 -/
theorem ncardLeLam2 (hn: 1 ≤ n) {lam: ℝ} (hlam: 0 ≤ lam) (e ν: ℕ) :
    ((arRoth74 p n e ν).ncard: ℝ) ≤ ((e: ℝ) + lam * ν + 2 * (2 + lam))^(2 * n - 1) /
      ((2 * n - 1).factorial * ((1 + lam)^n * ∏ s, natBd p (elimInr59 (n := n) s))) := by
  have hw := lamPos5 (p := p) (n := n) hlam
  have hT: 0 ≤ (e: ℝ) + lam * ν := by
    have := mul_nonneg hlam (Nat.cast_nonneg (α := ℝ) ν)
    have := Nat.cast_nonneg (α := ℝ) e
    linarith
  have h1 :
      (arRoth74 p n e ν).ncard ≤
      {b: (Fin n ⊕ Fin (n - 1)) →₀ ℕ | Finsupp.weight (lamInr p n lam) b ≤ (e: ℝ) + lam
      * ν}.ncard := by
    refine Set.ncard_le_ncard_of_injOn finsuppFin12 ?_ ?_ (finsuppBd2 hw _)
    · rintro a ⟨ha1Aux, ha2Aux⟩
      change Finsupp.weight (lamInr p n lam) (finsuppFin12 a) ≤ (e: ℝ) + lam * ν
      rw [finsuppEqInr3 hn, ha1Aux]
      have h0: 0 ≤ (a (elimInr47 hn): ℝ) * natBd p (elimInr47 hn) :=
        mul_nonneg (Nat.cast_nonneg _) (valPos16 (p := p) _).le
      have h2: lam * idlEqP p arRoth32 a ≤ lam * ν := mul_le_mul_of_nonneg_left ha2Aux.le hlam
      linarith
    · rintro a ⟨ha, -⟩ b ⟨hb, -⟩ hab
      exact aEqB61 hn ha hb hab
  have h2 := finsuppLeCard hw hT
  rw [cardEqMul hn, lam43] at h2
  refine (Nat.cast_le.2 h1).trans (h2.trans ?_)
  have hS: 0 ≤ ∑ s, lamInr p n lam s := Finset.sum_nonneg fun s _ => (hw s).le
  have hl1Aux: 0 < 1 + lam := by linarith
  have hP: 0 < ∏ s, natBd p (elimInr59 (n := n) s) := Finset.prod_pos fun s _ => valPos16 (p := p) _
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (by linarith) (by linarith [lamBd50 (p := p) hn hlam]) _
/-- 取多项式法中的和 -/
def finsuppSingle27 (p: ℕ) (hn: 1 ≤ n) (e: ℕ) (b: (Fin n ⊕ Fin (n - 1)) →₀ ℕ): ProjH (arRoth2 n) :=
  Finsupp.single (elimInr47 hn) (e * p^(n - 1) - ∑ s, b s * p^(elimInr59 s).1.2)
      + Finsupp.mapDomain elimInr59 b
omit [Fact p.Prime] in
/-- 改写求finsuppSingle27的值 -/
theorem finsuppSingleE8 (hn: 1 ≤ n) (e: ℕ) (b: (Fin n ⊕ Fin (n - 1)) →₀ ℕ)
    (s: Fin n ⊕ Fin (n - 1)): finsuppSingle27 p hn e b (elimInr59 s) = b s := by
  rw [finsuppSingle27, Finsupp.add_apply, Finsupp.single_eq_of_ne (elimInrNe hn s), zero_add]
  exact Finsupp.mapDomain_apply_of_injective injInr8 b s
omit [Fact p.Prime] in
/-- 将finsuppSingle27化为差 -/
theorem finsuppSingleEqInr (hn: 1 ≤ n) (e: ℕ) (b: (Fin n ⊕ Fin (n - 1)) →₀ ℕ) :
    finsuppSingle27 p hn e b (elimInr47 hn) = e * p^(n - 1) - ∑ s, b s * p^(elimInr59 s).1.2 := by
  rw [finsuppSingle27, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨s, hs⟩; exact elimInrNe hn s hs), add_zero]
/-- 逐项，将idlEqP值化为e -/
theorem finsuppEqE (hn: 1 ≤ n) (e: ℕ) (b: (Fin n ⊕ Fin (n - 1)) →₀ ℕ)
    (hb: Finsupp.weight (fun s => natBd p (elimInr59 s)) b < e): idlEqP p 1
        (finsuppSingle27 p hn e b) = e := by
  have hp: (0: ℝ) < p := by exact_mod_cast (Fact.out: p.Prime).pos
  have hpn: (p: ℝ)^n = p * (p: ℝ)^(n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have key: ∑ s, (b s: ℝ) * natBd p (elimInr59 s) =
      p * ((∑ s, b s * p^(elimInr59 s).1.2: ℕ): ℝ) / (p: ℝ)^n := by
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    show (b s: ℝ) * ((p: ℝ)^((elimInr59 s).1.2 + 1) / (p: ℝ)^n) = _
    rw [pow_succ]
    ring
  rw [finsuppEqInl, key] at hb
  have hM: ∑ s, b s * p^(elimInr59 s).1.2 ≤ e * p^(n - 1) := by
    have h1 := (div_lt_iff₀ (pow_pos hp n)).1 hb
    rw [hpn] at h1
    have h2: (p: ℝ) * ((∑ s, b s * p^(elimInr59 s).1.2: ℕ): ℝ) < p *
        ((e: ℝ) * (p: ℝ)^(n - 1)) := by
      linarith
    exact_mod_cast (lt_of_mul_lt_mul_left h2 hp.le).le
  rw [elimInr11 hn 1, finsuppSingleEqInr]
  simp only [finsuppSingleE8, Pi.one_apply, one_mul]
  rw [key, Nat.cast_sub hM, elimInrEqPow4, hpn]
  push_cast
  field_simp
  ring
/-- 用基数控制连乘 -/
theorem facInr (hn: 1 ≤ n) (e: ℕ) (he: 0 < e) :
    (e: ℝ)^(2 * n - 1) / ((2 * n - 1).factorial * ∏ s, natBd p (elimInr59 (n := n) s)) ≤
      (arRoth36 p n e).ncard := by
  have hw: ∀ s, 0 < natBd p (elimInr59 (n := n) s) := fun s => valPos16 (p := p) _
  have h1 := cardLeFinsupp hw (T := (e: ℝ)) (by exact_mod_cast he)
  rw [cardEqMul hn] at h1
  refine h1.trans (Nat.cast_le.2 ?_)
  refine Set.ncard_le_ncard_of_injOn (finsuppSingle27 p hn e) (fun b hb => finsuppEqE hn e b hb) ?_
    ((depBd4 (p := p) (dep := arRoth2 n) (e: ℝ)).subset fun a (ha: idlEqP p 1 a = e) => ha.le)
  intro b _ b' _ h
  ext s
  rw [← finsuppSingleE8 (p := p) hn e b s, h, finsuppSingleE8]
/-- 用基数控制乘d的积 -/
theorem ncardBd (hn: 1 ≤ n) {d e ν: ℕ} {lam: ℝ} (he: 0 < e) (hlam: 0 ≤ lam)
    (h: (d: ℝ) * ((e: ℝ) + lam * ν + 2 * (2 + lam))^(2 * n) < (1 + lam)^n * (e: ℝ) ^
        (2 * n)) :
    d * (arRoth74 p n e ν).ncard < (arRoth36 p n e).ncard := by
  have hupAux := ncardLeLam2 (p := p) hn hlam e ν
  have hlowAux := facInr (p := p) hn e he
  obtain ⟨E, hE⟩: ∃ E, E = (e: ℝ) + lam * ν + 2 * (2 + lam) := ⟨_, rfl⟩
  rw [← hE] at h hupAux
  have heAux: (0: ℝ) < e := by exact_mod_cast he
  have heE: (e: ℝ) ≤ E := by
    have := mul_nonneg hlam (Nat.cast_nonneg (α := ℝ) ν)
    linarith
  have hEpos: 0 < E := heAux.trans_le heE
  have hl1Aux: 0 < 1 + lam := by linarith
  have hN: 2 * n = (2 * n - 1) + 1 := by omega
  have h': (d: ℝ) * E^(2 * n - 1) < (1 + lam)^n * (e: ℝ)^(2 * n - 1) := by
    rw [hN, pow_succ, pow_succ] at h
    have h2: (1 + lam)^n * (e: ℝ)^(2 * n - 1) * e ≤ (1 + lam)^n * (e: ℝ) ^
        (2 * n - 1) * E :=
      mul_le_mul_of_nonneg_left heE (mul_nonneg (pow_pos hl1Aux n).le (pow_nonneg heAux.le _))
    have h3: (d: ℝ) * E^(2 * n - 1) * E < (1 + lam)^n * (e: ℝ)^(2 * n - 1) * E :=
      calc (d: ℝ) * E^(2 * n - 1) * E = d * (E^(2 * n - 1) * E) := by ring
        _ < (1 + lam)^n * ((e: ℝ)^(2 * n - 1) * e) := h
        _ = (1 + lam)^n * (e: ℝ)^(2 * n - 1) * e := by ring
        _ ≤ _ := h2
    exact lt_of_mul_lt_mul_right h3 hEpos.le
  have hP: 0 < ∏ s, natBd p (elimInr59 (n := n) s) := Finset.prod_pos fun s _ => valPos16 (p := p) _
  have hF: (0: ℝ) < (2 * n - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hmid: (d: ℝ) *
      (E^(2 * n - 1) /
      ((2 * n - 1).factorial * ((1 + lam)^n * ∏ s, natBd p (elimInr59 (n := n) s)))) <
      (e: ℝ)^(2 * n - 1) / ((2 * n - 1).factorial * ∏ s, natBd p (elimInr59 (n := n) s)) := by
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h4 := mul_lt_mul_of_pos_right h' (mul_pos hF hP)
    nlinarith
  have hfin: ((d * (arRoth74 p n e ν).ncard: ℕ): ℝ) < (arRoth36 p n e).ncard := by
    push_cast
    exact (mul_le_mul_of_nonneg_left hupAux (Nat.cast_nonneg d)).trans_lt (hmid.trans_le hlowAux)
  exact_mod_cast hfin
end Count
/-- 推出PrVec36 n d e ν -/
theorem lam56: Lam27 := by
  intro n d e ν lam hn he hlam h
  exact hprim2 n d e ν fun p _ => ncardBd (p := p) hn he hlam h
end ExpBd.RothTheorem
end
end

/- P.M22415 -/
section
section
noncomputable section
namespace ExpBd.RothTheorem
open Arithmetic Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
/-- 化简证求得常数项为z l -/
theorem sfId51 (p: ℕ) [Fact p.Prime] {ι: Type} (n: ℕ) (hn: 1 ≤ n) (z: ι → ℤ)
    (l: ι) :
    ev (ResGeo.PFC p) (fun _: ι => n) (wittVec2 p (ResGeo.PFC p) z)
      ((aevalId p (fun _: ι => n) (ResGeo.PFC p) l).coeff 0) = (z l: ResGeo.PFC p) := by
  have hu: (aevalId p (fun _: ι => n) (ResGeo.PFC p) l).coeff 0 =
      X (⟨(l, 0), hn⟩: inrE (fun _: ι => n)) := by
    simp only [aevalId, WittVector.coeff_mk, dite_eq_left (show 0 < n from hn)]
    rfl
  rw [hu]
  exact (aeval_X _ _).trans
      (map_intCast (WittVector.constantCoeff (p := p) (R := ResGeo.PFC p)) (z l))
/-- 化简证ev非零 -/
theorem haveP9: PrMvP55 := by
  intro p _ n H F x y hn hxy
  have: CharP (ResGeo.PFC p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (ResGeo.PFC p)).injective p
  rw [map_pow, map_mul, grpOver, aeval_X, aeval_X, map_mul, map_pow, map_pow,
    sfId51 p n hn, sfId51 p n hn, ← mul_pow]
  refine pow_ne_zero _ (pow_ne_zero _ ?_)
  have hx: (matA65 F x y 0: ResGeo.PFC p) * (matA65 F x y 1: ResGeo.PFC p) =
      ((x * y: ℤ): ResGeo.PFC p) := by
    simp [matA65]
  rw [hx]
  intro h0
  exact hxy ((CharP.intCast_eq_zero_iff (ResGeo.PFC p) p (x * y)).1 h0)
end ExpBd.RothTheorem
end
end
end

/- P.M53972 -/
section
noncomputable section
namespace ExpBd.RothTheorem.SumWittMul
open APF APF.PPM.WCP MvPolynomial
section Ideal
variable {p: ℕ} {S: Type} [CommRing S] {n: ℕ}
/-- 用权重定义lexA -/
def lexA (p n: ℕ) (a: ProjH (fun _: Unit => n)): ℕ :=
  Finsupp.weight (fun v: inrE (fun _: Unit => n) => p^v.1.2) a
/-- 用幂定义prodCoeff2 -/
def prodCoeff2 (n: ℕ) (f: WittVector p S) (a: ProjH (fun _: Unit => n)): S :=
    a.prod fun v e => f.coeff v.1.2^e
/-- 取所给向量张成的子模 -/
def ideal25 (n: ℕ) (f: WittVector p S) (w: ℕ): Ideal S :=
  Submodule.span S {r | ∃ a, w ≤ lexA p n a ∧ r = prodCoeff2 n f a}
/-- 证明lexA保持加法 -/
theorem lexE (a b: ProjH (fun _: Unit => n)) :
    lexA p n (a + b) = lexA p n a + lexA p n b := by
  unfold lexA; exact map_add _ a b
/-- 将lexA值化为e*p^v.1.2 -/
theorem lexEqPow (v: inrE (fun _: Unit => n)) (e: ℕ) :
    lexA p n (Finsupp.single v e) = e * p^v.1.2 := by
  unfold lexA
  rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), smul_eq_mul]
/-- 将prodCoeff2化为积 -/
theorem prodCoeff (f: WittVector p S) (a b: ProjH (fun _: Unit => n)) :
    prodCoeff2 n f (a + b) = prodCoeff2 n f a * prodCoeff2 n f b :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)
/-- 推出prodCoeff2 n f 0=1 -/
theorem prodEqOne (f: WittVector p S): prodCoeff2 n f 0 = 1 := Finsupp.prod_zero_index
/-- 将prodCoeff2化为幂 -/
theorem prodEqCoeff (f: WittVector p S) (v: inrE (fun _: Unit => n)) (e: ℕ) :
    prodCoeff2 n f (Finsupp.single v e) = f.coeff v.1.2^e :=
  Finsupp.prod_single_index (pow_zero _)
/-- 化简证x属于ideal25 -/
theorem xIdeal2 (f: WittVector p S) (x: S): x ∈ ideal25 (p := p) n f 0 := by
  have h1: (1: S) ∈ ideal25 (p := p) n f 0 :=
      Submodule.subset_span ⟨0, Nat.zero_le _, (prodEqOne f).symm⟩
  simpa using Ideal.mul_mem_left _ x h1
/-- 用ideal25 n f w控制ideal25 -/
theorem ideal39 (f: WittVector p S) {w w': ℕ} (h: w ≤ w') :
    ideal25 (p := p) n f w' ≤ ideal25 n f w :=
  Submodule.span_mono fun _ ⟨a, ha, hr⟩ => ⟨a, le_trans h ha, hr⟩
/-- f.coeff j^e属于ideal25 -/
theorem coeffIdeal (f: WittVector p S) {j: ℕ} (hj: j < n) (e: ℕ) :
    f.coeff j^e ∈ ideal25 (p := p) n f (e * p^j) :=
  Submodule.subset_span
      ⟨Finsupp.single ⟨((), j), hj⟩ e, (lexEqPow (p := p) ⟨((), j), hj⟩ e).ge,
    (prodEqCoeff f ⟨((), j), hj⟩ e).symm⟩
/-- 整数运算证x*y属于ideal25 -/
theorem idealSm (f: WittVector p S) {w w': ℕ} {x y: S} (hx: x ∈ ideal25 (p := p) n f w)
    (hy: y ∈ ideal25 (p := p) n f w'): x * y ∈ ideal25 (p := p) n f (w + w') := by
  refine Submodule.span_induction (p := fun x _ => x * y ∈ ideal25 (p := p) n f (w + w')) ?_ ?_
      ?_ ?_ hx
  · rintro _ ⟨a, ha, rfl⟩
    refine Submodule.span_induction
        (p := fun y _ => prodCoeff2 n f a * y ∈ ideal25 (p := p) n f (w + w'))
      ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨b, hb, rfl⟩
      exact Submodule.subset_span ⟨a + b, by rw [lexE]; omega, (prodCoeff f a b).symm⟩
    · simp
    · intro y z _ _ h1 h2; rw [mul_add]; exact add_mem h1 h2
    · intro r y _ h; rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ r h
  · simp
  · intro x z _ _ h1 h2; rw [add_mul]; exact add_mem h1 h2
  · intro r x _ h; rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ r h
/-- 对k归纳证x^k属于ideal25 -/
theorem idealZeroMul (f: WittVector p S) {w: ℕ} {x: S} (hx: x ∈ ideal25 (p := p) n f w)
    (k: ℕ) :
    x^k ∈ ideal25 (p := p) n f (k * w) := by
  induction k with
  | zero => rw [zero_mul]; exact xIdeal2 f _
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact idealSm f ih hx
/-- 对s归纳证连乘属于和式 -/
theorem idealInd {ι: Type} (f: WittVector p S) (s: Finset ι) (g: ι → S) (w: ι → ℕ)
    (h: ∀ i ∈ s, g i ∈ ideal25 (p := p) n f (w i)): ∏ i ∈ s, g i ∈ ideal25 (p := p) n f
        (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using xIdeal2 (p := p) (n := n) f 1
  | insert c s hc ih =>
    rw [Finset.prod_insert hc, Finset.sum_insert hc]
    exact idealSm f (h c (Finset.mem_insert_self c s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
variable [Fact p.Prime]
/-- 逐项，将积写作lexA值 -/
theorem powEqLex (hn: 1 ≤ n) (a: ProjH (fun _: Unit => n)) :
    idlEqP p (1: Unit → ℝ) a * (p: ℝ)^(n - 1) = (lexA p n a: ℝ) := by
  obtain ⟨m, rfl⟩: ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp: (p: ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out: p.Prime).ne_zero
  unfold idlEqP lexA
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_mul,
      Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only
      [natBd, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow,
      Nat.add_sub_cancel]
  field_simp
  ring
/-- 反证，把idealDep2化为ideal25 -/
theorem depEqIdeal {ι: Type} {K: Type} [Field K] {dep: ι → ℕ} (hn: 1 ≤ n)
    (f: WittVector p (psIdl K dep))
    (t: ℕ): idealDep2 p K dep n f t = ideal25 n f (t * p^(n - 1)) := by
  classical
  have hpos: (0: ℝ) < (p: ℝ)^(n - 1) :=
    pow_pos (Nat.cast_pos.mpr (Fact.out: p.Prime).pos) _
  have hdegAux: ∀ a: ProjH (fun _: Unit => n), (t: ℝ) ≤ idlEqP p 1 a ↔ t * p ^
      (n - 1) ≤ lexA p n a := by
    intro a
    have h := powEqLex (p := p) hn a
    constructor
    · intro ht
      have := mul_le_mul_of_nonneg_right ht hpos.le
      rw [h] at this
      exact_mod_cast this
    · intro hw
      by_contra hlt
      push Not at hlt
      have := mul_lt_mul_of_pos_right hlt hpos
      rw [h] at this
      have hw': ((t * p^(n - 1): ℕ): ℝ) ≤ lexA p n a := by exact_mod_cast hw
      push_cast at hw'
      linarith
  have htRank: ∀ a: ProjH (fun _: Unit => n), ev K (fun _: Unit => n) (fun _ => f)
      (monomial a 1) = prodCoeff2 n f a := by
    intro a
    rw [ev, aeval_monomial, map_one, one_mul]
    rfl
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    intro r hr
    obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.mp hr
    rw [AlgHom.toLinearMap_apply]
    have hP': P ∈ Submodule.span K
        ((fun a => monomial a (1: K)) '' {a | (t: ℝ) ≤ idlEqP p 1 a}) := by
      rw [← restrictSupport_eq_span]; exact hP
    refine Submodule.span_induction
        (p := fun P _ => ev K (fun _: Unit => n) (fun _ => f) P ∈ ideal25 n f
      (t * p^(n - 1))) ?_ ?_ ?_ ?_ hP'
    · rintro _ ⟨a, ha, rfl⟩
      rw [htRank]
      exact Submodule.subset_span ⟨a, (hdegAux a).mp ha, rfl⟩
    · simp
    · intro x y _ _ h1 h2; rw [map_add]; exact add_mem h1 h2
    · intro c x _ h; rw [map_smul]; exact Submodule.smul_of_tower_mem _ c h
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, ha, rfl⟩
    refine Ideal.subset_span (Submodule.mem_map.mpr ⟨monomial a 1, ?_, ?_⟩)
    · show monomial a 1 ∈ restrictSupport K {a | (t: ℝ) ≤ idlEqP p 1 a}
      rw [restrictSupport_eq_span]
      exact Submodule.subset_span ⟨a, (hdegAux a).mpr ha, rfl⟩
    · rw [AlgHom.toLinearMap_apply, htRank]
end Ideal
section Transfer
variable {p: ℕ} [Fact p.Prime] {S: Type} [CommRing S] [CharP S p] {n: ℕ}
/-- 对j归纳证积属于ideal25 -/
theorem coeffIdeal4 (l U: WittVector p S) {j: ℕ} (hj: j < n) :
    U.coeff 0^((j + 1) * p^j) * l.coeff j ∈ ideal25 n (l * U) (p^j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  have hF: (l * U).coeff j ∈ ideal25 n (l * U) (p^j) := by
    simpa using coeffIdeal (l * U) hj 1
  have hlowAux: ∀ a ∈ wittWittMul p j, U.coeff 0^(j * p^j) *
      evalUncurry l U a ((WittVector.wittMul p j).coeff a) ∈ ideal25 n (l * U) (p^j) := by
    intro a ha
    rw [wittWittMul, Finset.mem_filter] at ha
    have hw := suppEqPow p ha.1
    have hu: U.coeff 0^(j * p^j) = ∏ x ∈ a.support,
        (U.coeff 0^(j * ar79 p 0 x))^a x := by
      rw [← hw, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [← pow_mul]
      congr 1
      ring
    rw [evalUncurry, aeval_monomial, Finsupp.prod, hu, mul_left_comm, ← Finset.prod_mul_distrib]
    refine Ideal.mul_mem_left _ _ ?_
    have hmem := idealInd (n := n) (l * U) a.support
      (fun x => (U.coeff 0^(j * ar79 p 0 x))^a x
          * Function.uncurry ![l.coeff, U.coeff] x^a x)
      (fun x => a x * ar79 p 0 x) fun x hx => ?_
    · rwa [hw] at hmem
    rw [← mul_pow]
    refine idealZeroMul _ ?_ (a x)
    obtain ⟨b, i⟩ := x
    have hb: b = 0 ∨ b = 1 := by fin_cases b <;> simp
    rcases hb with rfl | rfl
    · have hai: a (0, i) ≠ 0 := Finsupp.mem_support_iff.mp hx
      have hpi: p^i ≤ a (0, i) * p^i := by
        simpa using Nat.mul_le_mul_right (p^i) (Nat.one_le_iff_ne_zero.mpr hai)
      have hij: i ≤ j := iLeJ p (le_trans hpi (powBd419 p ha.1 hai))
      have hij': i < j := lt_of_le_of_ne hij (fun h => hai (h ▸ ha.2))
      have hreAux: U.coeff 0^(j * ar79 p 0 (0, i)) * Function.uncurry ![l.coeff, U.coeff]
          (0, i) =
          U.coeff 0^((j - (i + 1)) * p^i) * (U.coeff 0^((i + 1) * p^i) * l.coeff i) := by
        rw [← mul_assoc, ← pow_add, ← add_mul, Nat.sub_add_cancel hij']
        simp [ar79]
      rw [hreAux, show ar79 p 0 (0, i) = p^i by simp [ar79]]
      exact Ideal.mul_mem_left _ _ (ih i hij' (lt_trans hij' hj))
    · exact xIdeal2 _ _
  have heq: U.coeff 0^((j + 1) * p^j) * l.coeff j = U.coeff 0^(j * p^j) * (l * U).coeff j -
      ∑ a ∈ wittWittMul p j, U.coeff 0^(j * p^j) * evalUncurry l U a
          ((WittVector.wittMul p j).coeff a) := by
    rw [coeff103 l U j, ← Finset.mul_sum, add_one_mul, pow_add]
    ring
  rw [heq]
  exact sub_mem (Ideal.mul_mem_left _ _ hF) (Ideal.sum_mem _ hlowAux)
/-- 选取b控制lexA p n b -/
theorem wLeLex (hn: 1 ≤ n) (w: ℕ) :
    ∀ k (a: ProjH (fun _: Unit => n)), lexA p n a = k → w ≤ k →
      ∃ b ≤ a, w ≤ lexA p n b ∧ lexA p n b < w + p^(n - 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro a hk hw
  by_cases hlt: k < w + p^(n - 1)
  · exact ⟨a, le_rfl, hk ▸ hw, hk ▸ hlt⟩
  have hp: 0 < p := (Fact.out: p.Prime).pos
  have hN: 0 < p^(n - 1) := pow_pos hp _
  have ha: a ≠ 0 := by
    rintro rfl
    have: lexA p n (0: ProjH (fun _: Unit => n)) = 0 :=
        by unfold lexA; exact map_zero _
    omega
  obtain ⟨v, hvAux⟩ := Finsupp.support_nonempty_iff.mpr ha
  have hle: Finsupp.single v 1 ≤ a := Finsupp.single_le_iff.mpr
    (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hvAux))
  have hsplit: lexA p n a = lexA p n (a - Finsupp.single v 1) + p^v.1.2 := by
    conv_lhs => rw [← tsub_add_cancel_of_le hle]
    rw [lexE, lexEqPow, one_mul]
  have hv1: p^v.1.2 ≤ p^(n - 1) := Nat.pow_le_pow_right hp
      (by have h := v.2; change v.1.2 < n at h; omega)
  have hv0Aux: 0 < p^v.1.2 := pow_pos hp _
  obtain ⟨b, hb, hb1, hb2⟩ := ih _ (by omega) (a - Finsupp.single v 1) rfl (by omega)
  exact ⟨b, le_trans hb tsub_le_self, hb1, hb2⟩
/-- 整数运算证积属于ideal25 -/
theorem coeffIdeal2 (hn: 1 ≤ n) (l U: WittVector p S) (t: ℕ) {Q: S}
    (hQ: Q ∈ ideal25 n l (t * p^(n - 1))) :
    U.coeff 0^(n * p^(n - 1) * (t + 1)) * Q ∈ ideal25 n (l * U) (t * p^(n - 1)) := by
  have hcoord: ∀ i, i < n → U.coeff 0^(n * p^i) * l.coeff i ∈ ideal25 n (l * U) (p^i) := by
    intro i hi
    have h := coeffIdeal4 l U hi
    have: U.coeff 0^(n * p^i) * l.coeff i =
        U.coeff 0^((n - (i + 1)) * p^i) * (U.coeff 0^((i + 1) * p^i) * l.coeff i) := by
      rw [← mul_assoc, ← pow_add, ← add_mul, Nat.sub_add_cancel (by omega: i + 1 ≤ n)]
    rw [this]
    exact Ideal.mul_mem_left _ _ h
  have hmonAux: ∀ b: ProjH (fun _: Unit => n),
      U.coeff 0^(n * lexA p n b) * prodCoeff2 n l b ∈ ideal25 n (l * U)
          (lexA p n b) := by
    intro b
    have hw: lexA p n b = ∑ v ∈ b.support, b v * p^v.1.2 := by
      unfold lexA
      rw [Finsupp.weight_apply, Finsupp.sum]
      simp only [smul_eq_mul]
    have hm := idealInd (n := n) (l * U) b.support
      (fun v => (U.coeff 0^(n * p^v.1.2) * l.coeff v.1.2)^b v) (fun v => b v * p^v.1.2)
      fun v _ => idealZeroMul _ (hcoord v.1.2 v.2) (b v)
    rw [← hw] at hm
    convert hm using 1
    rw [prodCoeff2, Finsupp.prod, hw, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum,
        ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [mul_pow, ← pow_mul]
    congr 2
    ring
  refine Submodule.span_induction
    (p := fun x _ => U.coeff 0^(n * p^(n - 1) * (t + 1)) * x ∈ ideal25 n (l * U)
        (t * p^(n - 1)))
    ?_ ?_ ?_ ?_ hQ
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hb1, hb2⟩ := wLeLex (p := p) hn _ _ a rfl ha
    have hab: prodCoeff2 n l a = prodCoeff2 n l b * prodCoeff2 n l (a - b) := by
      rw [← prodCoeff, add_tsub_cancel_of_le hb]
    have coeff53: lexA p n b ≤ p^(n - 1) * (t + 1) := by
      have: p^(n - 1) * (t + 1) = t * p^(n - 1) + p^(n - 1) := by ring
      rw [this]; exact hb2.le
    have hexpAux: n * lexA p n b ≤ n * p^(n - 1) * (t + 1) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left n coeff53
    have: U.coeff 0^(n * p^(n - 1) * (t + 1)) * prodCoeff2 n l a =
        (U.coeff 0^(n * p^(n - 1) * (t + 1) - n * lexA p n b) * prodCoeff2 n l (a - b)) *
          (U.coeff 0^(n * lexA p n b) * prodCoeff2 n l b) := by
      rw [hab]
      calc _ = U.coeff 0 ^
          (n * p^(n - 1) * (t + 1) - n * lexA p n b + n * lexA p n b) *
            (prodCoeff2 n l b * prodCoeff2 n l (a - b)) := by rw [Nat.sub_add_cancel hexpAux]
        _ = _ := by rw [pow_add]; ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (ideal39 _ hb1 (hmonAux b))
  · simp
  · intro x y _ _ h1 h2; rw [mul_add]; exact add_mem h1 h2
  · intro r x _ h; rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ r h
end Transfer
end ExpBd.RothTheorem.SumWittMul
end
end

/- P.M47548 -/
section
section
noncomputable section
namespace ExpBd.RothTheorem.SumWittMul
open APF APF.PPM.WCP MvPolynomial
section ContainsSpecialLinearTopCondition
variable {p: ℕ} [Fact p.Prime] {S: Type} [CommRing S] {n: ℕ}
omit [Fact (Nat.Prime p)] in
/-- 归纳得∏i,v i^e i∈ideal25 n f (s*N) -/
theorem sumIdeal {d: ℕ} (f: WittVector p S) (N: ℕ) (v: Fin d → S)
    (hvAux: ∀ i k, i ≠ k → v i * v k ∈ ideal25 n f N) :
    ∀ (s: ℕ) (e: Fin d → ℕ), 2 * s ≤ ∑ i, e i → (∀ i, e i + s ≤ ∑ i, e i) →
      ∏ i, v i^e i ∈ ideal25 n f (s * N) := by
  intro s
  induction s with
  | zero => intro e _ _; rw [zero_mul]; exact xIdeal2 _ _
  | succ s ih =>
    intro e h2 hmax
    classical
    obtain ⟨i0, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := e) (by omega)
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ e ⟨i0, Finset.mem_univ _⟩
    have hrestA := Finset.sum_erase_add Finset.univ e (Finset.mem_univ i)
    obtain ⟨k, hk, hk0Aux⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ.erase i) (f := e)
      (by have := hmax i; omega)
    have hki: k ≠ i := Finset.ne_of_mem_erase hk
    have mvPolynomialOptionEquivPolynomial: 1 ≤ e k := Nat.one_le_iff_ne_zero.mpr hk0Aux
    have heiAux: 1 ≤ e i := le_trans mvPolynomialOptionEquivPolynomial (hi k (Finset.mem_univ k))
    set e': Fin d → ℕ := fun m => e m - (if m = i then 1 else 0) -
        (if m = k then 1 else 0) with heAux
    have hsplit: ∀ m, e m = e' m + (if m = i then 1 else 0) + (if m = k then 1 else 0) := by
      intro m
      simp only [heAux]
      by_cases h1: m = i
      · have h2: m ≠ k := fun h => hki (h ▸ h1)
        have: 1 ≤ e m := h1 ▸ heiAux
        rw [ite_eq_left h1, ite_eq_right h2]; omega
      · by_cases h2: m = k
        · have: 1 ≤ e m := h2 ▸ mvPolynomialOptionEquivPolynomial
          rw [ite_eq_right h1, ite_eq_left h2]; omega
        · rw [ite_eq_right h1, ite_eq_right h2]; omega
    have hsum: ∑ m, e m = ∑ m, e' m + 1 + 1 := by
      rw [Finset.sum_congr rfl fun m _ => hsplit m, Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hprodA: ∏ m, v m^e m = (v i * v k) * ∏ m, v m^e' m := by
      have h: ∀ m, v m^e m =
          v m^e' m * ((if m = i then v m else 1) * (if m = k then v m else 1)) := by
        intro m
        rw [hsplit m, pow_add, pow_add, mul_assoc]
        congr 2 <;> split_ifs <;> simp
      rw [Finset.prod_congr rfl fun m _ => h m, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_ite_eq', Finset.prod_ite_eq']
      simp only [Finset.mem_univ, ite_true]
      ring
    have h2': 2 * s ≤ ∑ m, e' m := by omega
    have hmax': ∀ m, e' m + s ≤ ∑ m, e' m := by
      intro m
      have hm := hsplit m
      have hmm := hmax m
      by_cases h1: m = i
      · have h2: m ≠ k := fun h => hki (h ▸ h1)
        rw [ite_eq_left h1, ite_eq_right h2] at hm; omega
      · by_cases h2: m = k
        · rw [ite_eq_right h1, ite_eq_left h2] at hm; omega
        · rw [ite_eq_right h1, ite_eq_right h2] at hm
          have h3: e m + e i + e k ≤ ∑ x, e x := by
            have hsub: ({m, i, k}: Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
            have := Finset.sum_le_sum_of_subset (f := e) hsub
            rwa [Finset.sum_insert (by simp [h1, h2]), Finset.sum_pair hki.symm, ← add_assoc]
                at this
          have := hi m (Finset.mem_univ m)
          omega
    rw [hprodA, show (s + 1) * N = N + s * N by ring]
    exact idealSm f (hvAux i k hki.symm) (ih e' h2' hmax')
/-- 对M归纳证幂属于张成空间 -/
theorem sumEqProd10 {d: ℕ} (w: Fin d → S) (M: ℕ) :
    (∑ i, w i)^M ∈ Ideal.span {z | ∃ e: Fin d → ℕ, ∑ i, e i = M ∧ z = ∏ i, w i^e i} := by
  classical
  induction M with
  | zero => exact Ideal.subset_span ⟨0, by simp, by simp⟩
  | succ M ih =>
    rw [pow_succ, Finset.mul_sum]
    refine Ideal.sum_mem _ fun i _ => ?_
    refine Submodule.span_induction (p := fun z _ =>
      z * w i ∈ Ideal.span {z | ∃ e: Fin d → ℕ, ∑ i, e i = M + 1 ∧ z = ∏ i, w i^e i}) ?_ ?_
          ?_ ?_ ih
    · rintro _ ⟨e, he, rfl⟩
      refine Ideal.subset_span ⟨e + Pi.single i 1, ?_, ?_⟩
      · simp [Finset.sum_add_distrib, he]
      · simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
        congr 1
        rw [Finset.prod_eq_single i (fun m _ hm => by rw [Pi.single_eq_of_ne hm, pow_zero])
            (by simp),
          Pi.single_eq_same, pow_one]
    · simp
    · intro x y _ _ h1 h2; rw [add_mul]; exact add_mem h1 h2
    · intro r x _ h; rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ r h
end ContainsSpecialLinearTopCondition
/-- 反证证y^(s.card-1)属于张成空间 -/
theorem cardIdeal2 {K: Type} [Field K] {S: Type} [CommRing S] [Algebra K S]
    {ι: Type}
    [DecidableEq ι] (a b: ι → K) (x y: S) (s: Finset ι) (hs: s.Nonempty)
    (hab: ∀ i ∈ s, ∀ k ∈ s, i ≠ k → a i * b k - a k * b i ≠ 0) :
    y^(s.card - 1) ∈ Ideal.span ((fun i => ∏ k ∈ s.erase i,
      (algebraMap K S (a k) * x + algebraMap K S (b k) * y)) '' (s: Set ι)) := by
  revert hs hab
  refine Finset.induction_on s (fun hs => absurd hs Finset.not_nonempty_empty) ?_
  intro c s hc ih hs hab
  set L: ι → S := fun k => algebraMap K S (a k) * x + algebraMap K S (b k) * y with hL
  rcases s.eq_empty_or_nonempty with rfl | hNeA
  · refine Ideal.subset_span ⟨c, by simp, ?_⟩
    simp
  have ih' := ih hNeA fun i hi k hk hik => hab i (Finset.mem_insert_of_mem hi) k
      (Finset.mem_insert_of_mem hk) hik
  have hcard: (insert c s).card - 1 = s.card - 1 + 1 := by
    have h1: (insert c s).card = s.card + 1 := by simp [hc]
    have := Finset.card_pos.mpr hNeA
    omega
  rw [hcard, pow_succ']
  refine Submodule.span_induction
      (p := fun z _ => y * z ∈ Ideal.span ((fun i => ∏ k ∈ (insert c s).erase i, L k) ''
    ((insert c s: Finset ι): Set ι))) ?_ ?_ ?_ ?_ ih'
  · rintro _ ⟨i, hi, rfl⟩
    have hi: i ∈ s := hi
    have hci: c ≠ i := fun h => hc (h ▸ hi)
    have hdetAux: a i * b c - a c * b i ≠ 0 :=
      hab i (Finset.mem_insert_of_mem hi) c (Finset.mem_insert_self c s) hci.symm
    have key: algebraMap K S (a i) * L c - algebraMap K S (a c) * L i = algebraMap K S
        (a i * b c - a c * b i) * y := by
      simp only [hL, map_sub, map_mul]
      ring
    have h1: L c * ∏ k ∈ s.erase i, L k = ∏ k ∈ (insert c s).erase i, L k := by
      rw [Finset.erase_insert_of_ne hci, Finset.prod_insert
          (fun h => hc (Finset.mem_of_mem_erase h))]
    have h2: L i * ∏ k ∈ s.erase i, L k = ∏ k ∈ (insert c s).erase c, L k := by
      rw [Finset.erase_insert hc, Finset.mul_prod_erase s L hi]
    have hy: y * ∏ k ∈ s.erase i, L k = algebraMap K S (a i * b c - a c * b i)⁻¹ *
        (algebraMap K S (a i) * (L c * ∏ k ∈ s.erase i, L k) -
          algebraMap K S (a c) * (L i * ∏ k ∈ s.erase i, L k)) := by
      rw [← mul_assoc, ← mul_assoc, ← sub_mul, key, ← mul_assoc, ← mul_assoc, ← map_mul,
          inv_mul_cancel₀ hdetAux,
        map_one, one_mul]
    show y * ∏ k ∈ s.erase i, L k ∈ _
    rw [hy, h1, h2]
    refine Ideal.mul_mem_left _ _ (sub_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, ?_, rfl⟩))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨c, ?_, rfl⟩)))
    · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)
    · exact Finset.mem_coe.mpr (Finset.mem_insert_self c s)
  · simp
  · intro u v _ _ h1 h2; rw [mul_add]; exact add_mem h1 h2
  · intro r u _ h; rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ r h
/-- 将系数展开为连乘 -/
theorem coeffE53 {p: ℕ} [Fact p.Prime] {S: Type} [CommRing S] {ι: Type} [DecidableEq ι]
    (s: Finset ι) (f: ι → WittVector p S): (∏ i ∈ s, f i).coeff 0 = ∏ i ∈ s, (f i).coeff 0 := by
  refine Finset.induction_on s (by simp) fun c s hc ih => ?_
  rw [Finset.prod_insert hc, Finset.prod_insert hc, WittVector.mul_coeff_zero, ih]
end ExpBd.RothTheorem.SumWittMul
namespace ExpBd.RothTheorem
open APF APF.PPM.WCP MvPolynomial SumWittMul
/-- 环化简证积属于idealDep2 -/
theorem haveP11: PrVec32 := by
  intro p _ n d t α β Q _ hn hd _ hind _ hQ
  classical
  have: CharP (ResGeo.PFC p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (ResGeo.PFC p)).injective p
  have: CharP (psIdl (ResGeo.PFC p) (arRoth2 n)) p :=
    charP_of_injective_algebraMap
        (algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p) (arRoth2 n))).injective p
  have hn0Aux: 0 < n := hn
  obtain ⟨l, hl⟩: ∃ l: Fin d → WittVector p (psIdl (ResGeo.PFC p) (arRoth2 n)),
      l = fun i => wittSF p n (α i) (β i) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩: ∃ U: Fin d → WittVector p (psIdl (ResGeo.PFC p) (arRoth2 n)),
      ∀ i, U i = ∏ k ∈ Finset.univ.erase i, l k := ⟨_, fun _ => rfl⟩
  obtain ⟨u, hu⟩: ∃ u: Fin d → psIdl (ResGeo.PFC p) (arRoth2 n), ∀ i, u i = (U i).coeff 0 :=
      ⟨_, fun _ => rfl⟩
  have hFUImpl: ∀ i, l i * U i = ∏ i, l i := by
    intro i; rw [hU i]; exact Finset.mul_prod_erase _ _ (Finset.mem_univ i)
  have hQ': ∀ i, Q ∈ ideal25 n (l i) (t * p^(n - 1)) := by
    intro i; rw [← depEqIdeal hn, hl]; exact hQ i
  have hgoal: ∏ i, wittSF p n (α i) (β i) = ∏ i, l i := by rw [hl]
  rw [hgoal, depEqIdeal hn]
  have htrAux: ∀ i, u i^(n * p^(n - 1) * (t + 1)) * Q ∈ ideal25 n (∏ i, l i)
      (t * p^(n - 1)) := by
    intro i
    have := coeffIdeal2 hn (l i) (U i) t (hQ' i)
    rwa [hFUImpl i, ← hu i] at this
  have pair27: ∀ i k, i ≠ k → u i^p^(n - 1) * u k^p^(n - 1) ∈ ideal25 n (∏ i, l i)
      (p^(n - 1)) := by
    intro i k hik
    have injRingHom: k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
    have hW: U i * U k = (∏ i, l i) * ∏ m ∈ (Finset.univ.erase i).erase k, l m := by
      rw [hU i, ← Finset.mul_prod_erase _ _ injRingHom, ← hFUImpl k]
      ring
    rw [← mul_pow, hu i, hu k, ← WittVector.mul_coeff_zero, hW, WittVector.mul_coeff_zero, mul_pow]
    exact Ideal.mul_mem_right _ _
        (by simpa using coeffIdeal (n := n) (∏ i, l i) hn0Aux (p^(n - 1)))
  have hAlgNeZero: ∀ i, (l i).coeff 0 =
      algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p) (arRoth2 n)) ((α i).coeff 0)
          * X ⟨((0: Fin 2), 0), hn0Aux⟩ +
        algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p) (arRoth2 n)) ((β i).coeff 0)
            * X ⟨((1: Fin 2), 0), hn0Aux⟩ := by
    intro i
    rw [hl]
    simp only
        [wittSF, aevalId, WittVector.add_coeff_zero, WittVector.mul_coeff_zero, WittVector.map_coeff,
      ]
    simp [arRoth2, hn0Aux]
  have hEq34: grpOver p (arRoth2 n) (ResGeo.PFC p) (X 1) = X ⟨((1: Fin 2), 0), hn0Aux⟩^p^(n - 1) := by
    simp [grpOver, aevalId, hn0Aux]
  have hdetAux: ∀ i ∈ (Finset.univ: Finset (Fin d)), ∀ k ∈ (Finset.univ: Finset (Fin d)), i ≠ k →
      (α i).coeff 0 * (β k).coeff 0 - (α k).coeff 0 * (β i).coeff 0 ≠ 0 := by
    intro i _ k _ hik
    have hsub: ∀ x y: WittVector p (ResGeo.PFC p), (x - y).coeff 0 = x.coeff 0 - y.coeff 0 :=
        fun x y => by
      rw [eq_sub_iff_add_eq, ← WittVector.add_coeff_zero, sub_add_cancel]
    have := hind i k hik
    rwa [hsub, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero] at this
  have hbasis := cardIdeal2 (S := psIdl (ResGeo.PFC p) (arRoth2 n)) (fun i => (α i).coeff 0)
    (fun i => (β i).coeff 0) (X ⟨((0: Fin 2), 0), hn0Aux⟩) (X ⟨((1: Fin 2), 0), hn0Aux⟩) Finset.univ
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ hdetAux
  rw [Finset.card_univ, Fintype.card_fin, Finset.coe_univ, Set.image_univ] at hbasis
  have hgen: (fun i => ∏ k ∈ Finset.univ.erase i,
      (algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p) (arRoth2 n)) ((α k).coeff 0)
          * X ⟨((0: Fin 2), 0), hn0Aux⟩ +
        algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p) (arRoth2 n)) ((β k).coeff 0)
            * X ⟨((1: Fin 2), 0), hn0Aux⟩)) = u := by
    funext i
    rw [hu i, hU i, coeffE53]
    exact Finset.prod_congr rfl fun k _ => (hAlgNeZero k).symm
  rw [hgen] at hbasis
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hbasis
  have hy: grpOver p (arRoth2 n) (ResGeo.PFC p) (X 1)^(d - 1) = ∑ i, r i^p^(n - 1) * u i^p ^
      (n - 1) := by
    rw [hEq34, pow_right_comm, ← hr, sum_pow_char_pow]
    simp only [smul_eq_mul, mul_pow]
  have hmonAux: ∀ e: Fin d → ℕ, ∑ i, e i = (n + 2) * (t + 1) →
      (∏ i, (u i^p^(n - 1))^e i) * Q ∈ ideal25 n (∏ i, l i) (t * p^(n - 1)) := by
    intro e he
    obtain ⟨c, hc⟩: ∃ c, c = n * (t + 1) := ⟨_, rfl⟩
    have hM: (n + 2) * (t + 1) = c + 2 * t + 2 := by rw [hc]; ring
    rw [hM] at he
    by_cases hbig: ∃ i, c ≤ e i
    · obtain ⟨i, hi⟩ := hbig
      have hsplit: (u i^p^(n - 1))^e i =
          (u i^p^(n - 1))^(e i - c) * u i^(n * p^(n - 1) * (t + 1)) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        rw [show n * p^(n - 1) * (t + 1) = p^(n - 1) * c by rw [hc]; ring, ← mul_add,
            Nat.sub_add_cancel hi]
      have hreAux: (∏ k, (u k^p^(n - 1))^e k) * Q =
          ((u i^p^(n - 1))^(e i - c) * ∏ k ∈ Finset.univ.erase i, (u k^p^(n - 1))^e k) *
            (u i^(n * p^(n - 1) * (t + 1)) * Q) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun k => (u k^p^(n - 1))^e k)
            (Finset.mem_univ i)]
        rw [hsplit]
        ring
      rw [hreAux]
      exact Ideal.mul_mem_left _ _ (htrAux i)
    · push Not at hbig
      refine Ideal.mul_mem_right _ _ (sumIdeal (∏ i, l i) (p^(n - 1))
        (fun i => u i^p^(n - 1)) pair27 t e (by omega) fun i => ?_)
      have := hbig i
      omega
  rw [mul_assoc (d - 1), pow_mul, hy]
  refine Submodule.span_induction (p := fun z _ => z * Q ∈ ideal25 n (∏ i, l i) (t * p^(n - 1)))
      ?_ ?_ ?_ ?_
    (sumEqProd10 (fun i => r i^p^(n - 1) * u i^p^(n - 1)) ((n + 2) * (t + 1)))
  · rintro _ ⟨e, he, rfl⟩
    simp only [mul_pow, Finset.prod_mul_distrib]
    rw [mul_assoc]
    exact Ideal.mul_mem_left _ _ (hmonAux e he)
  · simp
  · intro x y _ _ h1 h2; rw [add_mul]; exact add_mem h1 h2
  · intro a x _ h; rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ a h
end ExpBd.RothTheorem
end
end
end
/- P.M36574 -/
section
section
noncomputable section
namespace ExpBd.RothTheorem
open APF APF.PPM.WCP MvPolynomial
/-- 逐项证使系数与连乘相等 -/
theorem inlKey2: PrMvP52 := by
  intro p _ n d F hd hF hp hsq
  obtain ⟨α, β, hfac, hα, hαβ⟩ := coeffNeZero9 p d F hd hF hp hsq
  refine ⟨α, β, fun j _ => ?_, fun i => Or.inl (hα i), hαβ⟩
  have key: wittSF2 p n F = eval₂Hom
      (WittVector.map (algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p) (arRoth2 n))))
      (aevalId p (arRoth2 n) (ResGeo.PFC p))
          (MvPolynomial.map (Int.castRingHom (WittVector p (ResGeo.PFC p))) F) := by
    rw [wittSF2, coe_eval₂Hom, eval₂_map, aeval_def]
    congr 1
    exact RingHom.ext_int _ _
  have hallAux: wittSF2 p n F = ∏ i, wittSF p n (α i) (β i) := by
    rw [key, hfac, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    simp [wittSF]
  rw [hallAux]
end ExpBd.RothTheorem
end
end
end

/- P.M33124 -/
section
section
noncomputable section
namespace ExpBd.RothTheorem
open Arithmetic Arithmetic.Roth
/-- 反证得2*κ^2≤3*n*(κ-2)^2 -/
private theorem powBd626 {n: ℕ} {d κ: ℝ} (hd: 3 ≤ d) (hCardBd13: 2 ≤ κ)
    (lam90: d * (4 * (κ - 1))^n ≤ κ^(2 * n)): 2 * κ^2 ≤ 3 * n * (κ - 2)^2 := by
  have hValueNonneg_22: 0 < κ := by linarith
  have hvAux: 0 < κ^2 := by positivity
  set a: ℝ := (κ - 2)^2 / κ^2 with hAEqAdd_2
  have ha: 1 + -a = 4 * (κ - 1) / κ^2 := by
    rw [hAEqAdd_2]
    field_simp
    ring
  have ha1Aux: a ≤ 1 := by
    rw [hAEqAdd_2, div_le_one hvAux]
    nlinarith
  have hb := one_add_mul_le_pow (show -2 ≤ -a by linarith) n
  have hpowA: (1 + -a)^n = (4 * (κ - 1))^n / κ^(2 * n) := by
    rw [ha, div_pow, pow_mul]
  have hle: d * (1 + -a)^n ≤ 1 := by
    rw [hpowA, mul_div_assoc', div_le_one (by positivity)]
    exact lam90
  have hna: 2 ≤ 3 * (n * a) := by
    by_contra hc
    push Not at hc
    have h1: 0 ≤ 1 - n * a := by linarith
    have e1 := mul_le_mul_of_nonneg_left hb (show (0: ℝ) ≤ d by linarith)
    have e2 := mul_le_mul_of_nonneg_right hd h1
    linarith
  have hAtPrime: n * a * κ^2 = n * (κ - 2)^2 := by
    rw [hAEqAdd_2]
    field_simp
  nlinarith [mul_le_mul_of_nonneg_right hna hvAux.le]
/-- 用积控制乘d的积 -/
private theorem powBd34 {n: ℕ} {d κ e ν η: ℝ} (hn: 1 ≤ n) (hd: 3 ≤ d) (hCardBd13: 2 ≤ κ)
    (hStrictBd: κ < d) (lam90: d * (4 * (κ - 1))^n ≤ κ^(2 * n)) (he: 0 < e) (hν: 0 ≤ ν)
    (hMulLeSub: κ * ν ≤ (1 - η) * e) (lam91: κ * (η * e) = 8 * n * d^2) :
    d * (e + (κ - 2) * ν + 2 * (2 + (κ - 2)))^(2 * n) < (1 + (κ - 2))^n * e^(2 * n) := by
  have hValueNonneg_22: 0 < κ := by linarith
  have hn0Aux: (1: ℝ) ≤ n := by exact_mod_cast hn
  have hsq := powBd626 hd hCardBd13 lam90
  set lam: ℝ := κ - 2 with hlam
  have hLamNonneg_2: 0 ≤ lam := by linarith
  have hLam14: 0 < lam := by
    rcases hLamNonneg_2.lt_or_eq with h | h
    · exact h
    · rw [← h] at hsq
      nlinarith
  have toIntegerA: 2 * κ^3 < 8 * n * lam * d^2 := by
    have h1: 2 * κ^3 ≤ 3 * n * lam^2 * κ := by nlinarith
    have hlk: lam * κ < d^2 := by nlinarith
    have hnl: 0 < (n: ℝ) * lam := by positivity
    nlinarith [mul_lt_mul_of_pos_left hlk hnl]
  have hlinAux: κ * (e + lam * ν + 2 * (2 + lam)) < 2 * (1 + lam) * e := by
    have h1: κ * (lam * ν) ≤ lam * ((1 - η) * e) := by
      have := mul_le_mul_of_nonneg_left hMulLeSub hLamNonneg_2
      linarith
    have h2: κ * (2 * κ^2) < κ * (lam * (η * e)) := by
      have: κ * (lam * (η * e)) = lam * (8 * n * d^2) := by rw [← lam91]; ring
      rw [this]
      nlinarith
    have h3: 2 * κ^2 < lam * (η * e) := lt_of_mul_lt_mul_left h2 hValueNonneg_22.le
    have h4: 2 + lam = κ := by rw [hlam]; ring
    rw [h4]
    nlinarith
  have hA0Aux: 0 ≤ κ * (e + lam * ν + 2 * (2 + lam)) := by positivity
  have hsq2: (κ * (e + lam * ν + 2 * (2 + lam)))^2 < (2 * (1 + lam) * e)^2 :=
    pow_lt_pow_left₀ hlinAux hA0Aux two_ne_zero
  have hpowA: ((κ * (e + lam * ν + 2 * (2 + lam)))^2)^n < ((2 * (1 + lam) * e)^2)^n :=
    pow_lt_pow_left₀ hsq2 (by positivity) (by omega)
  have hL: ((κ * (e + lam * ν + 2 * (2 + lam)))^2)^n =
      κ^(2 * n) * (e + lam * ν + 2 * (2 + lam))^(2 * n) := by
    rw [← pow_mul, mul_pow]
  have hR: ((2 * (1 + lam) * e)^2)^n = (4 * (κ - 1))^n * ((1 + lam)^n * e^(2 * n)) := by
    have: (2 * (1 + lam) * e)^2 = (4 * (κ - 1)) * ((1 + lam) * e^2) := by rw [hlam]; ring
    rw [this, mul_pow, mul_pow (1 + lam), ← pow_mul]
  rw [hL, hR] at hpowA
  have hd0Aux: 0 < d := by linarith
  have hPow375: 0 < κ^(2 * n) := by positivity
  have hB: 0 ≤ (1 + lam)^n * e^(2 * n) := by positivity
  have hmainA: κ^(2 * n) * (d * (e + lam * ν + 2 * (2 + lam))^(2 * n)) <
      κ^(2 * n) * ((1 + lam)^n * e^(2 * n)) := by
    calc κ^(2 * n) * (d * (e + lam * ν + 2 * (2 + lam))^(2 * n))
        = d * (κ^(2 * n) * (e + lam * ν + 2 * (2 + lam))^(2 * n)) := by ring
      _ < d * ((4 * (κ - 1))^n * ((1 + lam)^n * e^(2 * n))) := mul_lt_mul_of_pos_left hpowA hd0Aux
      _ = (d * (4 * (κ - 1))^n) * ((1 + lam)^n * e^(2 * n)) := by ring
      _ ≤ κ^(2 * n) * ((1 + lam)^n * e^(2 * n)) := mul_le_mul_of_nonneg_right lam90 hB
  exact lt_of_mul_lt_mul_left hmainA hPow375.le
/-- 选取K满足ExpTheorem -/
theorem lamH7: Lam25 := by
  intro n d t hn hd κ hκ hβ
  obtain ⟨hCardBd13, lam90⟩ := hκ
  set β: ℝ := 1 / ((t: ℝ) + 1) with hAdd9
  set e: ℕ := arRoth13 n d t with he
  set K: ℕ := arRoth12 n d t with hK
  set h: ℕ := arRoth53 n d t with hh
  set k: ℕ := arRoth30 n d t with hk
  have hEEqPow: e = 32 * n * d^2 * (t + 1) := rfl
  have hKEqAdd: K = (d - 1) * (n + 2) * (e + 1) := rfl
  have hHEqFactorial: h = expTheorem (2 * (n - 1)) e + K + 4 * n := rfl
  have hKEqFactorial: k = 6 * h + e + 8 * (d + 2) := rfl
  have hPowEqBy_124: 64 * d^2 ≤ e := by
    rw [hEEqPow]
    calc 64 * d^2 = 32 * 2 * d^2 * 1 := by ring
      _ ≤ 32 * n * d^2 * (t + 1) := by gcongr; omega
  have hPowEqLeTrans_49: 9 ≤ d^2 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 2)
  have hMulDivAssoc_2: 4 ≤ e := by omega
  have toIntegerA: (2 * d)^3 ≤ K := by
    have hdd: 8 * d ≤ 256 * (d - 1) := by omega
    calc (2 * d)^3 = 8 * d * d^2 := by ring
      _ ≤ 256 * (d - 1) * d^2 := Nat.mul_le_mul_right _ hdd
      _ = (d - 1) * 4 * (64 * d^2) := by ring
      _ ≤ (d - 1) * (n + 2) * (e + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (d - 1) (by omega)) (Nat.le_succ_of_le hPowEqBy_124)
      _ = K := hKEqAdd.symm
  have hMulEqLeTrans_10: 6 ≤ n * d := le_trans (by norm_num) (Nat.mul_le_mul hn hd)
  have ht0Aux: (0: ℝ) ≤ t := Nat.cast_nonneg t
  have ht1Aux: (0: ℝ) < (t: ℝ) + 1 := by linarith
  have filter54: 0 < β := by rw [hAdd9]; positivity
  have hn0Aux: (2: ℝ) ≤ n := by exact_mod_cast hn
  have hd0Aux: (3: ℝ) ≤ d := by exact_mod_cast hd
  have hPow253: (6: ℝ) ≤ n * d := by exact_mod_cast hMulEqLeTrans_10
  have hValueNonneg_22: 0 < κ := by linarith
  have hAdd77: κ + β ≤ d := by linarith
  have hLogFactorial: κ ≤ d := by linarith
  have hStrictBd: κ < d := by linarith
  have heR: (e: ℝ) = 32 * n * d^2 * (t + 1) := by rw [hEEqPow]; push_cast; ring
  have hBy77: (0: ℝ) < e := by
    have: (4: ℝ) ≤ e := by exact_mod_cast hMulDivAssoc_2
    linarith
  have effectiveForm_25: β * e = 32 * n * d^2 := by
    rw [heR, hAdd9, div_mul_eq_mul_div, one_mul, mul_div_assoc, div_self ht1Aux.ne', mul_one]
  set η: ℝ := β / (4 * κ) with antidiagonalTuple5
  have hMul89: 4 * κ * η = β := by
    rw [antidiagonalTuple5, mul_div_assoc']
    exact mul_div_cancel_left₀ β (mul_pos (by norm_num) hValueNonneg_22).ne'
  have hValueNonneg_21: 0 < η := div_pos filter54 (by linarith)
  have hAlgEqPow2: 8 * η ≤ 1 := by
    have hAddBd15: β ≤ 1 := by
      have := one_div_le_one_div_of_le one_pos (show (1: ℝ) ≤ t + 1 by linarith)
      rw [div_one] at this
      exact this
    linarith [mul_le_mul_of_nonneg_right hCardBd13 hValueNonneg_21.le]
  have hq: κ + β / 2 ≤ (κ + β) * (1 - η) := by
    linarith [mul_nonneg filter54.le (show (0: ℝ) ≤ 1 / 4 - η by linarith)]
  set x: ℝ := (1 - η) * (e: ℝ) / κ with hxdef
  have hMulEqAdd_3: κ * x = (1 - η) * (e: ℝ) := by
    rw [hxdef, mul_div_assoc']
    exact mul_div_cancel_left₀ _ hValueNonneg_22.ne'
  have hx0: 0 ≤ x := div_nonneg (mul_nonneg (by linarith) hBy77.le) hValueNonneg_22.le
  have hAddEqBy_43: κ * ((e: ℝ) + 16 * n * d) ≤ κ * ((κ + β) * x) := by
    calc κ * ((e: ℝ) + 16 * n * d) ≤ κ * (e: ℝ) + 16 * n * d^2 := by
          have: κ * (16 * n * d) ≤ d * (16 * n * d) :=
            mul_le_mul_of_nonneg_right hLogFactorial (by positivity)
          nlinarith
      _ = κ * (e: ℝ) + β * e / 2 := by rw [effectiveForm_25]; ring
      _ = (κ + β / 2) * (e: ℝ) := by ring
      _ ≤ ((κ + β) * (1 - η)) * (e: ℝ) := mul_le_mul_of_nonneg_right hq hBy77.le
      _ = κ * ((κ + β) * x) := by linear_combination (-(κ + β)) * hMulEqAdd_3
  have hF1Aux: (e: ℝ) + 16 * n * d ≤ (κ + β) * x := le_of_mul_le_mul_left hAddEqBy_43 hValueNonneg_22
  have hdx: (e: ℝ) + 16 * n * d ≤ d * x :=
    le_trans hF1Aux (mul_le_mul_of_nonneg_right hAdd77 hx0)
  have hSubalgEqLeTrans3: 16 * (n: ℝ) ≤ x := by
    have: (d: ℝ) * (16 * n) ≤ d * x := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  set ν: ℕ := ⌊x⌋₊ with hMaxSqrt
  have hMulEqCastLe: (ν: ℝ) ≤ x := Nat.floor_le hx0
  have hAddEqLtFloorAddOne_2: x < (ν: ℝ) + 1 := Nat.lt_floor_add_one x
  have hPow187: 4 * n + 2 ≤ ν := by
    have: ((4 * n + 1: ℕ): ℝ) < ν := by push_cast; linarith
    have: 4 * n + 1 < ν := by exact_mod_cast this
    omega
  set t₀: ℕ := ν + 1 - 4 * n with mulDivAssoc
  have hAdd65: t₀ + 4 * n = ν + 1 := by omega
  have hAdjoinEqBy_3: (t₀: ℝ) + 4 * n = ν + 1 := by exact_mod_cast hAdd65
  have hκν: κ * ν ≤ κ * x := mul_le_mul_of_nonneg_left hMulEqCastLe hValueNonneg_22.le
  have hMulEqBy_91: (2: ℝ) * ν ≤ e := by
    linarith [mul_le_mul_of_nonneg_right hCardBd13 (Nat.cast_nonneg ν: (0: ℝ) ≤ ν),
        mul_nonneg hValueNonneg_21.le hBy77.le]
  have hMul209: 2 * ν ≤ e := by exact_mod_cast hMulEqBy_91
  have hMulEqAdd_6: t₀ ≤ e := by omega
  have hdt: d * t₀ ≤ K := by
    calc d * t₀ ≤ d * e := Nat.mul_le_mul_left d hMulEqAdd_6
      _ ≤ ((d - 1) * 4) * e := Nat.mul_le_mul_right e (by omega)
      _ ≤ ((d - 1) * (n + 2)) * (e + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (d - 1) (by omega)) (Nat.le_succ e)
      _ = K := hKEqAdd.symm
  have hMul234: (d: ℝ) * t₀ ≤ K := by exact_mod_cast hdt
  have hCastNonneg2: (0: ℝ) ≤ t₀ := Nat.cast_nonneg t₀
  have hKBd2: 8 * ((d: ℝ) + 2) ≤ k := by
    have: 8 * (d + 2) ≤ k := by omega
    exact_mod_cast this
  have hkAux: (0: ℝ) < k := by linarith
  have hValE: 4 * ((d: ℝ) + 2) / k ≤ 1 := by
    rw [div_le_iff₀ hkAux]
    linarith
  have lam91: κ * (η * e) = 8 * n * d^2 := by
    linear_combination ((e: ℝ) / 4) * hMul89 + (1 / 4: ℝ) * effectiveForm_25
  have hcountA := powBd34 (n := n) (d := (d: ℝ)) (by omega) hd0Aux hCardBd13 hStrictBd lam90 hBy77
    (Nat.cast_nonneg ν) (by linarith) lam91
  refine ⟨K, h, e, t₀, ν, κ - 2, ?_, ?_, by omega, by linarith, hcountA⟩
  · unfold ArRoth8
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by linarith, ?_, ?_⟩
    · linarith [mul_le_mul_of_nonneg_right hAdd77 hCastNonneg2]
    · have hMatBd: (κ + β) * (x - 5 * n) ≤ (κ + β) * ((t₀: ℝ) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith [mul_le_mul_of_nonneg_left hAdd77 (by positivity: (0: ℝ) ≤ 5 * n)]
  · unfold ExpTheorem
    exact ⟨by omega, by omega, Nat.mul_le_mul_left _ (by omega), by omega, by omega, by omega⟩
end ExpBd.RothTheorem
end
end
end

/- P.M22246 -/
section
noncomputable section
namespace ExpBd.RothTheorem
open APF APF.PPM.WCP MvPolynomial
section idealDep2
variable {ι: Type} {p: ℕ} [Fact p.Prime] {K: Type} [Field K] {dep: ι → ℕ} {n: ℕ}
  {f: WittVector p (psIdl K dep)}
omit [Fact p.Prime] in
/-- 将idlEqP化为商 -/
theorem finsuppEqDep (v: inrE dep) :
    idlEqP p 1 (Finsupp.single v 1) = (p: ℝ)^(v.1.2 + 1) / (p: ℝ)^dep v.1.1 := by
  rw [idlEqP, Finsupp.weight_single, one_smul, Pi.one_apply, one_mul, natBd]
/-- 反证证1:psIdl K dep属于idealDep2 -/
theorem depMemDep2 {t: ℝ} (ht: t ≤ 0): (1: psIdl K dep) ∈ idealDep2 p K dep n f t := by
  refine Ideal.subset_span (Submodule.mem_map.2 ⟨1, ?_, by simp⟩)
  rw [depIffSupp3]
  intro a ha
  have h0: a = 0 := by
    by_contra h
    exact (MvPolynomial.mem_support_iff.1 ha) (by rw [MvPolynomial.coeff_one, ite_eq_right (Ne.symm h)])
  subst h0
  simpa [idlEqP] using ht
/-- 化简得Q∈idealDep2 p K dep n f t -/
theorem qIdealDep2 {t: ℝ} (ht: t ≤ 0) (Q: psIdl K dep): Q ∈ idealDep2 p K dep n f t := by
  simpa using (idealDep2 p K dep n f t).mul_mem_left Q (depMemDep2 ht)
/-- 比较idealDep2在t和s处 -/
theorem depBd17 {s t: ℝ} (h: s ≤ t): idealDep2 p K dep n f t ≤ idealDep2 p K dep n f s := by
  unfold idealDep2
  refine Ideal.span_mono (SetLike.coe_subset_coe.2 (Submodule.map_mono fun Q hQ => ?_))
  rw [depIffSupp3] at hQ ⊢
  exact fun a ha => h.trans (hQ a ha)
/-- 用idealDep2控制积 -/
theorem idealBd3 (s t: ℝ) :
    idealDep2 p K dep n f s * idealDep2 p K dep n f t ≤ idealDep2 p K dep n f (s + t) := by
  unfold idealDep2
  rw [Ideal.span_mul_span]
  refine Ideal.span_mono ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hx
  obtain ⟨B, hB, rfl⟩ := Submodule.mem_map.1 hy
  exact Submodule.mem_map.2 ⟨A * B, mulDep4 hA hB, by simp⟩
/-- 改写证f.coeff j属于idealDep2 -/
theorem coeffDep {j: ℕ} (hj: j < n) :
    f.coeff j ∈ idealDep2 p K dep n f ((p: ℝ)^(j + 1) / (p: ℝ)^n) := by
  refine Ideal.subset_span (Submodule.mem_map.2
    ⟨(X (⟨((), j), hj⟩: inrE (fun _: Unit => n)): psIdl K (fun _: Unit => n)), ?_,
    by rw [AlgHom.toLinearMap_apply]; exact depEqCoeff _ _⟩)
  rw [depIffSupp3]
  intro a ha
  erw [support_X, Finset.mem_singleton] at ha
  subst ha
  exact (finsuppEqDep (p := p) (dep := fun _: Unit => n)
      (⟨((), j), hj⟩: inrE (fun _: Unit => n))).ge
variable (p K dep n f) in
/-- 由carrier构造addSgDep2 -/
def addSgDep2 (t: ℝ): AddSubgroup (psIdl (psIdl K dep) dep) := by
  refine ⟨⟨⟨{G | ∀ J: ProjH dep, G.coeff J ∈ idealDep2 p K dep n f (t - idlEqP p 1 J)}, ?_⟩, ?_⟩, ?_⟩
  · intro G H hG hH J
    rw [show (G + H).coeff J = G.coeff J + H.coeff J from map_add (lcoeff (psIdl K dep) J) G H]
    exact add_mem (hG J) (hH J)
  · intro J
    rw [show (0: psIdl (psIdl K dep) dep).coeff J = 0 from map_zero (lcoeff (psIdl K dep) J)]
    exact zero_mem _
  · intro G hG J
    rw [show (-G).coeff J = -G.coeff J from map_neg (lcoeff (psIdl K dep) J) G]
    exact neg_mem (hG J)
/-- 按定义证属于addSgDep2的判据 -/
theorem depIff8 {t: ℝ} {G: psIdl (psIdl K dep) dep} :
    G ∈ addSgDep2 p K dep n f t ↔ ∀ J: ProjH dep, G.coeff J ∈ idealDep2 p K dep n f (t - idlEqP p 1 J) :=
        Iff.rfl
/-- 线性组合得G∈addSgDep2 p K dep n f t -/
theorem gMemDep {t: ℝ} (ht: t ≤ 0)
    (G: psIdl (psIdl K dep) dep): G ∈ addSgDep2 p K dep n f t :=
  depIff8.2 fun J => qIdealDep2
    (by linarith [degNonneg (p := p) (ω := (1: ι → ℝ)) (fun _ => zero_le_one) J]) _
/-- 线性组合，比较addSgDep2在t和s处 -/
theorem depBd22 {s t: ℝ} (h: s ≤ t): addSgDep2 p K dep n f t ≤ addSgDep2 p K dep n f s :=
  fun _ hG => depIff8.2 fun J => depBd17 (by linarith) (depIff8.1 hG J)
/-- 化简得G*H∈addSgDep2 p K dep n f (s+t) -/
theorem mulDep14 {s t: ℝ} {G H: psIdl (psIdl K dep) dep} (hG: G ∈ addSgDep2 p K dep n f s)
    (hH: H ∈ addSgDep2 p K dep n f t): G * H ∈ addSgDep2 p K dep n f (s + t) := by
  classical
  rw [depIff8]
  intro J
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun x hx => ?_
  have hJA: x.1 + x.2 = J := by simpa using hx
  have hd: s + t - idlEqP p 1 J = (s - idlEqP p 1 x.1) + (t - idlEqP p 1 x.2) := by
    rw [← hJA, mLeAdd]
    ring
  rw [hd]
  exact idealBd3 _ _ (Ideal.mul_mem_mul (depIff8.1 hG x.1) (depIff8.1 hH x.2))
/-- 归纳得G^k∈addSgDep2 p K dep n f (k*t) -/
theorem powDep9 {t: ℝ} {G: psIdl (psIdl K dep) dep} (hG: G ∈ addSgDep2 p K dep n f t) (k: ℕ) :
    G^k ∈ addSgDep2 p K dep n f (k * t) := by
  induction k with
  | zero => exact gMemDep (by simp) _
  | succ k ih =>
    rw [pow_succ]
    have h := mulDep14 ih hG
    rwa [show ((k + 1: ℕ): ℝ) * t = k * t + t by push_cast; ring]
/-- 对s归纳证连乘属于和式 -/
theorem prodDep4 {σ: Type} (s: Finset σ) (g: σ → psIdl (psIdl K dep) dep) (t: σ → ℝ)
    (h: ∀ i ∈ s, g i ∈ addSgDep2 p K dep n f (t i)) :
    ∏ i ∈ s, g i ∈ addSgDep2 p K dep n f (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact gMemDep (by simp) _
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mulDep14 (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end idealDep2
section linear
variable {p: ℕ} [Fact p.Prime] {n: ℕ} {α β: WittVector p (ResGeo.PFC p)}
variable (p n α β) in
/-- 用和定义mvP29 -/
def mvP29: WVD.MulSubgroups (psIdl (psIdl (ResGeo.PFC p) (arRoth2 n)) (arRoth2 n)) where
  F x := addSgDep2 p (ResGeo.PFC p) (arRoth2 n) n (wittSF p n α β) (-(x: ℝ) * p / (p: ℝ)^n)
  one := gMemDep (by simp) _
  mul := by
    intro x y a b ha hb
    have h := mulDep14 ha hb
    have e: -((x + y: ℤ): ℝ) * p / (p: ℝ)^n = -(x: ℝ) * p / (p: ℝ)^n + -(y: ℝ) * p /
        (p: ℝ)^n := by
      push_cast
      ring
    change a * b ∈ addSgDep2 p (ResGeo.PFC p) (arRoth2 n) n (wittSF p n α β)
        (-((x + y: ℤ): ℝ) * p / (p: ℝ)^n)
    rw [e]
    exact h
/-- 环化简，把F化为addSgDep2 -/
theorem mvPEqSF (j: ℕ): (mvP29 p n α β).F (-1 * (p: ℤ)^j) =
    addSgDep2 p (ResGeo.PFC p) (arRoth2 n) n (wittSF p n α β) ((p: ℝ)^(j + 1) / (p: ℝ)^n) := by
  change addSgDep2 p (ResGeo.PFC p) (arRoth2 n) n (wittSF p n α β)
      (-((-1 * (p: ℤ)^j: ℤ): ℝ) * p / (p: ℝ)^n) = _
  congr 1
  push_cast
  ring
/-- 化简验证WVD.AnalyticAtH -/
theorem mvP526 (m: ℕ) (a: WittVector p (psIdl (psIdl (ResGeo.PFC p) (arRoth2 n)) (arRoth2 n))) :
    WVD.AnalyticAtH (mvP29 p n α β) 0 m a :=
  fun _ _ => gMemDep (by simp) _
/-- 用depMemDep2推出WVD.AnalyticAtH -/
theorem mvPEval3 (m: ℕ) (l: Fin 2) :
    WVD.AnalyticAtH (mvP29 p n α β) (-1) m (aevalId p (arRoth2 n) (psIdl (ResGeo.PFC p) (arRoth2 n)) l) := by
  intro j _
  rw [mvPEqSF]
  by_cases hj: j < n
  · have hc: (aevalId p (arRoth2 n) (psIdl (ResGeo.PFC p) (arRoth2 n)) l).coeff j =
        (X (⟨(l, j), hj⟩: inrE (arRoth2 n)): psIdl (psIdl (ResGeo.PFC p) (arRoth2 n)) (arRoth2 n)) := by
      simp [aevalId, arRoth2, hj]
    rw [hc, depIff8]
    intro J
    erw [coeff_X]
    split_ifs with hJA
    · subst hJA
      exact depMemDep2 (sub_nonpos.2
        (finsuppEqDep (p := p) (dep := arRoth2 n) (⟨(l, j), hj⟩: inrE (arRoth2 n))).ge)
    · exact zero_mem _
  · have hc: (aevalId p (arRoth2 n) (psIdl (ResGeo.PFC p) (arRoth2 n)) l).coeff j = 0 := by
      simp [aevalId, arRoth2, hj]
    rw [hc]
    exact zero_mem _
/-- 用coeffDep推出WVD.AnalyticAtH -/
theorem mvPVec13 {m: ℕ} (hm: m < n) :
    WVD.AnalyticAtH (mvP29 p n α β) (-1) m
      (WittVector.map (C: psIdl (ResGeo.PFC p) (arRoth2 n) →+* psIdl (psIdl (ResGeo.PFC p) (arRoth2 n)) (arRoth2 n))
        (wittSF p n α β)) := by
  intro j hj
  rw [mvPEqSF, WittVector.map_coeff, depIff8]
  intro J
  rw [coeff_C]
  split_ifs with hJA
  · subst hJA
    rw [show idlEqP p 1 (0: ProjH (arRoth2 n)) = 0 by simp [idlEqP], sub_zero]
    exact coeffDep (hj.trans_lt hm)
  · exact zero_mem _
/-- 环化简证isRelBind属于addSgDep2 -/
theorem sfMem8 {j: ℕ} (hj: j < n) :
    isRelBind p (arRoth2 n) (ResGeo.PFC p) ((wittSF p n α β).coeff j) ∈
      addSgDep2 p (ResGeo.PFC p) (arRoth2 n) n (wittSF p n α β) ((p: ℝ)^(j + 1) / (p: ℝ)^n) := by
  have hα: ∀ γ: WittVector p (ResGeo.PFC p),
      WittVector.map (isRelBind p (arRoth2 n) (ResGeo.PFC p) :
        psIdl (ResGeo.PFC p) (arRoth2 n) →+* psIdl (psIdl (ResGeo.PFC p) (arRoth2 n)) (arRoth2 n))
        (WittVector.map (algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p) (arRoth2 n))) γ) =
      WittVector.map (algebraMap (ResGeo.PFC p) (psIdl (psIdl (ResGeo.PFC p) (arRoth2 n)) (arRoth2 n)))
          γ := by
    intro γ
    ext i
    simp [WittVector.map_coeff]
  have hα': ∀ γ: WittVector p (ResGeo.PFC p),
      WittVector.map (C: psIdl (ResGeo.PFC p) (arRoth2 n) →+* psIdl (psIdl (ResGeo.PFC p) (arRoth2 n)) (arRoth2 n))
        (WittVector.map (algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p) (arRoth2 n))) γ) =
      WittVector.map (algebraMap (ResGeo.PFC p) (psIdl (psIdl (ResGeo.PFC p) (arRoth2 n)) (arRoth2 n)))
          γ := by
    intro γ
    ext i
    simp [WittVector.map_coeff, MvPolynomial.algebraMap_apply]
  have ht: ∀ l: Fin 2, WittVector.truncate n
      (WittVector.map (isRelBind p (arRoth2 n) (ResGeo.PFC p) :
        psIdl (ResGeo.PFC p) (arRoth2 n) →+* psIdl (psIdl (ResGeo.PFC p) (arRoth2 n)) (arRoth2 n))
        (aevalId p (arRoth2 n) (ResGeo.PFC p) l)) =
      WittVector.truncate n
        (WittVector.map
            (C: psIdl (ResGeo.PFC p) (arRoth2 n) →+* psIdl (psIdl (ResGeo.PFC p) (arRoth2 n)) (arRoth2 n))
          (aevalId p (arRoth2 n) (ResGeo.PFC p) l) + aevalId p (arRoth2 n) (psIdl (ResGeo.PFC p) (arRoth2 n)) l) :=
    fun l => wittVecE2 (K := ResGeo.PFC p) (dep := arRoth2 n)
      (Pt.map (C: psIdl (ResGeo.PFC p) (arRoth2 n) →+* psIdl (psIdl (ResGeo.PFC p) (arRoth2 n)) (arRoth2 n))
        (aevalId p (arRoth2 n) (ResGeo.PFC p)) + aevalId p (arRoth2 n) (psIdl (ResGeo.PFC p) (arRoth2 n))) l
  have key: WittVector.truncate n
      (WittVector.map (isRelBind p (arRoth2 n) (ResGeo.PFC p) :
        psIdl (ResGeo.PFC p) (arRoth2 n) →+* psIdl (psIdl (ResGeo.PFC p) (arRoth2 n)) (arRoth2 n)) (wittSF p n α β)) =
      WittVector.truncate n
        (WittVector.map
            (C: psIdl (ResGeo.PFC p) (arRoth2 n) →+* psIdl (psIdl (ResGeo.PFC p) (arRoth2 n)) (arRoth2 n))
          (wittSF p n α β) +
        (WittVector.map (algebraMap (ResGeo.PFC p) (psIdl (psIdl (ResGeo.PFC p) (arRoth2 n)) (arRoth2 n))) α *
            aevalId p (arRoth2 n) (psIdl (ResGeo.PFC p) (arRoth2 n)) 0 +
          WittVector.map
              (algebraMap (ResGeo.PFC p) (psIdl (psIdl (ResGeo.PFC p) (arRoth2 n)) (arRoth2 n))) β *
            aevalId p (arRoth2 n) (psIdl (ResGeo.PFC p) (arRoth2 n)) 1)) := by
    simp only [wittSF, map_add, map_mul, hα, hα', ht]
    ring
  have hc: isRelBind p (arRoth2 n) (ResGeo.PFC p) ((wittSF p n α β).coeff j) =
      (WittVector.map (C: psIdl (ResGeo.PFC p) (arRoth2 n) →+* psIdl (psIdl (ResGeo.PFC p) (arRoth2 n)) (arRoth2 n))
          (wittSF p n α β) +
        (WittVector.map (algebraMap (ResGeo.PFC p) (psIdl (psIdl (ResGeo.PFC p) (arRoth2 n)) (arRoth2 n))) α *
            aevalId p (arRoth2 n) (psIdl (ResGeo.PFC p) (arRoth2 n)) 0 +
          WittVector.map
              (algebraMap (ResGeo.PFC p) (psIdl (psIdl (ResGeo.PFC p) (arRoth2 n)) (arRoth2 n))) β *
            aevalId p (arRoth2 n) (psIdl (ResGeo.PFC p) (arRoth2 n)) 1)).coeff j := by
    have h := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) key
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff] at h
    exact h
  have hI: WVD.AnalyticAtH (mvP29 p n α β) (-1) j
      (WittVector.map (C: psIdl (ResGeo.PFC p) (arRoth2 n) →+* psIdl (psIdl (ResGeo.PFC p) (arRoth2 n)) (arRoth2 n))
          (wittSF p n α β) +
        (WittVector.map (algebraMap (ResGeo.PFC p) (psIdl (psIdl (ResGeo.PFC p) (arRoth2 n)) (arRoth2 n))) α *
            aevalId p (arRoth2 n) (psIdl (ResGeo.PFC p) (arRoth2 n)) 0 +
          WittVector.map
              (algebraMap (ResGeo.PFC p) (psIdl (psIdl (ResGeo.PFC p) (arRoth2 n)) (arRoth2 n))) β *
            aevalId p (arRoth2 n) (psIdl (ResGeo.PFC p) (arRoth2 n)) 1)) :=
    (mvPVec13 hj).add ((((mvP526 j _).mul (mvPEval3 j 0)).add
      ((mvP526 j _).mul (mvPEval3 j 1))).ofeqA (by norm_num))
  have h := hI j le_rfl
  rw [mvPEqSF] at h
  rw [hc]
  exact h
/-- 化简证isRelBind属于addSgDep2 -/
theorem sfMem9 {ν: ℝ} {A: psIdl (ResGeo.PFC p) (fun _: Unit => n)}
    (hA: A ∈ smDep3 p (fun _: Unit => n) (ResGeo.PFC p) 1 ν) :
    isRelBind p (arRoth2 n) (ResGeo.PFC p)
            (ev (ResGeo.PFC p) (fun _: Unit => n) (fun _ => wittSF p n α β) A) ∈
      addSgDep2 p (ResGeo.PFC p) (arRoth2 n) n (wittSF p n α β) ν := by
  rw [depIffSupp3] at hA
  have hmonAux: ∀ a ∈ A.support, isRelBind p (arRoth2 n) (ResGeo.PFC p)
      (ev (ResGeo.PFC p) (fun _: Unit => n) (fun _ => wittSF p n α β) (monomial a (A.coeff a))) ∈
        addSgDep2 p (ResGeo.PFC p) (arRoth2 n) n (wittSF p n α β) ν := by
    intro a ha
    have hprodA := prodDep4 (p := p) (K := ResGeo.PFC p) (dep := arRoth2 n) (n := n)
      (f := wittSF p n α β) a.support
      (fun v => isRelBind p (arRoth2 n) (ResGeo.PFC p) ((wittSF p n α β).coeff v.1.2)^a v)
      (fun v => (a v: ℝ) * ((p: ℝ)^(v.1.2 + 1) / (p: ℝ)^n))
      (fun v _ => powDep9 (sfMem8 v.2) _)
    have hdegAux: idlEqP p 1 a = ∑ v ∈ a.support, (a v: ℝ) * ((p: ℝ)^(v.1.2 + 1) / (p: ℝ)^n) := by
      simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul, natBd]
    have heq: isRelBind p (arRoth2 n) (ResGeo.PFC p)
        (ev (ResGeo.PFC p) (fun _: Unit => n) (fun _ => wittSF p n α β) (monomial a (A.coeff a))) =
        algebraMap (ResGeo.PFC p) (psIdl (psIdl (ResGeo.PFC p) (arRoth2 n)) (arRoth2 n)) (A.coeff a) *
          ∏ v ∈ a.support, isRelBind p (arRoth2 n) (ResGeo.PFC p) ((wittSF p n α β).coeff v.1.2)^a v := by
      simp only [ev, aeval_monomial, map_mul, Finsupp.prod, map_prod, map_pow, AlgHom.commutes]
    rw [heq]
    refine depBd22 ?_ (mulDep14 (gMemDep (t := 0) le_rfl _) hprodA)
    rw [zero_add, ← hdegAux]
    exact hA a ha
  rw [A.as_sum, map_sum, map_sum]
  exact AddSubgroup.sum_mem _ hmonAux
end linear
/-- 线性组合证D属于idealDep2 -/
theorem sfUnfold2: PrVec31 := by
  intro p _ n α β Q ν c I hQ hI
  have hcop: isRelBind p (arRoth2 n) (ResGeo.PFC p) Q ∈
      addSgDep2 p (ResGeo.PFC p) (arRoth2 n) n (wittSF p n α β) ν := by
    unfold idealDep2 at hQ
    refine Submodule.span_induction
      (p := fun x _ => isRelBind p (arRoth2 n) (ResGeo.PFC p) x ∈
        addSgDep2 p (ResGeo.PFC p) (arRoth2 n) n (wittSF p n α β) ν) ?_ ?_ ?_ ?_ hQ
    · intro x hx
      obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hx
      exact sfMem9 hA
    · simp only [map_zero]
      exact zero_mem _
    · intro x y _ _ hx hy
      simp only [map_add]
      exact add_mem hx hy
    · intro r x _ hx
      simp only [smul_eq_mul, map_mul]
      have h := mulDep14
          (gMemDep (t := 0) le_rfl (isRelBind p (arRoth2 n) (ResGeo.PFC p) r)) hx
      rwa [zero_add] at h
  rw [pderiv2]
  exact depBd17 (by linarith) (depIff8.1 hcop I)
end ExpBd.RothTheorem
end
end

/- P.M85093 -/
section
noncomputable section
namespace ExpBd.RothTheorem
open Arithmetic Arithmetic.Roth
namespace IsHomSquarefree
open Polynomial
/-- 化简证核对finSuccEquiv与映射相等 -/
theorem mvP137 {R S: Type*} [CommRing R] [CommRing S] (φ: R →+* S)
    (f: MvPolynomial (Fin 2) R) :
    MvPolynomial.finSuccEquiv S 1 (MvPolynomial.map φ f) =
      (MvPolynomial.finSuccEquiv R 1 f).map (MvPolynomial.map φ) := by
  ext i d
  simp only [MvPolynomial.finSuccEquiv_coeff_coeff, Polynomial.coeff_map, MvPolynomial.coeff_map]
/-- 化简证e x无平方因子 -/
theorem squarefree3 {A B: Type*} [CommRing A] [CommRing B] (e: A ≃+* B) {x: A}
    (hx: Squarefree x): Squarefree (e x) := by
  intro y hy
  have h1: e.symm y * e.symm y ∣ x := by
    have := map_dvd e.symm hy
    simpa only [map_mul, RingEquiv.symm_apply_apply] using this
  have h2 := (hx _ h1).map e
  simpa using h2
/-- 双向比较证resultant非零 -/
theorem resultantNeZero {d: ℕ} {F: MvPolynomial (Fin 2) ℤ} (hF: F.IsHomogeneous d)
    (hsq: Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F)) (ha: optionLeftEqEval2 F 1 0 ≠ 0) :
    resultant (MvPolynomial.finSuccEquiv ℤ 1 F) (derivative (MvPolynomial.finSuccEquiv ℤ 1 F)) d
        (d - 1) ≠ 0 := by
  have hQ: MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.map (Int.castRingHom ℚ) F) =
      (MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ)) :=
          mvP137 _ F
  have hSquarefreeEqBy: Squarefree
      ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))) := by
    rw [← hQ]; exact squarefree3 (MvPolynomial.finSuccEquiv ℚ 1).toRingEquiv hsq
  have hlead :
      ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))).coeff d =
      MvPolynomial.C ((optionLeftEqEval2 F 1 0: ℤ): ℚ) := by
    rw [coeff_map, mvP124 hF, coeff90 hF, MvPolynomial.map_C]
    rfl
  have hdegAux :
      ((MvPolynomial.finSuccEquiv ℤ 1 F).map
      (MvPolynomial.map (Int.castRingHom ℚ))).natDegree ≤ d :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk
        => by rw [coeff_map, mvPEqZero12 hF hk, map_zero]
  have hMvPNe3: ((MvPolynomial.finSuccEquiv ℤ 1 F).map (MvPolynomial.map (Int.castRingHom ℚ))).coeff
      d ≠ 0 := by
    rw [hlead, Ne, map_eq_zero_iff _ (MvPolynomial.C_injective _ _)]
    exact_mod_cast ha
  have hMvP8 :
      ((MvPolynomial.finSuccEquiv ℤ 1 F).map
      (MvPolynomial.map (Int.castRingHom ℚ))).natDegree = d :=
    le_antisymm hdegAux (le_natDegree_of_ne_zero hMvPNe3)
  have hDerMvP: (derivative ((MvPolynomial.finSuccEquiv ℤ 1 F).map
      (MvPolynomial.map (Int.castRingHom ℚ)))).natDegree = d - 1 := by
    rw [derEqDeg2, hMvP8]
  intro h0
  apply resultantNeZero4 (fun h => hMvPNe3 (by rw [h, coeff_zero]))
    (derHdf _ hSquarefreeEqBy)
  have := congrArg (MvPolynomial.map (Int.castRingHom ℚ)) h0
  rw [map_zero, ← resultant_map_map, ← derivative_map, ← hDerMvP, ← hMvP8] at this
  exact this
/-- 改写证Int.castRingHom非零 -/
theorem castNeZero (p: ℕ) [Fact p.Prime] {c: ℤ} (hc: ¬ (p: ℤ) ∣ c) :
    Int.castRingHom (APF.ResGeo.PFC p) c ≠ 0 := by
  have: CharP (APF.ResGeo.PFC p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (APF.ResGeo.PFC p)).injective p
  rw [eq_intCast, Ne, CharP.intCast_eq_zero_iff (APF.ResGeo.PFC p) p]
  exact hc
/-- 整数运算证映射无平方因子 -/
theorem squarefreeMap2 {K: Type*} [Field K] (ψ: ℤ →+* K) {d: ℕ} {F: MvPolynomial (Fin 2) ℤ}
    {P: (MvPolynomial (Fin 1) ℤ)[X]} (hP: MvPolynomial.finSuccEquiv ℤ 1 F = P) (hd: 1 ≤ d)
    (hdegAux: ∀ k, d < k → P.coeff k = 0) (hlead: P.coeff d = MvPolynomial.C (optionLeftEqEval2 F 1 0))
    (ha: ψ (optionLeftEqEval2 F 1 0) ≠ 0) (hr: MvPolynomial.map ψ (resultant P (derivative P) d (d - 1)) ≠ 0) :
    Squarefree (MvPolynomial.map ψ F) := by
  have hGt_9: MvPolynomial.finSuccEquiv K 1 (MvPolynomial.map ψ F) = P.map (MvPolynomial.map ψ) := by
    rw [mvP137, hP]
  have hres: MvPolynomial.map ψ (resultant P (derivative P) d (d - 1)) =
      resultant (P.map (MvPolynomial.map ψ)) (derivative (P.map (MvPolynomial.map ψ))) d
          (d - 1) := by
    rw [derivative_map, resultant_map_map]
  have hNatLeN2: (P.map (MvPolynomial.map ψ)).coeff d = MvPolynomial.C (ψ (optionLeftEqEval2 F 1 0)) := by
    rw [coeff_map, hlead, MvPolynomial.map_C]
  have hDegEqBot: (P.map (MvPolynomial.map ψ)).natDegree ≤ d :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by rw [coeff_map, hdegAux k hk, map_zero]
  generalize P.map (MvPolynomial.map ψ) = Q at hGt_9 hres hNatLeN2 hDegEqBot
  have hDer9: (derivative Q).natDegree ≤ d - 1 :=
    (natDegree_derivative_le Q).trans (Nat.sub_le_sub_right hDegEqBot 1)
  obtain ⟨A, B, -, -, hAB⟩ := exists_mul_add_mul_eq_C_resultant Q (derivative Q) hDegEqBot hDer9
    (Or.inl (by omega))
  have hr': resultant Q (derivative Q) d (d - 1) ≠ 0 := hres ▸ hr
  intro x hx
  have tendstoAtTop_26: MvPolynomial.finSuccEquiv K 1 x * MvPolynomial.finSuccEquiv K 1 x ∣ Q := by
    have hx' := map_dvd (MvPolynomial.finSuccEquiv K 1) hx
    rw [map_mul] at hx'
    rw [← hGt_9]
    exact hx'
  obtain ⟨h, hh⟩ := tendstoAtTop_26
  have h1: MvPolynomial.finSuccEquiv K 1 x ∣ Q :=
      ⟨MvPolynomial.finSuccEquiv K 1 x * h, by rw [hh]; ring⟩
  have h2: MvPolynomial.finSuccEquiv K 1 x ∣ derivative Q :=
    ⟨2 * derivative (MvPolynomial.finSuccEquiv K 1 x) * h + MvPolynomial.finSuccEquiv K 1 x
        * derivative h,
      by rw [hh, derivative_mul, derivative_mul]; ring⟩
  have h3: MvPolynomial.finSuccEquiv K 1 x ∣ Polynomial.C
      (resultant Q (derivative Q) d (d - 1)) := by
    rw [← hAB]; exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
  have h4: (MvPolynomial.finSuccEquiv K 1 x).natDegree = 0 := by
    have := natDegree_le_of_dvd h3 (Polynomial.C_ne_zero.mpr hr')
    rwa [natDegree_C, Nat.le_zero] at this
  have h5 := eq_C_of_natDegree_eq_zero h4
  have h6Aux: (MvPolynomial.finSuccEquiv K 1 x).coeff 0 ∣ MvPolynomial.C (ψ (optionLeftEqEval2 F 1 0)) := by
    rw [← hNatLeN2]
    have h1Aux: Polynomial.C ((MvPolynomial.finSuccEquiv K 1 x).coeff 0) ∣ Q :=
        by rw [← h5]; exact h1
    exact (Polynomial.C_dvd_iff_dvd_coeff _ _).mp h1Aux d
  have h7: IsUnit ((MvPolynomial.finSuccEquiv K 1 x).coeff 0) :=
    isUnit_of_dvd_unit h6Aux ((Ne.isUnit ha).map MvPolynomial.C)
  have h8Aux: IsUnit (MvPolynomial.finSuccEquiv K 1 x) := by rw [h5]; exact h7.map Polynomial.C
  have h9Aux := h8Aux.map (MvPolynomial.finSuccEquiv K 1).symm
  simpa using h9Aux
/-- 按定义，把resultant化为行列式 -/
theorem resultantEqSylvester {R: Type*} [CommRing R] (f g: R[X]) (m n: ℕ) :
    resultant f g m n = (sylvester f g m n).det := rfl
/-- 改写证使求值与系数相等 -/
theorem m0Id {R: Type*} [CommRing R] {D: ℤ} {P: (MvPolynomial (Fin 1) R)[X]}
    (hP: ∀ k: ℕ, (P.coeff k).IsWeightedHomogeneous (fun _: Fin 1 => (1: ℤ)) (D - k)) (m n: ℕ) :
    ∃ m0, MvPolynomial.eval (fun _ => (1: R)) (resultant P (derivative P) m n) =
        (resultant P (derivative P) m n).coeff m0 ∧
      ∀ m', (resultant P (derivative P) m n).coeff m' ≠ 0 → m' = m0 := by
  have hW := detIsHom (sylvester P (derivative P) m n) (fun _ => (1: ℤ)) _
    (sylvesterGtCases m n hP (derGtSub hP))
  rw [← resultantEqSylvester] at hW
  exact mId5 _ _ hW
/-- 分类估计绝对值的上界 -/
theorem coeffBd2 (F: MvPolynomial (Fin 2) ℤ)
    (μ: Fin 2 →₀ ℕ): |(F.coeff μ: ℝ)| ≤ IsOpenIsConnected F := by
  by_cases h: μ ∈ F.support
  · exact Finset.single_le_sum (f := fun m => |(F.coeff m: ℝ)|) (fun m _ => abs_nonneg _) h
  · rw [MvPolynomial.mem_support_iff, not_not] at h
    rw [h, Int.cast_zero, abs_zero]
    unfold IsOpenIsConnected
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
/-- 归纳时用B控制绝对值 -/
theorem sylvesterLeB (f g: ℤ[X]) (m n: ℕ) {B: ℝ} (hB: 0 ≤ B)
    (hf: ∀ k, |(f.coeff k: ℝ)| ≤ B)
    (hg: ∀ k, |(g.coeff k: ℝ)| ≤ B) (i j: Fin (m + n)): |((sylvester f g m n i j: ℤ): ℝ)| ≤
        B := by
  induction j using Fin.addCases
  · rw [sylvester, Matrix.of_apply, Fin.addCases_left]
    split
    · exact hg _
    · simpa using hB
  · rw [sylvester, Matrix.of_apply, Fin.addCases_right]
    split
    · exact hf _
    · simpa using hB
/-- 用积控制绝对值 -/
theorem resultantFac (f g: ℤ[X]) (m n: ℕ) {B: ℝ} (hB: 0 ≤ B)
    (hf: ∀ k, |(f.coeff k: ℝ)| ≤ B)
    (hg: ∀ k, |(g.coeff k: ℝ)| ≤ B) :
    |((resultant f g m n: ℤ): ℝ)| ≤ ((m + n).factorial: ℝ) * B^(m + n) := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs)
    (A := (Int.castRingHom ℝ).mapMatrix (sylvester f g m n)) (x := B)
    (fun i j => by simpa using sylvesterLeB f g m n hB hf hg i j)
  rw [← RingHom.map_det] at h
  simpa [resultant] using h
/-- 用积控制对数 -/
theorem logE6 {d N: ℕ} {A Cc L: ℝ} (hd: 1 ≤ d) (hN: N ≤ 2 * d) (hA1: 1 ≤ A) (hCoeffMemL: A ≤ L)
    (hcomapA: 1 ≤ Cc) (hC: Cc ≤ (N.factorial: ℝ) * ((d: ℝ) * L)^N) :
    Real.log (A * Cc) ≤ (2 * (d: ℝ))^3 * (1 + Real.log L) := by
  have hL1Aux: 1 ≤ L := hA1.trans hCoeffMemL
  have hd1Aux: (1: ℝ) ≤ d := by exact_mod_cast hd
  have hLogBd: (N: ℝ) ≤ 2 * d := by exact_mod_cast hN
  have hLog11: 0 ≤ Real.log L := Real.log_nonneg hL1Aux
  have hLogEqBy: Real.log d ≤ d := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hLogEqLogNonneg_19: 0 ≤ Real.log d := Real.log_nonneg hd1Aux
  have hfac: Real.log (N.factorial: ℝ) ≤ N * (2 * d) := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · simp [h0]
    · have hNpos: (0: ℝ) < N := by exact_mod_cast hpos
      have h1: (N.factorial: ℝ) ≤ (N  : ℝ)^N := by exact_mod_cast Nat.factorial_le_pow N
      have h2: Real.log (N.factorial   : ℝ) ≤ N * Real.log N := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h1
      have h3: Real.log N ≤ 2 * d :=   (Real.log_le_sub_one_of_pos hNpos).trans (by linarith)
      exact h2.trans (mul_le_mul_of_nonneg_left h3 hNpos.le)
  have hNormEqLtOfLeOfLt_3: (0: ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hL0Aux: (0: ℝ) < L := by linarith
  have hd0Aux: (0: ℝ) < d := by linarith
  have hCc: Real.log Cc ≤ Real.log (N.factorial: ℝ) + N * (Real.log d + Real.log L) := by
    have := Real.log_le_log (by linarith) hC
    rw [Real.log_mul hNormEqLtOfLeOfLt_3.ne' (by positivity), Real.log_pow, Real.log_mul hd0Aux.ne' hL0Aux.ne'] at this
    exact this
  have extraA: Real.log A ≤ Real.log L := Real.log_le_log (by linarith) hCoeffMemL
  rw [Real.log_mul (by linarith: (0: ℝ) < A).ne' (by linarith: (0: ℝ) < Cc).ne']
  have e1: (N: ℝ) * (Real.log d + Real.log L) ≤ 2 * d * (d + Real.log L) :=
    mul_le_mul hLogBd (by linarith) (by positivity) (by positivity)
  have e2: (N: ℝ) * (2 * d) ≤ 2 * d * (2 * d) := mul_le_mul_of_nonneg_right hLogBd (by positivity)
  have hd2Aux: (d: ℝ) ≤ d^2 := by nlinarith
  have hD3EqAdd: (d: ℝ)^2 ≤ d^3 := by nlinarith
  have distA14: 2 * (d: ℝ) + 1 ≤ 8 * d^3 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right distA14 hLog11]
/-- 分类时用积控制Arithmetic.intHt -/
theorem resultantLeLog {d: ℕ} {F: MvPolynomial (Fin 2) ℤ} {P: (MvPolynomial (Fin 1) ℤ)[X]}
    (hP: MvPolynomial.finSuccEquiv ℤ 1 F = P) (hd: 1 ≤ d) (hhom: F.IsHomogeneous d)
        (ha: optionLeftEqEval2 F 1 0 ≠ 0)
    (m0: Fin 1 →₀ ℕ)
    (htRank: MvPolynomial.eval (fun _ => (1: ℤ)) (resultant P (derivative P) d (d - 1)) =
      (resultant P (derivative P) d (d - 1)).coeff m0)
    (hc: (resultant P (derivative P) d (d - 1)).coeff m0 ≠ 0) :
    Arithmetic.intHt (optionLeftEqEval2 F 1 0 * (resultant P (derivative P) d (d - 1)).coeff m0) ≤
      (2 * (d: ℝ))^3 * (1 + Real.log (IsOpenIsConnected F)) := by
  have hMvPEqZero2: ∀ k: ℕ, (P.coeff k).IsWeightedHomogeneous (fun _: Fin 1 => (1: ℤ))
      ((d: ℤ) - k) := by
    intro k; rw [← hP]; exact mvPGtSub hhom k
  generalize hf: P.map (MvPolynomial.eval fun _: Fin 1 => (1: ℤ)) = f
  have hcf: (resultant P (derivative P) d (d - 1)).coeff m0 = resultant f (derivative f) d
      (d - 1) := by
    rw [← htRank, ← hf, derivative_map, resultant_map_map]
  generalize (resultant P (derivative P) d (d - 1)).coeff m0 = c at hcf hc
  have hL0Aux: 0 ≤ IsOpenIsConnected F := by unfold IsOpenIsConnected; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hd1Aux: (1: ℝ) ≤ d := by exact_mod_cast hd
  have hfB: ∀ k, |((f.coeff k: ℤ): ℝ)| ≤ IsOpenIsConnected F := by
    intro k
    obtain ⟨m, hm, -⟩ := mId5 (P.coeff k) _ (hMvPEqZero2 k)
    rw [← hf, coeff_map, hm, ← hP, MvPolynomial.finSuccEquiv_coeff_coeff]
    exact coeffBd2 F _
  have rEqZero: ∀ k, d < k → f.coeff k = 0 := by
    intro k hk
    rw [← hf, coeff_map, ← hP, mvPEqZero12 hhom hk, map_zero]
  have hDerEq3: ∀ k, |(((derivative f).coeff k: ℤ): ℝ)| ≤ d * IsOpenIsConnected F := by
    intro k
    rw [coeff_derivative, Int.cast_mul, abs_mul]
    by_cases hk: k + 1 ≤ d
    · have hk': |(((k: ℤ) + 1: ℤ): ℝ)| ≤ d := by
        push_cast
        rw [abs_of_nonneg (by positivity)]; exact_mod_cast hk
      calc _ ≤ IsOpenIsConnected F * d := mul_le_mul (hfB _) hk' (abs_nonneg _) hL0Aux
        _ = d * IsOpenIsConnected F := mul_comm _ _
    · rw [rEqZero (k + 1) (by omega), Int.cast_zero, abs_zero, zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) hL0Aux
  have hres := resultantFac f (derivative f) d (d - 1) (mul_nonneg (Nat.cast_nonneg _) hL0Aux)
    (fun k => (hfB k).trans (le_mul_of_one_le_left hL0Aux hd1Aux)) hDerEq3
  rw [← hcf] at hres
  have hA1: (1: ℝ) ≤ |((optionLeftEqEval2 F 1 0: ℤ): ℝ)| := by exact_mod_cast Int.one_le_abs ha
  have hCoeffMemL: |((optionLeftEqEval2 F 1 0: ℤ): ℝ)| ≤ IsOpenIsConnected F := by rw [coeff90 hhom]; exact coeffBd2 F _
  have hcomapA: (1: ℝ) ≤ |((c: ℤ): ℝ)| := by exact_mod_cast Int.one_le_abs hc
  unfold Arithmetic.intHt
  rw [Int.cast_mul, abs_mul, max_eq_right (one_le_mul_of_one_le_of_one_le hA1 hcomapA)]
  exact logE6 hd (by omega) hA1 hCoeffMemL hcomapA hres
/-- 化简证映射无平方因子 -/
theorem squarefreeMvP3 (p: ℕ) [Fact p.Prime] {d: ℕ} {F: MvPolynomial (Fin 2) ℤ}
    {P: (MvPolynomial (Fin 1) ℤ)[X]} (hP: MvPolynomial.finSuccEquiv ℤ 1 F = P) (hd: 1 ≤ d)
    (hhom: F.IsHomogeneous d) (m0: Fin 1 →₀ ℕ) (hpa: ¬ (p: ℤ) ∣ optionLeftEqEval2 F 1 0)
    (hpc: ¬ (p: ℤ) ∣ (resultant P (derivative P) d (d - 1)).coeff m0) :
    Squarefree (MvPolynomial.map (Int.castRingHom (APF.ResGeo.PFC p)) F) := by
  refine squarefreeMap2 (K := APF.ResGeo.PFC p) (Int.castRingHom _) hP hd
    (fun k hk => by rw [← hP]; exact mvPEqZero12 hhom hk)
    (by rw [← hP, mvP124 hhom, coeff90 hhom]) (castNeZero p hpa) ?_
  intro h
  apply castNeZero p hpc
  rw [← MvPolynomial.coeff_map, h]
  simp
end IsHomSquarefree
open Polynomial IsHomSquarefree in
/-- 选取D使D≠0 -/
theorem mvPEquiv5: MvPAr3 := by
  intro d F hd hF ha
  obtain ⟨hhom, hsq⟩ := hF
  obtain ⟨P, hP⟩: ∃ P, MvPolynomial.finSuccEquiv ℤ 1 F = P := ⟨_, rfl⟩
  have hMvPEqZero2: ∀ k: ℕ, (P.coeff k).IsWeightedHomogeneous (fun _: Fin 1 => (1: ℤ))
      ((d: ℤ) - k) := by
    intro k; rw [← hP]; exact mvPGtSub hhom k
  have hr0 := IsHomSquarefree.resultantNeZero hhom hsq ha
  rw [hP] at hr0
  obtain ⟨m0, htRank, huniq⟩ := m0Id hMvPEqZero2 d (d - 1)
  have hc: (resultant P (derivative P) d (d - 1)).coeff m0 ≠ 0 := by
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hr0
    rw [← huniq m hm]
    exact hm
  refine ⟨optionLeftEqEval2 F 1 0 * (resultant P (derivative P) d (d - 1)).coeff m0, mul_ne_zero ha hc,
    resultantLeLog hP hd hhom ha m0 htRank hc, ?_⟩
  intro p _ hpD
  have hpa: ¬ (p: ℤ) ∣ optionLeftEqEval2 F 1 0 := fun h => hpD (dvd_mul_of_dvd_left h _)
  have hpc: ¬ (p: ℤ) ∣ (resultant P (derivative P) d (d - 1)).coeff m0 :=
    fun h => hpD (dvd_mul_of_dvd_right h _)
  exact ⟨hpa, squarefreeMvP3 p hP hd hhom m0 hpa hpc⟩
end ExpBd.RothTheorem
end
end

/- P.M74519 -/
section
section
namespace ExpBd.RothTheorem
open MvPolynomial
variable {K: Type} [Field K]
/-- 分类得monomial t c=C c*(X i^t i*X k^t k) -/
theorem monomialEqPow3 {i k: Fin 2} (hik: i ≠ k) (t: Fin 2 →₀ ℕ) (c: K) :
    monomial t c = C c * (X i^t i * X k^t k) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  fin_cases i <;> fin_cases k <;> simp [mul_comm] at hik ⊢
/-- 分类得t i+t k=m -/
theorem addEqQ {i k: Fin 2} (hik: i ≠ k) {f: MvPolynomial (Fin 2) K} {m: ℕ}
    (hf: f.IsHomogeneous m) {t: Fin 2 →₀ ℕ} (ht: t ∈ f.support): t i + t k = m := by
  have h := hf (mem_support_iff.mp ht)
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] at h
  fin_cases i <;> fin_cases k <;> simp_all
  omega
/-- 用外延性得t=s -/
theorem tEqS {i k: Fin 2} (hik: i ≠ k) {s t: Fin 2 →₀ ℕ} (hi: t i = s i)
    (hk: t k = s k) :
    t = s := by
  ext l
  fin_cases i <;> fin_cases k <;> fin_cases l <;> simp_all
/-- 用a+b控制总次 -/
theorem mvPLeAdd8 (i k: Fin 2) (a b: ℕ) :
    (X i^a * X k^b: MvPolynomial (Fin 2) K).totalDegree ≤ a + b :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_X_pow, totalDegree_X_pow])
/-- 选取s使s k≤t k -/
theorem suppBd12 {f: MvPolynomial (Fin 2) K} (hf: f ≠ 0) (k: Fin 2) :
    ∃ s ∈ f.support, ∀ t ∈ f.support, s k ≤ t k :=
  f.support.exists_min_image (fun t => t k)
    (Finset.nonempty_iff_ne_empty.mpr fun h => hf (support_eq_empty.mp h))
/-- 要求存在u满足有界条件 -/
def MvPDeg46 (f: MvPolynomial (Fin 2) K) (k: Fin 2) (m N D: ℕ)
    (g: MvPolynomial (Fin 2) K): Prop :=
  ∃ u v: MvPolynomial (Fin 2) K, g = u * f + v * X k^N ∧ u.totalDegree ≤ D - m ∧
      v.totalDegree ≤ D - N
/-- 化简证环化简得MvPDeg46 f k m N D 0 -/
theorem MvPDeg46.aevalIff {f: MvPolynomial (Fin 2) K} {k: Fin 2} {m N D: ℕ}: MvPDeg46 f k m
    N D 0 :=
  ⟨0, 0, by ring, by simp, by simp⟩
/-- 环化简得MvPDeg46 f k m N D (g₁+g₂) -/
theorem MvPDeg46.add {f: MvPolynomial (Fin 2) K} {k: Fin 2} {m N D: ℕ}
    {g₁ g₂: MvPolynomial (Fin 2) K}
    (h₁: MvPDeg46 f k m N D g₁) (h₂: MvPDeg46 f k m N D g₂): MvPDeg46 f k m N D
        (g₁ + g₂) := by
  obtain ⟨u₁, v₁, rfl, hu₁, hv₁⟩ := h₁
  obtain ⟨lamSm, v₂, rfl, hu₂, hv₂⟩ := h₂
  exact ⟨u₁ + lamSm, v₁ + v₂, by ring, (totalDegree_add _ _).trans (max_le hu₁ hu₂),
    (totalDegree_add _ _).trans (max_le hv₁ hv₂)⟩
/-- 环化简得MvPDeg46 f k m N D (C c*g) -/
theorem MvPDeg46.polyAbs {f: MvPolynomial (Fin 2) K} {k: Fin 2} {m N D: ℕ}
    {g: MvPolynomial (Fin 2) K}
    (c: K) (h: MvPDeg46 f k m N D g): MvPDeg46 f k m N D (C c * g) := by
  obtain ⟨u, v, rfl, hu, hvAux⟩ := h
  exact ⟨C c * u, C c * v, by ring, (totalDegree_mul _ _).trans
      (by rw [totalDegree_C, zero_add]; exact hu),
    (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hvAux)⟩
/-- 推出MvPDeg46 f k m N (a+b) (X i^a*X k^b) -/
theorem addLePow85 {i k: Fin 2} (hik: i ≠ k) {f: MvPolynomial (Fin 2) K} {m: ℕ}
    (hf: f.IsHomogeneous m) {s: Fin 2 →₀ ℕ} (hs: s ∈ f.support)
        (hminAux: ∀ t ∈ f.support, s k ≤ t k)
    (N: ℕ): ∀ a b: ℕ, s k ≤ b → m + N ≤ a + b + 1 + s k →
      MvPDeg46 f k m N (a + b) (X i^a * X k^b) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  intro b hb hab
  by_cases isIntAdj72: N ≤ b
  · refine ⟨0, X i^a * X k^(b - N), ?_, by simp, ?_⟩
    · rw [zero_mul, zero_add, mul_assoc, ← pow_add, Nat.sub_add_cancel isIntAdj72]
    · exact (mvPLeAdd8 i k a (b - N)).trans (by omega)
  push Not at isIntAdj72
  have hsum := addEqQ hik hf hs
  have hsi: s i ≤ a := by omega
  have hc0: f.coeff s ≠ 0 := mem_support_iff.mp hs
  have hsplit: f = monomial s (f.coeff s) + ∑ t ∈ f.support.erase s, monomial t (f.coeff t) :=
    (as_sum f).trans (Finset.add_sum_erase f.support (fun t => monomial t (f.coeff t)) hs).symm
  have hmono: monomial s (f.coeff s) = f - ∑ t ∈ f.support.erase s, monomial t (f.coeff t) :=
    eq_sub_iff_add_eq.mpr hsplit.symm
  have h1: X i^a * X k^b =
      C (f.coeff s)⁻¹ * (X i^(a - s i) * X k^(b - s k)) * monomial s (f.coeff s) := by
    rw [monomialEqPow3 hik]
    have e1: (X i: MvPolynomial (Fin 2) K)^a = X i^(a - s i) * X i^s i := by
      rw [← pow_add, Nat.sub_add_cancel hsi]
    have e2: (X k: MvPolynomial (Fin 2) K)^b = X k^(b - s k) * X k^s k := by
      rw [← pow_add, Nat.sub_add_cancel hb]
    have hC: C (f.coeff s)⁻¹ * C (f.coeff s) = (1: MvPolynomial (Fin 2) K) := by
      rw [← C_mul, inv_mul_cancel₀ hc0, C_1]
    rw [e1, e2]
    linear_combination (-(X i^(a - s i) * X i^s i * (X k^(b - s k) * X k^s k))) * hC
  have h2: X i^a * X k^b = C (f.coeff s)⁻¹ * (X i^(a - s i) * X k^(b - s k)) * f +
      ∑ t ∈ f.support.erase s,
        C (-((f.coeff s)⁻¹ * f.coeff t)) * (X i^(a - s i + t i) * X k^(b - s k + t k)) := by
    rw [h1, hmono, mul_sub, sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [monomialEqPow3 hik, pow_add, C_neg, C_mul]
    ring
  rw [h2]
  refine MvPDeg46.add
      ⟨C (f.coeff s)⁻¹ * (X i^(a - s i) * X k^(b - s k)), 0, by ring, ?_, by simp⟩ ?_
  · exact (totalDegree_mul _ _).trans (by
      rw [totalDegree_C, zero_add]
      exact (mvPLeAdd8 i k _ _).trans (by omega))
  · refine Finset.sum_induction _ (MvPDeg46 f k m N (a + b))
      (fun _ _ => MvPDeg46.add) MvPDeg46.aevalIff
      fun t ht => MvPDeg46.polyAbs _ ?_
    obtain ⟨htsAux, htf⟩ := Finset.mem_erase.mp ht
    have hPrimesLog := addEqQ hik hf htf
    have mul19: s k < t k := by
      refine lt_of_le_of_ne (hminAux t htf) fun h => htsAux (tEqS hik ?_ h.symm)
      omega
    have hab': a - s i + t i + (b - s k + t k) = a + b := by omega
    have key := ih (a - s i + t i) (by omega) (b - s k + t k) (by omega) (by omega)
    rwa [hab'] at key
/-- 由pow_add推得mvPPowAdd2 -/
theorem mvPPowAdd2: MvPIsHom54 := by
  intro K _ h δ H hh hhom hδ
  have e1: (X 1: MvPolynomial (Fin 2) K)^(2 * H) = X 1^(H + δ) * X 1^(H - δ) := by
    rw [← pow_add]; congr 1; omega
  constructor
  · obtain ⟨s, hs, hminAux⟩ := suppBd12 hh 1
    have hsum := addEqQ (by decide: (0: Fin 2) ≠ 1) hhom hs
    obtain ⟨u, v, huv, hu, hvAux⟩ := addLePow85
        (by decide: (0: Fin 2) ≠ 1) hhom hs hminAux
      (2 * H + δ) (2 * H) (H + δ) (by omega) (by omega)
    refine ⟨u, v, hu.trans (by omega), hvAux.trans (by omega), ?_⟩
    have e2: (X 1: MvPolynomial (Fin 2) K)^(3 * H) = X 1^(2 * H + δ) * X 1^(H - δ) := by
      rw [← pow_add]; congr 1; omega
    rw [mul_pow, e1, e2]
    linear_combination (X 1: MvPolynomial (Fin 2) K)^(H - δ) * huv
  · obtain ⟨s, hs, hminAux⟩ := suppBd12 hh 0
    have hsum := addEqQ (by decide: (1: Fin 2) ≠ 0) hhom hs
    obtain ⟨u, v, huv, hu, hvAux⟩ := addLePow85
        (by decide: (1: Fin 2) ≠ 0) hhom hs hminAux
      (3 * H) (H + δ) (2 * H) (by omega) (by omega)
    refine ⟨u, X 1^(H - δ) * v, hu.trans (by omega),
      (totalDegree_mul _ _).trans (by rw [totalDegree_X_pow]; omega), ?_⟩
    rw [mul_pow, e1]
    linear_combination (X 1: MvPolynomial (Fin 2) K)^(H - δ) * huv
end ExpBd.RothTheorem
end
end

/- P.M61144 -/
section
namespace ExpBd.RothTheorem
open Arithmetic Arithmetic.Roth
/-- 选取多元式满足h.IsHomogeneous -/
theorem facMulLeMul: PrP115 := by
  intro n N p _ hn hp K _ _ Q γ h₀ h₁ h₂
  obtain ⟨m, rfl⟩: ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have le: WittVan.fac5 2 m (N + 1) ≤ expTheorem (2 * m) N :=
    calc _ ≤ (N + 2 * m + 4) * (N + 2 * m + 4) * (N + 2 * m + 4)^(2 * m) *
          (N + 2 * m + 4)^(2 * m) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
            ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)))
            (Nat.pow_le_pow_left (by omega) _)
      _ = (N + 2 * m + 4)^(2 * (2 * m) + 2) := by generalize N + 2 * m + 4 = x; ring
  obtain ⟨h, δ, a, b, c, e⟩ := WittVan.elim p K 2 m (N + 1) Q γ (by omega) (le.trans_lt hp) h₀
    h₁ (h₂.trans (Nat.cast_le.2 (Nat.le_succ N)))
  refine ⟨h, δ, a, b, c.trans le, ?_⟩
  convert e using 2
  push_cast
  ring
end ExpBd.RothTheorem
end

/- P.M57823 -/
section
namespace ExpBd.RothTheorem
open Arithmetic Arithmetic.Roth
/-- 推出AdmH arRoth30 IsRothAdmissible -/
theorem lamInlKey: AdmH arRoth30 IsRothAdmissible :=
  admH3 lamH7 lam56
      unfoldLeMu mvPEquiv5
    inlKey2 haveP11 sfUnfold2 facMulLeMul
    mvPPowAdd2 expTheorem3 haveP9
end ExpBd.RothTheorem
end

/- P.M11173 -/
section
section
noncomputable section
namespace ExpBd.RothTheorem
open Arithmetic Arithmetic.Roth MvPolynomial
/-- 改写证F非零 -/
private theorem fNeZero5 {d: ℕ} {F: MvPolynomial (Fin 2) ℤ} (hF: IsHomSquarefree d F): F
    ≠ 0 := by
  rintro rfl
  have h := hF.2
  rw [map_zero] at h
  exact not_squarefree_zero h
/-- 推出0≤IsOpenIsConnected Φ -/
private theorem valNonneg122 (Φ: MvPolynomial (Fin 2) ℤ): 0 ≤ IsOpenIsConnected Φ :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _
/-- 转换数域得1≤IsOpenIsConnected Φ -/
private theorem oneBd187 {Φ: MvPolynomial (Fin 2) ℤ} (hΦ: Φ ≠ 0): 1 ≤ IsOpenIsConnected Φ := by
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hΦ)
  have h0: Φ.coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
  have h1: (1: ℝ) ≤ |(Φ.coeff m: ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h0
  exact h1.trans (Finset.single_le_sum (f := fun m => |(Φ.coeff m: ℝ)|) (fun _ _ => abs_nonneg _)
      hm)
/-- 环化简证使乘s的积与x相等 -/
private theorem mul833 (x: ℤ): ∃ s: ℤ, |s| = 1 ∧ s * |x| = x := by
  rcases le_total 0 x with h | h
  · exact ⟨1, by simp, by rw [abs_of_nonneg h, one_mul]⟩
  · exact ⟨-1, by simp, by rw [abs_of_nonpos h]; ring⟩
/-- 选取多元式满足IsHomSquarefree -/
theorem max25 {d: ℕ} {F: MvPolynomial (Fin 2) ℤ} (hF: IsHomSquarefree d F) {x y: ℤ}
    (hxy: IsCoprime x y) :
    ∃ (G: MvPolynomial (Fin 2) ℤ) (u v: ℤ), IsHomSquarefree d G ∧ IsOpenIsConnected G ≤ IsOpenIsConnected F ∧ 0 ≤ u ∧ u ≤ v ∧
      v = max |x| |y| ∧ IsCoprime u v ∧ optionLeftEqEval2 G u v = optionLeftEqEval2 F x y := by
  obtain ⟨s, hs, hsx⟩ := mul833 x
  obtain ⟨r, hr, hryAux⟩ := mul833 y
  have hdetAux: s * r = 1 ∨ s * r = -1 := by
    have h: |s * r| = 1 := by rw [abs_mul, hs, hr, one_mul]
    exact (abs_eq zero_le_one).mp h
  obtain ⟨a, b, hab⟩ := hxy
  rcases le_total |x| |y| with h | h
  · refine ⟨mvP108 s 0 0 r F, |x|, |y|, mvP267 ?_ hF, ?_, abs_nonneg x, h,
      (max_eq_right h).symm, ⟨a * s, b * r, by linear_combination hab + a * hsx + b * hryAux⟩, ?_⟩
    · rcases hdetAux with h1 | h1
      · left; linear_combination h1
      · right; linear_combination h1
    · simpa [hs, hr] using mvPLeMax2 s 0 0 r hF.1
    · rw [mvPEqAdd]
      simp only [zero_mul, add_zero, zero_add, hsx, hryAux]
  · refine ⟨mvP108 0 s r 0 F, |y|, |x|, mvP267 ?_ hF, ?_, abs_nonneg y, h,
      (max_eq_left h).symm, ⟨b * r, a * s, by linear_combination hab + a * hsx + b * hryAux⟩, ?_⟩
    · rcases hdetAux with h1 | h1
      · right; linear_combination -h1
      · left; linear_combination -h1
    · simpa [hs, hr] using mvPLeMax2 0 s r 0 hF.1
    · rw [mvPEqAdd]
      simp only [zero_mul, add_zero, zero_add, hsx, hryAux]
/-- 用H控制对数 -/
theorem logLeH2 {d C: ℕ} {L L' H: ℝ} (hL: 1 ≤ L) (hL': 0 < L') (hle: L' ≤ ((d: ℝ) +
    2)^d * L)
    (hH: ((C: ℝ) + 1) * ((d: ℝ) + 2)^2 * (1 + Real.log L) ≤ H): (C: ℝ) * (1 + Real.log L') ≤
        H := by
  have diffExp: Real.log L' ≤ d * Real.log ((d: ℝ) + 2) + Real.log L := by
    have h := Real.log_le_log hL' hle
    rwa [Real.log_mul (by positivity) (by linarith: (0: ℝ) < L).ne', Real.log_pow] at h
  have hlg: Real.log ((d: ℝ) + 2) ≤ (d: ℝ) + 1 := by
    have h := Real.log_le_sub_one_of_pos (by positivity: (0: ℝ) < (d: ℝ) + 2)
    linarith
  have hℓ: 0 ≤ Real.log L := Real.log_nonneg hL
  have hd0Aux: (0: ℝ) ≤ d := Nat.cast_nonneg d
  have hdl: (d: ℝ) * Real.log ((d: ℝ) + 2) ≤ d * ((d: ℝ) + 1) := mul_le_mul_of_nonneg_left hlg
      hd0Aux
  have hq: 0 ≤ (((d: ℝ) + 2)^2 - 1) * Real.log L := mul_nonneg (by nlinarith) hℓ
  have hX: 1 + Real.log L' ≤ ((d: ℝ) + 2)^2 * (1 + Real.log L) := by nlinarith
  have hClBallMem: 0 ≤ ((d: ℝ) + 2)^2 * (1 + Real.log L) := by positivity
  have hC0Aux: (0: ℝ) ≤ C := Nat.cast_nonneg C
  calc (C: ℝ) * (1 + Real.log L') ≤ (C: ℝ) * (((d: ℝ) + 2)^2 * (1 + Real.log L)) :=
        mul_le_mul_of_nonneg_left hX hC0Aux
    _ ≤ ((C: ℝ) + 1) * ((d: ℝ) + 2)^2 * (1 + Real.log L) := by nlinarith
    _ ≤ H := hH
/-- 推出DerLam2 d κ 0 (arRoth20 C d) F -/
theorem unfoldMax3: MvP9 := by
  intro d C κ _ hPos F hF
  unfold DerLam2
  intro x y hxy hNeA hFieldTermLeMul
  obtain ⟨G, u, v, hG, monic37, hu, huv, hvAux, hcop, htRank⟩ := max25 hF hxy
  obtain ⟨j, hj1, hjd, hj⟩ := addNeZero hG
  have hF': IsHomSquarefree d (mvP108 (-(j: ℤ)) 1 1 0 G) := mvP267 (Or.inr (by ring)) hG
  have h10Aux: optionLeftEqEval2 (mvP108 (-(j: ℤ)) 1 1 0 G) 1 0 ≠ 0 := by
    rw [mvPEqAdd]
    simpa using hj
  have hxv: |x| ≤ v := hvAux ▸ le_max_left _ _
  have hyv: |y| ≤ v := hvAux ▸ le_max_right _ _
  have hv0Aux: 0 < v := by
    rcases lt_or_ge 0 v with h0 | h0
    · exact h0
    exfalso
    have hx0: x = 0 := abs_nonpos_iff.mp (hxv.trans h0)
    have hy0: y = 0 := abs_nonpos_iff.mp (hyv.trans h0)
    subst hx0 hy0
    exact not_isCoprime_zero_zero hxy
  have hCardEqMulLeMul_2: (1: ℤ) ≤ j := by exact_mod_cast hj1
  have hRk13: (j: ℤ) ≤ d + 1 := by exact_mod_cast hjd
  have hd0Aux: (0: ℤ) ≤ d := Nat.cast_nonneg d
  have hw: v ≤ u + j * v := by nlinarith
  have hw': u + j * v ≤ (d + 2) * v := by nlinarith
  have hIsCoprimeEqPowLeft: IsCoprime v (u + j * v) := by
    obtain ⟨a, b, hab⟩ := hcop
    exact ⟨b - a * j, a, by linear_combination hab⟩
  have hvalAux: optionLeftEqEval2 (mvP108 (-(j: ℤ)) 1 1 0 G) v (u + j * v) = optionLeftEqEval2 F x y := by
    rw [mvPEqAdd, ← htRank]
    congr 1 <;> ring
  have hLF: 1 ≤ IsOpenIsConnected F := oneBd187 (fNeZero5 hF)
  have hLoc5: 0 < IsOpenIsConnected (mvP108 (-(j: ℤ)) 1 1 0 G) :=
    lt_of_lt_of_le one_pos (oneBd187 (fNeZero5 hF'))
  have logDiscr_23: IsOpenIsConnected (mvP108 (-(j: ℤ)) 1 1 0 G) ≤ ((d: ℝ) + 2)^d * IsOpenIsConnected F := by
    have hmax: max (|-(j: ℤ)| + |1|) (|1| + |0|) ≤ (d: ℤ) + 2 := by
      apply max_le <;> simp <;> omega
    have hMaxEqDivNonneg: (0: ℤ) ≤ max (|-(j: ℤ)| + |1|) (|1| + |0|) := le_max_of_le_right (by positivity)
    have h2: ((max (|-(j: ℤ)| + |1|) (|1| + |0|): ℤ): ℝ) ≤ (d: ℝ) + 2 := by exact_mod_cast hmax
    have h3: (0: ℝ) ≤ ((max (|-(j: ℤ)| + |1|) (|1| + |0|): ℤ): ℝ) := by exact_mod_cast hMaxEqDivNonneg
    calc IsOpenIsConnected (mvP108 (-(j: ℤ)) 1 1 0 G)
        ≤ ((max (|-(j: ℤ)| + |1|) (|1| + |0|): ℤ): ℝ)^d * IsOpenIsConnected G := mvPLeMax2 _ _ _ _ hG.1
      _ ≤ ((d: ℝ) + 2)^d * IsOpenIsConnected F :=
        mul_le_mul (pow_le_pow_left₀ h3 h2 d) monic37 (valNonneg122 G) (by positivity)
  have hMax13: max14 x y = (v: ℝ) := by
    simp only [max14, hvAux, Int.cast_max, Int.cast_abs]
  have hsh: ((arRoth20 C d: ℕ): ℝ) = ((C: ℝ) + 1) * ((d: ℝ) + 2)^2 := by
    unfold arRoth20
    push_cast
    ring
  rw [hsh, hMax13] at hFieldTermLeMul
  have hLogLeR: (v: ℝ) ≤ ((u + (j: ℤ) * v: ℤ): ℝ) := by exact_mod_cast hw
  have hminAux: min (v: ℝ) ((u + (j: ℤ) * v: ℤ): ℝ) = v := min_eq_left hLogLeR
  have hC: (C: ℝ) * (1 + Real.log (IsOpenIsConnected (mvP108 (-(j: ℤ)) 1 1 0 G))) ≤
      Real.log (min (v: ℝ) ((u + (j: ℤ) * v: ℤ): ℝ)) := by
    rw [hminAux]
    exact logLeH2 hLF hLoc5 logDiscr_23 hFieldTermLeMul
  have hpos := hPos (mvP108 (-(j: ℤ)) 1 1 0 G) hF' h10Aux
  unfold IsCoprimeLog3 at hpos
  have key := hpos v (u + j * v) hv0Aux (by linarith) hIsCoprimeEqPowLeft (by nlinarith) hw' (by rw [hvalAux]; exact
      hNeA)
    hC
  simp only [hminAux, hvalAux] at key
  rw [sub_zero, hMax13]
  exact key
end ExpBd.RothTheorem
end
end
end

/- P.M51623 -/
section
namespace Arithmetic
/-- 核验有理数域中的UnifBudget -/
theorem AbcPoly.cardAr2: RationalAbc.UnifBudget IntegerPrimeVanishingCriterion (AbcPoly.towerSz AbcPoly.ar7) :=
  AbcPoly.uniformPrimeVanishing_of_lifting_inputs @AbcPoly.prCoeff @E.WidthExpThry.ar60
end Arithmetic
end

/- P.M00090 -/
section
namespace ExpBd.RothTheorem
open Arithmetic Arithmetic.Roth Arithmetic.AbcPoly
section ContainsSpecialLinearTopCondition
variable {x y a b: ℕ}
/-- 显式界中有x*y≤2^(a+b) -/
private theorem eNNRealBd2 (h: x ≤ 2^a) (h': y ≤ 2^b): x * y ≤ 2^(a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add 2 a b).symm
/-- 显式界中有x^k≤2^(a*k) -/
private theorem powBd45 (h: x ≤ 2^a) (k: ℕ): x^k ≤ 2^(a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul 2 a k).symm
/-- 显式界中有x≤2^b -/
private theorem xLePow3 (h: x ≤ 2^a) (hab: a ≤ b): x ≤ 2^b := h.trans (Nat.pow_le_pow_right
    two_pos hab)
/-- 用幂律证整数运算得x+y≤2^(a+1) -/
private theorem eNNRealBd (h: x ≤ 2^a) (h': y ≤ 2^b) (hab: b ≤ a): x + y ≤ 2^(a + 1) := by
  have := xLePow3 h' hab
  rw [pow_succ]
  omega
/-- 显式界中有x+1≤2^(a+1) -/
private theorem addLePow9 (h: x ≤ 2^a): x + 1 ≤ 2^(a + 1) := eNNRealBd h (b := 0) le_rfl
    (Nat.zero_le a)
end ContainsSpecialLinearTopCondition
/-- 显式界中有x≤2^x -/
private theorem indicatorE4 (x: ℕ): x ≤ 2^x := Nat.lt_two_pow_self.le
/-- 用2的幂控制towerSz -/
theorem arLePow4 {n k P: ℕ} (hP: 3 ≤ P) (hn: 26 ≤ n) (nlA: n ≤ 2^(5 * P))
    (hk: k ≤ 2^(45 * (P * n))): towerSz ar7 3 2 n k ≤ 2^(2^51 * (P^2 * n^2 *
        n)) := by
  simp only [towerSz, RationalAbc.ar16, towerSz3, constConst2, RationalAbc.towerSz2]
  rw [show (2 * 2 + 3) * ((4 * 2 + 2) * 3) = 210 from rfl]
  have u: 26 * P ≤ P * n := by nlinarith
  have v: 3 * (P * n * n) ≤ P^2 * n^2 := by nlinarith [Nat.zero_le (P * n * n)]
  have v': P * n ≤ P * n * n := Nat.le_mul_of_pos_right _ (by omega)
  have frame7 := powBd45 hk 8
  have hX: 2 * (1000 * k^8) + 2 ≤ 2^(361 * (P * n)) :=
    xLePow3 (eNNRealBd (eNNRealBd2 (show 2 ≤ 2^1 by norm_num) (eNNRealBd2 (show 1000 ≤ 2^10 by norm_num) frame7))
      (show 2 ≤ 2^1 by norm_num) (by omega)) (by omega)
  have hR: (2 * (1000 * k^8) + 2)^((4 * 2 + 14) * (210 * n) + 10 * (2 + 2)) ≤ 2^(1668542 *
      (P * n * n)) :=
    xLePow3 (powBd45 hX _) ((Nat.mul_le_mul_left _ (show _ ≤ 4622 * n by omega)).trans_eq (by ring))
  have hE: ar27 2 (1000 * k^8) ≤ 2^(7220 * (P * n)) := xLePow3 (powBd45 hX _) (by omega)
  have hD: logLog 210 n (ar27 2 (1000 * k^8)) ≤ 2^(2130000 * (P^2 * n^2))
      := by
    have hb := eNNRealBd2 (show 210 ≤ 2^8 by norm_num) nlA
    have hd: sqrtLog (210 * n)^2 ≤ 78 * P :=
      (powLeAdd6 (eNNRealBd2 (show 6 ≤ 2^3 by norm_num) hb)).trans (by omega)
    have hl: Nat.log 2 n + 2 ≤ 6 * P := by
      have := (Nat.log_mono_right (b := 2) nlA).trans_eq (Nat.log_pow one_lt_two _)
      omega
    have h₁: 210 * (Nat.log 2 n + 2) * n^2 * sqrtLog (210 * n)^2 ≤ 98280 * (P^2 * n^2)
        :=
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)) hd).trans_eq (by ring)
    have h₂ := xLePow3 (b := 28890 * (P * n)) (eNNRealBd2 (eNNRealBd2 (eNNRealBd2 (eNNRealBd2 (show 128 ≤ 2^7 by
        norm_num)
      (powBd45 nlA 3)) (hd.trans (indicatorE4 _))) (powBd45 hb 4)) (powBd45 hE 4)) (by omega)
    have h₃: 28890 * (P * n) * (210 * n) = 6066900 * (P * n * n) := by ring
    exact xLePow3 (eNNRealBd2 (eNNRealBd2 (show 4 ≤ 2^2 by norm_num) (Nat.pow_le_pow_right two_pos h₁))
        (powBd45 h₂ _)) (by omega)
  generalize (2 * (1000 * k^8) + 2)^((4 * 2 + 14) * (210 * n) + 10 * (2 + 2)) = R at hR ⊢
  generalize logLog 210 n (ar27 2 (1000 * k^8)) = D at hD ⊢
  have w₁: n^2 ≤ P^2 * n^2 := Nat.le_mul_of_pos_left _ (by positivity)
  generalize P^2 * n^2 = W at *
  have hQ := xLePow3 (b := 2^32 * W) (eNNRealBd2 (powBd45 (eNNRealBd2 (show 100 ≤ 2^7 by norm_num)
    (powBd45 (eNNRealBd2 (addLePow9 hR) (powBd45 hD 2)) 3)) 200) (powBd45 (show 3 ≤ 2^2 by norm_num) (100
        * n^2))) (by omega)
  have hK: E.WidthExpThry.max5 n * 530 ≤ 2^17 * n := by
    unfold E.WidthExpThry.max5 max18
    omega
  have hL: ar7 n ((R + 1) * D^2) ≤ 2^(2^49 * (W * n)) :=
    xLePow3 (powBd45 hQ _) ((Nat.mul_le_mul_left _ hK).trans_eq (by ring))
  have w₃: W ≤ W * n := Nat.le_mul_of_pos_right W (by omega)
  exact xLePow3 (powBd45 (eNNRealBd2 (eNNRealBd2 (show 10^4 ≤ 2^14 by norm_num) frame7) (addLePow9 (eNNRealBd2
      (addLePow9 hL) hR))) 2)
    (by omega)
/-- 用2^(45*(P*n))控制arRoth30 -/
theorem powBd1353 {n d t P: ℕ} (hP: 3 ≤ P) (hn: 26 ≤ n) (nlA: n ≤ 2^(5 * P)) (hd: d ≤ 2^P)
    (hdt: d * (t + 1) ≤ 2^P): arRoth30 n d (arRoth9 t) ≤ 2^(45 * (P * n)) := by
  have u: 26 * P ≤ P * n := by nlinarith
  have he: arRoth13 n d (arRoth9 t) ≤ 2^(9 + 5 * P + P + P) :=
    (show arRoth13 n d (arRoth9 t) = 384 * n * d * (d * (t + 1)) by unfold arRoth13 arRoth9; ring).trans_le
      (eNNRealBd2 (eNNRealBd2 (eNNRealBd2 (show 384 ≤ 2^9 by norm_num) nlA) hd) hdt)
  have powBdA3 := eNNRealBd2 (show 4 ≤ 2^2 by norm_num) nlA
  have hE: expTheorem (2 * (n - 1)) (arRoth13 n d (arRoth9 t)) ≤ 2^(44 * (P * n)) :=
    xLePow3 (powBd45 (xLePow3 (b := 11 * P) ((show _ ≤ _ + 4 * n by omega).trans (eNNRealBd he powBdA3 (by
        omega))) (by omega)) _)
      ((Nat.mul_le_mul_left _ (show _ ≤ 4 * n by omega)).trans_eq (by ring))
  have hK: arRoth12 n d (arRoth9 t) ≤ 2^(44 * (P * n)) :=
    xLePow3 (eNNRealBd2 (eNNRealBd2 ((Nat.sub_le d 1).trans hd) ((show n + 2 ≤ 4 * n by omega).trans powBdA3))
        (addLePow9 he)) (by omega)
  have h₁ := xLePow3 (b := 44 * (P * n)) powBdA3 (by omega)
  have h₂ := xLePow3 (b := 44 * (P * n)) he (by omega)
  have h₃ := xLePow3 (b := 44 * (P * n)) (eNNRealBd2 (show 8 ≤ 2^3 by norm_num) (addLePow9 (addLePow9 hd)))
      (by omega)
  refine xLePow3 (a := 44 * (P * n) + 5) ?_ (by omega)
  unfold arRoth30 arRoth53
  rw [pow_add]
  omega
/-- 用xLePow3推出RothThresholds -/
theorem roth_with_explicit_powerOfTwo_threshold :
    RothThresholds fun d t => 2^(2^64 * (t + 1)^6 * (Nat.log 2 (d * (t + 1)) + 2)^5) := by
  intro d t hd f h₁ h₂ α h₃ x y hy hC
  refine rothBd _ (binVan (J₀ := towerSz ar7 3 2) (Q :=
      towerSz ar7 3 2)
    (fun n d t hn _ => cardAr2 (Fin 3) Unit (Fin 2) n 2 3 _ (by simp) (by simp) (by simp) (by
        norm_num)
      (nLeAdd2 n d t).2.1 (by omega) (nLeAdd2 n d t).1 (by
          have := (nLeAdd2 n d t).2.1; omega))
    lamInlKey pushNegHG unfoldMax3) d t hd f h₁ h₂ α h₃ x y hy
        (le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 ?_) ?_) hC)
  · have hdt := (Nat.lt_pow_succ_log_self one_lt_two (d * (t + 1))).le
    have d₁: d ≤ d * (t + 1) := Nat.le_mul_of_pos_right d t.succ_pos
    have t₁: t + 1 ≤ d * (t + 1) := Nat.le_mul_of_pos_left _ (by omega)
    have l₁: 1 ≤ Nat.log 2 d := Nat.log_pos one_lt_two hd
    have l₂: Nat.log 2 d ≤ Nat.log 2 (d * (t + 1)) := Nat.log_mono_right d₁
    have sq: 1 ≤ (t + 1)^2 := Nat.one_le_pow _ _ t.succ_pos
    obtain ⟨P, ePA⟩: ∃ P, P = Nat.log 2 (d * (t + 1)) + 2 := ⟨_, rfl⟩
    have hP: 3 ≤ P := by omega
    replace hdt: d * (t + 1) ≤ 2^P := xLePow3 hdt (by omega)
    have n₁: 26 ≤ log29 d t := by unfold log29; nlinarith
    have n₂: log29 d t ≤ 12 * P * (t + 1)^2 := by unfold log29; nlinarith
    have nlA: log29 d t ≤ 2^(5 * P) := xLePow3 (n₂.trans (eNNRealBd2 (eNNRealBd2 (show 12 ≤ 2^4 by
        norm_num) (indicatorE4 P))
      (powBd45 (t₁.trans hdt) 2))) (by omega)
    have hk := powBd1353 hP n₁ nlA (d₁.trans hdt) hdt
    have hB := arLePow4 hP n₁ nlA hk
    have top: P^2 * log29 d t^2 * log29 d t ≤ 1728 * ((t + 1)^6 * P^5) :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left n₂ 2)) n₂).trans_eq (by ring)
    have low: P * log29 d t ≤ P^2 * log29 d t^2 * log29 d t :=
      Nat.mul_le_mul_right _ ((Nat.le_self_pow two_ne_zero P).trans (Nat.le_mul_of_pos_right _ (by
          positivity)))
    have u: 26 * P ≤ P * log29 d t := by nlinarith
    have rat4: d + 4 ≤ 2^(P + 1) := eNNRealBd (d₁.trans hdt) (show 4 ≤ 2^2 by norm_num) (by omega)
    have d₂: d + 2 ≤ 2^(P + 1) := by omega
    change _ ≤ 2^(2^64 * (t + 1)^6 * (Nat.log 2 (d * (t + 1)) + 2)^5)
    rw [← ePA, mul_assoc]
    exact xLePow3 (eNNRealBd2 rat4 (eNNRealBd (eNNRealBd2 (addLePow9 (eNNRealBd2 (addLePow9 (eNNRealBd hB hB le_rfl)) (powBd45
        (addLePow9 hk) 2)))
      (powBd45 d₂ 2)) (eNNRealBd2 (eNNRealBd2 (show 8 ≤ 2^3 by norm_num) d₂) (t₁.trans hdt)) (by omega)))
          (by omega)
  · have: coeffNorm f = ((∑ i ∈ f.support, |f.coeff i| : ℤ): ℝ) := by simp [coeffNorm]
    rw [this]
    exact add_nonneg zero_le_one (Real.log_intCast_nonneg _)
end ExpBd.RothTheorem
end

/- P.M45653 -/
section
namespace ExpBd.RothTheorem
open Arithmetic Arithmetic.Roth
/-- 用幂定义rothThreshold -/
def rothThreshold (e n: ℕ): ℕ :=
  2^(2^64 * (n + 1)^6 * (Nat.log 2 (e * (n + 1)) + 2)^5)
/-- 用两项之差控制(y: ℝ)的幂 -/
theorem effectiveRoth (n: ℕ) (f: Polynomial ℤ) (hf: 2 ≤ f.natDegree)
    (hirr: Irreducible (f.map (Int.castRingHom ℚ))) (α: ℝ) (hα: Polynomial.aeval α f = 0)
    (x y: ℤ) (hy: 0 < y)
    (hC: rothThreshold f.natDegree n * (1 + Real.log (∑ i ∈ f.support, |(f.coeff i: ℝ)|)) ≤
      Real.log y) :
    (y: ℝ)^(-2 - 1 / ((n: ℝ) + 1)) < |α - x / y| :=
  roth_with_explicit_powerOfTwo_threshold _ n hf f rfl hirr α hα x y hy hC
end ExpBd.RothTheorem
end


/-- 对次数至少二的不可约多项式的实根，在显式分母阈值以上给出有理逼近的严格下界。 -/
theorem Conjectures.Goldbach.AlreadRothThreshold : (by
  classical
  exact
    let rothExplicitThreshold (e n : ℕ) : ℕ :=
      2 ^ (2 ^ 64 * (n + 1) ^ 6 * (Nat.log 2 (e * (n + 1)) + 2) ^ 5)
    ∀ (n : ℕ) (f : Polynomial ℤ) (hf : 2 ≤ f.natDegree)
        (hirr : Irreducible (f.map (Int.castRingHom ℚ))) (α : ℝ) (hα : Polynomial.aeval α f = 0)
        (x y : ℤ) (hy : 0 < y)
        (hC : rothExplicitThreshold f.natDegree n * (1 + Real.log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)) ≤
          Real.log y),
        (y : ℝ) ^ (-2 - 1 / ((n : ℝ) + 1)) < |α - x / y|) := by
  exact @ExpBd.RothTheorem.effectiveRoth
