import Conjectures.Goldbach.AlreadRationalInjection.Foundation.FieldTransfer3

/-!
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
从 Arithmetic/project-03/src 移植到 4.36.0，沿用可读版命名及已验证的基础结构。
每节编号给出原路径。重组依赖、更改名称与局部实例、展开记号并补充中文说明。
通过多项式的构造和消失阶估计得到子空间界。用素分解及无穷位估计理想的对数范数。
-/

/- P.M56484 -/
/- 通过多项式的构造和消失阶估计得到子空间界。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 UFRep)
namespace IhCases
variable {ι V : Type}
end IhCases
section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → ℤ)
end
namespace FinRules
variable (T : FinRules)
end FinRules
/-- 要求所需的F存在。 -/
def ComputableMonotoneCond_4 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ Monotone F ∧ ∀ T : FinRules, T.ArBd → T.ValConj (F T.k) (F T.k)
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n k : ℕ)
end
end Arithmetic
end
end

/- P.M14275 -/
/- 通过多项式的构造和消失阶估计得到子空间界。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open APF APF.PPM.WCP MvPolynomial
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
/-- 以求和定义wittVectorAevalEq。 -/
def wittVectorAevalEq (m N : ℕ) (srMvP2 : Matrix (Fin N) (Fin N) (WittVector p K)) :
    Pt p (Fin N) (psIdl K fun _ : Fin N => m + 1) :=
  fun i => ∑ j, WittVector.map (C : K →+* psIdl K fun _ : Fin N => m + 1) (srMvP2 i j) * aevalId p (fun _ : Fin N => m + 1) K j
/-- 逐点定义aevalEqSucc。 -/
def aevalEqSucc (m N : ℕ) (e : Fin N → ℕ) : Pt p (Fin N) (psIdl K fun _ : Fin (N + 1) => m + 1) :=
  fun i => aevalId p (fun _ : Fin (N + 1) => m + 1) K 0 ^ e i * aevalId p (fun _ : Fin (N + 1) => m + 1) K i.succ
/-- 组合各分量定义submodAux_130。 -/
def submodAux_130 (m N : ℕ) (s : ℝ) : Submodule K (psIdl K fun _ : Fin (N + 1) => m + 1) :=
  restrictSupport K {a | s ≤ (a ⟨(0, 0), Nat.succ_pos m⟩ : ℝ) / (p : ℝ) ^ m}
end
/-- 要求所需的P₀存在。 -/
def PrimeCharPCond_124 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N q r₁ b c' l m T : ℕ)
    (srMvP2 : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)),
    1 ≤ N → r₁ < p → 8 * (q + 1) * N ≤ 2 ^ b → 8 * (q + 1) * N * 2 ^ N * 2 ^ ((b + 1) * N) ≤ 2 ^ c' →
    m = 4 ^ ((l + 3 + b + 1) / 2) - 1 → (m + 1) * (m + 2) ≤ T →
    ∃ (P₀ : psIdl K fun _ : Fin N => m + 1) (γ : ℝ), P₀ ≠ 0 ∧ P₀ ∈ smDep2 p (fun _ : Fin N => m + 1) K 1 γ ∧
      γ ≤ N * (l + 3 + (b + 1 + 2 * c')) * T ∧
      (∀ f i, ev K (fun _ : Fin N => m + 1) (wittVectorAevalEq p K m N (srMvP2 f)) P₀ ∈
        smDep3 p (fun _ : Fin N => m + 1) K (valLtOne2 {i}) ((l + 3) * T)) ∧
      ∀ f (e : Fin N → ℕ), e ≠ 0 → (∀ i, e i ≤ r₁) →
        ev K (fun _ : Fin N => m + 1) (aevalEqSucc p K m N e) (ev K (fun _ : Fin N => m + 1) (wittVectorAevalEq p K m N (srMvP2 f)) P₀) ∈
          submodAux_130 p K m N ((((l + 1) * (∑ i, e i : ℕ) : ℝ) - l - 3 - (b + 1 + 2 * c')) * T)
/-- 要求属于submodAux_130。 -/
def PrimeCharPCond_103 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N r₁ m c : ℕ) (srMvP2 : Matrix (Fin N) (Fin N) (WittVector p K))
    (e : Fin N → ℕ) (P : psIdl K fun _ : Fin N => m + 1) (σ : ℝ), srMvP2.det.coeff 0 ≠ 0 → (∀ i, e i ≤ r₁) →
    ev K (fun _ : Fin N => m + 1) (aevalEqSucc p K m N e) (ev K (fun _ : Fin N => m + 1) (wittVectorAevalEq p K m N srMvP2) P) ∈
      submodAux_130 p K m N σ →
    ∀ I : ProjH fun _ : Fin N => m + 1, idlEqP p 1 I ≤ c →
      ev K (fun _ : Fin N => m + 1) (aevalEqSucc p K m N e)
          (ev K (fun _ : Fin N => m + 1) (wittVectorAevalEq p K m N srMvP2) (D p K I P)) ∈
        submodAux_130 p K m N (σ - (m + 1) * (r₁ + 1) * c)
/-- 要求属于smDep3。 -/
def PrimeCharPCond_45 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N m : ℕ) (srMvP2 : Matrix (Fin N) (Fin N) (WittVector p K))
    (P : psIdl K fun _ : Fin N => m + 1) (δ c : ℝ), srMvP2.det.coeff 0 ≠ 0 →
    (∀ j, ev K (fun _ : Fin N => m + 1) (wittVectorAevalEq p K m N srMvP2) P ∈ smDep3 p (fun _ : Fin N => m + 1) K (valLtOne2 {j}) δ) →
    ∀ I : ProjH fun _ : Fin N => m + 1, idlEqP p 1 I ≤ c → ∀ j,
      ev K (fun _ : Fin N => m + 1) (wittVectorAevalEq p K m N srMvP2) (D p K I P) ∈
        smDep3 p (fun _ : Fin N => m + 1) K (valLtOne2 {j}) (δ - c)
end Arithmetic.Roth.Subspace
end
end

/- P.M61279 -/
/- 通过多项式的构造和消失阶估计得到子空间界。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open APF APF.PPM.WCP MvPolynomial
/-- 以乘积定义submodAux_280。 -/
def submodAux_280 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ : Type} (d m k : ℕ)
    (r : Pt p (κ × Fin d) (psIdl K fun _ : ι × Fin d => m + 1)) (mvPIffVal : ℕ → ι) (τ : ι → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ) :
    ℕ → Submodule K (psIdl K fun _ : ι × Fin d => m + 1) :=
  null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p K (m + 1) k r (fun x => τ x.1) γ
    (fun j _ => (∏ i, grpOver p _ K (X (mvPIffVal j, i))) ^ g j)
/-- 定义arithmeticRoth_33的取值规则。 -/
def arithmeticRoth_33 (d κ : ℕ) (G : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * κ
  | j + 2 => arithmeticRoth_33 d κ G (j + 1) + κ + (d - 1) * G (j + 2)
/-- 要求所需的e存在。 -/
def PrimeInfinitePlaceCond : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] (d m k kkA infPlace kY : ℕ)
    (r : Pt p (κ × Fin d) (psIdl (ResGeo.PFC p) fun _ : ι × Fin d => m + 1)) (mvPIffVal : ℕ → ι) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (g G : ℕ → ℕ) (a cc s₀ t₀ : ι) (M₀ : ℤ) (Y : psIdl (ResGeo.PFC p) fun _ : ι × Fin d => m + 1)
    (realAux_134 : ℝ) (h : Fin d → MvPolynomial (Fin 2) (ResGeo.PFC p)) (δ : Fin d → ℕ),
    1 ≤ d → a ≠ cc → ¬ (p : ℤ) ∣ M₀ → (∀ x, 0 ≤ τ x) →
    (∀ j, 1 ≤ j → j ≤ d → mvPIffVal j = cc ∧ g j = G (j + 1) ∧
      realAux_134 + max (τ a) (τ cc) * arithmeticRoth_33 d infPlace G (j + 1) ≤ γ j) →
    kY + 4 * (arithmeticRoth_33 d infPlace G (d + 1) + G (d + 1) + infPlace + 2) ≤ kkA → 2 * kkA ≤ k →
    (∀ i, grpOver p _ (ResGeo.PFC p) (X (s₀, i) * X (a, i) + X (t₀, i) * X (cc, i) - C (M₀ : ResGeo.PFC p)) ∈
      sm15 p (ResGeo.PFC p) (m + 1) k r) →
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ infPlace) →
    Y ∈ smDep p (fun _ : ι × Fin d => m + 1) (ResGeo.PFC p) 1 kY →
    Y ∈ smDep p (fun _ : ι × Fin d => m + 1) (ResGeo.PFC p) (fun x => τ x.1) realAux_134 →
    Y * grpOver p _ (ResGeo.PFC p) (∏ i, aeval ![X (a, i), X (cc, i)] (h i)) ∈
      (submodAux_280 p (ResGeo.PFC p) d m k r mvPIffVal τ γ g 1 ⊔ sm15 p (ResGeo.PFC p) (m + 1) k r) *
        smDep p (fun _ : ι × Fin d => m + 1) (ResGeo.PFC p) 1 kkA →
    ∃ e : Fin d → ℕ, Y * grpOver p _ (ResGeo.PFC p) (∏ i, X (cc, i) ^ e i) ∈
      submodAux_280 p (ResGeo.PFC p) d m k r mvPIffVal τ γ g (d + 1)
end Arithmetic.Roth.Subspace
end
end

/- P.M67442 -/
/- 通过多项式的构造和消失阶估计得到子空间界。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open APF.PPM.WCP MvPolynomial
variable {p : ℕ} [Fact p.Prime]
section degrees
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
/-- 改写后证明idlEqP恒等式。 -/
private theorem supportEq_24 (a : ProjH dep) : idlEqP p 1 a = ∑ v ∈ a.support, (a v : ℝ) * natBd p v := by
  rw [idlEqP, Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [nsmul_eq_mul, Pi.one_apply, one_mul]
/-- 化简后证明属于smDep。 -/
private theorem depMembership_8 : (1 : psIdl K dep) ∈ smDep p dep K 1 0 := by
  simpa using powDep (Submodule.zero_mem (smDep p dep K 1 0)) 0
/-- 化简后证明属于smDep2。 -/
private theorem depMembership_22 : (1 : psIdl K dep) ∈ smDep2 p dep K 1 0 := by
  simpa using powDep2 (Submodule.zero_mem (smDep2 p dep K 1 0)) 0
/-- 用归纳法证明属于smDep。 -/
private theorem prodMemDep_3 {σ : Type} (s : Finset σ) (f : σ → psIdl K dep) (e : σ → ℕ) (β : σ → ℝ)
    (h : ∀ v ∈ s, f v ∈ smDep p dep K 1 (β v)) : ∏ v ∈ s, f v ^ e v ∈ smDep p dep K 1 (∑ v ∈ s, e v * β v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using depMembership_8
  | insert v s hvAux ih =>
    rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux]
    exact mulDep (powDep (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))
/-- 用归纳法证明属于smDep2。 -/
private theorem prodMemSubmodDep_11 {σ : Type} (s : Finset σ) (f : σ → psIdl K dep) (e : σ → ℕ) (β : σ → ℝ)
    (h : ∀ v ∈ s, f v ∈ smDep2 p dep K 1 (β v)) : ∏ v ∈ s, f v ^ e v ∈ smDep2 p dep K 1 (∑ v ∈ s, e v * β v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using depMembership_22
  | insert v s hvAux ih =>
    rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux]
    exact mulDep3 (powDep2 (h v (Finset.mem_insert_self v s)) (e v))
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))
/-- 由depIffSupp.2推出属于smDep。 -/
private theorem depBound {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : psIdl K dep} (hQ : Q ∈ smDep p dep K 1 γ) : Q ∈ smDep p dep K 1 γ' :=
  depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans hγ
/-- 由depIffSupp.2推出属于smDep。 -/
private theorem qDep {γ : ℝ} {Q : psIdl K dep} (hQ : Q ∈ smDep2 p dep K 1 γ) : Q ∈ smDep p dep K 1 γ :=
  depIffSupp.2 fun a ha => (depIffSupp2.1 hQ a ha).le
/-- 改写后证明属于smDep2。 -/
private theorem monomialMemSubmodDep_5 (I : ProjH dep) : (monomial I 1 : psIdl K dep) ∈ smDep2 p dep K 1 (idlEqP p 1 I) :=
  depIffSupp2.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
/-- 改写后证明两项为零。 -/
private theorem qEqZero_15 {γ : ℝ} (hγ : γ < 0) {Q : psIdl K dep} (hQ : Q ∈ smDep2 p dep K 1 γ) : Q = 0 := by
  refine support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
  have h0 := degNonneg (p := p) (ω := 1) (fun _ => zero_le_one) a
  rw [depIffSupp2.1 hQ a ha] at h0
  exact absurd h0 (not_le.2 hγ)
end degrees
section values
variable {K : Type} [Field K] {ι ι' : Type} (dep : ι → ℕ) (natural37 : ι' → ℕ)
/-- 整理多项式得属于smDep。 -/
theorem depMemSubmodDep_4 (z : Pt p ι (psIdl K natural37)) {c : ℝ} (hc : 0 ≤ c)
    (hz : ∀ l, ∀ j < dep l, (z l).coeff j ∈ smDep p natural37 K 1 (c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (dep l))))
    {Q : psIdl K dep} {γ : ℝ} (hQ : Q ∈ smDep p dep K 1 γ) : ev K dep z Q ∈ smDep p natural37 K 1 (c * γ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (depBound ?_ (prodMemDep_3 a.support _ a (fun v => c * natBd p v)
    fun v _ => hz v.1.1 v.1.2 v.2))
  calc ∑ v ∈ a.support, (a v : ℝ) * (c * natBd p v) = c * idlEqP p 1 a := by
        rw [supportEq_24, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ ≤ c * γ := mul_le_mul_of_nonneg_left (depIffSupp.1 hQ a ha) hc
/-- 整理多项式得属于smDep2。 -/
theorem depMemSubmodDep_10 (z : Pt p ι (psIdl K natural37)) {c : ℝ}
    (hz : ∀ l, ∀ j < dep l, (z l).coeff j ∈ smDep2 p natural37 K 1 (c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (dep l))))
    {Q : psIdl K dep} {γ : ℝ} (hQ : Q ∈ smDep2 p dep K 1 γ) : ev K dep z Q ∈ smDep2 p natural37 K 1 (c * γ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have h := prodMemSubmodDep_11 a.support _ a (fun v => c * natBd p v) fun v _ => hz v.1.1 v.1.2 v.2
  have e : ∑ v ∈ a.support, (a v : ℝ) * (c * natBd p v) = c * γ := by
    rw [← depIffSupp2.1 hQ a ha, supportEq_24, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e] at h
  exact h
end values
section taylor
variable {K : Type} [Field K] {ι κ : Type} {N n k : ℕ}
/-- 分情形证明属于isRelBind。 -/
theorem supportLtMonom (Q : psIdl K fun _ : Fin N => n) {γ c : ℝ} (hQ : Q ∈ smDep2 p _ K 1 γ) (hγ : γ ≤ k)
    (hc : 0 ≤ c) (xNeZeroIsHomogeneousXNotMem ε : Pt p (Fin N) (psIdl K fun _ : ι => n)) (r : Pt p κ (psIdl K fun _ : ι => n))
    (E : Pt p (Fin N) (psIdl K fun _ : κ => n))
    (hClBallMem : ∀ j, ∀ l < n, (xNeZeroIsHomogeneousXNotMem j).coeff l ∈ smDep p _ K 1 (c * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ n)))
    (hE : ∀ j, ∀ l < n, (E j).coeff l ∈ smDep2 p _ K 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ n))
    (hε : ∀ j, WittVector.truncate n (ε j) = WittVector.truncate n (Pt.map (ev K _ r).toRingHom E j)) :
    ev K _ (xNeZeroIsHomogeneousXNotMem + ε) Q - ∑ I ∈ (isRelBind p _ K Q).support with idlEqP p 1 I < 1,
        ev K _ xNeZeroIsHomogeneousXNotMem (D p K I Q) * ev K _ ε (monomial I 1) ∈
      sm15 p K n k r * smDep p _ K 1 (c * γ) := by
  classical
  rw [APF.PPM.WCP.eval10 xNeZeroIsHomogeneousXNotMem ε Q subset_rfl,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => idlEqP p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  rw [Finset.mem_filter, not_lt] at hI
  have hD := depMem10 I hQ
  by_cases hIntegrableEq_4 : idlEqP p 1 I ≤ γ
  · have htRank : ev K _ ε (monomial I 1) = ev K _ r (ev K _ E (monomial I 1)) := by
      rw [APF.PPM.WCP.evalId5L (K := K) (dep := fun _ : Fin N => n) hε,
        AlgHom.toRingHom_eq_coe, sfE]
    have dependsOnAux_18 : ev K _ E (monomial I 1) ∈ smDep2 p (fun _ : κ => n) K 1 (idlEqP p 1 I) := by
      have h := depMemSubmodDep_10 (fun _ : Fin N => n) (fun _ : κ => n) E (c := 1)
        (fun j l hl => by rw [one_mul]; exact hE j l hl) (monomialMemSubmodDep_5 I)
      rwa [one_mul] at h
    rw [mul_comm (ev K (fun _ : Fin N => n) xNeZeroIsHomogeneousXNotMem (D p K I Q))]
    refine Submodule.mul_mem_mul ?_ ?_
    · rw [htRank]
      refine Submodule.mem_map_of_mem (f := (ev K (fun _ : κ => n) r).toLinearMap) ⟨?_, ?_⟩
      · exact depIffSupp3.2 fun a ha => (depIffSupp2.1 dependsOnAux_18 a ha).symm ▸ hI.2
      · exact depIffSupp.2 fun a ha => (depIffSupp2.1 dependsOnAux_18 a ha).trans_le (hIntegrableEq_4.trans hγ)
    · refine depBound ?_ (depMemSubmodDep_4 (fun _ : Fin N => n) (fun _ : ι => n) xNeZeroIsHomogeneousXNotMem hc hClBallMem (qDep hD))
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (degNonneg (ω := 1) (fun _ => zero_le_one) I)) hc
  · rw [qEqZero_15 (sub_neg.2 (not_le.1 hIntegrableEq_4)) hD, map_zero, zero_mul]
    exact Submodule.zero_mem _
end taylor
end Arithmetic.Roth.Subspace
end
end

/- P.M78001 -/
/- 通过多项式的构造和消失阶估计得到子空间界。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace.AlgHomExtMemSupRightTheory
open APF APF.PPM.WCP MvPolynomial
section degrees
variable {p : ℕ} [Fact p.Prime] {σ : Type} {dep : σ → ℕ} {K : Type} [Field K] {ω : σ → ℝ}
/-- 由depIffSupp.2推出属于smDep。 -/
theorem qMemDep {Q : psIdl K dep} {a b : ℝ} (hQ : Q ∈ smDep p dep K ω a) (h : a ≤ b) :
    Q ∈ smDep p dep K ω b :=
  depIffSupp.2 fun x hx => (depIffSupp.1 hQ x hx).trans h
/-- 改写后证明属于smDep。 -/
theorem depMembership_8 : (1 : psIdl K dep) ∈ smDep p dep K ω 0 := by
  refine depIffSupp.2 fun a ha => ?_
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), idlEqP, map_zero]
/-- 用归纳法证明属于smDep。 -/
theorem powMemDep_4 {Q : psIdl K dep} {a : ℝ} (hQ : Q ∈ smDep p dep K ω a) (n : ℕ) :
    Q ^ n ∈ smDep p dep K ω (n * a) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact depMembership_8
  | succ n ih =>
    rw [pow_succ]
    exact qMemDep (mulDep ih hQ) (le_of_eq (by push_cast; ring))
/-- 改写后证明属于smDep。 -/
theorem prodMemDep {ι : Type} (s : Finset ι) (f : ι → psIdl K dep) (a : ι → ℝ)
    (h : ∀ i ∈ s, f i ∈ smDep p dep K ω (a i)) : ∏ i ∈ s, f i ∈ smDep p dep K ω (∑ i ∈ s, a i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.prod_empty, Finset.sum_empty]
    exact depMembership_8
  · intro i s hi ih h
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mulDep (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
/-- 改写后证明属于smDep。 -/
theorem aevalMemDep {τ : Type} (y : τ → psIdl K dep) {w : ℝ} (hw : 0 ≤ w) (hy : ∀ v, y v ∈ smDep p dep K ω w)
    (f : MvPolynomial τ K) : aeval y f ∈ smDep p dep K ω (w * f.totalDegree) := by
  have e : aeval y f = ∑ a ∈ f.support, aeval y (monomial a (f.coeff a)) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
  rw [e]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  have hmem : (a.prod fun i k => y i ^ k) ∈ smDep p dep K ω (∑ i ∈ a.support, (a i : ℝ) * w) :=
    prodMemDep _ _ _ fun i _ => powMemDep_4 (hy i) (a i)
  refine Submodule.smul_mem _ _ (qMemDep hmem ?_)
  have h1 := le_totalDegree ha
  rw [Finsupp.sum] at h1
  have h1Impl : (∑ i ∈ a.support, (a i : ℝ)) ≤ f.totalDegree := by exact_mod_cast h1
  have h2 : ∑ i ∈ a.support, (a i : ℝ) * w = w * ∑ i ∈ a.support, (a i : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h2]
  exact mul_le_mul_of_nonneg_left h1Impl hw
end degrees
section grpPrimes2
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} {K : Type} [Field K]
  {ω : σ → ℝ}
omit [Fintype σ] [DecidableEq σ] in
/-- 清分母后证明属于smDep。 -/
theorem depMembership_4 (l : σ) :
    grpOver p (fun _ : σ => m + 1) K (X l) ∈ smDep p (fun _ : σ => m + 1) K ω (ω l) := by
  have e : grpOver p (fun _ : σ => m + 1) K (X l) =
      monomial (Finsupp.single (⟨(l, 0), Nat.succ_pos m⟩ : inrE fun _ : σ => m + 1) (p ^ m)) 1 := by
    rw [grpOver, aeval_X, ← X_pow_eq_monomial]
    simp only [aevalId, WittVector.coeff_mk]
    rw [dif_pos (Nat.succ_pos m)]
    rfl
  rw [e]
  refine depIffSupp.2 fun b hb => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have key : ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1))) = ω l := by
    rw [zero_add, pow_one, Nat.cast_pow, pow_succ]
    field_simp
  have hw := Finsupp.weight_single (fun v : inrE (fun _ : σ => m + 1) => ω v.1.1 * natBd p v)
    (⟨(l, 0), Nat.succ_pos m⟩ : inrE fun _ : σ => m + 1) (p ^ m)
  rw [nsmul_eq_mul] at hw
  exact (hw.trans key).le
/-- 改写后证明和式恒等式。 -/
theorem grpOverEqAeval_4 : grpOver p (fun _ : σ => m + 1) K = aeval fun l => grpOver p (fun _ : σ => m + 1) K (X l) :=
  algHom_ext fun l => by rw [aeval_X]
/-- 改写后证明和式恒等式。 -/
theorem grpOverEq_5 (c : K) : grpOver p (fun _ : σ => m + 1) K (C c) = algebraMap K _ c := by
  rw [← (grpOver p (fun _ : σ => m + 1) K).commutes c, MvPolynomial.algebraMap_eq]
/-- 改写后证明属于smDep。 -/
theorem grpOverMemSubmodDep_3 {w : ℝ} (hw : 0 ≤ w) (hω : ∀ l, ω l ≤ w) (f : MvPolynomial σ K) :
    grpOver p (fun _ : σ => m + 1) K f ∈ smDep p (fun _ : σ => m + 1) K ω (w * f.totalDegree) := by
  rw [grpOverEqAeval_4]
  exact aevalMemDep _ hw (fun v => qMemDep (depMembership_4 v) (hω v)) f
/-- 改写后证明属于smDep。 -/
theorem grpOverMemSubmodDep_8 {τ : Type} {w : ℝ} (hw : 0 ≤ w) (f : τ → σ) (hf : ∀ v, ω (f v) ≤ w)
    (P : MvPolynomial τ K) :
    grpOver p (fun _ : σ => m + 1) K (rename f P) ∈ smDep p (fun _ : σ => m + 1) K ω (w * P.totalDegree) := by
  rw [grpOverEqAeval_4, aeval_rename]
  exact aevalMemDep _ hw (fun v => qMemDep (depMembership_4 (f v)) (hf v)) P
/-- 改写后证明属于smDep。 -/
theorem totalDegreeMembership (f : MvPolynomial σ K) {N : ℕ} (hf : f.totalDegree ≤ N) :
    grpOver p (fun _ : σ => m + 1) K f ∈ smDep p (fun _ : σ => m + 1) K 1 (N : ℝ) := by
  refine qMemDep (grpOverMemSubmodDep_3 zero_le_one (fun _ => le_rfl) f) ?_
  rw [one_mul]
  exact_mod_cast hf
end grpPrimes2
section chain
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
  {rr : Pt p κ (psIdl K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → psIdl K fun _ : ι => n}
/-- 由2推出乘积的上界。 -/
theorem mulBoundAux_98 {A : Type} [CommRing A] [Algebra K A] {M N P Q : Submodule K A} (h₁ : M ≤ P)
    (h₂ : N ≤ Q) : M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)
/-- 改写后证明属于Arithmetic.null。 -/
theorem xMemArith {j : ℕ} {x : psIdl K fun _ : ι => n} (h1 : x ∈ smDep p (fun _ : ι => n) K 1 k)
    (h2 : x ∈ smDep p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U j) *
      smDep p (fun _ : ι => n) K 1 k) :
    x ∈ Arithmetic.null p K n k rr τ γ U (j + 1) := by
  rw [Arithmetic.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)
/-- 用归纳法证明属于Arithmetic.null。 -/
theorem arithmeticMembership_2 {d kkA : ℕ} (F : ℕ → psIdl K fun _ : ι => n) (hd : 1 ≤ d) (hk : 2 * kkA ≤ k)
    (h0 : F 0 ∈ (Arithmetic.null p K n k rr τ γ U 1 ⊔ sm15 p K n k rr) * smDep p (fun _ : ι => n) K 1 (kkA : ℝ))
    (hs : ∀ j < d, ∀ f, F (j + 1) ∈ (Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔
      Submodule.span K {F j}) * smDep p (fun _ : ι => n) K 1 (kkA : ℝ))
    (hdegAux : ∀ j, 1 ≤ j → j ≤ d →
      F j ∈ smDep p (fun _ : ι => n) K 1 (k : ℝ) ∧ F j ∈ smDep p (fun _ : ι => n) K τ (γ j)) :
    F d ∈ Arithmetic.null p K n k rr τ γ U (d + 1) := by
  have hkkImpl : (kkA : ℝ) ≤ k := by exact_mod_cast (by omega : kkA ≤ k)
  have h2 : (kkA : ℝ) + kkA ≤ k := by exact_mod_cast (by omega : kkA + kkA ≤ k)
  have hD : smDep p (fun _ : ι => n) K 1 (kkA : ℝ) ≤ smDep p (fun _ : ι => n) K 1 (k : ℝ) :=
    fun _ hx => qMemDep hx hkkImpl
  have hDD : smDep p (fun _ : ι => n) K 1 (kkA : ℝ) * smDep p (fun _ : ι => n) K 1 (kkA : ℝ) ≤
      smDep p (fun _ : ι => n) K 1 (k : ℝ) :=
    Submodule.mul_le.2 fun _ hQ _ hR => qMemDep (mulDep hQ hR) h2
  have key : ∀ j, 1 ≤ j → j ≤ d → F j ∈ Arithmetic.null p K n k rr τ γ U (j + 1) := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ hjd
      obtain ⟨hd1Aux, hd2Impl⟩ := hdegAux (j + 1) (by omega) hjd
      refine xMemArith hd1Aux hd2Impl fun f => ?_
      have hA : Submodule.span K {U (j + 1) f} ≤
          Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1) :=
        le_sup_left.trans le_sup_left
      have hB : sm15 p K n k rr ≤
          Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1) :=
        le_sup_right.trans le_sup_left
      have hC : Arithmetic.null p K n k rr τ γ U (j + 1) ≤
          Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1) :=
        le_sup_right
      have hF : Submodule.span K {F j} * smDep p (fun _ : ι => n) K 1 (kkA : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1)) *
            smDep p (fun _ : ι => n) K 1 (k : ℝ) := by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · have hs0 : Submodule.span K {F 0} ≤
              (Arithmetic.null p K n k rr τ γ U 1 ⊔ sm15 p K n k rr) * smDep p (fun _ : ι => n) K 1 (kkA : ℝ) :=
            (Submodule.span_singleton_le_iff_mem _ _).2 h0
          calc Submodule.span K {F 0} * smDep p (fun _ : ι => n) K 1 (kkA : ℝ)
              ≤ (Arithmetic.null p K n k rr τ γ U 1 ⊔ sm15 p K n k rr) * smDep p (fun _ : ι => n) K 1 (kkA : ℝ) *
                  smDep p (fun _ : ι => n) K 1 (kkA : ℝ) := mulBoundAux_98 hs0 le_rfl
            _ = (Arithmetic.null p K n k rr τ γ U 1 ⊔ sm15 p K n k rr) * (smDep p (fun _ : ι => n) K 1 (kkA : ℝ) *
                  smDep p (fun _ : ι => n) K 1 (kkA : ℝ)) := mul_assoc _ _ _
            _ ≤ _ := mulBoundAux_98 (sup_le hC hB) hDD
        · have hs1 : Submodule.span K {F j} ≤
              Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1) :=
            ((Submodule.span_singleton_le_iff_mem _ _).2 (ih hj (by omega))).trans hC
          exact mulBoundAux_98 hs1 hD
      have hallAux : (Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Submodule.span K {F j}) *
          smDep p (fun _ : ι => n) K 1 (kkA : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ sm15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1)) *
            smDep p (fun _ : ι => n) K 1 (k : ℝ) := by
        rw [Submodule.sup_mul, Submodule.sup_mul]
        exact sup_le (sup_le (mulBoundAux_98 hA hD) (mulBoundAux_98 hB hD)) hF
      exact hallAux (hs j (by omega) f)
  exact key d hd le_rfl
end chain
end Arithmetic.Roth.Subspace.AlgHomExtMemSupRightTheory
end
end

/- P.M23309 -/
/- 用素分解及无穷位估计理想的对数范数。 -/
section
noncomputable section
namespace Arithmetic
open modularCard
/-- 由hJ'推出T.ValConj。 -/
theorem FinRules.ValConj.mono {T : FinRules} {J₀ Q J₁ Q₁ : ℕ} (h : T.ValConj J₀ Q) (hJA : J₀ ≤ J₁) (hQ : Q ≤ Q₁) :
    T.ValConj J₁ Q₁ := by
  intro J hJ' y hy
  refine h J (le_trans (Nat.cast_le.2 hJA) hJ') y ⟨hy.zero, hy.adm, fun v hvAux l => le_trans ?_ (hy.small v hvAux l), hy.wt, hy.mvPIffVal⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (Real.log_nonneg (le_max_left _ _))
/-- 要求所需的List存在。 -/
def CardConstantSizeCCond (constantSizeC : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    ∃ 𝒯 : List FinRules, (∀ T ∈ 𝒯, T.ArBd ∧ T.k ≤ constantSizeC k) ∧
      ∀ J₀ Q : ℕ, (∀ T ∈ 𝒯, T.ValConj J₀ Q) → IntegerPrimeVanishingCriterion ι κ φ n s k ((J₀ + Q + 1) * constantSizeC k) ((Q + 1) * constantSizeC k)
/-- 要求所需的s存在。 -/
def ComputableCond_25 : Prop := ∃ (s : ℕ) (memSupportIffCoeffSum kf : ℕ → ℕ), Computable memSupportIffCoeffSum ∧ Computable kf ∧ ∀ l, IsDomIsUnit s l (memSupportIffCoeffSum l) (kf l)
/-- 由hNeIsHomog推出所需的s存在。 -/
theorem existsArith : ∃ s : ℕ, ∀ l : ℕ, ∃ m κ : ℕ, IsDomIsUnit s l m κ :=
  APF.PPM.WCP.hNeIsHomog
/-- 由多项式不等式推出所需的List存在。 -/
theorem existsConstantSizeCBlockSize {constantSizeC blockSize : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (hC : CardConstantSizeCCond constantSizeC) (hO : BlockSizeCardCond blockSize) (hF : NumFieldLmulCharpolyCond cF)
    (hA : CardPrimeCond) (hG : MaxCandidateOrderCond) {s m κ d t : ℕ} (hd : 1 ≤ d) (hc : IsDomIsUnit s (lamE s d t) m κ) :
    ∃ 𝒯 : List FinRules, (∀ T ∈ 𝒯, T.ArBd ∧ T.k ≤ constantSizeC (blockSize (powEqMul d (lamEqMatrix d t) s (lamE s d t) m κ))) ∧
      ∀ J₀ Q : ℕ, (∀ T ∈ 𝒯, T.ValConj J₀ Q) → AbcStatement.RelativeAt d (1 / (t + 1)) (matrixAux_63 cF d t
        ((J₀ + Q + 1) * constantSizeC (blockSize (powEqMul d (lamEqMatrix d t) s (lamE s d t) m κ)))
        (((Q + 1) * constantSizeC (blockSize (powEqMul d (lamEqMatrix d t) s (lamE s d t) m κ)) + 1) * blockSize (powEqMul d (lamEqMatrix d t) s (lamE s d t) m κ))) := by
  obtain ⟨k, hk⟩ : ∃ k, k = powEqMul d (lamEqMatrix d t) s (lamE s d t) m κ := ⟨_, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := cardLeAdd_4 s (lamE s d t) m κ hd (unfoldLe d t)
  rw [← hk] at h1 h2 h3 h4 ⊢
  have hs := hO.1 k
  have hkkImpl : k ≤ blockSize k := le_trans (by nlinarith) hs
  obtain ⟨𝒯, hT, h⟩ := hC (LtA (lamEqMatrix d t) × Fin d) (Fin 7 × Fin d) Unit (m + 1) (d + 1) (blockSize k)
    (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h1 (show d ≤ k by omega)])
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h2 (show d ≤ k by omega)])
    (by rw [Fintype.card_unit]; omega) (Nat.succ_pos m) (h4.trans hkkImpl) (h3.trans hkkImpl)
  refine ⟨𝒯, hT, fun J₀ Q hH => hG cF hF hA s m κ d t _ _ hd hc ?_⟩
  rw [← hk]
  exact hO.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos m) h4 h3 (h J₀ Q hH)
/-- 由线性关系推出RelativeAt。 -/
theorem abcStatementRelativeInequalityAt_2 {d : ℕ} {ε ε' A : ℝ} (hε : ε ≤ ε') (h : AbcStatement.RelativeAt d ε A) : AbcStatement.RelativeAt d ε' A := by
  intro F _ _ hF x h0 h1
  have h2 := h F hF x h0 h1
  have h3 := mul_le_mul_of_nonneg_right hε (abcStatementNonneg x)
  linarith
/-- 用归纳法证明所需的J₀存在。 -/
theorem existsNilCons (hM : ComputableMonotoneCond) (𝒯 : List FinRules) (h : ∀ T ∈ 𝒯, T.ArBd) : ∃ J₀ Q, ∀ T ∈ 𝒯, T.ValConj J₀ Q := by
  induction 𝒯 with
  | nil => exact ⟨0, 0, by simp⟩
  | cons T l ih =>
    obtain ⟨J, Q, hl⟩ := ih fun T hT => h T (List.mem_cons_of_mem _ hT)
    obtain ⟨J', Q', hT⟩ := hM T (h T List.mem_cons_self)
    refine ⟨max J J', max Q Q', List.forall_mem_cons.2 ⟨hT.mono (le_max_right _ _) (le_max_right _ _), fun T' hT' => ?_⟩⟩
    exact (hl T' hT').mono (le_max_left _ _) (le_max_left _ _)
/-- 由定义得AbcStatement.Uniform。 -/
theorem abcStatementUniform {constantSizeC blockSize : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (hM : ComputableMonotoneCond) (hC : CardConstantSizeCCond constantSizeC) (hO : BlockSizeCardCond blockSize)
    (hF : NumFieldLmulCharpolyCond cF) (hA : CardPrimeCond) (hG : MaxCandidateOrderCond) : AbcStatement.Uniform := by
  intro ε hε d
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨0, mvPEqZero2 _ _⟩
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  obtain ⟨s, hs⟩ := existsArith
  obtain ⟨m, κ, hc⟩ := hs (lamE s d t)
  obtain ⟨𝒯, hT, h⟩ := existsConstantSizeCBlockSize hC hO hF hA hG hd hc
  obtain ⟨J₀, Q, hH⟩ := existsNilCons hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, abcStatementRelativeInequalityAt_2 ht.le (h J₀ Q hH)⟩
end Arithmetic
end
end

/- P.M11848 -/
/- 用素分解及无穷位估计理想的对数范数。 -/
section
noncomputable section
namespace Arithmetic.modularCard
open MvPolynomial NumberField
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex mulMemBall)
section Poly
variable {σ : Type} {f g : MvPolynomial σ ℤ} {n n' : ℕ} {c c' : ℤ}
/-- 化简后证明MonomTotalDegreeCond。 -/
theorem mvPolyAux_596 (x : σ) : MonomTotalDegreeCond (X x : MvPolynomial σ ℤ) 1 := ⟨⟨_, rfl⟩, by simp⟩
/-- 用归纳法证明MonomTotalDegreeCond。 -/
theorem prodMemCard_4 {ι : Type} (t : Finset ι) {F : ι → MvPolynomial σ ℤ} (h : ∀ i ∈ t, MonomTotalDegreeCond (F i) n) :
    MonomTotalDegreeCond (∏ i ∈ t, F i) (t.card * n) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.card_empty, zero_mul]; exact mvPolyAux_621
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
end Poly
/-- 改写后证明MonomTotalDegreeCond。 -/
theorem univMvPoly {r : ℕ} (hr : 1 ≤ r) (v : Fin 3) : MonomTotalDegreeCond (rkEqSm r v) ((r ^ 2 + 1) * r ^ 2) := by
  have := prodMemCard_4 (n := r ^ 2) Finset.univ (F := fun j => (X (LtA.u v j) : MvPolynomial (LtA r) ℤ) ^ ex r j)
    fun j _ => ((mvPolyAux_596 _).pow _).mono (by rw [mul_one]; exact (mulMemBall hr j).2)
  rwa [Finset.card_univ, Fintype.card_fin] at this
/-- 改写后证明MonomTotalDegreeCond。 -/
theorem mvPolyAux_919 {r : ℕ} (hr : 1 ≤ r) : MonomTotalDegreeCond (mvP4 r) (3 * ((r ^ 2 + 1) * r ^ 2)) := by
  have := prodMemCard_4 (n := (r ^ 2 + 1) * r ^ 2) Finset.univ
    (F := fun v : Fin 3 => ∏ j, (X (LtA.u v j) : MvPolynomial (LtA r) ℤ) ^ (ex r j - 1)) fun v _ => by
      have := prodMemCard_4 (n := r ^ 2) Finset.univ
        (F := fun j => (X (LtA.u v j) : MvPolynomial (LtA r) ℤ) ^ (ex r j - 1))
        fun j _ => ((mvPolyAux_596 _).pow _).mono (by rw [mul_one]; exact (Nat.sub_le _ _).trans (mulMemBall hr j).2)
      rwa [Finset.card_univ, Fintype.card_fin] at this
  rwa [Finset.card_univ, Fintype.card_fin] at this
/-- 由多项式不等式推出Bd。 -/
theorem relAux_5 {r : ℕ} (hr : 2 ≤ r) (i : Fin 7) : Bd (rel r i) (6 * r ^ 4) 3 := by
  have hr1 : 1 ≤ r := by omega
  have h2 : 2 * r ≤ r ^ 2 := by nlinarith
  have h4 : 4 * r ^ 2 ≤ r ^ 4 := by nlinarith
  have hP : (r ^ 2 + 1) * r ^ 2 = r ^ 4 + r ^ 2 := by ring
  have scale := fun v => hP ▸ univMvPoly hr1 v
  have genEq := hP ▸ mvPolyAux_919 hr1
  have x := fun y : LtA r => mvPolyAux_596 y
  have sm41 := fun y : LtA r => (x y).valLePow (n' := 6 * r ^ 4) (by omega)
  fin_cases i
  · have := ((sm41 LtA.aevalEqCoeff).midFldGt (((scale 0).mul ((scale 2).mul (x (LtA.q 1)))).valLePow (by omega))).midFldGt
      (((scale 0).mul ((((x LtA.equivPerm_2).pow r).mul (scale 1)).mul (x (LtA.q 2)))).valLePow (by omega))
    convert this.mono (c' := 3) (by norm_num) using 1
    simp only [rel, Fin.zero_eta, Matrix.cons_val_zero]
    ring
  · have := (sm41 LtA.b0A).midFldGt ((((scale 1).mul ((scale 2).mul (x (LtA.q 0)))).valLePow (n' := 6 * r ^ 4) (by omega)).midFldGt
      (((scale 1).mul ((((x LtA.coeffGt).pow r).mul (scale 0)).mul (x (LtA.q 2)))).valLePow (by omega)))
    convert this.mono (c' := 3) (by norm_num) using 1
    simp only [rel, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  · exact ((sm41 LtA.a).midFldGt ((((x LtA.coeffGt).pow r).mul (x LtA.aevalEqCoeff)).valLePow (by omega))).mono (by norm_num)
  · exact ((sm41 LtA.b).midFldGt ((((x LtA.equivPerm_2).pow r).mul (x LtA.b0A)).valLePow (by omega))).mono (by norm_num)
  · have := ((sm41 LtA.c).midFldGt (sm41 LtA.a)).midFldGt (sm41 LtA.b)
    rw [sub_sub] at this
    exact this
  · have := ((sm41 LtA.m).midFldGt (((x LtA.s).mul (x LtA.b)).valLePow (by omega))).midFldGt (((x LtA.t).mul (x LtA.a)).valLePow (by omega))
    rw [sub_sub] at this
    exact this
  · exact ((sm41 LtA.maxLeRange).midFldGt (genEq.valLePow (by omega))).mono (by norm_num)
section Field
variable {F : Type} [Field F] [NumberField F]
/-- 由线性关系推出logDiscr至少为一。 -/
theorem oneBound_5 (F : Type) [Field F] [NumberField F] : 1 ≤ logDiscr F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold logDiscr
  linarith
/-- 改写后证明乘积的上界。 -/
theorem arithmeticBound (x y : ℤ) : intHt (x * y) ≤ intHt x + intHt y := by
  unfold intHt
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)
/-- 由线性关系推出varLocalHeight的上界。 -/
theorem logHeightEqLog_2 {c : ℤ} (hc : |c| ≤ 3) : varLocalHeight (c : 𝓞 F) ≤ 2 := by
  have h1 : house (((c : 𝓞 F)) : F) ≤ 3 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun φ => ?_
    have : (canonicalEmbedding F (((c : 𝓞 F)) : F)) φ = (c : ℂ) := by simp
    rw [this, Complex.norm_intCast]
    exact_mod_cast hc
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < max 1 (house (((c : 𝓞 F)) : F)) by positivity)
  have h3 : max 1 (house (((c : 𝓞 F)) : F)) ≤ 3 := max_le (by norm_num) h1
  unfold varLocalHeight
  linarith
end Field
end Arithmetic.modularCard
end
end

/- P.M44652 -/
/- 用素分解及无穷位估计理想的对数范数。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial NumberField
/-- 取logDiscr_7为1 + Real.log |(discr F : ℝ)|。 -/
def logDiscr_7 (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log |(discr F : ℝ)|
/-- 取该量为16 * (d + 1) ^ 3。 -/
def primitiveElementConstant (d : ℕ) : ℕ := 16 * (d + 1) ^ 3
/-- 取normFormConstant为16 * (d + 2) ^ 5。 -/
def normFormConstant (d : ℕ) : ℕ := 16 * (d + 2) ^ 5
/-- 用幂运算定义kappa1。 -/
def kappa1 (d k : ℕ) : ℕ := 128 * (k + 2) ^ 2 * (d + 2) ^ 5
/-- 用幂运算定义blockSize。 -/
def blockSize (k : ℕ) : ℕ := 32 * (k + 1) ^ 2 * (kappa1 k k + normFormConstant k + primitiveElementConstant k)
/-- 用幂运算定义arithmeticAux_66。 -/
def arithmeticAux_66 (k : ℕ) : ℝ := 1 / (20 * (k : ℝ) ^ 2)
/-- 由线性关系推出logDiscr_7至少为一。 -/
theorem oneLeLogDiscr (F : Type) [Field F] [NumberField F] : 1 ≤ logDiscr_7 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold logDiscr_7
  linarith
/-- 由blockSize推出blockSize为正。 -/
theorem blockSizePos (k : ℕ) : 0 < blockSize k := by
  unfold blockSize primitiveElementConstant
  positivity
/-- 由整数约束推出幂的上界。 -/
theorem powLeBlockSize (k : ℕ) : k ^ 2 ≤ blockSize k := by
  unfold blockSize
  have h1 : k ^ 2 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ k) 2
  have h2 : 1 ≤ kappa1 k k + normFormConstant k + primitiveElementConstant k := by
    have : 0 < primitiveElementConstant k := by unfold primitiveElementConstant; positivity
    omega
  calc k ^ 2 ≤ (k + 1) ^ 2 * 1 := by rw [mul_one]; exact h1
    _ ≤ 32 * (k + 1) ^ 2 * (kappa1 k k + normFormConstant k + primitiveElementConstant k) :=
      Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by norm_num)) h2
/-- 汇集rank、monic等数据。 -/
structure NumFieldPolyRankNullData (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ)
    (co : 𝓞 F →+ (Fin d → ℤ)) : Prop where
  rank : Module.finrank ℚ F = d
  monic : f.Monic
  hNatDegreeEqD : f.natDegree = d
  root : Polynomial.aeval θ f = 0
  indep : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ))
  norm2 : ∃ A B : Polynomial ℤ, A * f + B * Polynomial.derivative f = Polynomial.C Δ
  ne : Δ ≠ 0
  hPrimitiveElementConstantBound : intHt Δ ≤ primitiveElementConstant d * logDiscr_7 F
  hCoeffLePrimitiveElementConstant : ∀ i, intHt (f.coeff i) ≤ primitiveElementConstant d * logDiscr_7 F
  hθ : Real.log (max 1 (house (θ : F))) ≤ primitiveElementConstant d * logDiscr_7 F
  coord : ∀ x : 𝓞 F, (Δ : 𝓞 F) * x = ∑ a : Fin d, co x a • θ ^ (a : ℕ)
  hLogBound_22 : ∀ x a, intHt (co x a) ≤ Real.log (max 1 (house (x : F))) + primitiveElementConstant d * logDiscr_7 F
/-- 按条件分段定义mvPolyAux_367。 -/
def mvPolyAux_367 {F : Type} [Field F] [NumberField F] {d : ℕ} {ι : Type} (co : 𝓞 F →+ (Fin d → ℤ))
    (Nf : MvPolynomial (Fin d) ℤ) (z : ι → 𝓞 F) (u : ℕ → ι) (j : ℕ) : MvPolynomial (ι × Fin d) ℤ :=
  C (if 0 ≤ eval (co (z (u j))) Nf then 1 else -1) * rename (fun a => (u j, a)) Nf
/-- 要求ev为零。 -/
def NullSubfieldCond_2 (p : ℕ) [Fact p.Prime] {ι κ : Type} [Fintype ι] [DecidableEq ι] (n s k' : ℕ) (ρ' : κ → MvPolynomial ι ℤ)
    (τ' : ι → ℝ) (γ' : ℕ → ℝ) (u' : ℕ → MvPolynomial ι ℤ) (g : ℕ → ℕ) (z' : ι → ℤ) : Prop :=
  ∀ G ∈ null (φ := Unit) p (ResGeo.PFC p) n k' (fun i => aeval (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ' i)) τ' γ'
      (fun j _ => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u' j)) ^ g j) s,
    ev (ResGeo.PFC p) (fun _ : ι => n) (wittVec2 p (ResGeo.PFC p) z') G = 0
/-- 要求ev为零。 -/
def NullSubfieldCond_5 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (n s k : ℕ) (σ : Fin d → (𝓞 F →+* WittVector p (ResGeo.PFC p))) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ G ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (ResGeo.PFC p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (l, q.2)) (ρ q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, grpOver p _ _ (X (u j, i))) ^ g j) s,
        ev (ResGeo.PFC p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0
end Arithmetic
end
end

/- P.M85888 -/
/- 用素分解及无穷位估计理想的对数范数。 -/
section
noncomputable section
namespace Arithmetic.F
open NumberField Module Arithmetic.modularCard
open APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory (ex)
/-- 用幂运算定义windowTent。 -/
def windowTent {F : Type} [Field F] (X : F) : F := 4 * X / (1 + X) ^ 2
/-- 用幂运算定义mvPolyChart。 -/
def mvPolyChart (z : ℂ) : ℂ := 4 * z / (1 + z) ^ 2
/-- 取该量为100 * (d + 1) ^ 3。 -/
def arithmeticAbelianHeights_7 (d : ℕ) : ℕ := 100 * (d + 1) ^ 3
/-- 用幂运算定义arithmeticAux_18。 -/
def arithmeticAux_18 (d r : ℕ) : ℕ := 100 * (arithmeticAbelianHeights_7 d + (d + 1) * r ^ 4)
/-- 要求logDiscr至少为一。 -/
def NumFieldLogDiscrCond : Prop := ∀ (F : Type) [Field F] [NumberField F], 1 ≤ logDiscr F
/-- 要求所需的u存在。 -/
def NumFieldIdealCond_8 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)), I ≠ ⊥ →
  ∀ t : InfinitePlace F → ℝ, (∀ w, 0 < t w) → (Ideal.absNorm I : ℝ) ≤ ∏ w, t w ^ w.mult →
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (logDiscr F) * t w
/-- 要求所需的a存在。 -/
def NumFieldInfinitePlaceCond_25 : Prop := ∀ (F : Type) [Field F] [NumberField F] (X : F) (B : ℝ), 0 ≤ B →
  (∀ w : InfinitePlace F, w X ≤ Real.exp B) → ∃ a c : 𝓞 F, c ≠ 0 ∧ (a : F) = X * c ∧
    varLocalHeight c ≤ AbcStatement.ht X + logDiscr F ∧ varLocalHeight a ≤ AbcStatement.ht X + logDiscr F + B ∧ varLocalHeight (c - a) ≤ AbcStatement.ht X + logDiscr F + B + 1 ∧
    finrank ℚ F * (AbcStatement.ht X - B) ≤ logNorm c ∧ Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) ≤ finrank ℚ F * logDiscr F
/-- 要求和式的上界。 -/
def CastRingHomSeparableCond_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), a ≠ 0 → c ≠ 0 → c - a ≠ 0 →
  uniqueFactorMonoidAux (Ideal.span {a}) + uniqueFactorMonoidAux (Ideal.span {c - a}) + uniqueFactorMonoidAux (Ideal.span {c}) ≤
    finrank ℚ F * AbcStatement.logarithmicRadical ((a : F) / c) + 3 * Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ)
/-- 要求所需的u存在。 -/
def ArH : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ (u : Fin (r ^ 2 + 1) → 𝓞 F) (n : ℤ) (y₂ : 𝓞 F), n ≠ 0 ∧
    Real.log |(n : ℝ)| ≤ (r : ℝ) ^ 4 * finrank ℚ F * logDiscr F ∧ (n : 𝓞 F) * y = (∏ j, u j ^ ex r j) * y₂ ∧
    (∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) → varLocalHeight (∏ j, u j ^ k j) ≤ varLocalHeight y + (r : ℝ) ^ 4 * logDiscr F) ∧
    (1 - 2 / (r : ℝ)) * logNorm y - uniqueFactorMonoidAux (Ideal.span {y}) ≤ logNorm (∏ j, u j ^ (ex r j - 1))
/-- 要求所需的ζ存在。 -/
def NumFieldLogCond_30 : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 1 ≤ r → ∀ y : 𝓞 F, y ≠ 0 →
  ∃ (ζ α : 𝓞 F) (s : ℤ), s ≠ 0 ∧ ζ * α = s ∧ Real.log |(s : ℝ)| ≤ finrank ℚ F * logDiscr F ∧
    varLocalHeight (y * ζ ^ r) ≤ logNorm y / finrank ℚ F + r * logDiscr F ∧ varLocalHeight α ≤ varLocalHeight y / r + finrank ℚ F * logDiscr F
/-- 要求所需的s存在。 -/
def NumFieldLogCond_8 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a c : 𝓞 F), c ≠ 0 →
  ∃ (s t : 𝓞 F) (M₀ : ℤ), M₀ ≠ 0 ∧ s * a + t * c = M₀ ∧
    Real.log |(M₀ : ℝ)| ≤ Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) + arithmeticAbelianHeights_7 (finrank ℚ F) * logDiscr F ∧
    varLocalHeight s ≤ finrank ℚ F * varLocalHeight c + arithmeticAbelianHeights_7 (finrank ℚ F) * logDiscr F
/-- 要求乘积的上界。 -/
def NumFieldAbcStatementCond_8 : Prop := ∀ (F : Type) [Field F] [NumberField F] (X : F), X ≠ -1 →
  2 * AbcStatement.ht X - 5 ≤ AbcStatement.ht (windowTent X) ∧ AbcStatement.ht (windowTent X) ≤ 2 * AbcStatement.ht X + 5
/-- 要求logarithmicRadical的上界。 -/
def NumFieldAbcStatementCond_3 : Prop := ∀ (F : Type) [Field F] [NumberField F] (X : F), X ≠ 0 → X ≠ 1 → X ≠ -1 →
  AbcStatement.logarithmicRadical (windowTent X) ≤ AbcStatement.logarithmicRadical X + AbcStatement.ht X + 2
/-- 要求范数的上界。 -/
def ArithCond_161 : Prop := ∀ (d : ℕ) (z : ℂ) (i j : ℕ), i < j → j ≤ i + d → (2 : ℝ) * 16 ^ d < ‖mvPolyChart^[i] z‖ →
  ‖mvPolyChart^[j] z‖ ≤ (2 : ℝ) * 16 ^ d
/-- 要求所需的X存在。 -/
def BddDegA : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (δ : ℝ), 0 ≤ δ → δ ≤ 1 →
  AbcStatement.logarithmicRadical x ≤ (1 - δ) * AbcStatement.ht x → 5 ≤ AbcStatement.ht x →
  ∃ X : F, X ≠ 0 ∧ X ≠ 1 ∧ (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) ∧
    AbcStatement.ht x ≤ AbcStatement.ht X ∧
    δ / 2 ^ (finrank ℚ F + 2) * AbcStatement.ht X - (7 * finrank ℚ F + 5) ≤ AbcStatement.ht X - AbcStatement.logarithmicRadical X
/-- 要求所需的z存在。 -/
def RedData : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ), 2 ≤ r → ∀ (δ : ℝ) (X : F),
  X ≠ 0 → X ≠ 1 → (∀ w : InfinitePlace F, w X ≤ Real.exp (3 * finrank ℚ F + 1)) →
  δ * AbcStatement.ht X - (7 * finrank ℚ F + 5) ≤ AbcStatement.ht X - AbcStatement.logarithmicRadical X →
  (arithmeticAux_18 (finrank ℚ F) r : ℝ) * logDiscr F ≤ AbcStatement.ht X →
  ∃ z : LtA r → 𝓞 F, RelAevalAllRelData (finrank ℚ F) r δ (AbcStatement.ht X) (arithmeticAux_18 (finrank ℚ F) r * logDiscr F) z
/-- 要求该结论。 -/
def BddDegreeCond_14 : Prop := NumMap → NumFieldAbcStatementCond_8
/-- 要求BddDegA。 -/
def BddDegreeCond_4 : Prop := NumFieldAbcStatementCond_8 → NumFieldAbcStatementCond_3 → ArithCond_161 → BddDegA
/-- 要求该结论。 -/
def ArithCondCond_43 : Prop := NumFieldIdealCond_8 → NumFieldFinrankCond_62 → MaxDerivationCond → NumFieldInfinitePlaceCond_25
/-- 要求ArH。 -/
def ArithCondCond_4 : Prop := PrimePowerGroupingBound → NumFieldIdealCond_8 → MaxDerivationCond → ArH
/-- 要求NumFieldLogCond_30。 -/
def ArithCond_272 : Prop := NumFieldIdealCond_8 → MaxDerivationCond → NumFieldLogCond_30
end Arithmetic.F
end
end

/- P.M35199 -/
/- 用素分解及无穷位估计理想的对数范数。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 UFRep)
/-- 取constantSizeC为2 ^ 2 ^ 2 ^ (k + 4)。 -/
def constantSizeC (k : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ (k + 4)
section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]
end
section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → ℤ)
end
end Arithmetic.ConstTuple
end
end

/- P.M60708 -/
/- 用素分解及无穷位估计理想的对数范数。 -/
section
namespace Arithmetic.E.PosMatSubD
open NumberField IsDedekindDomain
/-- 要求商恒等式。 -/
def CoprimeAbcStatementCond : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → AbcStatement.ht ((a : ℚ) / c) = Real.log c
/-- 要求Ideal.absNorm等条件同时成立。 -/
def HeightOneSpectrumIdealCond : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 ℚ), (Ideal.absNorm v.asIdeal).Prime ∧
    ∀ n : ℤ, n ≠ 0 → (v.valuation ℚ (n : ℚ) ≠ 1 ↔ ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ n)
/-- 要求Function.Injective。 -/
def InjectiveHeightOneSpectrumCond : Prop := Function.Injective fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal
/-- 要求商的上界。 -/
def CoprimeAbcStatementCond_2 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    AbcStatement.logarithmicRadical ((a : ℚ) / c) ≤ Real.log (AbcStatement.naturalRadical (a * b * c))
/-- 要求该结论。 -/
def ArithCond_185 : Prop := HeightOneSpectrumIdealCond → InjectiveHeightOneSpectrumCond → CoprimeAbcStatementCond_2
/-- 要求RelativeAt。 -/
def AbcStatementRelativeInequalityAt_7 : Prop := ∀ (d : ℕ) (ε A A' : ℝ), A ≤ A' → AbcStatement.RelativeAt d ε A → AbcStatement.RelativeAt d ε A'
/-- 要求NaturalInequalityAt。 -/
def AbcStatementRelativeInequalityAt_6 : Prop :=
  CoprimeAbcStatementCond → CoprimeAbcStatementCond_2 → ∀ (ε : ℝ) (A : ℕ), 0 ≤ ε → AbcStatement.RelativeAt 1 ε A → AbcStatement.NaturalInequalityAt ε ((3 ^ A : ℕ) : ℝ)
end Arithmetic.E.PosMatSubD
end

/- P.M93411 -/
/- 用素分解及无穷位估计理想的对数范数。 -/
section
namespace Arithmetic.E.PosMatSubD
open NumberField IsDedekindDomain
/-- 由比值定义heightOneSpectrum_33。 -/
def heightOneSpectrum_33 (a c : ℕ) : Set (HeightOneSpectrum (𝓞 ℚ)) :=
  {v | v.valuation ℚ ((a : ℚ) / c) ≠ 1 ∨ v.valuation ℚ ((a : ℚ) / c - 1) ≠ 1}
/-- 用反证法证明属于primeFactors。 -/
theorem idealMemPrimeFactors (hV : HeightOneSpectrumIdealCond) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (habc : a + b = c)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hvAux : v ∈ heightOneSpectrum_33 a c) :
    Ideal.absNorm v.asIdeal ∈ (a * b * c).primeFactors := by
  obtain ⟨hp, hvalAux⟩ := hV v
  have hc : 0 < c := by omega
  have key : ∀ n : ℕ, 0 < n → v.valuation ℚ (((n : ℤ) : ℚ)) ≠ 1 → Ideal.absNorm v.asIdeal ∣ n := by
    intro n hn h
    have h' := (hvalAux (n : ℤ) (by exact_mod_cast hn.ne')).1 h
    exact_mod_cast h'
  have e1 : ((a : ℚ) / c) = ((a : ℤ) : ℚ) / ((c : ℤ) : ℚ) := by
    rw [Int.cast_natCast, Int.cast_natCast]
  have e2 : ((a : ℚ) / c - 1) = -(((b : ℤ) : ℚ) / ((c : ℤ) : ℚ)) := by
    have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
    have hcab : (c : ℚ) = a + b := by exact_mod_cast habc.symm
    rw [Int.cast_natCast, Int.cast_natCast, div_sub_one hc', hcab]
    ring
  have hdvd : Ideal.absNorm v.asIdeal ∣ a ∨ Ideal.absNorm v.asIdeal ∣ b ∨ Ideal.absNorm v.asIdeal ∣ c := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    have va : v.valuation ℚ (((a : ℤ) : ℚ)) = 1 := by
      by_contra h
      exact h1 (key a ha h)
    have vb : v.valuation ℚ (((b : ℤ) : ℚ)) = 1 := by
      by_contra h
      exact h2 (key b hb h)
    have comapIffVal_3 : v.valuation ℚ (((c : ℤ) : ℚ)) = 1 := by
      by_contra h
      exact h3 (key c hc h)
    rcases hvAux with hvAux | hvAux
    · apply hvAux
      rw [e1, map_div₀, va, comapIffVal_3, div_one]
    · apply hvAux
      rw [e2, Valuation.map_neg, map_div₀, vb, comapIffVal_3, div_one]
  rw [Nat.mem_primeFactors]
  refine ⟨hp, ?_, by positivity⟩
  rcases hdvd with h | h | h
  · exact (h.mul_right b).mul_right c
  · exact (h.mul_left a).mul_right c
  · exact h.mul_left (a * b)
/-- 逐步推得ArithCond_185。 -/
theorem unfoldAbcStatement : ArithCond_185 := by
  intro hV hN a b c ha hb absNormAux_10 habc
  unfold AbcStatement.logarithmicRadical
  rw [Module.finrank_self, Nat.cast_one, div_one]
  change ∑ᶠ v ∈ heightOneSpectrum_33 a c, Real.log ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ≤ _
  have hsub : (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) '' heightOneSpectrum_33 a c ⊆
      (((a * b * c).primeFactors : Finset ℕ) : Set ℕ) := by
    rintro _ ⟨v, hvAux, rfl⟩
    exact idealMemPrimeFactors hV ha hb habc v hvAux
  have hinj : Set.InjOn (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) (heightOneSpectrum_33 a c) :=
    hN.injOn
  have hfin : ((fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) '' heightOneSpectrum_33 a c).Finite :=
    (Finset.finite_toSet _).subset hsub
  calc ∑ᶠ v ∈ heightOneSpectrum_33 a c, Real.log ((Ideal.absNorm v.asIdeal : ℕ) : ℝ)
      = ∑ᶠ p ∈ (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) '' heightOneSpectrum_33 a c,
          Real.log (p : ℝ) :=
        (finsum_mem_image (f := fun p : ℕ => Real.log (p : ℝ)) hinj).symm
    _ = ∑ p ∈ hfin.toFinset, Real.log (p : ℝ) := finsum_mem_eq_finite_toFinset_sum _ hfin
    _ ≤ ∑ p ∈ (a * b * c).primeFactors, Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (hfin.toFinset_subset.mpr hsub)
          (fun p _ _ => Real.log_natCast_nonneg p)
    _ = Real.log (AbcStatement.naturalRadical (a * b * c) : ℝ) := by
        rw [AbcStatement.naturalRadical, Nat.cast_prod, Real.log_prod]
        intro p hp
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
end Arithmetic.E.PosMatSubD
end

/- P.M52549 -/
/- 用素分解及无穷位估计理想的对数范数。 -/
section
namespace Arithmetic.E.PosMatSubD
/-- 改写后证明AbcStatement.ht恒等式。 -/
theorem abcStatementEqLog (x : ℚ) : AbcStatement.ht x = Real.log ((max x.num.natAbs x.den : ℕ) : ℝ) := by
  rw [AbcStatement.ht, Module.finrank_self, Nat.cast_one, div_one, ← Rat.mulHeight₁_eq_max]
  rfl
/-- 由整数约束推出该结论。 -/
theorem coprimeCoprimeSelfAddRight : CoprimeAbcStatementCond := by
  intro a b c ha hb hab habc
  subst habc
  have hac : Nat.Coprime a (a + b) := Nat.coprime_self_add_right.2 hab
  have hc0 : (0 : ℤ) < ((a + b : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < a + b)
  have hcop : Nat.Coprime ((a : ℤ)).natAbs (((a + b : ℕ) : ℤ)).natAbs := by
    rw [Int.natAbs_natCast, Int.natAbs_natCast]; exact hac
  have hx : ((a : ℚ) / ((a + b : ℕ) : ℚ)) = (((a : ℤ) : ℚ) / (((a + b : ℕ) : ℤ) : ℚ)) := by
    push_cast; rfl
  have hnum : ((a : ℚ) / ((a + b : ℕ) : ℚ)).num = (a : ℤ) := by
    rw [hx]; exact Rat.num_div_eq_of_coprime hc0 hcop
  have hden : ((((a : ℚ) / ((a + b : ℕ) : ℚ)).den : ℕ) : ℤ) = ((a + b : ℕ) : ℤ) := by
    rw [hx]; exact Rat.den_div_eq_of_coprime hc0 hcop
  have hProdEqDerivation : ((a : ℚ) / ((a + b : ℕ) : ℚ)).den = a + b := by exact_mod_cast hden
  rw [abcStatementEqLog, hnum, hProdEqDerivation, Int.natAbs_natCast, max_eq_right (by omega)]
/-- 由naturalRadical推出naturalRadical至少为一。 -/
theorem oneLeAbcStatement (m : ℕ) : 1 ≤ AbcStatement.naturalRadical m := by
  unfold AbcStatement.naturalRadical
  exact Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
/-- 由线性关系推出指数的上界。 -/
theorem expLePow_3 (A : ℕ) : Real.exp (A : ℝ) ≤ (3 : ℝ) ^ A := by
  have h1 : Real.exp (A : ℝ) = Real.exp 1 ^ A := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [h1]
  have h2 : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9; linarith
  exact pow_le_pow_left₀ (Real.exp_pos 1).le h2 A
/-- 由线性关系推出该结论。 -/
theorem hcposDivNeZero : AbcStatementRelativeInequalityAt_6 := by
  intro hHt hLogBound ε A hε isInt181 a b c ha hb hab habc
  have hcpos : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hc0 : (c : ℚ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
  have hx0 : ((a : ℚ) / c) ≠ 0 := div_ne_zero (by exact_mod_cast ha.ne') hc0
  have hx1 : ((a : ℚ) / c) ≠ 1 := by
    intro h
    rw [div_eq_one_iff_eq hc0] at h
    have : a = c := by exact_mod_cast h
    omega
  have h := isInt181 ℚ (Module.finrank_self ℚ) ((a : ℚ) / c) hx0 hx1
  have hd : Real.log |((NumberField.discr ℚ : ℤ) : ℝ)| = 0 := by
    rw [NumberField.discr_rat]; simp
  rw [hHt a b c ha hb hab habc, hd] at h
  have hN := hLogBound a b c ha hb hab habc
  set R : ℝ := (AbcStatement.naturalRadical (a * b * c) : ℝ) with hR
  have hR1 : (1 : ℝ) ≤ R := by rw [hR]; exact_mod_cast oneLeAbcStatement _
  have hIdealEqPosOfNeZero : 0 < R := by linarith
  have diffExp : Real.log c ≤ (1 + ε) * Real.log R + A := by
    have := mul_le_mul_of_nonneg_left hN (by linarith : (0 : ℝ) ≤ 1 + ε)
    linarith
  have hexpAux : (c : ℝ) ≤ Real.exp (A : ℝ) * R ^ (1 + ε) := by
    rw [Real.rpow_def_of_pos hIdealEqPosOfNeZero, ← Real.exp_add]
    calc (c : ℝ) = Real.exp (Real.log c) := (Real.exp_log hcpos).symm
      _ ≤ Real.exp (A + Real.log R * (1 + ε)) := by
        apply Real.exp_le_exp.2; linarith
  have arithmeticCond_166 : 0 ≤ R ^ (1 + ε) := (Real.rpow_pos_of_pos hIdealEqPosOfNeZero _).le
  calc (c : ℝ) ≤ Real.exp (A : ℝ) * R ^ (1 + ε) := hexpAux
    _ ≤ (3 : ℝ) ^ A * R ^ (1 + ε) := mul_le_mul_of_nonneg_right (expLePow_3 A) arithmeticCond_166
    _ = ((3 ^ A : ℕ) : ℝ) * R ^ (1 + ε) := by push_cast; rfl
end Arithmetic.E.PosMatSubD
end

/- P.M72631 -/
/- 用素分解及无穷位估计理想的对数范数。 -/
section
namespace Arithmetic.E.PosMatSubD
open NumberField IsDedekindDomain
/-- 取eQImpl为Rat.ringOfIntegersEquiv。 -/
noncomputable def eQImpl : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv
/-- 由hy推出属于I.map。 -/
theorem iffIdealMemMapIffOfSurjective (I : Ideal (𝓞 ℚ)) (x : 𝓞 ℚ) : eQImpl x ∈ I.map eQImpl ↔ x ∈ I := by
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective eQImpl eQImpl.surjective).1 h
    exact eQImpl.injective hyx ▸ hy
  · exact Ideal.mem_map_of_mem eQImpl
/-- 改写后证明绝对范数恒等式。 -/
theorem idealEq_75 (I : Ideal (𝓞 ℚ)) :
    Ideal.absNorm I = Ideal.absNorm (I.map eQImpl) := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv I (I.map eQImpl) eQImpl rfl).toEquiv
/-- 改写后证明绝对范数恒等式。 -/
theorem idealEq_80 (I : Ideal (𝓞 ℚ)) :
    Ideal.span {((Ideal.absNorm I : ℕ) : ℤ)} = I.map eQImpl := by
  rw [idealEq_75]
  exact Int.ideal_span_absNorm_eq_self _
/-- 改写后证明属于Ideal.absNorm。 -/
theorem idealIff_15 (I : Ideal (𝓞 ℚ)) (n : ℤ) :
    (n : 𝓞 ℚ) ∈ I ↔ ((Ideal.absNorm I : ℕ) : ℤ) ∣ n := by
  rw [← Ideal.mem_span_singleton, idealEq_80, ← iffIdealMemMapIffOfSurjective, map_intCast, Int.cast_id]
/-- 改写后证明Ideal.absNorm。 -/
theorem idealAbsNorm_14 (v : HeightOneSpectrum (𝓞 ℚ)) : (Ideal.absNorm v.asIdeal).Prime := by
  haveI := v.isPrime
  have hJA : (v.asIdeal.map eQImpl).IsPrime := Ideal.map_isPrime_of_equiv eQImpl
  rw [← idealEq_80] at hJA
  have h0 : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  exact Nat.prime_iff_prime_int.2 ((Ideal.span_singleton_prime h0).1 hJA)
/-- 改写后证明该结论。 -/
theorem valuationIntVal : HeightOneSpectrumIdealCond := by
  intro v
  refine ⟨idealAbsNorm_14 v, fun n _ => ?_⟩
  have h2 : v.valuation ℚ (n : ℚ) = v.intValuation (n : 𝓞 ℚ) := by
    have := HeightOneSpectrum.valuation_of_algebraMap (K := ℚ) v (n : 𝓞 ℚ)
    simpa using this
  rw [h2, ← idealIff_15, ← HeightOneSpectrum.intValuation_lt_one_iff_mem]
  exact ⟨fun h => lt_of_le_of_ne (HeightOneSpectrum.intValuation_le_one v _) h, ne_of_lt⟩
/-- 用外延性验证该结论。 -/
theorem idealAbsNorm_12 : InjectiveHeightOneSpectrumCond := by
  intro v w h
  have h1 : Ideal.absNorm v.asIdeal = Ideal.absNorm w.asIdeal := h
  have h' : v.asIdeal.map eQImpl = w.asIdeal.map eQImpl := by
    rw [← idealEq_80, ← idealEq_80, h1]
  apply HeightOneSpectrum.ext
  ext x
  rw [← iffIdealMemMapIffOfSurjective, h', iffIdealMemMapIffOfSurjective]
end Arithmetic.E.PosMatSubD
end

/- P.M45947 -/
/- 用素分解及无穷位估计理想的对数范数。 -/
section
namespace Arithmetic.E.PosMatSubD
open Arithmetic Arithmetic.modularCard
/-- 由线性关系推出该结论。 -/
theorem oneBoundUnfold : AbcStatementRelativeInequalityAt_7 := by
  intro d ε A A' h hA F _ _ hF x h0 h1
  have h2 := hA F hF x h0 h1
  have h3 := oneBound_5 F
  unfold logDiscr at h3
  have h4 := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ 1 + Real.log |(NumberField.discr F : ℝ)|)
  linarith
end Arithmetic.E.PosMatSubD
end

/- P.M74175 -/
/- 用素分解及无穷位估计理想的对数范数。 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.Core
open Arithmetic
/-- 要求所需的J₀存在。 -/
def CardCond_11 : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → ∃ J₀ Q : ℕ, IntegerPrimeVanishingCriterion ι κ φ n s k J₀ Q
/-- 由h1推出CardCond_11。 -/
theorem cardCond_43 {constantSizeC : ℕ → ℕ} (hM : ComputableMonotoneCond) (hC : CardConstantSizeCCond constantSizeC) : CardCond_11 := by
  intro ι κ φ _ _ _ n s k h1 h2 h3 h4 h5 h6Aux
  obtain ⟨𝒯, hT, h⟩ := hC ι κ φ n s k h1 h2 h3 h4 h5 h6Aux
  obtain ⟨J₀, Q, hH⟩ := existsNilCons hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, _, h J₀ Q hH⟩
end Arithmetic.submoduleMatrix.Core
end
end

/- P.M92395 -/
/- 通过多项式的构造和消失阶估计得到子空间界。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open APF.PPM.WCP MvPolynomial
section
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
/-- 由hQ推出smDep的上界。 -/
private theorem submodDepBound_7 {γ γ' : ℝ} (h : γ ≤ γ') : smDep p dep K 1 γ ≤ smDep p dep K 1 γ' :=
  fun _ hQ => depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
/-- 改写后证明属于smDep。 -/
private theorem depMemSubmodDep_17 {γ : ℝ} (hγ : 0 ≤ γ) (k : K) : (C k : psIdl K dep) ∈ smDep p dep K 1 γ := by
  refine depIffSupp.2 fun a ha => ?_
  rw [C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simpa [idlEqP] using hγ
/-- 改写后证明属于smDep。 -/
private theorem prodMemSubmodDep_7 {α : Type} (s : Finset α) (f : α → psIdl K dep) (γ : α → ℝ)
    (h : ∀ i ∈ s, f i ∈ smDep p dep K 1 (γ i)) : ∏ i ∈ s, f i ∈ smDep p dep K 1 (∑ i ∈ s, γ i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using depMemSubmodDep_17 p le_rfl (1 : K)
  · intro a s ha ih h
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mulDep (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
/-- 改写后证明属于smDep。 -/
private theorem mulMemSubmodDep_5 (J : Submodule K (psIdl K dep)) {D e D' : ℝ} (hle : D + e ≤ D') {z y : psIdl K dep}
    (hz : z ∈ smDep p dep K 1 e) (hy : y ∈ J * smDep p dep K 1 D) : z * y ∈ J * smDep p dep K 1 D' := by
  have hJA : J * smDep p dep K 1 D ≤ (J * smDep p dep K 1 D').comap (LinearMap.mulLeft K z) := by
    refine Submodule.mul_le.2 fun j hj q hq => Submodule.mem_comap.2 ?_
    rw [LinearMap.mulLeft_apply, mul_left_comm, mul_comm z q]
    exact Submodule.mul_mem_mul hj (submodDepBound_7 p hle (mulDep hq hz))
  exact Submodule.mem_comap.1 (hJA hy)
/-- 由线性关系推出属于Submodule.span。 -/
theorem pMemSubmod_2 {τ : Type} [Fintype τ] [DecidableEq τ] (J : Submodule K (psIdl K dep))
    (v A : τ → psIdl K dep) (G : τ → ℕ) (T : ℕ) (c : K) (hc : c ≠ 0) (hvAux : ∀ g, v g ∈ smDep p dep K 1 1)
    (hA : ∀ g, A g ∈ smDep p dep K 1 1)
    (hrel : (∑ g, A g * ∏ g' ∈ Finset.univ.erase g, v g' ^ G g') - C c ∈ J) {P : psIdl K dep} {D : ℝ}
    (hP0 : P ∈ smDep p dep K 1 D)
    (hP : ∀ g, P ∈ Submodule.span K {v g ^ (G g * T)} * smDep p dep K 1 D ⊔ J * smDep p dep K 1 D) :
    P ∈ Submodule.span K {(∏ g, v g ^ G g) ^ T} * smDep p dep K 1 (D + Fintype.card τ * T * (1 + ∑ g, G g)) ⊔
      J * smDep p dep K 1 (D + Fintype.card τ * T * (1 + ∑ g, G g)) := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 1 + ∑ g, (G g : ℝ) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = Fintype.card τ * T := ⟨_, rfl⟩
  have hL1Aux : 1 ≤ L := by
    have : (0 : ℝ) ≤ ∑ g, (G g : ℝ) := Finset.sum_nonneg fun g _ => Nat.cast_nonneg _
    rw [hL]; linarith
  have he : D + (n : ℝ) * L = D + Fintype.card τ * T * (1 + ∑ g, G g) := by
    rw [hn, hL]; push_cast; ring
  rw [← he]
  obtain ⟨e, heAux⟩ : ∃ e : ℝ, e = D + (n : ℝ) * L := ⟨_, rfl⟩
  rw [← heAux]
  have hDe : D ≤ e := by
    have : (0 : ℝ) ≤ n * L := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    rw [heAux]; linarith
  rcases isEmpty_or_nonempty τ with hτ | hτ
  · have hCc : C c ∈ J := by simpa using hrel
    have hPc : C c * (c⁻¹ • P)    = P := by
      rw [mul_smul_comm, C_mul',  smul_smul, inv_mul_cancel₀ hc, one_smul]
    refine Submodule.mem_sup_right ?_
    rw [← hPc]
    exact Submodule.mul_mem_mul   hCc (submodDepBound_7 p hDe (Submodule.smul_mem _ _ hP0))
  obtain ⟨W, hWdef⟩ : ∃ W : τ → psIdl K dep, W = fun g => ∏ g' ∈ Finset.univ.erase g, v g' ^ G g' := ⟨_, rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ S : psIdl K dep, S = ∑ g, A g * W g := ⟨_, rfl⟩
  have hSymbolEq : S - C c ∈ J := by rw [hSdef, hWdef]; exact hrel
  have hAlgebraMapCoeff : ∀ g, W g * v g ^ G g = ∏ g', v g' ^ G g' := by
    intro g; rw [hWdef]; exact Finset.prod_erase_mul _ _ (Finset.mem_univ g)
  have hW : ∀ g, W g ∈ smDep p dep K 1 (L - 1) := by
    intro g
    rw [hWdef]
    refine submodDepBound_7 p ?_ (prodMemSubmodDep_7 p (Finset.univ.erase g) (fun g' => v g' ^ G g')
      (fun g' => (G g' : ℝ) * 1) fun g' _ => powDep (hvAux g') (G g'))
    simp only [mul_one]
    rw [hL, add_sub_cancel_left]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => Nat.cast_nonneg _
  have hProjectiveVarietiesBound : ∀ g, A g * W g ∈ smDep p dep K 1 L := by
    intro g
    have h := mulDep (hA g) (hW g)
    rwa [show (1 : ℝ) + (L - 1) = L by ring] at h
  have hS : S ∈ smDep p dep K 1 L := by rw [hSdef]; exact sum_mem fun g _ => hProjectiveVarietiesBound g
  obtain ⟨R, hSmEqMaxSm⟩ : ∃ R : psIdl K dep, R = ∑ i ∈ Finset.range n, S ^ i * C c ^ (n - 1 - i) := ⟨_, rfl⟩
  have hgeom : R * (S - C c) = S ^ n - C c ^ n := by rw [hSmEqMaxSm]; exact geom_sum₂_mul S (C c) n
  have hR : R ∈ smDep p dep K 1 (n * L) := by
    rw [hSmEqMaxSm]
    refine sum_mem fun i hi => ?_
    have h1 := mulDep (powDep hS i) (depMemSubmodDep_17 p (dep := dep) le_rfl (c ^ (n - 1 - i)))
    rw [add_zero, map_pow] at h1
    refine submodDepBound_7 p ?_ h1
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.1 hi).le) (by linarith)
  have hJA : (S ^ n - C c ^ n) * P ∈ J * smDep p dep K 1 e := by
    rw [← hgeom, show R * (S - C c) * P = (S - C c) * (R * P) by ring]
    exact Submodule.mul_mem_mul hSymbolEq (submodDepBound_7 p (by rw [heAux]; linarith) (mulDep hR hP0))
  have hSn : S ^ n * P ∈ Submodule.span K {(∏ g, v g ^ G g) ^ T} * smDep p dep K 1 e ⊔ J * smDep p dep K 1 e := by
    rw [hSdef, Finset.sum_pow', Finset.sum_mul]
    refine sum_mem fun φ _ => ?_
    obtain ⟨g, hg⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (f := φ) (n := T)
      (by rw [Fintype.card_fin, hn])
    obtain ⟨F, hFsub, hEncardEqIndex⟩ := Finset.exists_subset_card_eq hg
    have hFg : ∀ i ∈ F, φ i = g := fun i hi => (Finset.mem_filter.1 (hFsub hi)).2
    have hHprodEq : ∏ i ∈ F, A (φ i) * W (φ i) = (A g * W g) ^ T := by
      rw [← hEncardEqIndex, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun i hi => by rw [hFg i hi]
    have hcard : (T : ℝ) + (Fᶜ.card : ℝ) = n := by
      have h := Finset.card_add_card_compl F
      rw [hEncardEqIndex, Fintype.card_fin] at h
      exact_mod_cast h
    have hltA : (n : ℝ) * L = T * L + Fᶜ.card * L := by rw [← hcard]; ring
    have hAddOrderOfEqN : (T : ℝ) * 1 ≤ T * L := mul_le_mul_of_nonneg_left hL1Aux (Nat.cast_nonneg T)
    have hQ := prodMemSubmodDep_7 p Fᶜ (fun i => A (φ i) * W (φ i)) (fun _ => L) fun i _ => hProjectiveVarietiesBound (φ i)
    rw [Finset.sum_const, nsmul_eq_mul] at hQ
    rw [← Finset.prod_mul_prod_compl F, hHprodEq]
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 (hP g)
    obtain ⟨q, hq, evalDerivative_2⟩ := Submodule.mem_span_singleton_mul.1 hx
    rw [← hxy, ← evalDerivative_2, mul_add]
    refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · rw [show (A g * W g) ^ T * (∏ i ∈ Fᶜ, A (φ i) * W (φ i)) * (v g ^ (G g * T) * q) =
          (W g * v g ^ G g) ^ T * (A g ^ T * (∏ i ∈ Fᶜ, A (φ i) * W (φ i)) * q) by rw [pow_mul]; ring, hAlgebraMapCoeff g]
      refine Submodule.mem_span_singleton_mul.2 ⟨_, submodDepBound_7 p ?_ (mulDep (mulDep (powDep (hA g) T) hQ) hq), rfl⟩
      rw [heAux]; linarith
    · exact mulMemSubmodDep_5 p J (by rw [heAux]; linarith) (mulDep (powDep (hProjectiveVarietiesBound g) T) hQ) hy
  have hcnAux : C (c ^ n) * P = S ^ n * P - (S ^ n - C c ^ n) * P := by rw [map_pow]; ring
  have hmem : C (c ^ n) * P ∈ Submodule.span K {(∏ g, v g ^ G g) ^ T} * smDep p dep K 1 e ⊔ J * smDep p dep K 1 e := by
    rw [hcnAux]; exact sub_mem hSn (Submodule.mem_sup_right hJA)
  have hPc : (c ^ n)⁻¹ • (C (c ^ n) * P) = P := by
    rw [C_mul', smul_smul, inv_mul_cancel₀ (pow_ne_zero n hc), one_smul]
  rw [← hPc]
  exact Submodule.smul_mem _ _ hmem
end
end Arithmetic.Roth.Subspace
end
end

/- P.M19983 -/
/- 研究高度估计所需的辅助条件。 -/
section
noncomputable section
namespace Arithmetic
open modularCard
section Calculus
variable {α : Type} [Primcodable α] {f g : α → ℕ}
/-- 由comp推出Computable。 -/
theorem coeffEq (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg
/-- 由comp推出Computable。 -/
theorem coeffMemW (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg
/-- 由1推出Computable。 -/
theorem computableGtPow (hf : Computable f) (hg : Computable g) : Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
/-- 由const推出Computable。 -/
theorem computableGtC (c : ℕ) : Computable fun _ : α => c := Computable.const c
/-- 由coeffMemW推出Computable。 -/
theorem computableGt_47 {d t : α → ℕ} (hd : Computable d) (ht : Computable t) : Computable fun a => lamEqMatrix (d a) (t a) :=
  coeffMemW (coeffMemW (computableGtC 22) (coeffEq ht (computableGtC 2))) (computableGtPow (computableGtC 2) (coeffEq hd (computableGtC 2)))
/-- 由coeffMemW推出Computable。 -/
theorem computableGtLamEq (s : ℕ) {d t : α → ℕ} (hd : Computable d) (ht : Computable t) : Computable fun a => lamE s (d a) (t a) :=
  coeffMemW (coeffMemW (computableGtC (40 * (s + 1))) (coeffEq ht (computableGtC 2))) (computableGtPow (computableGtC 2) (coeffEq hd (computableGtC 2)))
/-- 由coeffMemW推出Computable。 -/
theorem computableGt_35 (s : ℕ) {d r l m κ : α → ℕ} (hd : Computable d) (hr : Computable r) (hl : Computable l)
    (hm : Computable m) (hκ : Computable κ) : Computable fun a => powEqMul (d a) (r a) s (l a) (m a) (κ a) :=
  coeffMemW (coeffMemW (coeffMemW (computableGtC 100) hd) (computableGtPow hr (computableGtC 4)))
    (coeffEq (coeffMemW (coeffMemW (computableGtC 8) (computableGtPow (coeffEq hm (computableGtC 1)) (computableGtC 2))) (coeffEq (coeffEq hl (computableGtC s)) (computableGtC 1)))
      (coeffMemW (computableGtPow (coeffMemW (computableGtC 8) hd) (coeffEq hd (computableGtC 1))) (coeffEq hκ (computableGtC 1))))
/-- 由coeffEq推出Computable。 -/
theorem computableGtMatrix_2 {cF : ℕ → ℕ → ℕ} (hc : Computable₂ cF) {d t J Q : α → ℕ} (hd : Computable d) (ht : Computable t)
    (hJA : Computable J) (hQ : Computable Q) : Computable fun a => matrixAux_63 cF (d a) (t a) (J a) (Q a) :=
  coeffEq (coeffEq (coeffEq (coeffMemW (computableGt_47 hd ht) (hc.comp hd (computableGt_47 hd ht))) hJA) hQ) (computableGtC 1)
end Calculus
/-- 由定义得该结论。 -/
theorem abcStatementComputableRelativeAbc_7 {constantSizeC blockSize : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (mvPolyBound : Computable constantSizeC) (isAdicCompleteSpan : Computable blockSize)
    (cc : Computable₂ cF) (hM : ComputableMonotoneCond_4) (hE : ComputableCond_25) (hC : CardConstantSizeCCond constantSizeC) (hO : BlockSizeCardCond blockSize)
    (hF : NumFieldLmulCharpolyCond cF) (hA : CardPrimeCond) (hG : MaxCandidateOrderCond) : AbcStatement.ComputableRelativeAbc := by
  obtain ⟨B, cBImpl, mBImpl, hB⟩ := hM
  obtain ⟨s, memSupportIffCoeffSum, kf, cm, mat23, hs⟩ := hE
  let k : ℕ → ℕ → ℕ := fun d t => powEqMul d (lamEqMatrix d t) s (lamE s d t) (memSupportIffCoeffSum (lamE s d t)) (kf (lamE s d t))
  have cl := computableGtLamEq s (Computable.fst (α := ℕ) (β := ℕ)) Computable.snd
  have hk : Computable fun a : ℕ × ℕ => k a.1 a.2 :=
    computableGt_35 s Computable.fst (computableGt_47 Computable.fst Computable.snd) cl (cm.comp cl) (mat23.comp cl)
  have h1 : Computable fun a : ℕ × ℕ => blockSize (k a.1 a.2) := isAdicCompleteSpan.comp hk
  have h2 : Computable fun a : ℕ × ℕ => constantSizeC (blockSize (k a.1 a.2)) := mvPolyBound.comp h1
  have h3 : Computable fun a : ℕ × ℕ => B (constantSizeC (blockSize (k a.1 a.2))) := cBImpl.comp h2
  refine ⟨fun d t => matrixAux_63 cF d t ((B (constantSizeC (blockSize (k d t))) + B (constantSizeC (blockSize (k d t))) + 1) * constantSizeC (blockSize (k d t)))
    (((B (constantSizeC (blockSize (k d t))) + 1) * constantSizeC (blockSize (k d t)) + 1) * blockSize (k d t)),
    computableGtMatrix_2 cc Computable.fst Computable.snd (coeffMemW (coeffEq (coeffEq h3 h3) (computableGtC 1)) h2)
      (coeffMemW (coeffEq (coeffMemW (coeffEq h3 (computableGtC 1)) h2) (computableGtC 1)) h1), fun d t => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact mvPEqZero2 _ _
  obtain ⟨𝒯, hT, h⟩ := existsConstantSizeCBlockSize hC hO hF hA hG hd (hs (lamE s d t))
  exact h _ _ fun T hT' => (hB T (hT T hT').1).mono (mBImpl (hT T hT').2) (mBImpl (hT T hT').2)
end Arithmetic
end
end

/- P.M97282 -/
/- 研究高度估计所需的辅助条件。 -/
section
noncomputable section
namespace Arithmetic.Roth
open MvPolynomial
/-- 取wt为![a, b]。 -/
def wt (a b : ℕ) : Fin 2 → ℕ := ![a, b]
/-- 取该量为eval ![x, y] Φ。 -/
def optionEquivLeftEqAeval_2 (Φ : MvPolynomial (Fin 2) ℤ) (x y : ℤ) : ℤ := eval ![x, y] Φ
/-- 以求和定义IsOpenIsConnected。 -/
def IsOpenIsConnected (Φ : MvPolynomial (Fin 2) ℤ) : ℝ := ∑ m ∈ Φ.support, |(Φ.coeff m : ℝ)|
/-- 用幂运算定义ratFuncSubmod_2。 -/
def ratFuncSubmod_2 (a b : ℕ) (x y : ℤ) : ℝ := max (|(x : ℝ)| ^ ((1 : ℝ) / a)) (|(y : ℝ)| ^ ((1 : ℝ) / b))
/-- 取row2为Real.sqrt (δ * (a + b))。 -/
def row2 (a b δ : ℕ) : ℝ := Real.sqrt (δ * (a + b))
/-- 汇集pos、le等数据。 -/
structure Data (a b δ : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) : Prop where
  pos : 0 < a
  le : a ≤ b
  isRelBind : Nat.Coprime a b
  facBd : a + b < δ
  iso : IsWeightedHomogeneous (wt a b) Φ δ
  squarefreePull : Squarefree (MvPolynomial.map (Int.castRingHom ℚ) Φ)
  adjoinMembership_2 : (a = 1 ∧ b = 1) ∨ (¬ (X 0 : MvPolynomial (Fin 2) ℤ) ∣ Φ ∧ ¬ (X 1 : MvPolynomial (Fin 2) ℤ) ∣ Φ)
/-- 要求幂的上界。 -/
def NumRk5 (a b δ : ℕ) (β C0 C1 : ℝ) (Φ : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, optionEquivLeftEqAeval_2 Φ x y ≠ 0 → C0 + C1 * Real.log (IsOpenIsConnected Φ) ≤ Real.log (ratFuncSubmod_2 a b x y) →
    ratFuncSubmod_2 a b x y ^ ((δ : ℝ) - row2 a b δ - β) < |(optionEquivLeftEqAeval_2 Φ x y : ℝ)|
/-- 要求所需的C0存在。 -/
def RowEqMvPolyCond : Prop :=
  ∀ a b δ : ℕ, ∀ β : ℝ, 0 < β → β ≤ δ - row2 a b δ →
    ∃ C0 C1 : ℝ, ∀ Φ : MvPolynomial (Fin 2) ℤ, Data a b δ Φ → NumRk5 a b δ β C0 C1 Φ
/-- 要求所需的C0存在。 -/
def RowEqMvPolyCond_3 : Prop :=
  ∀ a b δ : ℕ, ∀ β : ℝ, 0 < β → β ≤ δ - row2 a b δ →
    ∀ Φ : MvPolynomial (Fin 2) ℤ, Data a b δ Φ → ∃ C0 : ℝ, NumRk5 a b δ β C0 0 Φ
/-- 要求所需的C0存在。 -/
def ComputableRowEqCond : Prop :=
  ∃ C0 C1 : ℕ × ℕ × ℕ × ℕ → ℕ, Computable C0 ∧ Computable C1 ∧
    ∀ a b δ n : ℕ, 1 / ((n : ℝ) + 1) ≤ δ - row2 a b δ →
      ∀ Φ : MvPolynomial (Fin 2) ℤ, Data a b δ Φ →
        NumRk5 a b δ (1 / ((n : ℝ) + 1)) (C0 (a, b, δ, n)) (C1 (a, b, δ, n)) Φ
/-- 要求NumRk5。 -/
def RowEqMvPolyCond_2 (C0 C1 : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ a b δ n : ℕ, 1 / ((n : ℝ) + 1) ≤ δ - row2 a b δ → ∀ Φ : MvPolynomial (Fin 2) ℤ, Data a b δ Φ →
    NumRk5 a b δ (1 / ((n : ℝ) + 1)) (C0 a b δ n) (C1 a b δ n) Φ
/-- 要求幂的上界。 -/
def MvPolyIsHomogCond_43 (d : ℕ) (β C0 C1 : ℝ) : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℤ, F.IsHomogeneous d → Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F) →
    ∀ x y : ℤ, optionEquivLeftEqAeval_2 F x y ≠ 0 → C0 + C1 * Real.log (IsOpenIsConnected F) ≤ Real.log (max |(x : ℝ)| |(y : ℝ)|) →
      max |(x : ℝ)| |(y : ℝ)| ^ ((d : ℝ) - Real.sqrt (2 * d) - β) < |(optionEquivLeftEqAeval_2 F x y : ℝ)|
/-- 要求所需的C0存在。 -/
def SqrtCond_5 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ d - Real.sqrt (2 * d) → ∃ C0 C1 : ℝ, MvPolyIsHomogCond_43 d β C0 C1
/-- 以求和定义coefficientNorm。 -/
def coefficientNorm (f : Polynomial ℤ) : ℝ := ∑ i ∈ f.support, |(f.coeff i : ℝ)|
/-- 要求幂的上界。 -/
def PolyNatDegreeCond_7 (d : ℕ) (β C0 C1 : ℝ) : Prop :=
  ∀ f : Polynomial ℤ, f.natDegree = d → Irreducible (f.map (Int.castRingHom ℚ)) →
    ∀ α : ℝ, Polynomial.aeval α f = 0 → ∀ x y : ℤ, 0 < y → C0 + C1 * Real.log (coefficientNorm f) ≤ Real.log y →
      (y : ℝ) ^ (-Real.sqrt (2 * d) - 2 * β) < |α - x / y|
/-- 要求所需的C0存在。 -/
def SqrtCond_8 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ β : ℝ, 0 < β → β ≤ d - Real.sqrt (2 * d) → ∃ C0 C1 : ℝ, PolyNatDegreeCond_7 d β C0 C1
/-- 要求所需的C0存在。 -/
def ComputableSqrtCond : Prop :=
  ∃ C0 C1 : ℕ × ℕ → ℕ, Computable C0 ∧ Computable C1 ∧
    ∀ d n : ℕ, 3 ≤ d → 1 / ((n : ℝ) + 1) ≤ d - Real.sqrt (2 * d) →
      MvPolyIsHomogCond_43 d (1 / ((n : ℝ) + 1)) (C0 (d, n)) (C1 (d, n)) ∧
      PolyNatDegreeCond_7 d (1 / ((n : ℝ) + 1)) (C0 (d, n)) (C1 (d, n))
/-- 要求MvPolyIsHomogCond_43等条件同时成立。 -/
def SqrtCond_2 (C0 C1 : ℕ → ℕ → ℕ) : Prop :=
  ∀ d n : ℕ, 3 ≤ d → 1 / ((n : ℝ) + 1) ≤ d - Real.sqrt (2 * d) →
    MvPolyIsHomogCond_43 d (1 / ((n : ℝ) + 1)) (C0 d n) (C1 d n) ∧ PolyNatDegreeCond_7 d (1 / ((n : ℝ) + 1)) (C0 d n) (C1 d n)
/-- 要求ratFuncSubmod_2等条件同时成立。 -/
def SqrtCond_6 (β xNeZeroIsHomogeneousXNotMem : ℝ) : Prop :=
  ∀ x y : ℤ,
    (x ^ 3 ≠ y ^ 2 → xNeZeroIsHomogeneousXNotMem ≤ ratFuncSubmod_2 2 3 x y → ratFuncSubmod_2 2 3 x y ^ (6 - Real.sqrt 30 - β) < |((x ^ 3 - y ^ 2 : ℤ) : ℝ)|) ∧
    (4 * x ^ 3 ≠ y ^ 2 → xNeZeroIsHomogeneousXNotMem ≤ ratFuncSubmod_2 2 3 x y →
      ratFuncSubmod_2 2 3 x y ^ (6 - Real.sqrt 30 - β) < |((4 * x ^ 3 - y ^ 2 : ℤ) : ℝ)|)
/-- 要求存在性。 -/
def SqrtSqrtCondCond_2 : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ xNeZeroIsHomogeneousXNotMem : ℝ, SqrtCond_6 β xNeZeroIsHomogeneousXNotMem
/-- 要求SqrtCond_6。 -/
def SqrtSqrtCondCond (xNeZeroIsHomogeneousXNotMem : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 6 - Real.sqrt 30 → SqrtCond_6 (1 / ((n : ℝ) + 1)) (xNeZeroIsHomogeneousXNotMem n)
/-- 用幂运算定义hscalarImpl。 -/
def hscalarImpl (c : Fin 4 → ℤ) (x y : ℤ) : ℤ := c 0 * x ^ 3 + c 1 * x ^ 2 * y + c 2 * x * y ^ 2 + c 3 * y ^ 3
/-- 用幂运算定义arithmeticRoth_60。 -/
def arithmeticRoth_60 (c : Fin 4 → ℤ) : ℤ :=
  c 1 ^ 2 * c 2 ^ 2 - 4 * c 0 * c 2 ^ 3 - 4 * c 1 ^ 3 * c 3 - 27 * c 0 ^ 2 * c 3 ^ 2 + 18 * c 0 * c 1 * c 2 * c 3
/-- 用幂运算定义H3A。 -/
def H3A (c : Fin 4 → ℤ) (x y : ℤ) : ℤ :=
  (c 1 ^ 2 - 3 * c 0 * c 2) * x ^ 2 + (c 1 * c 2 - 9 * c 0 * c 3) * x * y + (c 2 ^ 2 - 3 * c 1 * c 3) * y ^ 2
/-- 用幂运算定义MvPolyIdealCond。 -/
def MvPolyIdealCond (c : Fin 4 → ℤ) (x y : ℤ) : ℤ :=
  (27 * c 0 ^ 2 * c 3 - 9 * c 0 * c 1 * c 2 + 2 * c 1 ^ 3) * x ^ 3
  + (27 * c 0 * c 1 * c 3 - 18 * c 0 * c 2 ^ 2 + 3 * c 1 ^ 2 * c 2) * x ^ 2 * y
  + (-27 * c 0 * c 2 * c 3 + 18 * c 1 ^ 2 * c 3 - 3 * c 1 * c 2 ^ 2) * x * y ^ 2
  + (-27 * c 0 * c 3 ^ 2 + 9 * c 1 * c 2 * c 3 - 2 * c 2 ^ 3) * y ^ 3
/-- 整理多项式得幂恒等式。 -/
theorem powEqHscalar (c : Fin 4 → ℤ) (x y : ℤ) :
    4 * H3A c x y ^ 3 - MvPolyIdealCond c x y ^ 2 = 27 * arithmeticRoth_60 c * hscalarImpl c x y ^ 2 := by
  unfold H3A MvPolyIdealCond arithmeticRoth_60 hscalarImpl; ring
/-- 由比值定义sqrtAux_8。 -/
def sqrtAux_8 (β : ℝ) : ℝ := Real.sqrt (15 / 2) + β / 2
/-- 要求幂的上界。 -/
def HscalarSqrtCond (β xNeZeroIsHomogeneousXNotMem : ℝ) : Prop :=
  ∀ (c : Fin 4 → ℤ) (x y : ℤ), arithmeticRoth_60 c ≠ 0 → hscalarImpl c x y ≠ 0 → xNeZeroIsHomogeneousXNotMem ≤ ratFuncSubmod_2 2 3 (H3A c x y) (MvPolyIdealCond c x y) →
    ratFuncSubmod_2 2 3 (H3A c x y) (MvPolyIdealCond c x y) ^ (6 - 2 * sqrtAux_8 β) < 27 * |(arithmeticRoth_60 c : ℝ)| * (hscalarImpl c x y : ℝ) ^ 2
/-- 要求存在性。 -/
def SqrtCond_10 : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ xNeZeroIsHomogeneousXNotMem : ℝ, HscalarSqrtCond β xNeZeroIsHomogeneousXNotMem
/-- 由max构造addBd7。 -/
def addBd7 (c : Fin 4 → ℤ) : ℝ := max (max |(c 0 : ℝ)| |(c 1 : ℝ)|) (max |(c 2 : ℝ)| |(c 3 : ℝ)|)
/-- 要求幂的上界。 -/
def HscalarAddBoundCond (β xNeZeroIsHomogeneousXNotMem : ℝ) : Prop :=
  ∀ (c : Fin 4 → ℤ) (α : ℝ) (x y : ℤ), c 0 ≠ 0 → (∀ u v : ℤ, v ≠ 0 → hscalarImpl c u v ≠ 0) →
    (c 0 : ℝ) * α ^ 3 + c 1 * α ^ 2 + c 2 * α + c 3 = 0 → |α| ≤ 1 → 0 < y → 30 * addBd7 c * max 1 xNeZeroIsHomogeneousXNotMem ≤ y →
      (2 * addBd7 c * y) ^ (-sqrtAux_8 β) / 150 < |α - x / y|
/-- 要求存在性。 -/
def SqrtCond_9 : Prop := ∀ β : ℝ, 0 < β → β ≤ 6 - Real.sqrt 30 → ∃ xNeZeroIsHomogeneousXNotMem : ℝ, HscalarAddBoundCond β xNeZeroIsHomogeneousXNotMem
/-- 要求HscalarSqrtCond等条件同时成立。 -/
def ComputableCond_7 (xNeZeroIsHomogeneousXNotMem : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 6 - Real.sqrt 30 →
    HscalarSqrtCond (1 / ((n : ℝ) + 1)) (xNeZeroIsHomogeneousXNotMem n) ∧ HscalarAddBoundCond (1 / ((n : ℝ) + 1)) (xNeZeroIsHomogeneousXNotMem n)
/-- 要求RowEqMvPolyCond等条件同时成立。 -/
def SqrtCondCond_3 : Prop := RowEqMvPolyCond ∧ RowEqMvPolyCond_3 ∧ SqrtCond_5 ∧ SqrtCond_8 ∧ SqrtSqrtCondCond_2 ∧ SqrtCond_10 ∧ SqrtCond_9
/-- 要求ComputableRowEqCond等条件同时成立。 -/
def ArithRothCond_51 : Prop := ComputableRowEqCond ∧ ComputableSqrtCond
end Arithmetic.Roth
end
end
