import Conjectures.Goldbach.AlreadRationalInjection.SubspaceAuxiliaryPolynomial3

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
通过多项式的构造和消失阶估计得到子空间界。
-/

/- P.M22538 -/
/- 通过多项式的构造和消失阶估计得到子空间界。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open APF APF.PPM.WCP MvPolynomial Arithmetic
section General
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
/-- 改写后证明WittVector.truncate恒等式。 -/
private theorem wittVectorEq_25 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {n : ℕ}
    {x y : WittVector p A} (h : WittVector.truncate n x = WittVector.truncate n y) :
    WittVector.truncate n (WittVector.map f x) = WittVector.truncate n (WittVector.map f y) := by
  rw [DepVec.wittIffCoeff] at h ⊢
  intro j hj
  rw [WittVector.map_coeff, WittVector.map_coeff, h j hj]
/-- 改写后证明WittVector.truncate恒等式。 -/
private theorem wittVectorEq_48 {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z : Pt p ι S) (l : ι) :
    WittVector.truncate n (WittVector.map (ev K (fun _ : ι => n) z : psIdl K (fun _ : ι => n) →+* S)
      (aevalId p (fun _ : ι => n) K l)) = WittVector.truncate n (z l) := by
  refine DepVec.wittIffCoeff.2 fun j hj => ?_
  rw [WittVector.map_coeff]
  show ev K (fun _ : ι => n) z ((aevalId p (fun _ : ι => n) K l).coeff j) = _
  rw [show (aevalId p (fun _ : ι => n) K l).coeff j = X (⟨(l, j), hj⟩ : inrE fun _ : ι => n) from dif_pos hj]
  exact depEqCoeff z _
/-- 用外延性验证WittVector.map恒等式。 -/
private theorem wittVectorEq_19 {ι S : Type} [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : Pt p ι S)
    (c : WittVector p K) :
    WittVector.map (ev K dep z : psIdl K dep →+* S) (WittVector.map (C : K →+* psIdl K dep) c) =
      WittVector.map (algebraMap K S) c := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact aeval_C _ _
/-- 改写后证明WVD.AnalyticAtH。 -/
private theorem mvPolyWittVector_9 {ι : Type} {dep : ι → ℕ} (Φ : WVD.MulSubgroups (psIdl K dep)) (hΦ : ∀ c : K, C c ∈ Φ.F 0) (m : ℕ)
    (c : WittVector p K) : WVD.AnalyticAtH Φ 0 m (WittVector.map (C : K →+* psIdl K dep) c) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact hΦ _
/-- 由mprA推出WVD.AnalyticAtH。 -/
private theorem wittVectorDep {ι κ : Type} [Fintype κ] {dep : ι → ℕ} (Φ : WVD.MulSubgroups (psIdl K dep))
    (hΦ : ∀ c : K, C c ∈ Φ.F 0) {γ : ℤ} {m : ℕ} (c : κ → WittVector p K) (w : κ → WittVector p (psIdl K dep))
    (hw : ∀ b, WVD.AnalyticAtH Φ γ m (w b)) : WVD.AnalyticAtH Φ γ m (∑ b, WittVector.map (C : K →+* psIdl K dep) (c b) * w b) :=
  WVD.AnalyticAtH.mprA fun b _ => ((mvPolyWittVector_9 Φ hΦ m (c b)).mul (hw b)).ofeqA (zero_add γ)
/-- 改写后证明WVD.AnalyticAtH。 -/
private theorem wittVectorGtAevalEq {ι ι' : Type} {natural37 : ι' → ℕ} (Φ : WVD.MulSubgroups (psIdl K natural37)) {γ : ℤ} {m : ℕ}
    (z : Pt p ι (psIdl K natural37)) (l : ι) (h : WVD.AnalyticAtH Φ γ m (z l)) :
    WVD.AnalyticAtH Φ γ m (WittVector.map (ev K (fun _ : ι => m + 1) z : psIdl K (fun _ : ι => m + 1) →+* psIdl K natural37)
      (aevalId p (fun _ : ι => m + 1) K l)) := fun j hj => by
  rw [DepVec.wittIffCoeff.1 (wittVectorEq_48 (m + 1) z l) j (Nat.lt_succ_of_le hj)]
  exact h j hj
variable {ι : Type} [Fintype ι] [DecidableEq ι]
/-- 化简后证明WVD.AnalyticAtH。 -/
private theorem depSubfield (m : ℕ) (l : ι) :
    WVD.AnalyticAtH (dep4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m (aevalId p (fun _ : ι => m + 1) K l) :=
  (depMem3 (p := p) (dep := fun _ : ι => m + 1) (K := K) Finset.univ l m).ofeqA (by simp)
/-- 改写后证明WVD.AnalyticAtH。 -/
private theorem subfieldGtDep (m : ℕ) (l : ι) :
    WVD.AnalyticAtH (WVD.mvP14 K fun v : inrE (fun _ : ι => m + 1) => -(dep3 p (m + 1) Finset.univ v : ℤ)) (-1) m
      (aevalId p (fun _ : ι => m + 1) K l) := by
  intro j hj
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [show (aevalId p (fun _ : ι => m + 1) K l).coeff j = X (⟨(l, j), hj'⟩ : inrE fun _ : ι => m + 1) from dif_pos hj']
  have h := WVD.mvPMem2 (R := K) (fun v : inrE (fun _ : ι => m + 1) => -(dep3 p (m + 1) Finset.univ v : ℤ))
    ⟨(l, j), hj'⟩
  have hw : (-(dep3 (dep := fun _ : ι => m + 1) p (m + 1) Finset.univ ⟨(l, j), hj'⟩ : ℤ)) = -1 * (p : ℤ) ^ j := by
    simp [dep3]
  rwa [hw] at h
/-- 化简后证明属于smDep。 -/
private theorem pMemSubmodDep_2 {m : ℕ} {P : psIdl K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (dep4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x) (hx : (x : ℝ) * p / (p : ℝ) ^ (m + 1) ≤ γ) :
    P ∈ smDep p (fun _ : ι => m + 1) K 1 γ := by
  have h := SigDep.qDep4 (p := p) (fun _ => le_rfl) hP
  simp only [SigDep.univEqOne] at h
  exact depIffSupp.2 fun a ha => (depIffSupp.1 h a ha).trans hx
/-- 整理多项式得属于smDep。 -/
private theorem coeffMemSubmodDep_5 {m : ℕ} {z : WittVector p (psIdl K fun _ : ι => m + 1)} {c : ℕ}
    (hz : WVD.AnalyticAtH (dep4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) (c : ℤ) m z) {l : ℕ} (hl : l < m + 1) :
    z.coeff l ∈ smDep p (fun _ : ι => m + 1) K 1 (c * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) :=
  pMemSubmodDep_2 (hz l (Nat.le_of_lt_succ hl)) (le_of_eq (by push_cast; ring))
/-- 整理多项式得属于smDep2。 -/
private theorem coeffMemSubmodDep_4 {m : ℕ} {z : WittVector p (psIdl K fun _ : ι => m + 1)}
    (hu : WVD.AnalyticAtH (dep4 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m z)
    (hd : WVD.AnalyticAtH (WVD.mvP14 K fun v : inrE (fun _ : ι => m + 1) => -(dep3 p (m + 1) Finset.univ v : ℤ)) (-1) m z)
    {l : ℕ} (hl : l < m + 1) :
    z.coeff l ∈ smDep2 p (fun _ : ι => m + 1) K 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 := hu l (Nat.le_of_lt_succ hl)
  have h2 := hd l (Nat.le_of_lt_succ hl)
  rw [show (1 : ℤ) * (p : ℤ) ^ l = ((p ^ l : ℕ) : ℤ) by push_cast; ring] at h1
  rw [show (-1 : ℤ) * (p : ℤ) ^ l = -((p ^ l : ℕ) : ℤ) by push_cast; ring] at h2
  have h1Impl := WVD.mvPolyIffPolyCond.1 h1
  have h2' := WVD.mvPolyIff_3.1 h2
  refine depIffSupp2.2 fun a ha => ?_
  have hw : Finsupp.weight (dep3 p (m + 1) Finset.univ) a = p ^ l := le_antisymm (h1Impl a ha) (h2' a ha)
  have h3 := finsuppEqPow (p := p) (dep := fun _ : ι => m + 1) (n := m + 1) (fun _ => le_rfl) Finset.univ a
  simp only [SigDep.univEqOne, hw] at h3
  push_cast at h3
  rw [eq_div_iff (by positivity), pow_succ]
  linear_combination (-1 : ℝ) * h3
/-- 清分母后证明属于smDep。 -/
private theorem addMemSubmodDep_2 {ι' : Type} [Fintype ι'] [DecidableEq ι'] {m : ℕ}
    (z : Pt p ι (psIdl K fun _ : ι' => m + 1)) (c : ℕ)
    (hz : ∀ l, WVD.AnalyticAtH (dep4 p (fun _ : ι' => m + 1) K (m + 1) Finset.univ) (c : ℤ) m (z l))
    {Q : psIdl K fun _ : ι => m + 1} {γ : ℝ} (hQ : Q ∈ smDep p (fun _ : ι => m + 1) K 1 γ) :
    ev K (fun _ : ι => m + 1) z Q ∈ smDep p (fun _ : ι' => m + 1) K 1 (c * γ) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hmem : ev K (fun _ : ι => m + 1) z Q ∈
      (dep4 p (fun _ : ι' => m + 1) K (m + 1) Finset.univ).F ((c : ℤ) * ⌊γ * (p : ℝ) ^ m⌋) := by
    show aeval (fun v : inrE (fun _ : ι => m + 1) => (z v.1.1).coeff v.1.2) Q ∈ _
    refine WVD.MulSubgroups.mvPLeSupp _ SigDep.monotoneDep (fun c' => SigDep.algDep c')
      (fun v : inrE (fun _ : ι => m + 1) => (c : ℤ) * (dep3 p (m + 1) Finset.univ v : ℤ)) _ _ Q
      (fun v _ => ?_) (fun a ha => ?_)
    · have h := hz v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
      have hw : (dep3 p (m + 1) Finset.univ v : ℤ) = (p : ℤ) ^ v.1.2 := by simp [dep3]
      rw [hw]
      exact h
    · have h1 := finsuppEqPow (p := p) (dep := fun _ : ι => m + 1) (n := m + 1) (fun _ => le_rfl) Finset.univ a
      simp only [SigDep.univEqOne] at h1
      have h2 : idlEqP p 1 a ≤ γ := depIffSupp.1 hQ a ha
      have h3 : (Finsupp.weight (dep3 p (m + 1) Finset.univ) a : ℝ) ≤ γ * (p : ℝ) ^ m := by
        have h4 : (Finsupp.weight (dep3 p (m + 1) Finset.univ) a : ℝ) * p ≤ γ * (p : ℝ) ^ m * p := by
          rw [h1, mul_assoc, ← pow_succ]
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
        exact le_of_mul_le_mul_right h4 hp
      have h5 : (Finsupp.weight (dep3 p (m + 1) Finset.univ) a : ℤ) ≤ ⌊γ * (p : ℝ) ^ m⌋ :=
        Int.le_floor.2 (by exact_mod_cast h3)
      have h6Aux : Finsupp.weight (fun v : inrE (fun _ : ι => m + 1) => (c : ℤ) * (dep3 p (m + 1) Finset.univ v : ℤ)) a =
          (c : ℤ) * (Finsupp.weight (dep3 p (m + 1) Finset.univ) a : ℤ) := by
        simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Nat.cast_sum, mul_left_comm]
      rw [h6Aux]
      exact mul_le_mul_of_nonneg_left h5 (by positivity)
  refine pMemSubmodDep_2 hmem ?_
  have hf := Int.floor_le (γ * (p : ℝ) ^ m)
  push_cast
  calc (c : ℝ) * ⌊γ * (p : ℝ) ^ m⌋ * p / (p : ℝ) ^ (m + 1) ≤ c * (γ * (p : ℝ) ^ m) * p / (p : ℝ) ^ (m + 1) := by
        gcongr
    _ = c * γ := by field_simp; ring
end General
section wittVector_127
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K]
/-- 改写后证明和式恒等式。 -/
private theorem wittVectorEq_127 {S : Type} [CommRing S] [Algebra K S] (m N : ℕ) (e : Fin N → ℕ)
    (srMvP2 : Matrix (Fin N) (Fin N) (WittVector p K)) (z : Pt p (Fin (N + 1)) S) (j : Fin N) :
    WittVector.truncate (m + 1)
        (WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : psIdl K (fun _ : Fin (N + 1) => m + 1) →+* S)
          (WittVector.map (ev K (fun _ : Fin N => m + 1) (aevalEqSucc p K m N e) :
              psIdl K (fun _ : Fin N => m + 1) →+* psIdl K (fun _ : Fin (N + 1) => m + 1))
            (wittVectorAevalEq p K m N srMvP2 j))) =
      WittVector.truncate (m + 1) (∑ k, WittVector.map (algebraMap K S) (srMvP2 j k) * (z 0 ^ e k * z k.succ)) := by
  have hu : ∀ k, WittVector.truncate (m + 1)
      (WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : psIdl K (fun _ : Fin (N + 1) => m + 1) →+* S)
        (WittVector.map (ev K (fun _ : Fin N => m + 1) (aevalEqSucc p K m N e) :
            psIdl K (fun _ : Fin N => m + 1) →+* psIdl K (fun _ : Fin (N + 1) => m + 1))
          (aevalId p (fun _ : Fin N => m + 1) K k))) = WittVector.truncate (m + 1) (z 0 ^ e k * z k.succ) := by
    intro k
    rw [wittVectorEq_25 _ (wittVectorEq_48 (m + 1) (aevalEqSucc p K m N e) k)]
    simp only [aevalEqSucc, map_mul, map_pow, wittVectorEq_48]
  have hsum : WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : psIdl K (fun _ : Fin (N + 1) => m + 1) →+* S)
        (WittVector.map (ev K (fun _ : Fin N => m + 1) (aevalEqSucc p K m N e) :
            psIdl K (fun _ : Fin N => m + 1) →+* psIdl K (fun _ : Fin (N + 1) => m + 1))
          (wittVectorAevalEq p K m N srMvP2 j)) =
      ∑ k, WittVector.map (algebraMap K S) (srMvP2 j k) *
        WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : psIdl K (fun _ : Fin (N + 1) => m + 1) →+* S)
          (WittVector.map (ev K (fun _ : Fin N => m + 1) (aevalEqSucc p K m N e) :
              psIdl K (fun _ : Fin N => m + 1) →+* psIdl K (fun _ : Fin (N + 1) => m + 1))
            (aevalId p (fun _ : Fin N => m + 1) K k)) := by
    simp only [wittVectorAevalEq, map_sum, map_mul, wittVectorEq_19, MvPolynomial.algebraMap_eq]
  rw [hsum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_mul, hu k]
variable {p}
/-- 由整数约束推出WVD.AnalyticAtH。 -/
private theorem depGtUniv {m N : ℕ} (r : ℕ) (e : Fin N → ℕ) (he : ∀ k, e k ≤ r)
    (srMvP2 : Matrix (Fin N) (Fin N) (WittVector p K)) (l : Fin N) :
    WVD.AnalyticAtH (dep4 p (fun _ : Fin (N + 1) => m + 1) K (m + 1) Finset.univ) ((r + 1 : ℕ) : ℤ) m
      (Pt.map (ev K (fun _ : Fin N => m + 1) (aevalEqSucc p K m N e) :
          psIdl K (fun _ : Fin N => m + 1) →+* psIdl K (fun _ : Fin (N + 1) => m + 1)) (wittVectorAevalEq p K m N srMvP2) l) := by
  show WVD.AnalyticAtH _ _ m (WittVector.map _ (∑ k, _))
  rw [map_sum]
  refine WVD.AnalyticAtH.mprA fun k _ => ?_
  rw [map_mul, wittVectorEq_19, MvPolynomial.algebraMap_eq]
  refine (WVD.AnalyticAtH.mul (mvPolyWittVector_9 _ (fun c => WVD.mvPMem _ c) m (srMvP2 l k)) ?_).ofeqA (zero_add _)
  refine wittVectorGtAevalEq _ (aevalEqSucc p K m N e) k ?_
  have h := ((depSubfield (p := p) (K := K) m (0 : Fin (N + 1))).pow (e k)).mul (depSubfield (p := p) (K := K) m k.succ)
  refine (h.mono SigDep.monotoneDep ?_)
  have := he k
  push_cast
  omega
end wittVector_127
section H1
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]
/-- 改写后证明属于smDep。 -/
theorem addMemSubmodDep {K : Type} [Field K] (m : ℕ) (e : Fin N → ℕ) (he : ∀ k, e k ≤ kappa5 N t)
    (srMvP2 : Matrix (Fin N) (Fin N) (WittVector p K)) {Q : psIdl K fun _ : Fin N => m + 1} {γ : ℝ}
    (hQ : Q ∈ smDep p (fun _ : Fin N => m + 1) K 1 γ) :
    ev K (fun _ : Fin N => m + 1) (aevalEqSucc p K m N e) (ev K (fun _ : Fin N => m + 1) (wittVectorAevalEq p K m N srMvP2) Q) ∈
      smDep p (fun _ : Fin (N + 1) => m + 1) K 1 ((kappa5 N t + 1) * γ) := by
  rw [sfE (ev K (fun _ : Fin N => m + 1) (aevalEqSucc p K m N e)) (wittVectorAevalEq p K m N srMvP2) Q]
  have h := addMemSubmodDep_2 _ (kappa5 N t + 1) (depGtUniv (kappa5 N t) e he srMvP2) hQ
  push_cast at h
  exact h
/-- 改写后证明IsUnit。 -/
private theorem isUnitDet_12 (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (hdetAux : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (f : Fin q) :
    IsUnit ((B f).map (σ i)).det := by
  have h : ((B f).map (σ i)).det = σ i (B f).det := ((σ i).map_det (B f)).symm
  rw [h]
  exact WittVector.isUnit_of_coeff_zero_ne_zero _ (hdetAux i f)
/-- 改写后证明系数非零。 -/
theorem detNeZero_9 (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (hdetAux : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (f : Fin q) :
    (matrixWittVector p N q d σ B i f).det.coeff 0 ≠ 0 := by
  intro h0
  have h := congrArg (fun x : WittVector p (ResGeo.PFC p) => x.coeff 0)
    (Matrix.det_nonsing_inv_mul_det _ (isUnitDet_12 p N q d σ B hdetAux i f))
  simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] at h
  unfold matrixWittVector at h0
  rw [h0, zero_mul] at h
  exact zero_ne_one h
/-- 化简后证明WVD.AnalyticAtH。 -/
private theorem depGtSubfield (M : ℤ) (i : Fin d) (g : InrCarrier_2 N q (kappa5 N t))
    (a : Fin (N - 1) → WittVector p (ResGeo.PFC p)) (k : Fin (N + 1)) :
    WVD.AnalyticAtH (dep4 p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (kappa10 N q t + 1)
      Finset.univ) 1 (kappa10 N q t) (subfieldAux_43 p N q d t M i g a k) := by
  refine Fin.cases ?_ (fun k => ?_) k
  · simp only [subfieldAux_43, Fin.cases_zero]
    exact depSubfield _ _
  · simp only [subfieldAux_43, Fin.cases_succ]
    exact wittVectorDep _ (fun c => WVD.mvPMem _ c) _ _ fun b => depSubfield _ _
/-- 由depGtSubfield推出属于smDep。 -/
theorem coeffMemSubmodDep_9 (M : ℤ) (i : Fin d) (g : InrCarrier_2 N q (kappa5 N t))
    (a : Fin (N - 1) → WittVector p (ResGeo.PFC p)) (k : Fin (N + 1)) {l : ℕ} (hl : l < kappa10 N q t + 1) :
    (subfieldAux_43 p N q d t M i g a k).coeff l ∈ smDep p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
      (ResGeo.PFC p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (kappa10 N q t + 1)) := by
  have h := coeffMemSubmodDep_5 (c := 1) (depGtSubfield p N q d t M i g a k) hl
  rwa [Nat.cast_one, one_mul] at h
/-- 由wittVectorDep推出属于smDep。 -/
theorem subfieldMemSubmodDep_6 (i : Fin d) (a : Fin (N - 1) → WittVector p (ResGeo.PFC p)) (j : Fin N) {l : ℕ}
    (hl : l < kappa10 N q t + 1) :
    (subfieldAux_14 p N q d t (kappa10 N q t + 1) i a j).coeff l ∈
      smDep p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (kappa10 N q t + 1)) := by
  have h := coeffMemSubmodDep_5 (c := 1)
    (wittVectorDep _ (fun c => WVD.mvPMem _ c) a _ fun b => depSubfield (p := p) (K := ResGeo.PFC p) (ι := InrCarrierCarrier N q d (kappa5 N t) × Fin d) _ (InrCarrierCarrier.y b j, i)) hl
  rwa [Nat.cast_one, one_mul] at h
/-- 由wittVectorDep推出属于smDep2。 -/
theorem coeffMemSubmodDep_8 (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : InrCarrier_2 N q (kappa5 N t))
    (a : Fin (N - 1) → WittVector p (ResGeo.PFC p)) (j : Fin N) {l : ℕ} (hl : l < kappa10 N q t + 1) :
    (subfieldAux_44 p N q d t σ B M i g a j).coeff l ∈
      smDep2 p (fun _ : InrCarrierCarrier_2 N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (kappa10 N q t + 1)) :=
  coeffMemSubmodDep_4
    (wittVectorDep _ (fun c => WVD.mvPMem _ c) _ _ fun k =>
      wittVectorDep _ (fun c => WVD.mvPMem _ c) a _ fun b => depSubfield (p := p) (K := ResGeo.PFC p) (ι := InrCarrierCarrier_2 N q d (kappa5 N t) × Fin d) _ _)
    (wittVectorDep _ (fun c => WVD.mvPMem _ c) _ _ fun k =>
      wittVectorDep _ (fun c => WVD.mvPMem _ c) a _ fun b => subfieldGtDep (p := p) (K := ResGeo.PFC p) (ι := InrCarrierCarrier_2 N q d (kappa5 N t) × Fin d) _ _) hl
/-- 整理多项式得属于smDep。 -/
theorem coeffMemSubmodDep_6 (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : InrCarrier_2 N q (kappa5 N t))
    (a : Fin (N - 1) → WittVector p (ResGeo.PFC p)) (j : Fin N) {l : ℕ} (hl : l < kappa10 N q t + 1) :
    (subfieldAux_38 p N q d t σ B M i g a j).coeff l ∈
      smDep p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) 1
        ((kappa5 N t + 1) * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (kappa10 N q t + 1))) := by
  have hX : X (⟨(j, l), hl⟩ : inrE fun _ : Fin N => kappa10 N q t + 1) ∈
      smDep p (fun _ : Fin N => kappa10 N q t + 1) (ResGeo.PFC p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (kappa10 N q t + 1)) := by
    have h := WVD.mvPMem2 (R := ResGeo.PFC p)
      (fun v : inrE (fun _ : Fin N => kappa10 N q t + 1) => (dep3 p (kappa10 N q t + 1) Finset.univ v : ℤ)) ⟨(j, l), hl⟩
    have hw : (dep3 (dep := fun _ : Fin N => kappa10 N q t + 1) p (kappa10 N q t + 1) Finset.univ ⟨(j, l), hl⟩ : ℤ) =
        (p : ℤ) ^ l := by
      simp [dep3]
    rw [hw] at h
    exact pMemSubmodDep_2 (x := (p : ℤ) ^ l) h (le_of_eq (by push_cast; ring))
  have h1 := addMemSubmodDep p N t (kappa10 N q t) (fun k => (g.2 k : ℕ)) (fun k => Nat.lt_succ_iff.mp (g.2 k).2)
    (matrixWittVector p N q d σ B i g.1) hX
  have h2 := addMemSubmodDep_2 _ 1 (depGtSubfield p N q d t M i g a) h1
  rw [Nat.cast_one, one_mul] at h2
  have he : (subfieldAux_38 p N q d t σ B M i g a j).coeff l =
      ev (ResGeo.PFC p) (fun _ : Fin (N + 1) => kappa10 N q t + 1) (subfieldAux_43 p N q d t M i g a)
        (ev (ResGeo.PFC p) (fun _ : Fin N => kappa10 N q t + 1)
          (aevalEqSucc p (ResGeo.PFC p) (kappa10 N q t) N fun k => (g.2 k : ℕ))
          (ev (ResGeo.PFC p) (fun _ : Fin N => kappa10 N q t + 1)
            (wittVectorAevalEq p (ResGeo.PFC p) (kappa10 N q t) N (matrixWittVector p N q d σ B i g.1)) (X ⟨(j, l), hl⟩))) := by
    have hx : ev (ResGeo.PFC p) (fun _ : Fin N => kappa10 N q t + 1)
        (wittVectorAevalEq p (ResGeo.PFC p) (kappa10 N q t) N (matrixWittVector p N q d σ B i g.1)) (X ⟨(j, l), hl⟩) =
        (wittVectorAevalEq p (ResGeo.PFC p) (kappa10 N q t) N (matrixWittVector p N q d σ B i g.1) j).coeff l := depEqCoeff _ _
    rw [hx]
    simp only [subfieldAux_38, Pt.map, WittVector.map_coeff]
    rfl
  rw [he]
  exact h2
/-- 整理多项式得和式恒等式。 -/
private theorem sumEqMatrixDim {A : Type} [CommRing A] {N n : ℕ} (c : Fin N → A) (β : Fin N → Fin N → A)
    (iffIdealMemSpanSingleton matrixDim u : A) (e : Fin N → ℕ) (a : Fin n → A) (y : Fin n → Fin N → A) (y' : Fin N → Fin n → A) (j : Fin N)
    (hm : iffIdealMemSpanSingleton * matrixDim = 1) (hSumEq_3 : ∀ l, ∑ k, c k * β k l = if j = l then 1 else 0) :
    ∑ b, a b * y b j = ∑ k, c k * (u ^ e k * ∑ b, iffIdealMemSpanSingleton * a b * y' k b) +
      ∑ k, c k * iffIdealMemSpanSingleton * ∑ b, a b * (matrixDim * ∑ l, β k l * y b l - u ^ e k * y' k b) := by
  have h1 : ∀ k, c k * (u ^ e k * ∑ b, iffIdealMemSpanSingleton * a b * y' k b) +
      c k * iffIdealMemSpanSingleton * ∑ b, a b * (matrixDim * ∑ l, β k l * y b l - u ^ e k * y' k b) =
      ∑ b, a b * ∑ l, c k * β k l * y b l := by
    intro k
    have h2 : ∀ b, c k * (u ^ e k * (iffIdealMemSpanSingleton * a b * y' k b)) +
        c k * iffIdealMemSpanSingleton * (a b * (matrixDim * ∑ l, β k l * y b l - u ^ e k * y' k b)) = a b * ∑ l, c k * β k l * y b l := by
      intro b
      have hs : ∑ l, c k * β k l * y b l = c k * ∑ l, β k l * y b l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hs]
      linear_combination (c k * a b * ∑ l, β k l * y b l) * hm
    have e1 : c k * (u ^ e k * ∑ b, iffIdealMemSpanSingleton * a b * y' k b) = ∑ b, c k * (u ^ e k * (iffIdealMemSpanSingleton * a b * y' k b)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    have e2 : c k * iffIdealMemSpanSingleton * ∑ b, a b * (matrixDim * ∑ l, β k l * y b l - u ^ e k * y' k b) =
        ∑ b, c k * iffIdealMemSpanSingleton * (a b * (matrixDim * ∑ l, β k l * y b l - u ^ e k * y' k b)) := by
      rw [Finset.mul_sum]
    rw [e1, e2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => h2 b
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  have h3 : ∀ l, ∑ k, c k * β k l * y b l = (if j = l then 1 else 0) * y b l := by
    intro l
    rw [← Finset.sum_mul, hSumEq_3 l]
  simp only [h3, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
/-- 化简后证明和式恒等式。 -/
private theorem subfieldEqWittVector_3 (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finIdx15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (g : InrCarrier_2 N q (kappa5 N t)) (k : Fin N) (b : Fin (N - 1)) :
    subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1) (inrInl_24 N q d t g k b, i) =
      (M : WittVector p (psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)) ^ kappa5 N t *
          ∑ l, WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p)
              fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (σ i (B g.1 k l)) *
            aevalId p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (InrCarrierCarrier.y b l, i) -
        aevalId p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (InrCarrierCarrier.u g, i) ^ (g.2 k : ℕ) *
          aevalId p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (InrCarrierCarrier.y' g k b, i) := by
  simp only [subfieldAux_9, mvPolyAux_40, mvPolyAux_65, inrInl_24, mvPolyAux_111, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
    eval₂_sum, RingHom.comp_apply]
  simp only [map_intCast]
/-- 改写后证明和式恒等式。 -/
private theorem wittVectorEq_115 (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : InrCarrier_2 N q (kappa5 N t))
    (a : Fin (N - 1) → WittVector p (ResGeo.PFC p)) (j : Fin N) :
    WittVector.truncate (kappa10 N q t + 1) (subfieldAux_38 p N q d t σ B M i g a j) =
      WittVector.truncate (kappa10 N q t + 1) (∑ k, WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (matrixWittVector p N q d σ B i g.1 j k) *
        (aevalId p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (InrCarrierCarrier.u g, i) ^ (g.2 k : ℕ) *
          ∑ b, WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (wittVectorSubfield_6 p N t M) * WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (a b) * aevalId p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (InrCarrierCarrier.y' g k b, i))) := by
  have h := wittVectorEq_127 p (kappa10 N q t) N (fun k => (g.2 k : ℕ)) (matrixWittVector p N q d σ B i g.1)
    (subfieldAux_43 p N q d t M i g a) j
  have e1 : subfieldAux_38 p N q d t σ B M i g a j =
      WittVector.map (ev (ResGeo.PFC p) (fun _ : Fin (N + 1) => kappa10 N q t + 1) (subfieldAux_43 p N q d t M i g a) :
          psIdl (ResGeo.PFC p) (fun _ : Fin (N + 1) => kappa10 N q t + 1) →+* psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
        (WittVector.map (ev (ResGeo.PFC p) (fun _ : Fin N => kappa10 N q t + 1)
            (aevalEqSucc p (ResGeo.PFC p) (kappa10 N q t) N fun k => (g.2 k : ℕ)) :
            psIdl (ResGeo.PFC p) (fun _ : Fin N => kappa10 N q t + 1) →+* psIdl (ResGeo.PFC p) (fun _ : Fin (N + 1) => kappa10 N q t + 1))
          (wittVectorAevalEq p (ResGeo.PFC p) (kappa10 N q t) N (matrixWittVector p N q d σ B i g.1) j)) := by
    simp only [subfieldAux_38, Pt.map, AlgHom.toRingHom_eq_coe]
  have e2 : ∑ k, WittVector.map (algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)) (matrixWittVector p N q d σ B i g.1 j k) *
      (subfieldAux_43 p N q d t M i g a 0 ^ (g.2 k : ℕ) * subfieldAux_43 p N q d t M i g a k.succ) = ∑ k, WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (matrixWittVector p N q d σ B i g.1 j k) *
        (aevalId p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (InrCarrierCarrier.u g, i) ^ (g.2 k : ℕ) *
          ∑ b, WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (wittVectorSubfield_6 p N t M) * WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (a b) * aevalId p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (InrCarrierCarrier.y' g k b, i)) := by
    simp only [subfieldAux_43, Fin.cases_zero, Fin.cases_succ, MvPolynomial.algebraMap_eq, map_mul]
  rw [e1, h, e2]
/-- 改写后证明和式恒等式。 -/
private theorem wittVectorEq_118 (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finIdx15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (g : InrCarrier_2 N q (kappa5 N t)) (a : Fin (N - 1) → WittVector p (ResGeo.PFC p)) (j : Fin N) :
    WittVector.truncate (kappa10 N q t + 1) (subfieldAux_45 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ i g a j) =
      WittVector.truncate (kappa10 N q t + 1) (∑ k, WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (matrixWittVector p N q d σ B i g.1 j k) * WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (wittVectorSubfield_6 p N t M) *
        ∑ b, WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (a b) * ((M : WittVector p (psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)) ^ kappa5 N t *
          ∑ l, WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (σ i (B g.1 k l)) * aevalId p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (InrCarrierCarrier.y b l, i) -
            aevalId p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (InrCarrierCarrier.u g, i) ^ (g.2 k : ℕ) * aevalId p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (InrCarrierCarrier.y' g k b, i))) := by
  have hWittVec2 : WittVector.truncate (kappa10 N q t + 1) (subfieldAux_45 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ i g a j) =
      WittVector.truncate (kappa10 N q t + 1)
        (∑ k, WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (matrixWittVector p N q d σ B i g.1 j k * wittVectorSubfield_6 p N t M) *
          ∑ b, WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (a b) * subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1) (inrInl_24 N q d t g k b, i)) := by
    simp only [subfieldAux_45, subfieldAux_44, Pt.map, AlgHom.toRingHom_eq_coe, map_sum, map_mul, wittVectorEq_19,
      MvPolynomial.algebraMap_eq, wittVectorEq_48]
  have e3A : (∑ k, WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (matrixWittVector p N q d σ B i g.1 j k * wittVectorSubfield_6 p N t M) *
      ∑ b, WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (a b) * subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1) (inrInl_24 N q d t g k b, i)) = ∑ k, WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (matrixWittVector p N q d σ B i g.1 j k) * WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (wittVectorSubfield_6 p N t M) *
        ∑ b, WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (a b) * ((M : WittVector p (psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)) ^ kappa5 N t *
          ∑ l, WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (σ i (B g.1 k l)) * aevalId p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (InrCarrierCarrier.y b l, i) -
            aevalId p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (InrCarrierCarrier.u g, i) ^ (g.2 k : ℕ) * aevalId p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (InrCarrierCarrier.y' g k b, i)) := by
    simp only [map_mul, subfieldEqWittVector_3]
  rw [hWittVec2, e3A]
/-- 改写后证明和式恒等式。 -/
theorem wittVectorEq_44 (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finIdx15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N)
    (hM : ¬ (p : ℤ) ∣ M) (hdetAux : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (g : InrCarrier_2 N q (kappa5 N t))
    (a : Fin (N - 1) → WittVector p (ResGeo.PFC p)) (j : Fin N) :
    WittVector.truncate (kappa10 N q t + 1) (subfieldAux_14 p N q d t (kappa10 N q t + 1) i a j) =
      WittVector.truncate (kappa10 N q t + 1)
        ((subfieldAux_38 p N q d t σ B M i g a + subfieldAux_45 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ i g a) j) := by
  have hM0Aux : (M : WittVector p (ResGeo.PFC p)).coeff 0 ≠ 0 := by
    have h : (M : WittVector p (ResGeo.PFC p)).coeff 0 = (M : ResGeo.PFC p) :=
      map_intCast (WittVector.constantCoeff (p := p) (R := ResGeo.PFC p)) M
    rw [h]
    exact fun h0 => hM ((CharP.intCast_eq_zero_iff (ResGeo.PFC p) p M).1 h0)
  have hm : WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (wittVectorSubfield_6 p N t M) * (M : WittVector p (psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)) ^ kappa5 N t = 1 := by
    have h1 : wittVectorSubfield_6 p N t M * (M : WittVector p (ResGeo.PFC p)) ^ kappa5 N t = 1 :=
      Ring.inverse_mul_cancel _ ((WittVector.isUnit_of_coeff_zero_ne_zero _ hM0Aux).pow _)
    have h2 := congrArg (WittVector.map (p := p) (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)) h1
    rwa [map_mul, map_pow, map_intCast, map_one] at h2
  have hSumEq_3 : ∀ l, ∑ k, WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (matrixWittVector p N q d σ B i g.1 j k) * WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (σ i (B g.1 k l)) = if j = l then 1 else 0 := by
    intro l
    have hinv : matrixWittVector p N q d σ B i g.1 * (B g.1).map (σ i) = 1 :=
      Matrix.nonsing_inv_mul _ (isUnitDet_12 p N q d σ B hdetAux i g.1)
    have h := congrArg (fun A => WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (A j l)) hinv
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, map_sum, map_mul] at h
    rw [h]
    split_ifs <;> simp
  have key : subfieldAux_14 p N q d t (kappa10 N q t + 1) i a j = (∑ k, WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (matrixWittVector p N q d σ B i g.1 j k) *
        (aevalId p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (InrCarrierCarrier.u g, i) ^ (g.2 k : ℕ) *
          ∑ b, WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (wittVectorSubfield_6 p N t M) * WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (a b) * aevalId p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (InrCarrierCarrier.y' g k b, i))) + (∑ k, WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (matrixWittVector p N q d σ B i g.1 j k) * WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (wittVectorSubfield_6 p N t M) *
        ∑ b, WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (a b) * ((M : WittVector p (psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)) ^ kappa5 N t *
          ∑ l, WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (σ i (B g.1 k l)) * aevalId p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (InrCarrierCarrier.y b l, i) -
            aevalId p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (InrCarrierCarrier.u g, i) ^ (g.2 k : ℕ) * aevalId p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (InrCarrierCarrier.y' g k b, i))) := by
    simp only [subfieldAux_14]
    exact sumEqMatrixDim (fun k => WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (matrixWittVector p N q d σ B i g.1 j k)) (fun k l => WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (σ i (B g.1 k l)))
      (WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (wittVectorSubfield_6 p N t M)) ((M : WittVector p (psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)) ^ kappa5 N t) (aevalId p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (InrCarrierCarrier.u g, i)) (fun k => (g.2 k : ℕ))
      (fun b => WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (a b)) (fun b l => aevalId p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (InrCarrierCarrier.y b l, i)) (fun k b => aevalId p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (InrCarrierCarrier.y' g k b, i)) j hm hSumEq_3
  rw [key, Pi.add_apply, map_add, map_add, wittVectorEq_115, wittVectorEq_118]
/-- 化简后证明和式恒等式。 -/
private theorem wittVectorEq_56 {K : Type} [Field K] {ι ι' κ : Type} [Fintype κ] (dep : ι → ℕ) (natural37 : ι' → ℕ)
    (z : Pt p ι (psIdl K natural37)) (c : κ → WittVector p K) (w : κ → WittVector p (psIdl K dep)) :
    WittVector.map (ev K dep z : psIdl K dep →+* psIdl K natural37) (∑ b, WittVector.map (C : K →+* psIdl K dep) (c b) * w b) =
      ∑ b, WittVector.map (C : K →+* psIdl K natural37) (c b) * WittVector.map (ev K dep z : psIdl K dep →+* psIdl K natural37) (w b) := by
  simp only [map_sum, map_mul, wittVectorEq_19, MvPolynomial.algebraMap_eq]
/-- 由整数约束推出WVD.AnalyticAtH。 -/
private theorem depGtSubfield_2 (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finIdx15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (g : InrCarrier_2 N q (kappa5 N t)) (k : Fin N) (b : Fin (N - 1)) :
    WVD.AnalyticAtH (dep4 p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (kappa10 N q t + 1)
      Finset.univ) ((kappa5 N t + 1 : ℕ) : ℤ) (kappa10 N q t)
      (subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1) (inrInl_24 N q d t g k b, i)) := by
  rw [subfieldEqWittVector_3, sub_eq_add_neg]
  have hM' : WVD.AnalyticAtH (dep4 p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p)
      (kappa10 N q t + 1) Finset.univ) 0 (kappa10 N q t)
      (M : WittVector p (psIdl (ResGeo.PFC p) fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)) := by
    rw [← map_intCast (WittVector.map (p := p) (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p)
      fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)) M]
    exact mvPolyWittVector_9 _ (fun c => WVD.mvPMem _ c) _ _
  have h1 := (hM'.pow (kappa5 N t)).mul (wittVectorDep _ (fun c => WVD.mvPMem _ c)
    (fun l => σ i (B g.1 k l)) _ fun l => depSubfield (p := p) (K := ResGeo.PFC p) (ι := InrCarrierCarrier N q d (kappa5 N t) × Fin d) (kappa10 N q t) (InrCarrierCarrier.y b l, i))
  have h2 := ((depSubfield (p := p) (K := ResGeo.PFC p) (ι := InrCarrierCarrier N q d (kappa5 N t) × Fin d) (kappa10 N q t) (InrCarrierCarrier.u g, i)).pow (g.2 k : ℕ)).mul
    (depSubfield (p := p) (K := ResGeo.PFC p) (ι := InrCarrierCarrier N q d (kappa5 N t) × Fin d) (kappa10 N q t) (InrCarrierCarrier.y' g k b, i))
  have hg : (g.2 k : ℕ) ≤ kappa5 N t := Nat.lt_succ_iff.mp (g.2 k).2
  refine (h1.mono SigDep.monotoneDep ?_).add (h2.mono SigDep.monotoneDep ?_).exAlgClos
  · push_cast
    omega
  · push_cast
    omega
/-- 化简后证明属于smDep。 -/
theorem coeffMemSubmodDep_7 (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finIdx15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (g : InrCarrier_2 N q (kappa5 N t)) (a : Fin (N - 1) → WittVector p (ResGeo.PFC p)) (j : Fin N) {l : ℕ}
    (hl : l < kappa10 N q t + 1) :
    (subfieldAux_45 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ i g a j).coeff l ∈
      smDep p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) 1
        ((kappa5 N t + 1) * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (kappa10 N q t + 1))) := by
  have hz : WVD.AnalyticAtH (dep4 p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p)
      (kappa10 N q t + 1) Finset.univ) ((kappa5 N t + 1 : ℕ) : ℤ) (kappa10 N q t)
      (subfieldAux_45 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ i g a j) := by
    simp only [subfieldAux_45, subfieldAux_44, Pt.map, AlgHom.toRingHom_eq_coe, wittVectorEq_56]
    exact wittVectorDep _ (fun c => WVD.mvPMem _ c) _ _ fun k =>
      wittVectorDep _ (fun c => WVD.mvPMem _ c) a _ fun b =>
        wittVectorGtAevalEq _ _ _ (depGtSubfield_2 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ i g k b)
  have h := coeffMemSubmodDep_5 hz hl
  push_cast at h
  exact h
end H1
end Arithmetic.Roth.Subspace
end
end

/- P.M56166 -/
/- 通过多项式的构造和消失阶估计得到子空间界。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open APF APF.PPM.WCP MvPolynomial Arithmetic
section chartA
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K]
/-- 分情形证明所需的Q'存在。 -/
private theorem qEqSuccPos (m N G : ℕ) {s γ : ℝ} (hG : (G : ℝ) ≤ s)
    {Q : psIdl K fun _ : Fin (N + 1) => m + 1} (hQ : Q ∈ submodAux_130 p K m N s) (hγ : Q ∈ smDep p _ K 1 γ) :
    ∃ Q' : psIdl K fun _ : Fin (N + 1) => m + 1,
      Q = X ⟨(0, 0), Nat.succ_pos m⟩ ^ (p ^ m * G) * Q' ∧ Q' ∈ smDep p _ K 1 (γ - G) := by
  classical
  set v₀ : inrE fun _ : Fin (N + 1) => m + 1 := ⟨(0, 0), Nat.succ_pos m⟩
  set s₀ : ProjH fun _ : Fin (N + 1) => m + 1 := Finsupp.single v₀ (p ^ m * G)
  have hpmAux : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  have hle : ∀ a ∈ Q.support, s₀ ≤ a := by
    intro a ha
    have h1 : s ≤ (a v₀ : ℝ) / (p : ℝ) ^ m := ((mem_restrictSupport_iff K).1 hQ) ha
    intro v
    by_cases hvAux : v = v₀
    · subst hvAux
      simp only [s₀, Finsupp.single_eq_same]
      have h2 : ((p ^ m * G : ℕ) : ℝ) ≤ a v₀ := by
        push_cast
        rw [le_div_iff₀ hpmAux] at h1
        nlinarith
      exact_mod_cast h2
    · simp only [s₀]
      rw [Finsupp.single_apply, if_neg (fun h => hvAux h.symm)]
      exact Nat.zero_le _
  have starRingEndAux_7 : idlEqP p 1 s₀ = G := by
    simp only [s₀, idlEqP, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul, natBd]
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    push_cast
    field_simp
    ring
  refine ⟨∑ a ∈ Q.support, monomial (a - s₀) (Q.coeff a), ?_, ?_⟩
  · rw [X_pow_eq_monomial, Finset.mul_sum]
    conv_lhs => rw [Q.as_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [monomial_mul, one_mul, add_tsub_cancel_of_le (hle a ha)]
  · rw [depIffSupp]
    intro b hb
    obtain ⟨a, ha, hba⟩ : ∃ a ∈ Q.support, b = a - s₀ := by
      have := Finset.mem_of_subset (support_sum) hb
      simp only [Finset.mem_biUnion] at this
      obtain ⟨a, ha, hb'⟩ := this
      exact ⟨a, ha, Finset.mem_singleton.1 (support_monomial_subset hb')⟩
    have hsum : a = b + s₀ := by rw [hba, tsub_add_cancel_of_le (hle a ha)]
    have := (depIffSupp.1 hγ) a ha
    rw [hsum, mLeAdd, starRingEndAux_7] at this
    linarith
end chartA
section sub
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
/-- 由hQ推出smDep的上界。 -/
private theorem submodDepBound {a b : ℝ} (h : a ≤ b) : smDep p dep K 1 a ≤ smDep p dep K 1 b :=
  fun _ hQ => depIffSupp.2 fun c hc => (depIffSupp.1 hQ c hc).trans h
/-- 由2推出乘积的上界。 -/
private theorem submodDepBound_10 (a b : ℝ) : smDep p dep K 1 a * smDep p dep K 1 b ≤ smDep p dep K 1 (a + b) :=
  Submodule.mul_le.2 fun _ hx _ hy => mulDep hx hy
/-- 由sup_le_sup推出并的上界。 -/
private theorem submodBound_38 (v : psIdl K dep) (J : Submodule K (psIdl K dep)) {D D' : ℝ} (h : D ≤ D') :
    Submodule.span K {v} * smDep p dep K 1 D ⊔ J * smDep p dep K 1 D ≤
      Submodule.span K {v} * smDep p dep K 1 D' ⊔ J * smDep p dep K 1 D' :=
  sup_le_sup (mul_le_mul' le_rfl (submodDepBound p h)) (mul_le_mul' le_rfl (submodDepBound p h))
/-- 改写后证明和式恒等式。 -/
private theorem grpOverEqElimInr_2 (m : ℕ) (l : ι) :
    grpOver p (fun _ : ι => m + 1) K (X l) = X (elimInr_16 m l) ^ p ^ m := by
  rw [grpOver, aeval_X, Nat.add_sub_cancel]
  congr 1
/-- 改写后证明属于smDep。 -/
private theorem depMembership_4 (m : ℕ) (l : ι) : grpOver p (fun _ : ι => m + 1) K (X l) ∈ smDep p _ K 1 1 := by
  rw [grpOverEqElimInr_2, X_pow_eq_monomial, depIffSupp]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finsuppEqOne]
end sub
section num
/-- 由多项式不等式推出乘积的上界。 -/
private theorem addBound_365 (N q d t : ℕ) :
    (kappa5 N t + 1) * (kappa14 N q d t + 1) + (kappa20 N q t + 1) * kappa12 N q d t * (1 + kappa20 N q t * kappa15 N q t) +
      kappa12 N q d t ≤ arithmeticRoth_15 N q d t := by
  unfold arithmeticRoth_15
  have hr : kappa5 N t + 1 ≤ kappa12 N q d t := by
    unfold kappa12
    nlinarith [Nat.zero_le ((4 * kappa10 N q t) * (kappa10 N q t + 1) * (kappa5 N t + 1)), Nat.zero_le (kappa10 N q t)]
  set T := kappa12 N q d t
  set morSubalgebraEndGt := kappa14 N q d t
  set valLtIsAlg := kappa15 N q t
  set x := kappa20 N q t
  set e := kappa13 N q d t
  set B := T * (e + 1) + morSubalgebraEndGt + valLtIsAlg + x + 4 with hB
  have hTB : T ≤ B := by nlinarith [Nat.zero_le (T * e)]
  have hxB : x + 1 ≤ B := by omega
  have hgB : valLtIsAlg + 1 ≤ B := by omega
  have hdB : morSubalgebraEndGt + x + 3 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have frameAux_3 : B ≤ B ^ 3 := by nlinarith [Nat.one_le_pow 2 B hB1]
  have h1 : (kappa5 N t + 1) * (morSubalgebraEndGt + 1) ≤ B ^ 3 * (morSubalgebraEndGt + 1) :=
    Nat.mul_le_mul_right _ ((hr.trans hTB).trans frameAux_3)
  have h2 : (x + 1) * T * (1 + x * valLtIsAlg) ≤ B ^ 3 * (x + 1) := by
    have e1 : 1 + x * valLtIsAlg ≤ (x + 1) * (valLtIsAlg + 1) := by nlinarith
    have e2 : T * ((x + 1) * (valLtIsAlg + 1)) ≤ B * (B * B) := Nat.mul_le_mul hTB (Nat.mul_le_mul hxB hgB)
    calc (x + 1) * T * (1 + x * valLtIsAlg) ≤ (x + 1) * (T * ((x + 1) * (valLtIsAlg + 1))) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e1)
      _ ≤ (x + 1) * (B * (B * B)) := Nat.mul_le_mul_left _ e2
      _ = B ^ 3 * (x + 1) := by ring
  have h3 : T ≤ B ^ 3 := hTB.trans frameAux_3
  calc (kappa5 N t + 1) * (morSubalgebraEndGt + 1) + (x + 1) * T * (1 + x * valLtIsAlg) + T
      ≤ B ^ 3 * (morSubalgebraEndGt + 1) + B ^ 3 * (x + 1) + B ^ 3 := Nat.add_le_add (Nat.add_le_add h1 h2) h3
    _ = B ^ 3 * (morSubalgebraEndGt + x + 3) := by ring
    _ ≤ B ^ 3 * B := Nat.mul_le_mul_left _ hdB
    _ = B ^ 4 := by ring
/-- 由整数约束推出kappa14的上界。 -/
private theorem unfoldLeTransLe_2 (N q d t u : ℕ) : kappa14 N q d t ≤ kappa22 N q d t u := by
  unfold kappa22
  refine le_trans ?_ (Nat.le_self_pow (by norm_num) _)
  omega
/-- 由整数约束推出kappa22至少为一。 -/
private theorem oneLeKappaWitness (N q d t u : ℕ) : 1 ≤ kappa22 N q d t u := by
  unfold kappa22
  exact Nat.one_le_pow _ _ (by omega)
/-- 整理多项式得arithmeticRoth_7的上界。 -/
private theorem unfoldSumLeSumLe (N q t : ℕ) (g : InrCarrier_2 N q (kappa5 N t)) : arithmeticRoth_7 N q t g ≤ kappa15 N q t := by
  unfold arithmeticRoth_7 kappa15
  have h : (∑ i, (g.2 i : ℕ)) ≤ N * kappa5 N t := by
    calc (∑ i, (g.2 i : ℕ)) ≤ ∑ _i : Fin N, kappa5 N t :=
          Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.1 (g.2 i).isLt
      _ = N * kappa5 N t := by simp
  calc kappa9 N q t * ((∑ i, (g.2 i : ℕ)) - 1) - kappa8 N q ≤ kappa9 N q t * ((∑ i, (g.2 i : ℕ)) - 1) := Nat.sub_le _ _
    _ ≤ kappa9 N q t * (N * kappa5 N t) := Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) h)
    _ = kappa9 N q t * N * kappa5 N t := by ring
end num
section rel
variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (finIdx15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
/-- 化简后证明属于sm15。 -/
private theorem grpOverMemSubmod_7 :
    grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.exMatTr, i)) -
            grpOver p _ (ResGeo.PFC p) (X (InrCarrierCarrier.maxLeRange, i)) *
              ∏ g : InrCarrier_2 N q (kappa5 N t), grpOver p _ (ResGeo.PFC p) (X (InrCarrierCarrier.u g, i)) ^ arithmeticRoth_7 N q t g ∈
      sm15 p (ResGeo.PFC p) (kappa10 N q t + 1) (kappa22 N q d t u)
        (subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)) := by
  have h := elimInrHsupp N q d t u p R σ B finIdx15 M M₀ jjImpl j₁ j₂ (.inr (.inr (.inl 1))) i (oneLeKappaWitness N q d t u)
  convert h using 1
  simp [mvPolyAux_40, mvPolyAux_65, map_sub, map_mul, map_prod, map_pow]
/-- 化简后证明属于sm15。 -/
private theorem grpOverMemSubmod_9 :
    (∑ g : InrCarrier_2 N q (kappa5 N t), grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p)
        (X (InrCarrierCarrier.A g, i)) * ∏ g' ∈ Finset.univ.erase g, grpOver p _ (ResGeo.PFC p) (X (InrCarrierCarrier.u g', i)) ^ arithmeticRoth_7 N q t g') -
        C ((M : ResGeo.PFC p) ^ kappa15 N q t) ∈
      sm15 p (ResGeo.PFC p) (kappa10 N q t + 1) (kappa22 N q d t u)
        (subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)) := by
  have h := elimInrHsupp N q d t u p R σ B finIdx15 M M₀ jjImpl j₁ j₂ (.inr (.inr (.inr (.inr 0)))) i
    (oneLeKappaWitness N q d t u)
  convert h using 1
  simp [mvPolyAux_40, mvPolyAux_65, mvPolyAux_131, map_sub, map_mul, map_prod, map_pow, map_sum]
end rel
section phi
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
/-- 由多项式不等式推出属于Submodule.span。 -/
private theorem powMemSubmod_7 (J : Submodule K (psIdl K dep)) {φ' ψ' V : psIdl K dep} {S D : ℝ} (T : ℕ) (hS : 0 ≤ S)
    (hD : 0 ≤ D) (hφ : φ' ∈ smDep p dep K 1 1) (hψ : ψ' ∈ smDep p dep K 1 1) (hV : V ∈ smDep p dep K 1 S)
    (hrel : φ' - ψ' * V ∈ J) {Z : psIdl K dep}
    (hZImpl : Z ∈ Submodule.span K {V ^ T} * smDep p dep K 1 D ⊔ J * smDep p dep K 1 D) :
    ψ' ^ T * Z ∈ Submodule.span K {φ' ^ T} * smDep p dep K 1 (D + T * (1 + S)) ⊔
      J * smDep p dep K 1 (D + T * (1 + S)) := by
  have hT0Aux : (0 : ℝ) ≤ T * (1 + S) := by positivity
  have hZModEq_13 : ψ' ^ T ∈ smDep p dep K 1 T := by simpa using powDep hψ T
  have hgeom : (∑ j ∈ Finset.range T, φ' ^ j * (ψ' * V) ^ (T - 1 - j)) ∈ smDep p dep K 1 (T * (1 + S)) := by
    refine Submodule.sum_mem _ fun j hj => ?_
    have hj' : j < T := Finset.mem_range.1 hj
    have h1 := mulDep (powDep hφ j) (powDep (mulDep hψ hV) (T - 1 - j))
    refine submodDepBound p ?_ h1
    have hjT : (j : ℝ) + ((T - 1 - j : ℕ) : ℝ) ≤ T := by
      have : j + (T - 1 - j) ≤ T := by omega
      exact_mod_cast this
    have hj0 : (0 : ℝ) ≤ ((T - 1 - j : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hdiff : φ' ^ T - (ψ' * V) ^ T ∈ J * smDep p dep K 1 (T * (1 + S)) := by
    rw [(geom_sum₂_mul φ' (ψ' * V) T).symm.trans (mul_comm _ _)]
    exact Submodule.mul_mem_mul hrel hgeom
  have hspanA : Submodule.span K {(ψ' * V) ^ T} ≤
      Submodule.span K {φ' ^ T} ⊔ J * smDep p dep K 1 (T * (1 + S)) := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    have e : (ψ' * V) ^ T = φ' ^ T - (φ' ^ T - (ψ' * V) ^ T) := by ring
    rw [SetLike.mem_coe, e]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_right hdiff)
  have hle : Submodule.span K {ψ' ^ T} * (Submodule.span K {V ^ T} * smDep p dep K 1 D ⊔ J * smDep p dep K 1 D) ≤
      Submodule.span K {φ' ^ T} * smDep p dep K 1 (D + T * (1 + S)) ⊔ J * smDep p dep K 1 (D + T * (1 + S)) := by
    rw [Submodule.mul_sup, ← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton, ← mul_pow]
    refine sup_le ?_ ?_
    · calc Submodule.span K {(ψ' * V) ^ T} * smDep p dep K 1 D
          ≤ (Submodule.span K {φ' ^ T} ⊔ J * smDep p dep K 1 (T * (1 + S))) * smDep p dep K 1 D :=
            mul_le_mul' hspanA le_rfl
        _ = Submodule.span K {φ' ^ T} * smDep p dep K 1 D ⊔
              J * (smDep p dep K 1 (T * (1 + S)) * smDep p dep K 1 D) := by rw [Submodule.sup_mul, mul_assoc]
        _ ≤ _ := by
          refine sup_le_sup (mul_le_mul' le_rfl (submodDepBound p (by linarith))) (mul_le_mul' le_rfl ?_)
          refine (submodDepBound_10 p _ _).trans (submodDepBound p (by linarith))
    · calc Submodule.span K {ψ' ^ T} * (J * smDep p dep K 1 D) = J * (Submodule.span K {ψ' ^ T} * smDep p dep K 1 D) := by
            rw [← mul_assoc, mul_comm (Submodule.span K {ψ' ^ T}) J, mul_assoc]
        _ ≤ J * smDep p dep K 1 (T + D) := by
            refine mul_le_mul' le_rfl ((mul_le_mul' ?_ le_rfl).trans (submodDepBound_10 p _ _))
            rw [Submodule.span_le, Set.singleton_subset_iff]
            exact hZModEq_13
        _ ≤ _ := le_sup_of_le_right (mul_le_mul' le_rfl (submodDepBound p (by nlinarith)))
  exact hle (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) hZImpl)
end phi
section type
variable (p : ℕ) [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]
  (σ : Fin d → (R →+* WittVector p (ResGeo.PFC p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
  (finIdx15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N)
/-- 改写后证明ev恒等式。 -/
private theorem subfieldEq_19 (i : Fin d) (g : InrCarrier_2 N q (kappa5 N t)) (a : Fin (N - 1) → WittVector p (ResGeo.PFC p))
    (Q : psIdl (ResGeo.PFC p) fun _ : Fin N => kappa10 N q t + 1) :
    ev (ResGeo.PFC p) _ (subfieldAux_38 p N q d t σ B M i g a) Q =
      ev (ResGeo.PFC p) _ (subfieldAux_43 p N q d t M i g a)
        (ev (ResGeo.PFC p) _ (aevalEqSucc p (ResGeo.PFC p) (kappa10 N q t) N fun k => (g.2 k : ℕ))
          (ev (ResGeo.PFC p) _ (wittVectorAevalEq p (ResGeo.PFC p) (kappa10 N q t) N (matrixWittVector p N q d σ B i g.1)) Q)) := by
  rw [subfieldAux_38]
  simp only [AlgHom.toRingHom_eq_coe]
  rw [← sfE, ← sfE]
/-- 化简后证明和式恒等式。 -/
private theorem subfieldEqElimInr (i : Fin d) (g : InrCarrier_2 N q (kappa5 N t))
    (a : Fin (N - 1) → WittVector p (ResGeo.PFC p)) :
    ev (ResGeo.PFC p) (fun _ : Fin (N + 1) => kappa10 N q t + 1) (subfieldAux_43 p N q d t M i g a)
        (X ⟨(0, 0), Nat.succ_pos (kappa10 N q t)⟩) = X (elimInr_16 (kappa10 N q t) (InrCarrierCarrier.u g, i)) := by
  refine (depEqCoeff (K := ResGeo.PFC p) (dep := fun _ : Fin (N + 1) => kappa10 N q t + 1) _ _).trans ?_
  simp [subfieldAux_43, aevalId, elimInr_16]
/-- 用归纳法证明属于smDep。 -/
private theorem grpOverMemSubmodDep_15 (i : Fin d) (s : Finset (InrCarrier_2 N q (kappa5 N t))) :
    (∏ g ∈ s, grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.u g, i)) ^
        arithmeticRoth_7 N q t g) ∈ smDep p _ (ResGeo.PFC p) 1 (∑ g ∈ s, (arithmeticRoth_7 N q t g : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (powDep (depMembership_4 p (K := ResGeo.PFC p) (ι := InrCarrierCarrier N q d (kappa5 N t) × Fin d) (kappa10 N q t)
      (InrCarrierCarrier.maxLeRange, i)) 0 :)
  | insert g s hg ih =>
    rw [Finset.prod_insert hg, Finset.sum_insert hg]
    have h := powDep (depMembership_4 p (K := ResGeo.PFC p) (ι := InrCarrierCarrier N q d (kappa5 N t) × Fin d) (kappa10 N q t)
      (InrCarrierCarrier.u g, i)) (arithmeticRoth_7 N q t g)
    rw [mul_one] at h
    exact mulDep h ih
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
/-- 用反证法证明属于Submodule.span。 -/
private theorem subfieldMemSubmod_3 (wittVector_119 : PrimeCharPCond_103) (hM : ¬ (p : ℤ) ∣ M)
    (hdetAux : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (a : Fin (N - 1) → WittVector p (ResGeo.PFC p))
    (P : psIdl (ResGeo.PFC p) fun _ : Fin N => kappa10 N q t + 1) (γ : ℝ) (hP : P ∈ smDep2 p _ _ 1 γ)
    (hValueNonneg_24 : 0 ≤ γ) (hγ : γ ≤ kappa22 N q d t u)
    (hordAux : ∀ f (e : Fin N → ℕ), e ≠ 0 → (∀ j, e j ≤ kappa5 N t) →
      ev (ResGeo.PFC p) _ (aevalEqSucc p (ResGeo.PFC p) (kappa10 N q t) N e)
          (ev (ResGeo.PFC p) _ (wittVectorAevalEq p (ResGeo.PFC p) (kappa10 N q t) N (matrixWittVector p N q d σ B i f)) P) ∈
        submodAux_130 p (ResGeo.PFC p) (kappa10 N q t) N ((kappa9 N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - kappa8 N q) * kappa12 N q d t +
          (kappa10 N q t + 1) * (kappa5 N t + 1)))
    (g : InrCarrier_2 N q (kappa5 N t)) :
    ev (ResGeo.PFC p) _ (subfieldAux_14 p N q d t (kappa10 N q t + 1) i a) P ∈
      Submodule.span (ResGeo.PFC p)
          {grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.u g, i)) ^
            (arithmeticRoth_7 N q t g * kappa12 N q d t)} * smDep p _ _ 1 ((kappa5 N t + 1) * (γ + 1)) ⊔
        sm15 p (ResGeo.PFC p) (kappa10 N q t + 1) (kappa22 N q d t u)
          (subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)) * smDep p _ _ 1 ((kappa5 N t + 1) * (γ + 1)) := by
  classical
  haveI : CharP (ResGeo.PFC p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (ResGeo.PFC p)).injective p
  have hr0 : (0 : ℝ) ≤ (kappa5 N t : ℝ) + 1 := by positivity
  have hr1 : (0 : ℝ) ≤ (kappa5 N t : ℝ) := Nat.cast_nonneg _
  have hPle : P ∈ smDep p _ (ResGeo.PFC p) 1 γ := depIffSupp.2 fun b hb => (depIffSupp2.1 hP b hb).le
  have hPx : ev (ResGeo.PFC p) _ (subfieldAux_14 p N q d t (kappa10 N q t + 1) i a) P ∈ smDep p _ (ResGeo.PFC p) 1 γ := by
    have h := depMemSubmodDep_4 (fun _ : Fin N => kappa10 N q t + 1)
      (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
      (subfieldAux_14 p N q d t (kappa10 N q t + 1) i a) zero_le_one
      (fun j l hl => by simpa using subfieldMemSubmodDep_6 p N q d t i a j hl) hPle
    simpa using h
  by_cases hG : arithmeticRoth_7 N q t g = 0
  · rw [hG, zero_mul, pow_zero]
    refine Submodule.mem_sup_left ?_
    rw [← one_mul (ev (ResGeo.PFC p) _ (subfieldAux_14 p N q d t (kappa10 N q t + 1) i a) P)]
    exact Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) (submodDepBound p (by nlinarith) hPx)
  set e : Fin N → ℕ := fun k => (g.2 k : ℕ) with measurableEquivPiFinSuccAbove
  have hLtSuccIffEq_2 : ∀ k, e k ≤ kappa5 N t := fun k => Nat.lt_succ_iff.1 (g.2 k).isLt
  have logSc : arithmeticRoth_7 N q t g = kappa9 N q t * ((∑ k, e k) - 1) - kappa8 N q := rfl
  have hsum : 1 ≤ ∑ k, e k := by
    by_contra h
    push_neg at h
    apply hG
    rw [logSc, Nat.lt_one_iff.1 h]
    simp
  have he0 : e ≠ 0 := by
    intro h
    rw [h] at hsum
    simp at hsum
  have hEquivEq : kappa8 N q ≤ kappa9 N q t * ((∑ k, e k) - 1) := by
    by_contra h
    push_neg at h
    exact hG (by rw [logSc]; omega)
  have hMulEq_145 : ((arithmeticRoth_7 N q t g * kappa12 N q d t : ℕ) : ℝ) =
      (kappa9 N q t * ((∑ j, e j : ℕ) - 1 : ℝ) - kappa8 N q) * kappa12 N q d t := by
    rw [logSc, Nat.cast_mul, Nat.cast_sub hEquivEq, Nat.cast_mul, Nat.cast_sub hsum]
    push_cast
    ring
  have hx : ev (ResGeo.PFC p) _ (subfieldAux_14 p N q d t (kappa10 N q t + 1) i a) P =
      ev (ResGeo.PFC p) _ (subfieldAux_38 p N q d t σ B M i g a + subfieldAux_45 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ i g a) P :=
    DFunLike.congr_fun (evalId5L fun j => wittVectorEq_44 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ hM hdetAux i g a j) P
  have hsplit := supportLtMonom (k := kappa22 N q d t u) P hP hγ hr0
    (subfieldAux_38 p N q d t σ B M i g a) (subfieldAux_45 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ i g a)
    (subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)) (subfieldAux_44 p N q d t σ B M i g a)
    (fun j l hl => coeffMemSubmodDep_6 p N q d t σ B M i g a j hl)
    (fun j l hl => coeffMemSubmodDep_8 p N q d t σ B M i g a j hl) (fun j => rfl)
  rw [hx, ← sub_add_cancel (ev (ResGeo.PFC p) _ (subfieldAux_38 p N q d t σ B M i g a +
    subfieldAux_45 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ i g a) P) (∑ I ∈ (isRelBind p _ (ResGeo.PFC p) P).support with idlEqP p 1 I < 1,
      ev (ResGeo.PFC p) _ (subfieldAux_38 p N q d t σ B M i g a) (D p (ResGeo.PFC p) I P) *
        ev (ResGeo.PFC p) _ (subfieldAux_45 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ i g a) (monomial I 1))]
  refine Submodule.add_mem _ (Submodule.mem_sup_right ?_) (Submodule.mem_sup_left ?_)
  · exact mul_le_mul' le_rfl (submodDepBound p (by nlinarith)) hsplit
  refine Submodule.sum_mem _ fun I hI => ?_
  have hI1 : idlEqP p 1 I < 1 := (Finset.mem_filter.1 hI).2
  have hI0 : 0 ≤ idlEqP p 1 I := degNonneg (fun _ => zero_le_one) I
  have hSubfieldEq_12 := wittVector_119 p (ResGeo.PFC p) N (kappa5 N t) (kappa10 N q t) 1 (matrixWittVector p N q d σ B i g.1) e P _
    (detNeZero_9 (p := p) (N := N) (q := q) (d := d) σ B hdetAux i g.1) hLtSuccIffEq_2 (hordAux g.1 e he0 hLtSuccIffEq_2) I
    (by exact_mod_cast hI1.le)
  have hValEqEq : ev (ResGeo.PFC p) _ (aevalEqSucc p (ResGeo.PFC p) (kappa10 N q t) N e)
      (ev (ResGeo.PFC p) _ (wittVectorAevalEq p (ResGeo.PFC p) (kappa10 N q t) N (matrixWittVector p N q d σ B i g.1))
        (D p (ResGeo.PFC p) I P)) ∈
      submodAux_130 p (ResGeo.PFC p) (kappa10 N q t) N ((arithmeticRoth_7 N q t g * kappa12 N q d t : ℕ) : ℝ) := by
    rw [hMulEq_145]
    convert hSubfieldEq_12 using 2
    push_cast
    ring
  have hDegreeEqWithBot := addMemSubmodDep (p := p) (N := N) (t := t) (kappa10 N q t) e hLtSuccIffEq_2 (matrixWittVector p N q d σ B i g.1)
    (depIffSupp.2 fun b hb => (depIffSupp2.1 (depMem10 I hP) b hb).le)
  obtain ⟨Q', hQ', hDerivativeEq_9⟩ := qEqSuccPos p (kappa10 N q t) N (arithmeticRoth_7 N q t g * kappa12 N q d t)
    le_rfl hValEqEq hDegreeEqWithBot
  have hbase : ev (ResGeo.PFC p) _ (subfieldAux_38 p N q d t σ B M i g a) (D p (ResGeo.PFC p) I P) =
      grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.u g, i)) ^
              (arithmeticRoth_7 N q t g * kappa12 N q d t) *
        ev (ResGeo.PFC p) _ (subfieldAux_43 p N q d t M i g a) Q' := by
    rw [subfieldEq_19, hQ', map_mul, map_pow, subfieldEqElimInr, grpOverEqElimInr_2, ← pow_mul]
  have hSubfieldMembership_2 : ev (ResGeo.PFC p) _ (subfieldAux_43 p N q d t M i g a) Q' ∈
      smDep p _ (ResGeo.PFC p) 1 ((kappa5 N t + 1) * γ) := by
    have h := depMemSubmodDep_4 (fun _ : Fin (N + 1) => kappa10 N q t + 1)
      (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (subfieldAux_43 p N q d t M i g a) zero_le_one
      (fun k l hl => by simpa using coeffMemSubmodDep_9 p N q d t M i g a k hl) hDerivativeEq_9
    refine submodDepBound p ?_ h
    have : (0 : ℝ) ≤ ((arithmeticRoth_7 N q t g * kappa12 N q d t : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hWittVec2 : ev (ResGeo.PFC p) _ (subfieldAux_45 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ i g a) (monomial I 1) ∈
      smDep p _ (ResGeo.PFC p) 1 (kappa5 N t + 1) := by
    have hmonAux : (monomial I (1 : ResGeo.PFC p)) ∈ smDep p (fun _ : Fin N => kappa10 N q t + 1) (ResGeo.PFC p) 1
        (idlEqP p 1 I) := depIffSupp.2 fun b hb => by rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    have h := depMemSubmodDep_4 (fun _ : Fin N => kappa10 N q t + 1)
      (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (subfieldAux_45 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ i g a) hr0
      (fun j l hl => coeffMemSubmodDep_7 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ i g a j hl) hmonAux
    exact submodDepBound p (by nlinarith) h
  rw [hbase, mul_assoc]
  refine Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_
  exact submodDepBound p (by nlinarith) (mulDep hSubfieldMembership_2 hWittVec2)
end type
section top
set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
/-- 分情形证明该结论。 -/
theorem haveICharP_4 : PrimeWittVectorCond_26 := by
  intro wittVector_119 N q d t u hN hd p _ hkp R _ σ B finIdx15 M M₀ jjImpl j₁ j₂ hM hdetAux i a P γ hP hγ hordAux
  classical
  haveI : CharP (ResGeo.PFC p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (ResGeo.PFC p)).injective p
  by_cases hP0 : P = 0
  · rw [hP0, subfieldAux_24, map_zero, mul_zero]
    exact zero_mem _
  have hValueNonneg_24 : 0 ≤ γ := by
    obtain ⟨b, hb⟩ := MvPolynomial.ne_zero_iff.1 hP0
    rw [← depIffSupp2.1 hP b (mem_support_iff.2 hb)]
    exact degNonneg (fun _ => zero_le_one) b
  have hKBound_4 : γ ≤ kappa22 N q d t u := hγ.trans (by exact_mod_cast unfoldLeTransLe_2 N q d t u)
  have hr0 : (0 : ℝ) ≤ (kappa5 N t : ℝ) := Nat.cast_nonneg _
  set J := sm15 p (ResGeo.PFC p) (kappa10 N q t + 1) (kappa22 N q d t u)
    (subfieldAux_9 p N q d t σ B finIdx15 M M₀ jjImpl j₁ j₂ (kappa10 N q t + 1)) with hJA
  set D : ℝ := ((kappa5 N t : ℝ) + 1) * (γ + 1) with hD
  have hPx : ev (ResGeo.PFC p) _ (subfieldAux_14 p N q d t (kappa10 N q t + 1) i a) P ∈ smDep p _ (ResGeo.PFC p) 1 D := by
    have hPle : P ∈ smDep p _ (ResGeo.PFC p) 1 γ := depIffSupp.2 fun b hb => (depIffSupp2.1 hP b hb).le
    have h := depMemSubmodDep_4 (fun _ : Fin N => kappa10 N q t + 1)
      (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1)
      (subfieldAux_14 p N q d t (kappa10 N q t + 1) i a) zero_le_one
      (fun j l hl => by simpa using subfieldMemSubmodDep_6 p N q d t i a j hl) hPle
    refine submodDepBound p ?_ h
    nlinarith
  have hc : ((M : ResGeo.PFC p) ^ kappa15 N q t) ≠ 0 :=
    pow_ne_zero _ fun h => hM ((CharP.intCast_eq_zero_iff (ResGeo.PFC p) p M).1 h)
  have h4 := pMemSubmod_2 p J
    (fun g => grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.u g, i)))
    (fun g => grpOver p (fun _ : InrCarrierCarrier N q d (kappa5 N t) × Fin d => kappa10 N q t + 1) (ResGeo.PFC p) (X (InrCarrierCarrier.A g, i)))
    (arithmeticRoth_7 N q t) (kappa12 N q d t) _ hc (fun g => depMembership_4 p _ _) (fun g => depMembership_4 p _ _)
    (grpOverMemSubmod_9 p N q d t u σ B finIdx15 M M₀ jjImpl j₁ j₂ i) hPx
    (fun g => subfieldMemSubmod_3 p N q d t u σ B finIdx15 M M₀ jjImpl j₁ j₂ wittVector_119 hM hdetAux i a P γ hP hValueNonneg_24 hKBound_4 hordAux g)
  rw [Nat.cast_sum] at h4
  have hS0 : (0 : ℝ) ≤ ∑ g : InrCarrier_2 N q (kappa5 N t), (arithmeticRoth_7 N q t g : ℝ) :=
    Finset.sum_nonneg fun g _ => Nat.cast_nonneg _
  have hValueNonneg_52 : (0 : ℝ) ≤ D + Fintype.card (InrCarrier_2 N q (kappa5 N t)) * kappa12 N q d t *
      (1 + ∑ g : InrCarrier_2 N q (kappa5 N t), (arithmeticRoth_7 N q t g : ℝ)) := by
    have hD0 : 0 ≤ D := mul_nonneg (by linarith) (by linarith)
    exact add_nonneg hD0 (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith))
  have h5 := powMemSubmod_7 p J (kappa12 N q d t) hS0 hValueNonneg_52 (depMembership_4 p _ _) (depMembership_4 p _ _)
    (grpOverMemSubmodDep_15 p N q d t i Finset.univ) (grpOverMemSubmod_7 p N q d t u σ B finIdx15 M M₀ jjImpl j₁ j₂ i) h4
  rw [Submodule.sup_mul]
  refine submodBound_38 p _ _ ?_ h5
  have hcard : (Fintype.card (InrCarrier_2 N q (kappa5 N t)) : ℝ) = kappa20 N q t := by
    simp [InrCarrier_2, kappa20, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have hSLeMul : ∑ g : InrCarrier_2 N q (kappa5 N t), (arithmeticRoth_7 N q t g : ℝ) ≤ kappa20 N q t * kappa15 N q t := by
    calc ∑ g : InrCarrier_2 N q (kappa5 N t), (arithmeticRoth_7 N q t g : ℝ) ≤ ∑ _g : InrCarrier_2 N q (kappa5 N t), (kappa15 N q t : ℝ) :=
          Finset.sum_le_sum fun g _ => by exact_mod_cast unfoldSumLeSumLe N q t g
      _ = kappa20 N q t * kappa15 N q t := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard]
  have hValuedStrictBound : (((kappa5 N t + 1) * (kappa14 N q d t + 1) + (kappa20 N q t + 1) * kappa12 N q d t *
      (1 + kappa20 N q t * kappa15 N q t) + kappa12 N q d t : ℕ) : ℝ) ≤ arithmeticRoth_15 N q d t := by
    exact_mod_cast addBound_365 N q d t
  push_cast at hValuedStrictBound
  rw [hcard, hD]
  have hT : (0 : ℝ) ≤ kappa12 N q d t := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ kappa20 N q t := Nat.cast_nonneg _
  have h1 : ((kappa5 N t : ℝ) + 1) * (γ + 1) ≤ ((kappa5 N t : ℝ) + 1) * (kappa14 N q d t + 1) := by
    have : γ ≤ kappa14 N q d t := hγ
    nlinarith
  have h2 : (kappa20 N q t : ℝ) * kappa12 N q d t * (1 + ∑ g : InrCarrier_2 N q (kappa5 N t), (arithmeticRoth_7 N q t g : ℝ)) ≤
      kappa20 N q t * kappa12 N q d t * (1 + kappa20 N q t * kappa15 N q t) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hn hT)
  have h3 : (kappa12 N q d t : ℝ) * (1 + ∑ g : InrCarrier_2 N q (kappa5 N t), (arithmeticRoth_7 N q t g : ℝ)) ≤
      kappa12 N q d t * (1 + kappa20 N q t * kappa15 N q t) := mul_le_mul_of_nonneg_left (by linarith) hT
  nlinarith
end top
end Arithmetic.Roth.Subspace
end
end

/- P.M16457 -/
/- 通过多项式的构造和消失阶估计得到子空间界。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open APF.PPM.WCP MvPolynomial
variable {p : ℕ} {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}
variable (p) in
/-- 取lexAux为f v.1.1 * (p : ℤ) ^ v.1.2。 -/
private def lexAux (f : ι → ℤ) (v : inrE dep) : ℤ := f v.1.1 * (p : ℤ) ^ v.1.2
/-- 化简后证明Finsupp.weight恒等式。 -/
private theorem finsuppEq_87 (f : ι → ℤ) (a : ProjH dep) :
    Finsupp.weight (lexAux p (-f)) a = -Finsupp.weight (lexAux p f) a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, lexAux, Pi.neg_apply, neg_mul, smul_neg,
    Finset.sum_neg_distrib]
/-- 用归纳法证明Finsupp.weight恒等式。 -/
private theorem finsuppEqSum_14 [DecidableEq ι] (T : Finset ι) (a : ProjH dep) :
    Finsupp.weight (lexAux p fun l => if l ∈ T then (1 : ℤ) else 0) a = ∑ l ∈ T, (domDeg p a l : ℤ) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [domDeg]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [domDeg, map_add, Nat.cast_add]
  | single v k =>
    by_cases h : v.1.1 ∈ T <;>
      simp [domDeg, lexAux, Finsupp.weight_single, h, Finset.sum_ite_eq, mul_ite]
/-- 用归纳法证明idlEqP恒等式。 -/
private theorem finsuppWeight_17 [Fact p.Prime] {n : ℕ} (a : ProjH fun _ : ι => n) :
    idlEqP p 1 a = (p : ℝ) / (p : ℝ) ^ n * (Finsupp.weight (lexAux p (1 : ι → ℤ)) a : ℝ) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [idlEqP]
  | add a b ha hb => rw [mLeAdd, map_add, Int.cast_add, ha, hb]; ring
  | single v k =>
    simp only [idlEqP, Finsupp.weight_single, Pi.one_apply, one_mul, natBd, lexAux, nsmul_eq_mul]
    push_cast
    ring
/-- 用反证法证明v.1.1为零。 -/
private theorem valueEqZero_640 [Fact p.Prime] {f : ι → ℤ} (hf : ∀ l, 0 ≤ f l) {a : ProjH dep}
    (ha : Finsupp.weight (lexAux p f) a ≤ 0) {v : inrE dep} (hvAux : v ∈ a.support) : f v.1.1 = 0 := by
  have hp : (0 : ℤ) < (p : ℤ) ^ v.1.2 := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have hav : (0 : ℤ) < (a v : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hvAux)
  have hle : (a v : ℤ) * (f v.1.1 * (p : ℤ) ^ v.1.2) ≤ Finsupp.weight (lexAux p f) a := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    have := Finset.single_le_sum (f := fun w => a w • lexAux p f w)
      (fun w _ => nsmul_nonneg (mul_nonneg (hf _) (pow_nonneg (by positivity) _)) _) hvAux
    simpa [nsmul_eq_mul, lexAux] using this
  by_contra hNeA
  have hf' : 0 < f v.1.1 := lt_of_le_of_ne (hf _) (Ne.symm hNeA)
  have := mul_pos hav (mul_pos hf' hp)
  linarith
/-- 分情形证明WVD.AnalyticAtH。 -/
private theorem mvPolyLex_2 [Fact p.Prime] (f : ι → ℤ) (l : ι) (m : ℕ) :
    WVD.AnalyticAtH (WVD.mvP14 K (lexAux (dep := dep) p f)) (f l) m (aevalId p dep K l) := by
  intro j _
  by_cases hj : j < dep l
  · have h : (aevalId p dep K l).coeff j = X (⟨(l, j), hj⟩ : inrE dep) := dite_eq_left hj
    rw [h]
    exact WVD.mvPMem2 (R := K) (lexAux p f) _
  · have h0 : (aevalId p dep K l).coeff j = 0 := by simp [aevalId, hj]
    rw [h0]
    exact zero_mem _
/-- 改写后证明WVD.AnalyticAtH。 -/
private theorem mvPolyLex [Fact p.Prime] (f : ι → ℤ) (c : WittVector p K) (m : ℕ) :
    WVD.AnalyticAtH (WVD.mvP14 K (lexAux (dep := dep) p f)) 0 m (WittVector.map (C : K →+* psIdl K dep) c) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact WVD.mvPMem _ _
/-- 由线性关系推出Finsupp.weight恒等式。 -/
private theorem finsuppEqPow_7 [Fact p.Prime] {x : WittVector p (psIdl K dep)} {f : ι → ℤ} {γ : ℤ} {m : ℕ}
    (h₁ : WVD.AnalyticAtH (WVD.mvP14 K (lexAux p f)) γ m x)
    {γ' : ℤ} (h₂ : WVD.AnalyticAtH (WVD.mvP14 K (lexAux p (-f))) γ' m x) (hγ : γ' = -γ) {j : ℕ} (hj : j ≤ m)
    {a : ProjH dep} (ha : a ∈ (x.coeff j).support) :
    Finsupp.weight (lexAux p f) a = γ * (p : ℤ) ^ j := by
  subst hγ
  have e₁ := WVD.mvPIffSupp.1 (h₁ j hj) a ha
  have e₂ := WVD.mvPIffSupp.1 (h₂ j hj) a ha
  rw [finsuppEq_87] at e₂
  linarith
/-- 由整数约束推出WVD.AnalyticAtH。 -/
private theorem wittVectorTeichmuller_6 [Fact p.Prime] {S : Type} [CommRing S] {Φ : WVD.MulSubgroups S} {s : ℤ} {m : ℕ}
    {y : WittVector p S} (hy : WVD.AnalyticAtH Φ s m y) (n : ℕ) :
    WVD.AnalyticAtH Φ (s * ((n - 1 : ℕ) : ℤ)) m (wittVector_17 p n y) := by
  have ht : WVD.AnalyticAtH Φ s m (WittVector.teichmuller p (y.coeff 0)) :=
    WVD.AnalyticAtH.lamVec (by simpa using hy 0 (Nat.zero_le m))
  have hvAux : WVD.AnalyticAtH Φ s m (-(y - WittVector.teichmuller p (y.coeff 0))) := by
    rw [neg_sub, sub_eq_add_neg]
    exact ht.add hy.exAlgClos
  unfold wittVector_17
  refine WVD.AnalyticAtH.mprA fun i hi => ((ht.pow _).mul (hvAux.pow _)).ofeqA ?_
  have hi' : i < n := Finset.mem_range.1 hi
  have e : ((n - 1 : ℕ) : ℤ) = ((n - 1 - i : ℕ) : ℤ) + (i : ℤ) := by
    rw [← Nat.cast_add]
    congr 1
    omega
  rw [e]
  ring
/-- 改写后证明WVD.AnalyticAtH。 -/
private theorem mvPolyGtAevalEq_2 [Fact p.Prime] {n : ℕ} {β : Type} [Fintype β] (c : β → WittVector p K)
    (l : β → ι) (f : ι → ℤ) {γ : ℤ} (hf : ∀ b, f (l b) = γ) (m : ℕ) :
    WVD.AnalyticAtH (WVD.mvP14 K (lexAux p f)) γ m
      (∑ b, WittVector.map (C : K →+* psIdl K fun _ : ι => n) (c b) * aevalId p (fun _ : ι => n) K (l b)) :=
  WVD.AnalyticAtH.mprA fun b _ =>
    ((mvPolyLex f (c b) m).mul (mvPolyLex_2 f (l b) m)).ofeqA (by rw [hf, zero_add])
/-- 用反证法证明该结论。 -/
theorem rangeDsimp : PrimeWittVectorCond_8 := by
  intro p _ K _ ι n β _ c l j hj a ha
  constructor
  · intro v hvAux
    classical
    let g : ι → ℤ := fun i => if i ∈ Set.range l then 0 else 1
    have hg : ∀ i, 0 ≤ g i := fun i => by dsimp only [g]; split_ifs <;> norm_num
    have h := mvPolyGtAevalEq_2 (K := K) (n := n) c l g (γ := 0) (fun b => if_pos ⟨b, rfl⟩) j j le_rfl
    have hw := WVD.mvPIffSupp.1 h a ha
    rw [zero_mul] at hw
    have h0 := valueEqZero_640 hg hw hvAux
    by_contra hn
    simp only [g, if_neg hn] at h0
    exact one_ne_zero h0
  · have h₁ := mvPolyGtAevalEq_2 (K := K) (n := n) c l 1 (γ := 1) (fun _ => rfl) j
    have h₂ := mvPolyGtAevalEq_2 (K := K) (n := n) c l (-1) (γ := -1) (fun _ => rfl) j
    have hw := finsuppEqPow_7 h₁ h₂ rfl le_rfl ha
    rw [finsuppWeight_17, hw]
    push_cast
    ring
/-- 化简后证明WVD.AnalyticAtH。 -/
private theorem mvPolyLex_3 [Fact p.Prime] {K : Type} [Field K] (m N : ℕ) (i : Fin N) (f : Fin (N + 1) → ℤ) :
    WVD.AnalyticAtH (WVD.mvP14 K (lexAux p f)) (f 0 * m + f i.succ) m (wittVectorAevalEq_3 p K m N i) :=
  ((wittVectorTeichmuller_6 (mvPolyLex_2 (K := K) (dep := fun _ : Fin (N + 1) => m + 1) f 0 m) (m + 1)).mul
    (mvPolyLex_2 f i.succ m)).ofeqA (by simp)
/-- 整理多项式得PrimeCharPCond_32。 -/
theorem keySucc : PrimeCharPCond_32 := by
  intro p _ K _ _ m N i j hj a ha
  have key : ∀ l : Fin (N + 1), (domDeg p a l : ℤ) =
      ((if (0 : Fin (N + 1)) ∈ ({l} : Finset (Fin (N + 1))) then 1 else 0) * m +
        (if i.succ ∈ ({l} : Finset (Fin (N + 1))) then 1 else 0)) * (p : ℤ) ^ j := by
    intro l
    have h₁ := mvPolyLex_3 (p := p) (K := K) m N i fun k => if k ∈ ({l} : Finset (Fin (N + 1))) then 1 else 0
    have h₂ := mvPolyLex_3 (p := p) (K := K) m N i
      (-fun k => if k ∈ ({l} : Finset (Fin (N + 1))) then 1 else 0)
    have hw := finsuppEqPow_7 h₁ h₂ (by simp only [Pi.neg_apply]; ring) (Nat.lt_succ_iff.1 hj) ha
    rw [finsuppEqSum_14, Finset.sum_singleton] at hw
    exact hw
  have h0 : (0 : Fin (N + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · have h := key 0
    simp only [Finset.mem_singleton, ↓reduceIte, if_neg h0.symm, one_mul, add_zero] at h
    exact_mod_cast h
  · have h := key i.succ
    simp only [Finset.mem_singleton, ↓reduceIte, if_neg h0, zero_mul, zero_add, one_mul] at h
    exact_mod_cast h
  · have h := key k.succ
    have h1 : (0 : Fin (N + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
    have h2 : i.succ ≠ k.succ := fun e => hk (Fin.succ_inj.1 e).symm
    simp only [Finset.mem_singleton, if_neg h1, if_neg h2, zero_mul, add_zero] at h
    exact_mod_cast h
/-- 由线性关系推出WVD.AnalyticAtH。 -/
private theorem mvPolyGtAevalEq [Fact p.Prime] {n N : ℕ} (c : Fin N → WittVector p K) (u e : ι) (y : Fin N → ι)
    (f : ι → ℤ) (hf : ∀ k, f u = f e + f (y k)) (m : ℕ) :
    WVD.AnalyticAtH (WVD.mvP14 K (lexAux p f)) (f u) m
      (aevalId p (fun _ : ι => n) K u - aevalId p (fun _ : ι => n) K e *
        ∑ k, WittVector.map (C : K →+* psIdl K fun _ : ι => n) (c k) * aevalId p (fun _ : ι => n) K (y k)) := by
  rw [sub_eq_add_neg]
  exact (mvPolyLex_2 f u m).add (WVD.AnalyticAtH.exAlgClos (((mvPolyLex_2 f e m).mul
    (mvPolyGtAevalEq_2 (n := n) c y f (γ := f u - f e) (fun k => by linarith [hf k]) m)).ofeqA (by ring)))
/-- 分情形证明该结论。 -/
theorem keyAux_2 : PrimeWittVectorCond_9 := by
  intro p _ K _ ι _ n N c u e y maxAux_112 hy hinj j hj a ha
  have key : ∀ T : Finset ι, (∀ k, (if u ∈ T then (1 : ℤ) else 0) =
      (if e ∈ T then 1 else 0) + (if y k ∈ T then 1 else 0)) →
      ∑ l ∈ T, (domDeg p a l : ℤ) = (if u ∈ T then 1 else 0) * (p : ℤ) ^ j := by
    intro T hT
    have h₁ := mvPolyGtAevalEq (n := n) c u e y (fun l => if l ∈ T then (1 : ℤ) else 0) hT j
    have h₂ := mvPolyGtAevalEq (n := n) c u e y (-fun l => if l ∈ T then (1 : ℤ) else 0)
      (fun k => by simp only [Pi.neg_apply]; rw [hT k]; ring) j
    rw [← finsuppEqSum_14]
    exact finsuppEqPow_7 h₁ h₂ rfl le_rfl ha
  have hu : u ∉ Finset.univ.image y := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun k => (hy k).1
  refine ⟨fun v hvAux => ?_, ?_, ?_⟩
  · let A : Finset ι := insert u (insert e (Finset.univ.image y))
    let g : ι → ℤ := fun l => if l ∈ A then 0 else 1
    have hg : ∀ l, 0 ≤ g l := fun l => by dsimp only [g]; split_ifs <;> norm_num
    have hyA : ∀ k, y k ∈ A := fun k =>
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have hMem_23 : u ∈ A := Finset.mem_insert_self _ _
    have germAux_15 : e ∈ A := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have h := mvPolyGtAevalEq (n := n) c u e y g
      (fun k => by simp only [g, if_pos hMem_23, if_pos germAux_15, if_pos (hyA k), add_zero]) j j le_rfl
    have hw := WVD.mvPIffSupp.1 h a ha
    simp only [g, if_pos hMem_23, zero_mul] at hw
    have h0 := valueEqZero_640 hg hw hvAux
    by_cases hA : v.1.1 ∈ A
    · simpa [A, Finset.mem_insert, Finset.mem_image, or_assoc] using hA
    · simp only [g, if_neg hA] at h0
      exact absurd h0 one_ne_zero
  · have h := key {u, e} (fun k => by
      rw [if_pos (Finset.mem_insert_self _ _), if_pos (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
        if_neg (by simp [(hy k).1, (hy k).2])]
      ring)
    rw [Finset.sum_pair maxAux_112, if_pos (Finset.mem_insert_self _ _), one_mul] at h
    exact_mod_cast h
  · have he : e ∉ insert u (Finset.univ.image y) := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
      exact ⟨maxAux_112.symm, fun k => (hy k).2⟩
    have h := key (insert u (Finset.univ.image y)) (fun k => by
      rw [if_pos (Finset.mem_insert_self _ _), if_neg he,
        if_pos (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))]
      ring)
    rw [Finset.sum_insert hu, Finset.sum_image (fun a _ b _ hab => hinj hab), if_pos (Finset.mem_insert_self _ _),
      one_mul] at h
    exact_mod_cast h
end Arithmetic.Roth.Subspace
end
end

/- P.M75202 -/
/- 通过多项式的构造和消失阶估计得到子空间界。 -/
section
noncomputable section
namespace Arithmetic.Roth.Subspace
open APF APF.PPM.WCP MvPolynomial
section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
/-- 改写后证明乘积恒等式。 -/
private theorem depEqFinsupp {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S]
    (x : S) (z : Pt p ι S) (a : ProjH dep) :
    ev K dep (fun l => WittVector.teichmuller p x * z l) (monomial a 1) =
      x ^ Finsupp.weight (fun v : inrE dep => p ^ v.1.2) a * ev K dep z (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, WVD.wittEqCoeff, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, smul_eq_mul, mul_comm]
/-- 用归纳法证明幂恒等式。 -/
private theorem finsuppEqPow_6 {ι : Type} {m : ℕ} (a : ProjH fun _ : ι => m + 1) :
    (Finsupp.weight (fun v : inrE (fun _ : ι => m + 1) => p ^ v.1.2) a : ℝ) = idlEqP p 1 a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [idlEqP]
  | add a b ha hb =>
    have h1 : Finsupp.weight (fun v : inrE (fun _ : ι => m + 1) => p ^ v.1.2) (a + b) =
        Finsupp.weight (fun v : inrE (fun _ : ι => m + 1) => p ^ v.1.2) a +
          Finsupp.weight (fun v : inrE (fun _ : ι => m + 1) => p ^ v.1.2) b := map_add _ _ _
    have h2 : idlEqP p 1 (a + b) = idlEqP p 1 a + idlEqP p 1 b := map_add _ _ _
    rw [h1, h2, Nat.cast_add, ha, hb]
    ring
  | single v k =>
    simp only [idlEqP, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul, natBd, Pi.one_apply, one_mul]
    push_cast
    field_simp
    ring
/-- 用外延性验证WittVector.map恒等式。 -/
private theorem wittScalarEvalMap {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] (w : Pt p ι S)
    (c : WittVector p K) :
    WittVector.map (ev K dep w : psIdl K dep →+* S) (WittVector.map (C : K →+* psIdl K dep) c) =
      WittVector.map (algebraMap K S) c := by
  ext n
  simp only [WittVector.map_coeff]
  exact (ev K dep w).commutes (c.coeff n)
/-- 改写后证明和式恒等式。 -/
theorem addEq_449 {m N : ℕ} (A : Matrix (Fin N) (Fin N) (WittVector p K)) {S : Type} [CommRing S]
    [Algebra K S] (w z : Pt p (Fin N) S)
    (hw : ∀ l, ∑ j, WittVector.map (algebraMap K S) (A l j) * w j = z l) (P : psIdl K fun _ : Fin N => m + 1) :
    ev K (fun _ : Fin N => m + 1) w (ev K (fun _ : Fin N => m + 1) (wittVectorAevalEq p K m N A) P) =
      ev K (fun _ : Fin N => m + 1) z P := by
  rw [sfE (ev K (fun _ : Fin N => m + 1) w)]
  refine DFunLike.congr_fun (evalId5L fun l => ?_) P
  show WittVector.truncate (m + 1) (WittVector.map (ev K (fun _ : Fin N => m + 1) w : psIdl K _ →+* S)
      (∑ j, WittVector.map (C : K →+* psIdl K fun _ : Fin N => m + 1) (A l j) * aevalId p (fun _ : Fin N => m + 1) K j)) =
    WittVector.truncate (m + 1) (z l)
  rw [← hw l, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, map_mul, wittScalarEvalMap]
  congr 1
  exact wittVecE2 (K := K) (dep := fun _ : Fin N => m + 1) w j
/-- 改写后证明和式恒等式。 -/
private theorem wittVectorEq_113 {N : ℕ} {A B : Matrix (Fin N) (Fin N) (WittVector p K)} (hAB : A * B = 1)
    {S : Type} [CommRing S] [Algebra K S] (z : Pt p (Fin N) S) (l : Fin N) :
    ∑ j, WittVector.map (algebraMap K S) (A l j) * ∑ k, WittVector.map (algebraMap K S) (B j k) * z k = z l := by
  have h1 : ∀ j, WittVector.map (algebraMap K S) (A l j) * ∑ k, WittVector.map (algebraMap K S) (B j k) * z k =
      ∑ k, WittVector.map (algebraMap K S) (A l j * B j k) * z k := by
    intro j
    simp only [Finset.mul_sum, map_mul, mul_assoc]
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm]
  have h2 : ∀ k, ∑ j, WittVector.map (algebraMap K S) (A l j * B j k) * z k =
      WittVector.map (algebraMap K S) ((A * B) l k) * z k := by
    intro k
    rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun k _ => h2 k, hAB]
  simp [Matrix.one_apply, apply_ite (WittVector.map (algebraMap K S)), ite_mul]
end
/-- 改写后证明PrimeSubmodDepCond。 -/
theorem keySupport_2 : PrimeSubmodDepCond := by
  intro p _ K _ N m P γ hP
  have key : ∀ a ∈ P.support,
      (Finsupp.weight (fun v : inrE (fun _ : Fin N => m + 1) => p ^ v.1.2) a : ℝ) = γ * (p : ℝ) ^ m := by
    intro a ha
    have hd : idlEqP p 1 a = γ := by
      rw [smDep2, mem_restrictSupport_iff] at hP
      exact hP (Finset.mem_coe.2 ha)
    rw [finsuppEqPow_6, hd]
  refine ⟨⌊γ * (p : ℝ) ^ m⌋₊, fun hP0 => ?_, fun S _ _ z x => ?_⟩
  · obtain ⟨a, ha⟩ : P.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 hP0)
    rw [← key a ha, Nat.floor_natCast]
  · have hW : ∀ a ∈ P.support,
        Finsupp.weight (fun v : inrE (fun _ : Fin N => m + 1) => p ^ v.1.2) a = ⌊γ * (p : ℝ) ^ m⌋₊ := by
      intro a ha
      rw [← key a ha, Nat.floor_natCast]
    have hz : ∀ a ∈ P.support,
        ev K (fun _ : Fin N => m + 1) (fun i => WittVector.teichmuller p x * z i) (monomial a (P.coeff a)) =
          x ^ ⌊γ * (p : ℝ) ^ m⌋₊ * ev K (fun _ : Fin N => m + 1) z (monomial a (P.coeff a)) := by
      intro a ha
      have hm : (monomial a (P.coeff a) : psIdl K fun _ : Fin N => m + 1) = P.coeff a • monomial a 1 := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [hm, map_smul, map_smul, depEqFinsupp, hW a ha, mul_smul_comm]
    conv_lhs => rw [P.as_sum]
    conv_rhs => rw [P.as_sum]
    rw [map_sum, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl hz
/-- 由matA20推出PrimeCharPCond_30。 -/
theorem matrixIsUnit : PrimeCharPCond_30 := by
  intro p _ K _ _ m N matA20 hdetAux S _ _ z P
  have hu : IsUnit matA20.det := WittVector.isUnit_of_coeff_zero_ne_zero _ hdetAux
  exact addEq_449 matA20⁻¹ _ z (wittVectorEq_113 (Matrix.nonsing_inv_mul matA20 hu) z) P
end Arithmetic.Roth.Subspace
end
end
