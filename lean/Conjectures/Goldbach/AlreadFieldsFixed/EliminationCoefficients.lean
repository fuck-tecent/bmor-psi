import Conjectures.Goldbach.AlreadFieldsFixed.WittTaylorExpansion
import Conjectures.Goldbach.AlreadFieldsFixed.DegreeOneTransfer
import Conjectures.Goldbach.AlreadFieldsFixed.WittEliminationDegree
import Conjectures.Goldbach.AlreadFieldsFixed.SaturatedWittSubgroups

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0

Levent Alpöge、匿名合作者与 Claude 的数域 abc 证明，原目录 Arithmetic/project-13/src。
本移植按依赖合并原文件，适配 Lean4 版本 4.36.0。完整 NOTICE 和许可见 AlreadFieldsFixed.lean。
https://github.com/AndrewVSutherland/alpoge-anon-claude
https://math.mit.edu/~drew/alpoge-anon-claude/project-13/index.html
-/

/-! 把消元后的系数表示成线性映射的值，并证明所需的非零性。 -/

/- P.M75967 -/
/- 研究哈塞导数的消失条件和多项式的加权次数。 -/
section
section
noncomputable section
namespace Arithmetic.V.UniformlyEncardCond
open APF APF.PPM.WCP Polynomial
variable {γ ι : Type}
/-- 化简后证明f.comp恒等式。 -/
theorem derivationEq_2 {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (c : γ → S) (x : ι → S) :
    f.comp (derivationAux_2 c x) = derivationAux_2 (f ∘ c) (f ∘ x) :=
  MvPolynomial.ringHom_ext (fun _ => by simp [derivationAux_2]) fun i => by cases i <;> simp [derivationAux_2]
/-- 用归纳法证明AevalCond_2。 -/
theorem mvPolyAeval_2 {S T : Type} [CommRing S] [CommRing T] (f : S →+* T)
    {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → S} (h : AevalCond_2 I c) : AevalCond_2 I (f ∘ c) := by
  have e : ∀ g : MvPolynomial γ ℤ, MvPolynomial.aeval (f ∘ c) g = f (MvPolynomial.aeval c g) :=
      fun g => by
    induction g using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp [ha, hb]
    | mul_X a i ha => simp [ha]
  exact fun g hg => by rw [e, h g hg, map_zero]
/-- 改写后证明系数非零。 -/
theorem evalNeZero_11 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {Ω : Type} [Field Ω]
    [Algebra K Ω]
    {n : ℕ} (hn : 0 < n) (x : Pt p ι Ω) (hx : Function.Injective (ev K (fun _ : ι => n) x))
    {κ : Type}
    (e : κ → ι) (θ : ι) (he : ∀ l, e l ≠ θ) (c : γ → K) (W : Polynomial (MvPolynomial (γ ⊕ κ) ℤ))
    (hW : W.Monic) :
    W.eval₂ (derivationAux_2 (algebraMap K Ω ∘ c) fun l => (x (e l)).coeff 0) ((x θ).coeff 0) ≠ 0 := by
  classical
  let v : ι → psIdl K fun _ : ι => n := fun l => MvPolynomial.X ⟨(l, 0), hn⟩
  let h : MvPolynomial (γ ⊕ κ) ℤ →+* psIdl K fun _ : ι => n := derivationAux_2 (MvPolynomial.C ∘ c) (v ∘ e)
  let φ : psIdl K (fun _ : ι => n) →ₐ[K] Polynomial (psIdl K fun _ : ι => n) :=
    MvPolynomial.aeval fun w => if w = ⟨(θ, 0), hn⟩ then X else C (MvPolynomial.X w)
  have hφ : (φ : psIdl K (fun _ : ι => n) →+* Polynomial (psIdl K fun _ : ι => n)).comp h = C.comp h := by
    refine MvPolynomial.ringHom_ext (fun _ => by simp [h, derivationAux_2]) fun i => ?_
    rcases i with g | l
    · simp [h, derivationAux_2, φ]
    · have hNeA : (⟨(e l, 0), hn⟩ : inrE fun _ : ι => n) ≠ ⟨(θ, 0), hn⟩ := fun h' =>
        he l (congrArg (fun w : inrE fun _ : ι => n => w.1.1) h')
      simp only [h, derivationAux_2, RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X, Sum.elim_inr, v]
      exact (MvPolynomial.aeval_X _ _).trans (if_neg hNeA)
  have hQ : (φ : psIdl K (fun _ : ι => n) →+* Polynomial (psIdl K fun _ : ι => n)) (W.eval₂ h (v θ)) =
      W.map h := by
    rw [Polynomial.hom_eval₂, hφ, ← Polynomial.eval₂_map]
    have hX : (φ : psIdl K (fun _ : ι => n) →+* Polynomial (psIdl K fun _ : ι => n)) (v θ) = X :=
      (MvPolynomial.aeval_X _ _).trans (if_pos rfl)
    rw [hX, Polynomial.eval₂_C_X]
  have hNeA : W.eval₂ h (v θ) ≠ 0 := fun h0 => (hW.map h).ne_zero (by rw [← hQ, h0, map_zero])
  have htRank : (ev K (fun _ : ι => n) x : psIdl K (fun _ : ι => n) →+* Ω) (W.eval₂ h (v θ)) =
      W.eval₂ (derivationAux_2 (algebraMap K Ω ∘ c) fun l => (x (e l)).coeff 0) ((x θ).coeff 0) := by
    rw [Polynomial.hom_eval₂]
    congr 1
    · refine MvPolynomial.ringHom_ext (fun _ => by simp [h, derivationAux_2]) fun i => ?_
      rcases i with g | l
      · simp [h, derivationAux_2, ev]
      · simp only [h, derivationAux_2, RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_X, Sum.elim_inr, v]
        exact MvPolynomial.aeval_X _ _
    · exact MvPolynomial.aeval_X _ _
  rw [← htRank]
  exact (map_ne_zero_iff _ hx).2 hNeA
/-- 取elimInr_17为⟨(some v.1.1, v.1.2), v.2⟩。 -/
def elimInr_17 {ζ : Type} (n : ℕ) (v : inrE fun _ : ζ => n) : inrE fun _ : Option ζ => n :=
  ⟨(some v.1.1, v.1.2), v.2⟩
/-- 化简后证明Function.Injective。 -/
theorem injectiveElimInr_5 {ζ : Type} (n : ℕ) : Function.Injective (elimInr_17 (ζ := ζ) n) := by
  rintro ⟨⟨a, j⟩, ha⟩ ⟨⟨b, l⟩, hb⟩ h
  simp only [elimInr_17, Subtype.mk.injEq, Prod.mk.injEq, Option.some.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl
/-- 改写后证明属于smDep。 -/
theorem mvPolyMembership_13 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ} {k : ℝ}
    {R : psIdl K fun _ : ζ => n} (hR : R ∈ smDep p _ K 1 k) :
        MvPolynomial.rename (elimInr_17 n) R ∈ smDep p _ K 1 k := by
  classical
  refine depIffSupp.2 fun b hb => ?_
  rw [MvPolynomial.support_rename_of_injective (injectiveElimInr_5 n), Finset.mem_image] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  refine le_of_eq_of_le ?_ (depIffSupp.1 hR a ha)
  rw [idlEqP, idlEqP, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj (injectiveElimInr_5 n)]
  rfl
/-- 改写后证明幂为一。 -/
theorem powEqOne_6 (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Nat.cast_pow, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn, div_self (pow_ne_zero _ hp)]
/-- 改写后证明属于smDep。 -/
theorem mvPolyMembership_6 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ} (hn : 0 < n)
    (w : ζ) :
    (MvPolynomial.X ⟨(w, 0), hn⟩ : psIdl K fun _ : ζ => n) ^ p ^ (n - 1) ∈ smDep p _ K 1 1 := by
  have h1 : (MvPolynomial.X ⟨(w, 0), hn⟩ : psIdl K fun _ : ζ => n) ∈ smDep p _ K 1
      ((p : ℝ) / (p : ℝ) ^ n) := by
    refine depIffSupp.2 fun a ha => le_of_eq ?_
    rw [depIffSupp2.1 (SuppWt.depMembership_12 (p := p) (K := K) 1 ⟨(w, 0), hn⟩) a ha]
    simp [natBd]
  have := powDep h1 (p ^ (n - 1))
  rwa [powEqOne_6 p hn] at this
/-- 整理多项式得幂恒等式。 -/
theorem powEqSum_2 {S : Type} [CommRing S] {M : ℕ} (v : Sˣ) (ε A : S) (B Z : Fin (M + 1) → S)
    (hA : ε ^ M * A = ∑ j, B j * ε ^ (M - j)) (hZImpl : ∀ j, (v : S) * Z j = B j) :
    ε ^ M * (↑v⁻¹ * A) = ∑ j, Z j * ε ^ (M - j) := by
  have e : ∀ j, Z j = ↑v⁻¹ * B j := fun j => by rw [← hZImpl j, Units.inv_mul_cancel_left]
  simp_rw [e, mul_assoc, ← Finset.mul_sum, ← hA]
  ring
/-- 改写后证明系数非零。 -/
theorem expBoundNeZero (p : ℕ) [Fact p.Prime] {Ω : Type} [Field Ω] {N : ℕ}
    (ε : Fin N → WittVector p Ω)
    (h0 : ∀ i, (ε i).coeff 0 ≠ 0) (hinj : Function.Injective fun i => (ε i).coeff 0) (i : Fin N) :
    (expBd ε i).coeff 0 ≠ 0 := by
  have hm : (∏ j, (X - C (ε j))).map (WittVector.constantCoeff : WittVector p Ω →+* Ω) =
      ∏ j, (X - C ((ε j).coeff 0)) := by
    simp [Polynomial.map_prod]
  have e : (expBd ε i).coeff 0 =
      (derivative (∏ j, (X - C ((ε j).coeff 0)))).eval ((ε i).coeff 0) * (ε i).coeff 0 := by
    change WittVector.constantCoeff (expBd ε i) = _
    rw [expBd, map_mul, ← Polynomial.eval₂_hom, ← Polynomial.eval_map,
        ← Polynomial.derivative_map, hm]
    rfl
  rw [e]
  refine mul_ne_zero ?_ (h0 i)
  refine (Polynomial.separable_prod_X_sub_C_iff.2 hinj).eval₂_derivative_ne_zero (RingHom.id Ω) ?_
  change (∏ j, (X - C ((ε j).coeff 0))).eval ((ε i).coeff 0) = 0
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
end Arithmetic.V.UniformlyEncardCond
end
end
section
noncomputable section
namespace Arithmetic.V.UniformlyEncardCond
open APF Arithmetic.V Polynomial NumberField
/-- 分情形证明系数恒等式。 -/
theorem coeffEqAdd {S : Type} [CommRing S] (m : ℕ) (j : Fin (m + 1)) :
    ((X - C 1) * X ^ m : S[X]).coeff j = if (j : ℕ) + 1 = m + 1 then -1 else 0 := by
  have hj := j.isLt
  rw [sub_mul, coeff_sub, ← pow_succ', coeff_X_pow, coeff_C_mul, coeff_X_pow]
  by_cases h : (j : ℕ) = m
  · simp [h]
  · have h' : (j : ℕ) ≠ m + 1 := by omega
    simp [h, h']
/-- 逐点验证求值为一。 -/
theorem mvPolyEqOne_2 {N E : ℕ} (hN : 0 < N) (hE : 0 < E) {τ : MvPolynomial (Fin N) ℤ}
    (hτ : MvPolyAevalCond_6 E τ) (S : Type) [CommRing S] :
    MvPolynomial.aeval (fun j : Fin N => if (j : ℕ) + 1 = N then (-1 : S) else 0) τ = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  let ε : Fin (m + 1) → S := fun i => if i = 0 then 1 else 0
  have hP : ∏ i, (X - C (ε i)) = (X - C 1) * X ^ m := by
    rw [Fin.prod_univ_succ]
    simp [ε, Fin.succ_ne_zero]
  have hc : (fun j : Fin (m + 1) => if (j : ℕ) + 1 = m + 1 then (-1 : S) else 0) =
      fun j => (∏ i, (X - C (ε i))).coeff j := by
    funext j
    rw [hP, coeffEqAdd]
  have h0 : expBd ε 0 = 1 := by
    rw [expBd, hP]
    simp [ε, derivative_mul]
  have hs : ∀ i : Fin m, expBd ε i.succ = 0 := fun i => by
    simp [expBd, ε, Fin.succ_ne_zero]
  rw [hc, hτ S ε, Fin.sum_univ_succ, h0]
  simp [hs, zero_pow hE.ne']
/-- 化简后证明至多为一。 -/
theorem oneBound_9 {F ι : Type} [Field F] [NumberField F] (w : FinitePlace F) {y : F}
    {z : ι → F}
    (hz : ∀ i, w (z i) ≤ 1) (hy : y = 0 ∨ y = 1 ∨ y = -1 ∨ ∃ i, y = z i) : w y ≤ 1 := by
  rcases hy with rfl | rfl | rfl | ⟨i, rfl⟩
  · simp
  · simp
  · simp
  · exact hz i
/-- 改写后证明至多为一。 -/
theorem oneBound_56 {F ι : Type} [Field F] [NumberField F] (v : InfinitePlace F) {y : F}
    {z : ι → F}
    (hz : ∀ i, v (z i) ≤ 1) (hy : y = 0 ∨ y = 1 ∨ y = -1 ∨ ∃ i, y = z i) : v y ≤ 1 := by
  rcases hy with rfl | rfl | rfl | ⟨i, rfl⟩
  · simp
  · simp
  · rw [← InfinitePlace.norm_embedding_eq]
    simp
  · exact hz i
end Arithmetic.V.UniformlyEncardCond
end
end
section
noncomputable section
namespace Arithmetic.V.UniformlyEncardCond
open Polynomial
namespace PrimeCharPCond_36
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω]
/-- 改写后证明系数恒等式。 -/
theorem powerSeriesEq (g : (WittVector p Ω)[X]) (x : WittVector p Ω) :
    (g.eval x).coeff 0 = (g.map WittVector.constantCoeff).eval (x.coeff 0) := by
  rw [Polynomial.eval_map]
  exact (Polynomial.eval₂_hom WittVector.constantCoeff x).symm
/-- 改写后证明所需的θ存在。 -/
theorem evalEqCoeff_3 [CharP Ω p] [PerfectRing Ω p] (g : (WittVector p Ω)[X])
    (hg : g.Monic) (a : Ω)
    (ha : (g.map WittVector.constantCoeff).eval a = 0)
    (hd : (derivative (g.map WittVector.constantCoeff)).eval a ≠ 0) :
    ∃ θ : WittVector p Ω, g.eval θ = 0 ∧ θ.coeff 0 = a := by
  have := Arithmetic.VerschiebungFrobeniusExistsEqPowTheory.isAdicIdeal3 p (k := Ω)
  have := IsAdicComplete.henselianRing (WittVector p Ω) (Ideal.span {(p : WittVector p Ω)})
  have h1 : ∀ z : WittVector p Ω, z ∈ Ideal.span {(p : WittVector p Ω)} ↔ z.coeff 0 = 0 := by
    intro z
    rw [Ideal.mem_span_singleton, ← pow_one (p : WittVector p Ω), Arithmetic.VerschiebungFrobeniusExistsEqPowTheory.wittVectorIffCoeff_2]
    exact ⟨fun h => h 0 Nat.one_pos, fun h i hi => by rw [Nat.lt_one_iff.mp hi]; exact h⟩
  obtain ⟨θ, hθ, resAux_20⟩ := HenselianRing.is_henselian g hg (WittVector.teichmuller p a) (by
      rw [h1, powerSeriesEq, WittVector.teichmuller_coeff_zero]; exact ha) (by
      refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero (p := p) (k := Ω) _ ?_)
      rw [powerSeriesEq, WittVector.teichmuller_coeff_zero, ← Polynomial.derivative_map];
          exact hd)
  refine ⟨θ, hθ, ?_⟩
  have e : WittVector.constantCoeff (θ - WittVector.teichmuller p a) = 0 := (h1 _).1 resAux_20
  rw [map_sub, sub_eq_zero] at e
  exact e.trans (WittVector.teichmuller_coeff_zero p a)
end PrimeCharPCond_36
/-- 用外延性验证PrimeCharPCond_36。 -/
theorem wittVectorConstantCoeff : PrimeCharPCond_36 := by
  classical
  intro p _ Ω _ _ _ W hW hsep
  set w := W.map WittVector.constantCoeff
  have hNatDegreeEq_11 : w.natDegree = W.natDegree := hW.natDegree_map _
  have hcard : w.roots.toFinset.card = W.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
        IsAlgClosed.card_roots_eq_natDegree,
      hNatDegreeEq_11]
  let e : Fin W.natDegree ≃ w.roots.toFinset := (Finset.equivFinOfCardEq hcard).symm
  have oneLeExpExp : ∀ i, ∃ θ : WittVector p Ω, W.eval θ = 0 ∧ θ.coeff 0 = (e i : Ω) := by
    intro i
    have hm : (e i : Ω) ∈ w.roots := Multiset.mem_toFinset.1 (e i).2
    have ha : w.eval (e i : Ω) = 0 := (Polynomial.mem_roots (hW.map _).ne_zero).1 hm
    refine PrimeCharPCond_36.evalEqCoeff_3 W hW _ ha ?_
    have h2 := hsep.aeval_derivative_ne_zero (x := (e i : Ω))
        (by rwa [Polynomial.coe_aeval_eq_eval])
    rwa [Polynomial.coe_aeval_eq_eval] at h2
  choose Θ hΘ hFrame4 using oneLeExpExp
  have hinj : Function.Injective fun i => (Θ i).coeff 0 := by
    intro i j hij
    simp only [hFrame4] at hij
    exact e.injective (Subtype.ext hij)
  refine ⟨Θ, ?_, hinj⟩
  have hInjectiveEqCoeff : Function.Injective Θ := fun i j h => hinj (congrArg (fun t => t.coeff 0) h)
  have hle : Finset.univ.val.map Θ ≤ W.roots :=
    (Multiset.le_iff_subset (Multiset.Nodup.map hInjectiveEqCoeff Finset.univ.nodup)).2 fun t ht => by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ht
      exact (Polynomial.mem_roots hW.ne_zero).2 (hΘ i)
  have heq : Finset.univ.val.map Θ = W.roots :=
    Multiset.eq_of_le_of_card_le hle (by simpa using Polynomial.card_roots' W)
  have hMultisetEqNatDegree : Multiset.card W.roots = W.natDegree := by rw [← heq]; simp
  conv_lhs => rw [← Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hW hMultisetEqNatDegree]
  rw [← heq, Multiset.map_map]
  rfl
end Arithmetic.V.UniformlyEncardCond
end
end
end

/- P.M69979 -/
/- 研究哈塞导数的消失条件和多项式的加权次数。 -/
section
section
noncomputable section
namespace Arithmetic.V.UniformlyEncardCond
open APF Arithmetic.V Polynomial
namespace HasseDerivOneHasseDerivMapTheory
section Algebra
variable {S : Type} [CommRing S]
/-- 由mul_left_cancel推出乘积恒等式。 -/
theorem mulEq_623 {d w b t β coeffEqSign : S} {K : ℕ} (hD : IsUnit (d * w ^ K * b * t))
    (h : d * w ^ K * b * t * β = w ^ K * b * t * coeffEqSign) : d * β = coeffEqSign :=
  hD.mul_left_cancel (by linear_combination d * h)
/-- 改写后证明乘积恒等式。 -/
theorem mulEqPow_37 {d w b t u Z c P : S} {K j : ℕ} (hJLeK : j ≤ K)
    (hD : IsUnit (d * w ^ K * b * t))
    (hu : u * w = 1) (h : d * w ^ K * b * t * Z = w ^ (K - j) * b * t * c * P) : d * Z =
        c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w hJLeK
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination d * h - (d * b * t * c * P * w ^ (K - j)) * hq +
        (d * b * t * c * P * u ^ j) * hK)
/-- 改写后证明系数恒等式。 -/
theorem mulEqPow_39 {d w b' coeffEqSign t u Z c P : S} {K j : ℕ} (hJLeK : j ≤ K)
    (hD : IsUnit (d * w ^ K * (b' * coeffEqSign) * t)) (hu : u * w = 1)
    (h : d * w ^ K * (b' * coeffEqSign) * t * Z = d * w ^ (K - j) * b' * t * c * P) : coeffEqSign * Z =
        c * P * u ^ j := by
  have hK : w ^ (K - j) * w ^ j = w ^ K := pow_sub_mul_pow w hJLeK
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination coeffEqSign * h - (d * b' * coeffEqSign * t * c * P * w ^ (K - j)) * hq +
        (d * b' * coeffEqSign * t * c * P * u ^ j) * hK)
/-- 改写后证明幂恒等式。 -/
theorem zEqPow_2 {d w b t u Z g : S} {K e : ℕ} (hELeK : e ≤ K)
    (hD : IsUnit (d * w ^ K * b * t))
    (hu : u * w = 1) (h : d * w ^ K * b * t * Z = d * w ^ (K - e) * b * t * g) : Z = g * u ^ e := by
  have hK : w ^ (K - e) * w ^ e = w ^ K := pow_sub_mul_pow w hELeK
  have hq : (u * w) ^ e = 1 := by rw [hu, one_pow]
  exact hD.mul_left_cancel (by
    linear_combination h - (d * b * t * g * w ^ (K - e)) * hq + (d * b * t * g * u ^ e) * hK)
/-- 改写后证明幂为一。 -/
theorem powEqOne_20 {d w b t u Z : S} {K N m : ℕ} (hD : IsUnit (d * w ^ K * b * t))
    (hu : u * w = 1)
    (h : d * w ^ K * b * t * Z = d * w ^ K * b * (w ^ N) ^ m) : t * (u ^ N) ^ m * Z = 1 := by
  have hq : ((u * w) ^ N) ^ m = 1 := by rw [hu, one_pow, one_pow]
  exact hD.mul_left_cancel (by linear_combination (t * (u ^ N) ^ m) * h + (d * w ^ K * b * t) * hq)
/-- 由整数约束推出幂恒等式。 -/
theorem powEq_338 {a c u : S} {e : ℕ} (he : 0 < e) :
    a * c ^ (e - 1) * u ^ e = a * (c * u) ^ (e - 1) * u := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring
/-- 改写后证明幂恒等式。 -/
theorem powEq_318 {g w u : S} {e j N : ℕ} (hu : u * w = 1) (hN : e + j = N) :
    g * u ^ e = g * w ^ j * u ^ N := by
  subst hN
  have hq : (u * w) ^ j = 1 := by rw [hu, one_pow]
  linear_combination (-(g * u ^ e)) * hq
/-- 改写后证明和式恒等式。 -/
theorem rangeEq_92 (a : ℕ → S) (w s : S) (m : ℕ) (hs : s * w = 1) :
    (∑ k ∈ Finset.range (m + 1), a k * w ^ (m - k)) * s ^ m = ∑ k ∈ Finset.range (m + 1),
        a k * s ^ k := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : s ^ (m - k) * s ^ k = s ^ m := pow_sub_mul_pow s hk'
  have h2 : (s * w) ^ (m - k) = 1 := by rw [hs, one_pow]
  linear_combination (-(a k * w ^ (m - k))) * h1 + (a k * s ^ k) * h2
/-- 化简后证明求值恒等式。 -/
theorem mvP7 {ι A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B]
    (φ : A →+* B)
    (g : ι → A) (τ : MvPolynomial ι ℤ) : φ (MvPolynomial.aeval g τ) =
        MvPolynomial.aeval (φ ∘ g) τ := by
  have : φ.comp (MvPolynomial.aeval g).toRingHom = (MvPolynomial.aeval (φ ∘ g)).toRingHom :=
    MvPolynomial.ringHom_ext (fun r : ℤ => by simp) (fun i => by simp)
  exact RingHom.congr_fun this τ
end Algebra
/-- 由MvPolynomial.rename构造mvPId12。 -/
def mvPId12 (γ σ ν : Type) : MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ →+* MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (MvPolynomial.rename (Sum.map id (Sum.map id some))).toRingHom
variable {γ σ ν : Type}
/-- 由a.eval₂构造mvPolyAux_212。 -/
def mvPolyAux_212 (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  a.eval₂ (mvPId12 γ σ ν) (MvPolynomial.X (.inr (.inr none)))
/-- 化简后证明derivationAux_2恒等式。 -/
theorem derivationEq_64 {S : Type} [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S) :
    (derivationAux_2 c x).comp (mvPId12 γ σ ν) = derivationAux_2 c (x ∘ Sum.map id some) :=
  MvPolynomial.ringHom_ext (fun r => by simp [derivationAux_2, mvPId12])
    (fun i => by rcases i with g | l <;> simp [derivationAux_2, mvPId12])
/-- 改写后证明derivationAux_2恒等式。 -/
theorem derivationEq_65 {S : Type} [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S)
    (a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :
    derivationAux_2 c x (mvPolyAux_212 a) = (a.map (derivationAux_2 c (x ∘ Sum.map id some))).eval (x (.inr none)) := by
  rw [mvPolyAux_212, hom_eval₂, derivationEq_64, eval_map]
  congr 1
  simp [derivationAux_2]
/-- 由eval₂_C推出evalDerivation恒等式。 -/
theorem evalDerivationEqDerivation_2 {ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (a : MvPolynomial (γ ⊕ ι) ℤ) :
    evalDerivation c x 0 (C a) = derivationAux_2 c x a :=
  eval₂_C _ _
variable {ζ φ : Type} (𝒜 : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (M : ℕ) (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)
/-- 由mvPolyAux_212构造mvPolyAux_106。 -/
def mvPolyAux_106 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := mvPolyAux_212 (derivative 𝒜.W)
/-- 取eeA为𝒜.W.natDegree + M + 1。 -/
def eeA : ℕ := 𝒜.W.natDegree + M + 1
/-- 用幂运算定义mvPolyAux_218。 -/
def mvPolyAux_218 (j : Fin 𝒜.W.natDegree) : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  (-1) ^ (𝒜.W.natDegree - j) * mvPolyAux_212 (hasseDeriv (𝒜.W.natDegree - j) 𝒜.W) *
    mvPolyAux_212 𝒜.W ^ (𝒜.W.natDegree - j - 1)
/-- 逐点定义mvPolyAux_226。 -/
def mvPolyAux_226 : (MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ)[X] :=
  MvPolynomial.aeval (fun j => C (mvPolyAux_218 𝒜 j * mvPolyAux_106 𝒜 ^ (j : ℕ)) * X) τ
/-- 以求和定义mvPolyAux_213。 -/
def mvPolyAux_213 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  ∑ k ∈ Finset.range ((mvPolyAux_226 𝒜 τ).natDegree + 1),
    (mvPolyAux_226 𝒜 τ).coeff k * (mvPolyAux_106 𝒜 ^ 𝒜.W.natDegree) ^ ((mvPolyAux_226 𝒜 τ).natDegree - k)
/-- 逐点验证幂恒等式。 -/
theorem derivationEqMvPoly_4 {S : Type} [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S) {u : S}
    (hu : u * derivationAux_2 c x (mvPolyAux_106 𝒜) = 1) :
    derivationAux_2 c x (mvPolyAux_213 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (mvPolyAux_226 𝒜 τ).natDegree =
      MvPolynomial.aeval (fun j => derivationAux_2 c x
          (mvPolyAux_218 𝒜 j * mvPolyAux_106 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree) τ := by
  have hs : u ^ 𝒜.W.natDegree * derivationAux_2 c x (mvPolyAux_106 𝒜) ^ 𝒜.W.natDegree = 1 := by
    rw [← mul_pow, hu, one_pow]
  have h1 := mvP7 (eval₂RingHom (derivationAux_2 c x) (u ^ 𝒜.W.natDegree))
    (fun j => C (mvPolyAux_218 𝒜 j * mvPolyAux_106 𝒜 ^ (j : ℕ)) * X) τ
  simp only [coe_eval₂RingHom] at h1
  calc derivationAux_2 c x (mvPolyAux_213 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (mvPolyAux_226 𝒜 τ).natDegree
      = ∑ k ∈ Finset.range ((mvPolyAux_226 𝒜 τ).natDegree + 1),
          derivationAux_2 c x ((mvPolyAux_226 𝒜 τ).coeff k) * (u ^ 𝒜.W.natDegree) ^ k := by
        rw [mvPolyAux_213, map_sum]
        simp only [map_mul, map_pow]
        exact rangeEq_92 _ _ _ _ hs
    _ = (mvPolyAux_226 𝒜 τ).eval₂ (derivationAux_2 c x) (u ^ 𝒜.W.natDegree) := (eval₂_eq_sum_range _ _).symm
    _ = _ := by
        rw [mvPolyAux_226, h1]
        refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
        simp only [Function.comp_apply, eval₂_mul, eval₂_C, eval₂_X]
variable [Fintype φ]
/-- 以乘积定义mvPolyAux_285。 -/
def mvPolyAux_285 : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ := ∏ f, mvPolyAux_212 (𝒜.β f)
/-- 用幂运算定义valuationEqSubring。 -/
def valuationEqSubring : MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ :=
  mvPId12 γ σ ν 𝒜.D * mvPolyAux_106 𝒜 ^ eeA 𝒜 M * mvPolyAux_285 𝒜 * mvPolyAux_213 𝒜 τ
/-- 定义ackBd的取值规则。 -/
def ackBd (f : φ) : Base 𝒜.W.natDegree M ζ → MvPolynomial (γ ⊕ (σ ⊕ Option ν)) ℤ
  | .inl j => mvPId12 γ σ ν 𝒜.D * mvPolyAux_106 𝒜 ^ (eeA 𝒜 M - (𝒜.W.natDegree - j)) * mvPolyAux_285 𝒜 *
                mvPolyAux_213 𝒜 τ *
      mvPolyAux_218 𝒜 j
  | .inr (.inl (some i, j)) => mvPolyAux_106 𝒜 ^ (eeA 𝒜 M - j) * mvPolyAux_285 𝒜 * mvPolyAux_213 𝒜 τ *
      mvPolyAux_212 (hasseDeriv j (𝒜.z f i)) * (-mvPolyAux_212 𝒜.W) ^ (j : ℕ)
  | .inr (.inl (none, j)) => mvPId12 γ σ ν 𝒜.D * mvPolyAux_106 𝒜 ^ (eeA 𝒜 M - j) *
      (∏ g ∈ @Finset.erase _ (Classical.decEq φ) Finset.univ f, mvPolyAux_212 (𝒜.β g)) * mvPolyAux_213 𝒜 τ *
      mvPolyAux_212 (hasseDeriv j (𝒜.β f)) * (-mvPolyAux_212 𝒜.W) ^ (j : ℕ)
  | .inr (.inr ()) => mvPId12 γ σ ν 𝒜.D * mvPolyAux_106 𝒜 ^ eeA 𝒜 M * mvPolyAux_285 𝒜 *
      (mvPolyAux_106 𝒜 ^ 𝒜.W.natDegree) ^ (mvPolyAux_226 𝒜 τ).natDegree
/-- 用幂运算定义algMap。 -/
def algMap : UniformlyEncardCond γ (σ ⊕ Option ν) (Base 𝒜.W.natDegree M ζ) φ where
  D := valuationEqSubring 𝒜 M τ
  W := X
  z f w := C (ackBd 𝒜 M τ f w)
  β f := C (mvPolyAux_106 𝒜 ^ eeA 𝒜 M * mvPolyAux_285 𝒜 * mvPolyAux_213 𝒜 τ * mvPolyAux_212 (𝒜.β f))
  monic := monic_X
/-- 逐点验证ElimInrH。 -/
theorem valuesDsimp : ElimInrH 𝒜 M τ (algMap 𝒜 M τ) where
  trivial := rfl
  values := by
    intro S _ c x hD
    dsimp only
    have hD' : IsUnit (derivationAux_2 c x (valuationEqSubring 𝒜 M τ)) := hD
    simp only [valuationEqSubring, map_mul, map_pow] at hD'
    have hIsUnitOfMulIsUnitLeftEq := isUnit_of_mul_isUnit_left hD'
    have hDistBound_9 := isUnit_of_mul_isUnit_left hIsUnitOfMulIsUnitLeftEq
    have hb := isUnit_of_mul_isUnit_right hIsUnitOfMulIsUnitLeftEq
    have hd := isUnit_of_mul_isUnit_left hDistBound_9
    have hw := (isUnit_pow_iff (by unfold eeA; omega : eeA 𝒜 M ≠ 0)).mp
        (isUnit_of_mul_isUnit_right hDistBound_9)
    obtain ⟨u, hu⟩ := hw.exists_left_inv
    have htRank : ∀ a, (a.map (derivationAux_2 c (x ∘ Sum.map id some))).eval (x (.inr none)) =
        derivationAux_2 c x (mvPolyAux_212 a) :=
      fun a => (derivationEq_65 c x a).symm
    have hχ : ∀ q, derivationAux_2 c (x ∘ Sum.map id some) q = derivationAux_2 c x (mvPId12 γ σ ν q) :=
      fun q => (RingHom.congr_fun (derivationEq_64 c x) q).symm
    refine ⟨u, ?_, ?_, fun f => ?_⟩
    · rw [derivative_map, htRank]
      exact hu
    · rw [hχ]
      exact hd
    have hbf : IsUnit (derivationAux_2 c x (mvPolyAux_212 (𝒜.β f))) :=
      isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem (fun g => mvPolyAux_212 (𝒜.β g))
          (Finset.mem_univ f))) hb
    refine ⟨by rw [htRank]; exact hbf, fun β hβ => ?_, fun Z hZImpl => ?_⟩
    · have h : derivationAux_2 c x (valuationEqSubring 𝒜 M τ) * β =
          evalDerivation c x 0 (C (mvPolyAux_106 𝒜 ^ eeA 𝒜 M * mvPolyAux_285 𝒜 * mvPolyAux_213 𝒜 τ * mvPolyAux_212 (𝒜.β f))) := hβ
      rw [evalDerivationEqDerivation_2] at h
      simp only [valuationEqSubring, map_mul, map_pow] at h
      rw [hχ, htRank]
      exact mulEq_623 hD' h
    have h : ∀ w, derivationAux_2 c x (valuationEqSubring 𝒜 M τ) * Z w = derivationAux_2 c x (ackBd 𝒜 M τ f w) := fun w => by
      have h' : derivationAux_2 c x (valuationEqSubring 𝒜 M τ) * Z w = evalDerivation c x 0 (C (ackBd 𝒜 M τ f w)) := hZImpl w
      rwa [evalDerivationEqDerivation_2] at h'
    have hY : ∀ j : Fin 𝒜.W.natDegree,
        Z (.inl j) = derivationAux_2 c x (mvPolyAux_218 𝒜 j) * u ^ (𝒜.W.natDegree - j) := by
      intro j
      have hj := h (.inl j)
      simp only [ackBd, valuationEqSubring, map_mul, map_pow] at hj
      exact zEqPow_2 (by unfold eeA; omega) hD' hu hj
    refine ⟨fun j => ?_, fun i j => ?_, fun j => ?_, ?_⟩
    · have hAddLeN := j.isLt
      rw [hY j]
      simp only [hasseDeriv_map, htRank, mvPolyAux_218, map_mul, map_pow, map_neg, map_one]
      exact powEq_338 (by omega)
    · have hJLeM := j.isLt
      have hj := h (.inr (.inl (some i, j)))
      simp only [ackBd, valuationEqSubring, map_mul, map_pow, map_neg] at hj
      simp only [hasseDeriv_map, htRank, hχ]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact mulEqPow_37 (by unfold eeA; omega) hD' hu hj
    · have hJLeM := j.isLt
      have hsplit : derivationAux_2 c x (mvPolyAux_285 𝒜) =
          derivationAux_2 c x (∏ g ∈ @Finset.erase _ (Classical.decEq φ) Finset.univ f, mvPolyAux_212 (𝒜.β g)) *
            derivationAux_2 c x (mvPolyAux_212 (𝒜.β f)) := by
        let _ : DecidableEq φ := Classical.decEq φ
        rw [mvPolyAux_285, ← Finset.prod_erase_mul Finset.univ (fun g => mvPolyAux_212 (𝒜.β g))
            (Finset.mem_univ f), map_mul]
      have hj := h (.inr (.inl (none, j)))
      simp only [ackBd, valuationEqSubring, map_mul, map_pow, map_neg] at hj
      rw [hsplit] at hj
      have hD2Aux := hD'
      rw [hsplit] at hD2Aux
      simp only [hasseDeriv_map, htRank]
      rw [← neg_mul, mul_pow, ← mul_assoc]
      exact mulEqPow_39 (by unfold eeA; omega) hD2Aux hu hj
    · have hj := h (.inr (.inr ()))
      simp only [ackBd, valuationEqSubring, map_mul, map_pow] at hj
      have hτ : MvPolynomial.aeval (fun j => Z (.inl j)) τ =
          derivationAux_2 c x (mvPolyAux_213 𝒜 τ) * (u ^ 𝒜.W.natDegree) ^ (mvPolyAux_226 𝒜 τ).natDegree := by
        rw [derivationEqMvPoly_4 𝒜 τ c x hu]
        refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
        have hAddLeN := j.isLt
        rw [hY j, map_mul, map_pow]
        exact powEq_318 hu (by omega)
      rw [hτ]
      exact powEqOne_20 hD' hu hj
  ne_zero := by
    intro F _ c x
    dsimp only
    intro hD0 hW hW' hβ hτ
    show derivationAux_2 c x (valuationEqSubring 𝒜 M τ) ≠ 0
    have hw : derivationAux_2 c x (mvPolyAux_106 𝒜) ≠ 0 := by
      rw [mvPolyAux_106, derivationEq_65, ← derivative_map]
      exact hW'
    have hAlgebraMapCoeff : derivationAux_2 c x (mvPolyAux_212 𝒜.W) = 0 := by
      rw [derivationEq_65]
      exact hW
    obtain ⟨u, hu⟩ : ∃ u, u * derivationAux_2 c x (mvPolyAux_106 𝒜) = 1 := ⟨_, inv_mul_cancel₀ hw⟩
    have hd1Aux : mvPolyAux_212 (derivative 𝒜.W) = mvPolyAux_106 𝒜 := rfl
    have hY : ∀ j : Fin 𝒜.W.natDegree, derivationAux_2 c x
        (mvPolyAux_218 𝒜 j * mvPolyAux_106 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree =
        if (j : ℕ) + 1 = 𝒜.W.natDegree then -1 else 0 := by
      intro j
      have hAddLeN := j.isLt
      split_ifs with hj
      · have h1 : 𝒜.W.natDegree - (j : ℕ) = 1 := by omega
        have hp : u ^ 𝒜.W.natDegree = u ^ (j : ℕ) * u := by
          rw [← pow_succ]
          congr 1
          omega
        have hq : (u * derivationAux_2 c x (mvPolyAux_106 𝒜)) ^ ((j : ℕ) + 1) = 1 := by rw [hu, one_pow]
        simp only [mvPolyAux_218, h1, Nat.sub_self, pow_zero, pow_one, hasseDeriv_one, hd1Aux, map_mul,
            map_pow, map_neg,
          map_one, mul_one]
        linear_combination (-(derivationAux_2 c x (mvPolyAux_106 𝒜) * derivationAux_2 c x (mvPolyAux_106 𝒜) ^ (j : ℕ))) * hp - hq
      · have h1 : 𝒜.W.natDegree - (j : ℕ) - 1 ≠ 0 := by omega
        simp only [mvPolyAux_218, map_mul, map_pow, hAlgebraMapCoeff, zero_pow h1, mul_zero, zero_mul]
    have ht : derivationAux_2 c x (mvPolyAux_213 𝒜 τ) ≠ 0 := by
      intro h0
      have h2 := derivationEqMvPoly_4 𝒜 τ c x hu
      rw [h0, zero_mul] at h2
      apply hτ
      calc _ = MvPolynomial.aeval
            (fun j => derivationAux_2 c x (mvPolyAux_218 𝒜 j * mvPolyAux_106 𝒜 ^ (j : ℕ)) * u ^ 𝒜.W.natDegree) τ := by
            refine congrArg (MvPolynomial.aeval · τ) (funext fun j => ?_)
            exact (hY j).symm
        _ = 0 := h2.symm
    have hb : derivationAux_2 c x (mvPolyAux_285 𝒜) ≠ 0 := by
      rw [mvPolyAux_285, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun f _ => by rw [derivationEq_65]; exact hβ f
    have hd : derivationAux_2 c x (mvPId12 γ σ ν 𝒜.D) ≠ 0 := by
      rw [← RingHom.comp_apply, derivationEq_64]
      exact hD0
    simp only [valuationEqSubring, map_mul, map_pow]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd (pow_ne_zero _ hw)) hb) ht
end HasseDerivOneHasseDerivMapTheory
end Arithmetic.V.UniformlyEncardCond
end
end
end

/- P.M48137 -/
/- 研究哈塞导数的消失条件和多项式的加权次数。 -/
section
noncomputable section
namespace Arithmetic.LeadInlCarrier
open APF APF.PPM.WCP Arithmetic.V
/-- 逐点定义elimAux_46。 -/
def elimAux_46 {p : ℕ} {ι ζ φ S : Type} [CommRing S] (x : Pt p ι S) (Z : φ → Pt p ζ S)
    (β : φ → WittVector p S) : Pt p (ι ⊕ (φ × ζ ⊕ φ)) S :=
  Sum.elim x (Sum.elim (fun q => Z q.1 q.2) β)
variable {p : ℕ} [Fact p.Prime]
/-- 用外延性验证WittVector.truncate恒等式。 -/
private theorem wittIffCoeff {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have h' := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
    simpa only [WittVector.coeff_truncate] using h'
  · intro h
    apply TruncatedWittVector.ext
    intro i
    simpa only [WittVector.coeff_truncate] using h i i.2
/-- 化简后证明WittVector.map恒等式。 -/
private theorem wittVectorEqDerivation {γ ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (c : γ → WittVector p A) (x : ι → WittVector p A) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map f (derivationAux_2 c x P) =
      derivationAux_2 (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) P := by
  have h : (WittVector.map f).comp (derivationAux_2 c x) =
      derivationAux_2 (fun g => WittVector.map f (c g)) (fun l => WittVector.map f (x l)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [derivationAux_2]
    · intro v
      cases v <;> simp [derivationAux_2]
  exact RingHom.congr_fun h P
/-- 化简后证明WittVector.truncate恒等式。 -/
private theorem wittVectorEq_30 {γ ι S : Type} [CommRing S] (n : ℕ) (c : γ → WittVector p S)
    {x x' : ι → WittVector p S}
    (h : ∀ l, WittVector.truncate n (x l) = WittVector.truncate n (x' l))
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n (derivationAux_2 c x P) = WittVector.truncate n (derivationAux_2 c x' P) := by
  have e : (WittVector.truncate n).comp (derivationAux_2 c x) =
      (WittVector.truncate n).comp (derivationAux_2 c x') := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [derivationAux_2]
    · intro v
      cases v <;> simp [derivationAux_2, h]
  exact RingHom.congr_fun e P
/-- 改写后证明WittVector.truncate恒等式。 -/
private theorem wittVectorEq_35 {S : Type} [Field S] [CharP S p] (n : ℕ)
    {d d' a a' b b' : WittVector p S} (hd : d.coeff 0 ≠ 0)
    (hdd : WittVector.truncate n d = WittVector.truncate n d')
    (hb : WittVector.truncate n b = WittVector.truncate n b') (h : d * a = b) (h' : d' * a' = b') :
    WittVector.truncate n a = WittVector.truncate n a' := by
  have hu : IsUnit (WittVector.truncate n d) := (WittVector.isUnit_of_coeff_zero_ne_zero d hd).map _
  apply hu.mul_left_cancel
  rw [← map_mul, h, hb, ← h', map_mul, hdd]
/-- 用外延性验证WittVector.map恒等式。 -/
private theorem wittVectorEq_17 {K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] (f : B →ₐ[K] C) (w : WittVector p K) :
    WittVector.map (f : B →+* C) (WittVector.map (algebraMap K B) w) =
      WittVector.map (algebraMap K C) w := by
  apply WittVector.ext
  intro j
  simp [WittVector.map_coeff]
/-- 改写后证明WittVector.map恒等式。 -/
private theorem wittVectorEqDerivation_2 {γ ι K B C : Type} [CommRing K] [CommRing B] [CommRing C]
    [Algebra K B] [Algebra K C] (f : B →ₐ[K] C) (c : γ → WittVector p K)
    (x : ι → WittVector p B) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.map (f : B →+* C) (derivationAux_2 (fun g => WittVector.map (algebraMap K B) (c g)) x P) =
      derivationAux_2 (fun g => WittVector.map (algebraMap K C) (c g))
        (fun l => WittVector.map (f : B →+* C) (x l)) P := by
  rw [wittVectorEqDerivation]
  simp only [wittVectorEq_17]
/-- 改写后证明evalDerivation恒等式。 -/
private theorem evalDerivationEqDerivation {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : evalDerivation c x 0 a = derivationAux_2 c x (a.coeff 0) := by
  rw [evalDerivation, Polynomial.eval₂_at_zero]
omit [Fact p.Prime] in
/-- 逐点验证ev恒等式。 -/
private theorem evalId5L {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] (dep : ι → ℕ)
    {z z' : Pt p ι S} (h : ∀ l, ∀ j < dep l, (z l).coeff j = (z' l).coeff j) (Q : psIdl K dep) :
    ev K dep z Q = ev K dep z' Q := by
  have e : (fun v : inrE dep => (z v.1.1).coeff v.1.2) = fun v => (z' v.1.1).coeff v.1.2 :=
    funext fun v => h v.1.1 v.1.2 v.2
  simp only [ev, e]
/-- 用归纳法证明ev恒等式。 -/
private theorem aevalEq_11 {ι K B C : Type} [CommRing K] [CommRing B] [CommRing C] [Algebra K B]
    [Algebra K C] (dep : ι → ℕ) (f : B →ₐ[K] C) (z : Pt p ι B) (Q : psIdl K dep) :
    ev K dep (Pt.map (f : B →+* C) z) Q = f (ev K dep z Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [ev]
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P v hP =>
    rw [map_mul, map_mul, map_mul, hP]
    simp [ev, Pt.map, WittVector.map_coeff]
omit [Fact p.Prime] in
/-- 由aeval_X推出ev恒等式。 -/
private theorem depEqCoeff {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S] (dep : ι → ℕ)
    (z : Pt p ι S) (v : inrE dep) : ev K dep z (MvPolynomial.X v) = (z v.1.1).coeff v.1.2 :=
  MvPolynomial.aeval_X _ _
omit [Fact p.Prime] in
/-- 逐点验证ev恒等式。 -/
private theorem depEqQ {ι K : Type} [CommRing K] (dep : ι → ℕ) (Q : psIdl K dep) :
    ev K dep (aevalId p dep K) Q = Q := by
  have h : (fun v : inrE dep => (aevalId p dep K v.1.1).coeff v.1.2) = MvPolynomial.X := by
    funext v
    simp only [aevalId, WittVector.coeff_mk, v.2, ↓reduceDIte, Prod.mk.eta]
    rfl
  simp only [ev, h, MvPolynomial.aeval_X_left_apply]
/-- 改写后证明WittVector.truncate恒等式。 -/
private theorem wittVectorEq_24 {γ ι : Type} (n : ℕ) (c : γ → WittVector p (ResGeo.PFC p))
    {S : Type} [CommRing S] [Algebra (ResGeo.PFC p) S] (x : Pt p ι S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    WittVector.truncate n
        (derivationAux_2 (fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (ev (ResGeo.PFC p) (fun _ : ι => n) x : _ →+* S)
        (derivationAux_2
          (fun g => WittVector.map
            (algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : ι => n)) (c g))
          (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) P)) := by
  rw [wittVectorEqDerivation_2]
  apply wittVectorEq_30
  intro l
  rw [wittIffCoeff]
  intro j hj
  simp only [aevalId, WittVector.map_coeff, WittVector.coeff_mk, hj, ↓reduceDIte,
    RingHom.coe_coe]
  exact (depEqCoeff (K := ResGeo.PFC p) (fun _ : ι => n) x ⟨(l, j), hj⟩).symm
/-- 逐点验证Pt.map恒等式。 -/
private theorem elimEq_41 {ι ζ φ A B : Type} [CommRing A] [CommRing B] (g : A →+* B)
    (x : Pt p ι A) (Z : φ → Pt p ζ A) (β : φ → WittVector p A) :
    Pt.map g (elimAux_46 x Z β) =
      elimAux_46 (Pt.map g x) (fun f => Pt.map g (Z f)) (fun f => WittVector.map g (β f)) := by
  funext l
  rcases l with l | (⟨f, i⟩ | f) <;> rfl
/-- 分情形证明Field等条件至少一项成立。 -/
theorem wittVectorNeDerivation {γ σ ν ζ φ : Type} (ℬ : UniformlyEncardCond γ (σ ⊕ ν) ζ φ) (hW : ℬ.W = Polynomial.X)
    (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) (c : γ → WittVector p (ResGeo.PFC p)) :
    (∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (ResGeo.PFC p) S] (x : Pt p (σ ⊕ ν) S),
      (derivationAux_2 (fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c g)) x ℬ.D).coeff 0 = 0) ∨
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra (ResGeo.PFC p) Ω)
      (x₀ : Pt p (σ ⊕ ν) Ω) (Z₀ : φ → Pt p ζ Ω) (β₀ : φ → WittVector p Ω),
      Function.Injective (ev (ResGeo.PFC p) (fun _ : σ ⊕ ν => n) x₀) ∧
      (derivationAux_2 (fun g => WittVector.map (algebraMap (ResGeo.PFC p) Ω) (c g)) x₀ ℬ.D).coeff 0 ≠
        0 ∧
      (∀ f i, derivationAux_2 (fun g => WittVector.map (algebraMap (ResGeo.PFC p) Ω) (c g)) x₀ ℬ.D *
          Z₀ f i =
        evalDerivation (fun g => WittVector.map (algebraMap (ResGeo.PFC p) Ω) (c g)) x₀ 0
          (ℬ.z f i)) ∧
      (∀ f, derivationAux_2 (fun g => WittVector.map (algebraMap (ResGeo.PFC p) Ω) (c g)) x₀ ℬ.D *
          β₀ f =
        evalDerivation (fun g => WittVector.map (algebraMap (ResGeo.PFC p) Ω) (c g)) x₀ 0 (ℬ.β f)) ∧
      ∀ G : psIdl (ResGeo.PFC p) (fun _ : (σ ⊕ ν) ⊕ (φ × ζ ⊕ φ) => n),
        ev (ResGeo.PFC p) _ (elimAux_46 x₀ Z₀ β₀) G = 0 →
        ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (ResGeo.PFC p) S]
          (x : Pt p (σ ⊕ ν) S) (Θ : WittVector p S) (Z : φ → Pt p ζ S) (β : φ → WittVector p S),
          let c' := fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c g)
          (derivationAux_2 c' x ℬ.D).coeff 0 ≠ 0 → evalDerivation c' x Θ ℬ.W = 0 →
          (∀ f i, derivationAux_2 c' x ℬ.D * Z f i = evalDerivation c' x Θ (ℬ.z f i)) →
          (∀ f, derivationAux_2 c' x ℬ.D * β f = evalDerivation c' x Θ (ℬ.β f)) →
          ev (ResGeo.PFC p) _ (elimAux_46 x Z β) G = 0 := by
  classical
  obtain ⟨logDetGt, hdU⟩ : ∃ d : psIdl (ResGeo.PFC p) (fun _ : σ ⊕ ν => n),
      (derivationAux_2
        (fun g => WittVector.map
          (algebraMap (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : σ ⊕ ν => n)) (c g))
        (aevalId p (fun _ : σ ⊕ ν => n) (ResGeo.PFC p)) ℬ.D).coeff 0 = d := ⟨_, rfl⟩
  have hD0 : ∀ (S : Type) [CommRing S] [Algebra (ResGeo.PFC p) S] (x : Pt p (σ ⊕ ν) S),
      (derivationAux_2 (fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c g)) x ℬ.D).coeff 0 =
        ev (ResGeo.PFC p) (fun _ : σ ⊕ ν => n) x logDetGt := by
    intro S _ _ x
    rw [wittIffCoeff.1 (wittVectorEq_24 n c x ℬ.D) 0 hn, WittVector.map_coeff, hdU]
    rfl
  by_cases h0 : logDetGt = 0
  · left
    intro S _ _ _ x
    rw [hD0 S x, h0, map_zero]
  right
  have hpowA := powers_le_nonZeroDivisors_of_noZeroDivisors h0
  have : IsDomain (Localization.Away logDetGt) := IsLocalization.isDomain_localization hpowA
  have : CharP (Localization.Away logDetGt) p :=
    charP_of_injective_algebraMap (algebraMap (ResGeo.PFC p) (Localization.Away logDetGt)).injective p
  let i₀ := IsScalarTower.toAlgHom (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : σ ⊕ ν => n)
    (Localization.Away logDetGt)
  have hi₀ : Function.Injective i₀ := by
    simpa [i₀, IsScalarTower.coe_toAlgHom'] using
      IsLocalization.injective (Localization.Away logDetGt) hpowA
  let x₀ : Pt p (σ ⊕ ν) (Localization.Away logDetGt) :=
    Pt.map (i₀ : _ →+* _) (aevalId p (fun _ : σ ⊕ ν => n) (ResGeo.PFC p))
  let c₀ := fun g => WittVector.map (algebraMap (ResGeo.PFC p) (Localization.Away logDetGt)) (c g)
  have hDerivationEq : (derivationAux_2 c₀ x₀ ℬ.D).coeff 0 = i₀ logDetGt := by
    have e := congrArg (fun w => WittVector.coeff w 0)
      (wittVectorEqDerivation_2 i₀ c (aevalId p (fun _ : σ ⊕ ν => n) (ResGeo.PFC p)) ℬ.D)
    simp only [WittVector.map_coeff] at e
    rw [hdU] at e
    exact e.symm
  have hu : IsUnit (i₀ logDetGt) := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away logDetGt) logDetGt
  let u := WittVector.mkUnit (a := hu.unit) (A := derivationAux_2 c₀ x₀ ℬ.D)
    (by rw [hDerivationEq, IsUnit.unit_spec])
  have hu' : (u : WittVector p (Localization.Away logDetGt)) = derivationAux_2 c₀ x₀ ℬ.D :=
    WittVector.coe_mkUnit _
  let Z₀ : φ → Pt p ζ (Localization.Away logDetGt) := fun f i =>
    ↑u⁻¹ * derivationAux_2 c₀ x₀ ((ℬ.z f i).coeff 0)
  let β₀ : φ → WittVector p (Localization.Away logDetGt) := fun f =>
    ↑u⁻¹ * derivationAux_2 c₀ x₀ ((ℬ.β f).coeff 0)
  have dependsOnAux_13 : ∀ f i, derivationAux_2 c₀ x₀ ℬ.D * Z₀ f i = derivationAux_2 c₀ x₀ ((ℬ.z f i).coeff 0) := fun f i => by
    rw [← hu', Units.mul_inv_cancel_left]
  have hβ₀ : ∀ f, derivationAux_2 c₀ x₀ ℬ.D * β₀ f = derivationAux_2 c₀ x₀ ((ℬ.β f).coeff 0) := fun f => by
    rw [← hu', Units.mul_inv_cancel_left]
  let Ω₀ := AlgebraicClosure (FractionRing (Localization.Away logDetGt))
  let ι₀ : Localization.Away logDetGt →+* Ω₀ := (algebraMap (FractionRing (Localization.Away logDetGt)) Ω₀).comp
    (algebraMap (Localization.Away logDetGt) (FractionRing (Localization.Away logDetGt)))
  have hInjectiveEqAlgebraMap_2 : Function.Injective ι₀ :=
    (algebraMap (FractionRing (Localization.Away logDetGt)) Ω₀).injective.comp
      (IsFractionRing.injective (Localization.Away logDetGt) (FractionRing (Localization.Away logDetGt)))
  let alg : Algebra (ResGeo.PFC p) Ω₀ :=
    (ι₀.comp (algebraMap (ResGeo.PFC p) (Localization.Away logDetGt))).toAlgebra
  let j₀ : Localization.Away logDetGt →ₐ[ResGeo.PFC p] Ω₀ := { ι₀ with commutes' := fun _ => rfl }
  have hMulLeAdd : Function.Injective j₀ := hInjectiveEqAlgebraMap_2
  have hSpecNeWittVector : ∀ P, derivationAux_2 (fun g => WittVector.map (algebraMap (ResGeo.PFC p) Ω₀) (c g))
      (Pt.map (j₀ : _ →+* Ω₀) x₀) P = WittVector.map (j₀ : _ →+* Ω₀) (derivationAux_2 c₀ x₀ P) :=
    fun P => (wittVectorEqDerivation_2 j₀ c x₀ P).symm
  have htRank : ∀ Q, ev (ResGeo.PFC p) (fun _ : σ ⊕ ν => n) (Pt.map (j₀ : _ →+* Ω₀) x₀) Q =
      j₀ (i₀ Q) := by
    intro Q
    rw [aevalEq_11]
    change j₀ (ev _ _ (Pt.map (i₀ : _ →+* _) (aevalId p (fun _ : σ ⊕ ν => n) (ResGeo.PFC p))) Q) = _
    rw [aevalEq_11, depEqQ]
  refine ⟨Ω₀, inferInstance, inferInstance, alg, Pt.map (j₀ : _ →+* Ω₀) x₀,
    fun f => Pt.map (j₀ : _ →+* Ω₀) (Z₀ f), fun f => WittVector.map (j₀ : _ →+* Ω₀) (β₀ f),
    ?_, ?_, ?_, ?_, ?_⟩
  · exact fun a b hab => hi₀ (hMulLeAdd ((htRank a).symm.trans (hab.trans (htRank b))))
  · rw [hSpecNeWittVector, WittVector.map_coeff, hDerivationEq]
    intro h
    exact hu.ne_zero (hMulLeAdd (h.trans (map_zero j₀).symm))
  · intro f i
    rw [evalDerivationEqDerivation, hSpecNeWittVector, hSpecNeWittVector, ← dependsOnAux_13 f i, map_mul]
    rfl
  · intro f
    rw [evalDerivationEqDerivation, hSpecNeWittVector, hSpecNeWittVector, ← hβ₀ f, map_mul]
  intro G hG
  have hE : ev (ResGeo.PFC p) _ (elimAux_46 x₀ Z₀ β₀) G = 0 := by
    apply hMulLeAdd
    rw [map_zero, ← aevalEq_11, elimEq_41]
    exact hG
  intro S _ _ _ x Θ Z β
  dsimp only
  intro hD hMonic hZImpl hβ
  have hΘ : Θ = 0 := by rwa [hW, evalDerivation, Polynomial.eval₂_X] at hMonic
  subst hΘ
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (ResGeo.PFC p) S).injective p
  let hMap_299 := ev (ResGeo.PFC p) (fun _ : σ ⊕ ν => n) x
  have hφ : hMap_299 logDetGt ≠ 0 := fun h => hD ((hD0 S x).trans h)
  let ψ : Localization.Away logDetGt →+* S :=
    IsLocalization.lift (M := Submonoid.powers logDetGt) (g := (hMap_299 : _ →+* S)) fun t => by
      obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff _ _).1 t.2
      rw [← hm, map_pow]
      exact (Ne.isUnit hφ).pow m
  have hψ : ∀ a, ψ (algebraMap _ (Localization.Away logDetGt) a) = hMap_299 a := fun a =>
    IsLocalization.lift_eq _ a
  have finsuppSingle_55 : ∀ r, ψ (algebraMap (ResGeo.PFC p) (Localization.Away logDetGt) r) =
      algebraMap (ResGeo.PFC p) S r := by
    intro r
    rw [IsScalarTower.algebraMap_apply (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : σ ⊕ ν => n),
      hψ]
    exact hMap_299.commutes r
  let hMap_302 : Localization.Away logDetGt →ₐ[ResGeo.PFC p] S := { ψ with commutes' := finsuppSingle_55 }
  have hx : ∀ l,
      WittVector.truncate n (x l) = WittVector.truncate n (Pt.map (hMap_302 : _ →+* S) x₀ l) := by
    intro l
    rw [wittIffCoeff]
    intro j hj
    have hu : (aevalId p (fun _ : σ ⊕ ν => n) (ResGeo.PFC p) l).coeff j =
        MvPolynomial.X ⟨(l, j), hj⟩ := by
      simp [aevalId, hj]
    change _ = hMap_302 (i₀ ((aevalId p (fun _ : σ ⊕ ν => n) (ResGeo.PFC p) l).coeff j))
    rw [hu]
    exact ((hψ (MvPolynomial.X ⟨(l, j), hj⟩)).trans
      (depEqCoeff (K := ResGeo.PFC p) (fun _ : σ ⊕ ν => n) x ⟨(l, j), hj⟩)).symm
  have hmapS : ∀ P, derivationAux_2 (fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c g))
      (Pt.map (hMap_302 : _ →+* S) x₀) P = WittVector.map (hMap_302 : _ →+* S) (derivationAux_2 c₀ x₀ P) :=
    fun P => (wittVectorEqDerivation_2 hMap_302 c x₀ P).symm
  have htrAux : ∀ P, WittVector.truncate n
      (derivationAux_2 (fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c g)) x P) =
      WittVector.truncate n (WittVector.map (hMap_302 : _ →+* S) (derivationAux_2 c₀ x₀ P)) := by
    intro P
    rw [← hmapS]
    exact wittVectorEq_30 n _ hx P
  have hZS : ∀ f i, WittVector.truncate n (Z f i) =
      WittVector.truncate n (WittVector.map (hMap_302 : _ →+* S) (Z₀ f i)) := by
    intro f i
    have h' : WittVector.map (hMap_302 : _ →+* S) (derivationAux_2 c₀ x₀ ℬ.D) *
        WittVector.map (hMap_302 : _ →+* S) (Z₀ f i) =
        WittVector.map (hMap_302 : _ →+* S) (derivationAux_2 c₀ x₀ ((ℬ.z f i).coeff 0)) := by
      rw [← map_mul, dependsOnAux_13 f i]
    exact wittVectorEq_35 n hD (htrAux ℬ.D) (htrAux _) ((hZImpl f i).trans (evalDerivationEqDerivation _ _ _)) h'
  have hWittVecE : ∀ f, WittVector.truncate n (β f) =
      WittVector.truncate n (WittVector.map (hMap_302 : _ →+* S) (β₀ f)) := by
    intro f
    have h' : WittVector.map (hMap_302 : _ →+* S) (derivationAux_2 c₀ x₀ ℬ.D) *
        WittVector.map (hMap_302 : _ →+* S) (β₀ f) =
        WittVector.map (hMap_302 : _ →+* S) (derivationAux_2 c₀ x₀ ((ℬ.β f).coeff 0)) := by
      rw [← map_mul, hβ₀ f]
    exact wittVectorEq_35 n hD (htrAux ℬ.D) (htrAux _) ((hβ f).trans (evalDerivationEqDerivation _ _ _)) h'
  have e := congrArg hMap_302 hE
  rw [map_zero, ← aevalEq_11, elimEq_41] at e
  rw [← e]
  refine evalId5L (K := ResGeo.PFC p) _ (fun l j hj => ?_) G
  rcases l with l | (⟨f, i⟩ | f)
  · exact wittIffCoeff.1 (hx l) j hj
  · exact wittIffCoeff.1 (hZS f i) j hj
  · exact wittIffCoeff.1 (hWittVecE f) j hj
end Arithmetic.LeadInlCarrier
end
end

/- P.M03253 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam.PrimeCharPCond_7
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.submoduleMatrix.Core (rowAux)
open Fintype (card)
section Helpers
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
omit [Fact p.Prime] in
/-- 由aeval_X推出degNeEval恒等式。 -/
lemma sumEq_35 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S)
    (v : inrE fun _ : ι => m + 1) :
    degNeEval p m J (X v) = ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩ :=
  MvPolynomial.aeval_X _ _
omit [Fact p.Prime] in
/-- 由aeval_C推出和式恒等式。 -/
lemma coeffEqZero_3 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (s : S) :
    degNeEval p m J (C s : psIdl S fun _ : ι => m + 1) = C s :=
  MvPolynomial.aeval_C _ _
/-- 改写后证明degNeEval恒等式。 -/
lemma sumEq_25 {ι κ μ S : Type} [Fintype κ] [Fintype μ] [CommRing S] [CharP S p]
    (J : ι → κ → S) (B : κ → μ → S) (P : psIdl S fun _ : ι => m + 1) :
    degNeEval p m B (degNeEval p m J P) = degNeEval p m (fun l a => ∑ k, J l k * B k a) P := by
  have : ExpChar S p := ExpChar.prime (Fact.out)
  have h : (degNeEval p m B).comp (degNeEval p m J) = degNeEval p m (fun l a => ∑ k, J l k * B k a) := by
    apply MvPolynomial.algHom_ext
    intro v
    rw [AlgHom.comp_apply, sumEq_35, sumEq_35, map_sum]
    simp only [map_mul, coeffEqZero_3, sum_pow_char_pow, mul_pow, map_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    erw [sumEq_35]
    simp only [Finset.mul_sum]
  exact congrArg (fun φ => φ P) h
omit [Fact p.Prime] in
/-- 化简后证明degNeEval恒等式。 -/
lemma mvPolyEq_28 {ι κ S S' : Type} [Fintype κ] [CommRing S] [CommRing S'] (f : S →+* S')
    (J : ι → κ → S) (P : psIdl S fun _ : ι => m + 1) :
    (degNeEval p m J P).map f = degNeEval p m (fun l k => f (J l k)) (P.map f) := by
  have h : (MvPolynomial.map f).comp (degNeEval p m J).toRingHom =
      (degNeEval p m (fun l k => f (J l k))).toRingHom.comp (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext
    · intro s
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coeffEqZero_3,
        MvPolynomial.map_C]
    · intro v
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, sumEq_35,
        MvPolynomial.map_X, map_sum, map_mul, MvPolynomial.map_C, map_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact congrArg _ (MvPolynomial.map_X _ _)
  exact congrArg (fun φ => φ P) h
/-- 改写后证明ev恒等式。 -/
lemma sfE {ι K S S' : Type} [CommRing K] [CommRing S] [CommRing S'] [Algebra K S]
    [Algebra K S'] {dep : ι → ℕ} (f : S →ₐ[K] S') (z : Pt p ι S) (Q : psIdl K dep) :
    f (ev K dep z Q) = ev K dep (Pt.map (f : S →+* S') z) Q := by
  simp only [APF.PPM.WCP.ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1
/-- 逐点验证shift恒等式。 -/
lemma shiftEqAlgebraMap {ι K S S' : Type} [Field K] [CommRing S] [CommRing S'] [Algebra K S]
    [Algebra K S'] (f : S →ₐ[K] S') (x : Pt p ι S) (Q : MatCoeffCarrier K (m + 1) ι) :
    (shift p m x Q).map (f : S →+* S') = shift p m (Pt.map (f : S →+* S') x) Q := by
  have h := sfE (MvPolynomial.mapAlgHom (σ := inrE fun _ : ι => m + 1) f)
    (Pt.map (C : S →+* psIdl S fun _ : ι => m + 1) x + aevalId p _ S) Q
  rw [MvPolynomial.mapAlgHom_apply] at h
  have hz : Pt.map ((MvPolynomial.mapAlgHom (σ := inrE fun _ : ι => m + 1) f :
      psIdl S (fun _ : ι => m + 1) →ₐ[K] psIdl S' fun _ : ι => m + 1) :
      psIdl S (fun _ : ι => m + 1) →+* psIdl S' fun _ : ι => m + 1)
      (Pt.map (C : S →+* psIdl S fun _ : ι => m + 1) x + aevalId p _ S) =
      Pt.map (C : S' →+* psIdl S' fun _ : ι => m + 1) (Pt.map (f : S →+* S') x) + aevalId p _ S' := by
    funext l
    simp only [Pt.map, Pi.add_apply, map_add]
    congr 1
    · refine WittVector.ext fun j => ?_
      simp [WittVector.map_coeff]
    · refine WittVector.ext fun j => ?_
      simp only [WittVector.map_coeff, APF.PPM.WCP.aevalId, WittVector.coeff_mk]
      split_ifs
      · exact MvPolynomial.map_X _ _
      · simp
  unfold shift
  rw [h, hz]
omit [Fact p.Prime] in
/-- 用外延性验证zRange恒等式。 -/
lemma coeffMapCoeffWeightedHomogEq {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (w : ℕ)
    (P : psIdl S fun _ : ι => m + 1) : (zRange p m w P).map f = zRange p m w (P.map f) := by
  classical
  ext a
  simp only [zRange, coeff_map, coeff_weightedHomogeneousComponent]
  split_ifs <;> simp
omit [Fact p.Prime] in
/-- 由ha推出HermiteH。 -/
lemma subE7 {ι S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {w : ℕ}
    {P : psIdl S fun _ : ι => m + 1} (h : HermiteH p m w P) : HermiteH p m w (P.map f) :=
  fun a ha => h a (support_map_subset f P ha)
/-- 用外延性验证shift恒等式。 -/
lemma shiftEq_4 {ι K S : Type} [Field K] [CommRing S] [Algebra K S] {x y : Pt p ι S}
    (h : ∀ l, ∀ j < m + 1, (x l).coeff j = (y l).coeff j) (Q : MatCoeffCarrier K (m + 1) ι) :
    shift p m x Q = shift p m y Q := by
  unfold shift
  congr 1
  apply APF.PPM.WCP.evalId5L
  intro l
  simp only [Pi.add_apply, map_add]
  congr 1
  ext i
  simp only [Pt.map, WittVector.coeff_truncate, WittVector.map_coeff]
  rw [h l i i.2]
omit [Fact p.Prime] in
/-- 化简后证明系数恒等式。 -/
lemma evalEqInr {ι S : Type} [CommRing S] (v : inrE fun _ : ι => m + 1) :
    (APF.PPM.WCP.aevalId p (fun _ : ι => m + 1) S v.1.1).coeff v.1.2 = X v := by
  unfold APF.PPM.WCP.aevalId
  simp only [WittVector.coeff_mk, v.2, ↓reduceDIte]
  rfl
omit [Fact p.Prime] in
/-- 改写后证明和式恒等式。 -/
lemma depEqMonom {ι K S : Type} [Field K] [CommRing S] [Algebra K S]
    (I : ProjH fun _ : ι => m + 1) :
    ev K _ (aevalId p (fun _ : ι => m + 1) S) (monomial I (1 : K)) = monomial I 1 := by
  rw [APF.PPM.WCP.ev, aeval_monomial, monomial_eq, map_one, one_mul, C_1, one_mul]
  refine Finset.prod_congr rfl fun v _ => ?_
  exact congrArg (· ^ I v) (evalEqInr (p := p) v)
/-- 改写后证明系数恒等式。 -/
lemma mvPolyEqCoeff_2 {ι K S : Type} [Field K] [CommRing S] [Algebra K S] (x : Pt p ι S)
    (Q : MatCoeffCarrier K (m + 1) ι) (a : ProjH fun _ : ι => m + 1) :
    (shift p m x Q).coeff a = ev K _ x (D p K a Q) := by
  classical
  have key := eval10 (Pt.map (C : S →+* psIdl S fun _ : ι => m + 1) x) (aevalId p _ S) Q
    (subset_refl _)
  have hC : ∀ I, ev K _ (Pt.map (C : S →+* psIdl S fun _ : ι => m + 1) x) (D p K I Q) =
      C (ev K _ x (D p K I Q)) := by
    intro I
    simp only [APF.PPM.WCP.ev]
    rw [← MvPolynomial.algebraMap_eq, ← aeval_algebraMap_apply]
    congr 1
  rw [shift, key, coeff_sum]
  simp_rw [hC, depEqMonom, coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    rw [pderiv2, h, map_zero]
/-- 改写后证明所需的b存在。 -/
lemma supportBound_5 {ι K S : Type} [Field K] [CommRing S] [Algebra K S] [DecidableEq ι]
    (x : Pt p ι S) (Q : MatCoeffCarrier K (m + 1) ι) :
    ∀ a ∈ (shift p m x Q).support, ∃ b ∈ Q.support, ∀ l, domDeg p a l ≤ domDeg p b l := by
  intro a ha
  rw [mem_support_iff, mvPolyEqCoeff_2] at ha
  have hD : D p K a Q ≠ 0 := fun h => ha (by rw [h, map_zero])
  obtain ⟨a', ha'⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hD)
  obtain ⟨b, hb, hbt⟩ := add12 ha'
  exact ⟨b, hb, fun l => by rw [hbt, Pi.add_apply]; exact Nat.le_add_left _ _⟩
/-- 逐点验证系数恒等式。 -/
lemma coeffEqConstantCoeff_5 {ι K : Type} [Field K] (Q : MatCoeffCarrier K (m + 1) ι)
    (a : ProjH fun _ : ι => m + 1) : Q.coeff a = constantCoeff (D p K a Q) := by
  have h1 : shift p m (0 : Pt p ι K) Q = Q := by
    have h0 : Pt.map (C : K →+* psIdl K fun _ : ι => m + 1) (0 : Pt p ι K) + aevalId p _ K =
        aevalId p _ K := by
      funext l
      simp [Pt.map]
    rw [shift, h0]
    conv_rhs => rw [← AlgHom.id_apply (R := K) Q, ← aeval_X_left]
    simp only [APF.PPM.WCP.ev]
    congr 2
    funext v
    exact evalEqInr v
  have h2 := mvPolyEqCoeff_2 (p := p) (m := m) (0 : Pt p ι K) Q a
  rw [h1] at h2
  rw [h2]
  simp only [APF.PPM.WCP.ev, WittVector.zero_coeff, Pi.zero_apply]
  rw [← eval_zero, ← coe_aeval_eq_eval]
  rfl
omit [Fact p.Prime] in
/-- 分情形证明幂的上界。 -/
lemma xBound {ι : Type} [DecidableEq ι] (a : ProjH fun _ : ι => m + 1)
    (v : inrE fun _ : ι => m + 1) : a v * p ^ v.1.2 ≤ domDeg p a v.1.1 := by
  classical
  rw [domDeg, Finsupp.weight_apply, Finsupp.sum]
  by_cases hvAux : v ∈ a.support
  · refine le_trans ?_ (Finset.single_le_sum (f := fun u => a u • (if u.1.1 = v.1.1 then
      p ^ u.1.2 else 0)) (fun _ _ => Nat.zero_le _) hvAux)
    simp
  · rw [Finsupp.notMem_support_iff.mp hvAux, zero_mul]
    exact Nat.zero_le _
/-- 用反证法证明所需的w存在。 -/
lemma shiftNeZero {ι K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (x : Pt p ι Ω)
    (Q : MatCoeffCarrier K (m + 1) ι) (hQ : Q ≠ 0) :
    ∃ w, HermiteH p m w (shift p m x Q) ∧ zRange p m w (shift p m x Q) ≠ 0 := by
  classical
  have hNeA : shift p m x Q ≠ 0 := by
    have hs : Q.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hQ)
    obtain ⟨t, ht⟩ := Finset.exists_maximal (hs.image (domDeg p))
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp ht.1
    have hsupp : ∀ a' ∈ (D p K I Q).support, a' = 0 := by
      intro a' ha'
      obtain ⟨b, hb, hbt⟩ := add12 ha'
      have hle : domDeg p I ≤ domDeg p b := fun l => by rw [hbt, Pi.add_apply]; exact Nat.le_add_left _ _
      have hgeAux := ht.2 (Finset.mem_image_of_mem _ hb) hle
      have hz : ∀ l, domDeg p a' l = 0 := by
        intro l
        have h1 := hgeAux l
        rw [hbt, Pi.add_apply] at h1
        exact Nat.le_zero.mp (add_le_iff_nonpos_left.mp h1)
      ext v
      by_contra hvAux
      have h1 := xBound (p := p) a' v
      rw [hz] at h1
      have : 0 < a' v * p ^ v.1.2 :=
        Nat.mul_pos (Nat.pos_of_ne_zero hvAux) (pow_pos (Fact.out : p.Prime).pos _)
      simp only [Finsupp.coe_zero, Pi.zero_apply] at hvAux
      omega
    have nextCoeffAux : D p K I Q = C (Q.coeff I) := by
      ext a
      rw [coeff_C]
      split_ifs with h
      · subst h
        rw [coeffEqConstantCoeff_5 (p := p) (m := m) Q I, constantCoeff_eq]
      · by_contra hc
        exact h (hsupp a (mem_support_iff.mpr hc)).symm
    intro h0
    have h1 : (shift p m x Q).coeff I = 0 := by rw [h0, hahnEqPS]
    rw [mvPolyEqCoeff_2, nextCoeffAux] at h1
    simp only [APF.PPM.WCP.ev, aeval_C] at h1
    exact (mem_support_iff.mp hI) ((map_eq_zero_iff _ (algebraMap K Ω).injective).mp h1)
  have hs : (shift p m x Q).support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hNeA)
  obtain ⟨a₀, ha₀, hminAux⟩ := (shift p m x Q).support.exists_min_image
    (Finsupp.weight (fun v : inrE (fun _ : ι => m + 1) => depAux_2 p m v.1.2)) hs
  refine ⟨Finsupp.weight (fun v : inrE (fun _ : ι => m + 1) => depAux_2 p m v.1.2) a₀,
    fun a ha => hminAux a ha, fun h => ?_⟩
  have h1 := congrArg (fun F : psIdl Ω (fun _ : ι => m + 1) => F.coeff a₀) h
  simp only [hahnEqPS] at h1
  rw [zRange, coeff_weightedHomogeneousComponent] at h1
  simp only [↓reduceIte] at h1
  exact mem_support_iff.mp ha₀ h1
omit [Fact p.Prime] in
/-- 改写后证明属于domDeg。 -/
lemma sumEqFinsupp_2 {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (a : ProjH dep)
    (U : Finset ι) :
    ∑ k ∈ U, domDeg p a k =
      Finsupp.weight (fun v : inrE dep => if v.1.1 ∈ U then p ^ v.1.2 else 0) a := by
  simp only [domDeg, Finsupp.weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
omit [Fact p.Prime] in
/-- 化简后证明Finsupp.weight恒等式。 -/
lemma finsupp10 {τ : Type} (ω : τ → ℕ) (v : τ) :
    Finsupp.weight ω (Finsupp.single v 1) = ω v := by
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]
/-- 改写后证明Finsupp.weight的上界。 -/
lemma finsuppLeAdd {τ S : Type} [CommRing S] (ω : τ → ℕ) {F G : MvPolynomial τ S}
    {c d : ℕ} (hF : ∀ a ∈ F.support, Finsupp.weight ω a ≤ c)
    (hG : ∀ a ∈ G.support, Finsupp.weight ω a ≤ d) :
    ∀ a ∈ (F * G).support, Finsupp.weight ω a ≤ c + d := by
  classical
  intro a ha
  obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp (support_mul F G ha)
  rw [map_add]
  exact add_le_add (hF y hy) (hG z hz)
/-- 用归纳法证明Finsupp.weight的上界。 -/
lemma finsuppLeMul {τ S : Type} [CommRing S] (ω : τ → ℕ) {F : MvPolynomial τ S}
    {c : ℕ} (hF : ∀ a ∈ F.support, Finsupp.weight ω a ≤ c) (n : ℕ) :
    ∀ a ∈ (F ^ n).support, Finsupp.weight ω a ≤ n * c := by
  induction n with
  | zero =>
    intro a ha
    rw [pow_zero, ← C_1, C_apply] at ha
    rw [Finset.mem_singleton.mp (support_monomial_subset ha)]; simp
  | succ n ih =>
    intro a ha
    rw [pow_succ] at ha
    have := finsuppLeAdd ω ih hF a ha
    linarith [this, show (n + 1) * c = n * c + c by ring]
/-- 用归纳法证明Finsupp.weight的上界。 -/
lemma supportLeSum_2 {τ S α : Type} [CommRing S] (ω : τ → ℕ) (s : Finset α)
    (F : α → MvPolynomial τ S) (c : α → ℕ) (hF : ∀ i ∈ s, ∀ a ∈ (F i).support,
      Finsupp.weight ω a ≤ c i) :
    ∀ a ∈ (∏ i ∈ s, F i).support, Finsupp.weight ω a ≤ ∑ i ∈ s, c i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro a ha
    rw [Finset.prod_empty, ← C_1, C_apply] at ha
    rw [Finset.mem_singleton.mp (support_monomial_subset ha)]; simp
  | insert j s hj ih =>
    intro a ha
    rw [Finset.prod_insert hj] at ha
    rw [Finset.sum_insert hj]
    exact finsuppLeAdd ω (hF j (Finset.mem_insert_self j s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi)) a ha
/-- 改写后证明所需的b存在。 -/
lemma supportLeSum {ι κ S : Type} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [CommRing S] (J : ι → κ → S) (P : psIdl S fun _ : ι => m + 1) (U : Finset κ) (V : Finset ι)
    (hUV : ∀ l k, k ∈ U → J l k ≠ 0 → l ∈ V) :
    ∀ a ∈ (degNeEval p m J P).support, ∃ b ∈ P.support, ∑ k ∈ U, domDeg p a k ≤ ∑ l ∈ V, domDeg p b l := by
  classical
  set elimInr_90 : inrE (fun _ : κ => m + 1) → ℕ := fun v => if v.1.1 ∈ U then p ^ v.1.2 else 0
  set hOneLtEq : inrE (fun _ : ι => m + 1) → ℕ := fun v => if v.1.1 ∈ V then p ^ v.1.2 else 0
  have hX : ∀ v : inrE (fun _ : ι => m + 1), ∀ a ∈ (degNeEval p m J (X v)).support,
      Finsupp.weight elimInr_90 a ≤ hOneLtEq v := by
    intro v a ha
    simp only [degNeEval, aeval_X] at ha
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp (support_sum ha)
    have hk' := support_mul _ _ hk
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp hk'
    rw [C_apply] at hy
    have hy0 : y = 0 := Finset.mem_singleton.mp (support_monomial_subset hy)
    change z ∈ (monomial (Finsupp.single _ 1) (1 : S)).support at hz
    have hz0Aux := Finset.mem_singleton.mp (support_monomial_subset hz)
    subst hy0; subst hz0Aux
    rw [zero_add]
    erw [finsupp10]
    simp only [elimInr_90, hOneLtEq]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      refine h2 (hUV _ _ h1 fun h0 => ?_)
      rw [h0, zero_pow (pow_ne_zero _ (Nat.Prime.ne_zero Fact.out)), C_0, zero_mul] at hk
      simp at hk
    · exact Nat.zero_le _
    · exact le_rfl
  have hmonAux : ∀ (b : ProjH fun _ : ι => m + 1) (c : S), ∀ a ∈ (degNeEval p m J (monomial b c)).support,
      Finsupp.weight elimInr_90 a ≤ Finsupp.weight hOneLtEq b := by
    intro b c a ha
    simp only [degNeEval, aeval_monomial] at ha
    have h1 : ∀ a ∈ (algebraMap S (psIdl S fun _ : κ => m + 1) c).support, Finsupp.weight elimInr_90 a ≤ 0 := by
      intro a ha
      rw [MvPolynomial.algebraMap_eq, C_apply] at ha
      rw [Finset.mem_singleton.mp (support_monomial_subset ha)]; simp
    have h2 := supportLeSum_2 elimInr_90 b.support (fun v => (degNeEval p m J (X v)) ^ b v) (fun v => b v * hOneLtEq v)
      (fun v _ => finsuppLeMul elimInr_90 (hX v) (b v))
    have := finsuppLeAdd elimInr_90 h1 (by simpa [Finsupp.prod, degNeEval] using h2) a ha
    rw [zero_add] at this
    refine this.trans (le_of_eq ?_)
    rw [Finsupp.weight_apply, Finsupp.sum]
    simp [smul_eq_mul]
  intro a ha
  rw [as_sum P, map_sum] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  refine ⟨b, hb, ?_⟩
  rw [sumEqFinsupp_2, sumEqFinsupp_2]
  exact hmonAux b _ a hab
/-- 整理多项式得idlEqP恒等式。 -/
lemma depE {ι : Type} [Fintype ι] [DecidableEq ι] (I : ProjH fun _ : ι => m + 1) :
    idlEqP p (1 : ι → ℝ) I = ((∑ i, domDeg p I i : ℕ) : ℝ) / (p : ℝ) ^ m := by
  rw [show (∑ i, domDeg p I i) = ∑ i ∈ Finset.univ, domDeg p I i from rfl, sumEqFinsupp_2]
  simp only [idlEqP, natBd, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul,
    Finset.mem_univ, ite_true, smul_eq_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)
  rw [nsmul_eq_mul, pow_succ, pow_succ, mul_div_mul_right _ _ hp]
  ring
/-- 改写后证明w'。 -/
lemma polynomialAeval {σ τ R : Type} [CommSemiring R] {w : σ → ℕ}
    {w' : τ → ℕ} (g : σ → MvPolynomial τ R) (hg : ∀ v, IsWeightedHomogeneous w' (g v) (w v))
    {F : MvPolynomial σ R} {n : ℕ} (hF : IsWeightedHomogeneous w F n) :
    IsWeightedHomogeneous w' (aeval g F) n := by
  classical
  rw [F.as_sum, map_sum]
  apply IsWeightedHomogeneous.sum
  intro a ha
  rw [aeval_monomial, Finsupp.prod]
  have ha' : Finsupp.weight w a = n := hF (mem_support_iff.mp ha)
  have h := (IsWeightedHomogeneous.prod a.support (fun i => g i ^ a i) (fun i => a i • w i)
    (fun i _ => (hg i).pow (a i))).C_mul (F.coeff a)
  convert h using 1
  · rw [algebraMap_eq]
  · rw [← ha', Finsupp.weight_apply, Finsupp.sum]
omit [Fact p.Prime] in
/-- 改写后证明Finsupp.weight恒等式。 -/
lemma finsuppEqW {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (w : ℕ)
    (P : psIdl S fun _ : ι => m + 1) :
    ∀ a ∈ (degNeEval p m J (zRange p m w P)).support,
      Finsupp.weight (fun v => depAux_2 p m v.1.2) a = w := by
  intro a ha
  have hom := polynomialAeval
    (w := fun v : inrE (fun _ : ι => m + 1) => depAux_2 p m v.1.2)
    (w' := fun v : inrE (fun _ : κ => m + 1) => depAux_2 p m v.1.2)
    (fun v => ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X (⟨(k, v.1.2), v.2⟩ : inrE fun _ : κ => m + 1))
    (fun v => by
      apply IsWeightedHomogeneous.sum
      intro k _
      have h := (isWeightedHomogeneous_C
        (fun v : inrE (fun _ : κ => m + 1) => depAux_2 p m v.1.2) (J v.1.1 k ^ p ^ v.1.2)).mul
        (isWeightedHomogeneous_X S (fun v : inrE (fun _ : κ => m + 1) => depAux_2 p m v.1.2)
          (⟨(k, v.1.2), v.2⟩ : inrE fun _ : κ => m + 1))
      rw [zero_add] at h
      exact h)
    (weightedHomogeneousComponent_isWeightedHomogeneous w P)
  exact hom (mem_support_iff.mp ha)
/-- 逐点定义homOfLEImpl。 -/
def homOfLEImpl (m : ℕ) {μ ν : Type} (e : μ ≃ ν) :
    inrE (fun _ : μ => m + 1) → inrE (fun _ : ν => m + 1) :=
  fun v => ⟨(e v.1.1, v.1.2), v.2⟩
/-- 用外延性验证Function.Injective。 -/
lemma injectiveHomOfLE (m : ℕ) {μ ν : Type} (e : μ ≃ ν) :
    Function.Injective (homOfLEImpl m e) := by
  intro v w h
  apply Subtype.ext
  have h' := congrArg (fun z => z.1) h
  simp only [homOfLEImpl, Prod.mk.injEq] at h'
  exact Prod.ext (e.injective h'.1) h'.2
omit [Fact p.Prime] in
/-- 改写后证明degNeEval恒等式。 -/
lemma renameEq_8 {μ ν S : Type} [Fintype μ] [Fintype ν] [CommRing S] (e : μ ≃ ν)
    (a : μ → μ → S) (P : psIdl S fun _ : μ => m + 1) :
    degNeEval p m (fun i j => a (e.symm i) (e.symm j)) (rename (homOfLEImpl m e) P) =
      rename (homOfLEImpl m e) (degNeEval p m a P) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  apply MvPolynomial.algHom_ext
  intro v
  simp only [degNeEval, AlgHom.comp_apply, rename_X, aeval_X, map_sum, map_mul, rename_C]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  · simp [homOfLEImpl]
  · exact (rename_X (R := S) (homOfLEImpl m e) (⟨(k, v.1.2), v.2⟩ : inrE fun _ : μ => m + 1)).symm
omit [Fact p.Prime] in
/-- 用归纳法证明domDeg恒等式。 -/
lemma finsupp31 {μ ν : Type} [DecidableEq μ] [DecidableEq ν] (e : μ ≃ ν)
    (I : ProjH fun _ : μ => m + 1) (i : μ) :
    domDeg p (Finsupp.mapDomain (homOfLEImpl m e) I) (e i) = domDeg p I i := by
  unfold domDeg
  induction I using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [Finsupp.mapDomain_add, map_add, map_add, hf, hg]
  | single v n =>
    rw [Finsupp.mapDomain_single]
    simp only [Finsupp.weight_apply]
    rw [Finsupp.sum_single_index, Finsupp.sum_single_index] <;> simp [homOfLEImpl]
/-- 逐点验证系数恒等式。 -/
lemma coeffEq_82 (hT : FromBlocksDetCondition) {μ : Type} [Fintype μ] [DecidableEq μ] {n : ℕ}
    (e : μ ≃ Fin n) {S : Type} [CommRing S] (P : psIdl S fun _ : μ => m + 1)
    (I : ProjH fun _ : μ => m + 1) (a : μ → μ → S)
    (hI : ∀ I' ∈ P.support, toLex (fun i => domDeg p I' (e.symm i)) ≤
      toLex (fun i => domDeg p I (e.symm i)))
    (ha : ∀ i j, e j < e i → a i j = 0) :
    (degNeEval p m a P).coeff I = (∏ i, a i i ^ domDeg p I i) * P.coeff I := by
  classical
  have htwAux : ∀ J : ProjH fun _ : μ => m + 1,
      domDeg p (Finsupp.mapDomain (homOfLEImpl m e) J) = fun i => domDeg p J (e.symm i) := by
    intro J
    funext i
    simpa using finsupp31 (p := p) e J (e.symm i)
  have key := hT p m n S (rename (homOfLEImpl m e) P) (Finsupp.mapDomain (homOfLEImpl m e) I)
    (fun i j => a (e.symm i) (e.symm j)) ?_ ?_
  · rw [renameEq_8, coeff_rename_mapDomain _ (injectiveHomOfLE m e),
      coeff_rename_mapDomain _ (injectiveHomOfLE m e)] at key
    rw [key]
    congr 1
    rw [← e.prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [finsupp31]
  · intro I' hI'
    rw [support_rename_of_injective (injectiveHomOfLE m e), Finset.mem_image] at hI'
    obtain ⟨J, hJA, rfl⟩ := hI'
    rw [htwAux, htwAux]
    exact hI J hJA
  · intro i j hij
    apply ha
    simpa using hij
/-- 由coeffEq_82推出系数恒等式。 -/
lemma coeffEq_30 (hT : FromBlocksDetCondition) {r' r : ℕ} {S : Type} [CommRing S]
    (P : psIdl S fun _ : Fin r' ⊕ Fin r => m + 1) (I : ProjH fun _ : Fin r' ⊕ Fin r => m + 1)
    (a : Fin r' ⊕ Fin r → Fin r' ⊕ Fin r → S)
    (hI : ∀ I' ∈ P.support, toLex (fun i => domDeg p I' (finSumFinEquiv.symm i)) ≤
      toLex (fun i => domDeg p I (finSumFinEquiv.symm i)))
    (ha : ∀ i j, finSumFinEquiv j < finSumFinEquiv i → a i j = 0) :
    (degNeEval p m a P).coeff I = (∏ i, a i i ^ domDeg p I i) * P.coeff I :=
  coeffEq_82 hT finSumFinEquiv P I a hI ha
end Helpers
end Arithmetic.V.SubIffFam.PrimeCharPCond_7
end
end
end

/- P.M62806 -/
/- 构造维特坐标上的辅助多项式并估计其消失阶。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam.AdjugateFilterNeTheory
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.elim2.ArithSubmodMatrixCond_3
open Arithmetic.submoduleMatrix.RationalPointAux (mvPolyWittVector)
section zifyAux
variable {σ F : Type} [CommRing F]
/-- 由carrier构造addSubgroupMvPoly_4。 -/
def addSubgroupMvPoly_4 (G : ℤ → AddSubgroup F) (w : σ → ℕ) (lam : ℕ) (x : ℤ) :
    AddSubgroup (MvPolynomial σ F) :=
  { carrier := {Q | ∀ b, Q.coeff b ∈ G (x - lam * (Finsupp.weight w b : ℤ))}
    zero_mem' := by intro b; simp
  , add_mem' := by intro Q₁ Q₂ h₁ h₂ b; simpa using add_mem (h₁ b) (h₂ b)
    neg_mem' := by intro Q h b; simpa using neg_mem (h b) }
/-- 逐点定义mvPolyAux_29。 -/
def mvPolyAux_29 (G : MulSubgroups F) (w : σ → ℕ) (lam : ℕ) : MulSubgroups (MvPolynomial σ F) where
  F := addSubgroupMvPoly_4 G.F w lam
  one := by
    classical
    intro b
    rw [coeff_one]
    split_ifs with h
    · subst h; simpa using G.one
    · exact zero_mem _
  mul := by
    classical
    intro x y a c ha hc b
    rw [coeff_mul]
    refine sum_mem fun q hq => ?_
    have hq' := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
    have e : x + y - (lam : ℤ) * (Finsupp.weight w b : ℤ) =
        (x - lam * (Finsupp.weight w q.1 : ℤ)) + (y - lam * (Finsupp.weight w q.2 : ℤ)) := by
      rw [← hq', map_add]; push_cast; ring
    rw [e]
    exact G.mul (ha q.1) (hc q.2)
/-- 由线性关系推出Monotone。 -/
theorem monotoneMvPoly_2 {G : MulSubgroups F} (hG : Monotone G.F) (w : σ → ℕ) (lam : ℕ) :
    Monotone (mvPolyAux_29 G w lam).F := by
  intro x y hxy Q hQ b
  exact hG (by linarith) (hQ b)
/-- 改写后证明属于mvPolyAux_29。 -/
theorem mvPolyMembership_4 {G : MulSubgroups F} (w : σ → ℕ) (lam : ℕ) {x : ℤ} {r : F} (hr : r ∈ G.F x) :
    C r ∈ (mvPolyAux_29 G w lam).F x := by
  classical
  intro b
  rw [coeff_C]
  split_ifs with h
  · subst h; simpa using hr
  · exact zero_mem _
/-- 改写后证明属于mvPolyAux_29。 -/
theorem mvPolyMembership_3 (G : MulSubgroups F) (w : σ → ℕ) (lam : ℕ) (v : σ) :
    X v ∈ (mvPolyAux_29 G w lam).F (lam * w v) := by
  classical
  intro b
  rw [coeff_X]
  split_ifs with h
  · subst h
    have hw : Finsupp.weight w (Finsupp.single v 1) = w v := by
      simp [Finsupp.weight_apply, Finsupp.sum_single_index]
    rw [hw, sub_self]
    exact G.one
  · exact zero_mem _
/-- 逐点定义submodAux_137。 -/
def submodAux_137 (F : Type) [CommRing F] : MulSubgroups F where
  F x :=
    { carrier := {r | x < 0 → r = 0}
      zero_mem' := fun _ => rfl
    , add_mem' := by intro a b h₁ h₂ hx; rw [h₁ hx, h₂ hx, add_zero]
      neg_mem' := by intro a h hx; rw [h hx, neg_zero] }
  one := by intro h; exact absurd h (lt_irrefl 0)
  mul := by
    intro x y a b ha hb hxy
    by_cases hx : x < 0
    · rw [ha hx, zero_mul]
    · rw [hb (by omega), mul_zero]
/-- 由整数约束推出Monotone。 -/
theorem monotoneSubmod (F : Type) [CommRing F] : Monotone (submodAux_137 F).F := by
  intro x y hxy r hr hy
  exact hr (by omega)
variable {R : Type} [CommRing R] {L : Type} [Field L] [Algebra R L]
/-- 逐点定义carrierAlgebraMap。 -/
def carrierAlgebraMap (d : R) : MulSubgroups L where
  F x :=
    { carrier := {r | (x < 0 → r = 0) ∧ ∃ a : R, r * algebraMap R L d ^ x.toNat = algebraMap R L a}
      zero_mem' := ⟨fun _ => rfl, 0, by simp⟩
    , add_mem' := by
        rintro r₁ r₂ ⟨h₁, a₁, e₁⟩ ⟨h₂, a₂, e₂⟩
        exact ⟨fun hx => by rw [h₁ hx, h₂ hx, add_zero], a₁ + a₂, by rw [add_mul, e₁, e₂, map_add]⟩
      neg_mem' := by
        rintro r ⟨h, a, e⟩
        exact ⟨fun hx => by rw [h hx, neg_zero], -a, by rw [neg_mul, e, map_neg]⟩ }
  one := ⟨fun h => absurd h (lt_irrefl 0), 1, by simp⟩
  mul := by
    rintro x y r₁ r₂ ⟨h₁, a₁, e₁⟩ ⟨h₂, a₂, e₂⟩
    by_cases hx : x < 0
    · have h0 : r₁ * r₂ = 0 := by rw [h₁ hx, zero_mul]
      exact ⟨fun _ => h0, 0, by rw [h0, zero_mul, map_zero]⟩
    by_cases hy : y < 0
    · have h0 : r₁ * r₂ = 0 := by rw [h₂ hy, mul_zero]
      exact ⟨fun _ => h0, 0, by rw [h0, zero_mul, map_zero]⟩
    refine ⟨fun h => absurd h (by omega), a₁ * a₂, ?_⟩
    rw [show (x + y).toNat = x.toNat + y.toNat by omega, pow_add, map_mul, ← e₁, ← e₂]
    ring
/-- 分情形证明Monotone。 -/
theorem monotoneAux_17 (d : R) : Monotone (carrierAlgebraMap (L := L) d).F := by
  rintro x y hxy r ⟨h, a, e⟩
  refine ⟨fun hy => h (by omega), ?_⟩
  by_cases hx : x < 0
  · exact ⟨0, by rw [h hx]; simp⟩
  · refine ⟨a * d ^ (y.toNat - x.toNat), ?_⟩
    rw [map_mul, ← e, map_pow, mul_assoc, ← pow_add]
    congr 2
    omega
end zifyAux
section Degree
variable {ι K : Type} [Field K] {L : Type} [Field L] [Algebra (MvPolynomial ι K) L]
  [IsFractionRing (MvPolynomial ι K) L]
/-- 用归纳法证明幂恒等式。 -/
theorem totalDegreeEq_2 {d : MvPolynomial ι K} (hd : d ≠ 0) (k : ℕ) :
    (d ^ k).totalDegree = k * d.totalDegree := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero k hd) hd, ih]
    ring
/-- 改写后证明algebraMap非零。 -/
theorem algebraMapNeZero_5 {d : MvPolynomial ι K} (hd : d ≠ 0) :
    algebraMap _ L d ≠ 0 := fun h =>
  hd (IsFractionRing.injective (MvPolynomial ι K) L (by rw [h, map_zero]))
/-- 组合各分量定义dep4。 -/
def dep4 (d : MvPolynomial ι K) (hd : d ≠ 0) : MulSubgroups L where
  F x :=
    { carrier := {r | ∃ (e : ℕ) (a : MvPolynomial ι K),
        r * algebraMap _ L d ^ e = algebraMap _ L a ∧
        ((a.totalDegree : ℤ) ≤ x + e * d.totalDegree ∨ a = 0)}
      zero_mem' := ⟨0, 0, by simp, Or.inr rfl⟩
    , add_mem' := by
        rintro r₁ r₂ ⟨e₁, a₁, h₁, k₁⟩ ⟨e₂, a₂, h₂, k₂⟩
        by_cases hr₁ : r₁ = 0
        · rw [hr₁, zero_add]; exact ⟨e₂, a₂, h₂, k₂⟩
        by_cases hr₂ : r₂ = 0
        · rw [hr₂, add_zero]; exact ⟨e₁, a₁, h₁, k₁⟩
        have hD := algebraMapNeZero_5 (L := L) hd
        have ha₁ : a₁ ≠ 0 := by
          rintro rfl
          rw [map_zero] at h₁
          exact hr₁ ((mul_eq_zero.1 h₁).resolve_right (pow_ne_zero _ hD))
        have ha₂ : a₂ ≠ 0 := by
          rintro rfl
          rw [map_zero] at h₂
          exact hr₂ ((mul_eq_zero.1 h₂).resolve_right (pow_ne_zero _ hD))
        have k₁' := k₁.resolve_right ha₁
        have k₂' := k₂.resolve_right ha₂
        refine ⟨e₁ + e₂, a₁ * d ^ e₂ + a₂ * d ^ e₁, ?_, Or.inl ?_⟩
        · rw [map_add, map_mul, map_mul, ← h₁, ← h₂, map_pow, map_pow, pow_add]
          ring
        · have m₁ : ((a₁ * d ^ e₂).totalDegree : ℤ) ≤ x + (e₁ + e₂ : ℕ) * d.totalDegree := by
            have := (totalDegree_mul a₁ (d ^ e₂)).trans
              (Nat.add_le_add_left (totalDegree_pow d e₂) _)
            zify at this
            push_cast
            linarith
          have m₂ : ((a₂ * d ^ e₁).totalDegree : ℤ) ≤ x + (e₁ + e₂ : ℕ) * d.totalDegree := by
            have := (totalDegree_mul a₂ (d ^ e₁)).trans
              (Nat.add_le_add_left (totalDegree_pow d e₁) _)
            zify at this
            push_cast
            linarith
          have haddAux := totalDegree_add (a₁ * d ^ e₂) (a₂ * d ^ e₁)
          zify at haddAux
          exact haddAux.trans (max_le m₁ m₂)
      neg_mem' := by
        rintro r ⟨e, a, h, k⟩
        refine ⟨e, -a, by rw [neg_mul, h, map_neg], ?_⟩
        rcases k with k | k
        · left; rwa [totalDegree_neg]
        · right; rw [k, neg_zero] }
  one := ⟨0, 1, by simp, Or.inl (by simp)⟩
  mul := by
    rintro x y r₁ r₂ ⟨e₁, a₁, h₁, k₁⟩ ⟨e₂, a₂, h₂, k₂⟩
    refine ⟨e₁ + e₂, a₁ * a₂, by rw [map_mul, ← h₁, ← h₂, pow_add]; ring, ?_⟩
    rcases k₁ with k₁ | k₁
    · rcases k₂ with k₂ | k₂
      · left
        have := totalDegree_mul a₁ a₂
        zify at this
        push_cast
        linarith
      · right; rw [k₂, mul_zero]
    · right; rw [k₁, zero_mul]
/-- 由线性关系推出Monotone。 -/
theorem monotoneDep (d : MvPolynomial ι K) (hd : d ≠ 0) : Monotone (dep4 (L := L) d hd).F := by
  rintro x y hxy r ⟨e, a, h, k⟩
  exact ⟨e, a, h, k.imp_left fun k => by linarith⟩
/-- 分情形证明a.totalDegree的上界。 -/
theorem totalDegreeEqZero_3 (d : MvPolynomial ι K) (hd : d ≠ 0) {n : ℤ} {r : L}
    (hr : r ∈ (dep4 d hd).F n) {E : ℕ} {a : MvPolynomial ι K}
    (ha : r * algebraMap _ L d ^ E = algebraMap _ L a) :
    (a.totalDegree : ℤ) ≤ n + E * d.totalDegree ∨ a = 0 := by
  obtain ⟨e, a', h', k'⟩ := hr
  have inj := IsFractionRing.injective (MvPolynomial ι K) L
  rcases le_or_gt e E with heE | hOneLeMul_5
  · have hq : a = a' * d ^ (E - e) := by
      apply inj
      rw [map_mul, ← h', ← ha, map_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' heE]
    rcases k' with k' | k'
    · left
      have := (totalDegree_mul a' (d ^ (E - e))).trans (Nat.add_le_add_left (totalDegree_pow d _) _)
      rw [← hq] at this
      zify [heE] at this
      nlinarith
    · right; rw [hq, k', zero_mul]
  · have hq : a' = a * d ^ (e - E) := by
      apply inj
      rw [map_mul, ← h', ← ha, map_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' hOneLeMul_5.le]
    by_cases ha0 : a = 0
    · exact Or.inr ha0
    have ha' : a' ≠ 0 := by rw [hq]; exact mul_ne_zero ha0 (pow_ne_zero _ hd)
    have k := k'.resolve_right ha'
    have hdegAux : a'.totalDegree = a.totalDegree + (e - E) * d.totalDegree := by
      rw [hq, totalDegree_mul_of_isDomain ha0 (pow_ne_zero _ hd), totalDegreeEq_2 hd]
    rw [hdegAux] at k
    zify [hOneLeMul_5.le] at k
    left
    nlinarith
/-- 逐步推得M.det.totalDegree的上界。 -/
theorem detLeCard_2 {n : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial ι K)) (c : Fin n → ℕ)
    (hM : ∀ r l, (M r l).totalDegree ≤ c r) : M.det.totalDegree ≤ ∑ r, c r := by
  classical
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun τ _ => ?_)
  have hprodA : (∏ i, M (τ i) i).totalDegree ≤ ∑ r, c r := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i, (M (τ i) i).totalDegree ≤ ∑ i, c (τ i) := Finset.sum_le_sum fun i _ => hM _ _
      _ = ∑ r, c r := Equiv.sum_comp τ c
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h
  · rw [h, one_smul]; exact hprodA
  · rw [h, Units.neg_smul, one_smul, totalDegree_neg]; exact hprodA
/-- 分情形证明M.adjugate的上界。 -/
theorem adjugateLeMul {n g : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial ι K))
    (hM : ∀ r l, (M r l).totalDegree ≤ g) (i l : Fin n) :
    (M.adjugate i l).totalDegree ≤ (n - 1) * g := by
  classical
  rw [Matrix.adjugate_apply]
  have mulLeAdd : ∀ r l', ((M.updateRow l (Pi.single i 1)) r l').totalDegree ≤
      if r = l then 0 else g := by
    intro r l'
    by_cases hr : r = l
    · subst hr
      simp only [Matrix.updateRow_self, ↓reduceIte, Pi.single_apply]
      split_ifs
      · rw [totalDegree_one]
      · rw [totalDegree_zero]
    · simp only [Matrix.updateRow_ne hr, hr, ↓reduceIte]
      exact hM r l'
  refine (detLeCard_2 _ _ mulLeAdd).trans (le_of_eq ?_)
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
  congr 1
  rw [Finset.filter_ne' Finset.univ l, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]
end Degree
end Arithmetic.V.SubIffFam.AdjugateFilterNeTheory
end
end
end

/- P.M59749 -/
/- 通过整系数模型和范数界控制分母。 -/
section
section
noncomputable section
namespace Arithmetic.AdditivePointCond_2.PlaceSubmodCond
open Arithmetic.AdditivePointCond_2 Module Real NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
  MeasureTheory Matrix
open scoped nonZeroDivisors Classical
/-- 由Ideal.absNorm构造idealAbsNorm_6。 -/
def idealAbsNorm_6 {K : Type} [Field K] [NumberField K] (w : FinitePlace K) : ℝ :=
  (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
/-- 要求所需的I存在。 -/
def NumFieldFinitePlaceCond_18 : Prop := ∀ (K : Type) [Field K] [NumberField K] (e : FinitePlace K → ℤ),
  (Function.support e).Finite → ∃ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
    (∀ a : K, a ∈ (I : FractionalIdeal (𝓞 K)⁰ K) ↔ ∀ w, size (.inr w) a ≤ idealAbsNorm_6 w ^ (-e w)) ∧
    (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
        exp (∑ᶠ w, (e w : ℝ) * log (idealAbsNorm_6 w))
end Arithmetic.AdditivePointCond_2.PlaceSubmodCond
end
end
section
noncomputable section
namespace Arithmetic.AdditivePointCond_2.PlaceSubmodCond
open NumberField IsDedekindDomain Real
open scoped nonZeroDivisors
namespace NumFieldFinitePlaceCond_18
variable {K : Type} [Field K] [NumberField K]
/-- 整理多项式得赋值恒等式。 -/
theorem valuationEqWithZero_3 (v : HeightOneSpectrum (𝓞 K)) {u : K} (hu : u ≠ 0) :
    v.valuation K u =
      WithZero.exp (-FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ u)) := by
  classical
  obtain ⟨⟨n, d⟩, rfl⟩ := IsLocalization.mk'_surjective (𝓞 K)⁰ u
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hu
  have hspanA : FractionalIdeal.spanSingleton (𝓞 K)⁰ (IsLocalization.mk' K n d) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ ((algebraMap (𝓞 K) K) d)⁻¹ *
        ((Ideal.span {n} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_mul_spanSingleton]
    apply congr_arg
    rw [IsFractionRing.mk'_eq_div, div_eq_mul_inv, mul_comm]
  rw [FractionalIdeal.count_well_defined K v
      (by rw [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hu) hspanA,
    HeightOneSpectrum.valuation_of_mk', HeightOneSpectrum.intValuation_if_neg _ hn,
    HeightOneSpectrum.intValuation_if_neg _ (nonZeroDivisors.coe_ne_zero d), ← WithZero.exp_sub]
  congr 1
  ring
/-- 改写后证明幂恒等式。 -/
theorem idealEq_11 (w : FinitePlace K) {a : K} (ha : a ≠ 0) :
    w a = idealAbsNorm_6 w ^ (-FractionalIdeal.count K w.maximalIdeal
      (FractionalIdeal.spanSingleton (𝓞 K)⁰ a)) := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', valuationEqWithZero_3 _ ha,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  rw [WithZero.log_exp]
  simp [idealAbsNorm_6]
/-- 改写后证明至多为一。 -/
theorem xLeOne_2 {X : FractionalIdeal (𝓞 K)⁰ K} (hX : X ≠ 0)
    (h : ∀ v : HeightOneSpectrum (𝓞 K), 0 ≤ FractionalIdeal.count K v X) : X ≤ 1 := by
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' K hX]
  have hpowA : ∀ v : HeightOneSpectrum (𝓞 K),
      (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ FractionalIdeal.count K v X =
        ((v.asIdeal ^ (FractionalIdeal.count K v X).toNat : Ideal (𝓞 K)) :
            FractionalIdeal (𝓞 K)⁰ K) := by
    intro v
    rw [FractionalIdeal.coeIdeal_pow, ← zpow_natCast, Int.toNat_of_nonneg (h v)]
  simp_rw [hpowA]
  rw [← FractionalIdeal.coeIdeal_finprod (𝓞 K)⁰ K (le_refl _)]
  exact FractionalIdeal.coeIdeal_le_one
/-- 由线性关系推出属于HeightOneSpectrum。 -/
theorem heightOneSpectrumIff {J : FractionalIdeal (𝓞 K)⁰ K} (hJA : J ≠ 0) {a : K} (ha : a ≠ 0) :
    a ∈ J ↔ ∀ v : HeightOneSpectrum (𝓞 K),
      FractionalIdeal.count K v J ≤ FractionalIdeal.count K v
          (FractionalIdeal.spanSingleton (𝓞 K)⁰ a) := by
  have hA : FractionalIdeal.spanSingleton (𝓞 K)⁰ a ≠ 0 := by
    rwa [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]
  rw [← FractionalIdeal.spanSingleton_le_iff_mem]
  refine ⟨fun h v => FractionalIdeal.count_mono K v hA h, fun h => ?_⟩
  have hX : FractionalIdeal.spanSingleton (𝓞 K)⁰ a * J⁻¹ ≠ 0 := mul_ne_zero hA (inv_ne_zero hJA)
  have hle := xLeOne_2 hX fun v => by
    rw [FractionalIdeal.count_mul K v hA (inv_ne_zero hJA), FractionalIdeal.count_inv]
    linarith [h v]
  calc FractionalIdeal.spanSingleton (𝓞 K)⁰ a =
        FractionalIdeal.spanSingleton (𝓞 K)⁰ a * J⁻¹ * J := by
        rw [inv_mul_cancel_right₀ hJA]
    _ ≤ 1 * J := mul_le_mul_left hle J
    _ = J := one_mul J
/-- 以乘积定义fractionalIdeal_4。 -/
def fractionalIdeal_4 (T : Finset (FinitePlace K)) (e : FinitePlace K → ℤ) :
    (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  ∏ w ∈ T, Units.mk0 (w.maximalIdeal.asIdeal : FractionalIdeal (𝓞 K)⁰ K)
    (FractionalIdeal.coeIdeal_ne_zero.mpr w.maximalIdeal.ne_bot) ^ e w
open Classical in
/-- 改写后证明count恒等式。 -/
theorem fractionalIdealEq_3 (T : Finset (FinitePlace K)) (e : FinitePlace K → ℤ)
    (w₀ : FinitePlace K) :
    FractionalIdeal.count K w₀.maximalIdeal (fractionalIdeal_4 T e : FractionalIdeal (𝓞 K)⁰ K) =
      if w₀ ∈ T then e w₀ else 0 := by
  classical
  rw [fractionalIdeal_4, Units.coe_prod, FractionalIdeal.count_prod K _ _ _ fun w _ => by
    rw [Units.val_zpow_eq_zpow_val]
    exact zpow_ne_zero _ (Units.ne_zero _)]
  simp_rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, FractionalIdeal.count_zpow,
    FractionalIdeal.count_maximal, FinitePlace.maximalIdeal_inj]
  simp
/-- 改写后证明绝对范数恒等式。 -/
theorem fractionalIdealEqProd (T : Finset (FinitePlace K)) (e : FinitePlace K → ℤ) :
    (FractionalIdeal.absNorm (fractionalIdeal_4 T e : FractionalIdeal (𝓞 K)⁰ K) : ℝ) =
      ∏ w ∈ T, idealAbsNorm_6 w ^ e w := by
  rw [fractionalIdeal_4, Units.coe_prod, map_prod, Rat.cast_prod]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, Units.val_mk0, FractionalIdeal.coeIdeal_absNorm,
    Rat.cast_zpow, Rat.cast_natCast, idealAbsNorm_6]
/-- 改写后证明idealAbsNorm_6大于一。 -/
theorem oneStrictBound_16 (w : FinitePlace K) : 1 < idealAbsNorm_6 w := by
  rw [idealAbsNorm_6]
  exact_mod_cast HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
end NumFieldFinitePlaceCond_18
open NumFieldFinitePlaceCond_18 in
/-- 改写后证明该结论。 -/
theorem hcountFractionalIdeal : NumFieldFinitePlaceCond_18 := by
  intro K _ _ e he
  classical
  have hcountA : ∀ w, FractionalIdeal.count K w.maximalIdeal
      (fractionalIdeal_4 he.toFinset e : FractionalIdeal (𝓞 K)⁰ K) = e w := by
    intro w
    rw [fractionalIdealEq_3]
    split_ifs with h
    · rfl
    · exact (by simpa using h : e w = 0).symm
  refine ⟨fractionalIdeal_4 he.toFinset e, fun a => ?_, ?_⟩
  · change _ ↔ ∀ w : FinitePlace K, w a ≤ idealAbsNorm_6 w ^ (-e w)
    rcases eq_or_ne a 0 with rfl | ha
    · simp only [FractionalIdeal.zero_mem, map_zero, true_iff]
      exact fun w => (zpow_pos ((zero_lt_one).trans (oneStrictBound_16 w)) _).le
    rw [heightOneSpectrumIff (Units.ne_zero _) ha]
    have key : ∀ w : FinitePlace K, w a ≤ idealAbsNorm_6 w ^ (-e w) ↔
        FractionalIdeal.count K w.maximalIdeal
            (fractionalIdeal_4 he.toFinset e : FractionalIdeal (𝓞 K)⁰ K) ≤
          FractionalIdeal.count K w.maximalIdeal (FractionalIdeal.spanSingleton (𝓞 K)⁰ a) := by
      intro w
      rw [idealEq_11 w ha, zpow_le_zpow_iff_right₀ (oneStrictBound_16 w), hcountA, neg_le_neg_iff]
    simp_rw [key]
    refine ⟨fun h w => h _, fun h v => ?_⟩
    have hvAux := h (FinitePlace.mk v)
    rwa [FinitePlace.maximalIdeal_mk] at hvAux
  · rw [fractionalIdealEqProd, finsum_eq_sum_of_support_subset _ (s := he.toFinset) fun w hw => by
      simp only [Function.mem_support, ne_eq, mul_eq_zero, Int.cast_eq_zero, not_or] at hw
      simpa using hw.1, Real.exp_sum]
    refine Finset.prod_congr rfl fun w _ => ?_
    have hpos : 0 < idealAbsNorm_6 w := (zero_lt_one).trans (oneStrictBound_16 w)
    rw [mul_comm, ← Real.rpow_def_of_pos hpos, Real.rpow_intCast]
end Arithmetic.AdditivePointCond_2.PlaceSubmodCond
end
end
end

/- P.M42994 -/
/- 固定域次数，利用消失阶估计比较对数高度与根基。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam.PrimeCharPCond_7
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition Arithmetic.V.EffectiveForm
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Arithmetic.submoduleMatrix.Core (rowAux)
open Fintype (card)
section Section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}
/-- 按条件分段定义elimCoeff_2。 -/
def elimCoeff_2 {σ S : Type} [DecidableEq σ] [CommRing S] {r' r : ℕ}
    (x : Pt p (σ ⊕ Fin r) S) (ν : (σ ⊕ Fin r) × Fin r' → WittVector p S) :
    σ ⊕ Fin r → Fin r' ⊕ Fin r → S :=
  fun l => Sum.elim (fun a => (x l).coeff 0 * (ν (l, a)).coeff 0)
    fun k => if l = .inr k then (x (.inr k)).coeff 0 else 0
/-- 逐点定义denAux。 -/
def denAux (K σ : Type) [Field K] (r' r : ℕ) :
    Pt p (σ ⊕ Fin r) (psIdl K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) :=
  fun l => aevalId p _ K (.inl l)
/-- 逐点定义wittVector_54。 -/
def wittVector_54 (K σ : Type) [Field K] (r' r : ℕ) :
    (σ ⊕ Fin r) × Fin r' → WittVector p (psIdl K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) :=
  fun la => aevalId p _ K (.inr la)
/-- 由degNeEval构造elimCoeffDen。 -/
def elimCoeffDen (K σ : Type) [Field K] [DecidableEq σ] (r' r w : ℕ) (Q : MatCoeffCarrier K (m + 1) (σ ⊕ Fin r))
    (I : ProjH fun _ : Fin r' ⊕ Fin r => m + 1) :
    psIdl K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1 :=
  (degNeEval p m (elimCoeff_2 (denAux (p := p) (m := m) K σ r' r) (wittVector_54 K σ r' r))
    (zRange p m w (shift p m (denAux K σ r' r) Q))).coeff I
/-- 逐点验证ev恒等式。 -/
lemma elimAux_42 {K Ω σ : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq σ]
    {r' r : ℕ} (w : ℕ) (Q : MatCoeffCarrier K (m + 1) (σ ⊕ Fin r)) (I : ProjH fun _ : Fin r' ⊕ Fin r => m + 1)
    (x : Pt p (σ ⊕ Fin r) Ω) (ν : (σ ⊕ Fin r) × Fin r' → WittVector p Ω) :
    ev K _ (Sum.elim x ν) (elimCoeffDen (p := p) (m := m) K σ r' r w Q I) =
      (degNeEval p m (elimCoeff_2 x ν) (zRange p m w (shift p m x Q))).coeff I := by
  classical
  set φ := ev K (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) (Sum.elim x ν) with hφ
  have hu : ∀ (v : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r') (j : ℕ), j < m + 1 →
      φ ((aevalId p (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) K v).coeff j) =
        (Sum.elim x ν v).coeff j := by
    intro v j hj
    have hX : (aevalId p (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) K v).coeff j =
        X (⟨(v, j), hj⟩ : inrE fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) := by
      simp only [APF.PPM.WCP.aevalId, WittVector.coeff_mk, hj, ↓reduceDIte]
      rfl
    rw [hX, hφ]
    exact APF.PPM.WCP.depEqCoeff (p := p) (K := K) (Sum.elim x ν) _
  have hcols : (fun l k => (φ : _ →+* Ω)
      (elimCoeff_2 (denAux (p := p) (m := m) K σ r' r) (wittVector_54 K σ r' r) l k)) =
      elimCoeff_2 x ν := by
    funext l k
    rcases k with a | k
    · simp only [elimCoeff_2, Sum.elim_inl, denAux, wittVector_54, RingHom.coe_coe, map_mul]
      rw [hu _ 0 (Nat.succ_pos m), hu _ 0 (Nat.succ_pos m)]
      rfl
    · simp only [elimCoeff_2, Sum.elim_inr, denAux, RingHom.coe_coe]
      split_ifs
      · rw [hu _ 0 (Nat.succ_pos m)]
        rfl
      · exact map_zero _
  have hshift : shift p m (Pt.map (φ : _ →+* Ω) (denAux (p := p) (m := m) K σ r' r)) Q =
      shift p m x Q := by
    refine shiftEq_4 (fun l j hj => ?_) Q
    simp only [Pt.map, denAux, WittVector.map_coeff, RingHom.coe_coe]
    rw [hu _ j hj]
    rfl
  have h1 : φ (elimCoeffDen (p := p) (m := m) K σ r' r w Q I) =
      ((degNeEval p m (elimCoeff_2 (denAux (p := p) (m := m) K σ r' r) (wittVector_54 K σ r' r))
        (zRange p m w (shift p m (denAux K σ r' r) Q))).map (φ : _ →+* Ω)).coeff I :=
    (coeff_map _ _ _).symm
  rw [h1, mvPolyEq_28, coeffMapCoeffWeightedHomogEq, shiftEqAlgebraMap φ, hshift, hcols]
/-- 改写后证明属于smDep。 -/
lemma fMemDep {ι K : Type} [CommRing K] {dep : ι → ℕ} {γ γ' : ℝ} (h : γ ≤ γ')
    {f : psIdl K dep} (hf : f ∈ smDep p dep K 1 γ) : f ∈ smDep p dep K 1 γ' := by
  rw [depIffSupp] at hf ⊢
  exact fun a ha => (hf a ha).trans h
omit [Fact p.Prime] in
/-- 改写后证明idlEqP非负。 -/
lemma valNonneg32 {ι : Type} {dep : ι → ℕ} (a : ProjH dep) :
    0 ≤ idlEqP p (1 : ι → ℝ) a := by
  rw [idlEqP, Finsupp.weight_apply]
  exact Finset.sum_nonneg fun v _ => by
    simp only [Pi.one_apply, one_mul, natBd, nsmul_eq_mul]
    positivity
/-- 改写后证明属于smDep。 -/
lemma depMembership_2 {ι K : Type} [CommRing K] {dep : ι → ℕ} :
    (1 : psIdl K dep) ∈ smDep p dep K 1 0 := by
  rw [depIffSupp]
  intro a ha
  have : a = 0 := by
    have h1 : (1 : psIdl K dep) = monomial 0 1 := rfl
    rw [h1] at ha
    simpa using support_monomial_subset ha
  subst this
  simp [idlEqP]
/-- 用归纳法证明属于smDep。 -/
lemma powMemDep_4 {ι K : Type} [CommRing K] {dep : ι → ℕ} {γ : ℝ} {f : psIdl K dep}
    (hf : f ∈ smDep p dep K 1 γ) (n : ℕ) : f ^ n ∈ smDep p dep K 1 (n * γ) := by
  induction n with
  | zero => simpa using depMembership_2
  | succ n ih =>
    rw [pow_succ]
    have := mulDep ih hf
    convert this using 2
    push_cast
    ring
/-- 清分母后证明属于smDep。 -/
lemma addMemPow_2 {ι K : Type} [CommRing K] (v : inrE fun _ : ι => m + 1)
    (hvAux : v.1.2 = 0) : (X v : psIdl K fun _ : ι => m + 1) ∈ smDep p _ K 1 (1 / (p : ℝ) ^ m) := by
  rw [depIffSupp]
  intro a ha
  have : a = Finsupp.single v 1 := by simpa using support_monomial_subset ha
  subst this
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum_single_index, Pi.one_apply, one_mul, natBd, hvAux,
    one_smul, zero_add, pow_one, zero_smul]
  rw [pow_succ]
  field_simp
  rfl
/-- 改写后证明属于smDep。 -/
lemma coeffMemDep {ι κ K : Type} [CommRing K] {dep : ι → ℕ}
    {F G : psIdl (psIdl K dep) fun _ : κ => m + 1} {γ γ' : ℝ} (hF : ∀ b, F.coeff b ∈ smDep p dep K 1 γ)
    (hG : ∀ b, G.coeff b ∈ smDep p dep K 1 γ') : ∀ b, (F * G).coeff b ∈ smDep p dep K 1 (γ + γ') := by
  classical
  intro b
  rw [coeff_mul]
  exact Submodule.sum_mem _ fun x _ => mulDep (hF _) (hG _)
/-- 改写后证明属于smDep。 -/
lemma depMembership_27 {ι κ K : Type} [CommRing K] {dep : ι → ℕ} :
    ∀ b, (1 : psIdl (psIdl K dep) fun _ : κ => m + 1).coeff b ∈ smDep p dep K 1 0 := by
  classical
  intro b
  rw [coeff_one]
  split_ifs
  · exact depMembership_2
  · exact Submodule.zero_mem _
/-- 用归纳法证明属于smDep。 -/
lemma coeffMemDep_2 {ι κ K : Type} [CommRing K] {dep : ι → ℕ}
    {F : psIdl (psIdl K dep) fun _ : κ => m + 1} {γ : ℝ} (hF : ∀ b, F.coeff b ∈ smDep p dep K 1 γ) (n : ℕ) :
    ∀ b, (F ^ n).coeff b ∈ smDep p dep K 1 (n * γ) := by
  induction n with
  | zero => simpa using depMembership_27 (p := p) (m := m)
  | succ n ih =>
    rw [pow_succ]
    intro b
    have := coeffMemDep ih hF b
    convert this using 2
    push_cast
    ring
/-- 用归纳法证明属于smDep。 -/
lemma coeffMemDep_3 {ι κ K α : Type} [CommRing K] {dep : ι → ℕ}
    (s : Finset α) (F : α → psIdl (psIdl K dep) fun _ : κ => m + 1) (γ : α → ℝ)
    (hF : ∀ i ∈ s, ∀ b, (F i).coeff b ∈ smDep p dep K 1 (γ i)) :
    ∀ b, (∏ i ∈ s, F i).coeff b ∈ smDep p dep K 1 (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using depMembership_27 (p := p) (m := m)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact coeffMemDep (hF i (Finset.mem_insert_self i s))
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))
/-- 用外延性验证属于smDep。 -/
lemma denAux_5 {K σ : Type} [Field K] {r' r : ℕ} {γ : ℝ}
    {f : psIdl K fun _ : σ ⊕ Fin r => m + 1} (hf : f ∈ smDep p _ K 1 γ) :
    ev K _ (denAux (p := p) (m := m) K σ r' r) f ∈ smDep p _ K 1 γ := by
  let φ : (inrE fun _ : σ ⊕ Fin r => m + 1) →
      inrE fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1 :=
    fun v => ⟨(.inl v.1.1, v.1.2), v.2⟩
  have hφ : Function.Injective φ := by
    intro v w h
    apply Subtype.ext
    have h' := congrArg Subtype.val h
    simp only [φ, Prod.mk.injEq, Sum.inl.injEq] at h'
    exact Prod.ext h'.1 h'.2
  have he : ev K _ (denAux (p := p) (m := m) K σ r' r) f = rename φ f := by
    have : ev K _ (denAux (p := p) (m := m) K σ r' r) = rename φ := by
      apply MvPolynomial.algHom_ext
      intro v
      rw [APF.PPM.WCP.depEqCoeff, rename_X]
      simp only [denAux, APF.PPM.WCP.aevalId, WittVector.coeff_mk]
      split_ifs with h
      · rfl
      · exact absurd v.2 h
    rw [this]
  classical
  rw [he, depIffSupp]
  rw [depIffSupp] at hf
  intro a ha
  rw [support_rename_of_injective hφ, Finset.mem_image] at ha
  obtain ⟨c, hc, rfl⟩ := ha
  refine le_trans (le_of_eq ?_) (hf c hc)
  simp only [idlEqP, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  rfl
/-- 由多项式不等式推出属于smDep。 -/
lemma coeffMemMvPoly {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] (d : ℕ)
    (Q : psIdl K fun _ : ι => m + 1) (hQ : ∀ b ∈ Q.support, ∀ l, domDeg p b l ≤ (d + 1) * p ^ m)
    (a : ProjH fun _ : ι => m + 1) :
    APF.PPM.WCP.D p K a Q ∈
      smDep p _ K 1 (((card ι * (d + 1) : ℕ) : ℝ) - idlEqP p 1 a) := by
  rw [depIffSupp]
  intro c hc
  obtain ⟨b, hb, htwAux⟩ := add12 hc
  rw [depE, depE]
  have hsum : ∑ i, domDeg p b i = ∑ i, domDeg p c i + ∑ i, domDeg p a i := by
    rw [htwAux]; simp [Finset.sum_add_distrib]
  have hb' : ∑ i, domDeg p b i ≤ card ι * ((d + 1) * p ^ m) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset ι) (domDeg p b) ((d + 1) * p ^ m)
      (fun i _ => hQ b hb i)
    simpa using this
  have hp : (0 : ℝ) < (p : ℝ) ^ m := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  rw [div_le_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
  have h1 : ((∑ i, domDeg p c i : ℕ) : ℝ) + ((∑ i, domDeg p a i : ℕ) : ℝ) ≤
      ((card ι * ((d + 1) * p ^ m) : ℕ) : ℝ) := by
    exact_mod_cast hsum ▸ hb'
  push_cast at h1 ⊢
  nlinarith
/-- 改写后证明属于smDep。 -/
lemma aevalEqMemPow {ι K : Type} [Field K] (i : ι) :
    (aevalId p (fun _ : ι => m + 1) K i).coeff 0 ∈ smDep p _ K 1 (1 / (p : ℝ) ^ m) := by
  have : (aevalId p (fun _ : ι => m + 1) K i).coeff 0 = X ⟨(i, 0), Nat.succ_pos m⟩ := by
    simp [APF.PPM.WCP.aevalId, WittVector.coeff_mk]
  rw [this]
  exact addMemPow_2 _ rfl
/-- 由线性关系推出属于smDep。 -/
lemma elimCoeffDen_4 {K σ : Type} [Field K] [DecidableEq σ] {r' r : ℕ}
    (l : σ ⊕ Fin r) (k : Fin r' ⊕ Fin r) :
    elimCoeff_2 (denAux (p := p) (m := m) K σ r' r) (wittVector_54 K σ r' r) l k ∈
      smDep p _ K 1 (2 / (p : ℝ) ^ m) := by
  rcases k with a | k
  · have := mulDep (aevalEqMemPow (p := p) (m := m) (K := K) (Sum.inl l))
      (aevalEqMemPow (p := p) (m := m) (K := K) (Sum.inr (l, a)))
    refine fMemDep (le_of_eq ?_) this
    ring
  · simp only [elimCoeff_2, Sum.elim_inr]
    split_ifs
    · refine fMemDep ?_ (aevalEqMemPow (p := p) (m := m) (K := K) _)
      have : (0 : ℝ) ≤ 1 / (p : ℝ) ^ m := by positivity
      have h2 : 2 / (p : ℝ) ^ m = 2 * (1 / (p : ℝ) ^ m) := by ring
      linarith
    · exact Submodule.zero_mem _
omit [Fact p.Prime] in
/-- 改写后证明属于smDep。 -/
lemma depMembership_24 {ι κ K : Type} [CommRing K] {dep : ι → ℕ} {γ : ℝ} {c : psIdl K dep}
    (hc : c ∈ smDep p dep K 1 γ) (w : inrE fun _ : κ => m + 1) (b : ProjH fun _ : κ => m + 1) :
    (C c * X w : psIdl (psIdl K dep) fun _ : κ => m + 1).coeff b ∈ smDep p dep K 1 γ := by
  classical
  rw [coeff_C_mul, coeff_X]
  split_ifs
  · rw [mul_one]; exact hc
  · rw [mul_zero]; exact Submodule.zero_mem _
/-- 清分母后证明属于smDep。 -/
lemma elimCoeffDen_2 {K σ : Type} [Field K] [DecidableEq σ] {r' r : ℕ}
    (v : inrE fun _ : σ ⊕ Fin r => m + 1) (b : ProjH fun _ : Fin r' ⊕ Fin r => m + 1) :
    (∑ k, C (elimCoeff_2 (denAux (p := p) (m := m) K σ r' r) (wittVector_54 K σ r' r) v.1.1 k ^
        p ^ v.1.2) * (X ⟨(k, v.1.2), v.2⟩ : psIdl _ fun _ : Fin r' ⊕ Fin r => m + 1)).coeff b ∈
      smDep p _ K 1 (2 * natBd p v) := by
  rw [coeff_sum]
  refine Submodule.sum_mem _ fun k _ => depMembership_24 ?_ _ _
  refine fMemDep (le_of_eq ?_) (powMemDep_4 (elimCoeffDen_4 v.1.1 k) _)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [natBd]
  push_cast
  rw [pow_succ, pow_succ]
  field_simp
/-- 由线性关系推出属于smDep。 -/
lemma elimCoeffDen_3 {K σ : Type} [Field K] [DecidableEq σ] {r' r : ℕ} {θ : ℝ}
    (F : psIdl (psIdl K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) fun _ : σ ⊕ Fin r => m + 1)
    (hF : ∀ a, F.coeff a ∈ smDep p _ K 1 (θ - idlEqP p 1 a)) (hdegAux : ∀ a ∈ F.support, idlEqP p 1 a ≤ θ)
    (I : ProjH fun _ : Fin r' ⊕ Fin r => m + 1) :
    (degNeEval p m (elimCoeff_2 (denAux (p := p) (m := m) K σ r' r) (wittVector_54 K σ r' r))
      F).coeff I ∈
      smDep p _ K 1 (2 * θ) := by
  classical
  rw [F.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [degNeEval, aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  have hprodA := coeffMemDep_3 (p := p) (m := m) (K := K) a.support _ (fun v => a v * (2 * natBd p v))
    (fun v _ => coeffMemDep_2 (elimCoeffDen_2 (K := K) (σ := σ) (r' := r') (r := r) v) (a v))
  have hC : ∀ b, (C (F.coeff a) : psIdl _ fun _ : Fin r' ⊕ Fin r => m + 1).coeff b ∈
      smDep p _ K 1 (θ - idlEqP p 1 a) := by
    intro b
    rw [coeff_C]
    split_ifs
    · exact hF a
    · exact Submodule.zero_mem _
  have := coeffMemDep hC hprodA I
  refine fMemDep ?_ this
  have hsum : ∑ v ∈ a.support, (a v : ℝ) * (2 * natBd p v) = 2 * idlEqP p 1 a := by
    simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hsum]
  have := hdegAux a ha
  linarith
/-- 由线性关系推出属于smDep。 -/
lemma cardShift {K σ : Type} [Field K] [Fintype σ] [DecidableEq σ] {r' r : ℕ}
    (D w : ℕ) (Q : MatCoeffCarrier K (m + 1) (σ ⊕ Fin r))
    (hQ : ∀ a ∈ Q.support, ∀ l, domDeg p a l ≤ (D + 1) * p ^ m)
    (I : ProjH fun _ : Fin r' ⊕ Fin r => m + 1) :
    elimCoeffDen (p := p) (m := m) K σ r' r w Q I ∈
      smDep p _ K 1 (3 * (card (σ ⊕ Fin r) * (D + 1)) : ℕ) := by
  classical
  have hValuePos_26 : (0 : ℝ) ≤ ((card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) := by positivity
  have hF : ∀ a, (zRange p m w (shift p m (denAux (p := p) (m := m) K σ r' r) Q)).coeff a ∈
      smDep p _ K 1 (((card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) - idlEqP p 1 a) := by
    intro a
    rw [zRange, coeff_weightedHomogeneousComponent]
    split_ifs
    · rw [mvPolyEqCoeff_2]
      exact denAux_5 (coeffMemMvPoly D Q hQ a)
    · exact Submodule.zero_mem _
  have hdegAux : ∀ a ∈ (zRange p m w (shift p m (denAux (p := p) (m := m) K σ r' r) Q)).support,
      idlEqP p 1 a ≤ ((card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) := by
    intro a ha
    have hNeA := mem_support_iff.mp ha
    have h := hF a
    rw [depIffSupp] at h
    obtain ⟨c, hc⟩ : ((zRange p m w (shift p m (denAux (p := p) (m := m) K σ r' r) Q)).coeff
        a).support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun h => hNeA (support_eq_empty.mp h)
    have := h c hc
    have := valNonneg32 (p := p) c
    linarith
  refine fMemDep ?_ (elimCoeffDen_3 _ hF hdegAux I)
  push_cast
  push_cast at hValuePos_26
  linarith
/-- 改写后证明degNeEval恒等式。 -/
lemma linearMapAux {ι S : Type} [Fintype ι] [DecidableEq ι] [CommRing S]
    (P : psIdl S fun _ : ι => m + 1) :
    degNeEval p m (fun l k : ι => if l = k then (1 : S) else 0) P = P := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h : degNeEval p m (fun l k : ι => if l = k then (1 : S) else 0) = AlgHom.id S _ := by
    apply MvPolynomial.algHom_ext
    intro v
    simp only [degNeEval, aeval_X, AlgHom.id_apply]
    rw [Finset.sum_eq_single v.1.1]
    · simp
      rfl
    · intro k _ hk
      simp [Ne.symm hk, hp]
    · simp
  rw [h]
  rfl
/-- 逐点验证degNeEval非零。 -/
lemma elimCoeffNeZero (hInv : PrimeCharPCond_13) {K Ω σ κ : Type} [Field K] [CharP K p] [Field Ω]
    [Algebra K Ω] [Finite σ] [DecidableEq σ] [Fintype κ] {r' r : ℕ}
    (Q : MatCoeffCarrier K (m + 1) (σ ⊕ Fin r)) (x : Pt p (σ ⊕ Fin r) Ω) (A : σ ⊕ Fin r → κ → Ω)
    (ν : (σ ⊕ Fin r) × Fin r' → WittVector p Ω) (w : ℕ) (hx : ∀ l, (x l).coeff 0 ≠ 0)
    (hw : HermiteH p m w (shift p m x Q)) (hslAux : HermiteCondCond p m K x fun l k => (x l).coeff 0 * A l k)
    (hspanA : ∀ z : σ → Ω, ∃ (b : κ → Ω) (b' : Fin r' → Ω),
      ∀ s, z s = ∑ k, A (.inl s) k * b k + ∑ a, (ν (.inl s, a)).coeff 0 * b' a)
    (hP : zRange p m w (shift p m x Q) ≠ 0) :
    degNeEval p m (elimCoeff_2 x ν) (zRange p m w (shift p m x Q)) ≠ 0 := by
  have := Fintype.ofFinite σ
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  intro hT
  apply hP
  choose bbA hAddEqMatrixEq hbbImpl using fun l' : σ ⊕ Fin r => hspanA fun s =>
    (if (Sum.inl s : σ ⊕ Fin r) = l' then (1 : Ω) else 0) / (x (.inl s)).coeff 0
  let sgEquiv3 : Fin r' ⊕ Fin r → σ ⊕ Fin r → Ω := fun a l' => Sum.elim (fun a => hAddEqMatrixEq l' a)
    (fun k => (if (Sum.inr k : σ ⊕ Fin r) = l' then (1 : Ω) else 0) / (x (.inr k)).coeff 0 -
      ∑ a, (ν (.inr k, a)).coeff 0 * hAddEqMatrixEq l' a - ∑ k', A (.inr k) k' * bbA l' k') a
  let b : κ → σ ⊕ Fin r → Ω := fun k l' => bbA l' k
  have binLam : ∀ l l', (if l = l' then (1 : Ω) else 0) = ∑ a, elimCoeff_2 x ν l a * sgEquiv3 a l' +
      ∑ k, algebraMap Ω Ω ((x l).coeff 0 * A l k) * b k l' := by
    intro l l'
    rcases l with s | k
    · have h := hbbImpl l' s
      have hx0 := hx (.inl s)
      simp only [elimCoeff_2, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sgEquiv3, b,
        reduceCtorEq, ite_false, zero_mul, Finset.sum_const_zero, add_zero,
        Algebra.algebraMap_self, RingHom.id_apply]
      have e1 : ∑ a, (x (.inl s)).coeff 0 * (ν (.inl s, a)).coeff 0 * hAddEqMatrixEq l' a +
          ∑ k, (x (.inl s)).coeff 0 * A (.inl s) k * bbA l' k = (x (.inl s)).coeff 0 *
          (∑ k, A (.inl s) k * bbA l' k + ∑ a, (ν (.inl s, a)).coeff 0 * hAddEqMatrixEq l' a) := by
        simp only [mul_add, Finset.mul_sum, mul_assoc]
        ring
      rw [e1, ← h]
      field_simp
    · have hx0 := hx (.inr k)
      simp only [elimCoeff_2, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sgEquiv3, b,
        Algebra.algebraMap_self, RingHom.id_apply, Sum.inr.injEq, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      field_simp
      simp only [Finset.mul_sum, mul_assoc]
      ring
  have key := hInv p m K Ω (σ ⊕ Fin r) κ (σ ⊕ Fin r) Q x (fun l k => (x l).coeff 0 * A l k) w hw
    hslAux Ω (fun l l' => ∑ a, elimCoeff_2 x ν l a * sgEquiv3 a l') b
  have hfunAux : (fun l a => ∑ a', elimCoeff_2 x ν l a' * sgEquiv3 a' a +
      ∑ k, algebraMap Ω Ω ((fun l k => (x l).coeff 0 * A l k) l k) * b k a) =
      fun l k => if l = k then (1 : Ω) else 0 := by
    funext l a
    exact (binLam l a).symm
  rw [hfunAux, Algebra.algebraMap_self, MvPolynomial.map_id, linearMapAux, ← sumEq_25, hT, map_zero] at key
  exact key
end Section
end Arithmetic.V.SubIffFam.PrimeCharPCond_7
end
end
end
