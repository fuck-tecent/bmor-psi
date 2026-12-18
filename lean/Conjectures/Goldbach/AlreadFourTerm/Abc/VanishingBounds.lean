import Conjectures.Goldbach.AlreadFourTerm.Abc.IdealNorms
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M93498 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial NumberField
def wittVectorAevalEq_2 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K) :
    psIdl K (fun _ : ι × Fin d => n) →ₐ[K] psIdl K (fun _ : ι × Fin d => n) :=
  ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d,
    WittVector.map (C : K →+* psIdl K (fun _ : ι × Fin d => n)) (c q.2 a) * aevalId p (fun _ : ι × Fin d => n) K (q.1, a))
def PrimeWittVectorCond_23 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K)
    (ω : ι → ℝ) (a : ProjH (fun _ : ι × Fin d => n)),
    wittVectorAevalEq_2 p K ι d n c (monomial a 1) ∈ smDep2 p (fun _ : ι × Fin d => n) K (fun q => ω q.1) (idlEqP p (fun q => ω q.1) a)
def PrimeWittVectorCond_25 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K)
    (S : Type) [CommRing S] [Algebra K S] (z : Pt p (ι × Fin d) S),
    (ev K (fun _ : ι × Fin d => n) z).comp (wittVectorAevalEq_2 p K ι d n c) =
      ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d, WittVector.map (algebraMap K S) (c q.2 a) * z (q.1, a))
def PrimeCharPCond_112 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) (q : ι × Fin d),
    wittVectorAevalEq_2 p K ι d n c (grpOver p (fun _ : ι × Fin d => n) K (X q)) =
      grpOver p (fun _ : ι × Fin d => n) K (∑ a : Fin d, C (((c q.2 a).coeff 0) ^ p ^ (n - 1)) * X (q.1, a))
def PrimeCond_25 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν κ κ' φ : Type) (n k k' s : ℕ)
    (ψ : psIdl K (fun _ : ν => n) →ₐ[K] psIdl K (fun _ : ν => n)) (r : Pt p κ (psIdl K fun _ : ν => n))
    (r' : Pt p κ' (psIdl K fun _ : ν => n)) (τ τ' : ν → ℝ) (γ γ' : ℕ → ℝ) (U U' : ℕ → φ → psIdl K fun _ : ν => n),
    (smDep p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤ smDep p (fun _ : ν => n) K 1 k' →
    (∀ j < s, (smDep p (fun _ : ν => n) K 1 k ⊓ smDep p (fun _ : ν => n) K τ (γ j)).map ψ.toLinearMap ≤
      smDep p (fun _ : ν => n) K 1 k' ⊓ smDep p (fun _ : ν => n) K τ' (γ' j)) →
    (sm15 p K n k r).map ψ.toLinearMap ≤ sm15 p K n k' r' →
    (∀ j < s, ∀ f, ψ (U j f) ∈ Submodule.span K {U' j f}) →
    (null p K n k r τ γ U s).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' s
def PrimeSubmodDepCond_5 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν : Type) (n k : ℕ) (τ : ν → ℝ) (δ γ : ℝ), 0 ≤ δ →
    smDep p (fun _ : ν => n) K 1 k ⊓ smDep p (fun _ : ν => n) K τ γ ≤
      smDep p (fun _ : ν => n) K (fun l => τ l + δ) (γ + δ * k)
def PrimeWittVectorCond_33 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν κ : Type) (d n k : ℕ)
    (ψ : psIdl K (fun _ : ν => n) →ₐ[K] psIdl K (fun _ : ν => n)) (e : Fin d → Fin d → WittVector p K)
    (r r' : Pt p (κ × Fin d) (psIdl K fun _ : ν => n)),
    (∀ i q, ∀ j < n, (WittVector.map ψ.toRingHom (r (i, q))).coeff j =
      (∑ b : Fin d, WittVector.map (C : K →+* psIdl K (fun _ : ν => n)) (e q b) * r' (i, b)).coeff j) →
    (sm15 p K n k r).map ψ.toLinearMap ≤ sm15 p K n k r'
def NumFieldPolyCond_13 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (ι κ : Type) (n k : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ)
    (co : 𝓞 F →+ (Fin d → ℤ)) (ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ) (ρ : κ → MvPolynomial ι (𝓞 F))
    (p : ℕ) [Fact p.Prime] (σ : Fin d → (𝓞 F →+* WittVector p (ResGeo.PFC p))),
    NumFieldPolyRankNullData F d θ f Δ co → ¬ (p : ℤ) ∣ Δ → (∀ i, (ρ i).totalDegree ≤ k) →
    (∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (evalNe2 (Δ : 𝓞 F) (k + 1) (ρ i))) →
    ∀ i q, ∀ j < n,
      (WittVector.map (wittVectorAevalEq_2 p (ResGeo.PFC p) ι d n
          (fun q a => Ring.inverse (Δ : WittVector p (ResGeo.PFC p)) * σ q (θ ^ (a : ℕ)))).toRingHom
        (eval₂ ((WittVector.map C).comp (σ q))
          (fun l => aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (l, q)) (ρ i))).coeff j =
      (∑ b : Fin d, WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (fun _ : ι × Fin d => n))
          (Ring.inverse (Δ : WittVector p (ResGeo.PFC p)) ^ (k + 1) * σ q (θ ^ (b : ℕ))) *
        aeval (aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p)) (ρ' (i, b))).coeff j
def NumFieldPolyCond_21 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ))
    (Nf : MvPolynomial (Fin d) ℤ) (p : ℕ) [Fact p.Prime] (σ : Fin d → (𝓞 F →+* WittVector p (ResGeo.PFC p))),
    NumFieldPolyRankNullData F d θ f Δ co → (∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ))) →
    (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (ResGeo.PFC p))) →
    ∏ i : Fin d, ∑ a : Fin d, C (σ i (θ ^ (a : ℕ))) * X a = map (Int.castRingHom _) Nf
def PrimeCondCond_17 : Prop :=
  PrimeWittVectorCond_23 → PrimeWittVectorCond_25 → PrimeCharPCond_112 → PrimeCond_25 → PrimeSubmodDepCond_5 → PrimeWittVectorCond_33 → NumFieldPolyCond_13 → NumFieldPolyCond_21 → NumFieldPolyCond_15
def PrimePolyCond_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f : Polynomial ℤ) (a : ResGeo.PFC p), f.Monic → Polynomial.aeval a f = 0 →
    Polynomial.aeval a (Polynomial.derivative f) ≠ 0 →
    ∃ α : WittVector p (ResGeo.PFC p), Polynomial.aeval α f = 0 ∧ α.coeff 0 = a
def ArithCond_316 : Prop := PrimePolyCond_4 → NumFieldPolyCond_11
end Arithmetic
end
end
/- P.M81298 -/
section
noncomputable section
namespace Arithmetic
namespace VerschiebungFrobeniusExistsEqPowTheory
open APF Polynomial
section Witt
variable (p : ℕ) [hp : Fact p.Prime] {k : Type} [Field k] [CharP k p]
theorem wittVectorEqCoeff_30 (y : WittVector p k) : ∀ n : ℕ,
    (∀ i < n, (y * (p : WittVector p k) ^ n).coeff i = 0) ∧
      ∀ i, (y * (p : WittVector p k) ^ n).coeff (i + n) = y.coeff i ^ p ^ n := by
  intro n
  induction n with
  | zero => exact ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun i => by simp⟩
  | succ n ih =>
    have e : y * (p : WittVector p k) ^ (n + 1) =
        WittVector.verschiebung (WittVector.frobenius (y * (p : WittVector p k) ^ n)) := by
      rw [WittVector.verschiebung_frobenius, pow_succ, mul_assoc]
    rw [e]
    refine ⟨fun i hi => ?_, fun i => ?_⟩
    · cases i with
      | zero => exact WittVector.verschiebung_coeff_zero _
      | succ j =>
        rw [WittVector.verschiebung_coeff_succ, WittVector.coeff_frobenius_charP, ih.1 j (by omega),
          zero_pow hp.out.ne_zero]
    · rw [show i + (n + 1) = (i + n) + 1 by omega, WittVector.verschiebung_coeff_succ,
        WittVector.coeff_frobenius_charP, ih.2 i, ← pow_mul, ← pow_succ]
variable [PerfectRing k p]
theorem wittVectorIffCoeff_2 (n : ℕ) (x : WittVector p k) :
    (p : WittVector p k) ^ n ∣ x ↔ ∀ i < n, x.coeff i = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ i hi
    rw [mul_comm]
    exact (wittVectorEqCoeff_30 p y n).1 i hi
  · intro h
    by_cases hx : x = 0
    · rw [hx]; exact dvd_zero _
    obtain ⟨m, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul x hx
    by_cases hmn : n ≤ m
    · exact (pow_dvd_pow _ hmn).mul_right _
    · exfalso
      have h1 := h m (by omega)
      have h2 := (wittVectorEqCoeff_30 p b m).2 0
      rw [zero_add, mul_comm] at h2
      rw [h2] at h1
      exact hb (pow_eq_zero_iff (pow_ne_zero _ hp.out.ne_zero) |>.mp h1)
omit [PerfectRing k p] in
theorem wittVectorIffCoeff_4 (n : ℕ) (x y : WittVector p k) :
    WittVector.truncate n x = WittVector.truncate n y ↔ ∀ i < n, x.coeff i = y.coeff i := by
  constructor
  · intro h i hi
    have := congrArg (fun t => TruncatedWittVector.coeff ⟨i, hi⟩ t) h
    simpa [WittVector.coeff_truncate] using this
  · intro h
    ext i
    simp [WittVector.coeff_truncate, h i i.2]
omit [PerfectRing k p] in
theorem coeffIff_21 (n : ℕ) (x y : WittVector p k) :
    (∀ i < n, (x - y).coeff i = 0) ↔ ∀ i < n, x.coeff i = y.coeff i := by
  have h0 : ∀ i < n, (x - y).coeff i = 0 ↔ (x - y).coeff i = (0 : WittVector p k).coeff i := by
    intro i _; simp
  rw [← wittVectorIffCoeff_4 p n x y, ← sub_eq_zero, ← map_sub, ← (WittVector.truncate n).map_zero,
    wittVectorIffCoeff_4 p n (x - y) 0]
  simp
theorem idealIffCoeff_4 (n : ℕ) (x : WittVector p k) :
    x ∈ ((Ideal.span {(p : WittVector p k)}) ^ n • ⊤ : Submodule (WittVector p k) (WittVector p k)) ↔
      ∀ i < n, x.coeff i = 0 := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact wittVectorIffCoeff_2 p n x
theorem sMODIffCoeff_2 (n : ℕ) (x y : WittVector p k) :
    x ≡ y [SMOD ((Ideal.span {(p : WittVector p k)}) ^ n • ⊤ : Submodule (WittVector p k) (WittVector p k))] ↔
      ∀ i < n, x.coeff i = y.coeff i := by
  rw [SModEq.sub_mem, idealIffCoeff_4, coeffIff_21]
theorem completeSpace : IsAdicComplete (Ideal.span {(p : WittVector p k)}) (WittVector p k) where
  haus' x hx := by
    ext i
    have := (sMODIffCoeff_2 p (i + 1) x 0).1 (hx (i + 1)) i (Nat.lt_succ_self i)
    simpa using this
  prec' f hf := by
    refine ⟨WittVector.mk p (fun i => (f (i + 1)).coeff i), fun n => ?_⟩
    rw [sMODIffCoeff_2]
    intro i hi
    exact ((sMODIffCoeff_2 p (i + 1) _ _).1 (hf (Nat.succ_le_of_lt hi)) i (Nat.lt_succ_self i)).symm
end Witt
end VerschiebungFrobeniusExistsEqPowTheory
open APF VerschiebungFrobeniusExistsEqPowTheory in
theorem haveICharP_8 : PrimePolyCond_4 := by
  intro p _ f a hmonAux oneLeExpExp hderAux
  haveI : CharP (ResGeo.PFC p) p := inferInstance
  haveI : PerfectRing (ResGeo.PFC p) p := inferInstance
  haveI := completeSpace p (k := ResGeo.PFC p)
  haveI := IsAdicComplete.henselianRing (WittVector p (ResGeo.PFC p)) (Ideal.span {(p : WittVector p (ResGeo.PFC p))})
  have c0 : ∀ x : WittVector p (ResGeo.PFC p), ∀ g : Polynomial ℤ,
      (Polynomial.aeval x g).coeff 0 = Polynomial.aeval (x.coeff 0) g := by
    intro x g
    have := Polynomial.hom_eval₂ g (algebraMap ℤ (WittVector p (ResGeo.PFC p)))
      (WittVector.constantCoeff (p := p) (R := ResGeo.PFC p)) x
    rw [Polynomial.aeval_def, Polynomial.aeval_def]
    convert this using 2
    all_goals first | rfl | exact RingHom.ext_int _ _
  have h1 : ∀ z : WittVector p (ResGeo.PFC p), z ∈ Ideal.span {(p : WittVector p (ResGeo.PFC p))} ↔ z.coeff 0 = 0 := by
    intro z
    rw [Ideal.mem_span_singleton, ← pow_one (p : WittVector p (ResGeo.PFC p)), wittVectorIffCoeff_2]
    exact ⟨fun h => h 0 Nat.one_pos, fun h i hi => by rw [Nat.lt_one_iff.mp hi]; exact h⟩
  set F := f.map (algebraMap ℤ (WittVector p (ResGeo.PFC p))) with hF
  obtain ⟨α, hRootsEqMultiset, hα⟩ := HenselianRing.is_henselian F (hmonAux.map _) (WittVector.teichmuller p a) (by
      rw [h1, hF, Polynomial.eval_map_algebraMap, c0, WittVector.teichmuller_coeff_zero]
      exact oneLeExpExp) (by
      rw [hF, Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
      refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero _ ?_)
      rw [c0, WittVector.teichmuller_coeff_zero]
      exact hderAux)
  refine ⟨α, ?_, ?_⟩
  · have := hRootsEqMultiset
    rwa [Polynomial.IsRoot, hF, Polynomial.eval_map_algebraMap] at this
  · have := (coeffIff_21 p 1 α (WittVector.teichmuller p a)).1 (fun i hi => by
      rw [Nat.lt_one_iff.mp hi]; exact (h1 _).1 hα) 0 Nat.one_pos
    rw [this, WittVector.teichmuller_coeff_zero]
end Arithmetic
end
end
/- P.M04713 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial
theorem mvPolyAlgHomExt : PrimeWittVectorCond_25 := by
  intro p _ K _ ι d n c S _ _ z
  refine MvPolynomial.algHom_ext fun v => ?_
  obtain ⟨⟨q, j⟩, hj⟩ := v
  have hjn : j < n := hj
  rw [AlgHom.comp_apply]
  have e1 := depEqCoeff (K := K) (dep := fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d, WittVector.map (algebraMap K S) (c q.2 a) * z (q.1, a)) ⟨(q, j), hj⟩
  rw [e1]
  unfold wittVectorAevalEq_2
  have e2 := depEqCoeff (K := K) (dep := fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d,
    WittVector.map (C : K →+* psIdl K (fun _ : ι × Fin d => n)) (c q.2 a) * aevalId p (fun _ : ι × Fin d => n) K (q.1, a)) ⟨(q, j), hj⟩
  rw [e2]
  let f : psIdl K (fun _ : ι × Fin d => n) →+* S := (ev K (fun _ : ι × Fin d => n) z : psIdl K _ →+* S)
  have h1 : ev K (fun _ : ι × Fin d => n) z
      ((∑ a : Fin d, WittVector.map (C : K →+* psIdl K (fun _ : ι × Fin d => n)) (c q.2 a) *
        aevalId p (fun _ : ι × Fin d => n) K (q.1, a)).coeff j) =
      (WittVector.map f (∑ a : Fin d, WittVector.map (C : K →+* psIdl K (fun _ : ι × Fin d => n)) (c q.2 a) *
        aevalId p (fun _ : ι × Fin d => n) K (q.1, a))).coeff j := by
    rw [WittVector.map_coeff]
    rfl
  rw [h1]
  refine (DepVec.wittIffCoeff (n := n)).1 ?_ j hjn
  simp only [map_sum, map_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  · congr 1
    ext i
    rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
    exact MvPolynomial.aeval_C _ _
  · exact wittVecE2 (K := K) (dep := fun _ : ι × Fin d => n) z (q.1, a)
end Arithmetic
end
end
/- P.M05100 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
namespace GenInverseMulCancelTheory
open APF APF.PPM.WCP MvPolynomial NumberField
section Gen
variable {K : Type} [Field K]
theorem toLinearMapLeN {σ₀ : Type} (ψ : MvPolynomial σ₀ K →ₐ[K] MvPolynomial σ₀ K)
    (M N : Submodule K (MvPolynomial σ₀ K))
    (h : ∀ P ∈ M, ∀ a ∈ P.support, ψ (monomial a 1) ∈ N) : M.map ψ.toLinearMap ≤ N := by
  rintro _ ⟨P, hP, rfl⟩
  rw [AlgHom.toLinearMap_apply, P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have e : monomial a (P.coeff a) = P.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul]
  exact N.smul_mem _ (h P hP a ha)
theorem qMemDep_12 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : psIdl K dep}
    (h : Q ∈ smDep2 p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ smDep p dep K ω γ' :=
  depIffSupp.2 fun b hb => (depIffSupp2.1 h b hb).le.trans hγ
theorem qMemDep_5 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : psIdl K dep}
    (h : Q ∈ smDep p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ smDep p dep K ω γ' :=
  depIffSupp.2 fun b hb => (depIffSupp.1 h b hb).trans hγ
theorem unfoldSubmodLe (p : ℕ) [Fact p.Prime] {ν κ : Type} (n : ℕ) {k k' : ℕ} (hk : k ≤ k')
    (r : Pt p κ (psIdl K fun _ : ν => n)) : sm15 p K n k r ≤ sm15 p K n k' r := by
  unfold sm15
  refine Submodule.map_mono (inf_le_inf_left _ fun Q hQ => qMemDep_5 hQ ?_)
  exact_mod_cast hk
end Gen
theorem kLeBlockSize (k : ℕ) : k ≤ blockSize k := (Nat.le_self_pow two_ne_zero k).trans (powLeBlockSize k)
section inverseAux_5
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p]
theorem coeffEq_386 {d : ℕ} {ι : Type} (l : ι) (m : ℕ) (δ : WittVector p K)
    (w : Fin d → Fin d → WittVector p K) (Nf : MvPolynomial (Fin d) ℤ)
    (hN : ∏ i : Fin d, ∑ a : Fin d, C (w i a) * X a = map (Int.castRingHom _) Nf) :
    (∏ i : Fin d, ∑ a : Fin d, C (((δ * w i a).coeff 0) ^ p ^ m) * X (l, a) : MvPolynomial (ι × Fin d) K) =
      C ((δ.coeff 0 ^ p ^ m) ^ d) * rename (fun a => (l, a)) (map (Int.castRingHom K) Nf) := by
  have hφ : ((iterateFrobenius K p m).comp (WittVector.constantCoeff (p := p) (R := K))).comp
      (Int.castRingHom (WittVector p K)) = Int.castRingHom K := RingHom.ext_int _ _
  have h2 : map (Int.castRingHom K) Nf =
      map ((iterateFrobenius K p m).comp (WittVector.constantCoeff (p := p) (R := K)))
        (∏ i : Fin d, ∑ a : Fin d, C (w i a) * X a) := by
    rw [hN, map_map, hφ]
  have hcc : ∀ x : WittVector p K, WittVector.constantCoeff (p := p) (R := K) x = x.coeff 0 := fun _ => rfl
  rw [h2]
  simp only [map_prod, map_sum, map_mul, map_C, map_X, rename_C, rename_X, RingHom.coe_comp,
    Function.comp_apply, iterateFrobenius_def, hcc, WittVector.mul_coeff_zero, mul_pow]
  simp only [mul_assoc, ← Finset.mul_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, map_pow]
end inverseAux_5
theorem inverseMemSubmod (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] (n : ℕ) (θ : 𝓞 F) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ)
    (z : ι → 𝓞 F) (u : ℕ → ι) (σ : Fin d → (𝓞 F →+* (WittVector p (ResGeo.PFC p)))) (inverseAux_4 : PrimeCharPCond_112)
    (hN : ∏ i : Fin d, ∑ a : Fin d, C (σ i (θ ^ (a : ℕ))) * X a = map (Int.castRingHom _) Nf) (j e : ℕ) :
    (wittVectorAevalEq_2 p (ResGeo.PFC p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ q (θ ^ (a : ℕ)))) ((∏ i, grpOver p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (X (u j, i))) ^ e) ∈
      Submodule.span (ResGeo.PFC p) {grpOver p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (MvPolynomial.map (Int.castRingHom _) (mvPolyAux_367 co Nf z u j)) ^ e} := by
  have hB' : ∀ i : Fin d, (wittVectorAevalEq_2 p (ResGeo.PFC p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ q (θ ^ (a : ℕ)))) (grpOver p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (X (u j, i))) =
      grpOver p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (∑ a : Fin d, C (((Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ i (θ ^ (a : ℕ))).coeff 0) ^ p ^ (n - 1)) *
        X (u j, a)) := fun i => inverseAux_4 p (ResGeo.PFC p) ι d n _ (u j, i)
  have hA : (wittVectorAevalEq_2 p (ResGeo.PFC p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ q (θ ^ (a : ℕ)))) (∏ i, grpOver p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (X (u j, i))) =
      (((Ring.inverse (Δ : (WittVector p (ResGeo.PFC p)))).coeff 0 ^ p ^ (n - 1)) ^ d) •
        grpOver p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (rename (fun a => (u j, a)) (map (Int.castRingHom (ResGeo.PFC p)) Nf)) := by
    rw [map_prod, Finset.prod_congr rfl fun i _ => hB' i, ← map_prod (grpOver p (fun _ : ι × Fin d => n) (ResGeo.PFC p)),
      coeffEq_386 p (u j) (n - 1) _ (fun i a => σ i (θ ^ (a : ℕ))) Nf hN, ← smul_eq_C_mul, map_smul]
  obtain ⟨E, hE, hE2Aux⟩ : ∃ E : ℤ, mvPolyAux_367 co Nf z u j = C E * rename (fun a => (u j, a)) Nf ∧ E * E = 1 :=
    ⟨_, rfl, by split_ifs <;> norm_num⟩
  have hU : grpOver p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (MvPolynomial.map (Int.castRingHom _) (mvPolyAux_367 co Nf z u j)) =
      (E : (ResGeo.PFC p)) • grpOver p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (rename (fun a => (u j, a)) (map (Int.castRingHom (ResGeo.PFC p)) Nf)) := by
    rw [hE, map_mul, map_C, map_rename, Int.coe_castRingHom, ← smul_eq_C_mul, map_smul]
  have hMap_3 : (E : (ResGeo.PFC p)) * (E : (ResGeo.PFC p)) = 1 := by rw [← Int.cast_mul, hE2Aux, Int.cast_one]
  rw [map_pow, hA, hU, smul_pow, smul_pow]
  refine Submodule.mem_span_singleton.2 ⟨(((Ring.inverse (Δ : (WittVector p (ResGeo.PFC p)))).coeff 0 ^ p ^ (n - 1)) ^ d) ^ e * (E : (ResGeo.PFC p)) ^ e, ?_⟩
  rw [smul_smul, mul_assoc, ← mul_pow, hMap_3, one_pow, mul_one]
theorem wittVectorEq (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ} (θ : 𝓞 F) (Δ : ℤ)
    (co : 𝓞 F →+ (Fin d → ℤ)) (σ : 𝓞 F →+* (WittVector p (ResGeo.PFC p))) (integerAux_22 : ¬ (p : ℤ) ∣ Δ)
    (hcoAux : ∀ x : 𝓞 F, (Δ : 𝓞 F) * x = ∑ a : Fin d, co x a • θ ^ (a : ℕ)) (x : 𝓞 F) :
    ∑ a : Fin d, WittVector.map (algebraMap (ResGeo.PFC p) (ResGeo.PFC p)) (Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ (θ ^ (a : ℕ))) *
      ((co x a : ℤ) : (WittVector p (ResGeo.PFC p))) = σ x := by
  have hmapAux : ∀ w : (WittVector p (ResGeo.PFC p)), WittVector.map (algebraMap (ResGeo.PFC p) (ResGeo.PFC p)) w = w := fun w =>
    WittVector.ext fun i => by rw [WittVector.map_coeff]; rfl
  have hu : IsUnit (Δ : (WittVector p (ResGeo.PFC p))) := by
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    have h0 : (Δ : (WittVector p (ResGeo.PFC p))).coeff 0 = (Δ : (ResGeo.PFC p)) :=
      map_intCast (WittVector.constantCoeff (p := p) (R := (ResGeo.PFC p))) Δ
    rw [h0]
    intro h
    exact integerAux_22 ((CharP.intCast_eq_zero_iff (ResGeo.PFC p) p Δ).1 h)
  simp only [hmapAux]
  calc ∑ a : Fin d, Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ (θ ^ (a : ℕ)) * ((co x a : ℤ) : (WittVector p (ResGeo.PFC p))) =
        Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ ((Δ : 𝓞 F) * x) := by
        rw [hcoAux x, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_zsmul, zsmul_eq_mul]
        ring
    _ = σ x := by rw [map_mul, map_intCast, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
end GenInverseMulCancelTheory
open APF APF.PPM.WCP MvPolynomial NumberField
theorem inlInr_74 : PrimeCondCond_17 := by
  intro lKCond hVolumeBound inverseAux_4 reflAux_12 inlInr_149 inlInr inlInr_151 inlInr_153 F _ _ d ι κ _ _ _ n s k θ f Δ co Nf ρ' z ρ u g τ γ p _ σ hθ inlInr_152 _hn hEvalEqNorm hρ hrel integerAux_22 hσ hvan G hG
  have hN := inlInr_153 F d θ f Δ co Nf p σ hθ hEvalEqNorm hσ
  have hvAux : ev (ResGeo.PFC p) (fun _ : ι × Fin d => n) (wittVec2 p (ResGeo.PFC p) (fun q : ι × Fin d => co (z q.1) q.2)) ((wittVectorAevalEq_2 p (ResGeo.PFC p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ q (θ ^ (a : ℕ)))) G) = 0 := by
    refine hvan _ (reflAux_12 p (ResGeo.PFC p) (ι × Fin d) (κ × Fin d) (κ × Fin d) Unit n k (blockSize k) s (wittVectorAevalEq_2 p (ResGeo.PFC p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ q (θ ^ (a : ℕ)))) (fun q : κ × Fin d => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (l, q.2)) (ρ q.1)) (fun i : κ × Fin d => aeval (aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p)) (ρ' i))
      (fun q => τ q.1) (fun q => τ q.1 + arithmeticAux_66 k) γ (fun j => γ j + arithmeticAux_66 k * k)
      (fun j _ => (∏ i, grpOver p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (X (u j, i))) ^ g j)
      (fun j _ => grpOver p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (MvPolynomial.map (Int.castRingHom _) (mvPolyAux_367 co Nf z u j)) ^ g j)
      ?_ ?_ ?_ ?_ (Submodule.mem_map_of_mem hG))
    · refine GenInverseMulCancelTheory.toLinearMapLeN _ _ _ fun P hP a ha => ?_
      have hd := lKCond p (ResGeo.PFC p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ q (θ ^ (a : ℕ))) (fun _ => 1) a
      refine GenInverseMulCancelTheory.qMemDep_12 hd ?_
      have h1 : idlEqP p (fun q : ι × Fin d => (fun _ : ι => (1 : ℝ)) q.1) a ≤ k := depIffSupp.1 hP a ha
      exact h1.trans (by exact_mod_cast GenInverseMulCancelTheory.kLeBlockSize k)
    · intro j _
      refine GenInverseMulCancelTheory.toLinearMapLeN _ _ _ fun P hP a ha => ?_
      have hP1 : idlEqP p (fun q : ι × Fin d => (fun _ : ι => (1 : ℝ)) q.1) a ≤ k :=
        depIffSupp.1 (Submodule.mem_inf.1 hP).1 a ha
      have hP2 : idlEqP p (fun q : ι × Fin d => τ q.1) a ≤ γ j := depIffSupp.1 (Submodule.mem_inf.1 hP).2 a ha
      have hd1Aux := GenInverseMulCancelTheory.qMemDep_12 (lKCond p (ResGeo.PFC p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ q (θ ^ (a : ℕ))) (fun _ => 1) a) hP1
      have hd2Impl := GenInverseMulCancelTheory.qMemDep_12 (lKCond p (ResGeo.PFC p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ q (θ ^ (a : ℕ))) τ a) hP2
      have hδ : (0 : ℝ) ≤ arithmeticAux_66 k := by unfold arithmeticAux_66; positivity
      have h3 := inlInr_149 p (ResGeo.PFC p) (ι × Fin d) n k (fun q => τ q.1) (arithmeticAux_66 k) (γ j) hδ (Submodule.mem_inf.2 ⟨hd1Aux, hd2Impl⟩)
      exact Submodule.mem_inf.2 ⟨GenInverseMulCancelTheory.qMemDep_5 hd1Aux (by exact_mod_cast GenInverseMulCancelTheory.kLeBlockSize k), h3⟩
    · exact (inlInr p (ResGeo.PFC p) (ι × Fin d) κ d n k (wittVectorAevalEq_2 p (ResGeo.PFC p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ q (θ ^ (a : ℕ)))) (fun q b => Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) ^ (k + 1) * σ q (θ ^ (b : ℕ))) (fun q : κ × Fin d => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (l, q.2)) (ρ q.1)) (fun i : κ × Fin d => aeval (aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p)) (ρ' i))
        (inlInr_151 F d ι κ n k θ f Δ co ρ' ρ p σ hθ integerAux_22 hρ hrel)).trans
        (GenInverseMulCancelTheory.unfoldSubmodLe p n (GenInverseMulCancelTheory.kLeBlockSize k) _)
    · intro j _ _
      exact GenInverseMulCancelTheory.inverseMemSubmod p n θ Δ co Nf z u σ inverseAux_4 hN j (g j)
  have hE := hVolumeBound p (ResGeo.PFC p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ q (θ ^ (a : ℕ))) (ResGeo.PFC p) (wittVec2 p (ResGeo.PFC p) (fun q : ι × Fin d => co (z q.1) q.2))
  have hptAux : (fun q : ι × Fin d => ∑ a : Fin d, WittVector.map (algebraMap (ResGeo.PFC p) (ResGeo.PFC p)) ((fun q a => Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ q (θ ^ (a : ℕ))) q.2 a) *
      wittVec2 p (ResGeo.PFC p) (fun q : ι × Fin d => co (z q.1) q.2) (q.1, a)) = fun q => σ q.2 (z q.1) :=
    funext fun q => GenInverseMulCancelTheory.wittVectorEq p θ Δ co (σ q.2) integerAux_22 hθ.coord (z q.1)
  have key : ev (ResGeo.PFC p) (fun _ : ι × Fin d => n) (fun q : ι × Fin d => σ q.2 (z q.1)) =
      (ev (ResGeo.PFC p) (fun _ : ι × Fin d => n) (wittVec2 p (ResGeo.PFC p) (fun q : ι × Fin d => co (z q.1) q.2))).comp (wittVectorAevalEq_2 p (ResGeo.PFC p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (ResGeo.PFC p))) * σ q (θ ^ (a : ℕ)))) :=
    (congrArg (ev (ResGeo.PFC p) (fun _ : ι × Fin d => n)) hptAux.symm).trans hE.symm
  exact (DFunLike.congr_fun key G).trans (by rw [AlgHom.comp_apply]; exact hvAux)
end Arithmetic
end
end
/- P.M07721 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial
theorem aevalEqEqCoeff_7 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) (l : ι × Fin d) :
    wittVectorAevalEq_2 p K ι d n c ((aevalId p (fun _ : ι × Fin d => n) K l).coeff 0) =
      ∑ a : Fin d, C ((c l.2 a).coeff 0) * (aevalId p (fun _ : ι × Fin d => n) K (l.1, a)).coeff 0 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h0 : ∀ m : ι × Fin d, (aevalId p (fun _ : ι × Fin d => 0) K m).coeff 0 = 0 := fun m => by
      simp [aevalId]
    simp [h0]
  · have hX : (aevalId p (fun _ : ι × Fin d => n) K l).coeff 0 = X (⟨(l, 0), hn⟩ : inrE fun _ : ι × Fin d => n) := by
      simp [aevalId, hn]
      try rfl
    rw [hX, wittVectorAevalEq_2, ev]
    erw [aeval_X]
    change WittVector.constantCoeff (∑ a : Fin d, _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul]
    simp [WittVector.constantCoeff_apply, WittVector.map_coeff]
theorem aevalEqCoeff : PrimeCharPCond_112 := by
  intro p _ K _ _ ι _ _ d n c q
  have hb : ∀ m : ι × Fin d, grpOver p (fun _ : ι × Fin d => n) K (X m) =
      (aevalId p (fun _ : ι × Fin d => n) K m).coeff 0 ^ p ^ (n - 1) := fun m => by
    rw [grpOver, aeval_X]
  rw [hb, map_pow, aevalEqEqCoeff_7, sum_pow_char_pow, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, hb, mul_pow, grpOver, aeval_C, algebraMap_eq, map_pow]
end Arithmetic
end
end
/- P.M15300 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial NumberField
theorem blockSizeAux_13 (h1 : NumFieldFinrankCond_95) (h2 : NumFieldPolyCond_20) (h3 : NumFieldPolyCond_9) (h4 : NumFieldPolyCond_11) (h5 : NumFieldPolyCond_19) (h6Aux : NumFieldPolyCond_15) :
    BlockSizeCardCond blockSize := by
  classical
  refine ⟨powLeBlockSize, ?_⟩
  intro d ι κ _ _ n s k J₀ Q hι hκ hd hn0Aux hn hs hC
  intro F _ _ hF J z ρ u g τ γ M hJ₀ isCoprimeIdeal_4 hz hρ hu hM hNormBound_4
  obtain ⟨θ, f, Δ, co, hT⟩ := h1 F d hF
  obtain ⟨Nf, hNdImpl, hNBound_5, hNe⟩ := h2 F d θ f Δ co hT
  have hQPos : (0 : ℝ) < (((Q + 1) * blockSize k : ℕ) : ℝ) :=
    Nat.cast_pos.2 (Nat.mul_pos (Nat.succ_pos Q) (blockSizePos k))
  obtain ⟨ρ', hNatBd2, continuousAux_99, hErrEqMulLeMulOfNonnegRight⟩ := h3 F d k θ f Δ co hT ι κ ρ (J / (((Q + 1) * blockSize k : ℕ) : ℝ))
    (fun i => (hρ i).1) (fun i a => (le_div_iff₀' hQPos).2 ((hρ i).2.1 a))
  obtain ⟨p, hp, integerAux_22, hpk, hvan⟩ := h5 F d ι κ n s k J₀ Q θ f Δ co Nf ρ' J z ρ u g τ γ M hT hι hκ hd hn0Aux hn hs
    hNdImpl hNBound_5 hNe hNatBd2 continuousAux_99 hErrEqMulLeMulOfNonnegRight hC hJ₀ isCoprimeIdeal_4 hz hρ hu hM hNormBound_4
  have hΔ : ¬ (p : ℤ) ∣ Δ := fun h => integerAux_22 (dvd_mul_of_dvd_right h M)
  obtain ⟨σ, hσ⟩ := h4 F d θ f Δ co hT p hΔ
  refine ⟨p, hp, σ, fun h => integerAux_22 (dvd_mul_of_dvd_left h Δ),
    lt_of_le_of_lt (le_trans (Nat.le_self_pow two_ne_zero k) (powLeBlockSize k)) hpk, hσ, ?_⟩
  exact h6Aux F d ι κ n s k θ f Δ co Nf ρ' z ρ u g τ γ p σ hT hd hn0Aux hNe (fun i => (hρ i).1) hErrEqMulLeMulOfNonnegRight hΔ hσ hvan
theorem blockSizeAux_8 (t0 : ArithCond_298) (t1 : NumFieldFinrankCond_201) (t2 : NumFieldFinrankCond_205) (t3A : NumFieldPolyCond_10) (univPiFinset : NumFieldPolyCond_12)
    (n1 : NumFieldPolyCond_20) (r1 : NumFieldPolyCond_9) (e0 : ArithCond_316) (e1 : PrimePolyCond_4) (a1 : NumFieldPolyCond_19)
    (x0 : PrimeCondCond_17) (x1 : PrimeWittVectorCond_23) (x2Aux : PrimeWittVectorCond_25) (powBdA2 : PrimeCharPCond_112) (powBd8 : PrimeCond_25) (valPos6 : PrimeSubmodDepCond_5) (powBdBdLe : PrimeWittVectorCond_33)
    (mulLePow7 : NumFieldPolyCond_13) (powBd43 : NumFieldPolyCond_21) : BlockSizeCardCond blockSize :=
  blockSizeAux_13 (t0 t1 t2 t3A univPiFinset) n1 r1 (e0 e1) a1 (x0 x1 x2Aux powBdA2 powBd8 valPos6 powBdBdLe mulLePow7 powBd43)
end Arithmetic
end
end
/- P.M28980 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial NumberField
namespace AbsAbsCoeffRenameEqZeroTheory
theorem valueEqZero_439 : intHt 0 = 0 := by simp [intHt]
theorem arithmeticBound (x y : ℤ) : intHt (x * y) ≤ intHt x + intHt y := by
  unfold intHt
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)
theorem unfoldLogLeLogLe_2 {x y : ℤ} (h : |x| ≤ |y|) : intHt x ≤ intHt y := by
  unfold intHt
  refine Real.log_le_log (by positivity) (max_le_max le_rfl ?_)
  exact_mod_cast h
theorem unfoldCastAbsEq (x : ℤ) : intHt |x| = intHt x := by
  unfold intHt
  rw [Int.cast_abs, abs_abs]
theorem powLeMul_5 (x : ℤ) (n : ℕ) : intHt (x ^ n) ≤ n * intHt x := by
  induction n with
  | zero => simp [intHt]
  | succ n ih =>
    rw [pow_succ]
    have := arithmeticBound (x ^ n) x
    push_cast
    linarith
theorem mulEq_559 (b : Prop) [Decidable b] (r : ℤ) : intHt ((if b then 1 else -1) * r) = intHt r := by
  split_ifs
  · rw [one_mul]
  · unfold intHt
    rw [neg_one_mul, Int.cast_neg, abs_neg]
theorem oneLePrimitiveElementConstant (k : ℕ) : 1 ≤ primitiveElementConstant k := Nat.succ_le_of_lt (by unfold primitiveElementConstant; positivity)
theorem primitiveElementConstantBound_3 {d k : ℕ} (h : d ≤ k) : primitiveElementConstant d ≤ primitiveElementConstant k := by
  unfold primitiveElementConstant
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
theorem normFormConstantBound {d k : ℕ} (h : d ≤ k) : normFormConstant d ≤ normFormConstant k := by
  unfold normFormConstant
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
theorem unfoldMulLeMulLeftLe {d k : ℕ} (h : d ≤ k) : kappa1 d k ≤ kappa1 k k := by
  unfold kappa1
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
theorem primitiveElementConstantLeBlock (k : ℕ) : 32 * (k + 1) ^ 2 * primitiveElementConstant k ≤ blockSize k := by
  unfold blockSize
  exact Nat.mul_le_mul_left _ (by omega)
theorem primitiveElementConstantLeBlock_2 (k : ℕ) : kappa1 k k + primitiveElementConstant k ≤ blockSize k := by
  unfold blockSize
  have h1 : 1 ≤ 32 * (k + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
  calc kappa1 k k + primitiveElementConstant k ≤ 1 * (kappa1 k k + normFormConstant k + primitiveElementConstant k) := by omega
    _ ≤ 32 * (k + 1) ^ 2 * (kappa1 k k + normFormConstant k + primitiveElementConstant k) := Nat.mul_le_mul_right _ h1
theorem normFormConstantLeBlockSize (k : ℕ) : normFormConstant k ≤ blockSize k := by
  unfold blockSize
  have h1 : 1 ≤ 32 * (k + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
  calc normFormConstant k ≤ 1 * (kappa1 k k + normFormConstant k + primitiveElementConstant k) := by omega
    _ ≤ 32 * (k + 1) ^ 2 * (kappa1 k k + normFormConstant k + primitiveElementConstant k)    := Nat.mul_le_mul_right _ h1
theorem primitiveElementConstantLeBlock_3 {d k : ℕ} (hdk : d ≤ k) (hk : 1 ≤ k) :
    20 * k ^ 2 * primitiveElementConstant d ≤ blockSize k ∧ kappa1 d k + 1 ≤ blockSize k ∧ normFormConstant d ≤ blockSize k ∧ 20 * d * primitiveElementConstant d ≤ blockSize k ∧
      2 * k + 2 ≤ blockSize k ∧ primitiveElementConstant d ≤ blockSize k := by
  have b := primitiveElementConstantLeBlock k
  have c1 := primitiveElementConstantBound_3 hdk
  have t1 := oneLePrimitiveElementConstant k
  have kkA : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have e1 : 20 * k ^ 2 * primitiveElementConstant d ≤ 32 * (k + 1) ^ 2 * primitiveElementConstant k :=
    Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by omega) 2)) c1
  refine ⟨e1.trans b, ?_, (normFormConstantBound hdk).trans (normFormConstantLeBlockSize k), ?_, ?_, ?_⟩
  · have := unfoldMulLeMulLeftLe (k := k) hdk
    have := primitiveElementConstantLeBlock_2 k
    omega
  · exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 20 (hdk.trans kkA))) (e1.trans b)
  · have e2 : 32 * (k + 1) ^ 2 * 1 ≤ 32 * (k + 1) ^ 2 * primitiveElementConstant k := Nat.mul_le_mul_left _ t1
    have e3A : 2 * k + 2 ≤ 32 * (k + 1) ^ 2 := by nlinarith
    omega
  · have : primitiveElementConstant d ≤ 20 * k ^ 2 * primitiveElementConstant d := Nat.le_mul_of_pos_left _ (by positivity)
    exact this.trans (e1.trans b)
theorem castRingHomEqEval {σ R : Type} [CommRing R] (g : σ → ℤ) (P : MvPolynomial σ ℤ) :
    ((eval g P : ℤ) : R) = eval (fun s => (g s : R)) (map (Int.castRingHom R) P) := by
  induction P using MvPolynomial.induction_on <;> simp_all
theorem evalEq_147 {σ τ R : Type} [CommRing R] (g : τ → R) (h : σ → MvPolynomial τ R)
    (P : MvPolynomial σ R) : eval g (aeval h P) = eval (fun l => eval g (h l)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all
theorem evalDistinctEqEval_2 {σ R : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R) (x : σ → R)
    (hP : P.totalDegree ≤ e) : eval (fun l => Δ * x l) (evalNe2 Δ e P) = Δ ^ e * eval x P := by
  unfold evalNe2
  rw [map_sum, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval_monomial]
  have hdegAux : ∑ i ∈ m.support, m i ≤ e := (le_totalDegree hm).trans hP
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have : Δ ^ e = Δ ^ (e - ∑ i ∈ m.support, m i) * Δ ^ (∑ i ∈ m.support, m i) := by
    rw [← pow_add, Nat.sub_add_cancel hdegAux]
  rw [this]
  ring
theorem normEqFinrank_3 {F : Type} [Field F] [NumberField F] (Δ : ℤ) :
    Algebra.norm ℤ ((Δ : 𝓞 F)) = Δ ^ Module.finrank ℚ F := by
  have h1 := Algebra.coe_norm_int ((Δ : 𝓞 F))
  have h2 : (((Δ : 𝓞 F)) : F) = algebraMap ℚ F (Δ : ℚ) := by simp
  rw [h2, Algebra.norm_algebraMap] at h1
  exact_mod_cast h1
end AbsAbsCoeffRenameEqZeroTheory
open AbsAbsCoeffRenameEqZeroTheory in
theorem pairEq_10 : NumFieldPolyCond_19 := by
  intro F _ _ d ι κ _ _ _ n s k J₀ Q θ f Δ co Nf ρ' J z ρ u g τ γ M
    hT _ _ hdk hn0Aux hnk _ hTotalDegreeLeD succLeOfLt hEvalEqNorm normAux_3 succLeOfLt_3 succLeOfLt_2 hC hJ₀ hJA hz hρ hst hM hMJ
  have hk : 1 ≤ k := by omega
  obtain ⟨f1, f2, f3A, f4, f5, pairEq_2⟩ := primitiveElementConstantLeBlock_3 hdk hk
  have hD : 1 ≤ logDiscr_7 F := oneLeLogDiscr F
  have hD0 : 0 ≤ logDiscr_7 F := by linarith only [hD]
  have hValueEqZero_15 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hS1 : (1 : ℝ) ≤ (blockSize k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (blockSizePos k)
  have hWdef : (((Q + 1) * blockSize k : ℕ) : ℝ) = ((Q : ℝ) + 1) * (blockSize k : ℝ) := by push_cast; ring
  have hAevalGtElim : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hWD : (((Q + 1) * blockSize k : ℕ) : ℝ) * logDiscr_7 F ≤ J := hJA
  have num5 : (blockSize k : ℝ) * logDiscr_7 F ≤ J := by
    have : (blockSize k : ℝ) ≤ (((Q + 1) * blockSize k : ℕ) : ℝ) := by
      rw [hWdef]
      exact le_mul_of_one_le_left (by linarith only [hS1]) (by linarith only [hAevalGtElim])
    exact (mul_le_mul_of_nonneg_right this hD0).trans hWD
  have hJ0Aux : 0 < J := by nlinarith only [num5, hS1, hD]
  have hA : ∀ c : ℕ, c ≤ blockSize k → (c : ℝ) * logDiscr_7 F ≤ J := fun c hc =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hD0).trans num5
  have hQ : ∀ y : ℝ, y ≤ (blockSize k : ℝ) * logDiscr_7 F → (Q : ℝ) * y ≤ J := by
    intro y hy
    have h1 : (Q : ℝ) * y ≤ Q * ((blockSize k : ℝ) * logDiscr_7 F) := mul_le_mul_of_nonneg_left hy hAevalGtElim
    have h2 : 0 ≤ (blockSize k : ℝ) * logDiscr_7 F := mul_nonneg (by positivity) hD0
    rw [hWdef] at hWD
    linarith only [h1, h2, hWD]
  generalize hTotalDegreeLeG : (((Q + 1) * blockSize k : ℕ) : ℝ) = W at hWdef hWD succLeOfLt_3
  have aevalDerivative_7 : arithmeticAux_66 k * J = J / (20 * (k : ℝ) ^ 2) := by unfold arithmeticAux_66; ring
  have hByEq_381 : arithmeticAux_66 k ≤ 1 / 20 := by
    unfold arithmeticAux_66
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hValueEqZero_15]
  have hUnfoldEq_24 : 0 ≤ arithmeticAux_66 k := by unfold arithmeticAux_66; positivity
  have hzC : ∀ q : ι × Fin d, intHt (co (z q.1) q.2) ≤ (τ q.1 + arithmeticAux_66 k) * J ∧ τ q.1 + arithmeticAux_66 k ≤ 1 / 4 := by
    intro q
    have h1 := hT.hLogBound_22 (z q.1) q.2
    have h2 := (hz q.1).1
    have h3 : (primitiveElementConstant d : ℝ) * logDiscr_7 F ≤ arithmeticAux_66 k * J := by
      rw [aevalDerivative_7, le_div_iff₀ (by positivity)]
      have := hA _ f1
      push_cast at this
      linarith only [this]
    exact ⟨by linarith only [h1, h2, h3], by linarith only [(hz q.1).2, hByEq_381]⟩
  have algebraMapAux_170 : ∀ q : κ × Fin d, CharZeroH (blockSize k) Q J (ρ' q) := by
    intro q
    refine ⟨(normAux_3 q).trans (by omega), fun m => ?_⟩
    have h1 := succLeOfLt_3 q m
    have hWpos : 0 < W := by rw [hWdef]; exact mul_pos (by positivity) (by linarith only [hS1])
    have hx0 : 0 ≤ J / W := div_nonneg hJ0Aux.le hWpos.le
    have hxW : W * (J / W) = J := mul_div_cancel₀ J hWpos.ne'
    have hDx : logDiscr_7 F ≤ J / W := by rw [le_div_iff₀ hWpos]; linarith only [hWD]
    have c2 : (1 : ℝ) + kappa1 d k ≤ blockSize k := by exact_mod_cast (by omega : 1 + kappa1 d k ≤ blockSize k)
    have h2 : (kappa1 d k : ℝ) * logDiscr_7 F ≤ kappa1 d k * (J / W) :=
      mul_le_mul_of_nonneg_left hDx (Nat.cast_nonneg _)
    have h3 : ((1 : ℝ) + kappa1 d k) * (J / W) ≤ blockSize k * (J / W) := mul_le_mul_of_nonneg_right c2 hx0
    have h4 : intHt ((ρ' q).coeff m) ≤ blockSize k * (J / W) := by linarith only [h1, h2, h3]
    have h5 : (Q : ℝ) * intHt ((ρ' q).coeff m) ≤ Q * (blockSize k * (J / W)) := mul_le_mul_of_nonneg_left h4 hAevalGtElim
    have hBlockSizeEqHWdef : ((Q : ℝ) + 1) * blockSize k * (J / W) = J := by rw [← hWdef]; exact hxW
    have h6Aux : 0 ≤ (blockSize k : ℝ) * (J / W) := mul_nonneg (Nat.cast_nonneg _) hx0
    linarith only [h5, hBlockSizeEqHWdef, h6Aux]
  have hzeroA : ∀ q : κ × Fin d, eval (fun q : ι × Fin d => co (z q.1) q.2) (ρ' q) = 0 := by
    rintro ⟨i, b⟩
    have H := congrArg (eval (fun q : ι × Fin d => ((co (z q.1) q.2 : ℤ) : 𝓞 F))) (succLeOfLt_2 i)
    rw [evalEq_147] at H
    have hl : (fun l : ι => eval (fun q : ι × Fin d => ((co (z q.1) q.2 : ℤ) : 𝓞 F))
        (∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))) = fun l => (Δ : 𝓞 F) * z l := by
      funext l
      rw [hT.coord (z l), map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, eval_C, eval_X, zsmul_eq_mul]
      exact mul_comm _ _
    rw [hl, evalDistinctEqEval_2 _ _ _ _ (by have := (hρ i).1; omega), (hρ i).2.2, mul_zero, map_sum] at H
    have H' : ∑ c : Fin d, (eval (fun q : ι × Fin d => co (z q.1) q.2) (ρ' (i, c))) • θ ^ (c : ℕ) = 0 := by
      refine Eq.trans ?_ H
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul, eval_C, zsmul_eq_mul, castRingHomEqEval]
      exact mul_comm _ _
    exact Fintype.linearIndependent_iff.1 hT.indep _ H' b
  have hnorm : ∀ x : 𝓞 F, eval (co x) Nf = Δ ^ d * Algebra.norm ℤ x := by
    intro x
    rw [hEvalEqNorm, ← hT.coord x, map_mul, normEqFinrank_3, hT.rank]
  have hUMemO : ∀ j, eval (fun q : ι × Fin d => co (z q.1) q.2) (mvPolyAux_367 co Nf z u j) =
      |Δ ^ d * Algebra.norm ℤ (z (u j))| := by
    intro j
    unfold mvPolyAux_367
    rw [map_mul, eval_C, eval_rename]
    have : (fun q : ι × Fin d => co (z q.1) q.2) ∘ (fun a => (u j, a)) = co (z (u j)) := by
      funext a
      rfl
    rw [this, hnorm]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h)]
      ring
  have hCardBoundEqBy : ∀ j < s, (∀ _f : Unit, CharZeroH (blockSize k) Q J (mvPolyAux_367 co Nf z u j) ∧ g j ≤ blockSize k ∧
        0 < eval (fun q : ι × Fin d => co (z q.1) q.2) (mvPolyAux_367 co Nf z u j) ∧
        intHt (eval (fun q : ι × Fin d => co (z q.1) q.2) (mvPolyAux_367 co Nf z u j)) ≤ J / 4) ∧
      Pairwise (fun _f _f' : Unit => IsCoprime (eval (fun q : ι × Fin d => co (z q.1) q.2) (mvPolyAux_367 co Nf z u j))
        (eval (fun q : ι × Fin d => co (z q.1) q.2) (mvPolyAux_367 co Nf z u j))) ∧
      0 ≤ γ j + arithmeticAux_66 k * k ∧
      γ j + arithmeticAux_66 k * k + 1 / (blockSize k : ℝ) ≤ ∑ _f : Unit, (g j : ℝ) *
        (intHt (eval (fun q : ι × Fin d => co (z q.1) q.2) (mvPolyAux_367 co Nf z u j)) / J) := by
    intro j hj
    obtain ⟨hgk, hNLeJ, hValueNonneg_24, hMatBd⟩ := hst j hj
    have inlInr : Algebra.norm ℤ (z (u j)) ≠ 0 := by
      intro h0
      rw [h0, valueEqZero_439, zero_div, mul_zero] at hMatBd
      have : (0 : ℝ) < 1 / k := by positivity
      linarith only [hMatBd, hValueNonneg_24, this]
    have hv0Aux : Δ ^ d * Algebra.norm ℤ (z (u j)) ≠ 0 := mul_ne_zero (pow_ne_zero _ hT.ne) inlInr
    have hlowAux : intHt (Algebra.norm ℤ (z (u j))) ≤ intHt (Δ ^ d * Algebra.norm ℤ (z (u j))) := by
      apply unfoldLogLeLogLe_2
      rw [abs_mul, abs_pow]
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (Int.one_le_abs hT.ne))
    have hupAux : intHt (Δ ^ d * Algebra.norm ℤ (z (u j))) ≤ J / 4 := by
      have e1 := arithmeticBound (Δ ^ d) (Algebra.norm ℤ (z (u j)))
      have e2 := powLeMul_5 Δ d
      have e3A : (d : ℝ) * intHt Δ ≤ d * (primitiveElementConstant d * logDiscr_7 F) :=
        mul_le_mul_of_nonneg_left hT.hPrimitiveElementConstantBound (Nat.cast_nonneg _)
      have e4 := hA _ f4
      push_cast at e4
      linarith only [e1, e2, e3A, e4, hNLeJ]
    refine ⟨fun _ => ⟨⟨?_, fun m => ?_⟩, by omega, ?_, ?_⟩, fun a b h => (h (Subsingleton.elim a b)).elim,
      (add_nonneg) hValueNonneg_24 (mul_nonneg hUnfoldEq_24 (Nat.cast_nonneg _)), ?_⟩
    · unfold mvPolyAux_367
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_rename_le _ _).trans (by omega)
    · apply hQ
      unfold mvPolyAux_367
      rw [coeff_C_mul, mulEq_559]
      have hinj : Function.Injective (fun a : Fin d => (u j, a)) := fun a b h => congrArg Prod.snd h
      have hb : intHt ((rename (fun a : Fin d => (u j, a)) Nf).coeff m) ≤ normFormConstant d * logDiscr_7 F := by
        by_cases h : ∃ b : Fin d →₀ ℕ, b.mapDomain (fun a : Fin d => (u j, a)) = m
        · obtain ⟨b, rfl⟩ := h
          rw [coeff_rename_mapDomain _ hinj]
          exact succLeOfLt b
        · rw [coeff_rename_eq_zero _ Nf m (fun b hb => (h ⟨b, hb⟩).elim), valueEqZero_439]
          exact mul_nonneg (Nat.cast_nonneg _) hD0
      have : (normFormConstant d : ℝ) ≤ blockSize k := by exact_mod_cast f3A
      exact hb.trans (mul_le_mul_of_nonneg_right this hD0)
    · rw [hUMemO]
      exact abs_pos.mpr hv0Aux
    · rw [hUMemO, unfoldCastAbsEq]
      exact hupAux
    · rw [Fintype.sum_unique, hUMemO, unfoldCastAbsEq]
      have hk0Aux : (k : ℝ) ≠ 0 := by positivity
      have e1 : arithmeticAux_66 k * k = 1 / 20 * (1 / k) := by
        unfold arithmeticAux_66
        field_simp
      have hAddLePmin : (2 * k : ℝ) ≤ blockSize k := by exact_mod_cast (by omega : 2 * k ≤ blockSize k)
      have e2 : 1 / (blockSize k : ℝ) ≤ 1 / (2 * k) := one_div_le_one_div_of_le (by positivity) hAddLePmin
      have e3A : 1 / (2 * (k : ℝ)) = 1 / 2 * (1 / k) := by ring
      have hmono : (g j : ℝ) * (intHt (Algebra.norm ℤ (z (u j))) / J) ≤
          (g j : ℝ) * (intHt (Δ ^ d * Algebra.norm ℤ (z (u j))) / J) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlowAux hJ0Aux.le) (Nat.cast_nonneg _)
      have hk1Aux : (0 : ℝ) < 1 / k := by positivity
      linarith only [hMatBd, e1, e2, e3A, hmono, hk1Aux]
  have hMC : intHt (M * Δ) ≤ (blockSize k : ℝ) * J := by
    have e1 := arithmeticBound M Δ
    have e2 := hT.hPrimitiveElementConstantBound
    have e3A := hA _ pairEq_2
    have e4 : ((k : ℝ) + 1) * J ≤ blockSize k * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k + 1 ≤ blockSize k)) hJ0Aux.le
    linarith only [e1, e2, e3A, e4, hMJ]
  obtain ⟨p, hp, hPDvdM, hpk, hvAux⟩ := hC J (fun q => co (z q.1) q.2) ρ' (fun j _ => mvPolyAux_367 co Nf z u j)
    (fun j _ => g j) (fun q => τ q.1 + arithmeticAux_66 k) (fun j => γ j + arithmeticAux_66 k * k) (M * Δ) hJ₀ hzC
    (fun q => ⟨algebraMapAux_170 q, hzeroA q⟩) hCardBoundEqBy (mul_ne_zero hM hT.ne) hMC
  exact ⟨p, hp, hPDvdM, hpk, fun G hG => hvAux G hG⟩
end Arithmetic
end
end
/- P.M40973 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
open NumberField
namespace ModByMonicEqOfDvdSubModByMonicEqTheory
theorem polynomialEq_141 {f : Polynomial ℤ} {d n : ℕ} (hf : f.Monic) (hd : f.natDegree = d) (hn : n < d) :
    Polynomial.modByMonic (Polynomial.X ^ n : Polynomial ℤ) f = Polynomial.X ^ n := by
  apply (Polynomial.modByMonic_eq_self_iff hf).2
  rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hf.ne_zero, hd]
  exact_mod_cast hn
theorem natDegreeLtD_2 {f : Polynomial ℤ} {d : ℕ} (hf : f.Monic) (hd : f.natDegree = d) (hd1Aux : 1 ≤ d)
    (p : Polynomial ℤ) : (Polynomial.modByMonic p f).natDegree < d := by
  have h1 : f ≠ 1 := by
    rintro rfl
    simp at hd
    omega
  exact hd ▸ Polynomial.natDegree_modByMonic_lt p hf h1
theorem polynomialEq_212 {f r : Polynomial ℤ} {d : ℕ} (hf : f.Monic) (hd : f.natDegree = d) (hd1Aux : 1 ≤ d)
    (hr : r.natDegree < d) :
    Polynomial.modByMonic (Polynomial.X * r) f = Polynomial.X * r - Polynomial.C (r.coeff (d - 1)) * f := by
  have h := Polynomial.modByMonic_eq_of_dvd_sub hf
    (show f ∣ Polynomial.X * r - (Polynomial.X * r - Polynomial.C (r.coeff (d - 1)) * f) from
      ⟨Polynomial.C (r.coeff (d - 1)), by ring⟩)
  rw [h]
  apply (Polynomial.modByMonic_eq_self_iff hf).2
  rw [Polynomial.degree_eq_natDegree hf.ne_zero, hd, Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
  rcases Nat.lt_or_ge (k + 1) (d + 1) with h' | h'
  · have hk : k = d - 1 := by omega
    have hk1Aux : k + 1 = f.natDegree := by omega
    rw [hk1Aux, hf.coeff_natDegree, hk]
    ring
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < k),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < k + 1)]
    ring
theorem subLeAdd_17 (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa using abs_sub_le a 0 b
private theorem normDiffProd (a b c : ℤ) (x y : ℝ)
    (ha : |(a : ℝ)| ≤ x) (hb : |(b : ℝ)| ≤ x) (hc : |(c : ℝ)| ≤ y) :
    |((a - b * c : ℤ) : ℝ)| ≤ x * (1 + y) := by
  rw [Int.cast_sub, Int.cast_mul]
  refine (subLeAdd_17 _ _).trans ?_
  rw [abs_mul, mul_add, mul_one]
  exact add_le_add ha (mul_le_mul hb hc (abs_nonneg _) ((abs_nonneg _).trans hb))
set_option maxHeartbeats 1600000 in
theorem polynomialLePow_5 {f : Polynomial ℤ} {d : ℕ} {E : ℝ} (hf : f.Monic) (hd : f.natDegree = d) (hd1Aux : 1 ≤ d)
    (hE0 : 0 ≤ E) (hE : ∀ i, |(f.coeff i : ℝ)| ≤ E) :
    ∀ n b, |(((Polynomial.modByMonic (Polynomial.X ^ n : Polynomial ℤ) f).coeff b : ℤ) : ℝ)| ≤ (1 + E) ^ (n + 1 - d) := by
  have hMemFilterEq_3 : (1 : ℝ) ≤ 1 + E := by linarith
  have small : ∀ n, n < d → ∀ b,
      |(((Polynomial.modByMonic (Polynomial.X ^ n : Polynomial ℤ) f).coeff b : ℤ) : ℝ)| ≤ (1 + E) ^ (n + 1 - d) := by
    intro n hn b
    rw [polynomialEq_141 hf hd hn, Polynomial.coeff_X_pow]
    refine le_trans ?_ (one_le_pow₀ hMemFilterEq_3)
    split_ifs <;> simp
  intro n
  induction n with
  | zero => exact small 0 (by omega)
  | succ n ih =>
    by_cases hn : n + 1 < d
    · exact small _ hn
    · intro b
      have hdivAux : Polynomial.modByMonic (Polynomial.X ^ (n + 1) : Polynomial ℤ) f
          = Polynomial.modByMonic (Polynomial.X * (Polynomial.modByMonic (Polynomial.X ^ n : Polynomial ℤ) f)) f := by
        apply Polynomial.modByMonic_eq_of_dvd_sub hf
        refine ⟨Polynomial.X * ((Polynomial.X ^ n : Polynomial ℤ) /ₘ f), ?_⟩
        have := Polynomial.modByMonic_add_div (Polynomial.X ^ n : Polynomial ℤ) f
        linear_combination (-Polynomial.X) * this
      rw [hdivAux, polynomialEq_212 hf hd hd1Aux (natDegreeLtD_2 hf hd hd1Aux _), Polynomial.coeff_sub,
        Polynomial.coeff_C_mul]
      have hX : |((((Polynomial.X * (Polynomial.modByMonic (Polynomial.X ^ n : Polynomial ℤ) f)).coeff b) : ℤ) : ℝ)|
          ≤ (1 + E) ^ (n + 1 - d) := by
        rcases b with _ | b
        · rw [Polynomial.coeff_X_mul_zero, Int.cast_zero, abs_zero]
          positivity
        · rw [Polynomial.coeff_X_mul]
          exact ih b
      have hexpAux : n + 1 + 1 - d = (n + 1 - d) + 1 := by omega
      rw [hexpAux, pow_succ]
      exact normDiffProd _ _ _ _ _ hX (ih (d - 1)) (hE b)
def polynomialCoeff_7 (f : Polynomial ℤ) (d : ℕ) (i j a : Fin d) : ℤ :=
  (Polynomial.modByMonic (Polynomial.X ^ ((a : ℕ) + j) : Polynomial ℤ) f).coeff i
def matrixAux_234 (f : Polynomial ℤ) (d : ℕ) (m : Fin d → ℤ) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j => ∑ a, m a * polynomialCoeff_7 f d i j a
def mvPolyAux_729 (f : Polynomial ℤ) (d : ℕ) : MvPolynomial (Fin d) ℤ :=
  ∑ σ : Equiv.Perm (Fin d), ∑ φ ∈ Fintype.piFinset (fun _ : Fin d => (Finset.univ : Finset (Fin d))),
    MvPolynomial.C (((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, polynomialCoeff_7 f d (σ i) i (φ i)) *
      ∏ i, MvPolynomial.X (φ i)
theorem mvPolyEqMatrix_15 (f : Polynomial ℤ) (d : ℕ) (m : Fin d → ℤ) :
    MvPolynomial.eval m (mvPolyAux_729 f d) = (matrixAux_234 f d m).det := by
  rw [Matrix.det_apply]
  simp only [mvPolyAux_729, matrixAux_234, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X,
    Matrix.of_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_univ_sum, Units.smul_def, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Finset.prod_mul_distrib]
  ring
theorem mvPolyLeD_4 (f : Polynomial ℤ) (d : ℕ) : (mvPolyAux_729 f d).totalDegree ≤ d := by
  unfold mvPolyAux_729
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun φ _ => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  simp [MvPolynomial.totalDegree_X]
theorem mvPolyCoeff_15 {d : ℕ} (φ : Fin d → Fin d) (e : Fin d →₀ ℕ) :
    |(((∏ i, MvPolynomial.X (φ i) : MvPolynomial (Fin d) ℤ).coeff e : ℤ) : ℝ)| ≤ 1 := by
  obtain ⟨s, hs⟩ : ∃ s, (∏ i, MvPolynomial.X (φ i) : MvPolynomial (Fin d) ℤ)
      = MvPolynomial.monomial s 1 := by
    refine Finset.prod_induction _ (fun q => ∃ s, q = MvPolynomial.monomial s (1 : ℤ)) ?_ ?_ ?_
    · rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
      exact ⟨s + t, by rw [MvPolynomial.monomial_mul_monomial, one_mul]⟩
    · exact ⟨0, by rw [← MvPolynomial.C_apply, MvPolynomial.C_1]⟩
    · intro i _
      exact ⟨Finsupp.single _ 1, rfl⟩
  rw [hs, MvPolynomial.coeff_monomial]
  split_ifs <;> simp
theorem mvPolyCoeff_14 (f : Polynomial ℤ) (d : ℕ) (T : ℝ) (hT0Aux : 0 ≤ T)
    (hT : ∀ i j a, |(polynomialCoeff_7 f d i j a : ℝ)| ≤ T) (e : Fin d →₀ ℕ) :
    |((mvPolyAux_729 f d).coeff e : ℝ)| ≤ ((d.factorial * d ^ d : ℕ) : ℝ) * T ^ d := by
  have ha : ∀ σ : Equiv.Perm (Fin d), ∀ φ : Fin d → Fin d,
      |(((MvPolynomial.C (((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, polynomialCoeff_7 f d (σ i) i (φ i)) *
        ∏ i, MvPolynomial.X (φ i) : MvPolynomial (Fin d) ℤ).coeff e : ℤ) : ℝ)| ≤ T ^ d := by
    intro σ φ
    rw [MvPolynomial.coeff_C_mul, Int.cast_mul, abs_mul]
    have h2 : |((((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, polynomialCoeff_7 f d (σ i) i (φ i) : ℤ) : ℝ)| ≤ T ^ d := by
      rw [Int.cast_mul, Int.cast_prod, abs_mul, Finset.abs_prod]
      have hs : |((((Equiv.Perm.sign σ : ℤˣ) : ℤ)) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hs, one_mul]
      calc ∏ i, |(polynomialCoeff_7 f d (σ i) i (φ i) : ℝ)| ≤ ∏ _i : Fin d, T := by
            gcongr with i hi
            exact hT _ _ _
        _ = T ^ d := by simp
    calc _ ≤ T ^ d * 1 := mul_le_mul h2 (mvPolyCoeff_15 φ e) (abs_nonneg _) (by positivity)
      _ = T ^ d := mul_one _
  unfold mvPolyAux_729
  simp only [MvPolynomial.coeff_sum, Int.cast_sum]
  calc _ ≤ ∑ σ : Equiv.Perm (Fin d),
        ∑ φ ∈ Fintype.piFinset (fun _ : Fin d => (Finset.univ : Finset (Fin d))), T ^ d := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun φ _ => ha σ φ)
    _ = _ := by
        rw [Finset.sum_const, Finset.sum_const, Fintype.card_piFinset, Finset.card_univ,
          Fintype.card_perm]
        simp
        ring
theorem powEqPoly_2 {A : Type} [CommRing A] (θ : A) {f : Polynomial ℤ} {d : ℕ} (hf : f.Monic)
    (hd : f.natDegree = d) (hd1Aux : 1 ≤ d) (oneLeExpExp : Polynomial.aeval θ f = 0) (n : ℕ) :
    θ ^ n = ∑ i : Fin d, (Polynomial.modByMonic (Polynomial.X ^ n : Polynomial ℤ) f).coeff i • θ ^ (i : ℕ) := by
  have h := congrArg (Polynomial.aeval θ) (Polynomial.modByMonic_add_div (Polynomial.X ^ n : Polynomial ℤ) f)
  rw [map_add, map_mul, oneLeExpExp, zero_mul, add_zero, map_pow, Polynomial.aeval_X] at h
  rw [← h, Polynomial.aeval_eq_sum_range' (natDegreeLtD_2 hf hd hd1Aux _), Finset.sum_range]
theorem sumEqMatrix_10 {A : Type} [CommRing A] (θ : A) {f : Polynomial ℤ} {d : ℕ} (hf : f.Monic)
    (hd : f.natDegree = d) (hd1Aux : 1 ≤ d) (oneLeExpExp : Polynomial.aeval θ f = 0) (m : Fin d → ℤ) (j : Fin d) :
    (∑ a : Fin d, m a • θ ^ (a : ℕ)) * θ ^ (j : ℕ) = ∑ i : Fin d, matrixAux_234 f d m i j • θ ^ (i : ℕ) := by
  calc (∑ a : Fin d, m a • θ ^ (a : ℕ)) * θ ^ (j : ℕ)
      = ∑ a : Fin d, m a • θ ^ ((a : ℕ) + j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [smul_mul_assoc, pow_add]
    _ = ∑ a : Fin d, ∑ i : Fin d, (m a * polynomialCoeff_7 f d i j a) • θ ^ (i : ℕ) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [powEqPoly_2 θ hf hd hd1Aux oneLeExpExp ((a : ℕ) + j), Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul]
        rfl
    _ = ∑ i : Fin d, matrixAux_234 f d m i j • θ ^ (i : ℕ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [matrixAux_234, Matrix.of_apply, Finset.sum_smul]
theorem lamEq_9 (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) {f : Polynomial ℤ}
    (hf : f.Monic) (hd : f.natDegree = d) (hd1Aux : 1 ≤ d) (oneLeExpExp : Polynomial.aeval θ f = 0)
    (hrank : Module.finrank ℚ F = d) (hind : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)))
    (m : Fin d → ℤ) :
    Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ)) = (matrixAux_234 f d m).det := by
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := FaithfulSMul.algebraMap_injective (𝓞 F) F
  have hAlgIndependentEq_2 : LinearIndependent ℤ (fun a : Fin d => (algebraMap (𝓞 F) F θ) ^ (a : ℕ)) := by
    have h := hind.map' (algebraMap (𝓞 F) F).toAddMonoidHom.toIntLinearMap
      (LinearMap.ker_eq_bot.2 hinj)
    convert h using 1
    funext a
    simp
  have hAlgIndependentEqRestrict : LinearIndependent ℚ (fun a : Fin d => (algebraMap (𝓞 F) F θ) ^ (a : ℕ)) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).1 hAlgIndependentEq_2
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let B : Module.Basis (Fin d) ℚ F := basisOfLinearIndependentOfCardEqFinrank hAlgIndependentEqRestrict (by simp [hrank])
  have hB : ∀ a, B a = (algebraMap (𝓞 F) F θ) ^ (a : ℕ) := fun a => by simp [B]
  have hx : ∀ j, algebraMap (𝓞 F) F (∑ a : Fin d, m a • θ ^ (a : ℕ)) * B j
      = ∑ i : Fin d, ((matrixAux_234 f d m i j : ℤ) : ℚ) • B i := by
    intro j
    rw [hB j, ← map_pow, ← map_mul, sumEqMatrix_10 θ hf hd hd1Aux oneLeExpExp m j, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_pow, hB i]
    exact (Int.cast_smul_eq_zsmul ℚ _ _).symm
  have hM : Algebra.leftMulMatrix B (algebraMap (𝓞 F) F (∑ a : Fin d, m a • θ ^ (a : ℕ)))
      = (matrixAux_234 f d m).map (Int.cast : ℤ → ℚ) := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul, hx, B.repr_sum_self]
    simp
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int, Algebra.norm_eq_matrix_det B, hM]
  have := RingHom.map_det (Int.castRingHom ℚ) (matrixAux_234 f d m)
  simpa using this.symm
theorem mvPolyLeNormFormConstant (F : Type) [Field F] [NumberField F] (d : ℕ) {f : Polynomial ℤ} (hf : f.Monic)
    (hd : f.natDegree = d) (hd1Aux : 1 ≤ d) (coeffAux_64 : ∀ i, intHt (f.coeff i) ≤ primitiveElementConstant d * logDiscr_7 F)
    (e : Fin d →₀ ℕ) : intHt ((mvPolyAux_729 f d).coeff e) ≤ normFormConstant d * logDiscr_7 F := by
  have hX1 : 1 ≤ logDiscr_7 F := by
    unfold logDiscr_7
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have hc0 : 0 ≤ (primitiveElementConstant d : ℝ) * logDiscr_7 F := by positivity
  have hE1 : 1 ≤ Real.exp ((primitiveElementConstant d : ℝ) * logDiscr_7 F) := by linarith [Real.add_one_le_exp ((primitiveElementConstant d : ℝ) * logDiscr_7 F)]
  have hE : ∀ i, |(f.coeff i : ℝ)| ≤ Real.exp ((primitiveElementConstant d : ℝ) * logDiscr_7 F) := fun i =>
    (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).1 (coeffAux_64 i))
  have cofNorm : (1 : ℝ) ≤ (1 + Real.exp ((primitiveElementConstant d : ℝ) * logDiscr_7 F)) ^ (d - 1) := one_le_pow₀ (by linarith)
  have hell : ∀ i j a, |(polynomialCoeff_7 f d i j a : ℝ)| ≤ (1 + Real.exp ((primitiveElementConstant d : ℝ) * logDiscr_7 F)) ^ (d - 1) := by
    intro i j a
    have hi := i.isLt
    have hj := j.isLt
    have ha := a.isLt
    unfold polynomialCoeff_7
    exact (polynomialLePow_5 hf hd hd1Aux (by linarith) hE _ _).trans (pow_le_pow_right₀ (by linarith) (by omega))
  have hc := mvPolyCoeff_14 f d _ (by linarith) hell e
  have hK1 : (1 : ℝ) ≤ ((d.factorial * d ^ d : ℕ) : ℝ) := by
    have : 0 < d.factorial * d ^ d := Nat.mul_pos (Nat.factorial_pos d) (pow_pos (by omega) d)
    exact_mod_cast this
  have hKle : ((d.factorial * d ^ d : ℕ) : ℝ) ≤ (d : ℝ) ^ (2 * d) := by
    have : d.factorial * d ^ d ≤ d ^ (2 * d) := by
      rw [two_mul, pow_add]
      exact Nat.mul_le_mul_right _ (Nat.factorial_le_pow d)
    exact_mod_cast this
  have hOneLeMul_2 : 1 ≤ ((d.factorial * d ^ d : ℕ) : ℝ) * ((1 + Real.exp ((primitiveElementConstant d : ℝ) * logDiscr_7 F)) ^ (d - 1)) ^ d :=
    one_le_mul_of_one_le_of_one_le hK1 (one_le_pow₀ cofNorm)
  have hD1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1Aux
  have realAux_80 : Real.log ((d.factorial * d ^ d : ℕ) : ℝ) ≤ 2 * (d : ℝ) ^ 2 := by
    calc Real.log ((d.factorial * d ^ d : ℕ) : ℝ) ≤ Real.log ((d : ℝ) ^ (2 * d)) :=
          Real.log_le_log (by linarith) hKle
      _ = ((2 * d : ℕ) : ℝ) * Real.log d := Real.log_pow _ _
      _ ≤ ((2 * d : ℕ) : ℝ) * ((d : ℝ) - 1) := by
          gcongr
          exact Real.log_le_sub_one_of_pos (by linarith)
      _ ≤ 2 * (d : ℝ) ^ 2 := by push_cast; nlinarith
  have hLog20 : Real.log (1 + Real.exp ((primitiveElementConstant d : ℝ) * logDiscr_7 F)) ≤ 1 + (primitiveElementConstant d : ℝ) * logDiscr_7 F := by
    calc Real.log (1 + Real.exp ((primitiveElementConstant d : ℝ) * logDiscr_7 F))
        ≤ Real.log (2 * Real.exp ((primitiveElementConstant d : ℝ) * logDiscr_7 F)) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + (primitiveElementConstant d : ℝ) * logDiscr_7 F := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_exp]
      _ ≤ 1 + (primitiveElementConstant d : ℝ) * logDiscr_7 F := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
          linarith
  have hLogNonneg : 0 ≤ Real.log (1 + Real.exp ((primitiveElementConstant d : ℝ) * logDiscr_7 F)) := Real.log_nonneg (by linarith)
  unfold intHt
  calc Real.log (max 1 |((mvPolyAux_729 f d).coeff e : ℝ)|)
      ≤ Real.log (((d.factorial * d ^ d : ℕ) : ℝ) * ((1 + Real.exp ((primitiveElementConstant d : ℝ) * logDiscr_7 F)) ^ (d - 1)) ^ d) :=
        Real.log_le_log (by positivity) (max_le hOneLeMul_2 hc)
    _ = Real.log ((d.factorial * d ^ d : ℕ) : ℝ)
        + (d : ℝ) * (((d - 1 : ℕ) : ℝ) * Real.log (1 + Real.exp ((primitiveElementConstant d : ℝ) * logDiscr_7 F))) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    _ ≤ 2 * (d : ℝ) ^ 2 + (d : ℝ) * (((d : ℝ) - 1) * (1 + 16 * ((d : ℝ) + 1) ^ 3 * logDiscr_7 F)) := by
        have hPrimitiveElementConstantEqUnfold : (primitiveElementConstant d : ℝ) = 16 * ((d : ℝ) + 1) ^ 3 := by unfold primitiveElementConstant; push_cast; ring
        rw [Nat.cast_sub hd1Aux, Nat.cast_one]
        have hLogEqBy_258 : Real.log (1 + Real.exp ((primitiveElementConstant d : ℝ) * logDiscr_7 F)) ≤ 1 + 16 * ((d : ℝ) + 1) ^ 3 * logDiscr_7 F := by
          calc _ ≤ 1 + (primitiveElementConstant d : ℝ) * logDiscr_7 F := hLog20
            _ = _ := by rw [hPrimitiveElementConstantEqUnfold]
        have hd0Aux : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
        gcongr
    _ ≤ (3 * (d : ℝ) ^ 2 + 16 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 3) * logDiscr_7 F := by
        have h3 : 0 ≤ (d : ℝ) * ((d : ℝ) + 1) ^ 3 * logDiscr_7 F := by positivity
        have h4 : 0 ≤ (d : ℝ) ^ 2 * (logDiscr_7 F - 1) := mul_nonneg (sq_nonneg _) (by linarith)
        nlinarith
    _ ≤ (normFormConstant d : ℝ) * logDiscr_7 F := by
        have hNormFormConstantEqUnfold : (normFormConstant d : ℝ) = 16 * ((d : ℝ) + 2) ^ 5 := by unfold normFormConstant; push_cast; ring
        rw [hNormFormConstantEqUnfold]
        have aevalEqEvalEval : 16 * ((d : ℝ) + 2) ^ 5 - (3 * (d : ℝ) ^ 2 + 16 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 3)
            = 112 * (d : ℝ) ^ 4 + 592 * (d : ℝ) ^ 3 + 1261 * (d : ℝ) ^ 2 + 1280 * (d : ℝ) + 512 := by ring
        have hp0 : 0 ≤ 112 * (d : ℝ) ^ 4 + 592 * (d : ℝ) ^ 3 + 1261 * (d : ℝ) ^ 2 + 1280 * (d : ℝ) + 512 := by
          positivity
        exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
end ModByMonicEqOfDvdSubModByMonicEqTheory
open ModByMonicEqOfDvdSubModByMonicEqTheory in
theorem finrankFinrankPos_28 : NumFieldPolyCond_20 := by
  intro F _ _ d θ f Δ co hT
  have hd1Aux : 1 ≤ d := by
    have h0 : 0 < Module.finrank ℚ F := Module.finrank_pos
    rw [hT.rank] at h0
    omega
  refine ⟨mvPolyAux_729 f d, mvPolyLeD_4 f d, fun e => mvPolyLeNormFormConstant F d hT.monic hT.hNatDegreeEqD hd1Aux hT.hCoeffLePrimitiveElementConstant e, fun m => ?_⟩
  rw [mvPolyEqMatrix_15, lamEq_9 F d θ hT.monic hT.hNatDegreeEqD hd1Aux hT.root hT.rank hT.indep m]
end Arithmetic
end
end
/- P.M43051 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
namespace HouseNormMulLeTheory
open APF MvPolynomial NumberField
section House
variable {F : Type} [Field F] [NumberField F]
theorem houseBound_3 (x y : F) : house (x * y) ≤ house x * house y := by
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _
theorem houseNonneg (x : F) : 0 ≤ house x := by
  unfold house
  exact norm_nonneg _
theorem scaleRootsIffEval {α : Type} (s : Finset α) (f : α → F) : house (∑ a ∈ s, f a) ≤ ∑ a ∈ s, house (f a) := by
  unfold house
  rw [map_sum]
  exact norm_sum_le _ _
theorem hint (n : ℤ) : house ((n : F)) ≤ |(n : ℝ)| := by
  unfold house
  rw [map_intCast]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun i => ?_)
  simp
theorem hzeroA : house (0 : F) = 0 := by
  unfold house
  simp
theorem honeA : house (1 : F) ≤ 1 := by
  have := hint (F := F) 1
  simpa using this
theorem hpowA (x : F) (e : ℕ) : house (x ^ e) ≤ house x ^ e := by
  induction e with
  | zero => simpa using honeA
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (houseBound_3 _ _).trans (mul_le_mul_of_nonneg_right ih (houseNonneg _))
end House
section Poly
variable {F : Type} [Field F] [NumberField F]
theorem aevalEqMvPowerSeries (x : 𝓞 F) : (x : F) = algebraMap (𝓞 F) F x := rfl
def mvPolyAux_849 (θ : 𝓞 F) (d : ℕ) {ι : Type} (l : ι) : MvPolynomial (ι × Fin d) (𝓞 F) :=
  ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)
def lexAux (ι : Type) (d : ℕ) : ι × Fin d → (ι →₀ ℕ) := fun q => Finsupp.single q.1 1
theorem isWeightedHomogLex (θ : 𝓞 F) (d : ℕ) {ι : Type} (l : ι) :
    IsWeightedHomogeneous (lexAux ι d) (mvPolyAux_849 θ d l) (Finsupp.single l 1) := by
  unfold mvPolyAux_849
  apply IsWeightedHomogeneous.sum
  intro a _
  have := (isWeightedHomogeneous_C (lexAux ι d) (θ ^ (a : ℕ))).mul (isWeightedHomogeneous_X (𝓞 F) (lexAux ι d) (l, a))
  simpa [lexAux] using this
theorem isHomogMvPoly (θ : 𝓞 F) (d : ℕ) {ι : Type} (l : ι) : IsHomogeneous (mvPolyAux_849 θ d l) 1 := by
  unfold mvPolyAux_849
  apply IsHomogeneous.sum
  intro a _
  exact isHomogeneous_C_mul_X _ _
theorem houseLePow_6 (θ : 𝓞 F) (d : ℕ) {ι : Type} (P : MvPolynomial (ι × Fin d) (𝓞 F)) (H M : ℝ)
    (hM : house (θ : F) ≤ M) (hM1 : 1 ≤ M) (hP : ∀ n, house ((P.coeff n : 𝓞 F) : F) ≤ H) (l : ι) (n : ι × Fin d →₀ ℕ) :
    house (((P * mvPolyAux_849 θ d l).coeff n : 𝓞 F) : F) ≤ ((d : ℝ) * M ^ d) * H := by
  classical
  have hH : 0 ≤ H := (houseNonneg _).trans (hP 0)
  have key : ∀ a : Fin d, house ((((P * (C (θ ^ (a : ℕ)) * X (l, a))).coeff n : 𝓞 F) : F)) ≤ M ^ d * H := by
    intro a
    rw [show P * (C (θ ^ (a : ℕ)) * X (l, a)) = C (θ ^ (a : ℕ)) * (P * X (l, a)) by ring, coeff_C_mul, coeff_mul_X']
    split_ifs with h
    · rw [aevalEqMvPowerSeries, map_mul, map_pow, ← aevalEqMvPowerSeries, ← aevalEqMvPowerSeries]
      refine (houseBound_3 _ _).trans (mul_le_mul ?_ (hP _) (houseNonneg _) (by positivity))
      refine (hpowA _ _).trans ((pow_le_pow_left₀ (houseNonneg _) hM _).trans ?_)
      exact pow_le_pow_right₀ hM1 (le_of_lt a.isLt)
    · rw [mul_zero, aevalEqMvPowerSeries, map_zero, hzeroA]
      positivity
  unfold mvPolyAux_849
  rw [Finset.mul_sum, coeff_sum, aevalEqMvPowerSeries, map_sum]
  refine (scaleRootsIffEval _ _).trans ?_
  refine (Finset.sum_le_sum (fun a _ => key a)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring_nf
  exact le_refl _
end Poly
section Mono
variable {F : Type} [Field F] [NumberField F]
def mvPolyAux_811 (θ : 𝓞 F) (d : ℕ) {ι : Type} (m : ι →₀ ℕ) : MvPolynomial (ι × Fin d) (𝓞 F) :=
  aeval (fun l : ι => mvPolyAux_849 θ d l) (monomial m 1)
theorem mvPolyEqOne_35 (θ : 𝓞 F) (d : ℕ) {ι : Type} : mvPolyAux_811 θ d (0 : ι →₀ ℕ) = 1 := by
  unfold mvPolyAux_811
  rw [aeval_monomial, Finsupp.prod_zero_index, map_one, one_mul]
theorem mvPolyEq_665 (θ : 𝓞 F) (d : ℕ) {ι : Type} (a : ι) (b : ℕ) (f : ι →₀ ℕ) :
    mvPolyAux_811 θ d (Finsupp.single a b + f) = mvPolyAux_849 θ d a ^ b * mvPolyAux_811 θ d f := by
  unfold mvPolyAux_811
  rw [aeval_monomial, aeval_monomial, map_one, one_mul, one_mul,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  congr 1
  exact Finsupp.prod_single_index (pow_zero _)
def ValH (θ : 𝓞 F) (d : ℕ) {ι : Type} (P : MvPolynomial (ι × Fin d) (𝓞 F)) (v : ι →₀ ℕ) (e : ℕ) (H : ℝ) : Prop :=
  IsWeightedHomogeneous (lexAux ι d) P v ∧ IsHomogeneous P e ∧ ∀ n, house ((P.coeff n : 𝓞 F) : F) ≤ H
theorem valuationCondFinsupp (θ : 𝓞 F) (d : ℕ) {ι : Type} (M : ℝ) (hM : house (θ : F) ≤ M) (hM1 : 1 ≤ M)
    (P : MvPolynomial (ι × Fin d) (𝓞 F)) (v : ι →₀ ℕ) (e : ℕ) (H : ℝ) (hP : ValH θ d P v e H) (a : ι) (b : ℕ) :
    ValH θ d (mvPolyAux_849 θ d a ^ b * P) (b • Finsupp.single a 1 + v) (b + e) (((d : ℝ) * M ^ d) ^ b * H) := by
  induction b with
  | zero => simpa using hP
  | succ b ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have e1 : mvPolyAux_849 θ d a ^ (b + 1) * P = (mvPolyAux_849 θ d a ^ b * P) * mvPolyAux_849 θ d a := by ring
    rw [e1]
    refine ⟨?_, ?_, ?_⟩
    · have := h1.mul (isWeightedHomogLex θ d a)
      convert this using 1
      rw [succ_nsmul]
      abel
    · have := h2.mul (isHomogMvPoly θ d a)
      convert this using 1
      omega
    · intro n
      have := houseLePow_6 θ d _ _ M hM hM1 h3 a n
      refine this.trans (le_of_eq ?_)
      ring
theorem valuationCondGtSum (θ : 𝓞 F) (d : ℕ) {ι : Type} (M : ℝ) (hM : house (θ : F) ≤ M) (hM1 : 1 ≤ M) (m : ι →₀ ℕ) :
    ValH θ d (mvPolyAux_811 θ d m) m (m.sum fun _ t => t) (((d : ℝ) * M ^ d) ^ (m.sum fun _ t => t)) := by
  classical
  induction m using Finsupp.induction with
  | zero =>
    rw [mvPolyEqOne_35]
    refine ⟨isWeightedHomogeneous_one (𝓞 F) _, ?_, ?_⟩
    · simpa using (isHomogeneous_one (σ := ι × Fin d) (R := 𝓞 F))
    · intro n
      rw [coeff_one]
      split_ifs
      · simpa using honeA
      · rw [aevalEqMvPowerSeries, map_zero, hzeroA]
        simp
  | single_add a b f ha hb ih =>
    rw [mvPolyEq_665]
    have := valuationCondFinsupp θ d M hM hM1 _ _ _ _ ih a b
    have mvPolySubring : (Finsupp.single a b + f).sum (fun _ t => t) = b + f.sum (fun _ t => t) := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    rw [mvPolySubring]
    refine ⟨?_, this.2.1, ?_⟩
    · convert this.1 using 1
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    · intro n
      refine (this.2.2 n).trans (le_of_eq ?_)
      ring
end Mono
section Main
variable {F : Type} [Field F] [NumberField F]
def mvPolyAux_788 (θ : 𝓞 F) (d : ℕ) (Δ : ℤ) (k : ℕ) {ι : Type} (P : MvPolynomial ι (𝓞 F)) : MvPolynomial (ι × Fin d) (𝓞 F) :=
  aeval (fun l : ι => mvPolyAux_849 θ d l) (evalNe2 (Δ : 𝓞 F) k P)
theorem evalDistinctEq_20 {ι : Type} (Δ : 𝓞 F) (k : ℕ) (P : MvPolynomial ι (𝓞 F)) (hP : P.totalDegree ≤ k) :
    evalNe2 Δ (k + 1) P = C Δ * evalNe2 Δ k P := by
  unfold evalNe2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [C_mul_monomial]
  congr 1
  have h := (le_totalDegree hm).trans hP
  rw [show k + 1 - m.sum (fun _ t => t) = (k - m.sum (fun _ t => t)) + 1 by omega, pow_succ]
  ring
theorem isWeightedHomogLex_2 (θ : 𝓞 F) (d : ℕ) {ι : Type} (m : ι →₀ ℕ) : IsWeightedHomogeneous (lexAux ι d) (mvPolyAux_811 θ d m) m :=
  (valuationCondGtSum θ d (max 1 (house (θ : F))) (le_max_right _ _) (le_max_left _ _) m).1
theorem mvPolyEqCoeff_34 (θ : 𝓞 F) (d : ℕ) (Δ : ℤ) (k : ℕ) {ι : Type} (P : MvPolynomial ι (𝓞 F)) (n : ι × Fin d →₀ ℕ) :
    (mvPolyAux_788 θ d Δ k P).coeff n = P.coeff (Finsupp.weight (lexAux ι d) n) * (Δ : 𝓞 F) ^ (k - (Finsupp.weight (lexAux ι d) n).sum fun _ t => t) *
      (mvPolyAux_811 θ d (Finsupp.weight (lexAux ι d) n)).coeff n := by
  classical
  have htermA : ∀ (m : ι →₀ ℕ) (c : 𝓞 F), aeval (fun l : ι => mvPolyAux_849 θ d l) (monomial m c) = C c * mvPolyAux_811 θ d m := by
    intro m c
    unfold mvPolyAux_811
    rw [aeval_monomial, aeval_monomial, map_one, one_mul, algebraMap_eq]
  unfold mvPolyAux_788 evalNe2
  rw [map_sum, coeff_sum]
  simp_rw [htermA, coeff_C_mul]
  have hz : ∀ m : ι →₀ ℕ, m ≠ Finsupp.weight (lexAux ι d) n → (mvPolyAux_811 θ d m).coeff n = 0 := by
    intro m hNeA
    by_contra hc
    exact hNeA (isWeightedHomogLex_2 θ d m hc).symm
  by_cases h0 : Finsupp.weight (lexAux ι d) n ∈ P.support
  · rw [Finset.sum_eq_single (Finsupp.weight (lexAux ι d) n)]
    · intro m _ hNeA
      rw [hz m hNeA, mul_zero]
    · intro h
      exact absurd h0 h
  · rw [Finset.sum_eq_zero]
    · rw [mem_support_iff, not_not] at h0
      rw [h0, zero_mul, zero_mul]
    · intro m hm
      have hNeA : m ≠ Finsupp.weight (lexAux ι d) n := by
        rintro rfl
        exact h0 hm
      rw [hz m hNeA, mul_zero]
theorem supportEqCoeff_8 {d : ℕ} {σ : Type} (T : MvPolynomial σ (𝓞 F)) (co : 𝓞 F →+ (Fin d → ℤ)) (b : Fin d) (n : σ →₀ ℕ) :
    (∑ n' ∈ T.support, monomial n' (co (T.coeff n') b)).coeff n = co (T.coeff n) b := by
  classical
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    rw [h, map_zero, Pi.zero_apply]
theorem primitiveElementConstantBound_2 (d k : ℕ) : k * primitiveElementConstant d + k * d + k * d * primitiveElementConstant d + primitiveElementConstant d ≤ kappa1 d k := by
  have hk : k ≤ (k + 2) ^ 2 := by nlinarith
  have hk1Aux : 1 ≤ (k + 2) ^ 2 := by nlinarith
  have hD3EqAdd : (d + 1) ^ 3 ≤ (d + 2) ^ 5 :=
    (Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hd1Aux : d ≤ (d + 2) ^ 5 := by
    calc d ≤ d + 2 := by omega
      _ = (d + 2) ^ 1 := (pow_one _).symm
      _ ≤ (d + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have distAux_14 : d * (d + 1) ^ 3 ≤ (d + 2) ^ 5 := by
    calc d * (d + 1) ^ 3 ≤ (d + 2) * (d + 2) ^ 3 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 3)
      _ = (d + 2) ^ 4 := by ring
      _ ≤ (d + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have A1 : k * primitiveElementConstant d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold primitiveElementConstant
    rw [show k * (16 * (d + 1) ^ 3) = 16 * (k * (d + 1) ^ 3) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hk hD3EqAdd)
  have A2 : k * d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) :=
    (Nat.mul_le_mul hk hd1Aux).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have BallEncardCondition : k * d * primitiveElementConstant d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold primitiveElementConstant
    rw [show k * d * (16 * (d + 1) ^ 3) = 16 * (k * (d * (d + 1) ^ 3)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hk distAux_14)
  have BallSigCondition : primitiveElementConstant d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold primitiveElementConstant
    exact Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.mul_le_mul hk1Aux hD3EqAdd))
  have E : kappa1 d k = 128 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold kappa1
    ring
  rw [E]
  generalize (k + 2) ^ 2 * (d + 2) ^ 5 = P at A1 A2 BallEncardCondition BallSigCondition
  omega
end Main
section Final
variable {F : Type} [Field F] [NumberField F]
theorem logBound_547 (d : ℕ) (k : ℕ) (θ : 𝓞 F) (Δ : ℤ) {ι : Type} (P : MvPolynomial ι (𝓞 F)) (B : ℝ) (hB0 : 0 ≤ B)
    (hdegAux : P.totalDegree ≤ k) (hB : ∀ a, Real.log (max 1 (house ((P.coeff a : 𝓞 F) : F))) ≤ B)
    (n : ι × Fin d →₀ ℕ) :
    Real.log (max 1 (house (((mvPolyAux_788 θ d Δ k P).coeff n : 𝓞 F) : F))) ≤
      B + (k : ℝ) * intHt Δ + (k : ℝ) * (d + d * Real.log (max 1 (house (θ : F)))) := by
  set M := max 1 (house (θ : F)) with hMdefA
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM : house (θ : F) ≤ M := le_max_right _ _
  have hMeasureLeAdd : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hlpAux : 0 ≤ intHt Δ := Real.log_nonneg (le_max_left _ _)
  by_cases hz : (mvPolyAux_788 θ d Δ k P).coeff n = 0
  · rw [hz, aevalEqMvPowerSeries, map_zero, hzeroA, max_eq_left zero_le_one, Real.log_one]
    have : 0 ≤ (k : ℝ) * intHt Δ := mul_nonneg (Nat.cast_nonneg _) hlpAux
    have : 0 ≤ (k : ℝ) * (d + d * Real.log M) :=
      mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hMeasureLeAdd))
    linarith
  set m := Finsupp.weight (lexAux ι d) n with hm
  have hc := mvPolyEqCoeff_34 θ d Δ k P n
  rw [← hm] at hc
  rw [hc] at hz ⊢
  have hρ : P.coeff m ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hz)
  have hmkImpl : (m.sum fun _ t => t) ≤ k := (le_totalDegree (mem_support_iff.2 hρ)).trans hdegAux
  set A := max 1 (house ((P.coeff m : 𝓞 F) : F)) with hA
  set D := max 1 |(Δ : ℝ)| with hD
  set E := ((d : ℝ) + 1) * M ^ d with hE
  have hA1 : 1 ≤ A := le_max_left _ _
  have hD1 : 1 ≤ D := le_max_left _ _
  have hE1 : 1 ≤ E := by
    have : 1 ≤ M ^ d := one_le_pow₀ hM1
    have : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    nlinarith
  have h1 : house ((P.coeff m : 𝓞 F) : F) ≤ A := le_max_right _ _
  have h2 : house (((Δ : 𝓞 F) ^ (k - m.sum fun _ t => t) : 𝓞 F) : F) ≤ D ^ k := by
    rw [aevalEqMvPowerSeries, map_pow, map_intCast]
    refine (hpowA _ _).trans ((pow_le_pow_left₀ (houseNonneg _) ((hint Δ).trans (le_max_right (1 : ℝ) _)) _).trans ?_)
    exact pow_le_pow_right₀ hD1 (Nat.sub_le _ _)
  have h3 : house (((mvPolyAux_811 θ d m).coeff n : 𝓞 F) : F) ≤ E ^ k := by
    refine ((valuationCondGtSum θ d M hM hM1 m).2.2 n).trans ?_
    refine (pow_le_pow_left₀ (by positivity) ?_ _).trans (pow_le_pow_right₀ hE1 hmkImpl)
    have : (0 : ℝ) ≤ M ^ d := by positivity
    rw [hE]
    nlinarith
  have hprodA : house (((P.coeff m * (Δ : 𝓞 F) ^ (k - m.sum fun _ t => t) * (mvPolyAux_811 θ d m).coeff n : 𝓞 F)) : F) ≤
      A * D ^ k * E ^ k := by
    rw [aevalEqMvPowerSeries, map_mul, map_mul, ← aevalEqMvPowerSeries, ← aevalEqMvPowerSeries, ← aevalEqMvPowerSeries]
    refine (houseBound_3 _ _).trans ?_
    refine mul_le_mul ?_ h3 (houseNonneg _) (by positivity)
    refine (houseBound_3 _ _).trans ?_
    exact mul_le_mul h1 h2 (houseNonneg _) (by positivity)
  have diffExp : Real.log (max 1 (house (((P.coeff m * (Δ : 𝓞 F) ^ (k - m.sum fun _ t => t) * (mvPolyAux_811 θ d m).coeff n : 𝓞 F)) : F))) ≤
      Real.log A + k * Real.log D + k * Real.log E := by
    have hpos : 0 < A * D ^ k * E ^ k := by positivity
    refine (Real.log_le_log (by positivity) (max_le (by nlinarith [one_le_pow₀ (n := k) hD1, one_le_pow₀ (n := k) hE1, mul_le_mul hA1 (one_le_pow₀ (n := k) hD1) zero_le_one (by linarith)]) hprodA)).trans (le_of_eq ?_)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
  have hlAImpl : Real.log A ≤ B := hB m
  have hLENeZero : Real.log E ≤ d + d * Real.log M := by
    rw [hE, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (d : ℝ) + 1 by positivity)
    linarith
  have hOneLeLogDiscr : Real.log D = intHt Δ := rfl
  have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left hLENeZero hk0Aux
  rw [hOneLeLogDiscr] at diffExp
  linarith
end Final
theorem rangeEqIdeal : NumFieldPolyCond_9 := by
  intro F _ _ d k θ f Δ co hT ι κ ρ B hdegAux hB
  classical
  let T : κ → MvPolynomial (ι × Fin d) (𝓞 F) := fun i => mvPolyAux_788 θ d Δ k (ρ i)
  refine ⟨fun q => ∑ n ∈ (T q.1).support, monomial n (co ((T q.1).coeff n) q.2), ?_, ?_, ?_⟩
  · intro q
    unfold totalDegree
    apply Finset.sup_le
    intro n hn
    rw [mem_support_iff, supportEqCoeff_8] at hn
    have hTn : (T q.1).coeff n ≠ 0 := fun h => hn (by rw [h, map_zero, Pi.zero_apply])
    have hc := mvPolyEqCoeff_34 θ d Δ k (ρ q.1) n
    change (mvPolyAux_788 θ d Δ k (ρ q.1)).coeff n ≠ 0 at hTn
    rw [hc] at hTn
    have hρ := left_ne_zero_of_mul (left_ne_zero_of_mul hTn)
    have hS := right_ne_zero_of_mul hTn
    have hh := (valuationCondGtSum θ d (max 1 (house (θ : F))) (le_max_right _ _) (le_max_left _ _)
      (Finsupp.weight (lexAux ι d) n)).2.1 hS
    have e1 : (n.sum fun _ e => e) = Finsupp.weight 1 n := by
      simp [Finsupp.weight_apply]
    rw [e1, hh]
    exact (le_totalDegree (mem_support_iff.2 hρ)).trans (hdegAux q.1)
  · intro q n
    rw [supportEqCoeff_8]
    refine (hT.hLogBound_22 _ _).trans ?_
    have hB0 : 0 ≤ B := (Real.log_nonneg (le_max_left _ _)).trans (hB q.1 0)
    have h := logBound_547 d k θ Δ (ρ q.1) B hB0 (hdegAux q.1) (hB q.1) n
    have hX := oneLeLogDiscr F
    have hc0 : (0 : ℝ) ≤ primitiveElementConstant d := Nat.cast_nonneg _
    have hΔ := hT.hPrimitiveElementConstantBound
    have hθ := hT.hθ
    have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hd0Aux : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have hN : ((k * primitiveElementConstant d + k * d + k * d * primitiveElementConstant d + primitiveElementConstant d : ℕ) : ℝ) ≤ (kappa1 d k : ℝ) := by
      exact_mod_cast primitiveElementConstantBound_2 d k
    push_cast at hN
    have i1A : (k : ℝ) * intHt Δ ≤ k * (primitiveElementConstant d * logDiscr_7 F) := mul_le_mul_of_nonneg_left hΔ hk0Aux
    have i2A : (k : ℝ) * (d * Real.log (max 1 (house (θ : F)))) ≤ k * (d * (primitiveElementConstant d * logDiscr_7 F)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ hd0Aux) hk0Aux
    have i3A : (k : ℝ) * d ≤ k * d * logDiscr_7 F := by nlinarith [mul_nonneg hk0Aux hd0Aux]
    have i4A := mul_le_mul_of_nonneg_right hN (show (0 : ℝ) ≤ logDiscr_7 F by linarith)
    change Real.log (max 1 (house (((mvPolyAux_788 θ d Δ k (ρ q.1)).coeff n : 𝓞 F) : F))) + primitiveElementConstant d * logDiscr_7 F ≤ B + kappa1 d k * logDiscr_7 F
    nlinarith
  · intro i
    rw [evalDistinctEq_20 _ _ _ (hdegAux i), map_mul, aeval_C, algebraMap_eq]
    change _ = C (Δ : 𝓞 F) * mvPolyAux_788 θ d Δ k (ρ i)
    refine MvPolynomial.ext _ _ (fun n => ?_)
    rw [coeff_C_mul, hT.coord, coeff_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    show (C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F))
      (∑ n' ∈ (mvPolyAux_788 θ d Δ k (ρ i)).support, monomial n' (co ((mvPolyAux_788 θ d Δ k (ρ i)).coeff n') b))).coeff n = _
    rw [coeff_C_mul, coeff_map, supportEqCoeff_8, eq_intCast, zsmul_eq_mul]
    ring
end HouseNormMulLeTheory
theorem mvPolyEqAeval_13 : NumFieldPolyCond_9 := HouseNormMulLeTheory.rangeEqIdeal
end Arithmetic
end
end
/- P.M43809 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
namespace MemInfWeightApplyTheory
open APF APF.PPM.WCP MvPolynomial
theorem addEq_1183 (p : ℕ) {ν : Type} {dep : ν → ℕ} (τ : ν → ℝ) (δ : ℝ) (a : ProjH dep) :
    idlEqP p (fun l => τ l + δ) a = idlEqP p τ a + δ * idlEqP p 1 a := by
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [nsmul_eq_mul, Pi.one_apply]
  ring
end MemInfWeightApplyTheory
open APF.PPM.WCP in
theorem submodMemInf_2 : PrimeSubmodDepCond_5 := by
  intro p _ K _ ν n k τ δ γ hδ Q hQ
  rw [Submodule.mem_inf] at hQ
  obtain ⟨h1, h2⟩ := hQ
  rw [depIffSupp] at h1 h2 ⊢
  intro a ha
  have e1 : idlEqP p 1 a ≤ (k : ℝ) := h1 a ha
  have e2 : idlEqP p τ a ≤ γ := h2 a ha
  rw [MemInfWeightApplyTheory.addEq_1183]
  nlinarith [mul_le_mul_of_nonneg_left e1 hδ]
end Arithmetic
end
end
/- P.M48886 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF MvPolynomial NumberField
theorem charZeroWittVector_2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] :
    CharZero (WittVector p K) := by
  have hp : (p : WittVector p K) ≠ 0 := by
    intro h
    have h1 := WittVector.coeff_p_pow (p := p) (R := K) 1
    rw [pow_one, h, WittVector.zero_coeff] at h1
    exact zero_ne_one h1
  refine charZero_of_inj_zero fun n => ?_
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_contra h0
    by_cases hd : p ∣ n
    · obtain ⟨n', rfl⟩ := hd
      have hn' : n' ≠ 0 := by rintro rfl; exact h0 (mul_zero p)
      have hlt : n' < p * n' :=
        lt_mul_left (Nat.pos_of_ne_zero hn') (Fact.out : p.Prime).one_lt
      push_cast at hn
      exact mul_ne_zero hp (fun h => hn' (ih n' hlt h)) hn
    · have := congrArg (WittVector.constantCoeff (p := p) (R := K)) hn
      rw [map_natCast, map_zero, CharP.cast_eq_zero_iff K p] at this
      exact hd this
theorem pEqQ_33 {R : Type} [CommRing R] [IsDomain R] [CharZero R] {d : ℕ}
    (P Q : MvPolynomial (Fin d) R)
    (h : ∀ m : Fin d → ℤ, eval (fun i => (m i : R)) P = eval (fun i => (m i : R)) Q) : P = Q := by
  classical
  rw [← sub_eq_zero]
  refine eq_zero_of_eval_zero_at_prod_finset (P - Q)
    (fun _ => (Finset.range ((P - Q).totalDegree + 1)).image fun k : ℕ => ((k : ℤ) : R))
    (fun i => ?_) fun x hx => ?_
  · rw [Finset.card_image_of_injective _ ?_, Finset.card_range]
    · exact Nat.lt_succ_of_le (degreeOf_le_totalDegree _ i)
    · intro a b hab
      exact_mod_cast (Int.cast_injective hab : (a : ℤ) = b)
  · choose k _ hkx using fun i => Finset.mem_image.1 (hx i)
    have hx' : x = fun i => (((k i : ℕ) : ℤ) : R) := funext fun i => (hkx i).symm
    rw [hx', map_sub, h, sub_self]
theorem charZeroWittVector : NumFieldPolyCond_21 := by
  intro F _ _ d θ f Δ co Nf p _ σ _ hN hσ
  have : CharZero (WittVector p (ResGeo.PFC p)) := charZeroWittVector_2 p _
  refine pEqQ_33 _ _ fun m => ?_
  have hx : ∀ i, (∑ a : Fin d, σ i (θ ^ (a : ℕ)) * ((m a : ℤ) : WittVector p (ResGeo.PFC p))) =
      σ i (∑ a : Fin d, m a • θ ^ (a : ℕ)) := by
    intro i
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [zsmul_eq_mul, map_mul, map_intCast, mul_comm]
  calc eval (fun i => ((m i : ℤ) : WittVector p (ResGeo.PFC p)))
        (∏ i : Fin d, ∑ a : Fin d, C (σ i (θ ^ (a : ℕ))) * X a)
      = ∏ i : Fin d, σ i (∑ a : Fin d, m a • θ ^ (a : ℕ)) := by
        simp only [map_prod, map_sum, map_mul, eval_C, eval_X]
        exact Finset.prod_congr rfl fun i _ => (hx i).trans (map_sum _ _ _)
    _ = ((Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ)) : ℤ) : WittVector p (ResGeo.PFC p)) := hσ _
    _ = ((eval m Nf : ℤ) : WittVector p (ResGeo.PFC p)) := by rw [hN]
    _ = eval (fun i => ((m i : ℤ) : WittVector p (ResGeo.PFC p))) (map (Int.castRingHom _) Nf) := by
        clear hN
        induction Nf using MvPolynomial.induction_on with
        | C a => simp
        | add P Q hP hQ => simp [hP, hQ]
        | mul_X P i hP => simp [hP]
end Arithmetic
end
end
/- P.M50428 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
namespace MemToAddSubgroupToAddSubgroupTheory
open APF APF.PPM.WCP MvPolynomial
section gen
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {σ : Type} {dep : σ → ℕ}
theorem depMemSubmodDep_21 (ω : σ → ℝ) : (1 : psIdl K dep) ∈ smDep2 p dep K ω 0 := by
  have h := powDep2 (zero_mem (smDep2 p dep K ω 0)) 0
  simpa using h
theorem prodMemSubmodDep_5 {ω : σ → ℝ} {α : Type} (s : Finset α) (g : α → psIdl K dep) (e : α → ℝ)
    (h : ∀ i ∈ s, g i ∈ smDep2 p dep K ω (e i)) : ∏ i ∈ s, g i ∈ smDep2 p dep K ω (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using depMemSubmodDep_21 (p := p) (K := K) (dep := dep) ω
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mulDep3 (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
theorem depMembership_12 (ω : σ → ℝ) (v : inrE dep) : (X v : psIdl K dep) ∈ smDep2 p dep K ω (ω v.1.1 * natBd p v) := by
  rw [depIffSupp2]
  intro a ha
  have ha' : a ∈ (monomial (Finsupp.single v 1) (1 : K)).support := ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha'), idlEqP, Finsupp.weight_single, one_smul]
theorem depMemSubmodDep_12 (ω : σ → ℝ) (x : K) : (C x : psIdl K dep) ∈ smDep2 p dep K ω 0 := by
  rw [depIffSupp2]
  intro a ha
  rw [C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), idlEqP, map_zero]
variable (p K dep) in
def depAux_62 (ω : σ → ℝ) (c : ℝ) : WVD.MulSubgroups (psIdl K dep) where
  F γ := (smDep2 p dep K ω (c * γ)).toAddSubgroup
  one := by
    rw [Submodule.mem_toAddSubgroup]
    simpa using depMemSubmodDep_21 (p := p) (K := K) (dep := dep) ω
  mul := by
    intro x y a b ha hb
    rw [Submodule.mem_toAddSubgroup] at ha hb ⊢
    have h := mulDep3 ha hb
    rw [Int.cast_add, mul_add]
    exact h
theorem depIffSubmodDep_2 {ω : σ → ℝ} {c : ℝ} {γ : ℤ} {x : psIdl K dep} :
    x ∈ (depAux_62 p K dep ω c).F γ ↔ x ∈ smDep2 p dep K ω (c * γ) := Iff.rfl
end gen
section lin
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {d n : ℕ}
abbrev depAux_123 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ) (ω : ι → ℝ) (l : ι) :
    WVD.MulSubgroups (psIdl K (fun _ : ι × Fin d => n)) :=
  depAux_62 p K (fun _ : ι × Fin d => n) (fun q => ω q.1) (ω l * ((p : ℝ) / (p : ℝ) ^ n))
omit [Fact p.Prime] in
theorem finsupp4 (ω : ι → ℝ) (l : ι) (j : ℕ) :
    ω l * ((p : ℝ) / (p : ℝ) ^ n) * (((1 * (p : ℤ) ^ j : ℤ)) : ℝ) = ω l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  push_cast
  rw [pow_succ]
  ring
theorem univGt (ω : ι → ℝ) (l : ι) (a : Fin d) (m : ℕ) :
    WVD.AnalyticAtH (depAux_123 p K ι d n ω l) 1 m (aevalId p (fun _ : ι × Fin d => n) K (l, a)) := by
  intro j _
  rw [depIffSubmodDep_2]
  simp only [aevalId, WittVector.coeff_mk]
  split_ifs with h
  · have hx := depMembership_12 (p := p) (K := K) (dep := fun _ : ι × Fin d => n) (fun q : ι × Fin d => ω q.1) (⟨((l, a), j), h⟩ : inrE (fun _ : ι × Fin d => n))
    rw [finsupp4]
    exact hx
  · exact zero_mem _
theorem depGt_10 (ω : ι → ℝ) (l : ι) (m : ℕ) (c : WittVector p K) :
    WVD.AnalyticAtH (depAux_123 p K ι d n ω l) 0 m (WittVector.map (C : K →+* psIdl K (fun _ : ι × Fin d => n)) c) := by
  intro j _
  rw [depIffSubmodDep_2, WittVector.map_coeff]
  simpa using depMemSubmodDep_12 (p := p) (dep := fun _ : ι × Fin d => n) (fun q : ι × Fin d => ω q.1) (c.coeff j)
theorem depGt_11 (ω : ι → ℝ) (l : ι) (m : ℕ) (c : Fin d → WittVector p K) :
    WVD.AnalyticAtH (depAux_123 p K ι d n ω l) 1 m
      (∑ a : Fin d, WittVector.map (C : K →+* psIdl K (fun _ : ι × Fin d => n)) (c a) *
        aevalId p (fun _ : ι × Fin d => n) K (l, a)) :=
  WVD.AnalyticAtH.mprA fun a _ => ((depGt_10 ω l m (c a)).mul (univGt ω l a m)).ofeqA (zero_add 1)
theorem wittVectorMemSubmodDep_2 (ω : ι → ℝ) (c : Fin d → Fin d → WittVector p K) (v : inrE (fun _ : ι × Fin d => n)) :
    (∑ a : Fin d, WittVector.map (C : K →+* psIdl K (fun _ : ι × Fin d => n)) (c v.1.1.2 a) *
        aevalId p (fun _ : ι × Fin d => n) K (v.1.1.1, a)).coeff v.1.2 ∈
      smDep2 p (fun _ : ι × Fin d => n) K (fun q => ω q.1) ((fun q : ι × Fin d => ω q.1) v.1.1 * natBd p v) := by
  have h := depGt_11 (n := n) ω v.1.1.1 v.1.2 (c v.1.1.2) v.1.2 le_rfl
  rw [depIffSubmodDep_2, finsupp4] at h
  exact h
end lin
end MemToAddSubgroupToAddSubgroupTheory
open APF APF.PPM.WCP MvPolynomial MemToAddSubgroupToAddSubgroupTheory in
theorem aevalMonomMapOne : PrimeWittVectorCond_23 := by
  intro p _ K _ ι d n c ω a
  simp only [wittVectorAevalEq_2, ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  have e : idlEqP p (fun q : ι × Fin d => ω q.1) a =
      ∑ v ∈ a.support, (a v : ℝ) * ((fun q : ι × Fin d => ω q.1) v.1.1 * natBd p v) := by
    simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  rw [e]
  exact prodMemSubmodDep_5 _ _ _ fun v _ => powDep2 (wittVectorMemSubmodDep_2 ω c v) (a v)
end Arithmetic
end
end
/- P.M62127 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial
theorem keyNull_2 : PrimeCond_25 := by
  intro p _ K _ ν κ κ' φ n k k' s ψ r r' τ τ' γ γ' U U' hD hB h0 hU
  have key : ∀ j, j ≤ s →
      (null p K n k r τ γ U j).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' j := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [null]
    | succ j ih =>
      intro hj
      have hjs : j < s := hj
      have ih' := ih (Nat.le_of_succ_le hj)
      rw [null, null, Submodule.map_sup]
      refine sup_le_sup ih' ?_
      refine (Submodule.map_inf_le _).trans (inf_le_inf (hB j hjs) ?_)
      refine le_iInf fun f => (Submodule.map_mono (iInf_le _ f)).trans ?_
      rw [Submodule.map_mul, Submodule.map_sup, Submodule.map_sup]
      have hspanA : (Submodule.span K {U j f}).map ψ.toLinearMap ≤ Submodule.span K {U' j f} := by
        rw [Submodule.map_span, Set.image_singleton]
        exact Submodule.span_le.2 (by simpa using hU j hjs f)
      exact mul_le_mul' (sup_le_sup (sup_le_sup hspanA h0) ih') hD
  exact key s le_rfl
end Arithmetic
end
end
/- P.M62819 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF NumberField Polynomial
namespace CoeffPOneProdBijectiveTheory
theorem aevalEq_89 {A B : Type*} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] (φ : A →+* B)
    (a : A) (f : ℤ[X]) : aeval (φ a) f = φ (aeval a f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c => simp [eq_intCast]
theorem wittVectorEqSubfield_2 (p : ℕ) [Fact p.Prime] (n : ℤ) :
    (n : WittVector p (ResGeo.PFC p)).coeff 0 = (n : ResGeo.PFC p) :=
  map_intCast (WittVector.constantCoeff (p := p) (R := ResGeo.PFC p)) n
theorem isUnitWittVector_2 (p : ℕ) [Fact p.Prime] (n : ℤ) (h : ¬ (p : ℤ) ∣ n) :
    IsUnit (n : WittVector p (ResGeo.PFC p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [wittVectorEqSubfield_2]
  exact fun h0 => h ((CharP.intCast_eq_zero_iff (ResGeo.PFC p) p n).1 h0)
theorem charZeroWittVector_3 (p : ℕ) [Fact p.Prime] : CharZero (WittVector p (ResGeo.PFC p)) := by
  refine charZero_of_inj_zero fun n hn => ?_
  by_contra h0
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0 p (Nat.Prime.ne_one Fact.out)
  have hp0 : (p : WittVector p (ResGeo.PFC p)) ≠ 0 := fun h => by
    have h1 := WittVector.coeff_p_one p (ResGeo.PFC p)
    rw [h] at h1
    simp at h1
  have hmuImpl : IsUnit (m : WittVector p (ResGeo.PFC p)) := by
    have := isUnitWittVector_2 p (m : ℤ) (by exact_mod_cast hm)
    exact_mod_cast this
  push_cast at hn
  rw [hmuImpl.mul_left_eq_zero] at hn
  exact hp0 (pow_eq_zero_iff'.1 hn).1
end CoeffPOneProdBijectiveTheory
namespace CoeffPOneProdBijectiveTheory
theorem subfieldEqAeval_7 {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : NumFieldPolyRankNullData F d θ f Δ co) (p : ℕ) [Fact p.Prime] (hΔ : ¬ (p : ℤ) ∣ Δ) :
    ∃ a : Fin d → ResGeo.PFC p, Function.Injective a ∧
      ∀ i, aeval (a i) f = 0 ∧ aeval (a i) (derivative f) ≠ 0 := by
  classical
  have hCastRingHomEq : (Δ : ResGeo.PFC p) ≠ 0 := fun h0 =>
    hΔ ((CharP.intCast_eq_zero_iff (ResGeo.PFC p) p Δ).1 h0)
  obtain ⟨A, B, hAB⟩ := hT.norm2
  have hderAux : ∀ a : ResGeo.PFC p, aeval a f = 0 → aeval a (derivative f) ≠ 0 := by
    intro a ha hd
    have h1 := congrArg (aeval a) hAB
    have h2 : (Δ : ResGeo.PFC p) = 0 := by simpa [ha, hd] using h1.symm
    exact hCastRingHomEq h2
  set fb := f.map (algebraMap ℤ (ResGeo.PFC p)) with hfb
  have hmonAux : fb.Monic := hT.monic.map _
  have hdegAux : fb.natDegree = d := by rw [hfb, hT.monic.natDegree_map]; exact hT.hNatDegreeEqD
  have hcard : fb.roots.card = d := by
    rw [← hdegAux]; exact splits_iff_card_roots.1 (IsAlgClosed.splits fb)
  have hsep : fb.Separable := by
    rw [Polynomial.separable_def]
    have h1 := congrArg (Polynomial.map (algebraMap ℤ (ResGeo.PFC p))) hAB
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← Polynomial.derivative_map,
      ← hfb] at h1
    have hu : C (Δ : ResGeo.PFC p)⁻¹ * C (algebraMap ℤ (ResGeo.PFC p) Δ) = 1 := by
      rw [← C_mul, eq_intCast, inv_mul_cancel₀ hCastRingHomEq, C_1]
    refine ⟨C (Δ : ResGeo.PFC p)⁻¹ * A.map (algebraMap ℤ (ResGeo.PFC p)),
      C (Δ : ResGeo.PFC p)⁻¹ * B.map (algebraMap ℤ (ResGeo.PFC p)), ?_⟩
    linear_combination (C (Δ : ResGeo.PFC p)⁻¹) * h1 + hu
  have hnd : fb.roots.Nodup := Polynomial.nodup_roots hsep
  have hs : fb.roots.toFinset.card = d := by rw [Multiset.toFinset_card_of_nodup hnd, hcard]
  have key : ∀ b ∈ fb.roots.toFinset, aeval b f = 0 := fun b hb => by
    rw [Multiset.mem_toFinset, mem_roots hmonAux.ne_zero, IsRoot, hfb, eval_map_algebraMap] at hb
    exact hb
  let e := fb.roots.toFinset.equivFinOfCardEq hs
  refine ⟨fun i => ((e.symm i : fb.roots.toFinset) : ResGeo.PFC p),
    fun i j h => e.symm.injective (Subtype.ext h), fun i => ?_⟩
  have hm := key _ (e.symm i).2
  exact ⟨hm, hderAux _ hm⟩
theorem aevalEqZero_95 {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : NumFieldPolyRankNullData F d θ f Δ co) {R : Type*} [CommRing R] (β : R)
    (hβ : aeval β f = 0) (h : ℤ[X]) (hh : aeval θ h = 0) : aeval β h = 0 := by
  have hf1 : f ≠ 1 := by
    intro h1
    have hd : 0 < d := hT.rank ▸ Module.finrank_pos
    have := hT.hNatDegreeEqD
    rw [h1, natDegree_one] at this
    omega
  have hlt : (Polynomial.modByMonic h f).natDegree < d := hT.hNatDegreeEqD ▸ natDegree_modByMonic_lt h hT.monic hf1
  have hsum := aeval_eq_sum_range' hlt θ
  rw [aeval_modByMonic_eq_self_of_root hT.root, hh, Finset.sum_range] at hsum
  have hc := Fintype.linearIndependent_iff.1 hT.indep (fun i => (Polynomial.modByMonic h f).coeff i) hsum.symm
  have hr0 : Polynomial.modByMonic h f = 0 := by
    ext n
    by_cases hn : n < d
    · simpa using hc ⟨n, hn⟩
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  rw [← aeval_modByMonic_eq_self_of_root hβ, hr0, map_zero]
def toAffinePoint_8 {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) (x : 𝓞 F) : ℤ[X] :=
  ∑ a : Fin d, C (co x a) * X ^ (a : ℕ)
theorem valueEqZero_1345 {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) :
    toAffinePoint_8 co 0 = 0 := by simp [toAffinePoint_8]
theorem addEq_520 {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) (x y : 𝓞 F) :
    toAffinePoint_8 co (x + y) = toAffinePoint_8 co x + toAffinePoint_8 co y := by
  simp [toAffinePoint_8, Finset.sum_add_distrib, add_mul]
theorem aevalEqSum_5 {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) {R : Type*}
    [CommRing R] (β : R) (x : 𝓞 F) : aeval β (toAffinePoint_8 co x) = ∑ a : Fin d, (co x a : R) * β ^ (a : ℕ) := by
  simp [toAffinePoint_8]
theorem aevalEqMul_8 {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : NumFieldPolyRankNullData F d θ f Δ co) (x : 𝓞 F) :
    aeval θ (toAffinePoint_8 co x) = (Δ : 𝓞 F) * x := by
  rw [aevalEqSum_5, hT.coord]
  simp [zsmul_eq_mul]
def toFunAeval_2 {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) {W : Type} [CommRing W]
    (u β : W) (h1 : u * aeval β (toAffinePoint_8 co 1) = 1)
    (hm : ∀ x y, u * aeval β (toAffinePoint_8 co (x * y)) = u * aeval β (toAffinePoint_8 co x) * (u * aeval β (toAffinePoint_8 co y))) :
    𝓞 F →+* W where
  toFun x := u * aeval β (toAffinePoint_8 co x)
  map_one' := h1
  map_mul' := hm
  map_zero' := by simp [valueEqZero_1345]
  map_add' x y := by simp [addEq_520, mul_add]
theorem aevalEq_909 {F : Type} [Field F] [NumberField F] {d : ℕ} (co : 𝓞 F →+ (Fin d → ℤ)) {W : Type}
    [CommRing W] (u β : W) (h1 hm) (x : 𝓞 F) : toFunAeval_2 co u β h1 hm x = u * aeval β (toAffinePoint_8 co x) := rfl
end CoeffPOneProdBijectiveTheory
namespace CoeffPOneProdBijectiveTheory
theorem injectiveAlgebraMapEq {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ}
    {co : 𝓞 F →+ (Fin d → ℤ)} (hT : NumFieldPolyRankNullData F d θ f Δ co) {L : Type} [Field L] [Algebra ℚ L]
    (τ τ' : F →ₐ[ℚ] L) (h : τ (θ : F) = τ' (θ : F)) : τ = τ' := by
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := IsFractionRing.injective (𝓞 F) F
  have h1 : LinearIndependent ℤ (fun a : Fin d => (θ : F) ^ (a : ℕ)) := by
    have := hT.indep.map' ((Algebra.linearMap (𝓞 F) F).restrictScalars ℤ)
      (LinearMap.ker_eq_bot.2 hinj)
    simpa [Function.comp_def] using this
  have hli : LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ)) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).1 h1
  have hd : 0 < d := hT.rank ▸ Module.finrank_pos
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let B := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hT.rank])
  have hB : τ.toLinearMap = τ'.toLinearMap := B.ext fun a => by
    simp [B, h]
  exact AlgHom.ext fun y => LinearMap.congr_fun hB y
end CoeffPOneProdBijectiveTheory
open CoeffPOneProdBijectiveTheory in
theorem monicInjective : ArithCond_316 := by
  intro hH F _ _ d θ f Δ co hT p _ hΔ
  obtain ⟨a, hWittVector_35, ha⟩ := subfieldEqAeval_7 hT p hΔ
  choose α hα using fun i => hH p f (a i) hT.monic (ha i).1 (ha i).2
  have hInjectiveEq_56 : Function.Injective α := fun i j h => hWittVector_35 (by rw [← (hα i).2, ← (hα j).2, h])
  have hu : IsUnit (Δ : WittVector p (ResGeo.PFC p)) := isUnitWittVector_2 p Δ hΔ
  set u : WittVector p (ResGeo.PFC p) := ↑hu.unit⁻¹
  have hMulEqValInvMul : u * Δ = 1 := hu.val_inv_mul
  have hrel : ∀ i x y, (Δ : WittVector p (ResGeo.PFC p)) * aeval (α i) (toAffinePoint_8 co (x * y)) =
      aeval (α i) (toAffinePoint_8 co x) * aeval (α i) (toAffinePoint_8 co y) := by
    intro i x y
    have := aevalEqZero_95 hT (α i) (hα i).1 (C Δ * toAffinePoint_8 co (x * y) - toAffinePoint_8 co x * toAffinePoint_8 co y) (by
      simp only [map_sub, map_mul, aeval_C, aevalEqMul_8 hT, eq_intCast, map_intCast]
      ring)
    simp only [map_sub, map_mul, aeval_C, eq_intCast, map_intCast, sub_eq_zero] at this
    exact this
  have honeA : ∀ i, aeval (α i) (toAffinePoint_8 co 1) = (Δ : WittVector p (ResGeo.PFC p)) := by
    intro i
    have := aevalEqZero_95 hT (α i) (hα i).1 (toAffinePoint_8 co 1 - C Δ) (by
      simp only [map_sub, aeval_C, aevalEqMul_8 hT, eq_intCast, map_intCast]
      ring)
    simp only [map_sub, aeval_C, eq_intCast, map_intCast, sub_eq_zero] at this
    exact this
  let σ : Fin d → (𝓞 F →+* WittVector p (ResGeo.PFC p)) := fun i =>
    toFunAeval_2 co u (α i) (by rw [honeA]; exact hMulEqValInvMul) (fun x y => by
      linear_combination (u * u) * hrel i x y - (u * aeval (α i) (toAffinePoint_8 co (x * y))) * hMulEqValInvMul)
  refine ⟨σ, fun x => ?_⟩
  haveI := charZeroWittVector_3 p
  let ι : WittVector p (ResGeo.PFC p) →+*
      AlgebraicClosure (FractionRing (WittVector p (ResGeo.PFC p))) :=
    (algebraMap (FractionRing (WittVector p (ResGeo.PFC p)))
      (AlgebraicClosure (FractionRing (WittVector p (ResGeo.PFC p))))).comp
      (algebraMap (WittVector p (ResGeo.PFC p)) (FractionRing (WittVector p (ResGeo.PFC p))))
  have hι : Function.Injective ι :=
    (algebraMap (FractionRing (WittVector p (ResGeo.PFC p)))
      (AlgebraicClosure (FractionRing (WittVector p (ResGeo.PFC p))))).injective.comp
      (IsFractionRing.injective _ _)
  haveI : CharZero (AlgebraicClosure (FractionRing (WittVector p (ResGeo.PFC p)))) :=
    charZero_of_inj_zero fun n hn => by
      have h' : (n : WittVector p (ResGeo.PFC p)) = 0 := hι (by rw [map_natCast, map_zero]; exact hn)
      exact_mod_cast h'
  have hBaseChangeEqAlgebraMap : (Δ : AlgebraicClosure (FractionRing (WittVector p (ResGeo.PFC p)))) ≠ 0 := by
    exact_mod_cast hT.ne
  have hex : ∀ τ : F →ₐ[ℚ] AlgebraicClosure (FractionRing (WittVector p (ResGeo.PFC p))),
      ∃ i, τ (θ : F) = ι (α i) := by
    classical
    intro τ
    by_contra hno
    push_neg at hno
    set fL := f.map (algebraMap ℤ (AlgebraicClosure (FractionRing (WittVector p (ResGeo.PFC p)))))
      with hFLNePoly
    have hFLNeMonic : fL ≠ 0 := (hT.monic.map _).ne_zero
    have oneLeExpExp : ∀ β, aeval β f = 0 → β ∈ fL.roots.toFinset := fun β hβ => by
      rw [Multiset.mem_toFinset, mem_roots hFLNeMonic, IsRoot, hFLNePoly, eval_map_algebraMap]
      exact hβ
    have hτ : aeval (τ (θ : F)) f = 0 := by
      have := aevalEq_89 (τ.toRingHom.comp (algebraMap (𝓞 F) F)) θ f
      rw [hT.root, map_zero] at this
      exact this
    have hα' : ∀ i, aeval (ι (α i)) f = 0 := fun i => by rw [aevalEq_89, (hα i).1, map_zero]
    have hsub : insert (τ (θ : F)) (Finset.univ.image fun i => ι (α i)) ⊆ fL.roots.toFinset := by
      intro β hβ
      rw [Finset.mem_insert, Finset.mem_image] at hβ
      rcases hβ with rfl | ⟨i, -, rfl⟩
      · exact oneLeExpExp _ hτ
      · exact oneLeExpExp _ (hα' i)
    have hnot : τ (θ : F) ∉ Finset.univ.image fun i => ι (α i) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun i h => hno i h.symm
    have hc := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' fL))
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ (show Function.Injective (fun i => ι (α i)) from hι.comp hInjectiveEq_56),
      Finset.card_univ, Fintype.card_fin, hFLNePoly, hT.monic.natDegree_map, hT.hNatDegreeEqD] at hc
    omega
  choose Φ hΦ using hex
  have hInjectiveEq_50 : Function.Injective Φ := fun τ τ' h =>
    injectiveAlgebraMapEq hT τ τ' (by rw [hΦ τ, hΦ τ', h])
  have hbij : Function.Bijective Φ := by
    refine (Fintype.bijective_iff_injective_and_card Φ).2 ⟨hInjectiveEq_50, ?_⟩
    rw [AlgHom.card, hT.rank, Fintype.card_fin]
  have hptAux : ∀ τ : F →ₐ[ℚ] AlgebraicClosure (FractionRing (WittVector p (ResGeo.PFC p))),
      τ (x : F) = ι (σ (Φ τ) x) := by
    intro τ
    have e1 := aevalEq_89 (τ.toRingHom.comp (algebraMap (𝓞 F) F)) θ (toAffinePoint_8 co x)
    have e2 := aevalEq_89 ι (α (Φ τ)) (toAffinePoint_8 co x)
    have e3A : (τ.toRingHom.comp (algebraMap (𝓞 F) F)) θ = ι (α (Φ τ)) := hΦ τ
    rw [e3A, e2, aevalEqMul_8 hT] at e1
    have e4 : aeval (α (Φ τ)) (toAffinePoint_8 co x) = (Δ : WittVector p (ResGeo.PFC p)) * σ (Φ τ) x := by
      simp only [σ, aevalEq_909]
      rw [← mul_assoc, mul_comm (Δ : WittVector p (ResGeo.PFC p)) u, hMulEqValInvMul, one_mul]
    rw [e4, map_mul, map_mul, map_intCast, map_intCast] at e1
    exact (mul_left_cancel₀ hBaseChangeEqAlgebraMap e1).symm
  apply hι
  rw [map_prod]
  have hN := Algebra.norm_eq_prod_embeddings ℚ
    (AlgebraicClosure (FractionRing (WittVector p (ResGeo.PFC p)))) (x : F)
  rw [← Algebra.coe_norm_int x] at hN
  calc ∏ i, ι (σ i x) = ∏ τ : F →ₐ[ℚ] AlgebraicClosure (FractionRing (WittVector p (ResGeo.PFC p))),
        τ (x : F) :=
        (Fintype.prod_bijective Φ hbij (fun τ => τ (x : F)) (fun i => ι (σ i x)) hptAux).symm
    _ = _ := hN.symm
    _ = ι ((Algebra.norm ℤ x : ℤ) : WittVector p (ResGeo.PFC p)) := by
        rw [map_intCast, map_intCast]
end Arithmetic
end
end
/- P.M92411 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
namespace HomCompCInverseMulCancelTheory
open APF APF.PPM.WCP MvPolynomial NumberField
theorem evalEq_471 {A S σ' : Type} [CommRing A] [CommRing S] (g : A →+* S) (Δ : A) (u : S)
    (hu : u * g Δ = 1) (e : ℕ) (P : MvPolynomial σ' A) (hP : P.totalDegree ≤ e) (Y : σ' → S) :
    u ^ e * eval₂ g Y (evalNe2 Δ e P) = eval₂ g (fun l => u * Y l) P := by
  unfold evalNe2
  conv_rhs => rw [P.as_sum]
  rw [eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval₂_monomial, eval₂_monomial, map_mul, map_pow]
  have hs : (m.sum fun _ t => t) ≤ e := (le_totalDegree hm).trans hP
  have hprodA : (m.prod fun l t => (u * Y l) ^ t) = u ^ (m.sum fun _ t => t) * m.prod fun l t => Y l ^ t := by
    simp only [mul_pow]
    rw [Finsupp.prod_mul]
    congr 1
    unfold Finsupp.prod Finsupp.sum
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hprodA]
  have he : u ^ e = u ^ (m.sum fun _ t => t) * u ^ (e - m.sum fun _ t => t) := by
    rw [← pow_add, Nat.add_sub_cancel' hs]
  have h1 : u ^ (e - m.sum fun _ t => t) * g Δ ^ (e - m.sum fun _ t => t) = 1 := by
    rw [← mul_pow, hu, one_pow]
  rw [he]
  linear_combination (g (P.coeff m) * u ^ (m.sum fun _ t => t) * m.prod fun l t => Y l ^ t) * h1
theorem evalEqAeval_45 {A S ι : Type} [CommRing A] [CommRing S] {d k : ℕ} (θ : A) (Δ : ℤ)
    (ρ' : Fin d → MvPolynomial (ι × Fin d) ℤ) (P : MvPolynomial ι A)
    (g : A →+* S) (U : ι × Fin d → S) (u : S) (hu : u * (Δ : S) = 1) (hP : P.totalDegree ≤ k)
    (hrel : ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom A) (ρ' b) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (evalNe2 (Δ : A) (k + 1) P)) :
    eval₂ g (fun l => u * ∑ a : Fin d, g (θ ^ (a : ℕ)) * U (l, a)) P =
      u ^ (k + 1) * ∑ b : Fin d, g (θ ^ (b : ℕ)) * aeval U (ρ' b) := by
  have hu' : u * g (Δ : A) = 1 := by rw [map_intCast]; exact hu
  have h := congrArg (eval₂Hom g U) hrel
  have hL : eval₂Hom g U (∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom A) (ρ' b)) =
      ∑ b : Fin d, g (θ ^ (b : ℕ)) * aeval U (ρ' b) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, eval₂Hom_C, coe_eval₂Hom, eval₂_map, aeval_def]
    congr 2
    exact Subsingleton.elim _ _
  have hR : eval₂Hom g U (aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (evalNe2 (Δ : A) (k + 1) P)) =
      eval₂ g (fun l => ∑ a : Fin d, g (θ ^ (a : ℕ)) * U (l, a)) (evalNe2 (Δ : A) (k + 1) P) := by
    rw [aeval_def, hom_eval₂, MvPolynomial.algebraMap_eq, eval₂Hom_comp_C]
    congr 1
    funext l
    simp only [map_sum, map_mul, eval₂Hom_C, eval₂Hom_X']
  rw [hL, hR] at h
  calc eval₂ g (fun l => u * ∑ a : Fin d, g (θ ^ (a : ℕ)) * U (l, a)) P
      = u ^ (k + 1) * eval₂ g (fun l => ∑ a : Fin d, g (θ ^ (a : ℕ)) * U (l, a)) (evalNe2 (Δ : A) (k + 1) P) :=
        (evalEq_471 g (Δ : A) u hu' (k + 1) P (hP.trans (Nat.le_succ k)) _).symm
    _ = u ^ (k + 1) * ∑ b : Fin d, g (θ ^ (b : ℕ)) * aeval U (ρ' b) := by rw [h]
variable {p : ℕ} [Fact p.Prime]
theorem isUnitWittVector_7 (Δ : ℤ) (h : ¬ (p : ℤ) ∣ Δ) : IsUnit (Δ : WittVector p (ResGeo.PFC p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have h0 : (Δ : WittVector p (ResGeo.PFC p)).coeff 0 = (Δ : ResGeo.PFC p) := by
    have := map_intCast (WittVector.constantCoeff (p := p) (R := ResGeo.PFC p)) Δ
    rwa [WittVector.constantCoeff_apply] at this
  rw [h0]
  intro hz
  exact h ((CharP.intCast_eq_zero_iff (ResGeo.PFC p) p Δ).1 hz)
theorem wittVector_104 {K σ' : Type} [CommRing K] (ψ : MvPolynomial σ' K →ₐ[K] MvPolynomial σ' K) :
    (WittVector.map (p := p) ψ.toRingHom).comp (WittVector.map (C : K →+* MvPolynomial σ' K)) =
      WittVector.map C := by
  refine RingHom.ext fun x => WittVector.ext fun m => ?_
  rw [RingHom.comp_apply, WittVector.map_coeff, WittVector.map_coeff]
  have := ψ.commutes (x.coeff m)
  rw [MvPolynomial.algebraMap_eq] at this
  exact this
theorem wittVectorEq_165 {A R ι : Type} [CommRing A] [CommRing R] (n : ℕ) (g : A →+* WittVector p R)
    (φ : WittVector p R →+* WittVector p R) (hφ : φ.comp g = g) (x y : ι → WittVector p R)
    (hxy : ∀ l, WittVector.truncate n (φ (x l)) = WittVector.truncate n (y l)) (P : MvPolynomial ι A) :
    WittVector.truncate n (φ (eval₂ g x P)) = WittVector.truncate n (eval₂ g y P) := by
  rw [hom_eval₂ P g φ x, hφ, hom_eval₂, hom_eval₂]
  congr 1
  funext l
  exact hxy l
theorem wittVectorEq_144 (K : Type) [Field K] (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K)
    (l : ι) (q : Fin d) :
    WittVector.truncate n (WittVector.map (wittVectorAevalEq_2 p K ι d n c).toRingHom (aevalId p (fun _ : ι × Fin d => n) K (l, q))) =
      WittVector.truncate n (∑ a : Fin d, WittVector.map (C : K →+* psIdl K (fun _ : ι × Fin d => n)) (c q a) *
        aevalId p (fun _ : ι × Fin d => n) K (l, a)) :=
by
  have h := wittVecE2 (K := K) (dep := fun _ : ι × Fin d => n)
    (fun q' : ι × Fin d => ∑ a : Fin d, WittVector.map (C : K →+* psIdl K (fun _ : ι × Fin d => n)) (c q'.2 a) *
      aevalId p (fun _ : ι × Fin d => n) K (q'.1, a)) (l, q)
  unfold wittVectorAevalEq_2
  exact h
end HomCompCInverseMulCancelTheory
open APF APF.PPM.WCP MvPolynomial NumberField HomCompCInverseMulCancelTheory in
theorem hunitWittVector : NumFieldPolyCond_13 := by
  intro F _ _ d ι κ n k θ f Δ co ρ' ρ p _ σ _hT integerAux_22 hdegAux hrel i q j hj
  have hunit := isUnitWittVector_7 (p := p) Δ integerAux_22
  have hu : WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (fun _ : ι × Fin d => n))
      (Ring.inverse (Δ : WittVector p (ResGeo.PFC p))) *
      (Δ : WittVector p (psIdl (ResGeo.PFC p) (fun _ : ι × Fin d => n))) = 1 := by
    rw [← map_intCast (WittVector.map (p := p) (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (fun _ : ι × Fin d => n))) Δ,
      ← map_mul, Ring.inverse_mul_cancel _ hunit, map_one]
  have hE := evalEqAeval_45 θ Δ (fun b => ρ' (i, b)) (ρ i)
    ((WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (fun _ : ι × Fin d => n))).comp (σ q))
    (aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p)) _ hu (hdegAux i) (hrel i)
  beta_reduce at hE
  refine DepVec.wittIffCoeff.1 ?_ j hj
  have hR : (∑ b : Fin d, WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (fun _ : ι × Fin d => n))
        (Ring.inverse (Δ : WittVector p (ResGeo.PFC p)) ^ (k + 1) * σ q (θ ^ (b : ℕ))) *
        aeval (aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p)) (ρ' (i, b))) =
      WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (fun _ : ι × Fin d => n))
        (Ring.inverse (Δ : WittVector p (ResGeo.PFC p))) ^ (k + 1) *
        ∑ b : Fin d, ((WittVector.map (C : ResGeo.PFC p →+* psIdl (ResGeo.PFC p) (fun _ : ι × Fin d => n))).comp
          (σ q)) (θ ^ (b : ℕ)) * aeval (aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p)) (ρ' (i, b)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, map_pow, RingHom.comp_apply, mul_assoc]
  rw [hR, ← hE]
  refine wittVectorEq_165 n _ _ ?_ _ _ (fun l => ?_) (ρ i)
  · rw [← RingHom.comp_assoc, wittVector_104]
  · rw [wittVectorEq_144]
    refine congrArg (WittVector.truncate (p := p) n) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, RingHom.comp_apply, mul_assoc]
end Arithmetic
end
end
/- P.M96583 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial
namespace SupportSumMonomCoeffMemRestrictTheory
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
theorem evalId5L {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z z' : Pt p ι S)
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) :
    ev K (fun _ : ι => n) z = ev K (fun _ : ι => n) z' := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [ev, aeval_X]
  exact h v.1.1 v.1.2 v.2
theorem wittVectorEq_46 {ι S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S'] (n : ℕ)
    (ψ : S →ₐ[K] S') (z : Pt p ι S) :
    ψ.comp (ev K (fun _ : ι => n) z) = ev K (fun _ : ι => n) (fun l => WittVector.map ψ.toRingHom (z l)) := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [ev, AlgHom.comp_apply, aeval_X, WittVector.map_coeff]
  rfl
theorem submodDepMembership_17 (lKCond : PrimeWittVectorCond_23) (κ : Type) (d n k : ℕ) (e : Fin d → Fin d → WittVector p K)
    {P : psIdl K (fun _ : κ × Fin d => n)}
    (hP : P ∈ smDep3 p (fun _ : κ × Fin d => n) K 1 1 ⊓ smDep p (fun _ : κ × Fin d => n) K 1 k) :
    wittVectorAevalEq_2 p K κ d n e P ∈ smDep3 p (fun _ : κ × Fin d => n) K 1 1 ⊓ smDep p (fun _ : κ × Fin d => n) K 1 k := by
  rw [Submodule.mem_inf] at hP
  obtain ⟨h1, h2⟩ := hP
  rw [smDep3, mem_restrictSupport_iff] at h1
  rw [smDep, mem_restrictSupport_iff] at h2
  rw [← P.support_sum_monomial_coeff, map_sum]
  refine Submodule.sum_mem _ (fun a ha => ?_)
  have hm : monomial a (P.coeff a) = P.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hd : wittVectorAevalEq_2 p K κ d n e (monomial a 1) ∈
      smDep2 p (fun _ : κ × Fin d => n) K 1 (idlEqP p (1 : κ × Fin d → ℝ) a) :=
    lKCond p K κ d n e (fun _ => 1) a
  rw [smDep2, mem_restrictSupport_iff] at hd
  have ha1Aux : 1 ≤ idlEqP p (1 : κ × Fin d → ℝ) a := h1 ha
  have ha2Aux : idlEqP p (1 : κ × Fin d → ℝ) a ≤ k := h2 ha
  rw [Submodule.mem_inf, smDep3, smDep, mem_restrictSupport_iff, mem_restrictSupport_iff]
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · have hb' : idlEqP p (1 : κ × Fin d → ℝ) b = idlEqP p (1 : κ × Fin d → ℝ) a := hd hb
    show 1 ≤ idlEqP p (1 : κ × Fin d → ℝ) b
    rw [hb']
    exact ha1Aux
  · have hb' : idlEqP p (1 : κ × Fin d → ℝ) b = idlEqP p (1 : κ × Fin d → ℝ) a := hd hb
    show idlEqP p (1 : κ × Fin d → ℝ) b ≤ k
    rw [hb']
    exact ha2Aux
end SupportSumMonomCoeffMemRestrictTheory
open SupportSumMonomCoeffMemRestrictTheory in
theorem algHomToLinearMapApply (lKCond : PrimeWittVectorCond_23) (hVolumeBound : PrimeWittVectorCond_25) : PrimeWittVectorCond_33 := by
  intro p _ K _ ν κ d n k ψ e r r' h
  rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
  refine ⟨wittVectorAevalEq_2 p K κ d n e P, SupportSumMonomCoeffMemRestrictTheory.submodDepMembership_17 lKCond κ d n k e hP, ?_⟩
  have h1 := hVolumeBound p K κ d n e (psIdl K (fun _ : ν => n)) r'
  have h2 := SupportSumMonomCoeffMemRestrictTheory.wittVectorEq_46 (K := K) n ψ r
  simp only [AlgHom.toLinearMap_apply]
  calc ev K (fun _ : κ × Fin d => n) r' (wittVectorAevalEq_2 p K κ d n e P)
      = ((ev K (fun _ : κ × Fin d => n) r').comp (wittVectorAevalEq_2 p K κ d n e)) P := rfl
    _ = ev K (fun _ : κ × Fin d => n) (fun l => WittVector.map ψ.toRingHom (r l)) P := by
        rw [h1]
        congr 1
        apply SupportSumMonomCoeffMemRestrictTheory.evalId5L
        intro l j hj
        rw [MvPolynomial.algebraMap_eq]
        exact (h l.1 l.2 j hj).symm
    _ = (ψ.comp (ev K (fun _ : κ × Fin d => n) r)) P := by rw [h2]
    _ = ψ (ev K (fun _ : κ × Fin d => n) r P) := rfl
end Arithmetic
end
end
/- P.M62478 -/
section
noncomputable section
namespace Arithmetic
theorem blockSizeAux :
    BlockSizeCardCond blockSize :=
  blockSizeAux_8 (logDiscrZeroLeOne) (finrankEqSum) (isIntegralRingOfIntegers) (mvPolyDistinct_2) (logDiscrMax) (finrankFinrankPos_28) (mvPolyEqAeval_13) (monicInjective) (haveICharP_8) (pairEq_10) (inlInr_74) (aevalMonomMapOne) (mvPolyAlgHomExt) (aevalEqCoeff) (keyNull_2) (submodMemInf_2) (algHomToLinearMapApply aevalMonomMapOne mvPolyAlgHomExt) (hunitWittVector) (charZeroWittVector)
end Arithmetic
end
end
