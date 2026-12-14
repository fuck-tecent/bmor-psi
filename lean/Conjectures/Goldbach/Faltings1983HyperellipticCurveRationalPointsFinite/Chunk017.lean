import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk016

-- RothWitness.Roth.Wronskian.NeZero
section
open MvPolynomial
namespace Faltings
section Monoid
variable {M : Type*} [Monoid M] {l : ℕ}
private lemma prod_ofFn_eq_noncommProd (f : Fin l → M)
    (hc : (↑(Finset.univ : Finset (Fin l)) : Set (Fin l)).Pairwise (Function.onFun Commute f)) :
    (List.ofFn f).prod = Finset.univ.noncommProd f hc := by
  rw [Finset.noncommProd]
  simp only [Fin.univ_val_map, Multiset.noncommProd_coe]
private lemma mul_prod_ofFn_pow (A : Fin l → M) (hA : ∀ i j, Commute (A i) (A j))
    (n : Fin l → ℕ) (k : Fin l) :
    A k * (List.ofFn fun i => A i ^ n i).prod =
      (List.ofFn fun i => A i ^ (n + Pi.single k 1 : Fin l → ℕ) i).prod := by
  have hc : ∀ m : Fin l → ℕ, (↑(Finset.univ : Finset (Fin l)) : Set (Fin l)).Pairwise
      (Function.onFun Commute fun i => A i ^ m i) :=
    fun m i _ j _ _ => (hA i j).pow_pow _ _
  rw [prod_ofFn_eq_noncommProd _ (hc n), prod_ofFn_eq_noncommProd _ (hc _),
    ← Finset.mul_noncommProd_erase _ (Finset.mem_univ k) _ (hc n),
    ← Finset.mul_noncommProd_erase _ (Finset.mem_univ k) _ (hc _), ← mul_assoc]
  congr 1
  · simp [pow_succ']
  · refine Finset.noncommProd_congr rfl (fun i hi => ?_) _
    have : i ≠ k := Finset.ne_of_mem_erase hi
    simp [Pi.single_apply, this]
end Monoid
section Poly
variable {K : Type*} [Field K] {l : ℕ}
private lemma commute_pderiv (i j : Fin l) :
    Commute (pderiv i : Derivation K (MvPolynomial (Fin l) K) _).toLinearMap
      (pderiv j).toLinearMap := by
  refine LinearMap.ext fun p => ?_
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    change pderiv i (pderiv j (monomial u a)) = pderiv j (pderiv i (monomial u a))
    rw [pderiv_monomial, pderiv_monomial, pderiv_monomial, pderiv_monomial]
    by_cases h : i = j
    · subst h; rfl
    · have h1 : (u - Finsupp.single j 1 : Fin l →₀ ℕ) i = u i := by
        simp [Finsupp.single_apply, Ne.symm h]
      have h2 : (u - Finsupp.single i 1 : Fin l →₀ ℕ) j = u j := by
        simp [Finsupp.single_apply, h]
      rw [h1, h2, tsub_right_comm]
      congr 1
      ring
  | add p q hp hq => simp only [map_add, hp, hq]
private noncomputable def pd (I : Fin l → ℕ) : Module.End K (MvPolynomial (Fin l) K) :=
  (List.ofFn fun k : Fin l => (pderiv k).toLinearMap ^ I k).prod
private lemma pd_zero : (pd 0 : Module.End K (MvPolynomial (Fin l) K)) = 1 := by
  simp [pd, List.ofFn_const]
private lemma pderiv_comp_pd (I : Fin l → ℕ) (k : Fin l) :
    (pderiv k : Derivation K (MvPolynomial (Fin l) K) _).toLinearMap * pd I =
      pd (I + Pi.single k 1) :=
  mul_prod_ofFn_pow (M := Module.End K (MvPolynomial (Fin l) K)) (fun k => (pderiv k).toLinearMap)
    (fun i j => commute_pderiv i j) I k
private noncomputable abbrev kron (D : ℕ) :
    MvPolynomial (Fin l) K →ₐ[K] MvPolynomial (Fin 1) K :=
  aeval fun k => X 0 ^ (D ^ (k : ℕ))
private lemma pderiv_kron (D : ℕ) (g : MvPolynomial (Fin l) K) :
    pderiv 0 (kron D g) =
      ∑ k : Fin l,
        pderiv 0 (X 0 ^ (D ^ (k : ℕ)) : MvPolynomial (Fin 1) K) * kron D (pderiv k g) := by
  classical
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, map_add, pderiv_mul, hp, pderiv_X, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    · rw [Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_apply, Ne.symm hk]) (by simp),
        Pi.single_eq_same, map_one, mul_one, kron, aeval_X]
      ring
end Poly
section Span
variable {K : Type*} [Field K] [CharZero K] {l : ℕ}
private lemma hasseDeriv_eq_smul_pd (I : Fin l → ℕ) :
    (MvPolynomial.hasseDeriv (Finsupp.equivFunOnFinite.symm I) :
      Module.End K (MvPolynomial (Fin l) K)) = (∏ k, ((I k).factorial : K))⁻¹ • pd I := by
  rw [MvPolynomial.hasseDeriv_eq_inv_prod_factorial_smul]
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
  rfl
private lemma prod_factorial_ne_zero (I : Fin l → ℕ) : (∏ k, ((I k).factorial : K)) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun k _ => by exact_mod_cast Nat.factorial_ne_zero _
private noncomputable def opSpan (D ν : ℕ) :
    Submodule (MvPolynomial (Fin 1) K) (MvPolynomial (Fin l) K →ₗ[K] MvPolynomial (Fin 1) K) :=
  Submodule.span _ ((fun I : Fin l → ℕ => (kron D).toLinearMap ∘ₗ
    MvPolynomial.hasseDeriv (Finsupp.equivFunOnFinite.symm I)) '' {I | ∑ k, I k ≤ ν})
private lemma opSpan_mono (D : ℕ) {ν ν' : ℕ} (h : ν ≤ ν') :
    (opSpan D ν : Submodule _ (MvPolynomial (Fin l) K →ₗ[K] MvPolynomial (Fin 1) K)) ≤
      opSpan D ν' :=
  Submodule.span_mono (Set.image_mono fun _ hI => le_trans hI h)
private lemma kron_comp_pd_mem (D : ℕ) {ν : ℕ} (J : Fin l → ℕ) (hJ : ∑ k, J k ≤ ν) :
    (kron D).toLinearMap ∘ₗ (pd J : Module.End K (MvPolynomial (Fin l) K)) ∈ opSpan D ν := by
  have : (kron D).toLinearMap ∘ₗ (pd J : Module.End K (MvPolynomial (Fin l) K)) =
      (C (∏ k, ((J k).factorial : K)) : MvPolynomial (Fin 1) K) •
        ((kron D).toLinearMap ∘ₗ MvPolynomial.hasseDeriv (Finsupp.equivFunOnFinite.symm J)) := by
    refine LinearMap.ext fun f => ?_
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, hasseDeriv_eq_smul_pd,
      AlgHom.toLinearMap_apply, map_smul]
    rw [smul_eq_C_mul (kron D _), smul_eq_mul, ← mul_assoc, ← C_mul,
      mul_inv_cancel₀ (prod_factorial_ne_zero (K := K) J), C_1, one_mul]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨J, hJ, rfl⟩)
private lemma pderiv_comp_mem (D : ℕ) {ν : ℕ}
    {L : MvPolynomial (Fin l) K →ₗ[K] MvPolynomial (Fin 1) K} (hL : L ∈ opSpan D ν) :
    (pderiv 0 : Derivation K (MvPolynomial (Fin 1) K) _).toLinearMap ∘ₗ L ∈ opSpan D (ν + 1) := by
  induction hL using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    have : (pderiv 0 : Derivation K (MvPolynomial (Fin 1) K) _).toLinearMap ∘ₗ
        ((kron D).toLinearMap ∘ₗ MvPolynomial.hasseDeriv (Finsupp.equivFunOnFinite.symm I)) =
        ∑ k : Fin l, (C (∏ k, ((I k).factorial : K))⁻¹ *
          pderiv 0 (X 0 ^ (D ^ (k : ℕ)) : MvPolynomial (Fin 1) K)) •
          ((kron D).toLinearMap ∘ₗ (pd (I + Pi.single k 1) :
            Module.End K (MvPolynomial (Fin l) K))) := by
      refine LinearMap.ext fun f => ?_
      simp only [LinearMap.comp_apply, hasseDeriv_eq_smul_pd, LinearMap.smul_apply,
        AlgHom.toLinearMap_apply, map_smul, Derivation.coeFn_coe, pderiv_kron, Finset.smul_sum,
        LinearMap.sum_apply, ← pderiv_comp_pd, mul_apply_eq_comp]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_eq_C_mul, smul_eq_mul, mul_assoc]
    rw [this]
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (kron_comp_pd_mem D _ ?_)
    simp only [Set.mem_setOf_eq] at hI
    simpa [Finset.sum_add_distrib] using hI
  | zero => simp
  | add x y _ _ hx hy => rw [LinearMap.comp_add]; exact add_mem hx hy
  | smul a x hx' hx =>
    have : (pderiv 0 : Derivation K (MvPolynomial (Fin 1) K) _).toLinearMap ∘ₗ (a • x) =
        pderiv 0 a • x +
          a • ((pderiv 0 : Derivation K (MvPolynomial (Fin 1) K) _).toLinearMap ∘ₗ x) := by
      refine LinearMap.ext fun f => ?_
      simp [pderiv_mul]
      ring
    rw [this]
    exact add_mem (Submodule.smul_mem _ _ (opSpan_mono D (Nat.le_succ ν) hx'))
      (Submodule.smul_mem _ _ hx)
private lemma pderiv_pow_comp_kron_mem (D ν : ℕ) :
    ((pderiv 0 : Derivation K (MvPolynomial (Fin 1) K) _).toLinearMap ^ ν) ∘ₗ
      (kron D : MvPolynomial (Fin l) K →ₐ[K] _).toLinearMap ∈ opSpan D ν := by
  induction ν with
  | zero =>
    have := kron_comp_pd_mem (K := K) (l := l) D (ν := 0) 0 (by simp)
    rw [pd_zero, Module.End.one_eq_id, LinearMap.comp_id] at this
    rwa [pow_zero, Module.End.one_eq_id, LinearMap.id_comp]
  | succ ν ih =>
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_assoc]
    exact pderiv_comp_mem D ih
private lemma kron_generalizedWronskian {s : ℕ} (D : ℕ) (I : Fin (s + 1) → Fin l → ℕ)
    (φ : Fin (s + 1) → MvPolynomial (Fin l) K) :
    kron D (generalizedWronskian I φ) =
      (Matrix.of fun ν j =>
        ((kron D).toLinearMap ∘ₗ
          MvPolynomial.hasseDeriv (Finsupp.equivFunOnFinite.symm (I ν))) (φ j)).det := by
  rw [generalizedWronskian, AlgHom.map_det]
  simp only [hasseDeriv_eq_smul_pd]
  rfl
private lemma det_eq_zero_of_mem_opSpan {s : ℕ} (D : ℕ)
    (φ : Fin (s + 1) → MvPolynomial (Fin l) K)
    (hW : ∀ I : Fin (s + 1) → Fin l → ℕ, (∀ μ, ∑ k, I μ k ≤ (μ : ℕ)) →
      generalizedWronskian I φ = 0)
    (L : Fin (s + 1) → (MvPolynomial (Fin l) K →ₗ[K] MvPolynomial (Fin 1) K))
    (hL : ∀ ν : Fin (s + 1), L ν ∈ opSpan D (ν : ℕ)) :
    (Matrix.of fun ν j => L ν (φ j)).det = 0 := by
  classical
  choose n c g hg using fun ν => Submodule.mem_span_set'.1 (hL ν)
  choose J hJ hJg using fun ν i => (g ν i).2
  have hrow : (Matrix.of fun ν j => L ν (φ j)) =
      fun ν : Fin (s + 1) =>
        ∑ i, c ν i • fun j =>
          ((kron D).toLinearMap ∘ₗ
            MvPolynomial.hasseDeriv (Finsupp.equivFunOnFinite.symm (J ν i))) (φ j) := by
    funext ν j
    rw [Matrix.of_apply, ← hg ν]
    simp [← hJg, Finset.sum_apply, LinearMap.sum_apply]
  rw [hrow]
  change (Matrix.detRowAlternating : (Fin (s + 1) → MvPolynomial (Fin 1) K)
    [⋀^Fin (s + 1)]→ₗ[MvPolynomial (Fin 1) K] _).toMultilinearMap _ = 0
  rw [MultilinearMap.map_sum]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [MultilinearMap.map_smul_univ]
  have : (Matrix.detRowAlternating : (Fin (s + 1) → MvPolynomial (Fin 1) K)
      [⋀^Fin (s + 1)]→ₗ[MvPolynomial (Fin 1) K] _).toMultilinearMap
      (fun (ν : Fin (s + 1)) j =>
        ((kron D).toLinearMap ∘ₗ
          MvPolynomial.hasseDeriv (Finsupp.equivFunOnFinite.symm (J ν (r ν)))) (φ j)) = 0 := by
    change (Matrix.of fun (ν : Fin (s + 1)) j =>
      ((kron D).toLinearMap ∘ₗ
        MvPolynomial.hasseDeriv (Finsupp.equivFunOnFinite.symm (J ν (r ν)))) (φ j)).det = 0
    rw [← kron_generalizedWronskian, hW _ fun μ => hJ μ (r μ), map_zero]
  rw [this, smul_zero]
private lemma generalizedWronskian_kron_eq_zero {s : ℕ} (D : ℕ)
    (φ : Fin (s + 1) → MvPolynomial (Fin l) K)
    (hW : ∀ I : Fin (s + 1) → Fin l → ℕ, (∀ μ, ∑ k, I μ k ≤ (μ : ℕ)) →
      generalizedWronskian I φ = 0) :
    generalizedWronskian (fun ν _ => (ν : ℕ)) (fun j => kron D (φ j)) = 0 := by
  rw [← det_eq_zero_of_mem_opSpan D φ hW
    (fun ν => (((ν : ℕ).factorial : K))⁻¹ •
      (((pderiv 0 : Derivation K (MvPolynomial (Fin 1) K) _).toLinearMap ^ (ν : ℕ)) ∘ₗ
        (kron D).toLinearMap))
    (fun ν => Submodule.smul_of_tower_mem _ _ (pderiv_pow_comp_kron_mem _ _)),
    generalizedWronskian]
  congr 1
  ext1 ν j
  simp [List.ofFn_succ]
end Span
section Kronecker
variable {K : Type*} [Field K] {l : ℕ}
private lemma eq_of_sum_mul_pow_eq {D : ℕ} :
    ∀ {l : ℕ} (a b : Fin l → ℕ), (∀ i, a i < D) → (∀ i, b i < D) →
      ∑ i, a i * D ^ (i : ℕ) = ∑ i, b i * D ^ (i : ℕ) → a = b
  | 0, a, b, _, _, _ => funext fun i => i.elim0
  | l + 1, a, b, ha, hb, h => by
    simp only [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ,
      ← mul_assoc, ← Finset.sum_mul] at h
    have h0 : a 0 = b 0 := by
      have := congrArg (· % D) h
      simpa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (ha 0), Nat.mod_eq_of_lt (hb 0)]
        using this
    rw [h0, Nat.add_left_cancel_iff] at h
    have ht := eq_of_sum_mul_pow_eq (fun i => a i.succ) (fun i => b i.succ) (fun i => ha _)
      (fun i => hb _) (Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt (ha 0)) h)
    funext i
    refine Fin.cases h0 (fun i => ?_) i
    exact congrFun ht i
private lemma kron_monomial (D : ℕ) (u : Fin l →₀ ℕ) (a : K) :
    kron D (monomial u a) = monomial (Finsupp.single 0 (∑ i, u i * D ^ (i : ℕ))) a := by
  rw [kron, aeval_monomial, algebraMap_eq, Finsupp.prod]
  simp only [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, X_pow_eq_monomial, C_mul_monomial, mul_one]
  congr 2
  rw [Finset.sum_subset u.support.subset_univ fun i _ hi => by
    simp [Finsupp.notMem_support_iff.1 hi]]
  exact congrArg (Finsupp.single 0) (Finset.sum_congr rfl fun i _ => Nat.mul_comm _ _)
private lemma coeff_kron (m : ℕ) {p : MvPolynomial (Fin l) K}
    (hp : p ∈ restrictDegree (Fin l) K m)
    (n : Fin l →₀ ℕ) (hn : ∀ i, n i ≤ m) :
    (kron (m + 1) p).coeff (Finsupp.single 0 (∑ i, n i * (m + 1) ^ (i : ℕ))) = p.coeff n := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  simp only [kron_monomial, coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single n]
  · simp
  · intro u hu hne
    rw [ite_eq_right]
    intro heq
    apply hne
    have hu' := (mem_restrictDegree _ p m).1 hp u hu
    exact DFunLike.coe_injective (eq_of_sum_mul_pow_eq (D := m + 1) _ _
      (fun i => Nat.lt_succ_of_le (hu' i)) (fun i => Nat.lt_succ_of_le (hn i))
      (Finsupp.single_injective _ heq))
  · intro hn'
    simp [notMem_support_iff.1 hn']
private lemma eq_zero_of_kron_eq_zero (m : ℕ) {p : MvPolynomial (Fin l) K}
    (hp : p ∈ restrictDegree (Fin l) K m) (h : kron (m + 1) p = 0) : p = 0 := by
  ext n
  by_cases hn : ∀ i, n i ≤ m
  · rw [← coeff_kron m hp n hn, h, AddMonoidAlgebra.coeff_zero, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply, Finsupp.zero_apply]
  · rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_contra hne
    exact hn ((mem_restrictDegree _ p m).1 hp n (mem_support_iff.2 hne))
private lemma exists_linearIndependent_kron {ι : Type*} [Fintype ι]
    {φ : ι → MvPolynomial (Fin l) K} (hφ : LinearIndependent K φ) :
    ∃ D, LinearIndependent K fun j => kron D (φ j) := by
  set m := Finset.univ.sup fun j => (φ j).totalDegree
  have hmem : ∀ j, φ j ∈ restrictDegree (Fin l) K m := fun j =>
    (mem_restrictDegree _ _ _).2 fun u hu i =>
      ((Finsupp.le_degree i u).trans (le_totalDegree hu)).trans
        (Finset.le_sup (f := fun j => (φ j).totalDegree) (Finset.mem_univ j))
  refine ⟨m + 1, hφ.map (f := (kron (m + 1)).toLinearMap)
    (Submodule.disjoint_def.2 fun x hx hker => ?_)⟩
  exact eq_zero_of_kron_eq_zero m (Submodule.span_le.2 (Set.range_subset_iff.2 hmem) hx) hker
end Kronecker
theorem exists_generalizedWronskian_ne_zero {K : Type*} [Field K] [CharZero K]
    {l s : ℕ} {φ : Fin (s + 1) → MvPolynomial (Fin l) K} (hφ : LinearIndependent K φ) :
    ∃ I : Fin (s + 1) → Fin l → ℕ, (∀ μ, ∑ k, I μ k ≤ (μ : ℕ)) ∧
      generalizedWronskian I φ ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨D, hD⟩ := exists_linearIndependent_kron hφ
  exact (generalizedWronskian_ne_zero_iff_linearIndependent _).2 hD
    (generalizedWronskian_kron_eq_zero D φ hcon)
end Faltings
end

-- RothWitness.Roth.Index.Basic
section
namespace Faltings.MvPolynomial
open scoped ENNReal in
noncomputable def index {K : Type*} [Field K] [CharZero K] {m : ℕ} (r : Fin m → ℕ+)
    (ς₀ : Fin m → K) (Q : MvPolynomial (Fin m) K) : ℝ≥0∞ :=
  ⨅ (I : Fin m →₀ ℕ)
    (_ : MvPolynomial.eval ς₀
        ((∏ μ, ((I μ).factorial : K))⁻¹ •
          (List.ofFn fun μ : Fin m =>
            ((MvPolynomial.pderiv μ : Derivation K (MvPolynomial (Fin m) K)
              (MvPolynomial (Fin m) K)) : MvPolynomial (Fin m) K →ₗ[K] MvPolynomial (Fin m) K)
              ^ I μ).prod Q) ≠ 0),
    ∑ μ, ((I μ : ℝ≥0∞) / (r μ : ℝ≥0∞))
end Faltings.MvPolynomial
end

-- RothWitness.Polynomial.Taylor
section
open MvPolynomial Nat
namespace Faltings.MvPolynomial
section
variable {K : Type*} [Field K] {m : ℕ}
private lemma coeff_zero_iteratedPDeriv (I : Fin m →₀ ℕ) (P : MvPolynomial (Fin m) K) :
    ((List.ofFn fun μ => (pderiv μ).toLinearMap ^ (I μ) :
      List (Module.End K (MvPolynomial (Fin m) K))).prod P).coeff 0 =
      P.coeff I * ∏ μ, ((I μ)! : K) := by
  simpa [Nat.descFactorial_self, Finsupp.univ_sum_single] using
    coeff_ofFn_prod id Function.injective_id ⇑I P 0
private lemma pderiv_aeval_C_add_X (x : Fin m → K) (μ : Fin m) (Q : MvPolynomial (Fin m) K) :
    pderiv μ (aeval (fun ν => C (x ν) + X ν) Q) = aeval (fun ν => C (x ν) + X ν) (pderiv μ Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p ν hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, map_add]
    by_cases h : ν = μ
    · subst h; simp
    · simp [pderiv_X_of_ne h]
private lemma iteratedPDeriv_aeval_C_add_X (x : Fin m → K) (I : Fin m →₀ ℕ)
    (Q : MvPolynomial (Fin m) K) :
    (List.ofFn fun μ => (pderiv μ).toLinearMap ^ (I μ) :
      List (Module.End K (MvPolynomial (Fin m) K))).prod (aeval (fun ν => C (x ν) + X ν) Q) =
      aeval (fun ν => C (x ν) + X ν) ((List.ofFn fun μ => (pderiv μ).toLinearMap ^ (I μ) :
        List (Module.End K (MvPolynomial (Fin m) K))).prod Q) := by
  have : Commute (List.ofFn fun μ => (pderiv μ).toLinearMap ^ (I μ) :
      List (Module.End K (MvPolynomial (Fin m) K))).prod
      (aeval (fun ν => C (x ν) + X ν)).toLinearMap :=
    Commute.list_prod_left _ _ fun _ ha => by
      obtain ⟨μ, rfl⟩ := List.mem_ofFn.mp ha
      exact .pow_left (LinearMap.ext (pderiv_aeval_C_add_X x μ)) _
  exact LinearMap.congr_fun this.eq Q
private lemma eval_zero_aeval_C_add_X (x : Fin m → K) (R : MvPolynomial (Fin m) K) :
    eval 0 (aeval (fun ν => C (x ν) + X ν) R) = eval x R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p ν hp =>
    simp only [map_mul, map_add, hp, aeval_X, eval_C, eval_X, Pi.zero_apply, add_zero]
end
theorem coeff_aeval_C_add_X {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (Q : MvPolynomial (Fin m) K) (x : Fin m → K) (I : Fin m →₀ ℕ) :
    (aeval (fun μ => C (x μ) + X μ) Q).coeff I =
      (∏ μ, ((I μ)! : K))⁻¹ *
        eval x ((List.ofFn fun μ => (pderiv μ).toLinearMap ^ (I μ) : List (Module.End K _)).prod
          Q) := by
  rw [← eval_zero_aeval_C_add_X, ← iteratedPDeriv_aeval_C_add_X, eval_zero, constantCoeff_eq,
    coeff_zero_iteratedPDeriv, mul_left_comm,
    inv_mul_cancel₀ (by simp [Finset.prod_ne_zero_iff, Nat.factorial_ne_zero]), mul_one]
end Faltings.MvPolynomial
end

-- RothWitness.Roth.Index.Mul
section
namespace Faltings.MvPolynomial
open scoped ENNReal
private lemma index_eq_iInf_coeff {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (r : Fin m → ℕ+) (ς₀ : Fin m → K) (Q : MvPolynomial (Fin m) K) :
    index r ς₀ Q = ⨅ (I : Fin m →₀ ℕ)
      (_ : (MvPolynomial.aeval
        (fun μ => MvPolynomial.C (ς₀ μ) + MvPolynomial.X μ) Q).coeff I ≠ 0),
      ∑ μ, ((I μ : ℝ≥0∞) / (r μ : ℝ≥0∞)) := by
  unfold index
  congr! 3 with I
  rw [coeff_aeval_C_add_X, MvPolynomial.smul_eval]
private lemma sum_div_eq_weight_div {m : ℕ} (r : Fin m → ℕ+) (I : Fin m →₀ ℕ) :
    ∑ μ, ((I μ : ℝ≥0∞) / (r μ : ℝ≥0∞)) =
      ((Finsupp.weight (fun μ => (∏ ν, (r ν : ℕ)) / r μ) I : ℕ) : ℝ≥0∞) /
        ((∏ ν, (r ν : ℕ) : ℕ) : ℝ≥0∞) := by
  set L : ℕ := ∏ ν, (r ν : ℕ)
  have hL : L ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ν _ => (r ν).ne_zero
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Nat.cast_sum,
    div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hdvd : (r μ : ℕ) ∣ L := Finset.dvd_prod_of_mem _ (Finset.mem_univ μ)
  have hw : ((r μ : ℕ) : ℝ≥0∞) * ((L / r μ : ℕ) : ℝ≥0∞) = (L : ℝ≥0∞) := by
    exact_mod_cast Nat.mul_div_cancel' hdvd
  have hw0 : L / r μ ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hL) hdvd) (r μ).pos).ne'
  rw [← hw, smul_eq_mul, Nat.cast_mul, ← div_eq_mul_inv,
    ENNReal.mul_div_mul_right _ _ (by exact_mod_cast hw0) (ENNReal.natCast_ne_top _)]
private lemma index_eq_weightedOrder {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (r : Fin m → ℕ+) (ς₀ : Fin m → K) (Q : MvPolynomial (Fin m) K) :
    index r ς₀ Q = ((MvPowerSeries.weightedOrder (fun μ => (∏ ν, (r ν : ℕ)) / r μ)
      ((MvPolynomial.aeval (fun μ => MvPolynomial.C (ς₀ μ) + MvPolynomial.X μ) Q :
        MvPolynomial (Fin m) K) : MvPowerSeries (Fin m) K) : ℕ∞) : ℝ≥0∞) /
      ((∏ ν, (r ν : ℕ) : ℕ) : ℝ≥0∞) := by
  set w : Fin m → ℕ := fun μ => (∏ ν, (r ν : ℕ)) / r μ
  set P := MvPolynomial.aeval (fun μ => MvPolynomial.C (ς₀ μ) + MvPolynomial.X μ) Q
  rw [index_eq_iInf_coeff]
  refine le_antisymm ?_ (le_iInf₂ fun I hI => ?_)
  · by_cases htop : MvPowerSeries.weightedOrder w (P : MvPowerSeries (Fin m) K) = ⊤
    · rw [htop, ENat.toENNReal_top, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top _)]
      exact le_top
    · obtain ⟨d, hd, hdw⟩ := MvPowerSeries.exists_coeff_ne_zero_and_weightedOrder w
        (f := (P : MvPowerSeries (Fin m) K)) (ENat.natCast_toNat htop)
      rw [MvPolynomial.coeff_coe] at hd
      refine (iInf₂_le d hd).trans_eq ?_
      rw [sum_div_eq_weight_div, ← hdw]
      rfl
  · rw [sum_div_eq_weight_div]
    exact ENNReal.div_le_div_right (ENat.toENNReal_le.mpr
      (MvPowerSeries.weightedOrder_le w (f := (P : MvPowerSeries (Fin m) K))
        (by rwa [MvPolynomial.coeff_coe]))) _
theorem index_mul {K : Type*} [Field K] [CharZero K] {m : ℕ} (r : Fin m → ℕ+)
    (ς₀ : Fin m → K) (Q₁ Q₂ : MvPolynomial (Fin m) K) :
    index r ς₀ (Q₁ * Q₂) = index r ς₀ Q₁ + index r ς₀ Q₂ := by
  rw [index_eq_weightedOrder, index_eq_weightedOrder, index_eq_weightedOrder, map_mul,
    MvPolynomial.coe_mul, MvPowerSeries.weightedOrder_mul, ENat.toENNReal_add, ENNReal.add_div]
section
variable {K : Type*} [Field K] [CharZero K] {m : ℕ} (r : Fin m → ℕ+) (ς₀ : Fin m → K)
lemma index_zero : index r ς₀ (0 : MvPolynomial (Fin m) K) = ⊤ := by
  simp [index]
lemma index_one : index r ς₀ (1 : MvPolynomial (Fin m) K) = 0 := by
  refine le_antisymm ((iInf₂_le (0 : Fin m →₀ ℕ) ?_).trans_eq (by simp)) bot_le
  simp
lemma index_prod {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin m) K) :
    index r ς₀ (∏ i ∈ s, f i) = ∑ i ∈ s, index r ς₀ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [index_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, index_mul, ih]
lemma index_le_index_intCast_mul (n : ℤ) (Q : MvPolynomial (Fin m) K) :
    index r ς₀ Q ≤ index r ς₀ ((n : MvPolynomial (Fin m) K) * Q) := by
  rw [index_mul]
  exact le_add_self
end
end Faltings.MvPolynomial
end

-- RothWitness.Roth.Index.HasseDeriv
section
open MvPolynomial
namespace Faltings.MvPolynomial
section
variable {K : Type*} [Field K] {m : ℕ}
private noncomputable abbrev pderivₗ (μ : Fin m) : Module.End K (MvPolynomial (Fin m) K) :=
  (pderiv μ : Derivation K (MvPolynomial (Fin m) K) (MvPolynomial (Fin m) K))
private noncomputable abbrev iterPDeriv (I : Fin m →₀ ℕ) : Module.End K (MvPolynomial (Fin m) K) :=
  (List.ofFn fun μ : Fin m => (pderivₗ μ : Module.End K _) ^ I μ).prod
private lemma commute_pderivₗ (μ ν : Fin m) :
    Commute (pderivₗ (K := K) μ) (pderivₗ ν) := by
  refine LinearMap.ext fun p => MvPolynomial.ext _ _ fun n => ?_
  simp only [mul_apply_eq_comp, Derivation.coeFn_coe, coeff_pderiv, Finsupp.add_apply]
  by_cases h : μ = ν
  · subst h; rfl
  · simp [h, Ne.symm h, add_right_comm n]
    ring
private lemma iterPDeriv_mul (I J : Fin m →₀ ℕ) :
    iterPDeriv (K := K) J * iterPDeriv I = iterPDeriv (J + I) := by
  have : IsMulCommutative (Submonoid.closure (Set.range (pderivₗ (K := K) (m := m)))) :=
    Submonoid.isMulCommutative_closure _ <| by
      rintro _ ⟨μ, rfl⟩ _ ⟨ν, rfl⟩ -
      exact commute_pderivₗ μ ν
  let := IsMulCommutative.instCommMonoid
    (M := Submonoid.closure (Set.range (pderivₗ (K := K) (m := m))))
  let a : Fin m → Submonoid.closure (Set.range (pderivₗ (K := K) (m := m))) := fun μ =>
    ⟨pderivₗ μ, Submonoid.subset_closure ⟨μ, rfl⟩⟩
  have key (I : Fin m →₀ ℕ) : iterPDeriv I = ((∏ μ, a μ ^ I μ : _) : Module.End K _) := by
    rw [← List.prod_ofFn, Submonoid.coe_list_prod, List.map_ofFn]
    rfl
  rw [key, key, key, ← Submonoid.coe_mul, ← Finset.prod_mul_distrib]
  simp only [Finsupp.add_apply, pow_add]
private lemma smul_iterPDeriv_smul_iterPDeriv (a b : K) (I J : Fin m →₀ ℕ)
    (Q : MvPolynomial (Fin m) K) :
    a • iterPDeriv J (b • iterPDeriv I Q) = (a * b) • iterPDeriv (J + I) Q := by
  rw [LinearMap.map_smul, smul_smul, ← mul_apply_eq_comp, iterPDeriv_mul]
private lemma inv_prod_factorial_ne_zero [CharZero K] (I : Fin m →₀ ℕ) :
    (∏ μ, ((I μ).factorial : K))⁻¹ ≠ 0 :=
  inv_ne_zero <| Finset.prod_ne_zero_iff.mpr fun _ _ => mod_cast Nat.factorial_ne_zero _
end
open scoped ENNReal in
theorem index_le_index_hasseDeriv_add {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (r : Fin m → ℕ+) (ς₀ : Fin m → K) (Q : MvPolynomial (Fin m) K) (I : Fin m →₀ ℕ) :
    index r ς₀ Q ≤
      index r ς₀
          ((∏ μ, ((I μ).factorial : K))⁻¹ •
            (List.ofFn fun μ : Fin m =>
              ((MvPolynomial.pderiv μ : Derivation K (MvPolynomial (Fin m) K)
                (MvPolynomial (Fin m) K)) : MvPolynomial (Fin m) K →ₗ[K] MvPolynomial (Fin m) K)
                ^ I μ).prod Q) +
        ∑ μ, ((I μ : ℝ≥0∞) / (r μ : ℝ≥0∞)) := by
  rw [← tsub_le_iff_right, index, index]
  refine le_iInf₂ fun J hJ => tsub_le_iff_right.mpr <| (iInf₂_le (J + I) ?_).trans_eq ?_
  · rw [smul_iterPDeriv_smul_iterPDeriv, smul_eval] at hJ
    rw [smul_eval]
    exact mul_ne_zero (inv_prod_factorial_ne_zero _) (right_ne_zero_of_mul hJ)
  · simp only [Finsupp.add_apply, Nat.cast_add, ENNReal.add_div, Finset.sum_add_distrib]
end Faltings.MvPolynomial
end

-- RothWitness.Roth.Index.Range
section
open MvPolynomial
namespace Faltings.MvPolynomial
section
variable {K : Type*} [Field K] {m : ℕ}
private lemma aeval_C_add_X_ne_zero (x : Fin m → K) {Q : MvPolynomial (Fin m) K} (hQ : Q ≠ 0) :
    aeval (fun ν => C (x ν) + X ν) Q ≠ 0 := by
  intro h
  have hcomp : (aeval (fun ν => C (-x ν) + X ν)).comp
      (aeval (fun ν => C (x ν) + X ν) : MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin m) K) =
      AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro ν
    simp only [AlgHom.comp_apply, map_add, aeval_C, aeval_X, AlgHom.id_apply,
      algebraMap_eq, ← add_assoc, ← C_add, add_neg_cancel, C_0, zero_add]
  have := congrArg (fun f => f Q) hcomp
  simp only [AlgHom.comp_apply, h, map_zero, AlgHom.id_apply] at this
  exact hQ this.symm
private lemma le_degreeOf_of_pderiv_prod_ne_zero {I : Fin m →₀ ℕ} {Q : MvPolynomial (Fin m) K}
    (hD : (List.ofFn fun μ => (pderiv μ).toLinearMap ^ (I μ) :
      List (Module.End K (MvPolynomial (Fin m) K))).prod Q ≠ 0) (μ : Fin m) :
    I μ ≤ Q.degreeOf μ := by
  obtain ⟨J, hJ⟩ := ne_zero_iff.mp hD
  have h := coeff_ofFn_prod id Function.injective_id I Q J
  simp only [id] at h
  rw [h] at hJ
  have := monomial_le_degreeOf μ (mem_support_iff.mpr (left_ne_zero_of_mul hJ))
  simp only [Finsupp.univ_sum_single, Finsupp.add_apply] at this
  omega
end
open scoped ENNReal in
theorem index_le_of_degreeOf_le {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (r : Fin m → ℕ+) (ς₀ : Fin m → K) {Q : MvPolynomial (Fin m) K} (hQ : Q ≠ 0)
    (hdeg : ∀ μ, Q.degreeOf μ ≤ r μ) :
    index r ς₀ Q ≤ m := by
  obtain ⟨I, hI⟩ := ne_zero_iff.mp (aeval_C_add_X_ne_zero ς₀ hQ)
  rw [coeff_aeval_C_add_X] at hI
  have hle μ : I μ ≤ (r μ : ℕ) :=
    (le_degreeOf_of_pderiv_prod_ne_zero (fun h => by simp [h] at hI) μ).trans (hdeg μ)
  refine (iInf₂_le I (by rwa [smul_eval])).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun μ _ => ENNReal.div_le_of_le_mul ?_).trans (by simp)
  rw [one_mul]
  exact_mod_cast hle μ
end Faltings.MvPolynomial
end

-- RothWitness.Roth.Index.Add
section
namespace Faltings.MvPolynomial
private lemma ne_zero_or_ne_zero_of_add_ne_zero {M : Type*} [AddZeroClass M] {a b : M}
    (h : a + b ≠ 0) : a ≠ 0 ∨ b ≠ 0 := by
  contrapose! h
  simp [h]
theorem le_index_add {K : Type*} [Field K] [CharZero K] {m : ℕ} (r : Fin m → ℕ+)
    (ς₀ : Fin m → K) (Q₁ Q₂ : MvPolynomial (Fin m) K) :
    min (index r ς₀ Q₁) (index r ς₀ Q₂) ≤ index r ς₀ (Q₁ + Q₂) := by
  refine le_iInf₂ fun I hI => ?_
  rw [map_add, smul_add, map_add] at hI
  obtain h | h := ne_zero_or_ne_zero_of_add_ne_zero hI
  · exact min_le_of_left_le (iInf₂_le I h)
  · exact min_le_of_right_le (iInf₂_le I h)
section
variable {K : Type*} [Field K] [CharZero K] {m : ℕ} (r : Fin m → ℕ+) (ς₀ : Fin m → K)
lemma le_index_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin m) K)
    {c : ENNReal} (h : ∀ i ∈ s, c ≤ index r ς₀ (f i)) : c ≤ index r ς₀ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [index_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (le_min (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).trans (le_index_add r ς₀ _ _)
lemma le_index_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPolynomial (Fin m) K)) (c : ι → ENNReal)
    (h : ∀ μ ν, c ν ≤ index r ς₀ (M μ ν)) : ∑ ν, c ν ≤ index r ς₀ M.det := by
  rw [Matrix.det_apply]
  refine le_index_sum r ς₀ _ _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  refine le_trans ?_ (index_le_index_intCast_mul r ς₀ _ _)
  rw [index_prod]
  exact Finset.sum_le_sum fun ν _ => h (σ ν) ν
end
end Faltings.MvPolynomial
end

-- RothWitness.Roth.ElementaryInequality
section
namespace Faltings
private lemma sum_range_sub_div (n : ℕ) (t : ℝ) {r : ℝ} (hr : r ≠ 0) :
    ∑ ν ∈ Finset.range n, (t - (ν : ℝ) / r) = n * (t - (n - 1) / (2 * r)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring
private lemma mul_sub_div_le_sum_range_max (t : ℝ) {r : ℝ} (hr : r ≠ 0) {n m : ℕ}
    (hnm : n ≤ m) :
    (n : ℝ) * (t - (n - 1) / (2 * r)) ≤ ∑ ν ∈ Finset.range m, max (t - (ν : ℝ) / r) 0 := by
  rw [← sum_range_sub_div n t hr]
  exact (Finset.sum_le_sum fun _ _ => le_max_left _ _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hnm)
      fun _ _ _ => le_max_right _ _)
private lemma mul_sq_half_le_mul_sub {K s r t : ℝ} (hK : 0 ≤ K) (hKt : K ≤ t * r)
    (htK : t * r ≤ K + 1) (hKs : K + 1 ≤ s) (hsr : s ≤ r) :
    (s + 1) * (t ^ 2 / 2) ≤ (K + 1) * (t - K / (2 * r)) := by
  have hr : 0 < r := by linarith
  obtain ⟨u, rfl⟩ : ∃ u, t = u / r := ⟨t * r, by field_simp⟩
  rw [div_mul_cancel₀ _ hr.ne'] at hKt htK
  rw [← sub_nonneg, show (K + 1) * (u / r - K / (2 * r)) - (s + 1) * ((u / r) ^ 2 / 2)
      = (r * (K + 1) * (2 * u - K) - (s + 1) * u ^ 2) / (2 * r ^ 2) by field_simp]
  apply div_nonneg _ (by positivity)
  nlinarith [mul_nonneg (sub_nonneg.2 hKt) (sub_nonneg.2 htK)]
theorem mul_min_le_sum_range_max_sub_div {s r : ℕ} (hr : 1 ≤ r) (hsr : s ≤ r) {t : ℝ}
    (ht : 0 ≤ t) :
    ((s : ℝ) + 1) * min (t / 2) (t ^ 2 / 2) ≤
      ∑ ν ∈ Finset.range (s + 1), max (t - (ν : ℝ) / r) 0 := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  by_cases hts : (s : ℝ) ≤ t * r
  ·
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans <|
      le_trans ?_ (mul_sub_div_le_sum_range_max t hr0.ne' le_rfl)
    push_cast
    gcongr
    rw [add_sub_cancel_right, le_sub_comm, sub_half, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  ·
    push Not at hts
    have hK : ⌊t * r⌋₊ < s := Nat.floor_lt (by positivity) |>.2 hts
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans <|
      le_trans ?_ (mul_sub_div_le_sum_range_max t hr0.ne' (by omega : ⌊t * r⌋₊ + 1 ≤ s + 1))
    push_cast
    rw [add_sub_cancel_right]
    exact mul_sq_half_le_mul_sub (by positivity) (Nat.floor_le (by positivity))
      (Nat.lt_floor_add_one _).le (by exact_mod_cast hK) (by exact_mod_cast hsr)
end Faltings
end

-- RothWitness.Roth.SplitLastVariable
section
open MvPolynomial
namespace Faltings
private theorem exists_fin_linearIndependent_comp {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {N : ℕ} (v : Fin (N + 1) → V) (hv : v ≠ 0) :
    ∃ (s : ℕ) (σ : Fin (s + 1) → Fin (N + 1)), s ≤ N ∧ LinearIndependent K (v ∘ σ) ∧
      ∀ e, ∃ c : Fin (s + 1) → K, ∑ j, c j • v (σ j) = v e := by
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K v
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hne : Fintype.card κ ≠ 0 := by
    intro h0
    have : IsEmpty κ := Fintype.card_eq_zero_iff.mp h0
    apply hv
    funext e
    have : v e ∈ Submodule.span K (Set.range (v ∘ a)) := hspan ▸ Submodule.subset_span ⟨e, rfl⟩
    rwa [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at this
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hne
  let f : κ ≃ Fin (s + 1) := (Fintype.equivFin κ).trans (finCongr hs)
  refine ⟨s, a ∘ f.symm, ?_, hli.comp f.symm f.symm.injective, fun e => ?_⟩
  · have := Fintype.card_le_of_injective a ha
    simp only [Fintype.card_fin] at this
    omega
  · have : v e ∈ Submodule.span K (Set.range ((v ∘ a) ∘ f.symm)) := by
      rw [EquivLike.range_comp, hspan]
      exact Submodule.subset_span ⟨e, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun K).mp this
private theorem finSuccEquiv_rename_succ {R : Type*} [CommSemiring R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) : finSuccEquiv R n (rename Fin.succ p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [finSuccEquiv_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, finSuccEquiv_X_succ]
private theorem exists_eq_sum_rename_mul_X_last_pow {R : Type*} [CommSemiring R] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) R) :
    ∃ v : Fin (P.degreeOf (Fin.last n) + 1) → MvPolynomial (Fin n) R,
      (∀ e i, (v e).degreeOf i ≤ P.degreeOf i.castSucc) ∧
      P = ∑ e, rename Fin.castSucc (v e) * X (Fin.last n) ^ (e : ℕ) := by
  have hrot : ∀ i : Fin n, finRotate (n + 1) i.castSucc = i.succ := fun i => by
    simp [Fin.coeSucc_eq_succ]
  set P' := rename (finRotate (n + 1)) P with hP'
  set Q := finSuccEquiv R n P' with hQ
  have hdeg : Q.natDegree = P.degreeOf (Fin.last n) := by
    rw [hQ, natDegree_finSuccEquiv, hP', ← finRotate_last,
      degreeOf_rename_of_injective (finRotate (n + 1)).injective]
  refine ⟨fun e => Q.coeff e, fun e i => ?_, ?_⟩
  · refine (degreeOf_coeff_finSuccEquiv P' i e).trans (le_of_eq ?_)
    rw [hP', ← hrot, degreeOf_rename_of_injective (finRotate (n + 1)).injective]
  · have hP'sum : P' = ∑ e : Fin (P.degreeOf (Fin.last n) + 1),
        rename Fin.succ (Q.coeff e) * X 0 ^ (e : ℕ) := by
      apply (finSuccEquiv R n).injective
      rw [← hQ]
      simp only [map_sum, map_mul, map_pow, finSuccEquiv_rename_succ, finSuccEquiv_X_zero,
        Polynomial.C_mul_X_pow_eq_monomial]
      rw [Fin.sum_univ_eq_sum_range (fun e => Polynomial.monomial e (Q.coeff e))
        (P.degreeOf (Fin.last n) + 1)]
      exact Polynomial.as_sum_range' Q _ (by omega)
    have hP : P = rename (finRotate (n + 1)).symm P' := by
      rw [hP', rename_rename]; simp
    refine hP.trans ?_
    rw [hP'sum, map_sum]
    have h1 : ⇑(finRotate (n + 1)).symm ∘ Fin.succ = Fin.castSucc := by
      funext i
      exact (Equiv.symm_apply_eq _).mpr (hrot i).symm
    have h2 : (finRotate (n + 1)).symm 0 = Fin.last n := by
      rw [Equiv.symm_apply_eq, finRotate_last]
    simp only [map_mul, map_pow, rename_X, rename_rename, h1, h2]
private theorem eq_single_of_sum_smul_eq {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype ι] [DecidableEq ι] {w : ι → V} (hw : LinearIndependent K w) {c : ι → K} {k : ι}
    (hc : ∑ j, c j • w j = w k) (j : ι) : c j = if j = k then 1 else 0 := by
  refine sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hw (fun j => c j - if j = k then 1 else 0)
    ?_ j)
  simp [sub_smul, Finset.sum_sub_distrib, ite_smul, hc]
theorem exists_sum_rename_mul_aeval_eq {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (hn : 1 ≤ n) (r : Fin (n + 1) → ℕ) {P : MvPolynomial (Fin (n + 1)) K} (hP : P ≠ 0)
    (hP_deg : ∀ i, P.degreeOf i ≤ r i) :
    ∃ (s : ℕ) (φ : Fin (s + 1) → MvPolynomial (Fin n) K) (ψ : Fin (s + 1) → Polynomial K),
      s ≤ r (Fin.last n) ∧ LinearIndependent K φ ∧ LinearIndependent K ψ ∧
      (∀ j i, (φ j).degreeOf i ≤ r i.castSucc) ∧
      (∀ j, (ψ j).natDegree ≤ r (Fin.last n)) ∧
      P = ∑ j, rename Fin.castSucc (φ j) * Polynomial.aeval (X (Fin.last n)) (ψ j) := by
  obtain ⟨v, hv_deg, hPv⟩ := exists_eq_sum_rename_mul_X_last_pow P
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hP (hPv.trans (by simp))
  obtain ⟨s, σ, hs, hli, hc⟩ := exists_fin_linearIndependent_comp (K := K) v hv0
  choose a ha using hc
  have hδ : ∀ k j, a (σ k) j = if j = k then 1 else 0 := fun k =>
    eq_single_of_sum_smul_eq hli (ha (σ k))
  refine ⟨s, v ∘ σ, fun j => ∑ e : Fin _, Polynomial.monomial (e : ℕ) (a e j), hs.trans (hP_deg _),
    hli, Fintype.linearIndependent_iff.mpr fun g hg k => ?_,
    fun j i => (hv_deg _ _).trans (hP_deg _), fun j => ?_, ?_⟩
  · simpa [Polynomial.finsetSum_coeff, Finsupp.single_apply, Fin.val_inj, hδ] using
      congrArg (fun q : Polynomial K => q.coeff (σ k : ℕ)) hg
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun e _ =>
      (Polynomial.natDegree_monomial_le _).trans ((Fin.is_le e).trans (hP_deg _))
  · refine hPv.trans ?_
    calc _ = ∑ e, ∑ j, a e j • (rename Fin.castSucc (v (σ j)) * X (Fin.last n) ^ (e : ℕ)) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [← ha e, map_sum, Finset.sum_mul]
          simp
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [map_sum, Polynomial.aeval_monomial, Finset.mul_sum, Algebra.smul_def]
          exact Finset.sum_congr rfl fun e _ => mul_left_comm _ _ _
end Faltings
end

-- RothWitness.Roth.Wronskian.Roth
section
open MvPolynomial
namespace Faltings
noncomputable def rothWronskian {K : Type*} [Field K] [CharZero K] {n s : ℕ}
    (I' : Fin (s + 1) → Fin (n + 1) → ℕ) (P : MvPolynomial (Fin (n + 2)) K) :
    MvPolynomial (Fin (n + 2)) K :=
  Matrix.det <| Matrix.of fun μ ν : Fin (s + 1) =>
    let I : Fin (n + 2) → ℕ := Fin.snoc (I' μ) (ν : ℕ)
    (∏ k, ((I k).factorial : K))⁻¹ •
      (List.ofFn fun k => (pderiv k).toLinearMap ^ I k).prod P
end Faltings
end

-- RothWitness.Roth.Wronskian.Product
section
open MvPolynomial
namespace Faltings
section SeparatedProducts
variable {K : Type*} [Field K] {n : ℕ}
private lemma pderiv_rename_eq_zero {σ τ : Type*} {f : σ → τ} (i : τ) (hi : ∀ x, f x ≠ i)
    (p : MvPolynomial σ K) : pderiv i (rename f p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp, hi j]
private lemma pderiv_castSucc_mul (i : Fin (n + 1)) (φ : MvPolynomial (Fin (n + 1)) K)
    (ψ : MvPolynomial (Fin 1) K) :
    pderiv i.castSucc ((rename (R := K) (Fin.castSucc : Fin (n + 1) → Fin (n + 2))) φ * (rename (R := K) (fun _ : Fin 1 => Fin.last (n + 1))) ψ) = (rename (R := K) (Fin.castSucc : Fin (n + 1) → Fin (n + 2))) (pderiv i φ) * (rename (R := K) (fun _ : Fin 1 => Fin.last (n + 1))) ψ := by
  rw [Derivation.leibniz, pderiv_rename_eq_zero _ (fun _ => (Fin.castSucc_lt_last i).ne'),
    pderiv_rename (Fin.castSucc_injective _)]
  simp [mul_comm]
private lemma pderiv_last_mul (φ : MvPolynomial (Fin (n + 1)) K)
    (ψ : MvPolynomial (Fin 1) K) :
    pderiv (Fin.last (n + 1)) ((rename (R := K) (Fin.castSucc : Fin (n + 1) → Fin (n + 2))) φ * (rename (R := K) (fun _ : Fin 1 => Fin.last (n + 1))) ψ) = (rename (R := K) (Fin.castSucc : Fin (n + 1) → Fin (n + 2))) φ * (rename (R := K) (fun _ : Fin 1 => Fin.last (n + 1))) (pderiv 0 ψ) := by
  rw [Derivation.leibniz, pderiv_rename_eq_zero _ (fun x => (Fin.castSucc_lt_last x).ne),
    pderiv_rename (f := fun _ : Fin 1 => Fin.last (n + 1)) (fun a b _ => Subsingleton.elim a b) 0]
  simp [mul_comm]
private def ActsLeft (e' : Module.End K (MvPolynomial (Fin (n + 2)) K))
    (e : Module.End K (MvPolynomial (Fin (n + 1)) K)) : Prop :=
  ∀ φ ψ, e' ((rename (R := K) (Fin.castSucc : Fin (n + 1) → Fin (n + 2))) φ * (rename (R := K) (fun _ : Fin 1 => Fin.last (n + 1))) ψ) = (rename (R := K) (Fin.castSucc : Fin (n + 1) → Fin (n + 2))) (e φ) * (rename (R := K) (fun _ : Fin 1 => Fin.last (n + 1))) ψ
private lemma ActsLeft.mul {e₁' e₂' e₁ e₂} (h₁ : ActsLeft (K := K) (n := n) e₁' e₁)
    (h₂ : ActsLeft e₂' e₂) : ActsLeft (e₁' * e₂') (e₁ * e₂) := by
  intro φ ψ
  simp only [Module.End.mul_apply, h₂ φ ψ, h₁ _ ψ]
private lemma ActsLeft.one : ActsLeft (K := K) (n := n) 1 1 := fun _ _ => rfl
private lemma ActsLeft.pow {e' e} (h : ActsLeft (K := K) (n := n) e' e) (k : ℕ) :
    ActsLeft (e' ^ k) (e ^ k) := by
  induction k with
  | zero => simpa using ActsLeft.one
  | succ k ih => simpa [pow_succ] using ih.mul h
private lemma ActsLeft.prod_ofFn :
    ∀ {m : ℕ} (f' : Fin m → Module.End K (MvPolynomial (Fin (n + 2)) K))
      (f : Fin m → Module.End K (MvPolynomial (Fin (n + 1)) K)), (∀ i, ActsLeft (f' i) (f i)) →
      ActsLeft (List.ofFn f').prod (List.ofFn f).prod
  | 0, _, _, _ => by simpa using ActsLeft.one
  | m + 1, f', f, h => by
    simp only [List.ofFn_succ, List.prod_cons]
    exact (h 0).mul (ActsLeft.prod_ofFn _ _ fun i => h i.succ)
private lemma pderiv_last_pow_mul (φ : MvPolynomial (Fin (n + 1)) K)
    (ψ : MvPolynomial (Fin 1) K) (k : ℕ) :
    ((pderiv (Fin.last (n + 1))).toLinearMap ^ k) ((rename (R := K) (Fin.castSucc : Fin (n + 1) → Fin (n + 2))) φ * (rename (R := K) (fun _ : Fin 1 => Fin.last (n + 1))) ψ) =
      (rename (R := K) (Fin.castSucc : Fin (n + 1) → Fin (n + 2))) φ * (rename (R := K) (fun _ : Fin 1 => Fin.last (n + 1))) (((pderiv 0).toLinearMap ^ k) ψ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]
    exact pderiv_last_mul _ _
private lemma entry_mul [CharZero K] (I : Fin (n + 1) → ℕ) (ν : ℕ)
    (φ : MvPolynomial (Fin (n + 1)) K) (ψ : MvPolynomial (Fin 1) K) :
    (∏ k, ((Fin.snoc (α := fun _ => ℕ) I ν k).factorial : K))⁻¹ •
      (List.ofFn fun k => (pderiv k).toLinearMap ^ (Fin.snoc (α := fun _ => ℕ) I ν k)).prod
        ((rename (R := K) (Fin.castSucc : Fin (n + 1) → Fin (n + 2))) φ * (rename (R := K) (fun _ : Fin 1 => Fin.last (n + 1))) ψ) =
      (rename (R := K) (Fin.castSucc : Fin (n + 1) → Fin (n + 2))) ((∏ k, ((I k).factorial : K))⁻¹ •
          (List.ofFn fun k : Fin (n + 1) => (pderiv k).toLinearMap ^ I k).prod φ) *
        (rename (R := K) (fun _ : Fin 1 => Fin.last (n + 1))) ((∏ k : Fin 1, (((fun _ => ν) k : ℕ).factorial : K))⁻¹ •
          (List.ofFn fun k : Fin 1 => (pderiv k).toLinearMap ^ (fun _ => ν) k).prod ψ) := by
  rw [List.ofFn_succ_last, List.prod_append]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, List.prod_cons, List.prod_nil, mul_one]
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [Module.End.mul_apply, pderiv_last_pow_mul,
    ActsLeft.prod_ofFn _ _ (fun i => ActsLeft.pow (fun φ ψ => pderiv_castSucc_mul i φ ψ) _)]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Fin.prod_univ_one, map_smul, mul_inv, smul_mul_smul_comm]
end SeparatedProducts
theorem rothWronskian_sum_mul_eq {K : Type*} [Field K] [CharZero K] {n s : ℕ}
    (I' : Fin (s + 1) → Fin (n + 1) → ℕ) (φ : Fin (s + 1) → MvPolynomial (Fin (n + 1)) K)
    (ψ : Fin (s + 1) → MvPolynomial (Fin 1) K) :
    rothWronskian I'
        (∑ j, rename Fin.castSucc (φ j) * rename (fun _ => Fin.last (n + 1)) (ψ j)) =
      rename Fin.castSucc (generalizedWronskian I' φ) *
        rename (fun _ => Fin.last (n + 1))
          (generalizedWronskian (fun ν _ => (ν : ℕ)) ψ) := by
  unfold rothWronskian generalizedWronskian
  rw [AlgHom.map_det, AlgHom.map_det,
    ← Matrix.det_transpose (AlgHom.mapMatrix (rename fun _ : Fin 1 => Fin.last (n + 1)) _),
    ← Matrix.det_mul]
  congr 1
  refine Matrix.ext fun μ ν => ?_
  simp only [Matrix.of_apply, map_sum, Finset.smul_sum, Matrix.mul_apply, Matrix.transpose_apply,
    AlgHom.mapMatrix_apply, Matrix.map_apply]
  exact Finset.sum_congr rfl fun j _ => entry_mul (I' μ) ν (φ j) (ψ j)
end Faltings
end

-- RothWitness.Height.Finsupp
section
namespace Faltings
open Height
variable {K : Type*} [Field K] [AdmissibleAbsValues K] {α : Type*}
lemma one_le_finsuppMulHeight (x : α →₀ K) : 1 ≤ Finsupp.mulHeight x :=
  one_le_mulHeight (fun j : x.support => x j)
lemma mulHeight_finsupp_eq (x : α →₀ K) : mulHeight ⇑x = Finsupp.mulHeight x := by
  by_cases hx : (⇑x) = 0
  · have : (fun i : x.support => x i) = 0 := funext fun i => by simp [hx]
    rw [Finsupp.mulHeight, this, hx, mulHeight_zero, mulHeight_zero]
  have hx' : (fun i : x.support => x i) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact Function.ne_iff.mpr ⟨⟨i, Finsupp.mem_support_iff.mpr hi⟩, hi⟩
  have H (v : AbsoluteValue K ℝ) : ⨆ i, v (x i) = ⨆ i : x.support, v (x i) := by
    have : Nonempty x.support := (Function.ne_iff.mp hx').nonempty
    have : Nonempty α := (Function.ne_iff.mp hx).nonempty
    have hle (i : α) : v (x i) ≤ ⨆ i : x.support, v (x i) := by
      by_cases hi : i ∈ x.support
      · exact le_ciSup (f := fun j : x.support => v (x j)) (Set.finite_range _).bddAbove ⟨i, hi⟩
      · rw [Finsupp.notMem_support_iff.mp hi, map_zero]
        exact Real.iSup_nonneg_of_nonnegHomClass v _
    exact le_antisymm (ciSup_le hle)
      (ciSup_le fun i => le_ciSup (f := fun i => v (x i)) ⟨_, Set.forall_mem_range.2 hle⟩ i.1)
  rw [Finsupp.mulHeight, mulHeight_eq hx, mulHeight_eq hx']
  simp only [H]
lemma zero_le_finsuppLogHeight (x : α →₀ K) : 0 ≤ Finsupp.logHeight x :=
  Real.log_nonneg (mulHeight_finsupp_eq x ▸ one_le_finsuppMulHeight x)
end Faltings
end
