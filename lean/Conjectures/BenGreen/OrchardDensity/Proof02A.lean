import Conjectures.BenGreen.OrchardDensity.Proof01C

noncomputable section
section
namespace OMA.P_Erdos101_erdos_101_R1_H2
namespace H3ElekesSzabo
open MvPolynomial Finset
open scoped Polynomial Polynomial.Bivariate
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p32 (m : Fin 2 →₀ ℕ) : ℕ := m 0 + m 1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p79 (m : Fin 2 →₀ ℕ) :
    p32 m = m.sum (fun _ e => e) := by
  rw [Finsupp.sum_fintype _ (fun (_ : Fin 2) (e : ℕ) => e) (fun _ => rfl),
    Fin.sum_univ_two]
  rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable def p7 {R : Type*} [CommRing R] (a v : R) : R[X] :=
  Polynomial.C a + Polynomial.C v * Polynomial.X
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p72 {R : Type*} [CommRing R] (a v : R) :
    (p7 a v).natDegree ≤ 1 := by
  unfold p7
  exact (Polynomial.natDegree_add_le_of_le (m := 0) (by simp)
    ((Polynomial.natDegree_C_mul_le v Polynomial.X).trans Polynomial.natDegree_X_le)).trans
      (by simp)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p272 {R : Type*} [CommRing R] (a v : R) :
    (p7 a v).coeff 1 = v := by
  simp [p7]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable def p37 {R : Type*} [CommRing R]
    (f : MvPolynomial (Fin 2) R) (a v : Fin 2 → R) : R[X] :=
  MvPolynomial.aeval (fun i => p7 (a i) (v i)) f
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p205 {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (f : MvPolynomial (Fin 2) R) (a v : Fin 2 → R) (t : S) :
    (p37 f a v).eval₂ φ t =
      MvPolynomial.eval₂ φ (fun i => φ (a i) + φ (v i) * t) f := by
  let e : MvPolynomial (Fin 2) R →ₐ[R] R[X] :=
    MvPolynomial.aeval (fun i => p7 (a i) (v i))
  have he : (Polynomial.eval₂RingHom φ t).comp e.toRingHom =
      MvPolynomial.eval₂Hom φ (fun i => φ (a i) + φ (v i) * t) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [e, Polynomial.algebraMap_eq]
    · intro i
      simp [e, p7]
  exact RingHom.congr_fun he f
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p235 {R : Type*} [CommRing R] (a v : Fin 2 → R)
    (m : Fin 2 →₀ ℕ) :
    ((p7 (a 0) (v 0)) ^ m 0 *
      (p7 (a 1) (v 1)) ^ m 1).natDegree ≤ p32 m := by
  apply Polynomial.natDegree_mul_le_of_le
  · simpa using Polynomial.natDegree_pow_le_of_le (m 0) (p72 (a 0) (v 0))
  · simpa using Polynomial.natDegree_pow_le_of_le (m 1) (p72 (a 1) (v 1))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p426 {R : Type*} [CommRing R] (a v : Fin 2 → R)
    (m : Fin 2 →₀ ℕ) :
    ((p7 (a 0) (v 0)) ^ m 0 *
      (p7 (a 1) (v 1)) ^ m 1).coeff (p32 m) =
        v 0 ^ m 0 * v 1 ^ m 1 := by
  have h₀ : ((p7 (a 0) (v 0)) ^ m 0).natDegree ≤ m 0 := by
    simpa using Polynomial.natDegree_pow_le_of_le (m 0) (p72 (a 0) (v 0))
  have h₁ : ((p7 (a 1) (v 1)) ^ m 1).natDegree ≤ m 1 := by
    simpa using Polynomial.natDegree_pow_le_of_le (m 1) (p72 (a 1) (v 1))
  rw [p32, Polynomial.coeff_mul_add_eq_of_natDegree_le h₀ h₁]
  have h (i : Fin 2) : ((p7 (a i) (v i)) ^ m i).coeff (m i) = v i ^ m i := by
    simpa [p272] using
      (Polynomial.coeff_pow_of_natDegree_le (m := m i) (p72 (a i) (v i)))
  rw [h 0, h 1]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p236 {R : Type*} [CommRing R]
    (f : MvPolynomial (Fin 2) R) (a v : Fin 2 → R) :
    (p37 f a v).natDegree ≤ f.totalDegree := by
  unfold p37
  conv_lhs => rw [f.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
    Polynomial.algebraMap_eq]
  exact (Polynomial.natDegree_C_mul_le _ _).trans ((p235 a v m).trans
    (by rw [p79]; exact MvPolynomial.le_totalDegree hm))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p124 {R : Type*} [CommRing R]
    (f : MvPolynomial (Fin 2) R) (a v : Fin 2 → R) :
    (p37 f a v).coeff f.totalDegree =
      ∑ m ∈ f.support.filter (fun m => p32 m = f.totalDegree),
        f.coeff m * (v 0 ^ m 0 * v 1 ^ m 1) := by
  have hsum : p37 f a v = ∑ m ∈ f.support,
      MvPolynomial.aeval (fun i => p7 (a i) (v i)) (monomial m (f.coeff m)) := by
    unfold p37
    conv_lhs => rw [f.as_sum, map_sum]
  rw [hsum, Polynomial.finsetSum_coeff, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  rw [MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
    Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
  by_cases h : p32 m = f.totalDegree
  · rw [if_pos h, ← h, p426]
  · rw [if_neg h]
    have hle : p32 m ≤ f.totalDegree := by
      rw [p79]
      exact MvPolynomial.le_totalDegree hm
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((p235 a v m).trans_lt
      (lt_of_le_of_ne hle h)), mul_zero]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable def p42 {K : Type*} [Field K] (f : MvPolynomial (Fin 2) K) : K[X] :=
  ∑ m ∈ f.support.filter (fun m => p32 m = f.totalDegree),
    Polynomial.monomial (m 0) (f.coeff m * (-1) ^ m 0)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p467 {K : Type*} [Field K]
    {f : MvPolynomial (Fin 2) K} (hn : f ≠ 0) :
    p42 f ≠ 0 := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup f.support
    (MvPolynomial.support_nonempty.mpr hn) (fun d => d.sum (fun _ e => e))
  have hmax' : p32 m = f.totalDegree := by
    rw [p79, MvPolynomial.totalDegree]
    exact hmax.symm
  have hmem : m ∈ f.support.filter (fun j => p32 j = f.totalDegree) :=
    Finset.mem_filter.mpr ⟨hm, hmax'⟩
  have hcoeff : (p42 f).coeff (m 0) = f.coeff m * (-1) ^ m 0 := by
    rw [p42, Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
    · simp
    · intro j hj hne
      have hj0 : j 0 ≠ m 0 := by
        intro he
        have hjMax := (Finset.mem_filter.mp hj).2
        apply hne
        ext i
        fin_cases i
        · exact he
        · change j 1 = m 1
          dsimp only [p32] at hjMax hmax'
          omega
      simp [Polynomial.coeff_monomial, hj0]
    · exact fun h => False.elim (h hmem)
  intro h
  rw [h, Polynomial.coeff_zero] at hcoeff
  exact (mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) (pow_ne_zero _ (by simp))) hcoeff.symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable def p59 {K : Type*} [Field K]
    (f : MvPolynomial (Fin 2) K) (s : K) : K[X][Y] :=
  p37 (MvPolynomial.map Polynomial.C f) ![Polynomial.X, 0] ![Polynomial.C (-s), 1]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p334 {K : Type*} [Field K]
    (f : MvPolynomial (Fin 2) K) (s x y : K) :
    (p59 f s).evalEval x y = MvPolynomial.eval ![x - s * y, y] f := by
  rw [← Polynomial.eval₂_evalRingHom, p59, p205,
    MvPolynomial.eval₂_eq_eval_map, MvPolynomial.map_map]
  have hC : (Polynomial.evalRingHom x).comp Polynomial.C = RingHom.id K := by
    apply RingHom.ext
    intro c
    simp
  rw [hC, MvPolynomial.map_id]
  have hargs : (fun i : Fin 2 => (Polynomial.evalRingHom x) (![Polynomial.X, 0] i) +
      (Polynomial.evalRingHom x) (![Polynomial.C (-s), 1] i) * y) = ![x - s * y, y] := by
    funext i
    fin_cases i
    · simp [sub_eq_add_neg]
    · simp
  rw [hargs]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p116 {K : Type*} [Field K] (f : MvPolynomial (Fin 2) K) :
    (MvPolynomial.map Polynomial.C f).totalDegree = f.totalDegree := by
  simp only [MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective _ Polynomial.C_injective]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p304 {K : Type*} [Field K] (f : MvPolynomial (Fin 2) K) (s : K) :
    (p59 f s).coeff f.totalDegree = Polynomial.C ((p42 f).eval s) := by
  unfold p59
  nth_rw 1 [← p116 f]
  rw [p124, p116,
    MvPolynomial.support_map_of_injective _ Polynomial.C_injective, p42,
    Polynomial.eval_finsetSum, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp only [MvPolynomial.coeff_map, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
    Polynomial.eval_monomial, ← map_pow, ← map_mul]
  rw [← neg_one_mul s, mul_pow, mul_assoc]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p179 {K : Type*} [Field K] {p q : K[X][Y]} {a b : ℕ}
    (hp : ∀ i, (p.coeff i).natDegree ≤ a) (hq : ∀ i, (q.coeff i).natDegree ≤ b)
    (j : ℕ) : ((p * q).coeff j).natDegree ≤ a + b := by
  rw [Polynomial.coeff_mul]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
    Polynomial.natDegree_mul_le_of_le (hp i.1) (hq i.2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p180 {K : Type*} [Field K] {p : K[X][Y]} {a : ℕ}
    (hp : ∀ i, (p.coeff i).natDegree ≤ a) (k : ℕ) (j : ℕ) :
    ((p ^ k).coeff j).natDegree ≤ k * a := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero, Nat.zero_mul, Polynomial.coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact p179 ih hp j
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p427 {K : Type*} [Field K]
    (f : MvPolynomial (Fin 2) K) (s : K) (j : ℕ) :
    ((p59 f s).coeff j).natDegree ≤ f.totalDegree := by
  let v₀ : K[X][Y] := p7 (Polynomial.X : K[X]) (Polynomial.C (-s))
  let v₁ : K[X][Y] := p7 0 1
  have h₀ (i : ℕ) : (v₀.coeff i).natDegree ≤ 1 := by
    simp only [v₀, p7, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
    split_ifs <;> simp_all
  have h₁ (i : ℕ) : (v₁.coeff i).natDegree ≤ 0 := by
    simp only [v₁, p7, map_zero, map_one, zero_add, one_mul, Polynomial.coeff_X]
    split_ifs <;> simp
  let F := MvPolynomial.map Polynomial.C f
  change ((p37 F ![Polynomial.X, 0] ![Polynomial.C (-s), 1]).coeff j).natDegree ≤ _
  unfold p37
  conv_lhs => rw [F.as_sum, map_sum, Polynomial.finsetSum_coeff]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
  change ((F.coeff m) * (v₀ ^ m 0 * v₁ ^ m 1).coeff j).natDegree ≤ _
  rw [show F.coeff m = Polynomial.C (f.coeff m) from MvPolynomial.coeff_map ..]
  have hm' : m 0 + m 1 ≤ f.totalDegree := by
    have ht := MvPolynomial.le_totalDegree hm
    rw [show F.totalDegree = f.totalDegree from p116 f, ← p79] at ht
    exact ht
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  have hprod := p179 (p180 h₀ (m 0)) (p180 h₁ (m 1)) j
  simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero] at hprod
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p369 {K : Type*} [Field K] (f : MvPolynomial (Fin 2) K)
    (s : K) (hs : (p42 f).eval s ≠ 0) :
    ∃ P : K[X][Y], P.Monic ∧ P.natDegree = f.totalDegree ∧
      (∀ j, (P.coeff j).natDegree ≤ f.totalDegree) ∧
      ∀ x y, P.evalEval x y = 0 ↔ MvPolynomial.eval ![x - s * y, y] f = 0 := by
  let a := (p42 f).eval s
  let P := Polynomial.C (Polynomial.C a⁻¹) * p59 f s
  have hle : P.natDegree ≤ f.totalDegree := by
    apply (Polynomial.natDegree_C_mul_le _ _).trans
    unfold p59
    rw [← p116 f]
    exact p236 _ _ _
  have hcoeff : P.coeff f.totalDegree = 1 := by
    dsimp only [P]
    rw [Polynomial.coeff_C_mul, p304]
    change Polynomial.C a⁻¹ * Polynomial.C a = 1
    rw [← map_mul, inv_mul_cancel₀ hs, map_one]
  refine ⟨P, Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ hle hcoeff,
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hcoeff]; exact one_ne_zero), ?_, ?_⟩
  · intro j
    dsimp only [P]
    rw [Polynomial.coeff_C_mul]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (p427 f s j)
  · intro x y
    change (Polynomial.evalEvalRingHom x y) P = 0 ↔ _
    simp [P, p334, a, hs, mul_eq_zero]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p396 {K : Type*} [Field K]
    (F : Finset (MvPolynomial (Fin 2) K)) (hF : ∀ f ∈ F, f ≠ 0) :
    {s : K | ∃ f ∈ F, (p42 f).eval s = 0}.Finite := by
  classical
  let B := F.biUnion (fun f => (p42 f).roots.toFinset)
  refine B.finite_toSet.subset ?_
  rintro s ⟨f, hf, hs⟩
  exact Finset.mem_biUnion.mpr ⟨f, hf, Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots (p467 (hF f hf))).mpr hs)⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable def p29 {K : Type*} [Field K] (s : K) :
    MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  MvPolynomial.aeval ![X 0 - C s * X 1, X 1]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p161 {K : Type*} [Field K] (s : K) :
    (p29 (-s)).comp (p29 s) = AlgHom.id K (MvPolynomial (Fin 2) K) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · simp [p29]
  · simp [p29]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable def p160 {K : Type*} [Field K] (s : K) :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom (p29 s) (p29 (-s))
    (by simpa only [neg_neg] using p161 (-s)) (p161 s)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p260 {K : Type*} [Field K]
    (s : K) (f : MvPolynomial (Fin 2) K) :
    (p29 s f).totalDegree ≤ f.totalDegree := by
  let v : Fin 2 → MvPolynomial (Fin 2) K := ![X 0 - C s * X 1, X 1]
  have hv (i : Fin 2) : (v i).totalDegree ≤ 1 := by
    fin_cases i
    · change (X 0 - C s * X 1 : MvPolynomial (Fin 2) K).totalDegree ≤ 1
      exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp)
        ((MvPolynomial.totalDegree_mul _ _).trans (by simp)))
    · simp [v]
  change (MvPolynomial.aeval v f).totalDegree ≤ _
  conv_lhs => rw [f.as_sum, map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro m hm
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
    MvPolynomial.algebraMap_eq]
  have hp (i : Fin 2) : ((v i) ^ m i).totalDegree ≤ m i :=
    (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hv i))
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_mul _ _).trans
    ((add_le_add (hp 0) (hp 1)).trans (by
      rw [show m 0 + m 1 = p32 m from rfl, p79]
      exact MvPolynomial.le_totalDegree hm))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p166 {K : Type*} [Field K] (s : K)
    (f : MvPolynomial (Fin 2) K) : (p160 s f).totalDegree = f.totalDegree := by
  apply le_antisymm (p260 s f)
  have h := p260 (-s) (p29 s f)
  have e := AlgHom.congr_fun (p161 s) f
  change p29 (-s) (p29 s f) = f at e
  rwa [e] at h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p345 {K : Type*} [Field K] (s x y : K) (f : MvPolynomial (Fin 2) K) :
    MvPolynomial.eval ![x, y] (p160 s f) =
      MvPolynomial.eval ![x - s * y, y] f := by
  have h : (MvPolynomial.eval ![x, y]).comp (p29 s).toRingHom =
      MvPolynomial.eval ![x - s * y, y] := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [p29]
    · intro i
      fin_cases i <;> simp [p29]
  exact RingHom.congr_fun h f
end H3ElekesSzabo
namespace H3ElekesSzabo
open AffineSubspace
open scoped Affine
variable {K : Type*} [Field K]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def area (p q r : Fin 2 → K) : K :=
  (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p233 {p q r : Fin 2 → K} (hne : p ≠ q) :
    r ∈ line[K, p, q] ↔ area p q r = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨s, rfl⟩
    simp [area, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  · intro hz
    have hz' := sub_eq_zero.mp hz
    have hcoord (s : K) (h0 : s * (q 0 - p 0) = r 0 - p 0)
        (h1 : s * (q 1 - p 1) = r 1 - p 1) :
        AffineMap.lineMap p q s = r := by
      funext i
      have hi : s * (q i - p i) = r i - p i := by
        fin_cases i
        · exact h0
        · exact h1
      simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Pi.sub_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, hi, sub_add_cancel]
    by_cases h : q 0 - p 0 = 0
    · have h1 : q 1 - p 1 ≠ 0 := by
        intro h1
        apply hne
        funext i
        fin_cases i
        · exact (sub_eq_zero.mp h).symm
        · exact (sub_eq_zero.mp h1).symm
      have hr0 : r 0 - p 0 = 0 := by
        have := hz'.symm
        rw [h, zero_mul] at this
        exact (mul_eq_zero.mp this).resolve_left h1
      exact ⟨(r 1 - p 1) / (q 1 - p 1), hcoord _ (by rw [h, hr0, mul_zero])
        ((div_mul_cancel₀ _ h1))⟩
    · refine ⟨(r 0 - p 0) / (q 0 - p 0), hcoord _ (div_mul_cancel₀ _ h) ?_⟩
      rw [div_mul_eq_mul_div]
      apply (div_eq_iff h).2
      linear_combination -hz'
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p395 {p q : Fin 2 → K} (hne : p ≠ q) {D : ℕ}
    (f : MvPolynomial (Fin 2) K)
    (h : ∀ B : Finset (Fin 2 → K),
      (∀ r ∈ B, r ∈ line[K, p, q] ∧ MvPolynomial.eval r f = 0) → B.card ≤ D) :
    {r : Fin 2 → K | MvPolynomial.eval r f = 0 ∧ area p q r = 0}.Finite := by
  classical
  let S : Set (Fin 2 → K) := {r | MvPolynomial.eval r f = 0 ∧ area p q r = 0}
  change S.Finite
  by_contra hn
  have : Infinite S := Set.infinite_coe_iff.mpr hn
  obtain ⟨B, hB⟩ := Finset.exists_card_eq (α := S) (D + 1)
  have hbound := h (B.image Subtype.val) (by
    intro r hr
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨(p233 hne).mpr s.property.2, s.property.1⟩)
  rw [Finset.card_image_of_injective _ Subtype.val_injective, hB] at hbound
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p382 [Infinite K] (S : Finset (Fin 2 → K)) (B : Finset K) :
    ∃ s : K, s ∉ B ∧ Set.InjOn (fun p : Fin 2 → K => p 0 + s * p 1) (S : Set (Fin 2 → K)) := by
  classical
  let bad := (S ×ˢ S).image (fun p => (p.2 0 - p.1 0) / (p.1 1 - p.2 1))
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (bad ∪ B)
  refine ⟨s, fun hsB => hs (Finset.mem_union_right _ hsB), ?_⟩
  intro p hp q hq e
  change p 0 + s * p 1 = q 0 + s * q 1 at e
  by_contra hn
  have hy : p 1 - q 1 ≠ 0 := by
    intro hy
    have h₁ := sub_eq_zero.mp hy
    rw [h₁, add_left_inj] at e
    apply hn
    funext i
    fin_cases i
    · exact e
    · exact h₁
  apply hs
  apply Finset.mem_union_left
  refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
  apply (div_eq_iff hy).2
  linear_combination -e
end H3ElekesSzabo
namespace H3ElekesSzabo
open Polynomial Finset
open scoped Polynomial.Bivariate
variable {K : Type*} [Field K]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p428 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι K[X]) (D : ℕ) (hM : ∀ i j, (M i j).natDegree ≤ D) :
    M.det.natDegree ≤ Fintype.card ι * D := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  have hprod : (∏ i, M (σ i) i).natDegree ≤ Fintype.card ι * D := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    simpa using (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hM (σ i) i))
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simpa only [h, one_smul] using hprod
  · simpa only [h, Units.neg_smul, one_smul, Polynomial.natDegree_neg] using hprod
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p110 (f g : K[X][Y]) (m n D : ℕ)
    (hf : ∀ i, (f.coeff i).natDegree ≤ D) (hg : ∀ i, (g.coeff i).natDegree ≤ D) :
    (f.resultant g m n).natDegree ≤ (m + n) * D := by
  unfold Polynomial.resultant
  refine (p428 _ D ?_).trans_eq (by simp)
  intro i j
  induction j using Fin.addCases with
  | left j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs <;> simp [hg]
  | right j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs <;> simp [hf]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p344 {f g : K[X][Y]} {x y : K}
    {m n : ℕ} (hm : f.natDegree ≤ m) (hn : g.natDegree ≤ n)
    (hpos : m ≠ 0 ∨ n ≠ 0) (hf : f.evalEval x y = 0) (hg : g.evalEval x y = 0) :
    (f.resultant g m n).eval x = 0 := by
  obtain ⟨a, b, _, _, hab⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant f g hm hn hpos
  have h := congrArg (Polynomial.evalEvalRingHom x y) hab
  simpa [map_add, map_mul, hf, hg, Polynomial.evalEval_C] using h.symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p464 [IsAlgClosed K] {f g : K[X]} {n : ℕ}
    (hf : f.natDegree ≠ 0) (hn : g.natDegree ≤ n) :
    f.resultant g f.natDegree n = 0 ↔ ∃ x : K, f.eval x = 0 ∧ g.eval x = 0 := by
  have hf₀ : f ≠ 0 := fun h => hf (by simp [h])
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Polynomial.resultant_add_right_deg _ _ _ _ _ le_rfl,
    Polynomial.coeff_natDegree, mul_eq_zero,
    or_iff_right (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hf₀)),
    Polynomial.resultant_eq_zero_iff, and_iff_right (Or.inl hf₀),
    Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K f g]
  push Not
  simp [Polynomial.aeval_def]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p108 [IsAlgClosed K] {R : Type*} [CommRing R]
    (φ : R →+* K) {f g : R[X]} {m n : ℕ}
    (hm : (f.map φ).natDegree = m) (hm₀ : m ≠ 0) (hn : g.natDegree ≤ n) :
    φ (f.resultant g m n) = 0 ↔
      ∃ x : K, (f.map φ).eval x = 0 ∧ (g.map φ).eval x = 0 := by
  rw [← Polynomial.resultant_map_map, ← hm]
  exact p464 (hm.trans_ne hm₀) (Polynomial.natDegree_map_le.trans hn)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable def p27 {k : ℕ} (f g : MvPolynomial (Fin (k + 1)) K) (m n : ℕ) :
    MvPolynomial (Fin k) K :=
  (MvPolynomial.finSuccEquiv K k f).resultant (MvPolynomial.finSuccEquiv K k g) m n
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p140 [IsAlgClosed K] {k m n : ℕ}
    {f g : MvPolynomial (Fin (k + 1)) K}
    (hf : f.degreeOf 0 ≤ m) (hg : g.degreeOf 0 ≤ n) (hm : m ≠ 0)
    (a : Fin k → K)
    (hl : MvPolynomial.eval a ((MvPolynomial.finSuccEquiv K k f).coeff m) ≠ 0) :
    MvPolynomial.eval a (p27 f g m n) = 0 ↔
      ∃ t : K, MvPolynomial.eval (Fin.cons t a) f = 0 ∧
        MvPolynomial.eval (Fin.cons t a) g = 0 := by
  let F := MvPolynomial.finSuccEquiv K k f
  let G := MvPolynomial.finSuccEquiv K k g
  have hF : F.natDegree ≤ m := by simpa [F, MvPolynomial.natDegree_finSuccEquiv] using hf
  have hG : G.natDegree ≤ n := by simpa [G, MvPolynomial.natDegree_finSuccEquiv] using hg
  have hFm : (F.map (MvPolynomial.eval a)).natDegree = m := by
    apply le_antisymm (Polynomial.natDegree_map_le.trans hF)
    apply Polynomial.le_natDegree_of_ne_zero
    simpa only [Polynomial.coeff_map] using hl
  simp only [MvPolynomial.eval_eq_eval_mv_eval', p27]
  exact p108 (MvPolynomial.eval a) hFm hm hG
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p482 {σ ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPolynomial σ K)) (D : ℕ)
    (hM : ∀ i j, (M i j).totalDegree ≤ D) :
    M.det.totalDegree ≤ Fintype.card ι * D := by
  rw [Matrix.det_apply]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro π _
  have hprod : (∏ i, M (π i) i).totalDegree ≤ Fintype.card ι * D := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    simpa using (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hM (π i) i))
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
  · simpa only [h, one_smul] using hprod
  · simpa only [h, Units.neg_smul, one_smul, MvPolynomial.totalDegree_neg] using hprod
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p117 {σ : Type*} (f g : Polynomial (MvPolynomial σ K)) (m n D : ℕ)
    (hf : ∀ i, (f.coeff i).totalDegree ≤ D) (hg : ∀ i, (g.coeff i).totalDegree ≤ D) :
    (f.resultant g m n).totalDegree ≤ (m + n) * D := by
  unfold Polynomial.resultant
  refine (p482 _ D ?_).trans_eq (by simp)
  intro i j
  induction j using Fin.addCases with
  | left j =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs <;> simp [hg]
  | right j =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs <;> simp [hf]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p43 {k : ℕ} (p : MvPolynomial (Fin (k + 1)) K) (i : ℕ) :
    ((MvPolynomial.finSuccEquiv K k p).coeff i).totalDegree ≤ p.totalDegree := by
  by_cases h : (MvPolynomial.finSuccEquiv K k p).coeff i = 0
  · simp [h]
  · exact (Nat.le_add_right _ _).trans (MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le p i h)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p256 {k : ℕ} (f g : MvPolynomial (Fin (k + 1)) K)
    (m n : ℕ) :
    (p27 f g m n).totalDegree ≤ (m + n) * max f.totalDegree g.totalDegree := by
  exact p117 _ _ m n _
    (fun i => (p43 f i).trans (le_max_left _ _))
    (fun i => (p43 g i).trans (le_max_right _ _))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p115 {R : Type*} [CommRing R] [IsDomain R] [IsGCDMonoid R]
    {f g : R[X]}
    (hf : Irreducible f) (hdeg : f.natDegree ≠ 0) (hfg : ¬ f ∣ g) :
    f.resultant g ≠ 0 := by
  let L := FractionRing R
  let φ := algebraMap R L
  have hp := hf.isPrimitive hdeg
  have hi : Irreducible (f.map φ) :=
    hp.irreducible_iff_irreducible_map_fraction_map.mp hf
  have hc : IsCoprime (f.map φ) (g.map φ) :=
    hi.coprime_iff_not_dvd.mpr (fun h => hfg (hp.dvd_of_fraction_map_dvd_fraction_map h))
  have hz : (f.map φ).resultant (g.map φ) ≠ 0 := Polynomial.resultant_ne_zero _ _ hc
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  rw [Polynomial.natDegree_map_eq_of_injective hφ,
    Polynomial.natDegree_map_eq_of_injective hφ, Polynomial.resultant_map_map] at hz
  exact fun e => hz (by simp [e])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p138 {k : ℕ} {f g : MvPolynomial (Fin (k + 1)) K}
    (hf : Irreducible f) (hdeg : f.degreeOf 0 ≠ 0) (hg : g ≠ 0)
    (hl : g.totalDegree < f.totalDegree) :
    p27 f g (f.degreeOf 0) (g.degreeOf 0) ≠ 0 := by
  let e := MvPolynomial.finSuccEquiv K k
  have hfe : Irreducible (e f) := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hf
  have hfg : ¬ e f ∣ e g := by
    intro h
    have hd : f ∣ g := by simpa using map_dvd e.symm h
    exact hl.not_ge (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hd hg)
  have hdeg' : (e f).natDegree ≠ 0 := by
    simpa [e, MvPolynomial.natDegree_finSuccEquiv] using hdeg
  simpa only [e, MvPolynomial.natDegree_finSuccEquiv, p27] using
    p115 hfe hdeg' hfg
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p253 {f : K[X][Y]}
    (hf : Irreducible f) (hdeg : f.natDegree ≠ 0) (x : K) :
    f.map (Polynomial.evalRingHom x) ≠ 0 := by
  intro h
  have hdiv : C (X - C x) ∣ f := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
    simpa using congrArg (fun p : K[X] => p.coeff i) h
  obtain ⟨q, hq⟩ := hdiv
  have huv := hf.isUnit_or_isUnit hq
  have hconst : ¬ IsUnit (C (X - C x) : K[X][Y]) := by
    simpa only [Polynomial.isUnit_C] using Polynomial.not_isUnit_X_sub_C x
  have hq0 := Polynomial.natDegree_eq_zero_of_isUnit (huv.resolve_left hconst)
  have hx : X - C x ≠ 0 := Polynomial.X_sub_C_ne_zero x
  exact hdeg (by rw [hq, Polynomial.natDegree_C_mul hx, hq0])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p281 [DecidableEq K] {f g : K[X][Y]}
    (hf : Irreducible f) (hdeg : f.natDegree ≠ 0) (hfg : ¬ f ∣ g)
    (D : ℕ) (hfD : ∀ i, (f.coeff i).natDegree ≤ D) (hgD : ∀ i, (g.coeff i).natDegree ≤ D)
    (S : Finset (K × K))
    (hS : ∀ p ∈ S, f.evalEval p.1 p.2 = 0 ∧ g.evalEval p.1 p.2 = 0) :
    (S.image Prod.fst).card ≤ (f.natDegree + g.natDegree) * D := by
  classical
  have hRes := p115 hf hdeg hfg
  refine (Polynomial.card_le_degree_of_subset_roots ?_).trans
    (p110 _ _ _ _ _ hfD hgD)
  intro x hx
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hx)
  exact (Polynomial.mem_roots hRes).mpr
    (p344 le_rfl le_rfl (Or.inl hdeg)
      (hS p hp).1 (hS p hp).2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p282 {f g : K[X][Y]}
    (hf : Irreducible f) (hdeg : f.natDegree ≠ 0) (hfg : ¬ f ∣ g)
    (D : ℕ) (hfD : ∀ i, (f.coeff i).natDegree ≤ D) (hgD : ∀ i, (g.coeff i).natDegree ≤ D)
    (S : Finset (K × K))
    (hS : ∀ p ∈ S, f.evalEval p.1 p.2 = 0 ∧ g.evalEval p.1 p.2 = 0) :
    S.card ≤ (f.natDegree + g.natDegree) * D * f.natDegree := by
  classical
  have hbound (x : K) : (S.filter (fun p => p.1 = x)).card ≤ f.natDegree := by
    let T := S.filter (fun p => p.1 = x)
    have hinj : Set.InjOn Prod.snd (T : Set (K × K)) := by
      intro p hp q hq h
      exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) h
    change T.card ≤ _
    rw [← Finset.card_image_of_injOn hinj]
    have hne := p253 hf hdeg x
    refine (Polynomial.card_le_degree_of_subset_roots (p := f.map (Polynomial.evalRingHom x))
      ?_).trans Polynomial.natDegree_map_le
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hy)
    have ⟨hmem, hx⟩ := Finset.mem_filter.mp hp
    apply (Polynomial.mem_roots hne).mpr
    rw [Polynomial.IsRoot, Polynomial.map_evalRingHom_eval, ← hx]
    exact (hS p hmem).1
  calc
    S.card = ∑ x ∈ S.image Prod.fst, (S.filter (fun p => p.1 = x)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ => Finset.mem_image_of_mem Prod.fst)
    _ ≤ (S.image Prod.fst).card * f.natDegree := by
      simpa using Finset.sum_le_sum fun x (_ : x ∈ S.image Prod.fst) => hbound x
    _ ≤ _ := Nat.mul_le_mul_right _ (p281 hf hdeg hfg D hfD hgD S hS)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable def bivariate (K : Type*) [Field K] : MvPolynomial (Fin 2) K ≃+* K[X][Y] :=
  (MvPolynomial.finSuccEquiv K 1).toRingEquiv.trans
    (Polynomial.mapEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p38 (f : MvPolynomial (Fin 2) K) (x y : K) :
    (bivariate K f).evalEval x y = MvPolynomial.eval ![y, x] f := by
  let e := MvPolynomial.uniqueAlgEquiv K (Fin 1)
  have he : (Polynomial.evalRingHom x).comp e.toRingEquiv.toRingHom =
      MvPolynomial.eval (fun _ : Fin 1 => x) := by
    apply RingHom.ext
    intro p
    change (e p).eval x = MvPolynomial.eval (fun _ : Fin 1 => x) p
    simpa only [e, Polynomial.eval₂_id, MvPolynomial.eval₂_id] using
      (MvPolynomial.eval₂_uniqueAlgEquiv (φ := RingHom.id K)
        (a := fun _ : Fin 1 => x) (f := p))
  change (Polynomial.map e.toRingEquiv.toRingHom (MvPolynomial.finSuccEquiv K 1 f)).evalEval x y =
    MvPolynomial.eval ![y, x] f
  rw [← Polynomial.map_evalRingHom_eval, Polynomial.map_map, he, ← MvPolynomial.eval_eq_eval_mv_eval']
  have h : Fin.cons y (fun _ : Fin 1 => x) = ![y, x] := by
    funext i
    fin_cases i <;> rfl
  rw [h]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p67 (f : MvPolynomial (Fin 2) K) :
    (bivariate K f).natDegree = f.degreeOf 0 := by
  change (Polynomial.map (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv.toRingHom
    (MvPolynomial.finSuccEquiv K 1 f)).natDegree = f.degreeOf 0
  rw [Polynomial.natDegree_map_eq_of_injective (MvPolynomial.uniqueAlgEquiv K (Fin 1)).injective,
    MvPolynomial.natDegree_finSuccEquiv]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p51 (f : MvPolynomial (Fin 2) K) (i : ℕ) :
    ((bivariate K f).coeff i).natDegree ≤ f.totalDegree := by
  let p := (MvPolynomial.finSuccEquiv K 1 f).coeff i
  have hp : p.totalDegree ≤ f.totalDegree := by
    by_cases e : p = 0
    · simp [e]
    · exact (Nat.le_add_right _ _).trans (MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le f i e)
  change ((Polynomial.map (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv.toRingHom
    (MvPolynomial.finSuccEquiv K 1 f)).coeff i).natDegree ≤ f.totalDegree
  rw [Polynomial.coeff_map]
  refine le_trans ?_ hp
  rw [Polynomial.natDegree_le_iff_degree_le, Polynomial.degree_le_iff_coeff_zero]
  intro j hj
  change ((MvPolynomial.uniqueAlgEquiv K (Fin 1)) p).coeff j = 0
  rw [MvPolynomial.coeff_uniqueAlgEquiv]
  by_contra h
  have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h)
  rw [Finsupp.sum_single_index (h := fun _ n => n) rfl] at hle
  exact (not_lt_of_ge hle) (by exact_mod_cast hj)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p174 {f g : MvPolynomial (Fin 2) K}
    (hf : Irreducible f) (hy : f.degreeOf 0 ≠ 0) (hfg : ¬ f ∣ g)
    (S : Finset (Fin 2 → K)) (hS : ∀ p ∈ S, MvPolynomial.eval p f = 0 ∧ MvPolynomial.eval p g = 0) :
    S.card ≤ (f.totalDegree + g.totalDegree) * max f.totalDegree g.totalDegree * f.totalDegree := by
  classical
  let proj := fun p : Fin 2 → K => (p 1, p 0)
  have hinj : Function.Injective proj := by
    intro p q h
    funext i
    fin_cases i
    · exact congrArg Prod.snd h
    · exact congrArg Prod.fst h
  let e := bivariate K
  have hf' : Irreducible (e f) := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hf
  have hd : (e f).natDegree ≠ 0 := (p67 f) ▸ hy
  have hfg' : ¬ e f ∣ e g := by
    intro h
    apply hfg
    simpa using map_dvd e.symm h
  have hfD (i : ℕ) : ((e f).coeff i).natDegree ≤ max f.totalDegree g.totalDegree :=
    (p51 f i).trans (le_max_left ..)
  have hgD (i : ℕ) : ((e g).coeff i).natDegree ≤ max f.totalDegree g.totalDegree :=
    (p51 g i).trans (le_max_right ..)
  have heval : ∀ p ∈ S.image proj, (e f).evalEval p.1 p.2 = 0 ∧ (e g).evalEval p.1 p.2 = 0 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    have eq : ![q 0, q 1] = q := by
      funext i
      fin_cases i <;> rfl
    simpa only [proj, e, p38, eq] using hS q hq
  have h := p282 hf' hd hfg' _ hfD hgD (S.image proj) heval
  rw [Finset.card_image_of_injective _ hinj] at h
  refine h.trans ?_
  rw [show (e f).natDegree = f.degreeOf 0 from p67 f,
    show (e g).natDegree = g.degreeOf 0 from p67 g]
  gcongr <;> exact MvPolynomial.degreeOf_le_totalDegree _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p238 (c : K) :
    ¬ Irreducible (MvPolynomial.C c : MvPolynomial (Fin 2) K) := by
  intro h
  have hc : c ≠ 0 := by
    intro e
    exact h.ne_zero (by simp [e])
  exact h.not_isUnit ((isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p121 {f g : MvPolynomial (Fin 2) K}
    (hf : Irreducible f) (hfg : ¬ f ∣ g)
    (S : Finset (Fin 2 → K)) (hS : ∀ p ∈ S, MvPolynomial.eval p f = 0 ∧ MvPolynomial.eval p g = 0) :
    S.card ≤ (f.totalDegree + g.totalDegree) * max f.totalDegree g.totalDegree * f.totalDegree := by
  classical
  by_cases h0 : f.degreeOf 0 = 0
  · have h1 : f.degreeOf 1 ≠ 0 := by
      intro h1
      have hv : f.vars = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        have h := MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi
        fin_cases i
        · exact h h0
        · exact h h1
      have he := MvPolynomial.vars_eq_empty_iff_eq_C.mp hv
      exact p238 (f.coeff 0) (he ▸ hf)
    let σ := Equiv.swap (0 : Fin 2) 1
    let e := MvPolynomial.renameEquiv K σ
    have hf' : Irreducible (e f) := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hf
    have hfg' : ¬ e f ∣ e g := by
      intro h
      apply hfg
      simpa using map_dvd e.symm h
    have h1' : (e f).degreeOf 0 ≠ 0 := by
      have h := MvPolynomial.degreeOf_rename_of_injective (p := f) σ.injective 1
      simpa [e, σ] using h.trans_ne h1
    let swapPoint := fun p : Fin 2 → K => p ∘ σ
    have hinj : Function.Injective swapPoint := by
      intro p q h
      funext i
      obtain ⟨j, rfl⟩ := σ.surjective i
      exact congrFun h j
    have heval (p : Fin 2 → K) (F : MvPolynomial (Fin 2) K) :
        MvPolynomial.eval (swapPoint p) (e F) = MvPolynomial.eval p F := by
      rw [show e F = MvPolynomial.rename σ F from rfl, MvPolynomial.eval_rename]
      suffices swapPoint p ∘ σ = p by rw [this]
      funext i
      simp [swapPoint, σ]
    have hS' : ∀ p ∈ S.image swapPoint, MvPolynomial.eval p (e f) = 0 ∧
        MvPolynomial.eval p (e g) = 0 := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      simpa only [heval] using hS q hq
    have h := p174 hf' h1' hfg' _ hS'
    simpa only [Finset.card_image_of_injective _ hinj, e, MvPolynomial.totalDegree_renameEquiv] using h
  · exact p174 hf h0 hfg S hS
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p122 (f : MvPolynomial (Fin 2) K)
    (D : ℕ) (hf : f ≠ 0) (hd : f.totalDegree ≤ D)
    (family : Finset (MvPolynomial (Fin 2) K)) (hfamily : ∀ g ∈ family, g.totalDegree ≤ D)
    (S : Finset (Fin 2 → K)) (hF : ∀ p ∈ S, MvPolynomial.eval p f = 0)
    (hS : ∀ g ∈ family, ∀ p ∈ S, MvPolynomial.eval p g = 0)
    (havoid : ∀ q : MvPolynomial (Fin 2) K, Irreducible q → q ∣ f →
      (∀ g ∈ family, q ∣ g) → ∀ p ∈ S, MvPolynomial.eval p q ≠ 0) :
    S.card ≤ f.totalDegree * (2 * D ^ 3) := by
  classical
  by_cases hu : IsUnit f
  · have hempty := Finset.eq_empty_iff_forall_notMem.mpr
      (fun p hp => (hu.map (MvPolynomial.eval p)).ne_zero (hF p hp))
    simp [hempty]
  obtain ⟨q, hq, r, hqr⟩ := WfDvdMonoid.exists_irreducible_factor hu hf
  have hr : r ≠ 0 := by
    intro e
    exact hf (by simp [hqr, e])
  have hdegree : f.totalDegree = q.totalDegree + r.totalDegree := by
    rw [hqr, MvPolynomial.totalDegree_mul_of_isDomain hq.ne_zero hr]
  have hqpos : 1 ≤ q.totalDegree := by
    by_contra! h
    have he := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (show q.totalDegree = 0 by omega)
    exact p238 (q.coeff 0) (he ▸ hq)
  let T := S.filter (fun p => MvPolynomial.eval p q = 0)
  let U := S.filter (fun p => MvPolynomial.eval p q ≠ 0)
  have hT : T.card ≤ 2 * D ^ 3 := by
    by_cases hshared : ∀ g ∈ family, q ∣ g
    · have hT0 : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
        intro p hp
        obtain ⟨hpS, hpq⟩ := Finset.mem_filter.mp hp
        exact havoid q hq ⟨r, hqr⟩ hshared p hpS hpq)
      simp [hT0]
    · push Not at hshared
      obtain ⟨g, hg, hn⟩ := hshared
      have hb := p121 hq hn T (by
        intro p hp
        obtain ⟨hpS, hpq⟩ := Finset.mem_filter.mp hp
        exact ⟨hpq, hS g hg p hpS⟩)
      have hqD : q.totalDegree ≤ D := by omega
      have hgD := hfamily g hg
      have hbound : (q.totalDegree + g.totalDegree) * max q.totalDegree g.totalDegree *
          q.totalDegree ≤ (D + D) * D * D :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add hqD hgD) (max_le hqD hgD)) hqD
      exact hb.trans (hbound.trans_eq (by ring))
  have hU : U.card ≤ r.totalDegree * (2 * D ^ 3) :=
    p122 r D hr (by omega) family hfamily U
      (by
        intro p hp
        obtain ⟨hpS, hpq⟩ := Finset.mem_filter.mp hp
        have hz := hF p hpS
        rw [hqr, map_mul] at hz
        exact (mul_eq_zero.mp hz).resolve_left hpq)
      (fun g hg p hp => hS g hg p (Finset.mem_filter.mp hp).1)
      (fun Q hQ hQr hcommon p hp =>
        havoid Q hQ (hQr.trans (hqr ▸ dvd_mul_left r q)) hcommon p (Finset.mem_filter.mp hp).1)
  have hc : T.card + U.card = S.card := Finset.card_filter_add_card_filter_not _
  rw [← hc, hdegree, Nat.add_mul]
  exact Nat.add_le_add (hT.trans (Nat.le_mul_of_pos_left _ hqpos)) hU
termination_by f.totalDegree
decreasing_by omega
end H3ElekesSzabo
namespace H3ElekesSzabo
open MvPolynomial Finset
open scoped Polynomial Polynomial.Bivariate
variable {K : Type*} [Field K]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable def p48 {k : ℕ} (i : Fin k) :
    K[X] →+* MvPolynomial (Fin k) K :=
  Polynomial.eval₂RingHom MvPolynomial.C (X i)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p335 {k : ℕ} (i : Fin k) (a : Fin k → K) :
    (MvPolynomial.eval a).comp (p48 i) = Polynomial.evalRingHom (a i) := by
  apply Polynomial.ringHom_ext
  · intro c
    simp [p48]
  · simp [p48]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p484 {k : ℕ} (i : Fin k) (p : K[X]) :
    (p48 i p).totalDegree ≤ p.natDegree := by
  conv_lhs => rw [p.as_sum_support, map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro m hm
  have hd : m ≤ p.natDegree :=
    Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hm)
  rw [show p48 i (Polynomial.monomial m (p.coeff m)) =
    C (p.coeff m) * X i ^ m by simp [p48, Polynomial.eval₂_monomial]]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  simpa using (MvPolynomial.totalDegree_pow (X i : MvPolynomial (Fin k) K) m).trans
    (by simpa using hd)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable def p58 {k : ℕ}
    (F : K[X][Y]) (g : MvPolynomial (Fin (k + 1)) K) (i : Fin k) : MvPolynomial (Fin k) K :=
  (F.map (p48 i)).resultant (MvPolynomial.finSuccEquiv K k g) F.natDegree g.totalDegree
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p141 [IsAlgClosed K] {k : ℕ} {F : K[X][Y]}
    (hF : F.Monic) (hF₀ : F.natDegree ≠ 0)
    (g : MvPolynomial (Fin (k + 1)) K) (i : Fin k) (a : Fin k → K) :
    MvPolynomial.eval a (p58 F g i) = 0 ↔
      ∃ t : K, F.evalEval (a i) t = 0 ∧ MvPolynomial.eval (Fin.cons t a) g = 0 := by
  have hm : ((F.map (p48 i)).map (MvPolynomial.eval a)).natDegree = F.natDegree := by
    rw [Polynomial.map_map]
    exact hF.natDegree_map _
  have hn : (MvPolynomial.finSuccEquiv K k g).natDegree ≤ g.totalDegree := by
    rw [MvPolynomial.natDegree_finSuccEquiv]
    exact MvPolynomial.degreeOf_le_totalDegree _ _
  have h := p108 (MvPolynomial.eval a) hm hF₀ hn
  simpa only [p58, Polynomial.map_map, p335,
    Polynomial.map_evalRingHom_eval, ← MvPolynomial.eval_eq_eval_mv_eval'] using h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p24 (d m : ℕ) : ℕ := (d + m) * max d m
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p164 {k d : ℕ} {F : K[X][Y]}
    (hdeg : F.natDegree ≤ d) (hcoeff : ∀ j, (F.coeff j).natDegree ≤ d)
    (g : MvPolynomial (Fin (k + 1)) K) (i : Fin k) :
    (p58 F g i).totalDegree ≤ p24 d g.totalDegree := by
  unfold p58 p24
  have hf (j : ℕ) : ((F.map (p48 i)).coeff j).totalDegree ≤ max d g.totalDegree := by
    rw [Polynomial.coeff_map]
    exact (p484 _ _).trans ((hcoeff j).trans (le_max_left _ _))
  have hg (j : ℕ) : ((MvPolynomial.finSuccEquiv K k g).coeff j).totalDegree ≤ max d g.totalDegree :=
    (p43 _ _).trans (le_max_right _ _)
  exact (p117 _ _ _ _ _ hf hg).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right hdeg _))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable def p94 : MvPolynomial (Fin 6) K :=
  (X 4 - X 3) * (X 2 - X 0) - (X 1 - X 0) * (X 5 - X 3)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p305 : (p94 (K := K)).totalDegree ≤ 2 := by
  have h (i j : Fin 6) : (X i - X j : MvPolynomial (Fin 6) K).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_sub ..).trans (by simp)
  have hm (a b c d : Fin 6) :
      ((X a - X b) * (X c - X d) : MvPolynomial (Fin 6) K).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_mul ..).trans (add_le_add (h a b) (h c d))
  exact (MvPolynomial.totalDegree_sub ..).trans (max_le (hm 4 3 2 0) (hm 1 0 5 3))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p372 [IsAlgClosed K] (d : ℕ)
    (F₀ F₁ F₂ : K[X][Y])
    (hm₀ : F₀.Monic) (hm₁ : F₁.Monic) (hm₂ : F₂.Monic)
    (hp₀ : F₀.natDegree ≠ 0) (hp₁ : F₁.natDegree ≠ 0) (hp₂ : F₂.natDegree ≠ 0)
    (hd₀ : F₀.natDegree ≤ d) (hd₁ : F₁.natDegree ≤ d) (hd₂ : F₂.natDegree ≤ d)
    (hc₀ : ∀ j, (F₀.coeff j).natDegree ≤ d) (hc₁ : ∀ j, (F₁.coeff j).natDegree ≤ d)
    (hc₂ : ∀ j, (F₂.coeff j).natDegree ≤ d) :
    ∃ g : MvPolynomial (Fin 3) K,
      g.totalDegree ≤ p24 d (p24 d (p24 d 2)) ∧
      ∀ x y z : K, MvPolynomial.eval ![x, y, z] g = 0 ↔
        ∃ a b c : K, F₀.evalEval x a = 0 ∧ F₁.evalEval y b = 0 ∧ F₂.evalEval z c = 0 ∧
          (y - x) * (c - a) - (b - a) * (z - x) = 0 := by
  let g₀ := p58 F₀ p94 2
  let g₁ := p58 F₁ g₀ 2
  let g₂ := p58 F₂ g₁ 2
  have hmono : Monotone (p24 d) := fun _ _ h =>
    Nat.mul_le_mul (Nat.add_le_add_left h _) (max_le_max le_rfl h)
  have h₀ : g₀.totalDegree ≤ p24 d 2 :=
    (p164 hd₀ hc₀ _ _).trans (hmono p305)
  have h₁ : g₁.totalDegree ≤ p24 d (p24 d 2) :=
    (p164 hd₁ hc₁ _ _).trans (hmono h₀)
  have h₂ := (p164 hd₂ hc₂ g₁ 2).trans (hmono h₁)
  refine ⟨g₂, h₂, ?_⟩
  intro x y z
  simp only [g₂, g₁, g₀, p141 hm₂ hp₂,
    p141 hm₁ hp₁, p141 hm₀ hp₀]
  have hdet (a b c : K) : MvPolynomial.eval (Fin.cons a (Fin.cons b (Fin.cons c ![x, y, z])))
      p94 = (y - x) * (c - a) - (b - a) * (z - x) := by
    have hargs : Fin.cons a (Fin.cons b (Fin.cons c ![x, y, z])) = ![a, b, c, x, y, z] := by
      funext i
      fin_cases i <;> rfl
    rw [hargs]
    simp [p94]
  simp only [hdet]
  constructor
  · rintro ⟨c, hc, b, hb, a, ha, he⟩
    exact ⟨a, b, c, ha, hb, hc, he⟩
  · rintro ⟨a, b, c, ha, hb, hc, he⟩
    exact ⟨c, hc, b, hb, a, ha, he⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p218 (F : K[X][Y]) (hm : F.Monic) (x : K) :
    {y : K | F.evalEval x y = 0}.Finite := by
  have h := (hm.map (Polynomial.evalRingHom x)).ne_zero
  simpa only [Polynomial.IsRoot, Polynomial.map_evalRingHom_eval] using
    (Polynomial.finite_setOfPred_isRoot h)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p450 [Infinite K] {F₀ F₁ F₂ : K[X][Y]}
    (hm₀ : F₀.Monic) (hm₁ : F₁.Monic)
    (g : MvPolynomial (Fin 3) K)
    (hg : ∀ x y z : K, MvPolynomial.eval ![x, y, z] g = 0 →
      ∃ a b c : K, F₀.evalEval x a = 0 ∧ F₁.evalEval y b = 0 ∧ F₂.evalEval z c = 0 ∧
        (y - x) * (c - a) - (b - a) * (z - x) = 0)
    (hline : ∀ a b : K, F₀.evalEval 0 a = 0 → F₁.evalEval 1 b = 0 →
      {z : K | F₂.evalEval z ((b - a) * z + a) = 0}.Finite) : g ≠ 0 := by
  let A : Set K := {a | F₀.evalEval 0 a = 0}
  let B : Set K := {b | F₁.evalEval 1 b = 0}
  let bad : Set K := ⋃ a ∈ A, ⋃ b ∈ B, {z | F₂.evalEval z ((b - a) * z + a) = 0}
  have hA : A.Finite := p218 F₀ hm₀ 0
  have hB : B.Finite := p218 F₁ hm₁ 1
  have hbad : bad.Finite := hA.biUnion (fun a ha => hB.biUnion (fun b hb => hline a b ha hb))
  obtain ⟨z, hz⟩ := hbad.exists_notMem
  intro h
  obtain ⟨a, b, c, ha, hb, hc, hd⟩ := hg 0 1 z (by simp [h])
  have hce : c = (b - a) * z + a := by linear_combination hd
  subst c
  apply hz
  simp only [bad, Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨a, ha, b, hb, hc⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p375 (S : Finset (Fin 2 → ℝ)) (d : ℕ)
    (F : Fin 3 → MvPolynomial (Fin 2) ℂ) (hpos : ∀ i, 0 < (F i).totalDegree)
    (hdeg : ∀ i, (F i).totalDegree ≤ d)
    (hline : ∀ p q : Fin 2 → ℂ, p ≠ q → ∀ B : Finset (Fin 2 → ℂ),
      (∀ r ∈ B, r ∈ line[ℂ, p, q] ∧ MvPolynomial.eval r (F 2) = 0) →
      B.card ≤ (F 2).totalDegree) :
    ∃ s : ℝ, Set.InjOn (fun p : Fin 2 → ℝ => p 0 + s * p 1) S ∧
      ∃ g : MvPolynomial (Fin 3) ℂ, g ≠ 0 ∧
        g.totalDegree ≤ p24 d (p24 d (p24 d 2)) ∧
        ∀ x y z : ℂ, MvPolynomial.eval ![x, y, z] g = 0 ↔
          ∃ a b c : ℂ,
            MvPolynomial.eval ![x - (s : ℂ) * a, a] (F 0) = 0 ∧
            MvPolynomial.eval ![y - (s : ℂ) * b, b] (F 1) = 0 ∧
            MvPolynomial.eval ![z - (s : ℂ) * c, c] (F 2) = 0 ∧
            (y - x) * (c - a) - (b - a) * (z - x) = 0 := by
  classical
  let curves : Finset (MvPolynomial (Fin 2) ℂ) := Finset.univ.image F
  have hf : ∀ f ∈ curves, f ≠ 0 := by
    intro f hf hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
    simpa [hz] using hpos i
  have hfinite := p396 curves hf
  have hreal := hfinite.preimage Complex.ofReal_injective.injOn
  obtain ⟨s, hbad, hsep⟩ := p382 S hreal.toFinset
  have hs (i : Fin 3) : (p42 (F i)).eval (s : ℂ) ≠ 0 :=
    fun hz => hbad (hreal.mem_toFinset.mpr
      ⟨F i, Finset.mem_image_of_mem F (Finset.mem_univ i), hz⟩)
  choose P hm hnat hc hval using fun i => p369 (F i) (s : ℂ) (hs i)
  have hP (i : Fin 3) : (P i).natDegree ≠ 0 := by rw [hnat i]; exact (hpos i).ne'
  have hd (i : Fin 3) : (P i).natDegree ≤ d := (hnat i).le.trans (hdeg i)
  have hcoeff (i : Fin 3) (j : ℕ) : ((P i).coeff j).natDegree ≤ d := (hc i j).trans (hdeg i)
  obtain ⟨g, hdegree, hg⟩ := p372 d
    (P 0) (P 1) (P 2) (hm 0) (hm 1) (hm 2) (hP 0) (hP 1) (hP 2)
    (hd 0) (hd 1) (hd 2) (hcoeff 0) (hcoeff 1) (hcoeff 2)
  have hne : g ≠ 0 := by
    apply p450 (hm 0) (hm 1) g (fun x y z => (hg x y z).mp)
    intro a b _ _
    let p : Fin 2 → ℂ := ![-(s : ℂ) * a, a]
    let q : Fin 2 → ℂ := ![1 - (s : ℂ) * b, b]
    let project := fun r : Fin 2 → ℂ => r 0 + (s : ℂ) * r 1
    have hpq : p ≠ q := by
      intro e
      have h := congrArg project e
      simp [project, p, q] at h
    apply ((p395 hpq (F 2) (hline p q hpq)).image project).subset
    intro z hz
    let c := (b - a) * z + a
    let r : Fin 2 → ℂ := ![z - (s : ℂ) * c, c]
    refine ⟨r, ⟨(hval 2 z c).mp hz, ?_⟩, ?_⟩
    · simp [area, p, q, r, c]
      ring
    · simp [project, r]
  refine ⟨s, hsep, g, hne, hdegree, fun x y z => ?_⟩
  simp only [hg x y z, hval]
end H3ElekesSzabo
namespace H3ElekesSzabo
variable {K : Type*}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p113 [CommRing K] (ax ay bx by_ cx cy dx dy : K) :
    (!![ax, 0, ay, 0; bx, 0, 0, by_; 0, cx, cy, 0; 0, dx, 0, dy] :
      Matrix (Fin 4) (Fin 4) K).det = ay * bx * cx * dy - ax * by_ * cy * dx := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix_apply,
    show (2 : Fin 4).succAbove (1 : Fin 3) = 1 by decide,
    show (2 : Fin 4).succAbove (2 : Fin 3) = 3 by decide]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p452 [Field K] {ax ay bx by_ cx cy dx dy : K}
    (hay : ay ≠ 0) (hby : by_ ≠ 0) (hcy : cy ≠ 0) (hdx : dx ≠ 0)
    (ht : (!![ax, 0, ay, 0; bx, 0, 0, by_; 0, cx, cy, 0; 0, dx, 0, dy] :
      Matrix (Fin 4) (Fin 4) K).det = 0) :
    ax / ay = (bx / by_) * (cx / cy) / (dx / dy) := by
  rw [p113, sub_eq_zero] at ht
  field_simp [hay, hby, hcy, hdx]
  linear_combination -ht
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p455 [Field K]
    {ax ay bx by_ cx cy dx dy slope h₁ h₂ : K} (hs : slope ≠ 0)
    (hb₁ : bx = h₁ * ax) (hb₂ : by_ * slope = h₁ * ay)
    (hd₁ : dx = h₂ * cx) (hd₂ : dy * slope = h₂ * cy) :
    (!![ax, 0, ay, 0; bx, 0, 0, by_; 0, cx, cy, 0; 0, dx, 0, dy] :
      Matrix (Fin 4) (Fin 4) K).det = 0 := by
  rw [p113, hb₁, hd₁]
  apply (mul_right_cancel₀ hs)
  rw [zero_mul]
  linear_combination ay * (h₁ * ax) * cx * hd₂ - ax * cy * (h₂ * cx) * hb₂
end H3ElekesSzabo
namespace H3ElekesSzabo
open Set
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p146 {X I : Type*} [TopologicalSpace X]
    (indices : Finset I) (branch : I → Set X) {U : Set X}
    (hclosed : ∀ i ∈ indices, IsClosed (branch i)) (hopen : IsOpen U) (hne : U.Nonempty)
    (hcover : ∀ x ∈ U, ∃ i ∈ indices, x ∈ branch i) :
    ∃ i ∈ indices, ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∩ branch i := by
  classical
  induction indices using Finset.induction_on generalizing U with
  | empty =>
    obtain ⟨x, hx⟩ := hne
    obtain ⟨i, hi, _⟩ := hcover x hx
    exact (Finset.notMem_empty i hi).elim
  | insert i s hi ih =>
    by_cases hiV : ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∩ branch i
    · exact ⟨i, Finset.mem_insert_self i s, hiV⟩
    have hw : (U \ branch i).Nonempty := by
      by_contra hw
      apply hiV
      exact ⟨U, hopen, hne, fun x hx => ⟨hx, not_not.mp (fun h => hw ⟨x, hx, h⟩)⟩⟩
    have hcw : ∀ x ∈ U \ branch i, ∃ j ∈ s, x ∈ branch j := by
      intro x hx
      obtain ⟨j, hj, hxj⟩ := hcover x hx.1
      rcases Finset.mem_insert.mp hj with hji | hj
      · exact (hx.2 (hji ▸ hxj)).elim
      · exact ⟨j, hj, hxj⟩
    obtain ⟨j, hj, V, hv, hn, hsub⟩ := ih
      (fun j hj => hclosed j (Finset.mem_insert_of_mem hj))
      (hopen.sdiff (hclosed i (Finset.mem_insert_self i s))) hw hcw
    exact ⟨j, Finset.mem_insert_of_mem hj, V, hv, hn, fun x hx =>
      ⟨(hsub hx).1.1, (hsub hx).2⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p332 {g : ℂ × ℂ → ℂ}
    {D : Set (ℂ × ℂ)} (hDopen : IsOpen D) (hD : Convex ℝ D)
    (dg : ℂ × ℂ → (ℂ × ℂ →L[ℂ] ℂ))
    (hg : ∀ z ∈ D, HasFDerivAt g (dg z) z)
    (hz : ∀ z ∈ D, dg z (1, -1) = 0)
    {p q : ℂ × ℂ} (hp : p ∈ D) (hq : q ∈ D) (hs : p.1 + p.2 = q.1 + q.2) :
    g p = g q := by
  let u := p.1 + p.2
  let S : Set ℂ := {x | (x, u - x) ∈ D}
  let f : ℂ → ℂ := fun x => g (x, u - x)
  have hS : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    have hmem := hD (show (x, u - x) ∈ D from hx) (show (y, u - y) ∈ D from hy) ha hb hab
    change (a • x + b • y, u - (a • x + b • y)) ∈ D
    have hcomb : a • (x, u - x) + b • (y, u - y) =
        (a • x + b • y, u - (a • x + b • y)) := by
      apply Prod.ext
      · rfl
      · change a • (u - x) + b • (u - y) = u - (a • x + b • y)
        rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    exact hcomb ▸ hmem
  have hSopen : IsOpen S :=
    hDopen.preimage (continuous_id.prodMk (continuous_const.sub continuous_id))
  have hf (x : ℂ) (hx : x ∈ S) : HasDerivAt f 0 x := by
    have hi : HasDerivAt (id : ℂ → ℂ) 1 x := hasDerivAt_id x
    have hφ : HasDerivAt (fun x : ℂ => (x, u - x)) (1, -1) x :=
      hi.prodMk (hi.const_sub u)
    have h := HasFDerivAt.comp_hasDerivAt x (hg (x, u - x) hx) hφ
    rw [hz (x, u - x) hx] at h
    exact h
  have hpu : u - p.1 = p.2 := by dsimp [u]; abel
  have hqu : u - q.1 = q.2 := by dsimp [u]; rw [hs]; abel
  have hpS : p.1 ∈ S := by simpa [S, hpu] using hp
  have hqS : q.1 ∈ S := by simpa [S, hqu] using hq
  have h := hSopen.is_const_of_deriv_eq_zero hS.isPreconnected
    (fun x hx => (hf x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hf x hx).deriv) hpS hqS
  simpa [f, hpu, hqu] using h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p333 {g : ℂ × ℂ → ℂ} {a b : ℂ} {r : ℝ}
    (hr : 0 < r) (dg : ℂ × ℂ → (ℂ × ℂ →L[ℂ] ℂ))
    (hg : ∀ z ∈ Metric.ball a r ×ˢ Metric.ball b r, HasFDerivAt g (dg z) z)
    (hz : ∀ z ∈ Metric.ball a r ×ˢ Metric.ball b r, dg z (1, -1) = 0)
    {x y : ℂ} (hx : x ∈ Metric.ball a (r / 2)) (hy : y ∈ Metric.ball b (r / 2)) :
    g (x, y) = g (a, x + y - a) := by
  have hp : (x, y) ∈ Metric.ball a r ×ˢ Metric.ball b r :=
    ⟨Metric.ball_subset_ball (by linarith) hx, Metric.ball_subset_ball (by linarith) hy⟩
  have hq : (a, x + y - a) ∈ Metric.ball a r ×ˢ Metric.ball b r := by
    refine ⟨Metric.mem_ball_self hr, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hx' : ‖x - a‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hy' : ‖y - b‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    rw [show x + y - a - b = (x - a) + (y - b) by abel]
    exact (norm_add_le _ _).trans_lt (by linarith)
  exact p332 (Metric.isOpen_ball.prod Metric.isOpen_ball)
    ((convex_ball a r).prod (convex_ball b r))
    dg hg hz hp hq (by change x + y = a + (x + y - a); abel)
end H3ElekesSzabo
namespace H3ElekesSzabo
open Finset MvPolynomial
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p61 : Fin 10 → ℕ × ℕ :=
  ![(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2),
    (3, 0), (2, 1), (1, 2), (0, 3)]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable def cubicIndex (i : Fin 10) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (p61 i).1 + Finsupp.single 1 (p61 i).2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p314 : Function.Injective cubicIndex := by
  have hp : ∀ i j : Fin 10, p61 i = p61 j → i = j := by decide
  intro i j e
  apply hp
  apply Prod.ext
  · simpa [cubicIndex, Finsupp.single_apply] using congrArg (fun d : Fin 2 →₀ ℕ => d 0) e
  · simpa [cubicIndex, Finsupp.single_apply] using congrArg (fun d : Fin 2 →₀ ℕ => d 1) e
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p313 (i : Fin 10) : (cubicIndex i).sum (fun _ e => e) ≤ 3 := by
  have hp : ∀ j : Fin 10, (p61 j).1 + (p61 j).2 ≤ 3 := by decide
  rw [Finsupp.sum_fintype _ (fun (_ : Fin 2) (e : ℕ) => e) (fun _ => rfl), Fin.sum_univ_two]
  simpa only [
    cubicIndex, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
    Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), zero_add, add_zero] using hp i
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p357 {K : Type*} [Field K] (p : Fin 9 → (Fin 2 → K)) :
    ∃ F : MvPolynomial (Fin 2) K, F ≠ 0 ∧ F.totalDegree ≤ 3 ∧ ∀ i, eval (p i) F = 0 := by
  classical
  let M : Matrix (Fin 9) (Fin 10) K := fun i j => eval (p i) (monomial (cubicIndex j) 1)
  have hker : LinearMap.ker M.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨v, hv, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  let F : MvPolynomial (Fin 2) K := ∑ j, monomial (cubicIndex j) (v j)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro h
    apply hv₀
    funext i
    have e := congrArg (coeffLegacy (cubicIndex i)) h
    simpa [F, coeffLegacy, coeff_sum, coeff_monomial, p314.eq_iff] using e
  · apply (totalDegree_finsetSum _ _).trans
    exact Finset.sup_le fun j _ =>
      (totalDegree_monomial_le _ _).trans (p313 j)
  · intro i
    have e := congrFun (LinearMap.mem_ker.mp hv) i
    rw [Matrix.mulVecLin_apply] at e
    simpa [M, F, Matrix.mulVec, dotProduct, eval_monomial, mul_comm]
      using e
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def CubicSeed (A B C : ℤ → Prop) (a b : ℤ) : Prop :=
  (∀ i : ℤ, 0 ≤ i → i ≤ 2 → A (a + i)) ∧
  (∀ i : ℤ, 0 ≤ i → i ≤ 2 → B (b + i)) ∧
  (∀ i : ℤ, -4 ≤ i → i ≤ -2 → C (-a - b + i))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p189 {A B C : ℤ → Prop} {a b : ℤ}
    (h : CubicSeed A B C a b) (ha : A (a + 3)) (hb : B (b + 3))
    (hc : C (-a - b - 5)) :
    CubicSeed A B C (a + 1) b ∧ CubicSeed A B C a (b + 1) := by
  have nextLabel (P : ℤ → Prop) (s : ℤ)
      (hp : ∀ i : ℤ, 0 ≤ i → i ≤ 2 → P (s + i)) (he : P (s + 3)) :
      ∀ i : ℤ, 0 ≤ i → i ≤ 2 → P (s + 1 + i) := by
    intro i hi hlo
    by_cases h2 : i = 2
    · convert he using 1; omega
    · convert hp (1 + i) (by omega) (by omega) using 1; omega
  have nextC : ∀ i : ℤ, -4 ≤ i → i ≤ -2 → C (-a - b - 1 + i) := by
    intro i hlo hhi
    by_cases h4 : i = -4
    · convert hc using 1; omega
    · convert h.2.2 (i - 1) (by omega) (by omega) using 1; omega
  refine ⟨⟨nextLabel A a h.1 ha, h.2.1, ?_⟩, ⟨h.1, nextLabel B b h.2.1 hb, ?_⟩⟩
  · intro i hlo hhi
    convert nextC i hlo hhi using 1; omega
  · intro i hlo hhi
    convert nextC i hlo hhi using 1; omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p317 {A B C : ℤ → Prop} (N : ℕ)
    (hseed : CubicSeed A B C 0 0)
    (hstep : ∀ a b : ℕ, a + b < N → CubicSeed A B C a b →
      A ((a : ℤ) + 3) ∧ B ((b : ℤ) + 3) ∧ C (-(a : ℤ) - b - 5)) :
    ∀ k : ℕ, k ≤ N → CubicSeed A B C k 0 ∧ CubicSeed A B C 0 k := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨hseed, hseed⟩
  | succ k ih =>
    intro hk
    obtain ⟨hA, hB⟩ := ih (by omega)
    obtain ⟨ha, hb, hc⟩ := hstep k 0 (by omega) hA
    obtain ⟨ha', hb', hc'⟩ := hstep 0 k (by omega) hB
    exact ⟨by simpa using (p189 hA ha hb hc).1,
      by simpa using (p189 hB ha' hb' hc').2⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure p53 where
  label : Fin 3 → Fin 3 → Fin 3 × ℤ
  distinct : Function.Injective (fun ij : Fin 3 × Fin 3 => label ij.1 ij.2)
  rowColors : ∀ i, Function.Injective (fun j => (label i j).1)
  columnColors : ∀ j, Function.Injective (fun i => (label i j).1)
  rowSum : ∀ i, (∑ j, (label i j).2) = 0
  columnSum : ∀ j, (∑ i, (label i j).2) = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p53.translate (G : p53) (t : Fin 3 → ℤ)
    (ht : (∑ i, t i) = 0) : p53 where
  label i j := ((G.label i j).1, t (G.label i j).1 + (G.label i j).2)
  distinct := by
    intro a b h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    dsimp only at h₁ h₂
    rw [h₁] at h₂
    exact G.distinct (Prod.ext h₁ (add_left_cancel h₂))
  rowColors := G.rowColors
  columnColors := G.columnColors
  rowSum i := by
    change (∑ j : Fin 3, (t (G.label i j).1 + (G.label i j).2)) = 0
    let e := Equiv.ofBijective _ ⟨G.rowColors i, Finite.surjective_of_injective (G.rowColors i)⟩
    rw [Finset.sum_add_distrib, G.rowSum, add_zero]
    exact (Equiv.sum_comp e t).trans ht
  columnSum j := by
    change (∑ i : Fin 3, (t (G.label i j).1 + (G.label i j).2)) = 0
    let e := Equiv.ofBijective _ ⟨G.columnColors j, Finite.surjective_of_injective (G.columnColors j)⟩
    rw [Finset.sum_add_distrib, G.columnSum, add_zero]
    exact (Equiv.sum_comp e t).trans ht
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p20 : Fin 3 → Fin 3 → Fin 3 → Fin 3 × ℤ :=
  ![
    ![![(0, 1), (2, -2), (1, 1)], ![(1, 2), (0, 2), (2, -4)], ![(2, -3), (1, 0), (0, 3)]],
    ![![(2, -2), (1, 2), (0, 0)], ![(1, 1), (0, 2), (2, -3)], ![(0, 1), (2, -4), (1, 3)]],
    ![![(0, 0), (2, -2), (1, 2)], ![(2, -3), (1, 0), (0, 3)], ![(1, 3), (0, 2), (2, -5)]]
  ]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p387 (k : Fin 3) : p53 where
  label := p20 k
  distinct :=
    (show ∀ k (a b : Fin 3 × Fin 3), p20 k a.1 a.2 = p20 k b.1 b.2 → a = b
      by decide) k
  rowColors :=
    (show ∀ k i j l, (p20 k i j).1 = (p20 k i l).1 → j = l
      by decide) k
  columnColors :=
    (show ∀ k j i l, (p20 k i j).1 = (p20 k l j).1 → i = l
      by decide) k
  rowSum := (show ∀ k i, (∑ j, (p20 k i j).2) = 0 by decide) k
  columnSum := (show ∀ k j, (∑ i, (p20 k i j).2) = 0 by decide) k
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p133 (a b : ℤ) (k : Fin 3) : p53 :=
  (p387 k).translate ![a, b, -a-b] (by simp [Fin.sum_univ_three])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p312 {a b N : ℕ} (h : a + b ≤ N) (k i j : Fin 3) :
    ((p133 a b k).label i j).2 ∈ Set.Icc (-(N : ℤ) - 5) ((N : ℤ) + 5) := by
  have hs : ∀ k i j : Fin 3, -5 ≤ (p20 k i j).2 ∧ (p20 k i j).2 ≤ 3 := by decide
  have ht (l : Fin 3) : -(N : ℤ) ≤ ![(a : ℤ), (b : ℤ), -(a : ℤ) - b] l ∧
      ![(a : ℤ), (b : ℤ), -(a : ℤ) - b] l ≤ (N : ℤ) := by
    fin_cases l <;> simp <;> omega
  obtain ⟨hlo, hhi⟩ := hs k i j
  obtain ⟨htlo, hthi⟩ := ht (p20 k i j).1
  change -(N : ℤ) - 5 ≤ ![(a : ℤ), (b : ℤ), -(a : ℤ) - b] (p20 k i j).1 +
      (p20 k i j).2 ∧
    ![(a : ℤ), (b : ℤ), -(a : ℤ) - b] (p20 k i j).1 +
      (p20 k i j).2 ≤ (N : ℤ) + 5
  constructor <;> omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p118 (P : Fin 3 × ℤ → Prop) (G : p53) : Prop :=
  (∀ i j, i ≠ 2 ∨ j ≠ 2 → P (G.label i j)) → P (G.label 2 2)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p315 {A B C : ℤ → Prop} {a b : ℤ}
    (h : CubicSeed A B C a b)
    (hgrid : ∀ k, p118 (fun p => ![A, B, C] p.1 p.2) (p133 a b k)) :
    A (a + 3) ∧ B (b + 3) ∧ C (-a - b - 5) := by
  have ha : A (a + 3) := by
    apply hgrid 0
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact h.1 1 (by decide) (by decide)
    · exact h.2.2 (-2) (by decide) (by decide)
    · exact h.2.1 1 (by decide) (by decide)
    · exact h.2.1 2 (by decide) (by decide)
    · exact h.1 2 (by decide) (by decide)
    · exact h.2.2 (-4) (by decide) (by decide)
    · exact h.2.2 (-3) (by decide) (by decide)
    · exact h.2.1 0 (by decide) (by decide)
    · exact False.elim (hij.elim (fun h => h rfl) (fun h => h rfl))
  have hb : B (b + 3) := by
    apply hgrid 1
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact h.2.2 (-2) (by decide) (by decide)
    · exact h.2.1 2 (by decide) (by decide)
    · exact h.1 0 (by decide) (by decide)
    · exact h.2.1 1 (by decide) (by decide)
    · exact h.1 2 (by decide) (by decide)
    · exact h.2.2 (-3) (by decide) (by decide)
    · exact h.1 1 (by decide) (by decide)
    · exact h.2.2 (-4) (by decide) (by decide)
    · exact False.elim (hij.elim (fun h => h rfl) (fun h => h rfl))
  refine ⟨ha, hb, ?_⟩
  apply hgrid 2
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact h.1 0 (by decide) (by decide)
  · exact h.2.2 (-2) (by decide) (by decide)
  · exact h.2.1 2 (by decide) (by decide)
  · exact h.2.2 (-3) (by decide) (by decide)
  · exact h.2.1 0 (by decide) (by decide)
  · exact ha
  · exact hb
  · exact h.1 2 (by decide) (by decide)
  · exact False.elim (hij.elim (fun h => h rfl) (fun h => h rfl))
end H3ElekesSzabo
namespace H3ElekesSzabo
open MvPolynomial Finset
open scoped Polynomial
variable {K : Type*} [Field K]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p331 {p q : K[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) (hq : q.natDegree = d) (hq₀ : q ≠ 0) (hd : 0 < d)
    (S : Finset K) (hS : d ≤ S.card)
    (hz : ∀ x ∈ S, p.eval x = 0 ∧ q.eval x = 0) :
    ∃ c : K, p = Polynomial.C c * q := by
  let c := p.coeff d / q.coeff d
  have hc : q.coeff d ≠ 0 := by
    rw [← hq, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hq₀
  have hh : (p - Polynomial.C c * q).coeff d = 0 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, div_mul_cancel₀ _ hc, sub_self]
  have hdeg : (p - Polynomial.C c * q).natDegree ≤ d := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le hp ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans_eq hq
  have hcard : (p - Polynomial.C c * q).natDegree < S.card :=
    (Polynomial.natDegree_le_pred hdeg hh).trans_lt (by omega)
  have hz₀ := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero'
    (p - Polynomial.C c * q) S (fun x hx => by simp [(hz x hx).1, (hz x hx).2]) hcard
  exact ⟨c, sub_eq_zero.mp hz₀⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p4 (l : K × K) (x : K) : K := l.1 * x + l.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable def graphLine (l : K × K) : MvPolynomial (Fin 2) K :=
  X 1 - (C l.2 + C l.1 * X 0)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable def p9 (l : K × K) :
    MvPolynomial (Fin 2) K →ₐ[K] K[X] :=
  MvPolynomial.aeval ![Polynomial.X, p7 l.2 l.1]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p106 (l : K × K) (f : MvPolynomial (Fin 2) K) :
    p9 l f = p37 f ![0, l.2] ![1, l.1] := by
  unfold p9 p37
  congr 2
  funext i
  fin_cases i
  · simp [p7]
  · rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p77 (l : K × K) (f : MvPolynomial (Fin 2) K) (x : K) :
    (p9 l f).eval x = MvPolynomial.eval ![x, p4 l x] f := by
  rw [p106, ← Polynomial.eval₂_id, p205, MvPolynomial.eval₂_id]
  have h : (fun i : Fin 2 => (RingHom.id K) (![0, l.2] i) +
      (RingHom.id K) (![1, l.1] i) * x) = ![x, p4 l x] := by
    funext i
    fin_cases i
    · simp
    · simp [p4, add_comm]
  rw [h]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p62 (l : K × K) (p : Fin 2 → K) :
    MvPolynomial.eval p (graphLine l) = p 1 - p4 l (p 0) := by
  simp [graphLine, p4, add_comm]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p80 (l : K × K) : (graphLine l).totalDegree = 1 := by
  have hle : (graphLine l).totalDegree ≤ 1 := by
    unfold graphLine
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have h₀ : graphLine l ≠ 0 := by
    intro h
    have e := congrArg (MvPolynomial.eval (![0, l.2 + 1] : Fin 2 → K)) h
    simp [p62, p4] at e
  have h₁ : ¬ IsUnit (graphLine l) := by
    intro hu
    exact ((hu.map (MvPolynomial.eval ![0, l.2])).ne_zero)
      (by simp [p62, p4])
  by_contra! h
  have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (show (graphLine l).totalDegree = 0 by omega)
  have hc₀ : (graphLine l).coeff 0 ≠ 0 := by
    intro e
    exact h₀ (hc.trans (by rw [e, map_zero]))
  exact h₁ (hc ▸ (isUnit_iff_ne_zero.mpr hc₀).map MvPolynomial.C)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p224 (l : K × K) : Irreducible (graphLine l) := by
  apply MvPolynomial.irreducible_of_totalDegree_eq_one (p80 l)
  intro c h
  apply isUnit_iff_ne_zero.mpr
  intro hc
  have hzero : graphLine l = 0 := by
    ext i
    exact zero_dvd_iff.mp (hc ▸ h i)
  simpa [hzero] using p80 l
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p401 (l : K × K) (f : MvPolynomial (Fin 2) K)
    (h : p9 l f = 0) : graphLine l ∣ f := by
  let a : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
    MvPolynomial.aeval ![X 0, C l.2 + C l.1 * X 0]
  let lift : K[X] →+* MvPolynomial (Fin 2) K :=
    Polynomial.eval₂RingHom MvPolynomial.C (X 0)
  have hcomp : lift.comp (p9 l).toRingHom = a.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [a, p9, lift, Polynomial.algebraMap_eq]
    · intro i
      fin_cases i <;> simp [a, lift, p9, p7]
  have ha : a f = 0 := by
    have e := RingHom.congr_fun hcomp f
    simpa [h] using e.symm
  have hdiv : graphLine l ∣ f - a f := by
    clear h ha
    induction f using MvPolynomial.induction_on with
    | C c => simp [a]
    | add p q hp hq =>
        rw [map_add, add_sub_add_comm]
        exact dvd_add hp hq
    | mul_X p i hp =>
        have hi : graphLine l ∣ X i - a (X i) := by
          fin_cases i <;> simp [graphLine, a]
        rw [map_mul, show p * X i - a p * a (X i) =
          (p - a p) * X i + a p * (X i - a (X i)) by ring]
        exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hi _)
  simpa [ha] using hdiv
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p105 (l : K × K) (f : MvPolynomial (Fin 2) K) :
    (p9 l f).natDegree ≤ f.totalDegree := by
  rw [p106]
  exact p236 _ _ _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p225 (l m : K × K)
    (hslope : l.1 = m.1) (f : MvPolynomial (Fin 2) K) (d : ℕ) (hd : f.totalDegree ≤ d) :
    (p9 l f).coeff d = (p9 m f).coeff d := by
  rcases hd.lt_or_eq with hlt | he
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((p105 l f).trans_lt hlt),
      Polynomial.coeff_eq_zero_of_natDegree_lt ((p105 m f).trans_lt hlt)]
  · rw [← he, p106, p106,
      p124, p124, hslope]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
structure p60 (K : Type*) [Field K] where
  row : Fin 3 → K × K
  column : Fin 3 → K × K
  abscissa : Fin 3 → Fin 3 → K
  meet : ∀ i j, p4 (row i) (abscissa i j) = p4 (column j) (abscissa i j)
  crossSlope : ∀ i j, (row i).1 ≠ (column j).1
  distinct : Function.Injective (fun ij : Fin 3 × Fin 3 =>
    (abscissa ij.1 ij.2, p4 (row ij.1) (abscissa ij.1 ij.2)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p60.point (G : p60 K) (i j : Fin 3) : Fin 2 → K :=
  ![G.abscissa i j, p4 (G.row i) (G.abscissa i j)]
namespace p60
variable (G : p60 K)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem unique_abscissa (i j : Fin 3) (x : K)
    (hx : p4 (G.row i) x = p4 (G.column j) x) :
    x = G.abscissa i j := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr (G.crossSlope i j))
  have hm := G.meet i j
  dsimp only [p4] at hx hm
  linear_combination hx - hm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem abscissa_injective (i : Fin 3) : Function.Injective (G.abscissa i) := by
  intro j k h
  have hij : (i, j) = (i, k) := G.distinct (Prod.ext h (congrArg (p4 (G.row i)) h))
  exact congrArg Prod.snd hij
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem row_nonzero_at_other_row {i i' : Fin 3} (hne : i ≠ i') (j : Fin 3) :
    MvPolynomial.eval (G.point i' j) (graphLine (G.row i)) ≠ 0 := by
  intro h
  have he : p4 (G.row i') (G.abscissa i' j) = p4 (G.row i) (G.abscissa i' j) :=
    sub_eq_zero.mp (by simpa [p62, point] using h)
  have hx := G.unique_abscissa i j _ (he.symm.trans (G.meet i' j))
  have hp : (i', j) = (i, j) := G.distinct
    (Prod.ext hx (he.trans (congrArg (p4 (G.row i)) hx)))
  exact hne (congrArg Prod.fst hp).symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable def columnProduct : MvPolynomial (Fin 2) K := ∏ j, graphLine (G.column j)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem columnProduct_degree : G.columnProduct.totalDegree ≤ 3 := by
  unfold columnProduct
  exact (MvPolynomial.totalDegree_finsetProd _ _).trans (by simp [p80])
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem columnProduct_zero (i j : Fin 3) : MvPolynomial.eval (G.point i j) G.columnProduct = 0 := by
  unfold columnProduct
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simpa [p62, point] using sub_eq_zero.mpr (G.meet i j)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p403 (l m : K × K) :
    p9 l (graphLine m) = p7 (l.2 - m.2) (l.1 - m.1) := by
  simp [p9, graphLine, p7, Polynomial.algebraMap_eq]
  ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem section_columnProduct_degree (i : Fin 3) :
    (p9 (G.row i) G.columnProduct).natDegree = 3 := by
  have hdeg (j : Fin 3) :
      (p9 (G.row i) (graphLine (G.column j))).natDegree = 1 := by
    rw [p403]
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · unfold p7
      exact (Polynomial.natDegree_add_le_of_le (m := 0) (by simp)
        ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)).trans (by simp)
    · simp [p7, sub_ne_zero.mpr (G.crossSlope i j)]
  unfold columnProduct
  rw [map_prod, Polynomial.natDegree_prod]
  · simp [hdeg]
  · intro j _ h
    have h' := hdeg j
    simp [h] at h'
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem two_full_rows_same_scale (f : MvPolynomial (Fin 2) K) (hf : f.totalDegree ≤ 3)
    (hzero : ∀ i j, i ≠ 2 ∨ j ≠ 2 → MvPolynomial.eval (G.point i j) f = 0) :
    ∃ c : K, ∀ i : Fin 3, i ≠ 2 →
      p9 (G.row i) f = Polynomial.C c * p9 (G.row i) G.columnProduct := by
  classical
  have propRow (i : Fin 3) (hi : i ≠ 2) :
      ∃ c : K, p9 (G.row i) f =
        Polynomial.C c * p9 (G.row i) G.columnProduct := by
    let S := Finset.univ.image (G.abscissa i)
    have hcard : S.card = 3 := by simp [S, Finset.card_image_of_injective _ (G.abscissa_injective i)]
    have hn : p9 (G.row i) G.columnProduct ≠ 0 := by
      intro h
      have hd := G.section_columnProduct_degree i
      simp [h] at hd
    refine p331 ((p105 _ f).trans hf)
      (G.section_columnProduct_degree i) hn (by omega) S hcard.ge ?_
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    simp only [p77]
    exact ⟨hzero i j (Or.inl hi), G.columnProduct_zero i j⟩
  obtain ⟨c₀, hc₀⟩ := propRow 0 (by decide)
  obtain ⟨c₁, hc₁⟩ := propRow 1 (by decide)
  have he : c₀ = c₁ := by
    by_cases h : (G.row 0).1 = (G.row 1).1
    · have hf3 := p225 _ _ h f 3 hf
      have hb3 := p225 _ _ h G.columnProduct 3 G.columnProduct_degree
      have hn : (p9 (G.row 1) G.columnProduct).coeff 3 ≠ 0 := by
        have hd := G.section_columnProduct_degree 1
        have hn' : p9 (G.row 1) G.columnProduct ≠ 0 := by
          intro h
          simp [h] at hd
        simpa only [← Polynomial.coeff_natDegree, hd] using Polynomial.leadingCoeff_ne_zero.mpr hn'
      have e₀ := congrArg (fun p : K[X] => p.coeff 3) hc₀
      have e₁ := congrArg (fun p : K[X] => p.coeff 3) hc₁
      simp only [Polynomial.coeff_C_mul] at e₀ e₁
      apply mul_right_cancel₀ hn
      calc
        _ = (p9 (G.row 0) f).coeff 3 := by rw [e₀, hb3]
        _ = (p9 (G.row 1) f).coeff 3 := hf3
        _ = _ := e₁
    · let x := ((G.row 1).2 - (G.row 0).2) / ((G.row 0).1 - (G.row 1).1)
      let p : Fin 2 → K := ![x, p4 (G.row 0) x]
      have hx : p4 (G.row 0) x = p4 (G.row 1) x := by
        have hx' := div_mul_cancel₀ ((G.row 1).2 - (G.row 0).2) (sub_ne_zero.mpr h)
        dsimp only [p4]
        change x * ((G.row 0).1 - (G.row 1).1) = (G.row 1).2 - (G.row 0).2 at hx'
        linear_combination hx'
      have hn : MvPolynomial.eval p G.columnProduct ≠ 0 := by
        rw [columnProduct, map_prod]
        apply Finset.prod_ne_zero_iff.mpr
        intro j _ hj
        have hz : p4 (G.row 0) x = p4 (G.column j) x :=
          sub_eq_zero.mp (by simpa [p62, p] using hj)
        have ha := G.unique_abscissa 0 j x hz
        have hb := G.unique_abscissa 1 j x (hx.symm.trans hz)
        have he' : ((0, j) : Fin 3 × Fin 3) = (1, j) :=
          G.distinct (Prod.ext (ha.symm.trans hb)
            ((congrArg (p4 (G.row 0)) ha.symm).trans
              (hx.trans (congrArg (p4 (G.row 1)) hb))))
        exact (by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.fst he')
      have e₀ : MvPolynomial.eval p f = c₀ * MvPolynomial.eval p G.columnProduct := by
        have eq := congrArg (Polynomial.eval x) hc₀
        simpa [Polynomial.eval_mul, p77, p] using eq
      have e₁ : MvPolynomial.eval p f = c₁ * MvPolynomial.eval p G.columnProduct := by
        have eq := congrArg (Polynomial.eval x) hc₁
        simpa [Polynomial.eval_mul, p77, p, ← hx] using eq
      exact mul_right_cancel₀ hn (e₀.symm.trans e₁)
  refine ⟨c₀, ?_⟩
  intro i hi
  fin_cases i
  · exact hc₀
  · exact he.symm ▸ hc₁
  · exact False.elim (hi rfl)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem ninth_of_eight (f : MvPolynomial (Fin 2) K) (hf : f.totalDegree ≤ 3)
    (hzero : ∀ i j, i ≠ 2 ∨ j ≠ 2 → MvPolynomial.eval (G.point i j) f = 0) :
    MvPolynomial.eval (G.point 2 2) f = 0 := by
  classical
  obtain ⟨c, hc⟩ := G.two_full_rows_same_scale f hf hzero
  let D := f - C c * G.columnProduct
  have hd : D.totalDegree ≤ 3 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le hf ?_)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using G.columnProduct_degree)
  have hD (i : Fin 3) (hi : i ≠ 2) : graphLine (G.row i) ∣ D := by
    apply p401
    simp [D, hc i hi, Polynomial.algebraMap_eq]
  obtain ⟨R, hR⟩ := hD 0 (by decide)
  have hndvd : ¬ graphLine (G.row 1) ∣ graphLine (G.row 0) := by
    intro h
    have hz := map_dvd (MvPolynomial.eval (G.point 1 0)) h
    have hz' : MvPolynomial.eval (G.point 1 0) (graphLine (G.row 1)) = 0 := by
      simp [p62, point]
    rw [hz', zero_dvd_iff] at hz
    exact G.row_nonzero_at_other_row (by decide : (0 : Fin 3) ≠ 1) 0 hz
  have hp : Prime (graphLine (G.row 1)) := (p224 _).prime
  obtain ⟨Q, hQ⟩ := (hp.dvd_mul.mp (hR ▸ hD 1 (by decide))).resolve_left hndvd
  have hform : D = graphLine (G.row 0) * (graphLine (G.row 1) * Q) := by rw [hR, hQ]
  have hq : Q.totalDegree ≤ 1 := by
    by_cases h : Q = 0
    · simp [h]
    · have hu (i : Fin 3) : graphLine (G.row i) ≠ 0 := (p224 _).ne_zero
      rw [hform, MvPolynomial.totalDegree_mul_of_isDomain (hu 0) (mul_ne_zero (hu 1) h),
        MvPolynomial.totalDegree_mul_of_isDomain (hu 1) h, p80, p80] at hd
      omega
  have hknown (j : Fin 3) (hj : j ≠ 2) : (p9 (G.row 2) Q).eval (G.abscissa 2 j) = 0 := by
    rw [p77]
    have he : MvPolynomial.eval (G.point 2 j) D = 0 := by
      simp [D, hzero _ _ (Or.inr hj), G.columnProduct_zero _ _]
    rw [hform, map_mul, map_mul] at he
    have hz := (mul_eq_zero.mp he).resolve_left (G.row_nonzero_at_other_row (by decide) j)
    exact (mul_eq_zero.mp hz).resolve_left (G.row_nonzero_at_other_row (by decide) j)
  have hsection : p9 (G.row 2) Q = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
      {G.abscissa 2 0, G.abscissa 2 1}
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hknown 0 (by decide)
      · exact hknown 1 (by decide)
    · have hne := (G.abscissa_injective 2).ne (show (0 : Fin 3) ≠ 1 by decide)
      rw [Finset.card_insert_of_notMem (by simpa using hne), Finset.card_singleton]
      exact ((p105 _ _).trans hq).trans_lt (by decide)
  have hz : MvPolynomial.eval (G.point 2 2) Q = 0 := by
    have e := congrArg (Polynomial.eval (G.abscissa 2 2)) hsection
    simpa [point, p77] using e
  have hDz : MvPolynomial.eval (G.point 2 2) D = 0 := by simp [hform, hz]
  simpa [D, G.columnProduct_zero _ _] using hDz
end p60
end H3ElekesSzabo
namespace H3ElekesSzabo
open MvPolynomial Finset
open scoped BigOperators
variable {K : Type*} [Field K]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p15 (l : K × K) (p : Fin 2 → K) : Prop :=
  p4 l (p 0) = p 1
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p49 (p : (Fin 3 × ℤ) → Fin 2 → K) (L : Set (Fin 3 × ℤ)) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, a.1 ≠ b.1 → a.1 ≠ c.1 → b.1 ≠ c.1 →
    ((∃ l, p15 l (p a) ∧ p15 l (p b) ∧ p15 l (p c)) ↔
      a.2 + b.2 + c.2 = 0)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p151 {p : (Fin 3 × ℤ) → Fin 2 → K} {L : Set (Fin 3 × ℤ)}
    (h : p49 p L) (f : Fin 3 → Fin 3 × ℤ)
    (hm : ∀ i, f i ∈ L) (hi : Function.Injective fun i => (f i).1) :
    (∃ l, ∀ i, p15 l (p (f i))) ↔ (∑ i, (f i).2) = 0 := by
  rw [Fin.sum_univ_three]
  refine Iff.trans ?_ (h _ (hm 0) _ (hm 1) _ (hm 2)
    (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide)))
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨l, hl 0, hl 1, hl 2⟩
  · rintro ⟨l, h₀, h₁, h₂⟩
    refine ⟨l, ?_⟩
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p398 {p : (Fin 3 × ℤ) → Fin 2 → K} {L : Set (Fin 3 × ℤ)}
    (h : p49 p L) (hsep : Set.InjOn (fun a => p a 0) L)
    (G : p53) (hm : ∀ i j, G.label i j ∈ L)
    (f : MvPolynomial (Fin 2) K) (hf : f.totalDegree ≤ 3) :
    p118 (fun a => MvPolynomial.eval (p a) f = 0) G := by
  classical
  have hr (i : Fin 3) : ∃ l, ∀ j, p15 l (p (G.label i j)) :=
    (p151 h _ (hm i) (G.rowColors i)).mpr (G.rowSum i)
  have hc (j : Fin 3) : ∃ l, ∀ i, p15 l (p (G.label i j)) :=
    (p151 h _ (fun i => hm i j) (G.columnColors j)).mpr (G.columnSum j)
  choose row hrow using hr
  choose col hcol using hc
  have hcross (i j : Fin 3) : (row i).1 ≠ (col j).1 := by
    intro hs
    have he : row i = col j := by
      apply Prod.ext hs
      have hmatch := (hrow i j).trans (hcol j i).symm
      simpa only [p4, hs, add_right_inj] using hmatch
    let i' : Fin 3 := if i = 0 then 1 else 0
    have hi' : i' ≠ i := by
      dsimp [i']
      split_ifs with hi
      · simp [hi]
      · exact Ne.symm hi
    let v := G.label i' j
    obtain ⟨j', hj'⟩ := Finite.surjective_of_injective (G.rowColors i) v.1
    let labels := fun k : Fin 3 => if k = j' then v else G.label i k
    have hcolors (k : Fin 3) : (labels k).1 = (G.label i k).1 := by
      by_cases hk : k = j'
      · subst k
        simpa [labels] using hj'.symm
      · simp [labels, hk]
    have hli : Function.Injective (fun k => (labels k).1) := by
      intro u w h
      exact G.rowColors i ((hcolors u).symm.trans (h.trans (hcolors w)))
    have hlm (k : Fin 3) : labels k ∈ L := by
      by_cases hk : k = j'
      · simpa [labels, hk, v] using hm i' j
      · simpa [labels, hk] using hm i k
    have hl (k : Fin 3) : p15 (row i) (p (labels k)) := by
      by_cases hk : k = j'
      · simpa [labels, hk, he, v] using hcol j i'
      · simpa [labels, hk] using hrow i k
    have hadd := (p151 h labels hlm hli).mp ⟨row i, hl⟩
    have hsub : (∑ k, ((labels k).2 - (G.label i k).2)) = 0 := by
      rw [Finset.sum_sub_distrib, hadd, G.rowSum, sub_self]
    rw [Finset.sum_eq_single j'] at hsub
    · have hv : v.2 = (G.label i j').2 := sub_eq_zero.mp (by simpa [labels] using hsub)
      have hidx : (i', j) = (i, j') := G.distinct (Prod.ext hj'.symm hv)
      exact hi' (congrArg Prod.fst hidx)
    · intro k _ hk
      simp [labels, hk]
    · simp
  let grid : p60 K := {
    row := row
    column := col
    abscissa := fun i j => p (G.label i j) 0
    meet := fun i j => (hrow i j).trans (hcol j i).symm
    crossSlope := hcross
    distinct := by
      intro i j hij
      exact G.distinct (hsep (hm i.1 i.2) (hm j.1 j.2) (congrArg Prod.fst hij)) }
  have hpoint (i j : Fin 3) : grid.point i j = p (G.label i j) := by
    funext k
    fin_cases k
    · rfl
    · exact hrow i j
  intro hzero
  rw [← hpoint]
  exact grid.ninth_of_eight f hf (fun i j hij => hpoint i j |>.symm ▸ hzero i j hij)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p11 (n : ℕ) : Set (Fin 3 × ℤ) :=
  {a | a.2 ∈ Set.Icc (-(n : ℤ) - 5) ((n : ℤ) + 5)}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p316 {d n : ℕ} (hlarge : (d + 3) * max d 3 * d < n)
    (p : (Fin 3 × ℤ) → Fin 2 → K)
    (hchart : p49 p (p11 n))
    (hsep : Set.InjOn (fun a => p a 0) (p11 n))
    (G : Fin 3 → MvPolynomial (Fin 2) K)
    (hirr : ∀ i, Irreducible (G i)) (hd : ∀ i, (G i).totalDegree ≤ d)
    (hcurve : ∀ a ∈ p11 n, MvPolynomial.eval (p a) (G a.1) = 0) :
    ∃ f : MvPolynomial (Fin 2) K, f ≠ 0 ∧ f.totalDegree ≤ 3 ∧ ∀ i, G i ∣ f := by
  classical
  let seeds : Fin 9 → Fin 3 × ℤ :=
    ![(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, -4), (2, -3), (2, -2)]
  obtain ⟨f, hf₀, hf₃, hfseed⟩ := p357 (p ∘ seeds)
  let A (v : ℤ) : Prop := MvPolynomial.eval (p (0, v)) f = 0
  let B (v : ℤ) : Prop := MvPolynomial.eval (p (1, v)) f = 0
  let C (v : ℤ) : Prop := MvPolynomial.eval (p (2, v)) f = 0
  have seed : CubicSeed A B C 0 0 := by
    refine ⟨?_, ?_, ?_⟩
    · intro v hv hv'
      interval_cases v
      · exact hfseed 0
      · exact hfseed 1
      · exact hfseed 2
    · intro v hv hv'
      interval_cases v
      · exact hfseed 3
      · exact hfseed 4
      · exact hfseed 5
    · intro v hv hv'
      interval_cases v
      · exact hfseed 6
      · exact hfseed 7
      · exact hfseed 8
  have hP (a : Fin 3 × ℤ) : ![A, B, C] a.1 a.2 = (MvPolynomial.eval (p a) f = 0) := by
    obtain ⟨i, v⟩ := a
    fin_cases i <;> rfl
  have run := p317 n seed (fun a b hab hseed => p315 hseed
    (fun k => by
      simp only [p118, hP]
      exact p398 hchart hsep (p133 a b k)
        (fun i j => p312 hab.le k i j) f hf₃))
  let label (i : Fin 3) (k : ℕ) : Fin 3 × ℤ := (i, if i = 2 then -(k : ℤ) - 4 else k)
  have hmem (i : Fin 3) {k : ℕ} (hk : k ≤ n) : label i k ∈ p11 n := by
    simp only [label, p11, Set.mem_ofPred_eq, Set.mem_Icc]
    split_ifs <;> constructor <;> omega
  have hzero (i : Fin 3) {k : ℕ} (hk : k ≤ n) : MvPolynomial.eval (p (label i k)) f = 0 := by
    obtain ⟨ha, hb⟩ := run k hk
    fin_cases i
    · simpa [label, A] using ha.1 0 le_rfl (by decide)
    · simpa [label, B] using hb.2.1 0 le_rfl (by decide)
    · simpa [label, C, sub_eq_add_neg] using ha.2.2 (-4) le_rfl (by decide)
  refine ⟨f, hf₀, hf₃, ?_⟩
  intro i
  by_contra hn
  let S := (Finset.range n).image (fun k => p (label i k))
  have hcard : S.card = n := by
    have hinj : Set.InjOn (fun k => p (label i k)) (Finset.range n : Set ℕ) := by
      intro a ha b hb h
      have ha' : a < n := Finset.mem_range.mp ha
      have hb' : b < n := Finset.mem_range.mp hb
      have e := hsep (hmem i ha'.le) (hmem i hb'.le) (congrFun h 0)
      have ev := congrArg Prod.snd e
      simp only [label] at ev
      split_ifs at ev <;> omega
    dsimp only [S]
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hc := p121 (hirr i) hn S (by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hq
    have hk' := (Finset.mem_range.mp hk).le
    exact ⟨hcurve _ (hmem i hk'), hzero i hk'⟩)
  rw [hcard] at hc
  have hb : (G i).totalDegree + f.totalDegree ≤ d + 3 := Nat.add_le_add (hd i) hf₃
  have hm := max_le_max (hd i) hf₃
  exact hlarge.not_ge (hc.trans (Nat.mul_le_mul (Nat.mul_le_mul hb hm) (hd i)))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p432 {d n : ℕ} (hlarge : (d + 3) * max d 3 * d < n)
    (p : (Fin 3 × ℤ) → Fin 2 → K)
    (hchart : p49 p (p11 n))
    (hsep : Set.InjOn (fun a => p a 0) (p11 n))
    (G : Fin 3 → MvPolynomial (Fin 2) K)
    (hirr : ∀ i, Irreducible (G i)) (hd : ∀ i, (G i).totalDegree ≤ d)
    (hmin : ∀ i, 2 ≤ (G i).totalDegree)
    (hcurve : ∀ a ∈ p11 n, MvPolynomial.eval (p a) (G a.1) = 0)
    (heligible : ¬ Associated (G 0) (G 1) ∨ 4 ≤ (G 0).totalDegree) : False := by
  obtain ⟨f, hf₀, hf₃, hdiv⟩ := p316 hlarge p hchart hsep G hirr hd hcurve
  rcases heligible with hn | h₄
  · obtain ⟨q, hq⟩ := hdiv 0
    have hndvd : ¬ G 1 ∣ G 0 := fun e => hn ((hirr 1).associated_of_dvd (hirr 0) e).symm
    obtain ⟨r, hr⟩ := ((hirr 1).prime.dvd_mul.mp (hq ▸ hdiv 1)).resolve_left hndvd
    have hprod : G 0 * G 1 ∣ f := ⟨r, by rw [hq, hr, mul_assoc]⟩
    have h := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hprod hf₀
    rw [MvPolynomial.totalDegree_mul_of_isDomain (hirr 0).ne_zero (hirr 1).ne_zero] at h
    have h₀ := hmin 0
    have h₁ := hmin 1
    omega
  · have h := MvPolynomial.totalDegree_le_of_dvd_of_isDomain (hdiv 0) hf₀
    omega
end H3ElekesSzabo
namespace H3ElekesSzabo
open AffineSubspace MvPolynomial
open scoped Affine Classical
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def RealSample (S : Finset (Fin 2 → ℂ)) : Prop :=
  ∀ p ∈ S, ∀ i, (p i).im = 0
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p454 {α : Type*} (S : Finset α) (f : α → Fin 2 → ℝ) :
    RealSample (S.image (fun p i => (f p i : ℂ))) := by
  intro p hp i
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
  exact Complex.ofReal_im _
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def H3Real : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    ∀ (G H I : MvPolynomial (Fin 2) ℂ),
      Irreducible G → Irreducible H → Irreducible I →
      2 ≤ G.totalDegree → 2 ≤ H.totalDegree → 2 ≤ I.totalDegree →
      G.totalDegree ≤ d → H.totalDegree ≤ d → I.totalDegree ≤ d →
      (¬ Associated G H ∨ 4 ≤ G.totalDegree) →
      ∀ (U V W : Finset (Fin 2 → ℂ)),
        U.card ≤ n → V.card ≤ n → W.card ≤ n →
        (∀ p ∈ U, eval p G = 0) → (∀ p ∈ V, eval p H = 0) →
        (∀ p ∈ W, eval p I = 0) →
        RealSample U → RealSample V → RealSample W →
        (((U ×ˢ (V ×ˢ W)).filter (fun t =>
          t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
          t.2.2 ∈ line[ℂ, t.1, t.2.1])).card : ℝ) ≤ ε * (n : ℝ) ^ 2
end H3ElekesSzabo
namespace H3ElekesSzabo
open MvPolynomial Finset
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p381
    {K σ V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (M : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → V) (d : ℕ)
    (hd : ∀ m ∈ M, m.sum (fun _ n => n) ≤ d) :
    ∃ Q : Finset (MvPolynomial σ K), (∀ q ∈ Q, q.totalDegree ≤ d) ∧
      ∀ x : σ → K, (∑ m ∈ M, (m.prod fun i n => x i ^ n) • c m) = 0 ↔
        ∀ q ∈ Q, MvPolynomial.eval x q = 0 := by
  classical
  let J := Module.Free.ChooseBasisIndex K V
  let b : Module.Basis J K V := Module.Free.chooseBasis K V
  let I : Finset J := M.biUnion (fun m => (b.repr (c m)).support)
  let q (j : J) : MvPolynomial σ K := ∑ m ∈ M, monomial m (b.repr (c m) j)
  refine ⟨I.image q, ?_, ?_⟩
  · intro p hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    exact MvPolynomial.totalDegree_finsetSum_le fun m hm =>
      (MvPolynomial.totalDegree_monomial_le _ _).trans (hd m hm)
  · intro x
    let w : V := ∑ m ∈ M, (m.prod fun i n => x i ^ n) • c m
    have heval (j : J) : MvPolynomial.eval x (q j) = b.repr w j := by
      simp [q, w, eval_monomial, mul_comm]
    change w = 0 ↔ _
    constructor
    · intro hw p hp
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
      simp [heval, hw]
    · intro h
      apply b.repr.injective
      ext j
      rw [map_zero, Finsupp.zero_apply, ← heval]
      by_cases hj : j ∈ I
      · exact h (q j) (Finset.mem_image_of_mem q hj)
      · have hz (m : σ →₀ ℕ) (hm : m ∈ M) : b.repr (c m) j = 0 :=
          Finsupp.notMem_support_iff.mp (fun hn => hj (Finset.mem_biUnion.mpr ⟨m, hm, hn⟩))
        simp only [q, map_sum, eval_monomial]
        exact Finset.sum_eq_zero fun m hm => by rw [hz m hm, zero_mul]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p380
    {K R σ : Type*} [Field K] [CommRing R] [Algebra K R]
    (f : R) (G : MvPolynomial σ R) :
    ∃ Q : Finset (MvPolynomial σ K), (∀ q ∈ Q, q.totalDegree ≤ G.totalDegree) ∧
      ∀ x : σ → K, f ∣ MvPolynomial.eval (fun i => algebraMap K R (x i)) G ↔
        ∀ q ∈ Q, MvPolynomial.eval x q = 0 := by
  let I : Ideal R := Ideal.span {f}
  let p : R →ₐ[K] R ⧸ I := Ideal.Quotient.mkₐ K I
  obtain ⟨Q, hd, hQ⟩ := p381 (K := K) G.support
    (fun m => p (G.coeff m)) G.totalDegree (fun _ hm => MvPolynomial.le_totalDegree hm)
  refine ⟨Q, hd, fun x => ?_⟩
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  change p (MvPolynomial.eval (fun i => algebraMap K R (x i)) G) = 0 ↔ _
  rw [← hQ x]
  suffices h : p (MvPolynomial.eval (fun i => algebraMap K R (x i)) G) =
      ∑ m ∈ G.support, (m.prod fun i n => x i ^ n) • p (G.coeff m) by rw [h]
  conv_lhs => rw [G.as_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.eval_monomial, map_mul, map_finsuppProd, Algebra.smul_def,
    map_finsuppProd, mul_comm]
  simp only [map_pow, AlgHom.commutes]
end H3ElekesSzabo
namespace Erdos101Incidence
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p110 (f g : Polynomial (Polynomial K)) (m n a b : ℕ)
    (hf : ∀ i, (f.coeff i).natDegree ≤ a) (hg : ∀ i, (g.coeff i).natDegree ≤ b) :
    (f.resultant g m n).natDegree ≤ m * b + n * a := by
  rw [Polynomial.resultant, Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  refine (Polynomial.natDegree_smul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  let B (j : Fin (m + n)) : ℕ := j.addCases (fun _ => b) (fun _ => a)
  calc
    _ ≤ ∑ j : Fin (m + n), B j := by
      apply Finset.sum_le_sum
      intro j _
      refine Fin.addCases ?_ ?_ j
      · intro i
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, B]
        split
        · exact hg _
        · simp
      · intro i
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, B]
        split
        · exact hf _
        · simp
    _ = _ := by simp [B, Fin.sum_univ_add]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p117 {σ : Type*}
    (f g : Polynomial (MvPolynomial σ K)) (m n a b : ℕ)
    (hf : ∀ i, (f.coeff i).totalDegree ≤ a) (hg : ∀ i, (g.coeff i).totalDegree ≤ b) :
    (f.resultant g m n).totalDegree ≤ m * b + n * a := by
  rw [Polynomial.resultant, Matrix.det_apply]
  apply (MvPolynomial.totalDegree_finsetSum _ _).trans
  refine Finset.sup_le_iff.mpr (fun τ _ => (MvPolynomial.totalDegree_smul_le _ _).trans ?_)
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  let B (j : Fin (m + n)) : ℕ := j.addCases (fun _ => b) (fun _ => a)
  calc
    _ ≤ ∑ j : Fin (m + n), B j := by
      apply Finset.sum_le_sum
      intro j _
      refine Fin.addCases ?_ ?_ j
      · intro i
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, B]
        split
        · exact hg _
        · simp
      · intro i
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, B]
        split
        · exact hf _
        · simp
    _ = _ := by simp [B, Fin.sum_univ_add]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p423 {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (f g : Polynomial A) {m n : ℕ}
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (hdeg : m ≠ 0 ∨ n ≠ 0)
    {y : B} (hF : f.eval₂ φ y = 0) (hG : g.eval₂ φ y = 0) :
    φ (f.resultant g m n) = 0 := by
  obtain ⟨p, q, _, _, h⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant f g hf hg hdeg
  have he := congrArg (Polynomial.eval₂RingHom φ y) h
  simpa only [map_add, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
    hF, hG, zero_mul, add_zero, eq_comm] using he
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p343 (f g : Polynomial (Polynomial K))
    {m n : ℕ} (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (hdeg : m ≠ 0 ∨ n ≠ 0)
    {x y : K} (hF : f.evalEval x y = 0) (hG : g.evalEval x y = 0) :
    (f.resultant g m n).eval x = 0 := by
  exact p423 (Polynomial.evalRingHom x) f g hf hg hdeg
    (Polynomial.eval₂_evalRingHom x ▸ hF) (Polynomial.eval₂_evalRingHom x ▸ hG)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p449 {A : Type*} [CommRing A] [IsDomain A]
    {f : Polynomial A} (hf : Irreducible f) (hd : f.natDegree ≠ 0) : f.IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  obtain ⟨q, heq⟩ := hr
  obtain h | h := hf.isUnit_or_isUnit heq
  · exact Polynomial.isUnit_C.mp h
  · exfalso
    apply hd
    rw [heq]
    have hle := Polynomial.natDegree_mul_le (p := Polynomial.C r) (q := q)
    simpa [Polynomial.natDegree_eq_zero_of_isUnit h] using hle
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p463 {A : Type*} [CommRing A] [IsDomain A] [IsGCDMonoid A]
    (f g : Polynomial A)
    (hf : Irreducible f) (hp : f.IsPrimitive) (hfg : ¬ f ∣ g) :
    f.resultant g ≠ 0 := by
  let L := FractionRing A
  let ι : A →+* L := algebraMap A L
  have hi : Function.Injective ι := IsFractionRing.injective _ _
  have hfi : Irreducible (f.map ι) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := L) hp).mp hf
  have hc : IsCoprime (f.map ι) (g.map ι) := by
    refine isCoprime_of_irreducible_dvd (fun h => hfi.ne_zero h.1) ?_
    intro p hp' hpf hpg
    have hd : f.map ι ∣ g.map ι := (hp'.associated_of_dvd hfi hpf).dvd'.trans hpg
    exact hfg (Polynomial.IsPrimitive.dvd_of_fraction_map_dvd_fraction_map (K := L) hp hd)
  intro hz
  have hr := Polynomial.resultant_ne_zero (f.map ι) (g.map ι) hc
  rw [Polynomial.natDegree_map_eq_of_injective hi,
    Polynomial.natDegree_map_eq_of_injective hi, Polynomial.resultant_map_map, hz, map_zero] at hr
  exact hr rfl
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p283 (f g : Polynomial (Polynomial K))
    (hf : Irreducible f) (hp : f.IsPrimitive)
    (hfg : ¬ f ∣ g) (hdeg : f.natDegree ≠ 0 ∨ g.natDegree ≠ 0)
    (a b : ℕ) (ha : ∀ i, (f.coeff i).natDegree ≤ a) (hb : ∀ i, (g.coeff i).natDegree ≤ b)
    (S : Finset (K × K)) (hs : Set.InjOn Prod.fst (S : Set (K × K)))
    (hz : ∀ p ∈ S, f.evalEval p.1 p.2 = 0 ∧ g.evalEval p.1 p.2 = 0) :
    S.card ≤ f.natDegree * b + g.natDegree * a := by
  classical
  have hres := p463 f g hf hp hfg
  have hsub : S.image Prod.fst ⊆ (f.resultant g).roots.toFinset := by
    intro x hx
    obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hF, hG⟩ := hz p hpS
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hres).mpr
      (p343 f g le_rfl le_rfl hdeg hF hG))
  calc
    S.card = (S.image Prod.fst).card := (Finset.card_image_of_injOn hs).symm
    _ ≤ (f.resultant g).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ (f.resultant g).roots.card := Multiset.toFinset_card_le _
    _ ≤ (f.resultant g).natDegree := Polynomial.card_roots' _
    _ ≤ _ := p110 f g _ _ a b ha hb
end Erdos101Incidence
namespace Erdos101Incidence
open Finset MvPolynomial
open scoped Classical
section Coordinates
variable {K : Type*} [Field K]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p365 [Infinite K] (S : Finset (Fin 2 → K)) :
    ∃ a : K, Set.InjOn (fun p : Fin 2 → K => p 0 + a * p 1) ↑S := by
  classical
  let bad := ((S ×ˢ S).filter (fun t => t.1 1 ≠ t.2 1)).image
    (fun t => (t.2 0 - t.1 0) / (t.1 1 - t.2 1))
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset bad
  refine ⟨a, fun p hp q hq he => ?_⟩
  change p 0 + a * p 1 = q 0 + a * q 1 at he
  by_cases h1 : p 1 = q 1
  · have h0 : p 0 = q 0 := by rw [h1] at he; exact add_right_cancel he
    funext i
    fin_cases i
    · exact h0
    · exact h1
  · exfalso
    apply ha
    refine Finset.mem_image.mpr ⟨(p, q), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, h1⟩
    · exact (div_eq_iff (sub_ne_zero.mpr h1)).mpr (by linear_combination -he)
end Coordinates
end Erdos101Incidence
namespace Erdos101Incidence
open Finset MvPolynomial
open scoped Classical
variable {K : Type*} [Field K]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev Biv (K : Type*) [CommRing K] := Polynomial (Polynomial K)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable abbrev p23 :
    MvPolynomial (Fin 2) K ≃ₐ[K] Biv K :=
  (Polynomial.Bivariate.equivMvPolynomial K).symm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable abbrev bivariate (F : MvPolynomial (Fin 2) K) : Biv K :=
  p23 F
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p173 (m : Fin 2 →₀ ℕ) (r : K) :
    bivariate (monomial m r) =
      Polynomial.monomial (m 1) (Polynomial.monomial (m 0) r) := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero (X i)),
    Fin.prod_univ_two]
  simp [bivariate, p23, ← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p38 (F : MvPolynomial (Fin 2) K) (x y : K) :
    (bivariate F).evalEval x y = eval ![x, y] F := by
  let e : MvPolynomial (Fin 2) K ≃ₐ[K] Biv K := p23
  have h : (Polynomial.aevalAeval x y).comp e.toAlgHom =
      MvPolynomial.aeval ![x, y] := by
    ext i
    fin_cases i <;> simp [e, p23]
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Polynomial.coe_aevalAeval_eq_evalEval,
    MvPolynomial.aeval_eq_eval, e, bivariate] using DFunLike.congr_fun h F
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p132 {F : MvPolynomial (Fin 2) K} {m : Fin 2 →₀ ℕ}
    (hm : m ∈ F.support) : m 0 + m 1 ≤ F.totalDegree := by
  simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using le_totalDegree hm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p153 (F : MvPolynomial (Fin 2) K) :
    (bivariate F).natDegree ≤ F.totalDegree := by
  have heq : bivariate F = ∑ m ∈ F.support, bivariate (monomial m (coeffLegacy m F)) :=
    (congrArg bivariate F.as_sum).trans (map_sum p23 _ _)
  rw [heq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun m hm => ?_)
  rw [p173]
  exact Polynomial.natDegree_monomial_le _ |>.trans (by have := p132 hm; omega)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p51 (F : MvPolynomial (Fin 2) K) (i : ℕ) :
    ((bivariate F).coeff i).natDegree ≤ F.totalDegree := by
  have heq : bivariate F = ∑ m ∈ F.support, bivariate (monomial m (coeffLegacy m F)) :=
    (congrArg bivariate F.as_sum).trans (map_sum p23 _ _)
  rw [heq, Polynomial.finsetSum_coeff]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun m hm => ?_)
  rw [p173, Polynomial.coeff_monomial]
  simp only [Finsupp.single_apply]
  split
  · exact Polynomial.natDegree_monomial_le _ |>.trans (by have := p132 hm; omega)
  · simp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p481 (F : MvPolynomial (Fin 2) K)
    (v : Fin 2 → MvPolynomial (Fin 2) K) (hv : ∀ i, (v i).totalDegree ≤ 1) :
    (aeval v F).totalDegree ≤ F.totalDegree := by
  nth_rewrite 1 [F.as_sum]
  rw [map_sum]
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le_iff.mpr
  intro m hm
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero (v i)), Fin.prod_univ_two]
  refine (totalDegree_mul _ _).trans ?_
  simp only [MvPolynomial.algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_mul _ _).trans ?_
  calc
    _ ≤ m 0 * (v 0).totalDegree + m 1 * (v 1).totalDegree :=
      Nat.add_le_add (totalDegree_pow _ _) (totalDegree_pow _ _)
    _ ≤ m 0 * 1 + m 1 * 1 := by gcongr <;> exact hv _
    _ ≤ _ := by simpa using p132 hm
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
noncomputable def p85 (a : K) :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom (aeval ![X 0 - C a * X 1, X 1]) (aeval ![X 0 + C a * X 1, X 1])
    (by ext i; fin_cases i <;> simp)
    (by ext i; fin_cases i <;> simp)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p346 (a : K) (F : MvPolynomial (Fin 2) K) (p : Fin 2 → K) :
    eval ![p 0 + a * p 1, p 1] (p85 a F) = eval p F := by
  change aeval ![p 0 + a * p 1, p 1] (aeval ![X 0 - C a * X 1, X 1] F) = aeval p F
  rw [MvPolynomial.comp_aeval_apply]
  have he : (fun i => aeval ![p 0 + a * p 1, p 1] (![X 0 - C a * X 1, X 1] i)) = p := by
    funext i
    fin_cases i <;> simp
  rw [he]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p259 (a : K) (F : MvPolynomial (Fin 2) K) :
    (p85 a F).totalDegree ≤ F.totalDegree := by
  apply p481
  intro i
  fin_cases i
  · have h := totalDegree_mul (C a : MvPolynomial (Fin 2) K) (X 1)
    exact (totalDegree_sub _ _).trans (max_le (by simp) (by simpa using h))
  · simp
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p288 [Infinite K] {F G : MvPolynomial (Fin 2) K}
    (hf : Irreducible F) (hfg : ¬ F ∣ G) (hg : 0 < G.totalDegree)
    (S : Finset (Fin 2 → K)) (hz : ∀ p ∈ S, eval p F = 0 ∧ eval p G = 0) :
    S.card ≤ 2 * F.totalDegree * G.totalDegree := by
  classical
  obtain ⟨a, ha⟩ := p365 S
  let coords (p : Fin 2 → K) : K × K := (p 0 + a * p 1, p 1)
  let T := S.image coords
  let F' := p85 a F
  let G' := p85 a G
  let f := bivariate F'
  let g := bivariate G'
  have hi : Set.InjOn coords (S : Set (Fin 2 → K)) :=
    fun p hp q hq h => ha hp hq (congrArg Prod.fst h)
  have ht : Set.InjOn Prod.fst (T : Set (K × K)) := by
    intro p hp q hq hpq
    obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hq
    exact congrArg coords (ha hp₀ hq₀ hpq)
  have hz' : ∀ p ∈ T, f.evalEval p.1 p.2 = 0 ∧ g.evalEval p.1 p.2 = 0 := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    simp only [f, g, F', G', coords, p38, p346]
    exact hz p hp
  rw [← Finset.card_image_of_injOn hi]
  change T.card ≤ _
  have hfi : Irreducible f :=
    (MulEquiv.irreducible_iff p23).mpr
      ((MulEquiv.irreducible_iff (p85 a)).mpr hf)
  have hfd := p259 a F
  have hgd := p259 a G
  by_cases hfdeg : f.natDegree = 0
  · have heq : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hfdeg
    have hf0 : f.coeff 0 ≠ 0 := by
      intro h
      exact hfi.ne_zero (by simpa [h] using heq)
    have hsub : T.image Prod.fst ⊆ (f.coeff 0).roots.toFinset := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      have he := (hz' p hp).1
      nth_rewrite 1 [heq] at he
      rw [Polynomial.evalEval_C] at he
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf0).mpr he)
    calc
      T.card = (T.image Prod.fst).card := (Finset.card_image_of_injOn ht).symm
      _ ≤ (f.coeff 0).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ ((f.coeff 0).roots).card := Multiset.toFinset_card_le _
      _ ≤ (f.coeff 0).natDegree := Polynomial.card_roots' _
      _ ≤ F.totalDegree := (p51 F' 0).trans hfd
      _ ≤ F.totalDegree * G.totalDegree := by
        simpa using Nat.mul_le_mul_left F.totalDegree hg
      _ ≤ _ := by rw [Nat.mul_assoc]; omega
  · have hndvd : ¬ f ∣ g := by
      simpa only [f, g, F', G', bivariate, map_dvd_iff] using hfg
    have hbound := p283 f g hfi
      (p449 hfi hfdeg) hndvd (Or.inl hfdeg)
      F.totalDegree G.totalDegree
      (fun i => (p51 F' i).trans hfd)
      (fun i => (p51 G' i).trans hgd) T ht hz'
    calc
      T.card ≤ f.natDegree * G.totalDegree + g.natDegree * F.totalDegree := hbound
      _ ≤ F.totalDegree * G.totalDegree + G.totalDegree * F.totalDegree :=
        Nat.add_le_add
          (Nat.mul_le_mul_right _ ((p153 F').trans hfd))
          (Nat.mul_le_mul_right _ ((p153 G').trans hgd))
      _ = _ := by ring
end Erdos101Incidence
namespace Erdos101Incidence
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p303 (P : Polynomial (Polynomial K)) (i j : ℕ) :
    ((Bivariate.swap P).coeff i).coeff j = (P.coeff j).coeff i := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, Polynomial.coeff_add, hP, hQ]
  | monomial n p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      simp only [map_add, Polynomial.coeff_add, hp, hq]
    | monomial m c =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hi : m = i <;> by_cases hj : n = j <;>
        simp [Polynomial.coeff_monomial, hi, hj]
end Erdos101Incidence
namespace Erdos101Incidence
open Filter Set
open scoped Topology Classical
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p368 {a x : ℝ} (ha : a < x) {P : ℝ → Prop}
    (hP : ∀ᶠ t in 𝓝 x, P t) : ∃ t ∈ Ioo a x, P t := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp hP
  let η := min δ (x - a) / 2
  have hη : 0 < η := by
    dsimp [η]
    positivity
  have hl := min_le_right δ (x - a)
  have hr := min_le_left δ (x - a)
  refine ⟨x - η, ⟨?_, by linarith⟩, h ?_⟩
  · change a < x - min δ (x - a) / 2
    linarith
  · rw [Real.dist_eq, abs_lt]
    dsimp [η] at hη ⊢
    constructor <;> linarith
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p366 {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {a x y₀ y₁ : ℝ} (ha : a < x) (hy : y₀ ≤ y₁)
    (h₀ : f (x, y₀) < 0) (h₁ : 0 < f (x, y₁)) :
    ∃ u ∈ Ioo a x, ∃ v ∈ Icc y₀ y₁, f (u, v) = 0 := by
  have hc (y : ℝ) : Continuous (fun t : ℝ => f (t, y)) :=
    hf.comp (continuous_id.prodMk continuous_const)
  have h₀' := (hc y₀).continuousAt.eventually (eventually_lt_nhds h₀)
  have h₁' := (hc y₁).continuousAt.eventually (eventually_gt_nhds h₁)
  obtain ⟨u, hu, hu₀, hu₁⟩ := p368 ha (h₀'.and h₁')
  have hh : Continuous (fun t : ℝ => f (u, t)) :=
    hf.comp (continuous_const.prodMk continuous_id)
  obtain ⟨v, hv, hv0⟩ := intermediate_value_Icc hy hh.continuousOn
    (show (0 : ℝ) ∈ Icc (f (u, y₀)) (f (u, y₁)) from ⟨hu₀.le, hu₁.le⟩)
  exact ⟨u, hu, v, hv, hv0⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p367 {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {g : ℝ → ℝ} (hg : Continuous g) {a x c y d : ℝ}
    (ha : a < x) (hyc : c < y) (hyd : y < d)
    (hfac : ∀ t, f (x, t) = (t - y) * g t) (hgn : g y ≠ 0) :
    ∃ u ∈ Ioo a x, ∃ v ∈ Ioo c d, f (u, v) = 0 := by
  have hpos : 0 < g y * g y := mul_self_pos.mpr hgn
  have hcont : Continuous (fun t : ℝ => g y * g t) := continuous_const.mul hg
  obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.mp
    (hcont.continuousAt.eventually (eventually_gt_nhds hpos))
  let η := min δ (min (y - c) (d - y)) / 2
  have he : 0 < η := by
    dsimp [η]
    positivity
  have hc := (min_le_right δ (min (y - c) (d - y))).trans (min_le_left _ _)
  have hd := (min_le_right δ (min (y - c) (d - y))).trans (min_le_right _ _)
  have hδ' := min_le_left δ (min (y - c) (d - y))
  have hminus : g y * g (y - η) > 0 := H (by
    rw [Real.dist_eq, abs_lt]
    dsimp [η] at he ⊢
    constructor <;> linarith)
  have hplus : g y * g (y + η) > 0 := H (by
    rw [Real.dist_eq, abs_lt]
    dsimp [η] at he ⊢
    constructor <;> linarith)
  have h₀ : g y * f (x, y - η) < 0 := by
    rw [hfac, mul_left_comm]
    exact mul_neg_of_neg_of_pos (by linarith) hminus
  have h₁ : 0 < g y * f (x, y + η) := by
    rw [hfac, mul_left_comm]
    exact mul_pos (by linarith) hplus
  obtain ⟨u, hu, v, hv, hz⟩ := p366 (continuous_const.mul hf)
    ha (show y - η ≤ y + η by linarith) h₀ h₁
  refine ⟨u, hu, v, ⟨?_, ?_⟩, (mul_eq_zero.mp hz).resolve_left hgn⟩
  · dsimp [η] at he hv
    linarith [hv.1]
  · dsimp [η] at he hv
    linarith [hv.2]
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
abbrev RealBiv := Polynomial (Polynomial ℝ)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p185 (F : RealBiv) :
    Continuous (fun p : ℝ × ℝ => F.evalEval p.1 p.2) := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq =>
    have h : Continuous (fun r : ℝ × ℝ => p.evalEval r.1 r.2 + q.evalEval r.1 r.2) :=
      hp.add hq
    simpa only [Polynomial.evalEval_add] using h
  | monomial n p =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.evalEval_mul,
      Polynomial.evalEval_C, Polynomial.evalEval_pow, Polynomial.evalEval_X]
    exact (p.continuous.comp continuous_fst).mul (continuous_snd.pow _)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p458 (F : RealBiv) {a b c d : ℝ}
    (h : ∃ p ∈ Icc a b ×ˢ Icc c d, F.evalEval p.1 p.2 = 0) :
    ∃ p ∈ Icc a b ×ˢ Icc c d, F.evalEval p.1 p.2 = 0 ∧
      (p ∉ Ioo a b ×ˢ Ioo c d ∨ F.derivative.evalEval p.1 p.2 = 0) := by
  let Z := (Icc a b ×ˢ Icc c d) ∩ {p : ℝ × ℝ | F.evalEval p.1 p.2 = 0}
  have hcompact : IsCompact Z :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_eq (p185 F) continuous_const)
  have hnonempty : Z.Nonempty := by
    obtain ⟨p, hp, hz⟩ := h
    exact ⟨p, hp, hz⟩
  obtain ⟨p, hp, hmin⟩ := hcompact.exists_isMinOn hnonempty continuous_fst.continuousOn
  refine ⟨p, hp.1, hp.2, ?_⟩
  by_cases hinside : p ∈ Ioo a b ×ˢ Ioo c d
  · right
    by_contra! hderiv
    let q := F.map (Polynomial.evalRingHom p.1)
    have hq : q.eval p.2 = 0 := by
      simpa only [q, Polynomial.eval_map, Polynomial.eval₂_evalRingHom, Set.mem_ofPred_eq] using hp.2
    obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hq
    have hrne : r.eval p.2 ≠ 0 := by
      have he : q.derivative.eval p.2 = r.eval p.2 := by
        rw [hr, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C]
        simp
      rw [← he]
      simpa only [q, Polynomial.derivative_map, Polynomial.eval_map,
        Polynomial.eval₂_evalRingHom] using hderiv
    have hfactor (t : ℝ) : F.evalEval p.1 t = (t - p.2) * r.eval t := by
      calc
        _ = q.eval t := by rw [Polynomial.eval_map, Polynomial.eval₂_evalRingHom]
        _ = _ := by rw [hr]; simp
    obtain ⟨u, hu, v, hv, hz⟩ := p367
      (p185 F) r.continuous hinside.1.1 hinside.2.1 hinside.2.2 hfactor hrne
    have hmem : (u, v) ∈ Z :=
      ⟨⟨⟨hu.1.le, (hu.2.trans hinside.1.2).le⟩, ⟨hv.1.le, hv.2.le⟩⟩, hz⟩
    exact (not_lt_of_ge (hmin hmem)) hu.2
  · exact Or.inl hinside
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p35 (lower upper : ℝ × ℝ) : Set (ℝ × ℝ) :=
  Icc lower.1 upper.1 ×ˢ Icc lower.2 upper.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
def p28 (lower upper : ℝ × ℝ) : Set (ℝ × ℝ) :=
  Ioo lower.1 upper.1 ×ˢ Ioo lower.2 upper.2
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p276 {l u p : ℝ × ℝ}
    (h₁ : p ∈ p35 l u) (h₂ : p ∉ p28 l u) :
    p.1 = l.1 ∨ p.1 = u.1 ∨ p.2 = l.2 ∨ p.2 = u.2 := by
  by_contra! h
  exact h₂ ⟨⟨lt_of_le_of_ne h₁.1.1 h.1.symm, lt_of_le_of_ne h₁.1.2 h.2.1⟩,
    ⟨lt_of_le_of_ne h₁.2.1 h.2.2.1.symm, lt_of_le_of_ne h₁.2.2 h.2.2.2⟩⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p190 (f : Polynomial ℝ) (d : ℕ) (h : f.natDegree ≤ d)
    {α : Type*} [DecidableEq α] (p : ℝ → α) : (f.roots.toFinset.image p).card ≤ d :=
  Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans h))
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p210 (F : RealBiv) (hF : F ≠ 0) :
    ∃ B : Finset ℝ, ∀ x ∉ B, F.map (Polynomial.evalRingHom x) ≠ 0 := by
  classical
  refine ⟨F.leadingCoeff.roots.toFinset, fun x hx hzero => ?_⟩
  apply hx
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots (Polynomial.leadingCoeff_ne_zero.mpr hF)).mpr
  have h := congrArg (fun q : Polynomial ℝ => q.coeff F.natDegree) hzero
  simpa [Polynomial.coeff_map, Polynomial.coeff_natDegree] using h
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p293 {ι : Type*} [Fintype ι]
    (F : RealBiv) (d k : ℕ)
    (hFx : F.natDegree ≤ d) (hFy : (Polynomial.Bivariate.swap F).natDegree ≤ d)
    (cutsX cutsY : Finset ℝ) (lower upper : ι → ℝ × ℝ)
    (hX : ∀ x ∈ cutsX, F.map (Polynomial.evalRingHom x) ≠ 0)
    (hY : ∀ y ∈ cutsY, (Polynomial.Bivariate.swap F).map (Polynomial.evalRingHom y) ≠ 0)
    (hcuts : ∀ i, (lower i).1 ∈ cutsX ∧ (upper i).1 ∈ cutsX ∧
      (lower i).2 ∈ cutsY ∧ (upper i).2 ∈ cutsY)
    (hclosed : ∀ p, ((Finset.univ : Finset ι).filter
      (fun i => p ∈ p35 (lower i) (upper i))).card ≤ 4)
    (hopen : ∀ {p i j}, p ∈ p28 (lower i) (upper i) →
      p ∈ p28 (lower j) (upper j) → i = j)
    (hcrit : ∀ A : Finset (ℝ × ℝ), (∀ p ∈ A, F.evalEval p.1 p.2 = 0 ∧
      F.derivative.evalEval p.1 p.2 = 0) → A.card ≤ k)
    (hhit : ∀ i, ∃ p ∈ p35 (lower i) (upper i), F.evalEval p.1 p.2 = 0) :
    Fintype.card ι ≤ 4 * d * (cutsX.card + cutsY.card) + k := by
  classical
  let V (x : ℝ) := ((F.map (Polynomial.evalRingHom x)).roots.toFinset).image (fun y => (x, y))
  let H (y : ℝ) := (((Polynomial.Bivariate.swap F).map (Polynomial.evalRingHom y)).roots.toFinset).image
    (fun x => (x, y))
  let B := (cutsX.biUnion V) ∪ (cutsY.biUnion H)
  have hv (x : ℝ) : (V x).card ≤ d :=
    p190 _ _ (Polynomial.natDegree_map_le.trans hFx) _
  have hh (y : ℝ) : (H y).card ≤ d :=
    p190 _ _ (Polynomial.natDegree_map_le.trans hFy) _
  have hbnd : B.card ≤ d * (cutsX.card + cutsY.card) := by
    calc
      _ ≤ (cutsX.biUnion V).card + (cutsY.biUnion H).card := Finset.card_union_le _ _
      _ ≤ (∑ x ∈ cutsX, (V x).card) + ∑ y ∈ cutsY, (H y).card :=
        Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
      _ ≤ (∑ _x ∈ cutsX, d) + ∑ _y ∈ cutsY, d :=
        Nat.add_le_add (Finset.sum_le_sum (fun x _ => hv x)) (Finset.sum_le_sum (fun y _ => hh y))
      _ = _ := by simp [Nat.mul_add, Nat.mul_comm]
  have memV (p : ℝ × ℝ) (hp : p.1 ∈ cutsX) (hz : F.evalEval p.1 p.2 = 0) : p ∈ B := by
    refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p.1, hp, ?_⟩)
    refine Finset.mem_image.mpr ⟨p.2, Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (hX _ hp)).mpr ?_), rfl⟩
    simpa only [Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.eval₂_evalRingHom] using hz
  have memH (p : ℝ × ℝ) (hp : p.2 ∈ cutsY) (hz : F.evalEval p.1 p.2 = 0) : p ∈ B := by
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p.2, hp, ?_⟩)
    refine Finset.mem_image.mpr ⟨p.1, Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (hY _ hp)).mpr ?_), rfl⟩
    have he := Polynomial.Bivariate.aevalAeval_swap (R := ℝ) p.2 p.1 F
    rw [Polynomial.coe_aevalAeval_eq_evalEval, Polynomial.coe_aevalAeval_eq_evalEval] at he
    simpa only [Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.eval₂_evalRingHom, he] using hz
  have hw (i : ι) : ∃ p ∈ p35 (lower i) (upper i), F.evalEval p.1 p.2 = 0 ∧
      (p ∉ p28 (lower i) (upper i) ∨ F.derivative.evalEval p.1 p.2 = 0) :=
    p458 F (hhit i)
  choose z hzclosed hzF hzclass using hw
  let inside (i : ι) := z i ∈ p28 (lower i) (upper i)
  let A := (Finset.univ : Finset ι).filter inside
  let D := (Finset.univ : Finset ι).filter (fun i => ¬ inside i)
  have hzB (i) (hi : i ∈ D) : z i ∈ B := by
    have h := (Finset.mem_filter.mp hi).2
    obtain ⟨lx, ux, ly, uy⟩ := hcuts i
    rcases p276 (hzclosed i) h with h | h | h | h
    · exact memV _ (h.symm ▸ lx) (hzF i)
    · exact memV _ (h.symm ▸ ux) (hzF i)
    · exact memH _ (h.symm ▸ ly) (hzF i)
    · exact memH _ (h.symm ▸ uy) (hzF i)
  have hD : D.card ≤ 4 * B.card := by
    rw [Finset.card_eq_sum_card_fiberwise hzB]
    refine (Finset.sum_le_sum (g := fun _ => 4) (fun p _ => ?_)).trans (by simp [Nat.mul_comm])
    refine (Finset.card_le_card (t := Finset.univ.filter
      (fun i => p ∈ p35 (lower i) (upper i))) ?_).trans (hclosed p)
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2 ▸ hzclosed i⟩
  have hinj : Set.InjOn z (A : Set ι) := by
    intro i hi j hj he
    exact hopen (Finset.mem_filter.mp hi).2
      (he.symm ▸ (Finset.mem_filter.mp hj).2)
  have hA : A.card ≤ k := by
    rw [← Finset.card_image_of_injOn hinj]
    refine hcrit _ (fun p hp => ?_)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨hzF i, (hzclass i).resolve_left (not_not.mpr (Finset.mem_filter.mp hi).2)⟩
  rw [← Finset.card_univ, ← Finset.card_filter_add_card_filter_not (p := inside)]
  calc
    A.card + D.card ≤ k + 4 * B.card := Nat.add_le_add hA hD
    _ ≤ _ := by
      calc
        _ ≤ k + 4 * (d * (cutsX.card + cutsY.card)) := Nat.add_le_add_left (Nat.mul_le_mul_left 4 hbnd) k
        _ = _ := by ring
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma p483 {K : Type*} [Field K]
    {F : MvPolynomial (Fin 2) K} (i : Fin 2) (h : MvPolynomial.pderiv i F ≠ 0) :
    (MvPolynomial.pderiv i F).totalDegree < F.totalDegree := by
  have hstep (m : Fin 2 →₀ ℕ) (hm : m ∈ (MvPolynomial.pderiv i F).support) :
      m.sum (fun _ e => e) + 1 ≤ F.totalDegree := by
    have hm' := MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.coeff_pderiv] at hm'
    have hmF : m + Finsupp.single i 1 ∈ F.support :=
      MvPolynomial.mem_support_iff.mpr (fun hzero => hm' (by rw [hzero, zero_mul]))
    have hsum : (m + Finsupp.single i 1).sum (fun _ e => e) =
        m.sum (fun _ e => e) + 1 := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
      simp
    exact hsum ▸ MvPolynomial.le_totalDegree hmF
  obtain ⟨m, hm⟩ : (MvPolynomial.pderiv i F).support.Nonempty := by simpa using h
  have hpos := hstep m hm
  have hd : (MvPolynomial.pderiv i F).totalDegree ≤ F.totalDegree - 1 := by
    apply Finset.sup_le_iff.mpr
    intro n hn
    have hbound := hstep n hn
    omega
  omega
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem p292 (F : MvPolynomial (Fin 2) ℝ)
    (hF : Irreducible F) (hD : MvPolynomial.pderiv 1 F ≠ 0)
    (A : Finset (ℝ × ℝ))
    (hA : ∀ p ∈ A, (bivariate F).evalEval p.1 p.2 = 0 ∧
      (bivariate F).derivative.evalEval p.1 p.2 = 0) :
    A.card ≤ 2 * F.totalDegree ^ 2 := by
  let D := MvPolynomial.pderiv 1 F
  have hd := p483 1 hD
  have hndvd : ¬ F ∣ D := fun h =>
    (not_le_of_gt hd) (MvPolynomial.totalDegree_le_of_dvd_of_isDomain h hD)
  have he : D = p23.symm (bivariate F).derivative := by
    simpa [D, bivariate, p23] using
      Polynomial.Bivariate.pderiv_one_equivMvPolynomial (bivariate F)
  have hbiv : bivariate D = (bivariate F).derivative := by
    rw [he]
    exact AlgEquiv.apply_symm_apply _ _
  let φ (p : ℝ × ℝ) : Fin 2 → ℝ := ![p.1, p.2]
  have hi : Function.Injective φ := by
    intro p q hpq
    exact Prod.ext (congrFun hpq 0) (congrFun hpq 1)
  have hz (p) (hp : p ∈ A) : MvPolynomial.eval (φ p) F = 0 ∧ MvPolynomial.eval (φ p) D = 0 := by
    change MvPolynomial.eval ![p.1, p.2] F = 0 ∧ MvPolynomial.eval ![p.1, p.2] D = 0
    simp only [← p38, hbiv]
    exact hA p hp
  by_cases hpos : 0 < D.totalDegree
  · have h := p288 hF hndvd hpos (A.image φ) (by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      exact hz q hq)
    rw [Finset.card_image_of_injective _ hi] at h
    exact h.trans (by simpa only [pow_two, Nat.mul_assoc] using
      Nat.mul_le_mul_left (2 * F.totalDegree) hd.le)
  · have hconst : D = MvPolynomial.C (D.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_not_pos hpos)
    have hzero : A = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have h := (hz p hp).2
      nth_rewrite 1 [hconst] at h
      rw [MvPolynomial.eval_C] at h
      exact hD (hconst.trans (by simp [h]))
    simp [hzero]

end Erdos101Incidence
end OMA.P_Erdos101_erdos_101_R1_H2
end
end
