import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.TypeIIGeometry
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.ReducedKernelTail
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.ArchMinorParameters

/- Adapted for the range 3*k < n from Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.NiceKernelBasis (goldbach-proofs, commit 2089407, Apache-2.0). -/

namespace MaynardTypeIIDiagonal

open Finset MaynardPureNorm MaynardTypeIIGeometry

noncomputable def parameterMatrix {n k m : ℕ} (hn : 0 < n) (hkn : k ≤ n) (θ : ℕ)
    (v : Fin m → RadicalAlgebra n θ) (b : RadicalAlgebra n θ) :
    Matrix (Fin k ⊕ Fin k) (Fin n) (MvPolynomial (Fin m) ℚ) :=
  Matrix.of fun i j => Sum.elim
    (fun i : Fin k => ∑ u : Fin m, MvPolynomial.X u *
      MvPolynomial.C ((Algebra.leftMulMatrix (basis hn (θ:ℚ)) (v u)) (i.castLE hkn).rev j))
    (fun i : Fin k => MvPolynomial.C ((Algebra.leftMulMatrix (basis hn (θ:ℚ)) b) (i.castLE hkn).rev j)) i

noncomputable def minorPolynomial {n k m : ℕ} (hn : 0 < n) (hkn : k ≤ n) (θ : ℕ)
    (v : Fin m → RadicalAlgebra n θ) (b : RadicalAlgebra n θ) (j : Fin k ⊕ Fin k ↪ Fin n) :
    MvPolynomial (Fin m) ℚ := ((parameterMatrix hn hkn θ v b).submatrix id j).det

theorem eval_minor {n k m : ℕ} (hn : 0<n) (hkn : k≤n) (θ : ℕ)
    (v : Fin m → RadicalAlgebra n θ) (b : RadicalAlgebra n θ) (j : Fin k ⊕ Fin k ↪ Fin n)
    (t : Fin m → ℚ) :
    MvPolynomial.eval t (minorPolynomial hn hkn θ v b j) =
    ((tailRows hn hkn (θ:ℚ) (Fintype.linearCombination ℚ v t) b).submatrix id j).det := by
  classical
  unfold minorPolynomial
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i a
  cases i with
  | inl i =>
    simp [parameterMatrix, tailRows, Fintype.linearCombination_apply, Matrix.map_apply]
    let T : RadicalAlgebra n θ →ₐ[ℚ] Matrix (Fin n) (Fin n) ℚ := Algebra.leftMulMatrix (basis hn (θ:ℚ))
    change (∑ u, t u * T (v u) (i.castLE hkn).rev (j a)) = T (∑ u, t u • v u) (i.castLE hkn).rev (j a)
    rw [map_sum]
    simp only [Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul]
  | inr i => simp [parameterMatrix, tailRows, Matrix.map_apply]

theorem totalDegree_minor {n k m : ℕ} (hn : 0<n) (hkn : k≤n) (θ : ℕ)
    (v : Fin m → RadicalAlgebra n θ) (b : RadicalAlgebra n θ) (j : Fin k ⊕ Fin k ↪ Fin n) :
    (minorPolynomial hn hkn θ v b j).totalDegree ≤ k := by
  classical
  let A := (parameterMatrix hn hkn θ v b).submatrix id j
  change A.det.totalDegree ≤ k
  rw [← Matrix.det_transpose, Matrix.det_apply]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro σ _
  rw [Units.smul_def]
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ((MvPolynomial.totalDegree_finsetProd ..).trans ?_)
  rw [Fintype.sum_sum_type]
  have hl (i : Fin k) : (A (Sum.inl i) (σ (Sum.inl i))).totalDegree ≤ 1 := by
    change (∑ u : Fin m, MvPolynomial.X u * MvPolynomial.C _).totalDegree ≤ 1
    apply MvPolynomial.totalDegree_finsetSum_le
    intro u _
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hr (i : Fin k) : (A (Sum.inr i) (σ (Sum.inr i))).totalDegree = 0 :=
    MvPolynomial.totalDegree_C _
  change (∑ i : Fin k, (A (Sum.inl i) (σ (Sum.inl i))).totalDegree) +
    (∑ i : Fin k, (A (Sum.inr i) (σ (Sum.inr i))).totalDegree) ≤ k
  simp only [hr, sum_const_zero, Nat.add_zero]
  exact (sum_le_sum (fun i _ => hl i)).trans_eq (by simp)

private theorem zero_count_on_grid {m : ℕ} (hm : 0 < m) (p : MvPolynomial (Fin m) ℚ)
    (hp : p≠0) (S : Finset ℚ) :
    ((Fintype.piFinset (fun _ : Fin m => S)).filter (fun t => MvPolynomial.eval t p=0)).card ≤
      p.totalDegree * S.card ^ (m-1) := by
  classical
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let B := (Fintype.piFinset (fun _ : Fin (l+1) => S)).filter fun t => MvPolynomial.eval t p=0
  have h := MvPolynomial.schwartz_zippel_totalDegree hp S
  by_cases hs : S.Nonempty
  · have hsR : (0:ℚ≥0)<S.card := by exact_mod_cast hs.card_pos
    have hh : B.card * S.card ≤ p.totalDegree * S.card^(l+1) := by
      exact_mod_cast (div_le_div_iff₀ (pow_pos hsR _) hsR).mp h
    rw [pow_succ, ← Nat.mul_assoc] at hh
    rw [Nat.succ_sub_one]
    exact Nat.le_of_mul_le_mul_right hh hs.card_pos
  · have he := not_nonempty_iff_eq_empty.mp hs
    subst S
    simp

theorem exists_minor_polynomial {n k m θ : ℕ} (hk : 0<k) (hn : 3*k≤n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2∣θ) (b : RadicalAlgebra n θ) (hb : b≠0)
    (v : Fin m → RadicalAlgebra n θ) (hspan : k < Module.finrank ℚ (Fintype.linearCombination ℚ v).range) :
    ∃ j : Fin k ⊕ Fin k ↪ Fin n,
      minorPolynomial (by omega : 0<n) (by omega : k≤n) θ v b j ≠ 0 := by
  obtain ⟨x,hx,j,hj⟩ := pure_subspace_nonzero_minor hk hn hθ b hb (Fintype.linearCombination ℚ v).range hspan
  obtain ⟨t, rfl⟩ := LinearMap.mem_range.mp hx
  refine ⟨j, fun hz => hj ?_⟩
  rw [← eval_minor _ _ _ v b j t, hz, map_zero]

theorem exact_diagonal_count {n k m θ : ℕ} (hk : 0<k) (hn : 3*k≤n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2∣θ) (b : RadicalAlgebra n θ) (hb : b≠0)
    (v : Fin m → RadicalAlgebra n θ) (hv : LinearIndependent ℚ v) (hm : k < m) (S : Finset ℚ) :
    let A := fun t => tailRows (by omega : 0<n) (by omega : k≤n) (θ:ℚ)
      (Fintype.linearCombination ℚ v t) b
    ((Fintype.piFinset (fun _ : Fin m => S)).filter (fun t =>
      ∀ j : Fin k ⊕ Fin k ↪ Fin n, ((A t).submatrix id j).det=0)).card ≤ k*S.card^(m-1) := by
  classical
  intro A
  have hdim : k < Module.finrank ℚ (Fintype.linearCombination ℚ v).range := by
    simpa only [LinearMap.finrank_range_of_inj (linearIndependent_iff_injective_fintypeLinearCombination.mp hv),
      Module.finrank_pi, Fintype.card_fin] using hm
  obtain ⟨j,hj⟩ := exists_minor_polynomial hk hn hθ b hb v hdim
  let P := minorPolynomial (by omega : 0<n) (by omega : k≤n) θ v b j
  have hsub : ((Fintype.piFinset (fun _ : Fin m => S)).filter (fun t =>
      ∀ l : Fin k ⊕ Fin k ↪ Fin n, ((A t).submatrix id l).det=0)) ⊆
      ((Fintype.piFinset (fun _ : Fin m => S)).filter (fun t => MvPolynomial.eval t P=0)) := by
    intro t ht
    obtain ⟨ht,hM⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨ht, (eval_minor _ _ θ v b j t).trans (hM j)⟩
  exact (card_le_card hsub).trans ((zero_count_on_grid (by omega) P hj S).trans
    (Nat.mul_le_mul_right _ (totalDegree_minor _ _ θ v b j)))

private theorem minor_at_zero {n k m : ℕ} (hn : 0 < n) (hkn : k ≤ n) (hk : 0 < k) (θ : ℕ)
    (v : Fin m → RadicalAlgebra n θ) (b : RadicalAlgebra n θ) (j : Fin k ⊕ Fin k ↪ Fin n) :
    MvPolynomial.eval (0 : Fin m → ℚ) (minorPolynomial hn hkn θ v b j) = 0 := by
  rw [eval_minor]
  apply Matrix.det_eq_zero_of_row_eq_zero (Sum.inl (⟨0,hk⟩ : Fin k))
  intro u
  simp [tailRows]
  let T : RadicalAlgebra n θ →ₐ[ℚ] Matrix (Fin n) (Fin n) ℚ := Algebra.leftMulMatrix (basis hn (θ:ℚ))
  exact congrArg (fun M : Matrix (Fin n) (Fin n) ℚ => M _ _) (map_zero T)

theorem finite_minor_value_count {n k m θ : ℕ} (hk : 0 < k) (hn : 3*k ≤ n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2∣θ) (b : RadicalAlgebra n θ) (hb : b≠0)
    (v : Fin m → RadicalAlgebra n θ) (hv : LinearIndependent ℚ v) (hm : k < m)
    (S T : Finset ℚ) :
    let A := fun t => tailRows (by omega : 0 < n) (by omega : k ≤ n) (θ:ℚ)
      (Fintype.linearCombination ℚ v t) b
    ((Fintype.piFinset (fun _ : Fin m => S)).filter (fun t =>
      ∀ j : Fin k ⊕ Fin k ↪ Fin n, ((A t).submatrix id j).det ∈ T)).card ≤
        T.card * (k * S.card^(m-1)) := by
  classical
  intro A
  have hdim : k < Module.finrank ℚ (Fintype.linearCombination ℚ v).range := by
    simpa only [LinearMap.finrank_range_of_inj (linearIndependent_iff_injective_fintypeLinearCombination.mp hv),
      Module.finrank_pi, Fintype.card_fin] using hm
  obtain ⟨j,hj⟩ := exists_minor_polynomial hk hn hθ b hb v hdim
  let P := minorPolynomial (by omega : 0<n) (by omega : k≤n) θ v b j
  let grid := Fintype.piFinset fun _ : Fin m => S
  let Z (w : ℚ) := grid.filter (fun t => MvPolynomial.eval t (P-MvPolynomial.C w) = 0)
  have hP : P ≠ 0 := hj
  have h0 : MvPolynomial.eval 0 P = 0 := minor_at_zero _ _ hk _ _ _ _
  have hnon (w : ℚ) : P-MvPolynomial.C w ≠ 0 := by
    intro hh
    have he := sub_eq_zero.mp hh
    have hZ := congrArg (MvPolynomial.eval (0 : Fin m → ℚ)) he
    rw [h0, MvPolynomial.eval_C] at hZ
    exact hP (by simpa only [← hZ, MvPolynomial.C_0] using he)
  have hZcard (w : ℚ) : (Z w).card ≤ k*S.card^(m-1) := by
    exact (zero_count_on_grid (by omega) _ (hnon w) S).trans
      (Nat.mul_le_mul_right _ ((MvPolynomial.totalDegree_sub_C_le P w).trans (totalDegree_minor _ _ θ v b j)))
  have hsub : (grid.filter (fun t => ∀ l : Fin k ⊕ Fin k ↪ Fin n, ((A t).submatrix id l).det ∈ T)) ⊆ T.biUnion Z := by
    intro t ht
    obtain ⟨ht,hM⟩ := mem_filter.mp ht
    refine mem_biUnion.mpr ⟨((A t).submatrix id j).det, hM j, mem_filter.mpr ⟨ht, ?_⟩⟩
    rw [map_sub, MvPolynomial.eval_C, sub_eq_zero]
    exact eval_minor _ _ _ _ _ _ _
  calc
    _ ≤ (T.biUnion Z).card := card_le_card hsub
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _w ∈ T, k*S.card^(m-1) := sum_le_sum (fun w _ => hZcard w)
    _ = _ := by simp

theorem integer_parameter_count {n k m θ : ℕ} (hk : 0 < k) (hn : 3*k ≤ n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2∣θ) (b : RadicalAlgebra n θ) (hb : b≠0)
    (v : Fin m → RadicalAlgebra n θ) (hv : LinearIndependent ℚ v) (hm : k < m)
    (S : Finset ℤ) (T : Finset ℚ) :
    let A := fun t : Fin m → ℤ => tailRows (by omega : 0 < n) (by omega : k ≤ n) (θ:ℚ)
      (Fintype.linearCombination ℚ v (fun i => (t i:ℚ))) b
    ((Fintype.piFinset (fun _ : Fin m => S)).filter (fun t =>
      ∀ j : Fin k ⊕ Fin k ↪ Fin n, ((A t).submatrix id j).det ∈ T)).card ≤
        T.card * (k * S.card^(m-1)) := by
  classical
  intro A
  let S' := S.image (fun s : ℤ => (s:ℚ))
  have hS : S'.card = S.card := card_image_of_injective _ Int.cast_injective
  have hR := finite_minor_value_count hk hn hθ b hb v hv hm S' T
  dsimp only at hR
  rw [hS] at hR
  apply le_trans _ hR
  apply card_le_card_of_injOn (fun t i => (t i:ℚ))
  · intro t ht
    obtain ⟨hi,hM⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => mem_image_of_mem _ (Fintype.mem_piFinset.mp hi i)),hM⟩
  · intro t _ u _ heq
    funext i
    exact Int.cast_injective (congrFun heq i : (t i:ℚ)=(u i:ℚ))

theorem integer_box_zeros {n k m θ : ℕ} (hk : 0 < k) (hn : 3*k ≤ n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2∣θ) (b : RadicalAlgebra n θ) (hb : b≠0)
    (v : Fin m → RadicalAlgebra n θ) (hv : LinearIndependent ℚ v) (hm : k < m)
    (lo hi : ℤ) :
    let A := fun t : Fin m → ℤ => tailRows (by omega : 0 < n) (by omega : k ≤ n) (θ:ℚ)
      (Fintype.linearCombination ℚ v (fun i => (t i:ℚ))) b
    ((Fintype.piFinset (fun _ : Fin m => Finset.Icc lo hi)).filter (fun t =>
      ∀ j : Fin k ⊕ Fin k ↪ Fin n, ((A t).submatrix id j).det = 0)).card ≤
        k * (hi+1-lo).toNat^(m-1) := by
  simpa only [Finset.mem_singleton, Finset.card_singleton, one_mul, Int.card_Icc] using
    integer_parameter_count hk hn hθ b hb v hv hm (Finset.Icc lo hi) {0}

def integralCoordinates {n θ : ℕ} (x : RadicalAlgebra n θ) : Prop :=
  ∃ c : ℕ → ℤ, x = element n (θ:ℚ) (fun i => (c i:ℚ))

private theorem integral_entry {n θ : ℕ} (hn : 0 < n) {x : RadicalAlgebra n θ}
    (hx : integralCoordinates x) (i j : Fin n) :
    ∃ z : ℤ, Algebra.leftMulMatrix (basis hn (θ:ℚ)) x i j = (z:ℚ) := by
  obtain ⟨c,rfl⟩ := hx
  rw [leftMulMatrix_eq, Matrix.of_apply]
  by_cases h : j.val ≤ i.val
  · exact ⟨c (i.val-j.val), ite_eq_left h⟩
  · refine ⟨(θ:ℤ)*c (n+i.val-j.val), ?_⟩
    rw [ite_eq_right h, Int.cast_mul, Int.cast_natCast]

theorem integral_minor {n k m θ : ℕ} (hn : 0 < n) (hkn : k ≤ n)
    (v : Fin m → RadicalAlgebra n θ) (b : RadicalAlgebra n θ) (hv : ∀ u, integralCoordinates (v u))
    (hb : integralCoordinates b) (j : Fin k ⊕ Fin k ↪ Fin n) (t : Fin m → ℤ) :
    ∃ z : ℤ, ((tailRows hn hkn (θ:ℚ) (Fintype.linearCombination ℚ v (fun i => (t i:ℚ))) b).submatrix id j).det = (z:ℚ) := by
  classical
  let M : RadicalAlgebra n θ →ₐ[ℚ] Matrix (Fin n) (Fin n) ℚ := Algebra.leftMulMatrix (basis hn (θ:ℚ))
  let x := Fintype.linearCombination ℚ v (fun u => (t u:ℚ))
  have hx (l a : Fin n) : ∃ z : ℤ, M x l a = (z:ℚ) := by
    choose coeff hc using fun u => integral_entry hn (hv u) l a
    refine ⟨∑ u, t u * coeff u, ?_⟩
    change M (∑ u, (t u:ℚ) • v u) l a = _
    rw [map_sum]
    simp only [Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
    exact Finset.sum_congr rfl fun u _ => congrArg (fun z : ℚ => (t u:ℚ)*z) (hc u)
  let A := (tailRows hn hkn (θ:ℚ) x b).submatrix id j
  have hentry (l a : Fin k ⊕ Fin k) : ∃ z : ℤ, A l a = (z:ℚ) := by
    cases l with
    | inl i => exact hx (i.castLE hkn).rev (j a)
    | inr i => exact integral_entry hn hb (i.castLE hkn).rev (j a)
  choose B hB using hentry
  have hm : A = (Matrix.of B).map (Int.castRingHom ℚ) := Matrix.ext hB
  refine ⟨(Matrix.of B).det, ?_⟩
  change A.det = _
  rw [hm]
  exact ((Int.castRingHom ℚ).map_det (Matrix.of B)).symm

theorem integer_box_small_minors {n k m θ : ℕ} (hk : 0 < k) (hn : 3*k ≤ n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2∣θ) (b : RadicalAlgebra n θ) (hb : b≠0)
    (v : Fin m → RadicalAlgebra n θ) (hv : LinearIndependent ℚ v) (hm : k < m)
    (hbi : integralCoordinates b) (hvi : ∀ u, integralCoordinates (v u)) (S : Finset ℤ) (H : ℕ) :
    let A := fun t : Fin m → ℤ => tailRows (by omega : 0 < n) (by omega : k ≤ n) (θ:ℚ)
      (Fintype.linearCombination ℚ v (fun i => (t i:ℚ))) b
    ((Fintype.piFinset (fun _ : Fin m => S)).filter (fun t =>
      ∀ j : Fin k ⊕ Fin k ↪ Fin n, |((A t).submatrix id j).det| ≤ (H:ℚ))).card ≤
      (2*H+1) * (k*S.card^(m-1)) := by
  classical
  intro A
  let T := (Finset.Icc (-(H:ℤ)) (H:ℤ)).image (fun z : ℤ => (z:ℚ))
  have hc : T.card = 2*H+1 := by
    rw [show T = _ from rfl, Finset.card_image_of_injective _ Int.cast_injective, Int.card_Icc]
    omega
  have hc' := integer_parameter_count hk hn hθ b hb v hv hm S T
  dsimp only at hc'
  rw [hc] at hc'
  refine le_trans (Finset.card_le_card ?_) hc'
  intro t ht
  obtain ⟨hi,h⟩ := Finset.mem_filter.mp ht
  apply Finset.mem_filter.mpr
  refine ⟨hi, fun j => ?_⟩
  obtain ⟨z,hz⟩ := integral_minor (by omega) (by omega) v b hvi hbi j t
  have he : ((A t).submatrix id j).det = (z:ℚ) := hz
  have hl := abs_le.mp (h j)
  rw [he] at hl
  refine Finset.mem_image.mpr ⟨z, Finset.mem_Icc.mpr ?_, hz.symm⟩
  exact_mod_cast hl

end MaynardTypeIIDiagonal

namespace MaynardNiceKernel

open Module Finset MaynardPureNorm MaynardTypeIIPencil MaynardTypeIIDiagonal
open MaynardLattice MaynardMinorModel MaynardReducedBasis MaynardReducedKernel
open MaynardArchParameters MaynardSplitRows
open scoped Classical

noncomputable section

variable {n k m θ : ℕ}

private theorem pencil_choice (U V W : RowBlock k ℚ) (a : ℚ)
    (ha : (stack (a • U + V) W).det ≠ 0) :
    ∃ z : ℤ, 0 ≤ z ∧ z ≤ k ∧ (stack ((z:ℚ) • U + V) W).det ≠ 0 := by
  let P := pencil U V W
  have hP : P ≠ 0 := by
    intro hz
    apply ha
    rw [← pencil_eval,show pencil U V W = 0 from hz,Polynomial.eval_zero]
  let G := (Icc (0:ℤ) k).image (fun t : ℤ => (t:ℚ))
  have hg : G.card = k+1 := by
    rw [show G = _ from rfl,card_image_of_injective _ Int.cast_injective,Int.card_Icc]
    omega
  have hlt : P.roots.toFinset.card < G.card := by
    rw [hg]
    exact Nat.lt_succ_of_le (((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P)).trans
      (pencil_natDegree_le U V W))
  obtain ⟨t,ht,ht'⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
  refine ⟨z,(mem_Icc.mp hz).1,(mem_Icc.mp hz).2,fun h => ht' ?_⟩
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr ((pencil_eval U V W z).trans h))

private theorem adjust_coefficients (A : Fin k → RowBlock k ℚ) (V W : RowBlock k ℚ)
    (t : Fin k → ℚ) (ht : (stack (V + ∑ i, t i • A i) W).det ≠ 0) :
    ∃ c : Fin k → ℤ, (∀ i, 0 ≤ c i ∧ c i ≤ (k:ℤ)) ∧
      (stack (V + ∑ i, (c i:ℚ) • A i) W).det ≠ 0 := by
  have h (S : Finset (Fin k)) :
      ∃ y : Fin k → ℚ, (∀ i ∈ S, ∃ z : ℤ, 0 ≤ z ∧ z ≤ k ∧ (z:ℚ) = y i) ∧
        (stack (V + ∑ i, y i • A i) W).det ≠ 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨t,fun _ h => (notMem_empty _ h).elim,ht⟩
    | @insert i S hi ih =>
      obtain ⟨y,hy,hn⟩ := ih
      let B := V + ∑ j ∈ univ.erase i, y j • A j
      have hsplit : V + ∑ j, y j • A j = y i • A i + B := by
        unfold B
        rw [←add_sum_erase _ _ (mem_univ i)]
        exact add_left_comm ..
      rw [hsplit] at hn
      obtain ⟨z,hz,hzk,hne⟩ := pencil_choice (A i) B W (y i) hn
      refine ⟨Function.update y i (z:ℚ),?_,?_⟩
      · intro j hj
        rcases mem_insert.mp hj with hji|hj
        · subst j
          exact ⟨z,hz,hzk,by rw [Function.update_self]⟩
        · have hji : j ≠ i := fun h => hi (h ▸ hj)
          rw [Function.update_of_ne hji]
          exact hy j hj
      · have hsum : ∑ l ∈ univ.erase i, (Function.update y i (z:ℚ) l) • A l =
            ∑ l ∈ univ.erase i, y l • A l :=
          sum_congr rfl (fun l hl => by rw [Function.update_of_ne (mem_erase.mp hl).1])
        rw [← add_sum_erase _ _ (mem_univ i),hsum,Function.update_self,add_left_comm]
        exact hne
  obtain ⟨y,hy,hn⟩ := h univ
  choose c hc hck hcy using fun i => hy i (mem_univ _)
  exact ⟨c,fun i => ⟨hc i,hck i⟩,by simpa only [hcy] using hn⟩

private theorem normalize_last (A : Fin (k+1) → RowBlock k ℚ) (W : RowBlock k ℚ)
    (t : Fin (k+1) → ℚ) (ht : (stack (∑ i, t i • A i) W).det ≠ 0)
    (hlast : t (Fin.last k) ≠ 0) :
    ∃ c : Fin k → ℤ, (∀ i, 0 ≤ c i ∧ c i ≤ (k:ℤ)) ∧
      (stack (A (Fin.last k) + ∑ i, (c i:ℚ) • A i.castSucc) W).det ≠ 0 := by
  let r := t (Fin.last k)
  apply adjust_coefficients (fun i : Fin k => A i.castSucc) (A (Fin.last k)) W
    (fun i => r⁻¹*t i.castSucc)
  have hsum : A (Fin.last k) + ∑ i : Fin k, (r⁻¹*t i.castSucc) • A i.castSucc =
      r⁻¹ • ∑ i, t i • A i := by
    rw [Fin.sum_univ_castSucc,smul_add,Finset.smul_sum,inv_smul_smul₀ hlast,add_comm]
    simp only [smul_smul,r]
  rw [hsum,stack_smul_det]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hlast)) ht

private def fieldBlock (hn : 0 < n) (hkn : k ≤ n) (θ : ℕ) (j : Cols k n) :
    RadicalAlgebra n θ →ₗ[ℚ] RowBlock k ℚ :=
  let M : RadicalAlgebra n θ →ₐ[ℚ] Matrix (Fin n) (Fin n) ℚ :=
    Algebra.leftMulMatrix (basis hn (θ:ℚ))
  { toFun := fun x => (M x).submatrix (fun i => (i.castLE hkn).rev) j
    map_add' := fun x y => by rw [map_add]; rfl
    map_smul' := fun a x => by rw [map_smul]; rfl }

private theorem fieldBlock_stack (hn : 0 < n) (hkn : k ≤ n) (θ : ℕ) (j : Cols k n)
    (x y : RadicalAlgebra n θ) :
    (MaynardTypeIIGeometry.tailRows hn hkn (θ:ℚ) x y).submatrix id j =
      stack (fieldBlock hn hkn θ j x) (fieldBlock hn hkn θ j y) := by
  ext i r
  cases i <;> rfl

private theorem field_direction (hk : 1 ≤ k) (hn : 3*k ≤ n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (x : RadicalAlgebra n θ) (hx : x ≠ 0) (v : Fin (k+1) → RadicalAlgebra n θ)
    (hv : LinearIndependent ℚ v) :
    ∃ (c : Fin k → ℤ) (j : Cols k n), (∀ i, 0 ≤ c i ∧ c i ≤ (k:ℤ)) ∧
      ((MaynardTypeIIGeometry.tailRows (by omega : 0<n) (by omega : k ≤ n) (θ:ℚ)
        (v (Fin.last k) + ∑ i : Fin k, (c i:ℚ) • v i.castSucc) x).submatrix id j).det ≠ 0 := by
  let hn0 : 0 < n := by omega
  let hkn : k ≤ n := by omega
  let G := Fintype.piFinset fun _ : Fin (k+1) => Icc (1:ℤ) (k+1)
  let A := fun t : Fin (k+1) → ℤ => MaynardTypeIIGeometry.tailRows hn0 hkn (θ:ℚ)
    (Fintype.linearCombination ℚ v (fun i => (t i:ℚ))) x
  let Z := G.filter fun t => ∀ j : Cols k n, ((A t).submatrix id j).det = 0
  have hG : G.card = (k+1)^(k+1) := by
    have hc : (Icc (1:ℤ) (k+1)).card = k+1 := by rw [Int.card_Icc]; omega
    simp [G,hc]
  have hZ : Z.card ≤ k*(k+1)^k := by
    have h := integer_box_zeros hk hn hθ x hx v hv (Nat.lt_succ_self _) 1 (k+1)
    simpa only [show ((k:ℤ)+1+1-1).toNat = k+1 by omega,Nat.add_sub_cancel] using h
  have hlt : Z.card < G.card := by
    rw [hG,pow_succ']
    exact hZ.trans_lt (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity))
  obtain ⟨t,ht,hnz⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hnz' := not_forall.mp (fun h => hnz (mem_filter.mpr ⟨ht,h⟩) :
    ¬∀ j : Cols k n, ((A t).submatrix id j).det = 0)
  obtain ⟨j,hj⟩ := hnz'
  have hl : (t (Fin.last k):ℚ) ≠ 0 := by
    have hu := (mem_Icc.mp (Fintype.mem_piFinset.mp ht (Fin.last k))).1
    exact_mod_cast (show t (Fin.last k) ≠ 0 by omega)
  unfold A at hj
  rw [fieldBlock_stack,Fintype.linearCombination_apply,map_sum] at hj
  simp only [map_smul] at hj
  obtain ⟨c,hc,hdet⟩ := normalize_last (fun i => fieldBlock hn0 hkn θ j (v i))
    (fieldBlock hn0 hkn θ j x) (fun i => (t i:ℚ)) hj hl
  refine ⟨c,j,hc,?_⟩
  rw [fieldBlock_stack,map_add,map_sum]
  simp only [map_smul]
  exact hdet


private def fieldImage (hn : 0 < n) (θ : ℕ) : (Fin n → ℤ) →ₗ[ℤ] RadicalAlgebra n θ :=
  let F : (Fin n → ℚ) ≃ₗ[ℚ] RadicalAlgebra n θ := (basis hn (θ:ℚ)).equivFun.symm
  { toFun := fun x => F (fun i => (x i:ℚ))
    map_add' := fun x y => by
      rw [←map_add]
      apply congrArg F
      funext i
      simp
    map_smul' := fun t x => by
      rw [RingHom.id_apply,←map_zsmul]
      apply congrArg F
      funext i
      simp }

private theorem fieldImage_eq (hn : 0 < n) (θ : ℕ) (x : Fin n → ℤ) :
    fieldImage hn θ x = element n (θ:ℚ) (fun i => ((coefficients x i:ℤ):ℚ)) := by
  change (basis hn (θ:ℚ)).equivFun.symm (fun i => (x i:ℚ)) = _
  rw [Basis.equivFun_symm_apply]
  simp only [basis_apply,element,coefficients,Fin.is_lt,↓reduceDIte,Fin.eta]

private theorem fieldImage_independent (hn : 0 < n) (θ : ℕ) (v : Fin m → Fin n → ℤ)
    (hv : LinearIndependent ℤ v) : LinearIndependent ℚ (fun i => fieldImage hn θ (v i)) := by
  let F : (Fin n → ℚ) ≃ₗ[ℚ] RadicalAlgebra n θ := (basis hn (θ:ℚ)).equivFun.symm
  have hi : LinearIndependent ℚ (fun i => algebraMap ℤ ℚ ∘ v i) :=
    linearIndependent_algebraMap_comp_iff.mpr hv
  exact hi.map' F.toLinearMap (LinearMap.ker_eq_bot.mpr F.injective)

private theorem swap_minor (hkn : k ≤ n) (θ : ℕ) (x y : Fin n → ℤ) (j : Cols k n) :
    |((pairRows hkn θ (x,y)).submatrix id j).det| =
      |((pairRows hkn θ (y,x)).submatrix id j).det| := by
  let M := (pairRows hkn θ (y,x)).submatrix id j
  let σ := Equiv.sumComm (Fin k) (Fin k)
  have h : (pairRows hkn θ (x,y)).submatrix id j =
      M.submatrix σ (Equiv.refl _) := by
    ext i r
    cases i <;> rfl
  rw [h,Matrix.abs_det_submatrix_equiv_equiv]

private theorem fieldImage_minor (hn : 0 < n) (hkn : k ≤ n) (θ : ℕ)
    (x y : Fin n → ℤ) (j : Cols k n) :
    ((((pairRows hkn θ (x,y)).submatrix id j).det:ℤ):ℚ) =
      ((MaynardTypeIIGeometry.tailRows hn hkn (θ:ℚ)
        (fieldImage hn θ x) (fieldImage hn θ y)).submatrix id j).det := by
  rw [fieldImage_eq,fieldImage_eq,← rawTail_eq_actual, Int.cast_det]
  apply congrArg Matrix.det
  ext i r
  cases i <;>
    simp only [pairRows,rawTail,rawMatrix,Matrix.submatrix_apply,Matrix.map_apply,Matrix.of_apply,
      Sum.elim_inl,Sum.elim_inr,id_eq] <;>
    split_ifs <;> simp

theorem nondegenerate_direction (hk : 1 ≤ k) (hn : 3*k ≤ n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    (x : Fin n → ℤ) (hx : x ≠ 0) (v : Fin (k+1) → Fin n → ℤ)
    (hv : LinearIndependent ℤ v) :
    ∃ (c : Fin k → ℤ) (j : Cols k n), (∀ i, 0 ≤ c i ∧ c i ≤ (k:ℤ)) ∧
      ((pairRows (by omega : k ≤ n) θ
        (x,v (Fin.last k) + ∑ i : Fin k, c i • v i.castSucc)).submatrix id j).det ≠ 0 := by
  let hn0 : 0 < n := by omega
  let hkn : k ≤ n := by omega
  let F := fieldImage hn0 θ
  have hx' : F x ≠ 0 := by
    let e : (Fin n → ℚ) ≃ₗ[ℚ] RadicalAlgebra n θ := (basis hn0 (θ:ℚ)).equivFun.symm
    intro h
    have he : (fun i => (x i:ℚ)) = 0 := e.injective (h.trans (map_zero e).symm)
    exact hx (funext fun i => Int.cast_injective (α:=ℚ) (congrFun he i))
  obtain ⟨c,j,hc,hj⟩ := field_direction hk hn hθ _ hx' _ (fieldImage_independent hn0 θ v hv)
  let y := v (Fin.last k) + ∑ i : Fin k, c i • v i.castSucc
  have he : F y = F (v (Fin.last k)) + ∑ i : Fin k, (c i:ℚ) • F (v i.castSucc) := by
    simp only [y,map_add,map_sum,map_zsmul,Int.cast_smul_eq_zsmul]
  refine ⟨c,j,hc,fun h => hj ?_⟩
  have h' : ((pairRows hkn θ (y,x)).submatrix id j).det = 0 :=
    abs_eq_zero.mp ((swap_minor hkn θ y x j).trans (by rw [show
      ((pairRows hkn θ (x,y)).submatrix id j).det = 0 from h,abs_zero]))
  rw [←he,←fieldImage_minor hn0 hkn θ y x j,h',Int.cast_zero]


def niceConstant (m k : ℕ) : ℝ :=
  reductionConstant m * (1 + (k:ℝ)^2 * reductionConstant m)

theorem niceConstant_ge_one (m k : ℕ) : 1 ≤ niceConstant m k := by
  have h := reductionConstant_ge_one m
  exact one_le_mul_of_one_le_of_one_le h (le_add_of_nonneg_right (by positivity))

private theorem expansion_le_nice (m k : ℕ) : 1 + (k:ℝ)^2 ≤ niceConstant m k := by
  have h := reductionConstant_ge_one m
  apply (add_le_add le_rfl (le_mul_of_one_le_right (sq_nonneg (k:ℝ)) h)).trans
  exact le_mul_of_one_le_left (by positivity) h

variable {U : Matrix (Fin k) (Fin n) ℤ}

def displacement (hn : 3*k < n) (b : Basis (Fin (n-k)) ℤ U.mulVecLin.ker)
    (t : Fin k → ℤ) : U.mulVecLin.ker :=
  ∑ i : Fin k, t i • b ⟨i.val,by omega⟩

structure IsNice (hk : 1 ≤ k) (hn : 3*k < n) (θ : ℕ)
    (b c : Basis (Fin (n-k)) ℤ U.mulVecLin.ker) : Prop where
  fixed : ∀ i : Fin (n-k), i.val ≠ k → c i = b i
  changed : ∃ t : Fin k → ℤ, (∀ i, 0 ≤ t i ∧ t i ≤ (k:ℤ)) ∧
    c ⟨k,by omega⟩ = b ⟨k,by omega⟩ + displacement hn b t
  minor : ∃ j : Cols k n, directionMinor (by omega : k ≤ n) θ (kernelColumns U c).col
    ⟨0,by omega⟩ ⟨k,by omega⟩ j ≠ 0
  length_upper : ∀ i, basisLength c i ≤ niceConstant (n-k) k * basisLength b i
  length_lower : ∀ i, basisLength b i ≤ niceConstant (n-k) k * basisLength c i
  coordinate : ∀ x : U.mulVecLin.ker, ∀ i, |((c.repr x i:ℤ):ℝ)| * basisLength b i ≤
    niceConstant (n-k) k * ‖euclidean x.val‖

theorem choose_displacement (hk : 1 ≤ k) (hn : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) (b : Basis (Fin (n-k)) ℤ U.mulVecLin.ker) :
    ∃ (t : Fin k → ℤ) (j : Cols k n), (∀ i, 0 ≤ t i ∧ t i ≤ (k:ℤ)) ∧
      ((pairRows (by omega : k ≤ n) θ
        ((b ⟨0,by omega⟩).val,(b ⟨k,by omega⟩ + displacement hn b t).val)).submatrix id j).det ≠ 0 := by
  let f := Fin.castLE (by omega : k+1 ≤ n-k)
  let v := (kernelColumns U b).col ∘ f
  have hv : LinearIndependent ℤ v :=
    (independent_kernelColumns U b).comp _ (Fin.castLE_injective _)
  have hx : (b ⟨0,by omega⟩).val ≠ 0 := fun h => b.ne_zero _ (Subtype.ext h)
  obtain ⟨t,j,ht,hj⟩ := nondegenerate_direction hk (by omega : 3*k ≤ n) hθ _ hx v hv
  refine ⟨t,j,ht,?_⟩
  simp only [displacement,Submodule.coe_add,Submodule.coe_sum,Submodule.coe_smul_of_tower]
  exact hj

private theorem displacement_ker (hk : 1 ≤ k) (hn : 3*k < n)
    (b : Basis (Fin (n-k)) ℤ U.mulVecLin.ker) (t : Fin k → ℤ) :
    b.coord ⟨k,by omega⟩ (displacement hn b t) = 0 := by
  rw [displacement,map_sum]
  apply sum_eq_zero
  intro i _
  have hne : (⟨i.val,by omega⟩:Fin (n-k)) ≠ ⟨k,by omega⟩ := by
    intro he
    exact i.isLt.ne (congrArg Fin.val he)
  rw [map_zsmul,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply,ite_eq_right hne,smul_zero]

private theorem displacement_length {b : Basis (Fin (n-k)) ℤ U.mulVecLin.ker} (hk : 1 ≤ k)
    (hn : 3*k < n) (hb : IsReduced b) (t : Fin k → ℤ) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ (k:ℤ)) :
    ‖euclidean (displacement hn b t).val‖ ≤ (k:ℝ)^2 * basisLength b ⟨k,by omega⟩ := by
  let r : Fin (n-k) := ⟨k,by omega⟩
  simp only [displacement,Submodule.coe_sum,Submodule.coe_smul_of_tower,map_sum,map_zsmul]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _i : Fin k, (k:ℝ) * basisLength b r := by
      apply sum_le_sum
      intro i _
      have hti : |(t i:ℝ)| ≤ k := by exact_mod_cast (abs_of_nonneg (ht i).1).le.trans (ht i).2
      rw [norm_zsmul ℝ,Real.norm_eq_abs]
      exact mul_le_mul hti (hb.sorted (show (⟨i.val,by omega⟩:Fin (n-k)) ≤ r from i.isLt.le))
        (norm_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sq,mul_assoc]

private theorem inverse_length {b : Basis (Fin (n-k)) ℤ U.mulVecLin.ker} (hb : IsReduced b)
    (r : Fin (n-k)) (w : U.mulVecLin.ker) (hw : b.coord r w = 0)
    (hw' : ‖euclidean w.val‖ ≤ (k:ℝ)^2 * basisLength b r)
    (x : U.mulVecLin.ker) :
    ‖euclidean ((LinearEquiv.transvection hw).symm x).val‖ ≤
      (1+(k:ℝ)^2 * reductionConstant (n-k)) * ‖euclidean x.val‖ := by
  have he : (LinearEquiv.transvection hw).symm x = x + b.coord r x • (-w) := rfl
  rw [he,Submodule.coe_add,Submodule.coe_smul_of_tower,Submodule.coe_neg,map_add,map_zsmul,map_neg]
  apply (norm_add_le ..).trans
  rw [norm_zsmul ℝ,Real.norm_eq_abs,norm_neg,Basis.coord_apply]
  calc
    _ ≤ ‖euclidean x.val‖ + |((b.repr x r:ℤ):ℝ)| * ((k:ℝ)^2 * basisLength b r) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hw' (abs_nonneg _))
    _ = ‖euclidean x.val‖ + (k:ℝ)^2 * (|((b.repr x r:ℤ):ℝ)| * basisLength b r) := by ring
    _ ≤ ‖euclidean x.val‖ + (k:ℝ)^2 * (reductionConstant (n-k) * ‖euclidean x.val‖) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hb.coordinate x r) (sq_nonneg _))
    _ = _ := by ring


theorem exists_nice_basis (hk : 1 ≤ k) (hn : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ)
    {b : Basis (Fin (n-k)) ℤ U.mulVecLin.ker} (hb : IsReduced b) :
    ∃ c : Basis (Fin (n-k)) ℤ U.mulVecLin.ker, IsNice hk hn θ b c := by
  obtain ⟨t,j,ht,hj⟩ := choose_displacement hk hn hθ b
  let r : Fin (n-k) := ⟨k,by omega⟩
  let w := displacement hn b t
  have hw : b.coord r w = 0 := displacement_ker hk hn b t
  have hw' : ‖euclidean w.val‖ ≤ (k:ℝ)^2 * basisLength b r :=
    displacement_length hk hn hb t ht
  let e := LinearEquiv.transvection hw
  let c := b.map e
  have he (i : Fin (n-k)) : c i = b i + b.coord r (b i) • w := by
    rw [show c = b.map e from rfl,Basis.map_apply]
    exact LinearEquiv.transvection.apply hw (b i)
  have hfix (i : Fin (n-k)) (hi : i.val ≠ k) : c i = b i := by
    have hne : i ≠ r := fun h => hi (congrArg Fin.val h)
    rw [he,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply,ite_eq_right hne,zero_smul,add_zero]
  have hchange : c r = b r + w := by
    rw [he,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply,ite_eq_left rfl,one_smul]
  have hcoord (x : U.mulVecLin.ker) (i : Fin (n-k)) :
      |((c.repr x i:ℤ):ℝ)| * basisLength b i ≤ niceConstant (n-k) k * ‖euclidean x.val‖ := by
    have hC := zero_le_one.trans (reductionConstant_ge_one (n-k))
    change |((b.repr (e.symm x) i:ℤ):ℝ)| * basisLength b i ≤ _
    rw [niceConstant,mul_assoc]
    exact (hb.coordinate (e.symm x) i).trans
      (mul_le_mul_of_nonneg_left (inverse_length hb r w hw hw' x) hC)
  refine ⟨c,hfix,⟨t,ht,hchange⟩,⟨j,?_⟩,?_,?_,hcoord⟩
  · let o : Fin (n-k) := ⟨0,by omega⟩
    change ((pairRows (by omega : k ≤ n) θ ((c o).val,(c r).val)).submatrix id j).det ≠ 0
    rw [hfix o (by change 0 ≠ k; omega),hchange]
    exact hj
  · intro i
    by_cases hi : i.val = k
    · have hir : i = r := Fin.ext hi
      subst i
      change ‖euclidean (c r).val‖ ≤ _
      rw [hchange,Submodule.coe_add,map_add]
      calc
        _ ≤ ‖euclidean (b r).val‖ + ‖euclidean w.val‖ := norm_add_le ..
        _ ≤ basisLength b r + (k:ℝ)^2 * basisLength b r := by exact add_le_add le_rfl hw'
        _ = (1+(k:ℝ)^2) * basisLength b r := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (expansion_le_nice _ _) (basisLength_pos b r).le
    · have hsame : basisLength c i = basisLength b i := by rw [basisLength,hfix i hi]; rfl
      rw [hsame]
      exact le_mul_of_one_le_left (basisLength_pos b i).le (niceConstant_ge_one _ _)
  · intro i
    simpa only [Basis.repr_self,Finsupp.single_eq_same,Int.cast_one,abs_one,one_mul,basisLength]
      using hcoord (c i) i

theorem exists_nice_tail_basis (hk : 1 ≤ k) (hn : 3*k < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) {a : Fin n → ℤ} (ha : a ≠ 0) :
    let A := tailRows (by omega : k ≤ n) (θ:ℤ) a
    ∃ b c : Basis (Fin (n-k)) ℤ A.mulVecLin.ker, IsReduced b ∧ IsNice hk hn θ b c := by
  obtain ⟨b,hb⟩ := exists_tail_basis (by omega : k ≤ n) (by omega) hθ ha
  obtain ⟨c,hc⟩ := exists_nice_basis hk hn hθ hb
  exact ⟨b,c,hb,hc⟩

variable {hk : 1 ≤ k} {hn : 3*k < n} {b c : Basis (Fin (n-k)) ℤ U.mulVecLin.ker}

private theorem real_independent (b : Basis (Fin (n-k)) ℤ U.mulVecLin.ker) :
    LinearIndependent ℝ (fun i => euclidean (b i).val) :=
  MaynardEuclideanLattice.intColumn_linearIndependent (kernelColumns U b) (independent_kernelColumns U b)

theorem IsNice.covolume_eq (hc : IsNice hk hn θ b c) : kernelCovolume U c = kernelCovolume U b := by
  let r : Fin (n-k) := ⟨k,by omega⟩
  let a := fun i => ((b.repr (c r) i:ℤ):ℝ)
  let v := fun i => euclidean (b i).val
  have har : a r = 1 := by
    obtain ⟨t,_,ht⟩ := hc.changed
    change ((b.coord r (c r):ℤ):ℝ) = 1
    have h₀ : b.coord r (displacement hn b t) = 0 := displacement_ker hk hn b t
    rw [show c r = b r + displacement hn b t from ht,map_add,h₀,add_zero,Basis.coord_apply,
      Basis.repr_self,Finsupp.single_eq_same,Int.cast_one]
  have hsum : (∑ i, a i • v i) = euclidean (c r).val := by
    have he := congrArg (fun y : U.mulVecLin.ker => euclidean y.val) (b.sum_repr (c r))
    simpa only [a,v,Int.cast_smul_eq_zsmul,Submodule.coe_sum,Submodule.coe_smul_of_tower,
      map_sum,map_zsmul] using he
  have he : (fun i => euclidean (c i).val) = Function.update v r (∑ i, a i • v i) := by
    funext i
    by_cases hi : i = r
    · subst i
      rw [Function.update_self,hsum]
    · rw [Function.update_of_ne hi,hc.fixed i (fun h => hi (Fin.ext h))]
  rw [covolume_eq_gram,covolume_eq_gram,he,
    MaynardGramCoordinates.gram_det_update v (real_independent b),har,one_pow,one_mul]

theorem IsNice.product_bound (hc : IsNice hk hn θ b c) (hb : IsReduced b) :
    (∏ i, basisLength c i) ≤ niceConstant (n-k) k * reductionConstant (n-k) * kernelCovolume U c := by
  let r : Fin (n-k) := ⟨k,by omega⟩
  have he : ∏ i ∈ univ.erase r, basisLength c i = ∏ i ∈ univ.erase r, basisLength b i := by
    apply prod_congr rfl
    intro i hi
    rw [basisLength,hc.fixed i (fun h => (mem_erase.mp hi).1 (Fin.ext h))]
    rfl
  rw [hc.covolume_eq,← mul_prod_erase _ _ (mem_univ r),he]
  apply (mul_le_mul_of_nonneg_right (hc.length_upper r)
    (prod_nonneg (fun i _ => (basisLength_pos b i).le))).trans
  rw [mul_assoc,mul_prod_erase _ _ (mem_univ r),mul_assoc]
  exact mul_le_mul_of_nonneg_left hb.product_le (zero_le_one.trans (niceConstant_ge_one ..))

theorem IsNice.real_coordinate (hc : IsNice hk hn θ b c) (hb : IsReduced b)
    (t : Fin (n-k) → ℝ) (i : Fin (n-k)) :
    |t i| * basisLength c i ≤ niceConstant (n-k) k * reductionConstant (n-k) *
      ‖∑ r, t r • euclidean (c r).val‖ := by
  have hprod := hc.product_bound hb
  rw [covolume_eq_gram] at hprod
  exact MaynardGramCoordinates.real_bound _ (real_independent c) hprod t i

theorem IsNice.real_length_sum (hc : IsNice hk hn θ b c) (hb : IsReduced b)
    (t : Fin (n-k) → ℝ) :
    ∑ i, ‖t i • euclidean (c i).val‖ ≤
      ((n-k:ℕ):ℝ) * (niceConstant (n-k) k * reductionConstant (n-k)) *
        ‖∑ r, t r • euclidean (c r).val‖ := by
  simp only [norm_smul,Real.norm_eq_abs]
  apply (sum_le_sum (fun i _ => hc.real_coordinate hb t i)).trans
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc,le_refl]

end
end MaynardNiceKernel
