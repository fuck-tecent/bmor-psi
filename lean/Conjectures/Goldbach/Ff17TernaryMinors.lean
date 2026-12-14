import Mathlib
open Matrix Polynomial Finset
namespace Conjectures.Goldbach.Ff17TernaryMinors_aux
variable {K : Type} [Field K] {m l : ℕ}
theorem block (A : Matrix (Fin m ⊕ Fin l) (Fin m) K)
    (B C : Matrix (Fin m ⊕ Fin l) (Fin l) K)
    (h : (fromCols A B).det ≠ 0) (z : Cᵀ * A = 0) (t : (Cᵀ * B).det = 1) :
    (Cᵀ * C).det * (fromCols A B).det ^ 2 = (Aᵀ * A).det := by
  let V := fromCols A B
  let D := (V⁻¹).submatrix Sum.inl id
  have da : D * A = 1 := by
    ext i j
    have p := congrArg (fun M : Matrix _ _ K => M (Sum.inl i) (Sum.inl j))
      (nonsing_inv_mul V (isUnit_iff_ne_zero.mpr h))
    simpa only [Matrix.mul_apply,D,V,Matrix.one_apply,submatrix_apply,id_eq,fromCols_apply_inl,Sum.inl.injEq] using p
  have p : (fromRows D Cᵀ).det * V.det = 1 := by
    unfold V
    rw [← det_mul, fromRows_mul_fromCols, z, det_fromBlocks_zero₂₁, da,t,det_one,one_mul]
  have q : (fromRows D Cᵀ).det * (fromCols A C).det = (Cᵀ * C).det := by
    rw [← det_mul, fromRows_mul_fromCols, z, det_fromBlocks_zero₂₁, da,det_one,one_mul]
  have r : (fromCols A C).det * V.det = (Aᵀ * A).det := by
    unfold V
    rw [← det_transpose (fromCols A C), ← det_mul, transpose_fromCols,
      fromRows_mul_fromCols,z,det_fromBlocks_zero₂₁,t,mul_one]
  change _ * V.det ^ 2 = _
  rw [← q, ← r]
  linear_combination (fromCols A C).det * V.det * p

noncomputable def ffGram (x : Fin m ⊕ Fin l → K) (n : ℕ) (w : K → K) :=
  Matrix.of fun i j : Fin n => ∑ k, w (x k) * x k ^ (i.val+j.val)

theorem ident (x : Fin m ⊕ Fin l → K) (hx : Function.Injective x)
    (P : K[X]) (hp : P = Lagrange.nodal univ x) :
    (ffGram x l (fun y => (P.derivative.eval y ^ 2)⁻¹)).det *
      (ffGram x (m+l) (fun _ => 1)).det = (ffGram x m (fun _ => 1)).det ∧
      (ffGram x (m+l) (fun _ => 1)).det ≠ 0 := by
  classical
  let e : Fin m ⊕ Fin l ≃ Fin (m+l) :=
    (Equiv.sumCongr (Equiv.refl _) (Fin.revPerm)).trans finSumFinEquiv
  let A := Matrix.of fun k (i : Fin m) => x k ^ i.val
  let B := Matrix.of fun k (i : Fin l) => x k ^ (m + i.rev.val)
  let T := Matrix.of fun k (i : Fin l) => x k ^ i.val / P.derivative.eval (x k)
  have v : fromCols A B = (vandermonde (x ∘ e.symm)).submatrix e e := by
    ext i j
    cases i <;> cases j <;> simp [vandermonde_apply,A,B,e,Fin.revPerm]
  have h : (fromCols A B).det ≠ 0 := by
    rw [v,det_submatrix_equiv_self]
    exact det_vandermonde_ne_zero_iff.mpr (hx.comp e.symm.injective)
  have g : (ffGram x (m+l) (fun _ => 1)).det = (fromCols A B).det ^ 2 := by
    rw [← det_submatrix_equiv_self e, sq, ← det_transpose (fromCols A B)]
    rw [det_transpose]
    conv_rhs => lhs; rw [← det_transpose]
    rw [← det_mul,v]
    congr 1
    ext i j
    simp only [ffGram,Matrix.mul_apply,vandermonde_apply,pow_add,submatrix_apply,transpose_apply,Function.comp_apply,Equiv.symm_apply_apply,of_apply,one_mul]
  have mom (n : ℕ) (hn : n < m+l) :
      (∑ k, x k ^ n / P.derivative.eval (x k)) = if m+l-1 = n then 1 else 0 := by
    have a := Lagrange.coeff_eq_sum (s := univ) hx.injOn (P := (X : K[X]) ^ n)
      (by simp; exact_mod_cast hn)
    simp only [card_univ,Fintype.card_sum,Fintype.card_fin,coeff_X_pow,eval_pow,eval_X] at a
    rw [a]
    apply sum_congr rfl
    intro i hi
    rw [hp,Lagrange.eval_nodal_derivative_eval_node_eq hi]
    simp [Lagrange.nodal,eval_prod]
  have z : Tᵀ * A = 0 := by
    ext i j
    simp only [Matrix.mul_apply,transpose_apply,T,A,of_apply,div_mul_eq_mul_div,← pow_add,Matrix.zero_apply]
    rw [mom _ (by omega),if_neg (by omega)]
  have t : (Tᵀ * B).det = 1 := by
    have u : (Tᵀ * B).IsLowerTriangular := by
      intro i j hij
      change i < j at hij
      simp only [Matrix.mul_apply,transpose_apply,T,B,of_apply,div_mul_eq_mul_div,← pow_add,Fin.val_rev]
      rw [mom _ (by omega),if_neg (by omega)]
    rw [det_of_isLowerTriangular _ u]
    apply prod_eq_one
    intro i _
    simp only [Matrix.mul_apply,transpose_apply,T,B,of_apply,div_mul_eq_mul_div,← pow_add,Fin.val_rev]
    rw [mom _ (by omega),if_pos (by omega)]
  have a : ffGram x m (fun _ => 1) = Aᵀ * A := by ext; simp [ffGram,A,Matrix.mul_apply,pow_add]
  have c : ffGram x l (fun y => (P.derivative.eval y ^ 2)⁻¹) = Tᵀ * T := by
    ext i j
    simp only [ffGram,T,of_apply,Matrix.mul_apply,transpose_apply,pow_add]
    apply sum_congr rfl
    intro k _
    simp only [div_eq_mul_inv,sq,mul_inv]
    ring
  rw [g,a,c]
  exact ⟨block A B T h z t,pow_ne_zero _ h⟩

theorem descend [DecidableEq K] [Algebra (ZMod 3) K] [CharP K 3] [IsAlgClosed K] (F : (ZMod 3)[X]) (n : ℕ) :
    let f := algebraMap (ZMod 3) K
    let P := F.map f
    ∃ a : ZMod 3, f a = (Matrix.of fun i j : Fin n =>
      ∑ x ∈ P.roots.toFinset, (1 : K) * x ^ (i.val+j.val)).det := by
  classical
  intro f P
  let r := frobenius K 3
  have rf : r.comp f = f := by
    ext a
    rw [← ZMod.natCast_zmod_val a]
    simp only [map_natCast]
  have rp : P.map r = P := by unfold P; rw [Polynomial.map_map,rf]
  have rs : P.roots.toFinset.image r = P.roots.toFinset := by
    rw [← Multiset.toFinset_map, ← (IsAlgClosed.splits P).roots_map,rp]
  let M := Matrix.of fun i j : Fin n =>
      ∑ x ∈ P.roots.toFinset, (1 : K) * x ^ (i.val+j.val)
  have rm : r.mapMatrix M = M := by
    ext i j
    change r (∑ x ∈ P.roots.toFinset, (1 : K) * x ^ (i.val+j.val)) = _
    rw [map_sum]
    simp only [map_mul,map_one,map_pow,M,of_apply]
    exact (sum_image (f := fun x : K => 1 * x ^ (i.val+j.val))
      (s := P.roots.toFinset) r.injective.injOn).symm.trans (by rw [rs])
  have h : M.det ^ 3 = M.det := (r.map_det M).trans (by rw [rm])
  have hh : M.det * (M.det - 1) * (M.det + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hh with h1|h1
  · rcases mul_eq_zero.mp h1 with h2|h2
    · exact ⟨0,(map_zero f).trans h2.symm⟩
    · exact ⟨1,(map_one f).trans (sub_eq_zero.mp h2).symm⟩
  · exact ⟨-1,by rw [map_neg,map_one]; exact (eq_neg_of_add_eq_zero_left h1).symm⟩
end Conjectures.Goldbach.Ff17TernaryMinors_aux
open Conjectures.Goldbach.Ff17TernaryMinors_aux


theorem Conjectures.Goldbach.Ff17TernaryMinors : (by
  classical
  exact
    ∀ F : Polynomial (ZMod 3), F.Monic → Squarefree F →
    ∀ l : ℕ, 1 ≤ l → l < F.natDegree →
    let K := AlgebraicClosure (ZMod 3)
    let P := F.map (algebraMap (ZMod 3) K)
    let roots := P.roots.toFinset
    let B := fun (n : ℕ) (w : K → K) =>
      Matrix.det (Matrix.of (fun i j : Fin n =>
        ∑ x ∈ roots, w x * x ^ (i.val + j.val)))
    let f := algebraMap (ZMod 3) K
    ∃ a b c : ZMod 3,
      f a = B (F.natDegree-l) (fun _ => 1) ∧
      f b = B F.natDegree (fun _ => 1) ∧
      f c = B l (fun x => (P.derivative.eval x ^ 2)⁻¹) ∧
      legendreSym 3 a.val * legendreSym 3 b.val = legendreSym 3 c.val) := by

  classical
  intro F hm hs l hl hd K P roots B f
  have sp := IsAlgClosed.splits P
  have nd : P.roots.Nodup := Polynomial.nodup_roots
    (PerfectField.separable_iff_squarefree.mpr hs).map
  let m := F.natDegree - l
  have md : m+l = F.natDegree := Nat.sub_add_cancel hd.le
  have card : roots.card = F.natDegree := by
    unfold roots
    rw [Multiset.toFinset_card_of_nodup nd,← sp.natDegree_eq_card_roots]
    exact natDegree_map _
  let e := Fintype.equivOfCardEq (α := Fin m ⊕ Fin l) (β := ↥roots)
    (by simp [card,md])
  let x := fun i => (e i).val
  have hp : P = Lagrange.nodal univ x := by
    calc
      P = ∏ y ∈ roots, (X - C y) := by
        unfold roots
        rw [Finset.prod_eq_multiset_prod,Multiset.toFinset_val,Multiset.dedup_eq_self.mpr nd]
        exact sp.eq_prod_roots_of_monic (hm.map _)
      _ = _ := by
        rw [← prod_attach]
        exact (Equiv.prod_comp e (fun y : ↥roots => X - C (y.val))).symm
  have bg (n) (w : K → K) : B n w = (ffGram x n w).det := by
    unfold B ffGram
    congr 1
    ext i j
    simp only [of_apply]
    rw [← sum_attach]
    exact (Equiv.sum_comp e (fun y : ↥roots => w y.val * y.val ^ (i.val+j.val))).symm
  obtain ⟨h,hb⟩ := ident x (Subtype.val_injective.comp e.injective) P hp
  rw [md, ← bg, ← bg, ← bg] at h
  rw [md, ← bg] at hb
  obtain ⟨a,ha⟩ := descend (K := K) F m
  obtain ⟨b,hb'⟩ := descend (K := K) F F.natDegree
  refine ⟨a,b,a*b,ha,hb',?_,?_⟩
  · change f a = B m (fun _ => 1) at ha
    change f b = B F.natDegree (fun _ => 1) at hb'
    have bn : b ≠ 0 := by intro hz; rw [hz,map_zero] at hb'; exact hb hb'.symm
    have bb : b*b = 1 := by
      have hb2 := FiniteField.pow_card_sub_one_eq_one b bn
      simpa [ZMod.card, pow_two] using hb2
    rw [map_mul,ha,hb',← h,mul_assoc,← hb',← map_mul,bb,map_one,mul_one]
  · rw [← legendreSym.mul]
    simp only [legendreSym,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val]
