import Mathlib
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P005
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Span
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P001
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P021
import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14P002
-- OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0 (see LICENSE).
-- Modified for version 4.36.0. Merged, pruned and adapted for B14.

-- Shared.PolyAction.Rect
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction.Rect

open Matrix
open scoped Kronecker

variable {I J K R : Type*}

open Classical in
def select (R : Type*) [Zero R] [One R] (f : I → J) : Matrix I J R :=
  (1 : Matrix J J R).submatrix f id

section
variable [Semiring R]

lemma select_apply [DecidableEq J] (f : I → J) (i j) :
    select R f i j = if f i = j then (1 : R) else 0 := by
  unfold select
  simp [Matrix.one_apply]

lemma select_mulVec [Fintype J] (f : I → J) (x : J → R) :
    select R f *ᵥ x = x ∘ f := by
  classical
  ext
  simp [mulVec, dotProduct, select_apply]

lemma select_mul_apply [Fintype J] (f : I → J) (A : Matrix J K R) (i k) :
    (select R f * A) i k = A (f i) k := by
  classical
  simp [Matrix.mul_apply, select_apply]

lemma mul_select_apply [Fintype I] (A : Matrix K I R) (f : I ↪ J) (k i) :
    (A * select R f) k (f i) = A k i := by
  classical
  simp [Matrix.mul_apply, select_apply]

lemma mul_select_notMem [Fintype I] (A : Matrix K I R) (f : I → J) (k)
    {j} (hj : j ∉ Set.range f) :
    (A * select R f) k j = 0 := by
  classical
  simp [Matrix.mul_apply, select_apply, show ∀ i, f i ≠ j from fun i h => hj ⟨i,h⟩]

lemma map_select {S : Type*} [Semiring S] (φ : R →+* S) (f : I → J) :
    (select R f).map φ = select S f := by
  classical
  ext
  simp [select_apply, apply_ite φ]

lemma select_prod {L : Type*} (f : I → J) (g : K → L) :
    select R (Prod.map f g) = select R f ⊗ₖ select R g := by
  classical
  ext ⟨i,k⟩ ⟨j,l⟩
  simp [select_apply, ← ite_and, and_comm]

lemma select_id [DecidableEq I] :
    select R (id : I → I) = 1 := by
  ext
  simp [select_apply, Matrix.one_apply]

end

variable {σ τ : Type*} [Fintype σ] [Fintype τ] {a b d : ℕ}

lemma degree_sumElim (m : σ →₀ ℕ) (n : τ →₀ ℕ) :
    (m.sumElim n).degree = m.degree + n.degree := by
  simp [Finsupp.degree_eq_sum, Fintype.sum_sum_type]

def fuse (h : a+b ≤ d) : Mon σ a × Mon τ b ↪ Mon (σ ⊕ τ) d where
  toFun mn := ⟨mn.1.val.sumElim mn.2.val, by
    rw [degree_sumElim]
    exact (add_le_add mn.1.le mn.2.le).trans h⟩
  inj' := by
    intro p q e
    have : (p.1.val, p.2.val) = (q.1.val, q.2.val) :=
      Finsupp.sumFinsuppEquivProdFinsupp.symm.injective (congrArg Mon.val e)
    exact Prod.ext (Mon.ext (congrArg Prod.fst this)) (Mon.ext (congrArg Prod.snd this))

lemma degree_fuse (h : a+b ≤ d) (mn : Mon σ a × Mon τ b) :
    (fuse h mn).val.degree = mn.1.val.degree + mn.2.val.degree :=
  degree_sumElim _ _

def split : Mon (σ ⊕ τ) d ↪ Mon σ d × Mon τ d where
  toFun m :=
    let p := Finsupp.sumFinsuppEquivProdFinsupp m.val
    have h : p.1.degree + p.2.degree ≤ d := by
      rw [← degree_sumElim, show p.1.sumElim p.2 = m.val from
        Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply _]
      exact m.le
    (⟨p.1, by omega⟩, ⟨p.2, by omega⟩)
  inj' := by
    intro m m' e
    apply Mon.ext
    exact Finsupp.sumFinsuppEquivProdFinsupp.injective
      (congrArg (Prod.map Mon.val Mon.val) e)

def ev [CommMonoid R] (a b : ℕ) (x : σ → R) (y : τ → R)
    (mn : Mon σ a × Mon τ b) : R :=
  evalVec a x mn.1 * evalVec b y mn.2

section
variable [CommSemiring R]

lemma select_fuse_evalVec (h : a+b ≤ d) (x : σ → R) (y : τ → R) :
    select R (fuse h) *ᵥ evalVec d (Sum.elim x y) = ev a b x y := by
  rw [select_mulVec]
  ext
  simp [fuse, ev, evalVec_prod, Fintype.prod_sum_type] <;> rfl

lemma select_split_ev (x : σ → R) (y : τ → R) :
    select R split *ᵥ ev d d x y = evalVec d (Sum.elim x y) := by
  rw [select_mulVec]
  ext
  simp [Rect.split, ev, evalVec_prod, Fintype.prod_sum_type]

lemma affMat_one_mulVec_ev [DecidableEq τ]
    (M : Matrix σ σ R) (c : σ → R) (x : σ → R) (y : τ → R) :
    (affMat a M c ⊗ₖ (1 : Matrix (Mon τ b) _ R)) *ᵥ ev a b x y =
    ev a b (M *ᵥ x + c) y := by
  ext ⟨m,n⟩
  rw [ev, ← affMat_mulVec_evalVec]
  simp [mulVec, dotProduct, ev, Fintype.sum_prod_type, Matrix.one_apply,
    Finset.sum_mul, mul_assoc]

end

lemma ev_ext [Field K] [Infinite K] {A B : Matrix I (Mon σ a × Mon τ b) K}
    (h : ∀ x y, A *ᵥ ev a b x y = B *ᵥ ev a b x y) : A = B := by
  classical
  have : A * select K (fuse (σ := σ) (τ := τ) (a := a) (b := b) (d := a + b) le_rfl) = B * select K (fuse (σ := σ) (τ := τ) (a := a) (b := b) (d := a + b) le_rfl) := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext_on (span_evalVec (a+b))
    rintro _ ⟨x, rfl⟩
    rw [← Sum.elim_comp_inl_inr x]
    simp only [Matrix.toLin'_apply, ← mulVec_mulVec, select_fuse_evalVec]
    exact h _ _
  ext
  rw [← mul_select_apply A (fuse (σ := σ) (τ := τ) (a := a) (b := b) (d := a + b) le_rfl), this, mul_select_apply]

end OAI.NumberTheory.Transcendence.PolyAction.Rect
end
end
end

-- MumfordTate.L.TapeAlgebra
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L

open scoped Kronecker Polynomial PowerSeries

variable {K I J S T : Type}

section Pack
variable [CommSemiring K]

def pack (n : ℕ) (A : Matrix I J K⟦X⟧) : Matrix (Fin n × I) J K :=
  Matrix.of fun i j => PowerSeries.coeff i.1 (A i.2 j)

theorem pack_apply (n : ℕ) (A : Matrix I J K⟦X⟧) (i j) :
    pack n A i j = PowerSeries.coeff i.1 (A i.2 j) := rfl

def asSeries (A : Matrix I J K[X]) : Matrix I J K⟦X⟧ :=
  A.map Polynomial.coeToPowerSeries.ringHom

def packPoly (n : ℕ) (A : Matrix I J K[X]) : Matrix (Fin n × I) J K :=
  pack n (asSeries A)

theorem packPoly_apply (n : ℕ) (A : Matrix I J K[X]) (i j) :
    packPoly n A i j = (A i.2 j).coeff i.1 :=
  Polynomial.coeff_coe ..

@[simp] theorem asSeries_apply (A : Matrix I J K[X]) (i j) :
    asSeries A i j = A i j := rfl

theorem asSeries_mul [Fintype S] (A : Matrix I S K[X]) (B : Matrix S J K[X]) :
    asSeries (A * B) = asSeries A * asSeries B :=
  Matrix.map_mul (f := Polynomial.coeToPowerSeries.ringHom) ..

variable {n : ℕ}

def unpack (M : Matrix (Fin n × I) J K) : Matrix I J K[X] :=
  Matrix.of fun i j => ∑ k, Polynomial.monomial (k : Fin n) (M (k,i) j)

theorem coeff_unpack (M : Matrix (Fin n × I) J K) (i j) (k : ℕ) :
    (unpack M i j).coeff k = if h : k < n then M (⟨k,h⟩, i) j else 0 := by
  simp only [unpack, Matrix.of_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
  split
  · next h =>
      have (x : Fin n) : x.val = k ↔ x = ⟨k,h⟩ := by rw [Fin.ext_iff]
      simp [this]
  · exact Finset.sum_eq_zero fun _ _ => ite_eq_right (by omega)

theorem degree_unpack (M : Matrix (Fin n × I) J K) (i j) :
    (unpack M i j).degree < n := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  exact fun k hk => by rw [coeff_unpack, dite_eq_right (not_lt.mpr hk)]

@[simp] theorem packPoly_unpack (M : Matrix (Fin n × I) J K) :
    packPoly n (unpack M) = M := by
  ext ⟨k,i⟩ j
  simp [packPoly_apply, coeff_unpack]

theorem unpack_packPoly (A : Matrix I J K[X]) (h : ∀ i j, (A i j).degree < n) :
    unpack (packPoly n A) = A := by
  ext i j k
  rw [coeff_unpack]
  split
  · exact packPoly_apply ..
  · exact ((Polynomial.degree_lt_iff_coeff_zero ..).mp (h i j) k (by omega)).symm

end Pack

section Conv
open PowerSeries

variable [CommSemiring K] {n m l : ℕ}

theorem coeff_mul_range (d n : ℕ) (a b : K⟦X⟧)
    (h : ∀ k, n ≤ k → k ≤ d → coeff k b = 0) :
    (∑ k : Fin n, (if k.val ≤ d then coeff (d-k) a else 0) * coeff k b)
      = coeff d (a*b) := by
  rw [mul_comm a, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr_of_eq_on_inter <;>
    simp only [Finset.mem_range] <;> intro k hk hk'
  · simp [hk, show ¬k ≤ d by omega]
  · rw [h k (by omega) (by omega), zero_mul]
  · simp only [hk, ↓reduceDIte, show k ≤ d by omega, ↓reduceIte, mul_comm]

theorem conv_mul_pack_of_vanish [Fintype S]
    (A : Matrix I S K⟦X⟧) (B : Matrix S J K⟦X⟧)
    (h : ∀ i j k, n ≤ k → k < m → coeff k (B i j) = 0) :
    conv m n A * pack n B = pack m (A*B) := by
  ext ⟨d,i⟩ j
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right, pack_apply, Matrix.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun s _ =>
    coeff_mul_range d n (A i s) (B s j) (fun k hk hkd => h s j k hk (by omega))

theorem conv_mul_pack [Fintype S] (hm : m ≤ n)
    (A : Matrix I S K⟦X⟧) (B : Matrix S J K⟦X⟧) :
    conv m n A * pack n B = pack m (A*B) :=
  conv_mul_pack_of_vanish A B (by intros; omega)

theorem conv_mul_packPoly [Fintype S]
    (A : Matrix I S K⟦X⟧) (B : Matrix S J K[X]) (h : ∀ i j, (B i j).degree < n) :
    conv m n A * packPoly n B = pack m (A * asSeries B) :=
  conv_mul_pack_of_vanish A (asSeries B) fun i j k hk _ => by
    simpa using (Polynomial.degree_lt_iff_coeff_zero ..).mp (h i j) k hk

theorem conv_mul [Fintype S] (A : Matrix I S K⟦X⟧) (M : Matrix (Fin n × S) J K) :
    conv m n A * M = pack m (A * asSeries (unpack M)) := by
  simpa using conv_mul_packPoly (m := m) A (unpack M) (degree_unpack M)

theorem conv_eq_pack (A : Matrix I J K⟦X⟧) :
    conv m n A = pack m (Matrix.of fun i j => A i j.2 * X^j.1.val) := by
  ext ⟨d,i⟩ ⟨e,j⟩
  simp [conv, pack_apply, coeff_mul_X_pow']

theorem conv_mul_conv [Fintype S] (hm : m ≤ n)
    (A : Matrix I S K⟦X⟧) (B : Matrix S J K⟦X⟧) :
    conv m n A * conv n l B = conv m l (A*B) := by

  rw [conv_eq_pack B, conv_eq_pack (A*B), conv_mul_pack hm]
  congr 1
  ext i j : 1
  simp [Matrix.mul_apply, Finset.sum_mul, mul_assoc]

theorem conv_map_C (A : Matrix I J K) :
    conv n n (A.map C) = (1 : Matrix (Fin n) (Fin n) K) ⊗ₖ A := by
  ext ⟨d,i⟩ ⟨e,j⟩
  by_cases h : d = e
  · simp [h, conv]
  · simp only [conv, Matrix.of_apply, Matrix.map_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, h, ↓reduceIte, zero_mul]
    split
    · rw [coeff_C, ite_eq_right (by omega)]
    · rfl

@[simp] theorem conv_one [DecidableEq I] :
    conv n n (1 : Matrix I I K⟦X⟧) = 1 := by
  simpa using conv_map_C (n := n) (1 : Matrix I I K)

theorem conv_add (A B : Matrix I J K⟦X⟧) :
    conv m n (A + B) = conv m n A + conv m n B := by
  ext; simp only [conv, Matrix.of_apply, Matrix.add_apply, map_add]
  split <;> simp

@[simp] theorem conv_zero : conv m n (0 : Matrix I J K⟦X⟧) = 0 := by
  ext; simp [conv]

theorem conv_smul (a : K) (A : Matrix I J K⟦X⟧) :
    conv m n (a • A) = a • conv m n A := by
  ext
  simp only [conv, Matrix.of_apply, Matrix.smul_apply, map_smul]
  split <;> simp

def convLinear (m n : ℕ) :
    Matrix I J K⟦X⟧ →ₗ[K] Matrix (Fin m × I) (Fin n × J) K where
  toFun := conv m n
  map_add' := conv_add
  map_smul' := conv_smul

theorem conv_sum {α : Type*} (s : Finset α) (A : α → Matrix I J K⟦X⟧) :
    conv m n (∑ i ∈ s, A i) = ∑ i ∈ s, conv m n (A i) :=
  map_sum (convLinear m n) ..

def probe (n : ℕ) (A : Matrix I J K⟦X⟧) : Matrix I (Fin n × J) K :=
  Matrix.of fun i j => coeff j.1.rev (A i j.2)

theorem probe_apply (A : Matrix I J K⟦X⟧) (i j) :
    probe n A i j = coeff j.1.rev (A i j.2) := rfl

theorem probe_transpose (A : Matrix I J K⟦X⟧) :
    (probe n A).transpose =
      (pack n A.transpose).submatrix (Fin.revPerm.prodCongr (Equiv.refl J)) id := rfl

theorem probe_eq_submatrix (hn : 0 < n) (A : Matrix I J K⟦X⟧) :
    probe n A = (conv n n A).submatrix (fun i => (⟨n-1, by omega⟩, i)) id := by
  ext i ⟨j,k⟩
  simp only [probe_apply, conv, Fin.val_rev, Matrix.submatrix_apply, id_eq, Matrix.of_apply,
    show j.val ≤ n-1 by omega, ↓reduceIte]
  rw [show n - (j.val + 1) = n - 1 - j.val by omega]

theorem probe_mul_pack [Fintype S] (hn : 0 < n)
    (A : Matrix I S K⟦X⟧) (B : Matrix S J K⟦X⟧) (i j) :
    (probe n A * pack n B) i j = coeff (n-1) ((A*B) i j) := by
  rw [probe_eq_submatrix hn]
  exact Matrix.ext_iff.mpr (conv_mul_pack (le_refl n) A B) (⟨n-1, by omega⟩,i) j

theorem probe_mul_conv [Fintype S]
    (A : Matrix I S K⟦X⟧) (B : Matrix S J K⟦X⟧) :
    probe n A * conv n n B = probe n (A*B) := by
  ext i j
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 j.1)
  rw [probe_eq_submatrix hn, probe_eq_submatrix hn, ← conv_mul_conv (le_refl n)]
  rfl

end Conv

section Shift
open Polynomial

variable [CommSemiring K] {n m : ℕ}

def move (x : K) (A : Matrix I J K[X]) := A.map (taylor x)

@[simp] theorem move_apply (x : K) (A : Matrix I J K[X]) (i j) :
    move x A i j = taylor x (A i j) := rfl

@[simp] theorem move_zero (A : Matrix I J K[X]) : move 0 A = A := by ext; simp

theorem move_move (x y : K) (A : Matrix I J K[X]) :
    move x (move y A) = move (x + y) A := by
  ext; simp [taylor_taylor]

theorem move_mul [Fintype S] (x : K) (A : Matrix I S K[X]) (B : Matrix S J K[X]) :
    move x (A * B) = move x A * move x B :=
  Matrix.map_mul (f := taylorAlgHom x) ..

theorem shiftMatrix_mulVec_monomials (m : ℕ) (x : K) (a : Fin n → K) (i : Fin m) :
    (shiftMatrix m n x).mulVec a i =
      (taylor x (∑ j : Fin n, monomial j (a j))).coeff i := by
  rw [Matrix.mulVec, dotProduct, map_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [taylor_monomial, coeff_C_mul, coeff_X_add_C_pow, shiftMatrix, Matrix.of_apply]
  ac_rfl

theorem shiftMatrix_mulVec (m : ℕ) (x : K) (p : K[X]) (h : p.degree < n)
    (i : Fin m) :
    (shiftMatrix m n x).mulVec (fun j => p.coeff j) i = (taylor x p).coeff i := by
  rw [shiftMatrix_mulVec_monomials]
  suffices (∑ j : Fin n, monomial j (p.coeff j)) = p by rw [this]
  simpa [unpack, packPoly_apply] using Matrix.ext_iff.mpr
    (unpack_packPoly (Matrix.of (fun _ _ => p)) (fun _ _ => h)) () ()

theorem shiftMatrix_mul_shiftMatrix {l : ℕ} (m : ℕ) (hn : l ≤ n) (x y : K) :
    shiftMatrix m n x * shiftMatrix n l y = shiftMatrix m l (x+y) := by
  ext i j
  rw [Matrix.mul_apply]
  have hm (x : K) {n : ℕ} (i : Fin n) :
      shiftMatrix n l x i j = (taylor x (X^j.val)).coeff i := by
    simp [shiftMatrix, coeff_X_add_C_pow, mul_comm]
  simp_rw [hm]
  rw [← taylor_taylor]
  refine shiftMatrix_mulVec m x (taylor y (X^j.val)) ?_ i
  rw [degree_taylor]
  exact lt_of_le_of_lt (degree_X_pow_le _) (Nat.cast_lt.mpr (by omega))

theorem shiftMatrix_zero_apply (i : Fin m) (j : Fin n) :
    shiftMatrix m n (0:K) i j = if i.val = j.val then 1 else 0 := by
  rcases lt_trichotomy i.val j.val with h | h | h
  · simp [shiftMatrix, h.ne, zero_pow (Nat.sub_ne_zero_of_lt h)]
  · simp [shiftMatrix, h]
  · simp [shiftMatrix, h.ne', Nat.choose_eq_zero_of_lt h]

@[simp] theorem shiftMatrix_zero : shiftMatrix n n (0:K) = 1 := by
  ext
  simp [shiftMatrix_zero_apply, Matrix.one_apply, Fin.ext_iff]

variable [Fintype I] [DecidableEq I]

theorem shiftMatrix_mul_packPoly (m : ℕ) (x : K) (A : Matrix I J K[X])
    (h : ∀ i j, (A i j).degree < n) :
    (shiftMatrix m n x ⊗ₖ (1 : Matrix I I K)) * packPoly n A = packPoly m (move x A) := by
  ext ⟨k,i⟩ j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, packPoly_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact shiftMatrix_mulVec m x (A i j) (h i j) k

theorem shiftMatrix_mul (m : ℕ) (x : K) (M : Matrix (Fin n × I) J K) :
    (shiftMatrix m n x ⊗ₖ (1 : Matrix I I K)) * M = packPoly m (move x (unpack M)) := by
  simpa using shiftMatrix_mul_packPoly m x _ (degree_unpack M)

end Shift

section Trim
variable [CommRing K] (m n : ℕ)

@[simp] theorem shiftMatrix_mul_neg (x : K) :
    shiftMatrix m m x * shiftMatrix m m (-x) = 1 := by
  rw [shiftMatrix_mul_shiftMatrix _ le_rfl, add_neg_cancel, shiftMatrix_zero]

@[simp] theorem shiftMatrix_neg_mul (x : K) :
    shiftMatrix m m (-x) * shiftMatrix m m x = 1 := by
  rw [shiftMatrix_mul_shiftMatrix _ le_rfl, neg_add_cancel, shiftMatrix_zero]

theorem shiftMatrix_mul_trim (x : K) :
    shiftMatrix m m x * trim m n x = shiftMatrix m n x := by
  rw [trim, ← Matrix.mul_assoc, shiftMatrix_mul_neg, Matrix.one_mul]

theorem trim_of_le (h : n ≤ m) (x : K) : trim m n x = shiftMatrix m n 0 := by
  rw [trim, shiftMatrix_mul_shiftMatrix _ h, neg_add_cancel]

@[simp] theorem trim_self (x : K) : trim m m x = 1 := by
  rw [trim_of_le _ _ le_rfl, shiftMatrix_zero]

end Trim

section Layout
variable {X Y P Q U : Type}

theorem layout_apply (A : Matrix (I × X × P) (J × Y × Q) K) (i j) :
    layout A i j = A (i.1.1, i.1.2, i.2) (j.1.1, j.1.2, j.2) := rfl

@[simp] theorem layout_one [Zero K] [One K] [DecidableEq I] [DecidableEq X] [DecidableEq P] :
    layout (1 : Matrix (I × X × P) (I × X × P) K) = 1 :=
  Matrix.submatrix_one_equiv _

theorem layout_mul [AddCommMonoid K] [Mul K] [Fintype S] [Fintype T] [Fintype U]
    (A : Matrix (I × X × P) (S × T × U) K) (B : Matrix (S × T × U) (J × Y × Q) K) :
    layout (A * B) = layout A * layout B :=
  (Matrix.submatrix_mul_equiv ..).symm

theorem layout_tensor [Semigroup K] (A : Matrix I J K)
    (B : Matrix X Y K) (C : Matrix P Q K) :
    layout (A ⊗ₖ (B ⊗ₖ C)) = (A ⊗ₖ B) ⊗ₖ C :=
  Matrix.ext fun _ _ => (mul_assoc ..).symm

theorem layout_tensor_one [Semiring K] [DecidableEq X] [DecidableEq P] (A : Matrix I J K) :
    layout (A ⊗ₖ (1 : Matrix (X × P) (X × P) K)) = (A ⊗ₖ 1) ⊗ₖ 1 := by
  rw [← layout_tensor, Matrix.one_kronecker_one]

theorem layout_conv_tensor [CommSemiring K] (m n : ℕ)
    (A : Matrix I J K⟦X⟧) (B : Matrix P Q K) :
    layout (conv m n (A ⊗ₖ (B.map PowerSeries.C))) = conv m n A ⊗ₖ B := by
  ext
  simp only [layout_apply, conv, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.map_apply]
  split <;> simp

theorem layout_conv_tensor_one [CommSemiring K] [DecidableEq P] (m n : ℕ)
    (A : Matrix I J K⟦X⟧) :
    layout (conv m n (A ⊗ₖ (1 : Matrix P P K⟦X⟧))) = conv m n A ⊗ₖ 1 := by
  simpa using layout_conv_tensor m n A (1 : Matrix P P K)

theorem layout_sandwich [Ring K]
    [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P]
    (t : Tape K) (m i : ℕ) (F : Matrix (X × P) (Y × Q) K⟦X⟧) :
    layout (t.sandwich m i F) =
      ((t.shifts m i t.depth ⊗ₖ 1) ⊗ₖ 1) * layout (conv (t.len m t.depth) m F) := by
  rw [Tape.sandwich, layout_mul, layout_tensor_one] <;> rfl

end Layout

namespace Tape
variable [Ring K] (t : Tape K) (m : ℕ)
variable {V M : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]

theorem exec_zero (F : ∀ i, Matrix (V (i+1)) (V i) K⟦X⟧) :
    t.exec m 0 F = 1 := rfl

theorem exec_succ (s : ℕ) (F : ∀ i, Matrix (V (i+1)) (V i) K⟦X⟧) :
    t.exec m (s+1) F = t.sandwich m s (F s) * t.exec m s F := by
  rw [exec, exec, msteps]

theorem gate_zero (F : Steps V M K⟦X⟧) : t.gate m 0 F = 1 := by
  rw [gate, exec_zero, layout_one]

theorem gate_succ (s : ℕ) (F : Steps V M K⟦X⟧) :
    t.gate m (s+1) F = layout (t.sandwich m s (F s)) * t.gate m s F := by
  rw [gate, gate, exec_succ, layout_mul]

end Tape

section Memory
variable {P Q : Type}

def band (A : Matrix (I × P) (J × Q) K) (p : P) (q : Q) : Matrix I J K :=
  Matrix.of fun i j => A (i,p) (j,q)

theorem band_tensor_left [Semiring K] [Fintype S] [Fintype P] [DecidableEq P]
    (A : Matrix I S K) (B : Matrix (S × P) (J × Q) K) (p q) :
    band ((A ⊗ₖ (1 : Matrix P P K)) * B) p q = A * band B p q := by
  ext
  simp [band, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem band_tensor_right [Semiring K] [Fintype S] [Fintype Q] [DecidableEq Q]
    (A : Matrix (I × P) (S × Q) K) (B : Matrix S J K) (p q) :
    band (A * (B ⊗ₖ (1 : Matrix Q Q K))) p q = band A p q * B := by
  ext
  simp [band, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

theorem band_layout_conv [Semiring K]
    (A : Matrix (I × P) (J × Q) K⟦X⟧) (m n : ℕ) (p q) :
    band (layout (conv m n A)) p q = conv m n (band A p q) := rfl

end Memory

section Map
variable [CommSemiring K] {L : Type} [CommSemiring L] (f : K →+* L)

theorem map_pack (n : ℕ) (A : Matrix I J K⟦X⟧) :
    (pack n A).map f = pack n (A.map (PowerSeries.map f)) := by
  ext; simp [pack_apply]

theorem map_packPoly (n : ℕ) (A : Matrix I J K[X]) :
    (packPoly n A).map f = packPoly n (A.map (Polynomial.map f)) := by
  ext; simp [packPoly_apply]

theorem map_probe (n : ℕ) (A : Matrix I J K⟦X⟧) :
    (probe n A).map f = probe n (A.map (PowerSeries.map f)) := by
  ext; simp [probe_apply]

theorem map_asSeries (A : Matrix I J K[X]) :
    (asSeries A).map (PowerSeries.map f) = asSeries (A.map (Polynomial.map f)) := by
  ext; simp

theorem map_move (A : Matrix I J K[X]) (x : K) :
    (move x A).map (Polynomial.map f) = move (f x) (A.map (Polynomial.map f)) := by
  ext i j : 1
  simp [Polynomial.taylor_apply, Polynomial.map_comp]

end Map

end OAI.NumberTheory.Transcendence.MumfordTate.L
end
end
end

-- Mobile.Endpoint
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open scoped Kronecker
open PolyAction Rect
open Real (exp)
open MumfordTate.L (layout)
open Compiler MatrixApprox Tensor.Sensor

variable (e : Layout)

abbrev Y (d) := Mon e.B d
abbrev M (d) := Mon e.Memory d
abbrev State (d) := e.Sector × e.Y d
abbrev Port (d) := e.Y d × e.M d
abbrev Band (d) := e.Sector × e.Port d

lemma edge2_le : e.edge + e.edge ≤ e.deg := by rw [e.deg_eq]; omega

variable (R : Type) [CommRing R]

def head : Matrix e.MonIdx (e.Port e.deg) R :=
  select R Rect.split

def tail : Matrix (e.Port e.edge) e.MonIdx R :=
  select R (fuse e.edge2_le)

def entry : Matrix e.Full (e.Band e.deg) R :=
  (1 : Matrix e.Sector e.Sector R) ⊗ₖ e.head R

def exit : Matrix (e.Band e.edge) e.Full R :=
  (1 : Matrix e.Sector e.Sector R) ⊗ₖ e.tail R

def beginIdx : e.Full ↪ e.Band e.deg :=
  (Function.Embedding.refl _).prodMap Rect.split

def endIdx : e.Band e.edge ↪ e.Full :=
  (Function.Embedding.refl _).prodMap (fuse e.edge2_le)

lemma entry_select : e.entry R = select R e.beginIdx := by
  change _ = select R (Prod.map id _)
  rw [select_prod, select_id]
  rfl

lemma exit_select : e.exit R = select R e.endIdx := by
  change _ = select R (Prod.map id _)
  rw [select_prod, select_id]
  rfl

abbrev ports : Ports := ⟨e.State e.edge, e.M e.edge, e.State e.deg, e.M e.deg⟩

variable {e R}

def rectified (A : e.FullMat R) : Matrix (e.Band e.edge) (e.Band e.deg) R :=
  e.exit R * A * e.entry R

def formatted (A : e.FullMat R) : Gate e.ports R :=
  layout (rectified A)ᵀ

lemma map_formatted {R' : Type} [CommRing R'] (φ : R →+* R') (A : e.FullMat R) :
    (formatted A).map φ = formatted (A.map φ) := by
  have : (rectified A).map φ = rectified (A.map φ) := by
    simp only [rectified, entry_select, exit_select, Matrix.map_mul, map_select]
  unfold formatted
  rw [← this]
  rfl

lemma formatted_add (A B : e.FullMat R) :
    formatted (A+B) = formatted A + formatted B := by
  unfold formatted rectified
  rw [Matrix.mul_add, Matrix.add_mul]
  rfl

lemma formatted_sub (A B : e.FullMat R) :
    formatted (A-B) = formatted A - formatted B := by
  unfold formatted rectified
  rw [Matrix.mul_sub, Matrix.sub_mul]
  rfl

variable {K : Type} {r a : ℝ}

lemma formatted_small [NormedField K] {A : e.FullMat K}
    (h : MatSmall a A) : MatSmall a (formatted A) := by
  suffices MatSmall a (rectified A) from this.transpose.submatrix _ _
  intro i j
  rw [rectified, entry_select, exit_select]
  by_cases hj : j ∈ Set.range e.beginIdx
  · obtain ⟨j, rfl⟩ := hj
    rw [mul_select_apply, select_mul_apply]
    exact h _ _
  · rw [mul_select_notMem _ _ _ hj]
    simpa using (Real.exp_pos a).le

lemma formatted_rank [Field K] {A : e.FullMat K}
    (h : LowRank r A) : LowRank r (formatted A) :=
  (((h.mul_left _).mul_right _).transpose.submatrix _ _)

lemma LowRows.formatted {A B : e.FullMat ℂ} (h : LowRows A B) :
    formatted A = formatted B := by
  suffices e.exit ℂ * A = e.exit ℂ * B by simp [Layout.formatted, rectified, this]
  ext ⟨i,u,v⟩ ⟨j,n⟩
  rw [exit_select, select_mul_apply, select_mul_apply]
  exact h i j (fuse _ (u,v)) n (by rw [degree_fuse, two_mul]; exact add_le_add u.le v.le)

lemma head_ev (z : e.B → R) (x : e.Memory → R) :
    e.head R *ᵥ ev e.deg e.deg z x = point z x :=
  select_split_ev z x

lemma tail_point (z : e.B → R) (x : e.Memory → R) :
    e.tail R *ᵥ point z x = ev e.edge e.edge z x :=
  select_fuse_evalVec e.edge2_le z x

lemma reads_rectified {A : e.FullMat ℂ} {s w}
    (h : ∀ v x t, Sends A s (point v (Sum.elim x t)) s (point t (Sum.elim (x - w) v))) :
    Reads (rectified A)ᵀ Mon.val Mon.val Mon.val Mon.val s w := by
  intro v x t
  have h₀ : Sends (e.entry ℂ) s (ev _ _ v (Sum.elim x t)) s (point v (Sum.elim x t)) := by
    rw [entry, kron_as_routed]
    exact Sends.route _ _ (head_ev _ _)
  have h₁ : Sends (e.exit ℂ) s (point t (Sum.elim (x - w) v)) s
      (ev _ _ t (Sum.elim (x - w) v)) := by
    rw [exit, kron_as_routed]
    exact Sends.route _ _ (tail_point _ _)
  exact h₀.then_mul ((h v x t).then_mul h₁)

lemma expands_rectified {W : e.Sector → e.B → ℂ} {A : e.FullMat ℂ} {κ d}
    (h : Expands W κ A) (hd : κ.LowDeg d) :
    ∃ κ', Expands W κ' (rectified A)ᵀ ∧ κ'.LowDeg d ∧ κ'.size = κ.size := by
  have hw (i j : e.Sector) (hn : (1 : Matrix _ _ ℂ) i j ≠ 0) : W i = W j := by
    simp [Matrix.one_apply] at hn
    exact congrArg W hn
  refine ⟨_, (((Expands.kron _ _ hw).mul h).mul (Expands.kron _ _ hw)).transpose,
    (((Kernel.constant_lowDeg _ _).mul hd).mul (Kernel.constant_lowDeg _ _)).transpose.mono
      (by simp), by simp⟩

def Vertical {d} (X : Matrix (e.Band d) (e.Band d) R) : Prop :=
  ∃ L, layout X = L ⊗ₖ (1 : Matrix (e.M d) (e.M d) R)

def Slides (X : e.FullMat R) : Prop :=
  (∃ H : Matrix (e.Band e.deg) (e.Band e.deg) R, Vertical H ∧ X * e.entry R = e.entry R * H) ∧
  (∃ T : Matrix (e.Band e.edge) (e.Band e.edge) R, Vertical T ∧ e.exit R * X = T * e.exit R)

lemma slides_sector (X : Matrix e.Sector e.Sector R) :
    Slides (X ⊗ₖ (1 : Matrix e.MonIdx e.MonIdx R)) := by
  constructor <;>
    refine ⟨_, ⟨_, MumfordTate.L.layout_tensor_one X⟩, ?_⟩
  · simp [entry, ← mul_kronecker_mul]
  · simp [exit, ← mul_kronecker_mul]

def regPort (d) (f : AGL e.B R) : Matrix (e.Port d) (e.Port d) R :=
  (AGL.sym d f).val ⊗ₖ (1 : Matrix (e.M d) (e.M d) R)

lemma regPort_ev (d) (f : AGL e.B R) (z x) :
    regPort d f *ᵥ ev d d z x = ev d d (f.act z) x :=
  affMat_one_mulVec_ev _ _ _ _

lemma vertical_regPort (g : e.Gauge R) (d) :
    Vertical (routed g.perm fun s => regPort d (g.aff s)) := by
  refine ⟨routed g.perm (fun s => (AGL.sym d (g.aff s)).val), ?_⟩
  ext
  simp [MumfordTate.L.layout_apply, routed, regPort, ite_mul]

lemma slides_gauge [Field K] [Infinite K] (g : e.Gauge K) : Slides g.mat := by
  constructor <;> refine ⟨_, vertical_regPort g _, ?_⟩ <;> rw [g.mat_def]
  · rw [entry, kron_as_routed, routed_mul_routed, routed_mul_routed, mul_one, one_mul]
    congr 1
    funext s
    apply ev_ext; intro z x
    simp only [← mulVec_mulVec, head_ev, regPort_ev, reg_point]
    rfl
  · rw [exit, kron_as_routed, routed_mul_routed, routed_mul_routed, one_mul, mul_one]
    congr 1
    funext s
    apply point_ext; intro z x
    simp only [← mulVec_mulVec, reg_point, tail_point, regPort_ev]
    rfl

def setup (e : Layout) : Setup where
  B := e.B
  H := e.B
  I := e.Idle
  k := e.k
  Λ := (e.s : ℝ) ^ 3
  L := (e.k : ℝ) ^ 10 * e.ℓ

section

variable [Field K] [CharZero K] {G : Strategy e.setup} {t : ℝ} {A : e.FullMat K}

def Down (G : Strategy e.setup) (t r : ℝ) (A : e.FullMat K) : Prop :=
  G.toGame.lost t r (formatted A)

lemma Down.mono (h : Down G t r A) {t' r'} (ht : t' ≤ t) (hr : r' ≤ r) : Down G t' r' A :=
  Game.lost.mono h ht hr

lemma Down.add_rank (h : Down G t r A) {X d r'} (hx : LowRank d X) (hr : r' + d ≤ r) :
    Down G t r' (A + X) := by
  rw [Down, formatted_add]
  exact Game.lost.add_rank h (formatted_rank hx) hr

lemma Down.sides (h : Down G t r A) {L R : e.FullMat K} (hl : Slides L) (hr : Slides R) :
    Down G t r (L * A * R) := by
  obtain ⟨l, ⟨x,hx⟩,hel⟩ := hl.2
  obtain ⟨q, ⟨y,hy⟩,heq⟩ := hr.1
  have : rectified (L*A*R) = l * rectified A * q := by
    unfold rectified
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hel]
    simp only [Matrix.mul_assoc, heq] <;> rfl
  rw [Down, formatted, this]
  change G.toGame.lost t r (layout _)ᵀ
  rw [MumfordTate.L.layout_mul, MumfordTate.L.layout_mul, hx, hy, transpose_mul, transpose_mul,
    ← Matrix.mul_assoc]
  exact Game.lost.transform h yᵀ (1 : Matrix _ _ K)ᵀ xᵀ (1 : Matrix _ _ K)ᵀ

lemma Down.wear (h : Down G t r A) (g g') : Down G t r (twist g g' A) :=
  h.sides (slides_gauge _) (slides_gauge _)

lemma Down.unwear {g g'} (h : Down G t r (twist g g' A)) : Down G t r A := by
  simpa only [twist_cancel] using h.wear g⁻¹ g'⁻¹

end

variable [NormedField K] [CharZero K] {G : Strategy e.setup} {t p : ℝ} {A B : e.FullMat K}

def CloseDown (G : Strategy e.setup) (t r p : ℝ) (A : e.FullMat K) : Prop :=
  ∃ B, Down G t r B ∧ MatSmall (-p) (A - B)

lemma Down.close (h : Down G t r A) (p) : CloseDown G t r p A :=
  ⟨_, h, by rw [sub_self]; exact MatSmall.zero⟩

lemma Down.near (h : Down G t r A) {d r'} (hn : Near d (-p) A B) (hr : r' + d ≤ r) :
    CloseDown G t r' p B := by
  obtain ⟨C,hc,hca⟩ := hn.symm.corrected
  exact ⟨C, by simpa using h.add_rank hca hr, hc⟩

lemma CloseDown.mono (h : CloseDown G t r p A) {t' r' p'}
    (ht : t' ≤ t) (hr : r' ≤ r) (hp : p' ≤ p) : CloseDown G t' r' p' A := by
  obtain ⟨C,hc,ha⟩ := h
  exact ⟨_, hc.mono ht hr, ha.mono (neg_le_neg hp)⟩

lemma CloseDown.near (h : CloseDown G t r p A) {d q r' p'}
    (hn : Near d (-q) A B) (hr : r' + d ≤ r)
    (hp : p' + 1 ≤ p) (hq : p' + 1 ≤ q) :
    CloseDown G t r' p' B := by
  obtain ⟨_,hc,ha⟩ := h
  exact hc.near ((ha.near.symm.trans hn).mono (zero_add _).le
    (by rw [← le_sub_iff_add_le, max_le_iff]; constructor <;> linarith)) hr

def volume (e : Layout) : ℝ := Fintype.card e.Full
def bits (e : Layout) : ℝ := Real.log e.volume

lemma CloseDown.sides (h : CloseDown G t r p A) {L R : e.FullMat K} {p'}
    (hl : Slides L) (hr : Slides R)
    (ml : MatSmall a L) (mr : MatSmall a R) (hp : p' + 2*a + 2*e.bits ≤ p) :
    CloseDown G t r p' (L * A * R) := by
  obtain ⟨_,hc,ha⟩ := h
  refine ⟨_, hc.sides hl hr, ?_⟩
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  exact ((ml.mul ha).mul mr).mono (by unfold bits volume at hp; linarith)

lemma CloseDown.transfer (h : CloseDown G t r p A) (he : formatted A = formatted B) :
    CloseDown G t r p B := by
  obtain ⟨C,hc,ha⟩ := h
  refine ⟨B - (A-C), ?_, by simpa using ha⟩
  rw [Down, formatted_sub, formatted_sub, he, sub_sub_cancel]
  exact hc

lemma CloseDown.surface (h : CloseDown G t r p A) :
    ∃ X : Gate e.ports K, G.toGame.lost t r X ∧ MatSmall (-p) (formatted A - X) := by
  obtain ⟨_,hc,ha⟩ := h
  exact ⟨_, hc, by rw [← formatted_sub]; exact formatted_small ha⟩

lemma CloseDown.obstruction {A : e.FullMat ℂ} {q}
    (h : CloseDown G 0 0 (e.setup.threshold q) A)
    (demo : e.setup.Demonstration (rectified A)ᵀ q) : False := by
  obtain ⟨_,hx,ha⟩ := h.surface
  exact G.good demo ha.near.symm hx

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end
