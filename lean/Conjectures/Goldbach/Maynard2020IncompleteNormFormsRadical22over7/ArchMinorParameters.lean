import Mathlib
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.PolynomialSmallWindow
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.MinorParameterModel

/- Adapted for the range 3*k < n from Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.ArchMinorParameters (goldbach-proofs, commit 2089407, Apache-2.0). -/

namespace MaynardTypeIIPencil

open Finset Polynomial

variable {R : Type*} [CommRing R] {k : ℕ}

abbrev RowBlock (k : ℕ) (R : Type*) := Matrix (Fin k) (Fin k ⊕ Fin k) R

def stack (U B : RowBlock k R) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R :=
  Matrix.of fun i j => i.elim (fun l => U l j) (fun l => B l j)

noncomputable def matrix (U V B : RowBlock k R) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) R[X] :=
  stack (fun i j => C (U i j) * X + C (V i j)) (fun i j => C (B i j))

noncomputable def pencil (U V B : RowBlock k R) : R[X] := (matrix U V B).det

private theorem det_expansion (U B : RowBlock k R) :
    (stack U B).det = ∑ σ : Equiv.Perm (Fin k ⊕ Fin k),
      (((σ.sign : ℤ) : R) * ∏ i : Fin k, B i (σ (.inr i))) * ∏ i : Fin k, U i (σ (.inl i)) := by
  classical
  rw [← Matrix.det_transpose, Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Units.smul_def, zsmul_eq_mul, Fintype.prod_sum_type]
  simp only [Matrix.transpose_apply, stack, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
  ring

private theorem pencil_expansion (U V B : RowBlock k R) :
    pencil U V B = ∑ σ : Equiv.Perm (Fin k ⊕ Fin k),
      C (((σ.sign : ℤ) : R) * ∏ i : Fin k, B i (σ (.inr i))) *
        ∏ i : Fin k, (C (U i (σ (.inl i))) * X + C (V i (σ (.inl i)))) := by
  classical
  let U' : RowBlock k R[X] := fun i j => C (U i j) * X + C (V i j)
  let B' : RowBlock k R[X] := fun i j => C (B i j)
  refine (det_expansion U' B').trans ?_
  apply Finset.sum_congr rfl
  intro σ _
  simp only [U', B', map_mul, map_intCast, map_prod]

private theorem row_natDegree (u v : R) : (C u * X + C v).natDegree ≤ 1 := by
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le)
    (by simp))

theorem pencil_natDegree_le (U V B : RowBlock k R) : (pencil U V B).natDegree ≤ k := by
  classical
  rw [pencil_expansion]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  apply (natDegree_C_mul_le _ _).trans
  refine (natDegree_prod_le _ _).trans ((Finset.sum_le_sum (fun i _ => row_natDegree (U i (σ (.inl i))) (V i (σ (.inl i))))).trans_eq ?_)
  simp

theorem pencil_coeff (U V B : RowBlock k R) : (pencil U V B).coeff k = (stack U B).det := by
  classical
  rw [pencil_expansion, finsetSum_coeff, det_expansion]
  apply Finset.sum_congr rfl
  intro σ _
  rw [coeff_C_mul]
  apply congrArg _
  have h := Polynomial.coeff_prod_of_natDegree_le (univ : Finset (Fin k))
    (fun i => C (U i (σ (.inl i))) * X + C (V i (σ (.inl i)))) 1
    (fun i _ => row_natDegree _ _)
  simpa [coeff_add, coeff_C_mul] using h

theorem pencil_natDegree (U V B : RowBlock k R) (h : (stack U B).det ≠ 0) :
    (pencil U V B).natDegree = k :=
  natDegree_eq_of_le_of_coeff_ne_zero (pencil_natDegree_le U V B)
    (by simpa only [pencil_coeff] using h)

theorem pencil_eval (U V B : RowBlock k R) (t : R) :
    (pencil U V B).eval t = (stack (t • U + V) B).det := by
  classical
  change (evalRingHom t) (matrix U V B).det = _
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  cases i with
  | inl i =>
    change (C (U i j) * X + C (V i j)).eval t = t * U i j + V i j
    rw [eval_add, eval_mul, eval_C, eval_X, eval_C, mul_comm]
  | inr i =>
    change (C (B i j)).eval t = B i j
    exact eval_C

theorem stack_smul_det (a : R) (U B : RowBlock k R) :
    (stack (a • U) B).det = a^k * (stack U B).det := by
  classical
  rw [det_expansion, det_expansion, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

end MaynardTypeIIPencil

namespace MaynardBivariateMinor

open MaynardTypeIIPencil MaynardPolynomialWindow MaynardPrimePowerWindow Polynomial Finset
open scoped Classical

variable {k : ℕ}

def interval (a : ℤ) (T : ℕ) : Finset ℤ := Ico a (a+(T : ℤ))

theorem interval_card (a : ℤ) (T : ℕ) : (interval a T).card = T := by
  rw [interval, Int.card_Ico]
  omega

private theorem real_sublevel (f : ℤ[X]) (hk : 0 < k) (hdeg : f.natDegree = k)
    (a : ℤ) (T : ℕ) {H r : ℝ} (hr : 0 ≤ r)
    (hH : H ≤ |(f.leadingCoeff : ℝ)| * r^k) :
    (((interval a T).filter (fun x => |((f.eval x : ℤ) : ℝ)| ≤ H)).card : ℝ) ≤
      2*(k:ℝ)*(r+1) := by
  have h := simultaneous_count f (hdeg ▸ hk) (D:=1) one_pos a T hr (B:=H) (by rw [hdeg]; exact hH)
  dsimp only at h
  rw [hdeg, (unit_modulus k f.leadingCoeff).2, (unit_modulus k f.leadingCoeff).1] at h
  have hi : (((interval a T).filter (fun x => |((f.eval x : ℤ) : ℝ)| ≤ H)).card) ≤
      k*((⌊2*r⌋₊+1)+1) := by
    have hh := h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (show min T (⌊2*r⌋₊+1) / 1 ≤ ⌊2*r⌋₊+1 by rw [Nat.div_one]; exact min_le_right ..) 1))
    simpa [smallSolutions,solutions,interval] using hh
  apply (Nat.cast_le.mpr hi).trans
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have hfloor := Nat.floor_le (show 0 ≤ 2*r by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hfloor (Nat.cast_nonneg k : (0:ℝ)≤k)]

theorem abs_stack_swap (U V : RowBlock k ℤ) :
    |((stack U V).det : ℝ)| = |((stack V U).det : ℝ)| := by
  let e := Equiv.sumComm (Fin k) (Fin k)
  have he : stack U V = (stack V U).submatrix e (Equiv.refl _) := by
    ext i j
    cases i <;> rfl
  rw [he, ← Int.cast_abs, ← Int.cast_abs, Matrix.abs_det_submatrix_equiv_equiv]

noncomputable def lcSize (U W Z : RowBlock k ℤ) (s : ℤ) : ℝ :=
  |((stack U (s • W + Z)).det : ℝ)|

noncomputable def rowCount (U V W Z : RowBlock k ℤ) (a : ℤ) (T : ℕ) (H : ℝ) (s : ℤ) : ℕ :=
  ((interval a T).filter fun t => |((stack (t • U+V) (s • W+Z)).det : ℝ)| ≤ H).card

theorem rowCount_le (U V W Z : RowBlock k ℤ) (a : ℤ) (T : ℕ) (H : ℝ) (s : ℤ) :
    rowCount U V W Z a T H s ≤ T :=
  (card_le_card (filter_subset _ _)).trans_eq (interval_card a T)

private theorem pencil_top (U V W : RowBlock k ℤ) (hne : (stack U W).det ≠ 0) :
    (pencil U V W).leadingCoeff = (stack U W).det := by
  rw [← coeff_natDegree,pencil_natDegree U V W hne,pencil_coeff]

theorem rowCount_bound (hk : 0 < k) (U V W Z : RowBlock k ℤ) (a : ℤ) (T : ℕ) {H r : ℝ}
    (s : ℤ) (hs : 0 < lcSize U W Z s) (hr : 0 ≤ r) (hH : H ≤ lcSize U W Z s * r^k) :
    (rowCount U V W Z a T H s : ℝ) ≤ 2*(k:ℝ)*(r+1) := by
  have hn : (stack U (s • W+Z)).det ≠ 0 := by
    intro he
    simp only [lcSize,he,Int.cast_zero,abs_zero,lt_self_iff_false] at hs
  have h := real_sublevel _ hk (pencil_natDegree U V _ hn) a T hr (H:=H)
    (by rw [pencil_top _ _ _ hn]; exact hH)
  simpa only [pencil_eval,rowCount] using h

theorem lc_sublevel (hk : 0<k) (U W Z : RowBlock k ℤ) (hc : (stack U W).det ≠ 0)
    (b : ℤ) (S : ℕ) {A r : ℝ} (hr : 0 ≤ r)
    (hA : A ≤ |((stack U W).det : ℝ)| * r^k) :
    (((interval b S).filter (fun s => lcSize U W Z s ≤ A)).card : ℝ) ≤
      2*(k:ℝ)*(r+1) := by
  have hne : (stack W U).det ≠ 0 := by
    have hh := abs_stack_swap U W
    intro hz
    rw [hz, Int.cast_zero, abs_zero,abs_eq_zero] at hh
    exact hc (by exact_mod_cast hh)
  have h := real_sublevel _ hk (pencil_natDegree W Z U hne) b S hr (H:=A)
    (by rw [pencil_top _ _ _ hne, ← abs_stack_swap]; exact hA)
  simp only [pencil_eval] at h
  simp only [lcSize, abs_stack_swap U]
  exact h


theorem zero_lc_count (hk : 0<k) (U W Z : RowBlock k ℤ) (hc : (stack U W).det ≠ 0)
    (b : ℤ) (S : ℕ) :
    ((interval b S).filter (fun s => lcSize U W Z s = 0)).card ≤ k := by
  have hne : (stack W U).det ≠ 0 := by
    have hh := abs_stack_swap U W
    intro hz
    rw [hz,Int.cast_zero,abs_zero,abs_eq_zero] at hh
    exact hc (by exact_mod_cast hh)
  let f := pencil W Z U
  have hdeg : f.natDegree=k := pencil_natDegree W Z U hne
  have hf : f ≠ 0 := by intro he; rw [he,natDegree_zero] at hdeg; omega
  have hsub : ((interval b S).filter (fun s => lcSize U W Z s = 0)) ⊆ f.roots.toFinset := by
    intro s hs
    have he := (mem_filter.mp hs).2
    rw [lcSize,abs_stack_swap,abs_eq_zero] at he
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hf).mpr
    rw [Polynomial.IsRoot.def, show f = pencil W Z U from rfl, pencil_eval]
    exact_mod_cast he
  exact (card_le_card hsub).trans (((Multiset.toFinset_card_le _).trans (card_roots' f)).trans_eq hdeg)

theorem zero_lc_total (hk : 0<k) (U V W Z : RowBlock k ℤ) (hc : (stack U W).det ≠ 0)
    (a b : ℤ) (T S : ℕ) (H : ℝ) :
    (∑ s ∈ (interval b S).filter (fun s => lcSize U W Z s = 0), rowCount U V W Z a T H s) ≤
      k*T := by
  apply (sum_le_sum (fun s _ => rowCount_le U V W Z a T H s)).trans
  simpa only [sum_const,smul_eq_mul] using Nat.mul_le_mul_right T (zero_lc_count hk U W Z hc b S)

theorem product_layer (hk : 0<k) (U V W Z : RowBlock k ℤ) (hc : (stack U W).det ≠ 0)
    (a b : ℤ) (T S : ℕ) (E : Finset ℤ) (hE : E ⊆ interval b S) {H A x y : ℝ}
    (hA : 0<A) (hx : 0≤x) (hy : 0≤y)
    (hsize : ∀ s ∈ E, A ≤ lcSize U W Z s ∧ lcSize U W Z s ≤ |((stack U W).det:ℝ)| *x^k)
    (hH : H ≤ A*y^k) :
    (∑ s ∈ E, (rowCount U V W Z a T H s : ℝ)) ≤
      min (S:ℝ) (2*k*(x+1)) * min (T:ℝ) (2*k*(y+1)) := by
  have hE₁ : E.card ≤ S := (card_le_card hE).trans_eq (interval_card b S)
  have hE₂ : E ⊆ (interval b S).filter (fun s => lcSize U W Z s ≤ |((stack U W).det:ℝ)| *x^k) :=
    fun s hs => mem_filter.mpr ⟨hE hs,(hsize s hs).2⟩
  have hcount : (E.card:ℝ) ≤ min (S:ℝ) (2*k*(x+1)) :=
    le_min (Nat.cast_le.mpr hE₁) ((Nat.cast_le.mpr (card_le_card hE₂)).trans
      (lc_sublevel hk U W Z hc b S hx le_rfl))
  have hrow (s : ℤ) (hs : s ∈ E) :
      (rowCount U V W Z a T H s : ℝ) ≤ min (T:ℝ) (2*k*(y+1)) :=
    le_min (Nat.cast_le.mpr (rowCount_le ..))
      (rowCount_bound hk U V W Z a T s (hA.trans_le (hsize s hs).1) hy
        (hH.trans (mul_le_mul_of_nonneg_right (hsize s hs).1 (pow_nonneg hy _))))
  apply (sum_le_sum hrow).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hcount (by positivity)

theorem dyadic_layer (hk : 0<k) (U V W Z : RowBlock k ℤ) (hc : (stack U W).det ≠ 0)
    (a b : ℤ) (T S : ℕ) {H A : ℝ} (hH : 0≤H) (hA : 0<A) :
    (∑ s ∈ (interval b S).filter (fun s => A ≤ lcSize U W Z s ∧ lcSize U W Z s < 2*A),
      (rowCount U V W Z a T H s : ℝ)) ≤
      min (S:ℝ) (2*k*((2*A/|((stack U W).det:ℝ)|)^((k:ℝ)⁻¹)+1)) *
      min (T:ℝ) (2*k*((H/A)^((k:ℝ)⁻¹)+1)) := by
  have hp : 0 < |((stack U W).det:ℝ)| := abs_pos.mpr (by exact_mod_cast hc)
  apply product_layer hk U V W Z hc a b T S _ (filter_subset ..) hA (by positivity) (by positivity)
  · intro s hs
    rw [Real.rpow_inv_natCast_pow (by positivity) hk.ne',mul_div_cancel₀ _ hp.ne']
    exact ⟨(mem_filter.mp hs).2.1,(mem_filter.mp hs).2.2.le⟩
  · rw [Real.rpow_inv_natCast_pow (by positivity) hk.ne',mul_div_cancel₀ _ hA.ne']


private theorem layer_bound (hk : 0<k) (U V W Z : RowBlock k ℤ) (hc : (stack U W).det ≠ 0)
    (a b : ℤ) (T S : ℕ) (E : Finset ℤ) (hE : E ⊆ interval b S) {H R x : ℝ}
    (hx : 1 ≤ x) (hR : 0 ≤ R) (hH : H ≤ |((stack U W).det : ℝ)| * R^k)
    (hsize : ∀ s ∈ E, |((stack U W).det : ℝ)| * x^k ≤ lcSize U W Z s ∧
      lcSize U W Z s ≤ |((stack U W).det : ℝ)| * (2*x)^k) :
    (∑ s ∈ E, (rowCount U V W Z a T H s : ℝ)) ≤ 12*(k:ℝ)^2*(x+R) := by
  have hp : 0 < |((stack U W).det:ℝ)| := abs_pos.mpr (by exact_mod_cast hc)
  have hx0 := zero_lt_one.trans_le hx
  have hbase : H ≤ |((stack U W).det : ℝ)| * x^k * (R/x)^k := by
    rw [mul_assoc, ← mul_pow,mul_div_cancel₀ _ hx0.ne']
    exact hH
  have hb := product_layer hk U V W Z hc a b T S E hE (by positivity) (by positivity)
    (by positivity) hsize hbase
  apply hb.trans
  calc
    _ ≤ (2*(k:ℝ)*(2*x+1))*(2*k*(R/x+1)) :=
      mul_le_mul (min_le_right ..) (min_le_right ..) (by positivity) (by positivity)
    _ ≤ (2*(k:ℝ)*(3*x))*(2*k*(R/x+1)) := by gcongr; linarith
    _ = 12*(k:ℝ)^2*(x+R) := by field_simp; ring

theorem relative_layers (hk : 0<k) (U V W Z : RowBlock k ℤ) (hc : (stack U W).det ≠ 0)
    (a b : ℤ) (T S : ℕ) {H R : ℝ} (hR : 0 ≤ R)
    (hH : H ≤ |((stack U W).det : ℝ)| * R^k) (j : ℕ)
    (E : Finset ℤ) (hE : E ⊆ interval b S)
    (hsize : ∀ s ∈ E, lcSize U W Z s ≤ |((stack U W).det : ℝ)| * ((2:ℝ)^j)^k) :
    (∑ s ∈ E, (rowCount U V W Z a T H s : ℝ)) ≤
      4*(k:ℝ)*T + 12*(k:ℝ)^2*(2^j-1 + j*R) := by
  induction j generalizing E with
  | zero =>
    have hsub : E ⊆ (interval b S).filter (fun s => lcSize U W Z s ≤ |((stack U W).det:ℝ)|) :=
      fun s hs => mem_filter.mpr ⟨hE hs,by simpa only [pow_zero,one_pow,mul_one] using hsize s hs⟩
    have hh : (E.card:ℝ) ≤ 4*k := by
      have hu := lc_sublevel hk U W Z hc b S (r:=1) (A:=|((stack U W).det:ℝ)|)
        zero_le_one (by rw [one_pow,mul_one])
      apply (Nat.cast_le.mpr (card_le_card hsub)).trans
      exact hu.trans_eq (by ring)
    calc
      _ ≤ ∑ _s ∈ E, (T:ℝ) := sum_le_sum fun s _ => Nat.cast_le.mpr (rowCount_le ..)
      _ = (E.card:ℝ)*T := by rw [sum_const,nsmul_eq_mul]
      _ ≤ 4*(k:ℝ)*T := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)
      _ = _ := by simp
  | succ j ih =>
    let low := fun s => lcSize U W Z s ≤ |((stack U W).det : ℝ)| * ((2:ℝ)^j)^k
    have hlow := ih (E.filter low) ((filter_subset ..).trans hE) (fun _ hs => (mem_filter.mp hs).2)
    have hhigh := layer_bound hk U V W Z hc a b T S (E.filter fun s => ¬low s)
      ((filter_subset ..).trans hE) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=j)) hR hH
      (fun s hs => by
        obtain ⟨hsE,hsL⟩ := mem_filter.mp hs
        exact ⟨le_of_not_ge hsL,by simpa only [pow_succ' (2:ℝ) j] using hsize s hsE⟩)
    rw [← sum_filter_add_sum_filter_not E low]
    exact (add_le_add hlow hhigh).trans_eq (by rw [pow_succ, Nat.cast_succ]; ring)


private theorem high_rows (hk : 0<k) (U V W Z : RowBlock k ℤ) (a b : ℤ) (T S : ℕ)
    (E : Finset ℤ) (hE : E ⊆ interval b S) {H R x : ℝ} (hx : 0<x) (hS : (S:ℝ) ≤ x)
    (hR : 0 ≤ R) (hH : H ≤ |((stack U W).det : ℝ)| * R^k)
    (hsize : ∀ s ∈ E, |((stack U W).det : ℝ)| * x^k < lcSize U W Z s) :
    (∑ s ∈ E, (rowCount U V W Z a T H s : ℝ)) ≤ 2*(k:ℝ)*(S+R) := by
  have hh (s : ℤ) (hs : s ∈ E) :
      (rowCount U V W Z a T H s : ℝ) ≤ 2*(k:ℝ)*(R/x+1) := by
    have hs' := hsize s hs
    have hs0 : 0 ≤ |((stack U W).det : ℝ)| * x^k := by positivity
    apply rowCount_bound hk U V W Z a T s (hs0.trans_lt hs') (by positivity)
    calc
      H ≤ |((stack U W).det : ℝ)| * R^k := hH
      _ = |((stack U W).det : ℝ)| * x^k * (R/x)^k := by
        rw [mul_assoc, ← mul_pow, mul_div_cancel₀ _ hx.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hs'.le (by positivity)
  have hcard : (E.card:ℝ) ≤ S := Nat.cast_le.mpr ((card_le_card hE).trans_eq (interval_card b S))
  have hmul : (S:ℝ)*(R/x) ≤ R :=
    (mul_le_mul_of_nonneg_right hS (by positivity : 0≤R/x)).trans_eq (mul_div_cancel₀ _ hx.ne')
  calc
    _ ≤ ∑ _s ∈ E, 2*(k:ℝ)*(R/x+1) := sum_le_sum hh
    _ = (E.card:ℝ)*(2*(k:ℝ)*(R/x+1)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (S:ℝ)*(2*(k:ℝ)*(R/x+1)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2*(k:ℝ)*(S+S*(R/x)) := by ring
    _ ≤ _ := by gcongr

noncomputable def smallPairs (U V W Z : RowBlock k ℤ) (a b : ℤ) (T S : ℕ) (H : ℝ) :
    Finset (ℤ × ℤ) :=
  ((interval a T) ×ˢ (interval b S)).filter fun p =>
    |((stack (p.1 • U+V) (p.2 • W+Z)).det : ℝ)| ≤ H

theorem pair_card (U V W Z : RowBlock k ℤ) (a b : ℤ) (T S : ℕ) (H : ℝ) :
    ((smallPairs U V W Z a b T S H).card : ℝ) =
      ∑ s ∈ interval b S, (rowCount U V W Z a T H s : ℝ) := by
  rw [smallPairs, natCast_card_filter, sum_product_right]
  simp only [rowCount,natCast_card_filter]

theorem pair_count_of_radius (hk : 0<k) (U V W Z : RowBlock k ℤ) (hc : (stack U W).det ≠ 0)
    (a b : ℤ) (T S : ℕ) {H R : ℝ} (hR : 0 ≤ R)
    (hH : H ≤ |((stack U W).det : ℝ)| * R^k) :
    ((smallPairs U V W Z a b T S H).card : ℝ) ≤
      26*(k:ℝ)^2*((T:ℝ)+S+(1+Nat.log 2 S)*R) := by
  rw [pair_card]
  by_cases hS : S = 0
  · subst S
    simp only [interval,Nat.cast_zero,add_zero,Ico_self,sum_empty]
    positivity
  let J := Nat.log 2 S + 1
  have hup : (S:ℝ) ≤ (2:ℝ)^J := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) S).le
  have hdown : (2:ℝ)^J ≤ 2*S := by
    rw [show J = Nat.log 2 S + 1 from rfl,pow_succ']
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pow_log_le_self 2 hS) (by norm_num)
  let low := fun s => lcSize U W Z s ≤ |((stack U W).det : ℝ)| * ((2:ℝ)^J)^k
  let E := interval b S
  have hlow := relative_layers hk U V W Z hc a b T S hR hH J (E.filter low)
    (filter_subset ..) (fun _ hs => (mem_filter.mp hs).2)
  have hhigh := high_rows hk U V W Z a b T S (E.filter fun s => ¬ low s)
    (filter_subset ..) (by positivity) hup hR hH (fun _ hs => lt_of_not_ge (mem_filter.mp hs).2)
  rw [← sum_filter_add_sum_filter_not (interval b S) low]
  apply (add_le_add hlow hhigh).trans
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hks : (k:ℝ) ≤ k^2 := by nlinarith
  have hJ : (1:ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J by dsimp [J]; omega)
  have hR' : R ≤ J*R := le_mul_of_one_le_left hR hJ
  have he : (1:ℝ)+Nat.log 2 S = J := by simp only [J,Nat.cast_add,Nat.cast_one,add_comm]
  rw [he]
  calc
    _ ≤ 4*(k:ℝ)^2*T + 12*(k:ℝ)^2*(2*S + J*R) + 2*(k:ℝ)^2*(S+J*R) := by
      have hE : (2:ℝ)^J - 1 + J*R ≤ 2*S + J*R := by linarith
      gcongr
    _ ≤ _ := by
      have hT0 : 0 ≤ (k:ℝ)^2*T := by positivity
      have hJR : 0 ≤ (k:ℝ)^2*(J*R) := by positivity
      linarith

theorem pair_count (hk : 0<k) (U V W Z : RowBlock k ℤ) (hc : (stack U W).det ≠ 0)
    (a b : ℤ) (T S : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    ((smallPairs U V W Z a b T S H).card : ℝ) ≤
      26*(k:ℝ)^2*((T:ℝ)+S+(1+Nat.log 2 S)*(H/|((stack U W).det : ℝ)|)^((k:ℝ)⁻¹)) := by
  have hp : 0 < |((stack U W).det:ℝ)| := abs_pos.mpr (by exact_mod_cast hc)
  apply pair_count_of_radius hk U V W Z hc a b T S (by positivity)
  rw [Real.rpow_inv_natCast_pow (by positivity) hk.ne',mul_div_cancel₀ _ hp.ne']

end MaynardBivariateMinor

namespace MaynardArchParameters

open Finset MaynardMinorModel MaynardSplitRows MaynardLattice MaynardTypeIIPencil MaynardBivariateMinor
open scoped Classical

variable {n k m : ℕ}

private noncomputable def block (hkn : k ≤ n) (θ : ℕ) (j : Cols k n) (x : Fin n → ℤ) :
    RowBlock k ℤ := Matrix.of fun i t =>
  rawMatrix n (θ:ℤ) (coefficients x) (i.castLE hkn).rev (j t)

private theorem block_affine (hkn : k ≤ n) (θ : ℕ) (j : Cols k n) (x y : Fin n → ℤ) (t : ℤ) :
    block hkn θ j (t • x + y) = t • block hkn θ j x + block hkn θ j y := by
  ext i l
  simp only [block,rawMatrix,coefficients,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply]
  split_ifs <;> simp [mul_add,mul_left_comm]

def remaining (i u : Fin m) : Finset (Params m) :=
  (univ.erase (.inl i)).erase (.inr u)

private def background (i u : Fin m) (z : Params m → ℤ) (r : Params m) : ℤ :=
  if r ∈ remaining i u then z r else 0

private theorem recover {i u : Fin m} {z w : Params m → ℤ}
    (h : background i u z = background i u w) (ht : z (.inl i) = w (.inl i))
    (hs : z (.inr u) = w (.inr u)) : z = w := by
  funext r
  have he := congrFun h r
  by_cases hl : r = .inl i
  · exact hl ▸ ht
  by_cases hr : r = .inr u
  · exact hr ▸ hs
  simpa [background,remaining,hl,hr] using he

private def combine (v : Fin m → Fin n → ℤ) (w : Params m → ℤ)
    (side : Fin m → Params m) : Fin n → ℤ := ∑ l, w (side l) • v l

private theorem combine_affine (v : Fin m → Fin n → ℤ) (z : Params m → ℤ)
    (i u : Fin m) (side : Fin m → Params m) (p : Fin m)
    (h : ∀ l, side l ∈ remaining i u ↔ l ≠ p) :
    combine v z side = z (side p) • v p + combine v (background i u z) side := by
  unfold combine
  rw [← add_sum_erase _ _ (mem_univ p), ← sum_erase univ
    (f:=fun l => background i u z (side l) • v l) (a:=p) (by simp [background,h])]
  apply congrArg (z (side p) • v p + ·)
  apply sum_congr rfl
  intro l hl
  rw [background, ite_eq_left ((h l).mpr (mem_erase.mp hl).1)]

private theorem rows_on_fiber (hkn : k ≤ n) (θ : ℕ) (v : Fin m → Fin n → ℤ)
    (i u : Fin m) (j : Cols k n) (z w : Params m → ℤ) (hw : background i u z = w) :
    (rows hkn θ v z).submatrix id j =
      stack (z (.inl i) • block hkn θ j (v i) + block hkn θ j (combine v w Sum.inl))
        (z (.inr u) • block hkn θ j (v u) + block hkn θ j (combine v w Sum.inr)) := by
  have hl := combine_affine v z i u Sum.inl i (by simp [remaining])
  have hr := combine_affine v z i u Sum.inr u (by simp [remaining])
  rw [hw] at hl hr
  rw [← block_affine,← block_affine,← hl,← hr]
  simp only [rows,Int.cast_id]
  ext r t
  cases r <;> rfl

noncomputable def parameterBox (a : Params m → ℤ) (T : Params m → ℕ) : Finset (Params m → ℤ) :=
  Fintype.piFinset (fun l => interval (a l) (T l))

noncomputable def nearPairs (hkn : k ≤ n) (θ : ℕ) (v : Fin m → Fin n → ℤ)
    (a : Params m → ℤ) (T : Params m → ℕ) (H : ℝ) : Finset (Params m → ℤ) :=
  (parameterBox a T).filter fun z =>
    ∀ j : Cols k n, |(((rows hkn θ v z).submatrix id j).det : ℝ)| ≤ H

noncomputable def directionMinor (hkn : k ≤ n) (θ : ℕ) (v : Fin m → Fin n → ℤ)
    (i u : Fin m) (j : Cols k n) : ℤ :=
  ((rawTail hkn (θ:ℤ) (coefficients (v i)) (coefficients (v u))).submatrix id j).det

private theorem coefficient_eq (hkn : k ≤ n) (θ : ℕ) (v : Fin m → Fin n → ℤ)
    (i u : Fin m) (j : Cols k n) :
    (stack (block hkn θ j (v i)) (block hkn θ j (v u))).det = directionMinor hkn θ v i u j := by
  unfold directionMinor
  apply congrArg Matrix.det
  ext r t
  cases r <;> rfl


private theorem fiber_bound (hk : 0 < k) (hkn : k ≤ n) (θ : ℕ) (v : Fin m → Fin n → ℤ)
    (a : Params m → ℤ) (T : Params m → ℕ) {H R : ℝ} (hR : 0 ≤ R)
    (i u : Fin m) (j : Cols k n) (hc : directionMinor hkn θ v i u j ≠ 0)
    (hH : H ≤ |(directionMinor hkn θ v i u j : ℝ)| * R^k) (w : Params m → ℤ) :
    (((nearPairs hkn θ v a T H).filter (fun z => background i u z = w)).card:ℝ) ≤
      26*(k:ℝ)^2*((T (.inl i):ℝ)+T (.inr u)+(1+Nat.log 2 (T (.inr u)))*R) := by
  let U := block hkn θ j (v i)
  let V := block hkn θ j (combine v w Sum.inl)
  let W := block hkn θ j (v u)
  let Z := block hkn θ j (combine v w Sum.inr)
  have he : (stack U W).det = directionMinor hkn θ v i u j := coefficient_eq ..
  have h := pair_count_of_radius hk U V W Z (he ▸ hc) (a (.inl i)) (a (.inr u))
    (T (.inl i)) (T (.inr u)) hR (H:=H) (by rw [he]; exact hH)
  apply le_trans _ h
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun z : Params m → ℤ => (z (.inl i),z (.inr u)))
  · intro z hz
    obtain ⟨hzB,hw⟩ := mem_filter.mp hz
    obtain ⟨hzI,hzD⟩ := mem_filter.mp hzB
    have hm := Fintype.mem_piFinset.mp hzI
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hm _,hm _⟩,?_⟩
    have hj := hzD j
    rw [rows_on_fiber hkn θ v i u j z w hw] at hj
    exact hj
  · intro x hx y hy hxy
    apply recover ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    · exact congrArg Prod.fst hxy
    · exact congrArg Prod.snd hxy

private noncomputable def otherBox (a : Params m → ℤ) (T : Params m → ℕ)
    (i u : Fin m) : Finset (Params m → ℤ) :=
  Fintype.piFinset (fun l => if l ∈ remaining i u then interval (a l) (T l) else {0})

private theorem otherBox_card (a : Params m → ℤ) (T : Params m → ℕ) (i u : Fin m) :
    (otherBox a T i u).card = ∏ l ∈ remaining i u, T l := by
  rw [otherBox,Fintype.card_piFinset,← Fintype.prod_ite_mem (remaining i u) T]
  apply prod_congr rfl
  intro l _
  split_ifs <;> simp [interval_card]

theorem parameter_count_of_radius (hk : 0 < k) (hkn : k ≤ n) (θ : ℕ)
    (v : Fin m → Fin n → ℤ) (a : Params m → ℤ) (T : Params m → ℕ) {H R : ℝ} (hR : 0 ≤ R)
    (i u : Fin m) (j : Cols k n) (hc : directionMinor hkn θ v i u j ≠ 0)
    (hH : H ≤ |(directionMinor hkn θ v i u j : ℝ)| * R^k) :
    ((nearPairs hkn θ v a T H).card:ℝ) ≤ (∏ l ∈ remaining i u, (T l:ℝ)) *
      (26*(k:ℝ)^2*((T (.inl i):ℝ)+T (.inr u)+(1+Nat.log 2 (T (.inr u)))*R)) := by
  have hmap : ((nearPairs hkn θ v a T H : Finset _) : Set _).MapsTo
      (background i u) (otherBox a T i u) := by
    intro z hz
    have hmem := Fintype.mem_piFinset.mp (mem_filter.mp hz).1
    apply Fintype.mem_piFinset.mpr
    intro l
    by_cases hl : l ∈ remaining i u
    · simpa only [background,ite_eq_left hl] using hmem l
    · simp [background,hl]
  rw [card_eq_sum_card_fiberwise hmap, Nat.cast_sum]
  apply le_trans (sum_le_sum (fun w _ => fiber_bound hk hkn θ v a T hR i u j hc hH w))
  rw [sum_const,nsmul_eq_mul,otherBox_card,Nat.cast_prod]

theorem parameter_count (hk : 0 < k) (hkn : k ≤ n) (θ : ℕ)
    (v : Fin m → Fin n → ℤ) (a : Params m → ℤ) (T : Params m → ℕ) {H : ℝ} (hH : 0 ≤ H)
    (i u : Fin m) (j : Cols k n) (hc : directionMinor hkn θ v i u j ≠ 0) :
    ((nearPairs hkn θ v a T H).card:ℝ) ≤ (∏ l ∈ remaining i u, (T l:ℝ)) *
      (26*(k:ℝ)^2*((T (.inl i):ℝ)+T (.inr u)+(1+Nat.log 2 (T (.inr u)))*
        (H/|(directionMinor hkn θ v i u j : ℝ)|)^((k:ℝ)⁻¹))) := by
  have hp : 0 < |(directionMinor hkn θ v i u j:ℝ)| := abs_pos.mpr (by exact_mod_cast hc)
  apply parameter_count_of_radius hk hkn θ v a T (by positivity) i u j hc
  rw [Real.rpow_inv_natCast_pow (by positivity) hk.ne',mul_div_cancel₀ _ hp.ne']

end MaynardArchParameters
