import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

theorem Conjectures.Erdos.Ms20Wc1AffineSuspensionSmoothnessAndGaussFourier : ((∀ (k : ℕ) (z : ℂ) (t u v : Fin k → ℂ),
  1 ≤ k →
  1 - z * ((Finset.univ : Finset (Fin k)).prod t) ≠ 0 →
  (∀ i : Fin k, u i * v i - t i * (t i - 1) = 0) →
  let J : Matrix (Fin k) (Fin k ⊕ Fin k ⊕ Fin k) ℂ := fun i col =>
    Sum.elim
      (fun j => if i = j then - (2 * t i - 1) else 0)
      (Sum.elim
        (fun j => if i = j then v i else 0)
        (fun j => if i = j then u i else 0))
      col
  Function.Surjective (Matrix.mulVecLin J) ∧
  ∃ sel : Fin k → (Fin k ⊕ Fin k ⊕ Fin k), Matrix.det (J.submatrix id sel) ≠ 0) ∧
(∀ (f : ℕ) [NeZero f] (chi : DirichletCharacter ℂ f),
  2 ≤ f → chi.IsPrimitive →
  let zeta : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (f : ℂ))
  let gauss_bar : ℂ :=
    (Finset.univ : Finset (ZMod f)).sum (fun a => star (chi a) * (zeta ^ a.val))
  ‖gauss_bar‖ ^ 2 = (f : ℝ) ∧
  ∀ (n : ℕ) (b : ZMod f), IsUnit b →
    (Finset.univ : Finset (ZMod f)).sum
      (fun a => star (chi a) * (zeta ^ ((a.val * b.val * n) % f))) =
    chi b * chi (n : ZMod f) * gauss_bar)) := by
  classical
  constructor
  · intro k z t u v hk hz h J
    constructor
    · intro y
      refine ⟨Sum.elim (fun i => -(2*t i-1) * y i)
        (Sum.elim (fun i => -4*u i*y i) (fun _ => 0)), ?_⟩
      funext i
      change (J.mulVec _) i = _
      simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,J,ite_mul]
      linear_combination -4 * y i * h i
    · let sel : Fin k → (Fin k ⊕ Fin k ⊕ Fin k) := fun i =>
        if 2*t i-1 = 0 then Sum.inr (Sum.inl i) else Sum.inl i
      let w := fun i => if 2*t i-1 = 0 then v i else -(2*t i-1)
      have he : J.submatrix id sel = Matrix.diagonal w := by
        apply Matrix.ext
        intro i j
        change J i (sel j) = Matrix.diagonal w i j
        rw [Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst j
          by_cases ht : 2*t i-1 = 0 <;> simp [J,sel,w,ht]
        · by_cases ht : 2*t j-1 = 0 <;> simp [J,sel,hij,ht]
      refine ⟨sel,?_⟩
      rw [he,Matrix.det_diagonal]
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      unfold w
      split
      · rename_i ht
        intro hv
        have hi := h i
        rw [hv,mul_zero] at hi
        apply one_ne_zero (α := ℂ)
        linear_combination 4 * hi + (2*t i-1) * ht
      · exact neg_ne_zero.mpr (by assumption)
  · intro f inst χ hf hχ ζ G
    have ez (m : ℕ) : ζ^m = ZMod.stdAddChar (m : ZMod f) := by
      have he := ZMod.stdAddChar_coe (N:=f) (m:ℤ)
      push_cast at he
      rw [he]
      unfold ζ
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    have eg : G = gaussSum χ⁻¹ ZMod.stdAddChar := by
      simp only [G,gaussSum,MulChar.star_apply',ez,ZMod.natCast_zmod_val]
    rw [eg]
    constructor
    · rw [DirichletCharacter.norm_gaussSum_stdAddChar hχ.inv,Real.sq_sqrt (by positivity)]
    · intro n b hb
      have he := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ.inv (b*(n:ZMod f))
      rw [inv_inv,map_mul] at he
      rw [← he]
      unfold gaussSum
      apply Finset.sum_congr rfl
      intro a _
      rw [ez,MulChar.star_apply',AddChar.mulShift_apply]
      congr 2
      simp [ZMod.natCast_mod,mul_assoc,mul_comm,mul_left_comm]
