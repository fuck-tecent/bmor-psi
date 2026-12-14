import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

theorem Conjectures.Erdos.Merel2dRmBorelAlignmentNormMinimum : (∀ (R : Type) [CommRing R] [IsDomain R] (π : R), π ≠ 0 →
  let I := Ideal.span ({π} : Set R)
  let S := fun (l : ℕ) (b c : R) => !![(l : R), b; b, c]
  let g := fun t : R => !![(1 : R), t; 0, 1]
  let aligned := fun l b c t => (g t).transpose * S l b c * g t
  let P := !![(1 : R), 0; 0, π]
  let q := fun (l : ℕ) (b c x y : R) => (l : R)*x^2 + 2*b*x*y + c*y^2
  (∀ (l : ℕ) (b c : R), 1 ≤ l → π + b^2 = (l : R)*c →
    (S l b c).det = π ∧
    (∀ x y, (l : R) * q l b c x y = ((l : R)*x + b*y)^2 + π*y^2) ∧
    ((∃ u : R, (l : R)*u - 1 ∈ I) →
      (∃ t : R, b + (l : R)*t ∈ I) ∧
      ∀ t : R, let z := b + (l : R)*t
               let A := aligned l b c t
               z ∈ I →
               (g t).det = 1 ∧ A.det = π ∧ A 0 0 = (l : R) ∧ A 0 1 = z ∧ A 1 0 = z ∧
               A 1 1 ∈ I ∧ ∃ w v : R, z = π*w ∧ A 1 1 = π*v ∧
                 let U := !![(l : R), z; w, v]
                 P * U = A ∧ U.det = 1 ∧ U 0 1 ∈ I ∧ U.transpose * P = P * U)) ∧
  (∀ σ τ : R →+* ℝ, 0 < σ π → 0 < τ π →
    (∀ y : R, y ≠ 0 → 1 ≤ |σ y * τ y|) →
    let good := fun (l : ℕ) (b c : R) =>
      1 ≤ l ∧ π + b^2 = (l : R)*c ∧ (l : ℝ)^4 < σ π * τ π
    (∀ l b c, good l b c →
      let N := fun x y => σ (q l b c x y) * τ (q l b c x y)
      N 1 0 = (l : ℝ)^2 ∧ ∀ x y : R, (x,y) ≠ (0,0) →
        0 < σ (q l b c x y) ∧ 0 < τ (q l b c x y) ∧
        (l : ℝ)^2 ≤ N x y ∧ (y ≠ 0 → (l : ℝ)^2 < N x y)) ∧
    ∀ (l k : ℕ) (b c d e t u : R), good l b c → good k d e → l ≠ k →
      ¬ ∃ γ : Matrix.GeneralLinearGroup (Fin 2) R,
        γ.val.transpose * aligned l b c t * γ.val = aligned k d e u)) := by
  intro R _ _ π hp I S g aligned P q
  have sq (l : ℕ) (b c : R) (h : π + b^2 = (l:R)*c) (x y : R) :
      (l:R)*q l b c x y = ((l:R)*x + b*y)^2 + π*y^2 := by
    unfold q
    linear_combination -y^2 * h
  have a00 (l : ℕ) (b c t : R) : aligned l b c t 0 0 = (l:R) := by
    simp [aligned,g,S,Matrix.mul_apply,Fin.sum_univ_two]
  constructor
  · intro l b c _ he
    have hS : (S l b c).det = π := by
      rw [show S l b c = !![(l:R), b; b, c] from rfl,Matrix.det_fin_two_of]
      linear_combination -he
    refine ⟨hS,sq l b c he,?_⟩
    rintro ⟨u,hu⟩
    obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp hu
    constructor
    · refine ⟨-u*b,Ideal.mem_span_singleton.mpr ⟨-r*b,?_⟩⟩
      linear_combination -b*hr
    intro t z A hz
    have hg : (g t).det = 1 := by simp [g,Matrix.det_fin_two]
    have hd : A.det = π := by
      unfold A aligned
      rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,hg,hS,one_mul,mul_one]
    have h00 : A 0 0 = (l:R) := a00 _ _ _ _
    have h01 : A 0 1 = z := by simp [A,z,aligned,S,g,Matrix.mul_apply,Fin.sum_univ_two]; ring
    have h10 : A 1 0 = z := by simp [A,z,aligned,S,g,Matrix.mul_apply,Fin.sum_univ_two]; ring
    have hh := hd
    rw [Matrix.det_fin_two,h00,h01,h10] at hh
    obtain ⟨w,hw⟩ := Ideal.mem_span_singleton.mp hz
    let v := u*(1+z*w)-r*A 1 1
    have hv : A 1 1 = π*v := by
      unfold v
      linear_combination u*hh - A 1 1*hr + u*z*hw
    refine ⟨hg,hd,h00,h01,h10,Ideal.mem_span_singleton.mpr ⟨v,hv⟩,w,v,hw,hv,?_⟩
    intro U
    have hpu : P * U = A := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P,U,Matrix.mul_apply,Fin.sum_univ_two,h00,h01,h10,hw,hv]
    have hdet : U.det = 1 := by
      have h := hd
      rw [← hpu, Matrix.det_mul,show P.det = π by simp [P,Matrix.det_fin_two]] at h
      exact mul_left_cancel₀ hp (h.trans (mul_one π).symm)
    refine ⟨hpu,hdet,hz,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P,U,Matrix.mul_apply,Fin.sum_univ_two,hw,mul_comm]
  · intro σ τ hσ hτ hn good
    have lower (l : ℕ) (b c : R) (hl : good l b c) (x y : R)
        (hxy : (x,y) ≠ (0,0)) :
        0 < σ (q l b c x y) ∧ 0 < τ (q l b c x y) ∧
        (l:ℝ)^2 ≤ σ (q l b c x y)*τ (q l b c x y) ∧
        (y ≠ 0 → (l:ℝ)^2 < σ (q l b c x y)*τ (q l b c x y)) := by
      have lp : 0 < (l:ℝ) := Nat.cast_pos.mpr hl.1
      have mulbd (r : R) (hr : r ≠ 0) : 1 ≤ (σ r)^2 * (τ r)^2 := by
        have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (hn r hr) 2
        rwa [one_pow,sq_abs,mul_pow] at h
      by_cases hy : y = 0
      · subst y
        have hx : x ≠ 0 := fun he => hxy (by rw [he])
        have hm := mulbd x hx
        have sp : 0 < (σ x)^2 := lt_of_le_of_ne (sq_nonneg _) fun e => by
          rw [← e,zero_mul] at hm
          linarith
        have tp : 0 < (τ x)^2 := lt_of_le_of_ne (sq_nonneg _) fun e => by
          rw [← e,mul_zero] at hm
          linarith
        simp only [q,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,map_mul,map_natCast,map_pow]
        refine ⟨mul_pos lp sp,mul_pos lp tp,?_,fun h => False.elim (h rfl)⟩
        nlinarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg (l:ℝ))]
      have hm := mulbd y hy
      have sp : 0 < (σ y)^2 := lt_of_le_of_ne (sq_nonneg _) fun e => by
        rw [← e,zero_mul] at hm
        linarith
      have tp : 0 < (τ y)^2 := lt_of_le_of_ne (sq_nonneg _) fun e => by
        rw [← e,mul_zero] at hm
        linarith
      have lb (ρ : R →+* ℝ) : ρ π*(ρ y)^2 ≤ (l:ℝ)*ρ (q l b c x y) := by
        rw [← map_natCast ρ, ← map_mul, sq l b c hl.2.1 x y, map_add,
          map_pow, map_mul ρ π, map_pow]
        exact le_add_of_nonneg_left (sq_nonneg _)
      have spos : 0 < σ (q l b c x y) := pos_of_mul_pos_right ((mul_pos hσ sp).trans_le (lb σ)) lp.le
      have tpos : 0 < τ (q l b c x y) := pos_of_mul_pos_right ((mul_pos hτ tp).trans_le (lb τ)) lp.le
      have ht : (l:ℝ)^2 < σ (q l b c x y)*τ (q l b c x y) := by
        apply lt_of_mul_lt_mul_left _ (sq_nonneg (l:ℝ))
        calc
          _ = (l:ℝ)^4 := by ring
          _ < σ π * τ π := hl.2.2
          _ ≤ σ π * τ π * ((σ y)^2*(τ y)^2) := le_mul_of_one_le_right (mul_pos hσ hτ).le hm
          _ = (σ π*(σ y)^2)*(τ π*(τ y)^2) := by ring
          _ ≤ ((l:ℝ)*σ (q l b c x y))*((l:ℝ)*τ (q l b c x y)) :=
            mul_le_mul (lb σ) (lb τ) (mul_pos hτ tp).le (mul_pos lp spos).le
          _ = _ := by ring
      exact ⟨spos,tpos,ht.le,fun _ => ht⟩
    constructor
    · intro l b c h N
      refine ⟨?_,lower l b c h⟩
      simp [N,q,pow_two]
    · intro l k b c d e t u hl hk hne
      rintro ⟨γ,hγ⟩
      have step (l k : ℕ) (b c d e t u : R) (hl : good l b c) (hk : good k d e)
          (G : Matrix (Fin 2) (Fin 2) R)
          (eq : G.transpose * aligned l b c t * G = aligned k d e u) : l ≤ k := by
        let x := G 0 0 + t*G 1 0
        let y := G 1 0
        have hq : q l b c x y = (k:R) := by
          rw [← a00 k d e u, ← eq]
          simp only [q,x,y,aligned,S,g,Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply]
          simp
          ring
        have hxy : (x,y) ≠ (0,0) := by
          intro h
          have hx : x = 0 := congrArg Prod.fst h
          have hy : y = 0 := congrArg Prod.snd h
          have a := congrArg σ hq
          simp [hx,hy,q] at a
          have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk.1
          linarith
        have h := (lower l b c hl x y hxy).2.2.1
        rw [hq,map_natCast,map_natCast] at h
        have le : (l:ℝ) ≤ k := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
        exact_mod_cast le
      have gi : γ.val * (γ⁻¹).val = 1 := γ.val_inv
      have rev : (γ⁻¹).val.transpose * aligned k d e u * (γ⁻¹).val = aligned l b c t := by
        rw [← hγ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul,
          gi, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_assoc,gi,Matrix.mul_one]
      exact hne (Nat.le_antisymm (step _ _ _ _ _ _ _ _ hl hk _ hγ)
        (step _ _ _ _ _ _ _ _ hk hl _ rev))
