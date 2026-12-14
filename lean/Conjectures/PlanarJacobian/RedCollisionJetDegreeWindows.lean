import Mathlib
import Conjectures.PlanarJacobian.RedCollisionJetDegreeWindows.SheetRigidity

namespace Conjectures.PlanarJacobian.RedCollisionJetDegreeWindowsAux
noncomputable section
open MvPolynomial

private lemma deepen {P : Plane ℂ} {n : ℕ} (hp : P ∈ Iℂ ^ n) :
    P - homogeneousComponent n P ∈ Iℂ ^ (n + 1) := by
  apply (mem_pow_idealOfVars_iff' ..).mpr
  intro e he
  rw [coeff_sub, coeff_homogeneousComponent]
  split_ifs with h
  · exact sub_self _
  · simp [(mem_pow_idealOfVars_iff' ..).mp hp e (by omega)]

private lemma homogeneous_mem (P : Plane ℂ) (n : ℕ) :
    homogeneousComponent n P ∈ Iℂ ^ n := by
  apply (mem_pow_idealOfVars_iff' ..).mpr
  intro e he
  simp [coeff_homogeneousComponent, he.ne]

private lemma mem_Iℂ_iff_constantCoeff_eq_zero (P : Plane ℂ) :
    P ∈ Iℂ ↔ constantCoeff P = 0 := by
  rw [show Iℂ = Iℂ ^ 1 from (pow_one _).symm, mem_pow_idealOfVars_iff']
  constructor
  · intro h
    exact h 0 (by simp)
  · intro h e he
    have h0 : e = 0 := by
      ext i
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at he
      fin_cases i <;> simp <;> omega
    subst h0
    exact h

private lemma mem_pow_iff_homogeneousComponent_zero (P : Plane ℂ) (M : ℕ) :
    P ∈ Iℂ ^ (M + 1) ↔ ∀ j ≤ M, homogeneousComponent j P = 0 := by
  rw [mem_pow_idealOfVars_iff']
  constructor
  · intro h j hj
    ext e
    simp only [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
    split_ifs with he
    · exact h e (by omega)
    · rfl
  · intro h e he
    have h1 := congrArg (fun Q : Plane ℂ => Q.coeff e) (h e.degree (by omega))
    simpa [coeff_homogeneousComponent] using h1

private lemma unique_mod (S : Fin 2 → Plane ℂ) (hs : ∀ i, S i ∈ Iℂ ^ 2)
    (A B : Fin 2 → Plane ℂ) (ha : ∀ i, A i ∈ Iℂ) (hb : ∀ i, B i ∈ Iℂ)
    (N : ℕ) (he : ∀ i, (A i + bind₁ A (S i)) - (B i + bind₁ B (S i)) ∈ Iℂ ^ N) :
    ∀ i, A i - B i ∈ Iℂ ^ N := by
  have lower (n : ℕ) (hn : n ≤ N) : ∀ i, A i - B i ∈ Iℂ ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro i
      have hdiff := quadratic_diff ha hb (ih (by omega)) (hs i)
      have hres := Ideal.pow_le_pow_right hn (he i)
      convert (Iℂ ^ (n + 1)).sub_mem hres hdiff using 1
      ring
  exact lower N le_rfl

private def approxTo (S Ga : Fin 2 → Plane ℂ) : ℕ → Fin 2 → Plane ℂ
  | 0 => fun i => homogeneousComponent 1 (Ga i)
  | r + 1 => fun i =>
      approxTo S Ga r i -
        homogeneousComponent (r + 2)
          (approxTo S Ga r i + bind₁ (approxTo S Ga r) (S i) - Ga i)

private lemma approxTo_spec (S Ga : Fin 2 → Plane ℂ)
    (hs : ∀ i, S i ∈ Iℂ ^ 2) (hGa : ∀ i, Ga i ∈ Iℂ) (r : ℕ) :
    ∀ i, (approxTo S Ga r i).totalDegree ≤ r + 1 ∧ approxTo S Ga r i ∈ Iℂ ∧
      approxTo S Ga r i + bind₁ (approxTo S Ga r) (S i) - Ga i ∈ Iℂ ^ (r + 2) := by
  induction r with
  | zero =>
    let B0 : Fin 2 → Plane ℂ := fun i => homogeneousComponent 1 (Ga i)
    have hB0_mem : ∀ j, B0 j ∈ Iℂ := fun j => by
      rw [← pow_one Iℂ]
      exact homogeneous_mem (Ga j) 1
    intro i
    refine ⟨(homogeneousComponent_isHomogeneous 1 (Ga i)).totalDegree_le, hB0_mem i, ?_⟩
    have hlin : Ga i - B0 i ∈ Iℂ ^ 2 :=
      deepen (P := Ga i) (n := 1) (by rw [pow_one]; exact hGa i)
    have hbind_sq : bind₁ B0 (S i) ∈ Iℂ ^ 2 := by
      have hS := hs i
      rw [pow_two] at hS ⊢
      refine Submodule.mul_induction_on hS ?_ ?_
      · intro p hp q hq
        rw [map_mul]
        exact Ideal.mul_mem_mul (maps_I B0 hB0_mem hp) (maps_I B0 hB0_mem hq)
      · intro p q hp hq
        rw [map_add]
        exact Ideal.add_mem _ hp hq
    convert (Iℂ ^ 2).add_mem ((Iℂ ^ 2).neg_mem hlin) hbind_sq using 1
    dsimp [approxTo, B0]
    ring
  | succ r ih =>
    let B := approxTo S Ga r
    let R := fun i => B i + bind₁ B (S i) - Ga i
    let H := fun i => homogeneousComponent (r + 2) (R i)
    let B' := approxTo S Ga (r + 1)
    have hdef : ∀ i, B' i = B i - H i := fun _ => rfl
    have hH : ∀ i, H i ∈ Iℂ ^ (r + 2) := fun i => homogeneous_mem (R i) (r + 2)
    have hB'_mem : ∀ i, B' i ∈ Iℂ := fun i => by
      rw [hdef]
      exact (Iℂ).sub_mem (ih i).2.1 (Ideal.pow_le_self (by omega) (hH i))
    have hchange : ∀ i, B' i - B i ∈ Iℂ ^ (r + 2) := fun i => by
      convert (Iℂ ^ (r + 2)).neg_mem (hH i) using 1
      rw [hdef]
      ring
    intro i
    change (B' i).totalDegree ≤ r + 1 + 1 ∧ B' i ∈ Iℂ ∧ B' i + bind₁ B' (S i) - Ga i ∈ Iℂ ^ (r + 3)
    refine ⟨?_, hB'_mem i, ?_⟩
    · rw [hdef]
      exact (totalDegree_sub _ _).trans
        (max_le (by have := (ih i).1; dsimp [B] at this ⊢; omega)
          (homogeneousComponent_isHomogeneous _ _).totalDegree_le)
    · have hr : R i - H i ∈ Iℂ ^ (r + 3) := deepen (P := R i) (n := r + 2) (ih i).2.2
      have hdiff : bind₁ B' (S i) - bind₁ B (S i) ∈ Iℂ ^ (r + 3) :=
        quadratic_diff hB'_mem (fun j => (ih j).2.1) hchange (hs i)
      convert (Iℂ ^ (r + 3)).add_mem hr hdiff using 1
      dsimp only [R, H]
      rw [hdef]
      ring

private lemma bind_degree (B : Fin 2 → Plane ℂ) {d : ℕ} (hb : ∀ i, (B i).totalDegree ≤ d)
    (P : Plane ℂ) : (bind₁ B P).totalDegree ≤ P.totalDegree * d := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  rw [bind₁_monomial]
  change (C _ * e.prod (fun i n => B i ^ n)).totalDegree ≤ _
  rw [Finsupp.prod_fintype, Fin.prod_univ_two]
  · apply (totalDegree_mul ..).trans
    rw [totalDegree_C, zero_add]
    apply (totalDegree_mul ..).trans
    have h0 := (totalDegree_pow (B 0) (e 0)).trans (Nat.mul_le_mul_left _ (hb 0))
    have h1 := (totalDegree_pow (B 1) (e 1)).trans (Nat.mul_le_mul_left _ (hb 1))
    have h : e 0 + e 1 ≤ P.totalDegree := by
      simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using
        (show e.degree ≤ P.totalDegree from le_totalDegree he)
    exact (Nat.add_le_add h0 h1).trans (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right d h)
  · simp

private lemma bound_window (P : Plane ℂ) (d n : ℕ) (hb : P.totalDegree ≤ n)
    (h : ∀ j, d < j → j ≤ n → homogeneousComponent j P = 0) : P.totalDegree ≤ d := by
  classical
  by_contra! ht
  have nz : P ≠ 0 := by rintro rfl; simp at ht
  obtain ⟨e, he, hm⟩ := P.support.exists_mem_eq_sup (by simpa) (fun e => e.degree)
  change P.totalDegree = e.degree at hm
  have hz := congrArg (fun Q : Plane ℂ => Q.coeff e) (h _ ht hb)
  exact MvPolynomial.mem_support_iff.mp he (by simpa [coeff_homogeneousComponent, hm] using hz)

private lemma totalDegree_pos_of_isUnit_jac (F : Fin 2 → Plane ℂ)
    (hJ : IsUnit (pderiv 0 (F 0) * pderiv 1 (F 1) - pderiv 1 (F 0) * pderiv 0 (F 1))) :
    1 ≤ max (F 0).totalDegree (F 1).totalDegree := by
  by_contra h0
  have hF0 : (F 0).totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at hF0
  have hp0 : pderiv 0 (F 0) = 0 := by rw [hF0]; simp
  have hp1 : pderiv 1 (F 0) = 0 := by rw [hF0]; simp
  have hJz : pderiv 0 (F 0) * pderiv 1 (F 1) - pderiv 1 (F 0) * pderiv 0 (F 1) = 0 := by
    rw [hp0, hp1]; ring
  exact hJ.ne_zero hJz

private lemma pderiv_shift (b : Fin 2 → ℂ) (P : Plane ℂ) (j : Fin 2) :
    pderiv j (bind₁ (fun u => C (b u) + X u) P) =
      bind₁ (fun u => C (b u) + X u) (pderiv j P) := by
  rw [gi_chain]
  fin_cases j <;> simp [pderiv_X]

private lemma eval_bind₁_eq (x : Fin 2 → ℂ) (g : Fin 2 → Plane ℂ) (P : Plane ℂ) :
    eval x (bind₁ g P) = eval (fun u => eval x (g u)) P := by
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => simp [hP, hQ]
  | monomial e r =>
    rw [bind₁_monomial, map_mul, eval_C, eval_monomial]
    congr 1
    simp only [Finsupp.prod, map_prod, map_pow]

end
end Conjectures.PlanarJacobian.RedCollisionJetDegreeWindowsAux

open MvPolynomial Conjectures.PlanarJacobian.RedCollisionJetDegreeWindowsAux in
theorem Conjectures.PlanarJacobian.RedCollisionJetDegreeWindows : (by
  classical
  exact
    let k := ℂ
    let A := MvPolynomial (Fin 2) k
    let X : Fin 2 → A := MvPolynomial.X
    let J : A → A → A := fun P Q =>
      MvPolynomial.pderiv 0 P * MvPolynomial.pderiv 1 Q -
        MvPolynomial.pderiv 1 P * MvPolynomial.pderiv 0 Q
    let Inv : (Fin 2 → A) → Prop := fun F =>
      ∃ G : Fin 2 → A,
        (fun i => MvPolynomial.bind₁ F (G i)) = X ∧
        (fun i => MvPolynomial.bind₁ G (F i)) = X
    let Ev := fun (F : Fin 2 → A) (a : Fin 2 → k) (i : Fin 2) => MvPolynomial.eval a (F i)
    ∀ F : Fin 2 → A, IsUnit (J (F 0) (F 1)) → ¬ Inv F →
    let D := max (F 0).totalDegree (F 1).totalDegree
    ∀ (a b : Fin 2 → k), a ≠ b → Ev F a = Ev F b →
    ∀ n : ℕ, 0 < n →
      let M := D*n
      let fits := fun T : Fin 2 → A =>
        (∀ i, MvPolynomial.constantCoeff (T i) = 0 ∧ (T i).totalDegree ≤ M) ∧
        (∀ i, ∀ j ≤ M, MvPolynomial.homogeneousComponent j
          (MvPolynomial.bind₁ (fun u => MvPolynomial.C (b u) + T u) (F i) -
            MvPolynomial.bind₁ (fun u => MvPolynomial.C (a u) + X u) (F i)) = 0)
      (∃! T : Fin 2 → A, fits T) ∧
        ∀ T : Fin 2 → A, fits T → ∃ (i : Fin 2) (j : ℕ),
          n < j ∧ j ≤ M ∧ MvPolynomial.homogeneousComponent j (T i) ≠ 0) := by
  classical
  intro k A X J Inv Ev F hJ _hnotInv D a b hab hEv n hn M fits
  have hD : 1 ≤ D := totalDegree_pos_of_isUnit_jac F hJ
  have hM : 1 ≤ M := by dsimp [M]; nlinarith
  let Fb : Fin 2 → Plane ℂ := fun i => bind₁ (fun u => C (b u) + X u) (F i) - C (Ev F b i)
  let Fa : Fin 2 → Plane ℂ := fun i => bind₁ (fun u => C (a u) + X u) (F i) - C (Ev F a i)
  have hdiff_eq : ∀ (T : Fin 2 → Plane ℂ) (i : Fin 2),
      bind₁ (fun u => C (b u) + T u) (F i) - bind₁ (fun u => C (a u) + X u) (F i) =
        bind₁ T (Fb i) - Fa i := by
    intro T i
    have hEv_i : Ev F a i = Ev F b i := congrFun hEv i
    have hcomp : bind₁ T (bind₁ (fun u => C (b u) + X u) (F i)) =
        bind₁ (fun u => C (b u) + T u) (F i) := by
      rw [bind₁_bind₁]
      exact congrArg (fun g => bind₁ g (F i)) (funext fun u => by simp [X])
    dsimp [Fb, Fa]
    rw [map_sub, bind₁_C_right, hcomp, hEv_i]
    ring
  have hFb_0 : ∀ i, constantCoeff (Fb i) = 0 := by
    intro i
    dsimp [Fb, Ev]
    rw [map_sub, constantCoeff_C, ← eval_zero, eval_bind₁_eq]
    have h0 : (fun u => eval 0 (C (b u) + X u)) = b := funext fun u => by simp [X]
    rw [h0, sub_self]
  have hFa_0 : ∀ i, constantCoeff (Fa i) = 0 := by
    intro i
    dsimp [Fa, Ev]
    rw [map_sub, constantCoeff_C, ← eval_zero, eval_bind₁_eq]
    have h0 : (fun u => eval 0 (C (a u) + X u)) = a := funext fun u => by simp [X]
    rw [h0, sub_self]
  let c : Fin 2 → Fin 2 → ℂ := fun i j => constantCoeff (pderiv j (Fb i))
  have hc_eq : ∀ i j, c i j = eval b (pderiv j (F i)) := by
    intro i j
    dsimp [c, Fb]
    rw [map_sub, pderiv_C, sub_zero, pderiv_shift, ← eval_zero, eval_bind₁_eq]
    have h0 : (fun u => eval 0 (C (b u) + X u)) = b := funext fun u => by simp [X]
    rw [h0]
  let Δ : ℂ := c 0 0 * c 1 1 - c 0 1 * c 1 0
  have hΔ : Δ ≠ 0 := by
    have hΔ_eq : Δ = eval b (pderiv 0 (F 0) * pderiv 1 (F 1) - pderiv 1 (F 0) * pderiv 0 (F 1)) := by
      simp [Δ, hc_eq]
    rw [hΔ_eq]
    exact (hJ.map (eval b)).ne_zero
  let Minv : Fin 2 → Fin 2 → ℂ := fun i j =>
    match i, j with
    | 0, 0 => c 1 1 / Δ
    | 0, 1 => -(c 0 1) / Δ
    | 1, 0 => -(c 1 0) / Δ
    | 1, 1 => c 0 0 / Δ
  have hMinv_left : ∀ i j, Minv i 0 * c 0 j + Minv i 1 * c 1 j = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Minv] <;> field_simp [hΔ] <;> dsimp [Δ] <;> ring
  have hMinv_right : ∀ i j, c i 0 * Minv 0 j + c i 1 * Minv 1 j = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Minv] <;> field_simp [hΔ] <;> dsimp [Δ] <;> ring
  let Gb : Fin 2 → Plane ℂ := fun i => C (Minv i 0) * Fb 0 + C (Minv i 1) * Fb 1
  let Ga : Fin 2 → Plane ℂ := fun i => C (Minv i 0) * Fa 0 + C (Minv i 1) * Fa 1
  let S : Fin 2 → Plane ℂ := fun i => Gb i - X i
  have hGa_mem : ∀ i, Ga i ∈ Iℂ := by
    intro i
    rw [mem_Iℂ_iff_constantCoeff_eq_zero]
    simp [Ga, hFa_0]
  have hS_mem : ∀ i, S i ∈ Iℂ ^ 2 := by
    intro i
    apply normal_mem
    · simp [S, Gb, X, hFb_0]
    · intro j
      have hL := hMinv_left i j
      dsimp [S, Gb, X]
      simp only [map_sub, map_add, pderiv_C_mul, pderiv_X]
      fin_cases i <;> fin_cases j <;> simp [c] at hL ⊢ <;> linear_combination hL
  have hGb_bind : ∀ (T : Fin 2 → Plane ℂ) (i : Fin 2),
      T i + bind₁ T (S i) - Ga i =
        C (Minv i 0) * (bind₁ T (Fb 0) - Fa 0) + C (Minv i 1) * (bind₁ T (Fb 1) - Fa 1) := by
    intro T i
    dsimp [S, Gb, Ga, X]
    simp only [map_sub, map_add, map_mul, bind₁_C_right, bind₁_X_right]
    ring
  have hFb_bind : ∀ (T : Fin 2 → Plane ℂ) (i : Fin 2),
      bind₁ T (Fb i) - Fa i =
        C (c i 0) * (T 0 + bind₁ T (S 0) - Ga 0) + C (c i 1) * (T 1 + bind₁ T (S 1) - Ga 1) := by
    intro T i
    rw [hGb_bind T 0, hGb_bind T 1]
    fin_cases i
    · have h0 := congrArg (C (σ := Fin 2)) (hMinv_right 0 0)
      have h1 := congrArg (C (σ := Fin 2)) (hMinv_right 0 1)
      simp only [Fin.reduceEq, ↓reduceIte, map_add, map_mul, map_one, map_zero] at h0 h1
      change bind₁ T (Fb 0) - Fa 0 =
        C (c 0 0) * (C (Minv 0 0) * (bind₁ T (Fb 0) - Fa 0) + C (Minv 0 1) * (bind₁ T (Fb 1) - Fa 1)) +
        C (c 0 1) * (C (Minv 1 0) * (bind₁ T (Fb 0) - Fa 0) + C (Minv 1 1) * (bind₁ T (Fb 1) - Fa 1))
      linear_combination (bind₁ T (Fb 0) - Fa 0) * h0.symm + (bind₁ T (Fb 1) - Fa 1) * h1.symm
    · have h0 := congrArg (C (σ := Fin 2)) (hMinv_right 1 0)
      have h1 := congrArg (C (σ := Fin 2)) (hMinv_right 1 1)
      simp only [Fin.reduceEq, ↓reduceIte, map_add, map_mul, map_one, map_zero] at h0 h1
      change bind₁ T (Fb 1) - Fa 1 =
        C (c 1 0) * (C (Minv 0 0) * (bind₁ T (Fb 0) - Fa 0) + C (Minv 0 1) * (bind₁ T (Fb 1) - Fa 1)) +
        C (c 1 1) * (C (Minv 1 0) * (bind₁ T (Fb 0) - Fa 0) + C (Minv 1 1) * (bind₁ T (Fb 1) - Fa 1))
      linear_combination (bind₁ T (Fb 0) - Fa 0) * h0.symm + (bind₁ T (Fb 1) - Fa 1) * h1.symm
  have hfits_iff : ∀ T : Fin 2 → Plane ℂ,
      fits T ↔ (∀ i, T i ∈ Iℂ ∧ (T i).totalDegree ≤ M) ∧
        (∀ i, T i + bind₁ T (S i) - Ga i ∈ Iℂ ^ (M + 1)) := by
    intro T
    dsimp only [fits]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun i => ⟨(mem_Iℂ_iff_constantCoeff_eq_zero _).mpr (h1 i).1, (h1 i).2⟩, fun i => ?_⟩
      have hFb_mem : ∀ u, bind₁ T (Fb u) - Fa u ∈ Iℂ ^ (M + 1) := fun u => by
        rw [mem_pow_iff_homogeneousComponent_zero]
        intro j hj
        rw [← hdiff_eq T u]
        exact h2 u j hj
      rw [hGb_bind]
      exact (Iℂ ^ (M + 1)).add_mem
        (Ideal.mul_mem_left _ _ (hFb_mem 0)) (Ideal.mul_mem_left _ _ (hFb_mem 1))
    · rintro ⟨h1, h2⟩
      refine ⟨fun i => ⟨(mem_Iℂ_iff_constantCoeff_eq_zero _).mp (h1 i).1, (h1 i).2⟩, fun i j hj => ?_⟩
      rw [hdiff_eq T i]
      have hmem : bind₁ T (Fb i) - Fa i ∈ Iℂ ^ (M + 1) := by
        rw [hFb_bind]
        exact (Iℂ ^ (M + 1)).add_mem
          (Ideal.mul_mem_left _ _ (h2 0)) (Ideal.mul_mem_left _ _ (h2 1))
      exact (mem_pow_iff_homogeneousComponent_zero _ M).mp hmem j hj
  constructor
  · let T0 : Fin 2 → Plane ℂ := approxTo S Ga (M - 1)
    have hspec := approxTo_spec S Ga hS_mem hGa_mem (M - 1)
    have hM1 : M - 1 + 1 = M := by omega
    have hM2 : M - 1 + 2 = M + 1 := by omega
    have hT0_fits : fits T0 := by
      rw [hfits_iff]
      refine ⟨fun i => ⟨(hspec i).2.1, ?_⟩, fun i => ?_⟩
      · have := (hspec i).1; dsimp [T0]; omega
      · rw [← hM2]; exact (hspec i).2.2
    refine ⟨T0, hT0_fits, ?_⟩
    intro T hT
    have hT' := (hfits_iff T).mp hT
    have hT0' := (hfits_iff T0).mp hT0_fits
    have hcong : ∀ i, T i - T0 i ∈ Iℂ ^ (M + 1) :=
      unique_mod S hS_mem T T0 (fun i => (hT'.1 i).1) (fun i => (hT0'.1 i).1) (M + 1) (fun i => by
        convert (Iℂ ^ (M + 1)).sub_mem (hT'.2 i) (hT0'.2 i) using 1
        ring)
    funext i
    apply sub_eq_zero.mp
    apply negligible (n := M + 1) (hcong i)
    exact Nat.lt_succ_of_le ((totalDegree_sub _ _).trans (max_le (hT'.1 i).2 (hT0'.1 i).2))
  · intro T hT
    by_contra hnone
    push Not at hnone
    have hT_deg : ∀ i, (T i).totalDegree ≤ n := fun i =>
      bound_window (T i) n M (hT.1 i).2 (fun j hjn hjM => hnone i j hjn hjM)
    have hR_zero : ∀ i,
        bind₁ (fun u => C (b u) + T u) (F i) = bind₁ (fun u => C (a u) + X u) (F i) := by
      intro i
      apply sub_eq_zero.mp
      apply negligible (n := M + 1)
      · exact (mem_pow_iff_homogeneousComponent_zero _ M).mpr (hT.2 i)
      · apply Nat.lt_succ_of_le
        apply (totalDegree_sub _ _).trans
        apply max_le
        · have hbT : ∀ u, (C (b u) + T u).totalDegree ≤ n := fun u =>
            (totalDegree_add _ _).trans (max_le (by rw [totalDegree_C]; omega) (hT_deg u))
          have hFi : (F i).totalDegree ≤ D := by
            fin_cases i
            · exact le_max_left _ _
            · exact le_max_right _ _
          exact (bind_degree _ hbT (F i)).trans (Nat.mul_le_mul_right n hFi)
        · have haX : ∀ u, (C (a u) + (X u : Plane ℂ)).totalDegree ≤ 1 := fun u =>
            (totalDegree_add _ _).trans (max_le (by rw [totalDegree_C]; omega) (by rw [totalDegree_X]))
          have hFi : (F i).totalDegree ≤ D := by
            fin_cases i
            · exact le_max_left _ _
            · exact le_max_right _ _
          have h1 : (bind₁ (fun u => C (a u) + X u) (F i)).totalDegree ≤ D :=
            ((bind_degree _ haX (F i)).trans (by rw [mul_one])).trans hFi
          exact h1.trans (by dsimp [M]; nlinarith)
    let Smap : Fin 2 → Plane ℂ := fun u => C (b u) + bind₁ (fun v => X v - C (a v)) (T u)
    have hFS : ∀ i, bind₁ Smap (F i) = F i := by
      intro i
      have hS_eq : Smap = fun u => bind₁ (fun v => X v - C (a v)) (C (b u) + T u) :=
        funext fun u => by simp [Smap]
      rw [hS_eq, ← bind₁_bind₁, hR_zero i, bind₁_bind₁]
      have hid : (fun u => bind₁ (fun v => X v - C (a v)) (C (a u) + X u)) = X :=
        funext fun u => by simp [X]
      rw [hid, bind₁_X_left, AlgHom.id_apply]
    have hSid : Smap = X := sheet_switch_eq_id F hJ Smap hFS
    apply hab
    funext u
    have hu := congrArg (eval a) (congrFun hSid u)
    dsimp [Smap, X] at hu
    rw [map_add, eval_C, eval_bind₁_eq, eval_X] at hu
    have h0 : (fun v => eval a (X v - C (a v))) = 0 := funext fun v => by simp [X]
    rw [h0, eval_zero, (hT.1 u).1, add_zero] at hu
    exact hu.symm
