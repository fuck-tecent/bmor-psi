import Mathlib

private abbrev Q4Vec := Fin 3 → ℝ
private abbrev Q4Mat := Matrix (Fin 3) (Fin 3) ℝ

private theorem vertex_symm (M : Q4Mat) (hm : M.IsHermitian) (z v : Q4Vec) :
    dotProduct z (M.mulVec v) = dotProduct v (M.mulVec z) := by
  have ht : M.transpose = M := by
    ext i j
    exact hm.apply i j
  have he : Matrix.vecMul z M = M.mulVec z := by
    simpa only [ht] using Matrix.vecMul_transpose M z
  rw [Matrix.dotProduct_mulVec, he, dotProduct_comm]

private theorem vertex_nn (M : Q4Mat) (hm : M.PosSemidef) (d : Q4Vec) :
    0 ≤ dotProduct d (M.mulVec d) := by
  simpa only [star_trivial] using hm.dotProduct_mulVec_nonneg d

private theorem vertex_pd (M C K : Q4Mat) (hm : M.PosSemidef) (hc : (C-M).PosSemidef)
    (hi : C*K = 1) (d : Q4Vec) :
    0 ≤ dotProduct d (M.mulVec d) - dotProduct (M.mulVec d) (K.mulVec (M.mulVec d)) := by
  let w := K.mulVec (M.mulVec d)
  have hw : C.mulVec w = M.mulVec d := by
    unfold w
    rw [Matrix.mulVec_mulVec, hi, Matrix.one_mulVec]
  have hx := vertex_nn M hm (d-w)
  have hy := vertex_nn (C-M) hc w
  rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    vertex_symm M hm.isHermitian d w] at hx
  rw [Matrix.sub_mulVec, hw, dotProduct_sub] at hy
  change 0 ≤ dotProduct d (M.mulVec d) - dotProduct (M.mulVec d) w
  rw [dotProduct_comm (M.mulVec d) w]
  linarith only [hx, hy]

private theorem vertex_tangent (L K : Q4Mat) (hl : L.IsHermitian) (hk : K.IsHermitian)
    (d a b : Q4Vec) :
    dotProduct (d+a) (b+L.mulVec a) - dotProduct (b+L.mulVec a) (K.mulVec (b+L.mulVec a)) =
      (dotProduct d b - dotProduct b (K.mulVec b)) +
      dotProduct a (b + L.mulVec (d - (2:ℝ) • K.mulVec b)) +
      (dotProduct a (L.mulVec a) - dotProduct (L.mulVec a) (K.mulVec (L.mulVec a))) := by
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, add_dotProduct,
    dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [vertex_symm L hl d a, vertex_symm K hk b (L.mulVec a),
    vertex_symm L hl a (K.mulVec b), dotProduct_comm (K.mulVec b) (L.mulVec a)]
  ring

private theorem vertex_upper (C K : Q4Mat) (hc : C.PosSemidef) (hk : K.IsHermitian)
    (hi : C*K = 1) (x y e : Q4Vec) (E : ℝ) (he : ∀ i, |e i| ≤ E) :
    dotProduct x (y-e) - dotProduct (y-e) (K.mulVec (y-e)) ≤
      dotProduct x y - dotProduct y (K.mulVec y) +
        E * ∑ i, |2*(K.mulVec y) i-x i| := by
  have hn := vertex_nn C hc (K.mulVec e)
  rw [Matrix.mulVec_mulVec, hi, Matrix.one_mulVec, dotProduct_comm] at hn
  have hb : dotProduct e ((2:ℝ) • K.mulVec y - x) ≤
      E * ∑ i, |2*(K.mulVec y) i-x i| := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    change e i * (2*(K.mulVec y) i-x i) ≤ _
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (he i) (abs_nonneg _))
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at hb
  rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    vertex_symm K hk y e, dotProduct_comm x e]
  linarith only [hb, hn]


theorem Conjectures.Tfc.Q4SchurVertexExclusion : (by
  classical
  exact
    let V := Fin 3 → ℝ
    let Λ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal (fun i => (i.val : ℝ)+1)
    let dot : V → V → ℝ := fun x y => Finset.univ.sum (fun i => x i*y i)
    ∀ (C K D : Matrix (Fin 3) (Fin 3) ℝ) (l u G : V) (r η : ℝ),
      C.PosDef → K.IsHermitian → K*C = 1 →
      (C-Λ).PosSemidef → D.PosSemidef → (C-D).PosSemidef →
      (∀ i, l i ≤ u i) → 0 ≤ r → 0 ≤ η →
      let E := η+11*(r+η)
      let Y := fun d : V => Λ.mulVec d-G
      let score := fun d : V => dot d (Y d) - dot (Y d) (K.mulVec (Y d)) +
        E*Finset.univ.sum (fun i => |2*(K.mulVec (Y d)) i-d i|)
      (∀ b : Fin 3 → Bool, score (fun i => if b i then u i else l i) < 0) →
      ∀ d : V, (∀ i, l i ≤ d i ∧ d i ≤ u i) →
        ¬ ∃ e : V, (∀ i, |e i| ≤ E) ∧ Y d-e=D.mulVec d) := by
  classical
  intro V Λ dot C K D l u G r η hC hK hKC hCL hD hCD _ _ _ E Y score hscore d hd
  rintro ⟨e, he, heq⟩
  have hi : C*K = 1 := mul_eq_one_comm.mp hKC
  have hL : Λ.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    change (0:ℝ) ≤ (i.val : ℝ) + 1
    positivity
  let v := Y d - e
  have hbase : 0 ≤ dotProduct d v - dotProduct v (K.mulVec v) := by
    unfold v
    rw [heq]
    exact vertex_pd D C K hD hCD hi d
  -- Move to a box vertex along a direction of nonnegative first variation.
  let g := v + Λ.mulVec (d - (2:ℝ) • K.mulVec v)
  let b := fun i => decide (0 ≤ g i)
  let x : V := fun i => if b i then u i else l i
  let a := x - d
  have ha : 0 ≤ dotProduct a g := by
    apply Finset.sum_nonneg
    intro i _
    change 0 ≤ (x i - d i)*g i
    by_cases hu : 0 ≤ g i
    · simpa [x, b, hu] using mul_nonneg (sub_nonneg.mpr (hd i).2) hu
    · simpa [x, b, hu] using
        mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hd i).1) (le_of_not_ge hu)
  have hxa : d + a = x := by unfold a; abel
  have hya : v + Λ.mulVec a = Y x - e := by
    unfold v Y a
    rw [Matrix.mulVec_sub]
    abel
  have hs := vertex_tangent Λ K hL.isHermitian hK d a v
  rw [hxa, hya] at hs
  have hn := add_nonneg (add_nonneg hbase ha) (vertex_pd Λ C K hL hCL hi a)
  have hx : 0 ≤ dotProduct x (Y x-e) - dotProduct (Y x-e) (K.mulVec (Y x-e)) :=
    hs.symm ▸ hn
  exact (hscore b).not_ge (hx.trans (vertex_upper C K hC.posSemidef hK hi x (Y x) e E he))
