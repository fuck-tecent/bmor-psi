import Mathlib
import Conjectures.Goldbach.Anon14Lower
import Conjectures.Goldbach.Ogp14SixEnergy

set_option maxHeartbeats 1500000 in
theorem Conjectures.Goldbach.Ogp14SixCert : (by
  classical
  exact
    ∀ W : WeierstrassCurve ℤ,
    let E := W.map (Int.castRingHom ℚ)
    let generates := fun {k : ℕ} (P : Fin k → E.toAffine.Point) (p : ℕ) =>
      ∃ hp : Nat.Prime p,
        letI : Fact (Nat.Prime p) := ⟨hp⟩
        let R := W.map (Int.castRingHom (ZMod p))
        R.Δ ≠ 0 ∧ ∃ Q : Fin k → R.toAffine.Point,
        (∀ i, (P i = 0 ∧ Q i = 0) ∨ ∃ (x y : ℚ) (h : E.toAffine.Nonsingular x y),
          P i = WeierstrassCurve.Affine.Point.some x y h ∧
          ((p ∣ x.den ∧ Q i = 0) ∨ (¬ p ∣ x.den ∧ ¬ p ∣ y.den ∧
            ∃ h' : R.toAffine.Nonsingular (x : ZMod p) (y : ZMod p), Q i = WeierstrassCurve.Affine.Point.some _ _ h'))) ∧
        ∀ z : R.toAffine.Point, ∃ a : Fin k → ℤ, ∑ i, a i • Q i = z
    let E := W.map (Int.castRingHom ℚ)
    let passes := fun {k : ℕ} (P : Fin k → E.toAffine.Point) (m p : ℕ) =>
      ∃ hp : Nat.Prime p,
        letI : Fact (Nat.Prime p) := ⟨hp⟩
        let R := W.map (Int.castRingHom (ZMod p))
        R.Δ ≠ 0 ∧ ∃ Q : Fin k → R.toAffine.Point,
        (∀ i, (P i = 0 ∧ Q i = 0) ∨ ∃ (x y : ℚ) (h : E.toAffine.Nonsingular x y),
          P i = WeierstrassCurve.Affine.Point.some x y h ∧
          ((p ∣ x.den ∧ Q i = 0) ∨ (¬ p ∣ x.den ∧ ¬ p ∣ y.den ∧
            ∃ h' : R.toAffine.Nonsingular (x : ZMod p) (y : ZMod p), Q i = WeierstrassCurve.Affine.Point.some _ _ h'))) ∧
        ∀ l : ℕ, Nat.Prime l → l ≤ m → ∀ z : R.toAffine.Point,
          ∃ (a : Fin k → ℤ) (u : R.toAffine.Point), (∑ i, a i • Q i) + l • u = z
    ∀ [W₀ : E.IsElliptic],
    E.j ∉ ({-(640320^3),-(5280^3),-(960^3),-3*160^3,-(96^3),-(32^3),-(15^3),0,12^3,20^3,2*30^3,66^3,255^3} : Set ℚ) →
    ∀ (r : ℕ) (P : Fin r → E.toAffine.Point), r = 6 →
    (∀ a : Fin r → ℤ, (∑ i, a i • P i) = 0 → ∀ i, a i = 0) →
    let S := fun X : ℕ => (Finset.Icc 2 X).filter Nat.Prime
    ∃ (d : ℕ → ℝ) (D : ℝ), (∀ m, Filter.Tendsto (fun X => (((S X).filter (passes P m)).card : ℝ)/(S X).card) Filter.atTop (nhds (d m))) ∧
    Filter.Tendsto d Filter.atTop (nhds D) ∧ 0 ≤ D ∧ D ≤ 1 ∧
    let hx := fun T : E.toAffine.Point => sSup {y : ℝ | ∃ (x z : ℚ) (h : E.toAffine.Nonsingular x z),
      T = WeierstrassCurve.Affine.Point.some x z h ∧ y = Real.log (max (x.num.natAbs : ℝ) x.den)}
    let ht := fun T : E.toAffine.Point => Filter.limUnder Filter.atTop (fun n : ℕ => hx ((2^n : ℕ) • T)/(2*4^n))
    let R := Matrix.det (Matrix.of fun i j => (ht (P i + P j) - ht (P i) - ht (P j))/2)
    let A := 1/(4*Real.sqrt 3)
    let B := 3*R^((1:ℝ)/6)/(4*Real.pi*0.92498)
    (A^((2:ℝ)/5)*B^((3:ℝ)/5) < D → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      c*((S X).card : ℝ) ≤ (((S X).filter (generates P)).card : ℝ))) := by
  classical
  intro W E generates E' passes hW hj r P hr hind S
  obtain ⟨d,D,hd,hD,h0,h1,hmain⟩ := Conjectures.Goldbach.Ogp14SixEnergy W hj r P hr hind
  refine ⟨d,D,hd,hD,h0,h1,?_⟩
  intro hx ht R A B gap
  let m := sInf {v : ℝ | ∃ M : Matrix (Fin 6) (Fin 6) ℝ, |M.det| = 1 ∧
      v = ∑' z : Fin 6 → ℤ, ((∑ i, (M.mulVec (fun j => (z j : ℝ)) i)^2)^4)⁻¹}
  have hm : 0.92498 * Real.pi^4 / 6 ≤ m := by
    apply le_csInf
    · exact ⟨_,1,by simp,rfl⟩
    · rintro v ⟨M,hM,rfl⟩
      exact Low.finish M hM
  have hm0 := lt_of_lt_of_le (by positivity : 0 < 0.92498 * Real.pi^4 / 6) hm
  have hr0 : 0 ≤ R ^ ((1:ℝ)/6) := by
    rcases le_or_gt 0 R with h|h
    · exact Real.rpow_nonneg h _
    rw [Real.rpow_def_of_neg h]
    apply mul_nonneg (Real.exp_pos _).le
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> linarith [Real.pi_pos]
  have hB : Real.pi^3 * R^((1:ℝ)/6)/(8*m) ≤ B := by
    unfold B
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hm hr0]
  apply hmain
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hB (by norm_num : (0:ℝ) ≤ 3/5))
    (show 0 ≤ A ^ ((2:ℝ)/5) by unfold A; positivity)) gap
