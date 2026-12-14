import Conjectures.Goldbach.Anon13Positive.Merged

namespace APos
open Height NumberField Finset AP.Q
open scoped ComplexConjugate

theorem coeffNorm {K : Type} [Field K] [NumberField K] (σ : K →ₐ[ℚ] ℂ) (a : K) (ha : a ≠ 0) :
    Real.exp (-logHeight₁ a) ≤ ‖σ a‖ ∧ ‖σ a‖ ≤ Real.exp (logHeight₁ a) := by
  have up (x : K) (hx : x ≠ 0) : ‖σ x‖ ≤ Real.exp (logHeight₁ x) := by
    apply (Real.log_le_iff_le_exp (norm_pos_iff.mpr ((map_ne_zero σ).mpr hx))).mp
    rw [NumberField.logHeight₁_eq]
    let v := InfinitePlace.mk σ.toRingHom
    refine le_add_of_le_of_nonneg ?_ (finsum_nonneg fun _ => Real.posLog_nonneg)
    calc
      _ ≤ Real.posLog (v x) := le_max_right _ _
      _ ≤ (v.mult : ℝ) * Real.posLog (v x) := le_mul_of_one_le_left Real.posLog_nonneg
        (by exact_mod_cast (show 1 ≤ v.mult from InfinitePlace.mult_pos))
      _ ≤ _ := single_le_sum (f := fun w : InfinitePlace K => (w.mult : ℝ) * Real.posLog (w x))
        (fun w _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (mem_univ v)
  refine ⟨?_, up a ha⟩
  have hi := up a⁻¹ (inv_ne_zero ha)
  rw [map_inv₀, norm_inv, logHeight₁_inv] at hi
  rw [Real.exp_neg]
  simpa using one_div_le_one_div_of_le (inv_pos.mpr (norm_pos_iff.mpr ((map_ne_zero σ).mpr ha))) hi

private theorem gap_arith {x y U T : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (hu : 2 * y ^ 2 ≤ U) (ht : 0 < T) (hd : 1 / T ≤ y ^ 2 - x ^ 2) :
    x ≤ y * Real.exp (-1 / (U * T)) := by
  have hy : 0 < y := hx.trans_lt hxy
  have hup : 0 < U := lt_of_lt_of_le (by positivity) hu
  have hle : y * (1 / T) ≤ U * (y - x) := by
    calc
      _ ≤ y * (y ^ 2 - x ^ 2) := mul_le_mul_of_nonneg_left hd hy.le
      _ ≤ 2 * y ^ 2 * (y - x) := by nlinarith only [mul_nonneg hy.le (sq_nonneg (y-x))]
      _ ≤ _ := mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hxy.le)
  have hh : y / (U * T) ≤ y - x := by
    rw [div_le_iff₀ (mul_pos hup ht)]
    field_simp at hle ⊢
    nlinarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hy.le)
  rw [mul_add, mul_one, ← mul_div_assoc, mul_neg_one, neg_div]
  linarith

private def gapFun (p : ℕ × ℕ) :=
  let U := 2 * (1 + p.2) ^ 2
  U * U ^ p.1.factorial

set_option maxHeartbeats 1200000 in
theorem normGap : ∃ gap : ℕ × ℕ → ℕ, Computable gap ∧ ∀ (c : List ℤ) (M : ℕ),
    0 < c.length → 2 ≤ M → (∀ i, (c.getD i 0).natAbs ≤ M) → 1 ≤ gap (c.length,M) ∧
    ∀ (x y : ℂ), Polynomial.aeval x (AP.charP c) = 0 → Polynomial.aeval y (AP.charP c) = 0 →
      ‖x‖ < ‖y‖ → ‖x‖ ≤ ‖y‖ * Real.exp (-1 / gap (c.length,M)) := by
  refine ⟨gapFun, Primrec.to_comp ?_, ?_⟩
  · unfold gapFun
    repeat' first | exact Primrec.fst | exact Primrec.snd | exact Primrec.const _
                  | apply pr_mul.comp | apply pr_pow.comp | apply pr_add.comp | apply pr_fact.comp
  intro c M hc hM hcoeff
  let U : ℝ := 2 * (1 + (M : ℝ)) ^ 2
  have hU : 1 ≤ U := by dsimp [U]; nlinarith [Nat.cast_nonneg (α := ℝ) M]
  have hUp : 0 < U := zero_lt_one.trans_le hU
  refine ⟨Nat.one_le_iff_ne_zero.mpr (by unfold gapFun; dsimp; positivity),?_⟩
  intro x y hx hy hxy
  let coeff := fun i : Fin c.length => c.getD i.val 0
  obtain ⟨K, f, nf, σ, hd, r, hi, _, hb, hr⟩ :=
    Conjectures.Erdos.SkolemRootField c.length M hc hM coeff (fun _ => hcoeff _)
  have root (z : ℂ) (hz : Polynomial.aeval z (AP.charP c) = 0) :
      ∃ i j, σ (r i) = z ∧ σ (r j) = conj z := by
    have he : z ^ c.length = ∑ i : Fin c.length, (coeff i : ℂ) * z ^ i.val := by
      simp [AP.charP, sub_eq_zero] at hz
      rw [← Fin.sum_univ_eq_sum_range] at hz
      exact hz
    obtain ⟨i,hi'⟩ := (hr z).mp he
    obtain ⟨j,hj'⟩ := (hr (conj z)).mp (by simpa using congrArg (conj : ℂ →+* ℂ) he)
    exact ⟨i,j,hi',hj'⟩
  obtain ⟨i,j,ei,ej⟩ := root x hx
  obtain ⟨k,l,ek,el⟩ := root y hy
  let a := r k * r l - r i * r j
  have he : σ a = ((‖y‖ ^ 2 - ‖x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [a,map_sub,map_mul,ei,ej,ek,el,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Complex.ofReal_sub]
  have hp := sub_pos.mpr (pow_lt_pow_left₀ hxy (norm_nonneg _) (by decide : 2 ≠ 0))
  have ha : a ≠ 0 := (map_ne_zero σ).mp (by rw [he]; exact_mod_cast hp.ne')
  have hbound (τ : K →ₐ[ℚ] ℂ) : ‖τ a‖ ≤ U := by
    unfold a
    rw [map_sub,map_mul,map_mul]
    refine (norm_sub_le ..).trans ?_
    rw [norm_mul,norm_mul,show U = (1+(M:ℝ))*(1+M)+(1+M)*(1+M) by unfold U; ring]
    exact add_le_add (mul_le_mul (hb τ k) (hb τ l) (norm_nonneg _) (by positivity))
      (mul_le_mul (hb τ i) (hb τ j) (norm_nonneg _) (by positivity))
  let A : Matrix (Fin 1) (Fin 1) K := fun _ _ => a
  have ht := Conjectures.Erdos.SkolemIntegralDeterminant K 1 U hU A
    (fun _ _ => ((hi k).mul (hi l)).sub ((hi i).mul (hi j))) (fun τ _ _ => hbound τ)
  have hdet : A.det = a := by rw [Matrix.det_unique]
  simp only [hdet,Nat.factorial_one,Nat.cast_one,one_mul,pow_one] at ht
  have hlow := (coeffNorm σ a ha).1
  rw [he, Complex.norm_of_nonneg hp.le] at hlow
  have hle := ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (Real.log_nonneg hU))
  have hlow' := (Real.exp_le_exp.mpr (neg_le_neg hle)).trans hlow
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hUp, ← one_div] at hlow'
  have hby := hb σ k
  rw [ek] at hby
  have hh := gap_arith (norm_nonneg x) hxy
    (show 2 * ‖y‖ ^ 2 ≤ U by unfold U; gcongr) (pow_pos hUp _) hlow'
  unfold gapFun
  push_cast
  exact hh
end APos
