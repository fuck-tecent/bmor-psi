import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuResidueSum

/- The finite major arc expansion follows Goldbach-Proofs, Apache-2.0,
   ChowlaTypicalLiouvilleCancellation.lean, hermitian_major_bound. -/

open Finset MeasureTheory Complex
open scoped BigOperators Classical

noncomputable section
namespace CU.MA

theorem residue_integral_bound {D R C B : ℝ} {q : ℕ}
    (hR : 1 ≤ R) (hC : 0 < C) (ω : ℝ)
    (hdec : ∀ t u : ℝ, ‖residueKernel D R ω t u‖ ≤
        C * (1 / R) * (1 + |ω|)^4 * w R t * w 1 u)
    (F : ℝ → ℝ → ℂ) (p : ℝ → ℝ → ℝ)
    (hF : ∀ t u : ℝ, ‖F t u‖ ≤ (q : ℝ) * p t u)
    (hi : (∀ u : ℝ, Integrable (fun t : ℝ => w R t * w 1 u * p t u) volume) ∧
      Integrable (fun u : ℝ => ∫ t : ℝ, w R t * w 1 u * p t u) volume)
    (hp : (∫ u : ℝ, ∫ t : ℝ, w R t * w 1 u * p t u) ≤ B) :
    ‖∫ u : ℝ, ∫ t : ℝ, residueKernel D R ω t u * F t u‖ ≤
      C * (1 / R) * (1 + |ω|)^4 * q * B := by
  have hRp : 0 < R := by linarith
  let A := C * (1 / R) * (1 + |ω|)^4 * q
  have hA : 0 ≤ A := by unfold A; positivity
  have ht : ∀ u : ℝ, ‖∫ t : ℝ, residueKernel D R ω t u * F t u‖ ≤
      A * ∫ t : ℝ, w R t * w 1 u * p t u := by
    intro u
    rw [← MeasureTheory.integral_const_mul]
    refine norm_integral_le_of_norm_le ((hi.1 u).const_mul A)
      (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [A]
    rw [norm_mul]
    calc _ ≤ C * (1/R) * (1 + |ω|)^4 * w R t * w 1 u * ((q:ℝ) * p t u) :=
            mul_le_mul (hdec t u) (hF t u) (norm_nonneg _)
              ((norm_nonneg _).trans (hdec t u))
        _ = _ := by ring
  calc _ ≤ ∫ u : ℝ, A * ∫ t : ℝ, w R t * w 1 u * p t u :=
            norm_integral_le_of_norm_le (hi.2.const_mul A) (Filter.Eventually.of_forall ht)
      _ ≤ _ := by
        rw [MeasureTheory.integral_const_mul]
        exact mul_le_mul_of_nonneg_left hp hA

private theorem arc_sum_bound {C T B R : ℝ} (hC : 0 < C)
    (hT : 1 ≤ T) (hB : 0 ≤ B) (hR : 1 ≤ R) (F : ℕ → ℕ → ℝ → ℂ)
    (hF : ∀ q ∈ Icc 1 ⌊T⌋₊, ∀ j ∈ (range q).filter (fun j => j.Coprime q),
      ∀ ω ∈ Set.Icc (-2*T) (2*T), ‖F q j ω‖ ≤ C * (1/R) * (1 + |ω|)^4 * q * B) :
    ‖∑ q ∈ Icc 1 ⌊T⌋₊, ∑ j ∈ (range q).filter (fun j => j.Coprime q),
      ∫ ω in Set.Icc (-2*T) (2*T), F q j ω‖ ≤ (324*C) * T^8 * B / R := by
  have hT0 : 0 < T := by linarith
  have hR0 : 0 < R := by linarith
  let K := C * (1/R) * (3*T)^4 * T * B
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hf := Nat.floor_le hT0.le
  have hvol : volume.real (Set.Icc (-2*T) (2*T)) = 4*T := by
    rw [Real.volume_real_Icc_of_le (by linarith)]
    ring
  have hinner : ∀ q ∈ Icc 1 ⌊T⌋₊,
      ‖∑ j ∈ (range q).filter (fun j => j.Coprime q),
        ∫ ω in Set.Icc (-2*T) (2*T), F q j ω‖ ≤ T * (K * (4*T)) := by
    intro q hq
    have hqT : (q:ℝ) ≤ T :=
      (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans hf
    let J := (range q).filter (fun j => j.Coprime q)
    have hJ : (J.card:ℝ) ≤ T := by
      have h : J.card ≤ q := (card_filter_le _ _).trans_eq (card_range _)
      exact (Nat.cast_le.mpr h).trans hqT
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _j ∈ J, K * (4*T) := by
            refine sum_le_sum (fun j hj => ?_)
            rw [← hvol]
            refine norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top ?_
            intro ω hω
            have h1ω : 1 + |ω| ≤ 3*T := by
              have hh : |ω| ≤ 2*T := abs_le.mpr ⟨by linarith [hω.1], hω.2⟩
              linarith
            refine (hF q hq j hj ω hω).trans ?_
            dsimp only [K]
            gcongr
        _ = (J.card:ℝ) * (K * (4*T)) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hJ (by positivity)
  have hcards : ((Icc 1 ⌊T⌋₊).card : ℝ) ≤ T := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hf
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _q ∈ Icc 1 ⌊T⌋₊, T * (K * (4*T)) := sum_le_sum hinner
      _ = ((Icc 1 ⌊T⌋₊).card:ℝ) * (T * (K * (4*T))) := by simp
      _ ≤ T * (T * (K * (4*T))) := mul_le_mul_of_nonneg_right hcards (by positivity)
      _ = _ := by dsimp [K]; ring

set_option maxHeartbeats 800000 in
theorem residue_arcs {C R B V : ℝ} (hC : 0 < C) (hR : 1 ≤ R)
    (hB : 0 ≤ B) (hV : 0 < V) (S : Finset ResidueIndex) (c : ResidueIndex → ℂ)
    {h : ℕ} (hh : 1 ≤ h) {A0 L Y : ℝ} (hT : 1 ≤ L^A0) (hY : 0 < Y)
    (hd : ∀ K : ℤ, (∫ φ in GoldbachVaughan.q4r A0 L Y, GoldbachVaughan.eC (φ * (K : ℝ))) =
      (Y : ℂ)⁻¹ *
        ∑ q ∈ Icc 1 ⌊L ^ A0⌋₊,
          ∑ j ∈ (range q).filter (fun j => j.Coprime q),
            ∫ ω in Set.Icc (-2 * L ^ A0) (2 * L ^ A0),
              GoldbachVaughan.eC (((j : ℝ) / (q : ℝ) + ω / Y) * (K : ℝ)))
    (hb : ∀ q ∈ Icc 1 ⌊L ^ A0⌋₊, ∀ j ∈ (range q).filter (fun j => j.Coprime q),
      ∀ ω ∈ Set.Icc (-2 * L ^ A0) (2 * L ^ A0),
        ‖∑ x ∈ S, c x * sampleResidue (residueRaw h Y q j ω) x‖ ≤
          C * (1/R) * (1 + |ω|)^4 * q * B) :
    ‖((V ^ (-2 : ℝ) : ℝ) : ℂ) * ∑ x ∈ S, c x * sampleResidue (fun a b m n r s =>
      GoldbachMod8aComp.q5f_comp h A0 L Y ((b*m*n:ℤ) - (a*r*s:ℤ)) a b) x‖ ≤
      V ^ (-2 : ℝ) * Y⁻¹ * (324*C) * (L^A0)^8 * B / R := by
  let g := fun (q j : ℕ) (x : ResidueIndex) (ω : ℝ) =>
    c x * sampleResidue (residueRaw h Y q j ω) x
  have heq : ∀ x ∈ S, c x * sampleResidue (fun a b m n r s =>
      GoldbachMod8aComp.q5f_comp h A0 L Y ((b*m*n:ℤ) - (a*r*s:ℤ)) a b) x =
      (Y : ℂ)⁻¹ * ∑ q ∈ Icc 1 ⌊L ^ A0⌋₊, ∑ j ∈ (range q).filter (fun j => j.Coprime q),
        ∫ ω in Set.Icc (-2 * L ^ A0) (2 * L ^ A0), g q j x ω := by
    intro x _
    dsimp only [g, sampleResidue]
    rw [residue_q5f hh hY hd, mul_left_comm, Finset.mul_sum]
    congr 1
    refine sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [MeasureTheory.integral_const_mul]
  let F := fun (q j : ℕ) (ω : ℝ) => ∑ x ∈ S, g q j x ω
  have hsum :
      (∑ x ∈ S, ∑ q ∈ Icc 1 ⌊L ^ A0⌋₊, ∑ j ∈ (range q).filter (fun j => j.Coprime q),
        ∫ ω in Set.Icc (-2 * L ^ A0) (2 * L ^ A0), g q j x ω) =
      ∑ q ∈ Icc 1 ⌊L ^ A0⌋₊, ∑ j ∈ (range q).filter (fun j => j.Coprime q),
        ∫ ω in Set.Icc (-2 * L ^ A0) (2 * L ^ A0), F q j ω := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ => ?_
    symm
    refine integral_finsetSum S (f := g q j) ?_
    intro x _
    have hc : Continuous (g q j x) :=
      (continuous_const (y := c x)).mul (residueRaw_continuous h Y q j x.1 x.2.1
        x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    exact hc.integrableOn_Icc
  rw [sum_congr rfl heq, ← Finset.mul_sum, hsum, norm_mul, norm_mul, norm_inv,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ V ^ (-2:ℝ)),
    Real.norm_of_nonneg hY.le]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (arc_sum_bound hC hT hB hR F hb) (by positivity : 0 ≤ Y⁻¹))
    (by positivity : 0 ≤ V ^ (-2:ℝ))).trans_eq ?_
  ring

end CU.MA
end
