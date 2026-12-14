import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowResidualData
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowActualRough

open Set Finset MeasureTheory
open scoped BigOperators
noncomputable section
namespace StepWindowFrozenEncoding

open StepWindowResidualData StepWindowRawData StepWindowActualRough StepWindowDyadicAssembly
  StepWindowPhysicalSlice StepWindowRawPrimeAssembly StepWindowWindowTiling StepWindowSparseMasks
open scoped Classical

set_option maxHeartbeats 3000000 in
theorem frozen_encoding (k X Z d H : ℕ) (hX : 2≤X) (hZ : 2≤Z)
    (l u : Fin k → ℝ) (w : ℝ → ℝ)
    (hsup : Function.support w ⊆ Set.Icc ((X : ℝ)/4) (X : ℝ)) :
    let ℓ := Real.log (X : ℝ)
    let lp := fun i => Real.exp (l i*ℓ)
    let up := fun i => Real.exp (u i*ℓ)
    let primes := (Finset.Icc Z X).filter Nat.Prime
    let boxes : Finset (Fin k → ℕ) :=
      (Fintype.piFinset (fun _ : Fin k => primes)).filter (fun p =>
        ∀ i, Real.log (p i : ℝ)/ℓ ∈ Set.Ico (l i) (u i))
    let V := fun n : ℤ => if 0<n ∧ Squarefree n.natAbs then
        ℓ*w (n : ℝ)/(k.factorial : ℝ) *
          ((boxes.filter (fun p => ((∏ i, p i : ℕ) : ℤ) = n)).card : ℝ)
      else 0
    let A := fun y : ℝ =>
      ∫ p in {p : Fin k → ℝ |
        (∀ i, (Z : ℝ) ≤ p i ∧ Real.log (p i)/ℓ ∈ Set.Ico (l i) (u i)) ∧
        (∏ i, p i) ≤ y}, ∏ i, (Real.log (p i))⁻¹
    let ρ := fun n : ℤ => ℓ*w (n : ℝ)/(k.factorial : ℝ)*(A (n : ℝ)-A ((n : ℝ)-1))
    let ud := fun n : ℤ => if n.natAbs.Coprime d then (d : ℝ)/(d.totient : ℝ) else 0
    let F := fun n : ℤ => V n-ρ n*ud n
    (∑' s : ℤ, (∑ j ∈ Finset.range H, F (s+(d : ℤ)*(j : ℤ)))^2) =
      energy (residual k X Z d hX lp up w hsup) d H := by
  classical
  intro ℓ lp up primes boxes V A ρ ud F
  have hX1 : (1 : ℝ)<X := by exact_mod_cast (show 1<X by omega)
  have he_box : boxes = rawNat Z X lp up := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp1,hp2⟩ := Finset.mem_filter.mp hp
      apply rawNat_mem.mpr
      intro i
      have hx := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hp1 i)
      obtain ⟨hz,hX⟩ := Finset.mem_Icc.mp hx.1
      exact ⟨hx.2,hz,hX,(logarithmic_box_iff hX1 (by exact_mod_cast hx.2.pos)).mp (hp2 i)⟩
    · intro hp
      have hp := rawNat_mem.mp hp
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_,fun i => ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hp i).2.1,(hp i).2.2.1⟩,(hp i).1⟩
      · exact (logarithmic_box_iff hX1 (by exact_mod_cast (hp i).1.pos)).mpr (hp i).2.2.2
  have he_A (y : ℝ) : A y = originalCDF (Z : ℝ) lp up y := by
    have eq : {p : Fin k → ℝ |
        (∀ i, (Z : ℝ) ≤ p i ∧ Real.log (p i)/ℓ ∈ Set.Ico (l i) (u i)) ∧ (∏ i, p i) ≤ y} =
        rawBox (Z : ℝ) lp up y := by
      ext p
      constructor
      · intro hp
        refine ⟨fun i => ⟨(hp.1 i).1,?_⟩,hp.2⟩
        have hZ' : (0 : ℝ)<Z := by exact_mod_cast (by omega : 0<Z)
        exact (logarithmic_box_iff hX1 (hZ'.trans_le (hp.1 i).1)).mp (hp.1 i).2
      · intro hp
        refine ⟨fun i => ⟨(hp.1 i).1,?_⟩,hp.2⟩
        have hZ' : (0 : ℝ)<Z := by exact_mod_cast (by omega : 0<Z)
        exact (logarithmic_box_iff hX1 (hZ'.trans_le (hp.1 i).1)).mpr (hp.1 i).2
    dsimp only [A,originalCDF]
    rw [eq]
  let v := rawV k X Z hX lp up w hsup
  let R := modelR k X Z hX lp up w hsup
  have hV (n : ℤ) : (if Squarefree n.natAbs then v n else 0) = V n := by
    unfold V
    by_cases hn : 0<n <;> by_cases hsq : Squarefree n.natAbs
    · have he_filter : boxes.filter (fun p => ((∏ i, p i : ℕ) : ℤ) = n) =
        atProduct (rawNat Z X lp up) n.natAbs := by
          rw [he_box,atProduct]
          congr 1
          funext p
          have hc : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg hn.le
          rw [← hc]
          exact propext (Int.ofNat_inj)
      simp only [rawV,v,weightedReal_apply,count,ite_eq_left,he_filter,hn,hsq,true_and]
      dsimp only [normalizer,ℓ]
      ring
    · simp only [hsq,not_false_eq_true,ite_eq_right,and_false]
    · simp only [rawV,v,weightedReal_apply,count,hn,hsq,ite_eq_right,ite_eq_left,ite_false,mul_zero,false_and]
    · simp only [hn,hsq,ite_eq_right,ite_false,and_false]
  have hR (n : ℤ) : R n = ρ n := by
    dsimp only [ρ]
    rw [he_A,he_A]
    change normalizer k X*w n*mass Z lp up n = _
    dsimp only [normalizer,ℓ,mass]
    ring
  have hFn (n : ℤ) : (residual k X Z d hX lp up w hsup) n = (F n : ℂ) := by
    dsimp only [StepWindowResidualData.residual]
    rw [StepWindowSparseMasks.weightedResidual,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,
      Finsupp.filter_apply,Finsupp.filter_apply,castComplex_apply,castComplex_apply]
    change (if Squarefree n.natAbs then (v n : ℂ) else 0) -
      ((d : ℂ)/(d.totient : ℂ))*(if IsUnit (n : ZMod d) then (R n : ℂ) else 0) = (F n : ℂ)
    have ht : (if Squarefree n.natAbs then (v n : ℂ) else 0) = (V n : ℂ) := by
      have hh := congrArg Complex.ofReal (hV n)
      by_cases hh' : Squarefree n.natAbs <;> simpa only [ite_eq_left,ite_eq_right,hh',ite_false,Complex.ofReal_zero] using hh
    rw [ht,hR]
    dsimp only [F,ud]
    by_cases hc : n.natAbs.Coprime d
    · have hU := (unit_iff d n).mpr hc
      simp only [if_pos hc,if_pos hU,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_div,
        Complex.ofReal_natCast]
      ring
    · have hU : ¬ IsUnit (n : ZMod d) := fun h => hc ((unit_iff d n).mp h)
      simp only [if_neg hc,if_neg hU,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_zero,mul_zero,sub_zero]
  unfold energy window
  simp_rw [hFn, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end StepWindowFrozenEncoding
end
