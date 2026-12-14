import Conjectures.Goldbach.R20RingRelationLatticeRank.Part093
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part120

section
namespace PrimeRelations.SignedBridge.Shortcut

open Real Finset MeasureTheory
open scoped ComplexConjugate

noncomputable section
private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem coe_mem_major {p : ℕ} (hp : 0 < p) {u : ℝ} (hu : u ∈ Minor.majorArcs p) :
    (u : UnitCircle) ∈ majorSet p := by
  obtain ⟨q,a,hq,cop,cut,near⟩ := hu
  let b := a.natMod q
  have qz : (0 : ℤ) < q := by exact_mod_cast hq
  have bz : (b : ℤ) = a % q := Int.toNat_of_nonneg (Int.emod_nonneg a qz.ne')
  have bc : b.Coprime q := by
    have eq := Int.gcd_emod a (q : ℤ)
    rw [← bz] at eq
    simpa [Int.gcd] using eq.trans (show Int.gcd a q = 1 from cop)
  have add : (a : ℝ) / q = (b : ℝ)/q + ((a / (q : ℤ) : ℤ) : ℝ) := by
    have id : (b : ℤ) + (q : ℤ)*(a / q) = a := bz ▸ Int.emod_add_mul_ediv a q
    have realId : (b : ℝ) + (q : ℝ)*((a / (q : ℤ) : ℤ) : ℝ) = (a : ℝ) := by exact_mod_cast id
    field_simp [(Nat.cast_pos (α:=ℝ)).mpr hq |>.ne']
    linarith only [realId]
  have centers : (((a : ℝ)/q : ℝ) : UnitCircle) = (((b : ℝ)/q : ℝ) : UnitCircle) := by
    rw [add,AddCircle.coe_add]
    have zz (z : ℤ) : ((z : ℝ) : UnitCircle) = 0 := by
      simpa only [zsmul_eq_mul, mul_one] using
        ((AddCircle.coe_zsmul (p:=(1:ℝ)) (n:=z) (x:=(1:ℝ))).trans
          (by rw [AddCircle.coe_period, smul_zero]))
    rw [zz,add_zero]
  unfold majorSet
  simp only [Set.mem_iUnion]
  refine ⟨q,⟨mem_Icc.mpr ⟨hq,Nat.le_floor (by simpa only [show (11/10:ℝ) = 1.1 by norm_num] using cut)⟩,⟨b,⟨mem_filter.mpr
    ⟨mem_range.mpr (Int.natMod_lt hq.ne'),bc⟩,?_⟩⟩⟩⟩
  rw [Metric.mem_closedBall, ← centers,dist_eq_norm, ← AddCircle.coe_sub]
  have lift : ‖((u - (a : ℝ)/q : ℝ) : UnitCircle)‖ ≤ ‖u - (a : ℝ)/q‖ :=
    QuotientAddGroup.norm_mk_le_norm
  refine lift.trans ?_
  rw [Real.norm_eq_abs,le_div_iff₀ (mul_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)) (Nat.cast_pos.mpr hp))]
  linarith only [near]

private theorem sine_at_real (p : ℕ) (u : ℝ) : sineSum p (u:UnitCircle) = Minor.smoothSum p u := by
  unfold sineSum Minor.smoothSum
  refine sum_congr rfl fun n _ => ?_
  have weight : Sine.weight (n/(p:ℝ)) = sin (π * n / p)^2 := by
    rw [Sine.weight,mul_div_assoc]
  have char : fourier (n:ℤ) (u:UnitCircle) =
      Complex.exp (2 * (π : ℂ) * Complex.I * (((n : ℝ) * u : ℝ) : ℂ)) := by
    rw [fourier_coe_apply]
    apply congrArg Complex.exp
    push_cast
    ring
  rw [weight,char]

theorem sine_minor_bound (grh : DirichletLNonvanishingRightOfHalf) {p : ℕ}
    (hp : 18888854245460153466880 < p) {α : UnitCircle} (outside : α ∉ majorSet p) :
    ‖sineSum p α‖ ≤ 0.27 * p / log p := by
  obtain ⟨u⟩ := α
  have h := Minor.smooth_minor_bound (N:=p) (α:=u) grh hp (fun hu => outside (coe_mem_major (by omega) hu))
  change ‖sineSum p (u:UnitCircle)‖ ≤ _
  rw [sine_at_real,show (0.27:ℝ) = 27/100 by norm_num]
  exact h

theorem sine_minor_integral (grh : DirichletLNonvanishingRightOfHalf) {p : ℕ}
    (hp : 18888854245460153466880 < p) :
    ‖∫ α in (majorSet p)ᶜ, sineIntegrand p α ∂AddCircle.haarAddCircle‖ ≤ 0.271*(p:ℝ)^2 := by
  let μ := (AddCircle.haarAddCircle : Measure UnitCircle)
  let A := (majorSet p)ᶜ
  let K := 0.27*p/log p
  have hp0 : 10^20 ≤ p := by omega
  have pr : (10:ℝ)^20 ≤ p := by exact_mod_cast hp0
  have lp : 0 < log (p:ℝ) := (by norm_num : (0:ℝ)<46).trans_le (log_bridge_range pr)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have cint := (sineIntegrand_cont p).integrable_of_hasCompactSupport (μ:=μ) (.of_compactSpace _)
  have sharp : Continuous (sharpFourierSum p) :=
    continuous_finsetSum _ fun n _ => continuous_const.mul (fourier _).continuous
  have majint : Integrable (fun α => K*‖sharpFourierSum p α‖^2) μ :=
    (continuous_const.mul (sharp.norm.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _)
  calc
    _ ≤ ∫ α in A, ‖sineIntegrand p α‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ α in A, K*‖sharpFourierSum p α‖^2 ∂μ := by
      apply setIntegral_mono_on cint.norm.integrableOn majint.integrableOn (measurable_majorSet p).compl
      intro α hα
      rw [sineIntegrand,norm_mul,norm_mul,norm_pow,Complex.norm_conj,fourier_apply,Circle.norm_coe,mul_one,mul_comm K]
      exact mul_le_mul_of_nonneg_left (sine_minor_bound grh hp hα) (sq_nonneg _)
    _ ≤ ∫ α, K*‖sharpFourierSum p α‖^2 ∂μ :=
      setIntegral_le_integral majint (Filter.Eventually.of_forall fun _ => mul_nonneg hK (sq_nonneg _))
    _ ≤ K*(1.001*p*log p) := by
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (sharp_energy hp0 grh) hK
    _ ≤ _ := by dsimp [K]; field_simp [lp.ne']; nlinarith [sq_nonneg (p:ℝ)]

end
end PrimeRelations.SignedBridge.Shortcut
end
