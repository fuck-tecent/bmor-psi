import Conjectures.Goldbach.ContinuousParseval
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part094
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part095
import Conjectures.Goldbach.R20RingRelationLatticeRank.Part116
import Conjectures.Goldbach.RhSchoenfeldPsi

section
namespace PrimeRelations.SignedBridge

open Finset Real MeasureTheory ArithmeticFunction
open scoped ComplexConjugate

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
abbrev UnitCircle := AddCircle (1:ℝ)

noncomputable def cutoff (p : ℕ) := ⌊1.1*(Real.log p)^2⌋₊

noncomputable def majorSet (p : ℕ) : Set UnitCircle :=
  ⋃ q ∈ Icc 1 (cutoff p), ⋃ h ∈ (range q).filter (fun h => h.Coprime q),
    Metric.closedBall (((h:ℝ)/q:ℝ):UnitCircle) (2*Real.log p/((q.totient:ℝ)*p))

theorem measurable_majorSet (p : ℕ) : MeasurableSet (majorSet p) := by
  unfold majorSet
  measurability

noncomputable def integrand (p : ℕ) (α : UnitCircle) : ℂ :=
  sharpFourierSum p α^2 * conj (anchorFourierSum p α) * fourier (-(p:ℤ)) α

private theorem sharp_continuous (p : ℕ) : Continuous (sharpFourierSum p) := by
  unfold sharpFourierSum
  exact continuous_finsetSum _ fun n _ => continuous_const.mul (fourier _).continuous

private theorem anchor_continuous {p : ℕ} (hp : 0 < p) : Continuous (anchorFourierSum p) := by
  apply continuous_tsum (fun n => continuous_const.mul (fourier _).continuous) (summable_anchorWeight hp)
  intro n α
  change ‖(anchorWeight p n:ℂ)*fourier (n:ℤ) α‖ ≤ _
  rw [norm_mul,fourier_apply,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (anchorWeight_nonneg p n)]

set_option maxHeartbeats 1600000 in
private theorem sharp_parseval (p : ℕ) :
    (∫ α : UnitCircle, ‖sharpFourierSum p α‖^2 ∂AddCircle.haarAddCircle) =
      ∑ n ∈ Icc 1 p, (vonMangoldt n)^2 := by
  have tr := AddCircle.intervalIntegral_preimage 1 0 (fun α => ‖sharpFourierSum p α‖^2)
  rw [AddCircle.volume_eq_smul_haarAddCircle] at tr
  simp only [ENNReal.ofReal_one,one_smul,zero_add] at tr
  rw [← tr]
  have pc := Conjectures.Goldbach.ContinuousParseval p vonMangoldt
  have S : range (p+1) = insert 0 (Icc 1 p) := by ext n; simp; omega
  simp only [S,sum_insert (show 0 ∉ Icc 1 p by simp),ArithmeticFunction.map_zero,
    Complex.ofReal_zero,zero_mul,zero_add,zero_pow (by decide : 2 ≠ 0)] at pc
  have eq (t : ℝ) : sharpFourierSum p (t:UnitCircle) =
      ∑ n ∈ Icc 1 p, (vonMangoldt n:ℂ) *
        Complex.exp (((2*π*((n:ℝ)*t):ℝ):ℂ)*Complex.I) := by
    unfold sharpFourierSum
    apply sum_congr rfl
    intro n _
    rw [fourier_coe_apply]
    congr 2
    push_cast; ring
  simp_rw [eq]
  exact pc

theorem sharp_energy {p : ℕ} (hp : 10^20 ≤ p) (grh : DirichletLNonvanishingRightOfHalf) :
    (∫ α : UnitCircle, ‖sharpFourierSum p α‖^2 ∂AddCircle.haarAddCircle) ≤
      1.001*(p:ℝ)*Real.log p := by
  have pr : (10:ℝ)^20 ≤ p := by exact_mod_cast hp
  have pp : 0 < (p:ℝ) := lt_of_lt_of_le (by norm_num) pr
  have rh : ∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := fun s hs hs1 => by
    simpa only [DirichletCharacter.LFunction_modOne_eq] using
      grh 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr hs1)
  have psi := Conjectures.Goldbach.RhSchoenfeldPsi rh (p:ℝ) (by linarith only [pr])
  rw [Nat.floor_natCast] at psi
  let L := Real.log (p:ℝ)
  have l0 : 0 ≤ L := (by norm_num : (0:ℝ)≤46).trans (log_bridge_range pr)
  have sd := exceptional_mass_budget pr
  have small : sqrt p*L^2 ≤ (p:ℝ)/1000 := by
    apply le_of_mul_le_mul_left (a:=(p:ℝ)) _ pp
    change 3*(p:ℝ)*L^2*(2*sqrt p+2*L) < _ at sd
    nlinarith only [sd,show 0≤(p:ℝ)*L^2*sqrt p by positivity,show 0≤(p:ℝ)*L^3 by positivity]
  have er : sqrt p*L^2/(8*π) ≤ (p:ℝ)/1000 := by
    apply le_trans _ small
    apply div_le_self (by positivity); linarith only [pi_gt_three]
  have total : ∑ n ∈ Icc 1 p, vonMangoldt n ≤ 1.001*(p:ℝ) := by
    linarith only [(abs_le.mp psi).2,er]
  rw [sharp_parseval]
  calc
    _ ≤ ∑ n ∈ Icc 1 p, vonMangoldt n*L := by
      apply sum_le_sum; intro n hn
      rw [sq]
      exact mul_le_mul_of_nonneg_left (vonMangoldt_le_log.trans
        (log_le_log (by exact_mod_cast (mem_Icc.mp hn).1)
          (by exact_mod_cast (mem_Icc.mp hn).2))) vonMangoldt_nonneg
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right total l0

theorem minor_contribution {p : ℕ} (hp : 10^20 ≤ p) (grh : DirichletLNonvanishingRightOfHalf)
    (minor : ∀ α ∉ majorSet p, ‖anchorFourierSum p α‖ ≤ 0.18*p/Real.log p) :
    ‖∫ α in (majorSet p)ᶜ, integrand p α ∂AddCircle.haarAddCircle‖ ≤ 0.181*(p:ℝ)^2 := by
  let μ := (AddCircle.haarAddCircle : Measure UnitCircle)
  let A := (majorSet p)ᶜ
  let K := 0.18*p/Real.log p
  have pp : 0 < p := by omega
  have pr : (10:ℝ)^20 ≤ p := by exact_mod_cast hp
  have lp : 0 < Real.log (p:ℝ) := (by norm_num : (0:ℝ)<46).trans_le (log_bridge_range pr)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have cont : Continuous (integrand p) := (((sharp_continuous p).pow 2).mul
    (Complex.continuous_conj.comp (anchor_continuous pp))).mul (fourier _).continuous
  have cint : Integrable (integrand p) μ := cont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have majcont : Continuous (fun α => K*‖sharpFourierSum p α‖^2) :=
    continuous_const.mul ((sharp_continuous p).norm.pow 2)
  have majint : Integrable (fun α => K*‖sharpFourierSum p α‖^2) μ :=
    majcont.integrable_of_hasCompactSupport (.of_compactSpace _)
  calc
    _ ≤ ∫ α in A, ‖integrand p α‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ α in A, K*‖sharpFourierSum p α‖^2 ∂μ := by
      apply setIntegral_mono_on cint.norm.integrableOn majint.integrableOn (measurable_majorSet p).compl
      intro α hα
      rw [integrand,norm_mul,norm_mul,norm_pow,Complex.norm_conj,fourier_apply,Circle.norm_coe,mul_one,mul_comm K]
      exact mul_le_mul_of_nonneg_left (minor α hα) (sq_nonneg _)
    _ ≤ ∫ α, K*‖sharpFourierSum p α‖^2 ∂μ :=
      setIntegral_le_integral majint (Filter.Eventually.of_forall fun _ => mul_nonneg hK (sq_nonneg _))
    _ ≤ K*(1.001*p*Real.log p) := by
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (sharp_energy hp grh) hK
    _ ≤ _ := by dsimp [K]; field_simp [lp.ne']; nlinarith [sq_nonneg (p:ℝ)]

theorem rank_from_signed_arcs (grh : DirichletLNonvanishingRightOfHalf)
    (table : ShortGapPairTable 1700000000000 50000)
    (major : ∀ p : ℕ, 10^20 < p → p.Prime →
      0.19*(p:ℝ)^2 ≤ (∫ α in majorSet p, integrand p α ∂AddCircle.haarAddCircle).re)
    (minor : ∀ p : ℕ, 10^20 < p → p.Prime → ∀ α ∉ majorSet p,
      ‖anchorFourierSum p α‖ ≤ 0.18*p/Real.log p) : ∀ m : ℕ, 5 ≤ m → rankGoal m := by
  rw [global_rank_iff_witnesses]
  intro p h7 pp
  by_cases lo : p ≤ 10^20
  · exact witnessed_through_short_gap20 grh table h7 lo pp
  have hp := lt_of_not_ge lo
  apply witness_of_signed_count hp.le
  have cnt := signedFourierIntegral_eq_signedCount (p:=p) (by omega)
  have cont : Continuous (integrand p) := (((sharp_continuous p).pow 2).mul
    (Complex.continuous_conj.comp (anchor_continuous (by omega)))).mul (fourier _).continuous
  have split := integral_add_compl (measurable_majorSet p)
    (cont.integrable_of_hasCompactSupport (μ:=AddCircle.haarAddCircle) (.of_compactSpace _))
  change _ + _ = signedFourierIntegral p at split
  rw [cnt] at split
  have eq := congrArg Complex.re split
  rw [Complex.add_re,Complex.ofReal_re] at eq
  have small := minor_contribution hp.le grh (minor p hp pp)
  have lower := (abs_le.mp ((Complex.abs_re_le_norm _).trans small)).1
  linarith only [major p hp pp,lower,eq,sq_nonneg (p:ℝ)]

theorem rank_from_model_replacement (grh : DirichletLNonvanishingRightOfHalf)
    (table : ShortGapPairTable 1700000000000 50000)
    (major : ∀ p : ℕ, 10^20 < p → p.Prime →
      (p:ℝ)^2*(∑ q ∈ Icc 1 (cutoff p), denominatorMass (Real.log p) q p) -
        (∫ α in majorSet p, integrand p α ∂AddCircle.haarAddCircle).re ≤ 0.35*(p:ℝ)^2)
    (minor : ∀ p : ℕ, 10^20 < p → p.Prime → ∀ α ∉ majorSet p,
      ‖anchorFourierSum p α‖ ≤ 0.18*p/Real.log p) : ∀ m : ℕ, 5 ≤ m → rankGoal m := by
  apply rank_from_signed_arcs grh table _ minor
  intro p hp pp
  have pr : (10:ℝ)^20 ≤ p := by exact_mod_cast hp.le
  have pos : (0:ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have l := log_bridge_range pr
  have l0 : 0 ≤ Real.log (p:ℝ) := by linarith only [l]
  have two : 2 ≤ cutoff p := Nat.le_floor (by
    norm_num only [Nat.cast_ofNat]
    nlinarith only [l,sq_nonneg (Real.log (p:ℝ)-1)])
  have up := ShortAnchor.log_at_scale (X:=(p:ℝ)) (by linarith only [pr])
  have sqr := pow_le_pow_left₀ (mul_nonneg (by norm_num) l0) up 2
  rw [sq_sqrt pos.le] at sqr
  have before : cutoff p < p := by
    apply Nat.floor_lt (by positivity) |>.mpr
    nlinarith only [sqr,pos,sq_nonneg (Real.log (p:ℝ))]
  have model := major_model_floor pp before two (by linarith only [l] : 1≤Real.log (p:ℝ))
  have floor := mul_le_mul_of_nonneg_left model.le (sq_nonneg (p:ℝ))
  linarith only [floor,major p hp pp]

end PrimeRelations.SignedBridge
end
