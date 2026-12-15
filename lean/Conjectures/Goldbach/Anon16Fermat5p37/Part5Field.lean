import Conjectures.Goldbach.Anon16Fermat5p37.Part5Cyclo

/- Discriminant argument adapted from kkkkkkyle's Anon16Fermat5p13.BClass. -/
noncomputable section
namespace F537Real.Bounds
open Polynomial NumberField Module Cyclo
open scoped NumberField ComplexConjugate Real

set_option maxHeartbeats 1000000 in
theorem primitive {B : Type*} [Field B] [IsAlgClosed B] (ρ : R →+* B) (hn : ρ lam ≠ 0) :
    ∃ z : B, IsPrimitiveRoot z 37 ∧ ρ lam = T z := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (X^2+C (ρ lam-2)*X+1 : B[X])
    (by rw [show (X^2+C (ρ lam-2)*X+1 : B[X]).degree = 2 by compute_degree!];decide)
  simp only [IsRoot.def,eval_add,eval_mul,eval_pow,eval_X,eval_one,eval_C] at hz
  have hz0 : z ≠ 0 := by intro e; rw [e] at hz; simp at hz
  have ht : ρ lam = T z := by unfold T; field_simp; linear_combination hz
  have hh : H 1 (-lam) = 0 := by
    rw [H_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (0:Fin 18)) (by
      change lam*1*1 + -lam = 0
      ring)
  have hm : H 1 (-ρ lam) = 0 := by
    simpa only [H,map_pow,map_mul,map_add,map_neg,map_one,map_ofNat,map_zero] using congrArg ρ hh
  have he : H z ((z-1)^2) = z^18 * H 1 (-ρ lam) := by
    rw [show (z-1)^2 = -z*ρ lam by rw [ht]; unfold T;field_simp;ring]
    unfold H
    ring
  have hp : z^37=1 := by
    have h := H_diff z 1
    rw [mul_one,he,hm,mul_zero,mul_zero,one_pow] at h
    exact sub_eq_zero.mp h.symm
  have h1 : z ≠ 1 := by
    intro e
    apply hn
    rw [ht,e]
    unfold T
    rw [inv_one];ring
  have ho := ((by decide : Nat.Prime 37).eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hp)).resolve_left
    (mt orderOf_eq_one_iff.mp h1)
  exact ⟨z,ho ▸ IsPrimitiveRoot.orderOf z,ht⟩

theorem real_embed (φ : K →+* ℂ) : ComplexEmbedding.IsReal φ := by
  apply ComplexEmbedding.isReal_iff.mpr
  suffices (ComplexEmbedding.conjugate φ).toRatAlgHom = φ.toRatAlgHom from
    congrArg AlgHom.toRingHom this
  apply AdjoinRoot.algHom_ext
  change conj (φ L) = φ L
  obtain ⟨z,hz,ht⟩ := primitive (φ.comp (algebraMap R K))
    (fun he => lam_prime.ne_zero (((φ.injective.comp (IsFractionRing.injective R K))) (he.trans (map_zero (φ.comp (algebraMap R K))).symm)))
  change φ L = T z at ht
  have hn := Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one (by decide)
  have hc : conj z=z⁻¹ := by
    apply mul_left_cancel₀ (hz.ne_zero (by decide))
    rw [Complex.mul_conj',hn,mul_inv_cancel₀ (hz.ne_zero (by decide))]
    norm_num
  rw [ht,T,map_sub,map_sub,map_ofNat,map_inv₀,hc,inv_inv]
  ring

local instance : IsTotallyReal K where
  isReal _ := InfinitePlace.isReal_iff.mpr (real_embed _)

theorem residue {F : Type*} [Field F] [Fintype F] (ρ : R →+* F) (hn : ρ lam ≠ 0) :
    Fintype.card F % 37 = 1 ∨ Fintype.card F % 37 = 36 := by
  let B := AlgebraicClosure F
  let l := algebraMap F B
  obtain ⟨z,hz,ht⟩ := primitive (l.comp ρ) ((map_ne_zero l).mpr hn)
  obtain ⟨p,hp,n,hpp,he⟩ := FiniteField.card' F
  let _ : Fact p.Prime := ⟨hpp⟩
  let _ : CharP B p := charP_of_injective_ringHom l.injective p
  let g := iterateFrobenius B p n.val
  have h1 : g (T z) = T z := by
    rw [←ht,RingHom.comp_apply]
    change l (ρ lam) ^ p ^ n.val = l (ρ lam)
    rw [←he,←map_pow,FiniteField.pow_card]
  have h0 := hz.ne_zero (by decide)
  have hg : g z ≠ 0 := (map_ne_zero g).mpr h0
  have h2 : (g z - z)*(g z*z-1) = 0 := by
    rw [T,map_sub,map_sub,map_ofNat,map_inv₀] at h1
    field_simp at h1
    linear_combination -h1
  have hq : g z = z^Fintype.card F := by rw [he];rfl
  rw [hq] at h2
  rcases mul_eq_zero.mp h2 with h|h
  · have hcard := Fintype.one_lt_card (α:=F)
    have hd := hz.dvd_of_pow_eq_one (Fintype.card F-1) (by
      apply mul_right_cancel₀ h0
      rw [←pow_succ,Nat.sub_add_cancel (by omega),one_mul,sub_eq_zero.mp h])
    omega
  · have hd := hz.dvd_of_pow_eq_one (Fintype.card F+1) (by rw [pow_succ,sub_eq_zero.mp h])
    omega

set_option maxHeartbeats 1200000 in
private theorem f_deriv :
    aeval lam (derivative fZ) = 18*lam^17-629*lam^16+10064*lam^15-97680*lam^14+642320*lam^13-3026933*lam^12+10545444*lam^11-27619020*lam^10+54761850*lam^9-82142775*lam^8+92486680*lam^7-76964440*lam^6+46178664*lam^5-19241110*lam^4+5258440*lam^3-860472*lam^2+71706*lam-2109 := by
  norm_num [fZ,derivative_pow,derivative_mul,derivative_ofNat,map_ofNat]
  ring

set_option maxHeartbeats 6000000 in
theorem different : lam^17 ∈ differentIdeal ℤ R := by
  have had : Algebra.adjoin ℚ ({algebraMap R K lam} : Set K) = ⊤ :=
    AdjoinRoot.adjoinRoot_eq_top (f := f)
  have h := aeval_derivative_mem_differentIdeal ℤ ℚ K lam had
  have h₁ : aeval lam (derivative fZ) ∈ differentIdeal ℤ R := by
    have he : aeval lam fZ = 0 := by
      simp only [fZ,map_add,map_sub,map_mul,map_pow,map_ofNat,aeval_X]
      exact lam_eq
    obtain ⟨q,hq⟩ := minpoly.isIntegrallyClosed_dvd lam.isIntegral he
    rw [hq, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
    exact Ideal.mul_mem_right _ _ h
  rw [f_deriv] at h₁
  have h₂ : lam^17 = (47763870*lam^17-1589854530*lam^16+24140604270*lam^15-221442039600*lam^14+1369837018830*lam^13-6040934686908*lam^12+19577011368312*lam^11-47365548372688*lam^10+86056923649650*lam^9-117151313937092*lam^8+118320420204368*lam^7-87054398207392*lam^6+45335861296715*lam^5-15999208249425*lam^4+3579035093235*lam^3-455477504940*lam^2+27095761110*lam-477638700) *
      (18*lam^17-629*lam^16+10064*lam^15-97680*lam^14+642320*lam^13-3026933*lam^12+10545444*lam^11-27619020*lam^10+54761850*lam^9-82142775*lam^8+92486680*lam^7-76964440*lam^6+46178664*lam^5-19241110*lam^4+5258440*lam^3-860472*lam^2+71706*lam-2109) := by
    linear_combination (-859749660*lam^16+26850118350*lam^15-381008048820*lam^14+3251555575740*lam^13-18616925983260*lam^12+75537083937744*lam^11-223656631956720*lam^10+490302797237568*lam^9-799066698600836*lam^8+963698601466944*lam^7-848809766950944*lam^6+533513016907200*lam^5-230764977413190*lam^4+64934963366055*lam^3-10858729391370*lam^2+918274047570*lam-27225405900) * lam_eq
  rw [h₂]
  exact Ideal.mul_mem_left _ _ h₁

theorem discr_bound : (NumberField.discr K).natAbs ≤ 37^17 := by
  have h := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr different)
  rw [← Ideal.span_singleton_pow,map_pow,lam_norm] at h
  rw [NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow ℚ ℤ K R,
    NumberField.discr_rat, Int.natAbs_one, one_pow, mul_one]
  exact Nat.le_of_dvd (by decide) h


open InfinitePlace
theorem bound :
    (4 / π) ^ nrComplexPlaces K *
      (((finrank ℚ K).factorial : ℝ) / (finrank ℚ K) ^ (finrank ℚ K) *
      Real.sqrt |(NumberField.discr K : ℝ)|) < 3476567 := by
  have hd : |(NumberField.discr K:ℝ)| ≤ 37^17 := by
    have hc : |NumberField.discr K| ≤ 37^17 := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast discr_bound
    exact_mod_cast hc
  have hs : √|(NumberField.discr K:ℝ)| ≤ 21365578410754 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,hd.trans (by norm_num)⟩
  rw [degree,IsTotallyReal.nrComplexPlaces_eq_zero]
  norm_num [Nat.factorial]
  linarith

end F537Real.Bounds
