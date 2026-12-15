import Conjectures.Goldbach.Anon16Fermat5p43.BRam
/- Adapted from Anon16Fermat5p17.BClass. -/
noncomputable section
namespace F543Real
open NumberField Polynomial
set_option maxHeartbeats 4000000 in
private theorem f_deriv :
    aeval lam (derivative fZ) = 21*lam^20-860*lam^19+16340*lam^18-191178*lam^17+1541679*lam^16-9087792*lam^15+40526640*lam^14-139591760*lam^13+375900668*lam^12-796024944*lam^11+1326708240*lam^10-1733766450*lam^9+1761730425*lam^8-1373246280*lam^7+805006440*lam^6-345002760*lam^5+103820275*lam^4-20670100*lam^3+2480412*lam^2-152306*lam+3311 := by
  norm_num [fZ,derivative_pow,derivative_mul,derivative_ofNat,map_ofNat]
  ring

set_option maxHeartbeats 5000000 in
theorem different : lam^20 ∈ differentIdeal ℤ R := by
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
  have h₂ : lam^20 = (2127501480*lam^20-83504433090*lam^19+1516589430018*lam^18-16911836572440*lam^17+129564286436102*lam^16-722998148041422*lam^15+3040012271296858*lam^14-9828859317051896*lam^13+24718175027164520*lam^12-48600468023554749*lam^11+74701568978215017*lam^10-89319507295350808*lam^9+82261361685463405*lam^8-57454305651084225*lam^7+29750490000484695*lam^6-11058695164249980*lam^5+2817111906267120*lam^4-458947926623670*lam^3+42826088883270*lam^2-1877338440120*lam+24466267020) * (21*lam^20-860*lam^19+16340*lam^18-191178*lam^17+1541679*lam^16-9087792*lam^15+40526640*lam^14-139591760*lam^13+375900668*lam^12-796024944*lam^11+1326708240*lam^10-1733766450*lam^9+1761730425*lam^8-1373246280*lam^7+805006440*lam^6-345002760*lam^5+103820275*lam^4-20670100*lam^3+2480412*lam^2-152306*lam+3311) := by
    linear_combination (-44677531080*lam^19+1662110531250*lam^18-28532135098428*lam^17+299792468762676*lam^16-2156576062514244*lam^15+11255337623836306*lam^14-44065345573657980*lam^13+131976983420388876*lam^12-305634655618476272*lam^11+549525383982165393*lam^10-766005080702412366*lam^9+822312492556395050*lam^8-671552711478854730*lam^7+409413580978715235*lam^6-181274540845815690*lam^5+56016855060094890*lam^4-11388512702245800*lam^3+1388198111519670*lam^2-86154080512500*lam+1883902560540)*lam_eq
  rw [h₂]
  exact Ideal.mul_mem_left _ _ h₁

theorem discr_bound : (NumberField.discr K).natAbs ≤ 43^20 := by
  have h := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr different)
  rw [← Ideal.span_singleton_pow,map_pow,lam_norm] at h
  rw [NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow ℚ ℤ K R,
    NumberField.discr_rat, Int.natAbs_one, one_pow, mul_one]
  exact Nat.le_of_dvd (by decide) h

end F543Real
end
