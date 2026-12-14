import Mathlib
import Conjectures.PlanarJacobian.RedAsymptoticCurveSingularParametrizations.ResultantEscape
import Conjectures.PlanarJacobian.RedAsymptoticCurveSingularParametrizations.FormalPuiseux

namespace AsymCurve

open MvPolynomial

/-! ### Plane Nullstellensatz for irreducible curves via resultants -/

lemma isPrimitive_toPolyY_of_irreducible {K : A} (hK : Irreducible K)
    (hdeg : 0 < (toPolyY K).natDegree) : (toPolyY K).IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro c hc
  obtain ⟨q, hq⟩ := hc
  have hdvd : fromPolyY (Polynomial.C c) * fromPolyY q = K := by
    rw [← map_mul, ← hq, fromPolyY_toPolyY]
  rcases hK.isUnit_or_isUnit hdvd.symm with hu | hu
  · obtain ⟨a, ha, hca⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    have h1 := congrArg toPolyY hca
    rw [toPolyY_fromPolyY] at h1
    have h2 : c = Polynomial.C a := by
      have := congrArg (fun p : Polynomial (Polynomial ℂ) => p.coeff 0) h1
      simpa [toPolyY] using this
    rw [h2]
    exact ha.map Polynomial.C
  · obtain ⟨a, _, hqa⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    have h1 := congrArg toPolyY hqa
    rw [toPolyY_fromPolyY] at h1
    have hK_eq : toPolyY K = Polynomial.C (c * Polynomial.C a) := by
      rw [hq, h1, map_mul]; simp [toPolyY]
    rw [hK_eq, Polynomial.natDegree_C] at hdeg
    omega

lemma poly_sum_coeff_dc {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  change Polynomial.lcoeff R k (∑ i ∈ s, f i) = _
  exact map_sum (Polynomial.lcoeff R k) f s

lemma dvd_of_zero_subset {K H : A} (hK : Irreducible K)
    (hsub : ∀ w : Plane, eval w K = 0 → eval w H = 0) : K ∣ H := by
  classical
  by_contra hndvd
  have hHne : H ≠ 0 := fun h => hndvd (h ▸ dvd_zero K)
  by_cases hdy : (toPolyY K).natDegree = 0
  · set kx := (toPolyY K).coeff 0
    have hKeq : toPolyY K = Polynomial.C kx := Polynomial.eq_C_of_natDegree_eq_zero hdy
    have hkx_deg : 0 < kx.natDegree := by
      by_contra h0
      have hk0 : kx.natDegree = 0 := by omega
      have hkxC : kx = Polynomial.C (kx.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hk0
      have hKC : K = C (kx.coeff 0) := by
        have := congrArg fromPolyY hKeq
        rw [fromPolyY_toPolyY, hkxC] at this
        simpa [fromPolyY] using this
      have hc0 : kx.coeff 0 ≠ 0 := fun h => hK.ne_zero (by rw [hKC, h, map_zero])
      exact hK.not_isUnit (hKC ▸ hc0.isUnit.map MvPolynomial.C)
    obtain ⟨u₀, hu₀⟩ := IsAlgClosed.exists_root kx (by
      rw [Polynomial.degree_eq_natDegree (fun h => by rw [h, Polynomial.natDegree_zero] at hkx_deg; omega)]
      exact_mod_cast hkx_deg.ne')
    have hu₀_dvd_kx : Polynomial.X - Polynomial.C u₀ ∣ kx := Polynomial.dvd_iff_isRoot.mpr hu₀
    have hX0_dvd_K : X 0 - C u₀ ∣ K := by
      obtain ⟨q, hq⟩ := hu₀_dvd_kx
      refine ⟨fromPolyY (Polynomial.C q), ?_⟩
      have h1 : fromPolyY (Polynomial.C (Polynomial.X - Polynomial.C u₀) * Polynomial.C q) = K := by
        rw [← map_mul, ← hq, ← hKeq, fromPolyY_toPolyY]
      simpa [fromPolyY] using h1.symm
    have hK_ass : Associated (X 0 - C u₀) K := by
      obtain ⟨r, hr⟩ := hX0_dvd_K
      rcases hK.isUnit_or_isUnit hr with hu | hu
      · exfalso
        have hev0 := (hu.map (eval ![u₀, 0])).ne_zero
        simp at hev0
      · exact ⟨hu.unit, hr.symm⟩
    have hevH_zero : ∀ v : ℂ, (evalX u₀ H).eval v = 0 := by
      intro v
      rw [evalX_eval]
      apply hsub ![u₀, v]
      rw [← evalX_eval, ← map_toPolyY_evalX, hKeq, Polynomial.map_C, Polynomial.eval_C]
      exact hu₀
    have hevH : evalX u₀ H = 0 := Polynomial.funext fun v => by rw [hevH_zero v, Polynomial.eval_zero]
    have hdvd_coeff : ∀ j : ℕ, Polynomial.X - Polynomial.C u₀ ∣ (toPolyY H).coeff j := by
      intro j
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
      have := congrArg (fun p : Polynomial ℂ => p.coeff j) hevH
      rw [← map_toPolyY_evalX, Polynomial.coeff_map, Polynomial.coeff_zero] at this
      exact this
    have hX0_dvd_H : X 0 - C u₀ ∣ H := by
      choose qj hqj using hdvd_coeff
      let Qp : Polynomial (Polynomial ℂ) := ∑ j ∈ (toPolyY H).support, Polynomial.monomial j (qj j)
      have hmul : Polynomial.C (Polynomial.X - Polynomial.C u₀) * Qp = toPolyY H := by
        ext j
        rw [Polynomial.coeff_C_mul]
        unfold Qp
        rw [poly_sum_coeff_dc]
        by_cases hj : j ∈ (toPolyY H).support
        · rw [Finset.sum_eq_single j]
          · simp [← hqj j]
          · intro i _ hij; simp [Polynomial.coeff_monomial, Ne.symm hij]
          · intro hnot; exact absurd hj hnot
        · rw [Finset.sum_eq_zero, mul_zero, Polynomial.notMem_support_iff.mp hj]
          intro i hi; simp [Polynomial.coeff_monomial, show j ≠ i from fun h => hj (h ▸ hi)]
      refine ⟨fromPolyY Qp, ?_⟩
      have := congrArg fromPolyY hmul
      rw [map_mul, fromPolyY_toPolyY] at this
      simpa [fromPolyY] using this.symm
    exact hndvd (hK_ass.symm.dvd.trans hX0_dvd_H)
  · have hdy_pos : 0 < (toPolyY K).natDegree := Nat.pos_of_ne_zero hdy
    have hPrimK : (toPolyY K).IsPrimitive := isPrimitive_toPolyY_of_irreducible hK hdy_pos
    let ι : Polynomial ℂ →+* RatFunc ℂ := algebraMap (Polynomial ℂ) (RatFunc ℂ)
    set pK := (toPolyY K).map ι
    set pH := (toPolyY H).map ι
    have hdpK : pK.natDegree = (toPolyY K).natDegree :=
      Polynomial.natDegree_map_eq_of_injective (RatFunc.algebraMap_injective ℂ) _
    have hdpH : pH.natDegree = (toPolyY H).natDegree :=
      Polynomial.natDegree_map_eq_of_injective (RatFunc.algebraMap_injective ℂ) _
    have hpK_ne : pK ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hdpK; omega
    have hcop : IsCoprime pK pH := by
      set g := EuclideanDomain.gcd pK pH
      have hgnz : g ≠ 0 := fun h => hpK_ne (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_left pK pH))
      have hgd0 : g.natDegree = 0 := by
        by_contra hgd
        let d : Polynomial ℂ := ∏ i ∈ g.support, (g.coeff i).denom
        have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => RatFunc.denom_ne_zero (g.coeff i)
        have hιd : ι d ≠ 0 := by
          simpa only [map_zero] using (RatFunc.algebraMap_injective ℂ).ne hd0
        let gInt : Polynomial (Polynomial ℂ) := ∑ i ∈ g.support,
          Polynomial.monomial i ((g.coeff i).num * (∏ j ∈ g.support.erase i, (g.coeff j).denom))
        have hgInt_map : gInt.map ι = Polynomial.C (ι d) * g := by
          ext k
          rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
          simp only [gInt, poly_sum_coeff_dc, Polynomial.coeff_monomial]
          by_cases hk : k ∈ g.support
          · rw [Finset.sum_eq_single k]
            · simp only [Finsupp.single_eq_same, map_mul]
              have hprod : d = (g.coeff k).denom * ∏ j ∈ g.support.erase k, (g.coeff j).denom :=
                (Finset.mul_prod_erase g.support (fun j => (g.coeff j).denom) hk).symm
              have hnum : ι (g.coeff k).num = ι (g.coeff k).denom * g.coeff k := by
                have := RatFunc.num_div_denom (g.coeff k)
                have hdn : ι (g.coeff k).denom ≠ 0 := by
                  simpa only [map_zero] using (RatFunc.algebraMap_injective ℂ).ne (RatFunc.denom_ne_zero (g.coeff k))
                calc ι (g.coeff k).num = (ι (g.coeff k).num / ι (g.coeff k).denom) * ι (g.coeff k).denom := by
                      field_simp
                  _ = g.coeff k * ι (g.coeff k).denom := by rw [this]
                  _ = ι (g.coeff k).denom * g.coeff k := mul_comm _ _
              rw [hprod, map_mul, hnum]; ring
            · intro i _ hik; simp [hik]
            · intro hnot; exact absurd hk hnot
          · rw [Finset.sum_eq_zero (fun i hi => by simp [show i ≠ k from fun h => hk (h ▸ hi)]),
              map_zero, Polynomial.notMem_support_iff.mp hk, mul_zero]
        let gPrim := gInt.primPart
        have hPrim : gPrim.IsPrimitive := Polynomial.isPrimitive_primPart gInt
        have hPrim_deg : 0 < gPrim.natDegree := by
          have h1 : gPrim.natDegree = gInt.natDegree := Polynomial.natDegree_primPart gInt
          have h2 : gInt.natDegree = (gInt.map ι).natDegree :=
            (Polynomial.natDegree_map_eq_of_injective (RatFunc.algebraMap_injective ℂ) gInt).symm
          rw [h1, h2, hgInt_map, Polynomial.natDegree_C_mul hιd]
          exact Nat.pos_of_ne_zero hgd
        have hgPrim_dvd_g : gPrim.map ι ∣ g := by
          have h1 := Polynomial.eq_C_content_mul_primPart gInt
          have h2 := congrArg (Polynomial.map ι) h1
          rw [Polynomial.map_mul, Polynomial.map_C, hgInt_map] at h2
          refine ⟨Polynomial.C ((ι d)⁻¹ * ι gInt.content), ?_⟩
          have h3 : Polynomial.C (ι d)⁻¹ * (Polynomial.C (ι d) * g) =
              Polynomial.C (ι d)⁻¹ * (Polynomial.C (ι gInt.content) * gPrim.map ι) :=
            congrArg (Polynomial.C (ι d)⁻¹ * ·) h2
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hιd, map_one, one_mul] at h3
          rw [h3, map_mul]; ring
        have hdvdK : gPrim ∣ toPolyY K := by
          rw [hPrim.dvd_iff_fraction_map_dvd_fraction_map (K := RatFunc ℂ)]
          exact hgPrim_dvd_g.trans (EuclideanDomain.gcd_dvd_left pK pH)
        have hdvdH : gPrim ∣ toPolyY H := by
          rw [hPrim.dvd_iff_fraction_map_dvd_fraction_map (K := RatFunc ℂ)]
          exact hgPrim_dvd_g.trans (EuclideanDomain.gcd_dvd_right pK pH)
        have h0K : fromPolyY gPrim ∣ K := by
          obtain ⟨u, hu⟩ := hdvdK
          exact ⟨fromPolyY u, by have := congrArg fromPolyY hu; rwa [map_mul, fromPolyY_toPolyY] at this⟩
        have h0H : fromPolyY gPrim ∣ H := by
          obtain ⟨u, hu⟩ := hdvdH
          exact ⟨fromPolyY u, by have := congrArg fromPolyY hu; rwa [map_mul, fromPolyY_toPolyY] at this⟩
        have hnu : ¬ IsUnit (fromPolyY gPrim) := by
          intro hu
          obtain ⟨c, _, hc⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
          have hdeg0 : gPrim.natDegree = 0 := by
            have := congrArg toPolyY hc
            rw [toPolyY_fromPolyY] at this
            rw [this]; simp [toPolyY]
          omega
        obtain ⟨r, hr⟩ := h0K
        rcases hK.isUnit_or_isUnit hr with hu | hu
        · exact hnu hu
        · have hass : Associated (fromPolyY gPrim) K := ⟨hu.unit, hr.symm⟩
          exact hndvd (hass.symm.dvd.trans h0H)
      have hgC : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hgd0
      have hc0 : g.coeff 0 ≠ 0 := fun h => hgnz (by rw [hgC, h, map_zero])
      have hab := EuclideanDomain.gcd_eq_gcd_ab pK pH
      refine ⟨Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdA pK pH,
              Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdB pK pH, ?_⟩
      have h1 : Polynomial.C (g.coeff 0)⁻¹ * g = 1 := by
        conv_lhs => arg 2; rw [hgC]
        rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
      calc Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdA pK pH * pK +
            Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdB pK pH * pH
          = Polynomial.C (g.coeff 0)⁻¹ * (pK * EuclideanDomain.gcdA pK pH +
              pH * EuclideanDomain.gcdB pK pH) := by ring
        _ = Polynomial.C (g.coeff 0)⁻¹ * g := by rw [← hab]
        _ = 1 := h1
    set res := (toPolyY K).resultant (toPolyY H) (toPolyY K).natDegree (toPolyY H).natDegree
    have hres_ne : res ≠ 0 := by
      intro hz
      have hmap0 : ι res = 0 := by rw [hz, map_zero]
      unfold res at hmap0
      rw [← Polynomial.resultant_map_map] at hmap0
      change pK.resultant pH (toPolyY K).natDegree (toPolyY H).natDegree = 0 at hmap0
      rw [← hdpK, ← hdpH, Polynomial.resultant_eq_zero_iff] at hmap0
      exact hmap0.2 hcop
    have hlcK_ne : (toPolyY K).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
      intro h; rw [h, Polynomial.natDegree_zero] at hdy_pos; omega)
    have hlcH_ne : (toPolyY H).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
      intro h; exact hHne (by have := congrArg fromPolyY h; rwa [fromPolyY_toPolyY, map_zero] at this))
    set bad := res * (toPolyY K).leadingCoeff * (toPolyY H).leadingCoeff
    have hbad_ne : bad ≠ 0 := mul_ne_zero (mul_ne_zero hres_ne hlcK_ne) hlcH_ne
    have hfin : {u : ℂ | bad.eval u = 0}.Finite := bad.roots.toFinset.finite_toSet.subset (fun u hu =>
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hbad_ne).mpr hu))
    obtain ⟨u₀, hu₀⟩ := (Set.Infinite.sdiff Set.infinite_univ hfin).nonempty
    have hbad0 : bad.eval u₀ ≠ 0 := hu₀.2
    simp only [bad, Polynomial.eval_mul] at hbad0
    have hres0 : res.eval u₀ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hbad0)
    have hlcK0 : (toPolyY K).leadingCoeff.eval u₀ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hbad0)
    have hlcH0 : (toPolyY H).leadingCoeff.eval u₀ ≠ 0 := right_ne_zero_of_mul hbad0
    have hdKu : (evalX u₀ K).natDegree = (toPolyY K).natDegree := by
      rw [← map_toPolyY_evalX]
      apply le_antisymm Polynomial.natDegree_map_le
      apply Polynomial.le_natDegree_of_ne_zero
      rw [Polynomial.coeff_map]; exact hlcK0
    have hdHu : (evalX u₀ H).natDegree = (toPolyY H).natDegree := by
      rw [← map_toPolyY_evalX]
      apply le_antisymm Polynomial.natDegree_map_le
      apply Polynomial.le_natDegree_of_ne_zero
      rw [Polynomial.coeff_map]; exact hlcH0
    obtain ⟨v₀, hv₀⟩ := IsAlgClosed.exists_root (evalX u₀ K) (by
      rw [Polynomial.degree_eq_natDegree (fun h => by rw [h, Polynomial.natDegree_zero] at hdKu; omega)]
      exact_mod_cast (show (evalX u₀ K).natDegree ≠ 0 by omega))
    have hv₀' : (evalX u₀ K).eval v₀ = 0 := hv₀
    have hv₀H : (evalX u₀ H).eval v₀ = 0 := by
      rw [evalX_eval]; exact hsub ![u₀, v₀] (by rw [← evalX_eval]; exact hv₀')
    have hres_u0 : (evalX u₀ K).resultant (evalX u₀ H) (evalX u₀ K).natDegree (evalX u₀ H).natDegree = 0 := by
      rw [Polynomial.resultant_eq_zero_iff]
      refine ⟨Or.inl (fun h => by rw [h, Polynomial.natDegree_zero] at hdKu; omega), ?_⟩
      rintro ⟨a, b, hab⟩
      have := congrArg (Polynomial.eval v₀) hab
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hv₀', hv₀H,
        mul_zero, add_zero] at this
      exact zero_ne_one this
    apply hres0
    change Polynomial.evalRingHom u₀ res = 0
    unfold res
    rw [← Polynomial.resultant_map_map, map_toPolyY_evalX, map_toPolyY_evalX, ← hdKu, ← hdHu]
    exact hres_u0

lemma exists_point_only_on_H {C : Finset A} {H : A} (hHC : H ∈ C)
    (hirr : ∀ K ∈ C, Irreducible K)
    (hpair : ∀ K ∈ C, ∀ K' ∈ C, K ≠ K' → ¬ Associated K K') :
    ∃ w₀ : Plane, eval w₀ H = 0 ∧ ∀ H' ∈ C, H' ≠ H → eval w₀ H' ≠ 0 := by
  classical
  set G : A := ∏ H' ∈ C.erase H, H'
  have hndvd : ¬ H ∣ G := by
    intro hdvd
    have hprime : Prime H := UniqueFactorizationMonoid.irreducible_iff_prime.mp (hirr H hHC)
    have hdvd_mem : ∀ s : Finset A, H ∣ ∏ x ∈ s, x → ∃ x ∈ s, H ∣ x := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro h1; rw [Finset.prod_empty] at h1
        exact absurd (isUnit_of_dvd_one h1) (hirr H hHC).not_isUnit
      | insert a s ha ih =>
        intro h1; rw [Finset.prod_insert ha] at h1
        rcases hprime.dvd_or_dvd h1 with hHa | hHs
        · exact ⟨a, Finset.mem_insert_self a s, hHa⟩
        · obtain ⟨x, hx, hHx⟩ := ih hHs; exact ⟨x, Finset.mem_insert_of_mem hx, hHx⟩
    obtain ⟨H', hH'mem, hHH'⟩ := hdvd_mem (C.erase H) hdvd
    have hH'C : H' ∈ C := Finset.mem_of_mem_erase hH'mem
    have hne : H' ≠ H := Finset.ne_of_mem_erase hH'mem
    obtain ⟨r, hr⟩ := hHH'
    rcases (hirr H' hH'C).isUnit_or_isUnit hr with hu | hu
    · exact (hirr H hHC).not_isUnit hu
    · exact hpair H hHC H' hH'C hne.symm ⟨hu.unit, hr.symm⟩
  have hnot_sub : ¬ (∀ w : Plane, eval w H = 0 → eval w G = 0) := fun h =>
    hndvd (dvd_of_zero_subset (hirr H hHC) h)
  push Not at hnot_sub
  obtain ⟨w₀, hH0, hG0⟩ := hnot_sub
  refine ⟨w₀, hH0, fun H' hH'C hne hH'0 => hG0 ?_⟩
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hH'C⟩) hH'0

lemma surj_of_param_on_irred {H : A} (hH : Irreducible H)
    {f g : Polynomial ℂ} (hf : 0 < f.natDegree) (hg : 0 < g.natDegree)
    (hon : ∀ ξ : ℂ, eval ![f.eval ξ, g.eval ξ] H = 0) :
    ∀ w : Plane, eval w H = 0 ↔ ∃ ξ : ℂ, f.eval ξ = w 0 ∧ g.eval ξ = w 1 := by
  classical
  let fA : Polynomial A := f.map MvPolynomial.C - Polynomial.C (X 0)
  let gA : Polynomial A := g.map MvPolynomial.C - Polynomial.C (X 1)
  let Res : A := fA.resultant gA f.natDegree g.natDegree
  have hRes_ev : ∀ w : Plane, eval w Res = 0 ↔ ∃ ξ : ℂ, f.eval ξ = w 0 ∧ g.eval ξ = w 1 := by
    intro w
    have hmap : eval w Res =
        (f - Polynomial.C (w 0)).resultant (g - Polynomial.C (w 1)) f.natDegree g.natDegree := by
      unfold Res
      rw [← Polynomial.resultant_map_map]
      have hcompC : (eval w).comp MvPolynomial.C = RingHom.id ℂ := by ext c; simp
      congr 1
      · simp only [fA, Polynomial.map_sub, Polynomial.map_C, eval_X, Polynomial.map_map, hcompC,
          Polynomial.map_id]
      · simp only [gA, Polynomial.map_sub, Polynomial.map_C, eval_X, Polynomial.map_map, hcompC,
          Polynomial.map_id]
    have hdf : (f - Polynomial.C (w 0)).natDegree = f.natDegree := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_C]; exact hf)]
    have hdg : (g - Polynomial.C (w 1)).natDegree = g.natDegree := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_C]; exact hg)]
    have hfne : f - Polynomial.C (w 0) ≠ 0 := fun h => by
      rw [h, Polynomial.natDegree_zero] at hdf; omega
    rw [hmap, ← hdf, ← hdg, Polynomial.resultant_eq_zero_iff]
    constructor
    · rintro ⟨_, hncop⟩
      set d := EuclideanDomain.gcd (f - Polynomial.C (w 0)) (g - Polynomial.C (w 1))
      have hdnz : d ≠ 0 := fun h => hfne (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_left _ _))
      have hdd : d.natDegree ≠ 0 := by
        intro hd0
        apply hncop
        have hdC : d = Polynomial.C (d.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
        have hc0 : d.coeff 0 ≠ 0 := fun h => hdnz (by rw [hdC, h, map_zero])
        let p1 := f - Polynomial.C (w 0)
        let p2 := g - Polynomial.C (w 1)
        have hab := EuclideanDomain.gcd_eq_gcd_ab p1 p2
        refine ⟨Polynomial.C (d.coeff 0)⁻¹ * EuclideanDomain.gcdA p1 p2,
                Polynomial.C (d.coeff 0)⁻¹ * EuclideanDomain.gcdB p1 p2, ?_⟩
        have h1 : Polynomial.C (d.coeff 0)⁻¹ * d = 1 := by
          conv_lhs => arg 2; rw [hdC]
          rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
        calc Polynomial.C (d.coeff 0)⁻¹ * EuclideanDomain.gcdA p1 p2 * p1 +
              Polynomial.C (d.coeff 0)⁻¹ * EuclideanDomain.gcdB p1 p2 * p2
            = Polynomial.C (d.coeff 0)⁻¹ * (p1 * EuclideanDomain.gcdA p1 p2 +
                p2 * EuclideanDomain.gcdB p1 p2) := by ring
          _ = Polynomial.C (d.coeff 0)⁻¹ * d := by rw [← hab]
          _ = 1 := h1
      obtain ⟨ξ, hξ⟩ := IsAlgClosed.exists_root d (by
        rw [Polynomial.degree_eq_natDegree hdnz]; exact_mod_cast hdd)
      have h1 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_left _ _) hξ
      have h2 := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_right _ _) hξ
      simp only [Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at h1 h2
      exact ⟨ξ, h1, h2⟩
    · rintro ⟨ξ, h1, h2⟩
      refine ⟨Or.inl hfne, ?_⟩
      rintro ⟨a, b, hab⟩
      have := congrArg (Polynomial.eval ξ) hab
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
        Polynomial.eval_one, h1, h2, sub_self, mul_zero, add_zero] at this
      exact zero_ne_one this
  have hRes_ne : Res ≠ 0 := by
    intro h0
    have hf0 : f ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hf; omega
    have hfin : (f.roots.toFinset.image (fun ξ => g.eval ξ) : Set ℂ).Finite := Finset.finite_toSet _
    obtain ⟨v₀, hv₀⟩ := (Set.Infinite.sdiff Set.infinite_univ hfin).nonempty
    have hev0 : eval ![0, v₀] Res = 0 := by rw [h0, map_zero]
    obtain ⟨ξ, hξ1, hξ2⟩ := (hRes_ev ![0, v₀]).mp hev0
    have hmem : ξ ∈ f.roots := (Polynomial.mem_roots hf0).mpr (by simpa using hξ1)
    apply hv₀.2
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨ξ, Multiset.mem_toFinset.mpr hmem, by simpa using hξ2⟩)
  have hRes_nu : ¬ IsUnit Res := by
    intro hu
    have h0 : eval ![f.eval 0, g.eval 0] Res = 0 := (hRes_ev _).mpr ⟨0, rfl, rfl⟩
    exact (hu.map (eval ![f.eval 0, g.eval 0])).ne_zero h0
  set facs := UniqueFactorizationMonoid.factors Res
  have hfacs_prod : Associated facs.prod Res := UniqueFactorizationMonoid.factors_prod hRes_ne
  obtain ⟨u, hu⟩ := hfacs_prod
  have hfacs_ne : facs ≠ 0 := by
    intro hemp
    rw [hemp, Multiset.prod_zero, one_mul] at hu
    exact hRes_nu (hu ▸ u.isUnit)
  have hfacs_ass : ∀ K ∈ facs, Associated K H := by
    intro K hK
    have hKirr : Irreducible K := UniqueFactorizationMonoid.irreducible_of_factor K hK
    have hKdvd : K ∣ Res := by
      rw [← hu]
      exact (Multiset.dvd_prod hK).trans (dvd_mul_right _ _)
    have hsub : ∀ w : Plane, eval w K = 0 → eval w H = 0 := by
      intro w hwK
      have hwRes : eval w Res = 0 := by
        obtain ⟨r, hr⟩ := hKdvd
        rw [hr, map_mul, hwK, zero_mul]
      obtain ⟨ξ, hξ1, hξ2⟩ := (hRes_ev w).mp hwRes
      have hw_eq : ![f.eval ξ, g.eval ξ] = w := by
        funext i; fin_cases i
        · exact hξ1
        · exact hξ2
      rw [← hw_eq]
      exact hon ξ
    obtain ⟨r, hr⟩ := dvd_of_zero_subset hKirr hsub
    rcases hH.isUnit_or_isUnit hr with hKu | hru
    · exact absurd hKu hKirr.not_isUnit
    · exact ⟨hru.unit, hr.symm⟩
  intro w
  rw [← hRes_ev w, ← hu, map_mul]
  have huw : eval w (u : A) ≠ 0 := (u.isUnit.map (eval w)).ne_zero
  rw [mul_eq_zero, or_iff_left huw, map_multiset_prod, Multiset.prod_eq_zero_iff]
  constructor
  · intro hwH
    obtain ⟨K, hK⟩ := Multiset.exists_mem_of_ne_zero hfacs_ne
    refine Multiset.mem_map.mpr ⟨K, hK, ?_⟩
    obtain ⟨v, hv⟩ := hfacs_ass K hK
    have h1 := congrArg (eval w) hv
    rw [map_mul, hwH] at h1
    exact (mul_eq_zero.mp h1).resolve_right (v.isUnit.map (eval w)).ne_zero
  · intro hmem
    obtain ⟨K, hK, hwK⟩ := Multiset.mem_map.mp hmem
    obtain ⟨v, hv⟩ := hfacs_ass K hK
    rw [← hv, map_mul, hwK, zero_mul]

/-! ### Evaluation of bivariate polynomials over LaurentSeries ℂ and Puiseux branch lifting -/

noncomputable def evalL (x y : LaurentSeries ℂ) : A →+* LaurentSeries ℂ :=
  eval₂Hom HahnSeries.C ![x, y]

noncomputable def evalXL (x : LaurentSeries ℂ) : A →+* Polynomial (LaurentSeries ℂ) :=
  eval₂Hom (Polynomial.C.comp HahnSeries.C) ![Polynomial.C x, Polynomial.X]

lemma evalXL_eval (x y : LaurentSeries ℂ) (P : A) :
    (evalXL x P).eval y = evalL x y P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [evalXL, evalL]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, map_mul, hp]
    fin_cases i <;> simp [evalXL, evalL]

lemma map_toPolyY_evalXL (x : LaurentSeries ℂ) (P : A) :
    (toPolyY P).map (Polynomial.eval₂RingHom HahnSeries.C x) = evalXL x P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [toPolyY, evalXL]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.map_mul, map_mul, hp]
    fin_cases i <;> simp [toPolyY, evalXL]

lemma map_liftY_evalXL (φ : A →+* LaurentSeries ℂ) (hφC : ∀ c : ℂ, φ (C c) = HahnSeries.C c)
    (x : LaurentSeries ℂ) (P : A) :
    ((liftY P).map (Polynomial.mapRingHom φ)).map (Polynomial.evalRingHom x) = evalXL x P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [liftY, evalXL, hφC]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.map_mul, Polynomial.map_mul, map_mul, hp]
    fin_cases i <;> simp [liftY, evalXL]

lemma evalXL_sub_natDegree_eq {P : A} (hP : MonicBoth P) (x u : LaurentSeries ℂ) :
    (evalXL x P - Polynomial.C u).natDegree = P.totalDegree ∧
    (evalXL x P - Polynomial.C u).leadingCoeff = HahnSeries.C (P.coeff (Finsupp.single 1 P.totalDegree)) := by
  have hle : (evalXL x P - Polynomial.C u).natDegree ≤ P.totalDegree := by
    rw [← map_toPolyY_evalXL]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    exact Polynomial.natDegree_map_le.trans (toPolyY_natDegree_le P)
  have hcoeff : (evalXL x P - Polynomial.C u).coeff P.totalDegree =
      HahnSeries.C (P.coeff (Finsupp.single 1 P.totalDegree)) := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_C, if_neg (by have := hP.1; omega), sub_zero]
    rw [← map_toPolyY_evalXL, Polynomial.coeff_map, toPolyY_coeff_totalDegree]
    simp
  have hne : (evalXL x P - Polynomial.C u).coeff P.totalDegree ≠ 0 := by
    rw [hcoeff]
    intro h0
    have := congrArg (fun s : LaurentSeries ℂ => s.coeff 0) h0
    simp at this
    exact hP.2.2 this
  have hdeg : (evalXL x P - Polynomial.C u).natDegree = P.totalDegree :=
    le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hne)
  exact ⟨hdeg, by rw [Polynomial.leadingCoeff, hdeg, hcoeff]⟩

lemma evalL_map_hom (σ : LaurentSeries ℂ →+* LaurentSeries ℂ)
    (hσC : ∀ c : ℂ, σ (HahnSeries.C c) = HahnSeries.C c) (x y : LaurentSeries ℂ) (P : A) :
    σ (evalL x y P) = evalL (σ x) (σ y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [evalL, eval₂Hom_C, hσC]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    fin_cases i <;> simp [evalL]

lemma map_evalXL_hom (σ : LaurentSeries ℂ →+* LaurentSeries ℂ)
    (hσC : ∀ c : ℂ, σ (HahnSeries.C c) = HahnSeries.C c) (x : LaurentSeries ℂ) (P : A) :
    (evalXL x P).map σ = evalXL (σ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [evalXL, eval₂Hom_C, RingHom.comp_apply, Polynomial.map_C, hσC]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.map_mul, map_mul, hp]
    fin_cases i <;> simp [evalXL]

noncomputable def polyToL : Polynomial ℂ →+* LaurentSeries ℂ :=
  Polynomial.eval₂RingHom HahnSeries.C (HahnSeries.single 1 1)

lemma polyToL_coeff (p : Polynomial ℂ) (k : ℤ) :
    (polyToL p).coeff k = if 0 ≤ k then p.coeff k.toNat else 0 := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add, HahnSeries.coeff_add, ha, hb, Polynomial.coeff_add]
    split_ifs <;> simp
  | monomial n c =>
    have h1 : polyToL (Polynomial.monomial n c) = HahnSeries.single (n : ℤ) c := by
      rw [polyToL, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
        HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow,
        HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
    rw [h1, HahnSeries.coeff_single, Polynomial.coeff_monomial]
    by_cases hk : 0 ≤ k
    · rw [if_pos hk]
      by_cases hnk : (n : ℤ) = k
      · have htn : n = k.toNat := by omega
        rw [if_pos hnk.symm, ← htn, Finsupp.single_eq_same]
      · have htn : n ≠ k.toNat := by omega
        rw [if_neg (Ne.symm hnk), Finsupp.single_eq_of_ne htn.symm]
    · rw [if_neg hk]
      have hne : (n : ℤ) ≠ k := by omega
      rw [if_neg (Ne.symm hne)]

lemma polyToL_ne_zero {p : Polynomial ℂ} (hp : p ≠ 0) : polyToL p ≠ 0 := by
  intro h0
  apply hp
  ext n
  have := congrArg (fun s : LaurentSeries ℂ => s.coeff (n : ℤ)) h0
  rw [polyToL_coeff, if_pos (Nat.cast_nonneg n), Int.toNat_natCast, HahnSeries.coeff_zero] at this
  exact this

lemma polyToL_order_eq_zero {p : Polynomial ℂ} (hc0 : p.coeff 0 ≠ 0) : (polyToL p).order = 0 := by
  have hp : p ≠ 0 := fun h => hc0 (by rw [h, Polynomial.coeff_zero])
  apply le_antisymm
  · apply HahnSeries.order_le_of_coeff_ne_zero
    rw [polyToL_coeff, if_pos le_rfl]; exact hc0
  · rw [HahnSeries.le_order_iff_forall (polyToL_ne_zero hp)]
    intro k hk
    rw [polyToL_coeff, if_neg (not_le.mpr hk)]

lemma polyToL_order_pos {p : Polynomial ℂ} (hp : p ≠ 0) (hc0 : p.coeff 0 = 0) :
    0 < (polyToL p).order := by
  have hge : 1 ≤ (polyToL p).order := by
    rw [HahnSeries.le_order_iff_forall (polyToL_ne_zero hp)]
    intro k hk
    rw [polyToL_coeff]
    by_cases h0 : 0 ≤ k
    · have hk0 : k = 0 := by omega
      rw [if_pos h0, hk0]; exact hc0
    · rw [if_neg h0]
  omega

lemma exists_neg_order_root_of_splits {p : Polynomial (LaurentSeries ℂ)}
    (hmon : p.Monic) (hsp : p.Splits)
    (hneg : ∃ k : ℕ, p.coeff k ≠ 0 ∧ (p.coeff k).order < 0) :
    ∃ r ∈ p.roots, r ≠ 0 ∧ r.order < 0 := by
  obtain ⟨k, hkne, hkord⟩ := hneg
  by_contra hall
  push Not at hall
  have hnonneg : ∀ r ∈ p.roots, r = 0 ∨ 0 ≤ r.order := fun r hr => by
    by_cases hr0 : r = 0
    · exact Or.inl hr0
    · exact Or.inr (hall r hr hr0)
  have hind : ∀ s : Multiset (LaurentSeries ℂ), (∀ r ∈ s, r = 0 ∨ 0 ≤ r.order) →
      ∀ j : ℕ, ((s.map fun r => Polynomial.X - Polynomial.C r).prod).coeff j = 0 ∨
        0 ≤ (((s.map fun r => Polynomial.X - Polynomial.C r).prod).coeff j).order := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      intro _ j
      simp only [Multiset.map_zero, Multiset.prod_zero]
      cases j with
      | zero => right; simp [HahnSeries.order_one]
      | succ m => left; simp [Polynomial.coeff_one]
    | cons a s ih =>
      intro hs j
      have ha := hs a (Multiset.mem_cons_self a s)
      have hs' : ∀ r ∈ s, r = 0 ∨ 0 ≤ r.order := fun r hr => hs r (Multiset.mem_cons_of_mem hr)
      simp only [Multiset.map_cons, Multiset.prod_cons]
      set q := (s.map fun r => Polynomial.X - Polynomial.C r).prod
      have hmul : ((Polynomial.X - Polynomial.C a) * q).coeff j =
          (if j = 0 then 0 else q.coeff (j - 1)) - a * q.coeff j := by
        have heq : (Polynomial.X - Polynomial.C a) * q = Polynomial.X * q - Polynomial.C a * q := by ring
        rw [heq, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        cases j <;> simp
      rw [hmul]
      have h1 : (if j = 0 then (0 : LaurentSeries ℂ) else q.coeff (j - 1)) = 0 ∨
          0 ≤ (if j = 0 then (0 : LaurentSeries ℂ) else q.coeff (j - 1)).order := by
        split_ifs
        · exact Or.inl rfl
        · exact ih hs' (j - 1)
      have h2 : a * q.coeff j = 0 ∨ 0 ≤ (a * q.coeff j).order := by
        rcases ha with rfl | hao
        · exact Or.inl (zero_mul _)
        · rcases ih hs' j with hq0 | hqo
          · exact Or.inl (by rw [hq0, mul_zero])
          · by_cases ha0 : a = 0
            · exact Or.inl (by rw [ha0, zero_mul])
            · by_cases hqj0 : q.coeff j = 0
              · exact Or.inl (by rw [hqj0, mul_zero])
              · right; rw [HahnSeries.order_mul ha0 hqj0]; omega
      set u := if j = 0 then (0 : LaurentSeries ℂ) else q.coeff (j - 1)
      set v := a * q.coeff j
      by_cases huv : u - v = 0
      · exact Or.inl huv
      · right
        rcases h1 with hu0 | huo
        · rw [hu0, zero_sub] at huv ⊢
          rcases h2 with hv0 | hvo
          · exact absurd (by rw [hv0, neg_zero]) huv
          · rwa [HahnSeries.order_neg]
        · rcases h2 with hv0 | hvo
          · rw [hv0, sub_zero]; exact huo
          · rw [sub_eq_add_neg] at huv ⊢
            have hmin := HahnSeries.min_order_le_order_add huv
            rw [HahnSeries.order_neg] at hmin
            exact le_trans (le_min huo hvo) hmin
  have hpeq : p = (p.roots.map fun r => Polynomial.X - Polynomial.C r).prod := by
    have := hsp.eq_prod_roots
    rwa [hmon.leadingCoeff, map_one, one_mul] at this
  have hk := hind p.roots hnonneg k
  rw [← hpeq] at hk
  rcases hk with h0 | hnn
  · exact hkne h0
  · omega

lemma exists_puiseux_branch_at_w0 {P Q : A} (hP : MonicBoth P) (hQ : MonicBoth Q)
    (hJ : IsUnit (J P Q)) (w₀ : Plane) (hLC0 : eval w₀ (resPoly P Q).leadingCoeff = 0) :
    ∃ (α β : ℂ) (m : ℕ), α ≠ 0 ∧ β ≠ 0 ∧ 0 < m ∧
      ∃ x y : LaurentSeries ℂ, x ≠ 0 ∧ x.order < 0 ∧
        evalL x y P = HahnSeries.C (w₀ 0) + HahnSeries.C α * HahnSeries.single (m : ℤ) 1 ∧
        evalL x y Q = HahnSeries.C (w₀ 1) + HahnSeries.C β * HahnSeries.single (m : ℤ) 1 := by
  classical
  set R := resPoly P Q
  set N := R.natDegree
  set R₀ := R.leadingCoeff
  have hRne : R ≠ 0 := by
    intro h0
    have := resPoly_map_eval_ne_zero hP hQ hJ w₀
    rw [show resPoly P Q = 0 from h0, Polynomial.map_zero] at this
    exact this rfl
  have hR₀ne : R₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hRne
  have hprod_ne : (X 0 - C (w₀ 0)) * (X 1 - C (w₀ 1)) * R₀ ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) hR₀ne
    · intro h0
      have := congrArg (eval ![w₀ 0 + 1, 0]) h0
      simp at this
    · intro h0
      have := congrArg (eval ![0, w₀ 1 + 1]) h0
      simp at this
  have hw₁_ex : ∃ w₁ : Plane, eval w₁ ((X 0 - C (w₀ 0)) * (X 1 - C (w₀ 1)) * R₀) ≠ 0 := by
    by_contra h
    push Not at h
    exact hprod_ne (MvPolynomial.funext fun z => by simp [h z])
  obtain ⟨w₁, hw₁⟩ := hw₁_ex
  simp only [map_mul, map_sub, eval_X, eval_C] at hw₁
  set α := w₁ 0 - w₀ 0
  set β := w₁ 1 - w₀ 1
  have hα : α ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hw₁)
  have hβ : β ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hw₁)
  have hR₀w₁ : eval w₁ R₀ ≠ 0 := right_ne_zero_of_mul hw₁
  let linePoly : A →+* Polynomial ℂ :=
    eval₂Hom Polynomial.C ![Polynomial.C (w₀ 0) + Polynomial.C α * Polynomial.X,
                            Polynomial.C (w₀ 1) + Polynomial.C β * Polynomial.X]
  have hline_ev0 : ∀ S : A, (linePoly S).eval 0 = eval w₀ S := by
    intro S
    induction S using MvPolynomial.induction_on with
    | C a => simp [linePoly]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, Polynomial.eval_mul, map_mul, hp]
      fin_cases i <;> simp [linePoly]
  have hline_ev1 : ∀ S : A, (linePoly S).eval 1 = eval w₁ S := by
    intro S
    induction S using MvPolynomial.induction_on with
    | C a => simp [linePoly]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, Polynomial.eval_mul, map_mul, hp]
      fin_cases i <;> simp [linePoly, α, β]
  have hlineR₀_ne : linePoly R₀ ≠ 0 := fun h => hR₀w₁ (by rw [← hline_ev1, h, Polynomial.eval_zero])
  have hlineR₀_0 : (linePoly R₀).coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hline_ev0]; exact hLC0
  let φ : A →+* LaurentSeries ℂ := polyToL.comp linePoly
  have hφC : ∀ c : ℂ, φ (C c) = HahnSeries.C c := fun c => by simp [φ, linePoly, polyToL]
  have hφX0 : φ (X 0) = HahnSeries.C (w₀ 0) + HahnSeries.C α * HahnSeries.single 1 1 := by
    simp [φ, linePoly, polyToL]
  have hφX1 : φ (X 1) = HahnSeries.C (w₀ 1) + HahnSeries.C β * HahnSeries.single 1 1 := by
    simp [φ, linePoly, polyToL]
  have hφR₀_ne : φ R₀ ≠ 0 := polyToL_ne_zero hlineR₀_ne
  have hφR₀_pos : 0 < (φ R₀).order := polyToL_order_pos hlineR₀_ne hlineR₀_0
  set Φ := R.map φ
  have hΦ_deg : Φ.natDegree = N := by
    apply le_antisymm Polynomial.natDegree_map_le
    apply Polynomial.le_natDegree_of_ne_zero
    rw [Polynomial.coeff_map]; exact hφR₀_ne
  have hΦ_lc : Φ.leadingCoeff = φ R₀ := by
    rw [Polynomial.leadingCoeff, hΦ_deg, Polynomial.coeff_map]; rfl
  have hk₀_ex : ∃ k₀ : ℕ, eval w₀ (R.coeff k₀) ≠ 0 := by
    by_contra h
    push Not at h
    apply resPoly_map_eval_ne_zero hP hQ hJ w₀
    ext k; rw [Polynomial.coeff_map, Polynomial.coeff_zero]; exact h k
  obtain ⟨k₀, hk₀⟩ := hk₀_ex
  have hΦk₀_ne : Φ.coeff k₀ ≠ 0 := by
    rw [Polynomial.coeff_map]
    apply polyToL_ne_zero
    intro h0
    apply hk₀
    rw [← hline_ev0, h0, Polynomial.eval_zero]
  have hΦk₀_ord : (Φ.coeff k₀).order = 0 := by
    rw [Polynomial.coeff_map]
    apply polyToL_order_eq_zero
    rw [Polynomial.coeff_zero_eq_eval_zero, hline_ev0]; exact hk₀
  let Φ₁ := Polynomial.C (φ R₀)⁻¹ * Φ
  have hΦ₁_mon : Φ₁.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, Polynomial.natDegree_C_mul (inv_ne_zero hφR₀_ne),
      Polynomial.coeff_C_mul, ← Polynomial.leadingCoeff, hΦ_lc, inv_mul_cancel₀ hφR₀_ne]
  have hΦ₁k₀_ne : Φ₁.coeff k₀ ≠ 0 := by
    rw [Polynomial.coeff_C_mul]
    exact mul_ne_zero (inv_ne_zero hφR₀_ne) hΦk₀_ne
  have hΦ₁k₀_ord : (Φ₁.coeff k₀).order < 0 := by
    have hinv_ord : ((φ R₀)⁻¹).order = -(φ R₀).order := by
      have h1 := HahnSeries.order_mul (inv_ne_zero hφR₀_ne) hφR₀_ne
      rw [inv_mul_cancel₀ hφR₀_ne, HahnSeries.order_one] at h1
      omega
    rw [Polynomial.coeff_C_mul, HahnSeries.order_mul (inv_ne_zero hφR₀_ne) hΦk₀_ne,
      hinv_ord, hΦk₀_ord, add_zero]
    omega
  obtain ⟨m₁, hm₁, hsp₁⟩ := formal_puiseux_splits Φ₁ hΦ₁_mon
  set Φ₁' := Φ₁.map (expandL m₁ hm₁)
  have hΦ₁'_mon : Φ₁'.Monic := hΦ₁_mon.map _
  have hΦ₁'k₀_ne : Φ₁'.coeff k₀ ≠ 0 := by
    rw [Polynomial.coeff_map]
    exact fun h => hΦ₁k₀_ne (expandL_injective m₁ hm₁ (by simpa using h))
  have hΦ₁'k₀_ord : (Φ₁'.coeff k₀).order < 0 := by
    rw [Polynomial.coeff_map, expandL_order m₁ hm₁ hΦ₁k₀_ne]
    nlinarith
  obtain ⟨x₀, hx₀_mem, hx₀_ne, hx₀_ord⟩ :=
    exists_neg_order_root_of_splits hΦ₁'_mon hsp₁ ⟨k₀, hΦ₁'k₀_ne, hΦ₁'k₀_ord⟩
  have hx₀_root1 : Φ₁'.eval x₀ = 0 := (Polynomial.mem_roots hΦ₁'_mon.ne_zero).mp hx₀_mem
  have hx₀_root : (Φ.map (expandL m₁ hm₁)).eval x₀ = 0 := by
    have hmul : Φ₁' = Polynomial.C (expandL m₁ hm₁ (φ R₀)⁻¹) * Φ.map (expandL m₁ hm₁) := by
      simp [Φ₁', Φ₁]
    rw [hmul, Polynomial.eval_mul, Polynomial.eval_C] at hx₀_root1
    have hne_c : expandL m₁ hm₁ (φ R₀)⁻¹ ≠ 0 :=
      fun h => inv_ne_zero hφR₀_ne (expandL_injective m₁ hm₁ (by simpa using h))
    exact (mul_eq_zero.mp hx₀_root1).resolve_left hne_c
  let ψ : A →+* LaurentSeries ℂ := (expandL m₁ hm₁).comp φ
  have hψC : ∀ c : ℂ, ψ (C c) = HahnSeries.C c := fun c => by
    change expandL m₁ hm₁ (φ (C c)) = HahnSeries.C c
    rw [hφC, expandL_C]
  have hψX0 : ψ (X 0) = HahnSeries.C (w₀ 0) + HahnSeries.C α * HahnSeries.single (m₁ : ℤ) 1 := by
    change expandL m₁ hm₁ (φ (X 0)) = _
    rw [hφX0, map_add, map_mul, expandL_C, expandL_C, expandL_single, mul_one]
  have hψX1 : ψ (X 1) = HahnSeries.C (w₀ 1) + HahnSeries.C β * HahnSeries.single (m₁ : ℤ) 1 := by
    change expandL m₁ hm₁ (φ (X 1)) = _
    rw [hφX1, map_add, map_mul, expandL_C, expandL_C, expandL_single, mul_one]
  have hres0 : (evalXL x₀ P - Polynomial.C (ψ (X 0))).resultant
      (evalXL x₀ Q - Polynomial.C (ψ (X 1))) P.totalDegree Q.totalDegree = 0 := by
    have h1 : ((Polynomial.evalRingHom x₀).comp (Polynomial.mapRingHom ψ)) R = 0 := by
      change (R.map ψ).eval x₀ = 0
      simpa [Φ, ψ, Polynomial.map_map] using hx₀_root
    unfold R resPoly at h1
    rw [← Polynomial.resultant_map_map] at h1
    have hmap_lift : ∀ S : A,
        (liftY S).map ((Polynomial.evalRingHom x₀).comp (Polynomial.mapRingHom ψ)) = evalXL x₀ S := by
      intro S
      rw [← Polynomial.map_map, map_liftY_evalXL ψ hψC x₀]
    rw [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_C,
      hmap_lift P, hmap_lift Q] at h1
    have hX0 : ((Polynomial.evalRingHom x₀).comp (Polynomial.mapRingHom ψ)) (Polynomial.C (X 0)) = ψ (X 0) := by
      simp
    have hX1 : ((Polynomial.evalRingHom x₀).comp (Polynomial.mapRingHom ψ)) (Polynomial.C (X 1)) = ψ (X 1) := by
      simp
    rwa [hX0, hX1] at h1
  set pX := evalXL x₀ P - Polynomial.C (ψ (X 0))
  set qX := evalXL x₀ Q - Polynomial.C (ψ (X 1))
  have hdpX : pX.natDegree = P.totalDegree := (evalXL_sub_natDegree_eq hP x₀ _).1
  have hdqX : qX.natDegree = Q.totalDegree := (evalXL_sub_natDegree_eq hQ x₀ _).1
  have hpX_ne : pX ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hdpX; linarith [hP.1]
  rw [← hdpX, ← hdqX, Polynomial.resultant_eq_zero_iff] at hres0
  set g := EuclideanDomain.gcd pX qX
  have hg_ne : g ≠ 0 := fun h => hpX_ne (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_left pX qX))
  have hg_pos : 0 < g.natDegree := by
    by_contra h0
    have hd0 : g.natDegree = 0 := by omega
    apply hres0.2
    have hgC : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
    have hc0 : g.coeff 0 ≠ 0 := fun h => hg_ne (by rw [hgC, h, map_zero])
    have hab := EuclideanDomain.gcd_eq_gcd_ab pX qX
    refine ⟨Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdA pX qX,
            Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdB pX qX, ?_⟩
    have h1 : Polynomial.C (g.coeff 0)⁻¹ * g = 1 := by
      conv_lhs => arg 2; rw [hgC]
      rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
    calc Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdA pX qX * pX +
          Polynomial.C (g.coeff 0)⁻¹ * EuclideanDomain.gcdB pX qX * qX
        = Polynomial.C (g.coeff 0)⁻¹ * (pX * EuclideanDomain.gcdA pX qX +
            qX * EuclideanDomain.gcdB pX qX) := by ring
      _ = Polynomial.C (g.coeff 0)⁻¹ * g := by rw [← hab]
      _ = 1 := h1
  let g₁ := Polynomial.C g.leadingCoeff⁻¹ * g
  have hglc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
  have hg₁_mon : g₁.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, Polynomial.natDegree_C_mul (inv_ne_zero hglc),
      Polynomial.coeff_C_mul, ← Polynomial.leadingCoeff, inv_mul_cancel₀ hglc]
  have hg₁_deg : g₁.natDegree = g.natDegree := Polynomial.natDegree_C_mul (inv_ne_zero hglc)
  obtain ⟨m₂, hm₂, hsp₂⟩ := formal_puiseux_splits g₁ hg₁_mon
  have hcard : (g₁.map (expandL m₂ hm₂)).roots.card = g.natDegree := by
    rw [← hsp₂.natDegree_eq_card_roots, Polynomial.natDegree_map_eq_of_injective (expandL_injective m₂ hm₂),
      hg₁_deg]
  have hrne : (g₁.map (expandL m₂ hm₂)).roots ≠ 0 := fun h => by
    rw [h, Multiset.card_zero] at hcard; omega
  obtain ⟨y, hy_mem⟩ := Multiset.exists_mem_of_ne_zero hrne
  have hy_g₁ : (g₁.map (expandL m₂ hm₂)).eval y = 0 :=
    (Polynomial.mem_roots (hg₁_mon.map _).ne_zero).mp hy_mem
  have hy_g : (g.map (expandL m₂ hm₂)).eval y = 0 := by
    have hmul : g₁.map (expandL m₂ hm₂) = Polynomial.C (expandL m₂ hm₂ g.leadingCoeff⁻¹) * g.map (expandL m₂ hm₂) := by
      simp [g₁]
    rw [hmul, Polynomial.eval_mul, Polynomial.eval_C] at hy_g₁
    have hne_c : expandL m₂ hm₂ g.leadingCoeff⁻¹ ≠ 0 :=
      fun h => inv_ne_zero hglc (expandL_injective m₂ hm₂ (by simpa using h))
    exact (mul_eq_zero.mp hy_g₁).resolve_left hne_c
  have hy_pX : (pX.map (expandL m₂ hm₂)).eval y = 0 :=
    Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero
      (Polynomial.map_dvd (expandL m₂ hm₂) (EuclideanDomain.gcd_dvd_left pX qX)) hy_g
  have hy_qX : (qX.map (expandL m₂ hm₂)).eval y = 0 :=
    Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero
      (Polynomial.map_dvd (expandL m₂ hm₂) (EuclideanDomain.gcd_dvd_right pX qX)) hy_g
  set x := expandL m₂ hm₂ x₀
  refine ⟨α, β, m₂ * m₁, hα, hβ, Nat.mul_pos hm₂ hm₁, x, y, ?_, ?_, ?_, ?_⟩
  · exact fun h => hx₀_ne (expandL_injective m₂ hm₂ (by simpa [x] using h))
  · rw [expandL_order m₂ hm₂ hx₀_ne]; nlinarith
  · simp only [pX, Polynomial.map_sub, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_C,
      map_evalXL_hom (expandL m₂ hm₂) (expandL_C m₂ hm₂), evalXL_eval, sub_eq_zero] at hy_pX
    rw [hy_pX, hψX0, map_add, map_mul, expandL_C, expandL_C, expandL_single]
    push_cast; rfl
  · simp only [qX, Polynomial.map_sub, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_C,
      map_evalXL_hom (expandL m₂ hm₂) (expandL_C m₂ hm₂), evalXL_eval, sub_eq_zero] at hy_qX
    rw [hy_qX, hψX1, map_add, map_mul, expandL_C, expandL_C, expandL_single]
    push_cast; rfl

/-! ### Hahn series product leading-term lemma and Wronskian over LaurentPolynomial (Polynomial ℂ) -/

lemma hahn_order_pow {x : LaurentSeries ℂ} (hx : x ≠ 0) (n : ℕ) :
    (x ^ n).order = (n : ℤ) * x.order := by
  induction n with
  | zero => simp [HahnSeries.order_one]
  | succ m ih =>
    rw [pow_succ, HahnSeries.order_mul (pow_ne_zero m hx) hx, ih]
    push_cast; ring

lemma hahn_prod_vanish_and_coeff {R : Type*} [CommRing R] {ι : Type*}
    (s : Multiset ι) (f : ι → HahnSeries ℤ R) (k : ι → ℤ)
    (hvan : ∀ x ∈ s, ∀ n < k x, (f x).coeff n = 0) :
    (∀ n < (s.map k).sum, (s.map f).prod.coeff n = 0) ∧
    (s.map f).prod.coeff (s.map k).sum = (s.map fun x => (f x).coeff (k x)).prod := by
  classical
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.sum_zero, Multiset.prod_zero]
    refine ⟨fun n hn => ?_, by simp⟩
    rw [HahnSeries.coeff_one, if_neg (ne_of_lt hn)]
  | cons a s ih =>
    have ha := hvan a (Multiset.mem_cons_self a s)
    have hs := ih (fun x hx => hvan x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons]
    set q := (s.map f).prod
    set K := (s.map k).sum
    constructor
    · intro n hn
      rw [HahnSeries.coeff_mul]
      apply Finset.sum_eq_zero
      rintro ⟨i, j⟩ hij
      have hadd : i + j = n := (Finset.mem_antidiagonal.mp hij).2.2
      by_cases hi : i < k a
      · rw [ha i hi, zero_mul]
      · have hj : j < K := by omega
        rw [hs.1 j hj, mul_zero]
    · rw [HahnSeries.coeff_mul, ← hs.2]
      by_cases hmem : (k a, K) ∈ Finset.antidiagonal (f a).isPWO_support q.isPWO_support (k a + K)
      · rw [Finset.sum_eq_single (k a, K)]
        · rintro ⟨i, j⟩ hij hne
          have hadd : i + j = k a + K := (Finset.mem_antidiagonal.mp hij).2.2
          by_cases hi : i < k a
          · rw [ha i hi, zero_mul]
          · by_cases hj : j < K
            · rw [hs.1 j hj, mul_zero]
            · exfalso; apply hne; ext <;> dsimp <;> omega
        · intro hnot; exact absurd hmem hnot
      · have hzero : (f a).coeff (k a) * q.coeff K = 0 := by
          by_contra hne
          apply hmem
          rw [Finset.mem_antidiagonal]
          exact ⟨Function.mem_support.mpr (left_ne_zero_of_mul hne),
                 Function.mem_support.mpr (right_ne_zero_of_mul hne), rfl⟩
        rw [hzero]
        apply Finset.sum_eq_zero
        rintro ⟨i, j⟩ hij
        have hne : (i, j) ≠ (k a, K) := fun heq => hmem (heq ▸ hij)
        have hadd : i + j = k a + K := (Finset.mem_antidiagonal.mp hij).2.2
        by_cases hi : i < k a
        · rw [ha i hi, zero_mul]
        · by_cases hj : j < K
          · rw [hs.1 j hj, mul_zero]
          · exfalso; apply hne; ext <;> dsimp <;> omega

lemma multiplicity_ratio_of_wronskian {p q : Polynomial ℂ} (hp : p ≠ 0) (hq : q ≠ 0)
    {a b : ℕ}
    (hwr : Polynomial.C (a : ℂ) * p * Polynomial.derivative q =
           Polynomial.C (b : ℂ) * Polynomial.derivative p * q)
    (c : ℂ) : a * q.rootMultiplicity c = b * p.rootMultiplicity c := by
  set k := p.rootMultiplicity c
  set l := q.rootMultiplicity c
  obtain ⟨p₁, hp₁_eq, hp₁_ndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp c
  obtain ⟨q₁, hq₁_eq, hq₁_ndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq c
  have hp₁_ev : p₁.eval c ≠ 0 := fun h => hp₁_ndvd (Polynomial.dvd_iff_isRoot.mpr h)
  have hq₁_ev : q₁.eval c ≠ 0 := fun h => hq₁_ndvd (Polynomial.dvd_iff_isRoot.mpr h)
  have hderiv_mul : ∀ (m : ℕ) (r : Polynomial ℂ),
      (Polynomial.X - Polynomial.C c) * Polynomial.derivative ((Polynomial.X - Polynomial.C c) ^ m * r) =
      (Polynomial.X - Polynomial.C c) ^ m *
        (Polynomial.C (m : ℂ) * r + (Polynomial.X - Polynomial.C c) * Polynomial.derivative r) := by
    intro m r
    cases m with
    | zero => simp
    | succ m =>
      rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
      simp only [Nat.add_sub_cancel]
      rw [pow_succ]
      ring
  have hmul := congrArg ((Polynomial.X - Polynomial.C c) * ·) hwr
  have hlhs : (Polynomial.X - Polynomial.C c) * (Polynomial.C (a : ℂ) * p * Polynomial.derivative q) =
      (Polynomial.X - Polynomial.C c) ^ (k + l) *
        (Polynomial.C (a : ℂ) * p₁ *
          (Polynomial.C (l : ℂ) * q₁ + (Polynomial.X - Polynomial.C c) * Polynomial.derivative q₁)) := by
    have hq' := hderiv_mul l q₁
    rw [← hq₁_eq] at hq'
    calc (Polynomial.X - Polynomial.C c) * (Polynomial.C (a : ℂ) * p * Polynomial.derivative q)
        = Polynomial.C (a : ℂ) * p * ((Polynomial.X - Polynomial.C c) * Polynomial.derivative q) := by ring
      _ = Polynomial.C (a : ℂ) * ((Polynomial.X - Polynomial.C c) ^ k * p₁) *
            ((Polynomial.X - Polynomial.C c) ^ l *
              (Polynomial.C (l : ℂ) * q₁ + (Polynomial.X - Polynomial.C c) * Polynomial.derivative q₁)) := by
            rw [hq', ← hp₁_eq]
      _ = (Polynomial.X - Polynomial.C c) ^ (k + l) *
            (Polynomial.C (a : ℂ) * p₁ *
              (Polynomial.C (l : ℂ) * q₁ + (Polynomial.X - Polynomial.C c) * Polynomial.derivative q₁)) := by
            rw [pow_add]; ring
  have hrhs : (Polynomial.X - Polynomial.C c) * (Polynomial.C (b : ℂ) * Polynomial.derivative p * q) =
      (Polynomial.X - Polynomial.C c) ^ (k + l) *
        (Polynomial.C (b : ℂ) *
          (Polynomial.C (k : ℂ) * p₁ + (Polynomial.X - Polynomial.C c) * Polynomial.derivative p₁) * q₁) := by
    have hp' := hderiv_mul k p₁
    rw [← hp₁_eq] at hp'
    calc (Polynomial.X - Polynomial.C c) * (Polynomial.C (b : ℂ) * Polynomial.derivative p * q)
        = Polynomial.C (b : ℂ) * ((Polynomial.X - Polynomial.C c) * Polynomial.derivative p) * q := by ring
      _ = Polynomial.C (b : ℂ) * ((Polynomial.X - Polynomial.C c) ^ k *
            (Polynomial.C (k : ℂ) * p₁ + (Polynomial.X - Polynomial.C c) * Polynomial.derivative p₁)) *
            ((Polynomial.X - Polynomial.C c) ^ l * q₁) := by
            rw [hp', ← hq₁_eq]
      _ = (Polynomial.X - Polynomial.C c) ^ (k + l) *
            (Polynomial.C (b : ℂ) *
              (Polynomial.C (k : ℂ) * p₁ + (Polynomial.X - Polynomial.C c) * Polynomial.derivative p₁) * q₁) := by
            rw [pow_add]; ring
  rw [hlhs, hrhs] at hmul
  have hpow_ne : (Polynomial.X - Polynomial.C c) ^ (k + l) ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero c)
  have hcancel := mul_left_cancel₀ hpow_ne hmul
  have hev := congrArg (Polynomial.eval c) hcancel
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X, sub_self, zero_mul, add_zero] at hev
  have hceq : ((a * l : ℕ) : ℂ) * (p₁.eval c * q₁.eval c) =
      ((b * k : ℕ) : ℂ) * (p₁.eval c * q₁.eval c) := by
    push_cast; linear_combination hev
  have hnat : ((a * l : ℕ) : ℂ) = ((b * k : ℕ) : ℂ) :=
    mul_right_cancel₀ (mul_ne_zero hp₁_ev hq₁_ev) hceq
  exact_mod_cast hnat

abbrev LP := LaurentPolynomial (Polynomial ℂ)

lemma lp_coeff_C_mul_T (p : Polynomial ℂ) (k : ℤ) :
    (LaurentPolynomial.C p * LaurentPolynomial.T k).coeff = Finsupp.single k p := by
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  rfl

noncomputable def evalLP (x y : LP) : A →+* LP :=
  eval₂Hom (LaurentPolynomial.C.comp Polynomial.C) ![x, y]

noncomputable def derivT (f : LP) : LP :=
  f.coeff.sum fun k p => LaurentPolynomial.C ((k : Polynomial ℂ) * p) * LaurentPolynomial.T (k - 1)

noncomputable def derivXi (f : LP) : LP :=
  f.coeff.sum fun k p => LaurentPolynomial.C (Polynomial.derivative p) * LaurentPolynomial.T k

lemma derivT_add (f g : LP) : derivT (f + g) = derivT f + derivT g := by
  unfold derivT
  have hcoeff : (f + g).coeff = f.coeff + g.coeff := rfl
  rw [hcoeff]
  exact Finsupp.sum_add_index' (by simp) (fun k p q => by simp [mul_add, add_mul])

lemma derivT_single (k : ℤ) (p : Polynomial ℂ) :
    derivT (LaurentPolynomial.C p * LaurentPolynomial.T k) =
      LaurentPolynomial.C ((k : Polynomial ℂ) * p) * LaurentPolynomial.T (k - 1) := by
  rw [derivT, lp_coeff_C_mul_T, Finsupp.sum_single_index (by simp)]

lemma derivT_mul (f g : LP) : derivT (f * g) = derivT f * g + f * derivT g := by
  induction f using LaurentPolynomial.induction_on' with
  | add a b ha hb =>
    rw [add_mul, derivT_add, ha, hb, derivT_add]; ring
  | C_mul_T k p =>
    induction g using LaurentPolynomial.induction_on' with
    | add c d hc hd =>
      rw [mul_add, derivT_add, hc, hd, derivT_add]; ring
    | C_mul_T l q =>
      have hmul : (LaurentPolynomial.C p * LaurentPolynomial.T k) *
          (LaurentPolynomial.C q * LaurentPolynomial.T l) =
          LaurentPolynomial.C (p * q) * LaurentPolynomial.T (k + l) := by
        rw [mul_assoc, ← mul_assoc (LaurentPolynomial.T k), LaurentPolynomial.T_mul,
          mul_assoc, ← LaurentPolynomial.T_add, ← mul_assoc, ← map_mul]
      rw [hmul, derivT_single, derivT_single, derivT_single]
      have h1 : LaurentPolynomial.C ((k : Polynomial ℂ) * p) * LaurentPolynomial.T (k - 1) *
          (LaurentPolynomial.C q * LaurentPolynomial.T l) =
          LaurentPolynomial.C ((k : Polynomial ℂ) * p * q) * LaurentPolynomial.T (k + l - 1) := by
        rw [mul_assoc, ← mul_assoc (LaurentPolynomial.T (k - 1)), LaurentPolynomial.T_mul,
          mul_assoc, ← LaurentPolynomial.T_add, ← mul_assoc, ← map_mul]
        congr 2; omega
      have h2 : LaurentPolynomial.C p * LaurentPolynomial.T k *
          (LaurentPolynomial.C ((l : Polynomial ℂ) * q) * LaurentPolynomial.T (l - 1)) =
          LaurentPolynomial.C ((l : Polynomial ℂ) * p * q) * LaurentPolynomial.T (k + l - 1) := by
        rw [mul_assoc, ← mul_assoc (LaurentPolynomial.T k), LaurentPolynomial.T_mul,
          mul_assoc, ← LaurentPolynomial.T_add, ← mul_assoc, ← map_mul]
        congr 2
        · ring
        · omega
      rw [h1, h2, ← add_mul, ← map_add]
      congr 2
      push_cast; ring

lemma derivXi_add (f g : LP) : derivXi (f + g) = derivXi f + derivXi g := by
  unfold derivXi
  have hcoeff : (f + g).coeff = f.coeff + g.coeff := rfl
  rw [hcoeff]
  exact Finsupp.sum_add_index' (by simp) (fun k p q => by simp [map_add, add_mul])

lemma derivXi_single (k : ℤ) (p : Polynomial ℂ) :
    derivXi (LaurentPolynomial.C p * LaurentPolynomial.T k) =
      LaurentPolynomial.C (Polynomial.derivative p) * LaurentPolynomial.T k := by
  rw [derivXi, lp_coeff_C_mul_T, Finsupp.sum_single_index (by simp)]

lemma derivXi_mul (f g : LP) : derivXi (f * g) = derivXi f * g + f * derivXi g := by
  induction f using LaurentPolynomial.induction_on' with
  | add a b ha hb =>
    rw [add_mul, derivXi_add, ha, hb, derivXi_add]; ring
  | C_mul_T k p =>
    induction g using LaurentPolynomial.induction_on' with
    | add c d hc hd =>
      rw [mul_add, derivXi_add, hc, hd, derivXi_add]; ring
    | C_mul_T l q =>
      have hmul : (LaurentPolynomial.C p * LaurentPolynomial.T k) *
          (LaurentPolynomial.C q * LaurentPolynomial.T l) =
          LaurentPolynomial.C (p * q) * LaurentPolynomial.T (k + l) := by
        rw [mul_assoc, ← mul_assoc (LaurentPolynomial.T k), LaurentPolynomial.T_mul,
          mul_assoc, ← LaurentPolynomial.T_add, ← mul_assoc, ← map_mul]
      rw [hmul, derivXi_single, derivXi_single, derivXi_single, Polynomial.derivative_mul]
      have h1 : LaurentPolynomial.C (Polynomial.derivative p) * LaurentPolynomial.T k *
          (LaurentPolynomial.C q * LaurentPolynomial.T l) =
          LaurentPolynomial.C (Polynomial.derivative p * q) * LaurentPolynomial.T (k + l) := by
        rw [mul_assoc, ← mul_assoc (LaurentPolynomial.T k), LaurentPolynomial.T_mul,
          mul_assoc, ← LaurentPolynomial.T_add, ← mul_assoc, ← map_mul]
      have h2 : LaurentPolynomial.C p * LaurentPolynomial.T k *
          (LaurentPolynomial.C (Polynomial.derivative q) * LaurentPolynomial.T l) =
          LaurentPolynomial.C (p * Polynomial.derivative q) * LaurentPolynomial.T (k + l) := by
        rw [mul_assoc, ← mul_assoc (LaurentPolynomial.T k), LaurentPolynomial.T_mul,
          mul_assoc, ← LaurentPolynomial.T_add, ← mul_assoc, ← map_mul]
      rw [h1, h2, ← add_mul, ← map_add]

lemma derivT_evalLP (x y : LP) (P : A) :
    derivT (evalLP x y P) = evalLP x y (pderiv 0 P) * derivT x + evalLP x y (pderiv 1 P) * derivT y := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h1 : evalLP x y (C a) = LaurentPolynomial.C (Polynomial.C a) * LaurentPolynomial.T 0 := by
      simp [evalLP]
    rw [h1, derivT_single]; simp
  | add p q hp hq =>
    simp only [map_add, derivT_add, hp, hq]; ring
  | mul_X p i hp =>
    simp only [map_mul, derivT_mul, pderiv_mul, pderiv_X, Pi.single_apply, hp]
    fin_cases i <;> simp [evalLP] <;> ring

lemma derivXi_evalLP (x y : LP) (P : A) :
    derivXi (evalLP x y P) = evalLP x y (pderiv 0 P) * derivXi x + evalLP x y (pderiv 1 P) * derivXi y := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h1 : evalLP x y (C a) = LaurentPolynomial.C (Polynomial.C a) * LaurentPolynomial.T 0 := by
      simp [evalLP]
    rw [h1, derivXi_single]; simp
  | add p q hp hq =>
    simp only [map_add, derivXi_add, hp, hq]; ring
  | mul_X p i hp =>
    simp only [map_mul, derivXi_mul, pderiv_mul, pderiv_X, Pi.single_apply, hp]
    fin_cases i <;> simp [evalLP] <;> ring

lemma wronskian_evalLP (x y : LP) (P Q : A) :
    derivT (evalLP x y P) * derivXi (evalLP x y Q) -
    derivXi (evalLP x y P) * derivT (evalLP x y Q) =
    evalLP x y (J P Q) * (derivT x * derivXi y - derivXi x * derivT y) := by
  rw [derivT_evalLP, derivT_evalLP, derivXi_evalLP, derivXi_evalLP]
  simp only [J, map_sub, map_mul]
  ring

/-! ### Bridges between LP, HahnSeries ℤ (Polynomial ℂ), LaurentSeries ℂ, and evaluation at t_n → 0 -/

lemma lp_coeff_derivT (f : LP) (k : ℤ) :
    (derivT f).coeff k = ((k + 1 : ℤ) : Polynomial ℂ) * f.coeff (k + 1) := by
  induction f using LaurentPolynomial.induction_on' with
  | add a b ha hb =>
    rw [derivT_add]
    change (derivT a).coeff k + (derivT b).coeff k = _ * (a.coeff (k + 1) + b.coeff (k + 1))
    rw [ha, hb, mul_add]
  | C_mul_T m p =>
    rw [derivT_single, lp_coeff_C_mul_T, lp_coeff_C_mul_T, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : m = k + 1
    · have h' : m - 1 = k := by omega
      rw [if_pos h', if_pos h, h]
    · have h' : m - 1 ≠ k := by omega
      rw [if_neg h', if_neg h, mul_zero]

lemma lp_coeff_derivXi (f : LP) (k : ℤ) :
    (derivXi f).coeff k = Polynomial.derivative (f.coeff k) := by
  induction f using LaurentPolynomial.induction_on' with
  | add a b ha hb =>
    rw [derivXi_add]
    change (derivXi a).coeff k + (derivXi b).coeff k = Polynomial.derivative (a.coeff k + b.coeff k)
    rw [map_add, ha, hb]
  | C_mul_T m p =>
    rw [derivXi_single, lp_coeff_C_mul_T, lp_coeff_C_mul_T, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp

noncomputable def lpToHahn : LP →+* HahnSeries ℤ (Polynomial ℂ) where
  toFun f := f.coeff.sum fun k p => HahnSeries.single k p
  map_zero' := Finsupp.sum_zero_index
  map_one' := by
    have h1 : (1 : LP).coeff = Finsupp.single (0 : ℤ) (1 : Polynomial ℂ) := rfl
    rw [h1, Finsupp.sum_single_index (by simp), HahnSeries.single_zero_one]
  map_add' f g := Finsupp.sum_add_index' (by simp) (fun k p q => by simp)
  map_mul' f g := by
    induction f using LaurentPolynomial.induction_on' with
    | add a b ha hb =>
      rw [add_mul]
      change (a * g + b * g).coeff.sum _ = (a.coeff + b.coeff).sum _ * g.coeff.sum _
      rw [show (a * g + b * g).coeff = (a * g).coeff + (b * g).coeff from rfl,
        Finsupp.sum_add_index' (by simp) (fun k p q => by simp),
        Finsupp.sum_add_index' (by simp) (fun k p q => by simp), ha, hb, add_mul]
    | C_mul_T m p =>
      induction g using LaurentPolynomial.induction_on' with
      | add c d hc hd =>
        rw [mul_add]
        have hadd : ((LaurentPolynomial.C p * LaurentPolynomial.T m) * c +
            (LaurentPolynomial.C p * LaurentPolynomial.T m) * d).coeff =
            ((LaurentPolynomial.C p * LaurentPolynomial.T m) * c).coeff +
            ((LaurentPolynomial.C p * LaurentPolynomial.T m) * d).coeff := rfl
        change ((LaurentPolynomial.C p * LaurentPolynomial.T m) * c +
            (LaurentPolynomial.C p * LaurentPolynomial.T m) * d).coeff.sum _ =
            _ * (c.coeff + d.coeff).sum _
        rw [hadd,
          Finsupp.sum_add_index' (by simp) (fun k q r => by simp),
          Finsupp.sum_add_index' (by simp) (fun k q r => by simp), hc, hd, mul_add]
      | C_mul_T n q =>
        have hmul : (LaurentPolynomial.C p * LaurentPolynomial.T m) *
            (LaurentPolynomial.C q * LaurentPolynomial.T n) =
            LaurentPolynomial.C (p * q) * LaurentPolynomial.T (m + n) := by
          rw [mul_assoc, ← mul_assoc (LaurentPolynomial.T m), LaurentPolynomial.T_mul,
            mul_assoc, ← LaurentPolynomial.T_add, ← mul_assoc, ← map_mul]
        rw [hmul, lp_coeff_C_mul_T, lp_coeff_C_mul_T, lp_coeff_C_mul_T,
          Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
          Finsupp.sum_single_index (by simp), HahnSeries.single_mul_single]

lemma lpToHahn_coeff (f : LP) (k : ℤ) : (lpToHahn f).coeff k = f.coeff k := by
  change (f.coeff.sum fun j p => HahnSeries.single j p).coeff k = f.coeff k
  rw [Finsupp.sum, HahnSeries.coeff_sum]
  by_cases hk : k ∈ f.coeff.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; rw [HahnSeries.coeff_single, if_neg hjk.symm]
    · intro hnot; exact absurd hk hnot
  · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hk]
    intro j hj
    have hjk : j ≠ k := fun h => hk (h ▸ hj)
    rw [HahnSeries.coeff_single, if_neg hjk.symm]

lemma lpToHahn_C_mul_T (p : Polynomial ℂ) (k : ℤ) :
    lpToHahn (LaurentPolynomial.C p * LaurentPolynomial.T k) = HahnSeries.single k p := by
  apply HahnSeries.ext; funext n
  rw [lpToHahn_coeff, lp_coeff_C_mul_T, Finsupp.single_apply, HahnSeries.coeff_single]
  by_cases h : k = n <;> simp [h, eq_comm]

noncomputable def hahnMapC : LaurentSeries ℂ →+* HahnSeries ℤ (Polynomial ℂ) where
  toFun f :=
    { coeff := fun k => Polynomial.C (f.coeff k)
      isPWO_support' := f.isPWO_support.mono (fun k hk => by
        simp only [Function.mem_support, ne_eq] at hk ⊢
        intro h0; exact hk (by rw [h0, map_zero])) }
  map_zero' := by apply HahnSeries.ext; funext k; simp
  map_one' := by
    apply HahnSeries.ext; funext k
    change Polynomial.C ((1 : LaurentSeries ℂ).coeff k) = (1 : HahnSeries ℤ (Polynomial ℂ)).coeff k
    rw [HahnSeries.coeff_one, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_add' f g := by
    apply HahnSeries.ext; funext k
    exact map_add Polynomial.C (f.coeff k) (g.coeff k)
  map_mul' f g := by
    apply HahnSeries.ext; funext k
    change Polynomial.C ((f * g).coeff k) = _
    rw [HahnSeries.coeff_mul, HahnSeries.coeff_mul, map_sum]
    refine Finset.sum_congr ?_ (fun ij _ => map_mul Polynomial.C _ _)
    ext ⟨i, j⟩
    rw [Finset.mem_antidiagonal, Finset.mem_antidiagonal]
    change (f.coeff i ≠ 0 ∧ g.coeff j ≠ 0 ∧ i + j = k) ↔
      (Polynomial.C (f.coeff i) ≠ 0 ∧ Polynomial.C (g.coeff j) ≠ 0 ∧ i + j = k)
    simp only [ne_eq, Polynomial.C_eq_zero]

lemma hahnMapC_coeff (f : LaurentSeries ℂ) (k : ℤ) :
    (hahnMapC f).coeff k = Polynomial.C (f.coeff k) := rfl

lemma hahnMapC_single (k : ℤ) (c : ℂ) :
    hahnMapC (HahnSeries.single k c) = HahnSeries.single k (Polynomial.C c) := by
  apply HahnSeries.ext; funext n; rw [hahnMapC_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

lemma hahnMapC_C (c : ℂ) :
    hahnMapC (HahnSeries.C c) = HahnSeries.C (Polynomial.C c) :=
  hahnMapC_single 0 c

lemma lpToHahn_evalLP_eq_evalXL (M : ℕ) (φ : LP) (P : A) :
    lpToHahn (evalLP (LaurentPolynomial.T (-(M : ℤ))) φ P) =
      ((evalXL (HahnSeries.single (-(M : ℤ)) 1) P).map hahnMapC).eval (lpToHahn φ) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h1 : lpToHahn (evalLP (LaurentPolynomial.T (-(M : ℤ))) φ (C a)) =
        HahnSeries.C (Polynomial.C a) := by
      have : evalLP (LaurentPolynomial.T (-(M : ℤ))) φ (C a) =
          LaurentPolynomial.C (Polynomial.C a) * LaurentPolynomial.T 0 := by
        simp [evalLP, eval₂Hom_C]
      rw [this, lpToHahn_C_mul_T, HahnSeries.C_apply]
    rw [h1]
    simp only [evalXL, eval₂Hom_C, RingHom.comp_apply, Polynomial.map_C, Polynomial.eval_C, hahnMapC_C]
  | add p q hp hq =>
    simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp]
    apply congrArg (((evalXL (HahnSeries.single (-(M : ℤ)) 1) p).map hahnMapC).eval (lpToHahn φ) * ·)
    fin_cases i
    · change lpToHahn (evalLP (LaurentPolynomial.T (-(M : ℤ))) φ (X 0)) =
        ((evalXL (HahnSeries.single (-(M : ℤ)) 1) (X 0)).map hahnMapC).eval (lpToHahn φ)
      have h1 : evalLP (LaurentPolynomial.T (-(M : ℤ))) φ (X 0) =
          LaurentPolynomial.C 1 * LaurentPolynomial.T (-(M : ℤ)) := by
        simp [evalLP, eval₂Hom_X']
      have h2 : evalXL (HahnSeries.single (-(M : ℤ)) 1) (X 0) =
          Polynomial.C (HahnSeries.single (-(M : ℤ)) 1) := by
        simp [evalXL, eval₂Hom_X']
      rw [h1, h2, lpToHahn_C_mul_T, Polynomial.map_C, Polynomial.eval_C, hahnMapC_single, Polynomial.C_1]
    · change lpToHahn (evalLP (LaurentPolynomial.T (-(M : ℤ))) φ (X 1)) =
        ((evalXL (HahnSeries.single (-(M : ℤ)) 1) (X 1)).map hahnMapC).eval (lpToHahn φ)
      have h1 : evalLP (LaurentPolynomial.T (-(M : ℤ))) φ (X 1) = φ := by
        simp [evalLP, eval₂Hom_X']
      have h2 : evalXL (HahnSeries.single (-(M : ℤ)) 1) (X 1) = Polynomial.X := by
        simp [evalXL, eval₂Hom_X']
      rw [h1, h2, Polynomial.map_X, Polynomial.eval_X]

noncomputable def lpEval (t : ℂ) (ht : t ≠ 0) (ξ : ℂ) : LP →+* ℂ where
  toFun f := f.coeff.sum fun k p => p.eval ξ * t ^ k
  map_zero' := Finsupp.sum_zero_index
  map_one' := by
    have h1 : (1 : LP).coeff = Finsupp.single (0 : ℤ) (1 : Polynomial ℂ) := rfl
    rw [h1, Finsupp.sum_single_index (by simp)]; simp
  map_add' f g := Finsupp.sum_add_index' (by simp) (fun k p q => by simp [add_mul])
  map_mul' f g := by
    induction f using LaurentPolynomial.induction_on' with
    | add a b ha hb =>
      rw [add_mul]
      change (a * g + b * g).coeff.sum _ = (a.coeff + b.coeff).sum _ * g.coeff.sum _
      rw [show (a * g + b * g).coeff = (a * g).coeff + (b * g).coeff from rfl,
        Finsupp.sum_add_index' (by simp) (fun k p q => by simp [add_mul]),
        Finsupp.sum_add_index' (by simp) (fun k p q => by simp [add_mul]), ha, hb, add_mul]
    | C_mul_T m p =>
      induction g using LaurentPolynomial.induction_on' with
      | add c d hc hd =>
        rw [mul_add]
        have hadd : ((LaurentPolynomial.C p * LaurentPolynomial.T m) * c +
            (LaurentPolynomial.C p * LaurentPolynomial.T m) * d).coeff =
            ((LaurentPolynomial.C p * LaurentPolynomial.T m) * c).coeff +
            ((LaurentPolynomial.C p * LaurentPolynomial.T m) * d).coeff := rfl
        change ((LaurentPolynomial.C p * LaurentPolynomial.T m) * c +
            (LaurentPolynomial.C p * LaurentPolynomial.T m) * d).coeff.sum _ =
            _ * (c.coeff + d.coeff).sum _
        rw [hadd,
          Finsupp.sum_add_index' (by simp) (fun k q r => by simp [add_mul]),
          Finsupp.sum_add_index' (by simp) (fun k q r => by simp [add_mul]), hc, hd, mul_add]
      | C_mul_T n q =>
        have hmul : (LaurentPolynomial.C p * LaurentPolynomial.T m) *
            (LaurentPolynomial.C q * LaurentPolynomial.T n) =
            LaurentPolynomial.C (p * q) * LaurentPolynomial.T (m + n) := by
          rw [mul_assoc, ← mul_assoc (LaurentPolynomial.T m), LaurentPolynomial.T_mul,
            mul_assoc, ← LaurentPolynomial.T_add, ← mul_assoc, ← map_mul]
        rw [hmul, lp_coeff_C_mul_T, lp_coeff_C_mul_T, lp_coeff_C_mul_T,
          Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
          Finsupp.sum_single_index (by simp), Polynomial.eval_mul, zpow_add₀ ht]
        ring

lemma lpEval_C_mul_T (t : ℂ) (ht : t ≠ 0) (ξ : ℂ) (p : Polynomial ℂ) (k : ℤ) :
    lpEval t ht ξ (LaurentPolynomial.C p * LaurentPolynomial.T k) = p.eval ξ * t ^ k := by
  change (LaurentPolynomial.C p * LaurentPolynomial.T k).coeff.sum (fun j q => q.eval ξ * t ^ j) = _
  rw [lp_coeff_C_mul_T, Finsupp.sum_single_index (by simp)]

lemma lpEval_evalLP (t : ℂ) (ht : t ≠ 0) (ξ : ℂ) (x y : LP) (P : A) :
    lpEval t ht ξ (evalLP x y P) = eval ![lpEval t ht ξ x, lpEval t ht ξ y] P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h1 : evalLP x y (C a) = LaurentPolynomial.C (Polynomial.C a) * LaurentPolynomial.T 0 := by
      simp [evalLP]
    rw [h1, lpEval_C_mul_T]; simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    fin_cases i <;> simp [evalLP]


end AsymCurve
