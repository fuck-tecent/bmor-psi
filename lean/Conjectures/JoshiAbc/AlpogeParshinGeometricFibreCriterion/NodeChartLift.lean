import Mathlib

/-!
# Lifting local generators from a fibre along a flat quotient (PG3 helper)

If `Q ⧸ I` is flat over `A`, then `I ∩ pQ = pI`.  Consequently, if elements of
`I` generate `I` modulo `pQ` near a prime `q ⊇ pQ`, they generate `I` near `q`.
-/

namespace ParshinFibre.NodeChartLift

variable {A Q : Type*} [CommRing A] [CommRing Q] [Algebra A Q]

/-- Flatness of `Q ⧸ I` gives `I ∩ pQ ⊆ pQ · I`. -/
theorem inf_map_le_mul (I : Ideal Q) [Module.Flat A (Q ⧸ I)] (p : Ideal A) :
    I ⊓ p.map (algebraMap A Q) ≤ p.map (algebraMap A Q) * I := by
  intro x ⟨hxI, hxp⟩
  have hxp' : x ∈ Submodule.span Q (algebraMap A Q '' (p : Set A)) := hxp
  rw [Submodule.mem_span_set'] at hxp'
  replace hxp := hxp'
  obtain ⟨n, c, g, hx⟩ := hxp
  choose a ha hag using fun i => (g i).2
  -- `x = ∑ a_i • c_i` with `a_i ∈ p`
  have hx' : x = ∑ i, a i • c i := by
    rw [← hx]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, ← hag i, Algebra.smul_def, mul_comm]
  have hrel : ∑ i, a i • (Ideal.Quotient.mkₐ A I (c i)) = 0 := by
    have : Ideal.Quotient.mkₐ A I x = 0 := by
      rw [Ideal.Quotient.mkₐ_eq_mk]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hxI
    rw [hx', map_sum] at this
    simpa only [map_smul] using this
  obtain ⟨k, b, y, hy, hb⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := A) (M := Q ⧸ I) hrel
  choose y' hy' using fun j => Ideal.Quotient.mkₐ_surjective A I (y j)
  have hr : ∀ i, c i - ∑ j, b i j • y' j ∈ I := by
    intro i
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk A, map_sub,
      show Ideal.Quotient.mkₐ A I (c i) = _ from hy i, map_sum]
    simp only [map_smul, hy', sub_self]
  have hsplit : x = ∑ i, a i • (c i - ∑ j, b i j • y' j) +
      ∑ j, (∑ i, a i * b i j) • y' j := by
    have e1 : ∑ i, a i • (c i - ∑ j, b i j • y' j) =
        ∑ i, a i • c i - ∑ i, ∑ j, (a i * b i j) • y' j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_sub, Finset.smul_sum]
      simp only [smul_smul]
    have e2 : ∑ j, (∑ i, a i * b i j) • y' j = ∑ i, ∑ j, (a i * b i j) • y' j := by
      simp only [Finset.sum_smul]
      exact Finset.sum_comm
    rw [e1, e2, sub_add_cancel, hx']
  rw [hsplit]
  refine add_mem (Ideal.sum_mem _ fun i _ => ?_) (Ideal.sum_mem _ fun j _ => ?_)
  · rw [Algebra.smul_def]
    exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ (ha i)) (hr i)
  · simp [hb j]

/-- Over a domain quotient, a monic polynomial whose lower coefficients lie in `q`
evaluates at `h ∉ q` to an element outside `q`. -/
theorem eval_not_mem {Q : Type*} [CommRing Q] (q J : Ideal Q) [q.IsPrime] (hJ : J ≤ q)
    (P : Polynomial Q) (hm : P.Monic) (hc : ∀ k, P.coeff k ∈ J ^ (P.natDegree - k))
    (h : Q) (hh : h ∉ q) : P.eval h ∉ q := by
  have hmap : P.map (Ideal.Quotient.mk q) = Polynomial.X ^ P.natDegree := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_X_pow]
    rcases lt_trichotomy k P.natDegree with hk | rfl | hk
    · rw [ite_eq_right_iff.mpr (fun e => absurd e hk.ne), Ideal.Quotient.eq_zero_iff_mem]
      exact hJ (Ideal.pow_le_self (by omega) (hc k))
    · rw [← Polynomial.leadingCoeff, hm.leadingCoeff, map_one]; simp
    · rw [ite_eq_right_iff.mpr (fun e => absurd e hk.ne'), Polynomial.coeff_eq_zero_of_natDegree_lt hk, map_zero]
  intro hmem
  have h0 : Ideal.Quotient.mk q (P.eval h) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, hmap, Polynomial.eval_pow,
    Polynomial.eval_X] at h0
  exact hh (Ideal.Quotient.eq_zero_iff_mem.mp (eq_zero_of_pow_eq_zero h0))

/-- Lifting local generators from the fibre: if `h • I ⊆ K + pQ` near `q ⊇ pQ` and
`Q ⧸ I` is `A`-flat, then `r • I ⊆ K` for some `r ∉ q`. -/
theorem lift_generators [IsNoetherianRing Q] (I : Ideal Q) [Module.Flat A (Q ⧸ I)]
    (p : Ideal A) (q : Ideal Q) [q.IsPrime] (hpq : p.map (algebraMap A Q) ≤ q)
    (K : Ideal Q) (hK : K ≤ I) (h : Q) (hh : h ∉ q)
    (hgen : ∀ x ∈ I, h * x ∈ K ⊔ p.map (algebraMap A Q)) :
    ∃ r ∉ q, ∀ x ∈ I, r * x ∈ K := by
  set J := p.map (algebraMap A Q)
  have key : ∀ x ∈ I, ∃ k ∈ K, h * x - k ∈ J • I := by
    intro x hx
    obtain ⟨k, hk, y, hy, hky⟩ := Submodule.mem_sup.mp (hgen x hx)
    refine ⟨k, hk, ?_⟩
    have hyI : y ∈ I := by
      have : y = h * x - k := by rw [← hky]; ring
      rw [this]; exact sub_mem (I.mul_mem_left h hx) (hK hk)
    have : h * x - k = y := by rw [← hky]; ring
    rw [this]
    exact inf_map_le_mul I p ⟨hyI, hy⟩
  let L : Submodule Q ↥I := Submodule.comap (Submodule.subtype I) K
  let N := (↥I) ⧸ L
  let φ : Module.End Q N := algebraMap Q (Module.End Q N) h
  have hrange : LinearMap.range φ ≤ J • (⊤ : Submodule Q N) := by
    rintro _ ⟨n, rfl⟩
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective L n
    obtain ⟨k, hk, hmem⟩ := key x hx
    have e : φ (Submodule.Quotient.mk ⟨x, hx⟩) =
        L.mkQ ⟨h * x - k, sub_mem (I.mul_mem_left h hx) (hK hk)⟩ := by
      change h • Submodule.Quotient.mk (p := L) ⟨x, hx⟩ = _
      rw [← Submodule.Quotient.mk_smul, Submodule.mkQ_apply, Submodule.Quotient.eq]
      simpa only [L, Submodule.mem_comap, map_sub, map_smul, Submodule.subtype_apply, smul_eq_mul, sub_sub_cancel]
        using hk
    rw [e]
    have hin : (⟨h * x - k, sub_mem (I.mul_mem_left h hx) (hK hk)⟩ : I) ∈
        J • (⊤ : Submodule Q I) := (Submodule.mem_smul_top_iff J I _).mpr hmem
    have := Submodule.mem_map_of_mem (f := L.mkQ) hin
    rw [Submodule.map_smul''] at this
    exact Submodule.smul_mono le_rfl le_top this
  obtain ⟨P, hm, -, hc, hz⟩ :=
    LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero Q φ J hrange
  refine ⟨P.eval h, eval_not_mem q J hpq P hm hc h hh, fun x hx => ?_⟩
  have hz' : (P.eval h) • (Submodule.Quotient.mk (p := L) ⟨x, hx⟩) = 0 := by
    have := LinearMap.congr_fun hz (Submodule.Quotient.mk ⟨x, hx⟩)
    rw [Polynomial.aeval_algebraMap_apply, Module.algebraMap_end_apply] at this
    simpa [Polynomial.aeval_def, Polynomial.eval₂_id] using this
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hz'
  simpa only [L, Submodule.mem_comap, map_smul, Submodule.subtype_apply, smul_eq_mul] using hz'

end ParshinFibre.NodeChartLift
