import Conjectures.Goldbach.Anon16Fermat7p11.Part7Half

noncomputable section
namespace F711.D0
open Polynomial Descent
open scoped nonZeroDivisors
variable {p u v g : K[X]}

theorem section_ne (p v : K[X]) : sectionY p v ≠ 0 :=
  fun h => one_ne_zero (show (1:K[X]) = 0 from congrArg QuadraticAlgebra.im h)

theorem pair_ne (p u v : K[X]) : pairIdeal p u v ≠ ⊥ := by
  intro e
  have h : sectionY p v ∈ pairIdeal p u v := Ideal.subset_span (by simp)
  rw [e, Submodule.mem_bot] at h
  exact section_ne p v h

set_option maxHeartbeats 1000000 in
theorem pair_swap (h : v^2 - p = u*g) (hc : IsCoprime p g) :
    pairIdeal p u v * pairIdeal p g v = Ideal.span {sectionY p v} := by
  let l := sectionY p v
  let e := embed p
  have hn : l * star l = e u * e g := by
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, ← map_mul, ← h]
    apply congrArg e
    rw [norm_formula]
    change (-v)^2 - p * 1^2 = _
    ring
  have hs : (l - star l)^2 = e 4 * e p := by
    have hl : l - star l = (⟨0,2⟩ : Coord p) := by
      change (⟨-v,1⟩ : Coord p) - star (⟨-v,1⟩ : Coord p) = _
      rw [QuadraticAlgebra.star_mk]
      apply QuadraticAlgebra.ext <;> simp; ring
    rw [hl,sq,← map_mul]
    apply QuadraticAlgebra.ext
    · change 0*0 + p*2*2 = 4*p
      ring
    · change 0*2 + 2*0 + 0*2*2 = 0
      ring
  change Ideal.span {e u,l} * Ideal.span {e g,l} = Ideal.span {l}
  rw [Ideal.span_pair_mul_span_pair, ← hn]
  apply le_antisymm
  · rw [Ideal.span_le]
    intro x hx
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
    · exact dvd_mul_right _ _
    · exact dvd_mul_right _ _
  · rw [Ideal.span_singleton_le_iff_mem]
    let I := Ideal.span {l*star l, e u*l, l*e g, l*l}
    change l ∈ I
    have ht : l * (l-star l) ∈ I := by
      rw [mul_sub]
      exact I.sub_mem (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
    have hp : l * e p ∈ I := by
      have h4 : IsUnit (e 4) := by
        have hu := ((isUnit_iff_ne_zero.mpr (by norm_num : (4:K) ≠ 0)).map C).map e
        rwa [map_ofNat C] at hu
      have hm := I.mul_mem_right (l-star l) ht
      rw [mul_assoc, ← sq, hs, mul_left_comm] at hm
      obtain ⟨w,hw⟩ := h4.exists_left_inv
      have hw' := I.mul_mem_left w hm
      rwa [← mul_assoc, hw, one_mul] at hw'
    obtain ⟨a,b,hab⟩ := hc.map e
    have hg : l * e g ∈ I := Ideal.subset_span (by simp)
    have he : l = a * (l*e p) + b * (l*e g) := by linear_combination -l*hab
    exact he.symm ▸ I.add_mem (I.mul_mem_left a hp) (I.mul_mem_left b hg)

theorem normalize_pair (p v u : K[X]) [IsDomain (Coord p)] :
    pairIdeal p (normalize u) v = pairIdeal p u v := by
  rw [pairIdeal, pairIdeal, Ideal.span_insert, Ideal.span_insert]
  have he : Associated (embed p (normalize u)) (embed p u) :=
    (normalize_associated u).map (embed p)
  rw [Ideal.span_singleton_eq_span_singleton.mpr he]

/-- Each class, up to sign, has a monic representative disjoint from the branch
divisor. In the exceptional case we exchange the factors of v² − p. -/
theorem represent_pair (h : Irreducible p) (hd : p.natDegree = 11) (P : Jac p) :
    ∃ u v : K[X], u.Monic ∧ IsCoprime p u ∧ u ∣ p-v^2 ∧
      (P = cls (pairIdeal p u v) ∨ P = -cls (pairIdeal p u v)) := by
  let : IsDedekindDomain (Coord p) := coord_dedekind (by rw [hd]; decide) h.separable.squarefree
  obtain ⟨I,rfl⟩ := cls_surjective P
  obtain ⟨b,u,v,hb,hu,he⟩ := normalPair I.val (mem_nonZeroDivisors_iff_ne_zero.mp I.prop)
  have hb' : embed p b ≠ 0 := fun e => hb (congrArg QuadraticAlgebra.re e)
  rw [he, cls_factor (pair_ne p u v) hb']
  by_cases hc : p ∣ u
  · obtain ⟨g,hg⟩ := dvd_sub_comm.mp hu
    have hv : p ∣ v := h.prime.dvd_of_dvd_pow
      (show p ∣ v^2 by rw [← sub_add_cancel (v^2) p,hg]; exact dvd_add (dvd_mul_of_dvd_left hc g) dvd_rfl)
    have hn : ¬p ∣ g := by
      intro hp
      have hs : p^2 ∣ p := by
        have hm := dvd_sub (pow_dvd_pow_of_dvd hv 2)
          (show p^2 ∣ u*g by rw [sq]; exact mul_dvd_mul hc hp)
        rwa [← hg, sub_sub_cancel] at hm
      exact h.not_isUnit (h.squarefree p (by rwa [← sq]))
    have hg0 : g ≠ 0 := fun e => hn (e ▸ dvd_zero _)
    refine ⟨normalize g, v, monic_normalize hg0, h.coprime_iff_not_dvd.mpr
      (by simpa using hn), ?_, Or.inr ?_⟩
    · rw [normalize_dvd_iff]
      exact dvd_sub_comm.mp (by rw [hg]; exact dvd_mul_left _ _)
    · rw [normalize_pair p v g, eq_neg_iff_add_eq_zero,
        ← cls_mul (pair_ne _ _ _) (pair_ne _ _ _), pair_swap hg (h.coprime_iff_not_dvd.mpr hn),
        cls_principal]
  · have hu0 : u ≠ 0 := ne_zero_of_dvd_ne_zero (notFSquare hd v) hu
    exact ⟨normalize u,v, monic_normalize hu0, h.coprime_iff_not_dvd.mpr
      (by simpa using hc), normalize_dvd_iff.mpr hu, Or.inl (by rw [normalize_pair p v u])⟩

theorem double_of_square (h : Irreducible p) (hd : p.natDegree = 11)
    (hu : u.Monic) (hc : IsCoprime p u) (hv : u ∣ p - v^2)
    (hs : IsSquare (AdjoinRoot.mk p ((-1)^u.natDegree*u))) :
    ∃ Q : Jac p, cls (pairIdeal p u v) = 2 • Q := by
  by_cases h0 : u.natDegree = 0
  · refine ⟨0, ?_⟩
    rw [eq_one_of_monic_natDegree_zero hu h0, pairIdeal, map_one, Ideal.span_insert,
      Ideal.span_singleton_one, top_sup_eq, smul_zero]
    simpa using cls_principal (1 : Coord p)
  obtain ⟨J,s,hs',he⟩ := halveSmall h.ne_zero hd h.separable hu (by omega) hc hv hs
  have hJ : J ≠ ⊥ := by
    intro e
    rw [e, sq, Ideal.mul_bot, Ideal.mul_bot] at he
    exact hs' (Ideal.span_singleton_eq_bot.mp he.symm)
  have hJ2 : J^2 ≠ ⊥ := by
    intro e
    rw [e, Ideal.mul_bot] at he
    exact hs' (Ideal.span_singleton_eq_bot.mp he.symm)
  have hm := cls_mul (pair_ne p u v) hJ2
  rw [he, cls_principal, sq, cls_mul hJ hJ] at hm
  exact ⟨-cls J, by rw [two_smul, ← neg_add]; exact eq_neg_iff_add_eq_zero.mpr hm.symm⟩

theorem double_cover (h : Irreducible p) (hd : p.natDegree = 11)
    (hs : ∀ u v : K[X], u.Monic → IsCoprime p u → u ∣ p-v^2 →
      IsSquare (AdjoinRoot.mk p ((-1)^u.natDegree*u))) (P : Jac p) :
    ∃ Q : Jac p, P = 2 • Q := by
  obtain ⟨u,v,hu,hc,hv,he⟩ := represent_pair h hd P
  obtain ⟨Q,hQ⟩ := double_of_square h hd hu hc hv (hs _ _ hu hc hv)
  rcases he with rfl|rfl
  · exact ⟨Q,hQ⟩
  · exact ⟨-Q,by rw [hQ,smul_neg]⟩

end F711.D0
end
