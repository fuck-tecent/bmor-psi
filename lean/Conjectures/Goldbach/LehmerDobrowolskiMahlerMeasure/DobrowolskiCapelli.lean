import Mathlib
import Conjectures.Goldbach.LehmerDobrowolskiMahlerMeasure.JensenKronecker

namespace LehmerDobrowolski

lemma mahler_pow (P : Polynomial ℤ) (hP : P ≠ 0) :
    ∀ n : ℕ, mahler (P ^ n) = (mahler P) ^ n := by
  intro n
  induction n with
  | zero => simp [mahler]
  | succ n ih =>
    rw [pow_succ, mahler_mul _ _ (pow_ne_zero n hP) hP, ih, pow_succ]

/-! ### Chunk 4d: Resultants, `powRootsPoly`, Fermat Congruence, and Capelli Reduction -/

lemma monic_map_complex_eq_prod_roots (P : Polynomial ℤ) (hP : P.Monic) :
    P.map (Int.castRingHom ℂ) =
      ((P.map (Int.castRingHom ℂ)).roots.map (fun z : ℂ => Polynomial.X - Polynomial.C z)).prod := by
  have hmon : (P.map (Int.castRingHom ℂ)).Monic := hP.map (Int.castRingHom ℂ)
  have hsplit := IsAlgClosed.splits (P.map (Int.castRingHom ℂ))
  have h := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
    (Polynomial.Splits.natDegree_eq_card_roots hsplit).symm
  rw [hmon.leadingCoeff, map_one, one_mul] at h
  exact h.symm

lemma monic_roots_card (P : Polynomial ℤ) (hP : P.Monic) :
    (P.map (Int.castRingHom ℂ)).roots.card = P.natDegree := by
  have hsplit := IsAlgClosed.splits (P.map (Int.castRingHom ℂ))
  rw [← Polynomial.Splits.natDegree_eq_card_roots hsplit, hP.natDegree_map]

lemma monic_exists_root_enum (P : Polynomial ℤ) (hP : P.Monic) :
    ∃ α : Fin P.natDegree → ℂ,
      (P.map (Int.castRingHom ℂ)).roots = Finset.univ.val.map α ∧
      P.map (Int.castRingHom ℂ) = ∏ i : Fin P.natDegree, (Polynomial.X - Polynomial.C (α i)) := by
  set r := (P.map (Int.castRingHom ℂ)).roots
  have hcard : r.card = P.natDegree := monic_roots_card P hP
  obtain ⟨l, hl⟩ := Quotient.exists_rep r
  have hlen : l.length = P.natDegree := by
    rw [← hcard, ← hl]; rfl
  let α : Fin P.natDegree → ℂ := fun i => l.get (i.cast hlen.symm)
  have hroots : r = Finset.univ.val.map α := by
    rw [← hl]
    have hlist : List.map α (List.finRange P.natDegree) = l := by
      apply List.ext_get
      · simp [hlen]
      · intro i h1 h2
        simp [α]
    change (l : Multiset ℂ) = (Finset.univ.val).map α
    rw [← hlist]
    have : Finset.univ.val = (List.finRange P.natDegree : Multiset (Fin P.natDegree)) := rfl
    rw [this, Multiset.map_coe]
  refine ⟨α, hroots, ?_⟩
  rw [monic_map_complex_eq_prod_roots P hP]
  change (r.map _).prod = _
  rw [hroots, Multiset.map_map]
  rfl

lemma eval_prod_eq_resultant (P H : Polynomial ℤ) (hP : P.Monic) (e : ℕ) (he : H.natDegree ≤ e) :
    (((P.resultant H P.natDegree e : ℤ) : ℂ)) =
      ((P.map (Int.castRingHom ℂ)).roots.map (fun z : ℂ => (H.map (Int.castRingHom ℂ)).eval z)).prod := by
  obtain ⟨α, hroots, hprod⟩ := monic_exists_root_enum P hP
  change (Int.castRingHom ℂ) (P.resultant H P.natDegree e) = _
  rw [← Polynomial.resultant_map_map P H P.natDegree e (Int.castRingHom ℂ)]
  have hHdeg : (H.map (Int.castRingHom ℂ)).natDegree ≤ e :=
    Polynomial.natDegree_map_le.trans he
  have hPdeg : (∏ i : Fin P.natDegree, (Polynomial.X - Polynomial.C (α i))).natDegree = P.natDegree := by
    rw [← hprod, hP.natDegree_map]
  have hlc_ne : (∏ i : Fin P.natDegree, (Polynomial.X - Polynomial.C (α i)).leadingCoeff) ≠ 0 := by
    simp
  have hres := Polynomial.resultant_prod_left Finset.univ
    (fun i : Fin P.natDegree => Polynomial.X - Polynomial.C (α i))
    (H.map (Int.castRingHom ℂ)) e hlc_ne hHdeg
  rw [hPdeg, ← hprod] at hres
  rw [hres]
  have hterm : ∀ i : Fin P.natDegree,
      (Polynomial.X - Polynomial.C (α i)).resultant (H.map (Int.castRingHom ℂ))
        (Polynomial.X - Polynomial.C (α i)).natDegree e =
      (H.map (Int.castRingHom ℂ)).eval (α i) := by
    intro i
    rw [Polynomial.natDegree_X_sub_C]
    exact Polynomial.resultant_X_sub_C_left _ e (α i) hHdeg
  simp_rw [hterm]
  rw [hroots, Multiset.map_map]
  rfl

noncomputable def powRootsPoly (P : Polynomial ℤ) (p : ℕ) : Polynomial ℤ :=
  (P.map Polynomial.C).resultant (Polynomial.C Polynomial.X - Polynomial.X ^ p) P.natDegree p

lemma powRootsPoly_map_complex (P : Polynomial ℤ) (hP : P.Monic) (p : ℕ) (_hp : 1 ≤ p) :
    (powRootsPoly P p).map (Int.castRingHom ℂ) =
      ((P.map (Int.castRingHom ℂ)).roots.map (fun z : ℂ => Polynomial.X - Polynomial.C (z ^ p))).prod := by
  obtain ⟨α, hroots, hprod⟩ := monic_exists_root_enum P hP
  unfold powRootsPoly
  set φ : Polynomial ℤ →+* Polynomial ℂ := Polynomial.mapRingHom (Int.castRingHom ℂ)
  change φ ((P.map Polynomial.C).resultant (Polynomial.C Polynomial.X - Polynomial.X ^ p) P.natDegree p) = _
  rw [← Polynomial.resultant_map_map _ _ P.natDegree p φ]
  -- Identify (P.map C).map φ = ∏ i, (X - C (C (α i)))
  have hf : (P.map Polynomial.C).map φ =
      ∏ i : Fin P.natDegree, (Polynomial.X - Polynomial.C (Polynomial.C (α i))) := by
    have hcomp : (P.map Polynomial.C).map φ = (P.map (Int.castRingHom ℂ)).map Polynomial.C := by
      rw [Polynomial.map_map, Polynomial.map_map]
      congr 1
      ext n
      simp [φ]
    rw [hcomp, hprod, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ => by simp
  -- Identify g_ℂ := (C X - X^p).map φ = C X - X^p
  have hg : ((Polynomial.C Polynomial.X - Polynomial.X ^ p : Polynomial (Polynomial ℤ))).map φ =
      (Polynomial.C Polynomial.X - Polynomial.X ^ p : Polynomial (Polynomial ℂ)) := by
    simp [φ]
  have hg_deg : (Polynomial.C Polynomial.X - Polynomial.X ^ p : Polynomial (Polynomial ℂ)).natDegree ≤ p := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · simp
    · rw [Polynomial.natDegree_X_pow]
  have hf_deg : (∏ i : Fin P.natDegree, (Polynomial.X - Polynomial.C (Polynomial.C (α i)))).natDegree = P.natDegree := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
    simp
  have hlc_ne : (∏ i : Fin P.natDegree, (Polynomial.X - Polynomial.C (Polynomial.C (α i))).leadingCoeff) ≠ 0 := by
    simp
  have hres := Polynomial.resultant_prod_left Finset.univ
    (fun i : Fin P.natDegree => Polynomial.X - Polynomial.C (Polynomial.C (α i)))
    (Polynomial.C Polynomial.X - Polynomial.X ^ p) p hlc_ne hg_deg
  rw [hf_deg, ← hf] at hres
  rw [hg, hres]
  have hterm : ∀ i : Fin P.natDegree,
      (Polynomial.X - Polynomial.C (Polynomial.C (α i))).resultant
        (Polynomial.C Polynomial.X - Polynomial.X ^ p)
        (Polynomial.X - Polynomial.C (Polynomial.C (α i))).natDegree p =
      Polynomial.X - Polynomial.C ((α i) ^ p) := by
    intro i
    rw [Polynomial.natDegree_X_sub_C, Polynomial.resultant_X_sub_C_left _ p _ hg_deg]
    simp
  simp_rw [hterm]
  rw [hroots, Multiset.map_map]
  rfl

lemma powRootsPoly_monic (P : Polynomial ℤ) (hP : P.Monic) (p : ℕ) (hp : 1 ≤ p) :
    (powRootsPoly P p).Monic := by
  have hmap : ((powRootsPoly P p).map (Int.castRingHom ℂ)).Monic := by
    rw [powRootsPoly_map_complex P hP p hp]
    exact Polynomial.monic_multiset_prod_of_monic _ _ fun q _ => Polynomial.monic_X_sub_C _
  have hlc : ((powRootsPoly P p).leadingCoeff : ℂ) = 1 := by
    have h1 := hmap.leadingCoeff
    rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective] at h1
    exact h1
  exact Int.cast_injective (hlc.trans (Int.cast_one).symm)

lemma powRootsPoly_natDegree (P : Polynomial ℤ) (hP : P.Monic) (p : ℕ) (hp : 1 ≤ p) :
    (powRootsPoly P p).natDegree = P.natDegree := by
  have hmon := powRootsPoly_monic P hP p hp
  have h1 : ((powRootsPoly P p).map (Int.castRingHom ℂ)).natDegree = (powRootsPoly P p).natDegree :=
    hmon.natDegree_map (Int.castRingHom ℂ)
  rw [← h1, powRootsPoly_map_complex P hP p hp]
  obtain ⟨α, hroots, _⟩ := monic_exists_root_enum P hP
  rw [hroots, Multiset.map_map]
  change (∏ i : Fin P.natDegree, (Polynomial.X - Polynomial.C ((α i) ^ p))).natDegree = P.natDegree
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
  simp_rw [Polynomial.natDegree_X_sub_C]
  simp

lemma powRootsPoly_roots (P : Polynomial ℤ) (hP : P.Monic) (p : ℕ) (hp : 1 ≤ p) :
    ((powRootsPoly P p).map (Int.castRingHom ℂ)).roots =
      (P.map (Int.castRingHom ℂ)).roots.map (fun z : ℂ => z ^ p) := by
  rw [powRootsPoly_map_complex P hP p hp]
  have hprod : ((P.map (Int.castRingHom ℂ)).roots.map (fun z : ℂ => Polynomial.X - Polynomial.C (z ^ p))).prod =
      (((P.map (Int.castRingHom ℂ)).roots.map (fun z : ℂ => z ^ p)).map
        (fun w : ℂ => Polynomial.X - Polynomial.C w)).prod := by
    rw [Multiset.map_map]; rfl
  rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]

lemma mahler_powRootsPoly (P : Polynomial ℤ) (hP : P.Monic) (p : ℕ) (hp : 1 ≤ p) :
    mahler (powRootsPoly P p) = (mahler P) ^ p := by
  unfold mahler
  rw [(powRootsPoly_monic P hP p hp).leadingCoeff, hP.leadingCoeff, Int.cast_one, norm_one, one_mul,
    one_mul, powRootsPoly_roots P hP p hp, Multiset.map_map]
  have hfun : ((fun z : ℂ => max (1 : ℝ) ‖z‖) ∘ (fun z : ℂ => z ^ p)) =
      (fun z : ℂ => (max (1 : ℝ) ‖z‖) ^ p) := by
    ext z
    simp only [Function.comp_apply, norm_pow]
    rcases le_or_gt ‖z‖ 1 with h | h
    · rw [max_eq_left h, one_pow, max_eq_left (pow_le_one₀ (norm_nonneg z) h)]
    · rw [max_eq_right h.le, max_eq_right (one_le_pow₀ h.le)]
  rw [hfun]
  have hprod : ∀ s : Multiset ℂ, (s.map (fun z : ℂ => (max (1 : ℝ) ‖z‖) ^ p)).prod =
      (s.map (fun z : ℂ => max (1 : ℝ) ‖z‖)).prod ^ p := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih, mul_pow]
  exact hprod _

/-! #### Fermat congruence in `ℤ[X]`: `Q(X^p) - Q(X)^p = p * H(X)` -/

lemma poly_fermat_congruence (Q : Polynomial ℤ) (p : ℕ) (hp : p.Prime) :
    ∃ H : Polynomial ℤ, Q.comp (Polynomial.X ^ p) - Q ^ p = Polynomial.C (p : ℤ) * H := by
  have : Fact p.Prime := ⟨hp⟩
  -- Map to ZMod p: (Q mod p)(X^p) = (Q mod p)^p
  set φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hmod : (Q.comp (Polynomial.X ^ p) - Q ^ p).map φ = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_pow, sub_eq_zero]
    -- Prove by induction on f : Polynomial (ZMod p) that f.comp (X^p) = f^p
    suffices ∀ f : Polynomial (ZMod p), f.comp (Polynomial.X ^ p) = f ^ p from this (Q.map φ)
    intro f
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ ih₁ ih₂ =>
      rw [Polynomial.add_comp, ih₁, ih₂, add_pow_char]
    | monomial n a =>
      rw [Polynomial.monomial_comp, Polynomial.monomial_pow, ZMod.pow_card, ← pow_mul, mul_comm n p]
      simp [Polynomial.C_mul_X_pow_eq_monomial]
  -- Every coefficient is divisible by (p : ℤ)
  have hdvd_coeff : ∀ n : ℕ, (p : ℤ) ∣ (Q.comp (Polynomial.X ^ p) - Q ^ p).coeff n := by
    intro n
    have h0 : φ ((Q.comp (Polynomial.X ^ p) - Q ^ p).coeff n) = 0 := by
      rw [← Polynomial.coeff_map, hmod, Polynomial.coeff_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
  let R := Q.comp (Polynomial.X ^ p) - Q ^ p
  let H : Polynomial ℤ := ∑ n ∈ R.support, Polynomial.monomial n (R.coeff n / (p : ℤ))
  refine ⟨H, ?_⟩
  ext n
  rw [Polynomial.coeff_C_mul]
  change R.coeff n = (p : ℤ) * (Polynomial.lcoeff ℤ n) (∑ k ∈ R.support, Polynomial.monomial k (R.coeff k / (p : ℤ)))
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply]
  by_cases hn : n ∈ R.support
  · rw [Finset.sum_eq_single n]
    · rw [Polynomial.coeff_monomial_same]
      exact (Int.mul_ediv_cancel' (hdvd_coeff n)).symm
    · intro k _ hkn; simp [Polynomial.coeff_monomial, hkn]
    · intro h; exact absurd hn h
  · have h0 : R.coeff n = 0 := Polynomial.notMem_support_iff.mp hn
    rw [h0, Finset.sum_eq_zero, mul_zero]
    intro k hk
    have hkn : k ≠ n := fun h => hn (h ▸ hk)
    simp [Polynomial.coeff_monomial, hkn]

/-! #### Monic Irreducible Polynomials over `ℤ`: Separability, Power-Root Factorization & Capelli -/

lemma monic_irreducible_roots_nodup (Q : Polynomial ℤ) (hQmon : Q.Monic) (hQirr : Irreducible Q) :
    (Q.map (Int.castRingHom ℂ)).roots.Nodup := by
  have hQ_rat_irr : Irreducible (Q.map (algebraMap ℤ ℚ)) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hQmon.isPrimitive).mp hQirr
  have hsep_rat : (Q.map (algebraMap ℤ ℚ)).Separable := hQ_rat_irr.separable
  have hsep_C : (Q.map (Int.castRingHom ℂ)).Separable := by
    have hcomp : Q.map (Int.castRingHom ℂ) = (Q.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ) := by
      rw [Polynomial.map_map]
      rfl
    rw [hcomp]
    exact hsep_rat.map
  exact Polynomial.nodup_roots hsep_C

lemma powRootsPoly_eq_minpoly_pow (Q : Polynomial ℤ) (hQmon : Q.Monic) (hQirr : Irreducible Q)
    (α : ℂ) (hα_root : (Q.map (Int.castRingHom ℂ)).eval α = 0) (p : ℕ) (hp : 1 ≤ p) :
    ∃ r : ℕ, 1 ≤ r ∧
      powRootsPoly Q p = (minpoly ℤ (α ^ p)) ^ r ∧
      r * (minpoly ℤ (α ^ p)).natDegree = Q.natDegree := by
  have hα_int : IsIntegral ℤ α := ⟨Q, hQmon, by simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hα_root⟩
  have hQ_eq : Q = minpoly ℤ α := by
    have hdvd : minpoly ℤ α ∣ Q :=
      minpoly.isIntegrallyClosed_dvd hα_int (by simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hα_root)
    have hmin_mon : (minpoly ℤ α).Monic := minpoly.monic hα_int
    rcases hdvd with ⟨U, hU⟩
    rcases hQirr.isUnit_or_isUnit hU with hu | hu
    · exact absurd (Polynomial.degree_eq_zero_of_isUnit hu) (by
        have hpos : 0 < (minpoly ℤ α).natDegree := minpoly.natDegree_pos hα_int
        rw [Polynomial.degree_eq_natDegree hmin_mon.ne_zero]
        exact_mod_cast hpos.ne')
    · have hU_deg : U.natDegree = 0 := by
        have := Polynomial.degree_eq_zero_of_isUnit hu
        exact Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq this)
      have hU_C : U = Polynomial.C (U.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hU_deg
      have hU_lc : U.coeff 0 = 1 := by
        have h := congrArg Polynomial.leadingCoeff hU
        rw [hQmon.leadingCoeff, Polynomial.leadingCoeff_mul, hmin_mon.leadingCoeff, one_mul,
          hU_C, Polynomial.leadingCoeff_C] at h
        exact h.symm
      rw [hU, hU_C, hU_lc, map_one, mul_one]
  have hαp_int : IsIntegral ℤ (α ^ p) := hα_int.pow p
  set R := minpoly ℤ (α ^ p)
  have hR_mon : R.Monic := minpoly.monic hαp_int
  have hR_irr : Irreducible R := minpoly.irreducible hαp_int
  -- Q divides R.comp (X^p)
  have hQ_dvd_Rcomp : Q ∣ R.comp (Polynomial.X ^ p) := by
    rw [hQ_eq]
    refine minpoly.isIntegrallyClosed_dvd hα_int ?_
    rw [Polynomial.aeval_def, Polynomial.eval₂_comp, Polynomial.eval₂_X_pow]
    simpa [Polynomial.aeval_def] using minpoly.aeval ℤ (α ^ p)
  -- Every complex root of powRootsPoly Q p is a root of R
  have hroots_sub : ∀ z : ℂ, z ∈ ((powRootsPoly Q p).map (Int.castRingHom ℂ)).roots →
      (R.map (Int.castRingHom ℂ)).eval z = 0 := by
    intro z hz
    rw [powRootsPoly_roots Q hQmon p hp, Multiset.mem_map] at hz
    rcases hz with ⟨w, hw, rfl⟩
    have hw0 : (Q.map (Int.castRingHom ℂ)).eval w = 0 := Polynomial.isRoot_of_mem_roots hw
    rcases hQ_dvd_Rcomp with ⟨U, hU⟩
    have hcomp0 : ((R.comp (Polynomial.X ^ p)).map (Int.castRingHom ℂ)).eval w = 0 := by
      rw [hU, Polynomial.map_mul, Polynomial.eval_mul, hw0, zero_mul]
    rw [Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_comp,
      Polynomial.eval_pow, Polynomial.eval_X] at hcomp0
    exact hcomp0
  -- Any monic polynomial S ∈ ℤ[X] all of whose complex roots are roots of R must equal R^r!
  have hpow_gen : ∀ (n : ℕ) (S : Polynomial ℤ), S.natDegree = n → S.Monic →
      (∀ z : ℂ, z ∈ (S.map (Int.castRingHom ℂ)).roots → (R.map (Int.castRingHom ℂ)).eval z = 0) →
      ∃ r : ℕ, S = R ^ r := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro S hSdeg hSmon hSroots
      by_cases h0 : n = 0
      · refine ⟨0, ?_⟩
        rw [pow_zero]
        have hC := Polynomial.eq_C_of_natDegree_eq_zero (hSdeg.trans h0)
        rw [hC]
        have hlc : S.coeff 0 = 1 := by
          have := hSmon.leadingCoeff
          rw [hC, Polynomial.leadingCoeff_C] at this
          exact this
        rw [hlc, map_one]
      · have hSpos : 0 < S.natDegree := by omega
        have hcard : (S.map (Int.castRingHom ℂ)).roots.card = S.natDegree := monic_roots_card S hSmon
        have hne : (S.map (Int.castRingHom ℂ)).roots ≠ 0 := by
          intro heq; rw [heq, Multiset.card_zero] at hcard; omega
        obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hne
        have hz_R : (R.map (Int.castRingHom ℂ)).eval z = 0 := hSroots z hz
        have hz_S : (S.map (Int.castRingHom ℂ)).eval z = 0 := Polynomial.isRoot_of_mem_roots hz
        have hz_int : IsIntegral ℤ z :=
          ⟨R, hR_mon, by simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hz_R⟩
        have hR_eq_minz : R = minpoly ℤ z := by
          have hdvd : minpoly ℤ z ∣ R :=
            minpoly.isIntegrallyClosed_dvd hz_int
              (by simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hz_R)
          rcases hdvd with ⟨U, hU⟩
          rcases hR_irr.isUnit_or_isUnit hU with hu | hu
          · exact absurd (Polynomial.degree_eq_zero_of_isUnit hu) (by
              have hpos : 0 < (minpoly ℤ z).natDegree := minpoly.natDegree_pos hz_int
              rw [Polynomial.degree_eq_natDegree (minpoly.monic hz_int).ne_zero]
              exact_mod_cast hpos.ne')
          · have hU_deg : U.natDegree = 0 :=
              Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq (Polynomial.degree_eq_zero_of_isUnit hu))
            have hU_C : U = Polynomial.C (U.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hU_deg
            have hU_lc : U.coeff 0 = 1 := by
              have h := congrArg Polynomial.leadingCoeff hU
              rw [hR_mon.leadingCoeff, Polynomial.leadingCoeff_mul, (minpoly.monic hz_int).leadingCoeff,
                one_mul, hU_C, Polynomial.leadingCoeff_C] at h
              exact h.symm
            rw [hU, hU_C, hU_lc, map_one, mul_one]
        have hR_dvd_S : R ∣ S := by
          rw [hR_eq_minz]
          exact minpoly.isIntegrallyClosed_dvd hz_int
            (by simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hz_S)
        rcases hR_dvd_S with ⟨T, hT⟩
        have hT_mon : T.Monic := hR_mon.of_mul_monic_left (hT ▸ hSmon)
        have hR_pos : 0 < R.natDegree := minpoly.natDegree_pos hαp_int
        have hT_deg_lt : T.natDegree < n := by
          have := Polynomial.natDegree_mul hR_mon.ne_zero hT_mon.ne_zero
          rw [← hT, hSdeg] at this
          omega
        have hT_roots : ∀ w : ℂ, w ∈ (T.map (Int.castRingHom ℂ)).roots →
            (R.map (Int.castRingHom ℂ)).eval w = 0 := by
          intro w hw
          apply hSroots w
          have hRc_ne : R.map (Int.castRingHom ℂ) ≠ 0 := (hR_mon.map _).ne_zero
          have hTc_ne : T.map (Int.castRingHom ℂ) ≠ 0 := (hT_mon.map _).ne_zero
          rw [hT, Polynomial.map_mul, Polynomial.roots_mul (mul_ne_zero hRc_ne hTc_ne)]
          exact Multiset.mem_add.mpr (Or.inr hw)
        obtain ⟨r', hr'⟩ := ih T.natDegree hT_deg_lt T rfl hT_mon hT_roots
        exact ⟨r' + 1, by rw [hT, hr', pow_succ']⟩
  obtain ⟨r, hr⟩ := hpow_gen (powRootsPoly Q p).natDegree (powRootsPoly Q p) rfl
    (powRootsPoly_monic Q hQmon p hp) hroots_sub
  have hdeg_eq : r * R.natDegree = Q.natDegree := by
    have h1 := powRootsPoly_natDegree Q hQmon p hp
    rw [hr, hR_mon.natDegree_pow] at h1
    exact h1
  have hr_pos : 1 ≤ r := by
    have hQpos : 0 < Q.natDegree := by rw [hQ_eq]; exact minpoly.natDegree_pos hα_int
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, zero_mul] at hdeg_eq
    omega
  exact ⟨r, hr_pos, hr, hdeg_eq⟩

/-! #### Collision 1 & Collision 2 (zero Galois theory!) -/

lemma no_root_eq_prime_pow (Q : Polynomial ℤ) (hQmon : Q.Monic) (hQirr : Irreducible Q)
    (hM : 1 < mahler Q) (p : ℕ) (hp : 2 ≤ p) :
    ∀ α β : ℂ, α ∈ (Q.map (Int.castRingHom ℂ)).roots → β ∈ (Q.map (Int.castRingHom ℂ)).roots →
      α ^ p ≠ β := by
  intro α β hα hβ heq
  have hα0 : (Q.map (Int.castRingHom ℂ)).eval α = 0 := Polynomial.isRoot_of_mem_roots hα
  have hβ0 : (Q.map (Int.castRingHom ℂ)).eval β = 0 := Polynomial.isRoot_of_mem_roots hβ
  obtain ⟨r, hr1, hr_eq, hr_deg⟩ := powRootsPoly_eq_minpoly_pow Q hQmon hQirr α hα0 p (by omega)
  set R := minpoly ℤ (α ^ p)
  have hβ_int : IsIntegral ℤ β :=
    ⟨Q, hQmon, by simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hβ0⟩
  -- R = minpoly ℤ β = Q
  have hQ_eq_R : Q = R := by
    have hdvd : R ∣ Q := by
      rw [show R = minpoly ℤ β by simp [R, heq]]
      exact minpoly.isIntegrallyClosed_dvd hβ_int
        (by simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hβ0)
    rcases hdvd with ⟨U, hU⟩
    rcases hQirr.isUnit_or_isUnit hU with hu | hu
    · exact absurd (Polynomial.degree_eq_zero_of_isUnit hu) (by
        have hpos : 0 < R.natDegree := by rw [show R = minpoly ℤ β by simp [R, heq]]; exact minpoly.natDegree_pos hβ_int
        rw [Polynomial.degree_eq_natDegree (by rw [show R = minpoly ℤ β by simp [R, heq]]; exact (minpoly.monic hβ_int).ne_zero)]
        exact_mod_cast hpos.ne')
    · have hU_deg : U.natDegree = 0 :=
        Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq (Polynomial.degree_eq_zero_of_isUnit hu))
      have hU_C : U = Polynomial.C (U.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hU_deg
      have hR_mon : R.Monic := by rw [show R = minpoly ℤ β by simp [R, heq]]; exact minpoly.monic hβ_int
      have hU_lc : U.coeff 0 = 1 := by
        have h := congrArg Polynomial.leadingCoeff hU
        rw [hQmon.leadingCoeff, Polynomial.leadingCoeff_mul, hR_mon.leadingCoeff, one_mul,
          hU_C, Polynomial.leadingCoeff_C] at h
        exact h.symm
      rw [hU, hU_C, hU_lc, map_one, mul_one]
  have hQpos : 0 < Q.natDegree := by
    have hcard := monic_roots_card Q hQmon
    have hne : (Q.map (Int.castRingHom ℂ)).roots ≠ 0 := fun h0 => by rw [h0] at hα; simp at hα
    have := Multiset.card_pos.mpr hne
    omega
  rw [← hQ_eq_R] at hr_deg hr_eq
  have hr_eq1 : r = 1 := by nlinarith
  rw [hr_eq1, pow_one] at hr_eq
  have hM_eq : (mahler Q) ^ p = mahler Q := by
    rw [← mahler_powRootsPoly Q hQmon p (by omega), hr_eq]
  have hgt : mahler Q < (mahler Q) ^ p := by
    calc mahler Q = (mahler Q) ^ 1 := (pow_one _).symm
      _ < (mahler Q) ^ p := pow_lt_pow_right₀ hM (by omega)
  linarith

lemma no_prime_pow_eq_other_prime_pow (Q : Polynomial ℤ) (hQmon : Q.Monic) (hQirr : Irreducible Q)
    (hM : 1 < mahler Q) (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p ≠ q) :
    ∀ α β : ℂ, α ∈ (Q.map (Int.castRingHom ℂ)).roots → β ∈ (Q.map (Int.castRingHom ℂ)).roots →
      α ^ p ≠ β ^ q := by
  intro α β hα hβ heq
  have hα0 : (Q.map (Int.castRingHom ℂ)).eval α = 0 := Polynomial.isRoot_of_mem_roots hα
  have hβ0 : (Q.map (Int.castRingHom ℂ)).eval β = 0 := Polynomial.isRoot_of_mem_roots hβ
  obtain ⟨r, _, hr_eq, hr_deg⟩ := powRootsPoly_eq_minpoly_pow Q hQmon hQirr α hα0 p hp
  obtain ⟨t, _, ht_eq, ht_deg⟩ := powRootsPoly_eq_minpoly_pow Q hQmon hQirr β hβ0 q hq
  rw [← heq] at ht_eq ht_deg
  have hα_int : IsIntegral ℤ α :=
    ⟨Q, hQmon, by simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hα0⟩
  have hR_pos : 0 < (minpoly ℤ (α ^ p)).natDegree := minpoly.natDegree_pos (hα_int.pow p)
  have hrt : r = t := by nlinarith
  rw [hrt] at hr_eq
  have hP_eq : powRootsPoly Q p = powRootsPoly Q q := hr_eq.trans ht_eq.symm
  have hM_eq : (mahler Q) ^ p = (mahler Q) ^ q := by
    rw [← mahler_powRootsPoly Q hQmon p hp, ← mahler_powRootsPoly Q hQmon q hq, hP_eq]
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · exact absurd hM_eq (ne_of_lt (pow_lt_pow_right₀ hM hlt))
  · exact absurd hM_eq (ne_of_gt (pow_lt_pow_right₀ hM hgt))

/-! #### Capelli Reduction when `powRootsPoly Q p` has a repeated root (`r ≥ 2`) -/

lemma capelli_degree_drop (Q : Polynomial ℤ) (hQmon : Q.Monic) (hQirr : Irreducible Q)
    (hM : 1 < mahler Q) (p : ℕ) (hp : p.Prime)
    (hnot_nodup : ¬ ((powRootsPoly Q p).map (Int.castRingHom ℂ)).roots.Nodup) :
    ∃ S : Polynomial ℤ, S.Monic ∧ S.natDegree < Q.natDegree ∧ 1 < mahler S ∧ mahler S ≤ mahler Q := by
  have hQpos : 0 < Q.natDegree := by
    by_contra h0
    have hdeg0 : Q.natDegree = 0 := by omega
    have hQ1 : Q = 1 := by
      have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hlc : Q.coeff 0 = 1 := by have := hQmon.leadingCoeff; rw [hC, Polynomial.leadingCoeff_C] at this; exact this
      rw [hC, hlc, map_one]
    rw [hQ1] at hM
    simp [mahler] at hM
  have hcard := monic_roots_card Q hQmon
  have hne : (Q.map (Int.castRingHom ℂ)).roots ≠ 0 := by
    intro h0; rw [h0, Multiset.card_zero] at hcard; omega
  obtain ⟨α, hα⟩ := Multiset.exists_mem_of_ne_zero hne
  have hα0 : (Q.map (Int.castRingHom ℂ)).eval α = 0 := Polynomial.isRoot_of_mem_roots hα
  have hα_int : IsIntegral ℤ α :=
    ⟨Q, hQmon, by simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hα0⟩
  have hα_ne0 : α ≠ 0 := by
    intro h0
    subst h0
    have hX : Polynomial.X ∣ Q := by
      rw [Polynomial.X_dvd_iff]
      rw [Polynomial.eval_map, Polynomial.eval₂_at_zero] at hα0
      exact Int.cast_injective (hα0.trans (Int.cast_zero).symm)
    rcases hX with ⟨U, hU⟩
    rcases hQirr.isUnit_or_isUnit hU with hu | hu
    · exact absurd (Polynomial.degree_eq_zero_of_isUnit hu) (by simp)
    · have hU_deg : U.natDegree = 0 :=
        Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq (Polynomial.degree_eq_zero_of_isUnit hu))
      have hU_C : U = Polynomial.C (U.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hU_deg
      have hU_lc : U.coeff 0 = 1 := by
        have h := congrArg Polynomial.leadingCoeff hU
        rw [hQmon.leadingCoeff, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul,
          hU_C, Polynomial.leadingCoeff_C] at h
        exact h.symm
      have hQX : Q = Polynomial.X := by rw [hU, hU_C, hU_lc, map_one, mul_one]
      rw [hQX] at hM
      simp [mahler] at hM
  obtain ⟨r, hr1, hr_eq, hr_deg⟩ := powRootsPoly_eq_minpoly_pow Q hQmon hQirr α hα0 p hp.pos
  set R := minpoly ℤ (α ^ p)
  have hR_mon : R.Monic := minpoly.monic (hα_int.pow p)
  have hR_irr : Irreducible R := minpoly.irreducible (hα_int.pow p)
  have hR_pos : 0 < R.natDegree := minpoly.natDegree_pos (hα_int.pow p)
  -- Since powRootsPoly Q p = R^r is NOT nodup, and R IS nodup, we must have 2 ≤ r!
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hr_is_1 : r = 1 := by omega
    rw [hr_is_1, pow_one] at hr_eq
    rw [hr_eq] at hnot_nodup
    exact hnot_nodup (monic_irreducible_roots_nodup R hR_mon hR_irr)
  have hR_deg_lt : R.natDegree < Q.natDegree := by nlinarith
  -- Compute (mahler R)^r = (mahler Q)^p
  have hMR_pow : (mahler R) ^ r = (mahler Q) ^ p := by
    rw [← mahler_pow R hR_mon.ne_zero r, ← hr_eq, mahler_powRootsPoly Q hQmon p hp.pos]
  -- Check r ≤ p via Q ∣ R.comp (X^p)
  have hQ_eq : Q = minpoly ℤ α := by
    have hdvd : minpoly ℤ α ∣ Q :=
      minpoly.isIntegrallyClosed_dvd hα_int (by simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hα0)
    rcases hdvd with ⟨U, hU⟩
    rcases hQirr.isUnit_or_isUnit hU with hu | hu
    · exact absurd (Polynomial.degree_eq_zero_of_isUnit hu) (by
        have hpos : 0 < (minpoly ℤ α).natDegree := minpoly.natDegree_pos hα_int
        rw [Polynomial.degree_eq_natDegree (minpoly.monic hα_int).ne_zero]
        exact_mod_cast hpos.ne')
    · have hU_deg : U.natDegree = 0 :=
        Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq (Polynomial.degree_eq_zero_of_isUnit hu))
      have hU_C : U = Polynomial.C (U.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hU_deg
      have hU_lc : U.coeff 0 = 1 := by
        have h := congrArg Polynomial.leadingCoeff hU
        rw [hQmon.leadingCoeff, Polynomial.leadingCoeff_mul, (minpoly.monic hα_int).leadingCoeff,
          one_mul, hU_C, Polynomial.leadingCoeff_C] at h
        exact h.symm
      rw [hU, hU_C, hU_lc, map_one, mul_one]
  have hQ_dvd_Rcomp : Q ∣ R.comp (Polynomial.X ^ p) := by
    rw [hQ_eq]
    refine minpoly.isIntegrallyClosed_dvd hα_int ?_
    rw [Polynomial.aeval_def, Polynomial.eval₂_comp, Polynomial.eval₂_X_pow]
    simpa [Polynomial.aeval_def] using minpoly.aeval ℤ (α ^ p)
  have hr_le_p : r ≤ p := by
    have hcomp_ne : R.comp (Polynomial.X ^ p) ≠ 0 := by
      have hlc : (R.comp (Polynomial.X ^ p)).Monic :=
        hR_mon.comp (Polynomial.monic_X_pow p) (by rw [Polynomial.natDegree_X_pow]; exact hp.ne_zero)
      exact hlc.ne_zero
    have hle := Polynomial.natDegree_le_of_dvd hQ_dvd_Rcomp hcomp_ne
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow] at hle
    nlinarith
  by_cases hrp : r = p
  · -- Case 1: r = p ⇒ mahler R = mahler Q and deg R < deg Q!
    rw [hrp] at hMR_pow
    have hMR_eq : mahler R = mahler Q := by
      have h1 : 0 ≤ mahler R := (mahler_pos R hR_mon.ne_zero).le
      have h2 : 0 ≤ mahler Q := (mahler_pos Q hQmon.ne_zero).le
      exact (pow_left_inj₀ h1 h2 hp.ne_zero).mp hMR_pow
    exact ⟨R, hR_mon, hR_deg_lt, by linarith, by linarith⟩
  · -- Case 2: 2 ≤ r < p ⇒ Capelli's lemma in K = ℚ(α^p) gives β ∈ K with β^p = α^p!
    have hr_lt_p : r < p := lt_of_le_of_ne hr_le_p hrp
    let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({α ^ p} : Set ℂ)
    let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({α} : Set ℂ)
    have hα_int_Q : IsIntegral ℚ α := hα_int.tower_top
    have hαp_int_Q : IsIntegral ℚ (α ^ p) := (hα_int.pow p).tower_top
    have hK_le_L : K ≤ L := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact pow_mem (IntermediateField.subset_adjoin ℚ {α} (Set.mem_singleton α)) p
    -- Compute finrank ℚ K = R.natDegree and finrank ℚ L = Q.natDegree via minpoly.eq_of_irreducible_of_monic
    have hmin_Q_α : minpoly ℚ α = Q.map (algebraMap ℤ ℚ) := by
      refine (minpoly.eq_of_irreducible_of_monic
        ((Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hQmon.isPrimitive).mp hQirr)
        ?_ (hQmon.map (algebraMap ℤ ℚ))).symm
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = Int.castRingHom ℂ := by ext n; simp
      rw [hcomp, Polynomial.eval₂_eq_eval_map]
      exact hα0
    have hmin_Q_αp : minpoly ℚ (α ^ p) = R.map (algebraMap ℤ ℚ) := by
      refine (minpoly.eq_of_irreducible_of_monic
        ((Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hR_mon.isPrimitive).mp hR_irr)
        ?_ (hR_mon.map (algebraMap ℤ ℚ))).symm
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = Int.castRingHom ℂ := by ext n; simp
      rw [hcomp]
      simpa [Polynomial.aeval_def] using minpoly.aeval ℤ (α ^ p)
    have hfin_L : Module.finrank ℚ L = Q.natDegree := by
      rw [IntermediateField.adjoin.finrank hα_int_Q, hmin_Q_α, hQmon.natDegree_map]
    have hfin_K : Module.finrank ℚ K = R.natDegree := by
      rw [IntermediateField.adjoin.finrank hαp_int_Q, hmin_Q_αp, hR_mon.natDegree_map]
    -- Let g := minpoly K α ∈ K[X]; its degree is r!
    have hα_int_K : IsIntegral K α := IsIntegral.tower_top hα_int_Q
    let g : Polynomial K := minpoly K α
    have hg_mon : g.Monic := minpoly.monic hα_int_K
    have hg_deg : g.natDegree = r := by
      let L' : IntermediateField K ℂ := IntermediateField.adjoin K ({α} : Set ℂ)
      have hfin_KL' : Module.finrank K L' = g.natDegree := IntermediateField.adjoin.finrank hα_int_K
      have hL'_eq : L'.restrictScalars ℚ = L := by
        apply le_antisymm
        · intro x hx
          have hsub : L' ≤ IntermediateField.extendScalars hK_le_L := by
            rw [IntermediateField.adjoin_le_iff]
            intro y hy
            rw [Set.mem_singleton_iff] at hy
            rw [hy]
            change α ∈ (L : Set ℂ)
            exact IntermediateField.subset_adjoin ℚ ({α} : Set ℂ) (Set.mem_singleton α)
          exact hsub hx
        · rw [IntermediateField.adjoin_le_iff]
          intro y hy
          rw [Set.mem_singleton_iff] at hy
          rw [hy]
          exact IntermediateField.subset_adjoin K ({α} : Set ℂ) (Set.mem_singleton α)
      have hfin_QL' : Module.finrank ℚ L' = Q.natDegree := by
        have heq : (L'.restrictScalars ℚ).toSubalgebra.toSubmodule = L.toSubalgebra.toSubmodule :=
          congrArg (fun E : IntermediateField ℚ ℂ => E.toSubalgebra.toSubmodule) hL'_eq
        have h1 : Module.finrank ℚ L' = Module.finrank ℚ (L'.restrictScalars ℚ) := rfl
        rw [h1, ← hfin_L]
        exact LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ heq)
      have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hαp_int_Q
      have : FiniteDimensional K L' := IntermediateField.adjoin.finiteDimensional hα_int_K
      have hmul := Module.finrank_mul_finrank ℚ K L'
      rw [hfin_K, hfin_KL', hfin_QL', ← hr_deg] at hmul
      nlinarith
    -- g divides X^p - C ⟨α^p, _⟩ in K[X]
    have hαp_mem : α ^ p ∈ K := IntermediateField.subset_adjoin ℚ {α ^ p} (Set.mem_singleton (α ^ p))
    let aK : K := ⟨α ^ p, hαp_mem⟩
    have hg_dvd : g ∣ Polynomial.X ^ p - Polynomial.C aK := by
      refine minpoly.dvd K α ?_
      simp [aK]
    -- Map g to ℂ: g_ℂ is monic of degree r and every root γ satisfies γ^p = α^p
    let gC : Polynomial ℂ := g.map (algebraMap K ℂ)
    have hgC_mon : gC.Monic := hg_mon.map (algebraMap K ℂ)
    have hgC_deg : gC.natDegree = r := by rw [hg_mon.natDegree_map, hg_deg]
    have hgC_dvd : gC ∣ Polynomial.X ^ p - Polynomial.C (α ^ p) := by
      rcases hg_dvd with ⟨U, hU⟩
      refine ⟨U.map (algebraMap K ℂ), ?_⟩
      have h := congrArg (Polynomial.map (algebraMap K ℂ)) hU
      simpa [gC, aK] using h
    have hgC_split := IsAlgClosed.splits gC
    have hgC_card : gC.roots.card = r := by
      rw [← Polynomial.Splits.natDegree_eq_card_roots hgC_split, hgC_deg]
    have hgC_prod : gC = (gC.roots.map (fun γ : ℂ => Polynomial.X - Polynomial.C γ)).prod := by
      have h := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
        (Polynomial.Splits.natDegree_eq_card_roots hgC_split).symm
      rw [hgC_mon.leadingCoeff, map_one, one_mul] at h
      exact h.symm
    have hroots_pow : ∀ γ ∈ gC.roots, γ ^ p = α ^ p := by
      intro γ hγ
      have h0 : gC.eval γ = 0 := Polynomial.isRoot_of_mem_roots hγ
      rcases hgC_dvd with ⟨U, hU⟩
      have h1 : (Polynomial.X ^ p - Polynomial.C (α ^ p)).eval γ = 0 := by
        rw [hU, Polynomial.eval_mul, h0, zero_mul]
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at h1
      exact sub_eq_zero.mp h1
    -- Constant term c0 := (-1)^r * g.coeff 0 ∈ K satisfies (c0 : ℂ)^p = (α^p)^r!
    let c0K : K := (-1 : K) ^ r * g.coeff 0
    have hc0_eq : (c0K : ℂ) = gC.roots.prod := by
      have hev0 := congrArg (Polynomial.eval 0) hgC_prod
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_multiset_prod, Multiset.map_map] at hev0
      have hneg : ∀ s : Multiset ℂ, (s.map (fun γ : ℂ => (0 : ℂ) - γ)).prod = (-1 : ℂ) ^ s.card * s.prod := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons x s ih =>
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Multiset.prod_cons, ih, pow_succ]
          ring
      have hfun : ((Polynomial.eval (0 : ℂ)) ∘ (fun γ : ℂ => Polynomial.X - Polynomial.C γ)) =
          (fun γ : ℂ => (0 : ℂ) - γ) := by
        ext γ; simp
      rw [hfun, hneg, hgC_card] at hev0
      have hc0_val : (c0K : ℂ) = (-1 : ℂ) ^ r * gC.coeff 0 := by
        simp [c0K, gC]
      rw [hc0_val, hev0, ← mul_assoc, ← mul_pow]
      norm_num
    have hc0_pow : (c0K : ℂ) ^ p = (α ^ p) ^ r := by
      rw [hc0_eq]
      have hpow_prod : ∀ s : Multiset ℂ, (∀ γ ∈ s, γ ^ p = α ^ p) → s.prod ^ p = (α ^ p) ^ s.card := by
        intro s
        induction s using Multiset.induction_on with
        | empty => intro _; simp
        | cons x s ih =>
          intro h
          rw [Multiset.prod_cons, mul_pow, Multiset.card_cons, pow_succ',
            h x (Multiset.mem_cons_self x s), ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))]
      rw [hpow_prod gC.roots hroots_pow, hgC_card]
    -- Bézout for coprime r, p: r * u + p * v = 1 ⇒ βK := c0K^u * aK^v ∈ K has β^p = α^p!
    have hcop : Nat.Coprime r p := by
      rw [Nat.coprime_comm]
      exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hr_lt_p)
    let u : ℤ := Nat.gcdA r p
    let v : ℤ := Nat.gcdB r p
    have hbez : (r : ℤ) * u + (p : ℤ) * v = 1 := by
      have h := Nat.gcd_eq_gcd_ab r p
      rw [hcop.gcd_eq_one, Nat.cast_one] at h
      exact h.symm
    have hαp_ne0 : α ^ p ≠ 0 := pow_ne_zero p hα_ne0
    have hc0_ne0 : (c0K : ℂ) ≠ 0 := by
      intro h0
      have : (0 : ℂ) ^ p = (α ^ p) ^ r := by rw [← h0, hc0_pow]
      rw [zero_pow hp.ne_zero] at this
      exact pow_ne_zero r hαp_ne0 this.symm
    let βK : K := c0K ^ u * aK ^ v
    let β : ℂ := βK.val
    have hβ_pow : β ^ p = α ^ p := by
      have hβ_eq : β = (c0K : ℂ) ^ u * (α ^ p) ^ v := by
        change (algebraMap K ℂ) (c0K ^ u * aK ^ v) = _
        rw [map_mul, map_zpow₀, map_zpow₀]
        rfl
      rw [hβ_eq, mul_pow, ← zpow_natCast ((c0K : ℂ) ^ u) p, ← zpow_mul, mul_comm u (p : ℤ),
        zpow_mul, zpow_natCast, hc0_pow, ← zpow_natCast (α ^ p) r, ← zpow_mul,
        ← zpow_natCast ((α ^ p) ^ v) p, ← zpow_mul, mul_comm v (p : ℤ),
        ← zpow_add₀ hαp_ne0, hbez, zpow_one]
    -- β is integral over ℤ (root of R.comp (X^p)), so S := minpoly ℤ β has deg S ≤ deg R < deg Q
    have hβ_int : IsIntegral ℤ β := by
      refine ⟨R.comp (Polynomial.X ^ p),
        hR_mon.comp (Polynomial.monic_X_pow p) (by rw [Polynomial.natDegree_X_pow]; exact hp.ne_zero), ?_⟩
      rw [Polynomial.eval₂_comp, Polynomial.eval₂_X_pow, hβ_pow]
      simpa [Polynomial.aeval_def] using minpoly.aeval ℤ (α ^ p)
    set S := minpoly ℤ β
    have hS_mon : S.Monic := minpoly.monic hβ_int
    have hS_irr : Irreducible S := minpoly.irreducible hβ_int
    have hS_deg_le : S.natDegree ≤ R.natDegree := by
      have hβ_int_Q : IsIntegral ℚ β := hβ_int.tower_top
      have hmin_Q_β : minpoly ℚ β = S.map (algebraMap ℤ ℚ) := by
        refine (minpoly.eq_of_irreducible_of_monic
          ((Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hS_mon.isPrimitive).mp hS_irr)
          ?_ (hS_mon.map (algebraMap ℤ ℚ))).symm
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        have hcomp : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = Int.castRingHom ℂ := by ext n; simp
        rw [hcomp]
        simpa [Polynomial.aeval_def] using minpoly.aeval ℤ β
      have hfin_S : Module.finrank ℚ (IntermediateField.adjoin ℚ ({β} : Set ℂ)) = S.natDegree := by
        rw [IntermediateField.adjoin.finrank hβ_int_Q, hmin_Q_β, hS_mon.natDegree_map]
      have hle_K : IntermediateField.adjoin ℚ ({β} : Set ℂ) ≤ K := by
        rw [IntermediateField.adjoin_le_iff]
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact βK.2
      have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hαp_int_Q
      have hmono := Submodule.finrank_mono
        (show (IntermediateField.adjoin ℚ ({β} : Set ℂ)).toSubalgebra.toSubmodule ≤ K.toSubalgebra.toSubmodule from hle_K)
      change Module.finrank ℚ (IntermediateField.adjoin ℚ ({β} : Set ℂ)) ≤ Module.finrank ℚ K at hmono
      rw [hfin_S, hfin_K] at hmono
      exact hmono
    -- Relate mahler S to mahler Q: powRootsPoly S p = R^uS ⇒ uS = 1 ⇒ (mahler S)^r = mahler Q!
    have hβ0 : (S.map (Int.castRingHom ℂ)).eval β = 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using minpoly.aeval ℤ β
    obtain ⟨uS, huS1, huS_eq, huS_deg⟩ := powRootsPoly_eq_minpoly_pow S hS_mon hS_irr β hβ0 p hp.pos
    rw [hβ_pow] at huS_eq huS_deg
    have huS_is1 : uS = 1 := by nlinarith
    rw [huS_is1, pow_one] at huS_eq
    have hMS_p : (mahler S) ^ p = mahler R := by
      rw [← mahler_powRootsPoly S hS_mon p hp.pos, huS_eq]
    have hMS_r : (mahler S) ^ r = mahler Q := by
      have h1 : ((mahler S) ^ r) ^ p = (mahler Q) ^ p := by
        rw [← pow_mul, mul_comm r p, pow_mul, hMS_p, hMR_pow]
      have hnn1 : 0 ≤ (mahler S) ^ r := pow_nonneg (mahler_pos S hS_mon.ne_zero).le r
      have hnn2 : 0 ≤ mahler Q := (mahler_pos Q hQmon.ne_zero).le
      exact (pow_left_inj₀ hnn1 hnn2 hp.ne_zero).mp h1
    have hMS_gt1 : 1 < mahler S := by
      by_contra hle1
      have hle : mahler S ≤ 1 := not_lt.mp hle1
      have hpow_le : (mahler S) ^ r ≤ 1 := pow_le_one₀ (mahler_pos S hS_mon.ne_zero).le hle
      linarith
    have hMS_le : mahler S ≤ mahler Q := by
      rw [← hMS_r]
      calc mahler S = (mahler S) ^ 1 := (pow_one _).symm
        _ ≤ (mahler S) ^ r := pow_le_pow_right₀ hMS_gt1.le (by omega)
    exact ⟨S, hS_mon, lt_of_le_of_lt hS_deg_le hR_deg_lt, hMS_gt1, hMS_le⟩





end LehmerDobrowolski
