import Conjectures.Goldbach.PolyIntTwoIrreducibles

open Polynomial
namespace Conjectures.Goldbach.IntegerTotalDegreeAux

-- A monic Eisenstein polynomial with arbitrary lower terms divisible by p².
private lemma lower_eis (n : ℕ) (hn : 1 ≤ n) (F : ℤ[X]) (hF : F.natDegree < n)
    (p : ℤ) (hp : Prime p) (hps : ¬ p^2 ∣ p) :
    (X ^ n + C p + C (p^2) * F).natDegree = n ∧
      Irreducible (X ^ n + C p + C (p^2) * F) := by
  have hdeg := ((isMonicOfDegree_X_pow ℤ n).add_right
    (q := C p) (by rw [natDegree_C]; omega)).add_right
      ((natDegree_C_mul_le (p^2) F).trans_lt hF)
  have hI := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  refine ⟨hdeg.natDegree_eq, irreducible_of_eisenstein_criterion hI ?_ ?_ ?_ ?_
    hdeg.monic.isPrimitive⟩
  · rw [hdeg.monic.leadingCoeff]
    exact hI.one_notMem
  · intro i hi
    rw [coe_lt_degree, hdeg.natDegree_eq] at hi
    rw [Ideal.mem_span_singleton, coeff_add, coeff_add, coeff_X_pow, ite_eq_right hi.ne,
        zero_add, coeff_C, coeff_C_mul, pow_two]
    apply dvd_add
    · split <;> simp
    · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  · rw [← natDegree_pos_iff_degree_pos, hdeg.natDegree_eq]
    omega
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, coeff_add, coeff_add,
        coeff_X_pow, ite_eq_right (by omega : 0 ≠ n), zero_add, coeff_C, ite_eq_left rfl,
        coeff_C_mul]
    intro h
    exact hps ((dvd_add_left (dvd_mul_right (p^2) (F.coeff 0))).mp h)

-- The public result covers exact degree n. If the specialization lost
-- degree, put opposite leading coefficients on the two summands.
private lemma poly_split (n : ℕ) (hn : 1 ≤ n) (F : ℤ[X]) (hF : F.natDegree ≤ n) :
    ∃ G H : ℤ[X], G.natDegree = n ∧ H.natDegree = n ∧
      Irreducible G ∧ Irreducible H ∧ G + H = F := by
  rcases hF.eq_or_lt with he | hlt
  · have hf : 1 ≤ F.degree := by
      have hne : F ≠ 0 := by
        intro hz
        rw [hz, natDegree_zero] at he
        omega
      rw [degree_eq_natDegree hne, he]
      exact_mod_cast hn
    obtain ⟨G,H,hG,hH,hGd,hHd,hs⟩ := Conjectures.Goldbach.PolyIntTwoIrreducibles F hf
    exact ⟨G,H,(natDegree_eq_of_degree_eq hGd).trans he,
      (natDegree_eq_of_degree_eq hHd).trans he,hG,hH,hs.symm⟩
  · let T := F - C 5
    have hT : T.natDegree < n :=
      (natDegree_sub_le ..).trans_lt (max_lt hlt (by rw [natDegree_C]; omega))
    have hG := lower_eis n hn (C 7 * T) ((natDegree_C_mul_le ..).trans_lt hT)
      2 (by norm_num) (by norm_num)
    have hH := lower_eis n hn (C 3 * T) ((natDegree_C_mul_le ..).trans_lt hT)
      (-3) (Prime.neg (by norm_num)) (by norm_num)
    refine ⟨_, -(_), hG.1, (natDegree_neg _).trans hH.1, hG.2, ?_, ?_⟩
    · simpa only [neg_one_mul] using
        (irreducible_isUnit_mul (isUnit_one (M := ℤ[X])).neg).mpr hH.2
    · unfold T
      simp only [map_pow, map_neg, map_ofNat]
      ring

private abbrev A (k : ℕ) := MvPolynomial (Fin (k+1)) ℤ

-- Keep the first variable and set all the others to zero.
private noncomputable def σ (k : ℕ) : A k →+* ℤ[X] :=
  (Polynomial.mapRingHom MvPolynomial.constantCoeff).comp
    (MvPolynomial.finSuccEquiv ℤ k).toRingEquiv.toRingHom

private noncomputable def ι (k : ℕ) : ℤ[X] →+* A k :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (0 : Fin (k+1)))

private lemma σ_X (k : ℕ) : σ k (MvPolynomial.X 0) = X := by
  change Polynomial.map MvPolynomial.constantCoeff
    ((MvPolynomial.finSuccEquiv ℤ k) (MvPolynomial.X 0)) = X
  rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]

private lemma σ_C (k : ℕ) (a : ℤ) : σ k (MvPolynomial.C a) = C a := by
  have he : (σ k).comp MvPolynomial.C = C := Subsingleton.elim _ _
  exact DFunLike.congr_fun he a

private lemma retract (k : ℕ) (G : ℤ[X]) : σ k (ι k G) = G := by
  have he : (σ k).comp (ι k) = RingHom.id ℤ[X] := by
    apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
    change σ k (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 0) X) = X
    rw [eval₂_X, σ_X]
  exact DFunLike.congr_fun he G

private lemma degree_drop {k : ℕ} (g : A k) : (σ k g).natDegree ≤ g.totalDegree := by
  refine le_trans (b := ((MvPolynomial.finSuccEquiv ℤ k) g).natDegree) ?_ ?_
  · exact Polynomial.natDegree_map_le
  · rw [MvPolynomial.natDegree_finSuccEquiv]
    exact MvPolynomial.degreeOf_le_totalDegree g 0

private lemma degree_lift (k : ℕ) (G : ℤ[X]) : (ι k G).totalDegree ≤ G.natDegree := by
  nth_rw 1 [G.as_sum_range_C_mul_X_pow]
  rw [map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i hi
  rw [map_mul, map_pow, show ι k X = MvPolynomial.X 0 from eval₂_X ..,
    show ι k (C (G.coeff i)) = MvPolynomial.C (G.coeff i) from eval₂_C ..]
  refine (MvPolynomial.totalDegree_mul ..).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  apply (MvPolynomial.totalDegree_pow ..).trans
  rw [MvPolynomial.totalDegree_X, mul_one]
  exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)


private lemma unit_back {k : ℕ} {g : A k} (hg : IsUnit (σ k g)) (hd : g.totalDegree = 0) :
    IsUnit g := by
  obtain ⟨b, hb⟩ : ∃ b : ℤ, g = MvPolynomial.C b :=
    ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd⟩
  rw [hb, σ_C, Polynomial.isUnit_C] at hg
  rw [hb]
  exact hg.map MvPolynomial.C

-- When specialization preserves total degree it preserves the degree of
-- every factor, so a unit factor below must already have been a unit above.
private lemma descend {k : ℕ} {g : A k} {n : ℕ} (hd : g.totalDegree ≤ n)
    (he : (σ k g).natDegree = n) (hir : Irreducible (σ k g)) :
    g.totalDegree = n ∧ Irreducible g := by
  have hdeg := hd.antisymm (he ▸ degree_drop g)
  refine ⟨hdeg, fun hu => hir.not_isUnit (hu.map (σ k)), ?_⟩
  intro x y hxy
  have hne : g ≠ 0 := fun hz => hir.ne_zero (by rw [hz, map_zero])
  have hx : x ≠ 0 := fun hz => hne (by rw [hxy, hz, zero_mul])
  have hy : y ≠ 0 := fun hz => hne (by rw [hxy, hz, mul_zero])
  have hm : σ k g = σ k x * σ k y := by rw [hxy, map_mul]
  have hle := (degree_drop x)
  have hre := (degree_drop y)
  rw [hxy, MvPolynomial.totalDegree_mul_of_isDomain hx hy] at hdeg
  have hbound : n ≤ (σ k x).natDegree + (σ k y).natDegree := by
    rw [← he, hm]
    exact Polynomial.natDegree_mul_le
  rcases hir.isUnit_or_isUnit hm with h | h
  · exact Or.inl (unit_back h (by have := natDegree_eq_zero_of_isUnit h; omega))
  · exact Or.inr (unit_back h (by have := natDegree_eq_zero_of_isUnit h; omega))

end Conjectures.Goldbach.IntegerTotalDegreeAux
open Conjectures.Goldbach.IntegerTotalDegreeAux

theorem Conjectures.Goldbach.AlgfMvpolyIntEqualTotaldegTheorem : (by
  classical
  exact ∀ (k : ℕ), 2 ≤ k → ∀ f : MvPolynomial (Fin k) ℤ,
    1 ≤ f.totalDegree →
    ∃ g h : MvPolynomial (Fin k) ℤ,
      g.totalDegree = f.totalDegree ∧ h.totalDegree = f.totalDegree ∧
      Irreducible g ∧ Irreducible h ∧ g + h = f) := by
  classical
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  intro f hn
  obtain ⟨G,H,hGd,hHd,hG,hH,hs⟩ := poly_split f.totalDegree hn (σ m f) (degree_drop f)
  let g := ι m G
  let h := f - g
  have eg : σ m g = G := retract m G
  have eh : σ m h = H := by unfold h; rw [map_sub, eg, ← hs, add_sub_cancel_left]
  have hg : g.totalDegree ≤ f.totalDegree := (degree_lift m G).trans hGd.le
  have hh : h.totalDegree ≤ f.totalDegree :=
    (MvPolynomial.totalDegree_sub ..).trans (max_le le_rfl hg)
  obtain ⟨hdg,hig⟩ := descend hg (by rwa [eg]) (by rwa [eg])
  obtain ⟨hdh,hih⟩ := descend hh (by rwa [eh]) (by rwa [eh])
  exact ⟨g,h,hdg,hdh,hig,hih,add_sub_cancel g f⟩
