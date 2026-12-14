import Mathlib

namespace Conjectures.PlanarJacobian.RedLinearProjectionSeparatesSheetsAux
noncomputable section
open MvPolynomial

abbrev Plane (R : Type*) [CommSemiring R] := MvPolynomial (Fin 2) R

private lemma sum_two (d : Fin 2 →₀ ℕ) : d.sum (fun _ n => n) = d 0 + d 1 := by
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]

theorem gi_chain (F : Fin 2 → Plane ℂ) (P : Plane ℂ) (i : Fin 2) :
    pderiv i (bind₁ F P) = pderiv i (F 0) * bind₁ F (pderiv 0 P) +
      pderiv i (F 1) * bind₁ F (pderiv 1 P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p j hp => fin_cases j <;> simp [hp] <;> ring

private lemma gi_drop {p : Plane ℂ} {i : Fin 2} (hn : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  classical
  have hb (s : Fin 2 →₀ ℕ) (hs : s ∈ (pderiv i p).support) : s.degree < p.totalDegree := by
    rw [mem_support_iff, coeff_pderiv] at hs
    have h := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hs))
    change (s + Finsupp.single i 1).degree ≤ p.totalDegree at h
    simp only [map_add, Finsupp.degree_single] at h
    omega
  obtain ⟨s, hs⟩ := support_nonempty.mpr hn
  exact (Finset.sup_lt_iff (Nat.zero_lt_of_lt (hb s hs))).mpr hb

theorem gi_injective (F : Fin 2 → Plane ℂ)
    (hJ : IsUnit (pderiv 0 (F 0) * pderiv 1 (F 1) - pderiv 1 (F 0) * pderiv 0 (F 1))) :
    Function.Injective (bind₁ F) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro p h
  induction p using (measure (fun t : Plane ℂ => t.totalDegree)).wf.induction with
  | h p ih =>
    have hh (i : Fin 2) := gi_chain F p i
    simp only [h, map_zero] at hh
    have kh (i : Fin 2) : bind₁ F (pderiv i p) = 0 := by
      apply (mul_eq_zero.mp ?_).resolve_left hJ.ne_zero
      fin_cases i
      · change (_ - _) * bind₁ F (pderiv 0 p) = 0
        linear_combination pderiv 0 (F 1) * hh 1 - pderiv 1 (F 1) * hh 0
      · change (_ - _) * bind₁ F (pderiv 1 p) = 0
        linear_combination pderiv 1 (F 0) * hh 0 - pderiv 0 (F 0) * hh 1
    have hz (i : Fin 2) : pderiv i p = 0 := by
      by_contra hn
      exact hn (ih _ (gi_drop hn) (kh i))
    have he : p = C (p.coeff 0) := by
      ext s
      by_cases hs : s = 0
      · simp [hs]
      · obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hs
        change s i ≠ 0 at hi
        have h := coeff_pderiv (i := i) p (s - Finsupp.single i 1)
        rw [hz, Finsupp.sub_add_single_one_cancel hi] at h
        change (0 : ℂ) = _ at h
        have ha : (((s - Finsupp.single i 1 : Fin 2 →₀ ℕ) i : ℕ) : ℂ) + 1 ≠ 0 := by
          rw [← Nat.cast_succ]
          exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        simp [coeff_C, (mul_eq_zero.mp h.symm).resolve_right ha, Ne.symm hs]
    have hc := congrArg (bind₁ F) he
    have hzC : C (p.coeff 0) = (0 : Plane ℂ) := by simpa [h] using hc.symm
    exact he.trans hzC

theorem bind₁_mem_imageField (F : Fin 2 → Plane ℂ) (p : Plane ℂ) :
    algebraMap (Plane ℂ) (FractionRing (Plane ℂ)) (bind₁ F p) ∈
      IntermediateField.adjoin ℂ
        (Set.range (fun i : Fin 2 => algebraMap (Plane ℂ) (FractionRing (Plane ℂ)) (F i))) := by
  classical
  let K := IntermediateField.adjoin ℂ
    (Set.range (fun i : Fin 2 => algebraMap (Plane ℂ) (FractionRing (Plane ℂ)) (F i)))
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [bind₁_C_right]
    change algebraMap ℂ (FractionRing (Plane ℂ)) c ∈ K
    exact IntermediateField.algebraMap_mem K c
  | add p q hp hq =>
    rw [map_add, map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, bind₁_X_right, map_mul]
    exact mul_mem hp (IntermediateField.subset_adjoin ℂ _ ⟨i, rfl⟩)

private lemma isAlgebraic_of_inj (F : Fin 2 → Plane ℂ) (hinj : Function.Injective (bind₁ F))
    (x : Plane ℂ) :
    IsAlgebraic
      (IntermediateField.adjoin ℂ
        (Set.range (fun i : Fin 2 => algebraMap (Plane ℂ) (FractionRing (Plane ℂ)) (F i))))
      (algebraMap (Plane ℂ) (FractionRing (Plane ℂ)) x) := by
  classical
  let A := Plane ℂ
  let L := FractionRing A
  let K := IntermediateField.adjoin ℂ (Set.range (fun i : Fin 2 => algebraMap A L (F i)))
  let D := max 1 (max (F 0).totalDegree (max (F 1).totalDegree x.totalDegree))
  let m := (3 * D + 2) ^ 2
  let N := 3 * m * D
  let T := Fin m × Fin m × Fin m
  let B := Fin (N + 1) × Fin (N + 1)
  let mon : T → A := fun t => F 0 ^ t.1.1 * F 1 ^ t.2.1.1 * x ^ t.2.2.1
  let poly : (T → ℂ) →ₗ[ℂ] A :=
    { toFun := fun w => ∑ t : T, C (w t) * mon t
      map_add' := fun u v => by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro t _
        rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← smul_eq_C_mul]
        rfl }
  let evB : A →ₗ[ℂ] (B → ℂ) :=
    { toFun := fun p b => p.coeff (Finsupp.single 0 b.1.1 + Finsupp.single 1 b.2.1)
      map_add' := fun p q => by
        ext b
        exact (MvPolynomial.lcoeff ℂ _).map_add p q
      map_smul' := fun c p => by
        ext b
        exact MvPolynomial.coeff_smul _ c p }
  let Ψ : (T → ℂ) →ₗ[ℂ] (B → ℂ) := evB.comp poly
  have hlt : Module.finrank ℂ (B → ℂ) < Module.finrank ℂ (T → ℂ) := by
    rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
      B, T, Fintype.card_prod, Fintype.card_fin]
    have hD1 : 1 ≤ D := le_max_left _ _
    have hm1 : 1 ≤ m := by dsimp only [m]; nlinarith
    have hN1 : N + 1 ≤ (3 * D + 1) * m := by dsimp only [N]; nlinarith
    have hsq : (3 * D + 1) ^ 2 < m := by dsimp only [m]; nlinarith
    have h1 : (N + 1) * (N + 1) ≤ ((3 * D + 1) * m) * ((3 * D + 1) * m) :=
      Nat.mul_le_mul hN1 hN1
    have h2 : ((3 * D + 1) * m) * ((3 * D + 1) * m) = (3 * D + 1) ^ 2 * (m * m) := by ring
    have h3 : (3 * D + 1) ^ 2 * (m * m) < m * (m * m) :=
      Nat.mul_lt_mul_of_pos_right hsq (by nlinarith)
    omega
  have hnotinj : ¬ Function.Injective Ψ := by
    intro h
    have hle := LinearMap.finrank_le_finrank_of_injective h
    omega
  have hexw : ∃ w : T → ℂ, w ≠ 0 ∧ Ψ w = 0 := by
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨w₁, w₂, heq, hne⟩ := hnotinj
    exact ⟨w₁ - w₂, sub_ne_zero.mpr hne, by rw [map_sub, heq, sub_self]⟩
  obtain ⟨w, hw_ne, hΨw⟩ := hexw
  have hdeg_poly : (poly w).totalDegree ≤ N := by
    apply totalDegree_finsetSum_le
    intro t _
    calc (C (w t) * mon t).totalDegree
        ≤ (C (w t)).totalDegree + (mon t).totalDegree := totalDegree_mul _ _
      _ ≤ 0 + ((F 0 ^ t.1.1 * F 1 ^ t.2.1.1).totalDegree + (x ^ t.2.2.1).totalDegree) := by
          rw [totalDegree_C]; exact Nat.add_le_add_left (totalDegree_mul _ _) _
      _ ≤ (F 0 ^ t.1.1).totalDegree + (F 1 ^ t.2.1.1).totalDegree + (x ^ t.2.2.1).totalDegree := by
          rw [zero_add]; exact Nat.add_le_add_right (totalDegree_mul _ _) _
      _ ≤ t.1.1 * (F 0).totalDegree + t.2.1.1 * (F 1).totalDegree + t.2.2.1 * x.totalDegree := by
          exact Nat.add_le_add (Nat.add_le_add (totalDegree_pow _ _) (totalDegree_pow _ _))
            (totalDegree_pow _ _)
      _ ≤ m * D + m * D + m * D := by
          have h0 : (F 0).totalDegree ≤ D :=
            (le_max_left _ _).trans (le_max_right _ _)
          have h1 : (F 1).totalDegree ≤ D :=
            ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
          have h2 : x.totalDegree ≤ D :=
            ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
          exact Nat.add_le_add
            (Nat.add_le_add (Nat.mul_le_mul t.1.2.le h0) (Nat.mul_le_mul t.2.1.2.le h1))
            (Nat.mul_le_mul t.2.2.2.le h2)
      _ = N := by dsimp only [N]; ring
  have hpoly0 : poly w = 0 := by
    ext s
    rw [show (0 : A).coeff s = 0 by simp]
    by_cases hs : s 0 ≤ N ∧ s 1 ≤ N
    · have hs_eq : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
        ext i; fin_cases i <;> simp
      rw [hs_eq]
      have h := congrFun hΨw (⟨s 0, Nat.lt_succ_of_le hs.1⟩, ⟨s 1, Nat.lt_succ_of_le hs.2⟩)
      exact h
    · by_contra hne
      have hle := le_totalDegree (mem_support_iff.mpr hne)
      rw [sum_two] at hle
      omega
  let P : Fin m → A := fun c =>
    ∑ a : Fin m, ∑ b : Fin m, C (w (a, b, c)) * X 0 ^ a.1 * X 1 ^ b.1
  have hsumP : ∑ c : Fin m, bind₁ F (P c) * x ^ c.1 = 0 := by
    rw [← hpoly0]
    dsimp only [poly, mon, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Fintype.sum_prod_type]
    conv_rhs => arg 2; ext a; rw [Fintype.sum_prod_type]
    have hswap : ∀ a : Fin m, ∑ b : Fin m, ∑ c : Fin m,
        C (w (a, b, c)) * (F 0 ^ a.1 * F 1 ^ b.1 * x ^ c.1) =
        ∑ c : Fin m, ∑ b : Fin m, C (w (a, b, c)) * (F 0 ^ a.1 * F 1 ^ b.1 * x ^ c.1) :=
      fun _ => Finset.sum_comm
    simp_rw [hswap]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    simp only [P, map_sum, map_mul, map_pow, bind₁_C_right, bind₁_X_right, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hmon_eq : ∀ (r : ℂ) (a b : ℕ),
      C r * X (0 : Fin 2) ^ a * X (1 : Fin 2) ^ b =
        monomial (Finsupp.single 0 a + Finsupp.single 1 b) r := by
    intro r a b
    rw [C_mul_X_pow_eq_monomial, ← one_mul (X (1 : Fin 2) ^ b), ← C_1,
      C_mul_X_pow_eq_monomial, monomial_mul_monomial, mul_one]
  have hex_c0 : ∃ c₀ : Fin m, P c₀ ≠ 0 := by
    have ⟨t₀, ht₀⟩ : ∃ t₀ : T, w t₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hw_ne (funext h)
    refine ⟨t₀.2.2, fun h0 => ht₀ ?_⟩
    have hcoeff := congrArg (fun p : A => p.coeff (Finsupp.single 0 t₀.1.1 + Finsupp.single 1 t₀.2.1.1)) h0
    rw [show (0 : A).coeff _ = 0 by simp] at hcoeff
    have hval : (P t₀.2.2).coeff (Finsupp.single 0 t₀.1.1 + Finsupp.single 1 t₀.2.1.1) = w t₀ := by
      dsimp only [P]
      rw [coeff_sum, Finset.sum_eq_single t₀.1]
      · rw [coeff_sum, Finset.sum_eq_single t₀.2.1]
        · rw [hmon_eq, coeff_monomial]
          simp
        · intro b _ hb
          rw [hmon_eq, coeff_monomial, ite_eq_right]
          intro heq
          exfalso
          apply hb
          apply Fin.ext
          have h1 := congrArg (fun d : Fin 2 →₀ ℕ => d 1) heq
          simpa using h1
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha
        rw [coeff_sum]
        apply Finset.sum_eq_zero
        intro b _
        rw [hmon_eq, coeff_monomial, ite_eq_right]
        intro heq
        exfalso
        apply ha
        apply Fin.ext
        have h0' := congrArg (fun d : Fin 2 →₀ ℕ => d 0) heq
        simpa using h0'
      · intro h; exact absurd (Finset.mem_univ _) h
    exact hval.symm.trans hcoeff
  obtain ⟨c₀, hc₀⟩ := hex_c0
  let Q : Polynomial K :=
    ∑ c : Fin m, Polynomial.C (⟨algebraMap A L (bind₁ F (P c)), bind₁_mem_imageField F (P c)⟩ : K) *
      Polynomial.X ^ c.1
  refine ⟨Q, ?_, ?_⟩
  · intro hQ0
    have hcoeff := congrArg (fun q : Polynomial K => q.coeff c₀.1) hQ0
    rw [Polynomial.coeff_zero] at hcoeff
    have hval : Q.coeff c₀.1 = ⟨algebraMap A L (bind₁ F (P c₀)), bind₁_mem_imageField F (P c₀)⟩ := by
      change Polynomial.lcoeff K c₀.1 Q = _
      dsimp only [Q]
      rw [map_sum, Finset.sum_eq_single c₀]
      · simp [Polynomial.lcoeff_apply]
      · intro c _ hc
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        rw [ite_eq_right]
        intro h
        exact absurd (Fin.ext h.symm) hc
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hval] at hcoeff
    have hval0 : algebraMap A L (bind₁ F (P c₀)) = 0 := congrArg Subtype.val hcoeff
    have hbind0 : bind₁ F (P c₀) = 0 := IsFractionRing.injective A L (by simpa using hval0)
    exact hc₀ (hinj (by simpa using hbind0))
  · dsimp only [Q]
    rw [map_sum]
    simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    change ∑ c : Fin m, algebraMap A L (bind₁ F (P c)) * algebraMap A L x ^ c.1 = 0
    have h1 : (∑ c : Fin m, algebraMap A L (bind₁ F (P c)) * algebraMap A L x ^ c.1) =
        algebraMap A L (∑ c : Fin m, bind₁ F (P c) * x ^ c.1) := by
      simp only [map_sum, map_mul, map_pow]
    rw [h1, hsumP, map_zero]

theorem finiteDimensional_imageField (F : Fin 2 → Plane ℂ)
    (hinj : Function.Injective (bind₁ F)) :
    FiniteDimensional
      (IntermediateField.adjoin ℂ
        (Set.range (fun i : Fin 2 => algebraMap (Plane ℂ) (FractionRing (Plane ℂ)) (F i))))
      (FractionRing (Plane ℂ)) := by
  classical
  let A := Plane ℂ
  let L := FractionRing A
  let K := IntermediateField.adjoin ℂ (Set.range (fun i : Fin 2 => algebraMap A L (F i)))
  have h1 : IsIntegral K (algebraMap A L (X 0)) := (isAlgebraic_of_inj F hinj (X 0)).isIntegral
  have h2 : IsIntegral K (algebraMap A L (X 1)) := (isAlgebraic_of_inj F hinj (X 1)).isIntegral
  let K' : IntermediateField K L :=
    IntermediateField.adjoin K ({algebraMap A L (X 0), algebraMap A L (X 1)} : Set L)
  have hfin' : FiniteDimensional K K' :=
    IntermediateField.finiteDimensional_adjoin_pair h1 h2
  have htop : K' = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    have hmemA : ∀ r : A, algebraMap A L r ∈ K' := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C c =>
        have h : algebraMap A L (C c) = algebraMap K L (algebraMap ℂ K c) := rfl
        rw [h]
        exact IntermediateField.algebraMap_mem K' _
      | add r₁ r₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
      | mul_X r i hr =>
        rw [map_mul]
        refine mul_mem hr (IntermediateField.subset_adjoin K _ ?_)
        fin_cases i <;> simp
    exact div_mem (hmemA p) (hmemA q)
  exact Module.Finite.equiv
    ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toLinearEquiv


end
end Conjectures.PlanarJacobian.RedLinearProjectionSeparatesSheetsAux
