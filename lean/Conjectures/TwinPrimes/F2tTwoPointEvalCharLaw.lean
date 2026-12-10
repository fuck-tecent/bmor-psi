import Conjectures.TwinPrimes.FqMoebiusConstantTermCosets
import Mathlib.FieldTheory.Finite.Basic

namespace F2tTwoPointEvalCharLawAux

open scoped BigOperators

private noncomputable def polyOf (n : ℕ) (c : Fin n → ZMod 2) : Polynomial (ZMod 2) :=
  Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

private lemma polyOf_coeff_lt (n : ℕ) (c : Fin n → ZMod 2) {j : ℕ} (hj : j < n) :
    (polyOf n c).coeff j = c ⟨j, hj⟩ := by
  have hsum : (∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff j =
      ∑ i : Fin n, (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff j :=
    map_sum (Polynomial.lcoeff (ZMod 2) j) _ _
  rw [polyOf, Polynomial.coeff_add, Polynomial.coeff_X_pow, hsum]
  have hne : j ≠ n := Nat.ne_of_lt hj
  simp only [hne, ↓reduceIte, zero_add]
  rw [Finset.sum_eq_single ⟨j, hj⟩]
  · simp
  · intro b _ hb
    have hbj : j ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
    simp [hbj]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

private lemma polyOf_coeff_eq (n : ℕ) (c : Fin n → ZMod 2) :
    (polyOf n c).coeff n = 1 := by
  have hsum_map : (∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff n =
      ∑ i : Fin n, (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff n :=
    map_sum (Polynomial.lcoeff (ZMod 2) n) _ _
  rw [polyOf, Polynomial.coeff_add, Polynomial.coeff_X_pow, hsum_map]
  simp only [↓reduceIte]
  have hsum : (∑ i : Fin n, (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff n) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hne : n ≠ (i : ℕ) := Nat.ne_of_gt i.2
    simp [hne]
  rw [hsum, add_zero]

private lemma polyOf_coeff_gt (n : ℕ) (c : Fin n → ZMod 2) {j : ℕ} (hj : n < j) :
    (polyOf n c).coeff j = 0 := by
  have hsum_map : (∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff j =
      ∑ i : Fin n, (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff j :=
    map_sum (Polynomial.lcoeff (ZMod 2) j) _ _
  rw [polyOf, Polynomial.coeff_add, Polynomial.coeff_X_pow, hsum_map]
  have hne : j ≠ n := Nat.ne_of_gt hj
  simp only [hne, ↓reduceIte, zero_add]
  apply Finset.sum_eq_zero
  intro i _
  have hne' : j ≠ (i : ℕ) := Nat.ne_of_gt (lt_trans i.2 hj)
  simp [hne']

private lemma polyOf_natDegree (n : ℕ) (c : Fin n → ZMod 2) :
    (polyOf n c).natDegree = n := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    exact polyOf_coeff_gt n c hj
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [polyOf_coeff_eq]
    exact one_ne_zero

private lemma polyOf_monic (n : ℕ) (c : Fin n → ZMod 2) :
    (polyOf n c).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, polyOf_natDegree, polyOf_coeff_eq]

private lemma polyOf_injective (n : ℕ) : Function.Injective (polyOf n) := by
  intro c₁ c₂ h
  funext i
  have hc := congrArg (fun p : Polynomial (ZMod 2) => p.coeff (i : ℕ)) h
  rw [polyOf_coeff_lt n c₁ i.2, polyOf_coeff_lt n c₂ i.2] at hc
  exact hc

private noncomputable def monicFinset (n : ℕ) : Finset (Polynomial (ZMod 2)) :=
  Finset.univ.image (polyOf n)

private lemma mem_monicFinset {n : ℕ} {f : Polynomial (ZMod 2)} :
    f ∈ monicFinset n ↔ f.Monic ∧ f.natDegree = n := by
  constructor
  · intro hf
    rcases Finset.mem_image.mp hf with ⟨c, _, rfl⟩
    exact ⟨polyOf_monic n c, polyOf_natDegree n c⟩
  · rintro ⟨hm, hd⟩
    refine Finset.mem_image.mpr ⟨fun i : Fin n => f.coeff (i : ℕ), Finset.mem_univ _, ?_⟩
    ext j
    rcases lt_trichotomy j n with hj | rfl | hj
    · exact polyOf_coeff_lt n _ hj
    · rw [polyOf_coeff_eq, ← hd, ← Polynomial.leadingCoeff, hm.leadingCoeff]
    · rw [polyOf_coeff_gt n _ hj]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (hd.symm ▸ hj)).symm

private lemma monic_of_mul_monic_left {a b : Polynomial (ZMod 2)}
    (h : (a * b).Monic) (ha : a.Monic) : b.Monic := by
  have hlc := h.leadingCoeff
  rw [Polynomial.leadingCoeff_mul, ha.leadingCoeff, one_mul] at hlc
  exact hlc

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

private noncomputable def transOneHom : Polynomial (ZMod 2) →+* Polynomial (ZMod 2) :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + 1)

private lemma transOneHom_invol (P : Polynomial (ZMod 2)) : transOneHom (transOneHom P) = P := by
  have hC : ∀ a : ZMod 2, transOneHom (Polynomial.C a) = Polynomial.C a := fun a => by
    rw [transOneHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  have hX : transOneHom Polynomial.X = Polynomial.X + 1 := by
    rw [transOneHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  have hX2 : transOneHom (Polynomial.X + 1) = Polynomial.X := by
    rw [map_add, map_one, hX]
    have h2 : (1 : Polynomial (ZMod 2)) + 1 = 0 := by
      rw [← map_one Polynomial.C, ← map_add, zmod2_one_add_one, map_zero]
    rw [add_assoc, h2, add_zero]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, hC, hC, hX, hX2]

private noncomputable def transOne : Polynomial (ZMod 2) ≃+* Polynomial (ZMod 2) :=
  { toFun := transOneHom
    invFun := transOneHom
    left_inv := transOneHom_invol
    right_inv := transOneHom_invol
    map_mul' := transOneHom.map_mul
    map_add' := transOneHom.map_add }

private lemma transOne_eq_comp (P : Polynomial (ZMod 2)) :
    transOne P = P.comp (Polynomial.X + 1) := by
  change Polynomial.eval₂ Polynomial.C (Polynomial.X + 1) P = P.comp (Polynomial.X + 1)
  rw [Polynomial.comp]

private lemma transOne_eval_zero (P : Polynomial (ZMod 2)) :
    (transOne P).eval 0 = P.eval 1 := by
  rw [transOne_eq_comp, Polynomial.eval_comp]
  simp

private lemma transOne_eval_one (P : Polynomial (ZMod 2)) :
    (transOne P).eval 1 = P.eval 0 := by
  rw [transOne_eq_comp, Polynomial.eval_comp]
  simp [zmod2_one_add_one]

private lemma transOne_monic {P : Polynomial (ZMod 2)} (hP : P.Monic) :
    (transOne P).Monic := by
  rw [transOne_eq_comp]
  have hX1 : (Polynomial.X + 1 : Polynomial (ZMod 2)).Monic := by
    simpa [map_one] using Polynomial.monic_X_add_C (1 : ZMod 2)
  have hdeg : (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree ≠ 0 := by
    simpa [map_one] using (show (Polynomial.X + Polynomial.C (1 : ZMod 2)).natDegree ≠ 0 by simp)
  exact hP.comp hX1 hdeg

private lemma transOne_natDegree (P : Polynomial (ZMod 2)) :
    (transOne P).natDegree = P.natDegree := by
  rw [transOne_eq_comp, Polynomial.natDegree_comp]
  have hdeg : (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree = 1 := by
    simpa [map_one] using Polynomial.natDegree_X_add_C (1 : ZMod 2)
  rw [hdeg, mul_one]

private lemma ringEquiv_isUnit_iff (e : Polynomial (ZMod 2) ≃+* Polynomial (ZMod 2))
    (x : Polynomial (ZMod 2)) : IsUnit (e x) ↔ IsUnit x := by
  constructor
  · intro h; simpa using h.map e.symm.toMonoidHom
  · intro h; exact h.map e.toMonoidHom

private lemma ringEquiv_associated_iff (e : Polynomial (ZMod 2) ≃+* Polynomial (ZMod 2))
    (x y : Polynomial (ZMod 2)) : Associated (e x) (e y) ↔ Associated x y := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨Units.map e.symm.toMonoidHom u, ?_⟩
    simpa using congrArg e.symm hu
  · rintro ⟨u, hu⟩
    refine ⟨Units.map e.toMonoidHom u, ?_⟩
    simpa using congrArg e hu

private lemma ringEquiv_irreducible_iff (e : Polynomial (ZMod 2) ≃+* Polynomial (ZMod 2))
    (x : Polynomial (ZMod 2)) : Irreducible (e x) ↔ Irreducible x := by
  constructor
  · intro h
    refine ⟨fun hu => h.not_isUnit ((ringEquiv_isUnit_iff e x).mpr hu), fun a b hab => ?_⟩
    rcases h.isUnit_or_isUnit (by rw [hab, map_mul] : e x = e a * e b) with ha | hb
    · exact Or.inl ((ringEquiv_isUnit_iff e a).mp ha)
    · exact Or.inr ((ringEquiv_isUnit_iff e b).mp hb)
  · intro h
    refine ⟨fun hu => h.not_isUnit ((ringEquiv_isUnit_iff e x).mp hu), fun a b hab => ?_⟩
    rcases h.isUnit_or_isUnit (by simpa using congrArg e.symm hab : x = e.symm a * e.symm b) with ha | hb
    · exact Or.inl (by simpa using ha.map e.toMonoidHom)
    · exact Or.inr (by simpa using hb.map e.toMonoidHom)

private lemma ringEquiv_squarefree_iff (e : Polynomial (ZMod 2) ≃+* Polynomial (ZMod 2))
    (x : Polynomial (ZMod 2)) : Squarefree (e x) ↔ Squarefree x := by
  constructor
  · intro h r hr
    rcases hr with ⟨q, hq⟩
    exact (ringEquiv_isUnit_iff e r).mp (h (e r) ⟨e q, by rw [hq, map_mul, map_mul]⟩)
  · intro h r hr
    rcases hr with ⟨q, hq⟩
    have hr' : e.symm r * e.symm r ∣ x := ⟨e.symm q, by simpa using congrArg e.symm hq⟩
    simpa using (h (e.symm r) hr').map e.toMonoidHom

private lemma moebius_transOne (P : Polynomial (ZMod 2)) :
    UniqueFactorizationMonoid.moebius (transOne P) = UniqueFactorizationMonoid.moebius P := by
  by_cases hsq : Squarefree P
  · have hsq' : Squarefree (transOne P) := (ringEquiv_squarefree_iff transOne P).mpr hsq
    rw [hsq.moebius_eq, hsq'.moebius_eq]
    have hrel : Multiset.Rel Associated (UniqueFactorizationMonoid.factors (transOne P))
        ((UniqueFactorizationMonoid.factors P).map transOne) := by
      apply UniqueFactorizationMonoid.factors_unique
      · intro q hq; exact UniqueFactorizationMonoid.irreducible_of_factor q hq
      · intro q hq
        rcases Multiset.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩
        exact (ringEquiv_irreducible_iff transOne q₀).mpr (UniqueFactorizationMonoid.irreducible_of_factor q₀ hq₀)
      · have h1 := UniqueFactorizationMonoid.factors_prod hsq'.ne_zero
        have h2 : Associated ((UniqueFactorizationMonoid.factors P).map transOne).prod (transOne P) := by
          rw [← map_multiset_prod]
          exact (ringEquiv_associated_iff transOne _ _).mpr (UniqueFactorizationMonoid.factors_prod hsq.ne_zero)
        exact h1.trans h2.symm
    have hcard := Multiset.card_eq_card_of_rel hrel
    rw [Multiset.card_map] at hcard
    rw [hcard]
  · have hnsq' : ¬ Squarefree (transOne P) := fun h => hsq ((ringEquiv_squarefree_iff transOne P).mp h)
    rw [UniqueFactorizationMonoid.moebius_of_not_squarefree hsq,
      UniqueFactorizationMonoid.moebius_of_not_squarefree hnsq']

private noncomputable def N (u v : ZMod 2) (n : ℕ) : ℤ :=
  ∑ f ∈ (monicFinset n).filter (fun f => f.eval 0 = u ∧ f.eval 1 = v),
    UniqueFactorizationMonoid.moebius f

private lemma N_symm (u v : ZMod 2) (n : ℕ) : N u v n = N v u n := by
  rw [N, N]
  refine Finset.sum_bij (fun f _ => transOne f) ?_ ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_filter, mem_monicFinset] at hf ⊢
    exact ⟨⟨transOne_monic hf.1.1, (transOne_natDegree f).trans hf.1.2⟩,
      (transOne_eval_zero f).trans hf.2.2, (transOne_eval_one f).trans hf.2.1⟩
  · intro f₁ _ f₂ _ h
    exact transOne.injective h
  · intro g hg
    refine ⟨transOne g, ?_, by change transOne (transOne g) = g; exact transOne.apply_symm_apply g⟩
    rw [Finset.mem_filter, mem_monicFinset] at hg ⊢
    exact ⟨⟨transOne_monic hg.1.1, (transOne_natDegree g).trans hg.1.2⟩,
      (transOne_eval_zero g).trans hg.2.2, (transOne_eval_one g).trans hg.2.1⟩
  · intro f _
    exact (moebius_transOne f).symm

private lemma isRelPrime_X_of_eval_zero_ne {g : Polynomial (ZMod 2)} (hg : g.eval 0 ≠ 0) :
    IsRelPrime (Polynomial.X : Polynomial (ZMod 2)) g := by
  intro u huX hug
  by_contra hnu
  rcases huX with ⟨v, hv⟩
  have hv_u : IsUnit v := (Polynomial.irreducible_X.isUnit_or_isUnit hv).resolve_left hnu
  rcases hv_u with ⟨u₀, rfl⟩
  have hX_dvd_u : Polynomial.X ∣ u := ⟨(u₀⁻¹ : (Polynomial (ZMod 2))ˣ), by rw [hv, mul_assoc, Units.mul_inv, mul_one]⟩
  have hX_dvd_g : Polynomial.X ∣ g := dvd_trans hX_dvd_u hug
  rcases hX_dvd_g with ⟨q, hq⟩
  apply hg
  rw [hq, Polynomial.eval_mul, Polynomial.eval_X, zero_mul]

private lemma N_zero_succ (v : ZMod 2) (n : ℕ) : N 0 v (n + 1) = -N 1 v n := by
  have hbij :
      N 0 v (n + 1) =
        ∑ g ∈ (monicFinset n).filter (fun g => g.eval 1 = v),
          UniqueFactorizationMonoid.moebius (Polynomial.X * g) := by
    rw [N]
    symm
    refine Finset.sum_bij (fun g _ => Polynomial.X * g) ?_ ?_ ?_ ?_
    · intro g hg
      rw [Finset.mem_filter, mem_monicFinset] at hg ⊢
      refine ⟨⟨Polynomial.monic_X.mul hg.1.1, ?_⟩, ?_, ?_⟩
      · rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hg.1.1.ne_zero, Polynomial.natDegree_X, hg.1.2]
        omega
      · simp
      · simp [hg.2]
    · intro g₁ _ g₂ _ h
      exact mul_left_cancel₀ Polynomial.X_ne_zero h
    · intro f hf
      rw [Finset.mem_filter, mem_monicFinset] at hf
      have hXdvd : Polynomial.X ∣ f := by
        have hsub : Polynomial.X - Polynomial.C (0 : ZMod 2) ∣ f :=
          Polynomial.dvd_iff_isRoot.mpr hf.2.1
        simpa using hsub
      rcases hXdvd with ⟨g, hfg⟩
      have hgm : g.Monic := monic_of_mul_monic_left (hfg ▸ hf.1.1) Polynomial.monic_X
      have hgd : g.natDegree = n := by
        have hm := congrArg Polynomial.natDegree hfg
        rw [hf.1.2, Polynomial.natDegree_mul Polynomial.X_ne_zero hgm.ne_zero, Polynomial.natDegree_X] at hm
        omega
      have hgv : g.eval 1 = v := by
        have h1 := congrArg (Polynomial.eval (1 : ZMod 2)) hfg
        simp only [Polynomial.eval_mul, Polynomial.eval_X, one_mul] at h1
        exact h1.symm.trans hf.2.2
      refine ⟨g, ?_, hfg.symm⟩
      rw [Finset.mem_filter, mem_monicFinset]
      exact ⟨⟨hgm, hgd⟩, hgv⟩
    · intro g _
      rfl
  rw [hbij]
  have hpart :
      (monicFinset n).filter (fun g => g.eval 1 = v) =
        (monicFinset n).filter (fun g => g.eval 0 = 0 ∧ g.eval 1 = v) ∪
          (monicFinset n).filter (fun g => g.eval 0 = 1 ∧ g.eval 1 = v) := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_union]
    rcases zmod2_eq_zero_or_one (g.eval 0) with h | h <;> simp [h]
  have hdisj :
      Disjoint ((monicFinset n).filter (fun g => g.eval 0 = 0 ∧ g.eval 1 = v))
        ((monicFinset n).filter (fun g => g.eval 0 = 1 ∧ g.eval 1 = v)) := by
    rw [Finset.disjoint_left]
    intro g h1 h2
    rw [Finset.mem_filter] at h1 h2
    have h01 : (0 : ZMod 2) = 1 := h1.2.1.symm.trans h2.2.1
    exact zero_ne_one h01
  rw [hpart, Finset.sum_union hdisj]
  have hzero :
      (∑ g ∈ (monicFinset n).filter (fun g => g.eval 0 = 0 ∧ g.eval 1 = v),
        UniqueFactorizationMonoid.moebius (Polynomial.X * g)) = 0 := by
    apply Finset.sum_eq_zero
    intro g hg
    rw [Finset.mem_filter] at hg
    have hXdvd : Polynomial.X ∣ g := by
      have hsub : Polynomial.X - Polynomial.C (0 : ZMod 2) ∣ g :=
        Polynomial.dvd_iff_isRoot.mpr hg.2.1
      simpa using hsub
    apply UniqueFactorizationMonoid.moebius_of_not_squarefree
    intro hsq
    have hX2 : Polynomial.X * Polynomial.X ∣ Polynomial.X * g := mul_dvd_mul_left Polynomial.X hXdvd
    exact Polynomial.irreducible_X.not_isUnit (hsq Polynomial.X hX2)
  have hone :
      (∑ g ∈ (monicFinset n).filter (fun g => g.eval 0 = 1 ∧ g.eval 1 = v),
        UniqueFactorizationMonoid.moebius (Polynomial.X * g)) = -N 1 v n := by
    rw [N, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro g hg
    rw [Finset.mem_filter] at hg
    have hg0 : g.eval 0 ≠ 0 := by rw [hg.2.1]; exact one_ne_zero
    rw [(isRelPrime_X_of_eval_zero_ne hg0).moebius_mul, Polynomial.irreducible_X.moebius_eq]
    ring
  rw [hzero, zero_add, hone]

private lemma row_sum_one {n : ℕ} (hn : 1 ≤ n) : N 1 0 n + N 1 1 n = -1 := by
  have hcoset := Conjectures.TwinPrimes.FqMoebiusConstantTermCosets (ZMod 2) n hn
  dsimp only at hcoset
  have hpart :
      (monicFinset n).filter (fun f => f.eval 0 = 1) =
        (monicFinset n).filter (fun f => f.eval 0 = 1 ∧ f.eval 1 = 0) ∪
          (monicFinset n).filter (fun f => f.eval 0 = 1 ∧ f.eval 1 = 1) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_union]
    rcases zmod2_eq_zero_or_one (f.eval 1) with h | h <;> simp [h]
  have hdisj :
      Disjoint ((monicFinset n).filter (fun f => f.eval 0 = 1 ∧ f.eval 1 = 0))
        ((monicFinset n).filter (fun f => f.eval 0 = 1 ∧ f.eval 1 = 1)) := by
    rw [Finset.disjoint_left]
    intro f h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact zero_ne_one (h1.2.2.symm.trans h2.2.2)
  have hsum : N 1 0 n + N 1 1 n =
      ∑ f ∈ (monicFinset n).filter (fun f => f.eval 0 = 1), UniqueFactorizationMonoid.moebius f := by
    rw [N, N, ← Finset.sum_union hdisj, ← hpart]
  rw [hsum]
  have himg :
      (@Finset.filter (Fin n → ZMod 2) (fun c : Fin n → ZMod 2 => (polyOf n c).eval 0 = 1)
          (Classical.decPred _) Finset.univ).image (polyOf n) =
        (monicFinset n).filter (fun f => f.eval 0 = 1) := by
    ext f
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, monicFinset]
    constructor
    · rintro ⟨c, hc, rfl⟩; exact ⟨⟨c, rfl⟩, hc⟩
    · rintro ⟨⟨c, rfl⟩, hf⟩; exact ⟨c, hf, rfl⟩
  rw [← himg, Finset.sum_image (fun _ _ _ _ h => polyOf_injective n h)]
  exact hcoset.1 1 one_ne_zero

private lemma row_sum_zero {n : ℕ} (hn : 2 ≤ n) : N 0 0 n + N 0 1 n = 1 := by
  have hcoset := Conjectures.TwinPrimes.FqMoebiusConstantTermCosets (ZMod 2) n (by omega)
  dsimp only at hcoset
  have hpart :
      (monicFinset n).filter (fun f => f.eval 0 = 0) =
        (monicFinset n).filter (fun f => f.eval 0 = 0 ∧ f.eval 1 = 0) ∪
          (monicFinset n).filter (fun f => f.eval 0 = 0 ∧ f.eval 1 = 1) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_union]
    rcases zmod2_eq_zero_or_one (f.eval 1) with h | h <;> simp [h]
  have hdisj :
      Disjoint ((monicFinset n).filter (fun f => f.eval 0 = 0 ∧ f.eval 1 = 0))
        ((monicFinset n).filter (fun f => f.eval 0 = 0 ∧ f.eval 1 = 1)) := by
    rw [Finset.disjoint_left]
    intro f h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact zero_ne_one (h1.2.2.symm.trans h2.2.2)
  have hsum : N 0 0 n + N 0 1 n =
      ∑ f ∈ (monicFinset n).filter (fun f => f.eval 0 = 0), UniqueFactorizationMonoid.moebius f := by
    rw [N, N, ← Finset.sum_union hdisj, ← hpart]
  rw [hsum]
  have himg :
      (@Finset.filter (Fin n → ZMod 2) (fun c : Fin n → ZMod 2 => (polyOf n c).eval 0 = 0)
          (Classical.decPred _) Finset.univ).image (polyOf n) =
        (monicFinset n).filter (fun f => f.eval 0 = 0) := by
    ext f
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, monicFinset]
    constructor
    · rintro ⟨c, hc, rfl⟩; exact ⟨⟨c, rfl⟩, hc⟩
    · rintro ⟨⟨c, rfl⟩, hf⟩; exact ⟨c, hf, rfl⟩
  rw [← himg, Finset.sum_image (fun _ _ _ _ h => polyOf_injective n h)]
  have h2 :
      (∑ c ∈ @Finset.filter (Fin n → ZMod 2) (fun c : Fin n → ZMod 2 => (polyOf n c).eval 0 = 0)
          (Classical.decPred _) Finset.univ,
        UniqueFactorizationMonoid.moebius (polyOf n c)) = (Fintype.card (ZMod 2) : ℤ) - 1 := hcoset.2 hn
  have hcard : (Fintype.card (ZMod 2) : ℤ) = 2 := by simp [ZMod.card]
  rw [h2, hcard]
  norm_num

private lemma N_01_one : N 0 1 1 = -1 := by
  rw [N]
  have hset : (monicFinset 1).filter (fun f => f.eval 0 = 0 ∧ f.eval 1 = 1) = {Polynomial.X} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_singleton, mem_monicFinset]
    constructor
    · rintro ⟨⟨hfm, hfd⟩, hf0, _⟩
      have hmem : f ∈ monicFinset 1 := mem_monicFinset.mpr ⟨hfm, hfd⟩
      rcases Finset.mem_image.mp hmem with ⟨c, _, rfl⟩
      have hc0 : c ⟨0, by omega⟩ = 0 := by
        have h := hf0
        rw [← Polynomial.coeff_zero_eq_eval_zero, polyOf_coeff_lt 1 c (by omega)] at h
        exact h
      ext j
      rcases lt_trichotomy j 1 with hj | rfl | hj
      · have hj0 : j = 0 := by omega
        subst hj0
        rw [polyOf_coeff_lt 1 c (by omega), hc0, Polynomial.coeff_X_zero]
      · rw [polyOf_coeff_eq 1 c, Polynomial.coeff_X_one]
      · rw [polyOf_coeff_gt 1 c hj, Polynomial.coeff_X]
        have hne : 1 ≠ j := by omega
        simp [hne]
    · rintro rfl
      exact ⟨⟨Polynomial.monic_X, Polynomial.natDegree_X⟩, by simp, by simp⟩
  rw [hset, Finset.sum_singleton, Polynomial.irreducible_X.moebius_eq]

private lemma N_01_eq : ∀ n : ℕ, 1 ≤ n → N 0 1 n = (n : ℤ) - 2 := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro hm
    by_cases hm0 : m = 0
    · subst hm0
      simpa using N_01_one
    · have hm1 : 1 ≤ m := by omega
      have hrec : N 0 1 (m + 1) = -N 1 1 m := N_zero_succ 1 m
      have hrow : N 1 0 m + N 1 1 m = -1 := row_sum_one hm1
      have hsym : N 1 0 m = N 0 1 m := N_symm 1 0 m
      have hih := ih hm1
      omega

private lemma main_two_point (n : ℕ) (hn : 2 ≤ n) :
    let ψ : ZMod 2 → ℤ := fun x => if x = 0 then 1 else -1
    (∑ c : Fin n → ZMod 2,
      UniqueFactorizationMonoid.moebius (polyOf n c) * ψ ((polyOf n c).eval 0) * ψ ((polyOf n c).eval 1)) =
      -4 * ((n : ℤ) - 2) := by
  intro ψ
  have h1 :
      (∑ c : Fin n → ZMod 2,
        UniqueFactorizationMonoid.moebius (polyOf n c) * ψ ((polyOf n c).eval 0) * ψ ((polyOf n c).eval 1)) =
      ∑ f ∈ monicFinset n,
        UniqueFactorizationMonoid.moebius f * ψ (f.eval 0) * ψ (f.eval 1) := by
    rw [monicFinset, Finset.sum_image (fun _ _ _ _ h => polyOf_injective n h)]
  rw [h1]
  let S00 := (monicFinset n).filter (fun f => f.eval 0 = 0 ∧ f.eval 1 = 0)
  let S01 := (monicFinset n).filter (fun f => f.eval 0 = 0 ∧ f.eval 1 = 1)
  let S10 := (monicFinset n).filter (fun f => f.eval 0 = 1 ∧ f.eval 1 = 0)
  let S11 := (monicFinset n).filter (fun f => f.eval 0 = 1 ∧ f.eval 1 = 1)
  have hpart0 : (monicFinset n).filter (fun f => f.eval 0 = 0) = S00 ∪ S01 := by
    ext f; simp only [S00, S01, Finset.mem_filter, Finset.mem_union]
    rcases zmod2_eq_zero_or_one (f.eval 1) with h | h <;> simp [h]
  have hpart1 : (monicFinset n).filter (fun f => f.eval 0 = 1) = S10 ∪ S11 := by
    ext f; simp only [S10, S11, Finset.mem_filter, Finset.mem_union]
    rcases zmod2_eq_zero_or_one (f.eval 1) with h | h <;> simp [h]
  have hpartAll : monicFinset n =
      (monicFinset n).filter (fun f => f.eval 0 = 0) ∪ (monicFinset n).filter (fun f => f.eval 0 = 1) := by
    ext f; simp only [Finset.mem_filter, Finset.mem_union]
    rcases zmod2_eq_zero_or_one (f.eval 0) with h | h <;> simp [h]
  have hdAll : Disjoint ((monicFinset n).filter (fun f => f.eval 0 = 0))
      ((monicFinset n).filter (fun f => f.eval 0 = 1)) := by
    rw [Finset.disjoint_left]; intro f ha hb; rw [Finset.mem_filter] at ha hb
    exact zero_ne_one (ha.2.symm.trans hb.2)
  have hd0 : Disjoint S00 S01 := by
    rw [Finset.disjoint_left]; intro f ha hb; simp only [S00, S01, Finset.mem_filter] at ha hb
    exact zero_ne_one (ha.2.2.symm.trans hb.2.2)
  have hd1 : Disjoint S10 S11 := by
    rw [Finset.disjoint_left]; intro f ha hb; simp only [S10, S11, Finset.mem_filter] at ha hb
    exact zero_ne_one (ha.2.2.symm.trans hb.2.2)
  rw [hpartAll, Finset.sum_union hdAll, hpart0, Finset.sum_union hd0, hpart1, Finset.sum_union hd1]
  have h00 : (∑ f ∈ S00, UniqueFactorizationMonoid.moebius f * ψ (f.eval 0) * ψ (f.eval 1)) = N 0 0 n := by
    rw [N]
    apply Finset.sum_congr rfl
    intro f hf; simp only [S00, Finset.mem_filter] at hf
    simp [ψ, hf.2.1, hf.2.2]
  have h01 : (∑ f ∈ S01, UniqueFactorizationMonoid.moebius f * ψ (f.eval 0) * ψ (f.eval 1)) = -N 0 1 n := by
    rw [N, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro f hf; simp only [S01, Finset.mem_filter] at hf
    simp [ψ, hf.2.1, hf.2.2]
  have h10 : (∑ f ∈ S10, UniqueFactorizationMonoid.moebius f * ψ (f.eval 0) * ψ (f.eval 1)) = -N 1 0 n := by
    rw [N, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro f hf; simp only [S10, Finset.mem_filter] at hf
    simp [ψ, hf.2.1, hf.2.2]
  have h11 : (∑ f ∈ S11, UniqueFactorizationMonoid.moebius f * ψ (f.eval 0) * ψ (f.eval 1)) = N 1 1 n := by
    rw [N]
    apply Finset.sum_congr rfl
    intro f hf; simp only [S11, Finset.mem_filter] at hf
    simp [ψ, hf.2.1, hf.2.2]
  rw [h00, h01, h10, h11]
  have hN01 : N 0 1 n = (n : ℤ) - 2 := N_01_eq n (by omega)
  have hN10 : N 1 0 n = N 0 1 n := N_symm 1 0 n
  have hR0 : N 0 0 n + N 0 1 n = 1 := row_sum_zero hn
  have hR1 : N 1 0 n + N 1 1 n = -1 := row_sum_one (by omega)
  omega

end F2tTwoPointEvalCharLawAux

theorem Conjectures.TwinPrimes.F2tTwoPointEvalCharLaw : (∀ (n : ℕ), 2 ≤ n →
    let polyOf : (Fin n → ZMod 2) → Polynomial (ZMod 2) := fun c =>
      Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
    let μ : Polynomial (ZMod 2) → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial (ZMod 2)) _ _
    let ψ : ZMod 2 → ℤ := fun x => if x = 0 then 1 else -1
    ∑ c : Fin n → ZMod 2, μ (polyOf c) * ψ ((polyOf c).eval 0) * ψ ((polyOf c).eval 1) = -4 * ((n : ℤ) - 2)) := by
  intro n hn
  dsimp only
  exact F2tTwoPointEvalCharLawAux.main_two_point n hn
