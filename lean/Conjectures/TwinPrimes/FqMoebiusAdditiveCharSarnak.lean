import Conjectures.TwinPrimes.FqMoebiusConstantTermCosets
import Mathlib.Algebra.Group.AddChar
import Mathlib.Basic.Complex.Basic

namespace FqMoebiusAdditiveCharSarnakAux

open scoped BigOperators

section OverField

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

private noncomputable def polyOf (n : ℕ) (c : Fin n → F) : Polynomial F :=
  Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

private lemma polyOf_coeff_lt (n : ℕ) (c : Fin n → F) {j : ℕ} (hj : j < n) :
    (polyOf n c).coeff j = c ⟨j, hj⟩ := by
  have hsum : (∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff j =
      ∑ i : Fin n, (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff j :=
    map_sum (Polynomial.lcoeff F j) _ _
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

private lemma polyOf_coeff_eq (n : ℕ) (c : Fin n → F) :
    (polyOf n c).coeff n = 1 := by
  have hsum_map : (∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff n =
      ∑ i : Fin n, (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff n :=
    map_sum (Polynomial.lcoeff F n) _ _
  rw [polyOf, Polynomial.coeff_add, Polynomial.coeff_X_pow, hsum_map]
  simp only [↓reduceIte]
  have hsum : (∑ i : Fin n, (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff n) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hne : n ≠ (i : ℕ) := Nat.ne_of_gt i.2
    simp [hne]
  rw [hsum, add_zero]

private lemma polyOf_coeff_gt (n : ℕ) (c : Fin n → F) {j : ℕ} (hj : n < j) :
    (polyOf n c).coeff j = 0 := by
  have hsum_map : (∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff j =
      ∑ i : Fin n, (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff j :=
    map_sum (Polynomial.lcoeff F j) _ _
  rw [polyOf, Polynomial.coeff_add, Polynomial.coeff_X_pow, hsum_map]
  have hne : j ≠ n := Nat.ne_of_gt hj
  simp only [hne, ↓reduceIte, zero_add]
  apply Finset.sum_eq_zero
  intro i _
  have hne' : j ≠ (i : ℕ) := Nat.ne_of_gt (lt_trans i.2 hj)
  simp [hne']

private lemma polyOf_natDegree (n : ℕ) (c : Fin n → F) :
    (polyOf n c).natDegree = n := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    exact polyOf_coeff_gt n c hj
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [polyOf_coeff_eq]
    exact one_ne_zero

private lemma polyOf_monic (n : ℕ) (c : Fin n → F) :
    (polyOf n c).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, polyOf_natDegree, polyOf_coeff_eq]

private lemma polyOf_injective (n : ℕ) : Function.Injective (polyOf n (F := F)) := by
  intro c₁ c₂ h
  funext i
  have hc := congrArg (fun p : Polynomial F => p.coeff (i : ℕ)) h
  rw [polyOf_coeff_lt n c₁ i.2, polyOf_coeff_lt n c₂ i.2] at hc
  exact hc

private noncomputable def monicFinset (n : ℕ) : Finset (Polynomial F) :=
  Finset.univ.image (polyOf n)

private lemma mem_monicFinset {n : ℕ} {f : Polynomial F} :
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

private noncomputable def transEquiv (a : F) : Polynomial F ≃+* Polynomial F :=
  let φ : Polynomial F →+* Polynomial F :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + Polynomial.C a)
  let ψ : Polynomial F →+* Polynomial F :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.X - Polynomial.C a)
  { toFun := φ
    invFun := ψ
    left_inv := fun P => by
      have h : ψ.comp φ = RingHom.id (Polynomial F) := by
        apply Polynomial.ringHom_ext'
        · ext r; simp [φ, ψ]
        · simp [φ, ψ]
      exact congrFun (congrArg DFunLike.coe h) P
    right_inv := fun P => by
      have h : φ.comp ψ = RingHom.id (Polynomial F) := by
        apply Polynomial.ringHom_ext'
        · ext r; simp [φ, ψ]
        · simp [φ, ψ]
      exact congrFun (congrArg DFunLike.coe h) P
    map_mul' := φ.map_mul
    map_add' := φ.map_add }

private lemma transEquiv_eq_comp (a : F) (P : Polynomial F) :
    transEquiv a P = P.comp (Polynomial.X + Polynomial.C a) := by
  change Polynomial.eval₂ Polynomial.C (Polynomial.X + Polynomial.C a) P =
    P.comp (Polynomial.X + Polynomial.C a)
  rw [Polynomial.comp]

private lemma transEquiv_eval_zero (a : F) (P : Polynomial F) :
    (transEquiv a P).eval 0 = P.eval a := by
  rw [transEquiv_eq_comp, Polynomial.eval_comp]
  simp

private lemma transEquiv_monic (a : F) {P : Polynomial F} (hP : P.Monic) :
    (transEquiv a P).Monic := by
  rw [transEquiv_eq_comp]
  exact hP.comp (Polynomial.monic_X_add_C a) (by simp)

private lemma transEquiv_natDegree (a : F) (P : Polynomial F) :
    (transEquiv a P).natDegree = P.natDegree := by
  rw [transEquiv_eq_comp, Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]

private lemma ringEquiv_isUnit_iff (e : Polynomial F ≃+* Polynomial F) (x : Polynomial F) :
    IsUnit (e x) ↔ IsUnit x := by
  constructor
  · intro h
    have h' := h.map e.symm.toMonoidHom
    simpa using h'
  · intro h
    exact h.map e.toMonoidHom

private lemma ringEquiv_associated_iff (e : Polynomial F ≃+* Polynomial F) (x y : Polynomial F) :
    Associated (e x) (e y) ↔ Associated x y := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨Units.map e.symm.toMonoidHom u, ?_⟩
    have h := congrArg e.symm hu
    simpa using h
  · rintro ⟨u, hu⟩
    refine ⟨Units.map e.toMonoidHom u, ?_⟩
    have h := congrArg e hu
    simpa using h

private lemma ringEquiv_irreducible_iff (e : Polynomial F ≃+* Polynomial F) (x : Polynomial F) :
    Irreducible (e x) ↔ Irreducible x := by
  constructor
  · intro h
    refine ⟨fun hu => h.not_isUnit ((ringEquiv_isUnit_iff e x).mpr hu), fun a b hab => ?_⟩
    have hab' : e x = e a * e b := by rw [hab, map_mul]
    rcases h.isUnit_or_isUnit hab' with ha | hb
    · exact Or.inl ((ringEquiv_isUnit_iff e a).mp ha)
    · exact Or.inr ((ringEquiv_isUnit_iff e b).mp hb)
  · intro h
    refine ⟨fun hu => h.not_isUnit ((ringEquiv_isUnit_iff e x).mp hu), fun a b hab => ?_⟩
    have hab' : x = e.symm a * e.symm b := by
      have h1 := congrArg e.symm hab
      simpa using h1
    rcases h.isUnit_or_isUnit hab' with ha | hb
    · left
      have ha' := ha.map e.toMonoidHom
      simpa using ha'
    · right
      have hb' := hb.map e.toMonoidHom
      simpa using hb'

private lemma ringEquiv_squarefree_iff (e : Polynomial F ≃+* Polynomial F) (x : Polynomial F) :
    Squarefree (e x) ↔ Squarefree x := by
  constructor
  · intro h r hr
    have hr' : e r * e r ∣ e x := by
      rcases hr with ⟨q, hq⟩
      exact ⟨e q, by rw [hq, map_mul, map_mul]⟩
    exact (ringEquiv_isUnit_iff e r).mp (h (e r) hr')
  · intro h r hr
    have hr' : e.symm r * e.symm r ∣ x := by
      rcases hr with ⟨q, hq⟩
      refine ⟨e.symm q, ?_⟩
      have h1 := congrArg e.symm hq
      simpa using h1
    have hu := (h (e.symm r) hr').map e.toMonoidHom
    simpa using hu

private lemma moebius_ringEquiv (e : Polynomial F ≃+* Polynomial F) (P : Polynomial F) :
    UniqueFactorizationMonoid.moebius (e P) = UniqueFactorizationMonoid.moebius P := by
  by_cases hsq : Squarefree P
  · have hsq' : Squarefree (e P) := (ringEquiv_squarefree_iff e P).mpr hsq
    rw [hsq.moebius_eq, hsq'.moebius_eq]
    have hP0 : P ≠ 0 := hsq.ne_zero
    have heP0 : e P ≠ 0 := hsq'.ne_zero
    have hrel : Multiset.Rel Associated (UniqueFactorizationMonoid.factors (e P))
        ((UniqueFactorizationMonoid.factors P).map e) := by
      apply UniqueFactorizationMonoid.factors_unique
      · intro q hq
        exact UniqueFactorizationMonoid.irreducible_of_factor q hq
      · intro q hq
        rcases Multiset.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩
        exact (ringEquiv_irreducible_iff e q₀).mpr (UniqueFactorizationMonoid.irreducible_of_factor q₀ hq₀)
      · have hprod1 : Associated (UniqueFactorizationMonoid.factors (e P)).prod (e P) :=
          UniqueFactorizationMonoid.factors_prod heP0
        have hprod2 : Associated ((UniqueFactorizationMonoid.factors P).map e).prod (e P) := by
          rw [← map_multiset_prod]
          exact (ringEquiv_associated_iff e _ _).mpr (UniqueFactorizationMonoid.factors_prod hP0)
        exact hprod1.trans hprod2.symm
    have hcard := Multiset.card_eq_card_of_rel hrel
    rw [Multiset.card_map] at hcard
    rw [hcard]
  · have hnsq' : ¬ Squarefree (e P) := fun h => hsq ((ringEquiv_squarefree_iff e P).mp h)
    rw [UniqueFactorizationMonoid.moebius_of_not_squarefree hsq,
      UniqueFactorizationMonoid.moebius_of_not_squarefree hnsq']

private lemma sum_addChar_eq_zero (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) :
    (∑ x : F, ψ x) = 0 := by
  have hex : ∃ x₀ : F, ψ x₀ ≠ 1 := by
    by_contra hall
    apply hψ
    ext x
    by_contra hne
    exact hall ⟨x, hne⟩
  rcases hex with ⟨x₀, hx₀⟩
  have hshift : ψ x₀ * (∑ x : F, ψ x) = ∑ x : F, ψ x := by
    rw [Finset.mul_sum]
    have heq : (∑ x : F, ψ x₀ * ψ x) = ∑ x : F, ψ (x₀ + x) := by
      apply Finset.sum_congr rfl
      intro x _
      exact (AddChar.map_add_eq_mul ψ x₀ x).symm
    rw [heq]
    exact Equiv.sum_comp (Equiv.addLeft x₀) (fun x => ψ x)
  have hmul0 : (ψ x₀ - 1) * (∑ x : F, ψ x) = 0 := by
    calc
      (ψ x₀ - 1) * (∑ x : F, ψ x) = ψ x₀ * (∑ x : F, ψ x) - ∑ x : F, ψ x := by ring
      _ = 0 := sub_eq_zero.mpr hshift
  exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hx₀)

private lemma main_sarnak (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (n : ℕ) (hn : 2 ≤ n) (a : F) :
    (∑ c : Fin n → F,
      ((UniqueFactorizationMonoid.moebius (polyOf n c) : ℤ) : ℂ) * ψ ((polyOf n c).eval a)) =
      (Fintype.card F : ℂ) := by
  have hcoset := Conjectures.TwinPrimes.FqMoebiusConstantTermCosets F n (by omega)
  dsimp only at hcoset
  have hcoset_monic_nz : ∀ b : F, b ≠ 0 →
      (∑ f ∈ (monicFinset n (F := F)).filter (fun f => f.eval 0 = b),
        UniqueFactorizationMonoid.moebius f) = -1 := by
    intro b hb
    have himg :
        (@Finset.filter (Fin n → F) (fun c : Fin n → F => (polyOf n c).eval 0 = b)
            (Classical.decPred _) Finset.univ).image (polyOf n) =
          (monicFinset n (F := F)).filter (fun f => f.eval 0 = b) := by
      ext f
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, monicFinset]
      constructor
      · rintro ⟨c, hc, rfl⟩; exact ⟨⟨c, rfl⟩, hc⟩
      · rintro ⟨⟨c, rfl⟩, hf⟩; exact ⟨c, hf, rfl⟩
    rw [← himg, Finset.sum_image (fun _ _ _ _ h => polyOf_injective n h)]
    exact hcoset.1 b hb
  have hcoset_monic_z :
      (∑ f ∈ (monicFinset n (F := F)).filter (fun f => f.eval 0 = 0),
        UniqueFactorizationMonoid.moebius f) = (Fintype.card F : ℤ) - 1 := by
    have himg :
        (@Finset.filter (Fin n → F) (fun c : Fin n → F => (polyOf n c).eval 0 = 0)
            (Classical.decPred _) Finset.univ).image (polyOf n) =
          (monicFinset n (F := F)).filter (fun f => f.eval 0 = 0) := by
      ext f
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, monicFinset]
      constructor
      · rintro ⟨c, hc, rfl⟩; exact ⟨⟨c, rfl⟩, hc⟩
      · rintro ⟨⟨c, rfl⟩, hf⟩; exact ⟨c, hf, rfl⟩
    rw [← himg, Finset.sum_image (fun _ _ _ _ h => polyOf_injective n h)]
    exact hcoset.2 hn
  -- Step 1: reindex from Fin n -> F to monicFinset n
  have hstep1 :
      (∑ c : Fin n → F,
        ((UniqueFactorizationMonoid.moebius (polyOf n c) : ℤ) : ℂ) * ψ ((polyOf n c).eval a)) =
      ∑ f ∈ monicFinset n (F := F),
        ((UniqueFactorizationMonoid.moebius f : ℤ) : ℂ) * ψ (f.eval a) := by
    rw [monicFinset, Finset.sum_image (fun _ _ _ _ h => polyOf_injective n h)]
  -- Step 2: translate f |-> transEquiv a f
  have hstep2 :
      (∑ f ∈ monicFinset n (F := F),
        ((UniqueFactorizationMonoid.moebius f : ℤ) : ℂ) * ψ (f.eval a)) =
      ∑ g ∈ monicFinset n (F := F),
        ((UniqueFactorizationMonoid.moebius g : ℤ) : ℂ) * ψ (g.eval 0) := by
    refine Finset.sum_bij (fun f _ => transEquiv a f) ?_ ?_ ?_ ?_
    · intro f hf
      rw [mem_monicFinset] at hf ⊢
      exact ⟨transEquiv_monic a hf.1, (transEquiv_natDegree a f).trans hf.2⟩
    · intro f₁ _ f₂ _ h
      exact (transEquiv a).injective h
    · intro g hg
      refine ⟨(transEquiv a).symm g, ?_, (transEquiv a).apply_symm_apply g⟩
      rw [mem_monicFinset] at hg ⊢
      have hsym : (transEquiv a).symm g = transEquiv (-a) g := by
        change Polynomial.eval₂ Polynomial.C (Polynomial.X - Polynomial.C a) g =
          Polynomial.eval₂ Polynomial.C (Polynomial.X + Polynomial.C (-a)) g
        rw [map_neg, sub_eq_add_neg]
      rw [hsym]
      exact ⟨transEquiv_monic (-a) hg.1, (transEquiv_natDegree (-a) g).trans hg.2⟩
    · intro f _
      rw [moebius_ringEquiv (transEquiv a) f, transEquiv_eval_zero a f]
  -- Step 3: partition by g.eval 0 = b
  have hpart :
      monicFinset n (F := F) =
        Finset.univ.biUnion (fun b : F => (monicFinset n (F := F)).filter (fun g => g.eval 0 = b)) := by
    ext g
    simp
  have hdisj :
      Set.PairwiseDisjoint ((Finset.univ : Finset F) : Set F)
        (fun b : F => (monicFinset n (F := F)).filter (fun g => g.eval 0 = b)) := by
    intro b₁ _ b₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro g h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  rw [hstep1, hstep2, hpart, Finset.sum_biUnion hdisj]
  have hfiber : ∀ b : F,
      (∑ g ∈ (monicFinset n (F := F)).filter (fun g => g.eval 0 = b),
        ((UniqueFactorizationMonoid.moebius g : ℤ) : ℂ) * ψ (g.eval 0)) =
      (((∑ g ∈ (monicFinset n (F := F)).filter (fun g => g.eval 0 = b),
        UniqueFactorizationMonoid.moebius g : ℤ) : ℂ)) * ψ b := by
    intro b
    have hconst :
        (∑ g ∈ (monicFinset n (F := F)).filter (fun g => g.eval 0 = b),
          ((UniqueFactorizationMonoid.moebius g : ℤ) : ℂ) * ψ (g.eval 0)) =
        ∑ g ∈ (monicFinset n (F := F)).filter (fun g => g.eval 0 = b),
          ((UniqueFactorizationMonoid.moebius g : ℤ) : ℂ) * ψ b := by
      apply Finset.sum_congr rfl
      intro g hg
      rw [(Finset.mem_filter.mp hg).2]
    rw [hconst, ← Finset.sum_mul, Int.cast_sum]
  rw [Finset.sum_congr rfl (fun b _ => hfiber b)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
  rw [hcoset_monic_z, AddChar.map_zero_eq_one, mul_one]
  have herase :
      (∑ b ∈ Finset.univ.erase (0 : F),
        (((∑ g ∈ (monicFinset n (F := F)).filter (fun g => g.eval 0 = b),
          UniqueFactorizationMonoid.moebius g : ℤ) : ℂ)) * ψ b) =
      -(∑ b ∈ Finset.univ.erase (0 : F), ψ b) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro b hb
    rw [hcoset_monic_nz b (Finset.mem_erase.mp hb).1]
    simp
  rw [herase]
  have hsum0 : (∑ b : F, ψ b) = 0 := sum_addChar_eq_zero ψ hψ
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), AddChar.map_zero_eq_one] at hsum0
  have hsub : (∑ b ∈ Finset.univ.erase (0 : F), ψ b) = -1 := by
    calc
      (∑ b ∈ Finset.univ.erase (0 : F), ψ b) = (1 + ∑ b ∈ Finset.univ.erase (0 : F), ψ b) - 1 := by ring
      _ = 0 - 1 := by rw [hsum0]
      _ = -1 := by ring
  rw [hsub]
  push_cast
  ring

end OverField

end FqMoebiusAdditiveCharSarnakAux

theorem Conjectures.TwinPrimes.FqMoebiusAdditiveCharSarnak : (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (ψ : AddChar F ℂ), ψ ≠ 1 →
    ∀ (n : ℕ), 2 ≤ n → ∀ a : F,
    let polyOf : (Fin n → F) → Polynomial F := fun c =>
      Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
    let μ : Polynomial F → ℂ := fun P => ((@UniqueFactorizationMonoid.moebius (Polynomial F) _ _ P : ℤ) : ℂ)
    ∑ c : Fin n → F, μ (polyOf c) * ψ ((polyOf c).eval a) = (Fintype.card F : ℂ)) := by
  intro F _ _ _ ψ hψ n hn a
  dsimp only
  exact FqMoebiusAdditiveCharSarnakAux.main_sarnak ψ hψ n hn a
