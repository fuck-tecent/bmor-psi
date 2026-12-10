import Conjectures.TwinPrimes.FqMoebiusAdditiveCharSarnak

namespace FqLiouvilleAdditiveCharSqrtAux

open scoped BigOperators

section OverField

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

private noncomputable def polyOf (m : ℕ) (c : Fin m → F) : Polynomial F :=
  Polynomial.X ^ m + ∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

private lemma polyOf_coeff_lt (m : ℕ) (c : Fin m → F) {j : ℕ} (hj : j < m) :
    (polyOf m c).coeff j = c ⟨j, hj⟩ := by
  have hsum : (∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff j =
      ∑ i : Fin m, (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff j :=
    map_sum (Polynomial.lcoeff F j) _ _
  rw [polyOf, Polynomial.coeff_add, Polynomial.coeff_X_pow, hsum]
  have hne : j ≠ m := Nat.ne_of_lt hj
  simp only [hne, ↓reduceIte, zero_add]
  rw [Finset.sum_eq_single ⟨j, hj⟩]
  · simp
  · intro b _ hb
    have hbj : j ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
    simp [hbj]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

private lemma polyOf_coeff_eq (m : ℕ) (c : Fin m → F) :
    (polyOf m c).coeff m = 1 := by
  have hsum_map : (∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff m =
      ∑ i : Fin m, (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff m :=
    map_sum (Polynomial.lcoeff F m) _ _
  rw [polyOf, Polynomial.coeff_add, Polynomial.coeff_X_pow, hsum_map]
  simp only [↓reduceIte]
  have hsum : (∑ i : Fin m, (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff m) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hne : m ≠ (i : ℕ) := Nat.ne_of_gt i.2
    simp [hne]
  rw [hsum, add_zero]

private lemma polyOf_coeff_gt (m : ℕ) (c : Fin m → F) {j : ℕ} (hj : m < j) :
    (polyOf m c).coeff j = 0 := by
  have hsum_map : (∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff j =
      ∑ i : Fin m, (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff j :=
    map_sum (Polynomial.lcoeff F j) _ _
  rw [polyOf, Polynomial.coeff_add, Polynomial.coeff_X_pow, hsum_map]
  have hne : j ≠ m := Nat.ne_of_gt hj
  simp only [hne, ↓reduceIte, zero_add]
  apply Finset.sum_eq_zero
  intro i _
  have hne' : j ≠ (i : ℕ) := Nat.ne_of_gt (lt_trans i.2 hj)
  simp [hne']

private lemma polyOf_natDegree (m : ℕ) (c : Fin m → F) :
    (polyOf m c).natDegree = m := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    exact polyOf_coeff_gt m c hj
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [polyOf_coeff_eq]
    exact one_ne_zero

private lemma polyOf_monic (m : ℕ) (c : Fin m → F) :
    (polyOf m c).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, polyOf_natDegree, polyOf_coeff_eq]

private lemma polyOf_injective (m : ℕ) : Function.Injective (polyOf m (F := F)) := by
  intro c₁ c₂ h
  funext i
  have hc := congrArg (fun p : Polynomial F => p.coeff (i : ℕ)) h
  rw [polyOf_coeff_lt m c₁ i.2, polyOf_coeff_lt m c₂ i.2] at hc
  exact hc

private noncomputable def monicFinset (m : ℕ) : Finset (Polynomial F) :=
  Finset.univ.image (polyOf m)

private lemma mem_monicFinset {m : ℕ} {f : Polynomial F} :
    f ∈ monicFinset m ↔ f.Monic ∧ f.natDegree = m := by
  constructor
  · intro hf
    rcases Finset.mem_image.mp hf with ⟨c, _, rfl⟩
    exact ⟨polyOf_monic m c, polyOf_natDegree m c⟩
  · rintro ⟨hm, hd⟩
    refine Finset.mem_image.mpr ⟨fun i : Fin m => f.coeff (i : ℕ), Finset.mem_univ _, ?_⟩
    ext j
    rcases lt_trichotomy j m with hj | rfl | hj
    · exact polyOf_coeff_lt m _ hj
    · rw [polyOf_coeff_eq, ← hd, ← Polynomial.leadingCoeff, hm.leadingCoeff]
    · rw [polyOf_coeff_gt m _ hj]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (hd.symm ▸ hj)).symm

private lemma monicFinset_zero : (monicFinset 0 : Finset (Polynomial F)) = {1} := by
  ext f
  simp only [mem_monicFinset, Finset.mem_singleton]
  constructor
  · rintro ⟨hm, hd⟩
    have h0 : f.coeff 0 = 1 := by rw [← hd]; exact hm.leadingCoeff
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd, h0, map_one]
  · rintro rfl
    exact ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩

private lemma monicFinset_one :
    (monicFinset 1 : Finset (Polynomial F)) = Finset.univ.image (fun b : F => Polynomial.X + Polynomial.C b) := by
  ext f
  simp only [mem_monicFinset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hm, hd⟩
    refine ⟨f.coeff 0, ?_⟩
    ext j
    rcases lt_trichotomy j 1 with hj | rfl | hj
    · have hj0 : j = 0 := by omega
      subst hj0; simp
    · rw [← hd, ← Polynomial.leadingCoeff, hm.leadingCoeff]
      simp [hd]
    · simp only [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
      have h1 : 1 ≠ j := by omega
      have h0 : j ≠ 0 := by omega
      simp [h1, h0, (Polynomial.coeff_eq_zero_of_natDegree_lt (hd.symm ▸ hj)).symm]
  · rintro ⟨b, rfl⟩
    exact ⟨Polynomial.monic_X_add_C b, Polynomial.natDegree_X_add_C b⟩

private lemma card_monicFinset (m : ℕ) :
    (monicFinset m (F := F)).card = (Fintype.card F) ^ m := by
  rw [monicFinset, Finset.card_image_of_injective _ (polyOf_injective m)]
  simp

private lemma polyOf_eval_split {m : ℕ} (hm : 1 ≤ m) (c : Fin m → F) (a : F) :
    (polyOf m c).eval a =
      c ⟨0, by omega⟩ +
        (a ^ m + ∑ j : Fin (m - 1), c ⟨(j : ℕ) + 1, by omega⟩ * a ^ ((j : ℕ) + 1)) := by
  have hev_sum :
      (∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).eval a =
        ∑ i : Fin m, (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).eval a :=
    map_sum (Polynomial.evalRingHom a) _ _
  rw [polyOf, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, hev_sum]
  have hsum :
      (∑ i : Fin m, (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).eval a) =
        c ⟨0, by omega⟩ + ∑ j : Fin (m - 1), c ⟨(j : ℕ) + 1, by omega⟩ * a ^ ((j : ℕ) + 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin m))]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      pow_zero, mul_one]
    congr 1
    symm
    refine Finset.sum_bij (fun j _ => ⟨(j : ℕ) + 1, by omega⟩) ?_ ?_ ?_ ?_
    · intro j _
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only at hval
      omega
    · intro j₁ _ j₂ _ h
      have hval := congrArg Fin.val h
      dsimp only at hval
      exact Fin.ext (by omega)
    · intro i hi
      rw [Finset.mem_erase] at hi
      have hi0 : (i : ℕ) ≠ 0 := fun h => hi.1 (Fin.ext h)
      refine ⟨⟨(i : ℕ) - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    · intro j _
      rfl
  rw [hsum]
  ring

private lemma card_monicFinset_eval_at {m : ℕ} (hm : 1 ≤ m) (a b : F) :
    ((monicFinset m (F := F)).filter (fun f => f.eval a = b)).card = (Fintype.card F) ^ (m - 1) := by
  let g : (Fin (m - 1) → F) → Polynomial F := fun v =>
    polyOf m (fun i : Fin m =>
      if h : (i : ℕ) = 0 then b - (a ^ m + ∑ j : Fin (m - 1), v j * a ^ ((j : ℕ) + 1))
      else v ⟨(i : ℕ) - 1, by omega⟩)
  have hg_inj : Function.Injective g := by
    intro v₁ v₂ hv
    have hfun := polyOf_injective m hv
    funext j
    have hval := congrFun hfun ⟨(j : ℕ) + 1, by omega⟩
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel] at hval
    exact hval
  have himg : Finset.univ.image g = (monicFinset m).filter (fun f => f.eval a = b) := by
    ext f
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, mem_monicFinset]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨⟨polyOf_monic m _, polyOf_natDegree m _⟩, ?_⟩
      rw [polyOf_eval_split hm]
      simp only [↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
      ring
    · rintro ⟨⟨hfm, hfd⟩, hev⟩
      refine ⟨fun j : Fin (m - 1) => f.coeff ((j : ℕ) + 1), ?_⟩
      have hf : f ∈ monicFinset m := mem_monicFinset.mpr ⟨hfm, hfd⟩
      rcases Finset.mem_image.mp hf with ⟨c, _, rfl⟩
      have hev' := hev
      rw [polyOf_eval_split hm] at hev'
      apply congrArg (polyOf m)
      funext i
      by_cases hi : (i : ℕ) = 0
      · simp only [hi, ↓reduceDIte]
        have hsum_eq :
            (∑ j : Fin (m - 1), (polyOf m c).coeff ((j : ℕ) + 1) * a ^ ((j : ℕ) + 1)) =
              ∑ j : Fin (m - 1), c ⟨(j : ℕ) + 1, by omega⟩ * a ^ ((j : ℕ) + 1) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [polyOf_coeff_lt m c (by omega)]
        rw [hsum_eq]
        have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
        rw [hi0]
        exact sub_eq_of_eq_add hev'.symm
      · simp only [hi, ↓reduceDIte]
        have hlt : (i : ℕ) - 1 + 1 < m := by omega
        rw [polyOf_coeff_lt m c hlt]
        exact congrArg c (Fin.ext (by dsimp; omega))
  rw [← himg, Finset.card_image_of_injective _ hg_inj]
  simp

private lemma card_monicFinset_eval_at_ne {m : ℕ} (hm : 1 ≤ m) (a : F) :
    ((monicFinset m (F := F)).filter (fun f => f.eval a ≠ 0)).card =
      (Fintype.card F - 1) * (Fintype.card F) ^ (m - 1) := by
  have hunion :
      (monicFinset m (F := F)).filter (fun f => f.eval a = 0) ∪
        (monicFinset m (F := F)).filter (fun f => f.eval a ≠ 0) = monicFinset m := by
    ext f
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases h : f.eval a = 0 <;> simp [h]
  have hdisj : Disjoint ((monicFinset m (F := F)).filter (fun f => f.eval a = 0))
      ((monicFinset m (F := F)).filter (fun f => f.eval a ≠ 0)) := by
    rw [Finset.disjoint_left]
    intro f h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact h2.2 h1.2
  have hadd : ((monicFinset m (F := F)).filter (fun f => f.eval a = 0)).card +
      ((monicFinset m (F := F)).filter (fun f => f.eval a ≠ 0)).card = (monicFinset m (F := F)).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  rw [card_monicFinset_eval_at hm a 0, card_monicFinset] at hadd
  have hpow : (Fintype.card F) ^ m = Fintype.card F * (Fintype.card F) ^ (m - 1) := by
    have hm1 : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm1, pow_succ']
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hmul : (Fintype.card F - 1) * (Fintype.card F) ^ (m - 1) + (Fintype.card F) ^ (m - 1) =
      Fintype.card F * (Fintype.card F) ^ (m - 1) := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel]
    exact Nat.le_mul_of_pos_left _ hq
  omega

private lemma monic_of_mul_monic_left {a b : Polynomial F} (h : (a * b).Monic) (ha : a.Monic) :
    b.Monic := by
  have hlc := h.leadingCoeff
  rw [Polynomial.leadingCoeff_mul, ha.leadingCoeff, one_mul] at hlc
  exact hlc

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

private lemma mulShift_ne_one (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) {c : F} (hc : c ≠ 0) :
    ψ.mulShift c ≠ 1 := by
  intro heq
  apply hψ
  ext x
  have h := congrArg (fun χ : AddChar F ℂ => χ (c⁻¹ * x)) heq
  simp only [AddChar.mulShift_apply, AddChar.one_apply] at h
  have hmul : c * (c⁻¹ * x) = x := by rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  rw [hmul] at h
  exact h

private lemma sum_moebius_monic_eq_zero {k : ℕ} (hk : 2 ≤ k) :
    (∑ G ∈ monicFinset k (F := F), (UniqueFactorizationMonoid.moebius G : ℂ)) = 0 := by
  have hcoset := Conjectures.TwinPrimes.FqMoebiusConstantTermCosets F k (by omega)
  dsimp only at hcoset
  have hpart :
      monicFinset k (F := F) =
        Finset.univ.biUnion (fun b : F => (monicFinset k (F := F)).filter (fun G => G.eval 0 = b)) := by
    ext G; simp
  have hdisj :
      Set.PairwiseDisjoint ((Finset.univ : Finset F) : Set F)
        (fun b : F => (monicFinset k (F := F)).filter (fun G => G.eval 0 = b)) := by
    intro b₁ _ b₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro G h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  have hz : (∑ G ∈ monicFinset k (F := F), UniqueFactorizationMonoid.moebius G) = 0 := by
    rw [hpart, Finset.sum_biUnion hdisj, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
    have h0 :
        (∑ G ∈ (monicFinset k (F := F)).filter (fun G => G.eval 0 = 0),
          UniqueFactorizationMonoid.moebius G) = (Fintype.card F : ℤ) - 1 := by
      have himg :
          (@Finset.filter (Fin k → F) (fun c : Fin k → F => (polyOf k c).eval 0 = 0)
              (Classical.decPred _) Finset.univ).image (polyOf k) =
            (monicFinset k (F := F)).filter (fun G => G.eval 0 = 0) := by
        ext G
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, monicFinset]
        constructor
        · rintro ⟨c, hc, rfl⟩; exact ⟨⟨c, rfl⟩, hc⟩
        · rintro ⟨⟨c, rfl⟩, hG⟩; exact ⟨c, hG, rfl⟩
      rw [← himg, Finset.sum_image (fun _ _ _ _ h => polyOf_injective k h)]
      exact hcoset.2 hk
    have hnz : ∀ b ∈ Finset.univ.erase (0 : F),
        (∑ G ∈ (monicFinset k (F := F)).filter (fun G => G.eval 0 = b),
          UniqueFactorizationMonoid.moebius G) = -1 := by
      intro b hb
      have himg :
          (@Finset.filter (Fin k → F) (fun c : Fin k → F => (polyOf k c).eval 0 = b)
              (Classical.decPred _) Finset.univ).image (polyOf k) =
            (monicFinset k (F := F)).filter (fun G => G.eval 0 = b) := by
        ext G
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, monicFinset]
        constructor
        · rintro ⟨c, hc, rfl⟩; exact ⟨⟨c, rfl⟩, hc⟩
        · rintro ⟨⟨c, rfl⟩, hG⟩; exact ⟨c, hG, rfl⟩
      rw [← himg, Finset.sum_image (fun _ _ _ _ h => polyOf_injective k h)]
      exact hcoset.1 b (Finset.mem_erase.mp hb).1
    rw [h0, Finset.sum_congr rfl hnz, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, nsmul_eq_mul]
    have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
    have hcast : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 := by omega
    rw [hcast]
    ring
  rw [← Int.cast_sum, hz, Int.cast_zero]

private lemma sum_moebius_monic_one :
    (∑ G ∈ monicFinset 1 (F := F), (UniqueFactorizationMonoid.moebius G : ℂ)) = -(Fintype.card F : ℂ) := by
  have hinj : Function.Injective (fun b : F => Polynomial.X + Polynomial.C b) := by
    intro b₁ b₂ h
    have hc := congrArg (fun p : Polynomial F => p.coeff 0) h
    simpa using hc
  rw [monicFinset_one, Finset.sum_image (fun _ _ _ _ h => hinj h)]
  have heach : ∀ b : F, (UniqueFactorizationMonoid.moebius (Polynomial.X + Polynomial.C b) : ℂ) = -1 := by
    intro b
    have hirr : Irreducible (Polynomial.X + Polynomial.C b) := by
      have h1 : Polynomial.X + Polynomial.C b = Polynomial.X - Polynomial.C (-b) := by
        rw [map_neg, sub_neg_eq_add]
      rw [h1]
      exact Polynomial.irreducible_X_sub_C (-b)
    rw [hirr.moebius_eq]
    simp
  simp [heach]

private lemma inner_sum_eq_one (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (a c : F) (hc : c ≠ 0) :
    (∑ G ∈ monicFinset 1 (F := F), (UniqueFactorizationMonoid.moebius G : ℂ) * ψ (c * G.eval a)) = 0 := by
  have hinj : Function.Injective (fun b : F => Polynomial.X + Polynomial.C b) := by
    intro b₁ b₂ h
    have hc0 := congrArg (fun p : Polynomial F => p.coeff 0) h
    simpa using hc0
  rw [monicFinset_one, Finset.sum_image (fun _ _ _ _ h => hinj h)]
  have heach : ∀ b : F,
      (UniqueFactorizationMonoid.moebius (Polynomial.X + Polynomial.C b) : ℂ) *
          ψ (c * (Polynomial.X + Polynomial.C b).eval a) =
        -(ψ.mulShift c) (a + b) := by
    intro b
    have hirr : Irreducible (Polynomial.X + Polynomial.C b) := by
      have h1 : Polynomial.X + Polynomial.C b = Polynomial.X - Polynomial.C (-b) := by
        rw [map_neg, sub_neg_eq_add]
      rw [h1]
      exact Polynomial.irreducible_X_sub_C (-b)
    rw [hirr.moebius_eq]
    simp [AddChar.mulShift_apply]
  rw [Finset.sum_congr rfl (fun b _ => heach b), Finset.sum_neg_distrib]
  have hshift : (∑ x : F, (ψ.mulShift c) (a + x)) = ∑ x : F, (ψ.mulShift c) x :=
    Equiv.sum_comp (Equiv.addLeft a) (fun x => (ψ.mulShift c) x)
  rw [hshift, sum_addChar_eq_zero (ψ.mulShift c) (mulShift_ne_one ψ hψ hc), neg_zero]

private lemma inner_sum_ge_two (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (a c : F) (hc : c ≠ 0)
    {k : ℕ} (hk : 2 ≤ k) :
    (∑ G ∈ monicFinset k (F := F), (UniqueFactorizationMonoid.moebius G : ℂ) * ψ (c * G.eval a)) =
      (Fintype.card F : ℂ) := by
  have hsarnak := Conjectures.TwinPrimes.FqMoebiusAdditiveCharSarnak F (ψ.mulShift c)
    (mulShift_ne_one ψ hψ hc) k hk a
  dsimp only at hsarnak
  rw [monicFinset, Finset.sum_image (fun _ _ _ _ h => polyOf_injective k h)]
  exact hsarnak

private noncomputable def lam (P : Polynomial F) : ℂ :=
  ((∑ m ∈ Finset.range (P.natDegree / 2 + 1),
    ∑ c ∈ @Finset.filter (Fin m → F) (fun c : Fin m → F => (polyOf m c) ^ 2 ∣ P)
        (Classical.decPred _) Finset.univ,
      UniqueFactorizationMonoid.moebius (P / (polyOf m c) ^ 2) : ℤ) : ℂ)

private lemma sum_lam_psi_expand (ψ : AddChar F ℂ) (n : ℕ) (a : F) :
    (∑ c : Fin n → F, lam (polyOf n c) * ψ ((polyOf n c).eval a)) =
      ∑ m ∈ Finset.range (n / 2 + 1),
        ∑ d ∈ monicFinset m (F := F),
          ∑ G ∈ monicFinset (n - 2 * m) (F := F),
            (UniqueFactorizationMonoid.moebius G : ℂ) * ψ ((d.eval a) ^ 2 * G.eval a) := by
  classical
  have h1 :
      (∑ c : Fin n → F, lam (polyOf n c) * ψ ((polyOf n c).eval a)) =
      ∑ P ∈ monicFinset n (F := F), lam P * ψ (P.eval a) := by
    rw [monicFinset, Finset.sum_image (fun _ _ _ _ h => polyOf_injective n h)]
  rw [h1]
  have hlam_rew : ∀ P ∈ monicFinset n (F := F),
      lam P * ψ (P.eval a) =
        ∑ m ∈ Finset.range (n / 2 + 1),
          ∑ d ∈ (monicFinset m (F := F)).filter (fun d => d ^ 2 ∣ P),
            (UniqueFactorizationMonoid.moebius (P / d ^ 2) : ℂ) * ψ (P.eval a) := by
    intro P hP
    have hdeg : P.natDegree = n := (mem_monicFinset.mp hP).2
    rw [lam, hdeg, Int.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    rw [Int.cast_sum, Finset.sum_mul]
    have himg :
        (@Finset.filter (Fin m → F) (fun c : Fin m → F => (polyOf m c) ^ 2 ∣ P)
            (Classical.decPred _) Finset.univ).image (polyOf m) =
          (monicFinset m (F := F)).filter (fun d => d ^ 2 ∣ P) := by
      ext d
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, monicFinset]
      constructor
      · rintro ⟨c, hc, rfl⟩; exact ⟨⟨c, rfl⟩, hc⟩
      · rintro ⟨⟨c, rfl⟩, hd⟩; exact ⟨c, hd, rfl⟩
    rw [← himg, Finset.sum_image (fun _ _ _ _ h => polyOf_injective m h)]
  rw [Finset.sum_congr rfl hlam_rew]
  let T₁ : Finset (Σ P : Polynomial F, Σ m : ℕ, Polynomial F) :=
    (monicFinset n (F := F)).sigma (fun P =>
      (Finset.range (n / 2 + 1)).sigma (fun m =>
        (monicFinset m (F := F)).filter (fun d => d ^ 2 ∣ P)))
  let T₂ : Finset (Σ m : ℕ, Σ d : Polynomial F, Polynomial F) :=
    (Finset.range (n / 2 + 1)).sigma (fun m =>
      (monicFinset m (F := F)).sigma (fun d => monicFinset (n - 2 * m) (F := F)))
  have hL :
      (∑ P ∈ monicFinset n (F := F),
        ∑ m ∈ Finset.range (n / 2 + 1),
          ∑ d ∈ (monicFinset m (F := F)).filter (fun d => d ^ 2 ∣ P),
            (UniqueFactorizationMonoid.moebius (P / d ^ 2) : ℂ) * ψ (P.eval a)) =
        ∑ x ∈ T₁, (UniqueFactorizationMonoid.moebius (x.1 / x.2.2 ^ 2) : ℂ) * ψ (x.1.eval a) := by
    simp only [T₁, Finset.sum_sigma']
  have hR :
      (∑ m ∈ Finset.range (n / 2 + 1),
        ∑ d ∈ monicFinset m (F := F),
          ∑ G ∈ monicFinset (n - 2 * m) (F := F),
            (UniqueFactorizationMonoid.moebius G : ℂ) * ψ ((d.eval a) ^ 2 * G.eval a)) =
        ∑ y ∈ T₂, (UniqueFactorizationMonoid.moebius y.2.2 : ℂ) * ψ ((y.2.1.eval a) ^ 2 * y.2.2.eval a) := by
    simp only [T₂, Finset.sum_sigma']
  rw [hL, hR]
  symm
  refine Finset.sum_bij (fun y _ => ⟨y.2.1 ^ 2 * y.2.2, ⟨y.1, y.2.1⟩⟩) ?_ ?_ ?_ ?_
  · rintro ⟨m, ⟨d, G⟩⟩ hy
    simp only [T₁, T₂, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, mem_monicFinset] at hy ⊢
    rcases hy with ⟨hm, ⟨hdm, hdd⟩, ⟨hGm, hGd⟩⟩
    have hmul_m : (d ^ 2 * G).Monic := (hdm.pow 2).mul hGm
    have hmul_d : (d ^ 2 * G).natDegree = n := by
      rw [Polynomial.natDegree_mul (pow_ne_zero 2 hdm.ne_zero) hGm.ne_zero,
        pow_two, Polynomial.natDegree_mul hdm.ne_zero hdm.ne_zero, hdd, hGd]
      omega
    exact ⟨⟨hmul_m, hmul_d⟩, hm, ⟨hdm, hdd⟩, dvd_mul_right (d ^ 2) G⟩
  · rintro ⟨m₁, ⟨d₁, G₁⟩⟩ h₁ ⟨m₂, ⟨d₂, G₂⟩⟩ h₂ heq
    simp only [T₂, Finset.mem_sigma, Finset.mem_range, mem_monicFinset] at h₁ h₂
    have hP : d₁ ^ 2 * G₁ = d₂ ^ 2 * G₂ := congrArg Sigma.fst heq
    have hsnd : (⟨m₁, d₁⟩ : Σ _ : ℕ, Polynomial F) = ⟨m₂, d₂⟩ :=
      eq_of_heq (by
        have := congrArg Sigma.snd heq
        simpa using this)
    have hm : m₁ = m₂ := congrArg Sigma.fst hsnd
    have hd : d₁ = d₂ := congrArg Sigma.snd hsnd
    subst hm
    subst hd
    have hG : G₁ = G₂ := mul_left_cancel₀ (pow_ne_zero 2 h₁.2.1.1.ne_zero) hP
    subst hG
    rfl
  · rintro ⟨P, ⟨m, d⟩⟩ hx
    simp only [T₁, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, mem_monicFinset] at hx
    rcases hx with ⟨⟨hPm, hPd⟩, hm, ⟨hdm, hdd⟩, ⟨G, hPG⟩⟩
    have hGm : G.Monic := monic_of_mul_monic_left (hPG ▸ hPm) (hdm.pow 2)
    have hGd : G.natDegree = n - 2 * m := by
      have hdeg := congrArg Polynomial.natDegree hPG
      rw [hPd, Polynomial.natDegree_mul (pow_ne_zero 2 hdm.ne_zero) hGm.ne_zero,
        pow_two, Polynomial.natDegree_mul hdm.ne_zero hdm.ne_zero, hdd] at hdeg
      omega
    refine ⟨⟨m, ⟨d, G⟩⟩, ?_, ?_⟩
    · simp only [T₂, Finset.mem_sigma, Finset.mem_range, mem_monicFinset]
      exact ⟨hm, ⟨hdm, hdd⟩, ⟨hGm, hGd⟩⟩
    · exact Sigma.ext hPG.symm (heq_of_eq rfl)
  · rintro ⟨m, ⟨d, G⟩⟩ hy
    simp only [T₂, Finset.mem_sigma, Finset.mem_range, mem_monicFinset] at hy
    have hd0 : d ^ 2 ≠ 0 := pow_ne_zero 2 hy.2.1.1.ne_zero
    rw [mul_div_cancel_left₀ G hd0, Polynomial.eval_mul, Polynomial.eval_pow]

private lemma sum_ge_two_layer (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (a : F) {m k : ℕ} (hk : 2 ≤ k) :
    (∑ d ∈ monicFinset m (F := F),
      ∑ G ∈ monicFinset k (F := F),
        (UniqueFactorizationMonoid.moebius G : ℂ) * ψ ((d.eval a) ^ 2 * G.eval a)) =
      if m = 0 then (Fintype.card F : ℂ)
      else ((Fintype.card F : ℂ) - 1) * (Fintype.card F : ℂ) ^ m := by
  have hpart :
      monicFinset m (F := F) =
        (monicFinset m (F := F)).filter (fun d => d.eval a = 0) ∪
          (monicFinset m (F := F)).filter (fun d => d.eval a ≠ 0) := by
    ext d; simp only [Finset.mem_union, Finset.mem_filter]
    by_cases h : d.eval a = 0 <;> simp [h]
  have hdisj : Disjoint ((monicFinset m (F := F)).filter (fun d => d.eval a = 0))
      ((monicFinset m (F := F)).filter (fun d => d.eval a ≠ 0)) := by
    rw [Finset.disjoint_left]; intro d h1 h2; rw [Finset.mem_filter] at h1 h2; exact h2.2 h1.2
  rw [hpart, Finset.sum_union hdisj]
  have hz :
      (∑ d ∈ (monicFinset m (F := F)).filter (fun d => d.eval a = 0),
        ∑ G ∈ monicFinset k (F := F),
          (UniqueFactorizationMonoid.moebius G : ℂ) * ψ ((d.eval a) ^ 2 * G.eval a)) = 0 := by
    apply Finset.sum_eq_zero
    intro d hd
    rw [Finset.mem_filter] at hd
    simp only [hd.2, zero_pow (by decide : 2 ≠ 0), zero_mul, AddChar.map_zero_eq_one, mul_one]
    exact sum_moebius_monic_eq_zero hk
  have hnz :
      (∑ d ∈ (monicFinset m (F := F)).filter (fun d => d.eval a ≠ 0),
        ∑ G ∈ monicFinset k (F := F),
          (UniqueFactorizationMonoid.moebius G : ℂ) * ψ ((d.eval a) ^ 2 * G.eval a)) =
        (((monicFinset m (F := F)).filter (fun d => d.eval a ≠ 0)).card : ℂ) * (Fintype.card F : ℂ) := by
    have heach : ∀ d ∈ (monicFinset m (F := F)).filter (fun d => d.eval a ≠ 0),
        (∑ G ∈ monicFinset k (F := F),
          (UniqueFactorizationMonoid.moebius G : ℂ) * ψ ((d.eval a) ^ 2 * G.eval a)) =
          (Fintype.card F : ℂ) := by
      intro d hd
      rw [Finset.mem_filter] at hd
      exact inner_sum_ge_two ψ hψ a ((d.eval a) ^ 2) (pow_ne_zero 2 hd.2) hk
    rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul]
  rw [hz, zero_add, hnz]
  by_cases hm0 : m = 0
  · subst hm0
    simp only [↓reduceIte, monicFinset_zero]
    have hfilt : ({1} : Finset (Polynomial F)).filter (fun d => d.eval a ≠ 0) = {1} := by
      ext d; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl; simp
    rw [hfilt, Finset.card_singleton, Nat.cast_one, one_mul]
  · simp only [hm0, ↓reduceIte]
    rw [card_monicFinset_eval_at_ne (by omega) a]
    have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
    have hm1 : m = (m - 1) + 1 := by omega
    push_cast [hq1]
    calc
      ((Fintype.card F : ℂ) - 1) * (Fintype.card F : ℂ) ^ (m - 1) * (Fintype.card F : ℂ) =
          ((Fintype.card F : ℂ) - 1) * ((Fintype.card F : ℂ) ^ (m - 1) * (Fintype.card F : ℂ)) := by ring
      _ = ((Fintype.card F : ℂ) - 1) * (Fintype.card F : ℂ) ^ m := by
          conv_rhs => rw [hm1, pow_succ]

private lemma telescoping_lower (q : ℂ) :
    ∀ r : ℕ, 1 ≤ r →
      (∑ m ∈ Finset.range r, if m = 0 then q else (q - 1) * q ^ m) = q ^ r := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ k ih =>
    intro hk
    by_cases hk0 : k = 0
    · subst hk0; simp
    · rw [Finset.sum_range_succ, ih (by omega)]
      simp only [hk0, ↓reduceIte]
      rw [pow_succ]
      ring

private lemma sq_sum_char_two [CharP F 2] (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) :
    (∑ b ∈ Finset.univ.erase (0 : F), ψ (b ^ 2)) = -1 := by
  have h2zero : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hsq_inj : Function.Injective (fun x : F => x ^ 2) := by
    intro x y hxy
    dsimp only at hxy
    have hdiff : (x - y) ^ 2 = 0 := by
      calc
        (x - y) ^ 2 = x ^ 2 - 2 * x * y + y ^ 2 := by ring
        _ = x ^ 2 - 0 * x * y + y ^ 2 := by rw [h2zero]
        _ = x ^ 2 + y ^ 2 := by ring
        _ = y ^ 2 + y ^ 2 := by rw [hxy]
        _ = 2 * y ^ 2 := by ring
        _ = 0 * y ^ 2 := by rw [h2zero]
        _ = 0 := by ring
    rw [pow_two] at hdiff
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).elim id id)
  have hsq_surj : Function.Surjective (fun x : F => x ^ 2) := Finite.injective_iff_surjective.mp hsq_inj
  have hbij :
      (∑ b ∈ Finset.univ.erase (0 : F), ψ (b ^ 2)) =
        ∑ x ∈ Finset.univ.erase (0 : F), ψ x := by
    refine Finset.sum_bij (fun b _ => b ^ 2) ?_ ?_ ?_ ?_
    · intro b hb
      rw [Finset.mem_erase] at hb ⊢
      exact ⟨pow_ne_zero 2 hb.1, Finset.mem_univ _⟩
    · intro b₁ _ b₂ _ h
      exact hsq_inj h
    · intro x hx
      rw [Finset.mem_erase] at hx
      rcases hsq_surj x with ⟨b, rfl⟩
      refine ⟨b, Finset.mem_erase.mpr ⟨fun hb0 => hx.1 (by simp [hb0]), Finset.mem_univ _⟩, rfl⟩
    · intro b _
      rfl
  rw [hbij]
  have hsum0 := sum_addChar_eq_zero ψ hψ
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), AddChar.map_zero_eq_one] at hsum0
  calc
    (∑ x ∈ Finset.univ.erase (0 : F), ψ x) = (1 + ∑ x ∈ Finset.univ.erase (0 : F), ψ x) - 1 := by ring
    _ = 0 - 1 := by rw [hsum0]
    _ = -1 := by ring

private lemma main_sqrt [CharP F 2] (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (n : ℕ) (hn : 1 ≤ n) (a : F) :
    (Odd n → ∑ c : Fin n → F, lam (polyOf n c) * ψ ((polyOf n c).eval a) = 0) ∧
    (Even n → ∑ c : Fin n → F, lam (polyOf n c) * ψ ((polyOf n c).eval a) = (Fintype.card F : ℂ) ^ (n / 2)) := by
  rw [sum_lam_psi_expand ψ n a]
  constructor
  · intro hodd
    rcases hodd with ⟨r, hr⟩
    have hhalf : n / 2 = r := by omega
    rw [hhalf, Finset.sum_range_succ]
    -- Top term m = r: n - 2*r = 1
    have htop_deg : n - 2 * r = 1 := by omega
    rw [htop_deg]
    have htop :
        (∑ d ∈ monicFinset r (F := F),
          ∑ G ∈ monicFinset 1 (F := F),
            (UniqueFactorizationMonoid.moebius G : ℂ) * ψ ((d.eval a) ^ 2 * G.eval a)) =
          if r = 0 then 0 else -((Fintype.card F : ℂ) ^ r) := by
      have hpart :
          monicFinset r (F := F) =
            (monicFinset r (F := F)).filter (fun d => d.eval a = 0) ∪
              (monicFinset r (F := F)).filter (fun d => d.eval a ≠ 0) := by
        ext d; simp only [Finset.mem_union, Finset.mem_filter]
        by_cases h : d.eval a = 0 <;> simp [h]
      have hdisj : Disjoint ((monicFinset r (F := F)).filter (fun d => d.eval a = 0))
          ((monicFinset r (F := F)).filter (fun d => d.eval a ≠ 0)) := by
        rw [Finset.disjoint_left]; intro d h1 h2; rw [Finset.mem_filter] at h1 h2; exact h2.2 h1.2
      rw [hpart, Finset.sum_union hdisj]
      have hnz :
          (∑ d ∈ (monicFinset r (F := F)).filter (fun d => d.eval a ≠ 0),
            ∑ G ∈ monicFinset 1 (F := F),
              (UniqueFactorizationMonoid.moebius G : ℂ) * ψ ((d.eval a) ^ 2 * G.eval a)) = 0 := by
        apply Finset.sum_eq_zero
        intro d hd
        rw [Finset.mem_filter] at hd
        exact inner_sum_eq_one ψ hψ a ((d.eval a) ^ 2) (pow_ne_zero 2 hd.2)
      have hz :
          (∑ d ∈ (monicFinset r (F := F)).filter (fun d => d.eval a = 0),
            ∑ G ∈ monicFinset 1 (F := F),
              (UniqueFactorizationMonoid.moebius G : ℂ) * ψ ((d.eval a) ^ 2 * G.eval a)) =
            (((monicFinset r (F := F)).filter (fun d => d.eval a = 0)).card : ℂ) * (-(Fintype.card F : ℂ)) := by
        have heach : ∀ d ∈ (monicFinset r (F := F)).filter (fun d => d.eval a = 0),
            (∑ G ∈ monicFinset 1 (F := F),
              (UniqueFactorizationMonoid.moebius G : ℂ) * ψ ((d.eval a) ^ 2 * G.eval a)) =
              -(Fintype.card F : ℂ) := by
          intro d hd
          rw [Finset.mem_filter] at hd
          simp only [hd.2, zero_pow (by decide : 2 ≠ 0), zero_mul, AddChar.map_zero_eq_one, mul_one]
          exact sum_moebius_monic_one
        rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul]
      rw [hnz, add_zero, hz]
      by_cases hr0 : r = 0
      · subst hr0
        simp only [↓reduceIte, monicFinset_zero]
        have hfilt : ({1} : Finset (Polynomial F)).filter (fun d => d.eval a = 0) = ∅ := by
          ext d; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
            iff_false, not_and]
          rintro rfl; simp
        rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_mul]
      · simp only [hr0, ↓reduceIte]
        rw [card_monicFinset_eval_at (by omega) a 0]
        have hr1 : r = (r - 1) + 1 := by omega
        push_cast
        calc
          (Fintype.card F : ℂ) ^ (r - 1) * -(Fintype.card F : ℂ) =
              -((Fintype.card F : ℂ) ^ (r - 1) * (Fintype.card F : ℂ)) := by ring
          _ = -((Fintype.card F : ℂ) ^ r) := by conv_rhs => rw [hr1, pow_succ]
    rw [htop]
    by_cases hr0 : r = 0
    · subst hr0; simp
    · simp only [hr0, ↓reduceIte]
      have hlow :
          (∑ m ∈ Finset.range r,
            ∑ d ∈ monicFinset m (F := F),
              ∑ G ∈ monicFinset (n - 2 * m) (F := F),
                (UniqueFactorizationMonoid.moebius G : ℂ) * ψ ((d.eval a) ^ 2 * G.eval a)) =
          ∑ m ∈ Finset.range r,
            if m = 0 then (Fintype.card F : ℂ) else ((Fintype.card F : ℂ) - 1) * (Fintype.card F : ℂ) ^ m := by
        apply Finset.sum_congr rfl
        intro m hm
        rw [Finset.mem_range] at hm
        exact sum_ge_two_layer ψ hψ a (by omega)
      rw [hlow, telescoping_lower (Fintype.card F : ℂ) r (by omega)]
      ring
  · intro heven
    rcases heven with ⟨r, hr⟩
    have hr_pos : 1 ≤ r := by omega
    have hhalf : n / 2 = r := by omega
    rw [hhalf, Finset.sum_range_succ]
    have htop_deg : n - 2 * r = 0 := by omega
    rw [htop_deg]
    -- Lower sum m < r gives q^r
    have hlow :
        (∑ m ∈ Finset.range r,
          ∑ d ∈ monicFinset m (F := F),
            ∑ G ∈ monicFinset (n - 2 * m) (F := F),
              (UniqueFactorizationMonoid.moebius G : ℂ) * ψ ((d.eval a) ^ 2 * G.eval a)) =
        (Fintype.card F : ℂ) ^ r := by
      have hrew :
          (∑ m ∈ Finset.range r,
            ∑ d ∈ monicFinset m (F := F),
              ∑ G ∈ monicFinset (n - 2 * m) (F := F),
                (UniqueFactorizationMonoid.moebius G : ℂ) * ψ ((d.eval a) ^ 2 * G.eval a)) =
          ∑ m ∈ Finset.range r,
            if m = 0 then (Fintype.card F : ℂ) else ((Fintype.card F : ℂ) - 1) * (Fintype.card F : ℂ) ^ m := by
        apply Finset.sum_congr rfl
        intro m hm
        rw [Finset.mem_range] at hm
        exact sum_ge_two_layer ψ hψ a (by omega)
      rw [hrew, telescoping_lower (Fintype.card F : ℂ) r hr_pos]
    -- Top term m = r vanishes in char 2
    have htop :
        (∑ d ∈ monicFinset r (F := F),
          ∑ G ∈ monicFinset 0 (F := F),
            (UniqueFactorizationMonoid.moebius G : ℂ) * ψ ((d.eval a) ^ 2 * G.eval a)) = 0 := by
      simp only [monicFinset_zero, Finset.sum_singleton, UniqueFactorizationMonoid.moebius_one,
        Int.cast_one, one_mul, Polynomial.eval_one, mul_one]
      have hpart :
          monicFinset r (F := F) =
            Finset.univ.biUnion (fun b : F => (monicFinset r (F := F)).filter (fun d => d.eval a = b)) := by
        ext d; simp
      have hdisj :
          Set.PairwiseDisjoint ((Finset.univ : Finset F) : Set F)
            (fun b : F => (monicFinset r (F := F)).filter (fun d => d.eval a = b)) := by
        intro b₁ _ b₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro d h1 h2; rw [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
      rw [hpart, Finset.sum_biUnion hdisj]
      have hfiber : ∀ b : F,
          (∑ d ∈ (monicFinset r (F := F)).filter (fun d => d.eval a = b), ψ ((d.eval a) ^ 2)) =
            (Fintype.card F : ℂ) ^ (r - 1) * ψ (b ^ 2) := by
        intro b
        have heach : ∀ d ∈ (monicFinset r (F := F)).filter (fun d => d.eval a = b),
            ψ ((d.eval a) ^ 2) = ψ (b ^ 2) := by
          intro d hd; rw [(Finset.mem_filter.mp hd).2]
        rw [Finset.sum_congr rfl heach, Finset.sum_const, card_monicFinset_eval_at hr_pos a b,
          nsmul_eq_mul]
        push_cast
        rfl
      rw [Finset.sum_congr rfl (fun b _ => hfiber b), ← Finset.mul_sum,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
      simp only [zero_pow (by decide : 2 ≠ 0), AddChar.map_zero_eq_one, sq_sum_char_two ψ hψ]
      ring
    rw [hlow, htop, add_zero]

end OverField

end FqLiouvilleAdditiveCharSqrtAux

theorem Conjectures.TwinPrimes.FqLiouvilleAdditiveCharSqrt : (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (ψ : AddChar F ℂ), ψ ≠ 1 →
    ∀ (n : ℕ), 1 ≤ n → ∀ a : F,
    let polyOf : ∀ m : ℕ, (Fin m → F) → Polynomial F := fun m c =>
      Polynomial.X ^ m + ∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
    let μ : Polynomial F → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial F) _ _
    let lam : Polynomial F → ℂ := fun P =>
      ((∑ m ∈ Finset.range (P.natDegree / 2 + 1),
        ∑ c ∈ @Finset.filter (Fin m → F) (fun c : Fin m → F => (polyOf m c) ^ 2 ∣ P)
            (Classical.decPred _) Finset.univ,
          μ (P / (polyOf m c) ^ 2) : ℤ) : ℂ)
    (Odd n → ∑ c : Fin n → F, lam (polyOf n c) * ψ ((polyOf n c).eval a) = 0) ∧
    (Even n → ∑ c : Fin n → F, lam (polyOf n c) * ψ ((polyOf n c).eval a) = (Fintype.card F : ℂ) ^ (n / 2))) := by
  intro F _ _ _ _ ψ hψ n hn a
  dsimp only
  exact FqLiouvilleAdditiveCharSqrtAux.main_sqrt ψ hψ n hn a
