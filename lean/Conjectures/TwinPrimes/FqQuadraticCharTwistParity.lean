import Conjectures.TwinPrimes.FqMoebiusConstantTermCosets
import Mathlib.FieldTheory.Finite.Basic

namespace FqQuadraticCharTwistParityAux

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

private lemma polyOf_eval_zero {m : ℕ} (hm : 1 ≤ m) (c : Fin m → F) :
    (polyOf m c).eval 0 = c ⟨0, by omega⟩ := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  exact polyOf_coeff_lt m c (by omega)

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
    have h0 : f.coeff 0 = 1 := by
      rw [← hd]
      exact hm.leadingCoeff
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd, h0, map_one]
  · rintro rfl
    exact ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩

private lemma card_monicFinset (m : ℕ) :
    (monicFinset m (F := F)).card = (Fintype.card F) ^ m := by
  rw [monicFinset, Finset.card_image_of_injective _ (polyOf_injective m)]
  simp

private lemma card_monicFinset_eval_zero {m : ℕ} (hm : 1 ≤ m) (a : F) :
    ((monicFinset m (F := F)).filter (fun f => f.eval 0 = a)).card = (Fintype.card F) ^ (m - 1) := by
  let g : (Fin (m - 1) → F) → Polynomial F := fun v =>
    polyOf m (fun i : Fin m => if h : (i : ℕ) = 0 then a else v ⟨(i : ℕ) - 1, by omega⟩)
  have hg_inj : Function.Injective g := by
    intro v₁ v₂ hv
    have hfun := polyOf_injective m hv
    funext j
    have hval := congrFun hfun ⟨(j : ℕ) + 1, by omega⟩
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel] at hval
    exact hval
  have himg : Finset.univ.image g = (monicFinset m).filter (fun f => f.eval 0 = a) := by
    ext f
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, mem_monicFinset]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨⟨polyOf_monic m _, polyOf_natDegree m _⟩, ?_⟩
      rw [polyOf_eval_zero hm]
      simp
    · rintro ⟨⟨hfm, hfd⟩, hev⟩
      refine ⟨fun j : Fin (m - 1) => f.coeff ((j : ℕ) + 1), ?_⟩
      have hf : f ∈ monicFinset m := mem_monicFinset.mpr ⟨hfm, hfd⟩
      rcases Finset.mem_image.mp hf with ⟨c, _, rfl⟩
      have hc0 : c ⟨0, by omega⟩ = a := by
        rw [← polyOf_eval_zero hm c]
        exact hev
      apply congrArg (polyOf m)
      funext i
      by_cases hi : (i : ℕ) = 0
      · simp only [hi, ↓reduceDIte]
        have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
        rw [hi0, hc0]
      · simp only [hi, ↓reduceDIte]
        have hlt : (i : ℕ) - 1 + 1 < m := by omega
        rw [polyOf_coeff_lt m c hlt]
        exact congrArg c (Fin.ext (by dsimp; omega))
  rw [← himg, Finset.card_image_of_injective _ hg_inj]
  simp

private lemma card_monicFinset_eval_zero_ne {m : ℕ} (hm : 1 ≤ m) :
    ((monicFinset m (F := F)).filter (fun f => f.eval 0 ≠ 0)).card =
      (Fintype.card F - 1) * (Fintype.card F) ^ (m - 1) := by
  have hunion :
      (monicFinset m (F := F)).filter (fun f => f.eval 0 = 0) ∪
        (monicFinset m (F := F)).filter (fun f => f.eval 0 ≠ 0) = monicFinset m := by
    ext f
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases h : f.eval 0 = 0 <;> simp [h]
  have hdisj : Disjoint ((monicFinset m (F := F)).filter (fun f => f.eval 0 = 0))
      ((monicFinset m (F := F)).filter (fun f => f.eval 0 ≠ 0)) := by
    rw [Finset.disjoint_left]
    intro f h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact h2.2 h1.2
  have hadd : ((monicFinset m (F := F)).filter (fun f => f.eval 0 = 0)).card +
      ((monicFinset m (F := F)).filter (fun f => f.eval 0 ≠ 0)).card = (monicFinset m (F := F)).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  rw [card_monicFinset_eval_zero hm 0, card_monicFinset] at hadd
  have hpow : (Fintype.card F) ^ m = Fintype.card F * (Fintype.card F) ^ (m - 1) := by
    have hm1 : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hm1, pow_succ']
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hmul : (Fintype.card F - 1) * (Fintype.card F) ^ (m - 1) + (Fintype.card F) ^ (m - 1) =
      Fintype.card F * (Fintype.card F) ^ (m - 1) := by
    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel]
    exact Nat.le_mul_of_pos_left _ hq
  omega

private def chi (x : F) : ℤ :=
  if x = 0 then 0 else if x ^ ((Fintype.card F - 1) / 2) = 1 then 1 else -1

private lemma card_odd_of_char_ne_two (p : ℕ) [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2) :
    Odd (Fintype.card F) := by
  rcases FiniteField.card F p with ⟨k, hk⟩
  rw [hk.2]
  have hpodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  exact hpodd.pow

private lemma neg_one_ne_one_of_char_ne_two (p : ℕ) [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2) :
    (-1 : F) ≠ 1 := by
  intro h
  have h2 : (2 : F) = 0 := by
    rw [← one_add_one_eq_two]
    calc
      (1 : F) + 1 = -1 + 1 := by rw [h]
      _ = 0 := neg_add_cancel 1
  have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h2)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
  omega

private lemma pow_half_eq_one_or_neg_one (p : ℕ) [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2)
    {x : F} (hx : x ≠ 0) :
    x ^ ((Fintype.card F - 1) / 2) = 1 ∨ x ^ ((Fintype.card F - 1) / 2) = -1 := by
  have hodd : Odd (Fintype.card F) := card_odd_of_char_ne_two p hp2
  rcases hodd with ⟨m, hm⟩
  have h2e : 2 * ((Fintype.card F - 1) / 2) = Fintype.card F - 1 := by omega
  have hsq : (x ^ ((Fintype.card F - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, h2e]
    exact FiniteField.pow_card_sub_one_eq_one x hx
  have hfac : (x ^ ((Fintype.card F - 1) / 2) - 1) * (x ^ ((Fintype.card F - 1) / 2) + 1) = 0 := by
    calc
      (x ^ ((Fintype.card F - 1) / 2) - 1) * (x ^ ((Fintype.card F - 1) / 2) + 1) =
          (x ^ ((Fintype.card F - 1) / 2)) ^ 2 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hsq
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h2)

private lemma chi_mul (p : ℕ) [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2) (x y : F) :
    chi (x * y) = chi x * chi y := by
  by_cases hx : x = 0
  · subst hx; simp [chi]
  · by_cases hy : y = 0
    · subst hy; simp [chi]
    · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
      have hneg : (-1 : F) ≠ 1 := neg_one_ne_one_of_char_ne_two p hp2
      simp only [chi, hx, hy, hxy, ↓reduceIte, mul_pow]
      rcases pow_half_eq_one_or_neg_one p hp2 hx with hx1 | hxn1 <;>
        rcases pow_half_eq_one_or_neg_one p hp2 hy with hy1 | hyn1
      · simp [hx1, hy1]
      · simp [hx1, hyn1, hneg]
      · simp [hxn1, hy1, hneg]
      · simp [hxn1, hyn1, hneg]

private lemma chi_sq (p : ℕ) [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2) (x : F) :
    chi (x ^ 2) = if x = 0 then 0 else 1 := by
  rw [pow_two, chi_mul p hp2 x x]
  by_cases hx : x = 0
  · subst hx; simp [chi]
  · simp only [chi, hx, ↓reduceIte]
    split_ifs <;> ring

private lemma sum_chi_eq_zero (p : ℕ) [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2) :
    (∑ x : F, chi x) = 0 := by
  have hodd : Odd (Fintype.card F) := card_odd_of_char_ne_two p hp2
  rcases hodd with ⟨m, hm⟩
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hm_pos : 1 ≤ m := by omega
  have he : (Fintype.card F - 1) / 2 = m := by omega
  -- Show ∃ u ≠ 0 with u ^ m ≠ 1 via roots of X^m - 1
  have hex : ∃ u : F, u ≠ 0 ∧ u ^ m ≠ 1 := by
    let P : Polynomial F := Polynomial.X ^ m - 1
    have hP_monic : P.Monic := by
      have hdeg0 : (1 : Polynomial F).degree < (Polynomial.X ^ m : Polynomial F).degree := by
        rw [Polynomial.degree_one, Polynomial.degree_X_pow]
        exact_mod_cast (by omega : 0 < m)
      exact (Polynomial.monic_X_pow m).sub_of_left hdeg0
    have hP_ne : P ≠ 0 := hP_monic.ne_zero
    have hP_deg : P.natDegree = m := by
      have h1 : (1 : Polynomial F).natDegree < (Polynomial.X ^ m : Polynomial F).natDegree := by
        rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]
        omega
      rw [show P = Polynomial.X ^ m - 1 from rfl,
        Polynomial.natDegree_sub_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
    let S : Finset F := (Finset.univ.erase (0 : F)).filter (fun x => x ^ m = 1)
    have hsub : S ⊆ P.roots.toFinset := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp [P, hx.2]
    have hcardS : S.card ≤ m := by
      calc
        S.card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ = m := hP_deg
    have hcardU : (Finset.univ.erase (0 : F)).card = 2 * m := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
      omega
    have hlt : S.card < (Finset.univ.erase (0 : F)).card := by omega
    have hne_set : S ≠ Finset.univ.erase (0 : F) := by
      intro h
      rw [h] at hlt
      exact lt_irrefl _ hlt
    have hex_diff : ((Finset.univ.erase (0 : F)) \ S).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hss
      exact hne_set (Finset.Subset.antisymm (Finset.filter_subset _ _) hss)
    rcases hex_diff with ⟨u, hu⟩
    rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter] at hu
    exact ⟨u, hu.1.1, fun hum => hu.2 ⟨Finset.mem_erase.mpr hu.1, hum⟩⟩
  rcases hex with ⟨u, hu0, hum⟩
  have hchiu : chi u = -1 := by
    simp only [chi, hu0, he, hum, ↓reduceIte]
  have hshift : chi u * (∑ x : F, chi x) = ∑ x : F, chi x := by
    rw [Finset.mul_sum]
    have heq : (∑ x : F, chi u * chi x) = ∑ x : F, chi (u * x) := by
      apply Finset.sum_congr rfl
      intro x _
      exact (chi_mul p hp2 u x).symm
    rw [heq]
    let e : F ≃ F := Equiv.mulLeft₀ u hu0
    exact Equiv.sum_comp e chi
  rw [hchiu] at hshift
  omega

private noncomputable def lam (P : Polynomial F) : ℤ :=
  ∑ m ∈ Finset.range (P.natDegree / 2 + 1),
    ∑ c ∈ @Finset.filter (Fin m → F) (fun c : Fin m → F => (polyOf m c) ^ 2 ∣ P)
        (Classical.decPred _) Finset.univ,
      UniqueFactorizationMonoid.moebius (P / (polyOf m c) ^ 2)

private lemma monic_of_mul_monic_left {a b : Polynomial F} (h : (a * b).Monic) (ha : a.Monic) :
    b.Monic := by
  have hlc := h.leadingCoeff
  rw [Polynomial.leadingCoeff_mul, ha.leadingCoeff, one_mul] at hlc
  exact hlc

private lemma sum_moebius_chi_eq_zero (p : ℕ) [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2)
    {k : ℕ} (hk : 1 ≤ k) :
    (∑ G ∈ monicFinset k (F := F), UniqueFactorizationMonoid.moebius G * chi (G.eval 0)) = 0 := by
  have hcoset := Conjectures.TwinPrimes.FqMoebiusConstantTermCosets F k hk
  dsimp only at hcoset
  have hpart :
      monicFinset k (F := F) =
        Finset.univ.biUnion (fun a : F => (monicFinset k (F := F)).filter (fun G => G.eval 0 = a)) := by
    ext G; simp
  have hdisj :
      Set.PairwiseDisjoint ((Finset.univ : Finset F) : Set F)
        (fun a : F => (monicFinset k (F := F)).filter (fun G => G.eval 0 = a)) := by
    intro a₁ _ a₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro G h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  rw [hpart, Finset.sum_biUnion hdisj]
  have hfiber : ∀ a : F,
      (∑ G ∈ (monicFinset k (F := F)).filter (fun G => G.eval 0 = a),
        UniqueFactorizationMonoid.moebius G * chi (G.eval 0)) =
      (∑ G ∈ (monicFinset k (F := F)).filter (fun G => G.eval 0 = a),
        UniqueFactorizationMonoid.moebius G) * chi a := by
    intro a
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro G hG
    rw [(Finset.mem_filter.mp hG).2]
  rw [Finset.sum_congr rfl (fun a _ => hfiber a)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
  have hchi0 : chi (0 : F) = 0 := by simp [chi]
  rw [hchi0, mul_zero, zero_add]
  have heach : ∀ a ∈ Finset.univ.erase (0 : F),
      (∑ G ∈ (monicFinset k (F := F)).filter (fun G => G.eval 0 = a),
        UniqueFactorizationMonoid.moebius G) * chi a = -chi a := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    have himg :
        (@Finset.filter (Fin k → F) (fun c : Fin k → F => (polyOf k c).eval 0 = a)
            (Classical.decPred _) Finset.univ).image (polyOf k) =
          (monicFinset k (F := F)).filter (fun G => G.eval 0 = a) := by
      ext G
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, monicFinset]
      constructor
      · rintro ⟨c, hc, rfl⟩; exact ⟨⟨c, rfl⟩, hc⟩
      · rintro ⟨⟨c, rfl⟩, hG⟩; exact ⟨c, hG, rfl⟩
    have hca :
        (∑ c ∈ @Finset.filter (Fin k → F) (fun c : Fin k → F => (polyOf k c).eval 0 = a)
            (Classical.decPred _) Finset.univ,
          UniqueFactorizationMonoid.moebius (polyOf k c)) = -1 := hcoset.1 a ha0
    rw [← himg, Finset.sum_image (fun _ _ _ _ h => polyOf_injective k h), hca]
    ring
  rw [Finset.sum_congr rfl heach, Finset.sum_neg_distrib]
  have hsum0 := sum_chi_eq_zero (F := F) p hp2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), hchi0, zero_add] at hsum0
  rw [hsum0, neg_zero]

private lemma sum_lam_chi_expand (p : ℕ) [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2) (n : ℕ) :
    (∑ c : Fin n → F, lam (polyOf n c) * chi ((polyOf n c).eval 0)) =
      ∑ m ∈ Finset.range (n / 2 + 1),
        (∑ d ∈ monicFinset m (F := F), chi ((d.eval 0) ^ 2)) *
        (∑ G ∈ monicFinset (n - 2 * m) (F := F), UniqueFactorizationMonoid.moebius G * chi (G.eval 0)) := by
  classical
  have h1 :
      (∑ c : Fin n → F, lam (polyOf n c) * chi ((polyOf n c).eval 0)) =
      ∑ P ∈ monicFinset n (F := F), lam P * chi (P.eval 0) := by
    rw [monicFinset, Finset.sum_image (fun _ _ _ _ h => polyOf_injective n h)]
  rw [h1]
  have hlam_rew : ∀ P ∈ monicFinset n (F := F),
      lam P * chi (P.eval 0) =
        ∑ m ∈ Finset.range (n / 2 + 1),
          ∑ d ∈ (monicFinset m (F := F)).filter (fun d => d ^ 2 ∣ P),
            UniqueFactorizationMonoid.moebius (P / d ^ 2) * chi (P.eval 0) := by
    intro P hP
    have hdeg : P.natDegree = n := (mem_monicFinset.mp hP).2
    rw [lam, hdeg, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.sum_mul]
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
            UniqueFactorizationMonoid.moebius (P / d ^ 2) * chi (P.eval 0)) =
        ∑ x ∈ T₁, UniqueFactorizationMonoid.moebius (x.1 / x.2.2 ^ 2) * chi (x.1.eval 0) := by
    simp only [T₁, Finset.sum_sigma']
  have hR :
      (∑ m ∈ Finset.range (n / 2 + 1),
        (∑ d ∈ monicFinset m (F := F), chi ((d.eval 0) ^ 2)) *
        (∑ G ∈ monicFinset (n - 2 * m) (F := F), UniqueFactorizationMonoid.moebius G * chi (G.eval 0))) =
        ∑ y ∈ T₂, chi ((y.2.1.eval 0) ^ 2) * (UniqueFactorizationMonoid.moebius y.2.2 * chi (y.2.2.eval 0)) := by
    have hexp : ∀ m ∈ Finset.range (n / 2 + 1),
        (∑ d ∈ monicFinset m (F := F), chi ((d.eval 0) ^ 2)) *
        (∑ G ∈ monicFinset (n - 2 * m) (F := F), UniqueFactorizationMonoid.moebius G * chi (G.eval 0)) =
        ∑ d ∈ monicFinset m (F := F),
          ∑ G ∈ monicFinset (n - 2 * m) (F := F),
            chi ((d.eval 0) ^ 2) * (UniqueFactorizationMonoid.moebius G * chi (G.eval 0)) := by
      intro m _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl hexp]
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
    rw [mul_div_cancel_left₀ G hd0, Polynomial.eval_mul, Polynomial.eval_pow, chi_mul p hp2]
    ring

private lemma main_parity (p : ℕ) [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2) (n : ℕ) (hn : 1 ≤ n) :
    (Odd n → ∑ c : Fin n → F, lam (polyOf n c) * chi ((polyOf n c).eval 0) = 0) ∧
    (Even n → ∑ c : Fin n → F, lam (polyOf n c) * chi ((polyOf n c).eval 0) =
      ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (n / 2 - 1)) := by
  rw [sum_lam_chi_expand p hp2 n]
  constructor
  · intro hodd
    apply Finset.sum_eq_zero
    intro m hm
    rw [Finset.mem_range] at hm
    rcases hodd with ⟨k, hk⟩
    have hpos : 1 ≤ n - 2 * m := by omega
    rw [sum_moebius_chi_eq_zero p hp2 hpos, mul_zero]
  · intro heven
    rcases heven with ⟨k, hk⟩
    have hk_pos : 1 ≤ k := by omega
    have hhalf : n / 2 = k := by omega
    rw [Finset.sum_eq_single k]
    · have hsub : n - 2 * k = 0 := by omega
      rw [hsub, monicFinset_zero, Finset.sum_singleton, UniqueFactorizationMonoid.moebius_one,
        Polynomial.eval_one]
      have hchi1 : chi (1 : F) = 1 := by simp [chi]
      rw [hchi1, one_mul, mul_one]
      have hsq_sum :
          (∑ d ∈ monicFinset k (F := F), chi ((d.eval 0) ^ 2)) =
            (((monicFinset k (F := F)).filter (fun d => d.eval 0 ≠ 0)).card : ℤ) := by
        have hrew : ∀ d ∈ monicFinset k (F := F),
            chi ((d.eval 0) ^ 2) = if d.eval 0 ≠ 0 then (1 : ℤ) else 0 := by
          intro d _
          rw [chi_sq p hp2 (d.eval 0)]
          by_cases h0 : d.eval 0 = 0 <;> simp [h0]
        rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsq_sum, card_monicFinset_eval_zero_ne hk_pos, hhalf]
      have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
      push_cast [hq1]
      rfl
    · intro m hm hmne
      rw [Finset.mem_range] at hm
      have hpos : 1 ≤ n - 2 * m := by omega
      rw [sum_moebius_chi_eq_zero p hp2 hpos, mul_zero]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_range]
      omega

end OverField

end FqQuadraticCharTwistParityAux

theorem Conjectures.TwinPrimes.FqQuadraticCharTwistParity : (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (p : ℕ) [Fact p.Prime] [CharP F p],
    p ≠ 2 → ∀ (n : ℕ), 1 ≤ n →
    let polyOf : ∀ m : ℕ, (Fin m → F) → Polynomial F := fun m c =>
      Polynomial.X ^ m + ∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
    let μ : Polynomial F → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial F) _ _
    let lam : Polynomial F → ℤ := fun P =>
      ∑ m ∈ Finset.range (P.natDegree / 2 + 1),
        ∑ c ∈ @Finset.filter (Fin m → F) (fun c : Fin m → F => (polyOf m c) ^ 2 ∣ P)
            (Classical.decPred _) Finset.univ,
          μ (P / (polyOf m c) ^ 2)
    let χ : F → ℤ := fun x => if x = 0 then 0 else if x ^ ((Fintype.card F - 1) / 2) = 1 then 1 else -1
    (Odd n → ∑ c : Fin n → F, lam (polyOf n c) * χ ((polyOf n c).eval 0) = 0) ∧
    (Even n → ∑ c : Fin n → F, lam (polyOf n c) * χ ((polyOf n c).eval 0) =
      ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (n / 2 - 1))) := by
  intro F _ _ _ p _ _ hp2 n hn
  dsimp only
  exact FqQuadraticCharTwistParityAux.main_parity p hp2 n hn
