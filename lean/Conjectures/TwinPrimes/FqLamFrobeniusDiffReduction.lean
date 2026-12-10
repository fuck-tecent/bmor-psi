import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Tactic.Ring

namespace FqLamFrobeniusDiffReductionAux

open scoped BigOperators

section OverZMod

variable {p : ℕ} [Fact p.Prime]

private noncomputable def polyOf (m : ℕ) (c : Fin m → ZMod p) : Polynomial (ZMod p) :=
  Polynomial.X ^ m + ∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

private lemma polyOf_coeff_lt (m : ℕ) (c : Fin m → ZMod p) {j : ℕ} (hj : j < m) :
    (polyOf m c).coeff j = c ⟨j, hj⟩ := by
  have hsum : (∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff j =
      ∑ i : Fin m, (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff j :=
    map_sum (Polynomial.lcoeff (ZMod p) j) _ _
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

private lemma polyOf_coeff_eq (m : ℕ) (c : Fin m → ZMod p) :
    (polyOf m c).coeff m = 1 := by
  have hsum_map : (∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff m =
      ∑ i : Fin m, (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff m :=
    map_sum (Polynomial.lcoeff (ZMod p) m) _ _
  rw [polyOf, Polynomial.coeff_add, Polynomial.coeff_X_pow, hsum_map]
  simp only [↓reduceIte]
  have hsum : (∑ i : Fin m, (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff m) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hne : m ≠ (i : ℕ) := Nat.ne_of_gt i.2
    simp [hne]
  rw [hsum, add_zero]

private lemma polyOf_coeff_gt (m : ℕ) (c : Fin m → ZMod p) {j : ℕ} (hj : m < j) :
    (polyOf m c).coeff j = 0 := by
  have hsum_map : (∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff j =
      ∑ i : Fin m, (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff j :=
    map_sum (Polynomial.lcoeff (ZMod p) j) _ _
  rw [polyOf, Polynomial.coeff_add, Polynomial.coeff_X_pow, hsum_map]
  have hne : j ≠ m := Nat.ne_of_gt hj
  simp only [hne, ↓reduceIte, zero_add]
  apply Finset.sum_eq_zero
  intro i _
  have hne' : j ≠ (i : ℕ) := Nat.ne_of_gt (lt_trans i.2 hj)
  simp [hne']

private lemma polyOf_natDegree (m : ℕ) (c : Fin m → ZMod p) :
    (polyOf m c).natDegree = m := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    exact polyOf_coeff_gt m c hj
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [polyOf_coeff_eq]
    exact one_ne_zero

private lemma polyOf_monic (m : ℕ) (c : Fin m → ZMod p) :
    (polyOf m c).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, polyOf_natDegree, polyOf_coeff_eq]

private lemma polyOf_injective (m : ℕ) : Function.Injective (polyOf m (p := p)) := by
  intro c₁ c₂ h
  funext i
  have hc := congrArg (fun q : Polynomial (ZMod p) => q.coeff (i : ℕ)) h
  rw [polyOf_coeff_lt m c₁ i.2, polyOf_coeff_lt m c₂ i.2] at hc
  exact hc

private lemma exists_polyOf_of_monic {d : Polynomial (ZMod p)} (hd : d.Monic) :
    ∃ c : Fin d.natDegree → ZMod p, polyOf d.natDegree c = d := by
  refine ⟨fun i => d.coeff (i : ℕ), ?_⟩
  ext j
  rcases lt_trichotomy j d.natDegree with hj | rfl | hj
  · exact polyOf_coeff_lt d.natDegree _ hj
  · rw [polyOf_coeff_eq, ← Polynomial.leadingCoeff, hd.leadingCoeff]
  · rw [polyOf_coeff_gt d.natDegree _ hj]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt hj).symm

private lemma monic_of_mul_monic_left {a b : Polynomial (ZMod p)}
    (h : (a * b).Monic) (ha : a.Monic) : b.Monic := by
  have hlc := h.leadingCoeff
  rw [Polynomial.leadingCoeff_mul, ha.leadingCoeff, one_mul] at hlc
  exact hlc

private lemma monic_eq_one_of_natDegree_zero {d : Polynomial (ZMod p)}
    (hd : d.Monic) (h0 : d.natDegree = 0) : d = 1 := by
  have hc0 : d.coeff 0 = 1 := by
    rw [← h0]
    exact hd.leadingCoeff
  rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc0, map_one]

private lemma exists_monic_irreducible_factor {a : Polynomial (ZMod p)}
    (ha0 : a ≠ 0) (hanu : ¬ IsUnit a) :
    ∃ q : Polynomial (ZMod p), q.Monic ∧ Irreducible q ∧ 1 ≤ q.natDegree ∧ q ∣ a := by
  rcases WfDvdMonoid.exists_irreducible_factor hanu ha0 with ⟨q₀, hq₀_irr, hq₀_dvd⟩
  have hlc_ne : q₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq₀_irr.ne_zero
  let q : Polynomial (ZMod p) := Polynomial.C q₀.leadingCoeff⁻¹ * q₀
  have hq_assoc : Associated q₀ q := by
    refine ⟨⟨Polynomial.C q₀.leadingCoeff⁻¹, Polynomial.C q₀.leadingCoeff,
      by rw [← map_mul, inv_mul_cancel₀ hlc_ne, map_one],
      by rw [← map_mul, mul_inv_cancel₀ hlc_ne, map_one]⟩, ?_⟩
    simp [q, mul_comm]
  have hq_monic : q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc_ne]
  have hq_irr : Irreducible q := hq_assoc.irreducible hq₀_irr
  have hq_deg : 1 ≤ q.natDegree := by
    by_contra hlt
    have h0 : q.natDegree = 0 := by omega
    exact hq_irr.not_isUnit (monic_eq_one_of_natDegree_zero hq_monic h0 ▸ isUnit_one)
  exact ⟨q, hq_monic, hq_irr, hq_deg, hq_assoc.dvd_iff_dvd_left.mp hq₀_dvd⟩

private lemma exists_sq_mul_squarefree :
    ∀ m : ℕ, ∀ Q : Polynomial (ZMod p), Q.natDegree = m → Q ≠ 0 →
      ∃ d₀ s : Polynomial (ZMod p), d₀.Monic ∧ Squarefree s ∧ Q = d₀ ^ 2 * s := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro Q hdeg hQ0
    by_cases hsq : Squarefree Q
    · exact ⟨1, Q, Polynomial.monic_one, hsq, by simp⟩
    · simp only [Squarefree] at hsq
      have hex : ∃ r : Polynomial (ZMod p), r * r ∣ Q ∧ ¬ IsUnit r := by
        by_contra hall
        apply hsq
        intro r hr
        by_contra hnu
        exact hall ⟨r, hr, hnu⟩
      rcases hex with ⟨r, hrr, hr_nu⟩
      have hr0 : r ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hrr
        exact hQ0 (zero_dvd_iff.mp hrr)
      rcases exists_monic_irreducible_factor hr0 hr_nu with ⟨q, hq_m, _, hq_deg, hqr⟩
      have hq2_dvd : q ^ 2 ∣ Q := by
        rw [pow_two]
        exact dvd_trans (mul_dvd_mul hqr hqr) hrr
      rcases hq2_dvd with ⟨Q₁, hQ₁⟩
      have hQ₁0 : Q₁ ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hQ₁
        exact hQ0 hQ₁
      have hQ₁_lt : Q₁.natDegree < m := by
        have hm := congrArg Polynomial.natDegree hQ₁
        rw [hdeg, Polynomial.natDegree_mul (pow_ne_zero 2 hq_m.ne_zero) hQ₁0] at hm
        have hq2deg : (q ^ 2).natDegree = 2 * q.natDegree := by
          rw [pow_two, Polynomial.natDegree_mul hq_m.ne_zero hq_m.ne_zero]
          omega
        omega
      rcases ih Q₁.natDegree hQ₁_lt Q₁ rfl hQ₁0 with ⟨d₁, s, hd₁_m, hs_sq, hQ₁_eq⟩
      refine ⟨q * d₁, s, hq_m.mul hd₁_m, hs_sq, ?_⟩
      rw [hQ₁, hQ₁_eq]
      ring

private lemma sq_mul_squarefree_unique :
    ∀ m : ℕ, ∀ d₁ d₂ s₁ s₂ : Polynomial (ZMod p),
      d₁.natDegree = m → d₁.Monic → d₂.Monic → Squarefree s₁ → Squarefree s₂ →
      d₁ ^ 2 * s₁ = d₂ ^ 2 * s₂ → d₁ = d₂ := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro d₁ d₂ s₁ s₂ hdeg hd₁ hd₂ hs₁ hs₂ heq
    by_cases hm0 : m = 0
    · have hd₁1 : d₁ = 1 := monic_eq_one_of_natDegree_zero hd₁ (hdeg.trans hm0)
      rw [hd₁1, one_pow, one_mul] at heq
      have hd2_sq : d₂ * d₂ ∣ s₁ := ⟨s₂, by rw [← pow_two, heq]⟩
      have hd2_u : IsUnit d₂ := hs₁ d₂ hd2_sq
      have hd2_deg : d₂.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hd2_u
      rw [hd₁1, monic_eq_one_of_natDegree_zero hd₂ hd2_deg]
    · have hd₁_nu : ¬ IsUnit d₁ := by
        intro hu
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      rcases exists_monic_irreducible_factor hd₁.ne_zero hd₁_nu with ⟨q, hq_m, hq_irr, hq_deg, hq_d1⟩
      have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
      rcases hq_d1 with ⟨d₁', rfl⟩
      have hd₁'_m : d₁'.Monic := monic_of_mul_monic_left hd₁ hq_m
      have hq_d2 : q ∣ d₂ := by
        by_contra hnd2
        have hnd2sq : ¬ q ∣ d₂ ^ 2 := fun h => hnd2 (hq_prime.dvd_of_dvd_pow h)
        have hq_rhs : q ∣ d₂ ^ 2 * s₂ := by
          rw [← heq]
          exact ⟨q * d₁' ^ 2 * s₁, by ring⟩
        have hq_s2 : q ∣ s₂ := (hq_prime.dvd_or_dvd hq_rhs).resolve_left hnd2sq
        rcases hq_s2 with ⟨s₂', hs₂'⟩
        have hcancel : q * (d₁' ^ 2 * s₁) = d₂ ^ 2 * s₂' := by
          apply mul_left_cancel₀ hq_m.ne_zero
          calc
            q * (q * (d₁' ^ 2 * s₁)) = (q * d₁') ^ 2 * s₁ := by ring
            _ = d₂ ^ 2 * s₂ := heq
            _ = d₂ ^ 2 * (q * s₂') := by rw [hs₂']
            _ = q * (d₂ ^ 2 * s₂') := by ring
        have hq_rhs' : q ∣ d₂ ^ 2 * s₂' := ⟨d₁' ^ 2 * s₁, hcancel.symm⟩
        have hq_s2' : q ∣ s₂' := (hq_prime.dvd_or_dvd hq_rhs').resolve_left hnd2sq
        rcases hq_s2' with ⟨s₂'', hs₂''⟩
        have hqq : q * q ∣ s₂ := ⟨s₂'', by rw [hs₂', hs₂'']; ring⟩
        exact hq_irr.not_isUnit (hs₂ q hqq)
      rcases hq_d2 with ⟨d₂', rfl⟩
      have hd₂'_m : d₂'.Monic := monic_of_mul_monic_left hd₂ hq_m
      have hcancel2 : d₁' ^ 2 * s₁ = d₂' ^ 2 * s₂ := by
        apply mul_left_cancel₀ (pow_ne_zero 2 hq_m.ne_zero)
        calc
          q ^ 2 * (d₁' ^ 2 * s₁) = (q * d₁') ^ 2 * s₁ := by ring
          _ = (q * d₂') ^ 2 * s₂ := heq
          _ = q ^ 2 * (d₂' ^ 2 * s₂) := by ring
      have hd₁'_lt : d₁'.natDegree < m := by
        rw [Polynomial.natDegree_mul hq_m.ne_zero hd₁'_m.ne_zero] at hdeg
        omega
      have heq' : d₁' = d₂' := ih d₁'.natDegree hd₁'_lt d₁' d₂' s₁ s₂ rfl hd₁'_m hd₂'_m hs₁ hs₂ hcancel2
      rw [heq']

private noncomputable def lam (Q : Polynomial (ZMod p)) : ℤ :=
  ∑ m ∈ Finset.range (Q.natDegree / 2 + 1),
    ∑ c ∈ @Finset.filter (Fin m → ZMod p) (fun c : Fin m → ZMod p => (polyOf m c) ^ 2 ∣ Q)
        (Classical.decPred _) Finset.univ,
      UniqueFactorizationMonoid.moebius (Q / (polyOf m c) ^ 2)

private lemma mul_div_eq_of_dvd {a Q : Polynomial (ZMod p)} (ha : a ≠ 0) (hdvd : a ∣ Q) :
    a * (Q / a) = Q :=
  EuclideanDomain.mul_div_cancel' ha hdvd

private lemma lam_eq_neg_one_pow_factors {Q : Polynomial (ZMod p)} (hQ0 : Q ≠ 0) :
    lam Q = (-1 : ℤ) ^ (UniqueFactorizationMonoid.factors Q).card := by
  rcases exists_sq_mul_squarefree Q.natDegree Q rfl hQ0 with ⟨d₀, s, hd₀_m, hs_sq, hQ⟩
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hQ
    exact hQ0 hQ
  have hd₀_deg : d₀.natDegree ≤ Q.natDegree / 2 := by
    have hdeg := congrArg Polynomial.natDegree hQ
    rw [Polynomial.natDegree_mul (pow_ne_zero 2 hd₀_m.ne_zero) hs0,
      pow_two, Polynomial.natDegree_mul hd₀_m.ne_zero hd₀_m.ne_zero] at hdeg
    omega
  rcases exists_polyOf_of_monic hd₀_m with ⟨c₀, hc₀⟩
  have hvanish : ∀ (m : ℕ) (c : Fin m → ZMod p),
      (polyOf m c) ^ 2 ∣ Q → polyOf m c ≠ d₀ →
      UniqueFactorizationMonoid.moebius (Q / (polyOf m c) ^ 2) = 0 := by
    intro m c hdvd hne
    apply UniqueFactorizationMonoid.moebius_of_not_squarefree
    intro hsq'
    have hmul : (polyOf m c) ^ 2 * (Q / (polyOf m c) ^ 2) = d₀ ^ 2 * s := by
      rw [mul_div_eq_of_dvd (pow_ne_zero 2 (polyOf_monic m c).ne_zero) hdvd, hQ]
    exact hne (sq_mul_squarefree_unique (polyOf m c).natDegree (polyOf m c) d₀
      (Q / (polyOf m c) ^ 2) s rfl (polyOf_monic m c) hd₀_m hsq' hs_sq hmul)
  have hlam_s : lam Q = UniqueFactorizationMonoid.moebius s := by
    classical
    rw [lam, Finset.sum_eq_single d₀.natDegree]
    · rw [Finset.sum_eq_single c₀]
      · rw [hc₀, hQ, mul_div_cancel_left₀ s (pow_ne_zero 2 hd₀_m.ne_zero)]
      · intro c hc hne
        have hdvd : (polyOf d₀.natDegree c) ^ 2 ∣ Q := (Finset.mem_filter.mp hc).2
        have hpne : polyOf d₀.natDegree c ≠ d₀ := by
          intro heq
          exact hne (polyOf_injective d₀.natDegree (heq.trans hc₀.symm))
        exact hvanish d₀.natDegree c hdvd hpne
      · intro hnotmem
        exfalso
        apply hnotmem
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ c₀, ⟨s, by rw [hc₀, hQ]⟩⟩
    · intro m _ hmne
      apply Finset.sum_eq_zero
      intro c hc
      have hdvd : (polyOf m c) ^ 2 ∣ Q := (Finset.mem_filter.mp hc).2
      have hpne : polyOf m c ≠ d₀ := by
        intro heq
        have hdeg := congrArg Polynomial.natDegree heq
        rw [polyOf_natDegree] at hdeg
        exact hmne hdeg
      exact hvanish m c hdvd hpne
    · intro hnotmem
      exfalso
      apply hnotmem
      rw [Finset.mem_range]
      omega
  rw [hlam_s, hs_sq.moebius_eq]
  have hfac1 : (UniqueFactorizationMonoid.factors Q).card =
      (UniqueFactorizationMonoid.factors (d₀ ^ 2)).card + (UniqueFactorizationMonoid.factors s).card := by
    rw [hQ, Multiset.card_eq_card_of_rel
      (UniqueFactorizationMonoid.factors_mul (pow_ne_zero 2 hd₀_m.ne_zero) hs0),
      Multiset.card_add]
  have hfac2 : (UniqueFactorizationMonoid.factors (d₀ ^ 2)).card =
      2 * (UniqueFactorizationMonoid.factors d₀).card := by
    rw [pow_two, Multiset.card_eq_card_of_rel
      (UniqueFactorizationMonoid.factors_mul hd₀_m.ne_zero hd₀_m.ne_zero),
      Multiset.card_add]
    omega
  rw [hfac1, hfac2, pow_add, pow_mul]
  have hneg : ((-1 : ℤ) ^ 2) ^ (UniqueFactorizationMonoid.factors d₀).card = 1 := by
    norm_num
  rw [hneg, one_mul]

private lemma lam_one : lam (p := p) 1 = 1 := by
  rw [lam_eq_neg_one_pow_factors one_ne_zero, UniqueFactorizationMonoid.factors_one,
    Multiset.card_zero, pow_zero]

private lemma lam_mul {A B : Polynomial (ZMod p)} (hA : A ≠ 0) (hB : B ≠ 0) :
    lam (A * B) = lam A * lam B := by
  rw [lam_eq_neg_one_pow_factors (mul_ne_zero hA hB),
    lam_eq_neg_one_pow_factors hA, lam_eq_neg_one_pow_factors hB,
    Multiset.card_eq_card_of_rel (UniqueFactorizationMonoid.factors_mul hA hB),
    Multiset.card_add, pow_add]

private lemma lam_mul_self {A : Polynomial (ZMod p)} (hA : A ≠ 0) :
    lam A * lam A = 1 := by
  rw [lam_eq_neg_one_pow_factors hA, ← pow_add, ← two_mul, pow_mul]
  norm_num

private lemma lam_finset_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial (ZMod p))
    (hf : ∀ i ∈ s, f i ≠ 0) :
    lam (∏ i ∈ s, f i) = ∏ i ∈ s, lam (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [lam_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod_ne : (∏ i ∈ s, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hfs
    rw [lam_mul hfa hprod_ne, ih hfs]

private lemma frobenius_diff_sub (P : Polynomial (ZMod p)) :
    P ^ p - P = ∏ c : ZMod p, (P - Polynomial.C c) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hcop : ∀ c₁ c₂ : ZMod p, c₁ ≠ c₂ →
      IsCoprime (Polynomial.X - Polynomial.C c₁) (Polynomial.X - Polynomial.C c₂) := by
    intro c₁ c₂ hne
    refine ⟨Polynomial.C (c₂ - c₁)⁻¹, -Polynomial.C (c₂ - c₁)⁻¹, ?_⟩
    have hsub : c₂ - c₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    calc
      Polynomial.C (c₂ - c₁)⁻¹ * (Polynomial.X - Polynomial.C c₁) +
          -Polynomial.C (c₂ - c₁)⁻¹ * (Polynomial.X - Polynomial.C c₂)
        = Polynomial.C ((c₂ - c₁)⁻¹ * (c₂ - c₁)) := by
            rw [map_mul, map_sub]
            ring
      _ = 1 := by
            rw [inv_mul_cancel₀ hsub, map_one]
  have hprod :
      (∏ c : ZMod p, (Polynomial.X - Polynomial.C c : Polynomial (ZMod p))) =
        Polynomial.X ^ p - Polynomial.X := by
    let A : Polynomial (ZMod p) := ∏ c : ZMod p, (Polynomial.X - Polynomial.C c)
    let B : Polynomial (ZMod p) := Polynomial.X ^ p - Polynomial.X
    have hA_monic : A.Monic :=
      Polynomial.monic_prod_of_monic Finset.univ _ (fun c _ => Polynomial.monic_X_sub_C c)
    have hdegXlt : (Polynomial.X : Polynomial (ZMod p)).degree < (Polynomial.X ^ p : Polynomial (ZMod p)).degree := by
      rw [Polynomial.degree_X, Polynomial.degree_X_pow]
      exact_mod_cast (by omega : 1 < p)
    have hB_monic : B.Monic := (Polynomial.monic_X_pow p).sub_of_left hdegXlt
    have hA_deg : A.natDegree = p := by
      change (∏ c ∈ (Finset.univ : Finset (ZMod p)), (Polynomial.X - Polynomial.C c)).natDegree = p
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun c _ => Polynomial.monic_X_sub_C c)]
      simp [ZMod.card]
    have hB_deg : B.natDegree = p := by
      have h1 : (Polynomial.X : Polynomial (ZMod p)).natDegree < (Polynomial.X ^ p : Polynomial (ZMod p)).natDegree := by
        rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
        omega
      rw [show B = Polynomial.X ^ p - Polynomial.X from rfl,
        Polynomial.natDegree_sub_eq_left_of_natDegree_lt h1, Polynomial.natDegree_X_pow]
    have hdvd : A ∣ B := by
      apply Finset.prod_dvd_of_coprime
      · intro c₁ _ c₂ _ hne
        exact hcop c₁ c₂ hne
      · intro c _
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
        simp [B, ZMod.pow_card]
    rcases hdvd with ⟨R, hBR⟩
    have hR_ne : R ≠ 0 := by
      intro hR0
      rw [hR0, mul_zero] at hBR
      exact hB_monic.ne_zero hBR
    have hR_deg : R.natDegree = 0 := by
      have hdeg := congrArg Polynomial.natDegree hBR
      rw [hB_deg, Polynomial.natDegree_mul hA_monic.ne_zero hR_ne, hA_deg] at hdeg
      omega
    have hR_lc : R.leadingCoeff = 1 := by
      have hlc := congrArg Polynomial.leadingCoeff hBR
      rw [hB_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hA_monic.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hR_eq : R = 1 := monic_eq_one_of_natDegree_zero hR_lc hR_deg
    rw [hR_eq, mul_one] at hBR
    exact hBR.symm
  let φ : Polynomial (ZMod p) →+* Polynomial (ZMod p) := Polynomial.eval₂RingHom Polynomial.C P
  have h := congrArg φ hprod.symm
  simp only [φ, map_sub, map_pow, map_prod, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_X, Polynomial.eval₂_C] at h
  exact h

private lemma main_reduction (P : Polynomial (ZMod p)) (hPm : P.Monic) (hPdeg : 1 ≤ P.natDegree) :
    lam P * lam (P ^ p - P) = ∏ c ∈ Finset.univ.erase (0 : ZMod p), lam (P - Polynomial.C c) := by
  have hne_all : ∀ c : ZMod p, P - Polynomial.C c ≠ 0 := by
    intro c
    have hdeg_lt : (Polynomial.C c).degree < P.degree := by
      calc
        (Polynomial.C c).degree ≤ (0 : WithBot ℕ) := Polynomial.degree_C_le
        _ < (1 : WithBot ℕ) := by decide
        _ ≤ P.degree := by
          rw [Polynomial.degree_eq_natDegree hPm.ne_zero]
          exact_mod_cast hPdeg
    exact (hPm.sub_of_left hdeg_lt).ne_zero
  rw [frobenius_diff_sub P, lam_finset_prod Finset.univ _ (fun c _ => hne_all c)]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : ZMod p))]
  simp only [map_zero, sub_zero]
  rw [← mul_assoc, lam_mul_self hPm.ne_zero, one_mul]

end OverZMod

end FqLamFrobeniusDiffReductionAux

theorem Conjectures.TwinPrimes.FqLamFrobeniusDiffReduction : (∀ (p : ℕ) [Fact p.Prime] (P : Polynomial (ZMod p)), P.Monic → 1 ≤ P.natDegree →
    let polyOf : ∀ m : ℕ, (Fin m → ZMod p) → Polynomial (ZMod p) := fun m c =>
      Polynomial.X ^ m + ∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
    let μ : Polynomial (ZMod p) → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial (ZMod p)) _ _
    let lam : Polynomial (ZMod p) → ℤ := fun Q =>
      ∑ m ∈ Finset.range (Q.natDegree / 2 + 1),
        ∑ c ∈ @Finset.filter (Fin m → ZMod p) (fun c : Fin m → ZMod p => (polyOf m c) ^ 2 ∣ Q)
            (Classical.decPred _) Finset.univ,
          μ (Q / (polyOf m c) ^ 2)
    lam P * lam (P ^ p - P) = ∏ c ∈ Finset.univ.erase 0, lam (P - Polynomial.C c)) := by
  intro p _ P hPm hPdeg
  dsimp only
  exact FqLamFrobeniusDiffReductionAux.main_reduction P hPm hPdeg
