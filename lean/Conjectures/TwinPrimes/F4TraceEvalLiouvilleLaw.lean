import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace F4TraceEvalLiouvilleLawProof

open scoped BigOperators

private abbrev F2 := ZMod 2
private abbrev Poly2 := Polynomial F2

private noncomputable def P0 : Poly2 := Polynomial.X ^ 2 + Polynomial.X + 1

private noncomputable def polyOf (n : ℕ) (c : Fin n → F2) : Poly2 :=
  Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

private lemma F2_eq_zero_or_one (x : F2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

private lemma polyOf_coeff_lt (n : ℕ) (c : Fin n → F2) {j : ℕ} (hj : j < n) :
    (polyOf n c).coeff j = c ⟨j, hj⟩ := by
  have hsum : (∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff j =
      ∑ i : Fin n, (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff j :=
    map_sum (Polynomial.lcoeff F2 j) _ _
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

private lemma polyOf_coeff_eq (n : ℕ) (c : Fin n → F2) :
    (polyOf n c).coeff n = 1 := by
  have hsum_map : (∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff n =
      ∑ i : Fin n, (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff n :=
    map_sum (Polynomial.lcoeff F2 n) _ _
  rw [polyOf, Polynomial.coeff_add, Polynomial.coeff_X_pow, hsum_map]
  simp only [↓reduceIte]
  have hsum : (∑ i : Fin n, (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff n) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hne : n ≠ (i : ℕ) := Nat.ne_of_gt i.2
    simp [hne]
  rw [hsum, add_zero]

private lemma polyOf_coeff_gt (n : ℕ) (c : Fin n → F2) {j : ℕ} (hj : n < j) :
    (polyOf n c).coeff j = 0 := by
  have hsum_map : (∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff j =
      ∑ i : Fin n, (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).coeff j :=
    map_sum (Polynomial.lcoeff F2 j) _ _
  rw [polyOf, Polynomial.coeff_add, Polynomial.coeff_X_pow, hsum_map]
  have hne : j ≠ n := Nat.ne_of_gt hj
  simp only [hne, ↓reduceIte, zero_add]
  apply Finset.sum_eq_zero
  intro i _
  have hne' : j ≠ (i : ℕ) := Nat.ne_of_gt (lt_trans i.2 hj)
  simp [hne']

private lemma polyOf_natDegree (n : ℕ) (c : Fin n → F2) :
    (polyOf n c).natDegree = n := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    exact polyOf_coeff_gt n c hj
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [polyOf_coeff_eq]
    exact one_ne_zero

private lemma polyOf_monic (n : ℕ) (c : Fin n → F2) :
    (polyOf n c).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, polyOf_natDegree, polyOf_coeff_eq]

private lemma polyOf_injective (n : ℕ) : Function.Injective (polyOf n) := by
  intro c₁ c₂ h
  funext i
  have hc := congrArg (fun p : Poly2 => p.coeff (i : ℕ)) h
  rw [polyOf_coeff_lt n c₁ i.2, polyOf_coeff_lt n c₂ i.2] at hc
  exact hc

private noncomputable def monicFinset (n : ℕ) : Finset Poly2 :=
  Finset.univ.image (polyOf n)

private lemma mem_monicFinset {n : ℕ} {f : Poly2} :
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

private lemma monicFinset_zero : monicFinset 0 = {1} := by
  ext f
  simp only [mem_monicFinset, Finset.mem_singleton]
  constructor
  · rintro ⟨hm, hd⟩
    have h0 : f.coeff 0 = 1 := by rw [← hd]; exact hm.leadingCoeff
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd, h0, map_one]
  · rintro rfl
    exact ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩

private lemma monicFinset_one : monicFinset 1 = {Polynomial.X, Polynomial.X + 1} := by
  ext f
  simp only [mem_monicFinset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hm, hd⟩
    have h1 : f.coeff 1 = 1 := by rw [← hd]; exact hm.leadingCoeff
    have hdeg : ∀ j, 1 < j → f.coeff j = 0 := fun j hj =>
      Polynomial.coeff_eq_zero_of_natDegree_lt (hd.symm ▸ hj)
    have h0 : f.coeff 0 = 0 ∨ f.coeff 0 = 1 := by
      generalize hc0v : f.coeff 0 = c0
      fin_cases c0
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases h0 with hc0 | hc0
    · left
      ext j
      match j with
      | 0 => simp [hc0]
      | 1 => simp [h1]
      | j + 2 =>
        rw [hdeg (j + 2) (by omega), Polynomial.coeff_X]
        simp
    · right
      ext j
      match j with
      | 0 => simp [hc0]
      | 1 =>
        rw [h1, Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_one]
        simp
      | j + 2 =>
        rw [hdeg (j + 2) (by omega), Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_one]
        simp
  · rintro (rfl | rfl)
    · exact ⟨Polynomial.monic_X, Polynomial.natDegree_X⟩
    · refine ⟨?_, ?_⟩
      · simpa [map_one] using Polynomial.monic_X_add_C (1 : F2)
      · simp

private lemma card_monicFinset (n : ℕ) : (monicFinset n).card = 2 ^ n := by
  rw [monicFinset, Finset.card_image_of_injective _ (polyOf_injective n)]
  simp

private lemma monic_of_mul_monic_left {d g : Poly2} (h : (d * g).Monic) (hd : d.Monic) :
    g.Monic := by
  have hlc := h.leadingCoeff
  rw [Polynomial.leadingCoeff_mul, hd.leadingCoeff, one_mul] at hlc
  exact hlc

private lemma exists_monic_prime_power_split :
    ∀ m : ℕ, ∀ f : Poly2, f.natDegree = m → f.Monic → 1 ≤ f.natDegree →
      ∃ p : Poly2, ∃ e : ℕ, ∃ g : Poly2,
        p.Monic ∧ Irreducible p ∧ 1 ≤ e ∧ g.Monic ∧ ¬ p ∣ g ∧ f = p ^ e * g := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m _ =>
    intro f hdeg hf h1
    have hf0 : f ≠ 0 := hf.ne_zero
    have hf_nu : ¬ IsUnit f := by
      intro hu
      have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    rcases WfDvdMonoid.exists_irreducible_factor hf_nu hf0 with ⟨p₀, hp₀_irr, hp₀_dvd⟩
    have hp₀_ne : p₀ ≠ 0 := hp₀_irr.ne_zero
    have hlc_ne : p₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp₀_ne
    let p : Poly2 := Polynomial.C p₀.leadingCoeff⁻¹ * p₀
    have hp_assoc : Associated p₀ p := by
      refine ⟨⟨Polynomial.C p₀.leadingCoeff⁻¹, Polynomial.C p₀.leadingCoeff,
        by rw [← map_mul, inv_mul_cancel₀ hlc_ne, map_one],
        by rw [← map_mul, mul_inv_cancel₀ hlc_ne, map_one]⟩, ?_⟩
      simp [p, mul_comm]
    have hp_monic : p.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hlc_ne]
    have hp_irr : Irreducible p := hp_assoc.irreducible hp₀_irr
    have hp_deg : 1 ≤ p.natDegree := by
      by_contra hlt
      have h0 : p.natDegree = 0 := by omega
      have h1' : p = 1 := by
        have hc0 : p.coeff 0 = 1 := by rw [← h0]; exact hp_monic.leadingCoeff
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc0, map_one]
      exact hp_irr.not_isUnit (h1' ▸ isUnit_one)
    have hp_dvd : p ∣ f := hp_assoc.dvd_iff_dvd_left.mp hp₀_dvd
    rcases hp_dvd with ⟨f₁, hf₁⟩
    have hf₁_monic : f₁.Monic := monic_of_mul_monic_left (hf₁ ▸ hf) hp_monic
    have hsplit : ∀ k : ℕ, ∀ h : Poly2, h.natDegree = k → h.Monic →
        ∃ e : ℕ, ∃ g : Poly2, g.Monic ∧ ¬ p ∣ g ∧ h = p ^ e * g := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ihk =>
        intro h hkdeg hhm
        by_cases hph : p ∣ h
        · rcases hph with ⟨h₁, hh₁⟩
          have hh₁_monic : h₁.Monic := monic_of_mul_monic_left (hh₁ ▸ hhm) hp_monic
          have hh₁_lt : h₁.natDegree < k := by
            have hm := congrArg Polynomial.natDegree hh₁
            rw [hkdeg, Polynomial.natDegree_mul hp_monic.ne_zero hh₁_monic.ne_zero] at hm
            omega
          rcases ihk h₁.natDegree hh₁_lt h₁ rfl hh₁_monic with ⟨e, g, hgm, hng, heq⟩
          refine ⟨e + 1, g, hgm, hng, ?_⟩
          rw [hh₁, heq, pow_succ']
          ring
        · exact ⟨0, h, hhm, hph, by simp⟩
    rcases hsplit f₁.natDegree f₁ rfl hf₁_monic with ⟨e, g, hgm, hng, heq⟩
    refine ⟨p, e + 1, g, hp_monic, hp_irr, by omega, hgm, hng, ?_⟩
    rw [hf₁, heq, pow_succ']
    ring

private lemma monic_dvd_prime_pow_mul {p g : Poly2}
    (hp_monic : p.Monic) (hp_irr : Irreducible p) (_hng : ¬ p ∣ g) :
    ∀ e : ℕ, ∀ d : Poly2, d.Monic → d ∣ p ^ e * g →
      ∃ j : ℕ, j ≤ e ∧ ∃ d' : Poly2, d'.Monic ∧ d' ∣ g ∧ d = p ^ j * d' := by
  have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
  intro e
  induction e with
  | zero =>
    intro d hdm hdvd
    exact ⟨0, le_rfl, d, hdm, by simpa using hdvd, by simp⟩
  | succ e ih =>
    intro d hdm hdvd
    by_cases hpd : p ∣ d
    · rcases hpd with ⟨d₁, rfl⟩
      have hd₁_monic : d₁.Monic := monic_of_mul_monic_left hdm hp_monic
      have hd₁_dvd : d₁ ∣ p ^ e * g := by
        rw [pow_succ', mul_assoc] at hdvd
        exact (mul_dvd_mul_iff_left hp_monic.ne_zero).mp hdvd
      rcases ih d₁ hd₁_monic hd₁_dvd with ⟨j, hje, d', hd'm, hd'g, heq⟩
      refine ⟨j + 1, by omega, d', hd'm, hd'g, ?_⟩
      rw [heq, pow_succ', mul_assoc]
    · have hdvd' : d ∣ p ^ e * g := by
        rcases hdvd with ⟨q, hq⟩
        have hp_dq : p ∣ d * q := by
          rw [← hq, pow_succ', mul_assoc]
          exact dvd_mul_right p _
        rcases hp_prime.dvd_or_dvd hp_dq with hpd' | hpq
        · exact False.elim (hpd hpd')
        · rcases hpq with ⟨q₁, rfl⟩
          refine ⟨q₁, ?_⟩
          apply mul_left_cancel₀ hp_monic.ne_zero
          calc
            p * (p ^ e * g) = p ^ (e + 1) * g := by rw [pow_succ', mul_assoc]
            _ = d * (p * q₁) := hq
            _ = p * (d * q₁) := by ring
      rcases ih d hdm hdvd' with ⟨j, hje, d', hd'm, hd'g, heq⟩
      exact ⟨j, by omega, d', hd'm, hd'g, heq⟩

private lemma isRelPrime_prime_pow_of_not_dvd {p d' : Poly2}
    (hp_irr : Irreducible p) (hnd : ¬ p ∣ d') (j : ℕ) :
    IsRelPrime (p ^ j) d' := by
  intro u hu1 hu2
  by_contra hnu
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0] at hu1
    have hpow0 : p ^ j = 0 := zero_dvd_iff.mp hu1
    exact pow_ne_zero j hp_irr.ne_zero hpow0
  rcases WfDvdMonoid.exists_irreducible_factor hnu hu0 with ⟨q, hq_irr, hq_u⟩
  have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
  have hq_pj : q ∣ p ^ j := dvd_trans hq_u hu1
  have hq_p : q ∣ p := hq_prime.dvd_of_dvd_pow hq_pj
  rcases hq_p with ⟨v, hv⟩
  have hv_unit : IsUnit v := by
    rcases hp_irr.isUnit_or_isUnit hv with hqu | hvu
    · exact False.elim (hq_irr.not_isUnit hqu)
    · exact hvu
  have hp_q : p ∣ q := by
    rcases hv_unit with ⟨u₀, rfl⟩
    refine ⟨(u₀⁻¹ : Poly2ˣ), ?_⟩
    rw [hv, mul_assoc, Units.mul_inv, mul_one]
  exact hnd (dvd_trans hp_q (dvd_trans hq_u hu2))

private lemma sum_moebius_prime_pow {p : Poly2} (hp_irr : Irreducible p)
    {e : ℕ} (he : 1 ≤ e) :
    (∑ j : Fin (e + 1), UniqueFactorizationMonoid.moebius (p ^ (j : ℕ))) = 0 := by
  let f : ℕ → ℤ := fun j => UniqueFactorizationMonoid.moebius (p ^ j)
  change (∑ j : Fin (e + 1), f (j : ℕ)) = 0
  rw [Fin.sum_univ_eq_sum_range f (e + 1)]
  have hsplit : e + 1 = 2 + (e - 1) := by omega
  rw [hsplit, Finset.sum_range_add]
  have hrest : (∑ x ∈ Finset.range (e - 1), f (2 + x)) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    apply UniqueFactorizationMonoid.moebius_of_not_squarefree
    intro hsq
    have hdvd : p * p ∣ p ^ (2 + x) := by
      rw [pow_add, pow_two]
      exact dvd_mul_right (p * p) (p ^ x)
    exact hp_irr.not_isUnit (hsq p hdvd)
  rw [hrest, add_zero]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, f, pow_zero, pow_one,
    UniqueFactorizationMonoid.moebius_one, hp_irr.moebius_eq]
  ring

private noncomputable def monicDivisors (f : Poly2) : Finset Poly2 :=
  open Classical in
  (Finset.range (f.natDegree + 1)).biUnion (fun k => (monicFinset k).filter (fun d => d ∣ f))

private lemma mem_monicDivisors {f d : Poly2} (hf : f ≠ 0) :
    d ∈ monicDivisors f ↔ d.Monic ∧ d ∣ f := by
  classical
  simp only [monicDivisors, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, mem_monicFinset]
  constructor
  · rintro ⟨_, _, ⟨hm, _⟩, hdvd⟩
    exact ⟨hm, hdvd⟩
  · rintro ⟨hm, hdvd⟩
    have hle := Polynomial.natDegree_le_of_dvd hdvd hf
    exact ⟨d.natDegree, by omega, ⟨hm, rfl⟩, hdvd⟩

private lemma sum_moebius_monicDivisors {f : Poly2} (hf : f.Monic) (hdeg : 1 ≤ f.natDegree) :
    (∑ d ∈ monicDivisors f, UniqueFactorizationMonoid.moebius d) = 0 := by
  rcases exists_monic_prime_power_split f.natDegree f rfl hf hdeg with
    ⟨p, e, g, hp_monic, hp_irr, he, hg_monic, hng, rfl⟩
  let S : Finset (Fin (e + 1) × Poly2) := Finset.univ ×ˢ monicDivisors g
  let ψ : Fin (e + 1) × Poly2 → Poly2 := fun x => p ^ (x.1 : ℕ) * x.2
  have himg : S.image ψ = monicDivisors (p ^ e * g) := by
    ext d
    simp only [Finset.mem_image, S, Finset.mem_product, Finset.mem_univ, true_and,
      mem_monicDivisors (mul_ne_zero (pow_ne_zero e hp_monic.ne_zero) hg_monic.ne_zero),
      mem_monicDivisors hg_monic.ne_zero, ψ]
    constructor
    · rintro ⟨⟨j, d'⟩, ⟨hd'm, hd'g⟩, rfl⟩
      refine ⟨(hp_monic.pow _).mul hd'm, ?_⟩
      exact mul_dvd_mul (pow_dvd_pow p (by omega)) hd'g
    · rintro ⟨hdm, hdvd⟩
      rcases monic_dvd_prime_pow_mul hp_monic hp_irr hng e d hdm hdvd with
        ⟨j, hje, d', hd'm, hd'g, rfl⟩
      exact ⟨⟨⟨j, by omega⟩, d'⟩, ⟨hd'm, hd'g⟩, rfl⟩
  have hinj : Set.InjOn ψ (S : Set (Fin (e + 1) × Poly2)) := by
    rintro ⟨j₁, d₁⟩ h₁ ⟨j₂, d₂⟩ h₂ heq
    simp only [Finset.mem_coe, S, Finset.mem_product, Finset.mem_univ, true_and,
      mem_monicDivisors hg_monic.ne_zero] at h₁ h₂
    simp only [ψ] at heq
    have hnd1 : ¬ p ∣ d₁ := fun h => hng (dvd_trans h h₁.2)
    have hnd2 : ¬ p ∣ d₂ := fun h => hng (dvd_trans h h₂.2)
    have hj_eq : (j₁ : ℕ) = (j₂ : ℕ) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hcancel : d₁ = p ^ ((j₂ : ℕ) - (j₁ : ℕ)) * d₂ := by
          apply mul_left_cancel₀ (pow_ne_zero (j₁ : ℕ) hp_monic.ne_zero)
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
          exact heq
        exact hnd1 (hcancel ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) d₂)
      · have hcancel : d₂ = p ^ ((j₁ : ℕ) - (j₂ : ℕ)) * d₁ := by
          apply mul_left_cancel₀ (pow_ne_zero (j₂ : ℕ) hp_monic.ne_zero)
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (le_of_lt hgt)]
          exact heq.symm
        exact hnd2 (hcancel ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) d₁)
    have hj : j₁ = j₂ := Fin.ext hj_eq
    subst hj
    exact Prod.ext rfl (mul_left_cancel₀ (pow_ne_zero (j₁ : ℕ) hp_monic.ne_zero) heq)
  rw [← himg, Finset.sum_image hinj]
  have hmul :
      (∑ x ∈ S, UniqueFactorizationMonoid.moebius (ψ x)) =
        ∑ x ∈ S, UniqueFactorizationMonoid.moebius (p ^ (x.1 : ℕ)) *
          UniqueFactorizationMonoid.moebius x.2 := by
    apply Finset.sum_congr rfl
    rintro ⟨j, d'⟩ hx
    simp only [S, Finset.mem_product, Finset.mem_univ, true_and,
      mem_monicDivisors hg_monic.ne_zero] at hx
    exact (isRelPrime_prime_pow_of_not_dvd hp_irr (fun h => hng (dvd_trans h hx.2)) (j : ℕ)).moebius_mul
  rw [hmul, Finset.sum_product]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, sum_moebius_prime_pow hp_irr he, zero_mul]

private lemma sum_double_filter {n : ℕ} (hn : 1 ≤ n) (Q : Poly2 → Prop) [DecidablePred Q] :
    (∑ k ∈ Finset.range (n + 1),
      ∑ d ∈ monicFinset k,
        ∑ _g ∈ (monicFinset (n - k)).filter (fun g => Q (d * g)),
          UniqueFactorizationMonoid.moebius d) = 0 := by
  have hzero :
      (∑ f ∈ (monicFinset n).filter Q,
        ∑ d ∈ monicDivisors f, UniqueFactorizationMonoid.moebius d) = 0 := by
    apply Finset.sum_eq_zero
    intro f hf
    rw [Finset.mem_filter, mem_monicFinset] at hf
    exact sum_moebius_monicDivisors hf.1.1 (hf.1.2.symm ▸ hn)
  rw [← hzero]
  let T₁ : Finset (Σ k : ℕ, (Σ d : Poly2, Poly2)) :=
    (Finset.range (n + 1)).sigma (fun k =>
      (monicFinset k).sigma (fun d => (monicFinset (n - k)).filter (fun g => Q (d * g))))
  let T₂ : Finset (Σ f : Poly2, Poly2) :=
    ((monicFinset n).filter Q).sigma (fun f => monicDivisors f)
  have hL :
      (∑ k ∈ Finset.range (n + 1),
        ∑ d ∈ monicFinset k,
          ∑ g ∈ (monicFinset (n - k)).filter (fun g => Q (d * g)),
            UniqueFactorizationMonoid.moebius d) =
        ∑ x ∈ T₁, UniqueFactorizationMonoid.moebius x.2.1 := by
    simp only [T₁, Finset.sum_sigma']
  have hR :
      (∑ f ∈ (monicFinset n).filter Q,
        ∑ d ∈ monicDivisors f, UniqueFactorizationMonoid.moebius d) =
        ∑ y ∈ T₂, UniqueFactorizationMonoid.moebius y.2 := by
    simp only [T₂, Finset.sum_sigma']
  rw [hL, hR]
  refine Finset.sum_bij (fun x _ => ⟨x.2.1 * x.2.2, x.2.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨k, ⟨d, g⟩⟩ hx
    simp only [T₁, T₂, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, mem_monicFinset] at hx ⊢
    rcases hx with ⟨hk, ⟨hdm, hdd⟩, ⟨hgm, hgd⟩, hQ⟩
    have hmul_m : (d * g).Monic := hdm.mul hgm
    have hmul_d : (d * g).natDegree = n := by
      rw [Polynomial.natDegree_mul hdm.ne_zero hgm.ne_zero, hdd, hgd]
      omega
    refine ⟨⟨⟨hmul_m, hmul_d⟩, hQ⟩, ?_⟩
    rw [mem_monicDivisors hmul_m.ne_zero]
    exact ⟨hdm, dvd_mul_right d g⟩
  · rintro ⟨k₁, ⟨d₁, g₁⟩⟩ h₁ ⟨k₂, ⟨d₂, g₂⟩⟩ h₂ heq
    simp only [T₁, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, mem_monicFinset] at h₁ h₂
    have hd : d₁ = d₂ := congrArg Sigma.snd heq
    have hmul : d₁ * g₁ = d₂ * g₂ := congrArg Sigma.fst heq
    subst hd
    have hg : g₁ = g₂ := mul_left_cancel₀ h₁.2.1.1.ne_zero hmul
    have hk : k₁ = k₂ := h₁.2.1.2.symm.trans h₂.2.1.2
    subst hk
    subst hg
    rfl
  · rintro ⟨f, d⟩ hy
    simp only [T₂, Finset.mem_sigma, Finset.mem_filter, mem_monicFinset] at hy
    rcases hy with ⟨⟨⟨hfm, hfd⟩, hQ⟩, hd_div⟩
    rw [mem_monicDivisors hfm.ne_zero] at hd_div
    rcases hd_div with ⟨hdm, ⟨g, hfg⟩⟩
    have hgm : g.Monic := monic_of_mul_monic_left (hfg ▸ hfm) hdm
    have hdeg_add : d.natDegree + g.natDegree = n := by
      have hm := congrArg Polynomial.natDegree hfg
      rw [hfd, Polynomial.natDegree_mul hdm.ne_zero hgm.ne_zero] at hm
      exact hm.symm
    refine ⟨⟨d.natDegree, ⟨d, g⟩⟩, ?_, ?_⟩
    · simp only [T₁, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, mem_monicFinset]
      refine ⟨by omega, ⟨hdm, trivial⟩, ⟨hgm, by omega⟩, hfg ▸ hQ⟩
    · exact Sigma.ext hfg.symm (heq_of_eq rfl)
  · intro x _
    rfl

-- Properties of P0 = X^2 + X + 1 and residue classes mod P0

private lemma P0_natDegree : P0.natDegree = 2 := by
  unfold P0
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
    have h1 : j ≠ 2 := by omega
    have h2 : (1 : ℕ) ≠ j := by omega
    have h3 : j ≠ 0 := by omega
    simp [h1, h2, h3]
  · simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]

private lemma P0_monic : P0.Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, P0_natDegree]
  unfold P0
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]

private lemma P0_ne_zero : P0 ≠ 0 := P0_monic.ne_zero

private noncomputable def linPoly (u : F2 × F2) : Poly2 :=
  Polynomial.C u.1 + Polynomial.C u.2 * Polynomial.X

private lemma linPoly_coeff_zero (u : F2 × F2) : (linPoly u).coeff 0 = u.1 := by
  simp [linPoly]

private lemma linPoly_coeff_one (u : F2 × F2) : (linPoly u).coeff 1 = u.2 := by
  simp [linPoly]

private lemma linPoly_coeff_ge_two (u : F2 × F2) {j : ℕ} (hj : 2 ≤ j) :
    (linPoly u).coeff j = 0 := by
  simp only [linPoly, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
    Polynomial.coeff_X]
  have h0 : j ≠ 0 := by omega
  have h1 : (1 : ℕ) ≠ j := by omega
  simp [h0, h1]

private lemma linPoly_degree_lt (u : F2 × F2) : (linPoly u).degree < P0.degree := by
  rw [Polynomial.degree_eq_natDegree P0_ne_zero, P0_natDegree]
  by_cases h0 : linPoly u = 0
  · rw [h0]; exact WithBot.bot_lt_coe 2
  · rw [Polynomial.degree_eq_natDegree h0]
    norm_cast
    have hle : (linPoly u).natDegree ≤ 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      exact linPoly_coeff_ge_two u (by omega)
    omega

private lemma eq_linPoly_of_degree_lt {r : Poly2} (hr : r.degree < P0.degree) :
    r = linPoly (r.coeff 0, r.coeff 1) := by
  rw [Polynomial.degree_eq_natDegree P0_ne_zero, P0_natDegree] at hr
  ext j
  match j with
  | 0 => simp [linPoly]
  | 1 => simp [linPoly]
  | j + 2 =>
    rw [linPoly_coeff_ge_two _ (by omega)]
    apply Polynomial.coeff_eq_zero_of_degree_lt
    exact lt_of_lt_of_le hr (by norm_cast; omega)

private noncomputable def resClass (f : Poly2) : F2 × F2 :=
  ((f % P0).coeff 0, (f % P0).coeff 1)

private lemma mod_P0_eq_linPoly (f : Poly2) : f % P0 = linPoly (resClass f) :=
  eq_linPoly_of_degree_lt (Polynomial.degree_mod_lt f P0_ne_zero)

private lemma mod_P0_add_mul (q r : Poly2) (hr : r.degree < P0.degree) :
    (q * P0 + r) % P0 = r := by
  have hdiv := EuclideanDomain.div_add_mod (q * P0 + r) P0
  have heq : P0 * ((q * P0 + r) / P0 - q) = r - (q * P0 + r) % P0 := by
    linear_combination hdiv
  have hrem_lt : ((q * P0 + r) % P0).degree < P0.degree :=
    Polynomial.degree_mod_lt (q * P0 + r) P0_ne_zero
  have hsub_lt : (r - (q * P0 + r) % P0).degree < P0.degree :=
    lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hr hrem_lt)
  have hzero : (q * P0 + r) / P0 - q = 0 := by
    by_contra hne
    have hdeg_lhs : P0.degree ≤ (P0 * ((q * P0 + r) / P0 - q)).degree := by
      rw [Polynomial.degree_mul]
      have h0 : (0 : WithBot ℕ) ≤ ((q * P0 + r) / P0 - q).degree :=
        Polynomial.zero_le_degree_iff.mpr hne
      simpa [add_comm] using add_le_add_left h0 P0.degree
    rw [heq] at hdeg_lhs
    exact not_lt_of_ge hdeg_lhs hsub_lt
  rw [hzero, mul_zero] at heq
  exact (sub_eq_zero.mp heq.symm).symm

private lemma resClass_linPoly (u : F2 × F2) : resClass (linPoly u) = u := by
  have hmod : linPoly u % P0 = linPoly u := by
    simpa using mod_P0_add_mul 0 (linPoly u) (linPoly_degree_lt u)
  simp [resClass, hmod, linPoly_coeff_zero, linPoly_coeff_one]

private lemma resClass_add_mul_P0 (q : Poly2) (u : F2 × F2) :
    resClass (q * P0 + linPoly u) = u := by
  have hmod : (q * P0 + linPoly u) % P0 = linPoly u :=
    mod_P0_add_mul q (linPoly u) (linPoly_degree_lt u)
  simp [resClass, hmod, linPoly_coeff_zero, linPoly_coeff_one]

private def f4Mul (u v : F2 × F2) : F2 × F2 :=
  (u.1 * v.1 + u.2 * v.2, u.1 * v.2 + u.2 * v.1 + u.2 * v.2)

private lemma resClass_mul (f g : Poly2) : resClass (f * g) = f4Mul (resClass f) (resClass g) := by
  have hf : f = (f / P0) * P0 + linPoly (resClass f) := by
    have h := EuclideanDomain.div_add_mod f P0
    rw [mod_P0_eq_linPoly f, mul_comm] at h
    exact h.symm
  have hg : g = (g / P0) * P0 + linPoly (resClass g) := by
    have h := EuclideanDomain.div_add_mod g P0
    rw [mod_P0_eq_linPoly g, mul_comm] at h
    exact h.symm
  have hlin : linPoly (resClass f) * linPoly (resClass g) =
      Polynomial.C ((resClass f).2 * (resClass g).2) * P0 +
        linPoly (f4Mul (resClass f) (resClass g)) := by
    rcases resClass f with ⟨a₁, b₁⟩
    rcases resClass g with ⟨a₂, b₂⟩
    unfold linPoly f4Mul P0
    have h2 : ∀ x : F2, x + x = 0 := by intro x; fin_cases x <;> decide
    have h2p : ∀ p : Poly2, p + p = 0 := by
      intro p; ext j; simp [h2]
    have hsub : ∀ p q : Poly2, p = q ↔ p + q = 0 := by
      intro p q
      constructor
      · rintro rfl; exact h2p p
      · intro h
        calc
          p = p + 0 := (add_zero p).symm
          _ = p + (q + q) := by rw [h2p q]
          _ = (p + q) + q := by rw [add_assoc]
          _ = 0 + q := by rw [h]
          _ = q := zero_add q
    rw [hsub]
    have hkey :
        (Polynomial.C a₁ + Polynomial.C b₁ * Polynomial.X) *
            (Polynomial.C a₂ + Polynomial.C b₂ * Polynomial.X) +
          (Polynomial.C (b₁ * b₂) * (Polynomial.X ^ 2 + Polynomial.X + 1) +
            (Polynomial.C (a₁ * a₂ + b₁ * b₂) +
              Polynomial.C (a₁ * b₂ + b₁ * a₂ + b₁ * b₂) * Polynomial.X)) =
        (Polynomial.C (a₁ * a₂) + Polynomial.C (a₁ * a₂)) +
          (Polynomial.C (b₁ * b₂) + Polynomial.C (b₁ * b₂)) +
          (Polynomial.C (b₁ * b₂) * Polynomial.X ^ 2 + Polynomial.C (b₁ * b₂) * Polynomial.X ^ 2) +
          (Polynomial.C (a₁ * b₂) * Polynomial.X + Polynomial.C (a₁ * b₂) * Polynomial.X) +
          (Polynomial.C (b₁ * a₂) * Polynomial.X + Polynomial.C (b₁ * a₂) * Polynomial.X) +
          (Polynomial.C (b₁ * b₂) * Polynomial.X + Polynomial.C (b₁ * b₂) * Polynomial.X) := by
      simp only [map_add, map_mul]
      ring
    rw [hkey]
    simp only [h2p]
  have hfg : f * g =
      ((f / P0) * (g / P0) * P0 + (f / P0) * linPoly (resClass g) +
        (g / P0) * linPoly (resClass f) + Polynomial.C ((resClass f).2 * (resClass g).2)) * P0 +
        linPoly (f4Mul (resClass f) (resClass g)) := by
    calc
      f * g = ((f / P0) * P0 + linPoly (resClass f)) * ((g / P0) * P0 + linPoly (resClass g)) := by
        conv_lhs => rw [hf, hg]
      _ = ((f / P0) * (g / P0) * P0 + (f / P0) * linPoly (resClass g) +
            (g / P0) * linPoly (resClass f)) * P0 +
            linPoly (resClass f) * linPoly (resClass g) := by ring
      _ = _ := by rw [hlin]; ring
  rw [hfg, resClass_add_mul_P0]

private lemma eval_sum_mod_P0 (f : Poly2) :
    (f % P0).eval 0 + (f % P0).eval 1 = (resClass f).2 := by
  rw [mod_P0_eq_linPoly f]
  unfold linPoly
  simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
    mul_zero, add_zero, mul_one]
  have h2 : ∀ x : F2, x + x = 0 := by intro x; fin_cases x <;> decide
  rw [← add_assoc, h2, zero_add]

private lemma card_monicFinset_resClass {m : ℕ} (hm : 2 ≤ m) (u : F2 × F2) :
    ((monicFinset m).filter (fun g => resClass g = u)).card = 2 ^ (m - 2) := by
  have hbij :
      ((monicFinset m).filter (fun g => resClass g = u)).card = (monicFinset (m - 2)).card := by
    symm
    refine Finset.card_bij (fun q _ => q * P0 + linPoly u) ?_ ?_ ?_
    · intro q hq
      rw [mem_monicFinset] at hq
      rw [Finset.mem_filter, mem_monicFinset]
      have hqP_mon : (q * P0).Monic := hq.1.mul P0_monic
      have hqP_deg : (q * P0).natDegree = m := by
        rw [Polynomial.natDegree_mul hq.1.ne_zero P0_ne_zero, hq.2, P0_natDegree]
        omega
      have hlt : (linPoly u).natDegree < (q * P0).natDegree := by
        have h1 : (linPoly u).natDegree ≤ 1 := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro j hj
          exact linPoly_coeff_ge_two u (by omega)
        omega
      have hdeg_add : (q * P0 + linPoly u).natDegree = m := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hqP_deg]
      have hmon_add : (q * P0 + linPoly u).Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_add, Polynomial.coeff_add,
          linPoly_coeff_ge_two u hm, add_zero, ← hqP_deg]
        exact hqP_mon.leadingCoeff
      exact ⟨⟨hmon_add, hdeg_add⟩, resClass_add_mul_P0 q u⟩
    · intro q₁ _ q₂ _ heq
      have hsub : q₁ * P0 = q₂ * P0 := add_right_cancel heq
      exact mul_right_cancel₀ P0_ne_zero hsub
    · intro g hg
      rw [Finset.mem_filter, mem_monicFinset] at hg
      have hdiv : g = (g / P0) * P0 + g % P0 := by
        have h := EuclideanDomain.div_add_mod g P0
        rw [mul_comm] at h
        exact h.symm
      have hrem : g % P0 = linPoly u := by
        rw [mod_P0_eq_linPoly g, hg.2]
      rw [hrem] at hdiv
      have hq_mon : (g / P0).Monic := by
        have hqP_eq : (g / P0) * P0 = g - linPoly u := eq_sub_of_add_eq hdiv.symm
        have hlt : (linPoly u).natDegree < g.natDegree := by
          have h1 : (linPoly u).natDegree ≤ 1 := by
            rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
            intro j hj
            exact linPoly_coeff_ge_two u (by omega)
          omega
        have hdeg_qP : ((g / P0) * P0).natDegree = m := by
          rw [hqP_eq, sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using hlt), hg.1.2]
        have hmon_qP : ((g / P0) * P0).Monic := by
          rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_qP, hqP_eq, Polynomial.coeff_sub,
            linPoly_coeff_ge_two u hm, sub_zero, ← hg.1.2]
          exact hg.1.1.leadingCoeff
        exact Polynomial.Monic.of_mul_monic_right P0_monic hmon_qP
      have hq_deg : (g / P0).natDegree = m - 2 := by
        have hqP_eq : (g / P0) * P0 = g - linPoly u := eq_sub_of_add_eq hdiv.symm
        have hlt : (linPoly u).natDegree < g.natDegree := by
          have h1 : (linPoly u).natDegree ≤ 1 := by
            rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
            intro j hj
            exact linPoly_coeff_ge_two u (by omega)
          omega
        have hdeg_qP : ((g / P0) * P0).natDegree = m := by
          rw [hqP_eq, sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using hlt), hg.1.2]
        rw [Polynomial.natDegree_mul hq_mon.ne_zero P0_ne_zero, P0_natDegree] at hdeg_qP
        omega
      refine ⟨g / P0, mem_monicFinset.mpr ⟨hq_mon, hq_deg⟩, hdiv.symm⟩
  rw [hbij, card_monicFinset]

private lemma card_monicFinset_resClass_zero (u : F2 × F2) :
    ((monicFinset 0).filter (fun g => resClass g = u)).card = if u = (1, 0) then 1 else 0 := by
  have h1 : resClass 1 = (1, 0) := by
    have h : (1 : Poly2) = linPoly (1, 0) := by simp [linPoly]
    rw [h, resClass_linPoly]
  rw [monicFinset_zero]
  by_cases hu : u = (1, 0)
  · subst hu
    simp [Finset.filter_singleton, h1]
  · have hne : resClass 1 ≠ u := fun h => hu (h.symm.trans h1)
    simp [Finset.filter_singleton, hu, hne]

private lemma card_monicFinset_resClass_one (u : F2 × F2) :
    ((monicFinset 1).filter (fun g => resClass g = u)).card =
      if u = (0, 1) ∨ u = (1, 1) then 1 else 0 := by
  have hX : resClass Polynomial.X = (0, 1) := by
    have h : (Polynomial.X : Poly2) = linPoly (0, 1) := by simp [linPoly]
    rw [h, resClass_linPoly]
  have hX1 : resClass (Polynomial.X + 1) = (1, 1) := by
    have h : (Polynomial.X + 1 : Poly2) = linPoly (1, 1) := by simp [linPoly, add_comm]
    rw [h, resClass_linPoly]
  rw [monicFinset_one]
  rcases u with ⟨a, b⟩
  rcases F2_eq_zero_or_one a with rfl | rfl <;> rcases F2_eq_zero_or_one b with rfl | rfl <;>
    simp [Finset.filter_insert, Finset.filter_singleton, hX, hX1]

-- Definitions of total and class-filtered Moebius sums

private noncomputable def Stot (n : ℕ) : ℤ :=
  ∑ f ∈ monicFinset n, UniqueFactorizationMonoid.moebius f

private noncomputable def A (u : F2 × F2) (n : ℕ) : ℤ :=
  ∑ f ∈ (monicFinset n).filter (fun f => resClass f = u), UniqueFactorizationMonoid.moebius f

private noncomputable def Scop (n : ℕ) : ℤ :=
  A (1, 0) n + A (0, 1) n + A (1, 1) n

private noncomputable def Dseq (n : ℕ) : ℤ :=
  2 * A (1, 0) n - A (0, 1) n - A (1, 1) n

private lemma sum_F2_prod (f : F2 × F2 → ℤ) :
    (∑ u : F2 × F2, f u) = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := by
  rw [Fintype.sum_prod_type]
  have h2 : ∀ g : F2 → ℤ, (∑ x : F2, g x) = g 0 + g 1 := fun g => by
    change (∑ x : Fin 2, g x) = g 0 + g 1
    exact Fin.sum_univ_two g
  rw [h2, h2, h2]
  ring

private lemma Stot_eq_sum_A (n : ℕ) :
    Stot n = A (0, 0) n + A (1, 0) n + A (0, 1) n + A (1, 1) n := by
  have hpart :
      Stot n = ∑ u : F2 × F2, A u n := by
    rw [Stot]
    exact (Finset.sum_fiberwise_of_maps_to (s := monicFinset n) (t := (Finset.univ : Finset (F2 × F2)))
      (g := resClass) (f := UniqueFactorizationMonoid.moebius) (fun _ _ => Finset.mem_univ _)).symm
  rw [hpart, sum_F2_prod]
  ring

private lemma Stot_zero : Stot 0 = 1 := by
  simp [Stot, monicFinset_zero]

private lemma Stot_conv {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.range (n + 1), Stot k * (2 : ℤ) ^ (n - k)) = 0 := by
  have h := sum_double_filter hn (fun _ => True)
  have hsimp :
      (∑ k ∈ Finset.range (n + 1),
        ∑ d ∈ monicFinset k,
          ∑ _g ∈ (monicFinset (n - k)).filter (fun _ => True),
            UniqueFactorizationMonoid.moebius d) =
      ∑ k ∈ Finset.range (n + 1), Stot k * (2 : ℤ) ^ (n - k) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [Stot, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    simp only [Finset.filter_true, Finset.sum_const, nsmul_eq_mul, card_monicFinset]
    push_cast
    ring
  rw [← hsimp]
  exact h

private lemma Stot_one : Stot 1 = -2 := by
  have h := Stot_conv (n := 1) le_rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
    pow_one, pow_zero, mul_one, Stot_zero] at h
  linarith

private lemma Stot_ge_two {n : ℕ} (hn : 2 ≤ n) : Stot n = 0 := by
  have h1 := Stot_conv (n := n) (by omega)
  have h2 := Stot_conv (n := n - 1) (by omega)
  have hsplit :
      (∑ k ∈ Finset.range (n + 1), Stot k * (2 : ℤ) ^ (n - k)) =
        Stot n + 2 * (∑ k ∈ Finset.range n, Stot k * (2 : ℤ) ^ (n - 1 - k)) := by
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    have hexp : n - k = (n - 1 - k) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  have hn1 : n - 1 + 1 = n := by omega
  rw [hn1] at h2
  rw [hsplit, h2, mul_zero, add_zero] at h1
  exact h1

private lemma A_zero_vals :
    A (0, 0) 0 = 0 ∧ A (1, 0) 0 = 1 ∧ A (0, 1) 0 = 0 ∧ A (1, 1) 0 = 0 := by
  have h1 : resClass 1 = (1, 0) := by
    have h : (1 : Poly2) = linPoly (1, 0) := by simp [linPoly]
    rw [h, resClass_linPoly]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [A, monicFinset_zero, Finset.filter_singleton, h1]

private lemma A_unit_conv {n : ℕ} (hn : 1 ≤ n) (u : F2 × F2) :
    (∑ k ∈ Finset.range (n + 1),
      ∑ v : F2 × F2,
        A v k * (∑ w ∈ (Finset.univ : Finset (F2 × F2)).filter (fun w => f4Mul v w = u),
          (((monicFinset (n - k)).filter (fun g => resClass g = w)).card : ℤ))) = 0 := by
  have h := sum_double_filter hn (fun f => resClass f = u)
  rw [← h]
  apply Finset.sum_congr rfl
  intro k _
  have hfib :
      (∑ d ∈ monicFinset k,
        ∑ g ∈ (monicFinset (n - k)).filter (fun g => resClass (d * g) = u),
          UniqueFactorizationMonoid.moebius d) =
      ∑ v : F2 × F2, ∑ d ∈ (monicFinset k).filter (fun d => resClass d = v),
        ∑ g ∈ (monicFinset (n - k)).filter (fun g => resClass (d * g) = u),
          UniqueFactorizationMonoid.moebius d := by
    exact (Finset.sum_fiberwise_of_maps_to (s := monicFinset k)
      (t := (Finset.univ : Finset (F2 × F2))) (g := resClass)
      (f := fun d => ∑ g ∈ (monicFinset (n - k)).filter (fun g => resClass (d * g) = u),
        UniqueFactorizationMonoid.moebius d)
      (fun _ _ => Finset.mem_univ _)).symm
  rw [hfib]
  apply Finset.sum_congr rfl
  intro v _
  rw [A, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.mem_filter] at hd
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hcard :
      ((monicFinset (n - k)).filter (fun g => resClass (d * g) = u)).card =
        ∑ w ∈ (Finset.univ : Finset (F2 × F2)).filter (fun w => f4Mul v w = u),
          ((monicFinset (n - k)).filter (fun g => resClass g = w)).card := by
    have hfilt :
        (monicFinset (n - k)).filter (fun g => resClass (d * g) = u) =
          ((Finset.univ : Finset (F2 × F2)).filter (fun w => f4Mul v w = u)).biUnion
            (fun w => (monicFinset (n - k)).filter (fun g => resClass g = w)) := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, resClass_mul, hd.2]
      constructor
      · intro hg
        exact ⟨resClass g, hg.2, hg.1, rfl⟩
      · rintro ⟨w, hwu, hgm, hgw⟩
        exact ⟨hgm, hgw ▸ hwu⟩
    rw [hfilt, Finset.card_biUnion]
    intro w₁ _ w₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro g h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  rw [hcard]
  push_cast
  rfl

private lemma f4_filter_zero (v u : F2 × F2) :
    (∑ w ∈ (Finset.univ : Finset (F2 × F2)).filter (fun w => f4Mul v w = u),
      (if w = (1, 0) then (1 : ℤ) else 0)) = if v = u then 1 else 0 := by
  rcases v with ⟨v1, v2⟩
  rcases u with ⟨u1, u2⟩
  fin_cases v1 <;> fin_cases v2 <;> fin_cases u1 <;> fin_cases u2 <;> decide

private lemma f4_filter_one (v u : F2 × F2) :
    (∑ w ∈ (Finset.univ : Finset (F2 × F2)).filter (fun w => f4Mul v w = u),
      (if w = (0, 1) ∨ w = (1, 1) then (1 : ℤ) else 0)) =
    if u = (0, 0) then (if v = (0, 0) then 2 else 0)
    else if v = (0, 0) ∨ v = u then 0 else 1 := by
  rcases v with ⟨v1, v2⟩
  rcases u with ⟨u1, u2⟩
  fin_cases v1 <;> fin_cases v2 <;> fin_cases u1 <;> fin_cases u2 <;> decide

private lemma f4_filter_count (v u : F2 × F2) (hu : u ≠ (0, 0)) :
    (((Finset.univ : Finset (F2 × F2)).filter (fun w => f4Mul v w = u)).card : ℤ) =
    if v = (0, 0) then 0 else 1 := by
  rcases u with ⟨u1, u2⟩
  fin_cases u1 <;> fin_cases u2
  · exact absurd rfl hu
  · rcases v with ⟨v1, v2⟩; fin_cases v1 <;> fin_cases v2 <;> decide
  · rcases v with ⟨v1, v2⟩; fin_cases v1 <;> fin_cases v2 <;> decide
  · rcases v with ⟨v1, v2⟩; fin_cases v1 <;> fin_cases v2 <;> decide

private lemma unit_conv_eq_general {n : ℕ} (hn : 1 ≤ n) (u : F2 × F2) (hu : u ≠ (0, 0)) :
    A u n + (Scop (n - 1) - A u (n - 1)) +
      (∑ k ∈ Finset.range (n - 1), Scop k * (2 : ℤ) ^ (n - 2 - k)) = 0 := by
  have h := A_unit_conv hn u
  have hsplit : Finset.range (n + 1) = insert n (insert (n - 1) (Finset.range (n - 1))) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert]; omega
  rw [hsplit] at h
  have hn_not : n ∉ insert (n - 1) (Finset.range (n - 1)) := by
    simp only [Finset.mem_insert, Finset.mem_range]; omega
  have hn1_not : n - 1 ∉ Finset.range (n - 1) := by
    simp only [Finset.mem_range]; omega
  rw [Finset.sum_insert hn_not, Finset.sum_insert hn1_not] at h
  have hterm_n :
      (∑ v : F2 × F2,
        A v n * (∑ w ∈ (Finset.univ : Finset (F2 × F2)).filter (fun w => f4Mul v w = u),
          (((monicFinset (n - n)).filter (fun g => resClass g = w)).card : ℤ))) = A u n := by
    rw [Nat.sub_self]
    have h1 : ∀ v : F2 × F2,
        (∑ w ∈ (Finset.univ : Finset (F2 × F2)).filter (fun w => f4Mul v w = u),
          (((monicFinset 0).filter (fun g => resClass g = w)).card : ℤ)) = if v = u then 1 else 0 := by
      intro v
      have hcast : ∀ w : F2 × F2,
          (((monicFinset 0).filter (fun g => resClass g = w)).card : ℤ) =
            if w = (1, 0) then (1 : ℤ) else 0 := by
        intro w; rw [card_monicFinset_resClass_zero]; split_ifs <;> rfl
      simp_rw [hcast]
      exact f4_filter_zero v u
    simp_rw [h1, sum_F2_prod]
    rcases u with ⟨u1, u2⟩
    rcases F2_eq_zero_or_one u1 with rfl | rfl <;> rcases F2_eq_zero_or_one u2 with rfl | rfl <;>
      simp only [Prod.mk.injEq, zero_ne_one, one_ne_zero, and_false, false_and, and_self,
        ↓reduceIte, mul_zero, mul_one, zero_add, add_zero]
  have hterm_n1 :
      (∑ v : F2 × F2,
        A v (n - 1) * (∑ w ∈ (Finset.univ : Finset (F2 × F2)).filter (fun w => f4Mul v w = u),
          (((monicFinset (n - (n - 1))).filter (fun g => resClass g = w)).card : ℤ))) =
        Scop (n - 1) - A u (n - 1) := by
    have hsub1 : n - (n - 1) = 1 := by omega
    rw [hsub1]
    have h1 : ∀ v : F2 × F2,
        (∑ w ∈ (Finset.univ : Finset (F2 × F2)).filter (fun w => f4Mul v w = u),
          (((monicFinset 1).filter (fun g => resClass g = w)).card : ℤ)) =
        if u = (0, 0) then (if v = (0, 0) then 2 else 0)
        else if v = (0, 0) ∨ v = u then 0 else 1 := by
      intro v
      have hcast : ∀ w : F2 × F2,
          (((monicFinset 1).filter (fun g => resClass g = w)).card : ℤ) =
            if w = (0, 1) ∨ w = (1, 1) then (1 : ℤ) else 0 := by
        intro w; rw [card_monicFinset_resClass_one]; split_ifs <;> rfl
      simp_rw [hcast]
      exact f4_filter_one v u
    simp_rw [h1, sum_F2_prod]
    unfold Scop
    rcases u with ⟨u1, u2⟩
    rcases F2_eq_zero_or_one u1 with rfl | rfl <;> rcases F2_eq_zero_or_one u2 with rfl | rfl
    · exact absurd rfl hu
    · simp only [Prod.mk.injEq, zero_ne_one, one_ne_zero, and_false, false_and, and_self,
        or_false, or_true, ↓reduceIte, mul_zero, mul_one, zero_add]
      ring
    · simp only [Prod.mk.injEq, zero_ne_one, one_ne_zero, and_false, false_and, and_self,
        or_false, or_true, ↓reduceIte, mul_zero, mul_one, zero_add]
      ring
    · simp only [Prod.mk.injEq, zero_ne_one, one_ne_zero, and_false, false_and, and_self,
        or_false, or_true, ↓reduceIte, mul_zero, mul_one, zero_add]
      ring
  have hterm_rest :
      (∑ k ∈ Finset.range (n - 1),
        ∑ v : F2 × F2,
          A v k * (∑ w ∈ (Finset.univ : Finset (F2 × F2)).filter (fun w => f4Mul v w = u),
            (((monicFinset (n - k)).filter (fun g => resClass g = w)).card : ℤ))) =
        ∑ k ∈ Finset.range (n - 1), Scop k * (2 : ℤ) ^ (n - 2 - k) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    have hm : 2 ≤ n - k := by omega
    have hsub : n - k - 2 = n - 2 - k := by omega
    have h1 : ∀ v : F2 × F2,
        (∑ w ∈ (Finset.univ : Finset (F2 × F2)).filter (fun w => f4Mul v w = u),
          (((monicFinset (n - k)).filter (fun g => resClass g = w)).card : ℤ)) =
        (if v = (0, 0) then (0 : ℤ) else 1) * (2 : ℤ) ^ (n - 2 - k) := by
      intro v
      have hcast : ∀ w : F2 × F2,
          (((monicFinset (n - k)).filter (fun g => resClass g = w)).card : ℤ) =
            (2 : ℤ) ^ (n - 2 - k) := by
        intro w; rw [card_monicFinset_resClass hm, hsub]; push_cast; rfl
      simp_rw [hcast, Finset.sum_const, nsmul_eq_mul, f4_filter_count v u hu]
    simp_rw [h1, sum_F2_prod]
    unfold Scop
    simp
    ring
  rw [hterm_n, hterm_n1, hterm_rest] at h
  linarith

private lemma Dseq_eq_two : ∀ n : ℕ, Dseq n = 2 := by
  intro n
  induction n with
  | zero =>
    rcases A_zero_vals with ⟨_, h10, h01, h11⟩
    unfold Dseq
    linarith
  | succ m ih =>
    have h10 := unit_conv_eq_general (n := m + 1) (by omega) (1, 0) (by decide)
    have h01 := unit_conv_eq_general (n := m + 1) (by omega) (0, 1) (by decide)
    have h11 := unit_conv_eq_general (n := m + 1) (by omega) (1, 1) (by decide)
    simp only [Nat.add_sub_cancel] at h10 h01 h11
    have hdiff : Dseq (m + 1) = Dseq m := by
      unfold Dseq
      linarith
    rw [hdiff, ih]

private lemma Scop_conv {n : ℕ} (hn : 1 ≤ n) :
    Scop n + 2 * Scop (n - 1) + 3 * (∑ k ∈ Finset.range (n - 1), Scop k * (2 : ℤ) ^ (n - 2 - k)) = 0 := by
  have h10 := unit_conv_eq_general hn (1, 0) (by decide)
  have h01 := unit_conv_eq_general hn (0, 1) (by decide)
  have h11 := unit_conv_eq_general hn (1, 1) (by decide)
  have hsum : A (1, 0) n + A (0, 1) n + A (1, 1) n = Scop n := rfl
  have hsum1 : A (1, 0) (n - 1) + A (0, 1) (n - 1) + A (1, 1) (n - 1) = Scop (n - 1) := rfl
  linarith

private lemma Scop_formula : ∀ n : ℕ, Scop n = if n % 2 = 0 then 1 else -2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      rcases A_zero_vals with ⟨_, h10, h01, h11⟩
      unfold Scop
      norm_num [h10, h01, h11]
    | 1 =>
      have h1 := Scop_conv (n := 1) (by omega)
      have h0 : Scop 0 = 1 := ih 0 (by omega)
      simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero] at h1
      norm_num
      linarith
    | m + 2 =>
      have hcur := Scop_conv (n := m + 2) (by omega)
      have hprev := Scop_conv (n := m + 1) (by omega)
      have hsplit :
          (∑ k ∈ Finset.range (m + 1), Scop k * (2 : ℤ) ^ (m - k)) =
            Scop m + 2 * (∑ k ∈ Finset.range m, Scop k * (2 : ℤ) ^ (m - 1 - k)) := by
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        have hexp : m - k = (m - 1 - k) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      have hcur' : Scop (m + 2) + 2 * Scop (m + 1) +
          3 * (∑ k ∈ Finset.range (m + 1), Scop k * (2 : ℤ) ^ (m - k)) = 0 := by
        simpa using hcur
      have hprev' : Scop (m + 1) + 2 * Scop m +
          3 * (∑ k ∈ Finset.range m, Scop k * (2 : ℤ) ^ (m - 1 - k)) = 0 := by
        simpa using hprev
      have heq : Scop (m + 2) = Scop m := by
        rw [hsplit] at hcur'
        linarith
      rw [heq, ih m (by omega)]
      have hmod : (m + 2) % 2 = m % 2 := by omega
      rw [hmod]

-- Exact class sums and quadratic dilation evaluation for Liouville

private def wSign (u : F2 × F2) : ℤ :=
  if u.2 = 0 then 1 else -1

private noncomputable def Wseq (k : ℕ) : ℤ :=
  A (0, 0) k + A (1, 0) k - A (0, 1) k - A (1, 1) k

private noncomputable def Vseq (k : ℕ) : ℤ :=
  2 * A (0, 0) k - 2 * A (1, 0) k

private lemma A_10_and_sum (k : ℕ) :
    A (1, 0) k = (if k % 2 = 0 then 1 else 0) ∧
    A (0, 1) k + A (1, 1) k = (if k % 2 = 0 then 0 else -2) := by
  have hD := Dseq_eq_two k
  have hS := Scop_formula k
  unfold Dseq at hD
  unfold Scop at hS
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte] at hS ⊢
    constructor <;> linarith
  · simp only [hk, ↓reduceIte] at hS ⊢
    constructor <;> linarith

private lemma A_00_vals (k : ℕ) :
    A (0, 0) k = Stot k - (if k % 2 = 0 then 1 else -2) := by
  have htot := Stot_eq_sum_A k
  have hS := Scop_formula k
  unfold Scop at hS
  linarith

private lemma Wseq_zero : Wseq 0 = 1 := by
  rcases A_zero_vals with ⟨h00, h10, h01, h11⟩
  unfold Wseq
  linarith

private lemma Vseq_zero : Vseq 0 = -2 := by
  rcases A_zero_vals with ⟨h00, h10, _, _⟩
  unfold Vseq
  linarith

private lemma Wseq_one : Wseq 1 = 2 := by
  have h00 := A_00_vals 1
  rcases A_10_and_sum 1 with ⟨h10, h0111⟩
  have htot1 := Stot_one
  have hm : (1 : ℕ) % 2 ≠ 0 := by decide
  simp only [hm, ↓reduceIte, htot1] at h00 h10 h0111
  unfold Wseq
  linarith

private lemma Vseq_one : Vseq 1 = 0 := by
  have h00 := A_00_vals 1
  rcases A_10_and_sum 1 with ⟨h10, _⟩
  have htot1 := Stot_one
  have hm : (1 : ℕ) % 2 ≠ 0 := by decide
  simp only [hm, ↓reduceIte, htot1] at h00 h10
  unfold Vseq
  linarith

private lemma Wseq_ge_two {k : ℕ} (hk : 2 ≤ k) :
    Wseq k = if k % 2 = 0 then 0 else 4 := by
  have h00 := A_00_vals k
  rcases A_10_and_sum k with ⟨h10, h0111⟩
  have htot := Stot_ge_two hk
  unfold Wseq
  by_cases he : k % 2 = 0
  · simp only [he, ↓reduceIte, htot] at h00 h10 h0111 ⊢
    linarith
  · simp only [he, ↓reduceIte, htot] at h00 h10 h0111 ⊢
    linarith

private lemma Vseq_ge_two {k : ℕ} (hk : 2 ≤ k) :
    Vseq k = if k % 2 = 0 then -4 else 4 := by
  have h00 := A_00_vals k
  rcases A_10_and_sum k with ⟨h10, _⟩
  have htot := Stot_ge_two hk
  unfold Vseq
  by_cases he : k % 2 = 0
  · simp only [he, ↓reduceIte, htot] at h00 h10 ⊢
    linarith
  · simp only [he, ↓reduceIte, htot] at h00 h10 ⊢
    linarith

private lemma comb_zero : Stot 0 + Wseq 0 + Vseq 0 = 0 := by
  rw [Stot_zero, Wseq_zero, Vseq_zero]
  ring

private lemma comb_one : Stot 1 + Wseq 1 + Vseq 1 = 0 := by
  rw [Stot_one, Wseq_one, Vseq_one]
  ring

private lemma comb_ge_two {k : ℕ} (hk : 2 ≤ k) :
    Stot k + Wseq k + Vseq k = if k % 2 = 0 then -4 else 8 := by
  rw [Stot_ge_two hk, Wseq_ge_two hk, Vseq_ge_two hk]
  split_ifs <;> ring

private lemma inner_wSign_00 (k : ℕ) :
    (∑ u : F2 × F2, A u k * wSign (f4Mul u (f4Mul (0, 0) (0, 0)))) = Stot k := by
  rw [sum_F2_prod, Stot_eq_sum_A]
  have h00 : wSign (f4Mul (0, 0) (f4Mul (0, 0) (0, 0))) = 1 := by decide
  have h01 : wSign (f4Mul (0, 1) (f4Mul (0, 0) (0, 0))) = 1 := by decide
  have h10 : wSign (f4Mul (1, 0) (f4Mul (0, 0) (0, 0))) = 1 := by decide
  have h11 : wSign (f4Mul (1, 1) (f4Mul (0, 0) (0, 0))) = 1 := by decide
  rw [h00, h01, h10, h11]
  ring

private lemma inner_wSign_10 (k : ℕ) :
    (∑ u : F2 × F2, A u k * wSign (f4Mul u (f4Mul (1, 0) (1, 0)))) = Wseq k := by
  rw [sum_F2_prod]
  unfold Wseq
  have h00 : wSign (f4Mul (0, 0) (f4Mul (1, 0) (1, 0))) = 1 := by decide
  have h01 : wSign (f4Mul (0, 1) (f4Mul (1, 0) (1, 0))) = -1 := by decide
  have h10 : wSign (f4Mul (1, 0) (f4Mul (1, 0) (1, 0))) = 1 := by decide
  have h11 : wSign (f4Mul (1, 1) (f4Mul (1, 0) (1, 0))) = -1 := by decide
  rw [h00, h01, h10, h11]
  ring

private lemma inner_wSign_01_add_11 (k : ℕ) :
    (∑ u : F2 × F2, A u k * wSign (f4Mul u (f4Mul (0, 1) (0, 1)))) +
      (∑ u : F2 × F2, A u k * wSign (f4Mul u (f4Mul (1, 1) (1, 1)))) = Vseq k := by
  rw [sum_F2_prod, sum_F2_prod]
  unfold Vseq
  have a00 : wSign (f4Mul (0, 0) (f4Mul (0, 1) (0, 1))) = 1 := by decide
  have a01 : wSign (f4Mul (0, 1) (f4Mul (0, 1) (0, 1))) = 1 := by decide
  have a10 : wSign (f4Mul (1, 0) (f4Mul (0, 1) (0, 1))) = -1 := by decide
  have a11 : wSign (f4Mul (1, 1) (f4Mul (0, 1) (0, 1))) = -1 := by decide
  have b00 : wSign (f4Mul (0, 0) (f4Mul (1, 1) (1, 1))) = 1 := by decide
  have b01 : wSign (f4Mul (0, 1) (f4Mul (1, 1) (1, 1))) = -1 := by decide
  have b10 : wSign (f4Mul (1, 0) (f4Mul (1, 1) (1, 1))) = -1 := by decide
  have b11 : wSign (f4Mul (1, 1) (f4Mul (1, 1) (1, 1))) = 1 := by decide
  rw [a00, a01, a10, a11, b00, b01, b10, b11]
  ring

private lemma card_monicFinset_resClass_symm (m : ℕ) :
    ((monicFinset m).filter (fun g => resClass g = (0, 1))).card =
      ((monicFinset m).filter (fun g => resClass g = (1, 1))).card := by
  match m with
  | 0 =>
    rw [card_monicFinset_resClass_zero, card_monicFinset_resClass_zero]
    decide
  | 1 =>
    rw [card_monicFinset_resClass_one, card_monicFinset_resClass_one]
    decide
  | m + 2 =>
    rw [card_monicFinset_resClass (by omega), card_monicFinset_resClass (by omega)]

private noncomputable def layerSum (m k : ℕ) : ℤ :=
  ∑ d ∈ monicFinset m,
    ∑ q ∈ monicFinset k,
      UniqueFactorizationMonoid.moebius q * wSign (resClass (q * d ^ 2))

private lemma layerSum_eq (m k : ℕ) :
    layerSum m k =
      (((monicFinset m).filter (fun d => resClass d = (0, 0))).card : ℤ) * Stot k +
      (((monicFinset m).filter (fun d => resClass d = (1, 0))).card : ℤ) * Wseq k +
      (((monicFinset m).filter (fun d => resClass d = (0, 1))).card : ℤ) * Vseq k := by
  unfold layerSum
  have hfib_d :
      (∑ d ∈ monicFinset m,
        ∑ q ∈ monicFinset k,
          UniqueFactorizationMonoid.moebius q * wSign (resClass (q * d ^ 2))) =
      ∑ v : F2 × F2, ∑ d ∈ (monicFinset m).filter (fun d => resClass d = v),
        ∑ q ∈ monicFinset k,
          UniqueFactorizationMonoid.moebius q * wSign (resClass (q * d ^ 2)) := by
    exact (Finset.sum_fiberwise_of_maps_to (s := monicFinset m)
      (t := (Finset.univ : Finset (F2 × F2))) (g := resClass)
      (f := fun d => ∑ q ∈ monicFinset k,
        UniqueFactorizationMonoid.moebius q * wSign (resClass (q * d ^ 2)))
      (fun _ _ => Finset.mem_univ _)).symm
  rw [hfib_d]
  have hterm_v : ∀ v : F2 × F2,
      (∑ d ∈ (monicFinset m).filter (fun d => resClass d = v),
        ∑ q ∈ monicFinset k,
          UniqueFactorizationMonoid.moebius q * wSign (resClass (q * d ^ 2))) =
      (((monicFinset m).filter (fun d => resClass d = v)).card : ℤ) *
        (∑ u : F2 × F2, A u k * wSign (f4Mul u (f4Mul v v))) := by
    intro v
    have hinner : ∀ d ∈ (monicFinset m).filter (fun d => resClass d = v),
        (∑ q ∈ monicFinset k,
          UniqueFactorizationMonoid.moebius q * wSign (resClass (q * d ^ 2))) =
        ∑ u : F2 × F2, A u k * wSign (f4Mul u (f4Mul v v)) := by
      intro d hd
      rw [Finset.mem_filter] at hd
      have hfib_q :
          (∑ q ∈ monicFinset k,
            UniqueFactorizationMonoid.moebius q * wSign (resClass (q * d ^ 2))) =
          ∑ u : F2 × F2, ∑ q ∈ (monicFinset k).filter (fun q => resClass q = u),
            UniqueFactorizationMonoid.moebius q * wSign (resClass (q * d ^ 2)) := by
        exact (Finset.sum_fiberwise_of_maps_to (s := monicFinset k)
          (t := (Finset.univ : Finset (F2 × F2))) (g := resClass)
          (f := fun q => UniqueFactorizationMonoid.moebius q * wSign (resClass (q * d ^ 2)))
          (fun _ _ => Finset.mem_univ _)).symm
      rw [hfib_q]
      apply Finset.sum_congr rfl
      intro u _
      rw [A, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.mem_filter] at hq
      rw [pow_two, resClass_mul, resClass_mul, hq.2, hd.2]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl (fun v _ => hterm_v v), sum_F2_prod]
  rw [inner_wSign_00, inner_wSign_10, ← card_monicFinset_resClass_symm m]
  have hcomb := inner_wSign_01_add_11 k
  set c01 : ℤ := (((monicFinset m).filter (fun d => resClass d = (0, 1))).card : ℤ)
  set s01 : ℤ := ∑ u : F2 × F2, A u k * wSign (f4Mul u (f4Mul (0, 1) (0, 1)))
  set s11 : ℤ := ∑ u : F2 × F2, A u k * wSign (f4Mul u (f4Mul (1, 1) (1, 1)))
  have hmul : c01 * s01 + c01 * s11 = c01 * Vseq k := by
    rw [← mul_add, hcomb]
  linarith

private lemma layerSum_zero (k : ℕ) : layerSum 0 k = Wseq k := by
  rw [layerSum_eq, card_monicFinset_resClass_zero, card_monicFinset_resClass_zero,
    card_monicFinset_resClass_zero]
  have h1 : ((0, 0) : F2 × F2) ≠ (1, 0) := by decide
  have h2 : ((0, 1) : F2 × F2) ≠ (1, 0) := by decide
  simp [h1, h2]

private lemma layerSum_one (k : ℕ) : layerSum 1 k = Vseq k := by
  rw [layerSum_eq, card_monicFinset_resClass_one, card_monicFinset_resClass_one,
    card_monicFinset_resClass_one]
  simp

private lemma layerSum_ge_two {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    layerSum m k = (2 : ℤ) ^ (m - 2) * (Stot k + Wseq k + Vseq k) := by
  rw [layerSum_eq, card_monicFinset_resClass hm, card_monicFinset_resClass hm,
    card_monicFinset_resClass hm]
  push_cast
  ring

private lemma geom_sum_two (t : ℕ) :
    (∑ j ∈ Finset.range t, (2 : ℤ) ^ j) = (2 : ℤ) ^ t - 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma sum_layerSum_eval {n : ℕ} (hn : 2 ≤ n) :
    (∑ m ∈ Finset.range (n / 2 + 1), layerSum m (n - 2 * m)) =
      (-1 : ℤ) ^ (n + 1) * (2 : ℤ) ^ ((n + 1) / 2) := by
  match n with
  | 2 =>
    have h2 : (2 : ℕ) / 2 + 1 = 2 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [mul_zero, Nat.sub_zero, mul_one, Nat.sub_self]
    rw [layerSum_zero, layerSum_one, Wseq_ge_two le_rfl, Vseq_zero]
    norm_num
  | 3 =>
    have h3 : (3 : ℕ) / 2 + 1 = 2 := by omega
    rw [h3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [mul_zero, Nat.sub_zero, mul_one]
    have h32 : 3 - 2 = 1 := rfl
    rw [h32, layerSum_zero, layerSum_one, Wseq_ge_two (by omega), Vseq_one]
    norm_num
  | n + 4 =>
    set r : ℕ := (n + 4) / 2
    have hr : 2 ≤ r := by omega
    have hr_split :
        (∑ m ∈ Finset.range (r + 1), layerSum m (n + 4 - 2 * m)) =
          layerSum 0 (n + 4) + layerSum 1 (n + 2) +
            (∑ j ∈ Finset.range (r - 2), layerSum (j + 2) (n + 4 - 2 * (j + 2))) +
            layerSum r (n + 4 - 2 * r) := by
      rw [Finset.sum_range_succ]
      have hmid : r = 2 + (r - 2) := by omega
      conv_lhs =>
        arg 1
        rw [hmid, Finset.sum_range_add]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have hsub0 : n + 4 - 2 * 0 = n + 4 := by omega
      have hsub1 : n + 4 - 2 * 1 = n + 2 := by omega
      rw [hsub0, hsub1]
      have hshift :
          (∑ x ∈ Finset.range (r - 2), layerSum (2 + x) (n + 4 - 2 * (2 + x))) =
            ∑ j ∈ Finset.range (r - 2), layerSum (j + 2) (n + 4 - 2 * (j + 2)) := by
        apply Finset.sum_congr rfl
        intro x _
        have hcomm : 2 + x = x + 2 := by omega
        rw [hcomm]
      rw [hshift]
    rw [hr_split]
    have hlast_zero : layerSum r (n + 4 - 2 * r) = 0 := by
      rw [layerSum_ge_two hr]
      have hrem : n + 4 - 2 * r = 0 ∨ n + 4 - 2 * r = 1 := by omega
      rcases hrem with h0 | h1
      · rw [h0, comb_zero, mul_zero]
      · rw [h1, comb_one, mul_zero]
    rw [hlast_zero, add_zero, layerSum_zero, layerSum_one]
    by_cases heven : (n + 4) % 2 = 0
    · have hW : Wseq (n + 4) = 0 := by
        rw [Wseq_ge_two (by omega)]
        simp [heven]
      have hV : Vseq (n + 2) = -4 := by
        rw [Vseq_ge_two (by omega)]
        have he2 : (n + 2) % 2 = 0 := by omega
        simp [he2]
      have hmid_sum :
          (∑ j ∈ Finset.range (r - 2), layerSum (j + 2) (n + 4 - 2 * (j + 2))) =
            ((2 : ℤ) ^ (r - 2) - 1) * (-4) := by
        have hterm : ∀ j ∈ Finset.range (r - 2),
            layerSum (j + 2) (n + 4 - 2 * (j + 2)) = (2 : ℤ) ^ j * (-4) := by
          intro j hj
          rw [Finset.mem_range] at hj
          have hk2 : 2 ≤ n + 4 - 2 * (j + 2) := by omega
          have hke : (n + 4 - 2 * (j + 2)) % 2 = 0 := by omega
          rw [layerSum_ge_two (by omega), comb_ge_two hk2]
          simp [hke]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, geom_sum_two]
      rw [hW, hV, hmid_sum]
      have hpow : (2 : ℤ) ^ r = (2 : ℤ) ^ (r - 2) * 4 := by
        have hexp : r = (r - 2) + 2 := by omega
        conv_lhs => rw [hexp, pow_add]
        ring
      have hhalf : (n + 4 + 1) / 2 = r := by omega
      have hsign : (-1 : ℤ) ^ (n + 4 + 1) = -1 := by
        have hodd : Odd (n + 4 + 1) := by
          refine ⟨r, ?_⟩
          omega
        exact hodd.neg_one_pow
      rw [hhalf, hsign, hpow]
      ring
    · have hW : Wseq (n + 4) = 4 := by
        rw [Wseq_ge_two (by omega)]
        simp [heven]
      have hV : Vseq (n + 2) = 4 := by
        rw [Vseq_ge_two (by omega)]
        have he2 : (n + 2) % 2 ≠ 0 := by omega
        simp only [he2, ↓reduceIte]
      have hmid_sum :
          (∑ j ∈ Finset.range (r - 2), layerSum (j + 2) (n + 4 - 2 * (j + 2))) =
            ((2 : ℤ) ^ (r - 2) - 1) * 8 := by
        have hterm : ∀ j ∈ Finset.range (r - 2),
            layerSum (j + 2) (n + 4 - 2 * (j + 2)) = (2 : ℤ) ^ j * 8 := by
          intro j hj
          rw [Finset.mem_range] at hj
          have hk2 : 2 ≤ n + 4 - 2 * (j + 2) := by omega
          have hko : (n + 4 - 2 * (j + 2)) % 2 ≠ 0 := by omega
          rw [layerSum_ge_two (by omega), comb_ge_two hk2]
          simp [hko]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, geom_sum_two]
      rw [hW, hV, hmid_sum]
      have hpow : (2 : ℤ) ^ (r + 1) = (2 : ℤ) ^ (r - 2) * 8 := by
        have hexp : r + 1 = (r - 2) + 3 := by omega
        conv_lhs => rw [hexp, pow_add]
        ring
      have hhalf : (n + 4 + 1) / 2 = r + 1 := by omega
      have hsign : (-1 : ℤ) ^ (n + 4 + 1) = 1 := by
        have hev : Even (n + 4 + 1) := by
          refine ⟨r + 1, ?_⟩
          omega
        exact hev.neg_one_pow
      rw [hhalf, hsign, hpow]
      ring

private lemma layer_bijection {n m : ℕ} (hm : 2 * m ≤ n) :
    (∑ f ∈ monicFinset n,
      ∑ d ∈ @Finset.filter Poly2 (fun d => d ^ 2 ∣ f) (Classical.decPred _) (monicFinset m),
        UniqueFactorizationMonoid.moebius (f / d ^ 2) * wSign (resClass f)) =
    layerSum m (n - 2 * m) := by
  classical
  unfold layerSum
  let L : Finset (Σ f : Poly2, Poly2) :=
    (monicFinset n).sigma (fun f =>
      @Finset.filter Poly2 (fun d => d ^ 2 ∣ f) (Classical.decPred _) (monicFinset m))
  let R : Finset (Σ d : Poly2, Poly2) :=
    (monicFinset m).sigma (fun _ => monicFinset (n - 2 * m))
  have hL :
      (∑ f ∈ monicFinset n,
        ∑ d ∈ @Finset.filter Poly2 (fun d => d ^ 2 ∣ f) (Classical.decPred _) (monicFinset m),
          UniqueFactorizationMonoid.moebius (f / d ^ 2) * wSign (resClass f)) =
      ∑ x ∈ L, UniqueFactorizationMonoid.moebius (x.1 / x.2 ^ 2) * wSign (resClass x.1) := by
    simp only [L, Finset.sum_sigma']
  have hR :
      (∑ d ∈ monicFinset m,
        ∑ q ∈ monicFinset (n - 2 * m),
          UniqueFactorizationMonoid.moebius q * wSign (resClass (q * d ^ 2))) =
      ∑ y ∈ R, UniqueFactorizationMonoid.moebius y.2 * wSign (resClass (y.2 * y.1 ^ 2)) := by
    simp only [R, Finset.sum_sigma']
  rw [hL, hR]
  symm
  refine Finset.sum_bij (fun y _ => ⟨y.2 * y.1 ^ 2, y.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨d, q⟩ hy
    simp only [R, L, Finset.mem_sigma, Finset.mem_filter, mem_monicFinset] at hy ⊢
    rcases hy with ⟨⟨hdm, hdd⟩, ⟨hqm, hqd⟩⟩
    have hd2_m : (d ^ 2).Monic := hdm.pow 2
    have hd2_d : (d ^ 2).natDegree = 2 * m := by
      rw [Polynomial.natDegree_pow, hdd]
    have hmul_m : (q * d ^ 2).Monic := hqm.mul hd2_m
    have hmul_d : (q * d ^ 2).natDegree = n := by
      rw [Polynomial.natDegree_mul hqm.ne_zero hd2_m.ne_zero, hqd, hd2_d]
      omega
    exact ⟨⟨hmul_m, hmul_d⟩, ⟨hdm, hdd⟩, dvd_mul_left (d ^ 2) q⟩
  · rintro ⟨d₁, q₁⟩ h₁ ⟨d₂, q₂⟩ h₂ heq
    simp only [R, Finset.mem_sigma, mem_monicFinset] at h₁ h₂
    have hd : d₁ = d₂ := congrArg Sigma.snd heq
    have hmul : q₁ * d₁ ^ 2 = q₂ * d₂ ^ 2 := congrArg Sigma.fst heq
    subst hd
    have hq : q₁ = q₂ := mul_right_cancel₀ (h₁.1.1.pow 2).ne_zero hmul
    subst hq
    rfl
  · rintro ⟨f, d⟩ hx
    simp only [L, Finset.mem_sigma, Finset.mem_filter, mem_monicFinset] at hx
    rcases hx with ⟨⟨hfm, hfd⟩, ⟨hdm, hdd⟩, ⟨q, hfq⟩⟩
    have hd2_m : (d ^ 2).Monic := hdm.pow 2
    have hd2_d : (d ^ 2).natDegree = 2 * m := by
      rw [Polynomial.natDegree_pow, hdd]
    have hqm : q.Monic := monic_of_mul_monic_left (hfq ▸ hfm) hd2_m
    have hqd : q.natDegree = n - 2 * m := by
      have hm_deg := congrArg Polynomial.natDegree hfq
      rw [hfd, Polynomial.natDegree_mul hd2_m.ne_zero hqm.ne_zero, hd2_d] at hm_deg
      omega
    have hmul_eq : q * d ^ 2 = f := by rw [mul_comm, ← hfq]
    refine ⟨⟨d, q⟩, ?_, Sigma.ext hmul_eq (heq_of_eq rfl)⟩
    simp only [R, Finset.mem_sigma, mem_monicFinset]
    exact ⟨⟨hdm, hdd⟩, ⟨hqm, hqd⟩⟩
  · rintro ⟨d, q⟩ hy
    simp only [R, Finset.mem_sigma, mem_monicFinset] at hy
    have hd2_ne : d ^ 2 ≠ 0 := (hy.1.1.pow 2).ne_zero
    have hdiv : (q * d ^ 2) / d ^ 2 = q := by
      have hmod : (q * d ^ 2) % d ^ 2 = 0 :=
        EuclideanDomain.mod_eq_zero.mpr (dvd_mul_left (d ^ 2) q)
      have hdm := EuclideanDomain.div_add_mod (q * d ^ 2) (d ^ 2)
      rw [hmod, add_zero] at hdm
      exact mul_left_cancel₀ hd2_ne (hdm.trans (mul_comm q (d ^ 2)))
    rw [hdiv]

theorem main_proof :
    ∀ (n : ℕ), 2 ≤ n →
      let polyOfLocal : ∀ m : ℕ, (Fin m → ZMod 2) → Polynomial (ZMod 2) := fun m c =>
        Polynomial.X ^ m + ∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let μ : Polynomial (ZMod 2) → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial (ZMod 2)) _ _
      let lam : Polynomial (ZMod 2) → ℤ := fun Q =>
        ∑ m ∈ Finset.range (Q.natDegree / 2 + 1),
          ∑ c ∈ @Finset.filter (Fin m → ZMod 2) (fun c : Fin m → ZMod 2 => (polyOfLocal m c) ^ 2 ∣ Q)
              (Classical.decPred _) Finset.univ,
            μ (Q / (polyOfLocal m c) ^ 2)
      let P : Polynomial (ZMod 2) := Polynomial.X ^ 2 + Polynomial.X + 1
      (∑ c : Fin n → ZMod 2, lam (polyOfLocal n c) *
          (let r := polyOfLocal n c % P
           if r.eval 0 + r.eval 1 = 0 then (1 : ℤ) else -1))
        = (-1 : ℤ) ^ (n + 1) * 2 ^ ((n + 1) / 2) := by
  classical
  intro n hn
  dsimp only
  have hlam_eq : ∀ f ∈ monicFinset n,
      (∑ m ∈ Finset.range (f.natDegree / 2 + 1),
        ∑ c ∈ @Finset.filter (Fin m → ZMod 2) (fun c : Fin m → ZMod 2 => (polyOf m c) ^ 2 ∣ f)
            (Classical.decPred _) Finset.univ,
          UniqueFactorizationMonoid.moebius (f / (polyOf m c) ^ 2)) =
      ∑ m ∈ Finset.range (n / 2 + 1),
        ∑ d ∈ (monicFinset m).filter (fun d => d ^ 2 ∣ f),
          UniqueFactorizationMonoid.moebius (f / d ^ 2) := by
    intro f hf
    rw [mem_monicFinset] at hf
    rw [hf.2]
    apply Finset.sum_congr rfl
    intro m _
    have himg :
        (@Finset.filter (Fin m → ZMod 2) (fun c : Fin m → ZMod 2 => (polyOf m c) ^ 2 ∣ f)
            (Classical.decPred _) Finset.univ).image (polyOf m) =
        (monicFinset m).filter (fun d => d ^ 2 ∣ f) := by
      ext d
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, monicFinset]
      constructor
      · rintro ⟨c, hc, rfl⟩
        exact ⟨⟨c, rfl⟩, hc⟩
      · rintro ⟨⟨c, rfl⟩, hd⟩
        exact ⟨c, hd, rfl⟩
    rw [← himg, Finset.sum_image (fun x _ y _ h => polyOf_injective m h)]
  have hsum_monic :
      (∑ c : Fin n → ZMod 2,
        (∑ m ∈ Finset.range ((polyOf n c).natDegree / 2 + 1),
          ∑ d_c ∈ @Finset.filter (Fin m → ZMod 2) (fun d_c : Fin m → ZMod 2 => (polyOf m d_c) ^ 2 ∣ polyOf n c)
              (Classical.decPred _) Finset.univ,
            UniqueFactorizationMonoid.moebius (polyOf n c / (polyOf m d_c) ^ 2)) *
          (if (polyOf n c % P0).eval 0 + (polyOf n c % P0).eval 1 = 0 then (1 : ℤ) else -1)) =
      ∑ f ∈ monicFinset n,
        (∑ m ∈ Finset.range (n / 2 + 1),
          ∑ d ∈ (monicFinset m).filter (fun d => d ^ 2 ∣ f),
            UniqueFactorizationMonoid.moebius (f / d ^ 2)) * wSign (resClass f) := by
    rw [monicFinset, Finset.sum_image (fun x _ y _ h => polyOf_injective n h)]
    apply Finset.sum_congr rfl
    intro c _
    have hmem : polyOf n c ∈ monicFinset n :=
      mem_monicFinset.mpr ⟨polyOf_monic n c, polyOf_natDegree n c⟩
    rw [hlam_eq (polyOf n c) hmem, eval_sum_mod_P0 (polyOf n c)]
    rfl
  change (∑ c : Fin n → ZMod 2,
    (∑ m ∈ Finset.range ((polyOf n c).natDegree / 2 + 1),
      ∑ d_c ∈ @Finset.filter (Fin m → ZMod 2) (fun d_c : Fin m → ZMod 2 => (polyOf m d_c) ^ 2 ∣ polyOf n c)
          (Classical.decPred _) Finset.univ,
        UniqueFactorizationMonoid.moebius (polyOf n c / (polyOf m d_c) ^ 2)) *
      (if (polyOf n c % P0).eval 0 + (polyOf n c % P0).eval 1 = 0 then (1 : ℤ) else -1)) = _
  rw [hsum_monic]
  have hswap :
      (∑ f ∈ monicFinset n,
        (∑ m ∈ Finset.range (n / 2 + 1),
          ∑ d ∈ (monicFinset m).filter (fun d => d ^ 2 ∣ f),
            UniqueFactorizationMonoid.moebius (f / d ^ 2)) * wSign (resClass f)) =
      ∑ m ∈ Finset.range (n / 2 + 1),
        ∑ f ∈ monicFinset n,
          ∑ d ∈ (monicFinset m).filter (fun d => d ^ 2 ∣ f),
            UniqueFactorizationMonoid.moebius (f / d ^ 2) * wSign (resClass f) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hswap]
  have hlayers :
      (∑ m ∈ Finset.range (n / 2 + 1),
        ∑ f ∈ monicFinset n,
          ∑ d ∈ @Finset.filter Poly2 (fun d => d ^ 2 ∣ f) (Classical.decPred _) (monicFinset m),
            UniqueFactorizationMonoid.moebius (f / d ^ 2) * wSign (resClass f)) =
      ∑ m ∈ Finset.range (n / 2 + 1), layerSum m (n - 2 * m) := by
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mem_range] at hm
    exact layer_bijection (n := n) (m := m) (by omega)
  exact hlayers.trans (sum_layerSum_eval hn)

end F4TraceEvalLiouvilleLawProof

theorem Conjectures.TwinPrimes.F4TraceEvalLiouvilleLaw : (∀ (n : ℕ), 2 ≤ n →
  let polyOf : ∀ m : ℕ, (Fin m → ZMod 2) → Polynomial (ZMod 2) := fun m c =>
    Polynomial.X ^ m + ∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  let μ : Polynomial (ZMod 2) → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial (ZMod 2)) _ _
  let lam : Polynomial (ZMod 2) → ℤ := fun Q =>
    ∑ m ∈ Finset.range (Q.natDegree / 2 + 1),
      ∑ c ∈ @Finset.filter (Fin m → ZMod 2) (fun c : Fin m → ZMod 2 => (polyOf m c) ^ 2 ∣ Q)
          (Classical.decPred _) Finset.univ,
        μ (Q / (polyOf m c) ^ 2)
  let P : Polynomial (ZMod 2) := Polynomial.X ^ 2 + Polynomial.X + 1
  (∑ c : Fin n → ZMod 2, lam (polyOf n c) *
      (let r := polyOf n c % P
       if r.eval 0 + r.eval 1 = 0 then (1 : ℤ) else -1))
    = (-1 : ℤ) ^ (n + 1) * 2 ^ ((n + 1) / 2)) :=
  F4TraceEvalLiouvilleLawProof.main_proof
