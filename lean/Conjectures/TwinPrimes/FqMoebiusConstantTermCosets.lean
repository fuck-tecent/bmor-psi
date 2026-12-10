import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

namespace FqMoebiusConstantTermCosetsAux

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
  · simp [Polynomial.coeff_C_mul_X_pow]
  · intro b _ hb
    have hbj : j ≠ (b : ℕ) := fun h => hb (Fin.ext h.symm)
    simp [Polynomial.coeff_C_mul_X_pow, hbj]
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
    simp [Polynomial.coeff_C_mul_X_pow, hne]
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
  simp [Polynomial.coeff_C_mul_X_pow, hne']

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

private lemma polyOf_eval_zero {n : ℕ} (hn : 1 ≤ n) (c : Fin n → F) :
    (polyOf n c).eval 0 = c ⟨0, by omega⟩ := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  exact polyOf_coeff_lt n c (by omega)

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

private lemma card_monicFinset (n : ℕ) :
    (monicFinset n (F := F)).card = (Fintype.card F) ^ n := by
  rw [monicFinset, Finset.card_image_of_injective _ (polyOf_injective n)]
  simp

private lemma card_monicFinset_eval_zero {n : ℕ} (hn : 1 ≤ n) (a : F) :
    ((monicFinset n (F := F)).filter (fun f => f.eval 0 = a)).card = (Fintype.card F) ^ (n - 1) := by
  let g : (Fin (n - 1) → F) → Polynomial F := fun v =>
    polyOf n (fun i : Fin n => if h : (i : ℕ) = 0 then a else v ⟨(i : ℕ) - 1, by omega⟩)
  have hg_inj : Function.Injective g := by
    intro v₁ v₂ hv
    have hfun := polyOf_injective n hv
    funext j
    have hval := congrFun hfun ⟨(j : ℕ) + 1, by omega⟩
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel] at hval
    exact hval
  have himg : Finset.univ.image g = (monicFinset n).filter (fun f => f.eval 0 = a) := by
    ext f
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, mem_monicFinset]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨⟨polyOf_monic n _, polyOf_natDegree n _⟩, ?_⟩
      rw [polyOf_eval_zero hn]
      simp
    · rintro ⟨⟨hm, hd⟩, hev⟩
      refine ⟨fun j : Fin (n - 1) => f.coeff ((j : ℕ) + 1), ?_⟩
      have hf : f ∈ monicFinset n := mem_monicFinset.mpr ⟨hm, hd⟩
      rcases Finset.mem_image.mp hf with ⟨c, _, rfl⟩
      have hc0 : c ⟨0, by omega⟩ = a := by
        rw [← polyOf_eval_zero hn c]
        exact hev
      apply congrArg (polyOf n)
      funext i
      by_cases hi : (i : ℕ) = 0
      · simp only [hi, ↓reduceDIte]
        have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
        rw [hi0, hc0]
      · simp only [hi, ↓reduceDIte]
        have hlt : (i : ℕ) - 1 + 1 < n := by omega
        rw [polyOf_coeff_lt n c hlt]
        exact congrArg c (Fin.ext (by dsimp; omega))
  rw [← himg, Finset.card_image_of_injective _ hg_inj]
  simp

private lemma monic_of_mul_monic_left {d g : Polynomial F} (h : (d * g).Monic) (hd : d.Monic) :
    g.Monic := by
  have hlc := h.leadingCoeff
  rw [Polynomial.leadingCoeff_mul, hd.leadingCoeff, one_mul] at hlc
  exact hlc

private lemma exists_monic_prime_power_split :
    ∀ m : ℕ, ∀ f : Polynomial F, f.natDegree = m → f.Monic → 1 ≤ f.natDegree →
      ∃ p : Polynomial F, ∃ e : ℕ, ∃ g : Polynomial F,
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
    let p : Polynomial F := Polynomial.C p₀.leadingCoeff⁻¹ * p₀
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
      push_neg at hlt
      have h0 : p.natDegree = 0 := by omega
      have h1' : p = 1 := by
        have hc0 : p.coeff 0 = 1 := by rw [← h0]; exact hp_monic.leadingCoeff
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc0, map_one]
      exact hp_irr.not_isUnit (h1' ▸ isUnit_one)
    have hp_dvd : p ∣ f := hp_assoc.dvd_iff_dvd_left.mp hp₀_dvd
    rcases hp_dvd with ⟨f₁, hf₁⟩
    have hf₁_monic : f₁.Monic := monic_of_mul_monic_left (hf₁ ▸ hf) hp_monic
    have hf₁_deg : f₁.natDegree < m := by
      have hmul := congrArg Polynomial.natDegree hf₁
      rw [hdeg, Polynomial.natDegree_mul hp_monic.ne_zero hf₁_monic.ne_zero] at hmul
      omega
    by_cases hdiv : p ∣ f₁
    · have hf₁_pos : 1 ≤ f₁.natDegree := by
        have hle := Polynomial.natDegree_le_of_dvd hdiv hf₁_monic.ne_zero
        omega
      -- Use a direct inner descent on f₁ for this fixed p
      have hsplit : ∀ k : ℕ, ∀ h : Polynomial F, h.natDegree = k → h.Monic →
          ∃ e : ℕ, ∃ g : Polynomial F, g.Monic ∧ ¬ p ∣ g ∧ h = p ^ e * g := by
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
    · exact ⟨p, 1, f₁, hp_monic, hp_irr, le_rfl, hf₁_monic, hdiv, by simpa using hf₁⟩

private lemma monic_dvd_prime_pow_mul {p g : Polynomial F}
    (hp_monic : p.Monic) (hp_irr : Irreducible p) (hng : ¬ p ∣ g) :
    ∀ e : ℕ, ∀ d : Polynomial F, d.Monic → d ∣ p ^ e * g →
      ∃ j : ℕ, j ≤ e ∧ ∃ d' : Polynomial F, d'.Monic ∧ d' ∣ g ∧ d = p ^ j * d' := by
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

private lemma isRelPrime_prime_pow_of_not_dvd {p d' : Polynomial F}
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
    refine ⟨(u₀⁻¹ : (Polynomial F)ˣ), ?_⟩
    rw [hv, mul_assoc, Units.mul_inv, mul_one]
  exact hnd (dvd_trans hp_q (dvd_trans hq_u hu2))

private lemma sum_moebius_prime_pow {p : Polynomial F} (hp_irr : Irreducible p)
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

private noncomputable def monicDivisors (f : Polynomial F) : Finset (Polynomial F) :=
  open Classical in
  (Finset.range (f.natDegree + 1)).biUnion (fun k => (monicFinset k).filter (fun d => d ∣ f))

private lemma mem_monicDivisors {f d : Polynomial F} (hf : f ≠ 0) :
    d ∈ monicDivisors f ↔ d.Monic ∧ d ∣ f := by
  classical
  simp only [monicDivisors, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, mem_monicFinset]
  constructor
  · rintro ⟨_, _, ⟨hm, _⟩, hdvd⟩
    exact ⟨hm, hdvd⟩
  · rintro ⟨hm, hdvd⟩
    have hle := Polynomial.natDegree_le_of_dvd hdvd hf
    exact ⟨d.natDegree, by omega, ⟨hm, rfl⟩, hdvd⟩

private lemma sum_moebius_monicDivisors {f : Polynomial F} (hf : f.Monic) (hdeg : 1 ≤ f.natDegree) :
    (∑ d ∈ monicDivisors f, UniqueFactorizationMonoid.moebius d) = 0 := by
  rcases exists_monic_prime_power_split f.natDegree f rfl hf hdeg with
    ⟨p, e, g, hp_monic, hp_irr, he, hg_monic, hng, rfl⟩
  let S : Finset (Fin (e + 1) × Polynomial F) := Finset.univ ×ˢ monicDivisors g
  let ψ : Fin (e + 1) × Polynomial F → Polynomial F := fun x => p ^ (x.1 : ℕ) * x.2
  have himg : S.image ψ = monicDivisors (p ^ e * g) := by
    ext d
    simp only [Finset.mem_image, S, Finset.mem_product, Finset.mem_univ, true_and,
      mem_monicDivisors (mul_ne_zero (pow_ne_zero e hp_monic.ne_zero) hg_monic.ne_zero),
      mem_monicDivisors hg_monic.ne_zero, ψ]
    constructor
    · rintro ⟨⟨j, d'⟩, ⟨hd'm, hd'g⟩, rfl⟩
      refine ⟨(hp_monic.pow _).mul hd'm, ?_⟩
      have hpj : p ^ (j : ℕ) ∣ p ^ e := pow_dvd_pow p (by omega)
      exact mul_dvd_mul hpj hd'g
    · rintro ⟨hdm, hdvd⟩
      rcases monic_dvd_prime_pow_mul hp_monic hp_irr hng e d hdm hdvd with
        ⟨j, hje, d', hd'm, hd'g, rfl⟩
      exact ⟨⟨⟨j, by omega⟩, d'⟩, ⟨hd'm, hd'g⟩, rfl⟩
  have hinj : Set.InjOn ψ (S : Set (Fin (e + 1) × Polynomial F)) := by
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
        have hp_dvd_pow : p ∣ p ^ ((j₂ : ℕ) - (j₁ : ℕ)) := dvd_pow_self p (by omega)
        exact hnd1 (hcancel ▸ dvd_mul_of_dvd_left hp_dvd_pow d₂)
      · have hcancel : d₂ = p ^ ((j₁ : ℕ) - (j₂ : ℕ)) * d₁ := by
          apply mul_left_cancel₀ (pow_ne_zero (j₂ : ℕ) hp_monic.ne_zero)
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (le_of_lt hgt)]
          exact heq.symm
        have hp_dvd_pow : p ∣ p ^ ((j₁ : ℕ) - (j₂ : ℕ)) := dvd_pow_self p (by omega)
        exact hnd2 (hcancel ▸ dvd_mul_of_dvd_left hp_dvd_pow d₁)
    have hj : j₁ = j₂ := Fin.ext hj_eq
    subst hj
    have hd : d₁ = d₂ := mul_left_cancel₀ (pow_ne_zero (j₁ : ℕ) hp_monic.ne_zero) heq
    exact Prod.ext rfl hd
  rw [← himg, Finset.sum_image hinj]
  have hmul :
      (∑ x ∈ S, UniqueFactorizationMonoid.moebius (ψ x)) =
        ∑ x ∈ S, UniqueFactorizationMonoid.moebius (p ^ (x.1 : ℕ)) *
          UniqueFactorizationMonoid.moebius x.2 := by
    apply Finset.sum_congr rfl
    rintro ⟨j, d'⟩ hx
    simp only [S, Finset.mem_product, Finset.mem_univ, true_and,
      mem_monicDivisors hg_monic.ne_zero] at hx
    have hnd' : ¬ p ∣ d' := fun h => hng (dvd_trans h hx.2)
    exact (isRelPrime_prime_pow_of_not_dvd hp_irr hnd' (j : ℕ)).moebius_mul
  rw [hmul, Finset.sum_product]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, sum_moebius_prime_pow hp_irr he, zero_mul]

private lemma sum_double_filter {n : ℕ} (hn : 1 ≤ n) (P : Polynomial F → Prop) [DecidablePred P] :
    (∑ k ∈ Finset.range (n + 1),
      ∑ d ∈ monicFinset k,
        ∑ g ∈ (monicFinset (n - k)).filter (fun g => P (d * g)),
          UniqueFactorizationMonoid.moebius d) = 0 := by
  have hzero :
      (∑ f ∈ (monicFinset n (F := F)).filter P,
        ∑ d ∈ monicDivisors f, UniqueFactorizationMonoid.moebius d) = 0 := by
    apply Finset.sum_eq_zero
    intro f hf
    rw [Finset.mem_filter, mem_monicFinset] at hf
    exact sum_moebius_monicDivisors hf.1.1 (hf.1.2.symm ▸ hn)
  rw [← hzero]
  let T₁ : Finset (Σ k : ℕ, (Σ d : Polynomial F, Polynomial F)) :=
    (Finset.range (n + 1)).sigma (fun k =>
      (monicFinset k).sigma (fun d => (monicFinset (n - k)).filter (fun g => P (d * g))))
  let T₂ : Finset (Σ f : Polynomial F, Polynomial F) :=
    ((monicFinset n (F := F)).filter P).sigma (fun f => monicDivisors f)
  have hL :
      (∑ k ∈ Finset.range (n + 1),
        ∑ d ∈ monicFinset k,
          ∑ g ∈ (monicFinset (n - k)).filter (fun g => P (d * g)),
            UniqueFactorizationMonoid.moebius d) =
        ∑ x ∈ T₁, UniqueFactorizationMonoid.moebius x.2.1 := by
    simp only [T₁, Finset.sum_sigma']
  have hR :
      (∑ f ∈ (monicFinset n (F := F)).filter P,
        ∑ d ∈ monicDivisors f, UniqueFactorizationMonoid.moebius d) =
        ∑ y ∈ T₂, UniqueFactorizationMonoid.moebius y.2 := by
    simp only [T₂, Finset.sum_sigma']
  rw [hL, hR]
  refine Finset.sum_bij (fun x _ => ⟨x.2.1 * x.2.2, x.2.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨k, ⟨d, g⟩⟩ hx
    simp only [T₁, T₂, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, mem_monicFinset] at hx ⊢
    rcases hx with ⟨hk, ⟨hdm, hdd⟩, ⟨hgm, hgd⟩, hP⟩
    have hmul_m : (d * g).Monic := hdm.mul hgm
    have hmul_d : (d * g).natDegree = n := by
      rw [Polynomial.natDegree_mul hdm.ne_zero hgm.ne_zero, hdd, hgd]
      omega
    refine ⟨⟨⟨hmul_m, hmul_d⟩, hP⟩, ?_⟩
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
    rcases hy with ⟨⟨⟨hfm, hfd⟩, hP⟩, hd_div⟩
    rw [mem_monicDivisors hfm.ne_zero] at hd_div
    rcases hd_div with ⟨hdm, ⟨g, hfg⟩⟩
    have hgm : g.Monic := monic_of_mul_monic_left (hfg ▸ hfm) hdm
    have hdeg_add : d.natDegree + g.natDegree = n := by
      have hm := congrArg Polynomial.natDegree hfg
      rw [hfd, Polynomial.natDegree_mul hdm.ne_zero hgm.ne_zero] at hm
      exact hm.symm
    refine ⟨⟨d.natDegree, ⟨d, g⟩⟩, ?_, ?_⟩
    · simp only [T₁, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, mem_monicFinset]
      refine ⟨by omega, ⟨hdm, trivial⟩, ⟨hgm, by omega⟩, hfg ▸ hP⟩
    · exact Sigma.ext hfg.symm (heq_of_eq rfl)
  · intro x _
    rfl

private lemma telescoping_pow (q : ℤ) :
    ∀ n : ℕ, 1 ≤ n →
      (∑ k ∈ Finset.Ico 1 n, q ^ (n - k - 1) * (q - 1)) = q ^ (n - 1) - 1 := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro hm
    by_cases hm0 : m = 0
    · subst hm0
      simp
    · have hm1 : 1 ≤ m := by omega
      have hico : Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hnotmem : m ∉ Finset.Ico 1 m := by simp
      rw [hico, Finset.sum_insert hnotmem]
      have hstep :
          (∑ k ∈ Finset.Ico 1 m, q ^ (m + 1 - k - 1) * (q - 1)) =
            q * (∑ k ∈ Finset.Ico 1 m, q ^ (m - k - 1) * (q - 1)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_Ico] at hk
        have heq : m + 1 - k - 1 = (m - k - 1) + 1 := by omega
        rw [heq, pow_succ]
        ring
      rw [hstep, ih hm1]
      have hsub : m + 1 - m - 1 = 0 := by omega
      have hm_eq : m = (m - 1) + 1 := by omega
      rw [hsub, pow_zero, one_mul, Nat.add_sub_cancel]
      conv_rhs => rw [hm_eq, pow_succ]
      ring

private noncomputable def S (n : ℕ) (a : F) : ℤ :=
  ∑ f ∈ (monicFinset n (F := F)).filter (fun f => f.eval 0 = a),
    UniqueFactorizationMonoid.moebius f

private noncomputable def U (n : ℕ) : ℤ :=
  ∑ f ∈ monicFinset n (F := F), UniqueFactorizationMonoid.moebius f

private lemma S_eq_neg_one :
    ∀ n : ℕ, 1 ≤ n → ∀ a : F, a ≠ 0 → S n a = -1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn a ha
    have hdbl := sum_double_filter (F := F) hn (fun f => f.eval 0 = a)
    rw [Finset.sum_range_succ] at hdbl
    -- k = n term
    have htop :
        (∑ d ∈ monicFinset n (F := F),
          ∑ g ∈ (monicFinset (n - n)).filter (fun g => (d * g).eval 0 = a),
            UniqueFactorizationMonoid.moebius d) = S n a := by
      rw [Nat.sub_self, monicFinset_zero]
      simp only [S, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      simp
    -- k < n term
    have hmid :
        ∀ k ∈ Finset.range n,
          (∑ d ∈ monicFinset k (F := F),
            ∑ g ∈ (monicFinset (n - k)).filter (fun g => (d * g).eval 0 = a),
              UniqueFactorizationMonoid.moebius d) =
            ((Fintype.card F : ℤ) ^ (n - k - 1)) *
              (∑ d ∈ (monicFinset k (F := F)).filter (fun d => d.eval 0 ≠ 0),
                UniqueFactorizationMonoid.moebius d) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd0 : d.eval 0 = 0
      · have hfilt : (monicFinset (n - k)).filter (fun g => (d * g).eval 0 = a) = ∅ := by
          ext g
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro _ hev
          rw [Polynomial.eval_mul, hd0, zero_mul] at hev
          exact ha hev.symm
        rw [hfilt, Finset.sum_empty, if_neg (not_not.mpr hd0)]
      · have hfilt :
            (monicFinset (n - k)).filter (fun g => (d * g).eval 0 = a) =
              (monicFinset (n - k)).filter (fun g => g.eval 0 = (d.eval 0)⁻¹ * a) := by
          ext g
          simp only [Finset.mem_filter, Polynomial.eval_mul, and_congr_right_iff]
          intro _
          constructor
          · intro h
            rw [← h, ← mul_assoc, inv_mul_cancel₀ hd0, one_mul]
          · intro h
            rw [h, ← mul_assoc, mul_inv_cancel₀ hd0, one_mul]
        rw [hfilt, Finset.sum_const, card_monicFinset_eval_zero (by omega),
          nsmul_eq_mul, if_pos hd0]
        push_cast
        rfl
    rw [htop, Finset.sum_congr rfl hmid] at hdbl
    -- Split range n into k = 0 and k ∈ Ico 1 n
    have hsplit_range : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    have h0not : 0 ∉ Finset.Ico 1 n := by simp
    rw [hsplit_range, Finset.sum_insert h0not] at hdbl
    -- k = 0 term
    have hk0 :
        ((Fintype.card F : ℤ) ^ (n - 0 - 1)) *
          (∑ d ∈ (monicFinset 0 (F := F)).filter (fun d => d.eval 0 ≠ 0),
            UniqueFactorizationMonoid.moebius d) = (Fintype.card F : ℤ) ^ (n - 1) := by
      rw [Nat.sub_zero, monicFinset_zero]
      have hfilt : ({1} : Finset (Polynomial F)).filter (fun d => d.eval 0 ≠ 0) = {1} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
        rintro rfl
        simp
      rw [hfilt, Finset.sum_singleton, UniqueFactorizationMonoid.moebius_one, mul_one]
    -- 1 <= k < n terms via IH
    have hk_mid :
        (∑ k ∈ Finset.Ico 1 n,
          ((Fintype.card F : ℤ) ^ (n - k - 1)) *
            (∑ d ∈ (monicFinset k (F := F)).filter (fun d => d.eval 0 ≠ 0),
              UniqueFactorizationMonoid.moebius d)) =
          -((Fintype.card F : ℤ) ^ (n - 1) - 1) := by
      have hinner :
          ∀ k ∈ Finset.Ico 1 n,
            (∑ d ∈ (monicFinset k (F := F)).filter (fun d => d.eval 0 ≠ 0),
              UniqueFactorizationMonoid.moebius d) = -((Fintype.card F : ℤ) - 1) := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        have hpart :
            (monicFinset k (F := F)).filter (fun d => d.eval 0 ≠ 0) =
              (Finset.univ.erase (0 : F)).biUnion (fun b => (monicFinset k).filter (fun d => d.eval 0 = b)) := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · rintro ⟨hd, hne⟩
            exact ⟨d.eval 0, hne, hd, rfl⟩
          · rintro ⟨b, hne, hd, rfl⟩
            exact ⟨hd, hne⟩
        have hdisj :
            Set.PairwiseDisjoint ((Finset.univ.erase (0 : F) : Finset F) : Set F)
              (fun b => (monicFinset k (F := F)).filter (fun d => d.eval 0 = b)) := by
          intro b₁ _ b₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro d h1 h2
          rw [Finset.mem_filter] at h1 h2
          exact hne (h1.2.symm.trans h2.2)
        rw [hpart, Finset.sum_biUnion hdisj]
        have heach :
            ∀ b ∈ Finset.univ.erase (0 : F),
              (∑ d ∈ (monicFinset k (F := F)).filter (fun d => d.eval 0 = b),
                UniqueFactorizationMonoid.moebius d) = -1 := by
          intro b hb
          exact ih k hk.2 hk.1 b (Finset.mem_erase.mp hb).1
        rw [Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
          Finset.card_univ, nsmul_eq_mul]
        have hcard1 : 1 ≤ Fintype.card F := Fintype.card_pos
        have hcast : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 := by omega
        rw [hcast]
        ring
      have hsum_eq :
          (∑ k ∈ Finset.Ico 1 n,
            ((Fintype.card F : ℤ) ^ (n - k - 1)) *
              (∑ d ∈ (monicFinset k (F := F)).filter (fun d => d.eval 0 ≠ 0),
                UniqueFactorizationMonoid.moebius d)) =
            -(∑ k ∈ Finset.Ico 1 n,
              (Fintype.card F : ℤ) ^ (n - k - 1) * ((Fintype.card F : ℤ) - 1)) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro k hk
        rw [hinner k hk]
        ring
      rw [hsum_eq, telescoping_pow (Fintype.card F : ℤ) n hn]
    rw [hk0, hk_mid] at hdbl
    omega

private lemma U_zero : U (F := F) 0 = 1 := by
  simp [U, monicFinset_zero]

private lemma U_eq_neg_card : U (F := F) 1 = -(Fintype.card F : ℤ) := by
  have hdbl := sum_double_filter (F := F) (n := 1) le_rfl (fun _ => True)
  simp only [Finset.filter_true, Finset.sum_const, card_monicFinset, nsmul_eq_mul,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
    pow_one, pow_zero] at hdbl
  have h0 : (∑ d ∈ monicFinset 0 (F := F), (Fintype.card F : ℤ) * UniqueFactorizationMonoid.moebius d) =
      (Fintype.card F : ℤ) := by
    simp [monicFinset_zero]
  have h1 : (∑ d ∈ monicFinset 1 (F := F), (1 : ℤ) * UniqueFactorizationMonoid.moebius d) = U (F := F) 1 := by
    simp [U]
  have h0' : (∑ d ∈ monicFinset 0 (F := F), ((Fintype.card F : ℕ) : ℤ) * UniqueFactorizationMonoid.moebius d) =
      (Fintype.card F : ℤ) := h0
  rw [show (∑ d ∈ monicFinset 0 (F := F), (Fintype.card F : ℤ) * UniqueFactorizationMonoid.moebius d) = (Fintype.card F : ℤ) from h0] at hdbl
  simp only [Nat.cast_one, one_mul] at hdbl
  change (Fintype.card F : ℤ) + U (F := F) 1 = 0 at hdbl
  omega

private lemma U_eq_zero : ∀ n : ℕ, 2 ≤ n → U (F := F) n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hdbl := sum_double_filter (F := F) (n := n) (by omega) (fun _ => True)
    simp only [Finset.filter_true, Finset.sum_const, card_monicFinset, nsmul_eq_mul] at hdbl
    have hrew :
        (∑ k ∈ Finset.range (n + 1),
          ∑ d ∈ monicFinset k (F := F),
            ((Fintype.card F ^ (n - k) : ℕ) : ℤ) * UniqueFactorizationMonoid.moebius d) =
          ∑ k ∈ Finset.range (n + 1), (Fintype.card F : ℤ) ^ (n - k) * U (F := F) k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← Finset.mul_sum]
      push_cast
      rfl
    rw [hrew] at hdbl
    have hsplit :
        Finset.range (n + 1) = insert 0 (insert 1 (insert n (Finset.Ico 2 n))) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp)] at hdbl
    have hmid : (∑ k ∈ Finset.Ico 2 n, (Fintype.card F : ℤ) ^ (n - k) * U (F := F) k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_Ico] at hk
      rw [ih k hk.2 hk.1, mul_zero]
    rw [hmid, add_zero, U_zero, U_eq_neg_card, Nat.sub_zero, Nat.sub_self, pow_zero, one_mul, mul_one] at hdbl
    have hpow : (Fintype.card F : ℤ) ^ n = (Fintype.card F : ℤ) ^ (n - 1) * (Fintype.card F : ℤ) := by
      have hn1 : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn1, pow_succ]
    rw [hpow] at hdbl
    have hcancel :
        (Fintype.card F : ℤ) ^ (n - 1) * (Fintype.card F : ℤ) +
          (Fintype.card F : ℤ) ^ (n - 1) * -(Fintype.card F : ℤ) = 0 := by ring
    omega

private lemma S_zero_eq {n : ℕ} (hn : 2 ≤ n) :
    S (F := F) n 0 = (Fintype.card F : ℤ) - 1 := by
  have hU : U (F := F) n = 0 := U_eq_zero n hn
  have hpart :
      monicFinset n (F := F) =
        Finset.univ.biUnion (fun a : F => (monicFinset n (F := F)).filter (fun f => f.eval 0 = a)) := by
    ext f
    simp
  have hdisj :
      Set.PairwiseDisjoint ((Finset.univ : Finset F) : Set F)
        (fun a : F => (monicFinset n (F := F)).filter (fun f => f.eval 0 = a)) := by
    intro a₁ _ a₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro f h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  rw [U, hpart, Finset.sum_biUnion hdisj] at hU
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))] at hU
  have herase :
      (∑ a ∈ Finset.univ.erase (0 : F),
        ∑ f ∈ (monicFinset n (F := F)).filter (fun f => f.eval 0 = a),
          UniqueFactorizationMonoid.moebius f) = -((Fintype.card F : ℤ) - 1) := by
    have heach :
        ∀ a ∈ Finset.univ.erase (0 : F),
          (∑ f ∈ (monicFinset n (F := F)).filter (fun f => f.eval 0 = a),
            UniqueFactorizationMonoid.moebius f) = -1 := by
      intro a ha
      exact S_eq_neg_one n (by omega) a (Finset.mem_erase.mp ha).1
    rw [Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ, nsmul_eq_mul]
    have hcard1 : 1 ≤ Fintype.card F := Fintype.card_pos
    have hcast : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 := by omega
    rw [hcast]
    ring
  rw [herase] at hU
  change S (F := F) n 0 + -((Fintype.card F : ℤ) - 1) = 0 at hU
  omega

private lemma sum_coeff_eq_S (n : ℕ) (a : F) :
    (∑ c ∈ @Finset.filter (Fin n → F) (fun c : Fin n → F => (polyOf n c).eval 0 = a)
        (Classical.decPred _) Finset.univ,
      UniqueFactorizationMonoid.moebius (polyOf n c)) = S (F := F) n a := by
  have himg :
      (@Finset.filter (Fin n → F) (fun c : Fin n → F => (polyOf n c).eval 0 = a)
          (Classical.decPred _) Finset.univ).image (polyOf n) =
        (monicFinset n (F := F)).filter (fun f => f.eval 0 = a) := by
    ext f
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, monicFinset]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨⟨c, rfl⟩, hc⟩
    · rintro ⟨⟨c, rfl⟩, hf⟩
      exact ⟨c, hf, rfl⟩
  rw [S, ← himg, Finset.sum_image (fun _ _ _ _ h => polyOf_injective n h)]

end OverField

end FqMoebiusConstantTermCosetsAux

theorem Conjectures.TwinPrimes.FqMoebiusConstantTermCosets : (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ), 1 ≤ n →
    let polyOf : (Fin n → F) → Polynomial F := fun c =>
      Polynomial.X ^ n + ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
    let μ : Polynomial F → ℤ := @UniqueFactorizationMonoid.moebius (Polynomial F) _ _
    (∀ a : F, a ≠ 0 →
      (∑ c ∈ @Finset.filter (Fin n → F) (fun c : Fin n → F => (polyOf c).eval 0 = a)
          (Classical.decPred _) Finset.univ, μ (polyOf c)) = -1) ∧
    (2 ≤ n →
      (∑ c ∈ @Finset.filter (Fin n → F) (fun c : Fin n → F => (polyOf c).eval 0 = 0)
          (Classical.decPred _) Finset.univ, μ (polyOf c)) = (Fintype.card F : ℤ) - 1)) := by
  intro F _ _ _ n hn
  dsimp only
  constructor
  · intro a ha
    exact (FqMoebiusConstantTermCosetsAux.sum_coeff_eq_S n a).trans
      (FqMoebiusConstantTermCosetsAux.S_eq_neg_one n hn a ha)
  · intro hn2
    exact (FqMoebiusConstantTermCosetsAux.sum_coeff_eq_S n 0).trans
      (FqMoebiusConstantTermCosetsAux.S_zero_eq hn2)
