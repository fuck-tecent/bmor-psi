import Mathlib

namespace Conjectures.TwinPrimes.F31p1BagshawAux

open scoped BigOperators Classical
open Polynomial Finset

noncomputable section

abbrev P3 := Polynomial (ZMod 3)

/-! ### Section 0: Explicit Finsets of polynomials over `ZMod 3` -/

def ofCoeffs (m : ℕ) (c : Fin m → ZMod 3) : P3 :=
  ∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

lemma ofCoeffs_coeff (m : ℕ) (c : Fin m → ZMod 3) (j : ℕ) :
    (ofCoeffs m c).coeff j = if h : j < m then c ⟨j, h⟩ else 0 := by
  unfold ofCoeffs
  change Polynomial.lcoeff (ZMod 3) j (∑ i : Fin m, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hj : j < m
  · simp only [hj, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro b _ hb
      have hne : j ≠ (b : ℕ) := by
        intro heq
        exact hb (Fin.ext heq.symm)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · simp only [hj, ↓reduceDIte]
    apply Finset.sum_eq_zero
    intro b _
    have hne : j ≠ (b : ℕ) := by omega
    simp [hne]

lemma ofCoeffs_injective (m : ℕ) : Function.Injective (ofCoeffs m) := by
  intro c₁ c₂ h
  funext i
  have hc := congrArg (fun p : P3 => p.coeff i.1) h
  simpa [ofCoeffs_coeff, i.2] using hc

lemma ofCoeffs_degree_lt (m : ℕ) (c : Fin m → ZMod 3) :
    (ofCoeffs m c).degree < (m : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro j hj
  rw [ofCoeffs_coeff]
  have hnot : ¬ j < m := by omega
  simp [hnot]

lemma eq_ofCoeffs_of_degree_lt {m : ℕ} {p : P3} (hp : p.degree < (m : WithBot ℕ)) :
    p = ofCoeffs m (fun i => p.coeff i.1) := by
  ext j
  rw [ofCoeffs_coeff]
  by_cases hj : j < m
  · simp [hj]
  · simp only [hj, ↓reduceDIte]
    exact (Polynomial.degree_lt_iff_coeff_zero p m).mp hp j (by omega)

def polyLt (m : ℕ) : Finset P3 :=
  Finset.univ.image (ofCoeffs m)

lemma mem_polyLt {m : ℕ} {p : P3} :
    p ∈ polyLt m ↔ p.degree < (m : WithBot ℕ) := by
  constructor
  · intro hp
    rcases Finset.mem_image.mp hp with ⟨c, _, rfl⟩
    exact ofCoeffs_degree_lt m c
  · intro hp
    rw [eq_ofCoeffs_of_degree_lt hp]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

lemma card_polyLt (m : ℕ) : (polyLt m).card = 3 ^ m := by
  rw [polyLt, Finset.card_image_of_injective _ (ofCoeffs_injective m),
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]

lemma degree_lt_iff_zero_or_natDegree_lt {m : ℕ} {p : P3} :
    p.degree < (m : WithBot ℕ) ↔ p = 0 ∨ p.natDegree < m := by
  by_cases hp : p = 0
  · subst hp
    simp only [Polynomial.degree_zero, true_or, iff_true]
    exact WithBot.bot_lt_coe m
  · simp only [hp, false_or]
    rw [Polynomial.degree_eq_natDegree hp]
    exact Nat.cast_lt

def monicDeg (m : ℕ) : Finset P3 :=
  (polyLt m).image (fun p => p + Polynomial.X ^ m)

lemma mem_monicDeg {m : ℕ} {q : P3} :
    q ∈ monicDeg m ↔ q.Monic ∧ q.natDegree = m := by
  constructor
  · intro hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    have hdeg : p.degree < (Polynomial.X ^ m : P3).degree := by
      rw [Polynomial.degree_X_pow]
      exact mem_polyLt.mp hp
    refine ⟨?_, ?_⟩
    · exact (Polynomial.monic_X_pow m).add_of_right hdeg
    · rw [add_comm, Polynomial.natDegree_add_eq_left_of_degree_lt hdeg, Polynomial.natDegree_X_pow]
  · rintro ⟨hm, hdeg⟩
    have hsub : (q - Polynomial.X ^ m).degree < (m : WithBot ℕ) := by
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro j hj
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
      by_cases hjm : j = m
      · subst hjm
        simp only [↓reduceIte]
        have hlc : q.coeff j = 1 := by
          rw [← hdeg]
          exact hm.leadingCoeff
        rw [hlc, sub_self]
      · simp only [hjm, ↓reduceIte, sub_zero]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    refine Finset.mem_image.mpr ⟨q - Polynomial.X ^ m, mem_polyLt.mpr hsub, ?_⟩
    abel

lemma card_monicDeg (m : ℕ) : (monicDeg m).card = 3 ^ m := by
  rw [monicDeg, Finset.card_image_of_injective, card_polyLt]
  intro p₁ p₂ h
  exact add_right_cancel h

def monicLe (m : ℕ) : Finset P3 :=
  (Finset.range (m + 1)).biUnion monicDeg

lemma mem_monicLe {m : ℕ} {q : P3} :
    q ∈ monicLe m ↔ q.Monic ∧ q.natDegree ≤ m := by
  simp only [monicLe, Finset.mem_biUnion, Finset.mem_range, mem_monicDeg]
  constructor
  · rintro ⟨k, hk, hmon, hdeg⟩
    exact ⟨hmon, by omega⟩
  · rintro ⟨hmon, hdeg⟩
    exact ⟨q.natDegree, by omega, hmon, rfl⟩

lemma card_monicLe (m : ℕ) : (monicLe m).card ≤ 3 ^ (m + 1) := by
  calc
    (monicLe m).card ≤ ∑ k ∈ Finset.range (m + 1), (monicDeg k).card := Finset.card_biUnion_le
    _ = ∑ k ∈ Finset.range (m + 1), 3 ^ k := by
          apply Finset.sum_congr rfl
          intro k _
          exact card_monicDeg k
    _ ≤ 3 ^ (m + 1) := by
          induction m with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_range_succ]
            have hpow : 3 ^ (n + 1 + 1) = 3 * 3 ^ (n + 1) := by ring
            omega

def monicDivs (P : P3) : Finset P3 :=
  (monicLe P.natDegree).filter (fun D => D ∣ P)

lemma mem_monicDivs {P D : P3} (hP : P ≠ 0) :
    D ∈ monicDivs P ↔ D.Monic ∧ D ∣ P := by
  simp only [monicDivs, Finset.mem_filter, mem_monicLe]
  constructor
  · rintro ⟨⟨hmon, _⟩, hdvd⟩
    exact ⟨hmon, hdvd⟩
  · rintro ⟨hmon, hdvd⟩
    exact ⟨⟨hmon, Polynomial.natDegree_le_of_dvd hdvd hP⟩, hdvd⟩

lemma one_mem_monicDivs {P : P3} (hP : P ≠ 0) : (1 : P3) ∈ monicDivs P :=
  (mem_monicDivs hP).mpr ⟨Polynomial.monic_one, one_dvd P⟩

lemma monicDivs_subset_of_dvd {A B : P3} (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A ∣ B) :
    monicDivs A ⊆ monicDivs B := by
  intro D hD
  rw [mem_monicDivs hA] at hD
  rw [mem_monicDivs hB]
  exact ⟨hD.1, hD.2.trans hAB⟩

lemma card_polyLt_filter_dvd (Δ : ℕ) {E : P3} (hE : E ≠ 0) :
    ((polyLt Δ).filter (fun p => E ∣ p)).card = 3 ^ (Δ - E.natDegree) := by
  let f : P3 → P3 := fun q => q * E
  have hf_inj : Function.Injective f := fun q₁ q₂ h => mul_right_cancel₀ hE h
  have himg : (polyLt Δ).filter (fun p => E ∣ p) = (polyLt (Δ - E.natDegree)).image f := by
    ext p
    simp only [Finset.mem_filter, mem_polyLt, Finset.mem_image, f]
    constructor
    · rintro ⟨hp, ⟨q, rfl⟩⟩
      refine ⟨q, ?_, mul_comm q E⟩
      rw [degree_lt_iff_zero_or_natDegree_lt]
      by_cases hq : q = 0
      · exact Or.inl hq
      · right
        have hmul : E * q ≠ 0 := mul_ne_zero hE hq
        have hdeg : (E * q).natDegree < Δ := by
          rcases degree_lt_iff_zero_or_natDegree_lt.mp hp with h0 | hlt
          · exact absurd h0 hmul
          · exact hlt
        rw [Polynomial.natDegree_mul hE hq] at hdeg
        omega
    · rintro ⟨q, hq, rfl⟩
      refine ⟨?_, ⟨q, mul_comm q E⟩⟩
      rw [degree_lt_iff_zero_or_natDegree_lt]
      by_cases hq0 : q = 0
      · left; simp [hq0]
      · right
        have hqdeg : q.natDegree < Δ - E.natDegree := by
          rcases degree_lt_iff_zero_or_natDegree_lt.mp hq with h0 | hlt
          · exact absurd h0 hq0
          · exact hlt
        rw [Polynomial.natDegree_mul hq0 hE]
        omega
  rw [himg, Finset.card_image_of_injective _ hf_inj, card_polyLt]

/-! ### Section 1: Elementary `𝔽_3[t]` divisor bound -/

lemma normalize_eq_self_of_monic {p : P3} (hp : p.Monic) : normalize p = p := by
  have hmon := Polynomial.monic_normalize hp.ne_zero
  exact Polynomial.eq_of_monic_of_associated hmon hp (normalize_associated p)

lemma monic_of_mem_normalizedFactors {P p : P3}
    (hp : p ∈ UniqueFactorizationMonoid.normalizedFactors P) : p.Monic := by
  have hnorm : normalize p = p := UniqueFactorizationMonoid.normalize_normalized_factor p hp
  have hp0 : p ≠ 0 := (UniqueFactorizationMonoid.prime_of_normalized_factor p hp).ne_zero
  rw [← hnorm]
  exact Polynomial.monic_normalize hp0

lemma irreducible_of_mem_normalizedFactors {P p : P3}
    (hp : p ∈ UniqueFactorizationMonoid.normalizedFactors P) : Irreducible p :=
  UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp

lemma natDegree_pos_of_irreducible {p : P3} (hp : Irreducible p) : 1 ≤ p.natDegree := by
  by_contra h0
  have hd0 : p.natDegree = 0 := by omega
  have hp0 : p ≠ 0 := hp.ne_zero
  have hC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
  have hc0 : p.coeff 0 ≠ 0 := by
    intro h
    rw [h, map_zero] at hC
    exact hp0 hC
  have hu : IsUnit p := by
    rw [hC]
    exact (IsUnit.mk0 (p.coeff 0) hc0).map Polynomial.C
  exact hp.not_isUnit hu

lemma natDegree_eq_sum_normalizedFactors {P : P3} (hP : P ≠ 0) :
    P.natDegree =
      ∑ p ∈ (UniqueFactorizationMonoid.normalizedFactors P).toFinset,
        (UniqueFactorizationMonoid.normalizedFactors P).count p * p.natDegree := by
  have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors hP
  have hprod_ne : (UniqueFactorizationMonoid.normalizedFactors P).prod ≠ 0 := by
    intro h0
    rcases hassoc with ⟨u, hu⟩
    rw [h0, zero_mul] at hu
    exact hP hu.symm
  have hdeg_eq : P.natDegree = ((UniqueFactorizationMonoid.normalizedFactors P).prod).natDegree := by
    rcases hassoc with ⟨u, hu⟩
    conv_lhs => rw [← hu]
    have hu0 : (u : P3) ≠ 0 := u.ne_zero
    rw [Polynomial.natDegree_mul hprod_ne hu0,
        Polynomial.natDegree_eq_zero_of_isUnit u.isUnit, add_zero]
  rw [hdeg_eq]
  have hprod_eq :
      (UniqueFactorizationMonoid.normalizedFactors P).prod =
        ∏ p ∈ (UniqueFactorizationMonoid.normalizedFactors P).toFinset,
          p ^ (UniqueFactorizationMonoid.normalizedFactors P).count p := by
    rw [Finset.prod_multiset_count]
  rw [hprod_eq]
  rw [Polynomial.natDegree_prod _ _ (fun p hp => by
        exact pow_ne_zero _ (UniqueFactorizationMonoid.prime_of_normalized_factor p
          (Multiset.mem_toFinset.mp hp)).ne_zero)]
  apply Finset.sum_congr rfl
  intro p _
  rw [Polynomial.natDegree_pow]

lemma prod_normalizedFactors_eq_of_monic {P : P3} (hP : P.Monic) :
    (UniqueFactorizationMonoid.normalizedFactors P).prod = P := by
  have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors hP.ne_zero
  have hmon : (UniqueFactorizationMonoid.normalizedFactors P).prod.Monic := by
    rw [Finset.prod_multiset_count]
    exact Polynomial.monic_prod_of_monic _ _ (fun p hp =>
      (monic_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hp)).pow _)
  exact Polynomial.eq_of_monic_of_associated hmon hP hassoc

lemma card_monicDivs_le_prod_count {P : P3} (hP : P ≠ 0) :
    (monicDivs P).card ≤
      ∏ p ∈ (UniqueFactorizationMonoid.normalizedFactors P).toFinset,
        ((UniqueFactorizationMonoid.normalizedFactors P).count p + 1) := by
  set S := (UniqueFactorizationMonoid.normalizedFactors P).toFinset
  let φ : P3 → ∀ p : S, Fin ((UniqueFactorizationMonoid.normalizedFactors P).count p.1 + 1) :=
    fun D p =>
      if h : (UniqueFactorizationMonoid.normalizedFactors D).count p.1 ≤
          (UniqueFactorizationMonoid.normalizedFactors P).count p.1 then
        ⟨(UniqueFactorizationMonoid.normalizedFactors D).count p.1, Nat.lt_succ_of_le h⟩
      else ⟨0, Nat.zero_lt_succ _⟩
  have hle_nf : ∀ D ∈ monicDivs P,
      UniqueFactorizationMonoid.normalizedFactors D ≤
        UniqueFactorizationMonoid.normalizedFactors P := by
    intro D hD
    have ⟨hmon, hdvd⟩ := (mem_monicDivs hP).mp hD
    exact (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      hmon.ne_zero hP).mp hdvd
  have hinj : Set.InjOn φ (monicDivs P : Set P3) := by
    intro D₁ hD₁ D₂ hD₂ heq
    have hD₁' : D₁ ∈ monicDivs P := hD₁
    have hD₂' : D₂ ∈ monicDivs P := hD₂
    have hle₁ := hle_nf D₁ hD₁'
    have hle₂ := hle_nf D₂ hD₂'
    have hnf_eq :
        UniqueFactorizationMonoid.normalizedFactors D₁ =
          UniqueFactorizationMonoid.normalizedFactors D₂ := by
      ext p
      by_cases hp : p ∈ S
      · have h1 := Multiset.count_le_of_le p hle₁
        have h2 := Multiset.count_le_of_le p hle₂
        have hval := congrArg (fun g => (g ⟨p, hp⟩).val) heq
        simpa [φ, h1, h2] using hval
      · have hp_notmem : p ∉ UniqueFactorizationMonoid.normalizedFactors P := by
          intro hm
          exact hp (Multiset.mem_toFinset.mpr hm)
        have h0 : (UniqueFactorizationMonoid.normalizedFactors P).count p = 0 :=
          Multiset.count_eq_zero.mpr hp_notmem
        have h1 : (UniqueFactorizationMonoid.normalizedFactors D₁).count p = 0 :=
          Nat.eq_zero_of_le_zero (h0 ▸ Multiset.count_le_of_le p hle₁)
        have h2 : (UniqueFactorizationMonoid.normalizedFactors D₂).count p = 0 :=
          Nat.eq_zero_of_le_zero (h0 ▸ Multiset.count_le_of_le p hle₂)
        rw [h1, h2]
    have hmon₁ := ((mem_monicDivs hP).mp hD₁').1
    have hmon₂ := ((mem_monicDivs hP).mp hD₂').1
    have hassoc : Associated D₁ D₂ := by
      have ha₁ := UniqueFactorizationMonoid.prod_normalizedFactors hmon₁.ne_zero
      have ha₂ := UniqueFactorizationMonoid.prod_normalizedFactors hmon₂.ne_zero
      rw [hnf_eq] at ha₁
      exact ha₁.symm.trans ha₂
    exact Polynomial.eq_of_monic_of_associated hmon₁ hmon₂ hassoc
  calc
    (monicDivs P).card = ((monicDivs P).image φ).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (∀ p : S, Fin ((UniqueFactorizationMonoid.normalizedFactors P).count p.1 + 1)) :=
      Finset.card_le_univ _
    _ = ∏ p : S, ((UniqueFactorizationMonoid.normalizedFactors P).count p.1 + 1) := by
      simp [Fintype.card_pi, Fintype.card_fin]
    _ = ∏ p ∈ S, ((UniqueFactorizationMonoid.normalizedFactors P).count p + 1) :=
      Finset.prod_coe_sort S (fun p => (UniqueFactorizationMonoid.normalizedFactors P).count p + 1)

lemma nat_add_one_le_const_mul_three_rpow (a : ℝ) (ha : 0 < a) (n : ℕ) :
    ((n : ℝ) + 1) ≤ (1 + 1 / (a * Real.log 3)) * (3 : ℝ) ^ (a * (n : ℝ)) := by
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have halog : 0 < a * Real.log 3 := mul_pos ha hlog
  have hexp : (3 : ℝ) ^ (a * (n : ℝ)) = Real.exp (a * Real.log 3 * (n : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    congr 1
    ring
  rw [hexp]
  have hlin : 1 + a * Real.log 3 * (n : ℝ) ≤ Real.exp (a * Real.log 3 * (n : ℝ)) := by
    linarith [Real.add_one_le_exp (a * Real.log 3 * (n : ℝ))]
  have hMpos : 0 ≤ 1 + 1 / (a * Real.log 3) := by positivity
  calc
    (n : ℝ) + 1 ≤ (1 + 1 / (a * Real.log 3)) * (1 + a * Real.log 3 * (n : ℝ)) := by
      have hcancel : 1 / (a * Real.log 3) * (a * Real.log 3 * (n : ℝ)) = (n : ℝ) := by
        field_simp [halog.ne']
      have hnonneg1 : 0 ≤ a * Real.log 3 * (n : ℝ) := by positivity
      have hnonneg2 : 0 ≤ 1 / (a * Real.log 3) := by positivity
      nlinarith
    _ ≤ (1 + 1 / (a * Real.log 3)) * Real.exp (a * Real.log 3 * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hlin hMpos

lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hgt : ∀ i ∈ t, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    have hprod_nonneg : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg hft
    exact mul_le_mul hga (ih hft hgt) hprod_nonneg (hfa.trans hga)

lemma divisor_bound (ε' : ℝ) (hε' : 0 < ε') :
    ∃ C_τ : ℝ, 1 ≤ C_τ ∧ ∀ P : P3, P ≠ 0 →
      ((monicDivs P).card : ℝ) ≤ C_τ * (3 : ℝ) ^ (ε' * (P.natDegree : ℝ)) := by
  set D₀ : ℕ := Nat.ceil (1 / ε') + 1
  set M : ℝ := 1 + 1 / (ε' * Real.log 3)
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hM1 : 1 ≤ M := by
    dsimp [M]
    have : 0 ≤ 1 / (ε' * Real.log 3) := by positivity
    linarith
  have hD₀_ge : 1 ≤ ε' * (D₀ : ℝ) := by
    have hceil : 1 / ε' ≤ (Nat.ceil (1 / ε') : ℝ) := Nat.le_ceil (1 / ε')
    have hle : 1 / ε' ≤ (D₀ : ℝ) := by
      dsimp [D₀]
      push_cast
      linarith
    have := mul_le_mul_of_nonneg_left hle hε'.le
    rwa [mul_one_div_cancel hε'.ne'] at this
  have h2le : (2 : ℝ) ≤ (3 : ℝ) ^ (ε' * (D₀ : ℝ)) := by
    calc
      (2 : ℝ) ≤ (3 : ℝ) ^ (1 : ℝ) := by norm_num
      _ ≤ (3 : ℝ) ^ (ε' * (D₀ : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hD₀_ge
  refine ⟨M ^ (3 ^ (D₀ + 1)), one_le_pow₀ hM1, ?_⟩
  intro P hP
  set S := (UniqueFactorizationMonoid.normalizedFactors P).toFinset
  have hcard_le : ((monicDivs P).card : ℝ) ≤
      ∏ p ∈ S, (((UniqueFactorizationMonoid.normalizedFactors P).count p : ℝ) + 1) := by
    exact_mod_cast card_monicDivs_le_prod_count hP
  have hpow_eq : (3 : ℝ) ^ (ε' * (P.natDegree : ℝ)) =
      ∏ p ∈ S, (3 : ℝ) ^ (ε' * ((UniqueFactorizationMonoid.normalizedFactors P).count p * p.natDegree : ℕ)) := by
    rw [natDegree_eq_sum_normalizedFactors hP]
    rw [← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 3)]
    congr 1
    push_cast
    rw [Finset.mul_sum]
  have hfactor : ∀ p ∈ S,
      (((UniqueFactorizationMonoid.normalizedFactors P).count p : ℝ) + 1) ≤
        (if p.natDegree < D₀ then M else 1) *
          (3 : ℝ) ^ (ε' * ((UniqueFactorizationMonoid.normalizedFactors P).count p * p.natDegree : ℕ)) := by
    intro p hp
    set e := (UniqueFactorizationMonoid.normalizedFactors P).count p
    have hirr : Irreducible p := irreducible_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hp)
    have hdeg1 : 1 ≤ p.natDegree := natDegree_pos_of_irreducible hirr
    by_cases hlt : p.natDegree < D₀
    · simp only [hlt, ↓reduceIte]
      calc
        ((e : ℝ) + 1) ≤ M * (3 : ℝ) ^ (ε' * (e : ℝ)) :=
          nat_add_one_le_const_mul_three_rpow ε' hε' e
        _ ≤ M * (3 : ℝ) ^ (ε' * ((e * p.natDegree : ℕ) : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have hd : (1 : ℝ) ≤ (p.natDegree : ℝ) := by exact_mod_cast hdeg1
          have he0 : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
          have h1 : (e : ℝ) ≤ (e : ℝ) * (p.natDegree : ℝ) := by nlinarith
          push_cast
          exact mul_le_mul_of_nonneg_left h1 hε'.le
    · simp only [hlt, ↓reduceIte, one_mul]
      have hge : D₀ ≤ p.natDegree := Nat.le_of_not_lt hlt
      have he2 : ((e : ℝ) + 1) ≤ (2 : ℝ) ^ e := by
        have : e + 1 ≤ 2 ^ e := by
          induction e with
          | zero => simp
          | succ n ih =>
            have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
            rw [pow_succ]
            omega
        exact_mod_cast this
      calc
        ((e : ℝ) + 1) ≤ (2 : ℝ) ^ e := he2
        _ ≤ ((3 : ℝ) ^ (ε' * (D₀ : ℝ))) ^ e := pow_le_pow_left₀ (by norm_num) h2le e
        _ = (3 : ℝ) ^ (ε' * (D₀ : ℝ) * (e : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
        _ ≤ (3 : ℝ) ^ (ε' * ((e * p.natDegree : ℕ) : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have hd : (D₀ : ℝ) ≤ (p.natDegree : ℝ) := by exact_mod_cast hge
          have he0 : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
          push_cast
          have hmul : (D₀ : ℝ) * (e : ℝ) ≤ (e : ℝ) * (p.natDegree : ℝ) := by
            rw [mul_comm (D₀ : ℝ) (e : ℝ)]
            exact mul_le_mul_of_nonneg_left hd he0
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hmul hε'.le
  have hprod_le :
      ∏ p ∈ S, (((UniqueFactorizationMonoid.normalizedFactors P).count p : ℝ) + 1) ≤
        (∏ p ∈ S, if p.natDegree < D₀ then M else 1) *
          (3 : ℝ) ^ (ε' * (P.natDegree : ℝ)) := by
    rw [hpow_eq, ← Finset.prod_mul_distrib]
    exact finset_prod_le_prod_real S _ _ (fun p _ => by positivity) hfactor
  have hsmall_le : (∏ p ∈ S, if p.natDegree < D₀ then M else 1) ≤ M ^ (3 ^ (D₀ + 1)) := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    apply pow_le_pow_right₀ hM1
    have hsub : S.filter (fun p => p.natDegree < D₀) ⊆ monicLe D₀ := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [mem_monicLe]
      exact ⟨monic_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hp.1), Nat.le_of_lt hp.2⟩
    exact (Finset.card_le_card hsub).trans (card_monicLe D₀)
  calc
    ((monicDivs P).card : ℝ) ≤
        ∏ p ∈ S, (((UniqueFactorizationMonoid.normalizedFactors P).count p : ℝ) + 1) := hcard_le
    _ ≤ (∏ p ∈ S, if p.natDegree < D₀ then M else 1) * (3 : ℝ) ^ (ε' * (P.natDegree : ℝ)) := hprod_le
    _ ≤ M ^ (3 ^ (D₀ + 1)) * (3 : ℝ) ^ (ε' * (P.natDegree : ℝ)) :=
      mul_le_mul_of_nonneg_right hsmall_le (by positivity)

/-! ### Section 2: `lcmTuple` via prime powers, coprimality, and square-covering -/

lemma pow_dvd_iff_le_count {p Q : P3} (hp_irr : Irreducible p) (hp_mon : p.Monic)
    (hQ : Q ≠ 0) (e : ℕ) :
    p ^ e ∣ Q ↔ e ≤ (UniqueFactorizationMonoid.normalizedFactors Q).count p := by
  have hp_norm : normalize p = p := normalize_eq_self_of_monic hp_mon
  have hp_nf : UniqueFactorizationMonoid.normalizedFactors (p ^ e) = Multiset.replicate e p := by
    rw [UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_irreducible hp_irr, hp_norm]
    simp [Multiset.nsmul_singleton]
  rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        (pow_ne_zero e hp_mon.ne_zero) hQ, hp_nf, Multiset.le_iff_count]
  constructor
  · intro h
    simpa [Multiset.count_replicate] using h p
  · intro h q
    by_cases hqp : q = p
    · subst hqp
      simpa [Multiset.count_replicate] using h
    · simp [Multiset.count_replicate, Ne.symm hqp]

lemma normalizedFactors_prod_prime_pow (S : Finset P3) (e : P3 → ℕ)
    (hS : ∀ q ∈ S, Irreducible q ∧ q.Monic) :
    UniqueFactorizationMonoid.normalizedFactors (∏ q ∈ S, q ^ e q) =
      ∑ q ∈ S, Multiset.replicate (e q) q := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_irr : Irreducible a := (hS a (Finset.mem_insert_self a s)).1
    have ha_mon : a.Monic := (hS a (Finset.mem_insert_self a s)).2
    have hs : ∀ q ∈ s, Irreducible q ∧ q.Monic :=
      fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hprod_mon : (∏ q ∈ s, q ^ e q).Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun q hq => (hs q hq).2.pow _)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
        UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero _ ha_mon.ne_zero) hprod_mon.ne_zero,
        UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_irreducible ha_irr,
        normalize_eq_self_of_monic ha_mon, ih hs]
    simp [Multiset.nsmul_singleton]

lemma count_sum_replicate {α : Type*} [DecidableEq α] (S : Finset α) (e : α → ℕ) (p : α) :
    (∑ q ∈ S, Multiset.replicate (e q) q).count p = if p ∈ S then e p else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.count_add, Multiset.count_replicate, ih]
    by_cases hpa : p = a
    · subst hpa
      simp [ha]
    · have hne : a ≠ p := Ne.symm hpa
      simp [hne, hpa]

lemma isCoprime_of_disjoint_normalizedFactors {A B : P3} (hA : A ≠ 0) (hB : B ≠ 0)
    (hdisj : ∀ p : P3, p ∈ UniqueFactorizationMonoid.normalizedFactors A →
      p ∉ UniqueFactorizationMonoid.normalizedFactors B) : IsCoprime A B := by
  set g := EuclideanDomain.gcd A B
  have hgA : g ∣ A := EuclideanDomain.gcd_dvd_left A B
  have hgB : g ∣ B := EuclideanDomain.gcd_dvd_right A B
  have hg_ne : g ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hgA
    exact hA hgA
  have hg_unit : IsUnit g := by
    by_contra hnu
    have hnf_ne : UniqueFactorizationMonoid.normalizedFactors g ≠ 0 := by
      intro h0
      have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors hg_ne
      rw [h0, Multiset.prod_zero] at hassoc
      rcases hassoc with ⟨u, hu⟩
      rw [one_mul] at hu
      exact hnu (hu ▸ u.isUnit)
    rcases Multiset.exists_mem_of_ne_zero hnf_ne with ⟨p, hp⟩
    have hleA := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hg_ne hA).mp hgA
    have hleB := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hg_ne hB).mp hgB
    exact hdisj p (Multiset.mem_of_le hleA hp) (Multiset.mem_of_le hleB hp)
  rcases hg_unit with ⟨u, hu⟩
  refine ⟨(u⁻¹ : P3ˣ) * EuclideanDomain.gcdA A B, (u⁻¹ : P3ˣ) * EuclideanDomain.gcdB A B, ?_⟩
  have hbez := EuclideanDomain.gcd_eq_gcd_ab A B
  calc
    (u⁻¹ : P3ˣ) * EuclideanDomain.gcdA A B * A + (u⁻¹ : P3ˣ) * EuclideanDomain.gcdB A B * B
      = (u⁻¹ : P3ˣ) * (A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B) := by ring
    _ = (u⁻¹ : P3ˣ) * g := by rw [← hbez]
    _ = (u⁻¹ : P3ˣ) * (u : P3) := by rw [← hu]
    _ = 1 := Units.inv_mul u

def primesOfTuple {k : ℕ} (X : Fin k → P3) : Finset P3 :=
  Finset.univ.biUnion (fun s => (UniqueFactorizationMonoid.normalizedFactors (X s)).toFinset)

def maxCountTuple {k : ℕ} (X : Fin k → P3) (p : P3) : ℕ :=
  Finset.univ.sup (fun s => (UniqueFactorizationMonoid.normalizedFactors (X s)).count p)

def lcmTuple {k : ℕ} (X : Fin k → P3) : P3 :=
  ∏ p ∈ primesOfTuple X, p ^ (maxCountTuple X p)

lemma lcmTuple_monic {k : ℕ} (X : Fin k → P3) : (lcmTuple X).Monic := by
  unfold lcmTuple
  apply Polynomial.monic_prod_of_monic
  intro p hp
  rcases Finset.mem_biUnion.mp hp with ⟨s, _, hps⟩
  exact (monic_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hps)).pow _

lemma normalizedFactors_lcmTuple_count {k : ℕ} (X : Fin k → P3) (p : P3) :
    (UniqueFactorizationMonoid.normalizedFactors (lcmTuple X)).count p = maxCountTuple X p := by
  have hS : ∀ q ∈ primesOfTuple X, Irreducible q ∧ q.Monic := by
    intro q hq
    rcases Finset.mem_biUnion.mp hq with ⟨s, _, hqs⟩
    have hmem := Multiset.mem_toFinset.mp hqs
    exact ⟨irreducible_of_mem_normalizedFactors hmem, monic_of_mem_normalizedFactors hmem⟩
  unfold lcmTuple
  rw [normalizedFactors_prod_prime_pow _ _ hS, count_sum_replicate]
  by_cases hp : p ∈ primesOfTuple X
  · simp [hp]
  · simp only [hp, ↓reduceIte]
    symm
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro s _
    have hnot : p ∉ UniqueFactorizationMonoid.normalizedFactors (X s) := by
      intro hmem
      exact hp (Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, Multiset.mem_toFinset.mpr hmem⟩)
    simp [Multiset.count_eq_zero.mpr hnot]

lemma dvd_lcmTuple {k : ℕ} {X : Fin k → P3} (hX : ∀ s, X s ≠ 0) (s : Fin k) :
    X s ∣ lcmTuple X := by
  rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        (hX s) (lcmTuple_monic X).ne_zero, Multiset.le_iff_count]
  intro p
  rw [normalizedFactors_lcmTuple_count]
  exact Finset.le_sup (f := fun t => (UniqueFactorizationMonoid.normalizedFactors (X t)).count p)
    (Finset.mem_univ s)

lemma lcmTuple_dvd {k : ℕ} {X : Fin k → P3} {Q : P3} (hQ : Q ≠ 0) (h : ∀ s, X s ∣ Q) :
    lcmTuple X ∣ Q := by
  rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        (lcmTuple_monic X).ne_zero hQ, Multiset.le_iff_count]
  intro p
  rw [normalizedFactors_lcmTuple_count]
  apply Finset.sup_le
  intro s _
  by_cases hXs : X s = 0
  · have h0 := h s
    rw [hXs] at h0
    exact absurd (zero_dvd_iff.mp h0) hQ
  · exact Multiset.count_le_of_le p
      ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hXs hQ).mp (h s))

lemma exists_count_eq_lcmTuple {k : ℕ} {X : Fin k → P3}
    {p : P3} (he : 1 ≤ (UniqueFactorizationMonoid.normalizedFactors (lcmTuple X)).count p) :
    ∃ s : Fin k,
      (UniqueFactorizationMonoid.normalizedFactors (X s)).count p =
        (UniqueFactorizationMonoid.normalizedFactors (lcmTuple X)).count p := by
  rw [normalizedFactors_lcmTuple_count] at he ⊢
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    unfold maxCountTuple at he
    rw [hemp] at he
    simp at he
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_sup Finset.univ hne
    (fun t => (UniqueFactorizationMonoid.normalizedFactors (X t)).count p)
  exact ⟨s, hs.symm⟩

lemma square_covering_of_sum_zero {k : ℕ} {X' a' : Fin k → P3}
    (hX'_mon : ∀ s, (X' s).Monic)
    (hcop : ∀ s, IsCoprime (a' s) (X' s))
    (hsum : ∑ s : Fin k, a' s * (lcmTuple X' /ₘ X' s) = 0) :
    ∀ p : P3, Irreducible p → p.Monic →
      1 ≤ (UniqueFactorizationMonoid.normalizedFactors (lcmTuple X')).count p →
      ∃ s₁ s₂ : Fin k, s₁ ≠ s₂ ∧
        p ^ (UniqueFactorizationMonoid.normalizedFactors (lcmTuple X')).count p ∣ X' s₁ ∧
        p ^ (UniqueFactorizationMonoid.normalizedFactors (lcmTuple X')).count p ∣ X' s₂ := by
  set L := lcmTuple X'
  have hX'_ne : ∀ s, X' s ≠ 0 := fun s => (hX'_mon s).ne_zero
  have hL_mon : L.Monic := lcmTuple_monic X'
  have hL_ne : L ≠ 0 := hL_mon.ne_zero
  intro p hp_irr hp_mon he
  set e := (UniqueFactorizationMonoid.normalizedFactors L).count p
  obtain ⟨s₁, hs₁⟩ := exists_count_eq_lcmTuple he
  have hs₁_dvd : p ^ e ∣ X' s₁ := (pow_dvd_iff_le_count hp_irr hp_mon (hX'_ne s₁) e).mpr hs₁.ge
  by_contra hno
  push Not at hno
  have hlt_other : ∀ t : Fin k, t ≠ s₁ →
      (UniqueFactorizationMonoid.normalizedFactors (X' t)).count p < e := by
    intro t ht
    have hndvd : ¬ (p ^ e ∣ X' t) := hno s₁ t ht.symm hs₁_dvd
    have hnotle : ¬ (e ≤ (UniqueFactorizationMonoid.normalizedFactors (X' t)).count p) := by
      rwa [← pow_dvd_iff_le_count hp_irr hp_mon (hX'_ne t) e]
    omega
  have hmul_div : ∀ t : Fin k, (L /ₘ X' t) * X' t = L := by
    intro t
    have hdvd := dvd_lcmTuple hX'_ne t
    have hrem : L %ₘ X' t = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd (hX'_mon t)).mpr hdvd
    have hdm := Polynomial.modByMonic_add_div L (X' t)
    rw [hrem, zero_add, mul_comm] at hdm
    exact hdm
  have hp_dvd_other : ∀ t : Fin k, t ≠ s₁ → p ∣ (L /ₘ X' t) := by
    intro t ht
    have hq_ne : L /ₘ X' t ≠ 0 := by
      intro h0
      have := hmul_div t
      rw [h0, zero_mul] at this
      exact hL_ne this.symm
    have hcnt := congrArg (fun Q => (UniqueFactorizationMonoid.normalizedFactors Q).count p) (hmul_div t)
    rw [UniqueFactorizationMonoid.normalizedFactors_mul hq_ne (hX'_ne t), Multiset.count_add] at hcnt
    have h1 : 1 ≤ (UniqueFactorizationMonoid.normalizedFactors (L /ₘ X' t)).count p := by
      have := hlt_other t ht
      omega
    simpa [pow_one] using (pow_dvd_iff_le_count hp_irr hp_mon hq_ne 1).mpr h1
  have hp_dvd_term : p ∣ a' s₁ * (L /ₘ X' s₁) := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun t => a' t * (L /ₘ X' t)) (Finset.mem_univ s₁)
    rw [hsum] at hsplit
    have heq : a' s₁ * (L /ₘ X' s₁) = - ∑ t ∈ Finset.univ.erase s₁, a' t * (L /ₘ X' t) :=
      eq_neg_of_add_eq_zero_left hsplit
    rw [heq]
    apply dvd_neg.mpr
    apply Finset.dvd_sum
    intro t ht
    exact dvd_mul_of_dvd_right (hp_dvd_other t (Finset.ne_of_mem_erase ht)) _
  have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
  rcases hp_prime.dvd_or_dvd hp_dvd_term with hp_a | hp_q
  · have hp_X : p ∣ X' s₁ := (dvd_pow_self p (by omega : e ≠ 0)).trans hs₁_dvd
    have hp_one : p ∣ 1 := by
      rcases hcop s₁ with ⟨u, v, huv⟩
      rw [← huv]
      exact dvd_add (dvd_mul_of_dvd_right hp_a u) (dvd_mul_of_dvd_right hp_X v)
    exact hp_irr.not_isUnit (isUnit_of_dvd_one hp_one)
  · have hpe1 : p ^ (e + 1) ∣ L := by
      rw [← hmul_div s₁, pow_succ, mul_comm]
      exact mul_dvd_mul hp_q hs₁_dvd
    have hle := (pow_dvd_iff_le_count hp_irr hp_mon hL_ne (e + 1)).mp hpe1
    omega

lemma deg_lcmTuple_le_half_sum {k : ℕ} {X' : Fin k → P3}
    (hX'_mon : ∀ s, (X' s).Monic)
    (hcov : ∀ p : P3, Irreducible p → p.Monic →
      1 ≤ (UniqueFactorizationMonoid.normalizedFactors (lcmTuple X')).count p →
      ∃ s₁ s₂ : Fin k, s₁ ≠ s₂ ∧
        p ^ (UniqueFactorizationMonoid.normalizedFactors (lcmTuple X')).count p ∣ X' s₁ ∧
        p ^ (UniqueFactorizationMonoid.normalizedFactors (lcmTuple X')).count p ∣ X' s₂) :
    2 * (lcmTuple X').natDegree ≤ ∑ s : Fin k, (X' s).natDegree := by
  set L := lcmTuple X'
  have hX'_ne : ∀ s, X' s ≠ 0 := fun s => (hX'_mon s).ne_zero
  have hL_ne : L ≠ 0 := (lcmTuple_monic X').ne_zero
  set SL := (UniqueFactorizationMonoid.normalizedFactors L).toFinset
  rw [natDegree_eq_sum_normalizedFactors hL_ne, Finset.mul_sum]
  have hsum_X : ∀ s : Fin k,
      ∑ p ∈ SL, (UniqueFactorizationMonoid.normalizedFactors (X' s)).count p * p.natDegree ≤
        (X' s).natDegree := by
    intro s
    rw [natDegree_eq_sum_normalizedFactors (hX'_ne s)]
    have hsub : (UniqueFactorizationMonoid.normalizedFactors (X' s)).toFinset ⊆ SL := by
      intro p hp
      rw [Multiset.mem_toFinset] at hp ⊢
      exact Multiset.mem_of_le
        ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          (hX'_ne s) hL_ne).mp (dvd_lcmTuple hX'_ne s)) hp
    rw [← Finset.sum_subset hsub]
    intro p _ hpnot
    have hp_nm : p ∉ UniqueFactorizationMonoid.normalizedFactors (X' s) := by
      intro hm
      exact hpnot (Multiset.mem_toFinset.mpr hm)
    simp [Multiset.count_eq_zero.mpr hp_nm]
  calc
    ∑ p ∈ SL, 2 * ((UniqueFactorizationMonoid.normalizedFactors L).count p * p.natDegree)
      ≤ ∑ p ∈ SL, (∑ s : Fin k, (UniqueFactorizationMonoid.normalizedFactors (X' s)).count p * p.natDegree) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp_mem := Multiset.mem_toFinset.mp hp
        have hp_irr := irreducible_of_mem_normalizedFactors hp_mem
        have hp_mon := monic_of_mem_normalizedFactors hp_mem
        have he : 1 ≤ (UniqueFactorizationMonoid.normalizedFactors L).count p :=
          Multiset.one_le_count_iff_mem.mpr hp_mem
        obtain ⟨s₁, s₂, hne, h1, h2⟩ := hcov p hp_irr hp_mon he
        have hc1 := (pow_dvd_iff_le_count hp_irr hp_mon (hX'_ne s₁) _).mp h1
        have hc2 := (pow_dvd_iff_le_count hp_irr hp_mon (hX'_ne s₂) _).mp h2
        have hpair :
            (UniqueFactorizationMonoid.normalizedFactors (X' s₁)).count p * p.natDegree +
              (UniqueFactorizationMonoid.normalizedFactors (X' s₂)).count p * p.natDegree ≤
              ∑ s : Fin k, (UniqueFactorizationMonoid.normalizedFactors (X' s)).count p * p.natDegree := by
          have hsub : ({s₁, s₂} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
          calc
            _ = ∑ s ∈ ({s₁, s₂} : Finset (Fin k)),
                  (UniqueFactorizationMonoid.normalizedFactors (X' s)).count p * p.natDegree := by
                rw [Finset.sum_pair hne]
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
        have hle2 : 2 * ((UniqueFactorizationMonoid.normalizedFactors L).count p * p.natDegree) ≤
            (UniqueFactorizationMonoid.normalizedFactors (X' s₁)).count p * p.natDegree +
              (UniqueFactorizationMonoid.normalizedFactors (X' s₂)).count p * p.natDegree := by
          nlinarith
        exact hle2.trans hpair
    _ = ∑ s : Fin k, ∑ p ∈ SL, (UniqueFactorizationMonoid.normalizedFactors (X' s)).count p * p.natDegree :=
        Finset.sum_comm
    _ ≤ ∑ s : Fin k, (X' s).natDegree := Finset.sum_le_sum (fun s _ => hsum_X s)

lemma prime_power_shared_of_cov {k : ℕ} {X' : Fin k → P3}
    (hX'_mon : ∀ s, (X' s).Monic)
    (hcov : ∀ p : P3, Irreducible p → p.Monic →
      1 ≤ (UniqueFactorizationMonoid.normalizedFactors (lcmTuple X')).count p →
      ∃ s₁ s₂ : Fin k, s₁ ≠ s₂ ∧
        p ^ (UniqueFactorizationMonoid.normalizedFactors (lcmTuple X')).count p ∣ X' s₁ ∧
        p ^ (UniqueFactorizationMonoid.normalizedFactors (lcmTuple X')).count p ∣ X' s₂) :
    ∀ (s : Fin k) (p : P3), Irreducible p → p.Monic →
      p ∈ UniqueFactorizationMonoid.normalizedFactors (X' s) →
      ∃ t : Fin k, t ≠ s ∧
        p ^ (UniqueFactorizationMonoid.normalizedFactors (X' s)).count p ∣ X' t := by
  have hX'_ne : ∀ u, X' u ≠ 0 := fun u => (hX'_mon u).ne_zero
  have hL_ne : lcmTuple X' ≠ 0 := (lcmTuple_monic X').ne_zero
  intro s p hp_irr hp_mon hp_mem
  have hle_nf :=
    (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      (hX'_ne s) hL_ne).mp (dvd_lcmTuple hX'_ne s)
  have hcnt_le :
      (UniqueFactorizationMonoid.normalizedFactors (X' s)).count p ≤
        (UniqueFactorizationMonoid.normalizedFactors (lcmTuple X')).count p :=
    Multiset.count_le_of_le p hle_nf
  have he1 : 1 ≤ (UniqueFactorizationMonoid.normalizedFactors (lcmTuple X')).count p := by
    have := Multiset.one_le_count_iff_mem.mpr hp_mem
    omega
  obtain ⟨s₁, s₂, hne, h1, h2⟩ := hcov p hp_irr hp_mon he1
  by_cases hs₁ : s₁ = s
  · exact ⟨s₂, by rw [← hs₁]; exact hne.symm, (pow_dvd_pow p hcnt_le).trans h2⟩
  · exact ⟨s₁, hs₁, (pow_dvd_pow p hcnt_le).trans h1⟩

/-! ### Section 3: Nondegenerate bilinear pairing and dual kernel-size identity -/

def polySubmodule (m : ℕ) : Submodule (ZMod 3) P3 :=
  { carrier := {p : P3 | p.degree < (m : WithBot ℕ)}, zero_mem' := by change (0 : P3).degree < (m : WithBot ℕ); simp, add_mem' := fun ha hb => lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ha hb), smul_mem' := fun c _ hp => lt_of_le_of_lt (Polynomial.degree_smul_le c _) hp }

def ofCoeffsEquiv (m : ℕ) : (Fin m → ZMod 3) ≃ₗ[ZMod 3] polySubmodule m where
  toFun := fun c => ⟨ofCoeffs m c, ofCoeffs_degree_lt m c⟩
  map_add' := fun c₁ c₂ => by
    apply Subtype.ext
    ext j
    simp only [Submodule.coe_add, Polynomial.coeff_add, ofCoeffs_coeff, Pi.add_apply]
    split_ifs <;> simp
  map_smul' := fun r c => by
    apply Subtype.ext
    ext j
    change (ofCoeffs m (r • c)).coeff j = (r • ofCoeffs m c).coeff j
    rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, ofCoeffs_coeff, ofCoeffs_coeff]
    split_ifs <;> simp [Pi.smul_apply, smul_eq_mul]
  invFun := fun p i => (p : P3).coeff i.1
  left_inv := fun c => by
    funext i
    simp [ofCoeffs_coeff, i.2]
  right_inv := fun p => by
    apply Subtype.ext
    exact (eq_ofCoeffs_of_degree_lt p.2).symm

instance instFintypePolySubmodule (m : ℕ) : Fintype (polySubmodule m) :=
  Fintype.ofEquiv (Fin m → ZMod 3) (ofCoeffsEquiv m).toEquiv

lemma finrank_polySubmodule (m : ℕ) : Module.finrank (ZMod 3) (polySubmodule m) = m := by
  rw [← (ofCoeffsEquiv m).finrank_eq, Module.finrank_fin_fun]

lemma card_polySubmodule (m : ℕ) : Fintype.card (polySubmodule m) = 3 ^ m := by
  rw [Fintype.card_congr (ofCoeffsEquiv m).toEquiv.symm, Fintype.card_fun, Fintype.card_fin,
      ZMod.card]

def pairLin (L : P3) :
    polySubmodule L.natDegree →ₗ[ZMod 3] Module.Dual (ZMod 3) (polySubmodule L.natDegree) where
  toFun := fun Q =>
    { toFun := fun P => (((Q : P3) * (P : P3)) %ₘ L).coeff (L.natDegree - 1)
      map_add' := fun P₁ P₂ => by
        simp only [Submodule.coe_add, mul_add, Polynomial.add_modByMonic, Polynomial.coeff_add]
      map_smul' := fun c P => by
        change (((Q : P3) * (c • (P : P3))) %ₘ L).coeff (L.natDegree - 1) =
          c * (((Q : P3) * (P : P3)) %ₘ L).coeff (L.natDegree - 1)
        rw [mul_smul_comm, Polynomial.smul_modByMonic, Polynomial.smul_eq_C_mul,
            Polynomial.coeff_C_mul] }
  map_add' := fun Q₁ Q₂ => by
    ext P
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, add_mul,
      Polynomial.add_modByMonic, Polynomial.coeff_add, LinearMap.add_apply]
  map_smul' := fun c Q => by
    ext P
    change (((c • (Q : P3)) * (P : P3)) %ₘ L).coeff (L.natDegree - 1) =
      c * (((Q : P3) * (P : P3)) %ₘ L).coeff (L.natDegree - 1)
    rw [smul_mul_assoc, Polynomial.smul_modByMonic, Polynomial.smul_eq_C_mul,
        Polynomial.coeff_C_mul]

lemma pairLin_injective (L : P3) (hL : L.Monic) (hn : 1 ≤ L.natDegree) :
    Function.Injective (pairLin L) := by
  rw [injective_iff_map_eq_zero]
  intro Q hQ
  apply Subtype.ext
  by_contra hQ0
  have hQdeg : (Q : P3).natDegree < L.natDegree := by
    rcases degree_lt_iff_zero_or_natDegree_lt.mp Q.2 with h0 | hlt
    · exact absurd h0 hQ0
    · exact hlt
  set j := L.natDegree - 1 - (Q : P3).natDegree
  have hXj_mem : (Polynomial.X ^ j : P3) ∈ polySubmodule L.natDegree := by
    change (Polynomial.X ^ j : P3).degree < (L.natDegree : WithBot ℕ)
    rw [Polynomial.degree_X_pow]
    exact Nat.cast_lt.mpr (by omega)
  have h0 := congrArg (fun f => f ⟨Polynomial.X ^ j, hXj_mem⟩) hQ
  simp only [pairLin, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at h0
  have hmul_ne : (Q : P3) * Polynomial.X ^ j ≠ 0 := mul_ne_zero hQ0 (pow_ne_zero j Polynomial.X_ne_zero)
  have hmul_deg : ((Q : P3) * Polynomial.X ^ j).natDegree = L.natDegree - 1 := by
    rw [Polynomial.natDegree_mul hQ0 (pow_ne_zero j Polynomial.X_ne_zero), Polynomial.natDegree_X_pow]
    omega
  have hmod_eq : ((Q : P3) * Polynomial.X ^ j) %ₘ L = (Q : P3) * Polynomial.X ^ j := by
    rw [Polynomial.modByMonic_eq_self_iff hL]
    rw [Polynomial.degree_eq_natDegree hmul_ne, Polynomial.degree_eq_natDegree hL.ne_zero]
    exact Nat.cast_lt.mpr (by omega)
  rw [hmod_eq, ← hmul_deg] at h0
  have hlc : ((Q : P3) * Polynomial.X ^ j).leadingCoeff = 0 := h0
  rw [Polynomial.leadingCoeff_mul, (Polynomial.monic_X_pow j).leadingCoeff, mul_one] at hlc
  exact hQ0 (Polynomial.leadingCoeff_eq_zero.mp hlc)

lemma pairLin_surjective (L : P3) (hL : L.Monic) (hn : 1 ≤ L.natDegree) :
    Function.Surjective (pairLin L) := by
  have hinj := pairLin_injective L hL hn
  have hker : LinearMap.ker (pairLin L) = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hrank := LinearMap.finrank_range_add_finrank_ker (pairLin L)
  rw [hker, finrank_bot, add_zero] at hrank
  have hfin : Module.finrank (ZMod 3) (Module.Dual (ZMod 3) (polySubmodule L.natDegree)) =
      Module.finrank (ZMod 3) (polySubmodule L.natDegree) :=
    Subspace.dual_finrank_eq
  have htop : LinearMap.range (pairLin L) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hrank.trans hfin.symm)
  exact LinearMap.range_eq_top.mp htop

def smallMod {k : ℕ} (X' : Fin k → P3) (Δ : ℕ) : Finset P3 :=
  (polyLt (lcmTuple X').natDegree).filter (fun Q => ∀ s : Fin k, (Q %ₘ X' s).degree < (Δ : WithBot ℕ))

lemma mul_divByMonic_lcmTuple {k : ℕ} {X' : Fin k → P3} (hX'_mon : ∀ s, (X' s).Monic) (s : Fin k) :
    (lcmTuple X' /ₘ X' s) * X' s = lcmTuple X' := by
  have hdvd := dvd_lcmTuple (fun t => (hX'_mon t).ne_zero) s
  have hrem : lcmTuple X' %ₘ X' s = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd (hX'_mon s)).mpr hdvd
  have hdm := Polynomial.modByMonic_add_div (lcmTuple X') (X' s)
  rw [hrem, zero_add, mul_comm] at hdm
  exact hdm

lemma monic_divByMonic_lcmTuple {k : ℕ} {X' : Fin k → P3} (hX'_mon : ∀ s, (X' s).Monic) (s : Fin k) :
    (lcmTuple X' /ₘ X' s).Monic := by
  have hmul := mul_divByMonic_lcmTuple hX'_mon s
  have hL_mon := lcmTuple_monic X'
  rw [Polynomial.Monic]
  have hlc := congrArg Polynomial.leadingCoeff hmul
  rw [Polynomial.leadingCoeff_mul, (hX'_mon s).leadingCoeff, mul_one, hL_mon.leadingCoeff] at hlc
  exact hlc

lemma natDegree_divByMonic_lcmTuple {k : ℕ} {X' : Fin k → P3} (hX'_mon : ∀ s, (X' s).Monic) (s : Fin k) :
    (lcmTuple X' /ₘ X' s).natDegree + (X' s).natDegree = (lcmTuple X').natDegree := by
  have hmul := mul_divByMonic_lcmTuple hX'_mon s
  have hq_ne := (monic_divByMonic_lcmTuple hX'_mon s).ne_zero
  have hx_ne := (hX'_mon s).ne_zero
  rw [← Polynomial.natDegree_mul hq_ne hx_ne, hmul]

def phiMap {k : ℕ} (X' : Fin k → P3) (Δ : ℕ) (hX'_mon : ∀ s, (X' s).Monic) :
    (∀ s : Fin k, polySubmodule ((X' s).natDegree - Δ)) →ₗ[ZMod 3]
      polySubmodule (lcmTuple X').natDegree where
  toFun := fun a =>
    ⟨∑ s : Fin k, (a s : P3) * (lcmTuple X' /ₘ X' s), by
      change (∑ s : Fin k, (a s : P3) * (lcmTuple X' /ₘ X' s)).degree < ((lcmTuple X').natDegree : WithBot ℕ)
      apply lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro s _
      by_cases has : (a s : P3) = 0
      · rw [has, zero_mul, Polynomial.degree_zero]
        exact WithBot.bot_lt_coe _
      · have hq_ne := (monic_divByMonic_lcmTuple hX'_mon s).ne_zero
        have hmul_ne := mul_ne_zero has hq_ne
        have hadeg : (a s : P3).natDegree < (X' s).natDegree - Δ := by
          rcases degree_lt_iff_zero_or_natDegree_lt.mp (a s).2 with h0 | hlt
          · exact absurd h0 has
          · exact hlt
        have hqdeg := natDegree_divByMonic_lcmTuple hX'_mon s
        rw [Polynomial.degree_eq_natDegree hmul_ne, Polynomial.natDegree_mul has hq_ne]
        exact Nat.cast_lt.mpr (by omega)⟩
  map_add' := fun a b => by
    apply Subtype.ext
    simp only [Submodule.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' := fun c a => by
    apply Subtype.ext
    simp only [SetLike.val_smul, Pi.smul_apply, smul_mul_assoc, Finset.smul_sum, RingHom.id_apply]

lemma card_ker_phiMap_mul_pow_le {k : ℕ} (hk : 1 ≤ k) (X' : Fin k → P3) (Δ : ℕ)
    (hX'_mon : ∀ s, (X' s).Monic) (hX'_deg : ∀ s, Δ < (X' s).natDegree) :
    Fintype.card (LinearMap.ker (phiMap X' Δ hX'_mon)) * 3 ^ (lcmTuple X').natDegree ≤
      3 ^ (∑ s : Fin k, ((X' s).natDegree - Δ)) * (smallMod X' Δ).card := by
  set L := lcmTuple X'
  set n := L.natDegree
  have hL_mon : L.Monic := lcmTuple_monic X'
  have hn : 1 ≤ n := by
    have s0 : Fin k := ⟨0, hk⟩
    have hd : (L /ₘ X' s0).natDegree + (X' s0).natDegree = n :=
      natDegree_divByMonic_lcmTuple hX'_mon s0
    have hgt := hX'_deg s0
    omega
  set Φ := phiMap X' Δ hX'_mon
  set W := LinearMap.range Φ
  set B := pairLin L
  let res : Module.Dual (ZMod 3) (polySubmodule n) →ₗ[ZMod 3] Module.Dual (ZMod 3) W :=
    { toFun := fun f => f.comp W.subtype
      map_add' := fun f g => by ext x; rfl
      map_smul' := fun c f => by ext x; rfl }
  have hres_surj : Function.Surjective res := by
    obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
    let g : polySubmodule n →ₗ[ZMod 3] W := W.projectionOnto W' hW'
    intro f
    refine ⟨f.comp g, ?_⟩
    ext x
    change f (g (W.subtype x)) = f x
    have hgx : g (W.subtype x) = x := Submodule.projectionOnto_apply_left hW' x
    rw [hgx]
  set T := res.comp B
  have hT_surj : Function.Surjective T := hres_surj.comp (pairLin_surjective L hL_mon hn)
  have hTrange : LinearMap.range T = ⊤ := LinearMap.range_eq_top.mpr hT_surj
  set Wperp := LinearMap.ker T
  have hrank_Phi : Module.finrank (ZMod 3) W + Module.finrank (ZMod 3) (LinearMap.ker Φ) =
      Module.finrank (ZMod 3) (∀ s : Fin k, polySubmodule ((X' s).natDegree - Δ)) :=
    LinearMap.finrank_range_add_finrank_ker Φ
  have hrank_T : Module.finrank (ZMod 3) (LinearMap.range T) + Module.finrank (ZMod 3) Wperp =
      Module.finrank (ZMod 3) (polySubmodule n) :=
    LinearMap.finrank_range_add_finrank_ker T
  have hrank_Tr : Module.finrank (ZMod 3) (LinearMap.range T) = Module.finrank (ZMod 3) W := by
    rw [hTrange, finrank_top]
    exact Subspace.dual_finrank_eq (K := ZMod 3) (V := W)
  have hrank_eq :
      Module.finrank (ZMod 3) (LinearMap.ker Φ) + Module.finrank (ZMod 3) (polySubmodule n) =
        Module.finrank (ZMod 3) (∀ s : Fin k, polySubmodule ((X' s).natDegree - Δ)) +
          Module.finrank (ZMod 3) Wperp := by
    omega
  have hc1 : Fintype.card (LinearMap.ker Φ) = 3 ^ Module.finrank (ZMod 3) (LinearMap.ker Φ) := by
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 3) (V := LinearMap.ker Φ)
  have hc2 : Fintype.card (polySubmodule n) = 3 ^ Module.finrank (ZMod 3) (polySubmodule n) := by
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 3) (V := polySubmodule n)
  have hc3 : Fintype.card (∀ s : Fin k, polySubmodule ((X' s).natDegree - Δ)) =
      3 ^ Module.finrank (ZMod 3) (∀ s : Fin k, polySubmodule ((X' s).natDegree - Δ)) := by
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 3)
      (V := ∀ s : Fin k, polySubmodule ((X' s).natDegree - Δ))
  have hc4 : Fintype.card Wperp = 3 ^ Module.finrank (ZMod 3) Wperp := by
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 3) (V := Wperp)
  have hcard_eq :
      Fintype.card (LinearMap.ker Φ) * Fintype.card (polySubmodule n) =
        Fintype.card (∀ s : Fin k, polySubmodule ((X' s).natDegree - Δ)) * Fintype.card Wperp := by
    rw [hc1, hc2, hc3, hc4, ← pow_add, ← pow_add, hrank_eq]
  have hcard_dom :
      Fintype.card (∀ s : Fin k, polySubmodule ((X' s).natDegree - Δ)) =
        3 ^ (∑ s : Fin k, ((X' s).natDegree - Δ)) := by
    rw [Fintype.card_pi]
    simp only [card_polySubmodule, Finset.prod_pow_eq_pow_sum]
  rw [card_polySubmodule, hcard_dom] at hcard_eq
  rw [hcard_eq]
  apply Nat.mul_le_mul_left
  have hWperp_mem : ∀ Q : Wperp, ((Q : polySubmodule n) : P3) ∈ smallMod X' Δ := by
    intro Q
    rw [smallMod, Finset.mem_filter, mem_polyLt]
    refine ⟨Q.1.2, ?_⟩
    intro s
    set r := ((Q.1 : P3) %ₘ X' s)
    by_contra hnotlt
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, Polynomial.degree_zero] at hnotlt
      exact hnotlt (WithBot.bot_lt_coe Δ)
    have hr_ge : Δ ≤ r.natDegree := by
      have : ¬ r.natDegree < Δ := by
        intro hlt
        exact hnotlt (degree_lt_iff_zero_or_natDegree_lt.mpr (Or.inr hlt))
      omega
    have hr_lt : r.natDegree < (X' s).natDegree := by
      have hdeg := Polynomial.degree_modByMonic_lt (Q.1 : P3) (hX'_mon s)
      rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree (hX'_mon s).ne_zero] at hdeg
      exact Nat.cast_lt.mp hdeg
    set d_s := (X' s).natDegree
    set j := d_s - 1 - r.natDegree
    have hj_lt : j < d_s - Δ := by omega
    have hXj_mem : (Polynomial.X ^ j : P3) ∈ polySubmodule (d_s - Δ) := by
      change (Polynomial.X ^ j : P3).degree < ((d_s - Δ : ℕ) : WithBot ℕ)
      rw [Polynomial.degree_X_pow]
      exact Nat.cast_lt.mpr hj_lt
    let a : ∀ t : Fin k, polySubmodule ((X' t).natDegree - Δ) :=
      fun t => if h : t = s then h ▸ ⟨Polynomial.X ^ j, hXj_mem⟩ else 0
    have hPhi_a : ((Φ a : polySubmodule n) : P3) = Polynomial.X ^ j * (L /ₘ X' s) := by
      change ∑ t : Fin k, (a t : P3) * (L /ₘ X' t) = Polynomial.X ^ j * (L /ₘ X' s)
      rw [Finset.sum_eq_single s]
      · simp [a]
      · intro t _ hts
        simp [a, hts]
      · intro h
        exact absurd (Finset.mem_univ s) h
    have hTQ : T Q.1 = 0 := Q.2
    have hBQ : B Q.1 (Φ a) = 0 := LinearMap.congr_fun hTQ ⟨Φ a, ⟨a, rfl⟩⟩
    change (((Q.1 : P3) * ((Φ a : polySubmodule n) : P3)) %ₘ L).coeff (n - 1) = 0 at hBQ
    rw [hPhi_a] at hBQ
    set g_s := L /ₘ X' s
    have hgs_mon : g_s.Monic := monic_divByMonic_lcmTuple hX'_mon s
    have hgs_mul : g_s * X' s = L := mul_divByMonic_lcmTuple hX'_mon s
    have hQ_decomp : (Q.1 : P3) = r + (X' s) * ((Q.1 : P3) /ₘ X' s) :=
      (Polynomial.modByMonic_add_div (Q.1 : P3) (X' s)).symm
    have hprod_eq : (Q.1 : P3) * (Polynomial.X ^ j * g_s) =
        r * Polynomial.X ^ j * g_s + (((Q.1 : P3) /ₘ X' s) * Polynomial.X ^ j) * L := by
      calc
        (Q.1 : P3) * (Polynomial.X ^ j * g_s)
            = (r + X' s * ((Q.1 : P3) /ₘ X' s)) * (Polynomial.X ^ j * g_s) := by rw [← hQ_decomp]
        _ = r * Polynomial.X ^ j * g_s + (((Q.1 : P3) /ₘ X' s) * Polynomial.X ^ j) * (g_s * X' s) := by ring
        _ = r * Polynomial.X ^ j * g_s + (((Q.1 : P3) /ₘ X' s) * Polynomial.X ^ j) * L := by rw [hgs_mul]
    have hmod_zero : ((((Q.1 : P3) /ₘ X' s) * Polynomial.X ^ j) * L) %ₘ L = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd hL_mon).mpr (dvd_mul_left L _)
    have hmod_eq : ((Q.1 : P3) * (Polynomial.X ^ j * g_s)) %ₘ L = (r * Polynomial.X ^ j * g_s) %ₘ L := by
      rw [hprod_eq, Polynomial.add_modByMonic, hmod_zero, add_zero]
    have hterm_ne : r * Polynomial.X ^ j * g_s ≠ 0 :=
      mul_ne_zero (mul_ne_zero hr0 (pow_ne_zero j Polynomial.X_ne_zero)) hgs_mon.ne_zero
    have hgs_deg : g_s.natDegree + d_s = n := natDegree_divByMonic_lcmTuple hX'_mon s
    have hterm_deg : (r * Polynomial.X ^ j * g_s).natDegree = n - 1 := by
      rw [Polynomial.natDegree_mul (mul_ne_zero hr0 (pow_ne_zero j Polynomial.X_ne_zero)) hgs_mon.ne_zero,
          Polynomial.natDegree_mul hr0 (pow_ne_zero j Polynomial.X_ne_zero),
          Polynomial.natDegree_X_pow]
      omega
    have hmod_self : (r * Polynomial.X ^ j * g_s) %ₘ L = r * Polynomial.X ^ j * g_s := by
      rw [Polynomial.modByMonic_eq_self_iff hL_mon,
          Polynomial.degree_eq_natDegree hterm_ne, Polynomial.degree_eq_natDegree hL_mon.ne_zero]
      exact Nat.cast_lt.mpr (by omega)
    rw [hmod_eq, hmod_self, ← hterm_deg] at hBQ
    have hlc : (r * Polynomial.X ^ j * g_s).leadingCoeff = 0 := hBQ
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul,
        (Polynomial.monic_X_pow j).leadingCoeff, hgs_mon.leadingCoeff, mul_one, mul_one] at hlc
    exact hr0 (Polynomial.leadingCoeff_eq_zero.mp hlc)
  let emb : Wperp → smallMod X' Δ := fun Q => ⟨((Q : polySubmodule n) : P3), hWperp_mem Q⟩
  have hemb_inj : Function.Injective emb := by
    intro Q₁ Q₂ h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (Subtype.val : smallMod X' Δ → P3) h
  calc
    Fintype.card Wperp ≤ Fintype.card (smallMod X' Δ) := Fintype.card_le_of_injective emb hemb_inj
    _ = (smallMod X' Δ).card := Fintype.card_coe _


end

end Conjectures.TwinPrimes.F31p1BagshawAux
