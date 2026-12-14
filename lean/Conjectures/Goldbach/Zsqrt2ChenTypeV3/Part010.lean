import Conjectures.Goldbach.Zsqrt2ChenTypeV3.Part009
import Mathlib.Algebra.BigOperators.Ring.Nat

section
section















noncomputable section

open Filter Ideal Set Topology

open NumberField

namespace RootTwoDedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

theorem tendsto_sum_idealNormCount_div :
    Tendsto
      (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, (idealNormCount K k : ℝ)) / n)
      atTop (𝓝 (NumberField.dedekindZeta_residue K)) := by
  rw [NumberField.dedekindZeta_residue_def]
  refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp
    tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
  simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
  congr 1
  norm_cast
  simp only [idealNormCount]
  rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by
      simp [Ideal.absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc n.zero_le,
    ← Finset.card_preimage_eq_sum_card_image_eq
      (fun k _ ↦ Ring.HasFiniteQuotients.finite_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

theorem lSeriesSummable_idealNormCount {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (idealNormCount K n : ℂ)) s := by
  refine LSeriesSummable_of_sum_norm_bigO_and_nonneg ?_
    (fun n ↦ by positivity) zero_le_one hs
  exact Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow
    (by simpa using tendsto_sum_idealNormCount_div K)

theorem hasSum_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    HasSum (LSeries.term (fun n ↦ (idealNormCount K n : ℂ)) s)
      (NumberField.dedekindZeta K s) := by
  rw [dedekindZeta_eq_LSeries_idealNormCount]
  exact (lSeriesSummable_idealNormCount K hs).LSeriesHasSum

end RootTwoDedekindZetaZeroFree.Odlyzko

end

end

section
section















noncomputable section

open Ideal IsDedekindDomain

open NumberField

namespace RootTwoDedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

theorem summable_ideal_absNorm_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun I : Ideal (𝓞 K) ↦ (absNorm I : ℝ) ^ (-σ)) := by
  let e := Equiv.sigmaFiberEquiv (absNorm : Ideal (𝓞 K) → ℕ)
  rw [← e.summable_iff]
  apply (summable_sigma_of_nonneg (fun x ↦
    Real.rpow_nonneg (Nat.cast_nonneg (absNorm (e x))) _)).2
  constructor
  · intro n
    let : Fintype {I : Ideal (𝓞 K) // absNorm I = n} :=
      (Ring.HasFiniteQuotients.finite_absNorm_eq n).fintype
    exact Summable.of_finite
  · have hseries :=
      (lSeriesSummable_idealNormCount K (s := (σ : ℂ)) (by simpa using hσ)).norm
    convert hseries using 1
    ext n
    simp only [e, Equiv.sigmaFiberEquiv_apply, LSeries.norm_term_eq]
    split_ifs with hn
    · subst n
      have hzero :
          (fun y : {I : Ideal (𝓞 K) // absNorm I = 0} ↦
            (absNorm (y : Ideal (𝓞 K)) : ℝ) ^ (-σ)) = 0 := by
        funext y
        rw [y.2]
        simp [ne_of_gt (zero_lt_one.trans hσ)]
      rw [hzero]
      change (∑' _ : {I : Ideal (𝓞 K) // absNorm I = 0}, (0 : ℝ)) = 0
      simp
    · have hconst :
          (fun y : {I : Ideal (𝓞 K) // absNorm I = n} ↦
            (absNorm (y : Ideal (𝓞 K)) : ℝ) ^ (-σ)) =
            fun _ ↦ (n : ℝ) ^ (-σ) := by grind
      rw [hconst, tsum_const]
      simp only [idealNormCount, nsmul_eq_mul, norm_natCast]
      rw [Real.rpow_neg (Nat.cast_nonneg n)]
      simp [div_eq_mul_inv]

end RootTwoDedekindZetaZeroFree.Odlyzko

end

end

section
section















noncomputable section

section

open Complex Nat

open NumberField

namespace RootTwoDedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

noncomputable def dedekindZetaSummand (s : ℂ) (n : ℕ) : ℂ :=
  LSeries.term (fun m ↦ (idealNormCount K m : ℂ)) s n

@[simp] lemma dedekindZetaSummand_zero (s : ℂ) :
    dedekindZetaSummand K s 0 = 0 := by
  simp [dedekindZetaSummand]

end RootTwoDedekindZetaZeroFree.Odlyzko

end

section

open Ideal IsDedekindDomain

open NumberField

namespace RootTwoDedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

noncomputable def idealInverseNormPower (s : ℂ) (I : Ideal (𝓞 K)) : ℂ :=
  if I = 0 then 0 else ((absNorm I : ℂ) ^ (-s))

lemma idealInverseNormPower_zero (s : ℂ) :
    idealInverseNormPower K s 0 = 0 := by
  simp [idealInverseNormPower]

lemma idealInverseNormPower_of_ne_zero (s : ℂ) {I : Ideal (𝓞 K)}
    (hI : I ≠ 0) :
    idealInverseNormPower K s I = ((absNorm I : ℂ) ^ (-s)) := by
  unfold idealInverseNormPower
  simp_all

theorem summable_norm_idealInverseNormPower {s : ℂ} (hs : 1 < s.re) :
    Summable (fun I : Ideal (𝓞 K) ↦ ‖idealInverseNormPower K s I‖) := by
  apply (summable_ideal_absNorm_rpow K hs).congr
  intro I
  by_cases hI : I = 0
  · subst I
    simp [idealInverseNormPower, ne_of_gt (zero_lt_one.trans hs)]
  · rw [idealInverseNormPower_of_ne_zero K s hI,
      show ((absNorm I : ℂ) ^ (-s)) =
        inverseNormPower (absNorm I) s by rfl,
      norm_inverseNormPower]
    exact Nat.pos_of_ne_zero (by
      simpa [Ideal.absNorm_eq_zero_iff] using hI)

theorem summable_idealInverseNormPower {s : ℂ} (hs : 1 < s.re) :
    Summable (idealInverseNormPower K s) :=
  (summable_norm_idealInverseNormPower K hs).of_norm

lemma hasSum_idealInverseNormPower_fiber (s : ℂ) (n : ℕ) :
    HasSum
      (fun I : {I : Ideal (𝓞 K) // absNorm I = n} ↦
        idealInverseNormPower K s I)
      (dedekindZetaSummand K s n) := by
  let : Fintype {I : Ideal (𝓞 K) // absNorm I = n} :=
    (Ring.HasFiniteQuotients.finite_absNorm_eq n).fintype
  have hf := hasSum_fintype
    (fun I : {I : Ideal (𝓞 K) // absNorm I = n} ↦
      idealInverseNormPower K s I)
  convert hf using 1
  by_cases hn : n = 0
  · subst n
    rw [dedekindZetaSummand_zero]
    symm
    apply Finset.sum_eq_zero
    intro I _
    rw [show (I : Ideal (𝓞 K)) = 0 from
      Ideal.absNorm_eq_zero_iff.mp I.2,
      idealInverseNormPower_zero]
  · simp only [dedekindZetaSummand, LSeries.term_of_ne_zero hn,
      idealNormCount]
    have hconst :
        (fun I : {I : Ideal (𝓞 K) // absNorm I = n} ↦
          idealInverseNormPower K s I) =
        fun _ ↦ inverseNormPower n s := by
      funext I
      rw [idealInverseNormPower_of_ne_zero K s]
      · rw [I.2]
        rfl
      · grind
    rw [hconst, Finset.sum_const, nsmul_eq_mul, inverseNormPower,
      Complex.cpow_neg, div_eq_mul_inv]
    simp

private lemma summable_idealInverseNormPower_fiber (s : ℂ) (n : ℕ) :
    Summable
      (fun I : {I : Ideal (𝓞 K) // absNorm I = n} ↦
        idealInverseNormPower K s I) := by
  let : Fintype {I : Ideal (𝓞 K) // absNorm I = n} :=
    (Ring.HasFiniteQuotients.finite_absNorm_eq n).fintype
  exact Summable.of_finite

theorem hasSum_idealInverseNormPower {s : ℂ} (hs : 1 < s.re) :
    HasSum (idealInverseNormPower K s) (NumberField.dedekindZeta K s) := by
  let e := Equiv.sigmaFiberEquiv (absNorm : Ideal (𝓞 K) → ℕ)
  apply e.hasSum_iff.mp
  have hsum :
      Summable (fun x : Σ n, {I : Ideal (𝓞 K) // absNorm I = n} ↦
        idealInverseNormPower K s x.2) :=
    (summable_idealInverseNormPower K hs).comp_injective e.injective
  have heq :
      (∑' x : Σ n, {I : Ideal (𝓞 K) // absNorm I = n},
        idealInverseNormPower K s x.2) =
        NumberField.dedekindZeta K s := by
    calc
      _ = ∑' n, ∑' I : {I : Ideal (𝓞 K) // absNorm I = n},
          idealInverseNormPower K s I :=
        tsum_sigma_of_summable
          (fun x : Σ n, {I : Ideal (𝓞 K) // absNorm I = n} ↦
            idealInverseNormPower K s x.2)
          (summable_idealInverseNormPower_fiber K s)
          hsum
      _ = ∑' n, dedekindZetaSummand K s n := by
        apply tsum_congr
        intro n
        exact (hasSum_idealInverseNormPower_fiber K s n).tsum_eq
      _ = NumberField.dedekindZeta K s :=
        (hasSum_dedekindZeta K hs).tsum_eq
  exact heq ▸ hsum.hasSum

theorem hasSum_nonzeroIdeal_inverseNormPower {s : ℂ} (hs : 1 < s.re) :
    HasSum
      (fun I : NonzeroIdeal K ↦
        ((absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s)))
      (NumberField.dedekindZeta K s) := by
  have h := hasSum_idealInverseNormPower K hs
  let f := fun I : NonzeroIdeal K ↦
    ((absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s))
  have hext :
      idealInverseNormPower K s =
        Function.extend (Subtype.val : NonzeroIdeal K → Ideal (𝓞 K)) f 0 := by
    funext I
    by_cases hI : I = 0
    · subst I
      rw [idealInverseNormPower_zero]
      simp
    · rw [idealInverseNormPower_of_ne_zero K s hI]
      let J : NonzeroIdeal K := ⟨I, hI⟩
      simpa [f, J] using
        (Subtype.val_injective.extend_apply f 0 J).symm
  rw [hext] at h
  exact (hasSum_extend_zero Subtype.val_injective).1 h

end RootTwoDedekindZetaZeroFree.Odlyzko

end

end

end

section
section

namespace RootTwoDedekindZetaZeroFree.AbelianQuotient

open scoped NumberField

theorem weightedIdealSummability
    (K : Type*) [Field K] [NumberField K]
    (w : Ideal (𝓞 K) → ℂ)
    (_hmul : ∀ I J, w (I * J) = w I * w J)
    (_htop : w ⊤ = 1) (hbot : w ⊥ = 0)
    (hnorm : ∀ I, ‖w I‖ ≤ 1)
    (s : ℂ) (hs : 1 < s.re) :
    Summable (fun I : Ideal (𝓞 K) =>
      ‖w I * (Ideal.absNorm I : ℂ) ^ (-s)‖) := by

  have hle : ∀ I : Ideal (𝓞 K),
      ‖w I * (Ideal.absNorm I : ℂ) ^ (-s)‖ ≤
        ‖RootTwoDedekindZetaZeroFree.Odlyzko.idealInverseNormPower K s I‖ := by
    intro I
    by_cases hI : I = ⊥
    · subst hI
      simp [hbot, RootTwoDedekindZetaZeroFree.Odlyzko.idealInverseNormPower]
    · have hI0 : I ≠ 0 := hI
      rw [RootTwoDedekindZetaZeroFree.Odlyzko.idealInverseNormPower_of_ne_zero K s hI0, norm_mul]
      calc ‖w I‖ * ‖(Ideal.absNorm I : ℂ) ^ (-s)‖
          ≤ 1 * ‖(Ideal.absNorm I : ℂ) ^ (-s)‖ :=
            mul_le_mul_of_nonneg_right (hnorm I) (norm_nonneg _)
        _ = ‖(Ideal.absNorm I : ℂ) ^ (-s)‖ := one_mul _
  exact Summable.of_nonneg_of_le (fun I => norm_nonneg _) hle
    (RootTwoDedekindZetaZeroFree.Odlyzko.summable_norm_idealInverseNormPower K hs)

theorem weightedIdealSummandHom_exists
    (K : Type*) [Field K] [NumberField K]
    (w : Ideal (𝓞 K) → ℂ)
    (hmul : ∀ I J, w (I * J) = w I * w J)
    (htop : w ⊤ = 1) (hbot : w ⊥ = 0)
    (_hnorm : ∀ I, ‖w I‖ ≤ 1)
    (s : ℂ) (_hs : 1 < s.re) :
    ∃ g : Ideal (𝓞 K) →*₀ ℂ,
      ∀ I, g I = w I * (Ideal.absNorm I : ℂ) ^ (-s) := by

  let g : Ideal (𝓞 K) →*₀ ℂ :=
    { toFun := fun I => w I * (Ideal.absNorm I : ℂ) ^ (-s)
      map_zero' := by simp [hbot]
      map_one' := by simp [htop]
      map_mul' := by
        intro I J
        rw [hmul, map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
        ring }
  exact ⟨g, fun I => rfl⟩

end RootTwoDedekindZetaZeroFree.AbelianQuotient

end

section
section















noncomputable section

open NumberField

namespace RootTwoDedekindZetaZeroFree.Odlyzko

variable {α β E : Type*}

noncomputable def extendByZero [AddCommMonoid E] (e : α → β) (f : α → E) (b : β) : E :=
  Function.extend e f 0 b

lemma extendByZero_apply [AddCommMonoid E] (e : α → β) (he : Function.Injective e)
    (f : α → E) (a : α) :
    extendByZero e f (e a) = f a := by
  exact he.extend_apply f 0 a

lemma extendByZero_eq_zero_of_not_mem_range [AddCommMonoid E] (e : α → β) (f : α → E)
    {b : β} (hb : b ∉ Set.range e) :
    extendByZero e f b = 0 := by
  exact Function.extend_apply' (f := e) f 0 b hb

theorem hasSum_extendByZero [AddCommMonoid E] [TopologicalSpace E]
    (e : α → β) (he : Function.Injective e)
    {f : α → E} {a : E} (hf : HasSum f a) :
    HasSum (extendByZero e f) a := by
  unfold extendByZero
  simp_all

theorem summable_extendByZero [AddCommMonoid E] [TopologicalSpace E]
    (e : α → β) (he : Function.Injective e)
    {f : α → E} (hf : Summable f) :
    Summable (extendByZero e f) := by
  unfold extendByZero
  simp_all

end RootTwoDedekindZetaZeroFree.Odlyzko

section

open Complex Ideal IsDedekindDomain

open NumberField

namespace RootTwoDedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

theorem absNorm_idealOfPrimeFactors
    (m : Multiset (HeightOneSpectrum (𝓞 K))) :
    absNorm (idealOfPrimeFactors K m : Ideal (𝓞 K)) =
      (m.map (primeIdealNorm K)).prod := by
  rw [idealOfPrimeFactors_coe, map_multiset_prod]
  rw [Multiset.map_map]
  rfl

theorem inverseNormPower_idealOfPrimeFactors
    (m : Multiset (HeightOneSpectrum (𝓞 K))) (s : ℂ) :
    ((absNorm (idealOfPrimeFactors K m : Ideal (𝓞 K)) : ℂ) ^ (-s)) =
      (m.map (fun P ↦ inverseNormPower (primeIdealNorm K P) s)).prod := by
  rw [absNorm_idealOfPrimeFactors]
  induction m using Multiset.induction_on with
  | empty => simp
  | cons P m ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      rw [Nat.cast_mul]
      rw [show
        ((primeIdealNorm K P : ℂ) *
            ((m.map (primeIdealNorm K)).prod : ℂ)) ^ (-s) =
          (primeIdealNorm K P : ℂ) ^ (-s) *
            ((m.map (primeIdealNorm K)).prod : ℂ) ^ (-s) by
        simpa only [ofReal_natCast] using mul_cpow_ofReal_nonneg
          (Nat.cast_nonneg (primeIdealNorm K P))
          (Nat.cast_nonneg (m.map (primeIdealNorm K)).prod) (-s)]
      rw [ih]
      rfl

theorem inverseNormPower_nonzeroIdealEquivPrimeFactors
    (I : NonzeroIdeal K) (s : ℂ) :
    ((absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s)) =
      ((nonzeroIdealEquivPrimeFactors K I).map
        (fun P ↦ inverseNormPower (primeIdealNorm K P) s)).prod := by
  rw [← inverseNormPower_idealOfPrimeFactors]
  congr 2
  exact congr_arg absNorm
    (congr_arg Subtype.val
      ((nonzeroIdealEquivPrimeFactors K).left_inv I).symm)

end RootTwoDedekindZetaZeroFree.Odlyzko

end

open NumberField

namespace RootTwoDedekindZetaZeroFree.Odlyzko

variable {M : Type*} [CommMonoidWithZero M]

noncomputable def primeValueHom (a : ℕ → M) : ℕ →*₀ M where
  toFun n :=
    if n = 0 then 0 else
      n.factorization.prod fun p e ↦ a p ^ e
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    simp only [hm, hn, mul_ne_zero hm hn, ↓reduceIte]
    rw [Nat.factorization_mul hm hn]
    exact Finsupp.prod_add_index'
      (f := m.factorization) (g := n.factorization)
      (h := fun p e ↦ a p ^ e)
      (fun p ↦ pow_zero (a p))
      (fun p e₁ e₂ ↦ pow_add (a p) e₁ e₂)

@[simp] theorem primeValueHom_one (a : ℕ → M) :
    primeValueHom a 1 = 1 :=
  map_one _

@[simp] theorem primeValueHom_apply_of_prime (a : ℕ → M) {p : ℕ}
    (hp : p.Prime) :
    primeValueHom a p = a p := by
  rw [primeValueHom]
  simp [hp.ne_zero, hp.factorization]

@[simp] theorem primeValueHom_apply_prime_subtype (a : ℕ → M)
    (p : Nat.Primes) :
    primeValueHom a p = a p :=
  primeValueHom_apply_of_prime a p.prop

theorem primeValueHom_multiset_prod_of_prime (a : ℕ → M)
    {m : Multiset ℕ} (hm : ∀ p ∈ m, p.Prime) :
    primeValueHom a m.prod = (m.map a).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p m ih =>
      simp_all

end RootTwoDedekindZetaZeroFree.Odlyzko

section

open Ideal IsDedekindDomain

open NumberField

namespace RootTwoDedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

noncomputable instance countableIdealRingOfIntegers :
    Countable (Ideal (𝓞 K)) := by
  let (n : ℕ) : Fintype {I : Ideal (𝓞 K) // absNorm I = n} :=
    (Ring.HasFiniteQuotients.finite_absNorm_eq n).fintype
  exact Countable.of_equiv
    ((n : ℕ) × {I : Ideal (𝓞 K) // absNorm I = n})
    (Equiv.sigmaFiberEquiv (absNorm : Ideal (𝓞 K) → ℕ))

noncomputable instance countableHeightOneSpectrum :
    Countable (HeightOneSpectrum (𝓞 K)) :=
  HeightOneSpectrum.asIdeal_injective.countable

noncomputable instance encodableHeightOneSpectrum :
    Encodable (HeightOneSpectrum (𝓞 K)) :=
  Encodable.ofCountable _

noncomputable def primeIdealCode (P : HeightOneSpectrum (𝓞 K)) : ℕ :=
  Nat.nth Nat.Prime (Encodable.encode P)

lemma prime_primeIdealCode (P : HeightOneSpectrum (𝓞 K)) :
    Nat.Prime (primeIdealCode K P) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

lemma primeIdealCode_injective :
    Function.Injective (primeIdealCode K) :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective.comp
    Encodable.encode_injective

noncomputable def primeIdealCodeEmbedding :
    HeightOneSpectrum (𝓞 K) ↪ Nat.Primes where
  toFun P := ⟨primeIdealCode K P, prime_primeIdealCode K P⟩
  inj' := fun _ _ h ↦ primeIdealCode_injective K (Subtype.ext_iff.mp h)

end RootTwoDedekindZetaZeroFree.Odlyzko

end

section

open Ideal IsDedekindDomain UniqueFactorizationMonoid

open NumberField

namespace RootTwoDedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

noncomputable def idealPrimeCode (I : NonzeroIdeal K) : ℕ :=
  ((idealPrimeFactors K I).map (primeIdealCode K)).prod

lemma prime_mem_idealPrimeCode_factors (I : NonzeroIdeal K) :
    ∀ p ∈ (idealPrimeFactors K I).map (primeIdealCode K), p.Prime := by
  intro p hp
  obtain ⟨P, -, rfl⟩ := Multiset.mem_map.mp hp
  exact prime_primeIdealCode K P

lemma normalizedFactors_idealPrimeCode (I : NonzeroIdeal K) :
    normalizedFactors (idealPrimeCode K I) =
      (idealPrimeFactors K I).map (primeIdealCode K) := by
  apply normalizedFactors_prod_of_prime
  intro p hp
  exact Nat.prime_iff.mp (prime_mem_idealPrimeCode_factors K I p hp)

lemma idealPrimeCode_injective :
    Function.Injective (idealPrimeCode K) := by
  intro I J h
  apply (nonzeroIdealEquivPrimeFactors K).injective
  change idealPrimeFactors K I = idealPrimeFactors K J
  apply Multiset.map_injective (primeIdealCode_injective K)
  rw [← normalizedFactors_idealPrimeCode K I,
    ← normalizedFactors_idealPrimeCode K J, h]

end RootTwoDedekindZetaZeroFree.Odlyzko

end

section

open Ideal IsDedekindDomain

open NumberField

namespace RootTwoDedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

noncomputable def primeIdealAtCode (p : ℕ) :
    Option (HeightOneSpectrum (𝓞 K)) := by
  classical
  exact if h : ∃ P, primeIdealCode K P = p then some (Classical.choose h) else none

lemma primeIdealAtCode_eq_some_iff {p : ℕ} {P : HeightOneSpectrum (𝓞 K)} :
    primeIdealAtCode K p = some P ↔ primeIdealCode K P = p := by
  classical
  constructor
  · intro h
    unfold primeIdealAtCode at h
    split at h
    · grind
    · simp at h
  · intro h
    unfold primeIdealAtCode
    rw [dite_eq_left ⟨P, h⟩]
    congr
    exact primeIdealCode_injective K
      ((Classical.choose_spec (show ∃ Q, primeIdealCode K Q = p from ⟨P, h⟩)).trans h.symm)

@[simp] lemma primeIdealAtCode_primeIdealCode
    (P : HeightOneSpectrum (𝓞 K)) :
    primeIdealAtCode K (primeIdealCode K P) = some P :=
  primeIdealAtCode_eq_some_iff K |>.2 rfl

noncomputable def encodedPrimeIdealWeight (s : ℂ) (p : ℕ) : ℂ :=
  (primeIdealAtCode K p).elim 0 fun P ↦
    inverseNormPower (primeIdealNorm K P) s

@[simp] lemma encodedPrimeIdealWeight_primeIdealCode
    (s : ℂ) (P : HeightOneSpectrum (𝓞 K)) :
    encodedPrimeIdealWeight K s (primeIdealCode K P) =
      inverseNormPower (primeIdealNorm K P) s := by
  simp [encodedPrimeIdealWeight]

private lemma inverseNormPower_primeIdeal_ne_zero
    (s : ℂ) (P : HeightOneSpectrum (𝓞 K)) :
    inverseNormPower (primeIdealNorm K P) s ≠ 0 := by
  rw [inverseNormPower, Complex.cpow_ne_zero_iff]
  left
  exact_mod_cast (Nat.zero_lt_of_lt (one_lt_primeIdealNorm K P)).ne'

lemma encodedPrimeIdealWeight_ne_zero_iff (s : ℂ) (p : ℕ) :
    encodedPrimeIdealWeight K s p ≠ 0 ↔
      ∃ P, primeIdealCode K P = p := by
  constructor
  · intro hw
    cases h : primeIdealAtCode K p with
    | none => simp [encodedPrimeIdealWeight, h] at hw
    | some P => exact ⟨P, (primeIdealAtCode_eq_some_iff K).1 h⟩
  · rintro ⟨P, hP⟩
    rw [encodedPrimeIdealWeight,
      (primeIdealAtCode_eq_some_iff K).2 hP]
    exact inverseNormPower_primeIdeal_ne_zero K s P

noncomputable def encodedIdealSummand (s : ℂ) : ℕ →*₀ ℂ :=
  primeValueHom (encodedPrimeIdealWeight K s)

lemma encodedIdealSummand_idealPrimeCode
    (s : ℂ) (I : NonzeroIdeal K) :
    encodedIdealSummand K s (idealPrimeCode K I) =
      ((absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s)) := by
  rw [encodedIdealSummand, idealPrimeCode,
    primeValueHom_multiset_prod_of_prime
      (encodedPrimeIdealWeight K s)
      (prime_mem_idealPrimeCode_factors K I)]
  rw [inverseNormPower_nonzeroIdealEquivPrimeFactors]
  change
    (((idealPrimeFactors K I).map (primeIdealCode K)).map
      (encodedPrimeIdealWeight K s)).prod =
      ((idealPrimeFactors K I).map
        (fun P ↦ inverseNormPower (primeIdealNorm K P) s)).prod
  simp

lemma exists_idealPrimeCode_eq_of_primeFactors {n : ℕ} (hn : n ≠ 0)
    (hcodes : ∀ p ∈ (n.primeFactorsList : Multiset ℕ),
      ∃ P, primeIdealCode K P = p) :
    ∃ I : NonzeroIdeal K, idealPrimeCode K I = n := by
  classical
  let m : Multiset (HeightOneSpectrum (𝓞 K)) :=
    Multiset.pmap
      (fun p hp ↦ Classical.choose (hcodes p hp))
      (n.primeFactorsList : Multiset ℕ)
      (fun p hp ↦ hp)
  have hmap :
      m.map (primeIdealCode K) = (n.primeFactorsList : Multiset ℕ) := by

    change (Multiset.pmap (fun p hp ↦ Classical.choose (hcodes p hp))
        (n.primeFactorsList : Multiset ℕ) (fun p hp ↦ hp)).map (primeIdealCode K) =
      (n.primeFactorsList : Multiset ℕ)
    rw [Multiset.map_pmap]
    calc
      Multiset.pmap
          (fun p hp ↦ primeIdealCode K (Classical.choose (hcodes p hp)))
          (n.primeFactorsList : Multiset ℕ) (fun p hp ↦ hp) =
          Multiset.pmap (fun p (_ : p ∈ (n.primeFactorsList : Multiset ℕ)) ↦ p)
            (n.primeFactorsList : Multiset ℕ) (fun p hp ↦ hp) := by grind
      _ = Multiset.map id (n.primeFactorsList : Multiset ℕ) :=
        Multiset.pmap_eq_map _ _ _ _
      _ = (n.primeFactorsList : Multiset ℕ) := Multiset.map_id _
  refine ⟨idealOfPrimeFactors K m, ?_⟩
  rw [idealPrimeCode, idealPrimeFactors_idealOfPrimeFactors, hmap,
    Multiset.prod_coe, Nat.prod_primeFactorsList hn]

lemma exists_idealPrimeCode_eq_of_encodedIdealSummand_ne_zero
    (s : ℂ) {n : ℕ} (hn : encodedIdealSummand K s n ≠ 0) :
    ∃ I : NonzeroIdeal K, idealPrimeCode K I = n := by
  have hn0 : n ≠ 0 := by grind
  apply exists_idealPrimeCode_eq_of_primeFactors K hn0
  intro p hp
  apply (encodedPrimeIdealWeight_ne_zero_iff K s p).1
  have hpsupp : p ∈ n.factorization.support := by simp_all
  have hprod : n.factorization.prod
      (fun q e ↦ encodedPrimeIdealWeight K s q ^ e) ≠ 0 := by
    simpa [encodedIdealSummand, primeValueHom, hn0] using hn
  have := (Finsupp.prod_ne_zero_iff.mp hprod p hpsupp)
  exact (pow_ne_zero_iff (Finsupp.mem_support_iff.mp hpsupp)).mp this

theorem encodedIdealSummand_ne_zero_iff (s : ℂ) (n : ℕ) :
    encodedIdealSummand K s n ≠ 0 ↔
      ∃ I : NonzeroIdeal K, idealPrimeCode K I = n := by
  constructor
  · exact exists_idealPrimeCode_eq_of_encodedIdealSummand_ne_zero K s
  · rintro ⟨I, rfl⟩
    rw [encodedIdealSummand_idealPrimeCode]
    apply Complex.cpow_ne_zero_iff.mpr
    left
    exact_mod_cast (show absNorm (I : Ideal (𝓞 K)) ≠ 0 by
      simpa [Ideal.absNorm_eq_zero_iff] using I.2)

end RootTwoDedekindZetaZeroFree.Odlyzko

end

section

open Ideal IsDedekindDomain

open NumberField

namespace RootTwoDedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

theorem summable_nonzeroIdeal_norm_inverseNormPower {s : ℂ} (hs : 1 < s.re) :
    Summable (fun I : NonzeroIdeal K ↦
      ‖((absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s))‖) := by
  have hreal :
      Summable (fun I : NonzeroIdeal K ↦
        (absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s.re)) := by
    change Summable
      ((fun I : Ideal (𝓞 K) ↦ (absNorm I : ℝ) ^ (-s.re)) ∘
        Subtype.val)
    exact (summable_ideal_absNorm_rpow K hs).comp_injective
      Subtype.val_injective
  apply hreal.congr
  intro I
  rw [show ((absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s)) =
      inverseNormPower (absNorm (I : Ideal (𝓞 K))) s by rfl,
    norm_inverseNormPower]
  exact Nat.pos_of_ne_zero (by
    simpa [Ideal.absNorm_eq_zero_iff] using I.2)

lemma norm_encodedIdealSummand_eq_extendByZero (s : ℂ) :
    (fun n ↦ ‖encodedIdealSummand K s n‖) =
      extendByZero (idealPrimeCode K)
        (fun I : NonzeroIdeal K ↦
          ‖((absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s))‖) := by
  funext n
  by_cases hn : encodedIdealSummand K s n = 0
  · rw [hn, norm_zero]
    symm
    apply extendByZero_eq_zero_of_not_mem_range
      (idealPrimeCode K) _
    intro hrange
    obtain ⟨I, hI⟩ := hrange
    apply (encodedIdealSummand_ne_zero_iff K s n).2 ⟨I, hI⟩
    simp_all
  · obtain ⟨I, hI⟩ :=
      (encodedIdealSummand_ne_zero_iff K s n).1 hn
    subst n
    rw [extendByZero_apply (idealPrimeCode K)
      (idealPrimeCode_injective K),
      encodedIdealSummand_idealPrimeCode]

theorem summable_norm_encodedIdealSummand {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n ↦ ‖encodedIdealSummand K s n‖) := by
  rw [norm_encodedIdealSummand_eq_extendByZero]
  exact summable_extendByZero
    (idealPrimeCode K) (idealPrimeCode_injective K)
    (summable_nonzeroIdeal_norm_inverseNormPower K hs)

end RootTwoDedekindZetaZeroFree.Odlyzko

end

section

open Ideal IsDedekindDomain

open NumberField

namespace RootTwoDedekindZetaZeroFree.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

lemma encodedIdealSummand_eq_extendByZero (s : ℂ) :
    (encodedIdealSummand K s : ℕ → ℂ) =
      extendByZero (idealPrimeCode K)
        (fun I : NonzeroIdeal K ↦
          ((absNorm (I : Ideal (𝓞 K)) : ℂ) ^ (-s))) := by
  funext n
  by_cases hn : encodedIdealSummand K s n = 0
  · rw [hn]
    symm
    apply extendByZero_eq_zero_of_not_mem_range
      (idealPrimeCode K) _
    intro hrange
    obtain ⟨I, hI⟩ := hrange
    exact ((encodedIdealSummand_ne_zero_iff K s n).2 ⟨I, hI⟩) hn
  · obtain ⟨I, hI⟩ :=
      (encodedIdealSummand_ne_zero_iff K s n).1 hn
    subst n
    rw [extendByZero_apply (idealPrimeCode K)
      (idealPrimeCode_injective K),
      encodedIdealSummand_idealPrimeCode]

theorem hasSum_encodedIdealSummand {s : ℂ} (hs : 1 < s.re) :
    HasSum (encodedIdealSummand K s) (NumberField.dedekindZeta K s) := by
  rw [encodedIdealSummand_eq_extendByZero]
  exact hasSum_extendByZero
    (idealPrimeCode K) (idealPrimeCode_injective K)
    (hasSum_nonzeroIdeal_inverseNormPower K hs)

noncomputable def encodedIdealFactor (s : ℂ) (p : Nat.Primes) : ℂ :=
  (1 - encodedIdealSummand K s p)⁻¹

lemma encodedIdealFactor_primeIdealCode (s : ℂ)
    (P : HeightOneSpectrum (𝓞 K)) :
    encodedIdealFactor K s (primeIdealCodeEmbedding K P) =
      primeIdealFactor K P s := by
  rw [encodedIdealFactor, encodedIdealSummand,
    show ((primeIdealCodeEmbedding K P : Nat.Primes) : ℕ) =
      primeIdealCode K P by rfl]
  rw [primeValueHom_apply_of_prime _
      (prime_primeIdealCode K P),
    encodedPrimeIdealWeight_primeIdealCode]
  rfl

lemma encodedIdealFactor_eq_one_of_not_mem_range (s : ℂ)
    (p : Nat.Primes)
    (hp : p ∉ Set.range (primeIdealCodeEmbedding K)) :
    encodedIdealFactor K s p = 1 := by
  have hnone : primeIdealAtCode K p = none := by
    cases h : primeIdealAtCode K p with
    | none => simp
    | some P =>
        exfalso
        apply hp
        refine ⟨P, Subtype.ext ?_⟩
        exact (primeIdealAtCode_eq_some_iff K).1 h
  rw [encodedIdealFactor, encodedIdealSummand,
    primeValueHom_apply_prime_subtype, encodedPrimeIdealWeight, hnone]
  simp

theorem dedekindZeta_primeIdeal_eulerProduct_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd
      (fun P : HeightOneSpectrum (𝓞 K) ↦ primeIdealFactor K P s)
      (NumberField.dedekindZeta K s) := by
  have hEuler :
      HasProd (encodedIdealFactor K s)
        (∑' n, encodedIdealSummand K s n) := by
    exact EulerProduct.eulerProduct_completely_multiplicative_hasProd
      (summable_norm_encodedIdealSummand K hs)
  rw [(hasSum_encodedIdealSummand K hs).tsum_eq] at hEuler
  have hcodes :
      HasProd
        (encodedIdealFactor K s ∘ primeIdealCodeEmbedding K)
        (NumberField.dedekindZeta K s) :=
    ((primeIdealCodeEmbedding K).injective.hasProd_iff
      (encodedIdealFactor_eq_one_of_not_mem_range K s)).2 hEuler
  exact hcodes.congr_fun fun P ↦
    (encodedIdealFactor_primeIdealCode K s P).symm

end RootTwoDedekindZetaZeroFree.Odlyzko

end

end

end
