import Conjectures.Goldbach.Ogp14SixEnergy.Part1Base

open OAI.NumberTheory.Transcendence Arith
open Artin Artin.Actions ArtinLines IdealCount FiniteLevel Filter
open scoped Classical
noncomputable section
namespace SixFields


-- Local exponents of the different and their contribution to the absolute discriminant.
-- Passing to the inertia field first makes the trace estimate depend only on e.
section
open NumberField Module UniqueFactorizationMonoid
open scoped Pointwise

namespace LocalDifferent

variable {K : Type} [Field K] [NumberField K]

lemma int_limit (v : FinPlace K) {n : ℕ} (hn : 0 < n) (he : v.e = 1) :
    (n : 𝓞 K) ∉ v.asIdeal ^ (n.factorization v.resPrime.val + 1) := by
  let p := v.resPrime.val
  let k := n.factorization p
  have hu : v.abv ((n / p ^ k : ℕ) : K) = 1 := by
    simpa using (v.abv_eq_one_iff ((n / p ^ k : ℕ) : 𝓞 K)).mpr
      (fun h => Nat.not_dvd_ordCompl v.resPrime.property hn.ne' ((v.natCast_mem _).mp h))
  have hs := v.step_pow_e
  rw [he, pow_one] at hs
  have hx : v.abv (n : K) = (v.step ^ k)⁻¹ := by
    calc
      _ = v.abv ((p : K) ^ k * ((n / p ^ k : ℕ) : K)) := by
        rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.ordProj_mul_ordCompl_eq_self]
      _ = _ := by rw [map_mul, hu, mul_one, map_pow, v.abv_resPrime, inv_pow, hs]
  rw [v.mem_pow_iff, zpow_neg, zpow_natCast, RingOfIntegers.coe_eq_algebraMap,
    map_natCast, hx]
  apply not_le.mpr
  simpa only [one_div] using one_div_lt_one_div_of_lt (pow_pos v.step_pos k)
    (pow_lt_pow_right₀ v.one_lt_step (Nat.lt_succ_self k))

variable [IsGalois ℚ K]

abbrev inertiaSub (v : FinPlace K) := v.asIdeal.inertia Gal(K/ℚ)

abbrev inertiaBase (v : FinPlace K) : IntermediateField ℚ K :=
  FixedPoints.intermediateField (inertiaSub v)

lemma card_inertia (v : FinPlace K) : Nat.card (inertiaSub v) = v.e := by
  rw [inertiaSub, Ideal.card_inertia_eq_ramificationIdxIn (v.asIdeal.under ℤ) v.asIdeal,
    Ideal.ramificationIdxIn_eq_ramificationIdx _ v.asIdeal Gal(K/ℚ)]
  rfl

lemma inertia_data (v : FinPlace K) :
    ∃ w : FinPlace (inertiaBase v), w.resPrime = v.resPrime ∧ w.e = 1 ∧
      w.asIdeal = v.asIdeal.under (𝓞 (inertiaBase v)) ∧
      w.asIdeal.map (algebraMap (𝓞 (inertiaBase v)) (𝓞 K)) = v.asIdeal ^ v.e := by
  let T := inertiaBase v
  let G := inertiaSub v
  let : IsGaloisGroup G T K := IsGaloisGroup.subgroup Gal(K/ℚ) ℚ K G
  let : IsGaloisGroup G (𝓞 T) (𝓞 K) := IsGaloisGroup.of_isFractionRing G _ _ T K
  let w : FinPlace T := v.comap (algebraMap T K)
  have hw : w.asIdeal = v.asIdeal.under (𝓞 T) := rfl
  have : v.asIdeal.LiesOver w.asIdeal := (Ideal.liesOver_iff ..).mpr hw
  have htop : v.asIdeal.inertia G = ⊤ :=
    top_unique fun s _ => Ideal.coe_mem_inertia.mp s.property
  have ht := Ideal.card_inertia_eq_ramificationIdxIn (G := G) w.asIdeal v.asIdeal
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx _ v.asIdeal G, htop, Subgroup.card_top, card_inertia] at ht
  have he : w.e = 1 := by
    have h := Ideal.ramificationIdx_tower (R := ℤ) w.asIdeal v.asIdeal
    rw [← ht] at h
    exact Nat.eq_of_mul_eq_mul_right v.e_pos (h.symm.trans (one_mul _).symm)
  refine ⟨w, FinPlace.resPrime_comap _ _, he, hw, ?_⟩
  have hn : w.asIdeal.map (algebraMap (𝓞 T) (𝓞 K)) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot w.ne_bot
  obtain ⟨Q, hQ, hmap⟩ := Ideal.eq_prime_pow_mul_coprime hn v.asIdeal
  rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count w.asIdeal
    v.asIdeal hn, ← ht] at hmap
  suffices Q = ⊤ by rw [this, Ideal.mul_top] at hmap; exact hmap
  by_contra h
  obtain ⟨M,hm,hM⟩ := Ideal.exists_le_maximal Q h
  have hm' : M.LiesOver w.asIdeal := by
    rw [Ideal.liesOver_iff]
    apply w.isMaximal.eq_of_le (Ideal.comap_isPrime (algebraMap (𝓞 T) (𝓞 K)) M).ne_top
    apply Ideal.map_le_iff_le_comap.mp
    rw [hmap]
    exact Ideal.mul_le_right.trans hM
  obtain ⟨s,hs⟩ := Ideal.exists_smul_eq_of_isGaloisGroup w.asIdeal v.asIdeal M G
  have hs' : (s.val : Gal(K/ℚ)) • v.asIdeal = v.asIdeal :=
    Ideal.inertia_le_stabilizer _ s.property
  have hm'' : v.asIdeal = M := hs'.symm.trans hs
  rw [sup_eq_left.mpr (hM.trans_eq hm''.symm)] at hQ
  exact v.isPrime.ne_top hQ

lemma remove_base (v : FinPlace K) (n : ℕ)
    (h : v.asIdeal ^ n ∣ differentIdeal ℤ (𝓞 K)) :
    v.asIdeal ^ n ∣ differentIdeal (𝓞 (inertiaBase v)) (𝓞 K) := by
  obtain ⟨w, _, he, hw, _⟩ := inertia_data v
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 (inertiaBase v))] at h
  apply (Ideal.prime_of_isPrime v.ne_bot v.isPrime).pow_dvd_of_dvd_mul_right n _ h
  rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap, ← Ideal.under_def, ← hw,
    ← Ideal.dvd_iff_le, not_dvd_differentIdeal_iff, ← Ideal.ramificationIdx_eq_one_iff]
  exact he

lemma different_limit (v : FinPlace K) :
    ¬ v.asIdeal ^ (v.e * (v.e.factorization v.resPrime.val + 1)) ∣
        differentIdeal ℤ (𝓞 K) := by
  let T := inertiaBase v
  have : IsGaloisGroup (inertiaSub v) T K :=
    IsGaloisGroup.subgroup Gal(K/ℚ) ℚ K (inertiaSub v)
  obtain ⟨w, hp, he, _, hmap⟩ := inertia_data v
  have ht : Algebra.intTrace (𝓞 T) (𝓞 K) 1 = (v.e : 𝓞 T) := by
    apply IsFractionRing.injective (𝓞 T) T
    rw [Algebra.algebraMap_intTrace (L := K), map_one, map_natCast,
      ← map_one (algebraMap T K), Algebra.trace_algebraMap, nsmul_one,
      ← IsGaloisGroup.card_eq_finrank (inertiaSub v), card_inertia]
  let k := v.e.factorization v.resPrime.val + 1
  have hm : v.asIdeal ^ (v.e * k) * 1 =
      (w.asIdeal ^ k).map (algebraMap (𝓞 T) (𝓞 K)) := by
    rw [mul_one, pow_mul, Ideal.map_pow, hmap]
  intro hd
  refine not_dvd_differentIdeal_of_intTrace_notMem (𝓞 T) _ _ hm 1
    (by simp) ?_ (remove_base v _ hd)
  rw [ht]
  simpa only [hp] using int_limit w v.e_pos he

def exponent (v : FinPlace K) :=
  Multiset.count v.asIdeal (normalizedFactors (differentIdeal ℤ (𝓞 K)))

lemma exponent_lt (v : FinPlace K) :
    exponent v < v.e * (v.e.factorization v.resPrime.val + 1) := by
  apply lt_of_not_ge
  intro h
  obtain ⟨Q, _, hQ⟩ := Ideal.eq_prime_pow_mul_coprime
    (show differentIdeal ℤ (𝓞 K) ≠ ⊥ from differentIdeal_ne_bot) v.asIdeal
  exact different_limit v ((pow_dvd_pow _ h).trans ⟨Q, hQ⟩)

omit [IsGalois ℚ K] in
lemma cast_count (v : FinPlace K) {m n : ℕ} (hn : 0 < n) (hd : v.resPrime.val ^ m ∣ n) :
    v.e * m ≤ Multiset.count v.asIdeal (normalizedFactors (Ideal.span {(n : 𝓞 K)})) := by
  let p := v.asIdeal.under ℤ
  have hp : p ≠ ⊥ := by
    rw [show p = _ from v.under_int]
    simpa using v.resPrime.property.ne_zero
  have hm : p.map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hp
  have hN : Ideal.span {(n : 𝓞 K)} ≠ ⊥ := by simpa using hn.ne'
  have hd' : (p.map (algebraMap ℤ (𝓞 K))) ^ m ∣ Ideal.span {(n : 𝓞 K)} := by
    rw [show p = _ from v.under_int, Ideal.map_span, Set.image_singleton, map_natCast,
      Ideal.span_singleton_pow, Ideal.dvd_iff_le, Ideal.span_singleton_le_span_singleton,
      ← Nat.cast_pow]
    exact Nat.cast_dvd_cast hd
  have h := Multiset.le_iff_count.mp
    ((dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero m hm) hN).mp hd') v.asIdeal
  rw [normalizedFactors_pow, Multiset.count_nsmul,
    ← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count p v.asIdeal hm,
    Nat.mul_comm] at h
  exact h

lemma assemble (l c a : ℕ) (hl : l.Prime) (hc : 0 < c)
    (hgood : ∀ v : FinPlace K, v.resPrime.val = l → (l - 1) * exponent v ≤ v.e * l)
    (hbad : ∀ v : FinPlace K, v.resPrime.val ≠ l → v.resPrime.val ∣ c →
      v.e.factorization v.resPrime.val ≤ a)
    (hsupp : ∀ v : FinPlace K, v.resPrime.val ≠ l → ¬ v.resPrime.val ∣ c → v.e = 1) :
    (discr K).natAbs ≤ (l * (2 * c ^ (a + 1))) ^ finrank ℚ K := by
  let m := l - 1
  let n := l ^ l * (c ^ (a + 1)) ^ m
  have hm : m + 1 = l := Nat.sub_add_cancel hl.one_le
  have hn : 0 < n := Nat.mul_pos (pow_pos hl.pos _) (pow_pos (pow_pos hc _) _)
  have hD : differentIdeal ℤ (𝓞 K) ≠ ⊥ := differentIdeal_ne_bot
  have hN : Ideal.span {(n : 𝓞 K)} ≠ ⊥ := by simpa using hn.ne'
  have hdiv : differentIdeal ℤ (𝓞 K) ^ m ∣ Ideal.span {(n : 𝓞 K)} := by
    apply (dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero m hD) hN).mpr
    rw [normalizedFactors_pow]
    apply Multiset.le_iff_count.mpr
    intro R
    rw [Multiset.count_nsmul]
    by_cases hmem : R ∈ normalizedFactors (differentIdeal ℤ (𝓞 K))
    · have hp := prime_of_normalized_factor R hmem
      let v : FinPlace K := ⟨R, Ideal.isPrime_of_prime hp, hp.ne_zero⟩
      by_cases he : v.resPrime.val = l
      · exact (hgood v he).trans (cast_count v hn (by rw [he]; exact dvd_mul_right _ _))
      by_cases hvc : v.resPrime.val ∣ c
      · have h' : exponent v ≤ v.e * (a+1) := (exponent_lt v).le.trans
          (Nat.mul_le_mul_left _ (Nat.succ_le_succ (hbad v he hvc)))
        refine (Nat.mul_le_mul_left m h').trans ?_
        rw [Nat.mul_comm m, Nat.mul_assoc]
        apply cast_count v hn
        rw [pow_mul]
        exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (pow_dvd_pow_of_dvd hvc _) _) _
      have h := hsupp v he hvc
      have : R.IsPrime := v.isPrime
      have : v.asIdeal.IsPrime := v.isPrime
      have hu : Algebra.IsUnramifiedAt ℤ v.asIdeal :=
        Ideal.ramificationIdx_eq_one_iff.mp h
      exact (not_dvd_differentIdeal_iff.mpr hu (dvd_of_mem_normalizedFactors hmem)).elim
    · rw [Multiset.count_eq_zero.mpr hmem, mul_zero]
      exact Nat.zero_le _
  have hd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hdiv)
  rw [map_pow, NumberField.absNorm_differentIdeal K (𝓞 K), Ideal.absNorm_span_natCast,
    RingOfIntegers.rank] at hd
  have hl2 : l ≤ 2 ^ m := hm ▸ (show m+1 ≤ 2 ^ m from Nat.lt_two_pow_self)
  have hn' : n ≤ (l * (2 * c ^ (a+1))) ^ m := by
    unfold n
    rw [show l^l = l^m * l from (congrArg (l ^ ·) hm.symm).trans (pow_succ l m),
      mul_pow, mul_pow, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl2)
  apply (Nat.pow_le_pow_iff_left (show m ≠ 0 by have := hl.two_le; omega)).mp
  rw [← pow_mul, Nat.mul_comm (finrank ℚ K) m, pow_mul]
  exact (Nat.le_of_dvd (pow_pos hn _) hd).trans (Nat.pow_le_pow_left hn' _)

end LocalDifferent
end

-- A unipotent element has order dividing ℓ on torsion and dividing ℓ² on the
-- marked extension. The p-part of inertia is therefore bounded by the index
-- of any subgroup acting unipotently when p ≠ ℓ.
section
open NumberField Module Local
namespace LocalDifferent

lemma tame_index {G A : Type} [Group G] [Group A] [Finite A]
    (f : G →* A) (I H : Subgroup G) (p l : ℕ) [Fact p.Prime]
    (hl : ¬ p ∣ l) (hh : H.relIndex I ≠ 0)
    (ht : ∀ s ∈ H, s ∈ I → f s ^ (l*l) = 1) :
    (f.ker.relIndex I).factorization p ≤ H.relIndex I := by
  have hn : ¬ p ∣ Nat.card ((H ⊓ I).map f) := by
    intro h
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p h
    have he : x ^ (l*l) = 1 := by
      apply Subtype.ext
      obtain ⟨s,hs,hsx⟩ := x.prop
      exact (congrArg (· ^ (l*l)) hsx.symm).trans (ht s hs.1 hs.2)
    exact hl ((Fact.out : p.Prime).dvd_mul.mp
      (hx ▸ orderOf_dvd_of_pow_eq_one he) |>.elim id id)
  have hd : f.ker.relIndex I ∣ Nat.card ((H ⊓ I).map f) * H.relIndex I := by
    rw [← Subgroup.relIndex_ker, Subgroup.relIndex_inf_mul_relIndex]
    exact Subgroup.relIndex_dvd_of_le_left _ inf_le_left
  have ht' := Nat.card_pos (α := ((H ⊓ I).map f))
  have hr : 0 < f.ker.relIndex I := by rw [Subgroup.relIndex_ker]; exact Nat.card_pos
  have h := (Nat.factorization_le_iff_dvd hr.ne' (mul_ne_zero ht'.ne' hh)).mpr hd p
  rw [Nat.factorization_mul ht'.ne' hh, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hn, zero_add] at h
  exact h.trans ((Nat.le_mul_of_pos_left _ (Fact.out : p.Prime).pos).trans
    Nat.mul_factorization_le)

variable {l : Nat.Primes} [Fact l.val.Prime]

lemma unipotent_order (L : Layer 6 l) (s : GQ)
    (hu : ∀ x, L.g s (L.g s x - x) = L.g s x - x) :
    (lineTerm L).space.ρ s ^ (l.val*l.val) = 1 := by
  have hg (n : ℕ) (x : V l.val) : L.g (s ^ n) x = x + n • (L.g s x - x) := by
    induction n with
    | zero =>
      rw [pow_zero, zero_smul, add_zero]
      exact (L.g 1).injective ((L.lin 1 1 x).symm.trans (by rw [one_mul]))
    | succ n ih =>
      rw [pow_succ', L.lin, ih, map_add, map_nsmul, hu, succ_nsmul]
      abel
  have hz (x : V l.val) : l.val • x = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (R := ZMod l.val), ZMod.natCast_self, zero_smul]
  have hgt : L.g (s ^ l.val) = AddEquiv.refl _ :=
    AddEquiv.ext fun x => (hg _ x).trans (by rw [hz, add_zero]; rfl)
  have hv (n : ℕ) (i : Fin 6) : L.v ((s ^ l.val)^n) i = n • L.v (s ^ l.val) i := by
    induction n with
    | zero =>
      rw [pow_zero, zero_smul]
      have h := L.cocycle 1 1 i
      rw [one_mul] at h
      exact (L.g 1).injective (by rw [map_zero]; exact (left_eq_add.mp h))
    | succ n ih =>
      rw [pow_succ', L.cocycle, hgt, AddEquiv.refl_apply, ih, succ_nsmul', add_comm]
  rw [← map_pow]
  apply (lineTerm L).factors
  constructor
  · exact AddEquiv.ext fun x => (hg _ x).trans (by rw [mul_smul, hz, add_zero]; rfl)
  · rw [pow_mul]
    exact funext fun i => (hv _ i).trans (hz _)

variable {W : WeierstrassCurve ℤ} [(Rational W).IsElliptic]
    (P : Fin 6 → (Curve W).Point) (D : Family P)

lemma away (L : IntermediateField ℚ ℂ) [NumberField L]
    (hker : GK L = (lineTerm (D l).toLayer).space.ρ.ker) (v : FinPlace L)
    (hne : v.resPrime.val ≠ l.val) (hgood : ¬ v.resPrime.val ∣ W.Δ.natAbs) : v.e = 1 := by
  let p := v.resPrime
  have hd : (red W p.val).Δ ≠ 0 := by
    change (W.map (Int.castRingHom (ZMod p.val))).Δ ≠ 0
    rw [WeierstrassCurve.map_Δ]
    change (W.Δ : ZMod p.val) ≠ 0
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun h => hgood (by simpa using Int.natAbs_dvd_natAbs.mpr h)
  obtain ⟨R⟩ := DivisionAux.red_exists hd
  have hpl : ¬ p.val ∣ l.val := fun h =>
    hne ((Nat.prime_dvd_prime_iff_eq p.property l.property).mp h)
  obtain ⟨ι, hι⟩ := exists_finPlace L v
  refine (congrArg FinPlace.e hι.symm).trans ((inertia_le_localGal_iff L ι).mp ?_)
  intro s hs
  rw [mem_localGal, hker, MonoidHom.mem_ker]
  exact (lineTerm (D l).toLayer).factors _ (DivisionAux.unram P (D l) R hpl ι s hs)

def PotentiallyUnipotent (A : ℕ) (p : Nat.Primes) (ι : EmbP p) (U : Layer 6 l) : Prop :=
  ∃ H : Subgroup (GQp p.val), 0 < H.relIndex (inertia p.val) ∧ H.relIndex (inertia p.val) ≤ A ∧
    ∀ s ∈ H, s ∈ inertia p.val → ∀ x, U.g (resQ ι s) (U.g (resQ ι s) x - x) =
      U.g (resQ ι s) x - x

omit [(Rational W).IsElliptic] in
lemma bad (L : IntermediateField ℚ ℂ) [NumberField L]
    (hker : GK L = (lineTerm (D l).toLayer).space.ρ.ker) (v : FinPlace L)
    (hne : v.resPrime.val ≠ l.val) (A : ℕ)
    (hu : ∀ ι : EmbP v.resPrime, PotentiallyUnipotent A v.resPrime ι (D l).toLayer) :
    v.e.factorization v.resPrime.val ≤ A := by
  obtain ⟨ι, hι⟩ := exists_finPlace L v
  obtain ⟨H, hp, ha, hH⟩ := hu ι
  let f := (lineTerm (D l).toLayer).space.ρ.comp (resQ ι)
  have hk : localGal L ι = f.ker := by
    ext s
    rw [mem_localGal, hker]
    rfl
  have hpl : ¬ v.resPrime.val ∣ l.val := fun h =>
    hne ((Nat.prime_dvd_prime_iff_eq v.resPrime.property l.property).mp h)
  have he := relIndex_localGal_inertia L ι
  rw [hk, hι] at he
  rw [← he]
  exact (tame_index f _ H _ _ hpl hp.ne' fun s hs hi =>
    unipotent_order (D l).toLayer (resQ ι s) (hH s hs hi)).trans ha

end LocalDifferent
end

-- Choose a uniformizer t. The powers t^i for 0 ≤ i < e have distinct values
-- modulo the value group of the inertia field. This controls the coefficients
-- of every integral element in the power basis. The derivative bounds the
-- different, and interpolation bounds the factors belonging to one fibre.
section
open NumberField Module Polynomial
open scoped Pointwise
namespace LocalDifferent

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable (v : FinPlace K) (t : 𝓞 K)

omit [IsGalois ℚ K] in
lemma uniformizer : ∃ t : 𝓞 K, v.abv (t:K) = v.step⁻¹ := by
  obtain ⟨a,ha⟩ := v.intValuation_exists_uniformizer
  refine ⟨a, ?_⟩
  rw [← zpow_neg_one, v.abv_eq_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, ha]

lemma scale (x : inertiaBase v) (hx : x ≠ 0) :
    ∃ m : ℤ, v.abv (x : K) = v.step ^ ((v.e : ℤ)*m) := by
  let w := v.comap (algebraMap (inertiaBase v) K)
  have he : w.e = 1 := by
    obtain ⟨u,_,hu,h,_⟩ := inertia_data v
    have h' : u = w := IsDedekindDomain.HeightOneSpectrum.ext h
    exact h' ▸ hu
  have hs := w.step_pow_e
  rw [he, pow_one, FinPlace.resPrime_comap, ← v.step_pow_e] at hs
  refine ⟨(w.valuation (inertiaBase v) x).log, ?_⟩
  change v.abv (algebraMap (inertiaBase v) K x) = _
  rw [← FinPlace.abv_comap, w.abv_eq_step hx, hs, zpow_mul, zpow_natCast]

variable (ht : v.abv (t:K) = v.step⁻¹)
include ht

lemma term_size {x : inertiaBase v} (hx : x ≠ 0) (i : Fin v.e) :
    ∃ m : ℤ, v.abv (x:K) = v.step ^ ((v.e : ℤ)*m) ∧
      v.abv (x • (t:K) ^ i.val) = v.step ^ ((v.e : ℤ)*m - i.val) := by
  obtain ⟨m,hm⟩ := scale v x hx
  refine ⟨m,hm,?_⟩
  change v.abv ((x:K) * (t:K) ^ i.val) = _
  rw [map_mul, map_pow, hm, ht, sub_eq_add_neg, zpow_add₀ v.step_pos.ne',
    zpow_neg, zpow_natCast, inv_pow]

lemma term_le (a : Fin v.e → inertiaBase v) (i : Fin v.e) :
    v.abv (a i • (t:K) ^ i.val) ≤ v.abv (∑ j, a j • (t:K) ^ j.val) := by
  let g := fun j : Fin v.e => a j • (t:K) ^ j.val
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image Finset.univ (fun j => v.abv (g j))
    ⟨i, Finset.mem_univ i⟩
  by_cases h0 : a k = 0
  · exact (hmax i (Finset.mem_univ _)).trans (by simp [g,h0, v.abv.nonneg])
  rw [v.isNonarchimedean.apply_sum_eq_of_lt (g := g) (fun x => by simp) hk]
  · exact hmax i (Finset.mem_univ _)
  intro j hj hjk
  refine lt_of_le_of_ne (hmax j hj) fun he => ?_
  obtain ⟨m,_,hm⟩ := term_size v t ht h0 k
  have hj' : a j ≠ 0 := by
    intro h
    simp only [g,h,zero_smul,map_zero,hm] at he
    exact (zpow_pos v.step_pos _).ne he
  obtain ⟨n,_,hn⟩ := term_size v t ht hj' j
  simp only [g,hm,hn] at he
  have he' := (zpow_right_strictMono₀ v.one_lt_step).injective he
  rcases lt_trichotomy n m with h|h|h
  · have := mul_le_mul_of_nonneg_left (show n+1 ≤ m by omega) (Int.natCast_nonneg v.e)
    rw [mul_add, mul_one] at this
    omega
  · subst n; omega
  · have := mul_le_mul_of_nonneg_left (show m+1 ≤ n by omega) (Int.natCast_nonneg v.e)
    rw [mul_add, mul_one] at this
    omega

lemma expand (x : K) : ∃ a : Fin v.e → inertiaBase v, ∑ i, a i • (t:K)^i.val = x := by
  let b := fun i : Fin v.e => (t:K)^i.val
  have hi : LinearIndependent (inertiaBase v) b := by
    refine Fintype.linearIndependent_iff.mpr fun a ha i => ?_
    by_contra h
    obtain ⟨m,_,hm⟩ := term_size v t ht h i
    have hle := term_le v t ht a i
    unfold b at ha
    rw [ha,map_zero,hm] at hle
    exact (zpow_pos v.step_pos _).not_ge hle
  have : IsGaloisGroup (inertiaSub v) (inertiaBase v) K :=
    IsGaloisGroup.subgroup Gal(K/ℚ) ℚ K (inertiaSub v)
  have he : Fintype.card (Fin v.e) = finrank (inertiaBase v) K := by
    rw [Fintype.card_fin, ← IsGaloisGroup.card_eq_finrank (inertiaSub v), card_inertia]
  apply (Submodule.mem_span_range_iff_exists_fun (inertiaBase v) (v := b)).mp
  have : Nonempty (Fin v.e) := ⟨⟨0,v.e_pos⟩⟩
  rw [hi.span_eq_top_of_card_eq_finrank he]
  exact Submodule.mem_top

lemma full : Algebra.adjoin (inertiaBase v) ({(t:K)} : Set K) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨a, rfl⟩ := expand v t ht x
  exact Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ (pow_mem
    (Algebra.subset_adjoin (Set.mem_singleton _)) _) _

lemma integral_coeff (a : Fin v.e → inertiaBase v) (ha : v.abv (∑ i, a i • (t:K)^i.val) ≤ 1)
    (i : Fin v.e) : v.abv (a i : K) ≤ 1 := by
  by_cases h : a i = 0
  · simp [h]
  obtain ⟨m,hm,hi⟩ := term_size v t ht h i
  have hu := (term_le v t ht a i).trans ha
  rw [hi, ← zpow_zero v.step, zpow_le_zpow_iff_right₀ v.one_lt_step] at hu
  rw [hm, ← zpow_zero v.step, zpow_le_zpow_iff_right₀ v.one_lt_step]
  by_cases hn : m ≤ 0
  · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hn
  have := mul_le_mul_of_nonneg_left (show 1 ≤ m by omega) (Int.natCast_nonneg v.e)
  omega

lemma inertia_inj : Function.Injective (fun g : inertiaSub v => g.val (t:K)) := by
  intro g h he
  apply Subtype.ext
  apply AlgEquiv.ext
  intro x
  obtain ⟨a,rfl⟩ := expand v t ht x
  have hfix (s : inertiaSub v) (i : Fin v.e) : s.val (a i : K) = (a i : K) :=
    (a i).property s
  simp only [Algebra.smul_def, map_sum, map_mul, map_pow]
  simp only [show ∀ y : inertiaBase v, algebraMap (inertiaBase v) K y = (y:K) from
    fun _ => rfl, hfix, show g.val (t:K) = h.val (t:K) from he]

set_option maxHeartbeats 800000 in
lemma derivative_bound [Fintype (inertiaSub v)] :
    (∏ g ∈ Finset.univ.erase (1 : inertiaSub v), v.abv ((t:K) - g.val (t:K))) ≤
      (v.step ^ exponent v)⁻¹ := by
  let T := inertiaBase v
  let G := inertiaSub v
  have : IsGaloisGroup G T K := IsGaloisGroup.subgroup Gal(K/ℚ) ℚ K G
  have : IsGaloisGroup G (𝓞 T) (𝓞 K) := IsGaloisGroup.of_isFractionRing G _ _ T K
  obtain ⟨f,hf⟩ := Algebra.IsInvariant.charpoly_mem_lifts (𝓞 T) (𝓞 K) G t
  change f.map (algebraMap (𝓞 T) (𝓞 K)) = MulSemiringAction.charpoly G t at hf
  have hf0 : aeval t f = 0 := by
    rw [aeval_def, ← eval_map, hf, MulSemiringAction.eval_charpoly]
  have hd : aeval t (derivative f) ∈ differentIdeal (𝓞 T) (𝓞 K) := by
    obtain ⟨q,hq⟩ := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral t) hf0
    rw [hq, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
    exact Ideal.mul_mem_right _ _ (aeval_derivative_mem_differentIdeal (𝓞 T) T K t
      (full v t ht))
  obtain ⟨Q,_,hQ⟩ := Ideal.eq_prime_pow_mul_coprime
    (show differentIdeal ℤ (𝓞 K) ≠ ⊥ from differentIdeal_ne_bot) v.asIdeal
  have hm := Ideal.dvd_iff_le.mp (remove_base v (exponent v) ⟨Q,hQ⟩) hd
  rw [v.mem_pow_iff, zpow_neg, zpow_natCast, aeval_def, ← eval_map, ← derivative_map, hf,
    MulSemiringAction.charpoly_eq, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (1 : G)),
    one_smul, derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul, eval_sub,
    eval_X, eval_C, sub_self, zero_mul, add_zero, eval_prod] at hm
  simp only [eval_sub, eval_X, eval_C, map_prod, map_sub] at hm
  exact hm

omit [IsGalois ℚ K] ht in
lemma roots_bound {J : Type} (S : Finset J) (z : J → (v.valuation K).valuationSubring)
    (hz : Function.Injective z) (f : (v.valuation K).valuationSubring[X])
    (hf : ∀ j ∈ S, f.eval (z j) = 0) (u : (v.valuation K).valuationSubring) :
    v.abv ((f.eval u).val : K) ≤ ∏ j ∈ S, v.abv ((u:K) - z j) := by
  let R := (v.valuation K).valuationSubring
  by_cases h0 : f = 0
  · simp only [h0, eval_zero, ZeroMemClass.coe_zero, map_zero]
    exact Finset.prod_nonneg fun _ _ => v.abv.nonneg _
  have hdiv : (∏ j ∈ S, (X - C (z j))) ∣ f := by
    rw [← Finset.prod_image (f := fun y : R => X - C y) hz.injOn]
    apply (Multiset.prod_X_sub_C_dvd_iff_le_roots h0 (S.image z).val).mpr
    refine Multiset.le_iff_subset (S.image z).nodup |>.mpr ?_
    intro a ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
    exact (mem_roots h0).mpr (hf j hj)
  obtain ⟨q,rfl⟩ := hdiv
  have hq : v.abv ((q.eval u).val : K) ≤ 1 := (v.abv_le_one_iff _).mpr (q.eval u).property
  rw [eval_mul, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  change v.abv (R.subtype ((∏ j ∈ S, (u - z j)) * q.eval u)) ≤ _
  rw [map_mul,map_mul]
  refine (mul_le_of_le_one_right (v.abv.nonneg _) hq).trans_eq ?_
  change v.abv (R.subtype (∏ j ∈ S, (u - z j))) = _
  rw [map_prod,map_prod]
  exact Finset.prod_congr rfl fun i _ => rfl

set_option maxHeartbeats 800000 in
lemma fiber_bound (S : Finset (inertiaSub v)) (x y : K)
    (hx : v.abv x ≤ 1) (hy : v.abv y ≤ 1) (hs : ∀ g ∈ S, g.val x = y) :
    v.abv (x-y) ≤ ∏ g ∈ S, v.abv ((t:K) - g.val (t:K)) := by
  obtain ⟨a,ha⟩ := expand v t ht x
  let R := (v.valuation K).valuationSubring
  let z : inertiaSub v → R := fun g => ⟨g.val (t:K), (v.abv_le_one_iff _).mp
    (v.abv_le_one (g.val • t))⟩
  have hz : Function.Injective z := fun _ _ h =>
    inertia_inj v t ht (congrArg Subtype.val h)
  let b (i : Fin v.e) : R := ⟨a i, (v.abv_le_one_iff _).mp
    (integral_coeff v t ht a (ha.symm ▸ hx) i)⟩
  let c : R := ⟨y, (v.abv_le_one_iff _).mp hy⟩
  let f : R[X] := (∑ i, C (b i) * X ^ i.val) - C c
  have he (g : inertiaSub v) : R.subtype (f.eval (z g)) = g.val x - y := by
    have hfix (i : Fin v.e) : g.val (a i : K) = (a i:K) := (a i).property g
    rw [← ha]
    simp only [f, eval_sub, eval_C, eval_finsetSum, eval_mul, eval_pow, eval_X,
      map_sub, map_sum, map_mul, map_pow, Algebra.smul_def,
      show ∀ u : inertiaBase v, algebraMap (inertiaBase v) K u = (u:K) from fun _ => rfl,
      hfix]
    rfl
  have hf : ∀ g ∈ S, f.eval (z g) = 0 := by
    intro g hg
    apply Subtype.ext
    exact (he g).trans (sub_eq_zero.mpr (hs g hg))
  have h := roots_bound v S z hz f hf (z 1)
  have h1 : R.subtype (f.eval (z 1)) = x-y := he 1
  rw [← h1]
  exact h

end LocalDifferent
end

-- The two points with the same abscissa are negatives of each other. Counting
-- both gives the roots of ΨSq with multiplicity. Its leading coefficient ℓ²
-- and the Gauss norm bound the product of the denominators of the abscissae.
section
open NumberField Polynomial WeierstrassCurve Finset
namespace LocalDifferent

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

lemma gauss_linear (x : K) :
    max 1 (v.abv x) ≤ gaussNorm v.abv 1 (X - C x) := by
  apply max_le
  · have h := le_gaussNorm v.abv (X - C x) (show (0:ℝ) ≤ 1 from zero_le_one) (X - C x).natDegree
    rw [coeff_natDegree, (monic_X_sub_C x).leadingCoeff, map_one, one_pow, one_mul] at h
    exact h
  · have h := le_gaussNorm v.abv (X - C x) (show (0:ℝ) ≤ 1 from zero_le_one) 0
    rw [Polynomial.coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, pow_zero, mul_one] at h
    simpa only [map_neg_eq_map] using h

lemma gauss_prod {I : Type} (s : Finset I) (x : I → K) :
    (∏ i ∈ s, max 1 (v.abv (x i))) ≤ gaussNorm v.abv 1 (∏ i ∈ s, (X - C (x i))) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    simpa using le_gaussNorm v.abv (1 : K[X]) (show (0:ℝ) ≤ 1 by norm_num) 0
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, gaussNorm_mul v.isNonarchimedean zero_lt_one]
    exact mul_le_mul (gauss_linear v _) ih (prod_nonneg fun _ _ => le_max_of_le_left zero_le_one)
      (le_trans (le_max_of_le_left zero_le_one) (gauss_linear v _))

lemma gauss_bound {I : Type} (s : Finset I) (x : I → K) (f : K[X])
    (h : (∏ i ∈ s, (X - C (x i))) ∣ f) :
    (∏ i ∈ s, max 1 (v.abv (x i))) * v.abv f.leadingCoeff ≤ gaussNorm v.abv 1 f := by
  obtain ⟨q,rfl⟩ := h
  rw [leadingCoeff_mul, (monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)).leadingCoeff,
    one_mul, gaussNorm_mul v.isNonarchimedean zero_lt_one]
  apply mul_le_mul (gauss_prod v s x) _ (v.abv.nonneg _)
    ((prod_nonneg fun _ _ => le_max_of_le_left zero_le_one).trans (gauss_prod v s x))
  simpa only [one_pow, mul_one, coeff_natDegree] using le_gaussNorm v.abv q (show (0:ℝ) ≤ 1 by norm_num) q.natDegree

omit [NumberField K] in
lemma double_roots [DecidableEq K] {I : Type} (s : Finset I) (x : I → K) (f : K[X])
    (h : ∀ i ∈ s, f.eval (x i) = 0)
    (hc : ∀ i ∈ s, (s.filter fun j => x i = x j).card ≤ 2) :
    (∏ i ∈ s, (X - C (x i))) ∣ f ^ 2 := by
  by_cases hn : f = 0
  · simp [hn]
  have hle : s.val.map x ≤ (f ^ 2).roots := by
    rw [roots_pow]
    apply Multiset.le_iff_count.mpr
    intro a
    rw [Multiset.count_nsmul]
    by_cases ha : a ∈ s.val.map x
    · obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp ha
      rw [Multiset.count_map]
      exact (hc i hi).trans (Nat.le_mul_of_pos_right _ (Multiset.count_pos.mpr
        ((mem_roots hn).mpr (h i hi))))
    · rw [Multiset.count_eq_zero.mpr ha]; exact Nat.zero_le _
  have hd := (Multiset.prod_X_sub_C_dvd_iff_le_roots (pow_ne_zero 2 hn) _).mpr hle
  rw [Multiset.map_map] at hd
  exact hd

variable {W : WeierstrassCurve ℤ} {l : Nat.Primes} [Fact l.val.Prime]
    {P : Fin 6 → (Curve W).Point} (D : Division P l)
    {L : IntermediateField ℚ ℂ} [NumberField L]

set_option maxHeartbeats 1000000 in
lemma torsion_prod (w : FinPlace L) (hp : w.resPrime.val = l.val) (hl : l.val ≠ 2)
    (x : V l.val → L) (hx : ∀ i, inclQbar L (x i) = (D.t i).xCoord) :
    (∏ i ∈ Finset.univ.erase (0 : V l.val), max 1 (w.abv (x i))) ≤ (l.val:ℝ)^2 := by
  let E := W.baseChange L
  let F := E.ΨSq (l.val : ℤ)
  let s := Finset.univ.erase (0 : V l.val)
  have hne (i) (hi : i ∈ s) : D.t i ≠ 0 := by
    exact fun h => (mem_erase.mp hi).1 (D.inj (h.trans (map_zero D.t).symm))
  have hroot (i) (hi : i ∈ s) : F.eval (x i) = 0 := by
    apply inclQbar_injective L
    rw [map_zero]
    change (inclQbar L).toRingHom (F.eval (x i)) = 0
    rw [← eval_map_apply]
    change (F.map (inclQbar L).toRingHom).eval (inclQbar L (x i)) = 0
    rw [hx]
    have hE : E.map (inclQbar L).toRingHom = W.baseChange qbar :=
      DivisionAux.base_twice _
    change (Polynomial.map (inclQbar L).toRingHom (E.ΨSq _)).eval _ = _
    rw [← WeierstrassCurve.map_ΨSq, hE]
    have ht := (D.torsion (D.t i)).mp ⟨i,rfl⟩
    have hnonzero := hne i hi
    generalize he : D.t i = u at ht hnonzero ⊢
    cases u with
    | zero => exact (hnonzero rfl).elim
    | some a b h =>
      exact (eval_ΨSq_eq_zero_iff_zsmul_eq_zero _ h _).mpr (zsmul_fromAffine_eq_zero_iff.mpr ht)
  have hc (i) (hi : i ∈ s) : (s.filter fun j => x i = x j).card ≤ 2 := by
    apply le_trans (b := ({i,-i} : Finset (V l.val)).card) (card_le_card ?_)
      (by simpa using card_insert_le i ({-i} : Finset (V l.val)))
    intro j hj
    obtain ⟨hj,hij⟩ := mem_filter.mp hj
    have h : (D.t j).xCoord = (D.t i).xCoord := by rw [← hx, ← hx, hij]
    rw [mem_insert, mem_singleton]
    exact (Affine.Point.eq_or_eq_neg_of_xCoord_eq (hne j hj) (hne i hi) h).imp
      (fun he => D.inj he) (fun he => D.inj (he.trans (map_neg D.t i).symm))
  have hs : F = E.preΨ (l.val : ℤ) ^ 2 := by
    have hodd : Odd (l.val : ℤ) := by exact_mod_cast l.property.odd_of_ne_two hl
    simp only [F, ΨSq, ite_eq_right (Int.not_even_iff_odd.mpr hodd), mul_one]
  have hd : (∏ i ∈ s, (X - C (x i))) ∣ F := by
    rw [hs]
    apply double_roots _ _ _ _ hc
    intro i hi
    have h := hroot i hi
    rw [hs,eval_pow] at h
    exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp h
  have hgauss : gaussNorm w.abv 1 F ≤ 1 := by
    obtain ⟨j,hj⟩ := exists_eq_gaussNorm w.abv 1 F
    rw [hj,one_pow,mul_one]
    unfold F E
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_ΨSq, coeff_map, algebraMap_int_eq]
    exact w.isNonarchimedean.apply_intCast_le_one (by simp) (by simp) (fun _ => by simp)
  have h := (gauss_bound w s x F hd).trans hgauss
  have h0 : ((l.val : ℤ) : L) ≠ 0 := by exact_mod_cast l.property.ne_zero
  have hw : w.abv (l.val : L) = (l.val : ℝ)⁻¹ := by rw [← hp, w.abv_resPrime]
  rw [show F.leadingCoeff = _ from E.leadingCoeff_ΨSq h0, Int.cast_natCast, map_pow,
    hw, inv_pow, ← div_eq_mul_inv, div_le_one (by have := l.property.pos; positivity)] at h
  exact h

end LocalDifferent
end

-- For each label, group the conjugates by displacement. Then average over all
-- labels. Each nonidentity element moves at least a fraction (ℓ−1)/ℓ of them.
section
open NumberField Finset
namespace LocalDifferent

variable {p : ℕ} [Fact p.Prime]
    {A : Type} [AddCommGroup A] [Module (ZMod p) A] [Fintype A]

lemma move_count (f : A →ₗ[ZMod p] V p) (hf : f ≠ 0) :
    (p-1) * Fintype.card A ≤ (univ.filter fun a => f a ≠ 0).card * p := by
  obtain ⟨a,ha⟩ : ∃ a, f a ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  let g := f.toAddMonoidHom
  have h : p ≤ Nat.card g.range := by
    let i : ZMod p → g.range := fun x => ⟨x • f a, x • a, map_smul f x a⟩
    have hi : Function.Injective i := fun x y hxy =>
      smul_left_injective (ZMod p) ha (congrArg Subtype.val hxy)
    simpa only [Nat.card_eq_fintype_card (α := ZMod p), ZMod.card] using
      Nat.card_le_card_of_injective i hi
  have hk : (univ.filter fun x => f x = 0).card = Nat.card g.ker := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    rfl
  have he := card_filter_add_card_filter_not (s := univ) (fun x => f x = 0)
  rw [hk,card_univ] at he
  have hle := Nat.mul_le_mul_left (Nat.card g.ker) h
  rw [AddSubgroup.card_ker_mul_card_range, Nat.card_eq_fintype_card (α := A)] at hle
  simp only [ne_eq]
  rw [Nat.sub_mul,one_mul, Nat.mul_comm p, ← he, Nat.add_mul]
  omega

lemma average {G : Type} (S : Finset G) (f : G → A →ₗ[ZMod p] V p) (hf : ∀ g ∈ S, f g ≠ 0)
    (u : G → ℝ) (hu : ∀ g ∈ S, 0 ≤ u g ∧ u g ≤ 1)
    (h : ∀ a : A, 1 ≤ (p : ℝ)^2 * ∏ g ∈ S with f g a ≠ 0, u g ^ 2) :
    1 ≤ ((p : ℝ)^2)^p * ((∏ g ∈ S, u g)^2)^(p-1) := by
  have hc : 0 < Fintype.card A := Fintype.card_pos
  apply le_of_pow_le_pow_left₀ hc.ne' (by
    have := prod_nonneg (s := S) (f := u) fun g hg => (hu g hg).1
    positivity)
  rw [one_pow, mul_pow, ← pow_mul ((p:ℝ)^2), ← pow_mul ((∏ g ∈ S, u g)^2)]
  have hl : 1 ≤ ∏ a : A, (p:ℝ)^2 * ∏ g ∈ S with f g a ≠ 0, u g ^ 2 :=
    one_le_prod₀ (fun a _ => h a)
  simp only [prod_mul_distrib, prod_const, card_univ, prod_filter] at hl
  rw [Finset.prod_comm] at hl
  have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hl p
  rw [one_pow, mul_pow, ← pow_mul ((p:ℝ)^2), ← prod_pow] at ht
  refine ht.trans ?_
  rw [Nat.mul_comm p (Fintype.card A), ← prod_pow, ← prod_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine prod_le_prod₀ (fun _ _ => by positivity) ?_
  intro g hg
  rw [← prod_filter, prod_const, ← pow_mul]
  apply pow_le_pow_of_le_one (sq_nonneg _) (pow_le_one₀ (hu g hg).1 (hu g hg).2)
  exact move_count _ (hf g hg)

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

def Separated (v : FinPlace K) (f : inertiaSub v → A →ₗ[ZMod p] V p)
    (B : V p → ℝ) : Prop :=
  ∀ a i, i ≠ 0 → ∀ g : inertiaSub v, f g a = i →
    ∃ x y : K, v.abv x ≤ 1 ∧ v.abv y ≤ 1 ∧
      (∀ h : inertiaSub v, f h a = i → h.val x = y) ∧
      1 ≤ B i * v.abv (x - y) ^ 2

lemma combined (v : FinPlace K) (hp : v.resPrime.val = p)
    (f : inertiaSub v → A →ₗ[ZMod p] V p) (hf : ∀ g ≠ 1, f g ≠ 0)
    (B : V p → ℝ) (hb : ∀ i, 1 ≤ B i)
    (hprod : (∏ i ∈ univ.erase 0, B i) ≤ (p:ℝ)^2)
    (hs : Separated v f B) :
    (p-1) * exponent v ≤ v.e * p := by
  let := Fintype.ofFinite (inertiaSub v)
  let S := univ.erase (1 : inertiaSub v)
  obtain ⟨t,ht⟩ := uniformizer v
  let u (g : inertiaSub v) := v.abv ((t:K) - g.val (t:K))
  have hu (g) (_ : g ∈ S) : 0 ≤ u g ∧ u g ≤ 1 := by
    refine ⟨v.abv.nonneg _, ?_⟩
    exact v.abv_le_one (t - g.val • t)
  have h (a : A) : 1 ≤ (p:ℝ)^2 * ∏ g ∈ S with f g a ≠ 0, u g ^ 2 := by
    let I := univ.erase (0 : V p)
    let T := S.filter fun g => f g a ≠ 0
    have hm : ∀ g ∈ T, f g a ∈ I := fun g hg =>
      mem_erase.mpr ⟨(mem_filter.mp hg).2,mem_univ _⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hprod
      (prod_nonneg fun _ _ => sq_nonneg _))
    rw [← prod_fiberwise_of_maps_to (s := T) (t := I) (g := fun g => f g a) hm,
      ← prod_mul_distrib]
    apply one_le_prod₀
    intro i hi
    by_cases h0 : ∃ g, f g a = i
    · obtain ⟨g,hg⟩ := h0
      obtain ⟨x,y,hx,hy,hxy,hb'⟩ := hs a i (mem_erase.mp hi).1 g hg
      rw [prod_pow]
      exact hb'.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (v.abv.nonneg _) (fiber_bound v t ht _ x y hx hy
          (fun j hj => hxy j (mem_filter.mp hj).2)) _) (zero_le_one.trans (hb _)))
    · rw [filter_false_of_mem (fun g _ h => h0 ⟨g,h⟩),prod_empty,mul_one]
      exact hb i
  have hu' := average S f (fun g hg => hf g (mem_erase.mp hg).1) u hu h
  have hd : (∏ g ∈ S, u g) ≤ (v.step ^ exponent v)⁻¹ := derivative_bound v t ht
  have he := hu'.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀
      (prod_nonneg (fun g hg => (hu g hg).1)) hd 2) (p - 1)) (by positivity))
  have hp' := v.step_pow_e
  rw [hp] at hp'
  rw [← hp', inv_pow, inv_pow, ← div_eq_mul_inv,
    one_le_div (by have := v.step_pos; positivity), ← pow_mul, ← pow_mul, ← pow_mul,
    ← pow_mul, pow_le_pow_iff_right₀ v.one_lt_step] at he
  rw [Nat.mul_comm (p-1)]
  nlinarith

end LocalDifferent
end

-- The labels record a torsion point and six coefficients for the chosen lifts.
-- Their displacements are linear, even though the chosen section need not be.
section
open NumberField Finset WeierstrassCurve
namespace LocalDifferent

variable {l : Nat.Primes} [Fact l.val.Prime]
    {W : WeierstrassCurve ℤ} {P : Fin 6 → (Curve W).Point} (D : Division P l)
    {L : IntermediateField ℚ ℂ} [NumberField L] [IsGalois ℚ L]

abbrev Labels (l : Nat.Primes) := V l.val × (Fin 6 → ZMod l.val)

def shift (s : GQ) : Labels l →ₗ[ZMod l.val] V l.val where
  toFun a := D.g s a.1 - a.1 + ∑ i, a.2 i • D.v s i
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, add_smul, sum_add_distrib]
    abel
  map_smul' c a := by
    have h : D.g s (c • a.1) = c • D.g s a.1 :=
      map_smul ((D.g s).toAddMonoidHom.toZModLinearMap l.val) _ _
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, h, smul_add,
      smul_sub, Finset.smul_sum, smul_assoc, RingHom.id_apply]

def sectionPoint (a : Labels l) : Geo W := D.t a.1 + ∑ i, (a.2 i).val • D.Q i

lemma delta_eq (s : GQ) (a : Labels l) :
    act W s (sectionPoint D a) - sectionPoint D a = D.t (shift D s a) := by
  change _ = D.t (D.g s a.1 - a.1 + ∑ i, a.2 i • D.v s i)
  rw [sectionPoint, map_add, D.onTorsion, map_sum, add_sub_add_comm,
    ← Finset.sum_sub_distrib, map_add, map_sub, map_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [map_nsmul, ← smul_sub, D.onLifts, ← map_nsmul, ← Nat.cast_smul_eq_nsmul
    (R := ZMod l.val), ZMod.natCast_zmod_val]

lemma shift_eq_zero (s : GQ) :
    shift D s = 0 ↔ s ∈ (lineTerm D.toLayer).space.ρ.ker := by
  constructor
  · intro h
    apply (lineTerm D.toLayer).factors
    constructor
    · apply AddEquiv.ext
      intro x
      have hx := DFunLike.congr_fun h (x,0)
      simpa [shift,sub_eq_zero] using hx
    · funext i
      have hi := DFunLike.congr_fun h (0, Pi.single i 1)
      simpa [shift,Pi.single_apply,ite_smul] using hi
  · intro h
    have hf (u : Cov l.val) :=
      (turn_fix (datum D.toLayer s) u (0 : Fin 6 → ZMod l.val)).mp
        (congrArg (fun e : Equiv.Perm (Mark 6 l.val) => e (u,0)) (MonoidHom.mem_ker.mp h))
    have h0 (x : V l.val) (hx : ∀ u : Cov l.val, u.val x = 0) : x = 0 := by
      funext i
      fin_cases i
      · simpa [marked,form] using hx (marked (none,1))
      · simpa [marked,form] using hx (marked (some 0,1))
    apply LinearMap.ext
    intro a
    have hv (j : Fin 6) : D.v s j = 0 := h0 _ fun u => (hf u).2 j
    have hg (x : V l.val) : D.g s x - x = 0 := h0 _ fun u => (hf u).1 x
    simp [shift,hv,hg]

variable (hker : GK L = (lineTerm D.toLayer).space.ρ.ker)
include hker

omit [NumberField L] [IsGalois ℚ L] in
lemma fixed_section (a : Labels l) (s : GQ) (hs : s ∈ GK L) :
    act W s (sectionPoint D a) = sectionPoint D a := by
  apply sub_eq_zero.mp
  rw [delta_eq, (shift_eq_zero D s).mpr (hker ▸ hs), LinearMap.zero_apply, map_zero]

omit [IsGalois ℚ L] in
lemma torsion_x :
    ∃ x : V l.val → L, ∀ i, inclQbar L (x i) = (D.t i).xCoord := by
  have hs (i : V l.val) : ((D.t i).xCoord : ℂ) ∈ L := by
    apply (forall_GK_apply_eq_iff L).mp
    intro g hg
    have he : act W g (D.t i) = D.t i := by
      simpa [sectionPoint] using fixed_section D hker (i,0) g hg
    have h := congrArg Affine.Point.xCoord he
    rw [act, Affine.Point.xCoord_map] at h
    exact h
  exact ⟨fun i => ⟨_,hs i⟩, fun _ => Subtype.ext rfl⟩

lemma shift_nontrivial (s : GQ) (hs : restrictK L s ≠ 1) : shift D s ≠ 0 := by
  rw [ne_eq, shift_eq_zero, ← hker, ← ker_restrictK, MonoidHom.mem_ker]
  exact hs

end LocalDifferent
end

-- Use the two addition laws from RedTeamAHeckeProgressionMoments.T42
-- (Tau Ceti). At good reduction one of them is defined at the reduced
-- diagonal. Congruence modulo a ball ideal bounds the parameter of P − Q.
section
open NumberField WeierstrassCurve Projective IsLocalRing
namespace LocalDifferent

variable {F : Type} [Field F] [DecidableEq F]

def law {R : Type} [CommRing R] (E : Projective R) (b : Bool)
    (P Q : Fin 3 → R) : Fin 3 → R :=
  if b then E.addXYZ P (E.neg Q) else E.dblAddXYZ P (E.neg Q)

lemma law_map {R S : Type} [CommRing R] [CommRing S] (E : Projective R)
    (b : Bool) (P Q : Fin 3 → R) (f : R →+* S) :
    f ∘ law E b P Q = law (E.map f) b (f ∘ P) (f ∘ Q) := by
  cases b <;> simp only [law, Bool.false_eq_true, ite_false, ite_true,
    Projective.map_neg, map_addXYZ, map_dblAddXYZ]

lemma law_correct {E : Projective F} {P Q : Fin 3 → F} (b : Bool)
    (hp : E.Nonsingular P) (hq : E.Nonsingular Q) (h : law E b P Q ≠ 0) :
    E.Nonsingular (law E b P Q) ∧ Point.toAffine E (law E b P Q) =
      Point.toAffine E P - Point.toAffine E Q := by
  have hs : law E b P Q ≈ E.add P (E.neg Q) := by
    cases b
    · exact dblAddXYZ_equiv_add hp (nonsingular_neg hq) h
    · rw [add_of_addXYZ_ne_zero (show E.addXYZ P (E.neg Q) ≠ 0 from h)]
      exact Setoid.refl _
  refine ⟨(nonsingular_of_equiv hs).mpr (nonsingular_add hp (nonsingular_neg hq)), ?_⟩
  rw [Point.toAffine_of_equiv hs, Point.toAffine_add hp (nonsingular_neg hq),
    Point.toAffine_neg hq, sub_eq_add_neg]

lemma law_diagonal {E : Projective F} {P : Fin 3 → F} (b : Bool) (hp : E.Nonsingular P) :
    law E b P P 0 = 0 ∧ law E b P P 2 = 0 := by
  by_cases h : law E b P P = 0
  · simp [h]
  obtain ⟨hs,ht⟩ := law_correct b hp hp h
  rw [sub_self] at ht
  have hz : law E b P P 2 = 0 := by
    by_contra hn
    rw [Point.toAffine_of_Z_ne_zero hs hn] at ht
    exact Affine.Point.some_ne_zero _ ht
  exact ⟨X_eq_zero_of_Z_eq_zero hs.left hz,hz⟩

lemma choose_law {R : Type} [CommRing R] [IsLocalRing R] (E : Projective R)
    (P Q : Fin 3 → R)
    (hp : (E.map (residue R)).Nonsingular (residue R ∘ P))
    (hq : (E.map (residue R)).Nonsingular (residue R ∘ Q)) :
    ∃ b, ∃ i, IsUnit (law E b P Q i) := by
  obtain ⟨b,hb⟩ : ∃ b, law (E.map (residue R)) b (residue R ∘ P) (residue R ∘ Q) ≠ 0 := by
    rcases addXYZ_ne_zero_or_dblAddXYZ_ne_zero hp (nonsingular_neg hq) with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  rw [← law_map] at hb
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hb
  exact ⟨b,i,(residue_ne_zero_iff_isUnit _).mp hi⟩

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

abbrev Rv := (v.valuation K).valuationSubring

lemma abv_unit (a : Rv v) : IsUnit a ↔ v.abv (a : K) = 1 := by
  rw [(Valuation.valuationSubring.integers (v.valuation K)).isUnit_iff_valuation_eq_one,
    ← map_one v.abv]
  symm
  rw [le_antisymm_iff, v.abv_le_iff, v.abv_le_iff, ← le_antisymm_iff, map_one]
  rfl

def ballIdeal (r : ℝ) (hr : 0 < r) : Ideal (Rv v) := {
  carrier := {x | v.abv (x:K) < r}, add_mem' := fun {x y} hx hy =>
    (v.isNonarchimedean (x:K) (y:K)).trans_lt (max_lt hx hy)
  zero_mem' := by change v.abv 0 < r; simpa using hr
  smul_mem' := by
    intro a x hx
    change v.abv ((a:K) * x) < r
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.abv.nonneg _) ((v.abv_le_one_iff _).mpr a.prop)).trans_lt hx }

set_option maxHeartbeats 800000 in
lemma close_law (E : Projective (Rv v)) (b : Bool) (P Q : Fin 3 → Rv v)
    {r : ℝ} (hr : 0 < r) (h : ∀ i, v.abv ((P i:K) - Q i) < r) (i : Fin 3)
    (hz : law E b P P i = 0) : v.abv (law E b P Q i).val < r := by
  let I := ballIdeal v r hr
  let f := Ideal.Quotient.mk I
  have he : f ∘ P = f ∘ Q := funext fun i => Ideal.Quotient.eq.mpr (h i)
  have hf : f ∘ law E b P Q = f ∘ law E b P P := by rw [law_map,law_map,he]
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  exact (congrFun hf i).trans (by simp [hz, f])

lemma abv_cube {E : Affine K} [WeierstrassCurve.IsIntegral (Rv v) E]
    {x y : K} (h : E.Equation x y) (hy : 1 < v.abv y) :
    1 < v.abv x ∧ v.abv y ^ 2 = v.abv x ^ 3 := by
  have hx : 1 < v.abv x := by
    by_contra! hn
    exact hy.not_ge ((v.abv_le_one_iff _).mpr
      (Affine.valuation_y_le_one_of_valuation_x_le_one (v.valuation K) h
        ((v.abv_le_one_iff _).mp hn)))
  have he := Affine.valuation_y_sq_eq_valuation_x_cube (v.valuation K) h
    (lt_of_not_ge fun h' => hx.not_ge ((v.abv_le_one_iff _).mpr h'))
  refine ⟨hx, ?_⟩
  rw [← map_pow, ← map_pow, le_antisymm_iff, v.abv_le_iff, v.abv_le_iff, map_pow, map_pow, he]
  exact ⟨le_rfl,le_rfl⟩

lemma parameter_size {E : Projective K} [WeierstrassCurve.IsIntegral (Rv v) E]
    {T : Fin 3 → K} (ht : E.Nonsingular T) (hy : v.abv (T 1) = 1)
    (hz : v.abv (T 2) < 1) (hn : Point.toAffine E T ≠ 0) :
    1 ≤ max 1 (v.abv (Point.toAffine E T).xCoord) * v.abv (T 0)^2 := by
  have hz' : T 2 ≠ 0 := fun h => hn (Point.toAffine_of_Z_eq_zero h)
  have hz0 := v.abv.pos hz'
  have hy' : 1 < v.abv (T 1 / T 2) := by
    rw [map_div₀, hy, one_lt_div hz0]
    exact hz
  obtain ⟨hx,h⟩ := abv_cube v ((nonsingular_of_Z_ne_zero hz').mp ht).left hy'
  rw [Point.toAffine_of_Z_ne_zero ht hz', Affine.Point.xCoord_some, max_eq_right hx.le]
  rw [map_div₀,hy,map_div₀] at h
  rw [map_div₀]
  field_simp at h ⊢
  nlinarith

set_option maxHeartbeats 1200000 in
lemma separation (E : Projective (Rv v)) [E.IsElliptic]
    (P Q : Fin 3 → Rv v) (hp : E.Equation P) (hq : E.Equation Q)
    (hu : ∃ i, P i = 1 ∧ Q i = 1)
    (e : Rv v →+* K) (he : ∀ x, e x = x.val)
    [WeierstrassCurve.IsIntegral (Rv v) (E.map e)]
    (T : (E.map e).toAffine.Point)
    (hd : Point.toAffine (E.map e) (e ∘ P) - Point.toAffine (E.map e) (e ∘ Q) = T)
    (hn : T ≠ 0) :
    ∃ i, 1 ≤ max 1 (v.abv T.xCoord) * v.abv (e (P i) - e (Q i))^2 := by
  obtain ⟨j,hpj,hqj⟩ := hu
  have ns {U : Fin 3 → Rv v} (h : E.Equation U) (hj : U j = 1) :
      (E.map (residue (Rv v))).Nonsingular (residue _ ∘ U) := by
    refine (equation_iff_nonsingular_of_ne_zero ?_).mp (h.map _)
    exact fun heq => (one_ne_zero : (1 : ResidueField (Rv v)) ≠ 0) (by simpa [hj] using congrFun heq j)
  have hp' := ns hp hpj
  have hq' := ns hq hqj
  have hpK := nonsingular_map_of_nonsingular_map_residue hp hp' e
  have hqK := nonsingular_map_of_nonsingular_map_residue hq hq' e
  obtain ⟨b,i,hi⟩ := choose_law E P Q hp' hq'
  let U := law E b P Q
  have hi' : v.abv (e (U i)) = 1 := by rw [he]; exact (abv_unit v _).mp hi
  have hu' : (e ∘ U) ≠ 0 := fun h =>
    (hi.map e).ne_zero (congrFun h i)
  have hc : (E.map e).Nonsingular (e ∘ U) ∧ Point.toAffine (E.map e) (e ∘ U) = T := by
    rw [show e ∘ U = _ from law_map E b P Q e] at hu' ⊢
    exact ⟨(law_correct b hpK hqK hu').1, (law_correct b hpK hqK hu').2.trans hd⟩
  have hj := law_diagonal b hpK
  rw [← law_map] at hj
  have hei : Function.Injective e := fun x y h => Subtype.ext (by rw [he,he] at h; exact h)
  have h0 : law E b P P 0 = 0 := hei (hj.1.trans (map_zero e).symm)
  have h2 : law E b P P 2 = 0 := hei (hj.2.trans (map_zero e).symm)
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ
    (fun i => v.abv (e (P i) - e (Q i))) Finset.univ_nonempty
  let m := v.abv (e (P k) - e (Q k))
  have block (a : Fin 3) (h : law E b P P a = 0) : v.abv (e (U a)) ≤ m := by
    by_contra! hlt
    have hr := lt_of_le_of_lt (v.abv.nonneg _) hlt
    have hl := close_law v E b P Q hr (fun d => by
      rw [← he, ← he]
      exact (hk d (Finset.mem_univ _)).trans_lt hlt) a h
    exact hl.ne (congrArg v.abv (he (U a)).symm)
  have hu0 := block 0 h0
  have hu2 := block 2 h2
  refine ⟨k, ?_⟩
  by_cases hm : 1 ≤ m
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ hm)
  have hiy : v.abv (e (U 1)) = 1 := by
    fin_cases i
    · exact (hm (hi'.symm.trans_le hu0)).elim
    · exact hi'
    · exact (hm (hi'.symm.trans_le hu2)).elim
  have hval := parameter_size v hc.1 hiy (hu2.trans_lt (lt_of_not_ge hm))
    (hc.2.trans_ne hn)
  rw [hc.2] at hval
  exact hval.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (v.abv.nonneg _) hu0 _)
    (le_max_of_le_left zero_le_one))

variable {W : WeierstrassCurve ℤ}

set_option maxHeartbeats 800000 in
lemma model_separation (hg : (red W v.resPrime.val).Δ ≠ 0)
    (P Q : Fin 3 → K)
    (hp : (W.baseChange K).toProjective.Nonsingular P)
    (hq : (W.baseChange K).toProjective.Nonsingular Q)
    (hi : ∀ i, v.abv (P i) ≤ 1) (hj : ∀ i, v.abv (Q i) ≤ 1)
    (hu : ∃ i, P i = 1 ∧ Q i = 1)
    (T : (W.baseChange K).toAffine.Point)
    (hd : Point.toAffine (W.baseChange K) P - Point.toAffine (W.baseChange K) Q = T)
    (hn : T ≠ 0) :
    ∃ i, 1 ≤ max 1 (v.abv T.xCoord) * v.abv (P i - Q i)^2 := by
  let E := W.baseChange (Rv v)
  let e := algebraMap (Rv v) K
  have hE : E.map e = W.baseChange K := DivisionAux.base_twice _
  have : E.IsElliptic := by
    refine ⟨?_⟩
    rw [abv_unit]
    have hd' : v.abv (W.Δ : K) = 1 := by
      change (W.map (Int.castRingHom (ZMod v.resPrime.val))).Δ ≠ 0 at hg
      rw [map_Δ] at hg
      change (W.Δ : ZMod v.resPrime.val) ≠ 0 at hg
      rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd] at hg
      simpa using (v.abv_eq_one_iff (W.Δ : 𝓞 K)).mpr (fun h => hg ((v.intCast_mem _).mp h))
    change v.abv (e E.Δ) = 1
    rw [← map_Δ,hE,WeierstrassCurve.baseChange,map_Δ]
    exact hd'
  let U : Fin 3 → Rv v := fun i => ⟨P i, (v.abv_le_one_iff _).mp (hi i)⟩
  let V' : Fin 3 → Rv v := fun i => ⟨Q i, (v.abv_le_one_iff _).mp (hj i)⟩
  have hu' : ∃ i, U i = 1 ∧ V' i = 1 := by
    obtain ⟨i,h,k⟩ := hu
    exact ⟨i,Subtype.ext h,Subtype.ext k⟩
  have hE' : E.toProjective.map e = (W.baseChange K).toProjective := hE
  have hU := (Projective.map_equation E.toProjective
    (f := e) Subtype.val_injective U).mp (by rw [hE']; exact hp.left)
  have hV := (Projective.map_equation E.toProjective
    (f := e) Subtype.val_injective V').mp (by rw [hE']; exact hq.left)
  have : WeierstrassCurve.IsIntegral (Rv v) (E.map e) := ⟨⟨E,rfl⟩⟩
  have hs := separation v E U V' hU hV hu' e (fun _ => rfl)
  rw [hE'] at hs
  exact hs T hd hn

end LocalDifferent
end

-- Descend the labelled points to the kernel field and normalize each in one
-- projective chart. Inertia preserves the chart and the absolute value.
section
open NumberField WeierstrassCurve Projective
open scoped Pointwise
namespace LocalDifferent

variable {l : Nat.Primes} [Fact l.val.Prime]
    {W : WeierstrassCurve ℤ} {P : Fin 6 → (Curve W).Point} (D : Division P l)
    {L : IntermediateField ℚ ℂ} [NumberField L] [IsGalois ℚ L]
    (v : FinPlace L)

omit [IsGalois ℚ L] in
lemma inertia_preserves (g : inertiaSub v) (x : L) : v.abv (g.val x) = v.abv x := by
  have he : v.comap g.val.toRingHom = v := by
    apply IsDedekindDomain.HeightOneSpectrum.ext
    ext y
    change g.val • y ∈ v.asIdeal ↔ y ∈ v.asIdeal
    have h := Ideal.mem_inertia.mp g.property y
    exact ⟨fun a => by simpa using v.asIdeal.sub_mem a h,
      fun a => by simpa using v.asIdeal.add_mem h a⟩
  exact (FinPlace.abv_comap g.val.toRingHom v x).symm.trans (by rw [he])

omit [IsGalois ℚ L] in
lemma descend_point [DecidableEq L] (Y : Geo W) (hy : Y ≠ 0) (hs : ∀ g ∈ GK L, act W g Y = Y) :
    ∃ x y : L, ∃ h : (W.baseChange L).toAffine.Nonsingular x y,
      Affine.Point.map (W' := W) (inclQbar L) (.some x y h) = Y := by
  cases Y with
  | zero => exact (hy rfl).elim
  | some a b h =>
    have hf (g : GQ) (hg : g ∈ GK L) : g a = a ∧ g b = b :=
      Affine.Point.some.inj (hs g hg)
    let x : L := ⟨a,(forall_GK_apply_eq_iff L).mp fun g hg => (hf g hg).1⟩
    let y : L := ⟨b,(forall_GK_apply_eq_iff L).mp fun g hg => (hf g hg).2⟩
    refine ⟨x,y,(W.toAffine.baseChange_nonsingular (inclQbar L).injective x y).mp h,?_⟩
    exact Affine.Point.some.injEq _ _ _ _ _ _ |>.mpr
      ⟨Subtype.ext rfl,Subtype.ext rfl⟩

omit [IsGalois ℚ L] in
lemma normalize_point [DecidableEq L] {x y : L} (h : (W.baseChange L).toAffine.Nonsingular x y) :
    ∃ X : Fin 3 → L, (∀ i, v.abv (X i) ≤ 1) ∧ (∃ i, X i = 1) ∧
      ∀ g : Gal(L/ℚ), (W.baseChange L).toProjective.Nonsingular (g ∘ X) ∧
        Point.toAffine (W.baseChange L) (g ∘ X) =
          Affine.Point.map (W' := W) g.toAlgHom (.some x y h) ∧
        ∀ k : Gal(L/ℚ), k x = g x → k y = g y → k ∘ X = g ∘ X := by
  let Y : Fin 3 → L := ![x,y,1]
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (fun i => v.abv (Y i)) Finset.univ_nonempty
  have hp : 0 < v.abv (Y j) := lt_of_lt_of_le (by simp [Y]) (hj 2 (Finset.mem_univ _))
  have hn := v.abv.pos_iff.mp hp
  refine ⟨(Y j)⁻¹ • Y,?_,⟨j,inv_mul_cancel₀ hn⟩,?_⟩
  · intro i
    change v.abv ((Y j)⁻¹ * Y i) ≤ 1
    rw [map_mul, map_inv₀, inv_mul_le_iff₀ hp, mul_one]
    exact hj i (Finset.mem_univ _)
  intro g
  have hns : (W.baseChange L).toProjective.Nonsingular ![g x,g y,1] :=
    (nonsingular_some ..).mpr ((W.toAffine.baseChange_nonsingular g.toAlgHom.injective x y).mpr h)
  have he : g ∘ ((Y j)⁻¹ • Y) = (g (Y j))⁻¹ • ![g x,g y,1] := by
    funext i
    fin_cases i <;> simp [Y]
  have hu : IsUnit (g (Y j))⁻¹ := (isUnit_iff_ne_zero.mpr hn).map g |>.inv
  refine ⟨he.symm ▸ (nonsingular_smul _ hu).mpr hns,?_,?_⟩
  · rw [he,Point.toAffine_smul _ hu, Point.toAffine_some hns]
    rfl
  · intro k hx hy
    have hkg (i) : k (Y i) = g (Y i) := by fin_cases i <;> simp [Y,hx,hy]
    funext i
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, hkg]

set_option maxHeartbeats 1350000 in
lemma sharp (hp : v.resPrime.val = l.val) (hl : l.val ≠ 2)
    (hg : (red W v.resPrime.val).Δ ≠ 0)
    (hker : GK L = (lineTerm D.toLayer).space.ρ.ker) :
    (l.val - 1) * exponent v ≤ v.e * l.val := by
  let : DecidableEq L := Classical.typeDecidableEq L
  choose s hs using (fun g : inertiaSub v => restrictK_surjective L g.val)
  let f := fun g => shift D (s g)
  have hf : ∀ g ≠ (1 : inertiaSub v), f g ≠ 0 := by
    intro g h
    exact shift_nontrivial D hker _ fun he => h (Subtype.ext ((hs g).symm.trans he))
  obtain ⟨u,hu⟩ := torsion_x D hker
  refine combined v hp f hf (fun i => max 1 (v.abv (u i))) (fun _ => le_max_left ..)
    (torsion_prod D v hp hl u hu) ?_
  intro a i hi g hg'
  have hδ (k : inertiaSub v) (hk : f k a = i) :
      act W (s k) (sectionPoint D a) - sectionPoint D a = D.t i :=
    (delta_eq D (s k) a).trans (congrArg D.t hk)
  have hn : D.t i ≠ 0 := fun h => hi (D.inj (h.trans (map_zero D.t).symm))
  have ha : sectionPoint D a ≠ 0 := by
    intro he
    apply hn
    rw [← hδ g hg', he, map_zero, sub_zero]
  obtain ⟨x,y,h,hY⟩ := descend_point (sectionPoint D a) ha (fixed_section D hker a)
  obtain ⟨X,hX,⟨j,hj⟩,hproj⟩ := normalize_point v h
  let m := Affine.Point.map (W' := W) (inclQbar L)
  let z := fun k : Gal(L/ℚ) => Point.toAffine (W.baseChange L) (k ∘ X)
  have hm (k : inertiaSub v) : m (z k.val) = act W (s k) (sectionPoint D a) := by
    unfold m z
    rw [(hproj k.val).2.1, ← hY, act, Affine.Point.map_some, Affine.Point.map_some,
      Affine.Point.map_some, Affine.Point.map_some]
    apply Affine.Point.some.injEq _ _ _ _ _ _ |>.mpr
    exact ⟨by have e := inclQbar_restrictK L (s k) x; rw [hs] at e; exact e,
      by have e := inclQbar_restrictK L (s k) y; rw [hs] at e; exact e⟩
  have h1 : m (z 1) = sectionPoint D a := by
    unfold z
    rw [(hproj 1).2.1]
    exact hY
  let T := z g.val - z 1
  have hT : m T = D.t i := by unfold T; rw [map_sub,hm,h1,hδ g hg']
  have hT0 : T ≠ 0 := fun e => hn (hT.symm.trans ((congrArg m e).trans (map_zero _)))
  have hx : T.xCoord = u i := by
    apply (inclQbar L).injective
    change inclQbar L T.xCoord = inclQbar L (u i)
    rw [hu,← hT]
    unfold m
    rw [Affine.Point.xCoord_map]
  obtain ⟨d,hd⟩ := model_separation v hg (g.val ∘ X) ((1 : Gal(L/ℚ)) ∘ X)
    (hproj g.val).1 (hproj 1).1
    (fun k => (inertia_preserves v g _).trans_le (hX k)) hX
    ⟨j,by simp [hj],hj⟩ T (by rfl) hT0
  refine ⟨X d, g.val (X d), hX d, (inertia_preserves v g _).trans_le (hX d), ?_, ?_⟩
  · intro k hk
    have he : m (z k.val) = m (z g.val) := by
      rw [hm,hm]
      exact sub_left_injective ((hδ k hk).trans (hδ g hg').symm)
    have he' := Affine.Point.map_injective (W' := W) (inclQbar L) he
    unfold z at he'
    rw [(hproj k.val).2.1, (hproj g.val).2.1, Affine.Point.map_some, Affine.Point.map_some] at he'
    obtain ⟨hkx,hky⟩ := Affine.Point.some.inj he'
    exact congrFun ((hproj g.val).2.2 k.val hkx hky) d
  · rw [hx] at hd
    rw [← neg_sub, map_neg_eq_map]
    exact hd

end LocalDifferent
end

-- At p ≠ ℓ work over the algebraic closure of the local field. These identities
-- for the line through (u,v) and −(x,y) include the case of a tangent.
section
open Local DivisionAux IsLocalRing WeierstrassCurve IsUltrametricDist
namespace LocalDifferent

lemma chord {F : Type} [Field F] (E : WeierstrassCurve F)
    {x y u v : F} (h : E.toAffine.Equation x y) (k : E.toAffine.Equation u v)
    (hn : ¬(u = x ∧ v = y)) :
    let m := E.toAffine.slope u x v (E.toAffine.negY x y)
    m * (u - x) = v + y + E.a₁ * x + E.a₃ ∧
    m * (v - y) = u^2 + u*x + x^2 + E.a₂ * (u+x) + E.a₄ - E.a₁*v := by
  dsimp only
  by_cases hx : u = x
  · subst u
    have hy : v ≠ y := fun he => hn ⟨rfl,he⟩
    have he := (Affine.Y_eq_of_X_eq k h rfl).resolve_left hy
    rw [Affine.slope_of_Y_ne rfl (by rwa [Affine.negY_negY])]
    have hv : E.toAffine.negY x v = y := by rw [he, Affine.negY_negY]
    rw [hv, div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]
    rw [he, Affine.negY]
    constructor <;> ring
  rw [Affine.slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx), Affine.negY]
  constructor
  · ring
  · rw [div_mul_eq_mul_div, div_eq_iff (sub_ne_zero.mpr hx)]
    rw [Affine.equation_iff] at h k
    linear_combination k - h

variable {F : Type} [NormedField F] [IsUltrametricDist F]

lemma nsub (a b : F) : ‖a-b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa only [sub_eq_add_neg, norm_neg] using norm_add_le_max a (-b)

lemma small_slope {x y u v m : F} (hx : ‖x‖ < 1) (hu : ‖u‖ = ‖x‖) (hv : ‖v‖ = ‖y‖)
    (hn : ¬(u = x ∧ v = y))
    (h : m * (u - x) = v + y + x) (k : m * (v - y) = u^2 + u*x + x^2 - v) :
    ¬ ‖m‖ < 1 := by
  intro hm
  have e : v = u^2 + u*x + x^2 - m * (v-y) := by linear_combination k
  have hle : ‖v‖ ≤ max (‖x‖^2) (‖m‖ * ‖v‖) := by
    conv_lhs => rw [e]
    apply (nsub ..).trans
    apply max_le_max
    · apply (norm_add_le_max ..).trans
      rw [norm_pow]
      exact max_le ((norm_add_le_max ..).trans (by rw [norm_pow,norm_mul,hu,sq,max_self])) le_rfl
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((nsub ..).trans (by rw [hv,max_self])) (norm_nonneg _)
  have hs : ‖v‖ ≤ ‖x‖^2 := by
    rcases le_max_iff.mp hle with h'|h'
    · exact h'
    by_contra! he
    exact (not_lt_of_ge h') (mul_lt_of_lt_one_left (lt_of_le_of_lt (sq_nonneg _) he) hm)
  have hp : 0 < ‖x‖ := by
    by_contra! hz
    have hx0 := norm_eq_zero.mp (le_antisymm hz (norm_nonneg _))
    have hu0 := norm_eq_zero.mp (hu.trans (norm_eq_zero.mpr hx0))
    rw [hx0,norm_zero,sq,zero_mul] at hs
    have hv0 := le_antisymm hs (norm_nonneg _)
    exact hn ⟨hu0.trans hx0.symm,(norm_eq_zero.mp hv0).trans (norm_eq_zero.mp (hv.symm.trans hv0)).symm⟩
  have e' : x = m*(u-x) - (v+y) := by linear_combination -h
  apply lt_irrefl ‖x‖
  conv_lhs => rw [e']
  apply lt_of_le_of_lt (nsub ..)
  apply max_lt
  · rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((nsub ..).trans
      (by rw [hu,max_self] : max ‖u‖ ‖x‖ ≤ ‖x‖)) (norm_nonneg _)) (mul_lt_of_lt_one_left hp hm)
  · apply lt_of_le_of_lt (norm_add_le_max ..)
    rw [← hv,max_self]
    exact lt_of_le_of_lt hs (by rw [sq]; exact mul_lt_of_lt_one_left hp hx)

lemma slope_norm {m a b : F} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (he : m^2 + a*m = b) : ‖m‖ ≤ 1 := by
  by_contra! hm
  have h : ‖m^2‖ ≤ max ‖b‖ ‖a*m‖ := by
    conv_lhs => rw [eq_sub_of_add_eq he]
    exact nsub ..
  rw [norm_pow, sq, norm_mul] at h
  have hp := zero_lt_one.trans hm
  exact (not_lt_of_ge h) (max_lt (hb.trans_lt (hm.trans (lt_mul_of_one_lt_left hp hm)))
    (mul_lt_mul_of_pos_right (ha.trans_lt hm) hp))

end LocalDifferent
end

-- For the nodal model, a singular point reduces to (0,0). If the difference
-- also reduced to the node, the slope would reduce to 0 or −1. The two chord
-- identities rule this out in either orientation of the chord.
section
open Local DivisionAux IsLocalRing WeierstrassCurve IsUltrametricDist
namespace LocalDifferent

variable {p : ℕ} [Fact p.Prime]

def Nodal (E : WeierstrassCurve (O p)) : Prop :=
  E.a₁ = 1 ∧ E.a₂ = 0 ∧ E.a₃ = 0 ∧ E.a₄ = 0 ∧ residue (O p) E.a₆ = 0

def Nice (E : WeierstrassCurve (O p)) : Prop := IsUnit E.Δ ∨ Nodal E

lemma nodal_zero {F : Type} [Field F] (x y : F)
    (h : y^2 + x*y = x^3) (h₁ : y = 3*x^2) (h₂ : 2*y+x = 0) : x = 0 := by
  apply sq_eq_zero_iff.mp
  linear_combination -12*h + 4*x*h₁ + (6*y+x)*h₂

lemma singular {E : WeierstrassCurve (O p)} (hee : Nice E)
    (x y u v m : O p) (hx : residue (O p) u = residue (O p) x)
    (hy : residue (O p) v = residue (O p) y)
    (he : y^2 + E.a₁*x*y + E.a₃*y = x^3 + E.a₂*x^2 + E.a₄*x + E.a₆)
    (h : m * (u - x) = v + y + E.a₁ * x + E.a₃)
    (k' : m * (v - y) = u^2 + u*x + x^2 + E.a₂ * (u+x) + E.a₄ - E.a₁*v) :
    Nodal E ∧ residue (O p) x = 0 := by
  let r := residue (O p)
  have eq := congrArg r he
  have h₁ := congrArg r k'
  have h₂ := congrArg r h
  simp only [r,map_sub,map_add,map_pow,map_mul,hx,hy,sub_self,mul_zero] at eq h₁ h₂
  change r u = r x at hx
  change r v = r y at hy
  have d : r E.a₁ * r y = 3 * r x ^ 2 + 2 * r E.a₂ * r x + r E.a₄ := by
    linear_combination h₁
  have e : 2 * r y + r E.a₁ * r x + r E.a₃ = 0 := by linear_combination -h₂
  rcases hee with hd|hn
  · have hΔ : (E.map r).Δ ≠ 0 := by rw [map_Δ]; exact (hd.map r).ne_zero
    have ht : (E.map r).toAffine.Equation (r x) (r y) :=
      (Affine.equation_iff ..).mpr eq
    have hs := (Affine.nonsingular_iff' ..).mp
      ((Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp ht)
    exact (hs.2.elim (fun w => w (sub_eq_zero.mpr d)) (fun w => w e)).elim
  refine ⟨hn,?_⟩
  obtain ⟨a,b,c,f,g⟩ := hn
  simp only [r,a,b,c,f,g,map_one,map_zero,one_mul,zero_mul,mul_zero,add_zero] at eq d e
  exact nodal_zero _ _ eq d e

lemma node_diff {E : WeierstrassCurve (O p)} (hee : Nodal E)
    (x y u v m : O p) (hx : residue (O p) x = 0) (hu : ‖(u : K p)‖ = ‖(x : K p)‖)
    (hv : ‖(v : K p)‖ = ‖(y : K p)‖)
    (hn : ¬((u : K p) = x ∧ (v : K p) = y))
    (h : m * (u - x) = v + y + E.a₁ * x + E.a₃)
    (k' : m * (v - y) = u^2 + u*x + x^2 + E.a₂ * (u+x) + E.a₄ - E.a₁*v) :
    residue (O p) (m^2 + E.a₁*m - E.a₂ - u - x) ≠ 0 := by
  obtain ⟨a,b,c,d,_⟩ := hee
  simp only [a,b,c,d,one_mul,zero_mul,add_zero,sub_zero] at h k' ⊢
  have h₁ : (m : K p) * ((u : K p) - x) = (v : K p) + y + x := congrArg Subtype.val h
  have h₂ : (m : K p) * ((v : K p) - y) = (u : K p)^2 + (u : K p)*x + (x : K p)^2 - v :=
    congrArg Subtype.val k'
  have hl : ‖(x : K p)‖ < 1 := residue_eq_zero_iff_norm.mp hx
  have hl' : ‖(u : K p)‖ < 1 := hu.trans_lt hl
  have hzu : residue (O p) u = 0 := residue_eq_zero_iff_norm.mpr hl'
  rw [map_sub,map_sub,hx,hzu,sub_zero,sub_zero,show m^2 + m = m*(m+1) by ring,map_mul]
  intro ht
  rcases mul_eq_zero.mp ht with hz|hz
  · exact small_slope hl hu hv hn h₁ h₂ (residue_eq_zero_iff_norm.mp hz)
  · have he : ‖-((m : K p)+1)‖ < 1 := by rw [norm_neg]; exact residue_eq_zero_iff_norm.mp hz
    exact small_slope hl' hu.symm hv.symm (fun e => hn ⟨e.1.symm,e.2.symm⟩)
      (by linear_combination h₁) (by linear_combination h₂) he

end LocalDifferent
end

-- Adapt the integrality argument of Ogp14Artin.Part6Division, DivisionAux.torsion_int,
-- to an arbitrary integral model. A moved torsion point reduces to a singular
-- point, while its displacement has nonsingular reduction.
section
open Local DivisionAux IsLocalRing WeierstrassCurve IsUltrametricDist
namespace LocalDifferent

variable {p l : ℕ} [Fact p.Prime] (E : WeierstrassCurve (O p))

open Polynomial in
lemma int_x (hl : ¬ p ∣ l) (P : (E.baseChange (K p)).toAffine.Point) (ht : l • P = 0) :
    ‖P.xCoord‖ ≤ 1 := by
  cases P with
  | zero => simp [Affine.Point.xCoord]
  | some x y h =>
    have he := (eval_ΨSq_eq_zero_iff_zsmul_eq_zero _ h (l : ℤ)).mpr
      (zsmul_fromAffine_eq_zero_iff.mpr ht)
    let f := E.ΨSq (l : ℤ)
    have hev : aeval x f = 0 := by
      rw [aeval_def, ← eval_map]
      unfold f
      rw [← map_ΨSq]
      exact he
    have hu : IsUnit f.leadingCoeff := by
      have hl' : IsUnit ((l : ℤ) : O p) := by rw [Int.cast_natCast]; exact unit_cast hl
      unfold f
      rw [leadingCoeff_ΨSq _ hl'.ne_zero]
      exact hl'.pow 2
    obtain ⟨u,hu⟩ := hu
    have hi := isIntegral_leadingCoeff_smul f x hev
    rw [← hu] at hi
    have hm := hi.smul (↑u⁻¹ : O p)
    rw [smul_smul, Units.inv_mul, one_smul] at hm
    exact valuation_integers.mem_of_integral hm

def OnCoords (s : GQp p)
    (f : (E.baseChange (K p)).toAffine.Point →+ (E.baseChange (K p)).toAffine.Point) : Prop :=
  ∀ x y (h : (E.baseChange (K p)).toAffine.Nonsingular x y),
    ∃ h', f (.some x y h) = .some (s x) (s y) h'

lemma residue_inert {s : GQp p} (hs : s ∈ inertia p) (x : O p)
    (hx : ‖s x‖ ≤ 1) : residue (O p) ⟨s x,hx⟩ = residue (O p) x := by
  change residue (O p) (s • x) = _
  rw [ResidueField.residue_smul,mem_inertia.mp hs]

set_option maxHeartbeats 1400000 in
lemma moved (hl : ¬ p ∣ l) (hee : Nice E) {s : GQp p} (hs : s ∈ inertia p)
    {f : (E.baseChange (K p)).toAffine.Point →+ (E.baseChange (K p)).toAffine.Point}
    (hf : OnCoords E s f) (P : (E.baseChange (K p)).toAffine.Point)
    (ht : l • P = 0) (hn : f P ≠ P) :
    ‖P.xCoord‖ < 1 ∧ ¬ ‖(f P - P).xCoord‖ < 1 := by
  have hd : ‖(f P - P).xCoord‖ ≤ 1 := int_x E hl (f P - P) (by
    exact (map_sub (nsmulAddMonoidHom l) (f P) P).trans (by
      change l • f P - l • P = 0
      rw [← map_nsmul,ht,map_zero,sub_zero]))
  cases P with
  | zero => exact (hn (map_zero _)).elim
  | some x y h =>
    obtain ⟨h',he⟩ := hf x y h
    have hne : ¬(s x = x ∧ s y = y) := fun e =>
      hn (he.trans ((Affine.Point.some.injEq ..).mpr e))
    have hneg : ¬(s x = x ∧ s y = (E.baseChange (K p)).toAffine.negY x
        ((E.baseChange (K p)).toAffine.negY x y)) := by rwa [Affine.negY_negY]
    rw [he,sub_eq_add_neg,Affine.Point.neg_some,Affine.Point.add_some hneg] at hd ⊢
    let m := (E.baseChange (K p)).toAffine.slope (s x) x (s y)
      ((E.baseChange (K p)).toAffine.negY x y)
    have hx : ‖x‖ ≤ 1 := int_x E hl (.some x y h) ht
    let : WeierstrassCurve.IsIntegral (NormedField.valuation (K := K p)).valuationSubring (E.baseChange (K p)).toAffine := ⟨⟨E,rfl⟩⟩
    have hy : ‖y‖ ≤ 1 := Affine.valuation_y_le_one_of_valuation_x_le_one
      (NormedField.valuation (K := K p)) h.1 hx
    let X : O p := ⟨x,hx⟩
    let Y : O p := ⟨y,hy⟩
    let U : O p := ⟨s x,(norm_gqp_apply s x).trans_le hx⟩
    let V : O p := ⟨s y,(norm_gqp_apply s y).trans_le hy⟩
    let Z : O p := ⟨m^2 + (E.a₁ : K p)*m - E.a₂ - s x - x,hd⟩
    have hm : ‖m‖ ≤ 1 := slope_norm (norm_coe_le_one E.a₁)
      (norm_coe_le_one (Z+X+U+E.a₂)) (by
        change m^2 + _ = m^2 + (E.a₁ : K p)*m - E.a₂ - s x - x + x + s x + E.a₂
        ring)
    let M : O p := ⟨m,hm⟩
    have H := chord (E.baseChange (K p)) h.1 h'.1 hne
    have h₁ : M * (U-X) = V + Y + E.a₁ * X + E.a₃ := Subtype.ext H.1
    have h₂ : M * (V-Y) = U^2 + U*X + X^2 + E.a₂ * (U+X) + E.a₄ - E.a₁*V :=
      Subtype.ext H.2
    obtain ⟨hh,hz⟩ := singular hee X Y U V M (residue_inert hs X U.2) (residue_inert hs Y V.2)
      (Subtype.ext ((Affine.equation_iff ..).mp h.1)) h₁ h₂
    exact ⟨residue_eq_zero_iff_norm.mp hz,fun hl' =>
      node_diff hh X Y U V M hz (norm_gqp_apply s _) (norm_gqp_apply s _) hne h₁ h₂
        (residue_eq_zero_iff_norm.mpr hl')⟩

end LocalDifferent
end

-- For integral j choose an integral root of c₄³ − jΔ in one of two families.
-- The first family avoids a common zero of c₄ and Δ in residue characteristic 3.
-- For nonintegral j lift a root near 1 to solve b + 432 b² = −1/j.
section
open Local DivisionAux IsLocalRing WeierstrassCurve IsUltrametricDist
namespace LocalDifferent

variable {p : ℕ} [Fact p.Prime]

open Polynomial in
lemma solve_integral (j : O p) :
    ∃ E : WeierstrassCurve (O p), IsUnit E.Δ ∧ E.c₄^3 = j * E.Δ := by
  let r := residue (O p)
  by_cases h : (3 : k p) = 0
  · let f : (O p)[X] := (Polynomial.X^4 - C 48)^3 - C j * (Polynomial.X^4 - C 64)
    have hm : f.Monic := by unfold f; monicity!
    have hd : f.natDegree = 12 := by unfold f; compute_degree!
    obtain ⟨a,ha⟩ := (splits_of_monic hm).exists_eval_eq_zero
      (by rw [degree_eq_natDegree hm.ne_zero,hd]; norm_num)
    simp only [f,eval_sub,eval_mul,eval_C,eval_pow,eval_X,sub_eq_zero] at ha
    let E : WeierstrassCurve (O p) := ⟨a,0,0,1,0⟩
    have hd' : E.Δ = a^4 - 64 := by simp [E,Δ,b₂,b₄,b₆,b₈]; ring
    have hc : E.c₄ = a^4 - 48 := by simp [E,c₄,b₂,b₄]; ring
    refine ⟨E,?_,by rw [hc,hd']; exact ha⟩
    rw [hd',← residue_ne_zero_iff_isUnit]
    intro hz
    have h₁ := congrArg r ha
    change r (a^4 - 64) = 0 at hz
    rw [map_pow,map_mul,hz,mul_zero,pow_eq_zero_iff (by decide : 3 ≠ 0)] at h₁
    simp only [map_sub,map_pow,map_ofNat] at hz h₁
    exact one_ne_zero (α := k p) (by linear_combination h₁ - hz - 5*h)
  · let f : (O p)[X] := (Polynomial.X^4 - C 24 * Polynomial.X)^3 - C j * (Polynomial.X^3 - C 27)
    have hm : f.Monic := by unfold f; monicity!
    have hd : f.natDegree = 12 := by unfold f; compute_degree!
    obtain ⟨a,ha⟩ := (splits_of_monic hm).exists_eval_eq_zero
      (by rw [degree_eq_natDegree hm.ne_zero,hd]; norm_num)
    simp only [f,eval_sub,eval_mul,eval_C,eval_pow,eval_X,sub_eq_zero] at ha
    let E : WeierstrassCurve (O p) := ⟨a,0,1,0,0⟩
    have hd' : E.Δ = a^3 - 27 := by simp [E,Δ,b₂,b₄,b₆,b₈]; ring
    have hc : E.c₄ = a^4 - 24*a := by simp [E,c₄,b₂,b₄]; ring
    refine ⟨E,?_,by rw [hc,hd']; exact ha⟩
    rw [hd',← residue_ne_zero_iff_isUnit]
    intro hz
    have h₁ := congrArg r ha
    change r (a^3 - 27) = 0 at hz
    rw [map_pow,map_mul,hz,mul_zero,pow_eq_zero_iff (by decide : 3 ≠ 0)] at h₁
    simp only [map_sub,map_pow,map_mul,map_ofNat] at hz h₁
    have he : 3 * r a = 0 := by linear_combination h₁ - r a * hz
    have ha0 := (mul_eq_zero.mp he).resolve_left h
    exact (pow_ne_zero 3 h) (by rw [ha0] at hz; linear_combination -hz)

open Polynomial in
lemma solve_small (z : O p) (hz : residue (O p) z = 0) :
    ∃ b : O p, residue (O p) b = 0 ∧ b + 432*b^2 = z := by
  let f : (O p)[X] := Polynomial.X^2 - Polynomial.X - C (432*z)
  have hm : f.Monic := by unfold f; monicity!
  obtain ⟨w,hw,hwe⟩ := exists_lift_of_monic hm 1 (by
    rw [← residue_eq_zero_iff]
    simp [f,hz])
  rw [← residue_eq_zero_iff,map_sub,map_one,sub_eq_zero] at hwe
  simp only [f,eval_sub,eval_C,eval_pow,eval_X,sub_eq_zero] at hw
  have hu : IsUnit w := by rw [← residue_ne_zero_iff_isUnit,hwe]; exact one_ne_zero
  obtain ⟨u,rfl⟩ := hu
  let b := z * (↑u⁻¹ : O p)
  have he : b * (u : O p) = z := by unfold b; rw [mul_assoc,Units.inv_mul,mul_one]
  have h : (u : O p) = 1 + 432*b := by
    apply mul_right_cancel₀ u.ne_zero
    linear_combination hw - 432 * he
  exact ⟨b,by simp [b,hz], by linear_combination he - b*h⟩

end LocalDifferent
end

-- Equal j-invariants give a change of variables. The subgroup fixing its
-- four coefficients has finite index independent of the torsion prime.
section
open Local DivisionAux IsLocalRing WeierstrassCurve IsUltrametricDist
namespace LocalDifferent

variable {p : ℕ} [Fact p.Prime]

lemma nice_exists (j : K p) :
    ∃ E : WeierstrassCurve (O p), Nice E ∧ E.Δ ≠ 0 ∧
      (E.c₄ : K p)^3 = j * (E.Δ : K p) := by
  let i := algebraMap (O p) (K p)
  rcases le_or_gt ‖j‖ 1 with hj|hj
  · obtain ⟨E,h,h'⟩ := solve_integral (p := p) ⟨j,hj⟩
    refine ⟨E,.inl h,h.ne_zero,?_⟩
    have he := congrArg i h'
    rw [map_mul,map_pow] at he
    exact he
  · have hn : j ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hj)
    have h : ‖-j⁻¹‖ < 1 := by rw [norm_neg,norm_inv]; exact inv_lt_one_of_one_lt₀ hj
    let z : O p := ⟨-j⁻¹,h.le⟩
    obtain ⟨b,hb,he⟩ := solve_small z (residue_eq_zero_iff_norm.mpr h)
    let E : WeierstrassCurve (O p) := ⟨1,0,0,0,b⟩
    have hd : E.Δ = -z := by rw [← he]; simp [E,Δ,b₂,b₄,b₆,b₈]; ring
    have hc : E.c₄ = 1 := by simp [E,c₄,b₂,b₄]
    have hδ : i E.Δ = j⁻¹ := by rw [hd,map_neg]; exact neg_neg _
    refine ⟨E,.inr ⟨rfl,rfl,rfl,rfl,hb⟩,?_,?_⟩
    · exact fun hz => inv_ne_zero hn (hδ.symm.trans ((congrArg i hz).trans (map_zero _)))
    · change i E.c₄ ^ 3 = j * i E.Δ
      rw [hc,map_one,one_pow,hδ,mul_inv_cancel₀ hn]

lemma model (W : WeierstrassCurve (K p)) [W.IsElliptic] :
    ∃ E : WeierstrassCurve (O p), Nice E ∧
      ∃ C : VariableChange (K p), C • W = E.baseChange (K p) := by
  obtain ⟨E,he,hδ,hc⟩ := nice_exists W.j
  let F := E.baseChange (K p)
  have : F.IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    rw [show F = E.map (algebraMap (O p) (K p)) from rfl, map_Δ]
    exact fun h => hδ (Subtype.ext h)
  refine ⟨E,he,exists_variableChange_of_j_eq W F ?_⟩
  change W.j = (↑F.Δ'⁻¹ : K p) * F.c₄^3
  have hk : F.c₄^3 = W.j * (↑F.Δ' : K p) := by
    rw [coe_Δ']
    unfold F baseChange
    rw [map_c₄,map_Δ]
    exact hc
  rw [hk,mul_comm W.j,← mul_assoc,Units.inv_mul,one_mul]

def Fixes (s : GQp p) (C : VariableChange (K p)) : Prop :=
  s C.u = C.u ∧ s C.r = C.r ∧ s C.s = C.s ∧ s C.t = C.t

lemma fixes_exists (C : VariableChange (K p)) :
    ∃ H : Subgroup (GQp p), 0 < H.relIndex (inertia p) ∧ ∀ s ∈ H, Fixes s C := by
  let S : Set (K p) := {↑C.u,C.r,C.s,C.t}
  let F := IntermediateField.adjoin ℚ_[p] S
  have : Finite S := by unfold S; infer_instance
  have : FiniteDimensional ℚ_[p] F :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have := QuotientGroup.discreteTopology F.fixingSubgroup_isOpen
  have : Finite (GQp p ⧸ F.fixingSubgroup) := finite_of_compact_of_discrete
  have : F.fixingSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : F.fixingSubgroup.IsFiniteRelIndex (inertia p) :=
    Subgroup.isFiniteRelIndex_of_finiteIndex
  refine ⟨F.fixingSubgroup,Subgroup.relIndex_pos,?_⟩
  intro s hs
  have h (x : K p) (hx : x ∈ S) := (F.mem_fixingSubgroup_iff s).mp hs x
    (IntermediateField.subset_adjoin _ _ hx)
  exact ⟨h _ (by simp [S]),h _ (by simp [S]),h _ (by simp [S]),h _ (by simp [S])⟩

end LocalDifferent
end

-- Transport inertia through the change of variables. Applying the displacement
-- operator twice gives zero by the two opposite inequalities in moved.
section
open Local DivisionAux IsLocalRing WeierstrassCurve IsUltrametricDist
namespace LocalDifferent

variable {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve ℤ)

set_option maxHeartbeats 650000 in
open WeierstrassCurve.Affine in
lemma transport (E : WeierstrassCurve (K p)) (C : VariableChange (K p))
    (he : C • (W.baseChange (K p)) = E) (s : GQp p) (hs : Fixes s C) :
    ∃ e : E.toAffine.Point ≃+ (W.baseChange (K p)).toAffine.Point,
      ∀ x y (h : E.toAffine.Nonsingular x y), ∃ h',
        extend (A := K p) (B := K p) W s.toRingHom (e (.some x y h)) = e (.some (s x) (s y) h') := by
  subst E
  refine ⟨Point.addEquivVariableChange _ C,?_⟩
  intro x y h
  obtain ⟨hu,hr,hs',ht⟩ := hs
  have h₁ := (variableChange_nonsingular _ C x y).mpr h
  have h₂ := (extend_ns W s.toRingHom _ _).mpr h₁
  have hx : s.toRingHom ((C.u : K p)^2*x+C.r) = (C.u : K p)^2*s x+C.r := by
    change s _ = _
    rw [map_add,map_mul,map_pow,hu,hr]
  have hy : s.toRingHom ((C.u : K p)^3*y + (C.u : K p)^2*C.s*x+C.t) =
      (C.u : K p)^3*s y + (C.u : K p)^2*C.s*s x+C.t := by
    change s _ = _
    simp only [map_add,map_mul,map_pow,hu,hs',ht]
  rw [hx,hy] at h₂
  refine ⟨(variableChange_nonsingular _ C (s x) (s y)).mp h₂,?_⟩
  rw [Point.coe_addEquivVariableChange,Point.equivVariableChange_some,
    Point.equivVariableChange_some]
  exact (Point.some.injEq ..).mpr ⟨hx,hy⟩

lemma local_action (ι : qbar →+* K p) (s : GQp p) (u : Geo W) :
    extend W ι (act W (resQ ι s) u) = extend (A := K p) (B := K p) W s.toRingHom (extend W ι u) := by
  cases u with
  | zero => rfl
  | some x y h =>
    apply (Affine.Point.some.injEq ..).mpr
    exact ⟨resQ_apply ι s x,resQ_apply ι s y⟩

set_option maxHeartbeats 750000 in
lemma unipotent_model {E : WeierstrassCurve (O p)} (hee : Nice E)
    {C : VariableChange (K p)} (he : C • (W.baseChange (K p)) = E.baseChange (K p))
    {s : GQp p} (hs : Fixes s C) (hi : s ∈ inertia p)
    {l : ℕ} (hl : ¬ p ∣ l) (P : (W.baseChange (K p)).toAffine.Point) (ht : l • P = 0) :
    let g : (W.baseChange (K p)).toAffine.Point →+ (W.baseChange (K p)).toAffine.Point :=
      extend (A := K p) (B := K p) W s.toRingHom
    g (g P - P) = g P - P := by
  obtain ⟨e,he'⟩ := transport W _ C he s hs
  let g : (W.baseChange (K p)).toAffine.Point →+ (W.baseChange (K p)).toAffine.Point :=
      extend (A := K p) (B := K p) W s.toRingHom
  let f := e.symm.toAddMonoidHom.comp (g.comp e.toAddMonoidHom)
  have hf : OnCoords E s f := by
    intro x y h
    obtain ⟨h',hh⟩ := he' x y h
    exact ⟨h',e.symm_apply_eq.mpr hh⟩
  let X := e.symm P
  have ht' : l • X = 0 := by unfold X; rw [← map_nsmul,ht,map_zero]
  have h : f (f X - X) = f X - X := by
    by_cases hx : f X = X
    · rw [hx,sub_self,map_zero]
    by_contra hn
    have hd : l • (f X - X) = 0 := by
      refine (map_sub (nsmulAddMonoidHom l) (f X) X).trans ?_
      change l • f X - l • X = 0
      rw [← map_nsmul,ht',map_zero,sub_zero]
    exact (moved E hl hee hi hf X ht' hx).2 (moved E hl hee hi hf _ hd hn).1
  have eq (Y) : e (f Y) = g (e Y) := e.apply_symm_apply _
  apply_fun e at h
  rw [eq,map_sub,eq,show e X = P from e.apply_symm_apply _] at h
  exact h

end LocalDifferent
end

-- Take the maximum of the finitely many bad-place indices and absorb the
-- remaining factor ℓ^(1/(ℓ−1)) into the constant.
variable {W : WeierstrassCurve ℤ} [(Rational W).IsElliptic]
    (P : Fin 6 → (Curve W).Point) (D : Family P)

open LocalDifferent

theorem from_local_estimates (A N : ℕ)
    (hbad : ∀ l : Nat.Primes, N ≤ l.val → ∀ p : Nat.Primes,
      p.val ≠ l.val → p.val ∣ W.Δ.natAbs →
      ∀ ι : EmbP p, PotentiallyUnipotent A p ι (D l).toLayer)
    (hgood : ∀ l : Nat.Primes, N ≤ l.val → (red W l.val).Δ ≠ 0 →
      letI : Fact l.val.Prime := ⟨l.property⟩
      let S := (lineTerm (D l).toLayer).space
      ∀ (L : IntermediateField ℚ ℂ) [NumberField L] [IsGalois ℚ L],
        GK L = S.ρ.ker → ∀ v : FinPlace L, v.resPrime.val = l.val →
        (l.val - 1) * exponent v ≤ v.e * l.val) :
    ∃ b N : ℕ, 0 < b ∧ ∀ l : Nat.Primes, N ≤ l.val →
      letI : Fact l.val.Prime := ⟨l.property⟩
      let S := (lineTerm (D l).toLayer).space
      ∀ (L : IntermediateField ℚ ℂ) [NumberField L] [IsGalois ℚ L],
        GK L = S.ρ.ker →
        (NumberField.discr L).natAbs ≤ (l.val * b) ^ Module.finrank ℚ L := by
  have hd : W.Δ ≠ 0 := by
    have he := (Rational W).isUnit_Δ.ne_zero
    rw [Rational, WeierstrassCurve.map_Δ] at he
    exact fun h => he (by rw [h, map_zero])
  have hc := Int.natAbs_pos.mpr hd
  refine ⟨2 * W.Δ.natAbs ^ (A+1), max N (W.Δ.natAbs+1), by positivity, ?_⟩
  intro l hl
  have hlN := (max_le_iff.mp hl).1
  have hg : (red W l.val).Δ ≠ 0 := by
    change (W.map (Int.castRingHom (ZMod l.val))).Δ ≠ 0
    rw [WeierstrassCurve.map_Δ]
    change (W.Δ : ZMod l.val) ≠ 0
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro h
    have hle := Nat.le_of_dvd hc (show l.val ∣ W.Δ.natAbs by
      simpa using Int.natAbs_dvd_natAbs.mpr h)
    exact (Nat.not_succ_le_self _) (le_trans (max_le_iff.mp hl).2 hle)
  intro _ L _ _ hker
  exact assemble _ _ _ l.property hc (hgood l hlN hg L hker)
    (fun v hv h => bad P D L hker v hv A (hbad l hlN v.resPrime hv h))
    (away P D L hker)

open Local DivisionAux in
lemma potential_at (p : Nat.Primes) :
    ∃ a : ℕ, ∀ l : Nat.Primes, p.val ≠ l.val →
      ∀ ι : EmbP p, PotentiallyUnipotent a p ι (D l).toLayer := by
  have : (W.baseChange (K p.val)).IsElliptic := elliptic
  obtain ⟨E,he,C,hC⟩ := LocalDifferent.model (W.baseChange (K p.val))
  obtain ⟨H,hh,hH⟩ := fixes_exists C
  refine ⟨H.relIndex (inertia p.val),?_⟩
  intro l hne ι
  have hl : ¬ p.val ∣ l.val := fun hd =>
    hne ((Nat.prime_dvd_prime_iff_eq p.property l.property).mp hd)
  refine ⟨H,hh,le_rfl,?_⟩
  intro s hs hi x
  have ht : l.val • extend W ι ((D l).t x) = 0 := by
    rw [← map_nsmul, ((D l).torsion _).mp ⟨x,rfl⟩,map_zero]
  apply (D l).inj
  apply extend_inj W ι
  rw [← (D l).onTorsion,local_action,map_sub,← (D l).onTorsion,map_sub,local_action]
  exact unipotent_model W he hC (hH s hs) hi hl _ ht

/-- Root discriminant upstairs, with an integral multiplier to absorb the
bounded bad-place factors and the factor l raised to 1/(l-1). -/
theorem normal_different :
    ∃ b N : ℕ, 0 < b ∧ ∀ l : Nat.Primes, N ≤ l.val →
      letI : Fact l.val.Prime := ⟨l.property⟩
      let S := (lineTerm (D l).toLayer).space
      ∀ (L : IntermediateField ℚ ℂ) [NumberField L] [IsGalois ℚ L],
        GK L = S.ρ.ker →
        (NumberField.discr L).natAbs ≤ (l.val * b) ^ Module.finrank ℚ L := by
  choose a ha using potential_at P D
  let B (n : ℕ) := if h : n.Prime then a ⟨n,h⟩ else 0
  refine from_local_estimates P D (W.Δ.natAbs.primeFactors.sup B) 3 ?_ ?_
  · intro l _ p hne hd ι
    have hz : W.Δ ≠ 0 := by
      have he := (Rational W).isUnit_Δ.ne_zero
      rw [Rational, WeierstrassCurve.map_Δ] at he
      exact fun h => he (by rw [h,map_zero])
    have hp : p.val ∈ W.Δ.natAbs.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨p.property,hd,Int.natAbs_ne_zero.mpr hz⟩
    obtain ⟨H,hh,hA,hH⟩ := ha p l hne ι
    have he : B p.val = a p := by unfold B; rw [dite_eq_left p.property]; rfl
    exact ⟨H,hh,hA.trans (he ▸ Finset.le_sup (f := B) hp),hH⟩
  · intro l hl hg _ L _ _ hker v hp
    apply LocalDifferent.sharp (D l) v hp (by omega) _ hker
    have he : v.resPrime = l := Subtype.ext hp
    rw [he]
    exact hg

theorem descend_height (S : Space) (l b : ℕ) (hl : 0 < l) (hb : 0 < b)
    (hn : ∀ (L : IntermediateField ℚ ℂ) [NumberField L] [IsGalois ℚ L],
        GK L = S.ρ.ker →
        (NumberField.discr L).natAbs ≤ (l * b) ^ Module.finrank ℚ L)
    (K : IntermediateField ℚ ℂ) [NumberField K] (hK : S.ρ.ker ≤ GK K) :
    height (nf K) ≤ deg (nf K) * (Real.log l + Real.log b) := by
  obtain ⟨L,hL,hker⟩ := exists_GK_eq S.ρ.ker (S.lc {1})
  have : IsGalois ℚ L := (normal_GK_iff L).mp (by rw [hker]; infer_instance)
  have hKL : K ≤ L := (GK_le_iff L K).mp (hker.le.trans hK)
  let := incAlg hKL
  have hd := DiscProof.descend K L (l*b) (hn L hker)
  have h := Real.log_le_log (Nat.cast_pos (α := ℝ) |>.mpr
      (Int.natAbs_pos.mpr (NumberField.discr_ne_zero K))) (Nat.cast_le.mpr hd)
  rw [Nat.cast_natAbs, Int.cast_abs, Nat.cast_pow, Nat.cast_mul, Real.log_pow,
    Real.log_mul (by positivity) (by positivity)] at h
  exact h

end SixFields
