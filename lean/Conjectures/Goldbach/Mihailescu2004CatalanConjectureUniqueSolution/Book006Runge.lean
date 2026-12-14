import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book005Mihailescu

-- Catalan.Runge.Definitions
section
open scoped BigOperators Classical
open NumberField
noncomputable section
namespace Catalan.Runge

abbrev D (q k : ℕ) : ℕ := casselsDenExp q k

def binomRat (a : ℚ) (k : ℕ) : ℚ :=
  (∏ j ∈ Finset.range k, (a - (j : ℚ))) / (Nat.factorial k : ℚ)

def errorBound (q m : ℕ) (X : ℝ) : ℝ :=
  ((q : ℝ) ^ D q m * ((2 * m).choose (m + 1) : ℝ)) /
    ((1 - X⁻¹) ^ (2 * m + 1) * X)

section Cyclotomic
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

local instance definitionsGalFintype : Fintype (G p K) := Fintype.ofFinite _

def EvenCoefficients (Theta : R p K) : Prop :=
  ∀ g : G p K, Theta.coeff (ι p K * g) = Theta.coeff g

def rungeCoeff (q : ℕ) (Theta : R p K) (k : ℕ) : K :=
  ∑ f : G p K → Fin (k + 1),
    if (∑ g : G p K, (f g).val) = k then
      ∏ g : G p K,
        (algebraMap ℚ K (binomRat ((Theta.coeff g : ℚ) / (q : ℚ)) (f g).val) *
          (-g (ζ p K)) ^ (f g).val)
    else 0

def rungeApprox (q : ℕ) (Theta : R p K) (m : ℕ) (x : ℤ) : K :=
  (q : K) ^ D q m *
    ∑ k ∈ Finset.range (m + 1), rungeCoeff p K q Theta k * (x : K) ^ (m - k)

end Cyclotomic
end Catalan.Runge
end
end


-- Catalan.Runge.Reduction
section
noncomputable section
namespace Catalan.Runge

variable (p : ℕ) (K : Type*) [Field K] [NumberField K]

def reduceFull (q : ℕ) : R p K →+* MonoidAlgebra (ZMod q) (G p K) :=
  MonoidAlgebra.mapRingHom (G p K) (Int.castRingHom (ZMod q))

lemma reduceFull_eq_zero_iff (q : ℕ) (Theta : R p K) :
    reduceFull p K q Theta = 0 ↔ ∀ g : G p K, (q : ℤ) ∣ Theta.coeff g := by
  constructor
  · intro h g
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (Theta.coeff g) q).mp
    have hc := congrArg (fun A : MonoidAlgebra (ZMod q) (G p K) => A.coeff g) h
    simpa only [reduceFull, MonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.coeff_zero,
      Int.coe_castRingHom, Finsupp.zero_apply] using hc
  · intro h
    apply MonoidAlgebra.coeff_injective
    apply Finsupp.ext
    intro g
    simpa only [reduceFull, MonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.coeff_zero,
      Int.coe_castRingHom, Finsupp.zero_apply] using (ZMod.intCast_zmod_eq_zero_iff_dvd (Theta.coeff g) q).mpr (h g)

end Catalan.Runge
end
end


-- Catalan.Runge.BoundedLift
section
open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan.Runge

variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

local instance boundedLiftGalFintype : Fintype (G p K) := Fintype.ofFinite _

lemma exists_bounded_even_lift (q : ℕ) (hq : q.Prime) (Theta : R p K)
    (he : ∀ g : G p K,
      (Theta.coeff (ι p K * g) : ZMod q) = (Theta.coeff g : ZMod q))
    (hw : (weight p K Theta : ZMod q) = 0) (hne : reduceFull p K q Theta ≠ 0) :
    ∃ (Psi : R p K) (m : ℕ),
      (∀ g, 0 ≤ Psi.coeff g) ∧ EvenCoefficients p K Psi ∧
      0 < m ∧ 2 * m ≤ p - 1 ∧ weight p K Psi = (m * q : ℕ) ∧
      reduceFull p K q Psi ≠ 0 ∧
      (reduceFull p K q Psi = reduceFull p K q Theta ∨
        reduceFull p K q Psi = -reduceFull p K q Theta) := by
  classical
  have instNeZeroQ : NeZero q := ⟨hq.ne_zero⟩
  let make (t : G p K → ℕ) : R p K := MonoidAlgebra.ofCoeff
    (Finsupp.onFinset Finset.univ (fun g => (t g : ℤ)) (fun _ _ => Finset.mem_univ _))
  have hcoeff (t : G p K → ℕ) (g : G p K) : (make t).coeff g = (t g : ℤ) := rfl
  have hweight (t : G p K → ℕ) : weight p K (make t) = ((∑ g, t g : ℕ) : ℤ) := by
    rw [weight_eq_sum]
    simp only [hcoeff, Nat.cast_sum]
  let n : G p K → ℕ := fun g => (Theta.coeff g : ZMod q).val
  let n' : G p K → ℕ := fun g => q - n g
  let N : ℕ := ∑ g : G p K, n g
  let N' : ℕ := ∑ g : G p K, n' g
  have hlt (g : G p K) : n g < q := ZMod.val_lt (Theta.coeff g : ZMod q)
  have hncast (g : G p K) : (n g : ZMod q) = (Theta.coeff g : ZMod q) :=
    ZMod.natCast_zmod_val _
  have hn'cast (g : G p K) : (n' g : ZMod q) = -(Theta.coeff g : ZMod q) := by
    simp only [n', Nat.cast_sub (hlt g).le, ZMod.natCast_self, zero_sub, hncast]
  have he0 (g : G p K) : n (ι p K * g) = n g := congrArg ZMod.val (he g)
  have he1 (g : G p K) : n' (ι p K * g) = n' g := by
    dsimp only [n']
    rw [he0]
  have hred0 : reduceFull p K q (make n) = reduceFull p K q Theta := by
    apply MonoidAlgebra.coeff_injective
    apply Finsupp.ext
    intro g
    simp only [reduceFull, MonoidAlgebra.coeff_mapRingHom, Int.coe_castRingHom,
      hcoeff, Int.cast_natCast]
    exact hncast g
  have hred1 : reduceFull p K q (make n') = -reduceFull p K q Theta := by
    apply MonoidAlgebra.coeff_injective
    apply Finsupp.ext
    intro g
    simp only [reduceFull, MonoidAlgebra.coeff_mapRingHom, Int.coe_castRingHom,
      hcoeff, Int.cast_natCast, MonoidAlgebra.coeff_neg, Finsupp.neg_apply]
    exact hn'cast g
  have hw0 : (N : ZMod q) = 0 := by
    have heq : (N : ZMod q) = (weight p K Theta : ZMod q) := by
      simp only [N, Nat.cast_sum, weight_eq_sum, Int.cast_sum]
      apply Finset.sum_congr rfl
      intro g hg
      exact hncast g
    exact heq.trans hw
  have hd0 : q ∣ N := (ZMod.natCast_eq_zero_iff N q).mp hw0
  have hcard : Fintype.card (G p K) = p - 1 := by
    rw [← Nat.card_eq_fintype_card, UnitModule.cyclotomicGal_card p K]
  have htotal : N + N' = q * (p - 1) := by
    change (∑ g : G p K, n g) + (∑ g : G p K, (q - n g)) = _
    rw [← Finset.sum_add_distrib]
    have heq (g : G p K) : n g + (q - n g) = q := Nat.add_sub_of_le (hlt g).le
    simp only [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    exact Nat.mul_comm _ _
  have hd1 : q ∣ N' := by
    have hsum : q ∣ N + N' := by rw [htotal]; exact dvd_mul_right q (p - 1)
    exact (Nat.dvd_add_right hd0).mp hsum
  obtain ⟨t, hte, htd, hsmall, htr, hsign⟩ :
      ∃ t : G p K → ℕ, (∀ g, t (ι p K * g) = t g) ∧
        q ∣ (∑ g, t g) ∧ 2 * (∑ g, t g) ≤ q * (p - 1) ∧
        reduceFull p K q (make t) ≠ 0 ∧
        (reduceFull p K q (make t) = reduceFull p K q Theta ∨
          reduceFull p K q (make t) = -reduceFull p K q Theta) := by
    by_cases hs : N ≤ N'
    · refine ⟨n, he0, hd0, ?_, ?_, Or.inl hred0⟩
      · change 2 * N ≤ q * (p - 1)
        omega
      · rwa [hred0]
    · refine ⟨n', he1, hd1, ?_, ?_, Or.inr hred1⟩
      · change 2 * N' ≤ q * (p - 1)
        omega
      · rw [hred1]
        exact neg_ne_zero.mpr hne
  have htpos : 0 < ∑ g : G p K, t g := by
    by_contra ht
    have hzsum : (∑ g : G p K, t g) = 0 := Nat.eq_zero_of_not_pos ht
    have hzero (g : G p K) : t g = 0 := by
      have hle : t g ≤ ∑ j : G p K, t j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
      omega
    have hmzero : make t = 0 := by
      apply MonoidAlgebra.coeff_injective
      apply Finsupp.ext
      intro g
      simp only [hcoeff, hzero, Nat.cast_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    apply htr
    rw [hmzero, map_zero]
  obtain ⟨m, hmul⟩ := htd
  have hmpos : 0 < m := by
    rw [hmul] at htpos
    exact Nat.pos_of_mul_pos_left htpos
  have hmbound : 2 * m ≤ p - 1 := by
    have hmulbound : q * (2 * m) ≤ q * (p - 1) := by
      calc
        q * (2 * m) = 2 * (q * m) := by ring
        _ = 2 * (∑ g : G p K, t g) := by rw [hmul]
        _ ≤ q * (p - 1) := hsmall
    exact Nat.le_of_mul_le_mul_left hmulbound hq.pos
  refine ⟨make t, m, ?_, ?_, hmpos, hmbound, ?_, htr, hsign⟩
  · intro g
    rw [hcoeff]
    exact Int.natCast_nonneg _
  · intro g
    rw [hcoeff, hcoeff, hte]
  · rw [hweight, hmul, Nat.mul_comm q m]

end Catalan.Runge
end
end


-- Catalan.Runge.BinomialSeries
section
open scoped BigOperators
noncomputable section
namespace Catalan.Runge

lemma binomRat_eq_choose (a : ℚ) (k : ℕ) : binomRat a k = Ring.choose a k := by
  unfold binomRat
  rw [Ring.choose_eq_smul]
  have hs : (descPochhammer ℤ k).smeval a =
      (descPochhammer ℚ k).eval a := by
    rw [← Polynomial.eval₂_smulOneHom_eq_smeval]
    have he : (RingHom.smulOneHom : ℤ →+* ℚ) = Int.castRingHom ℚ := Subsingleton.elim _ _
    rw [he, ← descPochhammer_map (Int.castRingHom ℚ), Polynomial.eval_map]
  rw [hs, descPochhammer_eval_eq_prod_range]
  simp [smul_eq_mul, mul_comm, div_eq_mul_inv]

lemma hasSum_binomRat_mul_pow (a : ℚ) (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => (binomRat a k : ℂ) * z ^ k) ((1 + z) ^ (a : ℂ)) := by
  have hz' : z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball]
    simpa only [edist_zero_right, ← ofReal_norm, ENNReal.ofReal_one] using
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hz
  have hs := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero
    (a := (a : ℂ))).hasSum hz'
  have hterm (n : ℕ) :
      (binomialSeries ℂ (a : ℂ) n) (fun _ : Fin n => z) =
        (binomRat a n : ℂ) * z ^ n := by
    rw [binomialSeries_apply, List.prod_ofFn, Finset.prod_const, Finset.card_fin]
    have hchoose : Ring.choose (a : ℂ) n = ((Ring.choose a n : ℚ) : ℂ) := by
      simpa using (Ring.map_choose (algebraMap ℚ ℂ) a n).symm
    rw [hchoose]
    simp [binomRat_eq_choose]
  simpa only [hterm, zero_add] using hs

end Catalan.Runge
end
end


-- Catalan.Runge.ProductCoefficients
section
open scoped BigOperators Classical
open NumberField
noncomputable section
namespace Catalan.Runge

lemma sum_bounded_eq_piAntidiag
    {ι R : Type*} [Fintype ι] [AddCommMonoid R] (k : ℕ) (F : (ι → ℕ) → R) :
    (∑ f : ι → Fin (k + 1), if (∑ i, (f i).val) = k then F (fun i => (f i).val) else 0) =
      ∑ f ∈ Finset.piAntidiag Finset.univ k, F f := by
  classical
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun f _ i => (f i).val)
  · intro f hf
    rw [Finset.mem_filter] at hf
    exact Finset.mem_piAntidiag.mpr ⟨hf.2, fun _ _ => Finset.mem_univ _⟩
  · intro f hf g hg h
    funext i
    apply Fin.ext
    exact congr_fun h i
  · intro f hf
    have hsum := (Finset.mem_piAntidiag.mp hf).1
    have hle (i : ι) : f i ≤ k := by
      calc
        f i ≤ ∑ j, f j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        _ = k := hsum
    let b : ι → Fin (k + 1) := fun i => ⟨f i, Nat.lt_succ_of_le (hle i)⟩
    refine ⟨b, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum⟩
  · intro f hf
    rfl

def binomialProductCoeff (ι : Type*) [Fintype ι] (a : ι → ℚ) (w : ι → ℂ) (k : ℕ) : ℂ :=
  ∑ f : ι → Fin (k + 1),
    if (∑ i, (f i).val) = k then
      ∏ i, ((binomRat (a i) (f i).val : ℂ) * w i ^ (f i).val)
    else 0

section Cyclotomic
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

local instance productCoefficientsGalFintype : Fintype (G p K) := Fintype.ofFinite _

lemma map_rungeCoeff_eq_binomialProductCoeff (q : ℕ) (Theta : R p K) (τ : K →+* ℂ) (k : ℕ) :
    τ (rungeCoeff p K q Theta k) =
      binomialProductCoeff (G p K) (fun g => (Theta.coeff g : ℚ) / (q : ℚ))
        (fun g => -τ (g (ζ p K))) k := by
  simp only [rungeCoeff, binomialProductCoeff, map_sum, apply_ite, map_zero, map_prod, map_mul,
    map_pow, map_neg, RingHom.map_rat_algebraMap]
  rfl

end Cyclotomic
end Catalan.Runge
end
end


-- Catalan.Runge.CoeffResidue
section
open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan.Runge
open scoped Classical

private lemma sum_pow_bounded
    {ι R : Type*} [Fintype ι] [CommSemiring R] (x : ι → R) (k : ℕ) :
    (∑ i, x i) ^ k =
      ∑ f : ι → Fin (k + 1), if (∑ i, (f i).val) = k then
        (Nat.multinomial Finset.univ (fun i => (f i).val) : R) * ∏ i, x i ^ (f i).val
      else 0 := by
  classical
  rw [sum_bounded_eq_piAntidiag k
    (fun f : ι → ℕ => (Nat.multinomial Finset.univ f : R) * ∏ i, x i ^ f i)]
  exact Finset.sum_pow_eq_sum_piAntidiag Finset.univ x k

private lemma scaled_binomRat (q : ℕ) (hq : q ≠ 0) (n : ℤ) (i : ℕ) :
    (q : ℚ) ^ i * (Nat.factorial i : ℚ) * binomRat ((n : ℚ) / q) i =
      ∏ j ∈ Finset.range i, ((n : ℚ) - (j : ℚ) * q) := by
  have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hfac : (Nat.factorial i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  calc
    _ = (q : ℚ) ^ i * ∏ j ∈ Finset.range i, ((n : ℚ) / q - j) := by
      unfold binomRat
      field_simp
    _ = ∏ j ∈ Finset.range i, ((q : ℚ) * ((n : ℚ) / q - j)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    _ = _ := by
      apply Finset.prod_congr rfl
      intro j hj
      field_simp

private lemma scaled_binomRat_map (K : Type*) [Field K] [CharZero K]
    (q : ℕ) (hq : q ≠ 0) (n : ℤ) (i : ℕ) :
    (q : K) ^ i * (Nat.factorial i : K) *
      algebraMap ℚ K (binomRat ((n : ℚ) / q) i) =
      ∏ j ∈ Finset.range i, ((n : K) - (j : K) * q) := by
  simpa only [map_mul, map_pow, map_natCast, map_intCast, map_prod, map_sub] using
    congrArg (algebraMap ℚ K) (scaled_binomRat q hq n i)

private lemma scaled_product
    {ι K : Type*} [Fintype ι] [Field K] [CharZero K]
    (q : ℕ) (hq : q ≠ 0) (n : ι → ℤ) (z : ι → K) (m : ι → ℕ) (k : ℕ)
    (hsum : ∑ i, m i = k) :
    (q : K) ^ k * (Nat.factorial k : K) *
        (∏ i, algebraMap ℚ K (binomRat ((n i : ℚ) / q) (m i)) * z i ^ m i) =
      (Nat.multinomial Finset.univ m : K) *
        ∏ i, (∏ j ∈ Finset.range (m i), ((n i : K) - (j : K) * q)) * z i ^ m i := by
  have hfac : (Nat.factorial k : K) =
      (∏ i, (Nat.factorial (m i) : K)) * (Nat.multinomial Finset.univ m : K) := by
    rw [← hsum]
    exact_mod_cast (Nat.multinomial_spec Finset.univ m).symm
  have hpow : (q : K) ^ k = ∏ i, (q : K) ^ m i := by
    rw [Finset.prod_pow_eq_pow_sum, hsum]
  rw [hpow, hfac]
  calc
    _ = (Nat.multinomial Finset.univ m : K) *
        ∏ i, ((q : K) ^ m i * (Nat.factorial (m i) : K) *
          (algebraMap ℚ K (binomRat ((n i : ℚ) / q) (m i)) * z i ^ m i)) := by
      simp only [Finset.prod_mul_distrib]
      ring
    _ = _ := by
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      rw [← mul_assoc, scaled_binomRat_map K q hq (n i) (m i)]

private lemma weighted_falling_sum_mod
    {ι R : Type*} [Fintype ι] [CommRing R]
    (q : ℕ) (n : ι → ℤ) (z : ι → R) (k : ℕ) :
    (q : R) ∣
      (∑ f : ι → Fin (k + 1), if (∑ i, (f i).val) = k then
        (Nat.multinomial Finset.univ (fun i => (f i).val) : R) *
          ∏ i, (∏ j ∈ Finset.range (f i).val, ((n i : R) - (j : R) * q)) *
            z i ^ (f i).val
        else 0) - (∑ i, (n i : R) * z i) ^ k := by
  let I : Ideal R := Ideal.span {(q : R)}
  let π : R →+* R ⧸ I := Ideal.Quotient.mk I
  have hq0 : (q : R ⧸ I) = 0 := by
    have h := (Ideal.Quotient.eq_zero_iff_mem (I := I)).mpr
      (Ideal.mem_span_singleton_self (q : R))
    simpa only [map_natCast] using h
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq (I := I)).mp
  have h := (sum_pow_bounded (fun i => π (n i : R) * π (z i)) k).symm
  simpa only [map_sum, apply_ite, map_zero, map_natCast, map_intCast, map_mul,
    map_prod, map_sub, map_pow, hq0, mul_zero, sub_zero, Finset.prod_const,
    Finset.card_range, mul_pow] using h

section Cyclotomic
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

local instance coeffResidueGalFintype : Fintype (G p K) := Fintype.ofFinite _

lemma runge_coeff_residue (q : ℕ) (hq : q.Prime) (Theta : R p K)
    (hn : ∀ g, 0 ≤ Theta.coeff g) (k : ℕ) :
    ∃ w : 𝓞 K,
      (q : K) ^ k * (Nat.factorial k : K) * rungeCoeff p K q Theta k -
        (-(∑ g : G p K, (Theta.coeff g : K) * g (ζ p K))) ^ k = (q : K) * (w : K) := by
  let z : G p K → 𝓞 K := fun g =>
    -RingOfIntegers.mapRingHom g.toRingHom (ζ_spec p K).toInteger
  have hz (g : G p K) : ((z g : 𝓞 K) : K) = -g (ζ p K) := rfl
  let A : 𝓞 K := ∑ f : G p K → Fin (k + 1),
    if (∑ g : G p K, (f g).val) = k then
      (Nat.multinomial Finset.univ (fun g => (f g).val) : 𝓞 K) *
        ∏ g : G p K,
          (∏ j ∈ Finset.range (f g).val, ((Theta.coeff g : 𝓞 K) - (j : 𝓞 K) * q)) *
            z g ^ (f g).val
    else 0
  have hA : (q : K) ^ k * (Nat.factorial k : K) * rungeCoeff p K q Theta k = (A : K) := by
    unfold rungeCoeff
    rw [Finset.mul_sum]
    change _ = algebraMap (𝓞 K) K A
    simp only [A, map_sum, apply_ite, map_zero, map_natCast, map_intCast, map_mul,
      map_prod, map_sub, map_pow, hz]
    apply Finset.sum_congr rfl
    intro f hf
    by_cases hs : (∑ g : G p K, (f g).val) = k
    · simp only [if_pos hs]
      exact scaled_product q hq.ne_zero (fun g => Theta.coeff g)
        (fun g => -g (ζ p K)) (fun g => (f g).val) k hs
    · simp only [if_neg hs, mul_zero]
  have hdiv : (q : 𝓞 K) ∣ A - (∑ g : G p K, (Theta.coeff g : 𝓞 K) * z g) ^ k :=
    weighted_falling_sum_mod q (fun g => Theta.coeff g) z k
  obtain ⟨w, hw⟩ := hdiv
  refine ⟨w, ?_⟩
  rw [hA]
  have hsum : ((∑ g : G p K, (Theta.coeff g : 𝓞 K) * z g : 𝓞 K) : K) =
      -(∑ g : G p K, (Theta.coeff g : K) * g (ζ p K)) := by
    change algebraMap (𝓞 K) K _ = _
    simp only [map_sum, map_mul, map_intCast, hz, mul_neg, Finset.sum_neg_distrib]
  rw [← hsum]
  simpa only [map_sub, map_pow, map_mul, map_natCast] using
    congrArg (algebraMap (𝓞 K) K) hw

end Cyclotomic
end Catalan.Runge
end
end


-- Catalan.Runge.CoefficientBasis
section
open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan.Runge

variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

local instance coefficientBasisGalFintype : Fintype (G p K) := Fintype.ofFinite _

lemma dvd_coeff_of_dvd_zeta_sum (q : ℕ) (Theta : R p K)
    (h : (q : 𝓞 K) ∣ ∑ g : G p K, (Theta.coeff g : 𝓞 K) * zetaConjInt p K g) :
    ∀ g : G p K, (q : ℤ) ∣ Theta.coeff g := by
  classical
  have hp : p.Prime := Fact.out
  have instNeZeroP : NeZero p := ⟨hp.ne_zero⟩
  let e := IsCyclotomicExtension.Rat.galEquivZMod p K
  let a : G p K → ℕ := fun g => (e g : ZMod p).val
  have hpos (g : G p K) : 0 < a g := ZMod.val_pos.mpr (Units.ne_zero (e g))
  have hlt (g : G p K) : a g < p := ZMod.val_lt (e g : ZMod p)
  have hainj : Function.Injective a := by
    intro g t hgt
    apply e.injective
    apply Units.ext
    exact ZMod.val_injective p hgt
  have hinj : Function.Injective (fun g : G p K => a g - 1) := by
    intro g t hgt
    change a g - 1 = a t - 1 at hgt
    apply hainj
    have hg := hpos g
    have ht := hpos t
    omega
  have hbound (g : G p K) : a g - 1 ≤ p - 2 := by
    have hg := hpos g
    have hg' := hlt g
    omega
  let Z : 𝓞 K := (ζ_spec p K).toInteger
  have hZunit : IsUnit Z := (ζ_spec p K).toInteger_isPrimitiveRoot.isUnit hp.ne_zero
  have hZpow (g : G p K) : Z ^ a g = zetaConjInt p K g := by
    apply RingOfIntegers.coe_injective
    change ζ p K ^ a g = g (ζ p K)
    exact (IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq p K g
      (ζ_spec p K).pow_eq_one).symm
  let Q : Polynomial ℤ := ∑ g : G p K,
    Polynomial.C (Theta.coeff g) * Polynomial.X ^ (a g - 1)
  have hsum : Z * Polynomial.aeval Z Q =
      ∑ g : G p K, (Theta.coeff g : 𝓞 K) * zetaConjInt p K g := by
    dsimp only [Q]
    simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g hg
    rw [← hZpow g]
    have he : a g - 1 + 1 = a g := by have hg := hpos g; omega
    change Z * ((Theta.coeff g : 𝓞 K) * Z ^ (a g - 1)) =
      (Theta.coeff g : 𝓞 K) * Z ^ a g
    calc
      _ = (Theta.coeff g : 𝓞 K) * (Z ^ (a g - 1) * Z) := by ring
      _ = _ := by rw [← pow_succ, he]
  have hdiv : (q : 𝓞 K) ∣ Polynomial.aeval Z Q :=
    hZunit.dvd_mul_left.mp (by rwa [hsum])
  let pb := (ζ_spec p K).integralPowerBasis
  have hdim : pb.dim = p - 1 := by
    rw [IsPrimitiveRoot.integralPowerBasis_dim, Nat.totient_prime hp]
  have hdegree : Q.natDegree < pb.dim := by
    have hle : Q.natDegree ≤ p - 2 := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro g hg
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (hbound g)
    rw [hdim]
    have hp2 := hp.two_le
    omega
  have hcoeff (g : G p K) : Q.coeff (a g - 1) = Theta.coeff g := by
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hinj.eq_iff]
    simp
  intro g
  have hi : a g - 1 < pb.dim := by
    rw [hdim]
    have hg := hbound g
    have hp2 := hp.two_le
    omega
  have hc := Catalan.Primary.powerBasis_dvd_aeval_coeff (𝓞 K) pb Q hdegree
    (q : ℤ) (by
      simpa only [pb, IsPrimitiveRoot.integralPowerBasis_gen, Z, Int.cast_natCast] using hdiv)
    ⟨a g - 1, hi⟩
  change (q : ℤ) ∣ Q.coeff (a g - 1) at hc
  rwa [hcoeff] at hc

end Catalan.Runge
end
end


-- Catalan.Runge.CoefficientIntegral
section
open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan.Runge

lemma binomRat_nat_div_eq_casselsCoeff (n q k : ℕ) (hq : q ≠ 0) :
    binomRat ((n : ℚ) / (q : ℚ)) k = casselsCoeff n q k := by
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have hfactor (j : ℕ) : (n : ℚ) / (q : ℚ) - (j : ℚ) =
      ((n : ℚ) - (j : ℚ) * (q : ℚ)) / (q : ℚ) := by
    field_simp [hqQ]
  unfold binomRat casselsCoeff
  simp_rw [hfactor]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, div_div]

lemma D_sum_le (q : ℕ) (hq : q.Prime) (α : Type*) [Fintype α] (f : α → ℕ) :
    (∑ i : α, D q (f i)) ≤ D q (∑ i : α, f i) := by
  classical
  let instPrimeQ : Fact q.Prime := ⟨hq⟩
  have hdiv : q ^ (∑ i : α, padicValNat q (f i).factorial) ∣
      (∑ i : α, f i).factorial := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact (Finset.prod_dvd_prod_of_dvd _ _ fun i _ => by
        rw [Nat.padicValNat_def]
        exact pow_multiplicity_dvd q (f i).factorial).trans
      (Nat.prod_factorial_dvd_factorial_sum Finset.univ f)
  have hv : (∑ i : α, padicValNat q (f i).factorial) ≤
      padicValNat q (∑ i : α, f i).factorial :=
    by
      rw [Nat.padicValNat_def]
      exact (Nat.pow_dvd_iff_le_multiplicity hq.ne_one (Nat.factorial_ne_zero _)).mp hdiv
  simpa only [D, casselsDenExp, Finset.sum_add_distrib] using
    Nat.add_le_add_left hv (∑ i : α, f i)

section Cyclotomic
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

local instance coefficientIntegralGalFintype : Fintype (G p K) := Fintype.ofFinite _

lemma runge_coeff_integral (q : ℕ) (hq : q.Prime) (Theta : R p K)
    (hn : ∀ g, 0 ≤ Theta.coeff g) (k : ℕ) :
    (∃ a : 𝓞 K, ∃ j : ℕ, (q : K) ^ j * rungeCoeff p K q Theta k = (a : K)) ∧
    IsIntegral ℤ ((q : K) ^ D q k * rungeCoeff p K q Theta k) := by
  classical
  have hqK : (q : K) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hscaled (g : G p K) (j : ℕ) : IsIntegral ℤ
      ((q : K) ^ D q j *
        algebraMap ℚ K (binomRat ((Theta.coeff g : ℚ) / (q : ℚ)) j)) := by
    obtain ⟨n, hncast⟩ := Int.eq_ofNat_of_zero_le (hn g)
    rw [hncast, Int.cast_natCast,
      binomRat_nat_div_eq_casselsCoeff n q j hq.ne_zero,
      cassels_coeff_eq_coeffNum n q j hq]
    simp only [map_div₀, map_intCast, map_pow, map_natCast, D]
    convert (isIntegral_intCast (R := ℤ) (B := K) (casselsCoeffNum n q j)) using 1
    field_simp [hqK]
  have hint : IsIntegral ℤ ((q : K) ^ D q k * rungeCoeff p K q Theta k) := by
    rw [rungeCoeff, Finset.mul_sum]
    apply IsIntegral.sum
    intro f _
    by_cases hf : (∑ g : G p K, (f g).val) = k
    · rw [if_pos hf]
      have hprod : IsIntegral ℤ
          ((q : K) ^ (∑ g : G p K, D q (f g).val) *
            ∏ g : G p K,
              (algebraMap ℚ K (binomRat ((Theta.coeff g : ℚ) / (q : ℚ)) (f g).val) *
                (-g (ζ p K)) ^ (f g).val)) := by
        rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
        apply IsIntegral.prod
        intro g _
        rw [← mul_assoc]
        exact (hscaled g (f g).val).mul (((integral_conj_zeta p K g).neg).pow _)
      have hle : (∑ g : G p K, D q (f g).val) ≤ D q k := by
        simpa only [hf] using D_sum_le q hq (G p K) (fun g => (f g).val)
      have hnat : IsIntegral ℤ (q : K) := isIntegral_natCast q
      convert (hnat.pow (D q k - ∑ g : G p K, D q (f g).val)).mul hprod using 1
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    · rw [if_neg hf, mul_zero]
      exact isIntegral_zero
  exact ⟨⟨⟨_, hint⟩, D q k, rfl⟩, hint⟩

end Cyclotomic
end Catalan.Runge
end
end


-- Catalan.Runge.ErrorBound
section
open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan.Runge

lemma D_bounds (q : ℕ) (hq : q.Prime) (hq7 : 7 ≤ q) (k m : ℕ) :
    D q (k + 1) ≥ D q k + 1 ∧ 6 * D q m ≤ 7 * m := by
  let instFactQ : Fact q.Prime := ⟨hq⟩
  constructor
  · simp only [D, casselsDenExp, Nat.factorial_succ,
      Nat.padicValNat_def, Nat.multiplicity_mul (Nat.succ_ne_zero k) (Nat.factorial_ne_zero k)]
    omega
  · rcases eq_or_ne m 0 with rfl | hm0
    · simp [D, casselsDenExp, Nat.padicValNat_def]
    · have hv : (q - 1) * padicValNat q m.factorial < m := by
        simpa only [Nat.padicValNat_def] using sub_one_mul_multiplicity_factorial_lt_of_ne_zero q hm0
      have hq6 : 6 ≤ q - 1 := by omega
      have h6v : 6 * padicValNat q m.factorial ≤
          (q - 1) * padicValNat q m.factorial := Nat.mul_le_mul_right _ hq6
      dsimp [D, casselsDenExp, Nat.padicValNat_def]
      omega

lemma runge_numeric : (41 / 20 : ℚ) ^ 12 < (7 : ℚ) ^ 5 := by norm_num

lemma error_lt_one (p q m : ℕ) (X : ℝ) (hq : q.Prime)
    (hq7 : 7 ≤ q) (hm : 0 < m) (hmp : 2 * m ≤ p - 1)
    (hX : (q : ℝ) ^ (p - 1) < X) : errorBound q m X < 1 := by
  have hD : 6 * D q m ≤ 7 * m := (D_bounds q hq hq7 0 m).2
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_le
  have hq7R : (7 : ℝ) ≤ q := by exact_mod_cast hq7
  have hpmin : 2 ≤ p - 1 := by omega
  have hqpow49 : (49 : ℝ) ≤ (q : ℝ) ^ (p - 1) := by
    calc
      (49 : ℝ) = (7 : ℝ) ^ 2 := by norm_num
      _ ≤ (q : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hq7R 2
      _ ≤ (q : ℝ) ^ (p - 1) := pow_le_pow_right₀ hqR hpmin
  have hX49 : (49 : ℝ) < X := hqpow49.trans_lt hX
  have hXpos : 0 < X := by linarith
  have hX1 : 0 < X - 1 := by linarith
  have hinv : X⁻¹ < (1 / 49 : ℝ) := by
    rw [inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hX49
  have hr : (40 / 41 : ℝ) < 1 - X⁻¹ := by
    nlinarith
  have hrpos : 0 < (1 - X⁻¹ : ℝ) := by linarith
  have hchoosePow : Nat.choose (2*m) (m+1) ≤ 2^(2*m-1) := by
    have hh0 := Nat.choose_succ_le_two_pow (2*m-1) (m+1)
    simpa only [show 2*m-1+1 = 2*m by omega] using hh0
  have hchooseR : (Nat.choose (2*m) (m+1) : ℝ) ≤
      (2 : ℝ)^(2*m-1) := by exact_mod_cast hchoosePow
  have hconst : (41 / 20 : ℝ)^12 < (7 : ℝ)^5 := by norm_num
  have hbase : (41 / 20 : ℝ)^12 < (q : ℝ)^5 := by
    exact hconst.trans_le (pow_le_pow_left₀ (by norm_num) hq7R 5)
  have hpowconst : (41 / 20 : ℝ)^(12*m) < (q : ℝ)^(5*m) := by
    calc
      (41 / 20 : ℝ)^(12*m) = ((41 / 20 : ℝ)^12)^m := by rw [pow_mul]
      _ < ((q : ℝ)^5)^m := pow_lt_pow_left₀ hbase (by positivity) (by positivity)
      _ = (q : ℝ)^(5*m) := by rw [pow_mul]
  have hqD : (q : ℝ)^(6 * D q m) ≤ (q : ℝ)^(7*m) :=
    pow_le_pow_right₀ hqR hD
  let A : ℝ := (q : ℝ) ^ D q m * (41 / 20 : ℝ) ^ (2*m)
  have hA6 : A^6 < ((q : ℝ)^(2*m))^6 := by
    dsimp [A]
    calc
      ((q : ℝ) ^ D q m * (41 / 20 : ℝ) ^ (2*m)) ^ 6 =
          (q : ℝ)^(6 * D q m) * (41 / 20 : ℝ)^(12*m) := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
            congr 1 <;> ring
      _ < (q : ℝ)^(7*m) * (q : ℝ)^(5*m) :=
        (calc
          (q : ℝ)^(6 * D q m) * (41 / 20 : ℝ)^(12*m) ≤
              (q : ℝ)^(7*m) * (41 / 20 : ℝ)^(12*m) :=
            mul_le_mul_of_nonneg_right hqD (by positivity)
          _ < (q : ℝ)^(7*m) * (q : ℝ)^(5*m) :=
            mul_lt_mul_of_pos_left hpowconst (by positivity))
      _ = ((q : ℝ)^(2*m))^6 := by
        rw [← pow_add, pow_mul]
        rw [show 7*m + 5*m = 2*m*6 by ring]
        simp only [pow_mul]
  have hA : A < (q : ℝ)^(2*m) :=
    lt_of_pow_lt_pow_left₀ 6 (by positivity) hA6
  have hcoef :
      (2 : ℝ)^(2*m-1) * (41 / 40 : ℝ)^(2*m+1) <
        (41 / 20 : ℝ)^(2*m) := by
    calc
      (2 : ℝ)^(2*m-1) * (41 / 40 : ℝ)^(2*m+1) =
          (2 : ℝ)^(2*m-1) * ((41 / 40 : ℝ)^(2*m) * (41 / 40 : ℝ)) := by
            rw [pow_add, pow_one]
      _ < (2 : ℝ)^(2*m-1) * ((41 / 40 : ℝ)^(2*m) * 2) := by
            gcongr
            norm_num
      _ = (41 / 20 : ℝ)^(2*m) := by
            calc
              (2 : ℝ)^(2*m-1) * ((41 / 40 : ℝ)^(2*m) * 2) =
                  ((2 : ℝ)^(2*m-1) * 2) * (41 / 40 : ℝ)^(2*m) := by ring
              _ = (2 : ℝ)^(2*m) * (41 / 40 : ℝ)^(2*m) := by
                have he : 2*m - 1 + 1 = 2*m := by omega
                calc
                  ((2 : ℝ)^(2*m-1) * 2) * (41 / 40 : ℝ)^(2*m) =
                      ((2 : ℝ)^(2*m-1) * (2 : ℝ)^1) *
                        (41 / 40 : ℝ)^(2*m) := by norm_num
                  _ = (2 : ℝ)^((2*m-1)+1) * (41 / 40 : ℝ)^(2*m) := by
                    rw [← pow_add]
                  _ = (2 : ℝ)^(2*m) * (41 / 40 : ℝ)^(2*m) := by rw [he]
              _ = (41 / 20 : ℝ)^(2*m) := by
                rw [← mul_pow]
                norm_num
  let ratio : ℝ := (41 / 40 : ℝ)^(2*m+1)
  have hratio : 0 < ratio := by positivity
  have hnumRatio :
      ((q : ℝ)^D q m * (Nat.choose (2*m) (m+1) : ℝ)) * ratio <
        (q : ℝ)^(2*m) := by
    calc
      ((q : ℝ)^D q m * (Nat.choose (2*m) (m+1) : ℝ)) * ratio ≤
          ((q : ℝ)^D q m * (2 : ℝ)^(2*m-1)) * ratio := by
            gcongr
      _ < ((q : ℝ)^D q m * (41 / 20 : ℝ)^(2*m)) := by
            dsimp [ratio]
            calc
              ((q : ℝ)^D q m * (2 : ℝ)^(2*m-1)) *
                  (41 / 40 : ℝ)^(2*m+1) =
                  (q : ℝ)^D q m *
                    ((2 : ℝ)^(2*m-1) * (41 / 40 : ℝ)^(2*m+1)) := by ring
              _ < (q : ℝ)^D q m * (41 / 20 : ℝ)^(2*m) :=
                mul_lt_mul_of_pos_left hcoef (by positivity)
      _ = A := by rfl
      _ < (q : ℝ)^(2*m) := hA
  have hqpowX : (q : ℝ)^(2*m) < X := by
    exact (pow_le_pow_right₀ hqR hmp).trans_lt hX
  have hnumX :
      ((q : ℝ)^D q m * (Nat.choose (2*m) (m+1) : ℝ)) * ratio < X :=
    hnumRatio.trans hqpowX
  have hrpow : (40 / 41 : ℝ)^(2*m+1) ≤ (1 - X⁻¹)^(2*m+1) :=
    pow_le_pow_left₀ (by norm_num) hr.le _
  have hratio_inv :
      (40 / 41 : ℝ)^(2*m+1) * ratio = 1 := by
    dsimp [ratio]
    rw [← mul_pow]
    norm_num
  have hXle : X ≤ ((1 - X⁻¹)^(2*m+1) * X) * ratio := by
    calc
      X = X * 1 := by ring
      _ = X * ((40 / 41 : ℝ)^(2*m+1) * ratio) := by rw [hratio_inv]
      _ = (X * (40 / 41 : ℝ)^(2*m+1)) * ratio := by ring
      _ ≤ (X * (1 - X⁻¹)^(2*m+1)) * ratio := by
        gcongr
      _ = ((1 - X⁻¹)^(2*m+1) * X) * ratio := by ring
  have hden :
      (q : ℝ)^D q m * (Nat.choose (2*m) (m+1) : ℝ) <
        (1 - X⁻¹)^(2*m+1) * X := by
    apply lt_of_mul_lt_mul_right _ (le_of_lt hratio)
    exact hnumX.trans_le hXle
  rw [errorBound]
  apply (div_lt_iff₀ (mul_pos (pow_pos hrpos _) hXpos)).2
  simpa using hden

end Catalan.Runge
end
end


-- Catalan.Runge.ApproximationMap
section
open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan.Runge

lemma scale_tail_eq_errorBound (q m : ℕ) (X : ℝ) (hX : 1 < X) :
    (q : ℝ) ^ D q m * X ^ m *
      (((2 * m).choose (m + 1) : ℝ) * (X⁻¹) ^ (m + 1) / (1 - X⁻¹) ^ (2 * m + 1)) =
      errorBound q m X := by
  have hX0 : X ≠ 0 := by linarith
  have hcancel : X ^ m * (X⁻¹) ^ (m + 1) = X⁻¹ := by
    rw [pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hX0, one_pow, one_mul]
  calc
    _ = ((q : ℝ) ^ D q m * ((2 * m).choose (m + 1) : ℝ) *
        (X ^ m * (X⁻¹) ^ (m + 1))) / (1 - X⁻¹) ^ (2 * m + 1) := by ring
    _ = ((q : ℝ) ^ D q m * ((2 * m).choose (m + 1) : ℝ) * X⁻¹) /
        (1 - X⁻¹) ^ (2 * m + 1) := by rw [hcancel]
    _ = errorBound q m X := by
      simp only [errorBound, div_eq_mul_inv, mul_inv]
      ring

section Cyclotomic
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma map_rungeApprox (q : ℕ) (Theta : R p K) (m : ℕ) (x : ℤ) (hx : x ≠ 0)
    (τ : K →+* ℂ) :
    τ (rungeApprox p K q Theta m x) =
      (q : ℂ) ^ D q m * (x : ℂ) ^ m *
        ∑ k ∈ Finset.range (m + 1), τ (rungeCoeff p K q Theta k) * ((x : ℂ)⁻¹) ^ k := by
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  simp only [rungeApprox, map_mul, map_pow, map_natCast, map_sum, map_intCast]
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkm : k ≤ m := Finset.mem_range_succ_iff.mp hk
  rw [pow_sub₀ (x : ℂ) hxC hkm, ← inv_pow]
  ring

end Cyclotomic
end Catalan.Runge
end
end


-- Catalan.Runge.CoefficientMajorant
section
open scoped BigOperators Classical
noncomputable section
namespace Catalan.Runge

private def risingRat (a : ℚ) (k : ℕ) : ℚ := (-1) ^ k * binomRat (-a) k

private lemma risingRat_eq_prod (a : ℚ) (k : ℕ) :
    risingRat a k = (∏ j ∈ Finset.range k, (a + (j : ℚ))) / (k.factorial : ℚ) := by
  have hfactor (j : ℕ) : -a - (j : ℚ) = (-1 : ℚ) * (a + j) := by ring
  unfold risingRat binomRat
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    ← mul_div_assoc, ← mul_assoc, ← mul_pow]
  norm_num

private lemma abs_binomRat_le_risingRat (a : ℚ) (ha : 0 ≤ a) (k : ℕ) :
    |binomRat a k| ≤ risingRat a k := by
  rw [binomRat, risingRat_eq_prod, abs_div,
    abs_of_pos (show (0 : ℚ) < k.factorial by positivity), Finset.abs_prod]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.prod_le_prod₀
  · intro j _
    exact abs_nonneg _
  · intro j _
    apply abs_le.mpr
    have hj : (0 : ℚ) ≤ j := by positivity
    constructor <;> linarith

private lemma risingRat_eq_multichoose (a : ℚ) (k : ℕ) :
    risingRat a k = Ring.multichoose a k := by
  simp only [risingRat, binomRat_eq_choose, Ring.choose_neg', Units.smul_def,
    zsmul_eq_mul, Int.cast_negOnePow_natCast]
  rw [← mul_assoc, ← mul_pow]
  norm_num

private lemma risingRat_nat (m k : ℕ) :
    risingRat (m : ℚ) k = (Nat.multichoose m k : ℚ) := by
  rw [risingRat_eq_multichoose]
  have hmap := Ring.map_multichoose (Int.castRingHom ℚ) (m : ℤ) k
  simp only [Int.coe_castRingHom, Int.cast_natCast] at hmap
  rw [← hmap]
  change ((Int.multichoose (m : ℤ) k : ℤ) : ℚ) = (Nat.multichoose m k : ℚ)
  simp [Int.multichoose, Nat.multichoose_eq]

private lemma coeff_prod_pi (ι : Type*) [Fintype ι] (F : ι → PowerSeries ℚ) (k : ℕ) :
    PowerSeries.coeff k (∏ i, F i) =
      ∑ f ∈ Finset.piAntidiag Finset.univ k, ∏ i, PowerSeries.coeff (f i) (F i) := by
  rw [PowerSeries.coeff_prod]
  simp only [Finset.finsuppAntidiag, Finset.sum_map]
  exact Finset.sum_attach (Finset.piAntidiag (Finset.univ : Finset ι) k)
    (fun f : ι → ℕ => ∏ i, PowerSeries.coeff (f i) (F i))

private lemma prod_binomialSeries_neg (ι : Type*) (s : Finset ι) (a : ι → ℚ) :
    (∏ i ∈ s, PowerSeries.binomialSeries ℚ (-a i)) =
      PowerSeries.binomialSeries ℚ (-(∑ i ∈ s, a i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, neg_add,
      PowerSeries.binomialSeries_add, ih]

private lemma risingRat_convolution (ι : Type*) [Fintype ι] (a : ι → ℚ)
    (m : ℕ) (hsum : ∑ i, a i = (m : ℚ)) (k : ℕ) :
    (∑ f ∈ Finset.piAntidiag Finset.univ k, ∏ i, risingRat (a i) (f i)) =
      (Nat.multichoose m k : ℚ) := by
  let r (a : ℚ) : PowerSeries ℚ :=
    PowerSeries.rescale (-1) (PowerSeries.binomialSeries ℚ (-a))
  have hr (a : ℚ) (n : ℕ) : PowerSeries.coeff n (r a) = risingRat a n := by
    simp [r, risingRat, binomRat_eq_choose]
  have hseries : (∏ i, r (a i)) = r (m : ℚ) := by
    dsimp only [r]
    rw [← map_prod, prod_binomialSeries_neg, hsum]
  calc
    _ = PowerSeries.coeff k (∏ i, r (a i)) := by
      rw [coeff_prod_pi]
      simp only [hr]
    _ = PowerSeries.coeff k (r (m : ℚ)) := congrArg (PowerSeries.coeff k) hseries
    _ = _ := by rw [hr, risingRat_nat]

lemma norm_binomialProductCoeff_le_multichoose
    (ι : Type*) [Fintype ι] (a : ι → ℚ) (ha : ∀ i, 0 ≤ a i)
    (w : ι → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1)
    (m : ℕ) (hsum : ∑ i, a i = (m : ℚ)) (k : ℕ) :
    ‖binomialProductCoeff ι a w k‖ ≤ (Nat.multichoose m k : ℝ) := by
  have hterm (i : ι) (n : ℕ) :
      ‖(binomRat (a i) n : ℂ) * w i ^ n‖ ≤ (risingRat (a i) n : ℝ) := by
    have hc : ‖(binomRat (a i) n : ℂ)‖ ≤ (risingRat (a i) n : ℝ) := by
      rw [Complex.norm_ratCast]
      exact_mod_cast abs_binomRat_le_risingRat (a i) (ha i) n
    rw [norm_mul, norm_pow]
    calc
      _ ≤ ‖(binomRat (a i) n : ℂ)‖ * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) (hw i)) (norm_nonneg _)
      _ ≤ _ := by simpa only [mul_one] using hc
  have hconv : (∑ f ∈ Finset.piAntidiag Finset.univ k,
      ∏ i, (risingRat (a i) (f i) : ℝ)) = (Nat.multichoose m k : ℝ) := by
    exact_mod_cast risingRat_convolution ι a m hsum k
  rw [binomialProductCoeff, sum_bounded_eq_piAntidiag k
    (fun f : ι → ℕ => ∏ i, ((binomRat (a i) (f i) : ℂ) * w i ^ f i))]
  calc
    _ ≤ ∑ f ∈ Finset.piAntidiag Finset.univ k,
        ‖∏ i, ((binomRat (a i) (f i) : ℂ) * w i ^ f i)‖ := norm_sum_le _ _
    _ ≤ ∑ f ∈ Finset.piAntidiag Finset.univ k, ∏ i, (risingRat (a i) (f i) : ℝ) := by
      apply Finset.sum_le_sum
      intro f _
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
        (fun i _ => hterm i (f i))
    _ = _ := hconv

end Catalan.Runge
end
end


-- Catalan.Runge.ProductSeries
section
open scoped BigOperators Classical
noncomputable section
namespace Catalan.Runge

private lemma complex_hasSum_mul {α β : Type*} (f : α → ℂ) (g : β → ℂ)
    (a b : ℂ) (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun x : α × β => f x.1 * g x.2) (a * b) := by
  have hn1 : Summable (fun x => ‖f x‖) := summable_norm_iff.mpr hf.summable
  have hn2 : Summable (fun x => ‖g x‖) := summable_norm_iff.mpr hg.summable
  exact hf.mul hg (summable_mul_of_summable_norm hn1 hn2)

private lemma fin_product_hasSum
    (n : ℕ) (f : Fin n → ℕ → ℂ) (b : Fin n → ℂ)
    (hf : ∀ i, HasSum (f i) (b i)) :
    HasSum (fun m : Fin n → ℕ => ∏ i, f i (m i)) (∏ i, b i) := by
  classical
  revert f b
  induction n with
  | zero =>
    intro f b hf
    simpa using (hasSum_unique (fun m : Fin 0 → ℕ => ∏ i, f i (m i)))
  | succ n ih =>
    intro f b hf
    have ht : HasSum (fun m : Fin n → ℕ => ∏ i : Fin n, f i.succ (m i)) (∏ i : Fin n, b i.succ) :=
      ih (fun i : Fin n => f i.succ) (fun i : Fin n => b i.succ) (fun i : Fin n => hf i.succ)
    have hp := complex_hasSum_mul (f 0) (fun m : Fin n → ℕ => ∏ i : Fin n, f i.succ (m i))
      (b 0) (∏ i : Fin n, b i.succ) (hf 0) ht
    have h := (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)).symm.hasSum_iff.mpr hp
    simpa [Function.comp_def, Fin.consEquiv, Fin.tail, Fin.prod_univ_succ] using h

private lemma finite_product_hasSum
    (ι : Type*) [Fintype ι] (f : ι → ℕ → ℂ) (b : ι → ℂ)
    (hf : ∀ i, HasSum (f i) (b i)) :
    HasSum (fun m : ι → ℕ => ∏ i, f i (m i)) (∏ i, b i) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have h : HasSum (fun m : Fin (Fintype.card ι) → ℕ => ∏ i, f (e.symm i) (m i))
      (∏ i : Fin (Fintype.card ι), b (e.symm i)) := fin_product_hasSum (Fintype.card ι)
        (fun i : Fin (Fintype.card ι) => f (e.symm i)) (fun i : Fin (Fintype.card ι) => b (e.symm i)) (fun i : Fin (Fintype.card ι) => hf (e.symm i))
  let E : (ι → ℕ) ≃ (Fin (Fintype.card ι) → ℕ) := Equiv.arrowCongr e (Equiv.refl ℕ)
  have h' : HasSum (fun m : ι → ℕ => ∏ i : Fin (Fintype.card ι), f (e.symm i) (m (e.symm i)))
      (∏ i : Fin (Fintype.card ι), b (e.symm i)) := by
    simpa [Function.comp_def, E, Equiv.arrowCongr] using E.hasSum_iff.mpr h
  have hb : (∏ i : Fin (Fintype.card ι), b (e.symm i)) = ∏ i : ι, b i :=
    Fintype.prod_equiv e.symm (fun i : Fin (Fintype.card ι) => b (e.symm i)) b (fun _ => rfl)
  rw [hb] at h'
  apply h'.congr_fun
  intro m
  exact (Fintype.prod_equiv e.symm (fun i => f (e.symm i) (m (e.symm i)))
    (fun i => f i (m i)) (fun _ => rfl)).symm

private lemma hasSum_by_total
    (ι : Type*) [Fintype ι] (f : (ι → ℕ) → ℂ) (b : ℂ) (hf : HasSum f b) :
    HasSum (fun k : ℕ => ∑ m ∈ Finset.piAntidiag Finset.univ k, f m) b := by
  have h := hf.tsum_fiberwise (fun m : ι → ℕ => ∑ i, m i)
  apply h.congr_fun
  intro k
  let e : ↑((fun m : ι → ℕ => ∑ i, m i) ⁻¹' {k}) ≃
      ↥(Finset.piAntidiag (Finset.univ : Finset ι) k) :=
    Equiv.subtypeEquivRight (fun m => by simp [Finset.mem_piAntidiag])
  have he := e.tsum_eq (fun m => f m.val)
  change (∑' m : ↑((fun m : ι → ℕ => ∑ i, m i) ⁻¹' {k}), f m.val) =
    ∑' m : ↥(Finset.piAntidiag (Finset.univ : Finset ι) k), f m.val at he
  simpa only [tsum_fintype, Finset.sum_coe_sort] using he.symm

private lemma total_degree_term
    (ι : Type*) [Fintype ι] (a : ι → ℚ) (w : ι → ℂ) (z : ℂ) (k : ℕ) :
    (∑ m ∈ Finset.piAntidiag (Finset.univ : Finset ι) k,
      ∏ i, ((binomRat (a i) (m i) : ℂ) * (w i * z) ^ m i)) =
      binomialProductCoeff ι a w k * z ^ k := by
  rw [binomialProductCoeff,
    sum_bounded_eq_piAntidiag k
      (fun m : ι → ℕ => ∏ i, ((binomRat (a i) (m i) : ℂ) * w i ^ m i)),
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  have hsum : (∑ i, m i) = k := (Finset.mem_piAntidiag.mp hm).1
  calc
    (∏ i, ((binomRat (a i) (m i) : ℂ) * (w i * z) ^ m i)) =
        ∏ i, (((binomRat (a i) (m i) : ℂ) * w i ^ m i) * z ^ m i) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [mul_pow, mul_assoc]
    _ = (∏ i, ((binomRat (a i) (m i) : ℂ) * w i ^ m i)) * z ^ k := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]

lemma hasSum_binomialProductCoeff
    (ι : Type*) [Fintype ι] (a : ι → ℚ) (w : ι → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1)
    (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => binomialProductCoeff ι a w k * z ^ k)
      (∏ i, (1 + w i * z) ^ (a i : ℂ)) := by
  have hsingle (i : ι) :
      HasSum (fun n : ℕ => (binomRat (a i) n : ℂ) * (w i * z) ^ n)
        ((1 + w i * z) ^ (a i : ℂ)) := by
    apply hasSum_binomRat_mul_pow
    calc
      ‖w i * z‖ = ‖w i‖ * ‖z‖ := norm_mul _ _
      _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right (hw i) (norm_nonneg z)
      _ < 1 := by simpa only [one_mul] using hz
  have h := finite_product_hasSum ι
    (fun i n => (binomRat (a i) n : ℂ) * (w i * z) ^ n)
    (fun i => (1 + w i * z) ^ (a i : ℂ)) hsingle
  have ht := hasSum_by_total ι
    (fun m : ι → ℕ => ∏ i, ((binomRat (a i) (m i) : ℂ) * (w i * z) ^ m i))
    (∏ i, (1 + w i * z) ^ (a i : ℂ)) h
  apply ht.congr_fun
  intro k
  exact (total_degree_term ι a w z k).symm

end Catalan.Runge
end
end


-- Catalan.Runge.ProductReality
section
open scoped BigOperators ComplexConjugate
noncomputable section
namespace Catalan.Runge

lemma binomialProduct_positive_real
    (ι : Type*) [Fintype ι] (a : ι → ℚ) (w : ι → ℂ) (e : ι ≃ ι)
    (ha : ∀ i, a (e i) = a i) (hwconj : ∀ i, w (e i) = conj (w i))
    (hw : ∀ i, ‖w i‖ ≤ 1) (t : ℝ) (ht : |t| < 1) :
    ∃ r : ℝ, 0 < r ∧ (∏ i, (1 + w i * (t : ℂ)) ^ (a i : ℂ)) = (r : ℂ) := by
  classical
  let b : ι → ℂ := fun i => 1 + w i * (t : ℂ)
  have hslit (i : ι) : b i ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_of_norm_lt_one
    calc
      ‖w i * (t : ℂ)‖ = ‖w i‖ * |t| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 * |t| := mul_le_mul_of_nonneg_right (hw i) (abs_nonneg t)
      _ < 1 := by simpa using ht
  have hbconj (i : ι) : b (e i) = conj (b i) := by
    simp only [b, hwconj, map_add, map_one, map_mul, Complex.conj_ofReal]
  let f : ι → ℂ := fun i => Complex.log (b i) * (a i : ℂ)
  have hfconj (i : ι) : f (e i) = conj (f i) := by
    dsimp only [f]
    rw [ha, hbconj, Complex.log_conj _ (Complex.slitPlane_arg_ne_pi (hslit i))]
    simp only [map_mul, map_ratCast]
  have hsum : conj (∑ i, f i) = ∑ i, f i := by
    rw [map_sum]
    calc
      ∑ i, conj (f i) = ∑ i, f (e i) := Finset.sum_congr rfl (fun i _ => (hfconj i).symm)
      _ = ∑ i, f i := Equiv.sum_comp e f
  have hreal : ((∑ i, f i).re : ℂ) = ∑ i, f i := Complex.conj_eq_iff_re.mp hsum
  refine ⟨Real.exp (∑ i, f i).re, Real.exp_pos _, ?_⟩
  calc
    (∏ i, (1 + w i * (t : ℂ)) ^ (a i : ℂ)) = ∏ i, Complex.exp (f i) :=
      Finset.prod_congr rfl (fun i _ => Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero (hslit i)) _)
    _ = Complex.exp (∑ i, f i) := (Complex.exp_sum Finset.univ f).symm
    _ = Complex.exp ((∑ i, f i).re : ℂ) := congrArg Complex.exp hreal.symm
    _ = (Real.exp (∑ i, f i).re : ℂ) := (Complex.ofReal_exp _).symm

end Catalan.Runge
end
end


-- Catalan.Runge.RootReality
section
open scoped BigOperators ComplexConjugate
open NumberField
noncomputable section
namespace Catalan.Runge

variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

local instance realityGalFintype : Fintype (G p K) := Fintype.ofFinite _

lemma field_pow_injective (q : ℕ) [Fact q.Prime] (hpq : p ≠ q) (hq2 : q ≠ 2) :
    Function.Injective (fun a : K => a ^ q) := by
  intro a b hab
  have hq : q ≠ 0 := (Fact.out : q.Prime).ne_zero
  by_cases ha : a = 0
  · subst a
    have hb : b = 0 := eq_zero_of_pow_eq_zero (by simpa only [zero_pow hq] using hab.symm)
    exact hb.symm
  · have hb : b ≠ 0 := by
      intro hb
      apply ha
      apply eq_zero_of_pow_eq_zero
      simpa only [hb, zero_pow hq] using hab
    have heq : (Units.mk0 a ha) ^ q = (Units.mk0 b hb) ^ q := Units.ext hab
    exact congrArg (fun u : Kˣ => (u : K)) ((unit_pow_injective p K q hpq hq2) heq)

lemma iota_upow_eq_self_of_even (a : Kˣ) (Theta : R p K) (he : EvenCoefficients p K Theta) :
    ι p K ((upow p K a Theta : Kˣ) : K) = ((upow p K a Theta : Kˣ) : K) := by
  classical
  have hprod : ((upow p K a Theta : Kˣ) : K) = ∏ g : G p K, (g (a : K)) ^ Theta.coeff g := by
    rw [upow_fintype]
    change (Units.coeHom K) (∏ g : G p K, actUnit p K g a ^ Theta.coeff g) = _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro g _
    change ((actUnit p K g a ^ Theta.coeff g : Kˣ) : K) = (g (a : K)) ^ Theta.coeff g
    rw [Units.val_zpow_eq_zpow_val]
    rfl
  rw [hprod, map_prod]
  simp only [map_zpow₀]
  have hcoef (g : G p K) : Theta.coeff (ι p K * g) = Theta.coeff g := he g
  have hperm := Equiv.prod_comp (Equiv.mulLeft (ι p K))
    (fun g : G p K => (g (a : K)) ^ Theta.coeff g)
  change (∏ g : G p K, (ι p K * g) (a : K) ^ Theta.coeff (ι p K * g)) =
    ∏ g : G p K, (g (a : K)) ^ Theta.coeff g at hperm
  simpa only [AlgEquiv.mul_apply, hcoef] using hperm

lemma root_im_eq_zero_of_even (q : ℕ) [Fact q.Prime]
    (hp2 : p ≠ 2) (hpq : p ≠ q) (hq2 : q ≠ 2)
    (x : ℤ) (Theta : R p K) (he : EvenCoefficients p K Theta) (u : K)
    (hu : u ^ q = ((upow p K (xmζ p K x hp2) Theta : Kˣ) : K))
    (τ : K →+* ℂ) : (τ u).im = 0 := by
  have hi : ι p K u = u := by
    apply field_pow_injective p K q hpq hq2
    change (ι p K u) ^ q = u ^ q
    rw [← map_pow, hu]
    exact iota_upow_eq_self_of_even p K (xmζ p K x hp2) Theta he
  apply Complex.conj_eq_iff_im.mp
  rw [← A1e.iota_on_embeddings p K hp2 τ u, hi]

end Catalan.Runge
end
end


-- Catalan.Runge.RootEvaluation
section
open scoped BigOperators ComplexConjugate
open NumberField
noncomputable section
namespace Catalan.Runge

variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

local instance rootEvaluationGalFintype : Fintype (G p K) := Fintype.ofFinite _

def rungeFunction (q : ℕ) (Theta : R p K) (τ : K →+* ℂ) (z : ℂ) : ℂ :=
  ∏ g : G p K, (1 + (-τ (g (ζ p K))) * z) ^ (((Theta.coeff g : ℚ) / q : ℚ) : ℂ)

lemma norm_embedding_zeta_conj (τ : K →+* ℂ) (g : G p K) : ‖τ (g (ζ p K))‖ = 1 := by
  apply Complex.norm_eq_one_of_pow_eq_one (n := p) _ (Fact.out : p.Prime).ne_zero
  rw [← map_pow, ← map_pow, (ζ_spec p K).pow_eq_one, map_one, map_one]

lemma rungeFunction_positive_real (q : ℕ) (Theta : R p K) (hp2 : p ≠ 2)
    (he : EvenCoefficients p K Theta) (τ : K →+* ℂ) (t : ℝ) (ht : |t| < 1) :
    ∃ r : ℝ, 0 < r ∧ rungeFunction p K q Theta τ (t : ℂ) = (r : ℂ) := by
  apply binomialProduct_positive_real (G p K)
    (fun g => (Theta.coeff g : ℚ) / q) (fun g => -τ (g (ζ p K)))
    (Equiv.mulLeft (ι p K))
  · intro g
    change (Theta.coeff (ι p K * g) : ℚ) / q = (Theta.coeff g : ℚ) / q
    rw [he g]
  · intro g
    change -τ ((ι p K * g) (ζ p K)) = conj (-τ (g (ζ p K)))
    rw [AlgEquiv.mul_apply, A1e.iota_on_embeddings p K hp2 τ, map_neg]
  · intro g
    rw [norm_neg, norm_embedding_zeta_conj p K τ g]
  · exact ht

lemma rungeFunction_pow (q : ℕ) (hq : q ≠ 0) (Theta : R p K) (τ : K →+* ℂ) (z : ℂ) :
    rungeFunction p K q Theta τ z ^ q =
      ∏ g : G p K, (1 + (-τ (g (ζ p K))) * z) ^ Theta.coeff g := by
  classical
  rw [rungeFunction, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro g _
  rw [← Complex.cpow_mul_nat]
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have heq : (((Theta.coeff g : ℚ) / q : ℚ) : ℂ) * (q : ℂ) = (Theta.coeff g : ℂ) := by
    push_cast
    field_simp
  rw [heq, Complex.cpow_intCast]

lemma root_pow_eq_scaled_rungeFunction_pow (q : ℕ) (hq : q ≠ 0) (hp2 : p ≠ 2)
    (x : ℤ) (hx : x ≠ 0) (Theta : R p K) (hn : ∀ g, 0 ≤ Theta.coeff g)
    (m : ℕ) (hw : weight p K Theta = (m * q : ℕ)) (u : K)
    (hu : u ^ q = ((upow p K (xmζ p K x hp2) Theta : Kˣ) : K))
    (τ : K →+* ℂ) :
    (τ u) ^ q = ((x : ℂ) ^ m * rungeFunction p K q Theta τ ((x : ℂ)⁻¹)) ^ q := by
  classical
  let n : G p K → ℕ := fun g => (Theta.coeff g).toNat
  have hncast (g : G p K) : (n g : ℤ) = Theta.coeff g := Int.toNat_of_nonneg (hn g)
  have hsum : (∑ g : G p K, n g) = m * q := by
    have hs : (∑ g : G p K, (n g : ℤ)) = ((m * q : ℕ) : ℤ) := by
      simpa only [hncast, ← weight_eq_sum] using hw
    exact_mod_cast hs
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have hval : τ ((upow p K (xmζ p K x hp2) Theta : Kˣ) : K) =
      ∏ g : G p K, ((x : ℂ) - τ (g (ζ p K))) ^ n g := by
    rw [map_upow]
    apply Finset.prod_congr rfl
    intro g _
    rw [← hncast g, zpow_natCast]
    congr 1
    change τ (g ((x : K) - ζ p K)) = _
    rw [map_sub, map_sub, map_intCast, map_intCast]
  have hfun : rungeFunction p K q Theta τ ((x : ℂ)⁻¹) ^ q =
      ∏ g : G p K, (1 + (-τ (g (ζ p K))) * (x : ℂ)⁻¹) ^ n g := by
    rw [rungeFunction_pow p K q hq]
    apply Finset.prod_congr rfl
    intro g _
    rw [← hncast g, zpow_natCast]
  calc
    (τ u) ^ q = τ ((upow p K (xmζ p K x hp2) Theta : Kˣ) : K) := by rw [← map_pow, hu]
    _ = ∏ g : G p K, ((x : ℂ) - τ (g (ζ p K))) ^ n g := hval
    _ = ∏ g : G p K, ((x : ℂ) * (1 + (-τ (g (ζ p K))) * (x : ℂ)⁻¹)) ^ n g := by
      apply Finset.prod_congr rfl
      intro g _
      congr 1
      field_simp
      ring
    _ = (x : ℂ) ^ (∑ g : G p K, n g) *
        ∏ g : G p K, (1 + (-τ (g (ζ p K))) * (x : ℂ)⁻¹) ^ n g := by
      simp_rw [mul_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    _ = (x : ℂ) ^ (m * q) * rungeFunction p K q Theta τ ((x : ℂ)⁻¹) ^ q := by rw [hsum, hfun]
    _ = ((x : ℂ) ^ m * rungeFunction p K q Theta τ ((x : ℂ)⁻¹)) ^ q := by rw [mul_pow, pow_mul]

lemma root_eq_scaled_rungeFunction (q : ℕ) [Fact q.Prime]
    (hp2 : p ≠ 2) (hpq : p ≠ q) (hq2 : q ≠ 2)
    (x : ℤ) (hx : 1 < (|x| : ℝ)) (Theta : R p K)
    (hn : ∀ g, 0 ≤ Theta.coeff g) (he : EvenCoefficients p K Theta)
    (m : ℕ) (hw : weight p K Theta = (m * q : ℕ)) (u : K)
    (hu : u ^ q = ((upow p K (xmζ p K x hp2) Theta : Kˣ) : K))
    (τ : K →+* ℂ) :
    τ u = (x : ℂ) ^ m * rungeFunction p K q Theta τ ((x : ℂ)⁻¹) := by
  have hq : q.Prime := Fact.out
  have hx0 : x ≠ 0 := by intro hx0; subst x; norm_num at hx
  have hxR : 1 < |(x : ℝ)| := by exact_mod_cast hx
  have ht : |(x : ℝ)⁻¹| < 1 := by
    rw [abs_inv]
    exact (inv_lt_one₀ (by linarith : 0 < |(x : ℝ)|)).mpr hxR
  obtain ⟨r, hr, hfun⟩ := rungeFunction_positive_real p K q Theta hp2 he τ ((x : ℝ)⁻¹) ht
  have hfunC : rungeFunction p K q Theta τ ((x : ℂ)⁻¹) = (r : ℂ) := by simpa using hfun
  have huReal : (((τ u).re : ℝ) : ℂ) = τ u :=
    Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr
      (root_im_eq_zero_of_even p K q hp2 hpq hq2 x Theta he u hu τ))
  have hpower := root_pow_eq_scaled_rungeFunction_pow p K q hq.ne_zero hp2 x hx0 Theta hn m hw u hu τ
  rw [hfunC] at hpower
  have hpowerR : (τ u).re ^ q = ((x : ℝ) ^ m * r) ^ q := by
    apply Complex.ofReal_injective
    push_cast
    rw [huReal]
    exact hpower
  have hroot := (hq.odd_of_ne_two hq2).pow_injective hpowerR
  calc
    τ u = (((τ u).re : ℝ) : ℂ) := huReal.symm
    _ = (((x : ℝ) ^ m * r : ℝ) : ℂ) := congrArg Complex.ofReal hroot
    _ = (x : ℂ) ^ m * rungeFunction p K q Theta τ ((x : ℂ)⁻¹) := by rw [hfunC]; push_cast; rfl

end Catalan.Runge
end
end


-- Catalan.Runge.TailBound
section
open scoped BigOperators Classical
noncomputable section
namespace Catalan.Runge

lemma multichoose_tail_le (m j : ℕ) (hm : 0 < m) :
    Nat.multichoose m (m + 1 + j) ≤
      (2 * m).choose (m + 1) * Nat.multichoose (2 * m + 1) j := by
  have hj : j ≤ m + 1 + j := by omega
  have hchoose := Nat.choose_mul (n := 2*m+j) (k := m+1+j) (s := j) hj
  have hleft : Nat.multichoose m (m+1+j) = (2*m+j).choose (m+1+j) := by
    rw [Nat.multichoose_eq]
    congr 2
    omega
  have hright : Nat.multichoose (2*m+1) j = (2*m+j).choose j := by
    rw [Nat.multichoose_eq]
    congr 2
    omega
  calc
    Nat.multichoose m (m + 1 + j) ≤
        Nat.multichoose m (m + 1 + j) * (m + 1 + j).choose j := by
      exact Nat.le_mul_of_pos_right _ (Nat.choose_pos hj)
    _ = (2*m).choose (m+1) * Nat.multichoose (2*m+1) j := by
      rw [hleft, hright]
      rw [hchoose]
      have hs : (2*m+j).choose j = (2*m+j).choose (2*m) := by
        simpa only [Nat.add_comm] using
          (Nat.choose_symm_add (a := 2*m) (b := j)).symm
      rw [show 2*m+j-j = 2*m by omega,
        show m+1+j-j = m+1 by omega, hs]
      ring

private lemma tsum_nat_add_sub_sum_range
    {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G]
    (f : ℕ → G) (k : ℕ) {v : G} (hsum : HasSum f v) :
    (∑' j : ℕ, f (j + k)) = v - ∑ j ∈ Finset.range k, f j := by
  apply (eq_sub_iff_add_eq).2
  rw [← hsum.tsum_eq]
  simpa [add_comm] using hsum.summable.sum_add_tsum_nat_add k

private lemma complex_norm_tsum_le {f : ℕ → ℂ}
    (hf : Summable (fun j => ‖f j‖)) :
    ‖∑' j, f j‖ ≤ ∑' j, ‖f j‖ :=
  norm_tsum_le_tsum_norm hf

private lemma summable_nat_add_complex {f : ℕ → ℂ} (k : ℕ)
    (hf : Summable f) : Summable (fun j ↦ f (j + k)) :=
  (summable_nat_add_iff k).2 hf

private lemma norm_summable_complex {f : ℕ → ℂ} (hf : Summable f) :
    Summable (fun j ↦ ‖f j‖) :=
  hf.norm

lemma norm_series_tail_le
    (m : ℕ) (hm : 0 < m) (c : ℕ → ℂ) (z v : ℂ) (hz : ‖z‖ < 1)
    (hc : ∀ k, ‖c k‖ ≤ (Nat.multichoose m k : ℝ))
    (hsum : HasSum (fun k : ℕ => c k * z ^ k) v) :
    ‖v - ∑ k ∈ Finset.range (m + 1), c k * z ^ k‖ ≤
      ((2 * m).choose (m + 1) : ℝ) * ‖z‖ ^ (m + 1) / (1 - ‖z‖) ^ (2 * m + 1) := by
  let r : ℝ := ‖z‖
  let C : ℝ := ((2*m).choose (m+1) : ℝ)
  have hr : r < 1 := hz
  have hr0 : 0 ≤ r := norm_nonneg _
  have htail :=
    tsum_nat_add_sub_sum_range (fun k ↦ c k * z ^ k) (m+1) hsum
  have hsTail := summable_nat_add_complex (m+1) hsum.summable
  have hnormTail := norm_summable_complex hsTail
  have hnorm := complex_norm_tsum_le hnormTail
  have hmc2 (j : ℕ) : Nat.multichoose (2*m+1) j =
      (j + 2*m).choose (2*m) := by
    rw [Nat.multichoose_eq]
    have h : 2*m+1+j-1 = 2*m+j := by omega
    rw [h]
    have hs : (2*m+j).choose j = (2*m+j).choose (2*m) := by
      simpa only [Nat.add_comm] using
        (Nat.choose_symm_add (a := 2*m) (b := j)).symm
    rw [hs]
    congr 1
    omega
  have hbound (j : ℕ) :
      ‖c (j + (m+1)) * z ^ (j + (m+1))‖ ≤
        C * r ^ (m+1) * ((j+2*m).choose (2*m) : ℝ) * r^j := by
    have hmc := multichoose_tail_le m j hm
    calc
      ‖c (j + (m+1)) * z ^ (j + (m+1))‖ =
          ‖c (j + (m+1))‖ * r ^ (j + (m+1)) := by
            rw [norm_mul, norm_pow]
      _ ≤ (Nat.multichoose m (j + (m+1)) : ℝ) * r ^ (j + (m+1)) := by
            gcongr
            exact hc _
      _ ≤ (C * Nat.multichoose (2*m+1) j : ℝ) * r ^ (j + (m+1)) := by
            have hmc' :
                (Nat.multichoose m (j + (m+1)) : ℝ) ≤
                  C * (Nat.multichoose (2*m+1) j : ℝ) := by
              have hmcN : Nat.multichoose m (j + (m+1)) ≤
                    (2*m).choose (m+1) * Nat.multichoose (2*m+1) j := by
                simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hmc
              dsimp [C]
              exact_mod_cast hmcN
            gcongr
      _ = C * r ^ (m+1) * ((j+2*m).choose (2*m) : ℝ) * r^j := by
            rw [hmc2]
            rw [pow_add]
            ring
  have hgeo := hasSum_choose_mul_geometric_of_norm_lt_one (k := 2*m) (r := r)
    (by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr)
  have hgeoSummable : Summable (fun j : ℕ =>
      ((j+2*m).choose (2*m) : ℝ) * r^j) := by
    exact hgeo.summable
  have hupper : Summable (fun j : ℕ =>
      C * r ^ (m+1) * ((j+2*m).choose (2*m) : ℝ) * r^j) := by
    simpa only [mul_assoc] using hgeoSummable.mul_left (C * r^(m+1))
  have hsumBound := hnorm.trans (hnormTail.tsum_le_tsum hbound hupper)
  have hupperTsum :
      (∑' j : ℕ, C * r ^ (m+1) * ((j+2*m).choose (2*m) : ℝ) * r^j) =
        C * r^(m+1) * (1 / (1-r)^(2*m+1)) := by
    have hts := hgeoSummable.tsum_mul_left (C * r^(m+1))
    rw [hgeo.tsum_eq] at hts
    simpa [mul_assoc] using hts
  rw [hupperTsum] at hsumBound
  have hfinal :
      C * r ^ (m+1) * (1 / (1-r)^(2*m+1)) =
        C * r^(m+1) / (1-r)^(2*m+1) := by
    ring
  rw [hfinal] at hsumBound
  calc
    ‖v - ∑ k ∈ Finset.range (m + 1), c k * z ^ k‖ =
        ‖∑' j : ℕ, c (j + (m+1)) * z ^ (j + (m+1))‖ := by rw [htail]
    _ ≤ C * r ^ (m+1) / (1-r)^(2*m+1) := by simpa [C, r] using hsumBound
    _ = ((2 * m).choose (m + 1) : ℝ) * ‖z‖ ^ (m + 1) /
        (1 - ‖z‖) ^ (2 * m + 1) := by rfl

end Catalan.Runge
end
end


-- Catalan.Runge.Estimate
section
open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan.Runge

variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

local instance estimateGalFintype : Fintype (G p K) := Fintype.ofFinite _

lemma rungeCoeff_norm_le (q : ℕ) (hq : q ≠ 0) (Theta : R p K)
    (hn : ∀ g, 0 ≤ Theta.coeff g) (m : ℕ)
    (hw : weight p K Theta = (m * q : ℕ)) (τ : K →+* ℂ) (k : ℕ) :
    ‖τ (rungeCoeff p K q Theta k)‖ ≤ (Nat.multichoose m k : ℝ) := by
  rw [map_rungeCoeff_eq_binomialProductCoeff]
  apply norm_binomialProductCoeff_le_multichoose
  · intro g
    exact div_nonneg (by exact_mod_cast hn g) (Nat.cast_nonneg q)
  · intro g
    rw [norm_neg, norm_embedding_zeta_conj p K τ g]
  · rw [← Finset.sum_div]
    have hsumZ : (∑ g : G p K, Theta.coeff g) = ((m * q : ℕ) : ℤ) := by
      simpa only [← weight_eq_sum] using hw
    have hsumQ : (∑ g : G p K, (Theta.coeff g : ℚ)) = (m : ℚ) * (q : ℚ) := by
      exact_mod_cast hsumZ
    rw [hsumQ, mul_div_cancel_right₀ _ (by exact_mod_cast hq : (q : ℚ) ≠ 0)]

lemma hasSum_rungeCoeff (q : ℕ) (Theta : R p K) (τ : K →+* ℂ)
    (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun k : ℕ => τ (rungeCoeff p K q Theta k) * z ^ k)
      (rungeFunction p K q Theta τ z) := by
  have hs := hasSum_binomialProductCoeff (G p K)
    (fun g => (Theta.coeff g : ℚ) / q) (fun g => -τ (g (ζ p K)))
    (fun g => by rw [norm_neg, norm_embedding_zeta_conj p K τ g]) z hz
  simpa only [← map_rungeCoeff_eq_binomialProductCoeff, rungeFunction] using hs

lemma runge_estimate (q : ℕ) (hq : q.Prime) (hq7 : 7 ≤ q)
    (hp2 : p ≠ 2) (hpq : p ≠ q) (x : ℤ) (hx : 1 < (|x| : ℝ))
    (Theta : R p K) (hn : ∀ g, 0 ≤ Theta.coeff g)
    (he : EvenCoefficients p K Theta) (m : ℕ) (hm : 0 < m)
    (hw : weight p K Theta = (m * q : ℕ)) (u : K)
    (hu : u ^ q = ((upow p K (xmζ p K x hp2) Theta : Kˣ) : K)) :
    ∀ τ : K →+* ℂ,
      ‖τ ((q : K) ^ D q m * u - rungeApprox p K q Theta m x)‖ ≤
        errorBound q m (|x| : ℝ) := by
  intro τ
  have instQPrime : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by omega
  have hx0 : x ≠ 0 := by intro hx0; subst x; norm_num at hx
  have hXpos : (0 : ℝ) < (|x| : ℝ) := by linarith
  have hnormx : ‖(x : ℂ)‖ = (|x| : ℝ) := by simp
  have hnormz : ‖(x : ℂ)⁻¹‖ = (|x| : ℝ)⁻¹ := by rw [norm_inv, hnormx]
  have hz : ‖(x : ℂ)⁻¹‖ < 1 := by
    rw [hnormz]
    exact (inv_lt_one₀ hXpos).mpr hx
  have hs := hasSum_rungeCoeff p K q Theta τ ((x : ℂ)⁻¹) hz
  have htail := norm_series_tail_le m hm (fun k => τ (rungeCoeff p K q Theta k))
    ((x : ℂ)⁻¹) (rungeFunction p K q Theta τ ((x : ℂ)⁻¹)) hz
    (rungeCoeff_norm_le p K q hq.ne_zero Theta hn m hw τ) hs
  have hroot := root_eq_scaled_rungeFunction p K q hp2 hpq hq2 x hx Theta hn he m hw u hu τ
  have hdelta : τ ((q : K) ^ D q m * u - rungeApprox p K q Theta m x) =
      ((q : ℂ) ^ D q m * (x : ℂ) ^ m) *
        (rungeFunction p K q Theta τ ((x : ℂ)⁻¹) -
          ∑ k ∈ Finset.range (m + 1), τ (rungeCoeff p K q Theta k) * ((x : ℂ)⁻¹) ^ k) := by
    rw [map_sub, map_mul, map_pow, map_natCast, map_rungeApprox p K q Theta m x hx0 τ, hroot]
    ring
  rw [hdelta, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, hnormx]
  calc
    _ ≤ (q : ℝ) ^ D q m * (|x| : ℝ) ^ m *
        (((2 * m).choose (m + 1) : ℝ) * (|x| : ℝ)⁻¹ ^ (m + 1) /
          (1 - (|x| : ℝ)⁻¹) ^ (2 * m + 1)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [hnormz] using htail
    _ = errorBound q m (|x| : ℝ) := scale_tail_eq_errorBound q m (|x| : ℝ) hx

end Catalan.Runge
end
end


-- Catalan.Runge.SmallConjugates
section
open NumberField
noncomputable section
namespace Catalan.Runge

lemma small_conjugates_zero (K : Type*) [Field K] [NumberField K] (a : 𝓞 K)
    (ha : ∀ τ : K →+* ℂ, ‖τ (a : K)‖ < 1) : a = 0 := by
  by_contra hne
  obtain ⟨τ, hτ⟩ := NumberField.exists_conjugate_one_le_norm hne
  exact (not_le_of_gt (ha τ)) hτ

end Catalan.Runge
end
end


-- Catalan.Runge.IntegralApproximation
section
open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan.Runge

lemma D_strictMono (q : ℕ) (hq : q.Prime) : StrictMono (D q) := by
  let instPrimeQ : Fact q.Prime := ⟨hq⟩
  apply strictMono_nat_of_lt_succ
  intro k
  simp only [D, casselsDenExp, Nat.factorial_succ,
    Nat.padicValNat_def, Nat.multiplicity_mul (Nat.succ_ne_zero k) (Nat.factorial_ne_zero k)]
  omega

section Cyclotomic
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma integral_rungeApprox (q : ℕ) (hq : q.Prime) (Theta : R p K)
    (hn : ∀ g, 0 ≤ Theta.coeff g) (m : ℕ) (x : ℤ) :
    IsIntegral ℤ (rungeApprox p K q Theta m x) := by
  rw [rungeApprox, Finset.mul_sum]
  apply IsIntegral.sum
  intro k hk
  have hkm : k ≤ m := Finset.mem_range_succ_iff.mp hk
  have hD : D q k ≤ D q m := (D_strictMono q hq).monotone hkm
  have hcoeff := (runge_coeff_integral p K q hq Theta hn k).2
  have hnat : IsIntegral ℤ (q : K) := isIntegral_natCast q
  have hscaled : IsIntegral ℤ
      ((q : K) ^ D q m * rungeCoeff p K q Theta k) := by
    rw [← Nat.sub_add_cancel hD, pow_add, mul_assoc]
    exact (hnat.pow (D q m - D q k)).mul hcoeff
  rw [← mul_assoc]
  exact hscaled.mul ((isIntegral_intCast x).pow (m - k))

lemma scaled_root_eq_rungeApprox (q : ℕ) (hq : q.Prime) (hq7 : 7 ≤ q)
    (hp2 : p ≠ 2) (hpq : p ≠ q) (x : ℤ)
    (hx : (q : ℝ) ^ (p - 1) < (|x| : ℝ))
    (Theta : R p K) (hn : ∀ g, 0 ≤ Theta.coeff g)
    (he : EvenCoefficients p K Theta) (m : ℕ) (hm : 0 < m) (hmp : 2 * m ≤ p - 1)
    (hw : weight p K Theta = (m * q : ℕ)) (u : K)
    (hu : u ^ q = ((upow p K (xmζ p K x hp2) Theta : Kˣ) : K)) :
    (q : K) ^ D q m * u = rungeApprox p K q Theta m x := by
  have huInt : IsIntegral ℤ u := by
    apply IsIntegral.of_pow hq.pos
    rw [hu]
    exact integral_upow_xmζ_of_nonneg p K x hp2 Theta hn
  have hnat : IsIntegral ℤ (q : K) := isIntegral_natCast q
  have hdelta : IsIntegral ℤ
      ((q : K) ^ D q m * u - rungeApprox p K q Theta m x) :=
    ((hnat.pow (D q m)).mul huInt).sub (integral_rungeApprox p K q hq Theta hn m x)
  let delta : 𝓞 K := ⟨(q : K) ^ D q m * u - rungeApprox p K q Theta m x, hdelta⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_le
  have hx1 : 1 < (|x| : ℝ) := (one_le_pow₀ hq1).trans_lt hx
  have hzero : delta = 0 := by
    apply small_conjugates_zero K delta
    intro τ
    exact (runge_estimate p K q hq hq7 hp2 hpq x hx1 Theta hn he m hm hw u hu τ).trans_lt
      (error_lt_one p q m (|x| : ℝ) hq hq7 hm hmp hx)
  have hz := congrArg (fun a : 𝓞 K => (a : K)) hzero
  change (q : K) ^ D q m * u - rungeApprox p K q Theta m x = 0 at hz
  exact sub_eq_zero.mp hz

end Cyclotomic
end Catalan.Runge
end
end


-- Catalan.Runge.ReducedQuotient
section
open NumberField
noncomputable section
namespace Catalan.Runge

variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

private lemma dvd_of_dvd_qpow (q : ℕ) (hq : q.Prime) (hpq : p ≠ q)
    (a : 𝓞 K) (j : ℕ) (h : (q : 𝓞 K) ∣ a ^ (q ^ j)) :
    (q : 𝓞 K) ∣ a := by
  obtain ⟨F, hF⟩ := A1e.cyclotomic_frobenius_lift p K q hq hpq
  induction j with
  | zero => simpa using h
  | succ j ih =>
      let b := a ^ (q ^ j)
      have hpow : (q : 𝓞 K) ∣ b ^ q := by
        have he : q ^ (Nat.succ j) = q ^ j * q := by rw [pow_succ]
        simpa [b, he, pow_mul] using h
      have hFb : (q : 𝓞 K) ∣ F b := by
        have hh := dvd_sub hpow (hF b)
        simpa only [sub_sub_cancel] using hh
      obtain ⟨c, hc⟩ := hFb
      have hb : (q : 𝓞 K) ∣ b := by
        refine ⟨F.symm c, ?_⟩
        simpa only [map_mul, map_natCast, RingEquiv.symm_apply_apply] using
          congrArg F.symm hc
      exact ih (by simpa [b] using hb)

lemma cyclotomic_prime_dvd_of_dvd_pow (q : ℕ) (hq : q.Prime) (hpq : p ≠ q)
    (a : 𝓞 K) (n : ℕ) (h : (q : 𝓞 K) ∣ a ^ n) : (q : 𝓞 K) ∣ a := by
  let j := Nat.clog q n
  have hnj : n ≤ q ^ j := by
    exact Nat.le_pow_clog hq.one_lt n
  obtain ⟨c, hc⟩ := h
  have hpow : (q : 𝓞 K) ∣ a ^ (q ^ j) := by
    refine ⟨c * a ^ (q ^ j - n), ?_⟩
    calc
      a ^ (q ^ j) = a ^ n * a ^ (q ^ j - n) := by
        rw [← pow_add, Nat.add_sub_of_le hnj]
      _ = (q : 𝓞 K) * c * a ^ (q ^ j - n) := by rw [hc]
      _ = (q : 𝓞 K) * (c * a ^ (q ^ j - n)) := by ring
  exact dvd_of_dvd_qpow p K q hq hpq a j hpow

lemma isReduced_cyclotomic_quotient (q : ℕ) (hq : q.Prime) (hpq : p ≠ q) :
    IsReduced (𝓞 K ⧸ Ideal.span {(q : 𝓞 K)}) := by
  let I : Ideal (𝓞 K) := Ideal.span {(q : 𝓞 K)}
  have hred : IsReduced (𝓞 K ⧸ I) := by
    constructor
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨n, hn⟩ := hx
    have hmem : a ^ n ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      simpa only [map_pow] using hn
    have hdiv : (q : 𝓞 K) ∣ a ^ n :=
      Ideal.mem_span_singleton.mp hmem
    have hdiva := cyclotomic_prime_dvd_of_dvd_pow p K q hq hpq a n hdiv
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.mem_span_singleton.mpr hdiva
  simpa only [I] using hred

end Catalan.Runge
end
end


-- Catalan.Runge.Normalized
section
open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan.Runge

variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

local instance normalizedGalFintype : Fintype (G p K) := Fintype.ofFinite _

lemma integral_leadingCoeff_of_scaled_root (q : ℕ) (hq : q.Prime)
    (Theta : R p K) (hn : ∀ g, 0 ≤ Theta.coeff g) (m : ℕ) (x : ℤ) (u : K)
    (hu : IsIntegral ℤ u)
    (hscaled : (q : K) ^ D q m * u = rungeApprox p K q Theta m x) :
    IsIntegral ℤ ((q : K) ^ (D q m - 1) * rungeCoeff p K q Theta m) := by
  have hqK : (q : K) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hsum : u = ∑ k ∈ Finset.range (m + 1), rungeCoeff p K q Theta k * (x : K) ^ (m - k) := by
    apply mul_left_cancel₀ (pow_ne_zero (D q m) hqK)
    exact hscaled
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one] at hsum
  have hlead : rungeCoeff p K q Theta m =
      u - ∑ k ∈ Finset.range m, rungeCoeff p K q Theta k * (x : K) ^ (m - k) := by
    linear_combination -hsum
  have hnat : IsIntegral ℤ (q : K) := isIntegral_natCast q
  rw [hlead, mul_sub, Finset.mul_sum]
  apply ((hnat.pow (D q m - 1)).mul hu).sub
  apply IsIntegral.sum
  intro k hk
  have hD : D q k ≤ D q m - 1 := by
    have hlt := D_strictMono q hq (Finset.mem_range.mp hk)
    omega
  have hcoeff := (runge_coeff_integral p K q hq Theta hn k).2
  have hscaledk : IsIntegral ℤ ((q : K) ^ (D q m - 1) * rungeCoeff p K q Theta k) := by
    rw [← Nat.sub_add_cancel hD, pow_add, mul_assoc]
    exact (hnat.pow (D q m - 1 - D q k)).mul hcoeff
  rw [← mul_assoc]
  exact hscaledk.mul ((isIntegral_intCast x).pow (m - k))

lemma runge_normalized (q : ℕ) (hq : q.Prime) (hq7 : 7 ≤ q)
    (hp2 : p ≠ 2) (hpq : p ≠ q) (x : ℤ)
    (hx : (q : ℝ) ^ (p - 1) < (|x| : ℝ))
    (Theta : R p K) (hn : ∀ g, 0 ≤ Theta.coeff g)
    (he : EvenCoefficients p K Theta) (m : ℕ) (hm : 0 < m) (hmp : 2 * m ≤ p - 1)
    (hw : weight p K Theta = (m * q : ℕ))
    (hu : ∃ u : K, u ^ q = ((upow p K (xmζ p K x hp2) Theta : Kˣ) : K)) :
    reduceFull p K q Theta = 0 := by
  classical
  obtain ⟨u, hu⟩ := hu
  have huInt : IsIntegral ℤ u := by
    apply IsIntegral.of_pow hq.pos
    rw [hu]
    exact integral_upow_xmζ_of_nonneg p K x hp2 Theta hn
  have hscaled := scaled_root_eq_rungeApprox p K q hq hq7 hp2 hpq x hx Theta hn he m hm hmp hw u hu
  have hlead := integral_leadingCoeff_of_scaled_root p K q hq Theta hn m x u huInt hscaled
  let A : 𝓞 K := ⟨(q : K) ^ (D q m - 1) * rungeCoeff p K q Theta m, hlead⟩
  have hDpos : 0 < D q m := by dsimp only [D, casselsDenExp]; omega
  have hfactor : (q : K) ^ m * (m.factorial : K) * rungeCoeff p K q Theta m =
      (q : K) * ((casselsFactorialCore q m : K) * (A : K)) := by
    obtain ⟨_, hfac, _, _⟩ := cassels_factorial_core_spec q m hq
    have hfacK : (m.factorial : K) = (q : K) ^ padicValNat q m.factorial * casselsFactorialCore q m := by
      exact_mod_cast hfac
    have hpow : (q : K) ^ D q m = (q : K) * (q : K) ^ (D q m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ D q m)]
    calc
      _ = (casselsFactorialCore q m : K) * ((q : K) ^ D q m * rungeCoeff p K q Theta m) := by
        rw [hfacK]
        dsimp only [D, casselsDenExp]
        rw [pow_add]
        ring
      _ = _ := by
        rw [hpow]
        change (casselsFactorialCore q m : K) *
          ((q : K) * (q : K) ^ (D q m - 1) * rungeCoeff p K q Theta m) =
          (q : K) * ((casselsFactorialCore q m : K) *
            ((q : K) ^ (D q m - 1) * rungeCoeff p K q Theta m))
        ring
  obtain ⟨w, hres⟩ := runge_coeff_residue p K q hq Theta hn m
  let S : 𝓞 K := ∑ g : G p K, (Theta.coeff g : 𝓞 K) * zetaConjInt p K g
  have hS : (S : K) = ∑ g : G p K, (Theta.coeff g : K) * g (ζ p K) := by
    change algebraMap (𝓞 K) K S = _
    simp only [S, map_sum, map_mul, map_intCast]
    rfl
  have hdiv : (q : 𝓞 K) ∣ (-S) ^ m := by
    refine ⟨(casselsFactorialCore q m : 𝓞 K) * A - w, ?_⟩
    apply RingOfIntegers.coe_injective
    change (-(S : K)) ^ m = (q : K) * ((casselsFactorialCore q m : K) * (A : K) - (w : K))
    rw [hS]
    linear_combination hfactor - hres
  have hSdiv : (q : 𝓞 K) ∣ S := by
    simpa only [dvd_neg] using cyclotomic_prime_dvd_of_dvd_pow p K q hq hpq (-S) m hdiv
  apply (reduceFull_eq_zero_iff p K q Theta).mpr
  exact dvd_coeff_of_dvd_zeta_sum p K q Theta hSdiv

end Catalan.Runge
end
end


-- Catalan.Runge.PowerTransport
section
open NumberField
noncomputable section
namespace Catalan.Runge

variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma reduceFull_eq_iff_exists_nsmul (q : ℕ) (Theta Psi : R p K) :
    reduceFull p K q Theta = reduceFull p K q Psi ↔
      ∃ U : R p K, Theta = Psi + q • U := by
  constructor
  · intro heq
    have hzero : reduceFull p K q (Theta - Psi) = 0 := by
      rw [map_sub, heq, sub_self]
    have hdiv : ∀ g : G p K, (q : ℤ) ∣ (Theta - Psi).coeff g :=
      (reduceFull_eq_zero_iff p K q (Theta - Psi)).mp hzero
    let f : ℤ → ℤ := fun z => z / (q : ℤ)
    have hfzero : f 0 = 0 := by simp [f]
    let U : R p K := MonoidAlgebra.ofCoeff
      ((Theta - Psi).coeff.mapRange f hfzero)
    have hqU : q • U = Theta - Psi := by
      apply MonoidAlgebra.coeff_injective
      apply Finsupp.ext
      intro g
      have hg := hdiv g
      have hg' : (q : ℤ) ∣ Theta.coeff g - Psi.coeff g := by
        simpa only [MonoidAlgebra.coeff_sub, Finsupp.sub_apply] using hg
      have hqg : (q : ℤ) * f ((Theta - Psi).coeff g) =
          (Theta - Psi).coeff g := by
        dsimp [f]
        simpa only [Int.mul_comm] using Int.ediv_mul_cancel hg'
      rw [MonoidAlgebra.coeff_smul]
      change q • f ((Theta - Psi).coeff g) = (Theta - Psi).coeff g
      rw [show q • f ((Theta - Psi).coeff g) =
        (q : ℤ) * f ((Theta - Psi).coeff g) by simp [nsmul_eq_mul], hqg]
    refine ⟨U, ?_⟩
    rw [hqU]
    abel
  · rintro ⟨U, hU⟩
    rw [hU, map_add, map_nsmul]
    have hzero : q • reduceFull p K q U = 0 := by
      apply MonoidAlgebra.coeff_injective
      apply Finsupp.ext
      intro g
      rw [MonoidAlgebra.coeff_smul]
      simp
    rw [hzero, add_zero]

lemma upow_nsmul (a : Kˣ) (Theta : R p K) (q : ℕ) :
    upow p K a (q • Theta) = upow p K a Theta ^ q := by
  have h := (upowAddHom p K a).map_nsmul q Theta
  change Additive.ofMul (upow p K a (q • Theta)) =
    q • Additive.ofMul (upow p K a Theta) at h
  simpa only [toMul_ofMul, toMul_nsmul] using congrArg Additive.toMul h

lemma root_of_reduceFull_eq (q : ℕ) (hp2 : p ≠ 2) (x : ℤ) (Theta Psi : R p K)
    (heq : reduceFull p K q Theta = reduceFull p K q Psi)
    (hu : ∃ u : K, u ^ q = ((upow p K (xmζ p K x hp2) Psi : Kˣ) : K)) :
    ∃ u : K, u ^ q = ((upow p K (xmζ p K x hp2) Theta : Kˣ) : K) := by
  obtain ⟨U, hU⟩ := (reduceFull_eq_iff_exists_nsmul p K q Theta Psi).mp heq
  let a : Kˣ := xmζ p K x hp2
  obtain ⟨u, hu0⟩ := hu
  have hu : u ^ q = ((upow p K a Psi : Kˣ) : K) := by
    simpa [a] using hu0
  have hpow : upow p K a Theta =
      upow p K a Psi * upow p K a U ^ q := by
    rw [hU, upow_add, upow_nsmul]
  refine ⟨u * ((upow p K a U : Kˣ) : K), ?_⟩
  rw [mul_pow, hu]
  simpa only [Units.val_pow_eq_pow_val, Units.val_mul] using
    (congrArg Units.val hpow).symm

lemma root_of_reduceFull_eq_or_neg (q : ℕ) (hp2 : p ≠ 2) (x : ℤ) (Theta Psi : R p K)
    (heq : reduceFull p K q Theta = reduceFull p K q Psi ∨
      reduceFull p K q Theta = -reduceFull p K q Psi)
    (hu : ∃ u : K, u ^ q = ((upow p K (xmζ p K x hp2) Psi : Kˣ) : K)) :
    ∃ u : K, u ^ q = ((upow p K (xmζ p K x hp2) Theta : Kˣ) : K) := by
  rcases heq with heq | heq
  · exact root_of_reduceFull_eq p K q hp2 x Theta Psi heq hu
  · have hneg : reduceFull p K q Theta = reduceFull p K q (-Psi) := by
      rw [map_neg]
      simpa only [heq]
    obtain ⟨U, hU⟩ :=
      (reduceFull_eq_iff_exists_nsmul p K q Theta (-Psi)).mp hneg
    let a : Kˣ := xmζ p K x hp2
    obtain ⟨u, hu0⟩ := hu
    have hu : u ^ q = ((upow p K a Psi : Kˣ) : K) := by
      simpa [a] using hu0
    have hpow : upow p K a Theta =
        upow p K a (-Psi) * upow p K a U ^ q := by
      rw [hU, upow_add, upow_nsmul]
    refine ⟨((upow p K a U : Kˣ) : K) / u, ?_⟩
    rw [div_pow, hu, hpow, upow_neg]
    simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

end Catalan.Runge
end
end


-- Catalan.Runge.FullInjective
section
open NumberField
noncomputable section
namespace Catalan.Runge
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma normalize_full_relation (q : ℕ) (hq : q.Prime) (hp2 : p ≠ 2) (x : ℤ)
    (Theta : R p K)
    (he : ∀ g : G p K,
      (Theta.coeff (ι p K * g) : ZMod q) = (Theta.coeff g : ZMod q))
    (hw : (weight p K Theta : ZMod q) = 0) (hne : reduceFull p K q Theta ≠ 0)
    (hu : ∃ u : K, u ^ q = ((upow p K (xmζ p K x hp2) Theta : Kˣ) : K)) :
    ∃ (Psi : R p K) (m : ℕ),
      (∀ g, 0 ≤ Psi.coeff g) ∧ EvenCoefficients p K Psi ∧
      0 < m ∧ 2 * m ≤ p - 1 ∧ weight p K Psi = (m * q : ℕ) ∧
      reduceFull p K q Psi ≠ 0 ∧
      ∃ u : K, u ^ q = ((upow p K (xmζ p K x hp2) Psi : Kˣ) : K) := by
  obtain ⟨Psi, m, hn, he', hm, hmp, hw', hne', heq⟩ :=
    exists_bounded_even_lift p K q hq Theta he hw hne
  exact ⟨Psi, m, hn, he', hm, hmp, hw', hne',
    root_of_reduceFull_eq_or_neg p K q hp2 x Psi Theta heq hu⟩

lemma runge_full_injective (q : ℕ) (hq : q.Prime) (hq7 : 7 ≤ q)
    (hp2 : p ≠ 2) (hpq : p ≠ q) (x : ℤ)
    (hx : (q : ℝ) ^ (p - 1) < (|x| : ℝ)) (Theta : R p K)
    (he : ∀ g : G p K,
      (Theta.coeff (ι p K * g) : ZMod q) = (Theta.coeff g : ZMod q))
    (hw : (weight p K Theta : ZMod q) = 0)
    (hu : ∃ u : K, u ^ q = ((upow p K (xmζ p K x hp2) Theta : Kˣ) : K)) :
    reduceFull p K q Theta = 0 := by
  by_contra hne
  obtain ⟨Psi, m, hn, he', hm, hmp, hw', hne', hu'⟩ :=
    normalize_full_relation p K q hq hp2 x Theta he hw hne hu
  exact hne' (runge_normalized p K q hq hq7 hp2 hpq x hx Psi hn he' m hm hmp hw' hu')

lemma runge_full_injective_of_solution (q : ℕ) (hq : q.Prime) (hq7 : 7 ≤ q)
    (hqp : q < p) (hp2 : p ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) (Theta : R p K)
    (he : ∀ g : G p K,
      (Theta.coeff (ι p K * g) : ZMod q) = (Theta.coeff g : ZMod q))
    (hw : (weight p K Theta : ZMod q) = 0)
    (hu : ∃ u : K, u ^ q = ((upow p K (xmζ p K x hp2) Theta : Kˣ) : K)) :
    reduceFull p K q Theta = 0 :=
  runge_full_injective p K q hq hq7 hp2 (ne_of_gt hqp) x
    (cassels_growth p q Fact.out hq hq7 hqp x y hx hy h) Theta he hw hu

end Catalan.Runge
end
end


-- Catalan.CaseOne.AnnihilatorDuality
section
noncomputable section
namespace Catalan.UnitReduction
variable {R : Type*} [CommRing R] [IsSemisimpleRing R]

omit [IsSemisimpleRing R] in
private lemma annihilator_span_idempotent (e : R) (he : IsIdempotentElem e) :
    (Ideal.span ({e} : Set R)).annihilator = Ideal.span ({1 - e} : Set R) := by
  ext x
  rw [Submodule.mem_annihilator_span_singleton, Submodule.mem_span_singleton]
  simp only [smul_eq_mul]
  constructor
  · intro hx
    refine ⟨x, ?_⟩
    rw [mul_sub, mul_one, hx, sub_zero]
  · rintro ⟨a, rfl⟩
    rw [mul_assoc, he.one_sub_mul_self, mul_zero]

lemma semisimple_ideal_double_annihilator (I : Ideal R) :
    I.annihilator.annihilator = I := by
  obtain ⟨e, he, rfl⟩ := IsSemisimpleRing.ideal_eq_span_idempotent I
  rw [annihilator_span_idempotent e he, annihilator_span_idempotent (1 - e) he.one_sub,
    sub_sub_cancel]

lemma semisimple_ideal_annihilator_mul (I J : Ideal R) :
    (I * J).annihilator = I.annihilator ⊔ J.annihilator := by
  obtain ⟨e, he, rfl⟩ := IsSemisimpleRing.ideal_eq_span_idempotent I
  obtain ⟨f, hf, rfl⟩ := IsSemisimpleRing.ideal_eq_span_idempotent J
  rw [Ideal.span_singleton_mul_span_singleton, annihilator_span_idempotent (e * f) (he.mul hf),
    annihilator_span_idempotent e he, annihilator_span_idempotent f hf]
  apply le_antisymm
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    apply Submodule.mem_sup.mpr
    refine ⟨1 - e, Ideal.subset_span (by simp), e * (1 - f),
      Ideal.mul_mem_left _ e (Ideal.subset_span (by simp)), ?_⟩
    ring
  · apply sup_le
    · apply (Ideal.span_singleton_le_iff_mem _).mpr
      apply Submodule.mem_span_singleton.mpr
      refine ⟨1 - e, ?_⟩
      change (1 - e) * (1 - e * f) = 1 - e
      calc
        (1 - e) * (1 - e * f) = (1 - e) - ((1 - e) * e) * f := by ring
        _ = 1 - e := by rw [he.one_sub_mul_self, zero_mul, sub_zero]
    · apply (Ideal.span_singleton_le_iff_mem _).mpr
      apply Submodule.mem_span_singleton.mpr
      refine ⟨1 - f, ?_⟩
      change (1 - f) * (1 - e * f) = 1 - f
      calc
        (1 - f) * (1 - e * f) = (1 - f) - e * ((1 - f) * f) := by ring
        _ = 1 - f := by rw [hf.one_sub_mul_self, mul_zero, sub_zero]

end Catalan.UnitReduction
end
end


-- Catalan.CaseOne.Involution
section
noncomputable section
namespace Catalan.UnitReduction

lemma annihilator_span_one_add_involution
    {R : Type*} [CommRing R] (z : R) (hz : z ^ 2 = 1) (h2 : IsUnit (2 : R)) :
    (Ideal.span ({1 + z} : Set R)).annihilator = Ideal.span ({1 - z} : Set R) := by
  apply le_antisymm
  · intro x hx
    have hx0 : x * (1 + z) = 0 := by
      have hx' := (Submodule.mem_annihilator_span_singleton (1 + z) x).mp hx
      simpa only [smul_eq_mul] using hx'
    have hq : (1 - z : R) ∈ Ideal.span ({1 - z} : Set R) :=
      Ideal.subset_span (Set.mem_singleton (1 - z))
    have hprod : x * (1 - z) ∈ Ideal.span ({1 - z} : Set R) :=
      Ideal.mul_mem_left _ _ hq
    have h2x : (2 : R) * x ∈ Ideal.span ({1 - z} : Set R) := by
      rw [show (2 : R) * x = x * (1 - z) by
        calc
          (2 : R) * x = x * (1 + z) + x * (1 - z) := by ring
          _ = x * (1 - z) := by rw [hx0, zero_add]]
      exact hprod
    exact (Ideal.unit_mul_mem_iff_mem _ h2).mp h2x
  · rw [Ideal.span_le]
    intro x hx
    have hx' : x = 1 - z := by
      simpa only [Set.mem_singleton_iff] using hx
    rw [hx']
    apply (Submodule.mem_annihilator_span_singleton (1 + z) (1 - z)).mpr
    change (1 - z) * (1 + z) = 0
    calc
      (1 - z) * (1 + z) = 1 - z ^ 2 := by ring
      _ = 0 := by rw [hz, sub_self]

end Catalan.UnitReduction
end
end


-- Catalan.CaseOne.CyclicVector
section
noncomputable section
namespace Catalan.UnitReduction

private def polynomialAction
    (F M : Type*) [Field F] [AddCommGroup M] [Module F M]
    [Module (Polynomial F) M] [IsScalarTower F (Polynomial F) M] : M →ₗ[F] M :=
  (Algebra.lsmul F F M : Polynomial F →ₐ[F] Module.End F M) Polynomial.X

private lemma aeval_polynomialAction
    (F M : Type*) [Field F] [AddCommGroup M] [Module F M]
    [Module (Polynomial F) M] [IsScalarTower F (Polynomial F) M] (P : Polynomial F) :
    Polynomial.aeval (polynomialAction F M) P =
      (Algebra.lsmul F F M : Polynomial F →ₐ[F] Module.End F M) P := by
  simpa only [polynomialAction, Polynomial.aeval_X_left_apply] using
    Polynomial.aeval_algHom_apply
      (Algebra.lsmul F F M : Polynomial F →ₐ[F] Module.End F M) Polynomial.X P

lemma exists_cyclic_vector_of_squarefree_charpoly
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (T : V →ₗ[F] V) (hT : Squarefree T.charpoly) :
    ∃ v : Module.AEval' T, Function.Surjective
      (LinearMap.toSpanSingleton (Polynomial F) (Module.AEval' T) v) := by
  classical
  let M := Module.AEval' T
  have instSemisimpleM : IsSemisimpleModule (Polynomial F) M :=
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero hT (LinearMap.aeval_self_charpoly T)
  obtain ⟨v, hv⟩ := Module.exists_ker_toSpanSingleton_eq_annihilator (Polynomial F) M
  let a := LinearMap.toSpanSingleton (Polynomial F) M v
  let W : Submodule (Polynomial F) M := LinearMap.range a
  obtain ⟨U, hWU⟩ := exists_isCompl W
  have instFiniteW : FiniteDimensional F W :=
    FiniteDimensional.of_injective (W.subtype.restrictScalars F) Subtype.val_injective
  have instFiniteU : FiniteDimensional F U :=
    FiniteDimensional.of_injective (U.subtype.restrictScalars F) Subtype.val_injective
  let TW : W →ₗ[F] W := polynomialAction F W
  let TU : U →ₗ[F] U := polynomialAction F U
  let TM : M →ₗ[F] M := polynomialAction F M
  let e0 : V ≃ₗ[F] M := Module.AEval'.of T
  have hTM : e0.conj T = TM := by
    apply LinearMap.ext
    intro m
    obtain ⟨x, rfl⟩ := e0.surjective m
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    exact (Module.AEval'.X_smul_of T x).symm
  have hTMchar : TM.charpoly = T.charpoly := by
    rw [← hTM, LinearEquiv.charpoly_conj]
  let ep : (W × U) ≃ₗ[Polynomial F] M := W.prodEquivOfIsCompl U hWU
  let e : (W × U) ≃ₗ[F] M := ep.restrictScalars F
  have hconj : e.conj (TW.prodMap TU) = TM := by
    apply LinearMap.ext
    intro m
    obtain ⟨x, rfl⟩ := e.surjective m
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    change ep ((Polynomial.X : Polynomial F) • x) = (Polynomial.X : Polynomial F) • ep x
    exact ep.map_smul (Polynomial.X : Polynomial F) x
  have hfac : T.charpoly = TW.charpoly * TU.charpoly := by
    rw [← hTMchar, ← hconj, LinearEquiv.charpoly_conj, LinearMap.charpoly_prodMap]
  have hcop : IsRelPrime TW.charpoly TU.charpoly :=
    (squarefree_mul_iff.mp (hfac ▸ hT)).1
  have hvW : v ∈ W := ⟨1, by simp [a, LinearMap.toSpanSingleton_apply]⟩
  have hWv : TW.charpoly • (⟨v, hvW⟩ : W) = 0 := by
    have hz := LinearMap.congr_fun (LinearMap.aeval_self_charpoly TW) (⟨v, hvW⟩ : W)
    rw [aeval_polynomialAction] at hz
    exact hz
  have hker : TW.charpoly ∈ LinearMap.ker a := by
    change TW.charpoly • v = 0
    exact congrArg Subtype.val hWv
  have hann : TW.charpoly ∈ Module.annihilator (Polynomial F) M := by
    rw [← hv]
    exact hker
  have hUann : Polynomial.aeval TU TW.charpoly = 0 := by
    rw [aeval_polynomialAction]
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    exact Module.mem_annihilator.mp hann (u : M)
  have hminW : minpoly F TU ∣ TW.charpoly := minpoly.dvd F TU hUann
  have hminU : minpoly F TU ∣ TU.charpoly := LinearMap.minpoly_dvd_charpoly TU
  have hunit : IsUnit (minpoly F TU) := hcop hminW hminU
  have hzeroUnit : IsUnit (0 : Module.End F U) := by
    have hm := hunit.map (Polynomial.aeval TU)
    rwa [minpoly.aeval F TU] at hm
  have honezero : (1 : Module.End F U) = 0 := (isUnit_zero_iff.mp hzeroUnit).symm
  have hUbot : U = ⊥ := by
    apply bot_unique
    intro u hu
    have hz := LinearMap.congr_fun honezero (⟨u, hu⟩ : U)
    exact (Submodule.mem_bot (Polynomial F)).mpr (congrArg Subtype.val hz)
  have hWtop : W = ⊤ := by simpa only [hUbot, sup_bot_eq] using hWU.sup_eq_top
  exact ⟨v, LinearMap.range_eq_top.mp hWtop⟩

end Catalan.UnitReduction
end
end


-- Catalan.CaseOne.GeneratorConjugation
section
open NumberField
noncomputable section
namespace Catalan.UnitModule
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma gal_generator_order (τ : G p K) (hτ : ∀ σ : G p K, σ ∈ Subgroup.zpowers τ) :
    orderOf τ = p - 1 := by
  let instGalois : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  rw [orderOf_eq_card_of_forall_mem_zpowers hτ, IsGalois.card_aut_eq_finrank,
    cyclotomic_degree p K]

lemma generator_half_eq_iota (hp2 : 2 < p) (τ : G p K)
    (hτ : ∀ σ : G p K, σ ∈ Subgroup.zpowers τ) :
    τ ^ ((p - 1) / 2) = ι p K := by
  let instNeZeroP : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let e := IsCyclotomicExtension.Rat.galEquivZMod p K
  have hne : τ ^ ((p - 1) / 2) ≠ 1 := by
    apply pow_ne_one_of_lt_orderOf
    · omega
    · rw [gal_generator_order p K τ hτ]
      omega
  have hvalne : ((e τ : (ZMod p)ˣ) : ZMod p) ^ ((p - 1) / 2) ≠ 1 := by
    intro hval
    apply hne
    apply e.injective
    rw [map_pow, map_one]
    exact Units.ext hval
  have hodd : p % 2 = 1 :=
    (Fact.out : p.Prime).mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hhalf : p / 2 = (p - 1) / 2 := by omega
  have hval : ((e τ : (ZMod p)ˣ) : ZMod p) ^ ((p - 1) / 2) = -1 := by
    have h := ZMod.pow_div_two_eq_neg_one_or_one p (Units.ne_zero (e τ))
    rw [hhalf] at h
    exact h.resolve_left hvalne
  have hiota : e (ι p K) = (-1 : (ZMod p)ˣ) := by
    change e (e.symm (-1)) = -1
    exact e.apply_symm_apply _
  apply e.injective
  rw [map_pow, hiota]
  exact Units.ext hval

end Catalan.UnitModule
end
end


-- Catalan.CaseOne.CaseTwoCard
section
open NumberField
noncomputable section
namespace Catalan.UnitModule

lemma not_dvd_half_pred_of_not_modEq_one (p q : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hmod : ¬ (p ≡ 1 [MOD q])) : ¬ q ∣ (p - 1) / 2 := by
  intro hd
  obtain ⟨k, hk⟩ := hp.even_sub_one hp2
  have heq : p - 1 = 2 * ((p - 1) / 2) := by omega
  have hd' : q ∣ p - 1 := by
    rw [heq]
    exact dvd_mul_of_dvd_right hd 2
  exact hmod ((Nat.modEq_iff_dvd' hp.one_le).mpr hd').symm

lemma not_dvd_place_card_of_solution (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) : ¬ q ∣ Fintype.card (InfinitePlace K) := by
  have hp : p.Prime := Fact.out
  rw [cyclotomicPlace_card p K (by have := hp.two_le; omega)]
  exact not_dvd_half_pred_of_not_modEq_one p q hp hp2
    (case_two p q hp Fact.out hp2 hq2 x y hx hy h).2

end Catalan.UnitModule
end
end


-- Catalan.CaseOne.CyclicShift
section
noncomputable section
namespace Catalan.UnitLog

noncomputable def cyclicShift (n : ℕ) [NeZero n] : (ZMod n → ℝ) →ₗ[ℝ] (ZMod n → ℝ) where
  toFun f i := f (i + 1)
  map_add' f g := rfl
  map_smul' c f := rfl

private lemma cyclicShift_pow_apply (n : ℕ) [NeZero n] (k : ℕ)
    (f : ZMod n → ℝ) (i : ZMod n) :
    ((cyclicShift n) ^ k) f i = f (i + (k : ZMod n)) := by
  induction k generalizing f i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    simp only [cyclicShift, LinearMap.coe_mk, AddHom.coe_mk, Nat.cast_succ, add_assoc]

private lemma cyclicShift_pow_n (n : ℕ) [NeZero n] : (cyclicShift n) ^ n = 1 := by
  ext f i
  simp [cyclicShift_pow_apply]

private lemma polynomial_eq_zero_of_aeval_shift (n : ℕ) [NeZero n]
    (P : Polynomial ℝ) (hdeg : P.natDegree < n)
    (hz : Polynomial.aeval (cyclicShift n) P = 0) : P = 0 := by
  classical
  let delta : ZMod n → ℝ := fun i => if i = 0 then 1 else 0
  apply Polynomial.ext
  intro j
  rw [Polynomial.coeff_zero]
  by_cases hj : j < n
  · have hvalue : (Polynomial.aeval (cyclicShift n) P) delta (-(j : ZMod n)) = P.coeff j := by
      rw [Polynomial.aeval_eq_sum_range' hdeg]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, cyclicShift_pow_apply]
      rw [Finset.sum_eq_single j]
      · simp [delta]
      · intro k hk hkj
        have hne : -(j : ZMod n) + (k : ZMod n) ≠ 0 := by
          intro hzero
          have heq : (k : ZMod n) = (j : ZMod n) := by linear_combination hzero
          have hv := congrArg ZMod.val heq
          rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hk), ZMod.val_natCast_of_lt hj] at hv
          exact hkj hv
        simp [delta, hne]
      · intro hjnot
        exact (hjnot (Finset.mem_range.mpr hj)).elim
    rw [hz] at hvalue
    simpa only [LinearMap.zero_apply, Pi.zero_apply] using hvalue.symm
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

lemma cyclicShift_charpoly (n : ℕ) [NeZero n] :
    (cyclicShift n).charpoly = (Polynomial.X : Polynomial ℝ) ^ n - 1 := by
  have hdeg : (cyclicShift n).charpoly.natDegree = n := by
    rw [LinearMap.charpoly_natDegree, Module.finrank_fintype_fun_eq_card, ZMod.card]
  have hmono : Polynomial.IsMonicOfDegree (cyclicShift n).charpoly n :=
    ⟨hdeg, LinearMap.charpoly_monic _⟩
  have hXmono : Polynomial.IsMonicOfDegree ((Polynomial.X : Polynomial ℝ) ^ n - 1) n := by
    constructor
    · simpa only [Polynomial.C_1] using
        (Polynomial.natDegree_X_pow_sub_C (n := n) (a := (1 : ℝ)))
    · simpa only [Polynomial.C_1] using Polynomial.monic_X_pow_sub_C (1 : ℝ) (NeZero.ne n)
  have hXzero : Polynomial.aeval (cyclicShift n) ((Polynomial.X : Polynomial ℝ) ^ n - 1) = 0 := by
    rw [map_sub, map_pow, Polynomial.aeval_X, map_one, cyclicShift_pow_n, sub_self]
  apply sub_eq_zero.mp
  apply polynomial_eq_zero_of_aeval_shift n _
    (hmono.natDegree_sub_lt (NeZero.ne n) hXmono)
  rw [map_sub, LinearMap.aeval_self_charpoly, hXzero, sub_self]

end Catalan.UnitLog
end
end


-- Catalan.CaseOne.CyclicZeroSum
section
noncomputable section
namespace Catalan.UnitLog

noncomputable def cyclicZeroSum (n : ℕ) [NeZero n] : Submodule ℝ (ZMod n → ℝ) := by
  refine
    { carrier := {f | ∑ i, f i = 0}
      zero_mem' := ?zeroClosure, add_mem' := ?addClosure, smul_mem' := ?smulClosure }
  case zeroClosure => simp
  case addClosure =>
    intro f g hf hg
    change (∑ i, (f i + g i)) = 0
    rw [Finset.sum_add_distrib, hf, hg, add_zero]
  case smulClosure =>
    intro c f hf
    change (∑ i, c * f i) = 0
    rw [← Finset.mul_sum, hf, mul_zero]

noncomputable def cyclicZeroSumShift (n : ℕ) [NeZero n] :
    cyclicZeroSum n →ₗ[ℝ] cyclicZeroSum n where
  toFun f := ⟨fun i => f.val (i + 1), by
    change ∑ i, f.val (i + 1) = 0
    exact (Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) f.val).trans f.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma cyclicZeroSumShift_apply (n : ℕ) [NeZero n] (f : cyclicZeroSum n) (i : ZMod n) :
    (cyclicZeroSumShift n f).val i = f.val (i + 1) := rfl

lemma cyclicZeroSumShift_charpoly (n : ℕ) [NeZero n] :
    (cyclicZeroSumShift n).charpoly =
      ∑ i ∈ Finset.range n, (Polynomial.X : Polynomial ℝ) ^ i := by
  classical
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let mean : (ZMod n → ℝ) → ℝ := fun f => (∑ i, f i) / (n : ℝ)
  have hmean_sub (f : ZMod n → ℝ) : (fun i => f i - mean f) ∈ cyclicZeroSum n := by
    change (∑ i, (f i - mean f)) = 0
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    dsimp only [mean]
    field_simp
    ring
  have hmean_pair (x : ℝ × cyclicZeroSum n) :
      mean (fun i => x.1 + x.2.val i) = x.1 := by
    have hx : ∑ i, x.2.val i = 0 := x.2.property
    dsimp only [mean]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, hx, add_zero]
    field_simp
  let e : (ℝ × cyclicZeroSum n) ≃ₗ[ℝ] (ZMod n → ℝ) :=
    { toFun := fun x i => x.1 + x.2.val i
      invFun := fun f => (mean f, ⟨fun i => f i - mean f, hmean_sub f⟩)
      left_inv := by
        intro x
        apply Prod.ext
        · exact hmean_pair x
        · apply Subtype.ext
          funext i
          change x.1 + x.2.val i - mean (fun j => x.1 + x.2.val j) = x.2.val i
          rw [hmean_pair]
          ring
      right_inv := by
        intro f
        funext i
        change mean f + (f i - mean f) = f i
        ring
      map_add' := by
        intro x y
        funext i
        change (x.1 + y.1) + (x.2.val i + y.2.val i) =
          (x.1 + x.2.val i) + (y.1 + y.2.val i)
        ring
      map_smul' := by
        intro c x
        funext i
        change c * x.1 + c * x.2.val i = c * (x.1 + x.2.val i)
        ring }
  let T : (ℝ × cyclicZeroSum n) →ₗ[ℝ] (ℝ × cyclicZeroSum n) :=
    (1 : ℝ →ₗ[ℝ] ℝ).prodMap (cyclicZeroSumShift n)
  have hconj : e.conj T = cyclicShift n := by
    apply LinearMap.ext
    intro f
    obtain ⟨x, rfl⟩ := e.surjective f
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    funext i
    rfl
  have hprod : T.charpoly =
      ((Polynomial.X : Polynomial ℝ) - 1) * (cyclicZeroSumShift n).charpoly := by
    simp only [T, LinearMap.charpoly_prodMap, LinearMap.charpoly_one, Module.finrank_self, pow_one]
  have htotal : ((Polynomial.X : Polynomial ℝ) - 1) * (cyclicZeroSumShift n).charpoly =
      (Polynomial.X : Polynomial ℝ) ^ n - 1 := by
    calc
      _ = T.charpoly := hprod.symm
      _ = (e.conj T).charpoly := (LinearEquiv.charpoly_conj e T).symm
      _ = _ := by rw [hconj, cyclicShift_charpoly]
  have hXne : (Polynomial.X : Polynomial ℝ) - 1 ≠ 0 := by
    simpa only [Polynomial.C_1] using (Polynomial.monic_X_sub_C (1 : ℝ)).ne_zero
  apply mul_left_cancel₀ hXne
  rw [htotal, mul_geom_sum]

end Catalan.UnitLog
end
end


-- Catalan.CaseOne.PlaceCycle
section
open NumberField
noncomputable section
namespace Catalan.UnitLog
variable (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]

lemma exists_place_cycle_equiv (τ : K ≃ₐ[ℚ] K)
    (hτ : ∀ σ : K ≃ₐ[ℚ] K, σ ∈ Subgroup.zpowers τ) (w : InfinitePlace K) :
    ∃ e : ZMod (Fintype.card (InfinitePlace K)) ≃ InfinitePlace K,
      e 0 = w ∧ ∀ i, e (i + 1) = (e i).comap τ.toRingEquiv.toRingHom := by
  classical
  have horbit (v : InfinitePlace K) : v ∈ MulAction.orbit (Subgroup.zpowers τ⁻¹) w := by
    have hbase : w.comap (algebraMap ℚ K) = v.comap (algebraMap ℚ K) :=
      Subsingleton.elim _ _
    obtain ⟨σ, hσ⟩ := InfinitePlace.exists_smul_eq_of_comap_eq hbase
    refine ⟨⟨σ, ?_⟩, hσ⟩
    rw [Subgroup.zpowers_inv]
    exact hτ σ
  let orbitEquiv : MulAction.orbit (Subgroup.zpowers τ⁻¹) w ≃ InfinitePlace K :=
    { toFun := Subtype.val
      invFun := fun v => ⟨v, horbit v⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let instOrbitFintype : Fintype (MulAction.orbit (Subgroup.zpowers τ⁻¹) w) :=
    Fintype.ofFinite _
  have hperiod : Function.minimalPeriod (τ⁻¹ • ·) w = Fintype.card (InfinitePlace K) :=
    (MulAction.minimalPeriod_eq_card τ⁻¹ w).trans (Fintype.card_congr orbitEquiv)
  rw [← hperiod]
  let e : ZMod (Function.minimalPeriod (τ⁻¹ • ·) w) ≃ InfinitePlace K :=
    (MulAction.orbitZPowersEquiv τ⁻¹ w).symm.trans orbitEquiv
  have heint (k : ℤ) : e (k : ZMod (Function.minimalPeriod (τ⁻¹ • ·) w)) = τ⁻¹ ^ k • w := by
    change ((MulAction.orbitZPowersEquiv τ⁻¹ w).symm (k : ZMod (Function.minimalPeriod (τ⁻¹ • ·) w))).val = _
    rw [MulAction.orbitZPowersEquiv_symm_apply']
    rfl
  refine ⟨e, ?_, ?_⟩
  · simpa only [Int.cast_zero, zpow_zero, one_smul] using heint 0
  · intro i
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
    have hcast : (k : ZMod (Function.minimalPeriod (τ⁻¹ • ·) w)) + 1 =
        ((k + 1 : ℤ) : ZMod (Function.minimalPeriod (τ⁻¹ • ·) w)) := by simp
    rw [hcast, heint, heint]
    change τ⁻¹ ^ (k + 1) • w = τ⁻¹ • (τ⁻¹ ^ k • w)
    rw [add_comm k 1, zpow_add, zpow_one, mul_smul]

end Catalan.UnitLog
end
end


-- Catalan.CaseOne.PlaceCharpoly
section
open NumberField
noncomputable section
namespace Catalan.UnitLog
variable (K : Type*) [Field K] [NumberField K]

def cycleZeroSumEquiv (e : ZMod (Fintype.card (InfinitePlace K)) ≃ InfinitePlace K) :
    zeroSum K ≃ₗ[ℝ] cyclicZeroSum (Fintype.card (InfinitePlace K)) where
  toFun f := ⟨fun i => f.val (e i), by
    change (∑ i, f.val (e i)) = 0
    rw [Equiv.sum_comp]
    exact f.property⟩
  invFun f := ⟨fun w => f.val (e.symm w), by
    change (∑ w, f.val (e.symm w)) = 0
    rw [Equiv.sum_comp]
    exact f.property⟩
  left_inv f := by
    apply Subtype.ext
    funext w
    exact congrArg f.val (e.apply_symm_apply w)
  right_inv f := by
    apply Subtype.ext
    funext i
    exact congrArg f.val (e.symm_apply_apply i)
  map_add' f g := rfl
  map_smul' c f := rfl

lemma cycleZeroSumEquiv_intertwining (p : ℕ) (τ : G p K)
    (e : ZMod (Fintype.card (InfinitePlace K)) ≃ InfinitePlace K)
    (he : ∀ i, e (i + 1) = (e i).comap τ.toRingEquiv.toRingHom) (f : zeroSum K) :
    cycleZeroSumEquiv K e (zeroSumAction K p τ f) =
      cyclicZeroSumShift (Fintype.card (InfinitePlace K)) (cycleZeroSumEquiv K e f) := by
  apply Subtype.ext
  funext i
  rw [cyclicZeroSumShift_apply]
  change f.val ((e i).comap τ.toRingEquiv.toRingHom) = f.val (e (i + 1))
  rw [he]

lemma logRealAction_charpoly_of_generator [IsGalois ℚ K] (p : ℕ) (τ : G p K)
    (hτ : ∀ σ : G p K, σ ∈ Subgroup.zpowers τ) :
    (logRealAction K p τ).charpoly =
      ∑ i ∈ Finset.range (Fintype.card (InfinitePlace K)), (Polynomial.X : Polynomial ℝ) ^ i := by
  classical
  obtain ⟨e, _, he⟩ := exists_place_cycle_equiv K τ hτ Units.dirichletUnitTheorem.w₀
  let f := (logSpaceEquiv K).trans (cycleZeroSumEquiv K e)
  have hconj : f.conj (logRealAction K p τ) =
      cyclicZeroSumShift (Fintype.card (InfinitePlace K)) := by
    apply LinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ := f.surjective v
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    change cycleZeroSumEquiv K e
        (logSpaceEquiv K ((logSpaceEquiv K).symm (zeroSumAction K p τ (logSpaceEquiv K x)))) = _
    rw [LinearEquiv.apply_symm_apply]
    exact cycleZeroSumEquiv_intertwining K p τ e he (logSpaceEquiv K x)
  rw [← LinearEquiv.charpoly_conj f, hconj, cyclicZeroSumShift_charpoly]

end Catalan.UnitLog
namespace Catalan.UnitModule
variable (p : ℕ) (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]

lemma integralUnit_charpoly_of_generator (τ : G p K)
    (hτ : ∀ σ : G p K, σ ∈ Subgroup.zpowers τ) :
    (integralUnitRepresentation p K τ).charpoly =
      ∑ i ∈ Finset.range (Fintype.card (InfinitePlace K)), (Polynomial.X : Polynomial ℤ) ^ i := by
  classical
  apply Polynomial.map_injective (Int.castRingHom ℝ) (Int.cast_injective (α := ℝ))
  rw [← integralUnit_charpoly_real, UnitLog.logRealAction_charpoly_of_generator K p τ hτ]
  simp only [Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_X]

end Catalan.UnitModule
end
end


-- Catalan.CaseOne.GeometricUnits
section
open NumberField
noncomputable section
namespace Catalan.UnitModule
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

lemma unit_charpoly_of_generator (q : ℕ) [Fact q.Prime] (hpq : p ≠ q) (hq2 : q ≠ 2)
    (τ : G p K) (hτ : ∀ σ : G p K, σ ∈ Subgroup.zpowers τ) :
    (unitRepresentation p K q τ).charpoly =
      ∑ i ∈ Finset.range (Fintype.card (InfinitePlace K)),
        (Polynomial.X : Polynomial (ZMod q)) ^ i := by
  have instGalois : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  rw [unitRepresentation_charpoly p K q hpq hq2 τ, integralUnit_charpoly_of_generator p K τ hτ]
  simp only [Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_X]

lemma unit_charpoly_halfdegree (hp2 : 2 < p) (q : ℕ) [Fact q.Prime]
    (hpq : p ≠ q) (hq2 : q ≠ 2) (τ : G p K)
    (hτ : ∀ σ : G p K, σ ∈ Subgroup.zpowers τ) :
    (unitRepresentation p K q τ).charpoly =
      ∑ i ∈ Finset.range ((p - 1) / 2), (Polynomial.X : Polynomial (ZMod q)) ^ i := by
  rw [unit_charpoly_of_generator p K q hpq hq2 τ hτ, cyclotomicPlace_card p K hp2]

lemma unit_generator_charpoly_squarefree (q : ℕ) [Fact q.Prime]
    (hpq : p ≠ q) (hq2 : q ≠ 2) (τ : G p K)
    (hτ : ∀ σ : G p K, σ ∈ Subgroup.zpowers τ)
    (hqn : ¬ q ∣ Fintype.card (InfinitePlace K)) :
    Squarefree (unitRepresentation p K q τ).charpoly := by
  rw [unit_charpoly_of_generator p K q hpq hq2 τ hτ]
  exact UnitReduction.geometricSum_squarefree q _ hqn

lemma unit_generator_isSemisimple (q : ℕ) [Fact q.Prime]
    (hpq : p ≠ q) (hq2 : q ≠ 2) (τ : G p K)
    (hτ : ∀ σ : G p K, σ ∈ Subgroup.zpowers τ)
    (hqn : ¬ q ∣ Fintype.card (InfinitePlace K)) :
    Module.End.IsSemisimple (unitRepresentation p K q τ) := by
  exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (unit_generator_charpoly_squarefree p K q hpq hq2 τ hτ hqn)
    (LinearMap.aeval_self_charpoly _)

lemma unit_generator_charpoly_squarefree_of_solution (q : ℕ) [Fact q.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) (τ : G p K)
    (hτ : ∀ σ : G p K, σ ∈ Subgroup.zpowers τ) :
    Squarefree (unitRepresentation p K q τ).charpoly := by
  have hpq := A1e.solution_primes_ne p q Fact.out Fact.out hp2 hq2 x y hx hy h
  exact unit_generator_charpoly_squarefree p K q hpq hq2 τ hτ
    (not_dvd_place_card_of_solution p q K hp2 hq2 x y hx hy h)

lemma unit_generator_isSemisimple_of_solution (q : ℕ) [Fact q.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) (τ : G p K)
    (hτ : ∀ σ : G p K, σ ∈ Subgroup.zpowers τ) :
    Module.End.IsSemisimple (unitRepresentation p K q τ) := by
  exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (unit_generator_charpoly_squarefree_of_solution p K q hp2 hq2 x y hx hy h τ hτ)
    (LinearMap.aeval_self_charpoly _)

end Catalan.UnitModule
end
end


-- Catalan.CaseOne.MinpolyCyclic
section
noncomputable section
namespace Catalan.UnitReduction

lemma minpoly_eq_charpoly_of_polynomial_cyclic
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (T : V →ₗ[F] V)
    (h : ∃ v : Module.AEval' T, Function.Surjective
      (LinearMap.toSpanSingleton (Polynomial F) (Module.AEval' T) v)) :
    minpoly F T = T.charpoly := by
  obtain ⟨v, hv⟩ := h
  let a := LinearMap.toSpanSingleton (Polynomial F) (Module.AEval' T) v
  have hker : LinearMap.ker a = Module.annihilator (Polynomial F) (Module.AEval' T) := by
    ext P
    rw [LinearMap.mem_ker, Module.mem_annihilator]
    change P • v = 0 ↔ ∀ w : Module.AEval' T, P • w = 0
    constructor
    · intro hPv w
      obtain ⟨Q, rfl⟩ := hv w
      change P • (Q • v) = 0
      rw [smul_comm P Q v, hPv, smul_zero]
    · intro hP
      exact hP v
  have hdim : Module.finrank F (Module.AEval' T) = (minpoly F T).natDegree := by
    let e := (a.quotKerEquivOfSurjective hv).restrictScalars F
    have he := e.finrank_eq
    rw [hker, ← Polynomial.span_minpoly_eq_annihilator F T,
      finrank_quotient_span_eq_natDegree] at he
    exact he.symm
  have hdimV : Module.finrank F V = (minpoly F T).natDegree :=
    (Module.AEval'.of T).finrank_eq.trans hdim
  have hdeg : T.charpoly.natDegree ≤ (minpoly F T).natDegree := by
    rw [LinearMap.charpoly_natDegree, hdimV]
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (LinearMap.isIntegral T)) (LinearMap.charpoly_monic T)
    (LinearMap.minpoly_dvd_charpoly T) hdeg).symm

end Catalan.UnitReduction
end
end


-- Catalan.CaseOne.NormIdeal
section
noncomputable section
namespace Catalan.UnitReduction

lemma span_geometric_eq_norm_pair
    {R : Type*} [CommRing R] (u : R) (r : ℕ) (h2 : IsUnit (2 : R)) :
    Ideal.span ({∑ i ∈ Finset.range r, u ^ i} : Set R) =
      Ideal.span ({∑ i ∈ Finset.range (2 * r), u ^ i, 1 - u ^ r} : Set R) := by
  let P : R := ∑ i ∈ Finset.range r, u ^ i
  let N : R := ∑ i ∈ Finset.range (2 * r), u ^ i
  change Ideal.span ({P} : Set R) = Ideal.span ({N, 1 - u ^ r} : Set R)
  have hN : N = (1 + u ^ r) * P := by
    dsimp [N, P]
    rw [show 2 * r = r + r by omega, Finset.sum_range_add]
    simp_rw [pow_add]
    rw [← Finset.mul_sum]
    ring
  have hQ : 1 - u ^ r = P * (1 - u) := by
    dsimp [P]
    exact (geom_sum_mul_neg u r).symm
  apply le_antisymm
  · rw [Ideal.span_le]
    intro x hx
    have hNmem : N ∈ Ideal.span ({N, 1 - u ^ r} : Set R) :=
      Ideal.subset_span (Set.mem_insert N (Set.singleton (1 - u ^ r)))
    have hQmem : 1 - u ^ r ∈ Ideal.span ({N, 1 - u ^ r} : Set R) :=
      Ideal.subset_span (by simp)
    have hPmem : P ∈ Ideal.span ({N, 1 - u ^ r} : Set R) := by
      have h2P : (2 : R) * P ∈ Ideal.span ({N, 1 - u ^ r} : Set R) := by
        have hsum : N + P * (1 - u ^ r) = (2 : R) * P := by
          rw [hN]
          ring
        have hprod : P * (1 - u ^ r) ∈ Ideal.span ({N, 1 - u ^ r} : Set R) :=
          Ideal.mul_mem_left _ _ hQmem
        rw [← hsum]
        exact add_mem hNmem hprod
      exact (Ideal.unit_mul_mem_iff_mem _ h2).mp h2P
    have hx' : x = P := by
      simpa only [Set.mem_singleton_iff] using hx
    rw [hx']
    exact hPmem
  · rw [Ideal.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · rw [hN]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton P))
    · rw [hQ]
      exact Ideal.mul_mem_right (1 - u) _ (Ideal.subset_span (Set.mem_singleton P))

end Catalan.UnitReduction
end
end


-- Catalan.CaseOne.NormSum
section
noncomputable section
namespace Catalan.UnitReduction

noncomputable def groupNorm (k G : Type*) [CommRing k] [Group G] [Fintype G] : MonoidAlgebra k G :=
  ∑ g : G, MonoidAlgebra.single g (1 : k)

lemma groupNorm_eq_sum_powers (k G : Type*) [CommRing k] [Group G] [Fintype G]
    (τ : G) (hτ : ∀ g : G, g ∈ Subgroup.zpowers τ) :
    groupNorm k G = ∑ i ∈ Finset.range (Nat.card G), (MonoidAlgebra.single τ (1 : k)) ^ i := by
  classical
  have horder : orderOf τ = Nat.card G := orderOf_eq_card_of_forall_mem_zpowers hτ
  unfold groupNorm
  rw [← IsCyclic.image_range_orderOf hτ, Finset.sum_image]
  · simp only [MonoidAlgebra.single_pow, one_pow, horder]
  · intro i hi j hj hij
    exact pow_injOn_Iio_orderOf (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij

end Catalan.UnitReduction
end
end


-- Catalan.CaseOne.GroupEvaluation
section
noncomputable section
namespace Catalan.UnitReduction

lemma cyclic_group_algebra_aeval_surjective
    (k G : Type*) [CommRing k] [Group G] [Finite G]
    (τ : G) (hτ : ∀ g : G, g ∈ Subgroup.zpowers τ) :
    Function.Surjective (Polynomial.aeval (R := k) (MonoidAlgebra.single τ (1 : k))) := by
  classical
  intro x
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨f, hf⟩ := hx
    obtain ⟨g, hg⟩ := hy
    exact ⟨f + g, by rw [map_add, hf, hg]⟩
  | single g c =>
    obtain ⟨n, hn⟩ := (isOfFinOrder_of_finite τ).mem_powers_iff_mem_zpowers.mpr (hτ g)
    change τ ^ n = g at hn
    refine ⟨Polynomial.C c * Polynomial.X ^ n, ?_⟩
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
      MonoidAlgebra.single_pow, one_pow, hn]
    simp [MonoidAlgebra.coe_algebraMap]

end Catalan.UnitReduction
end
end


-- Catalan.CaseOne.RepresentationAnnihilator
section
noncomputable section
namespace Catalan.UnitReduction

lemma representation_annihilator_eq_span_minpoly
    {k G V : Type*} [Field k] [Group G] [Finite G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (τ : G) (hτ : ∀ g : G, g ∈ Subgroup.zpowers τ) :
    Module.annihilator (MonoidAlgebra k G) ρ.asModule =
      Ideal.span {Polynomial.aeval (R := k) (MonoidAlgebra.single τ (1 : k)) (minpoly k (ρ τ))} := by
  have hann (a : MonoidAlgebra k G) :
      a ∈ Module.annihilator (MonoidAlgebra k G) ρ.asModule ↔ ρ.asAlgebraHom a = 0 := by
    rw [Module.mem_annihilator]
    constructor
    · intro ha
      apply LinearMap.ext
      intro v
      obtain ⟨w, rfl⟩ := ρ.asModuleEquiv.surjective v
      rw [← Representation.asModuleEquiv_map_smul, ha w, map_zero]
      rfl
    · intro ha w
      apply ρ.asModuleEquiv.injective
      rw [Representation.asModuleEquiv_map_smul, ha, LinearMap.zero_apply, map_zero]
  have heval (P : Polynomial k) :
      ρ.asAlgebraHom (Polynomial.aeval (R := k) (MonoidAlgebra.single τ (1 : k)) P) =
        Polynomial.aeval (ρ τ) P := by
    simpa only [Representation.asAlgebraHom_single_one] using
      (Polynomial.aeval_algHom_apply ρ.asAlgebraHom (MonoidAlgebra.single τ (1 : k)) P).symm
  apply le_antisymm
  · intro a ha
    obtain ⟨P, rfl⟩ := cyclic_group_algebra_aeval_surjective k G τ hτ a
    have hzero := (hann _).mp ha
    rw [heval] at hzero
    obtain ⟨Q, hQ⟩ := minpoly.dvd k (ρ τ) hzero
    apply Submodule.mem_span_singleton.mpr
    refine ⟨Polynomial.aeval (R := k) (MonoidAlgebra.single τ (1 : k)) Q, ?_⟩
    change Polynomial.aeval (R := k) (MonoidAlgebra.single τ (1 : k)) Q *
      Polynomial.aeval (R := k) (MonoidAlgebra.single τ (1 : k)) (minpoly k (ρ τ)) =
        Polynomial.aeval (R := k) (MonoidAlgebra.single τ (1 : k)) P
    rw [← map_mul, hQ, mul_comm Q]
  · apply Ideal.span_le.mpr
    intro a ha
    obtain rfl := Set.mem_singleton_iff.mp ha
    apply (hann _).mpr
    rw [heval, minpoly.aeval k (ρ τ)]

end Catalan.UnitReduction
end
end


-- Catalan.CaseOne.UnitNorm
section
open NumberField
noncomputable section
namespace Catalan.UnitModule
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

local instance instGalComm : CommGroup (G p K) := cyclotomicGalCommGroup p K

def normPlusIdeal (q : ℕ) : Ideal (MonoidAlgebra (ZMod q) (G p K)) :=
  Ideal.span {UnitReduction.groupNorm (ZMod q) (G p K),
    1 - MonoidAlgebra.single (ι p K) (1 : ZMod q)}

lemma unit_generator_minpoly (q : ℕ) [Fact q.Prime] (hpq : p ≠ q) (hq2 : q ≠ 2)
    (τ : G p K) (hτ : ∀ σ : G p K, σ ∈ Subgroup.zpowers τ)
    (hqn : ¬ q ∣ Fintype.card (InfinitePlace K)) :
    minpoly (ZMod q) (unitRepresentation p K q τ) =
      ∑ i ∈ Finset.range (Fintype.card (InfinitePlace K)),
        (Polynomial.X : Polynomial (ZMod q)) ^ i := by
  rw [UnitReduction.minpoly_eq_charpoly_of_polynomial_cyclic (unitRepresentation p K q τ)
    (UnitReduction.exists_cyclic_vector_of_squarefree_charpoly _
      (unit_generator_charpoly_squarefree p K q hpq hq2 τ hτ hqn))]
  exact unit_charpoly_of_generator p K q hpq hq2 τ hτ

lemma unit_annihilator_eq_normPlus (hp2 : 2 < p) (q : ℕ) [Fact q.Prime]
    (hpq : p ≠ q) (hq2 : q ≠ 2) (hqn : ¬ q ∣ Fintype.card (InfinitePlace K)) :
    Module.annihilator (MonoidAlgebra (ZMod q) (G p K)) (UnitPowerModule p K q) =
      normPlusIdeal p K q := by
  classical
  obtain ⟨τ, hτ⟩ := exists_cyclotomic_generator p K
  have h2q : (2 : ZMod q) ≠ 0 := by
    intro hz
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp hz
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
    · exact (Fact.out : q.Prime).ne_one h1
    · exact hq2 h2
  have h2 : IsUnit (2 : MonoidAlgebra (ZMod q) (G p K)) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr h2q).map
      (algebraMap (ZMod q) (MonoidAlgebra (ZMod q) (G p K)))
  have hcard : Nat.card (G p K) = 2 * ((p - 1) / 2) := by
    rw [cyclotomicGal_card]
    obtain ⟨r, hr⟩ := (Fact.out : p.Prime).even_sub_one (by omega)
    omega
  have hnorm : UnitReduction.groupNorm (ZMod q) (G p K) =
      ∑ i ∈ Finset.range (2 * ((p - 1) / 2)), (MonoidAlgebra.single τ (1 : ZMod q)) ^ i := by
    rw [UnitReduction.groupNorm_eq_sum_powers (ZMod q) (G p K) τ hτ, hcard]
  have hiota : (MonoidAlgebra.single τ (1 : ZMod q)) ^ ((p - 1) / 2) =
      MonoidAlgebra.single (ι p K) (1 : ZMod q) := by
    rw [MonoidAlgebra.single_pow, one_pow, generator_half_eq_iota p K hp2 τ hτ]
  rw [UnitReduction.representation_annihilator_eq_span_minpoly (unitRepresentation p K q) τ hτ,
    unit_generator_minpoly p K q hpq hq2 τ hτ hqn, cyclotomicPlace_card p K hp2]
  simp only [map_sum, map_pow, Polynomial.aeval_X]
  rw [UnitReduction.span_geometric_eq_norm_pair _ _ h2, ← hnorm, hiota]
  rfl

lemma unit_annihilator_eq_normPlus_of_solution (q : ℕ) [Fact q.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) :
    Module.annihilator (MonoidAlgebra (ZMod q) (G p K)) (UnitPowerModule p K q) =
      normPlusIdeal p K q := by
  have hpq := A1e.solution_primes_ne p q Fact.out Fact.out hp2 hq2 x y hx hy h
  exact unit_annihilator_eq_normPlus p K (by have := (Fact.out : p.Prime).two_le; omega)
    q hpq hq2 (not_dvd_place_card_of_solution p q K hp2 hq2 x y hx hy h)

end Catalan.UnitModule
end
end


-- Catalan.CaseOne.PlusAugmentation
section
open NumberField
noncomputable section
namespace Catalan.UnitModule
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
local instance plusAugGalComm : CommGroup (G p K) := cyclotomicGalCommGroup p K

lemma iota_square : (ι p K) ^ 2 = 1 := by
  let instNeZeroP : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let e := IsCyclotomicExtension.Rat.galEquivZMod p K
  have he : e (ι p K) = (-1 : (ZMod p)ˣ) := by
    change e (e.symm (-1)) = -1
    exact e.apply_symm_apply _
  apply e.injective
  rw [map_pow, he, map_one]
  apply Units.ext
  simp

def plusAugIdeal (q : ℕ) : Ideal (MonoidAlgebra (ZMod q) (G p K)) :=
  Ideal.span ({1 + MonoidAlgebra.single (ι p K) (1 : ZMod q)} : Set _) *
    (Ideal.span ({UnitReduction.groupNorm (ZMod q) (G p K)} : Set _)).annihilator

lemma plusAugIdeal_annihilator (q : ℕ) [Fact q.Prime]
    (hq2 : q ≠ 2) (hcard : ¬ q ∣ Nat.card (G p K)) :
    (plusAugIdeal p K q).annihilator = normPlusIdeal p K q := by
  have hc : (Nat.card (G p K) : ZMod q) ≠ 0 := by
    intro hz
    exact hcard ((ZMod.natCast_eq_zero_iff (Nat.card (G p K)) q).mp hz)
  let instCard : NeZero (Nat.card (G p K) : ZMod q) := ⟨hc⟩
  have instRingSemi : IsSemisimpleRing (MonoidAlgebra (ZMod q) (G p K)) := inferInstance
  have h2q : (2 : ZMod q) ≠ 0 := by
    intro hz
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp hz
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
    · exact (Fact.out : q.Prime).ne_one h1
    · exact hq2 h2
  have h2 : IsUnit (2 : MonoidAlgebra (ZMod q) (G p K)) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr h2q).map
      (algebraMap (ZMod q) (MonoidAlgebra (ZMod q) (G p K)))
  have hz : (MonoidAlgebra.single (ι p K) (1 : ZMod q)) ^ 2 = 1 := by
    rw [MonoidAlgebra.single_pow, iota_square, one_pow, ← MonoidAlgebra.one_def]
  rw [plusAugIdeal, UnitReduction.semisimple_ideal_annihilator_mul,
    UnitReduction.annihilator_span_one_add_involution _ hz h2,
    UnitReduction.semisimple_ideal_double_annihilator, normPlusIdeal, Ideal.span_insert]
  exact sup_comm _ _

lemma plusAugIdeal_annihilator_of_solution (q : ℕ) [Fact q.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) :
    (plusAugIdeal p K q).annihilator = normPlusIdeal p K q :=
  plusAugIdeal_annihilator p K q hq2 (not_dvd_gal_card_of_solution p K q hp2 hq2 x y hx hy h)

lemma plusAug_unit_annihilator_of_solution (q : ℕ) [Fact q.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) :
    (plusAugIdeal p K q).annihilator =
      Module.annihilator (MonoidAlgebra (ZMod q) (G p K)) (UnitPowerModule p K q) := by
  rw [plusAugIdeal_annihilator_of_solution p K q hp2 hq2 x y hx hy h,
    unit_annihilator_eq_normPlus_of_solution p K q hp2 hq2 x y hx hy h]

end Catalan.UnitModule
end
end


-- Catalan.Runge.PlusInputs
section
open scoped BigOperators
open NumberField
noncomputable section
namespace Catalan.Runge
variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
local instance plusInputsGalComm : CommGroup (G p K) := UnitModule.cyclotomicGalCommGroup p K

lemma even_weight_of_mem_plusAugIdeal (q : ℕ) (Theta : R p K)
    (hTheta : reduceFull p K q Theta ∈ UnitModule.plusAugIdeal p K q) :
    (∀ g : G p K,
      (Theta.coeff (ι p K * g) : ZMod q) = (Theta.coeff g : ZMod q)) ∧
      (weight p K Theta : ZMod q) = 0 := by
  classical
  let U : MonoidAlgebra (ZMod q) (G p K) := reduceFull p K q Theta
  let t : MonoidAlgebra (ZMod q) (G p K) := MonoidAlgebra.single (ι p K) 1
  let N : MonoidAlgebra (ZMod q) (G p K) := UnitReduction.groupNorm (ZMod q) (G p K)
  have hU : U ∈ Ideal.span ({1 + t} : Set _) * (Ideal.span ({N} : Set _)).annihilator :=
    hTheta
  obtain ⟨B, hB, hBU⟩ := Ideal.mem_span_singleton_mul.mp hU
  let plusInputsGalFintype : Fintype (G p K) := Fintype.ofFinite _
  have ht : t ^ 2 = 1 := by
    dsimp only [t]
    rw [MonoidAlgebra.single_pow, UnitModule.iota_square, one_pow,
      ← MonoidAlgebra.one_def]
  have htU : t * U = U := by
    rw [← hBU, ← mul_assoc, mul_add, mul_one, ← pow_two, ht, add_comm]
  have hBN : B * N = 0 := by
    simpa only [smul_eq_mul] using (Submodule.mem_annihilator_span_singleton N B).mp hB
  have hUN : U * N = 0 := by
    rw [← hBU, mul_assoc, hBN, mul_zero]
  have hNcoeff (g : G p K) : N.coeff g = 1 := by
    simp [N, UnitReduction.groupNorm, MonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply]
  constructor
  · intro g
    have hc := congrArg
      (fun V : MonoidAlgebra (ZMod q) (G p K) => V.coeff (ι p K * g)) htU
    dsimp only [t] at hc
    simp only [MonoidAlgebra.coeff_single_mul_mul, one_mul] at hc
    simpa only [U, reduceFull, MonoidAlgebra.coeff_mapRingHom, Int.coe_castRingHom] using hc.symm
  · have hc := congrArg
      (fun V : MonoidAlgebra (ZMod q) (G p K) => V.coeff 1) hUN
    rw [MonoidAlgebra.coeff_mul_apply_left] at hc
    simp only [hNcoeff, mul_one, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    have hs : (∑ g : G p K, U.coeff g) = 0 := by
      exact (Finsupp.sum_fintype U.coeff (fun _ r => r) (fun _ => rfl)).symm.trans hc
    rw [weight_eq_sum, Int.cast_sum]
    simpa only [U, reduceFull, MonoidAlgebra.coeff_mapRingHom, Int.coe_castRingHom] using hs

end Catalan.Runge
end
end


-- Catalan.Runge.PlusIdeal
section
open NumberField
noncomputable section
namespace Catalan.Runge

section Reduction
variable (p : ℕ) (K : Type*) [Field K] [NumberField K]

lemma reduceFull_surjective (q : ℕ) : Function.Surjective (reduceFull p K q) :=
  MonoidAlgebra.map_surjective (Int.castRingHom (ZMod q)).toAddMonoidHom ZMod.intCast_surjective

end Reduction

variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]
local instance rungePlusIdealGalComm : CommGroup (G p K) := UnitModule.cyclotomicGalCommGroup p K

lemma runge_of_mem_plusAugIdeal (q : ℕ) (hq : q.Prime) (hq7 : 7 ≤ q)
    (hp2 : p ≠ 2) (hpq : p ≠ q) (x : ℤ)
    (hx : (q : ℝ) ^ (p - 1) < (|x| : ℝ)) (Theta : R p K)
    (hTheta : reduceFull p K q Theta ∈ UnitModule.plusAugIdeal p K q)
    (hu : ∃ u : K, u ^ q = ((upow p K (xmζ p K x hp2) Theta : Kˣ) : K)) :
    reduceFull p K q Theta = 0 := by
  obtain ⟨he, hw⟩ := even_weight_of_mem_plusAugIdeal p K q Theta hTheta
  exact runge_full_injective p K q hq hq7 hp2 hpq x hx Theta he hw hu

lemma reduce_mihIdeal_inf_plusAug_eq_bot (q : ℕ) [Fact q.Prime] (hq7 : 7 ≤ q)
    (hp2 : p ≠ 2) (hpq : p ≠ q) (x : ℤ)
    (hx : (q : ℝ) ^ (p - 1) < (|x| : ℝ)) :
    (mihIdeal p K q x hp2).map (reduceFull p K q) ⊓ UnitModule.plusAugIdeal p K q = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro theta htheta
  obtain ⟨Theta, hTheta, rfl⟩ :=
    (Ideal.mem_map_iff_of_surjective (reduceFull p K q) (reduceFull_surjective p K q)).mp htheta.1
  apply Ideal.mem_bot.mpr
  obtain ⟨u, hu⟩ := hTheta
  apply runge_of_mem_plusAugIdeal p K q Fact.out hq7 hp2 hpq x hx Theta htheta.2
  refine ⟨(u : K), ?_⟩
  exact_mod_cast hu.symm

lemma reduce_mihIdeal_inf_plusAug_eq_bot_of_solution (q : ℕ) [Fact q.Prime]
    (hq7 : 7 ≤ q) (hqp : q < p) (hp2 : p ≠ 2)
    (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (h : x ^ p = y ^ q + 1) :
    (mihIdeal p K q x hp2).map (reduceFull p K q) ⊓ UnitModule.plusAugIdeal p K q = ⊥ :=
  reduce_mihIdeal_inf_plusAug_eq_bot p K q hq7 hp2 (ne_of_gt hqp) x
    (cassels_growth p q Fact.out Fact.out hq7 hqp x y hx hy h)

end Catalan.Runge
end
end


-- Catalan.Thaine.IdealNonzero
section
namespace Catalan.Thaine

lemma ideal_triple_product_ne_bot
    (A : Type*) [CommRing A] (B I M J : Ideal A)
    (hB : B.annihilator = (I * M) * J)
    (hIM : I ⊔ M = ⊤) (hJM : J ⊔ M = ⊤) (hM : M ≠ ⊤) :
    (B * I) * J ≠ ⊥ := by
  intro hzero
  have hsmul : (I * J) • B = ⊥ := by
    rw [Ideal.smul_eq_mul]
    calc
      (I * J) * B = (B * I) * J := by ac_rfl
      _ = ⊥ := hzero
  have hann : I * J ≤ B.annihilator :=
    (Submodule.le_annihilator_iff).2 hsmul
  have hmul : I * J = (I * J) * M := by
    apply le_antisymm
    · calc
        I * J ≤ (I * M) * J := by simpa only [hB] using hann
        _ = (I * J) * M := by ac_rfl
    · exact Ideal.mul_le_left
  have hsub : I * J ≤ M := by
    rw [hmul]
    exact Ideal.mul_le_right
  have htop : I * J ⊔ M = ⊤ := by
    calc
      I * J ⊔ M = J ⊔ M :=
        Ideal.mul_sup_eq_of_coprime_left (I := I) (J := M) (K := J) hIM
      _ = ⊤ := hJM
  have hle : ⊤ ≤ M := by
    rw [← htop]
    exact sup_le hsub le_rfl
  exact hM (top_le_iff.mp hle)

end Catalan.Thaine
end


-- Catalan.CaseOne.PrimaryNaturality
section
noncomputable section
namespace Catalan.UnitQuotient

lemma primaryUnits_map
    (A B : Type*) [CommRing A] [CommRing B] (q : ℕ) (hq : 0 < q)
    (f : A →+* B) (u : Aˣ) (hu : u ∈ primaryUnits A q) :
    Units.map f.toMonoidHom u ∈ primaryUnits B q := by
  obtain ⟨v, hv⟩ := (mem_primaryUnits_iff A q hq u).mp hu
  apply (mem_primaryUnits_iff B q hq (Units.map f.toMonoidHom u)).mpr
  refine ⟨f v, ?_⟩
  obtain ⟨w, hw⟩ := hv
  refine ⟨f w, ?_⟩
  have huval : ((Units.map f.toMonoidHom u : Bˣ) : B) = f (u : A) := rfl
  rw [huval]
  simpa only [map_sub, map_pow, map_natCast, map_mul] using congrArg f hw

lemma primaryUnits_map_equiv_iff
    (A : Type*) [CommRing A] (q : ℕ) (hq : 0 < q)
    (e : A ≃+* A) (u : Aˣ) :
    Units.map e.toMonoidHom u ∈ primaryUnits A q ↔ u ∈ primaryUnits A q := by
  constructor
  · intro hu
    have hback := primaryUnits_map A A q hq e.symm.toRingHom
      (Units.map e.toMonoidHom u) hu
    have hcomp : Units.map e.symm.toMonoidHom
        (Units.map e.toMonoidHom u) = u := by
      apply Units.ext
      change e.symm (e (u : A)) = (u : A)
      rw [e.symm_apply_apply]
    rw [hcomp] at hback
    exact hback
  · intro hu
    exact primaryUnits_map A A q hq e.toRingHom u hu

end Catalan.UnitQuotient
end
end


-- ValuedFieldTheory.Ramification.GaloisValuation.ClosedFixingSubgroup
section
noncomputable section

namespace RamificationTheory

noncomputable abbrev closedFixingSubgroup
    (k Ω : Type*) [Field k] [Field Ω] [Algebra k Ω] [IsGalois k Ω]
    (K : IntermediateField k Ω) : ClosedSubgroup Gal(Ω/k) :=
  ⟨K.fixingSubgroup, InfiniteGalois.fixingSubgroup_isClosed K⟩

end RamificationTheory
end
end

