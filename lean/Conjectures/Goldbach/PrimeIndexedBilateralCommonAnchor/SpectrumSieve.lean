import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SieveWeights
import Mathlib
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SieveTransfer
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SieveModel

open Finset MeasureTheory
open scoped Classical
namespace BilateralAnchor

def specEvent (Q : ℕ) (b : ℤ) (p : ℕ) (_ : Unit) : Set (Unit → ZMod Q) :=
  {x | ((x ()).val : ZMod p) = -(b:ZMod p)}

variable {Q p : ℕ} [NeZero Q]

theorem specEvent_project (hp : p ∣ Q) (b : ℤ) :
    specEvent Q b p () = (fun x : Unit → ZMod Q => fun i => ZMod.castHom hp (ZMod p) (x i))
      ⁻¹' {fun _ : Unit => -(b:ZMod p)} := by
  ext x
  simp only [specEvent,Set.mem_ofPred_eq,Set.mem_preimage,Set.mem_singleton_iff]
  rw [funext_iff]
  have he := map_natCast (ZMod.castHom hp (ZMod p)) (x ()).val
  rw [ZMod.natCast_zmod_val] at he
  rw [← he]
  exact ⟨fun h i => by cases i; exact h, fun h => h ()⟩

theorem specEvent_depends (hp : p ∣ Q) (b : ℤ) (j : Unit) :
    sieveDepends {p} (fun x => x ∈ specEvent Q b p j) := by
  cases j
  rw [specEvent_project hp]
  intro x y hxy
  exact congrArg (fun f => f ∈ ({fun _ : Unit => -(b:ZMod p)} : Set (Unit → ZMod p)))
    (funext (hxy p (mem_singleton_self _) hp))

theorem specEvent_mass [NeZero p] [MeasurableSpace (Unit → ZMod Q)]
    [MeasurableSingletonClass (Unit → ZMod Q)] (hp : p ∣ Q) (b : ℤ) (j : Unit) :
    (blockProb _).real (specEvent Q b p j) = 1 / (p:ℝ) := by
  let : MeasurableSpace (Unit → ZMod p) := ⊤
  let : MeasurableSingletonClass (Unit → ZMod p) := ⟨fun _ => trivial⟩
  cases j
  rw [specEvent_project hp,blockProb_projection hp,blockProb_real]
  rw [Fintype.card_fun,ZMod.card,Fintype.card_unit,pow_one]
  congr 1
  apply Nat.cast_eq_one.mpr
  apply card_eq_one.mpr
  exact ⟨fun _ => -(b:ZMod p), by ext; simp⟩

noncomputable def specPrimes (S : Finset ℕ) (R z : ℝ) (n : ℕ) : Finset ℕ :=
  (range n).biUnion (atomBlock S R z)

noncomputable def specMajor (Q : ℕ) (S : Finset ℕ) (R z : ℝ) (n : ℕ)
    (b : ℤ) (x : Unit → ZMod Q) : ℝ :=
  atomNorm (specPrimes S R z n) *
    atomLargeWeight (atomBlock S R z) n (specEvent Q b) x

variable {S : Finset ℕ} {R z : ℝ} {n : ℕ}

theorem specMajor_cost (hp : sievePrimes Q (specPrimes S R z n))
    (hR : 1 ≤ R) (b : ℤ) :
    sieveCost Unit Q (specMajor Q S R z n b) (atomNorm (specPrimes S R z n) * R^16) := by
  have hh := atomLargeWeight_cost S R z hR n (specEvent Q b) hp
    (fun p h => specEvent_depends (hp p h).2 b)
  have he := zero_le_one.trans (atomNorm_one _ fun p h => (hp p h).1)
  unfold specMajor
  simpa only [Fintype.card_unit,mul_one,abs_of_nonneg he] using
    hh.scale (atomNorm (specPrimes S R z n))

omit [NeZero Q] in
theorem specMajor_nonneg (hp : sievePrimes Q (specPrimes S R z n))
    (b : ℤ) (x : Unit → ZMod Q) : 0 ≤ specMajor Q S R z n b x :=
  mul_nonneg (zero_le_one.trans (atomNorm_one _ fun p h => (hp p h).1))
    (atomLargeWeight_nonneg _ _ _ _)

theorem specMajor_mean (hp : sievePrimes Q (specPrimes S R z n))
    (hR : 1 ≤ R) (hz : 50 ≤ z) (b : ℤ) :
    sieveMean (specMajor Q S R z n b) ≤ Real.exp (20 + blockSieveError 1) := by
  let : MeasurableSpace (Unit → ZMod Q) := ⊤
  let : MeasurableSingletonClass (Unit → ZMod Q) := ⟨fun _ => trivial⟩
  have hh := atomLargeWeight_bound S R z hR hz n (specEvent Q b)
    (by simp) hp (fun p h => specEvent_depends (hp p h).2 b)
    (by
      intro p h
      let : NeZero p := ⟨(hp p h).1.ne_zero⟩
      exact specEvent_mass (hp p h).2 b)
    (fun _ _ i j h => (h (Subsingleton.elim i j)).elim)
  unfold specMajor
  rw [sieveMean_scale,mul_comm]
  simpa only [atomNorm,specPrimes,Fintype.card_unit,pow_one] using hh

end BilateralAnchor

open Finset

namespace BilateralAnchor

/-- Separation of the dilated residue from every multiple of M. -/
def specGap (M D r d : ℕ) : Prop :=
  ∀ a : ℤ, (D : ℤ) ≤ |(d : ℤ)*r - a*M|

/-- Two failures at short dilations necessarily describe the same rational
number, since the difference of the cross products is an integer. -/
private theorem spec_cross {M D r d e : ℕ} {a b : ℤ}
    (hD : 1 ≤ D) (hM : 4*D^2 ≤ M) (hd : d ≤ D) (he : e ≤ D)
    (ha : |(d : ℤ)*r - a*M| < (D : ℤ)) (hb : |(e : ℤ)*r - b*M| < (D : ℤ)) :
    a*e = b*d := by
  have hM' : 4*(D : ℤ)^2 ≤ M := by exact_mod_cast hM
  have hd' : (d : ℤ) ≤ D := by exact_mod_cast hd
  have he' : (e : ℤ) ≤ D := by exact_mod_cast he
  have hD' : 1 ≤ (D : ℤ) := by exact_mod_cast hD
  have hlt : |(a*e - b*d) * M| < (M : ℤ) := by
    calc
      _ = |((e : ℤ)*r - b*M)*d - ((d : ℤ)*r - a*M)*e| := by ring_nf
      _ ≤ |((e : ℤ)*r - b*M)*d| + |((d : ℤ)*r - a*M)*e| := abs_sub _ _
      _ ≤ (D : ℤ)*D + D*D := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg d),
          abs_of_nonneg (Int.natCast_nonneg e)]
        exact add_le_add (mul_le_mul hb.le hd' (by positivity) (by positivity))
          (mul_le_mul ha.le he' (by positivity) (by positivity))
      _ < _ := by nlinarith
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg M)] at hlt
  by_contra h
  have hpos : 0 < |a*e - b*d| := abs_pos.mpr (sub_ne_zero.mpr h)
  exact hlt.not_ge (le_mul_of_one_le_left (Int.natCast_nonneg M) hpos)

/-- If the initial frequency is separated, any short dilation failing
separation is a multiple of one fixed prime. -/
theorem spec_avoid_prime (M D r : ℕ) (hD : 1 ≤ D) (hM : 4*D^2 ≤ M) (_hr : r < M) :
    ∃ p : ℕ, p.Prime ∧ (specGap M D r 1 →
      ∀ d : ℕ, 1 ≤ d → d ≤ D → ¬p ∣ d → specGap M D r d) := by
  by_cases hgap : specGap M D r 1
  · by_cases hbad : ∃ d : ℕ, 1 ≤ d ∧ d ≤ D ∧ ¬specGap M D r d
    · obtain ⟨d,hd,hd',ha⟩ := hbad
      obtain ⟨a,ha⟩ := not_forall.mp ha
      have ha' := lt_of_not_ge ha
      let q := Rat.divInt a (d : ℤ)
      have hq : q.den ≠ 1 := by
        intro h1
        have hd0 : (d : ℤ) ≠ 0 := by omega
        have hdiv : (d : ℤ) ∣ a := by
          rw [← Rat.den_div_intCast_eq_one_iff _ _ hd0, Rat.intCast_div_eq_divInt]
          exact h1
        obtain ⟨u,hu⟩ := hdiv
        have hg := hgap u
        rw [Nat.cast_one, one_mul] at hg
        rw [hu, mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (Int.natCast_nonneg d)] at ha'
        exact ha'.not_ge (hg.trans (le_mul_of_one_le_left (abs_nonneg _) (by omega)))
      obtain ⟨p,hp,hpq⟩ := Nat.exists_prime_and_dvd hq
      refine ⟨p,hp,?_⟩
      intro _ e he he' hpe b
      by_contra hb
      have hc := spec_cross hD hM hd' he' ha' (lt_of_not_ge hb)
      have hqe : q = Rat.divInt b (e : ℤ) :=
        (Rat.divInt_eq_divInt_iff (by omega : (d : ℤ) ≠ 0) (by omega : (e : ℤ) ≠ 0)).mpr hc
      apply hpe
      refine hpq.trans ?_
      rw [hqe]
      exact Int.natCast_dvd_natCast.mp (Rat.den_dvd b (e : ℤ))
    · exact ⟨2, Nat.prime_two, fun _ d hd hd' _ => by_contra fun h =>
        hbad ⟨d,hd,hd',h⟩⟩
  · exact ⟨2, Nat.prime_two, fun h => (hgap h).elim⟩

/-- Remove at most one prime for each ordered pair of frequencies. -/
theorem spec_avoid_primes (M D : ℕ) [NeZero M] (hD : 1 ≤ D) (hM : 4*D^2 ≤ M)
    (B : Finset (ZMod M)) :
    ∃ S : Finset ℕ, S.card ≤ B.card^2 ∧ (∀ p ∈ S, p.Prime) ∧
      ∀ x ∈ B, ∀ y ∈ B, specGap M D (x-y).val 1 →
        ∀ d : ℕ, 1 ≤ d → d ≤ D → (∀ p ∈ S, ¬p ∣ d) → specGap M D (x-y).val d := by
  classical
  choose p hp h using fun r : ZMod M => spec_avoid_prime M D r.val hD hM r.val_lt
  refine ⟨(B ×ˢ B).image (fun t => p (t.1-t.2)), ?_, ?_, ?_⟩
  · exact card_image_le.trans (by rw [card_product, sq])
  · intro q hq
    obtain ⟨t, _, rfl⟩ := mem_image.mp hq
    exact hp _
  · intro x hx y hy hg d hd hd' hS
    exact h (x-y) hg d hd hd' (hS _ (mem_image.mpr
      ⟨(x,y), mem_product.mpr ⟨hx,hy⟩, rfl⟩))

theorem spec_avoid (M D : ℕ) [NeZero M] (hD : 1 ≤ D) (hM : 4*D^2 ≤ M)
    (B : Finset (ZMod M)) :
    ∃ S : Finset ℕ, S.card ≤ B.card^2 ∧
      ∀ x ∈ B, ∀ y ∈ B, specGap M D (x-y).val 1 →
        ∀ d : ℕ, 1 ≤ d → d ≤ D → (∀ p ∈ S, ¬p ∣ d) → specGap M D (x-y).val d := by
  obtain ⟨S,hS,_,h⟩ := spec_avoid_primes M D hD hM B
  exact ⟨S,hS,h⟩

end BilateralAnchor

open Finset

namespace BilateralAnchor

theorem specPrimes_sub (S : Finset ℕ) (R z : ℝ) (n : ℕ) :
    specPrimes S R z n ⊆ S := by
  intro p hp
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
  exact (mem_filter.mp hi).1

theorem spec_omit_sub (R z : ℝ) (n : ℕ) (S : Finset ℕ) :
    specPrimes (atomPrimes R \ S) R z n ⊆ atomPrimes R :=
  (specPrimes_sub _ _ _ _).trans sdiff_subset

theorem spec_omit_disjoint (R z : ℝ) (n : ℕ) (S : Finset ℕ) :
    Disjoint (specPrimes (atomPrimes R \ S) R z n) S := by
  exact disjoint_left.mpr fun p hp hs =>
    (mem_sdiff.mp (specPrimes_sub _ _ _ _ hp)).2 hs

/-- The modulus carried by the surviving primes avoids each omitted prime. -/
theorem spec_omit_modulus (R z : ℝ) (n : ℕ) (S : Finset ℕ) :
    let T := specPrimes (atomPrimes R \ S) R z n
    let Q := ∏ p ∈ T, p
    Q ≠ 0 ∧ sievePrimes Q T ∧ ∀ p ∈ S, p.Prime → ¬p ∣ Q := by
  intro T Q
  have ht (p : ℕ) (hp : p ∈ T) : p.Prime :=
    (mem_atomPrimes.mp (spec_omit_sub R z n S hp)).1
  refine ⟨(prod_pos fun p hp => (ht p hp).pos).ne',
    fun p hp => ⟨ht p hp, dvd_prod_of_mem id hp⟩, ?_⟩
  intro p hp hprime hd
  obtain ⟨q,hq,hpq⟩ := (hprime.prime.dvd_finsetProd_iff id).mp hd
  have he : p = q := (Nat.prime_dvd_prime_iff_eq hprime (ht q hq)).mp hpq
  exact disjoint_left.mp (spec_omit_disjoint R z n S) hq (he ▸ hp)

/-- At most z omitted primes above z contribute a bounded Euler product. -/
private theorem spec_omit_large (z : ℝ) (hz : 50 ≤ z) (T : Finset ℕ)
    (hT : (T.card : ℝ) ≤ z) (ht : ∀ p ∈ T, z < (p : ℝ)) :
    atomNorm T ≤ Real.exp 2 := by
  have hz0 : 0 < z := by linarith
  have hp0 (p : ℕ) (hp : p ∈ T) : 0 < (p : ℝ)-1 := by linarith [ht p hp]
  calc
    _ ≤ ∏ _p ∈ T, Real.exp (2/z) := by
      refine prod_le_prod₀
        (fun p hp => div_nonneg (Nat.cast_nonneg _) (hp0 p hp).le) fun p hp => ?_
      refine le_trans ?_ (Real.add_one_le_exp (2/z))
      have h := hp0 p hp
      field_simp
      linarith [ht p hp]
    _ = Real.exp ((T.card : ℝ) * (2/z)) := by
      rw [← Real.exp_sum, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [Real.exp_le_exp, ← mul_div_assoc, div_le_iff₀ hz0]
      linarith

/-- Keeping the large-prime blocks outside a prescribed exceptional set
loses at most the small-prime normalization and a constant factor. -/
theorem spec_omit (R z : ℝ) (n : ℕ) (hR : 6 ≤ R) (hz : 50 ≤ z)
    (hn : R ^ ((1/2 : ℝ)^n) ≤ z) (S : Finset ℕ) (hS : (S.card : ℝ) ≤ z) :
    Real.log R ≤ (60 * Real.log z * Real.exp 2) *
      atomNorm (specPrimes (atomPrimes R \ S) R z n) := by
  let A := (atomPrimes R).filter fun p : ℕ => (p : ℝ) ≤ z
  let B := (atomPrimes R).filter fun p : ℕ => ¬(p : ℝ) ≤ z
  let D := B.filter fun p => p ∈ S
  let T := specPrimes (atomPrimes R \ S) R z n
  have ht : T = B.filter (fun p => p ∉ S) := by
    unfold T specPrimes B
    rw [atomBlock_union _ R z (by linarith) n hn]
    ext p
    simp only [mem_filter, mem_sdiff, mem_atomPrimes, not_le]
    tauto
  have hA : A ⊆ atomPrimes z := fun p hp =>
    mem_atomPrimes.mpr ⟨(mem_atomPrimes.mp (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩
  have hD : D ⊆ S := fun p hp => (mem_filter.mp hp).2
  have hd : atomNorm D ≤ Real.exp 2 :=
    spec_omit_large z hz D ((Nat.cast_le.mpr (card_le_card hD)).trans hS)
      (fun p hp => lt_of_not_ge (mem_filter.mp (mem_filter.mp hp).1).2)
  have hnD : 0 ≤ atomNorm D := zero_le_one.trans (atomNorm_one D fun p hp =>
    (mem_atomPrimes.mp (mem_filter.mp (mem_filter.mp hp).1).1).1)
  have hnT : 0 ≤ atomNorm T := zero_le_one.trans (atomNorm_one T fun p hp =>
    (mem_atomPrimes.mp (spec_omit_sub R z n S hp)).1)
  have hdecomp : atomNorm (atomPrimes R) = atomNorm A * atomNorm D * atomNorm T := by
    rw [mul_assoc, ht]
    unfold atomNorm D
    rw [prod_filter_mul_prod_filter_not B (fun p => p ∈ S)]
    exact (prod_filter_mul_prod_filter_not (atomPrimes R)
      (fun p : ℕ => (p : ℝ) ≤ z) (fun p => (p : ℝ)/(p-1))).symm
  refine (atomNorm_bounds R hR).1.trans (hdecomp.le.trans ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (atomNorm_subset z (by linarith) A hA) hd hnD
      (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))) hnT

end BilateralAnchor

open Finset

namespace BilateralAnchor

/-- Every sieving prime is too small to divide the prime absolute value
of the shifted argument. All the block weights therefore equal one. -/
theorem specMajor_prime (R z : ℝ) (n : ℕ) (S : Finset ℕ) {Q : ℕ} [NeZero Q]
    (hq : sievePrimes Q (specPrimes (atomPrimes R \ S) R z n)) (b : ℤ) (x : ℕ)
    (hp : (b + (x : ℤ)).natAbs.Prime) (hb : R < ((b + (x : ℤ)).natAbs : ℝ)) :
    specMajor Q (atomPrimes R \ S) R z n b (fun _ => (x : ZMod Q)) =
      atomNorm (specPrimes (atomPrimes R \ S) R z n) := by
  have hnone (i : ℕ) (hi : i ∈ range n) (j : Unit) :
      blockHits (atomBlock (atomPrimes R \ S) R z i) (specEvent Q b)
        (fun _ => (x : ZMod Q)) j = ∅ := by
    classical
    cases j
    refine filter_eq_empty_iff.mpr fun p hpi he => ?_
    have hmem : p ∈ specPrimes (atomPrimes R \ S) R z n := mem_biUnion.mpr ⟨i,hi,hpi⟩
    obtain ⟨hprime,hd⟩ := hq p hmem
    have hle := (mem_atomPrimes.mp (spec_omit_sub R z n S hmem)).2
    rw [specEvent_project hd, Set.mem_preimage, Set.mem_singleton_iff] at he
    have hx : (x : ZMod p) = -(b : ZMod p) := by
      simpa only [map_natCast] using congrFun he ()
    have hdvd : (p : ℤ) ∣ (b + (x : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_natCast, hx, add_neg_cancel]
    have heq : p = (b + (x : ℤ)).natAbs :=
      (Nat.prime_dvd_prime_iff_eq hprime hp).mp (Int.natCast_dvd.mp hdvd)
    exact hb.not_ge (heq ▸ hle)
  rw [specMajor, atomLargeWeight, prod_eq_one, mul_one]
  intro i hi
  unfold atomBunch
  exact prod_eq_one fun j _ => by rw [hnone i hi j, E_empty]

/-- Pointwise coverage of a nonnegative weight supported on large shifted primes. -/
theorem specMajor_cover (R z : ℝ) (n : ℕ) (hR : 6 ≤ R) (hz : 50 ≤ z)
    (hn : R ^ ((1/2 : ℝ)^n) ≤ z) (S : Finset ℕ) (hS : (S.card : ℝ) ≤ z)
    {Q : ℕ} [NeZero Q] (hq : sievePrimes Q (specPrimes (atomPrimes R \ S) R z n))
    (b : ℤ) (x : ℕ) (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 320000 * Real.log R)
    (hv'' : v ≠ 0 → (b + (x : ℤ)).natAbs.Prime ∧ R < ((b + (x : ℤ)).natAbs : ℝ)) :
    v ≤ (320000 * (60 * Real.log z * Real.exp 2)) *
      specMajor Q (atomPrimes R \ S) R z n b (fun _ => (x : ZMod Q)) := by
  rcases hv.eq_or_lt with he|he
  · rw [← he]
    have hlog := Real.log_nonneg (by linarith : 1 ≤ z)
    exact mul_nonneg (by positivity) (specMajor_nonneg hq _ _)
  · obtain ⟨hp,hb⟩ := hv'' he.ne'
    rw [specMajor_prime R z n S hq b x hp hb, mul_assoc]
    exact hv'.trans (mul_le_mul_of_nonneg_left (spec_omit R z n hR hz hn S hS) (by norm_num))

end BilateralAnchor

open Finset
namespace BilateralAnchor

/-- In one dimension the lattice boundary cost is independent of the length,
including the case of an empty interval. -/
theorem spec_mean (M : ℕ) {Q : ℕ} [NeZero Q] {f : (Unit → ZMod Q) → ℝ} {c : ℝ}
    (hf : sieveCost Unit Q f c) :
    |(∑ n ∈ range M, f (fun _ => (n : ZMod Q))) - M * sieveMean f| ≤ 2*c := by
  let e : ℕ ↪ (Unit → ℤ) :=
    ⟨fun n _ => n, fun _ _ h => Int.ofNat_inj.mp (congrFun h ())⟩
  let I := Icc (0 : ℤ) ((M : ℤ) - 1)
  have hk (x : Unit → ℤ) : x ∈ (range M).map e ↔ x () ∈ I := by
    simp only [mem_map, mem_range, I, mem_Icc]
    constructor
    · rintro ⟨n, hn, rfl⟩
      change 0 ≤ (n : ℤ) ∧ (n : ℤ) ≤ (M : ℤ) - 1
      omega
    · rintro ⟨ha, hb⟩
      refine ⟨(x ()).toNat, by omega, ?_⟩
      funext i
      cases i
      exact Int.toNat_of_nonneg ha
  have h := sieve_lattice (fun _ : Unit => 0) (fun _ => 0) (fun _ => (M : ℤ) - 1)
      (fun _ _ : Unit => 1) 1 (fun _ => ⟨(), one_ne_zero⟩) (by simp)
      ((range M).map e) I (fun x => by simpa [I] using hk x)
      (fun x hx i => by cases i; exact (hk x).mp hx) hf
  have he (n : ℕ) (i : Unit) : e n i = (n : ℤ) := rfl
  simpa [sieveSum, sum_map, he, mul_comm c] using h

theorem spec_sum_val (M : ℕ) [NeZero M] {α : Type*} [AddCommMonoid α] (g : ℕ → α) :
    ∑ n : ZMod M, g n.val = ∑ n ∈ range M, g n := by
  refine sum_nbij' ZMod.val (fun n => (n : ZMod M)) ?_ ?_ ?_ ?_ ?_
  · exact fun n _ => mem_range.mpr (ZMod.val_lt n)
  · exact fun _ _ => mem_univ _
  · exact fun n _ => ZMod.natCast_zmod_val n
  · exact fun n hn => ZMod.val_natCast_of_lt (mem_range.mp hn)
  · exact fun _ _ => rfl

theorem spec_mean_zmod (M : ℕ) [NeZero M] {Q : ℕ} [NeZero Q] {f : (Unit → ZMod Q) → ℝ}
    {c : ℝ} (hf : sieveCost Unit Q f c) :
    |(∑ n : ZMod M, f (fun _ => (n.val : ZMod Q))) - M * sieveMean f| ≤ 2*c := by
  rw [spec_sum_val M (fun n => f (fun _ => (n : ZMod Q)))]
  exact spec_mean M hf

end BilateralAnchor

open Finset

namespace BilateralAnchor

private theorem spec_char_signed (M : ℕ) [NeZero M] (y : ℤ) :
    ‖1 - ZMod.stdAddChar (y : ZMod M)‖ =
      2 * |Real.sin (Real.pi * (y : ℝ) / M)| := by
  have he : 2 * (Real.pi : ℂ) * Complex.I * y / M =
      Complex.I * ((2 * (Real.pi * (y : ℝ) / M) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [norm_sub_rev, ZMod.stdAddChar_coe, he, Complex.norm_exp_I_mul_ofReal_sub_one,
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.norm_eq_abs,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem spec_char_min (M : ℕ) [NeZero M] (r : ZMod M) :
    |(r.valMinAbs : ℝ)| ≤ (M : ℝ) * ‖1 - ZMod.stdAddChar r‖ := by
  have hp : 0 < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hπ := Real.pi_pos
  have hx : |(r.valMinAbs : ℝ)| * 2 ≤ (M : ℝ) := by
    have he : |r.valMinAbs| * 2 ≤ (M : ℤ) := by
      rw [← abs_of_pos (by norm_num : (0 : ℤ) < 2), ← abs_mul, abs_le]
      exact ⟨r.valMinAbs_mem_Ioc.1.le, r.valMinAbs_mem_Ioc.2⟩
    exact_mod_cast he
  have ha : |Real.pi * (r.valMinAbs : ℝ) / M| ≤ Real.pi / 2 := by
    rw [abs_div, abs_mul, abs_of_pos hp, abs_of_pos hπ, div_le_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_left hx hπ.le]
  have he := spec_char_signed M r.valMinAbs
  rw [ZMod.coe_valMinAbs] at he
  rw [he]
  calc
    _ ≤ 4 * |(r.valMinAbs : ℝ)| := by linarith [abs_nonneg (r.valMinAbs : ℝ)]
    _ = M * (2 * (2 / Real.pi * |Real.pi * (r.valMinAbs : ℝ) / M|)) := by
      rw [abs_div, abs_mul, abs_of_pos hp, abs_of_pos hπ]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin ha) zero_le_two) hp.le

theorem spec_far_raw (M D : ℕ) [NeZero M] (r : ZMod M) (d : ℕ)
    (h : ∀ a : ℤ, (D : ℤ) ≤ |(d : ℤ)*r.val - a*M|) :
    (D : ℝ) ≤ (M : ℝ) * ‖1 - ZMod.stdAddChar ((d : ZMod M)*r)‖ := by
  let y := (d : ZMod M) * r
  have he : (y.valMinAbs : ZMod M) = (((d : ℤ)*r.val : ℤ) : ZMod M) := by
    rw [ZMod.coe_valMinAbs, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_zmod_val]
  obtain ⟨a, ha⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  have hy : (d : ℤ)*r.val - a*M = y.valMinAbs := by linarith
  have hd := h a
  rw [hy] at hd
  exact (show (D : ℝ) ≤ |(y.valMinAbs : ℝ)| by exact_mod_cast hd).trans (spec_char_min M y)

theorem spec_near_raw (M D : ℕ) [NeZero M] (r : ZMod M)
    (h : ¬ ∀ a : ℤ, (D : ℤ) ≤ |(1 : ℤ)*r.val - a*M|) :
    (M : ℝ) * ‖1 - ZMod.stdAddChar r‖ ≤ 10 * D := by
  obtain ⟨a, ha⟩ := not_forall.mp h
  let y := (1 : ℤ)*r.val - a*M
  have hy : |(y : ℝ)| ≤ (D : ℝ) := by
    exact_mod_cast (show |y| ≤ (D : ℤ) from (lt_of_not_ge ha).le)
  have hcast : (y : ZMod M) = r := by
    simp [y]
  have hp : 0 < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have he := spec_char_signed M y
  rw [hcast] at he
  rw [he]
  calc
    _ ≤ M * (2 * |Real.pi * (y : ℝ) / M|) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two) hp.le
    _ = (2 * Real.pi) * |(y : ℝ)| := by
      rw [abs_div, abs_mul, abs_of_pos hp, abs_of_pos Real.pi_pos]
      field_simp
    _ ≤ _ := mul_le_mul (by linarith [Real.pi_lt_four]) hy (abs_nonneg _) (by norm_num)

private theorem spec_shift_diff (M d : ℕ) (F : ℕ → ℂ) (hf : ∀ n, ‖F n‖ ≤ 1) :
    ‖(∑ n ∈ range M, F n) - (∑ n ∈ range M, F (n+d))‖ ≤ 2 * (d : ℝ) := by
  have h (G : ℕ → ℂ) (hg : ∀ n, ‖G n‖ ≤ 1) : ‖∑ n ∈ range d, G n‖ ≤ (d : ℝ) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => hg i).trans_eq ?_)
    simp
  have he := sum_range_add F M d
  have he' := sum_range_add F d M
  rw [Nat.add_comm d M] at he'
  have heq : (∑ n ∈ range M, F n) - (∑ n ∈ range M, F (n+d)) =
      (∑ n ∈ range d, F n) - (∑ n ∈ range d, F (M+n)) := by
    simp_rw [Nat.add_comm _ d]
    linear_combination he' - he
  rw [heq, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h F hf) (h _ (fun n => hf (M+n))))

theorem spec_period_raw (M D : ℕ) [NeZero M] (r : ZMod M) (d : ℕ)
    (h : ∀ a : ℤ, (D : ℤ) ≤ |(d : ℤ)*r.val - a*M|)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n ∧ w n ≤ 1) (hper : ∀ n, w (n+d) = w n) :
    ‖∑ n ∈ range M, (w n : ℂ) * ZMod.stdAddChar ((n : ZMod M)*r)‖ * D ≤
      2 * d * (M : ℝ) := by
  let F (n : ℕ) := (w n : ℂ) * ZMod.stdAddChar ((n : ZMod M)*r)
  let z := ZMod.stdAddChar ((d : ZMod M)*r)
  have hf (n : ℕ) : ‖F n‖ ≤ 1 := by
    unfold F
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hw n).1, show ‖ZMod.stdAddChar ((n : ZMod M)*r)‖ = 1 from
        Circle.norm_coe _, mul_one]
    exact (hw n).2
  have hshift (n : ℕ) : F (n+d) = F n * z := by
    simp only [F, z, hper, Nat.cast_add, add_mul, AddChar.map_add_eq_mul, mul_assoc]
  have hs := spec_shift_diff M d F hf
  simp_rw [hshift, ← sum_mul, ← mul_one_sub, norm_mul] at hs
  refine (mul_le_mul_of_nonneg_left (spec_far_raw M D r d h) (norm_nonneg _)).trans ?_
  rw [mul_comm (M : ℝ), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)

end BilateralAnchor

open Finset

namespace BilateralAnchor

theorem spec_far (M D : ℕ) [NeZero M] (r : ZMod M) (d : ℕ)
    (h : specGap M D r.val d) :
    (D : ℝ) ≤ (M : ℝ) * ‖1 - ZMod.stdAddChar ((d : ZMod M)*r)‖ :=
  spec_far_raw M D r d h

theorem spec_near (M D : ℕ) [NeZero M] (r : ZMod M)
    (h : ¬ specGap M D r.val 1) :
    (M : ℝ) * ‖1 - ZMod.stdAddChar r‖ ≤ 10 * D :=
  spec_near_raw M D r h

theorem spec_period (M D : ℕ) [NeZero M] (r : ZMod M) (d : ℕ)
    (h : specGap M D r.val d)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n ∧ w n ≤ 1) (hper : ∀ n, w (n+d) = w n) :
    ‖∑ n ∈ range M, (w n : ℂ) * ZMod.stdAddChar ((n : ZMod M)*r)‖ * D ≤
      2 * d * (M : ℝ) :=
  spec_period_raw M D r d h w hw hper

end BilateralAnchor

open Finset
namespace BilateralAnchor

/-- Summing the shifted weights over a period gives the same number at each index.
Each one-step shift changes the weighted geometric sum by at most two boundary
terms plus the phase change times the length. -/
theorem spec_close_root (M d : ℕ) (hd : 1 ≤ d)
    (z : ℂ) (hz : ‖z‖ = 1) (hzM : z ^ M = 1) (hne : z ≠ 1)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n ∧ w n ≤ 1) (hp : ∀ n, w (n+d) = w n) :
    ‖∑ n ∈ range M, (w n : ℂ) * z^n‖ ≤ (d : ℝ) * (2 + M * ‖1-z‖) := by
  let F (j n : ℕ) := (w (j+n) : ℂ) * z^n
  let S (j : ℕ) := ∑ n ∈ range M, F j n
  let B : ℝ := 2 + M * ‖1-z‖
  have hF (j n : ℕ) : ‖F j n‖ ≤ 1 := by
    unfold F
    rw [norm_mul, norm_pow, hz, one_pow, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw _).1]
    exact (hw _).2
  have hS (j : ℕ) : ‖S j‖ ≤ M := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun n _ => hF j n).trans_eq ?_)
    simp
  have step (j : ℕ) : ‖S j - S (j+1)‖ ≤ B := by
    have hrec : S j + F j M = S (j+1) * z + F j 0 := by
      unfold S
      rw [← sum_range_succ, sum_range_succ', sum_mul]
      refine congrArg (· + F j 0) (sum_congr rfl fun n _ => ?_)
      unfold F
      rw [show j+(n+1) = j+1+n by omega, pow_succ, mul_assoc]
    have he : S j - S (j+1) = (F j 0 - F j M) - S (j+1) * (1-z) := by
      linear_combination hrec
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_right (hS _) (norm_nonneg _))
    exact (norm_sub_le _ _).trans ((add_le_add (hF j 0) (hF j M)).trans_eq (by norm_num))
  have shift (j : ℕ) : ‖S 0 - S j‖ ≤ (j : ℝ) * B := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (S j) _).trans (add_le_add ih (step j))
  have hperiod (n : ℕ) : (∑ j ∈ range d, w (j+n)) = ∑ j ∈ range d, w j := by
    have h : (∑ j ∈ range n, w j) + (∑ j ∈ range d, w (n+j)) =
        (∑ j ∈ range d, w j) + ∑ j ∈ range n, w (d+j) := by
      rw [← sum_range_add, ← sum_range_add, add_comm n d]
    simp_rw [show ∀ j, w (d+j) = w j from fun j => by rw [add_comm, hp],
      show ∀ j, w (n+j) = w (j+n) from fun j => by rw [add_comm]] at h
    exact add_left_cancel (h.trans (add_comm _ _))
  have hzero : ∑ j ∈ range d, S j = 0 := by
    have hgeom : ∑ n ∈ range M, z ^ n = 0 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
      rw [geom_sum_mul, hzM, sub_self, zero_mul]
    unfold S F
    rw [sum_comm]
    simp_rw [← sum_mul, ← Complex.ofReal_sum, hperiod]
    rw [← mul_sum, hgeom, mul_zero]
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from hd)
  have hsum : ‖∑ j ∈ range d, (S 0 - S j)‖ ≤ (d : ℝ) * ((d : ℝ) * B) := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_card_nsmul _ _ ((d : ℝ) * B) fun j hj => (shift j).trans ?_).trans_eq ?_
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hj).le)
        (by unfold B; positivity)
    · rw [card_range, nsmul_eq_mul]
  rw [sum_sub_distrib, hzero, sub_zero, sum_const, card_range, nsmul_eq_mul, norm_mul,
    Complex.norm_natCast] at hsum
  have hzero' : S 0 = ∑ n ∈ range M, (w n : ℂ) * z^n := by simp [S, F]
  rw [← hzero']
  exact le_of_mul_le_mul_left hsum hd'

theorem spec_close (M d D : ℕ) [NeZero M] (hd : 1 ≤ d) (hD : 4 * D^2 ≤ M)
    (r : ZMod M) (hr : r ≠ 0) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n ∧ w n ≤ 1)
    (hp : ∀ n, w (n+d) = w n) (hχ : (M : ℝ) * ‖1 - ZMod.stdAddChar r‖ ≤ 10 * D) :
    ‖∑ n ∈ range M, (w n : ℂ) * ZMod.stdAddChar ((n : ZMod M)*r)‖ * D ≤
      20 * d * (M : ℝ) := by
  have he (n : ℕ) : ZMod.stdAddChar ((n : ZMod M)*r) = ZMod.stdAddChar r ^ n := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  have hM : ZMod.stdAddChar r ^ M = 1 := by rw [← he]; simp
  have hne : ZMod.stdAddChar r ≠ 1 := by
    rw [← (ZMod.stdAddChar (N := M)).map_zero_eq_one]
    exact ZMod.injective_stdAddChar.ne hr
  have hs := spec_close_root M d hd (ZMod.stdAddChar r) (Circle.norm_coe _) hM hne w hw hp
  simp_rw [he]
  refine (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg D)).trans ?_
  rw [mul_assoc, show 20 * (d : ℝ) * M = d * (20 * (M : ℝ)) by ring]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
  have h₂ : 4 * (D : ℝ)^2 ≤ M := by exact_mod_cast hD
  have h₁ : (D : ℝ) ≤ (D : ℝ)^2 := by
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) D
  nlinarith [mul_le_mul_of_nonneg_right hχ (Nat.cast_nonneg D)]

end BilateralAnchor

open Finset
namespace BilateralAnchor

variable {M Q : ℕ} [NeZero M] [NeZero Q]

noncomputable def specSum (f : (Unit → ZMod Q) → ℝ) (r : ZMod M) : ℂ :=
  ∑ n ∈ range M, (f (fun _ => (n:ZMod Q)) : ℂ) * ZMod.stdAddChar ((n:ZMod M)*r)

omit [NeZero Q] in
theorem spec_trivial (r : ZMod M) (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n ∧ w n ≤ 1) :
    ‖∑ n ∈ range M, (w n:ℂ) * ZMod.stdAddChar ((n:ZMod M)*r)‖ ≤ (M:ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range M, (1:ℝ) := by
      refine sum_le_sum fun i _ => ?_
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw i).1,
        show ‖ZMod.stdAddChar ((i:ZMod M)*r)‖ = 1 from Circle.norm_coe _,mul_one]
      exact (hw i).2
    _ = _ := by simp

/-- All quotient periods may use the same gap criterion. Periods above
the testing threshold are harmless by their cost alone. -/
theorem spec_cost {D : ℕ} (hD : 4*D^2 ≤ M)
    (r : ZMod M) (hr : r ≠ 0)
    (hg : specGap M D r.val 1 → ∀ d : ℕ, 1 ≤ d → d ≤ D → d ∣ Q → specGap M D r.val d)
    {f : (Unit → ZMod Q) → ℝ} {c : ℝ} (hf : sieveCost Unit Q f c) :
    ‖specSum f r‖ * D ≤ 20 * c * M := by
  induction hf with
  | atom q hq F hF =>
    let w (n : ℕ) := F (fun _ => (n:ZMod q))
    have hw (n) : 0 ≤ w n ∧ w n ≤ 1 := hF _
    have hp (n) : w (n+q) = w n := by simp [w]
    have he : 1 ≤ q := Nat.succ_le_of_lt (NeZero.pos q)
    simp only [specSum,map_natCast]
    by_cases h : specGap M D r.val 1
    · by_cases hq' : q ≤ D
      · refine (spec_period M D r q (hg h q he hq' hq) w hw hp).trans ?_
        gcongr
        norm_num
      · refine (mul_le_mul_of_nonneg_right (spec_trivial r w hw) (Nat.cast_nonneg D)).trans ?_
        rw [mul_comm (M:ℝ)]
        exact mul_le_mul_of_nonneg_right
          ((Nat.cast_le.mpr ((lt_of_not_ge hq').le)).trans (le_mul_of_one_le_left (by positivity)
            (by norm_num))) (Nat.cast_nonneg _)
    · exact spec_close M q D he hD r hr w hw hp (spec_near M D r h)
  | @sum f g a b _ _ ih₁ ih₂ =>
    have he : specSum (fun x => f x + g x) r = specSum f r + specSum g r := by
      simp only [specSum,Complex.ofReal_add,add_mul,sum_add_distrib]
    rw [he]
    refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (Nat.cast_nonneg D)).trans ?_
    rw [add_mul]
    exact (add_le_add ih₁ ih₂).trans_eq (by ring)
  | @scale f a t _ ih =>
    have he : specSum (fun x => t * f x) r = (t:ℂ) * specSum f r := by
      simp only [specSum,Complex.ofReal_mul,mul_sum,mul_assoc]
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (abs_nonneg _)).trans_eq (by ring)
  | mono _ h ih => exact ih.trans (by gcongr)

end BilateralAnchor

open Finset
open scoped ComplexConjugate

namespace BilateralAnchor

variable {M : ℕ} [NeZero M]

/-- Normalized Fourier coefficient with the positive sign convention. -/
noncomputable def specHat (f : ZMod M → ℝ) (r : ZMod M) : ℂ :=
  (∑ n : ZMod M, (f n : ℂ) * ZMod.stdAddChar (n*r)) / (M : ℂ)

theorem specHat_zero (f : ZMod M → ℝ) :
    specHat f 0 = (((∑ n, f n) / (M : ℝ) : ℝ) : ℂ) := by
  simp [specHat]

theorem specHat_sum (f : ZMod M → ℝ) (r : ZMod M) :
    (∑ n : ZMod M, (f n : ℂ) * ZMod.stdAddChar (n*r)) = (M : ℂ) * specHat f r := by
  rw [specHat, mul_div_cancel₀ _ (by exact_mod_cast (NeZero.ne M))]

theorem specHat_neg (f : ZMod M → ℝ) (r : ZMod M) :
    specHat f (-r) = conj (specHat f r) := by
  simp only [specHat, mul_neg, AddChar.map_neg_eq_conj, map_div₀, map_sum, map_mul,
    Complex.conj_ofReal, map_natCast]

theorem norm_specHat (f : ZMod M → ℝ) (r : ZMod M) :
    ‖specHat f r‖ = ‖∑ n : ZMod M, (f n : ℂ) * ZMod.stdAddChar (n*r)‖ / (M : ℝ) := by
  rw [specHat, norm_div, Complex.norm_natCast]

theorem norm_specHat_zero (f : ZMod M → ℝ) (hf : ∀ n, 0 ≤ f n) :
    ‖specHat f 0‖ = (∑ n, f n) / (M : ℝ) := by
  rw [specHat_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact div_nonneg (sum_nonneg fun n _ => hf n) (Nat.cast_nonneg _)

theorem norm_specHat_le (f : ZMod M → ℝ) (r : ZMod M) :
    ‖specHat f r‖ ≤ (∑ n, |f n|) / (M : ℝ) := by
  rw [norm_specHat]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (Nat.cast_nonneg _)
  refine sum_le_sum fun n _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    show ‖ZMod.stdAddChar (n*r)‖ = 1 from Circle.norm_coe _, mul_one]

end BilateralAnchor

open Finset
namespace BilateralAnchor

noncomputable def specConstant : ℝ := 1 + Real.exp (20 + blockSieveError 1)

variable {M Q : ℕ} [NeZero M] [NeZero Q]

noncomputable def specLift (M : ℕ) (f : (Unit → ZMod Q) → ℝ) (n : ZMod M) : ℝ :=
  f (fun _ => (n.val : ZMod Q))

theorem specLift_zero {f : (Unit → ZMod Q) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hm : sieveMean f ≤ Real.exp (20 + blockSieveError 1))
    {c : ℝ} (hc : sieveCost Unit Q f c) (hM : 2*c ≤ M) :
    ‖specHat (specLift M f) 0‖ ≤ specConstant := by
  rw [norm_specHat_zero (specLift M f) (fun n => hf _),div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos M))]
  have ht := (abs_le.mp (spec_mean_zmod M hc)).2
  have hh := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg M : (0:ℝ) ≤ _)
  unfold specLift specConstant
  linarith only [ht,hh,hM]

omit [NeZero Q] in
theorem specLift_eq (f : (Unit → ZMod Q) → ℝ) (r : ZMod M) :
    specHat (specLift M f) r = specSum f r / (M:ℂ) := by
  have h := spec_sum_val M (fun n => (f (fun _ => (n:ZMod Q)):ℂ) *
    ZMod.stdAddChar ((n:ZMod M)*r))
  simp only [ZMod.natCast_zmod_val] at h
  exact congrArg (fun z => z / (M:ℂ)) h

theorem specLift_off {D : ℕ} (hD : 4*D^2 ≤ M)
    (r : ZMod M) (hr : r ≠ 0)
    (hg : specGap M D r.val 1 → ∀ d : ℕ, 1 ≤ d → d ≤ D → d ∣ Q → specGap M D r.val d)
    {f : (Unit → ZMod Q) → ℝ} {c : ℝ} (hf : sieveCost Unit Q f c) :
    ‖specHat (specLift M f) r‖ * D ≤ 20 * c := by
  rw [specLift_eq,norm_div,Complex.norm_natCast, div_mul_eq_mul_div,
    div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos M))]
  exact spec_cost hD r hr hg hf

def specAvoids (B : Finset (ZMod M)) (D : ℕ) (S : Finset ℕ) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, specGap M D (x-y).val 1 →
    ∀ d : ℕ, 1 ≤ d → d ≤ D → (∀ p ∈ S, ¬p ∣ d) → specGap M D (x-y).val d

theorem spec_off_bound {D : ℕ} (hD : 4*D^2 ≤ M)
    (B : Finset (ZMod M)) (S : Finset ℕ) (hg : specAvoids B D S)
    (hs : ∀ p ∈ S, ¬p ∣ Q)
    {f : (Unit → ZMod Q) → ℝ} {c : ℝ} (hf : sieveCost Unit Q f c)
    (hL : 20 * c * B.card ≤ (D:ℝ)) (h₁ : 1 ≤ D)
    (x : ZMod M) (hx : x ∈ B) (y : ZMod M) (hy : y ∈ B) (hne : x ≠ y) :
    ‖specHat (specLift M f) (x-y)‖ ≤ 1 / (B.card:ℝ) := by
  have hb : 0 < B.card := card_pos.mpr ⟨x,hx⟩
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < D)
  rw [mul_right_comm, one_mul]
  refine (mul_le_mul_of_nonneg_right (specLift_off hD _ (sub_ne_zero.mpr hne) ?_ hf)
    (Nat.cast_nonneg _)).trans hL
  intro h d hd hd' hq
  exact hg x hx y hy h d hd hd' (fun p hp hpd => hs p hp (hpd.trans hq))

end BilateralAnchor

open Filter
namespace BilateralAnchor

noncomputable def specD (M : ℕ) := ⌊(M : ℝ)^(1/4 : ℝ)⌋₊

theorem spec_scale : ∀ᶠ M : ℕ in atTop,
    6 ≤ atomRadius M ∧ 1 ≤ specD M ∧ 4 * (specD M)^2 ≤ M ∧
    20 * (60 * Real.log (atomRadius M) * (atomRadius M)^16) * atomRadius M ≤
      (specD M : ℝ) ∧
    2 * (60 * Real.log (atomRadius M) * (atomRadius M)^16) ≤ (M : ℝ) ∧
    Real.log M = 10000 * Real.log (atomRadius M) := by
  have ht : Tendsto atomRadius atTop atTop :=
    (tendsto_rpow_atTop (show (0 : ℝ) < 1/10000 by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, ht.eventually_ge_atTop 2400] with M hM hR
  let R := atomRadius M
  let X := (M : ℝ) ^ (1/4 : ℝ)
  change 2400 ≤ R at hR
  have hR₁ : 1 ≤ R := by linarith
  have hR₀ := zero_lt_one.trans_le hR₁
  have hM₁ : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM₀ := zero_lt_one.trans_le hM₁
  have hRX : R^19 ≤ X := by
    unfold R atomRadius X
    rw [← Real.rpow_mul_natCast hM₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hM₁ (by norm_num)
  have hX : 2 ≤ X := le_trans (by linarith : 2 ≤ R)
    ((le_self_pow₀ hR₁ (by norm_num : 19 ≠ 0)).trans hRX)
  have hX₀ : 0 ≤ X := by linarith
  have hD : X/2 ≤ (specD M : ℝ) := by
    change X/2 ≤ (⌊X⌋₊ : ℝ)
    linarith [Nat.lt_floor_add_one X]
  have hDX : (specD M : ℝ) ≤ X := Nat.floor_le hX₀
  have hlog := Real.log_nonneg hR₁
  have hcost : 20 * (60 * Real.log R * R^16) * R ≤ (specD M : ℝ) := by
    have hl : Real.log R ≤ R := by linarith [Real.log_le_sub_one_of_pos hR₀]
    calc
      _ ≤ 20 * (60 * R * R^16) * R := by gcongr
      _ = 2400 * R^18 / 2 := by ring
      _ ≤ R * R^18 / 2 := by gcongr
      _ = R^19 / 2 := by ring
      _ ≤ X/2 := by gcongr
      _ ≤ _ := hD
  refine ⟨by change 6 ≤ R; linarith, ?_, ?_, hcost, ?_, ?_⟩
  · exact_mod_cast (show (1 : ℝ) ≤ specD M by linarith)
  · have hs : 4 * (specD M : ℝ)^2 ≤ (M : ℝ) := by
      calc
        _ ≤ X^2 * X^2 := by
          have : 4 ≤ X^2 := by nlinarith
          gcongr
        _ = X^4 := by ring
        _ = _ := by unfold X; rw [← Real.rpow_mul_natCast hM₀.le]; norm_num
    exact_mod_cast hs
  · calc
      _ ≤ 20 * (60 * Real.log R * R^16) * R := by
        have ha : 0 ≤ 60 * Real.log R * R^16 := by positivity
        change 2 * (60 * Real.log R * R^16) ≤ _
        nlinarith [mul_le_mul_of_nonneg_left hR₁ ha]
      _ ≤ _ := hcost.trans (hDX.trans (by
        unfold X
        exact Real.rpow_le_self_of_one_le hM₁ (by norm_num)))
  · rw [atomRadius, Real.log_rpow hM₀]
    ring

noncomputable def specZ (L : ℕ) : ℝ := 50 + (L : ℝ)^2

theorem specZ_ge (L : ℕ) : 50 ≤ specZ L :=
  le_add_of_nonneg_right (sq_nonneg _)

theorem specZ_sq (L : ℕ) : (L : ℝ)^2 ≤ specZ L :=
  le_add_of_nonneg_left (by norm_num)

theorem specZ_log_pos (L : ℕ) : 0 < Real.log (specZ L) :=
  Real.log_pos (lt_of_lt_of_le (by norm_num) (specZ_ge L))

theorem specZ_log_le {L : ℕ} (hL : 0 < L) :
    Real.log (specZ L) ≤ 100 * (L : ℝ)^(1/8 : ℝ) := by
  have h₁ : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L from hL)
  have h₀ := zero_lt_one.trans_le h₁
  have hpow := Real.one_le_rpow h₁ (show (0 : ℝ) ≤ 1/8 by norm_num)
  have hlog := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hpow)
  rw [Real.log_rpow h₀] at hlog
  calc
    _ ≤ Real.log (51 * (L : ℝ)^2) := by
      apply Real.log_le_log (by linarith [specZ_ge L])
      unfold specZ
      nlinarith
    _ = Real.log 51 + 2 * Real.log L := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      norm_num
    _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 51)]

end BilateralAnchor

open Finset Filter
namespace BilateralAnchor

def specSupported {M : ℕ} (b : ℤ) (f : ZMod M → ℝ) : Prop :=
  ∀ x, 0 ≤ f x ∧ f x ≤ 32 * Real.log M ∧
    (f x ≠ 0 → (b+(x.val:ℤ)).natAbs.Prime ∧ atomRadius M < ((b+(x.val:ℤ)).natAbs:ℝ))

noncomputable def specLoss (L : ℕ) := 320000 * (60 * Real.log (specZ L) * Real.exp 2)

theorem specLoss_nonneg (L : ℕ) : 0 ≤ specLoss L := by
  have := specZ_log_pos L
  unfold specLoss
  positivity

theorem specConstant_ge : 1 ≤ specConstant := le_add_of_nonneg_right (Real.exp_pos _).le

theorem specHat_one {M : ℕ} [NeZero M] (r : ZMod M) (hr : r ≠ 0) :
    specHat (fun _ => 1) r = 0 := by
  have he : ∑ x, ZMod.stdAddChar (r*x) = 0 :=
    AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar M hr)
  simp only [specHat,Complex.ofReal_one,one_mul,mul_comm _ r,he,zero_div]

def specCovered {M : ℕ} [NeZero M] (B : Finset (ZMod M)) (f u : ZMod M → ℝ) : Prop :=
  (∀ x, 0 ≤ u x) ∧ (∀ x, f x ≤ specLoss B.card * u x) ∧ ‖specHat u 0‖ ≤ specConstant ∧
    ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ‖specHat u (x-y)‖ ≤ 1 / (B.card:ℝ)

/- The majorant is constructed after the frequencies are given.
One omitted prime per pair suffices for all short quotient periods. -/
set_option maxHeartbeats 1000000 in
theorem spec_construct : ∀ᶠ M : ℕ in atTop, ∀ [NeZero M] (b : ℤ) (f : ZMod M → ℝ),
    specSupported b f → ∀ B : Finset (ZMod M), ∃ u, specCovered B f u := by
  filter_upwards [spec_scale] with M hm
  intro hM b f hf B
  obtain ⟨hR,hD,hD',hc,hc',hlog⟩ := hm
  have hR' : 1 ≤ atomRadius M := by linarith
  have hz := specZ_ge B.card
  have hu (x) : f x ≤ 320000 * Real.log (atomRadius M) :=
    (hf x).2.1.trans (by rw [hlog]; apply le_of_eq; ring)
  by_cases h : (B.card:ℝ) ≤ atomRadius M
  · obtain ⟨S,hs,hs',hg⟩ := spec_avoid_primes M (specD M) hD hD' B
    have hS : (S.card:ℝ) ≤ specZ B.card :=
      le_trans (by exact_mod_cast hs : (S.card:ℝ) ≤ (B.card:ℝ)^2) (specZ_sq _)
    let R := atomRadius M
    let z := specZ B.card
    obtain ⟨n,hn⟩ := atomBlock_exists R z hR' (by unfold z; linarith)
    let T := specPrimes (atomPrimes R \ S) R z n
    let Q := ∏ p ∈ T, p
    obtain ⟨hQ,hp,hq⟩ := spec_omit_modulus R z n S
    let : NeZero Q := ⟨hQ⟩
    let U := specMajor Q (atomPrimes R \ S) R z n b
    have hn' := specMajor_nonneg hp b
    have hcost : sieveCost Unit Q U (60 * Real.log R * R^16) :=
      (specMajor_cost hp hR' b).mono (mul_le_mul_of_nonneg_right
        (atomNorm_subset R hR _ (spec_omit_sub R z n S)) (by positivity))
    refine ⟨specLift M U,fun x => hn' _,?_,?_,?_⟩
    · exact fun x => specMajor_cover R z n hR hz hn S hS hp b x.val (f x)
        (hf x).1 (hu x) (hf x).2.2
    · exact specLift_zero hn' (specMajor_mean hp hR' hz b) hcost hc'
    · have h₀ : 20 * (60 * Real.log R * R^16) * B.card ≤ (specD M : ℝ) :=
        (mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num) hcost.nonneg)).trans hc
      exact spec_off_bound hD' B S hg (fun p h' => hq p h' (hs' p h')) hcost h₀ hD
  · refine ⟨fun _ => 1,fun _ => zero_le_one,?_,?_,?_⟩
    · intro x
      rw [mul_one]
      refine (hu x).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 320000))
      have hh : atomRadius M ≤ specZ B.card := by
        have h' : (B.card:ℝ) ≤ (B.card:ℝ)^2 := by
          exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) B.card
        exact (le_of_not_ge h).trans (h'.trans (specZ_sq _))
      have hl := specZ_log_pos B.card
      refine (Real.log_le_log (zero_lt_one.trans_le hR') hh).trans ?_
      exact le_trans (le_mul_of_one_le_left hl.le (by norm_num : (1:ℝ) ≤ 60))
        (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by norm_num)))
    · rw [norm_specHat_zero _ (fun _ => zero_le_one)]
      simpa [ZMod.card,NeZero.ne M] using (show (M:ℝ)/(M:ℝ) ≤ specConstant by
        rw [div_self (Nat.cast_ne_zero.mpr (NeZero.ne M))]; exact specConstant_ge)
    · intro x _ y _ hxy
      rw [specHat_one _ (sub_ne_zero.mpr hxy),norm_zero]
      positivity

end BilateralAnchor
