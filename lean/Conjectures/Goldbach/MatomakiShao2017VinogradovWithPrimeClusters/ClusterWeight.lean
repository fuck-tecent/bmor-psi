import Mathlib
import Conjectures.Goldbach.PrimeLocalCompatibleColors
import Conjectures.Goldbach.R32TaoZieglerPartialSumsets.MaynardQuadS2
import Conjectures.Goldbach.Maynard2015ExponentialClusterGapBound.SharpWeight1D
import Conjectures.Goldbach.Maynard2015ExponentialClusterGapBound.SimplexConcentration
import Conjectures.Goldbach.Maynard2015ExponentialClusterGapBound.SharpQuadS1
import Conjectures.Goldbach.Maynard2015ExponentialClusterGapBound.SharpQuadS2

/-!
Maynard-Tao sieve weight definitions, W-shifted coprimality properties, parameter selection
with `R = floor(M ^ (1 / 1000))`, crude `L^1` divisor coefficient bounds, multiplicative
totient tails, cluster tail-prime counting, and marginal `yMarg_int` / `zMarg` bounds for
`MatomakiShao2017VinogradovWithPrimeClusters`.
-/

namespace MatomakiShao2017

open Finset BigOperators TZPS MaynardExpCluster

noncomputable section

/-- Full squared Maynard-Tao sieve weight evaluated on `W * (x + i) + b`. -/
def wFull (K R W b : ℕ) (lam : (Fin K → ℕ) → ℝ) (x : ℕ) : ℝ :=
  (∑ d ∈ TupleBox K R W,
    if ∀ i : Fin K, d i ∣ W * (x + i.val) + b then lam d else 0) ^ 2

/-- Slot-`j`-excluded squared Maynard-Tao sieve weight on `W * (x + i) + b` (`d j = 1`). -/
def wExcl (K R W b : ℕ) (lam : (Fin K → ℕ) → ℝ) (j : Fin K) (x : ℕ) : ℝ :=
  (∑ d ∈ (TupleBox K R W).filter (fun d => d j = 1),
    if ∀ i : Fin K, d i ∣ W * (x + i.val) + b then lam d else 0) ^ 2

/-- Integer-argument version of `wExcl` for Fejer-kernel restriction over `Ioo (-L) L`. -/
def wExclZ (K R W b : ℕ) (lam : (Fin K → ℕ) → ℝ) (j : Fin K) (x : ℤ) : ℝ :=
  (∑ d ∈ (TupleBox K R W).filter (fun d => d j = 1),
    if ∀ i : Fin K, (d i : ℤ) ∣ (W : ℤ) * (x + (i.val : ℤ)) + (b : ℤ) then lam d else 0) ^ 2

lemma wFull_nonneg (K R W b : ℕ) (lam : (Fin K → ℕ) → ℝ) (x : ℕ) :
    0 ≤ wFull K R W b lam x := sq_nonneg _

lemma wExcl_nonneg (K R W b : ℕ) (lam : (Fin K → ℕ) → ℝ) (j : Fin K) (x : ℕ) :
    0 ≤ wExcl K R W b lam j x := sq_nonneg _

lemma wExclZ_nonneg (K R W b : ℕ) (lam : (Fin K → ℕ) → ℝ) (j : Fin K) (x : ℤ) :
    0 ≤ wExclZ K R W b lam j x := sq_nonneg _

lemma wExclZ_natCast (K R W b : ℕ) (lam : (Fin K → ℕ) → ℝ) (j : Fin K) (x : ℕ) :
    wExclZ K R W b lam j (x : ℤ) = wExcl K R W b lam j x := by
  unfold wExclZ wExcl
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  have hiff : (∀ i : Fin K, (d i : ℤ) ∣ (W : ℤ) * ((x : ℤ) + (i.val : ℤ)) + (b : ℤ)) ↔
      (∀ i : Fin K, d i ∣ W * (x + i.val) + b) := by
    refine forall_congr' fun i => ?_
    exact_mod_cast Iff.rfl
  by_cases h : ∀ i : Fin K, d i ∣ W * (x + i.val) + b
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

/-- When `W * (x + j) + b` is a prime larger than `R`, `wExcl` equals `wFull`. -/
lemma wExcl_eq_wFull_of_prime {K R W b : ℕ} {lam : (Fin K → ℕ) → ℝ} {j : Fin K} {x : ℕ}
    (hp : (W * (x + j.val) + b).Prime) (hgt : R < W * (x + j.val) + b) :
    wExcl K R W b lam j x = wFull K R W b lam x := by
  unfold wExcl wFull
  congr 1
  refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnd => ?_
  have hne1 : d j ≠ 1 := fun h1 => hnd (Finset.mem_filter.mpr ⟨hd, h1⟩)
  have hleR : d j ≤ R := (mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp hd).1 j).2.1
  have hnot_j : ¬ (d j ∣ W * (x + j.val) + b) := fun hdvd => by
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | h2
    · exact hne1 h1
    · omega
  rw [if_neg fun hall => hnot_j (hall j)]

/-- For `K ≤ D` and `W = TZPS.primorial D`, divisors coprime to `W` of distinct shifted values
`W * (x + i) + b` and `W * (x + j) + b` (for any integer `x`) are automatically coprime. -/
lemma coprime_of_dvd_W_shiftZ {K D b a c : ℕ} {x : ℤ} {i j : Fin K}
    (hKD : K ≤ D) (hne : i ≠ j)
    (ha : (a : ℤ) ∣ (TZPS.primorial D : ℤ) * (x + (i.val : ℤ)) + (b : ℤ))
    (hc : (c : ℤ) ∣ (TZPS.primorial D : ℤ) * (x + (j.val : ℤ)) + (b : ℤ))
    (hca : Nat.Coprime a (TZPS.primorial D)) :
    Nat.Coprime a c := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne1
  set p := (Nat.gcd a c).minFac
  have hp : p.Prime := Nat.minFac_prime hne1
  have hpg : p ∣ Nat.gcd a c := Nat.minFac_dvd _
  have hpa : p ∣ a := hpg.trans (Nat.gcd_dvd_left a c)
  have hpc : p ∣ c := hpg.trans (Nat.gcd_dvd_right a c)
  have hp_gt : D < p := by
    by_contra hle
    have hpW : p ∣ TZPS.primorial D := (prime_dvd_primorial_iff hp).mpr (by omega)
    exact hp.not_dvd_one (hca.gcd_eq_one ▸ Nat.dvd_gcd hpa hpW)
  have hpi : (p : ℤ) ∣ (TZPS.primorial D : ℤ) * (x + (i.val : ℤ)) + (b : ℤ) :=
    (Int.ofNat_dvd.mpr hpa).trans ha
  have hpj : (p : ℤ) ∣ (TZPS.primorial D : ℤ) * (x + (j.val : ℤ)) + (b : ℤ) :=
    (Int.ofNat_dvd.mpr hpc).trans hc
  have hsub : (p : ℤ) ∣ (TZPS.primorial D : ℤ) * ((i.val : ℤ) - (j.val : ℤ)) := by
    have heq : (TZPS.primorial D : ℤ) * ((i.val : ℤ) - (j.val : ℤ)) =
        ((TZPS.primorial D : ℤ) * (x + (i.val : ℤ)) + (b : ℤ)) -
        ((TZPS.primorial D : ℤ) * (x + (j.val : ℤ)) + (b : ℤ)) := by ring
    rw [heq]
    exact dvd_sub hpi hpj
  have hpW_nd : ¬ p ∣ TZPS.primorial D := fun hd =>
    hp.not_dvd_one (hca.gcd_eq_one ▸ Nat.dvd_gcd hpa hd)
  rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_or_dvd hsub with h1 | h2
  · exact hpW_nd (Int.ofNat_dvd.mp h1)
  · have hnat : p ∣ ((i.val : ℤ) - (j.val : ℤ)).natAbs := Int.ofNat_dvd_left.mp h2
    have hpos : 0 < ((i.val : ℤ) - (j.val : ℤ)).natAbs := by
      have : i.val ≠ j.val := fun h => hne (Fin.ext h)
      omega
    have hle := Nat.le_of_dvd hpos hnat
    have hi := i.isLt
    have hj := j.isLt
    omega

lemma coprime_of_dvd_W_shift {K D b a c x : ℕ} {i j : Fin K}
    (hKD : K ≤ D) (hne : i ≠ j)
    (ha : a ∣ TZPS.primorial D * (x + i.val) + b)
    (hc : c ∣ TZPS.primorial D * (x + j.val) + b)
    (hca : Nat.Coprime a (TZPS.primorial D)) :
    Nat.Coprime a c :=
  coprime_of_dvd_W_shiftZ hKD hne (x := (x : ℤ)) (by exact_mod_cast ha) (by exact_mod_cast hc) hca

/-- If `b` is coprime to `W = TZPS.primorial D`, `L j = 1`, `L i` are coprime to `W`, and
`L i ∣ W * (x + i) + b` for all `i`, then `W * (x + j) + b` is coprime to `W * ∏ i, L i`. -/
lemma coprime_shift_of_W_crt {K D b x : ℕ} {L : Fin K → ℕ} {j : Fin K}
    (hKD : K ≤ D) (hb : Nat.Coprime b (TZPS.primorial D))
    (hLj : L j = 1) (hLW : ∀ i, Nat.Coprime (L i) (TZPS.primorial D))
    (hdvd : ∀ i : Fin K, L i ∣ TZPS.primorial D * (x + i.val) + b) :
    Nat.Coprime (TZPS.primorial D * (x + j.val) + b) (TZPS.primorial D * ∏ i : Fin K, L i) := by
  refine Nat.Coprime.mul_right ?_ (Nat.Coprime.prod_right fun i _ => ?_)
  · simpa [Nat.coprime_mul_left_add_left] using hb
  · by_cases hij : i = j
    · subst hij; rw [hLj]; exact Nat.coprime_one_right _
    · exact (coprime_of_dvd_W_shift hKD hij (hdvd i) (dvd_refl _) (hLW i)).symm

/-- Primorial is squarefree and divisible by `2` whenever `2 ≤ D`. -/
lemma primorial_props {D : ℕ} (hD : 2 ≤ D) :
    2 ≤ TZPS.primorial D ∧ Squarefree (TZPS.primorial D) ∧ 2 ∣ TZPS.primorial D := by
  have h2dvd : 2 ∣ TZPS.primorial D := (prime_dvd_primorial_iff Nat.prime_two).mpr hD
  have hpos : 0 < TZPS.primorial D := primorial_pos D
  have h2le : 2 ≤ TZPS.primorial D := Nat.le_of_dvd hpos h2dvd
  have hsq : Squarefree (TZPS.primorial D) := by
    have hgen : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → Squarefree (∏ p ∈ s, p) := fun s => by
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert p s hps ih =>
        intro hs
        have hpp := hs p (Finset.mem_insert_self p s)
        have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
        rw [Finset.prod_insert hps]
        exact (Nat.squarefree_mul (Nat.Coprime.prod_right fun q hq =>
          (Nat.coprime_primes hpp (hs' q hq)).mpr (fun heq => hps (heq ▸ hq)))).mpr
          ⟨hpp.squarefree, ih hs'⟩
    exact hgen ((Finset.Icc 2 D).filter Nat.Prime) fun p hp => (Finset.mem_filter.mp hp).2
  exact ⟨h2le, hsq, h2dvd⟩

/-- Every prime factor of an integer coprime to `TZPS.primorial D` exceeds `D`. -/
lemma gt_D_of_mem_primeFactors_coprime {D q p : ℕ}
    (hcop : Nat.Coprime q (TZPS.primorial D)) (hp : p ∈ q.primeFactors) : D < p := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpq : p ∣ q := Nat.dvd_of_mem_primeFactors hp
  by_contra hle
  have hpW : p ∣ TZPS.primorial D := (prime_dvd_primorial_iff hpp).mpr (by omega)
  exact hpp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpq hpW)

/-- Number of ordered `K`-factorizations of a squarefree `n` is `≤ K ^ ω(n)`. -/
lemma card_factorizations_le {K n : ℕ} (hsq : Squarefree n) :
    ((Fintype.piFinset (fun _ : Fin K => n.divisors)).filter
      (fun r : Fin K → ℕ => ∏ i : Fin K, r i = n)).card ≤ K ^ n.primeFactors.card := by
  by_cases hK : K = 0
  · subst hK
    by_cases hn1 : n = 1
    · subst hn1; simp
    · simp [Ne.symm hn1]
  · let i0 : Fin K := ⟨0, Nat.pos_of_ne_zero hK⟩
    let S := (Fintype.piFinset (fun _ : Fin K => n.divisors)).filter
      (fun r : Fin K → ℕ => ∏ i : Fin K, r i = n)
    let enc : (Fin K → ℕ) → (n.primeFactors → Fin K) := fun r p =>
      if h : ∃ i : Fin K, (p : ℕ) ∣ r i then Classical.choose h else i0
    have henc_spec : ∀ r ∈ S, ∀ p : n.primeFactors, (p : ℕ) ∣ r (enc r p) := by
      intro r hr p
      have hprod : ∏ i : Fin K, r i = n := (Finset.mem_filter.mp hr).2
      have hpp : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.2
      have hpd : (p : ℕ) ∣ ∏ i : Fin K, r i := by rw [hprod]; exact Nat.dvd_of_mem_primeFactors p.2
      have hex : ∃ i : Fin K, (p : ℕ) ∣ r i := by
        obtain ⟨i, _, hi⟩ := hpp.prime.exists_mem_finset_dvd hpd
        exact ⟨i, hi⟩
      dsimp [enc]
      rw [dif_pos hex]
      exact Classical.choose_spec hex
    have henc_uniq : ∀ r ∈ S, ∀ (p : n.primeFactors) (i : Fin K), (p : ℕ) ∣ r i → i = enc r p := by
      intro r hr p i hpi
      by_contra hne
      have hp2 := henc_spec r hr p
      have hpp : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.2
      have hprod : ∏ k : Fin K, r k = n := (Finset.mem_filter.mp hr).2
      have hpair_dvd : r i * r (enc r p) ∣ ∏ k : Fin K, r k := by
        have hsub : ({i, enc r p} : Finset (Fin K)) ⊆ Finset.univ := Finset.subset_univ _
        have h := Finset.prod_dvd_prod_of_subset _ _ r hsub
        rwa [Finset.prod_pair hne] at h
      have hsq_dvd : (p : ℕ) * (p : ℕ) ∣ n := (mul_dvd_mul hpi hp2).trans (hprod ▸ hpair_dvd)
      exact hpp.not_isUnit (hsq (p : ℕ) hsq_dvd)
    have henc_inj : ∀ r₁ ∈ S, ∀ r₂ ∈ S, enc r₁ = enc r₂ → r₁ = r₂ := by
      intro r₁ h1 r₂ h2 heq
      funext i
      have hd1 : r₁ i ∣ n := (Nat.mem_divisors.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp h1).1 i)).1
      have hd2 : r₂ i ∣ n := (Nat.mem_divisors.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp h2).1 i)).1
      have hsq1 : Squarefree (r₁ i) := hsq.squarefree_of_dvd hd1
      have hsq2 : Squarefree (r₂ i) := hsq.squarefree_of_dvd hd2
      rw [PrimeLocalCompatibleColors.squarefree_eq_prod_primeFactors hsq1,
        PrimeLocalCompatibleColors.squarefree_eq_prod_primeFactors hsq2]
      congr 1
      ext p
      simp only [Nat.mem_primeFactors, ne_eq, hsq1.ne_zero, hsq2.ne_zero, not_false_eq_true, and_true]
      constructor
      · rintro ⟨hpp, hp1⟩
        let p' : n.primeFactors := ⟨p, Nat.mem_primeFactors.mpr ⟨hpp, hp1.trans hd1, hsq.ne_zero⟩⟩
        have hi := henc_uniq r₁ h1 p' i hp1
        have he2 := congrFun heq p'
        exact ⟨hpp, (hi.trans he2) ▸ henc_spec r₂ h2 p'⟩
      · rintro ⟨hpp, hp2⟩
        let p' : n.primeFactors := ⟨p, Nat.mem_primeFactors.mpr ⟨hpp, hp2.trans hd2, hsq.ne_zero⟩⟩
        have hi := henc_uniq r₂ h2 p' i hp2
        have he2 := congrFun heq p'
        exact ⟨hpp, (hi.trans he2.symm) ▸ henc_spec r₁ h1 p'⟩
    calc
      S.card = (S.image enc).card := (Finset.card_image_of_injOn henc_inj).symm
      _ ≤ Fintype.card (n.primeFactors → Fin K) := Finset.card_le_univ _
      _ = K ^ n.primeFactors.card := by simp

/-- Crude polynomial bound `|TupleBox K R (TZPS.primorial D)| ≤ R ^ 2` whenever `1 ≤ R` and `K ≤ D`. -/
lemma card_TupleBox_le_sq {K R D : ℕ} (hR : 1 ≤ R) (hKD : K ≤ D) :
    ((TupleBox K R (TZPS.primorial D)).card : ℝ) ≤ (R : ℝ) ^ 2 := by
  set W := TZPS.primorial D
  have hmaps : ∀ r ∈ TupleBox K R W, ∏ i : Fin K, r i ∈ PrimeLocalCompatibleColors.SF W R := by
    intro r hr
    have hrf := Finset.mem_filter.mp hr
    have hr' := mem_SqfTupleBox_iff.mp hrf.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (Finset.prod_pos fun i _ => (hr' i).1), hrf.2.2⟩,
      hrf.2.1, Nat.Coprime.prod_left fun i _ => (hr' i).2.2.2⟩
  have hcard : (TupleBox K R W).card ≤ R * R := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc
      ∑ n ∈ PrimeLocalCompatibleColors.SF W R,
          ((TupleBox K R W).filter (fun r => ∏ i : Fin K, r i = n)).card
          ≤ ∑ _n ∈ PrimeLocalCompatibleColors.SF W R, R := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
            have hnR := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
            have hnsq := (Finset.mem_filter.mp hn).2.1
            have hncop := (Finset.mem_filter.mp hn).2.2
            have hsub : (TupleBox K R W).filter (fun r => ∏ i : Fin K, r i = n) ⊆
                (Fintype.piFinset (fun _ : Fin K => n.divisors)).filter
                  (fun r : Fin K → ℕ => ∏ i : Fin K, r i = n) := by
              intro r hr
              have hprod := (Finset.mem_filter.mp hr).2
              exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
                Nat.mem_divisors.mpr ⟨hprod ▸ Finset.dvd_prod_of_mem r (Finset.mem_univ i), by omega⟩, hprod⟩
            have hKn : K ^ n.primeFactors.card ≤ n := by
              conv_rhs => rw [PrimeLocalCompatibleColors.squarefree_eq_prod_primeFactors hnsq]
              rw [← Finset.prod_const]
              exact Finset.prod_le_prod' fun p hp => (gt_D_of_mem_primeFactors_coprime hncop hp).le.trans' hKD
            exact (Finset.card_le_card hsub).trans ((card_factorizations_le hnsq).trans (hKn.trans hnR))
      _ ≤ ∑ _n ∈ Finset.Icc 1 R, R := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = R * R := by simp
  have _ := hR
  exact_mod_cast (by simpa [sq] using hcard : (TupleBox K R W).card ≤ R ^ 2)

/-- Crude `L^1` coefficient bound `∑ d ∈ TupleBox, |lambdaOfY d| ≤ R ^ 5`. -/
lemma sum_abs_lambdaOfY_le_pow5 {K R D : ℕ} (hR : 1 ≤ R) (hKD : K ≤ D)
    {y : (Fin K → ℕ) → ℝ} (hy_supp : ∀ r, r ∉ TupleBox K R (TZPS.primorial D) → y r = 0)
    (hy_bd : ∀ r, |y r| ≤ 1) :
    ∑ d ∈ TupleBox K R (TZPS.primorial D), |lambdaOfY K R (TZPS.primorial D) y d| ≤ (R : ℝ) ^ 5 := by
  set W := TZPS.primorial D
  have hcard := card_TupleBox_le_sq (K := K) hR hKD
  have hpt : ∀ d ∈ TupleBox K R W, |lambdaOfY K R W y d| ≤ (R : ℝ) ^ 3 := by
    intro d hd
    have hdf := Finset.mem_filter.mp hd
    have hd' := mem_SqfTupleBox_iff.mp hdf.1
    unfold lambdaOfY
    rw [if_pos hdf.1, abs_mul, Finset.abs_prod]
    have hpref : (∏ i : Fin K, |(ArithmeticFunction.moebius (d i) : ℝ) * (d i : ℝ)|) ≤ (R : ℝ) := by
      have heq : (∏ i : Fin K, |(ArithmeticFunction.moebius (d i) : ℝ) * (d i : ℝ)|) =
          ((∏ i : Fin K, d i : ℕ) : ℝ) := by
        rw [Nat.cast_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
        have hsq := moebius_sq_of_squarefree (hd' i).2.2.1
        have h1 : |(ArithmeticFunction.moebius (d i) : ℝ)| = 1 := by
          nlinarith only [sq_abs (ArithmeticFunction.moebius (d i) : ℝ), hsq,
            abs_nonneg (ArithmeticFunction.moebius (d i) : ℝ)]
        rw [h1, one_mul]
      rw [heq]; exact_mod_cast hdf.2.2
    have hfilt : ∑ r ∈ (SqfTupleBox K R W).filter (fun r => ∀ i : Fin K, d i ∣ r i),
          y r / (∏ i : Fin K, ((r i).totient : ℝ)) =
        ∑ r ∈ (TupleBox K R W).filter (fun r => ∀ i : Fin K, d i ∣ r i),
          y r / (∏ i : Fin K, ((r i).totient : ℝ)) := by
      symm
      refine Finset.sum_subset (fun r hr => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1, (Finset.mem_filter.mp hr).2⟩) fun r hr hnr => ?_
      rw [hy_supp r fun htb => hnr (Finset.mem_filter.mpr ⟨htb, (Finset.mem_filter.mp hr).2⟩), zero_div]
    rw [hfilt]
    have hsum : |∑ r ∈ (TupleBox K R W).filter (fun r => ∀ i : Fin K, d i ∣ r i),
          y r / (∏ i : Fin K, ((r i).totient : ℝ))| ≤ (R : ℝ) ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ r ∈ (TupleBox K R W).filter (fun r => ∀ i : Fin K, d i ∣ r i),
            |y r / (∏ i : Fin K, ((r i).totient : ℝ))|
            ≤ ∑ _r ∈ TupleBox K R W, (1 : ℝ) := by
              refine (Finset.sum_le_sum fun r hr => ?_).trans
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => zero_le_one)
              have hr' := mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
              have hden1 : (1 : ℝ) ≤ ∏ i : Fin K, ((r i).totient : ℝ) := by
                have hnat : 1 ≤ ∏ i : Fin K, (r i).totient := Finset.prod_pos fun i _ => Nat.totient_pos.mpr (hr' i).1
                rw [← Nat.cast_prod]; exact_mod_cast hnat
              have hden0 : (0 : ℝ) < ∏ i : Fin K, ((r i).totient : ℝ) := by linarith only [hden1]
              rw [abs_div, abs_of_pos hden0, div_le_one hden0]
              exact (hy_bd r).trans hden1
        _ = ((TupleBox K R W).card : ℝ) := by simp
        _ ≤ (R : ℝ) ^ 2 := hcard
    calc
      _ ≤ (R : ℝ) * (R : ℝ) ^ 2 := mul_le_mul hpref hsum (abs_nonneg _) (Nat.cast_nonneg _)
      _ = (R : ℝ) ^ 3 := by ring
  calc
    ∑ d ∈ TupleBox K R W, |lambdaOfY K R W y d|
        ≤ ∑ _d ∈ TupleBox K R W, (R : ℝ) ^ 3 := Finset.sum_le_sum hpt
    _ = ((TupleBox K R W).card : ℝ) * (R : ℝ) ^ 3 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (R : ℝ) ^ 2 * (R : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (R : ℝ) ^ 5 := by ring

lemma wFull_le_pow10 {K R D b x : ℕ} {lam : (Fin K → ℕ) → ℝ}
    (hsum : ∑ d ∈ TupleBox K R (TZPS.primorial D), |lam d| ≤ (R : ℝ) ^ 5) :
    wFull K R (TZPS.primorial D) b lam x ≤ (R : ℝ) ^ 10 := by
  unfold wFull
  have h1 : |∑ d ∈ TupleBox K R (TZPS.primorial D),
      if ∀ i : Fin K, d i ∣ TZPS.primorial D * (x + i.val) + b then lam d else 0| ≤ (R : ℝ) ^ 5 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun d _ => ?_).trans hsum)
    split_ifs <;> simp [abs_nonneg]
  calc
    _ = |∑ d ∈ TupleBox K R (TZPS.primorial D),
          if ∀ i : Fin K, d i ∣ TZPS.primorial D * (x + i.val) + b then lam d else 0| ^ 2 := (sq_abs _).symm
    _ ≤ ((R : ℝ) ^ 5) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = (R : ℝ) ^ 10 := by ring

lemma wExcl_le_pow10 {K R D b x : ℕ} {lam : (Fin K → ℕ) → ℝ} {j : Fin K}
    (hsum : ∑ d ∈ TupleBox K R (TZPS.primorial D), |lam d| ≤ (R : ℝ) ^ 5) :
    wExcl K R (TZPS.primorial D) b lam j x ≤ (R : ℝ) ^ 10 := by
  unfold wExcl
  have h1 : |∑ d ∈ (TupleBox K R (TZPS.primorial D)).filter (fun d => d j = 1),
      if ∀ i : Fin K, d i ∣ TZPS.primorial D * (x + i.val) + b then lam d else 0| ≤ (R : ℝ) ^ 5 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine ((Finset.sum_le_sum fun d _ => by split_ifs; exact le_rfl; exact abs_nonneg _).trans ?_).trans hsum
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _
  calc
    _ = |∑ d ∈ (TupleBox K R (TZPS.primorial D)).filter (fun d => d j = 1),
          if ∀ i : Fin K, d i ∣ TZPS.primorial D * (x + i.val) + b then lam d else 0| ^ 2 := (sq_abs _).symm
    _ ≤ ((R : ℝ) ^ 5) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = (R : ℝ) ^ 10 := by ring

/-- Trivial lower bound `1 ≤ D2_diag R W j (yMaynard W B τ R)` from the all-ones tuple. -/
lemma one_le_D2_diag_yMaynard {K R W : ℕ} {B τ : ℝ}
    (hB : 0 ≤ B) (hτ : 0 ≤ τ) (hR : 2 ≤ R) (j : Fin K) :
    1 ≤ D2_diag R W j (yMaynard W B τ R) := by
  let oneTup : Fin K → ℕ := fun _ => 1
  have hone_coord : 1 ∈ CoordSqf R W := mem_CoordSqf_iff.mpr ⟨le_rfl, by omega, squarefree_one, Nat.coprime_one_left _⟩
  have hone_sq : oneTup ∈ SqfTupleBox K R W := mem_SqfTupleBox_iff.mpr fun _ =>
    ⟨le_rfl, (by omega : 1 ≤ R), squarefree_one, Nat.coprime_one_left _⟩
  have hone_tb : oneTup ∈ TupleBox K R W := Finset.mem_filter.mpr ⟨hone_sq, by simp [oneTup], by simp [oneTup]; omega⟩
  have hone_mem : oneTup ∈ (TupleBox K R W).filter (fun u => u j = 1) := Finset.mem_filter.mpr ⟨hone_tb, rfl⟩
  have hmwt1 : mwt W B τ R 1 = 1 := by
    rw [mwt_of_pos ⟨le_rfl, by simpa using Real.one_le_rpow (by exact_mod_cast (show 1 ≤ R by omega)) hτ,
      squarefree_one, Nat.coprime_one_left _⟩]
    simp
  have hy1 : yMaynard W B τ R oneTup = 1 := by
    unfold yMaynard; rw [if_pos hone_tb]; exact Finset.prod_eq_one fun _ _ => hmwt1
  have hY1 : 1 ≤ Ymarg R W j (yMaynard W B τ R) oneTup := by
    unfold Ymarg
    have hle := Finset.single_le_sum (f := fun rm => yMaynard W B τ R (Function.update oneTup j rm) / (rm.totient : ℝ))
      (fun rm _ => div_nonneg (yMaynard_nonneg hB hR _) (Nat.cast_nonneg _)) hone_coord
    have hupd : Function.update oneTup j 1 = oneTup := by funext i; by_cases h : i = j <;> simp [oneTup, h]
    rw [hupd, hy1, Nat.totient_one, Nat.cast_one, div_one] at hle
    exact hle
  unfold D2_diag
  have hle := Finset.single_le_sum
    (f := fun u => (Ymarg R W j (yMaynard W B τ R) u) ^ 2 / (∏ i : Fin K, ((u i).totient : ℝ)))
    (fun u _ => div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)) hone_mem
  have hden : (∏ i : Fin K, ((oneTup i).totient : ℝ)) = 1 := by simp [oneTup]
  rw [hden, div_one] at hle
  nlinarith

lemma Ymarg_nonneg_pub {K R W : ℕ} (j : Fin K) (y : (Fin K → ℕ) → ℝ) (hy_nn : ∀ r, 0 ≤ y r)
    (a : Fin K → ℕ) : 0 ≤ Ymarg R W j y a :=
  Finset.sum_nonneg fun _ _ => div_nonneg (hy_nn _) (Nat.cast_nonneg _)

lemma Ymarg_mul_le_pub {K R W : ℕ} (j : Fin K) (y : (Fin K → ℕ) → ℝ)
    (hy_dec : ∀ r c : Fin K → ℕ, (∀ i, 1 ≤ c i) → y (fun i => r i * c i) ≤ y r)
    (a c : Fin K → ℕ) (hc : ∀ i, 1 ≤ c i) (hcj : c j = 1) :
    Ymarg R W j y (fun i => a i * c i) ≤ Ymarg R W j y a := by
  unfold Ymarg
  refine Finset.sum_le_sum fun rm _ => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have heq : Function.update (fun i => a i * c i) j rm = fun i => Function.update a j rm i * c i := by
    funext i; by_cases hij : i = j
    · subst hij; simp [hcj]
    · simp [hij]
  rw [heq]
  exact hy_dec (Function.update a j rm) c hc

/-- `C ^ ω(q) / φ(q) ≤ q ^ (-9/10)` for every squarefree `q` coprime to `TZPS.primorial D`
once `(2 * C) ^ 10 ≤ D`. -/
lemma omega_div_totient_le_rpow {C : ℝ} {D q : ℕ} (hC : 1 ≤ C) (hCD : (2 * C) ^ 10 ≤ (D : ℝ))
    (hq1 : 1 ≤ q) (hsq : Squarefree q) (hcop : Nat.Coprime q (TZPS.primorial D)) :
    C ^ q.primeFactors.card / (q.totient : ℝ) ≤ (q : ℝ) ^ (-(9 / 10 : ℝ)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  rw [Real.rpow_neg hqpos.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hqpos _)]
  have hprod : C ^ q.primeFactors.card / (q.totient : ℝ) * (q : ℝ) ^ (9 / 10 : ℝ) =
      ∏ p ∈ q.primeFactors, (C * (p : ℝ) ^ (9 / 10 : ℝ) / ((p : ℝ) - 1)) := by
    have hqeq : (q : ℝ) = ∏ p ∈ q.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod]; exact_mod_cast PrimeLocalCompatibleColors.squarefree_eq_prod_primeFactors hsq
    have hphieq : (q.totient : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
      rw [PrimeLocalCompatibleColors.squarefree_totient_eq_prod hsq, Nat.cast_prod]
      exact Finset.prod_congr rfl fun p hp => Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le
    rw [hqeq, hphieq, PrimeLocalCompatibleColors.finset_prod_rpow _ _ (9 / 10 : ℝ) (fun _ _ => by positivity),
      ← Finset.prod_const, div_mul_eq_mul_div, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  rw [hprod]
  refine prod_le_one_nonneg (fun p hp => ?_) (fun p hp => ?_)
  · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  · have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    have hpD : (D : ℝ) < (p : ℝ) := by exact_mod_cast gt_D_of_mem_primeFactors_coprime hcop hp
    have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    rw [div_le_one hpm1]
    have hp2C : 2 * C ≤ (p : ℝ) ^ (1 / 10 : ℝ) := by
      have h1 : (2 * C) ^ 10 ≤ (p : ℝ) := hCD.trans hpD.le
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
      norm_num at h2; exact h2
    have hhalf : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
    have hsplit : (p : ℝ) ^ (1 / 10 : ℝ) * (p : ℝ) ^ (9 / 10 : ℝ) = (p : ℝ) := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    nlinarith [Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < (p : ℝ)) (9 / 10 : ℝ)]

/-- Euler-product bound `∑_{q ∈ SF (TZPS.primorial D) R} C ^ ω(q) / φ(q) ^ 2 ≤ 2` when `8 * C ≤ D`. -/
lemma sum_pow_omega_div_totient_sq_le {C : ℝ} {D R : ℕ} (hC : 0 ≤ C) (hD4 : 4 ≤ D)
    (hCD : 8 * C ≤ (D : ℝ)) :
    ∑ q ∈ PrimeLocalCompatibleColors.SF (TZPS.primorial D) R,
      C ^ q.primeFactors.card / ((q.totient : ℝ) ^ 2) ≤ 2 := by
  set W := TZPS.primorial D
  set P := (Finset.Icc (D + 1) R).filter Nat.Prime
  have hP : ∀ p ∈ P, p.Prime ∧ D < p ∧ p ≤ R := fun p hp =>
    ⟨(Finset.mem_filter.mp hp).2, by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1; omega,
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩
  have hmaps : ∀ q ∈ PrimeLocalCompatibleColors.SF W R, q.primeFactors ∈ P.powerset := by
    intro q hq
    have hq1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have hqR := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
    have hqcop := (Finset.mem_filter.mp hq).2.2
    refine Finset.mem_powerset.mpr fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_,
      Nat.prime_of_mem_primeFactors hp⟩
    exact ⟨gt_D_of_mem_primeFactors_coprime hqcop hp,
      (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hqR⟩
  have hinj : ∀ q₁ ∈ PrimeLocalCompatibleColors.SF W R, ∀ q₂ ∈ PrimeLocalCompatibleColors.SF W R,
      q₁.primeFactors = q₂.primeFactors → q₁ = q₂ := fun q₁ h1 q₂ h2 heq => by
    rw [PrimeLocalCompatibleColors.squarefree_eq_prod_primeFactors (Finset.mem_filter.mp h1).2.1,
      PrimeLocalCompatibleColors.squarefree_eq_prod_primeFactors (Finset.mem_filter.mp h2).2.1, heq]
  have hterm : ∀ q ∈ PrimeLocalCompatibleColors.SF W R,
      C ^ q.primeFactors.card / ((q.totient : ℝ) ^ 2) =
        ∏ p ∈ q.primeFactors, (C / ((p : ℝ) - 1) ^ 2) := fun q hq => by
    have hsq := (Finset.mem_filter.mp hq).2.1
    rw [PrimeLocalCompatibleColors.squarefree_totient_eq_prod hsq, Nat.cast_prod, ← Finset.prod_pow,
      ← Finset.prod_const, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun p hp => by rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
  have h1 : ∑ q ∈ PrimeLocalCompatibleColors.SF W R, C ^ q.primeFactors.card / ((q.totient : ℝ) ^ 2) ≤
      ∏ p ∈ P, (1 + C / ((p : ℝ) - 1) ^ 2) := by
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_image (f := fun s : Finset ℕ => ∏ p ∈ s, C / ((p : ℝ) - 1) ^ 2) hinj, prod_one_add_eq_sum_powerset]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) fun s _ _ =>
      Finset.prod_nonneg fun p _ => by positivity
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hs
    exact hmaps q hq
  have h2 : ∏ p ∈ P, (1 + C / ((p : ℝ) - 1) ^ 2) ≤ Real.exp (∑ p ∈ P, C / ((p : ℝ) - 1) ^ 2) := by
    rw [Real.exp_sum]
    exact prod_le_prod_nonneg (fun _ _ => by positivity) fun p _ => by linarith [Real.add_one_le_exp (C / ((p : ℝ) - 1) ^ 2)]
  have h3 : ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 2 / (D : ℝ) := by
    have hsub : ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ ∑ m ∈ Finset.Icc (D + 1) R, (1 : ℝ) / ((m : ℝ) - 1) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (Finset.mem_filter.mp hp).1) fun _ _ _ => by positivity
    have hpt : ∀ m ∈ Finset.Icc (D + 1) R, (1 : ℝ) / ((m : ℝ) - 1) ^ 2 ≤ 1 / ((m : ℝ) - 2) - 1 / ((m : ℝ) - 1) := by
      intro m hm
      have hm5 : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 5 ≤ m by have := (Finset.mem_Icc.mp hm).1; omega)
      have hm2 : (m : ℝ) - 2 ≠ 0 := by linarith
      have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
      rw [show 1 / ((m : ℝ) - 2) - 1 / ((m : ℝ) - 1) = 1 / (((m : ℝ) - 2) * ((m : ℝ) - 1)) from by field_simp [hm2, hm1]; ring]
      exact div_le_div_of_nonneg_left zero_le_one (by nlinarith) (by nlinarith)
    have htel : ∑ m ∈ Finset.Icc (D + 1) R, (1 / ((m : ℝ) - 2) - 1 / ((m : ℝ) - 1)) ≤ 1 / ((D : ℝ) - 1) := by
      by_cases hDR : D + 1 ≤ R
      · have hrec : ∀ k : ℕ, ∑ m ∈ Finset.Icc (D + 1) (D + 1 + k), (1 / ((m : ℝ) - 2) - 1 / ((m : ℝ) - 1)) =
            1 / ((D : ℝ) - 1) - 1 / (((D + 1 + k : ℕ) : ℝ) - 1) := by
          intro k; induction k with
          | zero => simp; ring
          | succ k ih =>
            rw [show Finset.Icc (D + 1) (D + 1 + (k + 1)) = insert (D + 1 + k + 1) (Finset.Icc (D + 1) (D + 1 + k)) from by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
              Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
            push_cast; ring
        have hRk : R = D + 1 + (R - (D + 1)) := by omega
        rw [hRk, hrec (R - (D + 1))]
        have hpos : (0 : ℝ) < (((D + 1 + (R - (D + 1)) : ℕ) : ℝ) - 1) := by
          have hD4r : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD4
          push_cast; linarith
        linarith [div_pos one_pos hpos]
      · rw [Finset.Icc_eq_empty hDR, Finset.sum_empty]
        have hpos : (0 : ℝ) < (D : ℝ) - 1 := by
          have hD4r : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD4
          linarith
        exact div_nonneg zero_le_one hpos.le
    have hD_r : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD4
    have h12 : 1 / ((D : ℝ) - 1) ≤ 2 / (D : ℝ) := by rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    exact hsub.trans ((Finset.sum_le_sum hpt).trans (htel.trans h12))
  have hsum_le : ∑ p ∈ P, C / ((p : ℝ) - 1) ^ 2 ≤ 1 / 2 := by
    have heq : ∑ p ∈ P, C / ((p : ℝ) - 1) ^ 2 = C * ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [heq]
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
    have h4 : C * (2 / (D : ℝ)) ≤ 1 / 4 := by rw [mul_div_assoc', div_le_div_iff₀ hDpos (by norm_num)]; linarith
    linarith [mul_le_mul_of_nonneg_left h3 hC]
  have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
    rw [Real.exp_neg] at h
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have h1 : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_right h hpos.le
      rw [inv_mul_cancel₀ hpos.ne'] at hm
      linarith
    linarith
  exact h1.trans (h2.trans ((Real.exp_le_exp.mpr hsum_le).trans hexp))

/-- In any subset `P ⊆ Fin K`, at most `m - 1` indices `j ∈ P` have fewer than `m` elements of
`P` at or above `j`. -/
lemma card_bad_cluster_indices_le (K m : ℕ) (hm : 1 ≤ m) (P : Fin K → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun j : Fin K =>
      P j ∧ ¬ m ≤ (Finset.univ.filter (fun i : Fin K => j.val ≤ i.val ∧ P i)).card)).card ≤ m - 1 := by
  let Bad := Finset.univ.filter (fun j : Fin K =>
    P j ∧ ¬ m ≤ (Finset.univ.filter (fun i : Fin K => j.val ≤ i.val ∧ P i)).card)
  by_contra hgt
  have hlt : m - 1 < Bad.card := lt_of_not_ge hgt
  have hge : m ≤ Bad.card := by have := Nat.sub_add_cancel hm; linarith
  have hne : Bad.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨j0, hj0, hmin⟩ := Bad.exists_min_image Fin.val hne
  have hsub : Bad ⊆ Finset.univ.filter (fun i : Fin K => j0.val ≤ i.val ∧ P i) := fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmin i hi, (Finset.mem_filter.mp hi).2.1⟩
  exact (Finset.mem_filter.mp hj0).2.2 (hge.trans (Finset.card_le_card hsub))

/-- Exact marginal identity for `lambdaOfY` with `1 / ∏ d i` denominator. -/
lemma yMarg_int_eq {K R W : ℕ} (j : Fin K) (y : (Fin K → ℕ) → ℝ)
    (hy_supp : ∀ r, r ∉ TupleBox K R W → y r = 0)
    {a : Fin K → ℕ} (ha_box : a ∈ TupleBox K R W) (haj : a j = 1) :
    (∑ d ∈ (TupleBox K R W).filter (fun d => d j = 1 ∧ ∀ i : Fin K, a i ∣ d i),
      lambdaOfY K R W y d / (∏ i : Fin K, (d i : ℝ))) =
    (∏ i : Fin K, (ArithmeticFunction.moebius (a i) : ℝ) / ((a i).totient : ℝ)) *
      Ymarg R W j y a := by
  have ha' := mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp ha_box).1
  have hstep1 : (∑ d ∈ (TupleBox K R W).filter (fun d => d j = 1 ∧ ∀ i : Fin K, a i ∣ d i),
        lambdaOfY K R W y d / (∏ i : Fin K, (d i : ℝ))) =
      ∑ d ∈ (TupleBox K R W).filter (fun d => d j = 1 ∧ ∀ i : Fin K, a i ∣ d i),
        ∑ r ∈ (TupleBox K R W).filter (fun r => ∀ i : Fin K, d i ∣ r i),
          (∏ i : Fin K, (ArithmeticFunction.moebius (d i) : ℝ)) *
            (y r / (∏ i : Fin K, ((r i).totient : ℝ))) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_tb := (Finset.mem_filter.mp hd).1
    have hd_sq := (Finset.mem_filter.mp hd_tb).1
    have hd' := mem_SqfTupleBox_iff.mp hd_sq
    unfold lambdaOfY
    rw [if_pos hd_sq]
    have hfilt_eq : (∑ r ∈ (SqfTupleBox K R W).filter (fun r => ∀ i : Fin K, d i ∣ r i),
          y r / (∏ i : Fin K, ((r i).totient : ℝ))) =
        ∑ r ∈ (TupleBox K R W).filter (fun r => ∀ i : Fin K, d i ∣ r i),
          y r / (∏ i : Fin K, ((r i).totient : ℝ)) := by
      symm
      refine Finset.sum_subset (fun r hr => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1, (Finset.mem_filter.mp hr).2⟩) fun r hr hnr => ?_
      rw [hy_supp r fun htb => hnr (Finset.mem_filter.mpr ⟨htb, (Finset.mem_filter.mp hr).2⟩), zero_div]
    rw [hfilt_eq, Finset.prod_mul_distrib, mul_div_right_comm, mul_div_cancel_right₀ _
      (Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (show d i ≠ 0 by have := (hd' i).1; omega)),
      Finset.mul_sum]
  rw [hstep1]
  have hswap : (∑ d ∈ (TupleBox K R W).filter (fun d => d j = 1 ∧ ∀ i : Fin K, a i ∣ d i),
        ∑ r ∈ (TupleBox K R W).filter (fun r => ∀ i : Fin K, d i ∣ r i),
          (∏ i : Fin K, (ArithmeticFunction.moebius (d i) : ℝ)) *
            (y r / (∏ i : Fin K, ((r i).totient : ℝ)))) =
      ∑ r ∈ (TupleBox K R W).filter (fun r => ∀ i : Fin K, i ≠ j → a i ∣ r i),
        (y r / (∏ i : Fin K, ((r i).totient : ℝ))) *
          ∑ d ∈ (TupleBox K R W).filter (fun d => d j = 1 ∧ ∀ i : Fin K, a i ∣ d i ∧ d i ∣ r i),
            ∏ i : Fin K, (ArithmeticFunction.moebius (d i) : ℝ) := by
    have h1 : ∀ d ∈ (TupleBox K R W).filter (fun d => d j = 1 ∧ ∀ i : Fin K, a i ∣ d i),
        (∑ r ∈ (TupleBox K R W).filter (fun r => ∀ i : Fin K, d i ∣ r i),
          (∏ i : Fin K, (ArithmeticFunction.moebius (d i) : ℝ)) *
            (y r / (∏ i : Fin K, ((r i).totient : ℝ)))) =
        ∑ r ∈ (TupleBox K R W).filter (fun r => ∀ i : Fin K, i ≠ j → a i ∣ r i),
          if ∀ i : Fin K, d i ∣ r i then
            (∏ i : Fin K, (ArithmeticFunction.moebius (d i) : ℝ)) *
              (y r / (∏ i : Fin K, ((r i).totient : ℝ)))
          else 0 := by
      intro d hd
      have had := (Finset.mem_filter.mp hd).2.2
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext r; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hr, hdr⟩ => ⟨⟨hr, fun i _ => (had i).trans (hdr i)⟩, hdr⟩, fun ⟨⟨hr, _⟩, hdr⟩ => ⟨hr, hdr⟩⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr ?_ fun _ _ => mul_comm _ _
    ext d; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨hd, hdj, h1⟩, h2⟩ => ⟨hd, hdj, fun i => ⟨h1 i, h2 i⟩⟩,
      fun ⟨hd, hdj, h12⟩ => ⟨⟨hd, hdj, fun i => (h12 i).1⟩, fun i => (h12 i).2⟩⟩
  rw [hswap]
  have hinner : ∀ r ∈ (TupleBox K R W).filter (fun r => ∀ i : Fin K, i ≠ j → a i ∣ r i),
      (∑ d ∈ (TupleBox K R W).filter (fun d => d j = 1 ∧ ∀ i : Fin K, a i ∣ d i ∧ d i ∣ r i),
        ∏ i : Fin K, (ArithmeticFunction.moebius (d i) : ℝ)) =
      if ∀ i : Fin K, i ≠ j → r i = a i then ∏ i : Fin K, (ArithmeticFunction.moebius (a i) : ℝ) else 0 := by
    intro r hr
    have hr_tb := (Finset.mem_filter.mp hr).1
    have hr' := mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp hr_tb).1
    have har : ∀ i : Fin K, a i ∣ r i := fun i => by
      by_cases hij : i = j
      · subst hij; rw [haj]; exact one_dvd _
      · exact (Finset.mem_filter.mp hr).2 i hij
    have hset : (TupleBox K R W).filter (fun d => d j = 1 ∧ ∀ i : Fin K, a i ∣ d i ∧ d i ∣ r i) =
        Fintype.piFinset (fun i : Fin K => if i ≠ j then (r i).divisors.filter (fun x => a i ∣ x) else {1}) := by
      ext d; simp only [Finset.mem_filter, Fintype.mem_piFinset]
      constructor
      · rintro ⟨_, hdj, hdiv⟩ i
        by_cases hij : i = j
        · subst hij; simp [hdj]
        · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte, Finset.mem_filter, Nat.mem_divisors]
          exact ⟨⟨(hdiv i).2, (hr' i).2.2.1.ne_zero⟩, (hdiv i).1⟩
      · intro h
        have hdj : d j = 1 := by have hj := h j; simp at hj; exact hj
        have hdiv : ∀ i : Fin K, a i ∣ d i ∧ d i ∣ r i := fun i => by
          have hi := h i
          by_cases hij : i = j
          · subst hij; simp at hi; rw [hi, haj]; exact ⟨dvd_refl 1, one_dvd _⟩
          · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte, Finset.mem_filter, Nat.mem_divisors] at hi
            exact ⟨hi.2, hi.1.1⟩
        have hd_sq : d ∈ SqfTupleBox K R W := mem_SqfTupleBox_iff.mpr fun i =>
          ⟨Nat.pos_of_dvd_of_pos (hdiv i).2 (hr' i).1, (Nat.le_of_dvd (hr' i).1 (hdiv i).2).trans (hr' i).2.1,
            squarefree_of_dvd (hr' i).2.2.1 (hdiv i).2, (hr' i).2.2.2.coprime_dvd_left (hdiv i).2⟩
        have hprod_dvd : (∏ i : Fin K, d i) ∣ ∏ i : Fin K, r i :=
          Finset.prod_dvd_prod_of_dvd d r fun i _ => (hdiv i).2
        have hr_pos : 0 < ∏ i : Fin K, r i := Finset.prod_pos fun i _ => (hr' i).1
        exact ⟨Finset.mem_filter.mpr ⟨hd_sq, squarefree_of_dvd (Finset.mem_filter.mp hr_tb).2.1 hprod_dvd,
          (Nat.le_of_dvd hr_pos hprod_dvd).trans (Finset.mem_filter.mp hr_tb).2.2⟩, hdj, hdiv⟩
    rw [hset, ← Finset.prod_univ_sum (t := fun i : Fin K => if i ≠ j then (r i).divisors.filter (fun x => a i ∣ x) else {1})
      (f := fun (_ : Fin K) (x : ℕ) => (ArithmeticFunction.moebius x : ℝ))]
    have hcoord : ∀ i : Fin K,
        (∑ x ∈ (if i ≠ j then (r i).divisors.filter (fun x => a i ∣ x) else {1}),
          (ArithmeticFunction.moebius x : ℝ)) =
        if i = j ∨ r i = a i then (ArithmeticFunction.moebius (a i) : ℝ) else 0 := by
      intro i
      by_cases hij : i = j
      · subst hij; simp [haj]
      · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte, false_or]
        have hcop := coprime_div_of_squarefree (hr' i).2.2.1 (har i)
        have hmul := Nat.mul_div_cancel' (har i)
        have hpos_q : 1 ≤ r i / a i := Nat.div_pos (Nat.le_of_dvd (hr' i).1 (har i)) (ha' i).1
        have hbij : (r i).divisors.filter (fun x => a i ∣ x) = (r i / a i).divisors.image (fun c => a i * c) := by
          ext x; simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_image]
          constructor
          · rintro ⟨⟨hxr, _⟩, hax⟩
            refine ⟨x / a i, ⟨?_, by omega⟩, Nat.mul_div_cancel' hax⟩
            exact (Nat.mul_dvd_mul_iff_left (ha' i).1).mp (by rwa [Nat.mul_div_cancel' hax, hmul])
          · rintro ⟨c, ⟨hcq, _⟩, rfl⟩
            exact ⟨⟨hmul ▸ Nat.mul_dvd_mul_left (a i) hcq, (hr' i).2.2.1.ne_zero⟩, dvd_mul_right _ _⟩
        rw [hbij, Finset.sum_image (fun c₁ _ c₂ _ h => Nat.eq_of_mul_eq_mul_left (ha' i).1 h)]
        have hfact : ∀ c ∈ (r i / a i).divisors,
            (ArithmeticFunction.moebius (a i * c) : ℝ) =
              (ArithmeticFunction.moebius (a i) : ℝ) * (ArithmeticFunction.moebius c : ℝ) := fun c hc => by
          exact_mod_cast moebius_mul_coprime (hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hc))
        rw [Finset.sum_congr rfl hfact, ← Finset.mul_sum, sum_divisors_moebius_real hpos_q]
        by_cases hq1 : r i / a i = 1
        · have hreq : r i = a i := by rw [← hmul, hq1, mul_one]
          rw [ite_eq_left hq1, ite_eq_left hreq, mul_one]
        · have hrne : r i ≠ a i := fun heq => hq1 (by rw [heq, Nat.div_self (ha' i).1])
          rw [ite_eq_right hq1, ite_eq_right hrne, mul_zero]
    rw [Finset.prod_congr rfl fun i _ => hcoord i]
    by_cases hall : ∀ i : Fin K, i ≠ j → r i = a i
    · rw [if_pos hall]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hij : i = j <;> simp [hij, hall]
    · rw [if_neg hall]
      push Not at hall
      obtain ⟨i, hij, hne⟩ := hall
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hij, hne])
  rw [Finset.sum_congr rfl fun r hr => by rw [hinner r hr]]
  simp_rw [mul_ite, mul_zero, ← Finset.sum_filter]
  have hmatch : ((TupleBox K R W).filter (fun r => ∀ i : Fin K, i ≠ j → a i ∣ r i)).filter
      (fun r => ∀ i : Fin K, i ≠ j → r i = a i) =
      ((CoordSqf R W).filter (fun rm => Function.update a j rm ∈ TupleBox K R W)).image (Function.update a j) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨hr_tb, _⟩, heq⟩
      have hrm : r j ∈ CoordSqf R W := mem_CoordSqf_iff.mpr (mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp hr_tb).1 j)
      have hupd : Function.update a j (r j) = r := by
        funext i; by_cases hij : i = j
        · subst hij; simp
        · simp [hij, (heq i hij).symm]
      exact ⟨r j, ⟨hrm, by rwa [hupd]⟩, hupd⟩
    · rintro ⟨rm, ⟨_, htb⟩, rfl⟩
      exact ⟨⟨htb, fun i hij => by simp [hij]⟩, fun i hij => by simp [hij]⟩
  rw [hmatch, Finset.sum_image (fun x₁ _ x₂ _ h => by simpa using congrFun h j)]
  have hphi_split : ∀ rm : ℕ, (∏ i : Fin K, ((Function.update a j rm i).totient : ℝ)) =
      ((rm.totient : ℝ)) * ∏ i : Fin K, ((a i).totient : ℝ) := fun rm => by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => ((Function.update a j rm i).totient : ℝ)) (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun i => ((a i).totient : ℝ)) (Finset.mem_univ j)]
    simp only [Function.update_self, haj, Nat.totient_one, Nat.cast_one, one_mul]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
  unfold Ymarg
  rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not (CoordSqf R W) (fun rm => Function.update a j rm ∈ TupleBox K R W)]
  have hzero : ∑ rm ∈ (CoordSqf R W).filter (fun rm => Function.update a j rm ∉ TupleBox K R W),
      (∏ i : Fin K, (ArithmeticFunction.moebius (a i) : ℝ) / ((a i).totient : ℝ)) *
        (y (Function.update a j rm) / (rm.totient : ℝ)) = 0 :=
    Finset.sum_eq_zero fun rm hrm => by rw [hy_supp _ (Finset.mem_filter.mp hrm).2, zero_div, mul_zero]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun rm _ => ?_
  rw [hphi_split rm, Finset.prod_div_distrib]; ring

/-- Simple factor-2 upper bound `|zMarg R (TZPS.primorial D) j y a| ≤ 2 * Ymarg R (TZPS.primorial D) j y a`. -/
lemma abs_zMarg_le_two_Ymarg {K R D : ℕ} (hR : 1 ≤ R) (hD4 : 4 ≤ D) (hKD : 4 * K ≤ D)
    (j : Fin K) (y : (Fin K → ℕ) → ℝ)
    (hy_supp : ∀ r, r ∉ TupleBox K R (TZPS.primorial D) → y r = 0)
    (hy_nn : ∀ r, 0 ≤ y r)
    (hy_dec : ∀ r c : Fin K → ℕ, (∀ i, 1 ≤ c i) → y (fun i => r i * c i) ≤ y r)
    {a : Fin K → ℕ} (ha_box : a ∈ TupleBox K R (TZPS.primorial D)) (haj : a j = 1) :
    |zMarg R (TZPS.primorial D) j y a| ≤ 2 * Ymarg R (TZPS.primorial D) j y a := by
  set W := TZPS.primorial D
  have ha' := mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp ha_box).1
  have hstep1 : (∑ d ∈ (TupleBox K R W).filter (fun d => d j = 1 ∧ ∀ i : Fin K, a i ∣ d i),
        lambdaOfY K R W y d / (∏ i : Fin K, ((d i).totient : ℝ))) =
      ∑ d ∈ (TupleBox K R W).filter (fun d => d j = 1 ∧ ∀ i : Fin K, a i ∣ d i),
        ∑ r ∈ (TupleBox K R W).filter (fun r => ∀ i : Fin K, d i ∣ r i),
          (∏ i : Fin K, (ArithmeticFunction.moebius (d i) : ℝ) * (d i : ℝ) / ((d i).totient : ℝ)) *
            (y r / (∏ i : Fin K, ((r i).totient : ℝ))) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_sq := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1
    unfold lambdaOfY; rw [if_pos hd_sq]
    have hfilt_eq : (∑ r ∈ (SqfTupleBox K R W).filter (fun r => ∀ i : Fin K, d i ∣ r i),
          y r / (∏ i : Fin K, ((r i).totient : ℝ))) =
        ∑ r ∈ (TupleBox K R W).filter (fun r => ∀ i : Fin K, d i ∣ r i),
          y r / (∏ i : Fin K, ((r i).totient : ℝ)) := by
      symm
      refine Finset.sum_subset (fun r hr => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1, (Finset.mem_filter.mp hr).2⟩) fun r hr hnr => ?_
      rw [hy_supp r fun htb => hnr (Finset.mem_filter.mpr ⟨htb, (Finset.mem_filter.mp hr).2⟩), zero_div]
    rw [hfilt_eq, mul_div_right_comm, ← Finset.prod_div_distrib, Finset.mul_sum]
  have hswap : zMarg R W j y a =
      (∏ i : Fin K, ((a i : ℝ) * (totient2 (a i) : ℝ) / ((a i).totient : ℝ) ^ 2)) *
        ∑ r ∈ (TupleBox K R W).filter (fun r => ∀ i : Fin K, i ≠ j → a i ∣ r i),
          (∏ i : Fin K, if i ≠ j then (ArithmeticFunction.moebius (r i / a i) : ℝ) / (((r i / a i).totient : ℝ) ^ 2) else 1) *
            (y r / ((r j).totient : ℝ)) := by
    unfold zMarg; rw [hstep1]
    have hs : (∑ d ∈ (TupleBox K R W).filter (fun d => d j = 1 ∧ ∀ i : Fin K, a i ∣ d i),
          ∑ r ∈ (TupleBox K R W).filter (fun r => ∀ i : Fin K, d i ∣ r i),
            (∏ i : Fin K, (ArithmeticFunction.moebius (d i) : ℝ) * (d i : ℝ) / ((d i).totient : ℝ)) *
              (y r / (∏ i : Fin K, ((r i).totient : ℝ)))) =
        ∑ r ∈ (TupleBox K R W).filter (fun r => ∀ i : Fin K, i ≠ j → a i ∣ r i),
          (y r / (∏ i : Fin K, ((r i).totient : ℝ))) *
            ∑ d ∈ (TupleBox K R W).filter (fun d => d j = 1 ∧ ∀ i : Fin K, a i ∣ d i ∧ d i ∣ r i),
              ∏ i : Fin K, (ArithmeticFunction.moebius (d i) : ℝ) * (d i : ℝ) / ((d i).totient : ℝ) := by
      have h1 : ∀ d ∈ (TupleBox K R W).filter (fun d => d j = 1 ∧ ∀ i : Fin K, a i ∣ d i),
          (∑ r ∈ (TupleBox K R W).filter (fun r => ∀ i : Fin K, d i ∣ r i),
            (∏ i : Fin K, (ArithmeticFunction.moebius (d i) : ℝ) * (d i : ℝ) / ((d i).totient : ℝ)) *
              (y r / (∏ i : Fin K, ((r i).totient : ℝ)))) =
          ∑ r ∈ (TupleBox K R W).filter (fun r => ∀ i : Fin K, i ≠ j → a i ∣ r i),
            if ∀ i : Fin K, d i ∣ r i then
              (∏ i : Fin K, (ArithmeticFunction.moebius (d i) : ℝ) * (d i : ℝ) / ((d i).totient : ℝ)) *
                (y r / (∏ i : Fin K, ((r i).totient : ℝ)))
            else 0 := fun d hd => by
        have had := (Finset.mem_filter.mp hd).2.2
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext r; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hr, hdr⟩ => ⟨⟨hr, fun i _ => (had i).trans (hdr i)⟩, hdr⟩, fun ⟨⟨hr, _⟩, hdr⟩ => ⟨hr, hdr⟩⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr ?_ fun _ _ => mul_comm _ _
      ext d; simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨hd, hdj, h1⟩, h2⟩ => ⟨hd, hdj, fun i => ⟨h1 i, h2 i⟩⟩,
        fun ⟨hd, hdj, h12⟩ => ⟨⟨hd, hdj, fun i => (h12 i).1⟩, fun i => (h12 i).2⟩⟩
    rw [hs, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr_tb := (Finset.mem_filter.mp hr).1
    have hr' := mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp hr_tb).1
    have har : ∀ i : Fin K, a i ∣ r i := fun i => by
      by_cases hij : i = j
      · subst hij; rw [haj]; exact one_dvd _
      · exact (Finset.mem_filter.mp hr).2 i hij
    have hset : (TupleBox K R W).filter (fun d => d j = 1 ∧ ∀ i : Fin K, a i ∣ d i ∧ d i ∣ r i) =
        Fintype.piFinset (fun i : Fin K => if i ≠ j then (r i).divisors.filter (fun x => a i ∣ x) else {1}) := by
      ext d; simp only [Finset.mem_filter, Fintype.mem_piFinset]
      constructor
      · rintro ⟨_, hdj, hdiv⟩ i
        by_cases hij : i = j
        · subst hij; simp [hdj]
        · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte, Finset.mem_filter, Nat.mem_divisors]
          exact ⟨⟨(hdiv i).2, (hr' i).2.2.1.ne_zero⟩, (hdiv i).1⟩
      · intro h
        have hdj : d j = 1 := by have hj := h j; simp at hj; exact hj
        have hdiv : ∀ i : Fin K, a i ∣ d i ∧ d i ∣ r i := fun i => by
          have hi := h i
          by_cases hij : i = j
          · subst hij; simp at hi; rw [hi, haj]; exact ⟨dvd_refl 1, one_dvd _⟩
          · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte, Finset.mem_filter, Nat.mem_divisors] at hi
            exact ⟨hi.2, hi.1.1⟩
        have hd_sq : d ∈ SqfTupleBox K R W := mem_SqfTupleBox_iff.mpr fun i =>
          ⟨Nat.pos_of_dvd_of_pos (hdiv i).2 (hr' i).1, (Nat.le_of_dvd (hr' i).1 (hdiv i).2).trans (hr' i).2.1,
            squarefree_of_dvd (hr' i).2.2.1 (hdiv i).2, (hr' i).2.2.2.coprime_dvd_left (hdiv i).2⟩
        have hprod_dvd : (∏ i : Fin K, d i) ∣ ∏ i : Fin K, r i :=
          Finset.prod_dvd_prod_of_dvd d r fun i _ => (hdiv i).2
        have hr_pos : 0 < ∏ i : Fin K, r i := Finset.prod_pos fun i _ => (hr' i).1
        exact ⟨Finset.mem_filter.mpr ⟨hd_sq, squarefree_of_dvd (Finset.mem_filter.mp hr_tb).2.1 hprod_dvd,
          (Nat.le_of_dvd hr_pos hprod_dvd).trans (Finset.mem_filter.mp hr_tb).2.2⟩, hdj, hdiv⟩
    rw [hset, ← Finset.prod_univ_sum (t := fun i : Fin K => if i ≠ j then (r i).divisors.filter (fun x => a i ∣ x) else {1})
      (f := fun (_ : Fin K) (x : ℕ) => (ArithmeticFunction.moebius x : ℝ) * (x : ℝ) / (x.totient : ℝ))]
    have hinner : (∏ i : Fin K, ∑ x ∈ (if i ≠ j then (r i).divisors.filter (fun x => a i ∣ x) else {1}),
          (ArithmeticFunction.moebius x : ℝ) * (x : ℝ) / (x.totient : ℝ)) =
        ∏ i : Fin K, if i ≠ j then (ArithmeticFunction.moebius (r i) : ℝ) * (a i : ℝ) / ((r i).totient : ℝ) else 1 := by
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hij : i = j
      · subst hij; simp
      · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
        exact sum_divisors_moebius_mul_div_totient (hr' i).2.2.1 (har i)
    rw [hinner]
    have hphi_split : (∏ i : Fin K, ((r i).totient : ℝ)) =
        ((r j).totient : ℝ) * ∏ i : Fin K, if i ≠ j then ((r i).totient : ℝ) else 1 := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i => ((r i).totient : ℝ)) (Finset.mem_univ j)]
      congr 1; rw [← Finset.prod_filter]
      exact Finset.prod_congr (by ext i; simp [Finset.mem_erase]) fun _ _ => rfl
    have hfactor : ∀ i : Fin K,
        ((ArithmeticFunction.moebius (a i) : ℝ) * (totient2 (a i) : ℝ)) *
          ((if i ≠ j then (ArithmeticFunction.moebius (r i) : ℝ) * (a i : ℝ) / ((r i).totient : ℝ) else 1) /
            (if i ≠ j then ((r i).totient : ℝ) else 1)) =
        ((a i : ℝ) * (totient2 (a i) : ℝ) / ((a i).totient : ℝ) ^ 2) *
          (if i ≠ j then (ArithmeticFunction.moebius (r i / a i) : ℝ) / (((r i / a i).totient : ℝ) ^ 2) else 1) := by
      intro i; by_cases hij : i = j
      · subst hij; simp [haj, totient2_one]
      · have hcop := coprime_div_of_squarefree (hr' i).2.2.1 (har i)
        have hmul := Nat.mul_div_cancel' (har i)
        have hmu_r : (ArithmeticFunction.moebius (r i) : ℝ) =
            (ArithmeticFunction.moebius (a i) : ℝ) * (ArithmeticFunction.moebius (r i / a i) : ℝ) := by
          conv_lhs => rw [← hmul]
          exact_mod_cast moebius_mul_coprime hcop
        have htot_r : ((r i).totient : ℝ) = ((a i).totient : ℝ) * ((r i / a i).totient : ℝ) := by
          conv_lhs => rw [← hmul]
          exact_mod_cast Nat.totient_mul hcop
        have hmu_sq : (ArithmeticFunction.moebius (a i) : ℝ) ^ 2 = 1 := moebius_sq_of_squarefree (ha' i).2.2.1
        simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte, hmu_r, htot_r]
        linear_combination
          (a i : ℝ) * (totient2 (a i) : ℝ) * (ArithmeticFunction.moebius (r i / a i) : ℝ) /
            (((a i).totient : ℝ) ^ 2 * ((r i / a i).totient : ℝ) ^ 2) * hmu_sq
    have hre : (∏ i : Fin K, (ArithmeticFunction.moebius (a i) : ℝ) * (totient2 (a i) : ℝ)) *
          ((y r / (∏ i : Fin K, ((r i).totient : ℝ))) *
            ∏ i : Fin K, if i ≠ j then (ArithmeticFunction.moebius (r i) : ℝ) * (a i : ℝ) / ((r i).totient : ℝ) else 1) =
        (∏ i : Fin K, ((ArithmeticFunction.moebius (a i) : ℝ) * (totient2 (a i) : ℝ)) *
          ((if i ≠ j then (ArithmeticFunction.moebius (r i) : ℝ) * (a i : ℝ) / ((r i).totient : ℝ) else 1) /
            (if i ≠ j then ((r i).totient : ℝ) else 1))) * (y r / ((r j).totient : ℝ)) := by
      conv_rhs => rw [Finset.prod_mul_distrib, Finset.prod_div_distrib]
      rw [hphi_split]; ring
    rw [hre, Finset.prod_congr rfl fun i _ => hfactor i, Finset.prod_mul_distrib]; ring
  rw [hswap, abs_mul]
  have hpref : |∏ i : Fin K, ((a i : ℝ) * (totient2 (a i) : ℝ) / ((a i).totient : ℝ) ^ 2)| ≤ 1 := by
    rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => by positivity)]
    exact prod_le_one_nonneg (fun _ _ => by positivity) fun i _ =>
      (mul_totient2_div_sq_bounds (ha' i).2.2.1 hD4 (ha' i).2.2.2).2
  let CBox := Fintype.piFinset fun i : Fin K => if i ≠ j then CoordSqf R W else {1}
  let enc : (Fin K → ℕ) → (Fin K → ℕ) × ℕ := fun r => (fun i => if i ≠ j then r i / a i else 1, r j)
  let Sr := (TupleBox K R W).filter (fun r => ∀ i : Fin K, i ≠ j → a i ∣ r i)
  have henc_inj : ∀ r₁ ∈ Sr, ∀ r₂ ∈ Sr, enc r₁ = enc r₂ → r₁ = r₂ := by
    intro r₁ h1 r₂ h2 heq
    have hfst := congrArg Prod.fst heq
    have hsnd := congrArg Prod.snd heq
    funext i
    by_cases hij : i = j
    · subst hij; exact hsnd
    · have hc := congrFun hfst i
      simp only [enc, hij, ne_eq, not_false_eq_true, ↓reduceIte] at hc
      rw [← Nat.mul_div_cancel' ((Finset.mem_filter.mp h1).2 i hij),
        ← Nat.mul_div_cancel' ((Finset.mem_filter.mp h2).2 i hij), hc]
  have henc_mem : ∀ r ∈ Sr, enc r ∈ CBox ×ˢ CoordSqf R W := fun r hr => by
    have hr' := mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
    refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, mem_CoordSqf_iff.mpr (hr' j)⟩
    by_cases hij : i = j
    · simp [enc, hij]
    · simp only [enc, hij, ne_eq, not_false_eq_true, ↓reduceIte]
      have hai := (Finset.mem_filter.mp hr).2 i hij
      have hdvd : r i / a i ∣ r i := Nat.div_dvd_of_dvd hai
      exact mem_CoordSqf_iff.mpr ⟨Nat.div_pos (Nat.le_of_dvd (hr' i).1 hai) (ha' i).1,
        (Nat.div_le_self _ _).trans (hr' i).2.1, squarefree_of_dvd (hr' i).2.2.1 hdvd,
        (hr' i).2.2.2.coprime_dvd_left hdvd⟩
  have hsum_le : |∑ r ∈ Sr, (∏ i : Fin K, if i ≠ j then (ArithmeticFunction.moebius (r i / a i) : ℝ) / (((r i / a i).totient : ℝ) ^ 2) else 1) *
        (y r / ((r j).totient : ℝ))| ≤
      (∑ c ∈ CBox, ∏ i : Fin K, if i ≠ j then (1 : ℝ) / ((c i).totient : ℝ) ^ 2 else 1) * Ymarg R W j y a := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    unfold Ymarg; rw [Finset.sum_mul_sum]
    have hpt : ∀ r ∈ Sr,
        |(∏ i : Fin K, if i ≠ j then (ArithmeticFunction.moebius (r i / a i) : ℝ) / (((r i / a i).totient : ℝ) ^ 2) else 1) *
          (y r / ((r j).totient : ℝ))| ≤
        (∏ i : Fin K, if i ≠ j then (1 : ℝ) / (((enc r).1 i).totient : ℝ) ^ 2 else 1) *
          (y (Function.update a j (enc r).2) / (((enc r).2).totient : ℝ)) := by
      intro r hr
      have hr' := mem_SqfTupleBox_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
      rw [abs_mul, Finset.abs_prod, abs_div, abs_of_nonneg (hy_nn r), abs_of_nonneg (Nat.cast_nonneg _)]
      refine mul_le_mul (prod_le_prod_nonneg (fun _ _ => abs_nonneg _) fun i _ => ?_)
        (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) (div_nonneg (hy_nn r) (Nat.cast_nonneg _))
        (Finset.prod_nonneg fun i _ => by split_ifs <;> positivity)
      · by_cases hij : i = j
        · simp [hij]
        · simp only [enc, hij, ne_eq, not_false_eq_true, ↓reduceIte, abs_div, abs_pow]
          rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
          have hsq := moebius_sq_of_squarefree (squarefree_of_dvd (hr' i).2.2.1 (Nat.div_dvd_of_dvd ((Finset.mem_filter.mp hr).2 i hij)))
          have h1 : |(ArithmeticFunction.moebius (r i / a i) : ℝ)| = 1 := by
            nlinarith only [sq_abs (ArithmeticFunction.moebius (r i / a i) : ℝ), hsq, abs_nonneg (ArithmeticFunction.moebius (r i / a i) : ℝ)]
          rw [h1]
      · have hreq : r = fun i => Function.update a j (r j) i * (enc r).1 i := by
          funext i; by_cases hij : i = j
          · subst hij; simp [enc]
          · simp [enc, hij, Nat.mul_div_cancel' ((Finset.mem_filter.mp hr).2 i hij)]
        conv_lhs => rw [hreq]
        refine hy_dec _ _ fun i => ?_
        by_cases hij : i = j
        · simp [enc, hij]
        · simp only [enc, hij, ne_eq, not_false_eq_true, ↓reduceIte]
          exact Nat.div_pos (Nat.le_of_dvd (hr' i).1 ((Finset.mem_filter.mp hr).2 i hij)) (ha' i).1
    let gfn : (Fin K → ℕ) × ℕ → ℝ := fun x =>
      (∏ i : Fin K, if i ≠ j then (1 : ℝ) / ((x.1 i).totient : ℝ) ^ 2 else 1) * (y (Function.update a j x.2) / (x.2.totient : ℝ))
    have himg : ∑ r ∈ Sr, gfn (enc r) = ∑ x ∈ Sr.image enc, gfn x := (Finset.sum_image henc_inj).symm
    have hsub : Sr.image enc ⊆ CBox ×ˢ CoordSqf R W := fun x hx => by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx; exact henc_mem r hr
    rw [← Finset.sum_product']
    refine (Finset.sum_le_sum hpt).trans (himg.trans_le (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => ?_))
    exact mul_nonneg (Finset.prod_nonneg fun i _ => by split_ifs <;> positivity) (div_nonneg (hy_nn _) (Nat.cast_nonneg _))
  have hCBox_le : (∑ c ∈ CBox, ∏ i : Fin K, if i ≠ j then (1 : ℝ) / ((c i).totient : ℝ) ^ 2 else 1) ≤ 2 := by
    rw [← Finset.prod_univ_sum (t := fun i : Fin K => if i ≠ j then CoordSqf R W else {1})
      (f := fun (i : Fin K) (x : ℕ) => if i ≠ j then (1 : ℝ) / (x.totient : ℝ) ^ 2 else 1)]
    have hprod : (∏ i : Fin K, ∑ x ∈ (if i ≠ j then CoordSqf R W else {1}),
          if i ≠ j then (1 : ℝ) / (x.totient : ℝ) ^ 2 else 1) ≤ Real.exp ((K : ℝ) * (2 / (D : ℝ))) := by
      refine (prod_le_prod_nonneg (g := fun _ : Fin K => Real.exp (2 / (D : ℝ))) (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) fun i _ => ?_).trans_eq ?_
      · by_cases hij : i = j
        · subst hij; simp only [ne_eq, not_true_eq_false, ↓reduceIte, Finset.sum_singleton]
          exact Real.one_le_exp (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg (α := ℝ) D))
        · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
          exact sum_inv_totient_sq_le D R hD4
      · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
    have harg : (K : ℝ) * (2 / (D : ℝ)) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ hDpos (by norm_num)]
      have : (4 : ℝ) * (K : ℝ) ≤ (D : ℝ) := by exact_mod_cast hKD
      linarith
    have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
      rw [Real.exp_neg] at h
      have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      have h1 := mul_le_mul_of_nonneg_right h hpos.le
      rw [inv_mul_cancel₀ hpos.ne'] at h1
      linarith
    exact hprod.trans ((Real.exp_le_exp.mpr harg).trans hexp)
  have _ := hR
  calc
    _ ≤ 1 * ((∑ c ∈ CBox, ∏ i : Fin K, if i ≠ j then (1 : ℝ) / ((c i).totient : ℝ) ^ 2 else 1) * Ymarg R W j y a) :=
      mul_le_mul hpref hsum_le (abs_nonneg _) zero_le_one
    _ ≤ 2 * Ymarg R W j y a := by
      rw [one_mul]; exact mul_le_mul_of_nonneg_right hCBox_le (Ymarg_nonneg_pub j y hy_nn a)

private lemma exp_24_gt_local : (10 : ℝ) ^ 10 < Real.exp 24 := by
  have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h2 : (2.7 : ℝ) ^ 24 < (Real.exp 1) ^ 24 := pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
  rw [← Real.exp_nat_mul] at h2; norm_num at h2
  exact lt_trans (by norm_num) h2

private lemma exp_neg_le_inv_100A_local {A : ℝ} (hA : 24 ≤ A) : Real.exp (-A) ≤ 1 / (100 * A) := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by positivity) <| by
    have h := Real.sum_le_exp_of_nonneg (show 0 ≤ A by linarith) 3
    have h4 := Real.sum_le_exp_of_nonneg (show 0 ≤ A by linarith) 4
    simp [Finset.sum_range_succ, Nat.factorial] at h4
    nlinarith

set_option maxHeartbeats 1600000 in
/-- Parameter selection for `MatomakiShao2017` at sieve scale `R = floor(M ^ (1 / 1000))`. -/
lemma exists_maynard_params (m : ℕ) (hm : 2 ≤ m) (ε_dec : ℝ) (hε_dec : 0 < ε_dec) :
    ∃ (K D R0 : ℕ) (B τ ε : ℝ),
      10 ^ 12 ≤ K ∧ 10 ≤ D ∧ (230 * (K : ℝ)) ^ 10 + 100 ≤ (D : ℝ) ∧
      8 * (D : ℝ) ^ (-(9 / 10 : ℝ)) ≤ ε_dec / 2 ∧
      Nat.ceil (64 / ε) * 2 ^ (4 * K * K) ≤ D ∧
      Nat.ceil (256 / ε ^ 2) * (K * K + 1) ≤ D ∧
      100 ≤ R0 ∧ 0 < B ∧ 0 < τ ∧ τ ≤ 1 ∧ 0 < ε ∧ ε ≤ 1 / 960 ∧
      ∀ R : ℕ, R0 ≤ R →
        ∃ D_ref : ℝ, 0 < D_ref ∧
          (∀ j : Fin K,
            D_ref ≤ D2_diag R (TZPS.primorial D) j (yMaynard (TZPS.primorial D) B τ R) ∧
            (1 - ε) * D2_diag R (TZPS.primorial D) j (yMaynard (TZPS.primorial D) B τ R) ≤
              Q2 R (TZPS.primorial D) j (lambdaOfY K R (TZPS.primorial D) (yMaynard (TZPS.primorial D) B τ R))) ∧
          ((m - 1 : ℕ) : ℝ) * 1100 * Real.log (R : ℝ) *
            Q1 K R (TZPS.primorial D) (lambdaOfY K R (TZPS.primorial D) (yMaynard (TZPS.primorial D) B τ R)) ≤
          (1 / 100 : ℝ) * (K : ℝ) *
            (((TZPS.primorial D : ℝ) / ((TZPS.primorial D).totient : ℝ)) * ((1 - ε) * D_ref)) := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set A : ℝ := 400000 * (m : ℝ)
  have hA24 : (24 : ℝ) ≤ A := by dsimp [A]; linarith
  have hApos : 0 < A := by linarith
  set K : ℕ := Nat.ceil (100 * A ^ 2 * Real.exp A)
  have hexpA : (10 : ℝ) ^ 10 < Real.exp A := lt_of_lt_of_le exp_24_gt_local (Real.exp_le_exp.mpr hA24)
  have hK_ge_R : 100 * A ^ 2 * Real.exp A ≤ (K : ℝ) := Nat.le_ceil _
  have hK12 : 10 ^ 12 ≤ K := by
    have : ((10 ^ 12 : ℕ) : ℝ) ≤ (K : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  set B : ℝ := A * (K : ℝ)
  have hBpos : 0 < B := mul_pos hApos hKpos
  set τ : ℝ := (Real.exp A - 1) / B
  have h1Bτ : 1 + B * τ = Real.exp A := by dsimp [τ]; field_simp [hBpos.ne']; ring
  have hBτ1 : 1 ≤ B * τ := by linarith
  have hτ0 : 0 < τ := div_pos (by linarith) hBpos
  have hτ_le_A3 : τ ≤ 1 / (100 * A ^ 3) := by
    have hB_ge : 100 * A ^ 3 * Real.exp A ≤ B := by dsimp [B]; nlinarith
    dsimp [τ]; rw [div_le_div_iff₀ hBpos (by positivity)]; nlinarith
  have hτ1 : τ ≤ 1 := hτ_le_A3.trans (by rw [div_le_one (by positivity)]; nlinarith)
  set ε : ℝ := 1 / (40 * A)
  have hε0 : 0 < ε := by dsimp [ε]; positivity
  have hε960 : ε ≤ 1 / 960 := by dsimp [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hε1 : ε ≤ 1 / 4 := hε960.trans (by norm_num)
  set D1 : ℕ := max (Nat.ceil ((230 * (K : ℝ)) ^ 10) + 100) (Nat.ceil ((16 / ε_dec) ^ (10 / 9 : ℝ)) + 100)
  set D2 : ℕ := max (Nat.ceil (64 / ε) * 2 ^ (4 * K * K)) (Nat.ceil (256 / ε ^ 2) * (K * K + 1))
  set D : ℕ := max D1 D2
  have hD1 : D1 ≤ D := le_max_left _ _
  have hD2 : D2 ≤ D := le_max_right _ _
  have hD10 : 10 ≤ D := le_trans (by omega : 10 ≤ Nat.ceil ((230 * (K : ℝ)) ^ 10) + 100) ((le_max_left _ _).trans hD1)
  have hD_K10 : (230 * (K : ℝ)) ^ 10 + 100 ≤ (D : ℝ) := by
    have h1 : ((Nat.ceil ((230 * (K : ℝ)) ^ 10) + 100 : ℕ) : ℝ) ≤ (D : ℝ) :=
      by exact_mod_cast (le_max_left _ _).trans hD1
    push_cast at h1; linarith [Nat.le_ceil ((230 * (K : ℝ)) ^ 10)]
  have hD_eps_dec : 8 * (D : ℝ) ^ (-(9 / 10 : ℝ)) ≤ ε_dec / 2 := by
    have h1 : (16 / ε_dec) ^ (10 / 9 : ℝ) ≤ (D : ℝ) := by
      have hle : ((Nat.ceil ((16 / ε_dec) ^ (10 / 9 : ℝ)) : ℕ) : ℝ) ≤ (D : ℝ) :=
        by exact_mod_cast (Nat.le_add_right _ 100).trans ((le_max_right _ _).trans hD1)
      exact (Nat.le_ceil _).trans hle
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 9 / 10)
    rw [← Real.rpow_mul (by positivity)] at h2; norm_num at h2
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
    rw [Real.rpow_neg hDpos.le, ← div_eq_mul_inv, div_le_div_iff₀ (Real.rpow_pos_of_pos hDpos _) (by norm_num)]
    rw [div_le_iff₀ hε_dec] at h2; linarith
  have hD64 : Nat.ceil (64 / ε) * 2 ^ (4 * K * K) ≤ D := (le_max_left _ _).trans hD2
  have hD256 : Nat.ceil (256 / ε ^ 2) * (K * K + 1) ≤ D := (le_max_right _ _).trans hD2
  have hD4_Q1 : Nat.ceil (4 / ε) * 2 ^ (4 * K * K) ≤ D :=
    (Nat.mul_le_mul_right _ (Nat.ceil_mono (div_le_div_of_nonneg_right (by norm_num) hε0.le))).trans hD64
  set W := TZPS.primorial D
  have hW_pos : 1 ≤ W := primorial_pos D
  have hcW_pos : 0 < (W.totient : ℝ) / (W : ℝ) :=
    div_pos (by exact_mod_cast Nat.totient_pos.mpr hW_pos) (by exact_mod_cast hW_pos)
  set cW : ℝ := (W.totient : ℝ) / (W : ℝ)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hDR_eps2 : (256 / ε ^ 2) * ((K * K : ℕ) : ℝ) ≤ (D : ℝ) := by
    have h1 : ((Nat.ceil (256 / ε ^ 2) : ℕ) : ℝ) * ((K * K + 1 : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD256
    exact (mul_le_mul (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ (K * K)) (Nat.cast_nonneg _) (by positivity)).trans h1
  have hD_sqf : ((K * K : ℕ) : ℝ) * (2 / (D : ℝ)) ≤ ε / 8 := by
    have hm1 := mul_le_mul_of_nonneg_left hDR_eps2 (sq_nonneg ε)
    have hcan : ε ^ 2 * ((256 / ε ^ 2) * ((K * K : ℕ) : ℝ)) = 256 * ((K * K : ℕ) : ℝ) := by field_simp [hε0.ne']
    rw [hcan] at hm1
    rw [mul_div_assoc', div_le_div_iff₀ hD_pos (by norm_num)]
    nlinarith
  have hD_pf : (K : ℝ) * (2 / (D : ℝ)) ≤ (ε / 8) * (ε / 8) := by
    have hK_le_sq : (K : ℝ) ≤ ((K * K : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_self K
    have hDR_K : (256 / ε ^ 2) * (K : ℝ) ≤ (D : ℝ) :=
      (mul_le_mul_of_nonneg_left hK_le_sq (by positivity)).trans hDR_eps2
    have hm1 := mul_le_mul_of_nonneg_left hDR_K (sq_nonneg ε)
    have hcan : ε ^ 2 * ((256 / ε ^ 2) * (K : ℝ)) = 256 * (K : ℝ) := by field_simp [hε0.ne']
    rw [hcan] at hm1
    rw [mul_div_assoc', show (ε / 8) * (ε / 8) = ε ^ 2 / 64 by ring, div_le_div_iff₀ hD_pos (by norm_num)]
    linarith
  obtain ⟨R0, hR0_100, hR0_bds⟩ := exists_R0_sharp_wt_bounds hW_pos hBpos hτ0 hτ1 hBτ1 hε0 hε1
  refine ⟨K, D, R0, B, τ, ε, hK12, hD10, hD_K10, hD_eps_dec, hD64, hD256, hR0_100, hBpos, hτ0, hτ1, hε0, hε960, ?_⟩
  intro R hR
  have hR2 : 2 ≤ R := by omega
  have hR1 : 1 ≤ R := by omega
  set L : ℝ := Real.log (R : ℝ)
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  obtain ⟨hI_lo, hI_hi, hJ_lo, hJ_hi, hV_hi⟩ := hR0_bds R hR
  rw [h1Bτ] at hI_lo hI_hi hJ_lo hJ_hi
  rw [Real.log_exp] at hJ_lo hJ_hi
  have hexp_neg : 1 / Real.exp A ≤ ε / 2 := by
    have h1 := exp_neg_le_inv_100A_local hA24
    rw [Real.exp_neg, ← one_div] at h1
    exact h1.trans (by dsimp [ε]; rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
  have h1mexp : 1 / 2 ≤ 1 - 1 / Real.exp A := by linarith
  have h1me_pos : 0 < 1 - ε := by linarith only [hε960]
  have hI_pos : 0 < mI1 W B τ R := lt_of_lt_of_le (div_pos (mul_pos (mul_pos (mul_pos h1me_pos hcW_pos) hL_pos) (by linarith only [h1mexp])) hBpos) hI_lo
  have hJI_ratio : mJ1 W B τ R / mI1 W B τ R ≤ A + 1 / 10 := by
    rw [div_le_iff₀ hI_pos]
    have hcoef : (1 + ε) ≤ (1 - ε) * (1 - ε / 2) * (1 + 4 * ε) := by nlinarith only [hε0, hε960, sq_nonneg ε]
    have hA4 : (1 + 4 * ε) * A = A + 1 / 10 := by dsimp [ε]; field_simp [hApos.ne']; ring
    have h1 : (1 + ε) * A ≤ (A + 1 / 10) * ((1 - ε) * (1 - 1 / Real.exp A)) := by
      have h2 := mul_le_mul_of_nonneg_left (show 1 - ε / 2 ≤ 1 - 1 / Real.exp A by linarith) h1me_pos.le
      have h3 := mul_le_mul_of_nonneg_right (hcoef.trans (mul_le_mul_of_nonneg_right h2 (by positivity))) hApos.le
      have h4 : (1 - ε) * (1 - 1 / Real.exp A) * (1 + 4 * ε) * A = (A + 1 / 10) * ((1 - ε) * (1 - 1 / Real.exp A)) := by
        rw [mul_assoc, hA4, mul_comm]
      exact h3.trans_eq h4
    have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg (mul_nonneg hcW_pos.le hL_pos.le) hBpos.le)
    have h3 := mul_le_mul_of_nonneg_left hI_lo (show 0 ≤ A + 1 / 10 by linarith)
    have he1 : cW * L / B * ((1 + ε) * A) = (1 + ε) * cW * L * A / B := by ring
    have he2 : cW * L / B * ((A + 1 / 10) * ((1 - ε) * (1 - 1 / Real.exp A))) =
        (A + 1 / 10) * ((1 - ε) * cW * L * (1 - 1 / Real.exp A) / B) := by ring
    linarith only [hJ_hi, h2, h3, he1, he2]
  have hgap_ge : 4 / (5 * A) ≤ 1 - τ - ((K - 1 : ℕ) : ℝ) * (mM1 W B τ R / mI1 W B τ R) := by
    have hM_eq := mM1_eq (W := W) (τ := τ) hBpos hR2
    have hM_nn : 0 ≤ mM1 W B τ R / mI1 W B τ R := div_nonneg (Finset.sum_nonneg fun d hd => by
      have : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp hd).1); positivity) hI_pos.le
    have h1 : ((K - 1 : ℕ) : ℝ) * (mM1 W B τ R / mI1 W B τ R) ≤ (K : ℝ) * (mM1 W B τ R / mI1 W B τ R) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le K 1) hM_nn
    have h2 : (K : ℝ) * (mM1 W B τ R / mI1 W B τ R) = (mJ1 W B τ R / mI1 W B τ R - 1) / A := by
      have hB_ne : B ≠ 0 := hBpos.ne'
      have hI_ne : mI1 W B τ R ≠ 0 := hI_pos.ne'
      have hA_ne : A ≠ 0 := hApos.ne'
      have hK_ne : (K : ℝ) ≠ 0 := hKpos.ne'
      rw [hM_eq]; have hBA : B = A * (K : ℝ) := rfl; field_simp [hB_ne, hA_ne, hK_ne, hI_ne]; generalize mJ1 W B τ R = Jv; generalize mI1 W B τ R = Iv; rw [hBA]; ring
    have h3 : (mJ1 W B τ R / mI1 W B τ R - 1) / A ≤ 1 - 9 / (10 * A) := by
      have hd : mJ1 W B τ R / mI1 W B τ R - 1 ≤ A + 1 / 10 - 1 := by linarith only [hJI_ratio]
      have hdiv := div_le_div_of_nonneg_right hd hApos.le
      exact hdiv.trans_eq (by field_simp [hApos.ne']; ring)
    have hA2 : 1 ≤ A ^ 2 := by nlinarith only [hA24]
    have h10A : 10 * A ≤ 100 * A ^ 3 := by nlinarith only [hA24, hA2]
    have hτ_s : τ ≤ 1 / (10 * A) := hτ_le_A3.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) h10A)
    have hdiff : 1 - 1 / (10 * A) - (1 - 9 / (10 * A)) = 4 / (5 * A) := by field_simp [hApos.ne']; ring
    linarith only [h1, h2, h3, hτ_s, hdiff]
  have hcheb : ((K - 1 : ℕ) : ℝ) * (mV1 W B τ R / mI1 W B τ R) ≤
      (ε / 8) * (1 - τ - ((K - 1 : ℕ) : ℝ) * (mM1 W B τ R / mI1 W B τ R)) ^ 2 := by
    have hV_nn : 0 ≤ mV1 W B τ R := Finset.sum_nonneg fun _ _ => div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Nat.cast_nonneg _)
    have hVI : mV1 W B τ R / mI1 W B τ R ≤ 3 * τ / B := by
      rw [div_le_iff₀ hI_pos]
      have h1 : 1 + ε ≤ 3 * ((1 - ε) * (1 - 1 / Real.exp A)) := by nlinarith only [hε960, h1mexp]
      have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg (mul_nonneg (mul_nonneg hcW_pos.le hL_pos.le) hτ0.le) (sq_nonneg B))
      have h3 := mul_le_mul_of_nonneg_left hI_lo (show 0 ≤ 3 * τ / B by positivity)
      have hre1 : cW * L * τ / B ^ 2 * (1 + ε) = (1 + ε) * cW * L * τ / B ^ 2 := by ring
      have hre2 : cW * L * τ / B ^ 2 * (3 * ((1 - ε) * (1 - 1 / Real.exp A))) =
          3 * τ / B * ((1 - ε) * cW * L * (1 - 1 / Real.exp A) / B) := by ring
      linarith only [hV_hi, h2, h3, hre1, hre2]
    have hlhs : ((K - 1 : ℕ) : ℝ) * (mV1 W B τ R / mI1 W B τ R) ≤ 3 / (100 * A ^ 4) := by
      have hK1_le : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K 1
      have h1 := mul_le_mul hK1_le hVI (div_nonneg hV_nn hI_pos.le) hKpos.le
      rw [show (K : ℝ) * (3 * τ / B) = 3 * τ / A from by dsimp [B]; field_simp [hApos.ne', hKpos.ne']] at h1
      exact h1.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_le_A3 (by norm_num)) hApos.le).trans_eq
        (by field_simp [hApos.ne']))
    have hrhs : 1 / (500 * A ^ 3) ≤ (ε / 8) * (1 - τ - ((K - 1 : ℕ) : ℝ) * (mM1 W B τ R / mI1 W B τ R)) ^ 2 := by
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hgap_ge 2) (by positivity : 0 ≤ ε / 8)
      rwa [show (ε / 8) * (4 / (5 * A)) ^ 2 = 1 / (500 * A ^ 3) from by dsimp [ε]; field_simp [hApos.ne']; ring] at this
    have hmid : 3 / (100 * A ^ 4) ≤ 1 / (500 * A ^ 3) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hA3_pos : 0 < 100 * A ^ 3 := by positivity
      have := mul_le_mul_of_nonneg_right (show (15 : ℝ) ≤ A by linarith only [hA24]) hA3_pos.le
      linarith only [this, show 3 * (500 * A ^ 3) = 15 * (100 * A ^ 3) by ring, show 1 * (100 * A ^ 4) = A * (100 * A ^ 3) by ring]
    exact hlhs.trans (hmid.trans hrhs)
  set D_ref : ℝ := (1 - ε) * (mJ1 W B τ R) ^ 2 * (mI1 W B τ R) ^ (K - 1)
  have hJ_pos : 0 < mJ1 W B τ R := lt_of_lt_of_le (by positivity) hJ_lo
  refine ⟨D_ref, by positivity, fun j => ?_, ?_⟩
  · refine ⟨D2_diag_yMaynard_lower hBpos.le hτ0.le hτ1 hR2 (by omega) hε0 hε1 hD_sqf hD_pf hI_pos
      (lt_of_lt_of_le (by positivity) hgap_ge) hcheb j, ?_⟩
    exact Q2_lower_eps hR1 hε0 hε1 hD64 j (yMaynard W B τ R) (fun _ hr => yMaynard_supp hr)
      (yMaynard_nonneg hBpos.le hR2) (yMaynard_dec hBpos.le hR2)
  · have hQ1 := (Q1_upper_eps hR1 hε0 hε1 hD4_Q1 (yMaynard W B τ R)
      (fun r hr => yMaynard_supp fun htb => hr (Finset.mem_filter.mp htb).1)
      (yMaynard_nonneg hBpos.le hR2) (yMaynard_dec hBpos.le hR2)).trans
      (mul_le_mul_of_nonneg_left (D_sqf_yMaynard_le hBpos.le hR2) (by linarith))
    have hpow : (mI1 W B τ R) ^ K = mI1 W B τ R * (mI1 W B τ R) ^ (K - 1) := by
      conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ, mul_comm]
    have hI_hi' : mI1 W B τ R ≤ (1 + ε) * cW * L / B := hI_hi.trans <|
      div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) (by linarith [div_pos one_pos (Real.exp_pos A)])) hBpos.le
    have hJ_sq : ((1 - ε) * cW * L * A / B) ^ 2 ≤ (mJ1 W B τ R) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hJ_lo 2
    have h1me_sq : (1 / 2 : ℝ) ≤ (1 - ε) ^ 4 := by
      have h1 : (9 / 10 : ℝ) ≤ (1 - ε) ^ 2 := by nlinarith only [hε0, hε960]
      nlinarith only [h1]
    have hm1_le : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
    have hcore : ((m - 1 : ℕ) : ℝ) * 1100 * L * ((1 + ε) * mI1 W B τ R) ≤
        (1 / 100 : ℝ) * (K : ℝ) * ((1 / cW) * ((1 - ε) ^ 2 * (mJ1 W B τ R) ^ 2)) := by
      have hl : ((m - 1 : ℕ) : ℝ) * 1100 * L * ((1 + ε) * mI1 W B τ R) ≤
          (m : ℝ) * 1100 * (1 + ε) ^ 2 * cW * L ^ 2 / B := by
        have h := mul_le_mul_of_nonneg_left hI_hi' (show 0 ≤ ((m - 1 : ℕ) : ℝ) * 1100 * L * (1 + ε) by positivity)
        have h2 := mul_le_mul_of_nonneg_right hm1_le (show 0 ≤ 1100 * (1 + ε) ^ 2 * cW * L ^ 2 / B by positivity)
        linarith only [h, h2, show ((m - 1 : ℕ) : ℝ) * 1100 * L * ((1 + ε) * mI1 W B τ R) =
          ((m - 1 : ℕ) : ℝ) * 1100 * L * (1 + ε) * mI1 W B τ R by ring,
          show ((m - 1 : ℕ) : ℝ) * 1100 * L * (1 + ε) * ((1 + ε) * cW * L / B) =
          ((m - 1 : ℕ) : ℝ) * (1100 * (1 + ε) ^ 2 * cW * L ^ 2 / B) by ring,
          show (m : ℝ) * (1100 * (1 + ε) ^ 2 * cW * L ^ 2 / B) =
          (m : ℝ) * 1100 * (1 + ε) ^ 2 * cW * L ^ 2 / B by ring]
      have hr : (1 / 100 : ℝ) * (1 - ε) ^ 4 * A * cW * L ^ 2 / B ≤
          (1 / 100 : ℝ) * (K : ℝ) * ((1 / cW) * ((1 - ε) ^ 2 * (mJ1 W B τ R) ^ 2)) := by
        have h := mul_le_mul_of_nonneg_left hJ_sq (show 0 ≤ (1 / 100 : ℝ) * (K : ℝ) * ((1 / cW) * (1 - ε) ^ 2) by positivity)
        refine (h.trans_eq (by ring)).trans_eq' ?_
        dsimp [B]; field_simp [hcW_pos.ne', hApos.ne', hKpos.ne']
      have hmid : (m : ℝ) * 1100 * (1 + ε) ^ 2 ≤ (1 / 100 : ℝ) * (1 - ε) ^ 4 * A := by
        have h1pe : (1 + ε) ^ 2 ≤ 11 / 10 := by nlinarith only [hε0, hε960]
        dsimp [A]; nlinarith only [hmR, h1pe, h1me_sq]
      have hstep : ((m : ℝ) * 1100 * (1 + ε) ^ 2) * (cW * L ^ 2) / B ≤ ((1 / 100 : ℝ) * (1 - ε) ^ 4 * A) * (cW * L ^ 2) / B :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hmid (by positivity : 0 ≤ cW * L ^ 2)) hBpos.le
      exact hl.trans ((hstep.trans_eq (by ring)).trans_eq' (by ring) |>.trans hr)
    have hW_inv : (TZPS.primorial D : ℝ) / ((TZPS.primorial D).totient : ℝ) = 1 / cW := by dsimp [cW, W]; rw [one_div_div]
    calc
      ((m - 1 : ℕ) : ℝ) * 1100 * L * Q1 K R W (lambdaOfY K R W (yMaynard W B τ R))
          ≤ ((m - 1 : ℕ) : ℝ) * 1100 * L * ((1 + ε) * (mI1 W B τ R) ^ K) :=
            mul_le_mul_of_nonneg_left hQ1 (by positivity)
      _ = (((m - 1 : ℕ) : ℝ) * 1100 * L * ((1 + ε) * mI1 W B τ R)) * (mI1 W B τ R) ^ (K - 1) := by
            rw [hpow]; ring
      _ ≤ ((1 / 100 : ℝ) * (K : ℝ) * ((1 / cW) * ((1 - ε) ^ 2 * (mJ1 W B τ R) ^ 2))) * (mI1 W B τ R) ^ (K - 1) :=
            mul_le_mul_of_nonneg_right hcore (by positivity)
      _ = (1 / 100 : ℝ) * (K : ℝ) * ((TZPS.primorial D : ℝ) / ((TZPS.primorial D).totient : ℝ) * ((1 - ε) * D_ref)) := by
            rw [hW_inv]; dsimp [D_ref]; ring

end

end MatomakiShao2017
