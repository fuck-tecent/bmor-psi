import Mathlib
import Conjectures.Goldbach.Iwaniec1980WellFactorableSimplexPartition
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.RosserUpperDensity
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.WholeRosser
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.FullDensity
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.PresievedRosser
import Conjectures.Goldbach.Dyadic2kLitRiNarrowStripSieve.RI.RosserProfiles

/-!
Well-factorable prime distribution level transfer to prime-pair upper bounds
via a presieved Rosser-Iwaniec upper linear sieve at parameter s = 2.
-/

namespace Bfi1986WfTransfer

noncomputable section

open Filter Finset ArithmeticFunction
open scoped BigOperators Topology
open Dyadic2k.RI
open Dyadic2k.P3star (twinDefect twinFactor twinConstant twinFactor_pos twinFactor_le_one
  twinFactor_multipliable twinConstant_pos)

/-! ### Part 1: Filtered small-prime Brun upper weight -/

private theorem primeDensity_bounds {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    0 ≤ 1 / ((p : ℝ) - 1) ∧ 1 / ((p : ℝ) - 1) ≤ 1 / 2 := by
  have hp3 : 3 ≤ p := by
    by_contra! hlt
    have heq : p = 2 := by have := hp.two_le; omega
    exact (by decide : ¬ Odd (2 : ℕ)) (heq ▸ hodd)
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hpos : 0 < (p : ℝ) - 1 := by linarith
  exact ⟨one_div_nonneg.mpr hpos.le, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem exists_smallPrime_sieve_weights_coprime (h : ℕ) (e : ℝ) (he : 0 < e) :
    ∃ M : ℕ, 0 < M ∧ ∀ (z U : ℕ), 2 ≤ z → z ^ M ≤ U →
      ∃ sU : ArithmeticFunction ℝ,
        (∀ n, ¬ (Odd n ∧ n ≤ U) → sU n = 0) ∧
        (∀ n, |sU n| ≤ 1) ∧
        HasPrimeSupport ((oddPrimesUpTo z).filter (fun p => ¬ p ∣ h)) sU ∧
        (∀ m, m ≠ 0 →
          sieveSetIndicator ((oddPrimesUpTo z).filter (fun p => ¬ p ∣ h)) m ≤ divisorSum sU m) ∧
        (let V := rosserDensityProduct ((oddPrimesUpTo z).filter (fun p => ¬ p ∣ h))
         oddTotientMass U sU ≤ V * Real.exp e ∧ 0 ≤ oddTotientMass U sU) := by
  classical
  obtain ⟨C, hC, hDensity⟩ := primePresieveBlock_uniform_density
  obtain ⟨L, hL⟩ := brun_tail_arbitrarily_small C e hC he
  refine ⟨8 * (L + 1), by omega, ?_⟩
  intro z U hz hzU
  let P_all := (oddPrimesUpTo z).filter (fun p => ¬ p ∣ h)
  let P : Fin (FareyBrun.blockCount z) → Finset ℕ :=
    fun j => (primePresieveBlock z j).filter (fun p => ¬ p ∣ h)
  let r : Fin (FareyBrun.blockCount z) → ℕ := fun j => L + j.val
  let B : Fin (FareyBrun.blockCount z) → ℝ := fun j => FareyBrun.edge z j.val
  have hz1 : 1 ≤ z := by omega
  have hpr (j : Fin (FareyBrun.blockCount z)) (p : ℕ) (hp : p ∈ P j) : p.Prime ∧ Odd p :=
    (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
  have hd : Pairwise (fun i j => Disjoint (P i) (P j)) := by
    intro i j hne
    exact (primePresieveBlock_disjoint hz1 hne).mono (filter_subset ..) (filter_subset ..)
  have hcover : Finset.univ.biUnion P = P_all := by
    ext p
    simp only [mem_biUnion, mem_univ, true_and, P, P_all, mem_filter]
    constructor
    · rintro ⟨j, hj, hnd⟩
      have hcov := primePresieveBlock_cover hz
      have hmem : p ∈ oddPrimesUpTo z := hcov ▸ mem_biUnion.mpr ⟨j, mem_univ _, hj⟩
      exact ⟨hmem, hnd⟩
    · rintro ⟨hp, hnd⟩
      have hcov := primePresieveBlock_cover hz
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp (hcov.symm ▸ hp)
      exact ⟨j, hj, hnd⟩
  have hB (j : Fin (FareyBrun.blockCount z)) : 1 ≤ B j :=
    Real.one_le_exp_iff.mpr (div_nonneg (Real.log_natCast_nonneg z) (by positivity))
  have hBp (j : Fin (FareyBrun.blockCount z)) (p : ℕ) (hp : p ∈ P j) : (p : ℝ) ≤ B j :=
    (mem_filter.mp (mem_filter.mp hp).1).2.2
  have hbudget : (∏ j, B j ^ (2 * r j + 1)) ≤ (U : ℝ) := by
    calc
      _ ≤ (z : ℝ) ^ (8 * ((L : ℝ) + 1)) :=
        brun_geometric_budget z (by exact_mod_cast hz1) L (FareyBrun.blockCount z)
      _ = ((z ^ (8 * (L + 1)) : ℕ) : ℝ) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast]
        push_cast
        rfl
      _ ≤ _ := by exact_mod_cast hzU
  have hDensP (j : Fin (FareyBrun.blockCount z)) :
      (∑ p ∈ P j, 1 / ((p : ℝ) - 1)) ≤ C := by
    calc
      _ ≤ ∑ p ∈ primePresieveBlock z j, 1 / ((p : ℝ) - 1) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset ..)
          (fun p hp _ => (primeDensity_bounds
            (mem_filter.mp (mem_filter.mp hp).1).2.1
            (mem_filter.mp (mem_filter.mp hp).1).2.2).1)
      _ ≤ C := hDensity z hz j
  have hTail := hL _ P (fun p => 1 / ((p : ℝ) - 1))
    (fun j p hp => primeDensity_bounds (hpr j p hp).1 (hpr j p hp).2) hDensP
  refine ⟨brunUpperWeight P r, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    exact (brunWeights_supported P r hpr hd U B hB hBp hbudget n hn).2
  · intro n
    exact brunBlockWeight_abs_le_one P _ (fun j p hp => (hpr j p hp).1) hd n
  · intro n hn p hp
    by_contra hnot
    exact hn (brunWeights_primeSupport P r (fun j p hp => (hpr j p hp).1) hp (hcover.symm ▸ hnot)).2
  · intro m hm
    have hpt := (brunWeights_pointwise P r (fun j p hp => (hpr j p hp).1) hm).2
    have hI : (∀ j p, p ∈ P j → ¬ p ∣ m) ↔ ∀ p ∈ P_all, ¬ p ∣ m := by
      constructor
      · intro h0 p hp
        obtain ⟨j, _, hpj⟩ := mem_biUnion.mp (hcover.symm ▸ hp)
        exact h0 j p hpj
      · intro h0 j p hp
        exact h0 p (hcover ▸ mem_biUnion.mpr ⟨j, mem_univ _, hp⟩)
    unfold sieveSetIndicator
    by_cases hall : ∀ p ∈ P_all, ¬ p ∣ m
    · rw [ite_eq_left hall]
      rwa [ite_eq_left (hI.mpr hall)] at hpt
    · rw [ite_eq_right hall]
      rwa [ite_eq_right (fun x => hall (hI.mp x))] at hpt
  · have htot := brunWeights_totient_bounds P r hpr hd U B hB hBp hbudget e hTail
    have heq : (∏ j, ∏ p ∈ P j, (1 - 1 / ((p : ℝ) - 1))) = rosserDensityProduct P_all := by
      unfold rosserDensityProduct
      rw [← prod_biUnion (fun i _ j _ hne => hd hne), hcover]
    rw [heq] at htot
    have hV0 : 0 ≤ rosserDensityProduct P_all := by
      unfold rosserDensityProduct
      apply Finset.prod_nonneg
      intro p hp
      have hp' := (mem_filter.mp (mem_filter.mp hp).1).2
      have hp2 : 2 ≤ p := hp'.1.two_le
      rcases hp'.1.eq_two_or_odd with h2 | _
      · exact ((by decide : ¬ Odd (2 : ℕ)) (h2 ▸ hp'.2)).elim
      · have hp2r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
        have hle : 1 / ((p : ℝ) - 1) ≤ 1 := by
          simpa using one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 1) (by linarith : (1 : ℝ) ≤ (p : ℝ) - 1)
        linarith
    exact ⟨htot.2.1, hV0.trans htot.2.2.1⟩

/-! ### Part 2: Disjointness, boundedness, and Rosser initial-square helpers -/

theorem abs_convolution_le_bound_of_disjoint {P Q : Finset ℕ} (hPQ : Disjoint P Q)
    {f g : ArithmeticFunction ℝ} (hfP : HasPrimeSupport P f) (hgQ : HasPrimeSupport Q g)
    {Cf Cg : ℝ} (hCf : 0 ≤ Cf) (hCg : 0 ≤ Cg)
    (hfB : ∀ n, |f n| ≤ Cf) (hgB : ∀ n, |g n| ≤ Cg) (n : ℕ) :
    |(f * g) n| ≤ Cf * Cg := by
  classical
  rw [convolution_apply]
  by_cases hne : ∃ d ∈ n.divisors, f d * g (n / d) ≠ 0
  · obtain ⟨d, hd, hprod⟩ := hne
    have huniq : ∀ a ∈ n.divisors, a ≠ d → f a * g (n / a) = 0 := by
      intro a ha had
      by_contra hpa
      have hfd := left_ne_zero_of_mul hprod
      have hgd := right_ne_zero_of_mul hprod
      have hfa := left_ne_zero_of_mul hpa
      have hga := right_ne_zero_of_mul hpa
      have hdvd : d ∣ a * (n / a) := by
        rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp ha).1]
        exact (Nat.mem_divisors.mp hd).1
      have havd : a ∣ d * (n / d) := by
        rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]
        exact (Nat.mem_divisors.mp ha).1
      have hcop1 := coprime_of_disjoint_prime_support hPQ hfP hgQ hfd hga
      have hcop2 := coprime_of_disjoint_prime_support hPQ hfP hgQ hfa hgd
      have hda : d ∣ a := hcop1.dvd_of_dvd_mul_right hdvd
      have had' : a ∣ d := hcop2.dvd_of_dvd_mul_right havd
      exact had (Nat.dvd_antisymm had' hda)
    rw [sum_eq_single_of_mem d hd huniq, abs_mul]
    exact mul_le_mul (hfB d) (hgB (n / d)) (abs_nonneg _) hCf
  · push Not at hne
    rw [sum_eq_zero hne, abs_zero]
    exact mul_nonneg hCf hCg

private theorem bin_end_bounds {P : Finset ℕ} {p j : ℕ} (hp : p ∈ primeBin P j)
    (hp0 : 0 < p) : p ≤ binEnd j ∧ binEnd j ≤ 2 * p := by
  obtain ⟨_, rfl⟩ := mem_filter.mp hp
  refine ⟨(Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le, ?_⟩
  dsimp only [binEnd]
  rw [pow_succ, mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hp0.ne')

private theorem rosser_upper_prefix_square {r D : ℕ} {x : Fin r → ℕ}
    (h : tupleRosserCut D true x) (hp : ∀ i, (x i).Prime) (i : Fin r) :
    (∏ k ∈ Iio i, x k) * x i ^ 2 ≤ D := by
  classical
  by_cases hcheck : ¬ Even (i.val + 1)
  · have hi := (h.2.2 i hcheck).le
    have he : Iic i = insert i (Iio i) := by
      ext z
      simp [le_iff_lt_or_eq, or_comm, eq_comm]
    rw [he, prod_insert (by simp)] at hi
    exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (hp i).pos)).trans hi
  · have hi0 : i.val ≠ 0 := by
      intro h0
      exact hcheck (by simp [h0])
    let j : Fin r := ⟨i.val - 1, by omega⟩
    have hj : j.val + 1 = i.val := by dsimp [j]; omega
    have hnext : i.val + 1 = (j.val + 1) + 1 := by omega
    have hjcheck : ¬ Even (j.val + 1) := by
      have hev : Even (i.val + 1) := not_not.mp hcheck
      rw [hnext, Nat.even_add_one] at hev
      exact hev
    have hji : j < i := by change j.val < i.val; omega
    have hprod : Iic j = Iio i := by
      ext k
      simp only [mem_Iic, mem_Iio]
      change k.val ≤ j.val ↔ k.val < i.val
      omega
    have hh := (h.2.2 j hjcheck).le
    rw [hprod] at hh
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (h.1 hji).le 2)).trans hh

private theorem binEnd_prefix_square_bound {r D : ℕ} (P : Finset ℕ) (j : Fin r → ℕ)
    (hp : ∀ p ∈ P, p.Prime)
    {x : Fin r → ℕ} (hx : ∀ i, x i ∈ primeBin P (j i)) (hc : tupleRosserCut D true x)
    (k : Fin r) :
    (∏ i ∈ Finset.univ.filter (fun i => i < k), (binEnd (j i) : ℝ)) * (binEnd (j k) : ℝ) ^ 2 ≤
      ((2 ^ (r + 2) * D : ℕ) : ℝ) := by
  have hI : Finset.univ.filter (fun i => i < k) = Iio k := by ext i; simp
  rw [hI]
  norm_cast
  have hpr (i : Fin r) := hp _ (mem_filter.mp (hx i)).1
  have ht (i : Fin r) := (bin_end_bounds (hx i) (hpr i).pos).2
  have hrow := rosser_upper_prefix_square hc hpr k
  have hprod : (∏ i ∈ Iio k, binEnd (j i)) ≤ 2 ^ (Iio k).card * (∏ i ∈ Iio k, x i) := by
    apply (prod_le_prod (fun i (_ : i ∈ Iio k) => ht i)).trans_eq
    rw [prod_mul_distrib, prod_const]
  have hcnt : (Iio k).card ≤ r := (card_le_univ _).trans_eq (Fintype.card_fin r)
  have h1 := Nat.mul_le_mul hprod (Nat.pow_le_pow_left (ht k) 2)
  have h2 := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hcnt) hrow
  apply h1.trans
  calc
    (2 ^ (Iio k).card * ∏ i ∈ Iio k, x i) * (2 * x k) ^ 2
        = 4 * (2 ^ (Iio k).card * ((∏ i ∈ Iio k, x i) * x k ^ 2)) := by ring
    _ ≤ 4 * (2 ^ r * D) := Nat.mul_le_mul_left 4 h2
    _ = 2 ^ (r + 2) * D := by rw [pow_add]; ring

private theorem binEnd_antitone {r D : ℕ} {j : Fin r → ℕ} {P : Finset ℕ}
    {x : Fin r → ℕ} (hx : ∀ i, x i ∈ primeBin P (j i)) (hc : tupleRosserCut D true x) :
    ∀ a b : Fin r, a ≤ b → (binEnd (j b) : ℝ) ≤ (binEnd (j a) : ℝ) := by
  intro a b hab
  norm_cast
  unfold binEnd
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  apply Nat.succ_le_succ
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · rw [← (mem_filter.mp (hx b)).2, ← (mem_filter.mp (hx a)).2]
    exact Nat.log_mono_right (hc.1 hlt).le

/-! ### Part 3: Real prime-bin factor expansion and factorial norm bound -/

private def atomC (d : ℕ) (c : ℂ) : ArithmeticFunction ℂ where
  toFun n := if n = d ∧ n ≠ 0 then c else 0
  map_zero' := by simp

private def binFactorC (S : Finset ℕ) (v : ℕ → ℂ) : ArithmeticFunction ℂ :=
  ∑ p ∈ S, atomC p (v p)

private def atomR (d : ℕ) (c : ℝ) : ArithmeticFunction ℝ where
  toFun n := if n = d ∧ n ≠ 0 then c else 0
  map_zero' := by simp

private def binFactorR (S : Finset ℕ) (v : ℕ → ℝ) : ArithmeticFunction ℝ :=
  ∑ p ∈ S, atomR p (v p)

private def ofRealAF (f : ArithmeticFunction ℝ) : ArithmeticFunction ℂ where
  toFun n := (f n : ℂ)
  map_zero' := by simp

private theorem ofRealAF_apply (f : ArithmeticFunction ℝ) (n : ℕ) :
    ofRealAF f n = (f n : ℂ) := rfl

private theorem ofRealAF_one : ofRealAF 1 = 1 := by
  ext n
  by_cases hn : n = 1 <;> simp [ofRealAF, hn, ArithmeticFunction.one_apply]

private theorem ofRealAF_mul (f g : ArithmeticFunction ℝ) :
    ofRealAF (f * g) = ofRealAF f * ofRealAF g := by
  ext n
  simp only [ofRealAF_apply, convolution_apply, Complex.ofReal_sum, Complex.ofReal_mul]

private theorem ofRealAF_prod {ι : Type*} (S : Finset ι) (f : ι → ArithmeticFunction ℝ) :
    ofRealAF (∏ i ∈ S, f i) = ∏ i ∈ S, ofRealAF (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [ofRealAF_one]
  | insert i S hi ih => rw [prod_insert hi, prod_insert hi, ofRealAF_mul, ih]

private def scaleC (c : ℂ) (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ where
  toFun n := c * f n
  map_zero' := by simp

private theorem scaleC_apply (c : ℂ) (f : ArithmeticFunction ℂ) (n : ℕ) :
    scaleC c f n = c * f n := rfl

private theorem scaleC_mul (c₁ c₂ : ℂ) (f g : ArithmeticFunction ℂ) :
    scaleC c₁ f * scaleC c₂ g = scaleC (c₁ * c₂) (f * g) := by
  ext n
  simp only [scaleC_apply, convolution_apply, mul_sum]
  apply sum_congr rfl
  intro d _
  ring

private theorem scaleC_prod {ι : Type*} (S : Finset ι) (c : ι → ℂ)
    (f : ι → ArithmeticFunction ℂ) :
    (∏ i ∈ S, scaleC (c i) (f i)) = scaleC (∏ i ∈ S, c i) (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    ext n
    simp [scaleC_apply, ArithmeticFunction.one_apply]
  | insert i S hi ih =>
    rw [prod_insert hi, prod_insert hi, prod_insert hi, ih, scaleC_mul]

private theorem atomC_one : atomC 1 1 = 1 := by
  ext n
  by_cases h : n = 1 <;> simp [atomC, h]

private theorem atomC_mul {d e : ℕ} (hd : 0 < d) (he : 0 < e) (c b : ℂ) :
    atomC d c * atomC e b = atomC (d * e) (c * b) := by
  classical
  ext n
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a v => atomC d c a * atomC e b v)]
  by_cases h : n = d * e
  · subst n
    have hde := Nat.mul_pos hd he
    have hmem := Nat.mem_divisors.mpr ⟨dvd_mul_right d e, hde.ne'⟩
    rw [sum_eq_single_of_mem d hmem (fun a _ ha => by simp [atomC, ha])]
    simp [atomC, hd.ne', he.ne', hde.ne', Nat.mul_div_cancel_left _ hd]
  · apply Eq.trans _ (show (0 : ℂ) = atomC (d * e) (c * b) n by simp [atomC, h])
    apply sum_eq_zero
    intro a ha
    by_cases had : a = d
    · subst a
      have hne : n / d ≠ e := by
        intro hh
        apply h
        rw [← hh, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)]
      simp [atomC, hne]
    · simp [atomC, had]

private theorem atomC_product {ι : Type*} (I : Finset ι) (p : ι → ℕ) (c : ι → ℂ)
    (hp : ∀ i ∈ I, 0 < p i) :
    (∏ i ∈ I, atomC (p i) (c i)) = atomC (∏ i ∈ I, p i) (∏ i ∈ I, c i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [atomC_one]
  | @insert i S h ih =>
    rw [prod_insert h, prod_insert h, prod_insert h, ih (fun j hj => hp j (mem_insert_of_mem hj))]
    exact atomC_mul (hp i (mem_insert_self ..))
      (prod_pos (fun j hj => hp j (mem_insert_of_mem hj))) _ _

private theorem binFactorC_tensor {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ι → Finset ℕ)
    (v : ι → ℕ → ℂ) (hp : ∀ i, ∀ p ∈ S i, 0 < p) :
    (∏ i, binFactorC (S i) (v i)) =
      ∑ x ∈ Fintype.piFinset S, atomC (∏ i, x i) (∏ i, v i (x i)) := by
  classical
  unfold binFactorC
  rw [prod_univ_sum]
  apply sum_congr rfl
  intro x hx
  exact atomC_product univ x (fun i => v i (x i))
    (fun i _ => hp i (x i) (Fintype.mem_piFinset.mp hx i))

private theorem binFactorC_evaluation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → Finset ℕ) (c : ι → ℕ → ℂ) (hp : ∀ i, ∀ p ∈ S i, 0 < p) (d : ℕ) :
    (∏ i, binFactorC (S i) (c i)) d =
      ∑ x ∈ Fintype.piFinset S, (∏ i, c i (x i)) * (if d = ∏ i, x i then (1 : ℂ) else 0) := by
  classical
  rw [binFactorC_tensor S c hp]
  let A := fun x : ι → ℕ => atomC (∏ i, x i) (∏ i, c i (x i))
  have he (T : Finset (ι → ℕ)) : (∑ x ∈ T, A x) d = ∑ x ∈ T, A x d := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert x T hx ih => rw [sum_insert hx, sum_insert hx, add_apply, ih]
  rw [show (∑ x ∈ Fintype.piFinset S, atomC (∏ i, x i) (∏ i, c i (x i))) d =
    ∑ x ∈ Fintype.piFinset S, A x d from he _]
  apply sum_congr rfl
  intro x hx
  have hprod : 0 < ∏ i, x i := prod_pos fun i _ => hp i (x i) (Fintype.mem_piFinset.mp hx i)
  by_cases h : d = ∏ i, x i
  · simp [A, atomC, h, hprod.ne']
  · simp [A, atomC, h]

private theorem binFactorC_split_re_im (S : Finset ℕ) (v : ℕ → ℂ) :
    binFactorC S v =
      scaleC 1 (ofRealAF (binFactorR S (fun p => (v p).re))) +
        scaleC Complex.I (ofRealAF (binFactorR S (fun p => (v p).im))) := by
  ext n
  have hsumC (T : Finset ℕ) (f : ℕ → ArithmeticFunction ℂ) :
      (∑ p ∈ T, f p) n = ∑ p ∈ T, f p n := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p T hp ih => rw [sum_insert hp, sum_insert hp, add_apply, ih]
  have hsumR (T : Finset ℕ) (f : ℕ → ArithmeticFunction ℝ) :
      (∑ p ∈ T, f p) n = ∑ p ∈ T, f p n := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p T hp ih => rw [sum_insert hp, sum_insert hp, add_apply, ih]
  unfold binFactorC binFactorR
  rw [add_apply, scaleC_apply, scaleC_apply, ofRealAF_apply, ofRealAF_apply,
    hsumC, hsumR, hsumR, Complex.ofReal_sum, Complex.ofReal_sum, one_mul, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  change (if n = p ∧ n ≠ 0 then v p else 0) =
    ↑(if n = p ∧ n ≠ 0 then (v p).re else 0) +
      Complex.I * ↑(if n = p ∧ n ≠ 0 then (v p).im else 0)
  split_ifs
  · conv_lhs => rw [← Complex.re_add_im (v p)]
    ring
  · simp

private theorem prod_binFactorC_expand {r : ℕ} (S : Fin r → Finset ℕ) (v : Fin r → ℕ → ℂ) :
    (∏ i : Fin r, binFactorC (S i) (v i)) =
      ∑ t : Fin r → Bool,
        scaleC (Complex.I ^ (univ.filter (fun i => t i = true)).card)
          (ofRealAF (∏ i : Fin r, binFactorR (S i) (fun p => if t i then (v i p).im else (v i p).re))) := by
  classical
  let f (i : Fin r) (b : Bool) : ArithmeticFunction ℂ :=
    scaleC (if b then Complex.I else 1)
      (ofRealAF (binFactorR (S i) (fun p => if b then (v i p).im else (v i p).re)))
  have hsplit (i : Fin r) : binFactorC (S i) (v i) = ∑ b ∈ (univ : Finset Bool), f i b := by
    rw [Fintype.sum_bool, binFactorC_split_re_im, add_comm]
    simp [f]
  simp_rw [hsplit]
  rw [prod_univ_sum, Fintype.piFinset_univ]
  apply sum_congr rfl
  intro t _
  simp only [f]
  rw [scaleC_prod, ← ofRealAF_prod]
  congr 1
  calc
    ∏ i : Fin r, (if t i = true then Complex.I else 1)
        = (∏ i ∈ univ.filter (fun i => t i = true), Complex.I) *
            (∏ i ∈ univ.filter (fun i => ¬ (t i = true)), (1 : ℂ)) := by
          rw [← prod_filter_mul_prod_filter_not univ (fun i => t i = true)
            (fun i => if t i = true then Complex.I else 1)]
          congr 1
          · apply prod_congr rfl; intro i hi; simp [(mem_filter.mp hi).2]
          · apply prod_congr rfl; intro i hi; simp [(mem_filter.mp hi).2]
    _ = Complex.I ^ (univ.filter (fun i => t i = true)).card := by
          simp [prod_const]

private theorem binFactorR_apply (S : Finset ℕ) (v : ℕ → ℝ) (n : ℕ) :
    binFactorR S v n = if n ∈ S ∧ n ≠ 0 then v n else 0 := by
  classical
  have hsum (T : Finset ℕ) : (∑ p ∈ T, atomR p (v p)) n = ∑ p ∈ T, atomR p (v p) n := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p T hp ih => rw [sum_insert hp, sum_insert hp, add_apply, ih]
  unfold binFactorR
  rw [hsum]
  by_cases h : n ∈ S
  · rw [sum_eq_single_of_mem n h (fun a _ ha => by simp [atomR, Ne.symm ha])]
    simp [atomR, h]
  · rw [sum_eq_zero (fun a ha => by have hh : n ≠ a := fun e => h (e ▸ ha); simp [atomR, hh])]
    simp [h]

private theorem prod_binFactorR_properties {r : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {S : Fin r → Finset ℕ} (hSP : ∀ i, S i ⊆ P)
    {B : Fin r → ℕ} (hSB : ∀ i, ∀ p ∈ S i, p ≤ B i)
    (v : Fin r → ℕ → ℝ) (hv : ∀ i p, |v i p| ≤ 1)
    (T : Finset (Fin r)) :
    (∀ m, |(∏ i ∈ T, binFactorR (S i) (v i)) m| ≤ (T.card.factorial : ℝ)) ∧
    (∀ m, (∏ i ∈ T, binFactorR (S i) (v i)) m ≠ 0 →
      1 ≤ m ∧ m ≤ ∏ i ∈ T, B i ∧ m.primeFactorsList.length = T.card ∧ m.primeFactors ⊆ P) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun m => ?_, fun m hm => ?_⟩
    · by_cases hm1 : m = 1 <;> simp [hm1]
    · have hm1 : m = 1 := by
        by_contra hne
        exact hm (by simp [hne])
      subst m
      simp
  | @insert i T hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi]
    let G := ∏ j ∈ T, binFactorR (S j) (v j)
    let F := binFactorR (S i) (v i)
    have hF_prop (d : ℕ) (hd : F d ≠ 0) : d ∈ S i ∧ d.Prime ∧ d ≤ B i ∧ |F d| ≤ 1 := by
      rw [binFactorR_apply] at hd
      obtain ⟨hdS, hd0⟩ := (ite_ne_right_iff.mp hd).1
      have hpr := hP d (hSP i hdS)
      refine ⟨hdS, hpr, hSB i d hdS, ?_⟩
      rw [binFactorR_apply, ite_eq_left ⟨hdS, hd0⟩]
      exact hv i d
    have hnz : ∀ m, (F * G) m ≠ 0 →
        1 ≤ m ∧ m ≤ B i * ∏ j ∈ T, B j ∧
          m.primeFactorsList.length = T.card + 1 ∧ m.primeFactors ⊆ P := by
      intro m hm
      rw [convolution_apply] at hm
      obtain ⟨d, hd, hprod⟩ := exists_ne_zero_of_sum_ne_zero hm
      have hdm := (Nat.mem_divisors.mp hd).1
      have hm0 : m ≠ 0 := (Nat.mem_divisors.mp hd).2
      obtain ⟨_, hdP, hdB, _⟩ := hF_prop d (left_ne_zero_of_mul hprod)
      obtain ⟨hq1, hqB, hqlen, hqsub⟩ := ih.2 (m / d) (right_ne_zero_of_mul hprod)
      have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdm
      have hperm : m.primeFactorsList.Perm (d :: (m / d).primeFactorsList) := by
        conv_lhs => rw [← hmul]
        simpa [Nat.primeFactorsList_prime hdP] using
          Nat.perm_primeFactorsList_mul hdP.ne_zero (by omega : m / d ≠ 0)
      refine ⟨Nat.pos_of_ne_zero hm0, ?_, ?_, ?_⟩
      · rw [← hmul]
        exact Nat.mul_le_mul hdB hqB
      · rw [hperm.length_eq, List.length_cons, hqlen]
      · intro p hp
        have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        rw [← hmul] at hpm
        rcases hpr.dvd_mul.mp hpm with hpd | hpm'
        · have heq : p = d := (Nat.prime_dvd_prime_iff_eq hpr hdP).mp hpd
          exact heq ▸ hSP i (hF_prop d (left_ne_zero_of_mul hprod)).1
        · exact hqsub (Nat.mem_primeFactors.mpr ⟨hpr, hpm', by omega⟩)
    refine ⟨fun m => ?_, fun m hm => ?_⟩
    · by_cases hm0 : (F * G) m = 0
      · rw [hm0, abs_zero]
        positivity
      · obtain ⟨hm1, _, hmlen, _⟩ := hnz m hm0
        rw [convolution_apply]
        have hsub : (∑ d ∈ m.divisors, F d * G (m / d)) =
            ∑ d ∈ m.primeFactors, F d * G (m / d) := by
          symm
          apply sum_subset
          · intro d hd
            exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hd, by omega⟩
          · intro d _ hnot
            by_cases hFd : F d = 0
            · simp [hFd]
            · obtain ⟨_, hdP, _, _⟩ := hF_prop d hFd
              exfalso
              exact hnot (Nat.mem_primeFactors.mpr ⟨hdP, Nat.dvd_of_mem_divisors ‹_›, by omega⟩)
        rw [hsub]
        calc
          |∑ d ∈ m.primeFactors, F d * G (m / d)|
              ≤ ∑ d ∈ m.primeFactors, |F d * G (m / d)| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _d ∈ m.primeFactors, (1 : ℝ) * (T.card.factorial : ℝ) := by
            apply sum_le_sum
            intro d _
            rw [abs_mul]
            by_cases hFd : F d = 0
            · simp [hFd]
            · exact mul_le_mul (hF_prop d hFd).2.2.2 (ih.1 (m / d)) (abs_nonneg _) (by positivity)
          _ = (m.primeFactors.card : ℝ) * (T.card.factorial : ℝ) := by
            simp [sum_const, nsmul_eq_mul]
          _ ≤ ((T.card + 1 : ℕ) : ℝ) * (T.card.factorial : ℝ) := by
            gcongr
            have hsub_list : m.primeFactors ⊆ m.primeFactorsList.toFinset := by
              intro p hp
              rw [List.mem_toFinset, Nat.mem_primeFactorsList (by omega)]
              exact ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩
            have hcard : m.primeFactors.card ≤ m.primeFactorsList.length :=
              (Finset.card_le_card hsub_list).trans (List.toFinset_card_le m.primeFactorsList)
            exact hcard.trans_eq hmlen
          _ = (((T.card + 1).factorial : ℕ) : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul]
    · rw [prod_insert hi]
      exact hnz m hm

/-! ### Part 4: Full Rosser expansion into well-factorable pieces -/

private theorem rosser_weight_sum_ranks {N D R : ℕ} {b : ℝ} (hb : 0 < b)
    (hN : 1 < N) (hD : D ≤ N) (hR : ⌈1 / b⌉₊ ≤ R)
    (P : Finset ℕ) (t : Bool) (hp : ∀ p ∈ P, p.Prime ∧ (N : ℝ) ^ b ≤ p) (n : ℕ) :
    rosserArithmeticWeight P D t n =
      ∑ r : Fin (R + 1), (-1 : ℝ) ^ r.val * (rosserDegreeCount P r.val D t n).re := by
  classical
  change mainRosser P D t n = _
  let main := fun r : ℕ => (-1 : ℝ) ^ r * (rosserDegreeCount P r D t n).re
  change _ = ∑ r : Fin (R + 1), main r.val
  rw [Fin.sum_univ_eq_sum_range main]
  have hpr (p : ℕ) (hp' : p ∈ P) := (hp p hp').1
  simp_rw [main, ← rosser_degree_eq_count P D _ n t hpr]
  by_cases hn : rosserPermitted P D t n
  · obtain ⟨x, hx, htx, _⟩ := permitted_tuple_exists hpr hn rfl
    have hcard := (rosser_tuple_rank_le hb hN hD (fun i => (hp _ (hx i)).2) htx).trans hR
    rw [sum_eq_single_of_mem n.primeFactors.card (mem_range.mpr (by omega))]
    · simp
    · exact fun r _ hr => ite_eq_right (fun he => hr he.symm)
  · rw [rosser_signed_indicator, ite_eq_right hn]
    simp

private theorem gridModulus_le_cube {X r : ℕ} (hX : 2 ≤ X) :
    (rosserGridModulus X r : ℝ) ≤ ((r + 5 : ℝ) ^ 3) * (X : ℝ) ^ 3 := by
  have hXr : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  unfold rosserGridModulus rosserGridScale
  push_cast
  set a : ℝ := (r : ℝ) + 4
  set x : ℝ := (X : ℝ)
  have ha : 4 ≤ a := by linarith
  have h1 : x ^ 2 + x ≤ x ^ 3 := by
    have : 0 ≤ (x - 2) * (x ^ 2 + x + 1) + 2 := by nlinarith [sq_nonneg x]
    linarith
  have h2 : 2 * x + 4 ≤ x ^ 3 := by
    have : 0 ≤ (x - 2) * (x ^ 2 + 2 * x + 2) := by nlinarith [sq_nonneg x]
    linarith
  have h3 : 2 ≤ x ^ 3 := by linarith
  have h4 : 3 * a ^ 2 * (x ^ 2 + x) ≤ 3 * a ^ 2 * x ^ 3 := by nlinarith [sq_nonneg a]
  have h5 : a * (2 * x + 4) ≤ a * x ^ 3 := by nlinarith
  have h6 : 0 ≤ a ^ 3 * x ^ 3 := by positivity
  have h7 : 0 ≤ 2 * a * x ^ 3 := by positivity
  have hL : a * (3 * (a * (x + 1) * x + 1) + 2 * x + 1) + 2 =
      3 * a ^ 2 * (x ^ 2 + x) + a * (2 * x + 4) + 2 := by ring
  have hR : ((r : ℝ) + 5) ^ 3 * x ^ 3 =
      a ^ 3 * x ^ 3 + 3 * a ^ 2 * x ^ 3 + 3 * a * x ^ 3 + x ^ 3 := by
    have ha1 : (r : ℝ) + 5 = a + 1 := by ring
    rw [ha1]; ring
  linarith

theorem rosser_remainder_bound_from_wf
    {θ : ℝ} {h : ℕ} (hh : 1 ≤ h)
    {η₀ η₁ : ℝ} (hη₀ : 0 < η₀)
    {R : ℕ} (hR : ⌈1 / η₀⌉₊ ≤ R)
    (C_eq : ℝ) (hCeq : 0 < C_eq)
    (X : ℕ) (hX3 : 3 ≤ X) (hXR : R + 5 ≤ X)
    (Q : ℝ) (hQ1 : 1 ≤ Q) (hQX : Q ≤ (X : ℝ))
    (u D' : ℕ) (hD'2 : 2 ≤ D') (hD'X : D' ≤ X)
    (hu1 : 1 ≤ u) (hu2 : (u : ℝ) ^ 2 ≤ Q)
    (hlevel : (u : ℝ) * (2 : ℝ) ^ (R + 2) * (D' : ℝ) ≤ Q)
    (P_small P_large : Finset ℕ) (hDisj : Disjoint P_small P_large)
    (hPlarge : ∀ p ∈ P_large, p.Prime ∧ (X : ℝ) ^ η₀ ≤ (p : ℝ) ∧ p ≤ X)
    (sU : ArithmeticFunction ℝ)
    (hsUsupp : ∀ n, ¬ (Odd n ∧ n ≤ u) → sU n = 0)
    (hsU1 : ∀ n, |sU n| ≤ 1)
    (hsUP : HasPrimeSupport P_small sU)
    (H_wf_at : ∀ lam : ℕ → ℝ,
      (∀ q : ℕ, (q = 0 ∨ Q < (q : ℝ)) → lam q = 0) →
      (∀ (Q₁ Q₂ : ℝ), 1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ = Q →
        ∃ (γ₁ γ₂ : ℕ → ℝ),
          (∀ d : ℕ, |γ₁ d| ≤ 1 ∧ ((d = 0 ∨ Q₁ < (d : ℝ)) → γ₁ d = 0)) ∧
          (∀ d : ℕ, |γ₂ d| ≤ 1 ∧ ((d = 0 ∨ Q₂ < (d : ℝ)) → γ₂ d = 0)) ∧
          (∀ q : ℕ, 1 ≤ q → lam q = ∑ d ∈ q.divisors, γ₁ d * γ₂ (q / d))) →
      |∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (2 * h)),
        lam q *
          ((∑ n ∈ (Finset.Icc 1 ⌊(X : ℝ)⌋₊).filter
              (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) + (2 * (h : ℤ))))),
              ArithmeticFunction.vonMangoldt n) -
           (1 / (Nat.totient q : ℝ)) *
             (∑ n ∈ (Finset.Icc 1 ⌊(X : ℝ)⌋₊).filter (fun n : ℕ => Nat.Coprime n q),
               ArithmeticFunction.vonMangoldt n))| ≤
        C_eq * (X : ℝ) / ((Real.log (X : ℝ)) ^ ((R ^ 2 + 2 * R + 5 : ℕ) : ℝ))) :
    let W_tot := presievedUpper sU (rosserArithmeticWeight P_large D' true)
    |∑ q ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (2 * h)),
      W_tot q *
        ((∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => q ∣ n + 2 * h),
            ArithmeticFunction.vonMangoldt n) -
         (1 / (Nat.totient q : ℝ)) *
           (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n q),
             ArithmeticFunction.vonMangoldt n))| ≤
      ((R + 1 : ℝ) * (R.factorial : ℝ) ^ 2 * (2 : ℝ) ^ R * 3 ^ R *
        (15 : ℝ) ^ (1 + R + R ^ 2)) *
        (C_eq * (X : ℝ) / (Real.log (X : ℝ)) ^ 4) := by
  classical
  intro W_tot
  let Qset := (Finset.Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => Nat.Coprime q (2 * h))
  let err (q : ℕ) : ℝ :=
    (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => q ∣ n + 2 * h),
      ArithmeticFunction.vonMangoldt n) -
    (1 / (Nat.totient q : ℝ)) *
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n q),
        ArithmeticFunction.vonMangoldt n)
  have herr_eq (q : ℕ) :
      err q =
        (∑ n ∈ (Finset.Icc 1 ⌊(X : ℝ)⌋₊).filter
            (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) + (2 * (h : ℤ))))),
            ArithmeticFunction.vonMangoldt n) -
        (1 / (Nat.totient q : ℝ)) *
          (∑ n ∈ (Finset.Icc 1 ⌊(X : ℝ)⌋₊).filter (fun n : ℕ => Nat.Coprime n q),
            ArithmeticFunction.vonMangoldt n) := by
    dsimp only [err]
    rw [Nat.floor_natCast]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext n
    simp only [mem_filter]
    constructor
    · rintro ⟨hn, hd⟩
      refine ⟨hn, ?_⟩
      exact_mod_cast hd
    · rintro ⟨hn, hd⟩
      refine ⟨hn, ?_⟩
      exact_mod_cast hd
  have hX1 : 1 < X := by omega
  have hgrid (r : Fin (R + 1)) :=
    rosser_grid_size (N := X) (D := D') (r := r.val) hX1 hD'2 hD'X true
  have hcut_ex (r : Fin (R + 1)) :=
    multiple_box_cuts (q := rosserGridModulus X r.val)
      (ι := Fin r.val) (rowCutoff X D' (rosserGridScale X r.val)) (hgrid r).1
  let W_cut (r : Fin (R + 1)) := (hcut_ex r).choose
  have hW_norm (r : Fin (R + 1)) := (hcut_ex r).choose_spec.1
  have hW_rep (r : Fin (R + 1)) := (hcut_ex r).choose_spec.2
  let v_coord (r : Fin (R + 1)) := rowCoordinate (r := r.val) X (rosserGridScale X r.val) true
  let C_phase (r : Fin (R + 1)) (a : RosserRow r.val → ZMod (rosserGridModulus X r.val))
      (i : Fin r.val) (p : ℕ) : ℂ :=
    ∏ k : RosserRow r.val, boxPhase (a k) (v_coord r k i p)
  let realF (r : Fin (R + 1)) (j : Fin r.val → ℕ)
      (a : RosserRow r.val → ZMod (rosserGridModulus X r.val))
      (t : Fin r.val → Bool) (i : Fin r.val) : ArithmeticFunction ℝ :=
    binFactorR (primeBin P_large (j i))
      (fun p => if t i then (C_phase r a i p).im else (C_phase r a i p).re)
  let lam (r : Fin (R + 1)) (j : Fin r.val → ℕ)
      (a : RosserRow r.val → ZMod (rosserGridModulus X r.val))
      (t : Fin r.val → Bool) : ℕ → ℝ :=
    fun q => (sU * ∏ i : Fin r.val, realF r j a t i) q / ((R.factorial : ℝ) ^ 2)
  let coeff (r : Fin (R + 1))
      (a : RosserRow r.val → ZMod (rosserGridModulus X r.val))
      (t : Fin r.val → Bool) : ℝ :=
    (-1 : ℝ) ^ r.val * ((R.factorial : ℝ) ^ 2) *
      (W_cut r a * Complex.I ^ (univ.filter (fun i : Fin r.val => t i = true)).card).re
  have hW_expand (q : ℕ) :
      W_tot q =
        ∑ r : Fin (R + 1),
          ∑ j ∈ boxProfiles P_large X r.val D' true,
            ∑ a : RosserRow r.val → ZMod (rosserGridModulus X r.val),
              ∑ t : Fin r.val → Bool,
                coeff r a t * lam r j a t q := by
    let Rwt := rosserArithmeticWeight P_large D' true
    have hRwt (m : ℕ) :
        Rwt m =
          ∑ r : Fin (R + 1),
            ∑ j ∈ boxProfiles P_large X r.val D' true,
              ∑ a : RosserRow r.val → ZMod (rosserGridModulus X r.val),
                ∑ t : Fin r.val → Bool,
                  ((-1 : ℝ) ^ r.val *
                    (W_cut r a * Complex.I ^ (univ.filter (fun i : Fin r.val => t i = true)).card).re) *
                    (∏ i : Fin r.val, realF r j a t i) m := by
      rw [show Rwt m = rosserArithmeticWeight P_large D' true m from rfl]
      rw [rosser_weight_sum_ranks hη₀ hX1 hD'X hR P_large true (fun p hp => ⟨(hPlarge p hp).1, (hPlarge p hp).2.1⟩) m]
      apply sum_congr rfl
      intro r _
      rw [rosserDegreeCount, rosser_group_by_bins P_large X r.val D' m true (fun p hp => (hPlarge p hp).2.2)]
      rw [Complex.re_sum, mul_sum]
      apply sum_congr rfl
      intro j _
      rw [rosserBoxCount_eq_mask true P_large j hD'2 hD'X (fun p hp => ⟨(hPlarge p hp).1, (hPlarge p hp).2.2⟩) m]
      have hmask_m :
          maskedPrimeBox (fun i => primeBin P_large (j i))
            (rowCutoff X D' (rosserGridScale X r.val)) (v_coord r) m =
          ∑ a, W_cut r a * (∏ i : Fin r.val, binFactorC (primeBin P_large (j i)) (C_phase r a i)) m := by
        unfold maskedPrimeBox
        calc
          _ = ∑ x ∈ Fintype.piFinset (fun i => primeBin P_large (j i)),
              (∑ a, W_cut r a * ∏ i, C_phase r a i (x i)) *
                (if m = ∏ i, x i then (1 : ℂ) else 0) := by
            apply sum_congr rfl
            intro x hx
            have hv := (hgrid r).2 x (fun i =>
              let hp := hPlarge (x i) (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1
              ⟨hp.1.pos, hp.2.2⟩)
            rw [hW_rep r (fun k i => v_coord r k i (x i)) hv]
          _ = _ := by
            simp_rw [binFactorC_evaluation (fun i => primeBin P_large (j i)) (C_phase r _)
              (fun i p hp => (hPlarge p (mem_filter.mp hp).1).1.pos) m]
            simp only [sum_mul, mul_sum, mul_assoc]
            rw [sum_comm]
      rw [hmask_m, Complex.re_sum, mul_sum]
      apply sum_congr rfl
      intro a _
      rw [prod_binFactorC_expand]
      have hsumC (T : Finset (Fin r.val → Bool)) (f : (Fin r.val → Bool) → ArithmeticFunction ℂ) :
          (∑ t ∈ T, f t) m = ∑ t ∈ T, f t m := by
        induction T using Finset.induction_on with
        | empty => simp
        | @insert t T ht ih => rw [sum_insert ht, sum_insert ht, add_apply, ih]
      rw [hsumC, mul_sum, Complex.re_sum, mul_sum]
      apply sum_congr rfl
      intro t _
      simp only [scaleC_apply, ofRealAF_apply]
      have hre : (W_cut r a * (Complex.I ^ (univ.filter (fun i : Fin r.val => t i = true)).card *
          ((∏ i : Fin r.val, realF r j a t i) m : ℂ))).re =
          (W_cut r a * Complex.I ^ (univ.filter (fun i : Fin r.val => t i = true)).card).re *
            (∏ i : Fin r.val, realF r j a t i) m := by
        rw [← mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rw [hre]
      ring
    change (sU * Rwt) q = _
    rw [convolution_apply]
    simp_rw [hRwt, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    have hfac : ((R.factorial : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero R))
    calc
      ∑ d ∈ q.divisors, sU d * (((-1 : ℝ) ^ r.val *
          (W_cut r a * Complex.I ^ (univ.filter (fun i : Fin r.val => t i = true)).card).re) *
            (∏ i : Fin r.val, realF r j a t i) (q / d))
          = ((-1 : ℝ) ^ r.val *
              (W_cut r a * Complex.I ^ (univ.filter (fun i : Fin r.val => t i = true)).card).re) *
                (∑ d ∈ q.divisors, sU d * (∏ i : Fin r.val, realF r j a t i) (q / d)) := by
            rw [mul_sum]
            apply sum_congr rfl
            intro d _
            ring
      _ = coeff r a t * lam r j a t q := by
            rw [← convolution_apply]
            dsimp only [coeff, lam]
            field_simp [hfac]
  have hlam_bound (r : Fin (R + 1)) (j : Fin r.val → ℕ)
      (hj : j ∈ boxProfiles P_large X r.val D' true)
      (a : RosserRow r.val → ZMod (rosserGridModulus X r.val)) (t : Fin r.val → Bool) :
      |∑ q ∈ Qset, lam r j a t q * err q| ≤
        C_eq * (X : ℝ) / ((Real.log (X : ℝ)) ^ ((R ^ 2 + 2 * R + 5 : ℕ) : ℝ)) := by
    have hC_norm (i : Fin r.val) (p : ℕ) : ‖C_phase r a i p‖ = 1 := by
      unfold C_phase
      rw [norm_prod]
      exact prod_eq_one (fun k _ => by simp [boxPhase, ZMod.stdAddChar_apply])
    have hv_abs (i : Fin r.val) (p : ℕ) :
        |(if t i then (C_phase r a i p).im else (C_phase r a i p).re)| ≤ 1 := by
      split_ifs
      · exact (Complex.abs_im_le_norm _).trans_eq (hC_norm i p)
      · exact (Complex.abs_re_le_norm _).trans_eq (hC_norm i p)
    have hbin_sub (i : Fin r.val) : primeBin P_large (j i) ⊆ P_large := filter_subset ..
    have hbin_le (i : Fin r.val) (p : ℕ) (hp : p ∈ primeBin P_large (j i)) : p ≤ binEnd (j i) :=
      (bin_end_bounds hp (hPlarge p (hbin_sub i hp)).1.pos).1
    have hprod_prop (T : Finset (Fin r.val)) :=
      prod_binFactorR_properties (fun p hp => (hPlarge p hp).1) hbin_sub hbin_le
        (fun i p => if t i then (C_phase r a i p).im else (C_phase r a i p).re) hv_abs T
    have hsupp_lam : ∀ q : ℕ, (q = 0 ∨ Q < (q : ℝ)) → lam r j a t q = 0 := by
      intro q hq
      dsimp only [lam]
      suffices h0 : (sU * ∏ i : Fin r.val, realF r j a t i) q = 0 by simp [h0]
      by_cases hq0 : q = 0
      · subst q; simp
      · have hQq : Q < (q : ℝ) := hq.resolve_left hq0
        rw [convolution_apply]
        apply sum_eq_zero
        intro d hd
        by_contra hnz
        have hsUd := left_ne_zero_of_mul hnz
        have hFnd := right_ne_zero_of_mul hnz
        have hdu : Odd d ∧ d ≤ u := by
          by_contra hbad
          exact hsUd (hsUsupp d hbad)
        have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero (by rintro rfl; simp at hsUd)
        obtain ⟨hqd1, hqd_le, _, _⟩ := (hprod_prop univ).2 (q / d) hFnd
        have hbox := (mem_filter.mp hj).2
        obtain ⟨x, hx, hxcut⟩ := hbox
        have hpi : (∏ i : Fin r.val, binEnd (j i)) ≤ 2 ^ r.val * D' := by
          have hx' (i : Fin r.val) := hPlarge _ (hbin_sub i (Fintype.mem_piFinset.mp hx i))
          have hle (i : Fin r.val) := (bin_end_bounds (Fintype.mem_piFinset.mp hx i) (hx' i).1.pos).2
          calc
            (∏ i : Fin r.val, binEnd (j i)) ≤ ∏ i : Fin r.val, 2 * x i :=
              prod_le_prod (fun i _ => hle i)
            _ = 2 ^ r.val * ∏ i : Fin r.val, x i := by
              rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
            _ ≤ 2 ^ r.val * D' := Nat.mul_le_mul_left _ hxcut.2.1.le
        have hqm : q = d * (q / d) := (Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1).symm
        have hqR : (q : ℝ) ≤ Q := by
          calc
            (q : ℝ) = (d : ℝ) * ((q / d : ℕ) : ℝ) := by exact_mod_cast hqm
            _ ≤ (u : ℝ) * ((2 ^ r.val * D' : ℕ) : ℝ) := by
              gcongr
              · exact_mod_cast hdu.2
              · exact_mod_cast hqd_le.trans hpi
            _ ≤ (u : ℝ) * (2 : ℝ) ^ (R + 2) * (D' : ℝ) := by
              push_cast
              rw [← mul_assoc]
              gcongr
              · norm_num
              · omega
            _ ≤ Q := hlevel
        linarith
    have hwf_lam : ∀ (Q₁ Q₂ : ℝ), 1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ = Q →
        ∃ (γ₁ γ₂ : ℕ → ℝ),
          (∀ d : ℕ, |γ₁ d| ≤ 1 ∧ ((d = 0 ∨ Q₁ < (d : ℝ)) → γ₁ d = 0)) ∧
          (∀ d : ℕ, |γ₂ d| ≤ 1 ∧ ((d = 0 ∨ Q₂ < (d : ℝ)) → γ₂ d = 0)) ∧
          (∀ q : ℕ, 1 ≤ q → lam r j a t q = ∑ d ∈ q.divisors, γ₁ d * γ₂ (q / d)) := by
      intro Q₁ Q₂ hQ₁ hQ₂ hQprod
      have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu1
      have hRfac_pos : (0 : ℝ) < (R.factorial : ℝ) := by positivity
      have hbox := (mem_filter.mp hj).2
      obtain ⟨x, hx, hxcut⟩ := hbox
      have hx_mem : ∀ i, x i ∈ primeBin P_large (j i) := Fintype.mem_piFinset.mp hx
      have hD_iw : ((2 ^ (r.val + 2) * D' : ℕ) : ℝ) ≤ Q / (u : ℝ) := by
        rw [le_div_iff₀ hu_pos]
        calc
          ((2 ^ (r.val + 2) * D' : ℕ) : ℝ) * (u : ℝ)
              = (u : ℝ) * (2 : ℝ) ^ (r.val + 2) * (D' : ℝ) := by push_cast; ring
          _ ≤ (u : ℝ) * (2 : ℝ) ^ (R + 2) * (D' : ℝ) := by
            gcongr
            · norm_num
            · omega
          _ ≤ Q := hlevel
      have hD1 : (1 : ℝ) ≤ Q / (u : ℝ) := by
        have h1 : (1 : ℝ) ≤ (2 ^ (r.val + 2) * D' : ℕ) := by
          exact_mod_cast Nat.mul_pos (pow_pos (by norm_num) _) (by omega : 0 < D')
        exact h1.trans hD_iw
      have hbin_ge1 (i : Fin r.val) : (1 : ℝ) ≤ (binEnd (j i) : ℝ) := by
        exact_mod_cast (show 1 ≤ 2 ^ (j i + 1) from Nat.one_le_pow _ 2 (by norm_num))
      have hbin_anti := binEnd_antitone hx_mem hxcut
      have hbin_pref (k : Fin r.val) :
          ((∏ i ∈ Finset.univ.filter (fun i => i < k), (binEnd (j i) : ℝ)) *
            (binEnd (j k) : ℝ) ^ 2) ≤ Q / (u : ℝ) :=
        (binEnd_prefix_square_bound P_large j (fun p hp => (hPlarge p hp).1) hx_mem hxcut k).trans hD_iw
      have hsplit_case : (u : ℝ) ≤ Q₁ ∨ (u : ℝ) ≤ Q₂ := by
        by_contra! hbad
        have h1 : Q₁ * Q₂ < (u : ℝ) * (u : ℝ) := mul_lt_mul hbad.1 (le_of_lt hbad.2) (by linarith) (by linarith)
        rw [hQprod, ← sq] at h1
        linarith
      rcases hsplit_case with huQ₁ | huQ₂
      · have hU1 : 1 ≤ Q₁ / (u : ℝ) := (one_le_div hu_pos).mpr huQ₁
        have hUV : (Q₁ / (u : ℝ)) * Q₂ = Q / (u : ℝ) := by
          rw [div_mul_eq_mul_div, hQprod]
        obtain ⟨I, hIU, hIV⟩ :=
          Conjectures.Goldbach.Iwaniec1980WellFactorableSimplexPartition
            r.val (Q / (u : ℝ)) (Q₁ / (u : ℝ)) Q₂ (fun i => (binEnd (j i) : ℝ))
            hD1 hU1 hQ₂ hUV hbin_ge1 hbin_anti (by intro k; convert hbin_pref k)
        have hIV' : (∏ i ∈ Finset.univ \ I, (binEnd (j i) : ℝ)) ≤ Q₂ := by convert hIV
        let F_I := ∏ i ∈ I, realF r j a t i
        let F_J := ∏ i ∈ Finset.univ \ I, realF r j a t i
        let γ₁ : ℕ → ℝ := fun d => (sU * F_I) d / (R.factorial : ℝ)
        let γ₂ : ℕ → ℝ := fun d => F_J d / (R.factorial : ℝ)
        have hFI := hprod_prop I
        have hFJ := hprod_prop (Finset.univ \ I)
        have hFI_fac : (I.card.factorial : ℝ) ≤ (R.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le ((card_le_univ I).trans_eq (Fintype.card_fin r.val) |>.trans (by omega))
        have hFJ_fac : ((Finset.univ \ I).card.factorial : ℝ) ≤ (R.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le ((card_le_univ _).trans_eq (Fintype.card_fin r.val) |>.trans (by omega))
        have hFI_supp : HasPrimeSupport P_large F_I := by
          intro m hm p hp
          exact (hFI.2 m hm).2.2.2 hp
        refine ⟨γ₁, γ₂, ?_, ?_, ?_⟩
        · intro d
          constructor
          · dsimp only [γ₁]
            rw [abs_div, abs_of_pos hRfac_pos, div_le_one hRfac_pos]
            have hbd := abs_convolution_le_bound_of_disjoint hDisj hsUP hFI_supp
              zero_le_one (Nat.cast_nonneg _) hsU1 hFI.1 d
            rw [one_mul] at hbd
            exact hbd.trans hFI_fac
          · intro hd
            dsimp only [γ₁]
            suffices h0 : (sU * F_I) d = 0 by simp [h0]
            rcases hd with rfl | hQ₁d
            · simp
            · rw [convolution_apply]
              apply sum_eq_zero
              intro a ha
              by_contra hnz
              have hsa := left_ne_zero_of_mul hnz
              have hfa := right_ne_zero_of_mul hnz
              have hau : Odd a ∧ a ≤ u := by by_contra hbad; exact hsa (hsUsupp a hbad)
              obtain ⟨_, hda_le, _, _⟩ := hFI.2 (d / a) hfa
              have hd_le : (d : ℝ) ≤ Q₁ := by
                have hdm : d = a * (d / a) := (Nat.mul_div_cancel' (Nat.mem_divisors.mp ha).1).symm
                calc
                  (d : ℝ) = (a : ℝ) * ((d / a : ℕ) : ℝ) := by exact_mod_cast hdm
                  _ ≤ (u : ℝ) * (∏ i ∈ I, (binEnd (j i) : ℝ)) := by
                    gcongr
                    · exact_mod_cast hau.2
                    · exact_mod_cast hda_le
                  _ ≤ (u : ℝ) * (Q₁ / (u : ℝ)) := mul_le_mul_of_nonneg_left hIU hu_pos.le
                  _ = Q₁ := mul_div_cancel₀ Q₁ hu_pos.ne'
              linarith
        · intro d
          constructor
          · dsimp only [γ₂]
            rw [abs_div, abs_of_pos hRfac_pos, div_le_one hRfac_pos]
            exact (hFJ.1 d).trans hFJ_fac
          · intro hd
            dsimp only [γ₂]
            rcases hd with rfl | hQ₂d
            · simp
            · suffices h0 : F_J d = 0 by simp [h0]
              by_contra hnz
              obtain ⟨_, hd_le, _, _⟩ := hFJ.2 d hnz
              have hdQ₂ : (d : ℝ) ≤ Q₂ := by
                calc
                  (d : ℝ) ≤ ∏ i ∈ Finset.univ \ I, (binEnd (j i) : ℝ) := by exact_mod_cast hd_le
                  _ ≤ Q₂ := hIV'
              linarith
        · intro q _
          dsimp only [lam, γ₁, γ₂]
          have hprod_eq : F_I * F_J = ∏ i : Fin r.val, realF r j a t i := by
            dsimp only [F_I, F_J]
            rw [mul_comm]
            exact prod_sdiff (subset_univ I)
          simp_rw [div_mul_div_comm]
          rw [← sum_div, ← convolution_apply, mul_assoc, hprod_eq, sq]
      · have hV1 : 1 ≤ Q₂ / (u : ℝ) := (one_le_div hu_pos).mpr huQ₂
        have hUV : Q₁ * (Q₂ / (u : ℝ)) = Q / (u : ℝ) := by
          rw [mul_div_assoc', hQprod]
        obtain ⟨I, hIU, hIV⟩ :=
          Conjectures.Goldbach.Iwaniec1980WellFactorableSimplexPartition
            r.val (Q / (u : ℝ)) Q₁ (Q₂ / (u : ℝ)) (fun i => (binEnd (j i) : ℝ))
            hD1 hQ₁ hV1 hUV hbin_ge1 hbin_anti (by intro k; convert hbin_pref k)
        have hIV' : (∏ i ∈ Finset.univ \ I, (binEnd (j i) : ℝ)) ≤ Q₂ / (u : ℝ) := by convert hIV
        let F_I := ∏ i ∈ I, realF r j a t i
        let F_J := ∏ i ∈ Finset.univ \ I, realF r j a t i
        let γ₁ : ℕ → ℝ := fun d => F_I d / (R.factorial : ℝ)
        let γ₂ : ℕ → ℝ := fun d => (sU * F_J) d / (R.factorial : ℝ)
        have hFI := hprod_prop I
        have hFJ := hprod_prop (Finset.univ \ I)
        have hFI_fac : (I.card.factorial : ℝ) ≤ (R.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le ((card_le_univ I).trans_eq (Fintype.card_fin r.val) |>.trans (by omega))
        have hFJ_fac : ((Finset.univ \ I).card.factorial : ℝ) ≤ (R.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le ((card_le_univ _).trans_eq (Fintype.card_fin r.val) |>.trans (by omega))
        have hFJ_supp : HasPrimeSupport P_large F_J := by
          intro m hm p hp
          exact (hFJ.2 m hm).2.2.2 hp
        refine ⟨γ₁, γ₂, ?_, ?_, ?_⟩
        · intro d
          constructor
          · dsimp only [γ₁]
            rw [abs_div, abs_of_pos hRfac_pos, div_le_one hRfac_pos]
            exact (hFI.1 d).trans hFI_fac
          · intro hd
            dsimp only [γ₁]
            rcases hd with rfl | hQ₁d
            · simp
            · suffices h0 : F_I d = 0 by simp [h0]
              by_contra hnz
              obtain ⟨_, hd_le, _, _⟩ := hFI.2 d hnz
              have hdQ₁ : (d : ℝ) ≤ Q₁ := by
                calc
                  (d : ℝ) ≤ ∏ i ∈ I, (binEnd (j i) : ℝ) := by exact_mod_cast hd_le
                  _ ≤ Q₁ := hIU
              linarith
        · intro d
          constructor
          · dsimp only [γ₂]
            rw [abs_div, abs_of_pos hRfac_pos, div_le_one hRfac_pos]
            have hbd := abs_convolution_le_bound_of_disjoint hDisj hsUP hFJ_supp
              zero_le_one (Nat.cast_nonneg _) hsU1 hFJ.1 d
            rw [one_mul] at hbd
            exact hbd.trans hFJ_fac
          · intro hd
            dsimp only [γ₂]
            suffices h0 : (sU * F_J) d = 0 by simp [h0]
            rcases hd with rfl | hQ₂d
            · simp
            · rw [convolution_apply]
              apply sum_eq_zero
              intro a ha
              by_contra hnz
              have hsa := left_ne_zero_of_mul hnz
              have hfa := right_ne_zero_of_mul hnz
              have hau : Odd a ∧ a ≤ u := by by_contra hbad; exact hsa (hsUsupp a hbad)
              obtain ⟨_, hda_le, _, _⟩ := hFJ.2 (d / a) hfa
              have hd_le : (d : ℝ) ≤ Q₂ := by
                have hdm : d = a * (d / a) := (Nat.mul_div_cancel' (Nat.mem_divisors.mp ha).1).symm
                calc
                  (d : ℝ) = (a : ℝ) * ((d / a : ℕ) : ℝ) := by exact_mod_cast hdm
                  _ ≤ (u : ℝ) * (∏ i ∈ Finset.univ \ I, (binEnd (j i) : ℝ)) := by
                    gcongr
                    · exact_mod_cast hau.2
                    · exact_mod_cast hda_le
                  _ ≤ (u : ℝ) * (Q₂ / (u : ℝ)) := mul_le_mul_of_nonneg_left hIV' hu_pos.le
                  _ = Q₂ := mul_div_cancel₀ Q₂ hu_pos.ne'
              linarith
        · intro q _
          dsimp only [lam, γ₁, γ₂]
          have hprod_eq : F_I * F_J = ∏ i : Fin r.val, realF r j a t i := by
            dsimp only [F_I, F_J]
            rw [mul_comm]
            exact prod_sdiff (subset_univ I)
          simp_rw [div_mul_div_comm]
          rw [← sum_div, ← convolution_apply, mul_left_comm F_I sU F_J, hprod_eq, sq]
    simpa only [Qset, herr_eq] using H_wf_at (lam r j a t) hsupp_lam hwf_lam
  have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by
    have hle : Real.exp 1 ≤ (X : ℝ) := by
      have h3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      exact h3.le.trans (by exact_mod_cast hX3)
    simpa using Real.log_le_log (Real.exp_pos 1) hle
  have hnatlog_le : ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ 3 * Real.log (X : ℝ) := by
    have hpow2 : (2 : ℝ) ^ Nat.log 2 X ≤ (X : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
    have hlog2 : (Nat.log 2 X : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hpow2
    have h12 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hlog_le : (Nat.log 2 X : ℝ) ≤ 2 * Real.log (X : ℝ) := by nlinarith
    push_cast
    linarith
  have hL1_cost (r : Fin (R + 1)) :
      ∑ j ∈ boxProfiles P_large X r.val D' true,
        ∑ a : RosserRow r.val → ZMod (rosserGridModulus X r.val),
          ∑ t : Fin r.val → Bool, |coeff r a t| ≤
        (R.factorial : ℝ) ^ 2 * (2 : ℝ) ^ R * 3 ^ R *
          (3 + 2 * (3 * Real.log ((R + 5 : ℝ) * (X : ℝ)))) ^ (1 + R + R ^ 2) *
          (Real.log (X : ℝ)) ^ R := by
    have hW_a (a : RosserRow r.val → ZMod (rosserGridModulus X r.val))
        (t : Fin r.val → Bool) :
        |coeff r a t| ≤ (R.factorial : ℝ) ^ 2 * ‖W_cut r a‖ := by
      dsimp only [coeff]
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (sq_nonneg _)]
      gcongr
      calc
        |(W_cut r a * Complex.I ^ (univ.filter (fun i : Fin r.val => t i = true)).card).re|
            ≤ ‖W_cut r a * Complex.I ^ (univ.filter (fun i : Fin r.val => t i = true)).card‖ :=
          Complex.abs_re_le_norm _
        _ = ‖W_cut r a‖ * ‖Complex.I‖ ^ (univ.filter (fun i : Fin r.val => t i = true)).card := by
          rw [norm_mul, norm_pow]
        _ = ‖W_cut r a‖ := by simp
    have hsum_t (a : RosserRow r.val → ZMod (rosserGridModulus X r.val)) :
        ∑ t : Fin r.val → Bool, |coeff r a t| ≤
          (2 : ℝ) ^ R * ((R.factorial : ℝ) ^ 2 * ‖W_cut r a‖) := by
      calc
        _ ≤ ∑ _t : Fin r.val → Bool, (R.factorial : ℝ) ^ 2 * ‖W_cut r a‖ :=
          sum_le_sum (fun t _ => hW_a a t)
        _ = ((2 : ℝ) ^ r.val) * ((R.factorial : ℝ) ^ 2 * ‖W_cut r a‖) := by
          simp [sum_const, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        _ ≤ (2 : ℝ) ^ R * ((R.factorial : ℝ) ^ 2 * ‖W_cut r a‖) := by
          gcongr
          · norm_num
          · omega
    have hq_log : Real.log (rosserGridModulus X r.val : ℝ) ≤
        3 * Real.log ((R + 5 : ℝ) * (X : ℝ)) := by
      have hgm := gridModulus_le_cube (X := X) (r := r.val) (by omega)
      have hgm' : (rosserGridModulus X r.val : ℝ) ≤ ((R + 5 : ℝ) * (X : ℝ)) ^ 3 := by
        calc
          _ ≤ ((r.val + 5 : ℝ) ^ 3) * (X : ℝ) ^ 3 := hgm
          _ ≤ ((R + 5 : ℝ) ^ 3) * (X : ℝ) ^ 3 := by
            gcongr
            exact_mod_cast (by omega : r.val ≤ R)
          _ = _ := by ring
      calc
        Real.log (rosserGridModulus X r.val : ℝ)
            ≤ Real.log (((R + 5 : ℝ) * (X : ℝ)) ^ 3) :=
          Real.log_le_log (by exact_mod_cast NeZero.pos (rosserGridModulus X r.val)) hgm'
        _ = 3 * Real.log ((R + 5 : ℝ) * (X : ℝ)) := by rw [Real.log_pow]; norm_num
    have hcard_row : Fintype.card (RosserRow r.val) ≤ 1 + R + R ^ 2 := by
      have hrR : r.val ≤ R := by omega
      simp only [RosserRow, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_prod]
      nlinarith
    have hlog_ge1 : (1 : ℝ) ≤ 3 + 2 * Real.log (rosserGridModulus X r.val : ℝ) := by
      have := Real.log_natCast_nonneg (rosserGridModulus X r.val)
      linarith
    have hW_tot : ∑ a, ‖W_cut r a‖ ≤
        (3 + 2 * (3 * Real.log ((R + 5 : ℝ) * (X : ℝ)))) ^ (1 + R + R ^ 2) := by
      calc
        _ ≤ (3 + 2 * Real.log (rosserGridModulus X r.val : ℝ)) ^ Fintype.card (RosserRow r.val) :=
          hW_norm r
        _ ≤ (3 + 2 * (3 * Real.log ((R + 5 : ℝ) * (X : ℝ)))) ^ Fintype.card (RosserRow r.val) :=
          pow_le_pow_left₀ (by linarith) (by linarith) _
        _ ≤ _ := pow_le_pow_right₀ (by linarith [Real.log_pos (by
          have : (1 : ℝ) < (R + 5 : ℝ) * (X : ℝ) := by nlinarith [show (3 : ℝ) ≤ X by exact_mod_cast hX3]
          exact this)]) hcard_row
    have hprof_card : ((boxProfiles P_large X r.val D' true).card : ℝ) ≤
        (3 * Real.log (X : ℝ)) ^ R := by
      have hc : (boxProfiles P_large X r.val D' true).card ≤ (Nat.log 2 X + 1) ^ r.val := by
        unfold boxProfiles
        refine (card_le_card (filter_subset ..)).trans_eq ?_
        simp [Fintype.card_piFinset, prod_const]
      calc
        ((boxProfiles P_large X r.val D' true).card : ℝ)
            ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ) ^ r.val := by exact_mod_cast hc
        _ ≤ (3 * Real.log (X : ℝ)) ^ r.val := pow_le_pow_left₀ (by positivity) hnatlog_le _
        _ ≤ (3 * Real.log (X : ℝ)) ^ R := pow_le_pow_right₀ (by linarith) (by omega)
    calc
      _ ≤ ∑ _j ∈ boxProfiles P_large X r.val D' true,
            ∑ a : RosserRow r.val → ZMod (rosserGridModulus X r.val),
              (2 : ℝ) ^ R * ((R.factorial : ℝ) ^ 2 * ‖W_cut r a‖) :=
        sum_le_sum (fun _ _ => sum_le_sum (fun a _ => hsum_t a))
      _ = ((boxProfiles P_large X r.val D' true).card : ℝ) *
            ((2 : ℝ) ^ R * (R.factorial : ℝ) ^ 2 * ∑ a, ‖W_cut r a‖) := by
        simp_rw [← mul_sum, sum_const, nsmul_eq_mul]
        ring
      _ ≤ (3 * Real.log (X : ℝ)) ^ R *
            ((2 : ℝ) ^ R * (R.factorial : ℝ) ^ 2 *
              (3 + 2 * (3 * Real.log ((R + 5 : ℝ) * (X : ℝ)))) ^ (1 + R + R ^ 2)) := by
        gcongr
      _ = (R.factorial : ℝ) ^ 2 * (2 : ℝ) ^ R * 3 ^ R *
            (3 + 2 * (3 * Real.log ((R + 5 : ℝ) * (X : ℝ)))) ^ (1 + R + R ^ 2) *
            (Real.log (X : ℝ)) ^ R := by
        rw [mul_pow]; ring
  calc
    |∑ q ∈ Qset, W_tot q * err q|
        = |∑ r : Fin (R + 1),
            ∑ j ∈ boxProfiles P_large X r.val D' true,
              ∑ a : RosserRow r.val → ZMod (rosserGridModulus X r.val),
                ∑ t : Fin r.val → Bool,
                  coeff r a t * ∑ q ∈ Qset, lam r j a t q * err q| := by
          congr 1
          simp_rw [hW_expand, sum_mul]
          rw [sum_comm]
          apply sum_congr rfl; intro r _
          rw [sum_comm]
          apply sum_congr rfl; intro j _
          rw [sum_comm]
          apply sum_congr rfl; intro a _
          rw [sum_comm]
          apply sum_congr rfl; intro t _
          rw [mul_sum]
          apply sum_congr rfl; intro q _
          ring
    _ ≤ ∑ r : Fin (R + 1),
          ∑ j ∈ boxProfiles P_large X r.val D' true,
            ∑ a : RosserRow r.val → ZMod (rosserGridModulus X r.val),
              ∑ t : Fin r.val → Bool,
                |coeff r a t| * |∑ q ∈ Qset, lam r j a t q * err q| := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
      rw [abs_mul]
    _ ≤ ∑ r : Fin (R + 1),
          ∑ j ∈ boxProfiles P_large X r.val D' true,
            ∑ a : RosserRow r.val → ZMod (rosserGridModulus X r.val),
              ∑ t : Fin r.val → Bool,
                |coeff r a t| * (C_eq * (X : ℝ) / ((Real.log (X : ℝ)) ^ ((R ^ 2 + 2 * R + 5 : ℕ) : ℝ))) := by
      apply sum_le_sum; intro r _
      apply sum_le_sum; intro j hj
      apply sum_le_sum; intro a _
      apply sum_le_sum; intro t _
      exact mul_le_mul_of_nonneg_left (hlam_bound r j hj a t) (abs_nonneg _)
    _ = (∑ r : Fin (R + 1),
          ∑ j ∈ boxProfiles P_large X r.val D' true,
            ∑ a : RosserRow r.val → ZMod (rosserGridModulus X r.val),
              ∑ t : Fin r.val → Bool, |coeff r a t|) *
          (C_eq * (X : ℝ) / ((Real.log (X : ℝ)) ^ ((R ^ 2 + 2 * R + 5 : ℕ) : ℝ))) := by
      simp_rw [← sum_mul]
    _ ≤ ((R + 1 : ℝ) * ((R.factorial : ℝ) ^ 2 * (2 : ℝ) ^ R * 3 ^ R *
          (3 + 2 * (3 * Real.log ((R + 5 : ℝ) * (X : ℝ)))) ^ (1 + R + R ^ 2) *
          (Real.log (X : ℝ)) ^ R)) *
          (C_eq * (X : ℝ) / ((Real.log (X : ℝ)) ^ ((R ^ 2 + 2 * R + 5 : ℕ) : ℝ))) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc
        _ ≤ ∑ _r : Fin (R + 1),
              ((R.factorial : ℝ) ^ 2 * (2 : ℝ) ^ R * 3 ^ R *
                (3 + 2 * (3 * Real.log ((R + 5 : ℝ) * (X : ℝ)))) ^ (1 + R + R ^ 2) *
                (Real.log (X : ℝ)) ^ R) := sum_le_sum (fun r _ => hL1_cost r)
        _ = _ := by
          simp [sum_const, Fintype.card_fin]
    _ ≤ ((R + 1 : ℝ) * (R.factorial : ℝ) ^ 2 * (2 : ℝ) ^ R * 3 ^ R *
          (15 : ℝ) ^ (1 + R + R ^ 2)) *
          (C_eq * (X : ℝ) / (Real.log (X : ℝ)) ^ 4) := by
      have hlogR5 : Real.log ((R + 5 : ℝ) * (X : ℝ)) ≤ 2 * Real.log (X : ℝ) := by
        rw [Real.log_mul (by positivity) (by positivity)]
        have hle : Real.log (R + 5 : ℝ) ≤ Real.log (X : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast hXR)
        linarith
      have hbase15 : 3 + 2 * (3 * Real.log ((R + 5 : ℝ) * (X : ℝ))) ≤ 15 * Real.log (X : ℝ) := by
        linarith
      have hpow15 : (3 + 2 * (3 * Real.log ((R + 5 : ℝ) * (X : ℝ)))) ^ (1 + R + R ^ 2) ≤
          (15 * Real.log (X : ℝ)) ^ (1 + R + R ^ 2) :=
        pow_le_pow_left₀ (by have := Real.log_pos (by nlinarith [show (3 : ℝ) ≤ X by exact_mod_cast hX3] :
          (1 : ℝ) < (R + 5 : ℝ) * (X : ℝ)); linarith) hbase15 _
      have hlogpos : 0 < Real.log (X : ℝ) := by linarith
      have hrpow : (Real.log (X : ℝ)) ^ ((R ^ 2 + 2 * R + 5 : ℕ) : ℝ) =
          (Real.log (X : ℝ)) ^ (1 + 2 * R + R ^ 2) * (Real.log (X : ℝ)) ^ 4 := by
        rw [Real.rpow_natCast, show R ^ 2 + 2 * R + 5 = (1 + 2 * R + R ^ 2) + 4 by ring, pow_add]
      calc
        ((R + 1 : ℝ) * ((R.factorial : ℝ) ^ 2 * (2 : ℝ) ^ R * 3 ^ R *
            (3 + 2 * (3 * Real.log ((R + 5 : ℝ) * (X : ℝ)))) ^ (1 + R + R ^ 2) *
            (Real.log (X : ℝ)) ^ R)) *
            (C_eq * (X : ℝ) / ((Real.log (X : ℝ)) ^ ((R ^ 2 + 2 * R + 5 : ℕ) : ℝ)))
            ≤ ((R + 1 : ℝ) * ((R.factorial : ℝ) ^ 2 * (2 : ℝ) ^ R * 3 ^ R *
                (15 * Real.log (X : ℝ)) ^ (1 + R + R ^ 2) * (Real.log (X : ℝ)) ^ R)) *
                (C_eq * (X : ℝ) / ((Real.log (X : ℝ)) ^ ((R ^ 2 + 2 * R + 5 : ℕ) : ℝ))) := by
              gcongr
        _ = ((R + 1 : ℝ) * (R.factorial : ℝ) ^ 2 * (2 : ℝ) ^ R * 3 ^ R *
              (15 : ℝ) ^ (1 + R + R ^ 2)) *
              (C_eq * (X : ℝ) / (Real.log (X : ℝ)) ^ 4) := by
            rw [mul_pow, hrpow]
            have hnz : (Real.log (X : ℝ)) ^ (1 + 2 * R + R ^ 2) ≠ 0 := pow_ne_zero _ hlogpos.ne'
            have hnz4 : (Real.log (X : ℝ)) ^ 4 ≠ 0 := pow_ne_zero _ hlogpos.ne'
            have hpow_add : (Real.log (X : ℝ)) ^ (1 + R + R ^ 2) * (Real.log (X : ℝ)) ^ R =
                (Real.log (X : ℝ)) ^ (1 + 2 * R + R ^ 2) := by
              rw [← pow_add]
              congr 1
              ring
            calc
              ((R + 1 : ℝ) * ((R.factorial : ℝ) ^ 2 * (2 : ℝ) ^ R * 3 ^ R *
                  ((15 : ℝ) ^ (1 + R + R ^ 2) * (Real.log (X : ℝ)) ^ (1 + R + R ^ 2)) *
                  (Real.log (X : ℝ)) ^ R)) *
                  (C_eq * (X : ℝ) / ((Real.log (X : ℝ)) ^ (1 + 2 * R + R ^ 2) * (Real.log (X : ℝ)) ^ 4))
                  = ((R + 1 : ℝ) * (R.factorial : ℝ) ^ 2 * (2 : ℝ) ^ R * 3 ^ R *
                      (15 : ℝ) ^ (1 + R + R ^ 2)) *
                      ((Real.log (X : ℝ)) ^ (1 + 2 * R + R ^ 2)) *
                      (C_eq * (X : ℝ) / ((Real.log (X : ℝ)) ^ (1 + 2 * R + R ^ 2) * (Real.log (X : ℝ)) ^ 4)) := by
                    rw [← hpow_add]; ring
              _ = _ := by field_simp [hnz, hnz4]

/-! ### Part 5: Coprime von Mangoldt error, Rosser upper density at s = 2, and Euler products -/

theorem coprime_vonMangoldt_sum_diff (X q : ℕ) (hX : 2 ≤ X) (hq : 1 ≤ q) (hqX : q ≤ X) :
    0 ≤ (∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n) -
          (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n q),
            ArithmeticFunction.vonMangoldt n) ∧
    (∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n) -
          (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n q),
            ArithmeticFunction.vonMangoldt n) ≤
        ((Nat.log 2 X : ℝ) ^ 2) * Real.log (X : ℝ) := by
  classical
  have hdiff :
      (∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n) -
        (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n q),
          ArithmeticFunction.vonMangoldt n) =
      ∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ¬ Nat.Coprime n q),
        ArithmeticFunction.vonMangoldt n := by
    have hsum := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X)
      (fun n : ℕ => Nat.Coprime n q) (fun n => ArithmeticFunction.vonMangoldt n)
    linarith
  rw [hdiff]
  refine ⟨sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg), ?_⟩
  let S_bad := (Finset.Icc 1 X).filter (fun n : ℕ => ¬ Nat.Coprime n q ∧ IsPrimePow n)
  have hsub :
      (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ¬ Nat.Coprime n q),
        ArithmeticFunction.vonMangoldt n) =
      ∑ n ∈ S_bad, ArithmeticFunction.vonMangoldt n := by
    symm
    apply sum_subset
    · intro n hn
      obtain ⟨hnI, hnc, _⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨hnI, hnc⟩
    · intro n hn hnot
      obtain ⟨hnI, hnc⟩ := mem_filter.mp hn
      have hnp : ¬ IsPrimePow n := fun hp => hnot (mem_filter.mpr ⟨hnI, hnc, hp⟩)
      simp [ArithmeticFunction.vonMangoldt_apply, hnp]
  rw [hsub]
  have hcard_bad : S_bad.card ≤ (Nat.log 2 X) ^ 2 := by
    let T := q.primeFactors ×ˢ Finset.Icc 1 (Nat.log 2 X)
    have hmap : S_bad ⊆ T.image (fun pk : ℕ × ℕ => pk.1 ^ pk.2) := by
      intro n hn
      obtain ⟨hnI, hnc, hpp⟩ := mem_filter.mp hn
      obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
      have hp_dvd : p ∣ q := by
        by_contra hdvd
        have hcop : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr hdvd
        exact hnc (hcop.pow_left k)
      have hp_mem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, by omega⟩
      have hn_le : p ^ k ≤ X := (mem_Icc.mp hnI).2
      have h2k : 2 ^ k ≤ X := (Nat.pow_le_pow_left hp.two_le k).trans hn_le
      have hk_le : k ≤ Nat.log 2 X := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : X ≠ 0)).mpr h2k
      exact mem_image.mpr ⟨(p, k), mem_product.mpr ⟨hp_mem, mem_Icc.mpr ⟨hk, hk_le⟩⟩, rfl⟩
    have hq_pf : q.primeFactors.card ≤ Nat.log 2 X := by
      have h2pf : 2 ^ q.primeFactors.card ≤ q := by
        calc
          2 ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, 2 := by simp [prod_const]
          _ ≤ ∏ p ∈ q.primeFactors, p :=
            Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
          _ ≤ q := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
      exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : X ≠ 0)).mpr (h2pf.trans hqX)
    calc
      S_bad.card ≤ (T.image (fun pk : ℕ × ℕ => pk.1 ^ pk.2)).card := card_le_card hmap
      _ ≤ T.card := card_image_le
      _ = q.primeFactors.card * (Finset.Icc 1 (Nat.log 2 X)).card := card_product _ _
      _ = q.primeFactors.card * Nat.log 2 X := by simp [Nat.card_Icc]
      _ ≤ Nat.log 2 X * Nat.log 2 X := Nat.mul_le_mul_right _ hq_pf
      _ = (Nat.log 2 X) ^ 2 := (sq _).symm
  have hlogX0 : 0 ≤ Real.log (X : ℝ) := Real.log_natCast_nonneg X
  calc
    ∑ n ∈ S_bad, ArithmeticFunction.vonMangoldt n
        ≤ ∑ _n ∈ S_bad, Real.log (X : ℝ) := by
          apply sum_le_sum
          intro n hn
          have hnI := mem_Icc.mp (mem_filter.mp hn).1
          have h1 : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
            ArithmeticFunction.vonMangoldt_le_log
          have h2 : Real.log (n : ℝ) ≤ Real.log (X : ℝ) :=
            Real.log_le_log (by exact_mod_cast hnI.1) (by exact_mod_cast hnI.2)
          exact h1.trans h2
    _ = (S_bad.card : ℝ) * Real.log (X : ℝ) := by simp [sum_const, nsmul_eq_mul]
    _ ≤ ((Nat.log 2 X : ℝ) ^ 2) * Real.log (X : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hlogX0
      exact_mod_cast hcard_bad

theorem rosser_upper_density_two {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 2 < p) → (∀ p ∈ P, p < ⌈(D : ℝ) ^ (1 / 2 : ℝ)⌉₊) →
      oddTotientMass D (rosserArithmeticWeight P D true) ≤
        rosserDensityProduct P * (Real.exp Real.eulerMascheroniConstant + ε) := by
  have hs := rosser_upper_density (s := (2 : ℝ)) (ε := ε) (by norm_num) (by norm_num) hε
  have hval := suzukiUpperFactor_eq_rosserUpperProfile (by norm_num : (1 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 4)
  rw [rosserSieveAmplitude_eq] at hval
  have hprof : rosserUpperProfile 2 = 1 / 2 := by
    unfold rosserUpperProfile
    rw [show max (0 : ℝ) (2 - 3) = 0 by norm_num]
    have hp0 : profilePrimitive 0 = 0 := by
      simp [profilePrimitive]
    rw [hp0]
    norm_num
  rw [hprof] at hval
  have hval' : _ = Real.exp Real.eulerMascheroniConstant := hval.trans (by ring)
  filter_upwards [hs] with D hD P hPr hcut
  have hD' := hD P hPr (by simpa only [one_div] using hcut)
  rwa [hval'] at hD'

theorem euler_product_coprime_split (h z : ℕ) (hh : 1 ≤ h) (hz : 2 * h + 1 ≤ z) :
    let P_all := (oddPrimesUpTo (z - 1)).filter (fun p => ¬ p ∣ h)
    let H_primes := (Finset.Icc 3 (2 * h)).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ h)
    rosserDensityProduct P_all =
      goldbachEulerProduct (z - 1) *
        ∏ p ∈ H_primes, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  classical
  intro P_all H_primes
  have hsplit : (oddPrimesUpTo (z - 1)).filter (fun p => p ∣ h) = H_primes := by
    ext p
    simp only [oddPrimesUpTo, mem_filter, mem_range, H_primes, mem_Icc]
    constructor
    · rintro ⟨⟨hp_lt, hp_pr, hp_odd⟩, hph⟩
      have hp3 : 3 ≤ p := by
        have := hp_pr.two_le
        rcases hp_pr.eq_two_or_odd with h2 | _
        · exact ((by decide : ¬ Odd (2 : ℕ)) (h2 ▸ hp_odd)).elim
        · omega
      have hph_le : p ≤ 2 * h := (Nat.le_of_dvd hh hph).trans (by omega)
      exact ⟨⟨hp3, hph_le⟩, hp_pr, hph⟩
    · rintro ⟨⟨hp3, hp2h⟩, hp_pr, hph⟩
      have hp_odd : Odd p := Nat.odd_iff.mpr (hp_pr.eq_two_or_odd.resolve_left (by omega))
      exact ⟨⟨by omega, hp_pr, hp_odd⟩, hph⟩
  have hprod_split : goldbachEulerProduct (z - 1) =
      rosserDensityProduct P_all * rosserDensityProduct H_primes := by
    unfold goldbachEulerProduct rosserDensityProduct P_all
    rw [← hsplit, ← prod_filter_mul_prod_filter_not (oddPrimesUpTo (z - 1)) (fun p => p ∣ h)]
    ring
  have hinv : rosserDensityProduct H_primes *
      (∏ p ∈ H_primes, (((p : ℝ) - 1) / ((p : ℝ) - 2))) = 1 := by
    unfold rosserDensityProduct
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro p hp
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp [h1, h2]
    ring
  calc
    rosserDensityProduct P_all
        = rosserDensityProduct P_all *
            (rosserDensityProduct H_primes * ∏ p ∈ H_primes, (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
          rw [hinv, mul_one]
    _ = goldbachEulerProduct (z - 1) * ∏ p ∈ H_primes, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
          rw [← mul_assoc, ← hprod_split]

theorem twinProduct_ge_twinConstant (X : ℕ) :
    twinConstant ≤ ∏ p ∈ (Finset.Icc 3 X).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2)) := by
  have heq : (∏ p ∈ (Finset.Icc 3 X).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) =
      ∏ p ∈ Finset.range (X + 1), twinFactor p := by
    classical
    have hsub : (Finset.Icc 3 X).filter Nat.Prime ⊆ Finset.range (X + 1) := by
      intro p hp
      exact mem_range.mpr (by have := (mem_Icc.mp (mem_filter.mp hp).1).2; omega)
    rw [← prod_subset hsub]
    · apply prod_congr rfl
      intro p hp
      obtain ⟨hpI, hpr⟩ := mem_filter.mp hp
      have hp2 : 2 < p := by have := (mem_Icc.mp hpI).1; omega
      simp [twinFactor, twinDefect, hpr, hp2]
    · intro p hp hnot
      have hno : ¬ (p.Prime ∧ 2 < p) := by
        rintro ⟨hpr, hp2⟩
        exact hnot (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp2, by have := mem_range.mp hp; omega⟩, hpr⟩)
      simp [twinFactor, twinDefect, hno]
  rw [heq]
  have hRange : Tendsto (fun N : ℕ => Finset.range (N + 1)) atTop atTop :=
    tendsto_atTop_finset_of_monotone (fun _ _ h => range_mono (Nat.succ_le_succ h))
      (fun p => ⟨p, mem_range.mpr (by omega)⟩)
  have ht : Tendsto (fun N : ℕ => ∏ p ∈ Finset.range (N + 1), twinFactor p) atTop (𝓝 twinConstant) :=
    twinFactor_multipliable.hasProd.comp hRange
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop X] with N hNX
  exact Finset.prod_anti_set_of_le_one₀ (fun p => (twinFactor_pos p).le)
    (fun p => twinFactor_le_one p) (range_mono (Nat.succ_le_succ hNX))

theorem H_primes_prod_ge_one (h : ℕ) :
    (1 : ℝ) ≤ ∏ p ∈ (Finset.Icc 3 (2 * h)).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ h),
      (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
  have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, (3 : ℝ) ≤ p) →
      (1 : ℝ) ≤ ∏ p ∈ S, (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hp ih =>
      rw [Finset.prod_insert hp]
      have hp3 : (3 : ℝ) ≤ p := hS p (mem_insert_self p S)
      have h1 : (1 : ℝ) ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      have h2 := ih (fun q hq => hS q (mem_insert_of_mem hq))
      nlinarith
  exact hgen _ (fun p hp => by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1)

private theorem rpow_div_rpow_sub {x a b : ℝ} (hx : 0 < x) : x ^ a / x ^ b = x ^ (a - b) := by
  rw [Real.rpow_sub hx]

theorem tendsto_psi_le (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop,
      (∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n) ≤ (1 + δ) * (X : ℝ) := by
  have ht := (Chebyshev.tendsto_psi_div_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_lt_nhds (show (1 : ℝ) < 1 + δ by linarith))
  filter_upwards [ht, eventually_ge_atTop (1 : ℕ)] with X hX hX1
  have hI : Finset.Ioc 0 X = Finset.Icc 1 X := by ext k; simp only [mem_Ioc, mem_Icc]; omega
  have hpsi : Chebyshev.psi (X : ℝ) = ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n := by
    simp [Chebyshev.psi, hI]
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX1
  have hdiv : (∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n) / (X : ℝ) < 1 + δ := by
    simpa [Function.comp_def, hpsi] using hX
  exact ((div_lt_iff₀ hXpos).mp hdiv).le

theorem tendsto_twinProduct :
    Tendsto (fun X : ℕ => ∏ p ∈ (Finset.Icc 3 X).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2)))
      atTop (𝓝 twinConstant) := by
  have hRange : Tendsto (fun X : ℕ => Finset.range (X + 1)) atTop atTop :=
    tendsto_atTop_finset_of_monotone (fun _ _ h => range_mono (Nat.succ_le_succ h))
      (fun p => ⟨p, mem_range.mpr (by omega)⟩)
  have ht := twinFactor_multipliable.hasProd.comp hRange
  refine ht.congr (fun X => ?_)
  classical
  have hsub : (Finset.Icc 3 X).filter Nat.Prime ⊆ Finset.range (X + 1) := by
    intro p hp
    exact mem_range.mpr (by have := (mem_Icc.mp (mem_filter.mp hp).1).2; omega)
  dsimp only [Function.comp_def]
  symm
  rw [← prod_subset hsub]
  · apply prod_congr rfl
    intro p hp
    obtain ⟨hpI, hpr⟩ := mem_filter.mp hp
    have hp2 : 2 < p := by have := (mem_Icc.mp hpI).1; omega
    simp [twinFactor, twinDefect, hpr, hp2]
  · intro p hp hnot
    have hno : ¬ (p.Prime ∧ 2 < p) := by
      rintro ⟨hpr, hp2⟩
      exact hnot (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp2, by have := mem_range.mp hp; omega⟩, hpr⟩)
    simp [twinFactor, twinDefect, hno]


end

end Bfi1986WfTransfer
