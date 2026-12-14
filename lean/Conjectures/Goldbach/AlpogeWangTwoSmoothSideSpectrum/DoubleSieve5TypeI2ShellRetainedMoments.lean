import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DoubleSieve5TypeI2ShellMasks
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DoubleSieve5TypeI2ShellMoments
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DSFourierDefs

/- DoubleSieve5TypeI2ShellRetainedMoments -/
section SourceDoubleSieve5TypeI2ShellRetainedMoments

/- Adapted from A. D. Droll et al., goldbach-frontier b9a1090c996159da138958e0939535a836e49d63,
   Apache-2.0. Compiler version 4.36.0, in namespace WangDS, with only needed auxiliary estimates. -/

namespace WangDS.DoubleSieve5TypeI2Shell

open Finset MeasureTheory DS5Plan
open scoped Classical ContDiff

noncomputable section

abbrev ShellDivisorTuple := DivisorTriple × (ℕ × ℕ)

def smallDivisorTuples (X q : ℕ) (r : ℝ) : Finset ShellDivisorTuple :=
  (divisorTriples q ×ˢ (q.divisors ×ˢ q.divisors)).filter fun i =>
    i.2.1 ∣ q / i.1.2.1 ∧ i.2.2 ∣ q / i.1.2.2 ∧
      (i.1.1 * i.1.2.1 * i.1.2.2 * i.2.1 * i.2.2 : ℝ) < x X ^ r

theorem smallDivisorTuples_card (X q : ℕ) (r : ℝ) :
    (smallDivisorTuples X q r).card ≤ q.divisors.card ^ 5 := by
  refine (Finset.card_filter_le _ _).trans_eq ?_
  rw [Finset.card_product, Finset.card_product, card_divisorTriples]
  ring

def retainedPoissonChart {q : ℕ} [NeZero q] (X : ℕ) (b : TwoSmoothBox) (r : ℝ)
    (W : ShellDivisorTuple → ℕ → ℝ → ℝ → ℂ) (a : (ZMod q)ˣ) : ℂ :=
  ∑ i ∈ smallDivisorTuples X q r, ((srMu i.2.1 : ℂ) * (srMu i.2.2 : ℂ)) *
    project (smoothChart X b i.1.1 i.1.2.1 i.1.2.2 i.2.1 i.2.2 (W i)) a

end

end WangDS.DoubleSieve5TypeI2Shell

end SourceDoubleSieve5TypeI2ShellRetainedMoments

/- DoubleSieve5LocalFourierAuxMasks -/
section SourceDoubleSieve5LocalFourierAuxMasks

/- Droll et al., goldbach-frontier b9a1090c996159da138958e0939535a836e49d63,
   Apache-2.0. Adapted from DoubleSieve5LocalFourierAuxMasks, ModelMajorAux1, Linnik4ModelAuxGap and SieveRangePiecesAuxBasic to compiler version 4.36.0 in namespace WangDS. -/

namespace WangDS

open Finset
open scoped Classical

namespace ModelMajor

/-! ## Reindexing the multiples of `d` in `[1, N]` -/

/-- The multiples of `d` in `[1, N]` are `d * k`, `k ∈ [1, N / d]`. -/
theorem filter_dvd_Icc_eq_image (d N : ℕ) (hd : 0 < d) :
    (Icc 1 N).filter (fun m => d ∣ m) = (Icc 1 (N / d)).image (fun k => d * k) := by
  ext m
  simp only [mem_filter, mem_Icc, mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, k, rfl⟩
    refine ⟨k, ⟨?_, ?_⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        simp at h1
      · exact hk
    · exact (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; exact h2)
  · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
    exact ⟨⟨Nat.mul_pos hd hk1, le_trans (Nat.mul_le_mul_left d hk2) (Nat.mul_div_le N d)⟩,
      dvd_mul_right d k⟩

theorem injOn_mul_left (d : ℕ) (hd : 0 < d) (s : Set ℕ) : Set.InjOn (fun k => d * k) s :=
  fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h

/-- A sum over the multiples of `d` in `[1, N]`. -/
theorem sum_filter_dvd_Icc {M : Type*} [AddCommMonoid M] (d N : ℕ) (hd : 0 < d) (f : ℕ → M) :
    ∑ m ∈ (Icc 1 N).filter (fun m => d ∣ m), f m = ∑ k ∈ Icc 1 (N / d), f (d * k) := by
  rw [filter_dvd_Icc_eq_image d N hd]
  exact sum_image (injOn_mul_left d hd _)

/-- The number of multiples of `d` in `[1, N]`. -/
theorem card_filter_dvd_Icc (d N : ℕ) (hd : 0 < d) :
    ((Icc 1 N).filter (fun m => d ∣ m)).card = N / d := by
  rw [filter_dvd_Icc_eq_image d N hd, card_image_of_injOn (injOn_mul_left d hd _)]
  simp

end ModelMajor

namespace Linnik4Model

/-- `q ≤ d(q) φ(q)`. -/
lemma le_card_divisors_mul_totient (q : ℕ) (hq : 0 < q) :
    q ≤ q.divisors.card * q.totient := by
  have key := Nat.totient_mul_prod_primeFactors q
  have hP : 0 < ∏ p ∈ q.primeFactors, (p - 1) := prod_pos fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have h2 : ∏ p ∈ q.primeFactors, p ≤
      2 ^ q.primeFactors.card * ∏ p ∈ q.primeFactors, (p - 1) := by
    rw [← prod_const, ← prod_mul_distrib]
    exact prod_le_prod fun p hp => by
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      omega
  have h3 : 2 ^ q.primeFactors.card ≤ q.divisors.card := by
    rw [Nat.card_divisors hq.ne', ← prod_const]
    exact prod_le_prod fun p hp => by
      have : q.factorization p ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]
        exact hp
      omega
  have h4 : q * ∏ p ∈ q.primeFactors, (p - 1) ≤
      (q.divisors.card * q.totient) * ∏ p ∈ q.primeFactors, (p - 1) := by
    rw [← key]
    calc q.totient * ∏ p ∈ q.primeFactors, p
        ≤ q.totient * (2 ^ q.primeFactors.card * ∏ p ∈ q.primeFactors, (p - 1)) :=
          Nat.mul_le_mul_left _ h2
      _ ≤ q.totient * (q.divisors.card * ∏ p ∈ q.primeFactors, (p - 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3)
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right h4 hP

end Linnik4Model

namespace SieveRangePieces

theorem abs_mu_le_one (n : ℕ) : |srMu n| ≤ 1 := by
  rw [srMu, ← Int.cast_abs]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))

end SieveRangePieces

end WangDS

/-! Counting and Ramanujan coefficient bounds for a principal exact-gcd stratum. -/

namespace WangDS.DoubleSieve5LocalFourier

open Finset DS5Plan
open scoped Classical

noncomputable section

/-- The number of retained atoms scales with the divided dyad. -/
theorem masked_dyad_card_le (X d : ℕ) {D : ℝ} (hD : 0 ≤ D) (hd : 0 < d)
    {s : Finset ℕ} (hs : s ⊆ dyad X D) (hdiv : ∀ n ∈ s, d ∣ n) :
    (s.card : ℝ) ≤ 2 * (D / d) := by
  have hsub : s ⊆ (Icc 1 ⌊2 * D⌋₊).filter (fun n => d ∣ n) := by
    intro n hn
    obtain ⟨hint, _, hn'⟩ := Finset.mem_filter.mp (hs hn)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hint).1,
      (Nat.le_floor_iff (by positivity)).mpr hn'.le⟩, hdiv n hn⟩
  calc
    _ ≤ (((Icc 1 ⌊2 * D⌋₊).filter (fun n => d ∣ n)).card : ℝ) := by
      exact_mod_cast card_le_card hsub
    _ = (⌊2 * D⌋₊ / d : ℕ) := by rw [ModelMajor.card_filter_dvd_Icc _ _ hd]
    _ ≤ (⌊2 * D⌋₊ : ℝ) / d := Nat.cast_div_le
    _ ≤ (2 * D) / d := div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
    _ = _ := by ring

/-- The divisor product times the reduced Ramanujan denominator absorbs the original modulus,
up to the existing divisor budget. -/
theorem principal_ramanujan_bound {X₀ X q D : ℕ} {η : ℝ} (hX : 3 ≤ X)
    (hXX₀ : X₀ ≤ X)
    (hdiv : ∀ N : ℕ, X₀ ≤ N → ∀ n : ℕ, 1 ≤ n → n ≤ 4 * N →
      (n.divisors.card : ℝ) ≤ x N ^ η)
    (hq : 0 < q) (hqX : q ≤ Q X) (hD : 0 < D) :
    let h := q / q.gcd D
    ‖((srMu h / (Nat.totient h : ℝ) : ℝ) : ℂ)‖ ≤
      (D : ℝ) * x X ^ η / q := by
  let g := q.gcd D
  let h := q / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hq
  have hgq : g ∣ q := Nat.gcd_dvd_left _ _
  have hh : 0 < h := Nat.div_pos (Nat.le_of_dvd hq hgq) hg
  have hq' : g * h = q := Nat.mul_div_cancel_left' hgq
  have hqR : (q : ℝ) = (g : ℝ) * h := by exact_mod_cast hq'.symm
  have hgD : (g : ℝ) ≤ D := by exact_mod_cast Nat.le_of_dvd hD (Nat.gcd_dvd_right q D)
  have hX1 : 1 ≤ x X := by unfold x; exact_mod_cast (show 1 ≤ X by omega)
  have hQ : Q X ≤ X := by
    unfold Q
    apply Nat.floor_le_of_le
    have h := Real.sq_sqrt (zero_le_one.trans hX1)
    change Real.sqrt (x X) ≤ x X
    by_contra! hh
    nlinarith [Real.sqrt_nonneg (x X), mul_pos (sub_pos.mpr hh)
      (show 0 < Real.sqrt (x X) + x X by positivity)]
  have hhX : h ≤ 4 * X :=
    (Nat.div_le_self q g).trans (hqX.trans (hQ.trans (by omega)))
  have hτ := hdiv X hXX₀ h hh hhX
  have hφ : 0 < (Nat.totient h : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hh
  have hφτ : (h : ℝ) ≤ (h.divisors.card : ℝ) * (Nat.totient h : ℝ) := by
    exact_mod_cast Linnik4Model.le_card_divisors_mul_totient h hh
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq
  change ‖((srMu h / (Nat.totient h : ℝ) : ℝ) : ℂ)‖ ≤ _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hφ]
  calc
    _ ≤ 1 / (Nat.totient h : ℝ) :=
      div_le_div_of_nonneg_right (SieveRangePieces.abs_mu_le_one h) hφ.le
    _ ≤ _ := by
      rw [div_le_div_iff₀ hφ hqpos, one_mul, hqR]
      calc
        _ ≤ (g : ℝ) * ((h.divisors.card : ℝ) * (Nat.totient h : ℝ)) :=
          mul_le_mul_of_nonneg_left hφτ (by positivity)
        _ = ((g : ℝ) * h.divisors.card) * (Nat.totient h : ℝ) := by ring
        _ ≤ ((D : ℝ) * x X ^ η) * (Nat.totient h : ℝ) := by
          gcongr

end

end WangDS.DoubleSieve5LocalFourier

end SourceDoubleSieve5LocalFourierAuxMasks

/- DoubleSieve5TypeI2ShellMobius -/
section SourceDoubleSieve5TypeI2ShellMobius

/- Adapted from A. D. Droll et al., goldbach-frontier b9a1090c996159da138958e0939535a836e49d63,
   Apache-2.0. Compiler version 4.36.0, in namespace WangDS, with only needed auxiliary estimates. -/

namespace WangDS.DoubleSieve5TypeI2Shell

open Finset DS5Plan
open scoped Classical

noncomputable section

def shellDivisorTuples (q : ℕ) : Finset ShellDivisorTuple :=
  (divisorTriples q ×ˢ (q.divisors ×ˢ q.divisors)).filter fun i =>
    i.2.1 ∣ q / i.1.2.1 ∧ i.2.2 ∣ q / i.1.2.2

def shellMultiples (i : ShellDivisorTuple) : DivisorTriple :=
  (i.1.1, i.1.2.1 * i.2.1, i.1.2.2 * i.2.2)

def shellShortMask (q : ℕ) (i : ShellDivisorTuple) : DivisorTriple :=
  (q / i.1.1, 1, 1)

def shellMobius (i : ShellDivisorTuple) : ℂ := (srMu i.2.1 : ℂ) * (srMu i.2.2 : ℂ)

theorem shellMobius_norm_le (i : ShellDivisorTuple) : ‖shellMobius i‖ ≤ 1 := by
  unfold shellMobius
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  exact (mul_le_mul (SieveRangePieces.abs_mu_le_one _) (SieveRangePieces.abs_mu_le_one _)
    (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem shellDivisorTuples_card (q : ℕ) :
    (shellDivisorTuples q).card ≤ q.divisors.card ^ 5 := by
  refine (Finset.card_filter_le _ _).trans_eq ?_
  rw [Finset.card_product, Finset.card_product, card_divisorTriples]
  ring

theorem smallDivisorTuples_eq_filter (X q : ℕ) (r : ℝ) :
    smallDivisorTuples X q r =
      (shellDivisorTuples q).filter fun i => (tripleProduct (shellMultiples i) : ℝ) < x X ^ r := by
  ext i
  simp only [smallDivisorTuples, shellDivisorTuples, Finset.mem_filter, tripleProduct,
    shellMultiples, Nat.cast_mul]
  have h : (i.1.1 : ℝ) * i.1.2.1 * i.1.2.2 * i.2.1 * i.2.2 =
      (i.1.1 : ℝ) * ((i.1.2.1 : ℝ) * i.2.1) * ((i.1.2.2 : ℝ) * i.2.2) := by ring
  rw [h]
  tauto

theorem shell_masks_dvd {q : ℕ} [NeZero q] {i : ShellDivisorTuple}
    (hi : i ∈ shellDivisorTuples q) :
    shellMultiples i ∈ divisorTriples q ∧ shellShortMask q i ∈ divisorTriples q := by
  obtain ⟨hp, ht₁, ht₂⟩ := Finset.mem_filter.mp hi
  obtain ⟨h₀, h₁, h₂⟩ := mem_divisorTriples.mp (Finset.mem_product.mp hp).1
  refine ⟨mem_divisorTriples.mpr ⟨h₀, ?_, ?_⟩, mem_divisorTriples.mpr ⟨?_, one_dvd q, one_dvd q⟩⟩
  · simpa [shellMultiples, mul_comm] using (Nat.dvd_div_iff_mul_dvd h₁).mp ht₁
  · simpa [shellMultiples, mul_comm] using (Nat.dvd_div_iff_mul_dvd h₂).mp ht₂
  · exact ⟨i.1.1, (Nat.div_mul_cancel h₀).symm⟩

private theorem sum_shellDivisorTuples {q : ℕ} [NeZero q] (F : ShellDivisorTuple → ℂ) :
    (∑ i ∈ shellDivisorTuples q, F i) =
      ∑ d ∈ divisorTriples q, ∑ t₁ ∈ (q / d.2.1).divisors, ∑ t₂ ∈ (q / d.2.2).divisors,
        F (d, t₁, t₂) := by
  unfold shellDivisorTuples
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.sum_product]
  obtain ⟨_, hd₁, hd₂⟩ := mem_divisorTriples.mp hd
  have hsub (k : ℕ) (hk : k ∣ q) :
      q.divisors.filter (fun t => t ∣ q / k) = (q / k).divisors := by
    have hq := NeZero.pos q
    have hk₀ := Nat.pos_of_dvd_of_pos hk hq
    have hqk : q / k ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hq hk) hk₀).ne'
    have hd : q / k ∣ q := ⟨k, (Nat.div_mul_cancel hk).symm⟩
    ext t
    simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨fun ht => ⟨ht.2, hqk⟩, fun ht => ⟨⟨ht.1.trans hd, NeZero.ne q⟩, ht.1⟩⟩
  have hsplit (t₁ t₂ : ℕ) :
      (if t₁ ∣ q / d.2.1 ∧ t₂ ∣ q / d.2.2 then F (d, t₁, t₂) else 0) =
      if t₁ ∣ q / d.2.1 then (if t₂ ∣ q / d.2.2 then F (d, t₁, t₂) else 0) else 0 := by
    by_cases h₁ : t₁ ∣ q / d.2.1 <;> by_cases h₂ : t₂ ∣ q / d.2.2 <;> simp [h₁, h₂]
  simp_rw [hsplit]
  have hp (t₁ : ℕ) :
      (∑ t₂ ∈ q.divisors,
        if t₁ ∣ q / d.2.1 then (if t₂ ∣ q / d.2.2 then F (d, t₁, t₂) else 0) else 0) =
      if t₁ ∣ q / d.2.1 then (∑ t₂ ∈ (q / d.2.2).divisors, F (d, t₁, t₂)) else 0 := by
    by_cases ht : t₁ ∣ q / d.2.1
    · simp only [ite_eq_left ht]
      rw [← Finset.sum_filter, hsub _ hd₂]
    · simp [ht]
  simp_rw [hp]
  rw [← Finset.sum_filter, hsub _ hd₁]

private theorem mobius_one_side (n d z : ℕ) (hz : z ≠ 0) :
    (∑ t ∈ z.divisors, if d * t ∣ n then (srMu t : ℂ) else 0) =
      if d ∣ n ∧ (n / d).Coprime z then 1 else 0 := by
  by_cases hd : d ∣ n
  · simpa only [hd, true_and] using sum_smooth_mask hd hz
  · have h (t : ℕ) : ¬d * t ∣ n := fun ht => hd ((dvd_mul_right _ _).trans ht)
    simp [hd, h]

def shellMask (q : ℕ) (i : ShellDivisorTuple) (n v w : ℕ) : Prop :=
  i.1.1 ∣ n ∧ (n / i.1.1).Coprime (q / i.1.1) ∧
    i.1.2.1 * i.2.1 ∣ v ∧ i.1.2.2 * i.2.2 ∣ w

/-- The exact-gcd splitting and both Möbius expansions at one atom. -/
theorem mobius_atom_expansion {q : ℕ} [NeZero q] (n v w : ℕ) (z : ℂ) :
    (∑ i ∈ shellDivisorTuples q, shellMobius i * (if shellMask q i n v w then z else 0)) = z := by
  rw [sum_shellDivisorTuples]
  have hq := NeZero.pos q
  calc
    _ = ∑ d ∈ divisorTriples q,
        if n.gcd q = d.1 ∧ v.gcd q = d.2.1 ∧ w.gcd q = d.2.2 then z else 0 := by
      refine Finset.sum_congr rfl fun d hd => ?_
      obtain ⟨hd₀, hd₁, hd₂⟩ := mem_divisorTriples.mp hd
      have h₁ := Nat.pos_of_dvd_of_pos hd₁ hq
      have h₂ := Nat.pos_of_dvd_of_pos hd₂ hq
      have hz₁ : q / d.2.1 ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hq hd₁) h₁).ne'
      have hz₂ : q / d.2.2 ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hq hd₂) h₂).ne'
      let P := d.1 ∣ n ∧ (n / d.1).Coprime (q / d.1)
      let F (t : ℕ) := if d.2.1 * t ∣ v then (srMu t : ℂ) else 0
      let G (t : ℕ) := if d.2.2 * t ∣ w then (srMu t : ℂ) else 0
      let V := (q / d.2.1).divisors
      let W := (q / d.2.2).divisors
      have hm : (n.gcd q = d.1 ∧ v.gcd q = d.2.1 ∧ w.gcd q = d.2.2) ↔
          P ∧ (d.2.1 ∣ v ∧ (v / d.2.1).Coprime (q / d.2.1)) ∧
              (d.2.2 ∣ w ∧ (w / d.2.2).Coprime (q / d.2.2)) := by
        simp only [gcd_eq_iff_divided_coprime hd₀, gcd_eq_iff_divided_coprime hd₁,
          gcd_eq_iff_divided_coprime hd₂, P]
      simp only [hm]
      by_cases hp : P
      · have he (t₁ t₂ : ℕ) :
            shellMobius (d, t₁, t₂) * (if shellMask q (d, t₁, t₂) n v w then z else 0) = F t₁ * G t₂ * z := by
          by_cases hv : d.2.1 * t₁ ∣ v <;> by_cases hw : d.2.2 * t₂ ∣ w <;>
            simp [shellMobius, shellMask, F, G, hp.1, hp.2, hv, hw]
        simp_rw [he]
        change (∑ t₁ ∈ V, ∑ t₂ ∈ W, F t₁ * G t₂ * z) =
          (if P ∧ _ ∧ _ then z else 0)
        calc
          _ = ((∑ t₁ ∈ V, F t₁) * (∑ t₂ ∈ W, G t₂)) * z := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_comm
          _ = _ := by
            rw [show (∑ t₁ ∈ V, F t₁) = _ from mobius_one_side v _ _ hz₁,
              show (∑ t₂ ∈ W, G t₂) = _ from mobius_one_side w _ _ hz₂]
            split_ifs <;> simp_all
      · have hn (t₁ t₂ : ℕ) : ¬ shellMask q (d, t₁, t₂) n v w := fun h => hp ⟨h.1, h.2.1⟩
        simp [P, hp, hn, and_assoc]
    _ = z := sum_exact_gcd n v w z

end

end WangDS.DoubleSieve5TypeI2Shell

end SourceDoubleSieve5TypeI2ShellMobius
