import Mathlib
import Conjectures.Goldbach.GaussianEvenCharacterization
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianArithmetic
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianPNT
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianBombieriVinogradov

/-!
# Chen Weighted Sieve Core, Bad-Set Bound, Mertens Bucketing, and Integral Constants

This module provides the combinatorial, analytic, and numerical core for proving
`Conjectures.Goldbach.GaussianChenRepresentation`:
1. Even Gaussian integers and odd-norm primary prime sifting sets `P_w`.
2. Exact Chen weighted-sieve combinatorial lower bound (`chen_weighted_sieve_ineq`).
3. Elementary `O(X^{7/8})` upper bound on the exceptional set `Bad` (`chen_bad_card_bound`).
4. General Lipschitz Mertens-bucketing upper bound (`sum_gPrimeAnnulus_comp_le`).
5. Exact closed-form integral bounds (`chen_integral_margin`) establishing the positive
   Chen margin `log 9 - 4 * I₂ - (1002001 / 1000000) * I_chen ≥ 1 / 50`.
-/

namespace GaussianChen

open Filter Topology Finset BigOperators

noncomputable section

open Classical

/-! ### Section 1: Even Gaussian Integers, Disk Inclusion, and `IsGaussianP2` -/

/-- A Gaussian integer `q` is a Gaussian `P₂` (almost-prime with at most 2 prime factors). -/
def IsGaussianP2 (q : GaussianInt) : Prop :=
  ∃ u : GaussianInt, IsUnit u ∧
    (q = u ∨ (∃ a : GaussianInt, Prime a ∧ q = u * a) ∨
      (∃ a b : GaussianInt, Prime a ∧ Prime b ∧ q = u * a * b))

/-- Sifting prime set `P_w(u)`: primary Gaussian primes of norm `< u` not dividing `w`. -/
def chenSiftPrimes (w : GaussianInt) (u : ℕ) : Finset GaussianInt :=
  (gPrimaryPrimes (u - 1)).filter (fun p => ¬ p ∣ w)

lemma mem_chenSiftPrimes {w : GaussianInt} {u : ℕ} (hu : 1 ≤ u) {p : GaussianInt} :
    p ∈ chenSiftPrimes w u ↔ IsPrimaryPrime p ∧ gnorm p < u ∧ ¬ p ∣ w := by
  simp only [chenSiftPrimes, Finset.mem_filter, mem_gPrimaryPrimes]
  constructor
  · rintro ⟨⟨hpp, hle⟩, hnd⟩; exact ⟨hpp, by omega, hnd⟩
  · rintro ⟨hpp, hlt, hnd⟩; exact ⟨⟨hpp, by omega⟩, hnd⟩

/-- If `w` has even norm, then `(1 + i) ∣ w`. -/
lemma one_add_i_dvd_of_even_gnorm {w : GaussianInt} (heven : Even (gnorm w)) :
    (⟨1, 1⟩ : GaussianInt) ∣ w := by
  have hev_norm : Even w.norm := by
    rcases heven with ⟨k, hk⟩
    refine ⟨(k : ℤ), ?_⟩
    rw [← gnorm_coe_int]
    exact_mod_cast hk
  have hchar := Conjectures.Goldbach.GaussianEvenCharacterization w
  exact hchar.1.1 (hchar.2.2 hev_norm)

/-- Every primary prime not dividing an even-norm Gaussian integer has norm `≥ 5`. -/
lemma five_le_gnorm_of_not_dvd_even {w p : GaussianInt}
    (heven : Even (gnorm w)) (hp : IsPrimaryPrime p) (hnd : ¬ p ∣ w) :
    5 ≤ gnorm p := by
  have hge2 : 2 ≤ gnorm p := gnorm_prime_ge_two hp.2
  have h1i : (⟨1, 1⟩ : GaussianInt) ∣ w := one_add_i_dvd_of_even_gnorm heven
  have hgn : (gnorm p : ℤ) = p.re ^ 2 + p.im ^ 2 := gnorm_eq_int p
  have hre : 0 < p.re := hp.1.1
  have him : 0 ≤ p.im := hp.1.2
  by_contra hlt
  push Not at hlt
  have hle4 : p.re ^ 2 + p.im ^ 2 ≤ 4 := by omega
  have hre_le : p.re ≤ 2 := by nlinarith
  have him_le : p.im ≤ 2 := by nlinarith
  interval_cases h1 : p.re <;> interval_cases h2 : p.im
  · have : (gnorm p : ℤ) = 1 := by linarith
    omega
  · have hp_eq : p = ⟨1, 1⟩ := Zsqrtd.ext h1 h2
    exact hnd (hp_eq ▸ h1i)
  · have : (gnorm p : ℤ) = 5 := by linarith
    omega
  · have hp_eq : p = (⟨1, 1⟩ : GaussianInt) * ⟨1, -1⟩ := by
      apply Zsqrtd.ext <;> simp [h1, h2]
    rcases hp.2.irreducible.isUnit_or_isUnit hp_eq with hu | hu
    · have hgu : gnorm (⟨1, 1⟩ : GaussianInt) = 1 := gnorm_unit hu
      have hgu2 : (gnorm (⟨1, 1⟩ : GaussianInt) : ℤ) = 2 := by rw [gnorm_eq_int]; norm_num
      omega
    · have hgu : gnorm (⟨1, -1⟩ : GaussianInt) = 1 := gnorm_unit hu
      have hgu2 : (gnorm (⟨1, -1⟩ : GaussianInt) : ℤ) = 2 := by rw [gnorm_eq_int]; norm_num
      omega
  · have : (gnorm p : ℤ) = 5 := by linarith
    omega
  · have : (gnorm p : ℤ) = 8 := by linarith
    omega

/-- Disk shift bound: for `X = 1000000 * gnorm w` and `gnorm p ≤ X`,
`gnorm (w - p) ≤ 1002001 * gnorm w`. -/
lemma gnorm_sub_le_Xtilde {w p : GaussianInt} (hp : gnorm p ≤ 1000000 * gnorm w) :
    gnorm (w - p) ≤ 1002001 * gnorm w := by
  have hwp : (gnorm (w - p) : ℤ) = (w.re - p.re) ^ 2 + (w.im - p.im) ^ 2 := by
    rw [gnorm_eq_int]; rfl
  have hw : (gnorm w : ℤ) = w.re ^ 2 + w.im ^ 2 := gnorm_eq_int w
  have hp' : (gnorm p : ℤ) = p.re ^ 2 + p.im ^ 2 := gnorm_eq_int p
  have hp_int : (gnorm p : ℤ) ≤ 1000000 * (gnorm w : ℤ) := by exact_mod_cast hp
  have hcs : (w.re * p.re + w.im * p.im) ^ 2 ≤ (w.re ^ 2 + w.im ^ 2) * (p.re ^ 2 + p.im ^ 2) := by
    nlinarith [sq_nonneg (w.re * p.im - w.im * p.re)]
  have hdot_sq : (w.re * p.re + w.im * p.im) ^ 2 ≤ (1000 * (gnorm w : ℤ)) ^ 2 := by
    have hw_nn : (0 : ℤ) ≤ (gnorm w : ℤ) := Int.natCast_nonneg _
    nlinarith
  have hdot_ge : -(1000 * (gnorm w : ℤ)) ≤ w.re * p.re + w.im * p.im := by
    nlinarith [sq_nonneg (w.re * p.re + w.im * p.im + 1000 * (gnorm w : ℤ))]
  have hres : (gnorm (w - p) : ℤ) ≤ 1002001 * (gnorm w : ℤ) := by nlinarith
  exact_mod_cast hres

/-- A nonzero Gaussian integer whose prime-power multiplicity sum `Ω(n) ≤ 2` is a Gaussian `P₂`. -/
lemma isGaussianP2_of_omega_le_two {n : GaussianInt} (hn : n ≠ 0)
    (hΩ : ∑ r ∈ gPrimeFactors n, gVal n r ≤ 2) : IsGaussianP2 n := by
  have hassoc := associated_prod_gPrimeFactors n hn
  rcases hassoc.symm with ⟨u, hu⟩
  have hn_eq : n = (u : GaussianInt) * ∏ r ∈ gPrimeFactors n, r ^ gVal n r := by
    rw [mul_comm]; exact hu.symm
  have hval_pos : ∀ r ∈ gPrimeFactors n, 1 ≤ gVal n r := fun r hr => by
    have hmem := mem_gPrimeFactors.1 hr
    exact (gVal_pos_iff hn hmem.2.1.2).2 hmem.2.2
  have hcard_le : (gPrimeFactors n).card ≤ 2 := by
    have h1 : (gPrimeFactors n).card ≤ ∑ r ∈ gPrimeFactors n, gVal n r := by
      calc (gPrimeFactors n).card = ∑ _r ∈ gPrimeFactors n, 1 := by simp
        _ ≤ ∑ r ∈ gPrimeFactors n, gVal n r := Finset.sum_le_sum hval_pos
    omega
  refine ⟨(u : GaussianInt), u.isUnit, ?_⟩
  by_cases hc0 : (gPrimeFactors n).card = 0
  · rw [Finset.card_eq_zero.1 hc0, Finset.prod_empty, mul_one] at hn_eq
    exact Or.inl hn_eq
  · by_cases hc1 : (gPrimeFactors n).card = 1
    · obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.1 hc1
      have ha_mem : a ∈ gPrimeFactors n := by rw [ha_eq]; simp
      have ha_p : Prime a := (mem_gPrimeFactors.1 ha_mem).2.1.2
      have hva_pos : 1 ≤ gVal n a := hval_pos a ha_mem
      rw [ha_eq, Finset.sum_singleton] at hΩ
      rw [ha_eq, Finset.prod_singleton] at hn_eq
      have hva_cases : gVal n a = 1 ∨ gVal n a = 2 := by omega
      rcases hva_cases with h1 | h2
      · rw [h1, pow_one] at hn_eq
        exact Or.inr (Or.inl ⟨a, ha_p, hn_eq⟩)
      · rw [h2, sq, ← mul_assoc] at hn_eq
        exact Or.inr (Or.inr ⟨a, a, ha_p, ha_p, hn_eq⟩)
    · have hc2 : (gPrimeFactors n).card = 2 := by omega
      obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.1 hc2
      have ha_mem : a ∈ gPrimeFactors n := by rw [hab_eq]; simp
      have hb_mem : b ∈ gPrimeFactors n := by rw [hab_eq]; simp
      have ha_p : Prime a := (mem_gPrimeFactors.1 ha_mem).2.1.2
      have hb_p : Prime b := (mem_gPrimeFactors.1 hb_mem).2.1.2
      have hva : 1 ≤ gVal n a := hval_pos a ha_mem
      have hvb : 1 ≤ gVal n b := hval_pos b hb_mem
      rw [hab_eq, Finset.sum_pair hab] at hΩ
      have hva1 : gVal n a = 1 := by omega
      have hvb1 : gVal n b = 1 := by omega
      rw [hab_eq, Finset.prod_pair hab, hva1, hvb1, pow_one, pow_one, ← mul_assoc] at hn_eq
      exact Or.inr (Or.inr ⟨a, b, ha_p, hb_p, hn_eq⟩)

/-! ### Section 2: Chen Weighted Sieve Combinatorial Inequality -/

/-- Exceptional primes `p ∈ gPrimeBall X` excluded from the combinatorial weighting. -/
def chenBad (w : GaussianInt) (X z z' y : ℕ) : Finset GaussianInt :=
  (gPrimeBall X).filter (fun p =>
    w - p = 0 ∨ gnorm p < z' ∨
      (∃ r ∈ gPrimeFactors w, r ∣ w - p) ∨
      (∃ q ∈ gPrimeAnnulus z y, q ^ 2 ∣ w - p))

/-- Index set `B̃` for Chen's third (bilinear) sieve term. -/
def chenBilinIdx (Xtilde z y : ℕ) : Finset ((GaussianInt × GaussianInt) × GaussianInt) :=
  ((gUnits ×ˢ gPrimaryBall Xtilde) ×ˢ gPrimaryBall y).filter (fun t =>
    IsChenBimodule y t.1.2 ∧ IsPrimaryPrime t.2 ∧ z ≤ gnorm t.2 ∧ gnorm t.2 < y ∧
      gnorm t.1.2 * gnorm t.2 ≤ Xtilde)

/-- Exact combinatorial inequality of Chen's weighted sieve in `ℤ[i]`. -/
theorem chen_weighted_sieve_ineq (w : GaussianInt) (X Xtilde z z' y : ℕ)
    (hw : w ≠ 0) (hz : 2 ≤ z) (hzy : z ≤ y) (hXt_lt : Xtilde < y ^ 3)
    (hshift : ∀ p ∈ gPrimeBall X, gnorm (w - p) ≤ Xtilde) :
    let S1 := ((gPrimeBall X).filter (fun p => ∀ r ∈ chenSiftPrimes w z, ¬ r ∣ w - p)).card
    let Qw := (gPrimeAnnulus z y).filter (fun q => ¬ q ∣ w)
    let S2 := fun q => (((gPrimeBall X).filter (fun p => q ∣ w - p)).filter
      (fun p => ∀ r ∈ chenSiftPrimes w z, ¬ r ∣ w - p)).card
    let S3 := ((chenBilinIdx Xtilde z y).filter
      (fun t => ∀ r ∈ chenSiftPrimes w z', ¬ r ∣ w - t.1.1 * t.1.2 * t.2)).card
    let P2 := ((gPrimeBall X).filter (fun p => IsGaussianP2 (w - p))).card
    (S1 : ℝ) - (1 / 2 : ℝ) * (∑ q ∈ Qw, (S2 q : ℝ)) - (1 / 2 : ℝ) * (S3 : ℝ) -
        ((chenBad w X z z' y).card : ℝ) ≤ (P2 : ℝ) := by
  intro S1 Qw S2 S3 P2
  set S1_set := (gPrimeBall X).filter (fun p => ∀ r ∈ chenSiftPrimes w z, ¬ r ∣ w - p)
  set Bad := chenBad w X z z' y
  set Good := S1_set \ Bad
  set F_mid : GaussianInt → Finset GaussianInt := fun n => (gPrimeFactors n).filter (fun r => gnorm r < y)
  set G_P2 := Good.filter (fun p => IsGaussianP2 (w - p))
  set G_one := Good.filter (fun p => ¬ IsGaussianP2 (w - p) ∧ (F_mid (w - p)).card = 1)
  set G_ge2 := Good.filter (fun p => ¬ IsGaussianP2 (w - p) ∧ 2 ≤ (F_mid (w - p)).card)
  -- Step 1: Every p ∈ Good with ¬ IsGaussianP2 (w - p) has (F_mid (w - p)).card ≥ 1
  -- and every prime factor of w - p has norm ≥ z and does not divide w.
  have hgood_props : ∀ p ∈ Good,
      p ∈ gPrimeBall X ∧ w - p ≠ 0 ∧ z' ≤ gnorm p ∧
      (∀ r ∈ gPrimeFactors (w - p), z ≤ gnorm r ∧ ¬ r ∣ w) ∧
      (∀ r ∈ F_mid (w - p), r ∈ Qw ∧ gVal (w - p) r = 1) := by
    intro p hp
    have hpS1 : p ∈ S1_set := (Finset.mem_sdiff.1 hp).1
    have hpNB : p ∉ Bad := (Finset.mem_sdiff.1 hp).2
    have hpB : p ∈ gPrimeBall X := (Finset.mem_filter.1 hpS1).1
    have hpSift : ∀ r ∈ chenSiftPrimes w z, ¬ r ∣ w - p := (Finset.mem_filter.1 hpS1).2
    have hnotBad : ¬ (w - p = 0 ∨ gnorm p < z' ∨ (∃ r ∈ gPrimeFactors w, r ∣ w - p) ∨
        (∃ q ∈ gPrimeAnnulus z y, q ^ 2 ∣ w - p)) := fun h =>
      hpNB (Finset.mem_filter.2 ⟨hpB, h⟩)
    push Not at hnotBad
    rcases hnotBad with ⟨hwp0, hpz', hno_w, hno_sq⟩
    have hpf_ge : ∀ r ∈ gPrimeFactors (w - p), z ≤ gnorm r ∧ ¬ r ∣ w := by
      intro r hr
      have hrm := mem_gPrimeFactors.1 hr
      have hnd_w : ¬ r ∣ w := fun hrw =>
        hno_w r (mem_gPrimeFactors.2 ⟨hw, hrm.2.1, hrw⟩) hrm.2.2
      have hge_z : z ≤ gnorm r := by
        by_contra hlt; push Not at hlt
        exact hpSift r ((mem_chenSiftPrimes (by omega)).2 ⟨hrm.2.1, hlt, hnd_w⟩) hrm.2.2
      exact ⟨hge_z, hnd_w⟩
    refine ⟨hpB, hwp0, hpz', hpf_ge, fun r hr => ?_⟩
    have hr_pf : r ∈ gPrimeFactors (w - p) := (Finset.mem_filter.1 hr).1
    have hr_lt : gnorm r < y := (Finset.mem_filter.1 hr).2
    have hrm := mem_gPrimeFactors.1 hr_pf
    have hge := hpf_ge r hr_pf
    have hr_ann : r ∈ gPrimeAnnulus z y :=
      Finset.mem_filter.2 ⟨mem_gPrimaryPrimes.2 ⟨hrm.2.1, by omega⟩, hge.1⟩
    have hv_pos : 1 ≤ gVal (w - p) r := (gVal_pos_iff hwp0 hrm.2.1.2).2 hrm.2.2
    have hv_le1 : gVal (w - p) r ≤ 1 := by
      by_contra hgt; push Not at hgt
      exact hno_sq r hr_ann ((pow_dvd_iff_le_gVal hwp0 hrm.2.1.2 2).2 hgt)
    exact ⟨Finset.mem_filter.2 ⟨hr_ann, hge.2⟩, by omega⟩
  have hgood_hi : ∀ p ∈ Good,
      ∑ r ∈ (gPrimeFactors (w - p)).filter (fun r => y ≤ gnorm r), gVal (w - p) r ≤ 2 := by
    intro p hp
    rcases hgood_props p hp with ⟨hpB, hwp0, _, _, _⟩
    set n := w - p
    set F_hi := (gPrimeFactors n).filter (fun r => y ≤ gnorm r)
    set l := ∑ r ∈ F_hi, gVal n r
    have hpow_le : y ^ l ≤ gnorm n := by
      have h1 : y ^ l = ∏ r ∈ F_hi, y ^ gVal n r := by
        dsimp only [l]; rw [Finset.prod_pow_eq_pow_sum]
      have h2 : ∏ r ∈ F_hi, y ^ gVal n r ≤ ∏ r ∈ F_hi, gnorm r ^ gVal n r :=
        Finset.prod_le_prod' fun r hr => Nat.pow_le_pow_left (Finset.mem_filter.1 hr).2 _
      have h3 : ∏ r ∈ F_hi, gnorm r ^ gVal n r ≤ ∏ r ∈ gPrimeFactors n, gnorm r ^ gVal n r := by
        have hsub : F_hi ⊆ gPrimeFactors n := Finset.filter_subset _ _
        rw [← Finset.prod_sdiff hsub]
        have hpos : 1 ≤ ∏ r ∈ gPrimeFactors n \ F_hi, gnorm r ^ gVal n r :=
          Finset.one_le_prod' fun r hr =>
            Nat.one_le_pow _ _ (by have := gnorm_prime_ge_two (mem_gPrimeFactors.1 (Finset.mem_sdiff.1 hr).1).2.1.2; omega)
        exact Nat.le_mul_of_pos_left _ hpos
      rw [← gnorm_eq_prod_gPrimeFactors hwp0] at h3
      exact (h1 ▸ h2).trans h3
    have hlt3 : y ^ l < y ^ 3 := lt_of_le_of_lt (hpow_le.trans (hshift p hpB)) hXt_lt
    by_contra hge3; push Not at hge3
    have hge_pow : y ^ 3 ≤ y ^ l := Nat.pow_le_pow_right (by omega) hge3
    omega
  have hgood_split : Good.card ≤ G_P2.card + G_one.card + G_ge2.card := by
    have hsub : Good ⊆ G_P2 ∪ (G_one ∪ G_ge2) := by
      intro p hp
      by_cases hP2 : IsGaussianP2 (w - p)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hp, hP2⟩)
      · refine Finset.mem_union_right _ ?_
        rcases hgood_props p hp with ⟨_, hwp0, _, _, hmid⟩
        set n := w - p
        set F_hi := (gPrimeFactors n).filter (fun r => y ≤ gnorm r)
        have hΩ_ge3 : 3 ≤ ∑ r ∈ gPrimeFactors n, gVal n r := by
          by_contra hle2; push Not at hle2
          exact hP2 (isGaussianP2_of_omega_le_two hwp0 (by omega))
        have hpart : ∑ r ∈ gPrimeFactors n, gVal n r =
            (∑ r ∈ F_mid n, gVal n r) + (∑ r ∈ F_hi, gVal n r) := by
          have hdisj : Disjoint (F_mid n) F_hi :=
            Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
          have hunion : F_mid n ∪ F_hi = gPrimeFactors n := by
            ext r; simp only [F_mid, F_hi, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro h; by_cases hlt : gnorm r < y
              · exact Or.inl ⟨h, hlt⟩
              · exact Or.inr ⟨h, by omega⟩
          rw [← Finset.sum_union hdisj, hunion]
        have hmid_eq : ∑ r ∈ F_mid n, gVal n r = (F_mid n).card := by
          calc ∑ r ∈ F_mid n, gVal n r = ∑ _r ∈ F_mid n, 1 := Finset.sum_congr rfl fun r hr => (hmid r hr).2
            _ = (F_mid n).card := by simp
        have hhi_le2 : ∑ r ∈ F_hi, gVal n r ≤ 2 := hgood_hi p hp
        dsimp only [n] at hΩ_ge3 hpart hmid_eq hhi_le2
        have hmid_ge1 : 1 ≤ (F_mid (w - p)).card := by omega
        by_cases hc1 : (F_mid (w - p)).card = 1
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hp, hP2, hc1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hp, hP2, by omega⟩)
    calc Good.card ≤ (G_P2 ∪ (G_one ∪ G_ge2)).card := Finset.card_le_card hsub
      _ ≤ G_P2.card + (G_one ∪ G_ge2).card := Finset.card_union_le _ _
      _ ≤ G_P2.card + (G_one.card + G_ge2.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = G_P2.card + G_one.card + G_ge2.card := by omega
  -- Step 2: G_P2.card ≤ P2
  have hP2_le : G_P2.card ≤ P2 := by
    refine Finset.card_le_card fun p hp => ?_
    have hpG := (Finset.mem_filter.1 hp).1
    have hp2 := (Finset.mem_filter.1 hp).2
    exact Finset.mem_filter.2 ⟨(hgood_props p hpG).1, hp2⟩
  -- Step 3: 2 * G_ge2.card + G_one.card ≤ ∑ q ∈ Qw, S2 q
  have hS2_ge : 2 * G_ge2.card + G_one.card ≤ ∑ q ∈ Qw, S2 q := by
    have hdisj : Disjoint G_ge2 G_one :=
      Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
    have h1 : 2 * G_ge2.card + G_one.card ≤
        ∑ p ∈ G_ge2 ∪ G_one, (F_mid (w - p)).card := by
      rw [Finset.sum_union hdisj]
      have ha : 2 * G_ge2.card ≤ ∑ p ∈ G_ge2, (F_mid (w - p)).card := by
        calc 2 * G_ge2.card = ∑ _p ∈ G_ge2, 2 := by simp [mul_comm]
          _ ≤ ∑ p ∈ G_ge2, (F_mid (w - p)).card :=
              Finset.sum_le_sum fun p hp => (Finset.mem_filter.1 hp).2.2
      have hb : G_one.card ≤ ∑ p ∈ G_one, (F_mid (w - p)).card := by
        calc G_one.card = ∑ _p ∈ G_one, 1 := by simp
          _ ≤ ∑ p ∈ G_one, (F_mid (w - p)).card :=
              Finset.sum_le_sum fun p hp => by have := (Finset.mem_filter.1 hp).2.2; omega
      omega
    have h2 : ∑ p ∈ G_ge2 ∪ G_one, (F_mid (w - p)).card ≤
        ∑ p ∈ S1_set, ∑ q ∈ Qw, if q ∣ w - p then 1 else 0 := by
      have hsub : G_ge2 ∪ G_one ⊆ S1_set := fun p hp => by
        rcases Finset.mem_union.1 hp with h | h
        · exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 h).1).1
        · exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 h).1).1
      calc ∑ p ∈ G_ge2 ∪ G_one, (F_mid (w - p)).card
          ≤ ∑ p ∈ G_ge2 ∪ G_one, ∑ q ∈ Qw, if q ∣ w - p then 1 else 0 := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpG : p ∈ Good := by
              rcases Finset.mem_union.1 hp with h | h <;> exact (Finset.mem_filter.1 h).1
            rw [← Finset.card_filter]
            refine Finset.card_le_card fun q hq => ?_
            exact Finset.mem_filter.2 ⟨((hgood_props p hpG).2.2.2.2 q hq).1,
              (mem_gPrimeFactors.1 (Finset.mem_filter.1 hq).1).2.2⟩
        _ ≤ ∑ p ∈ S1_set, ∑ q ∈ Qw, if q ∣ w - p then 1 else 0 :=
            Finset.sum_le_sum_of_subset hsub
    have h3 : ∑ p ∈ S1_set, ∑ q ∈ Qw, (if q ∣ w - p then 1 else 0) = ∑ q ∈ Qw, S2 q := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.card_filter]
      congr 1; ext p
      simp only [S1_set, Finset.mem_filter]; tauto
    omega
  -- Step 4: G_one.card ≤ S3 via injective map p ↦ ((u, m_bi), q₁)
  have hS3_ge : G_one.card ≤ S3 := by
    have hex : ∀ p ∈ G_one, ∃ t ∈ (chenBilinIdx Xtilde z y).filter
        (fun t => ∀ r ∈ chenSiftPrimes w z', ¬ r ∣ w - t.1.1 * t.1.2 * t.2),
        t.1.1 * t.1.2 * t.2 = w - p := by
      intro p hp
      have hpG := (Finset.mem_filter.1 hp).1
      have hpNP2 := (Finset.mem_filter.1 hp).2.1
      have hpF1 := (Finset.mem_filter.1 hp).2.2
      rcases hgood_props p hpG with ⟨hpB, hwp0, hpz', hpf_ge, hmid⟩
      set n := w - p
      set F_hi := (gPrimeFactors n).filter (fun r => y ≤ gnorm r)
      obtain ⟨q₁, hq₁_eq⟩ := Finset.card_eq_one.1 hpF1
      have hq₁_mid : q₁ ∈ F_mid n := by rw [hq₁_eq]; simp
      have hq₁_pf : q₁ ∈ gPrimeFactors n := (Finset.mem_filter.1 hq₁_mid).1
      have hq₁_pp : IsPrimaryPrime q₁ := (mem_gPrimeFactors.1 hq₁_pf).2.1
      have hq₁_lt : gnorm q₁ < y := (Finset.mem_filter.1 hq₁_mid).2
      have hq₁_ge : z ≤ gnorm q₁ := (hpf_ge q₁ hq₁_pf).1
      have hq₁_val : gVal n q₁ = 1 := (hmid q₁ hq₁_mid).2
      -- Show ∑ r ∈ F_hi, gVal n r = 2
      have hhi_sum : ∑ r ∈ F_hi, gVal n r = 2 := by
        have hΩ_ge3 : 3 ≤ ∑ r ∈ gPrimeFactors n, gVal n r := by
          by_contra hle2; push Not at hle2
          exact hpNP2 (isGaussianP2_of_omega_le_two hwp0 (by omega))
        have hdisj : Disjoint (F_mid n) F_hi := Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
        have hunion : F_mid n ∪ F_hi = gPrimeFactors n := by
          ext r; simp only [F_mid, F_hi, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; by_cases hlt : gnorm r < y
            · exact Or.inl ⟨h, hlt⟩
            · exact Or.inr ⟨h, by omega⟩
        have hpart : ∑ r ∈ gPrimeFactors n, gVal n r =
            (∑ r ∈ F_mid n, gVal n r) + (∑ r ∈ F_hi, gVal n r) := by
          rw [← Finset.sum_union hdisj, hunion]
        have hmid1 : ∑ r ∈ F_mid n, gVal n r = 1 := by rw [hq₁_eq, Finset.sum_singleton, hq₁_val]
        have hhi_le : ∑ r ∈ F_hi, gVal n r ≤ 2 := hgood_hi p hpG
        omega
      -- Extract q₂, q₃ ∈ F_hi with y ≤ gnorm q₂ ≤ gnorm q₃ and ∏ r ∈ F_hi, r ^ gVal n r = q₂ * q₃
      have hval_hi_pos : ∀ r ∈ F_hi, 1 ≤ gVal n r := fun r hr => by
        have hrm := mem_gPrimeFactors.1 (Finset.mem_filter.1 hr).1
        exact (gVal_pos_iff hwp0 hrm.2.1.2).2 hrm.2.2
      have hhi_card_le : F_hi.card ≤ 2 := by
        have : F_hi.card ≤ ∑ r ∈ F_hi, gVal n r := by
          calc F_hi.card = ∑ _r ∈ F_hi, 1 := by simp
            _ ≤ ∑ r ∈ F_hi, gVal n r := Finset.sum_le_sum hval_hi_pos
        omega
      have hhi_ne0 : F_hi.card ≠ 0 := by
        intro hc0; rw [Finset.card_eq_zero.1 hc0, Finset.sum_empty] at hhi_sum; omega
      have hex_q23 : ∃ q₂ q₃ : GaussianInt,
          IsPrimaryPrime q₂ ∧ IsPrimaryPrime q₃ ∧ y ≤ gnorm q₂ ∧ gnorm q₂ ≤ gnorm q₃ ∧
          ∏ r ∈ F_hi, r ^ gVal n r = q₂ * q₃ := by
        by_cases hc1 : F_hi.card = 1
        · obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.1 hc1
          have ha_mem : a ∈ F_hi := by rw [ha_eq]; simp
          have ha_pp : IsPrimaryPrime a := (mem_gPrimeFactors.1 (Finset.mem_filter.1 ha_mem).1).2.1
          have ha_ge : y ≤ gnorm a := (Finset.mem_filter.1 ha_mem).2
          rw [ha_eq, Finset.sum_singleton] at hhi_sum
          refine ⟨a, a, ha_pp, ha_pp, ha_ge, le_rfl, ?_⟩
          rw [ha_eq, Finset.prod_singleton, hhi_sum, sq]
        · have hc2 : F_hi.card = 2 := by omega
          obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.1 hc2
          have ha_mem : a ∈ F_hi := by rw [hab_eq]; simp
          have hb_mem : b ∈ F_hi := by rw [hab_eq]; simp
          have ha_pp : IsPrimaryPrime a := (mem_gPrimeFactors.1 (Finset.mem_filter.1 ha_mem).1).2.1
          have hb_pp : IsPrimaryPrime b := (mem_gPrimeFactors.1 (Finset.mem_filter.1 hb_mem).1).2.1
          have ha_ge : y ≤ gnorm a := (Finset.mem_filter.1 ha_mem).2
          have hb_ge : y ≤ gnorm b := (Finset.mem_filter.1 hb_mem).2
          have hva := hval_hi_pos a ha_mem
          have hvb := hval_hi_pos b hb_mem
          rw [hab_eq, Finset.sum_pair hab] at hhi_sum
          have hva1 : gVal n a = 1 := by omega
          have hvb1 : gVal n b = 1 := by omega
          have hprod : ∏ r ∈ F_hi, r ^ gVal n r = a * b := by
            rw [hab_eq, Finset.prod_pair hab, hva1, hvb1, pow_one, pow_one]
          rcases le_total (gnorm a) (gnorm b) with hle | hle
          · exact ⟨a, b, ha_pp, hb_pp, ha_ge, hle, hprod⟩
          · exact ⟨b, a, hb_pp, ha_pp, hb_ge, hle, by rw [hprod, mul_comm]⟩
      obtain ⟨q₂, q₃, hq₂_pp, hq₃_pp, hq₂_ge, hq₂₃, hprod_hi⟩ := hex_q23
      set m_bi := primary (q₂ * q₃)
      have hm_prim : IsPrimary m_bi :=
        isPrimary_primary (mul_ne_zero (isPrimary_ne_zero hq₂_pp.1) (isPrimary_ne_zero hq₃_pp.1))
      have hm_chen : IsChenBimodule y m_bi := ⟨hm_prim, q₂, q₃, hq₂_pp, hq₃_pp, hq₂_ge, hq₂₃, rfl⟩
      -- Relate n to m_bi * q₁
      have hass_n : Associated (m_bi * q₁) n := by
        have hdisj : Disjoint (F_mid n) F_hi := Finset.disjoint_filter.2 fun _ _ h1 h2 => by omega
        have hunion : F_mid n ∪ F_hi = gPrimeFactors n := by
          ext r; simp only [F_mid, F_hi, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; by_cases hlt : gnorm r < y
            · exact Or.inl ⟨h, hlt⟩
            · exact Or.inr ⟨h, by omega⟩
        have hprod_all : ∏ r ∈ gPrimeFactors n, r ^ gVal n r = q₁ * (q₂ * q₃) := by
          rw [← hunion, Finset.prod_union hdisj, hq₁_eq, Finset.prod_singleton, hq₁_val, pow_one, hprod_hi]
        have h1 : Associated (m_bi * q₁) ((q₂ * q₃) * q₁) :=
          (primary_associated (q₂ * q₃)).mul_right q₁
        have h2 : Associated ((q₂ * q₃) * q₁) (∏ r ∈ gPrimeFactors n, r ^ gVal n r) := by
          rw [hprod_all, mul_comm]
        exact h1.trans (h2.trans (associated_prod_gPrimeFactors n hwp0).symm)
      rcases hass_n with ⟨u, hu⟩
      have hn_eq : (u : GaussianInt) * m_bi * q₁ = n := by
        calc (u : GaussianInt) * m_bi * q₁ = (m_bi * q₁) * (u : GaussianInt) := by ring
          _ = n := hu
      have hgn_prod : gnorm m_bi * gnorm q₁ = gnorm n := by
        have h1 := congrArg gnorm hn_eq
        rw [gnorm_mul, gnorm_mul, gnorm_unit u.isUnit, one_mul] at h1
        exact h1
      have hgn_le : gnorm m_bi * gnorm q₁ ≤ Xtilde := hgn_prod ▸ hshift p hpB
      have hm_le : gnorm m_bi ≤ Xtilde :=
        le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < gnorm q₁)) hgn_le
      refine ⟨(((u : GaussianInt), m_bi), q₁), Finset.mem_filter.2 ⟨?_, ?_⟩, hn_eq⟩
      · refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨?_, ?_⟩, ?_⟩,
          hm_chen, hq₁_pp, hq₁_ge, hq₁_lt, hgn_le⟩
        · exact (mem_gUnits_iff _).2 u.isUnit
        · exact mem_gPrimaryBall.2 ⟨hm_prim, hm_le⟩
        · exact mem_gPrimaryBall.2 ⟨hq₁_pp.1, hq₁_lt.le⟩
      · intro r hr hdiv
        have hr_mem := Finset.mem_filter.1 hr
        have hr_pp : IsPrimaryPrime r := (mem_gPrimaryPrimes.1 hr_mem.1).1
        have hr_le : gnorm r ≤ z' - 1 := (mem_gPrimaryPrimes.1 hr_mem.1).2
        have hwp_sub : w - (u : GaussianInt) * m_bi * q₁ = p := by
          rw [hn_eq]; dsimp only [n]; ring
        rw [hwp_sub] at hdiv
        have hp_prime : Prime p := (mem_gPrimeBall.1 hpB).1
        obtain ⟨k, hk⟩ := hdiv
        have hku : IsUnit k := by
          rcases hp_prime.irreducible.isUnit_or_isUnit hk with h1 | h2
          · exact absurd h1 hr_pp.2.not_isUnit
          · exact h2
        have hgn_eq : gnorm p = gnorm r := by
          rw [hk, gnorm_mul, gnorm_unit hku, mul_one]
        have hr_ge2 : 2 ≤ gnorm r := gnorm_prime_ge_two hr_pp.2
        omega
    choose f hf_mem hf_eq using hex
    refine Finset.card_le_card_of_injOn (fun p => if hp : p ∈ G_one then f p hp else ((1, 1), 1)) ?_ ?_
    · intro p hp; simp only [Finset.mem_coe] at hp ⊢; rw [dif_pos hp]; exact hf_mem p hp
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe] at hp₁ hp₂
      dsimp only at heq
      rw [dif_pos hp₁, dif_pos hp₂] at heq
      have h1 := hf_eq p₁ hp₁
      have h2 := hf_eq p₂ hp₂
      rw [heq] at h1
      have hsub : w - p₁ = w - p₂ := h1.symm.trans h2
      have := congrArg (fun x => w - x) hsub
      simpa using this
  -- Step 5: Combine all 4 Nat inequalities into the target ℝ inequality!
  have hS1_le : S1 ≤ Good.card + Bad.card := by
    have hsub : S1_set ⊆ Good ∪ Bad := fun p hp => by
      by_cases hb : p ∈ Bad
      · exact Finset.mem_union_right _ hb
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hp, hb⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hS1_real : (S1 : ℝ) ≤ (P2 : ℝ) + (G_one.card : ℝ) + (G_ge2.card : ℝ) + (Bad.card : ℝ) := by
    have hnat : S1 ≤ P2 + G_one.card + G_ge2.card + Bad.card := by omega
    exact_mod_cast hnat
  have hS2_real : 2 * (G_ge2.card : ℝ) + (G_one.card : ℝ) ≤ ∑ q ∈ Qw, (S2 q : ℝ) := by
    exact_mod_cast hS2_ge
  have hS3_real : (G_one.card : ℝ) ≤ (S3 : ℝ) := by exact_mod_cast hS3_ge
  linarith only [hS1_real, hS2_real, hS3_real]

/-! ### Section 3: Elementary `O(X^{7/8})` Bound on `chenBad` -/

/-- Number of primary prime factors of a nonzero `w` is at most `gnorm w` (in fact `2 * log (gnorm w)`). -/
lemma card_gPrimeFactors_le_two_mul_log {w : GaussianInt} (hw : 2 ≤ gnorm w) :
    ((gPrimeFactors w).card : ℝ) ≤ 2 * Real.log (gnorm w : ℝ) := by
  have hw0 : w ≠ 0 := (gnorm_pos_iff w).1 (by omega)
  have hpow : 2 ^ (gPrimeFactors w).card ≤ gnorm w := by
    calc 2 ^ (gPrimeFactors w).card = ∏ _p ∈ gPrimeFactors w, 2 := by simp
      _ ≤ ∏ p ∈ gPrimeFactors w, gnorm p ^ gVal w p := by
          refine Finset.prod_le_prod' fun p hp => ?_
          have hpm := mem_gPrimeFactors.1 hp
          have h2 : 2 ≤ gnorm p := gnorm_prime_ge_two hpm.2.1.2
          have hv : 1 ≤ gVal w p := (gVal_pos_iff hw0 hpm.2.1.2).2 hpm.2.2
          calc 2 ≤ gnorm p := h2
            _ = gnorm p ^ 1 := (pow_one _).symm
            _ ≤ gnorm p ^ gVal w p := Nat.pow_le_pow_right (by omega) hv
      _ = gnorm w := (gnorm_eq_prod_gPrimeFactors hw0).symm
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ (gPrimeFactors w).card : ℕ) : ℝ))
    (by exact_mod_cast hpow : ((2 ^ (gPrimeFactors w).card : ℕ) : ℝ) ≤ (gnorm w : ℝ))
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  nlinarith only [hlog, hlog2, (Nat.cast_nonneg (gPrimeFactors w).card : (0 : ℝ) ≤ (gPrimeFactors w).card)]

/-- Elementary upper bound on `chenBad`: `O(z' + log X + X / z + y * √X / z + y)`. -/
theorem chen_bad_card_bound (w : GaussianInt) (X z z' y : ℕ)
    (hw : 2 ≤ gnorm w) (hwX : gnorm w ≤ X) (hz : 2 ≤ z) (hzy : z ≤ y) (hz' : 1 ≤ z') :
    ((chenBad w X z z' y).card : ℝ) ≤
      1 + 81 * (z' : ℝ) + 8 * Real.log (X : ℝ) +
      320 * (X : ℝ) / (z : ℝ) +
      200 * (y : ℝ) * Real.sqrt (X : ℝ) / (z : ℝ) +
      580 * (y : ℝ) := by
  set B1 := (gPrimeBall X).filter (fun p => w - p = 0)
  set B2 := (gPrimeBall X).filter (fun p => gnorm p < z')
  set B3 := (gPrimeBall X).filter (fun p => ∃ r ∈ gPrimeFactors w, r ∣ w - p)
  set B4 := (gPrimeBall X).filter (fun p => ∃ q ∈ gPrimeAnnulus z y, q ^ 2 ∣ w - p)
  have hsub : chenBad w X z z' y ⊆ B1 ∪ (B2 ∪ (B3 ∪ B4)) := by
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hpB, h1 | h2 | h3 | h4⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hpB, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hpB, h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_filter.2 ⟨hpB, h3⟩)))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨hpB, h4⟩)))
  have hcard_split : ((chenBad w X z z' y).card : ℝ) ≤
      (B1.card : ℝ) + (B2.card : ℝ) + (B3.card : ℝ) + (B4.card : ℝ) := by
    have hnat : (chenBad w X z z' y).card ≤ B1.card + B2.card + B3.card + B4.card := by
      calc (chenBad w X z z' y).card ≤ (B1 ∪ (B2 ∪ (B3 ∪ B4))).card := Finset.card_le_card hsub
        _ ≤ B1.card + (B2 ∪ (B3 ∪ B4)).card := Finset.card_union_le _ _
        _ ≤ B1.card + (B2.card + (B3 ∪ B4).card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ ≤ B1.card + (B2.card + (B3.card + B4.card)) :=
            Nat.add_le_add_left (Nat.add_le_add_left (Finset.card_union_le _ _) _) _
        _ = B1.card + B2.card + B3.card + B4.card := by omega
    exact_mod_cast hnat
  -- Bound B1 ≤ 1
  have hB1 : (B1.card : ℝ) ≤ 1 := by
    have h1 : B1 ⊆ {w} := fun p hp => by
      have h0 := (Finset.mem_filter.1 hp).2
      rw [Finset.mem_singleton]; exact (sub_eq_zero.1 h0).symm
    exact_mod_cast (Finset.card_le_card h1).trans (by simp)
  -- Bound B2 ≤ 81 * z'
  have hB2 : (B2.card : ℝ) ≤ 81 * (z' : ℝ) := by
    have h1 : B2 ⊆ gBallPos z' := fun p hp => by
      have hB := (Finset.mem_filter.1 hp).1
      have hlt := (Finset.mem_filter.1 hp).2
      exact mem_gBallPos.2 ⟨(mem_gPrimeBall.1 hB).1.ne_zero, hlt.le⟩
    have h2 : (B2.card : ℝ) ≤ ((gBallPos z').card : ℝ) := by exact_mod_cast Finset.card_le_card h1
    rw [card_gBallPos, Nat.cast_mul, Nat.cast_ofNat] at h2
    have h3 : ((gPrimaryBall z').card : ℝ) ≤ 20 * (z' : ℝ) := card_gPrimaryBall_le_twenty hz'
    linarith only [h2, h3, (by exact_mod_cast hz' : (1 : ℝ) ≤ (z' : ℝ))]
  -- Bound B3 ≤ 8 * log X
  have hB3 : (B3.card : ℝ) ≤ 8 * Real.log (X : ℝ) := by
    have h1 : B3 ⊆ (gPrimeFactors w).biUnion (fun r => gUnits.image (fun u => u * r)) := by
      intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hpB, r, hrw, hrdvd⟩
      have hr_m := mem_gPrimeFactors.1 hrw
      have hp_p : Prime p := (mem_gPrimeBall.1 hpB).1
      have hrp : r ∣ p := by
        have hsub' : r ∣ w - (w - p) := dvd_sub hr_m.2.2 hrdvd
        simpa using hsub'
      obtain ⟨k, hk⟩ := hrp
      have hku : IsUnit k := by
        rcases hp_p.irreducible.isUnit_or_isUnit hk with h1 | h2
        · exact absurd h1 hr_m.2.1.2.not_isUnit
        · exact h2
      refine Finset.mem_biUnion.2 ⟨r, hrw, Finset.mem_image.2 ⟨k, (mem_gUnits_iff k).2 hku, ?_⟩⟩
      rw [mul_comm, hk]
    have hcard : B3.card ≤ 4 * (gPrimeFactors w).card := by
      calc B3.card ≤ ((gPrimeFactors w).biUnion (fun r => gUnits.image (fun u => u * r))).card :=
            Finset.card_le_card h1
        _ ≤ ∑ r ∈ gPrimeFactors w, (gUnits.image (fun u => u * r)).card := Finset.card_biUnion_le
        _ ≤ ∑ _r ∈ gPrimeFactors w, 4 := Finset.sum_le_sum fun r _ =>
            (Finset.card_image_le).trans (by rw [card_gUnits])
        _ = 4 * (gPrimeFactors w).card := by simp [mul_comm]
    have hcard_r : (B3.card : ℝ) ≤ 4 * ((gPrimeFactors w).card : ℝ) := by exact_mod_cast hcard
    have hpf := card_gPrimeFactors_le_two_mul_log hw
    have hlog_le : Real.log (gnorm w : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < gnorm w)) (by exact_mod_cast hwX)
    linarith only [hcard_r, hpf, hlog_le]
  -- Bound B4 via congruence_disk_card and sum_gPrimeAnnulus_inv_sq_le
  have hB4 : (B4.card : ℝ) ≤
      320 * (X : ℝ) / (z : ℝ) + 200 * (y : ℝ) * Real.sqrt (X : ℝ) / (z : ℝ) + 580 * (y : ℝ) := by
    have h1 : B4 ⊆ (gPrimeAnnulus z y).biUnion (fun q => (gBall X).filter (fun p => q ^ 2 ∣ p - w)) := by
      intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hpB, q, hq, hdvd⟩
      refine Finset.mem_biUnion.2 ⟨q, hq, Finset.mem_filter.2 ⟨mem_gBall.2 (mem_gPrimeBall.1 hpB).2, ?_⟩⟩
      have : p - w = -(w - p) := by ring
      rw [this]; exact dvd_neg.2 hdvd
    have hsum_nat : B4.card ≤ ∑ q ∈ gPrimeAnnulus z y, ((gBall X).filter (fun p => q ^ 2 ∣ p - w)).card :=
      (Finset.card_le_card h1).trans Finset.card_biUnion_le
    have hsum_r : (B4.card : ℝ) ≤
        ∑ q ∈ gPrimeAnnulus z y, (((gBall X).filter (fun p => q ^ 2 ∣ p - w)).card : ℝ) := by
      exact_mod_cast hsum_nat
    have hterm : ∀ q ∈ gPrimeAnnulus z y,
        (((gBall X).filter (fun p => q ^ 2 ∣ p - w)).card : ℝ) ≤
          4 * (X : ℝ) / ((gnorm q : ℝ) ^ 2) + 10 * Real.sqrt (X : ℝ) / (z : ℝ) + 29 := by
      intro q hq
      have hqm := Finset.mem_filter.1 hq
      have hqp := (mem_gPrimaryPrimes.1 hqm.1).1
      have hq_ge : (z : ℝ) ≤ (gnorm q : ℝ) := by exact_mod_cast hqm.2
      have hz2_r : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
      have hq_pos : (0 : ℝ) < (gnorm q : ℝ) := by linarith only [hq_ge, hz2_r]
      have hd0 : q ^ 2 ≠ 0 := pow_ne_zero 2 (isPrimary_ne_zero hqp.1)
      have hdisk := (abs_le.1 (congruence_disk_card X hd0 w)).2
      rw [gnorm_pow, Nat.cast_pow] at hdisk
      have hpi : Real.pi * (X : ℝ) / ((gnorm q : ℝ) ^ 2) ≤ 4 * (X : ℝ) / ((gnorm q : ℝ) ^ 2) := by
        have hpi4 : Real.pi ≤ 4 := le_trans Real.pi_lt_four.le le_rfl
        have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpi4 hXnn) (sq_nonneg _)
      have hsqrt : Real.sqrt ((X : ℝ) / ((gnorm q : ℝ) ^ 2)) ≤ Real.sqrt (X : ℝ) / (z : ℝ) := by
        rw [Real.sqrt_div (Nat.cast_nonneg X), Real.sqrt_sq hq_pos.le]
        exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
          (by exact_mod_cast (by omega : 0 < z)) hq_ge
      have h10 : 10 * Real.sqrt ((X : ℝ) / ((gnorm q : ℝ) ^ 2)) ≤ 10 * Real.sqrt (X : ℝ) / (z : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hsqrt (by norm_num : (0 : ℝ) ≤ 10)
        have hrew : 10 * (Real.sqrt (X : ℝ) / (z : ℝ)) = 10 * Real.sqrt (X : ℝ) / (z : ℝ) := by ring
        linarith only [h, hrew]
      linarith only [hdisk, hpi, h10]
    have hsum_bd := hsum_r.trans (Finset.sum_le_sum hterm)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_bd
    have hp1 : ∑ q ∈ gPrimeAnnulus z y, 4 * (X : ℝ) / ((gnorm q : ℝ) ^ 2) ≤ 320 * (X : ℝ) / (z : ℝ) := by
      have hrew : ∑ q ∈ gPrimeAnnulus z y, 4 * (X : ℝ) / ((gnorm q : ℝ) ^ 2) =
          (4 * (X : ℝ)) * ∑ q ∈ gPrimeAnnulus z y, (1 : ℝ) / ((gnorm q : ℝ) ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hrew]
      have hinv := sum_gPrimeAnnulus_inv_sq_le z y hz hzy
      have h1 := mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℝ) ≤ 4 * (X : ℝ))
      have hrew2 : 4 * (X : ℝ) * (80 / (z : ℝ)) = 320 * (X : ℝ) / (z : ℝ) := by ring
      linarith only [h1, hrew2]
    have hann_card : ((gPrimeAnnulus z y).card : ℝ) ≤ 20 * (y : ℝ) := by
      have hsub_y : gPrimeAnnulus z y ⊆ gPrimaryBall y := fun q hq => by
        have h1 := mem_gPrimaryPrimes.1 (Finset.mem_filter.1 hq).1
        exact mem_gPrimaryBall.2 ⟨h1.1.1, by omega⟩
      have hle : ((gPrimeAnnulus z y).card : ℝ) ≤ ((gPrimaryBall y).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_y
      exact hle.trans (card_gPrimaryBall_le_twenty (by omega))
    have hp2 : ∑ _q ∈ gPrimeAnnulus z y, 10 * Real.sqrt (X : ℝ) / (z : ℝ) ≤
        200 * (y : ℝ) * Real.sqrt (X : ℝ) / (z : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hmul := mul_le_mul_of_nonneg_right hann_card
        (by positivity : 0 ≤ 10 * Real.sqrt (X : ℝ) / (z : ℝ))
      have hrew2 : 20 * (y : ℝ) * (10 * Real.sqrt (X : ℝ) / (z : ℝ)) =
          200 * (y : ℝ) * Real.sqrt (X : ℝ) / (z : ℝ) := by ring
      linarith only [hmul, hrew2]
    have hp3 : ∑ _q ∈ gPrimeAnnulus z y, (29 : ℝ) ≤ 580 * (y : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      linarith only [hann_card]
    linarith only [hsum_bd, hp1, hp2, hp3]
  linarith only [hcard_split, hB1, hB2, hB3, hB4]

/-! ### Section 4: General Lipschitz Mertens-Bucketing Upper Bound -/

/-- General Mertens-bucketing upper bound for `∑_{p ∈ gPrimeAnnulus w_lo w_hi} f(log N(p) / log Y) / N(p)`
for any nonnegative, bounded, `L`-Lipschitz function `f` on `[a, b]`. -/
theorem sum_gPrimeAnnulus_comp_le :
    ∃ C_b : ℝ, 1 ≤ C_b ∧ ∀ (Y a b F_max L : ℝ) (M w_lo w_hi : ℕ),
      Real.exp 2 ≤ Y → 0 < a → a ≤ b → 2 ≤ Y ^ a →
      Y ^ a ≤ (w_lo : ℝ) → (w_hi : ℝ) ≤ Y ^ b →
      1 ≤ M → 0 ≤ F_max → 0 ≤ L →
      ∀ f : ℝ → ℝ,
        (∀ t ∈ Set.Icc a b, 0 ≤ f t ∧ f t ≤ F_max) →
        (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ L * |x - y|) →
        ∑ p ∈ gPrimeAnnulus w_lo w_hi,
            (1 / (gnorm p : ℝ)) * f (Real.log (gnorm p : ℝ) / Real.log Y) ≤
          (∫ t in a..b, f t / t) +
          2 * L * ((b - a) / (M : ℝ)) * Real.log (b / a) +
          (M : ℝ) * (F_max + L * ((b - a) / (M : ℝ))) * (C_b / (a * Real.log Y)) := by
  obtain ⟨C_m, hCm, hmert⟩ := gMertens_sum_inv_error
  refine ⟨C_m + 1, by linarith only [hCm], fun Y a b F_max L M w_lo w_hi hY ha hab hYa hw_lo hw_hi hM hFmax hL f hf_bd hf_lip => ?_⟩
  have hY_pos : 0 < Y := lt_of_lt_of_le (Real.exp_pos 2) hY
  have hlogY : 2 ≤ Real.log Y := by
    have h := Real.log_le_log (Real.exp_pos 2) hY
    rwa [Real.log_exp] at h
  have hlogY_pos : 0 < Real.log Y := by linarith only [hlogY]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  by_cases heq : a = b
  · subst heq
    have hw_ge : w_hi ≤ w_lo := by
      have : (w_hi : ℝ) ≤ (w_lo : ℝ) := hw_hi.trans hw_lo
      exact_mod_cast this
    have hemp : gPrimeAnnulus w_lo w_hi = ∅ := by
      ext p; simp only [gPrimeAnnulus, Finset.mem_filter, mem_gPrimaryPrimes, Finset.notMem_empty, iff_false]
      rintro ⟨⟨hpp, h1⟩, h2⟩
      have hgp2 : 2 ≤ gnorm p := gnorm_prime_ge_two hpp.2
      omega
    rw [hemp, Finset.sum_empty, intervalIntegral.integral_same]
    have hnn : 0 ≤ (M : ℝ) * (F_max + L * ((a - a) / (M : ℝ))) * ((C_m + 1) / (a * Real.log Y)) := by
      simp only [sub_self, zero_div, mul_zero]; positivity
    have hzero : 0 + 2 * L * ((a - a) / (M : ℝ)) * Real.log (a / a) = 0 := by ring
    linarith only [hnn, hzero]
  have hab_lt : a < b := lt_of_le_of_ne hab heq
  set Δ : ℝ := (b - a) / (M : ℝ)
  have hΔ_pos : 0 < Δ := div_pos (sub_pos.2 hab_lt) hM_pos
  let x : ℕ → ℝ := fun j => a + (j : ℝ) * Δ
  let u : ℕ → ℕ := fun j => ⌈Y ^ (x j)⌉₊
  have hx0 : x 0 = a := by simp [x]
  have hxM : x M = b := by dsimp only [x, Δ]; field_simp [hM_pos.ne']; ring
  have hx_mem : ∀ j ≤ M, x j ∈ Set.Icc a b := fun j hj => by
    have hj_r : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj
    constructor
    · dsimp only [x]
      have hnn : 0 ≤ (j : ℝ) * Δ := by positivity
      linarith only [hnn]
    · dsimp only [x, Δ]
      have h1 : (j : ℝ) * ((b - a) / (M : ℝ)) ≤ (M : ℝ) * ((b - a) / (M : ℝ)) :=
        mul_le_mul_of_nonneg_right hj_r hΔ_pos.le
      have h2 : (M : ℝ) * ((b - a) / (M : ℝ)) = b - a := by field_simp [hM_pos.ne']
      linarith only [h1, h2]
  have hx_step : ∀ j, x (j + 1) = x j + Δ := fun j => by
    dsimp only [x]; push_cast; ring
  have hY1 : 1 ≤ Y := le_trans (by have := Real.add_one_le_exp (2 : ℝ); linarith only [this]) hY
  have hu_mono : ∀ j, u j ≤ u (j + 1) := fun j => by
    refine Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hY1 ?_)
    rw [hx_step]; linarith only [hΔ_pos]
  have hu_ge2 : ∀ j, 2 ≤ u j := fun j => by
    have h1 : (2 : ℝ) ≤ Y ^ (x j) := hYa.trans (Real.rpow_le_rpow_of_exponent_le hY1 (by
      dsimp only [x]
      have hnn : 0 ≤ (j : ℝ) * Δ := by positivity
      linarith only [hnn]))
    have h2 : (2 : ℝ) ≤ (u j : ℝ) := h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  have hu_le_of_le : ∀ {i j : ℕ}, i ≤ j → u i ≤ u j := fun {i j} hij => by
    refine Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hY1 ?_)
    dsimp only [x]
    have hij_r : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    nlinarith only [hij_r, hΔ_pos]
  have hu0_le : u 0 ≤ w_lo := by
    dsimp only [u]; rw [hx0]; exact Nat.ceil_le.2 hw_lo
  have hwhi_le : w_hi ≤ u M := by
    dsimp only [u]; rw [hxM]
    exact_mod_cast (hw_hi.trans (Nat.le_ceil (Y ^ b)))
  -- Cover gPrimeAnnulus w_lo w_hi by disjoint buckets gPrimeAnnulus (u j) (u (j + 1))
  have hcov : gPrimeAnnulus w_lo w_hi ⊆ (Finset.range M).biUnion (fun j => gPrimeAnnulus (u j) (u (j + 1))) := by
    intro p hp
    have h1 := (Finset.mem_filter.1 hp).1
    have hlo : w_lo ≤ gnorm p := (Finset.mem_filter.1 hp).2
    have hhi : gnorm p < w_hi := by
      have hpp := (mem_gPrimaryPrimes.1 h1).1
      have hle := (mem_gPrimaryPrimes.1 h1).2
      have hgp2 : 2 ≤ gnorm p := gnorm_prime_ge_two hpp.2
      omega
    have hge0 : u 0 ≤ gnorm p := le_trans hu0_le hlo
    have hltM : gnorm p < u M := lt_of_lt_of_le hhi hwhi_le
    -- Find largest j < M with u j ≤ gnorm p
    have hex_j : ∃ j < M, u j ≤ gnorm p ∧ gnorm p < u (j + 1) := by
      have hS_ne : ((Finset.range M).filter (fun j => u j ≤ gnorm p)).Nonempty :=
        ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hge0⟩⟩
      set j := ((Finset.range M).filter (fun j => u j ≤ gnorm p)).max' hS_ne
      have hj_mem := Finset.max'_mem _ hS_ne
      have hj_lt : j < M := Finset.mem_range.1 (Finset.mem_filter.1 hj_mem).1
      have hj_le : u j ≤ gnorm p := (Finset.mem_filter.1 hj_mem).2
      refine ⟨j, hj_lt, hj_le, ?_⟩
      by_cases hlast : j + 1 = M
      · rwa [hlast]
      · by_contra hge; push Not at hge
        have hmem1 : j + 1 ∈ (Finset.range M).filter (fun i => u i ≤ gnorm p) :=
          Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hge⟩
        have := Finset.le_max' _ (j + 1) hmem1
        omega
    obtain ⟨j, hj, hlo_j, hhi_j⟩ := hex_j
    exact Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj,
      Finset.mem_filter.2 ⟨mem_gPrimaryPrimes.2 ⟨(mem_gPrimaryPrimes.1 h1).1, by omega⟩, hlo_j⟩⟩
  have hterm_nn : ∀ p ∈ (Finset.range M).biUnion (fun j => gPrimeAnnulus (u j) (u (j + 1))),
      0 ≤ (1 / (gnorm p : ℝ)) * f (Real.log (gnorm p : ℝ) / Real.log Y) := by
    intro p hp
    rcases Finset.mem_biUnion.1 hp with ⟨j, hj, hpj⟩
    have hj_lt := Finset.mem_range.1 hj
    have hlo_p : u j ≤ gnorm p := (Finset.mem_filter.1 hpj).2
    have hhi_p : gnorm p < u (j + 1) := by
      have hpp := (mem_gPrimaryPrimes.1 (Finset.mem_filter.1 hpj).1).2
      have h2 := hu_ge2 (j + 1); omega
    have hY_lo : Y ^ (x j) ≤ (gnorm p : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hlo_p)
    have hY_hi : (gnorm p : ℝ) < Y ^ (x (j + 1)) := Nat.lt_ceil.1 hhi_p
    have htp_lo : x j ≤ Real.log (gnorm p : ℝ) / Real.log Y := by
      rw [le_div_iff₀ hlogY_pos]
      have h := Real.log_le_log (Real.rpow_pos_of_pos hY_pos _) hY_lo
      rwa [Real.log_rpow hY_pos] at h
    have htp_hi : Real.log (gnorm p : ℝ) / Real.log Y ≤ x (j + 1) := by
      rw [div_le_iff₀ hlogY_pos]
      have hgp_pos : (0 : ℝ) < (gnorm p : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hY_pos _) hY_lo
      have h := Real.log_le_log hgp_pos hY_hi.le
      rwa [Real.log_rpow hY_pos] at h
    have htp_mem : Real.log (gnorm p : ℝ) / Real.log Y ∈ Set.Icc a b :=
      ⟨le_trans (hx_mem j (by omega)).1 htp_lo, le_trans htp_hi (hx_mem (j + 1) (by omega)).2⟩
    exact mul_nonneg (by positivity) (hf_bd _ htp_mem).1
  have hsum_cov : ∑ p ∈ gPrimeAnnulus w_lo w_hi,
        (1 / (gnorm p : ℝ)) * f (Real.log (gnorm p : ℝ) / Real.log Y) ≤
      ∑ j ∈ Finset.range M, ∑ p ∈ gPrimeAnnulus (u j) (u (j + 1)),
        (1 / (gnorm p : ℝ)) * f (Real.log (gnorm p : ℝ) / Real.log Y) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hcov (fun p hp _ => hterm_nn p hp)).trans ?_
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range M) : Set ℕ) (fun j => gPrimeAnnulus (u j) (u (j + 1))) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro p hpi hpj
      have hi_lo : u i ≤ gnorm p := (Finset.mem_filter.1 hpi).2
      have hi_hi : gnorm p < u (i + 1) := by
        have := (mem_gPrimaryPrimes.1 (Finset.mem_filter.1 hpi).1).2; have := hu_ge2 (i + 1); omega
      have hj_lo : u j ≤ gnorm p := (Finset.mem_filter.1 hpj).2
      have hj_hi : gnorm p < u (j + 1) := by
        have := (mem_gPrimaryPrimes.1 (Finset.mem_filter.1 hpj).1).2; have := hu_ge2 (j + 1); omega
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have := hu_le_of_le (show i + 1 ≤ j by omega); omega
      · have := hu_le_of_le (show j + 1 ≤ i by omega); omega
    rw [Finset.sum_biUnion hdisj]
  -- Continuity of f / id on [a, b]
  have hf_cont : ContinuousOn f (Set.Icc a b) := by
    intro t ht
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / (L + 1), by positivity, fun s hs hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    calc |f s - f t| ≤ L * |s - t| := hf_lip s hs t ht
      _ ≤ (L + 1) * |s - t| := mul_le_mul_of_nonneg_right (by linarith only) (abs_nonneg _)
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hdist (by positivity)
      _ = ε := by field_simp [show L + 1 ≠ 0 by positivity]
  have hfdiv_cont : ContinuousOn (fun t => f t / t) (Set.Icc a b) :=
    hf_cont.div continuousOn_id fun t ht => ne_of_gt (lt_of_lt_of_le ha ht.1)
  -- Per-bucket upper bound
  have hbucket : ∀ j ∈ Finset.range M,
      ∑ p ∈ gPrimeAnnulus (u j) (u (j + 1)),
          (1 / (gnorm p : ℝ)) * f (Real.log (gnorm p : ℝ) / Real.log Y) ≤
        (∫ t in (x j)..(x (j + 1)), f t / t) +
        2 * L * Δ * Real.log (x (j + 1) / x j) +
        (F_max + L * Δ) * ((C_m + 1) / (a * Real.log Y)) := by
    intro j hj
    have hj_lt := Finset.mem_range.1 hj
    have hxj_mem := hx_mem j (by omega)
    have hxj1_mem := hx_mem (j + 1) (by omega)
    have hxj_pos : 0 < x j := lt_of_lt_of_le ha hxj_mem.1
    have hxj1_pos : 0 < x (j + 1) := lt_of_lt_of_le ha hxj1_mem.1
    -- Step A: pointwise bound f(t_p) ≤ f(x j) + L * Δ
    have hpt : ∑ p ∈ gPrimeAnnulus (u j) (u (j + 1)),
          (1 / (gnorm p : ℝ)) * f (Real.log (gnorm p : ℝ) / Real.log Y) ≤
        (f (x j) + L * Δ) * ∑ p ∈ gPrimeAnnulus (u j) (u (j + 1)), (1 : ℝ) / (gnorm p : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hlo_p : u j ≤ gnorm p := (Finset.mem_filter.1 hp).2
      have hhi_p : gnorm p < u (j + 1) := by
        have hpp := (mem_gPrimaryPrimes.1 (Finset.mem_filter.1 hp).1).2
        have h2 := hu_ge2 (j + 1); omega
      have hY_lo : Y ^ (x j) ≤ (gnorm p : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hlo_p)
      have hY_hi : (gnorm p : ℝ) < Y ^ (x (j + 1)) := Nat.lt_ceil.1 hhi_p
      have htp_lo : x j ≤ Real.log (gnorm p : ℝ) / Real.log Y := by
        rw [le_div_iff₀ hlogY_pos]
        have h := Real.log_le_log (Real.rpow_pos_of_pos hY_pos _) hY_lo
        rwa [Real.log_rpow hY_pos] at h
      have htp_hi : Real.log (gnorm p : ℝ) / Real.log Y ≤ x (j + 1) := by
        rw [div_le_iff₀ hlogY_pos]
        have hgp_pos : (0 : ℝ) < (gnorm p : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hY_pos _) hY_lo
        have h := Real.log_le_log hgp_pos hY_hi.le
        rwa [Real.log_rpow hY_pos] at h
      have htp_mem : Real.log (gnorm p : ℝ) / Real.log Y ∈ Set.Icc a b :=
        ⟨le_trans hxj_mem.1 htp_lo, le_trans htp_hi hxj1_mem.2⟩
      have hlip := hf_lip (Real.log (gnorm p : ℝ) / Real.log Y) htp_mem (x j) hxj_mem
      have habs_le : |Real.log (gnorm p : ℝ) / Real.log Y - x j| ≤ Δ := by
        rw [abs_of_nonneg (sub_nonneg.2 htp_lo)]; rw [hx_step] at htp_hi; linarith only [htp_hi]
      have hf_le : f (Real.log (gnorm p : ℝ) / Real.log Y) ≤ f (x j) + L * Δ := by
        have h1 := (abs_le.1 hlip).2
        have h2 := mul_le_mul_of_nonneg_left habs_le hL
        linarith only [h1, h2]
      have hmul := mul_le_mul_of_nonneg_left hf_le (by positivity : (0 : ℝ) ≤ 1 / (gnorm p : ℝ))
      linarith only [hmul]
    -- Step B: Mertens sum bound on [u j, u (j + 1))
    have hmert_j : ∑ p ∈ gPrimeAnnulus (u j) (u (j + 1)), (1 : ℝ) / (gnorm p : ℝ) ≤
        Real.log (x (j + 1) / x j) + (C_m + 1) / (a * Real.log Y) := by
      have hm := (abs_le.1 (hmert (u j) (u (j + 1)) (hu_ge2 j) (hu_mono j))).2
      have hlog_uj_ge : x j * Real.log Y ≤ Real.log (u j : ℝ) := by
        have h := Real.log_le_log (Real.rpow_pos_of_pos hY_pos _) (Nat.le_ceil (Y ^ (x j)))
        rwa [Real.log_rpow hY_pos] at h
      have hlog_uj_pos : 0 < Real.log (u j : ℝ) := lt_of_lt_of_le (mul_pos hxj_pos hlogY_pos) hlog_uj_ge
      have hlog_uj1_le : Real.log (u (j + 1) : ℝ) ≤ x (j + 1) * Real.log Y + 1 := by
        have hceil_lt : (u (j + 1) : ℝ) ≤ Y ^ (x (j + 1)) + 1 :=
          (Nat.ceil_lt_add_one (Real.rpow_pos_of_pos hY_pos _).le).le
        have hY_ge1 : 1 ≤ Y ^ (x (j + 1)) := by
          have h2 : 2 ≤ Y ^ (x (j + 1)) := hYa.trans (Real.rpow_le_rpow_of_exponent_le hY1 hxj1_mem.1)
          linarith only [h2]
        have hlog1 : Real.log (u (j + 1) : ℝ) - x (j + 1) * Real.log Y ≤ 1 / Y ^ (x (j + 1)) := by
          rw [← Real.log_rpow hY_pos, ← Real.log_div (by positivity) (Real.rpow_pos_of_pos hY_pos _).ne']
          have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (u (j + 1) : ℝ))
            (Real.rpow_pos_of_pos hY_pos (x (j + 1))))
          have h2 : (u (j + 1) : ℝ) / Y ^ (x (j + 1)) - 1 ≤ 1 / Y ^ (x (j + 1)) := by
            rw [sub_le_iff_le_add, div_add_one (Real.rpow_pos_of_pos hY_pos _).ne',
              div_le_div_iff_of_pos_right (Real.rpow_pos_of_pos hY_pos _)]
            linarith only [hceil_lt]
          linarith only [h1, h2]
        have hinv1 : 1 / Y ^ (x (j + 1)) ≤ 1 := div_le_one_of_le₀ hY_ge1 (by linarith only [hY_ge1])
        linarith only [hlog1, hinv1]
      have hlog_ratio : Real.log (Real.log (u (j + 1) : ℝ) / Real.log (u j : ℝ)) ≤
          Real.log (x (j + 1) / x j) + 1 / (a * Real.log Y) := by
        have hdiv_le : Real.log (u (j + 1) : ℝ) / Real.log (u j : ℝ) ≤
            (x (j + 1) / x j) * (1 + 1 / (x (j + 1) * Real.log Y)) := by
          have hnum : Real.log (u (j + 1) : ℝ) ≤ (x (j + 1) * Real.log Y) * (1 + 1 / (x (j + 1) * Real.log Y)) := by
            have heq : (x (j + 1) * Real.log Y) * (1 + 1 / (x (j + 1) * Real.log Y)) = x (j + 1) * Real.log Y + 1 := by
              field_simp [hxj1_pos.ne', hlogY_pos.ne']
            linarith only [hlog_uj1_le, heq]
          have h1 : Real.log (u (j + 1) : ℝ) / Real.log (u j : ℝ) ≤
              Real.log (u (j + 1) : ℝ) / (x j * Real.log Y) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast (by have := hu_ge2 (j + 1); omega : 1 ≤ u (j + 1))))
              (mul_pos hxj_pos hlogY_pos) hlog_uj_ge
          have h2 : Real.log (u (j + 1) : ℝ) / (x j * Real.log Y) ≤
              ((x (j + 1) * Real.log Y) * (1 + 1 / (x (j + 1) * Real.log Y))) / (x j * Real.log Y) :=
            div_le_div_of_nonneg_right hnum (mul_pos hxj_pos hlogY_pos).le
          have h3 : ((x (j + 1) * Real.log Y) * (1 + 1 / (x (j + 1) * Real.log Y))) / (x j * Real.log Y) =
              (x (j + 1) / x j) * (1 + 1 / (x (j + 1) * Real.log Y)) := by
            field_simp [hxj_pos.ne', hlogY_pos.ne']
          linarith only [h1, h2, h3]
        have hpos_lhs : 0 < Real.log (u (j + 1) : ℝ) / Real.log (u j : ℝ) :=
          div_pos (Real.log_pos (by exact_mod_cast (by have := hu_ge2 (j + 1); omega : 1 < u (j + 1)))) hlog_uj_pos
        have hl1 := Real.log_le_log hpos_lhs hdiv_le
        rw [Real.log_mul (div_pos hxj1_pos hxj_pos).ne' (by positivity)] at hl1
        have hl2 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (x (j + 1) * Real.log Y))
        have hinv_a : 1 / (x (j + 1) * Real.log Y) ≤ 1 / (a * Real.log Y) :=
          one_div_le_one_div_of_le (mul_pos ha hlogY_pos) (mul_le_mul_of_nonneg_right hxj1_mem.1 hlogY_pos.le)
        linarith only [hl1, hl2, hinv_a]
      have hCm_le : C_m / Real.log (u j : ℝ) ≤ C_m / (a * Real.log Y) :=
        div_le_div_of_nonneg_left hCm.le (mul_pos ha hlogY_pos)
          (le_trans (mul_le_mul_of_nonneg_right hxj_mem.1 hlogY_pos.le) hlog_uj_ge)
      have hadd : C_m / (a * Real.log Y) + 1 / (a * Real.log Y) = (C_m + 1) / (a * Real.log Y) := by ring
      linarith only [hm, hlog_ratio, hCm_le, hadd]
    -- Step C: compare f(x j) * log(x(j+1)/x j) to ∫_{x j}^{x(j+1)} f(t)/t dt
    have hint_cmp : f (x j) * Real.log (x (j + 1) / x j) ≤
        (∫ t in (x j)..(x (j + 1)), f t / t) + L * Δ * Real.log (x (j + 1) / x j) := by
      have hlog_int : Real.log (x (j + 1) / x j) = ∫ t in (x j)..(x (j + 1)), t⁻¹ :=
        (integral_inv_of_pos hxj_pos hxj1_pos).symm
      have hxj_le : x j ≤ x (j + 1) := by rw [hx_step]; linarith only [hΔ_pos]
      have hsub_Icc : Set.uIcc (x j) (x (j + 1)) ⊆ Set.Icc a b := by
        rw [Set.uIcc_of_le hxj_le]
        exact Set.Icc_subset_Icc hxj_mem.1 hxj1_mem.2
      have hi_inv : IntervalIntegrable (fun t : ℝ => t⁻¹) MeasureTheory.volume (x j) (x (j + 1)) :=
        (continuousOn_id.inv₀ fun t ht =>
          ne_of_gt (lt_of_lt_of_le ha (hsub_Icc ht).1)).intervalIntegrable
      have hi_f : IntervalIntegrable (fun t : ℝ => f t / t) MeasureTheory.volume (x j) (x (j + 1)) :=
        (hfdiv_cont.mono hsub_Icc).intervalIntegrable
      have hle_int : ∫ t in (x j)..(x (j + 1)), f (x j) * t⁻¹ ≤
          ∫ t in (x j)..(x (j + 1)), (f t / t + L * Δ * t⁻¹) := by
        refine intervalIntegral.integral_mono_on hxj_le (hi_inv.const_mul _)
          (hi_f.add (hi_inv.const_mul _)) fun t ht => ?_
        have ht_mem : t ∈ Set.Icc a b := ⟨le_trans hxj_mem.1 ht.1, le_trans ht.2 hxj1_mem.2⟩
        have ht_pos : 0 < t := lt_of_lt_of_le ha ht_mem.1
        have hlip := hf_lip (x j) hxj_mem t ht_mem
        have habs : |x j - t| ≤ Δ := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.1)]
          have := ht.2; rw [hx_step] at this; linarith only [this]
        have hf_le : f (x j) ≤ f t + L * Δ := by
          have h1 := (abs_le.1 hlip).2
          have h2 := mul_le_mul_of_nonneg_left habs hL
          linarith only [h1, h2]
        have hmul := mul_le_mul_of_nonneg_right hf_le (inv_nonneg.2 ht_pos.le)
        rw [div_eq_mul_inv]; linarith only [hmul]
      rw [intervalIntegral.integral_const_mul, ← hlog_int,
        intervalIntegral.integral_add hi_f (hi_inv.const_mul _),
        intervalIntegral.integral_const_mul, ← hlog_int] at hle_int
      exact hle_int
    have hfj_nn : 0 ≤ f (x j) + L * Δ := by
      have h1 := (hf_bd (x j) hxj_mem).1
      have h2 : 0 ≤ L * Δ := by positivity
      linarith only [h1, h2]
    have hfj_le : f (x j) + L * Δ ≤ F_max + L * Δ := by
      have := (hf_bd (x j) hxj_mem).2; linarith only [this]
    have hstep1 := hpt.trans (mul_le_mul_of_nonneg_left hmert_j hfj_nn)
    have hlog_nn : 0 ≤ Real.log (x (j + 1) / x j) :=
      Real.log_nonneg ((one_le_div hxj_pos).2 (by rw [hx_step]; linarith only [hΔ_pos]))
    have herr_le : (f (x j) + L * Δ) * ((C_m + 1) / (a * Real.log Y)) ≤
        (F_max + L * Δ) * ((C_m + 1) / (a * Real.log Y)) :=
      mul_le_mul_of_nonneg_right hfj_le (by positivity)
    linarith only [hstep1, hint_cmp, herr_le]
  -- Sum per-bucket bounds over j ∈ Finset.range M
  have hsum_all := hsum_cov.trans (Finset.sum_le_sum hbucket)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_all
  -- Telescope integrals and logs over j = 0 .. M - 1
  have htel_int : ∑ j ∈ Finset.range M, ∫ t in (x j)..(x (j + 1)), f t / t = ∫ t in a..b, f t / t := by
    have haux : ∀ k ≤ M, ∑ j ∈ Finset.range k, ∫ t in (x j)..(x (j + 1)), f t / t =
        ∫ t in a..(x k), f t / t := by
      intro k hk
      induction k with
      | zero => simp [hx0]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih (by omega)]
        have hsub1 : Set.uIcc a (x k) ⊆ Set.Icc a b := by
          rw [Set.uIcc_of_le (hx_mem k (by omega)).1]
          exact Set.Icc_subset_Icc le_rfl (hx_mem k (by omega)).2
        have hsub2 : Set.uIcc (x k) (x (k + 1)) ⊆ Set.Icc a b := by
          rw [Set.uIcc_of_le (by rw [hx_step]; linarith only [hΔ_pos])]
          exact Set.Icc_subset_Icc (hx_mem k (by omega)).1 (hx_mem (k + 1) hk).2
        exact intervalIntegral.integral_add_adjacent_intervals
          (hfdiv_cont.mono hsub1).intervalIntegrable (hfdiv_cont.mono hsub2).intervalIntegrable
    rw [haux M le_rfl, hxM]
  have htel_log : ∑ j ∈ Finset.range M, Real.log (x (j + 1) / x j) = Real.log (b / a) := by
    have h1 : ∀ j ∈ Finset.range M, Real.log (x (j + 1) / x j) = Real.log (x (j + 1)) - Real.log (x j) := fun j hj =>
      Real.log_div (lt_of_lt_of_le ha (hx_mem (j + 1) (by have := Finset.mem_range.1 hj; omega)).1).ne'
        (lt_of_lt_of_le ha (hx_mem j (by have := Finset.mem_range.1 hj; omega)).1).ne'
    rw [Finset.sum_congr rfl h1, Finset.sum_range_sub (fun j => Real.log (x j)) M, hx0, hxM,
      Real.log_div (lt_of_lt_of_le ha hab).ne' ha.ne']
  rw [htel_int, ← Finset.mul_sum, htel_log, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc] at hsum_all
  exact hsum_all

/-! ### Section 5: Exact Closed-Form Chen Integrals and Positive Margin `≥ 1 / 50` -/

/-- Exact Chen bucket parameters: `u_lo = 3333/10000`, `T_lo = 1249/10000`, `T_hi = 3334/10000`. -/
def chenULo : ℝ := 3333 / 10000
def chenTLo : ℝ := 1249 / 10000
def chenTHi : ℝ := 3334 / 10000

/-- Inner Chen integrand factor `g_chen(t) = log((1 - t - u_lo) / u_lo) / (1 - t)`. -/
noncomputable def chenOuterFn (t : ℝ) : ℝ :=
  Real.log ((1 - t - chenULo) / chenULo) / (1 - t)

/-- Elementary cubic upper bound `log y ≤ (y - 1) - (y - 1)^2 / 2 + (y - 1)^3 / 3` for `y ≥ 1`. -/
lemma log_le_cubic {y : ℝ} (hy : 1 ≤ y) :
    Real.log y ≤ (y - 1) - (y - 1) ^ 2 / 2 + (y - 1) ^ 3 / 3 := by
  let h : ℝ → ℝ := fun t => (t - 1) - (t - 1) ^ 2 / 2 + (t - 1) ^ 3 / 3 - Real.log t
  have hderiv : ∀ t ∈ Set.Ici (1 : ℝ), HasDerivAt h ((t - 1) ^ 3 / t) t := by
    intro t ht
    have ht_pos : 0 < t := by linarith only [show (1 : ℝ) ≤ t from ht]
    have h1 : HasDerivAt (fun x : ℝ => x - 1) 1 t := by
      have h : HasDerivAt (fun x : ℝ => x - 1) (1 - 0) t :=
        (hasDerivAt_id' t).sub (hasDerivAt_const t (1 : ℝ))
      convert h using 1; ring
    have h2 : HasDerivAt (fun x : ℝ => (x - 1) ^ 2 / 2) ((2 * (t - 1) ^ 1 * 1) / 2) t :=
      (h1.pow 2).div_const 2
    have h3 : HasDerivAt (fun x : ℝ => (x - 1) ^ 3 / 3) ((3 * (t - 1) ^ 2 * 1) / 3) t :=
      (h1.pow 3).div_const 3
    have h4 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
    have htot := ((h1.sub h2).add h3).sub h4
    convert htot using 1
    field_simp [ht_pos.ne']; ring
  have hmono : MonotoneOn h (Set.Ici (1 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht => by
        have ht1 : (1 : ℝ) ≤ t := interior_subset ht
        rw [(hderiv t ht1).deriv]
        exact div_nonneg (pow_nonneg (by linarith only [ht1]) 3) (by linarith only [ht1])
  have hle := hmono Set.self_mem_Ici hy hy
  dsimp only [h] at hle
  have h0 : (1 - 1) - (1 - 1) ^ 2 / 2 + (1 - 1) ^ 3 / 3 - Real.log 1 = 0 := by
    rw [Real.log_one]; ring
  linarith only [hle, h0]

/-- Exact evaluation of the Term 2 integral: `4 * ∫_{T_lo}^{T_hi} dt / (t * (4 - 8 * t))`. -/
lemma chen_term2_integral_eq :
    4 * (∫ t in chenTLo..chenTHi, (1 / (4 - 8 * t)) / t) =
      Real.log ((chenTHi / (1 - 2 * chenTHi)) / (chenTLo / (1 - 2 * chenTLo))) := by
  let F : ℝ → ℝ := fun t => Real.log (t / (1 - 2 * t))
  have hlo : chenTLo ≤ chenTHi := by unfold chenTLo chenTHi; norm_num
  have hderiv : ∀ t ∈ Set.uIcc chenTLo chenTHi, HasDerivAt F (4 * ((1 / (4 - 8 * t)) / t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hlo] at ht
    have ht_lo : 1249 / 10000 ≤ t := ht.1
    have ht_hi : t ≤ 3334 / 10000 := ht.2
    have ht_pos : 0 < t := by linarith only [ht_lo]
    have h1m2t : 0 < 1 - 2 * t := by linarith only [ht_hi]
    have hd_den : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) t := by
      have h : HasDerivAt (fun x : ℝ => 1 - 2 * x) (0 - 2 * 1) t :=
        (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).const_mul 2)
      convert h using 1; ring
    have hd_q : HasDerivAt (fun x : ℝ => x / (1 - 2 * x))
        ((1 * (1 - 2 * t) - t * (-2)) / (1 - 2 * t) ^ 2) t :=
      (hasDerivAt_id' t).div hd_den h1m2t.ne'
    have hd_log := hd_q.log (div_pos ht_pos h1m2t).ne'
    convert hd_log using 1
    rw [show 4 - 8 * t = 4 * (1 - 2 * t) by ring]
    field_simp [ht_pos.ne', h1m2t.ne']; ring
  have hcont : ContinuousOn (fun t : ℝ => 4 * ((1 / (4 - 8 * t)) / t)) (Set.uIcc chenTLo chenTHi) := by
    rw [Set.uIcc_of_le hlo]
    refine continuousOn_const.mul ((continuousOn_const.div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      fun t ht => by
        change 4 - 8 * t ≠ 0
        have : t ≤ 3334 / 10000 := ht.2; linarith only [this]).div continuousOn_id
      fun t ht => by
        change t ≠ 0
        have : 1249 / 10000 ≤ t := ht.1; linarith only [this])
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp only [F]
  rw [← Real.log_div]
  · unfold chenTHi; norm_num
  · unfold chenTLo; norm_num

/-- Exact evaluation of the Term 3 inner integral for `t₁ ∈ [chenTLo, chenTHi]`. -/
lemma chen_term3_inner_integral_eq {t₁ : ℝ} (ht₁_lo : chenTLo ≤ t₁) (ht₁_hi : t₁ ≤ chenTHi) :
    ∫ t₂ in chenULo..((1 - t₁) / 2), (1 / (1 - t₁ - t₂)) / t₂ = chenOuterFn t₁ := by
  have hlo : chenULo ≤ (1 - t₁) / 2 := by
    unfold chenULo chenTHi at *; linarith only [ht₁_hi]
  have h1mt₁ : 0 < 1 - t₁ := by unfold chenTHi at ht₁_hi; linarith only [ht₁_hi]
  let F : ℝ → ℝ := fun t₂ => Real.log (t₂ / (1 - t₁ - t₂)) / (1 - t₁)
  have hderiv : ∀ t₂ ∈ Set.uIcc chenULo ((1 - t₁) / 2),
      HasDerivAt F ((1 / (1 - t₁ - t₂)) / t₂) t₂ := by
    intro t₂ ht₂
    rw [Set.uIcc_of_le hlo] at ht₂
    have ht₂_pos : 0 < t₂ := by unfold chenULo at ht₂; linarith only [ht₂.1]
    have hden_pos : 0 < 1 - t₁ - t₂ := by linarith only [ht₂.2, h1mt₁]
    have hd_den : HasDerivAt (fun x : ℝ => 1 - t₁ - x) (-1) t₂ := by
      have h : HasDerivAt (fun x : ℝ => 1 - t₁ - x) (0 - 1) t₂ :=
        (hasDerivAt_const t₂ (1 - t₁)).sub (hasDerivAt_id' t₂)
      convert h using 1; ring
    have hd_q : HasDerivAt (fun x : ℝ => x / (1 - t₁ - x))
        ((1 * (1 - t₁ - t₂) - t₂ * (-1)) / (1 - t₁ - t₂) ^ 2) t₂ :=
      (hasDerivAt_id' t₂).div hd_den hden_pos.ne'
    have hd_f := (hd_q.log (div_pos ht₂_pos hden_pos).ne').div_const (1 - t₁)
    convert hd_f using 1
    field_simp [ht₂_pos.ne', hden_pos.ne', h1mt₁.ne']; ring
  have hcont : ContinuousOn (fun t₂ : ℝ => (1 / (1 - t₁ - t₂)) / t₂) (Set.uIcc chenULo ((1 - t₁) / 2)) := by
    rw [Set.uIcc_of_le hlo]
    refine (continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun t₂ ht₂ => by
      change 1 - t₁ - t₂ ≠ 0; linarith only [ht₂.2, h1mt₁]).div continuousOn_id fun t₂ ht₂ => by
        change t₂ ≠ 0; unfold chenULo at ht₂; linarith only [ht₂.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp only [F, chenOuterFn]
  have htop : (1 - t₁) / 2 / (1 - t₁ - (1 - t₁) / 2) = 1 := by
    have : 1 - t₁ - (1 - t₁) / 2 = (1 - t₁) / 2 := by ring
    rw [this, div_self (by positivity)]
  rw [htop, Real.log_one, zero_div, zero_sub, ← neg_div, ← Real.log_inv, inv_div]

/-- Exact positive Chen constant margin:
`log 9 - 4 * I₂ - (1002001 / 1000000) * I_chen ≥ 1 / 50`. -/
theorem chen_integral_margin :
    (1 / 50 : ℝ) ≤
      Real.log 9 - 4 * (∫ t in chenTLo..chenTHi, (1 / (4 - 8 * t)) / t) -
        (1002001 / 1000000 : ℝ) * (∫ t in chenTLo..chenTHi, chenOuterFn t / t) := by
  have hlo : chenTLo ≤ chenTHi := by unfold chenTLo chenTHi; norm_num
  -- Part 1: Lower bound on log 9 - 4 * I₂ ≥ 402 / 1000
  have hdiff_ge : (402 / 1000 : ℝ) ≤ Real.log 9 - 4 * (∫ t in chenTLo..chenTHi, (1 / (4 - 8 * t)) / t) := by
    rw [chen_term2_integral_eq, ← Real.log_div (by norm_num) (by unfold chenTLo chenTHi; norm_num)]
    have hexp_le : Real.exp (402 / 1000 : ℝ) ≤
        9 / ((chenTHi / (1 - 2 * chenTHi)) / (chenTLo / (1 - 2 * chenTLo))) := by
      have hb := Real.exp_bound (x := (402 / 1000 : ℝ)) (n := 5) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
      have hup := (abs_le.1 hb).2
      unfold chenTLo chenTHi
      norm_num at hup ⊢
      linarith only [hup]
    have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
    rwa [Real.log_exp] at hlog
  -- Part 2: Upper bound on ∫ chenOuterFn t / t via cubic polynomial bound on log
  let d : ℝ → ℝ := fun t => (chenTHi - t) / chenULo
  let Q : ℝ → ℝ := fun t => d t - (d t) ^ 2 / 2 + (d t) ^ 3 / 3
  let A : ℝ := Q 0
  let B : ℝ := -(20 / 3 : ℝ)
  let q3 : ℝ := -(1 / 3 : ℝ) / chenULo ^ 3
  let q2 : ℝ := -(1 / 2 : ℝ) / chenULo ^ 2 + chenTHi / chenULo ^ 3
  let D_c : ℝ := -q3
  let C_c : ℝ := -q2 - q3
  have hQ_pf : ∀ t ∈ Set.Icc chenTLo chenTHi,
      Q t / (t * (1 - t)) = A / t + B / (1 - t) + C_c + D_c * t := by
    intro t ht
    have ht_pos : 0 < t := by unfold chenTLo at ht; linarith only [ht.1]
    have h1mt : 0 < 1 - t := by unfold chenTHi at ht; linarith only [ht.2]
    dsimp only [Q, d, A, B, C_c, D_c, q2, q3]
    unfold chenULo chenTHi
    field_simp [ht_pos.ne', h1mt.ne']
    ring
  have hchen_le_Q : ∫ t in chenTLo..chenTHi, chenOuterFn t / t ≤
      ∫ t in chenTLo..chenTHi, (A / t + B / (1 - t) + C_c + D_c * t) := by
    have hcont1 : ContinuousOn (fun t : ℝ => chenOuterFn t / t) (Set.uIcc chenTLo chenTHi) := by
      rw [Set.uIcc_of_le hlo]
      refine (ContinuousOn.div ?_ (continuousOn_const.sub continuousOn_id) fun t ht => by
        change 1 - t ≠ 0; unfold chenTHi at ht; linarith only [ht.2]).div continuousOn_id fun t ht => by
          change t ≠ 0; unfold chenTLo at ht; linarith only [ht.1]
      exact ContinuousOn.log (((continuousOn_const.sub continuousOn_id).sub continuousOn_const).div_const _)
        fun t ht => by
          change (1 - t - chenULo) / chenULo ≠ 0
          unfold chenULo chenTHi at *; linarith only [ht.2]
    have hcont2 : ContinuousOn (fun t : ℝ => A / t + B / (1 - t) + C_c + D_c * t) (Set.uIcc chenTLo chenTHi) := by
      rw [Set.uIcc_of_le hlo]
      refine (((continuousOn_const.div continuousOn_id fun t ht => by
        change t ≠ 0; unfold chenTLo at ht; linarith only [ht.1]).add
        (continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun t ht => by
          change 1 - t ≠ 0; unfold chenTHi at ht; linarith only [ht.2])).add continuousOn_const).add
        (continuousOn_const.mul continuousOn_id)
    refine intervalIntegral.integral_mono_on hlo hcont1.intervalIntegrable hcont2.intervalIntegrable fun t ht => ?_
    rw [← hQ_pf t ht]
    have ht_pos : 0 < t := by unfold chenTLo at ht; linarith only [ht.1]
    have h1mt : 0 < 1 - t := by unfold chenTHi at ht; linarith only [ht.2]
    have hy_ge1 : 1 ≤ (1 - t - chenULo) / chenULo := by
      unfold chenULo chenTHi at *; linarith only [ht.2]
    have hy_sub : (1 - t - chenULo) / chenULo - 1 = d t := by
      dsimp only [d]; unfold chenULo chenTHi; ring
    have hlog_bd := log_le_cubic hy_ge1
    rw [hy_sub] at hlog_bd
    dsimp only [chenOuterFn]
    rw [div_div, mul_comm (1 - t) t]
    exact div_le_div_of_nonneg_right hlog_bd (mul_pos ht_pos h1mt).le
  -- Exact antiderivative of A/t + B/(1-t) + C_c + D_c * t
  have hQ_int : ∫ t in chenTLo..chenTHi, (A / t + B / (1 - t) + C_c + D_c * t) =
      A * Real.log (chenTHi / chenTLo) + B * Real.log ((1 - chenTLo) / (1 - chenTHi)) +
        C_c * (chenTHi - chenTLo) + (D_c / 2) * (chenTHi ^ 2 - chenTLo ^ 2) := by
    let G : ℝ → ℝ := fun t => A * Real.log t - B * Real.log (1 - t) + C_c * t + (D_c / 2) * t ^ 2
    have hderiv : ∀ t ∈ Set.uIcc chenTLo chenTHi,
        HasDerivAt G (A / t + B / (1 - t) + C_c + D_c * t) t := by
      intro t ht
      rw [Set.uIcc_of_le hlo] at ht
      have ht_pos : 0 < t := by unfold chenTLo at ht; linarith only [ht.1]
      have h1mt : 0 < 1 - t := by unfold chenTHi at ht; linarith only [ht.2]
      have h1 : HasDerivAt (fun x : ℝ => A * Real.log x) (A * t⁻¹) t :=
        (Real.hasDerivAt_log ht_pos.ne').const_mul A
      have h2 : HasDerivAt (fun x : ℝ => B * Real.log (1 - x)) (B * ((-1) / (1 - t))) t := by
        have hd : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
          have h : HasDerivAt (fun x : ℝ => 1 - x) (0 - 1) t :=
            (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)
          convert h using 1; ring
        exact (hd.log h1mt.ne').const_mul B
      have h3 : HasDerivAt (fun x : ℝ => C_c * x) (C_c * 1) t := (hasDerivAt_id' t).const_mul C_c
      have h4 : HasDerivAt (fun x : ℝ => (D_c / 2) * x ^ 2) ((D_c / 2) * (2 * t ^ 1)) t := by
        have h : HasDerivAt (fun x : ℝ => (D_c / 2) * x ^ 2) ((D_c / 2) * (((2 : ℕ) : ℝ) * t ^ (2 - 1) * 1)) t :=
          ((hasDerivAt_id' t).pow 2).const_mul (D_c / 2)
        convert h using 1; push_cast; ring
      have htot := ((h1.sub h2).add h3).add h4
      convert htot using 1
      field_simp [ht_pos.ne', h1mt.ne']; ring
    have hcont : ContinuousOn (fun t : ℝ => A / t + B / (1 - t) + C_c + D_c * t) (Set.uIcc chenTLo chenTHi) := by
      rw [Set.uIcc_of_le hlo]
      refine (((continuousOn_const.div continuousOn_id fun t ht => by
        change t ≠ 0; unfold chenTLo at ht; linarith only [ht.1]).add
        (continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun t ht => by
          change 1 - t ≠ 0; unfold chenTHi at ht; linarith only [ht.2])).add continuousOn_const).add
        (continuousOn_const.mul continuousOn_id)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    dsimp only [G]
    have hl1 : Real.log (chenTHi / chenTLo) = Real.log chenTHi - Real.log chenTLo :=
      Real.log_div (by unfold chenTHi; norm_num) (by unfold chenTLo; norm_num)
    have hl2 : Real.log ((1 - chenTLo) / (1 - chenTHi)) = Real.log (1 - chenTLo) - Real.log (1 - chenTHi) :=
      Real.log_div (by unfold chenTLo; norm_num) (by unfold chenTHi; norm_num)
    rw [hl1, hl2]; ring
  -- Rational bounds on the two logarithms in hQ_int
  have hlog_ra : Real.log (chenTHi / chenTLo) ≤ 983 / 1000 := by
    have hexp : chenTHi / chenTLo ≤ Real.exp (983 / 1000 : ℝ) := by
      have h := Real.sum_le_exp_of_nonneg (x := (983 / 1000 : ℝ)) (by norm_num) 7
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      unfold chenTHi chenTLo; norm_num at h ⊢; linarith only [h]
    have hlog := Real.log_le_log (by unfold chenTHi chenTLo; norm_num) hexp
    rwa [Real.log_exp] at hlog
  have hlog_rb : (271 / 1000 : ℝ) ≤ Real.log ((1 - chenTLo) / (1 - chenTHi)) := by
    have hexp : Real.exp (271 / 1000 : ℝ) ≤ (1 - chenTLo) / (1 - chenTHi) := by
      have hb := Real.exp_bound (x := (271 / 1000 : ℝ)) (n := 4) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
      have hup := (abs_le.1 hb).2
      unfold chenTLo chenTHi; norm_num at hup ⊢; linarith only [hup]
    have hlog := Real.log_le_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at hlog
  have hA_pos : 0 ≤ A := by dsimp only [A, Q, d]; unfold chenULo chenTHi; norm_num
  have hB_neg : B ≤ 0 := by dsimp only [B]; norm_num
  have hI_chen_le : ∫ t in chenTLo..chenTHi, chenOuterFn t / t ≤
      A * (983 / 1000) + B * (271 / 1000) + C_c * (chenTHi - chenTLo) +
        (D_c / 2) * (chenTHi ^ 2 - chenTLo ^ 2) := by
    refine hchen_le_Q.trans ?_
    rw [hQ_int]
    have h1 := mul_le_mul_of_nonneg_left hlog_ra hA_pos
    have h2 : B * Real.log ((1 - chenTLo) / (1 - chenTHi)) ≤ B * (271 / 1000) :=
      mul_le_mul_of_nonpos_left hlog_rb hB_neg
    linarith only [h1, h2]
  have hnum_bound : (1002001 / 1000000 : ℝ) *
      (A * (983 / 1000) + B * (271 / 1000) + C_c * (chenTHi - chenTLo) +
        (D_c / 2) * (chenTHi ^ 2 - chenTLo ^ 2)) ≤ 382 / 1000 := by
    dsimp only [A, Q, d, B, C_c, D_c, q2, q3]
    unfold chenULo chenTLo chenTHi
    norm_num
  have hterm3_le : (1002001 / 1000000 : ℝ) * (∫ t in chenTLo..chenTHi, chenOuterFn t / t) ≤ 382 / 1000 :=
    (mul_le_mul_of_nonneg_left hI_chen_le (by norm_num)).trans hnum_bound
  linarith only [hdiff_ge, hterm3_le]

end

end GaussianChen
