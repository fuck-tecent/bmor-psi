import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.BasicSetup
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.TypeIEstimate
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.PrimeAPBounds
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.LatticeMultiplicity
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.PrimePairsEquidistribution
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughPairsEquidistribution
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFourthMoment
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.BoxPiecewiseRough
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.PrimeToSmoothTypeIICore
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.PrimeToSmoothTypeIIBoundary

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators

section DivisorTotientSums

/-- Elementary bound `sum_{q <= N} tau(q) / phi(q) <= 16 * (log N + 1)^2` via `totient_mul_ge`
    and `sum_inv_totient_le`. -/
lemma sum_divisors_div_totient_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ q ∈ Finset.Icc 1 N, ((Nat.divisors q).card : ℝ) / (Nat.totient q : ℝ) ≤
      16 * (Real.log (N : ℝ) + 1) ^ 2 := by
  have h1 : (∑ q ∈ Finset.Icc 1 N, ((Nat.divisors q).card : ℝ) / (Nat.totient q : ℝ)) =
      ∑ q ∈ Finset.Icc 1 N, ∑ d ∈ (Finset.Icc 1 N).filter (fun d => d ∣ q),
        (1 : ℝ) / (Nat.totient q : ℝ) := by
    apply Finset.sum_congr rfl; intro q hq
    have hq' := Finset.mem_Icc.mp hq
    have hd_eq : (Finset.Icc 1 N).filter (fun d => d ∣ q) = Nat.divisors q := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨_, hdq⟩; exact ⟨hdq, by omega⟩
      · rintro ⟨hdq, _⟩
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdq (by omega)
        have hd_le : d ≤ q := Nat.le_of_dvd (by omega) hdq
        exact ⟨⟨by omega, by omega⟩, hdq⟩
    rw [hd_eq, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rw [h1]
  have hswap : (∑ q ∈ Finset.Icc 1 N, ∑ d ∈ (Finset.Icc 1 N).filter (fun d => d ∣ q),
        (1 : ℝ) / (Nat.totient q : ℝ)) =
      ∑ d ∈ Finset.Icc 1 N, ∑ q ∈ (Finset.Icc 1 N).filter (fun q => d ∣ q),
        (1 : ℝ) / (Nat.totient q : ℝ) := by
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap]
  have hper_d : ∀ d ∈ Finset.Icc 1 N,
      (∑ q ∈ (Finset.Icc 1 N).filter (fun q => d ∣ q), (1 : ℝ) / (Nat.totient q : ℝ)) ≤
        ((1 : ℝ) / (Nat.totient d : ℝ)) * ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (Nat.totient m : ℝ) := by
    intro d hd
    have hd' := Finset.mem_Icc.mp hd
    have hd_pos : 0 < d := by omega
    have hbij : (∑ q ∈ (Finset.Icc 1 N).filter (fun q => d ∣ q), (1 : ℝ) / (Nat.totient q : ℝ)) =
        ∑ m ∈ Finset.Icc 1 (N / d), (1 : ℝ) / (Nat.totient (d * m) : ℝ) := by
      symm
      apply Finset.sum_bij (fun m _ => d * m)
      · intro m hm
        have hm' := Finset.mem_Icc.mp hm
        have hdm : d * m ≤ N := by have := (Nat.le_div_iff_mul_le hd_pos).mp hm'.2; linarith
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, hdm⟩, dvd_mul_right d m⟩
      · intro m₁ _ m₂ _ heq
        exact Nat.eq_of_mul_eq_mul_left hd_pos heq
      · intro q hq
        have hq' := Finset.mem_filter.mp hq
        have hqI := Finset.mem_Icc.mp hq'.1
        rcases hq'.2 with ⟨m, rfl⟩
        refine ⟨m, Finset.mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith)⟩, rfl⟩
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0; simp at hqI
      · intro _ _; rfl
    rw [hbij, Finset.mul_sum]
    have hsub : Finset.Icc 1 (N / d) ⊆ Finset.Icc 1 N :=
      Finset.Icc_subset_Icc_right (Nat.div_le_self N d)
    have hle1 : (∑ m ∈ Finset.Icc 1 (N / d), (1 : ℝ) / (Nat.totient (d * m) : ℝ)) ≤
        ∑ m ∈ Finset.Icc 1 (N / d), ((1 : ℝ) / (Nat.totient d : ℝ)) * ((1 : ℝ) / (Nat.totient m : ℝ)) := by
      apply Finset.sum_le_sum; intro m hm
      have hm_pos : 0 < m := by have := (Finset.mem_Icc.mp hm).1; omega
      have hphi_d : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd_pos
      have hphi_m : (0 : ℝ) < (Nat.totient m : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm_pos
      have hmul_ge : (Nat.totient d : ℝ) * (Nat.totient m : ℝ) ≤ (Nat.totient (d * m) : ℝ) := by
        exact_mod_cast totient_mul_ge d m
      rw [one_div_mul_one_div]
      exact one_div_le_one_div_of_le (mul_pos hphi_d hphi_m) hmul_ge
    exact hle1.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
  have hsum_le : (∑ d ∈ Finset.Icc 1 N,
        ∑ q ∈ (Finset.Icc 1 N).filter (fun q => d ∣ q), (1 : ℝ) / (Nat.totient q : ℝ)) ≤
      (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (Nat.totient d : ℝ)) ^ 2 := by
    calc (∑ d ∈ Finset.Icc 1 N,
            ∑ q ∈ (Finset.Icc 1 N).filter (fun q => d ∣ q), (1 : ℝ) / (Nat.totient q : ℝ))
        ≤ ∑ d ∈ Finset.Icc 1 N,
            ((1 : ℝ) / (Nat.totient d : ℝ)) * ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (Nat.totient m : ℝ) :=
          Finset.sum_le_sum hper_d
      _ = (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (Nat.totient d : ℝ)) ^ 2 := by
          rw [← Finset.sum_mul, sq]
  have hinv := sum_inv_totient_le N hN
  have hnn : 0 ≤ ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (Nat.totient d : ℝ) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have hsq : (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (Nat.totient d : ℝ)) ^ 2 ≤
      (4 * (Real.log (N : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ hnn hinv 2
  have h16 : (4 * (Real.log (N : ℝ) + 1)) ^ 2 = 16 * (Real.log (N : ℝ) + 1) ^ 2 := by ring
  linarith

/-- Same bound restricted to even moduli `2 * q` for `q in Icc 1 N`. -/
lemma sum_divisors_div_totient_two_mul_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ q ∈ Finset.Icc 1 N, ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ) ≤
      16 * (Real.log ((2 * N : ℕ) : ℝ) + 1) ^ 2 := by
  have hinj : (∑ q ∈ Finset.Icc 1 N, ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) ≤
      ∑ m ∈ Finset.Icc 1 (2 * N), ((Nat.divisors m).card : ℝ) / (Nat.totient m : ℝ) := by
    have hmap : (∑ q ∈ Finset.Icc 1 N, ((Nat.divisors (2 * q)).card : ℝ) / (Nat.totient (2 * q) : ℝ)) =
        ∑ m ∈ (Finset.Icc 1 N).image (fun q => 2 * q),
          ((Nat.divisors m).card : ℝ) / (Nat.totient m : ℝ) := by
      rw [Finset.sum_image]
      intro a _ b _ heq; dsimp only at heq; omega
    rw [hmap]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      rcases Finset.mem_image.mp hm with ⟨q, hq, rfl⟩
      have hq' := Finset.mem_Icc.mp hq
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro _ _ _; positivity
  exact hinj.trans (sum_divisors_div_totient_le (by omega))

end DivisorTotientSums

section LatticeMultiplicityRefined

/-- Sum of `gaussPairMult(M, q, lam)^2` restricted to `g | q` saves a factor `1 / g`. -/
lemma sum_sq_gaussPairMult_dvd_le {M g : ℕ} (hM : 1 ≤ M) (hg : 1 ≤ g) :
    (∑ q ∈ (Finset.Icc 1 (2 * M)).filter (fun q => g ∣ q),
      ∑ lam ∈ Finset.range q, (gaussPairMult M q lam : ℝ) ^ 2) ≤
      172800 * (M : ℝ) ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1) / (g : ℝ) := by
  have hper_q : ∀ q ∈ (Finset.Icc 1 (2 * M)).filter (fun q => g ∣ q),
      (∑ lam ∈ Finset.range q, (gaussPairMult M q lam : ℝ) ^ 2) ≤
        (960 * (M : ℝ) / (q : ℝ)) * (180 * (M : ℝ)) := by
    intro q hq
    have hqI := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hle_max : ∀ lam ∈ Finset.range q,
        (gaussPairMult M q lam : ℝ) ^ 2 ≤ (960 * (M : ℝ) / (q : ℝ)) * (gaussPairMult M q lam : ℝ) := by
      intro lam _
      have h1 : (gaussPairMult M q lam : ℝ) ≤ (960 * M / q : ℕ) := by
        exact_mod_cast gaussPairMult_le hM hqI.1
      have h2 : ((960 * M / q : ℕ) : ℝ) ≤ 960 * (M : ℝ) / (q : ℝ) := by
        rw [le_div_iff₀ hq_pos]
        exact_mod_cast Nat.div_mul_le_self (960 * M) q
      rw [sq]
      exact mul_le_mul_of_nonneg_right (h1.trans h2) (Nat.cast_nonneg _)
    calc (∑ lam ∈ Finset.range q, (gaussPairMult M q lam : ℝ) ^ 2)
        ≤ ∑ lam ∈ Finset.range q, (960 * (M : ℝ) / (q : ℝ)) * (gaussPairMult M q lam : ℝ) :=
          Finset.sum_le_sum hle_max
      _ = (960 * (M : ℝ) / (q : ℝ)) * ∑ lam ∈ Finset.range q, (gaussPairMult M q lam : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (960 * (M : ℝ) / (q : ℝ)) * (180 * (M : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact_mod_cast sum_gaussPairMult_fixed_q_le hM hqI.1
  have hstep1 : (∑ q ∈ (Finset.Icc 1 (2 * M)).filter (fun q => g ∣ q),
        ∑ lam ∈ Finset.range q, (gaussPairMult M q lam : ℝ) ^ 2) ≤
      (172800 * (M : ℝ) ^ 2) *
        ∑ q ∈ (Finset.Icc 1 (2 * M)).filter (fun q => g ∣ q), (1 : ℝ) / (q : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro q hq
    have h1 := hper_q q hq
    have heq : (960 * (M : ℝ) / (q : ℝ)) * (180 * (M : ℝ)) =
        (172800 * (M : ℝ) ^ 2) * ((1 : ℝ) / (q : ℝ)) := by ring
    linarith
  have hharm_dvd : (∑ q ∈ (Finset.Icc 1 (2 * M)).filter (fun q => g ∣ q), (1 : ℝ) / (q : ℝ)) ≤
      (Real.log ((2 * M : ℕ) : ℝ) + 1) / (g : ℝ) := by
    have hg_pos : 0 < g := by omega
    have hbij : (∑ q ∈ (Finset.Icc 1 (2 * M)).filter (fun q => g ∣ q), (1 : ℝ) / (q : ℝ)) =
        ((1 : ℝ) / (g : ℝ)) * ∑ m ∈ Finset.Icc 1 (2 * M / g), (1 : ℝ) / (m : ℝ) := by
      rw [Finset.mul_sum]
      symm
      apply Finset.sum_bij (fun m _ => g * m)
      · intro m hm
        have hm' := Finset.mem_Icc.mp hm
        have hgm : g * m ≤ 2 * M := by have := (Nat.le_div_iff_mul_le hg_pos).mp hm'.2; linarith
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, hgm⟩, dvd_mul_right g m⟩
      · intro m₁ _ m₂ _ heq; exact Nat.eq_of_mul_eq_mul_left hg_pos heq
      · intro q hq
        have hq' := Finset.mem_filter.mp hq
        have hqI := Finset.mem_Icc.mp hq'.1
        rcases hq'.2 with ⟨m, rfl⟩
        refine ⟨m, Finset.mem_Icc.mpr ⟨?_, (Nat.le_div_iff_mul_le hg_pos).mpr (by linarith)⟩, rfl⟩
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0; simp at hqI
      · intro m _; push_cast; rw [one_div_mul_one_div]
    rw [hbij]
    have hsub : Finset.Icc 1 (2 * M / g) ⊆ Finset.Icc 1 (2 * M) :=
      Finset.Icc_subset_Icc_right (Nat.div_le_self (2 * M) g)
    have hle_h : (∑ m ∈ Finset.Icc 1 (2 * M / g), (1 : ℝ) / (m : ℝ)) ≤
        ∑ m ∈ Finset.Icc 1 (2 * M), (1 : ℝ) / (m : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hlog := harmonic_sum_le_log_add_one (D := 2 * M) (by omega)
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (hle_h.trans hlog) (Nat.cast_nonneg g)
  calc (∑ q ∈ (Finset.Icc 1 (2 * M)).filter (fun q => g ∣ q),
          ∑ lam ∈ Finset.range q, (gaussPairMult M q lam : ℝ) ^ 2)
      ≤ (172800 * (M : ℝ) ^ 2) *
          ∑ q ∈ (Finset.Icc 1 (2 * M)).filter (fun q => g ∣ q), (1 : ℝ) / (q : ℝ) := hstep1
    _ ≤ (172800 * (M : ℝ) ^ 2) * ((Real.log ((2 * M : ℕ) : ℝ) + 1) / (g : ℝ)) :=
        mul_le_mul_of_nonneg_left hharm_dvd (by positivity)
    _ = 172800 * (M : ℝ) ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1) / (g : ℝ) := by ring

/-- Even-refined lattice pair multiplicity for `(q, lam2)` with `lam2 < 2 * q`. -/
noncomputable def gaussPairMult2 (M q lam₂ : ℕ) : ℕ := by
  letI := Classical.propDecidable
  exact ((primaryPrimitiveSet M ×ˢ primaryPrimitiveSet M).filter
    (fun ww => gaussPairCong2 q lam₂ ww.1 ww.2)).card

lemma gaussPairMult2_le_gaussPairMult (M q lam₂ : ℕ) :
    gaussPairMult2 M q lam₂ ≤ gaussPairMult M q (lam₂ % q) := by
  classical
  unfold gaussPairMult2 gaussPairMult
  apply Finset.card_le_card
  intro ww hww
  have h := Finset.mem_filter.mp hww
  refine Finset.mem_filter.mpr ⟨h.1, h.2.1, ?_, ?_⟩
  · have h2q : (q : ℤ) ∣ (ww.2.re - (lam₂ : ℤ) * ww.1.re) :=
      dvd_trans (by exact_mod_cast (dvd_mul_left q 2)) h.2.2.1
    have hmod : (q : ℤ) ∣ ((lam₂ : ℤ) - ((lam₂ % q : ℕ) : ℤ)) := by
      have hdm := Nat.div_add_mod lam₂ q
      refine ⟨(lam₂ / q : ℕ), ?_⟩
      have hcast : (q : ℤ) * (lam₂ / q : ℕ) + (lam₂ % q : ℕ) = (lam₂ : ℤ) := by exact_mod_cast hdm
      linarith
    have hmul := dvd_mul_of_dvd_left hmod ww.1.re
    have := dvd_add h2q hmul
    convert this using 1; ring
  · have hmod : (q : ℤ) ∣ ((lam₂ : ℤ) - ((lam₂ % q : ℕ) : ℤ)) := by
      have hdm := Nat.div_add_mod lam₂ q
      refine ⟨(lam₂ / q : ℕ), ?_⟩
      have hcast : (q : ℤ) * (lam₂ / q : ℕ) + (lam₂ % q : ℕ) = (lam₂ : ℤ) := by exact_mod_cast hdm
      linarith
    have hmul := dvd_mul_of_dvd_left hmod ww.1.im
    have := dvd_add h.2.2.2 hmul
    convert this using 1; ring

/-- The set of coprime square roots of `lam` modulo `m`. -/
def sqRoots (m lam : ℕ) : Finset ℕ :=
  (Finset.range m).filter (fun u => Nat.Coprime u m ∧ u ^ 2 % m = lam % m)

/-- Core Cauchy-Schwarz bridge: bounds any weighted sum of `|setPairCount - main|` over
    `(q, lam2, u in sqRoots (2*q) lam2)` (with `g | q` and `0 <= w q lam2 <= gaussPairMult M q (lam2 % q)`)
    by `sum_sq_gaussPairMult_dvd_le` times the L2 equidistribution sum over `m in Icc 1 (4*M)`. -/
theorem sum_weighted_sqRoots_err_sq_le
    {ε Cd : ℝ} (hε : 0 < ε) (hCd_pos : 0 < Cd)
    (hdiv : ∀ k : ℕ, 1 ≤ k → ((Nat.divisors k).card : ℝ) ≤ Cd * (k : ℝ) ^ ε)
    {M g : ℕ} (hM : 1 ≤ M) (hg : 1 ≤ g)
    (A₁ A₂ : Finset ℕ) (w : ℕ → ℕ → ℝ)
    (hw_nn : ∀ q lam₂, 0 ≤ w q lam₂)
    (hw_le : ∀ q lam₂, w q lam₂ ≤ (gaussPairMult M q (lam₂ % q) : ℝ)) :
    (∑ q ∈ (Finset.Icc 1 (2 * M)).filter (fun q => g ∣ q),
      ∑ lam₂ ∈ Finset.range (2 * q),
        w q lam₂ * ∑ u ∈ sqRoots (2 * q) lam₂,
          |(setPairCount A₁ A₂ (2 * q) u : ℝ) -
            ((coprimeCard A₁ (2 * q) : ℝ) * (coprimeCard A₂ (2 * q) : ℝ)) /
              (Nat.totient (2 * q) : ℝ)|) ^ 2 ≤
      (4 * Cd * ((4 * M : ℕ) : ℝ) ^ ε *
        (172800 * (M : ℝ) ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1) / (g : ℝ))) *
      (∑ m ∈ Finset.Icc 1 (4 * M),
        ∑ u ∈ (Finset.range m).filter (fun u => Nat.Coprime u m),
          ((setPairCount A₁ A₂ m u : ℝ) -
            ((coprimeCard A₁ m : ℝ) * (coprimeCard A₂ m : ℝ)) / (Nat.totient m : ℝ)) ^ 2) := by
  set Qset := (Finset.Icc 1 (2 * M)).filter (fun q => g ∣ q)
  let err : ℕ → ℕ → ℝ := fun m u =>
    (setPairCount A₁ A₂ m u : ℝ) -
      ((coprimeCard A₁ m : ℝ) * (coprimeCard A₂ m : ℝ)) / (Nat.totient m : ℝ)
  -- Step 1: For each q, partition coprime u in range (2*q) by lam2 = u^2 % (2*q)
  have hpart_q : ∀ q ∈ Qset,
      (∑ lam₂ ∈ Finset.range (2 * q), w q lam₂ * ∑ u ∈ sqRoots (2 * q) lam₂, |err (2 * q) u|) =
      ∑ u ∈ (Finset.range (2 * q)).filter (fun u => Nat.Coprime u (2 * q)),
        w q (u ^ 2 % (2 * q)) * |err (2 * q) u| := by
    intro q hq
    have hq_pos : 0 < q := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1; omega
    have h2q_pos : 0 < 2 * q := by omega
    have hfiber := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.range (2 * q)).filter (fun u => Nat.Coprime u (2 * q)))
      (t := Finset.range (2 * q))
      (g := fun u => u ^ 2 % (2 * q))
      (fun u _ => Finset.mem_range.mpr (Nat.mod_lt _ h2q_pos))
      (fun u => w q (u ^ 2 % (2 * q)) * |err (2 * q) u|)
    rw [← hfiber]
    apply Finset.sum_congr rfl; intro lam₂ hlam₂
    have hlam_lt : lam₂ < 2 * q := Finset.mem_range.mp hlam₂
    have hset_eq : ((Finset.range (2 * q)).filter (fun u => Nat.Coprime u (2 * q))).filter
        (fun u => u ^ 2 % (2 * q) = lam₂) = sqRoots (2 * q) lam₂ := by
      ext u
      simp only [sqRoots, Finset.mem_filter, Nat.mod_eq_of_lt hlam_lt, and_assoc]
    rw [hset_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u hu
    have hu' := Finset.mem_filter.mp hu
    rw [hu'.2.2, Nat.mod_eq_of_lt hlam_lt]
  rw [Finset.sum_congr rfl hpart_q]
  -- Step 2: Cauchy-Schwarz over (q in Qset, u coprime to 2*q) using Finset.sigma
  let S : Finset (Σ q : ℕ, ℕ) :=
    Qset.sigma (fun q => (Finset.range (2 * q)).filter (fun u => Nat.Coprime u (2 * q)))
  have hsig_eq : (∑ q ∈ Qset, ∑ u ∈ (Finset.range (2 * q)).filter (fun u => Nat.Coprime u (2 * q)),
        w q (u ^ 2 % (2 * q)) * |err (2 * q) u|) =
      ∑ p ∈ S, w p.1 (p.2 ^ 2 % (2 * p.1)) * |err (2 * p.1) p.2| := by
    rw [Finset.sum_sigma]
  rw [hsig_eq]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun p => w p.1 (p.2 ^ 2 % (2 * p.1)))
    (fun p => |err (2 * p.1) p.2|)
  refine hcs.trans ?_
  have hfac1 : (∑ p ∈ S, (w p.1 (p.2 ^ 2 % (2 * p.1))) ^ 2) ≤
      4 * Cd * ((4 * M : ℕ) : ℝ) ^ ε *
        (172800 * (M : ℝ) ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1) / (g : ℝ)) := by
    rw [Finset.sum_sigma]
    have hper_q1 : ∀ q ∈ Qset,
        (∑ u ∈ (Finset.range (2 * q)).filter (fun u => Nat.Coprime u (2 * q)),
          (w q (u ^ 2 % (2 * q))) ^ 2) ≤
        4 * Cd * ((4 * M : ℕ) : ℝ) ^ ε *
          ∑ lam ∈ Finset.range q, (gaussPairMult M q lam : ℝ) ^ 2 := by
      intro q hq
      have hqI := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
      have h2q_pos : 0 < 2 * q := by omega
      have hfiber := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.range (2 * q)).filter (fun u => Nat.Coprime u (2 * q)))
        (t := Finset.range (2 * q))
        (g := fun u => u ^ 2 % (2 * q))
        (fun u _ => Finset.mem_range.mpr (Nat.mod_lt _ h2q_pos))
        (fun u => (w q (u ^ 2 % (2 * q))) ^ 2)
      rw [← hfiber]
      have hstep_lam : (∑ lam₂ ∈ Finset.range (2 * q),
          ∑ u ∈ ((Finset.range (2 * q)).filter (fun u => Nat.Coprime u (2 * q))).filter
            (fun u => u ^ 2 % (2 * q) = lam₂), (w q (u ^ 2 % (2 * q))) ^ 2) ≤
          (2 * Cd * ((4 * M : ℕ) : ℝ) ^ ε) *
            ∑ lam₂ ∈ Finset.range (2 * q), (gaussPairMult M q (lam₂ % q) : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro lam₂ hlam₂
        have hlam_lt : lam₂ < 2 * q := Finset.mem_range.mp hlam₂
        have hset_eq : ((Finset.range (2 * q)).filter (fun u => Nat.Coprime u (2 * q))).filter
            (fun u => u ^ 2 % (2 * q) = lam₂) = sqRoots (2 * q) lam₂ := by
          ext u; simp only [sqRoots, Finset.mem_filter, Nat.mod_eq_of_lt hlam_lt, and_assoc]
        rw [hset_eq]
        have hconst : ∀ u ∈ sqRoots (2 * q) lam₂,
            (w q (u ^ 2 % (2 * q))) ^ 2 = (w q lam₂) ^ 2 := by
          intro u hu
          have hu' := Finset.mem_filter.mp hu
          rw [hu'.2.2, Nat.mod_eq_of_lt hlam_lt]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        have hroot_card : ((sqRoots (2 * q) lam₂).card : ℝ) ≤
            2 * Cd * ((4 * M : ℕ) : ℝ) ^ ε := by
          have hc1 : ((sqRoots (2 * q) lam₂).card : ℝ) ≤ 2 * ((Nat.divisors (2 * q)).card : ℝ) := by
            exact_mod_cast sq_roots_mod_count_le (2 * q) lam₂ (by omega)
          have hc2 := hdiv (2 * q) (by omega)
          have hc3 : ((2 * q : ℕ) : ℝ) ^ ε ≤ ((4 * M : ℕ) : ℝ) ^ ε :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 2 * q ≤ 4 * M)) hε.le
          nlinarith [hCd_pos]
        have hw_sq : (w q lam₂) ^ 2 ≤ (gaussPairMult M q (lam₂ % q) : ℝ) ^ 2 :=
          pow_le_pow_left₀ (hw_nn q lam₂) (hw_le q lam₂) 2
        exact mul_le_mul hroot_card hw_sq (sq_nonneg _) (by positivity)
      have hdouble : (∑ lam₂ ∈ Finset.range (2 * q), (gaussPairMult M q (lam₂ % q) : ℝ) ^ 2) =
          2 * ∑ lam ∈ Finset.range q, (gaussPairMult M q lam : ℝ) ^ 2 := by
        have hsplit : Finset.range (2 * q) = Finset.range q ∪ (Finset.range q).image (fun lam => lam + q) := by
          ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
          constructor
          · intro hx
            by_cases hlt : x < q
            · exact Or.inl hlt
            · exact Or.inr ⟨x - q, by omega, by omega⟩
          · rintro (h | ⟨y, hy, rfl⟩) <;> omega
        have hdisj : Disjoint (Finset.range q) ((Finset.range q).image (fun lam => lam + q)) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_range, Finset.mem_image] at hx1 hx2
          rcases hx2 with ⟨y, _, rfl⟩; omega
        rw [hsplit, Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => by omega)]
        have h1 : ∀ lam ∈ Finset.range q, (gaussPairMult M q (lam % q) : ℝ) ^ 2 =
            (gaussPairMult M q lam : ℝ) ^ 2 := fun lam h => by rw [Nat.mod_eq_of_lt (Finset.mem_range.mp h)]
        have h2 : ∀ lam ∈ Finset.range q, (gaussPairMult M q ((lam + q) % q) : ℝ) ^ 2 =
            (gaussPairMult M q lam : ℝ) ^ 2 := fun lam h => by
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (Finset.mem_range.mp h)]
        rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]; ring
      rw [hdouble] at hstep_lam
      linarith
    calc (∑ q ∈ Qset, ∑ u ∈ (Finset.range (2 * q)).filter (fun u => Nat.Coprime u (2 * q)),
            (w q (u ^ 2 % (2 * q))) ^ 2)
        ≤ ∑ q ∈ Qset, 4 * Cd * ((4 * M : ℕ) : ℝ) ^ ε *
            ∑ lam ∈ Finset.range q, (gaussPairMult M q lam : ℝ) ^ 2 :=
          Finset.sum_le_sum hper_q1
      _ = 4 * Cd * ((4 * M : ℕ) : ℝ) ^ ε *
            ∑ q ∈ Qset, ∑ lam ∈ Finset.range q, (gaussPairMult M q lam : ℝ) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ 4 * Cd * ((4 * M : ℕ) : ℝ) ^ ε *
            (172800 * (M : ℝ) ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1) / (g : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_sq_gaussPairMult_dvd_le hM hg) (by positivity)
  have hfac2 : (∑ p ∈ S, |err (2 * p.1) p.2| ^ 2) ≤
      ∑ m ∈ Finset.Icc 1 (4 * M),
        ∑ u ∈ (Finset.range m).filter (fun u => Nat.Coprime u m), (err m u) ^ 2 := by
    rw [Finset.sum_sigma]
    have hsq_abs : ∀ q ∈ Qset,
        (∑ u ∈ (Finset.range (2 * q)).filter (fun u => Nat.Coprime u (2 * q)), |err (2 * q) u| ^ 2) =
        ∑ u ∈ (Finset.range (2 * q)).filter (fun u => Nat.Coprime u (2 * q)), (err (2 * q) u) ^ 2 :=
      fun _ _ => Finset.sum_congr rfl (fun _ _ => sq_abs _)
    rw [Finset.sum_congr rfl hsq_abs]
    have hmap : (∑ q ∈ Qset, ∑ u ∈ (Finset.range (2 * q)).filter (fun u => Nat.Coprime u (2 * q)),
          (err (2 * q) u) ^ 2) =
        ∑ m ∈ Qset.image (fun q => 2 * q),
          ∑ u ∈ (Finset.range m).filter (fun u => Nat.Coprime u m), (err m u) ^ 2 := by
      rw [Finset.sum_image]
      intro a _ b _ h; dsimp only at h; omega
    rw [hmap]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      rcases Finset.mem_image.mp hm with ⟨q, hq, rfl⟩
      have hqI := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro _ _ _; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  exact mul_le_mul hfac1 hfac2 (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)

end LatticeMultiplicityRefined

section PairL2Bounds

/-- Helper: `subPrimes X H j` equals `(Finset.Icc (subLeft X H j + 1) (subRight X H j)).filter Nat.Prime`,
    so its `4`-th moment character sum equals the `primePairCount` L2 sum. -/
lemma subPrimes_fourth_moment_eq_primePairCount_l2 (X H j q : ℕ) (hq : 1 ≤ q) :
    (1 / (Nat.totient q : ℝ)) *
      (letI : DecidablePred (fun χ : DirichletCharacter ℂ q => χ ≠ 1) := Classical.decPred _;
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ ≠ 1),
        ‖∑ a ∈ subPrimes X H j, χ (a : ZMod q)‖ ^ 4) =
    ∑ u ∈ (Finset.range q).filter (fun u => Nat.Coprime u q),
      ((primePairCount (subLeft X H j) (subRight X H j) q u : ℝ) -
        ((coprimePrimeCount (subLeft X H j) (subRight X H j) q : ℝ) ^ 2) / (Nat.totient q : ℝ)) ^ 2 := by
  have heq : subPrimes X H j = (Finset.Icc (subLeft X H j + 1) (subRight X H j)).filter Nat.Prime := by
    ext p
    unfold subPrimes
    simp only [Finset.mem_filter]
  rw [heq, ← primePairCount_l2_identity (subLeft X H j) (subRight X H j) q hq]

/-- Unified L2 equidistribution bound for any pair `(A1, A2)` where each `Ai` is either
    `subPrimes X H ji` or `subRoughs X z0 H ji`. -/
theorem subBox_pair_l2_sum_le (ε : ℝ) (hε : 0 < ε) :
    ∃ C_pair : ℝ, 0 < C_pair ∧ ∀ (X z₀ H j₁ j₂ k Q₀ Q : ℕ),
      100000 ≤ X → 2 ≤ z₀ → 1 ≤ H → j₁ < H → j₂ < H → 2 ≤ Q₀ → Q₀ ≤ Q →
      let P₂ := boxP2 X
      let E : ℝ := (Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)
      let B_l2 : ℝ :=
        C_pair * (Q : ℝ) ^ (3 * ε) * (Real.log (Q : ℝ) + 1) *
          ((Q₀ : ℝ) ^ 6 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (P₂ : ℝ) ^ ((25 : ℝ) / 8) +
            (Q₀ : ℝ) * ((P₂ : ℝ) * E) ^ 4 +
            (Q₀ : ℝ) * (Real.log (P₂ : ℝ) + 1) * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4 +
            (P₂ : ℝ) ^ (6 * ε) * ((P₂ : ℝ) ^ 4 / (Q₀ : ℝ) + (Q : ℝ) * (P₂ : ℝ) ^ 2) +
            (Q : ℝ) * (Real.log (Q : ℝ) + 1) ^ 4)
      ∀ (A₁ A₂ : Finset ℕ),
        (A₁ = subPrimes X H j₁ ∨ A₁ = subRoughs X z₀ H j₁) →
        (A₂ = subPrimes X H j₂ ∨ A₂ = subRoughs X z₀ H j₂) →
        (∑ m ∈ Finset.Icc 1 Q, ∑ u ∈ (Finset.range m).filter (fun u => Nat.Coprime u m),
          ((setPairCount A₁ A₂ m u : ℝ) -
            ((coprimeCard A₁ m : ℝ) * (coprimeCard A₂ m : ℝ)) / (Nat.totient m : ℝ)) ^ 2) ≤ B_l2 := by
  obtain ⟨C_eq, hCeq_pos, hpeq⟩ := prime_pairs_l2_equidistribution
  obtain ⟨C_r, hCr_pos, hreq⟩ := roughInterval_fourth_moment_sum_bound ε hε
  refine ⟨max C_eq C_r, by positivity, fun X z₀ H j₁ j₂ k Q₀ Q hX hz₀ hH hj₁ hj₂ hQ₀ hQ₀Q => ?_⟩
  dsimp only
  intro A₁ A₂ hA₁ hA₂
  set P₂ := boxP2 X
  set E : ℝ := (Real.log (z₀ : ℝ) + 1) ^ (2 * k + 1) / ((Nat.factorial (2 * k + 1) : ℕ) : ℝ)
  set C_pair := max C_eq C_r
  set B_l2 : ℝ :=
    C_pair * (Q : ℝ) ^ (3 * ε) * (Real.log (Q : ℝ) + 1) *
      ((Q₀ : ℝ) ^ 6 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (P₂ : ℝ) ^ ((25 : ℝ) / 8) +
        (Q₀ : ℝ) * ((P₂ : ℝ) * E) ^ 4 +
        (Q₀ : ℝ) * (Real.log (P₂ : ℝ) + 1) * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4 +
        (P₂ : ℝ) ^ (6 * ε) * ((P₂ : ℝ) ^ 4 / (Q₀ : ℝ) + (Q : ℝ) * (P₂ : ℝ) ^ 2) +
        (Q : ℝ) * (Real.log (Q : ℝ) + 1) ^ 4)
  -- Helper: fourth moment bound for a single set A in {subPrimes j, subRoughs j}
  have hsingle : ∀ (j : ℕ) (hj : j < H) (A : Finset ℕ),
      (A = subPrimes X H j ∨ A = subRoughs X z₀ H j) →
      (∑ m ∈ Finset.Icc 1 Q, (1 / (Nat.totient m : ℝ)) *
        (letI : DecidablePred (fun χ : DirichletCharacter ℂ m => χ ≠ 1) := Classical.decPred _;
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ m)).filter (fun χ => χ ≠ 1),
          ‖∑ a ∈ A, χ (a : ZMod m)‖ ^ 4)) ≤ B_l2 := by
    intro j hj A hA
    have hP1_ge : 1 ≤ subLeft X H j := by
      have h0 := boxP1_le_subLeft_add_one (H := H) (j := j) hX
      have h4 := (box_params_ge hX).1
      omega
    have hLR : subLeft X H j ≤ subRight X H j := subLeft_le_subRight X H j
    have hR_le : subRight X H j ≤ P₂ := subRight_le_boxP2 hX hH hj
    have hR_r : (subRight X H j : ℝ) ≤ (P₂ : ℝ) := by exact_mod_cast hR_le
    have hP2_ge1 : (1 : ℝ) ≤ (P₂ : ℝ) := by
      have := (box_params_ge hX).1; have := (box_params_ge hX).2.1; exact_mod_cast (by omega : 1 ≤ P₂)
    have hQ_ge1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q)
    have hQrpow_ge1 : (1 : ℝ) ≤ (Q : ℝ) ^ (3 * ε) := Real.one_le_rpow hQ_ge1 (by positivity)
    have hP2rpow_ge1 : (1 : ℝ) ≤ (P₂ : ℝ) ^ (6 * ε) := Real.one_le_rpow hP2_ge1 (by positivity)
    have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) + 1 := by
      have := Real.log_nonneg hQ_ge1; linarith
    have hlogQ0_nn : 0 ≤ Real.log (Q₀ : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q₀)
      have := Real.log_nonneg this; linarith
    have hlogP2_nn : 0 ≤ Real.log (P₂ : ℝ) + 1 := by
      have := Real.log_nonneg hP2_ge1; linarith
    rcases hA with rfl | rfl
    · -- Prime case: use prime_pairs_l2_equidistribution
      have heq_l2 : (∑ m ∈ Finset.Icc 1 Q, (1 / (Nat.totient m : ℝ)) *
          (letI : DecidablePred (fun χ : DirichletCharacter ℂ m => χ ≠ 1) := Classical.decPred _;
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ m)).filter (fun χ => χ ≠ 1),
            ‖∑ a ∈ subPrimes X H j, χ (a : ZMod m)‖ ^ 4)) =
          ∑ m ∈ Finset.Icc 1 Q, ∑ u ∈ (Finset.range m).filter (fun u => Nat.Coprime u m),
            ((primePairCount (subLeft X H j) (subRight X H j) m u : ℝ) -
              ((coprimePrimeCount (subLeft X H j) (subRight X H j) m : ℝ) ^ 2) / (Nat.totient m : ℝ)) ^ 2 := by
        apply Finset.sum_congr rfl; intro m hm
        exact subPrimes_fourth_moment_eq_primePairCount_l2 X H j m (Finset.mem_Icc.mp hm).1
      rw [heq_l2]
      refine (hpeq (subLeft X H j) (subRight X H j) Q₀ Q hP1_ge hLR hQ₀ hQ₀Q).trans ?_
      have h1 : (subRight X H j : ℝ) ^ ((25 : ℝ) / 8) ≤ (P₂ : ℝ) ^ ((25 : ℝ) / 8) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hR_r (by norm_num)
      have h2 : (subRight X H j : ℝ) ^ 4 / (Q₀ : ℝ) ≤ (P₂ : ℝ) ^ 4 / (Q₀ : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hR_r 4) (by positivity)
      have h3 : (Q : ℝ) * (subRight X H j : ℝ) ^ 2 ≤ (Q : ℝ) * (P₂ : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hR_r 2) (by positivity)
      have h4 : (P₂ : ℝ) ^ 4 / (Q₀ : ℝ) + (Q : ℝ) * (P₂ : ℝ) ^ 2 ≤
          (P₂ : ℝ) ^ (6 * ε) * ((P₂ : ℝ) ^ 4 / (Q₀ : ℝ) + (Q : ℝ) * (P₂ : ℝ) ^ 2) := by
        nlinarith [show (0 : ℝ) ≤ (P₂ : ℝ) ^ 4 / (Q₀ : ℝ) + (Q : ℝ) * (P₂ : ℝ) ^ 2 by positivity]
      have hC1 : C_eq * (Real.log (Q : ℝ) + 1) ≤ C_pair * (Q : ℝ) ^ (3 * ε) * (Real.log (Q : ℝ) + 1) := by
        have hleC : C_eq ≤ C_pair := le_max_left _ _
        have hleQ : C_pair ≤ C_pair * (Q : ℝ) ^ (3 * ε) := by nlinarith [hCeq_pos]
        exact mul_le_mul_of_nonneg_right (hleC.trans hleQ) hlogQ_nn
      have hinner : ((Q₀ : ℝ) ^ 6 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (subRight X H j : ℝ) ^ ((25 : ℝ) / 8) +
            (subRight X H j : ℝ) ^ 4 / (Q₀ : ℝ) + (Q : ℝ) * (subRight X H j : ℝ) ^ 2 +
            (Q : ℝ) * (Real.log (Q : ℝ) + 1) ^ 4) ≤
          ((Q₀ : ℝ) ^ 6 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (P₂ : ℝ) ^ ((25 : ℝ) / 8) +
            (Q₀ : ℝ) * ((P₂ : ℝ) * E) ^ 4 +
            (Q₀ : ℝ) * (Real.log (P₂ : ℝ) + 1) * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4 +
            (P₂ : ℝ) ^ (6 * ε) * ((P₂ : ℝ) ^ 4 / (Q₀ : ℝ) + (Q : ℝ) * (P₂ : ℝ) ^ 2) +
            (Q : ℝ) * (Real.log (Q : ℝ) + 1) ^ 4) := by
        have ht1 : (Q₀ : ℝ) ^ 6 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (subRight X H j : ℝ) ^ ((25 : ℝ) / 8) ≤
            (Q₀ : ℝ) ^ 6 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (P₂ : ℝ) ^ ((25 : ℝ) / 8) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        have hnn_a : 0 ≤ (Q₀ : ℝ) * ((P₂ : ℝ) * E) ^ 4 := by positivity
        have hnn_b : 0 ≤ (Q₀ : ℝ) * (Real.log (P₂ : ℝ) + 1) * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4 := by
          positivity
        linarith
      exact mul_le_mul hC1 hinner (by positivity) (by positivity)
    · -- Rough case: use roughInterval_fourth_moment_sum_bound
      unfold subRoughs
      refine (hreq (subLeft X H j) (subRight X H j) z₀ k Q₀ Q hP1_ge hLR hz₀ hQ₀ hQ₀Q).trans ?_
      have hC2 : C_r * (Q : ℝ) ^ (3 * ε) * (Real.log (Q : ℝ) + 1) ≤
          C_pair * (Q : ℝ) ^ (3 * ε) * (Real.log (Q : ℝ) + 1) := by
        have hleC : C_r ≤ C_pair := le_max_right _ _
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hleC (by positivity)) hlogQ_nn
      have hE_nn : 0 ≤ E := by
        dsimp only [E]
        have : 0 ≤ Real.log (z₀ : ℝ) + 1 := by
          have : (1 : ℝ) ≤ (z₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ z₀)
          have := Real.log_nonneg this; linarith
        positivity
      have hlogR_le : Real.log (subRight X H j : ℝ) + 1 ≤ Real.log (P₂ : ℝ) + 1 := by
        have hR_pos : (0 : ℝ) < (subRight X H j : ℝ) := by exact_mod_cast (by omega : 0 < subRight X H j)
        linarith [Real.log_le_log hR_pos hR_r]
      have h1 : (Q₀ : ℝ) * ((subRight X H j : ℝ) * E) ^ 4 ≤ (Q₀ : ℝ) * ((P₂ : ℝ) * E) ^ 4 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hR_r hE_nn) 4) (by positivity)
      have h2 : (Q₀ : ℝ) * (Real.log (subRight X H j : ℝ) + 1) * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4 ≤
          (Q₀ : ℝ) * (Real.log (P₂ : ℝ) + 1) * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogR_le (by positivity)) (by positivity)
      have h3 : (subRight X H j : ℝ) ^ (6 * ε) *
            ((subRight X H j : ℝ) ^ 4 / (Q₀ : ℝ) + (Q : ℝ) * (subRight X H j : ℝ) ^ 2) ≤
          (P₂ : ℝ) ^ (6 * ε) * ((P₂ : ℝ) ^ 4 / (Q₀ : ℝ) + (Q : ℝ) * (P₂ : ℝ) ^ 2) :=
        mul_le_mul
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hR_r (by linarith))
          (add_le_add
            (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hR_r 4) (by positivity))
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hR_r 2) (by positivity)))
          (by positivity) (by positivity)
      have hinner : ((Q₀ : ℝ) * ((subRight X H j : ℝ) * E) ^ 4 +
            (Q₀ : ℝ) * (Real.log (subRight X H j : ℝ) + 1) * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4 +
            (subRight X H j : ℝ) ^ (6 * ε) *
              ((subRight X H j : ℝ) ^ 4 / (Q₀ : ℝ) + (Q : ℝ) * (subRight X H j : ℝ) ^ 2)) ≤
          ((Q₀ : ℝ) ^ 6 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (P₂ : ℝ) ^ ((25 : ℝ) / 8) +
            (Q₀ : ℝ) * ((P₂ : ℝ) * E) ^ 4 +
            (Q₀ : ℝ) * (Real.log (P₂ : ℝ) + 1) * (((Q₀ : ℝ) + (z₀ : ℝ)) * (z₀ : ℝ) ^ (2 * k)) ^ 4 +
            (P₂ : ℝ) ^ (6 * ε) * ((P₂ : ℝ) ^ 4 / (Q₀ : ℝ) + (Q : ℝ) * (P₂ : ℝ) ^ 2) +
            (Q : ℝ) * (Real.log (Q : ℝ) + 1) ^ 4) := by
        have hnn1 : 0 ≤ (Q₀ : ℝ) ^ 6 * (Real.log (Q₀ : ℝ) + 1) ^ 4 * (P₂ : ℝ) ^ ((25 : ℝ) / 8) := by positivity
        have hnn2 : 0 ≤ (Q : ℝ) * (Real.log (Q : ℝ) + 1) ^ 4 := by positivity
        linarith
      have hlogR_nn : 0 ≤ Real.log (subRight X H j : ℝ) + 1 := by
        have : (1 : ℝ) ≤ (subRight X H j : ℝ) := by exact_mod_cast (by omega : 1 ≤ subRight X H j)
        have := Real.log_nonneg this; linarith
      exact mul_le_mul hC2 hinner (by positivity) (by positivity)
  -- Combine via setPairCount_l2_le_fourth_moments
  calc (∑ m ∈ Finset.Icc 1 Q, ∑ u ∈ (Finset.range m).filter (fun u => Nat.Coprime u m),
        ((setPairCount A₁ A₂ m u : ℝ) -
          ((coprimeCard A₁ m : ℝ) * (coprimeCard A₂ m : ℝ)) / (Nat.totient m : ℝ)) ^ 2)
      ≤ ∑ m ∈ Finset.Icc 1 Q,
          ((1 / 2) * ((1 / (Nat.totient m : ℝ)) *
            (letI : DecidablePred (fun χ : DirichletCharacter ℂ m => χ ≠ 1) := Classical.decPred _;
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ m)).filter (fun χ => χ ≠ 1),
              ‖∑ a ∈ A₁, χ (a : ZMod m)‖ ^ 4)) +
          (1 / 2) * ((1 / (Nat.totient m : ℝ)) *
            (letI : DecidablePred (fun χ : DirichletCharacter ℂ m => χ ≠ 1) := Classical.decPred _;
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ m)).filter (fun χ => χ ≠ 1),
              ‖∑ a ∈ A₂, χ (a : ZMod m)‖ ^ 4))) := by
        apply Finset.sum_le_sum; intro m hm
        exact setPairCount_l2_le_fourth_moments A₁ A₂ m (Finset.mem_Icc.mp hm).1
    _ = (1 / 2) * ((∑ m ∈ Finset.Icc 1 Q, (1 / (Nat.totient m : ℝ)) *
            (letI : DecidablePred (fun χ : DirichletCharacter ℂ m => χ ≠ 1) := Classical.decPred _;
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ m)).filter (fun χ => χ ≠ 1),
              ‖∑ a ∈ A₁, χ (a : ZMod m)‖ ^ 4)) +
          (∑ m ∈ Finset.Icc 1 Q, (1 / (Nat.totient m : ℝ)) *
            (letI : DecidablePred (fun χ : DirichletCharacter ℂ m => χ ≠ 1) := Classical.decPred _;
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ m)).filter (fun χ => χ ≠ 1),
              ‖∑ a ∈ A₂, χ (a : ZMod m)‖ ^ 4))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
    _ ≤ (1 / 2) * (B_l2 + B_l2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact add_le_add (hsingle j₁ hj₁ A₁ hA₁) (hsingle j₂ hj₂ A₂ hA₂)
    _ = B_l2 := by ring

end PairL2Bounds

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
