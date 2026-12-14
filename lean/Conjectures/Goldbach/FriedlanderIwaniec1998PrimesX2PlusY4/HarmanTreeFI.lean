import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.FundamentalLemmaFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.PsiMod4Asymptotic

/-!
# Harman Reverse-Buchstab Tree Decomposition for Friedlander-Iwaniec (1998)

Implements the exact finite-set reverse-Buchstab telescoping identity on `[z₀, A)` with
stopping threshold `V`, sending all interior nodes `d < V` to `z₀`-rough congruence sums
(discharged unconditionally by an enhanced Brun-Hooley Fundamental Lemma up to `V ≤ x^(3/10)`)
and all stopping leaves `d ∈ harmanBoundary z₀ A V` strictly into the Type II bilinear window
`[V, U)` when `(V - 1) * (A - 1) < U`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators

/-! ### Section 1: Harman Interior and Boundary Sets and Shifted Buchstab Step -/

/-- Interior nodes of the reverse-Buchstab tree: squarefree `z₀`-rough integers `2 ≤ d < V`
whose prime factors are all strictly less than `A`. -/
noncomputable def harmanInterior (z₀ A V : ℕ) : Finset ℕ :=
  letI := Classical.propDecidable
  (Finset.Icc 2 (V - 1)).filter
    (fun d => Squarefree d ∧ isRough z₀ d ∧ ∀ p ∈ d.primeFactors, p < A)

/-- Stopping boundary leaves of the reverse-Buchstab tree: squarefree `z₀`-rough integers
`V ≤ d ≤ V * A` whose prime factors are all `< A` and whose parent `d / d.minFac` is `< V`. -/
noncomputable def harmanBoundary (z₀ A V : ℕ) : Finset ℕ :=
  letI := Classical.propDecidable
  (Finset.Icc V (V * A)).filter
    (fun d => Squarefree d ∧ isRough z₀ d ∧ (∀ p ∈ d.primeFactors, p < A) ∧ d / d.minFac < V)

lemma mem_harmanInterior_iff {z₀ A V d : ℕ} :
    d ∈ harmanInterior z₀ A V ↔
      (2 ≤ d ∧ d ≤ V - 1) ∧ Squarefree d ∧ isRough z₀ d ∧ ∀ p ∈ d.primeFactors, p < A := by
  classical
  simp only [harmanInterior, Finset.mem_filter, Finset.mem_Icc]

lemma mem_harmanBoundary_iff {z₀ A V d : ℕ} :
    d ∈ harmanBoundary z₀ A V ↔
      (V ≤ d ∧ d ≤ V * A) ∧ Squarefree d ∧ isRough z₀ d ∧
        (∀ p ∈ d.primeFactors, p < A) ∧ d / d.minFac < V := by
  classical
  simp only [harmanBoundary, Finset.mem_filter, Finset.mem_Icc]

lemma odd_of_isRough_ge_three {z₀ d : ℕ} (hz3 : 3 ≤ z₀) (hr : isRough z₀ d) : Odd d :=
  isRough_three_iff_odd.mp (isRough_mono hz3 hr)

/-- Every boundary node `d ∈ harmanBoundary z₀ A V` satisfies `V ≤ d` and `d ≤ (V - 1) * (A - 1)`,
hence `d < U` whenever `2 ≤ V`, `2 ≤ A`, and `(V - 1) * (A - 1) < U`. -/
lemma harmanBoundary_lt_of_mul_le {z₀ A V U d : ℕ}
    (hV2 : 2 ≤ V) (_hA2 : 2 ≤ A) (hd : d ∈ harmanBoundary z₀ A V)
    (hVA : (V - 1) * (A - 1) < U) :
    V ≤ d ∧ d < U := by
  rcases mem_harmanBoundary_iff.mp hd with ⟨⟨hdV, _⟩, hd_sqf, _, hd_ltA, hdiv_lt⟩
  refine ⟨hdV, ?_⟩
  have hd_ge2 : 2 ≤ d := le_trans hV2 hdV
  have hmin_pr : d.minFac.Prime := Nat.minFac_prime (by omega)
  have hmin_dvd : d.minFac ∣ d := Nat.minFac_dvd d
  have hmin_mem : d.minFac ∈ d.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hmin_pr, hmin_dvd, hd_sqf.ne_zero⟩
  have hmin_lt : d.minFac < A := hd_ltA d.minFac hmin_mem
  have h1 : d / d.minFac ≤ V - 1 := by omega
  have h2 : d.minFac ≤ A - 1 := by omega
  have hmul : d = (d / d.minFac) * d.minFac := (Nat.div_mul_cancel hmin_dvd).symm
  calc d = (d / d.minFac) * d.minFac := hmul
    _ ≤ (V - 1) * (A - 1) := Nat.mul_le_mul h1 h2
    _ < U := hVA

/-- Shifted 1-step Buchstab identity on multiples of `d`:
`S_d(w, N, z₀) = S_d(w, N, z₁) + ∑_{z₀ ≤ q < z₁, q prime} S_{d * q}(w, N, q)`. -/
lemma siftedCongSum_buchstab_step (w : ℕ → ℝ) (N d z₀ z₁ : ℕ)
    (hz₀ : 2 ≤ z₀) (hz : z₀ ≤ z₁) :
    siftedCongSum w N d z₀ =
      siftedCongSum w N d z₁ +
        ∑ q ∈ (Finset.Icc z₀ (z₁ - 1)).filter Nat.Prime, siftedCongSum w N (d * q) q := by
  have hb := buchstab_identity (fun m => w (d * m)) (N / d) z₀ z₁ hz₀ hz
  have hs0 : siftedSum (fun m => w (d * m)) (N / d) z₀ = siftedCongSum w N d z₀ := rfl
  have hs1 : siftedSum (fun m => w (d * m)) (N / d) z₁ = siftedCongSum w N d z₁ := rfl
  rw [hs0, hs1] at hb
  rw [hb]
  congr 1
  unfold buchstabTerm
  apply Finset.sum_congr rfl
  intro q _
  unfold siftedCongSum
  rw [Nat.div_div_eq_div_mul]
  apply Finset.sum_congr rfl
  intro m _
  rw [mul_assoc]

/-- Key arithmetic lemma: if `2 ≤ d'`, `q` is prime, and `q < d'.minFac`, then
`¬ q ∣ d'`, `Nat.Coprime d' q`, `(d' * q).minFac = q`, and `(d' * q) / (d' * q).minFac = d'`. -/
private lemma mul_prime_lt_minFac_props {d' q : ℕ} (hd'2 : 2 ≤ d') (hq_pr : q.Prime)
    (hq_lt : q < d'.minFac) :
    ¬ q ∣ d' ∧ Nat.Coprime d' q ∧ (d' * q).minFac = q ∧ (d' * q) / (d' * q).minFac = d' := by
  have hndvd : ¬ q ∣ d' := by
    intro hdvd
    have hle := Nat.minFac_le_of_dvd hq_pr.two_le hdvd
    omega
  have hcop : Nat.Coprime d' q := (hq_pr.coprime_iff_not_dvd.mpr hndvd).symm
  have hdq_ne1 : d' * q ≠ 1 := by
    have hq2 := hq_pr.two_le
    nlinarith
  have hm_pr : (d' * q).minFac.Prime := Nat.minFac_prime hdq_ne1
  have hm_dvd : (d' * q).minFac ∣ d' * q := Nat.minFac_dvd (d' * q)
  have hm_le_q : (d' * q).minFac ≤ q :=
    Nat.minFac_le_of_dvd hq_pr.two_le (dvd_mul_left q d')
  have hm_eq_q : (d' * q).minFac = q := by
    rcases hm_pr.dvd_mul.mp hm_dvd with hd1 | hd2
    · have hge := Nat.minFac_le_of_dvd hm_pr.two_le hd1
      omega
    · exact (hq_pr.eq_one_or_self_of_dvd _ hd2).resolve_left hm_pr.ne_one
  refine ⟨hndvd, hcop, hm_eq_q, ?_⟩
  rw [hm_eq_q]
  exact Nat.mul_div_cancel d' hq_pr.pos

/-- Exact Finite-Set Reverse-Buchstab Telescoping Identity:
for any `w : ℕ → ℝ` and `2 ≤ z₀ ≤ A ≤ V`,
`buchstabTerm w N z₀ A =
  ∑_{d ∈ harmanInterior z₀ A V} (-μ(d)) * siftedCongSum w N d z₀ +
  ∑_{d ∈ harmanBoundary z₀ A V} (-μ(d)) * siftedCongSum w N d d.minFac`. -/
theorem harman_tree_buchstab_identity (w : ℕ → ℝ) (N z₀ A V : ℕ)
    (hz₀ : 2 ≤ z₀) (hzA : z₀ ≤ A) (hAV : A ≤ V) :
    buchstabTerm w N z₀ A =
      (∑ d ∈ harmanInterior z₀ A V,
        (-(ArithmeticFunction.moebius d : ℝ)) * siftedCongSum w N d z₀) +
      (∑ d ∈ harmanBoundary z₀ A V,
        (-(ArithmeticFunction.moebius d : ℝ)) * siftedCongSum w N d d.minFac) := by
  classical
  set I := harmanInterior z₀ A V
  set B := harmanBoundary z₀ A V
  set I_pr := I.filter Nat.Prime
  set I_comp := I.filter (fun d => ¬ Nat.Prime d)
  have hV2 : 2 ≤ V := le_trans hz₀ (le_trans hzA hAV)
  -- Step 1: Identify I_pr with (Icc z₀ (A - 1)).filter Nat.Prime
  have hIpr_eq : I_pr = (Finset.Icc z₀ (A - 1)).filter Nat.Prime := by
    ext p
    simp only [I_pr, I, mem_harmanInterior_iff, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨_, _⟩, _, hp_rough, hp_ltA⟩, hp_pr⟩
      have hp_ge : z₀ ≤ p := by
        by_contra hlt; push Not at hlt
        exact hp_rough p hlt hp_pr (dvd_refl p)
      have hp_mem : p ∈ p.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_refl p, hp_pr.ne_zero⟩
      have hpA : p < A := hp_ltA p hp_mem
      exact ⟨⟨hp_ge, by omega⟩, hp_pr⟩
    · rintro ⟨⟨hp_ge, hp_le⟩, hp_pr⟩
      have hpA : p < A := by
        have hA_pos : 1 ≤ A := le_trans (by omega : 1 ≤ z₀) hzA
        omega
      refine ⟨⟨⟨hp_pr.two_le, by omega⟩, hp_pr.squarefree, ?_, ?_⟩, hp_pr⟩
      · intro q hq_lt hq_pr hqd
        have hqp : q = p := (hp_pr.eq_one_or_self_of_dvd q hqd).resolve_left hq_pr.ne_one
        omega
      · intro q hq
        rw [hp_pr.primeFactors, Finset.mem_singleton] at hq
        subst hq; exact hpA
  -- Step 2: Sum of (-μ(d)) * SCS(d, d.minFac) over I_pr equals buchstabTerm w N z₀ A
  have hsum_pr :
      (∑ d ∈ I_pr, (-(ArithmeticFunction.moebius d : ℝ)) * siftedCongSum w N d d.minFac) =
        buchstabTerm w N z₀ A := by
    rw [hIpr_eq]
    unfold buchstabTerm
    apply Finset.sum_congr rfl
    intro p hp
    have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
    rw [ArithmeticFunction.moebius_apply_prime hp_pr, hp_pr.minFac_eq]
    push_cast; ring
  -- Step 3: Expand (-μ(d)) * SCS(d, d.minFac) for every d ∈ I
  have hstep_I : ∀ d ∈ I,
      (-(ArithmeticFunction.moebius d : ℝ)) * siftedCongSum w N d d.minFac =
        (-(ArithmeticFunction.moebius d : ℝ)) * siftedCongSum w N d z₀ +
        ∑ q ∈ (Finset.Icc z₀ (d.minFac - 1)).filter Nat.Prime,
          (ArithmeticFunction.moebius d : ℝ) * siftedCongSum w N (d * q) q := by
    intro d hd
    rcases mem_harmanInterior_iff.mp hd with ⟨⟨hd2, _⟩, _, hd_rough, _⟩
    have hm_pr : d.minFac.Prime := Nat.minFac_prime (by omega)
    have hm_dvd : d.minFac ∣ d := Nat.minFac_dvd d
    have hz_le_m : z₀ ≤ d.minFac := by
      by_contra hlt; push Not at hlt
      exact hd_rough d.minFac hlt hm_pr hm_dvd
    rw [siftedCongSum_buchstab_step w N d z₀ d.minFac hz₀ hz_le_m, mul_add, Finset.mul_sum]
    have hneg_sum :
        -(∑ q ∈ (Finset.Icc z₀ (d.minFac - 1)).filter Nat.Prime,
            (ArithmeticFunction.moebius d : ℝ) * siftedCongSum w N (d * q) q) =
        ∑ q ∈ (Finset.Icc z₀ (d.minFac - 1)).filter Nat.Prime,
          (-(ArithmeticFunction.moebius d : ℝ)) * siftedCongSum w N (d * q) q := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro q _; ring
    linarith
  -- Step 4: Bijection between Sigma_{d' ∈ I} {z₀ ≤ q < d'.minFac prime} and I_comp ∪ B
  have hdisj_CB : Disjoint I_comp B := by
    rw [Finset.disjoint_left]
    intro d hdC hdB
    have h1 := (mem_harmanInterior_iff.mp (Finset.mem_filter.mp hdC).1).1.2
    have h2 := (mem_harmanBoundary_iff.mp hdB).1.1
    omega
  set Sig := I.sigma (fun d' => (Finset.Icc z₀ (d'.minFac - 1)).filter Nat.Prime)
  have hbij :
      (∑ p ∈ Sig, (ArithmeticFunction.moebius p.1 : ℝ) * siftedCongSum w N (p.1 * p.2) p.2) =
      ∑ d ∈ I_comp ∪ B, (-(ArithmeticFunction.moebius d : ℝ)) * siftedCongSum w N d (d.minFac) := by
    refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hd', hq⟩
      rcases mem_harmanInterior_iff.mp hd' with ⟨⟨hd'2, hd'V⟩, hd'_sqf, hd'_rough, hd'_ltA⟩
      rcases Finset.mem_filter.mp hq with ⟨hqI, hq_pr⟩
      rcases Finset.mem_Icc.mp hqI with ⟨hq_ge, hq_le⟩
      have hm_pr : p.1.minFac.Prime := Nat.minFac_prime (by omega)
      have hm_mem : p.1.minFac ∈ p.1.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hm_pr, Nat.minFac_dvd p.1, hd'_sqf.ne_zero⟩
      have hm_ltA : p.1.minFac < A := hd'_ltA p.1.minFac hm_mem
      have hq_lt_m : p.2 < p.1.minFac := by
        have := hm_pr.two_le; omega
      rcases mul_prime_lt_minFac_props hd'2 hq_pr hq_lt_m with ⟨_, hcop, _, hdiv_eq⟩
      have hdq_sqf : Squarefree (p.1 * p.2) := (Nat.squarefree_mul hcop).mpr ⟨hd'_sqf, hq_pr.squarefree⟩
      have hq_rough : isRough z₀ p.2 := by
        intro r hr_lt hr_pr hrd
        have hrq : r = p.2 := (hq_pr.eq_one_or_self_of_dvd r hrd).resolve_left hr_pr.ne_one
        omega
      have hdq_rough : isRough z₀ (p.1 * p.2) := isRough_mul_iff.mpr ⟨hd'_rough, hq_rough⟩
      have hdq_ltA : ∀ r ∈ (p.1 * p.2).primeFactors, r < A := by
        intro r hr
        rw [Nat.primeFactors_mul (by omega) hq_pr.ne_zero, Finset.mem_union] at hr
        rcases hr with hr1 | hr2
        · exact hd'_ltA r hr1
        · rw [hq_pr.primeFactors, Finset.mem_singleton] at hr2
          subst hr2; omega
      rw [Finset.mem_union]
      by_cases hltV : p.1 * p.2 < V
      · left
        rw [Finset.mem_filter, mem_harmanInterior_iff]
        have hnotp : ¬ Nat.Prime (p.1 * p.2) := by
          intro hpr
          have h1 := (Nat.Prime.dvd_iff_eq hpr (by omega : p.1 ≠ 1)).mp (dvd_mul_right p.1 p.2)
          have hq2 := hq_pr.two_le
          nlinarith
        exact ⟨⟨⟨by nlinarith [hq_pr.two_le], by omega⟩, hdq_sqf, hdq_rough, hdq_ltA⟩, hnotp⟩
      · right
        rw [mem_harmanBoundary_iff]
        have hd'V_le : p.1 ≤ V := by omega
        have hqA_le : p.2 ≤ A := by omega
        exact ⟨⟨by omega, Nat.mul_le_mul hd'V_le hqA_le⟩, hdq_sqf, hdq_rough, hdq_ltA,
          by rw [hdiv_eq]; omega⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_sigma.mp hp₁ with ⟨hd'₁, hq₁⟩
      rcases Finset.mem_sigma.mp hp₂ with ⟨hd'₂, hq₂⟩
      have hd'₁2 : 2 ≤ p₁.1 := (mem_harmanInterior_iff.mp hd'₁).1.1
      have hd'₂2 : 2 ≤ p₂.1 := (mem_harmanInterior_iff.mp hd'₂).1.1
      rcases Finset.mem_filter.mp hq₁ with ⟨hqI₁, hq_pr₁⟩
      rcases Finset.mem_filter.mp hq₂ with ⟨hqI₂, hq_pr₂⟩
      have hm₁ : p₁.2 < p₁.1.minFac := by
        have := (Nat.minFac_prime (by omega : p₁.1 ≠ 1)).two_le
        have := (Finset.mem_Icc.mp hqI₁).2; omega
      have hm₂ : p₂.2 < p₂.1.minFac := by
        have := (Nat.minFac_prime (by omega : p₂.1 ≠ 1)).two_le
        have := (Finset.mem_Icc.mp hqI₂).2; omega
      rcases mul_prime_lt_minFac_props hd'₁2 hq_pr₁ hm₁ with ⟨_, _, hmin₁, hdiv₁⟩
      rcases mul_prime_lt_minFac_props hd'₂2 hq_pr₂ hm₂ with ⟨_, _, hmin₂, hdiv₂⟩
      have h2_eq : p₁.2 = p₂.2 := by rw [← hmin₁, ← hmin₂, heq]
      have h1_eq : p₁.1 = p₂.1 := by rw [← hdiv₁, ← hdiv₂, heq]
      exact Sigma.ext h1_eq (heq_of_eq h2_eq)
    · intro d hd
      have hprops : 2 ≤ d ∧ ¬ d.Prime ∧ Squarefree d ∧ isRough z₀ d ∧
          (∀ r ∈ d.primeFactors, r < A) ∧ d / d.minFac < V := by
        rcases Finset.mem_union.mp hd with hdC | hdB
        · rcases Finset.mem_filter.mp hdC with ⟨hdI, hnotp⟩
          rcases mem_harmanInterior_iff.mp hdI with ⟨⟨hd2, hdV⟩, hsqf, hrough, hltA⟩
          have hdiv_lt : d / d.minFac < V :=
            lt_of_le_of_lt (Nat.div_le_self d d.minFac) (by omega : d < V)
          exact ⟨hd2, hnotp, hsqf, hrough, hltA, hdiv_lt⟩
        · rcases mem_harmanBoundary_iff.mp hdB with ⟨⟨hdV, _⟩, hsqf, hrough, hltA, hdiv_lt⟩
          have hd2 : 2 ≤ d := le_trans hV2 hdV
          have hnotp : ¬ d.Prime := by
            intro hpr
            have hmem : d ∈ d.primeFactors :=
              Nat.mem_primeFactors.mpr ⟨hpr, dvd_refl d, hpr.ne_zero⟩
            have := hltA d hmem
            omega
          exact ⟨hd2, hnotp, hsqf, hrough, hltA, hdiv_lt⟩
      rcases hprops with ⟨hd2, hnotp, hsqf, hrough, hltA, hdiv_lt⟩
      let q := d.minFac
      let d' := d / q
      have hq_pr : q.Prime := Nat.minFac_prime (by omega)
      have hq_dvd : q ∣ d := Nat.minFac_dvd d
      have hd_eq : d' * q = d := Nat.div_mul_cancel hq_dvd
      have hd'_ltV : d' < V := hdiv_lt
      have hd'2 : 2 ≤ d' := by
        by_contra hlt; push Not at hlt
        have hd'_le1 : d' ≤ 1 := by omega
        have hd'_cases : d' = 0 ∨ d' = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp hd'_le1
        rcases hd'_cases with h0 | h1
        · rw [h0, zero_mul] at hd_eq; omega
        · rw [h1, one_mul] at hd_eq; exact hnotp (hd_eq ▸ hq_pr)
      have hd'_sqf : Squarefree d' := Squarefree.of_mul_left (hd_eq.symm ▸ hsqf)
      have hd'_rough : isRough z₀ d' := (isRough_mul_iff.mp (hd_eq.symm ▸ hrough)).1
      have hd'_ltA : ∀ r ∈ d'.primeFactors, r < A := by
        intro r hr
        rcases Nat.mem_primeFactors.mp hr with ⟨hr_pr, hrd', _⟩
        exact hltA r (Nat.mem_primeFactors.mpr ⟨hr_pr, dvd_trans hrd' ⟨q, hd_eq.symm⟩, by omega⟩)
      have hq_ndvd_d' : ¬ q ∣ d' := by
        intro hqd'
        have hsq_dvd : q * q ∣ d := by
          rcases hqd' with ⟨k, hk⟩
          exact ⟨k, by rw [← hd_eq, hk]; ring⟩
        exact Nat.squarefree_iff_prime_squarefree.mp hsqf q hq_pr hsq_dvd
      have hq_lt_min : q < d'.minFac := by
        have hm'_pr : d'.minFac.Prime := Nat.minFac_prime (by omega)
        have hm'_dvd_d : d'.minFac ∣ d := dvd_trans (Nat.minFac_dvd d') ⟨q, hd_eq.symm⟩
        have hle : q ≤ d'.minFac := Nat.minFac_le_of_dvd hm'_pr.two_le hm'_dvd_d
        have hne : q ≠ d'.minFac := by
          intro heq
          exact hq_ndvd_d' (heq ▸ Nat.minFac_dvd d')
        omega
      have hq_ge : z₀ ≤ q := by
        by_contra hlt; push Not at hlt
        exact hrough q hlt hq_pr hq_dvd
      refine ⟨⟨d', q⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, hd_eq⟩
      · dsimp only
        rw [mem_harmanInterior_iff]
        exact ⟨⟨hd'2, Nat.le_sub_one_of_lt hd'_ltV⟩, hd'_sqf, hd'_rough, hd'_ltA⟩
      · dsimp only
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hq_ge, Nat.le_sub_one_of_lt hq_lt_min⟩, hq_pr⟩
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hd', hq⟩
      have hd'2 : 2 ≤ p.1 := (mem_harmanInterior_iff.mp hd').1.1
      rcases Finset.mem_filter.mp hq with ⟨hqI, hq_pr⟩
      have hq_lt : p.2 < p.1.minFac := by
        have := (Nat.minFac_prime (by omega : p.1 ≠ 1)).two_le
        have := (Finset.mem_Icc.mp hqI).2; omega
      rcases mul_prime_lt_minFac_props hd'2 hq_pr hq_lt with ⟨_, hcop, hmin_eq, _⟩
      have hmu : ArithmeticFunction.moebius (p.1 * p.2) =
          ArithmeticFunction.moebius p.1 * ArithmeticFunction.moebius p.2 :=
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
      rw [hmin_eq, hmu, ArithmeticFunction.moebius_apply_prime hq_pr]
      push_cast; ring
  -- Step 5: Assemble and cancel ∑_{d ∈ I_comp} (-μ(d)) * SCS(d, d.minFac)
  have hsplit_I := (Finset.sum_filter_add_sum_filter_not I Nat.Prime
    (fun d => (-(ArithmeticFunction.moebius d : ℝ)) * siftedCongSum w N d d.minFac)).symm
  have hsum_I_eq :
      (∑ d ∈ I, (-(ArithmeticFunction.moebius d : ℝ)) * siftedCongSum w N d d.minFac) =
      (∑ d ∈ I, (-(ArithmeticFunction.moebius d : ℝ)) * siftedCongSum w N d z₀) +
      (∑ p ∈ Sig, (ArithmeticFunction.moebius p.1 : ℝ) * siftedCongSum w N (p.1 * p.2) p.2) := by
    rw [Finset.sum_congr rfl hstep_I, Finset.sum_add_distrib, Finset.sum_sigma']
  rw [hbij, Finset.sum_union hdisj_CB] at hsum_I_eq
  rw [hsplit_I, hsum_pr] at hsum_I_eq
  linarith

/-! ### Section 2: Euler-Exponential Bound on `∑_{d ∈ harmanInterior} fiLocalDensity d` -/

/-- Any finite sum of `fiLocalDensity d` over odd squarefree integers `d ≥ 1` whose prime
factors lie in a finite set `P` of odd primes is bounded by `∏ p ∈ P, (1 + fiLocalDensity p)`. -/
lemma sum_sqf_fiLocalDensity_le_prod (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ Odd p) :
    ∀ (T : Finset ℕ),
      (∀ d ∈ T, 1 ≤ d ∧ Squarefree d ∧ d.primeFactors ⊆ P) →
      ∑ d ∈ T, fiLocalDensity d ≤ ∏ p ∈ P, (1 + fiLocalDensity p) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    intro T hT
    have hsub1 : T ⊆ {1} := by
      intro d hd
      rcases hT d hd with ⟨hd1, hd_sqf, hd_sub⟩
      rw [Finset.mem_singleton]
      by_contra hne1
      have hm_pr : d.minFac.Prime := Nat.minFac_prime hne1
      have hm_mem : d.minFac ∈ d.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hm_pr, Nat.minFac_dvd d, by omega⟩
      exact Finset.notMem_empty _ (hd_sub hm_mem)
    calc ∑ d ∈ T, fiLocalDensity d
        ≤ ∑ d ∈ ({1} : Finset ℕ), fiLocalDensity d :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun d _ _ => fiLocalDensity_nonneg d)
      _ = 1 := by rw [Finset.sum_singleton, fiLocalDensity_one]
      _ = ∏ p ∈ (∅ : Finset ℕ), (1 + fiLocalDensity p) := Finset.prod_empty.symm
  | @insert p P hp_notMem ih =>
    intro T hT
    have hp_props : p.Prime ∧ Odd p := hP p (Finset.mem_insert_self p P)
    have hP_sub : ∀ q ∈ P, q.Prime ∧ Odd q :=
      fun q hq => hP q (Finset.mem_insert_of_mem hq)
    set T0 := T.filter (fun d => ¬ p ∣ d)
    set T1 := T.filter (fun d => p ∣ d)
    have hsplit := (Finset.sum_filter_add_sum_filter_not T (fun d => p ∣ d) fiLocalDensity).symm
    have hT0_cond : ∀ d ∈ T0, 1 ≤ d ∧ Squarefree d ∧ d.primeFactors ⊆ P := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdT, hndvd⟩
      rcases hT d hdT with ⟨hd1, hd_sqf, hd_sub⟩
      refine ⟨hd1, hd_sqf, fun q hq => ?_⟩
      rcases Finset.mem_insert.mp (hd_sub hq) with rfl | hqP
      · exact False.elim (hndvd (Nat.mem_primeFactors.mp hq).2.1)
      · exact hqP
    have h0_le : ∑ d ∈ T0, fiLocalDensity d ≤ ∏ q ∈ P, (1 + fiLocalDensity q) :=
      ih hP_sub T0 hT0_cond
    -- Map T1 injectively to T1' := T1.image (fun d => d / p)
    set T1' := T1.image (fun d => d / p)
    have hT1'_cond : ∀ d' ∈ T1', 1 ≤ d' ∧ Squarefree d' ∧ d'.primeFactors ⊆ P := by
      intro d' hd'
      rcases Finset.mem_image.mp hd' with ⟨d, hd1_mem, rfl⟩
      rcases Finset.mem_filter.mp hd1_mem with ⟨hdT, hpd⟩
      rcases hT d hdT with ⟨hd1, hd_sqf, hd_sub⟩
      have hd_eq : p * (d / p) = d := Nat.mul_div_cancel' hpd
      have hd'1 : 1 ≤ d / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp_props.1.pos
      have hd'_sqf : Squarefree (d / p) := Squarefree.of_mul_right (hd_eq.symm ▸ hd_sqf)
      have hndvd' : ¬ p ∣ (d / p) := by
        intro hpd'
        rcases hpd' with ⟨k, hk⟩
        have hpp : p * p ∣ d := ⟨k, by rw [← hd_eq, hk]; ring⟩
        exact Nat.squarefree_iff_prime_squarefree.mp hd_sqf p hp_props.1 hpp
      refine ⟨hd'1, hd'_sqf, fun q hq => ?_⟩
      have hq_mem_d : q ∈ d.primeFactors := by
        rcases Nat.mem_primeFactors.mp hq with ⟨hq_pr, hqd', _⟩
        exact Nat.mem_primeFactors.mpr ⟨hq_pr, dvd_trans hqd' ⟨p, by rw [mul_comm]; exact hd_eq.symm⟩, by omega⟩
      rcases Finset.mem_insert.mp (hd_sub hq_mem_d) with rfl | hqP
      · exact False.elim (hndvd' (Nat.mem_primeFactors.mp hq).2.1)
      · exact hqP
    have hsum_T1 :
        ∑ d ∈ T1, fiLocalDensity d = fiLocalDensity p * ∑ d' ∈ T1', fiLocalDensity d' := by
      rw [Finset.mul_sum]
      have hinj : ∀ a ∈ T1, ∀ b ∈ T1, a / p = b / p → a = b := by
        intro a ha b hb hab
        have hpa : p ∣ a := (Finset.mem_filter.mp ha).2
        have hpb : p ∣ b := (Finset.mem_filter.mp hb).2
        rw [← Nat.mul_div_cancel' hpa, ← Nat.mul_div_cancel' hpb, hab]
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdT, hpd⟩
      rcases hT d hdT with ⟨_, hd_sqf, hd_sub⟩
      have hd_eq : p * (d / p) = d := Nat.mul_div_cancel' hpd
      have hndvd' : ¬ p ∣ (d / p) := by
        intro hpd'
        rcases hpd' with ⟨k, hk⟩
        exact Nat.squarefree_iff_prime_squarefree.mp hd_sqf p hp_props.1 ⟨k, by rw [← hd_eq, hk]; ring⟩
      have hcop : Nat.Coprime p (d / p) := hp_props.1.coprime_iff_not_dvd.mpr hndvd'
      have hd'_odd : Odd (d / p) := by
        by_contra hnot_odd
        have h2dvd : 2 ∣ (d / p) := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot_odd)
        have h2d : 2 ∣ d := dvd_trans h2dvd ⟨p, by rw [mul_comm]; exact hd_eq.symm⟩
        have h2mem : 2 ∈ d.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, hd_sqf.ne_zero⟩
        have h2odd : Odd 2 := (hP 2 (hd_sub h2mem)).2
        rcases h2odd with ⟨m, hm⟩; omega
      conv_lhs => rw [← hd_eq]
      exact fiLocalDensity_mul_of_coprime hcop hp_props.2 hd'_odd
    have h1_le : ∑ d ∈ T1, fiLocalDensity d ≤
        fiLocalDensity p * ∏ q ∈ P, (1 + fiLocalDensity q) := by
      rw [hsum_T1]
      exact mul_le_mul_of_nonneg_left (ih hP_sub T1' hT1'_cond) (fiLocalDensity_nonneg p)
    rw [Finset.prod_insert hp_notMem, hsplit]
    have hcomm : (∑ d ∈ T1, fiLocalDensity d) + (∑ d ∈ T0, fiLocalDensity d) ≤
        (1 + fiLocalDensity p) * ∏ q ∈ P, (1 + fiLocalDensity q) := by
      linarith [h0_le, h1_le]
    exact hcomm

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have hft : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      hft (le_trans hfa hga)

/-- Corollary: `∑_{d ∈ harmanInterior z₀ A V} fiLocalDensity d ≤ exp (∑_{p ∈ oddPrimesLt A} fiLocalDensity p)`
whenever `3 ≤ z₀`. -/
lemma sum_harmanInterior_fiLocalDensity_le_exp {z₀ A V : ℕ} (hz3 : 3 ≤ z₀) :
    ∑ d ∈ harmanInterior z₀ A V, fiLocalDensity d ≤
      Real.exp (∑ p ∈ oddPrimesLt A, fiLocalDensity p) := by
  have hP_odd : ∀ p ∈ oddPrimesLt A, p.Prime ∧ Odd p := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpI, hpr⟩
    have hp3 : 3 ≤ p := (Finset.mem_Icc.mp hpI).1
    exact ⟨hpr, hpr.odd_of_ne_two (by omega)⟩
  have hT_cond : ∀ d ∈ harmanInterior z₀ A V,
      1 ≤ d ∧ Squarefree d ∧ d.primeFactors ⊆ oddPrimesLt A := by
    intro d hd
    rcases mem_harmanInterior_iff.mp hd with ⟨⟨hd2, _⟩, hsqf, hrough, hltA⟩
    refine ⟨by omega, hsqf, fun p hp => ?_⟩
    rcases Nat.mem_primeFactors.mp hp with ⟨hp_pr, hpd, _⟩
    have hp_ltA : p < A := hltA p hp
    have hp_ge3 : 3 ≤ p := by
      by_contra hlt3; push Not at hlt3
      have hp2 : p = 2 := by have := hp_pr.two_le; omega
      subst hp2
      exact hrough 2 (by omega) Nat.prime_two hpd
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_ge3, by omega⟩, hp_pr⟩
  calc ∑ d ∈ harmanInterior z₀ A V, fiLocalDensity d
      ≤ ∏ p ∈ oddPrimesLt A, (1 + fiLocalDensity p) :=
        sum_sqf_fiLocalDensity_le_prod (oddPrimesLt A) hP_odd (harmanInterior z₀ A V) hT_cond
    _ ≤ ∏ p ∈ oddPrimesLt A, Real.exp (fiLocalDensity p) :=
        finset_prod_le_prod_real (oddPrimesLt A) (fun p => 1 + fiLocalDensity p)
          (fun p => Real.exp (fiLocalDensity p))
          (fun p _ => by have := fiLocalDensity_nonneg p; linarith)
          (fun p _ => by have := Real.add_one_le_exp (fiLocalDensity p); linarith)
    _ = Real.exp (∑ p ∈ oddPrimesLt A, fiLocalDensity p) := (Real.exp_sum _ _).symm

/-! ### Section 3: Enhanced Congruence Fundamental Lemma Discharging All of `harmanInterior` -/

private lemma rho_le_divisors_card_odd_sqf {d : ℕ} (hd_sqf : Squarefree d) :
    rho d ≤ d.divisors.card := by
  rw [rho_squarefree_eq_prod hd_sqf]
  have hcard : d.divisors.card = ∏ p ∈ d.primeFactors, 2 := by
    rw [Nat.card_divisors hd_sqf.ne_zero]
    apply Finset.prod_congr rfl
    intro p hp
    have hp_pr : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hpd : p ∣ d := (Nat.mem_primeFactors.mp hp).2.1
    have hpos : 0 < d.factorization p := (hp_pr.dvd_iff_one_le_factorization hd_sqf.ne_zero).mp hpd
    have hle1 : d.factorization p ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hsq : p ^ 2 ∣ d := (hp_pr.pow_dvd_iff_le_factorization hd_sqf.ne_zero).mpr (by omega)
      exact (Nat.squarefree_iff_prime_squarefree.mp hd_sqf) p hp_pr (by simpa [sq] using hsq)
    omega
  rw [hcard]
  exact Finset.prod_le_prod (fun p hp => rho_prime_le_two (Nat.mem_primeFactors.mp hp).1)

private lemma abs_brunWeight_le_one' (z r d : ℕ) : |brunWeight z r d| ≤ 1 := by
  unfold brunWeight
  split_ifs
  · exact abs_moebius_le_one d
  · simp

private lemma le_pow_of_isOddSmoothSqf' {z r d : ℕ} (hz : 1 ≤ z)
    (hs : IsOddSmoothSqf z d) (hcard : d.primeFactors.card ≤ r) : d ≤ z ^ r := by
  calc d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hs.2.1).symm
    _ ≤ ∏ _p ∈ d.primeFactors, z :=
      Finset.prod_le_prod (fun p hp => le_of_lt (hs.2.2 p hp))
    _ = z ^ d.primeFactors.card := Finset.prod_const z
    _ ≤ z ^ r := Nat.pow_le_pow_right hz hcard

set_option maxHeartbeats 800000 in
/-- Master Harman-Tree Fundamental Lemma:
There exists `X_ht ≥ 16` such that for every `x ≥ X_ht`, there exists `z₀ : ℕ` with
`16 ≤ z₀`, `(Real.log x)^20 ≤ z₀ ≤ x^(1/100)` such that:
1. `|siftedSum fiOddRep ⌊x⌋₊ z₀ - siftedSum fiCompWeight ⌊x⌋₊ z₀| ≤ 2 * x^(3/4) / (log x)^4`, and
2. For EVERY `A, V : ℕ` with `z₀ ≤ A`, `A ≤ V`, and `(V : ℝ) ≤ x^(3/10)`,
   `|∑_{d ∈ harmanInterior z₀ A V} (-μ(d)) * siftedCongSum (fiOddRep - fiCompWeight) ⌊x⌋₊ d z₀|
     ≤ 2 * x^(3/4) / (log x)^4`. -/
theorem harman_interior_fundamental_lemma :
    ∃ X_ht : ℝ, 16 ≤ X_ht ∧
      ∀ x : ℝ, X_ht ≤ x →
        ∃ z₀ : ℕ, 16 ≤ z₀ ∧ (Real.log x) ^ 20 ≤ (z₀ : ℝ) ∧ (z₀ : ℝ) ≤ x ^ ((1 : ℝ) / 100) ∧
          |siftedSum (fun n => (fiOddRep n : ℝ)) ⌊x⌋₊ z₀ -
           siftedSum fiCompWeight ⌊x⌋₊ z₀| ≤
            2 * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 4) ∧
          ∀ A V : ℕ, z₀ ≤ A → A ≤ V → (V : ℝ) ≤ x ^ ((3 : ℝ) / 10) →
            |∑ d ∈ harmanInterior z₀ A V,
              (-(ArithmeticFunction.moebius d : ℝ)) *
                siftedCongSum (fun n => (fiOddRep n : ℝ) - fiCompWeight n) ⌊x⌋₊ d z₀| ≤
              2 * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 4) := by
  obtain ⟨C_M, hCM1, hMertens⟩ := sum_fiLocalDensity_oddPrimesLt_le
  obtain ⟨C_d, hCd_pos, hdiv_bound⟩ := divisor_card_le_rpow (ε := (1 : ℝ) / 60) (by norm_num)
  set C_err : ℝ := 50000 * C_d ^ 2 + 1000 * C_d + 100
  have hCerr_pos : 0 < C_err := by positivity
  have hlog_le_rpow : ∀ (a t : ℝ), 0 < a → 0 < t → Real.log t ≤ (1 / a) * t ^ a := by
    intro a t ha ht
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht a)
    rw [Real.log_rpow ht] at h1
    have h2 : a * Real.log t ≤ t ^ a := by linarith
    calc Real.log t = (1 / a) * (a * Real.log t) := by field_simp [ha.ne']
      _ ≤ (1 / a) * t ^ a := mul_le_mul_of_nonneg_left h2 (by positivity)
  set A0 : ℝ := 200 * C_M + 200
  have hA0_pos : 0 < A0 := by positivity
  set L0 : ℝ := max 100 (max (20000000 * A0 ^ 2) (1000 * Real.log (100000000 * C_err + 100)))
  set X_ht : ℝ := Real.exp L0
  have hL0_ge100 : 100 ≤ L0 := le_max_left _ _
  have hX0_ge16 : 16 ≤ X_ht := by
    have h1 : (100 : ℝ) + 1 ≤ Real.exp 100 := by
      have := Real.add_one_le_exp (100 : ℝ); linarith
    have h2 : Real.exp 100 ≤ Real.exp L0 := Real.exp_le_exp.mpr hL0_ge100
    linarith
  refine ⟨X_ht, hX0_ge16, fun x hx => ?_⟩
  have hx16 : 16 ≤ x := hX0_ge16.trans hx
  have hx4 : 4 ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hlogx_geL0 : L0 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos L0) hx
    rwa [Real.log_exp] at this
  have hlogx_ge100 : 100 ≤ Real.log x := hL0_ge100.trans hlogx_geL0
  have hlogx_pos : 0 < Real.log x := by linarith
  have hllx_pos : 0 < Real.log (Real.log x) := Real.log_pos (by linarith)
  set k : ℕ := ⌈5 * C_M * (Real.log (Real.log x) + 1) + 5 * Real.log (Real.log x)⌉₊ + 10
  set r : ℕ := 2 * k + 1
  set D : ℕ := ⌊x ^ ((1 : ℝ) / 10)⌋₊
  set z₀ : ℕ := ⌊x ^ ((1 : ℝ) / (10 * (r : ℝ)))⌋₊
  have hr_ge21 : 21 ≤ r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr_ge_ceil : 10 * C_M * (Real.log (Real.log x) + 1) + 10 * Real.log (Real.log x) ≤ (r : ℝ) := by
    have h1 := Nat.le_ceil (5 * C_M * (Real.log (Real.log x) + 1) + 5 * Real.log (Real.log x))
    have hr_cast : (r : ℝ) =
        2 * ((⌈5 * C_M * (Real.log (Real.log x) + 1) + 5 * Real.log (Real.log x)⌉₊ : ℕ) : ℝ) + 21 := by
      dsimp only [r, k]; push_cast; ring
    linarith
  have hr_le : (r : ℝ) ≤ A0 * Real.log (Real.log x) := by
    have h1 : ((⌈5 * C_M * (Real.log (Real.log x) + 1) + 5 * Real.log (Real.log x)⌉₊ : ℕ) : ℝ) ≤
        (5 * C_M * (Real.log (Real.log x) + 1) + 5 * Real.log (Real.log x)) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hr_cast : (r : ℝ) =
        2 * ((⌈5 * C_M * (Real.log (Real.log x) + 1) + 5 * Real.log (Real.log x)⌉₊ : ℕ) : ℝ) + 21 := by
      dsimp only [r, k]; push_cast; ring
    have hllx_ge2 : 2 ≤ Real.log (Real.log x) := by
      have h1' : Real.exp 2 ≤ 100 := by
        have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 1]
      have h2 := Real.log_le_log (Real.exp_pos 2) (h1'.trans hlogx_ge100)
      rwa [Real.log_exp] at h2
    dsimp only [A0]
    nlinarith
  have hexp_ge : 25 * Real.log (Real.log x) ≤ Real.log x / (10 * (r : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hll_le : Real.log (Real.log x) ≤ 4 * (Real.log x) ^ ((1 : ℝ) / 4) := by
      have := hlog_le_rpow ((1 : ℝ) / 4) (Real.log x) (by norm_num) hlogx_pos; linarith
    have hll_sq : (Real.log (Real.log x)) ^ 2 ≤ 16 * (Real.log x) ^ ((1 : ℝ) / 2) := by
      have h1 := pow_le_pow_left₀ hllx_pos.le hll_le 2
      have h2 : (4 * (Real.log x) ^ ((1 : ℝ) / 4)) ^ 2 = 16 * (Real.log x) ^ ((1 : ℝ) / 2) := by
        rw [mul_pow, ← Real.rpow_natCast ((Real.log x) ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hlogx_pos.le]
        norm_num
      linarith
    have hA0_le : 4000 * A0 ≤ (Real.log x) ^ ((1 : ℝ) / 2) := by
      have h1 : 20000000 * A0 ^ 2 ≤ Real.log x :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hlogx_geL0
      have h2 : (4000 * A0) ^ 2 ≤ Real.log x := by nlinarith
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt (by positivity) hlogx_pos.le).mpr h2
    have hprod_sqrt : (Real.log x) ^ ((1 : ℝ) / 2) * (Real.log x) ^ ((1 : ℝ) / 2) = Real.log x := by
      rw [← Real.rpow_add hlogx_pos]; norm_num
    calc 25 * Real.log (Real.log x) * (10 * (r : ℝ))
        = 250 * (r : ℝ) * Real.log (Real.log x) := by ring
      _ ≤ 250 * (A0 * Real.log (Real.log x)) * Real.log (Real.log x) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_le (by norm_num)) hllx_pos.le
      _ = 250 * A0 * (Real.log (Real.log x)) ^ 2 := by ring
      _ ≤ 250 * A0 * (16 * (Real.log x) ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hll_sq (by positivity)
      _ = (4000 * A0) * (Real.log x) ^ ((1 : ℝ) / 2) := by ring
      _ ≤ (Real.log x) ^ ((1 : ℝ) / 2) * (Real.log x) ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hA0_le (Real.rpow_nonneg hlogx_pos.le _)
      _ = Real.log x := hprod_sqrt
  have hz0_real_ge : (Real.log x) ^ 20 + 1 ≤ x ^ ((1 : ℝ) / (10 * (r : ℝ))) := by
    have h1 : Real.exp (25 * Real.log (Real.log x)) ≤ x ^ ((1 : ℝ) / (10 * (r : ℝ))) := by
      rw [Real.rpow_def_of_pos hx_pos]
      exact Real.exp_le_exp.mpr (by rwa [mul_one_div])
    have h2 : Real.exp (25 * Real.log (Real.log x)) = (Real.log x) ^ (25 : ℕ) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hlogx_pos]; push_cast; ring_nf
    rw [h2] at h1
    have h3 : (Real.log x) ^ 20 + 1 ≤ (Real.log x) ^ 25 := by
      have hpow5 : (2 : ℝ) ≤ (Real.log x) ^ 5 := by
        calc (2 : ℝ) ≤ 100 ^ 5 := by norm_num
          _ ≤ (Real.log x) ^ 5 := pow_le_pow_left₀ (by norm_num) hlogx_ge100 5
      have hpow20 : (1 : ℝ) ≤ (Real.log x) ^ 20 := one_le_pow₀ (by linarith)
      have hsplit : (Real.log x) ^ 25 = (Real.log x) ^ 20 * (Real.log x) ^ 5 := by ring
      nlinarith
    linarith
  have hz0_ge_log20 : (Real.log x) ^ 20 ≤ (z₀ : ℝ) := by
    have hlt : x ^ ((1 : ℝ) / (10 * (r : ℝ))) < (z₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hz0_ge16 : 16 ≤ z₀ := by
    have h1 : (16 : ℝ) ≤ (Real.log x) ^ 20 := by
      calc (16 : ℝ) ≤ 100 ^ 20 := by norm_num
        _ ≤ (Real.log x) ^ 20 := pow_le_pow_left₀ (by norm_num) hlogx_ge100 20
    exact_mod_cast (h1.trans hz0_ge_log20)
  have hz0_le_x100 : (z₀ : ℝ) ≤ x ^ ((1 : ℝ) / 100) := by
    have h1 : (z₀ : ℝ) ≤ x ^ ((1 : ℝ) / (10 * (r : ℝ))) :=
      Nat.floor_le (Real.rpow_nonneg hx_pos.le _)
    have hexp_le : (1 : ℝ) / (10 * (r : ℝ)) ≤ (1 : ℝ) / 100 := by
      apply div_le_div_of_nonneg_left zero_le_one (by norm_num)
      have : (21 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge21
      linarith
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hx1 hexp_le)
  have hz0_le_x : (z₀ : ℝ) ≤ x :=
    hz0_le_x100.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 : ℝ) / 100 ≤ 1)).trans
      (by rw [Real.rpow_one]))
  have hz0_pow_leD : ∀ d : ℕ, IsOddSmoothSqf z₀ d → d.primeFactors.card ≤ r → d ≤ D := by
    intro d hd hcard
    have hd_le_pow : d ≤ z₀ ^ r := le_pow_of_isOddSmoothSqf' (by omega : 1 ≤ z₀) hd hcard
    have hpow_le : ((z₀ ^ r : ℕ) : ℝ) ≤ x ^ ((1 : ℝ) / 10) := by
      rw [Nat.cast_pow]
      have h1 : (z₀ : ℝ) ≤ x ^ ((1 : ℝ) / (10 * (r : ℝ))) :=
        Nat.floor_le (Real.rpow_nonneg hx_pos.le _)
      calc (z₀ : ℝ) ^ r
          ≤ (x ^ ((1 : ℝ) / (10 * (r : ℝ)))) ^ r := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 r
        _ = x ^ ((1 : ℝ) / (10 * (r : ℝ)) * (r : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
        _ = x ^ ((1 : ℝ) / 10) := by congr 1; field_simp [hr_pos.ne']
    exact hd_le_pow.trans (Nat.le_floor hpow_le)
  have hU : IsUpperSieveWeight z₀ D (brunWeight z₀ (2 * k)) :=
    brunWeight_isUpper_even z₀ k D (fun d hd hc => hz0_pow_leD d hd (by omega))
  have hL : IsLowerSieveWeight z₀ D (brunWeight z₀ (2 * k + 1)) :=
    brunWeight_isLower_odd z₀ k D hz0_pow_leD
  have hSM_bound : 8 * (∑ p ∈ oddPrimesLt z₀, fiLocalDensity p) ≤ (r : ℝ) := by
    have hm := hMertens z₀ hz0_ge16
    have hll_le : Real.log (Real.log (z₀ : ℝ)) ≤ Real.log (Real.log x) := by
      have hz0_gt1 : (1 : ℝ) < (z₀ : ℝ) := by exact_mod_cast (by omega : 1 < z₀)
      exact Real.log_le_log (Real.log_pos hz0_gt1) (Real.log_le_log (by positivity) hz0_le_x)
    have h1 : ∑ p ∈ oddPrimesLt z₀, fiLocalDensity p ≤ C_M * (Real.log (Real.log x) + 1) :=
      hm.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    have hnn : 0 ≤ 10 * Real.log (Real.log x) := by positivity
    nlinarith [hr_ge_ceil, hCM1]
  -- Enhanced Brun gap bound: ≤ exp(-C_M * (log (log x) + 1)) / (log x)^6
  have hgap_strong :
      letI := Classical.propDecidable
      |∑ d ∈ (Finset.Icc 1 D).filter (fun d => IsOddSmoothSqf z₀ d),
        (brunWeight z₀ (2 * k) d - brunWeight z₀ (2 * k + 1) d) * fiLocalDensity d| ≤
        Real.exp (-(C_M * (Real.log (Real.log x) + 1))) / (Real.log x) ^ 6 := by
    have h1 := brun_gap_le_exp_neg z₀ k D hz0_pow_leD hSM_bound
    have hr_split : C_M * (Real.log (Real.log x) + 1) + 6 * Real.log (Real.log x) ≤ (r : ℝ) := by
      have hnn : 0 ≤ C_M * (Real.log (Real.log x) + 1) := by positivity
      linarith [hr_ge_ceil]
    have h2 : Real.exp (-(r : ℝ)) ≤
        Real.exp (-(C_M * (Real.log (Real.log x) + 1)) + -(6 * Real.log (Real.log x))) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_add] at h2
    have heq6 : Real.exp (-(6 * Real.log (Real.log x))) = 1 / (Real.log x) ^ 6 := by
      rw [Real.exp_neg, one_div]
      congr 1
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hlogx_pos]
      push_cast; ring_nf
    rw [heq6, mul_one_div] at h2
    exact h1.trans h2
  -- Pointwise congruence bound for any odd squarefree z₀-rough q ≤ x^(3/10)
  have hcong_pt : ∀ q : ℕ, Odd q → Squarefree q → (q : ℝ) ≤ x ^ ((3 : ℝ) / 10) → isRough z₀ q →
      |siftedCongSum (fun n => (fiOddRep n : ℝ)) ⌊x⌋₊ q z₀ -
       siftedCongSum fiCompWeight ⌊x⌋₊ q z₀| ≤
        fiLocalDensity q * fiMainScale x *
          (Real.exp (-(C_M * (Real.log (Real.log x) + 1))) / (Real.log x) ^ 6) +
        C_err * (x ^ ((11 : ℝ) / 20) / (q : ℝ) + x ^ ((2 : ℝ) / 5)) := by
    classical
    intro q hq_odd hq_sqf hq_le hq_rough
    have hcmp := fi_siftedCongSum_comparison_bound hx4 hq_odd hq_sqf hq_rough hU hL
    set S := (Finset.Icc 1 D).filter (fun d => IsOddSmoothSqf z₀ d)
    have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq_sqf.ne_zero
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hD_le : (D : ℝ) ≤ x ^ ((1 : ℝ) / 10) := Nat.floor_le (Real.rpow_nonneg hx_pos.le _)
    have hlogx1_le : Real.log x + 1 ≤ 121 * x ^ ((1 : ℝ) / 120) := by
      have h1 := hlog_le_rpow ((1 : ℝ) / 120) x (by norm_num) hx_pos
      have h2 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 120) := Real.one_le_rpow hx1 (by norm_num)
      linarith
    have hmain_gap :
        fiLocalDensity q * fiMainScale x *
          |∑ d ∈ S, (brunWeight z₀ (2 * k) d - brunWeight z₀ (2 * k + 1) d) * fiLocalDensity d| ≤
        fiLocalDensity q * fiMainScale x *
          (Real.exp (-(C_M * (Real.log (Real.log x) + 1))) / (Real.log x) ^ 6) :=
      mul_le_mul_of_nonneg_left hgap_strong (mul_nonneg (fiLocalDensity_nonneg q) (fiMainScale_pos hx1).le)
    have hrem_sum :
        ∑ d ∈ S, max |brunWeight z₀ (2 * k) d| |brunWeight z₀ (2 * k + 1) d| *
          fiCompCombinedTypeIError x (q * d) ≤
        C_err * (x ^ ((11 : ℝ) / 20) / (q : ℝ) + x ^ ((2 : ℝ) / 5)) := by
      have hpt : ∀ d ∈ S,
          max |brunWeight z₀ (2 * k) d| |brunWeight z₀ (2 * k + 1) d| *
            fiCompCombinedTypeIError x (q * d) ≤
          (242 * C_d + 4366 * C_d ^ 2 + 4) * x ^ ((3 : ℝ) / 10) +
          (363 * C_d ^ 2) * x ^ ((65 : ℝ) / 120) / (q : ℝ) * (1 / (d : ℝ)) := by
        intro d hd
        dsimp only [S] at hd
        simp only [Finset.mem_filter, Finset.mem_Icc] at hd
        rcases hd with ⟨⟨hd1, hdD⟩, hd_odd, hd_sqf, hd_smooth⟩
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        have hcop : Nat.Coprime q d := by
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hne
          set p := (Nat.gcd q d).minFac
          have hp_pr : p.Prime := Nat.minFac_prime hne
          have hp_dvd : p ∣ Nat.gcd q d := Nat.minFac_dvd _
          have hpq : p ∣ q := dvd_trans hp_dvd (Nat.gcd_dvd_left q d)
          have hpd : p ∣ d := dvd_trans hp_dvd (Nat.gcd_dvd_right q d)
          have hp_lt : p < z₀ := hd_smooth p (Nat.mem_primeFactors.mpr ⟨hp_pr, hpd, hd_sqf.ne_zero⟩)
          exact hq_rough p hp_lt hp_pr hpq
        have hqd_sqf : Squarefree (q * d) := (Nat.squarefree_mul hcop).mpr ⟨hq_sqf, hd_sqf⟩
        have hqd1 : 1 ≤ q * d := Nat.mul_pos hq1 hd1
        have hqd_le_x : ((q * d : ℕ) : ℝ) ≤ x := by
          push_cast
          have hd_le_x10 : (d : ℝ) ≤ x ^ ((1 : ℝ) / 10) := (by exact_mod_cast hdD : (d : ℝ) ≤ (D : ℝ)).trans hD_le
          calc (q : ℝ) * (d : ℝ) ≤ x ^ ((3 : ℝ) / 10) * x ^ ((1 : ℝ) / 10) :=
                mul_le_mul hq_le hd_le_x10 hd_pos.le (Real.rpow_nonneg hx_pos.le _)
            _ = x ^ ((2 : ℝ) / 5) := by rw [← Real.rpow_add hx_pos]; norm_num
            _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
            _ = x := Real.rpow_one x
        have htau : ((q * d).divisors.card : ℝ) ≤ C_d * x ^ ((1 : ℝ) / 60) := by
          have h1 := hdiv_bound (q * d) hqd1
          have h2 : ((q * d : ℕ) : ℝ) ^ ((1 : ℝ) / 60) ≤ x ^ ((1 : ℝ) / 60) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hqd_le_x (by norm_num)
          exact h1.trans (mul_le_mul_of_nonneg_left h2 hCd_pos.le)
        have hrho : (rho (q * d) : ℝ) ≤ C_d * x ^ ((1 : ℝ) / 60) :=
          (by exact_mod_cast rho_le_divisors_card_odd_sqf hqd_sqf :
            (rho (q * d) : ℝ) ≤ ((q * d).divisors.card : ℝ)).trans htau
        have hrho_tau : (rho (q * d) : ℝ) * ((q * d).divisors.card : ℝ) ≤ C_d ^ 2 * x ^ ((1 : ℝ) / 30) := by
          calc (rho (q * d) : ℝ) * ((q * d).divisors.card : ℝ)
              ≤ (C_d * x ^ ((1 : ℝ) / 60)) * (C_d * x ^ ((1 : ℝ) / 60)) :=
                mul_le_mul hrho htau (Nat.cast_nonneg _) (by positivity)
            _ = C_d ^ 2 * (x ^ ((1 : ℝ) / 60) * x ^ ((1 : ℝ) / 60)) := by ring
            _ = C_d ^ 2 * x ^ ((1 : ℝ) / 30) := by rw [← Real.rpow_add hx_pos]; norm_num
        have hmax_le1 : max |brunWeight z₀ (2 * k) d| |brunWeight z₀ (2 * k + 1) d| ≤ 1 :=
          max_le (abs_brunWeight_le_one' z₀ (2 * k) d) (abs_brunWeight_le_one' z₀ (2 * k + 1) d)
        have hE_nn : 0 ≤ fiCompCombinedTypeIError x (q * d) := by
          unfold fiCompCombinedTypeIError
          have hlog_nn : 0 ≤ Real.log x + 1 := by linarith
          positivity
        refine (mul_le_of_le_one_left hE_nn hmax_le1).trans ?_
        unfold fiCompCombinedTypeIError
        have hqd_ge1 : (1 : ℝ) ≤ ((q * d : ℕ) : ℝ) := by exact_mod_cast hqd1
        have hssx : Real.sqrt (Real.sqrt x) = x ^ ((1 : ℝ) / 4) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]; norm_num
        rw [hssx]
        have ht1 : 2 * (rho (q * d) : ℝ) * x ^ ((1 : ℝ) / 4) * (Real.log x + 1) ≤
            242 * C_d * x ^ ((3 : ℝ) / 10) := by
          calc 2 * (rho (q * d) : ℝ) * x ^ ((1 : ℝ) / 4) * (Real.log x + 1)
              ≤ 2 * (C_d * x ^ ((1 : ℝ) / 60)) * x ^ ((1 : ℝ) / 4) * (121 * x ^ ((1 : ℝ) / 120)) := by
                have hm1 : 2 * (rho (q * d) : ℝ) * x ^ ((1 : ℝ) / 4) ≤
                    2 * (C_d * x ^ ((1 : ℝ) / 60)) * x ^ ((1 : ℝ) / 4) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hrho (by norm_num : (0 : ℝ) ≤ 2))
                    (Real.rpow_nonneg hx_pos.le ((1 : ℝ) / 4))
                exact mul_le_mul hm1 hlogx1_le (by linarith) (by positivity)
            _ = 242 * C_d * (x ^ ((1 : ℝ) / 60) * x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 120)) := by ring
            _ = 242 * C_d * x ^ ((11 : ℝ) / 40) := by
                rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
            _ ≤ 242 * C_d * x ^ ((3 : ℝ) / 10) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (11 : ℝ) / 40 ≤ 3 / 10))
                  (by positivity)
        have ht2 : 3 * ((rho (q * d) : ℝ) * ((q * d).divisors.card : ℝ) / ((q * d : ℕ) : ℝ)) *
              Real.sqrt x * (Real.log x + 1) ≤
            (363 * C_d ^ 2) * x ^ ((65 : ℝ) / 120) / (q : ℝ) * (1 / (d : ℝ)) := by
          rw [Real.sqrt_eq_rpow]
          have hnum : 3 * (rho (q * d) : ℝ) * ((q * d).divisors.card : ℝ) *
                x ^ ((1 : ℝ) / 2) * (Real.log x + 1) ≤
              363 * C_d ^ 2 * x ^ ((65 : ℝ) / 120) := by
            calc 3 * (rho (q * d) : ℝ) * ((q * d).divisors.card : ℝ) *
                  x ^ ((1 : ℝ) / 2) * (Real.log x + 1)
                = 3 * ((rho (q * d) : ℝ) * ((q * d).divisors.card : ℝ)) *
                    x ^ ((1 : ℝ) / 2) * (Real.log x + 1) := by ring
              _ ≤ 3 * (C_d ^ 2 * x ^ ((1 : ℝ) / 30)) *
                    x ^ ((1 : ℝ) / 2) * (121 * x ^ ((1 : ℝ) / 120)) := by
                  have hm1 : 3 * ((rho (q * d) : ℝ) * ((q * d).divisors.card : ℝ)) *
                        x ^ ((1 : ℝ) / 2) ≤
                      3 * (C_d ^ 2 * x ^ ((1 : ℝ) / 30)) * x ^ ((1 : ℝ) / 2) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hrho_tau (by norm_num : (0 : ℝ) ≤ 3))
                      (Real.rpow_nonneg hx_pos.le ((1 : ℝ) / 2))
                  exact mul_le_mul hm1 hlogx1_le (by linarith) (by positivity)
              _ = 363 * C_d ^ 2 * (x ^ ((1 : ℝ) / 30) * x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 120)) := by ring
              _ = 363 * C_d ^ 2 * x ^ ((65 : ℝ) / 120) := by
                  rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
          have hdiv := div_le_div_of_nonneg_right hnum (Nat.cast_nonneg (q * d))
          have hrew1 : 3 * ((rho (q * d) : ℝ) * ((q * d).divisors.card : ℝ) / ((q * d : ℕ) : ℝ)) *
                x ^ ((1 : ℝ) / 2) * (Real.log x + 1) =
              (3 * (rho (q * d) : ℝ) * ((q * d).divisors.card : ℝ) *
                x ^ ((1 : ℝ) / 2) * (Real.log x + 1)) / ((q * d : ℕ) : ℝ) := by ring
          have hrew2 : (363 * C_d ^ 2 * x ^ ((65 : ℝ) / 120)) / ((q * d : ℕ) : ℝ) =
              (363 * C_d ^ 2) * x ^ ((65 : ℝ) / 120) / (q : ℝ) * (1 / (d : ℝ)) := by
            push_cast; ring
          rw [hrew1]; rwa [hrew2] at hdiv
        have ht3 : 36 * ((rho (q * d) : ℝ) * ((q * d).divisors.card : ℝ) /
              Real.sqrt ((q * d : ℕ) : ℝ)) * x ^ ((1 : ℝ) / 4) * (Real.log x + 1) ≤
            4356 * C_d ^ 2 * x ^ ((3 : ℝ) / 10) := by
          have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((q * d : ℕ) : ℝ) :=
            (Real.le_sqrt zero_le_one (Nat.cast_nonneg _)).mpr (by simpa using hqd_ge1)
          have hdiv_le : (rho (q * d) : ℝ) * ((q * d).divisors.card : ℝ) /
                Real.sqrt ((q * d : ℕ) : ℝ) ≤
              C_d ^ 2 * x ^ ((1 : ℝ) / 30) :=
            (div_le_self (by positivity) hsqrt_ge1).trans hrho_tau
          calc 36 * ((rho (q * d) : ℝ) * ((q * d).divisors.card : ℝ) /
                  Real.sqrt ((q * d : ℕ) : ℝ)) * x ^ ((1 : ℝ) / 4) * (Real.log x + 1)
              ≤ 36 * (C_d ^ 2 * x ^ ((1 : ℝ) / 30)) *
                  x ^ ((1 : ℝ) / 4) * (121 * x ^ ((1 : ℝ) / 120)) := by
                have hm1 := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hdiv_le (by norm_num : (0 : ℝ) ≤ 36))
                  (Real.rpow_nonneg hx_pos.le ((1 : ℝ) / 4))
                exact mul_le_mul hm1 hlogx1_le (by linarith) (by positivity)
            _ = 4356 * C_d ^ 2 * (x ^ ((1 : ℝ) / 30) * x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 120)) := by ring
            _ = 4356 * C_d ^ 2 * x ^ ((7 : ℝ) / 24) := by
                rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
            _ ≤ 4356 * C_d ^ 2 * x ^ ((3 : ℝ) / 10) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (7 : ℝ) / 24 ≤ 3 / 10))
                  (by positivity)
        have ht4 : 10 * (rho (q * d) : ℝ) * ((q * d).divisors.card : ℝ) + 4 ≤
            10 * C_d ^ 2 * x ^ ((3 : ℝ) / 10) + 4 * x ^ ((3 : ℝ) / 10) := by
          have hm1 : 10 * (rho (q * d) : ℝ) * ((q * d).divisors.card : ℝ) ≤
              10 * C_d ^ 2 * x ^ ((3 : ℝ) / 10) := by
            calc 10 * (rho (q * d) : ℝ) * ((q * d).divisors.card : ℝ)
                = 10 * ((rho (q * d) : ℝ) * ((q * d).divisors.card : ℝ)) := by ring
              _ ≤ 10 * (C_d ^ 2 * x ^ ((1 : ℝ) / 30)) :=
                  mul_le_mul_of_nonneg_left hrho_tau (by norm_num)
              _ = 10 * C_d ^ 2 * x ^ ((1 : ℝ) / 30) := by ring
              _ ≤ 10 * C_d ^ 2 * x ^ ((3 : ℝ) / 10) :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 : ℝ) / 30 ≤ 3 / 10))
                    (by positivity)
          have h1_le : (1 : ℝ) ≤ x ^ ((3 : ℝ) / 10) := Real.one_le_rpow hx1 (by norm_num)
          linarith
        linarith
      have hD1 : 1 ≤ D := Nat.le_floor (Real.one_le_rpow hx1 (by norm_num))
      have hS_sub : S ⊆ Finset.Icc 1 D := Finset.filter_subset _ _
      have hharmD : ∑ d ∈ S, (1 : ℝ) / (d : ℝ) ≤ 121 * x ^ ((1 : ℝ) / 120) := by
        have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => by positivity)).trans
          (sum_Icc_one_div_le_log_add_one D hD1)
        have hDx : (D : ℝ) ≤ x :=
          hD_le.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 : ℝ) / 10 ≤ 1)).trans
            (le_of_eq (Real.rpow_one x)))
        have hl : Real.log (D : ℝ) ≤ Real.log x := Real.log_le_log (by exact_mod_cast hD1) hDx
        linarith
      have hcardS : (S.card : ℝ) ≤ x ^ ((1 : ℝ) / 10) := by
        have hc : S.card ≤ D := by
          have := Finset.card_le_card hS_sub; rw [Nat.card_Icc] at this; omega
        exact (by exact_mod_cast hc : (S.card : ℝ) ≤ (D : ℝ)).trans hD_le
      calc ∑ d ∈ S, max |brunWeight z₀ (2 * k) d| |brunWeight z₀ (2 * k + 1) d| *
              fiCompCombinedTypeIError x (q * d)
          ≤ ∑ d ∈ S, ((242 * C_d + 4366 * C_d ^ 2 + 4) * x ^ ((3 : ℝ) / 10) +
              (363 * C_d ^ 2) * x ^ ((65 : ℝ) / 120) / (q : ℝ) * (1 / (d : ℝ))) :=
            Finset.sum_le_sum hpt
        _ = (S.card : ℝ) * ((242 * C_d + 4366 * C_d ^ 2 + 4) * x ^ ((3 : ℝ) / 10)) +
            ((363 * C_d ^ 2) * x ^ ((65 : ℝ) / 120) / (q : ℝ)) * (∑ d ∈ S, (1 : ℝ) / (d : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        _ ≤ x ^ ((1 : ℝ) / 10) * ((242 * C_d + 4366 * C_d ^ 2 + 4) * x ^ ((3 : ℝ) / 10)) +
            ((363 * C_d ^ 2) * x ^ ((65 : ℝ) / 120) / (q : ℝ)) * (121 * x ^ ((1 : ℝ) / 120)) := by
            refine add_le_add (mul_le_mul_of_nonneg_right hcardS (by positivity)) ?_
            exact mul_le_mul_of_nonneg_left hharmD (by positivity)
        _ = (242 * C_d + 4366 * C_d ^ 2 + 4) * (x ^ ((1 : ℝ) / 10) * x ^ ((3 : ℝ) / 10)) +
            (43923 * C_d ^ 2) * ((x ^ ((65 : ℝ) / 120) * x ^ ((1 : ℝ) / 120)) / (q : ℝ)) := by ring
        _ = (242 * C_d + 4366 * C_d ^ 2 + 4) * x ^ ((2 : ℝ) / 5) +
            (43923 * C_d ^ 2) * (x ^ ((11 : ℝ) / 20) / (q : ℝ)) := by
            rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
        _ ≤ C_err * (x ^ ((11 : ℝ) / 20) / (q : ℝ) + x ^ ((2 : ℝ) / 5)) := by
            dsimp only [C_err]
            have h1 : 0 ≤ x ^ ((2 : ℝ) / 5) := by positivity
            have h2 : 0 ≤ x ^ ((11 : ℝ) / 20) / (q : ℝ) := by positivity
            have h3 : 0 ≤ C_d ^ 2 := sq_nonneg C_d
            nlinarith
    exact hcmp.trans (add_le_add hmain_gap hrem_sum)
  -- Helper: fiMainScale x ≤ x^(3/4) and C_err * x^(7/10 + 1/100) ≤ x^(3/4) / (log x)^4
  have hms_le : fiMainScale x ≤ x ^ ((3 : ℝ) / 4) := by
    unfold fiMainScale
    have hI : fiIntegral ≤ 1 := fiIntegral_le_one
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h4 : 4 / Real.pi ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos Real.pi_pos)]; nlinarith
    have hcoeff : 4 / Real.pi ^ 2 * fiIntegral ≤ 1 := by nlinarith [fiIntegral_pos]
    have hx34 : 0 ≤ x ^ ((3 : ℝ) / 4) := by positivity
    nlinarith
  have herr_tail_dom : C_err * (x ^ ((11 : ℝ) / 20) * (Real.log x + 1) + x ^ ((7 : ℝ) / 10)) ≤
      x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 4 := by
    have hlog100 : Real.log x + 1 ≤ 201 * x ^ ((1 : ℝ) / 200) := by
      have h1 := hlog_le_rpow ((1 : ℝ) / 200) x (by norm_num) hx_pos
      have hrew : (1 : ℝ) / ((1 : ℝ) / 200) = 200 := by norm_num
      rw [hrew] at h1
      have h2 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 200) := Real.one_le_rpow hx1 (by norm_num)
      linarith
    have hlog4 : (Real.log x) ^ 4 ≤ (201 * x ^ ((1 : ℝ) / 200)) ^ 4 :=
      pow_le_pow_left₀ hlogx_pos.le (by linarith) 4
    have hlog4_eq : (201 * x ^ ((1 : ℝ) / 200)) ^ 4 ≤ 2000000000 * x ^ ((1 : ℝ) / 50) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 200)) 4, ← Real.rpow_mul hx_pos.le]
      have hx50 : 0 ≤ x ^ ((1 : ℝ) / 200 * (4 : ℕ)) := by positivity
      have hnum_le : (201 : ℝ) ^ 4 ≤ 2000000000 := by norm_num
      calc (201 : ℝ) ^ 4 * x ^ ((1 : ℝ) / 200 * (4 : ℕ))
          ≤ 2000000000 * x ^ ((1 : ℝ) / 200 * (4 : ℕ)) := mul_le_mul_of_nonneg_right hnum_le hx50
        _ = 2000000000 * x ^ ((1 : ℝ) / 50) := by congr 2; norm_num
    have hlog4' : (Real.log x) ^ 4 ≤ 2000000000 * x ^ ((1 : ℝ) / 50) := hlog4.trans hlog4_eq
    have hsub1 : x ^ ((11 : ℝ) / 20) * (Real.log x + 1) ≤ 201 * x ^ ((7 : ℝ) / 10) := by
      calc x ^ ((11 : ℝ) / 20) * (Real.log x + 1)
          ≤ x ^ ((11 : ℝ) / 20) * (201 * x ^ ((1 : ℝ) / 200)) :=
            mul_le_mul_of_nonneg_left hlog100 (by positivity)
        _ = 201 * (x ^ ((11 : ℝ) / 20) * x ^ ((1 : ℝ) / 200)) := by ring
        _ = 201 * x ^ ((111 : ℝ) / 200) := by rw [← Real.rpow_add hx_pos]; norm_num
        _ ≤ 201 * x ^ ((7 : ℝ) / 10) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) (by norm_num)
    have hx1000_ge : 100000000 * C_err + 100 ≤ x ^ ((3 : ℝ) / 100) := by
      have hL_part : 1000 * Real.log (100000000 * C_err + 100) ≤ Real.log x :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hlogx_geL0
      have hexp_le : Real.exp (Real.log (100000000 * C_err + 100)) ≤ x ^ ((3 : ℝ) / 100) := by
        rw [Real.rpow_def_of_pos hx_pos]
        apply Real.exp_le_exp.mpr
        have hpos_ln : 0 ≤ Real.log (100000000 * C_err + 100) :=
          Real.log_nonneg (by linarith)
        linarith
      rwa [Real.exp_log (by positivity)] at hexp_le
    -- Wait: 201 * 1600000000 = 321600000000, let's bound log x ≤ 1000 * x^(1/1000) so (log x)^4 ≤ 10^12 * x^(4/1000)!
    -- Even better: x^(3/100) = x^(1/100) * x^(1/100) * x^(1/100), and x^(1/100) ≥ exp(100 / 100)? Wait:
    -- log x ≥ 20000000 * A0^2 ≥ 20000000 * 400^2 = 3.2 * 10^12!!
    -- So x^(1/100) = exp(log x / 100) ≥ exp(3.2 * 10^10) ≥ 3.2 * 10^10!!
    have hx100_huge : (10000000000 : ℝ) ≤ x ^ ((1 : ℝ) / 100) := by
      rw [Real.rpow_def_of_pos hx_pos]
      have hA_ge : (400 : ℝ) ≤ A0 := by dsimp only [A0]; linarith
      have hl_huge : (1000000000000 : ℝ) ≤ Real.log x := by
        have h1 : 20000000 * A0 ^ 2 ≤ Real.log x :=
          ((le_max_left _ _).trans (le_max_right _ _)).trans hlogx_geL0
        nlinarith
      have h2 := Real.add_one_le_exp (Real.log x * ((1 : ℝ) / 100))
      linarith
    rw [le_div_iff₀ (by positivity)]
    have hx_prod : x ^ ((7 : ℝ) / 10) * x ^ ((1 : ℝ) / 50) * x ^ ((3 : ℝ) / 100) = x ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
    have hx_split3 : x ^ ((3 : ℝ) / 100) = x ^ ((1 : ℝ) / 100) * x ^ ((2 : ℝ) / 100) := by
      rw [← Real.rpow_add hx_pos]; norm_num
    have hx2_100 : 100000000 * C_err ≤ x ^ ((2 : ℝ) / 100) := by
      have hL_part : 1000 * Real.log (100000000 * C_err + 100) ≤ Real.log x :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hlogx_geL0
      have hexp_le : Real.exp (Real.log (100000000 * C_err + 100)) ≤ x ^ ((2 : ℝ) / 100) := by
        rw [Real.rpow_def_of_pos hx_pos]
        apply Real.exp_le_exp.mpr
        have hpos_ln : 0 ≤ Real.log (100000000 * C_err + 100) := Real.log_nonneg (by linarith)
        linarith
      rw [Real.exp_log (by positivity)] at hexp_le
      linarith
    have hcoeff_big : 202 * 2000000000 * C_err ≤ x ^ ((3 : ℝ) / 100) := by
      rw [hx_split3]
      calc 202 * 2000000000 * C_err
          ≤ (10000000000 : ℝ) * (100000000 * C_err) := by linarith
        _ ≤ x ^ ((1 : ℝ) / 100) * x ^ ((2 : ℝ) / 100) :=
            mul_le_mul hx100_huge hx2_100 (by positivity) (by positivity)
    calc C_err * (x ^ ((11 : ℝ) / 20) * (Real.log x + 1) + x ^ ((7 : ℝ) / 10)) * (Real.log x) ^ 4
        ≤ (C_err * (202 * x ^ ((7 : ℝ) / 10))) * (2000000000 * x ^ ((1 : ℝ) / 50)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hCerr_pos.le) hlog4'
            (by positivity) (by positivity)
      _ = (202 * 2000000000 * C_err) * (x ^ ((7 : ℝ) / 10) * x ^ ((1 : ℝ) / 50)) := by ring
      _ ≤ x ^ ((3 : ℝ) / 100) * (x ^ ((7 : ℝ) / 10) * x ^ ((1 : ℝ) / 50)) :=
          mul_le_mul_of_nonneg_right hcoeff_big (by positivity)
      _ = x ^ ((7 : ℝ) / 10) * x ^ ((1 : ℝ) / 50) * x ^ ((3 : ℝ) / 100) := by ring
      _ = x ^ ((3 : ℝ) / 4) := hx_prod
  refine ⟨z₀, hz0_ge16, hz0_ge_log20, hz0_le_x100, ?_, ?_⟩
  · -- Part 1: q = 1
    have hq1 := hcong_pt 1 odd_one squarefree_one (Real.one_le_rpow hx1 (by norm_num)) (isRough_one z₀)
    rw [siftedCongSum_one, siftedCongSum_one, fiLocalDensity_one, one_mul, Nat.cast_one, div_one] at hq1
    have hneg_cm : -(C_M * (Real.log (Real.log x) + 1)) ≤ 0 := by
      have hnn : 0 ≤ C_M * (Real.log (Real.log x) + 1) := by positivity
      linarith
    have hexp_le1 : Real.exp (-(C_M * (Real.log (Real.log x) + 1))) ≤ 1 :=
      Real.exp_le_one_iff.mpr hneg_cm
    have hm1 : fiMainScale x * (Real.exp (-(C_M * (Real.log (Real.log x) + 1))) / (Real.log x) ^ 6) ≤
        x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 4 := by
      have hlog46 : (Real.log x) ^ 4 ≤ (Real.log x) ^ 6 := by
        have hsq : (1 : ℝ) ≤ (Real.log x) ^ 2 := one_le_pow₀ (by linarith)
        calc (Real.log x) ^ 4 = (Real.log x) ^ 4 * 1 := (mul_one _).symm
          _ ≤ (Real.log x) ^ 4 * (Real.log x) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = (Real.log x) ^ 6 := by ring
      calc fiMainScale x * (Real.exp (-(C_M * (Real.log (Real.log x) + 1))) / (Real.log x) ^ 6)
          ≤ x ^ ((3 : ℝ) / 4) * (1 / (Real.log x) ^ 6) :=
            mul_le_mul hms_le (div_le_div_of_nonneg_right hexp_le1 (by positivity))
              (by positivity) (by positivity)
        _ = x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 6 := by ring
        _ ≤ x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 4 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hlog46
    have hm2 : C_err * (x ^ ((11 : ℝ) / 20) + x ^ ((2 : ℝ) / 5)) ≤
        C_err * (x ^ ((11 : ℝ) / 20) * (Real.log x + 1) + x ^ ((7 : ℝ) / 10)) := by
      apply mul_le_mul_of_nonneg_left _ hCerr_pos.le
      have h1 : x ^ ((11 : ℝ) / 20) ≤ x ^ ((11 : ℝ) / 20) * (Real.log x + 1) :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      have h2 : x ^ ((2 : ℝ) / 5) ≤ x ^ ((7 : ℝ) / 10) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      linarith
    linarith [hq1, hm1, hm2, herr_tail_dom]
  · -- Part 2: Sum over harmanInterior z₀ A V for any z₀ ≤ A ≤ V with V ≤ x^(3/10)
    intro A V hzA hAV hV_le
    set I := harmanInterior z₀ A V
    have hV_ge1 : 1 ≤ V := le_trans (by omega : 1 ≤ z₀) (le_trans hzA hAV)
    have hI_sub : I ⊆ Finset.Icc 1 V := by
      intro d hd
      rcases mem_harmanInterior_iff.mp hd with ⟨⟨hd2, hdV⟩, _⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hpt_I : ∀ d ∈ I,
        |(-(ArithmeticFunction.moebius d : ℝ)) *
          siftedCongSum (fun n => (fiOddRep n : ℝ) - fiCompWeight n) ⌊x⌋₊ d z₀| ≤
        fiLocalDensity d * (fiMainScale x *
          (Real.exp (-(C_M * (Real.log (Real.log x) + 1))) / (Real.log x) ^ 6)) +
        C_err * (x ^ ((11 : ℝ) / 20) * ((1 : ℝ) / (d : ℝ)) + x ^ ((2 : ℝ) / 5)) := by
      intro d hd
      rcases mem_harmanInterior_iff.mp hd with ⟨⟨hd2, hdV⟩, hd_sqf, hd_rough, _⟩
      have hd_odd : Odd d := odd_of_isRough_ge_three (by omega : 3 ≤ z₀) hd_rough
      have hd_le : (d : ℝ) ≤ x ^ ((3 : ℝ) / 10) :=
        (by exact_mod_cast (by omega : d ≤ V) : (d : ℝ) ≤ (V : ℝ)).trans hV_le
      rw [abs_mul, abs_neg]
      refine (mul_le_of_le_one_left (abs_nonneg _) (abs_moebius_le_one d)).trans ?_
      rw [siftedCongSum_sub]
      have h1 := hcong_pt d hd_odd hd_sqf hd_le hd_rough
      linarith [show fiLocalDensity d * fiMainScale x *
          (Real.exp (-(C_M * (Real.log (Real.log x) + 1))) / (Real.log x) ^ 6) +
          C_err * (x ^ ((11 : ℝ) / 20) / (d : ℝ) + x ^ ((2 : ℝ) / 5)) =
        fiLocalDensity d * (fiMainScale x *
          (Real.exp (-(C_M * (Real.log (Real.log x) + 1))) / (Real.log x) ^ 6)) +
          C_err * (x ^ ((11 : ℝ) / 20) * ((1 : ℝ) / (d : ℝ)) + x ^ ((2 : ℝ) / 5)) by ring]
    -- Bound ∑_{d ∈ I} fiLocalDensity d ≤ exp (C_M * (log (log x) + 1))
    have hsum_dens_I : ∑ d ∈ I, fiLocalDensity d ≤
        Real.exp (C_M * (Real.log (Real.log x) + 1)) := by
      have h1 := sum_harmanInterior_fiLocalDensity_le_exp (z₀ := z₀) (A := A) (V := V) (by omega)
      have hA_ge16 : 16 ≤ A := le_trans hz0_ge16 hzA
      have hmA := hMertens A hA_ge16
      have hAx : (A : ℝ) ≤ x :=
        (by exact_mod_cast hAV : (A : ℝ) ≤ (V : ℝ)).trans
          (hV_le.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (3 : ℝ) / 10 ≤ 1)).trans
            (le_of_eq (Real.rpow_one x))))
      have hllA : Real.log (Real.log (A : ℝ)) ≤ Real.log (Real.log x) := by
        have hA_gt1 : (1 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 1 < A)
        exact Real.log_le_log (Real.log_pos hA_gt1) (Real.log_le_log (by positivity) hAx)
      exact h1.trans (Real.exp_le_exp.mpr (hmA.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))))
    have hmain_I :
        (∑ d ∈ I, fiLocalDensity d) * (fiMainScale x *
          (Real.exp (-(C_M * (Real.log (Real.log x) + 1))) / (Real.log x) ^ 6)) ≤
        x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 4 := by
      have hlog46 : (Real.log x) ^ 4 ≤ (Real.log x) ^ 6 := by
        have hsq : (1 : ℝ) ≤ (Real.log x) ^ 2 := one_le_pow₀ (by linarith)
        calc (Real.log x) ^ 4 = (Real.log x) ^ 4 * 1 := (mul_one _).symm
          _ ≤ (Real.log x) ^ 4 * (Real.log x) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = (Real.log x) ^ 6 := by ring
      calc (∑ d ∈ I, fiLocalDensity d) * (fiMainScale x *
              (Real.exp (-(C_M * (Real.log (Real.log x) + 1))) / (Real.log x) ^ 6))
          ≤ Real.exp (C_M * (Real.log (Real.log x) + 1)) *
              (x ^ ((3 : ℝ) / 4) * (Real.exp (-(C_M * (Real.log (Real.log x) + 1))) / (Real.log x) ^ 6)) := by
            refine mul_le_mul hsum_dens_I ?_
              (mul_nonneg (fiMainScale_pos hx1).le (by positivity)) (by positivity)
            exact mul_le_mul_of_nonneg_right hms_le (by positivity)
        _ = (Real.exp (C_M * (Real.log (Real.log x) + 1)) *
              Real.exp (-(C_M * (Real.log (Real.log x) + 1)))) *
              (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 6) := by ring
        _ = x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 6 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        _ ≤ x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 4 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hlog46
    have hharm_I : ∑ d ∈ I, (1 : ℝ) / (d : ℝ) ≤ Real.log x + 1 := by
      have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hI_sub (fun _ _ _ => by positivity)).trans
        (sum_Icc_one_div_le_log_add_one V hV_ge1)
      have hVx : (V : ℝ) ≤ x :=
        hV_le.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (3 : ℝ) / 10 ≤ 1)).trans
          (le_of_eq (Real.rpow_one x)))
      have hl : Real.log (V : ℝ) ≤ Real.log x := Real.log_le_log (by exact_mod_cast hV_ge1) hVx
      linarith
    have hcard_I : (I.card : ℝ) ≤ x ^ ((3 : ℝ) / 10) := by
      have hc : I.card ≤ V := by
        have := Finset.card_le_card hI_sub; rw [Nat.card_Icc] at this; omega
      exact (by exact_mod_cast hc : (I.card : ℝ) ≤ (V : ℝ)).trans hV_le
    have herr_I :
        C_err * (x ^ ((11 : ℝ) / 20) * (∑ d ∈ I, (1 : ℝ) / (d : ℝ)) + (I.card : ℝ) * x ^ ((2 : ℝ) / 5)) ≤
        x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 4 := by
      have h1 : (I.card : ℝ) * x ^ ((2 : ℝ) / 5) ≤ x ^ ((7 : ℝ) / 10) := by
        calc (I.card : ℝ) * x ^ ((2 : ℝ) / 5)
            ≤ x ^ ((3 : ℝ) / 10) * x ^ ((2 : ℝ) / 5) := mul_le_mul_of_nonneg_right hcard_I (by positivity)
          _ = x ^ ((7 : ℝ) / 10) := by rw [← Real.rpow_add hx_pos]; norm_num
      have h2 : x ^ ((11 : ℝ) / 20) * (∑ d ∈ I, (1 : ℝ) / (d : ℝ)) ≤
          x ^ ((11 : ℝ) / 20) * (Real.log x + 1) :=
        mul_le_mul_of_nonneg_left hharm_I (by positivity)
      exact (mul_le_mul_of_nonneg_left (by linarith) hCerr_pos.le).trans herr_tail_dom
    calc |∑ d ∈ I, (-(ArithmeticFunction.moebius d : ℝ)) *
            siftedCongSum (fun n => (fiOddRep n : ℝ) - fiCompWeight n) ⌊x⌋₊ d z₀|
        ≤ ∑ d ∈ I, |(-(ArithmeticFunction.moebius d : ℝ)) *
            siftedCongSum (fun n => (fiOddRep n : ℝ) - fiCompWeight n) ⌊x⌋₊ d z₀| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ I, (fiLocalDensity d * (fiMainScale x *
            (Real.exp (-(C_M * (Real.log (Real.log x) + 1))) / (Real.log x) ^ 6)) +
            C_err * (x ^ ((11 : ℝ) / 20) * ((1 : ℝ) / (d : ℝ)) + x ^ ((2 : ℝ) / 5))) :=
          Finset.sum_le_sum hpt_I
      _ = (∑ d ∈ I, fiLocalDensity d) * (fiMainScale x *
            (Real.exp (-(C_M * (Real.log (Real.log x) + 1))) / (Real.log x) ^ 6)) +
          C_err * (x ^ ((11 : ℝ) / 20) * (∑ d ∈ I, (1 : ℝ) / (d : ℝ)) +
            (I.card : ℝ) * x ^ ((2 : ℝ) / 5)) := by
          have hexp_sum : ∀ (c1 c2 c3 : ℝ),
              (∑ d ∈ I, (fiLocalDensity d * c1 + C_err * (c2 * ((1 : ℝ) / (d : ℝ)) + c3))) =
              (∑ d ∈ I, fiLocalDensity d) * c1 +
                C_err * (c2 * (∑ d ∈ I, (1 : ℝ) / (d : ℝ)) + (I.card : ℝ) * c3) := by
            intro c1 c2 c3
            simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
              Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          exact hexp_sum _ _ _
      _ ≤ x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 4 + x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 4 := by
          exact add_le_add hmain_I herr_I
      _ = 2 * (x ^ ((3 : ℝ) / 4) / (Real.log x) ^ 4) := by ring

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
