import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFISpinTypeIIDisp
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFISpinTypeIIGrossen
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIPositivityAssemblyPiecewise

/-!
# Type II Angular-AP Equidistribution and Weighted Dispersion Model Approximation

Proves:
1. `typeIIAlphaSpec_ap_angle_sw`: short-interval angular-AP equidistribution on
   `primaryPrimitiveSet M` for ANY `TypeIIAlphaSpec X M α` (both Case P and Case C),
   matching exact `(4 / gPhi d) * ∑ α n * rhoCM n` at `m = 0` and cancelling at `m ≠ 0`.
-/

open scoped BigOperators Classical
open Complex Real Filter Topology

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

noncomputable section

section TypeIIAlphaAPSW

open GaussianChen

/-- Exact cardinality of primary Gaussian integers of odd squarefree norm `d` is `rhoCM d`. -/
lemma card_primary_norm_eq_rhoCM {d : ℕ} (hd_odd : Odd d) (hd_sqf : Squarefree d) :
    ((primaryPrimitiveSet d).filter (fun w => w.norm.natAbs = d)).card = rhoCM d := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_sqf.ne_zero
  rw [rhoCM_eq_rho_of_odd_sqf hd_odd hd_sqf]
  set S := (primaryPrimitiveSet d).filter (fun w => w.norm.natAbs = d)
  set F := (zBox (2 * d) 1).filter (fun z => z.norm.natAbs = d ∧ (2 : ℤ) ∣ z.re ∧ ¬ (2 : ℤ) ∣ z.im)
  have hcardF : F.card = 2 * rho d :=
    card_zBox_norm_evenOdd_eq_two_mul_rho (X := 2 * d) (M := 1) (d := d) (by omega) (by omega) hd_odd hd_sqf
  let f1 : GaussianInt → GaussianInt := fun w => ⟨-w.im, w.re⟩
  let f2 : GaussianInt → GaussianInt := fun w => ⟨w.im, -w.re⟩
  have h1_sub : S.image f1 ⊆ F := fun z hz => by
    rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
    rcases Finset.mem_filter.mp hw with ⟨hwP, hwd⟩
    have hpri := (mem_primaryPrimitiveSet_iff.mp hwP).2.2.1
    have hnorm : (f1 w).norm = w.norm := by dsimp [f1]; rw [gnorm_eq, gnorm_eq]; ring
    have hwn_nn : 0 ≤ w.norm := by rw [gnorm_eq]; positivity
    have hwn_eq : w.norm = (d : ℤ) := by rw [← hwd]; exact (Int.natAbs_of_nonneg hwn_nn).symm
    refine Finset.mem_filter.mpr ⟨mem_zBox_iff.mpr ⟨by omega, by simp [hnorm, hwn_eq]; omega⟩,
      by rw [hnorm, hwd], ?_, ?_⟩
    · dsimp [f1]; exact ⟨-(w.im / 2), by have := hpri.2.1; omega⟩
    · dsimp [f1]; intro ⟨c, hc⟩; have := hpri.1; omega
  have h2_sub : S.image f2 ⊆ F := fun z hz => by
    rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
    rcases Finset.mem_filter.mp hw with ⟨hwP, hwd⟩
    have hpri := (mem_primaryPrimitiveSet_iff.mp hwP).2.2.1
    have hnorm : (f2 w).norm = w.norm := by dsimp [f2]; rw [gnorm_eq, gnorm_eq]; ring
    have hwn_nn : 0 ≤ w.norm := by rw [gnorm_eq]; positivity
    have hwn_eq : w.norm = (d : ℤ) := by rw [← hwd]; exact (Int.natAbs_of_nonneg hwn_nn).symm
    refine Finset.mem_filter.mpr ⟨mem_zBox_iff.mpr ⟨by omega, by simp [hnorm, hwn_eq]; omega⟩,
      by rw [hnorm, hwd], ?_, ?_⟩
    · dsimp [f2]; exact ⟨w.im / 2, by have := hpri.2.1; omega⟩
    · dsimp [f2]; intro ⟨c, hc⟩; have := hpri.1; omega
  have hF_sub : F ⊆ S.image f1 ∪ S.image f2 := fun z hz => by
    rcases Finset.mem_filter.mp hz with ⟨_, hzd, hre2, him2⟩
    have hzn_nn : 0 ≤ z.norm := by rw [gnorm_eq]; positivity
    have hzn_eq : z.norm = (d : ℤ) := by rw [← hzd]; exact (Int.natAbs_of_nonneg hzn_nn).symm
    have hnot_even : z.im % 2 ≠ 0 := fun h0 => him2 ⟨z.im / 2, by omega⟩
    by_cases h4 : (z.im - z.re) % 4 = 1
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨z.im, -z.re⟩, ?_, by ext <;> simp [f1]⟩)
      have hwn : (⟨z.im, -z.re⟩ : GaussianInt).norm = (d : ℤ) := by rw [← hzn_eq, gnorm_eq, gnorm_eq]; ring
      have hwn_nat : (⟨z.im, -z.re⟩ : GaussianInt).norm.natAbs = d := by rw [hwn]; exact Int.natAbs_natCast d
      have hpri : Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.IsPrimary ⟨z.im, -z.re⟩ := by
        dsimp only [Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.IsPrimary]
        rcases hre2 with ⟨a, ha⟩; exact ⟨by omega, by omega, by omega⟩
      exact Finset.mem_filter.mpr ⟨mem_primaryPrimitiveSet_iff.mpr
        ⟨by omega, by omega, hpri, isPrimitive_of_squarefree_norm (hwn_nat.symm ▸ hd_sqf)⟩, hwn_nat⟩
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨-z.im, z.re⟩, ?_, by ext <;> simp [f2]⟩)
      have hwn : (⟨-z.im, z.re⟩ : GaussianInt).norm = (d : ℤ) := by rw [← hzn_eq, gnorm_eq, gnorm_eq]; ring
      have hwn_nat : (⟨-z.im, z.re⟩ : GaussianInt).norm.natAbs = d := by rw [hwn]; exact Int.natAbs_natCast d
      have hpri : Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.IsPrimary ⟨-z.im, z.re⟩ := by
        dsimp only [Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.IsPrimary]
        rcases hre2 with ⟨a, ha⟩; exact ⟨by omega, by omega, by omega⟩
      exact Finset.mem_filter.mpr ⟨mem_primaryPrimitiveSet_iff.mpr
        ⟨by omega, by omega, hpri, isPrimitive_of_squarefree_norm (hwn_nat.symm ▸ hd_sqf)⟩, hwn_nat⟩
  have hdisj : Disjoint (S.image f1) (S.image f2) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    rcases Finset.mem_image.mp h1 with ⟨w₁, hw₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨w₂, hw₂, heq⟩
    have hp1 := (mem_primaryPrimitiveSet_iff.mp (Finset.mem_filter.mp hw₁).1).2.2.1
    have hp2 := (mem_primaryPrimitiveSet_iff.mp (Finset.mem_filter.mp hw₂).1).2.2.1
    have hre := congrArg Zsqrtd.re heq; have him := congrArg Zsqrtd.im heq
    dsimp [f1, f2] at hre him
    have : (w₁.re + w₁.im) + (w₂.re + w₂.im) = 0 := by linarith
    have := hp1.2.2; have := hp2.2.2; omega
  have hinj1 : Function.Injective f1 := fun a b h => by
    have h1 := congrArg Zsqrtd.re h; have h2 := congrArg Zsqrtd.im h; dsimp [f1] at h1 h2; ext <;> omega
  have hinj2 : Function.Injective f2 := fun a b h => by
    have h1 := congrArg Zsqrtd.re h; have h2 := congrArg Zsqrtd.im h; dsimp [f2] at h1 h2; ext <;> omega
  have heq_set : F = S.image f1 ∪ S.image f2 := Finset.Subset.antisymm hF_sub (Finset.union_subset h1_sub h2_sub)
  have hcard : F.card = 2 * S.card := by
    rw [heq_set, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj1,
      Finset.card_image_of_injective _ hinj2]; omega
  omega

/-- If `⟨4, 0⟩ ∣ d`, `IsPrimary a`, and `gModMk d w = gModMk d a`, then `IsPrimary w`. -/
lemma isPrimary_of_gModMk_eq {d a w : GaussianInt}
    (h4d : (⟨4, 0⟩ : GaussianInt) ∣ d)
    (ha : Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.IsPrimary a)
    (hmod : gModMk d w = gModMk d a) :
    Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.IsPrimary w := by
  have hdvd : d ∣ (w - a) := gModMk_eq_iff.1 hmod
  have h4 : (⟨4, 0⟩ : GaussianInt) ∣ (w - a) := dvd_trans h4d hdvd
  rcases h4 with ⟨q, hq⟩
  have hre : w.re - a.re = 4 * q.re := by
    have := congrArg Zsqrtd.re hq; simpa [gmul_re] using this
  have him : w.im - a.im = 4 * q.im := by
    have := congrArg Zsqrtd.im hq; simpa [gmul_im] using this
  rcases ha with ⟨ha1, ha2, ha4⟩
  refine ⟨by omega, by omega, by omega⟩

/-- At most `4 * (Nat.sqrt B + 1)` Gaussian primes in `gPrimeBall B` have non-prime norm (inert primes). -/
lemma card_gPrimeBall_not_prime_norm_le (B : ℕ) :
    ((gPrimeBall B).filter (fun p => ¬ Nat.Prime (gnorm p))).card ≤ 4 * (Nat.sqrt B + 1) := by
  let S := (gPrimeBall B).filter (fun p => ¬ Nat.Prime (gnorm p))
  let T := (Finset.range (Nat.sqrt B + 1)).biUnion (fun q => gUnits.image (fun u => u * (q : GaussianInt)))
  have hsub : S ⊆ T := fun p hp => by
    rcases Finset.mem_filter.mp hp with ⟨hpB, hnp⟩
    rcases mem_gPrimeBall.1 hpB with ⟨hpr, hgn⟩
    have hp_pri : IsPrimaryPrime (primary p) := isPrimaryPrime_primary hpr
    rcases primaryPrime_dichotomy hp_pri with h1i | ⟨hpr_n, _⟩ | ⟨q, hq_pr, _, hq_eq⟩
    · exfalso; apply hnp
      have : gnorm p = 2 := by rw [← gnorm_primary, h1i]; decide
      rw [this]; exact Nat.prime_two
    · exfalso; apply hnp; rwa [gnorm_primary] at hpr_n
    · have hq_le : q ≤ Nat.sqrt B := by
        rw [Nat.le_sqrt]
        have h1 : gnorm p = q * q := by
          rw [← gnorm_primary, hq_eq, gnorm_natCast]; ring
        omega
      have hu_unit : IsUnit (primaryUnit p) := primaryUnit_isUnit p
      have hinv : IsUnit (star (primaryUnit p)) :=
        (isUnit_iff_norm_eq_one _).2 (by rw [norm_star_eq, (isUnit_iff_norm_eq_one _).1 hu_unit])
      have hp_eq : p = star (primaryUnit p) * (q : GaussianInt) := by
        rw [← hq_eq, primary, ← mul_assoc, mul_comm (star (primaryUnit p)), mul_star_eq_norm,
          (isUnit_iff_norm_eq_one _).1 hu_unit]; simp
      refine Finset.mem_biUnion.2 ⟨q, Finset.mem_range.2 (by omega),
        Finset.mem_image.2 ⟨star (primaryUnit p), (mem_gUnits_iff _).2 hinv, hp_eq.symm⟩⟩
  calc S.card ≤ T.card := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ Finset.range (Nat.sqrt B + 1), (gUnits.image (fun u => u * (q : GaussianInt))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Finset.range (Nat.sqrt B + 1), 4 :=
        Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans (by rw [card_gUnits])
    _ = 4 * (Nat.sqrt B + 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

/-- Prime-interval AP-angle SW directly on `primaryPrimitiveSet` (eliminating `Li` via `d = 1`
comparison and inert-prime excision). -/
lemma primary_primeInterval_ap_angle_sw (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M₁ M₂ : ℕ), 3 ≤ M₁ → M₁ ≤ M₂ → M₂ ≤ 2 * M₁ →
      ∀ (d : GaussianInt), d ≠ 0 → (⟨4, 0⟩ : GaussianInt) ∣ d →
        (gnorm d : ℝ) ≤ (Real.log ((M₁ - 1 : ℕ) : ℝ)) ^ B →
        ∀ a : GaussianInt, Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.IsPrimary a →
          IsCoprime a d →
          ∀ m : ℤ, (m.natAbs : ℝ) ≤ (Real.log ((M₁ - 1 : ℕ) : ℝ)) ^ B →
            ‖(∑ w ∈ (primaryPrimitiveSet M₁).filter (fun w =>
                M₁ ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ M₂ ∧ Nat.Prime w.norm.natAbs ∧
                gModMk d w = gModMk d a), gAngleCharM m w) -
              (if m = 0 then (((4 / (gPhi d : ℝ)) *
                ∑ n ∈ (Finset.Icc M₁ M₂).filter Nat.Prime, (rhoCM n : ℝ) : ℝ) : ℂ) else 0)‖ ≤
              C * (M₁ : ℝ) / (Real.log ((M₁ - 1 : ℕ) : ℝ)) ^ A := by
  obtain ⟨C1, hC1, hsw⟩ := gaussian_grossen_primeInterval_ap_sw_allM A B hA hB
  have hev := OAI.LargePrimeGaps.eventually_log_rpow_le_rpow A (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X0, hX0⟩ := hev
  let N0 : ℕ := max 10 ⌈X0⌉₊
  let Crt : ℝ := max 400 (400 * (Real.log (N0 : ℝ)) ^ A)
  refine ⟨8 * C1 + Crt, by dsimp [Crt]; positivity, fun M₁ M₂ hM₁ hM₁₂ hM₂ d hd h4d hd_le a ha_pri hacop m hm_le => ?_⟩
  have hM₁1 : 2 ≤ M₁ - 1 := by omega
  have hM₁p : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have hM₁1p : (0 : ℝ) < ((M₁ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M₁ - 1)
  have hlog_pos : 0 < Real.log ((M₁ - 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < M₁ - 1))
  have hM₁1_le : ((M₁ - 1 : ℕ) : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast (by omega : M₁ - 1 ≤ M₁)
  have htail_bd : ∀ K : ℕ, K ≤ 2 * M₁ →
      (16 * (Nat.sqrt K + 1 : ℕ) : ℝ) + 40 ≤ (Crt / 2) * (M₁ : ℝ) / (Real.log ((M₁ - 1 : ℕ) : ℝ)) ^ A := fun K hK => by
    have hsqK : (Nat.sqrt K : ℝ) ≤ 2 * Real.sqrt ((M₁ - 1 : ℕ) : ℝ) := by
      have h1 : (Nat.sqrt K : ℝ) ^ 2 ≤ 4 * ((M₁ - 1 : ℕ) : ℝ) := by
        have hnat : Nat.sqrt K * Nat.sqrt K ≤ 4 * (M₁ - 1) := (Nat.sqrt_le K).trans (by omega)
        exact_mod_cast (by simpa [sq] using hnat)
      rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
      calc Real.sqrt ((Nat.sqrt K : ℝ) ^ 2) ≤ Real.sqrt (4 * ((M₁ - 1 : ℕ) : ℝ)) := Real.sqrt_le_sqrt h1
        _ = 2 * Real.sqrt ((M₁ - 1 : ℕ) : ℝ) := by
            rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hrt1 : (1 : ℝ) ≤ Real.sqrt ((M₁ - 1 : ℕ) : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]; exact_mod_cast (by omega : 1 ≤ M₁ - 1)
    have hLHS : (16 * (Nat.sqrt K + 1 : ℕ) : ℝ) + 40 ≤ 100 * Real.sqrt ((M₁ - 1 : ℕ) : ℝ) := by
      push_cast; linarith
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos A)]
    by_cases hbig : N0 ≤ M₁ - 1
    · have hX0_le : X0 ≤ ((M₁ - 1 : ℕ) : ℝ) :=
        (Nat.le_ceil X0).trans (by exact_mod_cast (le_max_right 10 _).trans hbig)
      have hlp := hX0 ((M₁ - 1 : ℕ) : ℝ) hX0_le
      calc ((16 * (Nat.sqrt K + 1 : ℕ) : ℝ) + 40) * (Real.log ((M₁ - 1 : ℕ) : ℝ)) ^ A
          ≤ (100 * Real.sqrt ((M₁ - 1 : ℕ) : ℝ)) * ((M₁ - 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul hLHS hlp (Real.rpow_nonneg hlog_pos.le _) (by positivity)
        _ = 100 * ((M₁ - 1 : ℕ) : ℝ) := by
            rw [← Real.sqrt_eq_rpow, mul_assoc, Real.mul_self_sqrt hM₁1p.le]
        _ ≤ 200 * (M₁ : ℝ) := by linarith
        _ ≤ (Crt / 2) * (M₁ : ℝ) := by
            have : (400 : ℝ) ≤ Crt := le_max_left _ _
            nlinarith
    · push Not at hbig
      have hrt_le : Real.sqrt ((M₁ - 1 : ℕ) : ℝ) ≤ (M₁ : ℝ) := by
        have h1 : Real.sqrt ((M₁ - 1 : ℕ) : ℝ) ≤ ((M₁ - 1 : ℕ) : ℝ) := by
          rw [Real.sqrt_le_left hM₁1p.le]; nlinarith [show (1 : ℝ) ≤ ((M₁ - 1 : ℕ) : ℝ) by exact_mod_cast (by omega : 1 ≤ M₁ - 1)]
        linarith
      have hlog_le : (Real.log ((M₁ - 1 : ℕ) : ℝ)) ^ A ≤ (Real.log (N0 : ℝ)) ^ A :=
        Real.rpow_le_rpow hlog_pos.le (Real.log_le_log hM₁1p (by exact_mod_cast hbig.le)) hA.le
      calc ((16 * (Nat.sqrt K + 1 : ℕ) : ℝ) + 40) * (Real.log ((M₁ - 1 : ℕ) : ℝ)) ^ A
          ≤ (100 * (M₁ : ℝ)) * (Real.log (N0 : ℝ)) ^ A :=
            mul_le_mul (hLHS.trans (by linarith)) hlog_le (Real.rpow_nonneg hlog_pos.le _) (by positivity)
        _ ≤ (Crt / 2) * (M₁ : ℝ) := by
            have : 400 * (Real.log (N0 : ℝ)) ^ A ≤ Crt := le_max_right _ _
            nlinarith [Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (le_trans (by norm_num : 1 ≤ 10) (le_max_left 10 ⌈X0⌉₊)) : (1 : ℝ) ≤ (N0 : ℝ))) A]
  -- Trim M₂ to M₂' = min M₂ (2 * (M₁ - 1)) (at most 2 integers {2*M₁ - 1, 2*M₁}, ≤ 16 Gaussian primes!)
  let M₂' : ℕ := min M₂ (2 * (M₁ - 1))
  have hM₂'_ge : M₁ - 1 ≤ M₂' := by omega
  have hM₂'_le : M₂' ≤ 2 * (M₁ - 1) := min_le_right _ _
  -- Sets on [M₁, M₂']
  let S_full := (primaryPrimitiveSet M₁).filter (fun w =>
    M₁ ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ M₂ ∧ Nat.Prime w.norm.natAbs ∧ gModMk d w = gModMk d a)
  let S_trim := (primaryPrimitiveSet M₁).filter (fun w =>
    M₁ ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ M₂' ∧ Nat.Prime w.norm.natAbs ∧ gModMk d w = gModMk d a)
  let P_ann := (gPrimeBall M₂' \ gPrimeBall (M₁ - 1)).filter (fun p => gModMk d p = gModMk d a)
  -- S_trim ⊆ P_ann, and P_ann \ S_trim consists ONLY of inert primes (¬ Nat.Prime (gnorm p))
  have hStrim_sub : S_trim ⊆ P_ann := fun w hw => by
    rcases Finset.mem_filter.mp hw with ⟨hwP, h1, h2, hpr, hmod⟩
    have hgn : gnorm w = w.norm.natAbs := rfl
    have hwn_nn : 0 ≤ w.norm := by rw [gnorm_eq]; positivity
    have hwn_eq : w.norm = (w.norm.natAbs : ℤ) := (Int.natAbs_of_nonneg hwn_nn).symm
    have hgp : Prime w := prime_of_norm_prime hpr hwn_eq
    refine Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨mem_gPrimeBall.2 ⟨hgp, by omega⟩, fun hlt => ?_⟩, hmod⟩
    have := (mem_gPrimeBall.1 hlt).2; omega
  have hPann_diff : P_ann \ S_trim ⊆ (gPrimeBall M₂').filter (fun p => ¬ Nat.Prime (gnorm p)) := fun p hp => by
    rcases Finset.mem_sdiff.mp hp with ⟨hpP, hpNot⟩
    rcases Finset.mem_filter.mp hpP with ⟨hpSdiff, hmod⟩
    rcases Finset.mem_sdiff.mp hpSdiff with ⟨hp2, hp1⟩
    rcases mem_gPrimeBall.1 hp2 with ⟨hpr, hle2⟩
    refine Finset.mem_filter.2 ⟨hp2, fun hpn => hpNot ?_⟩
    have hgt1 : M₁ - 1 < gnorm p := by
      by_contra hle; push Not at hle; exact hp1 (mem_gPrimeBall.2 ⟨hpr, hle⟩)
    have hpri : Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.IsPrimary p :=
      isPrimary_of_gModMk_eq h4d ha_pri hmod
    have hprim : IsPrimitive p := isPrimitive_of_squarefree_norm hpn.squarefree
    have hpn_nn : 0 ≤ p.norm := by rw [gnorm_eq]; positivity
    have hpn_eq : p.norm = (gnorm p : ℤ) := (Int.natAbs_of_nonneg hpn_nn).symm
    refine Finset.mem_filter.2 ⟨mem_primaryPrimitiveSet_iff.2 ⟨by omega, by omega, hpri, hprim⟩,
      by omega, by omega, hpn, hmod⟩
  -- S_full \ S_trim has norm in {2*M₁ - 1, 2*M₁}, at most 2 primes, each ≤ 2 primary representations → ≤ 4 elements!
  have hSfull_sub : S_trim ⊆ S_full := fun w hw => by
    rcases Finset.mem_filter.mp hw with ⟨hwP, h1, h2, hpr, hmod⟩
    exact Finset.mem_filter.2 ⟨hwP, h1, h2.trans (min_le_left _ _), hpr, hmod⟩
  have hSfull_diff_card : (S_full \ S_trim).card ≤ 8 := by
    have hsub : S_full \ S_trim ⊆
        (Finset.Icc (2 * M₁ - 1) (2 * M₁)).biUnion
          (fun n => (primaryPrimitiveSet M₁).filter (fun w => w.norm.natAbs = n ∧ Nat.Prime n)) := fun w hw => by
      rcases Finset.mem_sdiff.mp hw with ⟨h1, h2⟩
      rcases Finset.mem_filter.mp h1 with ⟨hwP, hge, hle, hpr, hmod⟩
      have hgt : M₂' < w.norm.natAbs := by
        by_contra hle'; push Not at hle'
        exact h2 (Finset.mem_filter.2 ⟨hwP, hge, hle', hpr, hmod⟩)
      refine Finset.mem_biUnion.2 ⟨w.norm.natAbs, Finset.mem_Icc.2 ⟨by omega, by omega⟩,
        Finset.mem_filter.2 ⟨hwP, rfl, hpr⟩⟩
    calc (S_full \ S_trim).card
        ≤ ∑ n ∈ Finset.Icc (2 * M₁ - 1) (2 * M₁),
            ((primaryPrimitiveSet M₁).filter (fun w => w.norm.natAbs = n ∧ Nat.Prime n)).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _n ∈ Finset.Icc (2 * M₁ - 1) (2 * M₁), 4 := by
          refine Finset.sum_le_sum fun n hn => ?_
          by_cases hpr : Nat.Prime n
          · have hodd : Odd n := hpr.odd_of_ne_two (by rcases Finset.mem_Icc.1 hn with ⟨h1, _⟩; omega)
            have hsub' : (primaryPrimitiveSet M₁).filter (fun w => w.norm.natAbs = n ∧ Nat.Prime n) ⊆
                (primaryPrimitiveSet n).filter (fun w => w.norm.natAbs = n) := fun w hw => by
              rcases Finset.mem_filter.mp hw with ⟨hwP, hwn, _⟩
              have hpp := mem_primaryPrimitiveSet_iff.mp hwP
              have hnn : 0 ≤ w.norm := by rw [gnorm_eq]; positivity
              have hweq : w.norm = (n : ℤ) := by rw [← hwn]; exact (Int.natAbs_of_nonneg hnn).symm
              exact Finset.mem_filter.2 ⟨mem_primaryPrimitiveSet_iff.2 ⟨by omega, by omega, hpp.2.2.1, hpp.2.2.2⟩, hwn⟩
            calc ((primaryPrimitiveSet M₁).filter (fun w => w.norm.natAbs = n ∧ Nat.Prime n)).card
                ≤ ((primaryPrimitiveSet n).filter (fun w => w.norm.natAbs = n)).card := Finset.card_le_card hsub'
              _ = rhoCM n := card_primary_norm_eq_rhoCM hodd hpr.squarefree
              _ ≤ 4 := by rw [rhoCM_prime hpr]; split_ifs <;> omega
          · have : (primaryPrimitiveSet M₁).filter (fun w => w.norm.natAbs = n ∧ Nat.Prime n) = ∅ := by
              ext w; simp [hpr]
            rw [this, Finset.card_empty]; omega
      _ = (Finset.Icc (2 * M₁ - 1) (2 * M₁)).card * 4 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 8 := by rw [Nat.card_Icc]; omega
  -- Compare ∑_{S_full} gAngleCharM m against ∑_{P_ann} gAngleCharM m
  have hdiff_SP : ‖(∑ w ∈ S_full, gAngleCharM m w) - (∑ p ∈ P_ann, gAngleCharM m p)‖ ≤
      (4 * (Nat.sqrt M₂' + 1 : ℕ) : ℝ) + 8 := by
    have h1 : (∑ w ∈ S_full, gAngleCharM m w) - (∑ w ∈ S_trim, gAngleCharM m w) =
        ∑ w ∈ S_full \ S_trim, gAngleCharM m w := (Finset.sum_sdiff_eq_sub hSfull_sub).symm
    have h2 : (∑ p ∈ P_ann, gAngleCharM m p) - (∑ w ∈ S_trim, gAngleCharM m w) =
        ∑ p ∈ P_ann \ S_trim, gAngleCharM m p := (Finset.sum_sdiff_eq_sub hStrim_sub).symm
    have heq : (∑ w ∈ S_full, gAngleCharM m w) - (∑ p ∈ P_ann, gAngleCharM m p) =
        (∑ w ∈ S_full \ S_trim, gAngleCharM m w) - (∑ p ∈ P_ann \ S_trim, gAngleCharM m p) := by
      linear_combination h1 - h2
    rw [heq]
    have hb1 : ‖∑ w ∈ S_full \ S_trim, gAngleCharM m w‖ ≤ 8 :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun w _ => norm_gAngleCharM_le_one m w).trans
        (by simp; exact_mod_cast hSfull_diff_card))
    have hb2 : ‖∑ p ∈ P_ann \ S_trim, gAngleCharM m p‖ ≤ (4 * (Nat.sqrt M₂' + 1 : ℕ) : ℝ) := by
      calc ‖∑ p ∈ P_ann \ S_trim, gAngleCharM m p‖
          ≤ ∑ _p ∈ P_ann \ S_trim, (1 : ℝ) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => norm_gAngleCharM_le_one m p)
        _ = ((P_ann \ S_trim).card : ℝ) := by simp
        _ ≤ (((gPrimeBall M₂').filter (fun p => ¬ Nat.Prime (gnorm p))).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hPann_diff
        _ ≤ (4 * (Nat.sqrt M₂' + 1 : ℕ) : ℝ) := by exact_mod_cast card_gPrimeBall_not_prime_norm_le M₂'
    exact (norm_sub_le _ _).trans (by linarith)
  have hsw_d := hsw (M₁ - 1) M₂' hM₁1 hM₂'_ge hM₂'_le d hd hd_le a hacop m hm_le
  by_cases hm0 : m = 0
  · subst hm0
    rw [ite_eq_left rfl] at hsw_d ⊢
    -- Eliminate Li via d = 1 comparison!
    have h1_ne : (1 : GaussianInt) ≠ 0 := one_ne_zero
    have h1_gn : (gnorm (1 : GaussianInt) : ℝ) ≤ (Real.log ((M₁ - 1 : ℕ) : ℝ)) ^ B := by
      have hgn1 : gnorm (1 : GaussianInt) = 1 := by unfold gnorm; simp
      rw [hgn1, Nat.cast_one]
      -- Wait: if M₁ - 1 = 2, log 2 < 1! Instead handle log(M₁ - 1) < 1 via trivial bound, or only use d=1 when 1 ≤ log(M₁ - 1)!
      -- Actually if log(M₁ - 1) < 1, then M₁ ≤ 3 (since e < 3), and we already have M₁ ≥ 3! Wait: for M₁ = 3, M₁ - 1 = 2, log 2 < 1!
      -- Even simpler: gnorm d ≥ 16 since ⟨4, 0⟩ ∣ d! So (1 : ℝ) ≤ gnorm d ≤ (log(M₁ - 1))^B ALWAYS!
      have hd1 : (1 : ℝ) ≤ (gnorm d : ℝ) := by exact_mod_cast (gnorm_pos_iff d).2 hd
      exact hd1.trans hd_le
    have hsw_1 := hsw (M₁ - 1) M₂' hM₁1 hM₂'_ge hM₂'_le 1 h1_ne h1_gn 1 isCoprime_one_left 0
      (by simp; exact Real.rpow_nonneg hlog_pos.le _)
    rw [ite_eq_left rfl, gPhi_one, Nat.cast_one, div_one] at hsw_1
    -- Relate ∑_{p ∈ gPrimeBall M₂' \ gPrimeBall (M₁ - 1)} 1 to 4 * ∑_{n ∈ Icc M₁ M₂' prime} rhoCM n
    have hP1_eq : (∑ p ∈ (gPrimeBall M₂' \ gPrimeBall (M₁ - 1)).filter (fun p => gModMk 1 p = gModMk 1 1),
        gAngleCharM 0 p) = (((gPrimeBall M₂' \ gPrimeBall (M₁ - 1)).card : ℝ) : ℂ) := by
      have hfilt : (gPrimeBall M₂' \ gPrimeBall (M₁ - 1)).filter (fun p => gModMk 1 p = gModMk 1 1) =
          gPrimeBall M₂' \ gPrimeBall (M₁ - 1) := by
        ext p; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro _; exact gModMk_eq_iff.2 (one_dvd _)
      rw [hfilt]
      have h1 : ∀ p ∈ gPrimeBall M₂' \ gPrimeBall (M₁ - 1), gAngleCharM 0 p = 1 := fun p hp =>
        gAngleCharM_zero_freq (mem_gPrimeBall.1 (Finset.mem_sdiff.1 hp).1).1.ne_zero
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, Complex.ofReal_natCast]
    -- Split gPrimeBall M₂' \ gPrimeBall (M₁ - 1) into split primes (4 * ∑_{n ∈ Icc M₁ M₂' prime} rhoCM n) + inert primes
    let P_split := (gPrimeBall M₂' \ gPrimeBall (M₁ - 1)).filter (fun p => Nat.Prime (gnorm p))
    have hPsplit_card : P_split.card = 4 * ∑ n ∈ (Finset.Icc M₁ M₂').filter Nat.Prime, rhoCM n := by
      have hfib : P_split.card = ∑ n ∈ (Finset.Icc M₁ M₂').filter Nat.Prime,
          (P_split.filter (fun p => gnorm p = n)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext p
          simp only [Finset.mem_biUnion, Finset.mem_filter, P_split, Finset.mem_sdiff, mem_gPrimeBall, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨⟨hpr, hle2⟩, hnot1⟩, hpn⟩
            have hgt1 : M₁ - 1 < gnorm p := by by_contra h; push Not at h; exact hnot1 ⟨hpr, h⟩
            exact ⟨gnorm p, ⟨⟨by omega, hle2⟩, hpn⟩, ⟨⟨⟨⟨hpr, hle2⟩, hnot1⟩, hpn⟩, rfl⟩⟩
          · rintro ⟨n, _, hp, _⟩; exact hp
        · intro n1 _ n2 _ hne; exact Finset.disjoint_left.2 fun p h1 h2 =>
            hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
      rw [hfib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rcases Finset.mem_filter.1 hn with ⟨hnI, hpr⟩
      rcases Finset.mem_Icc.1 hnI with ⟨h1, h2⟩
      have hodd : Odd n := hpr.odd_of_ne_two (by omega)
      -- Bijection: gUnits ×ˢ (primaryPrimitiveSet n).filter (norm = n) → P_split.filter (gnorm = n)
      rw [← card_primary_norm_eq_rhoCM hodd hpr.squarefree]
      have hbij : (P_split.filter (fun p => gnorm p = n)).card =
          (gUnits ×ˢ ((primaryPrimitiveSet n).filter (fun w => w.norm.natAbs = n))).card := by
        symm
        refine Finset.card_bij (fun uw _ => uw.1 * uw.2) ?_ ?_ ?_
        · intro uw huw
          rcases Finset.mem_product.1 huw with ⟨hu, hw⟩
          rcases Finset.mem_filter.1 hw with ⟨hwP, hwn⟩
          have hu' : IsUnit uw.1 := (mem_gUnits_iff uw.1).1 hu
          have hgn_u : gnorm uw.1 = 1 := (isUnit_iff_gnorm_eq_one uw.1).1 hu'
          have hgn_mul : gnorm (uw.1 * uw.2) = n := by rw [gnorm_mul, hgn_u, one_mul]; exact hwn
          have hnn : 0 ≤ uw.2.norm := by rw [gnorm_eq]; positivity
          have hpr_w : Prime uw.2 := prime_of_norm_prime hpr (by rw [← hwn]; exact (Int.natAbs_of_nonneg hnn).symm)
          have hpr_uw : Prime (uw.1 * uw.2) := (associated_unit_mul_left uw.2 uw.1 hu').prime_iff.2 hpr_w
          refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_sdiff.2
            ⟨mem_gPrimeBall.2 ⟨hpr_uw, by omega⟩, fun hlt => by have := (mem_gPrimeBall.1 hlt).2; omega⟩,
            by rwa [hgn_mul]⟩, hgn_mul⟩
        · intro uw1 h1' uw2 h2' heq
          rcases Finset.mem_product.1 h1' with ⟨hu1, hw1⟩
          rcases Finset.mem_product.1 h2' with ⟨hu2, hw2⟩
          have hu1' : IsUnit uw1.1 := (mem_gUnits_iff uw1.1).1 hu1
          have hu2' : IsUnit uw2.1 := (mem_gUnits_iff uw2.1).1 hu2
          have hp1 := (mem_primaryPrimitiveSet_iff.1 (Finset.mem_filter.1 hw1).1).2.2.1
          have hp2 := (mem_primaryPrimitiveSet_iff.1 (Finset.mem_filter.1 hw2).1).2.2.1
          have hass : Associated uw1.2 uw2.2 :=
            (associated_unit_mul_left uw1.2 uw1.1 hu1').symm.trans (heq ▸ associated_unit_mul_left uw2.2 uw2.1 hu2')
          have hw_eq : uw1.2 = uw2.2 := eq_of_associated_primary hp1 hp2 hass
          have hw_ne : uw2.2 ≠ 0 := by
            intro h0; have := (Finset.mem_filter.1 hw2).2; rw [h0] at this; simp at this; omega
          have hu_eq : uw1.1 = uw2.1 := mul_right_cancel₀ hw_ne (hw_eq ▸ heq)
          exact Prod.ext hu_eq hw_eq
        · intro p hp
          rcases Finset.mem_filter.1 hp with ⟨hpS, hgn⟩
          have hpn_nn : 0 ≤ p.norm := by rw [gnorm_eq]; positivity
          have hpn_eq : p.norm = (n : ℤ) := by rw [← hgn]; exact (Int.natAbs_of_nonneg hpn_nn).symm
          have hodd_p : Odd p.norm := by rw [hpn_eq]; exact_mod_cast hodd
          obtain ⟨u, ⟨hu_n, hp_pri⟩, _⟩ := exists_unique_primary_associate hodd_p
          have hu_unit : IsUnit u := (isUnit_iff_norm_eq_one u).2 hu_n
          have hinv_unit : IsUnit (star u) := (isUnit_iff_norm_eq_one (star u)).2 (by rw [norm_star_eq, hu_n])
          let w := u * p
          have hwn : w.norm = (n : ℤ) := by dsimp [w]; rw [Zsqrtd.norm_mul, hu_n, one_mul, hpn_eq]
          have hwn_nat : w.norm.natAbs = n := by rw [hwn]; exact Int.natAbs_natCast n
          have hw_prim : IsPrimitive w := isPrimitive_of_squarefree_norm (hwn_nat.symm ▸ hpr.squarefree)
          refine ⟨(star u, w), Finset.mem_product.2 ⟨(mem_gUnits_iff (star u)).2 hinv_unit,
            Finset.mem_filter.2 ⟨mem_primaryPrimitiveSet_iff.2 ⟨by dsimp; rw [hwn], by dsimp; rw [hwn]; omega, hp_pri, hw_prim⟩, hwn_nat⟩⟩, ?_⟩
          dsimp [w]; rw [← mul_assoc, mul_comm (star u) u, mul_star_eq_norm, hu_n]; simp
      rw [hbij, Finset.card_product, card_gUnits]
    -- Inert primes in gPrimeBall M₂' \ gPrimeBall (M₁ - 1)
    have hP1_diff : |((gPrimeBall M₂' \ gPrimeBall (M₁ - 1)).card : ℝ) -
        4 * ∑ n ∈ (Finset.Icc M₁ M₂').filter Nat.Prime, (rhoCM n : ℝ)| ≤ (4 * (Nat.sqrt M₂' + 1 : ℕ) : ℝ) := by
      have hcard_eq : (gPrimeBall M₂' \ gPrimeBall (M₁ - 1)).card =
          P_split.card + ((gPrimeBall M₂' \ gPrimeBall (M₁ - 1)).filter (fun p => ¬ Nat.Prime (gnorm p))).card :=
        (Finset.card_filter_add_card_filter_not _).symm
      have hcast : ((gPrimeBall M₂' \ gPrimeBall (M₁ - 1)).card : ℝ) -
          4 * ∑ n ∈ (Finset.Icc M₁ M₂').filter Nat.Prime, (rhoCM n : ℝ) =
          (((gPrimeBall M₂' \ gPrimeBall (M₁ - 1)).filter (fun p => ¬ Nat.Prime (gnorm p))).card : ℝ) := by
        rw [hcard_eq, hPsplit_card, Nat.cast_add, Nat.cast_mul, Nat.cast_sum]; push_cast; ring
      rw [hcast, abs_of_nonneg (Nat.cast_nonneg _)]
      have hsub : (gPrimeBall M₂' \ gPrimeBall (M₁ - 1)).filter (fun p => ¬ Nat.Prime (gnorm p)) ⊆
          (gPrimeBall M₂').filter (fun p => ¬ Nat.Prime (gnorm p)) :=
        Finset.filter_subset_filter _ Finset.sdiff_subset
      exact (Nat.cast_le.2 (Finset.card_le_card hsub)).trans (by exact_mod_cast card_gPrimeBall_not_prime_norm_le M₂')
    -- Trimmed prime sum difference on {2*M₁ - 1, 2*M₁}: ≤ 4
    have hrho_trim_diff : |(∑ n ∈ (Finset.Icc M₁ M₂).filter Nat.Prime, (rhoCM n : ℝ)) -
        (∑ n ∈ (Finset.Icc M₁ M₂').filter Nat.Prime, (rhoCM n : ℝ))| ≤ 4 := by
      have hsub : (Finset.Icc M₁ M₂').filter Nat.Prime ⊆ (Finset.Icc M₁ M₂).filter Nat.Prime :=
        Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (min_le_left _ _))
      rw [← Finset.sum_sdiff_eq_sub hsub, abs_of_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)]
      have hsdiff : ((Finset.Icc M₁ M₂).filter Nat.Prime) \ ((Finset.Icc M₁ M₂').filter Nat.Prime) ⊆
          Finset.Icc (2 * M₁ - 1) (2 * M₁) := fun n hn => by
        rcases Finset.mem_sdiff.1 hn with ⟨h1, h2⟩
        rcases Finset.mem_filter.1 h1 with ⟨hI, hpr⟩
        rcases Finset.mem_Icc.1 hI with ⟨hlo, hhi⟩
        have hgt : M₂' < n := by by_contra h; push Not at h; exact h2 (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hlo, h⟩, hpr⟩)
        exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
      calc ∑ n ∈ ((Finset.Icc M₁ M₂).filter Nat.Prime) \ ((Finset.Icc M₁ M₂').filter Nat.Prime), (rhoCM n : ℝ)
          ≤ ∑ _n ∈ ((Finset.Icc M₁ M₂).filter Nat.Prime) \ ((Finset.Icc M₁ M₂').filter Nat.Prime), (2 : ℝ) := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [rhoCM_prime (Finset.mem_filter.1 (Finset.mem_sdiff.1 hn).1).2]; split_ifs <;> norm_num
        _ = ((((Finset.Icc M₁ M₂).filter Nat.Prime) \ ((Finset.Icc M₁ M₂').filter Nat.Prime)).card : ℝ) * 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((Finset.Icc (2 * M₁ - 1) (2 * M₁)).card : ℝ) * 2 :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card hsdiff)) (by norm_num)
        _ = 4 := by rw [Nat.card_Icc, show 2 * M₁ + 1 - (2 * M₁ - 1) = 2 by omega]; norm_num
    -- Combine everything with gPhi d ≥ 1!
    have hphi_ge1 : (1 : ℝ) ≤ (gPhi d : ℝ) := by exact_mod_cast gPhi_pos hd
    have hphi_pos : (0 : ℝ) < (gPhi d : ℝ) := by linarith
    have hLi_diff : ‖((4 / (gPhi d : ℝ) * ∑ n ∈ Finset.Ioc (M₁ - 1) M₂', (Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) -
        ((4 / (gPhi d : ℝ) * ∑ n ∈ (Finset.Icc M₁ M₂).filter Nat.Prime, (rhoCM n : ℝ) : ℝ) : ℂ)‖ ≤
        C1 * (M₁ : ℝ) / (Real.log ((M₁ - 1 : ℕ) : ℝ)) ^ A + (4 * (Nat.sqrt M₂' + 1 : ℕ) : ℝ) + 16 := by
      have hsw1_R : |((gPrimeBall M₂' \ gPrimeBall (M₁ - 1)).card : ℝ) -
          4 * ∑ n ∈ Finset.Ioc (M₁ - 1) M₂', (Real.log (n : ℝ))⁻¹| ≤
          C1 * ((M₁ - 1 : ℕ) : ℝ) / (Real.log ((M₁ - 1 : ℕ) : ℝ)) ^ A := by
        rw [hP1_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hsw_1; exact hsw_1
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hfac : 4 / (gPhi d : ℝ) * ∑ n ∈ Finset.Ioc (M₁ - 1) M₂', (Real.log (n : ℝ))⁻¹ -
          4 / (gPhi d : ℝ) * ∑ n ∈ (Finset.Icc M₁ M₂).filter Nat.Prime, (rhoCM n : ℝ) =
          (1 / (gPhi d : ℝ)) * (
            (4 * ∑ n ∈ Finset.Ioc (M₁ - 1) M₂', (Real.log (n : ℝ))⁻¹ - ((gPrimeBall M₂' \ gPrimeBall (M₁ - 1)).card : ℝ)) +
            (((gPrimeBall M₂' \ gPrimeBall (M₁ - 1)).card : ℝ) - 4 * ∑ n ∈ (Finset.Icc M₁ M₂').filter Nat.Prime, (rhoCM n : ℝ)) +
            4 * ((∑ n ∈ (Finset.Icc M₁ M₂').filter Nat.Prime, (rhoCM n : ℝ)) -
              ∑ n ∈ (Finset.Icc M₁ M₂).filter Nat.Prime, (rhoCM n : ℝ))) := by
        field_simp [hphi_pos.ne']; ring
      rw [hfac, abs_mul, abs_of_pos (one_div_pos.2 hphi_pos)]
      have hinv1 : (1 : ℝ) / (gPhi d : ℝ) ≤ 1 := div_le_one_of_le₀ hphi_ge1 hphi_pos.le
      have hinner : |(4 * ∑ n ∈ Finset.Ioc (M₁ - 1) M₂', (Real.log (n : ℝ))⁻¹ - ((gPrimeBall M₂' \ gPrimeBall (M₁ - 1)).card : ℝ)) +
            (((gPrimeBall M₂' \ gPrimeBall (M₁ - 1)).card : ℝ) - 4 * ∑ n ∈ (Finset.Icc M₁ M₂').filter Nat.Prime, (rhoCM n : ℝ)) +
            4 * ((∑ n ∈ (Finset.Icc M₁ M₂').filter Nat.Prime, (rhoCM n : ℝ)) -
              ∑ n ∈ (Finset.Icc M₁ M₂).filter Nat.Prime, (rhoCM n : ℝ))| ≤
          C1 * (M₁ : ℝ) / (Real.log ((M₁ - 1 : ℕ) : ℝ)) ^ A + (4 * (Nat.sqrt M₂' + 1 : ℕ) : ℝ) + 16 := by
        have h1 : |4 * ∑ n ∈ Finset.Ioc (M₁ - 1) M₂', (Real.log (n : ℝ))⁻¹ - ((gPrimeBall M₂' \ gPrimeBall (M₁ - 1)).card : ℝ)| ≤
            C1 * (M₁ : ℝ) / (Real.log ((M₁ - 1 : ℕ) : ℝ)) ^ A := by
          rw [abs_sub_comm]
          exact hsw1_R.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM₁1_le hC1.le) (Real.rpow_nonneg hlog_pos.le _))
        have h3 : |4 * ((∑ n ∈ (Finset.Icc M₁ M₂').filter Nat.Prime, (rhoCM n : ℝ)) -
            ∑ n ∈ (Finset.Icc M₁ M₂).filter Nat.Prime, (rhoCM n : ℝ))| ≤ 16 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_sub_comm]; linarith
        exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
      exact (mul_le_of_le_one_left (abs_nonneg _) hinv1).trans hinner
    have hsw_d' : ‖(∑ p ∈ P_ann, gAngleCharM 0 p) -
        ((4 / (gPhi d : ℝ) * ∑ n ∈ Finset.Ioc (M₁ - 1) M₂', (Real.log (n : ℝ))⁻¹ : ℝ) : ℂ)‖ ≤
        C1 * (M₁ : ℝ) / (Real.log ((M₁ - 1 : ℕ) : ℝ)) ^ A :=
      hsw_d.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM₁1_le hC1.le) (Real.rpow_nonneg hlog_pos.le _))
    have htri : ‖(∑ w ∈ S_full, gAngleCharM 0 w) -
          ((4 / (gPhi d : ℝ) * ∑ n ∈ (Finset.Icc M₁ M₂).filter Nat.Prime, (rhoCM n : ℝ) : ℝ) : ℂ)‖ ≤
        ‖(∑ w ∈ S_full, gAngleCharM 0 w) - (∑ p ∈ P_ann, gAngleCharM 0 p)‖ +
        ‖(∑ p ∈ P_ann, gAngleCharM 0 p) -
          ((4 / (gPhi d : ℝ) * ∑ n ∈ Finset.Ioc (M₁ - 1) M₂', (Real.log (n : ℝ))⁻¹ : ℝ) : ℂ)‖ +
        ‖((4 / (gPhi d : ℝ) * ∑ n ∈ Finset.Ioc (M₁ - 1) M₂', (Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) -
          ((4 / (gPhi d : ℝ) * ∑ n ∈ (Finset.Icc M₁ M₂).filter Nat.Prime, (rhoCM n : ℝ) : ℝ) : ℂ)‖ := by
      have h1 := norm_add_le
        ((∑ w ∈ S_full, gAngleCharM 0 w) - (∑ p ∈ P_ann, gAngleCharM 0 p))
        ((∑ p ∈ P_ann, gAngleCharM 0 p) - ((4 / (gPhi d : ℝ) * ∑ n ∈ (Finset.Icc M₁ M₂).filter Nat.Prime, (rhoCM n : ℝ) : ℝ) : ℂ))
      rw [sub_add_sub_cancel] at h1
      have h2 := norm_add_le
        ((∑ p ∈ P_ann, gAngleCharM 0 p) - ((4 / (gPhi d : ℝ) * ∑ n ∈ Finset.Ioc (M₁ - 1) M₂', (Real.log (n : ℝ))⁻¹ : ℝ) : ℂ))
        (((4 / (gPhi d : ℝ) * ∑ n ∈ Finset.Ioc (M₁ - 1) M₂', (Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) -
          ((4 / (gPhi d : ℝ) * ∑ n ∈ (Finset.Icc M₁ M₂).filter Nat.Prime, (rhoCM n : ℝ) : ℝ) : ℂ))
      rw [sub_add_sub_cancel] at h2
      linarith
    have htail := htail_bd M₂' (by omega)
    have hpos_t : 0 ≤ C1 * (M₁ : ℝ) / (Real.log ((M₁ - 1 : ℕ) : ℝ)) ^ A := by positivity
    have hpos_r : 0 ≤ Crt * (M₁ : ℝ) / (Real.log ((M₁ - 1 : ℕ) : ℝ)) ^ A := by dsimp [Crt]; positivity
    have hadd_eq : (8 * C1 + Crt) * (M₁ : ℝ) / (Real.log ((M₁ - 1 : ℕ) : ℝ)) ^ A =
        8 * (C1 * (M₁ : ℝ) / (Real.log ((M₁ - 1 : ℕ) : ℝ)) ^ A) +
        Crt * (M₁ : ℝ) / (Real.log ((M₁ - 1 : ℕ) : ℝ)) ^ A := by ring
    rw [hadd_eq]
    have hsq_nn : (0 : ℝ) ≤ ((Nat.sqrt M₂' + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have htail2 : (4 * (Nat.sqrt M₂' + 1 : ℕ) : ℝ) + 8 + ((4 * (Nat.sqrt M₂' + 1 : ℕ) : ℝ) + 16) ≤
        (16 * (Nat.sqrt M₂' + 1 : ℕ) : ℝ) + 40 := by push_cast; linarith
    have hCrt_half : (Crt / 2) * (M₁ : ℝ) / (Real.log ((M₁ - 1 : ℕ) : ℝ)) ^ A ≤
        Crt * (M₁ : ℝ) / (Real.log ((M₁ - 1 : ℕ) : ℝ)) ^ A := by
      have : (Crt / 2) * (M₁ : ℝ) / (Real.log ((M₁ - 1 : ℕ) : ℝ)) ^ A =
          (Crt * (M₁ : ℝ) / (Real.log ((M₁ - 1 : ℕ) : ℝ)) ^ A) / 2 := by ring
      linarith
    linarith
  · rw [ite_eq_right hm0, sub_zero] at hsw_d ⊢
    have htri := norm_add_le ((∑ w ∈ S_full, gAngleCharM m w) - (∑ p ∈ P_ann, gAngleCharM m p))
      (∑ p ∈ P_ann, gAngleCharM m p)
    rw [sub_add_cancel] at htri
    have hsw_d' : ‖∑ p ∈ P_ann, gAngleCharM m p‖ ≤ C1 * (M₁ : ℝ) / (Real.log ((M₁ - 1 : ℕ) : ℝ)) ^ A :=
      hsw_d.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM₁1_le hC1.le) (Real.rpow_nonneg hlog_pos.le _))
    have htail := htail_bd M₂' (by omega)
    have hpos_t : 0 ≤ C1 * (M₁ : ℝ) / (Real.log ((M₁ - 1 : ℕ) : ℝ)) ^ A := by positivity
    have hpos_r : 0 ≤ Crt * (M₁ : ℝ) / (Real.log ((M₁ - 1 : ℕ) : ℝ)) ^ A := by dsimp [Crt]; positivity
    have hadd_eq : (8 * C1 + Crt) * (M₁ : ℝ) / (Real.log ((M₁ - 1 : ℕ) : ℝ)) ^ A =
        8 * (C1 * (M₁ : ℝ) / (Real.log ((M₁ - 1 : ℕ) : ℝ)) ^ A) +
        Crt * (M₁ : ℝ) / (Real.log ((M₁ - 1 : ℕ) : ℝ)) ^ A := by ring
    rw [hadd_eq]
    have htail2 : (4 * (Nat.sqrt M₂' + 1 : ℕ) : ℝ) + 8 ≤ (16 * (Nat.sqrt M₂' + 1 : ℕ) : ℝ) + 40 := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) (Nat.sqrt M₂')]
    have hCrt_half : (Crt / 2) * (M₁ : ℝ) / (Real.log ((M₁ - 1 : ℕ) : ℝ)) ^ A ≤
        Crt * (M₁ : ℝ) / (Real.log ((M₁ - 1 : ℕ) : ℝ)) ^ A := by
      have : (Crt / 2) * (M₁ : ℝ) / (Real.log ((M₁ - 1 : ℕ) : ℝ)) ^ A =
          (Crt * (M₁ : ℝ) / (Real.log ((M₁ - 1 : ℕ) : ℝ)) ^ A) / 2 := by ring
      linarith
    linarith

/-- Elementary upper bound `∑_{n ∈ Icc 1 N} rhoCM n / n ≤ 14000 * (log N + 1)` via `sum_rhoCM_asymptotic`. -/
lemma sum_rhoCM_div_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (rhoCM n : ℝ) / (n : ℝ) ≤ 14000 * (Real.log (N : ℝ) + 1) := by
  let S : ℕ → ℝ := fun k => ∑ n ∈ Finset.Icc 1 k, (rhoCM n : ℝ)
  have hS_le : ∀ k : ℕ, 1 ≤ k → S k ≤ 7000 * (k : ℝ) := fun k hk => by
    have ha := sum_rhoCM_asymptotic hk
    have hC2 := C2Const_bounds.2
    have h34 : ((k : ℝ) ^ ((3 : ℝ) / 4)) ≤ (k : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (k : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk) (by norm_num)
    have h1 := (abs_le.1 ha).2
    dsimp [S]; nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
  have habel : ∑ n ∈ Finset.Icc 1 N, (rhoCM n : ℝ) / (n : ℝ) =
      S N / (N : ℝ) + ∑ k ∈ Finset.Icc 1 (N - 1), S k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
    induction N with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp [S, rhoCM_one]
      · have hm1 : 1 ≤ m := by omega
        have hIcc1 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hIcc2 : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc1, Finset.sum_insert (by simp), ih hm1]
        have hSm1 : S (m + 1) = S m + (rhoCM (m + 1) : ℝ) := by
          dsimp [S]; rw [hIcc1, Finset.sum_insert (by simp)]; ring
        rw [show m + 1 - 1 = m by omega, hIcc2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hSm1]
        have hm_ne : ((m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
        have hm1_ne : (((m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
        field_simp [hm_ne, hm1_ne]; ring
  rw [habel]
  have h1 : S N / (N : ℝ) ≤ 7000 := by
    rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < N))]
    exact hS_le N hN
  have h2 : ∑ k ∈ Finset.Icc 1 (N - 1), S k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) ≤
      7000 * (Real.log (N : ℝ) + 1) := by
    calc _ ≤ ∑ k ∈ Finset.Icc 1 (N - 1), 7000 * (1 / (k : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
          have hkp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have hdiff : 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 / ((k : ℝ) * (k : ℝ)) := by
            have hk1p : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
            rw [div_sub_div _ _ hkp.ne' hk1p.ne', one_mul, mul_one,
              show ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 by push_cast; ring]
            exact one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith)
          calc S k * (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ))
              ≤ (7000 * (k : ℝ)) * (1 / ((k : ℝ) * (k : ℝ))) :=
                mul_le_mul (hS_le k hk1) hdiff (sub_nonneg.2 (one_div_le_one_div_of_le hkp (by push_cast; linarith))) (by positivity)
            _ = 7000 * (1 / (k : ℝ)) := by field_simp [hkp.ne']
      _ = 7000 * ∑ k ∈ Finset.Icc 1 (N - 1), (1 : ℝ) / (k : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 7000 * ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le N 1)) (fun _ _ _ => by positivity)) (by norm_num)
      _ ≤ 7000 * (Real.log (N : ℝ) + 1) := mul_le_mul_of_nonneg_left (harmonic_sum_le_log_add_one hN) (by norm_num)
  linarith [Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ (N : ℝ))]

set_option maxHeartbeats 600000 in
/-- **Unified Short-Interval Angular-AP Siegel–Walfisz for ANY `TypeIIAlphaSpec X M α`**
(covers both Case P prime intervals and Case C prime × composite products). -/
theorem typeIIAlphaSpec_ap_angle_sw (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ (X₀ : ℕ) (C : ℝ), 100000 ≤ X₀ ∧ 0 < C ∧ ∀ X : ℕ, X₀ ≤ X →
      let z₁ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 200))
      ∀ (M : ℕ) (α : ℕ → ℝ),
        Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4)) ≤ M → M ≤ X →
        TypeIIAlphaSpec X M α →
        ∀ (L₁ L₂ : ℕ), M ≤ L₁ → L₁ ≤ L₂ → L₂ ≤ 2 * M →
        ∀ (d : GaussianInt), d ≠ 0 → (⟨4, 0⟩ : GaussianInt) ∣ d →
          (gnorm d : ℝ) ≤ (Real.log (X : ℝ)) ^ B →
          (∀ p : ℕ, Nat.Prime p → Odd p → p ∣ gnorm d → p < z₁) →
          ∀ a : GaussianInt, Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.IsPrimary a →
            IsCoprime a d →
            ∀ m : ℤ, (m.natAbs : ℝ) ≤ (Real.log (X : ℝ)) ^ B →
              ‖(∑ w ∈ (primaryPrimitiveSet M).filter (fun w =>
                  L₁ ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ L₂ ∧ gModMk d w = gModMk d a),
                  (α w.norm.natAbs : ℂ) * gAngleCharM m w) -
                (if m = 0 then (((4 / (gPhi d : ℝ)) *
                  ∑ n ∈ Finset.Icc L₁ L₂, α n * (rhoCM n : ℝ) : ℝ) : ℂ) else 0)‖ ≤
                C * (M : ℝ) / (Real.log (X : ℝ)) ^ A := by
  let A' : ℝ := A + 2
  let B' : ℝ := B + 1
  obtain ⟨C0, hC0, hsw⟩ := primary_primeInterval_ap_angle_sw A' B' (by dsimp [A']; linarith) (by dsimp [B']; linarith)
  -- Choose X₀ large enough that z₁ ≥ 100, log(z₁ - 1) ≥ (1/250) * log X, and (log X)^B ≤ ((1/250) * log X)^B'
  let X₀ : ℕ := max 100000 (Nat.ceil (Real.exp (250 ^ (B' + 1) + 2000)))
  let C : ℝ := 60000 * C0 * (250 : ℝ) ^ A' + 1000
  refine ⟨X₀, C, le_max_left _ _, by dsimp [C]; positivity, fun X hX => ?_⟩
  dsimp only
  set z₁ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 200))
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by have := le_trans (le_max_left 100000 _) hX; omega : 0 < X)
  have hlogX_big : 250 ^ (B' + 1) + 2000 ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp (250 ^ (B' + 1) + 2000) ≤ (X : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 100000 _).trans hX)
    rw [← Real.log_exp (250 ^ (B' + 1) + 2000)]
    exact Real.log_le_log (Real.exp_pos _) h1
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith [show (0 : ℝ) < (250 : ℝ) ^ (B' + 1) by positivity]
  have hz₁_ge : 100 ≤ z₁ := by
    have h1 : Real.exp 2000 ≤ (X : ℝ) := by
      have h2000 : (2000 : ℝ) ≤ Real.log (X : ℝ) := by linarith [show (0 : ℝ) < (250 : ℝ) ^ (B' + 1) by positivity]
      calc Real.exp 2000 ≤ Real.exp (Real.log (X : ℝ)) := Real.exp_le_exp.2 h2000
        _ = (X : ℝ) := Real.exp_log hX_pos
    have h2 : (100 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 200) := by
      have hexp10 : (100 : ℝ) ≤ Real.exp 10 := by
        have h210 : (100 : ℝ) ≤ (2 : ℝ) ^ 10 := by norm_num
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        calc (100 : ℝ) ≤ (2 : ℝ) ^ 10 := h210
          _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h2e 10
          _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
      have hrp : (Real.exp 2000) ^ ((1 : ℝ) / 200) = Real.exp 10 := by
        rw [← Real.exp_mul]; norm_num
      calc (100 : ℝ) ≤ (Real.exp 2000) ^ ((1 : ℝ) / 200) := hrp ▸ hexp10
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / 200) := Real.rpow_le_rpow (Real.exp_pos _).le h1 (by positivity)
    exact Nat.le_floor h2
  have hlog_z1 : Real.log (X : ℝ) / 250 ≤ Real.log ((z₁ - 1 : ℕ) : ℝ) := by
    have h1 : (X : ℝ) ^ ((1 : ℝ) / 200) / 2 ≤ ((z₁ - 1 : ℕ) : ℝ) := by
      have hfl : (X : ℝ) ^ ((1 : ℝ) / 200) - 1 < (z₁ : ℝ) := by linarith [Nat.lt_floor_add_one ((X : ℝ) ^ ((1 : ℝ) / 200))]
      have hcast : ((z₁ - 1 : ℕ) : ℝ) = (z₁ : ℝ) - 1 := Nat.cast_sub (by omega)
      have hz100 : (100 : ℝ) ≤ (z₁ : ℝ) := by exact_mod_cast hz₁_ge
      linarith
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hlog_div : Real.log ((X : ℝ) ^ ((1 : ℝ) / 200) / 2) = Real.log (X : ℝ) / 200 - Real.log 2 := by
      rw [Real.log_div (Real.rpow_pos_of_pos hX_pos _).ne' (by norm_num), Real.log_rpow hX_pos]; ring
    have hle := Real.log_le_log (by positivity) h1
    rw [hlog_div] at hle
    have : 1000 ≤ Real.log (X : ℝ) := by linarith [show (0 : ℝ) < (250 : ℝ) ^ (B' + 1) by positivity]
    linarith
  have hlog_powB : (Real.log (X : ℝ)) ^ B ≤ (Real.log ((z₁ - 1 : ℕ) : ℝ)) ^ B' := by
    have h1 : Real.log (X : ℝ) / 250 ≥ 1 := by
      have : 1000 ≤ Real.log (X : ℝ) := by linarith [show (0 : ℝ) < (250 : ℝ) ^ (B' + 1) by positivity]
      linarith
    have h2 : (Real.log (X : ℝ)) ^ B ≤ (Real.log (X : ℝ) / 250) ^ B' := by
      rw [Real.div_rpow hlogX_pos.le (by norm_num : (0 : ℝ) ≤ 250), le_div_iff₀ (by positivity)]
      rw [show B' = B + 1 by rfl, Real.rpow_add hlogX_pos, Real.rpow_one]
      have h3 : (250 : ℝ) ^ B' ≤ Real.log (X : ℝ) := by
        have hle : (250 : ℝ) ^ B' ≤ (250 : ℝ) ^ (B' + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        linarith
      exact mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hlogX_pos.le B)
    exact h2.trans (Real.rpow_le_rpow (by linarith) hlog_z1 (by dsimp [B']; linarith))
  have hlog_powA : ∀ P : ℕ, z₁ ≤ P →
      (1 : ℝ) / (Real.log ((P - 1 : ℕ) : ℝ)) ^ A' ≤ (250 : ℝ) ^ A' / (Real.log (X : ℝ)) ^ A' := fun P hP => by
    have hmono : Real.log (X : ℝ) / 250 ≤ Real.log ((P - 1 : ℕ) : ℝ) :=
      hlog_z1.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < z₁ - 1)) (by exact_mod_cast (by omega : z₁ - 1 ≤ P - 1)))
    have hpow : (Real.log (X : ℝ) / 250) ^ A' ≤ (Real.log ((P - 1 : ℕ) : ℝ)) ^ A' :=
      Real.rpow_le_rpow (by positivity) hmono (by dsimp [A']; linarith)
    rw [Real.div_rpow hlogX_pos.le (by norm_num)] at hpow
    have hpos1 : 0 < (Real.log (X : ℝ)) ^ A' / (250 : ℝ) ^ A' := by positivity
    exact (one_div_le_one_div_of_le hpos1 hpow).trans_eq (by rw [one_div_div])
  intro M α hM_lo hM_hi hα L₁ L₂ hML₁ hL₁₂ hL₂M d hd h4d hd_le hd_pr a ha_pri hacop m hm_le
  have hz₁_le_M : z₁ ≤ M := by
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by linarith [show (1000 : ℝ) ≤ Real.log (X : ℝ) by linarith [show (0 : ℝ) < (250 : ℝ) ^ (B' + 1) by positivity], Real.log_le_sub_one_of_pos hX_pos]
    exact (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 : ℝ) / 200 ≤ (1 : ℝ) / 4))).trans hM_lo
  have hM_ge3 : 3 ≤ M := by omega
  rcases hα with ⟨M_lo, M_hi, hMlo, hMlohi, hMhi, hdef⟩ | ⟨P_lo, P_hi, U_set, hzP, hPP, hU, hmul, hdef⟩
  · -- Case P: α is indicator of primes in [M_lo, M_hi]
    let A₁ := max L₁ M_lo
    let A₂ := min L₂ M_hi
    have hsum_eq : ∑ w ∈ (primaryPrimitiveSet M).filter (fun w =>
          L₁ ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ L₂ ∧ gModMk d w = gModMk d a),
          (α w.norm.natAbs : ℂ) * gAngleCharM m w =
        if A₁ ≤ A₂ then
          ∑ w ∈ (primaryPrimitiveSet A₁).filter (fun w =>
            A₁ ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ A₂ ∧ Nat.Prime w.norm.natAbs ∧ gModMk d w = gModMk d a),
            gAngleCharM m w
        else 0 := by
      by_cases hA12 : A₁ ≤ A₂
      · rw [ite_eq_left hA12]
        have hfilt_eq : ((primaryPrimitiveSet M).filter (fun w =>
              L₁ ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ L₂ ∧ gModMk d w = gModMk d a)).filter
              (fun w => w.norm.natAbs ∈ (Finset.Icc M_lo M_hi).filter Nat.Prime) =
            (primaryPrimitiveSet A₁).filter (fun w =>
              A₁ ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ A₂ ∧ Nat.Prime w.norm.natAbs ∧ gModMk d w = gModMk d a) := by
          ext w
          simp only [Finset.mem_filter, mem_primaryPrimitiveSet_iff, Finset.mem_Icc]
          have hnn : 0 ≤ w.norm := by rw [gnorm_eq]; positivity
          have hwn : (w.norm.natAbs : ℤ) = w.norm := Int.natAbs_of_nonneg hnn
          constructor
          · rintro ⟨⟨⟨_, _, hpri, hprim⟩, h1, h2, hmod⟩, ⟨h3, h4⟩, hpr⟩
            exact ⟨⟨by omega, by omega, hpri, hprim⟩, by omega, by omega, hpr, hmod⟩
          · rintro ⟨⟨_, _, hpri, hprim⟩, h1, h2, hpr, hmod⟩
            exact ⟨⟨⟨by omega, by omega, hpri, hprim⟩, by omega, by omega, hmod⟩, ⟨by omega, by omega⟩, hpr⟩
        rw [← hfilt_eq]
        conv_rhs => rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [hdef w.norm.natAbs]; split_ifs <;> simp
      · rw [ite_eq_right hA12]
        refine Finset.sum_eq_zero fun w hw => ?_
        rcases Finset.mem_filter.mp hw with ⟨_, h1, h2, _⟩
        rw [hdef w.norm.natAbs, ite_eq_right (by simp only [Finset.mem_filter, Finset.mem_Icc]; omega)]; simp
    have hmain_eq : ∑ n ∈ Finset.Icc L₁ L₂, α n * (rhoCM n : ℝ) =
        if A₁ ≤ A₂ then ∑ n ∈ (Finset.Icc A₁ A₂).filter Nat.Prime, (rhoCM n : ℝ) else 0 := by
      by_cases hA12 : A₁ ≤ A₂
      · rw [ite_eq_left hA12]
        have hsub : (Finset.Icc A₁ A₂).filter Nat.Prime =
            (Finset.Icc L₁ L₂).filter (fun n => n ∈ (Finset.Icc M_lo M_hi).filter Nat.Prime) := by
          ext n; dsimp only [A₁, A₂]; simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hpr⟩; exact ⟨⟨le_of_max_le_left h1, h2.trans (min_le_left _ _)⟩, ⟨le_of_max_le_right h1, h2.trans (min_le_right _ _)⟩, hpr⟩
          · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, hpr⟩; exact ⟨⟨max_le h1 h3, le_min h2 h4⟩, hpr⟩
        rw [hsub, Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => by rw [hdef n]; split_ifs <;> simp
      · rw [ite_eq_right hA12]
        refine Finset.sum_eq_zero fun n hn => ?_
        rcases Finset.mem_Icc.1 hn with ⟨h1, h2⟩
        rw [hdef n, ite_eq_right (by simp only [Finset.mem_filter, Finset.mem_Icc]; omega), zero_mul]
    rw [hsum_eq, hmain_eq]
    by_cases hA12 : A₁ ≤ A₂
    · rw [ite_eq_left hA12, ite_eq_left hA12]
      have hA1_ge_z1 : z₁ ≤ A₁ := hz₁_le_M.trans (le_max_of_le_left hML₁)
      have hA1_le_2M : A₁ ≤ 2 * M := max_le (hL₁₂.trans hL₂M) (hMlohi.trans hMhi)
      have hlog_mono : Real.log ((z₁ - 1 : ℕ) : ℝ) ≤ Real.log ((A₁ - 1 : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < z₁ - 1)) (by exact_mod_cast (by omega : z₁ - 1 ≤ A₁ - 1))
      have hpowB_A1 : (Real.log (X : ℝ)) ^ B ≤ (Real.log ((A₁ - 1 : ℕ) : ℝ)) ^ B' :=
        hlog_powB.trans (Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z₁ - 1))) hlog_mono (by dsimp [B']; linarith))
      have h1 := hsw A₁ A₂ (by omega) hA12 (by omega) d hd h4d (hd_le.trans hpowB_A1) a ha_pri hacop m (hm_le.trans hpowB_A1)
      have h2 := hlog_powA A₁ hA1_ge_z1
      have hlogA_le : (Real.log (X : ℝ)) ^ A ≤ (Real.log (X : ℝ)) ^ A' :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [show (0 : ℝ) < (250 : ℝ) ^ (B' + 1) by positivity]) (by dsimp [A']; linarith)
      calc _ ≤ C0 * (A₁ : ℝ) / (Real.log ((A₁ - 1 : ℕ) : ℝ)) ^ A' := h1
        _ = C0 * (A₁ : ℝ) * (1 / (Real.log ((A₁ - 1 : ℕ) : ℝ)) ^ A') := by ring
        _ ≤ C0 * (2 * (M : ℝ)) * ((250 : ℝ) ^ A' / (Real.log (X : ℝ)) ^ A') :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hA1_le_2M) hC0.le) h2 (by positivity) (by positivity)
        _ = (2 * C0 * (250 : ℝ) ^ A') * (M : ℝ) / (Real.log (X : ℝ)) ^ A' := by ring
        _ ≤ C * (M : ℝ) / (Real.log (X : ℝ)) ^ A := by
            refine div_le_div₀ (by positivity) ?_ (Real.rpow_pos_of_pos hlogX_pos A) hlogA_le
            have : 2 * C0 * (250 : ℝ) ^ A' ≤ C := by dsimp [C]; nlinarith [show (0 : ℝ) < C0 * (250 : ℝ) ^ A' by positivity]
            exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
    · rw [ite_eq_right hA12, ite_eq_right hA12]; simp; positivity
  · -- Case C: α is indicator of products p * u with p ∈ [P_lo, P_hi] prime, u ∈ U_set
    -- For each u ∈ U_set, set V(u) := (primaryPrimitiveSet u).filter (norm = u)
    -- Every primary w with w.norm = p * u factors uniquely as π * v (π primary prime of norm p, v ∈ V(u))!
    have hfact_bij : ∀ (u : ℕ), u ∈ U_set →
        let P₁ := max P_lo ((L₁ + u - 1) / u)
        let P₂ := min P_hi (L₂ / u)
        ∀ v ∈ (primaryPrimitiveSet u).filter (fun v => v.norm.natAbs = u),
          IsCoprime v d ∧
          ∃ b : GaussianInt, Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.IsPrimary b ∧
            IsCoprime b d ∧ gModMk d (b * v) = gModMk d a := fun u hu => by
      dsimp only
      intro v hv
      obtain ⟨huz1, _, hu_odd, _, _, _⟩ := hU u hu
      have hvn : gnorm v = u := (Finset.mem_filter.mp hv).2
      have hcop_gn : Nat.Coprime (gnorm v) (gnorm d) := by
        rw [hvn]
        refine Nat.coprime_of_dvd fun q hq hqu hqd => ?_
        have hq_odd : Odd q := Odd.of_dvd_nat hu_odd hqu
        have hq_lt : q < z₁ := hd_pr q hq hq_odd hqd
        have hq_gt : P_hi < q := (hU u hu).2.2.2.2.2 q (Nat.mem_primeFactors.mpr ⟨hq, hqu, by omega⟩)
        omega
      have hcop_vd : IsCoprime v d := isCoprime_of_coprime_gnorm hcop_gn
      refine ⟨hcop_vd, ?_⟩
      -- Invert gModMk d v in GMod d and lift a * v⁻¹ to a GaussianInt b
      have hvu : IsUnit (gModMk d v) := isUnit_gModMk_iff.2 hcop_vd
      rcases hvu with ⟨uv, huv⟩
      have hsurj := gModMk_surjective d (gModMk d a * (uv⁻¹ : (GMod d)ˣ))
      rcases hsurj with ⟨b, hb⟩
      have hbv : gModMk d (b * v) = gModMk d a := by
        rw [map_mul, hb, ← huv, mul_assoc, Units.inv_mul, mul_one]
      have hpri_v := (mem_primaryPrimitiveSet_iff.1 (Finset.mem_filter.1 hv).1).2.2.1
      have hpri_bv : Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.IsPrimary (b * v) :=
        isPrimary_of_gModMk_eq h4d ha_pri hbv
      have hpri_b : Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.IsPrimary b :=
        isPrimary_of_mul_left hpri_v (by rwa [mul_comm])
      have hcop_bd : IsCoprime b d := by
        rw [← isUnit_gModMk_iff, hb]
        exact (isUnit_gModMk_iff.2 hacop).mul (Units.isUnit _)
      exact ⟨b, hpri_b, hcop_bd, hbv⟩
    -- Decompose the LHS sum over u ∈ U_set, v ∈ V(u), pG primary prime with norm in [P₁(u), P₂(u)]
    let P₁Of (u : ℕ) : ℕ := max P_lo ((L₁ + u - 1) / u)
    let P₂Of (u : ℕ) : ℕ := min P_hi (L₂ / u)
    let VOf (u : ℕ) : Finset GaussianInt := (primaryPrimitiveSet u).filter (fun v => v.norm.natAbs = u)
    let W_lhs := ((primaryPrimitiveSet M).filter (fun w =>
      L₁ ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ L₂ ∧ gModMk d w = gModMk d a)).filter (fun w => α w.norm.natAbs ≠ 0)
    -- Rewrite LHS sum as ∑ u ∈ U_set, ∑ v ∈ VOf u, ∑ pG ∈ ..., gAngleCharM m (pG * v)
    have hLHS_decomp :
        ∑ w ∈ (primaryPrimitiveSet M).filter (fun w =>
          L₁ ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ L₂ ∧ gModMk d w = gModMk d a),
          (α w.norm.natAbs : ℂ) * gAngleCharM m w =
        ∑ u ∈ U_set, ∑ v ∈ VOf u,
          if P₁Of u ≤ P₂Of u then
            gAngleCharM m v * ∑ pG ∈ (primaryPrimitiveSet (P₁Of u)).filter (fun pG =>
              P₁Of u ≤ pG.norm.natAbs ∧ pG.norm.natAbs ≤ P₂Of u ∧ Nat.Prime pG.norm.natAbs ∧
              gModMk d (pG * v) = gModMk d a), gAngleCharM m pG
          else 0 := by
      have hW_eq : ∑ w ∈ (primaryPrimitiveSet M).filter (fun w =>
            L₁ ≤ w.norm.natAbs ∧ w.norm.natAbs ≤ L₂ ∧ gModMk d w = gModMk d a),
            (α w.norm.natAbs : ℂ) * gAngleCharM m w = ∑ w ∈ W_lhs, gAngleCharM m w := by
        dsimp only [W_lhs]
        conv_rhs => rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [hdef w.norm.natAbs]
        by_cases hex : ∃ p ∈ (Finset.Icc P_lo P_hi).filter Nat.Prime, ∃ u ∈ U_set, p * u = w.norm.natAbs
        · rw [ite_eq_left hex]; simp
        · rw [ite_eq_right hex]; simp
      rw [hW_eq]
      -- Bijection from sigma (u ∈ U_set, v ∈ VOf u, pG ∈ ...) to W_lhs via (u, v, pG) ↦ pG * v
      let PiOf (u : ℕ) (v : GaussianInt) : Finset GaussianInt :=
        if P₁Of u ≤ P₂Of u then
          (primaryPrimitiveSet (P₁Of u)).filter (fun pG =>
            P₁Of u ≤ pG.norm.natAbs ∧ pG.norm.natAbs ≤ P₂Of u ∧ Nat.Prime pG.norm.natAbs ∧
            gModMk d (pG * v) = gModMk d a)
        else ∅
      have hRHS_eq : (∑ u ∈ U_set, ∑ v ∈ VOf u,
            if P₁Of u ≤ P₂Of u then
              gAngleCharM m v * ∑ pG ∈ (primaryPrimitiveSet (P₁Of u)).filter (fun pG =>
                P₁Of u ≤ pG.norm.natAbs ∧ pG.norm.natAbs ≤ P₂Of u ∧ Nat.Prime pG.norm.natAbs ∧
                gModMk d (pG * v) = gModMk d a), gAngleCharM m pG
            else 0) =
          ∑ x ∈ (U_set.sigma VOf).sigma (fun uv => PiOf uv.1 uv.2), gAngleCharM m (x.2 * x.1.2) := by
        conv_rhs => rw [Finset.sum_sigma, Finset.sum_sigma]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        dsimp only [PiOf]
        split_ifs with h12
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun pG _ => by rw [gAngleCharM_mul, mul_comm]
        · simp
      rw [hRHS_eq]
      symm
      refine Finset.sum_bij (fun x _ => x.2 * x.1.2) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro x hx
        rcases Finset.mem_sigma.1 hx with ⟨huv, hpG⟩
        rcases Finset.mem_sigma.1 huv with ⟨hu, hv⟩
        dsimp only [PiOf] at hpG
        split_ifs at hpG with h12
        · rcases Finset.mem_filter.1 hpG with ⟨hpGP, hp1, hp2, hpr, hmod⟩
          obtain ⟨huz1, _, hu_odd, hu_sqf, _, hu_gt⟩ := hU x.1.1 hu
          have hvn : x.1.2.norm.natAbs = x.1.1 := (Finset.mem_filter.1 hv).2
          have hp_mem : x.2.norm.natAbs ∈ (Finset.Icc P_lo P_hi).filter Nat.Prime :=
            Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨(le_max_left _ _).trans hp1, hp2.trans (min_le_left _ _)⟩, hpr⟩
          obtain ⟨hM1, hM2⟩ := hmul x.2.norm.natAbs hp_mem x.1.1 hu
          have hnorm_mul : (x.2 * x.1.2).norm.natAbs = x.2.norm.natAbs * x.1.1 := by
            rw [Zsqrtd.norm_mul, Int.natAbs_mul, hvn]
          have hnn : 0 ≤ (x.2 * x.1.2).norm := by rw [gnorm_eq]; positivity
          have hweq : (x.2 * x.1.2).norm = ((x.2.norm.natAbs * x.1.1 : ℕ) : ℤ) := by
            rw [← hnorm_mul]; exact (Int.natAbs_of_nonneg hnn).symm
          have h1 : (L₁ + x.1.1 - 1) / x.1.1 ≤ x.2.norm.natAbs := (le_max_right _ _).trans hp1
          have hu_pos : 0 < x.1.1 := by omega
          have hL1_le : L₁ ≤ x.2.norm.natAbs * x.1.1 := by
            have hdiv : (L₁ + x.1.1 - 1) / x.1.1 * x.1.1 + (L₁ + x.1.1 - 1) % x.1.1 = L₁ + x.1.1 - 1 := by
              rw [mul_comm]; exact Nat.div_add_mod (L₁ + x.1.1 - 1) x.1.1
            have hmod_lt : (L₁ + x.1.1 - 1) % x.1.1 < x.1.1 := Nat.mod_lt _ hu_pos
            have h3 : (L₁ + x.1.1 - 1) / x.1.1 * x.1.1 ≤ x.2.norm.natAbs * x.1.1 := Nat.mul_le_mul_right _ h1
            omega
          have hL2_ge : x.2.norm.natAbs * x.1.1 ≤ L₂ := by
            have h1' : x.2.norm.natAbs ≤ L₂ / x.1.1 := hp2.trans (min_le_right _ _)
            exact (Nat.mul_le_mul_right _ h1').trans (by rw [mul_comm]; exact Nat.mul_div_le L₂ x.1.1)
          have hpri_mul : Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.IsPrimary (x.2 * x.1.2) :=
            isPrimary_mul (mem_primaryPrimitiveSet_iff.1 hpGP).2.2.1
              (mem_primaryPrimitiveSet_iff.1 (Finset.mem_filter.1 hv).1).2.2.1
          have hsqf_mul : Squarefree (x.2.norm.natAbs * x.1.1) := by
            have hnot_dvd : ¬ x.2.norm.natAbs ∣ x.1.1 := fun hdvd => by
              have := hu_gt x.2.norm.natAbs (Nat.mem_primeFactors.2 ⟨hpr, hdvd, by omega⟩)
              have : x.2.norm.natAbs ≤ P_hi := hp2.trans (min_le_left _ _); omega
            exact (Nat.squarefree_mul (hpr.coprime_iff_not_dvd.2 hnot_dvd)).2 ⟨hpr.squarefree, hu_sqf⟩
          have hprim_mul : IsPrimitive (x.2 * x.1.2) := isPrimitive_of_squarefree_norm (hnorm_mul.symm ▸ hsqf_mul)
          refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨mem_primaryPrimitiveSet_iff.2
            ⟨by omega, by omega, hpri_mul, hprim_mul⟩, by omega, by omega, hmod⟩, ?_⟩
          rw [hdef (x.2 * x.1.2).norm.natAbs, ite_eq_left ⟨x.2.norm.natAbs, hp_mem, x.1.1, hu, hnorm_mul.symm⟩]
          norm_num
        · exact absurd hpG (Finset.notMem_empty _)
      · -- Injectivity of (u, v, pG) ↦ pG * v
        intro x1 hx1 x2 hx2 heq
        rcases Finset.mem_sigma.1 hx1 with ⟨huv1, hpG1⟩
        rcases Finset.mem_sigma.1 huv1 with ⟨hu1, hv1⟩
        rcases Finset.mem_sigma.1 hx2 with ⟨huv2, hpG2⟩
        rcases Finset.mem_sigma.1 huv2 with ⟨hu2, hv2⟩
        dsimp only [PiOf] at hpG1 hpG2
        split_ifs at hpG1 with h12_1; swap; · exact absurd hpG1 (Finset.notMem_empty _)
        split_ifs at hpG2 with h12_2; swap; · exact absurd hpG2 (Finset.notMem_empty _)
        rcases Finset.mem_filter.1 hpG1 with ⟨hpGP1, hp1_lo, hp1_hi, hpr1, _⟩
        rcases Finset.mem_filter.1 hpG2 with ⟨hpGP2, hp2_lo, hp2_hi, hpr2, _⟩
        have hvn1 : x1.1.2.norm.natAbs = x1.1.1 := (Finset.mem_filter.1 hv1).2
        have hvn2 : x2.1.2.norm.natAbs = x2.1.1 := (Finset.mem_filter.1 hv2).2
        have hnorm_eq : x1.2.norm.natAbs * x1.1.1 = x2.2.norm.natAbs * x2.1.1 := by
          have := congrArg (fun z : GaussianInt => z.norm.natAbs) heq
          simpa [Zsqrtd.norm_mul, Int.natAbs_mul, hvn1, hvn2] using this
        -- Every prime factor of u1, u2 is > P_hi ≥ p1, p2 ⇒ p1 = p2 and u1 = u2!
        have hp1_le : x1.2.norm.natAbs ≤ P_hi := hp1_hi.trans (min_le_left _ _)
        have hp2_le : x2.2.norm.natAbs ≤ P_hi := hp2_hi.trans (min_le_left _ _)
        have hp1_dvd : x1.2.norm.natAbs ∣ x2.2.norm.natAbs * x2.1.1 := ⟨x1.1.1, by linarith⟩
        have hp1_not_u2 : ¬ x1.2.norm.natAbs ∣ x2.1.1 := fun hdvd => by
          have hu2_pos := (hU x2.1.1 hu2).1
          have := (hU x2.1.1 hu2).2.2.2.2.2 x1.2.norm.natAbs (Nat.mem_primeFactors.2 ⟨hpr1, hdvd, by omega⟩)
          omega
        have hp_eq : x1.2.norm.natAbs = x2.2.norm.natAbs := by
          rcases hpr1.dvd_mul.1 hp1_dvd with h1 | h2
          · exact (hpr2.eq_one_or_self_of_dvd _ h1).resolve_left hpr1.ne_one
          · exact absurd h2 hp1_not_u2
        have hu_eq : x1.1.1 = x2.1.1 := Nat.eq_of_mul_eq_mul_left hpr1.pos (hp_eq ▸ hnorm_eq)
        -- Unique primary divisor of norm p in x1.2 * x1.1.2 = x2.2 * x2.1.2!
        have hprim_prod : IsPrimitive (x1.2 * x1.1.2) := by
          have hsqf : Squarefree (x1.2.norm.natAbs * x1.1.1) := by
            have hnot : ¬ x1.2.norm.natAbs ∣ x1.1.1 := fun hdvd => by
              have hu1_pos := (hU x1.1.1 hu1).1
              have := (hU x1.1.1 hu1).2.2.2.2.2 x1.2.norm.natAbs (Nat.mem_primeFactors.2 ⟨hpr1, hdvd, by omega⟩)
              omega
            exact (Nat.squarefree_mul (hpr1.coprime_iff_not_dvd.2 hnot)).2 ⟨hpr1.squarefree, (hU x1.1.1 hu1).2.2.2.1⟩
          exact isPrimitive_of_squarefree_norm (by rw [Zsqrtd.norm_mul, Int.natAbs_mul, hvn1]; exact hsqf)
        have hp1_ge : z₁ ≤ x1.2.norm.natAbs := hzP.trans ((le_max_left _ _).trans hp1_lo)
        have hp_odd : Odd x1.2.norm.natAbs := hpr1.odd_of_ne_two (by omega)
        have hodd_prod : Odd (x1.2 * x1.1.2).norm := by
          have hnn : 0 ≤ (x1.2 * x1.1.2).norm := by rw [gnorm_eq]; positivity
          have hweq : (x1.2 * x1.1.2).norm = ((x1.2.norm.natAbs * x1.1.1 : ℕ) : ℤ) := by
            rw [← Int.natAbs_of_nonneg hnn, Zsqrtd.norm_mul, Int.natAbs_mul, hvn1]
          rw [hweq]; exact_mod_cast hp_odd.mul (hU x1.1.1 hu1).2.2.1
        have huniq := exists_unique_primary_dvd_of_dvd_norm hprim_prod hodd_prod
          (d := x1.2.norm.natAbs)
          (by rw [Zsqrtd.norm_mul, Int.natAbs_mul, hvn1]; exact ⟨x1.1.1, rfl⟩)
        have hpG_eq : x1.2 = x2.2 := huniq.unique
          ⟨(mem_primaryPrimitiveSet_iff.1 hpGP1).2.2.1, dvd_mul_right _ _,
            (Int.natAbs_of_nonneg (by rw [gnorm_eq]; positivity)).symm⟩
          ⟨(mem_primaryPrimitiveSet_iff.1 hpGP2).2.2.1, heq ▸ dvd_mul_right _ _,
            by rw [hp_eq]; exact (Int.natAbs_of_nonneg (by rw [gnorm_eq]; positivity)).symm⟩
        have hpG_ne : x1.2 ≠ 0 := by
          intro h0; have := hpr1.pos; rw [h0] at this; simp at this
        have hv_eq : x1.1.2 = x2.1.2 := mul_left_cancel₀ hpG_ne (hpG_eq ▸ heq)
        cases x1 with | mk uv1 pG1 =>
        cases x2 with | mk uv2 pG2 =>
        cases uv1 with | mk u1 v1 =>
        cases uv2 with | mk u2 v2 =>
        dsimp only at hu_eq hv_eq hpG_eq; subst hu_eq hv_eq hpG_eq; rfl
      · -- Surjectivity onto W_lhs via exists_unique_primary_dvd_of_dvd_norm
        intro w hw
        rcases Finset.mem_filter.1 hw with ⟨hw1, hα_ne⟩
        rcases Finset.mem_filter.1 hw1 with ⟨hwP, hL1w, hL2w, hmod⟩
        have hex : ∃ p ∈ (Finset.Icc P_lo P_hi).filter Nat.Prime, ∃ u ∈ U_set, p * u = w.norm.natAbs := by
          by_contra hnot; exact hα_ne (by rw [hdef w.norm.natAbs, ite_eq_right hnot])
        rcases hex with ⟨p, hp, u, hu, hpu⟩
        rcases Finset.mem_filter.1 hp with ⟨hpI, hpr⟩
        rcases Finset.mem_Icc.1 hpI with ⟨hp_lo, hp_hi⟩
        obtain ⟨huz1, _, hu_odd, hu_sqf, _, _⟩ := hU u hu
        have hpp := mem_primaryPrimitiveSet_iff.1 hwP
        have hwn_nn : 0 ≤ w.norm := by rw [gnorm_eq]; positivity
        have hwn_eq : w.norm = ((p * u : ℕ) : ℤ) := by rw [hpu]; exact (Int.natAbs_of_nonneg hwn_nn).symm
        have hp_odd : Odd p := hpr.odd_of_ne_two (by omega)
        have hodd_w : Odd w.norm := by rw [hwn_eq]; exact_mod_cast hp_odd.mul hu_odd
        obtain ⟨pG, ⟨hpG_pri, hpG_dvd, hpG_norm⟩, _⟩ :=
          exists_unique_primary_dvd_of_dvd_norm hpp.2.2.2 hodd_w (d := p)
            (by rw [← hpu]; exact ⟨u, rfl⟩)
        rcases hpG_dvd with ⟨v, hv_eq⟩
        have hv_pri : Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.IsPrimary v :=
          isPrimary_of_mul_left hpG_pri (hv_eq ▸ hpp.2.2.1)
        have hv_norm : v.norm = (u : ℤ) := by
          have := congrArg Zsqrtd.norm hv_eq
          rw [Zsqrtd.norm_mul, hpG_norm, hwn_eq] at this
          have hpZ : (p : ℤ) ≠ 0 := by exact_mod_cast hpr.ne_zero
          exact mul_left_cancel₀ hpZ (by push_cast at this; linarith)
        have hv_prim : IsPrimitive v := isPrimitive_of_dvd ⟨pG, by rw [mul_comm, hv_eq]⟩ hpp.2.2.2
        have hpG_prim : IsPrimitive pG := isPrimitive_of_dvd ⟨v, hv_eq⟩ hpp.2.2.2
        have hpG_nat : pG.norm.natAbs = p := by rw [hpG_norm]; exact Int.natAbs_natCast p
        have hv_nat : v.norm.natAbs = u := by rw [hv_norm]; exact Int.natAbs_natCast u
        have hp_ge_P1 : P₁Of u ≤ p := max_le hp_lo (Nat.lt_succ_iff.1 (Nat.div_lt_of_lt_mul (by
          have : L₁ ≤ p * u := by omega
          have : 1 ≤ u := by omega
          have : u * p.succ = p * u + u := by rw [Nat.succ_eq_add_one]; ring
          omega)))
        have hp_le_P2 : p ≤ P₂Of u := le_min hp_hi ((Nat.le_div_iff_mul_le (by omega)).2 (by omega))
        have h12 : P₁Of u ≤ P₂Of u := hp_ge_P1.trans hp_le_P2
        have hP2_le_2P1 : p ≤ 2 * P₁Of u := by
          obtain ⟨hM1, hM2⟩ := hmul p hp u hu
          have hL1_div : (L₁ + u - 1) / u ≤ P₁Of u := le_max_right _ _
          have hu_pos : 0 < u := by omega
          have h1 : M ≤ ((L₁ + u - 1) / u) * u := by
            have hdiv : (L₁ + u - 1) / u * u + (L₁ + u - 1) % u = L₁ + u - 1 := by
              rw [mul_comm]; exact Nat.div_add_mod (L₁ + u - 1) u
            have hmod_lt : (L₁ + u - 1) % u < u := Nat.mod_lt _ hu_pos
            omega
          have h2 : p * u ≤ (2 * P₁Of u) * u := by
            have : ((L₁ + u - 1) / u) * u ≤ P₁Of u * u := Nat.mul_le_mul_right u hL1_div
            rw [mul_assoc]; omega
          exact Nat.le_of_mul_le_mul_right h2 hu_pos
        refine ⟨⟨⟨u, v⟩, pG⟩, Finset.mem_sigma.2 ⟨Finset.mem_sigma.2 ⟨hu,
          Finset.mem_filter.2 ⟨mem_primaryPrimitiveSet_iff.2 ⟨by rw [hv_norm], by rw [hv_norm]; linarith [show (0 : ℤ) ≤ (u : ℤ) by positivity], hv_pri, hv_prim⟩, hv_nat⟩⟩, ?_⟩, hv_eq.symm⟩
        dsimp only [PiOf]; rw [ite_eq_left h12]
        refine Finset.mem_filter.2 ⟨mem_primaryPrimitiveSet_iff.2 ⟨by rw [hpG_norm]; omega, by rw [hpG_norm]; omega, hpG_pri, hpG_prim⟩,
          by omega, by omega, by rwa [hpG_nat], by rwa [← hv_eq]⟩
    -- Similarly decompose the main term ∑_{n ∈ Icc L₁ L₂} α n * rhoCM n over u ∈ U_set
    have hMain_decomp : ∑ n ∈ Finset.Icc L₁ L₂, α n * (rhoCM n : ℝ) =
        ∑ u ∈ U_set, (rhoCM u : ℝ) *
          if P₁Of u ≤ P₂Of u then ∑ p ∈ (Finset.Icc (P₁Of u) (P₂Of u)).filter Nat.Prime, (rhoCM p : ℝ) else 0 := by
      let S_n := (Finset.Icc L₁ L₂).filter (fun n => α n ≠ 0)
      have h1 : ∑ n ∈ Finset.Icc L₁ L₂, α n * (rhoCM n : ℝ) = ∑ n ∈ S_n, (rhoCM n : ℝ) := by
        dsimp only [S_n]
        conv_rhs => rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [hdef n]
        by_cases hex : ∃ p ∈ (Finset.Icc P_lo P_hi).filter Nat.Prime, ∃ u ∈ U_set, p * u = n
        · rw [ite_eq_left hex]; simp
        · rw [ite_eq_right hex]; simp
      rw [h1]
      let PrOf (u : ℕ) : Finset ℕ := if P₁Of u ≤ P₂Of u then (Finset.Icc (P₁Of u) (P₂Of u)).filter Nat.Prime else ∅
      have hRHS : (∑ u ∈ U_set, (rhoCM u : ℝ) *
            if P₁Of u ≤ P₂Of u then ∑ p ∈ (Finset.Icc (P₁Of u) (P₂Of u)).filter Nat.Prime, (rhoCM p : ℝ) else 0) =
          ∑ x ∈ U_set.sigma PrOf, (rhoCM (x.2 * x.1) : ℝ) := by
        conv_rhs => rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun u _ => ?_
        dsimp only [PrOf]; split_ifs with h12
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by rw [rhoCM_mul, Nat.cast_mul, mul_comm]
        · simp
      rw [hRHS]; symm
      refine Finset.sum_bij (fun x _ => x.2 * x.1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro x hx
        rcases Finset.mem_sigma.1 hx with ⟨hu, hp⟩
        dsimp only [PrOf] at hp; split_ifs at hp with h12; swap; · exact absurd hp (Finset.notMem_empty _)
        rcases Finset.mem_filter.1 hp with ⟨hpI, hpr⟩
        rcases Finset.mem_Icc.1 hpI with ⟨hp1, hp2⟩
        have hu_pos : 0 < x.1 := by have := (hU x.1 hu).1; omega
        have hL1_le : L₁ ≤ x.2 * x.1 := by
          have hdiv : (L₁ + x.1 - 1) / x.1 * x.1 + (L₁ + x.1 - 1) % x.1 = L₁ + x.1 - 1 := by
            rw [mul_comm]; exact Nat.div_add_mod (L₁ + x.1 - 1) x.1
          have hmod_lt : (L₁ + x.1 - 1) % x.1 < x.1 := Nat.mod_lt _ hu_pos
          have h3 : (L₁ + x.1 - 1) / x.1 * x.1 ≤ x.2 * x.1 := Nat.mul_le_mul_right _ ((le_max_right _ _).trans hp1)
          omega
        have hL2_ge : x.2 * x.1 ≤ L₂ :=
          (Nat.mul_le_mul_right _ (hp2.trans (min_le_right _ _))).trans (by rw [mul_comm]; exact Nat.mul_div_le L₂ x.1)
        refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hL1_le, hL2_ge⟩, ?_⟩
        rw [hdef (x.2 * x.1), ite_eq_left ⟨x.2, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨(le_max_left _ _).trans hp1,
          hp2.trans (min_le_left _ _)⟩, hpr⟩, x.1, hu, rfl⟩]; norm_num
      · intro x1 hx1 x2 hx2 heq
        rcases Finset.mem_sigma.1 hx1 with ⟨hu1, hp1⟩
        rcases Finset.mem_sigma.1 hx2 with ⟨hu2, hp2⟩
        dsimp only [PrOf] at hp1 hp2
        split_ifs at hp1 with h12_1; swap; · exact absurd hp1 (Finset.notMem_empty _)
        split_ifs at hp2 with h12_2; swap; · exact absurd hp2 (Finset.notMem_empty _)
        have hpr1 := (Finset.mem_filter.1 hp1).2; have hpr2 := (Finset.mem_filter.1 hp2).2
        have hp1_le : x1.2 ≤ P_hi := (Finset.mem_Icc.1 (Finset.mem_filter.1 hp1).1).2.trans (min_le_left _ _)
        have hp1_not_u2 : ¬ x1.2 ∣ x2.1 := fun hdvd => by
          have := (hU x2.1 hu2).2.2.2.2.2 x1.2 (Nat.mem_primeFactors.2 ⟨hpr1, hdvd, by have := (hU x2.1 hu2).1; omega⟩)
          omega
        have hp_eq : x1.2 = x2.2 := by
          rcases hpr1.dvd_mul.1 ⟨x1.1, heq.symm⟩ with h1 | h2
          · exact (hpr2.eq_one_or_self_of_dvd _ h1).resolve_left hpr1.ne_one
          · exact absurd h2 hp1_not_u2
        have hu_eq : x1.1 = x2.1 := Nat.eq_of_mul_eq_mul_left hpr1.pos (hp_eq ▸ heq)
        cases x1; cases x2; dsimp only at hu_eq hp_eq; subst hu_eq hp_eq; rfl
      · intro n hn
        rcases Finset.mem_filter.1 hn with ⟨hnI, hα_ne⟩
        rcases Finset.mem_Icc.1 hnI with ⟨h1, h2⟩
        have hex : ∃ p ∈ (Finset.Icc P_lo P_hi).filter Nat.Prime, ∃ u ∈ U_set, p * u = n := by
          by_contra hnot; exact hα_ne (by rw [hdef n, ite_eq_right hnot])
        rcases hex with ⟨p, hp, u, hu, hpu⟩
        rcases Finset.mem_filter.1 hp with ⟨hpI, hpr⟩
        rcases Finset.mem_Icc.1 hpI with ⟨hp_lo, hp_hi⟩
        have hu_pos : 0 < u := by have := (hU u hu).1; omega
        have hp1 : P₁Of u ≤ p := max_le hp_lo (Nat.lt_succ_iff.1 (Nat.div_lt_of_lt_mul (by
          have : L₁ ≤ p * u := by omega
          have : 1 ≤ u := by omega
          have : u * p.succ = p * u + u := by rw [Nat.succ_eq_add_one]; ring
          omega)))
        have hp2 : p ≤ P₂Of u := le_min hp_hi ((Nat.le_div_iff_mul_le hu_pos).2 (by omega))
        refine ⟨⟨u, p⟩, Finset.mem_sigma.2 ⟨hu, ?_⟩, hpu⟩
        dsimp only [PrOf]; rw [ite_eq_left (hp1.trans hp2)]
        exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hp1, hp2⟩, hpr⟩
    -- Apply primary_primeInterval_ap_angle_sw for each u ∈ U_set and v ∈ VOf u!
    rw [hLHS_decomp, hMain_decomp]
    have hper_uv : ∀ u ∈ U_set, ∀ v ∈ VOf u,
        ‖(if P₁Of u ≤ P₂Of u then
            gAngleCharM m v * ∑ pG ∈ (primaryPrimitiveSet (P₁Of u)).filter (fun pG =>
              P₁Of u ≤ pG.norm.natAbs ∧ pG.norm.natAbs ≤ P₂Of u ∧ Nat.Prime pG.norm.natAbs ∧
              gModMk d (pG * v) = gModMk d a), gAngleCharM m pG
          else 0) -
          (if m = 0 then (((4 / (gPhi d : ℝ)) *
            (if P₁Of u ≤ P₂Of u then ∑ p ∈ (Finset.Icc (P₁Of u) (P₂Of u)).filter Nat.Prime, (rhoCM p : ℝ) else 0) : ℝ) : ℂ) else 0)‖ ≤
        (2 * C0 * (250 : ℝ) ^ A') * ((M : ℝ) / (u : ℝ)) / (Real.log (X : ℝ)) ^ A' := fun u hu v hv => by
      obtain ⟨huz1, _, hu_odd, _, _, _⟩ := hU u hu
      have hu_pos : 0 < u := by omega
      by_cases h12 : P₁Of u ≤ P₂Of u
      · rw [ite_eq_left h12, ite_eq_left h12]
        obtain ⟨hcop_vd, b, hb_pri, hcop_bd, hbv⟩ := hfact_bij u hu v hv
        have hcong : ∀ pG : GaussianInt, gModMk d (pG * v) = gModMk d a ↔ gModMk d pG = gModMk d b := fun pG => by
          have hvu : IsUnit (gModMk d v) := isUnit_gModMk_iff.2 hcop_vd
          rcases hvu with ⟨uv, huv⟩
          constructor
          · intro h
            have h1 : gModMk d pG * gModMk d v = gModMk d b * gModMk d v := by rw [← map_mul, ← map_mul, h, hbv]
            have h2 := congrArg (· * (uv⁻¹ : (GMod d)ˣ).val) h1
            simpa [← huv, mul_assoc] using h2
          · intro h; rw [map_mul, h, ← map_mul, hbv]
        have hsum_congr : ∑ pG ∈ (primaryPrimitiveSet (P₁Of u)).filter (fun pG =>
              P₁Of u ≤ pG.norm.natAbs ∧ pG.norm.natAbs ≤ P₂Of u ∧ Nat.Prime pG.norm.natAbs ∧
              gModMk d (pG * v) = gModMk d a), gAngleCharM m pG =
            ∑ pG ∈ (primaryPrimitiveSet (P₁Of u)).filter (fun pG =>
              P₁Of u ≤ pG.norm.natAbs ∧ pG.norm.natAbs ≤ P₂Of u ∧ Nat.Prime pG.norm.natAbs ∧
              gModMk d pG = gModMk d b), gAngleCharM m pG := by
          congr 1; ext pG; simp only [Finset.mem_filter, hcong]
        rw [hsum_congr]
        have hP1_ge_z1 : z₁ ≤ P₁Of u := hzP.trans (le_max_left _ _)
        have hP2_le_2P1 : P₂Of u ≤ 2 * P₁Of u := by
          have hP2u : P₂Of u * u ≤ 2 * M := (Nat.mul_le_mul_right u (min_le_right _ _)).trans
            ((Nat.div_mul_le_self L₂ u).trans hL₂M)
          have hP1u : M ≤ P₁Of u * u := by
            have hdiv : (L₁ + u - 1) / u * u + (L₁ + u - 1) % u = L₁ + u - 1 := by
              rw [mul_comm]; exact Nat.div_add_mod (L₁ + u - 1) u
            have hmod_lt : (L₁ + u - 1) % u < u := Nat.mod_lt _ hu_pos
            have h3 : (L₁ + u - 1) / u * u ≤ P₁Of u * u := Nat.mul_le_mul_right u (le_max_right _ _)
            omega
          exact Nat.le_of_mul_le_mul_right (by rw [mul_assoc]; omega) hu_pos
        have hP1_le_2Mu : (P₁Of u : ℝ) ≤ 2 * (M : ℝ) / (u : ℝ) := by
          have h1 : P₁Of u * u ≤ 2 * M := (Nat.mul_le_mul_right u h12).trans
            ((Nat.mul_le_mul_right u (min_le_right _ _)).trans
              ((Nat.div_mul_le_self L₂ u).trans hL₂M))
          rw [le_div_iff₀ (by exact_mod_cast hu_pos)]
          exact_mod_cast h1
        have hlog_mono : Real.log ((z₁ - 1 : ℕ) : ℝ) ≤ Real.log ((P₁Of u - 1 : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < z₁ - 1)) (by exact_mod_cast (by omega : z₁ - 1 ≤ P₁Of u - 1))
        have hpowB_P : (Real.log (X : ℝ)) ^ B ≤ (Real.log ((P₁Of u - 1 : ℕ) : ℝ)) ^ B' :=
          hlog_powB.trans (Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z₁ - 1))) hlog_mono (by dsimp [B']; linarith))
        have h1 := hsw (P₁Of u) (P₂Of u) (by omega) h12 hP2_le_2P1 d hd h4d
          (hd_le.trans hpowB_P) b hb_pri hcop_bd m (hm_le.trans hpowB_P)
        have h2 := hlog_powA (P₁Of u) hP1_ge_z1
        have hv_ne : v ≠ 0 := by
          intro h0; have := (Finset.mem_filter.1 hv).2; rw [h0] at this; simp at this; omega
        calc _ ≤ C0 * (P₁Of u : ℝ) / (Real.log ((P₁Of u - 1 : ℕ) : ℝ)) ^ A' := by
              by_cases hm0 : m = 0
              · subst hm0; rw [gAngleCharM_zero_freq hv_ne, one_mul]; exact h1
              · rw [ite_eq_right hm0, sub_zero] at h1 ⊢
                rw [norm_mul]
                exact (mul_le_of_le_one_left (norm_nonneg _) (norm_gAngleCharM_le_one m v)).trans h1
          _ = C0 * (P₁Of u : ℝ) * (1 / (Real.log ((P₁Of u - 1 : ℕ) : ℝ)) ^ A') := by ring
          _ ≤ C0 * (2 * (M : ℝ) / (u : ℝ)) * ((250 : ℝ) ^ A' / (Real.log (X : ℝ)) ^ A') :=
              mul_le_mul (mul_le_mul_of_nonneg_left hP1_le_2Mu hC0.le) h2 (by positivity) (by positivity)
          _ = (2 * C0 * (250 : ℝ) ^ A') * ((M : ℝ) / (u : ℝ)) / (Real.log (X : ℝ)) ^ A' := by ring
      · rw [ite_eq_right h12, ite_eq_right h12]; simp; positivity
    -- Sum hper_uv over u ∈ U_set and v ∈ VOf u (`(VOf u).card = rhoCM u`)
    have hmain_rew : (if m = 0 then (((4 / (gPhi d : ℝ)) *
          ∑ u ∈ U_set, (rhoCM u : ℝ) *
            if P₁Of u ≤ P₂Of u then ∑ p ∈ (Finset.Icc (P₁Of u) (P₂Of u)).filter Nat.Prime, (rhoCM p : ℝ) else 0 : ℝ) : ℂ)
        else 0) =
        ∑ u ∈ U_set, ∑ _v ∈ VOf u,
          if m = 0 then (((4 / (gPhi d : ℝ)) *
            (if P₁Of u ≤ P₂Of u then ∑ p ∈ (Finset.Icc (P₁Of u) (P₂Of u)).filter Nat.Prime, (rhoCM p : ℝ) else 0) : ℝ) : ℂ)
          else 0 := by
      by_cases hm0 : m = 0
      · subst hm0; simp only [ite_true, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        obtain ⟨_, _, hu_odd, hu_sqf, _, _⟩ := hU u hu
        rw [Finset.sum_const, nsmul_eq_mul, card_primary_norm_eq_rhoCM hu_odd hu_sqf]
        push_cast; ring
      · simp [hm0]
    rw [hmain_rew, ← Finset.sum_sub_distrib]
    have hU_sub : U_set ⊆ Finset.Icc 1 (2 * M) := fun u hu => by
      obtain ⟨h1, h2, _, _, _, _⟩ := hU u hu; exact Finset.mem_Icc.2 ⟨by omega, h2⟩
    have hsum_rho : ∑ u ∈ U_set, (rhoCM u : ℝ) / (u : ℝ) ≤ 14000 * (Real.log ((2 * M : ℕ) : ℝ) + 1) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hU_sub (fun _ _ _ => by positivity)).trans
        (sum_rhoCM_div_le (by omega))
    have hlog2M : Real.log ((2 * M : ℕ) : ℝ) + 1 ≤ 2 * Real.log (X : ℝ) := by
      have h1 : Real.log ((2 * M : ℕ) : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * M)) (by push_cast; linarith [show (M : ℝ) ≤ (X : ℝ) by exact_mod_cast hM_hi])
      rw [Real.log_mul (by norm_num) hX_pos.ne'] at h1
      have : 1000 ≤ Real.log (X : ℝ) := by linarith [show (0 : ℝ) < (250 : ℝ) ^ (B' + 1) by positivity]
      linarith [Real.log_two_lt_d9]
    calc ‖∑ u ∈ U_set, ((∑ v ∈ VOf u, _) - (∑ v ∈ VOf u, _))‖
        ≤ ∑ u ∈ U_set, ∑ v ∈ VOf u,
            ((2 * C0 * (250 : ℝ) ^ A') * ((M : ℝ) / (u : ℝ)) / (Real.log (X : ℝ)) ^ A') := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u hu => ?_)
          rw [← Finset.sum_sub_distrib]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun v hv => hper_uv u hu v hv)
      _ = ((2 * C0 * (250 : ℝ) ^ A') * (M : ℝ) / (Real.log (X : ℝ)) ^ A') *
            ∑ u ∈ U_set, (rhoCM u : ℝ) / (u : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u hu => ?_
          obtain ⟨_, _, hu_odd, hu_sqf, _, _⟩ := hU u hu
          rw [Finset.sum_const, nsmul_eq_mul, card_primary_norm_eq_rhoCM hu_odd hu_sqf]; ring
      _ ≤ ((2 * C0 * (250 : ℝ) ^ A') * (M : ℝ) / (Real.log (X : ℝ)) ^ A') * (28000 * Real.log (X : ℝ)) := by
          gcongr; linarith
      _ = (56000 * C0 * (250 : ℝ) ^ A') * (M : ℝ) / (Real.log (X : ℝ)) ^ (A + 1) := by
          have hpow : (Real.log (X : ℝ)) ^ A' = (Real.log (X : ℝ)) ^ (A + 1) * Real.log (X : ℝ) := by
            dsimp [A']; rw [show A + 2 = (A + 1) + 1 by ring, Real.rpow_add hlogX_pos, Real.rpow_one]
          rw [hpow]; field_simp [hlogX_pos.ne']; ring
      _ ≤ C * (M : ℝ) / (Real.log (X : ℝ)) ^ A := by
          have hlog1 : (Real.log (X : ℝ)) ^ A ≤ (Real.log (X : ℝ)) ^ (A + 1) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [show (0 : ℝ) < (250 : ℝ) ^ (B' + 1) by positivity]) (by linarith)
          refine div_le_div₀ (by positivity) ?_ (Real.rpow_pos_of_pos hlogX_pos A) hlog1
          have : 56000 * C0 * (250 : ℝ) ^ A' ≤ C := by
            dsimp [C]
            have hpos : (0 : ℝ) < C0 * (250 : ℝ) ^ A' := by positivity
            have h1 : 56000 * C0 * (250 : ℝ) ^ A' = 56000 * (C0 * (250 : ℝ) ^ A') := by ring
            have h2 : 60000 * C0 * (250 : ℝ) ^ A' = 60000 * (C0 * (250 : ℝ) ^ A') := by ring
            linarith
          exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)

end TypeIIAlphaAPSW

end

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
