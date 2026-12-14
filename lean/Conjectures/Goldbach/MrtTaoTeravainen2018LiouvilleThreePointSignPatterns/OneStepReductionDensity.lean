import Mathlib
import Mathlib.NumberTheory.Chebyshev
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionLattice

/-!
# Bohr Divisible Subsets and Prime Unions (Leng Lemmas 7.1-7.2)
-/

namespace MrtTt2018

open Finset

noncomputable section
/-! ## Leng Lemma 7.1 and Lemma 7.2 (Divisible Bohr Elements and Prime Unions) -/

/-- Leng Lemma 7.1: elements of `BohrSet S' r` whose signed lift is divisible by `d`
have density at least `4^(-|S'|) / d` in `BohrSet S' r`. -/
theorem bohr_divisible_card_ge {P : ℕ} [NeZero P] (S' : Finset (ZMod P))
    (h1S : (1 : ZMod P) ∈ S') {r : ℝ} (hr : 0 < r) (hr4 : r < 1 / 4) {d : ℕ} (hd : 1 ≤ d) :
    ((BohrSet S' r).card : ℝ) / ((4 : ℝ) ^ S'.card * (d : ℝ)) ≤
      (((BohrSet S' r).filter (fun x => (d : ℤ) ∣ signedVal P x)).card : ℝ) := by
  classical
  have : NeZero d := ⟨by omega⟩
  set Bh := BohrSet S' (r / 2)
  set Bd := (BohrSet S' r).filter (fun x => (d : ℤ) ∣ signedVal P x)
  have hcov : Bh.card ≤ Fintype.card (ZMod d) * Bd.card := by
    refine card_le_mul_card_of_fiber_sub Bh Bd (fun x => (signedVal P x : ZMod d)) ?_
    intro x hx y hy hEq
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · have h := sub_mem_bohrSet hx hy; rwa [show r / 2 + r / 2 = r by ring] at h
    · rw [signedVal_sub_of_mem_bohr h1S (by linarith) hx hy]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp (by push_cast; exact sub_eq_zero.mpr hEq)
  rw [ZMod.card d] at hcov
  have hdbl := bohrSet_card_double S' (r := r / 2) (by linarith)
  rw [show 2 * (r / 2) = r by ring] at hdbl
  have hcovR : (Bh.card : ℝ) ≤ (d : ℝ) * (Bd.card : ℝ) := by exact_mod_cast hcov
  rw [div_le_iff₀ (by positivity)]
  calc ((BohrSet S' r).card : ℝ) ≤ (4 : ℝ) ^ S'.card * (Bh.card : ℝ) := hdbl
    _ ≤ (4 : ℝ) ^ S'.card * ((d : ℝ) * (Bd.card : ℝ)) := mul_le_mul_of_nonneg_left hcovR (by positivity)
    _ = (Bd.card : ℝ) * ((4 : ℝ) ^ S'.card * (d : ℝ)) := by ring

/-- Dyadic prime count lower bound from Mathlib PNT (`Chebyshev.tendsto_theta_div_atTop`):
for all sufficiently large `X`, `π(2X) - π(X) ≥ X / (4 log (2X))`. -/
theorem primes_in_dyadic_card_ge :
    ∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      (X : ℝ) / (4 * Real.log ((2 * X : ℕ) : ℝ)) ≤
        (((Ioc X (2 * X)).filter Nat.Prime).card : ℝ) := by
  have htend := Chebyshev.tendsto_theta_div_atTop
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨R, hR⟩ := htend (1 / 4) (by norm_num)
  let X₀ : ℕ := max 4 (⌈R⌉₊ + 1)
  refine ⟨X₀, le_max_left _ _, fun X hX => ?_⟩
  have hX4 : 4 ≤ X := le_trans (le_max_left _ _) hX
  have hXR : R ≤ (X : ℝ) := (Nat.le_ceil R).trans (by exact_mod_cast (le_trans (le_max_right _ _) hX |> Nat.le_of_succ_le))
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2XR : R ≤ ((2 * X : ℕ) : ℝ) := hXR.trans (by exact_mod_cast (by omega : X ≤ 2 * X))
  have h1 := hR (X : ℝ) hXR
  have h2 := hR ((2 * X : ℕ) : ℝ) h2XR
  rw [Real.dist_eq, abs_lt] at h1 h2
  have hθX : Chebyshev.theta (X : ℝ) ≤ (5 / 4 : ℝ) * (X : ℝ) := by
    have := (div_lt_iff₀ hXpos).mp (by linarith [h1.2] : Chebyshev.theta (X : ℝ) / (X : ℝ) < 5 / 4)
    linarith
  have hθ2X : (3 / 2 : ℝ) * (X : ℝ) ≤ Chebyshev.theta ((2 * X : ℕ) : ℝ) := by
    have h2Xpos : (0 : ℝ) < ((2 * X : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlt := (lt_div_iff₀ h2Xpos).mp (by linarith [h2.1] : 3 / 4 < Chebyshev.theta ((2 * X : ℕ) : ℝ) / ((2 * X : ℕ) : ℝ))
    have h2cast : ((2 * X : ℕ) : ℝ) = 2 * (X : ℝ) := by push_cast; ring
    linarith
  have hdiff : Chebyshev.theta ((2 * X : ℕ) : ℝ) - Chebyshev.theta (X : ℝ) =
      ∑ p ∈ (Ioc X (2 * X)).filter Nat.Prime, Real.log (p : ℝ) := by
    unfold Chebyshev.theta
    rw [Nat.floor_natCast, Nat.floor_natCast]
    have hsub : (Ioc 0 X).filter Nat.Prime ⊆ (Ioc 0 (2 * X)).filter Nat.Prime :=
      Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (by omega))
    have hsdiff : ((Ioc 0 (2 * X)).filter Nat.Prime) \ ((Ioc 0 X).filter Nat.Prime) =
        (Ioc X (2 * X)).filter Nat.Prime := by
      ext p; simp only [Finset.mem_sdiff, Finset.mem_filter, mem_Ioc]
      constructor
      · rintro ⟨⟨⟨_, h2⟩, hp⟩, hnot⟩
        exact ⟨⟨by by_contra hle; exact hnot ⟨⟨hp.pos, by omega⟩, hp⟩, h2⟩, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩
        exact ⟨⟨⟨by omega, h2⟩, hp⟩, fun ⟨⟨_, hle⟩, _⟩ => by omega⟩
    rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]
  have hlog_pos : 0 < Real.log ((2 * X : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < 2 * X))
  have hsum_ub : ∑ p ∈ (Ioc X (2 * X)).filter Nat.Prime, Real.log (p : ℝ) ≤
      (((Ioc X (2 * X)).filter Nat.Prime).card : ℝ) * Real.log ((2 * X : ℕ) : ℝ) := by
    calc _ ≤ ∑ _p ∈ (Ioc X (2 * X)).filter Nat.Prime, Real.log ((2 * X : ℕ) : ℝ) :=
          Finset.sum_le_sum fun p hp => Real.log_le_log
            (Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos)
            (by exact_mod_cast (mem_Ioc.mp (Finset.mem_filter.mp hp).1).2)
      _ = _ := by simp
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Leng Lemma 7.2 (with multiplier `W ≥ 1`): the union of nonzero `(W * p)`-divisible Bohr
elements over primes `p ∈ (X, 2X]` has density `≥ 16^(-|S'|) / (1024 W^2 (log P)^4)`
in `BohrSet S' r`, independent of `r`. -/
theorem bohr_prime_union_card_ge {P : ℕ} [NeZero P] (hP : 4 ≤ P)
    (S' : Finset (ZMod P)) (h1S : (1 : ZMod P) ∈ S')
    {r : ℝ} (hr : 0 < r) (hr4 : r < 1 / 4) {W X : ℕ} (hW : 1 ≤ W) (hX : 1 ≤ X)
    (hprimes : (X : ℝ) / (4 * Real.log (P : ℝ)) ≤ (((Ioc X (2 * X)).filter Nat.Prime).card : ℝ))
    (hB_big : 2 * (4 : ℝ) ^ S'.card * (W : ℝ) * ((2 * X : ℕ) : ℝ) ≤ ((BohrSet S' r).card : ℝ)) :
    let J := (Ioc X (2 * X)).filter Nat.Prime
    let Bp : ℕ → Finset (ZMod P) := fun p =>
      ((BohrSet S' r).filter (fun x => ((W * p : ℕ) : ℤ) ∣ signedVal P x)).erase 0
    ((BohrSet S' r).card : ℝ) / ((16 : ℝ) ^ S'.card * (W : ℝ) ^ 2 * 1024 * (Real.log (P : ℝ)) ^ 4) ≤
      ((J.biUnion Bp).card : ℝ) := by
  classical
  intro J Bp
  set B := BohrSet S' r
  set A := J.biUnion Bp
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (bohrSet_card_pos S' hr.le)
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < P))
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have hWpos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW
  have hBp_lb : ∀ p ∈ J, (B.card : ℝ) / (4 * (4 : ℝ) ^ S'.card * (W : ℝ) * (X : ℝ)) ≤ ((Bp p).card : ℝ) := by
    intro p hp
    have hpI := mem_Ioc.mp (Finset.mem_filter.mp hp).1
    have hp1 : 1 ≤ W * p := by nlinarith [hpI.1]
    have h71 := bohr_divisible_card_ge S' h1S hr hr4 hp1
    set Bd := B.filter (fun x => ((W * p : ℕ) : ℤ) ∣ signedVal P x)
    have h0mem : (0 : ZMod P) ∈ Bd :=
      Finset.mem_filter.mpr ⟨zero_mem_bohrSet S' hr.le, by simp [signedVal]⟩
    have hcard_er : ((Bp p).card : ℝ) = (Bd.card : ℝ) - 1 := by
      have hc : (Bp p).card = Bd.card - 1 := Finset.card_erase_of_mem h0mem
      rw [hc, Nat.cast_sub (Finset.card_pos.mpr ⟨0, h0mem⟩), Nat.cast_one]
    have hWp_le : ((W * p : ℕ) : ℝ) ≤ (W : ℝ) * ((2 * X : ℕ) : ℝ) := by
      push_cast; gcongr; exact_mod_cast hpI.2
    have hBd_ge : (B.card : ℝ) / ((4 : ℝ) ^ S'.card * ((W : ℝ) * ((2 * X : ℕ) : ℝ))) ≤ (Bd.card : ℝ) :=
      (div_le_div_of_nonneg_left hBpos.le (by positivity)
        (mul_le_mul_of_nonneg_left hWp_le (by positivity))).trans h71
    have hBd_ge2 : (2 : ℝ) ≤ (Bd.card : ℝ) := by
      have : (2 : ℝ) ≤ (B.card : ℝ) / ((4 : ℝ) ^ S'.card * ((W : ℝ) * ((2 * X : ℕ) : ℝ))) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    have hhalf : (Bd.card : ℝ) / 2 ≤ ((Bp p).card : ℝ) := by linarith
    have heq : (B.card : ℝ) / (4 * (4 : ℝ) ^ S'.card * (W : ℝ) * (X : ℝ)) =
        ((B.card : ℝ) / ((4 : ℝ) ^ S'.card * ((W : ℝ) * ((2 * X : ℕ) : ℝ)))) / 2 := by
      push_cast; field_simp [hXpos.ne', hWpos.ne']; ring
    rw [heq]; linarith
  let mult : ZMod P → ℝ := fun x => ∑ p ∈ J, if x ∈ Bp p then (1 : ℝ) else 0
  have h1st : (B.card : ℝ) / (16 * (4 : ℝ) ^ S'.card * (W : ℝ) * Real.log (P : ℝ)) ≤ ∑ x ∈ B, mult x := by
    have hswap : ∑ x ∈ B, mult x = ∑ p ∈ J, ((Bp p).card : ℝ) := by
      dsimp only [mult]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_filter]
      have hsub : B.filter (fun x => x ∈ Bp p) = Bp p := by
        ext x; simp only [Finset.mem_filter, Bp, Finset.mem_erase]
        exact ⟨fun h => h.2, fun h => ⟨h.2.1, h⟩⟩
      rw [hsub]; simp
    rw [hswap]
    calc (B.card : ℝ) / (16 * (4 : ℝ) ^ S'.card * (W : ℝ) * Real.log (P : ℝ))
        = ((X : ℝ) / (4 * Real.log (P : ℝ))) *
            ((B.card : ℝ) / (4 * (4 : ℝ) ^ S'.card * (W : ℝ) * (X : ℝ))) := by
          field_simp [hXpos.ne', hWpos.ne', hlogP_pos.ne']; ring
      _ ≤ (J.card : ℝ) * ((B.card : ℝ) / (4 * (4 : ℝ) ^ S'.card * (W : ℝ) * (X : ℝ))) :=
          mul_le_mul_of_nonneg_right hprimes (by positivity)
      _ = ∑ _p ∈ J, ((B.card : ℝ) / (4 * (4 : ℝ) ^ S'.card * (W : ℝ) * (X : ℝ))) := by simp
      _ ≤ ∑ p ∈ J, ((Bp p).card : ℝ) := Finset.sum_le_sum hBp_lb
  have hmult_le : ∀ x ∈ B, mult x ≤ 2 * Real.log (P : ℝ) := by
    intro x _
    by_cases hx0 : x = 0
    · subst hx0
      have hz : mult 0 = 0 := Finset.sum_eq_zero fun p _ => by simp [Bp]
      rw [hz]; positivity
    · set m : ℕ := (signedVal P x).natAbs
      have hm_pos : 1 ≤ m := by
        have hne : signedVal P x ≠ 0 := fun h0 => hx0 (by rw [← signedVal_cast_zmod P x, h0, Int.cast_zero])
        exact Int.natAbs_pos.mpr hne
      have hm_lt : m ≤ P := by
        have habs := abs_signedVal_le_mul_bohrNorm h1S x
        have hbn : bohrNorm S' x ≤ 1 / 2 := (bohrNorm_le_iff_mem_bohrSet S' (by norm_num) x).mpr
          (by rw [bohrSet_eq_univ_of_half_le S' le_rfl]; exact Finset.mem_univ x)
        have h1 : (m : ℝ) ≤ (P : ℝ) := by
          have : (m : ℝ) = |(signedVal P x : ℝ)| := by
            dsimp only [m]; rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          nlinarith [show (0 : ℝ) < (P : ℝ) by exact_mod_cast (by omega : 0 < P)]
        exact_mod_cast h1
      have hsub_pf : J.filter (fun p => x ∈ Bp p) ⊆ m.primeFactors := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpJ, hxBp⟩
        have hpp : p.Prime := (Finset.mem_filter.mp hpJ).2
        have hdvdZ : ((W * p : ℕ) : ℤ) ∣ signedVal P x :=
          (Finset.mem_filter.mp (Finset.mem_erase.mp hxBp).2).2
        have hp_dvd_m : p ∣ m := by
          have h1 : (p : ℤ) ∣ signedVal P x := (Int.natCast_dvd_natCast.mpr (dvd_mul_left p W)).trans hdvdZ
          exact Int.natCast_dvd.mp h1
        exact Nat.mem_primeFactors.mpr ⟨hpp, hp_dvd_m, by omega⟩
      have hpow2 : 2 ^ m.primeFactors.card ≤ P := by
        calc 2 ^ m.primeFactors.card = ∏ _p ∈ m.primeFactors, 2 := by simp
          _ ≤ ∏ p ∈ m.primeFactors, p := by
              gcongr with p hp; exact (Nat.prime_of_mem_primeFactors hp).two_le
          _ ≤ m := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)
          _ ≤ P := hm_lt
      have hcard_log : (m.primeFactors.card : ℝ) ≤ 2 * Real.log (P : ℝ) := by
        have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ m.primeFactors.card)
          (by exact_mod_cast hpow2 : ((2 : ℝ) ^ m.primeFactors.card) ≤ (P : ℝ))
        rw [Real.log_pow] at hlog
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
          rw [Real.le_log_iff_exp_le (by norm_num)]
          have hsq : (Real.exp (1 / 2)) ^ 2 ≤ (2 : ℝ) ^ 2 := by
            rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num]
            linarith [Real.exp_one_lt_d9]
          nlinarith [Real.exp_pos (1 / 2)]
        nlinarith [Nat.cast_nonneg (α := ℝ) m.primeFactors.card]
      calc mult x = ((J.filter (fun p => x ∈ Bp p)).card : ℝ) := by
            dsimp only [mult]; rw [← Finset.sum_filter]; simp
        _ ≤ (m.primeFactors.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub_pf
        _ ≤ 2 * Real.log (P : ℝ) := hcard_log
  have h2nd : ∑ x ∈ B, (mult x) ^ 2 ≤ 4 * (B.card : ℝ) * (Real.log (P : ℝ)) ^ 2 := by
    calc ∑ x ∈ B, (mult x) ^ 2
        ≤ ∑ _x ∈ B, (2 * Real.log (P : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun x hx => pow_le_pow_left₀
            (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) (hmult_le x hx) 2
      _ = 4 * (B.card : ℝ) * (Real.log (P : ℝ)) ^ 2 := by simp; ring
  have hA_sub : A ⊆ B := Finset.biUnion_subset.mpr fun p _ x hx => (Finset.mem_filter.mp (Finset.mem_erase.mp hx).2).1
  have hsum_A : ∑ x ∈ B, mult x = ∑ x ∈ A, mult x := by
    symm; refine Finset.sum_subset hA_sub fun x _ hxA => Finset.sum_eq_zero fun p hp => ?_
    exact ite_eq_right fun h => hxA (Finset.mem_biUnion.mpr ⟨p, hp, h⟩)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) mult
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have h2nd_A : ∑ x ∈ A, (mult x) ^ 2 ≤ 4 * (B.card : ℝ) * (Real.log (P : ℝ)) ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun _ _ _ => sq_nonneg _).trans h2nd
  have hsq_lb : ((B.card : ℝ) / (16 * (4 : ℝ) ^ S'.card * (W : ℝ) * Real.log (P : ℝ))) ^ 2 ≤
      (A.card : ℝ) * (4 * (B.card : ℝ) * (Real.log (P : ℝ)) ^ 2) := by
    calc _ ≤ (∑ x ∈ A, mult x) ^ 2 := by rw [← hsum_A]; exact pow_le_pow_left₀ (by positivity) h1st 2
      _ ≤ (A.card : ℝ) * ∑ x ∈ A, (mult x) ^ 2 := hcs
      _ ≤ (A.card : ℝ) * (4 * (B.card : ℝ) * (Real.log (P : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left h2nd_A (Nat.cast_nonneg _)
  have hpow16 : ((4 : ℝ) ^ S'.card) ^ 2 = (16 : ℝ) ^ S'.card := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hden_pos : (0 : ℝ) < (16 : ℝ) ^ S'.card * (W : ℝ) ^ 2 * 1024 * (Real.log (P : ℝ)) ^ 4 := by positivity
  rw [div_le_iff₀ hden_pos]
  have hstep : (B.card : ℝ) ^ 2 ≤
      (A.card : ℝ) * ((16 : ℝ) ^ S'.card * (W : ℝ) ^ 2 * 1024 * (Real.log (P : ℝ)) ^ 4) * (B.card : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hsq_lb
      (show 0 ≤ (16 * (4 : ℝ) ^ S'.card * (W : ℝ) * Real.log (P : ℝ)) ^ 2 by positivity)
    have hL : ((B.card : ℝ) / (16 * (4 : ℝ) ^ S'.card * (W : ℝ) * Real.log (P : ℝ))) ^ 2 *
        (16 * (4 : ℝ) ^ S'.card * (W : ℝ) * Real.log (P : ℝ)) ^ 2 = (B.card : ℝ) ^ 2 := by
      field_simp [hWpos.ne', hlogP_pos.ne']
    have hR : (A.card : ℝ) * (4 * (B.card : ℝ) * (Real.log (P : ℝ)) ^ 2) *
        (16 * (4 : ℝ) ^ S'.card * (W : ℝ) * Real.log (P : ℝ)) ^ 2 =
        (A.card : ℝ) * ((16 : ℝ) ^ S'.card * (W : ℝ) ^ 2 * 1024 * (Real.log (P : ℝ)) ^ 4) * (B.card : ℝ) := by
      rw [← hpow16]; ring
    linarith
  nlinarith

end

end MrtTt2018
