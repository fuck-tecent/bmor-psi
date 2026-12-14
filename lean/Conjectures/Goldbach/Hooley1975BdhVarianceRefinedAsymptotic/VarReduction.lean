import Mathlib
import Conjectures.Goldbach.BarbanDavenportHalberstam1966PrimesApVariance
import Conjectures.Goldbach.EstermannAlmostAllPolylog
import Conjectures.Goldbach.Montgomery1970PrimesApVarianceAsymptotic.TotientSums
import Conjectures.Goldbach.Montgomery1970PrimesApVarianceAsymptotic.MainTerm
import Conjectures.Goldbach.Montgomery1970PrimesApVarianceAsymptotic.TwinPrimeL2
import Conjectures.Goldbach.Hooley1975BdhVarianceRefinedAsymptotic.OffDiagAndDiag

/-!
Variance reduction for Hooley (1975) refined Barban-Davenport-Halberstam asymptotic.

Reduces the full von Mangoldt AP variance asymptotic with refined secondary term
`Q * X * log Q - (1 + c_off) * Q * X + O_A(Q^(5/4) * X^(3/4) + X^2 * (log X)^(-A))`
to the divisor-sum asymptotic for the truncated off-diagonal main term `Mdiv`.
-/

namespace Conjectures.Goldbach.Hooley1975BdhVarianceRefinedAsymptoticAux
noncomputable section

open Finset Filter
open scoped BigOperators Classical Topology
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open Conjectures.Goldbach.Montgomery1970PrimesApVarianceAsymptoticAux

private def psiAP (N q a : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = a % q), ArithmeticFunction.vonMangoldt n

private def thetaAP (N q a : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = a % q), GoldbachMajorArc.primeWeight n

private def varPsi (N q : ℕ) : ℝ :=
  ∑ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q),
    (psiAP N q a - (N : ℝ) / (q.totient : ℝ)) ^ 2

private def varTheta (N q : ℕ) : ℝ :=
  ∑ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q),
    (thetaAP N q a - (N : ℝ) / (q.totient : ℝ)) ^ 2

private lemma coprime_Icc_card (q : ℕ) (hq : 1 ≤ q) :
    ((Finset.Icc 1 q).filter (fun a => a.Coprime q)).card = q.totient := by
  rw [Nat.totient_eq_card_coprime]
  refine Finset.card_bij (fun a _ => a % q) ?_ ?_ ?_
  · intro a ha
    obtain ⟨_, hcop⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a hq), ?_⟩
    rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hcop.gcd_eq_one
  · intro a₁ ha₁ a₂ ha₂ heq
    obtain ⟨ha1, hc1⟩ := Finset.mem_filter.mp ha₁
    obtain ⟨ha2, hc2⟩ := Finset.mem_filter.mp ha₂
    obtain ⟨h1l, h1r⟩ := Finset.mem_Icc.mp ha1
    obtain ⟨h2l, h2r⟩ := Finset.mem_Icc.mp ha2
    rcases eq_or_lt_of_le hq with rfl | hq2
    · omega
    · have hne1 : a₁ ≠ q := by rintro rfl; simp [Nat.Coprime] at hc1; omega
      have hne2 : a₂ ≠ q := by rintro rfl; simp [Nat.Coprime] at hc2; omega
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
  · intro r hr
    obtain ⟨hrq, hcop⟩ := Finset.mem_filter.mp hr
    have hlt : r < q := Finset.mem_range.mp hrq
    by_cases hr0 : r = 0
    · subst hr0
      have hq1 : q = 1 := by simpa [Nat.Coprime] using hcop
      subst hq1
      exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, by simp⟩, by simp⟩
    · exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hlt.le⟩, hcop.symm⟩,
        Nat.mod_eq_of_lt hlt⟩

private lemma sum_coprime_Icc_eq_range (q : ℕ) (hq : 1 ≤ q) (g : ℕ → ℝ) :
    (∑ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q), g (a % q)) =
      ∑ r ∈ (Finset.range q).filter (fun r => r.Coprime q), g r := by
  refine Finset.sum_bij (fun a _ => a % q) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    obtain ⟨_, hcop⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a hq), ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hcop.gcd_eq_one
  · intro a₁ ha₁ a₂ ha₂ heq
    obtain ⟨ha1, hc1⟩ := Finset.mem_filter.mp ha₁
    obtain ⟨ha2, hc2⟩ := Finset.mem_filter.mp ha₂
    obtain ⟨h1l, h1r⟩ := Finset.mem_Icc.mp ha1
    obtain ⟨h2l, h2r⟩ := Finset.mem_Icc.mp ha2
    rcases eq_or_lt_of_le hq with rfl | hq2
    · omega
    · have hne1 : a₁ ≠ q := by rintro rfl; simp [Nat.Coprime] at hc1; omega
      have hne2 : a₂ ≠ q := by rintro rfl; simp [Nat.Coprime] at hc2; omega
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
  · intro r hr
    obtain ⟨hrq, hcop⟩ := Finset.mem_filter.mp hr
    have hlt : r < q := Finset.mem_range.mp hrq
    by_cases hr0 : r = 0
    · subst hr0
      have hq1 : q = 1 := by simpa [Nat.Coprime] using hcop
      subst hq1
      exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, by simp⟩, by simp⟩
    · exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hlt.le⟩, hcop⟩,
        Nat.mod_eq_of_lt hlt⟩

private lemma sum_coprime_classes_eq (N q : ℕ) (hq : 1 ≤ q) (f : ℕ → ℝ) :
    (∑ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q),
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = a % q), f n) =
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime q), f n := by
  rw [sum_coprime_Icc_eq_range q hq
    (fun r => ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = r), f n)]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.Icc 1 N).filter (fun n => n.Coprime q))
    (t := (Finset.range q).filter (fun r => r.Coprime q))
    (g := fun n => n % q)
    (fun n hn => by
      obtain ⟨_, hcop⟩ := Finset.mem_filter.mp hn
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hq), ?_⟩
      rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
      exact hcop.gcd_eq_one) f
  rw [← hfib]
  refine Finset.sum_congr rfl fun r hr => Finset.sum_congr ?_ (fun _ _ => rfl)
  ext n
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hn, hmod⟩
    have hcop_r : r.Coprime q := (Finset.mem_filter.mp hr).2
    refine ⟨⟨hn, ?_⟩, hmod⟩
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod]
    exact hcop_r.gcd_eq_one
  · rintro ⟨⟨hn, _⟩, hmod⟩; exact ⟨hn, hmod⟩

private lemma sum_coprime_sq_expand (N q : ℕ) (hq : 1 ≤ q) (f : ℕ → ℝ) :
    (∑ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q),
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = a % q), f n) ^ 2) =
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime q), (f n) ^ 2) +
      2 * ∑ k ∈ Finset.Icc 1 (N / q),
        ∑ n ∈ (Finset.Icc 1 (N - q * k)).filter (fun n => n.Coprime q), f n * f (n + q * k) := by
  have hsq (S : Finset ℕ) :
      (∑ n ∈ S, f n) ^ 2 = (∑ n ∈ S, (f n) ^ 2) +
        2 * ∑ m ∈ S, ∑ n ∈ S.filter (fun n => m < n), f m * f n := by
    rw [sq, Finset.sum_mul_sum]
    have h1 (m : ℕ) (hm : m ∈ S) :
        ∑ n ∈ S, f m * f n = (f m) ^ 2 +
          (∑ n ∈ S.filter (fun n => m < n), f m * f n) +
          (∑ n ∈ S.filter (fun n => n < m), f m * f n) := by
      have hdisj1 : Disjoint ({m} : Finset ℕ) (S.filter (fun n => m < n)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        have := Finset.mem_singleton.mp hx1; have := (Finset.mem_filter.mp hx2).2; omega
      have hdisj2 : Disjoint ({m} ∪ S.filter (fun n => m < n)) (S.filter (fun n => n < m)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        have hlt := (Finset.mem_filter.mp hx2).2
        rcases Finset.mem_union.mp hx1 with h1 | h2
        · have := Finset.mem_singleton.mp h1; omega
        · have := (Finset.mem_filter.mp h2).2; omega
      have hunion : ({m} ∪ S.filter (fun n => m < n)) ∪ S.filter (fun n => n < m) = S := by
        ext x
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter]
        constructor
        · rintro ((rfl | ⟨hx, _⟩) | ⟨hx, _⟩) <;> assumption
        · intro hx
          rcases lt_trichotomy x m with hlt | rfl | hgt
          · exact Or.inr ⟨hx, hlt⟩
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr ⟨hx, hgt⟩)
      calc ∑ n ∈ S, f m * f n
          = ∑ n ∈ ({m} ∪ S.filter (fun n => m < n)) ∪ S.filter (fun n => n < m), f m * f n := by
            rw [hunion]
        _ = (f m) ^ 2 + (∑ n ∈ S.filter (fun n => m < n), f m * f n) +
              (∑ n ∈ S.filter (fun n => n < m), f m * f n) := by
            rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton, sq]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hsym : (∑ m ∈ S, ∑ n ∈ S.filter (fun n => n < m), f m * f n) =
        ∑ m ∈ S, ∑ n ∈ S.filter (fun n => m < n), f m * f n := by
      calc ∑ m ∈ S, ∑ n ∈ S.filter (fun n => n < m), f m * f n
          = ∑ p ∈ S.sigma (fun m => S.filter (fun n => n < m)), f p.1 * f p.2 :=
            (Finset.sum_sigma S (fun m => S.filter (fun n => n < m)) (fun p => f p.1 * f p.2)).symm
        _ = ∑ p ∈ S.sigma (fun m => S.filter (fun n => m < n)), f p.1 * f p.2 := by
            refine Finset.sum_nbij' (fun p => ⟨p.2, p.1⟩) (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
            · rintro ⟨m, n⟩ hp
              simp only [Finset.mem_sigma, Finset.mem_filter] at hp ⊢
              exact ⟨hp.2.1, hp.1, hp.2.2⟩
            · rintro ⟨m, n⟩ hp
              simp only [Finset.mem_sigma, Finset.mem_filter] at hp ⊢
              exact ⟨hp.2.1, hp.1, hp.2.2⟩
            · intro _ _; rfl
            · intro _ _; rfl
            · rintro ⟨m, n⟩ _; exact mul_comm (f m) (f n)
        _ = ∑ m ∈ S, ∑ n ∈ S.filter (fun n => m < n), f m * f n :=
            Finset.sum_sigma S (fun m => S.filter (fun n => m < n)) (fun p => f p.1 * f p.2)
    linarith
  simp_rw [hsq]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_coprime_classes_eq N q hq (fun n => (f n) ^ 2)]
  congr 2
  rw [sum_coprime_Icc_eq_range q hq
    (fun r => ∑ m ∈ (Finset.Icc 1 N).filter (fun n => n % q = r),
      ∑ n ∈ ((Finset.Icc 1 N).filter (fun n => n % q = r)).filter (fun n => m < n), f m * f n)]
  let A := ((Finset.range q).filter (fun r => r.Coprime q)).sigma
    (fun r => ((Finset.Icc 1 N).filter (fun m => m % q = r)).sigma
      (fun m => ((Finset.Icc 1 N).filter (fun n => n % q = r)).filter (fun n => m < n)))
  let B := (Finset.Icc 1 (N / q)).sigma
    (fun k => (Finset.Icc 1 (N - q * k)).filter (fun m => m.Coprime q))
  calc ∑ r ∈ (Finset.range q).filter (fun r => r.Coprime q),
        ∑ m ∈ (Finset.Icc 1 N).filter (fun n => n % q = r),
          ∑ n ∈ ((Finset.Icc 1 N).filter (fun n => n % q = r)).filter (fun n => m < n), f m * f n
      = ∑ p ∈ A, f p.2.1 * f p.2.2 := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_sigma]
    _ = ∑ p ∈ B, f p.2 * f (p.2 + q * p.1) := by
        refine Finset.sum_nbij'
          (fun p => ⟨(p.2.2 - p.2.1) / q, p.2.1⟩)
          (fun p => ⟨p.2 % q, ⟨p.2, p.2 + q * p.1⟩⟩) ?_ ?_ ?_ ?_ ?_
        · rintro ⟨r, ⟨m, n⟩⟩ hp
          simp only [A, B, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range,
            Finset.mem_Icc] at hp ⊢
          obtain ⟨⟨hrq, hcopr⟩, ⟨⟨hm1, hmN⟩, hmmod⟩, ⟨⟨hn1, hnN⟩, hnmod⟩, hmn⟩ := hp
          have hdvd : q ∣ n - m := by
            have hmodeq : m ≡ n [MOD q] := hmmod.trans hnmod.symm
            exact (Nat.modEq_iff_dvd' hmn.le).mp hmodeq
          have hk_mul : q * ((n - m) / q) = n - m := Nat.mul_div_cancel' hdvd
          have hk1 : 1 ≤ (n - m) / q := by
            by_contra h0; push Not at h0
            have hz : (n - m) / q = 0 := Nat.lt_one_iff.mp h0
            rw [hz, mul_zero] at hk_mul; omega
          have hkN : (n - m) / q ≤ N / q :=
            (Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm, hk_mul]; omega)
          have hcopm : m.Coprime q := by
            rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmmod]
            exact hcopr.gcd_eq_one
          exact ⟨⟨hk1, hkN⟩, ⟨hm1, by omega⟩, hcopm⟩
        · rintro ⟨k, m⟩ hp
          simp only [A, B, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range,
            Finset.mem_Icc] at hp ⊢
          obtain ⟨⟨hk1, hkN⟩, ⟨hm1, hmk⟩, hcopm⟩ := hp
          have hqk : q * k ≤ N := by
            have := (Nat.le_div_iff_mul_le hq).mp hkN; rwa [mul_comm] at this
          have hcop_mod : (m % q).Coprime q := by
            rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
            exact hcopm.gcd_eq_one
          have hmod_add : (m + q * k) % q = m % q := by simp
          exact ⟨⟨Nat.mod_lt m hq, hcop_mod⟩, ⟨⟨hm1, by omega⟩, trivial⟩,
            ⟨⟨by omega, by omega⟩, hmod_add⟩, by nlinarith⟩
        · rintro ⟨r, ⟨m, n⟩⟩ hp
          simp only [A, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hp
          obtain ⟨_, ⟨_, hmmod⟩, ⟨_, hnmod⟩, hmn⟩ := hp
          have hdvd : q ∣ n - m := (Nat.modEq_iff_dvd' hmn.le).mp (hmmod.trans hnmod.symm)
          have hk_mul : q * ((n - m) / q) = n - m := Nat.mul_div_cancel' hdvd
          ext
          · exact hmmod
          · simp only [heq_eq_eq]
            ext
            · rfl
            · simp only [heq_eq_eq]; omega
        · rintro ⟨k, m⟩ _
          ext
          · simp [Nat.mul_div_cancel_left k hq]
          · simp
        · rintro ⟨r, ⟨m, n⟩⟩ hp
          simp only [A, Finset.mem_sigma, Finset.mem_filter] at hp
          obtain ⟨_, ⟨_, hmmod⟩, ⟨_, hnmod⟩, hmn⟩ := hp
          have hdvd : q ∣ n - m := (Nat.modEq_iff_dvd' hmn.le).mp (hmmod.trans hnmod.symm)
          have hk_mul : q * ((n - m) / q) = n - m := Nat.mul_div_cancel' hdvd
          dsimp only
          have hneq : m + q * ((n - m) / q) = n := by omega
          rw [hneq]
    _ = ∑ k ∈ Finset.Icc 1 (N / q),
          ∑ n ∈ (Finset.Icc 1 (N - q * k)).filter (fun n => n.Coprime q), f n * f (n + q * k) :=
        Finset.sum_sigma (Finset.Icc 1 (N / q))
          (fun k => (Finset.Icc 1 (N - q * k)).filter (fun m => m.Coprime q))
          (fun p => f p.2 * f (p.2 + q * p.1))

private lemma primeWeight_offDiag_coprime_eq (N q k : ℕ) (hq : 1 ≤ q) (hk : 1 ≤ k) :
    (∑ n ∈ (Finset.Icc 1 (N - q * k)).filter (fun n => n.Coprime q),
      GoldbachMajorArc.primeWeight n * GoldbachMajorArc.primeWeight (n + q * k)) =
      twinCorr N (q * k) := by
  unfold twinCorr
  refine Finset.sum_subset (Finset.filter_subset _ _) fun n _ hnot => ?_
  by_cases hp1 : n.Prime
  · by_cases hp2 : (n + q * k).Prime
    · exfalso
      have hncop : ¬ n.Coprime q := fun hc => hnot (Finset.mem_filter.mpr ⟨by assumption, hc⟩)
      have hndvd : n ∣ q := by
        by_contra hnd
        exact hncop (hp1.coprime_iff_not_dvd.mpr hnd)
      have hdvd2 : n ∣ n + q * k := dvd_add dvd_rfl (dvd_mul_of_dvd_left hndvd k)
      rcases (Nat.dvd_prime hp2).mp hdvd2 with h1 | heq
      · exact hp1.ne_one h1
      · have hpos : 0 < q * k := Nat.mul_pos hq hk
        omega
    · simp [GoldbachMajorArc.primeWeight, hp2]
  · simp [GoldbachMajorArc.primeWeight, hp1]

private lemma sum_noncoprime_primeWeight_le (N q : ℕ) (hq : 1 ≤ q) :
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Coprime q), GoldbachMajorArc.primeWeight n) ≤
      Real.log (q : ℝ) := by
  have hsub : (Finset.Icc 1 N).filter (fun n => ¬ n.Coprime q ∧ n.Prime) ⊆ q.primeFactors := by
    intro p hp
    obtain ⟨_, hncop, hpr⟩ := Finset.mem_filter.mp hp
    have hdvd : p ∣ q := by
      by_contra hnd; exact hncop (hpr.coprime_iff_not_dvd.mpr hnd)
    exact Nat.mem_primeFactors.mpr ⟨hpr, hdvd, by omega⟩
  have hrew :
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Coprime q), GoldbachMajorArc.primeWeight n) =
      ∑ p ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Coprime q ∧ n.Prime), Real.log (p : ℝ) := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold GoldbachMajorArc.primeWeight
    by_cases h1 : ¬ n.Coprime q <;> by_cases h2 : n.Prime <;> simp [h1, h2]
  rw [hrew]
  calc ∑ p ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Coprime q ∧ n.Prime), Real.log (p : ℝ)
      ≤ ∑ p ∈ q.primeFactors, Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
          Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
    _ = Real.log (∏ p ∈ q.primeFactors, (p : ℝ)) := by
        rw [Real.log_prod fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero]
    _ ≤ Real.log (q : ℝ) := by
        rw [← Nat.cast_prod]
        have hprod_pos : 0 < ∏ p ∈ q.primeFactors, p :=
          Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
        have hprod_le : ∏ p ∈ q.primeFactors, p ≤ q :=
          Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
        exact Real.log_le_log (by exact_mod_cast hprod_pos) (by exact_mod_cast hprod_le)

private lemma sum_noncoprime_primeWeight_sq_le (N q : ℕ) (hN : 1 ≤ N) (hq : 1 ≤ q) :
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Coprime q),
      (GoldbachMajorArc.primeWeight n) ^ 2) ≤ Real.log (N : ℝ) * Real.log (q : ℝ) := by
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hpw_nn (n : ℕ) : 0 ≤ GoldbachMajorArc.primeWeight n := by
    unfold GoldbachMajorArc.primeWeight
    split_ifs with hp
    · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
    · exact le_rfl
  calc ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Coprime q), (GoldbachMajorArc.primeWeight n) ^ 2
      ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Coprime q),
          Real.log (N : ℝ) * GoldbachMajorArc.primeWeight n := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hnN : n ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
        rw [sq]
        refine mul_le_mul_of_nonneg_right ?_ (hpw_nn n)
        unfold GoldbachMajorArc.primeWeight
        split_ifs with hp
        · exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hnN)
        · exact hlogN
    _ = Real.log (N : ℝ) * ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Coprime q),
          GoldbachMajorArc.primeWeight n := (Finset.mul_sum ..).symm
    _ ≤ Real.log (N : ℝ) * Real.log (q : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_noncoprime_primeWeight_le N q hq) hlogN

private lemma divisors_card_le_two_sqrt (h : ℕ) (hh : 1 ≤ h) :
    (h.divisors.card : ℝ) ≤ 2 * Real.sqrt (h : ℝ) := by
  let s := Nat.sqrt h
  have hsub : h.divisors ⊆ Finset.Icc 1 s ∪ (Finset.Icc 1 s).image (fun k => h / k) := by
    intro d hd
    have hdvd : d ∣ h := Nat.dvd_of_mem_divisors hd
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd hh
    by_cases hds : d ≤ s
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hd1, hds⟩)
    · apply Finset.mem_union_right
      have hqs : h / d ≤ s := by
        by_contra hgt
        have h1 : s + 1 ≤ d := by omega
        have h2 : s + 1 ≤ h / d := by omega
        have hmul : (s + 1) * (s + 1) ≤ d * (h / d) := Nat.mul_le_mul h1 h2
        rw [Nat.mul_div_cancel' hdvd] at hmul
        have hlt := Nat.lt_succ_sqrt h
        nlinarith
      have hq1 : 1 ≤ h / d := Nat.div_pos (Nat.le_of_dvd hh hdvd) hd1
      exact Finset.mem_image.mpr
        ⟨h / d, Finset.mem_Icc.mpr ⟨hq1, hqs⟩, Nat.div_div_self hdvd (by omega)⟩
  have hcard : h.divisors.card ≤ 2 * s := by
    calc h.divisors.card
        ≤ (Finset.Icc 1 s ∪ (Finset.Icc 1 s).image (fun k => h / k)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 s).card + ((Finset.Icc 1 s).image (fun k => h / k)).card :=
          Finset.card_union_le _ _
      _ ≤ (Finset.Icc 1 s).card + (Finset.Icc 1 s).card :=
          Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * s := by simp; ring
  have hs_le : (s : ℝ) ≤ Real.sqrt (h : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    have hsq : s * s ≤ h := Nat.sqrt_le h
    rw [sq]; exact_mod_cast hsq
  have hcardR : (h.divisors.card : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hcard
  linarith

private lemma sum_psi_sub_theta_sq_le (N Q : ℕ) (hN : 1 ≤ N) (hQN : Q ≤ N) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q),
      (psiAP N q a - thetaAP N q a) ^ 2) ≤
      20 * (N : ℝ) * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
  let E : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - GoldbachMajorArc.primeWeight n
  have hE_nn (n : ℕ) : 0 ≤ E n := by
    dsimp [E]; unfold GoldbachMajorArc.primeWeight
    split_ifs with hp
    · rw [ArithmeticFunction.vonMangoldt_apply_prime hp, sub_self]
    · rw [sub_zero]; exact ArithmeticFunction.vonMangoldt_nonneg
  have hE_le (n : ℕ) (hn : n ∈ Finset.Icc 1 N) : E n ≤ Real.log (N : ℝ) := by
    have h1 : E n ≤ ArithmeticFunction.vonMangoldt n := by
      dsimp [E]; unfold GoldbachMajorArc.primeWeight
      split_ifs with hp
      · linarith [Real.log_nonneg (by exact_mod_cast hp.one_le : (1 : ℝ) ≤ (n : ℝ))]
      · linarith
    have h2 : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log
    have h3 : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
        (by exact_mod_cast (Finset.mem_Icc.mp hn).2)
    linarith
  have hsumE : ∑ n ∈ Finset.Icc 1 N, E n ≤ 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
    have heq : ∑ n ∈ Finset.Icc 1 N, E n = Chebyshev.psi (N : ℝ) - Chebyshev.theta (N : ℝ) := by
      dsimp [E]
      rw [Finset.sum_sub_distrib, Chebyshev.psi, Chebyshev.theta, Nat.floor_natCast]
      congr 1
      rw [Finset.sum_filter]
      rfl
    rw [heq]
    exact Chebyshev.psi_sub_theta_le (by exact_mod_cast hN)
  have hsumE_sq : ∑ n ∈ Finset.Icc 1 N, (E n) ^ 2 ≤
      2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
    calc ∑ n ∈ Finset.Icc 1 N, (E n) ^ 2
        ≤ ∑ n ∈ Finset.Icc 1 N, Real.log (N : ℝ) * E n := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [sq]; exact mul_le_mul_of_nonneg_right (hE_le n hn) (hE_nn n)
      _ = Real.log (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, E n := (Finset.mul_sum ..).symm
      _ ≤ Real.log (N : ℝ) * (2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hsumE hlogN
      _ = 2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring
  have hrew : ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q),
        (psiAP N q a - thetaAP N q a) ^ 2 =
      (∑ q ∈ Finset.Icc 1 Q, ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime q), (E n) ^ 2) +
      2 * ∑ q ∈ Finset.Icc 1 Q, ∑ k ∈ Finset.Icc 1 (N / q),
        ∑ n ∈ (Finset.Icc 1 (N - q * k)).filter (fun n => n.Coprime q), E n * E (n + q * k) := by
    have hq_eq (q : ℕ) (hq : q ∈ Finset.Icc 1 Q) :
        ∑ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q), (psiAP N q a - thetaAP N q a) ^ 2 =
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime q), (E n) ^ 2) +
        2 * ∑ k ∈ Finset.Icc 1 (N / q),
          ∑ n ∈ (Finset.Icc 1 (N - q * k)).filter (fun n => n.Coprime q), E n * E (n + q * k) := by
      have hsub_eq (a : ℕ) : psiAP N q a - thetaAP N q a =
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = a % q), E n := by
        unfold psiAP thetaAP; dsimp [E]; rw [Finset.sum_sub_distrib]
      simp_rw [hsub_eq]
      exact sum_coprime_sq_expand N q (Finset.mem_Icc.mp hq).1 E
    rw [Finset.sum_congr rfl hq_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hrew]
  have hdiag :
      (∑ q ∈ Finset.Icc 1 Q, ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime q), (E n) ^ 2) ≤
      2 * (N : ℝ) * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    calc ∑ q ∈ Finset.Icc 1 Q, ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime q), (E n) ^ 2
        ≤ ∑ _q ∈ Finset.Icc 1 Q, ∑ n ∈ Finset.Icc 1 N, (E n) ^ 2 :=
          Finset.sum_le_sum fun _ _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => sq_nonneg _)
      _ = (Q : ℝ) * ∑ n ∈ Finset.Icc 1 N, (E n) ^ 2 := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2) :=
          mul_le_mul (by exact_mod_cast hQN) hsumE_sq
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg N)
      _ = 2 * (N : ℝ) * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring
  have hoff : (∑ q ∈ Finset.Icc 1 Q, ∑ k ∈ Finset.Icc 1 (N / q),
        ∑ n ∈ (Finset.Icc 1 (N - q * k)).filter (fun n => n.Coprime q), E n * E (n + q * k)) ≤
      8 * (N : ℝ) * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    have hdrop : (∑ q ∈ Finset.Icc 1 Q, ∑ k ∈ Finset.Icc 1 (N / q),
          ∑ n ∈ (Finset.Icc 1 (N - q * k)).filter (fun n => n.Coprime q), E n * E (n + q * k)) ≤
        ∑ q ∈ Finset.Icc 1 Q, ∑ k ∈ Finset.Icc 1 (N / q),
          ∑ n ∈ Finset.Icc 1 (N - q * k), E n * E (n + q * k) :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun n _ _ => mul_nonneg (hE_nn n) (hE_nn _))
    refine hdrop.trans ?_
    let f : ℕ → ℝ := fun h => ∑ n ∈ Finset.Icc 1 (N - h), E n * E (n + h)
    have hf_nn (h : ℕ) : 0 ≤ f h := Finset.sum_nonneg fun n _ => mul_nonneg (hE_nn n) (hE_nn _)
    have hreindex : ∑ q ∈ Finset.Icc 1 Q, ∑ k ∈ Finset.Icc 1 (N / q), f (q * k) =
        ∑ h ∈ Finset.Icc 1 N, (((Finset.Icc 1 Q).filter (fun q => q ∣ h)).card : ℝ) * f h := by
      have hfib : ∑ q ∈ Finset.Icc 1 Q, ∑ k ∈ Finset.Icc 1 (N / q), f (q * k) =
          ∑ h ∈ Finset.Icc 1 N, ∑ _q ∈ (Finset.Icc 1 Q).filter (fun q => q ∣ h), f h := by
        calc ∑ q ∈ Finset.Icc 1 Q, ∑ k ∈ Finset.Icc 1 (N / q), f (q * k)
            = ∑ p ∈ (Finset.Icc 1 Q).sigma (fun q => Finset.Icc 1 (N / q)), f (p.1 * p.2) :=
              (Finset.sum_sigma (Finset.Icc 1 Q) (fun q => Finset.Icc 1 (N / q))
                (fun p => f (p.1 * p.2))).symm
          _ = ∑ p ∈ (Finset.Icc 1 N).sigma (fun h => (Finset.Icc 1 Q).filter (fun q => q ∣ h)),
                f p.1 := by
              refine Finset.sum_nbij' (fun p => ⟨p.1 * p.2, p.1⟩) (fun p => ⟨p.2, p.1 / p.2⟩)
                ?_ ?_ ?_ ?_ ?_
              · rintro ⟨q, k⟩ hp
                simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hp ⊢
                obtain ⟨⟨hq1, hqQ⟩, ⟨hk1, hkN⟩⟩ := hp
                have hqk : q * k ≤ N := by
                  have := (Nat.le_div_iff_mul_le hq1).mp hkN; rwa [mul_comm] at this
                exact ⟨⟨Nat.mul_pos hq1 hk1, hqk⟩, ⟨hq1, hqQ⟩, dvd_mul_right q k⟩
              · rintro ⟨h, q⟩ hp
                simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hp ⊢
                obtain ⟨⟨hh1, hhN⟩, ⟨hq1, hqQ⟩, hdvd⟩ := hp
                exact ⟨⟨hq1, hqQ⟩, Nat.div_pos (Nat.le_of_dvd hh1 hdvd) hq1,
                  Nat.div_le_div_right hhN⟩
              · rintro ⟨q, k⟩ hp
                simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
                ext
                · rfl
                · simp [Nat.mul_div_cancel_left k hp.1.1]
              · rintro ⟨h, q⟩ hp
                simp only [Finset.mem_sigma, Finset.mem_filter] at hp
                ext
                · exact Nat.mul_div_cancel' hp.2.2
                · rfl
              · intro _ _; rfl
          _ = ∑ h ∈ Finset.Icc 1 N, ∑ _q ∈ (Finset.Icc 1 Q).filter (fun q => q ∣ h), f h :=
              Finset.sum_sigma _ _ (fun p => f p.1)
      rw [hfib]
      refine Finset.sum_congr rfl fun h _ => by rw [Finset.sum_const, nsmul_eq_mul]
    change ∑ q ∈ Finset.Icc 1 Q, ∑ k ∈ Finset.Icc 1 (N / q), f (q * k) ≤ _
    rw [hreindex]
    have hsum_f : ∑ h ∈ Finset.Icc 1 N, f h ≤ (∑ n ∈ Finset.Icc 1 N, E n) ^ 2 := by
      have h1 : (∑ n ∈ Finset.Icc 1 N, E n) ^ 2 =
          ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, E m * E n := by
        rw [sq, Finset.sum_mul_sum]
      rw [h1]
      calc ∑ h ∈ Finset.Icc 1 N, f h
          = ∑ p ∈ (Finset.Icc 1 N).sigma (fun h => Finset.Icc 1 (N - h)), E p.2 * E (p.2 + p.1) :=
            (Finset.sum_sigma (Finset.Icc 1 N) (fun h => Finset.Icc 1 (N - h))
              (fun p => E p.2 * E (p.2 + p.1))).symm
        _ ≤ ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, E p.1 * E p.2 := by
            let g : ((_ : ℕ) × ℕ) → ℕ × ℕ := fun p => (p.2, p.2 + p.1)
            let S := (Finset.Icc 1 N).sigma (fun h => Finset.Icc 1 (N - h))
            have hinj : Set.InjOn g (↑S) := by
              rintro ⟨h₁, n₁⟩ _ ⟨h₂, n₂⟩ _ heq
              have h1 : n₁ = n₂ := congrArg Prod.fst heq
              have h2 : n₁ + h₁ = n₂ + h₂ := congrArg Prod.snd heq
              exact Sigma.ext (by dsimp only; omega) (heq_of_eq h1)
            have hsub : S.image g ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N := by
              intro q hq
              obtain ⟨⟨h, n⟩, hp, rfl⟩ := Finset.mem_image.mp hq
              simp only [S, Finset.mem_sigma, Finset.mem_Icc] at hp
              dsimp only [g]
              exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp.2.1, by omega⟩,
                Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
            calc ∑ p ∈ S, E p.2 * E (p.2 + p.1)
                = ∑ q ∈ S.image g, E q.1 * E q.2 :=
                  (Finset.sum_image (f := fun q : ℕ × ℕ => E q.1 * E q.2) hinj).symm
              _ ≤ ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, E p.1 * E p.2 :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub
                    fun p _ _ => mul_nonneg (hE_nn p.1) (hE_nn p.2)
        _ = ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, E m * E n := Finset.sum_product _ _ _
    have hcard_le (h : ℕ) (hh : h ∈ Finset.Icc 1 N) :
        (((Finset.Icc 1 Q).filter (fun q => q ∣ h)).card : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      obtain ⟨hh1, hhN⟩ := Finset.mem_Icc.mp hh
      have hsub : (Finset.Icc 1 Q).filter (fun q => q ∣ h) ⊆ h.divisors := by
        intro q hq
        exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hq).2, by omega⟩
      have hc : (((Finset.Icc 1 Q).filter (fun q => q ∣ h)).card : ℝ) ≤ (h.divisors.card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      exact hc.trans ((divisors_card_le_two_sqrt h hh1).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hhN)) (by norm_num)))
    calc ∑ h ∈ Finset.Icc 1 N, (((Finset.Icc 1 Q).filter (fun q => q ∣ h)).card : ℝ) * f h
        ≤ ∑ h ∈ Finset.Icc 1 N, (2 * Real.sqrt (N : ℝ)) * f h :=
          Finset.sum_le_sum fun h hh => mul_le_mul_of_nonneg_right (hcard_le h hh) (hf_nn h)
      _ = (2 * Real.sqrt (N : ℝ)) * ∑ h ∈ Finset.Icc 1 N, f h := (Finset.mul_sum ..).symm
      _ ≤ (2 * Real.sqrt (N : ℝ)) * (∑ n ∈ Finset.Icc 1 N, E n) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_f (by positivity)
      _ ≤ (2 * Real.sqrt (N : ℝ)) * (2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Finset.sum_nonneg fun n _ => hE_nn n) hsumE 2) (by positivity)
      _ = 8 * (Real.sqrt (N : ℝ) ^ 2) * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring
      _ = 8 * (N : ℝ) * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg N)]
  have hnn : 0 ≤ (N : ℝ) * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by positivity
  linarith

private lemma varTheta_expand (N q : ℕ) (hq : 1 ≤ q) :
    varTheta N q =
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime q), (GoldbachMajorArc.primeWeight n) ^ 2) +
      2 * (∑ k ∈ Finset.Icc 1 (N / q), twinCorr N (q * k)) -
      2 * (N : ℝ) / (q.totient : ℝ) *
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime q), GoldbachMajorArc.primeWeight n) +
      (N : ℝ) ^ 2 / (q.totient : ℝ) := by
  have hφ0 : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  unfold varTheta
  have hexp : ∀ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q),
      (thetaAP N q a - (N : ℝ) / (q.totient : ℝ)) ^ 2 =
      (thetaAP N q a) ^ 2 - (2 * (N : ℝ) / (q.totient : ℝ)) * thetaAP N q a +
        ((N : ℝ) / (q.totient : ℝ)) ^ 2 := fun _ _ => by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, coprime_Icc_card q hq, nsmul_eq_mul]
  have hsq := sum_coprime_sq_expand N q hq GoldbachMajorArc.primeWeight
  have hlin := sum_coprime_classes_eq N q hq GoldbachMajorArc.primeWeight
  have hoff_eq : ∑ k ∈ Finset.Icc 1 (N / q),
        ∑ n ∈ (Finset.Icc 1 (N - q * k)).filter (fun n => n.Coprime q),
          GoldbachMajorArc.primeWeight n * GoldbachMajorArc.primeWeight (n + q * k) =
      ∑ k ∈ Finset.Icc 1 (N / q), twinCorr N (q * k) :=
    Finset.sum_congr rfl fun k hk => primeWeight_offDiag_coprime_eq N q k hq (Finset.mem_Icc.mp hk).1
  rw [hoff_eq] at hsq
  change (∑ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q), (thetaAP N q a) ^ 2) = _ at hsq
  change (∑ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q), thetaAP N q a) = _ at hlin
  rw [hsq, hlin]
  have hconst : (q.totient : ℝ) * ((N : ℝ) / (q.totient : ℝ)) ^ 2 = (N : ℝ) ^ 2 / (q.totient : ℝ) := by
    field_simp
  rw [hconst]

private lemma sum_Ioc_lavrik_bound (N Q₁ Q D A₁ : ℕ) (C_lav : ℝ) (hC_lav : 0 < C_lav)
    (hN : 1 ≤ N) (hlog4 : 4 ≤ Real.log (N : ℝ))
    (hLavN : ∑ h ∈ Finset.Icc 1 N,
      (twinCorr N h - ((N + 1 - h : ℕ) : ℝ) * truncSing D h) ^ 2 ≤
        C_lav * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ (2 * A₁ + 10)) :
    |2 * ∑ q ∈ Finset.Ioc Q₁ Q, ∑ k ∈ Finset.Icc 1 (N / q),
      (twinCorr N (q * k) - ((N + 1 - q * k : ℕ) : ℝ) * truncSing D (q * k))| ≤
      (2 * Real.sqrt (32 * C_lav)) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlog0 : (0 : ℝ) < Real.log (N : ℝ) := by linarith
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by linarith
  let err : ℕ → ℝ := fun h => twinCorr N h - ((N + 1 - h : ℕ) : ℝ) * truncSing D h
  let W : ℕ → ℝ := fun h => (((Finset.Ioc Q₁ Q).filter (fun q => q ∣ h)).card : ℝ)
  have hreindex : ∑ q ∈ Finset.Ioc Q₁ Q, ∑ k ∈ Finset.Icc 1 (N / q), err (q * k) =
      ∑ h ∈ Finset.Icc 1 N, W h * err h := by
    have hfib : ∑ q ∈ Finset.Ioc Q₁ Q, ∑ k ∈ Finset.Icc 1 (N / q), err (q * k) =
        ∑ h ∈ Finset.Icc 1 N, ∑ _q ∈ (Finset.Ioc Q₁ Q).filter (fun q => q ∣ h), err h := by
      calc ∑ q ∈ Finset.Ioc Q₁ Q, ∑ k ∈ Finset.Icc 1 (N / q), err (q * k)
          = ∑ p ∈ (Finset.Ioc Q₁ Q).sigma (fun q => Finset.Icc 1 (N / q)), err (p.1 * p.2) :=
            (Finset.sum_sigma (Finset.Ioc Q₁ Q) (fun q => Finset.Icc 1 (N / q))
              (fun p => err (p.1 * p.2))).symm
        _ = ∑ p ∈ (Finset.Icc 1 N).sigma (fun h => (Finset.Ioc Q₁ Q).filter (fun q => q ∣ h)),
              err p.1 := by
            refine Finset.sum_nbij' (fun p => ⟨p.1 * p.2, p.1⟩) (fun p => ⟨p.2, p.1 / p.2⟩)
              ?_ ?_ ?_ ?_ ?_
            · rintro ⟨q, k⟩ hp
              simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Icc, Finset.mem_filter] at hp ⊢
              obtain ⟨⟨hQ₁q, hqQ⟩, ⟨hk1, hkN⟩⟩ := hp
              have hq1 : 0 < q := by omega
              have hqk : q * k ≤ N := by
                have := (Nat.le_div_iff_mul_le hq1).mp hkN; rwa [mul_comm] at this
              exact ⟨⟨Nat.mul_pos hq1 hk1, hqk⟩, ⟨hQ₁q, hqQ⟩, dvd_mul_right q k⟩
            · rintro ⟨h, q⟩ hp
              simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Icc, Finset.mem_filter] at hp ⊢
              obtain ⟨⟨hh1, hhN⟩, ⟨hQ₁q, hqQ⟩, hdvd⟩ := hp
              exact ⟨⟨hQ₁q, hqQ⟩, Nat.div_pos (Nat.le_of_dvd hh1 hdvd) (by omega),
                Nat.div_le_div_right hhN⟩
            · rintro ⟨q, k⟩ hp
              simp only [Finset.mem_sigma, Finset.mem_Ioc] at hp
              ext
              · rfl
              · simp [Nat.mul_div_cancel_left k (by omega : 0 < q)]
            · rintro ⟨h, q⟩ hp
              simp only [Finset.mem_sigma, Finset.mem_filter] at hp
              ext
              · exact Nat.mul_div_cancel' hp.2.2
              · rfl
            · intro _ _; rfl
        _ = ∑ h ∈ Finset.Icc 1 N, ∑ _q ∈ (Finset.Ioc Q₁ Q).filter (fun q => q ∣ h), err h :=
            Finset.sum_sigma _ _ (fun p => err p.1)
    rw [hfib]
    refine Finset.sum_congr rfl fun h _ => by rw [Finset.sum_const, nsmul_eq_mul]
  change |2 * ∑ q ∈ Finset.Ioc Q₁ Q, ∑ k ∈ Finset.Icc 1 (N / q), err (q * k)| ≤ _
  rw [hreindex, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 N) W err
  have hW_sq : ∑ h ∈ Finset.Icc 1 N, (W h) ^ 2 ≤ 8 * (N : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
    have hdiv_sq := OAI.Problem337.DivisorSquareMean.sum_card_divisors_sq_le_log N
    have hset_eq : Finset.Icc 1 N = Finset.Ioc 0 N := rfl
    rw [hset_eq]
    calc ∑ h ∈ Finset.Ioc 0 N, (W h) ^ 2
        ≤ ∑ h ∈ Finset.Ioc 0 N, (h.divisors.card : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun h hh => pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2
          have hsub : (Finset.Ioc Q₁ Q).filter (fun q => q ∣ h) ⊆ h.divisors := by
            intro q hq
            exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hq).2, (Finset.mem_Ioc.mp hh).1.ne'⟩
          dsimp [W]; exact_mod_cast Finset.card_le_card hsub
      _ ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3 := hdiv_sq
      _ ≤ (N : ℝ) * (2 * Real.log (N : ℝ)) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 3) hN0.le
      _ = 8 * (N : ℝ) * (Real.log (N : ℝ)) ^ 3 := by ring
  have hsq_bd : (∑ h ∈ Finset.Icc 1 N, W h * err h) ^ 2 ≤
      (Real.sqrt (32 * C_lav) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁) ^ 2 := by
    refine hCS.trans ?_
    calc (∑ h ∈ Finset.Icc 1 N, (W h) ^ 2) * (∑ h ∈ Finset.Icc 1 N, (err h) ^ 2)
        ≤ (8 * (N : ℝ) * (Real.log (N : ℝ)) ^ 3) *
            (C_lav * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ (2 * A₁ + 10)) :=
          mul_le_mul hW_sq hLavN (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = 8 * C_lav * (N : ℝ) ^ 4 / (Real.log (N : ℝ)) ^ (2 * A₁ + 7) := by
          rw [show 2 * A₁ + 10 = (2 * A₁ + 7) + 3 by omega, pow_add]; field_simp
      _ ≤ 32 * C_lav * (N : ℝ) ^ 4 / (Real.log (N : ℝ)) ^ (2 * A₁) := by
          have h1 : 8 * C_lav * (N : ℝ) ^ 4 ≤ 32 * C_lav * (N : ℝ) ^ 4 := by
            nlinarith only [hC_lav, pow_pos hN0 4]
          have h2 : (Real.log (N : ℝ)) ^ (2 * A₁) ≤ (Real.log (N : ℝ)) ^ (2 * A₁ + 7) :=
            pow_le_pow_right₀ hlog_ge1 (by omega)
          exact div_le_div₀ (by positivity) h1 (by positivity) h2
      _ = (Real.sqrt (32 * C_lav) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁) ^ 2 := by
          rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, ← pow_mul, mul_comm A₁ 2]
  have hsqrt_le := Real.sqrt_le_sqrt hsq_bd
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at hsqrt_le
  have hmul := mul_le_mul_of_nonneg_left hsqrt_le (by norm_num : (0 : ℝ) ≤ 2)
  calc 2 * |∑ h ∈ Finset.Icc 1 N, W h * err h|
      ≤ 2 * (Real.sqrt (32 * C_lav) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁) := hmul
    _ = 2 * Real.sqrt (32 * C_lav) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ := by ring

private lemma sum_Ioc_varTheta_refined (c_off C_m : ℝ) (hC_m : 0 < C_m)
    (hMdiv : ∀ (X Q₁ Q : ℕ), 4 ≤ X → (X : ℝ) ≤ (Q₁ : ℝ) ^ 2 → Q₁ < Q → Q ≤ X →
      |(2 * (∑ q ∈ Finset.Ioc Q₁ Q, ∑ k ∈ Finset.Icc 1 (X / q),
              ((k : ℝ) / (k.totient : ℝ)) * ((X + 1 - q * k : ℕ) : ℝ)) -
        (X : ℝ) ^ 2 * (∑ q ∈ Finset.Ioc Q₁ Q, (1 : ℝ) / (q.totient : ℝ))) -
       (-(Q : ℝ) * (X : ℝ) * Real.log ((X : ℝ) / (Q : ℝ)) - c_off * (Q : ℝ) * (X : ℝ))| ≤
        C_m * ((Q : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4) +
               (Q₁ : ℝ) * (X : ℝ) * (1 + Real.log ((X : ℝ) / (Q₁ : ℝ))) +
               (X : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) / (Q₁ : ℝ)))
    (A₁ : ℕ) (hA₁ : 2 ≤ A₁) :
    ∃ C_t : ℝ, 0 < C_t ∧ ∃ N_t : ℕ, 100 ≤ N_t ∧
      ∀ (N Q₁ Q : ℕ), N_t ≤ N → 1 ≤ Q₁ → (N : ℝ) ≤ (Q₁ : ℝ) ^ 2 → Q₁ < Q → Q ≤ N →
        (N : ℝ) / (2 * (Real.log (N : ℝ)) ^ (A₁ + 2)) ≤ (Q₁ : ℝ) →
        (Q₁ : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 2) →
        |(∑ q ∈ Finset.Ioc Q₁ Q, varTheta N q) -
          ((Q : ℝ) * (N : ℝ) * Real.log (Q : ℝ) - (1 + c_off) * (Q : ℝ) * (N : ℝ))| ≤
          C_t * ((Q : ℝ) ^ ((5 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) +
                 (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁) := by
  let B₁ := 2 * A₁ + 12
  obtain ⟨C_lav, hC_lav, N_lav, _, hLav⟩ := lavrik_twinPrime_L2 A₁ hA₁
  obtain ⟨C_d, hC_d, N_d, _, hDiag⟩ := sum_primeWeight_sq_refined A₁ hA₁
  obtain ⟨C_θ, hC_θ, N_θ, _, hTheta⟩ := theta_refined (A₁ + 2) (by omega)
  have hlog_inf : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow_o (k : ℕ) : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ k / (N : ℝ)) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    refine (h1.comp (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N _
    simp only [Function.comp_def, Real.rpow_natCast, Real.rpow_one]
  have hEv : ∀ᶠ N : ℕ in atTop,
      max (max N_lav (max N_d N_θ)) 100 ≤ N ∧ 4 ≤ Real.log (N : ℝ) ∧
      (Real.log (N : ℝ)) ^ (4 * A₁ + 20) / (N : ℝ) ≤ 1 / (4 : ℝ) ^ (B₁ + 4) := by
    filter_upwards [eventually_ge_atTop (max (max N_lav (max N_d N_θ)) 100),
      hlog_inf.eventually_ge_atTop 4,
      (hpow_o (4 * A₁ + 20)).eventually_le_const
        (by positivity : (0 : ℝ) < 1 / (4 : ℝ) ^ (B₁ + 4))] with N h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hEv
  let C_t : ℝ := C_d + 16 * C_θ + 2 * Real.sqrt (32 * C_lav) + 6 * C_m + 50
  refine ⟨C_t, by dsimp [C_t]; positivity, max N₀ 100, le_max_right _ _, ?_⟩
  intro N Q₁ Q hN hQ₁ hNQ₁_sq hQ₁Q hQN hQ₁_lo hQ₁_hi
  obtain ⟨hNmax, hlog4, hpow_small⟩ := hN₀ N ((le_max_left _ _).trans hN)
  have hN100 : 100 ≤ N := (le_max_right _ _).trans hNmax
  have hNlav : N_lav ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hNmax
  have hNd : N_d ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hNmax
  have hNθ : N_θ ≤ N :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hNmax
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hQ0 : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQ₁0 : (0 : ℝ) < (Q₁ : ℝ) := by exact_mod_cast hQ₁
  have hlog0 : (0 : ℝ) < Real.log (N : ℝ) := by linarith
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by linarith
  have hlog_pow_le_N (m : ℕ) (hm : m ≤ 4 * A₁ + 20) :
      (Real.log (N : ℝ)) ^ m ≤ (N : ℝ) := by
    have h1 := (div_le_iff₀ hN0).mp hpow_small
    have h2 : (Real.log (N : ℝ)) ^ m ≤ (Real.log (N : ℝ)) ^ (4 * A₁ + 20) :=
      pow_le_pow_right₀ hlog_ge1 hm
    have h3 : 1 / (4 : ℝ) ^ (B₁ + 4) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    nlinarith only [h1, h2, h3, hN0]
  let D := GoldbachMajorArc.Polylog.cutoff B₁ N
  have hL₂_ge : Real.log (N : ℝ) ≤ (Nat.log 2 (N + 2) : ℝ) := by
    have hlt : N < 2 ^ (Nat.log 2 (N + 2) + 1) :=
      lt_trans (by omega : N < N + 2) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (N + 2))
    have h1 := Real.log_le_log hN0
      (by exact_mod_cast hlt.le : (N : ℝ) ≤ ((2 ^ (Nat.log 2 (N + 2) + 1) : ℕ) : ℝ))
    rw [Nat.cast_pow, Real.log_pow] at h1; push_cast at h1
    have hlog2 : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
    nlinarith only [h1, hlog2, hlog4, Nat.cast_nonneg (α := ℝ) (Nat.log 2 (N + 2))]
  have hK₀_le : ((N / Q₁ : ℕ) : ℝ) ≤ 2 * (Real.log (N : ℝ)) ^ (A₁ + 2) := by
    calc ((N / Q₁ : ℕ) : ℝ) ≤ (N : ℝ) / (Q₁ : ℝ) := Nat.cast_div_le
      _ ≤ (N : ℝ) / ((N : ℝ) / (2 * (Real.log (N : ℝ)) ^ (A₁ + 2))) :=
          div_le_div_of_nonneg_left hN0.le (by positivity) hQ₁_lo
      _ = 2 * (Real.log (N : ℝ)) ^ (A₁ + 2) := by field_simp
  have hD_ge_K₀ : N / Q₁ ≤ D := by
    have h1 : ((N / Q₁ : ℕ) : ℝ) ≤ (D : ℝ) := by
      calc ((N / Q₁ : ℕ) : ℝ) ≤ 2 * (Real.log (N : ℝ)) ^ (A₁ + 2) := hK₀_le
        _ ≤ (Real.log (N : ℝ)) ^ (A₁ + 3) := by
            have hr : (Real.log (N : ℝ)) ^ (A₁ + 3) =
                (Real.log (N : ℝ)) ^ (A₁ + 2) * Real.log (N : ℝ) := by
              rw [show A₁ + 3 = (A₁ + 2) + 1 by omega, pow_succ]
            nlinarith only [hlog4, pow_pos hlog0 (A₁ + 2), hr]
        _ ≤ (Real.log (N : ℝ)) ^ B₁ := pow_le_pow_right₀ hlog_ge1 (by dsimp [B₁]; omega)
        _ ≤ ((Nat.log 2 (N + 2) : ℝ)) ^ B₁ := pow_le_pow_left₀ hlog0.le hL₂_ge B₁
        _ = (D : ℝ) := by dsimp [D, GoldbachMajorArc.Polylog.cutoff]; rw [Nat.cast_pow]
    exact_mod_cast h1
  -- Decompose into 5 error pieces
  let E_diag : ℝ := (∑ q ∈ Finset.Ioc Q₁ Q,
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime q), (GoldbachMajorArc.primeWeight n) ^ 2) -
      ((Q : ℝ) * (N : ℝ) * Real.log (N : ℝ) - (Q : ℝ) * (N : ℝ))
  let E_cross : ℝ := ∑ q ∈ Finset.Ioc Q₁ Q,
      (2 * (N : ℝ) / (q.totient : ℝ)) *
        ((N : ℝ) - ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime q),
          GoldbachMajorArc.primeWeight n)
  let E_lav : ℝ := 2 * ∑ q ∈ Finset.Ioc Q₁ Q, ∑ k ∈ Finset.Icc 1 (N / q),
      (twinCorr N (q * k) - ((N + 1 - q * k : ℕ) : ℝ) * truncSing D (q * k))
  let E_trunc : ℝ :=
      2 * (∑ q ∈ Finset.Ioc Q₁ Q, ∑ k ∈ Finset.Icc 1 (N / q),
        ((N + 1 - q * k : ℕ) : ℝ) * truncSing D (q * k)) -
      2 * (∑ q ∈ Finset.Ioc Q₁ Q, ∑ k ∈ Finset.Icc 1 (N / q),
        ((k : ℝ) / (k.totient : ℝ)) * ((N + 1 - q * k : ℕ) : ℝ))
  let E_mdiv : ℝ :=
      (2 * (∑ q ∈ Finset.Ioc Q₁ Q, ∑ k ∈ Finset.Icc 1 (N / q),
        ((k : ℝ) / (k.totient : ℝ)) * ((N + 1 - q * k : ℕ) : ℝ)) -
        (N : ℝ) ^ 2 * (∑ q ∈ Finset.Ioc Q₁ Q, (1 : ℝ) / (q.totient : ℝ))) -
      (-(Q : ℝ) * (N : ℝ) * Real.log ((N : ℝ) / (Q : ℝ)) - c_off * (Q : ℝ) * (N : ℝ))
  have hdecomp : (∑ q ∈ Finset.Ioc Q₁ Q, varTheta N q) -
      ((Q : ℝ) * (N : ℝ) * Real.log (Q : ℝ) - (1 + c_off) * (Q : ℝ) * (N : ℝ)) =
      E_diag + E_cross + E_lav + E_trunc + E_mdiv := by
    have hvar : ∀ q ∈ Finset.Ioc Q₁ Q,
        varTheta N q =
          (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime q),
            (GoldbachMajorArc.primeWeight n) ^ 2) +
          2 * (∑ k ∈ Finset.Icc 1 (N / q), twinCorr N (q * k)) -
          2 * (N : ℝ) / (q.totient : ℝ) *
            (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime q),
              GoldbachMajorArc.primeWeight n) +
          (N : ℝ) ^ 2 / (q.totient : ℝ) :=
      fun q hq => varTheta_expand N q (by have := (Finset.mem_Ioc.mp hq).1; omega)
    rw [Finset.sum_congr rfl hvar]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp [E_diag, E_cross, E_lav, E_trunc, E_mdiv]
    have hc1 : ∑ q ∈ Finset.Ioc Q₁ Q, (2 * (N : ℝ) / (q.totient : ℝ)) *
          ((N : ℝ) - ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime q),
            GoldbachMajorArc.primeWeight n) =
        2 * (N : ℝ) ^ 2 * (∑ q ∈ Finset.Ioc Q₁ Q, (1 : ℝ) / (q.totient : ℝ)) -
        ∑ q ∈ Finset.Ioc Q₁ Q, (2 * (N : ℝ) / (q.totient : ℝ)) *
          (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime q),
            GoldbachMajorArc.primeWeight n) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => by ring
    have hc2 : ∑ q ∈ Finset.Ioc Q₁ Q, (N : ℝ) ^ 2 / (q.totient : ℝ) =
        (N : ℝ) ^ 2 * (∑ q ∈ Finset.Ioc Q₁ Q, (1 : ℝ) / (q.totient : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
    have hc3 : ∑ q ∈ Finset.Ioc Q₁ Q, ∑ k ∈ Finset.Icc 1 (N / q),
          (twinCorr N (q * k) - ((N + 1 - q * k : ℕ) : ℝ) * truncSing D (q * k)) =
        (∑ q ∈ Finset.Ioc Q₁ Q, ∑ k ∈ Finset.Icc 1 (N / q), twinCorr N (q * k)) -
        (∑ q ∈ Finset.Ioc Q₁ Q, ∑ k ∈ Finset.Icc 1 (N / q),
          ((N + 1 - q * k : ℕ) : ℝ) * truncSing D (q * k)) := by
      simp only [Finset.sum_sub_distrib]
    rw [hc1, hc2, hc3, Real.log_div hN0.ne' hQ0.ne']
    ring
  -- 1. Bound |E_diag|
  have hE_diag : |E_diag| ≤ (C_d + 2) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ := by
    let S_all := ∑ n ∈ Finset.Icc 1 N, (GoldbachMajorArc.primeWeight n) ^ 2
    have hsplit_q (q : ℕ) (_ : q ∈ Finset.Ioc Q₁ Q) :
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime q),
          (GoldbachMajorArc.primeWeight n) ^ 2 =
        S_all - ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Coprime q),
          (GoldbachMajorArc.primeWeight n) ^ 2 := by
      have h := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun n => n.Coprime q)
        (fun n => (GoldbachMajorArc.primeWeight n) ^ 2)
      linarith
    have hE_rew : E_diag =
        ((Q - Q₁ : ℕ) : ℝ) * (S_all - ((N : ℝ) * Real.log (N : ℝ) - (N : ℝ))) -
        (Q₁ : ℝ) * ((N : ℝ) * Real.log (N : ℝ) - (N : ℝ)) -
        ∑ q ∈ Finset.Ioc Q₁ Q,
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Coprime q),
            (GoldbachMajorArc.primeWeight n) ^ 2 := by
      dsimp [E_diag]
      rw [Finset.sum_congr rfl hsplit_q, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ioc,
        nsmul_eq_mul, Nat.cast_sub hQ₁Q.le]
      ring
    rw [hE_rew]
    have h1 : |((Q - Q₁ : ℕ) : ℝ) * (S_all - ((N : ℝ) * Real.log (N : ℝ) - (N : ℝ)))| ≤
        C_d * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hd1 := hDiag N hNd
      have hQle : ((Q - Q₁ : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.sub_le Q Q₁).trans hQN
      calc ((Q - Q₁ : ℕ) : ℝ) * |S_all - ((N : ℝ) * Real.log (N : ℝ) - (N : ℝ))|
          ≤ (N : ℝ) * (C_d * (N : ℝ) / (Real.log (N : ℝ)) ^ A₁) :=
            mul_le_mul hQle hd1 (abs_nonneg _) hN0.le
        _ = C_d * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ := by ring
    have h2 : |(Q₁ : ℝ) * ((N : ℝ) * Real.log (N : ℝ) - (N : ℝ))| ≤
        (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ := by
      have hnn : 0 ≤ (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) := by nlinarith only [hN0, hlog4]
      rw [abs_of_nonneg (mul_nonneg hQ₁0.le hnn)]
      calc (Q₁ : ℝ) * ((N : ℝ) * Real.log (N : ℝ) - (N : ℝ))
          ≤ ((N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 2)) * ((N : ℝ) * Real.log (N : ℝ)) :=
            mul_le_mul hQ₁_hi (by linarith) hnn (by positivity)
        _ = (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ (A₁ + 1) := by
            rw [show A₁ + 2 = (A₁ + 1) + 1 by omega, pow_succ]; field_simp
        _ ≤ (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
              (pow_le_pow_right₀ hlog_ge1 (by omega))
    have h3 : |∑ q ∈ Finset.Ioc Q₁ Q,
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Coprime q),
            (GoldbachMajorArc.primeWeight n) ^ 2| ≤
        (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have hlog_le : (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ A₁ := by
        rw [le_div_iff₀ (by positivity)]
        calc (Real.log (N : ℝ)) ^ 2 * (Real.log (N : ℝ)) ^ A₁
            = (Real.log (N : ℝ)) ^ (A₁ + 2) := by rw [show A₁ + 2 = 2 + A₁ by omega, pow_add]
          _ ≤ (N : ℝ) := hlog_pow_le_N (A₁ + 2) (by omega)
      calc ∑ q ∈ Finset.Ioc Q₁ Q,
            ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Coprime q),
              (GoldbachMajorArc.primeWeight n) ^ 2
          ≤ ∑ _q ∈ Finset.Ioc Q₁ Q, (Real.log (N : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hq1 : 1 ≤ q := by have := (Finset.mem_Ioc.mp hq).1; omega
            have hqN : q ≤ N := (Finset.mem_Ioc.mp hq).2.trans hQN
            refine (sum_noncoprime_primeWeight_sq_le N q (by omega) hq1).trans ?_
            rw [sq]
            exact mul_le_mul_of_nonneg_left
              (Real.log_le_log (by exact_mod_cast hq1) (by exact_mod_cast hqN)) hlog0.le
        _ = ((Q - Q₁ : ℕ) : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
            rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
        _ ≤ (N : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ A₁) :=
            mul_le_mul (by exact_mod_cast (Nat.sub_le Q Q₁).trans hQN) hlog_le (sq_nonneg _) hN0.le
        _ = (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ := by ring
    have ht1 := abs_sub
      (((Q - Q₁ : ℕ) : ℝ) * (S_all - ((N : ℝ) * Real.log (N : ℝ) - (N : ℝ))) -
        (Q₁ : ℝ) * ((N : ℝ) * Real.log (N : ℝ) - (N : ℝ)))
      (∑ q ∈ Finset.Ioc Q₁ Q,
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Coprime q),
          (GoldbachMajorArc.primeWeight n) ^ 2)
    have ht2 := abs_sub
      (((Q - Q₁ : ℕ) : ℝ) * (S_all - ((N : ℝ) * Real.log (N : ℝ) - (N : ℝ))))
      ((Q₁ : ℝ) * ((N : ℝ) * Real.log (N : ℝ) - (N : ℝ)))
    have hsum : C_d * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ +
        (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ + (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ =
        (C_d + 2) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ := by ring
    linarith only [ht1, ht2, h1, h2, h3, hsum]
  -- 2. Bound |E_cross|
  have hE_cross : |E_cross| ≤ 16 * (C_θ + 1) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ := by
    have hθ_err : |(N : ℝ) - ∑ n ∈ Finset.Icc 1 N, GoldbachMajorArc.primeWeight n| ≤
        C_θ * (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 2) := by
      rw [abs_sub_comm]; exact hTheta N hNθ
    have hlog_le_main : Real.log (N : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 2) := by
      rw [le_div_iff₀ (by positivity)]
      calc Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (A₁ + 2)
          = (Real.log (N : ℝ)) ^ (A₁ + 3) := by rw [← pow_succ']
        _ ≤ (N : ℝ) := hlog_pow_le_N (A₁ + 3) (by omega)
    dsimp [E_cross]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm (q : ℕ) (hq : q ∈ Finset.Ioc Q₁ Q) :
        |(2 * (N : ℝ) / (q.totient : ℝ)) *
          ((N : ℝ) - ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime q),
            GoldbachMajorArc.primeWeight n)| ≤
        (2 * (C_θ + 1) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ (A₁ + 2)) *
          ((1 : ℝ) / (q.totient : ℝ)) := by
      have hq1 : 1 ≤ q := by have := (Finset.mem_Ioc.mp hq).1; omega
      have hqN : q ≤ N := (Finset.mem_Ioc.mp hq).2.trans hQN
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun n => n.Coprime q)
        GoldbachMajorArc.primeWeight
      have hrew : (N : ℝ) - ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime q),
            GoldbachMajorArc.primeWeight n =
          ((N : ℝ) - ∑ n ∈ Finset.Icc 1 N, GoldbachMajorArc.primeWeight n) +
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Coprime q),
            GoldbachMajorArc.primeWeight n := by linarith
      have hnc_nn : 0 ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Coprime q),
          GoldbachMajorArc.primeWeight n :=
        Finset.sum_nonneg fun n _ => by
          unfold GoldbachMajorArc.primeWeight; split_ifs with hp
          · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
          · exact le_rfl
      have hnc_le : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Coprime q),
            GoldbachMajorArc.primeWeight n ≤ Real.log (N : ℝ) :=
        (sum_noncoprime_primeWeight_le N q hq1).trans
          (Real.log_le_log (by exact_mod_cast hq1) (by exact_mod_cast hqN))
      have habs : |(N : ℝ) - ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime q),
            GoldbachMajorArc.primeWeight n| ≤
          (C_θ + 1) * (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 2) := by
        rw [hrew]
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg hnc_nn]
        have hsum_eq : C_θ * (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 2) +
            (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 2) =
            (C_θ + 1) * (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 2) := by ring
        linarith only [hθ_err, hnc_le, hlog_le_main, hsum_eq]
      calc (2 * (N : ℝ) / (q.totient : ℝ)) *
            |(N : ℝ) - ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime q),
              GoldbachMajorArc.primeWeight n|
          ≤ (2 * (N : ℝ) / (q.totient : ℝ)) *
              ((C_θ + 1) * (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 2)) :=
            mul_le_mul_of_nonneg_left habs (by positivity)
        _ = (2 * (C_θ + 1) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ (A₁ + 2)) *
              ((1 : ℝ) / (q.totient : ℝ)) := by ring
    calc ∑ q ∈ Finset.Ioc Q₁ Q, _
        ≤ (2 * (C_θ + 1) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ (A₁ + 2)) *
            ∑ q ∈ Finset.Ioc Q₁ Q, (1 : ℝ) / (q.totient : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ (2 * (C_θ + 1) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ (A₁ + 2)) *
            (4 * (1 + Real.log (N : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hsub : Finset.Ioc Q₁ Q ⊆ Finset.Icc 1 N := by
            intro q hq; simp only [Finset.mem_Ioc, Finset.mem_Icc] at hq ⊢; omega
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
            (sum_inv_totient_le_four_log N (by omega))
      _ ≤ (2 * (C_θ + 1) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ (A₁ + 2)) *
            (8 * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 16 * (C_θ + 1) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ (A₁ + 1) := by
          rw [show A₁ + 2 = (A₁ + 1) + 1 by omega, pow_succ]; field_simp; ring
      _ ≤ 16 * (C_θ + 1) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_right₀ hlog_ge1 (by omega))
  -- 3. Bound |E_lav|
  have hE_lav : |E_lav| ≤ (2 * Real.sqrt (32 * C_lav)) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ :=
    sum_Ioc_lavrik_bound N Q₁ Q D A₁ C_lav hC_lav (by omega) hlog4 (hLav N hNlav)
  -- 4. Bound |E_trunc|
  have hE_trunc : |E_trunc| ≤ 32 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ := by
    have htr := offDiag_truncSing_Mdiv_bound N Q₁ Q D hQ₁ hQ₁Q hQN hD_ge_K₀
    change |E_trunc| ≤ _ at htr
    refine htr.trans ?_
    have hD_le : (D : ℝ) ≤ (4 : ℝ) ^ B₁ * (Real.log (N : ℝ)) ^ B₁ := by
      have h := GoldbachMajorArc.Polylog.cutoff_le_log B₁ (by omega : 2 ≤ N)
      simpa [D, mul_pow] using h
    have hKD : ((N / Q₁ : ℕ) : ℝ) * (D : ℝ) ≤
        2 * (4 : ℝ) ^ B₁ * (Real.log (N : ℝ)) ^ (B₁ + A₁ + 2) := by
      calc ((N / Q₁ : ℕ) : ℝ) * (D : ℝ)
          ≤ (2 * (Real.log (N : ℝ)) ^ (A₁ + 2)) * ((4 : ℝ) ^ B₁ * (Real.log (N : ℝ)) ^ B₁) :=
            mul_le_mul hK₀_le hD_le (Nat.cast_nonneg D) (by positivity)
        _ = 2 * (4 : ℝ) ^ B₁ * (Real.log (N : ℝ)) ^ (B₁ + A₁ + 2) := by
            rw [show B₁ + A₁ + 2 = (A₁ + 2) + B₁ by omega, pow_add]; ring
    have hNKD : (N : ℝ) * ((N / Q₁ : ℕ) : ℝ) * (D : ℝ) ≤ (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ := by
      rw [le_div_iff₀ (by positivity)]
      calc (N : ℝ) * ((N / Q₁ : ℕ) : ℝ) * (D : ℝ) * (Real.log (N : ℝ)) ^ A₁
          = (N : ℝ) * (((N / Q₁ : ℕ) : ℝ) * (D : ℝ)) * (Real.log (N : ℝ)) ^ A₁ := by ring
        _ ≤ (N : ℝ) * (2 * (4 : ℝ) ^ B₁ * (Real.log (N : ℝ)) ^ (B₁ + A₁ + 2)) *
              (Real.log (N : ℝ)) ^ A₁ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKD hN0.le) (by positivity)
        _ = (N : ℝ) * (2 * (4 : ℝ) ^ B₁ * (Real.log (N : ℝ)) ^ (B₁ + 2 * A₁ + 2)) := by
            rw [show B₁ + 2 * A₁ + 2 = (B₁ + A₁ + 2) + A₁ by omega, pow_add]; ring
        _ ≤ (N : ℝ) * (N : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ hN0.le
            have h1 := (div_le_iff₀ hN0).mp hpow_small
            have h2 : (Real.log (N : ℝ)) ^ (B₁ + 2 * A₁ + 2) ≤ (Real.log (N : ℝ)) ^ (4 * A₁ + 20) :=
              pow_le_pow_right₀ hlog_ge1 (by dsimp [B₁]; omega)
            have h3 : 2 * (4 : ℝ) ^ B₁ ≤ (4 : ℝ) ^ (B₁ + 4) := by
              have hpow : (4 : ℝ) ^ (B₁ + 4) = (4 : ℝ) ^ B₁ * (4 : ℝ) ^ 4 := pow_add 4 B₁ 4
              nlinarith only [hpow, pow_pos (by norm_num : (0 : ℝ) < 4) B₁]
            have h4 : 2 * (4 : ℝ) ^ B₁ * (Real.log (N : ℝ)) ^ (B₁ + 2 * A₁ + 2) ≤
                (4 : ℝ) ^ (B₁ + 4) * (Real.log (N : ℝ)) ^ (4 * A₁ + 20) :=
              mul_le_mul h3 h2 (by positivity) (by positivity)
            have h5 : (4 : ℝ) ^ (B₁ + 4) * (Real.log (N : ℝ)) ^ (4 * A₁ + 20) ≤ (N : ℝ) := by
              have hmul := mul_le_mul_of_nonneg_left h1
                (show (0 : ℝ) ≤ (4 : ℝ) ^ (B₁ + 4) by positivity)
              have hr : (4 : ℝ) ^ (B₁ + 4) * (1 / (4 : ℝ) ^ (B₁ + 4) * (N : ℝ)) = (N : ℝ) := by
                field_simp
              linarith only [hmul, hr]
            linarith only [h4, h5]
        _ = (N : ℝ) ^ 2 := by ring
    have h32 := mul_le_mul_of_nonneg_left hNKD (by norm_num : (0 : ℝ) ≤ 32)
    have hL : 32 * ((N : ℝ) * ((N / Q₁ : ℕ) : ℝ) * (D : ℝ)) =
        32 * (N : ℝ) * ((N / Q₁ : ℕ) : ℝ) * (D : ℝ) := by ring
    have hR : 32 * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁) =
        32 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ := by ring
    linarith only [h32, hL, hR]
  -- 5. Bound |E_mdiv|
  have hE_mdiv : |E_mdiv| ≤ C_m * (Q : ℝ) ^ ((5 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) +
      6 * C_m * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ := by
    have hm := hMdiv N Q₁ Q (by omega) hNQ₁_sq hQ₁Q hQN
    change |E_mdiv| ≤ _ at hm
    refine hm.trans ?_
    have ht2 : (Q₁ : ℝ) * (N : ℝ) * (1 + Real.log ((N : ℝ) / (Q₁ : ℝ))) ≤
        2 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ := by
      have hlog_le : 1 + Real.log ((N : ℝ) / (Q₁ : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
        have h1 : Real.log ((N : ℝ) / (Q₁ : ℝ)) ≤ Real.log (N : ℝ) :=
          Real.log_le_log (div_pos hN0 hQ₁0) (div_le_self hN0.le (by exact_mod_cast hQ₁))
        linarith
      have hlogQ₁_nn : 0 ≤ Real.log ((N : ℝ) / (Q₁ : ℝ)) :=
        Real.log_nonneg ((one_le_div hQ₁0).mpr (by exact_mod_cast (hQ₁Q.le.trans hQN)))
      calc (Q₁ : ℝ) * (N : ℝ) * (1 + Real.log ((N : ℝ) / (Q₁ : ℝ)))
          ≤ ((N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 2)) * (N : ℝ) * (2 * Real.log (N : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hQ₁_hi hN0.le) hlog_le
              (by linarith only [hlogQ₁_nn]) (by positivity)
        _ = 2 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ (A₁ + 1) := by
            rw [show A₁ + 2 = (A₁ + 1) + 1 by omega, pow_succ]; field_simp
        _ ≤ 2 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_right₀ hlog_ge1 (by omega))
    have ht3 : (N : ℝ) ^ 2 * (1 + Real.log (N : ℝ)) / (Q₁ : ℝ) ≤
        4 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ := by
      calc (N : ℝ) ^ 2 * (1 + Real.log (N : ℝ)) / (Q₁ : ℝ)
          ≤ (N : ℝ) ^ 2 * (2 * Real.log (N : ℝ)) /
              ((N : ℝ) / (2 * (Real.log (N : ℝ)) ^ (A₁ + 2))) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)) (by positivity) hQ₁_lo
        _ = 4 * (N : ℝ) * (Real.log (N : ℝ)) ^ (A₁ + 3) := by
            rw [show A₁ + 3 = (A₁ + 2) + 1 by omega, pow_succ]; field_simp; ring
        _ ≤ 4 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ := by
            rw [le_div_iff₀ (by positivity)]
            calc 4 * (N : ℝ) * (Real.log (N : ℝ)) ^ (A₁ + 3) * (Real.log (N : ℝ)) ^ A₁
                = 4 * (N : ℝ) * (Real.log (N : ℝ)) ^ (2 * A₁ + 3) := by
                  rw [show 2 * A₁ + 3 = (A₁ + 3) + A₁ by omega, pow_add]; ring
              _ ≤ 4 * (N : ℝ) * (N : ℝ) :=
                  mul_le_mul_of_nonneg_left (hlog_pow_le_N (2 * A₁ + 3) (by omega)) (by positivity)
              _ = 4 * (N : ℝ) ^ 2 := by ring
    have hcomb : (Q₁ : ℝ) * (N : ℝ) * (1 + Real.log ((N : ℝ) / (Q₁ : ℝ))) +
        (N : ℝ) ^ 2 * (1 + Real.log (N : ℝ)) / (Q₁ : ℝ) ≤
        6 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ := by
      have h6 : 2 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ +
          4 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ =
          6 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ := by ring
      linarith only [ht2, ht3, h6]
    have hmul := mul_le_mul_of_nonneg_left hcomb hC_m.le
    have hrew : C_m * (6 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁) =
        6 * C_m * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ := by ring
    nlinarith only [hmul, hrew, hC_m]
  -- Combine all 5 errors
  rw [hdecomp]
  have ht1 := abs_add_le (E_diag + E_cross + E_lav + E_trunc) E_mdiv
  have ht2 := abs_add_le (E_diag + E_cross + E_lav) E_trunc
  have ht3 := abs_add_le (E_diag + E_cross) E_lav
  have ht4 := abs_add_le E_diag E_cross
  have hQN_nn : 0 ≤ (Q : ℝ) ^ ((5 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) := by positivity
  have hCm_le : C_m ≤ C_t := by
    dsimp [C_t]; linarith [hC_d, hC_θ, Real.sqrt_nonneg (32 * C_lav), hC_m]
  have hterm1 : C_m * (Q : ℝ) ^ ((5 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) ≤
      C_t * ((Q : ℝ) ^ ((5 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4)) := by
    have := mul_le_mul_of_nonneg_right hCm_le hQN_nn
    linarith only [this]
  have hterm2 : (C_d + 2) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ +
      16 * (C_θ + 1) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ +
      (2 * Real.sqrt (32 * C_lav)) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ +
      32 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ +
      6 * C_m * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ =
      C_t * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁) := by
    dsimp [C_t]; ring
  have hRHS : C_t * ((Q : ℝ) ^ ((5 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) +
      (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁) =
      C_t * ((Q : ℝ) ^ ((5 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4)) +
      C_t * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁) := by ring
  linarith only [ht1, ht2, ht3, ht4, hE_diag, hE_cross, hE_lav, hE_trunc, hE_mdiv,
    hterm1, hterm2, hRHS]

private lemma varPsi_sub_varTheta_Ioc_bound (X Q₁ Q A₁ : ℕ) (C_bdh : ℝ) (hC_bdh : 0 < C_bdh)
    (hX : 1 ≤ X) (hQX : Q ≤ X) (hlog_ge1 : 1 ≤ Real.log (X : ℝ))
    (hroot : (Real.log (X : ℝ)) ^ (2 * A₁ + 4) / Real.sqrt (X : ℝ) ≤ 1)
    (hBDH_Q : ∑ q ∈ Finset.Icc 1 Q, varPsi X q ≤
      C_bdh * ((Q : ℝ) * (X : ℝ) * Real.log (X : ℝ) +
               (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A₁ + 2))) :
    |(∑ q ∈ Finset.Ioc Q₁ Q, varPsi X q) - (∑ q ∈ Finset.Ioc Q₁ Q, varTheta X q)| ≤
      (20 + 2 * Real.sqrt (40 * C_bdh)) * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ A₁) := by
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hlog0 : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  let S := (Finset.Ioc Q₁ Q).sigma (fun q => (Finset.Icc 1 q).filter (fun a => a.Coprime q))
  let Xv : ((_ : ℕ) × ℕ) → ℝ := fun p => psiAP X p.1 p.2 - (X : ℝ) / (p.1.totient : ℝ)
  let Yv : ((_ : ℕ) × ℕ) → ℝ := fun p => thetaAP X p.1 p.2 - (X : ℝ) / (p.1.totient : ℝ)
  let Δ : ((_ : ℕ) × ℕ) → ℝ := fun p => psiAP X p.1 p.2 - thetaAP X p.1 p.2
  have hX_sum : ∑ p ∈ S, (Xv p) ^ 2 = ∑ q ∈ Finset.Ioc Q₁ Q, varPsi X q :=
    Finset.sum_sigma _ _ (fun p => (Xv p) ^ 2)
  have hY_sum : ∑ p ∈ S, (Yv p) ^ 2 = ∑ q ∈ Finset.Ioc Q₁ Q, varTheta X q :=
    Finset.sum_sigma _ _ (fun p => (Yv p) ^ 2)
  have hdiff_eq : (∑ p ∈ S, (Xv p) ^ 2) - (∑ p ∈ S, (Yv p) ^ 2) =
      2 * (∑ p ∈ S, Xv p * Δ p) - (∑ p ∈ S, (Δ p) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp [Xv, Yv, Δ]; ring
  have hsub : Finset.Ioc Q₁ Q ⊆ Finset.Icc 1 Q := by
    intro q hq; simp only [Finset.mem_Ioc, Finset.mem_Icc] at hq ⊢; omega
  have hΔ_bd : ∑ p ∈ S, (Δ p) ^ 2 ≤ 20 * (X : ℝ) * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    rw [Finset.sum_sigma]
    have h1 : (∑ q ∈ Finset.Ioc Q₁ Q, ∑ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q),
        (psiAP X q a - thetaAP X q a) ^ 2) ≤
        ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q),
          (psiAP X q a - thetaAP X q a) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact h1.trans (sum_psi_sub_theta_sq_le X Q hX hQX)
  have hrt := (div_le_iff₀ (Real.sqrt_pos.mpr hX0)).mp hroot
  have hsqx : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hX0.le
  have hΔ_small : ∑ p ∈ S, (Δ p) ^ 2 ≤ 20 * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ A₁) := by
    refine hΔ_bd.trans ?_
    have hpow : (Real.log (X : ℝ)) ^ (A₁ + 2) ≤ Real.sqrt (X : ℝ) :=
      (pow_le_pow_right₀ hlog_ge1 (by omega : A₁ + 2 ≤ 2 * A₁ + 4)).trans (by linarith)
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    calc 20 * (X : ℝ) * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ A₁
        = 20 * (X : ℝ) * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ (A₁ + 2) := by
          rw [show A₁ + 2 = 2 + A₁ by omega, pow_add]; ring
      _ ≤ 20 * (X : ℝ) * Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 20 * (X : ℝ) * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by ring
      _ = 20 * (X : ℝ) ^ 2 := by rw [hsqx]; ring
  have hX_bd : ∑ p ∈ S, (Xv p) ^ 2 ≤ 2 * C_bdh * (X : ℝ) ^ 2 * Real.log (X : ℝ) := by
    rw [hX_sum]
    have h1 : ∑ q ∈ Finset.Ioc Q₁ Q, varPsi X q ≤ ∑ q ∈ Finset.Icc 1 Q, varPsi X q :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine h1.trans (hBDH_Q.trans ?_)
    have h1' : (Q : ℝ) * (X : ℝ) * Real.log (X : ℝ) ≤ (X : ℝ) ^ 2 * Real.log (X : ℝ) := by
      have hQX' : (Q : ℝ) ≤ (X : ℝ) := by exact_mod_cast hQX
      have := mul_le_mul_of_nonneg_right hQX' hX0.le
      have := mul_le_mul_of_nonneg_right this hlog0.le
      nlinarith only [this]
    have h2' : (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A₁ + 2) ≤ (X : ℝ) ^ 2 * Real.log (X : ℝ) := by
      have hden : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ (A₁ + 2) := one_le_pow₀ hlog_ge1
      have hd : (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A₁ + 2) ≤ (X : ℝ) ^ 2 :=
        div_le_self (sq_nonneg _) hden
      nlinarith only [hd, hlog_ge1, sq_nonneg (X : ℝ)]
    nlinarith only [h1', h2', hC_bdh]
  have hCS_bd : |∑ p ∈ S, Xv p * Δ p| ≤
      Real.sqrt (40 * C_bdh) * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ A₁) := by
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq S Xv Δ
    have hsq_le : (∑ p ∈ S, Xv p * Δ p) ^ 2 ≤
        (Real.sqrt (40 * C_bdh) * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ A₁)) ^ 2 := by
      refine hCS.trans ?_
      calc (∑ p ∈ S, (Xv p) ^ 2) * (∑ p ∈ S, (Δ p) ^ 2)
          ≤ (2 * C_bdh * (X : ℝ) ^ 2 * Real.log (X : ℝ)) *
              (20 * (X : ℝ) * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2) :=
            mul_le_mul hX_bd hΔ_bd (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = (40 * C_bdh) * ((X : ℝ) ^ 3 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3) := by ring
        _ ≤ (40 * C_bdh) * ((X : ℝ) ^ 4 / (Real.log (X : ℝ)) ^ (2 * A₁)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [le_div_iff₀ (by positivity)]
            have hpow : (Real.log (X : ℝ)) ^ (2 * A₁ + 3) ≤ Real.sqrt (X : ℝ) :=
              (pow_le_pow_right₀ hlog_ge1 (by omega : 2 * A₁ + 3 ≤ 2 * A₁ + 4)).trans (by linarith)
            calc (X : ℝ) ^ 3 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 3 *
                  (Real.log (X : ℝ)) ^ (2 * A₁)
                = (X : ℝ) ^ 3 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ (2 * A₁ + 3) := by
                  rw [show 2 * A₁ + 3 = 3 + 2 * A₁ by omega, pow_add]; ring
              _ ≤ (X : ℝ) ^ 3 * Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) :=
                  mul_le_mul_of_nonneg_left hpow (by positivity)
              _ = (X : ℝ) ^ 3 * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by ring
              _ = (X : ℝ) ^ 4 := by rw [hsqx]; ring
        _ = (Real.sqrt (40 * C_bdh) * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ A₁)) ^ 2 := by
            rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), ← pow_mul, ← pow_mul, mul_comm A₁ 2]
    have hsqrt_le := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at hsqrt_le
  rw [← hX_sum, ← hY_sum, hdiff_eq]
  have htr := abs_sub (2 * ∑ p ∈ S, Xv p * Δ p) (∑ p ∈ S, (Δ p) ^ 2)
  have hΔ_nn : 0 ≤ ∑ p ∈ S, (Δ p) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hΔ_nn] at htr
  linarith only [htr, hCS_bd, hΔ_small]

private lemma varPsi_large_X (c_off C_m : ℝ) (hC_m : 0 < C_m)
    (hMdiv : ∀ (X Q₁ Q : ℕ), 4 ≤ X → (X : ℝ) ≤ (Q₁ : ℝ) ^ 2 → Q₁ < Q → Q ≤ X →
      |(2 * (∑ q ∈ Finset.Ioc Q₁ Q, ∑ k ∈ Finset.Icc 1 (X / q),
              ((k : ℝ) / (k.totient : ℝ)) * ((X + 1 - q * k : ℕ) : ℝ)) -
        (X : ℝ) ^ 2 * (∑ q ∈ Finset.Ioc Q₁ Q, (1 : ℝ) / (q.totient : ℝ))) -
       (-(Q : ℝ) * (X : ℝ) * Real.log ((X : ℝ) / (Q : ℝ)) - c_off * (Q : ℝ) * (X : ℝ))| ≤
        C_m * ((Q : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4) +
               (Q₁ : ℝ) * (X : ℝ) * (1 + Real.log ((X : ℝ) / (Q₁ : ℝ))) +
               (X : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) / (Q₁ : ℝ)))
    (A : ℝ) (_hA : 0 < A) :
    ∃ C_l : ℝ, 0 < C_l ∧ ∃ X₀ : ℕ, 3 ≤ X₀ ∧
      ∀ (X Q : ℕ), X₀ ≤ X → 1 ≤ Q → Q ≤ X →
        |(∑ q ∈ Finset.Icc 1 Q, varPsi X q) -
          ((Q : ℝ) * (X : ℝ) * Real.log (Q : ℝ) - (1 + c_off) * (Q : ℝ) * (X : ℝ))| ≤
          C_l * ((Q : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4) +
                 (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ (-A)) := by
  let A₁ : ℕ := max 2 (⌈A⌉₊ + 2)
  have hA₁ : 2 ≤ A₁ := le_max_left _ _
  have hA_le : A ≤ (A₁ : ℝ) :=
    (Nat.le_ceil A).trans (by exact_mod_cast (by omega : ⌈A⌉₊ ≤ A₁))
  obtain ⟨C_bdh, hC_bdh, hBDH⟩ :=
    Conjectures.Goldbach.BarbanDavenportHalberstam1966PrimesApVariance
      ((A₁ + 2 : ℕ) : ℝ) (by positivity)
  obtain ⟨C_t, hC_t, N_t, hN_t100, hTheta⟩ := sum_Ioc_varTheta_refined c_off C_m hC_m hMdiv A₁ hA₁
  have hlog_inf : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hQ1_inf : Tendsto (fun X : ℕ => (X : ℝ) / (Real.log (X : ℝ)) ^ (A₁ + 2)) atTop atTop := by
    have h1 := (isLittleO_log_rpow_rpow_atTop ((A₁ + 2 : ℕ) : ℝ)
      (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    have hpos : ∀ᶠ x : ℝ in atTop, 0 < (Real.log x) ^ (A₁ + 2) / x := by
      filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
      have hL : 0 < Real.log x := Real.log_pos (by linarith)
      positivity
    have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa only [Real.rpow_natCast, Real.rpow_one] using h1) hpos)
    have hreal : Tendsto (fun x : ℝ => x / (Real.log x) ^ (A₁ + 2)) atTop atTop := by
      refine hinv.congr' ?_
      filter_upwards [eventually_ge_atTop (3 : ℝ)] with x _
      simp [inv_div]
    exact hreal.comp tendsto_natCast_atTop_atTop
  have hroot_o : Tendsto (fun X : ℕ =>
      (Real.log (X : ℝ)) ^ (2 * A₁ + 4) / Real.sqrt (X : ℝ)) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop ((2 * A₁ + 4 : ℕ) : ℝ)
      (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have hreal : Tendsto (fun x : ℝ => (Real.log x) ^ (2 * A₁ + 4) / Real.sqrt x) atTop (𝓝 0) := by
      simpa only [Real.rpow_natCast, ← Real.sqrt_eq_rpow] using h1
    exact hreal.comp tendsto_natCast_atTop_atTop
  have hEv : ∀ᶠ X : ℕ in atTop,
      max N_t 100 ≤ X ∧ 4 ≤ Real.log (X : ℝ) ∧
      4 ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ (A₁ + 2) ∧
      (Real.log (X : ℝ)) ^ (2 * A₁ + 4) / Real.sqrt (X : ℝ) ≤ 1 / 2 := by
    filter_upwards [eventually_ge_atTop (max N_t 100),
      hlog_inf.eventually_ge_atTop 4,
      hQ1_inf.eventually_ge_atTop 4,
      hroot_o.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with X h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hEv
  let C_l : ℝ := 2 * C_bdh + |1 + c_off| + 21 + 2 * Real.sqrt (40 * C_bdh) + C_t
  refine ⟨C_l, by dsimp [C_l]; positivity, max X₀ 100, by omega, ?_⟩
  intro X Q hX hQ1 hQX
  obtain ⟨hXmax, hlog4, hQ1_ge4, hroot_half⟩ := hX₀ X ((le_max_left _ _).trans hX)
  have hX_ge_Nt : N_t ≤ X := (le_max_left _ _).trans hXmax
  have hX100 : 100 ≤ X := (le_max_right _ _).trans hXmax
  have hX3 : 3 ≤ X := by omega
  have hX0 : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlog0 : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by linarith
  have hlogA_le : (Real.log (X : ℝ)) ^ A ≤ (Real.log (X : ℝ)) ^ A₁ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hlog_ge1 hA_le
  have hXA_mono : (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ A₁ ≤
      (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ (-A) := by
    rw [Real.rpow_neg hlog0.le, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (Real.rpow_pos_of_pos hlog0 A) hlogA_le
  have hQX_rpow_nn : 0 ≤ (Q : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4) := by positivity
  have hbdh_apply : ∀ qmax : ℕ, 1 ≤ qmax → qmax ≤ X →
      ∑ q ∈ Finset.Icc 1 qmax, varPsi X q ≤
        C_bdh * ((qmax : ℝ) * (X : ℝ) * Real.log (X : ℝ) +
                 (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A₁ + 2)) := by
    intro qmax hqm1 hqmX
    have h := hBDH (X : ℝ) qmax (by exact_mod_cast hX3) hqm1 (by exact_mod_cast hqmX)
    simp only [Nat.floor_natCast] at h
    rw [Real.rpow_natCast] at h
    convert h using 1
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold varPsi psiAP
    refine Finset.sum_congr (by ext a; simp) fun a _ => ?_
    congr 2
    exact Finset.sum_congr (by ext n; simp) fun _ _ => rfl
  let Q₁ : ℕ := ⌊(X : ℝ) / (Real.log (X : ℝ)) ^ (A₁ + 2)⌋₊
  have hQ₁_hi : (Q₁ : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ (A₁ + 2) := Nat.floor_le (by positivity)
  have hQ₁_lo : (X : ℝ) / (2 * (Real.log (X : ℝ)) ^ (A₁ + 2)) ≤ (Q₁ : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((X : ℝ) / (Real.log (X : ℝ)) ^ (A₁ + 2))
    change (X : ℝ) / (Real.log (X : ℝ)) ^ (A₁ + 2) < (Q₁ : ℝ) + 1 at hlt
    have h2 : (X : ℝ) / (2 * (Real.log (X : ℝ)) ^ (A₁ + 2)) =
        ((X : ℝ) / (Real.log (X : ℝ)) ^ (A₁ + 2)) / 2 := by ring
    linarith
  have hQ₁_1 : 1 ≤ Q₁ := by
    have hlt := Nat.lt_floor_add_one ((X : ℝ) / (Real.log (X : ℝ)) ^ (A₁ + 2))
    have : (1 : ℝ) ≤ (Q₁ : ℝ) := by linarith
    exact_mod_cast this
  have hQ₁_le_X : Q₁ ≤ X := by
    have h1 : (Q₁ : ℝ) ≤ (X : ℝ) := hQ₁_hi.trans (div_le_self hX0.le (one_le_pow₀ hlog_ge1))
    exact_mod_cast h1
  have hX_le_Q₁_sq : (X : ℝ) ≤ (Q₁ : ℝ) ^ 2 := by
    have hrt := (div_le_iff₀ (Real.sqrt_pos.mpr hX0)).mp hroot_half
    have hpow : (Real.log (X : ℝ)) ^ (A₁ + 2) ≤ (Real.log (X : ℝ)) ^ (2 * A₁ + 4) :=
      pow_le_pow_right₀ hlog_ge1 (by omega)
    have h2log : 2 * (Real.log (X : ℝ)) ^ (A₁ + 2) ≤ Real.sqrt (X : ℝ) := by linarith
    have hsqrt_le : Real.sqrt (X : ℝ) ≤ (X : ℝ) / (2 * (Real.log (X : ℝ)) ^ (A₁ + 2)) := by
      rw [le_div_iff₀ (by positivity)]
      calc Real.sqrt (X : ℝ) * (2 * (Real.log (X : ℝ)) ^ (A₁ + 2))
          ≤ Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) :=
            mul_le_mul_of_nonneg_left h2log (Real.sqrt_nonneg _)
        _ = (X : ℝ) := Real.mul_self_sqrt hX0.le
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hsqrt_le.trans hQ₁_lo) 2
    rwa [Real.sq_sqrt hX0.le] at hsq
  have hsmall_bdh (qmax : ℕ) (hqm1 : 1 ≤ qmax) (hqm : qmax ≤ Q₁) :
      ∑ q ∈ Finset.Icc 1 qmax, varPsi X q ≤ 2 * C_bdh * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ A₁) := by
    have hqm_le : (qmax : ℝ) * (X : ℝ) * Real.log (X : ℝ) ≤
        (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ A₁ := by
      have hqm' : (qmax : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ (A₁ + 2) :=
        (by exact_mod_cast hqm : (qmax : ℝ) ≤ (Q₁ : ℝ)).trans hQ₁_hi
      calc (qmax : ℝ) * (X : ℝ) * Real.log (X : ℝ)
          ≤ ((X : ℝ) / (Real.log (X : ℝ)) ^ (A₁ + 2)) * (X : ℝ) * Real.log (X : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqm' hX0.le) hlog0.le
        _ = (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A₁ + 1) := by
            rw [show A₁ + 2 = (A₁ + 1) + 1 by omega, pow_succ]; field_simp
        _ ≤ (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ A₁ :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
              (pow_le_pow_right₀ hlog_ge1 (by omega))
    have htail_le : (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A₁ + 2) ≤
        (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ A₁ :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (pow_le_pow_right₀ hlog_ge1 (by omega))
    refine (hbdh_apply qmax hqm1 (hqm.trans hQ₁_le_X)).trans ?_
    nlinarith only [hqm_le, htail_le, hC_bdh]
  by_cases hQQ₁ : Q ≤ Q₁
  · have hsum_nn : 0 ≤ ∑ q ∈ Finset.Icc 1 Q, varPsi X q :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsum_bd := hsmall_bdh Q hQ1 hQQ₁
    have hQ_le : (Q : ℝ) * (X : ℝ) * Real.log (X : ℝ) ≤
        (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ A₁ := by
      have hQ' : (Q : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ (A₁ + 2) :=
        (by exact_mod_cast hQQ₁ : (Q : ℝ) ≤ (Q₁ : ℝ)).trans hQ₁_hi
      calc (Q : ℝ) * (X : ℝ) * Real.log (X : ℝ)
          ≤ ((X : ℝ) / (Real.log (X : ℝ)) ^ (A₁ + 2)) * (X : ℝ) * Real.log (X : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ' hX0.le) hlog0.le
        _ = (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A₁ + 1) := by
            rw [show A₁ + 2 = (A₁ + 1) + 1 by omega, pow_succ]; field_simp
        _ ≤ (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ A₁ :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
              (pow_le_pow_right₀ hlog_ge1 (by omega))
    have hmain_bd : |(Q : ℝ) * (X : ℝ) * Real.log (Q : ℝ) - (1 + c_off) * (Q : ℝ) * (X : ℝ)| ≤
        (1 + |1 + c_off|) * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ A₁) := by
      have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ1)
      have hlogQ_le : Real.log (Q : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by exact_mod_cast hQ1) (by exact_mod_cast hQX)
      have h1 : |(Q : ℝ) * (X : ℝ) * Real.log (Q : ℝ)| ≤ (Q : ℝ) * (X : ℝ) * Real.log (X : ℝ) := by
        rw [abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left hlogQ_le (by positivity)
      have h2 : |(1 + c_off) * (Q : ℝ) * (X : ℝ)| ≤
          |1 + c_off| * ((Q : ℝ) * (X : ℝ) * Real.log (X : ℝ)) := by
        rw [mul_assoc, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (Q : ℝ) * (X : ℝ) by positivity)]
        have hQX_le : (Q : ℝ) * (X : ℝ) ≤ (Q : ℝ) * (X : ℝ) * Real.log (X : ℝ) :=
          le_mul_of_one_le_right (by positivity) hlog_ge1
        exact mul_le_mul_of_nonneg_left hQX_le (abs_nonneg _)
      have htr := abs_sub ((Q : ℝ) * (X : ℝ) * Real.log (Q : ℝ)) ((1 + c_off) * (Q : ℝ) * (X : ℝ))
      have h3 : (1 + |1 + c_off|) * ((Q : ℝ) * (X : ℝ) * Real.log (X : ℝ)) ≤
          (1 + |1 + c_off|) * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ A₁) :=
        mul_le_mul_of_nonneg_left hQ_le (by positivity)
      linarith only [htr, h1, h2, h3]
    have htr := abs_sub (∑ q ∈ Finset.Icc 1 Q, varPsi X q)
      ((Q : ℝ) * (X : ℝ) * Real.log (Q : ℝ) - (1 + c_off) * (Q : ℝ) * (X : ℝ))
    rw [abs_of_nonneg hsum_nn] at htr
    have hC_le : 2 * C_bdh + (1 + |1 + c_off|) ≤ C_l := by
      dsimp [C_l]; linarith [hC_t, Real.sqrt_nonneg (40 * C_bdh)]
    have h1 := mul_le_mul hC_le hXA_mono (by positivity) (by dsimp [C_l]; positivity)
    have hCl_nn : 0 ≤ C_l := by dsimp [C_l]; positivity
    nlinarith only [htr, hsum_bd, hmain_bd, h1, hQX_rpow_nn, hCl_nn]
  · push Not at hQQ₁
    have hdisj : Disjoint (Finset.Icc 1 Q₁) (Finset.Ioc Q₁ Q) := by
      rw [Finset.disjoint_left]; intro q h1 h2
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    have hunion : Finset.Icc 1 Q₁ ∪ Finset.Ioc Q₁ Q = Finset.Icc 1 Q := by
      ext q; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hsplit_sum : ∑ q ∈ Finset.Icc 1 Q, varPsi X q =
        (∑ q ∈ Finset.Icc 1 Q₁, varPsi X q) + (∑ q ∈ Finset.Ioc Q₁ Q, varPsi X q) := by
      rw [← hunion, Finset.sum_union hdisj]
    have hPartA : |∑ q ∈ Finset.Icc 1 Q₁, varPsi X q| ≤
        2 * C_bdh * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ A₁) := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact hsmall_bdh Q₁ hQ₁_1 le_rfl
    have hPartB : |(∑ q ∈ Finset.Ioc Q₁ Q, varPsi X q) - (∑ q ∈ Finset.Ioc Q₁ Q, varTheta X q)| ≤
        (20 + 2 * Real.sqrt (40 * C_bdh)) * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ A₁) :=
      varPsi_sub_varTheta_Ioc_bound X Q₁ Q A₁ C_bdh hC_bdh (by omega) hQX hlog_ge1
        (by linarith) (hbdh_apply Q hQ1 hQX)
    have hPartC := hTheta X Q₁ Q hX_ge_Nt hQ₁_1 hX_le_Q₁_sq hQQ₁ hQX hQ₁_lo hQ₁_hi
    have hid : (∑ q ∈ Finset.Icc 1 Q, varPsi X q) -
          ((Q : ℝ) * (X : ℝ) * Real.log (Q : ℝ) - (1 + c_off) * (Q : ℝ) * (X : ℝ)) =
        (∑ q ∈ Finset.Icc 1 Q₁, varPsi X q) +
        ((∑ q ∈ Finset.Ioc Q₁ Q, varPsi X q) - (∑ q ∈ Finset.Ioc Q₁ Q, varTheta X q)) +
        ((∑ q ∈ Finset.Ioc Q₁ Q, varTheta X q) -
          ((Q : ℝ) * (X : ℝ) * Real.log (Q : ℝ) - (1 + c_off) * (Q : ℝ) * (X : ℝ))) := by
      rw [hsplit_sum]; ring
    rw [hid]
    have t1 := abs_add_le
      ((∑ q ∈ Finset.Icc 1 Q₁, varPsi X q) +
        ((∑ q ∈ Finset.Ioc Q₁ Q, varPsi X q) - (∑ q ∈ Finset.Ioc Q₁ Q, varTheta X q)))
      ((∑ q ∈ Finset.Ioc Q₁ Q, varTheta X q) -
        ((Q : ℝ) * (X : ℝ) * Real.log (Q : ℝ) - (1 + c_off) * (Q : ℝ) * (X : ℝ)))
    have t2 := abs_add_le (∑ q ∈ Finset.Icc 1 Q₁, varPsi X q)
      ((∑ q ∈ Finset.Ioc Q₁ Q, varPsi X q) - (∑ q ∈ Finset.Ioc Q₁ Q, varTheta X q))
    have hcoef1 : C_t ≤ C_l := by
      dsimp [C_l]; linarith [hC_bdh, abs_nonneg (1 + c_off), Real.sqrt_nonneg (40 * C_bdh)]
    have hcoef2 : 2 * C_bdh + (20 + 2 * Real.sqrt (40 * C_bdh)) + C_t ≤ C_l := by
      dsimp [C_l]; linarith [abs_nonneg (1 + c_off)]
    have hsum1 : C_t * ((Q : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4)) ≤
        C_l * ((Q : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4)) :=
      mul_le_mul_of_nonneg_right hcoef1 hQX_rpow_nn
    have hsum2 : (2 * C_bdh + (20 + 2 * Real.sqrt (40 * C_bdh)) + C_t) *
          ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ A₁) ≤
        C_l * ((X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ (-A)) :=
      mul_le_mul hcoef2 hXA_mono (by positivity) (by dsimp [C_l]; positivity)
    have hRHS_eq : C_l * ((Q : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4) +
          (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ (-A)) =
        C_l * ((Q : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4)) +
        C_l * ((X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ (-A)) := by ring
    have hL2_eq : 2 * C_bdh * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ A₁) +
          (20 + 2 * Real.sqrt (40 * C_bdh)) * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ A₁) +
          C_t * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ A₁) =
        (2 * C_bdh + (20 + 2 * Real.sqrt (40 * C_bdh)) + C_t) *
          ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ A₁) := by ring
    have hC_eq : C_t * ((Q : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4) +
          (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ A₁) =
        C_t * ((Q : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4)) +
        C_t * ((X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ A₁) := by ring
    linarith only [t1, t2, hPartA, hPartB, hPartC, hsum1, hsum2, hRHS_eq, hL2_eq, hC_eq]

theorem hooley_of_Mdiv_asymp (c_off : ℝ)
    (hMdiv : ∃ C_m : ℝ, 0 < C_m ∧
      ∀ (X Q₁ Q : ℕ), 4 ≤ X → (X : ℝ) ≤ (Q₁ : ℝ) ^ 2 → Q₁ < Q → Q ≤ X →
        |(2 * (∑ q ∈ Finset.Ioc Q₁ Q, ∑ k ∈ Finset.Icc 1 (X / q),
                ((k : ℝ) / (k.totient : ℝ)) * ((X + 1 - q * k : ℕ) : ℝ)) -
          (X : ℝ) ^ 2 * (∑ q ∈ Finset.Ioc Q₁ Q, (1 : ℝ) / (q.totient : ℝ))) -
         (-(Q : ℝ) * (X : ℝ) * Real.log ((X : ℝ) / (Q : ℝ)) - c_off * (Q : ℝ) * (X : ℝ))| ≤
          C_m * ((Q : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4) +
                 (Q₁ : ℝ) * (X : ℝ) * (1 + Real.log ((X : ℝ) / (Q₁ : ℝ))) +
                 (X : ℝ) ^ 2 * (1 + Real.log (X : ℝ)) / (Q₁ : ℝ))) :
    ∀ (A : ℝ), 0 < A →
      ∃ (C : ℝ), 0 < C ∧
        ∀ (X Q : ℕ), 3 ≤ X → 1 ≤ Q → Q ≤ X →
          |(∑ q ∈ Finset.Icc 1 Q,
              ∑ a ∈ (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q),
                ((∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => n % q = a % q),
                    ArithmeticFunction.vonMangoldt n) -
                  (X : ℝ) / (Nat.totient q : ℝ)) ^ 2) -
            ((Q : ℝ) * (X : ℝ) * Real.log (Q : ℝ) - (1 + c_off) * (Q : ℝ) * (X : ℝ))| ≤
            C * (((Q : ℝ) ^ ((5 : ℝ) / 4)) * ((X : ℝ) ^ ((3 : ℝ) / 4)) +
                 ((X : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-A))) := by
  obtain ⟨C_m, hC_m, hM⟩ := hMdiv
  intro A hA
  obtain ⟨C_l, hC_l, X₀, hX₀, hLarge⟩ := varPsi_large_X c_off C_m hC_m hM A hA
  have hX₀_pos : (0 : ℝ) < (X₀ : ℝ) := by exact_mod_cast (by omega : 0 < X₀)
  have hlogX₀_nn : 0 ≤ Real.log (X₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X₀))
  let M_small : ℝ :=
    (X₀ : ℝ) ^ 2 * ((X₀ : ℝ) * (1 + Real.log (X₀ : ℝ))) ^ 2 +
    (X₀ : ℝ) ^ 2 * Real.log (X₀ : ℝ) + |1 + c_off| * (X₀ : ℝ) ^ 2 + 1
  refine ⟨max C_l M_small, lt_of_lt_of_le hC_l (le_max_left _ _), ?_⟩
  intro X Q hX3 hQ1 hQX
  have hbridge :
      (∑ q ∈ Finset.Icc 1 Q,
        ∑ a ∈ (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q),
          ((∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => n % q = a % q),
              ArithmeticFunction.vonMangoldt n) -
            (X : ℝ) / (Nat.totient q : ℝ)) ^ 2) =
      ∑ q ∈ Finset.Icc 1 Q, varPsi X q := by
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold varPsi psiAP
    refine Finset.sum_congr (by ext a; simp) fun a _ => ?_
    congr 2
  rw [hbridge]
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hRHS_ge1 : (1 : ℝ) ≤ (Q : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4) +
      (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ (-A) := by
    have h1 : (1 : ℝ) ≤ (Q : ℝ) ^ ((5 : ℝ) / 4) :=
      Real.one_le_rpow (by exact_mod_cast hQ1) (by norm_num)
    have h2 : (1 : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 4) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
    have h3 : 0 ≤ (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ (-A) :=
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hlogX_pos.le _)
    nlinarith only [h1, h2, h3]
  by_cases hbig : X₀ ≤ X
  · refine (hLarge X Q hbig hQ1 hQX).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left C_l M_small) (by linarith only [hRHS_ge1])
  · push Not at hbig
    have hX_le_X₀ : (X : ℝ) ≤ (X₀ : ℝ) := by exact_mod_cast hbig.le
    have hQ_le_X₀ : (Q : ℝ) ≤ (X₀ : ℝ) := by exact_mod_cast (hQX.trans hbig.le)
    have hsum_bd : ∑ q ∈ Finset.Icc 1 Q, varPsi X q ≤
        (X₀ : ℝ) ^ 2 * ((X₀ : ℝ) * (1 + Real.log (X₀ : ℝ))) ^ 2 := by
      have hq_bd (q : ℕ) (hq : q ∈ Finset.Icc 1 Q) :
          varPsi X q ≤ (X₀ : ℝ) * ((X₀ : ℝ) * (1 + Real.log (X₀ : ℝ))) ^ 2 := by
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
        have hqX₀ : (q : ℝ) ≤ (X₀ : ℝ) := by exact_mod_cast (hqQ.trans (hQX.trans hbig.le))
        have hterm (a : ℕ) : (psiAP X q a - (X : ℝ) / (q.totient : ℝ)) ^ 2 ≤
            ((X₀ : ℝ) * (1 + Real.log (X₀ : ℝ))) ^ 2 := by
          have hpsi_nn : 0 ≤ psiAP X q a :=
            Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
          have hpsi_le : psiAP X q a ≤ (X₀ : ℝ) * Real.log (X₀ : ℝ) := by
            calc psiAP X q a
                ≤ ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
              _ ≤ ∑ _n ∈ Finset.Icc 1 X, Real.log (X₀ : ℝ) := by
                  refine Finset.sum_le_sum fun n hn => ?_
                  refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
                  have hn1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
                  have hnX₀ : (n : ℝ) ≤ (X₀ : ℝ) := by
                    exact_mod_cast ((Finset.mem_Icc.mp hn).2.trans hbig.le)
                  exact Real.log_le_log hn1 hnX₀
              _ = (X : ℝ) * Real.log (X₀ : ℝ) := by
                  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
              _ ≤ (X₀ : ℝ) * Real.log (X₀ : ℝ) :=
                  mul_le_mul_of_nonneg_right hX_le_X₀ hlogX₀_nn
          have hmean_nn : 0 ≤ (X : ℝ) / (q.totient : ℝ) := by positivity
          have hmean_le : (X : ℝ) / (q.totient : ℝ) ≤ (X₀ : ℝ) := by
            have hφ1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
            exact (div_le_self (Nat.cast_nonneg X) hφ1).trans hX_le_X₀
          have habs : |psiAP X q a - (X : ℝ) / (q.totient : ℝ)| ≤
              (X₀ : ℝ) * (1 + Real.log (X₀ : ℝ)) := by
            rw [abs_le]
            constructor <;>
              nlinarith only [hpsi_nn, hpsi_le, hmean_nn, hmean_le, hX₀_pos, hlogX₀_nn]
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        calc varPsi X q
            ≤ ∑ _a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q),
                ((X₀ : ℝ) * (1 + Real.log (X₀ : ℝ))) ^ 2 :=
              Finset.sum_le_sum fun a _ => hterm a
          _ = (q.totient : ℝ) * ((X₀ : ℝ) * (1 + Real.log (X₀ : ℝ))) ^ 2 := by
              rw [Finset.sum_const, coprime_Icc_card q hq1, nsmul_eq_mul]
          _ ≤ (X₀ : ℝ) * ((X₀ : ℝ) * (1 + Real.log (X₀ : ℝ))) ^ 2 := by
              have hφq : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
              exact mul_le_mul_of_nonneg_right (hφq.trans hqX₀) (sq_nonneg _)
      calc ∑ q ∈ Finset.Icc 1 Q, varPsi X q
          ≤ ∑ _q ∈ Finset.Icc 1 Q, (X₀ : ℝ) * ((X₀ : ℝ) * (1 + Real.log (X₀ : ℝ))) ^ 2 :=
            Finset.sum_le_sum hq_bd
        _ = (Q : ℝ) * ((X₀ : ℝ) * ((X₀ : ℝ) * (1 + Real.log (X₀ : ℝ))) ^ 2) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ ≤ (X₀ : ℝ) * ((X₀ : ℝ) * ((X₀ : ℝ) * (1 + Real.log (X₀ : ℝ))) ^ 2) :=
            mul_le_mul_of_nonneg_right hQ_le_X₀ (by positivity)
        _ = (X₀ : ℝ) ^ 2 * ((X₀ : ℝ) * (1 + Real.log (X₀ : ℝ))) ^ 2 := by ring
    have hQX_sq : (Q : ℝ) * (X : ℝ) ≤ (X₀ : ℝ) ^ 2 := by
      have := mul_le_mul hQ_le_X₀ hX_le_X₀ (Nat.cast_nonneg X) hX₀_pos.le
      nlinarith only [this]
    have hmain_bd : |(Q : ℝ) * (X : ℝ) * Real.log (Q : ℝ) - (1 + c_off) * (Q : ℝ) * (X : ℝ)| ≤
        (X₀ : ℝ) ^ 2 * Real.log (X₀ : ℝ) + |1 + c_off| * (X₀ : ℝ) ^ 2 := by
      have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ1)
      have hlogQ_le : Real.log (Q : ℝ) ≤ Real.log (X₀ : ℝ) :=
        Real.log_le_log (by exact_mod_cast hQ1) hQ_le_X₀
      have h1 : |(Q : ℝ) * (X : ℝ) * Real.log (Q : ℝ)| ≤ (X₀ : ℝ) ^ 2 * Real.log (X₀ : ℝ) := by
        rw [abs_of_nonneg (by positivity)]
        exact mul_le_mul hQX_sq hlogQ_le hlogQ_nn (sq_nonneg _)
      have h2 : |(1 + c_off) * (Q : ℝ) * (X : ℝ)| ≤ |1 + c_off| * (X₀ : ℝ) ^ 2 := by
        rw [mul_assoc, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (Q : ℝ) * (X : ℝ) by positivity)]
        exact mul_le_mul_of_nonneg_left hQX_sq (abs_nonneg _)
      have htr := abs_sub ((Q : ℝ) * (X : ℝ) * Real.log (Q : ℝ)) ((1 + c_off) * (Q : ℝ) * (X : ℝ))
      linarith only [htr, h1, h2]
    have hsum_nn : 0 ≤ ∑ q ∈ Finset.Icc 1 Q, varPsi X q :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have habs_small : |(∑ q ∈ Finset.Icc 1 Q, varPsi X q) -
          ((Q : ℝ) * (X : ℝ) * Real.log (Q : ℝ) - (1 + c_off) * (Q : ℝ) * (X : ℝ))| ≤ M_small := by
      have htr := abs_sub (∑ q ∈ Finset.Icc 1 Q, varPsi X q)
        ((Q : ℝ) * (X : ℝ) * Real.log (Q : ℝ) - (1 + c_off) * (Q : ℝ) * (X : ℝ))
      rw [abs_of_nonneg hsum_nn] at htr
      dsimp [M_small]
      linarith only [htr, hsum_bd, hmain_bd]
    calc |(∑ q ∈ Finset.Icc 1 Q, varPsi X q) -
            ((Q : ℝ) * (X : ℝ) * Real.log (Q : ℝ) - (1 + c_off) * (Q : ℝ) * (X : ℝ))|
        ≤ M_small := habs_small
      _ ≤ max C_l M_small * 1 := by rw [mul_one]; exact le_max_right C_l M_small
      _ ≤ max C_l M_small * ((Q : ℝ) ^ ((5 : ℝ) / 4) * (X : ℝ) ^ ((3 : ℝ) / 4) +
            (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ (-A)) :=
          mul_le_mul_of_nonneg_left hRHS_ge1 (le_trans hC_l.le (le_max_left _ _))

end
end Conjectures.Goldbach.Hooley1975BdhVarianceRefinedAsymptoticAux
