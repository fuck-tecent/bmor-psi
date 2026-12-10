import Mathlib
import Conjectures.Goldbach.BarbanDavenportHalberstam1966PrimesApVariance
import Conjectures.Goldbach.EstermannAlmostAllPolylog
import Conjectures.Goldbach.Montgomery1970PrimesApVarianceAsymptotic.TotientSums
import Conjectures.Goldbach.Montgomery1970PrimesApVarianceAsymptotic.MainTerm
import Conjectures.Goldbach.Montgomery1970PrimesApVarianceAsymptotic.TwinPrimeL2

/-!
# Montgomery (1970) Asymptotic Formula for the Variance of Primes in Arithmetic Progressions

Formalizes Hugh L. Montgomery's (1970, Michigan Math. J. 17, 33-39, Theorem eq. (2))
unconditional asymptotic formula for the variance of `vonMangoldt` in arithmetic progressions:
for every `A > 0`, there exists `C_m > 0` such that for all `x >= 3` and `1 <= Q <= x`,
`∑_{q <= Q} ∑_{(a,q)=1} (ψ(x; q, a) - x / φ(q))^2 = Q x log x + O_A(Q x log(2 x / Q) + x^2 / (log x)^A)`.
-/

namespace Conjectures.Goldbach.Montgomery1970PrimesApVarianceAsymptoticAux
noncomputable section

open Finset Filter
open scoped BigOperators Classical Topology
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux

private def psiAP (N q a : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = a % q), ArithmeticFunction.vonMangoldt n

private def thetaAP (N q a : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = a % q), GoldbachMajorArc.primeWeight n

private def varPsi (x : ℝ) (q : ℕ) : ℝ :=
  ∑ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q),
    (psiAP ⌊x⌋₊ q a - x / (q.totient : ℝ)) ^ 2

private def varThetaX (x : ℝ) (q : ℕ) : ℝ :=
  ∑ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q),
    (thetaAP ⌊x⌋₊ q a - x / (q.totient : ℝ)) ^ 2

private def varTheta (N q : ℕ) : ℝ :=
  ∑ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q),
    (thetaAP N q a - (N : ℝ) / (q.totient : ℝ)) ^ 2

private lemma coprime_Icc_card (q : ℕ) (hq : 1 ≤ q) :
    ((Finset.Icc 1 q).filter (fun a => a.Coprime q)).card = q.totient := by
  rw [Nat.totient_eq_card_coprime]
  refine Finset.card_bij (fun a _ => a % q) ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha1, hcop⟩ := Finset.mem_filter.mp ha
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
  rw [sum_coprime_Icc_eq_range q hq (fun r => ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % q = r), f n)]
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
  -- Biject triples (r, m, n) with pairs (k, m)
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
          simp only [A, B, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hp ⊢
          obtain ⟨⟨hrq, hcopr⟩, ⟨⟨hm1, hmN⟩, hmmod⟩, ⟨⟨hn1, hnN⟩, hnmod⟩, hmn⟩ := hp
          have hdvd : q ∣ n - m := by
            have hmodeq : m ≡ n [MOD q] := hmmod.trans hnmod.symm
            exact (Nat.modEq_iff_dvd' hmn.le).mp hmodeq
          have hk_mul : q * ((n - m) / q) = n - m := Nat.mul_div_cancel' hdvd
          have hk1 : 1 ≤ (n - m) / q := by
            by_contra h0; push Not at h0
            have hz : (n - m) / q = 0 := Nat.lt_one_iff.mp h0
            rw [hz, mul_zero] at hk_mul; omega
          have hkN : (n - m) / q ≤ N / q := (Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm, hk_mul]; omega)
          have hcopm : m.Coprime q := by
            rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmmod]
            exact hcopr.gcd_eq_one
          exact ⟨⟨hk1, hkN⟩, ⟨hm1, by omega⟩, hcopm⟩
        · rintro ⟨k, m⟩ hp
          simp only [A, B, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hp ⊢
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
  have hrew : (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Coprime q), GoldbachMajorArc.primeWeight n) =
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
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Coprime q), (GoldbachMajorArc.primeWeight n) ^ 2) ≤
      Real.log (N : ℝ) * Real.log (q : ℝ) := by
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
      exact Finset.mem_image.mpr ⟨h / d, Finset.mem_Icc.mpr ⟨hq1, hqs⟩, Nat.div_div_self hdvd (by omega)⟩
  have hcard : h.divisors.card ≤ 2 * s := by
    calc h.divisors.card
        ≤ (Finset.Icc 1 s ∪ (Finset.Icc 1 s).image (fun k => h / k)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 s).card + ((Finset.Icc 1 s).image (fun k => h / k)).card := Finset.card_union_le _ _
      _ ≤ (Finset.Icc 1 s).card + (Finset.Icc 1 s).card := Nat.add_le_add_left Finset.card_image_le _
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
  have hdiag : (∑ q ∈ Finset.Icc 1 Q, ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime q), (E n) ^ 2) ≤
      2 * (N : ℝ) * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    calc ∑ q ∈ Finset.Icc 1 Q, ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime q), (E n) ^ 2
        ≤ ∑ _q ∈ Finset.Icc 1 Q, ∑ n ∈ Finset.Icc 1 N, (E n) ^ 2 :=
          Finset.sum_le_sum fun _ _ =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ = (Q : ℝ) * ∑ n ∈ Finset.Icc 1 N, (E n) ^ 2 := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2) :=
          mul_le_mul (by exact_mod_cast hQN) hsumE_sq
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg N)
      _ = 2 * (N : ℝ) * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring
  have hoff : (∑ q ∈ Finset.Icc 1 Q, ∑ k ∈ Finset.Icc 1 (N / q),
        ∑ n ∈ (Finset.Icc 1 (N - q * k)).filter (fun n => n.Coprime q), E n * E (n + q * k)) ≤
      8 * (N : ℝ) * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    -- Drop coprimality, reindex by h = q * k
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
          ∑ h ∈ Finset.Icc 1 N, ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => q ∣ h), f h := by
        calc ∑ q ∈ Finset.Icc 1 Q, ∑ k ∈ Finset.Icc 1 (N / q), f (q * k)
            = ∑ p ∈ (Finset.Icc 1 Q).sigma (fun q => Finset.Icc 1 (N / q)), f (p.1 * p.2) :=
              (Finset.sum_sigma (Finset.Icc 1 Q) (fun q => Finset.Icc 1 (N / q)) (fun p => f (p.1 * p.2))).symm
          _ = ∑ p ∈ (Finset.Icc 1 N).sigma (fun h => (Finset.Icc 1 Q).filter (fun q => q ∣ h)), f p.1 := by
              refine Finset.sum_nbij' (fun p => ⟨p.1 * p.2, p.1⟩) (fun p => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_ ?_
              · rintro ⟨q, k⟩ hp
                simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hp ⊢
                obtain ⟨⟨hq1, hqQ⟩, ⟨hk1, hkN⟩⟩ := hp
                have hqk : q * k ≤ N := by
                  have := (Nat.le_div_iff_mul_le hq1).mp hkN; rwa [mul_comm] at this
                exact ⟨⟨Nat.mul_pos hq1 hk1, hqk⟩, ⟨hq1, hqQ⟩, dvd_mul_right q k⟩
              · rintro ⟨h, q⟩ hp
                simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hp ⊢
                obtain ⟨⟨hh1, hhN⟩, ⟨hq1, hqQ⟩, hdvd⟩ := hp
                exact ⟨⟨hq1, hqQ⟩, Nat.div_pos (Nat.le_of_dvd hh1 hdvd) hq1, Nat.div_le_div_right hhN⟩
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
          _ = ∑ h ∈ Finset.Icc 1 N, ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => q ∣ h), f h :=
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
      -- Inject (h, n) ↦ (n, n + h) into Icc 1 N × Icc 1 N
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
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => mul_nonneg (hE_nn p.1) (hE_nn p.2)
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

private lemma sum_primeWeight_sq_asymp :
    ∃ C_d : ℝ, 0 < C_d ∧ ∃ N_d : ℕ, 10 ≤ N_d ∧
      ∀ N : ℕ, N_d ≤ N →
        |∑ n ∈ Finset.Icc 1 N, (GoldbachMajorArc.primeWeight n) ^ 2 -
          (N : ℝ) * Real.log (N : ℝ)| ≤ C_d * (N : ℝ) := by
  obtain ⟨M, hM, x₀, hx₀, hPNT⟩ := GoldbachMajorArc.prime_progression_error 2 1 (by norm_num) (by norm_num)
  have hlog_inf : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrt_o : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (N : ℝ)) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    refine (h1.comp (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    simp only [Function.comp_def]
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    rw [Real.rpow_two, ← Real.sqrt_eq_rpow]
    have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN0.le
    rw [div_eq_div_iff (Real.sqrt_pos.mpr hN0).ne' hN0.ne']
    calc (Real.log (N : ℝ)) ^ 2 * (N : ℝ)
        = (Real.log (N : ℝ)) ^ 2 * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by rw [hsq]
      _ = Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 * Real.sqrt (N : ℝ) := by ring
  have hEv : ∀ᶠ N : ℕ in atTop,
      10 ≤ N ∧ x₀ ≤ (N : ℝ) ∧ 2 ≤ Real.log (N : ℝ) ∧
      Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) ≤ 1 := by
    filter_upwards [eventually_ge_atTop (10 : ℕ),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop x₀,
      hlog_inf.eventually_ge_atTop 2,
      hsqrt_o.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with N h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hEv
  refine ⟨M + 4, by positivity, max N₀ 10, le_max_right _ _, ?_⟩
  intro N hN
  obtain ⟨hN10, hxN, hlog2, hsq1⟩ := hN₀ N ((le_max_left _ _).trans hN)
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog0 : (0 : ℝ) < Real.log (N : ℝ) := by linarith
  -- Abel summation for ∑_{n=1}^N primeWeight n ^ 2 = ∑_{n=1}^N primeWeight n * log n
  have hrew : ∑ n ∈ Finset.Icc 1 N, (GoldbachMajorArc.primeWeight n) ^ 2 =
      ∑ n ∈ Finset.Icc 1 N, GoldbachMajorArc.primeWeight n * Real.log (n : ℝ) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold GoldbachMajorArc.primeWeight
    split_ifs <;> ring
  let θ : ℕ → ℝ := fun m => ∑ k ∈ Finset.Icc 1 m, GoldbachMajorArc.primeWeight k
  have hθ_eq (m : ℕ) : θ m = Chebyshev.theta (m : ℝ) := by
    dsimp [θ]
    rw [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_range, Finset.sum_filter]
    have hsub : Finset.Icc 1 m ⊆ Finset.range (m + 1) := by
      intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k _ => rfl
    · intro k hk hnot
      simp only [Finset.mem_range, Finset.mem_Icc] at hk hnot
      have hk0 : k = 0 := by omega
      subst hk0; simp
  have hdiff (n : ℕ) (hn : 1 ≤ n) : θ n - θ (n - 1) = GoldbachMajorArc.primeWeight n := by
    have hset : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n ∉ Finset.Icc 1 (n - 1) := by simp; omega
    dsimp [θ]; rw [hset, Finset.sum_insert hnot]; ring
  have habel : ∑ n ∈ Finset.Icc 1 N, GoldbachMajorArc.primeWeight n * Real.log (n : ℝ) =
      θ N * Real.log (N : ℝ) -
        ∑ n ∈ Finset.Ico 1 N, θ n * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) := by
    have h1 : ∑ n ∈ Finset.Icc 1 N, GoldbachMajorArc.primeWeight n * Real.log (n : ℝ) =
        ∑ n ∈ Finset.Ioc 0 N, (θ n - θ (n - 1)) * Real.log (n : ℝ) := by
      have hset : Finset.Icc 1 N = Finset.Ioc 0 N := rfl
      rw [hset]
      exact Finset.sum_congr rfl fun n hn => by rw [hdiff n (Finset.mem_Ioc.mp hn).1]
    rw [h1, sum_by_parts_Ioc 0 N θ (fun n => Real.log (n : ℝ)), ite_eq_left (by omega : 0 < N)]
    have hθ0 : θ 0 = 0 := by simp [θ]
    rw [hθ0, zero_mul, sub_zero]
    have hneg : ∑ d ∈ Finset.Ico 1 N, θ d * (Real.log (d : ℝ) - Real.log ((d + 1 : ℕ) : ℝ)) =
        -(∑ d ∈ Finset.Ico 1 N, θ d * (Real.log ((d + 1 : ℕ) : ℝ) - Real.log (d : ℝ))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [Nat.zero_add, hneg]; ring
  have htail_nn : 0 ≤ ∑ n ∈ Finset.Ico 1 N, θ n * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) := by
    refine Finset.sum_nonneg fun n hn => mul_nonneg ?_ ?_
    · rw [hθ_eq n]; exact Chebyshev.theta_nonneg _
    · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
      exact sub_nonneg.mpr (Real.log_le_log hn0 (by exact_mod_cast Nat.le_succ n))
  have htail_le : ∑ n ∈ Finset.Ico 1 N, θ n * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ≤
      2 * (N : ℝ) := by
    have h4 : Real.log (4 : ℝ) ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
    calc ∑ n ∈ Finset.Ico 1 N, θ n * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))
        ≤ ∑ _n ∈ Finset.Ico 1 N, (2 : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
          have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
          have hθn : θ n ≤ 2 * (n : ℝ) := by
            rw [hθ_eq n]
            exact (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)).trans
              (mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg n))
          have hlog_step : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
            rw [← Real.log_div (by positivity) hn0.ne']
            refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
            push_cast; field_simp; ring
          have hθ_nn : 0 ≤ θ n := by rw [hθ_eq n]; exact Chebyshev.theta_nonneg _
          have hlog_nn : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) :=
            sub_nonneg.mpr (Real.log_le_log hn0 (by exact_mod_cast Nat.le_succ n))
          calc θ n * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))
              ≤ (2 * (n : ℝ)) * (1 / (n : ℝ)) := mul_le_mul hθn hlog_step hlog_nn (by positivity)
            _ = 2 := by field_simp
      _ = 2 * ((N - 1 : ℕ) : ℝ) := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
      _ ≤ 2 * (N : ℝ) := by
          have : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
          linarith
  have hPNT_1 := hPNT N 1 0 hxN (by omega)
    (by simp only [Nat.cast_one, Real.rpow_one]; linarith) (by omega) (by simp)
  have hcm_eq : GoldbachMajorArc.classMass (N + 1) 1 0 = θ N := by
    rw [hθ_eq N]
    unfold GoldbachMajorArc.classMass
    rw [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_range,
      Finset.sum_filter, Finset.sum_filter]
    simp only [Nat.mod_one, ite_true]
    rfl
  rw [hcm_eq, Nat.totient_one, Nat.cast_one, div_one, Real.log_one, mul_zero, add_zero] at hPNT_1
  have hmain_err : |(θ N - (N : ℝ)) * Real.log (N : ℝ)| ≤ (M + 2) * (N : ℝ) := by
    rw [abs_mul, abs_of_nonneg hlog0.le]
    have hmul := mul_le_mul_of_nonneg_right hPNT_1 hlog0.le
    have h1 : M * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(2 : ℝ)) * Real.log (N : ℝ) ≤ M * (N : ℝ) := by
      rw [Real.rpow_neg hlog0.le, Real.rpow_two]
      have heq : M * (N : ℝ) * ((Real.log (N : ℝ)) ^ 2)⁻¹ * Real.log (N : ℝ) =
          M * (N : ℝ) / Real.log (N : ℝ) := by field_simp
      rw [heq]
      exact div_le_self (by positivity) (by linarith)
    have h2 : 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) * Real.log (N : ℝ) ≤ 2 * (N : ℝ) := by
      have h := (div_le_iff₀ hN0).mp hsq1
      have : Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) := by linarith
      nlinarith only [this]
    linarith only [hmul, h1, h2]
  rw [hrew, habel]
  have hid : θ N * Real.log (N : ℝ) -
        (∑ n ∈ Finset.Ico 1 N, θ n * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))) -
        (N : ℝ) * Real.log (N : ℝ) =
      (θ N - (N : ℝ)) * Real.log (N : ℝ) -
        ∑ n ∈ Finset.Ico 1 N, θ n * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) := by ring
  rw [hid]
  have htri := abs_sub ((θ N - (N : ℝ)) * Real.log (N : ℝ))
    (∑ n ∈ Finset.Ico 1 N, θ n * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)))
  rw [abs_of_nonneg htail_nn] at htri
  linarith only [htri, hmain_err, htail_le]

private lemma sum_Ioc_varTheta_asymp (A₁ : ℕ) (hA₁ : 2 ≤ A₁) :
    ∃ C_t : ℝ, 0 < C_t ∧ ∃ N_t : ℕ, 100 ≤ N_t ∧
      ∀ (N Q₁ Q : ℕ), N_t ≤ N → 1 ≤ Q₁ → Q₁ < Q → Q ≤ N →
        (N : ℝ) / (2 * (Real.log (N : ℝ)) ^ (A₁ + 2)) ≤ (Q₁ : ℝ) →
        (Q₁ : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 2) →
        |(∑ q ∈ Finset.Ioc Q₁ Q, varTheta N q) - ((Q - Q₁ : ℕ) : ℝ) * (N : ℝ) * Real.log (N : ℝ)| ≤
          C_t * ((Q : ℝ) * (N : ℝ) * (1 + Real.log ((N : ℝ) / (Q : ℝ))) +
                 (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁) := by
  let B₁ := 2 * A₁ + 12
  obtain ⟨C_lav, hC_lav, N_lav, hN_lav100, hLav⟩ := lavrik_twinPrime_L2 A₁ hA₁
  obtain ⟨C_d, hC_d, N_d, _, hDiag⟩ := sum_primeWeight_sq_asymp
  obtain ⟨M_p, hM_p, x_p, _, hPNT⟩ :=
    GoldbachMajorArc.prime_progression_error ((A₁ + 2 : ℕ) : ℝ) 1 (by positivity) (by norm_num)
  have hlog_inf : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow_o (k : ℕ) : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ k / (N : ℝ)) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    refine (h1.comp (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N _
    simp only [Function.comp_def, Real.rpow_natCast, Real.rpow_one]
  have hsqrt_o : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ (A₁ + 2) / (N : ℝ)) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop ((A₁ + 2 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    refine (h1.comp (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    simp only [Function.comp_def, Real.rpow_natCast]
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    rw [← Real.sqrt_eq_rpow]
    have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN0.le
    rw [div_eq_div_iff (Real.sqrt_pos.mpr hN0).ne' hN0.ne']
    calc (Real.log (N : ℝ)) ^ (A₁ + 2) * (N : ℝ)
        = (Real.log (N : ℝ)) ^ (A₁ + 2) * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by rw [hsq]
      _ = Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ (A₁ + 2) * Real.sqrt (N : ℝ) := by ring
  have hEv : ∀ᶠ N : ℕ in atTop,
      max (max N_lav N_d) 100 ≤ N ∧ x_p ≤ (N : ℝ) ∧ 4 ≤ Real.log (N : ℝ) ∧
      (Real.log (N : ℝ)) ^ (4 * A₁ + 20) / (N : ℝ) ≤ 1 / (4 : ℝ) ^ (B₁ + 4) ∧
      Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ (A₁ + 2) / (N : ℝ) ≤ 1 := by
    filter_upwards [eventually_ge_atTop (max (max N_lav N_d) 100),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop x_p,
      hlog_inf.eventually_ge_atTop 4,
      (hpow_o (4 * A₁ + 20)).eventually_le_const (by positivity : (0 : ℝ) < 1 / (4 : ℝ) ^ (B₁ + 4)),
      hsqrt_o.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with N h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hEv
  let C_t : ℝ := C_d + 16 * M_p + 40 + 40000 + 2 * Real.sqrt (32 * C_lav)
  refine ⟨C_t, by dsimp [C_t]; positivity, max N₀ 100, le_max_right _ _, ?_⟩
  intro N Q₁ Q hN hQ₁ hQ₁Q hQN hQ₁_lo hQ₁_hi
  obtain ⟨hNmax, hxN, hlog4, hpow_small, hsq_small⟩ := hN₀ N ((le_max_left _ _).trans hN)
  have hN100 : 100 ≤ N := (le_max_right _ _).trans hNmax
  have hNlav : N_lav ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hNmax
  have hNd : N_d ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hNmax
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hQ0 : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQ₁0 : (0 : ℝ) < (Q₁ : ℝ) := by exact_mod_cast hQ₁
  have hlog0 : (0 : ℝ) < Real.log (N : ℝ) := by linarith
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by linarith
  have hlogQ_nn : 0 ≤ Real.log ((N : ℝ) / (Q : ℝ)) :=
    Real.log_nonneg ((one_le_div hQ0).mpr (by exact_mod_cast hQN))
  let D := GoldbachMajorArc.Polylog.cutoff B₁ N
  have hL₂_ge : Real.log (N : ℝ) ≤ (Nat.log 2 (N + 2) : ℝ) := by
    have hlt : N < 2 ^ (Nat.log 2 (N + 2) + 1) :=
      lt_trans (by omega : N < N + 2) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (N + 2))
    have h1 := Real.log_le_log hN0 (by exact_mod_cast hlt.le : (N : ℝ) ≤ ((2 ^ (Nat.log 2 (N + 2) + 1) : ℕ) : ℝ))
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
            have hr : (Real.log (N : ℝ)) ^ (A₁ + 3) = (Real.log (N : ℝ)) ^ (A₁ + 2) * Real.log (N : ℝ) := by
              rw [show A₁ + 3 = (A₁ + 2) + 1 by omega, pow_succ]
            nlinarith only [hlog4, pow_pos hlog0 (A₁ + 2), hr]
        _ ≤ (Real.log (N : ℝ)) ^ B₁ := pow_le_pow_right₀ hlog_ge1 (by dsimp [B₁]; omega)
        _ ≤ ((Nat.log 2 (N + 2) : ℝ)) ^ B₁ := pow_le_pow_left₀ hlog0.le hL₂_ge B₁
        _ = (D : ℝ) := by dsimp [D, GoldbachMajorArc.Polylog.cutoff]; rw [Nat.cast_pow]
    exact_mod_cast h1
  -- Expand varTheta N q for each q ∈ Ioc Q₁ Q
  have hvar_eq (q : ℕ) (hq : q ∈ Finset.Ioc Q₁ Q) :
      varTheta N q =
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime q), (GoldbachMajorArc.primeWeight n) ^ 2) +
        2 * (∑ k ∈ Finset.Icc 1 (N / q), twinCorr N (q * k)) -
        2 * (N : ℝ) / (q.totient : ℝ) *
          (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime q), GoldbachMajorArc.primeWeight n) +
        (N : ℝ) ^ 2 / (q.totient : ℝ) := by
    have hq1 : 1 ≤ q := by have := (Finset.mem_Ioc.mp hq).1; omega
    have hφ0 : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq1).ne'
    unfold varTheta
    have hexp : ∀ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q),
        (thetaAP N q a - (N : ℝ) / (q.totient : ℝ)) ^ 2 =
        (thetaAP N q a) ^ 2 - (2 * (N : ℝ) / (q.totient : ℝ)) * thetaAP N q a +
          ((N : ℝ) / (q.totient : ℝ)) ^ 2 := fun _ _ => by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, coprime_Icc_card q hq1, nsmul_eq_mul]
    have hsq := sum_coprime_sq_expand N q hq1 GoldbachMajorArc.primeWeight
    have hlin := sum_coprime_classes_eq N q hq1 GoldbachMajorArc.primeWeight
    have hoff_eq : ∑ k ∈ Finset.Icc 1 (N / q),
          ∑ n ∈ (Finset.Icc 1 (N - q * k)).filter (fun n => n.Coprime q),
            GoldbachMajorArc.primeWeight n * GoldbachMajorArc.primeWeight (n + q * k) =
        ∑ k ∈ Finset.Icc 1 (N / q), twinCorr N (q * k) :=
      Finset.sum_congr rfl fun k hk => primeWeight_offDiag_coprime_eq N q k hq1 (Finset.mem_Icc.mp hk).1
    rw [hoff_eq] at hsq
    change (∑ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q), (thetaAP N q a) ^ 2) = _ at hsq
    change (∑ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q), thetaAP N q a) = _ at hlin
    rw [hsq, hlin]
    have hconst : (q.totient : ℝ) * ((N : ℝ) / (q.totient : ℝ)) ^ 2 = (N : ℝ) ^ 2 / (q.totient : ℝ) := by
      field_simp
    rw [hconst]
  -- Sum over q ∈ Ioc Q₁ Q and split into 4 cleanly bounded errors
  let E_diag : ℝ := (∑ q ∈ Finset.Ioc Q₁ Q,
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime q), (GoldbachMajorArc.primeWeight n) ^ 2) -
      ((Q - Q₁ : ℕ) : ℝ) * (N : ℝ) * Real.log (N : ℝ)
  let E_cross : ℝ := ∑ q ∈ Finset.Ioc Q₁ Q,
      (2 * (N : ℝ) / (q.totient : ℝ)) *
        ((N : ℝ) - ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime q), GoldbachMajorArc.primeWeight n)
  let E_lav : ℝ := 2 * ∑ q ∈ Finset.Ioc Q₁ Q, ∑ k ∈ Finset.Icc 1 (N / q),
      (twinCorr N (q * k) - ((N + 1 - q * k : ℕ) : ℝ) * truncSing D (q * k))
  let E_main : ℝ := 2 * (∑ q ∈ Finset.Ioc Q₁ Q, ∑ k ∈ Finset.Icc 1 (N / q),
      ((N + 1 - q * k : ℕ) : ℝ) * truncSing D (q * k)) -
      (N : ℝ) ^ 2 * (∑ q ∈ Finset.Ioc Q₁ Q, (1 : ℝ) / (q.totient : ℝ))
  have hdecomp : (∑ q ∈ Finset.Ioc Q₁ Q, varTheta N q) -
      ((Q - Q₁ : ℕ) : ℝ) * (N : ℝ) * Real.log (N : ℝ) =
      E_diag + E_cross + E_lav + E_main := by
    rw [Finset.sum_congr rfl hvar_eq]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp [E_diag, E_cross, E_lav, E_main]
    have hc1 : ∑ q ∈ Finset.Ioc Q₁ Q, (2 * (N : ℝ) / (q.totient : ℝ)) *
          ((N : ℝ) - ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime q), GoldbachMajorArc.primeWeight n) =
        2 * (N : ℝ) ^ 2 * (∑ q ∈ Finset.Ioc Q₁ Q, (1 : ℝ) / (q.totient : ℝ)) -
        ∑ q ∈ Finset.Ioc Q₁ Q, (2 * (N : ℝ) / (q.totient : ℝ)) *
          (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime q), GoldbachMajorArc.primeWeight n) := by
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
    rw [hc1, hc2, hc3]
    ring
  -- 1. Bound |E_diag|
  have hE_diag : |E_diag| ≤ (C_d + 1) * (Q : ℝ) * (N : ℝ) := by
    let S_all := ∑ n ∈ Finset.Icc 1 N, (GoldbachMajorArc.primeWeight n) ^ 2
    have hsplit_q (q : ℕ) (hq : q ∈ Finset.Ioc Q₁ Q) :
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime q), (GoldbachMajorArc.primeWeight n) ^ 2 =
        S_all - ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Coprime q), (GoldbachMajorArc.primeWeight n) ^ 2 := by
      have h := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun n => n.Coprime q)
        (fun n => (GoldbachMajorArc.primeWeight n) ^ 2)
      linarith
    have hE_rew : E_diag = ((Q - Q₁ : ℕ) : ℝ) * (S_all - (N : ℝ) * Real.log (N : ℝ)) -
        ∑ q ∈ Finset.Ioc Q₁ Q,
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Coprime q), (GoldbachMajorArc.primeWeight n) ^ 2 := by
      dsimp [E_diag]
      rw [Finset.sum_congr rfl hsplit_q, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
      ring
    rw [hE_rew]
    refine (abs_sub _ _).trans ?_
    have h1 : |((Q - Q₁ : ℕ) : ℝ) * (S_all - (N : ℝ) * Real.log (N : ℝ))| ≤ C_d * (Q : ℝ) * (N : ℝ) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hd1 := hDiag N hNd
      have hQle : ((Q - Q₁ : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.sub_le Q Q₁
      calc ((Q - Q₁ : ℕ) : ℝ) * |S_all - (N : ℝ) * Real.log (N : ℝ)|
          ≤ (Q : ℝ) * (C_d * (N : ℝ)) := mul_le_mul hQle hd1 (abs_nonneg _) hQ0.le
        _ = C_d * (Q : ℝ) * (N : ℝ) := by ring
    have h2 : |∑ q ∈ Finset.Ioc Q₁ Q,
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Coprime q), (GoldbachMajorArc.primeWeight n) ^ 2| ≤
        (Q : ℝ) * (N : ℝ) := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have hlogsq : (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) := by
        have h1' := (div_le_iff₀ hN0).mp hpow_small
        have h2' : (Real.log (N : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ (4 * A₁ + 20) :=
          pow_le_pow_right₀ hlog_ge1 (by omega)
        have h3' : 1 / (4 : ℝ) ^ (B₁ + 4) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
        nlinarith only [h1', h2', h3', hN0]
      calc ∑ q ∈ Finset.Ioc Q₁ Q,
            ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Coprime q), (GoldbachMajorArc.primeWeight n) ^ 2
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
        _ ≤ (Q : ℝ) * (N : ℝ) :=
            mul_le_mul (by exact_mod_cast Nat.sub_le Q Q₁) hlogsq (sq_nonneg _) hQ0.le
    linarith only [h1, h2]
  -- 2. Bound |E_cross|
  have hE_cross : |E_cross| ≤ (16 * M_p + 40) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ := by
    have hPNT_1 := hPNT N 1 0 hxN (by omega)
      (by simp only [Nat.cast_one, Real.rpow_one]; linarith) (by omega) (by simp)
    have hcm_eq : GoldbachMajorArc.classMass (N + 1) 1 0 =
        ∑ n ∈ Finset.Icc 1 N, GoldbachMajorArc.primeWeight n := by
      unfold GoldbachMajorArc.classMass
      simp only [Nat.mod_one, Finset.filter_true]
      have hsub : Finset.Icc 1 N ⊆ Finset.range (N + 1) := by
        intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
      symm
      refine Finset.sum_subset hsub fun k hk hnot => ?_
      simp only [Finset.mem_range, Finset.mem_Icc] at hk hnot
      have hk0 : k = 0 := by omega
      subst hk0; simp [GoldbachMajorArc.primeWeight]
    rw [hcm_eq, Nat.totient_one, Nat.cast_one, div_one, Real.log_one, mul_zero, add_zero,
      Real.rpow_neg hlog0.le, Real.rpow_natCast, ← div_eq_mul_inv] at hPNT_1
    have hθ_err : |(N : ℝ) - ∑ n ∈ Finset.Icc 1 N, GoldbachMajorArc.primeWeight n| ≤
        (M_p + 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 2) := by
      rw [abs_sub_comm]
      refine hPNT_1.trans ?_
      have hsq_bd : 2 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤
          2 * (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 2) := by
        have h1 := (div_le_iff₀ hN0).mp hsq_small
        rw [le_div_iff₀ (by positivity)]
        have h2 : Real.sqrt (N : ℝ) * Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (A₁ + 2) ≤
            Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ (A₁ + 2) * Real.log (N : ℝ) := by ring_nf; exact le_rfl
        -- Wait: we need √N * (log N)^(A₁+3) ≤ N; use hpow_small instead!
        have hsq_sq : (Real.sqrt (N : ℝ) * Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (A₁ + 2)) ^ 2 ≤
            (N : ℝ) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hN0.le, ← pow_mul, mul_assoc, ← pow_add]
          have h1' := (div_le_iff₀ hN0).mp hpow_small
          have h2' : (Real.log (N : ℝ)) ^ (2 + (A₁ + 2) * 2) ≤ (Real.log (N : ℝ)) ^ (4 * A₁ + 20) :=
            pow_le_pow_right₀ hlog_ge1 (by omega)
          have h3' : 1 / (4 : ℝ) ^ (B₁ + 4) ≤ 1 := by
            rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
          have h4' : (Real.log (N : ℝ)) ^ (2 + (A₁ + 2) * 2) ≤ (N : ℝ) := by nlinarith only [h1', h2', h3', hN0]
          nlinarith only [h4', hN0]
        have hle := Real.sqrt_le_sqrt hsq_sq
        rw [Real.sqrt_sq (by positivity), Real.sqrt_sq hN0.le] at hle
        linarith only [hle]
      have hsum_eq : M_p * (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 2) +
          2 * (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 2) =
          (M_p + 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 2) := by ring
      linarith only [hsq_bd, hsum_eq]
    have hlog_le_main : Real.log (N : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 2) := by
      rw [le_div_iff₀ (by positivity)]
      have h1' := (div_le_iff₀ hN0).mp hpow_small
      have h2' : Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ (A₁ + 2) ≤
          (Real.log (N : ℝ)) ^ (4 * A₁ + 20) := by
        rw [← pow_succ']
        exact pow_le_pow_right₀ hlog_ge1 (by omega)
      have h3' : 1 / (4 : ℝ) ^ (B₁ + 4) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
      nlinarith only [h1', h2', h3', hN0]
    dsimp [E_cross]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm (q : ℕ) (hq : q ∈ Finset.Ioc Q₁ Q) :
        |(2 * (N : ℝ) / (q.totient : ℝ)) *
          ((N : ℝ) - ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime q), GoldbachMajorArc.primeWeight n)| ≤
        (2 * (M_p + 3) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ (A₁ + 2)) * ((1 : ℝ) / (q.totient : ℝ)) := by
      have hq1 : 1 ≤ q := by have := (Finset.mem_Ioc.mp hq).1; omega
      have hqN : q ≤ N := (Finset.mem_Ioc.mp hq).2.trans hQN
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun n => n.Coprime q)
        GoldbachMajorArc.primeWeight
      have hrew : (N : ℝ) - ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime q), GoldbachMajorArc.primeWeight n =
          ((N : ℝ) - ∑ n ∈ Finset.Icc 1 N, GoldbachMajorArc.primeWeight n) +
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Coprime q), GoldbachMajorArc.primeWeight n := by linarith
      have hnc_nn : 0 ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Coprime q), GoldbachMajorArc.primeWeight n :=
        Finset.sum_nonneg fun n _ => by
          unfold GoldbachMajorArc.primeWeight; split_ifs with hp
          · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
          · exact le_rfl
      have hnc_le : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Coprime q), GoldbachMajorArc.primeWeight n ≤
          Real.log (N : ℝ) :=
        (sum_noncoprime_primeWeight_le N q hq1).trans
          (Real.log_le_log (by exact_mod_cast hq1) (by exact_mod_cast hqN))
      have habs : |(N : ℝ) - ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime q), GoldbachMajorArc.primeWeight n| ≤
          (M_p + 3) * (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 2) := by
        rw [hrew]
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg hnc_nn]
        have hsum_eq : (M_p + 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 2) +
            (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 2) =
            (M_p + 3) * (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 2) := by ring
        linarith only [hθ_err, hnc_le, hlog_le_main, hsum_eq]
      calc (2 * (N : ℝ) / (q.totient : ℝ)) *
            |(N : ℝ) - ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime q), GoldbachMajorArc.primeWeight n|
          ≤ (2 * (N : ℝ) / (q.totient : ℝ)) * ((M_p + 3) * (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 2)) :=
            mul_le_mul_of_nonneg_left habs (by positivity)
        _ = (2 * (M_p + 3) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ (A₁ + 2)) * ((1 : ℝ) / (q.totient : ℝ)) := by ring
    calc ∑ q ∈ Finset.Ioc Q₁ Q, _
        ≤ (2 * (M_p + 3) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ (A₁ + 2)) *
            ∑ q ∈ Finset.Ioc Q₁ Q, (1 : ℝ) / (q.totient : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ (2 * (M_p + 3) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ (A₁ + 2)) *
            (4 * (1 + Real.log (N : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hsub : Finset.Ioc Q₁ Q ⊆ Finset.Icc 1 N := by
            intro q hq; simp only [Finset.mem_Ioc, Finset.mem_Icc] at hq ⊢; omega
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
            (sum_inv_totient_le_four_log N (by omega))
      _ ≤ (16 * M_p + 40) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ := by
          have h1log : 1 + Real.log (N : ℝ) ≤ 2 * Real.log (N : ℝ) := by linarith
          have hpow2 : (Real.log (N : ℝ)) ^ (A₁ + 2) = (Real.log (N : ℝ)) ^ A₁ * (Real.log (N : ℝ)) ^ 2 := by
            rw [pow_add]
          rw [hpow2]
          have hL_ge : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith only [hlog4]
          calc (2 * (M_p + 3) * (N : ℝ) ^ 2 / ((Real.log (N : ℝ)) ^ A₁ * (Real.log (N : ℝ)) ^ 2)) *
                (4 * (1 + Real.log (N : ℝ)))
              ≤ (2 * (M_p + 3) * (N : ℝ) ^ 2 / ((Real.log (N : ℝ)) ^ A₁ * (Real.log (N : ℝ)) ^ 2)) *
                (8 * Real.log (N : ℝ)) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = (16 * M_p + 48) * (N : ℝ) ^ 2 / ((Real.log (N : ℝ)) ^ A₁ * Real.log (N : ℝ)) := by
                field_simp; ring
            _ ≤ (16 * M_p + 40) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ := by
                -- Note 16*M_p + 48 divided by log N ≥ 4 is ≤ 4*M_p + 12 ≤ 16*M_p + 40!
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                have hposA : 0 < (Real.log (N : ℝ)) ^ A₁ := pow_pos hlog0 A₁
                have hcoef : (16 * M_p + 48) ≤ (16 * M_p + 40) * Real.log (N : ℝ) := by
                  nlinarith only [hM_p, hlog4]
                calc (16 * M_p + 48) * (N : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ A₁
                    ≤ ((16 * M_p + 40) * Real.log (N : ℝ)) * (N : ℝ) ^ 2 * (Real.log (N : ℝ)) ^ A₁ :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)) hposA.le
                  _ = (16 * M_p + 40) * (N : ℝ) ^ 2 * ((Real.log (N : ℝ)) ^ A₁ * Real.log (N : ℝ)) := by ring
  -- 3. Bound |E_lav| by Cauchy-Schwarz + lavrik_twinPrime_L2 + sum_card_divisors_sq_le_log
  have hE_lav : |E_lav| ≤ (2 * Real.sqrt (32 * C_lav)) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ := by
    let err : ℕ → ℝ := fun h => twinCorr N h - ((N + 1 - h : ℕ) : ℝ) * truncSing D h
    let W : ℕ → ℝ := fun h => (((Finset.Ioc Q₁ Q).filter (fun q => q ∣ h)).card : ℝ)
    have hreindex : ∑ q ∈ Finset.Ioc Q₁ Q, ∑ k ∈ Finset.Icc 1 (N / q), err (q * k) =
        ∑ h ∈ Finset.Icc 1 N, W h * err h := by
      have hfib : ∑ q ∈ Finset.Ioc Q₁ Q, ∑ k ∈ Finset.Icc 1 (N / q), err (q * k) =
          ∑ h ∈ Finset.Icc 1 N, ∑ _q ∈ (Finset.Ioc Q₁ Q).filter (fun q => q ∣ h), err h := by
        calc ∑ q ∈ Finset.Ioc Q₁ Q, ∑ k ∈ Finset.Icc 1 (N / q), err (q * k)
            = ∑ p ∈ (Finset.Ioc Q₁ Q).sigma (fun q => Finset.Icc 1 (N / q)), err (p.1 * p.2) :=
              (Finset.sum_sigma (Finset.Ioc Q₁ Q) (fun q => Finset.Icc 1 (N / q)) (fun p => err (p.1 * p.2))).symm
          _ = ∑ p ∈ (Finset.Icc 1 N).sigma (fun h => (Finset.Ioc Q₁ Q).filter (fun q => q ∣ h)), err p.1 := by
              refine Finset.sum_nbij' (fun p => ⟨p.1 * p.2, p.1⟩) (fun p => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_ ?_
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
                exact ⟨⟨hQ₁q, hqQ⟩, Nat.div_pos (Nat.le_of_dvd hh1 hdvd) (by omega), Nat.div_le_div_right hhN⟩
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
    have hE_eq : E_lav = 2 * ∑ h ∈ Finset.Icc 1 N, W h * err h := by
      dsimp [E_lav]; rw [← hreindex]
    rw [hE_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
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
    have hLavN : ∑ h ∈ Finset.Icc 1 N, (err h) ^ 2 ≤
        C_lav * (N : ℝ) ^ 3 / (Real.log (N : ℝ)) ^ (2 * A₁ + 10) := hLav N hNlav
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
            have h1 : 8 * C_lav * (N : ℝ) ^ 4 ≤ 32 * C_lav * (N : ℝ) ^ 4 := by nlinarith only [hC_lav, pow_pos hN0 4]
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
  -- 4. Bound |E_main| via offDiag_mainTerm_approx
  have hE_main : |E_main| ≤
      2000 * (Q : ℝ) * (N : ℝ) * (1 + Real.log ((N : ℝ) / (Q : ℝ))) +
      36000 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ := by
    have hm := offDiag_mainTerm_approx N Q₁ Q D hQ₁ hQ₁Q hQN hD_ge_K₀
    change |E_main| ≤ _ at hm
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
          ≤ ((N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 2)) * (N : ℝ) * (2 * Real.log (N : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_right hQ₁_hi hN0.le
            exact mul_le_mul h1 hlog_le (by linarith only [hlogQ₁_nn]) (by positivity)
        _ = 2 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ (A₁ + 1) := by
            rw [show A₁ + 2 = (A₁ + 1) + 1 by omega, pow_succ]; field_simp
        _ ≤ 2 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_right₀ hlog_ge1 (by omega))
    have ht3 : (N : ℝ) * ((N / Q₁ : ℕ) : ℝ) * ((D : ℝ) + 1) ≤
        (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ := by
      have hD_le : (D : ℝ) ≤ (4 : ℝ) ^ B₁ * (Real.log (N : ℝ)) ^ B₁ := by
        have h := GoldbachMajorArc.Polylog.cutoff_le_log B₁ (by omega : 2 ≤ N)
        simpa [D, mul_pow] using h
      have hD1_le : (D : ℝ) + 1 ≤ 2 * (4 : ℝ) ^ B₁ * (Real.log (N : ℝ)) ^ B₁ := by
        have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ B₁ * (Real.log (N : ℝ)) ^ B₁ :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hlog_ge1)
        linarith
      have hprod : ((N / Q₁ : ℕ) : ℝ) * ((D : ℝ) + 1) ≤
          4 * (4 : ℝ) ^ B₁ * (Real.log (N : ℝ)) ^ (B₁ + A₁ + 2) := by
        calc ((N / Q₁ : ℕ) : ℝ) * ((D : ℝ) + 1)
            ≤ (2 * (Real.log (N : ℝ)) ^ (A₁ + 2)) * (2 * (4 : ℝ) ^ B₁ * (Real.log (N : ℝ)) ^ B₁) :=
              mul_le_mul hK₀_le hD1_le (by positivity) (by positivity)
          _ = 4 * (4 : ℝ) ^ B₁ * (Real.log (N : ℝ)) ^ (B₁ + A₁ + 2) := by
              rw [show B₁ + A₁ + 2 = (A₁ + 2) + B₁ by omega, pow_add]; ring
      rw [le_div_iff₀ (by positivity)]
      calc (N : ℝ) * ((N / Q₁ : ℕ) : ℝ) * ((D : ℝ) + 1) * (Real.log (N : ℝ)) ^ A₁
          = (N : ℝ) * (((N / Q₁ : ℕ) : ℝ) * ((D : ℝ) + 1)) * (Real.log (N : ℝ)) ^ A₁ := by ring
        _ ≤ (N : ℝ) * (4 * (4 : ℝ) ^ B₁ * (Real.log (N : ℝ)) ^ (B₁ + A₁ + 2)) * (Real.log (N : ℝ)) ^ A₁ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hN0.le) (by positivity)
        _ = (N : ℝ) * (4 * (4 : ℝ) ^ B₁ * (Real.log (N : ℝ)) ^ (B₁ + 2 * A₁ + 2)) := by
            rw [show B₁ + 2 * A₁ + 2 = (B₁ + A₁ + 2) + A₁ by omega, pow_add]; ring
        _ ≤ (N : ℝ) * (N : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ hN0.le
            have h1 := (div_le_iff₀ hN0).mp hpow_small
            have h2 : (Real.log (N : ℝ)) ^ (B₁ + 2 * A₁ + 2) ≤ (Real.log (N : ℝ)) ^ (4 * A₁ + 20) :=
              pow_le_pow_right₀ hlog_ge1 (by dsimp [B₁]; omega)
            have h3 : 4 * (4 : ℝ) ^ B₁ ≤ (4 : ℝ) ^ (B₁ + 4) := by
              have hpow : (4 : ℝ) ^ (B₁ + 4) = (4 : ℝ) ^ B₁ * (4 : ℝ) ^ 4 := pow_add 4 B₁ 4
              nlinarith only [hpow, pow_pos (by norm_num : (0 : ℝ) < 4) B₁]
            have h4 : 4 * (4 : ℝ) ^ B₁ * (Real.log (N : ℝ)) ^ (B₁ + 2 * A₁ + 2) ≤
                (4 : ℝ) ^ (B₁ + 4) * (Real.log (N : ℝ)) ^ (4 * A₁ + 20) :=
              mul_le_mul h3 h2 (by positivity) (by positivity)
            have h5 : (4 : ℝ) ^ (B₁ + 4) * (Real.log (N : ℝ)) ^ (4 * A₁ + 20) ≤ (N : ℝ) := by
              have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (4 : ℝ) ^ (B₁ + 4) by positivity)
              have hr : (4 : ℝ) ^ (B₁ + 4) * (1 / (4 : ℝ) ^ (B₁ + 4) * (N : ℝ)) = (N : ℝ) := by field_simp
              linarith only [hmul, hr]
            linarith only [h4, h5]
        _ = (N : ℝ) ^ 2 := by ring
    have ht4 : (N : ℝ) ^ 2 * (1 + Real.log (Q₁ : ℝ)) / (Q₁ : ℝ) ≤
        4 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ := by
      have hlogQ₁ : 1 + Real.log (Q₁ : ℝ) ≤ 2 * Real.log (N : ℝ) := by
        have h1 : Real.log (Q₁ : ℝ) ≤ Real.log (N : ℝ) :=
          Real.log_le_log hQ₁0 (by exact_mod_cast (hQ₁Q.le.trans hQN))
        linarith
      calc (N : ℝ) ^ 2 * (1 + Real.log (Q₁ : ℝ)) / (Q₁ : ℝ)
          ≤ (N : ℝ) ^ 2 * (2 * Real.log (N : ℝ)) / ((N : ℝ) / (2 * (Real.log (N : ℝ)) ^ (A₁ + 2))) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hlogQ₁ (sq_nonneg _)) (by positivity) hQ₁_lo
        _ = 4 * (N : ℝ) * (Real.log (N : ℝ)) ^ (A₁ + 3) := by
            rw [show A₁ + 3 = (A₁ + 2) + 1 by omega, pow_succ]; field_simp; ring
        _ ≤ 4 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ := by
            rw [le_div_iff₀ (by positivity)]
            have h1 := (div_le_iff₀ hN0).mp hpow_small
            have h2 : (Real.log (N : ℝ)) ^ (2 * A₁ + 3) ≤ (Real.log (N : ℝ)) ^ (4 * A₁ + 20) :=
              pow_le_pow_right₀ hlog_ge1 (by omega)
            have h3 : 1 / (4 : ℝ) ^ (B₁ + 4) ≤ 1 := by
              rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
            have h4 : (Real.log (N : ℝ)) ^ (2 * A₁ + 3) ≤ (N : ℝ) := by nlinarith only [h1, h2, h3, hN0]
            calc 4 * (N : ℝ) * (Real.log (N : ℝ)) ^ (A₁ + 3) * (Real.log (N : ℝ)) ^ A₁
                = 4 * (N : ℝ) * (Real.log (N : ℝ)) ^ (2 * A₁ + 3) := by
                  rw [show 2 * A₁ + 3 = (A₁ + 3) + A₁ by omega, pow_add]; ring
              _ ≤ 4 * (N : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left h4 (by positivity)
              _ = 4 * (N : ℝ) ^ 2 := by ring
    have hsum_t : (Q₁ : ℝ) * (N : ℝ) * (1 + Real.log ((N : ℝ) / (Q₁ : ℝ))) +
        (N : ℝ) * ((N / Q₁ : ℕ) : ℝ) * ((D : ℝ) + 1) +
        (N : ℝ) ^ 2 * (1 + Real.log (Q₁ : ℝ)) / (Q₁ : ℝ) ≤
        18 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ := by
      have h7 : 2 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ + (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ +
          4 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ ≤ 18 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ := by
        have : (7 : ℝ) * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁) ≤
            18 * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁) := by
          have : (0 : ℝ) ≤ (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ := by positivity
          linarith
        linarith [show 2 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ + (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ +
            4 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ = 7 * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁) by ring,
          show 18 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ = 18 * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁) by ring]
      linarith only [ht2, ht3, ht4, h7]
    have hmul := mul_le_mul_of_nonneg_left hsum_t (by norm_num : (0 : ℝ) ≤ 2000)
    have h36 : 2000 * (18 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁) =
        36000 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ := by ring
    linarith only [hmul, h36]
  -- Combine all 4 errors
  rw [hdecomp]
  have ht1 := abs_add_le (E_diag + E_cross + E_lav) E_main
  have ht2 := abs_add_le (E_diag + E_cross) E_lav
  have ht3 := abs_add_le E_diag E_cross
  have hQN_le : (Q : ℝ) * (N : ℝ) ≤ (Q : ℝ) * (N : ℝ) * (1 + Real.log ((N : ℝ) / (Q : ℝ))) := by
    have hQN_nn : 0 ≤ (Q : ℝ) * (N : ℝ) := by positivity
    nlinarith only [hQN_nn, hlogQ_nn]
  have hterm1 : (C_d + 1) * (Q : ℝ) * (N : ℝ) +
      2000 * (Q : ℝ) * (N : ℝ) * (1 + Real.log ((N : ℝ) / (Q : ℝ))) ≤
      C_t * ((Q : ℝ) * (N : ℝ) * (1 + Real.log ((N : ℝ) / (Q : ℝ)))) := by
    have hC1 : (C_d + 1) + 2000 ≤ C_t := by dsimp [C_t]; linarith [hM_p, Real.sqrt_nonneg (32 * C_lav)]
    have hQNN : 0 ≤ (Q : ℝ) * (N : ℝ) * (1 + Real.log ((N : ℝ) / (Q : ℝ))) := by positivity
    nlinarith only [hQN_le, hC1, hC_d, hQNN]
  have hterm2 : (16 * M_p + 40) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ +
      (2 * Real.sqrt (32 * C_lav)) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ +
      36000 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ ≤
      C_t * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁) := by
    have hC2 : (16 * M_p + 40) + (2 * Real.sqrt (32 * C_lav)) + 36000 ≤ C_t := by
      dsimp [C_t]; linarith [hC_d]
    have hR : 0 ≤ (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ := by positivity
    have hsum : (16 * M_p + 40) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ +
        (2 * Real.sqrt (32 * C_lav)) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ +
        36000 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ =
        ((16 * M_p + 40) + (2 * Real.sqrt (32 * C_lav)) + 36000) *
          ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁) := by ring
    rw [hsum]
    exact mul_le_mul_of_nonneg_right hC2 hR
  nlinarith only [ht1, ht2, ht3, hE_diag, hE_cross, hE_lav, hE_main, hterm1, hterm2]

private lemma varPsi_large_x (A : ℝ) (_hA : 0 < A) :
    ∃ C_l : ℝ, 0 < C_l ∧ ∃ X₀ : ℝ, 3 ≤ X₀ ∧
      ∀ (x : ℝ) (Q : ℕ), X₀ ≤ x → 1 ≤ Q → (Q : ℝ) ≤ x →
        |(∑ q ∈ Finset.Icc 1 Q, varPsi x q) - (Q : ℝ) * x * Real.log x| ≤
          C_l * ((Q : ℝ) * x * Real.log (2 * x / (Q : ℝ)) + x ^ 2 / (Real.log x) ^ A) := by
  let A₁ : ℕ := max 2 (⌈A⌉₊ + 1)
  have hA₁ : 2 ≤ A₁ := le_max_left _ _
  have hA_le : A ≤ (A₁ : ℝ) :=
    (Nat.le_ceil A).trans (by exact_mod_cast (Nat.le_succ _).trans (le_max_right 2 _))
  obtain ⟨C_bdh, hC_bdh, hBDH⟩ :=
    Conjectures.Goldbach.BarbanDavenportHalberstam1966PrimesApVariance ((A₁ + 2 : ℕ) : ℝ) (by positivity)
  obtain ⟨C_t, hC_t, N_t, hN_t100, hTheta⟩ := sum_Ioc_varTheta_asymp A₁ hA₁
  have hlog_inf : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hQ1_inf : Tendsto (fun x : ℝ => x / (Real.log x) ^ (A₁ + 2)) atTop atTop := by
    have h1 := (isLittleO_log_rpow_rpow_atTop ((A₁ + 2 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    have hpos : ∀ᶠ x : ℝ in atTop, 0 < (Real.log x) ^ (A₁ + 2) / x := by
      filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
      have hL : 0 < Real.log x := Real.log_pos (by linarith)
      positivity
    have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [Real.rpow_natCast, Real.rpow_one] using h1) hpos)
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with x _
    simp [inv_div]
  have hroot_o : Tendsto (fun x : ℝ => (Real.log x) ^ (2 * A₁ + 4) / Real.sqrt x) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop ((2 * A₁ + 4 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    simpa only [Real.rpow_natCast, ← Real.sqrt_eq_rpow] using h1
  have hEv : ∀ᶠ x : ℝ in atTop,
      max (N_t + 2 : ℝ) 100 ≤ x ∧
      4 ≤ Real.log x ∧
      4 ≤ x / (Real.log x) ^ (A₁ + 2) ∧
      (Real.log x) ^ (2 * A₁ + 4) / Real.sqrt x ≤ 1 := by
    filter_upwards [eventually_ge_atTop (max (N_t + 2 : ℝ) 100),
      hlog_inf.eventually_ge_atTop 4,
      hQ1_inf.eventually_ge_atTop 4,
      hroot_o.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with x h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hEv
  let C_l : ℝ := (C_bdh + 1) * ((2 : ℝ) ^ (A₁ + 2) + 1) + 4 * C_t * (2 : ℝ) ^ A₁ + 200 +
      4 * Real.sqrt (40 * C_bdh)
  refine ⟨C_l, by dsimp [C_l]; positivity, max X₀ 100, by linarith [le_max_right X₀ 100], ?_⟩
  intro x Q hx hQ1 hQx
  obtain ⟨hxN, hlog4, hQ1_ge4, hroot1⟩ := hX₀ x ((le_max_left _ _).trans hx)
  have hx3 : 3 ≤ x := by linarith [le_max_right X₀ 100]
  have hx0 : 0 < x := by linarith
  have hlog0 : 0 < Real.log x := by linarith
  have hlog_ge1 : 1 ≤ Real.log x := by linarith
  let N := ⌊x⌋₊
  have hN_le : (N : ℝ) ≤ x := Nat.floor_le hx0.le
  have hN_gt : x - 1 < (N : ℝ) := by linarith [Nat.lt_floor_add_one x]
  have hN_ge : N_t ≤ N := by
    have : (N_t : ℝ) < (N : ℝ) := by linarith [le_max_left (N_t + 2 : ℝ) 100]
    exact_mod_cast this.le
  have hN100 : 100 ≤ N := hN_t100.trans hN_ge
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hQN : Q ≤ N := Nat.le_floor hQx
  have hlogN_le : Real.log (N : ℝ) ≤ Real.log x := Real.log_le_log hN0 hN_le
  have hlog_ratio : Real.log x ≤ 2 * Real.log (N : ℝ) := by
    have h1 : x ≤ (N : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
      nlinarith only [hN_gt, this]
    have h2 := Real.log_le_log hx0 h1
    rw [Real.log_pow] at h2; push_cast at h2; exact h2
  have hlogN0 : 0 < Real.log (N : ℝ) := by linarith
  have hlogA_le : (Real.log x) ^ A ≤ (Real.log x) ^ A₁ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hlog_ge1 hA_le
  have hxA_mono : x ^ 2 / (Real.log x) ^ A₁ ≤ x ^ 2 / (Real.log x) ^ A :=
    div_le_div_of_nonneg_left (sq_nonneg x) (Real.rpow_pos_of_pos hlog0 A) hlogA_le
  have hlog2xQ : Real.log 2 ≤ Real.log (2 * x / (Q : ℝ)) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ (by exact_mod_cast hQ1)).mpr (by linarith))
  have hlog2_pos : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hQx_log_nn : 0 ≤ (Q : ℝ) * x * Real.log (2 * x / (Q : ℝ)) := by
    have : 0 ≤ Real.log (2 * x / (Q : ℝ)) := by linarith
    positivity
  have hbdh_apply : ∀ qmax : ℕ, 1 ≤ qmax → (qmax : ℝ) ≤ x →
      ∑ q ∈ Finset.Icc 1 qmax, varPsi x q ≤
        C_bdh * ((qmax : ℝ) * x * Real.log x + x ^ 2 / (Real.log x) ^ (A₁ + 2)) := by
    intro qmax hqm1 hqmx
    have h := hBDH x qmax hx3 hqm1 hqmx
    rw [Real.rpow_natCast] at h
    convert h using 1
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold varPsi psiAP
    refine Finset.sum_congr (by ext a; simp) fun a _ => ?_
    congr 2
    exact Finset.sum_congr (by ext n; simp) fun _ _ => rfl
  -- Define Q₁ := ⌊(N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 2)⌋₊
  let Q₁ : ℕ := ⌊(N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 2)⌋₊
  have hQ₁_hi : (Q₁ : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 2) := Nat.floor_le (by positivity)
  have hU_ge2 : 2 ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 2) := by
    have hNx : x / 2 ≤ (N : ℝ) := by
      have : (100 : ℝ) ≤ x := by linarith [le_max_right X₀ 100]
      linarith
    have hpow_le : (Real.log (N : ℝ)) ^ (A₁ + 2) ≤ (Real.log x) ^ (A₁ + 2) :=
      pow_le_pow_left₀ hlogN0.le hlogN_le (A₁ + 2)
    calc (2 : ℝ) = 4 / 2 := by norm_num
      _ ≤ (x / (Real.log x) ^ (A₁ + 2)) / 2 := div_le_div_of_nonneg_right hQ1_ge4 (by norm_num)
      _ = (x / 2) / (Real.log x) ^ (A₁ + 2) := by ring
      _ ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 2) :=
          div_le_div₀ (by positivity) hNx (by positivity) hpow_le
  have hQ₁_lo : (N : ℝ) / (2 * (Real.log (N : ℝ)) ^ (A₁ + 2)) ≤ (Q₁ : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 2))
    change (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 2) < (Q₁ : ℝ) + 1 at hlt
    have h2 : (N : ℝ) / (2 * (Real.log (N : ℝ)) ^ (A₁ + 2)) =
        ((N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 2)) / 2 := by ring
    linarith
  have hQ₁_1 : 1 ≤ Q₁ := by
    have : (1 : ℝ) ≤ (Q₁ : ℝ) := by linarith [hU_ge2, Nat.lt_floor_add_one ((N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 2))]
    exact_mod_cast this
  have hQ₁_le_N : Q₁ ≤ N := by
    have h1 : (Q₁ : ℝ) ≤ (N : ℝ) := hQ₁_hi.trans (div_le_self hN0.le (one_le_pow₀ (by linarith)))
    exact_mod_cast h1
  have hQ₁_hi_x : (Q₁ : ℝ) ≤ (2 : ℝ) ^ (A₁ + 2) * x / (Real.log x) ^ (A₁ + 2) := by
    have hpow_rat : (Real.log x) ^ (A₁ + 2) ≤ (2 : ℝ) ^ (A₁ + 2) * (Real.log (N : ℝ)) ^ (A₁ + 2) := by
      have := pow_le_pow_left₀ hlog0.le hlog_ratio (A₁ + 2)
      simpa [mul_pow] using this
    calc (Q₁ : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ (A₁ + 2) := hQ₁_hi
      _ ≤ x / (Real.log (N : ℝ)) ^ (A₁ + 2) := div_le_div_of_nonneg_right hN_le (by positivity)
      _ = (2 : ℝ) ^ (A₁ + 2) * x / ((2 : ℝ) ^ (A₁ + 2) * (Real.log (N : ℝ)) ^ (A₁ + 2)) := by
          have h2ne : (2 : ℝ) ^ (A₁ + 2) ≠ 0 := by positivity
          field_simp
      _ ≤ (2 : ℝ) ^ (A₁ + 2) * x / (Real.log x) ^ (A₁ + 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_rat
  -- Bound on any initial range qmax ≤ Q₁ via BDH 1966
  have hsmall_prefix (qmax : ℕ) (hqm1 : 1 ≤ qmax) (hqm : qmax ≤ Q₁) :
      |(∑ q ∈ Finset.Icc 1 qmax, varPsi x q) - (qmax : ℝ) * x * Real.log x| ≤
        (C_bdh + 1) * ((2 : ℝ) ^ (A₁ + 2) + 1) * (x ^ 2 / (Real.log x) ^ A₁) := by
    have hqmx : (qmax : ℝ) ≤ x := (by exact_mod_cast hqm.trans hQ₁_le_N : (qmax : ℝ) ≤ (N : ℝ)).trans hN_le
    have hbdh := hbdh_apply qmax hqm1 hqmx
    have hqm_le : (qmax : ℝ) * x * Real.log x ≤ (2 : ℝ) ^ (A₁ + 2) * (x ^ 2 / (Real.log x) ^ A₁) := by
      have hqm' : (qmax : ℝ) ≤ (2 : ℝ) ^ (A₁ + 2) * x / (Real.log x) ^ (A₁ + 2) :=
        (by exact_mod_cast hqm : (qmax : ℝ) ≤ (Q₁ : ℝ)).trans hQ₁_hi_x
      calc (qmax : ℝ) * x * Real.log x
          ≤ ((2 : ℝ) ^ (A₁ + 2) * x / (Real.log x) ^ (A₁ + 2)) * x * Real.log x :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqm' hx0.le) hlog0.le
        _ = (2 : ℝ) ^ (A₁ + 2) * (x ^ 2 / (Real.log x) ^ (A₁ + 1)) := by
            rw [show A₁ + 2 = (A₁ + 1) + 1 by omega, pow_succ]; field_simp; ring
        _ ≤ (2 : ℝ) ^ (A₁ + 2) * (x ^ 2 / (Real.log x) ^ A₁) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (sq_nonneg x) (by positivity)
                (pow_le_pow_right₀ hlog_ge1 (by omega))) (by positivity)
    have htail_le : x ^ 2 / (Real.log x) ^ (A₁ + 2) ≤ x ^ 2 / (Real.log x) ^ A₁ :=
      div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) (pow_le_pow_right₀ hlog_ge1 (by omega))
    have hsum_nn : 0 ≤ ∑ q ∈ Finset.Icc 1 qmax, varPsi x q :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hlin_nn : 0 ≤ (qmax : ℝ) * x * Real.log x := by positivity
    rw [abs_le]
    have hupper : ∑ q ∈ Finset.Icc 1 qmax, varPsi x q ≤
        C_bdh * ((2 : ℝ) ^ (A₁ + 2) + 1) * (x ^ 2 / (Real.log x) ^ A₁) := by
      refine hbdh.trans ?_
      have h1 : (qmax : ℝ) * x * Real.log x + x ^ 2 / (Real.log x) ^ (A₁ + 2) ≤
          ((2 : ℝ) ^ (A₁ + 2) + 1) * (x ^ 2 / (Real.log x) ^ A₁) := by linarith
      nlinarith only [h1, hC_bdh]
    have hR_nn : 0 ≤ x ^ 2 / (Real.log x) ^ A₁ := by positivity
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (A₁ + 2) := by positivity
    constructor
    · have h1 : (2 : ℝ) ^ (A₁ + 2) * (x ^ 2 / (Real.log x) ^ A₁) ≤
          (C_bdh + 1) * ((2 : ℝ) ^ (A₁ + 2) + 1) * (x ^ 2 / (Real.log x) ^ A₁) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hC_bdh, hpow_pos]) hR_nn
      linarith only [hsum_nn, hqm_le, h1]
    · have h2 : C_bdh * ((2 : ℝ) ^ (A₁ + 2) + 1) * (x ^ 2 / (Real.log x) ^ A₁) ≤
          (C_bdh + 1) * ((2 : ℝ) ^ (A₁ + 2) + 1) * (x ^ 2 / (Real.log x) ^ A₁) :=
        mul_le_mul_of_nonneg_right (by linarith only [hpow_pos]) hR_nn
      linarith only [hupper, hlin_nn, h2]
  -- Split on Q ≤ Q₁ vs Q₁ < Q
  by_cases hQQ₁ : Q ≤ Q₁
  · refine (hsmall_prefix Q hQ1 hQQ₁).trans ?_
    have hC : (C_bdh + 1) * ((2 : ℝ) ^ (A₁ + 2) + 1) ≤ C_l := by
      dsimp [C_l]
      have : 0 ≤ 4 * C_t * (2 : ℝ) ^ A₁ + 200 + 4 * Real.sqrt (40 * C_bdh) := by positivity
      linarith
    have h1 := mul_le_mul hC hxA_mono (by positivity) (by dsimp [C_l]; positivity)
    nlinarith only [h1, hQx_log_nn, show 0 ≤ C_l by dsimp [C_l]; positivity]
  · push Not at hQQ₁
    -- Split Icc 1 Q = Icc 1 Q₁ ∪ Ioc Q₁ Q
    have hdisj : Disjoint (Finset.Icc 1 Q₁) (Finset.Ioc Q₁ Q) := by
      rw [Finset.disjoint_left]; intro q h1 h2
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    have hunion : Finset.Icc 1 Q₁ ∪ Finset.Ioc Q₁ Q = Finset.Icc 1 Q := by
      ext q; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hsplit_sum : ∑ q ∈ Finset.Icc 1 Q, varPsi x q =
        (∑ q ∈ Finset.Icc 1 Q₁, varPsi x q) + (∑ q ∈ Finset.Ioc Q₁ Q, varPsi x q) := by
      rw [← hunion, Finset.sum_union hdisj]
    have hQsub : (Q : ℝ) = (Q₁ : ℝ) + ((Q - Q₁ : ℕ) : ℝ) := by
      rw [Nat.cast_sub hQQ₁.le]; ring
    -- Step A: small moduli q ≤ Q₁
    have hPartA := hsmall_prefix Q₁ hQ₁_1 le_rfl
    -- Step B: psi vs theta on Ioc Q₁ Q via Cauchy-Schwarz
    have hPartB : |(∑ q ∈ Finset.Ioc Q₁ Q, varPsi x q) - (∑ q ∈ Finset.Ioc Q₁ Q, varThetaX x q)| ≤
        (20 + 2 * Real.sqrt (40 * C_bdh)) * (x ^ 2 / (Real.log x) ^ A₁) := by
      let S := (Finset.Ioc Q₁ Q).sigma (fun q => (Finset.Icc 1 q).filter (fun a => a.Coprime q))
      let X : ((_ : ℕ) × ℕ) → ℝ := fun p => psiAP N p.1 p.2 - x / (p.1.totient : ℝ)
      let Y : ((_ : ℕ) × ℕ) → ℝ := fun p => thetaAP N p.1 p.2 - x / (p.1.totient : ℝ)
      let Δ : ((_ : ℕ) × ℕ) → ℝ := fun p => psiAP N p.1 p.2 - thetaAP N p.1 p.2
      have hX_sum : ∑ p ∈ S, (X p) ^ 2 = ∑ q ∈ Finset.Ioc Q₁ Q, varPsi x q :=
        Finset.sum_sigma _ _ (fun p => (X p) ^ 2)
      have hY_sum : ∑ p ∈ S, (Y p) ^ 2 = ∑ q ∈ Finset.Ioc Q₁ Q, varThetaX x q :=
        Finset.sum_sigma _ _ (fun p => (Y p) ^ 2)
      have hdiff_eq : (∑ p ∈ S, (X p) ^ 2) - (∑ p ∈ S, (Y p) ^ 2) =
          2 * (∑ p ∈ S, X p * Δ p) - (∑ p ∈ S, (Δ p) ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        dsimp [X, Y, Δ]; ring
      have hΔ_bd : ∑ p ∈ S, (Δ p) ^ 2 ≤ 20 * x * Real.sqrt x * (Real.log x) ^ 2 := by
        rw [Finset.sum_sigma]
        have hsub : Finset.Ioc Q₁ Q ⊆ Finset.Icc 1 Q := by
          intro q hq; simp only [Finset.mem_Ioc, Finset.mem_Icc] at hq ⊢; omega
        have h1 : (∑ q ∈ Finset.Ioc Q₁ Q, ∑ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q),
            (psiAP N q a - thetaAP N q a) ^ 2) ≤
            ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q),
              (psiAP N q a - thetaAP N q a) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        refine h1.trans ((sum_psi_sub_theta_sq_le N Q (by omega) hQN).trans ?_)
        have hsqrt : Real.sqrt (N : ℝ) ≤ Real.sqrt x := Real.sqrt_le_sqrt hN_le
        have hlogsq : (Real.log (N : ℝ)) ^ 2 ≤ (Real.log x) ^ 2 :=
          pow_le_pow_left₀ hlogN0.le hlogN_le 2
        have hmul1 : (N : ℝ) * Real.sqrt (N : ℝ) ≤ x * Real.sqrt x :=
          mul_le_mul hN_le hsqrt (Real.sqrt_nonneg _) hx0.le
        have hmul2 := mul_le_mul hmul1 hlogsq (sq_nonneg _) (by positivity)
        linarith only [hmul2]
      have hΔ_small : ∑ p ∈ S, (Δ p) ^ 2 ≤ 20 * (x ^ 2 / (Real.log x) ^ A₁) := by
        refine hΔ_bd.trans ?_
        have hrt := (div_le_iff₀ (Real.sqrt_pos.mpr hx0)).mp hroot1
        have hpow : (Real.log x) ^ (A₁ + 2) ≤ Real.sqrt x :=
          (pow_le_pow_right₀ hlog_ge1 (by omega : A₁ + 2 ≤ 2 * A₁ + 4)).trans (by linarith)
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        have hsqx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
        calc 20 * x * Real.sqrt x * (Real.log x) ^ 2 * (Real.log x) ^ A₁
            = 20 * x * Real.sqrt x * (Real.log x) ^ (A₁ + 2) := by
              rw [show A₁ + 2 = 2 + A₁ by omega, pow_add]; ring
          _ ≤ 20 * x * Real.sqrt x * Real.sqrt x :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = 20 * x * (Real.sqrt x * Real.sqrt x) := by ring
          _ = 20 * x ^ 2 := by rw [hsqx]; ring
      have hX_bd : ∑ p ∈ S, (X p) ^ 2 ≤ 2 * C_bdh * x ^ 2 * Real.log x := by
        rw [hX_sum]
        have hsub : Finset.Ioc Q₁ Q ⊆ Finset.Icc 1 Q := by
          intro q hq; simp only [Finset.mem_Ioc, Finset.mem_Icc] at hq ⊢; omega
        have h1 : ∑ q ∈ Finset.Ioc Q₁ Q, varPsi x q ≤ ∑ q ∈ Finset.Icc 1 Q, varPsi x q :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        refine h1.trans ((hbdh_apply Q hQ1 hQx).trans ?_)
        have h1' : (Q : ℝ) * x * Real.log x ≤ x ^ 2 * Real.log x := by
          have := mul_le_mul_of_nonneg_right hQx hx0.le
          have := mul_le_mul_of_nonneg_right this hlog0.le
          nlinarith only [this]
        have h2' : x ^ 2 / (Real.log x) ^ (A₁ + 2) ≤ x ^ 2 * Real.log x := by
          have hden : (1 : ℝ) ≤ (Real.log x) ^ (A₁ + 2) := one_le_pow₀ hlog_ge1
          have hd : x ^ 2 / (Real.log x) ^ (A₁ + 2) ≤ x ^ 2 := div_le_self (sq_nonneg x) hden
          nlinarith only [hd, hlog_ge1, sq_nonneg x]
        nlinarith only [h1', h2', hC_bdh]
      have hCS_bd : |∑ p ∈ S, X p * Δ p| ≤ Real.sqrt (40 * C_bdh) * (x ^ 2 / (Real.log x) ^ A₁) := by
        have hCS := Finset.sum_mul_sq_le_sq_mul_sq S X Δ
        have hsq_le : (∑ p ∈ S, X p * Δ p) ^ 2 ≤
            (Real.sqrt (40 * C_bdh) * (x ^ 2 / (Real.log x) ^ A₁)) ^ 2 := by
          refine hCS.trans ?_
          calc (∑ p ∈ S, (X p) ^ 2) * (∑ p ∈ S, (Δ p) ^ 2)
              ≤ (2 * C_bdh * x ^ 2 * Real.log x) * (20 * x * Real.sqrt x * (Real.log x) ^ 2) :=
                mul_le_mul hX_bd hΔ_bd (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
            _ = (40 * C_bdh) * (x ^ 3 * Real.sqrt x * (Real.log x) ^ 3) := by ring
            _ ≤ (40 * C_bdh) * (x ^ 4 / (Real.log x) ^ (2 * A₁)) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                rw [le_div_iff₀ (by positivity)]
                have hrt := (div_le_iff₀ (Real.sqrt_pos.mpr hx0)).mp hroot1
                have hpow : (Real.log x) ^ (2 * A₁ + 3) ≤ Real.sqrt x :=
                  (pow_le_pow_right₀ hlog_ge1 (by omega : 2 * A₁ + 3 ≤ 2 * A₁ + 4)).trans (by linarith)
                have hsqx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
                calc x ^ 3 * Real.sqrt x * (Real.log x) ^ 3 * (Real.log x) ^ (2 * A₁)
                    = x ^ 3 * Real.sqrt x * (Real.log x) ^ (2 * A₁ + 3) := by
                      rw [show 2 * A₁ + 3 = 3 + 2 * A₁ by omega, pow_add]; ring
                  _ ≤ x ^ 3 * Real.sqrt x * Real.sqrt x :=
                      mul_le_mul_of_nonneg_left hpow (by positivity)
                  _ = x ^ 3 * (Real.sqrt x * Real.sqrt x) := by ring
                  _ = x ^ 4 := by rw [hsqx]; ring
            _ = (Real.sqrt (40 * C_bdh) * (x ^ 2 / (Real.log x) ^ A₁)) ^ 2 := by
                rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), ← pow_mul, ← pow_mul, mul_comm A₁ 2]
        have hrt := Real.sqrt_le_sqrt hsq_le
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at hrt
      rw [← hX_sum, ← hY_sum, hdiff_eq]
      have htr := abs_sub (2 * ∑ p ∈ S, X p * Δ p) (∑ p ∈ S, (Δ p) ^ 2)
      have hΔ_nn : 0 ≤ ∑ p ∈ S, (Δ p) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hΔ_nn] at htr
      linarith only [htr, hCS_bd, hΔ_small]
    -- Step C: varThetaX x q vs varTheta N q on Ioc Q₁ Q
    have hPartC : |(∑ q ∈ Finset.Ioc Q₁ Q, varThetaX x q) - (∑ q ∈ Finset.Ioc Q₁ Q, varTheta N q)| ≤
        40 * (x ^ 2 / (Real.log x) ^ A₁) := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm (q : ℕ) (hq : q ∈ Finset.Ioc Q₁ Q) :
          |varThetaX x q - varTheta N q| ≤ (5 * (N : ℝ)) * ((1 : ℝ) / (q.totient : ℝ)) := by
        have hq1 : 1 ≤ q := by have := (Finset.mem_Ioc.mp hq).1; omega
        have hφ0 : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq1).ne'
        let δ := x - (N : ℝ)
        have hδ0 : 0 ≤ δ := by dsimp [δ]; linarith
        have hδ1 : δ ≤ 1 := by dsimp [δ]; linarith
        have hrew : varThetaX x q - varTheta N q =
            -(2 * δ / (q.totient : ℝ)) *
              ((∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime q), GoldbachMajorArc.primeWeight n) - (N : ℝ)) +
            δ ^ 2 / (q.totient : ℝ) := by
          unfold varThetaX varTheta
          rw [← Finset.sum_sub_distrib]
          have hpt (a : ℕ) : (thetaAP N q a - x / (q.totient : ℝ)) ^ 2 -
              (thetaAP N q a - (N : ℝ) / (q.totient : ℝ)) ^ 2 =
              -(2 * δ / (q.totient : ℝ)) * thetaAP N q a +
              (2 * δ * (N : ℝ) / (q.totient : ℝ) ^ 2 + δ ^ 2 / (q.totient : ℝ) ^ 2) := by
            dsimp [δ]; ring
          change ∑ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q),
            ((thetaAP N q a - x / (q.totient : ℝ)) ^ 2 - (thetaAP N q a - (N : ℝ) / (q.totient : ℝ)) ^ 2) = _
          rw [Finset.sum_congr rfl (fun a _ => hpt a), Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, coprime_Icc_card q hq1, nsmul_eq_mul]
          have hlin := sum_coprime_classes_eq N q hq1 GoldbachMajorArc.primeWeight
          change (∑ a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q), thetaAP N q a) = _ at hlin
          rw [hlin]
          field_simp
          ring
        rw [hrew]
        have hsum_nn : 0 ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime q), GoldbachMajorArc.primeWeight n :=
          Finset.sum_nonneg fun n _ => by
            unfold GoldbachMajorArc.primeWeight; split_ifs with hp
            · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
            · exact le_rfl
        have hsum_le : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime q), GoldbachMajorArc.primeWeight n ≤
            2 * (N : ℝ) := by
          have h1 : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime q), GoldbachMajorArc.primeWeight n ≤
              ∑ n ∈ Finset.range (N + 1), GoldbachMajorArc.primeWeight n := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => ?_
            · intro n hn
              simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hn ⊢; omega
            · unfold GoldbachMajorArc.primeWeight; split_ifs with hp
              · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
              · exact le_rfl
          have h2 : ∑ n ∈ Finset.range (N + 1), GoldbachMajorArc.primeWeight n = Chebyshev.theta (N : ℝ) := by
            rw [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_range, Finset.sum_filter]; rfl
          have h4 : Real.log (4 : ℝ) ≤ 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
          exact h1.trans (h2.symm ▸ (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N)).trans
            (mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg N)))
        have habs_diff : |(∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime q),
            GoldbachMajorArc.primeWeight n) - (N : ℝ)| ≤ 2 * (N : ℝ) := by
          rw [abs_le]; constructor <;> linarith
        have hφpos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
        have hcoef_nn : 0 ≤ 2 * δ / (q.totient : ℝ) := by positivity
        have hsq_nn : 0 ≤ δ ^ 2 / (q.totient : ℝ) := by positivity
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_neg, abs_of_nonneg hcoef_nn, abs_of_nonneg hsq_nn]
        have hN1' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
        have h1 : (2 * δ / (q.totient : ℝ)) *
              |(∑ n ∈ (Finset.Icc 1 N).filter (fun n => n.Coprime q), GoldbachMajorArc.primeWeight n) - (N : ℝ)| ≤
            (4 * (N : ℝ)) * ((1 : ℝ) / (q.totient : ℝ)) := by
          have hd : 2 * δ / (q.totient : ℝ) ≤ 2 / (q.totient : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hφpos.le
          calc (2 * δ / (q.totient : ℝ)) * _ ≤ (2 / (q.totient : ℝ)) * (2 * (N : ℝ)) :=
                mul_le_mul hd habs_diff (abs_nonneg _) (by positivity)
            _ = (4 * (N : ℝ)) * ((1 : ℝ) / (q.totient : ℝ)) := by ring
        have h2 : δ ^ 2 / (q.totient : ℝ) ≤ (N : ℝ) * ((1 : ℝ) / (q.totient : ℝ)) := by
          have : δ ^ 2 ≤ (N : ℝ) := by nlinarith only [hδ0, hδ1, hN1']
          calc δ ^ 2 / (q.totient : ℝ) ≤ (N : ℝ) / (q.totient : ℝ) :=
                div_le_div_of_nonneg_right this hφpos.le
            _ = (N : ℝ) * ((1 : ℝ) / (q.totient : ℝ)) := by ring
        linarith only [h1, h2]
      calc ∑ q ∈ Finset.Ioc Q₁ Q, |varThetaX x q - varTheta N q|
          ≤ (5 * (N : ℝ)) * ∑ q ∈ Finset.Ioc Q₁ Q, (1 : ℝ) / (q.totient : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
        _ ≤ (5 * (N : ℝ)) * (4 * (1 + Real.log (N : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hsub : Finset.Ioc Q₁ Q ⊆ Finset.Icc 1 N := by
              intro q hq; simp only [Finset.mem_Ioc, Finset.mem_Icc] at hq ⊢; omega
            exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
              (sum_inv_totient_le_four_log N (by omega))
        _ ≤ 40 * x * Real.log x := by
            have h1 : 1 + Real.log (N : ℝ) ≤ 2 * Real.log x := by linarith
            have h2 : 5 * (N : ℝ) ≤ 5 * x := by linarith
            nlinarith only [h1, h2, hN0, hlogN0]
        _ ≤ 40 * (x ^ 2 / (Real.log x) ^ A₁) := by
            rw [mul_div_assoc', le_div_iff₀ (by positivity)]
            have hrt := (div_le_iff₀ (Real.sqrt_pos.mpr hx0)).mp hroot1
            have hpow : (Real.log x) ^ (A₁ + 1) ≤ x := by
              have h1 : (Real.log x) ^ (A₁ + 1) ≤ Real.sqrt x :=
                (pow_le_pow_right₀ hlog_ge1 (by omega : A₁ + 1 ≤ 2 * A₁ + 4)).trans (by linarith)
              have h2 : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith only [hx3]⟩
              linarith
            calc 40 * x * Real.log x * (Real.log x) ^ A₁
                = 40 * x * (Real.log x) ^ (A₁ + 1) := by rw [pow_succ']; ring
              _ ≤ 40 * x * x := mul_le_mul_of_nonneg_left hpow (by positivity)
              _ = 40 * x ^ 2 := by ring
    -- Step D: varTheta N q on Ioc Q₁ Q via sum_Ioc_varTheta_asymp
    have hPartD : |(∑ q ∈ Finset.Ioc Q₁ Q, varTheta N q) - ((Q - Q₁ : ℕ) : ℝ) * (N : ℝ) * Real.log (N : ℝ)| ≤
        3 * C_t * ((Q : ℝ) * x * Real.log (2 * x / (Q : ℝ))) +
        C_t * (2 : ℝ) ^ A₁ * (x ^ 2 / (Real.log x) ^ A₁) := by
      have ht := hTheta N Q₁ Q hN_ge hQ₁_1 hQQ₁ hQN hQ₁_lo hQ₁_hi
      refine ht.trans ?_
      have h1 : (Q : ℝ) * (N : ℝ) * (1 + Real.log ((N : ℝ) / (Q : ℝ))) ≤
          3 * ((Q : ℝ) * x * Real.log (2 * x / (Q : ℝ))) := by
        have hlog_le : Real.log ((N : ℝ) / (Q : ℝ)) ≤ Real.log (2 * x / (Q : ℝ)) :=
          Real.log_le_log (div_pos hN0 (by exact_mod_cast hQ1))
            (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg Q))
        have h1_le : 1 + Real.log ((N : ℝ) / (Q : ℝ)) ≤ 3 * Real.log (2 * x / (Q : ℝ)) := by linarith
        have hQN_x : (Q : ℝ) * (N : ℝ) ≤ (Q : ℝ) * x :=
          mul_le_mul_of_nonneg_left hN_le (Nat.cast_nonneg Q)
        have hlogNN : 0 ≤ 1 + Real.log ((N : ℝ) / (Q : ℝ)) := by
          have hQN' : (Q : ℝ) ≤ (N : ℝ) := by exact_mod_cast hQN
          have := Real.log_nonneg ((one_le_div (by exact_mod_cast hQ1 : (0 : ℝ) < (Q : ℝ))).mpr hQN')
          linarith
        have hmul := mul_le_mul hQN_x h1_le hlogNN (by positivity)
        linarith only [hmul]
      have h2 : (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁ ≤ (2 : ℝ) ^ A₁ * (x ^ 2 / (Real.log x) ^ A₁) := by
        have hpow_rat : (Real.log x) ^ A₁ ≤ (2 : ℝ) ^ A₁ * (Real.log (N : ℝ)) ^ A₁ := by
          have := pow_le_pow_left₀ hlog0.le hlog_ratio A₁
          simpa [mul_pow] using this
        calc (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A₁
            ≤ x ^ 2 / (Real.log (N : ℝ)) ^ A₁ :=
              div_le_div_of_nonneg_right (pow_le_pow_left₀ hN0.le hN_le 2) (by positivity)
          _ = (2 : ℝ) ^ A₁ * x ^ 2 / ((2 : ℝ) ^ A₁ * (Real.log (N : ℝ)) ^ A₁) := by
              have h2ne : (2 : ℝ) ^ A₁ ≠ 0 := by positivity
              field_simp
          _ ≤ (2 : ℝ) ^ A₁ * x ^ 2 / (Real.log x) ^ A₁ :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_rat
          _ = (2 : ℝ) ^ A₁ * (x ^ 2 / (Real.log x) ^ A₁) := by ring
      nlinarith only [h1, h2, hC_t]
    -- Step E: (Q - Q₁) * (N log N - x log x)
    have hPartE : |((Q - Q₁ : ℕ) : ℝ) * (N : ℝ) * Real.log (N : ℝ) -
        ((Q - Q₁ : ℕ) : ℝ) * x * Real.log x| ≤
        2 * ((Q : ℝ) * x * Real.log (2 * x / (Q : ℝ))) := by
      have hrew : ((Q - Q₁ : ℕ) : ℝ) * (N : ℝ) * Real.log (N : ℝ) -
          ((Q - Q₁ : ℕ) : ℝ) * x * Real.log x =
          -((Q - Q₁ : ℕ) : ℝ) * (x * Real.log x - (N : ℝ) * Real.log (N : ℝ)) := by ring
      rw [hrew, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      have hdiff_nn : 0 ≤ x * Real.log x - (N : ℝ) * Real.log (N : ℝ) := by
        have h1 : (N : ℝ) * Real.log (N : ℝ) ≤ x * Real.log x :=
          mul_le_mul hN_le hlogN_le hlogN0.le hx0.le
        linarith
      have hdiff_le : x * Real.log x - (N : ℝ) * Real.log (N : ℝ) ≤ x := by
        have h1 : x * Real.log x - (N : ℝ) * Real.log (N : ℝ) =
            (x - (N : ℝ)) * Real.log x + (N : ℝ) * Real.log (x / (N : ℝ)) := by
          rw [Real.log_div hx0.ne' hN0.ne']; ring
        have h2 : (x - (N : ℝ)) * Real.log x ≤ Real.log x := by nlinarith only [hN_le, hN_gt, hlog0]
        have h3 : (N : ℝ) * Real.log (x / (N : ℝ)) ≤ 1 := by
          have hl := Real.log_le_sub_one_of_pos (div_pos hx0 hN0)
          have hmul := mul_le_mul_of_nonneg_left hl hN0.le
          have hr : (N : ℝ) * (x / (N : ℝ) - 1) = x - (N : ℝ) := by field_simp
          linarith only [hmul, hr, hN_gt]
        have h4 : Real.log x + 1 ≤ x := by linarith [Real.log_le_sub_one_of_pos hx0]
        linarith only [h1, h2, h3, h4]
      rw [abs_of_nonneg hdiff_nn]
      have hQle : ((Q - Q₁ : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.sub_le Q Q₁
      have h1 : ((Q - Q₁ : ℕ) : ℝ) * (x * Real.log x - (N : ℝ) * Real.log (N : ℝ)) ≤ (Q : ℝ) * x :=
        mul_le_mul hQle hdiff_le hdiff_nn (Nat.cast_nonneg Q)
      have h2 : (Q : ℝ) * x ≤ 2 * ((Q : ℝ) * x * Real.log (2 * x / (Q : ℝ))) := by
        have hQx_nn : 0 ≤ (Q : ℝ) * x := by positivity
        nlinarith only [hQx_nn, hlog2xQ, hlog2_pos]
      linarith only [h1, h2]
    -- Combine Steps A, B, C, D, E
    have hid : (∑ q ∈ Finset.Icc 1 Q, varPsi x q) - (Q : ℝ) * x * Real.log x =
        ((∑ q ∈ Finset.Icc 1 Q₁, varPsi x q) - (Q₁ : ℝ) * x * Real.log x) +
        ((∑ q ∈ Finset.Ioc Q₁ Q, varPsi x q) - (∑ q ∈ Finset.Ioc Q₁ Q, varThetaX x q)) +
        ((∑ q ∈ Finset.Ioc Q₁ Q, varThetaX x q) - (∑ q ∈ Finset.Ioc Q₁ Q, varTheta N q)) +
        ((∑ q ∈ Finset.Ioc Q₁ Q, varTheta N q) - ((Q - Q₁ : ℕ) : ℝ) * (N : ℝ) * Real.log (N : ℝ)) +
        (((Q - Q₁ : ℕ) : ℝ) * (N : ℝ) * Real.log (N : ℝ) - ((Q - Q₁ : ℕ) : ℝ) * x * Real.log x) := by
      rw [hsplit_sum, hQsub]; ring
    rw [hid]
    have t1 := abs_add_le
      (((∑ q ∈ Finset.Icc 1 Q₁, varPsi x q) - (Q₁ : ℝ) * x * Real.log x) +
       ((∑ q ∈ Finset.Ioc Q₁ Q, varPsi x q) - (∑ q ∈ Finset.Ioc Q₁ Q, varThetaX x q)) +
       ((∑ q ∈ Finset.Ioc Q₁ Q, varThetaX x q) - (∑ q ∈ Finset.Ioc Q₁ Q, varTheta N q)) +
       ((∑ q ∈ Finset.Ioc Q₁ Q, varTheta N q) - ((Q - Q₁ : ℕ) : ℝ) * (N : ℝ) * Real.log (N : ℝ)))
      (((Q - Q₁ : ℕ) : ℝ) * (N : ℝ) * Real.log (N : ℝ) - ((Q - Q₁ : ℕ) : ℝ) * x * Real.log x)
    have t2 := abs_add_le
      (((∑ q ∈ Finset.Icc 1 Q₁, varPsi x q) - (Q₁ : ℝ) * x * Real.log x) +
       ((∑ q ∈ Finset.Ioc Q₁ Q, varPsi x q) - (∑ q ∈ Finset.Ioc Q₁ Q, varThetaX x q)) +
       ((∑ q ∈ Finset.Ioc Q₁ Q, varThetaX x q) - (∑ q ∈ Finset.Ioc Q₁ Q, varTheta N q)))
      ((∑ q ∈ Finset.Ioc Q₁ Q, varTheta N q) - ((Q - Q₁ : ℕ) : ℝ) * (N : ℝ) * Real.log (N : ℝ))
    have t3 := abs_add_le
      (((∑ q ∈ Finset.Icc 1 Q₁, varPsi x q) - (Q₁ : ℝ) * x * Real.log x) +
       ((∑ q ∈ Finset.Ioc Q₁ Q, varPsi x q) - (∑ q ∈ Finset.Ioc Q₁ Q, varThetaX x q)))
      ((∑ q ∈ Finset.Ioc Q₁ Q, varThetaX x q) - (∑ q ∈ Finset.Ioc Q₁ Q, varTheta N q))
    have t4 := abs_add_le
      ((∑ q ∈ Finset.Icc 1 Q₁, varPsi x q) - (Q₁ : ℝ) * x * Real.log x)
      ((∑ q ∈ Finset.Ioc Q₁ Q, varPsi x q) - (∑ q ∈ Finset.Ioc Q₁ Q, varThetaX x q))
    have hcoef1 : 3 * C_t + 2 ≤ C_l := by
      dsimp [C_l]
      have h2A : (1 : ℝ) ≤ (2 : ℝ) ^ A₁ := one_le_pow₀ (by norm_num)
      have hbdh_nn : 0 ≤ (C_bdh + 1) * ((2 : ℝ) ^ (A₁ + 2) + 1) := by positivity
      have hrt_nn : 0 ≤ 4 * Real.sqrt (40 * C_bdh) := by positivity
      nlinarith only [h2A, hC_t, hbdh_nn, hrt_nn]
    have hcoef2 : (C_bdh + 1) * ((2 : ℝ) ^ (A₁ + 2) + 1) +
        (20 + 2 * Real.sqrt (40 * C_bdh)) + 40 + C_t * (2 : ℝ) ^ A₁ ≤ C_l := by
      dsimp [C_l]
      have h1 : 0 ≤ C_t * (2 : ℝ) ^ A₁ := by positivity
      have h2 : 0 ≤ Real.sqrt (40 * C_bdh) := Real.sqrt_nonneg _
      linarith only [h1, h2]
    have hsum1 : (3 * C_t + 2) * ((Q : ℝ) * x * Real.log (2 * x / (Q : ℝ))) ≤
        C_l * ((Q : ℝ) * x * Real.log (2 * x / (Q : ℝ))) :=
      mul_le_mul_of_nonneg_right hcoef1 hQx_log_nn
    have hsum2 : ((C_bdh + 1) * ((2 : ℝ) ^ (A₁ + 2) + 1) +
        (20 + 2 * Real.sqrt (40 * C_bdh)) + 40 + C_t * (2 : ℝ) ^ A₁) *
        (x ^ 2 / (Real.log x) ^ A₁) ≤ C_l * (x ^ 2 / (Real.log x) ^ A) :=
      mul_le_mul hcoef2 hxA_mono (by positivity) (by dsimp [C_l]; positivity)
    have hRHS_eq : C_l * ((Q : ℝ) * x * Real.log (2 * x / (Q : ℝ)) + x ^ 2 / (Real.log x) ^ A) =
        C_l * ((Q : ℝ) * x * Real.log (2 * x / (Q : ℝ))) + C_l * (x ^ 2 / (Real.log x) ^ A) := by ring
    have hL1_eq : 3 * C_t * ((Q : ℝ) * x * Real.log (2 * x / (Q : ℝ))) +
        2 * ((Q : ℝ) * x * Real.log (2 * x / (Q : ℝ))) =
        (3 * C_t + 2) * ((Q : ℝ) * x * Real.log (2 * x / (Q : ℝ))) := by ring
    have hL2_eq : (C_bdh + 1) * ((2 : ℝ) ^ (A₁ + 2) + 1) * (x ^ 2 / (Real.log x) ^ A₁) +
        (20 + 2 * Real.sqrt (40 * C_bdh)) * (x ^ 2 / (Real.log x) ^ A₁) +
        40 * (x ^ 2 / (Real.log x) ^ A₁) +
        C_t * (2 : ℝ) ^ A₁ * (x ^ 2 / (Real.log x) ^ A₁) =
        ((C_bdh + 1) * ((2 : ℝ) ^ (A₁ + 2) + 1) + (20 + 2 * Real.sqrt (40 * C_bdh)) + 40 +
          C_t * (2 : ℝ) ^ A₁) * (x ^ 2 / (Real.log x) ^ A₁) := by ring
    linarith only [t1, t2, t3, t4, hPartA, hPartB, hPartC, hPartD, hPartE, hsum1, hsum2, hRHS_eq, hL1_eq, hL2_eq]

end
end Conjectures.Goldbach.Montgomery1970PrimesApVarianceAsymptoticAux

open Conjectures.Goldbach.Montgomery1970PrimesApVarianceAsymptoticAux

theorem Conjectures.Goldbach.Montgomery1970PrimesApVarianceAsymptotic : (letI := Classical.propDecidable;
∀ A : ℝ, 0 < A →
  ∃ C_m : ℝ, 0 < C_m ∧
    ∀ (x : ℝ) (Q : ℕ),
      3 ≤ x → 1 ≤ Q → (Q : ℝ) ≤ x →
      |(∑ q ∈ Finset.Icc 1 Q,
          ∑ a ∈ (Finset.Icc 1 q).filter (fun a : ℕ => Nat.Coprime a q),
            (((∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => n % q = a % q),
                ArithmeticFunction.vonMangoldt n) -
              x / (Nat.totient q : ℝ)) ^ 2)) -
       (Q : ℝ) * x * Real.log x| ≤
        C_m * ((Q : ℝ) * x * Real.log (2 * x / (Q : ℝ)) +
               (x ^ 2) / ((Real.log x) ^ A))) := by
  intro A hA
  obtain ⟨C_l, hC_l, X₀, hX₀, hLarge⟩ := varPsi_large_x A hA
  have hX₀_pos : 0 < X₀ := by linarith
  have hlogX₀_nn : 0 ≤ Real.log X₀ := Real.log_nonneg (by linarith)
  let M_small : ℝ := X₀ ^ 2 * (X₀ * (1 + Real.log X₀)) ^ 2 + X₀ ^ 2 * Real.log X₀ + 1
  have hM_pos : 0 < M_small := by dsimp [M_small]; positivity
  refine ⟨max C_l M_small, lt_of_lt_of_le hC_l (le_max_left _ _), ?_⟩
  intro x Q hx3 hQ1 hQx
  have hbridge :
      (∑ q ∈ Finset.Icc 1 Q,
        ∑ a ∈ @Finset.filter ℕ (fun a : ℕ => Nat.Coprime a q)
            (fun a => Classical.propDecidable (Nat.Coprime a q)) (Finset.Icc 1 q),
          (((∑ n ∈ @Finset.filter ℕ (fun n : ℕ => n % q = a % q)
              (fun n => Classical.propDecidable (n % q = a % q)) (Finset.Icc 1 ⌊x⌋₊),
              ArithmeticFunction.vonMangoldt n) -
            x / (Nat.totient q : ℝ)) ^ 2)) =
      ∑ q ∈ Finset.Icc 1 Q, varPsi x q := by
    refine Finset.sum_congr rfl fun q _ => ?_
    unfold varPsi psiAP
    refine Finset.sum_congr (by ext a; simp) fun a _ => ?_
    congr 2
    exact Finset.sum_congr (by ext n; simp) fun _ _ => rfl
  rw [hbridge]
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2xQ : Real.log 2 ≤ Real.log (2 * x / (Q : ℝ)) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ (by exact_mod_cast hQ1)).mpr (by linarith))
  have hlog2_pos : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hRHS_ge1 : (1 : ℝ) ≤ (Q : ℝ) * x * Real.log (2 * x / (Q : ℝ)) + x ^ 2 / (Real.log x) ^ A := by
    have hQ1' : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
    have h1 : (3 / 2 : ℝ) ≤ (Q : ℝ) * x * Real.log (2 * x / (Q : ℝ)) := by
      have hQx' : (3 : ℝ) ≤ (Q : ℝ) * x := by nlinarith only [hQ1', hx3]
      nlinarith only [hQx', hlog2xQ, hlog2_pos]
    have h2 : 0 ≤ x ^ 2 / (Real.log x) ^ A :=
      div_nonneg (sq_nonneg x) (Real.rpow_nonneg hlogx_pos.le A)
    linarith only [h1, h2]
  by_cases hbig : X₀ ≤ x
  · refine (hLarge x Q hbig hQ1 hQx).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left C_l M_small) (by linarith only [hRHS_ge1])
  · push Not at hbig
    have hsum_bd : ∑ q ∈ Finset.Icc 1 Q, varPsi x q ≤ X₀ ^ 2 * (X₀ * (1 + Real.log X₀)) ^ 2 := by
      have hq_bd (q : ℕ) (hq : q ∈ Finset.Icc 1 Q) :
          varPsi x q ≤ X₀ * (X₀ * (1 + Real.log X₀)) ^ 2 := by
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        have hqQ : q ≤ Q := (Finset.mem_Icc.mp hq).2
        have hqX : (q : ℝ) ≤ X₀ := (by exact_mod_cast hqQ : (q : ℝ) ≤ (Q : ℝ)).trans (hQx.trans hbig.le)
        have hterm (a : ℕ) : (psiAP ⌊x⌋₊ q a - x / (q.totient : ℝ)) ^ 2 ≤
            (X₀ * (1 + Real.log X₀)) ^ 2 := by
          have hpsi_nn : 0 ≤ psiAP ⌊x⌋₊ q a :=
            Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
          have hpsi_le : psiAP ⌊x⌋₊ q a ≤ X₀ * Real.log X₀ := by
            calc psiAP ⌊x⌋₊ q a
                ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
              _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, Real.log X₀ := by
                  refine Finset.sum_le_sum fun n hn => ?_
                  refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
                  have hn1 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
                  have hnX : (n : ℝ) ≤ X₀ :=
                    ((by exact_mod_cast (Finset.mem_Icc.mp hn).2 : (n : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans
                      (Nat.floor_le (by linarith))).trans hbig.le
                  exact Real.log_le_log hn1 hnX
              _ = (⌊x⌋₊ : ℝ) * Real.log X₀ := by
                  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
              _ ≤ X₀ * Real.log X₀ :=
                  mul_le_mul_of_nonneg_right ((Nat.floor_le (by linarith)).trans hbig.le) hlogX₀_nn
          have hmean_nn : 0 ≤ x / (q.totient : ℝ) := by positivity
          have hmean_le : x / (q.totient : ℝ) ≤ X₀ := by
            have hφ1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
            exact (div_le_self (by linarith) hφ1).trans hbig.le
          have habs : |psiAP ⌊x⌋₊ q a - x / (q.totient : ℝ)| ≤ X₀ * (1 + Real.log X₀) := by
            rw [abs_le]; constructor <;> nlinarith only [hpsi_nn, hpsi_le, hmean_nn, hmean_le, hX₀_pos, hlogX₀_nn]
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        calc varPsi x q
            ≤ ∑ _a ∈ (Finset.Icc 1 q).filter (fun a => a.Coprime q), (X₀ * (1 + Real.log X₀)) ^ 2 :=
              Finset.sum_le_sum fun a _ => hterm a
          _ = (q.totient : ℝ) * (X₀ * (1 + Real.log X₀)) ^ 2 := by
              rw [Finset.sum_const, coprime_Icc_card q hq1, nsmul_eq_mul]
          _ ≤ X₀ * (X₀ * (1 + Real.log X₀)) ^ 2 := by
              have hφq : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
              exact mul_le_mul_of_nonneg_right (hφq.trans hqX) (sq_nonneg _)
      calc ∑ q ∈ Finset.Icc 1 Q, varPsi x q
          ≤ ∑ _q ∈ Finset.Icc 1 Q, X₀ * (X₀ * (1 + Real.log X₀)) ^ 2 := Finset.sum_le_sum hq_bd
        _ = (Q : ℝ) * (X₀ * (X₀ * (1 + Real.log X₀)) ^ 2) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ ≤ X₀ * (X₀ * (X₀ * (1 + Real.log X₀)) ^ 2) := by
            -- Wait: Q ≤ x < X₀ so Q * X₀ ≤ X₀^2!
            have hQX : (Q : ℝ) ≤ X₀ := hQx.trans hbig.le
            exact mul_le_mul_of_nonneg_right hQX (by positivity)
        _ = X₀ ^ 2 * (X₀ * (1 + Real.log X₀)) ^ 2 := by ring
    have hmain_bd : (Q : ℝ) * x * Real.log x ≤ X₀ ^ 2 * Real.log X₀ := by
      have hQX : (Q : ℝ) ≤ X₀ := hQx.trans hbig.le
      have hlog_le : Real.log x ≤ Real.log X₀ := Real.log_le_log (by linarith) hbig.le
      have h1 : (Q : ℝ) * x ≤ X₀ ^ 2 := by nlinarith only [hQX, hbig, hX₀_pos, Nat.cast_nonneg (α := ℝ) Q]
      exact mul_le_mul h1 hlog_le hlogx_pos.le (sq_nonneg X₀)
    have hsum_nn : 0 ≤ ∑ q ∈ Finset.Icc 1 Q, varPsi x q :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hmain_nn : 0 ≤ (Q : ℝ) * x * Real.log x := by positivity
    have habs_small : |(∑ q ∈ Finset.Icc 1 Q, varPsi x q) - (Q : ℝ) * x * Real.log x| ≤ M_small := by
      dsimp [M_small]
      rw [abs_le]; constructor <;> linarith only [hsum_nn, hsum_bd, hmain_nn, hmain_bd]
    calc |(∑ q ∈ Finset.Icc 1 Q, varPsi x q) - (Q : ℝ) * x * Real.log x|
        ≤ M_small := habs_small
      _ ≤ max C_l M_small * 1 := by rw [mul_one]; exact le_max_right C_l M_small
      _ ≤ max C_l M_small * ((Q : ℝ) * x * Real.log (2 * x / (Q : ℝ)) + x ^ 2 / (Real.log x) ^ A) :=
          mul_le_mul_of_nonneg_left hRHS_ge1 (le_trans hC_l.le (le_max_left _ _))
