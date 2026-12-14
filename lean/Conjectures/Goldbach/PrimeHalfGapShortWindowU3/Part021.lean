import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.Basic
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part001
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part007
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part010
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part012
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part015
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part016
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part019
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part020
import Mathlib

/- RationalPrimePhase.  -/
section
open Finset

namespace PrimeHalfGap.Progression

open scoped Classical

private noncomputable def reducedResidues (q : ℕ) [NeZero q] : Finset (ZMod q) :=
  Finset.univ.filter (fun r => r.val.Coprime q)

private theorem sum_reduced_eq_units {q : ℕ} [NeZero q] (g : ZMod q → ℂ) :
    (∑ r ∈ reducedResidues q, g r) = ∑ r : (ZMod q)ˣ, g r := by
  symm
  apply sum_bij (fun (r : (ZMod q)ˣ) _ => (r : ZMod q))
  · intro r _
    exact mem_filter.mpr ⟨mem_univ _, ZMod.val_coe_unit_coprime r⟩
  · intro _ _ _ _ h
    exact Units.ext h
  · intro r hr
    have cop : r.val.Coprime q := (mem_filter.mp hr).2
    refine ⟨ZMod.unitOfCoprime r.val cop, mem_univ _, ?_⟩
    rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
  · intros
    rfl

private theorem prime_residue_coprime {q l u : ℕ} [NeZero q] (hql : q ≤ l)
    (n : ℕ) (hn : n ∈ (Ioc l u).filter Nat.Prime) :
    (n : ZMod q).val.Coprime q := by
  obtain ⟨hInt, hp⟩ := mem_filter.mp hn
  have cop : n.Coprime q := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (NeZero.pos q) (hql.trans_lt (mem_Ioc.mp hInt).1))
  rw [ZMod.val_natCast, Nat.Coprime, ← Nat.gcd_rec q n, Nat.gcd_comm q n]
  exact cop

theorem prime_log_residue_phase_interval :
    ∃ C : ℝ, 0 < C ∧ ∀ (q l u : ℕ) [NeZero q] (g : ZMod q → ℂ),
      (∀ r : (ZMod q)ˣ, ‖g r‖ ≤ 1) → q ≤ l → 2 ≤ l → l ≤ u →
      ‖(∑ p ∈ (Ioc l u).filter Nat.Prime, g (p : ZMod q) * (Real.log p : ℂ)) -
        ((((u : ℝ) - l) / q.totient : ℝ) : ℂ) * ∑ r : (ZMod q)ˣ, g r‖ ≤
        C * (q : ℝ) * Real.sqrt u * (1 + Real.log (2*(q : ℝ)*u))^2 := by
  obtain ⟨C, hC, prog⟩ := prime_log_progression_interval
  refine ⟨C, hC, ?_⟩
  intro q l u _ g hg hql hl hlu
  let P := (Ioc l u).filter Nat.Prime
  let logs (r : ZMod q) : ℝ := ∑ p ∈ P.filter (fun p : ℕ => (p : ZMod q) = r), Real.log p
  let M : ℝ := ((u : ℝ) - l) / q.totient
  let E : ℝ := C * Real.sqrt u * (1 + Real.log (2*(q : ℝ)*u))^2
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have reindex (r : ZMod q) :
      logs r = ∑ p ∈ (Ioc l u).filter (fun p : ℕ => p % q = r.val % q ∧ p.Prime), Real.log p := by
    unfold logs P
    rw [filter_filter]
    congr 1
    ext p
    have cmp : (p : ZMod q) = r ↔ p % q = r.val % q := by
      simpa only [ZMod.natCast_zmod_val] using ZMod.natCast_eq_natCast_iff' p r.val q
    simp only [mem_filter, cmp]
    tauto
  have hlog (r : ZMod q) (hr : r.val.Coprime q) : |logs r - M| ≤ E := by
    rw [reindex]
    exact prog q r.val l u (NeZero.pos q) hr hl hlu
  have empty (r : ZMod q) (hr : ¬r.val.Coprime q) : logs r = 0 := by
    apply sum_eq_zero
    intro p hp
    obtain ⟨hpP, hclass⟩ := mem_filter.mp hp
    have hcop := prime_residue_coprime hql p hpP
    exact False.elim (hr (hclass ▸ hcop))
  have grouped : (∑ p ∈ P, g (p : ZMod q) * (Real.log p : ℂ)) =
      ∑ r ∈ reducedResidues q, g r * (logs r : ℂ) := by
    calc
      _ = ∑ r : ZMod q, g r * (logs r : ℂ) := by
        rw [← sum_fiberwise P (fun p : ℕ => (p : ZMod q))
          (fun p => g (p : ZMod q) * (Real.log p : ℂ))]
        apply sum_congr rfl
        intro r _
        unfold logs
        rw [Complex.ofReal_sum, mul_sum]
        apply sum_congr rfl
        intro p hp
        rw [(mem_filter.mp hp).2]
      _ = _ := by
        unfold reducedResidues
        rw [sum_filter]
        apply sum_congr rfl
        intro r _
        by_cases hr : r.val.Coprime q
        · rw [ite_eq_left hr]
        · simp [hr, empty r hr]
  have main :
      (M : ℂ) * (∑ r : (ZMod q)ˣ, g r) = ∑ r ∈ reducedResidues q, g r * (M : ℂ) := by
    rw [← sum_reduced_eq_units, mul_comm, sum_mul]
  change ‖(∑ p ∈ P, _) - (M:ℂ) * (∑ r : (ZMod q)ˣ, g r)‖ ≤ _
  rw [grouped, main, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∑ r ∈ reducedResidues q, ‖g r * ((logs r : ℂ) - (M : ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ reducedResidues q, E := by
      apply sum_le_sum
      intro r hr
      have cop : r.val.Coprime q := (mem_filter.mp hr).2
      have gbound : ‖g r‖ ≤ 1 := by
        simpa only [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val] using
          hg (ZMod.unitOfCoprime r.val cop)
      rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      calc
        _ ≤ 1 * |logs r - M| := mul_le_mul_of_nonneg_right gbound (abs_nonneg _)
        _ ≤ E := by simpa only [one_mul] using hlog r cop
    _ ≤ ∑ _r : ZMod q, E :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hE)
    _ = _ := by simp [E, ZMod.card]; ring

noncomputable def rationalPhase {q : ℕ} (a : ℕ) (r : ZMod q) : ℂ :=
  Complex.exp (((2 * Real.pi * a * r.val / q : ℝ) : ℂ) * Complex.I)

theorem norm_rationalPhase {q : ℕ} (a : ℕ) (r : ZMod q) : ‖rationalPhase a r‖ = 1 := by
  unfold rationalPhase
  exact Complex.norm_exp_ofReal_mul_I _

theorem rationalPhase_natCast {q : ℕ} [NeZero q] (a n : ℕ) :
    rationalPhase a (n : ZMod q) = Complex.exp (((2 * Real.pi * a * n / q : ℝ) : ℂ) * Complex.I) := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  unfold rationalPhase
  rw [ZMod.val_natCast]
  have hn := congrArg (fun x : ℕ => (x : ℝ)) (Nat.mod_add_div n q)
  push_cast at hn
  have angle :
      2 * Real.pi * (a : ℝ) * n / q =
        2 * Real.pi * (a : ℝ) * (n % q : ℕ) / q + ((a * (n / q) : ℕ) : ℝ) * (2 * Real.pi) := by
    rw [← hn]
    push_cast
    field_simp
  rw [angle, Complex.ofReal_add, add_mul, Complex.exp_add]
  have period :
      ((↑(((a * (n / q) : ℕ) : ℝ) * (2 * Real.pi)) : ℂ) * Complex.I) =
        ((a * (n / q) : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
  rw [period, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

theorem prime_log_rational_phase_interval :
    ∃ C : ℝ, 0 < C ∧ ∀ (q a l u : ℕ) [NeZero q], q ≤ l → 2 ≤ l → l ≤ u →
      ‖(∑ p ∈ (Ioc l u).filter Nat.Prime,
          Complex.exp (((2 * Real.pi * a * p / q : ℝ) : ℂ) * Complex.I) * (Real.log p : ℂ)) -
        ((((u : ℝ) - l) / q.totient : ℝ) : ℂ) *
          ∑ r : (ZMod q)ˣ, rationalPhase a (r : ZMod q)‖ ≤
        C * (q : ℝ) * Real.sqrt u * (1 + Real.log (2*(q : ℝ)*u))^2 := by
  obtain ⟨C, hC, estimate⟩ := prime_log_residue_phase_interval
  refine ⟨C, hC, ?_⟩
  intro q a l u _ hql hl hlu
  simpa only [rationalPhase_natCast] using
    estimate q l u (rationalPhase a) (fun r => (norm_rationalPhase a (r : ZMod q)).le) hql hl hlu

end PrimeHalfGap.Progression
end

/- MajorArcs.  -/
section
open Finset
open scoped Classical
namespace PrimeHalfGap.PhaseTransfer

theorem periodic_from_classes {q l u : ℕ} [NeZero q] {E : ℝ}
    (f : ℕ → ℝ) (g : ZMod q → ℂ) (hg : ∀ r, ‖g r‖ ≤ 1)
    (hc : ∀ r : ZMod q,
      |∑ n ∈ (Ioc l u).filter (fun n : ℕ => (n : ZMod q) = r), f n| ≤ E) :
    ‖∑ n ∈ Ioc l u, g (n : ZMod q) * (f n : ℂ)‖ ≤ q*E := by
  classical
  rw [← sum_fiberwise (Ioc l u) (fun n : ℕ => (n : ZMod q))
    (fun n : ℕ => g (n : ZMod q) * (f n : ℂ))]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _r : ZMod q, E := by
      apply sum_le_sum
      intro r _
      have he : (∑ n ∈ (Ioc l u).filter (fun n : ℕ => (n : ZMod q) = r), g (n : ZMod q)*(f n : ℂ)) =
          g r * ((∑ n ∈ (Ioc l u).filter (fun n : ℕ => (n : ZMod q) = r), f n : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum, mul_sum]
        exact sum_congr rfl fun n hn => by rw [(mem_filter.mp hn).2]
      rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (hg r) (abs_nonneg _)).trans (by simpa using hc r)
    _ = _ := by simp [ZMod.card]

theorem arc_from_classes {q l H : ℕ} [NeZero q] {E : ℝ} (hE : 0 ≤ E)
    (a : ℕ) (b : ℝ) (f : ℕ → ℝ)
    (hc : ∀ k ≤ H, ∀ r : ZMod q,
      |∑ n ∈ (Ioc l (l+k)).filter (fun n : ℕ => (n : ZMod q) = r), f n| ≤ E) :
    ‖∑ n ∈ Ioc l (l+H), cis ((2*Real.pi*a/q+b)*n) * (f n : ℂ)‖ ≤
      (q*E) * (1+|b| *H) := by
  have h := on_prefix_arc (b := b) (E := (q:ℝ)*E) (by positivity) l H
    (fun n => Progression.rationalPhase a (n : ZMod q) * (f n : ℂ))
    (fun k hk => periodic_from_classes f _ (fun r => (Progression.norm_rationalPhase a r).le) (hc k hk))
  convert h using 2
  apply sum_congr rfl
  intro n _
  rw [Progression.rationalPhase_natCast, ← mul_assoc]
  congr 1
  unfold cis
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

end PrimeHalfGap.PhaseTransfer
end

/- PrimeClasses.  -/
section
open Finset
open scoped Classical
namespace PrimeHalfGap.PhaseTransfer

theorem prime_class_estimate : ∃ C : ℝ, 0 < C ∧ ∀ (q l u : ℕ) [NeZero q]
    (r : ZMod q), q ≤ l → 2 ≤ l → l ≤ u →
    |(∑ n ∈ (Ioc l u).filter (fun n : ℕ => (n : ZMod q) = r), PrimeHalfGap.weight n) -
      (if IsUnit r then ((u-l:ℕ):ℝ)/q.totient else 0)| ≤
        C * Real.sqrt u * (1+Real.log (2*(q:ℝ)*u))^2 := by
  classical
  obtain ⟨C,hC,prog⟩ := Progression.prime_log_progression_interval
  refine ⟨C,hC,?_⟩
  intro q l u _ r hql hl hlu
  by_cases hr : IsUnit r
  · rw [ite_eq_left hr]
    have hcop : r.val.Coprime q := (ZMod.isUnit_iff_coprime r.val q).mp (by simpa using hr)
    have hclass (n : ℕ) : (n : ZMod q) = r ↔ n % q = r.val % q := by
      simpa only [ZMod.natCast_zmod_val] using ZMod.natCast_eq_natCast_iff' n r.val q
    have he : (∑ n ∈ (Ioc l u).filter (fun n : ℕ => (n : ZMod q) = r), PrimeHalfGap.weight n) =
        ∑ n ∈ (Ioc l u).filter (fun n : ℕ => n % q = r.val % q ∧ n.Prime), Real.log n := by
      simp only [PrimeHalfGap.weight, sum_filter, hclass, ite_and]
    rw [he, Nat.cast_sub hlu]
    exact prog q r.val l u (NeZero.pos q) hcop hl hlu
  · rw [ite_eq_right hr, sum_eq_zero, sub_zero, abs_zero]
    · positivity
    · intro n hn
      obtain ⟨hnl,hnr⟩ := mem_filter.mp hn
      apply ite_eq_right
      intro hp
      have hcop := hp.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (NeZero.pos q) (hql.trans_lt (mem_Ioc.mp hnl).1))
      exact hr (hnr ▸ (ZMod.isUnit_iff_coprime n q).mpr hcop)

end PrimeHalfGap.PhaseTransfer
end

/- PrimeWheelArcs.  -/
section
open Finset
open scoped Classical
namespace PrimeHalfGap.PhaseTransfer

noncomputable def primeBound (C : ℝ) (q u : ℕ) : ℝ :=
  C * Real.sqrt u * (1+Real.log (2*(q:ℝ)*u))^2

noncomputable def roughBound (z q H k : ℕ) : ℝ :=
  Wheel.normalizer z * (2*((H:ℝ)/q)*(((z:ℝ)+1)^6/(2:ℝ)^k) + (z:ℝ)^k*Real.exp 3)

private theorem primeBound_mono {C : ℝ} (hC : 0 < C) {q u v : ℕ} (hq : 0 < q)
    (hu : 2 ≤ u) (huv : u ≤ v) : primeBound C q u ≤ primeBound C q v := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hu' : (2:ℝ) ≤ u := by exact_mod_cast hu
  have hu0 : 1 ≤ 2*(q:ℝ)*u := by nlinarith
  have hlog := Real.log_nonneg hu0
  unfold primeBound
  gcongr

private theorem roughBound_mono (z q j H k : ℕ) (hj : j ≤ H) :
    roughBound z q j k ≤ roughBound z q H k := by
  unfold roughBound
  have h := Wheel.Rough.normalizer_nonneg z
  gcongr

theorem centered_major_arc : ∃ C : ℝ, 0 < C ∧ ∀ (z q a l H k : ℕ) [NeZero q]
    (b : ℝ), q ≤ z → q ≤ l → 2 ≤ l →
    ‖∑ n ∈ Ioc l (l+H), cis ((2*Real.pi*a/q+b)*n) *
      ((PrimeHalfGap.weight n - Wheel.weight z n : ℝ) : ℂ)‖ ≤
      (q*(primeBound C q (l+H) + roughBound z q H k))*(1+|b| *H) := by
  classical
  obtain ⟨C,hC,prime⟩ := prime_class_estimate
  refine ⟨C,hC,?_⟩
  intro z q a l H k _ b hqz hql hl
  have hE : 0 ≤ primeBound C q (l+H) + roughBound z q H k := by
    unfold primeBound roughBound
    have h := Wheel.Rough.normalizer_nonneg z
    positivity
  apply arc_from_classes hE a b (fun n => PrimeHalfGap.weight n - Wheel.weight z n)
  intro j hj r
  have hP := prime q l (l+j) r hql hl (by omega)
  have hR := Wheel.Rough.weighted_class_error_zmod hqz r l (l+j) k
  simp only [Nat.add_sub_cancel_left] at hP hR
  rw [sum_sub_distrib]
  set main : ℝ := if IsUnit r then (j:ℝ)/q.totient else 0
  exact (abs_sub_le _ main _).trans (add_le_add
    (hP.trans (primeBound_mono hC (NeZero.pos q) (by omega) (by omega)))
    (by rw [abs_sub_comm]; exact hR.trans (roughBound_mono z q j H k hj)))

end PrimeHalfGap.PhaseTransfer
end

/- SmallPeriodicLambda.  -/
section
open Finset
open PrimeHalfGap.PhaseTransfer
namespace PrimeHalfGap.SmallInput

theorem periodic_lambda_estimate : ∃ C K : ℝ, 0<C ∧ 0 ≤ K ∧ ∀ (H z k q : ℕ) [NeZero q]
    (g : ZMod q → ℂ), 2 ≤ H → q ≤ H → q ≤ z → (∀ r, ‖g r‖ ≤ 1) →
    ‖∑ n ∈ Ioc H (2*H), g (n : ZMod q)*((lambdaWeight n - Wheel.weight z n : ℝ):ℂ)‖ ≤
      K*Real.sqrt (2*H) + q*(primeBound C q (2*H) + roughBound z q H k) := by
  obtain ⟨C,hC,prime⟩ := prime_class_estimate
  obtain ⟨K,hK,powError⟩ := HalfGapFour.SmallPrimePowers.discrepancy_mass
  refine ⟨C,K,hC,hK,?_⟩
  intro H z k q _ g hH hq hqz hg
  let D := Ioc H (2*H)
  let a (n : ℕ) := g (n:ZMod q)*((lambdaWeight n - PrimeHalfGap.weight n:ℝ):ℂ)
  let b (n : ℕ) := g (n:ZMod q)*((PrimeHalfGap.weight n - Wheel.weight z n:ℝ):ℂ)
  have hmain : ‖∑ n ∈ D,b n‖ ≤ q*(primeBound C q (2*H)+roughBound z q H k) := by
    apply periodic_from_classes (fun n => PrimeHalfGap.weight n-Wheel.weight z n) g hg
    intro r
    have p := prime q H (2*H) r hq hH (by omega)
    have w := Wheel.Rough.weighted_class_error_zmod hqz r H (2*H) k
    rw [show 2*H-H=H by omega] at p w
    rw [sum_sub_distrib]
    set m : ℝ := if IsUnit r then (H:ℝ)/q.totient else 0
    exact (abs_sub_le _ m _).trans (add_le_add p ((abs_sub_comm m _).le.trans w))
  have hpow : ‖∑ n ∈ D,a n‖ ≤ K*Real.sqrt (2*H) := by
    apply (norm_sum_le _ _).trans
    refine (sum_le_sum ?_).trans (powError H)
    intro n _
    dsimp only [a]; rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (hg _) (abs_nonneg _)).trans (by rw [one_mul]; rfl)
  have eq : (∑ n ∈ Ioc H (2*H), g (n:ZMod q)*((lambdaWeight n-Wheel.weight z n:ℝ):ℂ)) =
      (∑ n ∈ D,a n) + ∑ n ∈ D,b n := by
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro n _
    simp only [a,b,Complex.ofReal_sub]; ring
  rw [eq]
  exact (norm_add_le _ _).trans (add_le_add hpow hmain)

end PrimeHalfGap.SmallInput
end

/- SmallSmoothResidues.  -/
section
open Finset
namespace PrimeHalfGap.Wheel.Rough

private theorem smooth_unit_class_error {z q r : ℕ} (hq : 0 < q) (hz : 1 ≤ z) (hbound : q.primeFactors ⊆ primes z) (hr : r.Coprime q)
    (L U k : ℕ) :
    |(∑ n ∈ (Ioc L U).filter (fun n : ℕ => n ≡ r [MOD q]), weight z n) -
      ((U-L : ℕ):ℝ)/q.totient| ≤ normalizer z *
      (2*(((U-L : ℕ):ℝ)/q)*(((z:ℝ)+1)^6/(2:ℝ)^k) + (z:ℝ)^k * Real.exp 3) := by
  have h := rough_class_error hz hq hr L U k
  have hd := active_density z q hq hbound
  let N : ℝ := (U-L : ℕ)
  let V : ℝ := ∏ p ∈ activePrimes z q, (1-1/(p:ℝ))
  change normalizer z / q * V = 1 / q.totient at hd
  have eq : N/q.totient = normalizer z * (N/q*V) := by
    calc
      N/q.totient = N * (1/q.totient) := by ring
      _ = N * (normalizer z / q * V) := by rw [hd]
      _ = _ := by ring
  rw [class_weight_eq_count]
  change |normalizer z * roughClassCount z q r L U - N/q.totient| ≤ _
  rw [eq, ← mul_sub, abs_mul, abs_of_nonneg (normalizer_nonneg z)]
  exact mul_le_mul_of_nonneg_left h (normalizer_nonneg z)

theorem smooth_class_error_zmod {z q : ℕ} [NeZero q] (hz : 1 ≤ z) (hbound : q.primeFactors ⊆ primes z) (r : ZMod q) (L U k : ℕ) :
    |(∑ n ∈ (Ioc L U).filter (fun n : ℕ => (n : ZMod q) = r), weight z n) -
      (if IsUnit r then ((U-L : ℕ):ℝ)/q.totient else 0)| ≤ normalizer z *
      (2*(((U-L : ℕ):ℝ)/q)*(((z:ℝ)+1)^6/(2:ℝ)^k) + (z:ℝ)^k * Real.exp 3) := by
  have hi : IsUnit r ↔ r.val.Coprime q := by
    simpa only [ZMod.natCast_zmod_val] using ZMod.isUnit_iff_coprime r.val q
  have heq : (Ioc L U).filter (fun n : ℕ => (n : ZMod q) = r) =
      (Ioc L U).filter (fun n : ℕ => n ≡ r.val [MOD q]) := by
    apply Finset.filter_congr
    intro n _
    simpa only [ZMod.natCast_zmod_val] using ZMod.natCast_eq_natCast_iff n r.val q
  rw [heq]
  by_cases hr : IsUnit r
  · rw [ite_eq_left hr]
    exact smooth_unit_class_error (NeZero.pos q) hz hbound (hi.mp hr) L U k
  · have zero : (∑ n ∈ (Ioc L U).filter (fun n : ℕ => n ≡ r.val [MOD q]), weight z n) = 0 := by
      apply sum_eq_zero
      intro n hn
      apply PairProgressions.wheel_zero_of_smooth_nonunit _ (mt hi.mpr hr) (mem_filter.mp hn).2
      intro p hp hdiv
      have hmem := hbound (Nat.mem_primeFactors.mpr ⟨hp,hdiv,NeZero.ne q⟩)
      exact (mem_Icc.mp (mem_filter.mp hmem).1).2
    rw [ite_eq_right hr, zero]
    simp only [sub_self, abs_zero]
    exact mul_nonneg (normalizer_nonneg z) (by positivity)

end PrimeHalfGap.Wheel.Rough
end

/- SmallPeriodicWindows.  -/
section
open Finset
open PrimeHalfGap.PhaseTransfer
namespace PrimeHalfGap.SmallInput

theorem smooth_lambda_subinterval : ∃ C K : ℝ, 0<C ∧ 0 ≤ K ∧
    ∀ (H z k q l u : ℕ) [NeZero q] (g : ZMod q → ℂ), 2 ≤ H → q ≤ H → 1 ≤ z → q.primeFactors ⊆ Wheel.primes z →
      H ≤ l → l ≤ u → u ≤ 2*H → (∀ r, ‖g r‖ ≤ 1) →
      ‖∑ n ∈ Ioc l u, g (n:ZMod q)*((lambdaWeight n - Wheel.weight z n:ℝ):ℂ)‖ ≤
        K*Real.sqrt (2*H) + q*(primeBound C q (2*H)+roughBound z q H k) := by
  obtain ⟨C,hC,prime⟩ := prime_class_estimate
  obtain ⟨K,hK,powError⟩ := HalfGapFour.SmallPrimePowers.discrepancy_mass
  refine ⟨C,K,hC,hK,?_⟩
  intro H z k q l u _ g hH hq hz hqz hHl hlu huH hg
  let D := Ioc l u
  let a (n : ℕ) := g (n:ZMod q)*((lambdaWeight n - PrimeHalfGap.weight n:ℝ):ℂ)
  let b (n : ℕ) := g (n:ZMod q)*((PrimeHalfGap.weight n - Wheel.weight z n:ℝ):ℂ)
  have hpr : primeBound C q u ≤ primeBound C q (2*H) := by
    have hqa : (1:ℝ) ≤ q := by exact_mod_cast (NeZero.pos q)
    have hu : (2:ℝ) ≤ u := by exact_mod_cast (show 2 ≤ u by omega)
    have hlog := Real.log_nonneg (show (1:ℝ) ≤ 2*q*u by nlinarith)
    unfold primeBound
    gcongr
  have hro : roughBound z q (u-l) k ≤ roughBound z q H k := by
    unfold roughBound
    have h := Wheel.Rough.normalizer_nonneg z
    have hlen : u-l ≤ H := by omega
    gcongr
  have hmain : ‖∑ n ∈ D,b n‖ ≤ q*(primeBound C q (2*H)+roughBound z q H k) := by
    apply periodic_from_classes (fun n => PrimeHalfGap.weight n-Wheel.weight z n) g hg
    intro r
    have p := prime q l u r (by omega) (by omega) hlu
    have w := Wheel.Rough.smooth_class_error_zmod hz hqz r l u k
    rw [sum_sub_distrib]
    let m : ℝ := if IsUnit r then ((u-l:ℕ):ℝ)/q.totient else 0
    exact (abs_sub_le _ m _).trans (add_le_add (p.trans hpr) ((abs_sub_comm m _).le.trans (w.trans hro)))
  have hpow : ‖∑ n ∈ D,a n‖ ≤ K*Real.sqrt (2*H) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ n ∈ D, |lambdaWeight n - PrimeHalfGap.weight n| := by
        apply sum_le_sum
        intro n _
        dsimp only [a]
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        simpa using mul_le_mul_of_nonneg_right (hg (n:ZMod q)) (abs_nonneg (lambdaWeight n-PrimeHalfGap.weight n))
      _ ≤ ∑ n ∈ Ioc H (2*H), |lambdaWeight n - PrimeHalfGap.weight n| := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro n hn; have h := mem_Ioc.mp hn; apply mem_Ioc.mpr; omega
        · intro n _ _; exact abs_nonneg _
      _ ≤ _ := powError H
  have eq : (∑ n ∈ Ioc l u, g (n:ZMod q)*((lambdaWeight n-Wheel.weight z n:ℝ):ℂ)) =
      (∑ n ∈ D,a n) + ∑ n ∈ D,b n := by
    rw [← sum_add_distrib]; apply sum_congr rfl
    intro n _; simp only [a,b,Complex.ofReal_sub]; ring
  rw [eq]
  exact (norm_add_le _ _).trans (add_le_add hpow hmain)

theorem periodic_lambda_subinterval : ∃ C K : ℝ, 0<C ∧ 0 ≤ K ∧
    ∀ (H z k q l u : ℕ) [NeZero q] (g : ZMod q → ℂ), 2 ≤ H → q ≤ H → q ≤ z →
      H ≤ l → l ≤ u → u ≤ 2*H → (∀ r, ‖g r‖ ≤ 1) →
      ‖∑ n ∈ Ioc l u, g (n:ZMod q)*((lambdaWeight n - Wheel.weight z n:ℝ):ℂ)‖ ≤
        K*Real.sqrt (2*H) + q*(primeBound C q (2*H)+roughBound z q H k) := by
  obtain ⟨C,K,hC,hK,bound⟩ := smooth_lambda_subinterval
  refine ⟨C,K,hC,hK,?_⟩
  intro H z k q l u _ g hH hq hqz
  apply bound H z k q l u g hH hq (le_trans (NeZero.pos q) hqz)
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pp.two_le,(Nat.le_of_mem_primeFactors hp).trans hqz⟩,pp⟩

end PrimeHalfGap.SmallInput
end

/- SmallPeriodicScalar.  -/
section
namespace PrimeHalfGap.SmallInput

theorem periodic_loss_algebra (A : ℕ) {K C L q c D H Y J τ : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hD : 0 ≤ D) (hτ : 0 ≤ τ)
    (hL : 1 ≤ L) (hq : 0 < q) (hqL : q ≤ L^192) (hc : 0 ≤ c) (hcL : c ≤ L)
    (hH : 0 < H) (hY : 0 ≤ Y) (hJ : 0 ≤ J) (hJL : J ≤ 5*L) :
    L^A*(K*(2*Y) + q*(C*(2*Y)*J^2 + c*(2*(H/q)*τ + D*Real.exp 3)))/H ≤
      (2*K+50*C)*(L^(A+194)*Y/H) + 2*(τ*L^(A+1)) +
        Real.exp 3*(D*L^(A+193)/H) := by
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hpow : 1 ≤ L^194 := one_le_pow₀ hL
  have hα : 0 ≤ L^A := pow_nonneg hL₀ A
  have hJ' := pow_le_pow_left₀ hJ hJL 2
  have hqJ : q*J^2 ≤ 25*L^194 := by
    calc
      _ ≤ L^192 * (5*L)^2 := mul_le_mul hqL hJ' (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hqc : q*c ≤ L^193 := by
    calc
      _ ≤ L^192 * L := mul_le_mul hqL hcL hc (by positivity)
      _ = _ := by ring
  have bK : 2*K*Y ≤ (2*K*Y)*L^194 := le_mul_of_one_le_right (by positivity) hpow
  have bC := mul_le_mul_of_nonneg_left hqJ (show 0 ≤ 2*C*Y by positivity)
  have bτ := mul_le_mul_of_nonneg_left hcL (show 0 ≤ 2*H*τ by positivity)
  have bD := mul_le_mul_of_nonneg_left hqc (show 0 ≤ D*Real.exp 3 by positivity)
  have mid : K*(2*Y) + q*(C*(2*Y)*J^2+c*(2*(H/q)*τ+D*Real.exp 3)) ≤
      (2*K+50*C)*L^194*Y + 2*H*τ*L + D*Real.exp 3*L^193 := by
    have he : q*(c*(2*(H/q)*τ)) = (2*H*τ)*c := by field_simp
    linear_combination bK + bC + bτ + bD + he
  calc
    _ ≤ L^A*((2*K+50*C)*L^194*Y + 2*H*τ*L + D*Real.exp 3*L^193)/H :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left mid hα) hH.le
    _ = _ := by
      rw [pow_add,pow_add,pow_add]
      field_simp

end PrimeHalfGap.SmallInput
end

/- SmallPeriodicRate.  -/
section
open Finset Filter
open scoped Topology
namespace PrimeHalfGap.SmallInput
open PhaseTransfer MovingScale

set_option maxRecDepth 4096 in
theorem periodicEnvelope_saving (C K : ℝ) (hC : 0<C) (hK : 0≤K) (A : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (q : ℕ) [NeZero q], q ≤ cutoff 192 X →
      (Real.log (X:ℝ))^A *
        (K*Real.sqrt (2*(width X:ℝ)) + q*(primeBound C q (2*width X) +
          roughBound (cutoff 192 X) q (width X) (depth X))) / (width X:ℝ) ≤ ε := by
  let U (X:ℕ) := (2*K+50*C) * ((Real.log (X:ℝ))^(A+194)*(X:ℝ)^(1/2:ℝ)/(width X:ℝ)) +
    2*((((cutoff 192 X:ℝ)+1)^6/(2:ℝ)^depth X)*(Real.log X)^(A+1)) +
    Real.exp 3 * ((divisorBudget 192 X:ℝ)*(Real.log (X:ℝ))^(A+193)/(width X:ℝ))
  have ulim : Tendsto U atTop (𝓝 0) := by
    have h1 := divisor_power_over_width 192 0 (A+194) (by norm_num : (1/2:ℝ)<11/20)
    have h3 := divisor_power_over_width 192 1 (A+193) (by norm_num : (0:ℝ)<11/20)
    simpa only [pow_zero,one_mul,pow_one,Real.rpow_zero,mul_one,mul_zero,add_zero] using
      (((h1.const_mul (2*K+50*C)).add ((polylog_tail_tendsto_zero 192 (A+1)).const_mul 2)).add
        (h3.const_mul (Real.exp 3)))
  filter_upwards [pair_rate_local_bounds, divisor_cutoff_fits_width 192 192,
    (tendsto_order.mp ulim).2 ε hε, Wheel.width_tendsto_atTop.eventually_ge_atTop 2,
    eventually_ge_atTop (4:ℕ)] with X hloc hfit hsmall hH hX
  intro q _ hqz
  let H := width X
  let L := Real.log (X:ℝ)
  let z := cutoff 192 X
  let D : ℝ := divisorBudget 192 X
  let τ := ((z:ℝ)+1)^6/(2:ℝ)^depth X
  let c := Wheel.normalizer z
  obtain ⟨hL,_,hd,hc,hc',_,_⟩ := hloc
  have hzH : z ≤ H := by simpa using hfit 1 hd
  have hqH := hqz.trans hzH
  have hHX : H ≤ X := width_le (by omega)
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have hHr : 0 < (H:ℝ) := by exact_mod_cast (show 0<H by dsimp [H]; omega)
  have hqr : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hqL : (q:ℝ) ≤ L^192 := (Nat.cast_le.mpr hqz).trans (Nat.floor_le (by positivity))
  have hroot : Real.sqrt (2*(H:ℝ)) ≤ 2*((X:ℝ)^(1/2:ℝ)) := by
    rw [← Real.sqrt_eq_rpow]
    calc
      _ ≤ Real.sqrt (4*(X:ℝ)) := Real.sqrt_le_sqrt (by linarith only [(show (H:ℝ) ≤ X by exact_mod_cast hHX),hx.le])
      _ = _ := by rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4),show Real.sqrt 4=2 by norm_num]
  let J := 1+Real.log (4*(q:ℝ)*H)
  have hJ0 : 0 ≤ J := by
    have harg : 1 ≤ 4*(q:ℝ)*H := by exact_mod_cast (show 1 ≤ 4*q*H by
      have := NeZero.pos q; have hh : 0<H := Nat.cast_pos.mp hHr; exact Nat.succ_le_of_lt (by positivity))
    dsimp [J]
    linarith [Real.log_nonneg harg]
  have hJL : J ≤ 5*L := by
    have harg : 4*(q:ℝ)*H ≤ 4*(X:ℝ)^2 := by
      rw [sq,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul (Nat.cast_le.mpr (hqH.trans hHX)) (Nat.cast_le.mpr hHX) (by positivity) hx.le
    have hl := Real.log_le_log (by positivity : 0<4*(q:ℝ)*H) harg
    rw [Real.log_mul (by norm_num : (4:ℝ) ≠ 0) (by positivity), Real.log_pow] at hl
    have hl4 : Real.log 4 ≤ L := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
    dsimp only [J,L] at *
    push_cast at hl
    linarith
  have fin : K*Real.sqrt (2*(H:ℝ))+q*(primeBound C q (2*H)+roughBound z q H (depth X)) ≤
      K*(2*((X:ℝ)^(1/2:ℝ))) + q*(C*(2*((X:ℝ)^(1/2:ℝ)))*J^2 +
        c*(2*((H:ℝ)/q)*τ+D*Real.exp 3)) := by
    simp only [primeBound, roughBound,Nat.cast_mul,Nat.cast_ofNat]
    have hinner : 2*(q:ℝ)*(2*H) = 4*q*H := by ring
    rw [hinner]
    change K*Real.sqrt (2*(H:ℝ)) + q*(C*Real.sqrt (2*(H:ℝ))*J^2 +
      c*(2*((H:ℝ)/q)*τ+(z:ℝ)^depth X*Real.exp 3)) ≤ _
    have hdD : (z:ℝ)^depth X = D := by simp [D,z,divisorBudget]
    rw [hdD]
    exact add_le_add (mul_le_mul_of_nonneg_left hroot hK) (mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hroot hC.le) (sq_nonneg J)) _) (Nat.cast_nonneg q))
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left fin
    (by positivity : 0 ≤ L^A)) hHr.le).trans (le_trans ?_ hsmall.le)
  change L^A*(K*(2*((X:ℝ)^(1/2:ℝ))) + q*(C*(2*((X:ℝ)^(1/2:ℝ)))*J^2 +
    c*(2*((H:ℝ)/q)*τ+D*Real.exp 3)))/(H:ℝ) ≤ U X
  exact periodic_loss_algebra A hK hC.le (by dsimp [D]; positivity) (by dsimp [τ]; positivity) hL hqr hqL hc hc' hHr (by positivity) hJ0 hJL

set_option maxRecDepth 4096 in
theorem small_periodic_arbitrary_log_saving (A : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (q : ℕ) [NeZero q], q ≤ cutoff 192 X →
      ∀ g : ZMod q → ℂ, (∀ r, ‖g r‖ ≤ 1) →
        (Real.log (X:ℝ))^A *
          ‖∑ n ∈ Ioc (width X) (2*width X), g (n:ZMod q) *
            ((lambdaWeight n - Wheel.weight (cutoff 192 X) n : ℝ):ℂ)‖ /
          (width X:ℝ) ≤ ε := by
  obtain ⟨C,K,hC,hK,hfin⟩ := periodic_lambda_estimate
  filter_upwards [periodicEnvelope_saving C K hC hK A hε, pair_rate_local_bounds,
    divisor_cutoff_fits_width 192 192, Wheel.width_tendsto_atTop.eventually_ge_atTop 2]
    with X hen hloc hfit hwidth
  intro q _ hqz g hg
  have hD := hloc.2.2.1
  have hzH : cutoff 192 X ≤ width X := by simpa using hfit 1 hD
  have h := hfin (width X) (cutoff 192 X) (depth X) q g hwidth (hqz.trans hzH) hqz hg
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity))
    (Nat.cast_nonneg _)).trans (hen q hqz)

end PrimeHalfGap.SmallInput
end

/- SmallPeriodicVariation.  -/
section
open Finset Filter
open PrimeHalfGap.PhaseTransfer PrimeHalfGap.MovingScale
namespace PrimeHalfGap.SmallInput

noncomputable def windowVariation (v : ℕ → ℂ) (l h : ℕ) : ℝ :=
  ∑ i ∈ range (h-1), ‖v (l+i+2)-v (l+i+1)‖

private theorem shift_Ioc (k l : ℕ) (f : ℕ → ℂ) :
    (∑ i ∈ Ioc l (l+k), f i) = ∑ j ∈ range k, f (l+j+1) := by
  induction k with
  | zero => simp [Finset.Ioc_eq_empty_of_le (le_refl l)]
  | succ k ih =>
    rw [Nat.add_succ,sum_Ioc_succ_top (by omega : l ≤ l+k),sum_range_succ,ih]

theorem abel_modulation (v f : ℕ → ℂ) (l h : ℕ) {E : ℝ}
    (hv : ∀ i, ‖v i‖ ≤ 1)
    (hf : ∀ k ≤ h, ‖∑ n ∈ Ioc l (l+k), f n‖ ≤ E) :
    ‖∑ n ∈ Ioc l (l+h), v n * f n‖ ≤ E*(1+windowVariation v l h) := by
  let V (i : ℕ) := v (l+i+1)
  let F (i : ℕ) := f (l+i+1)
  have pref (k : ℕ) (hk : k ≤ h) : ‖∑ i ∈ range k, F i‖ ≤ E := by
    simpa only [shift_Ioc,F] using hf k hk
  rw [shift_Ioc]
  change ‖∑ i ∈ range h, V i*F i‖ ≤ _
  have byParts : (∑ i ∈ range h, V i*F i) = V (h-1)*(∑ j ∈ range h,F j) -
      ∑ i ∈ range (h-1), (V (i+1)-V i)*∑ j ∈ range (i+1),F j := sum_range_by_parts V F h
  rw [byParts]
  apply (norm_sub_le _ _).trans
  have first : ‖V (h-1)*(∑ j ∈ range h,F j)‖ ≤ E := by
    rw [norm_mul]
    exact (mul_le_mul (hv _) (pref h le_rfl) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have second : ‖∑ i ∈ range (h-1), (V (i+1)-V i)*∑ j ∈ range (i+1),F j‖ ≤
      windowVariation v l h*E := by
    apply (norm_sum_le _ _).trans
    rw [windowVariation,sum_mul]
    apply sum_le_sum
    intro i hi
    have hik : i+1 ≤ h := by have := mem_range.mp hi; omega
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (pref (i+1) hik) (norm_nonneg _)
  exact (add_le_add first second).trans_eq (by ring)

theorem lambda_modulated_subinterval : ∃ C K : ℝ, 0<C ∧ 0≤K ∧
    ∀ (H z k q l h : ℕ) [NeZero q] (g : ZMod q → ℂ) (v : ℕ → ℂ),
      2≤H → q≤H → q≤z → H≤l → l+h≤2*H → (∀ r, ‖g r‖≤1) → (∀ n, ‖v n‖≤1) →
      ‖∑ n ∈ Ioc l (l+h), v n*(g (n:ZMod q)*((lambdaWeight n-Wheel.weight z n:ℝ):ℂ))‖ ≤
        (K*Real.sqrt (2*H) + q*(primeBound C q (2*H)+roughBound z q H k)) *
        (1+windowVariation v l h) := by
  obtain ⟨C,K,hC,hK,bound⟩ := periodic_lambda_subinterval
  refine ⟨C,K,hC,hK,?_⟩
  intro H z k q l h _ g v hH hq hz hHl hEnd hg hv
  apply abel_modulation v _ l h hv
  intro j hj
  exact bound H z k q l (l+j) g hH hq hz hHl (by omega) (by omega) hg

theorem polylog_pieces_lambda_saving (A B D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, let H := width X; let L := Real.log (X:ℝ); let z := cutoff 192 X
      ∀ (m : ℕ), (m:ℝ) ≤ L^B →
      ∀ (q l h : Fin m → ℕ) (g : (i : Fin m) → ZMod (q i) → ℂ) (v : Fin m → ℕ → ℂ),
        (∀ i, 0 < q i ∧ q i ≤ z) → (∀ i, H ≤ l i ∧ l i+h i ≤ 2*H) →
        (∀ i r, ‖g i r‖ ≤ 1) → (∀ i n, ‖v i n‖ ≤ 1) →
        (∀ i, 1 + windowVariation (v i) (l i) (h i) ≤ L^D) →
        L^A*(∑ i : Fin m, ‖∑ n ∈ Ioc (l i) (l i+h i),
          v i n*(g i (n:ZMod (q i))*((lambdaWeight n-Wheel.weight z n:ℝ):ℂ))‖)/(H:ℝ) ≤ ε := by
  obtain ⟨C,K,hC,hK,bound⟩ := lambda_modulated_subinterval
  have rate := periodicEnvelope_saving C K hC hK (A+B+D) hε
  filter_upwards [rate, pair_rate_local_bounds, divisor_cutoff_fits_width 192 192,
    Wheel.width_tendsto_atTop.eventually_ge_atTop 2] with X hrate hloc hfit hH
  intro H L z m hm q l h g v hq hgeo hg hv hvar
  have hL : 1 ≤ L := hloc.1
  have hHp : 0 < (H:ℝ) := by exact_mod_cast (show 0<H by dsimp [H]; omega)
  have hpB : 0 < L^B := pow_pos (by linarith) B
  have hcard : z ≤ H := by simpa using hfit 1 hloc.2.2.1
  let F (i : Fin m) := ‖∑ n ∈ Ioc (l i) (l i+h i),
    v i n*(g i (n:ZMod (q i))*((lambdaWeight n-Wheel.weight z n:ℝ):ℂ))‖
  have each (i : Fin m) : L^A * F i / H ≤ ε/L^B := by
    let : NeZero (q i) := ⟨(hq i).1.ne'⟩
    let E : ℝ := K*Real.sqrt (2*H)+q i*(primeBound C (q i) (2*H)+roughBound z (q i) H (depth X))
    have e0 : 0 ≤ E := by
      dsimp [E,primeBound,roughBound]
      positivity [Wheel.Rough.normalizer_nonneg z]
    have hr : L^(A+B+D)*E/H ≤ ε := hrate (q i) (hq i).2
    have hi : F i ≤ E*L^D := (bound H z (depth X) (q i) (l i) (h i) (g i) (v i)
      hH ((hq i).2.trans hcard) (hq i).2 (hgeo i).1 (hgeo i).2 (hg i) (hv i)).trans
      (mul_le_mul_of_nonneg_left (hvar i) e0)
    apply (le_div_iff₀ hpB).2
    calc
      _ ≤ L^A * (E*L^D) / H * L^B := by gcongr
      _ = L^(A+B+D)*E/H := by simp only [pow_add]; ring
      _ ≤ ε := hr
  change L^A*(∑ i : Fin m, F i)/H ≤ ε
  calc
    _ = ∑ i : Fin m, (L^A*F i/H) := by rw [← sum_div, ← mul_sum]
    _ ≤ ∑ _i : Fin m, ε/L^B := sum_le_sum (fun i _ => each i)
    _ = m*(ε/L^B) := by simp [nsmul_eq_mul]
    _ ≤ L^B*(ε/L^B) := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = ε := by field_simp

end PrimeHalfGap.SmallInput
end

/- HuaRationalGeometry.  -/
section
open Finset
namespace PrimeHalfGap.Hua
open Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares

private theorem denominator_range {Q r b : ℕ} (h : (r,b) ∈ majorIndex Q) : 1 ≤ r ∧ r ≤ Q := by
  rcases mem_biUnion.mp h with ⟨s,hs,hrb⟩
  rcases mem_image.mp hrb with ⟨c,hc,e⟩
  cases e
  exact mem_Icc.mp hs

theorem rational_mem_minorSet {Q N q a : ℕ}
    (haq : a < q) (hc : a.Coprime q) (hq : Q < q) (hw : q*Q^2 < N) :
    (a:ℝ)/q ∈ minorSet Q N := by
  have qq : 0 < (q:ℝ) := Nat.cast_pos.mpr (by omega)
  have NN : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hwidth : q*Q < N := by
    exact (Nat.mul_le_mul_left q (by nlinarith only [Nat.zero_le ((Q-1)^2)] : Q≤Q^2)).trans_lt hw
  constructor
  · constructor
    · exact (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg Q)) NN.le).trans (by positivity)
    · have hstep : (a:ℝ)+1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt haq
      have hqN : (q:ℝ)*Q < N := by exact_mod_cast hwidth
      have hh := mul_le_mul_of_nonneg_right hstep NN.le
      field_simp
      nlinarith only [hh,hqN]
  · intro hm
    rcases Set.mem_iUnion.mp hm with ⟨⟨r,b⟩,hrb⟩
    rcases Set.mem_iUnion.mp hrb with ⟨hidx,harc⟩
    obtain ⟨hr,hrQ⟩ := denominator_range hidx
    have rr : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
    have hd : a*r ≠ b*q := by
      intro he
      have hqdiv : q ∣ a*r := he ▸ dvd_mul_left _ _
      exact (not_le_of_gt (hrQ.trans_lt hq)) (Nat.le_of_dvd hr (hc.symm.dvd_of_dvd_mul_left hqdiv))
    have hQRq : Q*q*r < N := by
      calc
        Q*q*r ≤ Q*q*Q := Nat.mul_le_mul_left _ hrQ
        _ = q*Q^2 := by ring
        _ < N := hw
    have hsmall : (Q:ℝ)*q*r < N := by exact_mod_cast hQRq
    obtain ⟨hlo,hhi⟩ := harc
    change (b:ℝ)/r-Q/N ≤ (a:ℝ)/q at hlo
    change (a:ℝ)/q ≤ b/r+Q/N at hhi
    field_simp at hlo hhi
    rcases lt_or_gt_of_ne hd with h | h
    · have h₁ : (a:ℝ)*r+1 ≤ b*q := by exact_mod_cast Nat.succ_le_of_lt h
      nlinarith only [mul_le_mul_of_nonneg_right h₁ NN.le,hsmall,hlo]
    · have h₁ : (b:ℝ)*q+1 ≤ a*r := by exact_mod_cast Nat.succ_le_of_lt h
      nlinarith only [mul_le_mul_of_nonneg_right h₁ NN.le,hsmall,hhi]

theorem rational_mem_hua_square {P q a : ℕ} (haq : a < q) (hc : a.Coprime q)
    (hq : ⌊(P:ℝ)^((1:ℝ)/32)⌋₊ < q)
    (hw : q*⌊(P:ℝ)^((1:ℝ)/32)⌋₊^2 < P^2) :
    (a:ℝ)/q ∈ minorSet ⌊(P:ℝ)^((1:ℝ)/32)⌋₊ (P^2) :=
  rational_mem_minorSet haq hc hq hw

end PrimeHalfGap.Hua
end

/- HuaDyadicGeometry.  -/
section
open Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares
namespace PrimeHalfGap.Hua

theorem rational_mem_dyadic {H P q a : ℕ} (hH : 2 < H) (hP : H≤P) (hP' : P≤2*H)
    (hq : (H:ℝ)^((1:ℝ)/16) ≤ q) (hq' : q≤H) (haq : a<q) (hc : a.Coprime q) :
    (a:ℝ)/q ∈ minorSet ⌊(P:ℝ)^((1:ℝ)/32)⌋₊ (P^2) := by
  let Q := ⌊(P:ℝ)^((1:ℝ)/32)⌋₊
  have hHr : (2:ℝ) < H := by exact_mod_cast hH
  have hPr : (1:ℝ) < P := by exact_mod_cast (show 1<P by omega)
  have hqr : (q:ℝ) ≤ P := by exact_mod_cast hq'.trans hP
  have hflt : (Q:ℝ) ≤ (P:ℝ)^((1:ℝ)/32) := Nat.floor_le (by positivity)
  have r32 : 0<(1:ℝ)/32 := by norm_num
  have hbig : (P:ℝ) < (H:ℝ)^2 := by
    have hh : (P:ℝ) ≤ 2*H := by exact_mod_cast hP'
    nlinarith only [hh,mul_pos (sub_pos.mpr hHr) (show (0:ℝ)<H by linarith)]
  have htop : (P:ℝ)^((1:ℝ)/32) < (H:ℝ)^((1:ℝ)/16) := calc
    _ < ((H:ℝ)^2)^((1:ℝ)/32) := Real.rpow_lt_rpow (by positivity) hbig r32
    _ = _ := by rw [← Real.rpow_natCast (H:ℝ) 2, ← Real.rpow_mul (by positivity)]; norm_num
  have hsec : (Q:ℝ)^2 < P := calc
    _ ≤ ((P:ℝ)^((1:ℝ)/32))^2 := pow_le_pow_left₀ (by positivity) hflt _
    _ = (P:ℝ)^((1:ℝ)/16) := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
    _ < (P:ℝ)^((1:ℝ)) := Real.rpow_lt_rpow_of_exponent_lt hPr (by norm_num)
    _ = _ := Real.rpow_one _
  apply rational_mem_hua_square haq hc
  · exact_mod_cast (hflt.trans_lt htop).trans_le hq
  · have h2 : (q:ℝ)*(Q:ℝ)^2 < (P:ℝ)^2 := calc
      _ ≤ (P:ℝ)*(Q:ℝ)^2 := mul_le_mul_of_nonneg_right hqr (sq_nonneg _)
      _ < (P:ℝ)*P := mul_lt_mul_of_pos_left hsec (by linarith)
      _ = _ := by ring
    exact_mod_cast h2

end PrimeHalfGap.Hua
end
