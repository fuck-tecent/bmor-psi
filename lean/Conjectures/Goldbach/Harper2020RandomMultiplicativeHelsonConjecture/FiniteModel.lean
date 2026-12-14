import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart003
import Mathlib
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.UniformOn
import Mathlib.Tactic


section HarperFinite0
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace HarperBridge

abbrev Ω := ℕ → Bool
noncomputable abbrev coin : Measure Bool := uniformOn Set.univ
noncomputable abbrev μ : Measure Ω := Measure.infinitePi (fun _ : ℕ => coin)
def sign (b : Bool) : ℂ := if b then 1 else -1
def X (p : ℕ) (ω : Ω) : ℂ := sign (ω p)

theorem measurableX (p : ℕ) : Measurable (X p) :=
  ((Measurable.of_discrete : Measurable sign)).comp (measurable_pi_apply p)

theorem indepX : iIndepFun (fun p : Nat.Primes => X (p : ℕ)) μ := by
  have h : iIndepFun X μ := iIndepFun_infinitePi (P := fun _ : ℕ => coin) (X := fun _ => sign)
    (fun _ => Measurable.of_discrete)
  exact iIndepFun.precomp (g := (Subtype.val : Nat.Primes → ℕ)) Subtype.val_injective h

private theorem coin_single (b : Bool) : coin {b} = (2:ℝ≥0∞)⁻¹ := by
  rw [coin,uniformOn_univ]; simp

theorem lawX (p : ℕ) : HasLaw (X p)
    ((2:ℝ≥0∞)⁻¹ • (Measure.dirac 1 + Measure.dirac (-1))) μ := by
  have hc : coin = (2:ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false) := by
    apply Measure.ext_of_singleton
    intro b
    rw [coin_single]; cases b <;> simp
  have hm : coin.map sign = (2:ℝ≥0∞)⁻¹ • (Measure.dirac 1 + Measure.dirac (-1)) := by
    rw [hc, Measure.map_smul, Measure.map_add _ _ (Measurable.of_discrete : Measurable sign),
      Measure.map_dirac' (Measurable.of_discrete : Measurable sign), Measure.map_dirac' (Measurable.of_discrete : Measurable sign)]
    · rfl
    · exact (Measurable.of_discrete : Measurable sign).aemeasurable
  refine ⟨(measurableX p).aemeasurable, ?_⟩
  change μ.map (sign ∘ Function.eval p) = _
  rw [← Measure.map_map ((Measurable.of_discrete : Measurable sign)) (measurable_pi_apply p),
    Measure.infinitePi_map_eval, hm]

def primes (N : ℕ) := (Finset.Icc 2 N).filter Nat.Prime

noncomputable def summand (ω : Ω) (n : ℕ) : ℂ :=
  if Squarefree n then ∏ p ∈ n.primeFactors, X p ω else 0

noncomputable def cost (N : ℕ) (eps : ↥(primes N) → Bool) : ℝ := by
  classical
  let P := primes N
  exact |∑ n ∈ (Finset.Icc 1 N).filter (fun n => ∀ p ∈ P, ¬ p^2 ∣ n),
    ∏ p ∈ P.attach.filter (fun p => p.val ∣ n), (if eps p then (1:ℝ) else -1)|

private theorem sf_iff (N n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
    Squarefree n ↔ ∀ p ∈ primes N, ¬ p^2 ∣ n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  constructor
  · intro h p hp; simpa [pow_two] using h p (Finset.mem_filter.mp hp).2
  · intro h p hp hd
    have hpn : p ∣ n := (dvd_mul_right p p).trans hd
    have hm : p ∈ primes N := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hp.two_le,(Nat.le_of_dvd (Finset.mem_Icc.mp hn).1 hpn).trans (Finset.mem_Icc.mp hn).2⟩,hp⟩
    exact h p hm (by simpa [pow_two] using hd)

private theorem factors (N n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
    (primes N).filter (· ∣ n) = n.primeFactors := by
  ext p
  simp only [primes,Finset.mem_filter,Finset.mem_Icc,Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨_,hp⟩,hd⟩; exact ⟨hp,hd,by have := (Finset.mem_Icc.mp hn).1; omega⟩
  · rintro ⟨hp,hd,_⟩; exact ⟨⟨⟨hp.two_le,(Nat.le_of_dvd (Finset.mem_Icc.mp hn).1 hd).trans (Finset.mem_Icc.mp hn).2⟩,hp⟩,hd⟩

private theorem sum_eq (N : ℕ) (ω : Ω) :
    ‖∑ n ∈ Finset.Icc 1 N, summand ω n‖ = cost N ((primes N).restrict ω) := by
  classical
  let P := primes N
  let sg : ℕ → ℝ := fun i => if ω i then 1 else -1
  have hprod (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      (∏ p ∈ P.attach.filter (fun p : ↥P => p.val ∣ n), sg p.val) = ∏ p ∈ n.primeFactors, sg p := by
    rw [Finset.prod_filter, ← factors N n hn, Finset.prod_filter]
    exact Finset.prod_attach P (fun p : ℕ => if p ∣ n then sg p else 1)
  let A := (Finset.Icc 1 N).filter (fun n => ∀ p ∈ P, ¬ p^2 ∣ n)
  have hsum : (∑ n ∈ Finset.Icc 1 N, summand ω n) =
      ((∑ n ∈ A, ∏ p ∈ P.attach.filter (fun p : ↥P => p.val ∣ n), sg p.val : ℝ) : ℂ) := by
    push_cast
    dsimp only [A]; rw [Finset.sum_filter]; apply Finset.sum_congr rfl
    intro n hn
    by_cases h : Squarefree n
    · rw [ite_eq_left ((sf_iff N n hn).mp h), summand, ite_eq_left h, ← Complex.ofReal_prod]
      rw [hprod n hn, Complex.ofReal_prod]
      apply Finset.prod_congr rfl; intro i _; simp [X,sign,sg]; split <;> simp
    · rw [summand, ite_eq_right h, ite_eq_right (fun h' => h ((sf_iff N n hn).mpr h'))]
  rw [hsum,Complex.norm_real,Real.norm_eq_abs]; rfl

private theorem finite_expect {P : Finset ℕ} (F : (↥P → Bool) → ℝ) :
    (∫ ω, F (P.restrict ω) ∂μ) = (1 / (2:ℝ)^P.card) * ∑ e, F e := by
  classical
  rw [integral_restrict_infinitePi (fun _ : ℕ => coin) ((Measurable.of_discrete : Measurable F)).aestronglyMeasurable,
    integral_fintype Integrable.of_finite, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp [measureReal_def,Measure.pi_singleton,coin_single,div_eq_mul_inv]

theorem expected_norm (N : ℕ) :
    (∫ ω, ‖∑ n ∈ Finset.Icc 1 N, summand ω n‖ ∂μ) =
      (1 / (2:ℝ)^(primes N).card) * ∑ e, cost N e := by
  simp_rw [sum_eq]; exact finite_expect _

end HarperBridge
end HarperFinite0

section HarperFinite1
open MeasureTheory
namespace HarperBridge

noncomputable abbrev f (ω : Ω) : ArithmeticFunction ℂ := RMF.squarefreeExtension (fun p => X p ω)

theorem isRademacher : RMF.IsRademacherRMF f μ := by
  apply RMF.IsRademacherPrimeValues.isRademacherRMF
  exact ⟨fun p _ => measurableX p, indepX, fun p _ => lawX p⟩

theorem normalized_expect (N : ℕ) :
    (∫ ω, ‖RMF.normalisedSum f (N : ℝ) ω‖ ^ (2 * (1 / 2 : ℝ)) ∂μ) =
      ((1 / (2:ℝ)^(primes N).card) * ∑ e, cost N e) / Real.sqrt N := by
  have pointwise (ω : Ω) : ‖RMF.normalisedSum f (N:ℝ) ω‖ ^ (2 * (1 / 2 : ℝ)) =
      ‖∑ n ∈ Finset.Icc 1 N, summand ω n‖ / Real.sqrt N := by
    norm_num [RMF.normalisedSum,RMF.randomSum,norm_div, Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    rfl
  simp_rw [pointwise]
  rw [integral_div, expected_norm]

end HarperBridge
end HarperFinite1

section HarperFinite2
open MeasureTheory
namespace HarperBridge

private noncomputable def abstractCost (N : ℕ) (P : Finset ℕ) (eps : ↥P → Bool) : ℝ := by
  classical
  exact |∑ n ∈ (Finset.Icc 1 N).filter (fun n => ∀ p ∈ P, ¬ p^2 ∣ n),
    ∏ p ∈ P.attach.filter (fun p => p.val ∣ n), (if eps p then (1:ℝ) else -1)|

private noncomputable def oldAverage (N : ℕ) (P : Finset ℕ) : ℝ :=
  (1 / (2:ℝ)^P.card) * ∑ e, abstractCost N P e

private noncomputable def newAverage (N : ℕ) (P : Finset ℕ) : ℝ :=
  letI := Classical.propDecidable
  (1 / (2:ℝ)^P.card) * (∑ eps : (↥P → Bool),
    |∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ∀ p ∈ P, ¬(p ^ 2 ∣ n)),
       ∏ p ∈ P.attach.filter (fun p => (p.1 ∣ n)),
          (if eps p then (1 : ℝ) else (-1 : ℝ))|)

private theorem average_eq (N : ℕ) (P : Finset ℕ) : oldAverage N P = newAverage N P := by
  unfold oldAverage newAverage abstractCost
  congr 1
  apply Finset.sum_congr
  · ext; simp
  · intro e _
    congr 1
    apply Finset.sum_congr
    · ext; simp
    · intro n _
      apply Finset.prod_congr
      · ext; simp
      · intro p _
        by_cases h : e p = true <;> simp [h]

theorem normalized_expect_frozen (N : ℕ) : letI := Classical.propDecidable
    let P : Finset ℕ := (Finset.Icc 2 N).filter (fun p : ℕ => p.Prime)
    let avgL1 : ℝ := ((1 : ℝ) / ((2 : ℝ) ^ P.card)) *
      (∑ eps : (↥P → Bool),
        |∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ∀ p ∈ P, ¬(p ^ 2 ∣ n)),
          ∏ p ∈ P.attach.filter (fun p => (p.1 ∣ n)),
          (if eps p then (1 : ℝ) else (-1 : ℝ))|)
    (∫ ω, ‖RMF.normalisedSum f (N : ℝ) ω‖ ^ (2 * (1 / 2 : ℝ)) ∂μ) =
      avgL1 / Real.sqrt N := by
  dsimp only
  rw [normalized_expect]
  change oldAverage N (primes N) / _ = newAverage N _ / _
  rw [average_eq]
  congr 2
  unfold primes
  congr
end HarperBridge
end HarperFinite2

section HarperFinite3
namespace HarperBridge

theorem scale_half_moment {N : ℕ} (hN : 16 ≤ N) {A c C : ℝ}
    (hc : 0 < c) (hC : 0 < C)
    (hl : c * (1 + (1 - (1 / 2 : ℝ)) * Real.sqrt (Real.log (Real.log (N : ℝ)))) ^
        (-(1 / 2 : ℝ)) ≤ A / Real.sqrt N)
    (hu : A / Real.sqrt N ≤ C * (1 + (1 - (1 / 2 : ℝ)) *
        Real.sqrt (Real.log (Real.log (N : ℝ)))) ^ (-(1 / 2 : ℝ))) :
    (c / 2) * Real.sqrt N / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 4) ≤ A ∧
    A ≤ max (c / 2) (2 * C) * Real.sqrt N /
      (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 4) := by
  let L := Real.log (Real.log (N : ℝ))
  have hn : (16 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have hlog : Real.exp 1 ≤ Real.log N := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hn
    rw [hlog16] at h
    linarith [Real.log_two_gt_d9, Real.exp_one_lt_d9]
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hlog)).2 hlog
  let s := Real.sqrt L
  have hs : 1 ≤ s := by simpa [s] using Real.sqrt_le_sqrt hL
  let d := 1 + (1 - (1 / 2 : ℝ)) * s
  have hd : 0 < d := by dsimp [d]; linarith
  have hs0 : 0 < s := by linarith
  have hN0 : 0 < Real.sqrt N := Real.sqrt_pos.2 (by linarith)
  have hr : L ^ ((1 : ℝ) / 4) = Real.sqrt s := by
    dsimp only [s]
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith : 0 ≤ L)]
    norm_num
  have hsl : Real.sqrt d ≤ 2 * Real.sqrt s := by
    have hds : d ≤ 4 * s := by dsimp [d]; linarith
    nlinarith [Real.sq_sqrt hd.le, Real.sq_sqrt hs0.le, Real.sqrt_nonneg d,
      Real.sqrt_nonneg s]
  have hsu : Real.sqrt s ≤ 2 * Real.sqrt d := by
    have hsd : s ≤ 4 * d := by dsimp [d]; linarith
    nlinarith [Real.sq_sqrt hd.le, Real.sq_sqrt hs0.le, Real.sqrt_nonneg d,
      Real.sqrt_nonneg s]
  change c * d ^ (-(1 / 2 : ℝ)) ≤ A / Real.sqrt N at hl
  change A / Real.sqrt N ≤ C * d ^ (-(1 / 2 : ℝ)) at hu
  rw [Real.rpow_neg hd.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv] at hl hu
  change c / 2 * Real.sqrt N / L ^ ((1 : ℝ) / 4) ≤ A ∧
    A ≤ max (c / 2) (2 * C) * Real.sqrt N / L ^ ((1 : ℝ) / 4)
  rw [hr]
  have hsd0 : 0 < Real.sqrt d := Real.sqrt_pos.2 hd
  have hss0 : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
  constructor
  · have hsmall : (c / 2) / Real.sqrt s ≤ c / Real.sqrt d := by
      apply (div_le_div_iff₀ hss0 hsd0).2
      nlinarith [mul_le_mul_of_nonneg_left hsl hc.le]
    have h := (le_div_iff₀ hN0).1 (hsmall.trans hl)
    calc c / 2 * Real.sqrt N / Real.sqrt s = (c / 2 / Real.sqrt s) * Real.sqrt N := by ring
         _ ≤ A := h
  · have hlarge : C / Real.sqrt d ≤ (2*C) / Real.sqrt s := by
      apply (div_le_div_iff₀ hsd0 hss0).2
      nlinarith [mul_le_mul_of_nonneg_left hsu hC.le]
    have h := (div_le_iff₀ hN0).1 (hu.trans hlarge)
    calc A ≤ (2*C / Real.sqrt s) * Real.sqrt N := h
         _ = (2*C) * Real.sqrt N / Real.sqrt s := by ring
         _ ≤ _ := by gcongr; exact le_max_right _ _

end HarperBridge
end HarperFinite3

section HarperFinite4
open MeasureTheory RMF
namespace HarperBridge

noncomputable def frozenFirstMoment (N : ℕ) : ℝ :=
  letI := Classical.propDecidable
  let P : Finset ℕ := (Finset.Icc 2 N).filter (fun p : ℕ => p.Prime)
  let avgL1 : ℝ :=
    ((1 : ℝ) / ((2 : ℝ) ^ P.card)) *
      (∑ eps : (↥P → Bool),
     |∑ n ∈ (Finset.Icc 1 N).filter
         (fun n : ℕ => ∀ p ∈ P, ¬(p ^ 2 ∣ n)),
       ∏ p ∈ P.attach.filter (fun p => (p.1 ∣ n)),
         (if eps p then (1 : ℝ) else (-1 : ℝ))|)
  avgL1

theorem expect_frozenFirstMoment (N : ℕ) :
    (∫ ω, ‖RMF.normalisedSum f (N : ℝ) ω‖ ^ (2 * (1 / 2 : ℝ)) ∂μ) =
    frozenFirstMoment N / Real.sqrt N := normalized_expect_frozen N

theorem apply_full_harper (hharper :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω),
        IsRademacherRMF f μ →
        ∀ x q : ℝ, 3 ≤ x → 0 ≤ q → q ≤ 1 →
          c * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q)
              ≤ ∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ ∧
            (∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ)
              ≤ C * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q))
 :
∃ (c_low c_high : ℝ) (N₀ : ℕ),
  0 < c_low ∧ c_low ≤ c_high ∧ 16 ≤ N₀ ∧
  ∀ N : ℕ, N₀ ≤ N → c_low * Real.sqrt N / (Real.log (Real.log (N : ℝ))) ^ ((1:ℝ)/4) ≤ frozenFirstMoment N ∧
     frozenFirstMoment N ≤ c_high * Real.sqrt N / (Real.log (Real.log (N : ℝ))) ^ ((1:ℝ)/4) := by
  classical
  obtain ⟨c, C, hc, hC, hm⟩ := hharper
  refine ⟨c / 2, max (c / 2) (2*C), 16, by positivity, le_max_left _ _, le_rfl, ?_⟩
  intro N hN
  have hx : (3 : ℝ) ≤ N := by exact_mod_cast (show 3 ≤ N by omega)
  have hb := hm Ω f μ isRademacher (N : ℝ) (1 / 2) hx (by norm_num) (by norm_num)
  rw [expect_frozenFirstMoment N] at hb
  exact scale_half_moment hN hc hC hb.1 hb.2

end HarperBridge
end HarperFinite4

section HarperFinite5
open MeasureTheory RMF HarperBridge

theorem tested_full_harper_entry : (
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (f : Ω → ArithmeticFunction ℂ) (μ : Measure Ω),
        IsRademacherRMF f μ →
        ∀ x q : ℝ, 3 ≤ x → 0 ≤ q → q ≤ 1 →
          c * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q)
              ≤ ∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ ∧
            (∫ ω, ‖normalisedSum f x ω‖ ^ (2 * q) ∂μ)
              ≤ C * (1 + (1 - q) * Real.sqrt (Real.log (Real.log x))) ^ (-q))
 →
letI := Classical.propDecidable;
∃ (c_low c_high : ℝ) (N₀ : ℕ),
  0 < c_low ∧ c_low ≤ c_high ∧ 16 ≤ N₀ ∧
  ∀ N : ℕ, N₀ ≤ N →
    (let P : Finset ℕ := (Finset.Icc 2 N).filter (fun p : ℕ => p.Prime);
     let avgL1 : ℝ :=
       ((1 : ℝ) / ((2 : ℝ) ^ P.card)) *
         (∑ eps : (↥P → Bool),
           |∑ n ∈ (Finset.Icc 1 N).filter
               (fun n : ℕ => ∀ p ∈ P, ¬(p ^ 2 ∣ n)),
             ∏ p ∈ P.attach.filter (fun p => (p.1 ∣ n)),
               (if eps p then (1 : ℝ) else (-1 : ℝ))|);
     c_low * Real.sqrt (N : ℝ) /
         ((Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 4)) ≤ avgL1 ∧
     avgL1 ≤
       c_high * Real.sqrt (N : ℝ) /
         ((Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 4))) := by
  intro hharper
  exact HarperBridge.apply_full_harper hharper
end HarperFinite5
