import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.ComparisonHolder
import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.ModelLower
import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.ModelArcs
import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.WindowCoefficient

open Real Finset MeasureTheory Filter KcWPM KcSqrtLogReduction KcSqrtLogArcs
open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc (phase)
open scoped ComplexConjugate

noncomputable section

namespace KcSqrtLogComparison

def twist (M d : ℕ) (Y : ℝ) (plus : Bool) (x : ℝ) : ℂ :=
  ∑ r ∈ primes Y, phase (-((Shift M d r plus : ℝ)*x))

theorem norm_twist {M d : ℕ} {Y : ℝ} (plus : Bool) (x : ℝ)
    (hsub : ∀ r ∈ primes Y, 2*r^d ≤ M) : ‖twist M d Y plus x‖ = ‖primeSum Y d x‖ := by
  let z := phase (-((M:ℝ)*x))
  cases plus with
  | false =>
    have he : twist M d Y false x = z * primeSum Y d x := by
      unfold twist primeSum
      rw [mul_sum]
      refine sum_congr rfl fun r hr => ?_
      change phase (-(((M-2*r^d : ℕ):ℝ)*x)) = z * phase (2*(r:ℝ)^d*x)
      dsimp only [z]
      rw [← phase_add, Nat.cast_sub (hsub r hr)]
      push_cast
      congr 1
      ring
    rw [he,norm_mul,norm_phase,one_mul]
  | true =>
    have he : twist M d Y true x = z * conj (primeSum Y d x) := by
      unfold twist primeSum
      rw [map_sum, mul_sum]
      refine sum_congr rfl fun r _ => ?_
      change phase (-(((M+2*r^d : ℕ):ℝ)*x)) = z * conj (phase (2*(r:ℝ)^d*x))
      dsimp only [z]
      rw [KcNPS.l1_conj_phase, ← phase_add]
      push_cast
      congr 1
      ring
    rw [he,norm_mul,norm_phase,one_mul,Complex.norm_conj]

private theorem sum_coef (M d : ℕ) (Y : ℝ) (plus : Bool) (F : ℝ → ℂ)
    (hF : ∀ r ∈ primes Y, IntegrableOn (fun x => F x*phase (-((Shift M d r plus : ℝ)*x)))
      (Set.Icc (0:ℝ) 1)) :
    (∑ r ∈ primes Y, ∫ x in (0:ℝ)..1, F x * phase (-((Shift M d r plus : ℝ)*x))) =
      ∫ x in Set.Icc (0:ℝ) 1, F x * twist M d Y plus x := by
  simp_rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  rw [← integral_finsetSum (primes Y) hF]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => (mul_sum _ _ _).symm

set_option maxHeartbeats 1600000 in
theorem average_bound {M d s Q : ℕ} {W Y τ P ε U V mainTerm : ℝ} (plus : Bool)
    (hW : 1 ≤ W) (hs : 1 < s) (hε : 0 ≤ ε)
    (hsep : 2*τ*(Q:ℝ)^2 < 1)
    (hsub : ∀ r ∈ primes Y, 2*r^d ≤ M)
    (hgeom : major (Y^d) P ⊆ modelArcs Q τ)
    (hsup : ∀ x ∈ modelArcs Q τ, ‖WΦ M W x - QmodΦ M W Q τ x‖ ≤ ε*W)
    (hfloor : ∀ r ∈ primes Y, mainTerm ≤
      (∫ x in (0:ℝ)..1, QmodΦ M W Q τ x ^ 2 * phase (-((Shift M d r plus : ℝ)*x))).re)
    (hU : (∫ x in Set.Icc (0:ℝ) 1, ‖WΦ M W x‖^(2*((s:ℝ)/(s-1)))) ≤ U)
    (hV : (∫ x in Set.Icc (0:ℝ) 1 \ major (Y^d) P, ‖primeSum Y d x‖^s) ≤ V) :
    mainTerm*(primes Y).card ≤ (∑ r ∈ primes Y, RΦ M W (Shift M d r plus)) +
      (ε*W*(6*W+ε*W)*(primes Y).card)*volume.real (modelArcs Q τ) +
      U^(1/((s:ℝ)/(s-1))) * V^(1/(s:ℝ)) := by
  let I := Set.Icc (0:ℝ) 1
  let A := modelArcs Q τ
  let D := I \ A
  let F := WΦ M W
  let G := QmodΦ M W Q τ
  let T := twist M d Y plus
  have hA : A ⊆ I := fun _ hx => hx.1
  have hm := measurable_modelArcs Q τ
  have hd : MeasurableSet D := measurableSet_Icc.diff hm
  have hw0 : 0 ≤ W := by linarith
  have hG (x : ℝ) : ‖G x‖ ≤ 3*W ∧ (G x ≠ 0 → KcNPS.onArcs Q τ x) :=
    KcNPS.supD_arc Q τ x _ _ hsep (norm_VΦ_le M hW)
  have hT (x : ℝ) : ‖T x‖ ≤ (primes Y).card := by
    apply (norm_sum_le _ _).trans
    simp only [norm_phase,sum_const, nsmul_eq_mul,mul_one]
    exact le_rfl
  have hFc := WΦ_continuous M W
  have hGc := QmodΦ_measurable M Q W τ
  have hTc : Continuous T := continuous_finsetSum _ fun r _ => KcNPS.assembly_phi_cont _
  have hgi {S : ℝ → ℂ} (hS : Continuous S) {L : ℝ} (hL : ∀ x, ‖S x‖ ≤ L) :
      IntegrableOn (fun x => G x^2 * S x) I := by
    apply Measure.integrableOn_of_bounded (M := (3*W)^2*L) (f := fun x => G x^2*S x) measure_Icc_lt_top.ne (((hGc.pow_const 2).mul hS.measurable).aestronglyMeasurable)
    refine Eventually.of_forall fun x => ?_
    change ‖G x^2*S x‖ ≤ (3*W)^2*L
    rw [norm_mul,norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hG x).1 2) (hL x) (norm_nonneg _) (sq_nonneg _)
  have hfi {S : ℝ → ℂ} (hS : Continuous S) : IntegrableOn (fun x => F x^2 * S x) I :=
    ((hFc.pow 2).mul hS).continuousOn.integrableOn_compact isCompact_Icc
  let E := fun x => G x^2*T x - F x^2*T x
  have he : IntegrableOn E I := (hgi hTc hT).sub (hfi hTc)
  have hdiff : (∫ x in I, E x) = (∫ x in I, G x^2*T x) - ∫ x in I, F x^2*T x :=
    integral_sub (hgi hTc hT) (hfi hTc)
  have hmaj : ‖∫ x in A, E x‖ ≤ ε*W*(6*W+ε*W)*(primes Y).card * volume.real A := by
    apply norm_setIntegral_le_of_norm_le_const ((measure_mono hA).trans_lt measure_Icc_lt_top)
    intro x hx
    have hb := hsup x hx
    change ‖F x-G x‖ ≤ _ at hb
    have hF : ‖F x‖ ≤ ε*W+3*W := calc
      _ = ‖(F x-G x)+G x‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hb (hG x).1)
    change ‖G x^2*T x - F x^2*T x‖ ≤ _
    rw [show G x^2*T x - F x^2*T x = (G x-F x)*(G x+F x)*T x by ring,norm_mul,norm_mul,norm_sub_rev]
    exact mul_le_mul (mul_le_mul hb ((norm_add_le _ _).trans (by linarith [(hG x).1]))
      (norm_nonneg _) (mul_nonneg hε hw0)) (hT x) (norm_nonneg _) (by positivity)
  have hminor : ‖∫ x in D, E x‖ ≤ U^(1/((s:ℝ)/(s-1))) * V^(1/(s:ℝ)) := by
    apply (norm_integral_le_integral_norm _).trans
    have heq : (∫ x in D, ‖E x‖) = ∫ x in D, ‖F x‖^2*‖primeSum Y d x‖ := by
      apply setIntegral_congr_fun hd
      intro x hx
      have hg : G x = 0 := by by_contra hn; exact hx.2 ⟨hx.1,(hG x).2 hn⟩
      dsimp only [E,T]
      rw [hg,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_sub,norm_neg,norm_mul,norm_pow,norm_twist plus x hsub]
    rw [heq]
    exact minor_holder (D := D) (B := I \ major (Y^d) P) hs (fun x hx => ⟨hx.1,fun h => hx.2 (hgeom h)⟩) Set.sdiff_subset
      hFc (continuous_primeSum Y d) hU hV
  have hsplit := setIntegral_sdiff hm he hA
  have htri : ‖∫ x in I, E x‖ ≤ ‖∫ x in A, E x‖ + ‖∫ x in D, E x‖ := by
    change (∫ x in D, E x) = _ at hsplit
    rw [show (∫ x in I, E x) = (∫ x in A, E x) + ∫ x in D, E x by rw [hsplit]; abel]
    exact norm_add_le _ _
  have hGsum := sum_coef M d Y plus (fun x => G x^2)
    (fun r _ => hgi (KcNPS.assembly_phi_cont _) (fun x => (norm_phase _).le))
  have hFsum := sum_coef M d Y plus (fun x => F x^2)
    (fun r _ => hfi (KcNPS.assembly_phi_cont _))
  have hmain := sum_le_sum hfloor
  rw [sum_const, nsmul_eq_mul, mul_comm] at hmain
  have hg := congrArg Complex.re hGsum
  rw [Complex.re_sum] at hg
  have hf := congrArg Complex.re hFsum
  rw [Complex.re_sum] at hf
  dsimp only [F] at hf
  simp_rw [KcSqrtLogWindow.coef_WΦ_sq, Complex.ofReal_re] at hf
  change _ = (∫ x in I, F x^2*T x).re at hf
  change _ = (∫ x in I, G x^2*T x).re at hg
  have hr := (Complex.re_le_norm _).trans (htri.trans (add_le_add hmaj hminor))
  rw [hdiff,Complex.sub_re] at hr
  linarith only [hmain,hg,hf,hr]

end KcSqrtLogComparison
