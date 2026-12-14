import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.CoeffSummable
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.CoeffCompatibility
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.FrozenKernelValue
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.UniformMajorError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Finset MeasureTheory AnalyticNumberTheory.AdditiveNumberTheory AnalyticNumberTheory.PrimeDistribution
open scoped Interval FourierTransform
namespace SignedArcs

theorem Wfun_eq_weightedTwists (v : ℝ) :
    FrozenPeakWeight.Wfun v =
      ∫ t in (0:ℝ)..1, FrozenPeakWeight.wc t*WeightedTwists.expTwist v t := by
  rw [FrozenPeakWeight.Wfun_eq_interval_transform]
  congr 1
  funext t
  unfold FrozenPeakWeight.wc WeightedTwists.expTwist
  congr 2
  push_cast
  ring

set_option maxHeartbeats 1200000 in
theorem integrated_good_major
    {N Q n : ℕ} (hN : 1≤N) (hQ : 0<Q) (hn : n≠0)
    {K U L H D A B C : ℝ}
    (hK : 1≤K) (hsep : 2*K<(N:ℝ)) (hwide : 4*K^2<(N:ℝ))
    (hQK : (Q:ℝ)≤K) (hwidth : (Q:ℝ)^2≤2*K)
    (hU : 0≤U) (hD : 0≤D) (hA : 0≤A) (hB : 0≤B) (hC : 0≤C)
    (hw' : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖deriv FrozenPeakWeight.wc t‖≤A)
    (hwB : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖FrozenPeakWeight.wc t‖≤B)
    (hW : ∀ v, ‖FrozenPeakWeight.Wfun v‖≤C)
    (hψ : ∀ k∈Icc 1 N, |Chebyshev.psi k-k|≤U)
    (hchar : ∀ k∈Icc 1 N, ∀ {q : ℕ} [NeZero q], (q:ℝ)≤K →
      ∀ χ : DirichletCharacter ℂ q, χ≠1 → ‖psiChar k χ‖≤U)
    (hWin : ∀ R : ℝ, 0<R →
      ‖windowKernel FrozenPeakWeight.Wfun N (n:ℤ) R-wholeWindowKernel N (n:ℤ)‖≤D/R)
    (hL : (∑' q : ℕ, ‖SignedRamanujan.coeff n q‖)≤L)
    (hH : (∑' q : {q : ℕ // Squarefree q ∧ ⌊Real.sqrt K⌋₊<q}, ‖SignedRamanujan.coeff n q.val‖)≤H) :
    let E := smoothPageError N K U A B
    let T := ∑' q : {q : ℕ // Squarefree q ∧ Q<q}, SignedRamanujan.coeff n q.val
    ‖grownAnnulus (windowLogPrimeSum FrozenPeakWeight.wc N) (smallArc N Q)
         (grownArc N K) (n:ℤ) -
        (N:ℂ)*((T:ℂ)*wholeWindowKernel N (n:ℤ))‖≤
          2*(E*(2*((N:ℝ)*C)+E)*(4*K^2/N))+
          (N:ℝ)*(L*(D/Real.sqrt K+D/(Q:ℝ))+H*(D+‖wholeWindowKernel N (n:ℤ)‖)) := by
  dsimp only
  let E := smoothPageError N K U A B
  let S := windowLogPrimeSum FrozenPeakWeight.wc (N:ℝ)
  let W := FrozenPeakWeight.Wfun
  let T := ∑' q : {q : ℕ // Squarefree q ∧ Q<q}, SignedRamanujan.coeff n q.val
  let A₀ : ℕ → ℂ := fun q => (SignedRamanujan.coeff n q:ℂ)
  have hp := windowLogPrimeSum_periodic FrozenPeakWeight.wc (N:ℝ)
  have hs := windowLogPrimeSum_continuous FrozenPeakWeight.wc (N:ℝ)
  have hw : Continuous W := by
    change Continuous FrozenPeakWeight.Wfun
    rw [← FrozenPeakWeight.Wsch_coe]
    exact FrozenPeakWeight.Wsch.continuous
  have hwc : ContDiff ℝ 1 FrozenPeakWeight.wc := FrozenPeakWeight.wc_smooth.of_le (by norm_num)
  have hw0 : FrozenPeakWeight.wc 0=0 := by
    rw [FrozenPeakWeight.wc,FrozenPeakWeight.w_zero_of_outside (Or.inl (by norm_num)),Complex.ofReal_zero]
  have hw1 : FrozenPeakWeight.wc 1=0 := by
    rw [FrozenPeakWeight.wc,FrozenPeakWeight.w_zero_of_outside (Or.inr (by norm_num)),Complex.ofReal_zero]
  have hN0 : (0:ℝ)<N := by exact_mod_cast hN
  have hL0 : 0≤Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hE : 0≤E := by unfold E smoothPageError; positivity
  have ha (q : ℕ) (hq : 1≤q) (hqK : (q:ℝ)≤K) (a : ℕ) (ha : a∈coprimeResidues q)
      (t : ℝ) (ht : t∈Set.Icc ((a:ℝ)/q-2*K/((q:ℝ)*N)) ((a:ℝ)/q+2*K/((q:ℝ)*N))) :
      ‖S t-rationalSlope q*((N:ℂ)*W ((N:ℝ)*(t-(a:ℝ)/q)))‖≤E := by
    let v := (N:ℝ)*(t-(a:ℝ)/q)
    have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
    have hq0 := zero_lt_one.trans_le hq1
    have hKv : 0≤2*K := by positivity
    have hvr : |t-(a:ℝ)/q|≤2*K/((q:ℝ)*N) := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hV : |v|≤2*K := by
      unfold v
      rw [abs_mul,abs_of_pos hN0]
      calc _ ≤ (N:ℝ)*(2*K/((q:ℝ)*N)) := mul_le_mul_of_nonneg_left hvr hN0.le
           _ = 2*K/(q:ℝ) := by field_simp
           _ ≤ _ := by simpa only [div_one] using div_le_div_of_nonneg_left hKv zero_lt_one hq1
    have htag : ((a:ℤ).natAbs).Coprime q := by simpa using (mem_filter.mp ha).2
    let : NeZero q := ⟨Nat.ne_of_gt hq⟩
    have H₀ := uniform_smoothed_major FrozenPeakWeight.wc hN hq htag hK hqK hU hV hA hB
      hψ (fun k hk χ hχ => hchar k hk hqK χ hχ) hwc hw0 hw1 hw' hwB
    have hrep : ((a:ℤ):ℝ)/(q:ℝ)+v/(N:ℝ)=t := by
      push_cast
      unfold v
      rw [mul_div_cancel_left₀ _ hN0.ne']
      ring
    rw [hrep,← Wfun_eq_weightedTwists] at H₀
    exact H₀
  have hfin := grown_annulus_finite_compare S W hs hw hp rationalSlope (n:ℤ) Q hN0
    (zero_lt_one.trans_le hK) hsep hwide hQK hwidth hE hC hW
    (fun q hq _ => norm_rationalSlope_le_one hq) ha
  have hnorm := SignedRamanujan.summable_absolute_coeff n hn
  have hA₀ : Summable (fun q => ‖A₀ q‖) := by simpa only [A₀,Complex.norm_real] using hnorm
  have hLA : (∑' q : ℕ, ‖A₀ q‖)≤L := by simpa only [A₀,Complex.norm_real] using hL
  have hHZ : (∑' j : ℕ, ‖A₀ (j+⌊Real.sqrt K⌋₊+1)‖)≤H := by
    simp only [A₀,Complex.norm_real]
    rw [← SignedRamanujan.cutoff_indic_tsum_eq_shift (F:=fun x => ‖x‖) (by simp) n _ hnorm]
    exact hH
  have hco := annulus_core_completion A₀ hA₀ (N:ℝ) K (n:ℤ) hQ hQK hLA hHZ hD hWin
  have hcast : (∑' j : ℕ,A₀ (j+Q+1))=(T:ℂ) := by
    simp only [A₀,T]
    have hh := SignedRamanujan.cutoff_indic_tsum_eq_shift (F:=id) rfl n Q hnorm.of_norm
    simp only [id] at hh
    rw [hh,Complex.ofReal_tsum]
  dsimp only at hco hfin
  rw [hcast] at hco
  have hEq (P : ℕ) (F : ℕ → ℂ) :
      (∑ q∈Icc 1 P, principalCoefficient rationalSlope (n:ℤ) q*F q) =
        ∑ q∈Icc 1 P, A₀ q*F q := by
    apply sum_congr rfl
    intro q hq
    rw [principalCoefficient_eq_arithmetic n q (mem_Icc.mp hq).1]
  rw [hEq,hEq] at hfin
  let Kf : ℂ := (∑ q∈Icc 1 ⌊K⌋₊, A₀ q*windowKernel W N (n:ℤ) (2*K/(q:ℝ))) -
    (∑ q∈Icc 1 Q, A₀ q*windowKernel W N (n:ℤ) Q)
  let ann := grownAnnulus S (smallArc N Q) (grownArc N K) (n:ℤ)
  let J := wholeWindowKernel N (n:ℤ)
  change ‖ann-(N:ℂ)*((T:ℂ)*J)‖≤_
  rw [show ann-(N:ℂ)*((T:ℂ)*J) =
      (ann-(N:ℂ)*Kf)+(N:ℂ)*(Kf-(T:ℂ)*J) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_natCast]
  exact add_le_add hfin (mul_le_mul_of_nonneg_left hco (Nat.cast_nonneg _))

end SignedArcs
