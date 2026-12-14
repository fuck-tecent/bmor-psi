import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTPrimeDistributionPageProgressions
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.PrimeWindowCore
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ScaledMain
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTAdditiveNumberTheoryGoldbachMajorArcs
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTPrimeDistributionPrimeSumWeights
import Mathlib.Tactic.Linarith

open Complex Finset MeasureTheory AnalyticNumberTheory.AdditiveNumberTheory
open AnalyticNumberTheory.PrimeDistribution
open scoped Interval ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt
namespace SignedArcs

noncomputable def rationalSlope (q : ℕ) : ℂ := (μ q : ℂ) / (q.totient : ℂ)

theorem norm_rationalSlope_le_one {q : ℕ} (hq : 0 < q) : ‖rationalSlope q‖ ≤ 1 := by
  have ht : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hm : ‖(μ q : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
  rw [rationalSlope,norm_div,Complex.norm_natCast]
  exact (div_le_iff₀ (zero_lt_one.trans_le ht)).2 (by simpa using hm.trans ht)

theorem logPhase_partial_eq (x t : ℝ) :
    (∑ k ∈ Icc 0 ⌊t⌋₊, logPrimePhase x k) =
      ∑ k ∈ Nat.primesLE ⌊t⌋₊, (Real.log k : ℂ)*e (x*k) := by
  unfold logPrimePhase
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp [Nat.mem_primesLE]

set_option maxHeartbeats 2000000 in
theorem rationalCenter_uniform_logprime {N q : ℕ} (hN : 1≤N) (hq : 0<q)
    {a : ℤ} (ha : a.natAbs.Coprime q) {E F : ℝ} (hE : 0≤E) (hF : 0≤F)
    (hψ : ∀ k∈Icc 1 N, |Chebyshev.psi k-k|≤F)
    (hchar : ∀ k∈Icc 1 N, ∀ χ : DirichletCharacter ℂ q, χ≠1 → ‖psiChar k χ‖≤E) :
    ∀ t ∈ Set.Icc (0:ℝ) (N:ℝ),
      ‖(∑ k∈Icc 0 ⌊t⌋₊, logPrimePhase ((a:ℝ)/q) k)-rationalSlope q*(t:ℂ)‖ ≤
        F+2*(Real.log q/Real.log 2*Real.log N)+(q.totient:ℝ)*E+
          2*Real.sqrt N*Real.log N+1 := by
  let V := Real.log q/Real.log 2*Real.log N
  let G := F+2*V+(q.totient:ℝ)*E+2*Real.sqrt N*Real.log N
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hN1 : (1:ℝ)≤N := by exact_mod_cast hN
  have hqlog : 0≤Real.log q/Real.log 2 :=
    div_nonneg (Real.log_nonneg hq1) (by positivity)
  have hNlog := Real.log_nonneg hN1
  have hV : 0≤V := by dsimp [V]; positivity
  have hG : 0≤G := by dsimp only [G]; positivity
  have hφ : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  intro t ht
  let n := ⌊t⌋₊
  have hnN : n≤N := by
    have H := Nat.floor_mono ht.2
    simpa only [Nat.floor_natCast] using H
  have hclose : ‖rationalSlope q * ((n:ℂ)-(t:ℂ))‖≤1 := by
    rw [norm_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hn := Nat.floor_le ht.1
    have ht' := Nat.lt_floor_add_one t
    have habs : |(n:ℝ)-t|≤1 := by
      apply abs_le.mpr
      change (n:ℝ)≤t at hn
      change t < (n:ℝ)+1 at ht'
      constructor <;> linarith
    exact mul_le_mul (norm_rationalSlope_le_one hq) habs (abs_nonneg _) zero_le_one |>.trans_eq (one_mul _)
  have hsplit : ‖(∑ k∈Icc 0 n, logPrimePhase ((a:ℝ)/q) k)-rationalSlope q*(t:ℂ)‖ ≤
      ‖(∑ k∈Icc 0 n, logPrimePhase ((a:ℝ)/q) k)-rationalSlope q*(n:ℂ)‖+1 := by
    rw [show (∑ k∈Icc 0 n, logPrimePhase ((a:ℝ)/q) k)-rationalSlope q*(t:ℂ) =
      ((∑ k∈Icc 0 n, logPrimePhase ((a:ℝ)/q) k)-rationalSlope q*(n:ℂ))+
        rationalSlope q*((n:ℂ)-(t:ℂ)) by ring]
    exact (norm_add_le _ _).trans (add_le_add_right hclose _)
  change _ ≤ G+1
  apply hsplit.trans
  apply add_le_add_left
  by_cases hz : n=0
  · rw [hz]
    simpa [logPrimePhase] using hG
  · have hn1 : 1≤n := Nat.pos_of_ne_zero hz
    have hn1r : (1:ℝ)≤n := by exact_mod_cast hn1
    have hnNr : (n:ℝ)≤N := by exact_mod_cast hnN
    have hkn : n∈Icc 1 N := mem_Icc.mpr ⟨hn1,hnN⟩
    have hvn : Real.log q/Real.log 2*Real.log n≤V :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hnNr) hqlog
    let B := (F+V)/q.totient+E
    have hAP r (hr : r∈coprimeResidues q) :
        |psiAP n q r-(n:ℝ)/q.totient|≤B := by
      apply (abs_psiAP_sub_main_le_of_uniform_char hn1r hE hq (mem_filter.mp hr).2 (hchar n hkn)).trans
      exact add_le_add_left (div_le_div_of_nonneg_right (add_le_add (hψ n hkn) hvn) hφ.le) _
    have U := norm_primeExpSum_rat_sub_le (x:=(n:ℝ)) hn1r a hq ha hAP
    have hcenter : ‖primeExpSum n ((a:ℝ)/q)-rationalSlope q*(n:ℂ)‖ ≤ F+2*V+(q.totient:ℝ)*E := by
      have hs : (μ q : ℂ)*(((n:ℝ)/q.totient:ℝ):ℂ) = rationalSlope q*(n:ℂ) := by
        simp [rationalSlope, div_eq_mul_inv, mul_comm, mul_assoc]
      rw [hs] at U
      refine U.trans ((add_le_add_right hvn _).trans_eq ?_)
      dsimp [B]
      field_simp [hφ.ne']
      ring
    have H := norm_sum_vonMangoldt_sub_log_primes_le (n : ℝ)
      (f := fun p => e (((a:ℝ)/q)*(p:ℝ))) (fun _ => (norm_e _).le)
    rw [← logPhase_partial_eq] at H
    simp only [Nat.floor_natCast] at H
    have HH : ‖primeExpSum n ((a:ℝ)/q) - (∑ k∈Icc 0 n, logPrimePhase ((a:ℝ)/q) k)‖ ≤
        Chebyshev.psi n - Chebyshev.theta n := by simpa only [primeExpSum,expSum,Nat.floor_natCast] using H
    have hh := HH.trans ((le_abs_self _).trans (abs_psi_sub_theta_le_sqrt_mul_log hn1r))
    have hmono : 2*Real.sqrt n*Real.log n ≤ 2*Real.sqrt N*Real.log N := by
      have hlog := Real.log_le_log (show 0<(n:ℝ) by linarith) hnNr
      have hlog0 := Real.log_nonneg hn1r
      gcongr
    have htri := norm_sub_le (primeExpSum n ((a:ℝ)/q)-rationalSlope q*(n:ℂ))
      (primeExpSum n ((a:ℝ)/q) - (∑ k∈Icc 0 n, logPrimePhase ((a:ℝ)/q) k))
    rw [sub_sub_sub_cancel_left] at htri
    exact htri.trans (add_le_add hcenter (hh.trans hmono))

set_option maxHeartbeats 2000000 in
theorem smoothed_principal_major_approx (w : ℝ → ℂ) {N q : ℕ}
    (hN : 1≤N) (hq : 0<q) {a : ℤ} (ha : a.natAbs.Coprime q)
    {E F v A B : ℝ} (hE : 0≤E) (hF : 0≤F)
    (hψ : ∀ k∈Icc 1 N, |Chebyshev.psi k-k|≤F)
    (hchar : ∀ k∈Icc 1 N, ∀ χ : DirichletCharacter ℂ q, χ≠1 → ‖psiChar k χ‖≤E)
    (hw : ContDiff ℝ 1 w) (hw0 : w 0=0) (hw1 : w 1=0)
    (hw' : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖deriv w t‖≤A)
    (hwB : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖w t‖≤B) :
    ‖windowLogPrimeSum w N ((a:ℝ)/q+v/N) -
      rationalSlope q*((N:ℂ)*(∫ t in (0:ℝ)..1, w t*WeightedTwists.expTwist v t))‖ ≤
    (F+2*(Real.log q/Real.log 2*Real.log N)+(q.totient:ℝ)*E+
      2*Real.sqrt N*Real.log N+1)*(A+2*Real.pi* |v| * B) := by
  have hN1 : (1:ℝ)≤N := by exact_mod_cast hN
  have hNp : (0:ℝ)<N := by linarith
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hNlog := Real.log_nonneg hN1
  have hqlog := Real.log_nonneg hq1
  have H := WeightedTwists.scaled_linear_principal_weighted_error
    (logPrimePhase ((a:ℝ)/q)) w (rationalSlope q) (v:=v)
    hNp (by positivity) hw hw0 hw1 hw' hwB (rationalCenter_uniform_logprime hN hq ha hE hF hψ hchar)
  rw [show windowLogPrimeSum w N ((a:ℝ)/q+v/N) =
      ∑ k ∈ Ioc 0 ⌊(N:ℝ)⌋₊, WeightedTwists.scaledTwist w N v k *
        logPrimePhase ((a:ℝ)/q) k from ?_]
  · exact H
  · unfold windowLogPrimeSum
    apply sum_congr rfl
    intro k _
    by_cases hk : k.Prime
    · simp only [logPrimePhase,hk,ite_true,WeightedTwists.scaledTwist]
      rw [add_mul,e_add]
      have he : WeightedTwists.expTwist (v/(N:ℝ)) k = e (v/(N:ℝ)*(k:ℝ)) := by
        unfold WeightedTwists.expTwist e
        congr 1
        push_cast
        ring
      rw [he]
      ring
    · simp [logPrimePhase,hk]

end SignedArcs
