import Conjectures.Goldbach.FfsumGap.GapVariance

/- Fixed depth sums in characteristic two. Adapted from Changlong Du,
OurGoldbachProofs/char2-twin-primes-goldbach 2e6d1e78, Part64.
Source mapping and MIT and Apache notices accompany the main file. -/

namespace SuperPolyChar2.Gap
variable [Lag]
open Part64 (coeffTrace coeffTrace_mul coeffTrace_eq_coeff)

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part32a SuperPolyChar2.Part63
open scoped Classical

noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 4000000 in
def lowForbiddenTrace (Q b : K[X]) : K := if rise=0 then Part64.lowForbiddenTrace Q b else coeffTrace Q + coeffTrace b

set_option maxHeartbeats 4000000 in
private theorem goldbachLow_sqrt_trace_drop (x : K) :
    1+sqrtK x=0 ↔ x=1 := by
  constructor
  · intro h
    have h' := congrArg (fun t : K => 1+t) h
    rw [←add_assoc,CharTwo.add_self_eq_zero,zero_add,add_zero] at h'
    apply sqrtK_injective (K:=K)
    rwa [map_one]
  · rintro rfl
    rw [map_one,CharTwo.add_self_eq_zero]

set_option maxHeartbeats 4000000 in
theorem goldbachLow_even_conductor {π s Q b : K[X]} {r a k : ℕ}
    (hπ : π.IsMonicOfDegree r) (hs : s.Monic) (hQ : Q.Monic)
    (hb : b.IsMonicOfDegree (2*s.natDegree+Q.natDegree+a+gapN))
    (hka : r+a=2*k+1) (ht : coeffTrace π ≠ lowForbiddenTrace Q b)
    (U : MonicDegK K k) :
    let d := s.natDegree+Q.natDegree+k+rise
    let D := longConductor π s Q b U.val
    D ≠ 0 ∧ D.natDegree=d ∧
      True := by
  intro d D
  have gs := gap_spec
  by_cases g : rise = 0
  · have hg : gapN = 1 := by omega
    rw [hg] at hb
    rw [lowForbiddenTrace,if_pos g] at ht
    obtain ⟨hne,hd,_⟩ := Part64.goldbachLow_even_conductor hπ hs hQ hb hka ht U
    exact ⟨hne,by simp only [d,D,g,hd,Nat.add_zero],trivial⟩
  rw [lowForbiddenTrace,if_neg g] at ht
  let F := s*Q*U.val
  let V := π*Q*b
  let v := split1K V
  have hF := (hs.mul hQ).mul U.property.1
  have hFd : F.natDegree < d := by
    unfold F d
    rw [(hs.mul hQ).natDegree_mul U.property.1,hs.natDegree_mul hQ,U.property.2]
    omega
  have hVd : V.natDegree + phase = 2*(d+1) := by
    unfold V d
    rw [(hπ.monic.mul hQ).natDegree_mul hb.monic,hπ.monic.natDegree_mul hQ,hπ.natDegree_eq,hb.natDegree_eq]
    omega
  have hVt : V.coeff (2*d+1) ≠ 0 := by
    rcases phase_cases with h | h
    · rw [←show V.natDegree-1=2*d+1 by omega,←coeffTrace_eq_coeff (by omega)]
      unfold V
      rw [coeffTrace_mul (hπ.monic.mul hQ) hb.monic,coeffTrace_mul hπ.monic hQ,add_assoc]
      intro hz
      apply ht
      have hz' := congrArg (fun x => x+(coeffTrace Q+coeffTrace b)) hz
      rwa [add_assoc,CharTwo.add_self_eq_zero,add_zero,zero_add] at hz'
    · rw [←show V.natDegree=2*d+1 by omega]
      exact leadingCoeff_ne_zero.mpr ((hπ.monic.mul hQ).mul hb.monic).ne_zero
  have hvd : v.natDegree ≤ d := by
    by_contra! h
    have hne : v ≠ 0 := by intro hz; rw [hz,natDegree_zero] at h; omega
    have hcoeff := leadingCoeff_ne_zero.mpr hne
    change (split1K V).coeff v.natDegree ≠ 0 at hcoeff
    rw [coeff_split1K,coeff_eq_zero_of_natDegree_lt (by omega),map_zero] at hcoeff
    exact hcoeff rfl
  have hD : D=F+v := rfl
  have hbound : D.natDegree ≤ d := by rw [hD]; exact (natDegree_add_le _ _).trans (max_le hFd.le hvd)
  have hdc_nz : D.coeff d ≠ 0 := by
    rw [hD,coeff_add,coeff_eq_zero_of_natDegree_lt hFd,zero_add,show v.coeff d=(split1K V).coeff d from rfl,coeff_split1K]
    intro hz
    exact hVt (sqrtK_injective (K:=K) (hz.trans (map_zero _).symm))
  have hdeg : D.natDegree=d := le_antisymm hbound (le_natDegree_of_ne_zero hdc_nz)
  exact ⟨fun h => hdc_nz (by rw [h,coeff_zero]),hdeg,trivial⟩

set_option maxHeartbeats 4000000 in
theorem longShape {π s Q b Z : K[X]} {r a k : ℕ}
    (hπ : π.IsMonicOfDegree r) (hs : s.Monic) (hQ : Q.Monic)
    (hb : b.IsMonicOfDegree (2*s.natDegree+Q.natDegree+a+gapN))
    (hZ : Z.IsMonicOfDegree a) (hka : r+a=2*k+1)
    (ht : coeffTrace π ≠ lowForbiddenTrace Q b) :
    let d := s.natDegree+Q.natDegree+k+rise
    let A := s^2*Q*Z+b
    let G := axisD (π*Q) A
    let E := axisE (π*Q) A
    G ≠ 0 ∧ G.natDegree=d ∧
      ((E.IsMonicOfDegree (d+1)) ∨ (G.Monic ∧ E.natDegree ≤ d)) := by
  intro d A G E
  have gs := gap_spec
  have hS : IsMonicOfDegree (s^2*Q*Z) (2*s.natDegree+Q.natDegree+a) := by
    refine ⟨?_,((hs.pow 2).mul hQ).mul hZ.monic⟩
    rw [((hs.pow 2).mul hQ).natDegree_mul hZ.monic,(hs.pow 2).natDegree_mul hQ,
      natDegree_pow,hZ.natDegree_eq]
  have hA := axisOne_shift_degree hS hb
  have hf := (hπ.monic.mul hQ).mul hA.monic
  have hd : ((π*Q)*A).natDegree+phase=2*(d+1) := by
    unfold A d
    rw [(hπ.monic.mul hQ).natDegree_mul hA.monic,hπ.monic.natDegree_mul hQ,hπ.natDegree_eq,hA.natDegree_eq]
    omega
  have hU := axisD_monic_and_deg_of_odd_prod hπ.monic hZ.monic
    ((hπ.mul hZ).natDegree_eq.trans hka)
  let U : MonicDegK K k := ⟨axisD π Z,hU.1,hU.2.1⟩
  have hG : G ≠ 0 ∧ G.natDegree=d ∧ True := by
    unfold G A
    rw [←longConductor_eq_axisD]
    exact goldbachLow_even_conductor hπ hs hQ hb hka ht U
  refine ⟨hG.1,hG.2.1,?_⟩
  rcases phase_cases with h | h
  · let F : MonicDegK K (2*(d+1)) := ⟨(π*Q)*A,hf,by omega⟩
    let T := (frobSplitEquivEvenK (K:=K) (d+1) F).1
    exact Or.inl ⟨T.property.2,T.property.1⟩
  · have hy := axisD_monic_and_deg_of_odd_prod (hπ.monic.mul hQ) hA.monic
      (show ((π*Q)*A).natDegree=2*d+1 by omega)
    exact Or.inr ⟨hy.1,hy.2.2⟩

end
end SuperPolyChar2.Gap

namespace SuperPolyChar2.Gap
variable [Lag]
open Part64 (coeffTrace allowedTracePrimes trace_prime_lower_strong)

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part63
open scoped Classical

noncomputable section
variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
def goldbachLowAxes (r : ℕ) (Q b F : K[X]) : Finset K[X] :=
  (allowedTracePrimes K r (lowForbiddenTrace Q b)).filter (fun π => ¬ π ∣ F)

set_option maxHeartbeats 4000000 in
theorem goldbachLow_trace_prime_stats {π : K[X]} {r : ℕ} {t : K}
    (hp : π ∈ allowedTracePrimes K r t) :
    π.IsMonicOfDegree r ∧ Irreducible π ∧ coeffTrace π ≠ t := by
  obtain ⟨hp,ht⟩ := mem_filter.mp hp
  obtain ⟨hm,hd,hi⟩ := mem_monicIrredFinsetK.mp hp
  exact ⟨⟨hd,hm⟩,hi,ht⟩

set_option maxHeartbeats 4000000 in
theorem goldbachLow_axes_stats {π Q b F : K[X]} {r : ℕ}
    (hp : π ∈ goldbachLowAxes r Q b F) :
    π.IsMonicOfDegree r ∧ Irreducible π ∧ ¬ π ∣ F ∧ coeffTrace π ≠ lowForbiddenTrace Q b := by
  obtain ⟨h,hn⟩ := mem_filter.mp hp
  obtain ⟨hm,hi,ht⟩ := goldbachLow_trace_prime_stats h
  exact ⟨hm,hi,hn,ht⟩

set_option maxHeartbeats 4000000 in
theorem goldbachLow_axes_lower {r : ℕ} (hr : 7 ≤ r) {Q b F : K[X]} (hF : F ≠ 0)
    (hsize : 8*F.natDegree ≤ qK K^r) :
    (goldbachLowAxes r Q b F).Nonempty ∧ qK K^r ≤ 4*(r*(goldbachLowAxes r Q b F).card) := by
  let A := allowedTracePrimes K r (lowForbiddenTrace Q b)
  let B := A.filter (fun P => P ∣ F)
  let G := goldbachLowAxes r Q b F
  have hCount := (div_le_iff₀ (show 0 < 8*(r:ℝ) by exact_mod_cast (show 0 < 8*r by omega))).mp
    (trace_prime_lower_strong (K:=K) hr (lowForbiddenTrace Q b))
  change 3*(qK K:ℝ)^r ≤ (A.card:ℝ)*(8*(r:ℝ)) at hCount
  have hAn : 3*qK K^r ≤ 8*(r*A.card) := by
    exact_mod_cast (hCount.trans_eq (by ring : (A.card:ℝ)*(8*(r:ℝ))=8*((r:ℝ)*A.card)))
  have hB : r*B.card ≤ F.natDegree := by
    rw [Nat.mul_comm]
    exact witnessDivisorDegreeBudget A F r hF (fun P hP =>
      let h := goldbachLow_trace_prime_stats hP
      ⟨h.1.monic,h.2.1,h.1.natDegree_eq⟩)
  have hSplit : r*B.card+r*G.card = r*A.card := by
    rw [←Nat.mul_add]
    exact congrArg (r*·) (card_filter_add_card_filter_not (fun P => P ∣ F) (s:=A))
  have hG : qK K^r ≤ 4*(r*G.card) := by omega
  refine ⟨?_,hG⟩
  apply card_pos.mp
  have hq : 0 < qK K^r := pow_pos Fintype.card_pos _
  by_contra! hnot
  change G.card ≤ 0 at hnot
  have hz : G.card=0 := Nat.eq_zero_of_le_zero hnot
  rw [hz,mul_zero,mul_zero] at hG
  omega

end
end SuperPolyChar2.Gap


/- Source Part64LowTraceVariance -/
namespace SuperPolyChar2.Gap
variable [Lag]
open Part64 (coeffTrace)
open Polynomial Finset GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open Part32a Part63
open scoped Classical BigOperators
noncomputable section
noncomputable local instance LowTraceVariancefintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i
variable {K : Type*} [Field K] [Fintype K]

set_option maxHeartbeats 4000000 in
def gapWitnessCap (k ρ σ : ℕ) (s₀ Q₀ s₁ Q₁ : K[X]) : ℝ :=
  (((s₀.natDegree+Q₀.natDegree+k)/ρ:ℕ):ℝ)*(((s₁.natDegree+Q₁.natDegree+k+rise)/σ:ℕ):ℝ)

set_option maxHeartbeats 4000000 in
private theorem allowed_witness_count_le {ρ : ℕ} {F D M : K[X]}
    (hρ : 0<ρ) (hF : F≠0) :
    |compactLowWitnessCount (compactLowWitnessPool ρ D M) F| ≤
      ((F.natDegree/ρ:ℕ):ℝ) := by
  let T := (compactLowWitnessPool ρ D M).filter (·∣F)
  have he : compactLowWitnessCount (compactLowWitnessPool ρ D M) F = (T.card:ℝ) := by
    unfold compactLowWitnessCount
    rw [← sum_filter]
    simp only [T,sum_const,nsmul_eq_mul,mul_one]
  rw [he, abs_of_nonneg (by positivity)]
  have hsub : T ⊆ (monicIrredFinsetK K ρ).filter (·∣F) := by
    intro P hP
    obtain ⟨hp,hd⟩ := mem_filter.mp hP
    obtain ⟨pm,pi,pd,_⟩ := compactLowWitnessPool_spec.mp hp
    exact mem_filter.mpr ⟨mem_monicIrredFinsetK_iff.mpr ⟨pm,pi,pd⟩,hd⟩
  exact_mod_cast (card_le_card hsub).trans (Part33a.card_irred_dvd_le hF hρ)

set_option maxHeartbeats 4000000 in
theorem goldbachLow_two_conductor_raw_cap [CharP K 2] {a r k ρ σ : ℕ}
    {π D M s₀ Q₀ e s₁ Q₁ f : K[X]} (hπ : IsMonicOfDegree π r)
    (ht : coeffTrace π ≠ lowForbiddenTrace Q₁ f) (hk : r+a=2*k+1)
    (hρ : 0<ρ) (hσ : 0<σ)
    (hs₀ : s₀.Monic) (hQ₀ : Q₀.Monic) (hs₁ : s₁.Monic) (hQ₁ : Q₁.Monic)
    (he : e.degree < ((2*s₀.natDegree+Q₀.natDegree+a:ℕ):WithBot ℕ))
    (hf : f.IsMonicOfDegree (2*s₁.natDegree+Q₁.natDegree+a+gapN))
    (Z : MonicDegK K a) :
    |compactLowRawValue ρ σ D M s₀ Q₀ e s₁ Q₁ f π Z| ≤
      gapWitnessCap k ρ σ s₀ Q₀ s₁ Q₁ := by
  have hZ : IsMonicOfDegree Z.val a := ⟨Z.property.2,Z.property.1⟩
  have hπZ := axisD_monic_and_deg_of_odd_prod hπ.monic Z.property.1
    ((hπ.mul hZ).natDegree_eq.trans hk)
  let U : MonicDegK K k := ⟨axisD π Z.val,hπZ.1,hπZ.2.1⟩
  have h0 := compact_axis_conductor_degree hs₀ hQ₀ hπ U hk he
  obtain ⟨h1, hd1, _⟩ := goldbachLow_even_conductor hπ hs₁ hQ₁ hf hk ht U
  unfold compactLowRawValue compactLowConductorWitness gapWitnessCap
  rw [abs_mul]
  exact mul_le_mul
    ((allowed_witness_count_le hρ h0.monic.ne_zero).trans_eq (by rw [h0.natDegree_eq]))
    ((allowed_witness_count_le hσ h1).trans_eq (by rw [hd1]))
    (abs_nonneg _) (by positivity)

set_option maxHeartbeats 4000000 in
private theorem mask_difference_sq {I X : Type*} (A : Finset I) (S : Finset X)
    (hA : A.Nonempty) (bad : I → X → Prop) [DecidableRel bad]
    (f : I → X → ℝ) (p : ℝ) {B δ : ℝ}
    (hf : ∀ i ∈ A, ∀ x ∈ S, |f i x| ≤ B)
    (hb : ∀ i ∈ A, (𝔼 x ∈ S, if bad i x then (1:ℝ) else 0) ≤ δ) :
    (𝔼 x ∈ S, (axisWitness A p f x -
      axisWitness A p (fun i y => if bad i y then 0 else f i y) x)^2) ≤
      B^2 * δ / p^2 := by
  let g (i : I) (x : X) : ℝ := if bad i x then f i x else 0
  have heq (x : X) : axisWitness A p f x -
      axisWitness A p (fun i y => if bad i y then 0 else f i y) x =
      (𝔼 i ∈ A, g i x)/p := by
    simp only [axisWitness,← sub_div,← expect_sub_distrib]
    congr 1
    apply expect_congr rfl
    intro i _
    by_cases hh : bad i x <;> simp [g,hh]
  have hJ (x : X) : (𝔼 i ∈ A,g i x)^2 ≤ 𝔼 i ∈ A,(g i x)^2 := by
    simpa only [one_mul,one_pow,expect_const hA] using
      expect_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) (fun i => g i x)
  have hg (i : I) (hi : i∈A) : (𝔼 x ∈ S,(g i x)^2) ≤ B^2*δ := by
    calc
      _ ≤ 𝔼 x ∈ S,B^2 * (if bad i x then (1:ℝ) else 0) := by
        apply expect_le_expect
        intro x hx
        by_cases h : bad i x
        · simp only [g,h,ite_true,mul_one]
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hf i hi x hx) _
        · simp [g,h]
      _ ≤ _ := by
        rw [← mul_expect]
        exact mul_le_mul_of_nonneg_left (hb i hi) (sq_nonneg _)
  simp_rw [heq,div_pow]
  calc
    _ ≤ 𝔼 x ∈ S,(𝔼 i ∈ A,(g i x)^2)/p^2 :=
      expect_le_expect fun x _ => div_le_div_of_nonneg_right (hJ x) (sq_nonneg _)
    _ = (𝔼 i ∈ A,𝔼 x ∈ S,(g i x)^2)/p^2 := by rw [← expect_div,expect_comm]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      calc
        _ ≤ 𝔼 _i ∈ A,B^2*δ := expect_le_expect hg
        _ = _ := expect_const hA _

set_option maxHeartbeats 4000000 in
theorem goldbachLow_actual_mask_error [CharP K 2] {a r k ρ σ : ℕ}
    {D M s₀ Q₀ e s₁ Q₁ f : K[X]} (Axes : Finset K[X]) (hAxes : Axes.Nonempty)
    (hP : ∀ π∈Axes, IsMonicOfDegree π r ∧ Irreducible π ∧ ¬π∣D*M ∧
      coeffTrace π ≠ lowForbiddenTrace Q₁ f)
    (hr : r≤a) (hk : r+a=2*k+1) (hρ : 0<ρ) (hσ : 0<σ)
    (hs₀ : s₀.Monic) (hQ₀ : Q₀.Monic) (hs₁ : s₁.Monic) (hQ₁ : Q₁.Monic)
    (he : e.degree < ((2*s₀.natDegree+Q₀.natDegree+a:ℕ):WithBot ℕ))
    (hf : f.IsMonicOfDegree (2*s₁.natDegree+Q₁.natDegree+a+gapN)) :
    let C := compactLowWitnessDensity ρ D M * compactLowWitnessDensity σ D M
    let B := gapWitnessCap k ρ σ s₀ Q₀ s₁ Q₁
    (𝔼 Z : MonicDegK K a,
      (axisWitness Axes C (compactLowRawValue ρ σ D M s₀ Q₀ e s₁ Q₁ f) Z -
      axisWitness Axes C (compactLowMaskedValue ρ σ D M s₀ Q₀ e s₁ Q₁ f) Z)^2) ≤
      2*B^2/(C^2*(qK K:ℝ)^r) := by
  intro C B
  have h := mask_difference_sq Axes (univ : Finset (MonicDegK K a)) hAxes
    (fun π Z => π ∣ (M*Z.val+e)*(D*Z.val+f)) (compactLowRawValue ρ σ D M s₀ Q₀ e s₁ Q₁ f) C
    (B := B) (fun p hp z _ =>
      goldbachLow_two_conductor_raw_cap (hP p hp).1 (hP p hp).2.2.2 hk hρ hσ
        hs₀ hQ₀ hs₁ hQ₁ he hf z)
    (fun p hp => compactLow_axis_mask_prob (hP p hp).1 (hP p hp).2.1 (hP p hp).2.2.1 hr)
  exact h.trans_eq (by ring)

set_option maxHeartbeats 4000000 in
theorem goldbachLow_actual_masked_variance [CharP K 2] {a m r k ρ σ : ℕ}
    {D M s₀ Q₀ e s₁ Q₁ f : K[X]} (Axes : Finset K[X]) (hAxes : Axes.Nonempty)
    (hP : ∀ π∈Axes, IsMonicOfDegree π r ∧ Irreducible π ∧ ¬π∣D*M ∧
      coeffTrace π ≠ lowForbiddenTrace Q₁ f)
    (hr : 0<r) (hra : r≤a) (hm : r+2*m=a+1) (hk : r+a=2*k+1)
    (hρ : r≤ρ) (hσ : r≤σ) (hne : ρ≠σ) (hfit : ρ + σ ≤ m)
    (hs₀ : s₀.Monic) (hQ₀ : Q₀.Monic) (hs₁ : s₁.Monic) (hQ₁ : Q₁.Monic)
    (hM : M=s₀^2*Q₀) (hD : D=s₁^2*Q₁)
    (he : e.degree < ((2*s₀.natDegree+Q₀.natDegree+a:ℕ):WithBot ℕ))
    (hf : f.IsMonicOfDegree (2*s₁.natDegree+Q₁.natDegree+a+gapN))
    (hC : compactLowWitnessDensity ρ D M*compactLowWitnessDensity σ D M≠0) :
    let C := compactLowWitnessDensity ρ D M*compactLowWitnessDensity σ D M
    let B := gapWitnessCap k ρ σ s₀ Q₀ s₁ Q₁
    (𝔼 Z : MonicDegK K a,
      (axisWitness Axes C (compactLowMaskedValue ρ σ D M s₀ Q₀ e s₁ Q₁ f) Z-1)^2) ≤
      2*(B+C)^2/((Axes.card:ℝ)*C^2) + 4*B^2/(C^2*(qK K:ℝ)^r) := by
  intro C B
  let W₀ := compactLowRawValue (a := a) ρ σ D M s₀ Q₀ e s₁ Q₁ f
  let W := compactLowMaskedValue (a := a) ρ σ D M s₀ Q₀ e s₁ Q₁ f
  let X := axisWitness Axes C W₀
  let Y := axisWitness Axes C W
  have hCard : (0:ℝ) < Axes.card := by exact_mod_cast (card_pos.mpr hAxes)
  have hC₀ : 0 ≤ C := by unfold C compactLowWitnessDensity; positivity
  have hcne : C ≠ 0 := hC
  have hm' : (𝔼 Z : MonicDegK K a, (X Z-Y Z)^2) ≤ 2*B^2/(C^2*(qK K:ℝ)^r) :=
    goldbachLow_actual_mask_error Axes hAxes hP hra hk (hr.trans_le hρ) (hr.trans_le hσ)
      hs₀ hQ₀ hs₁ hQ₁ he hf
  have hdiag : (∑ π ∈ Axes, 𝔼 Z : MonicDegK K a, (W₀ π Z-C)^2) ≤
      (Axes.card:ℝ)*(B+C)^2 := by
    calc
      _ ≤ ∑ _π ∈ Axes,(B+C)^2 := by
        apply sum_le_sum
        intro π hπ
        have hAll : (univ : Finset (MonicDegK K a)).Nonempty :=
          ⟨⟨Polynomial.X^a,(monic_X (R := K)).pow _,by simp⟩,mem_univ _⟩
        rw [← expect_const hAll ((B+C)^2)]
        apply expect_le_expect
        intro Z _
        have hz : |W₀ π Z| ≤ B :=
          goldbachLow_two_conductor_raw_cap (hP π hπ).1 (hP π hπ).2.2.2 hk
            (hr.trans_le hρ) (hr.trans_le hσ) hs₀ hQ₀ hs₁ hQ₁ he hf Z
        have hy : |W₀ π Z-C| ≤ B+C := by
          rw [sub_eq_add_neg]
          exact (abs_add_le _ _).trans (by rw [abs_neg,abs_of_nonneg hC₀]; exact add_le_add hz le_rfl)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hy _
      _ = _ := by simp
  have hvar : (𝔼 Z : MonicDegK K a, (X Z-1)^2) ≤ (B+C)^2/((Axes.card:ℝ)*C^2) := by
    have hEq := compactLow_unmasked_variance (ρ := ρ) (σ := σ) Axes hAxes
      (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩) hr hm hM hD hρ hσ hne hfit hC e f
    change (𝔼 Z : MonicDegK K a, (X Z-1)^2) =
      (∑ π ∈ Axes, 𝔼 Z : MonicDegK K a, (W₀ π Z-C)^2) / ((Axes.card:ℝ)*C)^2 at hEq
    rw [hEq]
    exact (div_le_div_of_nonneg_right hdiag (sq_nonneg _)).trans_eq (by field_simp)
  calc
    _ ≤ 𝔼 Z : MonicDegK K a, (2*(X Z-1)^2 + 2*(X Z-Y Z)^2) := by
      apply expect_le_expect
      intro z _
      change (Y z-1)^2 ≤ 2*(X z-1)^2 + 2*(X z-Y z)^2
      nlinarith only [sq_nonneg ((X z-1)+(X z-Y z))]
    _ = 2*(𝔼 Z : MonicDegK K a, (X Z-1)^2) + 2*(𝔼 Z : MonicDegK K a, (X Z-Y Z)^2) := by
      simp only [expect_add_distrib,← mul_expect]
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left hvar (by norm_num))
      (mul_le_mul_of_nonneg_left hm' (by norm_num))).trans_eq (by ring)
end
end SuperPolyChar2.Gap

namespace SuperPolyChar2.Gap
variable [Lag]
open Part64 (coeffTrace)

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part50SwanBridge SuperPolyChar2.Part63 SuperPolyChar2.Part32a
open scoped Classical BigOperators

noncomputable section
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]
noncomputable local instance LowThickTailfintypeMonicDegK (L : Type*) [Field L] [Fintype L] (i : ℕ) : Fintype (MonicDegK L i) := fintypeMonicDegK L i


open Part64 (goldbachLowThickSet goldbachLow_nonmonic_thick_count)
set_option maxHeartbeats 4000000 in
theorem goldbachLow_even_thick_mean {a r k u H : ℕ} {π s Q b : K[X]}
    (hp : π.IsMonicOfDegree r) (hs : s.Monic) (hQ : Q.Monic) (hk : r+a=2*k+1)
    (hb : b.IsMonicOfDegree (2*s.natDegree+Q.natDegree+a+gapN))
    (hTrace : coeffTrace π ≠ lowForbiddenTrace Q b)
    (hc : IsCoprime (axisD (π*Q) b) Q) (hsu : s.natDegree ≤ u)
    (hku : 3*u ≤ k) (hHu : 3*u ≤ H) (hfit : s.natDegree+Q.natDegree+rise+2*u ≤ k) :
    (𝔼 U : MonicDegK K k,
      if H < (sqfullPartK (longConductor π s Q b U.val)).natDegree then (1:ℝ) else 0) ≤
        ((k+1:ℕ):ℝ)/(qK K:ℝ)^(u-s.natDegree) := by
  let S := (univ : Finset (MonicDegK K k)).filter
    fun U => H < (sqfullPartK (longConductor π s Q b U.val)).natDegree
  let T := goldbachLowThickSet s Q (axisD (π*Q) b) k u
  have hsub : S ⊆ T := by
    intro U hU
    obtain ⟨hne,hdeg,_⟩ := goldbachLow_even_conductor hp hs hQ hb hk hTrace U
    obtain ⟨_,hV⟩ := mem_filter.mp hU
    refine mem_filter.mpr ⟨mem_univ _,hne,hHu.trans_lt hV,?_⟩
    intro P _ _ hdiv
    change P^2 ∣ longConductor π s Q b U.val at hdiv
    have h := natDegree_le_of_dvd hdiv hne
    rw [natDegree_pow,hdeg] at h
    omega
  have ht := (card_le_card hsub).trans (goldbachLow_nonmonic_thick_count hs hc hsu hku)
  rw [expect_eq_sum_div_card,← sum_filter,sum_const,nsmul_eq_mul,mul_one,
    card_univ,card_monicDegK,Nat.cast_pow]
  have hq : (0:ℝ) < qK K := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
  have hcN : (S.card:ℝ) ≤ ((k+1:ℕ):ℝ)*(qK K:ℝ)^(k+s.natDegree-u) := by exact_mod_cast ht
  refine (div_le_div_of_nonneg_right hcN (by positivity)).trans_eq ?_
  have heq : (qK K:ℝ)^k =
      (qK K:ℝ)^(k+s.natDegree-u)*(qK K:ℝ)^(u-s.natDegree) := by
    rw [← pow_add]
    congr 1
    omega
  rw [heq]
  field_simp

end
end SuperPolyChar2.Gap
