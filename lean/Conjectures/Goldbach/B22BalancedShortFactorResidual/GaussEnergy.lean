import Conjectures.Goldbach.B22BalancedShortFactorResidual.DivisorPrimeSupport

section

open Finset Filter
open scoped Classical Topology

namespace B22BalancedTargetDivisorMass

noncomputable section

open B22BalancedDivisorPrimeSupport B22BalancedAffineDensity
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

/-- The actual target's divisor harmonic weights grow more slowly than
any fixed positive power of its logarithm. -/
theorem target_divisor_harmonic_sublog (r : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (∑ g ∈ n.divisors, (g.divisors.card : ℝ)^r/(g : ℝ)) ≤ C*(logScale n)^η := by
  obtain ⟨A,hA,hEuler⟩ := restricted_divisor_harmonic_bound r
  obtain ⟨B,hTarget⟩ := reciprocal_divisor_primes_mertens
  let C := Real.exp (A*(B+Real.log 2))
  refine ⟨C,Real.exp_pos _,?_⟩
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlow := hlog.eventually (eventually_ge_atTop (4 : ℝ))
  have hsmall := (isLittleO_log_rpow_rpow_atTop A hη).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [eventually_ge_atTop (4 : ℕ),hlow,hlog.eventually hsmall] with n hn hL hSmall
  let L := Real.log (n : ℝ)
  change 4 ≤ L at hL
  let J := ⌈L⌉₊+2
  have hL₀ : 0 < L := by linarith
  have hLn : 1 ≤ L := by linarith
  have hn₀ : 0 < n := by omega
  have hJ : (J : ℝ) ≤ 2*L := by
    have hh := Nat.ceil_lt_add_one hL₀.le
    dsimp only [J]
    push_cast
    linarith
  have hJ₂ : (2 : ℝ) ≤ J := by
    exact_mod_cast (show 2 ≤ J from Nat.le_add_left _ _)
  have hJ₀ : (0 : ℝ) < J := by linarith
  have hJL := Real.log_le_log hJ₀ hJ
  rw [Real.log_mul (by norm_num) hL₀.ne'] at hJL
  have hLogL : 0 < Real.log L := Real.log_pos (by linarith)
  have hLogJ : 0 < Real.log (J : ℝ) := Real.log_pos (by linarith)
  have hJlog : Real.log (J : ℝ) ≤ 2*Real.log L := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ L by linarith)
    linarith
  have hJlog₂ := Real.log_le_log hLogJ hJlog
  rw [Real.log_mul (by norm_num) hLogL.ne'] at hJlog₂
  have hPr := hTarget n hn
  change (∑ p ∈ n.primeFactors, (1 : ℝ)/(p : ℝ)) ≤ Real.log (Real.log (J : ℝ))+B at hPr
  have hEuler' := hEuler (β := 0) (V := 0) le_rfl (by norm_num) n.primeFactors n.divisors
    (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    (fun d hd => Nat.mem_factoredNumbers_iff_primeFactors_subset.mpr
      ⟨(Nat.pos_of_mem_divisors hd).ne',Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hn₀.ne'⟩)
    (fun d hd => by
      rw [Real.exp_zero]
      exact_mod_cast (Nat.pos_of_mem_divisors hd))
  have hPower : (Real.log L)^A ≤ L^η := by
    change ‖(Real.log L)^A‖ ≤ 1*‖L^η‖ at hSmall
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hLogL.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hL₀.le _),one_mul] using hSmall
  calc
    _ ≤ Real.exp (A*∑ p ∈ n.primeFactors, (1 : ℝ)/(p : ℝ)) := by
      simpa only [neg_zero,zero_mul,zero_sub,zero_add,Real.rpow_neg_one,one_div] using hEuler'
    _ ≤ Real.exp (A*(Real.log (Real.log L)+Real.log 2+B)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (by linarith only [hJlog₂,hPr]) hA
    _ = C*(Real.log L)^A := by
      rw [Real.rpow_def_of_pos hLogL]
      dsimp only [C]
      rw [← Real.exp_add]
      congr 1; ring
    _ ≤ C*L^η := mul_le_mul_of_nonneg_left hPower (Real.exp_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hL₀.le (by unfold L logScale; linarith) hη.le) (Real.exp_nonneg _)

end
end B22BalancedTargetDivisorMass

end

section

open Finset Filter
open scoped Classical Topology

namespace B22BalancedUnmarkedCoverMass

noncomputable section

open B22BalancedUnmarkedPrimeCover B22BalancedDivisorPrimeSupport B22BalancedTiltedPrefix
open B22BalancedPrimeProduct B22BalancedAffineDensity
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux
open ErdosStraus.PrimeEstimates.Mertens

theorem reciprocal_union_le (S T : Finset ℕ) :
    (∑ p ∈ S ∪ T, (1 : ℝ)/(p : ℝ)) ≤ (∑ p ∈ S, (1 : ℝ)/(p : ℝ))+(∑ p ∈ T, (1 : ℝ)/(p : ℝ)) := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun p _ => by positivity)

theorem reciprocal_biUnion_le (I : Finset ℕ) (S : ℕ → Finset ℕ) :
    (∑ p ∈ I.biUnion S, (1 : ℝ)/(p : ℝ)) ≤ ∑ i ∈ I, ∑ p ∈ S i, (1 : ℝ)/(p : ℝ) := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [biUnion_insert,sum_insert hi]
    exact (reciprocal_union_le _ _).trans (add_le_add_right ih _)

private theorem band_endpoint_log {ε : ℝ} {n i : ℕ} (h : 2 ≤ (Real.log (n : ℝ))^(ε/8)) :
    let W := (2 : ℝ)^i*(Real.log (n : ℝ))^(ε/8)
    2 ≤ ⌊markBoundary ε n i⌋₊ ∧ W/2 ≤ Real.log ((⌊markBoundary ε n i⌋₊ : ℕ) : ℝ) ∧
      Real.log ((⌊markBoundary ε n i⌋₊ : ℕ) : ℝ) ≤ W := by
  intro W
  have h2 : 1 ≤ (2 : ℝ)^i := one_le_pow₀ (by norm_num)
  have hW : 2 ≤ W := h.trans (le_mul_of_one_le_left (by linarith) h2)
  obtain ⟨h₀,_,h₁,h₂⟩ := exp_floor_bounds hW
  exact ⟨h₀,h₁,h₂⟩

/-- The prime reciprocal mass of one marked band stays bounded uniformly.
The proof handles the integer endpoints used by the exact mark reading. -/
theorem markedPrimeBand_reciprocal_bound :
    ∃ C > (0 : ℝ), ∀ {ε : ℝ} {n i : ℕ}, 2 ≤ (Real.log (n : ℝ))^(ε/8) →
      (∑ p ∈ markedPrimeBand ε n i, (1 : ℝ)/(p : ℝ)) ≤ C := by
  obtain ⟨M,hM,hInt⟩ := mertens_prime_interval
  refine ⟨Real.log 4+M,by positivity,fun {ε n i} h => ?_⟩
  let A := ⌊markBoundary ε n i⌋₊
  let B := ⌊markBoundary ε n (i+1)⌋₊
  let W := (2 : ℝ)^i*(Real.log (n : ℝ))^(ε/8)
  obtain ⟨hA,hA₁,hA₂⟩ := band_endpoint_log (i := i) h
  obtain ⟨hB,hB₁,hB₂⟩ := band_endpoint_log (i := i+1) h
  have hAB : A ≤ B := by
    apply Nat.floor_mono
    unfold markBoundary
    apply Real.exp_le_exp.mpr
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (by norm_num))
      (by linarith)
  have hlogA : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < A by omega))
  have hlogB : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hBw : Real.log (B : ℝ) ≤ 2*W := by
    refine hB₂.trans_eq ?_
    dsimp only [W]
    rw [pow_succ]
    ring
  have hW : W/2 ≤ Real.log (A : ℝ) := hA₁
  have hRatio : Real.log (B : ℝ)/Real.log (A : ℝ) ≤ 4 :=
    (div_le_iff₀ hlogA).mpr (by linarith)
  have hh := Real.log_le_log (div_pos hlogB hlogA) hRatio
  rw [Real.log_div hlogB.ne' hlogA.ne'] at hh
  have hI := (abs_le.mp (hInt A B hA hAB)).2
  change (∑ p ∈ intervalPrimes A B, (1 : ℝ)/(p : ℝ)) ≤ _
  linarith

/-- The small primes, true target primes, and finitely many hit intervals
are charged separately in the actual prime cover of an unmarked factor. -/
theorem unmarkedCover_reciprocal_bound :
    ∃ C > (0 : ℝ), ∀ {ε : ℝ} {n : ℕ}, 4 ≤ n → 2 ≤ (Real.log (n : ℝ))^(ε/8) →
      ∀ I : Finset ℕ,
        (∑ p ∈ unmarkedPrimeCover ε n I, (1 : ℝ)/(p : ℝ)) ≤
          (ε/8)*Real.log (Real.log (n : ℝ))+
            Real.log (Real.log ((⌈Real.log (n : ℝ)⌉₊+2 : ℕ) : ℝ))+ C*(1+(I.card : ℝ)) := by
  obtain ⟨E,hE,hM⟩ := mertensSecond
  obtain ⟨B,hB⟩ := reciprocal_divisor_primes_mertens
  obtain ⟨D,hD,hBand⟩ := markedPrimeBand_reciprocal_bound
  let M := |mertensSecondConstant|+E/Real.log 2
  let C := 1+M+|B|+D
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM₀ : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨C,by dsimp only [C]; positivity,fun {ε n} hn hlog I => ?_⟩
  let Z := ⌊markBoundary ε n 0⌋₊
  let L := Real.log (n : ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  obtain ⟨hZ,_,hZu⟩ := band_endpoint_log (i := 0) hlog
  have hZp : (2 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hZl : Real.log 2 ≤ Real.log (Z : ℝ) := Real.log_le_log (by norm_num) hZp
  have hm := hM (Z : ℝ) hZp
  rw [Nat.floor_natCast] at hm
  have hMerr := (abs_le.mp (hm.trans (div_le_div_of_nonneg_left hE.le hl hZl))).2
  have hZlog : Real.log (Z : ℝ) ≤ L^(ε/8) := by simpa only [pow_zero,one_mul] using hZu
  have hZlog₂ := Real.log_le_log (hl.trans_le hZl) hZlog
  rw [Real.log_rpow hL] at hZlog₂
  have hFirst : (∑ p ∈ primesUpTo Z, (1 : ℝ)/(p : ℝ)) ≤ (ε/8)*Real.log L+M := by
    change primeReciprocalSum Z ≤ _
    dsimp only [M]
    linarith [le_abs_self mertensSecondConstant]
  have hLast : (∑ p ∈ I.biUnion (markedPrimeBand ε n), (1 : ℝ)/(p : ℝ)) ≤ (I.card : ℝ)*D := by
    refine ((reciprocal_biUnion_le I (markedPrimeBand ε n)).trans (sum_le_sum fun i _ =>
      hBand (i := i) hlog)).trans_eq ?_
    rw [sum_const,nsmul_eq_mul]
  have hPr := hB n hn
  unfold unmarkedPrimeCover
  refine (reciprocal_union_le _ _).trans ?_
  refine (add_le_add (reciprocal_union_le _ _) hLast).trans ?_
  rw [show ⌊markBoundary ε n 0⌋₊ = Z by rfl]
  refine (add_le_add (add_le_add hFirst hPr) le_rfl).trans ?_
  dsimp only [C]
  have hPos : 0 ≤ (M+|B|+1)*(I.card : ℝ) := by positivity
  nlinarith only [le_abs_self B,hPos,hD.le]

end
end B22BalancedUnmarkedCoverMass

end

section

open Finset Filter
open scoped Classical Topology

namespace B22BalancedSmoothCoverHarmonic

noncomputable section

open B22BalancedUnmarkedPrimeCover B22BalancedUnmarkedCoverMass B22BalancedDivisorPrimeSupport
open B22BalancedSieveError
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

def coveredSmoothFactors (ε : ℝ) (k n N : ℕ) : Finset ℕ :=
  (Ioc 0 N).filter (fun f =>
    (∀ p ∈ f.primeFactors, p ≤ lastMarkCutoff ε n) ∧
      ∃ I ⊆ range (markIndexCount (Real.log (n : ℝ)) ε),
        I.card < 6*k ∧ f.primeFactors ⊆ unmarkedPrimeCover ε n I)

theorem actual_smooth_factor_mem {ε : ℝ} {k n N a f : ℕ} (hn : 0 < n)
    (hf : 0 < f) (hN : f ≤ N) (hfa : f ∣ a)
    (hZ : ∀ p ∈ f.primeFactors, p ≤ lastMarkCutoff ε n) (hu : shortUnmarked ε k n a) :
    f ∈ coveredSmoothFactors ε k n N := by
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hf,hN⟩,hZ,unmarked_smooth_prime_cover hn hfa hZ hu⟩

private theorem sum_union_le_nonneg (S T : Finset ℕ) (F : ℕ → ℝ) (hF : ∀ x, 0 ≤ F x) :
    (∑ x ∈ S ∪ T, F x) ≤ (∑ x ∈ S, F x)+(∑ x ∈ T,F x) := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun x _ => hF x)

private theorem sum_biUnion_le_nonneg {α : Type*} [DecidableEq α]
    (S : Finset α) (T : α → Finset ℕ) (F : ℕ → ℝ) (hF : ∀ x, 0 ≤ F x) :
    (∑ x ∈ S.biUnion T, F x) ≤ ∑ i ∈ S, ∑ x ∈ T i, F x := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [biUnion_insert,sum_insert hi]
    exact (sum_union_le_nonneg _ _ _ hF).trans (add_le_add_right ih _)

set_option maxHeartbeats 2200000 in
/-- All smooth components allowed by the unmarked condition have only a
small harmonic divisor mass. Its dependence on the marker parameter
`ε` is explicit; the number of marks contributes only log-log powers. -/
theorem covered_smooth_harmonic :
    ∃ A ≥ (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ k : ℕ, ∀ η : ℝ, 0 < η →
      ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ N : ℕ,
        (∑ f ∈ coveredSmoothFactors ε k n N, (f.divisors.card : ℝ)/(f : ℝ)) ≤
          C*(Real.log (n : ℝ))^(A*ε/8+η) := by
  obtain ⟨A,hA,hEuler⟩ := restricted_divisor_harmonic_bound 1
  obtain ⟨B,hB,hCover⟩ := unmarkedCover_reciprocal_bound
  refine ⟨A,hA,fun ε hε hε' k η hη => ?_⟩
  let l := Real.log 2
  let d := (6*k : ℕ)
  let C₀ := Real.exp (A*(Real.log 2+B*(1+(d : ℝ))))
  let C₁ := (d+1 : ℕ)*(2*(1+1/l))^d
  let C := C₀*C₁
  have hl : 0 < l := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp only [C,C₀,C₁]; positivity
  refine ⟨C,hC,?_⟩
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlogL := Real.tendsto_log_atTop.comp hlog
  have hw := (tendsto_rpow_atTop (show 0 < ε/8 by positivity)).comp hlog
  have hLittle := (isLittleO_log_rpow_rpow_atTop ((d : ℝ)+A) hη).bound (by norm_num : (0 : ℝ) < 1)
  filter_upwards [eventually_ge_atTop (4 : ℕ),hlog.eventually (eventually_ge_atTop (4 : ℝ)),
    hlogL.eventually (eventually_ge_atTop (1 : ℝ)),hw.eventually (eventually_ge_atTop (2 : ℝ)),
    hlog.eventually hLittle] with n hn hL hLogL hW hSmall N
  let L := Real.log (n : ℝ)
  let J := ⌈L⌉₊+2
  let M := markIndexCount L ε
  let I := (range M).powerset.filter (fun i => i.card < d)
  let G (f : ℕ) := (f.divisors.card : ℝ)/(f : ℝ)
  let F (i : Finset ℕ) := (Ioc 0 N).filter (fun f => f.primeFactors ⊆ unmarkedPrimeCover ε n i)
  change 4 ≤ L at hL
  change 1 ≤ Real.log L at hLogL
  have hL₀ : 0 < L := by linarith
  have hLogL₀ : 0 < Real.log L := by linarith
  have hm : (M : ℝ) ≤ (Real.log L)/l := by
    have hz : 0 ≤ (1/2-ε/4)*Real.log L/l :=
      div_nonneg (mul_nonneg (by linarith) hLogL₀.le) hl.le
    have hM : (M : ℝ) ≤ (1/2-ε/4)*Real.log L/l := Nat.floor_le hz
    exact hM.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_left hLogL₀.le (by linarith)) hl.le)
  have hFact (i : Finset ℕ) (hi : i ∈ I) (f : ℕ) (hf : f ∈ F i) :
      f ∈ Nat.factoredNumbers (unmarkedPrimeCover ε n i) :=
    Nat.mem_factoredNumbers_iff_primeFactors_subset.mpr ⟨(mem_Ioc.mp (mem_filter.mp hf).1).1.ne',
      (mem_filter.mp hf).2⟩
  have hJ : (J : ℝ) ≤ 2*L := by
    have h := Nat.ceil_lt_add_one hL₀.le
    dsimp only [J]
    push_cast
    linarith
  have hJr : (2 : ℝ) ≤ J := by exact_mod_cast (show 2 ≤ J from Nat.le_add_left _ _)
  have hJ₀ : 0 < (J : ℝ) := by linarith
  have hJlog : 0 < Real.log (J : ℝ) := Real.log_pos (by linarith)
  have hBoundJ : Real.log (Real.log (J : ℝ)) ≤ Real.log 2+Real.log (Real.log L) := by
    have h1 := Real.log_le_log hJ₀ hJ
    rw [Real.log_mul (by norm_num) hL₀.ne'] at h1
    have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ L by linarith)
    have h := Real.log_le_log hJlog (show Real.log (J : ℝ) ≤ 2*Real.log L by linarith)
    rwa [Real.log_mul (by norm_num) hLogL₀.ne'] at h
  have hPart (i : Finset ℕ) (hi : i ∈ I) :
      (∑ f ∈ F i, G f) ≤ C₀*L^(A*ε/8)*(Real.log L)^A := by
    have hPr := hCover hn hW i
    have hi' : (i.card : ℝ) ≤ d := by exact_mod_cast (mem_filter.mp hi).2.le
    have hPC : (∑ p ∈ unmarkedPrimeCover ε n i, (1 : ℝ)/(p : ℝ)) ≤
        (ε/8)*Real.log L+Real.log 2+Real.log (Real.log L)+B*(1+(d : ℝ)) := by
      have h := mul_le_mul_of_nonneg_left (add_le_add_left hi' 1) hB.le
      change (∑ p ∈ unmarkedPrimeCover ε n i, (1 : ℝ)/(p : ℝ)) ≤ _ at hPr
      linarith
    have hMass := hEuler (β := 0) (V := 0) le_rfl (by norm_num) (unmarkedPrimeCover ε n i) (F i)
      (fun p hp => by
        rcases mem_union.mp hp with h | h
        · rcases mem_union.mp h with h | h
          · exact (ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo.mp h).1
          · exact Nat.prime_of_mem_primeFactors h
        · obtain ⟨j,hj,h⟩ := mem_biUnion.mp h
          exact (markedPrimeBand_mem.mp h).1)
      (hFact i hi) (fun f hf => by
        rw [Real.exp_zero]
        exact_mod_cast (mem_Ioc.mp (mem_filter.mp hf).1).1)
    calc
      _ ≤ Real.exp (A*∑ p ∈ unmarkedPrimeCover ε n i, (1 : ℝ)/(p : ℝ)) := by
        simpa only [G,pow_one,neg_zero,zero_mul,zero_sub,zero_add,Real.rpow_neg_one,one_div] using hMass
      _ ≤ Real.exp (A*((ε/8)*Real.log L+Real.log 2+Real.log (Real.log L)+B*(1+(d : ℝ)))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hPC hA)
      _ = _ := by
        dsimp only [C₀]
        rw [Real.rpow_def_of_pos hL₀,Real.rpow_def_of_pos hLogL₀,← Real.exp_add,← Real.exp_add]
        congr 1; ring
  have hSub : coveredSmoothFactors ε k n N ⊆ I.biUnion F := by
    intro f hf
    obtain ⟨hI,_,i,hi,hic,hp⟩ := mem_filter.mp hf
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_powerset.mpr hi,hic⟩,mem_filter.mpr ⟨hI,hp⟩⟩
  have hIcard : (I.card : ℝ) ≤ C₁*(Real.log L)^d := by
    let Y : ℝ := 2*(max 1 (range M).card : ℕ)
    have hCard : (I.card : ℝ) ≤ ∑ i ∈ (range M).powerset.filter (fun i => i.card ≤ d), (2 : ℝ)^i.card := by
      calc
        _ = ∑ _i ∈ I, (1 : ℝ) := by rw [sum_const,nsmul_eq_mul,mul_one]
        _ ≤ ∑ i ∈ I, (2 : ℝ)^i.card := sum_le_sum fun _ _ => one_le_pow₀ (by norm_num)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg
          (fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.le⟩)
          (fun _ _ _ => by positivity)
    have hY : Y ≤ (2*(1+1/l))*Real.log L := by
      dsimp only [Y]
      rw [Nat.cast_max,card_range,Nat.cast_one]
      have h1 : (1 : ℝ) ≤ (1+1/l)*Real.log L :=
        (le_add_of_nonneg_right (by positivity : 0 ≤ 1/l)).trans
          (le_mul_of_one_le_right (by positivity) hLogL)
      have h2 : (M : ℝ) ≤ (1+1/l)*Real.log L := by
        refine hm.trans ?_
        rw [add_mul,one_mul,div_eq_inv_mul (Real.log L) l,one_div]
        exact le_add_of_nonneg_left hLogL₀.le
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (max_le h1 h2) (by norm_num : (0 : ℝ) ≤ 2)
    refine (hCard.trans (powerset_prefix_error (range M) d)).trans ?_
    calc
      _ ≤ ((d+1 : ℕ) : ℝ)*((2*(1+1/l))*Real.log L)^d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by dsimp [Y]; positivity) hY _) (by positivity)
      _ = _ := by dsimp only [C₁]; rw [mul_pow,mul_assoc]
  have hSL : (Real.log L)^((d : ℝ)+A) ≤ L^η := by
    change ‖(Real.log L)^((d : ℝ)+A)‖ ≤ 1*‖L^η‖ at hSmall
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hLogL₀.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hL₀.le _),one_mul] using hSmall
  change (∑ f ∈ coveredSmoothFactors ε k n N, G f) ≤ _
  calc
    _ ≤ ∑ f ∈ I.biUnion F, G f := sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => by dsimp [G]; positivity
    _ ≤ ∑ i ∈ I, ∑ f ∈ F i, G f := sum_biUnion_le_nonneg I F G (by intro; dsimp [G]; positivity)
    _ ≤ ∑ _i ∈ I, C₀*L^(A*ε/8)*(Real.log L)^A := sum_le_sum hPart
    _ = (I.card : ℝ)*(C₀*L^(A*ε/8)*(Real.log L)^A) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (C₁*(Real.log L)^d)*(C₀*L^(A*ε/8)*(Real.log L)^A) :=
      mul_le_mul_of_nonneg_right hIcard (by dsimp only [C₀]; positivity)
    _ = C*L^(A*ε/8)*(Real.log L)^((d : ℝ)+A) := by
      rw [Real.rpow_add hLogL₀,Real.rpow_natCast]
      dsimp only [C]; ring
    _ ≤ _ := by
      rw [Real.rpow_add hL₀,← mul_assoc]
      exact mul_le_mul_of_nonneg_left hSL (by positivity)

end
end B22BalancedSmoothCoverHarmonic

end

section

open Finset Filter
open scoped Classical Topology

namespace B22BalancedMarkCutoffScale

noncomputable section

open B22BalancedUnmarkedPrimeCover B22BalancedTiltedPrefix
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

private abbrev Δ : ℝ := 1193/14000
private abbrev θ : ℝ := 999/1000

theorem markBoundary_at_last {ε L : ℝ} (hL : 1 ≤ L) (hε : 0 < ε) (hε' : ε < 1) :
    L^(1/2-ε/8)/2 ≤ (2 : ℝ)^(markIndexCount L ε)*L^(ε/8) ∧
      (2 : ℝ)^(markIndexCount L ε)*L^(ε/8) ≤ L^(1/2-ε/8) := by
  let x := (1/2-ε/4)*Real.log L/Real.log 2
  let J := markIndexCount L ε
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx : 0 ≤ x := by
    dsimp only [x]
    exact div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg hL)) h₂.le
  have hJ₁ : (J : ℝ) ≤ x := Nat.floor_le hx
  have hJ₂ : x < (J : ℝ)+1 := Nat.lt_floor_add_one _
  have hP : Real.exp (x*Real.log 2) = L^(1/2-ε/4) := by
    rw [Real.rpow_def_of_pos hL₀]
    congr 1
    dsimp only [x]
    field_simp <;> ring
  have hlow := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hJ₁ h₂.le)
  have hup := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hJ₂ h₂)
  rw [hP,Real.exp_nat_mul,Real.exp_log (by norm_num)] at hlow
  rw [hP,add_mul,Real.exp_add,Real.exp_nat_mul,Real.exp_log (by norm_num)] at hup
  simp only [one_mul,Real.exp_log (by norm_num : (0 : ℝ)<2)] at hup
  have hEq : L^(1/2-ε/4)*L^(ε/8) = L^(1/2-ε/8) := by
    rw [← Real.rpow_add hL₀]
    congr 1; ring
  constructor
  · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    have h := mul_le_mul_of_nonneg_right hup.le (show 0 ≤ L^(ε/8) by positivity)
    rw [hEq] at h
    exact h.trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_right hlow (by positivity)).trans_eq hEq

/-- The exact integer cutoff at the end of the last marker, with bounds
uniform over all sufficiently large targets. -/
theorem lastMarkCutoff_scale {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∀ᶠ n : ℕ in atTop, let L := Real.log (n : ℝ)
      1000 ≤ lastMarkCutoff ε n ∧
      L^(1/2-ε/8)/4 ≤ Real.log (lastMarkCutoff ε n : ℝ) ∧
      Real.log (lastMarkCutoff ε n : ℝ) ≤ L^(1/2-ε/8) ∧
      L^(1/4 : ℝ) ≤ Real.log (lastMarkCutoff ε n : ℝ) ∧
      Real.log (lastMarkCutoff ε n : ℝ) ≤ L := by
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hx := (tendsto_rpow_atTop (show 0 < (1/2-ε/8)-1/4 by linarith)).comp hlog
  have hy := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).comp hlog
  filter_upwards [hlog.eventually (eventually_ge_atTop (1 : ℝ)),
    hx.eventually (eventually_ge_atTop (4 : ℝ)),hy.eventually (eventually_ge_atTop (1000 : ℝ))] with
    n hL hx hy L
  change 1 ≤ L at hL
  change 4 ≤ L^((1/2-ε/8)-1/4) at hx
  change 1000 ≤ L^(1/4 : ℝ) at hy
  have hL₀ : 0 < L := by linarith
  let J := markIndexCount L ε
  let W := (2 : ℝ)^J*L^(ε/8)
  obtain ⟨hJ₁,hJ₂⟩ := markBoundary_at_last hL hε hε'
  have hquarter : L^(1/4 : ℝ) ≤ L^(1/2-ε/8)/4 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    have h := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ L^(1/4 : ℝ))
    rw [← Real.rpow_add hL₀,show (1/4 : ℝ)+((1/2-ε/8)-1/4)=1/2-ε/8 by ring] at h
    exact h
  have hW : 2 ≤ W := by
    have h := hquarter
    change L^(1/2-ε/8)/2 ≤ W at hJ₁
    linarith
  obtain ⟨hZ,_,hZ₁,hZ₂⟩ := exp_floor_bounds hW
  change W/2 ≤ Real.log (lastMarkCutoff ε n : ℝ) at hZ₁
  change Real.log (lastMarkCutoff ε n : ℝ) ≤ W at hZ₂
  have hlow : L^(1/2-ε/8)/4 ≤ Real.log (lastMarkCutoff ε n : ℝ) := by
    have h : L^(1/2-ε/8)/2 ≤ W := hJ₁
    exact (show L^(1/2-ε/8)/4 ≤ W/2 by linarith only [h]).trans hZ₁
  have hWg := hquarter.trans hlow
  have hlarge : 1000 ≤ lastMarkCutoff ε n := by
    have hz := Real.exp_le_exp.mpr (hy.trans hWg)
    rw [Real.exp_log (by exact_mod_cast (show 0<lastMarkCutoff ε n by exact zero_lt_two.trans_le hZ))] at hz
    exact_mod_cast (show (1000 : ℝ) ≤ lastMarkCutoff ε n by linarith [Real.add_one_le_exp (1000 : ℝ)])
  exact ⟨hlarge,hlow,hZ₂.trans hJ₂,hWg,
    hZ₂.trans (hJ₂.trans (Real.rpow_le_self_of_one_le hL (by linarith)))⟩

/-- The numerical short-mass reserve left by the rough first moment. -/
theorem rough_first_moment_scale_budget {ε W K L : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1/1000) (hL : 1 ≤ L)
    (hW : L^(1/2-ε/8)/4 ≤ W) (hK : L^θ/2 ≤ K) :
    (1/W)*(K/W)^(-Δ)*L^(2/100000 : ℝ) ≤ 8*L^(-271/500 : ℝ) := by
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hW₀ : 0 < W := (by positivity : 0 < L^(1/2-ε/8)/4).trans_le hW
  have hK₀ : 0 < K := (by positivity : 0 < L^θ/2).trans_le hK
  have hKpow : K^(-Δ) ≤ 2*L^(-θ*Δ) := by
    calc
      _ ≤ (L^θ/2)^(-Δ) := Real.rpow_le_rpow_of_nonpos (by positivity) hK (by norm_num)
      _ = (2 : ℝ)^Δ*L^(-θ*Δ) := by
        rw [Real.div_rpow (Real.rpow_nonneg hL₀.le _) (by norm_num),← Real.rpow_mul hL₀.le,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),div_inv_eq_mul,mul_comm]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)
  have hWpow : W^(Δ-1) ≤ 4*L^((1/2-ε/8)*(Δ-1)) := by
    calc
      _ ≤ (L^(1/2-ε/8)/4)^(Δ-1) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hW (by norm_num)
      _ = (4 : ℝ)^(1-Δ)*L^((1/2-ε/8)*(Δ-1)) := by
        rw [Real.div_rpow (Real.rpow_nonneg hL₀.le _) (by norm_num),← Real.rpow_mul hL₀.le,
          show Δ-1 = -(1-Δ) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
          div_inv_eq_mul,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)
  have he : (1/W)*(K/W)^(-Δ) = K^(-Δ)*W^(Δ-1) := by
    rw [Real.div_rpow hK₀.le hW₀.le,Real.rpow_neg hW₀.le,div_inv_eq_mul,
      sub_eq_add_neg,Real.rpow_add hW₀,Real.rpow_neg_one,one_div]
    ring
  rw [he]
  calc
    _ ≤ (2*L^(-θ*Δ)*(4*L^((1/2-ε/8)*(Δ-1))))*L^(2/100000 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hKpow hWpow (by positivity) (by positivity)) (by positivity)
    _ = 8*L^(-θ*Δ+(1/2-ε/8)*(Δ-1)+2/100000) := by
      rw [Real.rpow_add hL₀,Real.rpow_add hL₀]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.rpow_le_rpow_of_exponent_le hL
      norm_num [θ,Δ] at *
      linarith

end
end B22BalancedMarkCutoffScale

end

section

open Finset Filter
open scoped Classical Topology

namespace B22BalancedLargeSmoothTail

noncomputable section

open B22BalancedMarkCutoffScale B22BalancedUnmarkedPrimeCover B22BalancedDivisorPrimeSupport
open ErdosStraus.PrimeEstimates.Mertens

set_option maxHeartbeats 1600000 in
/-- Uniform harmonic divisor tail for the exact small-prime component. -/
theorem large_smooth_tail_harmonic {ε η : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ T : Finset ℕ,
      (∀ f ∈ T, 0 < f ∧ (n : ℝ)^(1/100 : ℝ) ≤ (f : ℝ) ∧
        ∀ p ∈ f.primeFactors, p ≤ lastMarkCutoff ε n) →
      (∑ f ∈ T, (f.divisors.card : ℝ)/(f : ℝ)) ≤ (Real.log (n : ℝ))^(-η) := by
  obtain ⟨A,hA,hEuler⟩ := restricted_divisor_harmonic_bound 1
  obtain ⟨B,hB,hM⟩ := mertensSecond
  let C := |mertensSecondConstant|+B/Real.log 2
  let D := A*Real.exp 1
  let E := D+η+D*C+1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hE : 0 < E := by dsimp only [E]; positivity
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog := Real.tendsto_log_atTop.comp hlog
  have hSmall := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (by norm_num : (0 : ℝ) < 1/2)).bound
    (show 0 < 1/(100*E) by positivity)
  filter_upwards [lastMarkCutoff_scale hε hε',hlog.eventually (eventually_ge_atTop (16 : ℝ)),
    hloglog.eventually (eventually_ge_atTop (1 : ℝ)),hlog.eventually hSmall,
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).comp hlog).eventually (eventually_ge_atTop (2 : ℝ)),
    eventually_ge_atTop (1 : ℕ)] with n hMark hL hLogL hSmall hLfour hn T hT
  let L := Real.log (n : ℝ)
  let Z := lastMarkCutoff ε n
  let W := Real.log (Z : ℝ)
  let β := W⁻¹
  change 16 ≤ L at hL
  change 1 ≤ Real.log L at hLogL
  obtain ⟨hZ,_,hWu,hWl,hWL⟩ := hMark
  have hL₀ : 0 < L := by linarith
  have hLn : 1 ≤ L := by linarith
  have hW₂ : 2 ≤ W := hLfour.trans hWl
  have hW₀ : 0 < W := by linarith
  have hWmax : W ≤ L^(1/2 : ℝ) := hWu.trans (Real.rpow_le_rpow_of_exponent_le hLn (by linarith))
  have hβ : 0 ≤ β := inv_nonneg.mpr hW₀.le
  have hβ' : β ≤ 1/2 := (inv_anti₀ (by norm_num : (0 : ℝ) < 2) hW₂).trans_eq (by norm_num)
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let S := primesUpTo Z
  have hF (f : ℕ) (hf : f ∈ T) : f ∈ Nat.factoredNumbers S := by
    refine Nat.mem_factoredNumbers_iff_primeFactors_subset.mpr ⟨(hT f hf).1.ne',?_⟩
    exact fun p hp => mem_primesUpTo.mpr ⟨Nat.prime_of_mem_primeFactors hp,(hT f hf).2.2 p hp⟩
  have hV (f : ℕ) (hf : f ∈ T) : Real.exp (L/100) ≤ f := by
    have h := (hT f hf).2.1
    rw [Real.rpow_def_of_pos hn₀,show Real.log (n : ℝ)*(1/100)=L/100 by dsimp only [L]; ring] at h
    exact h
  have hEuler' := hEuler (β := β) (V := L/100) hβ hβ' S T (fun _ hp => (mem_primesUpTo.mp hp).1) hF hV
  have hZ' : (2 : ℝ) ≤ Z := by exact_mod_cast (show 2 ≤ Z by omega)
  have hZlog : Real.log 2 ≤ W := Real.log_le_log (by norm_num) hZ'
  have hM' := hM (Z : ℝ) hZ'
  rw [Nat.floor_natCast] at hM'
  have hPr : primeReciprocalSum Z ≤ Real.log L+C := by
    have h := (abs_le.mp (hM'.trans (div_le_div_of_nonneg_left hB.le hlog2 hZlog))).2
    have hwLog := Real.log_le_log hW₀ hWL
    change primeReciprocalSum Z-(Real.log W+mertensSecondConstant) ≤ _ at h
    dsimp only [C]
    linarith [le_abs_self mertensSecondConstant]
  have hpw (p : ℕ) (hp : p ∈ S) : (p : ℝ)^(β-1) ≤ Real.exp 1*((1 : ℝ)/(p : ℝ)) := by
    have hp' := (mem_primesUpTo.mp hp).1
    have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp'.pos
    have h := Real.log_le_log hp₀ (show (p : ℝ) ≤ Z by exact_mod_cast (mem_primesUpTo.mp hp).2)
    have hB := mul_le_mul_of_nonneg_left h hβ
    have he : β*W=1 := inv_mul_cancel₀ hW₀.ne'
    change β*Real.log (p : ℝ) ≤ β*W at hB
    rw [he] at hB
    rw [sub_eq_add_neg,Real.rpow_add hp₀,Real.rpow_neg_one,one_div,Real.rpow_def_of_pos hp₀]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have hS : A*∑ p ∈ S, (p : ℝ)^(β-1) ≤ D*(Real.log L+C) := by
    have h := mul_le_mul_of_nonneg_left (sum_le_sum hpw) hA
    rw [← mul_sum,← mul_assoc] at h
    exact h.trans (mul_le_mul_of_nonneg_left hPr hD)
  have hStrong : -β*(L/100) ≤ -(L^(1/2 : ℝ))/100 := by
    have h := (mul_le_mul_of_nonneg_left hWmax (inv_nonneg.mpr hW₀.le))
    rw [inv_mul_cancel₀ hW₀.ne'] at h
    have hdiv : L^(1/2 : ℝ) ≤ β*L := by
      refine (le_mul_of_one_le_left (by positivity : 0 ≤ L^(1/2 : ℝ)) h).trans_eq ?_
      rw [mul_assoc,← Real.rpow_add hL₀,show (1/2 : ℝ)+1/2=1 by ring,Real.rpow_one]
    linarith
  have hSmall' : E*Real.log L ≤ L^(1/2 : ℝ)/100 := by
    change ‖(Real.log L)^1‖ ≤ (1/(100*E))*‖L^(1/2 : ℝ)‖ at hSmall
    rw [Real.rpow_one,Real.norm_of_nonneg (by linarith : 0 ≤ Real.log L),
      Real.norm_of_nonneg (Real.rpow_nonneg hL₀.le _)] at hSmall
    have ht := mul_le_mul_of_nonneg_left hSmall hE.le
    have he : E*(1/(100*E)*L^(1/2 : ℝ)) = L^(1/2 : ℝ)/100 := by field_simp
    rwa [he] at ht
  have hExp : -β*(L/100)+A*∑ p ∈ S, (p : ℝ)^(β-1) ≤ Real.log L*(-η) := by
    have hD₀ : 0 ≤ D*C := mul_nonneg hD hC
    change E*Real.log L ≤ L^(1/2 : ℝ)/100 at hSmall'
    dsimp only [E] at hSmall'
    have h := mul_nonneg hD₀ (sub_nonneg.mpr hLogL)
    nlinarith only [hS,hStrong,hSmall',h,hLogL]
  calc
    _ ≤ Real.exp (-β*(L/100)+A*∑ p ∈ S, (p : ℝ)^(β-1)) := by simpa only [pow_one] using hEuler'
    _ ≤ _ := (Real.exp_le_exp.mpr hExp).trans_eq (Real.rpow_def_of_pos hL₀ _).symm

end
end B22BalancedLargeSmoothTail

end

section

open Finset Filter
open scoped Classical Topology

namespace B22BalancedDoubleAssembly

noncomputable section

open B22BalancedDoubleMass B22BalancedTargetDivisorMass
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

private theorem power_tail_beats_log :
    ∀ᶠ n : ℕ in atTop, (n : ℝ)^(-1/200 : ℝ) ≤ (logScale n)^(-2 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1/200)).bound
    (by norm_num : (0 : ℝ) < 1/4)
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp hn
  filter_upwards [hn.eventually h,hlog.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_ge_atTop (1 : ℕ)] with n hnT hL hn'
  change 1 ≤ Real.log (n : ℝ) at hL
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hlog₀ : 0 ≤ Real.log (n : ℝ) := by linarith
  have hscale : logScale n ≤ 2*Real.log (n : ℝ) := by unfold logScale; linarith
  change ‖(Real.log (n : ℝ))^(2 : ℝ)‖ ≤ (1/4 : ℝ)*‖(n : ℝ)^(1/200 : ℝ)‖ at hnT
  rw [Real.rpow_two,Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hn₀.le _)] at hnT
  have hr : (logScale n)^2 ≤ (n : ℝ)^(1/200 : ℝ) := by
    refine (pow_le_pow_left₀ (zero_le_one.trans (one_le_logScale n)) hscale 2).trans ?_
    nlinarith
  rw [show (-1/200 : ℝ) = -(1/200) by ring,Real.rpow_neg hn₀.le,Real.rpow_neg
    (zero_le_one.trans (one_le_logScale n)),Real.rpow_two]
  exact inv_anti₀ (by positivity [one_le_logScale n]) hr

set_option maxHeartbeats 1700000 in
/-- The final two-sided assembly after the one-sided absolute short masses
have been proved. It retains the prescribed exponent in the frozen block. -/
theorem double_blocks_of_short_masses (unmarked : ℕ → ℕ → Prop)
    (hShort : ∃ B > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ i g : ℕ,
      0 < g → (g : ℝ) ≤ (n : ℝ)^(1/100 : ℝ) →
      reciprocalShortMass unmarked n i g ≤
        B*(g.divisors.card : ℝ)/(g : ℝ)*(logScale n)^(-27/50 : ℝ)) :
    uniformBlockBound (-1-7/100) (doubleUnmarkedPrimeBlock unmarked) := by
  obtain ⟨A,hA,hAffine⟩ := double_unmarked_gcd_mass
  obtain ⟨B,hB,hMass⟩ := hShort
  obtain ⟨C,hC,hDiv⟩ := target_divisor_harmonic_sublog 2 (by norm_num : (0 : ℝ) < 1/1000)
  obtain ⟨D,hD,hLarge⟩ := double_mass_large_gcd
  let K := A*(B^2*C+D)
  have hK : 0 < K := by dsimp only [K]; positivity
  have hAll : ∀ᶠ n : ℕ in atTop, ∀ i : ℕ × ℕ,
      ‖doubleUnmarkedPrimeBlock unmarked n i‖ ≤ K*(n : ℝ)*(logScale n)^(-1-7/100 : ℝ) := by
    filter_upwards [hAffine,hMass,hDiv,power_tail_beats_log,eventually_ge_atTop (1 : ℕ)] with
      n hAffine hMass hDiv hTail hn i
    let L := logScale n
    let p (g : ℕ) := (g : ℝ) ≤ (n : ℝ)^(1/100 : ℝ)
    let S := n.divisors.filter p
    let T := n.divisors.filter (fun g => ¬p g)
    let f (g : ℕ) := (g : ℝ)*reciprocalShortMass unmarked n i.1 g*reciprocalShortMass unmarked n i.2 g
    have hL : 1 ≤ L := one_le_logScale n
    have hL₀ : 0 < L := zero_lt_one.trans_le hL
    have hSmall : (∑ g ∈ S, f g) ≤ (B^2*C)*L^(-1079/1000 : ℝ) := by
      have hPoint (g : ℕ) (hg : g ∈ S) :
          f g ≤ (B^2*L^(-27/25 : ℝ))*((g.divisors.card : ℝ)^2/(g : ℝ)) := by
        have hg₀ := Nat.pos_of_mem_divisors (mem_filter.mp hg).1
        have hgp : (0 : ℝ) < g := by exact_mod_cast hg₀
        have hgp' := (mem_filter.mp hg).2
        let M := B*(g.divisors.card : ℝ)/(g : ℝ)*L^(-27/50 : ℝ)
        have hM : 0 ≤ M := by dsimp only [M]; positivity
        change (g : ℝ)*reciprocalShortMass unmarked n i.1 g*reciprocalShortMass unmarked n i.2 g ≤ _
        refine (mul_le_mul (mul_le_mul_of_nonneg_left (hMass i.1 g hg₀ hgp') hgp.le)
          (hMass i.2 g hg₀ hgp') (reciprocalShortMass_nonneg _ _ _ _) (mul_nonneg hgp.le hM)).trans_eq ?_
        have hp : L^(-27/50 : ℝ)*L^(-27/50 : ℝ) = L^(-27/25 : ℝ) := by
          rw [← Real.rpow_add hL₀]; norm_num
        change (g : ℝ)*M*M = _
        dsimp only [M]
        rw [← hp]
        field_simp <;> ring
      calc
        _ ≤ ∑ g ∈ S, (B^2*L^(-27/25 : ℝ))*((g.divisors.card : ℝ)^2/(g : ℝ)) := sum_le_sum hPoint
        _ ≤ (B^2*L^(-27/25 : ℝ))*(C*L^(1/1000 : ℝ)) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left
            ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans hDiv)
            (by positivity)
        _ = _ := by
          rw [show (B^2*L^(-27/25 : ℝ))*(C*L^(1/1000 : ℝ)) =
            (B^2*C)*(L^(-27/25 : ℝ)*L^(1/1000 : ℝ)) by ring,← Real.rpow_add hL₀]
          norm_num
    have hBig : (∑ g ∈ T, f g) ≤ D*L^(-1079/1000 : ℝ) := by
      have h := hLarge n hn unmarked i
      simp only [T,p,not_le]
      exact h.trans (mul_le_mul_of_nonneg_left (hTail.trans
        (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))) hD.le)
    have hSum : (∑ g ∈ n.divisors, f g) ≤ (B^2*C+D)*L^(-1079/1000 : ℝ) := by
      rw [← sum_filter_add_sum_filter_not n.divisors p f]
      exact (add_le_add hSmall hBig).trans_eq (by ring)
    calc
      _ ≤ A*(n : ℝ)*L^(3/1000 : ℝ)*(∑ g ∈ n.divisors, f g) := hAffine unmarked i
      _ ≤ A*(n : ℝ)*L^(3/1000 : ℝ)*((B^2*C+D)*L^(-1079/1000 : ℝ)) :=
        mul_le_mul_of_nonneg_left hSum (by positivity)
      _ = K*(n : ℝ)*L^(-1076/1000 : ℝ) := by
        rw [show A*(n : ℝ)*L^(3/1000 : ℝ)*((B^2*C+D)*L^(-1079/1000 : ℝ)) =
          K*(n : ℝ)*(L^(3/1000 : ℝ)*L^(-1079/1000 : ℝ)) by dsimp only [K]; ring,
          ← Real.rpow_add hL₀]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hAll
  exact ⟨K,hK,N,fun n hn _ i _ => hN n hn i⟩

end
end B22BalancedDoubleAssembly

end

/-! ## The estimate on the block with both short factors unmarked -/

section

open Finset Filter
open scoped Classical Topology

namespace B22BalancedUnmarkedShortMass

noncomputable section

open B22BalancedShortWindowScales B22BalancedShortMassFactors B22BalancedSmoothCoverHarmonic
open B22BalancedLargeSmoothTail B22BalancedDoubleAssembly B22BalancedDoubleMass
open B22BalancedMarkCutoffScale B22BalancedUnmarkedPrimeCover B22BalancedRoughFirstMoment
open B22BalancedDivisorMoments B22BalancedRoughMoment B22BalancedInverseTilt B22BalancedExactBlocks
open B22BalancedSmoothFactorSplit
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

private theorem cutoff_abs_le_divisors (D y : ℕ) :
    |cutoffMoebius D y| ≤ (y.divisors.card : ℝ) := by
  unfold cutoffMoebius
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ h ∈ y.divisors.filter (fun h => h ≤ D), (1 : ℝ) :=
      sum_le_sum fun h _ => by
        rw [abs_neg]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := h))
    _ ≤ ∑ h ∈ y.divisors, (1 : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => zero_le_one)
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one]

private theorem crude_rough_prefix :
    ∃ C > (0 : ℝ), ∃ j : ℕ, ∀ n : ℕ, 1 ≤ Real.log (n : ℝ) →
      ∀ Z X D : ℕ, X ≤ n →
        (∑ y ∈ roughPrefix Z X, |cutoffMoebius D y|) ≤ C*(X : ℝ)*(Real.log (n : ℝ))^j := by
  obtain ⟨A,hA,j,hD⟩ := divisor_moment_bound 1
  refine ⟨2*A*3^j,by positivity,j,fun n hn Z X D hX => ?_⟩
  by_cases h : X=0
  · subst X
    simp [roughPrefix,Ioc_eq_empty_of_le (le_rfl (a := (0 : ℕ))),zero_mul]
  have hX₀ := Nat.pos_of_ne_zero h
  have hX1 : 1 ≤ X := hX₀
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hX' : ((X+1 : ℕ) : ℝ) ≤ 2*(n : ℝ) := by
    push_cast
    linarith [show (X : ℝ) ≤ n by exact_mod_cast hX]
  have hn₀ : 0 < (n : ℝ) := (show (0 : ℝ) < X by positivity).trans_le (by exact_mod_cast hX)
  have hLog := Real.log_le_log (show (0 : ℝ) < (X+1 : ℕ) by positivity) hX'
  rw [Real.log_mul (by norm_num) hn₀.ne'] at hLog
  have hScale : 1+Real.log ((X+1 : ℕ) : ℝ) ≤ 3*Real.log (n : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hTerm := hD (X+1) (by omega)
  simp only [pow_one] at hTerm
  calc
    _ ≤ ∑ y ∈ roughPrefix Z X, (y.divisors.card : ℝ) := sum_le_sum fun y _ => cutoff_abs_le_divisors D y
    _ ≤ ∑ y ∈ Ioc 0 (X+1), (y.divisors.card : ℝ) :=
      sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans (Ioc_subset_Ioc_right (Nat.le_succ _)))
        (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ A*((X+1 : ℕ) : ℝ)*(1+Real.log ((X+1 : ℕ) : ℝ))^j := hTerm
    _ ≤ A*(2*(X : ℝ))*(3*Real.log (n : ℝ))^j := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left (by push_cast; linarith) hA.le)
        (pow_le_pow_left₀ (by positivity [Real.log_natCast_nonneg (X+1)]) hScale _) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow]; ring

private abbrev σ : ℝ := 1/100000

private theorem short_rough_log_budget {ε W K L : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1/1000) (hL : 1 ≤ L)
    (hW : L^(1/2-ε/8)/4 ≤ W) (hK : L^(999/1000 : ℝ)/2 ≤ K) :
    (1/W)*(K/W)^(-1193/14000 : ℝ)*L^(2*σ) ≤ 8*L^(-271/500 : ℝ) := by
  rw [show 2*σ = (2/100000 : ℝ) by norm_num [σ],
    show (-1193/14000 : ℝ) = -(1193/14000) by ring]
  exact rough_first_moment_scale_budget (ε := ε) (W := W) (K := K) (L := L) hε hε' hL hW hK

private theorem short_logScale_comparison {n : ℕ} (hL : 1 ≤ Real.log (n : ℝ)) :
    (Real.log (n : ℝ))^(-27/50 : ℝ) ≤ 2*(logScale n)^(-27/50 : ℝ) := by
  have hLogp : 0 < logScale n := zero_lt_one.trans_le (one_le_logScale n)
  have hLog : logScale n/2 ≤ Real.log (n : ℝ) := by unfold logScale; linarith only [hL]
  calc
    _ ≤ (logScale n/2)^(-27/50 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (div_pos hLogp (by norm_num)) hLog (by norm_num)
    _ = (2 : ℝ)^(27/50 : ℝ)*(logScale n)^(-27/50 : ℝ) := by
      rw [Real.div_rpow hLogp.le (by norm_num)]
      rw [show (2 : ℝ)^(-27/50 : ℝ) = ((2 : ℝ)^(27/50 : ℝ))⁻¹ by
        rw [show (-27/50 : ℝ) = -(27/50) by ring, Real.rpow_neg (by norm_num)]]
      rw [div_inv_eq_mul,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num))
      (Real.rpow_nonneg hLogp.le _)

set_option maxHeartbeats 12000000 in
/-- For a single sufficiently small choice of the marking exponent, the
original short weights on every unmarked dyadic window have the bound
needed by the original two-sided gcd assembly. -/
theorem actual_unmarked_short_mass :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ k : ℕ,
      ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ i g : ℕ,
        0 < g → (g : ℝ) ≤ (n : ℝ)^(1/100 : ℝ) →
        reciprocalShortMass (shortUnmarked ε k) n i g ≤
          C*(g.divisors.card : ℝ)/(g : ℝ)*(logScale n)^(-27/50 : ℝ) := by
  obtain ⟨Acoef,hCoef,hCover⟩ := covered_smooth_harmonic
  let ε : ℝ := min (1/1000) ((1/1000)/(Acoef+1))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hεsmall : ε ≤ 1/1000 := min_le_left _ _
  have hε₁ : ε < 1 := hεsmall.trans_lt (by norm_num)
  have hεBudget : Acoef*ε/8+1/2000 ≤ (1/1000 : ℝ) := by
    have h : ε*(Acoef+1) ≤ 1/1000 := (le_div_iff₀ (by positivity : 0 < Acoef+1)).mp (min_le_right _ _)
    nlinarith
  refine ⟨ε,hε,hε₁,fun k => ?_⟩
  obtain ⟨B,hB,hBcover⟩ := hCover ε hε hε₁ k (1/2000) (by norm_num)
  obtain ⟨R,hR,hRough⟩ := rough_short_first_moment (α := 1/4) (σ := σ) (by norm_num) (by norm_num)
  obtain ⟨E,hE,j,hCrude⟩ := crude_rough_prefix
  have hLarge := large_smooth_tail_harmonic (η := (j : ℝ)+1) hε hε₁ (by positivity)
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hKlarge := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 499/1000)).comp hlog).eventually
    (eventually_ge_atTop (2 : ℝ))
  let C := 4*(8*R*B+E)
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  filter_upwards [hBcover,hlog.eventually hRough,hLarge,short_prefix_scales_eventually,
    lastMarkCutoff_scale hε hε₁,hKlarge,hlog.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_ge_atTop (1 : ℕ)] with n hBcover hRough hLarge hWindow hZScale hKlarge hL hn i g hg hgn
  let L := Real.log (n : ℝ)
  let Z := lastMarkCutoff ε n
  let W := Real.log (Z : ℝ)
  let U := shortUnmarked ε k
  let S := (unmarkedShorts U n i).filter (fun a => g ∣ a)
  let A : ℕ := 2^i
  let F := coveredSmoothFactors ε k n (2*A)
  change 1 ≤ L at hL
  change 2 ≤ L^(499/1000 : ℝ) at hKlarge
  obtain ⟨hZ,hWlo,hWhi,hWL,hLW⟩ := hZScale
  obtain ⟨K,hKl,hKu,hRough⟩ := hRough
  have hn₀ : 0 < n := Nat.succ_le_iff.mp hn
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hZp : (0 : ℝ) < Z := by exact_mod_cast (show 0 < Z by omega)
  have hW₀ : 0 < W := (Real.rpow_pos_of_pos hL₀ (1/4)).trans_le hWL
  have hZK : Z ≤ K := by
    have hh := mul_le_mul_of_nonneg_left hKlarge (by positivity : 0 ≤ L^(1/2 : ℝ))
    rw [← Real.rpow_add hL₀,show (1/2 : ℝ)+499/1000 = 999/1000 by norm_num] at hh
    have hWmax : W ≤ L^(1/2 : ℝ) := hWhi.trans (Real.rpow_le_rpow_of_exponent_le hL (by linarith))
    have h := hWmax.trans (((le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr hh).trans hKl)
    have hk : (0 : ℝ) < K := by by_contra! h0; rw [le_antisymm h0 (Nat.cast_nonneg _),Real.log_zero] at h; linarith
    exact_mod_cast (Real.log_le_log_iff hZp hk).mp h
  by_cases hNE : S.Nonempty
  · have hSNE := hNE.mono (filter_subset _ _)
    obtain ⟨hA₀,hA₁,hSbound⟩ := unmarked_short_box_range U n i hSNE
    have hA : 0 < A := by dsimp only [A]; positivity
    let H (f : ℕ) := if (f : ℝ) ≤ (n : ℝ)^(1/100 : ℝ) then 8*R*L^(-271/500 : ℝ) else E*L^j
    have hH (f : ℕ) (_ : f ∈ F) : 0 ≤ H f := by
      dsimp only [H]
      split_ifs <;> positivity
    have hF (f : ℕ) (hf : f ∈ F) : 0 < f := (mem_Ioc.mp (mem_filter.mp hf).1).1
    have hS (a : ℕ) (ha : a ∈ S) : A ≤ a ∧ a ≤ 2*A := hSbound a (mem_filter.mp ha).1
    have hRep (a : ℕ) (ha : a ∈ S) : ∃ f ∈ F, ∃ y ∈ roughPrefix Z (2*A/(g*f)), a=g*f*y := by
      obtain ⟨haU,hga⟩ := mem_filter.mp ha
      obtain ⟨haI,haI',haUn⟩ := mem_filter.mp haU
      have haa : 0 < a := (Nat.zero_le _).trans_lt (mem_Ioc.mp haI).1
      have haq : 0 < a/g := Nat.div_pos (Nat.le_of_dvd haa hga) hg
      obtain ⟨f,y,hfp,hyp,he,hfZ,hyZ⟩ := smooth_rough_factorization Z haq
      have hgf : a=g*f*y := by rw [mul_assoc,← he,Nat.mul_div_cancel' hga]
      have hfa : f ∣ a := ⟨g*y,by rw [hgf]; ring⟩
      have hFmax : f ≤ 2*A := (Nat.le_of_dvd haa hfa).trans (hS a ha).2
      have hF' := actual_smooth_factor_mem hn₀ hfp hFmax hfa hfZ haUn
      have hymax : y ≤ 2*A/(g*f) :=
        (Nat.le_div_iff_mul_le (Nat.mul_pos hg hfp)).mpr (by rw [mul_comm,← hgf]; exact (hS a ha).2)
      exact ⟨f,hF',y,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hyp,hymax⟩,hyZ⟩,hgf⟩
    have hPrefix (f : ℕ) (hf : f ∈ F) (d : ℕ) (hd : d ∈ (g*f).divisors) :
        (∑ y ∈ roughPrefix Z (2*A/(g*f)), |cutoffMoebius (cutoff n/d) y|) ≤
          (2*(A : ℝ)/((g : ℝ)*(f : ℝ)))*H f := by
      let X := 2*A/(g*f)
      have hX₀ : (X : ℝ) ≤ 2*(A : ℝ)/((g : ℝ)*(f : ℝ)) := by
        simpa only [Nat.cast_mul,Nat.cast_ofNat,X] using (real_div_rounding (2*A) (g*f)
          (Nat.mul_pos hg (hF f hf))).1
      by_cases hSmall : (f : ℝ) ≤ (n : ℝ)^(1/100 : ℝ)
      · have h := hWindow A g f d hg (hF f hf) (Nat.pos_of_mem_divisors hd) (Nat.dvd_of_mem_divisors hd)
          hA₀ hA₁ hgn hSmall
        have hR' : (∑ y ∈ roughPrefix Z X, |cutoffMoebius (cutoff n/d) y|) ≤
            R*((X : ℝ)/W)*(Real.log (K : ℝ)/W)^(-1193/14000 : ℝ)*L^(2*σ) :=
          hRough Z X (cutoff n/d) hZ hZK hWL hLW h.1 h.2.1 h.2.2.1 h.2.2.2
        have hbudget : (1/W)*(Real.log (K : ℝ)/W)^(-1193/14000 : ℝ)*L^(2*σ) ≤
            8*L^(-271/500 : ℝ) := short_rough_log_budget (ε := ε) (W := W) (K := Real.log (K : ℝ)) (L := L)
              hε hεsmall hL hWlo hKl
        have hrw : (X : ℝ)/W*(Real.log (K : ℝ)/W)^(-1193/14000 : ℝ)*L^(2*σ) ≤
            (X : ℝ)*(8*L^(-271/500 : ℝ)) := by
          calc
            _ = (X : ℝ)*((1/W)*(Real.log (K : ℝ)/W)^(-1193/14000 : ℝ)*L^(2*σ)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hbudget (Nat.cast_nonneg _)
        have hR'' : (∑ y ∈ roughPrefix Z X, |cutoffMoebius (cutoff n/d) y|) ≤
            (X : ℝ)*(8*R*L^(-271/500 : ℝ)) := by
          refine hR'.trans ?_
          rw [show R*((X : ℝ)/W)*(Real.log (K : ℝ)/W)^(-1193/14000 : ℝ)*L^(2*σ) =
            R*((X : ℝ)/W*(Real.log (K : ℝ)/W)^(-1193/14000 : ℝ)*L^(2*σ)) by ring]
          exact (mul_le_mul_of_nonneg_left hrw hR.le).trans_eq (by ring)
        rw [show H f=8*R*L^(-271/500 : ℝ) from ite_eq_left hSmall]
        exact hR''.trans (mul_le_mul_of_nonneg_right hX₀ (by positivity))
      · have hXn : X ≤ n := by
          have h : (2*A : ℝ) ≤ (n : ℝ) := by
            have hLarge' : (2 : ℝ) ≤ (n : ℝ)^(2/3 : ℝ) := by
              have hLn : (1 : ℝ) ≤ n := by exact_mod_cast hn
              have hD := Real.rpow_le_rpow_of_exponent_le hLn (show (499/1000 : ℝ) ≤ 2/3 by norm_num)
              have hlog' : L ≤ n := Real.log_le_self (show (0 : ℝ) ≤ n by positivity)
              have hLn' := Real.rpow_le_rpow hL₀.le hlog' (by norm_num : (0 : ℝ) ≤ 499/1000)
              exact hKlarge.trans (hLn'.trans hD)
            have hh'' := mul_le_mul_of_nonneg_left hLarge' (show 0 ≤ (n : ℝ)^(1/3 : ℝ) by positivity)
            rw [← Real.rpow_add (by positivity : (0 : ℝ) < n),
              show (1/3 : ℝ)+2/3=1 by norm_num,Real.rpow_one] at hh''
            exact (mul_le_mul_of_nonneg_left hA₁ (by norm_num : (0 : ℝ) ≤ 2)).trans (by
              simpa only [mul_comm (2 : ℝ)] using hh'')
          exact (Nat.div_le_self _ _).trans (by exact_mod_cast h)
        have hc := hCrude n hL Z X (cutoff n/d) hXn
        rw [show H f=E*L^j from ite_eq_right hSmall]
        exact hc.trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hX₀ (by positivity)))
    have hFactor := short_mass_from_factor_prefixes (Z := Z) (n := n) (A := A) (g := g)
      (S := S) (F := F) hA hg hF hS hRep H hH hPrefix
    let p (f : ℕ) := (f : ℝ) ≤ (n : ℝ)^(1/100 : ℝ)
    let Wt (f : ℕ) := (f.divisors.card : ℝ)/(f : ℝ)
    have hSm : (∑ f ∈ F.filter p, Wt f*H f) ≤ 8*R*B*L^(-27/50 : ℝ) := by
      have hFmass : (∑ f ∈ F, Wt f) ≤ B*L^(1/1000 : ℝ) :=
        (hBcover (2*A)).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hL hεBudget) hB.le)
      calc
        _ = (∑ f ∈ F.filter p, Wt f)*(8*R*L^(-271/500 : ℝ)) := by
          rw [sum_mul]
          exact sum_congr rfl fun f hf => by rw [show H f=_ from ite_eq_left (mem_filter.mp hf).2]
        _ ≤ (B*L^(1/1000 : ℝ))*(8*R*L^(-271/500 : ℝ)) := mul_le_mul_of_nonneg_right
          ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by dsimp only [Wt]; positivity)).trans hFmass)
          (by positivity)
        _ ≤ _ := by
          rw [show (B*L^(1/1000 : ℝ))*(8*R*L^(-271/500 : ℝ)) =
            (8*R*B)*(L^(1/1000 : ℝ)*L^(-271/500 : ℝ)) by ring,← Real.rpow_add hL₀]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    have hBg : (∑ f ∈ F.filter (fun f => ¬p f), Wt f*H f) ≤ E*L^(-27/50 : ℝ) := by
      let T := F.filter (fun f => ¬p f)
      have hFmass : (∑ f ∈ T, Wt f) ≤ L^(-((j : ℝ)+1)) := hLarge T (fun f hf =>
        ⟨hF f (mem_filter.mp hf).1,(not_le.mp (mem_filter.mp hf).2).le,
          ((mem_filter.mp (mem_filter.mp hf).1).2).1⟩)
      calc
        _ = (∑ f ∈ T, Wt f)*(E*L^j) := by
          rw [sum_mul]
          exact sum_congr rfl fun f hf => by rw [show H f=_ from ite_eq_right (mem_filter.mp hf).2]
        _ ≤ L^(-((j : ℝ)+1))*(E*L^j) := mul_le_mul_of_nonneg_right hFmass (by positivity)
        _ ≤ _ := by
          rw [← Real.rpow_natCast L j,show L^(-((j : ℝ)+1))*(E*L^(j : ℝ)) =
            E*(L^(-((j : ℝ)+1))*L^(j : ℝ)) by ring,← Real.rpow_add hL₀]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) hE.le
    have hBoth : (∑ f ∈ F, Wt f*H f) ≤ (8*R*B+E)*L^(-27/50 : ℝ) := by
      rw [← sum_filter_add_sum_filter_not F p]
      exact (add_le_add hSm hBg).trans_eq (by ring)
    have hLpower : L^(-27/50 : ℝ) ≤ 2*(logScale n)^(-27/50 : ℝ) :=
      short_logScale_comparison (n := n) hL
    refine hFactor.trans ((mul_le_mul_of_nonneg_left hBoth (by positivity)).trans ?_)
    calc
      _ = ((2*(g.divisors.card : ℝ)/(g : ℝ))*(8*R*B+E))*L^(-27/50 : ℝ) := by ring
      _ ≤ ((2*(g.divisors.card : ℝ)/(g : ℝ))*(8*R*B+E))*(2*(logScale n)^(-27/50 : ℝ)) :=
        mul_le_mul_of_nonneg_left hLpower (by positivity)
      _ = _ := by dsimp only [C]; ring
  · have h0 : S=∅ := not_nonempty_iff_eq_empty.mp hNE
    unfold reciprocalShortMass
    change (∑ a ∈ S, ‖shortWeight n a‖/(a : ℝ)) ≤ _
    rw [h0,sum_empty]
    exact mul_nonneg (by dsimp only [C]; positivity)
      (Real.rpow_nonneg (zero_le_one.trans (one_le_logScale n)) _)

theorem double_unmarked_global_verified :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ k : ℕ,
      uniformBlockBound (-1-7/100) (doubleUnmarkedPrimeBlock (shortUnmarked ε k)) := by
  obtain ⟨ε,hε,hε',h⟩ := actual_unmarked_short_mass
  exact ⟨ε,hε,hε',fun k => double_blocks_of_short_masses (shortUnmarked ε k) (h k)⟩

end
end B22BalancedUnmarkedShortMass

end

section

open Finset MeasureTheory
open scoped Classical FourierTransform SchwartzMap

namespace B22BalancedMellinFactors

noncomputable section

open B22BalancedLowMellin B22BalancedMellinRows

theorem oscillatoryPhase_add (a b t : ℝ) :
    oscillatoryPhase (a+b) t = oscillatoryPhase a t*oscillatoryPhase b t := by
  unfold oscillatoryPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem fourier_shift (ρ : 𝓢(ℝ, ℂ)) (a t : ℝ) :
    (𝓕 (ρ.compSubConstCLM ℂ a) : 𝓢(ℝ, ℂ)) t =
      oscillatoryPhase a t * (𝓕 ρ : 𝓢(ℝ, ℂ)) t := by
  have hshift :=
    integral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun y : ℝ => oscillatoryPhase (y+a) t*ρ y) (-a)
  calc
    _ = ∫ y : ℝ, oscillatoryPhase y t * ρ (y-a) := by
      rw [SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul]
      simp only [SchwartzMap.compSubConstCLM_apply,smul_eq_mul,oscillatoryPhase]
      congr 1
      funext y
      congr 2
      ring
    _ = ∫ y : ℝ, oscillatoryPhase (y+a) t * ρ y := by
      simpa only [← sub_eq_add_neg,sub_add_cancel] using hshift
    _ = _ := by
      simp only [oscillatoryPhase_add,SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul,smul_eq_mul]
      rw [← integral_const_mul]
      congr 1
      funext y
      have he : Complex.exp (↑(-2*Real.pi*y*t)*Complex.I) = oscillatoryPhase y t := by
        unfold oscillatoryPhase
        congr 1
        push_cast
        ring
      rw [he]
      ring

def shiftedPole {ι : Type*} (s : Finset ι) (w : ι → ℂ) (x : ι → ℝ)
    (ρ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  ∑ i ∈ s, w i • ρ.compSubConstCLM ℂ (x i)

theorem shiftedPole_fourier {ι : Type*} (s : Finset ι) (w : ι → ℂ) (x : ι → ℝ)
    (ρ : 𝓢(ℝ, ℂ)) (t : ℝ) :
    (𝓕 (shiftedPole s w x ρ) : 𝓢(ℝ, ℂ)) t =
      (∑ i ∈ s, w i * oscillatoryPhase (x i) t) * (𝓕 ρ : 𝓢(ℝ, ℂ)) t := by
  let L : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) := SchwartzMap.fourierTransformCLM ℂ
  change L (∑ i ∈ s, w i • ρ.compSubConstCLM ℂ (x i)) t = _
  rw [map_sum,sum_mul]
  simp only [map_smul,sum_apply,smul_apply,smul_eq_mul]
  refine sum_congr rfl fun i _ => ?_
  change w i * (𝓕 (ρ.compSubConstCLM ℂ (x i)) : 𝓢(ℝ, ℂ)) t = _
  rw [fourier_shift]
  ring

/-- The logarithmic spectrum of the actual two finite factor rows minus the
continuous long-row pole factors exactly into the short row and the signed
long row. -/
theorem product_rowSpectrum {ι κ : Type*} (s : Finset ι) (u : Finset κ)
    (w : ι → ℂ) (v : κ → ℂ) (x : ι → ℝ) (y : κ → ℝ) (ρ : 𝓢(ℝ, ℂ)) (t : ℝ) :
    rowSpectrum (s ×ˢ u) (fun p => w p.1*v p.2) (fun p => x p.1+y p.2)
        (shiftedPole s w x ρ) t =
      (∑ i ∈ s, w i*oscillatoryPhase (x i) t) * rowSpectrum u v y ρ t := by
  unfold rowSpectrum
  rw [shiftedPole_fourier,mul_sub,sum_product,sum_mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by
    rw [oscillatoryPhase_add]
    ring

end
end B22BalancedMellinFactors

end

section

open Finset Set Filter MeasureTheory
open scoped Classical FourierTransform SchwartzMap Topology

namespace B22BalancedLogEnergy

noncomputable section

open B22BalancedLogPlancherel B22BalancedLowMellin B22BalancedMellinRows B22BalancedMellinTail
open B22BalancedMarked

private theorem compact_derivs_integrable {f : ℝ → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) (j : ℕ) :
    Integrable (iteratedDeriv j f) := by
  have hcmp (k : ℕ) : HasCompactSupport (iteratedDeriv k f) := by
    induction k with
    | zero => simpa using hc
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
  exact (hf.continuous_iteratedDeriv j (by exact_mod_cast (show (j : ℕ∞) ≤ ⊤ from le_top))).integrable_of_hasCompactSupport (hcmp j)

private theorem power_tail_on_Ioi (F : ℝ → ℂ) {j T C : ℝ}
    (hj : 1 < j) (hT : 0 < T) (_hC : 0 ≤ C)
    (hbound : ∀ t ∈ Ioi T, ‖F t‖ ≤ C*t^(-j)) :
    ‖∫ t in Ioi T, F t‖ ≤ C*(T^(1-j)/(j-1)) := by
  have hr : -j < -1 := by linarith
  have hI : IntegrableOn (fun t => C*t^(-j)) (Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt hr hT).const_mul C
  have hAE : ∀ᵐ t ∂volume.restrict (Ioi T), ‖F t‖ ≤ C*t^(-j) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hbound)
  calc
    _ ≤ ∫ t in Ioi T, ‖F t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi T, C*t^(-j) :=
      integral_mono_of_nonneg (.of_forall fun t => norm_nonneg (F t)) hI hAE
    _ = _ := by
      rw [integral_const_mul,integral_Ioi_rpow_of_lt hr hT]
      have h1 : j-1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hj)
      have h2 : -j+1 ≠ 0 := by linarith
      rw [show 1-j = -j+1 by ring]
      field_simp
      ring

private theorem integrated_power_tail (F : ℝ → ℂ) (hi : Integrable F) {j T C : ℝ}
    (hj : 1 < j) (hT : 0 < T) (hC : 0 ≤ C) (hzero : ∀ t, |t| ≤ T → F t = 0)
    (hbound : ∀ t, T < |t| → ‖F t‖ ≤ C*|t|^(-j)) :
    ‖∫ t : ℝ, F t‖ ≤ 2*C*(T^(1-j)/(j-1)) := by
  have hplus : ‖∫ t in Ioi T, F t‖ ≤ C*(T^(1-j)/(j-1)) :=
    power_tail_on_Ioi F hj hT hC (fun t ht => by
      change T < t at ht
      have hp : 0 < t := hT.trans ht
      simpa only [abs_of_pos hp] using hbound t (by simpa only [abs_of_pos hp] using ht))
  have hminus : ‖∫ t in Iic (-T), F t‖ ≤ C*(T^(1-j)/(j-1)) := by
    rw [← integral_comp_neg_Ioi T F]
    apply power_tail_on_Ioi (fun t => F (-t)) hj hT hC
    intro t ht
    change T < t at ht
    have hp : 0 < t := hT.trans ht
    simpa only [abs_neg,abs_of_pos hp] using
      hbound (-t) (by simpa only [abs_neg,abs_of_pos hp] using ht)
  have hdis : Disjoint (Ioi T) (Iic (-T)) := by
    apply Set.disjoint_left.mpr
    intro t ht ht'
    exact (not_le_of_gt (hT.trans ht)) (show t ≤ 0 from ht'.trans (by linarith))
  have hvanish (t : ℝ) (ht : t ∉ Ioi T ∪ Iic (-T)) : F t = 0 := by
    apply hzero t
    rw [Set.mem_union,not_or] at ht
    exact abs_le.mpr ⟨(not_le.mp ht.2).le, not_lt.mp ht.1⟩
  have heq : (∫ t in Ioi T ∪ Iic (-T), F t) = ∫ t : ℝ, F t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hvanish
  rw [← heq, setIntegral_union hdis measurableSet_Iic hi.integrableOn hi.integrableOn]
  exact (norm_add_le _ _).trans ((add_le_add hplus hminus).trans_eq (by ring))

/-- Both Mellin tails for a signed spectrum whose low-frequency part has been
subtracted. -/
theorem inverse_fourier_supported_tail {f : 𝓢(ℝ, ℂ)} {M : ℝ → ℂ} {j : ℕ}
    (hj : 1 < j) (hi : ∀ k ≤ j, Integrable (iteratedDeriv k f))
    {D T : ℝ} (hT : 0 < T) (hD : 0 ≤ D)
    (hMc : Continuous M) (hM : ∀ t, ‖M t‖ ≤ D) (hM₀ : ∀ t, |t| ≤ T → M t = 0) :
    ‖∫ t : ℝ, 𝓕⁻ f t * M t‖ ≤
      2*(fourierDerivativeBudget f j*D)*(T^(1-(j : ℝ))/((j : ℝ)-1)) := by
  let I : ℝ → ℂ := 𝓕⁻ (f : ℝ → ℂ)
  rw [SchwartzMap.fourierInv_coe]
  have hQ : 0 ≤ fourierDerivativeBudget (f : ℝ → ℂ) j := fourierDerivativeBudget_nonneg _ _
  have hF (t : ℝ) (ht : T < |t|) :
      ‖I t*M t‖ ≤ (fourierDerivativeBudget (f : ℝ → ℂ) j*D)*|t|^(-(j : ℝ)) := by
    have hf : ContDiff ℝ j (f : ℝ → ℂ) :=
      f.smooth'.of_le (by exact_mod_cast (show (j : ℕ∞) ≤ ⊤ from le_top))
    have hne : t ≠ 0 := by
      intro hz
      rw [hz,abs_zero] at ht
      linarith
    have hp : ‖I t‖ ≤ fourierDerivativeBudget (f : ℝ → ℂ) j * |t|^(-(j : ℝ)) :=
      inverse_fourier_abs_pow_le hf hi hne
    rw [norm_mul]
    calc
      _ ≤ (fourierDerivativeBudget (f : ℝ → ℂ) j * |t|^(-(j : ℝ)))*D :=
        mul_le_mul hp (hM t) (norm_nonneg (M t)) (mul_nonneg hQ (Real.rpow_nonneg (abs_nonneg _) _))
      _ = _ := by ring
  have hz (t : ℝ) (ht : |t| ≤ T) : I t*M t = 0 := by rw [hM₀ t ht,mul_zero]
  have hi' : Integrable (fun t => I t*M t) := by
    let g : 𝓢(ℝ, ℂ) := 𝓕⁻ f
    have he : (g : ℝ → ℂ) = I := SchwartzMap.fourierInv_coe f
    simp_rw [← he]
    refine (g.integrable.norm.mul_const D).mono' (g.continuous.mul hMc).aestronglyMeasurable
      (.of_forall fun t => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM t) (norm_nonneg _)
  exact integrated_power_tail (fun t => I t*M t) hi' (by exact_mod_cast hj) hT (mul_nonneg hQ hD) hz hF

private def cutoff (T t : ℝ) : ℝ := detBump (4*t/T)

private theorem cutoff_smooth (T : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cutoff T) :=
  detBump_smooth.comp (by fun_prop)

private theorem cutoff_bounds (T t : ℝ) : 0 ≤ cutoff T t ∧ cutoff T t ≤ 1 :=
  detBump_bounds _

private theorem cutoff_one {T t : ℝ} (hT : 0 < T) (ht : |t| ≤ T) : cutoff T t = 1 := by
  apply detBump_one
  rw [abs_div,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),abs_of_pos hT]
  exact (div_le_iff₀ hT).mpr (by linarith)

private theorem cutoff_zero {T t : ℝ} (hT : 0 < T) (ht : t ∉ Icc (-2*T) (2*T)) : cutoff T t = 0 := by
  apply detBump_support
  have ht' : 2*T < |t| := by
    by_contra! h
    obtain ⟨hl,hr⟩ := abs_le.mp h
    exact ht ⟨by linarith,hr⟩
  rw [abs_div,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),abs_of_pos hT]
  exact (le_div_iff₀ hT).mpr (by linarith)

private theorem rowSpectrum_smooth {ι : Type*} (s : Finset ι) (c : ι → ℂ) (y : ι → ℝ)
    (ρ : 𝓢(ℝ, ℂ)) : ContDiff ℝ (⊤ : ℕ∞) (rowSpectrum s c y ρ) := by
  unfold rowSpectrum
  refine (ContDiff.sum fun i _ => contDiff_const.mul ?_).sub (𝓕 ρ : 𝓢(ℝ, ℂ)).smooth'
  unfold oscillatoryPhase
  have hArg : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => -2*Real.pi*t*y i) := by fun_prop
  exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp hArg).mul contDiff_const)

private def cutSpectrum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (y : ι → ℝ) (ρ : 𝓢(ℝ, ℂ))
    {T : ℝ} (hT : 0 < T) : 𝓢(ℝ, ℂ) := by
  let f (t : ℝ) := (cutoff T t : ℂ)*rowSpectrum s c y ρ t
  have hc : HasCompactSupport f := by
    apply isCompact_Icc (a := -2*T) (b := 2*T) |>.of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_Icc
    intro t ht
    by_contra h
    exact ht (by simp [f,cutoff_zero hT h])
  exact hc.toSchwartzMap
    ((Complex.ofRealCLM.contDiff.comp (cutoff_smooth T)).mul (rowSpectrum_smooth s c y ρ))

def spectrumMass {ι : Type*} (s : Finset ι) (c : ι → ℂ) (ρ : 𝓢(ℝ, ℂ)) : ℝ :=
  (∑ i ∈ s, ‖c i‖) + ∫ u : ℝ, ‖ρ u‖

private theorem cutSpectrum_energy {ι : Type*} (s : Finset ι) (c : ι → ℂ) (y : ι → ℝ)
    (ρ : 𝓢(ℝ, ℂ)) {T : ℝ} (hT : 0 < T) :
    (∫ t : ℝ, ‖cutSpectrum s c y ρ hT t‖^2) ≤
      ∫ t in Icc (-2*T) (2*T), ‖rowSpectrum s c y ρ t‖^2 := by
  let G := cutSpectrum s c y ρ hT
  have hlarge (t : ℝ) (ht : t ∉ Icc (-2*T) (2*T)) : ‖G t‖^2 = 0 := by
    change ‖(cutoff T t : ℂ)*rowSpectrum s c y ρ t‖^2 = _
    simp [cutoff_zero hT ht]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-2*T) (2*T)) hlarge]
  apply setIntegral_mono_on (sq_integrable G).integrableOn
    (((rowSpectrum_continuous s c y ρ).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc
  intro t _
  change ‖(cutoff T t : ℂ)*rowSpectrum s c y ρ t‖^2 ≤ _
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (cutoff_bounds T t).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_bounds T t).2

/-- Energy transfer for the exact signed discrete-minus-continuous row.
The only remaining cost is the quantitative derivative budget on the actual
logarithmic test over the specified angular interval. -/
theorem log_row_energy {ι : Type*} (s : Finset ι) (c : ι → ℂ) (y : ι → ℝ) (ρ : 𝓢(ℝ, ℂ))
    {w : ℝ → ℂ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hs : tsupport w ⊆ Icc a b) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hunit : ∀ x, ‖w x‖ ≤ 1) {T R D : ℝ} (hT : 0 < T) (hR : 0 ≤ R) (hD : 0 ≤ D)
    {j : ℕ} (hj : 1 < j)
    (hbudget : ∀ B ∈ Icc (-R) R, fourierDerivativeBudget (logTest w B) j ≤ D) :
    (∫ B in Icc (-R) R, ‖logRow s c y ρ (logTestSchwartz ha hab hs hw B)‖^2) ≤
      2*a⁻¹*(∫ t in Icc (-2*T) (2*T), ‖rowSpectrum s c y ρ t‖^2) +
        4*R*(2*(D*spectrumMass s c ρ)*(T^(1-(j : ℝ))/((j : ℝ)-1)))^2 := by
  let G := cutSpectrum s c y ρ hT
  let g : 𝓢(ℝ, ℂ) := 𝓕⁻ G
  let k := logPullbackSchwartz ha hs hw g
  let M (t : ℝ) := rowSpectrum s c y ρ t - G t
  let E := 2*(D*spectrumMass s c ρ)*(T^(1-(j : ℝ))/((j : ℝ)-1))
  have hmass : 0 ≤ spectrumMass s c ρ := add_nonneg (sum_nonneg fun _ _ => norm_nonneg _)
    (integral_nonneg fun _ => norm_nonneg _)
  have hJ : (0 : ℝ) < (j : ℝ)-1 := sub_pos.mpr (by exact_mod_cast hj)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hM₀ (t : ℝ) (ht : |t| ≤ T) : M t = 0 := by
    change rowSpectrum s c y ρ t - (cutoff T t : ℂ)*rowSpectrum s c y ρ t = 0
    simp [cutoff_one hT ht]
  have hM (t : ℝ) : ‖M t‖ ≤ spectrumMass s c ρ := by
    change ‖rowSpectrum s c y ρ t - (cutoff T t : ℂ)*rowSpectrum s c y ρ t‖ ≤ _
    rw [show rowSpectrum s c y ρ t - (cutoff T t : ℂ)*rowSpectrum s c y ρ t =
      (1-(cutoff T t : ℂ))*rowSpectrum s c y ρ t by ring, norm_mul,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (cutoff_bounds T t).2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(cutoff_bounds T t).1])).trans
      (rowSpectrum_bound s c y ρ t)
  have hMc : Continuous M := (rowSpectrum_continuous s c y ρ).sub G.continuous
  have htest (B : ℝ) (hB : B ∈ Icc (-R) R) :
      ‖logRow s c y ρ (logTestSchwartz ha hab hs hw B)‖^2 ≤ 2*‖(𝓕 k : 𝓢(ℝ, ℂ)) B‖^2+2*E^2 := by
    let f := logTestSchwartz ha hab hs hw B
    let fᵢ : 𝓢(ℝ, ℂ) := 𝓕⁻ f
    have htail :=
      inverse_fourier_supported_tail (f := f) hj (fun l _ =>
        compact_derivs_integrable f.smooth' (logTest_hasCompactSupport ha hab hs B) l)
        hT hmass hMc hM hM₀
    change ‖∫ t : ℝ, fᵢ t * M t‖ ≤ _ at htail
    have htE : ‖∫ t : ℝ, fᵢ t*M t‖ ≤ E := htail.trans
      (by dsimp only [E]; gcongr; exact hbudget B hB)
    have hlow (t : ℝ) : (fᵢ t*G t) + (fᵢ t*M t) = fᵢ t*rowSpectrum s c y ρ t := by dsimp [M]; ring
    have h1 : Integrable (fun t => fᵢ t*G t) := by
      refine (fᵢ.integrable.norm.mul_const (SchwartzMap.seminorm ℝ 0 0 G)).mono'
        (fᵢ.continuous.mul G.continuous).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (G.norm_le_seminorm ℝ t) (norm_nonneg _)
    have h2 : Integrable (fun t => fᵢ t*M t) := by
      refine (fᵢ.integrable.norm.mul_const (spectrumMass s c ρ)).mono'
        (fᵢ.continuous.mul hMc).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hM t) (norm_nonneg _)
    have hsplt : logRow s c y ρ f = (𝓕 k : 𝓢(ℝ, ℂ)) B + ∫ t : ℝ, fᵢ t*M t := by
      rw [logRow_eq_pairing]
      change (∫ t : ℝ, fᵢ t*rowSpectrum s c y ρ t) = _
      simp_rw [← hlow]
      rw [integral_add h1 h2,SchwartzMap.fourier_coe]
      congr 1
      exact low_pairing_identity ha hab hs hw G B
    change ‖logRow s c y ρ f‖^2 ≤ _
    rw [hsplt]
    have hle := (norm_add_le ((𝓕 k : 𝓢(ℝ, ℂ)) B) (∫ t : ℝ, fᵢ t*M t)).trans
      (add_le_add_right htE ‖(𝓕 k : 𝓢(ℝ, ℂ)) B‖)
    exact (pow_le_pow_left₀ (norm_nonneg _) hle _).trans (by
      nlinarith [sq_nonneg (‖(𝓕 k : 𝓢(ℝ, ℂ)) B‖-E)])
  have hLe : (∫ B : ℝ, ‖(𝓕 k : 𝓢(ℝ, ℂ)) B‖^2) ≤
      a⁻¹*(∫ t in Icc (-2*T) (2*T), ‖rowSpectrum s c y ρ t‖^2) := by
    rw [SchwartzMap.fourier_coe]
    exact (log_inverse_fourier_energy ha hs hw hunit G).trans
      (mul_le_mul_of_nonneg_left (cutSpectrum_energy s c y ρ hT) (by positivity))
  have hint := sq_integrable (𝓕 k : 𝓢(ℝ, ℂ))
  have hvol : (∫ _B in Icc (-R) R, 2*E^2) = 4*R*E^2 := by
    rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith)]
    ring
  calc
    _ ≤ ∫ B in Icc (-R) R, 2*‖(𝓕 k : 𝓢(ℝ, ℂ)) B‖^2+2*E^2 := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
        ((hint.const_mul 2).integrableOn.add (integrableOn_const isCompact_Icc.measure_ne_top))
      exact (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall htest)
    _ = 2*(∫ B in Icc (-R) R, ‖(𝓕 k : 𝓢(ℝ, ℂ)) B‖^2)+4*R*E^2 := by
      rw [integral_add (hint.const_mul 2).integrableOn (integrableOn_const isCompact_Icc.measure_ne_top),
        integral_const_mul,hvol]
    _ ≤ _ := by
      have H := (setIntegral_le_integral (s := Icc (-R) R) hint (Eventually.of_forall fun _ => sq_nonneg _)).trans hLe
      have HH := mul_le_mul_of_nonneg_left H (by norm_num : (0 : ℝ) ≤ 2)
      rw [← mul_assoc] at HH
      exact add_le_add HH (le_refl (4*R*E^2))

end
end B22BalancedLogEnergy

end

section

open Finset MeasureTheory Set
open scoped Classical FourierTransform SchwartzMap

namespace B22BalancedGaussLogRow

noncomputable section

open B22BalancedCharacterLayers B22BalancedPhysicalProjection B22BalancedMellinRows
open B22BalancedLowMellin B22BalancedMellinFactors B22BalancedLogEnergy B22BalancedMellinTail

local instance (r : ℕ) : Fintype (ZMod r)ˣ := Fintype.ofFinite _

/-- The discrete coefficients for a whole original arc numerator after
reducing the actual short-factor gcd. -/
def gaussAtoms {r : ℕ} [NeZero r] {ι κ : Type*} (a : ι → (ZMod r)ˣ)
    (p : κ → (ZMod r)ˣ) (w : ι → ℂ) (v : κ → ℂ) (c : (ZMod r)ˣ) :
    ι × κ → ℂ :=
  fun j => ZMod.stdAddChar ((a j.1 : ZMod r)*(c : ZMod r)*(p j.2 : ZMod r))*w j.1*v j.2

/-- The entire continuous atom is the principal Gauss coefficient times the
original finite short row applied to the long continuous pole. -/
def gaussPole {r : ℕ} [NeZero r] {ι : Type*} (s : Finset ι)
    (w : ι → ℂ) (x : ι → ℝ) (ρ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  (gaussSum (1 : DirichletCharacter ℂ r) ZMod.stdAddChar/(r.totient : ℂ)) • shiftedPole s w x ρ

def longError {r : ℕ} [NeZero r] {κ : Type*} (S : Finset κ) (p : κ → (ZMod r)ˣ)
    (v : κ → ℂ) (y : κ → ℝ) (ρ : 𝓢(ℝ, ℂ)) (t : ℝ) (χ : DirichletCharacter ℂ r) : ℂ :=
  rowSpectrum S (fun j => v j*χ (p j : ZMod r)) y (if χ=1 then ρ else 0) t

private theorem gauss_atom_fourier {r : ℕ} [NeZero r] {κ : Type*}
    (s : Finset ℕ) (S : Finset κ) (a : ℕ → (ZMod r)ˣ) (p : κ → (ZMod r)ˣ)
    (w : ℕ → ℂ) (v : κ → ℂ) (x : ℕ → ℝ) (y : κ → ℝ) (c : (ZMod r)ˣ) (t : ℝ) :
    (∑ j ∈ s ×ˢ S, gaussAtoms a p w v c j*oscillatoryPhase (x j.1+y j.2) t) =
      reducedError s a (fun i => w i*oscillatoryPhase (x i) t)
        (fun χ : DirichletCharacter ℂ r =>
          ∑ j ∈ S, (v j*χ (p j : ZMod r))*oscillatoryPhase (y j) t) c := by
  let G (i : ℕ) (k : κ) (χ : DirichletCharacter ℂ r) :=
    (gaussSum χ⁻¹ ZMod.stdAddChar*χ (a i : ZMod r)*χ (c : ZMod r)*χ (p k : ZMod r)/
      (r.totient : ℂ))*w i*v k*(oscillatoryPhase (x i) t*oscillatoryPhase (y k) t)
  calc
    _ = ∑ i ∈ s, ∑ k ∈ S, ∑ χ : DirichletCharacter ℂ r, G i k χ := by
      rw [sum_product]
      refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
      simp only [gaussAtoms,additive_at_units,oscillatoryPhase_add,div_eq_mul_inv,sum_mul]
      exact sum_congr rfl fun χ _ => rfl
    _ = ∑ i ∈ s, ∑ χ : DirichletCharacter ℂ r, ∑ k ∈ S, G i k χ :=
      sum_congr rfl fun i _ => sum_comm
    _ = ∑ χ : DirichletCharacter ℂ r, ∑ i ∈ s, ∑ k ∈ S, G i k χ := sum_comm
    _ = _ := by
      unfold reducedError shortCharacterRow
      refine sum_congr rfl fun χ _ => ?_
      simp only [div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
      nth_rw 1 [sum_comm]
      refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
      dsimp only [G]
      ring

/-- Actual logarithmic atoms at each unit numerator factor into short
characters times the signed long-prime errors. -/
theorem gauss_rowSpectrum {r : ℕ} [NeZero r] {κ : Type*}
    (s : Finset ℕ) (S : Finset κ) (a : ℕ → (ZMod r)ˣ) (p : κ → (ZMod r)ˣ)
    (w : ℕ → ℂ) (v : κ → ℂ) (x : ℕ → ℝ) (y : κ → ℝ) (ρ : 𝓢(ℝ, ℂ))
    (c : (ZMod r)ˣ) (t : ℝ) :
    rowSpectrum (s ×ˢ S) (gaussAtoms a p w v c) (fun j => x j.1+y j.2)
        (gaussPole (r := r) s w x ρ) t =
      reducedError s a (fun i => w i*oscillatoryPhase (x i) t) (longError S p v y ρ t) c := by
  unfold rowSpectrum
  rw [gauss_atom_fourier]
  have hp : ∀ χ : DirichletCharacter ℂ r,
      (𝓕 (if χ=1 then ρ else 0) : 𝓢(ℝ, ℂ)) t = if χ=1 then (𝓕 ρ : 𝓢(ℝ, ℂ)) t else 0 := by
    intro χ
    by_cases h : χ=1 <;> simp [h]
  have hL : (𝓕 (gaussPole (r := r) s w x ρ) : 𝓢(ℝ, ℂ)) t =
      gaussSum (1 : DirichletCharacter ℂ r) ZMod.stdAddChar/(r.totient : ℂ) *
        ((∑ i ∈ s, w i*oscillatoryPhase (x i) t)*(𝓕 ρ : 𝓢(ℝ, ℂ)) t) := by
    change (SchwartzMap.fourierTransformCLM ℂ (gaussPole (r := r) s w x ρ)) t = _
    rw [gaussPole,map_smul,smul_apply,smul_eq_mul]
    congr 1
    exact shiftedPole_fourier s w x ρ t
  rw [hL]
  unfold reducedError longError rowSpectrum
  simp_rw [hp, mul_sub,sub_div,sub_mul]
  rw [sum_sub_distrib]
  congr 1
  rw [sum_eq_single (1 : DirichletCharacter ℂ r)]
  · simp [shortCharacterRow,MulChar.one_apply,Units.isUnit]
    ring
  · intro χ _ hχ
    simp [hχ]
  · simp

/-- Whole physical numerators at a fixed gcd layer satisfy the actual
short-character and Mellin square bound. No absolute values are taken in the
short row before this numerator orthogonality. -/
theorem gauss_rowSpectrum_energy {r g M : ℕ} [NeZero r]
    (s : Finset ℕ) (S : Finset ℕ) (a p : ℕ → (ZMod r)ˣ)
    (w v : ℕ → ℂ) (x y : ℕ → ℝ) (ρ : 𝓢(ℝ, ℂ)) (t : ℝ)
    (u : ℕ → (ZMod r)ˣ)
    (hu : ∀ c ∈ (range (g*r)).filter (fun c => c.Coprime (g*r)), (u c : ZMod r) = (c : ZMod r))
    (hM : ∀ b ∈ s, b ≤ M) (hg : ∀ b ∈ s, g ∣ b)
    (hrep : ∀ b ∈ s, (a b : ZMod r) = (b/g : ℕ))
    {P : ℝ} (hP : 0 ≤ P) (hE : ∀ χ, ‖longError S p v y ρ t χ‖^2 ≤ P) :
    (∑ c ∈ (range (g*r)).filter (fun c => c.Coprime (g*r)),
      ‖rowSpectrum (s ×ˢ S) (gaussAtoms a p w v (u c)) (fun j => x j.1+y j.2)
        (gaussPole (r := r) s w x ρ) t‖^2) ≤
      (g : ℝ)*(r : ℝ)*P*(↑(M/(g*r)+1)*(∑ b ∈ s, ‖w b‖^2)) := by
  calc
    _ = ∑ c ∈ (range (g*r)).filter (fun c => c.Coprime (g*r)),
        ‖reducedError s a (fun i => w i*oscillatoryPhase (x i) t)
          (longError S p v y ρ t) (c : ZMod r)‖^2 :=
      sum_congr rfl fun c hc => by rw [gauss_rowSpectrum,hu c hc]
    _ ≤ _ := by
      have h := physical_numerator_energy (g := g) (B := M) s a (fun i => w i*oscillatoryPhase (x i) t)
        (longError S p v y ρ t) hM hg hrep hP hE
      simpa only [norm_mul,norm_oscillatoryPhase,mul_one] using h

end
end B22BalancedGaussLogRow

end

section

open Finset MeasureTheory Set Filter Polynomial
open scoped Classical Topology Polynomial

namespace B22BalancedLogDerivative

noncomputable section

open B22BalancedLowMellin B22BalancedMellinTail

private def phasePolynomial : ℕ → ℂ[X]
  | 0 => 1
  | j+1 => X*((phasePolynomial j).derivative+phasePolynomial j)

private theorem phasePolynomial_degree (j : ℕ) : (phasePolynomial j).natDegree ≤ j := by
  induction j with
  | zero => simp [phasePolynomial]
  | succ j ih =>
    let P := phasePolynomial j
    have hP : P.natDegree ≤ j := ih
    have hd := (natDegree_derivative_le P).trans (Nat.sub_le _ _)
    change (X*(P.derivative+P)).natDegree ≤ j+1
    have h' := (natDegree_add_le P.derivative P).trans (max_le (hd.trans hP) hP)
    exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)

private def phaseArg (B y : ℝ) : ℂ :=
  ((-2*Real.pi*B : ℝ) : ℂ)*Complex.I*(Real.exp y : ℂ)

private theorem phaseArg_deriv (B y : ℝ) :
    HasDerivAt (phaseArg B) (phaseArg B y) y := by
  exact ((Real.hasDerivAt_exp y).ofReal_comp).const_mul _

private theorem phaseArg_eq (B y : ℝ) :
    Complex.exp (phaseArg B y) = oscillatoryPhase B (Real.exp y) := by
  unfold phaseArg oscillatoryPhase
  push_cast
  congr 1
  ring

private theorem iteratedDeriv_phase (B : ℝ) (j : ℕ) :
    iteratedDeriv j (fun y : ℝ => oscillatoryPhase B (Real.exp y)) =
      fun y => (phasePolynomial j).eval (phaseArg B y) * oscillatoryPhase B (Real.exp y) := by
  induction j with
  | zero =>
    simp [phasePolynomial]
  | succ j ih =>
    rw [iteratedDeriv_succ,ih]
    funext y
    let P := phasePolynomial j
    let z := phaseArg B y
    have hd := phaseArg_deriv B y
    have hP : HasDerivAt (fun t : ℝ => P.eval (phaseArg B t)) (z*P.derivative.eval z) y := by
      simpa only [z,smul_eq_mul,Function.comp_def] using (P.hasDerivAt z).scomp y hd
    have he : HasDerivAt (fun t : ℝ => oscillatoryPhase B (Real.exp t))
        (oscillatoryPhase B (Real.exp y)*z) y := by
      simpa only [phaseArg_eq,z] using hd.cexp
    change deriv ((fun t : ℝ => P.eval (phaseArg B t)) *
      (fun t : ℝ => oscillatoryPhase B (Real.exp t))) y = _
    rw [(hP.mul he).deriv]
    simp only [phasePolynomial,eval_mul,eval_X,eval_add]
    change z * P.derivative.eval z * oscillatoryPhase B (Real.exp y) +
        P.eval z * (oscillatoryPhase B (Real.exp y)*z) =
        z * (P.derivative.eval z + P.eval z) * oscillatoryPhase B (Real.exp y)
    ring

private theorem phaseArg_norm (B y : ℝ) :
    ‖phaseArg B y‖ = 2*Real.pi*|B| *Real.exp y := by
  rw [phaseArg,norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,Complex.norm_real,mul_one,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.exp_pos y),abs_mul,abs_mul,
    abs_neg,abs_of_nonneg Real.pi_pos.le]
  norm_num

/-- Every fixed derivative order of the genuine logarithmic Mellin phase costs
exactly the corresponding power of one plus its angular height. -/
theorem log_phase_derivative_bound (j : ℕ) (b : ℝ) (hb : 0 < b) :
    ∃ C > (0 : ℝ), ∀ B y : ℝ, Real.exp y ≤ b →
      ‖iteratedDeriv j (fun y : ℝ => oscillatoryPhase B (Real.exp y)) y‖ ≤ C*(1+|B|)^j := by
  let P := phasePolynomial j
  let C := 1 + ∑ k ∈ range (P.natDegree+1), ‖P.coeff k‖
  let D := max 1 (2*Real.pi*b)
  have hC : 0 < C := by dsimp [C]; positivity
  have hD : 1 ≤ D := le_max_left _ _
  refine ⟨C*D^j,by positivity,fun B y hy => ?_⟩
  let z := phaseArg B y
  have hZ : ‖z‖ ≤ D*(1+|B|) := by
    rw [show ‖z‖ = 2*Real.pi*|B| *Real.exp y from phaseArg_norm B y]
    have hDb : 2*Real.pi*b ≤ D := le_max_right _ _
    have h0 : 0 ≤ 2*Real.pi*|B| := by positivity
    calc
      _ ≤ 2*Real.pi*|B| *b := mul_le_mul_of_nonneg_left hy h0
      _ = (2*Real.pi*b)*|B| := by ring
      _ ≤ _ := mul_le_mul hDb (by linarith) (abs_nonneg _) (by dsimp [D]; positivity)
  have hBD : 1 ≤ D*(1+|B|) :=
    one_le_mul_of_one_le_of_one_le hD (by linarith [abs_nonneg B])
  have hp (k : ℕ) (hk : k ∈ range (P.natDegree+1)) :
      ‖z‖^k ≤ (D*(1+|B|))^j :=
    (pow_le_pow_left₀ (norm_nonneg _) hZ _).trans
      (pow_le_pow_right₀ hBD ((Nat.lt_succ_iff.mp (mem_range.mp hk)).trans (phasePolynomial_degree j)))
  have hun (B y : ℝ) : ‖oscillatoryPhase B (Real.exp y)‖ = 1 := by
    simp [oscillatoryPhase,Complex.norm_exp]
  rw [iteratedDeriv_phase,norm_mul,hun,mul_one]
  change ‖P.eval z‖ ≤ _
  rw [eval_eq_sum_range]
  calc
    _ ≤ ∑ i ∈ range (P.natDegree+1), ‖P.coeff i*z^i‖ := by
      simpa only [mul_comm] using norm_sum_le (range (P.natDegree+1)) (fun i => P.coeff i*z^i)
    _ ≤ ∑ i ∈ range (P.natDegree+1), ‖P.coeff i‖*(D*(1+|B|))^j := by
      refine sum_le_sum fun i hi => ?_
      rw [norm_mul,norm_pow]
      exact mul_le_mul_of_nonneg_left (hp i hi) (norm_nonneg _)
    _ ≤ C*(D*(1+|B|))^j := by
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      dsimp [C]
      linarith
    _ = _ := by rw [mul_pow]; ring

end
end B22BalancedLogDerivative

end

section

open Finset MeasureTheory Set
open scoped Classical

namespace B22BalancedLogDerivativeBudget

noncomputable section

open B22BalancedLowMellin B22BalancedMellinTail B22BalancedLogDerivative

private theorem iteratedDeriv_support {f : ℝ → ℂ} (j : ℕ) :
    tsupport (iteratedDeriv j f) ⊆ tsupport f := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

private theorem integral_norm_of_compact_bound {f : ℝ → ℂ} {a b M : ℝ}
    (hab : a ≤ b) (hf : Continuous f) (hs : tsupport f ⊆ Icc a b)
    (hM : ∀ y ∈ Icc a b, ‖f y‖ ≤ M) :
    (∫ y, ‖f y‖) ≤ (b-a)*M := by
  have hi : Integrable (fun y => ‖f y‖) :=
    (hf.integrable_of_hasCompactSupport
      (isCompact_Icc.of_isClosed_subset isClosed_closure hs)).norm
  have he : (∫ y in Icc a b, ‖f y‖) = ∫ y, ‖f y‖ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
      have h : f y = 0 := by
        by_contra hne
        exact hy (hs (subset_closure (show y ∈ Function.support f from hne)))
      simp [h])
  rw [← he]
  calc
    _ ≤ ∫ _y in Icc a b, M := setIntegral_mono_on hi.integrableOn
      (integrableOn_const isCompact_Icc.measure_ne_top) measurableSet_Icc hM
    _ = _ := by
      rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- The Mellin test loses only a fixed polynomial in the angular height and
the derivative cost of the logarithmic physical cutoff. -/
theorem logTest_derivative_budget (j : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C > (0 : ℝ), ∀ {w : ℝ → ℂ}, ContDiff ℝ (⊤ : ℕ∞) w → tsupport w ⊆ Icc a b →
      ∀ B K : ℝ, 0 ≤ K →
        (∀ k ≤ j, ∀ y ∈ Icc (Real.log a) (Real.log b),
          ‖iteratedDeriv k (fun x => w (Real.exp x)) y‖ ≤ K) →
        fourierDerivativeBudget (logTest w B) j ≤ C*K*(1+|B|)^j := by
  choose C hC hD using fun k => log_phase_derivative_bound k b (ha.trans_le hab)
  let D := ∑ k ∈ range (j+1), C k
  let E : ℝ := ∑ i ∈ range (j+1), (j.choose i : ℝ)
  let length := Real.log b-Real.log a
  let M := 1+length+((2*Real.pi)^j)⁻¹*length*D*E
  have hlog := Real.log_le_log ha hab
  have hlength : 0 ≤ length := sub_nonneg.mpr hlog
  have hD0 : 0 ≤ D := sum_nonneg fun k _ => (hC k).le
  have hE : 0 ≤ E := sum_nonneg fun i _ => Nat.cast_nonneg _
  have hM : 0 < M := by dsimp only [M]; positivity
  refine ⟨M,hM,fun {w} hw hs B K hK hcut => ?_⟩
  let J := Icc (Real.log a) (Real.log b)
  let f (y : ℝ) := w (Real.exp y)
  let g (y : ℝ) := oscillatoryPhase B (Real.exp y)
  let R := 1+|B|
  have hR : 1 ≤ R := le_add_of_nonneg_right (abs_nonneg _)
  have hR₀ : 0 ≤ R := by linarith
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := hw.comp Real.contDiff_exp
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := by
    unfold g oscillatoryPhase
    have h : ContDiff ℝ (⊤ : ℕ∞) (fun y => -2*Real.pi*Real.exp y*B) := by fun_prop
    exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp h).mul contDiff_const)
  have htest : ContDiff ℝ (⊤ : ℕ∞) (logTest w B) := logTest_contDiff hw B
  have hsup : tsupport (logTest w B) ⊆ J := by
    apply closure_minimal _ isClosed_Icc
    intro y hy
    have hwpos : w (Real.exp y) ≠ 0 := fun hz => hy (by simp [logTest,hz])
    have hy' := hs (subset_closure (show Real.exp y ∈ Function.support w from hwpos))
    exact ⟨by simpa using Real.log_le_log ha hy'.1,
      by simpa using Real.log_le_log (Real.exp_pos y) hy'.2⟩
  have hD' (k : ℕ) (hk : k ≤ j) : C k ≤ D :=
    single_le_sum (fun i _ => (hC i).le) (mem_range.mpr (Nat.lt_succ_of_le hk))
  have hg₀ (k : ℕ) (hk : k ≤ j) (y : ℝ) (hy : y ∈ J) :
      ‖iteratedDeriv k g y‖ ≤ D*R^j := by
    have hy' : Real.exp y ≤ b := (Real.le_log_iff_exp_le (ha.trans_le hab)).mp hy.2
    exact (hD k B y hy').trans (mul_le_mul (hD' k hk) (pow_le_pow_right₀ hR hk)
      (pow_nonneg hR₀ _) hD0)
  have htest₀ (y : ℝ) (hy : y ∈ J) : ‖logTest w B y‖ ≤ K := by
    have hg1 : ‖g y‖ = 1 := by simp [g,oscillatoryPhase,Complex.norm_exp]
    change ‖f y*g y‖ ≤ K
    rw [norm_mul,hg1,mul_one]
    simpa only [iteratedDeriv_zero] using hcut 0 (Nat.zero_le _) y hy
  have htestj (y : ℝ) (hy : y ∈ J) :
      ‖iteratedDeriv j (logTest w B) y‖ ≤ (D*E)*K*R^j := by
    have hf' : ContDiffAt ℝ j f y :=
      (hf.of_le (by exact_mod_cast (show (j : ℕ∞) ≤ ⊤ from le_top))).contDiffAt
    have hg' : ContDiffAt ℝ j g y :=
      (hg.of_le (by exact_mod_cast (show (j : ℕ∞) ≤ ⊤ from le_top))).contDiffAt
    change ‖iteratedDeriv j (fun y => f y*g y) y‖ ≤ _
    rw [iteratedDeriv_fun_mul hf' hg']
    calc
      _ ≤ ∑ i ∈ range (j+1), ‖(j.choose i : ℂ)*iteratedDeriv i f y * iteratedDeriv (j-i) g y‖ :=
        norm_sum_le _ _
      _ ≤ ∑ i ∈ range (j+1), (j.choose i : ℝ)*K*(D*R^j) := by
        refine sum_le_sum fun i hi => ?_
        have hi' : i ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [norm_mul,norm_mul,Complex.norm_natCast]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hcut i hi' y hy) (Nat.cast_nonneg _))
          (hg₀ (j-i) (Nat.sub_le _ _) y hy) (norm_nonneg _) (by positivity)
      _ = _ := by rw [← sum_mul,← sum_mul]; dsimp only [E]; ring
  have hI₀ : (∫ y, ‖logTest w B y‖) ≤ length*K :=
    integral_norm_of_compact_bound hlog htest.continuous hsup htest₀
  have hI_j : (∫ y, ‖iteratedDeriv j (logTest w B) y‖) ≤ length*((D*E)*K*R^j) :=
    integral_norm_of_compact_bound hlog
      (htest.continuous_iteratedDeriv j (by exact_mod_cast (show (j : ℕ∞) ≤ ⊤ from le_top)))
      ((iteratedDeriv_support j).trans hsup) htestj
  have hRj : 1 ≤ R^j := one_le_pow₀ hR
  have hA : 0 ≤ ((2*Real.pi)^j)⁻¹ := by positivity
  unfold fourierDerivativeBudget
  calc
    _ ≤ length*K + ((2*Real.pi)^j)⁻¹*(length*((D*E)*K*R^j)) :=
      (add_le_add) hI₀ (mul_le_mul_of_nonneg_left hI_j hA)
    _ ≤ length*K*R^j + ((2*Real.pi)^j)⁻¹*(length*((D*E)*K*R^j)) :=
      (add_le_add) (le_mul_of_one_le_right (mul_nonneg hlength hK) hRj) le_rfl
    _ ≤ M*K*R^j := by
      have hP : 0 ≤ K*R^j := by positivity
      dsimp only [M]
      nlinarith

end
end B22BalancedLogDerivativeBudget

end

section

open Set
open scoped Topology Classical

namespace B22BalancedWidePhysicalCutoff

noncomputable section

def logPhysicalCutoff (δ l r y : ℝ) : ℝ :=
  Real.smoothTransition ((y-l)/δ) * Real.smoothTransition ((r-y)/δ)

def physicalCutoff (δ t : ℝ) : ℝ :=
  if 0 < t then logPhysicalCutoff δ (Real.log δ) (Real.log (1-δ)) (Real.log t) else 0

theorem physicalCutoff_bounds (δ t : ℝ) : 0 ≤ physicalCutoff δ t ∧ physicalCutoff δ t ≤ 1 := by
  unfold physicalCutoff
  by_cases ht : 0 < t
  · rw [ite_eq_left ht]
    unfold logPhysicalCutoff
    exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul _)⟩
  · simp [ht]

theorem physicalCutoff_zero_low {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ δ) :
    physicalCutoff δ t = 0 := by
  unfold physicalCutoff
  by_cases htp : 0 < t
  · rw [ite_eq_left htp]
    unfold logPhysicalCutoff
    rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.log_le_log htp ht)) hδ.le),zero_mul]
  · simp [htp]

theorem physicalCutoff_zero_high {δ t : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (ht : 1-δ ≤ t) :
    physicalCutoff δ t = 0 := by
  have hr : 0 < 1-δ := sub_pos.mpr hδ'
  rw [physicalCutoff,ite_eq_left (hr.trans_le ht)]
  unfold logPhysicalCutoff
  rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Real.log_le_log hr ht)) hδ.le),mul_zero]

theorem physicalCutoff_support {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    tsupport (physicalCutoff δ) ⊆ Icc δ (1-δ) := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  exact ⟨le_of_not_gt (fun h => ht (physicalCutoff_zero_low hδ h.le)),
    le_of_not_gt (fun h => ht (physicalCutoff_zero_high hδ hδ' h.le))⟩

theorem physicalCutoff_smooth {δ : ℝ} (hδ : 0 < δ) :
    ContDiff ℝ (⊤ : ℕ∞) (physicalCutoff δ) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : 0 < t
  · have hf : ContDiffAt ℝ (⊤ : ℕ∞) (fun t => logPhysicalCutoff δ (Real.log δ) (Real.log (1-δ))
      (Real.log t)) t := by
      have hlog : ContDiffAt ℝ (⊤ : ℕ∞) Real.log t := Real.contDiffAt_log.mpr ht.ne'
      have hSmooth : ContDiff ℝ (⊤ : ℕ∞) (logPhysicalCutoff δ (Real.log δ) (Real.log (1-δ))) := by
        unfold logPhysicalCutoff
        exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
          (Real.smoothTransition.contDiff.comp (by fun_prop))
      exact hSmooth.contDiffAt.comp t hlog
    apply hf.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with x hx
    simp [physicalCutoff,hx]
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ((le_of_not_gt ht).trans_lt hδ)] with x hx
    exact physicalCutoff_zero_low hδ hx.le

/-- The same physical cutoff is one on the full interior, with both endpoint
strips of width at most twice the chosen relative thickness. -/
theorem physicalCutoff_one {δ t : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/4)
    (ht₀ : 2*δ ≤ t) (ht₁ : t ≤ 1-2*δ) : physicalCutoff δ t = 1 := by
  have ht : 0 < t := (show 0 < 2*δ by positivity).trans_le ht₀
  have hright : 0 < 1-δ := by linarith
  have hright' : 0 < 1-2*δ := by linarith
  have hLeft : δ ≤ Real.log t-Real.log δ := by
    have h := Real.log_le_log (show 0 < 2*δ by positivity) ht₀
    rw [Real.log_mul (by norm_num) hδ.ne'] at h
    linarith [Real.log_two_gt_d9]
  have hRight : δ ≤ Real.log (1-δ)-Real.log t := by
    have h := Real.log_le_sub_one_of_pos (div_pos hright' hright)
    rw [Real.log_div hright'.ne' hright.ne'] at h
    have hrel : (1-2*δ)/(1-δ)-1 ≤ -δ := by
      have he : (1-2*δ)/(1-δ)-1 = -δ/(1-δ) := by field_simp; ring
      rw [he]
      apply (div_le_iff₀ hright).mpr
      nlinarith [sq_nonneg δ]
    linarith [h.trans hrel,Real.log_le_log ht ht₁]
  rw [physicalCutoff,ite_eq_left ht,logPhysicalCutoff,
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ).mpr (by simpa using hLeft)),
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ).mpr (by simpa using hRight)),one_mul]

/-- In a scaled box, taking the logarithm keeps the physical cutoff as a
product of two translates of a fixed transition with scale δ. -/
theorem physicalCutoff_log_scale {δ Z : ℝ}
    (hZ : 0 < Z) (y : ℝ) :
    physicalCutoff δ (Z*Real.exp y) =
      logPhysicalCutoff δ (Real.log δ-Real.log Z) (Real.log (1-δ)-Real.log Z) y := by
  rw [physicalCutoff,ite_eq_left (mul_pos hZ (Real.exp_pos _)),
    Real.log_mul hZ.ne' (Real.exp_pos _).ne',Real.log_exp]
  unfold logPhysicalCutoff
  congr 2 <;> ring

end
end B22BalancedWidePhysicalCutoff

end

section

open Finset Set
open scoped Classical Topology

namespace B22BalancedWideCutoffDerivative

noncomputable section

open B22BalancedMarked B22BalancedWidePhysicalCutoff B22BalancedLogDerivativeBudget
open B22BalancedLowMellin B22BalancedMellinTail

private theorem smoothTransition_derivative_bound (k : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ y, ‖iteratedDeriv k (Real.smoothTransition : ℝ → ℝ) y‖ ≤ C := by
  have hc : Continuous (iteratedDeriv k (Real.smoothTransition : ℝ → ℝ)) :=
    (Real.smoothTransition.contDiff (n := ⊤)).continuous_iteratedDeriv k
      (by exact_mod_cast (show (k : ℕ∞) ≤ (⊤ : ℕ∞) from le_top))
  obtain ⟨D,hD⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 D,le_max_left _ _,fun y => ?_⟩
  by_cases hy : y ∈ Icc (0 : ℝ) 1
  · exact (hD y hy).trans (le_max_right _ _)
  · have he : y < 0 ∨ 1 < y := by
      by_cases h : y < 0
      · exact Or.inl h
      · exact Or.inr (lt_of_not_ge fun h' => hy ⟨le_of_not_gt h,h'⟩)
    rcases he with h | h
    · have hf : (Real.smoothTransition : ℝ → ℝ) =ᶠ[nhds y] (fun _ : ℝ => (0 : ℝ)) := by
        filter_upwards [gt_mem_nhds h] with z hz using Real.smoothTransition.zero_of_nonpos hz.le
      rw [hf.iteratedDeriv_eq k]
      cases k <;> simp <;> positivity
    · have hf : (Real.smoothTransition : ℝ → ℝ) =ᶠ[nhds y] (fun _ : ℝ => (1 : ℝ)) := by
        filter_upwards [lt_mem_nhds h] with z hz using Real.smoothTransition.one_of_one_le hz.le
      rw [hf.iteratedDeriv_eq k]
      cases k with
      | zero => simpa only [iteratedDeriv_zero,norm_one] using le_max_left (1 : ℝ) D
      | succ k => simpa only [iteratedDeriv_const,Nat.succ_ne_zero,if_false,norm_zero] using
          zero_le_one.trans (le_max_left (1 : ℝ) D)

private theorem affine_derivative {f : ℝ → ℝ} {k : ℕ} (hf : ContDiff ℝ k f)
    (c t y : ℝ) :
    iteratedDeriv k (fun x => f (c*x+t)) y = c^k*iteratedDeriv k f (c*y+t) := by
  have h := congrFun
    (iteratedDeriv_comp_const_mul (f := fun z => f (z+t)) (hf.comp (by fun_prop)) c) y
  rw [iteratedDeriv_comp_add_const] at h
  exact h

private theorem transition_scaled (k : ℕ) {C δ : ℝ}
    (hδ : 0 < δ) (hC : ∀ y, ‖iteratedDeriv k (Real.smoothTransition : ℝ → ℝ) y‖ ≤ C)
    (t y : ℝ) (left : Bool) :
    ‖iteratedDeriv k (fun x => Real.smoothTransition (if left then (x-t)/δ else (t-x)/δ)) y‖
      ≤ C*δ⁻¹^k := by
  have hs : ContDiff ℝ k (Real.smoothTransition : ℝ → ℝ) := Real.smoothTransition.contDiff
  cases left
  · have he : (fun x => Real.smoothTransition (if false then (x-t)/δ else (t-x)/δ)) =
        fun x => Real.smoothTransition ((-δ⁻¹)*x+t/δ) := by
      funext x
      simp only [Bool.false_eq_true,if_false]
      congr 1
      rw [div_eq_mul_inv,div_eq_mul_inv]
      ring
    rw [he,affine_derivative hs,norm_mul,norm_pow,norm_neg,Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC _) (by positivity)
  · have he : (fun x => Real.smoothTransition (if true then (x-t)/δ else (t-x)/δ)) =
        fun x => Real.smoothTransition (δ⁻¹*x+ -(t/δ)) := by
      funext x
      simp only [if_true]
      congr 1
      rw [div_eq_mul_inv,div_eq_mul_inv]
      ring
    rw [he,affine_derivative hs,norm_mul,norm_pow,
      Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC _) (by positivity)

/-- Logarithmic derivatives of the physical cutoff have uniform constants
under both endpoint translations. -/
theorem logPhysicalCutoff_derivatives (j : ℕ) :
    ∃ C > (0 : ℝ), ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∀ l r y : ℝ,
      ‖iteratedDeriv j (logPhysicalCutoff δ l r) y‖ ≤ C*δ⁻¹^j := by
  choose C hC hBound using smoothTransition_derivative_bound
  let A := ∑ k ∈ range (j+1), C k
  let D : ℝ := ∑ k ∈ range (j+1), (j.choose k : ℝ)
  have hA : 0 ≤ A := sum_nonneg fun k _ => zero_le_one.trans (hC k)
  have hD : 0 ≤ D := sum_nonneg fun k _ => Nat.cast_nonneg _
  refine ⟨1+A^2*D,by positivity,fun {δ} hδ hδ₁ l r y => ?_⟩
  let f (x : ℝ) := Real.smoothTransition ((x-l)/δ)
  let g (x : ℝ) := Real.smoothTransition ((r-x)/δ)
  have hC' (k : ℕ) (hk : k ≤ j) : C k ≤ A :=
    single_le_sum (fun i _ => zero_le_one.trans (hC i)) (mem_range.mpr (Nat.lt_succ_of_le hk))
  have hf : ContDiffAt ℝ j f y := (Real.smoothTransition.contDiff.comp (by fun_prop :
    ContDiff ℝ j (fun x : ℝ => (x-l)/δ))).contDiffAt
  have hg : ContDiffAt ℝ j g y := (Real.smoothTransition.contDiff.comp (by fun_prop :
    ContDiff ℝ j (fun x : ℝ => (r-x)/δ))).contDiffAt
  change ‖iteratedDeriv j (fun x => f x*g x) y‖ ≤ _
  rw [iteratedDeriv_fun_mul hf hg]
  calc
    _ ≤ ∑ k ∈ range (j+1),
        ‖(j.choose k : ℝ)*iteratedDeriv k f y*iteratedDeriv (j-k) g y‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ range (j+1), (j.choose k : ℝ)*(A^2*δ⁻¹^j) := by
      refine sum_le_sum fun k hk => ?_
      have hk' := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hf' : ‖iteratedDeriv k f y‖ ≤ A*δ⁻¹^k :=
        (by simpa [f] using transition_scaled k hδ (hBound k) l y true :
          ‖iteratedDeriv k f y‖ ≤ C k*δ⁻¹^k).trans
            (mul_le_mul_of_nonneg_right (hC' k hk') (by positivity))
      have hg' : ‖iteratedDeriv (j-k) g y‖ ≤ A*δ⁻¹^(j-k) :=
        (by simpa [g] using transition_scaled (j-k) hδ (hBound (j-k)) r y false :
          ‖iteratedDeriv (j-k) g y‖ ≤ C (j-k)*δ⁻¹^(j-k)).trans
            (mul_le_mul_of_nonneg_right (hC' _ (Nat.sub_le _ _)) (by positivity))
      rw [norm_mul,norm_mul,Real.norm_of_nonneg (Nat.cast_nonneg (j.choose k)),mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      refine (mul_le_mul hf' hg' (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [show (A*δ⁻¹^k)*(A*δ⁻¹^(j-k)) = A^2*(δ⁻¹^k*δ⁻¹^(j-k)) by ring,
        ← pow_add,Nat.add_sub_of_le hk']
    _ = D*(A^2*δ⁻¹^j) := by rw [sum_mul]
    _ ≤ _ := by
      rw [show D*(A^2*δ⁻¹^j) = (A^2*D)*δ⁻¹^j by ring]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

end
end B22BalancedWideCutoffDerivative

end

section

open Finset Set
open scoped Classical Topology

namespace B22BalancedBoxMellinBudget

noncomputable section

open B22BalancedMarked B22BalancedWidePhysicalCutoff B22BalancedWideCutoffDerivative
open B22BalancedLowMellin B22BalancedMellinTail B22BalancedLogDerivativeBudget

/-- The fixed positive box support is multiplied by the common physical
endpoint cutoff, before passing to the logarithmic Mellin test. -/
def boxCutoff (δ Z x : ℝ) : ℂ :=
  if 0 < x then (detBump (Real.log x)*physicalCutoff δ (Z*x) : ℝ) else 0

theorem boxCutoff_zero {δ Z x : ℝ} (h : x ≤ Real.exp (-5) ∨ Real.exp 5 ≤ x) :
    boxCutoff δ Z x = 0 := by
  unfold boxCutoff
  by_cases hx : 0 < x
  · rw [ite_eq_left hx]
    have hb : 5 ≤ |Real.log x| := by
      rcases h with h | h
      · have hl := Real.log_le_log hx h
        rw [Real.log_exp] at hl
        exact le_abs.mpr (Or.inr (by linarith))
      · have hl := Real.log_le_log (Real.exp_pos _) h
        rw [Real.log_exp] at hl
        exact le_abs.mpr (Or.inl hl)
    rw [detBump_support _ hb,zero_mul,Complex.ofReal_zero]
  · simp [hx]

theorem boxCutoff_support (δ Z : ℝ) :
    tsupport (boxCutoff δ Z) ⊆ Icc (Real.exp (-5)) (Real.exp 5) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  exact ⟨le_of_not_gt (fun h => hx (boxCutoff_zero (Or.inl h.le))),
    le_of_not_gt (fun h => hx (boxCutoff_zero (Or.inr h.le)))⟩

theorem boxCutoff_smooth {δ : ℝ} (hδ : 0 < δ) (Z : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (boxCutoff δ Z) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : 0 < x
  · have hlog : ContDiffAt ℝ (⊤ : ℕ∞) Real.log x := Real.contDiffAt_log.mpr hx.ne'
    have hphys : ContDiff ℝ (⊤ : ℕ∞) (fun x => physicalCutoff δ (Z*x)) :=
      (physicalCutoff_smooth hδ).comp (by fun_prop)
    have h : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun x => (detBump (Real.log x)*physicalCutoff δ (Z*x) : ℝ)) x :=
      (detBump_smooth.contDiffAt.comp x hlog).mul hphys.contDiffAt
    apply (Complex.ofRealCLM.contDiff.contDiffAt.comp x h).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy
    simp [boxCutoff,hy]
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ((le_of_not_gt hx).trans_lt (Real.exp_pos (-5)))] with y hy
    exact boxCutoff_zero (Or.inl hy.le)

theorem boxCutoff_unit (δ Z x : ℝ) : ‖boxCutoff δ Z x‖ ≤ 1 := by
  unfold boxCutoff
  by_cases hx : 0 < x
  · rw [ite_eq_left hx,Complex.norm_real,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (detBump_bounds _).1,abs_of_nonneg (physicalCutoff_bounds _ _).1]
    exact ((mul_le_mul (detBump_bounds _).2 (physicalCutoff_bounds _ _).2
      (physicalCutoff_bounds _ _).1 zero_le_one)).trans_eq (one_mul _)
  · simp [hx]

theorem boxCutoff_at_log {δ Z : ℝ} (hZ : 0 < Z) (y : ℝ) :
    boxCutoff δ Z (Real.exp y) =
      (detBump y*logPhysicalCutoff δ (Real.log δ-Real.log Z) (Real.log (1-δ)-Real.log Z) y : ℝ) := by
  rw [boxCutoff,ite_eq_left (Real.exp_pos _),Real.log_exp,physicalCutoff_log_scale hZ]

private theorem ofReal_iteratedDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (j : ℕ) :
    iteratedDeriv j (fun y => (f y : ℂ)) = fun y => ((iteratedDeriv j f y : ℝ) : ℂ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    funext y
    have h := hf.differentiable_iteratedDeriv j
      (by exact_mod_cast (show (j : ℕ∞) < (⊤ : ℕ∞) from ENat.coe_lt_top j))
    exact (h y).hasDerivAt.ofReal_comp.deriv

private theorem detBump_derivative (j : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ y ∈ Icc (-5 : ℝ) 5, ‖iteratedDeriv j detBump y‖ ≤ C := by
  have hc := detBump_smooth.continuous_iteratedDeriv j
    (by exact_mod_cast (show (j : ℕ∞) ≤ (⊤ : ℕ∞) from le_top))
  obtain ⟨C,h⟩ := (isCompact_Icc : IsCompact (Icc (-5 : ℝ) 5)).exists_bound_of_continuousOn hc.continuousOn
  exact ⟨max 1 C,le_max_left _ _,fun y hy => (h y hy).trans (le_max_right _ _)⟩

private theorem boxCutoff_log_derivatives (j : ℕ) :
    ∃ C > (0 : ℝ), ∀ δ Z : ℝ, 0 < δ → δ ≤ 1 → 0 < Z →
      ∀ k ≤ j, ∀ y ∈ Icc (-5 : ℝ) 5,
        ‖iteratedDeriv k (fun x => boxCutoff δ Z (Real.exp x)) y‖ ≤ C*δ⁻¹^j := by
  choose D hD hdet using detBump_derivative
  choose C hC hcut using logPhysicalCutoff_derivatives
  let K : ℝ := 1+∑ k ∈ range (j+1), ∑ i ∈ range (k+1), (k.choose i : ℝ)*D i*C (k-i)
  have hK : 0 < K := by
    dsimp only [K]
    exact add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun k _ =>
      sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (hD i))) (hC _).le)
  refine ⟨K,hK,fun δ Z hδ hδ' hZ k hk y hy => ?_⟩
  let f := logPhysicalCutoff δ (Real.log δ-Real.log Z) (Real.log (1-δ)-Real.log Z)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := by
    unfold f logPhysicalCutoff
    exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop))
  rw [show (fun x => boxCutoff δ Z (Real.exp x)) = (fun x => ((detBump x*f x : ℝ) : ℂ)) from
    funext (boxCutoff_at_log (δ := δ) hZ)]
  have hCast := congrFun (ofReal_iteratedDeriv (detBump_smooth.mul hf) k) y
  rw [show iteratedDeriv k (fun x => ((detBump x*f x : ℝ) : ℂ)) y =
      ((iteratedDeriv k (fun x => detBump x*f x) y : ℝ) : ℂ) from hCast,Complex.norm_real]
  have hd₀ : ContDiffAt ℝ k detBump y :=
    (detBump_smooth.of_le (by exact_mod_cast (show (k : ℕ∞) ≤ ⊤ from le_top))).contDiffAt
  have hf₀ : ContDiffAt ℝ k f y := (hf.of_le (by exact_mod_cast
    (show (k : ℕ∞) ≤ ⊤ from le_top))).contDiffAt
  rw [iteratedDeriv_fun_mul hd₀ hf₀]
  calc
    _ ≤ ∑ i ∈ range (k+1), ‖(k.choose i : ℝ)*iteratedDeriv i detBump y*iteratedDeriv (k-i) f y‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i ∈ range (k+1), (k.choose i : ℝ)*D i*C (k-i)*δ⁻¹^j := by
      refine sum_le_sum fun i _ => ?_
      have hf' := hcut (k-i) hδ hδ' (Real.log δ-Real.log Z) (Real.log (1-δ)-Real.log Z) y
      have hδinv : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ'
      have hpow : δ⁻¹^(k-i) ≤ δ⁻¹^j := pow_le_pow_right₀ hδinv ((Nat.sub_le _ _).trans hk)
      have hh : ‖iteratedDeriv (k-i) f y‖ ≤ C (k-i)*δ⁻¹^j :=
        hf'.trans (mul_le_mul_of_nonneg_left hpow (hC _).le)
      rw [norm_mul,norm_mul,Real.norm_of_nonneg (Nat.cast_nonneg (k.choose i)),mul_assoc]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (mul_le_mul (hdet i y hy) hh (norm_nonneg _) (zero_le_one.trans (hD i)))
        (Nat.cast_nonneg (α := ℝ) (k.choose i))
    _ ≤ _ := by
      rw [← sum_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h := single_le_sum (s := range (j+1))
        (f := fun k => ∑ i ∈ range (k+1), (k.choose i : ℝ)*D i*C (k-i))
        (fun k _ => sum_nonneg fun i _ =>
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (hD i))) (hC _).le)
        (mem_range.mpr (Nat.lt_succ_of_le hk))
      exact h.trans (le_add_of_nonneg_left zero_le_one)

/-- The concrete logarithmic derivative cost used by the physical Fourier
energy transfer. The bound is uniform over the scale of the smooth box. -/
theorem boxCutoff_Mellin_budget (j : ℕ) :
    ∃ C > (0 : ℝ), ∀ δ Z : ℝ, 0 < δ → δ ≤ 1 → 0 < Z →
      ∀ B : ℝ, fourierDerivativeBudget (logTest (boxCutoff δ Z) B) j ≤
        C*δ⁻¹^j*(1+|B|)^j := by
  have ha : 0 < Real.exp (-5) := Real.exp_pos _
  have hab := Real.exp_le_exp.mpr (show (-5 : ℝ) ≤ 5 by norm_num)
  obtain ⟨C,hC,hD⟩ := logTest_derivative_budget j ha hab
  obtain ⟨D,hD₀,hderiv⟩ := boxCutoff_log_derivatives j
  refine ⟨C*D,mul_pos hC hD₀,fun δ Z hδ hδ' hZ B => ?_⟩
  have h := hD (boxCutoff_smooth hδ Z) (boxCutoff_support δ Z) B (D*δ⁻¹^j) (by positivity)
    (fun k hk y hy => hderiv δ Z hδ hδ' hZ k hk y (by simpa only [Real.log_exp] using hy))
  simpa only [mul_assoc] using h

end
end B22BalancedBoxMellinBudget

end

section

open scoped Classical

namespace B22BalancedPrimeConductor

noncomputable section

open B22BalancedMellin B22BalancedPhysicalProjection

private theorem primitive_at_large_prime {r p : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r)
    (hp : p.Prime) (hpr : r < p) :
    χ.primitiveCharacter (p : ZMod χ.conductor) = χ (p : ZMod r) := by
  have hc : p.Coprime r := (hp.coprime_iff_not_dvd).mpr (fun hd =>
    (not_le_of_gt hpr) (Nat.le_of_dvd (NeZero.pos r) hd))
  have hi : IsCoprime (p : ℤ) (r : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
  simpa only [Int.cast_natCast] using χ.primitiveCharacter_apply_of_isCoprime hi

/-- In every actual long dyadic box above the reduced modulus, conductor
reduction leaves the exact weighted prime row unchanged. -/
theorem prime_box_eq_primitive {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r)
    {h : ℝ → ℝ} {a b P t : ℝ} (hSupport : tsupport h ⊆ Set.Icc a b)
    (hP : 0 < P) (hLong : (r : ℝ) < P*Real.exp a) :
    let f := scaledTwist (fun x => (h x : ℂ)) (Real.log P) t
    primeComplex χ f = primeComplex χ.primitiveCharacter f := by
  intro f
  unfold primeComplex
  apply tsum_congr
  intro p
  by_cases hp : p.Prime
  · by_cases hpr : r < p
    · rw [primitive_at_large_prime χ hp hpr]
    · have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hpu : (p : ℝ) ≤ r := by exact_mod_cast le_of_not_gt hpr
      have hl := Real.log_lt_log hp₀ (hpu.trans_lt hLong)
      rw [Real.log_mul hP.ne' (Real.exp_pos a).ne',Real.log_exp] at hl
      have h0 : h (Real.log (p : ℝ)-Real.log P) = 0 := by
        by_contra hne
        have hmem := hSupport (subset_closure (show Real.log (p : ℝ)-Real.log P ∈ Function.support h from hne))
        linarith [hmem.1]
      have hf : f (Real.log (p : ℝ)) = 0 := by simp [f, scaledTwist, h0]
      rw [hf,mul_zero,mul_zero]
  · simp [primeLog,hp]

/-- The verified primitive estimate applies uniformly to all characters in
the reduced numerator expansion, with the exact principal pole retained. -/
theorem all_character_prime_mellin_error {h : ℝ → ℝ} (hSmooth : ContDiff ℝ (⊤ : ℕ∞) h)
    {a b : ℝ} (hSupport : tsupport h ⊆ Set.Icc a b) :
    ∃ C > (0 : ℝ), ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r) (P t : ℝ),
      1 ≤ P → 1 ≤ a+Real.log P → (r : ℝ) < P*Real.exp a →
      let f := scaledTwist (fun x => (h x : ℂ)) (Real.log P) t
      ‖primeComplex χ f - (if χ = 1 then laplace f 1 else 0)‖ ≤
        C * Real.sqrt P * (Real.log ((r : ℝ)*(2+|t|))+6) := by
  obtain ⟨C,hC,hErr⟩ := verified_prime_mellin_error hSmooth hSupport
  refine ⟨C,hC,fun r _inst χ P t hP hPLog hLong => ?_⟩
  let f := scaledTwist (fun x => (h x : ℂ)) (Real.log P) t
  have hP₀ : 0 < P := zero_lt_one.trans_le hP
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have H := hErr χ.conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive P t hP hPLog
  have hpole : (if χ = 1 then laplace f 1 else 0) = (if χ.conductor = 1 then laplace f 1 else 0) := by
    simp only [χ.eq_one_iff_conductor_eq_one]
  change ‖primeComplex χ f - (if χ=1 then laplace f 1 else 0)‖ ≤ _
  rw [prime_box_eq_primitive χ hSupport hP₀ hLong,hpole]
  refine H.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity))
  have hr : χ.conductor ≤ r := Nat.le_of_dvd (NeZero.pos r) χ.conductor_dvd_level
  have hc₀ : (0 : ℝ) < χ.conductor := by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hArg : 0 < 2+|t| := by linarith [abs_nonneg t]
  exact Real.log_le_log (mul_pos hc₀ hArg) (mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hArg.le)

end
end B22BalancedPrimeConductor

end

section

open Finset MeasureTheory
open scoped Classical FourierTransform SchwartzMap

namespace B22BalancedLongBoxSpectrum

noncomputable section

open B22BalancedMellin B22BalancedGaussLogRow B22BalancedMellinRows
open B22BalancedLowMellin B22BalancedPrimeConductor

def longBox (h : ℝ → ℝ) (P b : ℝ) : Finset ℕ :=
  (Icc 1 ⌈P*Real.exp b⌉₊).filter (fun p : ℕ => p.Prime ∧ h (Real.log (p : ℝ)-Real.log P) ≠ 0)

def longBoxUnit (r p : ℕ) : (ZMod r)ˣ :=
  if h : p.Coprime r then ZMod.unitOfCoprime p h else 1

def logPrimeWeight (h : ℝ → ℝ) (P : ℝ) (p : ℕ) : ℂ :=
  (Real.log (p : ℝ)*h (Real.log (p : ℝ)-Real.log P) : ℝ)

def longBoxPole {h : ℝ → ℝ} {a b : ℝ} (hs : tsupport h ⊆ Set.Icc a b)
    (hc : ContDiff ℝ (⊤ : ℕ∞) h) (P : ℝ) : 𝓢(ℝ, ℂ) :=
  let f : ℝ → ℂ := fun y => (P*Real.exp y*h y : ℝ)
  have hdiff : ContDiff ℝ (⊤ : ℕ∞) f :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul Real.contDiff_exp).mul hc)
  have hcmp : HasCompactSupport f := by
    apply (isCompact_Icc : IsCompact (Set.Icc a b)).of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_Icc
    intro y hy
    apply hs
    apply subset_closure
    exact fun hz => hy (by simp [f,show h y = 0 from hz])
  hcmp.toSchwartzMap hdiff

theorem longBoxUnit_cast {r : ℕ} [NeZero r] {h : ℝ → ℝ} {a b P : ℝ}
    (hs : tsupport h ⊆ Set.Icc a b) (hP : 0 < P) (hr : (r : ℝ) < P*Real.exp a)
    {p : ℕ} (hp : p ∈ longBox h P b) : (longBoxUnit r p : ZMod r) = (p : ZMod r) := by
  obtain ⟨_,hp',hh⟩ := mem_filter.mp hp
  have hloc := (hs (subset_closure (show Real.log (p : ℝ)-Real.log P ∈ Function.support h from hh))).1
  have hcompare : P*Real.exp a ≤ p := by
    have hlog : Real.log P+a ≤ Real.log (p : ℝ) := by linarith
    have he := Real.exp_le_exp.mpr hlog
    rw [Real.exp_add,Real.exp_log hP,Real.exp_log (by exact_mod_cast hp'.pos)] at he
    exact he
  have hpgt : r < p := by exact_mod_cast hr.trans_le hcompare
  have hc : p.Coprime r := (hp'.coprime_iff_not_dvd).mpr (fun h =>
    (not_le_of_gt hpgt) (Nat.le_of_dvd (NeZero.pos r) h))
  rw [longBoxUnit,dif_pos hc,ZMod.coe_unitOfCoprime]

theorem longBoxPole_fourier {h : ℝ → ℝ} {a b P : ℝ} (hs : tsupport h ⊆ Set.Icc a b)
    (hc : ContDiff ℝ (⊤ : ℕ∞) h) (hP : 0 < P) (t : ℝ) :
    (𝓕 (longBoxPole hs hc P) : 𝓢(ℝ, ℂ)) t =
      laplace (scaledTwist (fun y => (h y : ℂ)) (Real.log P) (-2*Real.pi*t)) 1 := by
  rw [laplace_scaledTwist,one_mul,← Complex.ofReal_exp,Real.exp_log hP]
  rw [SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul,laplace,← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  change Complex.exp (↑(-2*Real.pi*y*t)*Complex.I) * (↑(P*Real.exp y*h y) : ℂ)
    = (P : ℂ)*((h y : ℂ)*Complex.exp ((1+↑(-2*Real.pi*t)*Complex.I)*(y : ℂ)))
  rw [show (1+↑(-2*Real.pi*t)*Complex.I)*(y : ℂ) =
      (y : ℂ)+↑(-2*Real.pi*y*t)*Complex.I by push_cast; ring,Complex.exp_add,
    ← Complex.ofReal_exp]
  push_cast
  ring

/-- The long error in the full numerator spectrum is exactly the accepted
smoothed true-prime expression minus its principal pole. The factor 2π only
converts the two Mellin conventions. -/
theorem longBoxSpectrum_eq {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r)
    {h : ℝ → ℝ} {a b P : ℝ} (hs : tsupport h ⊆ Set.Icc a b)
    (hc : ContDiff ℝ (⊤ : ℕ∞) h) (hP : 0 < P) (hr : (r : ℝ) < P*Real.exp a) (t : ℝ) :
    longError (longBox h P b) (longBoxUnit r) (logPrimeWeight h P)
        (fun p => Real.log (p : ℝ)-Real.log P) (longBoxPole hs hc P) t χ =
      primeComplex χ (scaledTwist (fun y => (h y : ℂ)) (Real.log P) (-2*Real.pi*t)) -
        if χ=1 then laplace (scaledTwist (fun y => (h y : ℂ)) (Real.log P) (-2*Real.pi*t)) 1 else 0 := by
  unfold longError rowSpectrum
  congr 1
  · rw [primeComplex_scaled_finset hs hP χ]
    unfold longBox
    rw [← sum_filter_add_sum_filter_not (Icc 1 ⌈P*Real.exp b⌉₊)
      (fun p : ℕ => p.Prime ∧ h (Real.log (p : ℝ)-Real.log P) ≠ 0)]
    have hneg : (∑ p ∈ (Icc 1 ⌈P*Real.exp b⌉₊).filter
        (fun p : ℕ => ¬(p.Prime ∧ h (Real.log (p : ℝ)-Real.log P) ≠ 0)),
        (χ (p : ZMod r)*(primeLog p : ℂ))*
          scaledTwist (fun y => (h y : ℂ)) (Real.log P) (-2*Real.pi*t) (Real.log (p : ℝ))) = 0 := by
      refine sum_eq_zero fun p hp => ?_
      have hb := (mem_filter.mp hp).2
      by_cases hp' : p.Prime
      · have hz : h (Real.log (p : ℝ)-Real.log P) = 0 := by
          by_contra! h
          exact hb ⟨hp',h⟩
        simp [scaledTwist,hz]
      · simp [primeLog,hp']
    rw [hneg,add_zero]
    refine sum_congr rfl fun p hp => ?_
    have hp' := (mem_filter.mp hp).2.1
    change logPrimeWeight h P p * χ (longBoxUnit r p : ZMod r) *
      oscillatoryPhase (Real.log (p : ℝ)-Real.log P) t = _
    rw [longBoxUnit_cast hs hP hr (show p ∈ longBox h P b from hp)]
    unfold logPrimeWeight scaledTwist oscillatoryPhase
    simp only [Complex.ofReal_mul,primeLog,if_pos hp']
    ring
  · by_cases h : χ=1
    · simp only [h,if_true]
      exact longBoxPole_fourier hs hc hP t
    · simp [h]

theorem longBoxSpectrum_bound {h : ℝ → ℝ} {a b : ℝ}
    (hs : tsupport h ⊆ Set.Icc a b) (hc : ContDiff ℝ (⊤ : ℕ∞) h) :
    ∃ C > (0 : ℝ), ∀ (r : ℕ) [NeZero r] (P t : ℝ),
      1 ≤ P → 1 ≤ a+Real.log P → (r : ℝ) < P*Real.exp a →
      ∀ χ : DirichletCharacter ℂ r,
      ‖longError (longBox h P b) (longBoxUnit r) (logPrimeWeight h P)
        (fun p => Real.log (p : ℝ)-Real.log P) (longBoxPole hs hc P) t χ‖ ≤
        C*Real.sqrt P*(Real.log ((r : ℝ)*(2+|-2*Real.pi*t|))+6) := by
  obtain ⟨C,hC,hErr⟩ := all_character_prime_mellin_error hc hs
  refine ⟨C,hC,fun r _ P t hP hPlog hr χ => ?_⟩
  rw [longBoxSpectrum_eq χ hs hc (zero_lt_one.trans_le hP) hr]
  exact hErr r χ P (-2*Real.pi*t) hP hPlog hr

end
end B22BalancedLongBoxSpectrum

end

section

open Finset MeasureTheory Set
open scoped Classical FourierTransform SchwartzMap

namespace B22BalancedGaussEnergy

noncomputable section

open B22BalancedGaussLogRow B22BalancedMellinRows B22BalancedLowMellin
open B22BalancedLogEnergy B22BalancedMellinTail B22BalancedLongBoxSpectrum

/-- Summing the physical Fourier bound first over actual unit numerators
uses the short character energy only once for the whole Mellin interval. -/
theorem gaussBox_energy {r g M : ℕ} [NeZero r]
    (s S : Finset ℕ) (a p : ℕ → (ZMod r)ˣ)
    (w v : ℕ → ℂ) (x y : ℕ → ℝ) (ρ : 𝓢(ℝ, ℂ))
    (u : ℕ → (ZMod r)ˣ)
    (hu : ∀ c ∈ (range (g*r)).filter (fun c => c.Coprime (g*r)), (u c : ZMod r) = (c : ZMod r))
    (hM : ∀ b ∈ s, b ≤ M) (hg : ∀ b ∈ s, g ∣ b)
    (hrep : ∀ b ∈ s, (a b : ZMod r) = (b/g : ℕ))
    {wPhys : ℝ → ℂ} {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hs : tsupport wPhys ⊆ Icc α β) (hw : ContDiff ℝ (⊤ : ℕ∞) wPhys)
    (hunit : ∀ x, ‖wPhys x‖ ≤ 1)
    {T R D P J : ℝ} (hT : 0 < T) (hR : 0 ≤ R) (hD : 0 ≤ D) (hP : 0 ≤ P) (hJ : 0 ≤ J)
    {j : ℕ} (hj : 1 < j)
    (hbudget : ∀ B ∈ Icc (-R) R, fourierDerivativeBudget (logTest wPhys B) j ≤ D)
    (hE : ∀ t ∈ Icc (-2*T) (2*T), ∀ χ, ‖longError S p v y ρ t χ‖^2 ≤ P)
    (hMass : ∀ c ∈ (range (g*r)).filter (fun c => c.Coprime (g*r)),
      spectrumMass (s ×ˢ S) (gaussAtoms a p w v (u c)) (gaussPole (r := r) s w x ρ) ≤ J) :
    (∑ c ∈ (range (g*r)).filter (fun c => c.Coprime (g*r)),
      ∫ B in Icc (-R) R,
        ‖logRow (s ×ˢ S) (gaussAtoms a p w v (u c)) (fun z => x z.1+y z.2)
          (gaussPole (r := r) s w x ρ) (logTestSchwartz hα hαβ hs hw B)‖^2) ≤
      (2*α⁻¹)*(4*T) * ((g : ℝ)*(r : ℝ)*P*(↑(M/(g*r)+1)*(∑ b ∈ s, ‖w b‖^2))) +
        ((g*r : ℕ) : ℝ) * (4*R*(2*(D*J)*(T^(1-(j : ℝ))/((j : ℝ)-1)))^2) := by
  let U := (range (g*r)).filter (fun c => c.Coprime (g*r))
  let atom (c : ℕ) := gaussAtoms a p w v (u c)
  let pole := gaussPole (r := r) s w x ρ
  let σ (c : ℕ) (t : ℝ) := rowSpectrum (s ×ˢ S) (atom c) (fun z => x z.1+y z.2) pole t
  let H (c : ℕ) (B : ℝ) := logRow (s ×ˢ S) (atom c) (fun z => x z.1+y z.2) pole
    (logTestSchwartz hα hαβ hs hw B)
  let E := 4*R*(2*(D*J)*(T^(1-(j : ℝ))/((j : ℝ)-1)))^2
  let N := (g : ℝ)*(r : ℝ)*P*(↑(M/(g*r)+1)*(∑ b ∈ s, ‖w b‖^2))
  have hj' : (1 : ℝ) < j := by exact_mod_cast hj
  have hE' : 0 ≤ E := by dsimp only [E]; positivity
  have hpt (c : ℕ) (hc : c ∈ U) :
      (∫ B in Icc (-R) R, ‖H c B‖^2) ≤
        (2*α⁻¹)*(∫ t in Icc (-2*T) (2*T), ‖σ c t‖^2)+E := by
    have h := log_row_energy (s ×ˢ S) (atom c) (fun z => x z.1+y z.2) pole
      hα hαβ hs hw hunit hT hR hD hj hbudget
    refine h.trans ?_
    dsimp only [E]
    have hm : 0 ≤ spectrumMass (s ×ˢ S) (atom c) pole := by
      unfold spectrumMass
      exact add_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
    have hMp : spectrumMass (s ×ˢ S) (atom c) pole ≤ J := hMass c hc
    gcongr
  have hi (c : ℕ) : IntegrableOn (fun t => ‖σ c t‖^2) (Icc (-2*T) (2*T)) := by
    have h := rowSpectrum_continuous (s ×ˢ S) (atom c) (fun z => x z.1+y z.2) pole
    exact (h.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hnum : (∑ c ∈ U, ∫ t in Icc (-2*T) (2*T), ‖σ c t‖^2) ≤ (4*T)*N := by
    rw [← integral_finsetSum U (fun c _ => hi c)]
    calc
      _ ≤ ∫ t in Icc (-2*T) (2*T), N := by
        apply setIntegral_mono_on (integrable_finsetSum U (fun c _ => hi c))
          (integrableOn_const isCompact_Icc.measure_ne_top) measurableSet_Icc
        exact fun t ht => gauss_rowSpectrum_energy s S a p w v x y ρ t u hu hM hg hrep hP (hE t ht)
      _ = _ := by
        rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith)]
        ring
  have hU : (U.card : ℝ) ≤ ((g*r : ℕ) : ℝ) := by
    have h := card_filter_le (s := range (g*r)) (fun c => c.Coprime (g*r))
    rw [card_range] at h
    exact_mod_cast h
  change (∑ c ∈ U, ∫ B in Icc (-R) R, ‖H c B‖^2) ≤ _
  calc
    _ ≤ ∑ c ∈ U, ((2*α⁻¹)*(∫ t in Icc (-2*T) (2*T), ‖σ c t‖^2)+E) := sum_le_sum hpt
    _ = (2*α⁻¹)*(∑ c ∈ U, ∫ t in Icc (-2*T) (2*T), ‖σ c t‖^2)+(U.card : ℝ)*E := by
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
    _ ≤ (2*α⁻¹)*((4*T)*N)+((g*r : ℕ) : ℝ)*E := add_le_add
      (mul_le_mul_of_nonneg_left hnum (by positivity)) (mul_le_mul_of_nonneg_right hU hE')
    _ = _ := by dsimp only [E,N]; ring

end
end B22BalancedGaussEnergy

end
