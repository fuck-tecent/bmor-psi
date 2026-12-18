import Conjectures.Erdos.P269.Part48
noncomputable section
/- Inlined local module DependentTripleIrrational. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]









/-! The dependent reciprocal branch at a common convergent scale. -/

namespace Erdos269Proof.DependentTriple

open Filter
open scoped Classical

private theorem isolated_focal_phase_bound (x : Fin 3 → ℝ) {C θ φ : ℝ}
    (hC : 0 ≤ C) (hcap : |x 0-x 1| ≤ C)
    (hModel : x 2 = θ*x 0 + (1-θ)*x 1 + φ) :
    ∀ i, |x i-x 0| ≤ (1+|1-θ|)*C + |φ| := by
  intro i
  fin_cases i
  · change |x 0-x 0| ≤ _
    rw [sub_self, abs_zero]
    positivity
  · change |x 1-x 0| ≤ _
    rw [abs_sub_comm]
    linarith only [hcap,mul_nonneg (abs_nonneg (1-θ)) hC,abs_nonneg φ]
  · change |x 2-x 0| ≤ _
    have heq : x 2-x 0 = (1-θ)*(x 1-x 0)+φ := by rw [hModel]; ring
    rw [heq]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_sub_comm (x 1)]
    linarith only [mul_le_mul_of_nonneg_left hcap (abs_nonneg (1-θ)), hC]

private theorem isolated_focal_reindex_phase {P : Finset ℕ} (enum : Fin 3 ≃ P)
    (base : Fin 3 → ℤ) {T δ : ℝ}
    (hphase : ∀ i, |(base i : ℝ)*Real.log (enum i : ℕ)-T| ≤ δ) (q : P) :
    |T-(base (enum.symm q) : ℝ)*Real.log (q : ℕ)| ≤ δ := by
  simpa only [Equiv.apply_symm_apply,abs_sub_comm] using hphase (enum.symm q)

private theorem isolated_focal_copy_midpoint {P : Finset ℕ} (p q r : P)
    (base u g e d : P → ℤ) {a b D v : ℤ} (hD : D ≠ 0)
    (hp : Real.log (p : ℕ) ≠ 0) (hq : Real.log (q : ℕ) ≠ 0) (hr : Real.log (r : ℕ) ≠ 0)
    (hrel : (a : ℝ)/Real.log (p : ℕ) + (b : ℝ)/Real.log (q : ℕ) + (D : ℝ)/Real.log (r : ℕ) = 0)
    (hv : v = 0)
    (hBase : a*base p+b*base q+D*base r = -v)
    (hu : a*u p+b*u q+D*u r = 0) (hg : a*g p+b*g q+D*g r = 0)
    (he : a*e p+b*e q+D*e r = 0) (hd : a*d p+b*d q+D*d r = 0) :
    let θ := -(a : ℝ)*Real.log (r : ℕ)/((D : ℝ)*Real.log (p : ℕ))
    ∀ i, let t := focalRowTime base u g e d i
      t r = θ*t p + (1-θ)*t q := by
  intro θ i
  have hz := copied_reciprocal_relation hBase hu hg he hd i
  have h := reciprocal_clock_affine_time hp hq hr hD hrel hz
  simpa only [focalRowTime,hv,Int.cast_zero,zero_mul,zero_div,sub_zero] using h

theorem irrational_of_normalized_reciprocal_relation {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (enum : Fin 3 ≃ P) {a b D v : ℤ} (hD : 0 < D)
    (hrel : (a : ℝ)/Real.log (enum 0 : ℕ) + (b : ℝ)/Real.log (enum 1 : ℕ) + (D : ℝ)/Real.log (enum 2 : ℕ) = 0)
    (hcase : (D = 1 ∧ v = 0 ∧ a = -1 ∧ b = -1) ∨ (2 ≤ D ∧ v = 1 ∧ Int.gcd (Int.gcd a b : ℤ) D = 1)) :
    Irrational (Erdos269.series (P : Set ℕ)) := by
  let p := fun i : Fin 3 => (enum i : ℕ)
  let l := fun i : Fin 3 => Real.log (p i)
  let aV : Fin 3 → ℤ := ![a,b,D]
  have hp (i : Fin 3) : (p i).Prime := hP _ (enum i).property
  have hinj : Function.Injective p := fun _ _ h => enum.injective (Subtype.ext h)
  have hl (i : Fin 3) : 0 < l i := Real.log_pos (by exact_mod_cast (hp i).one_lt)
  have hcard : P.card = 3 := by
    have h := Fintype.card_congr enum
    simpa only [Fintype.card_fin, Fintype.card_coe] using h.symm
  have haV : ∃ i, aV i ≠ 0 := ⟨2, hD.ne'⟩
  have hrelV : (∑ i, (aV i : ℝ)/Real.log (p i)) = 0 := by
    rw [Fin.sum_univ_three]
    exact hrel
  obtain ⟨c, κ, hc, hκ, hsep, hobs⟩ := prime_dependent_observed_exception_bounds p hp hinj aV haV hrelV
  have hsepP : PrimeLogSeparation (fun p : P => (p : ℕ)) c κ := by
    simpa only [p, Equiv.apply_symm_apply] using primeLogSeparation_reindex hsep enum.symm
  obtain ⟨rot, hrot⟩ := rotationFiniteType_of_primeLogSeparation hp hc hsep (i := 0) (j := 1) (by decide)
  let k : ℕ := max 1 ⌈κ⌉₊
  let σ := rotationPowerSaving k
  let η := σ/(4*(k : ℝ))
  have hk : 0 < k := zero_lt_one.trans_le (le_max_left _ _)
  have hη : 0 < η := div_pos (rotationPowerSaving_bounds hk).1 (by positivity)
  obtain ⟨β, hβ, hβ', hβκ, hβ₁, hβ₂⟩ := exists_focal_power_exponent hκ
  let J := κ+2
  have hJ : 0 < J := by dsimp [J]; linarith only [hκ]
  let L := l 0 + l 1 + l 2
  let ℓ := min (l 0) (min (l 1) (l 2))
  have hL : 0 < L := add_pos (add_pos (hl 0) (hl 1)) (hl 2)
  have hℓ : 0 < ℓ := lt_min (hl 0) (lt_min (hl 1) (hl 2))
  have hLogs (i : Fin 3) : ℓ ≤ l i ∧ l i ≤ L := by
    fin_cases i
    · change ℓ ≤ l 0 ∧ l 0 ≤ L
      exact ⟨min_le_left _ _, by dsimp [L]; linarith only [hl 1,hl 2]⟩
    · change ℓ ≤ l 1 ∧ l 1 ≤ L
      exact ⟨(min_le_right _ _).trans (min_le_left _ _), by dsimp [L]; linarith only [hl 0,hl 2]⟩
    · change ℓ ≤ l 2 ∧ l 2 ≤ L
      exact ⟨(min_le_right _ _).trans (min_le_right _ _), by dsimp [L]; linarith only [hl 0,hl 1]⟩
  have hLogP (q : P) : ℓ ≤ Real.log (q : ℕ) ∧ Real.log (q : ℕ) ≤ L := by
    simpa only [l, p, Equiv.apply_symm_apply] using hLogs (enum.symm q)
  let θ := -(a : ℝ)*l 2/((D : ℝ)*l 0)
  let φ := -(v : ℝ)*l 2/(D : ℝ)
  let triple := decide (v = 0)
  let weights := focalWeights (p 0) (p 1) (p 2) triple
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hv : |v| ≤ 1 ∧ |v| < D := by
    rcases hcase with ⟨hD₁,hv₀,_,_⟩ | ⟨hD₂,hv₁,_⟩
    · rw [hD₁,hv₀]
      norm_num
    · rw [hv₁,abs_one]
      exact ⟨le_rfl,by omega⟩
  have hθ : triple = true → 0 < θ ∧ θ < 1 := by
    intro ht
    have hv : v = 0 := of_decide_eq_true ht
    rcases hcase with ⟨h₁,_,ha,hb⟩ | ⟨_,hbad,_⟩
    · have hr : 1/l 0 + 1/l 1 = 1/l 2 := by
        have h : (a : ℝ)/l 0 + (b : ℝ)/l 1 + (D : ℝ)/l 2 = 0 := hrel
        rw [ha,hb,h₁] at h
        simp only [Int.cast_neg,Int.cast_one,neg_div] at h
        linarith only [h]
      simpa [θ,ha,h₁] using reciprocal_clock_middle (hl 0) (hl 1) (hl 2) hr
    · omega
  have hwSum : weights 0 + weights 1 + weights 2 = 0 := focalWeights_sum _ _ _ _
  have hpOne (i : Fin 3) : (1 : ℝ) < p i := by exact_mod_cast (hp i).one_lt
  have hwEffect : weights 1 + (1-θ)*weights 2 ≠ 0 := focalWeights_effective (hpOne 0) (hpOne 1) (hpOne 2) _ hθ
  obtain ⟨n₀,m₀,k₀,hres⟩ : ∃ n m k : ℤ, -(a*n+b*m) = D*k+v := by
    rcases hcase with ⟨_,rfl,_,_⟩ | ⟨_,rfl,hprim⟩
    · exact ⟨0,0,0,by ring⟩
    · exact primitive_phase_residue hprim
  obtain ⟨K,U,C,A,E,hK,hU,hC,hA,hReturns⟩ :=
    eventually_joint_focal_returns p hp hinj hD hrel hrot hJ hβ hβ'
  let low := 4*K+2*K*L+3
  let high := 2*low
  let timeCap := high+4*K+1
  have hLow : 4*K+1 < low := by dsimp [low]; nlinarith only [mul_pos hK hL]
  have hLow₀ : 0 < low := (by positivity : 0 < 4*K+1).trans hLow
  have hHigh : low < high := by dsimp [high]; linarith only [hLow₀]
  have hTime : 0 < timeCap := by dsimp [timeCap,high]; positivity
  have hObs := hobs β hβ hβ' hβκ (low-1) (high+1) K hK (by linarith only [hHigh]) (by
    intro i j
    have hx := mul_le_mul_of_nonneg_left (add_le_add (hLogs i).2 (hLogs j).2) hK.le
    dsimp [low]
    linarith only [hx,hK])
  let arcFloor := A/(4*l 1*(D : ℝ))
  have hArcFloor : 0 < arcFloor := div_pos hA (mul_pos (mul_pos (by norm_num) (hl 1)) hDR)
  obtain ⟨Cpop,M₁,hCpop,hM₁,hCandidates⟩ := eventually_joint_residue_candidates hrot hk hArcFloor
    ((div_lt_div_iff_of_pos_right (hl 0)).mpr hHigh) hD hres (K := E)
  have hpq : enum 0 ≠ enum 1 := enum.injective.ne (by decide)
  have hpr : enum 0 ≠ enum 2 := enum.injective.ne (by decide)
  have hqr : enum 1 ≠ enum 2 := enum.injective.ne (by decide)
  have hModel := eventually_focal_model_selection hP (enum 0) (enum 1) hpq hcard hc hsepP hrot
    (hl 0) (mul_pos (sq_pos_of_ne_zero hDR.ne') (hl 0)) hK hM₁ hTime
    (show β < 1/9 by linarith only [hβ']) weights hwSum hwEffect hβ₁ hβ₂ (v := φ)
  let JH := 3/ℓ
  let δ := (1+|1-θ|)*C + |φ|
  let Cε := 4*(1+|1-θ|)*C
  have hJH : 0 < JH := by dsimp [JH]; positivity
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hCε : 0 < Cε := by dsimp [Cε]; positivity
  have hDnat : 0 < D.toNat := by omega
  have hBuffer := eventually_clock_buffer_parameters P (D₀ := J) hc (by linarith only [hκ] : 0 ≤ κ)
    (by norm_num : (0 : ℝ) < 2) hJH hℓ (by dsimp [JH]; rw [div_mul_cancel₀ _ hℓ.ne']; norm_num)
    hCε (abs_nonneg φ) hDnat (by dsimp [J]; linarith) (by dsimp [J]; linarith only [hκ])
  have hLinear := eventually_clock_roster_error_lt_linear hJH (by norm_num : (0 : ℝ) ≤ 2) hU.le hδ hL.le (K := 2*J)
  have hSmallε := Real.tendsto_log_atTop.eventually (eventually_const_mul_rpow_lt (A := Cε) (B := 1/2)
    (show -J < 0 by linarith only [hJ]) (by norm_num : (0 : ℝ) < 1/2))
  rw [irrational_iff_ne_rational]
  intro numerator denominator hden hrat
  have hdenR : (denominator : ℝ) ≠ 0 := by exact_mod_cast hden
  have hseries : (denominator : ℝ)*Erdos269.series (P : Set ℕ) = numerator := by
    simpa only [mul_comm] using (eq_div_iff hdenR).mp hrat
  have hEnd := eventually_indexed_focal_contradiction hP (by omega) (enum 0) hden hseries hTime
    (by norm_num [hcard] : (P.card : ℝ)+1 < (P.card : ℝ)*2) hJH hU.le
    (show 0 < β/10 by positivity) hη (show 0 ≤ 2*M₁+1 by positivity) hCpop (hl 0)
    (L₀ := 2*J) (E := E) (D := 1) (δ := δ)
  apply not_eventually_false_on_convergents hrot.ratioIrrational
  filter_upwards [hReturns,hCandidates,hObs,hModel,hBuffer,hLinear,hSmallε,hEnd,
    eventually_gt_atTop (1 : ℝ),Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))]
    with N hReturns hCandidates hObs hModel hBuffer hLinear hSmallε hEnd hN hLog
  intro s hs
  let H := ⌈JH*Real.log N⌉₊
  let cutoff := 2*Real.log N
  let eps := Cε*(Real.log N)^(-J)
  let middle := 2*eps
  obtain ⟨hH,hε,hMid,hCut,hSpan,hSepCut,hSafe⟩ := hBuffer
  have hN₀ := zero_lt_one.trans hN
  have hLog₀ := zero_lt_one.trans_le hLog
  obtain ⟨u,g,e,d,B,Q,ε,w,hεSign,hw,hwSmall,hwLower,hwUpper,huSize,hShift,hRel,hAux,huSign,hgSign,
    hdLow,heLow,hdSize,hePair,hdSmall,hRepresent⟩ := hReturns s hs
  obtain ⟨forward,lower,len,hlen,hlen₁,hlenLow,horient,harc⟩ :=
    exists_oriented_focal_arc (hl 1) hDR hLog₀ hεSign hw hwSmall hwLower
  obtain ⟨M,n₁,k₁,F,hM,hF,hPop,hCandidate⟩ := hCandidates lower len hlen.le hlen₁ hlenLow
  let index := residueReferenceIndex D n₁ hD.ne'
  let mLift (j : ℕ) := ⌊((n₁ : ℝ)*(l 0/l 1) - m₀ - lower)/(D : ℝ) + (j : ℝ)*(l 0/l 1)⌋
  let base (j : ℕ) : Fin 3 → ℤ := ![index j, residueRowIndex (l 0/l 1) lower D n₁ m₀ j,
    residueThirdIndex (l 0/l 1) lower a b D n₁ m₀ k₁ j]
  let baseP := fun j q => base j (enum.symm q)
  let uP := fun q => u (enum.symm q)
  let gP := fun q => g (enum.symm q)
  let eP := fun q => e (enum.symm q)
  let dP := fun q => d (enum.symm q)
  let offset := fun q : P => if q = enum 2 then -v else 0
  let x := fun j i => (base j i : ℝ)*l i
  have hx₀ (j : ℕ) : x j 0 = (index j : ℝ)*l 0 := rfl
  have ht (j : ℕ) (hj : j ∈ F) : low*N ≤ x j 0 ∧ x j 0 ≤ high*N := by
    have h := hCandidate j hj
    have heq (t : ℝ) : (t/l 0)*N*l 0 = t*N := by rw [mul_right_comm,div_mul_cancel₀ _ (hl 0).ne']
    rw [hx₀ j]
    exact ⟨by simpa only [heq] using mul_le_mul_of_nonneg_right h.1 (hl 0).le,
      by simpa only [heq] using mul_le_mul_of_nonneg_right h.2.1 (hl 0).le⟩
  have hxRel (j : ℕ) (hj : j ∈ F) : a*base j 0 + b*base j 1 + D*base j 2 = -v := (hCandidate j hj).2.2.2
  have hxModel (j : ℕ) (hj : j ∈ F) : x j 2 = θ*x j 0 + (1-θ)*x j 1 + φ := by
    have h := reciprocal_clock_affine_time (hl 0).ne' (hl 1).ne' (hl 2).ne' hD.ne' hrel (hxRel j hj)
    simpa only [x,θ,φ,sub_eq_add_neg,neg_mul,neg_div] using h
  have hxSign (j : ℕ) (hj : j ∈ F) : w/4 ≤ (ε : ℝ)*(x j 0-x j 1) ∧ (ε : ℝ)*(x j 0-x j 1) ≤ w/2 := by
    have hh := harc _ (hCandidate j hj).2.2.1
    have heq : l 1*((index j : ℝ)*(l 0/l 1) - residueRowIndex (l 0/l 1) lower D n₁ m₀ j) = x j 0-x j 1 := by
      change l 1*((base j 0 : ℝ)*(l 0/l 1)-(base j 1 : ℝ)) = (base j 0 : ℝ)*l 0-(base j 1 : ℝ)*l 1
      field_simp [(hl 1).ne'] <;> ring
    rwa [heq] at hh
  have hxGap (j : ℕ) (hj : j ∈ F) : |x j 0-x j 1| ≤ w/2 := by
    have hh := hxSign j hj
    have hεR : |(ε : ℝ)| = 1 := by exact_mod_cast hεSign
    have hz : 0 ≤ (ε : ℝ)*(x j 0-x j 1) := (by positivity : 0 ≤ w/4).trans hh.1
    simpa only [abs_mul,hεR,one_mul] using
      (show |(ε : ℝ)*(x j 0-x j 1)| ≤ w/2 by rw [abs_of_nonneg hz]; exact hh.2)
  have hLogPow : (Real.log N)^(-J) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hLog (neg_nonpos.mpr hJ.le)
  have hxPhase (j : ℕ) (hj : j ∈ F) (i : Fin 3) : |x j i-x j 0| ≤ δ :=
    isolated_focal_phase_bound (x j) hC.le
      ((hxGap j hj).trans (by linarith only [hwUpper,mul_le_mul_of_nonneg_left hLogPow hC.le,hC]))
      (hxModel j hj) i
  have hxPhaseP (j : ℕ) (hj : j ∈ F) (q : P) : |(index j : ℝ)*l 0 - (baseP j q : ℝ)*Real.log (q : ℕ)| ≤ δ := by
    apply isolated_focal_reindex_phase enum (base j)
    intro i
    change |x j i - (index j : ℝ)*l 0| ≤ δ
    rw [← hx₀ j]
    exact hxPhase j hj i
  have hClock j hj := focal_copy_time_windows (enum 0) (baseP j) uP gP eP dP (A := cutoff) (H := H) hN₀ hK.le
    (fun q => ⟨hℓ.trans_le (hLogP q).1,(hLogP q).2⟩) (ht j hj)
    (fun q => by rw [hx₀ j,abs_sub_comm]; exact hxPhaseP j hj q)
    (fun q => by simpa only [uP,gP,eP,dP,l,p,Equiv.apply_symm_apply] using hShift (enum.symm q))
    hLow (by nlinarith only [hLinear,show 0 ≤ (H : ℝ)*L by positivity,show 0 ≤ U*L*(Real.log N)^(2*J) by positivity])
    (by nlinarith only [hLinear,show 0 ≤ cutoff by positivity,show 0 ≤ U*L*(Real.log N)^(2*J) by positivity])
  let rTimes := fun i => (d i : ℝ)*l i
  let sTimes := fun i => (e i : ℝ)*l i
  obtain ⟨polyBad,hPolyBad,hCorrection⟩ := hModel M hM F hF D n₁ m₀ hD mLift x rTimes sTimes hdLow heLow.le
    (hdSize 0).1 (fun i => (hShift i).2.2.1) (fun i => (hdSize i).2) (fun i => hePair i 0)
    (fun j hj => ⟨rfl,rfl,hxModel j hj⟩)
    (fun j hj i => by simpa only [x,rTimes,sTimes,baseP,uP,gP,eP,dP,l,p,Equiv.symm_apply_apply] using (hClock j hj).2.2 (enum i))
  obtain ⟨centers,hCenters⟩ := exists_integer_candidate_centers D n₁ hD.ne' baseP
  let actualF := F.map index
  let obs := fun q => focalObservedIndices actualF (clockOffsetRoster P H) centers uP q
  have hObservedBase (n : ℤ) (hn : n ∈ actualF) :
      low*N ≤ (n : ℝ)*l 0 ∧ (n : ℝ)*l 0 ≤ high*N := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hn
    exact ht j hj
  have hObservedPhase (n : ℤ) (hn : n ∈ actualF) (q : P) :
      |(n : ℝ)*l 0-(centers n q : ℝ)*Real.log (q : ℕ)| ≤ δ := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hn
    rw [hCenters j]
    exact hxPhaseP j hj q
  have hObservedTime : ∀ q : P, ∀ j ∈ obs q,
      (low-1)*N ≤ (j : ℝ)*Real.log (q : ℕ) ∧ (j : ℝ)*Real.log (q : ℕ) ≤ (high+1)*N := by
    apply focalObservedIndices_clocks_in_window hL.le (fun q => ⟨(hℓ.trans_le (hLogP q).1).le,(hLogP q).2⟩)
      hObservedBase hObservedPhase (fun q => (huSize (enum.symm q)).2)
    change ((H : ℝ)+U*(Real.log N)^(2*J))*L + δ ≤ N
    nlinarith only [hLinear,show 0 ≤ cutoff by positivity]
  have hBadRow (q : P) : ∃ bad : Finset ℤ, (bad.card : ℝ) ≤ 8*N^(1-β/10) ∧
      ∀ j ∈ obs q, delta ((gP q : ℝ)*Real.log (q : ℕ))
        (delta ((eP q : ℝ)*Real.log (q : ℕ)) (delta ((dP q : ℝ)*Real.log (q : ℕ))
          (count (P.erase (q : ℕ))))) ((j : ℝ)*Real.log (q : ℕ)) ≠ 0 → j ∈ bad := by
    let i := enum.symm q
    let π : Equiv.Perm (Fin 3) := Equiv.addRight i
    have h₀ : π 0 = i := zero_add _
    have h₁ : π 1 = i+1 := by change (1 : Fin 3)+i = i+1; exact add_comm _ _
    have h₂ : π 2 = i+2 := by change (2 : Fin 3)+i = i+2; exact add_comm _ _
    have hqp : enum i = q := enum.apply_symm_apply q
    have hErase := triple_row_erase (π.trans enum)
    change P.erase (enum (π 0) : ℕ) = {(enum (π 1) : ℕ),(enum (π 2) : ℕ)} at hErase
    rw [h₀,h₁,h₂,hqp] at hErase
    have hT := hObs s hs π (obs q)
    dsimp only at hT
    rw [h₀,h₁,h₂] at hT
    obtain ⟨bad,hNum,hSupp⟩ := hT
      (by simpa only [p,i,Equiv.apply_symm_apply] using hObservedTime q)
      (rTimes i) (sTimes i) ((g i : ℝ)*l i) (B i) (Q i) (e (i+1)) (e (i+2))
      (hShift i).2.2.2 (hShift i).2.2.1 (hShift i).2.1 (hRepresent i).1 (hRepresent i).2.1 (hRepresent i).2.2
      (hePair i (i+1)) (hePair i (i+2))
    exact ⟨bad,hNum,by simpa only [hErase,rTimes,sTimes,l,p,i,gP,eP,dP,Equiv.apply_symm_apply] using hSupp⟩
  choose bad hBadCard hBad using hBadRow
  have hLen : 2*Real.log N-1 ≤ cutoff-middle := by
    have h := (show eps < 1/2 by simpa only [Real.rpow_zero,mul_one] using hSmallε)
    change _ ≤ 2*Real.log N-2*eps
    linarith only [h]
  refine hEnd (H := H) (A := cutoff) (middle := middle) le_rfl (by positivity) hCut hLen D n₁ hD.ne' F polyBad
    baseP uP gP eP dP offset bad hPop hPolyBad (fun q => by simpa [uP,Nat.cast_natAbs,Int.cast_abs] using (huSize (enum.symm q)).2)
    hBadCard hxPhaseP ?_ ?_
  · intro j hj a ha t ht
    dsimp only
    intro hz
    apply hBad a.1 _ ?_ hz
    apply mem_focalObservedIndices.mpr
    refine ⟨index j,Finset.mem_map.mpr ⟨j,hj,rfl⟩,a,ha,rfl,t,ht,?_⟩
    rw [hCenters j]
  · intro j hj hnot
    let ref := fun i : FourCopies => focalRowTime (baseP j) uP gP eP dP i (enum 0)
    have hBaseP : a*baseP j (enum 0)+b*baseP j (enum 1)+D*baseP j (enum 2) = -v := by
      simpa only [baseP,Equiv.symm_apply_apply] using hxRel j hj
    have hRelP (f : Fin 3 → ℤ) (hf : f ∈ [u,g,e,d]) :
        a*f (enum.symm (enum 0))+b*f (enum.symm (enum 1))+D*f (enum.symm (enum 2)) = 0 := by
      simpa only [Equiv.symm_apply_apply] using hRel f hf
    have huRel := hRelP u (by simp)
    have hgRel := hRelP g (by simp)
    have heRel := hRelP e (by simp)
    have hdRel := hRelP d (by simp)
    have hSpread (i : FourCopies) :
        (1+|1-θ|)*|focalRowTime (baseP j) uP gP eP dP i (enum 1)-ref i| ≤ eps := by
      have hs₀ := copied_focal_target_spread (n := base j 0) (m := base j 1)
        (u₁ := u 0) (u₂ := u 1) (g₁ := g 0) (g₂ := g 1) (e₁ := e 0) (e₂ := e 1)
        (d₁ := d 0) (d₂ := d 1) (l₁ := l 0) (l₂ := l 1) i
      have hbnd : |focalRowTime (baseP j) uP gP eP dP i (enum 1)-ref i| ≤ 4*C*(Real.log N)^(-J) := by
        simp only [ref,focalRowTime,baseP,uP,gP,eP,dP,Equiv.symm_apply_apply]
        rw [abs_sub_comm]
        have hu := (hAux 1).1
        have hg := (hAux 1).2
        rw [abs_sub_comm] at hu hg
        linarith only [hs₀,hxGap j hj,hu,hg,hdSmall,hwUpper,show 0 ≤ C*(Real.log N)^(-J) by positivity]
      exact (mul_le_mul_of_nonneg_left hbnd (by positivity : 0 ≤ 1+|1-θ|)).trans_eq (by dsimp [eps,Cε]; ring)
    have hGeom := focal_buffers_of_reciprocal_clocks hP (enum 0) (enum 1) (enum 2) hpr hqr
      (triple_row_cases enum) (baseP j) uP gP eP dP hD hv.1 hv.2 hrel hBaseP huRel hgRel heRel hdRel hsepP
      hε.le hMid hSepCut hCut hSafe hℓ (fun q => (hLogP q).1) hSpan
      (by
        change |(v : ℝ)/(D : ℝ)*l 2| ≤ |φ|
        have heq : (v : ℝ)/(D : ℝ)*l 2 = -φ := by dsimp [φ]; ring
        rw [heq,abs_neg])
      (hClock j hj).2.1 hSpread
    have hOrder := focal_pair_order_of_oriented_spreads (enum 0) (enum 1) (baseP j) uP gP eP dP forward hw
      (by simp only [baseP,Equiv.symm_apply_apply,horient]; exact hxSign j hj)
      (by simp only [uP,Equiv.symm_apply_apply,horient]; exact huSign)
      (by simp only [gP,Equiv.symm_apply_apply,horient]; exact hgSign)
      (by simpa only [eP,dP,Equiv.symm_apply_apply] using hdSmall)
    have hMiddle : triple = true → ∀ i, let t := focalRowTime (baseP j) uP gP eP dP i
        t (enum 2) = θ*t (enum 0)+(1-θ)*t (enum 1) := by
      intro htr
      exact isolated_focal_copy_midpoint (enum 0) (enum 1) (enum 2) (baseP j) uP gP eP dP
        hD.ne' (hl 0).ne' (hl 1).ne' (hl 2).ne' hrel (of_decide_eq_true htr) hBaseP huRel hgRel heRel hdRel
    have hRows (q : P) : offset q = 0 ↔ q = enum 0 ∨ q = enum 1 ∨ (triple = true ∧ q = enum 2) := by
      rcases triple_row_cases enum q with rfl | rfl | rfl <;> simp [offset,triple,hpr,hqr,hpr.symm,hqr.symm]
    have hCorr : (∑ i, weights i * (rowClockShifts (baseP j) uP gP eP dP (enum i)).groupedDifference
        (fun t => smoothLogCount P t)) ≠ 0 := by
      simpa only [ClockShifts.groupedDifference,rowClockShifts,baseP,uP,gP,eP,dP,Equiv.symm_apply_apply,
        x,rTimes,sTimes,l,p] using hCorrection j hj hnot
    have hCorr' : (∑ i, weights i * (rowClockShifts (baseP j) uP gP eP dP (![enum 0,enum 1,enum 2] i)).groupedDifference
        (fun t => smoothLogCount P t)) ≠ 0 := by
      have heq : ![enum 0,enum 1,enum 2] = enum := by funext i; fin_cases i <;> rfl
      rwa [heq]
    exact ⟨ref,(hClock j hj).1,(hClock j hj).2.1,hGeom,
      focal_comparison_of_weighted_digits (enum 0) (enum 1) (enum 2) (baseP j) uP gP eP dP offset forward triple
        hRows hOrder hθ hMiddle hCorr'⟩

theorem irrational_of_reciprocal_dependent_triple {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (enum : Fin 3 ≃ P)
    {a b c : ℤ} (hnz : a*b*c ≠ 0)
    (hrel : (a : ℝ)/Real.log (enum 0 : ℕ) + (b : ℝ)/Real.log (enum 1 : ℕ) + (c : ℝ)/Real.log (enum 2 : ℕ) = 0) :
    Irrational (Erdos269.series (P : Set ℕ)) := by
  let l := fun i : Fin 3 => Real.log (enum i : ℕ)
  have hl (i : Fin 3) : 0 < l i := Real.log_pos (by exact_mod_cast (hP _ (enum i).property).one_lt)
  obtain ⟨π, h⟩ := exists_focal_reciprocal_relation l hl hnz hrel
  rcases h with ⟨x,y,D,hD,hprim,_,hrel⟩ | h
  · exact irrational_of_normalized_reciprocal_relation hP (π.trans enum) (v := 1) (by omega) hrel
      (Or.inr ⟨hD,rfl,hprim⟩)
  · apply irrational_of_normalized_reciprocal_relation hP (π.trans enum) (a := -1) (b := -1) (D := 1) (v := 0) (by norm_num)
    · change ((-1 : ℤ) : ℝ)/l (π 0)+((-1 : ℤ) : ℝ)/l (π 1)+((1 : ℤ) : ℝ)/l (π 2) = 0
      simp only [Int.cast_neg,Int.cast_one,neg_div]
      linarith only [h]
    · exact Or.inl ⟨rfl,rfl,rfl,rfl⟩

theorem reciprocal_dependent_prime_triple_branch (p : Fin 3 → ℕ) (hp : ∀ i, (p i).Prime) (hmono : StrictMono p)
    (h : ∃ a b c : ℤ, Int.gcd (Int.gcd a b : ℤ) c = 1 ∧ a*b*c ≠ 0 ∧
      (a : ℝ)/Real.log (p 0)+(b : ℝ)/Real.log (p 1)+(c : ℝ)/Real.log (p 2) = 0) :
    Irrational (Erdos269.series (Set.range p)) := by
  obtain ⟨a,b,c,_,hnz,hrel⟩ := h
  let P := Finset.univ.image p
  let row (i : Fin 3) : P := ⟨p i, Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have hRow : Function.Bijective row := by
    constructor
    · intro i j h
      exact hmono.injective (congrArg Subtype.val h)
    · intro q
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp q.property
      exact ⟨i,Subtype.ext hi⟩
  let e := Equiv.ofBijective row hRow
  have hP (q : ℕ) (hq : q ∈ P) : q.Prime := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    exact hp i
  have hRange : (P : Set ℕ) = Set.range p := by ext q; simp [P]
  rw [← hRange]
  exact irrational_of_reciprocal_dependent_triple hP e hnz hrel

end Erdos269Proof.DependentTriple



end

/- Inlined local module PrimeReciprocalForcingClosure. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Recurrent scales supply the eventual packet for each rational denominator. -/

namespace Erdos269Proof

open Filter

theorem target_irrational_of_recurrent_prefix_packets
    {P : Set ℕ} {p : ℕ} (hp : p.Prime) (hpP : p ∈ P)
    {Frame : ℕ → Type*} (hframes : ∃ᶠ n : ℕ in atTop, Nonempty (Frame n))
    (hpackets : ∀ b : ℤ, b ≠ 0 → ∀ᶠ n : ℕ in atTop, ∀ _frame : Frame n,
      ∃ (I : Type*) (inst : Fintype I), Nonempty (@PrefixForcingSample P I inst b)) :
    Irrational (Erdos269.series P) := by
  rw [irrational_iff_ne_rational]
  intro numerator denominator hdenominator heq
  obtain ⟨_, ⟨frame⟩, hpackets⟩ := (hframes.and_eventually (hpackets denominator hdenominator)).exists
  obtain ⟨_, _, ⟨packet⟩⟩ := hpackets frame
  have hdenominator' : (denominator : ℝ) ≠ 0 := by exact_mod_cast hdenominator
  exact packet.impossible_of_rational hp hpP hdenominator
    (by simpa [mul_comm] using (eq_div_iff hdenominator').mp heq)

theorem erdos269_irrational_of_higher_rank_case
    (higher : ∀ {r : ℕ}, 3 ≤ r → ∀ p : Fin r → ℕ, (∀ i, (p i).Prime) → StrictMono p →
      (r = 3 → LinearIndependent ℚ (spectralReciprocals p)) →
      Irrational (Erdos269.series (Set.range p)))
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hcard : 2 ≤ P.card) :
    Irrational (Erdos269.series (P : Set ℕ)) :=
  erdos269_irrational_of_reciprocal_cases
    DependentTriple.reciprocal_dependent_prime_triple_branch higher P hP hcard

end Erdos269Proof


end

/- Inlined local module PrimeReciprocalDenominatorForcing. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! A rational denominator is fixed before constructing its recurrent forcing packet. -/
namespace Erdos269Proof

theorem target_irrational_of_denominator_packets
    {P : Set ℕ}
    (packets : ∀ denominator : ℤ, denominator ≠ 0 →
      ∃ p ∈ P, p.Prime ∧
        ∃ (I : Type) (inst : Fintype I), Nonempty (@PrefixForcingSample P I inst denominator)) :
    Irrational (Erdos269.series P) := by
  rw [irrational_iff_ne_rational]
  intro numerator denominator hdenominator heq
  obtain ⟨p, hpP, hp, _, _, ⟨packet⟩⟩ := packets denominator hdenominator
  have hdenominator' : (denominator : ℝ) ≠ 0 := by exact_mod_cast hdenominator
  exact packet.impossible_of_rational hp hpP hdenominator
    (by simpa only [mul_comm] using (eq_div_iff hdenominator').mp heq)

theorem erdos269_irrational_of_finite_prime_packets
    (build : ∀ {r : ℕ} (_hr : 3 ≤ r) {P : Finset ℕ} (labels : Fin r ≃ P),
      (∀ p ∈ P, Nat.Prime p) →
      (r = 3 → LinearIndependent ℚ (spectralReciprocals (fun j => (labels j : ℕ)))) →
      ∀ denominator : ℤ, denominator ≠ 0 →
        ∃ (I : Type) (inst : Fintype I), Nonempty (@PrefixForcingSample (P : Set ℕ) I inst denominator))
    (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (hcard : 2 ≤ P.card) :
    Irrational (Erdos269.series (P : Set ℕ)) := by
  apply erdos269_irrational_of_higher_rank_case _ P hP hcard
  intro r hr primes hprime hmono htriple
  let Q := Finset.univ.image primes
  have hmem (j : Fin r) : primes j ∈ Q := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  let value (j : Fin r) : Q := ⟨primes j, hmem j⟩
  have hValue : Function.Bijective value := by
    constructor
    · intro i j hij
      exact hmono.injective (congrArg Subtype.val hij)
    · intro q
      obtain ⟨j, _, he⟩ := Finset.mem_image.mp q.property
      exact ⟨j, Subtype.ext he⟩
  let labels := Equiv.ofBijective value hValue
  have hQ (q : ℕ) (hq : q ∈ Q) : q.Prime := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    exact hprime i
  have hRange : Set.range primes = (Q : Set ℕ) := by
    ext q
    simp [Q]
  rw [hRange]
  apply target_irrational_of_denominator_packets
  intro b hb
  let ref : Fin r := ⟨0, by omega⟩
  exact ⟨primes ref, hmem ref, hprime ref, build hr labels hQ htriple b hb⟩

end Erdos269Proof

end

/- Inlined local module SpectralPrimeExactTarget. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Close the exact finite-prime target from the packets on the canonical spectral prime roster. -/
namespace Erdos269Proof

theorem erdos269_target_of_spectral_packets
    (packets : ∀ {r : ℕ} {p : Fin r → ℕ} (S : SpectralPrimeFixedForcing p)
      (denominator : ℤ), denominator ≠ 0 →
        ∃ (I : Type) (inst : Fintype I),
          Nonempty (@PrefixForcingSample (S.P : Set ℕ) I inst denominator)) :
    True ↔ ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → P.card ≥ 2 → Irrational (Erdos269.series (P : Set ℕ)) := by
  refine ⟨fun _ P hP hcard => erdos269_irrational_of_higher_rank_case ?_ P hP hcard, fun _ => trivial⟩
  intro r hr primes hp hm htriple
  obtain ⟨S⟩ := exists_spectralPrimeFixedForcing hr primes hp hm.injective htriple
  have hRange : Set.range primes = (S.P : Set ℕ) := by
    ext q
    constructor
    · rintro ⟨i, rfl⟩
      rw [← S.labelValue i]
      exact (S.labels i).property
    · intro hq
      obtain ⟨i, hi⟩ := S.labels.surjective ⟨q, hq⟩
      exact ⟨i, (S.labelValue i).symm.trans (congrArg Subtype.val hi)⟩
  rw [hRange]
  apply target_irrational_of_denominator_packets
  intro b hb
  exact ⟨S.labels S.ref, (S.labels S.ref).property, S.prime _ (S.labels S.ref).property, packets S b hb⟩

end Erdos269Proof

end

/- Inlined local module SpectralPrimeRankedDriver. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! The rank and all stage budgets are selected before a recurring normalized frame is used. -/
namespace Erdos269Proof

open Filter

noncomputable section

def SpectralPrimeFixedForcing.FramePacketAt
    {r d : ℕ} {primes : Fin r → ℕ} (S : SpectralPrimeFixedForcing primes) (denominator : ℤ)
    {Cp H τ ℓ : ℝ} {pCap : ℝ → ℝ}
    (budget : PrimeForcingBudget r S.degree S.C Cp S.L (S.aCap denominator) pCap H τ ℓ)
    {F₀ : ℝ} (inputDegree outputDegree : ℕ)
    (R : PrimeForcingRankNumerics r d (S.κ : ℝ) budget.a
      (fun _ => 0) (sourceStageRootHistoryHigh r inputDegree outputDegree F₀))
    (h : ℝ) (n : ℕ) : Prop :=
  let F := sourceStagePhysicalForwardExponent r inputDegree outputDegree F₀
  let ratioCap := R.terminalCapacity.ratioKeyCap r R.bands (r + 1)
  let speed := ‖WithLp.toLp 2 (spectralReciprocals (fun i => (S.labels i : ℕ)))‖ + (r : ℝ) * S.cSpeed
  let COrd := MainPrimeOrientedRoster.initialOrdinaryCoefficient r R.bands S.A S.Q S.Q S.Q⁻¹ (speed + 2)
  let X := spectralDyadic n
  let Y := X ^ τ
  let a := budget.a
  let η := a / (100 * ((S.κ : ℝ) + 1))
  let c₀ := η / (100 * (r : ℝ))
  let a₀ := a - η / (4 * (d : ℝ))
  let ν := (d : ℝ) * a - η
  let b := ((d : ℝ) + 1) * a
  ∀ (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (S.labels i : ℕ))) S.ref
    X h H τ ℓ budget.μ (h * S.degree + budget.μ) S.cSpeed),
    frame.phaseRank = d → frame.ForcingMesh a S.C budget.β →
    ∀ (start : SpectralPrimeSourceStartup S R budget.p budget.β ratioCap Y frame)
      (G : MainPrimeOrientedRoster S.labels S.ref (integerColumnSpace frame.columns)
        S.A S.Q Y R.ε R.ε c₀ a₀ ν b R.bands),
      start.NormalizedInitial G (forcingInitialOrdinaryCap COrd Y) ⌈COrd * Y⌉ F₀ →
      (∀ i : Fin R.stages.length,
        let pre := R.stages.take i.val
        let ηi := R.stages[i.val]?.getD 0
        let height := Y ^ ((inputDegree : ℝ) * (F pre + 8 * ((r : ℝ) + 1) * ηi + 3) + 1)
        SourceStagePlannedForwardBounds r Y (F pre) ηi budget.p height
          (F (R.stages.take (i.val + 1))) start.M start.setup.U (start.caps (i.val + 1))
          (sourceStageStepAt start.plan i.val)) →
      ∃ (I : Type) (inst : Fintype I),
        Nonempty (@PrefixForcingSample (S.P : Set ℕ) I inst denominator)

def SpectralPrimeFixedForcing.FramePacketConstruction
    {r d : ℕ} {primes : Fin r → ℕ} (S : SpectralPrimeFixedForcing primes) (denominator : ℤ)
    {Cp H τ ℓ : ℝ} {pCap : ℝ → ℝ}
    (budget : PrimeForcingBudget r S.degree S.C Cp S.L (S.aCap denominator) pCap H τ ℓ)
    {F₀ : ℝ} (inputDegree outputDegree : ℕ)
    (R : PrimeForcingRankNumerics r d (S.κ : ℝ) budget.a
      (fun _ => 0) (sourceStageRootHistoryHigh r inputDegree outputDegree F₀))
    (h : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, S.FramePacketAt denominator budget inputDegree outputDegree R h n

theorem SpectralPrimeFixedForcing.prefix_packet_of_ranked_construction
    {r : ℕ} {primes : Fin r → ℕ} (S : SpectralPrimeFixedForcing primes) (denominator : ℤ)
    (realize : ∀ {d : ℕ} {Cp H τ ℓ : ℝ} {pCap : ℝ → ℝ}
      (budget : PrimeForcingBudget r S.degree S.C Cp S.L (S.aCap denominator) pCap H τ ℓ)
      {F₀ : ℝ} (inputDegree outputDegree : ℕ)
      (R : PrimeForcingRankNumerics r d (S.κ : ℝ) budget.a
        (fun _ => 0) (sourceStageRootHistoryHigh r inputDegree outputDegree F₀))
      {h : ℝ},
      0 ≤ F₀ → 2 ≤ d → d + 1 ≤ r → 0 < τ → 0 ≤ ℓ →
      0 < h → h < H → h ≤ budget.lowerHeightCap → h ≤ budget.μ → h < τ * budget.p →
      budget.p ≤ budget.a / 8 → R.profileCost ≤ Cp → budget.p ≤ R.densityLimit →
      R.ε < sourceForcingOrbitalCap r (S.κ : ℝ) budget.a →
      S.FramePacketConstruction denominator budget inputDegree outputDegree R h) :
    ∃ (I : Type) (inst : Fintype I), Nonempty (@PrefixForcingSample (S.P : Set ℕ) I inst denominator) := by
  obtain ⟨F₀, hF₀, hHeight⟩ := exists_sourceRoot_initial_exponent r S.κ S.log_pos
    (E := 4) (by norm_num)
  obtain ⟨inputDegree, outputDegree, hForward⟩ := exists_sourceStagePlannedForwardBounds r
  obtain ⟨h, H, j, hh, hhH, hgrid₀, _, forecast, hpa, hcap, hμ, hhp, d, hd, hdr, R,
    hProfile, hDensity, hOrbital, hFrames⟩ :=
    S.frequently_normalized_main_frames denominator hF₀.le inputDegree outputDegree hHeight
  let τ := spectralGridCenter r j
  let ℓ := spectralGridHalfWidth r
  have hℓ : 0 < ℓ := spectralGridHalfWidth_pos r
  have hτ : 0 < τ := by
    change 1 / 4 ≤ τ - ℓ at hgrid₀
    linarith only [hgrid₀, hℓ]
  have hp := forecast.budget.p_cap.trans hDensity
  have hForwardY := (spectralDyadic_rpow_tendsto hτ).eventually
    (hForward F₀ hF₀.le R forecast.budget.p_pos.le hp)
  have hRealize := realize forecast.budget inputDegree outputDegree R
    hF₀.le hd hdr hτ hℓ.le hh hhH hcap hμ hhp hpa hProfile hp hOrbital
  unfold SpectralPrimeFixedForcing.FramePacketConstruction at hRealize
  obtain ⟨n, ⟨frame, hRank, hMesh, start, G, ⟨initial⟩⟩, hAt⟩ :=
    (hFrames.and_eventually (hRealize.and hForwardY)).exists
  exact hAt.1 frame hRank hMesh start G initial
    (fun i => hAt.2 start.large i start.M start.setup.U start.band_power start.short_power)

end
end Erdos269Proof

end

/- Inlined local module SourceStagePeriodDepth. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Fitted chart periods grow by the new denominator and the label factor. -/
namespace Erdos269Proof

open Filter

theorem sourceStage_period_factor_bound {C q K p Y : ℝ}
    (hY : 0 < Y) (hK : 0 ≤ K)
    (hq : q ≤ C * Y ^ p) (hlabel : C * K ≤ Y ^ p) :
    q * K ≤ Y ^ (2 * p) := by
  calc
    q * K ≤ (C * Y ^ p) * K := mul_le_mul_of_nonneg_right hq hK
    _ = (C * K) * Y ^ p := by ring
    _ ≤ Y ^ p * Y ^ p := mul_le_mul_of_nonneg_right hlabel (Real.rpow_nonneg hY.le _)
    _ = Y ^ (2 * p) := by rw [← Real.rpow_add hY]; congr 1; ring

theorem eventually_sourceStage_period_label_bound {C C_M C_U e_M e_U p : ℝ}
    (hC : 0 ≤ C) (hCM : 0 ≤ C_M) (hCU : 0 ≤ C_U) (hp : 0 < p) :
    ∀ᶠ Y : ℝ in atTop, ∀ (M U : ℕ),
      (M : ℝ) ≤ C_M * (Real.log Y) ^ e_M →
      (U : ℝ) ≤ C_U * (Real.log Y) ^ e_U →
      C * (4 * M * U) ≤ Y ^ p := by
  filter_upwards [sourceChamber_polylog_roster_absorbed (C := C * (4 * C_M * C_U))
    (p := e_M + e_U) (by positivity) hp, eventually_gt_atTop (1 : ℝ)] with Y hsmall hY
  intro M U hM hU
  have hl : 0 < Real.log Y := Real.log_pos hY
  calc
    C * (4 * M * U) ≤ C * (4 * (C_M * (Real.log Y) ^ e_M) * (C_U * (Real.log Y) ^ e_U)) := by
      gcongr
    _ = (C * (4 * C_M * C_U)) * (Real.log Y) ^ (e_M + e_U) := by
      rw [Real.rpow_add hl]
      ring
    _ ≤ Y ^ p := hsmall

theorem sourceStage_period_depth_bound {Entry : ℕ → Type*} (period : ∀ i, Entry i → ℕ)
    {Y p : ℝ} (hY : 0 < Y)
    (hroot : ∀ e : Entry 0, (period 0 e : ℝ) ≤ Y ^ (2 * p))
    (hstep : ∀ i (e : Entry (i + 1)), ∃ parent : Entry i,
      (period (i + 1) e : ℝ) ≤ (period i parent : ℝ) * Y ^ (2 * p)) :
    ∀ i (e : Entry i), (period i e : ℝ) ≤ Y ^ (((i : ℝ) + 1) * (2 * p)) := by
  intro i
  induction i with
  | zero => simpa using hroot
  | succ i ih =>
    intro e
    obtain ⟨parent, hparent⟩ := hstep i e
    calc
      (period (i + 1) e : ℝ) ≤ (period i parent : ℝ) * Y ^ (2 * p) := hparent
      _ ≤ Y ^ (((i : ℝ) + 1) * (2 * p)) * Y ^ (2 * p) :=
        mul_le_mul_of_nonneg_right (ih parent) (Real.rpow_nonneg hY.le _)
      _ = Y ^ ((((i + 1 : ℕ) : ℝ) + 1) * (2 * p)) := by
        rw [← Real.rpow_add hY]
        push_cast
        congr 1; ring

theorem sourceStage_period_clock_own_bound (r i Q : ℕ) {Y η p exponent : ℝ}
    (hY : 1 ≤ Y) (hp : 0 ≤ p) (hi : i ≤ r)
    (hQ : (Q : ℝ) ≤ Y ^ (((i : ℝ) + 1) * (2 * p)))
    (hexp : (r : ℝ) * ((r : ℝ) + 1) * (2 * p) + (5 * (r : ℝ) + 1) * η ≤
      exponent) :
    (Q : ℝ) ^ r * Y ^ ((5 * (r : ℝ) + 1) * η) ≤ Y ^ (exponent) := by
  have hY' := zero_lt_one.trans_le hY
  have hi' : (i : ℝ) ≤ r := by exact_mod_cast hi
  have hpow : (Q : ℝ) ≤ Y ^ (((r : ℝ) + 1) * (2 * p)) := hQ.trans
    (Real.rpow_le_rpow_of_exponent_le hY
      (mul_le_mul_of_nonneg_right (add_le_add hi' (le_refl (1 : ℝ))) (by positivity)))
  calc
    _ ≤ (Y ^ (((r : ℝ) + 1) * (2 * p))) ^ r * Y ^ ((5 * (r : ℝ) + 1) * η) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hpow _) (Real.rpow_nonneg hY'.le _)
    _ = Y ^ ((r : ℝ) * ((r : ℝ) + 1) * (2 * p) + (5 * (r : ℝ) + 1) * η) := by
      rw [← Real.rpow_mul_natCast hY'.le, ← Real.rpow_add hY']
      congr 1; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hY hexp

end Erdos269Proof

end

/- Inlined local module SourceStagePeriodClockCap. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! The period budget leaves room for the fixed ratios between prime logarithms. -/
namespace Erdos269Proof

open Filter

theorem eventually_sourceStage_clock_cap_of_period {r : ℕ} (hr : 0 < r)
    (period : Fin r → ℝ) (hperiod : ∀ i, 0 < period i)
    {p η : ℝ} (hp : 0 ≤ p) (hη : 0 < η) (hpη : p ≤ η / (100 * ((r : ℝ) + 1))) :
    ∀ᶠ Y : ℝ in atTop, ∀ (depth Q : ℕ), depth ≤ r →
      (Q : ℝ) ≤ Y ^ (((depth : ℝ) + 1) * (2 * p)) →
      ∀ owner i : Fin r,
        (period owner * ((Q : ℝ) ^ r * Y ^ ((5 * (r : ℝ) + 1) * η)) + Y ^ (-η)) / period i ≤
          (⌊Y ^ ((6 * (r : ℝ) + 1) * η)⌋ : ℤ) := by
  let K (owner i : Fin r) := (period owner + 1) / period i + 1
  let E := (5 * (r : ℝ) + 1 + (r : ℝ) / 10) * η
  let B := (6 * (r : ℝ) + 1) * η
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hpos : 0 < E := by dsimp only [E]; positivity
  have hgap : 0 < B - E := by
    dsimp only [B, E]
    nlinarith only [mul_pos hr' hη]
  have hp' : (100 * ((r : ℝ) + 1)) * p ≤ η := by
    have h := (le_div_iff₀ (show (0 : ℝ) < 100 * ((r : ℝ) + 1) by positivity)).mp hpη
    simpa only [mul_comm] using h
  have hx : (r : ℝ) * ((r : ℝ) + 1) * (2 * p) + (5 * (r : ℝ) + 1) * η ≤ E := by
    have hsmall : ((r : ℝ) + 1) * (2 * p) ≤ η / 10 := by
      nlinarith only [hp', hη]
    have hs := mul_le_mul_of_nonneg_left hsmall hr'.le
    dsimp only [E]
    nlinarith only [hs]
  have hlarge : ∀ᶠ Y : ℝ in atTop, ∀ owner i, K owner i ≤ Y ^ (B - E) := by
    apply (eventually_all (ι := Fin r)).mpr
    intro owner
    apply (eventually_all (ι := Fin r)).mpr
    intro i
    exact (tendsto_rpow_atTop hgap).eventually (eventually_ge_atTop (K owner i))
  filter_upwards [hlarge, eventually_ge_atTop (1 : ℝ)] with Y hlarge hY
  intro depth Q hdepth hQ owner i
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have hown := sourceStage_period_clock_own_bound r depth Q hY hp hdepth hQ hx
  have herror : Y ^ (-η) ≤ Y ^ E := Real.rpow_le_rpow_of_exponent_le hY (by linarith only [hη, hpos])
  have hone : 1 ≤ Y ^ E := Real.one_le_rpow hY hpos.le
  have hroom :
      (period owner * ((Q : ℝ) ^ r * Y ^ ((5 * (r : ℝ) + 1) * η)) + Y ^ (-η)) / period i + 1 ≤
        Y ^ B := by
    calc
      _ ≤ ((period owner + 1) / period i) * Y ^ E + Y ^ E := by
        rw [div_mul_eq_mul_div]
        apply add_le_add _ hone
        apply div_le_div_of_nonneg_right _ (hperiod i).le
        simpa only [add_mul, one_mul] using
          (add_le_add) (mul_le_mul_of_nonneg_left hown (hperiod owner).le) herror
      _ = K owner i * Y ^ E := by dsimp only [K]; ring
      _ ≤ Y ^ (B - E) * Y ^ E := mul_le_mul_of_nonneg_right (hlarge owner i) (Real.rpow_nonneg hYpos.le _)
      _ = Y ^ B := by rw [← Real.rpow_add hYpos, sub_add_cancel]
  have hfloor : Y ^ B < (⌊Y ^ B⌋ : ℤ) + (1 : ℝ) := Int.lt_floor_add_one _
  exact (by linarith only [hroom, hfloor] :
    (period owner * ((Q : ℝ) ^ r * Y ^ ((5 * (r : ℝ) + 1) * η)) + Y ^ (-η)) / period i ≤
      (⌊Y ^ B⌋ : ℤ))

end Erdos269Proof

end

/- Inlined local module SourceStagePlannedLiveChoice. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The planned label and clock budgets instantiate every current live choice before its spectral frame. -/
namespace Erdos269Proof

open Filter
open scoped BigOperators


theorem PrimeForcingRankNumerics.eventually_choose_live_pointwise
    {r d : ℕ} {κ a p : ℝ} {F : List ℝ → ℝ} (hr : 0 < r)
    (R : PrimeForcingRankNumerics r d κ a (fun _ => 0) (fun pre => 2 * F pre + 3))
    (hF : ∀ pre, 0 ≤ F pre) (hp₀ : 0 ≤ p) (hp : p ≤ R.densityLimit)
    (period : Fin r → ℝ) (hperiod : ∀ j, 0 < period j) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ hY : 1 < Y, ∀ i : Fin R.stages.length,
      let pre := R.stages.take i.val
      let post := R.stages.drop (i.val + 1)
      let η := R.stages[i.val]?.getD 0
      let budget := sourceForcingCapacity r R.bands (fun _ => 0) (fun pre => 2 * F pre + 3) pre
      let later := sourceStageSuffixCaps ((R.labelPlan Y hY.le).drop (i.val + 1))
      let suffix := adaptiveScheduleCost
        (fun pre => (sourceForcingCapacity r R.bands (fun _ => 0) (fun pre => 2 * F pre + 3) pre).stageCost r)
        (pre ++ [η]) post
      let f := budget.plannedStep r (sourceStageLiveWidthTop (F pre) η) Y η hY.le
        (R.precision_pos η (by simp [η])).le
      ∀ (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
        (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1)
        (old : SourceStageAdaptiveState (Fin r) (witnessIntegerLattice W)),
      ∀ [DecidableEq (SourceStageLiveOccurrence old)]
        (data : ∀ e : SourceStageLiveOccurrence old,
          SourceStageContinuedData e.chart (fun x : witnessIntegerLattice W => (x : W)))
        (T P : ℝ) (hT : 0 < T) (hP : 0 < P)
        (_htube : {x : witnessIntegerLattice W | |time x| ≤ T ∧
          ‖sourceChamberPhaseCoordinate time direction hdir x‖ ≤ P} ⊆ old.outer)
        (M U : ℕ), 1 ≤ M → 1 ≤ U → (2 * M : ℝ) ≤ Y ^ p → (U : ℝ) ≤ Y ^ p →
      (∀ e : SourceStageLiveOccurrence old, ((data e).period : ℝ) ≤ Y ^ (((i.val : ℝ) + 1) * (2 * p))) →
      (∑ row : Fin r, (old.roster row).length) ≤ budget.occurrences →
      (∀ e : SourceStageLiveOccurrence old, 0 < e.rank ∧ e.rank ≤ r) →
      (∀ e : SourceStageLiveOccurrence old, e.chart.gates.length ≤ budget.rows) →
      (∀ e, SourceStageCapAxes e.chart (data e).low (data e).high) →
      ∀ (normals : ∀ e : SourceStageLiveOccurrence old, Fin e.chart.gates.length → Fin e.rank → ℤ),
      (∀ e j a, (sourceStageLiveSeed time direction hdir old data e).normals j (Pi.single a 1) =
        (normals e j a : ℝ)) →
      (∀ e j a, |(sourceStageLiveSeed time direction hdir old data e).normals j (Pi.single a 1)| ≤ Y ^ F pre) →
      (∀ (e : SourceStageLiveOccurrence old) (j : Fin e.chart.gates.length), |(e.chart.gates.get j).own| ≤ Y ^ F pre) →
      (∀ e j, |((data e).low j : ℝ)| ≤ Y ^ F pre) →
      (∀ e j, |((data e).high j : ℝ)| ≤ Y ^ F pre) →
      Nonempty (SourceStageLivePointwiseChoice time direction hdir old data period Y η (F pre) (suffix + p)
        T P budget M U later f) := by
  let pre (i : Fin R.stages.length) := R.stages.take i.val
  let post (i : Fin R.stages.length) := R.stages.drop (i.val + 1)
  let η (i : Fin R.stages.length) := R.stages[i.val]?.getD 0
  let B := sourceForcingCapacity r R.bands (fun _ => 0) (fun pre => 2 * F pre + 3)
  let suffix (i : Fin R.stages.length) := adaptiveScheduleCost (fun pre => (B pre).stageCost r)
    (pre i ++ [η i]) (post i)
  have hstage (i : Fin R.stages.length) : R.stages = pre i ++ η i :: post i := by
    have heq : η i = R.stages[i.val] := by simp [η]
    calc
      _ = pre i ++ R.stages.drop i.val := (List.take_append_drop i.val R.stages).symm
      _ = _ := by rw [List.drop_eq_getElem_cons i.isLt, heq]
  have hExp (i : Fin R.stages.length) := R.stopped_label_exponents hp₀ hp (pre i) (post i) (hstage i)
  have hReturns := (eventually_all (ι := Fin R.stages.length)).mpr fun i =>
    eventually_sourceStage_grid_returns period hperiod (hExp i).1
      ((hExp i).2.2.2.2.1.trans (by linarith [(hExp i).1] : η i / 40 < η i / 20))
  have hClock := (eventually_all (ι := Fin R.stages.length)).mpr fun i =>
    eventually_sourceStage_clock_cap_of_period hr period hperiod hp₀ (hExp i).1 (hExp i).2.2.1.le
  filter_upwards [hReturns, hClock, R.eventually_labelPlan_suffix, eventually_ge_atTop (r : ℝ)]
    with Y hReturn hClock hLabel hrY
  intro hY i
  dsimp only
  intro W time direction hdir old _ data T P hT hP htube M U hM hU hMY hUY hQ hcount hrank hrows axes
    normals hNormals hRowHeight hOwnHeight hLow hHigh
  let top := sourceStageLiveWidthTop (F (pre i)) (η i)
  let f := (B (pre i)).plannedStep r top Y (η i) hY.le (hExp i).1.le
  let later := sourceStageSuffixCaps ((R.labelPlan Y hY.le).drop (i.val + 1))
  have hlen : (pre i).length = i.val := by simp [pre, Nat.min_eq_left i.isLt.le]
  obtain ⟨hlarge, hslots⟩ := (hLabel hY.le).1 (pre i) (η i) (post i) (hstage i)
  have hSuffix : ((later.1 + later.2 : ℤ) : ℝ) ≤ Y ^ suffix i := by
    have heq : R.stages = (pre i ++ [η i]) ++ post i := by
      rw [List.append_assoc]
      exact hstage i
    simpa only [List.length_append, List.length_cons, List.length_nil, zero_add, hlen, suffix, later, B] using
      (hLabel hY.le).2 (pre i ++ [η i]) (post i) heq
  have hLater : 1 ≤ later.1 ∧ 0 ≤ later.2 := sourceStage_suffix_caps_pos _
  have hDepth : i.val ≤ r := Nat.le_of_lt_succ (by simpa only [R.stages_length] using i.isLt)
  have hAmpCast : (f.amp.toNat : ℝ) = (f.amp : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg f.amp_pos.le
  have hAmpPower : Y ^ (suffix i + p) * (f.amp : ℝ) ≤ Y ^ (2 : ℝ) := by
    have h := R.planned_amplifier_envelope hp₀ hp (pre i) (post i) (hstage i) hY.le
      (by linarith only [hlarge]) f.amp.toNat (by rw [hAmpCast]; exact le_rfl)
    simpa only [suffix, B, hAmpCast] using h
  exact sourceStage_choose_live_pointwise time direction hdir old data period hperiod (B (pre i)) Y (η i)
    (F (pre i)) (suffix i) p T P hY (hExp i).1 (hF _) (hExp i).2.1 hp₀
    (by linarith only [(hExp i).2.2.2.2.1, (hExp i).1]) hlarge hrY hT hP htube
    M U hM hU hMY hUY later hLater.1 hLater.2 hSuffix hslots hAmpPower (hReturn i)
    (fun e j => hClock i i.val (data e).period hDepth (hQ e) e.row j)
    hcount hrank hrows axes normals hNormals hRowHeight hOwnHeight hLow hHigh

end Erdos269Proof

end

/- Inlined local module SourceStagePlannedAnnotatedChoice. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Realize a planned live stage directly from its carried chart arithmetic and radii. -/

namespace Erdos269Proof

open Filter
open scoped BigOperators

universe u


theorem PrimeForcingRankNumerics.eventually_choose_annotated_stage
    {r d : ℕ} {κ a p : ℝ} {F : List ℝ → ℝ} (hr : 0 < r)
    (R : PrimeForcingRankNumerics r d κ a (fun _ => 0) (fun pre => 2 * F pre + 3))
    (hF : ∀ pre, 0 ≤ F pre) (hp₀ : 0 ≤ p) (hp : p ≤ R.densityLimit)
    (period : Fin r → ℝ) (hperiod : ∀ j, 0 < period j) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ hY : 1 < Y, ∀ i : Fin R.stages.length,
      let pre := R.stages.take i.val
      let post := R.stages.drop (i.val + 1)
      let η := R.stages[i.val]?.getD 0
      let budget := sourceForcingCapacity r R.bands (fun _ => 0) (fun pre => 2 * F pre + 3) pre
      let later := sourceStageSuffixCaps ((R.labelPlan Y hY.le).drop (i.val + 1))
      let suffix := adaptiveScheduleCost
        (fun pre => (sourceForcingCapacity r R.bands (fun _ => 0) (fun pre => 2 * F pre + 3) pre).stageCost r)
        (pre ++ [η]) post
      let f := budget.plannedStep r (sourceStageLiveWidthTop (F pre) η) Y η hY.le
        (R.precision_pos η (by simp [η])).le
      ∀ (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) [IsZLattice ℝ (witnessIntegerLattice W)]
        (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1)
        {P : Type u} (root : P → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ))
        (old : SourceStageAnnotatedState W time direction hdir Y root (sourceStageRationalArithmetic W)),
      ∀ [DecidableEq (SourceStageLiveOccurrence old.state)],
      old.budget = budget → old.exponent = F pre → old.periodCap ≤ Y ^ (((i.val : ℝ) + 1) * (2 * p)) →
      ∀ (M U : ℕ), 1 ≤ M → 1 ≤ U → (2 * M : ℝ) ≤ Y ^ p → (U : ℝ) ≤ Y ^ p →
      Nonempty (SourceStageLivePointwiseChoice time direction hdir old.state (fun e => (old.live e).data)
        period Y η old.exponent (suffix + p) old.timeRadius old.phaseRadius old.budget M U later f) := by
  filter_upwards [R.eventually_choose_live_pointwise hr hF hp₀ hp period hperiod] with Y hChoose
  intro hY i
  dsimp only
  intro W _ time direction hdir P root old _ hBudget hExponent hPeriod M U hM hU hMY hUY
  have hOuter : {x : witnessIntegerLattice W | |time x| ≤ old.timeRadius ∧
      ‖sourceChamberPhaseCoordinate time direction hdir x‖ ≤ old.phaseRadius} ⊆ old.state.outer := by
    rw [old.outer_eq]
    intro x hx
    simpa only [sourceStageTubeOuter, sourceChamberPhysicalTube, Set.mem_ofPred_eq, sub_zero] using hx
  have hCount := old.roster_bound
  rw [sourceStageJointTerminalRoster_length, hBudget] at hCount
  let normal (e : SourceStageLiveOccurrence old.state) := (old.live e).rationalBounds.integerNormal
  have heq (e : SourceStageLiveOccurrence old.state) (j : Fin e.chart.gates.length) (a : Fin e.rank) :
      (sourceStageLiveSeed time direction hdir old.state (fun e => (old.live e).data) e).normals j (Pi.single a 1) =
        (normal e j a : ℝ) := (old.live e).rationalBounds.integerNormal_eq j a
  have hRaw (e : SourceStageLiveOccurrence old.state) (j : Fin e.chart.gates.length) (a : Fin e.rank) :
      |(sourceStageLiveSeed time direction hdir old.state (fun e => (old.live e).data) e).normals j (Pi.single a 1)| ≤
        Y ^ old.exponent := (old.live e).rationalBounds.row_bound j a
  have hRowCap (e : SourceStageLiveOccurrence old.state) := hBudget ▸ (old.live e).row_bound
  have h := hChoose hY i W time direction hdir old.state (fun e => (old.live e).data) old.timeRadius old.phaseRadius
    old.time_pos old.phase_pos hOuter M U hM hU hMY hUY
    (fun e => (old.live e).period_bound.trans hPeriod) hCount
    (fun e => ⟨(old.live e).rank_pos, (old.live e).rank_bound⟩) hRowCap (fun e => (old.live e).axes)
    normal heq (fun e j a => hExponent ▸ hRaw e j a)
    (fun e j => hExponent ▸ (old.live e).rationalBounds.own_bound j)
    (fun e j => hExponent ▸ (old.live e).rationalBounds.low_le j)
    (fun e j => hExponent ▸ (old.live e).rationalBounds.high_le j)
  simpa only [hBudget, hExponent] using h

end Erdos269Proof

end

/- Inlined local module SourceStagePlannedLabeling. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Arithmetic and tube invariants indexed by the actual planned source-stage initial segment. -/

namespace Erdos269Proof.PrimeForcingRankNumerics

variable {r d : ℕ} {κ a : ℝ} {F : List ℝ → ℝ}
  (R : PrimeForcingRankNumerics r d κ a (fun _ => 0) (fun pre => 2 * F pre + 3))

noncomputable def labelingBudget (i : ℕ) : SourceForcingPrefixCapacity :=
  sourceForcingCapacity r R.bands (fun _ => 0) (fun pre => 2 * F pre + 3) (R.stages.take i)

def labelingPrecision (i : ℕ) : ℝ := R.stages[i]?.getD 0

noncomputable def labelingLoss (i : ℕ) : ℝ := (R.labelingBudget i).radiusCost r * R.labelingPrecision i

noncomputable def labelingPeriod (Y p : ℝ) (i : ℕ) : ℝ := Y ^ (((i : ℝ) + 1) * (2 * p))

noncomputable def labelingCaps (Y : ℝ) (hY : 1 ≤ Y) (i : ℕ) : ℤ × ℤ :=
  sourceStageSuffixCaps ((R.labelPlan Y hY).drop i)

noncomputable def labelingStep (Y : ℝ) (hY : 1 ≤ Y) (i : ℕ) : SourceStageStepBounds :=
  sourceStageStepAt (R.labelPlan Y hY) i

noncomputable def labelingFamily
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1)
    (Y : ℝ) (i : ℕ) (T P : ℝ) :
    Set (SourceStageProspectiveTube (witnessIntegerLattice W) time direction hdir) :=
  sourceStageCompressedTubes (witnessIntegerLattice W) time direction hdir Y T P
    (R.radiusLossFrom i) (R.radiusLossFrom i) (latticeCoordinateConstantSum r / Y ^ (2 * a))

structure AnnotatedPrefix {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    [IsZLattice ℝ (witnessIntegerLattice W)]
    {time : W →L[ℝ] ℝ} {direction : W} {hdir : time direction = 1}
    {Y : ℝ} {P : Type*} {root : P → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ)}
    (p : ℝ) (i : ℕ)
    (stage : SourceStageAnnotatedState W time direction hdir Y root (sourceStageRationalArithmetic W)) : Prop where
  budget_eq : stage.budget = R.labelingBudget i
  exponent_eq : stage.exponent = F (R.stages.take i)
  period_eq : stage.periodCap = labelingPeriod Y p i
  density_eq : stage.density = Y ^ p
  family_eq : stage.family = R.labelingFamily time direction hdir Y i stage.timeRadius stage.phaseRadius
  saved_den : ∀ b ∈ stage.saved, (b.denominator : ℝ) ≤ sourceStageIndexCap (Module.finrank ℝ W) (Y ^ p)

theorem labelingBudget_succ {i : ℕ} (hi : i < R.stages.length) :
    R.labelingBudget (i + 1) =
      (R.labelingBudget i).extend r (sourceStageLiveWidthTop (F (R.stages.take i)) (R.labelingPrecision i)) := by
  unfold labelingBudget labelingPrecision sourceStageLiveWidthTop
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, Option.getD_some, sourceForcingCapacity_extend]

theorem labelingStep_eq {Y : ℝ} (hY : 1 ≤ Y) {i : ℕ} (hi : i < R.stages.length) :
    R.labelingStep Y hY i =
      (R.labelingBudget i).plannedStep r (sourceStageLiveWidthTop (F (R.stages.take i)) (R.labelingPrecision i))
        Y (R.labelingPrecision i) hY (R.precision_pos _ (by simp [labelingPrecision, hi])).le := by
  let pre := R.stages.take i
  let post := R.stages.drop (i + 1)
  have hStage : R.stages = pre ++ R.labelingPrecision i :: post := by
    calc
      _ = pre ++ R.stages.drop i := (List.take_append_drop i R.stages).symm
      _ = _ := by rw [List.drop_eq_getElem_cons hi]; simp [post, labelingPrecision, hi]
  have h_len : pre.length = i := by simp [pre, Nat.min_eq_left hi.le]
  have hPlan : i < (R.labelPlan Y hY).length := by
    simpa only [R.labelPlan_length, R.stages_length] using hi
  have hPre : pre.length < (R.labelPlan Y hY).length := by rw [h_len]; exact hPlan
  have h := R.labelPlan_at hY pre post hStage hPre
  rw [labelingStep, sourceStageStepAt_lt _ hPlan]
  simpa only [h_len, pre, labelingBudget, sourceStageLiveWidthTop] using h

theorem labelingCaps_step {Y : ℝ} (hY : 1 ≤ Y) (i : ℕ) :
    (R.labelingStep Y hY i).amp * (R.labelingCaps Y hY (i + 1)).1 = (R.labelingCaps Y hY i).1 ∧
    (R.labelingCaps Y hY (i + 1)).2 + (R.labelingCaps Y hY (i + 1)).1 *
      (((R.labelingStep Y hY i).slots : ℤ) * (R.labelingStep Y hY i).step) = (R.labelingCaps Y hY i).2 :=
  sourceStage_suffix_caps_step_all (R.labelPlan Y hY) i

theorem labelingCaps_final {Y : ℝ} (hY : 1 ≤ Y) :
    R.labelingCaps Y hY (r + 1) = (1, 0) := by
  unfold labelingCaps
  rw [← R.labelPlan_length Y hY, List.drop_length, sourceStageSuffixCaps]

theorem labelingBudget_final :
    R.labelingBudget (r + 1) = R.terminalCapacity := by
  unfold labelingBudget terminalCapacity
  rw [← R.stages_length, List.take_length]

private theorem prefix_caps_le (r bands : ℕ) (L V : List ℝ → ℝ)
    (pre post : List ℝ) (B : SourceForcingPrefixCapacity) :
    B.maxArity ≤ (sourceForcingPrefixCapacity r bands L V pre post B).maxArity ∧
      B.maxSlots ≤ (sourceForcingPrefixCapacity r bands L V pre post B).maxSlots := by
  induction post generalizing pre B with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons η tail ih =>
    have h := ih (pre ++ [η]) (B.extend r (sourceForcingWidthBands (L pre) (V pre) η))
    exact ⟨(le_max_left _ _).trans h.1, (le_max_left _ _).trans h.2⟩

theorem labelingCapacity_prefix {i : ℕ} :
    (R.labelingBudget i).maxArity ≤ R.terminalCapacity.maxArity ∧
      (R.labelingBudget i).maxSlots ≤ R.terminalCapacity.maxSlots := by
  have h := prefix_caps_le r R.bands (fun _ => 0) (fun pre => 2 * F pre + 3)
    (R.stages.take i) (R.stages.drop i) (R.labelingBudget i)
  have hAppend := sourceForcingPrefixCapacity_append r R.bands (fun _ => 0) (fun pre => 2 * F pre + 3)
    [] (R.stages.take i) (R.stages.drop i) (.root r R.bands)
  rw [List.take_append_drop, List.nil_append] at hAppend
  change R.terminalCapacity =
    sourceForcingPrefixCapacity r R.bands (fun _ => 0) (fun pre => 2 * F pre + 3)
      (R.stages.take i) (R.stages.drop i) (R.labelingBudget i) at hAppend
  rw [hAppend]
  exact h

theorem labelingArity_le {i : ℕ} (hi : i < R.stages.length) :
    (R.labelingBudget i).arity r (sourceStageLiveWidthTop (F (R.stages.take i)) (R.labelingPrecision i)) ≤
      R.terminalCapacity.maxArity := by
  have h := (R.labelingCapacity_prefix (i := i + 1)).1
  rw [R.labelingBudget_succ hi] at h
  exact (le_max_right _ _).trans h

theorem labelingSlots_le {Y : ℝ} (hY : 1 ≤ Y) {i : ℕ} (hi : i < R.stages.length) :
    (R.labelingStep Y hY i).slots ≤ R.terminalCapacity.maxSlots := by
  have h := (R.labelingCapacity_prefix (i := i + 1)).2
  rw [R.labelingBudget_succ hi] at h
  rw [R.labelingStep_eq hY hi]
  exact (le_max_right _ _).trans h

end Erdos269Proof.PrimeForcingRankNumerics

end

/- Inlined local module SourceStageAnnotatedRegistry. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Add only the mask bases of actual realized successor occurrences. -/

namespace Erdos269Proof

open scoped BigOperators

theorem sourceStage_annotated_registry_join {r : ℕ}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} {P : Type*}
    {root : P → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ)}
    {arithmetic : SourceStageLiveArithmetic W}
    [DecidableEq (SourceStageSavedMaskBase (witnessIntegerLattice W))]
    (roster : Fin r → RecursiveSourceRoster (witnessIntegerLattice W))
    (prior : Finset (SourceStageSavedMaskBase (witnessIntegerLattice W)))
    (samples : Set (witnessIntegerLattice W)) (height periodCap Dmax : ℝ)
    (budget : SourceForcingPrefixCapacity)
    (hPrior : ∀ b ∈ prior, (b.denominator : ℝ) ≤ Dmax)
    (hNew : ∀ row t, t ∈ roster row → ∃ extra : Finset (SourceStageSavedMaskBase (witnessIntegerLattice W)),
      extra.card ≤ 1 ∧ (∀ b ∈ extra, (b.denominator : ℝ) ≤ Dmax) ∧
        SourceStageAnnotatedEntry root arithmetic samples height periodCap budget (prior ∪ extra) t.2) :
    ∃ saved : Finset (SourceStageSavedMaskBase (witnessIntegerLattice W)),
      prior ⊆ saved ∧ saved.card ≤ prior.card + (sourceStageJointTerminalRoster roster).length ∧
      (∀ b ∈ saved, (b.denominator : ℝ) ≤ Dmax) ∧
      ∀ row t, t ∈ roster row →
        SourceStageAnnotatedEntry root arithmetic samples height periodCap budget saved t.2 := by
  classical
  let entries := sourceStageJointTerminalRoster roster
  have hPos (i : Fin entries.length) :=
    let t := entries.get i
    let h := (mem_sourceStageJointTerminalRoster roster t).mp (List.get_mem entries i)
    hNew h.choose t h.choose_spec
  let extra (i : Fin entries.length) := (hPos i).choose
  let added := Finset.univ.biUnion extra
  let saved := prior ∪ added
  have hAdded : added.card ≤ entries.length := by
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _i : Fin entries.length, 1 := Finset.sum_le_sum (fun i _ => (hPos i).choose_spec.1)
      _ = _ := by simp
  refine ⟨saved, Finset.subset_union_left, (Finset.card_union_le _ _).trans (Nat.add_le_add_left hAdded _), ?_, ?_⟩
  · intro b hb
    rcases Finset.mem_union.mp hb with hb | hb
    · exact hPrior b hb
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hb
      exact (hPos i).choose_spec.2.1 b hi
  · intro row t ht
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((mem_sourceStageJointTerminalRoster roster t).mpr ⟨row, ht⟩)
    have hSub : prior ∪ extra i ⊆ saved := by
      intro b hb
      rcases Finset.mem_union.mp hb with hb | hb
      · exact Finset.mem_union_left _ hb
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hb⟩)
    have h := SourceStageAnnotatedEntry.monoSaved (hPos i).choose_spec.2.2 hSub
    exact (congrArg (fun term : ℤ × RecursiveSourceChart (witnessIntegerLattice W) =>
      SourceStageAnnotatedEntry root arithmetic samples height periodCap budget saved term.2) hi).mp h

end Erdos269Proof

end

/- Inlined local module SourceStageNumberedCertificates. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Relate actual deferred ancestry to the numbered source clocks. -/

namespace Erdos269Proof

namespace SourceStageDeferredStep

theorem of_clockEncoding {X ι κ : Type*}
    {born : RecursiveSourceChart X → Prop} {old : RecursiveSourceRoster X}
    {slots : Finset ι} {clock : ι → ℤ} {amp : ℤ} {child : RecursiveSourceChart X}
    (h : SourceStageDeferredStep born old slots clock amp child) (encode : ι ↪ κ)
    {numbered : κ → ℤ}
    (hClock : ∀ a : ι, numbered (encode a) = clock a) :
    SourceStageDeferredStep born old (slots.map encode) numbered amp child := by
  intro hd
  rcases h hd with hb | ⟨prior, hprior, S, hS, hdPrior, heq⟩
  · exact Or.inl hb
  · have hOffset : sourceStageOffset numbered (S.map encode) = sourceStageOffset clock S := by
      unfold sourceStageOffset
      simp only [Finset.sum_map, hClock]
    exact Or.inr ⟨prior, hprior, S.map encode, Finset.map_subset_map.mpr hS, hdPrior, by rwa [hOffset]⟩

end SourceStageDeferredStep

theorem sourceStage_numbered_clock_reference {r : ℕ} {ι κ : Type*}
    (period : Fin r → ℝ) (slots : Finset ι) (clock : ι → Fin r → ℤ)
    (owner : ι → Fin r) {error : ℝ}
    (encode : ι ↪ κ) {numbered : κ → Fin r → ℤ}
    (hClock : ∀ a, numbered (encode a) = clock a)
    (hSpread : ∀ a ∈ slots, ∀ i,
      |period i * (clock a i : ℝ) - period (owner a) * (clock a (owner a) : ℝ)| < error) :
    ∀ b ∈ slots.map encode, ∃ ref : Fin r, ∀ i,
      |period i * (numbered b i : ℝ) - period ref * (numbered b ref : ℝ)| < error := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
  exact ⟨owner a, fun i => by simpa only [hClock a] using hSpread a ha i⟩

end Erdos269Proof

end

/- Inlined local module SourceStageAnnotatedLink. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! The normalized roster, selected chamber, and numbered deferred lineage advance together. -/

namespace Erdos269Proof

section

variable {r : ℕ} {P : Type*} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
  [IsZLattice ℝ (witnessIntegerLattice W)]
  {time : W →L[ℝ] ℝ} {direction : W} {hdir : time direction = 1} {Y : ℝ}
  {root : P → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ)}
  {arithmetic : SourceStageLiveArithmetic W}

def SourceStageDeferredBirth.inStage {M U : ℕ}
    (outer : Set (witnessIntegerLattice W)) (A H : ℤ)
    (family : Set (SourceStageProspectiveTube (witnessIntegerLattice W) time direction hdir))
    (density : ℝ) (born : SourceStageDeferredBirth W time direction hdir M U) : Prop :=
  born.outer = outer ∧ born.scaleCap = A ∧ born.shiftCap = H ∧
    born.family = family ∧ born.density = density

omit [IsZLattice ℝ (witnessIntegerLattice W)] in
theorem sourceStage_chamber_tube_eq
    {forms : Finset (SourceChamberForm time.toLinearMap.ker)} {T P₀ V E K : ℝ}
    (chamber : SourceStageCommonChamber forms T P₀ V E K) :
    chamber.tube (fun x : witnessIntegerLattice W => time x)
      (fun x : witnessIntegerLattice W => sourceChamberPhaseCoordinate time direction hdir x) =
      sourceStageTubeOuter (witnessIntegerLattice W) time direction hdir chamber.timeRadius chamber.phaseRadius := by
  ext x
  simp only [SourceStageCommonChamber.tube, sourceStageTubeOuter, sourceChamberPhysicalTube, Set.mem_ofPred_eq, sub_zero]

structure SourceStageAnnotatedLinkCertificate
    (old next : SourceStageAnnotatedState W time direction hdir Y root arithmetic)
    (period : Fin r → ℝ) (η loss Dmax : ℝ) (slotsCap : ℕ)
    {M U arity : ℕ} {A H A' H' ampCap stepCap : ℤ}
    (link : SourceStageAdaptiveLink (ι := ℕ) old.state M U arity A H A' H' ampCap stepCap) : Prop where
  chamber :
    ∃ forms : Finset (SourceChamberForm time.toLinearMap.ker), ∃ V E : ℝ,
      ∃ c : SourceStageCommonChamber forms old.timeRadius old.phaseRadius V E (Y ^ η),
        next.timeRadius = c.timeRadius ∧ next.phaseRadius = c.phaseRadius ∧
        link.outer = c.tube (fun x : witnessIntegerLattice W => time x)
          (fun x : witnessIntegerLattice W => sourceChamberPhaseCoordinate time direction hdir x) ∧
        link.guard = c.survives (fun x : witnessIntegerLattice W => time x)
          (fun x : witnessIntegerLattice W => sourceChamberPhaseCoordinate time direction hdir x) ∧
        link.amplifier = (c.amplifier : ℤ) ∧ (2048 * V * Y ^ η) ^ forms.card ≤ Y ^ loss
  time_step : old.timeRadius * Y ^ (-loss) ≤ next.timeRadius ∧ next.timeRadius ≤ old.timeRadius
  phase_step : old.phaseRadius * Y ^ (-loss) ≤ next.phaseRadius ∧ next.phaseRadius ≤ old.phaseRadius
  slots_bound : link.slots.card ≤ slotsCap
  clock_reference : ∀ b ∈ link.slots, ∃ ref : Fin r, ∀ i,
    |period i * (link.clock b i : ℝ) - period ref * (link.clock b ref : ℝ)| < Y ^ (-η)
  saved_mono : old.saved ⊆ next.saved
  saved_growth : next.saved.card ≤ old.saved.card + (sourceStageJointTerminalRoster link.roster).length
  saved_den : ∀ b ∈ next.saved, (b.denominator : ℝ) ≤ Dmax
  processed_eq : next.processed = old.processed + (sourceStageJointTerminalRoster link.roster).length
  deferred : ∀ row t, t ∈ link.roster row →
    SourceStageDeferredStep
      (fun chart => ∃ b : SourceStageDeferredBirth W time direction hdir M U,
        b.entry = chart ∧ b.inStage next.state.outer A' H' next.family next.density)
      (old.state.roster row) link.slots (fun k => link.clock k row) link.amplifier t.2


theorem sourceStage_annotate_numbered_link
    [DecidableEq (SourceStageSavedMaskBase (witnessIntegerLattice W))]
    (old : SourceStageAnnotatedState W time direction hdir Y root arithmetic)
    (hY : 0 < Y) (period : Fin r → ℝ) (η loss Dmax : ℝ) (slotsCap : ℕ)
    {M U arity : ℕ} {A H A' H' ampCap stepCap : ℤ}
    (link : SourceStageAdaptiveLink (ι := ℕ) old.state M U arity A H A' H' ampCap stepCap)
    {forms : Finset (SourceChamberForm time.toLinearMap.ker)} {V E : ℝ} (hV : 0 < V)
    (chamber : SourceStageCommonChamber forms old.timeRadius old.phaseRadius V E (Y ^ η))
    (hOuter : link.outer = chamber.tube (fun x : witnessIntegerLattice W => time x)
      (fun x : witnessIntegerLattice W => sourceChamberPhaseCoordinate time direction hdir x))
    (hGuard : link.guard = chamber.survives (fun x : witnessIntegerLattice W => time x)
      (fun x : witnessIntegerLattice W => sourceChamberPhaseCoordinate time direction hdir x))
    (hAmp : link.amplifier = (chamber.amplifier : ℤ))
    (hCharge : (2048 * V * Y ^ η) ^ forms.card ≤ Y ^ loss)
    (hSlots : link.slots.card ≤ slotsCap)
    (hRef : ∀ b ∈ link.slots, ∃ ref : Fin r, ∀ i,
      |period i * (link.clock b i : ℝ) - period ref * (link.clock b ref : ℝ)| < Y ^ (-η))
    (budget : SourceForcingPrefixCapacity)
    (hRoster : (sourceStageJointTerminalRoster link.roster).length ≤ budget.occurrences)
    (exponent periodCap : ℝ) (hExp : 0 ≤ exponent)
    (family : Set (SourceStageProspectiveTube (witnessIntegerLattice W) time direction hdir))
    (density : ℝ) (hDensity : 0 < density)
    (hOldDen : ∀ b ∈ old.saved, (b.denominator : ℝ) ≤ Dmax)
    (hNew : ∀ row t, t ∈ link.roster row → ∃ extra : Finset (SourceStageSavedMaskBase (witnessIntegerLattice W)),
      extra.card ≤ 1 ∧ (∀ b ∈ extra, (b.denominator : ℝ) ≤ Dmax) ∧
        SourceStageAnnotatedEntry root arithmetic link.outer (Y ^ exponent) periodCap budget (old.saved ∪ extra) t.2)
    (hDeferred : ∀ row t, t ∈ link.roster row →
      SourceStageDeferredStep
        (fun chart => ∃ b : SourceStageDeferredBirth W time direction hdir M U,
          b.entry = chart ∧ b.inStage link.outer A' H' family density)
        (old.state.roster row) link.slots (fun k => link.clock k row) link.amplifier t.2) :
    ∃ next : SourceStageAnnotatedState W time direction hdir Y root arithmetic,
      next.state = link.next ∧ next.budget = budget ∧ next.exponent = exponent ∧
      next.periodCap = periodCap ∧ next.family = family ∧ next.density = density ∧
      next.timeRadius = chamber.timeRadius ∧ next.phaseRadius = chamber.phaseRadius ∧
      SourceStageAnnotatedLinkCertificate old next period η loss Dmax slotsCap link := by
  obtain ⟨saved, hMono, hCard, hDen, hEntries⟩ := sourceStage_annotated_registry_join
    link.roster old.saved link.outer (Y ^ exponent) periodCap Dmax budget hOldDen hNew
  let next : SourceStageAnnotatedState W time direction hdir Y root arithmetic := {
    state := link.next
    timeRadius := chamber.timeRadius
    phaseRadius := chamber.phaseRadius
    time_pos := chamber.time_pos
    phase_pos := chamber.phase_pos
    outer_eq := hOuter.trans (sourceStage_chamber_tube_eq chamber)
    exponent := exponent
    exponent_nonneg := hExp
    family := family
    density := density
    density_pos := hDensity
    budget := budget
    periodCap := periodCap
    saved := saved
    processed := old.processed + (sourceStageJointTerminalRoster link.roster).length
    saved_le_processed := hCard.trans (Nat.add_le_add_right old.saved_le_processed _)
    roster_bound := hRoster
    entries := hEntries
  }
  have hRadius := chamber.radius_step hY hV (Real.rpow_pos_of_pos hY _) old.time_pos.le old.phase_pos.le hCharge
  exact ⟨next, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨⟨forms, V, E, chamber, rfl, rfl, hOuter, hGuard, hAmp, hCharge⟩, ⟨hRadius.1, hRadius.2.1⟩, hRadius.2.2,
      hSlots, hRef, hMono, hCard, hDen, rfl, hDeferred⟩⟩

end

end Erdos269Proof

end

/- Inlined local module SourceStageAnnotatedTrace. -/
section


/-! The chosen chart certificates and radii advance together with the exact roster. -/
namespace Erdos269Proof

theorem exists_sourceStage_annotated_trace {R X ι D : Type*}
    (steps M U arity : ℕ) (scaleCap shiftCap ampCap stepCap : ℕ → ℤ)
    (state : D → SourceStageAdaptiveState R X) (initial : D) (valid : ℕ → D → Prop)
    (certify : ∀ (i : Fin steps) (old next : D),
      SourceStageAdaptiveLink (ι := ι) (state old) M U arity
        (scaleCap i) (shiftCap i) (scaleCap (i.val + 1)) (shiftCap (i.val + 1)) (ampCap i) (stepCap i) → Prop)
    (hinit : valid 0 initial)
    (prepare : ∀ (i : Fin steps) (old : D), valid i old →
      ∃ link : SourceStageAdaptiveLink (ι := ι) (state old) M U arity
        (scaleCap i) (shiftCap i) (scaleCap (i.val + 1)) (shiftCap (i.val + 1)) (ampCap i) (stepCap i),
        ∃ next : D, state next = link.next ∧ valid (i.val + 1) next ∧ certify i old next link) :
    ∃ path : ℕ → D, path 0 = initial ∧ (∀ i ≤ steps, valid i (path i)) ∧
      ∃ (link : (i : Fin steps) → SourceStageAdaptiveLink (ι := ι) (state (path i)) M U arity
        (scaleCap i) (shiftCap i) (scaleCap (i.val + 1)) (shiftCap (i.val + 1)) (ampCap i) (stepCap i))
, (∀ i : Fin steps, state (path (i.val + 1)) = (link i).next) ∧
        ∀ i : Fin steps, certify i (path i) (path (i.val + 1)) (link i) := by
  classical
  let select (i : Fin steps) (old : D) (hv : valid i old) := (prepare i old hv).choose
  let next (i : Fin steps) (old : D) (hv : valid i old) := (prepare i old hv).choose_spec.choose
  have hnext (i : Fin steps) (old : D) (hv : valid i old) :
      state (next i old hv) = (select i old hv).next ∧
        valid (i.val + 1) (next i old hv) ∧ certify i old (next i old hv) (select i old hv) :=
    (prepare i old hv).choose_spec.choose_spec
  let ValidStage (i : ℕ) := {d : D // i ≤ steps → valid i d}
  let path : (i : ℕ) → ValidStage i := Nat.rec ⟨initial, fun _ => hinit⟩ (fun i old =>
    if hi : i < steps then
      let j : Fin steps := ⟨i, hi⟩
      let hv := old.2 hi.le
      ⟨next j old.1 hv, fun _ => (hnext j old.1 hv).2.1⟩
    else
      ⟨old.1, fun h => (hi (Nat.lt_of_succ_le h)).elim⟩)
  let l (i : Fin steps) := select i (path i).1 ((path i).2 i.isLt.le)
  have hPath (i : Fin steps) : (path (i.val + 1)).1 =
      next i (path i).1 ((path i).2 i.isLt.le) := by
    dsimp only [path]
    rw [dite_eq_left i.isLt]
  have ha (i : Fin steps) : state (path (i.val + 1)).1 = (l i).next :=
    (congrArg state (hPath i)).trans (hnext i (path i).1 ((path i).2 i.isLt.le)).1
  refine ⟨fun i => (path i).1, rfl, (fun i hi => (path i).2 hi), l, ha, ?_⟩
  intro i
  dsimp only
  rw [hPath i]
  exact (hnext i (path i).1 ((path i).2 i.isLt.le)).2.2

end Erdos269Proof

end

/- Inlined local module SourceStageAnnotatedRun. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! The actual trace exposes both the exact numbered word and every reached chart certificate. -/

namespace Erdos269Proof

structure SourceStageAnnotatedRun {r : ℕ} {P : Type*}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) [IsZLattice ℝ (witnessIntegerLattice W)]
    (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1) (Y : ℝ)
    (root : P → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ))
    (arithmetic : SourceStageLiveArithmetic W)
    (steps M U arity : ℕ) (scaleCap shiftCap ampCap stepCap : ℕ → ℤ)
    (period : Fin r → ℝ) (precision loss : ℕ → ℝ) (Dmax : ℝ) (slotCap : ℕ → ℕ) where
  path : ℕ → SourceStageAnnotatedState W time direction hdir Y root arithmetic
  link : (i : Fin steps) → SourceStageAdaptiveLink (ι := ℕ) (path i).state M U arity
    (scaleCap i) (shiftCap i) (scaleCap (i.val + 1)) (shiftCap (i.val + 1)) (ampCap i) (stepCap i)
  advance : ∀ i : Fin steps, (path (i.val + 1)).state = (link i).next
  certify : ∀ i : Fin steps,
    SourceStageAnnotatedLinkCertificate (path i) (path (i.val + 1)) period
      (precision i) (loss i) Dmax (slotCap i) (link i)

namespace SourceStageAnnotatedLinkCertificate

theorem mono_arity {r : ℕ} {P : Type*} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    [IsZLattice ℝ (witnessIntegerLattice W)]
    {time : W →L[ℝ] ℝ} {direction : W} {hdir : time direction = 1} {Y : ℝ}
    {root : P → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ)}
    {arithmetic : SourceStageLiveArithmetic W}
    {old next : SourceStageAnnotatedState W time direction hdir Y root arithmetic}
    {period : Fin r → ℝ} {η loss Dmax : ℝ} {slotsCap M U arity amax : ℕ}
    {A H A' H' ampCap stepCap : ℤ}
    {link : SourceStageAdaptiveLink (ι := ℕ) old.state M U arity A H A' H' ampCap stepCap}
    (cert : SourceStageAnnotatedLinkCertificate old next period η loss Dmax slotsCap link)
    (h : arity ≤ amax) :
    SourceStageAnnotatedLinkCertificate old next period η loss Dmax slotsCap (link.mono_arity h) := by
  rcases cert with ⟨hc, hT, hP, hSlot, hClock, hMono, hGrowth, hDen, hCount, hDeferred⟩
  exact ⟨hc, hT, hP, hSlot, hClock, hMono, hGrowth, hDen, hCount, hDeferred⟩

end SourceStageAnnotatedLinkCertificate

namespace SourceStageAnnotatedRun

variable {r : ℕ} {P : Type*} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
  [IsZLattice ℝ (witnessIntegerLattice W)]
  {time : W →L[ℝ] ℝ} {direction : W} {hdir : time direction = 1} {Y : ℝ}
  {root : P → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ)}
  {arithmetic : SourceStageLiveArithmetic W}
  {steps M U arity : ℕ} {scaleCap shiftCap ampCap stepCap : ℕ → ℤ}
  {period : Fin r → ℝ} {precision loss : ℕ → ℝ} {Dmax : ℝ} {slotCap : ℕ → ℕ}
  (run : SourceStageAnnotatedRun W time direction hdir Y root arithmetic steps M U arity scaleCap shiftCap
    ampCap stepCap period precision loss Dmax slotCap)

def trace : SourceStageRealizedTrace (Fin r) (witnessIntegerLattice W) ℕ steps M U arity
    scaleCap shiftCap ampCap stepCap :=
  ⟨fun i => (run.path i).state, run.link, run.advance⟩

def birthScope (i : ℕ) (b : SourceStageDeferredBirth W time direction hdir M U) : Prop :=
  b.inStage (run.path i).state.outer (scaleCap i) (shiftCap i) (run.path i).family (run.path i).density

theorem deferred_step (i : Fin steps) (row : Fin r) (t : ℤ × RecursiveSourceChart (witnessIntegerLattice W))
    (ht : t ∈ (run.trace.link i).roster row) :
    SourceStageDeferredStep (fun chart => ∃ b, b.entry = chart ∧ run.birthScope (i.val + 1) b)
      ((run.trace.level i).roster row) (run.trace.link i).slots
      (fun k => (run.trace.link i).clock k row) (run.trace.link i).amplifier t.2 :=
  (run.certify i).deferred row t ht

end SourceStageAnnotatedRun

theorem exists_sourceStage_annotated_run {r : ℕ} {P : Type*}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} [IsZLattice ℝ (witnessIntegerLattice W)]
    {time : W →L[ℝ] ℝ} {direction : W} {hdir : time direction = 1} {Y : ℝ}
    {root : P → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ)}
    {arithmetic : SourceStageLiveArithmetic W}
    (steps M U arity : ℕ) (scaleCap shiftCap ampCap stepCap : ℕ → ℤ)
    (period : Fin r → ℝ) (precision loss : ℕ → ℝ) (Dmax : ℝ) (slotCap : ℕ → ℕ)
    (initial : SourceStageAnnotatedState W time direction hdir Y root arithmetic)
    (valid : ℕ → SourceStageAnnotatedState W time direction hdir Y root arithmetic → Prop)
    (hInitial : valid 0 initial)
    (hStep : ∀ i : Fin steps, ∀ old : SourceStageAnnotatedState W time direction hdir Y root arithmetic,
      valid i old →
      ∃ link : SourceStageAdaptiveLink (ι := ℕ) old.state M U arity (scaleCap i) (shiftCap i)
        (scaleCap (i.val + 1)) (shiftCap (i.val + 1)) (ampCap i) (stepCap i),
      ∃ next : SourceStageAnnotatedState W time direction hdir Y root arithmetic,
        next.state = link.next ∧ valid (i.val + 1) next ∧
        SourceStageAnnotatedLinkCertificate old next period (precision i) (loss i) Dmax (slotCap i) link) :
    ∃ run : SourceStageAnnotatedRun W time direction hdir Y root arithmetic steps M U arity
      scaleCap shiftCap ampCap stepCap period precision loss Dmax slotCap,
      run.path 0 = initial ∧ ∀ i ≤ steps, valid i (run.path i) := by
  obtain ⟨path, hFirst, hValid, link, hAdvance, hCertify⟩ := exists_sourceStage_annotated_trace
    steps M U arity scaleCap shiftCap ampCap stepCap SourceStageAnnotatedState.state initial valid
    (fun i old next link => SourceStageAnnotatedLinkCertificate old next period (precision i) (loss i) Dmax
      (slotCap i) link) hInitial hStep
  exact ⟨⟨path, link, hAdvance, hCertify⟩, hFirst, hValid⟩

end Erdos269Proof

end

/- Inlined local module SourceStagePlannedGuardCertificate. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! The planned guard tests use the exact chamber on the numbered stage. -/

namespace Erdos269Proof

structure SourceStagePlannedGuardCertificate {r : ℕ} {P : Type*}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} [IsZLattice ℝ (witnessIntegerLattice W)]
    {time : W →L[ℝ] ℝ} {direction : W} {hdir : time direction = 1} {Y : ℝ}
    {root : P → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ)}
    {arithmetic : SourceStageLiveArithmetic W}
    (old next : SourceStageAnnotatedState W time direction hdir Y root arithmetic)
    (η : ℝ) (later : ℤ × ℤ) (f : SourceStageStepBounds)
    {M U arity : ℕ} {A H A' H' ampCap stepCap : ℤ}
    (link : SourceStageAdaptiveLink (ι := ℕ) old.state M U arity A H A' H' ampCap stepCap) where
  forms : Finset (SourceChamberForm time.toLinearMap.ker)
  forms_eq : forms = sourceStageLiveGuards old.state (sourceStageLiveSeed time direction hdir old.state
    (fun e => (old.live e).data))
  forms_bound : forms.card ≤ old.budget.guards
  own_cap : 1 ≤ sourceStageLiveOwnCap M U later f
  scale_cap : 1 ≤ sourceStageLiveScaleCap M later
  chamber : SourceStageCommonChamber forms old.timeRadius old.phaseRadius
    (sourceStageLiveOwnCap M U later f : ℝ) (sourceStageLiveScaleCap M later : ℝ) (Y ^ η)
  time_eq : next.timeRadius = chamber.timeRadius
  phase_eq : next.phaseRadius = chamber.phaseRadius
  outer_eq : link.outer = chamber.tube (fun x : witnessIntegerLattice W => time x)
    (fun x : witnessIntegerLattice W => sourceChamberPhaseCoordinate time direction hdir x)
  guard_eq : link.guard = chamber.survives (fun x : witnessIntegerLattice W => time x)
    (fun x : witnessIntegerLattice W => sourceChamberPhaseCoordinate time direction hdir x)
  amp_eq : link.amplifier = (chamber.amplifier : ℤ)
  loss : (2048 * (sourceStageLiveOwnCap M U later f : ℝ) * Y ^ η) ^ forms.card ≤
    Y ^ (old.budget.radiusCost r * η)

namespace SourceStagePlannedGuardCertificate

variable {r : ℕ} {P : Type*} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    [IsZLattice ℝ (witnessIntegerLattice W)]
    {time : W →L[ℝ] ℝ} {direction : W} {hdir : time direction = 1} {Y η : ℝ}
    {root : P → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ)}
    {arithmetic : SourceStageLiveArithmetic W}
    {old next : SourceStageAnnotatedState W time direction hdir Y root arithmetic}
    {later : ℤ × ℤ} {f : SourceStageStepBounds}
    {M U arity arity' : ℕ} {A H A' H' ampCap stepCap : ℤ}
    {link : SourceStageAdaptiveLink (ι := ℕ) old.state M U arity A H A' H' ampCap stepCap}
    (guard : SourceStagePlannedGuardCertificate old next η later f link)

noncomputable def actual (suffix : Finset SourceStageLongLabel) : ForcingActualGuardStage time.toLinearMap.ker :=
  ⟨guard.forms, forcingGuardMultipliers suffix, next.timeRadius, next.phaseRadius,
    sourceStageLiveOwnCap M U later f, guard.chamber.amplifier⟩

theorem survives (suffix : Finset SourceStageLongLabel) (x : witnessIntegerLattice W) (m : ℤ) :
    link.guard x m ↔ ∀ g ∈ (guard.actual suffix).guards,
      g.clear (guard.actual suffix).timeRadius (guard.actual suffix).phaseRadius (guard.actual suffix).ownCap
        (guard.actual suffix).amplifier (time x) (sourceChamberPhaseCoordinate time direction hdir x) (m : ℝ) := by
  rw [guard.guard_eq]
  simp only [actual, SourceStageCommonChamber.survives, guard.time_eq, guard.phase_eq]

def mono_arity (h : arity ≤ arity') :
    SourceStagePlannedGuardCertificate old next η later f (link.mono_arity h) :=
  { guard with }

end SourceStagePlannedGuardCertificate

end Erdos269Proof

end

/- Inlined local module SourceStagePlannedGuardedRun. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The guarded adaptive trace records the same selected chamber as its exact source link. -/

namespace Erdos269Proof

theorem exists_sourceStage_planned_guarded_run {r : ℕ} {P : Type*}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} [IsZLattice ℝ (witnessIntegerLattice W)]
    {time : W →L[ℝ] ℝ} {direction : W} {hdir : time direction = 1} {Y : ℝ}
    {root : P → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ)}
    {arithmetic : SourceStageLiveArithmetic W}
    (steps M U arity : ℕ) (scaleCap shiftCap ampCap stepCap : ℕ → ℤ)
    (period : Fin r → ℝ) (precision loss : ℕ → ℝ) (Dmax : ℝ) (slotCap : ℕ → ℕ)
    (later : ℕ → ℤ × ℤ) (plan : ℕ → SourceStageStepBounds)
    (initial : SourceStageAnnotatedState W time direction hdir Y root arithmetic)
    (valid : ℕ → SourceStageAnnotatedState W time direction hdir Y root arithmetic → Prop)
    (hInitial : valid 0 initial)
    (hStep : ∀ i : Fin steps, ∀ old : SourceStageAnnotatedState W time direction hdir Y root arithmetic,
      valid i old →
      ∃ link : SourceStageAdaptiveLink (ι := ℕ) old.state M U arity (scaleCap i) (shiftCap i)
        (scaleCap (i.val + 1)) (shiftCap (i.val + 1)) (ampCap i) (stepCap i),
      ∃ next : SourceStageAnnotatedState W time direction hdir Y root arithmetic,
        next.state = link.next ∧ valid (i.val + 1) next ∧
        SourceStageAnnotatedLinkCertificate old next period (precision i) (loss i) Dmax (slotCap i) link ∧
        Nonempty (SourceStagePlannedGuardCertificate old next (precision i) (later i) (plan i) link)) :
    ∃ run : SourceStageAnnotatedRun W time direction hdir Y root arithmetic steps M U arity
      scaleCap shiftCap ampCap stepCap period precision loss Dmax slotCap,
      run.path 0 = initial ∧ (∀ i ≤ steps, valid i (run.path i)) ∧
      Nonempty (∀ i : Fin steps,
        SourceStagePlannedGuardCertificate (run.path i) (run.path (i.val + 1))
          (precision i) (later i) (plan i) (run.link i)) := by
  obtain ⟨path, hFirst, hValid, link, hAdvance, hCertify⟩ := exists_sourceStage_annotated_trace
    steps M U arity scaleCap shiftCap ampCap stepCap SourceStageAnnotatedState.state initial valid
    (fun i old next link => SourceStageAnnotatedLinkCertificate old next period (precision i) (loss i) Dmax
      (slotCap i) link ∧ Nonempty (SourceStagePlannedGuardCertificate old next (precision i) (later i) (plan i) link))
    hInitial hStep
  exact ⟨⟨path, link, hAdvance, fun i => (hCertify i).1⟩, hFirst, hValid,
    ⟨fun i => Classical.choice (hCertify i).2⟩⟩

end Erdos269Proof

end

/- Inlined local module SourceStageActualAnnotatedRun. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Iterate the literal planned links, retaining every reached chart and selected chamber. -/

namespace Erdos269Proof

private theorem sourceStage_recast_numbered_link
    {r : ℕ} {P : Type*} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    [IsZLattice ℝ (witnessIntegerLattice W)]
    {time : W →L[ℝ] ℝ} {direction : W} {hdir : time direction = 1} {Y : ℝ}
    {root : P → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ)}
    {arithmetic : SourceStageLiveArithmetic W}
    {old next : SourceStageAnnotatedState W time direction hdir Y root arithmetic}
    {period : Fin r → ℝ} {η loss Dmax : ℝ} {slotsCap M U arity totalArity : ℕ}
    {A H Ax Hx A' H' ampCap stepCap : ℤ} {later : ℤ × ℤ} {plan : SourceStageStepBounds}
    (hA : A = Ax) (hH : H = Hx) (hArity : arity ≤ totalArity)
    (link : SourceStageAdaptiveLink (ι := ℕ) old.state M U arity A H A' H' ampCap stepCap)
    (hNext : next.state = link.next)
    (hCert : SourceStageAnnotatedLinkCertificate old next period η loss Dmax slotsCap link)
    (hGuard : Nonempty (SourceStagePlannedGuardCertificate old next η later plan link)) :
    ∃ recast : SourceStageAdaptiveLink (ι := ℕ) old.state M U totalArity Ax Hx A' H' ampCap stepCap,
      next.state = recast.next ∧ SourceStageAnnotatedLinkCertificate old next period η loss Dmax slotsCap recast ∧
      Nonempty (SourceStagePlannedGuardCertificate old next η later plan recast) := by
  subst Ax
  subst Hx
  exact ⟨link.mono_arity hArity, hNext, hCert.mono_arity hArity, hGuard.map (fun g => g.mono_arity hArity)⟩

namespace PrimeForcingRankNumerics

variable {r d : ℕ} {κ a : ℝ} {F : List ℝ → ℝ}
  (R : PrimeForcingRankNumerics r d κ a (fun _ => 0) (fun pre => 2 * F pre + 3))

section

variable {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} [IsZLattice ℝ (witnessIntegerLattice W)]
  {time : W →L[ℝ] ℝ} {direction : W} {hdir : time direction = 1}
  {Y : ℝ} {P : Type*} {root : P → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ)}

structure NumberedAnnotatedStage (hY : 1 ≤ Y) (p : ℝ) (period : Fin r → ℝ) (M U : ℕ)
    (i : Fin R.stages.length)
    (old : SourceStageAnnotatedState W time direction hdir Y root (sourceStageRationalArithmetic W)) where
  link :
    let later := R.labelingCaps Y hY (i.val + 1)
    let f := R.labelingStep Y hY i
    SourceStageAdaptiveLink (ι := ℕ) old.state M U
      (old.budget.arity r (sourceStageLiveWidthTop old.exponent (R.labelingPrecision i)))
      (f.amp * later.1) (later.2 + later.1 * ((f.slots : ℤ) * f.step)) later.1 later.2 f.amp f.step
  next : SourceStageAnnotatedState W time direction hdir Y root (sourceStageRationalArithmetic W)
  advance : next.state = link.next
  annotatedPrefix : R.AnnotatedPrefix p (i.val + 1) next
  certify : SourceStageAnnotatedLinkCertificate old next period (R.labelingPrecision i) (R.labelingLoss i)
    (sourceStageIndexCap (Module.finrank ℝ W) (Y ^ p)) (R.labelingStep Y hY i).slots link
  guard : SourceStagePlannedGuardCertificate old next (R.labelingPrecision i)
    (R.labelingCaps Y hY (i.val + 1)) (R.labelingStep Y hY i) link

noncomputable abbrev PlannedLabeling (hY : 1 ≤ Y) (p : ℝ) (period : Fin r → ℝ) (M U : ℕ)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) [IsZLattice ℝ (witnessIntegerLattice W)]
    (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1)
    {P : Type*} (root : P → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ)) :=
  SourceStageAnnotatedRun W time direction hdir Y root (sourceStageRationalArithmetic W)
    R.stages.length M U R.terminalCapacity.maxArity
    (fun j => (R.labelingCaps Y hY j).1) (fun j => (R.labelingCaps Y hY j).2)
    (fun j => (R.labelingStep Y hY j).amp) (fun j => (R.labelingStep Y hY j).step)
    period R.labelingPrecision R.labelingLoss
    (sourceStageIndexCap (Module.finrank ℝ W) (Y ^ p)) (fun j => (R.labelingStep Y hY j).slots)


theorem assemble_annotated_run (hY : 1 ≤ Y) (p : ℝ) (period : Fin r → ℝ) (M U : ℕ)
    (initial : SourceStageAnnotatedState W time direction hdir Y root (sourceStageRationalArithmetic W))
    (hInitial : R.AnnotatedPrefix p 0 initial)
    (prepare : ∀ (i : Fin R.stages.length)
      (old : SourceStageAnnotatedState W time direction hdir Y root (sourceStageRationalArithmetic W)),
      R.AnnotatedPrefix p i old → Nonempty (R.NumberedAnnotatedStage hY p period M U i old)) :
    ∃ run : R.PlannedLabeling hY p period M U W time direction hdir root,
      run.path 0 = initial ∧ (∀ i ≤ R.stages.length, R.AnnotatedPrefix p i (run.path i)) ∧
      Nonempty (∀ i : Fin R.stages.length,
        SourceStagePlannedGuardCertificate (run.path i) (run.path (i.val + 1))
          (R.labelingPrecision i) (R.labelingCaps Y hY (i.val + 1)) (R.labelingStep Y hY i) (run.link i)) := by
  apply exists_sourceStage_planned_guarded_run R.stages.length M U R.terminalCapacity.maxArity
    (fun j => (R.labelingCaps Y hY j).1) (fun j => (R.labelingCaps Y hY j).2)
    (fun j => (R.labelingStep Y hY j).amp) (fun j => (R.labelingStep Y hY j).step)
    period R.labelingPrecision R.labelingLoss (sourceStageIndexCap (Module.finrank ℝ W) (Y ^ p))
    (fun j => (R.labelingStep Y hY j).slots) (fun j => R.labelingCaps Y hY (j + 1))
    (R.labelingStep Y hY) initial (R.AnnotatedPrefix p) hInitial
  intro i old hOld
  obtain ⟨stage⟩ := prepare i old hOld
  have hArity : old.budget.arity r (sourceStageLiveWidthTop old.exponent (R.labelingPrecision i)) ≤
      R.terminalCapacity.maxArity := by
    rw [hOld.budget_eq, hOld.exponent_eq]
    exact R.labelingArity_le i.isLt
  obtain ⟨link, hAdvance, hCert, hGuard⟩ := sourceStage_recast_numbered_link
    (R.labelingCaps_step hY i).1 (R.labelingCaps_step hY i).2 hArity stage.link stage.advance stage.certify ⟨stage.guard⟩
  exact ⟨link, stage.next, hAdvance, stage.annotatedPrefix, hCert, hGuard⟩

end

end PrimeForcingRankNumerics

end Erdos269Proof

end

/- Inlined local module SpectralPrimeSourceAnnotatedRun. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The actual normalized initial roster is the zero initial segment of the planned annotated trace. -/

namespace Erdos269Proof.SpectralPrimeSourceStartup.NormalizedInitial

variable {r d : ℕ} {primes : Fin r → ℕ} {S : SpectralPrimeFixedForcing primes}
  {a p β Y X h H τ ℓ μ g : ℝ} {F : List ℝ → ℝ}
  {R : PrimeForcingRankNumerics r d (S.κ : ℝ) a (fun _ => 0) (fun pre => 2 * F pre + 3)}
  {ratioKeyCap : ℕ}
  {frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (S.labels i : ℕ)))
    S.ref X h H τ ℓ μ g S.cSpeed}
  {startup : SpectralPrimeSourceStartup S R p β ratioKeyCap Y frame}
  {A c₀ a₀ ν b : ℝ}
  {G : MainPrimeOrientedRoster S.labels S.ref (integerColumnSpace frame.columns)
    A S.Q Y R.ε R.ε c₀ a₀ ν b R.bands}
  {cap : Finset ℤ} {B : ℤ}
  (initial : startup.NormalizedInitial G cap B (F []))

theorem annotated_prefix : R.AnnotatedPrefix p 0 initial.state := by
  refine ⟨initial.budget_eq, initial.exponent_eq, ?_, initial.density_eq, ?_, ?_⟩
  · rw [initial.periodCap_eq]
    simp only [PrimeForcingRankNumerics.labelingPeriod, Nat.cast_zero, zero_add, one_mul]
  · rw [initial.family_eq, initial.time_eq, initial.phase_eq]
    rfl
  · rw [initial.saved_empty]
    simp


theorem assemble_annotated_run (period : Fin r → ℝ)
    (step : ∀ (i : Fin R.stages.length)
      (old : SourceStageAnnotatedState (integerColumnSpace frame.columns) frame.time frame.speed
        frame.reference_time_speed Y initial.root (sourceStageRationalArithmetic (integerColumnSpace frame.columns))),
      R.AnnotatedPrefix p i old →
      Nonempty (R.NumberedAnnotatedStage startup.large p period startup.M startup.setup.U i old)) :
    ∃ run : R.PlannedLabeling startup.large p period startup.M startup.setup.U
        (integerColumnSpace frame.columns) frame.time frame.speed frame.reference_time_speed initial.root,
      run.path 0 = initial.state ∧ (∀ i ≤ R.stages.length, R.AnnotatedPrefix p i (run.path i)) ∧
      Nonempty (∀ i : Fin R.stages.length,
        SourceStagePlannedGuardCertificate (run.path i) (run.path (i.val + 1))
          (R.labelingPrecision i) (R.labelingCaps Y startup.large (i.val + 1))
          (R.labelingStep Y startup.large i) (run.link i)) ∧
      ∀ (row : Fin r) (c : ℤ) (k : ℕ) (raw : SourceStageRawChart frame.lattice k),
        (c, .continued k raw) ∉ (run.path R.stages.length).state.roster row := by
  obtain ⟨run, hStart, hPrefix, hGuard⟩ :=
    R.assemble_annotated_run startup.large p period startup.M startup.setup.U initial.state
      initial.annotated_prefix step
  refine ⟨run, hStart, hPrefix, hGuard, ?_⟩
  intro row c k raw hHas
  have hRoot (row : Fin r) (c : ℤ) (k : ℕ) (raw : SourceStageRawChart frame.lattice k)
      (hRaw : (c, .continued k raw) ∈ (run.trace.level 0).roster row) : k ≤ r := by
    have hMem : (c, .continued k raw) ∈ initial.state.state.roster row := by
      simpa only [SourceStageAnnotatedRun.trace, hStart] using hRaw
    exact (initial.continued_rank row c k raw hMem).trans ((Nat.sub_le _ _).trans (Nat.sub_le _ _))
  have hRank := run.trace.continued_rank_le r hRoot (i := R.stages.length) le_rfl row c k raw hHas
  rw [R.stages_length] at hRank
  omega

end Erdos269Proof.SpectralPrimeSourceStartup.NormalizedInitial

end

/- Inlined local module SourceStageAnnotatedFullDepth. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Expose the full planned depth without a dependent cast by downstream theorem clients. -/
namespace Erdos269Proof

namespace SourceStageAnnotatedRun

def restrictDepth {r : ℕ} {P : Type*} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    [IsZLattice ℝ (witnessIntegerLattice W)]
    {time : W →L[ℝ] ℝ} {direction : W} {hdir : time direction = 1} {Y : ℝ}
    {root : P → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ)}
    {arithmetic : SourceStageLiveArithmetic W}
    {steps otherSteps M U arity : ℕ} {scaleCap shiftCap ampCap stepCap : ℕ → ℤ}
    {period : Fin r → ℝ} {precision loss : ℕ → ℝ} {Dmax : ℝ} {slotCap : ℕ → ℕ}
    (run : SourceStageAnnotatedRun W time direction hdir Y root arithmetic steps M U arity
      scaleCap shiftCap ampCap stepCap period precision loss Dmax slotCap)
    (hDepth : otherSteps ≤ steps) :
    SourceStageAnnotatedRun W time direction hdir Y root arithmetic otherSteps M U arity
      scaleCap shiftCap ampCap stepCap period precision loss Dmax slotCap where
  path := run.path
  link i := run.link (Fin.castLE hDepth i)
  advance i := run.advance (Fin.castLE hDepth i)
  certify i := run.certify (Fin.castLE hDepth i)

end SourceStageAnnotatedRun

namespace PrimeForcingRankNumerics

variable {r d : ℕ} {κ a : ℝ} {F : List ℝ → ℝ}
  (R : PrimeForcingRankNumerics r d κ a (fun _ => 0) (fun pre => 2 * F pre + 3))

noncomputable abbrev FullPlannedLabeling {Y : ℝ} (hY : 1 ≤ Y)
    (p : ℝ) (period : Fin r → ℝ) (M U : ℕ)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) [IsZLattice ℝ (witnessIntegerLattice W)]
    (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1)
    {P : Type*} (root : P → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ)) :=
  SourceStageAnnotatedRun W time direction hdir Y root (sourceStageRationalArithmetic W)
    (r + 1) M U R.terminalCapacity.maxArity
    (fun j => (R.labelingCaps Y hY j).1) (fun j => (R.labelingCaps Y hY j).2)
    (fun j => (R.labelingStep Y hY j).amp) (fun j => (R.labelingStep Y hY j).step)
    period R.labelingPrecision R.labelingLoss
    (sourceStageIndexCap (Module.finrank ℝ W) (Y ^ p)) (fun j => (R.labelingStep Y hY j).slots)

end PrimeForcingRankNumerics

namespace SpectralPrimeSourceStartup.NormalizedInitial

variable {r d : ℕ} {primes : Fin r → ℕ} {S : SpectralPrimeFixedForcing primes}
  {a p β Y X h H τ ℓ μ g : ℝ} {F : List ℝ → ℝ}
  {R : PrimeForcingRankNumerics r d (S.κ : ℝ) a (fun _ => 0) (fun pre => 2 * F pre + 3)}
  {ratioKeyCap : ℕ}
  {frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (S.labels i : ℕ)))
    S.ref X h H τ ℓ μ g S.cSpeed}
  {startup : SpectralPrimeSourceStartup S R p β ratioKeyCap Y frame}
  {A c₀ a₀ ν b : ℝ}
  {G : MainPrimeOrientedRoster S.labels S.ref (integerColumnSpace frame.columns)
    A S.Q Y R.ε R.ε c₀ a₀ ν b R.bands}
  {cap : Finset ℤ} {B : ℤ}
  (initial : startup.NormalizedInitial G cap B (F []))


theorem assemble_full_annotated_run (period : Fin r → ℝ)
    (step : ∀ (i : Fin R.stages.length)
      (old : SourceStageAnnotatedState (integerColumnSpace frame.columns) frame.time frame.speed
        frame.reference_time_speed Y initial.root (sourceStageRationalArithmetic (integerColumnSpace frame.columns))),
      R.AnnotatedPrefix p i old →
      Nonempty (R.NumberedAnnotatedStage startup.large p period startup.M startup.setup.U i old)) :
    ∃ run : R.FullPlannedLabeling startup.large p period startup.M startup.setup.U
        (integerColumnSpace frame.columns) frame.time frame.speed frame.reference_time_speed initial.root,
      run.path 0 = initial.state ∧ (∀ i ≤ r + 1, R.AnnotatedPrefix p i (run.path i)) ∧
      Nonempty (∀ i : Fin (r + 1),
        SourceStagePlannedGuardCertificate (run.path i) (run.path (i.val + 1))
          (R.labelingPrecision i) (R.labelingCaps Y startup.large (i.val + 1))
          (R.labelingStep Y startup.large i) (run.link i)) ∧
      ∀ (row : Fin r) (c : ℤ) (k : ℕ) (raw : SourceStageRawChart frame.lattice k),
        (c, .continued k raw) ∉ (run.path (r + 1)).state.roster row := by
  obtain ⟨run, hStart, hPrefix, ⟨guard⟩, hTerminal⟩ := initial.assemble_annotated_run period step
  have hDepth : r + 1 ≤ R.stages.length := R.stages_length.symm.le
  refine ⟨run.restrictDepth hDepth, hStart, fun i hi => hPrefix i (hi.trans hDepth),
    ⟨fun i => guard (Fin.castLE hDepth i)⟩, ?_⟩
  simpa only [SourceStageAnnotatedRun.restrictDepth, R.stages_length] using hTerminal

end SpectralPrimeSourceStartup.NormalizedInitial
end Erdos269Proof

end

/- Inlined local module SourceStageChosenPhysicalLink. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Turn the chosen live geometry into the exact numbered source link using the two physical clients. -/
namespace Erdos269Proof

open Filter

namespace SourceStageLivePointwiseChoice

variable {r : ℕ} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
  {time : W →L[ℝ] ℝ} {direction : W} {hdir : time direction = 1}
  {old : SourceStageAdaptiveState (Fin r) (witnessIntegerLattice W)}
  [DecidableEq (SourceStageLiveOccurrence old)]
  {data : ∀ e : SourceStageLiveOccurrence old,
    SourceStageContinuedData e.chart (fun x : witnessIntegerLattice W => (x : W))}
  {period : Fin r → ℝ} {Y η F s T P : ℝ} {budget : SourceForcingPrefixCapacity}
  {M U : ℕ} {later : ℤ × ℤ} {f : SourceStageStepBounds}
  (choice : SourceStageLivePointwiseChoice time direction hdir old data period Y η F s T P budget M U later f)

noncomputable abbrev D :=
  sourceStageLivePolarData time direction hdir data choice.chamber.amplifier choice.shift choice.height

noncomputable abbrev slots := sourceStageLiveVectorSlots old choice.D (sourceStageLiveWidthTop F η)

def outer : Set (witnessIntegerLattice W) :=
  choice.chamber.tube (fun x => time (x : W)) (fun x => sourceChamberPhaseCoordinate time direction hdir (x : W))

def guard (x : witnessIntegerLattice W) (m : ℤ) : Prop :=
  choice.chamber.survives (fun x => time (x : W))
    (fun x => sourceChamberPhaseCoordinate time direction hdir (x : W)) x m

def good : SourceStageDomain (witnessIntegerLattice W) := fun x h m =>
  sourceStageForecastDomain choice.outer M U later.1 later.2 x h m ∧ choice.guard x m ∧
    old.allGuards x ((choice.chamber.amplifier : ℤ) * m)

def PassiveClient (valid : Fin r → RecursiveSourceChart (witnessIntegerLattice W) → Prop) : Prop :=
  ∀ row (head : ℤ × RecursiveSourceChart (witnessIntegerLattice W)), head ∈ old.roster row →
    head.2.continuedRanksBelow 0 → ∀ S ⊆ choice.slots,
    valid row (head.2.translateLabels (sourceStageOffset (fun a => choice.schedule.clock a row) S)
      (choice.chamber.amplifier : ℤ))

variable [IsZLattice ℝ (witnessIntegerLattice W)]

structure ActiveClient (e : SourceStageLiveOccurrence old)
    (valid : RecursiveSourceChart (witnessIntegerLattice W) → Prop) where
  forecast : SourceStageForecastGeometry (k := e.rank) W time direction hdir Y η M U later.1 later.2
  cover : choice.outer ⊆ forecast.outer
  replace : ∀ I (C : SourceStageClipCell choice.slots) bands S,
    sourceStageEndpointCount bands ≤ r + r * sourceStageLiveWidthTop F η →
    SourceStageBandOrigins ((choice.D e).polarBands I) bands choice.slots
      (fun a => ((choice.D e).polarRows I (fun _ _ => ∅)).increment
        (choice.schedule.clock a e.row) (choice.schedule.reindex e a)) →
    S ⊆ choice.slots →
    ∀ out, (choice.D e).PreparedStopped (fun a => choice.schedule.clock a e.row) (choice.schedule.reindex e)
      (sourceStageLiveLeafBox r Y F f) (data e).period forecast I C bands S out →
    out.continuedRanksBelow e.rank →
      ∃ child : RecursiveSourceChart (witnessIntegerLattice W), child.continuedRanksBelow e.rank ∧ valid child ∧
        ∀ x h m, choice.good x h m → out.count x h m = child.count x h m

theorem slots_within_budget : choice.slots.card ≤ budget.slots r (sourceStageLiveWidthTop F η) :=
  choice.slots_planned ▸ choice.slots_bound


noncomputable def physicalPlan (e : SourceStageLiveOccurrence old)
    (valid : RecursiveSourceChart (witnessIntegerLattice W) → Prop)
    (client : choice.ActiveClient e valid) :
    SourceStagePhysicalPacketPlan W time direction hdir e.chart Y η M U later.1 later.2 choice.chamber.amplifier
      choice.slots (fun a => choice.schedule.clock a e.row) choice.good
      (budget.pieces r (sourceStageLiveWidthTop F η)) r (r * sourceStageLiveWidthTop F η)
      (budget.slots r (sourceStageLiveWidthTop F η)) valid :=
  choice.schedule.livePhysicalPlan time direction hdir data choice.chamber.amplifier choice.shift choice.height e
    client.forecast choice.good (fun x h m hg => ⟨client.cover hg.1.1, hg.1.2⟩) choice.label_allowed
    (fun I t _ hs => choice.floor e I t hs) (sourceStageLiveLeafBox r Y F f) (choice.box_bounds e)
    (fun S hS x h m hg _ => choice.corner e S hS x h m hg.1 hg.2.1)
    budget (choice.rank_bound e) (choice.row_bound e) choice.slots_within_budget valid client.replace

end SourceStageLivePointwiseChoice


theorem eventually_sourceStage_chosen_live_physical_link {r : ℕ} {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) [IsZLattice ℝ (witnessIntegerLattice W)]
        (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1)
        (old : SourceStageAdaptiveState (Fin r) (witnessIntegerLattice W)),
      ∀ [DecidableEq (SourceStageLiveOccurrence old)]
        (data : ∀ e : SourceStageLiveOccurrence old,
          SourceStageContinuedData e.chart (fun x : witnessIntegerLattice W => (x : W)))
        (period : Fin r → ℝ) (F s T P : ℝ) (budget : SourceForcingPrefixCapacity)
        (M U : ℕ) (later : ℤ × ℤ) (f : SourceStageStepBounds)
        (choice : SourceStageLivePointwiseChoice time direction hdir old data period Y η F s T P budget M U later f)
        (valid : Fin r → RecursiveSourceChart (witnessIntegerLattice W) → Prop),
      choice.PassiveClient valid →
      (∀ e : SourceStageLiveOccurrence old, Nonempty (choice.ActiveClient e (valid e.row))) →
      let top := sourceStageLiveWidthTop F η
      ∃ link : SourceStageAdaptiveLink (ι := ℕ) old M U (budget.arity r top)
        (f.amp * later.1) (later.2 + later.1 * ((f.slots : ℤ) * f.step)) later.1 later.2 f.amp f.step,
        link.outer = choice.outer ∧ link.guard = choice.guard ∧ link.amplifier = (choice.chamber.amplifier : ℤ) ∧
        link.slots.card = choice.slots.card ∧
        (∃ encode : SourceStageVectorSlot choice.D top ↪ ℕ, link.slots = choice.slots.map encode ∧
          ∀ a, link.clock (encode a) = choice.schedule.clock a) ∧
        ∀ row t, t ∈ link.roster row → valid row t.2 := by
  filter_upwards [eventually_sourceStage_live_physical_link (r := r) hη] with Y hY
  intro W _ time direction hdir old _ data period F s T P budget M U later f choice valid passive active
  have hSlots : (choice.slots.card : ℤ) ≤ f.slots := by exact_mod_cast choice.slots_bound
  have hShift : later.2 + later.1 * ((choice.slots.card : ℤ) * f.step) ≤
      later.2 + later.1 * ((f.slots : ℤ) * f.step) :=
    (add_le_add) le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSlots f.step_nonneg) choice.later_nonneg)
  apply hY W time direction hdir old data choice.chamber.amplifier choice.shift choice.height period 0 s
    (sourceStageLiveWidthTop F η) choice.grid choice.schedule M U _ _ later.1 later.2 f.amp f.step
    choice.outer choice.guard budget valid choice.outer_subset choice.amplifier_bounds f.step_nonneg
    (fun a _ i => choice.clock_bounds a i) le_rfl hShift choice.slots_within_budget passive
  intro e
  obtain ⟨client⟩ := active e
  exact ⟨choice.rank_bound e, ⟨choice.physicalPlan e (valid e.row) client⟩⟩

end Erdos269Proof

end

/- Inlined local module SourceStageTrainingMargins. -/
section



/-! Uniform mesh and thin-graph density margins from the reserved power bounds. -/

namespace Erdos269Proof

open Filter
open scoped Topology

theorem eventually_sourceStage_training_margins (r q s : ℕ)
    {b t p Cε Cσ : ℝ} (hp : 0 ≤ p) (hpb : p < b) (hpt : p < t)
    (hCε : 0 ≤ Cε) (hCσ : 0 ≤ Cσ) :
    ∀ᶠ Y : ℝ in atTop, ∀ ε σ A : ℝ,
      0 ≤ ε → ε ≤ Cε * Y ^ (-b) → 0 ≤ σ → σ ≤ Cσ * Y ^ (-t) →
      0 ≤ A → A ≤ Y ^ p →
      ε * (2 + (s : ℝ) * ε) ^ s * A < 1 ∧
      4 * (2 * (q : ℝ) * σ) ≤ 1 ∧
      (2 + ((r + q : ℕ) : ℝ)) ^ (r + q) * (4 * (2 * (q : ℝ) * σ)) *
        ((2 : ℝ) ^ s * A) < 1 := by
  have hb : 0 < b := hp.trans_lt hpb
  have ht : 0 < t := hp.trans_lt hpt
  let Cmesh : ℝ := Cε * (2 + (s : ℝ)) ^ s
  let Cthin : ℝ := 8 * (q : ℝ) * Cσ
  let Cgraph : ℝ := (2 + ((r + q : ℕ) : ℝ)) ^ (r + q) * Cthin * (2 : ℝ) ^ s
  have hDec (C d : ℝ) (hd : 0 < d) :
      ∀ᶠ Y : ℝ in atTop, C * Y ^ (-d) < 1 := by
    have hT : Tendsto (fun Y : ℝ => C * Y ^ (-d)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop hd).const_mul C
    exact hT.eventually (eventually_lt_nhds zero_lt_one)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hDec Cε b hb, hDec Cthin t ht,
    hDec Cmesh (b - p) (sub_pos.mpr hpb),
    hDec Cgraph (t - p) (sub_pos.mpr hpt)] with Y hY hsmall hthin hmesh hgraph
  intro ε σ A hε hεcap hσ hσcap hA hAcap
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hpowε : (2 + (s : ℝ) * ε) ^ s ≤ (2 + (s : ℝ)) ^ s := by
    apply pow_le_pow_left₀ (by positivity)
    have h := mul_le_mul_of_nonneg_left (hεcap.trans hsmall.le) (Nat.cast_nonneg s : (0 : ℝ) ≤ s)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have hc : ε * (2 + (s : ℝ) * ε) ^ s * A ≤ (Cε * Y ^ (-b)) * (2 + (s : ℝ)) ^ s * Y ^ p := by
      gcongr
    have heq : (Cε * Y ^ (-b)) * (2 + (s : ℝ)) ^ s * Y ^ p = Cmesh * Y ^ (-(b - p)) := by
      rw [show -(b - p) = -b + p by ring, Real.rpow_add hY0]
      dsimp [Cmesh]
      ring
    rw [heq] at hc
    exact hc.trans_lt hmesh
  · have hc := mul_le_mul_of_nonneg_left hσcap (show 0 ≤ 8 * (q : ℝ) by positivity)
    exact (by dsimp [Cthin] at hthin; nlinarith : 4 * (2 * (q : ℝ) * σ) ≤ 1)
  · have hc : (2 + ((r + q : ℕ) : ℝ)) ^ (r + q) * (4 * (2 * (q : ℝ) * σ)) *
      ((2 : ℝ) ^ s * A) ≤ (2 + ((r + q : ℕ) : ℝ)) ^ (r + q) *
      (4 * (2 * (q : ℝ) * (Cσ * Y ^ (-t)))) * ((2 : ℝ) ^ s * Y ^ p) := by
      gcongr
    have heq : (2 + ((r + q : ℕ) : ℝ)) ^ (r + q) *
        (4 * (2 * (q : ℝ) * (Cσ * Y ^ (-t)))) * ((2 : ℝ) ^ s * Y ^ p) =
        Cgraph * Y ^ (-(t - p)) := by
      rw [show -(t - p) = -t + p by ring, Real.rpow_add hY0]
      dsimp [Cgraph, Cthin]
      ring
    rw [heq] at hc
    exact hc.trans_lt hgraph

end Erdos269Proof

end

/- Inlined local module SourceStageForecastBudget. -/
section


/-! Convert the reserved source exponents into uniform terminal and Cramer error margins. -/

namespace Erdos269Proof

open Filter
open scoped Topology

theorem eventually_sourceStage_label_fit_margins
    {p τ a b t CD Cσ CK CA CB c : ℝ}
    (hτ : 0 ≤ τ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : p + τ + a + b < t)
    (hCD : 0 ≤ CD) (hCσ : 0 ≤ Cσ) (hCK : 0 ≤ CK) (hCA : 0 ≤ CA) (hCB : 0 ≤ CB)
    (hc : 0 ≤ c) :
    ∀ᶠ Y : ℝ in atTop, ∀ D σ K A B : ℝ,
      0 ≤ D → D ≤ CD * Y ^ p → 0 ≤ σ → σ ≤ Cσ * Y ^ (-t) →
      0 ≤ K → K ≤ CK * Y ^ τ → 0 ≤ A → A ≤ CA * Y ^ a → 0 ≤ B → B ≤ CB * Y ^ b →
      let error := D * σ * (1 + c * K)
      error < 1 / 2 ∧ 6 * error * A * B < 1 := by
  let C := CD * Cσ * (1 + c * CK)
  have hdecay (C d L : ℝ) (hd : 0 < d) (hL : 0 < L) :
      ∀ᶠ Y : ℝ in atTop, C * Y ^ (-d) < L := by
    have hT : Tendsto (fun Y : ℝ => C * Y ^ (-d)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop hd).const_mul C
    exact hT.eventually (eventually_lt_nhds hL)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hdecay C (t - p - τ) (1 / 2) (by linarith) (by norm_num),
    hdecay (6 * C * CA * CB) (t - p - τ - a - b) 1 (by linarith) zero_lt_one] with
    Y hY hterminal hcramer
  intro D σ K A B hD hDb hσ hσb hK hKb hA hAb hB hBb
  dsimp only
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hKmul : 1 + c * K ≤ (1 + c * CK) * Y ^ τ := by
    rw [add_mul, one_mul, mul_assoc]
    exact add_le_add (Real.one_le_rpow hY hτ) (mul_le_mul_of_nonneg_left hKb hc)
  have herror : D * σ * (1 + c * K) ≤ C * Y ^ (-(t - p - τ)) := by
    calc
      _ ≤ (CD * Y ^ p) * (Cσ * Y ^ (-t)) * ((1 + c * CK) * Y ^ τ) := by gcongr
      _ = _ := by
        rw [show -(t - p - τ) = p + -t + τ by ring, Real.rpow_add hY0, Real.rpow_add hY0]
        dsimp only [C]
        ring
  refine ⟨herror.trans_lt hterminal, ?_⟩
  calc
    _ ≤ 6 * (C * Y ^ (-(t - p - τ))) * (CA * Y ^ a) * (CB * Y ^ b) := by gcongr
    _ = 6 * C * CA * CB * Y ^ (-(t - p - τ - a - b)) := by
      rw [show -(t - p - τ - a - b) = -(t - p - τ) + a + b by ring,
        Real.rpow_add hY0, Real.rpow_add hY0]
      ring
    _ < 1 := hcramer

end Erdos269Proof

end

/- Inlined local module SourceStageCommonNumerics. -/
section


/-! One scale threshold funds every saved stage and every possible quotient dimension. -/

namespace Erdos269Proof

open Filter

theorem eventually_sourceStage_common_fit_margins {I : Type*} (stages : Finset I) (p : ℝ)
    (τ a b t CD Cσ CK CA CB c : I → ℝ)
    (hτ : ∀ i ∈ stages, 0 ≤ τ i) (ha : ∀ i ∈ stages, 0 ≤ a i) (hb : ∀ i ∈ stages, 0 ≤ b i)
    (ht : ∀ i ∈ stages, p + τ i + a i + b i < t i)
    (hCD : ∀ i ∈ stages, 0 ≤ CD i) (hCσ : ∀ i ∈ stages, 0 ≤ Cσ i)
    (hCK : ∀ i ∈ stages, 0 ≤ CK i) (hCA : ∀ i ∈ stages, 0 ≤ CA i)
    (hCB : ∀ i ∈ stages, 0 ≤ CB i) (hc : ∀ i ∈ stages, 0 ≤ c i) :
    ∀ᶠ Y : ℝ in atTop, ∀ i ∈ stages, ∀ D σ K A B : ℝ,
      0 ≤ D → D ≤ CD i * Y ^ p → 0 ≤ σ → σ ≤ Cσ i * Y ^ (-t i) →
      0 ≤ K → K ≤ CK i * Y ^ τ i → 0 ≤ A → A ≤ CA i * Y ^ a i → 0 ≤ B → B ≤ CB i * Y ^ b i →
      let error := D * σ * (1 + c i * K)
      error < 1 / 2 ∧ 6 * error * A * B < 1 :=
  (eventually_all_finset stages).mpr fun i hi =>
    eventually_sourceStage_label_fit_margins (hτ i hi) (ha i hi) (hb i hi) (ht i hi)
      (hCD i hi) (hCσ i hi) (hCK i hi) (hCA i hi) (hCB i hi) (hc i hi)

theorem eventually_sourceStage_common_training_margins {I : Type*} (stages : Finset I) (r : ℕ) {p : ℝ}
    (meshLoss widthLoss Cε Cσ : I → ℝ) (hp : 0 ≤ p)
    (hmesh : ∀ i ∈ stages, p < meshLoss i) (hwidth : ∀ i ∈ stages, p < widthLoss i)
    (hCε : ∀ i ∈ stages, 0 ≤ Cε i) (hCσ : ∀ i ∈ stages, 0 ≤ Cσ i) :
    ∀ᶠ Y : ℝ in atTop, ∀ i ∈ stages, ∀ q s : Fin (r + 1), ∀ ε σ D : ℝ,
      0 ≤ ε → ε ≤ Cε i * Y ^ (-meshLoss i) → 0 ≤ σ → σ ≤ Cσ i * Y ^ (-widthLoss i) →
      0 ≤ D → D ≤ Y ^ p →
      ε * (2 + (s.val : ℝ) * ε) ^ s.val * D < 1 ∧
      4 * (2 * (q.val : ℝ) * σ) ≤ 1 ∧
      (2 + ((r + q.val : ℕ) : ℝ)) ^ (r + q.val) * (4 * (2 * (q.val : ℝ) * σ)) *
        ((2 : ℝ) ^ s.val * D) < 1 :=
  (eventually_all_finset stages).mpr fun i hi =>
    eventually_all.mpr fun q : Fin (r + 1) => eventually_all.mpr fun s : Fin (r + 1) =>
      eventually_sourceStage_training_margins r q.val s.val hp (hmesh i hi) (hwidth i hi)
        (hCε i hi) (hCσ i hi)

end Erdos269Proof

end
